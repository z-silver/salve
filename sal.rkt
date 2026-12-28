#lang typed/racket/base #:with-refinements
(provide
  (struct-out sal-str)
  (struct-out sal-sym)
  sal-eval
  sal-read)

(require racket/treelist racket/match racket/port racket/set)

(require/typed racket/set
  (setalw (-> (Setof SalValue))))

(struct exn:fail:sal-failure exn:fail [] #:transparent)

(: fail (All [A] (-> A)))
(define (fail)
  (raise (exn:fail:sal-failure "error: broken assumption" (current-continuation-marks)) #t))

(struct sal-str [(seq : (TreeListof Byte))] #:transparent #:type-name SalStr)

(struct sal-sym [(value : SalValue)] #:transparent #:type-name SalSym)

(struct sal-word [(input-arity : Exact-Nonnegative-Integer)
                  (output-arity : Exact-Nonnegative-Integer)]
  #:transparent #:type-name SalWord)

(struct sal-combiner [(wrap : Exact-Nonnegative-Integer)
                      (word : SalWord)
                      (fn : (-> (TreeListof SalValue) (Immutable-HashTable SalValue SalValue) SalValue))]
  #:transparent #:type-name SalCombiner)

(define-type SalValue (U SalStr SalSym SalWord SalCombiner Exact-Rational
                                (TreeListof SalValue)
                                (Setof SalValue)
                                (Immutable-HashTable SalValue SalValue)))

(: sal-eval (-> SalValue (Immutable-HashTable SalValue SalValue) SalValue))
(define (sal-eval v env)
  (let loop : SalValue [(v : SalValue v)
                        (env : (Immutable-HashTable SalValue SalValue) env)
                        (n : Exact-Positive-Integer 1)]
    (define-syntax-rule (maybe-loop expr)
      (if (< 1 n)
        (loop expr env (sub1 n))
        expr))
    (match v
      ((sal-sym (? sal-str? name))
       (maybe-loop (hash-ref env name)))
      ((sal-sym (? treelist? combination))
       (when (treelist-empty? combination)
         (fail))
       (define head (treelist-first combination))
       (if (sal-str? head)
         v
         (match (sal-eval head env)
           [(? sal-str? tag) (sal-sym (treelist-set combination 0 tag))]
           [(sal-combiner wrap _ impl)
            (define operands (treelist-rest combination))
            (define args
              (if (<= wrap 0)
                operands
                (treelist-map operands (lambda [(operand : SalValue)]
                                         (loop operand env wrap)))))
            (maybe-loop (impl args env))]
           [_ (fail)])))
      ((sal-sym (? hash? (? immutable? dict-template)))
       (assert ((inst hash-map/copy SalValue SalValue SalValue SalValue)
                dict-template
                (lambda [(key : SalValue) (value : SalValue)] : (Values SalValue SalValue)
                 (values key (sal-eval value env)))
                #:kind 'immutable)
               immutable?))
      ((sal-sym _) (fail))
      (self-evaluating self-evaluating))))

(: sal-read (case-> (-> SalValue)
                    (Input-Port -> SalValue)))
(define sal-read
  (case-lambda
    [[] (sal-read (current-input-port))]
    [[in]
     (: continues? (case-> (-> Boolean)
                           (Natural -> Boolean)))
     (define continues? (case-lambda
                         ([] (continues? 0))
                         ([n] (not (eof-object? (peek-char in n))))))

     (: char-valid? (-> Char Boolean))
     (define (char-valid? c)
       (if (char-iso-control? c)
         (char=? #\newline c)
         (char<? c #\rubout)
         ;; TODO: Unicode
         #;
         (and (not (char=? #\u2028 c))
              (not (char=? #\u2029 c))
              (not (char=? #\ufeff c))
              (not (char=? #\ufffd c)))))

     (define-syntax-rule (match-char skip clauses ...)
       (match (peek-char in skip)
         ((? char? (? char-valid? c)) (match c clauses ...))
         (_ (fail))))

     (: parse:whitespace (-> Void))
     (define (parse:whitespace)
       (: skip-line (-> Void))
       (define (skip-line)
         (when (continues?)
           (match-char 0
             (#\newline
              (read-char in)
              (parse:whitespace))
             (_
              (read-char in)
              (skip-line)))))
       (when (continues?)
         (match-char 0
           ((or #\newline #\space #\,)
            (read-char in)
            (parse:whitespace))
           (#\;
            (read-char in)
            (skip-line))
           (#\#
            #:do [(define skip (char-utf-8-length #\#))]
            #:when (continues? skip)
            (match-char skip
              (#\;
                (read-char in)
                (read-char in)
                (parse:whitespace)
                (parse:expr)
                (parse:whitespace))
              (#\!
                (read-char in)
                (read-char in)
                (skip-line))
              (_ (void))))
           (_ (void)))))

     (: parse:treelist (-> (TreeListof SalValue)))
     (define (parse:treelist)
       (let loop [(capture : (TreeListof SalValue) (treelist))]
         (parse:whitespace)
         (match-char 0
           (#\] (read-char in) capture)
           (_ (loop (treelist-add capture (parse:expr)))))))

     (: parse:dictionary (-> (Immutable-HashTable SalValue SalValue)))
     (define (parse:dictionary)
       (let loop [(capture : (Immutable-HashTable SalValue SalValue) #hashalw())]
         (parse:whitespace)
         (match-char 0
           (#\} (read-char in) capture)
           (_
            (define key (parse:expr))
            (parse:whitespace)
            (define val (parse:expr))
            (when (hash-has-key? capture key)
              (fail))
            (loop (hash-set capture key val))))))

     (: parse:set (-> (Setof SalValue)))
     (define (parse:set)
       (let loop [(capture (setalw))]
         (parse:whitespace)
         (match-char 0
           (#\} (read-char in) capture)
           (_
            (define val (parse:expr))
            (when (set-member? capture val)
              (fail))
            (loop (set-add capture val))))))

     (: separator? (-> Char Boolean))
     (define (separator? c)
       (match c
         ((or #\newline #\space  #\, #\u22 #\( #\) #\[ #\] #\{ #\} #\;)
          #t)
         (_ #f)))

     (: ascii-digit->natural (-> Char (Option (Refine (out : Byte) (< out 16)))))
     (define (ascii-digit->natural digit)
       (let [(digit (char->integer digit))
             (zero #x30 #;(char->integer #\0))
             (nine #x39 #;(char->integer #\9))
             (A #x41 #;(char->integer #\A))
             (F #x46 #;(char->integer #\F))
             (a #x61 #;(char->integer #\a))
             (f #x66 #;(char->integer #\f))]
         (cond
          ((and (<= zero digit) (<= digit nine)) (- digit zero))
          ((and (<= A digit) (<= digit F)) (- digit (- A 10)))
          ((and (<= a digit) (<= digit f)) (- digit (- a 10)))
          (else #f))))

     (: parse:decimal (-> Exact-Rational))
     (define (parse:decimal)
       (: digit-run (-> Exact-Rational))
       (define (digit-run)
         (let loop [(capture : Exact-Rational 0)]
           (if (continues?)
             (match-char 0
               ((? char-numeric? digit)
                (read-char in)
                (loop (+ (* 10 capture) (assert (ascii-digit->natural digit) fixnum?))))
               (#\_ (read-char in) (loop capture))
               ((? separator?) capture))
             capture)))
       (match-char 0
         (#\+ (read-char in) (digit-run))
         (#\- (read-char in) (- (digit-run)))
         (_ (digit-run))))

     (: parse:hash (-> SalValue))
     (define (parse:hash)
       (match-char 0
         (#\{ (read-char in) (parse:set))
         ((or #\+ #\- (? char-numeric?))
          (parse:decimal))
         (_ (fail)))) ; TODO

     (: add-char (-> (TreeListof Byte) Char (TreeListof Byte)))
     (define (add-char tl c)
       (for/fold [(tl : (TreeListof Byte) tl)]
                 [(byte : Byte (string->bytes/utf-8 (string c)))]
         (treelist-add tl byte)))

     (: parse:identifier (-> SalSym))
     (define (parse:identifier)
       (let loop [(name : (TreeListof Byte) (treelist))]
         (if (continues?)
           (match-char 0
             ((? separator?) (sal-sym (sal-str name)))
             (#\:
              (read-char in)
              (let loop [(names : (TreeListof SalSym)
                          (treelist (sal-sym (sal-str (treelist #x24)))
                                    (sal-sym (sal-str name))
                                    (sal-sym (sal-str (treelist)))))]
                (if (continues?)
                  (match-char 0
                    ((? separator?) (sal-sym names))
                    (#\:
                     (read-char in)
                     (loop (treelist-add names (sal-sym (sal-str (treelist))))))
                    (c
                     (read-char in)
                     (define last-idx (sub1 (treelist-length names)))
                     (define name (sal-str-seq (assert
                                                (sal-sym-value
                                                 (treelist-ref names last-idx))
                                                sal-str?)))
                     (loop (treelist-set names last-idx
                                         (sal-sym (sal-str (add-char name c)))))))
                  (sal-sym names))))
             (c (read-char in) (loop (add-char name c))))
           (sal-sym (sal-str name)))))

     (: parse:keyword (-> SalStr))
     (define (parse:keyword)
       (let loop [(name : (TreeListof Byte) (treelist))]
         (if (continues?)
           (match-char 0
             ((? separator?) (sal-str name))
             (c (read-char in) (loop (add-char name c))))
           (sal-str name))))

     (: parse:string (-> SalStr))
     (define (parse:string)
       (let loop [(text : (TreeListof Byte) (treelist))]
         (match-char 0
           (#\u22 (read-char in) (sal-str text))
           (#\\
            (read-char in)
            (match-char 0
              ((and (or #\u22 #\\) c) (read-char in) (loop (add-char text c)))
              (#\n (read-char in) (loop (add-char text #\newline)))
              (#\r (read-char in) (loop (add-char text #\return)))
              (#\t (read-char in) (loop (add-char text #\tab)))
              (#\u (fail)) ; TODO
              (#\x (fail)) ; TODO
              (_ (fail))))
           (#\newline (fail))
           (c (read-char in) (loop (add-char text c))))))

     (: parse:expr (-> SalValue))
     (define (parse:expr)
       (match-char 0
         (#\[ (read-char in) (parse:treelist))
         (#\{ (read-char in) (parse:dictionary))
         (#\. (read-char in) (sal-sym (parse:expr)))
         (#\# (read-char in) (parse:hash))
         (#\: (read-char in) (parse:keyword))
         (#\u22 (read-char in) (parse:string))
         ((or #\' #\` (? separator?)) (fail))
         (_ (parse:identifier))))

     (parse:whitespace)
     (let [(value (parse:expr))]
       (parse:whitespace)
       (if (continues?)
         (fail)
         value))]))
