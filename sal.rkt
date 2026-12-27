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
     (define-type Offset Exact-Nonnegative-Integer)
     (define full-subject (bytes->immutable-bytes (port->bytes in)))

     (: full-length Offset)
     (define full-length (bytes-length full-subject))

     (: ascii-text? (-> Natural Boolean : (Refine (c : Positive-Byte)
                                            (or (= c #x0a)
                                                (and (<= #x20 c) (< c #x7f))))))
     (define (ascii-text? c)
       (or (= c #x0a)
           (and (<= #x20 c) (< c #x7f))))

     (define-syntax-rule (match-char offset clauses ...)
       (begin
         (unless (< offset full-length)
           (fail))
         (match (bytes-ref full-subject offset)
           ((? ascii-text? c) (match c clauses ...))
           (_ (fail)))))

     (: parse:whitespace (-> Offset Offset))
     (define (parse:whitespace offset)
       (: skip-line (-> Offset Offset))
       (define (skip-line offset)
         (if (= full-length offset)
           offset
           (match-char offset
             (#xa #;#\newline
              (parse:whitespace (add1 offset)))
             (_ (skip-line (add1 offset))))))
       (if (= offset full-length)
         offset
         (match-char offset
           ((or #xa #x20 #x2c) #;(#\newline #\space #\,)
            (parse:whitespace (add1 offset)))
           (59 #;#\;
             (skip-line (add1 offset)))
           (35 #;#\#
             #:do [(define next-offset (add1 offset))]
             #:when (< next-offset full-length)
             (match-char next-offset
               (59 #;#\;
                 (let-values [([offset _] (parse:expr (parse:whitespace (add1 next-offset))))]
                   offset))
               (33 #;#\!
                 (skip-line (add1 next-offset)))
               (_ offset)))
           (_ offset))))

     (: parse:treelist (-> Offset (Values Offset (TreeListof SalValue))))
     (define (parse:treelist offset)
       (let loop [(offset : Offset (parse:whitespace offset))
                  (capture : (TreeListof SalValue) (treelist))]
         (match-char offset
           (93 #;#\]
            (values (parse:whitespace (add1 offset)) capture))
           (_
            (let-values [([offset value] (parse:expr offset))]
              (loop offset (treelist-add capture value)))))))

     (: parse:dictionary (-> Offset (Values Offset (Immutable-HashTable SalValue SalValue))))
     (define (parse:dictionary offset)
       (let loop [(offset : Offset (parse:whitespace offset))
                  (capture : (Immutable-HashTable SalValue SalValue) #hashalw())]
         (match-char offset
           (125 #;#\}
            (values (parse:whitespace (add1 offset)) capture))
           (_
            (let*-values [([offset key] (parse:expr offset))
                          ([offset val] (parse:expr offset))]
              (when (hash-has-key? capture key)
                (fail))
              (loop offset (hash-set capture key val)))))))

     (: parse:set (-> Offset (Values Offset (Setof SalValue))))
     (define (parse:set offset)
       (let loop [(offset : Offset (parse:whitespace offset))
                  (capture (setalw))]
         (match-char offset
           (125 #;#\}
            (values (parse:whitespace (add1 offset)) capture))
           (_
            (let-values [([offset val] (parse:expr offset))]
              (when (set-member? capture val)
                (fail))
              (loop offset (set-add capture val)))))))

     (: decimal-digit? (-> Natural Boolean : (Refine (n : Positive-Byte)
                                               (and (<= 48 n) (< n 58)))))
     (define (decimal-digit? char)
       (and (<= 48 char) (< char 58)))

     (: letter? (-> Natural Boolean : (Refine (char : Positive-Byte)
                                              (or (and (<= #x41 char) (< char #x91))
                                                  (and (<= #x97 char) (< char #x7B))))))
     (define (letter? char)
       (or (and (<= #x41 char) (< char #x91))
           (and (<= #x97 char) (< char #x7B))))

     (: separator? (-> Natural Boolean #;:
                       #;(Refine (n : Positive-Byte)
                                 (or
                                   (= n #xa)
                                   (= n #x20)
                                   (= n #x22)
                                   (= n #x28)
                                   (= n #x29)
                                   (= n #x2c)
                                   (= n #x3b)
                                   (= n #x5b)
                                   (= n #x5d)
                                   (= n #x7b)
                                   (= n #x7d)))))
     (define (separator? n)
       #;(#\newline #\space #\" #\( #\) #\, #\; #\[ #\] #\{ #\})
       (or
         (= n #xa)
         (= n #x20)
         (= n #x22)
         (= n #x28)
         (= n #x29)
         (= n #x2c)
         (= n #x3b)
         (= n #x5b)
         (= n #x5d)
         (= n #x7b)
         (= n #x7d)))

     (: ascii-digit->natural (-> ((n : Natural))
                                 #:pre [n] (or (and (<= 48 n) (< n 58))
                                             (and (<= 65 n) (< n 71))
                                             (and (<= 97 n) (< n 103)))
                                 (Refine (out : Byte) (and (<= 0 out) (< out 16)
                                                        (or (and (<= 48 n) (< n 58)
                                                                 (= out (- n 48)))
                                                            (and (<= 65 n) (< n 71)
                                                                 (= out (- n 55)))
                                                            (and (<= 97 n) (< n 103)
                                                                 (= out (- n 87))))))))
     (define (ascii-digit->natural digit)
       (cond
         ((decimal-digit? digit) (- digit 48))
         ((and (<= 65 digit) (< digit 71)) (- digit 55))
         ((and (<= 97 digit) (< digit 103)) (- digit 87))))

     (: parse:decimal (-> Offset (Values Offset Exact-Rational)))
     (define (parse:decimal offset)
       (: digit-run (-> Offset (Values Offset Exact-Rational)))
       (define (digit-run offset)
         (let loop [(offset : Offset offset)
                    (capture : Exact-Rational 0)]
           (if (= offset full-length)
             (values offset capture)
             (match-char offset
               ((? decimal-digit? digit)
                (loop (add1 offset) (+ (* 10 capture) (ascii-digit->natural digit))))
               (95 #;#\_
                (loop (add1 offset) capture))
               ((or 9 10 13 32 34 40 41 44 59 91 93 123 125)
                #;(#\tab #\newline #\return #\space #\" #\( #\) #\, #\; #\[ #\] #\{ #\})
                (values (parse:whitespace offset) capture))))))
       (match-char offset
         (43 #;#\+
          (digit-run (add1 offset)))
         (45 #;#\-
          (let-values [([offset n] (digit-run (add1 offset)))]
            (values offset (- n))))
         (_ (digit-run offset))))

     (: parse:hash (-> Offset (Values Offset SalValue)))
     (define (parse:hash offset)
       (match-char offset
         (123 #;#\{
           (parse:set (add1 offset)))
         ((or 43 45 (? decimal-digit?)) #;(#\+ #\- decimal-digit?)
          (parse:decimal offset))
         (_ (fail)))) ; TODO

     (: parse:identifier (-> Offset (Values Offset SalSym)))
     (define (parse:identifier offset)
       (let loop [(offset : Offset offset)
                  (name : (TreeListof Byte) (treelist))]
         (if (= offset full-length)
           (values offset (sal-sym (sal-str name)))
           (match-char offset
             ((? separator?) (values (parse:whitespace offset) (sal-sym (sal-str name))))
             (#x3a #;#\:
               (let loop [(offset : Offset (add1 offset))
                          (names : (TreeListof SalSym)
                           (treelist (sal-sym (sal-str (treelist #x24)))
                                     (sal-sym (sal-str name))
                                     (sal-sym (sal-str (treelist)))))]
                 (if (= offset full-length)
                   (values offset (sal-sym names))
                   (match-char offset
                     ((? separator?) (values (parse:whitespace offset) (sal-sym names)))
                     (#x3a #;#\:
                      (loop (add1 offset) (treelist-add names (sal-sym (sal-str (treelist))))))
                     (c (loop (add1 offset)
                              (let* [(last-idx (sub1 (treelist-length names)))
                                     (name (sal-str-seq (assert
                                                         (sal-sym-value (treelist-ref names
                                                                                      last-idx))
                                                         sal-str?)))]
                                (treelist-set names last-idx
                                              (sal-sym (sal-str (treelist-add name c)))))))))))
             (c (loop (add1 offset) (treelist-add name c)))))))

     (: parse:keyword (-> Offset (Values Offset SalStr)))
     (define (parse:keyword offset)
       (let loop [(offset : Offset offset)
                  (name : (TreeListof Byte) (treelist))]
         (if (= offset full-length)
           (values offset (sal-str name))
           (match-char offset
             ((? separator?) (values (parse:whitespace offset) (sal-str name)))
             (c (loop (add1 offset) (treelist-add name c)))))))

     (: parse:string (-> Offset (Values Offset SalStr)))
     (define (parse:string offset)
       (let loop [(offset : Offset offset)
                  (text : (TreeListof Byte) (treelist))]
         (match-char offset
           (#x22 #;#\"
            (values (parse:whitespace (add1 offset)) (sal-str text)))
           (#x5c #;#\\
            (let [(next-offset (add1 offset))]
              (match-char next-offset
                ((and (or #x22 #x5c) #;(#\" #\\)
                      c)
                 (loop (add1 next-offset) (treelist-add text c)))
                (#x6e #;#\n
                 (loop (add1 next-offset) (treelist-add text #xa)))
                (#x72 #;#\r
                 (loop (add1 next-offset) (treelist-add text #xd)))
                (#x74 #;#\t
                 (loop (add1 next-offset) (treelist-add text #x9)))
                (#x75 #;#\u
                 (fail)) ; TODO
                (#x78 #;#\x
                 (fail)) ; TODO
                (_ (fail)))))
           (#xa #;#\newline
            (fail))
           (c (loop (add1 offset) (treelist-add text c))))))

     (: parse:expr (-> Offset (Values Offset SalValue)))
     (define (parse:expr offset)
       (match-char offset
         ((or #x27 #x60) #;(#\' #\`)
          (fail))
         (91 #;#\[
           (parse:treelist (add1 offset)))
         (123 #;#\{
           (parse:dictionary (add1 offset)))
         (46 #;#\.
          (define-values [next-offset value]
            (parse:expr (parse:whitespace (add1 offset))))
          (values next-offset (sal-sym value)))
         (35 #;#\#
          (parse:hash (add1 offset)))
         (58 #;#\:
          (parse:keyword (add1 offset)))
         (34 #;#\"
          (parse:string (add1 offset)))
         ((or 33 36 37 38 42 43 45 47 60 61 62 63 64 95
              #;(#\! #\$ #\% #\& #\* #\+ #\- #\/ #\< #\= #\> #\? #\@ #\_)
              (? decimal-digit?)
              (? letter?))
          (parse:identifier offset))
         (_ (fail))))

     (let-values [([offset value] (parse:expr (parse:whitespace 0)))]
       (if (= offset full-length)
         value
         (fail)))]))
