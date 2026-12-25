#lang typed/racket/base #:with-refinements
(provide
  (struct-out sal-str)
  (struct-out sal-sym)
  sal-eval
  sal-read)

(require racket/treelist racket/match racket/port racket/set)

(require/typed racket/set
  (setalw (-> (Setof Any))))

(struct exn:fail:sal-failure exn:fail [] #:transparent)

(: fail (All [A] (-> A)))
(define (fail)
  (raise (exn:fail:sal-failure "error: broken assumption" (current-continuation-marks)) #t))

(struct sal-str [(seq : (TreeListof Byte))] #:transparent #:type-name SalStr)

(struct sal-sym [(value : Any)] #:transparent #:type-name SalSym)

(struct sal-word [(input-arity : Exact-Nonnegative-Integer)
                  (output-arity : Exact-Nonnegative-Integer)]
  #:transparent #:type-name SalWord)

(struct sal-combiner [(wrap : Exact-Nonnegative-Integer)
                      (word : SalWord)
                      (fn : (-> (TreeListof Any) (Immutable-HashTable Any Any) Any))]
  #:transparent #:type-name SalCombiner)

(: sal-eval (-> Any (Immutable-HashTable Any Any) Any))
(define (sal-eval v env)
  (let loop [(v : Any v)
             (env : (Immutable-HashTable Any Any) env)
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
       (match (treelist-first combination)
         [(? sal-str?) v]
         [head
          (match (sal-eval head env)
           [(? sal-str? tag) (sal-sym (treelist-set combination 0 tag))]
           [(sal-combiner wrap _ impl)
            (define operands (treelist-rest combination))
            (define args
              (if (<= wrap 0)
                operands
                (treelist-map operands
                              (lambda [operand] (loop operand env wrap)))))
            (maybe-loop (impl args env))]
           [_ (fail)])]))
      ((sal-sym (? hash? (? immutable? dict-template)))
       (hash-map/copy dict-template
                      (lambda (key value) (values key (sal-eval value env)))
                      #:kind 'immutable))
      ((sal-sym _) (fail))
      (self-evaluating self-evaluating))))

(: sal-read (case-> (-> Any)
                    (Input-Port -> Any)))
(define sal-read
  (case-lambda
    [[] (sal-read (current-input-port))]
    [[in]
     (define-type Offset Exact-Nonnegative-Integer)
     (define full-subject (bytes->immutable-bytes (port->bytes in)))

     (: full-length Offset)
     (define full-length (bytes-length full-subject))

     (define-syntax-rule (match-char offset clauses ...)
       (begin
         (unless (< offset full-length)
           (fail))
         (match (bytes-ref full-subject offset)
           clauses ...)))

     (: parse:whitespace (-> Offset Offset))
     (define (parse:whitespace offset)
       (if (= offset full-length)
         offset
         (match-char offset
           ((or 9 10 13 32 44) #;(#\tab #\newline #\return #\space #\,)
            (parse:whitespace (add1 offset)))
           (59 #;#\;
             (let loop [(offset : Offset (add1 offset))]
               (cond
                 ((= full-length offset) offset)
                 ((= (char->integer #\newline) (bytes-ref full-subject offset))
                  (parse:whitespace (add1 offset)))
                 ((= (char->integer #\return) (bytes-ref full-subject offset))
                  (parse:whitespace (add1 offset)))
                 (else (loop (add1 offset))))))
           (35 #;#\#
             #:do [(define next-offset (add1 offset))]
             #:when (and (< next-offset full-length)
                      (= (char->integer #\;) (bytes-ref full-subject next-offset)))
             (let-values [([offset _] (parse:expr (parse:whitespace (add1 next-offset))))]
               offset))
           (_ offset))))

     (: parse:treelist (-> Offset (Values Offset (TreeListof Any))))
     (define (parse:treelist offset)
       (let loop [(offset : Offset (parse:whitespace offset))
                  (capture (treelist))]
         (match-char offset
           (93 #;#\]
            (values (parse:whitespace (add1 offset)) capture))
           (_
            (let-values [([offset value] (parse:expr offset))]
              (loop offset (treelist-add capture value)))))))

     (: parse:dictionary (-> Offset (Values Offset (Immutable-HashTable Any Any))))
     (define (parse:dictionary offset)
       (let loop [(offset : Offset (parse:whitespace offset))
                  (capture : (Immutable-HashTable Any Any) #hashalw())]
         (match-char offset
           (125 #;#\}
            (values (parse:whitespace (add1 offset)) capture))
           (_
            (let*-values [([offset key] (parse:expr offset))
                          ([offset val] (parse:expr offset))]
              (when (hash-has-key? capture key)
                (fail))
              (loop offset (hash-set capture key val)))))))

     (: parse:set (-> Offset (Values Offset (Setof Any))))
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

     (: ascii-digit->natural (-> ((n : Byte))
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

     (: parse:hash (-> Offset (Values Offset Any)))
     (define (parse:hash offset)
       (match-char offset
         (123 #;#\{
           (parse:set (add1 offset)))
         ((or 43 45 (? decimal-digit?)) #;(#\+ #\- decimal-digit?)
          (parse:decimal offset))))

     (: parse:expr (-> Offset (Values Offset Any)))
     (define (parse:expr offset)
       (match-char offset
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
         ((or 39 96) #;(#\' #\`)
          (fail))))

     (let-values [([offset value] (parse:expr (parse:whitespace 0)))]
       (if (= offset full-length)
         value
         (fail)))]))
