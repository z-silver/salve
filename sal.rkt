#lang typed/racket/base #:with-refinements
(provide
  (struct-out sal-str)
  (struct-out sal-sym)
  sal-initial-environment
  sal-apply
  sal-eval
  sal-read
  sal-read-file)

(require racket/treelist racket/match racket/port racket/set typed/racket/unsafe)

(unsafe-require/typed racket/base
  ((apply unsafe-apply) (-> Procedure (Listof Any) AnyValues))
  (make-immutable-hashalw (-> (Listof (Pairof Any Any)) (Immutable-HashTable Any Any))))

(require/typed racket/set
  (setalw (-> (Setof Any))))

(require/typed racket/base
  (equal-always? (-> Any Any Boolean)))

(require/typed typed/racket/base
  (#:opaque ProcedureArity procedure-arity?)
  (procedure-arity (-> Procedure ProcedureArity))
  (procedure-result-arity (-> Procedure (Option ProcedureArity))))

(require/typed racket/function
  (arity-includes? (-> ProcedureArity ProcedureArity Boolean)))

(struct exn:fail:sal-failure exn:fail [] #:transparent)

(: fail : -> Nothing)
(define (fail)
  (raise (exn:fail:sal-failure "error: broken assumption" (current-continuation-marks)) #t))

(define-syntax-rule (assume tests ...)
  (if (and tests ...)
    (void)
    (fail)))

(struct sal-str [(seq : (TreeListof Byte))] #:transparent)

(: bytes->sal-str : Bytes -> sal-str)
(define (bytes->sal-str bytes)
  (sal-str (for/fold [(acc : (TreeListof Byte) (treelist))]
                     [(b : Byte bytes)]
             (treelist-add acc b))))

(: prop:sal-coerce (Struct-Property (-> Self Natural Natural Any)))
(: sal-coercible? (-> Any Boolean : (Has-Struct-Property prop:sal-coerce)))
(: sal-coerce-proc (-> (Has-Struct-Property prop:sal-coerce)
                       (Some [X] (-> X Natural Natural Any) : #:+ X)))
(define-values [prop:sal-coerce sal-coercible? sal-coerce-proc]
  (make-struct-type-property 'sal-coerce))

(: default-coerce-proc (All [X] (-> X Natural Natural Any)))
(define (default-coerce-proc self given-in given-out)
  (define-values [in out] (sal-arity self))
  (assume (sal-shape-compatible? in out given-in given-out))
  self)

(: prop:sal-apply (Struct-Property (-> (TreeListof Any) Self (TreeListof Any))))
(: sal-applicable? (-> Any Boolean : (Has-Struct-Property prop:sal-apply)))
(: sal-apply-proc (-> (Has-Struct-Property prop:sal-apply)
                      (Some [X] (-> (TreeListof Any) X (TreeListof Any)) : #:+ X)))
(define-values [prop:sal-apply sal-applicable? sal-apply-proc]
  (make-struct-type-property 'sal-apply))

(: prop:sal-arity (Struct-Property (-> Self (Values Natural Natural))))
(: sal-custom-arity? (-> Any Boolean : (Has-Struct-Property prop:sal-arity)))
(: sal-arity-proc (-> (Has-Struct-Property prop:sal-arity)
                      (Some [X] (-> X (Values Natural Natural)) : #:+ X)))
(define-values [prop:sal-arity sal-custom-arity? sal-arity-proc]
  (make-struct-type-property 'sal-arity))

(struct sal-sym [(value : Any)]
  #:transparent
  #:property prop:sal-coerce
  (lambda [self in out]
    (match-define (sal-sym value) self)
    (match (- out in)
      (1 self)
      (0 #:when (<= 1 in)
        (sal-seq 1 1 (treelist (if (sal-applicable? value)
                                 (sal-quote value)
                                 value)
                               (sal-swap 1 1))
          (sal-call 1 1)))
      (_ (fail)))))

(: check-input : Natural (TreeListof Any) -> Void)
(define (check-input expected args)
  (assume (<= expected (treelist-length args))))

(struct sal-foreign [(in-arity : Natural)
                     (out-arity : Natural)
                     (fn : (-> (TreeListof Any) (TreeListof Any)))]
  #:transparent
  #:property prop:sal-coerce default-coerce-proc
  #:property prop:sal-arity
  (lambda [self]
    (values (sal-foreign-in-arity self) (sal-foreign-out-arity self)))
  #:property prop:sal-apply
  (lambda [vals self]
    (match-define (sal-foreign _ _ fn) self)
    (fn vals)))

(: make-foreign : Natural Natural Procedure -> sal-foreign)
(define (make-foreign in-arity out-arity impl)
  (sal-foreign in-arity out-arity
    (lambda [vals]
      (assume (<= in-arity (treelist-length vals)))
      (define results
        (call-with-values
          (lambda []
            (unsafe-apply impl
              (treelist->list (treelist-take-right vals in-arity))))
          (inst treelist Any)))
      (assume (= out-arity (treelist-length results)))
      (treelist-append (treelist-drop-right vals in-arity) results))))

(struct sal-id [(arity : Natural)]
  #:transparent
  #:property prop:sal-coerce default-coerce-proc
  #:property prop:sal-arity
  (lambda [self]
    (define arity (sal-id-arity self))
    (values arity arity))
  #:property prop:sal-apply
  (lambda [vals self]
    (check-input (sal-id-arity self) vals)
    vals))

(struct sal-fail [(in-arity : Natural)
                  (out-arity : Natural)]
  #:transparent
  #:property prop:sal-coerce default-coerce-proc
  #:property prop:sal-arity
  (lambda [self]
    (values (sal-fail-in-arity self) (sal-fail-out-arity self)))
  #:property prop:sal-apply (lambda [_vals _self] (fail)))

(struct sal-drop [(arity : Exact-Positive-Integer)]
  #:transparent
  #:property prop:sal-coerce default-coerce-proc
  #:property prop:sal-arity
  (lambda [self]
    (values (sal-drop-arity self) 0))
  #:property prop:sal-apply
  (lambda [vals self]
    (match-define (sal-drop in) self)
    (check-input in vals)
    (treelist-drop-right vals in)))

(struct sal-swap [(left : Exact-Positive-Integer)
                  (right : Exact-Positive-Integer)]
  #:transparent
  #:property prop:sal-coerce default-coerce-proc
  #:property prop:sal-arity
  (lambda [self]
    (define arity (+ (sal-swap-left self) (sal-swap-right self)))
    (values arity arity))
  #:property prop:sal-apply
  (lambda [vals self]
    (match-define (sal-swap lhs rhs) self)
    (define total (+ lhs rhs))
    (check-input total vals)
    (define vals-length (treelist-length vals))
    (treelist-append (treelist-drop-right vals total)
                     (treelist-take-right vals rhs)
                     (treelist-sublist vals (- vals-length total) (- vals-length rhs)))))

(struct sal-call [(in-arity : Natural)
                  (out-arity : Natural)]
  #:transparent
  #:property prop:sal-coerce default-coerce-proc
  #:property prop:sal-arity
  (lambda [self]
    (values (add1 (sal-call-in-arity self)) (sal-call-out-arity self)))
  #:property prop:sal-apply
  (lambda [vals self]
    (match-define (sal-call in out) self)
    (check-input (add1 in) vals)
    (sal-apply (treelist-drop-right vals 1)
               (sal-coerce (treelist-last vals) in out))))

(struct sal-par [(in-arity : Natural)
                 (out-arity : Natural)
                 (words : (TreeListof Any))
                 (maybe-tail : Any)]
  #:transparent
  #:property prop:sal-coerce default-coerce-proc
  #:property prop:sal-arity
  (lambda [self]
    (values (sal-par-in-arity self) (sal-par-out-arity self)))
  #:property prop:sal-apply
  (lambda [vals self]
    (match-define (sal-par in out words maybe-tail) self)
    (check-input in vals)
    (let loop [(vals : (TreeListof Any) vals)
               (words : (TreeListof Any) words)
               (maybe-tail : Any maybe-tail)]
      (if (treelist-empty? words)
        (sal-apply vals maybe-tail)
        (let-values [([maybe-tail-in maybe-tail-out ] (sal-arity maybe-tail))]
          (: deep : (TreeListof Any) -> (TreeListof Any))
          (define (deep vals)
            (loop vals (treelist-drop-right words 1) (treelist-last words)))
          (if (< (- maybe-tail-out maybe-tail-in) 0)
            (let* [(outputs* : (TreeListof Any) (sal-apply vals maybe-tail))
                   (outputs (treelist-take-right outputs* maybe-tail-out))]
              (treelist-append
                (deep (treelist-drop-right outputs* maybe-tail-out))
                outputs))
            (let [(inputs : (TreeListof Any) (treelist-take-right vals maybe-tail-in))]
              (sal-apply
                (treelist-append (deep (treelist-drop-right vals maybe-tail-in))
                                 inputs)
                maybe-tail))))))))

(: make-sal-par : (TreeListof Any) -> Any)
(define (make-sal-par words)
  (match (treelist-length words)
    (0 (sal-combiner 1 (sal-id 0) default-combiner-syntax))
    (1 (treelist-last words))
    (_ (sal-combiner 1
         (call-with-values
           (lambda []
             (define-values [in out]
               (for/fold [(in : Natural 0)
                          (out : Natural 0)]
                         [(word : Any words)]
                 (define-values [next-in next-out] (sal-arity word))
                 (values (+ in next-in) (+ out next-out))))
             (values in out (treelist-drop-right words 1) (treelist-last words)))
           sal-par)
         default-combiner-syntax))))

(struct sal-seq [(in-arity : Natural)
                 (out-arity : Natural)
                 (words : (TreeListof Any))
                 (tail : Any)]
  #:transparent
  #:property prop:sal-coerce default-coerce-proc
  #:property prop:sal-arity
  (lambda [self]
    (values (sal-seq-in-arity self) (sal-seq-out-arity self)))
  #:property prop:sal-apply
  (lambda [vals self]
    (match-define (sal-seq in _ words tail) self)
    (check-input in vals)
    (sal-apply (for/fold [(vals : (TreeListof Any) vals)]
                         [(word : Any words)]
                 (sal-apply vals word))
      tail)))

(: make-sal-seq : (TreeListof Any) -> Any)
(define (make-sal-seq words)
  (match (treelist-length words)
    (0 (sal-combiner 1 (sal-id 0) default-combiner-syntax))
    (1 (treelist-last words))
    (_ (sal-combiner 1
         (call-with-values
           (lambda []
             (define-values [in out]
               (for/fold [(in : Natural 0)
                          (out : Natural 0)]
                         [(word : Any words)]
                 (define-values [next-in next-out] (sal-arity word))
                 (arity-compose in out next-in next-out)))
             (values in out (treelist-drop-right words 1) (treelist-last words)))
           sal-seq)
         default-combiner-syntax))))

(struct sal-if [(in-arity : Natural)
                (out-arity : Natural)
                (drop : Natural)
                (test : Any)
                (then : Any)
                (else : Any)]
  #:transparent
  #:property prop:sal-coerce default-coerce-proc
  #:property prop:sal-arity
  (lambda [self]
    (values (sal-if-in-arity self) (sal-if-out-arity self)))
  #:property prop:sal-apply
  (lambda [vals self]
    (match-define (sal-if in _ drop test then else) self)
    (check-input in vals)
    (define after-drop (treelist-drop-right vals drop))
    (call-with-values
      (lambda []
        (with-handlers [(exn:fail:sal-failure?
                          (lambda [_] (values after-drop else)))]
          (values (sal-apply vals test) then)))
      sal-apply)))

(struct sal-multi-word [(primary-in : Natural)
                        (primary-out : Natural)
                        (impls : (Immutable-HashTable (Pairof Natural Integer) Any))]
  #:transparent
  #:property prop:sal-coerce
  (lambda [self given-in given-out]
    (match-define (sal-multi-word _ _ impls) self)
    (: shape Integer)
    (define shape (- given-out given-in))

    (sal-coerce
      (let loop [(given-in : Natural given-in)]
        (hash-ref impls (cons given-in shape) (lambda []
                                                (assume (<= 1 given-in))
                                                (loop (sub1 given-in)))))
      given-in given-out))
  #:property prop:sal-arity
  (lambda [self]
    (values (sal-multi-word-primary-in self) (sal-multi-word-primary-out self)))
  #:property prop:sal-apply
  (lambda [vals self]
    (match-define (sal-multi-word in out _) self)
    (check-input in vals)
    (sal-apply vals ((sal-coerce-proc self) self in out))))

(struct sal-combiner [(wrap : Natural)
                      (word : Any)
                      (syntax : (-> (TreeListof Any)
                                    (Immutable-HashTable Any Any)
                                    Any
                                    Any))]
  #:transparent
  #:property prop:sal-coerce (lambda [self in out] (sal-coerce (sal-combiner-word self) in out))
  #:property prop:sal-arity (lambda [self] (sal-arity (sal-combiner-word self)))
  #:property prop:sal-apply (lambda [vals self] (sal-apply vals (sal-combiner-word self))))

(struct sal-quote [(value : (Has-Struct-Property prop:sal-apply))]
  #:transparent
  #:property prop:sal-coerce default-coerce-proc
  #:property prop:sal-apply (lambda [vals self] (treelist-add vals (sal-quote-value self))))

(: sal-shape-compatible? : Natural Natural Natural Natural -> Boolean)
(define (sal-shape-compatible? lhs-in lhs-out rhs-in rhs-out)
  (and (<= lhs-in rhs-in)
       (= (- lhs-out lhs-in) (- rhs-out rhs-in))))

(: sal-apply : (TreeListof Any) Any -> (TreeListof Any))
(define (sal-apply vals word)
  (if (sal-applicable? word)
    ((sal-apply-proc word) vals word)
    (treelist-add vals word)))

(: sal-arity : Any -> (Values Natural Natural))
(define (sal-arity word)
  (if (sal-custom-arity? word)
    ((sal-arity-proc word) word)
    (values 0 1)))

(: normalize-idx : Integer (TreeListof Any) -> Natural)
(define (normalize-idx idx tl)
  (: count Natural)
  (define count (treelist-length tl))
  (if (<= 0 idx)
    (begin
      (assume (< idx count))
      idx)
    (let [(r (+ idx count))]
      (assume (<= 0 r))
      r)))

(: sal-coerce (-> Any Natural Natural Any))
(define (sal-coerce word given-in given-out)
  (cond
    ((sal-coercible? word)
     ((sal-coerce-proc word) word given-in given-out))
    ((and (hash? word) (immutable? word))
     (match (- given-out given-in)
       (1 word)
       (0 #:when (<= 1 given-in)
         (make-foreign 1 1 (lambda [key] (hash-ref word key fail))))
       (-1 #:when (<= 1 given-in)
         (make-foreign 1 0 (lambda [key]
                             (assume (hash-has-key? word key))
                             (values))))
       (_ (fail))))
    ((set? word)
     (match (- given-out given-in)
       (1 word)
       (0 #:when (<= 1 given-in)
         (make-foreign 1 1 (lambda [val]
                             (assume (set-member? word val))
                             val)))
       (-1 #:when (<= 1 given-in)
         (make-foreign 1 0 (lambda [val]
                             (assume (set-member? word val))
                             (values))))
       (_ (fail))))
    ((treelist? word)
     (define count (treelist-length word))
     (match (- given-out given-in)
       (1 word)
       (0 #:when (<= 1 given-in)
         (make-foreign 1 1 (lambda [idx] (treelist-ref word (normalize-idx idx word)))))
       (-1 #:when (<= 1 given-in)
         (make-foreign 1 0 (lambda [idx] (normalize-idx idx word) (values))))
       (_ (fail))))
    ((= 1 (- given-out given-in)) word)
    (else (fail))))

(: sal-eval (-> Any (Immutable-HashTable Any Any) Any))
(define (sal-eval v env)
  (let loop : Any [(v : Any v)
                   (env : (Immutable-HashTable Any Any) env)
                   (n : Exact-Positive-Integer 1)]
    (define-syntax-rule (maybe-loop expr)
      (if (<= 2 n)
        (loop expr env (sub1 n))
        expr))
    (match v
      ((sal-sym (? sal-str? name))
       (maybe-loop (hash-ref env name)))
      ((sal-sym (? treelist? combination))
       (assume (not (treelist-empty? combination)))
       (define head (treelist-first combination))
       (if (sal-str? head)
         v
         (match (sal-eval head env)
           [(? sal-str? tag) (sal-sym (treelist-set combination 0 tag))]
           [(sal-combiner wrap word impl)
            (define operands (treelist-rest combination))
            (define args
              (if (<= wrap 0)
                operands
                (treelist-map operands (lambda [operand] (loop operand env wrap)))))
            (maybe-loop (impl args env word))]
           [_ (fail)])))
      ((sal-sym (? hash? (? immutable? dict-template)))
       (assert ((inst hash-map/copy Any Any Any Any)
                dict-template
                (lambda [(key : Any) (value : Any)] : (Values Any Any)
                 (values key (sal-eval value env)))
                #:kind 'immutable)
               immutable?))
      ((sal-sym _) (fail))
      (self-evaluating self-evaluating))))

(: continues? (case-> (-> Input-Port Boolean)
                      (-> Input-Port Natural Boolean)))
(define continues? (case-lambda
                     ([in] (continues? in 0))
                     ([in n] (not (eof-object? (peek-char in n))))))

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

(define-syntax-rule (match-char in skip clauses ...)
  (let [(c (peek-char in skip))]
    (assume (and (char? c) (char-valid? c)))
    (match c clauses ...)))

(: parse:whitespace (-> Input-Port Void))
(define (parse:whitespace in)
  (: skip-line (-> Void))
  (define (skip-line)
    (when (continues? in)
      (match-char in 0
        (#\newline
         (read-char in)
         (parse:whitespace in))
        (_
         (read-char in)
         (skip-line)))))
  (when (continues? in)
    (match-char in 0
      ((or #\newline #\space #\,)
       (read-char in)
       (parse:whitespace in))
      (#\;
       (read-char in)
       (skip-line))
      (#\#
       #:do [(define skip (char-utf-8-length #\#))]
       #:when (continues? in skip)
       (match-char in skip
         (#\;
           (read-char in)
           (read-char in)
           (parse:whitespace in)
           (parse:expr in)
           (parse:whitespace in))
         (#\!
           (read-char in)
           (read-char in)
           (skip-line))
         (_ (void))))
      (_ (void)))))

(: parse:treelist (-> Input-Port (TreeListof Any)))
(define (parse:treelist in)
  (let loop [(capture : (TreeListof Any) (treelist))]
    (parse:whitespace in)
    (match-char in 0
      (#\] (read-char in) capture)
      (_ (loop (treelist-add capture (parse:expr in)))))))

(: parse:dictionary (-> Input-Port (Immutable-HashTable Any Any)))
(define (parse:dictionary in)
  (let loop [(capture : (Immutable-HashTable Any Any) #hashalw())]
    (parse:whitespace in)
    (match-char in 0
      (#\} (read-char in) capture)
      (_
       (define key (parse:expr in))
       (parse:whitespace in)
       (define val (parse:expr in))
       (assume (not (hash-has-key? capture key)))
       (loop (hash-set capture key val))))))

(: parse:set (-> Input-Port (Setof Any)))
(define (parse:set in)
  (let loop [(capture (setalw))]
    (parse:whitespace in)
    (match-char in 0
      (#\} (read-char in) capture)
      (_
       (define val (parse:expr in))
       (assume (not (set-member? capture val)))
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

(: parse:number (-> Input-Port Exact-Rational))
(define (parse:number in)
  (: decimal (-> Exact-Rational))
  (define (decimal)
    (let loop [(capture : Exact-Rational 0)]
      (if (continues? in)
        (match-char in 0
          (#\_ (read-char in) (loop capture))
          ((? separator?) capture)
          (digit*
           (read-char in)
           (define digit (ascii-digit->natural digit*))
           (assume digit (< digit 10))
           (loop (+ (* 10 capture) digit))))
        capture)))
  (: power-of-two (-> Natural Natural))
  (define (power-of-two n)
    (let loop [(capture : Natural 0)]
      (if (continues? in)
        (match-char in 0
          (#\_ (read-char in) (loop capture))
          ((? separator?) capture)
          (digit*
           (read-char in)
           (define digit (ascii-digit->natural digit*))
           (assume digit (< digit (arithmetic-shift 1 n)))
           (loop (bitwise-ior (arithmetic-shift capture n) digit))))
        capture)))
  (match-char in 0
    (#\+ (read-char in) (decimal))
    (#\- (read-char in) (- (decimal)))
    (#\d (read-char in) (match-char in 0
                          (#\+ (read-char in) (decimal))
                          (#\- (read-char in) (- (decimal)))
                          (_ (decimal))))
    (#\x (read-char in) (match-char in 0
                          (#\+ (read-char in) (power-of-two 4))
                          (#\- (read-char in) (- (power-of-two 4)))
                          (_ (power-of-two 4))))
    (#\o (read-char in) (match-char in 0
                          (#\+ (read-char in) (power-of-two 3))
                          (#\- (read-char in) (- (power-of-two 3)))
                          (_ (power-of-two 3))))
    (#\b (read-char in) (match-char in 0
                          (#\+ (read-char in) (power-of-two 1))
                          (#\- (read-char in) (- (power-of-two 1)))
                          (_ (power-of-two 1))))
    (_ (decimal))))

(: parse:hash (-> Input-Port Any))
(define (parse:hash in)
  (match-char in 0
    (#\{ (read-char in) (parse:set in))
    ((or #\+ #\- #\d #\b #\x #\o (? char-numeric?))
     (parse:number in))
    (_ (fail)))) ; TODO

(: add-char (-> (TreeListof Byte) Char (TreeListof Byte)))
(define (add-char tl c)
  (for/fold [(tl : (TreeListof Byte) tl)]
            [(byte : Byte (string->bytes/utf-8 (string c)))]
    (treelist-add tl byte)))

(: parse:identifier (-> Input-Port sal-sym))
(define (parse:identifier in)
  (let loop [(name : (TreeListof Byte) (treelist))]
    (if (continues? in)
      (match-char in 0
        ((? separator?) (sal-sym (sal-str name)))
        (#\:
         (read-char in)
         (let loop [(names : (TreeListof sal-sym)
                     (treelist (sal-sym (bytes->sal-str #"$:"))
                               (sal-sym (sal-str name))
                               (sal-sym (sal-str (treelist)))))]
           (if (continues? in)
             (match-char in 0
               ((? separator?) (sal-sym names))
               (#\:
                (read-char in)
                (loop (treelist-add names (sal-sym (sal-str (treelist))))))
               (c
                (read-char in)
                (define last-idx (sub1 (treelist-length names)))
                (define name : (TreeListof Byte)
                  (sal-str-seq (assert
                                (sal-sym-value (treelist-ref names last-idx))
                                sal-str?)))
                (loop (treelist-set names last-idx
                                    (sal-sym (sal-str (add-char name c)))))))
             (sal-sym names))))
        (c (read-char in) (loop (add-char name c))))
      (sal-sym (sal-str name)))))

(: parse:keyword (-> Input-Port sal-str))
(define (parse:keyword in)
  (let loop [(name : (TreeListof Byte) (treelist))]
    (if (continues? in)
      (match-char in 0
        ((? separator?) (sal-str name))
        (c (read-char in) (loop (add-char name c))))
      (sal-str name))))

(: parse:string (-> Input-Port sal-str))
(define (parse:string in)
  (let loop [(text : (TreeListof Byte) (treelist))]
    (match-char in 0
      (#\u22 (read-char in) (sal-str text))
      (#\\
       (read-char in)
       (match-char in 0
         ((and (or #\u22 #\\) c) (read-char in) (loop (add-char text c)))
         (#\n (read-char in) (loop (add-char text #\newline)))
         (#\r (read-char in) (loop (add-char text #\return)))
         (#\t (read-char in) (loop (add-char text #\tab)))
         (#\u (fail)) ; TODO
         (#\x (fail)) ; TODO
         (_ (fail))))
      (#\newline (fail))
      (c (read-char in) (loop (add-char text c))))))

(: parse:expr (-> Input-Port Any))
(define (parse:expr in)
  (match-char in 0
    (#\[ (read-char in) (parse:treelist in))
    (#\{ (read-char in) (parse:dictionary in))
    (#\. (read-char in) (sal-sym (parse:expr in)))
    (#\# (read-char in) (parse:hash in))
    (#\: (read-char in) (parse:keyword in))
    (#\u22 (read-char in) (parse:string in))
    ((or #\' #\` (? separator?)) (fail))
    (_ (parse:identifier in))))

(: sal-read (case-> (-> Any)
                    (Input-Port -> Any)))
(define sal-read
  (case-lambda
    [[] (sal-read (current-input-port))]
    [[in] (parse:whitespace in) (parse:expr in)]))

(: sal-read-file (case-> (-> (TreeListof Any))
                         (-> Input-Port (TreeListof Any))))
(define sal-read-file
  (case-lambda
    ([] (sal-read-file (current-input-port)))
    ([in]
     (let loop [(acc ((inst treelist Any)))]
       (parse:whitespace in)
       (if (continues? in)
         (loop (treelist-add acc (parse:expr in)))
         acc)))))

(: arity-compose : Natural Natural Natural Natural -> (Values Natural Natural))
(define (arity-compose lin lout rin rout)
  (define relative-shift (- lout rin))
  (values (max lin (- lin relative-shift))
          (max rout (+ rout relative-shift))))

(: make-if : Any Any Any -> Any)
(define (make-if test then else)
  (define-values [succ-in succ-out]
    (let-values [([test-in test-out] (sal-arity test))
                 ([then-in then-out] (sal-arity then))]
      (arity-compose test-in test-out then-in then-out)))
  (define-values [else-in else-out] (sal-arity else))
  (define succ-shift (- succ-out succ-in))
  (define else-shift (- else-out else-in))
  (define discards (- else-shift succ-shift))
  (assume (<= 0 discards))
  (sal-if (max succ-in (+ else-in discards))
          (max succ-out else-out)
          discards test then else))

(: default-combiner-syntax :
   (TreeListof Any) (Immutable-HashTable Any Any) Any -> Any)
(define (default-combiner-syntax args _ word)
  (treelist-last (sal-apply args (sal-coerce word (treelist-length args) 1))))

(: combiner-with-body-syntax :
   (TreeListof Any) (Immutable-HashTable Any Any) Any -> Any)
(define (combiner-with-body-syntax args _ word)
  (define-values [in out] (sal-arity word))
  (assume (<= 1 in) (= 1 out))
  (define before-body (sub1 in))
  (treelist-last (sal-apply (treelist-add (treelist-take args before-body)
                                          (treelist-drop args before-body))
                            word)))

(: sal-initial-environment (Immutable-HashTable Any Any))
(define sal-initial-environment
  (make-immutable-hashalw
    (list
      (cons (bytes->sal-str #"_")
        (sal-combiner 1 (sal-id 1)
          (lambda [args _env _word]
            (match (treelist-length args)
              (0 (make-foreign 1 1 sal-id))
              (1
               (define arg (treelist-last args))
               (assume (exact-nonnegative-integer? arg))
               (sal-id arg))
              (_ (fail))))))
      (cons (bytes->sal-str #">")
        (sal-combiner 1 (make-foreign 1 1 make-sal-seq) combiner-with-body-syntax))
      (cons (bytes->sal-str #"==")
        (sal-combiner 1 (make-foreign 1 1 make-sal-par) combiner-with-body-syntax))
      (cons (bytes->sal-str #"eval")
        (sal-combiner 1 (make-foreign 2 1 sal-eval) default-combiner-syntax))
      (cons (bytes->sal-str #"arity") (make-foreign 1 2 sal-arity))
      (cons (bytes->sal-str #"call")
        (sal-combiner 1 (make-foreign 2 1 sal-call) default-combiner-syntax))
      (cons (bytes->sal-str #"if")
        (sal-combiner 1 (make-foreign 3 1 make-if)
          (lambda [args _env _word]
            (define arg-count (treelist-length args))
            (assume (<= 3 arg-count) (odd? arg-count))
            (let loop [(args (treelist-drop-right args 1))
                       (else (treelist-last args))]
              (if (treelist-empty? args)
                else
                (let [(then (treelist-last args))
                      (test (treelist-ref args (- arg-count 2)))]
                  (loop (treelist-drop-right args 2) (make-if test then else)))))))))))
