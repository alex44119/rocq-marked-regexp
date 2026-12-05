
type bool =
| True
| False

type nat =
| O
| S of nat

type ('a, 'b) prod =
| Pair of 'a * 'b

type 'a list =
| Nil
| Cons of 'a * 'a list

(** val length : 'a1 list -> nat **)

let rec length = function
| Nil -> O
| Cons (_, l') -> S (length l')

(** val app : 'a1 list -> 'a1 list -> 'a1 list **)

let rec app l m =
  match l with
  | Nil -> m
  | Cons (a, l1) -> Cons (a, (app l1 m))

type 'a sig0 = 'a
  (* singleton inductive, whose constructor was exist *)

type sumbool =
| Left
| Right

(** val add : nat -> nat -> nat **)

let rec add n m =
  match n with
  | O -> m
  | S p -> S (add p m)

(** val map : ('a1 -> 'a2) -> 'a1 list -> 'a2 list **)

let rec map f = function
| Nil -> Nil
| Cons (a, l0) -> Cons ((f a), (map f l0))

(** val seq : nat -> nat -> nat list **)

let rec seq start = function
| O -> Nil
| S len0 -> Cons (start, (seq (S start) len0))

(** val firstn : nat -> 'a1 list -> 'a1 list **)

let rec firstn n l =
  match n with
  | O -> Nil
  | S n0 ->
    (match l with
     | Nil -> Nil
     | Cons (a, l0) -> Cons (a, (firstn n0 l0)))

(** val skipn : nat -> 'a1 list -> 'a1 list **)

let rec skipn n l =
  match n with
  | O -> l
  | S n0 -> (match l with
             | Nil -> Nil
             | Cons (_, l0) -> skipn n0 l0)

(** val existsb : ('a1 -> bool) -> 'a1 list -> bool **)

let rec existsb f = function
| Nil -> False
| Cons (a, l0) -> (match f a with
                   | True -> True
                   | False -> existsb f l0)

(** val forallb : ('a1 -> bool) -> 'a1 list -> bool **)

let rec forallb f = function
| Nil -> True
| Cons (a, l0) -> (match f a with
                   | True -> forallb f l0
                   | False -> False)

type 'a reg =
| Eps
| Sym of 'a
| Alt of 'a reg * 'a reg
| Seq of 'a reg * 'a reg
| Rep of 'a reg

type 'a valid_split = ('a list, 'a list) prod

(** val f_split : 'a1 list -> nat -> 'a1 valid_split **)

let f_split l x =
  Pair ((firstn x l), (skipn x l))

type 'a splits_result = 'a valid_split list

(** val splits : 'a1 list -> 'a1 splits_result **)

let splits l =
  map (f_split l) (seq O (add (length l) (S O)))

type 'a valid_ps = 'a list list

(** val ps_empty : 'a1 valid_ps **)

let ps_empty =
  Nil

(** val ps_singleton : 'a1 -> 'a1 valid_ps **)

let ps_singleton e =
  Cons ((Cons (e, Nil)), Nil)

(** val add_in : 'a1 list -> 'a1 -> 'a1 valid_ps -> 'a1 valid_ps **)

let add_in _ e = function
| Nil -> ps_singleton e
| Cons (l, l0) -> Cons ((Cons (e, l)), l0)

(** val add_out : 'a1 list -> 'a1 -> 'a1 valid_ps -> 'a1 valid_ps **)

let add_out _ e ps =
  Cons ((Cons (e, Nil)), ps)

type 'a parts_result = 'a valid_ps list

(** val extend : 'a1 -> 'a1 list -> 'a1 parts_result -> 'a1 parts_result **)

let extend e l result =
  match l with
  | Nil -> Cons ((ps_singleton e), Nil)
  | Cons (a, l0) ->
    app (map (add_in (Cons (a, l0)) e) result)
      (map (add_out (Cons (a, l0)) e) result)

(** val parts_result_empty : 'a1 parts_result **)

let parts_result_empty =
  Cons (ps_empty, Nil)

(** val parts : 'a1 list -> 'a1 parts_result **)

let rec parts = function
| Nil -> parts_result_empty
| Cons (h, t) -> let prec_parts = parts t in extend h t prec_parts

(** val eqb : ('a1 -> 'a1 -> sumbool) -> 'a1 -> 'a1 -> bool **)

let eqb eqDec x y =
  match eqDec x y with
  | Left -> True
  | Right -> False

(** val acceptb : ('a1 -> 'a1 -> sumbool) -> 'a1 reg -> 'a1 list -> bool **)

let rec acceptb eqDec r w =
  match r with
  | Eps -> (match w with
            | Nil -> True
            | Cons (_, _) -> False)
  | Sym a ->
    (match w with
     | Nil -> False
     | Cons (b, l) ->
       (match l with
        | Nil -> eqb eqDec a b
        | Cons (_, _) -> False))
  | Alt (r1, r2) ->
    (match acceptb eqDec r1 w with
     | True -> True
     | False -> acceptb eqDec r2 w)
  | Seq (r1, r2) ->
    let ss = splits w in
    existsb (fun s ->
      let Pair (w1, w2) = s in
      (match acceptb eqDec r1 w1 with
       | True -> acceptb eqDec r2 w2
       | False -> False))
      ss
  | Rep r' ->
    let ps = parts w in
    existsb (fun p -> forallb (fun wi -> acceptb eqDec r' wi) p) ps
