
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

val length : 'a1 list -> nat

val app : 'a1 list -> 'a1 list -> 'a1 list

type 'a sig0 = 'a
  (* singleton inductive, whose constructor was exist *)

type sumbool =
| Left
| Right

val add : nat -> nat -> nat

val map : ('a1 -> 'a2) -> 'a1 list -> 'a2 list

val seq : nat -> nat -> nat list

val firstn : nat -> 'a1 list -> 'a1 list

val skipn : nat -> 'a1 list -> 'a1 list

val existsb : ('a1 -> bool) -> 'a1 list -> bool

val forallb : ('a1 -> bool) -> 'a1 list -> bool

type 'a reg =
| Eps
| Sym of 'a
| Alt of 'a reg * 'a reg
| Seq of 'a reg * 'a reg
| Rep of 'a reg

type 'a valid_split = ('a list, 'a list) prod

val f_split : 'a1 list -> nat -> 'a1 valid_split

type 'a splits_result = 'a valid_split list

val splits : 'a1 list -> 'a1 splits_result

type 'a valid_ps = 'a list list

val ps_empty : 'a1 valid_ps

val ps_singleton : 'a1 -> 'a1 valid_ps

val add_in : 'a1 list -> 'a1 -> 'a1 valid_ps -> 'a1 valid_ps

val add_out : 'a1 list -> 'a1 -> 'a1 valid_ps -> 'a1 valid_ps

type 'a parts_result = 'a valid_ps list

val extend : 'a1 -> 'a1 list -> 'a1 parts_result -> 'a1 parts_result

val parts_result_empty : 'a1 parts_result

val parts : 'a1 list -> 'a1 parts_result

val eqb : ('a1 -> 'a1 -> sumbool) -> 'a1 -> 'a1 -> bool

val acceptb : ('a1 -> 'a1 -> sumbool) -> 'a1 reg -> 'a1 list -> bool
