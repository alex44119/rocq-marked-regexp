(** * Regular Expression Accept Function (RegAccept)
    This file implements `accept` function from:
    "A Play on Regular Expressions" — Fischer, Huch, and Wilke (ICFP 2010).
*)

(** The goal of this file is to construct a computational function
[acceptb (r : regexp) (w : word) : bool] that computes whether a 
given word is accepted by a given regexp *)

(** The function [acceptb] will be similar to [language_of] but only
with fully computable components since we must return a boolean. *)

From Stdlib Require Import Bool List Lia.
From MarkedRegex Require Import Reg Util.
Import ListNotations. 

(** ** Splitting a word in two *)

(** Given a word [w], the goal of this section 
is to generate all possible pairs [(w1, w2)] such 
that [w = w1++w2].

The lemma [splits_iff_valid] shows that the 
function [generate_all_splits] is both sound and exhaustive.
*)

Section DefSplit.

  Context {A : Type}.

  Definition is_valid_split (w : list A) (lr : list A * list A) :=
    fst lr ++ snd lr = w.

  Definition f_split (w : list A) (x : nat) := (firstn x w, skipn x w).

  Definition generate_all_splits (w : list A) :=
    map (f_split w) (seq 0 (length w + 1)).

  Lemma splits_iff_valid (w : list A) (lr : list A * list A):
    is_valid_split w lr <-> In lr (generate_all_splits w).
  Proof.
    split.
    {
      intros. apply in_map_iff. destruct lr as [l r]. exists (length l).
      split.
      - unfold f_split.
        replace w with (l ++ r).
        rewrite firstn_length_concat, skipn_length_concat. 
        reflexivity.
      - apply in_seq.
        split; try lia.
        rewrite <- H. rewrite length_app. simpl. lia.
    }
    {
      intros. unfold generate_all_splits in H.
      apply in_map_iff in H. destruct H as [n [H1 H2]]. 
      unfold f_split in H1. destruct lr as [l r].
      unfold is_valid_split. rewrite <- H1. simpl.
      apply firstn_skipn.
    }
  Qed.

End DefSplit.

(** ** Partitioning a word *)

(** Given a word [w], the goal of this section 
is to generate all possible partitions 
[(w1, w2, ...,  wn)] such that [w = w1++w2++...++wn].

Then, the lemma [splits_iff_valid] shows that the 
function [generate_all_splits] is both sound and exhaustive.
 *)

Section DefParts.

  Context {A : Type}.

  Definition is_valid_parts (w : list A) (ps : list (list A)) : Prop :=
    concat ps = w /\ Forall (fun p => p <> []) ps.

  (** Put [e] at the front of the first block (or create a block). *)
  Definition add_in (e : A) (ps : list (list A)) : list (list A) :=
    match ps with
    | [] => [[e]]
    | h :: t => (e :: h) :: t
    end.

  (** Put [e] in a new block of its own. *)
  Definition add_out (e : A) (ps : list (list A)) : list (list A) :=
    [e] :: ps.

  Fixpoint generate_all_parts (w : list A) : list (list (list A)) :=
    match w with
    | [] => [[]]
    | e :: t =>
        let r := generate_all_parts t in
        map (add_in e) r ++ map (add_out e) r
    end.

  Lemma add_in_valid e w ps :
    is_valid_parts w ps -> is_valid_parts (e :: w) (add_in e ps).
  Proof.
    intros [Hc Hf]. destruct ps as [| h t]; simpl in *.
    - subst w. split; [reflexivity |].
      constructor; [discriminate | constructor].
    - inversion Hf; subst. split.
      + reflexivity.
      + constructor; [discriminate | assumption].
  Qed.

  Lemma add_out_valid e w ps :
    is_valid_parts w ps -> is_valid_parts (e :: w) (add_out e ps).
  Proof.
    intros [Hc Hf]. unfold add_out. split.
    - simpl. rewrite Hc. reflexivity.
    - constructor; [discriminate | assumption].
  Qed.

  (** Decomposition of a valid partition of [e :: w]. *)
  Lemma back_parts e w ps :
    is_valid_parts (e :: w) ps ->
    (exists ps', is_valid_parts w ps' /\ ps = add_in e ps')
    \/ (exists ps', is_valid_parts w ps' /\ ps = add_out e ps').
  Proof.
    intros [Hc Hf]. destruct ps as [| p rest].
    - simpl in Hc. discriminate.
    - inversion Hf as [| ? ? Hp Hrest]; subst.
      destruct p as [| a p'].
      + contradiction.
      + simpl in Hc. injection Hc as Ha Hc'. subst a.
        destruct p' as [| x xs].
        * right. exists rest. split.
          -- split; [simpl in Hc'; assumption | assumption].
          -- reflexivity.
        * left. exists ((x :: xs) :: rest). split.
          -- split.
             ++ simpl. simpl in Hc'. assumption.
             ++ constructor; [discriminate | assumption].
          -- reflexivity.
  Qed.

  Lemma parts_iff_valid (w : list A) (ps : list (list A)) :
    is_valid_parts w ps <-> In ps (generate_all_parts w).
  Proof.
    revert ps. induction w as [| e t IH]; intros ps.
    - simpl. split.
      + intros [Hc Hf]. left.
        destruct ps as [| p rest]; [reflexivity |].
        inversion Hf; subst. simpl in Hc.
        apply app_eq_nil in Hc. destruct Hc as [Hp _].
        contradiction.
      + intros [H | H]; [| contradiction].
        subst. split; [reflexivity | constructor].
    - simpl. rewrite in_app_iff, !in_map_iff. split.
      + intros H. destruct (back_parts _ _ _ H) as
          [[ps' [Hv ->]] | [ps' [Hv ->]]].
        * left. exists ps'. split; [reflexivity |]. apply IH. assumption.
        * right. exists ps'. split; [reflexivity |]. apply IH. assumption.
      + intros [[ps' [<- Hin]] | [ps' [<- Hin]]];
          apply IH in Hin.
        * apply add_in_valid. assumption.
        * apply add_out_valid. assumption.
  Qed.

End DefParts.

Section RegAccept.

  Context {A : Type}.

  Variable EqDec : forall x y : A, {x = y} + {x <> y}.

  Definition eqb (x y : A) : bool :=
    if EqDec x y then true else false.

  Lemma eqb_true_iff
     : forall a b : A, eqb a b = true <-> a = b.
  Proof.
    intros. split.
    - compute. destruct (EqDec a b); auto. intros. inversion H.
    - intro H. rewrite H. compute. destruct (EqDec b b). reflexivity. 
    compute in n. assert (b = b). reflexivity. pose proof (n H0). inversion H1.
  Qed.

  Infix "=?":= eqb (at level 70).

  Fixpoint acceptb (r : regexp) (w : word) : bool :=
    match r with
    | Nil => false
    | Eps =>
        match w with
        | [] => true
        | _  => false
        end
    | Sym a =>
        match w with
        | [b] => eqb a b
        | _   => false
        end
    | Alt r1 r2 =>
        acceptb r1 w || acceptb r2 w
    | Seq r1 r2 =>
        existsb
          (fun lr => acceptb r1 (fst lr) && acceptb r2 (snd lr))
          (generate_all_splits w)
    | Rep r' =>
        existsb
          (fun ws => forallb (fun wi => acceptb r' wi) ws)
          (generate_all_parts w)
    end.


  Theorem accept_correct (r : regexp) (w : word) 
      : acceptb r w = true <-> language_of r w.
  Proof.
    revert w.
    induction r; intro w; simpl.
    - split; intros H; exfalso;inversion H.
    - destruct w; simpl.
      + split; intro; constructor.
      + split; intro H; discriminate H.
    - destruct w as [|b w']; simpl.
      + split; intro H; discriminate H.
      + destruct w' as [|c w'']; simpl.
        * rewrite eqb_true_iff.
          split.
          -- intro H; subst; constructor.
          -- intro H; inversion H; subst; reflexivity.
        * split; intro H; discriminate H.
    - rewrite Bool.orb_true_iff.
      split.
      + intros [H | H].
        * apply IHr1 in H. left; assumption.
        * apply IHr2 in H. right; assumption.
      + intros [H | H].
        * left; apply IHr1; assumption.
        * right; apply IHr2; assumption.
    - split.
      + intro H.
        apply existsb_exists in H.
        destruct H as [s [Hs Hs_true]].
        destruct s as [w1 w2]. simpl in *.
        apply andb_true_iff in Hs_true.
        destruct Hs_true as [H1 H2].
        exists w1, w2.
        split.
        * symmetry. pose proof ((proj2 (splits_iff_valid w (w1, w2))) Hs).
        exact H.
        * split.
          -- apply IHr1; exact H1.
          -- apply IHr2; exact H2.
      + intro H.
        destruct H as [w1 [w2 [Hw [H1 H2]]]].
        apply existsb_exists.
        symmetry in Hw.
        exists (w1, w2).
        split.
        * apply (proj1 (splits_iff_valid w (w1, w2))).
          exact Hw.
        * simpl.
          apply andb_true_iff.
          split.
          -- apply IHr1; exact H1.
          -- apply IHr2; exact H2.
    - split.
      + intro H.
        apply existsb_exists in H.
        destruct H as [p [Hp_in Hp_true]].
        pose proof (proj2 (parts_iff_valid w _) Hp_in) as Hp_in_bis.
        destruct Hp_in_bis.

        rewrite forallb_forall in Hp_true.

        exists p.
        split.
        * exact H.
        * intros wi Hwi.
          apply IHr.
          apply Hp_true.
          exact Hwi.
      + intro H. apply existsb_exists. destruct H as [ws [Hconcat Hlang]].
        pose proof (concat_clean A w ws Hconcat).
        destruct X as [ws' [H1 [H2 H3]]].
        exists ws'. split.
        * apply (proj1 (parts_iff_valid w ws')).
          exact (conj H1 H2).
        * apply forallb_forall. intros wi Hwi.
          apply IHr. apply Hlang.
          apply ((proj1 (Forall_forall _ _)) H3).
          exact Hwi.
  Qed.
  
  Definition accept_dec (r : Reg) (w : list A)
      : { language_of r w } + { ~ language_of r w }.
  Proof.
    destruct (acceptb r w) eqn:Hb.
    - left.
      apply accept_correct.
      exact Hb.
    - right.
      intro Hlang.
      apply accept_correct in Hlang.
      rewrite Hb in Hlang.
      discriminate.
  Defined.

End RegAccept.