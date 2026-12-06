From Stdlib Require Import Setoid.
From Stdlib Require Import Morphisms.
From Stdlib Require Import Program.Basics.
From Stdlib Require Import ClassicalFacts.

Unset Printing Records.

From Ordinal Require Import Defs.
From Ordinal Require Import Operators.
From Ordinal Require Import Arith.
From Ordinal Require Import Fixpoints.
From Ordinal Require Import VeblenDefs.
From Ordinal Require Import Classical.
From Ordinal Require Enumerate.
From Ordinal Require VeblenClassical.

(** We say that a function is Scott continuous if it
    preserves all nonempty directed suprema of complete ordinals. *)
Definition scott_continuous (s:Ord -> Ord) :=
  forall A (f:A -> Ord) (a0:A),
    directed A f ->
    (forall a, complete (f a)) ->
    s (supOrd f) ≤ supOrd (fun i:A => s (f i)).

Record normal_function (f:Ord -> Ord) :=
  NormalFunction
  { normal_monotone   : forall x y, x ≤ y -> f x ≤ f y
  ; normal_increasing : forall x y, complete y -> x < y -> f x < f y
  ; normal_continuous : scott_continuous f
  ; normal_complete   : forall x, complete x -> complete (f x)
  ; normal_nonzero    : forall x, 0 < f x
  }.

Global Hint Resolve normal_monotone normal_complete normal_nonzero: ord.

(** ** Scott continuity and strong continuity

    Strong continuity (preserving all inhabited suprema) implies Scott
    continuity (preserving directed suprema of complete ordinals),
    constructively.  Classically every family is directed and every
    ordinal is complete, so the two coincide for every function, and the
    normal functions of this file are exactly those of
    [VeblenClassical] ([normal_function_classical_iff]). *)

Lemma strongly_scott_continuous s : strongly_continuous s -> scott_continuous s.
Proof. intros H A f a0 _ _. exact (H A f a0). Qed.

Lemma classical_directed (EM:excluded_middle) A (f:A -> Ord) : directed A f.
Proof.
  intros a1 a2.
  destruct (classical.order_total EM (f a1) (f a2)) as [H|H].
  - exists a2. split; auto with ord.
  - exists a1. split; auto with ord.
Qed.

Theorem scott_strongly_continuous_EM (EM:excluded_middle) s :
  scott_continuous s <-> strongly_continuous s.
Proof.
  split; [|apply strongly_scott_continuous].
  intros H A f a0. apply (H A f a0).
  - apply classical_directed; auto.
  - intro a. apply (classical.ord_complete EM).
Qed.

Theorem normal_function_classical_iff (EM:excluded_middle) f :
  normal_function f <-> VeblenClassical.normal_function f.
Proof.
  pose proof (classical.ord_complete EM) as HC.
  split.
  - intros [Hm Hi Hc Hcomp Hz]. constructor; auto.
    apply scott_strongly_continuous_EM; auto.
  - intros [Hm Hi Hc Hz]. constructor; auto.
    apply strongly_scott_continuous; auto.
Qed.

Lemma normal_inflationary (f:Ord -> Ord) :
  normal_function f ->
  forall x, complete x -> x <= f x.
Proof.
  intro H.
  induction x as [X g Hx]. intro Hc.
  rewrite ord_le_unfold; intro x; simpl.
  rewrite (Hx x).
  * apply normal_increasing; auto.
    apply (strict_sup_lt (ord X g)).
  * apply Hc.
Qed.

Lemma strict_sup_normal_complete : forall (x:Ord) (f:Ord -> Ord),
    normal_function f ->
    complete x ->
    complete (@strictSupOrd x f).
Proof.
  intros.
  apply strict_sup_complete.
  intros; apply normal_complete; auto.
  apply complete_subord; auto.
  intros; apply directed_monotone; auto.
  intros; apply normal_monotone; auto.
  destruct x as [X g]; simpl in *; intuition.
Qed.

Lemma addOrd_normal: 
  forall x,
    0 < x ->
    complete x ->
    normal_function (addOrd x).
Proof.
  intros.
  constructor; auto with ord.
  - intros. apply addOrd_increasing; auto.
  - hnf; intros. apply addOrd_continuous; auto.
  - intros. apply ord_lt_le_trans with x; auto with ord.
Qed.
Global Hint Resolve addOrd_normal: ord.

Lemma onePlus_complete x : complete x -> complete (1 + x).
Proof.
  intros; apply addOrd_complete; auto.
  apply succ_complete; apply zero_complete.
Qed.

Lemma onePlus_normal : normal_function (addOrd 1).
Proof.
  auto with ord.
Qed.

Lemma onePlus_nonzero : forall x, 0 < 1+x.
Proof.
  intros.
  rewrite <- addOrd_le1. apply succ_lt.
Qed.

Theorem onePlus_least f :
  (forall x y, x < y -> f x < f y) ->
  (forall x, 0 < f x) ->
  forall x, 1+x <= f x.
Proof.
  intros.
  induction x using ordinal_induction.
  rewrite addOrd_unfold.
  apply lub_least.
  apply succ_least; auto.
  apply sup_least. intro i.
  apply succ_least.
  rewrite (H1 (x i)).
  apply H; auto.
  apply index_lt.
  apply index_lt.
Qed.

Theorem onePlus_least_normal f :
    normal_function f ->
    forall x, complete x -> 1+x <= f x.
Proof.
  intros.
  induction x using ordinal_induction.
  rewrite addOrd_unfold.
  apply lub_least.
  apply succ_least.
  apply normal_nonzero; auto.
  apply sup_least. intro i.
  apply succ_least.
  rewrite (H1 (x i)).
  apply normal_increasing; auto.
  apply index_lt.
  apply index_lt.
  apply complete_subord. auto.
Qed.

Lemma onePlus_finite : forall n, natOrdSize n < 1 + natOrdSize n.
Proof.
  induction n; simpl.
  rewrite addOrd_zero_r.
  apply succ_lt.
  rewrite addOrd_succ.
  apply succ_trans.
  apply succ_least.
  auto.
Qed.

Lemma powOmega_normal : normal_function powOmega.
Proof.
  apply NormalFunction.
  + apply expOrd_monotone.
  + intros; apply powOmega_increasing; auto.
  + red; intros A f a0 Hd Hc; apply (expOrd_continuous ω A f a0).
  + unfold powOmega. intros; apply expOrd_complete; auto.
    * apply (index_lt ω 0%nat).
    * apply omega_complete.
  + unfold powOmega. intros.
    apply expOrd_nonzero.
Qed.

Global Hint Resolve onePlus_normal onePlus_finite powOmega_normal : ord.

(* We say a function f enumerates a class of ordinals P if
   f x is the least element of P that is strictly above
   all f y for y < x. *)
Record enumerates (f:Ord -> Ord) (P:Ord -> Prop) : Prop :=
  Enumerates
    { enumerates_included   : forall x, complete x -> P (f x);
      enumerates_monotone   : forall x y, x ≤ y -> f x ≤ f y;
      enumerates_increasing : forall x y, complete y -> x < y -> f x < f y;
      enumerates_least      : forall x z, complete x -> complete z ->
                                          P z -> (forall y, y < x -> f y < z) -> f x ≤ z
    }.

(* We say x is a critical ordinal for β when
   x is a fixpoint for (veblen α) whenever α < β.
 *)
Definition critical_ordinal f (β:Ord) (x:Ord) : Prop :=
  forall α, complete α -> α < β -> x ≈ veblen f α x.

Definition strongly_critical_ordinal f (β:Ord) : Prop :=
  β > 0 /\ complete β /\ critical_ordinal f β β.

(** * Fixpoints of normal functions *)
Section normal_fixpoints.
  Variable f : Ord -> Ord.

  Lemma fixOrd_continuous :
    (forall x y, x <= y -> f x <= f y) ->
    (forall x, complete x -> complete (f x)) ->
    scott_continuous f ->
    scott_continuous (fixOrd f).
  Proof.
    red; simpl; intros Hf1 Hf2 Hf3 A g a0 Hd Hg.
    unfold fixOrd at 1.
    apply sup_least. intro i.
    apply ord_le_trans with (supOrd (fun a => iter_f f (g a) i)).
    - induction i.
      + simpl. reflexivity.
      + simpl.
        eapply ord_le_trans.
        * apply Hf1. apply IHi.
        * apply Hf3; auto.
          intros a1 a2.
          destruct (Hd a1 a2) as [a' [Ha1 Ha2]].
          exists a'. split; apply iter_f_monotone; auto.
          intros. apply iter_f_complete; auto.
    - apply sup_least. intro a.
      rewrite <- (sup_le _ _ a).
      unfold fixOrd.
      apply sup_le.
  Qed.

  Lemma directed_iter_f base :
    (forall x, complete x -> x <= f x) ->
    (forall x y, x <= y -> f x <= f y) ->
    (forall x, complete x -> complete (f x)) ->
    complete base ->
    directed nat (iter_f f base).
  Proof.
    intros. intros i j. exists (Nat.max i j).
    split; apply iter_f_index_monotone; auto.
    + apply PeanoNat.Nat.le_max_l.
    + apply PeanoNat.Nat.le_max_r.
  Qed.

  Lemma normal_fix_complete base :
    complete base ->
    (forall x, complete x -> x <= f x) ->
    (forall x y, x <= y -> f x <= f y) ->
    (forall x, complete x -> complete (f x)) ->
    complete (fixOrd f base).
  Proof.
    intros Hbase Hf1 Hf2 Hf3.
    unfold fixOrd.
    apply sup_complete; auto.
    - intros; apply iter_f_complete; auto.
    - apply directed_iter_f; auto.
    - assert (Hc' : complete (f base)).
      { apply Hf3; auto. }
      destruct (complete_zeroDec base Hbase).
      + destruct (complete_zeroDec (f base) Hc').
        * right. intro i.
          revert H H0. clear -Hf1 Hf2 Hbase. revert base Hbase.
          induction i; simpl; intros; auto.
          transitivity (f base); auto.
          apply Hf2; auto.
          rewrite IHi; auto.
          apply zero_least.
        * left.
          exists 1%nat. simpl.
          auto.
      + left.
        exists 0%nat. simpl. auto.
  Qed.

  Hypothesis Hnormal : normal_function f.

  Lemma normal_prefixpoint : forall base, complete base -> f (fixOrd f base) ≤ fixOrd f base.
  Proof.
    intros.
    apply ord_le_trans with (supOrd (fun i => f (iter_f f base i))).
    - apply (normal_continuous _ Hnormal nat (iter_f f base) 0%nat).
      apply directed_iter_f; auto.
      apply normal_inflationary; auto.
      apply normal_monotone; auto.
      apply normal_complete; auto.
      intro i; apply iter_f_complete; auto.
      apply normal_complete; auto.
    - apply sup_least. intro i.
      unfold fixOrd.
      apply (sup_le _ (iter_f f base) (S i)).
  Qed.

  Lemma normal_fixpoint : forall base, complete base -> fixOrd f base ≈ f (fixOrd f base).
  Proof.
    intros; split.
    - apply normal_inflationary; auto.
      apply normal_fix_complete; auto.
      + apply normal_inflationary; auto.
      + apply normal_monotone; auto.
      + apply normal_complete; auto.
    - apply normal_prefixpoint; auto.
  Qed.

  Lemma normal_fix_least : forall base z, complete z -> base ≤ z -> f z ≤ z -> fixOrd f base ≤ z.
  Proof.
    intros.
    unfold fixOrd.
    apply sup_least.
    intro i; induction i; simpl; auto.
    apply ord_le_trans with (f z); auto.
    apply normal_monotone; auto.
  Qed.

End normal_fixpoints.

Add Parametric Morphism f (Hf:normal_function f) : (fixOrd f)
  with signature ord_le ++> ord_le as normal_fix_le_mor.
Proof.
  apply fixOrd_monotone; auto.
  apply normal_monotone; auto.
Qed.

Add Parametric Morphism f (Hf:normal_function f) : (fixOrd f)
  with signature ord_eq ==> ord_eq as normal_fix_eq_mor.
Proof.
  unfold ord_eq; intuition; apply fixOrd_monotone; auto;
      apply normal_monotone; auto.
Qed.

Lemma enum_are_fixpoints f :
  normal_function f ->
  forall x, complete x -> enum_fixpoints f x ≈ f (enum_fixpoints f x).
Proof.
  intros Hf x Hc.
  destruct x as [X g]; simpl.
  apply normal_fixpoint; auto.
  apply strict_sup_complete.
  - intros. apply enum_fixpoints_complete; auto.
    + apply normal_inflationary; auto.
    + apply normal_monotone; auto.
    + apply normal_complete; auto.
    + apply Hc.
  - intros b1 b2. destruct (complete_directed _ Hc b1 b2) as [b' [Hb1 HB2]].
    exists b'. split; apply enum_fixpoints_monotone; auto.
    apply normal_monotone; auto.
    apply normal_monotone; auto.
  - apply Hc.
Qed.

Lemma enum_fixpoints_zero f :
  normal_function f ->
  enum_fixpoints f zeroOrd ≈ fixOrd f zeroOrd.
Proof.
  simpl.
  split; apply fixOrd_monotone; auto.
  - apply normal_monotone; auto.
  - rewrite ord_le_unfold; simpl; intuition.
  - apply normal_monotone; auto.
  - rewrite ord_le_unfold; simpl; intuition.
Qed.

Lemma enum_fixpoints_succ f x :
  enum_fixpoints f (succOrd x) ≈ fixOrd f (succOrd (enum_fixpoints f x)).
Proof.
  simpl; intros. reflexivity.
Qed.

Lemma enum_fixpoints_cont f :
  normal_function f ->
  scott_continuous (enum_fixpoints f).
Proof.
  intros Hf A g a0 Hd Hc.
  simpl.
  apply normal_fix_least; auto.
  - apply sup_complete.
    + intros; apply enum_fixpoints_complete; auto.
      * apply normal_inflationary; auto.
      * apply normal_monotone; auto.
      * apply normal_complete; auto.
    + intros a1 a2. destruct (Hd a1 a2) as [a' [Ha1 Ha2]].
      exists a'.
      split; apply enum_fixpoints_monotone; auto.
      apply normal_monotone; auto.
      apply normal_monotone; auto.
    + left. exists a0.
      rewrite enum_are_fixpoints; auto.
      apply normal_nonzero; auto.
  - rewrite ord_le_unfold.
    simpl.
    intros [a i]. simpl.
    rewrite <- (sup_le _ _ a).
    apply enum_fixpoints_increasing; auto with ord.
  - rewrite (normal_continuous f Hf A (fun i => enum_fixpoints f (g i)) a0).
    + apply sup_least. simpl; intros.
      rewrite <- enum_are_fixpoints; auto.
      rewrite <- (sup_le _ _ a).
      auto with ord.
    + intros a1 a2. destruct (Hd a1 a2) as [a' [??]].
      exists a'. split; apply enum_fixpoints_monotone; auto.
      apply normal_monotone; auto.
      apply normal_monotone; auto.
    + intro; apply enum_fixpoints_complete; auto.
      * apply normal_inflationary; auto.
      * apply normal_monotone; auto.
      * apply normal_complete; auto.
Qed.

Lemma enum_fixpoints_normal f :
  normal_function f ->
  normal_function (enum_fixpoints f).
Proof.
  intros; constructor.
  - apply enum_fixpoints_monotone; auto with ord.
  - intros; apply enum_fixpoints_increasing; auto with ord.
  - apply enum_fixpoints_cont; auto.
  - apply enum_fixpoints_complete; auto with ord.
    apply normal_inflationary; auto.
  - intros.
    destruct x as [X g].
    simpl.
    unfold fixOrd.
    rewrite <- (sup_le _ _ 1%nat).
    simpl.
    auto with ord.
Qed.

Lemma enum_least f :
  normal_function f ->
  forall (x z:Ord),
    complete z ->
    f z ≤ z ->
    (forall x', x' < x -> enum_fixpoints f x' < z) ->
    enum_fixpoints f x ≤ z.
Proof.
  intro Hf.
  induction x as [B g Hx]. simpl; intros.
  apply normal_fix_least; auto.
  rewrite ord_le_unfold; simpl; intros.
  apply H1.
  apply strict_sup_lt.
Qed.

Lemma enum_least' f :
  normal_function f ->
  forall (x z:Ord),
    complete x ->
    complete z ->
    f z ≤ z ->
    (forall x', complete x' -> x' < x -> enum_fixpoints f x' < z) ->
    enum_fixpoints f x ≤ z.
Proof.
  intro Hf.
  induction x as [B g Hx]. simpl; intros.
  apply normal_fix_least; auto.
  rewrite ord_le_unfold; simpl; intros.
  apply H2.
  apply H.
  apply strict_sup_lt.
Qed.

Lemma enum_fixpoints_func_mono f g
      (Hf: normal_function f)
      (Hg: normal_function g) :
  (forall x, complete x -> f x ≤ g x) ->
  (forall x, complete x -> enum_fixpoints f x ≤ enum_fixpoints g x).
Proof.
  intros.
  induction x as [A q Hx]; simpl.
  unfold fixOrd.
  apply sup_ord_le_morphism. intro i.
  transitivity (iter_f f (ord A (fun b : A => enum_fixpoints g (q b))) i).
  - apply iter_f_monotone; auto.
    apply normal_monotone; auto.
    rewrite ord_le_unfold; simpl; intro a.
    rewrite ord_lt_unfold; simpl; exists a.
    apply Hx. apply H0.
  - induction i; simpl; auto with ord.
    etransitivity.
    apply normal_monotone; [ auto | apply IHi ].
    apply H.
    apply iter_f_complete; auto.
    simpl; intuition.
    + hnf; intros.
      destruct (complete_directed _ H0 a1 a2) as [a' [??]].
      exists a'.
      split; apply enum_fixpoints_monotone; auto.
      apply normal_monotone; auto.
      apply normal_monotone; auto.
    + simpl in H0; intuition.
    + apply enum_fixpoints_complete; auto.
      intros; apply normal_inflationary; auto.
      intros; apply normal_monotone; auto.
      intros; apply normal_complete; auto.
      apply H0.
    + apply normal_complete; auto.
Qed.

Lemma enum_fixpoints_func_mono' f g
      (Hf: normal_function f)
      (Hg: normal_function g) :
  (forall x, complete x -> fixOrd f x ≤ fixOrd g x) ->
  (forall x, complete x -> enum_fixpoints f x ≤ enum_fixpoints g x).
Proof.
  intros.
  induction x as [A q Hx]; simpl.
  rewrite H; auto with ord.
  apply fixOrd_monotone; auto with ord.
  rewrite ord_le_unfold; simpl; intro a.
  rewrite ord_lt_unfold; simpl. exists a.
  apply Hx; auto.
  apply H0.
  apply (strict_sup_normal_complete (ord A q)); auto.
  apply enum_fixpoints_normal; auto.
Qed.


Add Parametric Morphism f (Hf:normal_function f) : (enum_fixpoints f)
  with signature ord_le ++> ord_le  as enum_fixpoint_le_mor.
Proof.
  apply enum_fixpoints_monotone; auto.
  apply normal_monotone. auto.
Qed.

Add Parametric Morphism f (Hf:normal_function f) : (enum_fixpoints f)
  with signature ord_eq ==> ord_eq  as enum_fixpoint_eq_mor.
Proof.
  unfold ord_eq; intuition; apply enum_fixpoints_monotone; auto.
  apply normal_monotone. auto.
  apply normal_monotone. auto.
Qed.

Lemma ε_normal: normal_function ε.
Proof.
  unfold ε. apply enum_fixpoints_normal; auto with ord.
Qed.

Global Hint Resolve enum_fixpoints_normal ε_normal: ord.

Section veblen.
  Variable f : Ord -> Ord.
  Hypothesis f_normal : normal_function f.

  Lemma veblen_nonzero (β:Ord) (y:Ord) :
    0 < veblen f β y.
  Proof.
    rewrite veblen_unroll.
    rewrite <- lub_le1.
    apply normal_nonzero; auto.
  Qed.

  Lemma veblen_unroll_nonzero (β:Ord) (y:Ord) : complete y ->
    zeroOrd < β -> veblen f β y ≈ boundedSup β (fun α => fixOrd (veblen f α) (strictSupOrd (fun x => veblen f β (y x)))).
  Proof.
    destruct β as [B g].
    intros Hc H; split.
    rewrite ord_lt_unfold in H.
    destruct H as [b Hb]. simpl in *.
    - rewrite veblen_unroll.
      apply lub_least.
      + simpl.
        unfold boundedSup.
        rewrite <- (sup_le _ _ b).
        unfold fixOrd.
        rewrite <- (sup_le _ _ 1%nat).
        simpl.
        rewrite veblen_unroll.
        rewrite <- lub_le1.
        apply normal_monotone; auto.
        destruct y as [Y h]. simpl.
        rewrite ord_le_unfold.
        simpl; intro q.
        rewrite ord_lt_unfold. simpl.
        exists q.
        rewrite veblen_unroll.
        rewrite <- lub_le1.
        apply normal_inflationary; auto.
        apply Hc.
      + reflexivity.
    - rewrite veblen_unroll.
      apply lub_le2.
  Qed.

  Lemma veblen_inflationary (β:Ord) : forall x, complete x -> x ≤ veblen f β x.
  Proof.
    intro x.
    rewrite veblen_unroll.
    rewrite <- lub_le1.
    apply normal_inflationary. auto.
  Qed.

  Lemma veblen_complete :
    (forall x, complete x -> complete (f x)) ->
    forall β, complete β -> forall x, complete x -> complete (veblen f β x).
  Proof.
    intro Hf.
    induction β as [B g Hβ]; intro Hc1.
    induction x as [X h Hx]; intro Hc2.
    rewrite veblen_unroll.
    unfold boundedSup.
    assert (Hsup : complete (supOrd
         (fun i : B =>
          fixOrd (veblen f (g i))
            (strictSupOrd (fun x : ord X h => veblen f (ord B g) (ord X h x)))))).
    { destruct Hc2 as [H1 [H2 H3]].
      apply sup_complete.
      - intro b. apply normal_fix_complete.
        + simpl. repeat split; auto.
          intros x1 x2. destruct (H1 x1 x2) as [x' [Hx'1 Hx'2]].
          exists x'. split; apply veblen_monotone; auto.
          apply normal_monotone; auto.
          apply normal_monotone; auto.
        + intros; apply veblen_inflationary; auto.
        + apply veblen_monotone.
          apply normal_monotone; auto.
        + simpl; intros.
          apply Hβ; auto.
          apply Hc1.
      - intros b1 b2.
        destruct Hc1 as [Hc1 [Hc2 Hc3]].
        destruct (Hc1 b1 b2) as [b' [Hb1 Hb2]].
        exists b'; simpl.
        split; unfold fixOrd; apply sup_ord_le_morphism; intro i;
          apply iter_f_monotone_func; auto.
        + intros; apply veblen_monotone_first; auto.
          apply normal_monotone; auto.
        + intros; apply veblen_monotone; auto.
          apply normal_monotone; auto.
        + intros; apply veblen_monotone_first; auto.
          apply normal_monotone; auto.
        + intros; apply veblen_monotone; auto.
          apply normal_monotone; auto.
      - destruct Hc1 as [Hc1 [Hc2 Hc3]].
        destruct Hc2 as [[b]|Hc2].
        + left. exists b.
          unfold fixOrd.
          rewrite <- (sup_le _ _ 1%nat); simpl.
          rewrite veblen_unroll.
          rewrite <- lub_le1.
          apply ord_lt_le_trans with (f 0); auto.
          apply normal_nonzero; auto.
          apply normal_monotone; auto.
          apply zero_least.
        + right. intro b. elim Hc2. exact (inhabits b).
    }
    destruct (complete_zeroDec _ Hc1).
    - apply lub_complete1; auto.
      apply sup_least; intro b.
      destruct (ord_le_subord _ _ H b) as [[] _].
    - apply lub_complete2; auto.
      rewrite ord_lt_unfold in H.
      destruct H as [b _].
      rewrite <- (sup_le _ _ b).
      unfold fixOrd.
      rewrite <- (sup_le _ _ 1%nat); simpl.
      rewrite veblen_unroll.
      rewrite <- lub_le1.
      apply normal_monotone; auto.
      rewrite ord_le_unfold; intro x; simpl.
      rewrite ord_lt_unfold; exists x. simpl.
      apply veblen_inflationary.
      apply Hc2.
  Qed.

  Lemma veblen_increasing0 : forall x y, complete y -> x < y -> veblen f 0 x < veblen f 0 y.
  Proof.
    intros.
    apply ord_le_lt_trans with (f x).
    { rewrite veblen_unroll.
      apply lub_least; auto with ord.
      apply sup_least. intros []. }
    apply ord_lt_le_trans with (f y).
    apply normal_increasing; auto.
    rewrite veblen_unroll; auto with ord.
  Qed.

  Lemma veblen_increasing_nonzero (β:Ord) : 0 < β -> forall x y, x < y -> veblen f β x < veblen f β y.
  Proof.
    intros.
    rewrite (veblen_unroll f β y).
    rewrite <- lub_le2.
    rewrite ord_lt_unfold in H.
    destruct H as [b Hb].
    destruct β as [B g]. simpl.
    rewrite <- (sup_le _ _ b).
    unfold fixOrd.
    rewrite <- (sup_le _ _ 0%nat).
    simpl.
    rewrite ord_lt_unfold in H0.
    destruct H0 as [q Hq].
    rewrite ord_lt_unfold. simpl.
    exists q.
    apply veblen_monotone; auto.
    apply normal_monotone; auto.
  Qed.

  Lemma veblen_increasing (β:Ord) :
    complete β ->
    forall x y, complete y -> x < y -> veblen f β x < veblen f β y.
  Proof.
    intro Hβ.
    destruct (complete_zeroDec β); auto.
    - intros.
      apply ord_le_lt_trans with (veblen f 0 x).
      apply veblen_monotone_first; auto.
      apply normal_monotone; auto.
      apply ord_lt_le_trans with (veblen f 0 y).
      apply veblen_increasing0; auto.
      apply veblen_monotone_first; auto.
      apply normal_monotone; auto.
      apply zero_least.
    - intros. apply veblen_increasing_nonzero; auto.
  Qed.

  Lemma veblen_lt_lemma β : zeroOrd < β -> forall x q,
     complete x ->
     q < veblen f β x ->
     exists a, a < β /\ exists n,
         q < iter_f (veblen f a) (strictSupOrd (fun i => veblen f β (x i))) n.
  Proof.
    intros Hb x q Hc H.
    rewrite veblen_unroll_nonzero in H; auto.
    destruct β as [B g]. simpl in H.
    rewrite ord_lt_unfold in H.
    simpl in H.
    destruct H as [[b [n z]] Hq].
    simpl in *.
    exists (g b). split; [ apply (index_lt (ord B g)) | ].
    exists n.
    rewrite ord_lt_unfold. simpl. exists z. auto.
  Qed.

  Lemma veblen_fixpoints_aux (β:Ord) (Hcomplete : complete β) :
      (forall y, y < β -> complete y -> scott_continuous (veblen f y)) ->
      forall α x, α < β -> complete α -> complete x -> veblen f α (veblen f β x) ≤ veblen f β x.
  Proof.
    intros Hcont a x H Hac Hxc.
    rewrite (veblen_unroll f a).
    apply lub_least.
    - transitivity (f (boundedSup β (fun α => fixOrd (veblen f α) (strictSupOrd (fun i => veblen f β (x i)))))).
      + apply normal_monotone; auto.
        rewrite (veblen_unroll_nonzero); auto. reflexivity.
        apply ord_le_lt_trans with a; auto. apply zero_least.
      + rewrite (veblen_unroll_nonzero); auto.
        2: { apply ord_le_lt_trans with a; auto. apply zero_least. }
        destruct β as [B g]. simpl.
        rewrite ord_lt_unfold in H.
        destruct H as [b Hb].
        unfold boundedSup; simpl.
        rewrite (normal_continuous f f_normal B _ b).
        * apply sup_least; intro i.
          rewrite <- (sup_le _ _ i).
          transitivity (veblen f (g i)
                               (fixOrd (veblen f (g i))
                                           (strictSupOrd (fun i0 : x => veblen f (ord B g) (x i0))))).
          rewrite (veblen_unroll f (g i)).
          apply lub_le1.
          apply normal_prefixpoint.
          { constructor.
            + apply veblen_monotone.
              apply normal_monotone; auto.
            + apply veblen_increasing. apply Hcomplete.
            + apply Hcont. apply (index_lt (ord B g)).
              destruct Hcomplete as [?[??]]; auto.
            + intros; apply veblen_complete; auto.
              apply normal_complete; auto.
              apply Hcomplete.
            + intro; apply veblen_nonzero.
          }
          apply strict_sup_complete.
          ** intro; apply veblen_complete; auto.
             apply normal_complete; auto.
             apply complete_subord; auto.
          ** intros x1 x2. destruct (complete_directed _ Hxc x1 x2) as [x' [Hx1 Hx2]].
             exists x'.
             split; apply veblen_monotone; auto.
             apply normal_monotone; auto.
             apply normal_monotone; auto.
          ** destruct x; apply Hxc.

        * intros b1 b2. destruct (complete_directed _ Hcomplete b1 b2) as [b' [Hb1 Hb2]].
          exists b'. split.
          ** unfold fixOrd. apply sup_ord_le_morphism.
             intro i. apply iter_f_monotone_func.
             *** intros; apply veblen_monotone_first; auto.
                 apply normal_monotone; auto.
             *** intros; apply veblen_monotone; auto.
                 apply normal_monotone; auto.
          ** unfold fixOrd. apply sup_ord_le_morphism.
             intro i. apply iter_f_monotone_func.
             *** intros; apply veblen_monotone_first; auto.
                 apply normal_monotone; auto.
             *** intros; apply veblen_monotone; auto.
                 apply normal_monotone; auto.
        * intro. apply normal_fix_complete; auto.
          ** apply strict_sup_complete.
             *** intros; apply veblen_complete; auto.
                 apply normal_complete; auto.
                 apply complete_subord; auto.
             *** intros x1 x2. destruct (complete_directed _ Hxc x1 x2) as [x' [Hx1 Hx2]].
                 exists x'.
                 split; apply veblen_monotone; auto.
                 apply normal_monotone; auto.
                 apply normal_monotone; auto.
             *** destruct x; apply Hxc.
          ** apply veblen_inflationary.
          ** apply veblen_monotone; auto.
             apply normal_monotone; auto.
          ** intros; apply veblen_complete; auto.
             apply normal_complete; auto.
             apply Hcomplete.

    - destruct a as [A g]. simpl.
      apply sup_least. intro y.
      rewrite (veblen_unroll f β) at 2.
      rewrite <- lub_le2.
      unfold fixOrd.
      apply sup_least.
      intro i.
      simpl.
      induction i; simpl.
      + apply strict_sup_least. intro q.
        destruct (veblen_lt_lemma β) with x q as [a' [Ha' [n Hn]]]; auto.
        * apply ord_le_lt_trans with (ord A g); auto. apply zero_least.
        * apply index_lt.
        * assert (exists a2, a2 < β /\ ord A g <= a2 /\ a' <= a2).
          { destruct β as [B h].
            rewrite ord_lt_unfold in H.
            destruct H as [b1 Hb1].
            rewrite ord_lt_unfold in Ha'.
            destruct Ha' as [b2 Hb2].
            destruct (complete_directed _ Hcomplete b1 b2) as [b' [??]].
            exists (h b').
            split.
            apply (index_lt (ord B h)).
            split.
            simpl in *.
            transitivity (h b1); auto.
            transitivity (h b2); auto.
          }
          destruct H0 as [a2 [?[??]]].
          apply ord_lt_le_trans with (iter_f (veblen f a2) (strictSupOrd (fun i => veblen f β (x i))) (S n)).
          ** simpl.
             apply ord_lt_le_trans with (veblen f (ord A g) (iter_f (veblen f a2) (strictSupOrd (fun i => veblen f β (x i))) n)).
             *** apply veblen_increasing_nonzero; auto.
                 **** apply ord_le_lt_trans with (g y); [ apply zero_least | apply (index_lt (ord A g)) ].
                 **** eapply ord_lt_le_trans; [ apply Hn | ].
                      apply iter_f_monotone_func; intros;
                        [ apply veblen_monotone_first; auto
                        | apply veblen_monotone; auto ].
                 apply normal_monotone; auto.
                 apply normal_monotone; auto.
             *** apply veblen_monotone_first; auto.
                 apply normal_monotone; auto.
          ** transitivity (supOrd (iter_f (veblen f a2) (strictSupOrd (fun x0 : x => veblen f β (x x0))))).
             *** apply sup_le.
             *** rewrite ord_lt_unfold in H0.
                 destruct H0 as [w H0].
                 rewrite <- (sup_le _ _ w).
                 apply sup_ord_le_morphism.
                 hnf; simpl; intros.
                 apply iter_f_monotone_func; intros.
                 **** apply veblen_monotone_first; auto.
                      apply normal_monotone; auto.
                 **** apply veblen_monotone; auto.
                      apply normal_monotone; auto.

      + transitivity
          (veblen f (g y) (supOrd 
            (fun α:β =>
             supOrd
               (iter_f (veblen f α) (strictSupOrd (fun x0 : x => veblen f β (x x0))))))).
        { apply veblen_monotone; auto. apply normal_monotone; auto. }
        destruct β as [B h].
        simpl.
        rewrite ord_lt_unfold in H.
        destruct H as [b Hb].
        simpl in *.
        assert (Hy' : g y < ord B h).
        { transitivity (ord A g) ; auto.
          apply (index_lt (ord A g)).
          rewrite ord_lt_unfold. exists b. auto.
        }
        assert (Hcy: complete (g y)).
        { destruct Hac as [?[??]]; auto. }
        rewrite (Hcont (g y) Hy' Hcy B _ b).
        * apply sup_least.
          intro b'.
          assert (exists b2, h b <= h b2 /\ h b' <= h b2).
          { destruct Hcomplete as [Hc ?].
            destruct (Hc b b'); auto.
          }
          destruct H as [b2 [??]].
          rewrite <- (sup_le _ _ b2).
          rewrite (Hcont (g y) Hy' Hcy nat _ 0%nat).
          ** apply sup_least.
             simpl; intro j.
             rewrite <- (sup_le _ _ (S j)).
             simpl.
             transitivity (veblen f (g y) (iter_f (veblen f (h b2)) (strictSupOrd (fun x0 : x => veblen f (ord B h) (x x0))) j)).
             *** apply veblen_monotone.
                 apply normal_monotone; auto.
                 apply iter_f_monotone_func; intros.
                 **** apply veblen_monotone_first; auto.
                      apply normal_monotone; auto.
                 **** apply veblen_monotone; auto.
                      apply normal_monotone; auto.
             *** apply veblen_monotone_first.
                 apply normal_monotone; auto.
                 transitivity (ord A g); auto with ord.
                 transitivity (h b); auto.
          ** apply directed_iter_f.
             *** intros; apply veblen_inflationary; auto.
             *** intros; apply veblen_monotone; auto.
                 apply normal_monotone; auto.
             *** intros; apply veblen_complete; auto.
                 apply normal_complete; auto.
                 apply Hcomplete.
             *** apply strict_sup_complete.
                 **** intros; apply veblen_complete; auto.
                      apply normal_complete; auto.
                      apply complete_subord; auto.
                 **** intros x1 x2. destruct (complete_directed _ Hxc x1 x2) as [x' [Hx1 Hx2]].
                      exists x'.
                      split; apply veblen_monotone; auto.
                      apply normal_monotone; auto.
                      apply normal_monotone; auto.
                 **** destruct x; apply Hxc.
          ** intro j. apply iter_f_complete; auto.
             *** apply strict_sup_complete.
                 **** intros; apply veblen_complete; auto.
                      apply normal_complete; auto.
                      apply complete_subord; auto.
                 **** intros x1 x2. destruct (complete_directed _ Hxc x1 x2) as [x' [Hx1 Hx2]].
                      exists x'.
                      split; apply veblen_monotone; auto.
                      apply normal_monotone; auto.
                      apply normal_monotone; auto.
                 **** destruct x; apply Hxc.
             *** intros; apply veblen_complete; auto.
                 apply normal_complete; auto.
                 apply Hcomplete.

        * intros b1 b2. destruct (complete_directed (ord B h) Hcomplete b1 b2) as [b' [Hb1 Hb2]].
          simpl in *.
          exists b'. split.
          ** apply sup_ord_le_morphism. intro j.
             apply iter_f_monotone_func.
             *** intros; apply veblen_monotone_first; auto.
                 apply normal_monotone; auto.
             *** intros; apply veblen_monotone; auto.
                 apply normal_monotone; auto.
          ** apply sup_ord_le_morphism. intro j.
             apply iter_f_monotone_func.
             *** intros; apply veblen_monotone_first; auto.
                 apply normal_monotone; auto.
             *** intros; apply veblen_monotone; auto.
                 apply normal_monotone; auto.
        * intro b'.
          apply sup_complete.
          ** intro j.
             apply iter_f_complete; auto.
             *** apply strict_sup_complete.
                 **** intro; apply veblen_complete; auto.
                      apply normal_complete; auto.
                      apply complete_subord; auto.
                 **** intros x1 x2. destruct (complete_directed _ Hxc x1 x2) as [x' [Hx1 Hx2]].
                      exists x'.
                      split; apply veblen_monotone; auto.
                      apply normal_monotone; auto.
                      apply normal_monotone; auto.
                 **** destruct x; apply Hxc.
             *** intros; apply veblen_complete; auto.
                 apply normal_complete; auto.
                 apply Hcomplete.
          ** apply directed_iter_f.
             *** intros; apply veblen_inflationary; auto.
             *** apply veblen_monotone; auto.
                 apply normal_monotone; auto.
             *** apply veblen_complete; auto.
                 apply normal_complete; auto.
                 apply Hcomplete.
             *** apply strict_sup_complete.
                 **** intro; apply veblen_complete; auto.
                      apply normal_complete; auto.
                      apply complete_subord; auto.
                 **** intros x1 x2. destruct (complete_directed _ Hxc x1 x2) as [x' [Hx1 Hx2]].
                      exists x'.
                      split; apply veblen_monotone; auto.
                      apply normal_monotone; auto.
                      apply normal_monotone; auto.
                 **** destruct x; apply Hxc.
          ** left. exists 1%nat. simpl.
             apply veblen_nonzero.
  Qed.

  Lemma veblen_continuous (β:Ord) : complete β -> scott_continuous (veblen f β).
  Proof.
    induction β as [β Hind] using ordinal_induction.
    intro Hc.
    destruct β as [A g]; simpl.
    hnf; intros X h x Hd Hh.
    rewrite veblen_unroll.
    apply lub_least.
    - rewrite (normal_continuous f f_normal X h x); auto.
      apply sup_ord_le_morphism.
      hnf; simpl; intros.
      rewrite veblen_unroll.
      rewrite <- lub_le1.
      reflexivity.
    - apply sup_least. intro a.
      apply normal_fix_least.
      + constructor.
        * apply veblen_monotone.
          apply normal_monotone; auto.
        * apply veblen_increasing. apply Hc.
        * apply Hind. apply (index_lt (ord A g)).
          apply Hc.
        * apply veblen_complete; auto.
          apply normal_complete; auto.
          apply Hc.
        * apply veblen_nonzero.
      + apply sup_complete.
        * intros; apply veblen_complete; auto.
          apply normal_complete; auto.
        * intros x1 x2. destruct (Hd x1 x2) as [x' [Hx1 Hx2]].
          exists x'. split; apply veblen_monotone; auto.
          apply normal_monotone; auto.
          apply normal_monotone; auto.
        * left. exists x.
          apply veblen_nonzero.
      + rewrite ord_le_unfold.
        rewrite sup_unfold. simpl.
        intros [x' y]. simpl.
        rewrite <- (sup_le _ _ x').
        apply veblen_increasing_nonzero.
        * rewrite ord_lt_unfold. exists a. apply zero_least.
        * apply index_lt.
      + assert (Hc' : complete (g a)).
        { apply Hc. }
        rewrite (Hind (g a) (index_lt (ord A g) a) Hc' X (fun i => veblen f (ord A g) (h i)) x).
        * apply sup_ord_le_morphism. hnf; simpl. intro x'.
          apply veblen_fixpoints_aux; auto.
          apply (index_lt (ord A g)).
        * intros x1 x2.
          destruct (Hd x1 x2) as [x' [??]].
          exists x'.
          split; apply veblen_monotone; auto.
          apply normal_monotone; auto.
          apply normal_monotone; auto.
        * intros; apply veblen_complete; auto.
          apply normal_complete; auto.
  Qed.

  Lemma veblen_fixpoints :
    forall α β x,
      complete α ->
      complete β ->
      complete x ->
      α < β ->
      veblen f α (veblen f β x) ≈ veblen f β x.
  Proof.
    intros; split.
    - apply veblen_fixpoints_aux; auto.
      intros. apply veblen_continuous; auto.
    - apply veblen_inflationary.
      apply veblen_complete; auto.
      apply normal_complete; auto.
  Qed.

  Lemma veblen_continuous_first : strongly_continuous (fun β => veblen f β 0).
  Proof.
    hnf; intros A g a.
    rewrite veblen_unroll.
    apply lub_least.
    - rewrite <- (sup_le _ _ a).
      rewrite veblen_unroll.
      apply lub_le1.
    - simpl.
      apply sup_least. intros [a' z]. simpl.
      rewrite <- (sup_le A (fun i => veblen f (g i) 0) a').
      rewrite veblen_unroll.
      rewrite <- lub_le2.
      rewrite <- (sup_le _ _ z).
      apply fixOrd_monotone; auto.
      apply veblen_monotone.
      apply normal_monotone; auto.
      rewrite ord_le_unfold.
      simpl; intros. elim a0.
  Qed.

  Lemma veblen_normal (β:Ord) : complete β -> normal_function (veblen f β).
  Proof.
    constructor.
    - apply veblen_monotone.
      apply normal_monotone; auto.
    - apply veblen_increasing; auto.
    - apply veblen_continuous; auto.
    - intros; apply veblen_complete; auto.
      apply normal_complete; auto.
    - apply veblen_nonzero.
  Qed.

  Lemma veblen_increasing_first :
    forall a β, complete β -> a < β -> veblen f a 0 < veblen f β 0.
  Proof.
    intros a β Hβ H.
    rewrite (veblen_unroll f β).
    rewrite <- lub_le2.
    destruct β as [B g].
    rewrite ord_lt_unfold in H.
    destruct H as [b Hb].
    simpl.
    rewrite <- (sup_le _ _ b).
    apply ord_le_lt_trans with (veblen f (g b) zeroOrd).
    apply veblen_monotone_first; auto.
    apply normal_monotone; auto.
    unfold fixOrd.
    rewrite <- (sup_le _ _ 2%nat). simpl.
    apply veblen_increasing.
    - apply Hβ.
    - apply veblen_complete; auto.
      + apply normal_complete; auto.
      + apply Hβ.
      + apply strict_sup_complete.
        * intros [].
        * intros [].
        * right; intros [[]].
    - apply veblen_nonzero.
  Qed.

  Lemma veblen_first_normal :
    normal_function (fun β => veblen f β 0).
  Proof.
    constructor.
    - intros; apply veblen_monotone_first; auto.
      apply normal_monotone; auto.
    - intros; apply veblen_increasing_first; auto.
    - hnf; intros.
      apply veblen_continuous_first; auto.
    - intros; apply veblen_complete; auto.
      apply normal_complete; auto.
      apply zero_complete.
    - intro; apply veblen_nonzero; auto.
  Qed.

  Lemma veblen_zero : forall x,
    veblen f 0 x ≈ f x.
  Proof.
    intro x.
    rewrite veblen_unroll. simpl.
    split.
    - apply lub_least; auto with ord.
      apply sup_least; simpl; intros.
      exfalso; auto.
    - apply lub_le1.
  Qed.

  Lemma veblen_succ : forall a x, complete a ->
    veblen f (succOrd a) x ≈ enum_fixpoints (veblen f a) x.
  Proof.
    intros a x Ha; induction x as [X g Hind].
    simpl.
    rewrite veblen_unroll.
    split.
    - simpl.
      apply lub_least.
      + unfold  fixOrd.
        rewrite <- (sup_le _ _ 1%nat). simpl.
        rewrite veblen_unroll.
        rewrite <- lub_le1.
        apply normal_monotone; auto.
        rewrite ord_le_unfold; simpl; intro x.
        rewrite ord_lt_unfold; simpl; exists x.
        apply increasing_inflationary.
        apply enum_fixpoints_increasing.
        apply veblen_normal; auto.
      + apply sup_least. intro.
        apply fixOrd_monotone.
        intros; apply veblen_monotone; auto.
        apply normal_monotone; auto.
        unfold strictSupOrd.
        rewrite ord_le_unfold; simpl; intro x.
        rewrite ord_lt_unfold; simpl; exists x.
        apply Hind.
    - rewrite <- lub_le2.
      simpl.
      rewrite <- (sup_le _ _ tt).
      apply fixOrd_monotone.
      apply veblen_monotone.
      apply normal_monotone; auto.
      rewrite ord_le_unfold; simpl; intro x.
      rewrite ord_lt_unfold; simpl; exists x.
      apply Hind.
  Qed.

  Lemma veblen_limit_zero :
    forall β, limitOrdinal β -> complete β ->
      veblen f β 0 ≈ boundedSup β (fun a => veblen f a 0).
  Proof.
    intros.
    rewrite (veblen_unroll f β).
    split.
    - apply lub_least.
      + transitivity (veblen f zeroOrd zeroOrd).
        rewrite veblen_zero.
        reflexivity.
        destruct β as [B g]; simpl in *.
        destruct H as [[b] _].
        unfold boundedSup.
        rewrite <- (sup_le _ _ b).
        apply veblen_monotone_first.
        apply normal_monotone; auto.
        apply zero_least.
      + destruct β as [B g]; simpl in *.
        apply sup_least; simpl; intro b.
        destruct H as [_ H].
        destruct (H b) as [b' Hb'].
        unfold boundedSup.
        rewrite <- (sup_le _ _ b').
        unfold fixOrd.
        apply sup_least.
        intro i; induction i; simpl.
        * rewrite ord_le_unfold; simpl; intuition.
        * rewrite <- (veblen_fixpoints (g b) (g b')); auto.
          apply veblen_monotone; auto.
          apply normal_monotone; auto.
          destruct H0 as [?[??]]; auto.
          destruct H0 as [?[??]]; auto.
          apply zero_complete.
    - rewrite <- lub_le2.
      destruct β as [B g]; simpl in *.
      apply sup_least; simpl; intro i.
      rewrite <- (sup_le _ _ i).
      unfold fixOrd.
      rewrite <- (sup_le _ _ 1%nat).
      simpl.
      apply veblen_monotone.
      apply normal_monotone; auto.
      apply zero_least.
  Qed.

  Lemma veblen_limit_succ :
    forall β x, limitOrdinal β -> complete β -> complete x ->
      veblen f β (succOrd x) ≈ boundedSup β (fun a => veblen f a (succOrd (veblen f β x))).
  Proof.
    intros β x Hlim Hβ Hx.
    rewrite veblen_unroll.
    split.
    - apply lub_least.
      + destruct β as [B g]; simpl.
        destruct Hlim as [[b] _].
        unfold boundedSup.
        rewrite <- (sup_le _ _ b).
        rewrite (veblen_unroll f (g b)).
        rewrite <- lub_le1.
        apply normal_monotone; auto.
        apply succ_monotone.
        apply veblen_inflationary; auto.
      + destruct β as [B g]; simpl.
        apply sup_least; simpl; intro b.
        destruct Hlim as [_ H].
        destruct (H b) as [b' Hb'].
        unfold boundedSup.
        rewrite <- (sup_le _ _ b').
        unfold fixOrd. apply sup_least.
        intro i; simpl.
        induction i; simpl.
        * rewrite ord_le_unfold; simpl; intro.
          apply ord_lt_le_trans with (succOrd (veblen f (ord B g) x)).
          rewrite ord_lt_unfold. exists tt; simpl.
          reflexivity.
          apply veblen_inflationary; auto.
          apply succ_complete.
          apply veblen_complete; auto.
          apply normal_complete; auto.

        * rewrite <- (veblen_fixpoints (g b) (g b')); auto.
          ** apply veblen_monotone; auto.
             apply normal_monotone; auto.
          ** apply Hβ.
          ** apply Hβ.
          ** apply succ_complete.
             apply veblen_complete; auto.
             apply normal_complete; auto.

    - destruct β as [B g]; simpl.
      apply sup_least; intro b.
      rewrite <- lub_le2.
      rewrite <- (sup_le _ _ b).
      unfold fixOrd.
      rewrite <- (sup_le _ _ 1%nat).
      simpl.
      apply veblen_monotone.
      apply normal_monotone; auto.
      apply succ_least.
      rewrite ord_lt_unfold; exists tt. simpl.
      reflexivity.
  Qed.

  Lemma veblen_limit_limit :
    forall β x, limitOrdinal β -> limitOrdinal x -> complete β -> complete x ->
      veblen f β x ≈ boundedSup β (fun a => veblen f a (boundedSup x (fun y => veblen f β y))).
  Proof.
    intros β x Hlimβ Hlimx Hβ Hx.
    destruct β as [B g].
    destruct x as [X h]. simpl.
    rewrite veblen_unroll. simpl.
    split.
    - apply lub_least.
      + destruct Hlimβ as [[b] H].
        unfold boundedSup.
        rewrite <- (sup_le _ _ b).
        rewrite veblen_unroll.
        rewrite <- lub_le1.
        apply normal_monotone; auto.
        rewrite ord_le_unfold; simpl; intro x.
        destruct Hlimx as [_ H0].
        destruct (H0 x) as [x' Hx'].
        rewrite <- (sup_le _ _ x').
        apply ord_lt_le_trans with (h x'); auto.
        apply veblen_inflationary.
        apply Hx.
      + apply sup_least; intro b.
        destruct Hlimβ as [_ H].
        destruct (H b) as [b' Hb'].
        unfold boundedSup.
        rewrite <- (sup_le _ _ b').
        unfold fixOrd.
        apply sup_least.
        simpl; intro i.
        induction i; simpl.
        * rewrite ord_le_unfold; simpl; intro x.
          rewrite <- (veblen_inflationary (g b')).
          ** destruct Hlimx as [_ H0].
             destruct (H0 x) as [x' Hx'].
             rewrite <- (sup_le _ _ x').
             apply veblen_increasing_nonzero; auto.
             apply ord_le_lt_trans with (g b'); auto.
             apply zero_least.
             apply (index_lt (ord B g)).
          ** apply sup_complete.
             *** intros; apply veblen_complete; auto.
                 apply normal_complete; auto.
                 apply Hx.
             *** intros x1 x2. destruct (complete_directed (ord X h) Hx x1 x2) as [x' [Hx1 Hx2]].
                 exists x'; split; apply veblen_monotone; auto.
                 apply normal_monotone; auto.
                 apply normal_monotone; auto.
             *** left. exists x. apply veblen_nonzero.
        * rewrite <- (veblen_fixpoints (g b) (g b')); auto.
          ** apply veblen_monotone; auto.
             apply normal_monotone; auto.
          ** apply Hβ.
          ** apply Hβ.
          ** apply sup_complete.
             *** intros; apply veblen_complete; auto.
                 apply normal_complete; auto.
                 apply Hx.
             *** intros x1 x2. destruct (complete_directed (ord X h) Hx x1 x2) as [x' [Hx1 Hx2]].
                 exists x'; split; apply veblen_monotone; auto.
                 apply normal_monotone; auto.
                 apply normal_monotone; auto.
             *** destruct Hx as [Hx1 [Hx2 Hx3]].
                 destruct Hx2 as [[x]|Hx2].
                 **** left. exists x. apply veblen_nonzero.
                 **** right. intro x. elim Hx2. exact (inhabits x).
    - rewrite <- lub_le2.
      apply sup_least; intro b.
      rewrite <- (sup_le _ _ b).
      unfold fixOrd.
      rewrite <- (sup_le _ _ 1%nat); simpl.
      apply veblen_monotone.
      apply normal_monotone; auto.
      apply sup_least. intro x.
      apply ord_lt_le.
      rewrite ord_lt_unfold. simpl. exists x.
      reflexivity.
  Qed.

  Theorem veblen_enumerates_critical β :
    β > 0 -> complete β ->
    enumerates (veblen f β) (critical_ordinal f β).
  Proof.
    intros Hβ Hc.
    constructor.
    - intros x Hx. unfold critical_ordinal.
      intros. symmetry. apply veblen_fixpoints; auto.
    - intros; apply veblen_monotone; auto.
      apply normal_monotone; auto.
    - intros; apply veblen_increasing; auto.
    - intros x z Hx Hz Hz1 Hz2.
      rewrite veblen_unroll.
      apply lub_least.
      + generalize (Hz1 0 zero_complete Hβ).
        rewrite veblen_zero.
        intro.
        rewrite H.
        apply normal_monotone; auto.
        rewrite ord_le_unfold. intro a.
        apply ord_le_lt_trans with (veblen f β (x a)); auto.
        apply veblen_inflationary.
        apply complete_subord. auto.
        apply Hz2. apply index_lt.
      + destruct β as [B g]. simpl.
        apply sup_least; intro i.
        apply fixOrd_least.
        * apply veblen_monotone; auto.
          apply normal_monotone; auto.
        * rewrite ord_le_unfold; simpl.
          intro a.
          apply Hz2.
          apply index_lt.
        * apply Hz1. apply Hc.
          apply (index_lt (ord B g)); auto.
  Qed.

  Theorem strongly_critical_fixpoint β (Hc:complete β) :
    strongly_critical_ordinal f β <-> veblen f β 0 ≈ β.
  Proof.
    split; intro H.
    - destruct H as [Hβ [_ H]].
      split.
      + rewrite veblen_unroll.
        apply lub_least.
        * generalize (H 0 zero_complete Hβ).
          rewrite veblen_zero. intro.
          rewrite H0.
          apply normal_monotone; auto with ord.
        * destruct β as [B g]; simpl.
          apply sup_least. simpl; intro.
          apply fixOrd_least; auto.
          ** apply veblen_monotone; auto.
             apply normal_monotone; auto.
          ** rewrite ord_le_unfold. simpl; intro.
             elim a0.
          ** apply H.
             apply Hc.
             apply (index_lt (ord B g) a).
      + apply (normal_inflationary (fun x => veblen f x 0)); auto.
        apply veblen_first_normal; auto.
    - hnf. split; [ | split]; auto.
      + rewrite <- H. apply veblen_nonzero.
      + intros α Hca Hα.
        rewrite <- H at 1.
        transitivity (veblen f α (veblen f β 0)).
        symmetry. apply veblen_fixpoints; auto.
        apply zero_complete.
        split; apply veblen_monotone.
        apply normal_monotone; auto.
        apply H.
        apply normal_monotone; auto.
        apply H.
  Qed.

End veblen.

Global Hint Resolve veblen_normal veblen_first_normal: ord.

(** [veblen_increasing] uses the completeness of [β] only to decide
    whether [β] is zero, and this cannot be avoided: for β = 1 if P and
    0 otherwise (which is directed, with complete children), strict
    monotonicity of [veblen powOmega β] gives excluded middle. *)
Lemma veblen_increasing_EM :
  (forall β x y, complete y -> x < y -> veblen powOmega β x < veblen powOmega β y) ->
  excluded_middle.
Proof.
  intros H P.
  set (β := ord P (fun _ => 0)).
  generalize (H β 0 1 (succ_complete 0 zero_complete) (succ_lt 0)).
  rewrite (veblen_unroll powOmega β 1).
  intro Hlt. apply lub_lt in Hlt. destruct Hlt as [Hlt|Hlt].
  - right. intro HP.
    set (z := veblen powOmega 1 0).
    assert (Hz : powOmega z ≈ z).
    { rewrite <- (veblen_zero powOmega z).
      apply veblen_fixpoints; auto with ord. }
    apply (ord_lt_irreflexive z).
    apply ord_lt_le_trans with (powOmega 1).
    + apply ord_le_lt_trans with (veblen powOmega β 0); auto.
      apply veblen_monotone_first.
      { apply powOmega_monotone. }
      apply succ_least.
      rewrite ord_lt_unfold. exists HP. simpl. auto with ord.
    + transitivity (powOmega z); [| apply Hz].
      apply powOmega_monotone.
      apply succ_least.
      apply veblen_nonzero; apply powOmega_normal.
  - left. apply sup_lt in Hlt. destruct Hlt as [HP _]. exact HP.
Qed.

(** [veblen_fixpoints] needs [β] to be directed: when [veblen f β x]
    is unrolled, an element lies in the fixpoint branch of one child of
    [β], while [α < β] is witnessed by another, and the proof uses a
    child above both.  Two complete, incomparable children (1 or ω,
    depending on P) give weak excluded middle: [w] lies in the branch
    of the second child, and the fixpoint law moves [veblen b1 w] into
    a branch, which decides which child is the larger. *)
Lemma veblen_fixpoints_WEM :
  (forall α (B:Type) (g:B -> Ord) x,
      inhabited B ->
      (forall b, complete (g b)) ->
      complete α ->
      complete x ->
      α < ord B g ->
      veblen powOmega α (veblen powOmega (ord B g) x) ≤ veblen powOmega (ord B g) x) ->
  weak_excluded_middle.
Proof.
  intros H P.
  set (b1 := classical.truth_ord' P).
  set (b2 := classical.truth_ord' (~P)).
  set (g := fun b:bool => if b then b1 else b2).
  set (Z := veblen powOmega (ord bool g) 0).
  assert (Hc1 : complete b1) by apply classical.truth_ord'_complete.
  assert (Hc2 : complete b2) by apply classical.truth_ord'_complete.
  assert (Hpos : forall Q, 0 < classical.truth_ord' Q).
  { intro Q. apply ord_lt_le_trans with 1; [ apply succ_lt | ].
    unfold classical.truth_ord'.
    rewrite <- (sup_le _ _ 0%nat). apply lub_le1. }
  (* iterating the smaller child stays below the first value of the larger *)
  assert (Hstay : forall b b', complete b -> complete b' -> b < b' ->
             forall z, z ≤ veblen powOmega b' 0 ->
             forall n, iter_f (veblen powOmega b) z n ≤ veblen powOmega b' 0).
  { intros b b' Hb Hb' Hlt z Hz n.
    induction n; simpl; auto.
    transitivity (veblen powOmega b (veblen powOmega b' 0)).
    - apply veblen_monotone; auto. apply powOmega_monotone.
    - destruct (veblen_fixpoints powOmega powOmega_normal b b' 0 Hb Hb' zero_complete Hlt)
        as [Hle _].
      exact Hle. }
  assert (Hbase : forall y, strictSupOrd (fun i : ordCarrier 0 => veblen powOmega (ord bool g) (0 i)) ≤ y).
  { intro y. rewrite ord_le_unfold. intros []. }
  set (w := veblen powOmega b2 0).
  assert (Hwc : complete w).
  { apply veblen_complete; auto with ord. }
  assert (Hw : w < Z).
  { unfold Z. rewrite veblen_unroll.
    rewrite <- lub_le2.
    rewrite <- (sup_le _ _ false).
    unfold fixOrd.
    rewrite <- (sup_le _ _ 2%nat).
    simpl.
    apply ord_lt_le_trans with (veblen powOmega b2 w).
    - apply (veblen_increasing_nonzero powOmega powOmega_normal b2 (Hpos (~P)) 0 w).
      apply veblen_nonzero. apply powOmega_normal.
    - apply veblen_monotone. apply powOmega_monotone.
      apply veblen_monotone. apply powOmega_monotone.
      apply zero_least. }
  assert (HE : veblen powOmega b1 w < Z).
  { apply ord_lt_le_trans with (veblen powOmega b1 Z).
    - apply (veblen_increasing_nonzero powOmega powOmega_normal b1 (Hpos P) w Z Hw).
    - apply H; auto.
      + exact (inhabits true).
      + intros []; auto.
      + apply zero_complete.
      + rewrite ord_lt_unfold. exists true. simpl. reflexivity. }
  unfold Z in HE. rewrite (veblen_unroll powOmega (ord bool g) 0) in HE.
  apply lub_lt in HE. destruct HE as [HE|HE].
  - exfalso.
    unfold powOmega in HE. rewrite expOrd_zero in HE.
    rewrite ord_lt_unfold in HE. destruct HE as [[] HE]. simpl in HE.
    apply (ord_lt_irreflexive 0).
    apply ord_lt_le_trans with (veblen powOmega b1 w); auto.
    apply veblen_nonzero. apply powOmega_normal.
  - apply sup_lt in HE. destruct HE as [b HE].
    unfold fixOrd in HE. apply sup_lt in HE. destruct HE as [n HE].
    destruct b; simpl in HE.
    + left. intro HNP.
      assert (Hlt : b1 < b2).
      { unfold b1, b2.
        rewrite (classical.truth_ord'_false P HNP).
        rewrite (classical.truth_ord'_true (~P) HNP).
        apply omega_gt1. }
      apply (ord_lt_irreflexive w).
      apply ord_le_lt_trans with (veblen powOmega b1 w).
      { apply veblen_inflationary; auto. apply powOmega_normal. }
      eapply ord_lt_le_trans; [ apply HE | ].
      apply Hstay; auto.
    + right. intro HP.
      assert (Hlt : b2 < b1).
      { assert (HNNP : ~~P) by auto.
        unfold b1, b2.
        rewrite (classical.truth_ord'_true P HP).
        rewrite (classical.truth_ord'_false (~P) HNNP).
        apply omega_gt1. }
      apply (ord_lt_irreflexive (veblen powOmega b1 0)).
      apply ord_le_lt_trans with (veblen powOmega b1 w).
      { apply veblen_monotone. apply powOmega_monotone. apply zero_least. }
      eapply ord_lt_le_trans; [ apply HE | ].
      apply Hstay; auto.
Qed.

Lemma enumerates_equiv_pred f P P' :
  normal_function f ->
  (forall x, complete x -> P x <-> P' x) ->
  enumerates f P ->
  enumerates f P'.
Proof.
  intros Hn Hp Hf.
  constructor.
  - intros. apply Hp.
    apply normal_complete; auto.
    apply enumerates_included; auto.
  - eapply enumerates_monotone; eauto.
  - eapply enumerates_increasing; eauto.
  - intros x z Hx Hz1 Hz2.
    apply (enumerates_least f P Hf); auto.
    apply Hp; auto.
Qed.


Theorem enum_fixpoints_enumerates f:
  (forall x, complete x -> x ≤ f x) ->
  (forall x y, x ≤ y -> f x ≤ f y) ->
  normal_function f ->
  enumerates (enum_fixpoints f) (fun x => x ≈ f x).
Proof.
  intros Hinf Hmono Hcont.
  hnf; intros.
  constructor; auto.
  - apply enum_are_fixpoints; auto.
  - intros; apply enum_fixpoints_monotone; auto.
  - intros; apply enum_fixpoints_increasing; auto.
  - intros x z Hx Hz Hz1 Hz2.
    destruct x as [A g]. simpl.
    apply fixOrd_least; auto.
    + rewrite ord_le_unfold. simpl; intros.
      apply Hz2. apply (index_lt (ord A g) a).
    + apply Hz1.
Qed.

Definition Γ a := enum_fixpoints (fun b => veblen powOmega b 0) a.

Theorem Γ_fixpoints : forall a, complete a -> Γ a ≈ veblen powOmega (Γ a) 0.
Proof.
  intros a Ha. unfold Γ.
  apply enum_are_fixpoints; auto with ord.
Qed.

Theorem Γ_normal : normal_function Γ.
Proof.
  unfold Γ. auto with ord.
Qed.

Theorem Γ₀_least : forall x, veblen powOmega x 0 ≈ x -> Γ 0 ≤ x.
Proof.
  intros.
  unfold Γ.
  rewrite enum_fixpoints_zero; auto with ord.
  apply fixOrd_least; auto with ord.
  apply H.
Qed.

Theorem Γ_enumerates : enumerates Γ (strongly_critical_ordinal powOmega).
Proof.
  cut (enumerates Γ (fun x => x ≈ veblen powOmega x 0)).
  { apply enumerates_equiv_pred.
    apply Γ_normal.
    intros. rewrite strongly_critical_fixpoint; auto.
    split; apply ord_eq_sym.
    apply powOmega_normal. }

  apply enum_fixpoints_enumerates; auto with ord.
  apply (normal_inflationary (fun x => veblen powOmega x 0)); auto with ord.
Qed.

(** * Uniqueness of the Veblen hierarchy's characterization

    The literature defines the Veblen hierarchy over a normal [f] by its
    critical sets: [φ_0 = f], and for [β > 0], [φ_β] enumerates the common
    fixed points of the [φ_α] with [α < β].  [veblen_enumerates_critical]
    shows that [veblen f] meets this specification; here we show that the
    specification determines the hierarchy: any family [φ] meeting it
    agrees with [veblen f] up to [≈] ([veblen_characterization_unique]).

    The proof is constructive.  The specification is read with the
    constructive [enumerates], which constrains only complete arguments,
    and the conclusion is for complete [β] and [x].  Beyond the
    specification, it needs only that [φ] preserves completeness, and that
    [φ_β = f] for every [β ≤ 0] rather than only for the tree [0] (which
    follows if [φ] respects [≈] in [β]). *)

(** Two enumerations of the same complete ordinals agree on complete
    arguments, provided their values are complete. *)
Lemma enumerates_unique_con f g P Q :
  enumerates f P -> enumerates g Q ->
  (forall x, complete x -> P x <-> Q x) ->
  (forall x, complete x -> complete (f x)) ->
  (forall x, complete x -> complete (g x)) ->
  forall x, complete x -> f x ≈ g x.
Proof.
  intros Hf Hg HPQ Hfc Hgc x.
  induction x as [x IH] using ordinal_induction. intro Hx.
  assert (Hfg : forall y, y < x -> f y < g x).
  { intros y Hy. rewrite ord_lt_unfold in Hy. destruct Hy as [i Hi].
    apply ord_le_lt_trans with (f (x i)).
    - apply (enumerates_monotone f P Hf); auto.
    - rewrite (IH (x i)); [| apply index_lt | apply complete_subord; auto].
      apply (enumerates_increasing g Q Hg); auto. apply index_lt. }
  assert (Hgf : forall y, y < x -> g y < f x).
  { intros y Hy. rewrite ord_lt_unfold in Hy. destruct Hy as [i Hi].
    apply ord_le_lt_trans with (g (x i)).
    - apply (enumerates_monotone g Q Hg); auto.
    - rewrite <- (IH (x i)); [| apply index_lt | apply complete_subord; auto].
      apply (enumerates_increasing f P Hf); auto. apply index_lt. }
  split.
  - apply (enumerates_least f P Hf); auto.
    apply HPQ; auto. apply (enumerates_included g Q Hg); auto.
  - apply (enumerates_least g Q Hg); auto.
    apply HPQ; auto. apply (enumerates_included f P Hf); auto.
Qed.

Lemma veblen_le_zero f β x : β ≤ 0 -> veblen f β x ≈ f x.
Proof.
  intro Hβ. rewrite veblen_unroll. split.
  - apply lub_least; [reflexivity|].
    apply sup_least; intro b.
    elim (ord_lt_irreflexive 0).
    apply ord_le_lt_trans with (β b); [apply zero_least|].
    apply ord_lt_le_trans with β; [apply index_lt | exact Hβ].
  - apply lub_le1.
Qed.

Section veblen_unique.
  Variable f : Ord -> Ord.
  Hypothesis f_normal : normal_function f.

  Variable φ : Ord -> Ord -> Ord.
  Hypothesis φ_zero : forall β x, β ≤ 0 -> complete x -> φ β x ≈ f x.
  Hypothesis φ_enumerates : forall β, complete β -> 0 < β ->
    enumerates (φ β) (fun x => forall α, complete α -> α < β -> x ≈ φ α x).
  Hypothesis φ_complete : forall β x, complete β -> complete x -> complete (φ β x).

  Theorem veblen_characterization_unique :
    forall β, complete β -> forall x, complete x -> φ β x ≈ veblen f β x.
  Proof.
    intro β. induction β as [β IH] using ordinal_induction. intro Hβ.
    destruct (complete_zeroDec β Hβ) as [H0|H0].
    - intros x Hx. rewrite φ_zero; auto. symmetry. apply veblen_le_zero; auto.
    - apply enumerates_unique_con
        with (P := fun x => forall α, complete α -> α < β -> x ≈ φ α x)
             (Q := critical_ordinal f β).
      + apply φ_enumerates; auto.
      + apply veblen_enumerates_critical; auto.
      + intros x Hx. unfold critical_ordinal. split; intros H α Hα Hlt.
        * rewrite <- (IH α Hlt Hα x Hx). apply H; auto.
        * rewrite (IH α Hlt Hα x Hx). apply H; auto.
      + intros; apply φ_complete; auto.
      + intros; apply veblen_complete; auto with ord.
  Qed.
End veblen_unique.

(** A classical enumeration ([Enumerate.enumerates], with no completeness
    conditions) is in particular a constructive one. *)
Lemma enumerates_of_classical f (P P':Ord -> Prop) :
  (forall x, P x <-> P' x) -> Enumerate.enumerates f P -> enumerates f P'.
Proof.
  intros HP [Hi Hm Hinc Hl]. constructor; intros.
  - apply HP. apply Hi.
  - apply Hm; auto.
  - apply Hinc; auto.
  - apply Hl; auto. apply HP; auto.
Qed.

(** Classically every ordinal is complete, so the side conditions vanish:
    the classical specification, read with the classical [enumerates],
    determines the hierarchy everywhere. *)
Corollary veblen_characterization_unique_EM (EM:excluded_middle) f φ :
  normal_function f ->
  (forall β x, β ≤ 0 -> φ β x ≈ f x) ->
  (forall β, 0 < β ->
     Enumerate.enumerates (φ β) (fun x => forall α, α < β -> x ≈ φ α x)) ->
  forall β x, φ β x ≈ veblen f β x.
Proof.
  intros Hf H0 Henum β x.
  pose proof (classical.ord_complete EM) as HC.
  apply veblen_characterization_unique; auto.
  intros β' _ Hpos.
  apply enumerates_of_classical with (fun x => forall α, α < β' -> x ≈ φ α x); auto.
  intro y. split; intros H α; auto.
Qed.
