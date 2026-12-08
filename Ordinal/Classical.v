From Stdlib Require Import ClassicalFacts.
From Stdlib Require Import ChoiceFacts.
From Stdlib Require Import Arith.
From Stdlib Require Import Lia.

Unset Printing Records.

From Ordinal Require Import Defs.
From Ordinal Require Import Operators.

Module classical.
Section classic.
  Hypothesis EM : excluded_middle.

  Lemma ord_swizzle (x y:Ord) :
    (~(x ≤ y) -> y < x) /\
    (~(x < y) -> y <= x).
  Proof.
    revert y.
    induction x as [x Hindx] using ordinal_induction.
    induction y as [y Hindy] using ordinal_induction.

    split.
    * rewrite ord_le_unfold.
      intros.
      destruct (EM (exists a, ~x a < y)).
      + clear H.
        destruct H0 as [a Ha].
        destruct (Hindx (x a) (index_lt x a) y).
        rewrite ord_lt_unfold. exists a. intuition.
      + elim H; intros.
        destruct (EM (x a < y)); auto.
        elim H0; eauto.
    * intros. rewrite ord_le_unfold. intro a.
      destruct (Hindy (y a) (index_lt y a)).
      apply H0.
      intro. apply H.
      rewrite ord_lt_unfold. exists a. auto.
  Qed.

  (** Classically, ordinals form a total order. *)
  Theorem order_total (x y:Ord) : x ≤ y \/ y < x.
  Proof.
    destruct (EM (x ≤ y)); auto.
    right.
    destruct (ord_swizzle x y); intuition.
  Qed.

  Theorem order_trichotomy (x y:Ord) : x < y \/ x ≈ y \/ x > y.
  Proof.
    unfold ord_eq.
    destruct (order_total x y); auto.
    destruct (order_total y x); auto.
  Qed.

  Theorem order_splits (x y:Ord) : x ≤ y <-> (x < y \/ x ≈ y).
  Proof.
    intuition auto with ord.
    destruct (order_total y x); auto.
    right; split; auto.
    apply H0.
  Qed.

  Lemma max_or_ascending A (f:A -> Ord) :
    hasMaxElement A f \/ ascendingSet A f.
  Proof.
    destruct (EM (hasMaxElement A f)); auto.
    right; hnf; intros.
    destruct (EM (exists a', f a < f a')); auto.
    elim H. exists a. intros a'.
    destruct (order_total (f a') (f a)); firstorder.
  Qed.

  (** Classically, ordinals must either be a zero, successor or limit ordinal. *)
  Theorem ordinal_discriminate (x:Ord) :
    zeroOrdinal x \/ successorOrdinal x \/ limitOrdinal x.
  Proof.
    destruct x as [A f]; simpl.
    destruct (max_or_ascending A f); auto.
    destruct (EM (inhabited A)); intuition.
  Qed.

  (** Every indexed collection of classical ordinals is directed, which
      follows easily from the totality of order. *)
  Theorem ord_directed A (f:A -> Ord) : directed A f.
  Proof.
    hnf. intros a1 a2.
    destruct (order_total (f a1) (f a2)).
    - exists a2. split; auto with ord.
    - exists a1. split; auto with ord.
  Qed.

  (** Classical ordinals form a total order, so every ordinal is complete. *)
  Theorem ord_complete (x:Ord) : complete x.
  Proof.
    induction x as [A f]; simpl; intuition.
    apply ord_directed.
  Qed.

  (** Classical ordinals are well-ordered by <=. More precisely,
      every nonempty collection of ordinals (as defined by a predicate)
      has a least element.
   *)
  Lemma ord_well_ordered (P:Ord -> Prop) :
    forall o, P o -> exists o0, P o0 /\ forall o', P o' -> o0 <= o'.
  Proof.
    induction o as [o Hind] using ordinal_induction. intros HP.
    destruct (EM (exists o1, P o1 /\ (o1 < o))).
    - destruct H as [o1 [H H1]].
      apply (Hind o1); auto.
    - exists o. split; auto.
      intros o' Ho'.
      apply ord_swizzle. intro.
      elim H. exists o'. split; auto.
  Qed.

  (** As a consequence, every nonempty indexed collection of ordinals has a least element. *)
  Corollary ord_well_ordered_indexed A (f:A -> Ord) (Hinh:inhabited A) :
    exists a, forall a', f a <= f a'.
  Proof.
    set (P o := exists a, f a = o).
    destruct Hinh as [a].
    assert (Ha : P (f a)).
    { hnf. exists a; auto. }
    destruct (ord_well_ordered P (f a) Ha) as [o0 [Ho0 Hleast]].
    destruct Ho0 as [a0 Ha0]. subst o0.
    exists a0. intros; apply Hleast.
    red. eauto.
  Qed.

  (** Classically, we can provide a more traditional induction principle for ordinals
      that has cases for the three classes of ordinal.
    *)
  Lemma classical_ordinal_induction (P:Ord -> Prop) :
    (forall x y, x ≈ y -> P x -> P y) ->
    P 0 ->
    (forall o, P o -> P (succOrd o)) ->
    (forall x, (forall a, a < x -> P a) -> limitOrdinal x -> P x) ->
    forall x, P x.
  Proof.
    intros Heq Hzero Hsucc Hlimit.
    induction x as [x Hind] using ordinal_induction.
    destruct (ordinal_discriminate x) as [H|[H|H]].
    - apply Heq with zeroOrd.
      symmetry. apply ord_isZero; auto.
      apply Hzero.
    - rewrite ord_isSucc in H.
      destruct H as [o Ho].
      apply Heq with (succOrd o).
      symmetry; auto.
      apply Hsucc.
      apply Hind.
      apply ord_lt_le_trans with (succOrd o).
      apply succ_lt.
      destruct Ho; auto.
    - apply Hlimit; auto.
  Qed.

  Lemma inf_loop_member (HC:DependentFunctionalChoice) :
    forall x A f,
      infOrd_loop x A f ≈ x \/ exists i, infOrd_loop x A f ≈ f i.
  Proof.
    intros.
    destruct (order_total x (infOrd_loop x A f)).
    - left. split; auto.
      apply inf_loop_lower_bound.
    - destruct (EM (exists i:A, infOrd_loop x A f >= f i)).
      + destruct H0 as [i H0].
        right. exists i.
        split; auto.
        apply inf_loop_lower_bound.
      + assert (Hlt: forall i:A, infOrd_loop x A f < f i).
        intros.
        destruct (order_total (f i) (infOrd_loop x A f)); auto.
        elim H0; eauto.
        assert (succOrd (infOrd_loop x A f) <= infOrd_loop x A f).
        { apply inf_loop_greatest; auto.
          apply succ_least. auto.
          intros. apply succ_least; auto. }
        rewrite ord_le_unfold in H1.
        simpl in H1. specialize (H1 tt).
        elim (ord_lt_irreflexive (infOrd_loop x A f)); auto.
  Qed.

  Theorem inf_member (HC:DependentFunctionalChoice) :
    forall A i0 f, exists i, infOrd A i0 f ≈ f i.
  Proof.
    intros.
    unfold infOrd.
    destruct (inf_loop_member HC (f i0) A f); eauto.
  Qed.

End classic.

(** Now, we show some reverse results. In particular, we will show how certain
    reasoning principles about our presentation of ordinals imply non-constructive
    principles. The workhorse of these results will be the truth ordinal,
    which is 0 for a false proposition and 1 for a true proposition. The main
    results follow from the fact that being able to distinguish which of these cases
    holds is equivalent to the excluded middle.
*)

Definition truth_ord (P:Prop) := ord P (fun H => 0).

Lemma truth_ord_false : forall (P:Prop), ~P -> truth_ord P ≈ 0.
Proof.
  intros P H.
  split.
  - rewrite ord_le_unfold. intro H1. simpl in *. contradiction.
  - apply zero_least.
Qed.

Lemma truth_ord_true : forall (P:Prop), P -> truth_ord P ≈ 1.
Proof.
  intros P H.
  split.
  - rewrite ord_le_unfold; simpl; intros.
    apply succ_lt.
  - rewrite ord_le_unfold; simpl; intros.
    unfold truth_ord.
    rewrite ord_lt_unfold. exists H. simpl.
    reflexivity.
Qed.

(** ** The truth values inside the ordinals

    [truth_ord P] is the set [{0 | P}], a subset of [1 = {0}], and the
    truth values are exactly the subsets of [1]: [truth_ord] is the
    subobject classifier [Ω] of the ambient constructive universe, embedded
    as the initial segment [≤ 1] of the trees.  It reflects implication
    ([truth_ord_le_iff]), and every tree [≤ 1] is a truth ordinal
    ([le_one_truth_ord]), so trees [≤ 1] up to [≈] are propositions up to
    [↔] ([truth_ord_omega]).  Completeness picks out the decidable truth
    values ([truth_ord_complete_iff]): the complete trees [≤ 1] are, up to
    [≈], just [0] and [1] ([complete_le_one]), the classifier [2] of
    decidable subobjects. *)

Lemma truth_ord_le_one P : truth_ord P ≤ 1.
Proof. unfold truth_ord. rewrite ord_le_unfold; simpl; intros. apply succ_lt. Qed.

Theorem truth_ord_le_iff P Q : truth_ord P ≤ truth_ord Q <-> (P -> Q).
Proof.
  split.
  - intros H p.
    assert (H0 : 0 < truth_ord Q).
    { apply ord_lt_le_trans with (truth_ord P); auto.
      unfold truth_ord. rewrite ord_lt_unfold. exists p. simpl. reflexivity. }
    unfold truth_ord in H0. rewrite ord_lt_unfold in H0. destruct H0 as [q _]. exact q.
  - intro H. unfold truth_ord. rewrite ord_le_unfold. intro p. simpl.
    rewrite ord_lt_unfold. exists (H p). simpl. reflexivity.
Qed.

Theorem le_one_truth_ord x : x ≤ 1 -> x ≈ truth_ord (0 < x).
Proof.
  intro Hx. split.
  - rewrite ord_le_unfold. intro i.
    assert (H0 : 0 < x).
    { rewrite ord_lt_unfold. exists i. apply zero_least. }
    unfold truth_ord. rewrite ord_lt_unfold. exists H0. simpl.
    assert (Hi : x i < 1) by (apply ord_lt_le_trans with x; auto; apply index_lt).
    rewrite ord_lt_unfold in Hi. destruct Hi as [[] Hi]. exact Hi.
  - unfold truth_ord. rewrite ord_le_unfold. intro H0. simpl. exact H0.
Qed.

(** The trees [≤ 1], up to [≈], are the propositions, up to [↔]. *)
Theorem truth_ord_omega :
  (forall P Q, truth_ord P ≈ truth_ord Q <-> (P <-> Q)) /\
  (forall P, truth_ord P ≤ 1) /\
  (forall x, x ≤ 1 -> exists P, x ≈ truth_ord P).
Proof.
  split; [|split].
  - intros P Q. split.
    + intros [H1 H2]. split; apply truth_ord_le_iff; auto.
    + intros [H1 H2]. split; apply truth_ord_le_iff; auto.
  - apply truth_ord_le_one.
  - intros x Hx. exists (0 < x). apply le_one_truth_ord; auto.
Qed.

Theorem truth_ord_complete_iff P : complete (truth_ord P) <-> (P \/ ~P).
Proof.
  unfold truth_ord. simpl. split.
  - intros [_ [[[p]|Hn] _]]; [left; exact p | right; intro p; apply Hn; exact (inhabits p)].
  - intros HP. split; [|split].
    + intros p1 p2. exists p1. split; reflexivity.
    + destruct HP as [p|np]; [left; exact (inhabits p) | right; intros [p]; exact (np p)].
    + intros; apply zero_complete.
Qed.

(** The complete trees [≤ 1] are [0] and [1]. *)
Theorem complete_le_one x : complete x -> x ≤ 1 -> x ≈ 0 \/ x ≈ 1.
Proof.
  intros Hc Hx.
  destruct (complete_zeroDec x Hc) as [H0|H0].
  - left. split; auto with ord.
  - right. split; auto. apply succ_least. exact H0.
Qed.

Lemma zero_dec_EM :
  (forall x, x <= 1 -> x <= 0 \/ 0 < x) ->
  excluded_middle.
Proof.
  intros Hzdec P.
  destruct (Hzdec (truth_ord P)).
  - rewrite ord_le_unfold.
    simpl; intros.
    apply succ_lt.
  - right.
    intro H1.
    destruct (ord_le_subord _ _ H H1) as [[] _].
  - left.
    rewrite ord_lt_unfold in H.
    destruct H; auto.
Qed.

Lemma order_total_EM :
  (forall x y, x <= y \/ y < x) ->
  excluded_middle.
Proof.
  intro; apply zero_dec_EM.
  intros; auto.
Qed.

(** Totality of the order on ordinals is equivalent to excluded middle. *)
Theorem order_total_iff_EM :
  (forall x y, x <= y \/ y < x) <-> excluded_middle.
Proof.
  split; [ apply order_total_EM | intros EM x y; exact (order_total EM x y) ].
Qed.

Theorem order_splits_EM:
  (forall (x y:Ord), x ≤ y <-> (x < y \/ x ≈ y)) ->
  excluded_middle.
Proof.
  intros H P.
  assert (HP: truth_ord P <= 1).
  { apply strict_sup_least; intro Hp; auto with ord. }
  rewrite H in HP.
  destruct HP as [HP|HP].
  - right. intro Hp.
    rewrite ord_lt_unfold in HP. destruct HP as [[] HP]. simpl in *.
    rewrite ord_le_unfold in HP.
    specialize (HP Hp).
    rewrite ord_lt_unfold in HP. destruct HP as [[] HP].
  - destruct HP as [_ HP].
    rewrite ord_le_unfold in HP.
    specialize (HP tt). simpl in HP.
    rewrite ord_lt_unfold in HP. destruct HP as [HP _]. simpl in *.
    auto.
Qed.

(** Completeness is intensional: it is not invariant under ≈.  The
    ordinal with children n ⊔ [P] is equivalent to ω, which is complete,
    but completeness of its child 0 ⊔ [P] decides P. *)
Theorem complete_intensional_EM :
  (forall x y, x ≈ y -> complete x -> complete y) ->
  excluded_middle.
Proof.
  intros H P.
  set (y := ord nat (fun n => natOrdSize n ⊔ truth_ord P)).
  assert (Hy : ω ≈ y).
  { split.
    - rewrite ord_le_unfold. intro n. simpl.
      rewrite ord_lt_unfold. exists n. simpl. apply lub_le1.
    - rewrite ord_le_unfold. intro n. simpl.
      rewrite ord_lt_unfold. exists (S n). simpl.
      apply lub_least.
      + apply ord_lt_le. apply succ_lt.
      + rewrite ord_le_unfold. intro p. simpl.
        apply ord_le_lt_trans with (natOrdSize n); [ apply zero_least | apply succ_lt ]. }
  generalize (complete_subord y (H _ _ Hy omega_complete) 0%nat).
  simpl. intro Hc.
  destruct (complete_zeroDec _ Hc) as [Hz|Hz].
  - right. intro p.
    apply (ord_lt_irreflexive 0).
    apply ord_lt_le_trans with (0 ⊔ truth_ord P); auto.
    apply ord_lt_le_trans with (truth_ord P); [| apply lub_le2 ].
    unfold truth_ord. rewrite ord_lt_unfold. exists p. simpl. reflexivity.
  - apply lub_lt in Hz. destruct Hz as [Hz|Hz].
    + rewrite ord_lt_unfold in Hz. destruct Hz as [[] _].
    + unfold truth_ord in Hz. rewrite ord_lt_unfold in Hz.
      destruct Hz as [p _]. left. exact p.
Qed.

Lemma complete_EM :
  (forall x, complete x) ->
  excluded_middle.
Proof.
  intro. apply zero_dec_EM.
  intros; apply complete_zeroDec; auto.
Qed.

Lemma ord_well_ordered_WEM :
  (forall (P:Ord -> Prop),
     forall o, P o -> exists o0, P o0 /\ forall o', P o' -> o0 <= o') ->
  weak_excluded_middle.
Proof.
  intros Hwo P.
  set (X o := o = truth_ord P \/ o = truth_ord (~P)).
  assert (X (truth_ord P)) by (hnf; auto).
  destruct (Hwo X _ H) as [x0 [Hx0 Hleast]].
  hnf in Hx0. destruct Hx0; subst x0.
  - right. intro HP.
    assert (truth_ord P <= truth_ord (~P)).
    apply Hleast.
    hnf. auto.
    rewrite ord_le_unfold in H0.
    specialize (H0 HP).
    rewrite ord_lt_unfold in H0.
    destruct H0.
    hnf in x. auto.
  - left; intro HNP.
    assert (truth_ord (~P) <= truth_ord P).
    apply Hleast.
    hnf. auto.
    rewrite ord_le_unfold in H0.
    specialize (H0 HNP).
    rewrite ord_lt_unfold in H0.
    destruct H0.
    hnf in x. auto.
Qed.

Lemma directed_WEM :
  (forall x, directed (ordCarrier x) (ordSize x)) ->
  weak_excluded_middle.
Proof.
  intros H P.
  set (x := ord bool (fun b => if b then truth_ord P else truth_ord (~P))).
  destruct (H x true false) as [b [Hb1 Hb2]]. simpl in *.
  destruct b.
  - left. intro HNP.
    rewrite ord_le_unfold in Hb2.
    generalize (Hb2 HNP).
    rewrite ord_lt_unfold. intros [HP _].
    apply HNP; auto.
  - right. intro HP.
    rewrite ord_le_unfold in Hb1.
    generalize (Hb1 HP).
    rewrite ord_lt_unfold. intros [HNP _].
    apply HNP; auto.
Qed.

Lemma inf_member_WEM :
  (forall A i0 f, exists i, infOrd A i0 f ≈ f i) ->
  weak_excluded_middle.
Proof.
  intros H P.
  destruct (H bool true (fun b:bool => if b then truth_ord P else truth_ord (~P))) as [i Hi].
  destruct i.
  - simpl in *.
    right. intro HP.
    destruct Hi.
    rewrite ord_le_unfold in H1.
    specialize (H1 HP). simpl in H1.
    rewrite ord_lt_unfold in H1. simpl in H1.
    destruct H1 as [[? ?] ?]. simpl in *.
    destruct (o false); auto.
  - left. intro HNP.
    destruct Hi.
    rewrite ord_le_unfold in H1.
    specialize (H1 HNP). simpl in H1.
    rewrite ord_lt_unfold in H1. simpl in H1.
    destruct H1 as [[? ?] ?]. simpl in *.
    auto.
Qed.


Definition truth_ord' (P:Prop) := supOrd (fun n => 1 ⊔ (ord P (fun H => natOrdSize n))).

Lemma truth_ord'_false (P:Prop) : ~P -> truth_ord' P ≈ 1.
Proof.
  intro H. unfold truth_ord'; split.
  - apply sup_least; intro n.
    apply lub_least; auto with ord.
    rewrite ord_le_unfold. simpl; intros.
    elim H; auto.
  - rewrite <- (sup_le _ _ 0%nat).
    apply lub_le1.
Qed.

Lemma truth_ord'_true (P:Prop) : P -> truth_ord' P ≈ ω.
Proof.
  intro H. unfold truth_ord'; split.
  - apply sup_least; intro n.
    apply lub_least; auto with ord.
    rewrite ord_le_unfold. simpl; intros.
    rewrite ord_lt_unfold. simpl. exists n. auto with ord.
  - rewrite ord_le_unfold; intro n.
    rewrite <- (sup_le _ _ n).
    rewrite <- lub_le2.
    rewrite ord_lt_unfold. exists H. simpl.
    auto with ord.
Qed.

Lemma truth_ord'_complete P : complete (truth_ord' P).
Proof.
  unfold truth_ord'. rewrite sup_unfold. simpl. intuition.
  - unfold directed.
    intros [n1 q1] [n2 q2]. simpl.
    destruct q1; destruct q2; simpl.
    + exists (existT _ 0%nat (inl tt)). simpl; split; auto with ord.
    + exists (existT _ n2 (inr p)); simpl; split; auto with ord.
    + exists (existT _ n1 (inr p)); simpl; split; auto with ord.
    + exists (existT _ (Nat.max n1 n2) (inr p)); simpl; split.
      apply natOrdSize_monotone; apply PeanoNat.Nat.le_max_l.
      apply natOrdSize_monotone; apply PeanoNat.Nat.le_max_r.
  - left. exact (inhabits (existT _ 0%nat (inl tt))).
  - destruct a; simpl.
    revert o.
    rewrite lub_unfold.
    simpl. intros [| _].
    apply zero_complete.
    apply natOrdSize_complete.
Qed.

Lemma succ_limit_dec_EM :
  (forall x, 0 < x -> x <= ω -> complete x -> successorOrdinal x \/ limitOrdinal x) ->
  excluded_middle.
Proof.
  intros Hdec P.
  destruct (Hdec (truth_ord' P)).
  - unfold truth_ord'.
    rewrite <- (sup_le _ _ 0%nat).
    rewrite <- lub_le1.
    apply succ_lt.
  - unfold truth_ord'.
    apply sup_least. intro i.
    apply lub_least.
    apply succ_least.
    apply (index_lt _ 0%nat).
    rewrite ord_le_unfold; simpl; intros.
    apply index_lt.
  - apply truth_ord'_complete.
  - hnf in H; simpl in H.
    destruct H as [[i s]H].
    destruct s; simpl in *.
    + right; intro HP.
      generalize (H (existT _ 1%nat (inr HP))).
      simpl.
      intro.
      destruct (ord_le_subord _ _ H0 tt) as [[] _].
    + right; intro HP.
      generalize (H (existT _ (S i) (inr HP))).
      simpl.
      intro.
      rewrite ord_le_unfold in H0. simpl in *.
      generalize (H0 tt).
      apply ord_lt_irreflexive.
  - left.
    destruct H.
    simpl in H0.
    hnf in H0.
    destruct (H0 (existT _ O (inl tt))) as [[i q] H1].
    destruct q; auto. simpl in *.
    apply ord_lt_irreflexive in H1. elim H1.
Qed.

End classical.
