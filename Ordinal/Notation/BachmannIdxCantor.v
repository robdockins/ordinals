From Stdlib Require Import Setoid.
From Stdlib Require Import Morphisms.
From Stdlib Require Import List.
From Stdlib Require Import Lia.

Import ListNotations.
Open Scope list.

Unset Printing Records.

From Ordinal Require Import Defs.
From Ordinal Require Import Operators.
From Ordinal Require Import Arith.
From Ordinal Require Import Cantor.
From Ordinal Require Import Fixpoints.
From Ordinal Require Import VeblenDefs.
From Ordinal Require Import VeblenCon.
From Ordinal Require Import BachmannDefs.
From Ordinal Require Import BachmannNormal.
From Ordinal Require Import BachmannAgree.
From Ordinal Require Import BachmannFacts.
From Ordinal Require Import Notation.CantorDecomposition.
From Ordinal Require Import Notation.BachmannNotation.
From Ordinal Require Import Notation.BachmannCantor.
From Ordinal Require Import Notation.BachmannBound.

Open Scope ord_scope.

(** * Bachmann indices as a Cantor notation system

    An index [Ω^e·c + r] ([BIdx]) is read as an ordinal by interpreting
    Ω as an ε-number [Ωs] above every countable notation:
    [I (Ω^e·c + r) = Ωs^(I e) · c + I r].  Under this reading the normal
    indices ([BI_nf]) form a Cantor notation system
    ([BI_has_cantor_decomposition]), so they inherit natural sum,
    natural product and ω-exponentiation with all their laws
    ([CantorDecomposition], [CantorProduct]).  This is the ordinal
    arithmetic of Howard's assignment for T_O ([HowardPlan.md],
    milestone 3b): vectors of indices, whose level-0 entry is collapsed
    by Bachmann's φ.

    The decomposition writes [Ωs^e · ω^γ] as [ω^(Ωs·e + γ)]; the index
    for [Ωs·e + γ] multiplies the exponents of [e] by Ω on the left
    ([omul1], using [1 + f], [onep]) and appends [γ] ([app0]).
    Recomposition inverts this ([splitD], [divΩ]) and merges terms with
    equal Ω-exponents. *)

(** ** The reading of Ω *)

Definition Ωs : Ord := ε BHO1.

Lemma Ωs_complete : complete Ωs.
Proof. apply ε_complete, BHO1_complete. Qed.

Lemma Ωs_fix : expOrd ω Ωs ≈ Ωs.
Proof. symmetry. apply ε_fixpoint. Qed.

Lemma BHO1_le_Ωs : BHO1 ≤ Ωs.
Proof. apply increasing_inflationary. intros; apply ε_increasing; auto. Qed.

Lemma BS_lt_Ωs x : BS_nf x -> BS_denote x < Ωs.
Proof.
  intro H. eapply ord_lt_le_trans; [ apply (proj1 BNotation_bounded x H) | apply BHO1_le_Ωs ].
Qed.

Lemma Ωs_pos : 0 < Ωs.
Proof. rewrite <- Ωs_fix. apply expOrd_nonzero. Qed.

Lemma Ωs_gt1 : 1 < Ωs.
Proof.
  apply ord_lt_le_trans with (natOrdSize 2).
  - apply (natOrdSize_increasing 1 2). lia.
  - transitivity BHO1; [ apply BHO1_inf | apply BHO1_le_Ωs ].
Qed.

(** ** The reading of indices *)

Fixpoint I (T:BIdx) : Ord :=
  match T with
  | BIZ => 0
  | BIC e c r => expOrd Ωs (I e) * BS_denote c + I r
  end.

Lemma I_complete T : complete (I T).
Proof.
  induction T as [|e IHe c r IHr]; simpl; [ apply zero_complete | ].
  apply addOrd_complete; auto. apply mulOrd_complete; auto using BS_complete.
  apply expOrd_complete; auto using Ωs_pos, Ωs_complete.
Qed.

Lemma pow_pos a : 0 < expOrd Ωs a.
Proof. apply expOrd_nonzero. Qed.

(** [Ωs^a · c + t < Ωs^a · (c+1)] when [t < Ωs^a]. *)
Lemma term_lt_succ a c t : t < expOrd Ωs a -> expOrd Ωs a * c + t < expOrd Ωs a * succOrd c.
Proof.
  intro Ht. rewrite mulOrd_succ. apply addOrd_increasing. exact Ht.
Qed.

(** [Ωs^a · c ≤ Ωs^(a+1) ≤ Ωs^b] when [c < Ωs] and [a < b]. *)
Lemma term_lt_pow a b c t : c < Ωs -> a < b -> t < expOrd Ωs a ->
  expOrd Ωs a * c + t < expOrd Ωs b.
Proof.
  intros Hc Hab Ht.
  eapply ord_lt_le_trans; [ apply term_lt_succ; exact Ht | ].
  transitivity (expOrd Ωs a * Ωs).
  - apply mulOrd_monotone2. apply succ_least. exact Hc.
  - rewrite <- expOrd_succ by apply Ωs_pos. apply expOrd_monotone. apply succ_least. exact Hab.
Qed.

Lemma pow_le_term a c t : 0 < c -> expOrd Ωs a ≤ expOrd Ωs a * c + t.
Proof.
  intro Hc. transitivity (expOrd Ωs a * c); [ | apply addOrd_le1 ].
  transitivity (expOrd Ωs a * 1); [ rewrite mulOrd_one_r; reflexivity | ].
  apply mulOrd_monotone2. apply succ_least. exact Hc.
Qed.

Lemma ieq_I T T' : ieq T T' -> I T ≈ I T'.
Proof.
  induction 1 as [|e c r e' c' r' He IHe Hc Hr IHr]; simpl; [ reflexivity | ].
  rewrite IHe, Hc, IHr. reflexivity.
Qed.

Definition lead_lt (T a:BIdx) : Prop :=
  match T with BIZ => True | BIC e _ _ => ilt e a end.

Lemma ilt_I_aux n :
  (forall x y, (BI_size x + BI_size y < n)%nat -> BI_nf x -> BI_nf y -> ilt x y -> I x < I y) /\
  (forall T a, (BI_size T + BI_size a < n)%nat -> BI_nf T -> BI_nf a -> lead_lt T a ->
               I T < expOrd Ωs (I a)).
Proof.
  induction n as [|n [IH1 IH2]]; [ split; intros; lia | ].
  split.
  - intros x y Hsz Hx Hy Hlt.
    destruct Hlt as [e' c' r' | e c r e' c' r' Hee | e c r e' c' r' Hee Hcc | e c r e' c' r' Hee Hcc Hrr].
    + simpl. eapply ord_lt_le_trans; [ apply pow_pos | apply pow_le_term ]. apply Hy.
    + simpl in Hsz |- *. destruct Hx as [He [Hc [_ [Hr Hl]]]]. destruct Hy as [He' [_ [Hc' _]]].
      eapply ord_lt_le_trans; [ | apply (pow_le_term _ _ _ Hc') ].
      apply term_lt_pow; [ apply BS_lt_Ωs; auto | apply IH1; auto; lia | ].
      apply IH2; auto; lia.
    + simpl in Hsz |- *. destruct Hx as [He [Hc [_ [Hr Hl]]]].
      rewrite (ieq_I _ _ Hee).
      apply ord_lt_le_trans with (expOrd Ωs (I e') * succOrd (BS_denote c)).
      * apply term_lt_succ. rewrite <- (ieq_I _ _ Hee). apply IH2; auto; lia.
      * transitivity (expOrd Ωs (I e') * BS_denote c'); [ | apply addOrd_le1 ].
        apply mulOrd_monotone2. apply succ_least. exact Hcc.
    + simpl in Hsz |- *. destruct Hx as [_ [_ [_ [Hr _]]]]. destruct Hy as [_ [_ [_ [Hr' _]]]].
      rewrite (ieq_I _ _ Hee), Hcc. apply addOrd_increasing. apply IH1; auto; lia.
  - intros T a Hsz HT Ha Hl. destruct T as [|e c r]; simpl in *; [ apply pow_pos | ].
    destruct HT as [He [Hc [_ [Hr Hlb]]]].
    apply term_lt_pow; [ apply BS_lt_Ωs; auto | apply IH1; auto; lia | ].
    apply IH2; [ lia | exact Hr | exact He | destruct r; exact Hlb ].
Qed.

Lemma ilt_I x y : BI_nf x -> BI_nf y -> ilt x y -> I x < I y.
Proof. intros. apply (proj1 (ilt_I_aux (S (BI_size x + BI_size y)))); auto. Qed.

Lemma tail_lt T a : BI_nf T -> BI_nf a -> lead_lt T a -> I T < expOrd Ωs (I a).
Proof. intros. apply (proj2 (ilt_I_aux (S (BI_size T + BI_size a)))); auto. Qed.

(** ** Comparison *)

Definition icmp (x y:BIdx) : ordering := cmpI (S (BI_size x + BI_size y)) x y.

Lemma icmp_ok x y : BI_nf x -> BI_nf y -> cmpI_ok (icmp x y) x y.
Proof. intros. apply (proj2 (cmp_correct (S (BI_size x + BI_size y)))); auto. Qed.

Theorem icmp_correct x y : BI_nf x -> BI_nf y -> ordering_correct (icmp x y) (I x) (I y).
Proof.
  intros Hx Hy. assert (H := icmp_ok x y Hx Hy).
  destruct (icmp x y); simpl in *.
  - apply ilt_I; auto.
  - apply ieq_I; auto.
  - apply ilt_I; auto.
Qed.

Lemma icmp_eq x y : BI_nf x -> BI_nf y -> icmp x y = EQ -> x = y.
Proof. intros. apply (proj2 (cmp_eq (S (BI_size x + BI_size y))) x y); auto. Qed.

Lemma I_lt_ilt x y : BI_nf x -> BI_nf y -> I x < I y -> ilt x y.
Proof.
  intros Hx Hy H. assert (Hok := icmp_ok x y Hx Hy). assert (Hc := icmp_correct x y Hx Hy).
  destruct (icmp x y); simpl in *; auto.
  - elim (ord_lt_irreflexive (I x)). rewrite Hc at 2. exact H.
  - elim (ord_lt_irreflexive (I x)). transitivity (I y); auto.
Qed.

Lemma I_inj x y : BI_nf x -> BI_nf y -> I x ≈ I y -> x = y.
Proof.
  intros Hx Hy H. assert (Hc := icmp_correct x y Hx Hy).
  destruct (icmp x y) eqn:E; simpl in *.
  - elim (ord_lt_irreflexive (I x)). rewrite H at 2. exact Hc.
  - apply icmp_eq; auto.
  - elim (ord_lt_irreflexive (I x)). rewrite H at 1. exact Hc.
Qed.

(** ** Absorbing [1+] *)

Lemma additively_closed_eq x y : x ≈ y -> additively_closed x -> additively_closed y.
Proof.
  intros Hxy H a b Ha Hb. rewrite <- Hxy. apply H; rewrite Hxy; auto.
Qed.

Lemma pow_closed a : complete a -> additively_closed (expOrd Ωs a).
Proof.
  intro Ha. apply additively_closed_eq with (expOrd ω (Ωs * a)).
  - rewrite expOrd_mul, Ωs_fix. reflexivity.
  - apply expOmega_additively_closed. apply mulOrd_complete; auto using Ωs_complete.
Qed.

Lemma pow_gt1 a : 0 < a -> 1 < expOrd Ωs a.
Proof.
  intro Ha. eapply ord_lt_le_trans; [ apply Ωs_gt1 | ].
  rewrite <- (expOrd_one' Ωs Ωs_pos) at 1. apply expOrd_monotone. apply succ_least. exact Ha.
Qed.

Lemma onePlus_mul_closed x : additively_closed x -> 1 < x ->
  forall c, complete c -> 0 < c -> 1 + x * c ≤ x * c.
Proof.
  intros Hx H1. induction c as [c IH] using ordinal_induction. intros Hc Hc0.
  destruct c as [C h]. rewrite mulOrd_unfold. simpl.
  rewrite ord_lt_unfold in Hc0. destruct Hc0 as [i0 _].
  rewrite (addOrd_continuous 1 C (fun i => x * h i + x) i0).
  apply sup_least. intro i. rewrite <- (sup_le _ _ i).
  rewrite addOrd_assoc.
  assert (Hci : complete (h i)) by (apply (complete_subord (ord C h)); auto).
  destruct (complete_zeroDec (h i) Hci) as [Hz|Hp].
  - transitivity ((1 + 0) + x).
    + apply addOrd_monotone; [ | reflexivity ]. apply addOrd_monotone; [ reflexivity | ].
      rewrite Hz. rewrite mulOrd_zero_r. reflexivity.
    + rewrite addOrd_zero_r. transitivity x; [ | apply addOrd_le2 ].
      apply additively_closed_collapse; auto.
  - apply addOrd_monotone; [ | reflexivity ].
    apply IH; auto. apply (index_lt (ord C h) i).
Qed.

(** ** Ω times an index: [1 + e], [e - 1], [Ω·e], [x + γ] *)

Definition one : BSmall := BN BIZ BZ.

Definition onep (e:BIdx) : BIdx :=
  match e with
  | BIZ => BIC BIZ one BIZ
  | BIC BIZ (BN BIZ y) r => BIC BIZ (BN BIZ (BN BIZ y)) r
  | _ => e
  end.

Definition pred1 (e:BIdx) : BIdx :=
  match e with
  | BIC BIZ (BN BIZ y) r => match y with BZ => r | _ => BIC BIZ y r end
  | _ => e
  end.

Lemma nf_exp0_tail c r : BI_nf (BIC BIZ c r) -> r = BIZ.
Proof.
  intros [_ [_ [_ [_ Hl]]]]. destruct r as [|e2 c2 r2]; auto. simpl in Hl. inversion Hl.
Qed.

Lemma BS_denote_BZ : BS_denote BZ = 0.
Proof. reflexivity. Qed.

Lemma one_nf : BS_nf one.
Proof.
  unfold one. cbn [BS_nf BI_nf Klt]. repeat split.
  rewrite BS_denote_onePlus, BS_denote_BZ. apply onePlus_nonzero.
Qed.

Lemma one_pos : 0 < BS_denote one.
Proof. unfold one. rewrite BS_denote_onePlus. apply onePlus_nonzero. Qed.

Lemma BN_onePlus_nf y : BS_nf (BN BIZ y) -> BS_nf (BN BIZ (BN BIZ y)).
Proof.
  intro H. assert (H' := H). destruct H' as [_ [Hy [Hlt _]]].
  cbn [BS_nf BI_nf Klt]. repeat split; auto.
  rewrite !BS_denote_onePlus. rewrite BS_denote_onePlus in Hlt. apply addOrd_increasing. exact Hlt.
Qed.

(** A normal [1 + y] has [y] finite: zero or another [1 + y']. *)
Lemma BS_fin y : BS_nf (BN BIZ y) -> y = BZ \/ exists y', y = BN BIZ y'.
Proof.
  intros [_ [Hy [Hlt _]]]. destruct y as [|T z]; auto.
  destruct T as [|e c r]; eauto.
  exfalso. rewrite BS_denote_onePlus in Hlt.
  destruct Hy as [HT [Hz _]].
  assert (Habs : 1 + BS_denote (BN (BIC e c r) z) ≤ BS_denote (BN (BIC e c r) z)).
  { exact (proj1 (bphi_onePlus_absorb (BI_denote (BIC e c r)) (BS_denote z)
                   (BI_good _) (BI_inh e c r (proj1 (proj2 (proj2 HT)))) (BS_complete z))). }
  apply (ord_lt_irreflexive (BS_denote (BN (BIC e c r) z))).
  eapply ord_lt_le_trans; [ exact Hlt | exact Habs ].
Qed.

Lemma onep_nf e : BI_nf e -> BI_nf (onep e).
Proof.
  intro H. destruct e as [|f c r]; [ cbn [onep BI_nf]; repeat split; auto using one_nf, one_pos | ].
  destruct f as [|f1 c1 r1]; [ | exact H ].
  destruct c as [|T y]; [ exact H | ]. destruct T as [|e2 c2 r2]; [ | exact H ].
  destruct H as [Hf [Hc [Hc0 [Hr Hl]]]].
  cbn [onep BI_nf]. split; [ exact Logic.I | ]. split; [ apply BN_onePlus_nf; exact Hc | ].
  split; [ rewrite BS_denote_onePlus; apply onePlus_nonzero | ]. split; [ exact Hr | exact Hl ].
Qed.

Lemma onep_ne e : onep e <> BIZ.
Proof.
  destruct e as [|[|f1 c1 r1] [|[|e2 c2 r2] y] r]; simpl; discriminate.
Qed.

Lemma I_onep e : BI_nf e -> I (onep e) ≈ 1 + I e.
Proof.
  intro H. destruct e as [|f c r].
  - cbn [I onep]. rewrite expOrd_zero, mulOrd_one_l, !addOrd_zero_r.
    unfold one. rewrite BS_denote_onePlus, BS_denote_BZ, addOrd_zero_r. reflexivity.
  - destruct f as [|f1 c1 r1].
    + rewrite (nf_exp0_tail _ _ H) in *.
      destruct c as [|T y]; [ elim (ord_lt_irreflexive 0); apply H | ].
      destruct T as [|e2 c2 r2].
      * cbn [I onep]. rewrite expOrd_zero, !mulOrd_one_l, !addOrd_zero_r.
        rewrite (BS_denote_onePlus (BN BIZ y)). reflexivity.
      * cbn [I onep]. rewrite expOrd_zero, mulOrd_one_l, addOrd_zero_r.
        destruct H as [_ [Hc _]]. destruct Hc as [HT [Hy _]].
        symmetry. split.
        -- exact (proj1 (bphi_onePlus_absorb (BI_denote (BIC e2 c2 r2)) (BS_denote y)
                   (BI_good _) (BI_inh e2 c2 r2 (proj1 (proj2 (proj2 HT)))) (BS_complete y))).
        -- apply addOrd_le2.
    + cbn [I onep]. symmetry. split; [ | apply addOrd_le2 ].
      destruct H as [Hf [Hc [Hc0 _]]].
      rewrite addOrd_assoc. apply addOrd_monotone; [ | reflexivity ].
      apply onePlus_mul_closed; auto using BS_complete.
      * apply pow_closed. exact (I_complete (BIC f1 c1 r1)).
      * apply pow_gt1. apply (ilt_I BIZ (BIC f1 c1 r1)); [ exact Logic.I | exact Hf | apply ilt_nil ].
Qed.

Lemma onep_pred1 e : BI_nf e -> e <> BIZ -> onep (pred1 e) = e /\ BI_nf (pred1 e).
Proof.
  intros H Hne. destruct e as [|f c r]; [ tauto | ].
  destruct f as [|f1 c1 r1]; [ | split; [ reflexivity | exact H ] ].
  destruct c as [|T y]; [ split; [ reflexivity | exact H ] | ].
  destruct T as [|e2 c2 r2]; [ | split; [ reflexivity | exact H ] ].
  rewrite (nf_exp0_tail _ _ H) in *.
  assert (Hy : BS_nf (BN BIZ y)) by apply H.
  destruct (BS_fin y Hy) as [->|[y' ->]].
  - cbn [pred1 onep]. split; [ reflexivity | exact Logic.I ].
  - cbn [pred1 onep]. split; [ reflexivity | ].
    destruct Hy as [_ [Hy' _]]. cbn [BI_nf lead_below].
    split; [ exact Logic.I | ]. split; [ exact Hy' | ].
    split; [ rewrite BS_denote_onePlus; apply onePlus_nonzero | split; exact Logic.I ].
Qed.

Lemma I_pred1 e : BI_nf e -> e <> BIZ -> 1 + I (pred1 e) ≈ I e.
Proof.
  intros H Hne. destruct (onep_pred1 e H Hne) as [E Hn].
  rewrite <- I_onep by exact Hn. rewrite E. reflexivity.
Qed.

Fixpoint omul1 (e:BIdx) : BIdx :=
  match e with
  | BIZ => BIZ
  | BIC f c r => BIC (onep f) c (omul1 r)
  end.

Fixpoint divΩ (x:BIdx) : BIdx :=
  match x with
  | BIZ => BIZ
  | BIC f c r => BIC (pred1 f) c (divΩ r)
  end.

(** All Ω-exponents are nonzero. *)
Fixpoint nzx (x:BIdx) : Prop :=
  match x with
  | BIZ => True
  | BIC f _ r => f <> BIZ /\ nzx r
  end.

Lemma Ωs_pow_succ a : Ωs * expOrd Ωs a ≈ expOrd Ωs (1 + a).
Proof.
  rewrite expOrd_add, (expOrd_one' Ωs Ωs_pos). reflexivity.
Qed.

Lemma I_omul1 e : BI_nf e -> I (omul1 e) ≈ Ωs * I e.
Proof.
  induction e as [|f _ c r IHr]; intro H; simpl.
  - rewrite mulOrd_zero_r. reflexivity.
  - destruct H as [Hf [_ [_ [Hr _]]]].
    rewrite ordDistrib_left, mulOrd_assoc, Ωs_pow_succ, I_onep by exact Hf.
    rewrite IHr by exact Hr. reflexivity.
Qed.

Lemma onep_lt f2 f : BI_nf f2 -> BI_nf f -> ilt f2 f -> ilt (onep f2) (onep f).
Proof.
  intros H2 H Hlt. apply I_lt_ilt; auto using onep_nf.
  rewrite !I_onep by auto. apply addOrd_increasing. apply ilt_I; auto.
Qed.

Lemma omul1_nf e : BI_nf e -> BI_nf (omul1 e) /\ nzx (omul1 e).
Proof.
  induction e as [|f _ c r IHr]; intro H; [ split; exact Logic.I | ].
  destruct H as [Hf [Hc [Hc0 [Hr Hl]]]]. destruct (IHr Hr) as [IH1 IH2].
  simpl. repeat split; auto using onep_nf, onep_ne.
  destruct r as [|f2 c2 r2]; simpl; auto.
  apply onep_lt; auto. apply Hr.
Qed.

Lemma omul1_divΩ x : BI_nf x -> nzx x -> omul1 (divΩ x) = x.
Proof.
  induction x as [|f _ c r IHr]; intros H Hz; simpl; auto.
  destruct Hz as [Hf Hz]. destruct H as [Hfn [_ [_ [Hr _]]]].
  rewrite (proj1 (onep_pred1 f Hfn Hf)), IHr; auto.
Qed.

Lemma pred1_lt f2 f : BI_nf f2 -> BI_nf f -> f2 <> BIZ -> f <> BIZ -> ilt f2 f -> ilt (pred1 f2) (pred1 f).
Proof.
  intros H2 H Hn2 Hn Hlt.
  apply I_lt_ilt; [ apply onep_pred1; auto | apply onep_pred1; auto | ].
  apply onePlus_lt_cancel. rewrite !I_pred1 by auto. apply ilt_I; auto.
Qed.

Lemma divΩ_nf x : BI_nf x -> nzx x -> BI_nf (divΩ x).
Proof.
  induction x as [|f _ c r IHr]; intros H Hz; [ exact Logic.I | ].
  destruct Hz as [Hf Hz]. destruct H as [Hfn [Hc [Hc0 [Hr Hl]]]].
  simpl. repeat split; auto.
  - apply onep_pred1; auto.
  - destruct r as [|f2 c2 r2]; simpl; auto.
    apply pred1_lt; auto; [ apply Hr | apply Hz ].
Qed.

Fixpoint app0 (x:BIdx) (g:BSmall) : BIdx :=
  match x with
  | BIZ => match g with BZ => BIZ | _ => BIC BIZ g BIZ end
  | BIC f c r => BIC f c (app0 r g)
  end.

Lemma I_app0 x g : I (app0 x g) ≈ I x + BS_denote g.
Proof.
  induction x as [|f _ c r IHr]; simpl.
  - destruct g as [|T y]; simpl.
    + rewrite addOrd_zero_r. reflexivity.
    + rewrite expOrd_zero, mulOrd_one_l, addOrd_zero_r, addOrd_zero_l. reflexivity.
  - rewrite IHr. apply addOrd_assoc.
Qed.

Lemma app0_nf x g : BI_nf x -> nzx x -> BS_nf g ->
  BI_nf (app0 x g) /\ (forall f, f <> BIZ -> lead_below x f -> lead_below (app0 x g) f).
Proof.
  induction x as [|f _ c r IHr]; intros H Hz Hg.
  - destruct g as [|T y]; cbn [app0]; [ split; [ exact Logic.I | auto ] | ].
    split; [ cbn [BI_nf lead_below]; split; [ exact Logic.I | ]; split; [ exact Hg | ];
             split; [ apply BS_pos | split; exact Logic.I ] | ].
    intros f Hf _. destruct f; [ tauto | apply ilt_nil ].
  - destruct Hz as [Hf Hz]. destruct H as [Hfn [Hc [Hc0 [Hr Hl]]]].
    destruct (IHr Hr Hz Hg) as [IH1 IH2].
    split; [ simpl; repeat split; auto | ].
    intros f' _ Hl'. exact Hl'.
Qed.

(** Splitting an exponent [Ωs·a + γ] into [a] and [γ]. *)
Fixpoint splitT (d:BIdx) : BIdx * BSmall :=
  match d with
  | BIZ => (BIZ, BZ)
  | BIC f c r =>
      match f with
      | BIZ => (BIZ, c)
      | _ => let p := splitT r in (BIC f c (fst p), snd p)
      end
  end.

Lemma splitT_spec d : BI_nf d ->
  app0 (fst (splitT d)) (snd (splitT d)) = d /\ nzx (fst (splitT d)) /\
  BI_nf (fst (splitT d)) /\ BS_nf (snd (splitT d)) /\
  (forall f, lead_below d f -> lead_below (fst (splitT d)) f).
Proof.
  induction d as [|f _ c r IHr]; intro H; [ cbn [splitT fst snd app0 nzx BI_nf BS_nf]; repeat split; auto | ].
  destruct f as [|f1 c1 r1].
  - rewrite (nf_exp0_tail _ _ H) in *. destruct H as [_ [Hc [Hc0 _]]].
    destruct c as [|T y]; [ elim (ord_lt_irreflexive 0); exact Hc0 | ].
    cbn [splitT fst snd app0 nzx BI_nf]. split; [ reflexivity | ].
    split; [ exact Logic.I | ]. split; [ exact Logic.I | ]. split; [ exact Hc | ].
    intros; exact Logic.I.
  - destruct H as [Hfn [Hc [Hc0 [Hr Hl]]]].
    destruct (IHr Hr) as [E [Hz [Hn [Hg Hlb]]]].
    cbn [splitT fst snd app0 nzx]. rewrite E. split; [ reflexivity | ].
    split; [ split; [ discriminate | exact Hz ] | ].
    split; [ | split; [ exact Hg | intros f Hf; exact Hf ] ].
    cbn [BI_nf]. split; [ exact Hfn | ]. split; [ exact Hc | ]. split; [ exact Hc0 | ].
    split; [ exact Hn | apply Hlb; exact Hl ].
Qed.

Definition splitD (d:BIdx) : BIdx * BSmall := (divΩ (fst (splitT d)), snd (splitT d)).

Lemma I_splitD d : BI_nf d -> I d ≈ Ωs * I (fst (splitD d)) + BS_denote (snd (splitD d)).
Proof.
  intro H. destruct (splitT_spec d H) as [E [Hz [Hn [Hg _]]]].
  unfold splitD; simpl. rewrite <- I_omul1 by (apply divΩ_nf; auto).
  rewrite omul1_divΩ by auto. rewrite <- I_app0, E. reflexivity.
Qed.

Lemma splitD_nf d : BI_nf d -> BI_nf (fst (splitD d)) /\ BS_nf (snd (splitD d)).
Proof.
  intro H. destruct (splitT_spec d H) as [E [Hz [Hn [Hg _]]]].
  split; [ apply divΩ_nf | ]; auto.
Qed.

Definition D (e:BIdx) (g:BSmall) : BIdx := app0 (omul1 e) g.

Lemma I_D e g : BI_nf e -> I (D e g) ≈ Ωs * I e + BS_denote g.
Proof. intro H. unfold D. rewrite I_app0, I_omul1 by auto. reflexivity. Qed.

Lemma D_nf e g : BI_nf e -> BS_nf g -> BI_nf (D e g).
Proof.
  intros He Hg. destruct (omul1_nf e He) as [H1 H2]. apply (app0_nf _ _ H1 H2 Hg).
Qed.

(** ** Decomposition *)

Lemma pow_split a g : expOrd Ωs a * expOrd ω g ≈ expOrd ω (Ωs * a + g).
Proof. rewrite expOrd_add, expOrd_mul, Ωs_fix. reflexivity. Qed.

Fixpoint BI_decompose (x:BIdx) : list BIdx :=
  match x with
  | BIZ => []
  | BIC e c r => map (D e) (BS_decompose c) ++ BI_decompose r
  end.

Lemma each_In A (P:A -> Prop) xs x : each P xs -> In x xs -> P x.
Proof.
  induction xs as [|y ys IH]; simpl; [ tauto | ]. intros [Hy Hys] [<-|Hin]; auto.
Qed.

Lemma each_app' A (P:A -> Prop) xs ys : each P xs -> each P ys -> each P (xs ++ ys).
Proof. induction xs; simpl; tauto. Qed.

Lemma cd_app xs ys : cantor_denote I (xs ++ ys) ≈ cantor_denote I xs + cantor_denote I ys.
Proof.
  induction xs as [|x xs IH]; simpl.
  - symmetry. apply addOrd_zero_l.
  - rewrite IH. apply addOrd_assoc.
Qed.

Lemma cd_map_D e gs : BI_nf e -> each BS_nf gs ->
  cantor_denote I (map (D e) gs) ≈ expOrd Ωs (I e) * cantor_denote BS_denote gs.
Proof.
  intro He. induction gs as [|g gs IH]; simpl; intro Hg.
  - symmetry. apply mulOrd_zero_r.
  - destruct Hg as [Hg Hgs]. rewrite IH by auto. rewrite I_D by auto.
    rewrite ordDistrib_left, pow_split. reflexivity.
Qed.

Lemma cantor_ordered_app A (f:A -> Ord) xs ys :
  cantor_ordered f xs -> cantor_ordered f ys ->
  (forall x y, In x xs -> In y ys -> f y ≤ f x) -> cantor_ordered f (xs ++ ys).
Proof.
  induction xs as [|x1 xs1 IH]; simpl; intros Hx Hy Hxy; auto.
  destruct Hx as [H1 H2]. split.
  - destruct xs1 as [|x2 xs2]; simpl.
    + destruct ys as [|y ys]; auto. apply Hxy; simpl; auto.
    + exact H1.
  - apply IH; auto; intros; apply Hxy; simpl; auto.
Qed.

Lemma ordered_map_D e gs : BI_nf e -> each BS_nf gs -> cantor_ordered BS_denote gs ->
  cantor_ordered I (map (D e) gs).
Proof.
  intro He. induction gs as [|g1 gs IH]; simpl; auto. intros [Hg1 Hgs] [Ho1 Ho2].
  split; [ | apply IH; auto ].
  destruct gs as [|g2 gs2]; simpl; auto.
  rewrite !I_D by auto. apply addOrd_monotone; [ reflexivity | exact Ho1 ].
Qed.

Lemma decomp_bound r : forall e, BI_nf r -> BI_nf e -> lead_lt r e ->
  forall y, In y (BI_decompose r) -> I y < Ωs * I e.
Proof.
  induction r as [|e2 _ c2 r2 IHr]; intros e Hr He Hl y Hy; simpl in Hy; [ tauto | ].
  destruct Hr as [He2 [Hc2 [_ [Hr2 Hl2]]]].
  assert (Hle : Ωs * succOrd (I e2) ≤ Ωs * I e).
  { apply mulOrd_monotone2. apply succ_least. apply ilt_I; auto. }
  apply in_app_or in Hy. destruct Hy as [Hy|Hy].
  - apply in_map_iff in Hy. destruct Hy as [g [<- Hg]].
    destruct (cantor_decompose_correct BS_has_cantor_decomposition c2 Hc2) as [Hd1 _].
    assert (Hgn : BS_nf g) by (eapply each_In; [ exact Hd1 | exact Hg ]).
    rewrite I_D by auto. eapply ord_lt_le_trans; [ | exact Hle ].
    rewrite mulOrd_succ. apply addOrd_increasing. apply BS_lt_Ωs; auto.
  - eapply ord_lt_le_trans; [ apply (IHr e2); auto; destruct r2; exact Hl2 | ].
    eapply ord_le_trans; [ | exact Hle ]. apply mulOrd_monotone2. apply ord_lt_le, succ_lt.
Qed.

Theorem BI_decompose_correct x : BI_nf x ->
  each BI_nf (BI_decompose x) /\ cantor_ordered I (BI_decompose x) /\
  I x ≈ cantor_denote I (BI_decompose x).
Proof.
  induction x as [|e _ c r IHr]; intro H; [ simpl; repeat split; reflexivity | ].
  destruct H as [He [Hc [Hc0 [Hr Hl]]]].
  destruct (cantor_decompose_correct BS_has_cantor_decomposition c Hc) as [Hd1 [Hd2 Hd3]].
  change (cantor_decompose BS_has_cantor_decomposition c) with (BS_decompose c) in *.
  destruct (IHr Hr) as [IH1 [IH2 IH3]].
  cbn [BI_decompose]. split; [ | split ].
  - apply each_app'; auto. clear -He Hd1. revert Hd1. generalize (BS_decompose c).
    intro l. induction l as [|g gs IH]; simpl; auto. intros [Hg Hgs]. split; auto using D_nf.
  - apply cantor_ordered_app; auto using ordered_map_D.
    intros x y Hx Hy.
    apply ord_le_trans with (Ωs * I e).
    + apply ord_lt_le. apply (decomp_bound r e); auto; destruct r; exact Hl.
    + apply in_map_iff in Hx. destruct Hx as [g [<- _]]. rewrite I_D by auto. apply addOrd_le1.
  - cbn [I]. rewrite cd_app, cd_map_D by auto. rewrite <- Hd3, <- IH3. reflexivity.
Qed.

(** ** Recomposition *)

Definition wg (g:BSmall) : BSmall := cantor_recompose BS_has_cantor_decomposition [g].

Lemma wg_spec g : BS_nf g -> BS_nf (wg g) /\ BS_denote (wg g) ≈ expOrd ω (BS_denote g).
Proof.
  intro Hg.
  destruct (cantor_recompose_correct BS_has_cantor_decomposition [g]) as [H1 H2];
    [ simpl; auto | simpl; auto | ].
  split; [ exact H1 | ]. rewrite <- H2. simpl. apply addOrd_zero_r.
Qed.

Lemma BS_add_ok a b : BS_nf a -> BS_nf b ->
  BS_denote (BS_add a b) ≈ BS_denote a + BS_denote b /\ BS_nf (BS_add a b).
Proof.
  intros Ha Hb.
  destruct (BS_add_reflects (BS_denote a) a (conj (ord_eq_refl _) Ha)
                            (BS_denote b) b (conj (ord_eq_refl _) Hb)) as [H1 H2].
  split; [ symmetry; exact H1 | exact H2 ].
Qed.

Definition addterm (d acc:BIdx) : BIdx :=
  match acc with
  | BIZ => BIC (fst (splitD d)) (wg (snd (splitD d))) BIZ
  | BIC a' c' r' =>
      match icmp (fst (splitD d)) a' with
      | EQ => BIC a' (BS_add (wg (snd (splitD d))) c') r'
      | _ => BIC (fst (splitD d)) (wg (snd (splitD d))) acc
      end
  end.

Definition BI_recompose (ds:list BIdx) : BIdx := fold_right addterm BIZ ds.

Lemma I_term d : BI_nf d ->
  expOrd Ωs (I (fst (splitD d))) * BS_denote (wg (snd (splitD d))) ≈ expOrd ω (I d).
Proof.
  intro Hd. destruct (splitD_nf d Hd) as [Ha Hg].
  rewrite (proj2 (wg_spec _ Hg)), pow_split, <- I_splitD by exact Hd. reflexivity.
Qed.

Theorem BI_recompose_correct ds : each BI_nf ds -> cantor_ordered I ds ->
  BI_nf (BI_recompose ds) /\ cantor_denote I ds ≈ I (BI_recompose ds) /\
  (forall d ds', ds = d :: ds' -> exists c r, BI_recompose ds = BIC (fst (splitD d)) c r).
Proof.
  induction ds as [|d ds IH]; intros Hn Ho.
  - split; [ exact Logic.I | ]. split; [ reflexivity | ]. intros; discriminate.
  - destruct Hn as [Hd Hn']. destruct Ho as [Ho1 Ho'].
    destruct (IH Hn' Ho') as [IH1 [IH2 IH3]].
    destruct (splitD_nf d Hd) as [Ha Hg]. destruct (wg_spec _ Hg) as [Hw1 Hw2].
    assert (Hw0 : 0 < BS_denote (wg (snd (splitD d)))) by (rewrite Hw2; apply expOrd_nonzero).
    change (BI_recompose (d :: ds)) with (addterm d (BI_recompose ds)).
    change (cantor_denote I (d :: ds)) with (expOrd ω (I d) + cantor_denote I ds).
    rewrite IH2. unfold addterm.
    destruct (BI_recompose ds) as [|a' c' r'] eqn:Eacc.
    + split; [ cbn [BI_nf lead_below]; repeat split; auto | ].
      split; [ | intros d0 ds0 E; injection E as <- <-; eauto ].
      cbn [I]. rewrite I_term by exact Hd. reflexivity.
    + destruct ds as [|d1 ds1]; [ discriminate | ].
      destruct (IH3 d1 ds1 eq_refl) as [c0 [r0 E0]].
      injection E0 as Ea' _ _.
      destruct Hn' as [Hd1 _].
      assert (IH1' := IH1). destruct IH1' as [Ha' [Hc' [Hc0' [Hr' Hl']]]].
      assert (Hcmp := icmp_correct _ _ Ha Ha').
      destruct (icmp (fst (splitD d)) a') eqn:Ec; simpl in Hcmp.
      * exfalso. apply (ord_lt_irreflexive (I d)).
        apply ord_lt_le_trans with (Ωs * I a').
        -- rewrite I_splitD by exact Hd.
           apply ord_lt_le_trans with (Ωs * succOrd (I (fst (splitD d)))).
           ++ rewrite mulOrd_succ. apply addOrd_increasing. apply BS_lt_Ωs, Hg.
           ++ apply mulOrd_monotone2. apply succ_least. exact Hcmp.
        -- transitivity (I d1); [ | exact Ho1 ].
           rewrite (I_splitD d1 Hd1), Ea'. apply addOrd_le1.
      * assert (Eq : fst (splitD d) = a') by (apply icmp_eq; auto). rewrite <- Eq in *.
        destruct (BS_add_ok _ _ Hw1 Hc') as [Hs1 Hs2].
        split; [ | split ].
        -- cbn [BI_nf]. repeat split; auto.
           rewrite Hs1. eapply ord_lt_le_trans; [ exact Hw0 | apply addOrd_le1 ].
        -- cbn [I]. rewrite Hs1, ordDistrib_left, <- addOrd_assoc, I_term by exact Hd. reflexivity.
        -- intros d0 ds0 E; injection E as <- <-; eauto.
      * split; [ | split ].
        -- cbn [BI_nf]. repeat split; auto. cbn [lead_below]. apply I_lt_ilt; auto.
        -- cbn [I]. rewrite I_term by exact Hd. reflexivity.
        -- intros d0 ds0 E; injection E as <- <-; eauto.
Qed.

Definition BI_has_cantor_decomposition : has_cantor_decomposition I BI_nf :=
  {| cantor_decomp_compare := icmp
   ; cantor_decompose := BI_decompose
   ; cantor_recompose := BI_recompose
   ; cantor_decomp_complete := I_complete
   ; cantor_decomp_compare_correct := icmp_correct
   ; cantor_decompose_correct := BI_decompose_correct
   ; cantor_recompose_correct := fun xs H1 H2 =>
       conj (proj1 (BI_recompose_correct xs H1 H2)) (proj1 (proj2 (BI_recompose_correct xs H1 H2)))
   |}.
