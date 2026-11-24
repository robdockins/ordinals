From Stdlib Require Import Setoid.
From Stdlib Require Import Morphisms.
From Stdlib Require Import List.
From Stdlib Require Import Permutation.
From Stdlib Require Import Lia.

Import ListNotations.
Open Scope list.

Unset Printing Records.

From Ordinal Require Import Defs.
From Ordinal Require Import Operators.
From Ordinal Require Import Arith.
From Ordinal Require Import Cantor.
From Ordinal Require Import Fixpoints.
From Ordinal Require Import NaturalArith.
From Ordinal Require Import VeblenDefs.
From Ordinal Require Import VeblenCon.
From Ordinal Require Import VeblenFacts.
From Ordinal Require Import SchutteColumn.
From Ordinal Require Import SchutteColumnFacts.
From Ordinal Require Import BachmannDefs.
From Ordinal Require Import BachmannAssoc.
From Ordinal Require Import BachmannPower.
From Ordinal Require Import BachmannCfe.
From Ordinal Require Import BachmannNormal.
From Ordinal Require Import BachmannAgree.
From Ordinal Require Import BachmannFacts.
From Ordinal Require Import BachmannEnumeration.
From Ordinal Require Import Notation.CantorDecomposition.
From Ordinal Require Import Notation.CantorProduct.
From Ordinal Require Import Notation.BachmannNotation.
From Ordinal Require Import Notation.BachmannCantor.
From Ordinal Require Import Notation.BachmannBound.
From Ordinal Require Import Notation.BachmannIdxCantor.

Open Scope ord_scope.

(** * Collapsing indices, and control of coefficients

    Howard's assignment for T_O ([HowardPlan.md], milestone 3a) collapses
    the level-0 entry [x] of a vector of indices to the countable
    notation [coll x = φ_{Ω ⊕ x}(0)].  The collapse is monotone only under
    Bachmann's condition on coefficients: if [x' < x] and every
    coefficient of [Ω ⊕ x'] lies below [coll x], then
    [coll x' < coll x] ([coll_lt]).  The values of the collapse are
    ε-numbers ([coll_zcl]), and every operation of the index arithmetic
    keeps the coefficients below such a bound ([Klt_nadd], [Klt_nmul],
    [Klt_oexp]): the coefficients of a result are built from those of the
    arguments by [1 +], ordinal sums and powers of ω. *)

(** ** Bounds closed under the coefficient operations *)

Record zcl (z:Ord) : Prop :=
  { zcl_add : forall a b, a < z -> b < z -> a + b < z
  ; zcl_exp : forall a, a < z -> expOrd ω a < z
  ; zcl_one : 1 < z }.

Lemma Klt_mono z z' T : z ≤ z' -> Klt z T -> Klt z' T.
Proof.
  intro Hz. induction T as [|e IHe c r IHr]; simpl; auto.
  intros [H1 [H2 H3]]. split; auto. split; auto. eapply ord_lt_le_trans; eauto.
Qed.

Lemma Klt_onep z e : zcl z -> Klt z e -> Klt z (onep e).
Proof.
  intros Hz H. destruct e as [|f c r].
  - cbn [onep Klt]. repeat split; auto. unfold one. rewrite BS_denote_onePlus, BS_denote_BZ, addOrd_zero_r.
    apply zcl_one; auto.
  - destruct f as [|f1 c1 r1]; [ | exact H ].
    destruct c as [|T y]; [ exact H | ]. destruct T as [|e2 c2 r2]; [ | exact H ].
    destruct H as [H1 [H2 H3]]. cbn [onep Klt]. split; auto. split; auto.
    rewrite BS_denote_onePlus. apply zcl_add; auto. apply zcl_one; auto.
Qed.

Lemma Klt_pred1 z e : Klt z e -> Klt z (pred1 e).
Proof.
  intro H. destruct e as [|f c r]; [ exact H | ].
  destruct f as [|f1 c1 r1]; [ | exact H ].
  destruct c as [|T y]; [ exact H | ]. destruct T as [|e2 c2 r2]; [ | exact H ].
  destruct H as [H1 [H2 H3]]. destruct y as [|T' y']; cbn [pred1]; [ exact H3 | ].
  cbn [Klt]. split; auto. split; auto.
  eapply ord_le_lt_trans; [ | exact H2 ]. rewrite BS_denote_onePlus. apply addOrd_le2.
Qed.

Lemma Klt_omul1 z e : zcl z -> Klt z e -> Klt z (omul1 e).
Proof.
  intro Hz. induction e as [|f IHf c r IHr]; simpl; auto.
  intros [H1 [H2 H3]]. split; [ apply Klt_onep | ]; auto.
Qed.

Lemma Klt_divΩ z x : Klt z x -> Klt z (divΩ x).
Proof.
  induction x as [|f IHf c r IHr]; simpl; auto.
  intros [H1 [H2 H3]]. split; [ apply Klt_pred1 | ]; auto.
Qed.

Lemma Klt_app0 z x g : Klt z x -> BS_denote g < z -> Klt z (app0 x g).
Proof.
  induction x as [|f IHf c r IHr]; simpl; intros H Hg.
  - destruct g; simpl; auto.
  - destruct H as [H1 [H2 H3]]. auto.
Qed.

Lemma Klt_splitT z d : Klt z d -> 0 < z -> Klt z (fst (splitT d)) /\ BS_denote (snd (splitT d)) < z.
Proof.
  intros H Hz. induction d as [|f IHf c r IHr]; [ simpl; auto | ].
  destruct H as [H1 [H2 H3]].
  destruct f as [|f1 c1 r1]; simpl; auto.
  destruct (IHr H3) as [K1 K2]. simpl. auto.
Qed.

Lemma Klt_D z e g : zcl z -> Klt z e -> BS_denote g < z -> Klt z (D e g).
Proof. intros. unfold D. apply Klt_app0; auto. apply Klt_omul1; auto. Qed.

(** The exponents of the Cantor form of [c] are at most [c]. *)
Lemma cd_elem_le g gs : In g gs -> BS_denote g ≤ cantor_denote BS_denote gs.
Proof.
  induction gs as [|g' gs IH]; simpl; [ tauto | ]. intros [<-|Hin].
  - eapply ord_le_trans; [ apply le_expOmega | apply addOrd_le1 ].
  - eapply ord_le_trans; [ apply IH; auto | apply addOrd_le2 ].
Qed.

Lemma BS_dec_lt z c g : BS_nf c -> BS_denote c < z -> In g (BS_decompose c) -> BS_denote g < z.
Proof.
  intros Hc Hz Hg.
  destruct (cantor_decompose_correct BS_has_cantor_decomposition c Hc) as [_ [_ H3]].
  eapply ord_le_lt_trans; [ | exact Hz ]. rewrite H3. apply cd_elem_le. exact Hg.
Qed.

Lemma each_forall {X:Type} (Q:X -> Prop) xs : (forall x, In x xs -> Q x) -> each Q xs.
Proof. induction xs as [|x xs IH]; simpl; auto. Qed.

Lemma forall_each {X:Type} (Q:X -> Prop) xs : each Q xs -> forall x, In x xs -> Q x.
Proof.
  induction xs as [|y ys IH]; simpl; [ tauto | ]. intros [Hy Hys] x [<-|Hin]; auto.
Qed.

Lemma Klt_decompose z x : zcl z -> BI_nf x -> Klt z x -> each (Klt z) (BI_decompose x).
Proof.
  intro Hz. induction x as [|e IHe c r IHr]; intros Hx HK; simpl; auto.
  destruct Hx as [He [Hc [_ [Hr _]]]]. destruct HK as [K1 [K2 K3]].
  apply each_app'; auto. apply each_forall. intros d Hd.
  apply in_map_iff in Hd. destruct Hd as [g [<- Hg]].
  apply Klt_D; auto. eapply BS_dec_lt; eauto.
Qed.

Lemma Klt_addterm z d acc : zcl z -> BI_nf d -> BI_nf acc -> Klt z d -> Klt z acc ->
  Klt z (addterm d acc).
Proof.
  intros Hz Hd Hacc Kd Kacc.
  assert (Hz0 : 0 < z) by (eapply ord_lt_trans; [ apply succ_lt | apply zcl_one; auto ]).
  destruct (Klt_splitT z d Kd Hz0) as [Ka Kg].
  destruct (splitD_nf d Hd) as [_ Hg]. destruct (wg_spec _ Hg) as [Hw1 Hw2].
  assert (Kw : BS_denote (wg (snd (splitD d))) < z).
  { rewrite Hw2. apply zcl_exp; auto. }
  assert (Ka' : Klt z (fst (splitD d))) by (apply Klt_divΩ; exact Ka).
  unfold addterm. destruct acc as [|a' c' r'].
  - simpl. auto.
  - destruct Kacc as [K1 [K2 K3]]. destruct Hacc as [_ [Hc' _]].
    destruct (icmp (fst (splitD d)) a'); simpl; repeat split; auto.
    destruct (BS_add_ok (wg (snd (splitD d))) c' Hw1 Hc') as [Hs1 _].
    rewrite Hs1. apply zcl_add; auto.
Qed.

Lemma Klt_recompose z ds : zcl z -> each BI_nf ds -> cantor_ordered I ds -> each (Klt z) ds ->
  Klt z (BI_recompose ds).
Proof.
  intros Hz. induction ds as [|d ds IH]; intros Hn Ho HK; [ exact Logic.I | ].
  destruct Hn as [Hd Hn]. destruct HK as [Kd HK].
  assert (Ho' : cantor_ordered I ds) by (destruct ds; simpl in *; tauto).
  change (BI_recompose (d :: ds)) with (addterm d (BI_recompose ds)).
  apply Klt_addterm; auto. apply (BI_recompose_correct ds Hn Ho').
Qed.

(** ** The arithmetic keeps coefficients below a closed bound *)

Local Abbreviation IX := BI_has_cantor_decomposition.

Lemma each_nadd_list (Q:BIdx -> Prop) : forall xs ys, each Q xs -> each Q ys ->
  each Q (cantor_nadd_list IX xs ys).
Proof.
  induction xs as [|x xs IH]; intros ys Hx Hy; [ destruct ys; exact Hy | ].
  revert Hy. induction ys as [|y ys IHy]; intro Hy; [ exact Hx | ].
  destruct Hx as [Hx Hxs]. destruct Hy as [Hy Hys].
  change (each Q (cantor_nadd_list IX (x :: xs) (y :: ys))).
  unfold cantor_nadd_list; fold (cantor_nadd_list IX xs).
  destruct (cantor_decomp_compare IX x y); cbn [each]; split; auto;
    apply IH; simpl; auto.
Qed.

Lemma Klt_nadd z x y : zcl z -> BI_nf x -> BI_nf y -> Klt z x -> Klt z y ->
  Klt z (cantor_nadd IX x y).
Proof.
  intros Hz Hx Hy Kx Ky.
  destruct (cantor_decompose_correct IX x Hx) as [Hx1 [Hx2 _]].
  destruct (cantor_decompose_correct IX y Hy) as [Hy1 [Hy2 _]].
  destruct (cantor_nadd_list_correct IX _ _ Hx1 Hy1 Hx2 Hy2) as [H1 [H2 _]].
  unfold cantor_nadd. apply Klt_recompose; auto.
  apply each_nadd_list; apply Klt_decompose; auto.
Qed.

Lemma Klt_nmul z x y : zcl z -> BI_nf x -> BI_nf y -> Klt z x -> Klt z y ->
  Klt z (cantor_nmul _ _ _ IX x y).
Proof.
  intros Hz Hx Hy Kx Ky.
  destruct (cantor_decompose_correct IX x Hx) as [Hx1 _].
  destruct (cantor_decompose_correct IX y Hy) as [Hy1 _].
  destruct (cantor_pairs_correct _ _ _ IX _ _ Hx1 Hy1) as [Hp _].
  destruct (cantor_sort_correct _ _ _ IX _ Hp) as [Hs1 [Hs2 Hs3]].
  unfold cantor_nmul. apply Klt_recompose; auto.
  apply each_forall. intros d Hd.
  apply (Permutation_in _ Hs3) in Hd.
  unfold cantor_pairs in Hd. apply in_flat_map in Hd. destruct Hd as [a [Ha Hd]].
  apply in_map_iff in Hd. destruct Hd as [b [<- Hb]].
  assert (Hxa := forall_each _ _ Hx1 a Ha). assert (Hyb := forall_each _ _ Hy1 b Hb).
  apply Klt_nadd; auto.
  - exact (forall_each _ _ (Klt_decompose z x Hz Hx Kx) a Ha).
  - exact (forall_each _ _ (Klt_decompose z y Hz Hy Ky) b Hb).
Qed.

Lemma Klt_oexp z x : zcl z -> BI_nf x -> Klt z x -> Klt z (cantor_recompose IX [x]).
Proof.
  intros Hz Hx Kx. apply Klt_recompose; simpl; auto.
Qed.

(** ** The collapse *)

Definition Ωi : BIdx := BIC (BIC BIZ one BIZ) one BIZ.

Lemma Ωi_nf : BI_nf Ωi.
Proof.
  unfold Ωi. cbn [BI_nf lead_below]. repeat split; auto using one_nf, one_pos.
Qed.

Definition iadd (x y:BIdx) : BIdx := cantor_nadd IX x y.

Lemma iadd_ok x y : BI_nf x -> BI_nf y -> BI_nf (iadd x y) /\ I (iadd x y) ≈ I x ⊕ I y.
Proof. intros. apply (cantor_nadd_correct IX); auto. Qed.

Definition coll (x:BIdx) : BSmall := BN (iadd Ωi x) BZ.

Lemma I_Ωi : I Ωi ≈ Ωs.
Proof.
  unfold Ωi. cbn [I]. unfold one. rewrite BS_denote_onePlus, BS_denote_BZ, addOrd_zero_r.
  rewrite expOrd_zero, mulOrd_one_l, !addOrd_zero_r. rewrite mulOrd_one_r. apply expOrd_one'. apply Ωs_pos.
Qed.

(** An index at least Ωs has a nonzero leading exponent. *)
Lemma big_lead T : BI_nf T -> Ωs ≤ I T -> exists e c r, T = BIC e c r /\ e <> BIZ.
Proof.
  intros HT H. destruct T as [|e c r].
  - elim (ord_lt_irreflexive 0). eapply ord_lt_le_trans; [ apply Ωs_pos | exact H ].
  - exists e, c, r. split; auto. intros ->.
    rewrite (nf_exp0_tail c r HT) in H. destruct HT as [_ [Hc _]].
    apply (ord_lt_irreflexive Ωs). eapply ord_le_lt_trans; [ exact H | ].
    cbn [I]. rewrite expOrd_zero, mulOrd_one_l, addOrd_zero_r. apply BS_lt_Ωs; auto.
Qed.

Lemma coll_idx x : BI_nf x -> BI_nf (iadd Ωi x) /\ exists e c r, iadd Ωi x = BIC e c r /\ e <> BIZ.
Proof.
  intro Hx. destruct (iadd_ok Ωi x Ωi_nf Hx) as [H1 H2]. split; auto.
  apply big_lead; auto. rewrite H2, I_Ωi. apply naddOrd_le1.
Qed.

(** [BN_eps], needing only the normality of the index. *)
Lemma BN_eps' e c r y : BI_nf (BIC e c r) -> e <> BIZ ->
  expOrd ω (BS_denote (BN (BIC e c r) y)) ≤ BS_denote (BN (BIC e c r) y).
Proof.
  intros HT He.
  set (v := BS_denote (BN (BIC e c r) y)).
  assert (Hv : oinf v) by (apply BN_inf; auto; discriminate).
  assert (Hc : 0 < BS_denote c) by apply HT.
  assert (Hepos : bpos (BI_denote e)).
  { destruct e as [|e1 c1 r1]; [ tauto | ]. apply lead_pos. apply HT. }
  assert (HZ : bleZ v (bmul (bexpΩ bzero) (embed v)) (BI_denote (BIC e c r))).
  { eapply bleZ_mono_r; [ apply zlt_exp; [ apply zlt_bslt, Hepos | exact Hv ] | ].
    simpl. eapply bsub_trans; [ apply bsub_P_Pz, Hc | apply bsub_le_badd ]. }
  assert (Hfix : bphi (addOrd 1) (bmul (bexpΩ bzero) (embed v)) 0 ≤ v).
  { apply (bleZ_sound (addOrd 1) onePlus_normal v _ _ HZ (BI_denote (BIC e c r)) (bsub_refl _));
      auto using BI_good, BI_bfam.
    - apply (BS_complete (BN (BIC e c r) y)).
    - exact (bfix_value_full (addOrd 1) onePlus_normal (BI_denote (BIC e c r)) (BS_denote y)
               (BI_good _) (BI_inh e c r Hc) (BS_complete y)). }
  eapply ord_le_trans; [ | exact Hfix ].
  transitivity (bphi (addOrd 1) (embed v) 0).
  - transitivity (expOrd ω v + 0); [ apply addOrd_le1 | ].
    apply (bphi_onePlus_embed v 0 (BS_complete (BN (BIC e c r) y)) zero_complete).
  - apply (bphi_bequiv (addOrd 1) (normal_monotone _ onePlus_normal) _ _ _
             (bequiv_sym _ _ (bequiv_one_mul v)) (bfam_embed _)
             (bfam_bmul _ _ (bfam_bexpΩ _ bfam_bzero) (bfam_embed _))).
Qed.

Theorem coll_zcl x : BI_nf x -> zcl (BS_denote (coll x)).
Proof.
  intro Hx. destruct (coll_idx x Hx) as [HT [e [c [r [E He]]]]].
  unfold coll. rewrite E in *.
  set (v := BS_denote (BN (BIC e c r) BZ)).
  assert (Heps : expOrd ω v ≤ v) by (apply BN_eps'; auto).
  assert (Hv : complete v) by apply BS_complete.
  assert (Hvpos : 0 < v) by apply BS_pos.
  constructor.
  - apply additively_closed_eq with (expOrd ω v).
    + split; [ exact Heps | apply le_expOmega ].
    + apply expOmega_additively_closed; auto.
  - intros a Ha. eapply ord_lt_le_trans; [ | exact Heps ].
    apply expOrd_increasing; [ apply omega_gt1 | exact Ha ].
  - eapply ord_lt_le_trans; [ | exact Heps ].
    rewrite <- (expOrd_zero ω) at 1. apply expOrd_increasing; [ apply omega_gt1 | exact Hvpos ].
Qed.

(** Bachmann's rule, needing only the normality of the indices. *)
Lemma nest_lt' T a T' b :
  BI_nf T -> BI_nf T' -> ilt T T' ->
  BS_denote a < BS_denote (BN T' b) -> Klt (BS_denote (BN T' b)) T ->
  BS_denote (BN T a) < BS_denote (BN T' b).
Proof.
  intros HT HT' Hlt Ha Hc.
  set (z := BS_denote (BN T' b)) in *.
  assert (Hne : T' <> BIZ) by (intro E; subst; inversion Hlt).
  assert (Hz : zlt z (BI_denote T) (BI_denote T')).
  { apply (proj1 (nest z (BN_inf T' b HT' Hne) (S (BI_size T)) T ltac:(lia) HT Hc)); auto. }
  assert (Hi : inhabited (bsmall (BI_denote T') + bbig (BI_denote T'))).
  { destruct T' as [|e' c' r']; [ tauto | ]. apply BI_inh. apply HT'. }
  assert (Hfix := zlt_value (addOrd 1) onePlus_normal (BI_denote T) (BI_denote T') (BS_denote b)
                    Hz (BI_good T') (BI_bfam T') Hi (BS_complete b)).
  eapply ord_lt_le_trans; [ | exact Hfix ].
  apply normal_increasing; auto using BI_normal.
  apply (BS_complete (BN T' b)).
Qed.

(** The collapse is monotone under Bachmann's condition. *)
Theorem coll_lt x' x : BI_nf x' -> BI_nf x -> I x' < I x ->
  Klt (BS_denote (coll x)) (iadd Ωi x') ->
  BS_denote (coll x') < BS_denote (coll x).
Proof.
  intros Hx' Hx Hlt HK.
  destruct (iadd_ok Ωi x' Ωi_nf Hx') as [H1' H2']. destruct (iadd_ok Ωi x Ωi_nf Hx) as [H1 H2].
  apply nest_lt'; auto.
  - apply I_lt_ilt; auto. rewrite H2', H2. apply naddOrd_increasing2. exact Hlt.
  - apply BS_pos.
Qed.

(** A collapse whose index has its coefficients below its value is a
    normal notation. *)
Lemma coll_nf x : BI_nf x -> Klt (BS_denote (coll x)) (iadd Ωi x) -> BS_nf (coll x).
Proof.
  intros Hx HK. unfold coll. cbn [BS_nf]. split; [ apply iadd_ok; auto using Ωi_nf | ].
  split; [ exact Logic.I | ]. split; [ apply BS_pos | exact HK ].
Qed.
