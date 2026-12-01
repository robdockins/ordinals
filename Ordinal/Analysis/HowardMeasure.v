From Stdlib Require Import Arith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
From Stdlib Require Import Morphisms.
From Stdlib Require Import Wellfounded.
Import ListNotations.

From Ordinal Require Import Defs.
From Ordinal Require Import Operators.
From Ordinal Require Import Arith.
From Ordinal Require Import Cantor.
From Ordinal Require Import NaturalArith.
From Ordinal Require Import BachmannNormal.
From Ordinal Require Import Notation.CantorDecomposition.
From Ordinal Require Import Notation.CantorProduct.
From Ordinal Require Import Notation.BachmannNotation.
From Ordinal Require Import Notation.BachmannCantor.
From Ordinal Require Import Notation.BachmannBound.
From Ordinal Require Import Notation.BachmannOrderType.
From Ordinal Require Import Notation.BachmannImproper.
From Ordinal Require Import Notation.BachmannIdxCantor.
From Ordinal Require Import Notation.BachmannCollapse.
From Ordinal Require Import Analysis.HowardVectors.
From Ordinal Require Import Analysis.SystemTO.
From Ordinal Require Import Analysis.SystemTOModel.

(** * An ordinal assignment for T_O, below the Bachmann–Howard ordinal

    Every term of T_O ([SystemTO]) gets a vector of Bachmann indices
    ([BachmannIdxCantor]), one per type level, built with Howard's
    operation [box] ([HowardVectors]).  The method is that of Howard's
    assignment for T (1970, as in [SystemTCL]), extended to tree
    ordinals; it is our own design ([HowardPlan.md], milestone 3a).
    Howard, "A system of abstract constructive ordinals" (JSL 37, 1972,
    §3), bounds the sizes of closed terms differently: by Tait's infinite
    terms indexed over the tree ordinals, with lengths computed from
    Gerber's collapsing function, and without proving strong
    normalization.  Here every reduction step lowers the assignment, so
    we obtain strong normalization together with the bound:

    - [O] has level 1, so that [Sup f] keeps [f] at levels 0 and 1;
    - the unapplied recursors [R^O_C] and [Rf_C] carry Ω at the top level
      [L] of their types ([genΩ]);
    - an applied recursor carries a countable value there, the collapse
      of its argument: [R^O t] carries [F(t) = φ_{Ω ⊕ t₀}(0)] and [Rf f]
      carries [F'(f) = φ_{Ω ⊕ β f}(0)], where [β f = ω^(f₁) ⊗ (f₀ ⊕ ω^ω)]
      bounds [(f n)₀] for every numeral [n].

    Every step decreases the vector ([step_decreases]) and hence the
    collapse [μ M = φ_{Ω ⊕ M₀}(0)] of its level-0 entry ([μ_decreases]).
    The collapse is monotone because every coefficient of an index in the
    vector of [M] is built from the countable values of the applied
    recursors inside [M], and those lie below [μ M] ([gens_below]).  So
    strong normalization follows by induction on notations below the
    Bachmann–Howard ordinal ([typed_SN], [μ_below_BHO]), and every closed
    term of type [O] denotes a tree of height at most [μ]
    ([height_below_BHO]). *)

Open Scope ord_scope.

(** ** The ordinals: vectors of Bachmann indices *)

Local Abbreviation IX := BI_has_cantor_decomposition.
Local Abbreviation IN := (CN BIdx BI_nf).
Local Abbreviation ivec := (vec BIdx BI_nf).
Local Abbreviation box := (HowardVectors.box BIdx I BI_nf IX).
Local Abbreviation wm := (HowardVectors.wm BIdx I BI_nf IX).
Local Abbreviation oadd := (HowardVectors.oadd BIdx I BI_nf IX).
Local Abbreviation oexp := (HowardVectors.oexp BIdx I BI_nf IX).
Local Abbreviation oone := (HowardVectors.oone BIdx I BI_nf IX).
Local Abbreviation ozero := (HowardVectors.ozero BIdx I BI_nf IX).
Local Abbreviation oomega := (HowardVectors.oomega BIdx I BI_nf IX).
Local Abbreviation onat := (HowardVectors.onat BIdx I BI_nf IX).
Local Abbreviation ones := (HowardVectors.ones BIdx I BI_nf IX).
Local Abbreviation spec := (HowardVectors.spec BIdx I BI_nf IX).
Local Abbreviation gen := (HowardVectors.gen BIdx I BI_nf IX).
Local Abbreviation vspec := (HowardVectors.vspec BIdx I BI_nf IX).

Infix "⊕'" := oadd (at level 45, right associativity).

Local Abbreviation szI := (@sz (CNo BIdx I BI_nf)).
Local Notation "x ◃' y" := (szI x < szI y) (at level 80, no associativity).
Local Notation "x ⊴' y" := (szI x ≤ szI y) (at level 80, no associativity).

Lemma sz_IN (x:IN) : szI x = I (cv _ _ x).
Proof. reflexivity. Qed.

(** ** Levels *)

Fixpoint lev (A:ty) : nat :=
  match A with
  | TN => 0
  | TO => 1
  | TAr A B => Nat.max (S (lev A)) (lev B)
  | TPr A B => Nat.max (lev A) (lev B)
  end.

(** The top level of the types of [R^O_C] and [Rf_C]. *)
Definition L_of (C:ty) : nat := S (S (Nat.max 1 (lev C))).

Lemma lev_GO C : lev (GO C) = S (Nat.max 1 (lev C)).
Proof. unfold GO. cbn [lev]. lia. Qed.

Lemma lev_ROty C : lev (ROty C) = L_of C.
Proof. unfold L_of, ROty, RFty, GO. cbn [lev]. lia. Qed.

Lemma lev_RFty C : lev (RFty C) = L_of C.
Proof. unfold L_of, ROty, RFty, GO. cbn [lev]. lia. Qed.

(** ** The specialized values *)

Definition Ωe : IN := mkCN BIdx BI_nf Ωi Ωi_nf.

Lemma Fe_nf (x:BIdx) :
  BI_nf (BIC BIZ (normSX (coll x)) BIZ).
Proof.
  cbn [BI_nf lead_below]. split; [ exact Logic.I | ]. split; [ apply normSX_nf | ].
  split; [ rewrite normSX_equal; apply BS_pos | split; exact Logic.I ].
Qed.

(** The countable value [φ_{Ω ⊕ x}(0)], as an index. *)
Definition Fe (x:IN) : IN := mkCN BIdx BI_nf (BIC BIZ (normSX (coll (cv _ _ x))) BIZ) (Fe_nf _).

Lemma I_Fe (x:IN) : szI (Fe x) ≈ BS_denote (coll (cv _ _ x)).
Proof.
  rewrite sz_IN. cbn [I Fe cv]. rewrite expOrd_zero, mulOrd_one_l, addOrd_zero_r. apply normSX_equal.
Qed.

Lemma Fe_pos (x:IN) : 0 < szI (Fe x).
Proof. rewrite I_Fe. apply BS_pos. Qed.

Lemma Ωe_pos : 0 < szI Ωe.
Proof. rewrite sz_IN. cbn [Ωe cv]. rewrite I_Ωi. apply Ωs_pos. Qed.

Lemma Fe_lt_Ωe (x:IN) : Fe x ◃' Ωe.
Proof.
  rewrite I_Fe, sz_IN. cbn [Ωe cv]. rewrite I_Ωi.
  rewrite <- normSX_equal. apply BS_lt_Ωs, normSX_nf.
Qed.

(** [β f = ω^(f₁) ⊗ (f₀ ⊕ ω^ω)]. *)
Definition β (f:ivec) : IN := wm (f 1%nat) (f 0%nat ⊕' oexp oomega).

(** ** The assignment *)

Fixpoint meas (M:term) : ivec :=
  match M with
  | Rc C => gen (lev C)
  | ROc C => spec (L_of C) Ωe
  | RFc C => spec (L_of C) Ωe
  | app A M N =>
      match M with
      | Rc C =>
          match is_num N with
          | Some n => vspec (lev C) n
          | None => box (lev A) (gen (lev C)) (meas N)
          end
      | ROc C => box 1 (spec (L_of C) (Fe (meas N 0%nat))) (meas N)
      | RFc C => box 1 (spec (L_of C) (Fe (β (meas N)))) (meas N)
      | _ => box (lev A) (meas M) (meas N)
      end
  | _ => ones
  end.

Definition special (M:term) : Prop :=
  match M with Rc _ | ROc _ | RFc _ => True | _ => False end.

Lemma meas_app A M N : ~ special M -> meas (app A M N) = box (lev A) (meas M) (meas N).
Proof. intro H. destruct M; simpl in *; tauto. Qed.

Ltac nsp := let H := fresh in intro H; simpl in H; exact H.

(** ** Positivity *)

Lemma ones_pos j : 0 < szI (ones j).
Proof. apply oone_pos. Qed.

Lemma spec_pos' L x j : 0 < szI x -> 0 < szI (spec L x j).
Proof. intro H. apply spec_pos; auto. Qed.

Lemma meas_pos M j : 0 < szI (meas M j).
Proof.
  revert j. induction M; intro j; try apply ones_pos.
  - apply gen_pos.
  - apply spec_pos', Ωe_pos.
  - apply spec_pos', Ωe_pos.
  - destruct M1; try (rewrite meas_app by nsp; apply box_pos; auto; fail).
    + simpl. destruct (is_num M2); [ apply vspec_pos | apply box_pos, gen_pos ].
    + simpl. apply box_pos. intro; apply spec_pos', Fe_pos.
    + simpl. apply box_pos. intro; apply spec_pos', Fe_pos.
Qed.

(** ** Coefficients

    [Kv z v]: every coefficient of every entry of [v] is below [z]. *)

Definition Kv (z:Ord) (v:ivec) : Prop := forall j, Klt z (cv _ _ (v j)).

Lemma Klt_IN_oadd z (x y:IN) : zcl z -> Klt z (cv _ _ x) -> Klt z (cv _ _ y) -> Klt z (cv _ _ (x ⊕' y)).
Proof. intros. apply Klt_nadd; auto; apply cn. Qed.

Lemma Klt_IN_oexp z (x:IN) : zcl z -> Klt z (cv _ _ x) -> Klt z (cv _ _ (oexp x)).
Proof. intros. apply Klt_oexp; auto; apply cn. Qed.

Lemma Klt_IN_wm z (w y:IN) : zcl z -> Klt z (cv _ _ w) -> Klt z (cv _ _ y) -> Klt z (cv _ _ (wm w y)).
Proof.
  intros Hz Hw Hy.
  apply (Klt_nmul z _ _ Hz (cn _ _ (oexp w)) (cn _ _ y) (Klt_IN_oexp z w Hz Hw) Hy).
Qed.

Lemma Klt_ozero z : Klt z (cv _ _ ozero).
Proof. exact Logic.I. Qed.

Lemma Klt_oone z : zcl z -> Klt z (cv _ _ oone).
Proof. intro. apply Klt_IN_oexp; auto. exact Logic.I. Qed.

Lemma Klt_oomega z : zcl z -> Klt z (cv _ _ oomega).
Proof. intro. apply Klt_IN_oexp; auto. apply Klt_oone; auto. Qed.

Lemma Klt_onat z n : zcl z -> Klt z (cv _ _ (onat n)).
Proof.
  intro. induction n; [ exact Logic.I | ].
  change (onat (S n)) with (onat n ⊕' oone). apply Klt_IN_oadd; auto using Klt_oone.
Qed.

Lemma Kv_ones z : zcl z -> Kv z ones.
Proof. intros Hz j. apply Klt_oone; auto. Qed.

Lemma Kv_gen z k : zcl z -> Kv z (gen k).
Proof.
  intros Hz j. unfold HowardVectors.gen. destruct (j =? S (S k)); auto using Klt_oone, Klt_oomega.
Qed.

Lemma Kv_vspec z k n : zcl z -> Kv z (vspec k n).
Proof.
  intros Hz j. unfold HowardVectors.vspec. destruct (j =? S (S k)); auto using Klt_oone, Klt_onat.
Qed.

Lemma Klt_Ωe z : zcl z -> Klt z (cv _ _ Ωe).
Proof.
  intro Hz. cbn [Ωe cv]. unfold Ωi. cbn [Klt].
  assert (H1 : BS_denote one < z).
  { unfold one. rewrite BS_denote_onePlus, BS_denote_BZ, addOrd_zero_r. apply zcl_one; auto. }
  repeat split; auto.
Qed.

Lemma Klt_Fe z (x:IN) : BS_denote (coll (cv _ _ x)) < z -> Klt z (cv _ _ (Fe x)).
Proof.
  intro H. cbn [Fe cv Klt]. repeat split; auto. rewrite normSX_equal. exact H.
Qed.

Lemma Kv_spec z L (x:IN) : zcl z -> Klt z (cv _ _ x) -> Kv z (spec L x).
Proof.
  intros Hz Hx j. unfold HowardVectors.spec. destruct (j =? L); auto using Klt_oone.
Qed.

Lemma Kv_box z n (f g:ivec) : zcl z -> Kv z f -> Kv z g -> Kv z (box n f g).
Proof.
  intros Hz Hf Hg i. unfold HowardVectors.box. destruct (i <=? n); [ | apply Hf ].
  generalize (n - i)%nat. intro d. revert i. induction d as [|d IH]; intro i; cbn [HowardVectors.boxd].
  - apply Klt_IN_wm; auto. apply Klt_IN_oadd; auto.
  - apply Klt_IN_wm; auto. apply Klt_IN_oadd; auto.
Qed.

Lemma Klt_β z (f:ivec) : zcl z -> Kv z f -> Klt z (cv _ _ (β f)).
Proof.
  intros Hz Hf. unfold β. apply Klt_IN_wm; auto. apply Klt_IN_oadd; auto.
  apply Klt_IN_oexp; auto. apply Klt_oomega; auto.
Qed.

(** The countable values of the applied recursors inside [M] are below [z]. *)
Fixpoint AllGen (z:Ord) (M:term) : Prop :=
  match M with
  | app A M' N =>
      AllGen z M' /\ AllGen z N /\
      match M' with
      | ROc _ => BS_denote (coll (cv _ _ (meas N 0%nat))) < z
      | RFc _ => BS_denote (coll (cv _ _ (β (meas N)))) < z
      | _ => True
      end
  | _ => True
  end.

Theorem meas_Klt z M : zcl z -> AllGen z M -> Kv z (meas M).
Proof.
  intro Hz. induction M; simpl; intro HA;
    try (apply Kv_ones; auto; fail).
  - apply Kv_gen; auto.
  - apply Kv_spec; auto. apply Klt_Ωe; auto.
  - apply Kv_spec; auto. apply Klt_Ωe; auto.
  - destruct HA as [H1 [H2 H3]].
    destruct M1; try (apply Kv_box; auto; fail).
    + destruct (is_num M2); [ apply Kv_vspec; auto | apply Kv_box; auto using Kv_gen ].
    + apply Kv_box; auto. apply Kv_spec; auto. apply Klt_Fe; auto.
    + apply Kv_box; auto. apply Kv_spec; auto. apply Klt_Fe; auto.
Qed.

(** ** The collapse on entries *)

Lemma coll_lt_K (x' x:IN) : x' ◃' x -> Klt (BS_denote (coll (cv _ _ x))) (cv _ _ x') ->
  BS_denote (coll (cv _ _ x')) < BS_denote (coll (cv _ _ x)).
Proof.
  intros Hlt HK. apply coll_lt; [ apply cn | apply cn | exact Hlt | ].
  assert (Hz := coll_zcl (cv _ _ x) (cn _ _ x)).
  apply (Klt_nadd _ Ωi (cv _ _ x') Hz Ωi_nf (cn _ _ x')); auto.
  apply (Klt_Ωe _ Hz).
Qed.

Lemma oone_le (x:IN) : 0 < szI x -> oone ⊴' x.
Proof. intro H. rewrite oone_eq. apply succ_least. exact H. Qed.

Lemma box0_gt_g n (f g:ivec) : 0 < szI (f 0%nat) -> g 0%nat ◃' box n f g 0%nat.
Proof.
  intro H. eapply ord_lt_le_trans; [ apply oadd_lt2, H | apply box_ge_sum; lia ].
Qed.

Lemma box0_ge_f n (f g:ivec) : f 0%nat ⊴' box n f g 0%nat.
Proof. apply box_ge_f. Qed.

(** [β v] lies below the level-0 entry of anything applied to [v] at level 1. *)
Lemma β_lt (W v:ivec) : (forall j, 0 < szI (W j)) -> (forall j, 0 < szI (v j)) ->
  β v ◃' box 1 W v 0%nat.
Proof.
  intros HW Hv.
  set (L := wm oone (oone ⊕' v 1%nat)). set (y := oone ⊕' v 0%nat).
  set (E := v 1%nat ⊕' oomega).
  assert (Hy : 0 < szI y) by (apply oadd_pos1, oone_pos).
  assert (HLb : L ⊴' box 1 W v 1%nat).
  { rewrite box_lo by lia. rewrite (box_hi _ _ _ _ 1 W v 2) by lia.
    apply wm_mono; [ apply oone_le; auto | apply oadd_mono; [ apply oone_le; auto | reflexivity ] ]. }
  assert (Hyb : y ⊴' W 0%nat ⊕' v 0%nat) by (apply oadd_mono; [ apply oone_le; auto | reflexivity ]).
  assert (HEL : E ◃' L).
  { unfold E, L. rewrite oadd_eq, wm_add.
    assert (Hw1 : szI (wm oone oone) ≈ ω).
    { unfold HowardVectors.oone at 2. rewrite wm_oexp, oexp_eq, oadd_eq, oone_eq, ozero_eq.
      rewrite naddOrd_zero_r. apply expOrd_one'. apply omega_gt0. }
    rewrite Hw1, oomega_eq, naddOrd_comm.
    apply naddOrd_increasing2.
    eapply ord_le_lt_trans; [ | apply (orep_below _ _ _ IX 1 (v 1%nat) (Hv 1%nat)) ].
    rewrite orep_eq. simpl. rewrite naddOrd_zero_l. reflexivity. }
  rewrite box_lo by lia.
  eapply ord_lt_le_trans; [ | apply wm_mono; [ exact HLb | exact Hyb ] ].
  apply ord_le_lt_trans with (sumO [szI (wm (v 1%nat) (v 0%nat)); szI (wm (v 1%nat) (oexp oomega))]).
  { unfold β. rewrite wm_add. cbn [sumO]. rewrite naddOrd_zero_r. reflexivity. }
  apply absorb with (E := E); auto.
  repeat constructor.
  - apply wm_mono; [ apply oadd_le1 | apply oadd_le2 ].
  - rewrite wm_oexp. apply wm_ge_exp. exact Hy.
Qed.

Lemma β_mono (f g:ivec) : f 0%nat ⊴' g 0%nat -> f 1%nat ⊴' g 1%nat -> β f ⊴' β g.
Proof. intros H0 H1. unfold β. apply wm_mono; auto. apply oadd_mono; auto; reflexivity. Qed.

Lemma β_lt_mono (f g:ivec) : f 0%nat ◃' g 0%nat -> f 1%nat ⊴' g 1%nat -> β f ◃' β g.
Proof.
  intros H0 H1. unfold β. apply ord_lt_le_trans with (szI (wm (f 1%nat) (g 0%nat ⊕' oexp oomega))).
  - apply wm_increasing. rewrite !oadd_eq. apply naddOrd_increasing1. exact H0.
  - apply wm_mono; [ exact H1 | reflexivity ].
Qed.

Lemma β_ge0 (f:ivec) : f 0%nat ⊴' β f.
Proof. unfold β. eapply ord_le_trans; [ apply oadd_le1 | apply wm_ge ]. Qed.

(** ** Coefficients lie below the collapse *)

Lemma AllGen_num z n : AllGen z (num n).
Proof. induction n; simpl; auto. Qed.

Theorem gens_below M : forall T:IN, meas M 0%nat ⊴' T -> AllGen (BS_denote (coll (cv _ _ T))) M.
Proof.
  induction M; intros T HT; cbn [AllGen]; auto.
  rename M1 into M, M2 into N, IHM1 into IHM, IHM2 into IHN.
  assert (Hz := coll_zcl (cv _ _ T) (cn _ _ T)).
  assert (Hgen : ~ special M -> AllGen (BS_denote (coll (cv _ _ T))) M /\ AllGen (BS_denote (coll (cv _ _ T))) N).
  { intro Hs. rewrite meas_app in HT by exact Hs. split.
    - apply IHM. eapply ord_le_trans; [ apply box0_ge_f | exact HT ].
    - apply IHN. eapply ord_le_trans; [ apply ord_lt_le, box0_gt_g, meas_pos | exact HT ]. }
  destruct M; try (destruct Hgen as [H1 H2]; [ nsp | ]; repeat split; auto; fail).
  - (* the recursor on N *)
    split; [ exact Logic.I | split; [ | exact Logic.I ] ].
    cbn [meas] in HT. destruct (is_num N) as [n|] eqn:E.
    + apply is_num_spec in E. subst N. apply AllGen_num.
    + apply IHN. eapply ord_le_trans; [ apply ord_lt_le, box0_gt_g, gen_pos | exact HT ].
  - (* R^O applied *)
    cbn [meas] in HT.
    assert (HN : meas N 0%nat ◃' T).
    { eapply ord_lt_le_trans; [ apply box0_gt_g, spec_pos', Fe_pos | exact HT ]. }
    assert (IH := IHN T (ord_lt_le _ _ HN)).
    split; [ exact Logic.I | split; [ exact IH | ] ].
    apply coll_lt_K; auto. apply (meas_Klt _ N Hz IH).
  - (* Rf applied *)
    cbn [meas] in HT.
    assert (HN : meas N 0%nat ◃' T).
    { eapply ord_lt_le_trans; [ apply box0_gt_g, spec_pos', Fe_pos | exact HT ]. }
    assert (IH := IHN T (ord_lt_le _ _ HN)).
    split; [ exact Logic.I | split; [ exact IH | ] ].
    apply coll_lt_K.
    + eapply ord_lt_le_trans; [ apply β_lt; [ intro; apply spec_pos', Fe_pos | apply meas_pos ] | exact HT ].
    + apply Klt_β; auto. apply (meas_Klt _ N Hz IH).
  - destruct Hgen as [H1 H2]; [ nsp | ]. split; [ exact H1 | split; [ exact H2 | exact Logic.I ] ].
Qed.

Corollary Kmeas_below M (x:IN) : meas M 0%nat ⊴' x -> Kv (BS_denote (coll (cv _ _ x))) (meas M).
Proof. intro H. apply meas_Klt; [ apply coll_zcl, cn | apply gens_below; exact H ]. Qed.

(** ** Numerals *)

Lemma one_lt_oexp_onat n : oone ◃' oexp (onat (S n)).
Proof.
  rewrite oone_eq, oexp_eq, onat_eq.
  apply ord_le_lt_trans with (expOrd ω 0); [rewrite expOrd_zero; reflexivity|].
  apply expOrd_increasing; [apply omega_gt1 | apply (natOrdSize_increasing 0 (S n)); lia].
Qed.

Lemma meas_Suc : meas Suc = ones.
Proof. reflexivity. Qed.

Lemma num_meas n : meas (num n) 0%nat ◃' oexp (onat (S n)).
Proof.
  induction n as [|n IH].
  - apply one_lt_oexp_onat.
  - change (num (S n)) with (app TN Suc (num n)).
    rewrite meas_app by nsp. rewrite meas_Suc. change (lev TN) with 0%nat.
    rewrite (box_lo _ _ _ IX 0 ones (meas (num n)) 0%nat), (box_hi _ _ _ IX 0 ones (meas (num n)) 1%nat) by lia.
    eapply ord_lt_le_trans; [apply (wm_increasing _ _ _ IX _ _ (oexp (onat (S n))))|].
    + rewrite oadd_eq. apply below_oexp; [apply one_lt_oexp_onat | exact IH].
    + unfold HowardVectors.ones. rewrite wm_oexp, !oexp_eq. apply expOrd_monotone.
      rewrite oadd_eq, oone_eq, !onat_eq. rewrite naddOrd_comm.
      change (natOrdSize (S n) ⊕ succOrd 0 ≤ succOrd (natOrdSize (S n))).
      rewrite naddOrd_succ2, naddOrd_zero_r. reflexivity.
Qed.

Lemma num_small n : meas (num n) 0%nat ◃' oexp oomega.
Proof.
  eapply ord_lt_trans; [ apply num_meas | ].
  apply oexp_increasing. rewrite onat_eq, oomega_eq. apply index_lt.
Qed.

(** ** The vector of an application *)

Definition decr (m:nat) (f g:ivec) : Prop :=
  (g 0%nat ◃' f 0%nat) /\ forall i, (i <= m)%nat -> (g i ⊴' f i).

Lemma decr_of_lt m (f g:ivec) : (forall i, (i <= m)%nat -> g i ◃' f i) -> decr m f g.
Proof. intro H. split; [apply H; lia | intros; apply ord_lt_le, H; auto]. Qed.

Lemma vspec_le_gen k n j : vspec k n j ⊴' gen k j.
Proof.
  unfold HowardVectors.vspec, HowardVectors.gen. destruct (j =? S (S k)); [|reflexivity].
  apply ord_lt_le. rewrite onat_eq, oomega_eq. apply index_lt.
Qed.

Lemma meas_R_num A C t n : is_num t = Some n -> meas (app A (Rc C) t) = vspec (lev C) n.
Proof. intro H. simpl. rewrite H. reflexivity. Qed.

Lemma typing_ROc_arg Γ A C N T : typing Γ (app A (ROc C) N) T -> A = TO /\ T = TAr C (TAr (GO C) C).
Proof.
  intro H. apply typing_app in H as [H _]. inversion H; subst. unfold ROty in *. split; congruence.
Qed.

Lemma typing_RFc_arg Γ A C N T : typing Γ (app A (RFc C) N) T ->
  A = TAr TN TO /\ T = TAr C (TAr (GO C) (TAr TN C)).
Proof.
  intro H. apply typing_app in H as [H _]. inversion H; subst. unfold RFty in *. split; congruence.
Qed.

Lemma Fe_mono (x y:IN) : BS_denote (coll (cv _ _ x)) ≤ BS_denote (coll (cv _ _ y)) -> Fe x ⊴' Fe y.
Proof. intro H. rewrite !I_Fe. exact H. Qed.

Lemma meas_app_le Γ A M N T j : typing Γ (app A M N) T ->
  meas (app A M N) j ⊴' box (lev A) (meas M) (meas N) j.
Proof.
  intro HT. destruct M; try (rewrite meas_app by nsp; reflexivity).
  - simpl. destruct (is_num N); [|reflexivity].
    eapply ord_le_trans; [apply vspec_le_gen | apply box_ge_f].
  - destruct (typing_ROc_arg _ _ _ _ _ HT) as [-> _].
    simpl. apply box_mono_all; [ | intro; reflexivity ].
    apply spec_mono. apply ord_lt_le, Fe_lt_Ωe.
  - destruct (typing_RFc_arg _ _ _ _ _ HT) as [-> _].
    simpl. apply box_mono_all; [ | intro; reflexivity ].
    apply spec_mono. apply ord_lt_le, Fe_lt_Ωe.
Qed.

Lemma step_not_special M M' : step M M' -> ~ special M.
Proof. intros H Hs. destruct M; simpl in Hs; try contradiction; inversion H. Qed.

Lemma typed_fun_not_special Γ f : typing Γ f (TAr TN TO) -> ~ special f.
Proof.
  intros H Hs. destruct f; simpl in Hs; try contradiction; inversion H; subst;
    unfold ROty, RFty, GO in *; discriminate.
Qed.

Lemma lev_rec_step C : lev (TAr TN (TAr C C)) = S (lev C).
Proof. cbn [lev]. lia. Qed.

(** The collapse of an entry decreases with the entry. *)
Lemma Fe_lt_meas M (x:IN) : meas M 0%nat ◃' x -> Fe (meas M 0%nat) ⊴' Fe x.
Proof.
  intro H. apply Fe_mono, ord_lt_le, coll_lt_K; auto.
  apply (Kmeas_below M x (ord_lt_le _ _ H)).
Qed.

Lemma meas_ROc A C N : meas (app A (ROc C) N) = box 1 (spec (L_of C) (Fe (meas N 0%nat))) (meas N).
Proof. reflexivity. Qed.

Lemma meas_RFc A C N : meas (app A (RFc C) N) = box 1 (spec (L_of C) (Fe (β (meas N)))) (meas N).
Proof. reflexivity. Qed.

(** ** Every step decreases the vector *)

Theorem step_decreases M M' : step M M' ->
  forall Γ A, typing Γ M A -> decr (lev A) (meas M) (meas M').
Proof.
  intro Hs. induction Hs as [A B X Y a b | A B C X Y W a b c | C X Y W t a b Ht | C X Y W t n a b Ht
       | C X Y W a b | C X Y W V f a b | C X Y W U f a b n m Hm
       | A B C D X Y Z a b | A B C D X Y Z a b
       | A0 M M' N Hs IH | A0 M N N' Hs IH]; intros Γ T HT.
  - (* K *)
    apply typing_app in HT as [H1 Hb]. apply typing_app in H1 as [H1 Ha].
    inversion H1; subst.
    do 2 (rewrite meas_app by nsp). change (meas (Kc _ _)) with ones.
    apply decr_of_lt. intros i Hi.
    eapply ord_lt_le_trans; [|apply box_ge_f].
    eapply ord_lt_le_trans; [|apply box_ge_sum; auto]. apply oadd_lt2, ones_pos.
  - (* S *)
    assert (HT0 := HT).
    apply typing_app in HT as [H1 Hc]. apply typing_app in H1 as [H1 Hb].
    apply typing_app in H1 as [H1 Ha]. inversion H1; subst.
    do 3 (rewrite meas_app by nsp). change (meas (Sc _ _ _)) with ones.
    apply decr_of_lt. intros i Hi.
    eapply ord_le_lt_trans.
    { eapply ord_le_trans; [ eapply meas_app_le; eapply subject_reduction; [ apply st_S | exact HT0 ] | ].
      apply box_mono_all; intro j; eapply meas_app_le; econstructor; eauto. }
    apply S_decrease with (t := lev T); auto using ones_pos, meas_pos; cbn [lev]; lia.
  - (* R 0 *)
    apply typing_app in HT as [H1 Hb]. apply typing_app in H1 as [H1 Ha].
    apply typing_app in H1 as [H1 _]. inversion H1; subst.
    do 2 (rewrite meas_app by nsp). rewrite (meas_R_num _ _ _ _ Ht).
    apply decr_of_lt. intros i Hi.
    eapply ord_lt_le_trans; [|apply box_ge_f].
    eapply ord_lt_le_trans; [|apply box_ge_sum; auto]. apply oadd_lt2, vspec_pos.
  - (* R (n+1) *)
    assert (HT0 := HT).
    apply typing_app in HT as [H1 Hb]. apply typing_app in H1 as [H1 Ha].
    apply typing_app in H1 as [H1 _]. inversion H1; subst.
    do 2 (rewrite meas_app by nsp). rewrite (meas_R_num _ _ _ _ Ht). rewrite lev_rec_step.
    apply decr_of_lt. intros i Hi.
    eapply ord_le_lt_trans.
    { eapply ord_le_trans; [ eapply meas_app_le; eapply subject_reduction; [ apply st_RS; exact Ht | exact HT0 ] | ].
      apply box_mono_all; intro j.
      - eapply meas_app_le. econstructor; [ exact Hb | apply typing_num ].
      - do 2 (rewrite meas_app by nsp).
        rewrite (meas_R_num _ _ _ _ (is_num_num n)), lev_rec_step. reflexivity. }
    apply R_decrease; auto using meas_pos, num_meas.
  - (* R^O 0 *)
    apply typing_app in HT as [H1 Hb]. apply typing_app in H1 as [H1 Ha].
    destruct (typing_ROc_arg _ _ _ _ _ H1) as [-> E]. injection E as -> -> ->.
    do 2 (rewrite meas_app by nsp).
    apply decr_of_lt. intros i Hi.
    eapply ord_lt_le_trans; [|apply box_ge_f].
    eapply ord_lt_le_trans; [|apply box_ge_sum; auto]. apply oadd_lt2, meas_pos.
  - (* R^O (Sup f) *)
    apply typing_app in HT as [H1 Hb]. apply typing_app in H1 as [H1 Ha].
    destruct (typing_ROc_arg _ _ _ _ _ H1) as [-> E]. injection E as -> -> ->.
    apply typing_app in H1 as [_ HS]. apply typing_app in HS as [HSup Hf]. inversion HSup; subst.
    rewrite (meas_app (GO C) (app C (app TO (ROc C) (app (TAr TN TO) Supc f)) a) b) by nsp.
    rewrite (meas_app C (app TO (ROc C) (app (TAr TN TO) Supc f)) a) by nsp.
    rewrite meas_ROc. rewrite (meas_app (TAr TN TO) Supc f) by nsp.
    change (meas Supc) with ones. change (lev (TAr TN TO)) with 1%nat.
    unfold rostep, rfapp.
    rewrite (meas_app (TAr TN C) (app (TAr TN TO) b f)) by nsp.
    rewrite (meas_app (GO C) (app C (app (TAr TN TO) (RFc C) f) a) b) by nsp.
    rewrite (meas_app C (app (TAr TN TO) (RFc C) f) a) by nsp.
    rewrite meas_RFc. rewrite !lev_GO.
    replace (lev (TAr TN C)) with (Nat.max 1 (lev C)) by (cbn [lev]; reflexivity).
    apply decr_of_lt. intros i Hi.
    eapply ord_le_lt_trans.
    { apply box_mono_all; [ intro j; eapply meas_app_le; econstructor; eauto | intro; reflexivity ]. }
    change (lev (TAr TN TO)) with 1%nat.
    apply (ROS_decrease _ _ _ IX (lev C) (Nat.max 1 (lev C))); auto using meas_pos, Fe_pos; try lia.
    rewrite !I_Fe. apply coll_lt_K.
    + apply β_lt; [ intro; apply ones_pos | apply meas_pos ].
    + apply Klt_β; [ apply coll_zcl, cn | ].
      apply (Kmeas_below f (box 1 ones (meas f) 0%nat)).
      apply ord_lt_le, box0_gt_g, ones_pos.
  - (* Rf f a b n *)
    apply typing_app in HT as [H1 Hn]. apply typing_app in H1 as [H1 Hb]. apply typing_app in H1 as [H1 Ha].
    destruct (typing_RFc_arg _ _ _ _ _ H1) as [-> E]. injection E as -> -> -> ->.
    apply typing_app in H1 as [_ Hf].
    apply is_num_spec in Hm. subst n.
    assert (Hfn : meas (app TN f (num m)) = box 0 (meas f) (meas (num m)))
      by (apply meas_app, (typed_fun_not_special Γ); exact Hf).
    assert (Hlt : meas (app TN f (num m)) 0%nat ◃' β (meas f)).
    { rewrite Hfn. rewrite (box_lo _ _ _ IX 0 (meas f) (meas (num m)) 0%nat), (box_hi _ _ _ IX 0 (meas f) (meas (num m)) 1%nat) by lia.
      unfold β. apply wm_increasing. rewrite !oadd_eq. apply naddOrd_increasing2. apply num_small. }
    assert (HK := Kmeas_below _ _ (ord_lt_le _ _ Hlt)).
    assert (HFF : Fe (meas (app TN f (num m)) 0%nat) ◃' Fe (β (meas f))).
    { rewrite !I_Fe. apply coll_lt_K; auto. }
    rewrite Hfn in HFF.
    rewrite (meas_app TN (app (GO C) (app C (app (TAr TN TO) (RFc C) f) a) b) (num m)) by nsp.
    rewrite (meas_app (GO C) (app C (app (TAr TN TO) (RFc C) f) a) b) by nsp.
    rewrite (meas_app C (app (TAr TN TO) (RFc C) f) a) by nsp.
    rewrite meas_RFc. unfold roapp.
    rewrite (meas_app (GO C) (app C (app TO (ROc C) (app TN f (num m))) a) b) by nsp.
    rewrite (meas_app C (app TO (ROc C) (app TN f (num m))) a) by nsp.
    rewrite meas_ROc. rewrite Hfn. rewrite !lev_GO. change (lev TN) with 0%nat.
    apply decr_of_lt. intros i Hi.
    apply (RF_decrease _ _ _ IX (lev C) (Nat.max 1 (lev C))); auto using meas_pos, Fe_pos; lia.
  - (* first projection *)
    apply typing_app in HT as [H1 Hp]. inversion H1; subst.
    apply typing_app in Hp as [H2 _]. apply typing_app in H2 as [H3 _]. inversion H3; subst.
    do 3 (rewrite meas_app by nsp).
    change (meas (P1c _ _)) with ones. change (meas (Pc _ _)) with ones.
    apply decr_of_lt. intros i Hi.
    eapply ord_lt_le_trans; [|apply box_ge_sum; cbn [lev]; lia].
    eapply ord_lt_le_trans; [apply (oadd_lt2 _ _ _ IX (ones i) (meas a i)), ones_pos|].
    apply oadd_mono; [reflexivity|].
    eapply ord_le_trans; [|apply box_ge_f].
    eapply ord_le_trans; [|apply box_ge_sum; lia]. apply oadd_le2.
  - (* second projection *)
    apply typing_app in HT as [H1 Hp]. inversion H1; subst.
    apply typing_app in Hp as [H2 _]. apply typing_app in H2 as [H3 _]. inversion H3; subst.
    do 3 (rewrite meas_app by nsp).
    change (meas (P2c _ _)) with ones. change (meas (Pc _ _)) with ones.
    apply decr_of_lt. intros i Hi.
    eapply ord_lt_le_trans; [|apply box_ge_sum; cbn [lev]; lia].
    eapply ord_lt_le_trans; [apply (oadd_lt2 _ _ _ IX (ones i) (meas b i)), ones_pos|].
    apply oadd_mono; [reflexivity|].
    eapply ord_le_trans; [|apply box_ge_sum; lia]. apply oadd_le2.
  - (* left congruence *)
    apply typing_app in HT as [HM HN].
    destruct (IH _ _ HM) as [IH0 IHle].
    rewrite (meas_app A0 M) by (apply (step_not_special _ _ Hs)).
    assert (HT' : typing Γ (app A0 M' N) T) by (econstructor; [ eapply subject_reduction; eauto | exact HN ]).
    split.
    + eapply ord_le_lt_trans; [ eapply meas_app_le; exact HT' | ].
      apply box_lt0 with (m := lev (TAr A0 T)); auto; [cbn [lev]; lia | intros; reflexivity].
    + intros i Hi. eapply ord_le_trans; [ eapply meas_app_le; exact HT' | ].
      apply box_mono with (m := lev (TAr A0 T)); auto; [cbn [lev]; lia | intros; reflexivity |].
      cbn [lev]. lia.
  - (* right congruence *)
    assert (HT0 := HT).
    apply typing_app in HT as [HM HN].
    destruct (IH _ _ HN) as [IH0 IHle].
    assert (HT' : typing Γ (app A0 M N') T) by (econstructor; [ exact HM | eapply subject_reduction; eauto ]).
    assert (Hn : is_num N = None).
    { destruct (is_num N) as [k|] eqn:E; auto. apply is_num_spec in E. subst.
      elim (num_normal _ _ Hs). }
    assert (Hcase : (exists C, M = ROc C) \/ (exists C, M = RFc C) \/
                    meas (app A0 M N) = box (lev A0) (meas M) (meas N)).
    { destruct M; eauto; right; right; try reflexivity. simpl. rewrite Hn. reflexivity. }
    destruct Hcase as [[C ->]|[[C ->]|Heq]].
    + destruct (typing_ROc_arg _ _ _ _ _ HT0) as [-> ->].
      rewrite !meas_ROc. change (lev TO) with 1%nat in IHle.
      assert (HF : Fe (meas N' 0%nat) ⊴' Fe (meas N 0%nat)) by (apply Fe_lt_meas; exact IH0).
      split.
      * apply (box_lt0 _ _ _ IX 2 1); [ lia | intros; apply spec_mono; exact HF | intros j Hj; apply IHle; lia | right; exact IH0 ].
      * intros i Hi. apply (box_mono _ _ _ IX (Nat.max i 2) 1); [ lia | intros; apply spec_mono; exact HF | intros j Hj; apply IHle; lia | lia ].
    + destruct (typing_RFc_arg _ _ _ _ _ HT0) as [-> ->].
      rewrite !meas_RFc. change (lev (TAr TN TO)) with 1%nat in IHle.
      assert (Hβ : β (meas N') ◃' β (meas N)) by (apply β_lt_mono; [ exact IH0 | apply IHle; lia ]).
      assert (HF : Fe (β (meas N')) ⊴' Fe (β (meas N))).
      { apply Fe_mono, ord_lt_le, coll_lt_K; auto.
        apply Klt_β; [ apply coll_zcl, cn | ].
        apply Kmeas_below. apply ord_lt_le. eapply ord_lt_le_trans; [ exact IH0 | apply β_ge0 ]. }
      split.
      * apply (box_lt0 _ _ _ IX 2 1); [ lia | intros; apply spec_mono; exact HF | intros j Hj; apply IHle; lia | right; exact IH0 ].
      * intros i Hi. apply (box_mono _ _ _ IX (Nat.max i 2) 1); [ lia | intros; apply spec_mono; exact HF | intros j Hj; apply IHle; lia | lia ].
    + rewrite Heq. split.
      * eapply ord_le_lt_trans; [ eapply meas_app_le; exact HT' | ].
        apply box_lt0 with (m := lev (TAr A0 T)); auto; [cbn [lev]; lia | intros; reflexivity].
      * intros i Hi. eapply ord_le_trans; [ eapply meas_app_le; exact HT' | ].
        apply box_mono with (m := lev (TAr A0 T)); auto; [cbn [lev]; lia | intros; reflexivity |].
        cbn [lev]. lia.
Qed.

(** ** Strong normalization below the Bachmann–Howard ordinal *)

(** The ordinal of a term: the collapse of the level-0 entry of its vector. *)
Definition μ (M:term) : Ord := BS_denote (coll (cv _ _ (meas M 0%nat))).

Theorem μ_decreases Γ M M' A : step M M' -> typing Γ M A -> μ M' < μ M.
Proof.
  intros Hs HT. destruct (step_decreases M M' Hs Γ A HT) as [H0 _].
  apply coll_lt_K; auto. apply (Kmeas_below M' (meas M 0%nat) (ord_lt_le _ _ H0)).
Qed.

Lemma μ_star M M' A : star M M' -> typing [] M A -> μ M' ≤ μ M.
Proof.
  induction 1 as [M | M N P Hs _ IH]; intro HT; [ reflexivity | ].
  eapply ord_le_trans; [ apply IH; eapply subject_reduction; eauto | ].
  apply ord_lt_le. eapply μ_decreases; eauto.
Qed.

Theorem typed_SN Γ M A : typing Γ M A -> SN M.
Proof.
  revert Γ A.
  induction M as [M IH] using
    (well_founded_induction (wf_inverse_image _ _ ord_lt μ ord_lt_wf)).
  intros Γ A H. constructor. intros M' Hs.
  apply IH with Γ A.
  - eapply μ_decreases; eauto.
  - eapply subject_reduction; eauto.
Qed.

(** The ordinal of every term is a normal notation, hence below the
    Bachmann–Howard ordinal. *)
Theorem μ_nf M : BS_nf (coll (cv _ _ (meas M 0%nat))).
Proof.
  apply coll_nf; [ apply cn | ].
  assert (Hz := coll_zcl (cv _ _ (meas M 0%nat)) (cn _ _ _)).
  apply (Klt_nadd _ Ωi _ Hz Ωi_nf (cn _ _ _)); [ apply (Klt_Ωe _ Hz) | ].
  apply (Kmeas_below M (meas M 0%nat)). reflexivity.
Qed.

Theorem μ_below_BHO M : μ M < BachmannHoward.
Proof.
  rewrite <- BHO1_BachmannHoward. apply (proj1 BNotation_bounded). apply μ_nf.
Qed.

(** Every closed term of type [N] evaluates to a unique numeral, and every
    one of type [O] to a constructor. *)
Theorem T_value M : typing [] M TN ->
  exists n, star M (num n) /\ forall m, star M (num m) -> m = n.
Proof. intro H. apply T_value_of_SN; [ eapply typed_SN; eauto | exact H ]. Qed.

Theorem O_value M : typing [] M TO ->
  star M ZOc \/ exists V f, star M (app V Supc f) /\ typing [] f (TAr TN TO).
Proof. intro H. apply O_value_of_SN; [ eapply typed_SN; eauto | exact H ]. Qed.

(** ** Heights of trees

    A closed term of type [O] denotes a tree of height at most its
    ordinal: the branches [f n] of [Sup f] have smaller ordinals. *)

Lemma μ_branch V f n : typing [] (app V Supc f) TO -> μ (app TN f (num n)) < μ (app V Supc f).
Proof.
  intro HS. apply typing_app in HS as [HSup Hf]. inversion HSup; subst.
  assert (Hfn : meas (app TN f (num n)) = box 0 (meas f) (meas (num n)))
    by (apply meas_app, (typed_fun_not_special []); exact Hf).
  assert (Hlt : meas (app TN f (num n)) 0%nat ◃' meas (app (TAr TN TO) Supc f) 0%nat).
  { rewrite (meas_app (TAr TN TO) Supc f) by nsp. change (meas Supc) with ones.
    change (lev (TAr TN TO)) with 1%nat.
    apply ord_lt_le_trans with (szI (β (meas f))).
    - rewrite Hfn. rewrite (box_lo _ _ _ IX 0 (meas f) (meas (num n)) 0%nat), (box_hi _ _ _ IX 0 (meas f) (meas (num n)) 1%nat) by lia.
      unfold β. apply wm_increasing. rewrite !oadd_eq. apply naddOrd_increasing2. apply num_small.
    - apply ord_lt_le, β_lt; [ intro; apply ones_pos | apply meas_pos ]. }
  apply coll_lt_K; auto. apply (Kmeas_below _ _ (ord_lt_le _ _ Hlt)).
Qed.

Theorem term_height_le_μ M : typing [] M TO -> term_height M ≤ μ M.
Proof.
  induction M as [M IH] using
    (well_founded_induction (wf_inverse_image _ _ ord_lt μ ord_lt_wf)).
  intro HM. destruct (O_value M HM) as [Hz|[V [f [Hs Hf]]]].
  - rewrite <- (term_height_star _ _ Hz HM), term_height_ZO. apply zero_least.
  - assert (HS : typing [] (app V Supc f) TO) by (eapply star_typing; eauto).
    rewrite <- (term_height_star _ _ Hs HM).
    rewrite (term_height_Sup V f Hf).
    eapply ord_le_trans; [ | apply (μ_star _ _ _ Hs HM) ].
    rewrite ord_le_unfold. intro n.
    assert (Hb := μ_branch V f n HS).
    eapply ord_le_lt_trans; [ | exact Hb ].
    apply IH.
    + eapply ord_lt_le_trans; [ exact Hb | apply (μ_star _ _ _ Hs HM) ].
    + econstructor; [ exact Hf | apply typing_num ].
Qed.

(** Howard's bound: every closed term of type [O] denotes a tree of
    height below the Bachmann–Howard ordinal, and so does their
    supremum. *)
Theorem height_below_BHO M : typing [] M TO -> term_height M < BachmannHoward.
Proof.
  intro H. eapply ord_le_lt_trans; [ apply term_height_le_μ; exact H | apply μ_below_BHO ].
Qed.

Theorem Hts_le_BHO : Hts ≤ BachmannHoward.
Proof. apply Hts_least. apply height_below_BHO. Qed.
