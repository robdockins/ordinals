From Stdlib Require Import Arith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
From Stdlib Require Import Morphisms.
Import ListNotations.

From Ordinal Require Import Defs.
From Ordinal Require Import Operators.
From Ordinal Require Import Arith.
From Ordinal Require Import Cantor.
From Ordinal Require Import NaturalArith.
From Ordinal Require Import NaturalProduct.
From Ordinal Require Import NaturalExp.
From Ordinal Require Import Notation.CantorDecomposition.
From Ordinal Require Import Notation.CantorProduct.

(** * Howard's vectors over any Cantor notation system

    Howard's assignment for T (1970; [SystemTCL]) gives each term a vector of
    ordinals, one per type level, combined by [box n f g]: above level
    [n] the function's vector, at level [i ≤ n] the value
    [ω^(box (i+1)) ⊗ (f i ⊕ g i)].  [SystemTCL] works with the normal
    V forms below ε₀.  This file develops the same machinery for the
    notations of an arbitrary Cantor notation system
    ([has_cantor_decomposition]): natural sums, and products by powers
    of ω, computed on notations.  The order laws of [ω^w ⊗ y] come from
    comparing Cantor normal forms term by term ([shift_le], [shift_lt]),
    so no interpolants and no excluded middle are needed.

    On top of the toolkit, the combinatorial lemmas of the assignment:
    the combinator [S] ([S_decrease]) and the recursor on [N]
    ([R_decrease]) from [SystemTCL], and the two recursion steps on tree
    ordinals of T_O ([ROS_decrease], [RF_decrease]; see [HowardPlan.md],
    milestone 3a).  The intended instance is the Bachmann indices
    ([Notation.BachmannIdxCantor]). *)

Open Scope ord_scope.

Local Abbreviation V := NaturalArith.cantor_denote_nadd.

Section howard_vectors.
Variable Ca : Type.
Variable cf : Ca -> Ord.
Variable cP : Ca -> Prop.
Variable cX : has_cantor_decomposition cf cP.

(** ** Notations and their arithmetic *)

Record CN : Type := mkCN { cv : Ca ; cn : cP (cv) }.

Definition CN_denote (x:CN) : Ord := cf (cv x).

Canonical Structure CNo := ord CN CN_denote.

Lemma CN_complete (x:CN) : complete (sz x).
Proof. apply (cantor_decomp_complete cX). Qed.

Local Hint Resolve CN_complete : core.

Lemma single_ordered (a:Ca) : cantor_ordered cf [a].
Proof. simpl. auto. Qed.

Definition oadd (x y:CN) : CN := mkCN (cantor_nadd cX (cv x) (cv y)) (proj1 (cantor_nadd_correct cX _ _ (cn x) (cn y))).
Definition oexp (x:CN) : CN :=
  mkCN (cantor_recompose cX [cv x]) (proj1 (cantor_recompose_correct cX [cv x] (conj (cn x) I) (single_ordered _))).
Definition omul (x y:CN) : CN :=
  mkCN (cantor_nmul _ _ _ cX (cv x) (cv y)) (proj1 (cantor_nmul_correct _ _ _ cX _ _ (cn x) (cn y))).
Definition ozero : CN := mkCN (cantor_zero cX) (proj2 (cantor_zero_reflects cX)).
Definition oone : CN := oexp ozero.
Fixpoint onat (n:nat) : CN := match n with O => ozero | S n => oadd (onat n) oone end.
Definition oomega : CN := oexp oone.

Infix "⊕'" := oadd (at level 45, right associativity).

Lemma oadd_eq x y : sz (x ⊕' y) ≈ sz x ⊕ sz y.
Proof. apply (cantor_nadd_correct cX _ _ (cn x) (cn y)). Qed.

Lemma oexp_eq x : sz (oexp x) ≈ expOrd ω (sz x).
Proof.
  unfold sz; simpl; unfold CN_denote; simpl.
  rewrite <- (proj2 (cantor_recompose_correct cX [cv x] (conj (cn x) I) (single_ordered _))).
  simpl. apply addOrd_zero_r.
Qed.

Lemma ozero_eq : sz ozero ≈ 0.
Proof. symmetry. apply (proj1 (cantor_zero_reflects cX)). Qed.

Lemma oone_eq : sz oone ≈ 1.
Proof. unfold oone. rewrite oexp_eq, ozero_eq. apply expOrd_zero. Qed.

Lemma onat_eq n : sz (onat n) ≈ natOrdSize n.
Proof.
  induction n as [|n IH]; simpl onat; [apply ozero_eq|].
  rewrite oadd_eq, IH, oone_eq. simpl natOrdSize.
  rewrite naddOrd_succ2, naddOrd_zero_r. reflexivity.
Qed.

Lemma oomega_eq : sz oomega ≈ ω.
Proof.
  unfold oomega. rewrite oexp_eq, oone_eq. apply expOrd_one'. apply omega_gt0.
Qed.

(** *** Comparing Cantor normal forms shifted by an exponent *)

Definition shiftL (w:Ca) (xs:list Ca) : list Ca := map (cantor_nadd cX w) xs.

Lemma shiftL_each w xs : cP w -> each cP xs -> each cP (shiftL w xs).
Proof.
  intro Hw. induction xs as [|x xs IH]; simpl; auto. intros [Hx Hxs].
  split; auto. apply (cantor_nadd_correct cX _ _ Hw Hx).
Qed.

Lemma f_shift w x : cP w -> cP x -> cf (cantor_nadd cX w x) ≈ cf w ⊕ cf x.
Proof. intros. apply (cantor_nadd_correct cX); auto. Qed.

Lemma shiftL_ordered w xs : cP w -> each cP xs -> cantor_ordered cf xs -> cantor_ordered cf (shiftL w xs).
Proof.
  intro Hw. induction xs as [|x1 xs IH]; simpl; auto. intros [Hx1 Hxs] [Ho1 Ho2].
  split; [ | apply IH; auto ].
  destruct xs as [|x2 xs2]; simpl; auto. destruct Hxs as [Hx2 _].
  rewrite !f_shift by auto. apply naddOrd_monotone; [ reflexivity | exact Ho1 ].
Qed.

Lemma V_pos_cons x xs : 0 < V (map cf (x :: xs)).
Proof. simpl. eapply ord_lt_le_trans; [ apply expOrd_nonzero | apply naddOrd_le1 ]. Qed.

Lemma each_In' (Q:Ca -> Prop) xs x : each Q xs -> In x xs -> Q x.
Proof.
  induction xs as [|y ys IH]; simpl; [ tauto | ]. intros [Hy Hys] [<-|Hin]; auto.
Qed.

Lemma head_bound w x xs : cP w -> each cP (x :: xs) -> cantor_ordered cf (x :: xs) ->
  forall z, In z (shiftL w (x :: xs)) -> cf z ≤ cf (cantor_nadd cX w x).
Proof.
  intros Hw Hxs Ho z Hz. unfold shiftL in Hz. apply in_map_iff in Hz. destruct Hz as [y [<- Hy]].
  assert (HPy : cP y) by (eapply each_In'; eauto).
  rewrite !f_shift by (auto; apply Hxs). apply naddOrd_monotone; [ reflexivity | ].
  apply (ordered_head_le _ _ xs x Ho y Hy).
Qed.

Lemma shift_aux w : cP w -> forall xs ys, each cP xs -> each cP ys ->
  cantor_ordered cf xs -> cantor_ordered cf ys ->
  (V (map cf xs) ≤ V (map cf ys) -> V (map cf (shiftL w xs)) ≤ V (map cf (shiftL w ys))) /\
  (V (map cf xs) < V (map cf ys) -> V (map cf (shiftL w xs)) < V (map cf (shiftL w ys))).
Proof.
  intro Hw. induction xs as [|x xs IH]; intros ys Hxs Hys Hox Hoy.
  - split; intro H; simpl; [ apply zero_least | ].
    destruct ys as [|y ys]; [ elim (ord_lt_irreflexive 0); exact H | ].
    unfold shiftL. simpl map. apply (V_pos_cons (cantor_nadd cX w y) (map (cantor_nadd cX w) ys)).
  - destruct ys as [|y ys].
    + assert (Hc : ~ (V (map cf (x :: xs)) ≤ 0)).
      { intro H. apply (ord_lt_irreflexive 0). eapply ord_lt_le_trans; [ apply V_pos_cons | exact H ]. }
      split; intro H; [ elim Hc; exact H | elim Hc; apply ord_lt_le; exact H ].
    + destruct Hxs as [Hx Hxs']. destruct Hys as [Hy Hys'].
      assert (Hox' : cantor_ordered cf xs) by (destruct xs; simpl in *; tauto).
      assert (Hoy' : cantor_ordered cf ys) by (destruct ys; simpl in *; tauto).
      destruct (IH ys Hxs' Hys' Hox' Hoy') as [IHle IHlt].
      generalize (cantor_decomp_compare_correct cX x y Hx Hy).
      destruct (cantor_decomp_compare cX x y); simpl; intro Hc.
      * (* the leading exponent of xs is smaller *)
        assert (Hlt : V (map cf (shiftL w (x :: xs))) < V (map cf (shiftL w (y :: ys)))).
        { eapply ord_lt_le_trans.
          - apply (V_below_power _ _ (shiftL w (x :: xs)) (cf (cantor_nadd cX w x))
                     (cf (cantor_nadd cX w y))).
            + apply head_bound; simpl; auto.
            + rewrite !f_shift by auto. apply naddOrd_increasing2. exact Hc.
            + apply (cantor_decomp_complete cX).
          - simpl. apply naddOrd_le1. }
        split; intros _; [ apply ord_lt_le | ]; exact Hlt.
      * (* equal leading exponents *)
        assert (Hh : expOrd ω (cf (cantor_nadd cX w x)) ≈ expOrd ω (cf (cantor_nadd cX w y))).
        { rewrite !f_shift by auto. rewrite Hc. reflexivity. }
        split; intro H; simpl in H |- *.
        -- rewrite Hh. apply naddOrd_monotone; [ reflexivity | ]. apply IHle.
           apply (naddOrd_cancel_le _ _ (expOrd ω (cf x))).
           rewrite !(naddOrd_comm _ (expOrd ω (cf x))). rewrite Hc at 2. exact H.
        -- rewrite Hh. apply naddOrd_increasing2. apply IHlt.
           apply (naddOrd_cancel _ _ (expOrd ω (cf x))).
           rewrite !(naddOrd_comm _ (expOrd ω (cf x))). rewrite Hc at 2. exact H.
      * (* the leading exponent of ys is smaller: impossible *)
        assert (Hlt : V (map cf (y :: ys)) < V (map cf (x :: xs))).
        { eapply ord_lt_le_trans.
          - apply (V_below_power _ _ (y :: ys) (cf y) (cf x)); auto.
            + apply (ordered_head_le _ _ ys y Hoy).
            + apply (cantor_decomp_complete cX).
          - simpl. apply naddOrd_le1. }
        split; intro H; elim (ord_lt_irreflexive (V (map cf (x :: xs))));
          [ eapply ord_le_lt_trans; [ exact H | exact Hlt ]
          | eapply ord_lt_trans; [ exact H | exact Hlt ] ].
Qed.

(** *** Products by powers of ω *)

Definition wm (w y:CN) : CN := omul (oexp w) y.

Definition dec (x:CN) : list Ca := cantor_decompose cX (cv x).

Lemma dec_each x : each cP (dec x).
Proof. apply (cantor_decompose_correct cX (cv x) (cn x)). Qed.

Lemma dec_ordered x : cantor_ordered cf (dec x).
Proof. apply (cantor_decompose_correct cX (cv x) (cn x)). Qed.

Lemma dec_V x : sz x ≈ V (map cf (dec x)).
Proof. apply (dec_value _ _ _ cX (cv x) (cn x)). Qed.

Lemma dec_oexp w : Forall2 ord_eq (map cf (dec (oexp w))) [sz w].
Proof.
  apply (cantor_nadd_unique _ _ _ cX (dec (oexp w)) [cv w]); auto using dec_each, dec_ordered.
  - simpl. split; auto. apply cn.
  - apply single_ordered.
  - rewrite <- dec_V. rewrite oexp_eq. simpl. rewrite naddOrd_zero_r. reflexivity.
Qed.

Lemma wm_sem w y : sz (wm w y) ≈ V (map cf (shiftL (cv w) (dec y))).
Proof.
  unfold wm, sz; simpl; unfold CN_denote; simpl.
  rewrite (proj2 (cantor_nmul_correct _ _ _ cX _ _ (cn (oexp w)) (cn y))).
  change (cantor_decompose cX (cv (oexp w))) with (dec (oexp w)).
  change (cantor_decompose cX (cv y)) with (dec y).
  assert (H := dec_oexp w). inversion H as [|a' b l l' Ha Hl E1 E2]; subst.
  inversion Hl; subst.
  unfold cnf_prod. simpl. rewrite app_nil_r.
  apply V_eq2. unfold shiftL. rewrite map_map.
  assert (Hy := dec_each y). clear -Ha Hy. induction (dec y) as [|b bs IH]; simpl; constructor.
  - rewrite Ha. symmetry. apply f_shift; [ apply cn | apply Hy ].
  - apply IH. apply Hy.
Qed.

Lemma wm_mono_r (w y y':CN) : y ⊴ y' -> wm w y ⊴ wm w y'.
Proof.
  intro H. rewrite !wm_sem.
  apply (proj1 (shift_aux (cv w) (cn w) _ _ (dec_each y) (dec_each y') (dec_ordered y) (dec_ordered y'))).
  rewrite <- !dec_V. exact H.
Qed.

Lemma wm_increasing (w y y':CN) : y ◃ y' -> wm w y ◃ wm w y'.
Proof.
  intro H. rewrite !wm_sem.
  apply (proj2 (shift_aux (cv w) (cn w) _ _ (dec_each y) (dec_each y') (dec_ordered y) (dec_ordered y'))).
  rewrite <- !dec_V. exact H.
Qed.

Lemma V_map_mono (g h:Ca -> Ca) xs : (forall x, In x xs -> cf (g x) ≤ cf (h x)) ->
  V (map cf (map g xs)) ≤ V (map cf (map h xs)).
Proof.
  induction xs as [|x xs IH]; simpl; intro H; [ reflexivity | ].
  apply naddOrd_monotone; [ apply expOrd_monotone; auto | apply IH; auto ].
Qed.

Lemma wm_mono_l (w w' y:CN) : w ⊴ w' -> wm w y ⊴ wm w' y.
Proof.
  intro H. rewrite !wm_sem. apply V_map_mono. intros x Hx.
  assert (Hpx : cP x) by (eapply each_In'; [ apply dec_each | exact Hx ]).
  rewrite !f_shift by (auto; apply cn). apply naddOrd_monotone; [ exact H | reflexivity ].
Qed.

Lemma wm_mono (w w' y y':CN) : w ⊴ w' -> y ⊴ y' -> wm w y ⊴ wm w' y'.
Proof. intros Hw Hy. eapply ord_le_trans; [ apply wm_mono_r, Hy | apply wm_mono_l, Hw ]. Qed.

Lemma wm_ge (w y:CN) : y ⊴ wm w y.
Proof.
  rewrite dec_V, wm_sem. unfold shiftL. rewrite <- (map_id (dec y)) at 1.
  apply V_map_mono. intros x Hx.
  assert (Hpx : cP x) by (eapply each_In'; [ apply dec_each | exact Hx ]).
  rewrite f_shift by (auto; apply cn). apply naddOrd_le2.
Qed.

Lemma wm_pos (w y:CN) : 0 < sz y -> 0 < sz (wm w y).
Proof. intro H. eapply ord_lt_le_trans; [exact H | apply wm_ge]. Qed.

Lemma wm_ge_exp (w y:CN) : 0 < sz y -> oexp w ⊴ wm w y.
Proof.
  intro H. rewrite oexp_eq, wm_sem.
  rewrite dec_V in H. destruct (dec y) as [|b bs] eqn:E; [ elim (ord_lt_irreflexive 0); exact H | ].
  simpl. eapply ord_le_trans; [ | apply naddOrd_le1 ]. apply expOrd_monotone.
  assert (Hb : cP b) by (assert (Hd := dec_each y); rewrite E in Hd; apply Hd).
  rewrite f_shift by (auto; apply cn). apply naddOrd_le1.
Qed.

Lemma wm_add (w y z:CN) : sz (wm w (y ⊕' z)) ≈ sz (wm w y) ⊕ sz (wm w z).
Proof.
  unfold wm, sz; simpl; unfold CN_denote; simpl.
  rewrite (cantor_nmul_nadd_r _ _ _ cX _ _ _ (cn (oexp w)) (cn y) (cn z)).
  apply (cantor_nadd_correct cX); apply (cantor_nmul_correct _ _ _ cX);
    first [ apply cn | exact (cn (oexp w)) ].
Qed.

Lemma wm_wm (a b y:CN) : sz (wm a (wm b y)) ≈ sz (wm (a ⊕' b) y).
Proof.
  unfold wm, sz; simpl; unfold CN_denote; simpl.
  rewrite <- (cantor_nmul_assoc _ _ _ cX _ _ _ (cn (oexp a)) (cn (oexp b)) (cn y)).
  apply (cantor_nmul_proper _ _ _ cX);
    first [ apply cn | exact (cn (oexp a)) | exact (cn (oexp b)) | exact (cn (oexp (a ⊕' b)))
          | idtac ].
  - apply (cantor_nmul_correct _ _ _ cX); first [ exact (cn (oexp a)) | exact (cn (oexp b)) ].
  - apply (cantor_nmul_exp _ _ _ cX); apply cn.
  - reflexivity.
Qed.

Lemma wm_oexp (a b:CN) : sz (wm a (oexp b)) ≈ sz (oexp (a ⊕' b)).
Proof. apply (cantor_nmul_exp _ _ _ cX); apply cn. Qed.

Lemma wm_zero (y:CN) : sz (wm ozero y) ≈ sz y.
Proof.
  rewrite wm_sem, dec_V. apply V_eq2. unfold shiftL. rewrite map_map.
  assert (Hy := dec_each y). clear -Hy. induction (dec y) as [|b bs IH]; simpl; constructor.
  - rewrite f_shift by first [ exact (cn ozero) | apply Hy ]. change (cf (cv ozero)) with (sz ozero).
    rewrite ozero_eq. apply naddOrd_zero_l.
  - apply IH. apply Hy.
Qed.

Lemma wm_ozero_r (w:CN) : sz (wm w ozero) ≈ 0.
Proof.
  rewrite wm_sem. assert (H := dec_V ozero). rewrite ozero_eq in H.
  destruct (dec ozero) as [|b bs]; [ reflexivity | ].
  elim (ord_lt_irreflexive 0). rewrite H at 2. apply V_pos_cons.
Qed.

(** *** The order laws used by the assignment *)

Lemma oadd_mono (x x' y y':CN) : x ⊴ x' -> y ⊴ y' -> x ⊕' y ⊴ x' ⊕' y'.
Proof. intros. rewrite !oadd_eq. apply naddOrd_monotone; auto. Qed.

Lemma oadd_le1 (x y:CN) : x ⊴ x ⊕' y.
Proof. rewrite oadd_eq. apply naddOrd_le1. Qed.

Lemma oadd_le2 (x y:CN) : y ⊴ x ⊕' y.
Proof. rewrite oadd_eq. apply naddOrd_le2. Qed.

Lemma oadd_lt1 (x y:CN) : 0 < sz y -> x ◃ x ⊕' y.
Proof.
  intro H. rewrite oadd_eq. rewrite <- (naddOrd_zero_r (sz x)) at 1.
  apply naddOrd_increasing2. exact H.
Qed.

Lemma oadd_lt2 (x y:CN) : 0 < sz x -> y ◃ x ⊕' y.
Proof.
  intro H. rewrite oadd_eq. rewrite <- (naddOrd_zero_l (sz y)) at 1.
  apply naddOrd_increasing1. exact H.
Qed.

Lemma oadd_pos1 (x y:CN) : 0 < sz x -> 0 < sz (x ⊕' y).
Proof. intro H. eapply ord_lt_le_trans; [exact H | apply oadd_le1]. Qed.

Lemma oexp_mono (x y:CN) : x ⊴ y -> oexp x ⊴ oexp y.
Proof. intro H. rewrite !oexp_eq. apply expOrd_monotone. exact H. Qed.

Lemma oexp_increasing (x y:CN) : x ◃ y -> oexp x ◃ oexp y.
Proof. intro H. rewrite !oexp_eq. apply expOrd_increasing; [apply omega_gt1 | exact H]. Qed.

Lemma oexp_pos (x:CN) : 0 < sz (oexp x).
Proof. rewrite oexp_eq. apply expOrd_nonzero. Qed.

Lemma oexp_ge (x:CN) : x ⊴ oexp x.
Proof. rewrite oexp_eq. apply le_expOmega. Qed.

Lemma below_oexp (c:CN) (x y:Ord) :
  x < sz (oexp c) -> y < sz (oexp c) -> x ⊕ y < sz (oexp c).
Proof. rewrite !oexp_eq. apply nadd_closed_con. apply CN_complete. Qed.

(** *** Absorption

    Ca finite natural sum of ordinals below [ω^E ⊗ y] is below
    [ω^L ⊗ y], when [E < L] and [y > 0]. *)

Fixpoint sumO (us:list Ord) : Ord :=
  match us with [] => 0 | u :: us => u ⊕ sumO us end.

Fixpoint orep (k:nat) (y:CN) : CN :=
  match k with O => ozero | S k => orep k y ⊕' y end.

Lemma wm_orep k w y : sz (wm w (orep k y)) ≈ nrep k (sz (wm w y)).
Proof.
  induction k as [|k IH]; simpl orep; simpl nrep.
  - apply wm_ozero_r.
  - rewrite wm_add, IH. reflexivity.
Qed.

Lemma orep_eq k y : sz (orep k y) ≈ nrep k (sz y).
Proof.
  induction k as [|k IH]; simpl orep; simpl nrep; [ apply ozero_eq | ].
  rewrite oadd_eq, IH. reflexivity.
Qed.

Lemma nrep_zero k : nrep k 0 ≈ 0.
Proof. induction k; simpl; [ reflexivity | ]. rewrite IHk. apply naddOrd_zero_r. Qed.

Lemma nrep_below k x d : complete d -> x < expOrd ω d -> nrep k x < expOrd ω d.
Proof.
  intros Hd Hx. induction k; simpl; [ apply expOrd_nonzero | ].
  apply nadd_closed_con; auto.
Qed.

Lemma nrep_V_lt k xs : xs <> [] -> each cP xs ->
  nrep k (V (map cf xs)) < V (map cf (shiftL (cv oone) xs)).
Proof.
  induction xs as [|x xs IH]; intros Hne Hxs; [ tauto | ]. destruct Hxs as [Hx Hxs].
  simpl. rewrite nrep_nadd.
  apply (proj1 (naddOrd_increasing_both _ _ _ _)).
  - apply nrep_below; [ apply (cantor_decomp_complete cX) | ].
    apply expOrd_increasing; [ apply omega_gt1 | ].
    rewrite f_shift by first [ exact (cn oone) | exact Hx ]. change (cf (cv oone)) with (sz oone). rewrite oone_eq.
    rewrite <- (naddOrd_zero_l (cf x)) at 1. apply naddOrd_increasing1. apply succ_lt.
  - destruct xs as [|x' xs']; [ simpl; rewrite nrep_zero; reflexivity | ].
    apply ord_lt_le. apply IH; auto. discriminate.
Qed.

Lemma orep_below (k:nat) (y:CN) : 0 < sz y -> orep k y ◃ wm oone y.
Proof.
  intro Hy. rewrite orep_eq, wm_sem, dec_V.
  apply nrep_V_lt; [ | apply dec_each ].
  intro E. rewrite dec_V, E in Hy. elim (ord_lt_irreflexive 0). exact Hy.
Qed.

Lemma absorb (E L y:CN) (us:list Ord) :
  0 < sz y -> E ◃ L -> Forall (fun u => u ≤ sz (wm E y)) us -> sumO us < sz (wm L y).
Proof.
  intros Hy HEL Hus.
  apply ord_le_lt_trans with (nrep (length us) (sz (wm E y))).
  { clear -Hus. induction Hus as [|u us Hu _ IH]; simpl; [reflexivity|].
    rewrite (naddOrd_comm (nrep _ _)). apply naddOrd_monotone; auto. }
  rewrite <- wm_orep.
  eapply ord_lt_le_trans; [apply wm_increasing, orep_below, Hy|].
  rewrite wm_wm. apply wm_mono; [|reflexivity].
  rewrite oadd_eq, oone_eq. rewrite naddOrd_succ2, naddOrd_zero_r. apply succ_least. exact HEL.
Qed.

Lemma ozero_lt (x:CN) : 0 < sz x -> ozero ◃ x.
Proof. intro H. rewrite ozero_eq. exact H. Qed.

Local Hint Resolve ozero_lt : core.

#[local] Opaque CN_denote oadd omul oexp wm onat ozero oone oomega.

Lemma oadd_lt_mono (x x' y y':CN) : x' ◃ x -> y' ⊴ y -> x' ⊕' y' ◃ x ⊕' y.
Proof. intros. rewrite !oadd_eq. apply (proj1 (naddOrd_increasing_both _ _ _ _)); auto. Qed.

Lemma oadd_lt_mono2 (x x' y y':CN) : x' ⊴ x -> y' ◃ y -> x' ⊕' y' ◃ x ⊕' y.
Proof. intros. rewrite !oadd_eq. apply (proj2 (naddOrd_increasing_both _ _ _ _)); auto. Qed.

(** ** Vectors and Howard's operation

    A vector assigns an ordinal to each type level.  Applying a function
    with vector [f] to an argument of level [n] with vector [g] gives
    [box n f g]: above [n] the vector of the function, and at level
    [i ≤ n] the value [ω^(box n f g (i+1)) ⊗ (f i ⊕ g i)].  Each level
    exponentiates the one above it, as cut elimination does. *)

Definition vec := nat -> CN.

Fixpoint boxd (f g:vec) (i d:nat) : CN :=
  match d with
  | O => wm (f (S i)) (f i ⊕' g i)
  | S d => wm (boxd f g (S i) d) (f i ⊕' g i)
  end.

Definition box (n:nat) (f g:vec) : vec :=
  fun i => if i <=? n then boxd f g i (n - i) else f i.

Lemma box_hi n f g i : (n < i)%nat -> box n f g i = f i.
Proof. intro H. unfold box. destruct (Nat.leb_spec i n); [lia | reflexivity]. Qed.

Lemma box_lo n f g i : (i <= n)%nat -> box n f g i = wm (box n f g (S i)) (f i ⊕' g i).
Proof.
  intro H. unfold box. rewrite (proj2 (Nat.leb_le i n) H).
  remember (n - i)%nat as d. destruct d as [|d]; cbn [boxd].
  - rewrite (proj2 (Nat.leb_gt (S i) n)) by lia. reflexivity.
  - rewrite (proj2 (Nat.leb_le (S i) n)) by lia. replace (n - S i)%nat with d by lia. reflexivity.
Qed.

(** Downward induction on levels. *)
Lemma down_ind (P:nat -> Prop) (m:nat) :
  (forall i, (i <= m)%nat -> (forall j, (i < j)%nat -> (j <= m)%nat -> P j) -> P i) ->
  forall i, (i <= m)%nat -> P i.
Proof.
  intros H i Hi. remember (m - i)%nat as d. revert i Hi Heqd.
  induction d as [d IH] using lt_wf_ind. intros i Hi Hd.
  apply H; auto. intros j Hij Hjm. apply (IH (m - j)%nat); auto; lia.
Qed.

Lemma box_ge_f n f g i : f i ⊴ box n f g i.
Proof.
  destruct (le_lt_dec i n).
  - rewrite box_lo by auto. eapply ord_le_trans; [apply oadd_le1 | apply wm_ge].
  - rewrite box_hi by auto. reflexivity.
Qed.

Lemma box_ge_sum n f g i : (i <= n)%nat -> f i ⊕' g i ⊴ box n f g i.
Proof. intro H. rewrite box_lo by auto. apply wm_ge. Qed.

Lemma box_pos n f g : (forall j, 0 < sz (f j)) -> forall i, 0 < sz (box n f g i).
Proof. intros Hf i. eapply ord_lt_le_trans; [apply Hf | apply box_ge_f]. Qed.

Lemma box_mono m n f f' g g' : (n < m)%nat ->
  (forall j, (j <= m)%nat -> f' j ⊴ f j) -> (forall j, (j <= n)%nat -> g' j ⊴ g j) ->
  forall i, (i <= m)%nat -> box n f' g' i ⊴ box n f g i.
Proof.
  intros Hnm Hf Hg. apply down_ind. intros i Hi IH.
  destruct (le_lt_dec i n).
  - rewrite (box_lo n f' g' i), (box_lo n f g i) by auto. apply wm_mono; [apply IH; lia|].
    apply oadd_mono; auto.
  - rewrite (box_hi n f' g' i), (box_hi n f g i) by auto. auto.
Qed.

Lemma box_mono_all n f f' g g' :
  (forall j, f' j ⊴ f j) -> (forall j, g' j ⊴ g j) -> forall i, box n f' g' i ⊴ box n f g i.
Proof.
  intros Hf Hg i. apply box_mono with (m := Nat.max i (S n)); auto; lia.
Qed.

Lemma box_lt0 m n (f f' g g':vec) : (n < m)%nat ->
  (forall j, (j <= m)%nat -> f' j ⊴ f j) -> (forall j, (j <= n)%nat -> g' j ⊴ g j) ->
  (f' 0%nat ◃ f 0%nat \/ g' 0%nat ◃ g 0%nat) -> box n f' g' 0%nat ◃ box n f g 0%nat.
Proof.
  intros Hnm Hf Hg H0. rewrite (box_lo n f' g' 0%nat), (box_lo n f g 0%nat) by lia.
  eapply ord_le_lt_trans; [apply wm_mono; [apply (box_mono m n f f' g g'); auto; lia | reflexivity]|].
  apply wm_increasing. destruct H0 as [H0|H0].
  - apply oadd_lt_mono; auto. apply Hg; lia.
  - apply oadd_lt_mono2; auto. apply Hf; lia.
Qed.

Lemma box_ext n f f' g g' i0 :
  (forall j, (i0 <= j)%nat -> (j <= S n)%nat -> f j = f' j) ->
  (forall j, (i0 <= j)%nat -> (j <= n)%nat -> g j = g' j) ->
  forall i, (i0 <= i)%nat -> (i <= S n)%nat -> box n f g i = box n f' g' i.
Proof.
  intros Hf Hg i Hi0 Hi. revert Hi0.
  apply (down_ind (fun i => (i0 <= i)%nat -> box n f g i = box n f' g' i) (S n)); auto.
  intros k Hk IH Hk0. destruct (le_lt_dec k n).
  - rewrite (box_lo n f g k), (box_lo n f' g' k) by auto. rewrite IH by lia. rewrite Hf, Hg by lia. reflexivity.
  - rewrite (box_hi n f g k), (box_hi n f' g' k) by auto. apply Hf; lia.
Qed.

Lemma sumO3 a b c : sumO [a; b; c] ≈ a ⊕ b ⊕ c.
Proof. simpl. rewrite naddOrd_zero_r. reflexivity. Qed.

Lemma le_sumO3 a b c : a ≤ sumO [a; b; c].
Proof. simpl. apply naddOrd_le1. Qed.

(** Regrouping sums, stated once for abstract ordinals: rewriting inside
    the large goals below is very slow. *)
Lemma split_head u a b us : u ≤ a ⊕ b -> sumO (u :: us) ≤ sumO (a :: b :: us).
Proof.
  intro H. cbn [sumO]. rewrite naddOrd_assoc. apply naddOrd_monotone; [exact H | reflexivity].
Qed.

Lemma le_sumO4 a b c d : a ⊕ b ⊕ c ⊕ d ≤ sumO [a; b; c; d].
Proof. cbn [sumO]. rewrite naddOrd_zero_r. reflexivity. Qed.

Lemma split_sum3 u a b c : u ≤ (a ⊕ b) ⊕ c -> u ≤ sumO [a; b; c].
Proof. intro H. cbn [sumO]. rewrite naddOrd_zero_r, naddOrd_assoc. exact H. Qed.

(** ** The key inequalities

    The combinator [S]: [S a b d] at levels [p, q, r] (the levels of the
    types of [a], [b], [d]) has a larger vector than [a d (b d)], whose
    middle application is at level [s], at every level up to [t].  This
    is Howard's lemma: above [r] the vector of [S a b] dominates that of
    [a b] with room to spare, and below [r] the duplicated [d] is paid
    for by one extra power of ω at each level. *)

Lemma S_decrease (p q r s t:nat) (Sv A B D:vec) :
  (forall j, 0 < sz (Sv j)) -> (forall j, 0 < sz (A j)) -> (forall j, 0 < sz (B j)) ->
  (forall j, 0 < sz (D j)) ->
  (r < p)%nat -> (r < q)%nat -> (s <= q)%nat -> (s < p)%nat -> (t <= p)%nat ->
  forall i, (i <= t)%nat ->
    box s (box r A D) (box r B D) i ◃ box r (box q (box p Sv A) B) D i.
Proof.
  intros HS HA HB HD H1 H2 H3 H4 H5.
  set (Sa := box p Sv A). set (c := box q Sa B). set (X := box r A D). set (Y := box r B D).
  set (Rb := box s A B).
  assert (HSa : forall j, 0 < sz (Sa j)) by (apply box_pos; auto).
  assert (Hc : forall j, 0 < sz (c j)) by (apply box_pos; auto).
  assert (HRb : forall i, (r < i)%nat -> box s X Y i = Rb i).
  { intros i Hi. destruct (le_lt_dec i (S s)) as [Hle|Hgt].
    - apply box_ext with (i0 := S r); auto; intros j Hj _; unfold X, Y; apply box_hi; lia.
    - unfold Rb. rewrite (box_hi s X Y i), (box_hi s A B i) by lia. unfold X. apply box_hi; lia. }
  (* Above [r]: [S a b] against [a b]. *)
  assert (Hup : forall i, (i <= p)%nat -> (S r <= i)%nat ->
            ((i <= q)%nat -> sumO [sz (Rb i); sz (A i); sz (B i)] < sz (c i)) /\ Rb i ◃ c i).
  { apply (down_ind (fun i => (S r <= i)%nat ->
             ((i <= q)%nat -> sumO [sz (Rb i); sz (A i); sz (B i)] < sz (c i)) /\ Rb i ◃ c i) p).
    intros i Hip IH Hri.
    destruct (le_lt_dec i q) as [Hiq|Hiq].
    - assert (Hci : c i = wm (c (S i)) (Sa i ⊕' B i)) by (apply box_lo; auto).
      assert (HSai : Sv i ⊕' A i ⊴ Sa i) by (apply box_ge_sum; lia).
      assert (HAy : A i ◃ Sa i ⊕' B i).
      { eapply ord_lt_le_trans; [apply oadd_lt2, HS|].
        eapply ord_le_trans; [exact HSai | apply oadd_le1]. }
      assert (HBy : B i ⊴ Sa i ⊕' B i) by apply oadd_le2.
      assert (Hy : 0 < sz (Sa i ⊕' B i)) by (apply oadd_pos1; auto).
      assert (Hfirst : sumO [sz (Rb i); sz (A i); sz (B i)] < sz (c i)).
      { rewrite Hci. destruct (le_lt_dec i s) as [His|His].
        - assert (HR : Rb i = wm (Rb (S i)) (A i ⊕' B i)) by (apply box_lo; auto).
          assert (IH1 : Rb (S i) ◃ c (S i)) by (apply (IH (S i)); lia).
          apply absorb with (E := Rb (S i)); auto.
          repeat constructor.
          + rewrite HR. apply wm_mono; [reflexivity|]. apply oadd_mono; [|reflexivity].
            apply ord_lt_le. eapply ord_lt_le_trans; [apply oadd_lt2, HS | exact HSai].
          + eapply ord_le_trans; [apply ord_lt_le, HAy | apply wm_ge].
          + eapply ord_le_trans; [exact HBy | apply wm_ge].
        - assert (HR : Rb i = A i) by (apply box_hi; auto). rewrite HR.
          apply absorb with (E := ozero); auto.
          repeat constructor; rewrite wm_zero; auto using ord_lt_le. }
      split; [intros _; exact Hfirst|].
      eapply ord_le_lt_trans; [apply le_sumO3 | exact Hfirst].
    - split; [intro; lia|].
      unfold c. rewrite box_hi by auto. unfold Rb. rewrite box_hi by lia.
      eapply ord_lt_le_trans; [apply oadd_lt2, HS | apply box_ge_sum; auto]. }
  (* Below [r]: the duplicated argument. *)
  assert (Hlow : forall i, (i <= S r)%nat ->
            sumO [sz (box s X Y i); sz (X i); sz (Y i)] < sz (box r c D i)).
  { apply down_ind. intros i Hi IH.
    destruct (Nat.eq_dec i (S r)) as [->|Hne].
    - rewrite HRb by lia. unfold X, Y. rewrite (box_hi r A D (S r)), (box_hi r B D (S r)), (box_hi r c D (S r)) by lia.
      apply Hup; lia.
    - assert (Hir : (i <= r)%nat) by lia.
      set (E := box s X Y (S i) ⊕' (X (S i) ⊕' Y (S i))).
      assert (HE : E ◃ box r c D (S i)).
      { unfold E. rewrite !oadd_eq. rewrite <- (naddOrd_zero_r (sz (Y (S i)))). apply (IH (S i)); lia. }
      assert (HAc : A i ⊴ c i).
      { eapply ord_le_trans; [|apply (box_ge_sum q Sa B i); lia].
        eapply ord_le_trans; [|apply oadd_le1].
        eapply ord_le_trans; [|apply (box_ge_sum p Sv A i); lia]. apply oadd_le2. }
      assert (HBc : B i ⊴ c i).
      { eapply ord_le_trans; [|apply (box_ge_sum q Sa B i); lia]. apply oadd_le2. }
      set (y := c i ⊕' D i).
      assert (Hy : 0 < sz y) by (apply oadd_pos1; auto).
      assert (HXi : X i = wm (X (S i)) (A i ⊕' D i)) by (apply box_lo; auto).
      assert (HYi : Y i = wm (Y (S i)) (B i ⊕' D i)) by (apply box_lo; auto).
      assert (HX : X i ⊴ wm E y).
      { rewrite HXi. apply wm_mono; [|apply oadd_mono; auto; reflexivity].
        unfold E. eapply ord_le_trans; [|apply oadd_le2]. apply oadd_le1. }
      assert (HY : Y i ⊴ wm E y).
      { rewrite HYi. apply wm_mono; [|apply oadd_mono; auto; reflexivity].
        unfold E. eapply ord_le_trans; [|apply oadd_le2]. apply oadd_le2. }
      rewrite (box_lo r c D i) by auto.
      destruct (le_lt_dec i s) as [His|His].
      + rewrite (box_lo s X Y i) by auto.
        set (Rh := box s X Y (S i)).
        apply ord_le_lt_trans with (sumO [sz (wm Rh (X i)); sz (wm Rh (Y i)); sz (X i); sz (Y i)]).
        { apply split_head. rewrite wm_add. reflexivity. }
        apply absorb with (E := E); auto.
        repeat constructor; auto.
        * rewrite HXi, wm_wm. apply wm_mono; [|apply oadd_mono; auto; reflexivity].
          unfold E, Rh. apply oadd_mono; [reflexivity | apply oadd_le1].
        * rewrite HYi, wm_wm. apply wm_mono; [|apply oadd_mono; auto; reflexivity].
          unfold E, Rh. apply oadd_mono; [reflexivity | apply oadd_le2].
      + rewrite (box_hi s X Y i) by auto.
        apply absorb with (E := E); repeat constructor; auto. }
  intros i Hi. destruct (le_lt_dec i r).
  - eapply ord_le_lt_trans; [apply le_sumO3 | apply Hlow; lia].
  - rewrite HRb by lia. rewrite (box_hi r c D i) by lia. apply Hup; lia.
Qed.

(** The recursor.  [R n̄] at a type of level [k] has the vector [vspec k n]:
    [n+1] at level [k+2], the level of the recursor, and [1] elsewhere;
    the unapplied recursor has [ω] there instead ([gen]). *)

Definition vspec (k n:nat) : vec := fun j => if j =? S (S k) then onat (S n) else oone.
Definition gen (k:nat) : vec := fun j => if j =? S (S k) then oomega else oone.

Lemma oone_pos : 0 < sz oone.
Proof. rewrite oone_eq. apply succ_lt. Qed.

Lemma onat_pos n : 0 < sz (onat (S n)).
Proof. rewrite onat_eq. apply (natOrdSize_increasing 0 (S n)). lia. Qed.

Lemma vspec_pos k n j : 0 < sz (vspec k n j).
Proof. unfold vspec. destruct (j =? S (S k)); auto using oone_pos, onat_pos. Qed.

Lemma gen_pos k j : 0 < sz (gen k j).
Proof.
  unfold gen. destruct (j =? S (S k)); auto using oone_pos.
  rewrite oomega_eq. apply omega_gt0.
Qed.

Lemma sumO4 a b c d : sumO [a; b; c; d] ≈ a ⊕ b ⊕ c ⊕ d.
Proof. cbn [sumO]. rewrite naddOrd_zero_r. reflexivity. Qed.

(** The recursion step [R (n+1) a b ↦ b n (R n a b)], at a type of level
    [k]: the vector of the redex is larger at every level up to [k].  The
    extra power of ω at level [k+1], from [n+2] against [n+1], pays for
    the extra application of [b]. *)
Lemma R_decrease (k n:nat) (A B Nv:vec) :
  (forall j, 0 < sz (A j)) -> (forall j, 0 < sz (B j)) ->
  Nv 0%nat ◃ oexp (onat (S n)) ->
  forall i, (i <= k)%nat ->
    box k (box 0 B Nv) (box (S k) (box k (vspec k n) A) B) i
      ◃ box (S k) (box k (vspec k (S n)) A) B i.
Proof.
  intros HA HB HN.
  set (P := box k (vspec k n) A). set (P' := box k (vspec k (S n)) A).
  set (W := box (S k) P B). set (L := box (S k) P' B). set (Bn := box 0 B Nv).
  set (Rh := box k Bn W).
  assert (HPP : forall j, (j <= S k)%nat -> P j = P' j).
  { intros j Hj. apply box_ext with (i0 := 0%nat); [| intros; reflexivity | lia | lia].
    intros j' _ Hj'. unfold vspec. rewrite (proj2 (Nat.eqb_neq j' (S (S k)))) by lia. reflexivity. }
  assert (HP : forall j, 0 < sz (P j)) by (apply box_pos, vspec_pos).
  assert (HW1 : W (S k) = wm (onat (S n)) (oone ⊕' B (S k))).
  { unfold W. rewrite box_lo by auto. unfold P. rewrite !box_hi by lia.
    unfold vspec. rewrite Nat.eqb_refl, (proj2 (Nat.eqb_neq (S k) (S (S k)))) by lia. reflexivity. }
  assert (HL1 : L (S k) = wm (onat (S (S n))) (oone ⊕' B (S k))).
  { unfold L. rewrite box_lo by auto. unfold P'. rewrite !box_hi by lia.
    unfold vspec. rewrite Nat.eqb_refl, (proj2 (Nat.eqb_neq (S k) (S (S k)))) by lia. reflexivity. }
  assert (Hup : forall i, (i <= S k)%nat -> (1 <= i)%nat ->
            sumO [sz (Rh i); sz (W i); sz (B i); sz (onat (S n))] < sz (L i)).
  { apply (down_ind (fun i => (1 <= i)%nat ->
             sumO [sz (Rh i); sz (W i); sz (B i); sz (onat (S n))] < sz (L i)) (S k)).
    intros i Hi IH H1i.
    destruct (Nat.eq_dec i (S k)) as [->|Hne].
    - assert (HR : Rh (S k) = B (S k)).
      { unfold Rh. rewrite box_hi by lia. unfold Bn. apply box_hi; lia. }
      rewrite HR, HW1, HL1.
      assert (Hy : 0 < sz (oone ⊕' B (S k))) by (apply oadd_pos1, oone_pos).
      apply absorb with (E := onat (S n)); auto.
      + rewrite !onat_eq. apply natOrdSize_increasing. lia.
      + repeat constructor.
        * eapply ord_le_trans; [apply oadd_le2 | apply wm_ge].
        * reflexivity.
        * eapply ord_le_trans; [apply oadd_le2 | apply wm_ge].
        * eapply ord_le_trans; [apply oexp_ge | apply wm_ge_exp; auto].
    - assert (Hik : (i <= k)%nat) by lia.
      set (y := P i ⊕' B i).
      assert (Hy : 0 < sz y) by (apply oadd_pos1; auto).
      set (E := Rh (S i) ⊕' (W (S i) ⊕' (B (S i) ⊕' onat (S n)))).
      assert (HE : E ◃ L (S i)).
      { unfold E. rewrite !oadd_eq. eapply ord_le_lt_trans; [apply le_sumO4 | apply (IH (S i)); lia]. }
      assert (HLi : L i = wm (L (S i)) (P i ⊕' B i)).
      { unfold L. rewrite box_lo by lia. rewrite HPP by lia. reflexivity. }
      assert (HWi : W i = wm (W (S i)) y) by (apply box_lo; lia).
      assert (HRi : Rh i = wm (Rh (S i)) (B i ⊕' W i)).
      { unfold Rh. rewrite box_lo by lia. unfold Bn. rewrite (box_hi 0 B Nv i) by lia. reflexivity. }
      rewrite HLi.
      apply ord_le_lt_trans with
        (sumO [sz (wm (Rh (S i)) (B i)); sz (wm (Rh (S i)) (W i)); sz (W i); sz (B i); sz (onat (S n))]).
      { apply split_head. rewrite HRi, wm_add. reflexivity. }
      apply absorb with (E := E); auto.
      repeat constructor.
      + apply wm_mono; [apply oadd_le1 | apply oadd_le2].
      + rewrite HWi, wm_wm. apply wm_mono; [|reflexivity].
        unfold E. apply oadd_mono; [reflexivity | apply oadd_le1].
      + rewrite HWi. apply wm_mono; [|reflexivity].
        unfold E. eapply ord_le_trans; [|apply oadd_le2]. apply oadd_le1.
      + eapply ord_le_trans; [apply oadd_le2 | apply wm_ge].
      + eapply ord_le_trans; [|apply wm_ge_exp; auto].
        eapply ord_le_trans; [|apply oexp_ge].
        unfold E. eapply ord_le_trans; [|apply oadd_le2].
        eapply ord_le_trans; [|apply oadd_le2]. apply oadd_le2. }
  intros i Hi. destruct i as [|i].
  - assert (HB0 : Bn 0%nat = wm (B 1%nat) (B 0%nat ⊕' Nv 0%nat)).
    { unfold Bn. rewrite box_lo by lia. rewrite box_hi by lia. reflexivity. }
    assert (HW0 : W 0%nat = wm (W 1%nat) (P 0%nat ⊕' B 0%nat)) by (apply box_lo; lia).
    assert (HR0 : Rh 0%nat = wm (Rh 1%nat) (Bn 0%nat ⊕' W 0%nat)) by (apply box_lo; lia).
    assert (HL0 : L 0%nat = wm (L 1%nat) (P 0%nat ⊕' B 0%nat)).
    { unfold L. rewrite box_lo by lia. rewrite HPP by lia. reflexivity. }
    set (y := P 0%nat ⊕' B 0%nat).
    assert (Hy : 0 < sz y) by (apply oadd_pos1; auto).
    set (E := Rh 1%nat ⊕' (W 1%nat ⊕' (B 1%nat ⊕' onat (S n)))).
    assert (HE : E ◃ L 1%nat).
    { unfold E. rewrite !oadd_eq. eapply ord_le_lt_trans; [apply le_sumO4 | apply Hup; lia]. }
    change (Rh 0%nat ◃ L 0%nat). rewrite HL0.
    apply ord_le_lt_trans with
      (sumO [sz (wm (Rh 1%nat ⊕' B 1%nat) (B 0%nat)); sz (wm (Rh 1%nat ⊕' B 1%nat) (Nv 0%nat));
             sz (wm (Rh 1%nat) (W 0%nat))]).
    { apply split_sum3. rewrite HR0, wm_add, HB0, wm_wm, wm_add. reflexivity. }
    apply absorb with (E := E); auto.
    repeat constructor.
    + apply wm_mono; [|apply oadd_le2].
      unfold E. apply oadd_mono; [reflexivity|].
      eapply ord_le_trans; [|apply oadd_le2]. apply oadd_le1.
    + eapply ord_le_trans; [apply wm_mono; [reflexivity | apply ord_lt_le, HN]|].
      rewrite wm_oexp. eapply ord_le_trans; [|apply wm_ge_exp; auto].
      apply oexp_mono. unfold E. rewrite !oadd_eq. rewrite <- !naddOrd_assoc.
      apply naddOrd_monotone; [reflexivity|]. apply naddOrd_le2.
    + rewrite HW0, wm_wm. apply wm_mono; [|reflexivity].
      unfold E. apply oadd_mono; [reflexivity | apply oadd_le1].
  - eapply ord_le_lt_trans; [|apply (Hup (S i)); lia]. cbn [sumO]. apply naddOrd_le1.
Qed.

(** ** The recursion steps on tree ordinals *)

Definition ones : vec := fun _ => oone.

Definition spec (L:nat) (x:CN) : vec := fun j => if j =? L then x else oone.

Lemma spec_pos L x : 0 < sz x -> forall j, 0 < sz (spec L x j).
Proof. intros Hx j. unfold spec. destruct (j =? L); auto using oone_pos. Qed.

Lemma spec_at L x : spec L x L = x.
Proof. unfold spec. rewrite Nat.eqb_refl. reflexivity. Qed.

Lemma spec_off L x j : j <> L -> spec L x j = oone.
Proof. intro H. unfold spec. rewrite (proj2 (Nat.eqb_neq j L) H). reflexivity. Qed.

Lemma spec_mono L x x' : x ⊴ x' -> forall j, spec L x j ⊴ spec L x' j.
Proof. intros H j. unfold spec. destruct (j =? L); [exact H | reflexivity]. Qed.

Lemma wm_lt_w (w w' y:CN) : w ◃ w' -> 0 < sz y -> wm w y ◃ wm w' y.
Proof.
  intros Hw Hy. apply ord_le_lt_trans with (sumO [sz (wm w y)]).
  { cbn [sumO]. rewrite naddOrd_zero_r. reflexivity. }
  apply absorb with (E := w); auto. repeat constructor. reflexivity.
Qed.

Lemma wm_lt_both (w w' y y':CN) : w ◃ w' -> y ⊴ y' -> 0 < sz y' -> wm w y ◃ wm w' y'.
Proof.
  intros Hw Hy Hy'. eapply ord_le_lt_trans; [apply wm_mono; [reflexivity | exact Hy]|].
  apply wm_lt_w; auto.
Qed.

(** [box] is monotone above a level [i0]: levels below [i0] do not enter. *)
Lemma box_mono_from i0 m n f f' g g' : (n < m)%nat ->
  (forall j, (i0 <= j)%nat -> (j <= m)%nat -> f' j ⊴ f j) ->
  (forall j, (i0 <= j)%nat -> (j <= n)%nat -> g' j ⊴ g j) ->
  forall i, (i0 <= i)%nat -> (i <= m)%nat -> box n f' g' i ⊴ box n f g i.
Proof.
  intros Hnm Hf Hg i Hi0 Hi. revert Hi0.
  apply (down_ind (fun i => (i0 <= i)%nat -> box n f' g' i ⊴ box n f g i) m); auto.
  intros j Hj IH Hj0. destruct (le_lt_dec j n).
  - rewrite (box_lo n f' g' j), (box_lo n f g j) by auto.
    apply wm_mono; [apply IH; lia|]. apply oadd_mono; [apply Hf | apply Hg]; lia.
  - rewrite (box_hi n f' g' j), (box_hi n f g j) by auto. apply Hf; lia.
Qed.

Lemma nadd3_le a b c d : (a ⊕ b) ⊕ c ≤ a ⊕ (b ⊕ (c ⊕ d)).
Proof.
  rewrite <- naddOrd_assoc. apply naddOrd_monotone; [reflexivity|].
  apply naddOrd_monotone; [reflexivity | apply naddOrd_le1].
Qed.

Lemma nadd4_le a b c d : ((a ⊕ b) ⊕ c) ⊕ d ≤ a ⊕ (b ⊕ (c ⊕ d)).
Proof.
  rewrite <- (naddOrd_assoc a b c), <- (naddOrd_assoc a (b ⊕ c) d), <- (naddOrd_assoc b c d).
  reflexivity.
Qed.

Lemma sum4_perm a b c d : ((c ⊕ d) ⊕ b) ⊕ a ≤ sumO [a; b; c; d].
Proof.
  cbn [sumO]. rewrite naddOrd_zero_r. rewrite (naddOrd_comm _ a).
  apply naddOrd_monotone; [reflexivity|]. rewrite (naddOrd_comm _ b). reflexivity.
Qed.

Lemma oadd3_le (a b c d:CN) : (a ⊕' b) ⊕' c ⊴ a ⊕' (b ⊕' (c ⊕' d)).
Proof. rewrite !oadd_eq. apply nadd3_le. Qed.

Lemma oadd4_le (a b c d:CN) : ((a ⊕' b) ⊕' c) ⊕' d ⊴ a ⊕' (b ⊕' (c ⊕' d)).
Proof. rewrite !oadd_eq. apply nadd4_le. Qed.

Lemma oadd_pos2 (x y:CN) : 0 < sz y -> 0 < sz (x ⊕' y).
Proof. intro H. eapply ord_lt_le_trans; [exact H | apply oadd_le2]. Qed.

Lemma oone_le_pos (y:CN) : 0 < sz y -> oone ⊴ y.
Proof. intro H. rewrite oone_eq. apply succ_least. exact H. Qed.

(** ** The step [R^O (Sup f) a b ⇒ b f (Rf f a b)]

    The redex: [R^O (Sup f)] has [F] at level [L] and reads
    [Sup f = box 1 ones Fv]; it is applied to [a] (level [k]) and [b]
    (level [k1+1]).  The contractum applies [b] to [f] (level 1) and to
    [Rf f a b] (level [k1]), where [Rf f] has [F' < F] at level [L].  The
    gap at level [L] becomes a power of ω at level [k1+1], which absorbs
    the second copies of [b] and [f]; [f] is paid for by [Sup f], which
    the redex reads at the same levels. *)

Lemma ROS_decrease (k k1:nat) (F F':CN) (A B Fv:vec) :
  (1 <= k1)%nat -> (k <= k1)%nat ->
  (forall j, 0 < sz (A j)) -> (forall j, 0 < sz (B j)) -> (forall j, 0 < sz (Fv j)) ->
  0 < sz F' -> F' ◃ F ->
  forall i, (i <= k1)%nat ->
    box k1 (box 1 B Fv) (box (S k1) (box k (box 1 (spec (S (S k1)) F') Fv) A) B) i
      ◃ box (S k1) (box k (box 1 (spec (S (S k1)) F) (box 1 ones Fv)) A) B i.
Proof.
  intros Hk1 Hk HA HB HFv HF' HFF.
  set (L := S (S k1)).
  set (Sv := box 1 ones Fv).
  set (P := box 1 (spec L F) Sv). set (P' := box 1 (spec L F') Fv).
  set (Q := box k P A). set (Q' := box k P' A).
  set (Lv := box (S k1) Q B). set (W := box (S k1) Q' B).
  set (X := box 1 B Fv). set (R := box k1 X W).
  assert (HF : 0 < sz F) by (eapply ord_lt_trans; eauto).
  assert (HPpos : forall j, 0 < sz (P j)) by (apply box_pos, spec_pos; auto).
  assert (HP'pos : forall j, 0 < sz (P' j)) by (apply box_pos, spec_pos; auto).
  assert (HQpos : forall j, 0 < sz (Q j)) by (apply box_pos; auto).
  assert (HQ'pos : forall j, 0 < sz (Q' j)) by (apply box_pos; auto).
  assert (HP'P : forall j, P' j ⊴ P j).
  { intro j. apply (box_mono (Nat.max j 2) 1); try lia.
    - intros; apply spec_mono, ord_lt_le, HFF.
    - intros j' Hj'. eapply ord_le_trans; [apply oadd_le2 | apply box_ge_sum; auto]. }
  assert (HQ'Q : forall j, Q' j ⊴ Q j) by (apply box_mono_all; [exact HP'P | reflexivity]).
  assert (HFvQ : forall j, (j <= 1)%nat -> Fv j ⊴ Q j).
  { intros j Hj. eapply ord_le_trans; [|apply box_ge_f].
    eapply ord_le_trans; [|apply box_ge_sum; auto].
    eapply ord_le_trans; [|apply oadd_le2].
    eapply ord_le_trans; [apply oadd_le2 | apply box_ge_sum; auto]. }
  assert (HLvL : Lv L = F).
  { unfold Lv. rewrite box_hi by lia. unfold Q. rewrite box_hi by lia.
    unfold P. rewrite box_hi by lia. apply spec_at. }
  assert (HWL : W L = F').
  { unfold W. rewrite box_hi by lia. unfold Q'. rewrite box_hi by lia.
    unfold P'. rewrite box_hi by lia. apply spec_at. }
  assert (Hup : forall i, (i <= S k1)%nat -> sumO [sz (R i); sz (W i); sz (X i)] < sz (Lv i)).
  { apply down_ind. intros i Hi IH.
    set (y := Q i ⊕' B i).
    assert (Hy : 0 < sz y) by (apply oadd_pos1; auto).
    assert (HLvi : Lv i = wm (Lv (S i)) y) by (unfold Lv; apply box_lo; auto).
    assert (HWi : W i = wm (W (S i)) (Q' i ⊕' B i)) by (unfold W; apply box_lo; auto).
    assert (HWy : Q' i ⊕' B i ⊴ y) by (apply oadd_mono; [apply HQ'Q | reflexivity]).
    assert (HBy : B i ⊴ y) by apply oadd_le2.
    rewrite HLvi.
    destruct (Nat.eq_dec i (S k1)) as [->|Hne].
    - assert (HR : R (S k1) = B (S k1)).
      { unfold R. rewrite box_hi by lia. unfold X. apply box_hi; lia. }
      assert (HX : X (S k1) = B (S k1)) by (unfold X; apply box_hi; lia).
      change (S (S k1)) with L. rewrite HLvL. rewrite HR, HX, HWi.
      change (S (S k1)) with L. rewrite HWL.
      apply absorb with (E := F'); auto.
      repeat constructor.
      + eapply ord_le_trans; [exact HBy | apply wm_ge].
      + apply wm_mono; [reflexivity | exact HWy].
      + eapply ord_le_trans; [exact HBy | apply wm_ge].
    - assert (Hik : (i <= k1)%nat) by lia.
      set (E := R (S i) ⊕' (W (S i) ⊕' X (S i))).
      assert (HE : E ◃ Lv (S i)).
      { unfold E. rewrite !oadd_eq. rewrite <- (naddOrd_zero_r (sz (X (S i)))). apply IH; lia. }
      assert (HRi : R i = wm (R (S i)) (X i ⊕' W i)) by (unfold R; apply box_lo; auto).
      apply ord_le_lt_trans with
        (sumO [sz (wm (R (S i)) (X i)); sz (wm (R (S i)) (W i)); sz (W i); sz (X i)]).
      { apply split_head. rewrite HRi, wm_add. reflexivity. }
      assert (HWE : W (S i) ⊴ E) by (unfold E; eapply ord_le_trans; [apply oadd_le1 | apply oadd_le2]).
      assert (HXE : X (S i) ⊴ E) by (unfold E; eapply ord_le_trans; [apply oadd_le2 | apply oadd_le2]).
      assert (HXbound : (X i ⊴ wm E y) /\ (wm (R (S i)) (X i) ⊴ wm E y)).
      { destruct (le_lt_dec i 1) as [Hi1|Hi1].
        - assert (HXi : X i = wm (X (S i)) (B i ⊕' Fv i)) by (unfold X; apply box_lo; auto).
          assert (HBF : B i ⊕' Fv i ⊴ y).
          { unfold y. rewrite !oadd_eq. rewrite naddOrd_comm.
            apply naddOrd_monotone; [apply HFvQ; auto | reflexivity]. }
          split.
          + rewrite HXi. apply wm_mono; auto.
          + rewrite HXi, wm_wm. apply wm_mono; auto.
            unfold E. apply oadd_mono; [reflexivity | apply oadd_le2].
        - assert (HXi : X i = B i) by (unfold X; apply box_hi; auto).
          rewrite HXi. split.
          + eapply ord_le_trans; [exact HBy | apply wm_ge].
          + apply wm_mono; auto. unfold E. apply oadd_le1. }
      apply absorb with (E := E); auto.
      repeat constructor.
      + apply HXbound.
      + rewrite HWi, wm_wm. apply wm_mono; auto.
        unfold E. apply oadd_mono; [reflexivity | apply oadd_le1].
      + rewrite HWi. apply wm_mono; auto.
      + apply HXbound. }
  intros i Hi. eapply ord_le_lt_trans; [apply le_sumO3 | apply Hup; lia].
Qed.

(** ** The step [Rf f a b n ⇒ R^O (f n) a b]

    The redex: [Rf f] has [F'] at level [L] and reads [f]; it is applied
    to [a], [b] and finally to the numeral [n] (level 0).  The contractum
    is [R^O (f n) a b], where [R^O (f n)] has [F < F'] and reads
    [f n = box 0 Fv Nv].  Above level 0 the contractum is below [Rf f a
    b] by the gap at [L]; at level 0 the extra factor [ω^(f₁)] in
    [(f n)₀] is absorbed by the power of ω the redex gains from [Rf f a
    b] at level 1. *)

Lemma RF_decrease (k k1:nat) (F F':CN) (A B Fv Nv:vec) :
  (1 <= k1)%nat -> (k <= k1)%nat ->
  (forall j, 0 < sz (A j)) -> (forall j, 0 < sz (B j)) -> (forall j, 0 < sz (Fv j)) ->
  (forall j, 0 < sz (Nv j)) ->
  0 < sz F -> F ◃ F' ->
  forall i, (i <= k1)%nat ->
    box (S k1) (box k (box 1 (spec (S (S k1)) F) (box 0 Fv Nv)) A) B i
      ◃ box 0 (box (S k1) (box k (box 1 (spec (S (S k1)) F') Fv) A) B) Nv i.
Proof.
  intros Hk1 Hk HA HB HFv HNv HF HFF.
  set (L := S (S k1)).
  set (Mv := box 0 Fv Nv).
  set (P := box 1 (spec L F) Mv). set (P' := box 1 (spec L F') Fv).
  set (Q := box k P A). set (Q' := box k P' A).
  set (R := box (S k1) Q B). set (W := box (S k1) Q' B).
  assert (HF' : 0 < sz F') by (eapply ord_lt_trans; eauto).
  assert (HMvpos : forall j, 0 < sz (Mv j)) by (apply box_pos; auto).
  assert (HPpos : forall j, 0 < sz (P j)) by (apply box_pos, spec_pos; auto).
  assert (HP'pos : forall j, 0 < sz (P' j)) by (apply box_pos, spec_pos; auto).
  assert (HQpos : forall j, 0 < sz (Q j)) by (apply box_pos; auto).
  assert (HQ'pos : forall j, 0 < sz (Q' j)) by (apply box_pos; auto).
  assert (HWpos : forall j, 0 < sz (W j)) by (apply box_pos; auto).
  assert (HMv1 : forall j, (1 <= j)%nat -> Mv j = Fv j) by (intros; unfold Mv; apply box_hi; lia).
  assert (HPP : forall j, (1 <= j)%nat -> P j ⊴ P' j).
  { intros j Hj. apply (box_mono_from 1 (Nat.max j 2) 1); try lia.
    - intros; apply spec_mono, ord_lt_le, HFF.
    - intros j' Hj1 Hj2. rewrite HMv1 by lia. reflexivity. }
  assert (HQQ : forall j, (1 <= j)%nat -> Q j ⊴ Q' j).
  { intros j Hj. apply (box_mono_from 1 (Nat.max j (S k)) k); try lia.
    - intros; apply HPP; lia.
    - intros; reflexivity. }
  assert (HRL : R L = F).
  { unfold R. rewrite box_hi by lia. unfold Q. rewrite box_hi by lia.
    unfold P. rewrite box_hi by lia. apply spec_at. }
  assert (HWL : W L = F').
  { unfold W. rewrite box_hi by lia. unfold Q'. rewrite box_hi by lia.
    unfold P'. rewrite box_hi by lia. apply spec_at. }
  (* Above level 0, the contractum is below [Rf f a b]. *)
  assert (HC : forall i, (i <= L)%nat -> (1 <= i)%nat -> R i ◃ W i).
  { apply (down_ind (fun i => (1 <= i)%nat -> R i ◃ W i) L).
    intros i Hi IH H1i. destruct (Nat.eq_dec i L) as [->|Hne].
    - rewrite HRL, HWL. exact HFF.
    - unfold R, W. rewrite (box_lo (S k1) Q B i), (box_lo (S k1) Q' B i) by (unfold L in *; lia).
      apply wm_lt_both.
      + apply (IH (S i)); unfold L in *; lia.
      + apply oadd_mono; [apply HQQ; auto | reflexivity].
      + apply oadd_pos1; auto. }
  (* Level 1, with room for the exponents that level 0 needs. *)
  assert (H1 : sumO [sz (R 1%nat); sz (Q 1%nat); sz (P 1%nat); sz (Fv 1%nat)] < sz (W 1%nat)).
  { set (y := Q' 1%nat ⊕' B 1%nat).
    assert (Hy : 0 < sz y) by (apply oadd_pos1; auto).
    assert (HW1 : W 1%nat = wm (W 2%nat) y) by (unfold W; apply box_lo; lia).
    assert (HR1 : R 1%nat = wm (R 2%nat) (Q 1%nat ⊕' B 1%nat)) by (unfold R; apply box_lo; lia).
    assert (HQy : Q 1%nat ⊴ wm (R 2%nat) y).
    { eapply ord_le_trans; [apply HQQ; lia|].
      eapply ord_le_trans; [apply oadd_le1 | apply wm_ge]. }
    rewrite HW1. apply absorb with (E := R 2%nat); auto.
    - apply HC; unfold L; lia.
    - repeat constructor.
      + rewrite HR1. apply wm_mono; [reflexivity|]. apply oadd_mono; [apply HQQ; lia | reflexivity].
      + exact HQy.
      + eapply ord_le_trans; [apply box_ge_f | exact HQy].
      + eapply ord_le_trans; [|apply wm_ge].
        eapply ord_le_trans; [|apply oadd_le1].
        eapply ord_le_trans; [|apply (box_ge_f k P' A 1%nat)].
        eapply ord_le_trans; [apply oadd_le2 | apply box_ge_sum; lia]. }
  (* Level 0. *)
  assert (H0 : R 0%nat ◃ box 0 W Nv 0%nat).
  { rewrite (box_lo 0 W Nv 0%nat), (box_hi 0 W Nv 1%nat) by lia.
    set (y0 := W 0%nat ⊕' Nv 0%nat).
    assert (Hy0 : 0 < sz y0) by (apply oadd_pos1; auto).
    set (E0 := R 1%nat ⊕' (Q 1%nat ⊕' (P 1%nat ⊕' Fv 1%nat))).
    assert (HE0 : E0 ◃ W 1%nat).
    { unfold E0. rewrite !oadd_eq. rewrite <- (naddOrd_zero_r (sz (Fv 1%nat))). exact H1. }
    assert (HR0 : R 0%nat = wm (R 1%nat) (Q 0%nat ⊕' B 0%nat)) by (unfold R; apply box_lo; lia).
    assert (HQ0 : Q 0%nat = wm (Q 1%nat) (P 0%nat ⊕' A 0%nat)) by (unfold Q; apply box_lo; lia).
    assert (HP0 : P 0%nat = wm (P 1%nat) (oone ⊕' Mv 0%nat)).
    { unfold P. rewrite box_lo by lia. rewrite (spec_off L F 0%nat) by (unfold L; lia). reflexivity. }
    assert (HMv0 : Mv 0%nat = wm (Fv 1%nat) (Fv 0%nat ⊕' Nv 0%nat)).
    { unfold Mv. rewrite box_lo by lia. rewrite box_hi by lia. reflexivity. }
    set (RQ := R 1%nat ⊕' Q 1%nat). set (RQP := RQ ⊕' P 1%nat).
    assert (E1 : sz (R 0%nat) ≈ sz (wm (R 1%nat) (Q 0%nat)) ⊕ sz (wm (R 1%nat) (B 0%nat)))
      by (rewrite HR0; apply wm_add).
    assert (E2 : sz (wm (R 1%nat) (Q 0%nat)) ≈ sz (wm RQ (P 0%nat)) ⊕ sz (wm RQ (A 0%nat)))
      by (rewrite HQ0, wm_wm; apply wm_add).
    assert (E3 : sz (wm RQ (P 0%nat)) ≈ sz (wm RQP oone) ⊕ sz (wm RQP (Mv 0%nat)))
      by (rewrite HP0, wm_wm; apply wm_add).
    assert (E4 : sz (wm RQP (Mv 0%nat)) ≈ sz (wm (RQP ⊕' Fv 1%nat) (Fv 0%nat ⊕' Nv 0%nat)))
      by (rewrite HMv0; apply wm_wm).
    apply ord_le_lt_trans with
      (sumO [sz (wm (R 1%nat) (B 0%nat)); sz (wm RQ (A 0%nat)); sz (wm RQP oone);
             sz (wm (RQP ⊕' Fv 1%nat) (Fv 0%nat ⊕' Nv 0%nat))]).
    { rewrite E1, E2, E3, E4. apply sum4_perm. }
    assert (HQ'W : Q' 0%nat ⊴ W 0%nat) by apply box_ge_f.
    assert (HWy : W 0%nat ⊴ y0) by apply oadd_le1.
    apply absorb with (E := E0); auto.
    repeat constructor.
    - apply wm_mono; [apply oadd_le1|].
      eapply ord_le_trans; [|exact HWy].
      unfold W. rewrite box_lo by lia. eapply ord_le_trans; [apply oadd_le2 | apply wm_ge].
    - apply wm_mono.
      + unfold E0, RQ. apply oadd_mono; [reflexivity | apply oadd_le1].
      + eapply ord_le_trans; [|exact HWy]. eapply ord_le_trans; [|exact HQ'W].
        eapply ord_le_trans; [apply oadd_le2 | apply box_ge_sum; lia].
    - apply wm_mono.
      + unfold RQP, RQ, E0. eapply ord_le_trans; [apply (oadd3_le _ _ _ (Fv 1%nat)) | reflexivity].
      + apply oone_le_pos; auto.
    - apply wm_mono.
      + unfold RQP, RQ, E0. apply oadd4_le.
      + unfold y0. apply oadd_mono; [|reflexivity].
        eapply ord_le_trans; [|exact HQ'W].
        eapply ord_le_trans; [|apply (box_ge_f k P' A 0%nat)].
        eapply ord_le_trans; [apply oadd_le2 | apply box_ge_sum; lia]. }
  intros i Hi. destruct i as [|i].
  - exact H0.
  - rewrite (box_hi 0 W Nv (S i)) by lia. apply HC; unfold L; lia.
Qed.

End howard_vectors.
