From Stdlib Require Import Arith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
Import ListNotations.

From Ordinal Require Import Defs.
From Ordinal Require Import Operators.
From Ordinal Require Import Arith.
From Ordinal Require Import NaturalArith.
From Ordinal Require Import Analysis.SystemTCL.

(** * The two recursion steps of T_O decrease Howard's vectors

    Milestone 3a of [HowardPlan.md] proposes an ordinal assignment for
    T_O ([SystemTO]) that extends Howard's assignment for T
    ([SystemTCL]).  Two of its steps have no counterpart in T:

    - [R^O (Sup f) a b ⇒ b f (Rf f a b)], and
    - [Rf f a b n ⇒ R^O (f n) a b].

    In the assignment, [O] has level 1, [C] has level [k], [N → C] has
    level [k1 = max 1 k], and the recursors' types have the top level
    [L = k1 + 2].  The applied recursors [R^O t] and [Rf f] carry a
    specialized value at level [L] ([spec]) and read their argument at
    levels 0 and 1 ([box 1]).  The specialized values are collapsed
    ordinals [F(Sup f) > F'(f) > F(f n)], whose comparison is the
    business of the collapsing function; here they are arbitrary
    ordinals with that order.

    This file proves that both steps decrease the vectors at every level
    up to [k1], strictly, given only that order ([ROS_decrease],
    [RF_decrease]).  The proofs use only the laws of [wm w y = ω^w ⊗ y]
    and [box] from [SystemTCL]; they hold verbatim for the base [Ω^w]
    of the planned assignment, which satisfies the same laws. *)

Open Scope ord_scope.

(** ** Preliminaries *)

Definition spec (L:nat) (x:ON) : vec := fun j => if j =? L then x else oone.

Lemma spec_pos L x : 0 < sz x -> forall j, 0 < sz (spec L x j).
Proof. intros Hx j. unfold spec. destruct (j =? L); auto using oone_pos. Qed.

Lemma spec_at L x : spec L x L = x.
Proof. unfold spec. rewrite Nat.eqb_refl. reflexivity. Qed.

Lemma spec_off L x j : j <> L -> spec L x j = oone.
Proof. intro H. unfold spec. rewrite (proj2 (Nat.eqb_neq j L) H). reflexivity. Qed.

Lemma spec_mono L x x' : x ⊴ x' -> forall j, spec L x j ⊴ spec L x' j.
Proof. intros H j. unfold spec. destruct (j =? L); [exact H | reflexivity]. Qed.

Lemma wm_lt_w (w w' y:ON) : w ◃ w' -> 0 < sz y -> wm w y ◃ wm w' y.
Proof.
  intros Hw Hy. apply ord_le_lt_trans with (sumO [sz (wm w y)]).
  { cbn [sumO]. rewrite naddOrd_zero_r. reflexivity. }
  apply absorb with (E := w); auto. repeat constructor. reflexivity.
Qed.

Lemma wm_lt_both (w w' y y':ON) : w ◃ w' -> y ⊴ y' -> 0 < sz y' -> wm w y ◃ wm w' y'.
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

Lemma oadd3_le (a b c d:ON) : (a ⊕' b) ⊕' c ⊴ a ⊕' (b ⊕' (c ⊕' d)).
Proof. rewrite !oadd_eq. apply nadd3_le. Qed.

Lemma oadd4_le (a b c d:ON) : ((a ⊕' b) ⊕' c) ⊕' d ⊴ a ⊕' (b ⊕' (c ⊕' d)).
Proof. rewrite !oadd_eq. apply nadd4_le. Qed.

Lemma oadd_pos2 (x y:ON) : 0 < sz y -> 0 < sz (x ⊕' y).
Proof. intro H. eapply ord_lt_le_trans; [exact H | apply oadd_le2]. Qed.

Lemma oone_le_pos (y:ON) : 0 < sz y -> oone ⊴ y.
Proof. intro H. rewrite oone_eq. apply succ_least. exact H. Qed.

(** ** The step [R^O (Sup f) a b ⇒ b f (Rf f a b)]

    The redex: [R^O (Sup f)] has [F] at level [L] and reads
    [Sup f = box 1 ones Fv]; it is applied to [a] (level [k]) and [b]
    (level [k1+1]).  The contractum applies [b] to [f] (level 1) and to
    [Rf f a b] (level [k1]), where [Rf f] has [F' < F] at level [L].  The
    gap at level [L] becomes a power of ω at level [k1+1], which absorbs
    the second copies of [b] and [f]; [f] is paid for by [Sup f], which
    the redex reads at the same levels. *)

Lemma ROS_decrease (k k1:nat) (F F':ON) (A B Fv:vec) :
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

Lemma RF_decrease (k k1:nat) (F F':ON) (A B Fv Nv:vec) :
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
