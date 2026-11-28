From Stdlib Require Import Arith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
Import ListNotations.

From Ordinal Require Import Analysis.SystemTO.
From Ordinal Require Import Analysis.SystemTOTerms.
From Ordinal Require Import Analysis.HAO.

(** * Derived rules of [HAO]

    Equality reasoning (symmetry, transitivity, congruence) by Leibniz's
    rule, conversion chains, variants of the quantifier rules that take the
    instantiated formula as an equation, and the case distinction
    [k = 0 ∨ ∃j k = S j]. *)

Lemma tsub_inst1_shift r M : tsubst (inst1 r) (tsubst shift_sub M) = M.
Proof. unfold tsubst. rewrite tsub_comp. apply tsub_id. Qed.

Lemma wsort_shift Δ s t T : wsort Δ t T -> wsort (scons s Δ) (tsubst shift_sub t) T.
Proof. intro H. apply (wsort_subst Δ); [ apply ssub_shift | exact H ]. Qed.

Section derived.
  Variable Δ : nat -> sort.

  Lemma h_allE Γ s A t F : wsort Δ t s -> prov Δ Γ (All s A) -> sub1 A t = F -> prov Δ Γ F.
  Proof. intros Ht H <-. eapply p_allE; eauto. Qed.

  Lemma h_exI Γ s A t : wsort Δ t s -> wf (scons s Δ) A -> prov Δ Γ (sub1 A t) -> prov Δ Γ (Ex s A).
  Proof. apply p_exI. Qed.

  Lemma h_leib Γ A s t F G : wf (scons sN Δ) A -> prov Δ Γ (Eq s t) -> sub1 A s = F -> sub1 A t = G ->
    prov Δ Γ F -> prov Δ Γ G.
  Proof. intros HA H1 <- <- H2. eapply p_leib; eauto. Qed.

  Lemma h_sym Γ s t : wsort Δ s sN -> prov Δ Γ (Eq s t) -> prov Δ Γ (Eq t s).
  Proof.
    intros Hs H.
    apply (h_leib Γ (Eq (tv 0) (tsubst shift_sub s)) s t (Eq s s) (Eq t s)).
    - split; [ apply ws_v'; reflexivity | apply wsort_shift, Hs ].
    - exact H.
    - unfold sub1. simpl. rewrite tsub_inst1_shift. reflexivity.
    - unfold sub1. simpl. rewrite tsub_inst1_shift. reflexivity.
    - apply p_refl, Hs.
  Qed.

  Lemma h_trans Γ s t r : wsort Δ s sN -> prov Δ Γ (Eq s t) -> prov Δ Γ (Eq t r) -> prov Δ Γ (Eq s r).
  Proof.
    intros Hs H1 H2.
    apply (h_leib Γ (Eq (tsubst shift_sub s) (tv 0)) t r (Eq s t) (Eq s r)).
    - split; [ apply wsort_shift, Hs | apply ws_v'; reflexivity ].
    - exact H2.
    - unfold sub1. simpl. rewrite tsub_inst1_shift. reflexivity.
    - unfold sub1. simpl. rewrite tsub_inst1_shift. reflexivity.
    - exact H1.
  Qed.

  (** Congruence: [K] has a hole at variable [0]. *)
  Lemma h_congr Γ K s t : wsort (scons sN Δ) K sN -> wsort Δ s sN ->
    prov Δ Γ (Eq s t) -> prov Δ Γ (Eq (tsubst (inst1 s) K) (tsubst (inst1 t) K)).
  Proof.
    intros HK Hs H.
    assert (HKs : wsort Δ (tsubst (inst1 s) K) sN) by (eapply wsort_subst; [ apply ssub_inst1, Hs | exact HK ]).
    apply (h_leib Γ (Eq (tsubst shift_sub (tsubst (inst1 s) K)) K) s t
             (Eq (tsubst (inst1 s) K) (tsubst (inst1 s) K)) (Eq (tsubst (inst1 s) K) (tsubst (inst1 t) K))).
    - split; [ apply wsort_shift, HKs | exact HK ].
    - exact H.
    - unfold sub1. simpl. rewrite tsub_inst1_shift. reflexivity.
    - unfold sub1. simpl. rewrite tsub_inst1_shift. reflexivity.
    - apply p_refl, HKs.
  Qed.

  Lemma h_conv Γ s t : wsort Δ s sN -> wsort Δ t sN -> ostar s t -> prov Δ Γ (Eq s t).
  Proof. apply p_oconv. Qed.
End derived.

(** [∀x (x = 0 ∨ ∃j x = S j)], by induction. *)
Definition casesF : form := Or (Eq (tv 0) tz) (Ex sN (Eq (tv 1) (ts (tv 0)))).

Lemma wf_casesF Δ : wf (scons sN Δ) casesF.
Proof.
  unfold casesF. simpl. split; split.
  - apply ws_v'; reflexivity.
  - constructor.
  - apply ws_v'; reflexivity.
  - econstructor; [ constructor | apply ws_v'; reflexivity ].
Qed.

Lemma h_cases_all Δ Γ : prov Δ Γ (All sN casesF).
Proof.
  apply p_ind; [ apply wf_casesF | | ].
  - unfold casesF, sub1. simpl. apply p_orI1.
    + simpl. split; [ constructor | econstructor; [ constructor | apply ws_v'; reflexivity ] ].
    + apply p_refl. constructor.
  - unfold casesF. simpl. apply p_orI2.
    + split; [ econstructor; [ constructor | apply ws_v'; reflexivity ] | constructor ].
    + apply (h_exI _ _ sN _ (tv 0)); [ apply ws_v'; reflexivity | | ].
      * split; econstructor; try constructor; apply ws_v'; reflexivity.
      * unfold sub1. simpl. apply p_refl. econstructor; [ constructor | apply ws_v'; reflexivity ].
Qed.

Lemma h_cases Δ Γ k : wsort Δ k sN -> prov Δ Γ (Or (Eq k tz) (Ex sN (Eq (tsubst shift_sub k) (ts (tv 0))))).
Proof.
  intro Hk. apply (h_allE Δ Γ sN casesF k); [ exact Hk | apply h_cases_all | ].
  reflexivity.
Qed.
