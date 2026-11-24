From Stdlib Require Import Arith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
Import ListNotations.

(** * Heyting arithmetic with abstract constructive ordinals

    The theory of Howard's "A system of abstract constructive ordinals"
    (JSL 37, 1972), in three sorts: numbers [N], tree ordinals [O], and
    sequences of trees [F = N → O].  The terms of sort [O] are [0_O],
    [sup f] and [f·n]; the only atoms are equations between numbers.
    Besides the axioms of Heyting arithmetic the theory has

    - induction on trees ([p_indO]): from [A(0_O)] and
      [∀n A(f·n) → A(sup f)] infer [∀x^O A(x)], and
    - countable choice of trees ([p_ac]):
      [∀n ∃y^O A(n,y) → ∃f^F ∀n A(n, f·n)].

    Choice is how the theory forms new sequences, so that [sup] can be
    applied to them; there are no other terms of sort [F].  This is the
    intuitionistic theory of one inductive definition, [ID₁ⁱ(O)], in its
    abstract form ([HowardPlan.md], milestone 4); the version over the
    natural numbers, with Kleene's [𝒪], is a recorded follow-up.

    Variables are de Bruijn indices shared by the three sorts; a sort
    context [Δ] gives their sorts.  The rules carry the sorting side
    conditions that keep every derivable formula well-sorted
    ([prov_wf]). *)

(** ** Syntax *)

Inductive sort : Set := sN | sO | sF.

Inductive tm : Set :=
| tv : nat -> tm
| tz : tm
| ts : tm -> tm
| tplus : tm -> tm -> tm
| tmult : tm -> tm -> tm
| tzO : tm                     (* [0_O] *)
| tsup : tm -> tm              (* [sup f], [f] of sort [F] *)
| tfap : tm -> tm -> tm.       (* [f·n] *)

Inductive form : Set :=
| Eq : tm -> tm -> form
| Bot : form
| And : form -> form -> form
| Or : form -> form -> form
| Imp : form -> form -> form
| All : sort -> form -> form
| Ex : sort -> form -> form.

Definition Neg (A:form) : form := Imp A Bot.

(** ** Sorting *)

Definition scons (s:sort) (Δ:nat -> sort) : nat -> sort :=
  fun i => match i with O => s | S i => Δ i end.

Inductive wsort (Δ:nat -> sort) : tm -> sort -> Prop :=
| ws_v i : wsort Δ (tv i) (Δ i)
| ws_z : wsort Δ tz sN
| ws_s t : wsort Δ t sN -> wsort Δ (ts t) sN
| ws_plus s t : wsort Δ s sN -> wsort Δ t sN -> wsort Δ (tplus s t) sN
| ws_mult s t : wsort Δ s sN -> wsort Δ t sN -> wsort Δ (tmult s t) sN
| ws_zO : wsort Δ tzO sO
| ws_sup f : wsort Δ f sF -> wsort Δ (tsup f) sO
| ws_fap f n : wsort Δ f sF -> wsort Δ n sN -> wsort Δ (tfap f n) sO.

Lemma ws_v' Δ i s : Δ i = s -> wsort Δ (tv i) s.
Proof. intros <-. apply ws_v. Qed.

Fixpoint wf (Δ:nat -> sort) (A:form) : Prop :=
  match A with
  | Eq s t => wsort Δ s sN /\ wsort Δ t sN
  | Bot => True
  | And A B | Or A B | Imp A B => wf Δ A /\ wf Δ B
  | All s A | Ex s A => wf (scons s Δ) A
  end.

(** ** Substitution *)

Fixpoint tsubst (σ:nat -> tm) (t:tm) : tm :=
  match t with
  | tv i => σ i
  | tz => tz
  | ts t => ts (tsubst σ t)
  | tplus s t => tplus (tsubst σ s) (tsubst σ t)
  | tmult s t => tmult (tsubst σ s) (tsubst σ t)
  | tzO => tzO
  | tsup f => tsup (tsubst σ f)
  | tfap f n => tfap (tsubst σ f) (tsubst σ n)
  end.

Definition shift_sub : nat -> tm := fun i => tv (S i).

Definition up (σ:nat -> tm) : nat -> tm :=
  fun i => match i with O => tv 0 | S i => tsubst shift_sub (σ i) end.

Fixpoint fsubst (σ:nat -> tm) (A:form) : form :=
  match A with
  | Eq s t => Eq (tsubst σ s) (tsubst σ t)
  | Bot => Bot
  | And A B => And (fsubst σ A) (fsubst σ B)
  | Or A B => Or (fsubst σ A) (fsubst σ B)
  | Imp A B => Imp (fsubst σ A) (fsubst σ B)
  | All s A => All s (fsubst (up σ) A)
  | Ex s A => Ex s (fsubst (up σ) A)
  end.

Definition fshift (A:form) : form := fsubst shift_sub A.

Definition inst1 (t:tm) : nat -> tm :=
  fun i => match i with O => t | S i => tv i end.

Definition sub1 (A:form) (t:tm) : form := fsubst (inst1 t) A.

Definition suc_sub : nat -> tm :=
  fun i => match i with O => ts (tv 0) | S i => tv (S i) end.

(** For tree induction: variable [0] (the tree) becomes [sup (tv 0)]
    under a new sequence variable, or [(tv 1)·(tv 0)] under a new number
    variable inside a new sequence variable. *)
Definition sup_sub : nat -> tm :=
  fun i => match i with O => tsup (tv 0) | S i => tv (S i) end.

Definition fap_sub : nat -> tm :=
  fun i => match i with O => tfap (tv 1) (tv 0) | S i => tv (S (S i)) end.

(** For choice: under [∃f ∀n], the tree variable becomes [f·n]; the body
    [A] has [0] for the tree and [1] for the number. *)
Definition ac_sub : nat -> tm :=
  fun i => match i with O => tfap (tv 1) (tv 0) | 1 => tv 0 | S (S i) => tv (S (S i)) end.

Lemma tsubst_ext σ τ t : (forall i, σ i = τ i) -> tsubst σ t = tsubst τ t.
Proof. intro H. induction t; simpl; f_equal; auto. Qed.

Lemma up_ext σ τ : (forall i, σ i = τ i) -> forall i, up σ i = up τ i.
Proof. intros H [|i]; simpl; auto. rewrite H. reflexivity. Qed.

Lemma fsubst_ext A : forall σ τ, (forall i, σ i = τ i) -> fsubst σ A = fsubst τ A.
Proof. induction A; intros σ τ H; simpl; f_equal; auto using tsubst_ext, up_ext. Qed.

Lemma tsubst_comp σ τ t : tsubst σ (tsubst τ t) = tsubst (fun i => tsubst σ (τ i)) t.
Proof. induction t; simpl; f_equal; auto. Qed.

Lemma tsubst_id t : tsubst tv t = t.
Proof. induction t; simpl; f_equal; auto. Qed.

Lemma up_comp σ τ i : tsubst (up σ) (up τ i) = up (fun j => tsubst σ (τ j)) i.
Proof.
  destruct i; simpl; auto.
  rewrite !tsubst_comp. apply tsubst_ext. intro j. reflexivity.
Qed.

Lemma fsubst_comp A : forall σ τ, fsubst σ (fsubst τ A) = fsubst (fun i => tsubst σ (τ i)) A.
Proof.
  induction A; intros σ τ; simpl; f_equal; auto using tsubst_comp;
    rewrite IHA; apply fsubst_ext; apply up_comp.
Qed.

Lemma fsubst_id A : forall σ, (forall i, σ i = tv i) -> fsubst σ A = A.
Proof.
  induction A; intros σ H; simpl; f_equal; auto;
    try (rewrite (tsubst_ext _ tv), tsubst_id; auto);
    apply IHA; intros [|i]; simpl; auto; rewrite H; reflexivity.
Qed.

(** Substitutions that respect sorts. *)
Definition ssub (Δ Δ':nat -> sort) (σ:nat -> tm) : Prop := forall i, wsort Δ' (σ i) (Δ i).

Lemma wsort_subst Δ Δ' σ t s : ssub Δ Δ' σ -> wsort Δ t s -> wsort Δ' (tsubst σ t) s.
Proof. intros Hσ H. induction H; simpl; try constructor; auto. Qed.

Lemma ssub_up Δ Δ' σ s : ssub Δ Δ' σ -> ssub (scons s Δ) (scons s Δ') (up σ).
Proof.
  intros Hσ [|i]; simpl; [ (apply ws_v'; reflexivity) | ].
  apply (wsort_subst Δ' (scons s Δ')); [ intro j; (apply ws_v'; reflexivity) | apply Hσ ].
Qed.

Lemma wf_subst A : forall Δ Δ' σ, ssub Δ Δ' σ -> wf Δ A -> wf Δ' (fsubst σ A).
Proof.
  induction A; intros Δ Δ' σ Hσ H; simpl in *; try tauto.
  - destruct H; split; eapply wsort_subst; eauto.
  - destruct H; split; eauto.
  - destruct H; split; eauto.
  - destruct H; split; eauto.
  - eapply IHA; [ apply ssub_up; eauto | exact H ].
  - eapply IHA; [ apply ssub_up; eauto | exact H ].
Qed.

Lemma ssub_shift Δ s : ssub Δ (scons s Δ) shift_sub.
Proof. intro i. (apply ws_v'; reflexivity). Qed.

Lemma ssub_inst1 Δ s t : wsort Δ t s -> ssub (scons s Δ) Δ (inst1 t).
Proof. intros H [|i]; simpl; auto. (apply ws_v'; reflexivity). Qed.

Lemma wf_shift Δ s A : wf Δ A -> wf (scons s Δ) (fshift A).
Proof. apply wf_subst, ssub_shift. Qed.

Lemma wf_sub1 Δ s A t : wsort Δ t s -> wf (scons s Δ) A -> wf Δ (sub1 A t).
Proof. intros. eapply wf_subst; [ apply ssub_inst1 | ]; eauto. Qed.

(** ** Natural deduction

    [prov Δ Γ A]: [A] is provable from the hypotheses [Γ], whose free
    variables have the sorts [Δ]. *)

Inductive prov (Δ:nat -> sort) : list form -> form -> Prop :=
| p_hyp Γ A : In A Γ -> prov Δ Γ A
| p_botE Γ A : wf Δ A -> prov Δ Γ Bot -> prov Δ Γ A
| p_andI Γ A B : prov Δ Γ A -> prov Δ Γ B -> prov Δ Γ (And A B)
| p_andE1 Γ A B : prov Δ Γ (And A B) -> prov Δ Γ A
| p_andE2 Γ A B : prov Δ Γ (And A B) -> prov Δ Γ B
| p_orI1 Γ A B : wf Δ B -> prov Δ Γ A -> prov Δ Γ (Or A B)
| p_orI2 Γ A B : wf Δ A -> prov Δ Γ B -> prov Δ Γ (Or A B)
| p_orE Γ A B C : prov Δ Γ (Or A B) -> prov Δ (A :: Γ) C -> prov Δ (B :: Γ) C -> prov Δ Γ C
| p_impI Γ A B : wf Δ A -> prov Δ (A :: Γ) B -> prov Δ Γ (Imp A B)
| p_impE Γ A B : prov Δ Γ (Imp A B) -> prov Δ Γ A -> prov Δ Γ B
| p_allI Γ s A : prov (scons s Δ) (map fshift Γ) A -> prov Δ Γ (All s A)
| p_allE Γ s A t : wsort Δ t s -> prov Δ Γ (All s A) -> prov Δ Γ (sub1 A t)
| p_exI Γ s A t : wsort Δ t s -> wf (scons s Δ) A -> prov Δ Γ (sub1 A t) -> prov Δ Γ (Ex s A)
| p_exE Γ s A B : prov Δ Γ (Ex s A) -> prov (scons s Δ) (A :: map fshift Γ) (fshift B) -> prov Δ Γ B
| p_refl Γ t : wsort Δ t sN -> prov Δ Γ (Eq t t)
| p_leib Γ A s t : wf (scons sN Δ) A -> prov Δ Γ (Eq s t) -> prov Δ Γ (sub1 A s) -> prov Δ Γ (sub1 A t)
| p_succ_ne Γ t : wsort Δ t sN -> prov Δ Γ (Neg (Eq (ts t) tz))
| p_succ_inj Γ s t : prov Δ Γ (Eq (ts s) (ts t)) -> prov Δ Γ (Eq s t)
| p_plus0 Γ t : wsort Δ t sN -> prov Δ Γ (Eq (tplus t tz) t)
| p_plusS Γ s t : wsort Δ s sN -> wsort Δ t sN -> prov Δ Γ (Eq (tplus s (ts t)) (ts (tplus s t)))
| p_mult0 Γ t : wsort Δ t sN -> prov Δ Γ (Eq (tmult t tz) tz)
| p_multS Γ s t : wsort Δ s sN -> wsort Δ t sN -> prov Δ Γ (Eq (tmult s (ts t)) (tplus (tmult s t) s))
| p_ind Γ A : wf (scons sN Δ) A ->
    prov Δ [] (sub1 A tz) -> prov (scons sN Δ) [A] (fsubst suc_sub A) -> prov Δ Γ (All sN A)
| p_indO Γ A : wf (scons sO Δ) A -> prov Δ [] (sub1 A tzO) ->
    prov (scons sF Δ) [All sN (fsubst fap_sub A)] (fsubst sup_sub A) -> prov Δ Γ (All sO A)
| p_ac Γ A : wf (scons sO (scons sN Δ)) A ->
    prov Δ Γ (Imp (All sN (Ex sO A)) (Ex sF (All sN (fsubst ac_sub A)))).

Abbreviation HAO := prov.

Lemma prov_weaken Δ Γ A : prov Δ Γ A -> forall Γ', incl Γ Γ' -> prov Δ Γ' A.
Proof.
  induction 1; intros Γ' Hi.
  - apply p_hyp. auto.
  - apply p_botE; auto.
  - apply p_andI; auto.
  - eapply p_andE1; eauto.
  - eapply p_andE2; eauto.
  - apply p_orI1; auto.
  - apply p_orI2; auto.
  - apply p_orE with A B; auto using incl_cons, in_eq, incl_tl.
  - apply p_impI; auto using incl_cons, in_eq, incl_tl.
  - eapply p_impE; eauto.
  - apply p_allI. auto using incl_map.
  - eapply p_allE; eauto.
  - eapply p_exI; eauto.
  - apply p_exE with s A; auto. apply IHprov2. apply incl_cons; [apply in_eq|].
    apply incl_tl, incl_map, Hi.
  - apply p_refl; auto.
  - eapply p_leib; eauto.
  - apply p_succ_ne; auto.
  - apply p_succ_inj. auto.
  - apply p_plus0; auto.
  - apply p_plusS; auto.
  - apply p_mult0; auto.
  - apply p_multS; auto.
  - apply p_ind; auto.
  - apply p_indO; auto.
  - apply p_ac; auto.
Qed.

(** ** Derivable formulas are well-sorted *)

Lemma wf_fap Δ A : wf (scons sO Δ) A -> wf (scons sN (scons sF Δ)) (fsubst fap_sub A).
Proof.
  apply wf_subst. intros [|i]; simpl.
  - constructor; (apply ws_v'; reflexivity).
  - (apply ws_v'; reflexivity).
Qed.

Lemma wf_sup Δ A : wf (scons sO Δ) A -> wf (scons sF Δ) (fsubst sup_sub A).
Proof.
  apply wf_subst. intros [|i]; simpl.
  - constructor; (apply ws_v'; reflexivity).
  - (apply ws_v'; reflexivity).
Qed.

Lemma wf_ac Δ A : wf (scons sO (scons sN Δ)) A -> wf (scons sN (scons sF Δ)) (fsubst ac_sub A).
Proof.
  apply wf_subst. intros [|[|i]]; simpl.
  - constructor; (apply ws_v'; reflexivity).
  - (apply ws_v'; reflexivity).
  - (apply ws_v'; reflexivity).
Qed.

Lemma wf_suc Δ A : wf (scons sN Δ) A -> wf (scons sN Δ) (fsubst suc_sub A).
Proof.
  apply wf_subst. intros [|i]; simpl.
  - constructor; (apply ws_v'; reflexivity).
  - (apply ws_v'; reflexivity).
Qed.

(** Renamings: sorting is invariant under a sort-preserving renaming,
    in both directions. *)
Definition ren (r:nat -> nat) : nat -> tm := fun i => tv (r i).

Definition rup (r:nat -> nat) : nat -> nat := fun i => match i with O => O | S i => S (r i) end.

Lemma up_ren r i : up (ren r) i = ren (rup r) i.
Proof. destruct i; reflexivity. Qed.

Lemma wsort_ren Δ Δ' r t s : (forall i, Δ' (r i) = Δ i) ->
  (wsort Δ' (tsubst (ren r) t) s <-> wsort Δ t s).
Proof.
  intro Hr. revert s. induction t; intro s0; simpl; split; intro H;
    try (inversion H; subst; constructor; firstorder; fail).
  - inversion H; subst. rewrite Hr. constructor.
  - inversion H; subst. rewrite <- Hr. constructor.
Qed.

Lemma wf_ren A : forall Δ Δ' r, (forall i, Δ' (r i) = Δ i) -> (wf Δ' (fsubst (ren r) A) <-> wf Δ A).
Proof.
  induction A; intros Δ Δ' r Hr; simpl.
  - rewrite !(wsort_ren Δ Δ' r) by exact Hr. tauto.
  - tauto.
  - rewrite (IHA1 Δ Δ' r Hr), (IHA2 Δ Δ' r Hr). tauto.
  - rewrite (IHA1 Δ Δ' r Hr), (IHA2 Δ Δ' r Hr). tauto.
  - rewrite (IHA1 Δ Δ' r Hr), (IHA2 Δ Δ' r Hr). tauto.
  - rewrite (fsubst_ext A (up (ren r)) (ren (rup r)) (up_ren r)).
    apply IHA. intros [|i]; simpl; auto.
  - rewrite (fsubst_ext A (up (ren r)) (ren (rup r)) (up_ren r)).
    apply IHA. intros [|i]; simpl; auto.
Qed.

Lemma wf_unshift Δ s B : wf (scons s Δ) (fshift B) -> wf Δ B.
Proof. intro H. apply (wf_ren B Δ (scons s Δ) S); [ reflexivity | exact H ]. Qed.

Lemma Forall_wf_shift Δ s Γ : Forall (wf Δ) Γ -> Forall (wf (scons s Δ)) (map fshift Γ).
Proof. intro H. apply Forall_map. eapply Forall_impl; [ | exact H ]. intros; apply wf_shift; auto. Qed.

(** If the hypotheses are well-sorted, so is the conclusion. *)
Theorem prov_wf Δ Γ A : prov Δ Γ A -> Forall (wf Δ) Γ -> wf Δ A.
Proof.
  induction 1; intro HΓ; simpl in *.
  - (* hyp *) eapply Forall_forall; eauto.
  - (* botE *) auto.
  - (* andI *) split; auto.
  - (* andE1 *) destruct (IHprov HΓ); auto.
  - (* andE2 *) destruct (IHprov HΓ); auto.
  - (* orI1 *) split; auto.
  - (* orI2 *) split; auto.
  - (* orE *) destruct (IHprov1 HΓ) as [HA HB]. apply IHprov2. constructor; auto.
  - (* impI *) split; auto.
  - (* impE *) destruct (IHprov1 HΓ) as [_ HB]. exact HB.
  - (* allI *) apply IHprov. apply Forall_wf_shift; auto.
  - (* allE *) eapply wf_sub1; eauto.
  - (* exI *) auto.
  - (* exE *) eapply wf_unshift. apply IHprov2. constructor; [ apply IHprov1; auto | apply Forall_wf_shift; auto ].
  - (* refl *) split; auto.
  - (* leib *) destruct (IHprov1 HΓ) as [_ Ht]. eapply wf_sub1; eauto.
  - (* succ_ne *) repeat constructor; auto.
  - (* succ_inj *) destruct (IHprov HΓ) as [H1 H2]. inversion H1; inversion H2; subst. split; auto.
  - (* plus0 *) split; repeat constructor; auto.
  - (* plusS *) split; repeat constructor; auto.
  - (* mult0 *) split; repeat constructor; auto.
  - (* multS *) split; repeat constructor; auto.
  - (* ind *) auto.
  - (* indO *) auto.
  - (* ac *) split; [ exact H | apply wf_ac; exact H ].
Qed.
