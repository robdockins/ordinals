From Stdlib Require Import Arith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
Import ListNotations.

From Ordinal Require Import Analysis.SystemTO.
From Ordinal Require Import Analysis.SystemTOTerms.

(** * Heyting arithmetic in all finite types with tree ordinals

    The theory of Howard's "A system of abstract constructive ordinals"
    (JSL 37, 1972), in the language of finite types: Heyting arithmetic
    over the types of T_O ([SystemTO]), whose terms are the terms of T_O
    with free variables.  In particular the theory has the tree ordinals
    (type [O]), [0_O], [Sup], and the recursors [R] on [N] and [R^O] on
    [O] as terms; formulas observe trees through terms of type [N]
    computed from them.

    - Atoms are equations between terms of type [N].
    - Conversion ([p_conv]): [s = t] when [s] reduces to [t].  This gives
      the defining equations of all constants, including the recursors;
      [p_oconv] gives the recursion equations at symbolic arguments
      ([R (S t) a b = b t (R t a b)], [Rf f a b n = R^O (f n) a b]), which
      reduction proper applies only to numerals ([ostep]).
    - Leibniz's rule for equations, and the successor axioms.
    - Induction on [N], and induction on trees ([p_indO]): from [A(0_O)]
      and [∀n A(f n) → A(Sup f)] infer [∀x^O A(x)].
    - Choice in all types ([p_ac]): [∀x^σ ∃y^τ A(x,y) → ∃f ∀x A(x, f x)].

    There is no equality at higher types and no extensionality; this is
    the intensional theory interpreted by Dialectica in T_O
    ([DialecticaO]).

    Comparison with Howard (1972): his theory U has two sorts (numbers,
    and trees [W]) with function constants for primitive and transfinite
    recursion and the observers [ρ] (minimal or not) and [δ] (immediate
    predecessors); its existence principle is the axiom of "ω upper
    bounds" (1.2), [∀u∃X D(u,X) → ∃Z∀u(ρZ = 0 ∧ D(u, Z_u))], which is
    choice from [N] to [O] followed by [Sup].  He interprets U in [V*]:
    finite types over [V], prime formulas equations at type [N], and the
    characterization axioms [C ↔ C_D] of the functional interpretation.
    The present theory lies between them: it has all finite types and
    choice in all types (as [V*] does), but not the full scheme
    [C ↔ C_D] (independence of premise, Markov's principle).  [ρ] and
    [δ] are definable with [R^O].  An earlier version had only numbers in its atoms,
    so that no formula could observe a tree; see [HowardPlan.md].

    Variables are de Bruijn indices; a context [Δ] gives their types.
    The names of the earlier three-sorted version are kept as
    abbreviations ([sort], [sN], [sO], [sF], [tm], [ts], [tzO], …). *)

(** ** Syntax *)

Definition sort : Set := ty.
Definition sN : sort := TN.
Definition sO : sort := TO.
Definition sF : sort := TAr TN TO.

Definition tm : Set := term.
Definition tv (i:nat) : tm := var i.
Definition tz : tm := Zc.
Definition ts (t:tm) : tm := app TN Suc t.
Definition tzO : tm := ZOc.
Definition tsup (f:tm) : tm := app (TAr TN TO) Supc f.
Definition tfap (f n:tm) : tm := app TN f n.

Inductive form : Set :=
| Eq : tm -> tm -> form
| Bot : form
| And : form -> form -> form
| Or : form -> form -> form
| Imp : form -> form -> form
| All : sort -> form -> form
| Ex : sort -> form -> form.

Definition Neg (A:form) : form := Imp A Bot.

(** ** Typing *)

Definition scons (s:sort) (Δ:nat -> sort) : nat -> sort :=
  fun i => match i with O => s | S i => Δ i end.

Definition wsort (Δ:nat -> sort) (t:tm) (s:sort) : Prop := wt Δ t s.

Lemma ws_v' Δ i s : Δ i = s -> wsort Δ (tv i) s.
Proof. intros <-. apply wt_var. Qed.

Fixpoint wf (Δ:nat -> sort) (A:form) : Prop :=
  match A with
  | Eq s t => wsort Δ s sN /\ wsort Δ t sN
  | Bot => True
  | And A B | Or A B | Imp A B => wf Δ A /\ wf Δ B
  | All s A | Ex s A => wf (scons s Δ) A
  end.

(** ** Substitution *)

Definition tsubst : (nat -> tm) -> tm -> tm := tsub.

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

(** For tree induction: variable [0] (the tree) becomes [Sup (tv 0)]
    under a new sequence variable, or [(tv 1) (tv 0)] under a new number
    variable inside a new sequence variable. *)
Definition sup_sub : nat -> tm :=
  fun i => match i with O => tsup (tv 0) | S i => tv (S i) end.

Definition fap_sub : nat -> tm :=
  fun i => match i with O => tfap (tv 1) (tv 0) | S i => tv (S (S i)) end.

(** For choice: under [∃f ∀x], the variable [y] becomes [f x]; the body
    [A] has [0] for [y] and [1] for [x]. *)
Definition ac_sub (σ:sort) : nat -> tm :=
  fun i => match i with O => app σ (tv 1) (tv 0) | 1 => tv 0 | S (S i) => tv (S (S i)) end.

Lemma tsubst_ext σ τ t : (forall i, σ i = τ i) -> tsubst σ t = tsubst τ t.
Proof. apply tsub_ext. Qed.

Lemma up_ext σ τ : (forall i, σ i = τ i) -> forall i, up σ i = up τ i.
Proof. intros H [|i]; simpl; auto. rewrite H. reflexivity. Qed.

Lemma fsubst_ext A : forall σ τ, (forall i, σ i = τ i) -> fsubst σ A = fsubst τ A.
Proof. induction A; intros σ τ H; simpl; f_equal; auto using tsubst_ext, up_ext. Qed.

Lemma tsubst_comp σ τ t : tsubst σ (tsubst τ t) = tsubst (fun i => tsubst σ (τ i)) t.
Proof. apply tsub_comp. Qed.

Lemma tsubst_id t : tsubst tv t = t.
Proof. apply tsub_id. Qed.

Lemma up_comp σ τ i : tsubst (up σ) (up τ i) = up (fun j => tsubst σ (τ j)) i.
Proof.
  destruct i; simpl; auto.
  unfold tsubst. rewrite !tsub_comp. apply tsub_ext. intro j. reflexivity.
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

(** Substitutions that respect types. *)
Definition ssub (Δ Δ':nat -> sort) (σ:nat -> tm) : Prop := forall i, wsort Δ' (σ i) (Δ i).

Lemma wsort_subst Δ Δ' σ t s : ssub Δ Δ' σ -> wsort Δ t s -> wsort Δ' (tsubst σ t) s.
Proof. intros Hσ H. apply (wt_tsub Δ Δ' σ t s H Hσ). Qed.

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
    variables have the types [Δ]. *)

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
| p_conv Γ s t : wsort Δ s sN -> wsort Δ t sN -> star s t -> prov Δ Γ (Eq s t)
| p_oconv Γ s t : wsort Δ s sN -> wsort Δ t sN -> ostar s t -> prov Δ Γ (Eq s t)
| p_leib Γ A s t : wf (scons sN Δ) A -> prov Δ Γ (Eq s t) -> prov Δ Γ (sub1 A s) -> prov Δ Γ (sub1 A t)
| p_succ_ne Γ t : wsort Δ t sN -> prov Δ Γ (Neg (Eq (ts t) tz))
| p_succ_inj Γ s t : prov Δ Γ (Eq (ts s) (ts t)) -> prov Δ Γ (Eq s t)
| p_ind Γ A : wf (scons sN Δ) A ->
    prov Δ [] (sub1 A tz) -> prov (scons sN Δ) [A] (fsubst suc_sub A) -> prov Δ Γ (All sN A)
| p_indO Γ A : wf (scons sO Δ) A -> prov Δ [] (sub1 A tzO) ->
    prov (scons sF Δ) [All sN (fsubst fap_sub A)] (fsubst sup_sub A) -> prov Δ Γ (All sO A)
| p_ac Γ σ τ A : wf (scons τ (scons σ Δ)) A ->
    prov Δ Γ (Imp (All σ (Ex τ A)) (Ex (TAr σ τ) (All σ (fsubst (ac_sub σ) A)))).

Abbreviation HAO := prov.

(** Reflexivity, from conversion. *)
Lemma p_refl Δ Γ t : wsort Δ t sN -> prov Δ Γ (Eq t t).
Proof. intro H. apply p_conv; [ exact H | exact H | apply star_refl ]. Qed.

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
  - apply p_conv; auto.
  - apply p_oconv; auto.
  - eapply p_leib; eauto.
  - apply p_succ_ne; auto.
  - apply p_succ_inj. auto.
  - apply p_ind; auto.
  - apply p_indO; auto.
  - apply p_ac; auto.
Qed.

(** ** Derivable formulas are well-typed *)

Lemma wf_fap Δ A : wf (scons sO Δ) A -> wf (scons sN (scons sF Δ)) (fsubst fap_sub A).
Proof.
  apply wf_subst. intros [|i]; simpl.
  - econstructor; (apply ws_v'; reflexivity).
  - (apply ws_v'; reflexivity).
Qed.

Lemma wf_sup Δ A : wf (scons sO Δ) A -> wf (scons sF Δ) (fsubst sup_sub A).
Proof.
  apply wf_subst. intros [|i]; simpl.
  - econstructor; [ constructor | (apply ws_v'; reflexivity) ].
  - (apply ws_v'; reflexivity).
Qed.

Lemma wf_ac Δ σ τ A : wf (scons τ (scons σ Δ)) A -> wf (scons σ (scons (TAr σ τ) Δ)) (fsubst (ac_sub σ) A).
Proof.
  apply wf_subst. intros [|[|i]]; simpl.
  - econstructor; (apply ws_v'; reflexivity).
  - (apply ws_v'; reflexivity).
  - (apply ws_v'; reflexivity).
Qed.

Lemma wf_suc Δ A : wf (scons sN Δ) A -> wf (scons sN Δ) (fsubst suc_sub A).
Proof.
  apply wf_subst. intros [|i]; simpl.
  - econstructor; [ constructor | (apply ws_v'; reflexivity) ].
  - (apply ws_v'; reflexivity).
Qed.

(** Renamings: typing is invariant under a type-preserving renaming, in
    both directions. *)
Definition ren (r:nat -> nat) : nat -> tm := fun i => tv (r i).

Definition rup (r:nat -> nat) : nat -> nat := fun i => match i with O => O | S i => S (r i) end.

Lemma up_ren r i : up (ren r) i = ren (rup r) i.
Proof. destruct i; reflexivity. Qed.

Lemma wsort_ren Δ Δ' r t s : (forall i, Δ' (r i) = Δ i) ->
  (wsort Δ' (tsubst (ren r) t) s <-> wsort Δ t s).
Proof.
  intro Hr. split.
  - revert s. unfold wsort, tsubst.
    induction t as [i| | | | | | | | | | | | |B M IHM N IHN]; intros s0 H; simpl in H;
      [ | inversion H; subst; constructor .. | ].
    + inversion H; subst. unfold ren, tv. rewrite Hr. constructor.
    + inversion H; subst. apply (wt_app _ B); [ apply IHM | apply IHN ]; assumption.
  - intro H. apply (wsort_subst Δ Δ'); [ | exact H ]. intro i. apply ws_v'. apply Hr.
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

(** If the hypotheses are well-typed, so is the conclusion. *)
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
  - (* conv *) split; auto.
  - (* oconv *) split; auto.
  - (* leib *) destruct (IHprov1 HΓ) as [_ Ht]. eapply wf_sub1; eauto.
  - (* succ_ne *) split; [ split; [ econstructor; [ constructor | auto ] | constructor ] | exact Logic.I ].
  - (* succ_inj *) destruct (IHprov HΓ) as [H1 H2]. unfold wsort, ts in *.
    inversion H1; inversion H2; subst. split; auto.
  - (* ind *) auto.
  - (* indO *) auto.
  - (* ac *) split; [ exact H | apply wf_ac; exact H ].
Qed.
