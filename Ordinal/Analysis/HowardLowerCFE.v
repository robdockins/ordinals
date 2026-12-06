From Stdlib Require Import Arith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
Import ListNotations.

From Ordinal Require Import Defs.
From Ordinal Require Import Operators.
From Ordinal Require Import Arith.
From Ordinal Require Import Fixpoints.
From Ordinal Require Import BachmannCfe.
From Ordinal Require Import Analysis.SystemTO.
From Ordinal Require Import Analysis.SystemTOModel.
From Ordinal Require Import Analysis.SystemTOTerms.
From Ordinal Require Import Analysis.HowardLowerKit.

(** * Common fixpoints in T_O

    Bachmann's φ applies, at each node of the index tree, the enumerator
    [cfe f I F] of the common fixpoints of the node's components ([F i]),
    above the base function [f] ([BachmannCfe]).  Here: given a term
    majorizing [f] and a family [Fam : N → (O → O)] whose members
    majorize the components, a closed term [CFE] majorizes [cfe f I F].

    Only monotonicity of [f] and of the components is used.  The terms
    are made inflationary by construction (each supremum also contains
    its argument), so that a finite composition of components, iterated
    [k] times, is dominated by one term of a single sequence. *)

Open Scope ord_scope.

(** ** Semantic domination *)

Section domination.
  Variable f : Ord -> Ord.
  Hypothesis Hf : monotone f.
  Variable I : Type.
  Variable F : I -> Ord -> Ord.
  Hypothesis HF : forall i, monotone (F i).

  Definition GJ (x:Ord) : Ord := x ⊔ supOrd (fun i => F i x).
  Definition f' (x:Ord) : Ord := x ⊔ f x.
  Definition Hs (k:nat) (x:Ord) : Ord := iter_f GJ (f' x) k.

  Lemma GJ_mono : monotone GJ.
  Proof.
    intros x y H. unfold GJ. apply lub_least.
    - rewrite H. apply lub_le1.
    - apply sup_least. intro i. rewrite <- lub_le2. rewrite <- (sup_le _ _ i). apply HF; auto.
  Qed.

  Lemma GJ_infl x : x ≤ GJ x.
  Proof. apply lub_le1. Qed.

  Lemma GJ_ge i x : F i x ≤ GJ x.
  Proof. unfold GJ. rewrite <- lub_le2. apply (sup_le _ (fun i => F i x) i). Qed.

  Lemma f'_mono : monotone f'.
  Proof.
    intros x y H. unfold f'. apply lub_least.
    - rewrite H. apply lub_le1.
    - rewrite <- lub_le2. apply Hf; auto.
  Qed.

  Lemma iter_mono (h:Ord -> Ord) : monotone h -> forall k x y, x ≤ y -> iter_f h x k ≤ iter_f h y k.
  Proof. intros Hh k. induction k; simpl; auto. Qed.

  Lemma iter_infl (h:Ord -> Ord) : (forall x, x ≤ h x) -> forall k k' x, (k <= k')%nat ->
    iter_f h x k ≤ iter_f h x k'.
  Proof.
    intros Hh k k' x Hk. induction Hk; [ reflexivity | ].
    rewrite IHHk. simpl. apply Hh.
  Qed.

  Lemma Hs_mono k : monotone (Hs k).
  Proof. intros x y H. unfold Hs. apply iter_mono; [ apply GJ_mono | apply f'_mono; auto ]. Qed.

  Lemma Hs_infl k x : x ≤ Hs k x.
  Proof.
    unfold Hs. transitivity (f' x); [ apply lub_le1 | ].
    apply (iter_infl GJ GJ_infl 0 k); lia.
  Qed.

  Lemma Hs_index k k' x : (k <= k')%nat -> Hs k x ≤ Hs k' x.
  Proof. intro H. apply iter_infl; auto using GJ_infl. Qed.

  Lemma comps_le L x : comps f I F L x ≤ iter_f GJ (f' x) (length L).
  Proof.
    induction L as [|i L IH]; simpl.
    - apply lub_le2.
    - transitivity (GJ (comps f I F L x)); [ apply GJ_ge | apply GJ_mono, IH ].
  Qed.

  Lemma c1_le p x : c1 f I F p x ≤ Hs (S (length (snd p))) x.
  Proof.
    unfold c1, Hs. simpl.
    transitivity (GJ (comps f I F (snd p) x)); [ apply GJ_ge | apply GJ_mono, comps_le ].
  Qed.

  Lemma iter_c1_le_K p s K : (S (length (snd p)) <= K)%nat ->
    forall k, iter_f (c1 f I F p) s k ≤ iter_f (Hs K) s k.
  Proof.
    intros HK k. induction k as [|k IH]; simpl; [ reflexivity | ].
    transitivity (Hs (S (length (snd p))) (iter_f (c1 f I F p) s k)); [ apply c1_le | ].
    transitivity (Hs K (iter_f (c1 f I F p) s k)); [ apply Hs_index; exact HK | ].
    apply Hs_mono. apply IH.
  Qed.

  (** A composition iterated [k] times is below [(Hs K)^K] for large [K]. *)
  Lemma iter_c1_le p s k :
    iter_f (c1 f I F p) s k ≤ iter_f (Hs (Nat.max (S (length (snd p))) k)) s (Nat.max (S (length (snd p))) k).
  Proof.
    transitivity (iter_f (Hs (Nat.max (S (length (snd p))) k)) s k).
    - apply iter_c1_le_K. lia.
    - apply iter_infl; [ apply Hs_infl | lia ].
  Qed.
End domination.

Lemma tsub_SupT ρ F : tsub ρ (SupT F) = SupT (tsub ρ F).
Proof. reflexivity. Qed.

Lemma tsub_Kt ρ T A M : tsub ρ (Kt T A M) = Kt T A (tsub ρ M).
Proof. reflexivity. Qed.

(** ** Heights of suprema and iterations *)

(** Every branch of a supremum is below it. *)
Lemma Sup_branch Λ k M : typing [] Λ (TAr TN TO) -> star (app TN Λ (num k)) M ->
  term_height M < term_height (SupT Λ).
Proof.
  intros HΛ Hs.
  rewrite (term_height_star _ _ Hs) by (econstructor; [ exact HΛ | apply typing_num ]).
  apply term_height_Sup_lt, HΛ.
Qed.

Lemma Sup_branch_le Λ k M : typing [] Λ (TAr TN TO) -> star (app TN Λ (num k)) M ->
  term_height M ≤ term_height (SupT Λ).
Proof. intros. apply ord_lt_le. eapply Sup_branch; eauto. Qed.

Lemma iterN_ge Ψ G : Maj Ψ G -> monotone G -> forall k s, typing [] s TO ->
  iter_f G (term_height s) k ≤ term_height (iterN TO (num k) Ψ s).
Proof.
  intros HM HG k s Hs. induction k as [|k IH].
  - rewrite <- (term_height_star _ _ (iterN_0 TO Ψ s)); [ reflexivity | ].
    apply typing_iterN; auto using typing_num. apply HM.
  - assert (Hk : typing [] (iterN TO (num k) Ψ s) TO) by (apply typing_iterN; auto using typing_num; apply HM).
    rewrite <- (term_height_star _ _ (iterN_S TO Ψ s k)) by (apply typing_iterN; auto using typing_num; apply HM).
    simpl. eapply ord_le_trans; [ apply HG, IH | ]. apply Maj_app; auto.
Qed.

(** ** The terms *)

(** The type of families. *)
Definition FT : ty := TAr TN (TAr TO TO).

Definition Sfam (b:term) (u:term) : term :=
  app (TAr TN TO) (app (TAr TN (TAr TO TO)) (Sc TN TO TO) b) (Kt TO TN u).

Lemma wt_Sfam Γ b u : wt Γ b FT -> wt Γ u TO -> wt Γ (Sfam b u) (TAr TN TO).
Proof.
  intros Hb Hu. unfold Sfam.
  econstructor; [ econstructor; [ constructor | exact Hb ] | apply wt_Kt, Hu ].
Qed.

Lemma tsub_Sfam ρ b u : tsub ρ (Sfam b u) = Sfam (tsub ρ b) (tsub ρ u).
Proof. reflexivity. Qed.

Lemma fvb_Sfam j b u : fvb j b -> fvb j u -> fvb j (Sfam b u).
Proof. intros. simpl. tauto. Qed.

Lemma Sfam_red b u n : star (app TN (Sfam b u) (num n)) (app TO (app TN b (num n)) u).
Proof.
  unfold Sfam, Kt. eapply star_step; [ apply st_S | ]. apply star_app_r. apply star_one, st_K.
Qed.

Section CFE.
  Variable Φf : term.
  Hypothesis HΦf : typing [] Φf (TAr TO TO).

  #[local] Hint Resolve HΦf : closed.

  (** [x ⊔ Φf x], as [Sup (0 ↦ x ; _ ↦ Φf x)]. *)
  Definition PHI1 : term :=
    Lam TO [] (SupT (Lam TN [TO] (caseN TO (var 0) (var 1) (Kt TO TN (app TO Φf (var 1)))))).

  (** The remaining terms take the family [Fam] as their first argument.
      [J Fam u = Sup (0 ↦ u ; n+1 ↦ Fam n u)]. *)
  Definition JJ : term :=
    Lam FT [] (Lam TO [FT] (SupT (Lam TN [TO; FT] (caseN TO (var 0) (var 1) (Sfam (var 2) (var 1)))))).

  (** [HF Fam k x = (J Fam)^k (PHI1 x)]. *)
  Definition HF : term :=
    Lam FT [] (Lam TN [FT] (Lam TO [TN; FT] (iterN TO (var 1) (app FT JJ (var 2)) (app TO PHI1 (var 0))))).

  (** [ITER2 Fam k s = (HF Fam k)^k s]. *)
  Definition ITER2 : term :=
    Lam FT [] (Lam TN [FT] (Lam TO [TN; FT]
      (iterN TO (var 1) (app TN (app FT HF (var 2)) (var 1)) (var 0)))).

  (** [BODY Fam x s = Sup (0 ↦ PHI1 x ; k+1 ↦ ITER2 Fam k s)]. *)
  Definition BODY : term :=
    Lam FT [] (Lam TO [FT] (Lam TO [TO; FT] (SupT (Lam TN [TO; TO; FT]
      (caseN TO (var 0) (app TO PHI1 (var 2)) (Sfam (app FT ITER2 (var 3)) (var 1))))))).

  Definition STEPC : term :=
    Lam FT [] (Lam (TAr TN TO) [FT] (Lam (TAr TN TO) [TAr TN TO; FT]
      (app TO (app TO (app FT BODY (var 2)) (SupT (var 1))) (SupT (var 0))))).

  Definition CFE : term :=
    Lam FT [] (Lam TO [FT] (roapp TO (var 0) (app TO (app TO (app FT BODY (var 1)) ZOc) ZOc)
                                  (app FT STEPC (var 1)))).

  (** *** Typing *)

  Lemma typing_PHI1 : typing [] PHI1 (TAr TO TO).
  Proof.
    apply typing_of_wt; [ | unfold PHI1; fvb_tac ].
    apply wt_Lam, wt_SupT, wt_Lam, wt_caseN; try (apply wt_var'; reflexivity).
    apply wt_Kt. econstructor; [ apply typing_wt, HΦf | apply wt_var'; reflexivity ].
  Qed.
  #[local] Hint Resolve typing_PHI1 : closed.

  Lemma typing_JJ : typing [] JJ (TAr FT (TAr TO TO)).
  Proof.
    apply typing_of_wt; [ | unfold JJ, Sfam; fvb_tac ].
    apply wt_Lam, wt_Lam, wt_SupT, wt_Lam, wt_caseN; try (apply wt_var'; reflexivity).
    apply wt_Sfam; apply wt_var'; reflexivity.
  Qed.
  #[local] Hint Resolve typing_JJ : closed.

  Lemma typing_HF : typing [] HF (TAr FT (TAr TN (TAr TO TO))).
  Proof.
    apply typing_of_wt; [ | unfold HF; fvb_tac ].
    apply wt_Lam, wt_Lam, wt_Lam, wt_iterN; [ apply wt_var'; reflexivity | | ].
    - econstructor; [ apply typing_wt, typing_JJ | apply wt_var'; reflexivity ].
    - econstructor; [ apply typing_wt, typing_PHI1 | apply wt_var'; reflexivity ].
  Qed.
  #[local] Hint Resolve typing_HF : closed.

  Lemma typing_ITER2 : typing [] ITER2 (TAr FT (TAr TN (TAr TO TO))).
  Proof.
    apply typing_of_wt; [ | unfold ITER2; fvb_tac ].
    apply wt_Lam, wt_Lam, wt_Lam, wt_iterN; try (apply wt_var'; reflexivity).
    econstructor; [ econstructor; [ apply typing_wt, typing_HF | ] | ]; apply wt_var'; reflexivity.
  Qed.
  #[local] Hint Resolve typing_ITER2 : closed.

  Lemma typing_BODY : typing [] BODY (TAr FT (TAr TO (TAr TO TO))).
  Proof.
    apply typing_of_wt; [ | unfold BODY, Sfam; fvb_tac ].
    apply wt_Lam, wt_Lam, wt_Lam, wt_SupT, wt_Lam, wt_caseN; [ apply wt_var'; reflexivity | | ].
    - econstructor; [ apply typing_wt, typing_PHI1 | apply wt_var'; reflexivity ].
    - apply wt_Sfam; [ econstructor; [ apply typing_wt, typing_ITER2 | ] | ]; apply wt_var'; reflexivity.
  Qed.
  #[local] Hint Resolve typing_BODY : closed.

  Lemma typing_STEPC : typing [] STEPC (TAr FT (GO TO)).
  Proof.
    apply typing_of_wt; [ | unfold STEPC; fvb_tac ].
    apply wt_Lam, wt_Lam, wt_Lam.
    econstructor; [ econstructor; [ econstructor; [ apply typing_wt, typing_BODY | ] | ] | ];
      first [ apply wt_SupT, wt_var'; reflexivity | apply wt_var'; reflexivity ].
  Qed.
  #[local] Hint Resolve typing_STEPC : closed.

  Lemma typing_CFE : typing [] CFE (TAr FT (TAr TO TO)).
  Proof.
    apply typing_of_wt; [ | unfold CFE; fvb_tac ].
    apply wt_Lam, wt_Lam, wt_roapp; [ apply wt_var'; reflexivity | | ].
    - econstructor; [ econstructor; [ econstructor; [ apply typing_wt, typing_BODY | ] | ] | ];
        first [ constructor | apply wt_var'; reflexivity ].
    - econstructor; [ apply typing_wt, typing_STEPC | apply wt_var'; reflexivity ].
  Qed.
  #[local] Hint Resolve typing_CFE : closed.

  (** *** Reductions

      Substitutions are never pushed into the closed constants by
      conversion: the constants are rewritten with [typing_closed]. *)

  Ltac closed_simp :=
    repeat first
      [ rewrite (typing_closed _ _ HΦf)
      | rewrite (typing_closed _ _ typing_PHI1) | rewrite (typing_closed _ _ typing_JJ)
      | rewrite (typing_closed _ _ typing_HF) | rewrite (typing_closed _ _ typing_ITER2)
      | rewrite (typing_closed _ _ typing_BODY) | rewrite (typing_closed _ _ typing_STEPC) ].

  Ltac tsimp :=
    rewrite ?tsub_iterN, ?tsub_caseN, ?tsub_roapp, ?tsub_SupT, ?tsub_Kt, ?tsub_Sfam;
    cbn [tsub ins Nat.ltb Nat.leb Nat.eqb pred]; closed_simp.

  (** Reduction of a closed term applied to two or three arguments. *)
  Lemma beta2 A B M X Y a b :
    star (app Y (app X (Lam A [] (Lam B [A] M)) a) b) (tsub (ins 0 b (ins 0 a var)) M).
  Proof.
    eapply star_trans; [ apply star_app_l, beta | ]. apply star_Lam.
  Qed.

  Lemma beta3 A B C M X Y Z a b c :
    star (app Z (app Y (app X (Lam A [] (Lam B [A] (Lam C [B; A] M))) a) b) c)
         (tsub (ins 0 c (ins 0 b (ins 0 a var))) M).
  Proof.
    eapply star_trans; [ apply star_app_l, star_app_l, beta | ].
    eapply star_trans; [ apply star_app_l, star_Lam | ]. apply star_Lam.
  Qed.

  Definition ΛPHI1 (x:term) : term :=
    tsub (ins 0 x var) (Lam TN [TO] (caseN TO (var 0) (var 1) (Kt TO TN (app TO Φf (var 1))))).

  Lemma typing_ΛPHI1 x : typing [] x TO -> typing [] (ΛPHI1 x) (TAr TN TO).
  Proof.
    intro Hx. apply (typing_inst [TO]); [ | fvb_tac | ].
    - apply wt_Lam, wt_caseN; try (apply wt_var'; reflexivity).
      apply wt_Kt. econstructor; [ apply typing_wt, HΦf | apply wt_var'; reflexivity ].
    - intros [|i] Hi; [ exact Hx | simpl in Hi; lia ].
  Qed.

  Lemma PHI1_red x : star (app TO PHI1 x) (SupT (ΛPHI1 x)).
  Proof. apply beta. Qed.

  Definition ΛJJ (Fam u:term) : term :=
    tsub (ins 0 u (ins 0 Fam var)) (Lam TN [TO; FT] (caseN TO (var 0) (var 1) (Sfam (var 2) (var 1)))).

  Lemma typing_ΛJJ Fam u : typing [] Fam FT -> typing [] u TO -> typing [] (ΛJJ Fam u) (TAr TN TO).
  Proof.
    intros HFam Hu. apply (typing_inst [TO; FT]); [ | unfold Sfam; fvb_tac | ].
    - apply wt_Lam, wt_caseN; try (apply wt_var'; reflexivity).
      apply wt_Sfam; apply wt_var'; reflexivity.
    - intros [|[|i]] Hi; [ exact Hu | exact HFam | simpl in Hi; lia ].
  Qed.

  Lemma JJ_red Fam u : star (app TO (app FT JJ Fam) u) (SupT (ΛJJ Fam u)).
  Proof. unfold JJ. eapply star_trans; [ apply beta2 | ]. apply star_refl. Qed.

  Lemma HF_red Fam k x : star (app TO (app TN (app FT HF Fam) (num k)) x)
                              (iterN TO (num k) (app FT JJ Fam) (app TO PHI1 x)).
  Proof. unfold HF at 1. eapply star_trans; [ apply beta3 | ]. tsimp. apply star_refl. Qed.

  Lemma ITER2_red Fam k s : star (app TO (app TN (app FT ITER2 Fam) (num k)) s)
                                 (iterN TO (num k) (app TN (app FT HF Fam) (num k)) s).
  Proof. unfold ITER2 at 1. eapply star_trans; [ apply beta3 | ]. tsimp. apply star_refl. Qed.

  Definition ΛBODY (Fam x s:term) : term :=
    tsub (ins 0 s (ins 0 x (ins 0 Fam var))) (Lam TN [TO; TO; FT]
      (caseN TO (var 0) (app TO PHI1 (var 2)) (Sfam (app FT ITER2 (var 3)) (var 1)))).

  Lemma typing_ΛBODY Fam x s : typing [] Fam FT -> typing [] x TO -> typing [] s TO ->
    typing [] (ΛBODY Fam x s) (TAr TN TO).
  Proof.
    intros HFam Hx Hs. apply (typing_inst [TO; TO; FT]); [ | unfold Sfam; fvb_tac | ].
    - apply wt_Lam, wt_caseN; [ apply wt_var'; reflexivity | | ].
      + econstructor; [ apply typing_wt, typing_PHI1 | apply wt_var'; reflexivity ].
      + apply wt_Sfam; [ econstructor; [ apply typing_wt, typing_ITER2 | ] | ]; apply wt_var'; reflexivity.
    - intros [|[|[|i]]] Hi; [ exact Hs | exact Hx | exact HFam | simpl in Hi; lia ].
  Qed.

  Lemma BODY_red Fam x s : star (app TO (app TO (app FT BODY Fam) x) s) (SupT (ΛBODY Fam x s)).
  Proof. unfold BODY at 1. eapply star_trans; [ apply beta3 | ]. apply star_refl. Qed.

  Definition BASEC (Fam:term) : term := app TO (app TO (app FT BODY Fam) ZOc) ZOc.

  Lemma CFE_red Fam u : star (app TO (app FT CFE Fam) u) (roapp TO u (BASEC Fam) (app FT STEPC Fam)).
  Proof. unfold CFE at 1. eapply star_trans; [ apply beta2 | ]. tsimp. apply star_refl. Qed.

  Lemma STEPC_red Fam g r : star (app (TAr TN TO) (app (TAr TN TO) (app FT STEPC Fam) g) r)
                                 (app TO (app TO (app FT BODY Fam) (SupT g)) (SupT r)).
  Proof. unfold STEPC at 1. eapply star_trans; [ apply beta3 | ]. tsimp. apply star_refl. Qed.

  (** *** Heights *)

  Variable Fam : term.
  Hypothesis HFam : typing [] Fam FT.
  Variable f : Ord -> Ord.
  Hypothesis Hf : monotone f.
  Hypothesis HMf : Maj Φf f.
  Variable I : Type.
  Variable F : I -> Ord -> Ord.
  Hypothesis HFmono : forall i, monotone (F i).
  Hypothesis Hcov : forall i, exists n, Maj (app TN Fam (num n)) (F i).

  Lemma typing_BASEC : typing [] (BASEC Fam) TO.
  Proof.
    unfold BASEC. econstructor; [ econstructor; [ econstructor; [ apply typing_BODY | exact HFam ] | ] | ];
      constructor.
  Qed.

  Lemma typing_STEPCi : typing [] (app FT STEPC Fam) (GO TO).
  Proof. econstructor; [ apply typing_STEPC | exact HFam ]. Qed.

  Lemma PHI1_ge x : typing [] x TO -> f' f (term_height x) ≤ term_height (app TO PHI1 x).
  Proof.
    intro Hx.
    rewrite <- (term_height_star _ _ (PHI1_red x)) by (econstructor; [ apply typing_PHI1 | exact Hx ]).
    apply lub_least.
    - apply (Sup_branch_le _ 0); [ apply typing_ΛPHI1, Hx | ].
      eapply star_trans; [ apply star_Lam | ]. tsimp. apply caseN_0.
    - eapply ord_le_trans; [ apply Maj_app; [ exact HMf | exact Hx ] | ].
      apply (Sup_branch_le _ 1); [ apply typing_ΛPHI1, Hx | ].
      eapply star_trans; [ apply star_Lam | ]. tsimp.
      eapply star_trans; [ apply caseN_S | ]. apply star_one. unfold Kt. apply st_K.
  Qed.

  Lemma JJ_ge u : typing [] u TO -> GJ I F (term_height u) ≤ term_height (app TO (app FT JJ Fam) u).
  Proof.
    intro Hu.
    rewrite <- (term_height_star _ _ (JJ_red Fam u))
      by (econstructor; [ econstructor; [ apply typing_JJ | exact HFam ] | exact Hu ]).
    apply lub_least.
    - apply (Sup_branch_le _ 0); [ apply typing_ΛJJ; auto | ].
      eapply star_trans; [ apply star_Lam | ]. tsimp. apply caseN_0.
    - apply sup_least. intro i. destruct (Hcov i) as [n Hn].
      eapply ord_le_trans; [ apply Maj_app; [ exact Hn | exact Hu ] | ].
      apply (Sup_branch_le _ (S n)); [ apply typing_ΛJJ; auto | ].
      eapply star_trans; [ apply star_Lam | ]. tsimp.
      eapply star_trans; [ apply caseN_S | ]. apply Sfam_red.
  Qed.

  Lemma Maj_JJ : Maj (app FT JJ Fam) (GJ I F).
  Proof.
    split; [ econstructor; [ apply typing_JJ | exact HFam ] | intros; apply JJ_ge; auto ].
  Qed.

  Lemma Maj_HF k : Maj (app TN (app FT HF Fam) (num k)) (Hs f I F k).
  Proof.
    split; [ econstructor; [ econstructor; [ apply typing_HF | exact HFam ] | apply typing_num ] | ].
    intros x Hx.
    rewrite <- (term_height_star _ _ (HF_red Fam k x))
      by (econstructor; [ econstructor; [ econstructor; [ apply typing_HF | exact HFam ]
                                        | apply typing_num ] | exact Hx ]).
    unfold Hs. eapply ord_le_trans; [ | apply iterN_ge; [ apply Maj_JJ | apply GJ_mono; auto | ] ].
    - apply iter_mono; [ apply GJ_mono; auto | apply PHI1_ge, Hx ].
    - econstructor; [ apply typing_PHI1 | exact Hx ].
  Qed.

  Lemma ITER2_ge k s : typing [] s TO ->
    iter_f (Hs f I F k) (term_height s) k ≤ term_height (app TO (app TN (app FT ITER2 Fam) (num k)) s).
  Proof.
    intro Hs0.
    rewrite <- (term_height_star _ _ (ITER2_red Fam k s))
      by (econstructor; [ econstructor; [ econstructor; [ apply typing_ITER2 | exact HFam ]
                                        | apply typing_num ] | exact Hs0 ]).
    apply iterN_ge; [ apply Maj_HF | apply Hs_mono; auto | exact Hs0 ].
  Qed.

  Lemma BODY_ge x s : typing [] x TO -> typing [] s TO ->
    f' f (term_height x) ≤ term_height (app TO (app TO (app FT BODY Fam) x) s) /\
    forall k, iter_f (Hs f I F k) (term_height s) k ≤ term_height (app TO (app TO (app FT BODY Fam) x) s).
  Proof.
    intros Hx Hs0.
    rewrite <- (term_height_star _ _ (BODY_red Fam x s))
      by (econstructor; [ econstructor; [ econstructor; [ apply typing_BODY | exact HFam ]
                                        | exact Hx ] | exact Hs0 ]).
    split.
    - eapply ord_le_trans; [ apply PHI1_ge, Hx | ].
      apply (Sup_branch_le _ 0); [ apply typing_ΛBODY; auto | ].
      eapply star_trans; [ apply star_Lam | ]. tsimp. apply caseN_0.
    - intro k. eapply ord_le_trans; [ apply ITER2_ge, Hs0 | ].
      apply (Sup_branch_le _ (S k)); [ apply typing_ΛBODY; auto | ].
      eapply star_trans; [ apply star_Lam | ]. tsimp.
      eapply star_trans; [ apply caseN_S | ]. apply Sfam_red.
  Qed.

  (** The enumerator, at an ordinal below the arguments of [BODY]. *)
  Lemma cfe_le_BODY (Y:Type) (h:Y -> Ord) x s :
    typing [] x TO -> typing [] s TO ->
    ord Y h ≤ term_height x -> strictSupOrd (fun j => cfe f I F (h j)) ≤ term_height s ->
    cfe f I F (ord Y h) ≤ term_height (app TO (app TO (app FT BODY Fam) x) s).
  Proof.
    intros Hx Hs0 Hy Hst. destruct (BODY_ge x s Hx Hs0) as [H0 Hk].
    rewrite cfe_unroll. apply sup_least. intros [p|].
    - simpl. unfold fixOrd. apply sup_least. intro k.
      eapply ord_le_trans; [ apply iter_c1_le; auto | ].
      eapply ord_le_trans; [ | apply Hk ].
      apply iter_mono; [ apply Hs_mono; auto | exact Hst ].
    - simpl. eapply ord_le_trans; [ | exact H0 ].
      unfold f'. rewrite <- lub_le2. apply Hf, Hy.
  Qed.

  Theorem Maj_CFE : Maj (app FT CFE Fam) (cfe f I F).
  Proof.
    split; [ econstructor; [ apply typing_CFE | exact HFam ] | ].
    intros u Hu.
    rewrite <- (term_height_star _ _ (CFE_red Fam u))
      by (econstructor; [ econstructor; [ apply typing_CFE | exact HFam ] | exact Hu ]).
    revert u Hu. apply O_ind.
    - intros u u' Hs Hu IH.
      rewrite <- (term_height_star u u' Hs Hu).
      rewrite <- (term_height_star (roapp TO u (BASEC Fam) (app FT STEPC Fam))
                                   (roapp TO u' (BASEC Fam) (app FT STEPC Fam))); [ exact IH | | ].
      + apply roapp_star, Hs.
      + apply typing_roapp; auto using typing_BASEC, typing_STEPCi.
    - rewrite term_height_ZO.
      rewrite <- (term_height_star _ _ (roapp_ZO TO (BASEC Fam) (app FT STEPC Fam)))
        by (apply typing_roapp; auto using typing_BASEC, typing_STEPCi; constructor).
      unfold BASEC. apply cfe_le_BODY; try constructor.
      + rewrite term_height_ZO. reflexivity.
      + apply strict_sup_least. intros [].
    - intros G HG IH.
      set (r := rfapp TO G (BASEC Fam) (app FT STEPC Fam)).
      assert (Hr : typing [] r (TAr TN TO))
        by (apply typing_rfapp; auto using typing_BASEC, typing_STEPCi).
      assert (Hred : star (roapp TO (SupT G) (BASEC Fam) (app FT STEPC Fam))
                          (app TO (app TO (app FT BODY Fam) (SupT G)) (SupT r))).
      { eapply star_trans; [ apply roapp_Sup | ]. apply STEPC_red. }
      rewrite <- (term_height_star _ _ Hred)
        by (apply typing_roapp; auto using typing_BASEC, typing_STEPCi, typing_SupT).
      destruct (term_height_Sup (TAr TN TO) G HG) as [HG1 HG2].
      eapply ord_le_trans; [ apply cfe_monotone_gen; [ exact Hf | exact HFmono | exact HG1 ] | ].
      apply cfe_le_BODY; [ apply typing_SupT, HG | apply typing_SupT, Hr | exact HG2 | ].
      destruct (term_height_Sup (TAr TN TO) r Hr) as [_ Hr2].
      eapply ord_le_trans; [ | exact Hr2 ].
      apply ord_nat_mono. intro n.
      rewrite <- (term_height_star (app TN r (num n)) _ (rfapp_num TO G (BASEC Fam) (app FT STEPC Fam) n))
        by (econstructor; [ exact Hr | apply typing_num ]).
      apply IH.
  Qed.
End CFE.
