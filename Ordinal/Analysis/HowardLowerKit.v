From Stdlib Require Import Arith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
From Stdlib Require Import Wellfounded.
Import ListNotations.

From Ordinal Require Import Defs.
From Ordinal Require Import Operators.
From Ordinal Require Import Arith.
From Ordinal Require Import Analysis.SystemTO.
From Ordinal Require Import Analysis.SystemTOModel.
From Ordinal Require Import Analysis.SystemTOTerms.
From Ordinal Require Analysis.HowardMeasure.

(** * A toolkit for the lower bound: closed terms of T_O and their heights

    The lower bound of milestone 6 ([HowardPlan.md]) builds closed terms
    of T_O whose heights majorize given ordinal functions.  This file has
    the generic part:

    - closed λ-abstractions ([Lam], by the bracket abstraction [lam_at])
      with their β-rule, and a syntactic check that a term is closed;
    - induction on closed terms of type [O] ([O_ind]), by the measure of
      [HowardMeasure];
    - majorization [Maj Φ G]: the term [Φ : O → O] lifts every height
      [term_height u] above [G (term_height u)];
    - case distinction and iteration on [N], suprema, and the ordinal
      operations [x + y], [x·ω] and [ω^x] on trees.

    All reasoning is about reductions of closed terms ([star]) and
    [term_height], which is invariant under reduction. *)

Open Scope ord_scope.

(** ** Closed λ-abstractions *)

Definition ctx (l:list ty) : nat -> ty := prepend l (fun _ => TN).

(** [Lam A l M] binds variable [0] of [M], of type [A]; the variables
    [1, 2, …] of [M] become [0, 1, …], typed by [l]. *)
Definition Lam (A:ty) (l:list ty) (M:term) : term := lam_at (ctx (A :: l)) 0 M.

Lemma wt_Lam A l M B : wt (ctx (A :: l)) M B -> wt (ctx l) (Lam A l M) (TAr A B).
Proof.
  intro H. apply (wt_ext (rem 0 (ctx (A :: l)))); [ intro i; reflexivity | ].
  exact (wt_lam_at _ 0 M B H).
Qed.

Lemma star_Lam A l M ρ X N : star (app X (tsub ρ (Lam A l M)) N) (tsub (ins 0 N ρ) M).
Proof. apply star_lam_at. Qed.

(** *** Closed terms *)

(** All variables of [M] are below [k]. *)
Fixpoint fvb (k:nat) (M:term) : Prop :=
  match M with
  | var i => (i < k)%nat
  | app _ P Q => fvb k P /\ fvb k Q
  | _ => True
  end.

Lemma fvb_tsub k M ρ ρ' : fvb k M -> (forall i, (i < k)%nat -> ρ i = ρ' i) -> tsub ρ M = tsub ρ' M.
Proof.
  intros H Hρ. induction M; simpl in *; auto.
  destruct H. f_equal; auto.
Qed.

Lemma fvb_closed M : fvb 0 M -> forall ρ, tsub ρ M = M.
Proof.
  intros H ρ. rewrite (fvb_tsub 0 M ρ var H); [ apply tsub_id | intros; lia ].
Qed.

Lemma fvb_mono k k' M : (k <= k')%nat -> fvb k M -> fvb k' M.
Proof. intro Hk. induction M; simpl; intuition lia. Qed.

Lemma typing_fvb M A : typing [] M A -> forall k, fvb k M.
Proof.
  induction 1; intro k; simpl; auto.
  destruct x; discriminate.
Qed.

Lemma fvb_It k A : fvb k (It A).
Proof. simpl. auto. Qed.

Lemma fvb_lam_at Γ k M : fvb (S k) M -> fvb k (lam_at Γ 0 M).
Proof.
  induction M as [i| | | | | | | | | | | | |B P IHP Q IHQ]; simpl; intro H; auto.
  - destruct (Nat.eqb_spec i 0) as [->|Hi]; simpl; auto. lia.
  - destruct H. auto.
Qed.

Lemma fvb_Lam A l k M : fvb (S k) M -> fvb k (Lam A l M).
Proof. apply fvb_lam_at. Qed.

(** A closed, well-typed term is typed in the empty context. *)
Lemma typing_of_wt M A : wt (ctx []) M A -> fvb 0 M -> typing [] M A.
Proof.
  intros H Hc. rewrite <- (fvb_closed M Hc (fun _ => num 0)).
  apply (wt_typing _ _ _ _ H). intro i. apply typing_num.
Qed.

Lemma ctx_ge l i : (length l <= i)%nat -> ctx l i = TN.
Proof. intro H. unfold ctx. rewrite prepend_ge'; auto. Qed.

(** Instances of open terms: only the variables below [length l] matter. *)
Lemma typing_inst l M T ρ : wt (ctx l) M T -> fvb (length l) M ->
  (forall i, (i < length l)%nat -> typing [] (ρ i) (ctx l i)) -> typing [] (tsub ρ M) T.
Proof.
  intros H Hf Hρ.
  set (ρ' := fun i => if (i <? length l)%nat then ρ i else num 0).
  rewrite (fvb_tsub _ M ρ ρ' Hf).
  - apply (wt_typing _ _ _ _ H). intro i. unfold ρ'.
    destruct (Nat.ltb_spec i (length l)); [ auto | rewrite ctx_ge by lia; apply typing_num ].
  - intros i Hi. unfold ρ'. destruct (Nat.ltb_spec i (length l)); [ reflexivity | lia ].
Qed.

(** β for a closed abstraction. *)
Lemma beta A l M X N : star (app X (Lam A l M) N) (tsub (ins 0 N var) M).
Proof. rewrite <- (tsub_id (Lam A l M)) at 1. apply star_Lam. Qed.

Lemma ins0_0 {X:Type} (a:X) f : ins 0 a f 0 = a.
Proof. reflexivity. Qed.

Lemma ins0_S {X:Type} (a:X) f i : ins 0 a f (S i) = f i.
Proof. reflexivity. Qed.

(** ** Heights and reduction *)

Lemma term_height_star' M M' : star M M' -> typing [] M TO -> term_height M ≈ term_height M'.
Proof. intros H HT. rewrite (term_height_star M M' H HT). reflexivity. Qed.

Lemma typing_star M M' A : star M M' -> typing [] M A -> typing [] M' A.
Proof.
  induction 1; intro HT; auto. apply IHstar. eapply subject_reduction; eauto.
Qed.

(** [Sup F] is strictly above every [F n]. *)
Lemma term_height_Sup_lt V F n : typing [] F (TAr TN TO) ->
  term_height (app TN F (num n)) < term_height (app V Supc F).
Proof.
  intro HF. rewrite (term_height_Sup V F HF).
  apply (index_lt (ord nat (fun n => term_height (app TN F (num n)))) n).
Qed.

Lemma term_height_Sup_least V F β : typing [] F (TAr TN TO) ->
  (forall n, term_height (app TN F (num n)) < β) -> term_height (app V Supc F) ≤ β.
Proof.
  intros HF H. rewrite (term_height_Sup V F HF). rewrite ord_le_unfold. exact H.
Qed.

Definition SupT (F:term) : term := app (TAr TN TO) Supc F.

Lemma typing_SupT F : typing [] F (TAr TN TO) -> typing [] (SupT F) TO.
Proof. intro H. econstructor; [ constructor | exact H ]. Qed.

(** ** Induction on closed terms of type [O] *)

Lemma O_ind (P:term -> Prop) :
  (forall u u', star u u' -> typing [] u TO -> P u' -> P u) ->
  P ZOc ->
  (forall F, typing [] F (TAr TN TO) -> (forall n, P (app TN F (num n))) -> P (SupT F)) ->
  forall u, typing [] u TO -> P u.
Proof.
  intros Hstar H0 HS u.
  induction u as [u IH] using
    (well_founded_induction (wf_inverse_image _ _ ord_lt HowardMeasure.μ ord_lt_wf)).
  intro Hu. destruct (HowardMeasure.O_value u Hu) as [Hz|[V [F [Hs HF]]]].
  - eapply Hstar; [ exact Hz | exact Hu | exact H0 ].
  - assert (HSF : typing [] (app V Supc F) TO) by (eapply typing_star; eauto).
    assert (EV : V = TAr TN TO).
    { apply typing_app in HSF as [HS' _]. inversion HS'. reflexivity. }
    subst V.
    eapply Hstar; [ exact Hs | exact Hu | ].
    apply HS; [ exact HF | ]. intro n. apply IH.
    + eapply ord_lt_le_trans; [ apply HowardMeasure.μ_branch; exact HSF | ].
      apply (HowardMeasure.μ_star _ _ _ Hs Hu).
    + econstructor; [ exact HF | apply typing_num ].
Qed.

(** ** Majorization *)

Definition Maj (Φ:term) (G:Ord -> Ord) : Prop :=
  typing [] Φ (TAr TO TO) /\
  forall u, typing [] u TO -> G (term_height u) ≤ term_height (app TO Φ u).

Definition monotone (G:Ord -> Ord) : Prop := forall x y, x ≤ y -> G x ≤ G y.

Lemma Maj_le Φ G G' : (forall x, G' x ≤ G x) -> Maj Φ G -> Maj Φ G'.
Proof.
  intros H [HT HΦ]. split; auto. intros u Hu. rewrite H. auto.
Qed.

Lemma Maj_app Φ G u : Maj Φ G -> typing [] u TO -> G (term_height u) ≤ term_height (app TO Φ u).
Proof. intros [_ H] Hu. auto. Qed.

Lemma typing_appO Φ G u : Maj Φ G -> typing [] u TO -> typing [] (app TO Φ u) TO.
Proof. intros [HT _] Hu. econstructor; eauto. Qed.

(** ** Case distinction and iteration on [N] *)

(** [caseN σ n a b] is [a] when [n = 0] and [b k] when [n = k + 1].  The
    step [λk acc. b k] is [S (K K) b], so [b] may be open. *)
Definition KK (σ:ty) : term := Kt (TAr σ (TAr σ σ)) TN (Kc σ σ).

Definition caseN (σ:ty) (n a b:term) : term :=
  app (TAr TN (TAr σ σ)) (app σ (app TN (Rc σ) n) a)
      (app (TAr TN σ) (app (TAr TN (TAr σ (TAr σ σ))) (Sc TN σ (TAr σ σ)) (KK σ)) b).

Lemma wt_caseN Γ σ n a b : wt Γ n TN -> wt Γ a σ -> wt Γ b (TAr TN σ) -> wt Γ (caseN σ n a b) σ.
Proof.
  intros Hn Ha Hb. unfold caseN, KK, Kt.
  econstructor; [ econstructor; [ econstructor; [ constructor | exact Hn ] | exact Ha ] | ].
  econstructor; [ | exact Hb ]. econstructor; [ constructor | ].
  econstructor; [ constructor | constructor ].
Qed.

Lemma typing_caseN σ n a b : typing [] n TN -> typing [] a σ -> typing [] b (TAr TN σ) ->
  typing [] (caseN σ n a b) σ.
Proof.
  intros Hn Ha Hb. unfold caseN, KK, Kt.
  econstructor; [ econstructor; [ econstructor; [ constructor | exact Hn ] | exact Ha ] | ].
  econstructor; [ | exact Hb ]. econstructor; [ constructor | ].
  econstructor; [ constructor | constructor ].
Qed.

Lemma tsub_caseN ρ σ n a b : tsub ρ (caseN σ n a b) = caseN σ (tsub ρ n) (tsub ρ a) (tsub ρ b).
Proof. reflexivity. Qed.

Lemma fvb_caseN j σ n a b : fvb j n -> fvb j a -> fvb j b -> fvb j (caseN σ n a b).
Proof. intros. simpl. tauto. Qed.

Lemma caseN_0 σ a b : star (caseN σ (num 0) a b) a.
Proof. apply star_one. apply st_R0. reflexivity. Qed.

Lemma caseN_S σ a b k : star (caseN σ (num (S k)) a b) (app TN b (num k)).
Proof.
  unfold caseN, KK, Kt.
  eapply star_step; [ apply (st_RS _ _ _ _ _ k); apply is_num_num | ].
  eapply star_step; [ apply st_l, st_S | ].
  eapply star_step; [ apply st_l, st_l, st_K | ].
  apply star_one, st_K.
Qed.

Lemma star_caseN σ n n' a b : star n n' -> star (caseN σ n a b) (caseN σ n' a b).
Proof. intro H. unfold caseN. apply star_app_l, star_app_l, star_app_r, H. Qed.

(** [iterN σ k F s] is [F^k s]. *)
Definition iterN (σ:ty) (k F s:term) : term :=
  app (TAr TN (TAr σ σ)) (app σ (app TN (Rc σ) k) s) (Kt (TAr σ σ) TN F).

Lemma typing_iterN σ k F s : typing [] k TN -> typing [] F (TAr σ σ) -> typing [] s σ ->
  typing [] (iterN σ k F s) σ.
Proof.
  intros Hk HF Hs. unfold iterN, Kt.
  econstructor; [ econstructor; [ econstructor; [ constructor | exact Hk ] | exact Hs ] | ].
  econstructor; [ constructor | exact HF ].
Qed.

Lemma iterN_0 σ F s : star (iterN σ (num 0) F s) s.
Proof. apply star_one. apply st_R0. reflexivity. Qed.

Lemma iterN_S σ F s k : star (iterN σ (num (S k)) F s) (app σ F (iterN σ (num k) F s)).
Proof.
  unfold iterN. eapply star_step; [ apply (st_RS _ _ _ _ _ k); apply is_num_num | ].
  apply star_app_l. apply star_one. unfold Kt. apply st_K.
Qed.

(** *** Open versions *)

Lemma tsub_iterN ρ σ k F s : tsub ρ (iterN σ k F s) = iterN σ (tsub ρ k) (tsub ρ F) (tsub ρ s).
Proof. reflexivity. Qed.

Lemma wt_iterN Γ σ k F s : wt Γ k TN -> wt Γ F (TAr σ σ) -> wt Γ s σ -> wt Γ (iterN σ k F s) σ.
Proof.
  intros Hk HF Hs. unfold iterN, Kt.
  econstructor; [ econstructor; [ econstructor; [ constructor | exact Hk ] | exact Hs ] | ].
  econstructor; [ constructor | exact HF ].
Qed.

Lemma fvb_iterN j σ k F s : fvb j k -> fvb j F -> fvb j s -> fvb j (iterN σ k F s).
Proof. intros. simpl. tauto. Qed.

Lemma star_iterN σ k k' F s : star k k' -> star (iterN σ k F s) (iterN σ k' F s).
Proof. intro H. unfold iterN. apply star_app_l, star_app_l, star_app_r, H. Qed.

(** *** The recursor on trees *)

Lemma wt_roapp Γ C u a b : wt Γ u TO -> wt Γ a C -> wt Γ b (GO C) -> wt Γ (roapp C u a b) C.
Proof.
  intros Hu Ha Hb. unfold roapp.
  econstructor; [ econstructor; [ econstructor; [ constructor | exact Hu ] | exact Ha ] | exact Hb ].
Qed.

Lemma tsub_roapp ρ C u a b : tsub ρ (roapp C u a b) = roapp C (tsub ρ u) (tsub ρ a) (tsub ρ b).
Proof. reflexivity. Qed.

Lemma fvb_roapp j C u a b : fvb j u -> fvb j a -> fvb j b -> fvb j (roapp C u a b).
Proof. intros. simpl. tauto. Qed.

Lemma typing_roapp C u a b : typing [] u TO -> typing [] a C -> typing [] b (GO C) ->
  typing [] (roapp C u a b) C.
Proof.
  intros Hu Ha Hb. unfold roapp.
  econstructor; [ econstructor; [ econstructor; [ constructor | exact Hu ] | exact Ha ] | exact Hb ].
Qed.

Lemma roapp_star C u u' a b : star u u' -> star (roapp C u a b) (roapp C u' a b).
Proof. intro H. unfold roapp. apply star_app_l, star_app_l, star_app_r, H. Qed.

Lemma roapp_ZO C a b : star (roapp C ZOc a b) a.
Proof. apply star_one, st_RO0. Qed.

Lemma roapp_Sup C F a b : star (roapp C (SupT F) a b) (rostep C F a b).
Proof. apply star_one, st_ROS. Qed.

Lemma rfapp_num C F a b n : star (app TN (rfapp C F a b) (num n)) (roapp C (app TN F (num n)) a b).
Proof. apply star_one. eapply st_RF, is_num_num. Qed.

(** ** Ordinal arithmetic on trees *)

Lemma wt_SupT Γ F : wt Γ F (TAr TN TO) -> wt Γ (SupT F) TO.
Proof. intro H. econstructor; [ constructor | exact H ]. Qed.

(** [λg. Sup]: the step that takes the supremum of the recursive values. *)
Definition STEPSUP : term := Kt (TAr (TAr TN TO) TO) (TAr TN TO) Supc.

Lemma typing_STEPSUP : typing [] STEPSUP (GO TO).
Proof. unfold STEPSUP, Kt, GO. repeat econstructor. Qed.

Create HintDb closed.
#[export] Hint Resolve typing_STEPSUP : closed.

(** [x + y], by recursion on [y]. *)
Definition plusT (x y:term) : term := roapp TO y x STEPSUP.

Lemma wt_plusT Γ x y : wt Γ x TO -> wt Γ y TO -> wt Γ (plusT x y) TO.
Proof. intros. apply wt_roapp; auto. apply typing_wt, typing_STEPSUP. Qed.

Lemma typing_plusT x y : typing [] x TO -> typing [] y TO -> typing [] (plusT x y) TO.
Proof.
  intros Hx Hy. unfold plusT, roapp.
  econstructor; [ econstructor; [ econstructor; [ constructor | exact Hy ] | exact Hx ] | ].
  apply typing_STEPSUP.
Qed.

Lemma fvb_SupT k F : fvb k F -> fvb k (SupT F).
Proof. intro H. simpl. auto. Qed.

Lemma fvb_typed k M A : typing [] M A -> fvb k M.
Proof. intro H. apply (typing_fvb _ _ H). Qed.

(** Closedness of terms built from closed pieces. *)
Ltac fvb_tac :=
  repeat match goal with
    | |- fvb _ (Lam _ _ _) => apply fvb_Lam
    | |- fvb _ (SupT _) => apply fvb_SupT
    | |- fvb _ (iterN _ _ _ _) => apply fvb_iterN
    | |- fvb _ (caseN _ _ _ _) => apply fvb_caseN
    | |- fvb _ (roapp _ _ _ _) => apply fvb_roapp
    | |- fvb _ (plusT _ _) => unfold plusT
    | |- fvb _ (Kt _ _ _) => unfold Kt
    | |- fvb _ (var _) => simpl; lia
    | |- fvb _ (app _ _ _) => split
    | |- fvb _ ?M => solve [ eapply fvb_typed; eauto with closed | simpl; exact Logic.I ]
    end.

Lemma plusT_height x : typing [] x TO -> forall y, typing [] y TO ->
  term_height x + term_height y ≤ term_height (plusT x y).
Proof.
  intro Hx. apply O_ind.
  - intros y y' Hs Hy IH.
    rewrite <- (term_height_star y y' Hs Hy).
    rewrite <- (term_height_star (plusT x y) (plusT x y')); [ exact IH | | ].
    + apply roapp_star, Hs.
    + apply typing_plusT; auto.
  - rewrite term_height_ZO.
    rewrite <- (term_height_star (plusT x ZOc) x); [ | apply roapp_ZO | apply typing_plusT; auto; constructor ].
    rewrite addOrd_zero_r. reflexivity.
  - intros F HF IH.
    set (r := rfapp TO F x STEPSUP).
    assert (Hr : typing [] r (TAr TN TO)) by (apply typing_rfapp; auto; apply typing_STEPSUP).
    assert (Hred : star (plusT x (SupT F)) (SupT r)).
    { eapply star_trans; [ apply roapp_Sup | ]. unfold rostep, STEPSUP, Kt.
      apply star_app_l. apply star_one. apply st_K. }
    rewrite <- (term_height_star _ _ Hred) by (apply typing_plusT; auto; apply typing_SupT; auto).
    rewrite (term_height_Sup _ F HF), (term_height_Sup _ r Hr).
    rewrite addOrd_unfold. apply lub_least.
    + eapply ord_le_trans; [ | apply (index_le (ord nat (fun n => term_height (app TN r (num n)))) 0%nat) ].
      change (term_height x ≤ term_height (app TN r (num 0))).
      rewrite <- (term_height_star (app TN r (num 0)) (plusT x (app TN F (num 0)))).
      * eapply ord_le_trans; [ apply addOrd_le1 | apply IH ].
      * apply rfapp_num.
      * econstructor; [ exact Hr | apply typing_num ].
    + apply sup_least. intro n. apply succ_least.
      change (term_height x + term_height (app TN F (num n)) <
              ord nat (fun n => term_height (app TN r (num n)))).
      eapply ord_le_lt_trans; [ apply (IH n) | ].
      rewrite (term_height_star (app TN r (num n)) (plusT x (app TN F (num n)))).
      * apply (index_lt (ord nat (fun n => term_height (app TN r (num n)))) n).
      * apply rfapp_num.
      * econstructor; [ exact Hr | apply typing_num ].
Qed.

(** [x·k], as the [k]-fold iterate of [· + x] from [0]. *)
Lemma iter_plus_height P x : typing [] x TO -> typing [] P (TAr TO TO) ->
  (forall acc, typing [] acc TO -> star (app TO P acc) (plusT acc x)) ->
  forall k, term_height x * natOrdSize k ≤ term_height (iterN TO (num k) P ZOc).
Proof.
  intros Hx HP HPx k. induction k as [|k IH].
  - rewrite mulOrd_unfold. apply sup_least. intros [].
  - assert (Hk : typing [] (iterN TO (num k) P ZOc) TO)
      by (apply typing_iterN; auto using typing_num; constructor).
    rewrite <- (term_height_star (iterN TO (num (S k)) P ZOc) (plusT (iterN TO (num k) P ZOc) x)).
    + rewrite mulOrd_unfold. apply sup_least. intros []. cbn [natOrdSize ordSize succOrd].
      eapply ord_le_trans; [ | apply plusT_height; auto ].
      apply addOrd_monotone; [ exact IH | reflexivity ].
    + eapply star_trans; [ apply iterN_S | apply HPx; exact Hk ].
    + apply typing_iterN; auto using typing_num. constructor.
Qed.

(** [x·ω = sup_n x·(n+1)]. *)
Definition MULWF : term :=
  Lam TO [] (SupT (Lam TN [TO] (iterN TO (app TN Suc (var 0))
                                  (Lam TO [TN; TO] (plusT (var 0) (var 2))) ZOc))).

Lemma wt_MULWF Γ : wt Γ MULWF (TAr TO TO).
Proof.
  apply typing_wt, typing_of_wt.
  - apply wt_Lam, wt_SupT, wt_Lam, wt_iterN.
    + econstructor; [ constructor | apply wt_var'; reflexivity ].
    + apply wt_Lam, wt_plusT; apply wt_var'; reflexivity.
    + constructor.
  - unfold MULWF. fvb_tac.
Qed.

Lemma typing_MULWF : typing [] MULWF (TAr TO TO).
Proof.
  apply typing_of_wt; [ apply wt_MULWF | ]. unfold MULWF. fvb_tac.
Qed.
#[export] Hint Resolve typing_MULWF : closed.


Lemma MULWF_height x : typing [] x TO -> term_height x * ω ≤ term_height (app TO MULWF x).
Proof.
  intro Hx.
  set (G := tsub (ins 0 x var) (Lam TN [TO] (iterN TO (app TN Suc (var 0))
                                    (Lam TO [TN; TO] (plusT (var 0) (var 2))) ZOc))).
  assert (HG : typing [] G (TAr TN TO)).
  { unfold G. apply (typing_inst [TO]).
    - apply wt_Lam, wt_iterN.
      + econstructor; [ constructor | apply wt_var'; reflexivity ].
      + apply wt_Lam, wt_plusT; apply wt_var'; reflexivity.
      + constructor.
    - fvb_tac.
    - intros [|i] Hi; [ exact Hx | simpl in Hi; lia ]. }
  assert (Hred : star (app TO MULWF x) (SupT G)) by apply beta.
  rewrite <- (term_height_star _ _ Hred) by (econstructor; [ apply typing_MULWF | exact Hx ]).
  rewrite (term_height_Sup _ G HG).
  rewrite mulOrd_unfold. apply sup_least. intro n.
  set (P := tsub (ins 0 (num n) (ins 0 x var)) (Lam TO [TN; TO] (plusT (var 0) (var 2)))).
  assert (HP : typing [] P (TAr TO TO)).
  { unfold P. apply (typing_inst [TN; TO]).
    - apply wt_Lam, wt_plusT; apply wt_var'; reflexivity.
    - fvb_tac.
    - intros [|[|i]] Hi; [ apply typing_num | exact Hx | simpl in Hi; lia ]. }
  assert (HPx : forall acc, typing [] acc TO -> star (app TO P acc) (plusT acc x)).
  { intros acc Hacc. unfold P. eapply star_trans; [ apply star_Lam | ]. apply star_refl. }
  assert (Hn : star (app TN G (num n)) (iterN TO (num (S n)) P ZOc)).
  { unfold G. eapply star_trans; [ apply star_Lam | ]. apply star_refl. }
  eapply ord_le_trans; [ | apply (index_le (ord nat (fun n => term_height (app TN G (num n)))) n) ].
  change (term_height x * natOrdSize n + term_height x ≤ term_height (app TN G (num n))).
  rewrite <- (term_height_star _ _ Hn) by (econstructor; [ exact HG | apply typing_num ]).
  eapply ord_le_trans; [ | apply (iter_plus_height P x Hx HP HPx (S n)) ].
  rewrite (mulOrd_unfold _ (natOrdSize (S n))). simpl natOrdSize.
  apply (sup_le unit (fun _ => term_height x * natOrdSize n + term_height x) tt).
Qed.

(** [ω^x], by recursion on [x]: [ω^0 = 1] and [ω^(sup_n x_n+1) = sup_n ω^{x_n}·ω]. *)
Definition ONE : term := SupT (Kt TO TN ZOc).

Lemma typing_ONE : typing [] ONE TO.
Proof. unfold ONE, Kt. repeat econstructor. Qed.
#[export] Hint Resolve typing_ONE : closed.


Definition STEPEXP : term :=
  Lam (TAr TN TO) [] (Lam (TAr TN TO) [TAr TN TO]
    (SupT (Lam TN [TAr TN TO; TAr TN TO] (app TO MULWF (app TN (var 1) (var 0)))))).

Lemma typing_STEPEXP : typing [] STEPEXP (GO TO).
Proof.
  apply typing_of_wt.
  - apply wt_Lam, wt_Lam, wt_SupT, wt_Lam. econstructor; [ apply wt_MULWF | ].
    econstructor; apply wt_var'; reflexivity.
  - pose proof typing_MULWF. unfold STEPEXP. fvb_tac.
Qed.
#[export] Hint Resolve typing_STEPEXP : closed.


Definition EXPW : term := Lam TO [] (roapp TO (var 0) ONE STEPEXP).

Lemma typing_EXPW : typing [] EXPW (TAr TO TO).
Proof.
  apply typing_of_wt.
  - apply wt_Lam, wt_roapp; [ apply wt_var'; reflexivity | apply typing_wt, typing_ONE
                            | apply typing_wt, typing_STEPEXP ].
  - pose proof typing_ONE. pose proof typing_STEPEXP. unfold EXPW. fvb_tac.
Qed.
#[export] Hint Resolve typing_EXPW : closed.


Lemma height_ONE : 1 ≤ term_height ONE.
Proof.
  unfold ONE, SupT. rewrite term_height_Sup by (unfold Kt; repeat econstructor).
  apply succ_least. eapply ord_le_lt_trans; [ apply zero_least | ].
  apply (index_lt (ord nat (fun n => term_height (app TN (Kt TO TN ZOc) (num n)))) 0%nat).
Qed.

Lemma EXPW_beta u : star (app TO EXPW u) (roapp TO u ONE STEPEXP).
Proof.
  eapply star_trans; [ apply beta | ]. rewrite tsub_roapp.
  rewrite (typing_closed _ _ typing_ONE), (typing_closed _ _ typing_STEPEXP).
  apply star_refl.
Qed.

Theorem Maj_EXPW : Maj EXPW powOmega.
Proof.
  split; [ apply typing_EXPW | ].
  intros u Hu.
  rewrite <- (term_height_star (app TO EXPW u) (roapp TO u ONE STEPEXP));
    [ | apply EXPW_beta | econstructor; [ apply typing_EXPW | exact Hu ] ].
  revert u Hu. apply O_ind.
  - intros u u' Hs Hu IH.
    rewrite <- (term_height_star u u' Hs Hu).
    rewrite <- (term_height_star (roapp TO u ONE STEPEXP) (roapp TO u' ONE STEPEXP)); [ exact IH | | ].
    + apply roapp_star, Hs.
    + apply typing_of_wt; [ apply wt_roapp; [ apply typing_wt; auto | apply typing_wt, typing_ONE
                                                | apply typing_wt, typing_STEPEXP ] | ].
      pose proof typing_ONE. pose proof typing_STEPEXP. fvb_tac.
  - rewrite term_height_ZO.
    rewrite <- (term_height_star _ _ (roapp_ZO TO ONE STEPEXP)).
    + unfold powOmega. rewrite expOrd_unfold. apply lub_least; [ apply height_ONE | ].
      apply sup_least. intros [].
    + apply typing_roapp; [ constructor | apply typing_ONE | apply typing_STEPEXP ].
  - intros F HF IH.
    set (r := rfapp TO F ONE STEPEXP).
    assert (Hr : typing [] r (TAr TN TO))
      by (apply typing_rfapp; auto using typing_ONE, typing_STEPEXP).
    set (G := tsub (ins 0 r (ins 0 F var))
                (Lam TN [TAr TN TO; TAr TN TO] (app TO MULWF (app TN (var 1) (var 0))))).
    assert (HG : typing [] G (TAr TN TO)).
    { unfold G. apply (typing_inst [TAr TN TO; TAr TN TO]).
      - apply wt_Lam. econstructor; [ apply wt_MULWF | ]. econstructor; apply wt_var'; reflexivity.
      - fvb_tac.
      - intros [|[|i]] Hi; [ exact Hr | exact HF | simpl in Hi; lia ]. }
    assert (Hred : star (roapp TO (SupT F) ONE STEPEXP) (SupT G)).
    { eapply star_trans; [ apply roapp_Sup | ]. unfold rostep.
      eapply star_trans; [ apply star_app_l, beta | ].
      eapply star_trans; [ apply (star_Lam _ _ _ (ins 0 F var)) | ]. apply star_refl. }
    rewrite <- (term_height_star _ _ Hred)
      by (apply typing_roapp; [ apply typing_SupT; exact HF | apply typing_ONE | apply typing_STEPEXP ]).
    destruct (term_height_Sup (TAr TN TO) F HF) as [HF1 _].
    destruct (term_height_Sup (TAr TN TO) G HG) as [_ HG2].
    unfold powOmega. eapply ord_le_trans; [ apply expOrd_monotone, HF1 | ].
    eapply ord_le_trans; [ | apply HG2 ].
    rewrite expOrd_unfold. apply lub_least.
    + apply succ_least. eapply ord_le_lt_trans; [ apply zero_least | ].
      apply (index_lt (ord nat (fun n => term_height (app TN G (num n)))) 0%nat).
    + apply sup_least. intro n.
      change (expOrd ω (term_height (app TN F (num n))) * ω ≤
              ord nat (fun n => term_height (app TN G (num n)))).
      eapply ord_le_trans; [ | apply (index_le (ord nat (fun n => term_height (app TN G (num n)))) n) ].
      change (expOrd ω (term_height (app TN F (num n))) * ω ≤ term_height (app TN G (num n))).
      assert (Hrn : typing [] (app TN r (num n)) TO) by (econstructor; [ exact Hr | apply typing_num ]).
      assert (HGn : star (app TN G (num n)) (app TO MULWF (app TN r (num n)))).
      { unfold G. eapply star_trans; [ apply star_Lam | ]. apply star_refl. }
      rewrite <- (term_height_star _ _ HGn) by (econstructor; [ exact HG | apply typing_num ]).
      eapply ord_le_trans; [ | apply MULWF_height, Hrn ].
      apply mulOrd_monotone1.
      rewrite <- (term_height_star (app TN r (num n)) _ (rfapp_num TO F ONE STEPEXP n)) by exact Hrn.
      apply IH.
Qed.
