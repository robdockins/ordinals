From Stdlib Require Import Arith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
From Stdlib Require Import Wellfounded.
Import ListNotations.

From Ordinal Require Import Analysis.SystemTO.
From Ordinal Require Defs.
From Ordinal Require Analysis.HowardMeasure.

Open Scope nat_scope.

(** * Terms of T_O with free variables

    Substitution, typing in a context, bracket abstraction ([lam_at]),
    evaluation of closed terms of type [N] ([holds], [T_eval]), and
    arithmetic as terms.  Used by the functional interpretation
    ([DialecticaO]) and by the lower bound ([HowardLower*]).  Evaluation
    rests on strong normalization of T_O ([HowardMeasure]). *)

(** ** Terms with free variables

    Terms of T have no binders, so substitution is a plain map over the
    variables. *)

Fixpoint tsub (ρ:nat -> term) (M:term) : term :=
  match M with
  | var i => ρ i
  | app A M N => app A (tsub ρ M) (tsub ρ N)
  | _ => M
  end.

Lemma tsub_ext ρ ρ' M : (forall i, ρ i = ρ' i) -> tsub ρ M = tsub ρ' M.
Proof. intro H. induction M; simpl; f_equal; auto. Qed.

Lemma tsub_comp σ ρ M : tsub σ (tsub ρ M) = tsub (fun i => tsub σ (ρ i)) M.
Proof. induction M; simpl; f_equal; auto. Qed.

Lemma tsub_num ρ n : tsub ρ (num n) = num n.
Proof. induction n; simpl; f_equal; auto. Qed.

Fixpoint prepend {X:Type} (l:list X) (f:nat -> X) (i:nat) : X :=
  match l, i with
  | [], _ => f i
  | a :: _, O => a
  | _ :: l, S i => prepend l f i
  end.

Lemma prepend_lt {X} (l:list X) f i d : i < length l -> prepend l f i = nth i l d.
Proof.
  revert i. induction l as [|a l IH]; intros i Hi; simpl in *; [lia|].
  destruct i; auto. apply IH. lia.
Qed.

Lemma prepend_ge {X} (l:list X) f j : prepend l f (length l + j) = f j.
Proof. induction l; simpl; auto. Qed.

Lemma prepend_ge' {X} (l:list X) f i : length l <= i -> prepend l f i = f (i - length l).
Proof. intro H. replace i with (length l + (i - length l)) at 1 by lia. apply prepend_ge. Qed.

Lemma prepend_app {X} (l1 l2:list X) f i : prepend (l1 ++ l2) f i = prepend l1 (prepend l2 f) i.
Proof. revert i. induction l1; intro i; simpl; auto. destruct i; auto. Qed.

(** Typing with a context that assigns a type to every variable. *)
Inductive wt (Γ:nat -> ty) : term -> ty -> Prop :=
| wt_var i : wt Γ (var i) (Γ i)
| wt_K A B : wt Γ (Kc A B) (TAr A (TAr B A))
| wt_S A B C : wt Γ (Sc A B C) (TAr (TAr A (TAr B C)) (TAr (TAr A B) (TAr A C)))
| wt_Z : wt Γ Zc TN
| wt_Suc : wt Γ Suc (TAr TN TN)
| wt_R C : wt Γ (Rc C) (TAr TN (TAr C (TAr (TAr TN (TAr C C)) C)))
| wt_P A B : wt Γ (Pc A B) (TAr A (TAr B (TPr A B)))
| wt_P1 A B : wt Γ (P1c A B) (TAr (TPr A B) A)
| wt_P2 A B : wt Γ (P2c A B) (TAr (TPr A B) B)
| wt_ZO : wt Γ ZOc TO
| wt_Sup : wt Γ Supc (TAr (TAr TN TO) TO)
| wt_RO C : wt Γ (ROc C) (ROty C)
| wt_RF C : wt Γ (RFc C) (RFty C)
| wt_app A B M N : wt Γ M (TAr A B) -> wt Γ N A -> wt Γ (app A M N) B.

Lemma wt_var' Γ i A : Γ i = A -> wt Γ (var i) A.
Proof. intros <-. constructor. Qed.

Lemma wt_tsub Γ Δ ρ M A : wt Γ M A -> (forall i, wt Δ (ρ i) (Γ i)) -> wt Δ (tsub ρ M) A.
Proof. intros H Hρ. induction H; simpl; eauto using wt. Qed.

Lemma wt_typing Γ ρ M A : wt Γ M A -> (forall i, typing [] (ρ i) (Γ i)) -> typing [] (tsub ρ M) A.
Proof. intros H Hρ. induction H; simpl; eauto using typing. Qed.

Lemma typing_wt M A : typing [] M A -> forall Γ, wt Γ M A.
Proof.
  intros H Γ. induction H; eauto using wt.
  destruct x; discriminate.
Qed.

Lemma typing_closed M A : typing [] M A -> forall ρ, tsub ρ M = M.
Proof.
  intros H ρ. induction H; simpl; auto.
  - destruct x; discriminate.
  - f_equal; auto.
Qed.

Lemma prepend_typing (xs:list term) (Ts:list ty) (ns:nat -> term) (f:nat -> ty) :
  Forall2 (fun x T => typing [] x T) xs Ts -> (forall j, typing [] (ns j) (f j)) ->
  forall i, typing [] (prepend xs ns i) (prepend Ts f i).
Proof. intros H Hn. induction H; intro i; simpl; auto. destruct i; auto. Qed.

(** ** Bracket abstraction *)

Fixpoint infer (Γ:nat -> ty) (M:term) : option ty :=
  match M with
  | var i => Some (Γ i)
  | Kc A B => Some (TAr A (TAr B A))
  | Sc A B C => Some (TAr (TAr A (TAr B C)) (TAr (TAr A B) (TAr A C)))
  | Zc => Some TN
  | Suc => Some (TAr TN TN)
  | Rc C => Some (TAr TN (TAr C (TAr (TAr TN (TAr C C)) C)))
  | Pc A B => Some (TAr A (TAr B (TPr A B)))
  | P1c A B => Some (TAr (TPr A B) A)
  | P2c A B => Some (TAr (TPr A B) B)
  | ZOc => Some TO
  | Supc => Some (TAr (TAr TN TO) TO)
  | ROc C => Some (ROty C)
  | RFc C => Some (RFty C)
  | app _ M _ => match infer Γ M with Some (TAr _ B) => Some B | _ => None end
  end.

Lemma infer_wt Γ M A : wt Γ M A -> infer Γ M = Some A.
Proof. induction 1; simpl; auto. rewrite IHwt1. reflexivity. Qed.

Definition tyof (Γ:nat -> ty) (M:term) : ty :=
  match infer Γ M with Some A => A | None => TN end.

(** [Kt T A M = λ_:A. M] and the identity [I]. *)
Definition Kt (T A:ty) (M:term) : term := app T (Kc T A) M.

Definition It (A:ty) : term :=
  app (TAr A (TAr A A)) (app (TAr A (TAr (TAr A A) A)) (Sc A (TAr A A) A) (Kc A (TAr A A))) (Kc A A).

Definition rem (j:nat) (Γ:nat -> ty) : nat -> ty :=
  fun i => if i <? j then Γ i else Γ (S i).

Definition ins {X:Type} (j:nat) (a:X) (f:nat -> X) : nat -> X :=
  fun i => if i <? j then f i else if i =? j then a else f (pred i).

(** [lam_at Γ j M] abstracts the variable [j] of [M]. *)
Fixpoint lam_at (Γ:nat -> ty) (j:nat) (M:term) : term :=
  match M with
  | var i => if i =? j then It (Γ j) else Kt (Γ i) (Γ j) (var (if i <? j then i else pred i))
  | app B P Q =>
      app (TAr (Γ j) B) (app (TAr (Γ j) (TAr B (tyof Γ M))) (Sc (Γ j) B (tyof Γ M)) (lam_at Γ j P))
          (lam_at Γ j Q)
  | _ => Kt (tyof Γ M) (Γ j) M
  end.

Lemma wt_It Γ A : wt Γ (It A) (TAr A A).
Proof. unfold It. repeat econstructor. Qed.

Lemma wt_Kt Γ T A M : wt Γ M T -> wt Γ (Kt T A M) (TAr A T).
Proof. intro H. unfold Kt. repeat econstructor. exact H. Qed.

Lemma wt_lam_at Γ j M T : wt Γ M T -> wt (rem j Γ) (lam_at Γ j M) (TAr (Γ j) T).
Proof.
  induction 1 as [i | | | | | | | | | | | | | A B M N HM IHM HN IHN]; simpl;
    try (apply wt_Kt; unfold tyof; simpl; constructor).
  - destruct (Nat.eqb_spec i j) as [->|Hij]; [apply wt_It|].
    apply wt_Kt, wt_var'. unfold rem.
    destruct (Nat.ltb_spec i j) as [Hlt|Hge]; cbv beta iota.
    + assert (E : (i <? j) = true) by (apply Nat.ltb_lt; auto). rewrite E. reflexivity.
    + assert (E : (pred i <? j) = false) by (apply Nat.ltb_ge; lia). rewrite E. f_equal. lia.
  - unfold tyof. rewrite (infer_wt _ _ _ (wt_app _ _ _ _ _ HM HN)).
    econstructor; [econstructor; [constructor | exact IHM] | exact IHN].
Qed.

Lemma star_It X A N : star (app X (It A) N) N.
Proof.
  unfold It. eapply star_step; [apply st_S|]. eapply star_step; [apply st_K|]. apply star_refl.
Qed.

Lemma star_lam_at Γ j M : forall ρ X N, star (app X (tsub ρ (lam_at Γ j M)) N) (tsub (ins j N ρ) M).
Proof.
  induction M as [i| | | | | | | | | | | | |B P IHP Q IHQ]; intros ρ X N; simpl;
    try (eapply star_step; [apply st_K | apply star_refl]).
  - unfold ins. destruct (Nat.eqb_spec i j) as [->|Hij].
    + rewrite Nat.ltb_irrefl. apply star_It.
    + simpl. eapply star_step; [apply st_K|].
      destruct (Nat.ltb_spec i j).
      * apply star_refl.
      * destruct (Nat.eqb_spec i j); [lia|].
        destruct (Nat.ltb_spec (pred i) j); [lia|]. apply star_refl.
  - eapply star_step; [apply st_S|]. apply star_app; auto.
Qed.

Lemma star_tsub ρ ρ' M : (forall i, star (ρ i) (ρ' i)) -> star (tsub ρ M) (tsub ρ' M).
Proof. intro H. induction M; simpl; auto using star_refl, star_app. Qed.

(** ** Evaluation

    A closed term of type [N] is read as true when it reduces to [0]. *)

Definition holds (M:term) : Prop := star M (num 0).

Lemma num_inj n m : num n = num m -> n = m.
Proof. intro H. apply (f_equal is_num) in H. rewrite !is_num_num in H. congruence. Qed.

Lemma star_from_num n N : star (num n) N -> N = num n.
Proof. apply star_normal. intros N' H. eapply num_normal; eauto. Qed.

Lemma star_num_unique M n m : star M (num n) -> star M (num m) -> n = m.
Proof.
  intros H1 H2. destruct (confluence _ _ _ H1 H2) as [P [HP1 HP2]].
  apply star_from_num in HP1. apply star_from_num in HP2. apply num_inj. congruence.
Qed.

Lemma evals_star M M' n : star M M' -> (star M (num n) <-> star M' (num n)).
Proof.
  intro H. split; intro Hn.
  - destruct (confluence _ _ _ H Hn) as [P [HP1 HP2]].
    apply star_from_num in HP2. subst. exact HP1.
  - eapply star_trans; eauto.
Qed.

Lemma holds_star M M' : star M M' -> (holds M <-> holds M').
Proof. apply evals_star. Qed.

Lemma T_eval M : typing [] M TN -> exists n, star M (num n).
Proof. intro H. destruct (HowardMeasure.T_value _ H) as [n [Hn _]]. eauto. Qed.

Lemma holds_dec M : typing [] M TN -> holds M \/ (exists m, star M (num (S m))).
Proof. intro H. destruct (T_eval _ H) as [[|m] Hm]; eauto. Qed.

Lemma not_holds M m : star M (num (S m)) -> ~ holds M.
Proof. intros H1 H2. pose proof (star_num_unique _ _ _ H1 H2). discriminate. Qed.

(** ** Pairs, definition by cases and arithmetic *)

Definition tpair (A B:ty) (a b:term) : term := app B (app A (Pc A B) a) b.
Definition pi1 (A B:ty) (M:term) : term := app (TPr A B) (P1c A B) M.
Definition pi2 (A B:ty) (M:term) : term := app (TPr A B) (P2c A B) M.

Lemma star_pi1 A B C D a b : star (pi1 A B (tpair C D a b)) a.
Proof. apply star_one, st_P1. Qed.

Lemma star_pi2 A B C D a b : star (pi2 A B (tpair C D a b)) b.
Proof. apply star_one, st_P2. Qed.

Lemma star_pi1' A B M a b C D : star M (tpair C D a b) -> star (pi1 A B M) a.
Proof. intro H. eapply star_trans; [apply star_app_r, H | apply star_pi1]. Qed.

Lemma star_pi2' A B M a b C D : star M (tpair C D a b) -> star (pi2 A B M) b.
Proof. intro H. eapply star_trans; [apply star_app_r, H | apply star_pi2]. Qed.

Lemma wt_tpair Γ A B a b : wt Γ a A -> wt Γ b B -> wt Γ (tpair A B a b) (TPr A B).
Proof. intros. unfold tpair. repeat econstructor; eauto. Qed.

Lemma wt_pi1 Γ A B M : wt Γ M (TPr A B) -> wt Γ (pi1 A B M) A.
Proof. intros. unfold pi1. repeat econstructor; eauto. Qed.

Lemma wt_pi2 Γ A B M : wt Γ M (TPr A B) -> wt Γ (pi2 A B M) B.
Proof. intros. unfold pi2. repeat econstructor; eauto. Qed.

(** [cond σ z a b] is [a] if [z = 0], and [b] otherwise. *)
Definition cond (σ:ty) (z a b:term) : term :=
  app (TAr TN (TAr σ σ)) (app σ (app TN (Rc σ) z) a) (Kt (TAr σ σ) TN (Kt σ σ b)).

Lemma wt_cond Γ σ z a b : wt Γ z TN -> wt Γ a σ -> wt Γ b σ -> wt Γ (cond σ z a b) σ.
Proof. intros. unfold cond, Kt. repeat econstructor; eauto. Qed.

Lemma cond_0 σ z a b : star z (num 0) -> star (cond σ z a b) a.
Proof.
  intro H. eapply star_trans; [apply star_app_l, star_app_l, star_app_r, H|].
  apply star_one, st_R0. reflexivity.
Qed.

Lemma cond_S σ z a b m : star z (num (S m)) -> star (cond σ z a b) b.
Proof.
  intro H. eapply star_trans; [apply star_app_l, star_app_l, star_app_r, H|].
  eapply star_step; [apply st_RS; apply is_num_num|].
  eapply star_step; [apply st_l, st_K|]. eapply star_step; [apply st_K|]. apply star_refl.
Qed.

Definition recN (y x g:term) : term := app (TAr TN (TAr TN TN)) (app TN (app TN (Rc TN) y) x) g.

Lemma wt_recN Γ y x g : wt Γ y TN -> wt Γ x TN -> wt Γ g (TAr TN (TAr TN TN)) -> wt Γ (recN y x g) TN.
Proof. intros. unfold recN. repeat econstructor; eauto. Qed.

Lemma recN_star y y' x x' g : star y y' -> star x x' -> star (recN y x g) (recN y' x' g).
Proof. intros. unfold recN. apply star_app_l, star_app; auto. apply star_app_r. auto. Qed.

Lemma recN_0 x g : star (recN (num 0) x g) x.
Proof. apply star_one, st_R0. reflexivity. Qed.

Lemma recN_S n x f : star (recN (num (S n)) x (Kt (TAr TN TN) TN f))
                            (app TN f (recN (num n) x (Kt (TAr TN TN) TN f))).
Proof.
  eapply star_step; [apply st_RS; apply is_num_num|].
  eapply star_step; [apply st_l, st_K|]. apply star_refl.
Qed.

Definition addT (x y:term) : term := recN y x (Kt (TAr TN TN) TN Suc).

Definition TN0 : nat -> ty := fun _ => TN.

(** [ADDR x w = w + x], [PREDF n = n - 1]. *)
Definition ADDR : term := lam_at TN0 0 (lam_at TN0 0 (addT (var 0) (var 1))).
Definition predT (n:term) : term := recN n Zc (Kc TN TN).
Definition PREDF : term := lam_at TN0 0 (predT (var 0)).

Definition mulT (x y:term) : term := recN y Zc (Kt (TAr TN TN) TN (app TN ADDR x)).
Definition subT (x y:term) : term := recN y x (Kt (TAr TN TN) TN PREDF).
Definition eqT (x y:term) : term := addT (subT x y) (subT y x).

Lemma wt_addT Γ x y : wt Γ x TN -> wt Γ y TN -> wt Γ (addT x y) TN.
Proof. intros. unfold addT, Kt. apply wt_recN; repeat econstructor; auto. Qed.

Lemma wt_ext Γ Δ M A : (forall i, Γ i = Δ i) -> wt Γ M A -> wt Δ M A.
Proof. intros E H. induction H; try rewrite E; eauto using wt. Qed.

Lemma tsub_id M : tsub var M = M.
Proof. induction M; simpl; f_equal; auto. Qed.

(** Closed terms typed in [TN0] are typed everywhere. *)
Lemma wt_TN0_closed Γ M A : wt TN0 M A -> (forall ρ, tsub ρ M = M) -> wt Γ M A.
Proof.
  intros H Hc. rewrite <- (Hc (fun _ => Zc)). apply typing_wt.
  apply (wt_typing TN0); auto. intro. constructor.
Qed.

Lemma wt_ADDR Γ : wt Γ ADDR (TAr TN (TAr TN TN)).
Proof.
  apply wt_TN0_closed; [|reflexivity].
  apply (wt_ext (rem 0 TN0)); [reflexivity|]. apply wt_lam_at.
  apply (wt_ext (rem 0 TN0)); [reflexivity|]. apply wt_lam_at.
  apply wt_addT; constructor.
Qed.

Lemma wt_predT Γ n : wt Γ n TN -> wt Γ (predT n) TN.
Proof. intros. unfold predT. apply wt_recN; repeat constructor; auto. Qed.

Lemma wt_PREDF Γ : wt Γ PREDF (TAr TN TN).
Proof.
  apply wt_TN0_closed; [|reflexivity].
  apply (wt_ext (rem 0 TN0)); [reflexivity|]. apply wt_lam_at.
  apply wt_predT; constructor.
Qed.

Lemma wt_mulT Γ x y : wt Γ x TN -> wt Γ y TN -> wt Γ (mulT x y) TN.
Proof.
  intros. unfold mulT, Kt. apply wt_recN; [auto | constructor |].
  eapply wt_app; [constructor | eapply wt_app; [apply wt_ADDR | auto]].
Qed.

Lemma wt_subT Γ x y : wt Γ x TN -> wt Γ y TN -> wt Γ (subT x y) TN.
Proof.
  intros. unfold subT, Kt. apply wt_recN; auto.
  eapply wt_app; [constructor | apply wt_PREDF].
Qed.

Lemma wt_eqT Γ x y : wt Γ x TN -> wt Γ y TN -> wt Γ (eqT x y) TN.
Proof. intros. unfold eqT. apply wt_addT; apply wt_subT; auto. Qed.

(** Their values. *)
Lemma addT_num m k : star (addT (num m) (num k)) (num (m + k)).
Proof.
  induction k as [|k IH].
  - rewrite Nat.add_0_r. apply recN_0.
  - eapply star_trans; [apply recN_S|]. rewrite Nat.add_succ_r. apply star_app_r, IH.
Qed.

Lemma addT_eval x y m k : star x (num m) -> star y (num k) -> star (addT x y) (num (m + k)).
Proof. intros. eapply star_trans; [apply recN_star; eauto | apply addT_num]. Qed.

Lemma ADDR_eval X Y x w : star (app X (app Y ADDR x) w) (addT w x).
Proof.
  rewrite <- (tsub_id ADDR). unfold ADDR.
  eapply star_trans; [apply star_app_l, star_lam_at|].
  apply (star_lam_at TN0 0 (addT (var 0) (var 1))).
Qed.

Lemma mulT_num m k : star (mulT (num m) (num k)) (num (m * k)).
Proof.
  induction k as [|k IH].
  - rewrite Nat.mul_0_r. apply recN_0.
  - eapply star_trans; [apply recN_S|]. eapply star_trans; [apply ADDR_eval|].
    rewrite Nat.mul_succ_r. apply addT_eval; [exact IH | apply star_refl].
Qed.

Lemma mulT_eval x y m k : star x (num m) -> star y (num k) -> star (mulT x y) (num (m * k)).
Proof.
  intros Hx Hy. unfold mulT. eapply star_trans; [apply recN_star; [exact Hy | apply star_refl]|].
  eapply star_trans; [|apply mulT_num]. unfold mulT, recN, Kt.
  apply star_app_r, star_app_r, star_app_r, Hx.
Qed.

Lemma predT_num n : star (predT (num n)) (num (pred n)).
Proof.
  destruct n as [|n].
  - apply recN_0.
  - eapply star_step; [apply st_RS; apply is_num_num|].
    eapply star_step; [apply st_K|]. apply star_refl.
Qed.

Lemma PREDF_eval X x n : star x (num n) -> star (app X PREDF x) (num (pred n)).
Proof.
  intro H. rewrite <- (tsub_id PREDF). unfold PREDF.
  eapply star_trans; [apply (star_lam_at TN0 0 (predT (var 0)) var)|].
  simpl. eapply star_trans; [apply recN_star; [exact H | apply star_refl] | apply predT_num].
Qed.

Lemma subT_num m k : star (subT (num m) (num k)) (num (m - k)).
Proof.
  induction k as [|k IH].
  - rewrite Nat.sub_0_r. apply recN_0.
  - eapply star_trans; [apply recN_S|]. eapply star_trans; [apply PREDF_eval, IH|].
    replace (m - S k) with (pred (m - k)) by lia. apply star_refl.
Qed.

Lemma subT_eval x y m k : star x (num m) -> star y (num k) -> star (subT x y) (num (m - k)).
Proof. intros. eapply star_trans; [apply recN_star; eauto | apply subT_num]. Qed.

Lemma eqT_eval x y m k : star x (num m) -> star y (num k) ->
  exists d, star (eqT x y) (num d) /\ (d = 0 <-> m = k).
Proof.
  intros Hx Hy. exists ((m - k) + (k - m)). split; [|lia].
  apply addT_eval; apply subT_eval; auto.
Qed.

Lemma typing_pi1 A B M : typing [] M (TPr A B) -> typing [] (pi1 A B M) A.
Proof. intro. unfold pi1. repeat econstructor. auto. Qed.

Lemma typing_pi2 A B M : typing [] M (TPr A B) -> typing [] (pi2 A B M) B.
Proof. intro. unfold pi2. repeat econstructor. auto. Qed.

(** Reduction is stable under substitution. *)
Lemma is_num_tsub ρ t n : is_num t = Some n -> is_num (tsub ρ t) = Some n.
Proof. intro H. rewrite (is_num_spec _ _ H), tsub_num. apply is_num_num. Qed.

Lemma step_tsub ρ M M' : step M M' -> step (tsub ρ M) (tsub ρ M').
Proof.
  induction 1; try (unfold rostep, rfapp, roapp); cbn [tsub]; try (constructor; auto; fail).
  - apply st_R0. apply is_num_tsub; auto.
  - rewrite !tsub_num. apply st_RS. apply is_num_tsub; auto.
  - refine (st_RF _ _ _ _ _ _ _ _ _ _ _). apply is_num_tsub; eassumption.
Qed.

Lemma star_tsub' ρ M M' : star M M' -> star (tsub ρ M) (tsub ρ M').
Proof.
  induction 1; [ apply star_refl | ]. eapply star_step; [ apply step_tsub; eauto | auto ].
Qed.

(** ** Open reduction

    The recursors of T_O fire only on numerals.  For equations with free
    variables, [ostep] also fires [R] on a successor [Suc t] and [Rf] on
    any argument.  On closed terms such a step has a common reduct with
    ordinary reduction, since the argument evaluates to a numeral
    ([ostep_join]). *)

Inductive ostep : term -> term -> Prop :=
| os_step M M' : step M M' -> ostep M M'
| os_RS C X Y W t a b :
    ostep (app W (app Y (app X (Rc C) (app TN Suc t)) a) b)
          (app C (app TN b t) (app (TAr TN (TAr C C)) (app C (app TN (Rc C) t) a) b))
| os_RF C X Y W f a b n :
    ostep (app TN (app W (app Y (app X (RFc C) f) a) b) n) (roapp C (app TN f n) a b)
| os_l A M M' N : ostep M M' -> ostep (app A M N) (app A M' N)
| os_r A M N N' : ostep N N' -> ostep (app A M N) (app A M N').

Lemma ostep_tsub ρ M M' : ostep M M' -> ostep (tsub ρ M) (tsub ρ M').
Proof.
  induction 1; cbn [tsub].
  - apply os_step, step_tsub, H.
  - apply os_RS.
  - unfold roapp. cbn [tsub]. apply (os_RF _ _ _ _ (tsub ρ f) (tsub ρ a) (tsub ρ b) (tsub ρ n)).
  - apply os_l; auto.
  - apply os_r; auto.
Qed.

Lemma ostep_join M M' A : ostep M M' -> typing [] M A -> exists N, star M N /\ star M' N.
Proof.
  intro H. revert A. induction H; intros T HT.
  - exists M'. split; [ apply star_one, H | apply star_refl ].
  - apply typing_app in HT as [HT1 _]. apply typing_app in HT1 as [HT2 _].
    apply typing_app in HT2 as [_ Ht]. apply typing_app in Ht as [_ Ht].
    destruct (T_eval _ Ht) as [k Hk].
    exists (app C (app TN b (num k)) (app (TAr TN (TAr C C)) (app C (app TN (Rc C) (num k)) a) b)).
    split.
    + eapply star_trans; [ apply star_app_l, star_app_l, star_app_r, star_app_r, Hk | ].
      apply star_one. apply (st_RS _ _ _ _ _ k). apply (is_num_num (S k)).
    + apply star_app; [ apply star_app_r, Hk | ].
      apply star_app_l, star_app_l, star_app_r, Hk.
  - apply typing_app in HT as [_ Hn]. destruct (T_eval _ Hn) as [k Hk].
    exists (roapp C (app TN f (num k)) a b). split.
    + eapply star_trans; [ apply star_app_r, Hk | ]. apply star_one. eapply st_RF, is_num_num.
    + unfold roapp. apply star_app_l, star_app_l, star_app_r, star_app_r, Hk.
  - apply typing_app in HT as [HM _]. destruct (IHostep _ HM) as [P [H1 H2]].
    exists (app A P N). split; apply star_app_l; auto.
  - apply typing_app in HT as [_ HN]. destruct (IHostep _ HN) as [P [H1 H2]].
    exists (app A M P). split; apply star_app_r; auto.
Qed.

(** An open step preserves the value of a closed term of type [N]. *)
Lemma ostep_value M M' k : ostep M M' -> typing [] M TN -> star M' (num k) -> star M (num k).
Proof.
  intros H HT Hk. destruct (ostep_join _ _ _ H HT) as [P [H1 H2]].
  destruct (confluence _ _ _ H2 Hk) as [Q [HQ1 HQ2]].
  apply star_from_num in HQ2. subst Q. eapply star_trans; eauto.
Qed.

Lemma ostep_SR Γ M M' A : ostep M M' -> typing Γ M A -> typing Γ M' A.
Proof.
  intro H. revert A. induction H; intros T HT.
  - eapply subject_reduction; eauto.
  - apply typing_app in HT as [H1 Hb]. apply typing_app in H1 as [H1 Ha].
    apply typing_app in H1 as [H1 Ht]. inversion H1; subst.
    apply typing_app in Ht as [_ Ht].
    econstructor; [econstructor; [exact Hb | exact Ht]|].
    econstructor; [econstructor; [econstructor; [constructor | exact Ht] | exact Ha] | exact Hb].
  - apply typing_app in HT as [H1 Hn]. apply typing_app in H1 as [H1 Hb].
    apply typing_app in H1 as [H1 Ha]. apply typing_app in H1 as [H1 Hf].
    inversion H1; subst. apply typing_roapp; auto. econstructor; eauto.
  - apply typing_app in HT as [HM HN]. econstructor; eauto.
  - apply typing_app in HT as [HM HN]. econstructor; eauto.
Qed.

(** Chains of open steps. *)
Inductive ostar : term -> term -> Prop :=
| ostar_refl M : ostar M M
| ostar_step M N P : ostep M N -> ostar N P -> ostar M P.

Lemma ostar_trans M N P : ostar M N -> ostar N P -> ostar M P.
Proof. induction 1; intro HP; auto. econstructor; eauto. Qed.

Lemma ostar_of_star M N : star M N -> ostar M N.
Proof. induction 1; [ constructor | econstructor; [ apply os_step; eauto | auto ] ]. Qed.

Lemma ostar_one M N : ostep M N -> ostar M N.
Proof. intro H. econstructor; [ exact H | constructor ]. Qed.

Lemma ostar_app_l A M M' N : ostar M M' -> ostar (app A M N) (app A M' N).
Proof. induction 1; [ constructor | econstructor; [ apply os_l; eauto | auto ] ]. Qed.

Lemma ostar_app_r A M N N' : ostar N N' -> ostar (app A M N) (app A M N').
Proof. induction 1; [ constructor | econstructor; [ apply os_r; eauto | auto ] ]. Qed.

Lemma ostar_tsub ρ M M' : ostar M M' -> ostar (tsub ρ M) (tsub ρ M').
Proof. induction 1; [ constructor | econstructor; [ apply ostep_tsub; eauto | auto ] ]. Qed.

Lemma ostar_value M M' k : ostar M M' -> typing [] M TN -> star M' (num k) -> star M (num k).
Proof.
  induction 1; intros HT Hk; auto.
  apply (ostep_value M N k H HT). apply IHostar; [ eapply ostep_SR; eauto | exact Hk ].
Qed.
