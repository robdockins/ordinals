From Stdlib Require Import Arith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
From Stdlib Require Import Wellfounded.
Import ListNotations.

From Ordinal Require Import Analysis.SystemTO.
From Ordinal Require Import Analysis.HAO.
From Ordinal Require Defs.
From Ordinal Require Analysis.HowardMeasure.

Open Scope nat_scope.

(** * Consistency of HAO by Howard's functional interpretation

    Howard extends Gödel's functional interpretation to abstract
    constructive ordinals ("A system of abstract constructive ordinals",
    JSL 37, 1972): from a proof in [HAO] (Heyting arithmetic with tree
    ordinals, [HAO.v]) it extracts terms of T_O ([SystemTO]) realizing
    the Dialectica matrix.  This file follows [Dialectica.v], which does
    the same for Heyting arithmetic and T, with these changes:

    - variables have sorts; a variable of sort [N], [O] or [F] ranges over
      closed terms of type [N], [O] or [N → O] ([sty]);
    - induction on trees is realized by the recursor [R^O], and its
      correctness is proved by induction on the ordinal of the tree,
      which decreases from [Sup f] to every branch [f n]
      ([HowardMeasure.μ_branch]);
    - choice of trees is realized essentially by the identity.

    What makes the interpretation sound is that closed terms of type [N]
    evaluate to numerals and those of type [O] to constructors, which
    rests on strong normalization of T_O below the Bachmann–Howard
    ordinal ([HowardMeasure]).  So the consistency of [HAO] follows from
    induction on notations below that ordinal ([HAO_consistent]). *)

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

(** The sorts as types of T_O. *)
Definition sty (s:sort) : ty :=
  match s with sN => TN | sO => TO | sF => TAr TN TO end.

Definition Vty (Δ:nat -> sort) : nat -> ty := fun j => sty (Δ j).

(** Terms of [HAO] as terms of T_O. *)
Fixpoint tr (t:tm) : term :=
  match t with
  | tv i => var i
  | tz => Zc
  | ts t => app TN Suc (tr t)
  | tplus a b => addT (tr a) (tr b)
  | tmult a b => mulT (tr a) (tr b)
  | tzO => ZOc
  | tsup f => app (TAr TN TO) Supc (tr f)
  | tfap f n => app TN (tr f) (tr n)
  end.

Lemma tsub_addT ρ x y : tsub ρ (addT x y) = addT (tsub ρ x) (tsub ρ y).
Proof. reflexivity. Qed.

Lemma tsub_mulT ρ x y : tsub ρ (mulT x y) = mulT (tsub ρ x) (tsub ρ y).
Proof. reflexivity. Qed.

Lemma tsub_eqT ρ x y : tsub ρ (eqT x y) = eqT (tsub ρ x) (tsub ρ y).
Proof. reflexivity. Qed.

Lemma tsub_cond ρ σ z a b : tsub ρ (cond σ z a b) = cond σ (tsub ρ z) (tsub ρ a) (tsub ρ b).
Proof. reflexivity. Qed.

Lemma tr_asubst σ t : tr (tsubst σ t) = tsub (fun i => tr (σ i)) (tr t).
Proof.
  induction t; cbn [tr tsubst]; auto.
  - simpl. f_equal. auto.
  - rewrite tsub_addT. f_equal; auto.
  - rewrite tsub_mulT. f_equal; auto.
  - simpl. f_equal. auto.
  - simpl. f_equal; auto.
Qed.

Lemma wt_tr Γ Δ t s : (forall i, Γ i = sty (Δ i)) -> wsort Δ t s -> wt Γ (tr t) (sty s).
Proof.
  intros H Hs. induction Hs; simpl.
  - apply wt_var'. auto.
  - constructor.
  - repeat econstructor. auto.
  - apply wt_addT; auto.
  - apply wt_mulT; auto.
  - constructor.
  - econstructor; [ constructor | exact IHHs ].
  - econstructor; [ exact IHHs1 | exact IHHs2 ].
Qed.

(** Closed instances of the variables, at their sorts. *)
Definition Ns (Δ:nat -> sort) (ns:nat -> term) : Prop := forall j, typing [] (ns j) (sty (Δ j)).

Lemma typing_tr Δ ns t s : Ns Δ ns -> wsort Δ t s -> typing [] (tsub ns (tr t)) (sty s).
Proof. intros H Hs. apply (wt_typing (Vty Δ)); auto. eapply wt_tr; [ | exact Hs ]. reflexivity. Qed.

(** ** The Dialectica interpretation

    [wty A] is the type of witnesses of [A], [cty A] the type of its
    counterexamples, and [dia A] the quantifier-free matrix [A_D]: a term
    of type [N] whose variable [0] is the counterexample, variable [1]
    the witness, and variables [2 + j] the free number variables of
    [A]. *)

Fixpoint wty (A:form) : ty :=
  match A with
  | Eq _ _ => TN
  | Bot => TN
  | And A B => TPr (wty A) (wty B)
  | Or A B => TPr TN (TPr (wty A) (wty B))
  | Imp A B => TPr (TAr (wty A) (wty B)) (TAr (wty A) (TAr (cty B) (cty A)))
  | All s A => TAr (sty s) (wty A)
  | Ex s A => TPr (sty s) (wty A)
  end
with cty (A:form) : ty :=
  match A with
  | Eq _ _ => TN
  | Bot => TN
  | And A B => TPr (cty A) (cty B)
  | Or A B => TPr (cty A) (cty B)
  | Imp A B => TPr (wty A) (cty B)
  | All s A => TPr (sty s) (cty A)
  | Ex s A => cty A
  end.

Lemma wty_cty_subst A : forall σ, wty (fsubst σ A) = wty A /\ cty (fsubst σ A) = cty A.
Proof.
  induction A; intro σ; simpl; auto;
    try (destruct (IHA1 σ) as [-> ->]; destruct (IHA2 σ) as [-> ->]; auto);
    destruct (IHA (up σ)) as [-> ->]; auto.
Qed.

Lemma wty_subst A σ : wty (fsubst σ A) = wty A.
Proof. apply wty_cty_subst. Qed.

Lemma cty_subst A σ : cty (fsubst σ A) = cty A.
Proof. apply wty_cty_subst. Qed.

Definition dsub {X:Type} (y x:X) (f:nat -> X) : nat -> X :=
  fun i => match i with O => y | 1 => x | S (S j) => f j end.

Definition nvars : nat -> term := fun j => var (S (S j)).

Fixpoint dia (A:form) : term :=
  match A with
  | Eq s t => eqT (tsub nvars (tr s)) (tsub nvars (tr t))
  | Bot => num 1
  | And A B =>
      addT (tsub (dsub (pi1 (cty A) (cty B) (var 0)) (pi1 (wty A) (wty B) (var 1)) nvars) (dia A))
           (tsub (dsub (pi2 (cty A) (cty B) (var 0)) (pi2 (wty A) (wty B) (var 1)) nvars) (dia B))
  | Or A B =>
      cond TN (pi1 TN (TPr (wty A) (wty B)) (var 1))
        (tsub (dsub (pi1 (cty A) (cty B) (var 0))
                    (pi1 (wty A) (wty B) (pi2 TN (TPr (wty A) (wty B)) (var 1))) nvars) (dia A))
        (tsub (dsub (pi2 (cty A) (cty B) (var 0))
                    (pi2 (wty A) (wty B) (pi2 TN (TPr (wty A) (wty B)) (var 1))) nvars) (dia B))
  | Imp A B =>
      let a := pi1 (wty A) (cty B) (var 0) in
      let v := pi2 (wty A) (cty B) (var 0) in
      let f := pi1 (TAr (wty A) (wty B)) (TAr (wty A) (TAr (cty B) (cty A))) (var 1) in
      let g := pi2 (TAr (wty A) (wty B)) (TAr (wty A) (TAr (cty B) (cty A))) (var 1) in
      cond TN (tsub (dsub (app (cty B) (app (wty A) g a) v) a nvars) (dia A))
              (tsub (dsub v (app (wty A) f a) nvars) (dia B)) Zc
  | All s A =>
      tsub (dsub (pi2 (sty s) (cty A) (var 0)) (app (sty s) (var 1) (pi1 (sty s) (cty A) (var 0)))
                 (prepend [pi1 (sty s) (cty A) (var 0)] nvars)) (dia A)
  | Ex s A =>
      tsub (dsub (var 0) (pi2 (sty s) (wty A) (var 1)) (prepend [pi1 (sty s) (wty A) (var 1)] nvars)) (dia A)
  end.

Definition dctx (A:form) (Δ:nat -> sort) : nat -> ty := dsub (cty A) (wty A) (Vty Δ).

Ltac wtac :=
  repeat match goal with
  | |- wt _ (nvars _) _ => unfold nvars; apply wt_var'; reflexivity
  | |- wt _ (var _) _ => apply wt_var'; reflexivity
  | |- wt _ (pi1 _ _ _) _ => eapply wt_pi1
  | |- wt _ (pi2 _ _ _) _ => eapply wt_pi2
  | |- wt _ (tpair _ _ _ _) _ => eapply wt_tpair
  | |- wt _ (app _ _ _) _ => econstructor
  | |- wt _ _ _ => constructor
  end.

Lemma wt_dia A : forall Δ, wf Δ A -> wt (dctx A Δ) (dia A) TN.
Proof.
  induction A; intros Δ HA; simpl in HA |- *.
  - destruct HA as [H1 H2].
    apply wt_eqT; apply (wt_tsub (Vty Δ)); try (eapply (wt_tr _ Δ _ sN); [ reflexivity | auto ]); intro; wtac.
  - repeat constructor.
  - destruct HA. apply wt_addT; (eapply wt_tsub; [eauto|]); intros [|[|j]]; simpl; wtac.
  - destruct HA. apply wt_cond; [wtac| |]; (eapply wt_tsub; [eauto|]); intros [|[|j]]; simpl; wtac.
  - destruct HA. apply wt_cond; [| |constructor]; (eapply wt_tsub; [eauto|]); intros [|[|j]]; simpl; wtac.
  - eapply wt_tsub; [eauto|]. intros [|[|[|j]]]; simpl; wtac.
  - eapply wt_tsub; [eauto|]. intros [|[|[|j]]]; simpl; wtac.
Qed.

(** ** Truth of the matrix on closed instances *)

Definition Dsem (A:form) (x y:term) (ns:nat -> term) : Prop :=
  holds (tsub (dsub y x ns) (dia A)).

Definition DT (A:form) (Δ:nat -> sort) (x y:term) (ns:nat -> term) : Prop :=
  wf Δ A /\ typing [] x (wty A) /\ typing [] y (cty A) /\ Ns Δ ns.

Lemma dia_typing A Δ x y ns : DT A Δ x y ns -> typing [] (tsub (dsub y x ns) (dia A)) TN.
Proof. intros [Hw [Hx [Hy Hn]]]. apply (wt_typing (dctx A Δ)); [apply wt_dia; auto|]. intros [|[|j]]; simpl; auto. Qed.

Lemma tsub_dsub σ Y X NF M :
  tsub σ (tsub (dsub Y X NF) M) = tsub (dsub (tsub σ Y) (tsub σ X) (fun j => tsub σ (NF j))) M.
Proof. rewrite tsub_comp. apply tsub_ext. intros [|[|j]]; reflexivity. Qed.

Lemma Dsem_star A x x' y y' ns ns' :
  star x x' -> star y y' -> (forall j, star (ns j) (ns' j)) -> (Dsem A x y ns <-> Dsem A x' y' ns').
Proof. intros. apply holds_star, star_tsub. intros [|[|j]]; simpl; auto. Qed.

Lemma Dsem_ext A x y ns ns' : (forall j, ns j = ns' j) -> (Dsem A x y ns <-> Dsem A x y ns').
Proof. intro E. unfold Dsem. rewrite (tsub_ext _ (dsub y x ns')); [reflexivity|]. intros [|[|j]]; simpl; auto. Qed.

Lemma holds_addT p q : typing [] p TN -> typing [] q TN -> (holds (addT p q) <-> holds p /\ holds q).
Proof.
  intros Hp Hq. destruct (T_eval _ Hp) as [m Hm]. destruct (T_eval _ Hq) as [k Hk].
  pose proof (addT_eval _ _ _ _ Hm Hk) as Ha. unfold holds. split.
  - intro H. pose proof (star_num_unique _ _ _ Ha H).
    assert (m = 0) by lia. assert (k = 0) by lia. subst. auto.
  - intros [H1 H2]. rewrite (star_num_unique _ _ _ Hm H1), (star_num_unique _ _ _ Hk H2) in Ha. exact Ha.
Qed.

Lemma holds_cond z p q : typing [] z TN ->
  (holds (cond TN z p q) <-> (holds z /\ holds p) \/ ((exists m, star z (num (S m))) /\ holds q)).
Proof.
  intro Hz. destruct (holds_dec _ Hz) as [H0|[m Hm]].
  - rewrite (holds_star _ _ (cond_0 _ _ _ _ H0)). split; [auto|].
    intros [[_ H]|[[m Hm] _]]; auto. elim (not_holds _ _ Hm H0).
  - rewrite (holds_star _ _ (cond_S _ _ _ _ _ Hm)). split; [eauto|].
    intros [[H _]|[_ H]]; auto. elim (not_holds _ _ Hm H).
Qed.

Lemma holds_imp p q : typing [] p TN -> (holds (cond TN p q Zc) <-> (holds p -> holds q)).
Proof.
  intro Hp. rewrite holds_cond by auto. split.
  - intros [[_ H]|[[m Hm] _]] H'; auto. elim (not_holds _ _ Hm H').
  - intro H. destruct (holds_dec _ Hp) as [H0|Hm]; auto. right. split; auto. apply star_refl.
Qed.

Lemma typing_pi1 A B M : typing [] M (TPr A B) -> typing [] (pi1 A B M) A.
Proof. intro. unfold pi1. repeat econstructor. auto. Qed.

Lemma typing_pi2 A B M : typing [] M (TPr A B) -> typing [] (pi2 A B M) B.
Proof. intro. unfold pi2. repeat econstructor. auto. Qed.

Lemma Ns_cons Δ s z ns : typing [] z (sty s) -> Ns Δ ns -> Ns (scons s Δ) (prepend [z] ns).
Proof. intros Hz Hn [|j]; simpl; [ exact Hz | apply Hn ]. Qed.

(** The clauses of the interpretation. *)

Lemma D_bot x y ns : ~ Dsem Bot x y ns.
Proof. unfold Dsem. cbn [dia]. intro H. apply (not_holds (num 1) 0); [apply star_refl | exact H]. Qed.

Lemma D_eq Δ s t x y ns : Ns Δ ns -> wsort Δ s sN -> wsort Δ t sN ->
  (Dsem (Eq s t) x y ns <-> exists m, star (tsub ns (tr s)) (num m) /\ star (tsub ns (tr t)) (num m)).
Proof.
  intros Hn Hs Ht. unfold Dsem. cbn [dia]. rewrite tsub_eqT, !tsub_comp.
  change (fun i => tsub (dsub y x ns) (nvars i)) with ns.
  destruct (T_eval _ (typing_tr _ _ s sN Hn Hs)) as [m Hm].
  destruct (T_eval _ (typing_tr _ _ t sN Hn Ht)) as [k Hk].
  destruct (eqT_eval _ _ _ _ Hm Hk) as [d [Hd Ed]].
  unfold holds. split.
  - intro H. rewrite (star_num_unique _ _ _ Hd H) in Ed. destruct Ed as [E _].
    specialize (E eq_refl). subst. eauto.
  - intros [m' [H1 H2]]. rewrite (star_num_unique _ _ _ Hm H1), (star_num_unique _ _ _ Hk H2) in Ed.
    destruct Ed as [_ E]. rewrite (E eq_refl) in Hd. exact Hd.
Qed.

Lemma D_and A B Δ x y ns : DT (And A B) Δ x y ns ->
  (Dsem (And A B) x y ns <->
   Dsem A (pi1 (wty A) (wty B) x) (pi1 (cty A) (cty B) y) ns /\
   Dsem B (pi2 (wty A) (wty B) x) (pi2 (cty A) (cty B) y) ns).
Proof.
  intros [[HA HB] [Hx [Hy Hn]]]. unfold Dsem. cbn [dia]. rewrite tsub_addT, !tsub_dsub.
  apply holds_addT; eapply dia_typing; repeat split; eauto using typing_pi1, typing_pi2.
Qed.

Lemma D_or A B Δ x y ns : DT (Or A B) Δ x y ns ->
  (Dsem (Or A B) x y ns <->
   (holds (pi1 TN (TPr (wty A) (wty B)) x) /\
    Dsem A (pi1 (wty A) (wty B) (pi2 TN (TPr (wty A) (wty B)) x)) (pi1 (cty A) (cty B) y) ns) \/
   ((exists m, star (pi1 TN (TPr (wty A) (wty B)) x) (num (S m))) /\
    Dsem B (pi2 (wty A) (wty B) (pi2 TN (TPr (wty A) (wty B)) x)) (pi2 (cty A) (cty B) y) ns)).
Proof.
  intros [_ [Hx [Hy Hn]]]. unfold Dsem. cbn [dia]. rewrite tsub_cond, !tsub_dsub.
  apply holds_cond. apply typing_pi1. exact Hx.
Qed.

Lemma D_imp A B Δ x y ns : DT (Imp A B) Δ x y ns ->
  let a := pi1 (wty A) (cty B) y in
  let v := pi2 (wty A) (cty B) y in
  let f := pi1 (TAr (wty A) (wty B)) (TAr (wty A) (TAr (cty B) (cty A))) x in
  let g := pi2 (TAr (wty A) (wty B)) (TAr (wty A) (TAr (cty B) (cty A))) x in
  (Dsem (Imp A B) x y ns <-> (Dsem A a (app (cty B) (app (wty A) g a) v) ns -> Dsem B (app (wty A) f a) v ns)).
Proof.
  intros [[HA HB] [Hx [Hy Hn]]]. unfold Dsem. cbn [dia]. rewrite tsub_cond, !tsub_dsub.
  apply holds_imp. apply (dia_typing A Δ). repeat split; auto.
  - apply typing_pi1. exact Hy.
  - repeat econstructor; eauto using typing_pi1, typing_pi2.
Qed.

Lemma D_all s A x y ns :
  Dsem (All s A) x y ns <->
  Dsem A (app (sty s) x (pi1 (sty s) (cty A) y)) (pi2 (sty s) (cty A) y) (prepend [pi1 (sty s) (cty A) y] ns).
Proof.
  unfold Dsem. cbn [dia]. rewrite tsub_dsub.
  rewrite (tsub_ext _ (dsub (pi2 (sty s) (cty A) y) (app (sty s) x (pi1 (sty s) (cty A) y)) (prepend [pi1 (sty s) (cty A) y] ns)));
    [reflexivity|]. intros [|[|[|j]]]; reflexivity.
Qed.

Lemma D_ex s A x y ns :
  Dsem (Ex s A) x y ns <-> Dsem A (pi2 (sty s) (wty A) x) y (prepend [pi1 (sty s) (wty A) x] ns).
Proof.
  unfold Dsem. cbn [dia]. rewrite tsub_dsub.
  rewrite (tsub_ext _ (dsub y (pi2 (sty s) (wty A) x) (prepend [pi1 (sty s) (wty A) x] ns)));
    [reflexivity|]. intros [|[|[|j]]]; reflexivity.
Qed.

(** Substituting in the formula is substituting in the number
    variables. *)
Lemma dia_subst A : forall σ y x ns,
  tsub (dsub y x ns) (dia (fsubst σ A)) = tsub (dsub y x (fun j => tsub ns (tr (σ j)))) (dia A).
Proof.
  induction A; intros σ y x ns; cbn [dia fsubst]; rewrite ?wty_subst, ?cty_subst.
  - rewrite !tsub_eqT, !tsub_comp, !tr_asubst, !tsub_comp. reflexivity.
  - reflexivity.
  - rewrite !tsub_addT, !tsub_dsub, IHA1, IHA2. reflexivity.
  - rewrite !tsub_cond, !tsub_dsub, IHA1, IHA2. reflexivity.
  - rewrite !tsub_cond, !tsub_dsub, IHA1, IHA2. reflexivity.
  - rewrite !tsub_dsub, IHA. apply tsub_ext. intros [|[|[|j]]]; auto. simpl.
    rewrite tr_asubst, tsub_comp. reflexivity.
  - rewrite !tsub_dsub, IHA. apply tsub_ext. intros [|[|[|j]]]; auto. simpl.
    rewrite tr_asubst, tsub_comp. reflexivity.
Qed.

Lemma D_subst A σ x y ns :
  Dsem (fsubst σ A) x y ns <-> Dsem A x y (fun j => tsub ns (tr (σ j))).
Proof. unfold Dsem. rewrite dia_subst. reflexivity. Qed.

Lemma D_shift A x y ns : Dsem (fshift A) x y ns <-> Dsem A x y (fun j => ns (S j)).
Proof. apply D_subst. Qed.

Lemma D_sub1 A t x y ns : Dsem (sub1 A t) x y ns <-> Dsem A x y (prepend [tsub ns (tr t)] ns).
Proof. unfold sub1. rewrite D_subst. apply Dsem_ext. intros [|j]; reflexivity. Qed.

(** ** Realizers of derivations

    For a derivation of [Γ ⊢ A], a witness term [t] for [A], whose
    variables are the witnesses [x_i] of the hypotheses followed by the
    number variables, and for each hypothesis a counterexample term
    [s i], which may also use the counterexample [y] of [A] (variable
    [0]).  If the counterexamples [s i] do not refute the hypotheses,
    then [y] does not refute [t]. *)

Definition hctx (Δ:nat -> sort) (Γ:list form) : nat -> ty := prepend (map wty Γ) (Vty Δ).
Definition sctx (Δ:nat -> sort) (A:form) (Γ:list form) : nat -> ty := prepend (cty A :: map wty Γ) (Vty Δ).

Definition XT (Γ:list form) (xs:list term) : Prop := Forall2 (fun x B => typing [] x (wty B)) xs Γ.

Definition Hyps (Γ:list form) (xs:list term) (ys:nat -> term) (ns:nat -> term) : Prop :=
  forall i B, nth_error Γ i = Some B -> Dsem B (nth i xs Zc) (ys i) ns.

Definition Real (Δ:nat -> sort) (Γ:list form) (A:form) : Prop :=
  exists (t:term) (s:nat -> term),
    wt (hctx Δ Γ) t (wty A) /\
    (forall i B, nth_error Γ i = Some B -> wt (sctx Δ A Γ) (s i) (cty B)) /\
    forall xs y ns, XT Γ xs -> typing [] y (cty A) -> Ns Δ ns ->
      Hyps Γ xs (fun i => tsub (prepend (y :: xs) ns) (s i)) ns ->
      Dsem A (tsub (prepend xs ns) t) y ns.

Lemma XT_length Γ xs : XT Γ xs -> length xs = length Γ.
Proof. intro H. symmetry. apply Forall2_length in H. auto. Qed.

Lemma XT_nth Γ xs i B : XT Γ xs -> nth_error Γ i = Some B -> typing [] (nth i xs Zc) (wty B).
Proof.
  intro H. revert i. induction H as [|x C xs Γ Hx H IH]; intros [|i] Hi; simpl in *; try discriminate.
  - injection Hi as <-. exact Hx.
  - auto.
Qed.

Lemma XT_map Γ xs : XT Γ xs -> Forall2 (fun x T => typing [] x T) xs (map wty Γ).
Proof. induction 1; simpl; constructor; auto. Qed.

Lemma hctx_typed {Δ:nat -> sort} Γ xs ns : XT Γ xs -> Ns Δ ns -> forall i, typing [] (prepend xs ns i) (hctx Δ Γ i).
Proof. intros H Hn. apply prepend_typing; [apply XT_map, H | exact Hn]. Qed.

Lemma sctx_typed {Δ:nat -> sort} A Γ xs y ns : XT Γ xs -> typing [] y (cty A) -> Ns Δ ns ->
  forall i, typing [] (prepend (y :: xs) ns i) (sctx Δ A Γ i).
Proof. intros H Hy Hn [|i]; [exact Hy | exact (hctx_typed Γ xs ns H Hn i)]. Qed.

Lemma hctx_nth {Δ:nat -> sort} Γ i B : nth_error Γ i = Some B -> hctx Δ Γ i = wty B.
Proof.
  unfold hctx. revert i. induction Γ as [|C Γ IH]; intros [|i] H; simpl in *; try discriminate.
  - congruence.
  - apply IH. exact H.
Qed.

Lemma hctx_ge {Δ:nat -> sort} Γ i : length Γ <= i -> hctx Δ Γ i = Vty Δ (i - length Γ).
Proof.
  intro H. unfold hctx. rewrite prepend_ge'; rewrite length_map; [ reflexivity | exact H ].
Qed.

Lemma inst_t {Δ:nat -> sort} Γ t T xs ns : wt (hctx Δ Γ) t T -> XT Γ xs -> Ns Δ ns -> typing [] (tsub (prepend xs ns) t) T.
Proof. intros H Hx Hn. eapply wt_typing; [exact H | apply hctx_typed; auto]. Qed.

Lemma inst_s {Δ:nat -> sort} A Γ s T xs y ns : wt (sctx Δ A Γ) s T -> XT Γ xs -> typing [] y (cty A) -> Ns Δ ns ->
  typing [] (tsub (prepend (y :: xs) ns) s) T.
Proof. intros H Hx Hy Hn. eapply wt_typing; [exact H | apply sctx_typed; auto]. Qed.

(** Moving terms between the two kinds of context. *)
Definition shs : nat -> term := fun i => var (S i).
Definition ysub (Y:term) : nat -> term := prepend [Y] shs.

Lemma inst_shs y xs ns M : tsub (prepend (y :: xs) ns) (tsub shs M) = tsub (prepend xs ns) M.
Proof. rewrite tsub_comp. reflexivity. Qed.

Lemma inst_ysub y xs ns Y M :
  tsub (prepend (y :: xs) ns) (tsub (ysub Y) M) = tsub (prepend (tsub (prepend (y :: xs) ns) Y :: xs) ns) M.
Proof. rewrite tsub_comp. apply tsub_ext. intros [|i]; reflexivity. Qed.

Lemma wt_shs {Δ:nat -> sort} A Γ M T : wt (hctx Δ Γ) M T -> wt (sctx Δ A Γ) (tsub shs M) T.
Proof. intro H. eapply wt_tsub; [exact H|]. intro i. apply wt_var'. reflexivity. Qed.

Lemma wt_ysub {Δ:nat -> sort} A A' Γ Y M T : wt (sctx Δ A' Γ) M T -> wt (sctx Δ A Γ) Y (cty A') -> wt (sctx Δ A Γ) (tsub (ysub Y) M) T.
Proof. intros H HY. eapply wt_tsub; [exact H|]. intros [|i]; [exact HY | apply wt_var'; reflexivity]. Qed.

Lemma Hyps_star Γ xs ys ys' ns : (forall i, star (ys i) (ys' i)) -> (Hyps Γ xs ys ns <-> Hyps Γ xs ys' ns).
Proof.
  intro H. split; intros Hh i B HB; specialize (Hh i B HB).
  - exact (proj1 (Dsem_star B _ _ _ _ ns ns (star_refl _) (H i) (fun _ => star_refl _)) Hh).
  - exact (proj2 (Dsem_star B _ _ _ _ ns ns (star_refl _) (H i) (fun _ => star_refl _)) Hh).
Qed.

Lemma Hyps_ext Γ xs ys ys' ns : (forall i, ys i = ys' i) -> (Hyps Γ xs ys ns <-> Hyps Γ xs ys' ns).
Proof. intro H. apply Hyps_star. intro i. rewrite H. apply star_refl. Qed.

(** Default terms of every type. *)
Fixpoint zero (T:ty) : term :=
  match T with
  | TN => Zc
  | TO => ZOc
  | TAr A B => Kt B A (zero B)
  | TPr A B => tpair A B (zero A) (zero B)
  end.

Lemma wt_zero Γ T : wt Γ (zero T) T.
Proof. induction T; simpl; [constructor | constructor | apply wt_Kt; auto | apply wt_tpair; auto]. Qed.

Lemma tsub_zero ρ T : tsub ρ (zero T) = zero T.
Proof. induction T; simpl; auto. unfold Kt. simpl. rewrite IHT2. reflexivity.
  unfold tpair. simpl. rewrite IHT1, IHT2. reflexivity. Qed.

Lemma typing_zero T : typing [] (zero T) T.
Proof. rewrite <- (tsub_zero (fun _ => Zc) T). eapply wt_typing; [apply (wt_zero TN0)|]. intro. constructor. Qed.

Definition zeros (Γ:list form) : nat -> term := fun i => zero (cty (nth i Γ Bot)).

Lemma nth_error_nth' (Γ:list form) i B : nth_error Γ i = Some B -> nth i Γ Bot = B.
Proof. intro H. apply nth_error_nth. exact H. Qed.

Lemma wt_zeros {Δ:nat -> sort} A Γ i B : nth_error Γ i = Some B -> wt (sctx Δ A Γ) (zeros Γ i) (cty B).
Proof. intro H. unfold zeros. rewrite (nth_error_nth' _ _ _ H). apply wt_zero. Qed.

(** Merging two lists of counterexamples: for each hypothesis, keep the
    first candidate if it refutes the hypothesis, and the second
    otherwise.  This is where the matrices must be decidable. *)
Definition merge1 (n:nat) (B:form) (i:nat) (a b:term) : term :=
  cond (cty B) (tsub (dsub a (var (S i)) (fun j => var (S n + j))) (dia B)) b a.

Definition mergeS (Γ:list form) (a b:nat -> term) : nat -> term :=
  fun i => merge1 (length Γ) (nth i Γ Bot) i (a i) (b i).

Lemma nth_error_lt {X} (l:list X) i a : nth_error l i = Some a -> i < length l.
Proof. intro H. apply nth_error_Some. congruence. Qed.

Lemma wt_mergeS {Δ:nat -> sort} A Γ a b i B : nth_error Γ i = Some B -> wf Δ B ->
  wt (sctx Δ A Γ) (a i) (cty B) -> wt (sctx Δ A Γ) (b i) (cty B) -> wt (sctx Δ A Γ) (mergeS Γ a b i) (cty B).
Proof.
  intros HB HwB Ha Hb. unfold mergeS, merge1. rewrite (nth_error_nth' _ _ _ HB).
  apply wt_cond; auto. eapply wt_tsub; [apply (wt_dia B Δ HwB)|].
  intros [|[|j]]; auto.
  - apply wt_var'. change (hctx Δ Γ i = wty B). apply hctx_nth. exact HB.
  - apply wt_var'. change (hctx Δ Γ (length Γ + j) = Vty Δ j). rewrite hctx_ge by lia. f_equal. lia.
Qed.

Lemma merge_sem {Δ:nat -> sort} Γ a b xs y ns : XT Γ xs -> Ns Δ ns -> Forall (wf Δ) Γ ->
  (forall i B, nth_error Γ i = Some B -> typing [] (tsub (prepend (y :: xs) ns) (a i)) (cty B)) ->
  Hyps Γ xs (fun i => tsub (prepend (y :: xs) ns) (mergeS Γ a b i)) ns ->
  Hyps Γ xs (fun i => tsub (prepend (y :: xs) ns) (a i)) ns /\
  Hyps Γ xs (fun i => tsub (prepend (y :: xs) ns) (b i)) ns.
Proof.
  intros Hx Hn HwΓ Ha H.
  pose proof (XT_length _ _ Hx) as Hlen.
  assert (Hboth : forall i B, nth_error Γ i = Some B ->
            Dsem B (nth i xs Zc) (tsub (prepend (y :: xs) ns) (a i)) ns /\ Dsem B (nth i xs Zc) (tsub (prepend (y :: xs) ns) (b i)) ns).
  { intros i B HB. specialize (H i B HB). cbv beta in H.
    unfold mergeS, merge1 in H. rewrite (nth_error_nth' _ _ _ HB) in H.
    assert (Ez : tsub (prepend (y :: xs) ns) (tsub (dsub (a i) (var (S i)) (fun j => var (S (length Γ) + j))) (dia B))
                 = tsub (dsub (tsub (prepend (y :: xs) ns) (a i)) (nth i xs Zc) ns) (dia B)).
    { rewrite tsub_dsub. apply tsub_ext. intros [|[|j]]; auto.
      - simpl. simpl. apply prepend_lt. rewrite Hlen. eapply nth_error_lt; eauto.
      - simpl. simpl. rewrite <- Hlen. apply prepend_ge. }
    rewrite tsub_cond, Ez in H.
    assert (Hz : typing [] (tsub (dsub (tsub (prepend (y :: xs) ns) (a i)) (nth i xs Zc) ns) (dia B)) TN).
    { apply (dia_typing B Δ). repeat split; eauto using XT_nth.
      eapply Forall_forall; [ exact HwΓ | eapply nth_error_In; eauto ]. }
    destruct (holds_dec _ Hz) as [H0|[m Hm]].
    - split; [exact H0|].
      exact (proj1 (Dsem_star B _ _ _ _ ns ns (star_refl _) (cond_0 _ _ _ _ H0) (fun _ => star_refl _)) H).
    - exfalso. apply (not_holds _ _ Hm).
      exact (proj1 (Dsem_star B _ _ _ _ ns ns (star_refl _) (cond_S _ _ _ _ _ Hm) (fun _ => star_refl _)) H). }
  split; intros i B HB; apply Hboth; auto.
Qed.

Lemma Hyps_ext' Γ xs ys ys' ns : Hyps Γ xs ys ns -> (forall i, ys i = ys' i) -> Hyps Γ xs ys' ns.
Proof. intros H E. apply (Hyps_ext _ _ _ _ _ E). exact H. Qed.

Lemma Hyps_red Γ xs ys ys' ns : Hyps Γ xs ys' ns -> (forall i, star (ys i) (ys' i)) -> Hyps Γ xs ys ns.
Proof. intros H E. apply (Hyps_star _ _ _ _ _ E). exact H. Qed.

Lemma Dsem_red A x x' y y' ns : star x x' -> star y y' -> Dsem A x' y' ns -> Dsem A x y ns.
Proof. intros Hx Hy H. apply (Dsem_star A x x' y y' ns ns Hx Hy (fun _ => star_refl _)). exact H. Qed.

Lemma Dsem_fwd A x x' y y' ns : star x x' -> star y y' -> Dsem A x y ns -> Dsem A x' y' ns.
Proof. intros Hx Hy H. apply (Dsem_star A x x' y y' ns ns Hx Hy (fun _ => star_refl _)). exact H. Qed.

Lemma XT_cons Γ xs A x : typing [] x (wty A) -> XT Γ xs -> XT (A :: Γ) (x :: xs).
Proof. intros. constructor; auto. Qed.

(** ** Soundness, rule by rule *)

Lemma R_hyp {Δ:nat -> sort} Γ A : In A Γ -> Real Δ Γ A.
Proof.
  intro H. apply In_nth_error in H as [p Hp].
  exists (var p), (fun i => if i =? p then var 0 else zeros Γ i).
  split; [|split].
  - apply wt_var'. apply hctx_nth. exact Hp.
  - intros i B HB. destruct (Nat.eqb_spec i p) as [->|].
    + rewrite Hp in HB. injection HB as <-. apply wt_var'. reflexivity.
    + apply wt_zeros. exact HB.
  - intros xs y ns Hx Hy Hn H. specialize (H p A Hp). cbv beta in H. rewrite Nat.eqb_refl in H.
    simpl. rewrite (prepend_lt _ _ _ Zc); [exact H|].
    rewrite (XT_length _ _ Hx). eapply nth_error_lt; eauto.
Qed.

Lemma R_botE {Δ:nat -> sort} Γ A : Real Δ Γ Bot -> Real Δ Γ A.
Proof.
  intros [t [s [Ht [Hs H]]]].
  exists (zero (wty A)), (fun i => tsub (ysub Zc) (s i)). split; [apply wt_zero|split].
  - intros i B HB. apply wt_ysub with Bot; [auto | constructor].
  - intros xs y ns Hx Hy Hn Hh. exfalso.
    apply (D_bot (tsub (prepend xs ns) t) Zc ns). apply H; auto; [constructor|].
    apply (Hyps_ext' _ _ _ _ _ Hh). intro i. rewrite inst_ysub. reflexivity.
Qed.

Lemma wf_nth {Δ:nat -> sort} Γ i C : Forall (wf Δ) Γ -> nth_error Γ i = Some C -> wf Δ C.
Proof. intros H HC. eapply Forall_forall; [ exact H | eapply nth_error_In; eauto ]. Qed.

Lemma R_andI {Δ:nat -> sort} Γ A B : Forall (wf Δ) Γ -> wf Δ (And A B) ->
  Real Δ Γ A -> Real Δ Γ B -> Real Δ Γ (And A B).
Proof.
  intros HwΓ HwAB [t1 [s1 [Ht1 [Hs1 H1]]]] [t2 [s2 [Ht2 [Hs2 H2]]]].
  pose (a := fun i => tsub (ysub (pi1 (cty A) (cty B) (var 0))) (s1 i)).
  pose (b := fun i => tsub (ysub (pi2 (cty A) (cty B) (var 0))) (s2 i)).
  assert (Ha : forall i C, nth_error Γ i = Some C -> wt (sctx Δ (And A B) Γ) (a i) (cty C)).
  { intros i C HC. eapply wt_ysub; [eauto | wtac]. }
  assert (Hb : forall i C, nth_error Γ i = Some C -> wt (sctx Δ (And A B) Γ) (b i) (cty C)).
  { intros i C HC. eapply wt_ysub; [eauto | wtac]. }
  exists (tpair (wty A) (wty B) t1 t2), (mergeS Γ a b). split; [|split].
  - apply wt_tpair; auto.
  - intros i C HC. apply wt_mergeS; eauto using wf_nth.
  - intros xs y ns Hx Hy Hn Hh.
    destruct (merge_sem _ _ _ _ _ _ Hx Hn HwΓ (fun i C HC => inst_s _ _ _ _ _ _ _ (Ha i C HC) Hx Hy Hn) Hh)
      as [Hha Hhb].
    assert (HtA := inst_t _ _ _ _ _ Ht1 Hx Hn). assert (HtB := inst_t _ _ _ _ _ Ht2 Hx Hn).
    apply (D_and _ _ Δ); [split; [ assumption | ]; repeat split; auto; simpl; unfold tpair; repeat econstructor; eauto|]. split.
    + eapply Dsem_red; [apply star_pi1 | apply star_refl|].
      apply H1; auto; [apply typing_pi1; auto|].
      apply (Hyps_ext' _ _ _ _ _ Hha). intro i. unfold a. rewrite inst_ysub. reflexivity.
    + eapply Dsem_red; [apply star_pi2 | apply star_refl|].
      apply H2; auto; [apply typing_pi2; auto|].
      apply (Hyps_ext' _ _ _ _ _ Hhb). intro i. unfold b. rewrite inst_ysub. reflexivity.
Qed.

Lemma R_andE1 {Δ:nat -> sort} Γ A B : wf Δ (And A B) -> Real Δ Γ (And A B) -> Real Δ Γ A.
Proof.
  intros HwAB [t [s [Ht [Hs H]]]].
  exists (pi1 (wty A) (wty B) t), (fun i => tsub (ysub (tpair (cty A) (cty B) (var 0) (zero (cty B)))) (s i)).
  split; [apply wt_pi1; auto | split].
  - intros i C HC. eapply wt_ysub; [eauto|]. apply wt_tpair; [wtac | apply wt_zero].
  - intros xs y ns Hx Hy Hn Hh.
    assert (Hy' : typing [] (tpair (cty A) (cty B) y (zero (cty B))) (cty (And A B))).
    { unfold tpair. repeat econstructor; auto using typing_zero. }
    assert (HD := H xs _ ns Hx Hy' Hn).
    specialize (HD ltac:(apply (Hyps_ext' _ _ _ _ _ Hh); intro i; rewrite inst_ysub;
                         unfold tpair; simpl; rewrite tsub_zero; reflexivity)).
    apply (D_and _ _ Δ) in HD; [|split; [ exact HwAB | ]; repeat split; auto; eapply inst_t; eauto].
    destruct HD as [HD _]. eapply Dsem_fwd; [apply star_refl | apply star_pi1 | exact HD].
Qed.

Lemma R_andE2 {Δ:nat -> sort} Γ A B : wf Δ (And A B) -> Real Δ Γ (And A B) -> Real Δ Γ B.
Proof.
  intros HwAB [t [s [Ht [Hs H]]]].
  exists (pi2 (wty A) (wty B) t), (fun i => tsub (ysub (tpair (cty A) (cty B) (zero (cty A)) (var 0))) (s i)).
  split; [apply wt_pi2; auto | split].
  - intros i C HC. eapply wt_ysub; [eauto|]. apply wt_tpair; [apply wt_zero | wtac].
  - intros xs y ns Hx Hy Hn Hh.
    assert (Hy' : typing [] (tpair (cty A) (cty B) (zero (cty A)) y) (cty (And A B))).
    { unfold tpair. repeat econstructor; auto using typing_zero. }
    assert (HD := H xs _ ns Hx Hy' Hn).
    specialize (HD ltac:(apply (Hyps_ext' _ _ _ _ _ Hh); intro i; rewrite inst_ysub;
                         unfold tpair; simpl; rewrite tsub_zero; reflexivity)).
    apply (D_and _ _ Δ) in HD; [|split; [ exact HwAB | ]; repeat split; auto; eapply inst_t; eauto].
    destruct HD as [_ HD]. eapply Dsem_fwd; [apply star_refl | apply star_pi2 | exact HD].
Qed.

Lemma ins0 {X} (a:X) f i : ins 0 a f i = prepend [a] f i.
Proof. destruct i; reflexivity. Qed.

Lemma inst_ysub_eq y xs ns Y Y' M : tsub (prepend (y :: xs) ns) Y = Y' ->
  tsub (prepend (y :: xs) ns) (tsub (ysub Y) M) = tsub (prepend (Y' :: xs) ns) M.
Proof. intros <-. apply inst_ysub. Qed.

Lemma R_orI1 {Δ:nat -> sort} Γ A B : wf Δ (Or A B) -> Real Δ Γ A -> Real Δ Γ (Or A B).
Proof.
  intros HwAB [t [s [Ht [Hs H]]]].
  exists (tpair TN (TPr (wty A) (wty B)) Zc (tpair (wty A) (wty B) t (zero (wty B)))),
         (fun i => tsub (ysub (pi1 (cty A) (cty B) (var 0))) (s i)).
  split; [|split].
  - apply wt_tpair; [constructor | apply wt_tpair; auto using wt_zero].
  - intros i C HC. eapply wt_ysub; [eauto | wtac].
  - intros xs y ns Hx Hy Hn Hh.
    assert (Ht' := inst_t _ _ _ _ _ Ht Hx Hn).
    apply (D_or _ _ Δ); [split; [ assumption | ]; repeat split; auto; simpl; rewrite tsub_zero; unfold tpair; repeat econstructor;
                 auto using typing_zero|].
    left. split; [apply star_pi1|].
    eapply Dsem_red; [eapply star_pi1'; apply star_pi2 | apply star_refl|].
    apply H; auto; [apply typing_pi1; auto|].
    apply (Hyps_ext' _ _ _ _ _ Hh). intro i. apply inst_ysub_eq. reflexivity.
Qed.

Lemma R_orI2 {Δ:nat -> sort} Γ A B : wf Δ (Or A B) -> Real Δ Γ B -> Real Δ Γ (Or A B).
Proof.
  intros HwAB [t [s [Ht [Hs H]]]].
  exists (tpair TN (TPr (wty A) (wty B)) (num 1) (tpair (wty A) (wty B) (zero (wty A)) t)),
         (fun i => tsub (ysub (pi2 (cty A) (cty B) (var 0))) (s i)).
  split; [|split].
  - apply wt_tpair; [repeat constructor | apply wt_tpair; auto using wt_zero].
  - intros i C HC. eapply wt_ysub; [eauto | wtac].
  - intros xs y ns Hx Hy Hn Hh.
    assert (Ht' := inst_t _ _ _ _ _ Ht Hx Hn).
    apply (D_or _ _ Δ); [split; [ assumption | ]; repeat split; auto; simpl; rewrite tsub_zero; unfold tpair; repeat econstructor;
                 auto using typing_zero|].
    right. split; [exists 0; apply star_pi1|].
    eapply Dsem_red; [eapply star_pi2'; apply star_pi2 | apply star_refl|].
    apply H; auto; [apply typing_pi2; auto|].
    apply (Hyps_ext' _ _ _ _ _ Hh). intro i. apply inst_ysub_eq. reflexivity.
Qed.

Lemma R_impI {Δ:nat -> sort} Γ A B : wf Δ (Imp A B) -> Real Δ (A :: Γ) B -> Real Δ Γ (Imp A B).
Proof.
  intros HwAB [t [s [Ht [Hs H]]]].
  set (FA := TAr (wty A) (wty B)). set (GA := TAr (wty A) (TAr (cty B) (cty A))).
  set (f := lam_at (hctx Δ (A :: Γ)) 0 t).
  set (g := lam_at (hctx Δ (A :: Γ)) 0 (lam_at (sctx Δ B (A :: Γ)) 0 (s 0))).
  set (ρ := dsub (pi2 (wty A) (cty B) (var 0)) (pi1 (wty A) (cty B) (var 0)) shs).
  assert (Hf : wt (hctx Δ Γ) f FA).
  { apply (wt_ext (rem 0 (hctx Δ (A :: Γ)))); [reflexivity|]. apply wt_lam_at. exact Ht. }
  assert (Hg : wt (hctx Δ Γ) g GA).
  { apply (wt_ext (rem 0 (hctx Δ (A :: Γ)))); [reflexivity|]. apply wt_lam_at.
    apply (wt_ext (rem 0 (sctx Δ B (A :: Γ)))); [reflexivity|]. apply wt_lam_at. apply Hs. reflexivity. }
  exists (tpair FA GA f g), (fun i => tsub ρ (s (S i))). split; [|split].
  - apply wt_tpair; auto.
  - intros i C HC. eapply wt_tsub; [apply Hs; exact HC|].
    intros [|[|j]]; unfold ρ; simpl; [wtac | wtac | apply wt_var'; reflexivity].
  - intros xs y ns Hx Hy Hn Hh.
    assert (Ht' : typing [] (tsub (prepend xs ns) (tpair FA GA f g)) (wty (Imp A B))).
    { eapply inst_t; eauto. apply wt_tpair; auto. }
    apply (D_imp _ _ Δ); [split; [ assumption | ]; repeat split; auto|]. cbv zeta. intro HA.
    set (a := pi1 (wty A) (cty B) y). set (v := pi2 (wty A) (cty B) y).
    assert (Ef : star (app (wty A) (pi1 FA GA (tsub (prepend xs ns) (tpair FA GA f g))) a)
                      (tsub (prepend (a :: xs) ns) t)).
    { eapply star_trans; [apply star_app_l, star_pi1|]. unfold f.
      eapply star_trans; [apply star_lam_at|]. rewrite (tsub_ext _ _ _ (ins0 _ _)). apply star_refl. }
    assert (Eg : star (app (cty B) (app (wty A) (pi2 FA GA (tsub (prepend xs ns) (tpair FA GA f g))) a) v)
                      (tsub (prepend (v :: a :: xs) ns) (s 0))).
    { eapply star_trans; [apply star_app_l, star_app_l, star_pi2|]. unfold g.
      eapply star_trans; [apply star_app_l, star_lam_at|].
      eapply star_trans; [apply star_lam_at|].
      rewrite (tsub_ext _ (prepend (v :: a :: xs) ns)); [apply star_refl|].
      intros [|[|k]]; reflexivity. }
    eapply Dsem_red; [exact Ef | apply star_refl|].
    apply H.
    + apply XT_cons; auto. apply typing_pi1. exact Hy.
    + apply typing_pi2. exact Hy.
    + exact Hn.
    + intros [|i] C HC.
      * injection HC as <-. eapply Dsem_fwd; [apply star_refl | exact Eg | exact HA].
      * specialize (Hh i C HC). cbv beta in Hh |- *.
        rewrite tsub_comp in Hh. erewrite tsub_ext; [exact Hh|].
        intros [|[|k]]; reflexivity.
Qed.

Lemma R_impE {Δ:nat -> sort} Γ A B : Forall (wf Δ) Γ -> wf Δ (Imp A B) ->
  Real Δ Γ (Imp A B) -> Real Δ Γ A -> Real Δ Γ B.
Proof.
  intros HwΓ HwAB [t1 [s1 [Ht1 [Hs1 H1]]]] [t2 [s2 [Ht2 [Hs2 H2]]]].
  set (FA := TAr (wty A) (wty B)). set (GA := TAr (wty A) (TAr (cty B) (cty A))).
  pose (a := fun i => tsub (ysub (tpair (wty A) (cty B) (tsub shs t2) (var 0))) (s1 i)).
  pose (b := fun i => tsub (ysub (app (cty B) (app (wty A) (pi2 FA GA (tsub shs t1)) (tsub shs t2)) (var 0))) (s2 i)).
  assert (Ha : forall i C, nth_error Γ i = Some C -> wt (sctx Δ B Γ) (a i) (cty C)).
  { intros i C HC. eapply wt_ysub; [eauto|]. apply wt_tpair; [apply wt_shs; auto | wtac]. }
  assert (Hb : forall i C, nth_error Γ i = Some C -> wt (sctx Δ B Γ) (b i) (cty C)).
  { intros i C HC. eapply wt_ysub; [eauto|].
    econstructor; [econstructor; [apply wt_pi2; apply wt_shs; exact Ht1 | apply wt_shs; auto] | wtac]. }
  exists (app (wty A) (pi1 FA GA t1) t2), (mergeS Γ a b). split; [|split].
  - econstructor; [apply wt_pi1; exact Ht1 | auto].
  - intros i C HC. apply wt_mergeS; eauto using wf_nth.
  - intros xs y ns Hx Hy Hn Hh.
    destruct (merge_sem _ _ _ _ _ _ Hx Hn HwΓ (fun i C HC => inst_s _ _ _ _ _ _ _ (Ha i C HC) Hx Hy Hn) Hh)
      as [Hha Hhb].
    set (t1i := tsub (prepend xs ns) t1). set (t2i := tsub (prepend xs ns) t2).
    assert (Ht1i : typing [] t1i (wty (Imp A B))) by (eapply inst_t; eauto).
    assert (Ht2i : typing [] t2i (wty A)) by (eapply inst_t; eauto).
    assert (HI : Dsem (Imp A B) t1i (tpair (wty A) (cty B) t2i y) ns).
    { apply H1; auto; [unfold tpair; repeat econstructor; auto|].
      apply (Hyps_ext' _ _ _ _ _ Hha). intro i. apply inst_ysub_eq.
      unfold tpair. cbn [tsub]. rewrite inst_shs. reflexivity. }
    assert (HA : Dsem A t2i (app (cty B) (app (wty A) (pi2 FA GA t1i) t2i) y) ns).
    { apply H2; auto.
      - repeat econstructor; eauto.
      - apply (Hyps_ext' _ _ _ _ _ Hhb). intro i. apply inst_ysub_eq.
        unfold pi2. cbn [tsub]. rewrite !inst_shs. reflexivity. }
    assert (HDT : DT (Imp A B) Δ t1i (tpair (wty A) (cty B) t2i y) ns).
    { split; [ exact HwAB | ]. repeat split; auto. simpl. unfold tpair. repeat econstructor; auto. }
    pose proof (proj1 (D_imp A B Δ _ _ ns HDT) HI) as HI'. cbv zeta in HI'.
    eapply Dsem_fwd; [apply star_app_r, star_pi1 | apply star_pi2 |]. apply HI'.
    eapply Dsem_red; [apply star_pi1 | apply star_app; [apply star_app_r, star_pi1 | apply star_pi2] | exact HA].
Qed.

(** Context maps for a hypothesis added at the front. *)
Definition xsub (X:term) : nat -> term := prepend [var 0; tsub shs X] shs.

Lemma inst_xsub y xs ns X M :
  tsub (prepend (y :: xs) ns) (tsub (xsub X) M) = tsub (prepend (y :: tsub (prepend xs ns) X :: xs) ns) M.
Proof. rewrite tsub_comp. apply tsub_ext. intros [|[|k]]; simpl; auto. apply inst_shs. Qed.

Lemma wt_xsub {Δ:nat -> sort} C D Γ X M T : wt (sctx Δ C (D :: Γ)) M T -> wt (hctx Δ Γ) X (wty D) ->
  wt (sctx Δ C Γ) (tsub (xsub X) M) T.
Proof.
  intros H HX. eapply wt_tsub; [exact H|].
  intros [|[|k]]; simpl; [apply wt_var'; reflexivity | apply wt_shs; exact HX | apply wt_var'; reflexivity].
Qed.

Lemma inst_hsub xs ns X M : tsub (prepend xs ns) (tsub (prepend [X] var) M) =
                            tsub (prepend (tsub (prepend xs ns) X :: xs) ns) M.
Proof. rewrite tsub_comp. apply tsub_ext. intros [|k]; reflexivity. Qed.

Lemma wt_hsub {Δ:nat -> sort} D Γ X M T : wt (hctx Δ (D :: Γ)) M T -> wt (hctx Δ Γ) X (wty D) ->
  wt (hctx Δ Γ) (tsub (prepend [X] var) M) T.
Proof.
  intros H HX. eapply wt_tsub; [exact H|]. intros [|k]; simpl; [exact HX | apply wt_var'; reflexivity].
Qed.

Lemma Hyps_cons A Γ x xs ys ns : Dsem A x (ys 0) ns -> Hyps Γ xs (fun i => ys (S i)) ns ->
  Hyps (A :: Γ) (x :: xs) ys ns.
Proof. intros H0 H [|i] B HB; simpl in HB; [injection HB as <-; exact H0 | apply H; exact HB]. Qed.

Lemma R_orE {Δ:nat -> sort} Γ A B C : Forall (wf Δ) Γ -> wf Δ (Or A B) ->
  Real Δ Γ (Or A B) -> Real Δ (A :: Γ) C -> Real Δ (B :: Γ) C -> Real Δ Γ C.
Proof.
  intros HwΓ HwAB [t0 [s0 [Ht0 [Hs0 H0]]]] [t1 [s1 [Ht1 [Hs1 H1]]]] [t2 [s2 [Ht2 [Hs2 H2]]]].
  set (WAB := TPr (wty A) (wty B)).
  set (xa := pi1 (wty A) (wty B) (pi2 TN WAB t0)). set (xb := pi2 (wty A) (wty B) (pi2 TN WAB t0)).
  set (zt := pi1 TN WAB t0).
  assert (Hxa : wt (hctx Δ Γ) xa (wty A)) by (unfold xa; wtac; exact Ht0).
  assert (Hxb : wt (hctx Δ Γ) xb (wty B)) by (unfold xb; wtac; exact Ht0).
  assert (Hzt : wt (hctx Δ Γ) zt TN) by (unfold zt; wtac; exact Ht0).
  set (ymain := tpair (cty A) (cty B) (tsub (xsub xa) (s1 0)) (tsub (xsub xb) (s2 0))).
  pose (sm := fun i => tsub (ysub ymain) (s0 i)).
  pose (sc := fun i => cond (cty (nth i Γ Bot)) (tsub shs zt) (tsub (xsub xa) (s1 (S i))) (tsub (xsub xb) (s2 (S i)))).
  assert (Hym : wt (sctx Δ C Γ) ymain (cty (Or A B))).
  { apply wt_tpair.
    - eapply wt_xsub; [apply (Hs1 0); reflexivity | exact Hxa].
    - eapply wt_xsub; [apply (Hs2 0); reflexivity | exact Hxb]. }
  assert (Hsm : forall i D, nth_error Γ i = Some D -> wt (sctx Δ C Γ) (sm i) (cty D)).
  { intros i D HD. eapply wt_ysub; eauto. }
  assert (Hsc : forall i D, nth_error Γ i = Some D -> wt (sctx Δ C Γ) (sc i) (cty D)).
  { intros i D HD. unfold sc. rewrite (nth_error_nth' _ _ _ HD).
    apply wt_cond; [apply wt_shs; auto | |].
    - eapply wt_xsub; [apply (Hs1 (S i)); exact HD | exact Hxa].
    - eapply wt_xsub; [apply (Hs2 (S i)); exact HD | exact Hxb]. }
  exists (cond (wty C) zt (tsub (prepend [xa] var) t1) (tsub (prepend [xb] var) t2)), (mergeS Γ sm sc).
  split; [|split].
  - apply wt_cond; auto; eapply wt_hsub; eauto.
  - intros i D HD. apply wt_mergeS; eauto using wf_nth.
  - intros xs y ns Hx Hy Hn Hh.
    destruct (merge_sem _ _ _ _ _ _ Hx Hn HwΓ (fun i C HC => inst_s _ _ _ _ _ _ _ (Hsm i C HC) Hx Hy Hn) Hh)
      as [Hhm Hhc].
    set (t0i := tsub (prepend xs ns) t0).
    assert (Ht0i : typing [] t0i (wty (Or A B))) by (eapply inst_t; eauto).
    assert (Hymi : typing [] (tsub (prepend (y :: xs) ns) ymain) (cty (Or A B))) by (eapply inst_s; eauto).
    assert (HO : Dsem (Or A B) t0i (tsub (prepend (y :: xs) ns) ymain) ns).
    { apply H0; auto. apply (Hyps_ext' _ _ _ _ _ Hhm). intro i. apply inst_ysub. }
    apply (D_or _ _ Δ) in HO; [|split; [ exact HwAB | ]; repeat split; auto].
    assert (Hxai : typing [] (tsub (prepend xs ns) xa) (wty A)) by (eapply inst_t; eauto).
    assert (Hxbi : typing [] (tsub (prepend xs ns) xb) (wty B)) by (eapply inst_t; eauto).
    destruct HO as [[Hz HA]|[[m Hm] HB]].
    + eapply Dsem_red; [apply cond_0; exact Hz | apply star_refl|]. rewrite inst_hsub.
      apply H1; auto; [apply XT_cons; auto|]. apply Hyps_cons.
      * cbv beta. rewrite <- inst_xsub.
        eapply Dsem_fwd; [apply star_refl | apply star_pi1 | exact HA].
      * cbv beta. intros i D HD. specialize (Hhc i D HD). cbv beta in Hhc.
        unfold sc in Hhc. rewrite tsub_cond, inst_shs, inst_xsub in Hhc.
        eapply Dsem_fwd; [apply star_refl | apply cond_0; exact Hz | exact Hhc].
    + eapply Dsem_red; [eapply cond_S; exact Hm | apply star_refl|]. rewrite inst_hsub.
      apply H2; auto; [apply XT_cons; auto|]. apply Hyps_cons.
      * cbv beta. rewrite <- inst_xsub.
        eapply Dsem_fwd; [apply star_refl | apply star_pi2 | exact HB].
      * cbv beta. intros i D HD. specialize (Hhc i D HD). cbv beta in Hhc.
        unfold sc in Hhc. rewrite tsub_cond, inst_shs, !inst_xsub in Hhc.
        eapply Dsem_fwd; [apply star_refl | eapply cond_S; exact Hm | exact Hhc].
Qed.

(** Inserting a number variable after the hypotheses. *)
Lemma prepend_lt_indep {X} (xs:list X) f g k : k < length xs -> prepend xs f k = prepend xs g k.
Proof. revert k. induction xs; intros [|k] H; simpl in *; auto; try lia. apply IHxs. lia. Qed.

Lemma ins_prepend {X} (xs:list X) ns a k : ins (length xs) a (prepend xs ns) k = prepend xs (prepend [a] ns) k.
Proof.
  unfold ins. destruct (Nat.ltb_spec k (length xs)); [apply prepend_lt_indep; auto|].
  destruct (Nat.eqb_spec k (length xs)) as [->|].
  - pose proof (prepend_ge xs (prepend [a] ns) 0) as E. rewrite Nat.add_0_r in E. rewrite E. reflexivity.
  - rewrite !prepend_ge' by lia. destruct (k - length xs) eqn:E; [lia|]. simpl. f_equal. lia.
Qed.

Lemma tsub_ins ρ n a f k : tsub ρ (ins n a f k) = ins n (tsub ρ a) (fun k => tsub ρ (f k)) k.
Proof. unfold ins. destruct (k <? n); [|destruct (k =? n)]; reflexivity. Qed.

Lemma ins_ext {X} n (a:X) f g k : (forall k, f k = g k) -> ins n a f k = ins n a g k.
Proof. intro H. unfold ins. destruct (k <? n); [|destruct (k =? n)]; auto. Qed.

Lemma wt_ins Δ Γ n a f : (forall k, k < n -> wt Δ (f k) (Γ k)) -> wt Δ a (Γ n) ->
  (forall k, n < k -> wt Δ (f (pred k)) (Γ k)) -> forall k, wt Δ (ins n a f k) (Γ k).
Proof.
  intros H1 H2 H3 k. unfold ins. destruct (Nat.ltb_spec k n); auto.
  destruct (Nat.eqb_spec k n) as [->|]; auto. apply H3. lia.
Qed.

Lemma hctx_shift {Δ:nat -> sort} Γ : hctx Δ (map fshift Γ) = hctx Δ Γ.
Proof. unfold hctx. rewrite map_map. f_equal. apply map_ext. intro. apply wty_subst. Qed.

Lemma sctx_shift {Δ:nat -> sort} A Γ : sctx Δ A (map fshift Γ) = sctx Δ A Γ.
Proof.
  unfold sctx. replace (map wty (map fshift Γ)) with (map wty Γ); [reflexivity|].
  rewrite map_map. apply map_ext. intro. symmetry. apply wty_subst.
Qed.

Lemma XT_shift Γ xs : XT Γ xs -> XT (map fshift Γ) xs.
Proof. induction 1; simpl; constructor; auto. unfold fshift. rewrite wty_subst. auto. Qed.

Lemma XT_unshift Γ xs : XT (map fshift Γ) xs -> XT Γ xs.
Proof.
  revert xs. induction Γ as [|D Γ IH]; intros xs H; inversion H; subst; constructor.
  - unfold fshift in *. match goal with Hd : typing _ _ (wty (fsubst _ _)) |- _ => rewrite wty_subst in Hd; exact Hd end.
  - apply IH. assumption.
Qed.

Lemma nth_error_shift Γ i D : nth_error (map fshift Γ) i = Some D -> exists D', D = fshift D' /\ nth_error Γ i = Some D'.
Proof.
  intro H. rewrite nth_error_map in H. destruct (nth_error Γ i) as [D'|]; [|discriminate].
  injection H as <-. eauto.
Qed.

Lemma nth_error_shift' Γ i D : nth_error Γ i = Some D -> nth_error (map fshift Γ) i = Some (fshift D).
Proof. intro H. rewrite nth_error_map, H. reflexivity. Qed.

Lemma D_shift1 A x y z ns : Dsem (fshift A) x y (prepend [z] ns) <-> Dsem A x y ns.
Proof. rewrite D_shift. apply Dsem_ext. reflexivity. Qed.

Lemma Ns_star ns z z' : star z z' -> forall j, star (prepend [z] ns j) (prepend [z'] ns j).
Proof. intros H [|j]; simpl; auto using star_refl. Qed.

(** The hypothesis context, with a variable of sort [s] inserted after
    the hypotheses. *)
Lemma hctx_lt' {Δ Δ':nat -> sort} Γ k : k < length Γ -> hctx Δ Γ k = hctx Δ' Γ k.
Proof. intro H. unfold hctx. apply prepend_lt_indep. rewrite length_map. exact H. Qed.

Lemma hctx_n {Δ:nat -> sort} s Γ : hctx (scons s Δ) Γ (length Γ) = sty s.
Proof. unfold hctx. rewrite prepend_ge'; rewrite length_map; [ rewrite Nat.sub_diag; reflexivity | lia ]. Qed.

Lemma hctx_gt {Δ:nat -> sort} s Γ k : length Γ < k -> hctx (scons s Δ) Γ k = hctx Δ Γ (pred k).
Proof.
  intro H. unfold hctx. rewrite !prepend_ge' by (rewrite length_map; lia). rewrite length_map.
  unfold Vty. replace (k - length Γ) with (S (pred k - length Γ)) by lia. reflexivity.
Qed.

Lemma rem_hctx {Δ:nat -> sort} s Γ k : rem (length Γ) (hctx (scons s Δ) Γ) k = hctx Δ Γ k.
Proof.
  unfold rem. destruct (Nat.ltb_spec k (length Γ)); [ apply hctx_lt'; auto | ].
  rewrite hctx_gt by lia. reflexivity.
Qed.

Lemma hctx_plus {Δ:nat -> sort} Γ j : hctx Δ Γ (length Γ + j) = Vty Δ j.
Proof. unfold hctx. rewrite <- (length_map wty Γ). apply prepend_ge. Qed.

Lemma R_allI {Δ:nat -> sort} Γ s A : Real (scons s Δ) (map fshift Γ) A -> Real Δ Γ (All s A).
Proof.
  intros [t [s0 [Ht [Hs H]]]]. rewrite hctx_shift in Ht.
  set (n := length Γ).
  set (ρ := prepend [pi2 (sty s) (cty A) (var 0)] (ins n (pi1 (sty s) (cty A) (var 0)) shs)).
  exists (lam_at (hctx (scons s Δ) Γ) n t), (fun i => tsub ρ (s0 i)). split; [|split].
  - apply (wt_ext (rem n (hctx (scons s Δ) Γ))); [ apply rem_hctx | ].
    replace (wty (All s A)) with (TAr (hctx (scons s Δ) Γ n) (wty A)) by (unfold n; rewrite hctx_n; reflexivity).
    apply wt_lam_at. exact Ht.
  - intros i D HD. apply (wt_tsub (sctx (scons s Δ) A Γ)).
    { rewrite <- sctx_shift. replace (cty D) with (cty (fshift D)) by apply cty_subst.
      apply Hs, nth_error_shift', HD. }
    intros [|k]; simpl; [wtac|].
    change (wt (sctx Δ (All s A) Γ) (ins n (pi1 (sty s) (cty A) (var 0)) shs k) (hctx (scons s Δ) Γ k)).
    revert k. apply wt_ins.
    + intros k Hk. apply wt_var'. change (hctx Δ Γ k = hctx (scons s Δ) Γ k). apply hctx_lt'. exact Hk.
    + unfold n. rewrite hctx_n. wtac.
    + intros k Hk. destruct k; [lia|]. apply wt_var'. simpl.
      change (hctx Δ Γ k = hctx (scons s Δ) Γ (S k)). rewrite hctx_gt by (unfold n in *; lia). reflexivity.
  - intros xs y ns Hx Hy Hn Hh.
    pose proof (XT_length _ _ Hx) as Hlen.
    apply D_all.
    eapply Dsem_red; [apply star_lam_at | apply star_refl|].
    rewrite (tsub_ext (ins n _ _) (prepend xs (prepend [pi1 (sty s) (cty A) y] ns)))
      by (intro k; unfold n; rewrite <- Hlen; apply ins_prepend).
    assert (Hz : typing [] (pi1 (sty s) (cty A) y) (sty s)) by (apply typing_pi1; exact Hy).
    apply H; auto using XT_shift; [apply typing_pi2; exact Hy | apply Ns_cons; auto |].
    intros i D HD. apply nth_error_shift in HD as [D' [-> HD]].
    apply D_shift1. specialize (Hh i D' HD). cbv beta in Hh |- *.
    rewrite tsub_comp in Hh. erewrite tsub_ext; [exact Hh|].
    intros [|k]; [reflexivity|].
    change (prepend xs (prepend [pi1 (sty s) (cty A) y] ns) k =
            tsub (prepend (y :: xs) ns) (ins n (pi1 (sty s) (cty A) (var 0)) shs k)).
    rewrite tsub_ins. unfold n. rewrite <- Hlen, <- ins_prepend. apply ins_ext. reflexivity.
Qed.

Lemma wt_tr_at {Δ:nat -> sort} Γ' k t s : (forall j, Γ' (k + j) = Vty Δ j) -> wsort Δ t s ->
  wt Γ' (tsub (fun j => var (k + j)) (tr t)) (sty s).
Proof.
  intros H Ht. eapply wt_tsub; [ apply (wt_tr (Vty Δ) Δ t s); [ reflexivity | exact Ht ] | ].
  intro j. apply wt_var'. apply H.
Qed.

Lemma inst_tr_at xs ns t : tsub (prepend xs ns) (tsub (fun j => var (length xs + j)) (tr t)) = tsub ns (tr t).
Proof. rewrite tsub_comp. apply tsub_ext. intro j. apply prepend_ge. Qed.

Lemma R_allE {Δ:nat -> sort} Γ s A r : wsort Δ r s -> Real Δ Γ (All s A) -> Real Δ Γ (sub1 A r).
Proof.
  intros Hr [t [s0 [Ht [Hs H]]]].
  set (n := length Γ).
  set (rt := tsub (fun j => var (n + j)) (tr r)).
  set (rts := tsub (fun j => var (S n + j)) (tr r)).
  assert (Hrt : wt (hctx Δ Γ) rt (sty s)) by (apply (wt_tr_at (Δ:=Δ)); [ intro; apply hctx_plus | exact Hr ]).
  assert (Hrts : wt (sctx Δ (sub1 A r) Γ) rts (sty s)).
  { apply (wt_tr_at (Δ:=Δ)); [ intro j; change (hctx Δ Γ (n + j) = Vty Δ j); apply hctx_plus | exact Hr ]. }
  assert (EW : wty (sub1 A r) = wty A) by apply wty_subst.
  assert (EC : cty (sub1 A r) = cty A) by apply cty_subst.
  exists (app (sty s) t rt), (fun i => tsub (ysub (tpair (sty s) (cty A) rts (var 0))) (s0 i)). split; [|split].
  - rewrite EW. econstructor; eauto.
  - intros i D HD. eapply wt_ysub; [eauto|]. apply wt_tpair; auto. apply wt_var'. simpl. auto.
  - intros xs y ns Hx Hy Hn Hh.
    pose proof (XT_length _ _ Hx) as Hlen.
    set (rr := tsub ns (tr r)).
    assert (Hrr : typing [] rr (sty s)) by (eapply typing_tr; eauto).
    assert (Erts : tsub (prepend (y :: xs) ns) rts = rr).
    { unfold rts, n. rewrite <- Hlen. apply (inst_tr_at (y :: xs)). }
    assert (Ert : tsub (prepend xs ns) rt = rr) by (unfold rt, n; rewrite <- Hlen; apply inst_tr_at).
    assert (HA : Dsem (All s A) (tsub (prepend xs ns) t) (tpair (sty s) (cty A) rr y) ns).
    { apply H; auto.
      - rewrite EC in Hy. unfold tpair. repeat econstructor; auto.
      - apply (Hyps_ext' _ _ _ _ _ Hh). intro i. apply inst_ysub_eq.
        unfold tpair. cbn [tsub]. rewrite Erts. reflexivity. }
    apply D_all in HA. apply D_sub1. cbn [tsub]. rewrite Ert. fold rr.
    exact (proj1 (Dsem_star _ _ _ _ _ _ _ (star_app_r _ _ _ _ (star_pi1 _ _ _ _ _ _)) (star_pi2 _ _ _ _ _ _)
                    (Ns_star _ _ _ (star_pi1 _ _ _ _ _ _))) HA).
Qed.

Lemma R_exI {Δ:nat -> sort} Γ s A r : wsort Δ r s -> Real Δ Γ (sub1 A r) -> Real Δ Γ (Ex s A).
Proof.
  intros Hr [t [s0 [Ht [Hs H]]]].
  set (n := length Γ).
  set (rt := tsub (fun j => var (n + j)) (tr r)).
  assert (Hrt : wt (hctx Δ Γ) rt (sty s)) by (apply (wt_tr_at (Δ:=Δ)); [ intro; apply hctx_plus | exact Hr ]).
  assert (EW : wty (sub1 A r) = wty A) by apply wty_subst.
  assert (EC : cty (sub1 A r) = cty A) by apply cty_subst.
  assert (ES : sctx Δ (sub1 A r) Γ = sctx Δ (Ex s A) Γ) by (unfold sctx; simpl; rewrite EC; reflexivity).
  exists (tpair (sty s) (wty A) rt t), s0. split; [|split].
  - rewrite EW in Ht. apply wt_tpair; auto.
  - intros i D HD. rewrite <- ES. auto.
  - intros xs y ns Hx Hy Hn Hh.
    pose proof (XT_length _ _ Hx) as Hlen.
    assert (Ert : tsub (prepend xs ns) rt = tsub ns (tr r)) by (unfold rt, n; rewrite <- Hlen; apply inst_tr_at).
    apply D_ex.
    assert (HA : Dsem (sub1 A r) (tsub (prepend xs ns) t) y ns).
    { apply H; auto. simpl in Hy. rewrite EC. exact Hy. }
    apply D_sub1 in HA.
    refine (proj2 (Dsem_star _ _ _ _ _ _ _ (star_pi2 _ _ _ _ _ _) (star_refl _) _) HA).
    intros [|j]; [|apply star_refl]. cbn [prepend]. unfold pi1, tpair. cbn [tsub].
    rewrite Ert. apply star_pi1.
Qed.

Lemma R_exE {Δ:nat -> sort} Γ s A B : Forall (wf Δ) Γ ->
  Real Δ Γ (Ex s A) -> Real (scons s Δ) (A :: map fshift Γ) (fshift B) -> Real Δ Γ B.
Proof.
  intros HwΓ [t0 [s0 [Ht0 [Hs0 H0]]]] [t1 [s1 [Ht1 [Hs1 H1]]]].
  set (n := length Γ).
  set (xa := pi2 (sty s) (wty A) t0). set (zt := pi1 (sty s) (wty A) t0).
  assert (Hxa : wt (hctx Δ Γ) xa (wty A)) by (unfold xa; wtac; exact Ht0).
  assert (Hzt : wt (hctx Δ Γ) zt (sty s)) by (unfold zt; wtac; exact Ht0).
  set (σ := prepend [xa] (ins n zt var)).
  set (τ := prepend [var 0; tsub shs xa] (ins n (tsub shs zt) shs)).
  assert (Hτ : forall M T, wt (sctx (scons s Δ) (fshift B) (A :: map fshift Γ)) M T -> wt (sctx Δ B Γ) (tsub τ M) T).
  { intros M T HM. eapply wt_tsub; [exact HM|]. intros [|[|k]].
    - apply wt_var'. change (cty B = cty (fshift B)). symmetry. apply cty_subst.
    - apply wt_shs. exact Hxa.
    - change (wt (sctx Δ B Γ) (ins n (tsub shs zt) shs k) (hctx (scons s Δ) (map fshift Γ) k)). rewrite hctx_shift.
      revert k. apply wt_ins.
      + intros k Hk. apply wt_var'. change (hctx Δ Γ k = hctx (scons s Δ) Γ k). apply hctx_lt'. exact Hk.
      + unfold n. rewrite hctx_n. apply wt_shs. exact Hzt.
      + intros k Hk. destruct k; [lia|]. apply wt_var'. simpl.
        change (hctx Δ Γ k = hctx (scons s Δ) Γ (S k)). rewrite hctx_gt by (unfold n in *; lia). reflexivity. }
  pose (sm := fun i => tsub (ysub (tsub τ (s1 0))) (s0 i)).
  pose (ss := fun i => tsub τ (s1 (S i))).
  assert (Hsm : forall i D, nth_error Γ i = Some D -> wt (sctx Δ B Γ) (sm i) (cty D)).
  { intros i D HD. eapply wt_ysub; [apply Hs0, HD|]. apply Hτ. exact (Hs1 0 A eq_refl). }
  assert (Hss : forall i D, nth_error Γ i = Some D -> wt (sctx Δ B Γ) (ss i) (cty D)).
  { intros i D HD. apply Hτ. replace (cty D) with (cty (fshift D)) by apply cty_subst.
    apply (Hs1 (S i)). apply nth_error_shift', HD. }
  exists (tsub σ t1), (mergeS Γ sm ss). split; [|split].
  - eapply wt_tsub; [unfold fshift in Ht1; rewrite wty_subst in Ht1; exact Ht1|].
    intros [|k]; [exact Hxa|].
    change (wt (hctx Δ Γ) (ins n zt var k) (hctx (scons s Δ) (map fshift Γ) k)). rewrite hctx_shift.
    revert k. apply wt_ins.
    + intros k Hk. apply wt_var'. apply hctx_lt'. exact Hk.
    + unfold n. rewrite hctx_n. exact Hzt.
    + intros k Hk. apply wt_var'. rewrite hctx_gt by (unfold n in *; lia). reflexivity.
  - intros i D HD. apply wt_mergeS; eauto using wf_nth.
  - intros xs y ns Hx Hy Hn Hh.
    pose proof (XT_length _ _ Hx) as Hlen.
    destruct (merge_sem _ _ _ _ _ _ Hx Hn HwΓ (fun i C HC => inst_s _ _ _ _ _ _ _ (Hsm i C HC) Hx Hy Hn) Hh)
      as [Hhm Hhs].
    set (t0i := tsub (prepend xs ns) t0).
    assert (Ht0i : typing [] t0i (wty (Ex s A))) by (eapply inst_t; eauto).
    set (xai := pi2 (sty s) (wty A) t0i). set (zti := pi1 (sty s) (wty A) t0i).
    assert (Hxai : typing [] xai (wty A)) by (apply typing_pi2; exact Ht0i).
    assert (Hzti : typing [] zti (sty s)) by (apply typing_pi1; exact Ht0i).
    assert (Eτ : forall M, tsub (prepend (y :: xs) ns) (tsub τ M) =
                           tsub (prepend (y :: xai :: xs) (prepend [zti] ns)) M).
    { intro M. rewrite tsub_comp. apply tsub_ext. intros [|[|k]]; [reflexivity | apply inst_shs |].
      change (tsub (prepend (y :: xs) ns) (ins n (tsub shs zt) shs k) = prepend xs (prepend [zti] ns) k).
      rewrite tsub_ins, inst_shs. unfold n. rewrite <- Hlen, <- ins_prepend. apply ins_ext. reflexivity. }
    assert (Eσ : tsub (prepend xs ns) (tsub σ t1) = tsub (prepend (xai :: xs) (prepend [zti] ns)) t1).
    { rewrite tsub_comp. apply tsub_ext. intros [|k]; [reflexivity|].
      change (tsub (prepend xs ns) (ins n zt var k) = prepend xs (prepend [zti] ns) k).
      rewrite tsub_ins. unfold n. rewrite <- Hlen, <- ins_prepend. apply ins_ext. reflexivity. }
    assert (Hyi : typing [] (tsub (prepend (y :: xs) ns) (tsub τ (s1 0))) (cty A)).
    { eapply inst_s; [apply Hτ; exact (Hs1 0 A eq_refl) | auto | auto | auto]. }
    assert (HE : Dsem (Ex s A) t0i (tsub (prepend (y :: xs) ns) (tsub τ (s1 0))) ns).
    { apply H0; auto. apply (Hyps_ext' _ _ _ _ _ Hhm). intro i. apply inst_ysub. }
    apply D_ex in HE. rewrite Eτ in HE.
    rewrite Eσ. apply D_shift1 with (z := zti).
    apply H1; auto.
    + apply XT_cons; auto using XT_shift.
    + unfold fshift. rewrite cty_subst. exact Hy.
    + apply Ns_cons; auto.
    + apply Hyps_cons; [exact HE|].
      intros i D' HD'. apply nth_error_shift in HD' as [D [-> HD]].
      apply D_shift1. specialize (Hhs i D HD). cbv beta in Hhs. unfold ss in Hhs. rewrite Eτ in Hhs.
      exact Hhs.
Qed.

(** Axioms with trivial realizers. *)
Lemma R_axiom {Δ:nat -> sort} Γ A : wf Δ A -> (forall x y ns, DT A Δ x y ns -> Dsem A x y ns) -> Real Δ Γ A.
Proof.
  intros Hw H. exists (zero (wty A)), (zeros Γ). split; [apply wt_zero | split; [intros; apply wt_zeros; auto|]].
  intros xs y ns Hx Hy Hn _. rewrite tsub_zero. apply H. split; [ exact Hw | ]. repeat split; auto using typing_zero.
Qed.

Lemma tr_value Δ ns t : Ns Δ ns -> wsort Δ t sN -> exists k, star (tsub ns (tr t)) (num k).
Proof. intros Hn Ht. apply T_eval, (typing_tr Δ ns t sN Hn Ht). Qed.

Lemma R_refl {Δ:nat -> sort} Γ t : wsort Δ t sN -> Real Δ Γ (Eq t t).
Proof.
  intro Ht. apply R_axiom; [ split; auto | ]. intros x y ns [_ [_ [_ Hn]]]. apply (D_eq Δ); auto.
  destruct (tr_value Δ ns t Hn Ht) as [k Hk]. eauto.
Qed.

Lemma R_plus0 {Δ:nat -> sort} Γ t : wsort Δ t sN -> Real Δ Γ (Eq (tplus t tz) t).
Proof.
  intro Ht. apply R_axiom; [ split; repeat constructor; auto | ]. intros x y ns [_ [_ [_ Hn]]].
  apply (D_eq Δ); repeat constructor; auto.
  destruct (tr_value Δ ns t Hn Ht) as [k Hk]. exists k. split; auto.
  cbn [tr]. rewrite tsub_addT. eapply star_trans; [apply addT_eval; [exact Hk | apply (star_refl (num 0))]|].
  rewrite Nat.add_0_r. apply star_refl.
Qed.

Lemma R_plusS {Δ:nat -> sort} Γ s t : wsort Δ s sN -> wsort Δ t sN ->
  Real Δ Γ (Eq (tplus s (ts t)) (ts (tplus s t))).
Proof.
  intros Hs Ht. apply R_axiom; [ split; repeat constructor; auto | ]. intros x y ns [_ [_ [_ Hn]]].
  apply (D_eq Δ); repeat constructor; auto.
  destruct (tr_value Δ ns s Hn Hs) as [a Ha]. destruct (tr_value Δ ns t Hn Ht) as [b Hb].
  exists (S (a + b)). cbn [tr]. rewrite !tsub_addT. split.
  - rewrite <- Nat.add_succ_r. apply addT_eval; auto. simpl. apply star_app_r. exact Hb.
  - simpl. apply star_app_r. apply addT_eval; auto.
Qed.

Lemma R_mult0 {Δ:nat -> sort} Γ t : wsort Δ t sN -> Real Δ Γ (Eq (tmult t tz) tz).
Proof.
  intro Ht. apply R_axiom; [ split; repeat constructor; auto | ]. intros x y ns [_ [_ [_ Hn]]].
  apply (D_eq Δ); repeat constructor; auto.
  destruct (tr_value Δ ns t Hn Ht) as [k Hk]. exists 0. split; [|apply star_refl].
  cbn [tr]. rewrite tsub_mulT. eapply star_trans; [apply mulT_eval; [exact Hk | apply (star_refl (num 0))]|].
  rewrite Nat.mul_0_r. apply star_refl.
Qed.

Lemma R_multS {Δ:nat -> sort} Γ s t : wsort Δ s sN -> wsort Δ t sN ->
  Real Δ Γ (Eq (tmult s (ts t)) (tplus (tmult s t) s)).
Proof.
  intros Hs Ht. apply R_axiom; [ split; repeat constructor; auto | ]. intros x y ns [_ [_ [_ Hn]]].
  apply (D_eq Δ); repeat constructor; auto.
  destruct (tr_value Δ ns s Hn Hs) as [a Ha]. destruct (tr_value Δ ns t Hn Ht) as [b Hb].
  exists (a * b + a). cbn [tr]. rewrite tsub_addT, !tsub_mulT. split.
  - rewrite <- Nat.mul_succ_r. apply mulT_eval; auto. simpl. apply star_app_r. exact Hb.
  - apply addT_eval; auto. apply mulT_eval; auto.
Qed.

Lemma R_succ_ne {Δ:nat -> sort} Γ t : wsort Δ t sN -> Real Δ Γ (Neg (Eq (ts t) tz)).
Proof.
  intro Ht. apply R_axiom; [ simpl; repeat constructor; auto | ].
  intros x y ns HT. unfold Neg. apply (D_imp _ _ Δ); auto. cbv zeta. intro HE.
  destruct HT as [_ [_ [_ Hn]]]. apply (D_eq Δ) in HE; repeat constructor; auto. destruct HE as [m [H1 H2]].
  change (star (num 0) (num m)) in H2. apply star_from_num in H2. apply num_inj in H2. subst m.
  destruct (tr_value Δ ns t Hn Ht) as [k Hk].
  assert (H3 : star (tsub ns (tr (ts t))) (num (S k))) by (simpl; apply star_app_r; exact Hk).
  pose proof (star_num_unique _ _ _ H1 H3). discriminate.
Qed.

Lemma R_succ_inj {Δ:nat -> sort} Γ s t : wsort Δ s sN -> wsort Δ t sN ->
  Real Δ Γ (Eq (ts s) (ts t)) -> Real Δ Γ (Eq s t).
Proof.
  intros Hs' Ht' [t0 [s0 [Ht [Hs H]]]]. exists t0, s0. split; [exact Ht | split; [exact Hs|]].
  intros xs y ns Hx Hy Hn Hh. specialize (H xs y ns Hx Hy Hn Hh).
  apply (D_eq Δ) in H; repeat constructor; auto. apply (D_eq Δ); auto. destruct H as [m [H1 H2]].
  destruct (tr_value Δ ns s Hn Hs') as [a Ha]. destruct (tr_value Δ ns t Hn Ht') as [b Hb].
  assert (Ea : star (tsub ns (tr (ts s))) (num (S a))) by (simpl; apply star_app_r; exact Ha).
  assert (Eb : star (tsub ns (tr (ts t))) (num (S b))) by (simpl; apply star_app_r; exact Hb).
  pose proof (star_num_unique _ _ _ Ea H1). pose proof (star_num_unique _ _ _ Eb H2).
  assert (a = b) by lia. subst. eauto.
Qed.

Lemma sctx_cty {Δ:nat -> sort} A A' Γ : cty A = cty A' -> sctx Δ A Γ = sctx Δ A' Γ.
Proof. intro E. unfold sctx. rewrite E. reflexivity. Qed.

Lemma R_leib {Δ:nat -> sort} Γ A a b : Forall (wf Δ) Γ -> wsort Δ a sN -> wsort Δ b sN ->
  Real Δ Γ (Eq a b) -> Real Δ Γ (sub1 A a) -> Real Δ Γ (sub1 A b).
Proof.
  intros HwΓ Ha' Hb' [t1 [s1 [Ht1 [Hs1 H1]]]] [t2 [s2 [Ht2 [Hs2 H2]]]].
  assert (EW : wty (sub1 A a) = wty (sub1 A b)) by (unfold sub1; rewrite !wty_subst; reflexivity).
  assert (EC : cty (sub1 A a) = cty (sub1 A b)) by (unfold sub1; rewrite !cty_subst; reflexivity).
  pose (sa := fun i => tsub (ysub Zc) (s1 i)).
  assert (Hsa : forall i D, nth_error Γ i = Some D -> wt (sctx Δ (sub1 A b) Γ) (sa i) (cty D)).
  { intros i D HD. eapply wt_ysub; [apply Hs1, HD | constructor]. }
  assert (Hs2' : forall i D, nth_error Γ i = Some D -> wt (sctx Δ (sub1 A b) Γ) (s2 i) (cty D)).
  { intros i D HD. rewrite <- (sctx_cty _ _ _ EC). auto. }
  exists t2, (mergeS Γ sa s2). split; [rewrite <- EW; exact Ht2 | split].
  - intros i D HD. apply wt_mergeS; eauto using wf_nth.
  - intros xs y ns Hx Hy Hn Hh.
    destruct (merge_sem _ _ _ _ _ _ Hx Hn HwΓ (fun i C HC => inst_s _ _ _ _ _ _ _ (Hsa i C HC) Hx Hy Hn) Hh)
      as [Hha Hhb].
    assert (HE : Dsem (Eq a b) (tsub (prepend xs ns) t1) Zc ns).
    { apply H1; auto; [constructor|]. apply (Hyps_ext' _ _ _ _ _ Hha). intro i. apply inst_ysub. }
    apply (D_eq Δ) in HE; auto. destruct HE as [m [Ham Hbm]].
    assert (HA : Dsem (sub1 A a) (tsub (prepend xs ns) t2) y ns) by (apply H2; auto; rewrite EC; auto).
    apply D_sub1 in HA. apply D_sub1.
    refine (proj2 (Dsem_star _ _ _ _ _ _ _ (star_refl _) (star_refl _) (Ns_star _ _ _ Hbm)) _).
    exact (proj1 (Dsem_star _ _ _ _ _ _ _ (star_refl _) (star_refl _) (Ns_star _ _ _ Ham)) HA).
Qed.

(** Induction: the witness of [∀x A] is defined by the recursor, at the
    type of the witnesses of [A]. *)
Lemma R_ind {Δ:nat -> sort} Γ A : Real Δ [] (sub1 A tz) -> Real (scons sN Δ) [A] (fsubst suc_sub A) ->
  Real Δ Γ (All sN A).
Proof.
  intros [t0 [s0 [Ht0 [_ H0]]]] [t1 [s1 [Ht1 [Hs1 H1]]]].
  set (n := length Γ). set (WA := wty A).
  set (HΓ := hctx (scons sN Δ) Γ).
  assert (EW0 : wty (sub1 A tz) = WA) by apply wty_subst.
  assert (EW1 : wty (fsubst suc_sub A) = WA) by apply wty_subst.
  assert (EC0 : cty (sub1 A tz) = cty A) by apply cty_subst.
  assert (EC1 : cty (fsubst suc_sub A) = cty A) by apply cty_subst.
  assert (Hplus : forall j, HΓ (S n + j) = Vty Δ j).
  { intro j. unfold HΓ. rewrite hctx_gt by (unfold n; lia). simpl. apply hctx_plus. }
  set (C2 := prepend [WA; TN] HΓ).
  set (base := tsub (fun j => var (S n + j)) t0).
  set (M := tsub (dsub (var 0) (var 1) (fun j => var (3 + n + j))) t1).
  set (stepF := lam_at (prepend [TN] HΓ) 0 (lam_at C2 0 M)).
  set (rec := app (TAr TN (TAr WA WA)) (app WA (app TN (Rc WA) (var n)) base) stepF).
  assert (Hbase : wt HΓ base WA).
  { eapply wt_tsub; [rewrite <- EW0; exact Ht0|]. intro j. apply wt_var'. rewrite Hplus. reflexivity. }
  assert (HM : wt C2 M WA).
  { eapply wt_tsub; [rewrite <- EW1; exact Ht1|].
    intros [|[|j]]; apply wt_var'; try reflexivity.
    change (HΓ (S (n + j)) = Vty Δ j). apply (Hplus j). }
  assert (Hstep : wt HΓ stepF (TAr TN (TAr WA WA))).
  { apply (wt_ext (rem 0 (prepend [TN] HΓ))); [reflexivity|].
    apply wt_lam_at. apply (wt_ext (rem 0 C2)); [reflexivity|]. apply wt_lam_at. exact HM. }
  assert (Hrec : wt HΓ rec WA).
  { unfold rec. econstructor; [econstructor; [econstructor; [constructor|] | exact Hbase] | exact Hstep].
    apply wt_var'. unfold HΓ, n. apply hctx_n. }
  exists (lam_at HΓ n rec), (zeros Γ). split; [|split].
  - apply (wt_ext (rem n HΓ)); [ apply rem_hctx | ].
    replace (wty (All sN A)) with (TAr (HΓ n) WA) by (unfold HΓ, n; rewrite hctx_n; reflexivity).
    apply wt_lam_at. exact Hrec.
  - intros i D HD. apply wt_zeros. exact HD.
  - intros xs y ns Hx Hy Hn _.
    pose proof (XT_length _ _ Hx) as Hlen.
    set (z := pi1 TN (cty A) y).
    assert (Hz : typing [] z TN) by (apply typing_pi1; exact Hy).
    set (ρ' := prepend xs (prepend [z] ns)).
    assert (Hρ' : forall i, typing [] (ρ' i) (HΓ i)) by (apply hctx_typed; auto; apply (Ns_cons Δ sN); auto).
    set (base' := tsub ρ' base). set (step' := tsub ρ' stepF).
    assert (Ebase : base' = tsub ns t0).
    { unfold base', base. rewrite tsub_comp. apply tsub_ext. intro j. unfold ρ'. cbn [tsub].
      rewrite prepend_ge' by (unfold n in *; lia).
      replace (S n + j - length xs) with (S j) by (unfold n in *; lia). reflexivity. }
    pose (Fm := fun m => app (TAr TN (TAr WA WA)) (app WA (app TN (Rc WA) (num m)) base') step').
    assert (HbaseT : typing [] base' WA) by (eapply wt_typing; eauto).
    assert (HstepT : typing [] step' (TAr TN (TAr WA WA))) by (eapply wt_typing; eauto).
    assert (HF : forall m, typing [] (Fm m) WA).
    { intro m. unfold Fm.
      econstructor; [econstructor; [econstructor; [constructor | apply typing_num] | exact HbaseT] | exact HstepT]. }
    assert (Hclaim : forall m y', typing [] y' (cty A) -> Dsem A (Fm m) y' (prepend [num m] ns)).
    { induction m as [|m IH]; intros y' Hy'.
      - eapply Dsem_red; [apply star_one, st_R0; reflexivity | apply star_refl|].
        rewrite Ebase.
        assert (H := H0 [] y' ns (Forall2_nil _) ltac:(rewrite EC0; exact Hy') Hn
                        ltac:(intros i D HD; destruct i; discriminate)).
        apply D_sub1 in H. rewrite (tsub_ext (prepend [] ns) ns) in H by reflexivity. exact H.
      - eapply Dsem_red; [apply star_one, st_RS; apply is_num_num | apply star_refl|].
        eapply Dsem_red; [| apply star_refl |].
        { eapply star_trans; [apply star_app_l; unfold step', stepF; apply star_lam_at|].
          apply star_lam_at. }
        assert (EM : tsub (ins 0 (Fm m) (ins 0 (num m) ρ')) M = tsub (prepend [Fm m] (prepend [num m] ns)) t1).
        { unfold M. rewrite tsub_comp. apply tsub_ext. intros [|[|j]]; try reflexivity.
          change (ρ' (S (n + j)) = ns j). unfold ρ'.
          rewrite prepend_ge' by (unfold n in *; lia).
          replace (S (n + j) - length xs) with (S j) by (unfold n in *; lia). reflexivity. }
        change (Dsem A (tsub (ins 0 (Fm m) (ins 0 (num m) ρ')) M) y' (prepend [num (S m)] ns)).
        rewrite EM.
        assert (HXT : XT [A] [Fm m]) by (constructor; [exact (HF m) | constructor]).
        assert (Hy'' : typing [] y' (cty (fsubst suc_sub A))) by (rewrite EC1; exact Hy').
        assert (Hn' : Ns (scons sN Δ) (prepend [num m] ns)) by (apply (Ns_cons Δ sN); auto using typing_num).
        assert (HH : Hyps [A] [Fm m] (fun i => tsub (prepend [y'; Fm m] (prepend [num m] ns)) (s1 i))
                          (prepend [num m] ns)).
        { apply Hyps_cons; [|intros i D HD; destruct i; discriminate].
          apply IH. eapply inst_s; [exact (Hs1 0 A eq_refl) | exact HXT | exact Hy'' | exact Hn']. }
        assert (H := H1 [Fm m] y' (prepend [num m] ns) HXT Hy'' Hn' HH).
        apply D_subst in H.
        refine (proj1 (Dsem_ext _ _ _ _ _ _) H). intros [|j]; reflexivity. }
    apply D_all.
    destruct (T_eval _ Hz) as [k Hk].
    eapply Dsem_red; [apply star_lam_at | apply star_refl|].
    rewrite (tsub_ext (ins n z (prepend xs ns)) ρ') by (intro i; unfold n, ρ'; rewrite <- Hlen; apply ins_prepend).
    refine (proj2 (Dsem_star A _ (Fm k) _ _ _ _ _ (star_refl _) (Ns_star _ _ _ Hk))
                  (Hclaim k _ (typing_pi2 _ _ _ Hy))).
    unfold rec, Fm. cbn [tsub]. fold base' step'.
    apply star_app_l, star_app_l, star_app_r.
    unfold ρ'. unfold n. rewrite <- Hlen, <- (Nat.add_0_r (length xs)), prepend_ge. exact Hk.
Qed.

(** Induction on trees: the witness of [∀x^O A] is defined by the
    recursor [R^O].  Its correctness is proved by induction on the
    ordinal [μ] of the tree, which is smaller at every branch. *)
Lemma R_indO {Δ:nat -> sort} Γ A : Real Δ [] (sub1 A tzO) ->
  Real (scons sF Δ) [All sN (fsubst fap_sub A)] (fsubst sup_sub A) -> Real Δ Γ (All sO A).
Proof.
  intros [t0 [s0 [Ht0 [_ H0]]]] [t1 [s1 [Ht1 [Hs1 H1]]]].
  set (n := length Γ). set (WA := wty A).
  set (HΓ := hctx (scons sO Δ) Γ).
  assert (EW0 : wty (sub1 A tzO) = WA) by apply wty_subst.
  assert (EW1 : wty (fsubst sup_sub A) = WA) by apply wty_subst.
  assert (EC0 : cty (sub1 A tzO) = cty A) by apply cty_subst.
  assert (EC1 : cty (fsubst sup_sub A) = cty A) by apply cty_subst.
  assert (EWH : wty (All sN (fsubst fap_sub A)) = TAr TN WA) by (simpl; rewrite wty_subst; reflexivity).
  assert (Hplus : forall j, HΓ (S n + j) = Vty Δ j).
  { intro j. unfold HΓ. rewrite hctx_gt by (unfold n; lia). simpl. apply hctx_plus. }
  set (C2 := prepend [TAr TN WA; TAr TN TO] HΓ).
  set (base := tsub (fun j => var (S n + j)) t0).
  set (M := tsub (dsub (var 0) (var 1) (fun j => var (3 + n + j))) t1).
  set (stepF := lam_at (prepend [TAr TN TO] HΓ) 0 (lam_at C2 0 M)).
  set (rec := app (GO WA) (app WA (app TO (ROc WA) (var n)) base) stepF).
  assert (Hbase : wt HΓ base WA).
  { eapply wt_tsub; [rewrite <- EW0; exact Ht0|]. intro j. apply wt_var'. rewrite Hplus. reflexivity. }
  assert (HM : wt C2 M WA).
  { eapply wt_tsub; [rewrite <- EW1; exact Ht1|].
    intros [|[|j]]; apply wt_var'.
    - exact (eq_sym EWH).
    - reflexivity.
    - change (HΓ (S (n + j)) = Vty Δ j). apply (Hplus j). }
  assert (Hstep : wt HΓ stepF (GO WA)).
  { apply (wt_ext (rem 0 (prepend [TAr TN TO] HΓ))); [reflexivity|].
    apply wt_lam_at. apply (wt_ext (rem 0 C2)); [reflexivity|]. apply wt_lam_at. exact HM. }
  assert (Hrec : wt HΓ rec WA).
  { unfold rec. econstructor; [econstructor; [econstructor; [constructor|] | exact Hbase] | exact Hstep].
    apply wt_var'. unfold HΓ, n. apply hctx_n. }
  exists (lam_at HΓ n rec), (zeros Γ). split; [|split].
  - apply (wt_ext (rem n HΓ)); [ apply rem_hctx | ].
    replace (wty (All sO A)) with (TAr (HΓ n) WA) by (unfold HΓ, n; rewrite hctx_n; reflexivity).
    apply wt_lam_at. exact Hrec.
  - intros i D HD. apply wt_zeros. exact HD.
  - intros xs y ns Hx Hy Hn _.
    pose proof (XT_length _ _ Hx) as Hlen.
    set (z := pi1 (sty sO) (cty A) y).
    assert (Hz : typing [] z TO) by (apply typing_pi1; exact Hy).
    set (ρ' := prepend xs (prepend [z] ns)).
    assert (Hρ' : forall i, typing [] (ρ' i) (HΓ i)) by (apply hctx_typed; auto; apply (Ns_cons Δ sO); auto).
    set (base' := tsub ρ' base). set (step' := tsub ρ' stepF).
    assert (Ebase : base' = tsub ns t0).
    { unfold base', base. rewrite tsub_comp. apply tsub_ext. intro j. unfold ρ'. cbn [tsub].
      rewrite prepend_ge' by (unfold n in *; lia).
      replace (S n + j - length xs) with (S j) by (unfold n in *; lia). reflexivity. }
    assert (HbaseT : typing [] base' WA) by (eapply wt_typing; eauto).
    assert (HstepT : typing [] step' (GO WA)) by (eapply wt_typing; eauto).
    pose (Fτ := fun τ => app (GO WA) (app WA (app TO (ROc WA) τ) base') step').
    assert (EM : forall f G, tsub (ins 0 G (ins 0 f ρ')) M = tsub (prepend [G] (prepend [f] ns)) t1).
    { intros f G. unfold M. rewrite tsub_comp. apply tsub_ext. intros [|[|j]]; try reflexivity.
      change (ρ' (S (n + j)) = ns j). unfold ρ'.
      rewrite prepend_ge' by (unfold n in *; lia).
      replace (S (n + j) - length xs) with (S j) by (unfold n in *; lia). reflexivity. }
    assert (Hclaim : forall τ, typing [] τ TO -> forall y', typing [] y' (cty A) ->
                       Dsem A (Fτ τ) y' (prepend [τ] ns)).
    { intro τ. induction τ as [τ IH] using
        (well_founded_induction (wf_inverse_image _ _ Defs.ord_lt HowardMeasure.μ Defs.ord_lt_wf)).
      intros Hτ y' Hy'.
      destruct (HowardMeasure.O_value τ Hτ) as [Hz0|[V [f [Hs Hf]]]].
      - (* the tree [0_O] *)
        assert (Hred : star (Fτ τ) base').
        { eapply star_trans; [ apply star_app_l, star_app_l, star_app_r, Hz0 | ]. apply star_one, st_RO0. }
        refine (proj2 (Dsem_star A _ base' _ _ _ _ Hred (star_refl _) (Ns_star _ _ _ Hz0)) _).
        rewrite Ebase.
        assert (H := H0 [] y' ns (Forall2_nil _) ltac:(rewrite EC0; exact Hy') Hn
                        ltac:(intros i D HD; destruct i; discriminate)).
        apply D_sub1 in H. rewrite (tsub_ext (prepend [] ns) ns) in H by reflexivity. exact H.
      - (* the tree [Sup f] *)
        assert (Hsup : typing [] (app V Supc f) TO) by (eapply star_typing; eauto).
        assert (EV : V = TAr TN TO).
        { apply typing_app in Hsup as [HS _]. inversion HS. reflexivity. }
        subst V.
        set (G := rfapp WA f base' step').
        assert (HG : typing [] G (TAr TN WA)) by (apply typing_rfapp; auto).
        assert (Hred : star (Fτ τ) (tsub (prepend [G] (prepend [f] ns)) t1)).
        { eapply star_trans; [ apply star_app_l, star_app_l, star_app_r, Hs | ].
          eapply star_step; [ apply st_ROS | ]. unfold rostep. fold G.
          eapply star_trans; [ apply star_app_l; unfold step', stepF; apply star_lam_at | ].
          eapply star_trans; [ apply star_lam_at | ]. rewrite EM. apply star_refl. }
        refine (proj2 (Dsem_star A _ _ _ _ _ _ Hred (star_refl _) (Ns_star _ _ _ Hs)) _).
        assert (HXT : XT [All sN (fsubst fap_sub A)] [G]) by (constructor; [ rewrite EWH; exact HG | constructor ]).
        assert (Hy'' : typing [] y' (cty (fsubst sup_sub A))) by (rewrite EC1; exact Hy').
        assert (Hn' : Ns (scons sF Δ) (prepend [f] ns)) by (apply (Ns_cons Δ sF); auto).
        assert (HH : Hyps [All sN (fsubst fap_sub A)] [G]
                          (fun i => tsub (prepend [y'; G] (prepend [f] ns)) (s1 i)) (prepend [f] ns)).
        { apply Hyps_cons; [|intros i D HD; destruct i; discriminate].
          set (c := tsub (prepend [y'; G] (prepend [f] ns)) (s1 0)).
          assert (Hc : typing [] c (cty (All sN (fsubst fap_sub A)))).
          { eapply inst_s; [ exact (Hs1 0 _ eq_refl) | exact HXT | exact Hy'' | exact Hn' ]. }
          simpl in Hc. rewrite cty_subst in Hc.
          apply D_all. apply D_subst. rewrite (cty_subst A fap_sub).
          assert (Hk : typing [] (pi1 (sty sN) (cty A) c) TN).
          { apply typing_pi1. exact Hc. }
          destruct (T_eval _ Hk) as [m Hm].
          assert (Hlt : Defs.ord_lt (HowardMeasure.μ (app TN f (num m))) (HowardMeasure.μ τ)).
          { eapply Defs.ord_lt_le_trans; [ apply HowardMeasure.μ_branch; exact Hsup | ].
            apply (HowardMeasure.μ_star _ _ _ Hs Hτ). }
          assert (IHm := IH _ Hlt ltac:(econstructor; [ exact Hf | apply typing_num ])
                           (pi2 (sty sN) (cty A) c)
                           ltac:(apply typing_pi2; exact Hc)).
          refine (proj2 (Dsem_star A _ (Fτ (app TN f (num m))) _ _ _ _ _ (star_refl _) _) IHm).
          + eapply star_trans; [ apply star_app_r, Hm | ]. apply star_one. eapply st_RF, is_num_num.
          + intros [|j]; [ | apply star_refl ]. cbn [tr fap_sub tsub prepend].
            apply star_app_r. exact Hm. }
        assert (H := H1 [G] y' (prepend [f] ns) HXT Hy'' Hn' HH).
        apply D_subst in H. refine (proj1 (Dsem_ext _ _ _ _ _ _) H). intros [|j]; reflexivity. }
    apply D_all.
    eapply Dsem_red; [apply star_lam_at | apply star_refl|].
    rewrite (tsub_ext (ins n z (prepend xs ns)) ρ') by (intro i; unfold n, ρ'; rewrite <- Hlen; apply ins_prepend).
    replace (tsub ρ' rec) with (Fτ z).
    + apply Hclaim; [ exact Hz | apply typing_pi2; exact Hy ].
    + unfold rec, Fτ. cbn [tsub]. fold base' step'. f_equal. f_equal. f_equal.
      unfold ρ', n. rewrite <- Hlen, <- (Nat.add_0_r (length xs)), prepend_ge. reflexivity.
Qed.

(** Composition [λx. f (g x)], as [S (K f) g]. *)
Definition comp (X Y Z:ty) (f g:term) : term :=
  app (TAr X Y) (app (TAr X (TAr Y Z)) (Sc X Y Z) (Kt (TAr Y Z) X f)) g.

Lemma wt_comp Γ X Y Z f g : wt Γ f (TAr Y Z) -> wt Γ g (TAr X Y) -> wt Γ (comp X Y Z f g) (TAr X Z).
Proof. intros. unfold comp, Kt. repeat econstructor; eauto. Qed.

Lemma star_comp X Y Z f g W x : star (app W (comp X Y Z f g) x) (app Y f (app X g x)).
Proof.
  unfold comp, Kt. eapply star_step; [ apply st_S | ].
  eapply star_step; [ apply st_l, st_K | ]. apply star_refl.
Qed.

Lemma tsub_comp_t ρ X Y Z f g : tsub ρ (comp X Y Z f g) = comp X Y Z (tsub ρ f) (tsub ρ g).
Proof. reflexivity. Qed.

(** Choice of trees: [∀n ∃y^O A(n,y) → ∃f ∀n A(n, f·n)] is realized by
    [Φ ↦ (π₁ ∘ Φ, π₂ ∘ Φ)], with the counterexample passed back
    unchanged. *)
Lemma R_ac {Δ:nat -> sort} Γ A : wf (scons sO (scons sN Δ)) A ->
  Real Δ Γ (Imp (All sN (Ex sO A)) (Ex sF (All sN (fsubst ac_sub A)))).
Proof.
  intro HwA.
  set (P := All sN (Ex sO A)). set (A' := fsubst ac_sub A). set (Q := Ex sF (All sN A')).
  assert (EW' : wty A' = wty A) by apply wty_subst.
  assert (EC' : cty A' = cty A) by apply cty_subst.
  set (WA := wty A). set (CA := cty A).
  assert (EWP : wty P = TAr TN (TPr TO WA)) by reflexivity.
  assert (EWQ : wty Q = TPr (TAr TN TO) (TAr TN WA)) by (unfold Q; simpl; rewrite EW'; reflexivity).
  assert (ECP : cty P = TPr TN CA) by reflexivity.
  assert (ECQ : cty Q = TPr TN CA) by (unfold Q; simpl; rewrite EC'; reflexivity).
  set (ctx := prepend [wty P] (hctx Δ Γ)).
  set (body := tpair (TAr TN TO) (TAr TN WA)
                 (comp TN (TPr TO WA) TO (P1c TO WA) (var 0))
                 (comp TN (TPr TO WA) WA (P2c TO WA) (var 0))).
  set (f := lam_at ctx 0 body).
  set (g := Kt (TAr (cty Q) (cty Q)) (wty P) (It (cty Q))).
  assert (Hbody : wt ctx body (wty Q)).
  { rewrite EWQ. unfold body. apply wt_tpair; apply wt_comp; try constructor;
      apply wt_var'; reflexivity. }
  assert (Hf : wt (hctx Δ Γ) f (TAr (wty P) (wty Q))).
  { apply (wt_ext (rem 0 ctx)); [ reflexivity | ]. apply wt_lam_at. exact Hbody. }
  assert (Hg : wt (hctx Δ Γ) g (TAr (wty P) (TAr (cty Q) (cty P)))).
  { unfold g. rewrite ECP, <- ECQ. apply wt_Kt, wt_It. }
  exists (tpair (TAr (wty P) (wty Q)) (TAr (wty P) (TAr (cty Q) (cty P))) f g), (zeros Γ).
  split; [ apply wt_tpair; auto | split; [ intros; apply wt_zeros; auto | ] ].
  intros xs y ns Hx Hy Hn _.
  set (ti := tsub (prepend xs ns) (tpair (TAr (wty P) (wty Q)) (TAr (wty P) (TAr (cty Q) (cty P))) f g)).
  assert (Hti : typing [] ti (wty (Imp P Q))) by (eapply inst_t; [ apply wt_tpair; eauto | eauto | eauto ]).
  apply (D_imp _ _ Δ); [ split; [ simpl; split; auto; apply wf_ac; exact HwA | repeat split; auto ] | ].
  cbv zeta. intro HP.
  set (a := pi1 (wty P) (cty Q) y). set (v := pi2 (wty P) (cty Q) y).
  assert (Ha : typing [] a (wty P)) by (apply typing_pi1; exact Hy).
  assert (Hv : typing [] v (cty Q)) by (apply typing_pi2; exact Hy).
  (* the counterexample is passed back unchanged *)
  assert (Eg : star (app (cty Q) (app (wty P) (pi2 (TAr (wty P) (wty Q)) (TAr (wty P) (TAr (cty Q) (cty P))) ti) a) v) v).
  { eapply star_trans; [ apply star_app_l, star_app_l, star_pi2 | ].
    unfold g, Kt. cbn [tsub].
    eapply star_step; [ apply st_l, st_K | ]. apply star_It. }
  apply (Dsem_fwd _ _ _ _ _ _ (star_refl _) Eg) in HP.
  (* the witness pairs the two components of [Φ] *)
  assert (Ef : star (app (wty P) (pi1 (TAr (wty P) (wty Q)) (TAr (wty P) (TAr (cty Q) (cty P))) ti) a)
                    (tsub (ins 0 a (prepend xs ns)) body)).
  { eapply star_trans; [ apply star_app_l, star_pi1 | ]. unfold f. apply star_lam_at. }
  eapply Dsem_red; [ exact Ef | apply star_refl | ].
  unfold body. cbn [tsub].
  set (F1 := comp TN (TPr TO WA) TO (P1c TO WA) a).
  set (F2 := comp TN (TPr TO WA) WA (P2c TO WA) a).
  unfold Q. apply D_ex.
  set (WQ := wty (All sN A')).
  refine (proj2 (Dsem_star _ _ F2 _ _ _ (prepend [F1] ns) (star_pi2 _ _ _ _ _ _) (star_refl _)
                   (Ns_star _ _ _ (star_pi1 _ _ _ _ _ _))) _).
  apply D_all. rewrite EC'. apply D_subst.
  set (k := pi1 (sty sN) CA v).
  unfold P in HP. apply D_all in HP. cbn [cty] in HP. apply D_ex in HP. cbn [sty] in HP.
  refine (proj2 (Dsem_star A (app (sty sN) F2 k) (pi2 TO WA (app TN a k)) _ _ _ _ _ (star_refl _) _) HP).
  - apply star_comp.
  - intros [|[|j]]; cbn [ac_sub tr tsub prepend]; try apply star_refl.
    apply star_comp.
Qed.

(** ** Soundness and consistency *)

Theorem HAO_sound Δ Γ A : HAO Δ Γ A -> Forall (wf Δ) Γ -> Real Δ Γ A.
Proof.
  intro H. induction H; intro HΓ.
  - (* hyp *) apply R_hyp; auto.
  - (* botE *) apply R_botE; auto.
  - (* andI *) apply R_andI; auto. split; eapply prov_wf; eauto.
  - (* andE1 *) eapply R_andE1; [ eapply prov_wf; eauto | auto ].
  - (* andE2 *) eapply R_andE2; [ eapply prov_wf; eauto | auto ].
  - (* orI1 *) apply R_orI1; auto. split; [ eapply prov_wf; eauto | auto ].
  - (* orI2 *) apply R_orI2; auto. split; [ auto | eapply prov_wf; eauto ].
  - (* orE *) assert (Hw : wf Δ (Or A B)) by (eapply prov_wf; eauto).
    assert (HA : wf Δ A) by apply Hw. assert (HB : wf Δ B) by apply Hw.
    exact (R_orE Γ A B C HΓ Hw (IHprov1 HΓ) (IHprov2 (Forall_cons _ HA HΓ)) (IHprov3 (Forall_cons _ HB HΓ))).
  - (* impI *) apply R_impI; [ split; [ auto | eapply prov_wf; [ eauto | constructor; auto ] ] | ].
    apply IHprov. constructor; auto.
  - (* impE *) eapply R_impE; [ exact HΓ | eapply prov_wf; eauto | auto | auto ].
  - (* allI *) apply R_allI. apply IHprov. apply Forall_wf_shift. exact HΓ.
  - (* allE *) eapply R_allE; eauto.
  - (* exI *) eapply R_exI; eauto.
  - (* exE *) assert (Hw : wf Δ (Ex s A)) by (eapply prov_wf; eauto).
    eapply R_exE; [ exact HΓ | auto | ]. apply IHprov2. constructor; [ exact Hw | apply Forall_wf_shift; exact HΓ ].
  - (* refl *) apply R_refl; auto.
  - (* leib *) assert (Hw : wf Δ (Eq s t)) by (eapply prov_wf; eauto). destruct Hw as [Hs Ht].
    exact (R_leib Γ A s t HΓ Hs Ht (IHprov1 HΓ) (IHprov2 HΓ)).
  - (* succ_ne *) apply R_succ_ne; auto.
  - (* succ_inj *) assert (Hw : wf Δ (Eq (ts s) (ts t))) by (eapply prov_wf; eauto). destruct Hw as [Hs Ht].
    inversion Hs; inversion Ht; subst. apply R_succ_inj; auto.
  - (* plus0 *) apply R_plus0; auto.
  - (* plusS *) apply R_plusS; auto.
  - (* mult0 *) apply R_mult0; auto.
  - (* multS *) apply R_multS; auto.
  - (* ind *) apply R_ind; [ apply IHprov1; constructor | apply IHprov2; constructor; auto ].
  - (* indO *) apply R_indO; [ apply IHprov1; constructor | apply IHprov2; constructor; [ | constructor ] ].
    simpl. apply wf_fap. exact H.
  - (* ac *) apply R_ac; auto.
Qed.

(** The theory of abstract constructive ordinals is consistent. *)
Theorem HAO_consistent Δ : ~ HAO Δ [] Bot.
Proof.
  intro H. destruct (HAO_sound Δ [] Bot H (Forall_nil _)) as [t [s [Ht [_ HR]]]].
  set (ns := fun j => zero (sty (Δ j))).
  apply (D_bot (tsub (prepend [] ns) t) Zc ns).
  apply HR.
  - constructor.
  - constructor.
  - intro j. apply typing_zero.
  - intros i B HB. destruct i; discriminate.
Qed.
