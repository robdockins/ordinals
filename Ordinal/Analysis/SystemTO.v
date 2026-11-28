From Stdlib Require Import Arith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
Import ListNotations.

(** * Combinatory System T with tree ordinals: Howard's T_O

    Gödel's T in combinatory form with pairs ([SystemTCL]), extended by
    a type [O] of tree ordinals, after Howard, "A system of abstract
    constructive ordinals" (JSL 37, 1972).  The new constants are

    - [0_O : O] and [Sup : (N → O) → O], the constructors, and
    - the recursor [R^O_C : O → C → ((N → O) → (N → C) → C) → C], with
      [R^O 0_O a b ⇒ a] and
      [R^O (Sup f) a b ⇒ b f (Rf f a b)], and
    - its unfolding [Rf_C : (N → O) → C → GO C → N → C], with
      [Rf f a b n ⇒ R^O (f n) a b] for a numeral [n].

    [Rf f a b] is [λn. R^O (f n) a b].  It could be written with the
    combinators, but that term contains the unapplied recursor; as a
    constant, the recursion step keeps [R^O] applied, which our ordinal
    assignment needs ([HowardPlan.md], milestone 3a).  Howard's recursor
    Φ (1972, (2.19)–(2.20)) has the same equations.

    As for the recursor on [N], which fires only on numerals, the
    recursor on [O] fires only when its first argument has the form of a
    constructor: [0_O] or [Sup f] (with [f] arbitrary).

    This file gives the syntax, typing, subject reduction, confluence
    (Takahashi's method, as in [SystemTCL]), and the shape of closed
    normal terms.  Strong normalization is the subject of the ordinal
    assignment below the Bachmann–Howard ordinal; until then the
    evaluation theorems ([T_value_of_SN], [O_value_of_SN]) take it as a
    hypothesis.

    Comparison with Howard's theory V (1972, §2): V has a minimal object
    [J u] for each number [u], told apart by [ρ (J u) = u + 1], and
    equations at all types; T_O has one minimal object [0_O], and its
    semantics is given by reduction.  Howard's predecessor function [δ]
    is the derived term [deltat]; [Jt n] is the finite tree of height
    [n], not Howard's [J].  Neither difference affects the heights:
    Howard's size of a tree is [1 + height]. *)

(** ** Types and terms *)

Inductive ty : Set :=
| TN : ty
| TO : ty
| TAr : ty -> ty -> ty
| TPr : ty -> ty -> ty.

(** Applications are annotated with the type of the argument. *)
Inductive term : Set :=
| var : nat -> term
| Kc : ty -> ty -> term            (* [K_{A,B} : A → B → A] *)
| Sc : ty -> ty -> ty -> term      (* [S_{A,B,C} : (A → B → C) → (A → B) → A → C] *)
| Zc : term
| Suc : term
| Rc : ty -> term                  (* [R_C : N → C → (N → C → C) → C] *)
| ZOc : term                       (* [0_O : O] *)
| Supc : term                      (* [Sup : (N → O) → O] *)
| ROc : ty -> term                 (* [R^O_C : O → C → ((N → O) → (N → C) → C) → C] *)
| Pc : ty -> ty -> term            (* [P_{A,B} : A → B → A × B] *)
| P1c : ty -> ty -> term           (* [π₁ : A × B → A] *)
| P2c : ty -> ty -> term           (* [π₂ : A × B → B] *)
| RFc : ty -> term                 (* [Rf_C : (N → O) → C → GO C → N → C] *)
| app : ty -> term -> term -> term.

(** The type of the step argument of [R^O_C]. *)
Definition GO (C:ty) : ty := TAr (TAr TN TO) (TAr (TAr TN C) C).
Definition ROty (C:ty) : ty := TAr TO (TAr C (TAr (GO C) C)).
Definition RFty (C:ty) : ty := TAr (TAr TN TO) (TAr C (TAr (GO C) (TAr TN C))).

Inductive typing (Γ:list ty) : term -> ty -> Prop :=
| T_var x A : nth_error Γ x = Some A -> typing Γ (var x) A
| T_K A B : typing Γ (Kc A B) (TAr A (TAr B A))
| T_S A B C : typing Γ (Sc A B C) (TAr (TAr A (TAr B C)) (TAr (TAr A B) (TAr A C)))
| T_Z : typing Γ Zc TN
| T_Suc : typing Γ Suc (TAr TN TN)
| T_R C : typing Γ (Rc C) (TAr TN (TAr C (TAr (TAr TN (TAr C C)) C)))
| T_ZO : typing Γ ZOc TO
| T_Sup : typing Γ Supc (TAr (TAr TN TO) TO)
| T_RO C : typing Γ (ROc C) (ROty C)
| T_P A B : typing Γ (Pc A B) (TAr A (TAr B (TPr A B)))
| T_P1 A B : typing Γ (P1c A B) (TAr (TPr A B) A)
| T_P2 A B : typing Γ (P2c A B) (TAr (TPr A B) B)
| T_RF C : typing Γ (RFc C) (RFty C)
| T_app A B M N : typing Γ M (TAr A B) -> typing Γ N A -> typing Γ (app A M N) B.

Fixpoint num (n:nat) : term :=
  match n with O => Zc | S n => app TN Suc (num n) end.

Fixpoint is_num (t:term) : option nat :=
  match t with
  | Zc => Some O
  | app TN Suc t => option_map S (is_num t)
  | _ => None
  end.

Lemma is_num_num n : is_num (num n) = Some n.
Proof. induction n as [|n IH]; simpl; auto. rewrite IH. reflexivity. Qed.

Lemma is_num_spec t n : is_num t = Some n -> t = num n.
Proof.
  revert n. induction t as [| | | | | | | | | | | | |A M _ N IHN]; intros m H; simpl in H; try discriminate.
  - injection H as <-. reflexivity.
  - destruct A; try discriminate. destruct M; try discriminate.
    destruct (is_num N) as [k|] eqn:E; simpl in H; try discriminate.
    injection H as <-. simpl. rewrite (IHN k eq_refl). reflexivity.
Qed.

(** ** The recursion step for [O] *)

(** [Rf_C f a b], fully applied but for the numeral. *)
Definition rfapp (C:ty) (f a b:term) : term :=
  app (GO C) (app C (app (TAr TN TO) (RFc C) f) a) b.

(** The contractum of [R^O_C (Sup f) a b]. *)
Definition rostep (C:ty) (f a b:term) : term :=
  app (TAr TN C) (app (TAr TN TO) b f) (rfapp C f a b).

(** [R^O_C t a b], fully applied. *)
Definition roapp (C:ty) (t a b:term) : term :=
  app (GO C) (app C (app TO (ROc C) t) a) b.

(** ** Reduction

    The recursor on [N] reduces when its first argument is a numeral, as
    in Howard (1970); the recursor on [O] when its first argument is a
    constructor. *)
Inductive step : term -> term -> Prop :=
| st_K A B X Y a b : step (app Y (app X (Kc A B) a) b) a
| st_S A B C X Y W a b c :
    step (app W (app Y (app X (Sc A B C) a) b) c) (app B (app A a c) (app A b c))
| st_R0 C X Y W t a b : is_num t = Some O -> step (app W (app Y (app X (Rc C) t) a) b) a
| st_RS C X Y W t n a b : is_num t = Some (S n) ->
    step (app W (app Y (app X (Rc C) t) a) b)
         (app C (app TN b (num n)) (app (TAr TN (TAr C C)) (app C (app TN (Rc C) (num n)) a) b))
| st_RO0 C X Y W a b : step (app W (app Y (app X (ROc C) ZOc) a) b) a
| st_ROS C X Y W V f a b :
    step (app W (app Y (app X (ROc C) (app V Supc f)) a) b) (rostep C f a b)
| st_RF C X Y W U f a b n m : is_num n = Some m ->
    step (app U (app W (app Y (app X (RFc C) f) a) b) n) (roapp C (app TN f n) a b)
| st_P1 A B C D X Y Z a b : step (app X (P1c A B) (app Y (app Z (Pc C D) a) b)) a
| st_P2 A B C D X Y Z a b : step (app X (P2c A B) (app Y (app Z (Pc C D) a) b)) b
| st_l A M M' N : step M M' -> step (app A M N) (app A M' N)
| st_r A M N N' : step N N' -> step (app A M N) (app A M N').

Lemma num_normal n M : step (num n) M -> False.
Proof.
  revert M. induction n as [|n IH]; intros M H; inversion H; subst.
  - inversion H4.
  - eapply IH; eauto.
Qed.

(** ** Typing facts *)

Lemma typing_app Γ A M N T : typing Γ (app A M N) T -> typing Γ M (TAr A T) /\ typing Γ N A.
Proof. intro H. inversion H; subst; auto. Qed.

Lemma typing_unique Γ M A : typing Γ M A -> forall B, typing Γ M B -> A = B.
Proof.
  intro H. induction H; intros T HT; inversion HT; subst; auto; try congruence.
  match goal with Hm : typing _ M (TAr _ T) |- _ => apply IHtyping1 in Hm; congruence end.
Qed.

Lemma typing_num Γ n : typing Γ (num n) TN.
Proof. induction n; simpl; repeat econstructor; eauto. Qed.

Lemma typing_rfapp Γ C f a b :
  typing Γ f (TAr TN TO) -> typing Γ a C -> typing Γ b (GO C) ->
  typing Γ (rfapp C f a b) (TAr TN C).
Proof. intros. unfold rfapp. repeat (econstructor; eauto). Qed.

Lemma typing_rostep Γ C f a b :
  typing Γ f (TAr TN TO) -> typing Γ a C -> typing Γ b (GO C) ->
  typing Γ (rostep C f a b) C.
Proof.
  intros Hf Ha Hb. unfold rostep.
  econstructor; [econstructor; eauto | apply typing_rfapp; auto].
Qed.

Lemma typing_roapp Γ C t a b :
  typing Γ t TO -> typing Γ a C -> typing Γ b (GO C) -> typing Γ (roapp C t a b) C.
Proof. intros. unfold roapp. repeat (econstructor; eauto). Qed.

Theorem subject_reduction Γ M M' A : step M M' -> typing Γ M A -> typing Γ M' A.
Proof.
  intro H. revert A. induction H; intros T HT.
  - apply typing_app in HT as [H1 _]. apply typing_app in H1 as [H1 H2].
    inversion H1; subst. congruence.
  - apply typing_app in HT as [H1 Hc]. apply typing_app in H1 as [H1 Hb].
    apply typing_app in H1 as [H1 Ha]. inversion H1; subst.
    repeat econstructor; eauto.
  - apply typing_app in HT as [H1 _]. apply typing_app in H1 as [H1 Ha].
    apply typing_app in H1 as [H1 _]. inversion H1; subst. exact Ha.
  - apply typing_app in HT as [H1 Hb]. apply typing_app in H1 as [H1 Ha].
    apply typing_app in H1 as [H1 Ht]. inversion H1; subst.
    econstructor; [econstructor; [exact Hb | apply typing_num]|].
    econstructor; [econstructor; [econstructor; [constructor | apply typing_num] | exact Ha] | exact Hb].
  - apply typing_app in HT as [H1 _]. apply typing_app in H1 as [H1 Ha].
    apply typing_app in H1 as [H1 _]. inversion H1; subst. exact Ha.
  - apply typing_app in HT as [H1 Hb]. apply typing_app in H1 as [H1 Ha].
    apply typing_app in H1 as [H1 Ht]. inversion H1; subst.
    apply typing_app in Ht as [Hs Hf]. inversion Hs; subst.
    apply typing_rostep; auto.
  - apply typing_app in HT as [H1 Hn]. apply typing_app in H1 as [H1 Hb].
    apply typing_app in H1 as [H1 Ha]. apply typing_app in H1 as [H1 Hf].
    inversion H1; subst. apply typing_roapp; auto. econstructor; eauto.
  - apply typing_app in HT as [H1 Hp]. inversion H1; subst.
    apply typing_app in Hp as [H2 _]. apply typing_app in H2 as [H3 Ha].
    inversion H3; subst. exact Ha.
  - apply typing_app in HT as [H1 Hp]. inversion H1; subst.
    apply typing_app in Hp as [H2 Hb]. apply typing_app in H2 as [H3 _].
    inversion H3; subst. exact Hb.
  - apply typing_app in HT as [H1 H2]. econstructor; eauto.
  - apply typing_app in HT as [H1 H2]. econstructor; eauto.
Qed.

(** ** Reduction sequences *)

Inductive star : term -> term -> Prop :=
| star_refl M : star M M
| star_step M N P : step M N -> star N P -> star M P.

Lemma star_trans M N P : star M N -> star N P -> star M P.
Proof. intro H. induction H; eauto using star. Qed.

Lemma star_one M N : step M N -> star M N.
Proof. eauto using star. Qed.

Lemma star_app_l A M M' N : star M M' -> star (app A M N) (app A M' N).
Proof. induction 1; eauto using star, step. Qed.

Lemma star_app_r A M N N' : star N N' -> star (app A M N) (app A M N').
Proof. induction 1; eauto using star, step. Qed.

Lemma star_app A M M' N N' : star M M' -> star N N' -> star (app A M N) (app A M' N').
Proof. intros. eapply star_trans; [apply star_app_l | apply star_app_r]; eauto. Qed.

Lemma star_RF C f a b n : star (app TN (rfapp C f a b) (num n)) (roapp C (app TN f (num n)) a b).
Proof. apply star_one. eapply st_RF, is_num_num. Qed.

Lemma star_RO0 C a b : star (roapp C ZOc a b) a.
Proof. apply star_one, st_RO0. Qed.

Lemma star_ROS C V f a b : star (roapp C (app V Supc f) a b) (rostep C f a b).
Proof. apply star_one, st_ROS. Qed.

(** ** Confluence

    By Takahashi's method: parallel reduction, and the complete
    development [cd M], which contracts every redex of [M] at once. *)

Inductive par : term -> term -> Prop :=
| p_refl M : par M M
| p_app A M M' N N' : par M M' -> par N N' -> par (app A M N) (app A M' N')
| p_K A B X Y a a' b : par a a' -> par (app Y (app X (Kc A B) a) b) a'
| p_S A B C X Y W a a' b b' c c' : par a a' -> par b b' -> par c c' ->
    par (app W (app Y (app X (Sc A B C) a) b) c) (app B (app A a' c') (app A b' c'))
| p_R0 C X Y W t a a' b : is_num t = Some O -> par a a' ->
    par (app W (app Y (app X (Rc C) t) a) b) a'
| p_RS C X Y W t n a a' b b' : is_num t = Some (S n) -> par a a' -> par b b' ->
    par (app W (app Y (app X (Rc C) t) a) b)
        (app C (app TN b' (num n)) (app (TAr TN (TAr C C)) (app C (app TN (Rc C) (num n)) a') b'))
| p_RO0 C X Y W a a' b : par a a' -> par (app W (app Y (app X (ROc C) ZOc) a) b) a'
| p_ROS C X Y W V f f' a a' b b' : par f f' -> par a a' -> par b b' ->
    par (app W (app Y (app X (ROc C) (app V Supc f)) a) b) (rostep C f' a' b')
| p_RF C X Y W U f f' a a' b b' n m : is_num n = Some m -> par f f' -> par a a' -> par b b' ->
    par (app U (app W (app Y (app X (RFc C) f) a) b) n) (roapp C (app TN f' n) a' b')
| p_P1 A B C D X Y Z a a' b : par a a' -> par (app X (P1c A B) (app Y (app Z (Pc C D) a) b)) a'
| p_P2 A B C D X Y Z a b b' : par b b' -> par (app X (P2c A B) (app Y (app Z (Pc C D) a) b)) b'.

Lemma step_par M N : step M N -> par M N.
Proof. induction 1; eauto 7 using par. Qed.

Lemma star_rostep C f f' a a' b b' : star f f' -> star a a' -> star b b' ->
  star (rostep C f a b) (rostep C f' a' b').
Proof. intros. unfold rostep, rfapp. repeat apply star_app; auto using star_refl. Qed.

Lemma star_roapp C t t' a a' b b' : star t t' -> star a a' -> star b b' ->
  star (roapp C t a b) (roapp C t' a' b').
Proof. intros. unfold roapp. repeat apply star_app; auto using star_refl. Qed.

Lemma par_star M N : par M N -> star M N.
Proof.
  induction 1.
  - apply star_refl.
  - apply star_app; auto.
  - eapply star_step; [apply st_K | auto].
  - eapply star_trans; [apply star_app; [apply star_app; [apply star_app_r|]|]; eauto|].
    apply star_one, st_S.
  - eapply star_step; [apply st_R0; auto | auto].
  - eapply star_trans; [apply star_app; [apply star_app_r|]; eauto|].
    apply star_one, st_RS; auto.
  - eapply star_step; [apply st_RO0 | auto].
  - eapply star_step; [apply st_ROS | apply star_rostep; auto].
  - eapply star_step; [eapply st_RF; eauto | apply star_roapp; auto using star_app, star_refl].
  - eapply star_step; [apply st_P1 | auto].
  - eapply star_step; [apply st_P2 | auto].
Qed.

Fixpoint cd (M:term) : term :=
  match M with
  | app W F c =>
      match F with
      | P1c A B =>
          match c with
          | app Y G b => match G with
                         | app Z H a => match H with Pc _ _ => cd a | _ => app W F (cd c) end
                         | _ => app W F (cd c)
                         end
          | _ => app W F (cd c)
          end
      | P2c A B =>
          match c with
          | app Y G b => match G with
                         | app Z H a => match H with Pc _ _ => cd b | _ => app W F (cd c) end
                         | _ => app W F (cd c)
                         end
          | _ => app W F (cd c)
          end
      | app V G b =>
          match G with
          | Kc _ _ => cd b
          | app Y H a =>
              match H with
              | Sc A B C => app B (app A (cd a) (cd c)) (app A (cd b) (cd c))
              | Rc C =>
                  match is_num a with
                  | Some O => cd b
                  | Some (S n) =>
                      app C (app TN (cd c) (num n))
                          (app (TAr TN (TAr C C)) (app C (app TN (Rc C) (num n)) (cd b)) (cd c))
                  | None => app W (cd F) (cd c)
                  end
              | ROc C =>
                  match a with
                  | ZOc => cd b
                  | app _ K f => match K with
                                 | Supc => rostep C (cd f) (cd b) (cd c)
                                 | _ => app W (cd F) (cd c)
                                 end
                  | _ => app W (cd F) (cd c)
                  end
              | app X K f =>
                  match K with
                  | RFc C => match is_num c with
                             | Some _ => roapp C (app TN (cd f) c) (cd a) (cd b)
                             | None => app W (cd F) (cd c)
                             end
                  | _ => app W (cd F) (cd c)
                  end
              | _ => app W (cd F) (cd c)
              end
          | _ => app W (cd F) (cd c)
          end
      | _ => app W (cd F) (cd c)
      end
  | _ => M
  end.

(** One step of [cd] on an application, with the recursive calls folded. *)
Definition cd_top (W:ty) (F c:term) : term :=
      match F with
      | P1c A B =>
          match c with
          | app Y G b => match G with
                         | app Z H a => match H with Pc _ _ => cd a | _ => app W F (cd c) end
                         | _ => app W F (cd c)
                         end
          | _ => app W F (cd c)
          end
      | P2c A B =>
          match c with
          | app Y G b => match G with
                         | app Z H a => match H with Pc _ _ => cd b | _ => app W F (cd c) end
                         | _ => app W F (cd c)
                         end
          | _ => app W F (cd c)
          end
      | app V G b =>
          match G with
          | Kc _ _ => cd b
          | app Y H a =>
              match H with
              | Sc A B C => app B (app A (cd a) (cd c)) (app A (cd b) (cd c))
              | Rc C =>
                  match is_num a with
                  | Some O => cd b
                  | Some (S n) =>
                      app C (app TN (cd c) (num n))
                          (app (TAr TN (TAr C C)) (app C (app TN (Rc C) (num n)) (cd b)) (cd c))
                  | None => app W (cd F) (cd c)
                  end
              | ROc C =>
                  match a with
                  | ZOc => cd b
                  | app _ K f => match K with
                                 | Supc => rostep C (cd f) (cd b) (cd c)
                                 | _ => app W (cd F) (cd c)
                                 end
                  | _ => app W (cd F) (cd c)
                  end
              | app X K f =>
                  match K with
                  | RFc C => match is_num c with
                             | Some _ => roapp C (app TN (cd f) c) (cd a) (cd b)
                             | None => app W (cd F) (cd c)
                             end
                  | _ => app W (cd F) (cd c)
                  end
              | _ => app W (cd F) (cd c)
              end
          | _ => app W (cd F) (cd c)
          end
      | _ => app W (cd F) (cd c)
      end.

Lemma cd_app_eq W F c : cd (app W F c) = cd_top W F c.
Proof. reflexivity. Qed.

Ltac cd_step :=
  match goal with |- cd (app ?W ?F ?c) = _ =>
    rewrite (cd_app_eq W F c); unfold cd_top; cbv beta iota zeta end.

(** The shapes of an application, as [cd] sees them. *)
Definition is_pair (c:term) : Prop := exists Y Z C D a b, c = app Y (app Z (Pc C D) a) b.

Definition is_ocon (t:term) : Prop := t = ZOc \/ exists V f, t = app V Supc f.

Lemma pair_dec c : is_pair c \/ ~ is_pair c.
Proof.
  unfold is_pair.
  destruct c as [| | | | | | | | | | | | |Y G b];
    try (right; intros [? [? [? [? [? [? E]]]]]]; discriminate).
  destruct G as [| | | | | | | | | | | | |Z H a];
    try (right; intros [? [? [? [? [? [? E]]]]]]; discriminate).
  destruct H; try (right; intros [? [? [? [? [? [? E]]]]]]; discriminate).
  left. do 6 eexists. reflexivity.
Qed.

Lemma cd_P1_nopair W A B c : ~ is_pair c -> cd (app W (P1c A B) c) = app W (P1c A B) (cd c).
Proof.
  intro Hc. rewrite cd_app_eq. unfold cd_top.
  destruct c as [| | | | | | | | | | | | |Y G b]; cbv beta iota zeta; try reflexivity.
  destruct G as [| | | | | | | | | | | | |Z H a]; cbv beta iota zeta; try reflexivity.
  destruct H; cbv beta iota zeta; try (elim Hc; unfold is_pair; do 6 eexists; reflexivity); reflexivity.
Qed.

Lemma cd_P2_nopair W A B c : ~ is_pair c -> cd (app W (P2c A B) c) = app W (P2c A B) (cd c).
Proof.
  intro Hc. rewrite cd_app_eq. unfold cd_top.
  destruct c as [| | | | | | | | | | | | |Y G b]; cbv beta iota zeta; try reflexivity.
  destruct G as [| | | | | | | | | | | | |Z H a]; cbv beta iota zeta; try reflexivity.
  destruct H; cbv beta iota zeta; try (elim Hc; unfold is_pair; do 6 eexists; reflexivity); reflexivity.
Qed.

Lemma ocon_dec t : is_ocon t \/ ~ is_ocon t.
Proof.
  unfold is_ocon.
  destruct t as [| | | | | | | | | | | | |V G f];
    try (right; intros [E|[? [? E]]]; discriminate).
  - left; left; reflexivity.
  - destruct G; try (right; intros [E|[? [? E]]]; discriminate).
    left; right; eauto.
Qed.

Lemma cd_RO_nocon W Y X C t a c : ~ is_ocon t ->
  cd (app W (app Y (app X (ROc C) t) a) c) = app W (cd (app Y (app X (ROc C) t) a)) (cd c).
Proof.
  intro Ht. unfold is_ocon in Ht. rewrite (cd_app_eq W). unfold cd_top.
  destruct t as [| | | | | | | | | | | | |V G f]; cbv beta iota zeta;
    try (elim Ht; left; reflexivity); try reflexivity.
  destruct G; cbv beta iota zeta; try (elim Ht; right; eauto; fail); reflexivity.
Qed.

(** The redex shapes, and what [cd] does on the rest. *)
Definition app_rest (W:ty) (F c:term) : Prop :=
  cd (app W F c) = app W (cd F) (cd c) /\
  (forall X A B a, F <> app X (Kc A B) a) /\
  (forall Y X A B C a b, F <> app Y (app X (Sc A B C) a) b) /\
  (forall Y X C t a, F = app Y (app X (Rc C) t) a -> is_num t = None) /\
  (forall Y X C t a, F = app Y (app X (ROc C) t) a -> ~ is_ocon t) /\
  (forall V Y X C f a b, F = app V (app Y (app X (RFc C) f) a) b -> is_num c = None) /\
  ((exists A B, F = P1c A B \/ F = P2c A B) -> ~ is_pair c).

Lemma app_view W F c :
  (exists X A B a, F = app X (Kc A B) a) \/
  (exists Y X A B C a b, F = app Y (app X (Sc A B C) a) b) \/
  (exists Y X C t a n, F = app Y (app X (Rc C) t) a /\ is_num t = Some n) \/
  (exists Y X C a, F = app Y (app X (ROc C) ZOc) a) \/
  (exists Y X C V f a, F = app Y (app X (ROc C) (app V Supc f)) a) \/
  (exists V Y X C f a b m, F = app V (app Y (app X (RFc C) f) a) b /\ is_num c = Some m) \/
  (exists A B Y Z C D a b, F = P1c A B /\ c = app Y (app Z (Pc C D) a) b) \/
  (exists A B Y Z C D a b, F = P2c A B /\ c = app Y (app Z (Pc C D) a) b) \/
  app_rest W F c.
Proof.
  unfold app_rest.
  Ltac rest := do 8 right; split; [ cd_step; reflexivity | ]; repeat split; intros; try discriminate;
    try match goal with H : exists _ _, _ |- _ => destruct H as [? [? [?|?]]]; discriminate end.
  destruct F as [| | | | | | | | | | A B | A B | |Y G b]; try (rest; fail).
  - destruct (pair_dec c) as [[Y [Z [C [D [a [b ->]]]]]]|Hc];
      [do 6 right; left; do 8 eexists; split; reflexivity|].
    do 8 right. rewrite cd_P1_nopair by exact Hc.
    repeat split; intros; try discriminate. exact Hc.
  - destruct (pair_dec c) as [[Y [Z [C [D [a [b ->]]]]]]|Hc];
      [do 7 right; left; do 8 eexists; split; reflexivity|].
    do 8 right. rewrite cd_P2_nopair by exact Hc.
    repeat split; intros; try discriminate. exact Hc.
  - destruct G as [| | | | | | | | | | | | |X H a]; try (rest; fail).
    + left. eauto.
    + destruct H as [| | | | | | | | | | | | |X0 H0 f0]; try (rest; fail).
      * right; left. eauto 10.
      * destruct (is_num a) as [n|] eqn:E.
        -- right; right; left. eauto 10.
        -- do 8 right. rewrite cd_app_eq. unfold cd_top. cbv beta iota zeta. rewrite E.
           repeat split; intros; try discriminate.
           ++ congruence.
           ++ match goal with H : exists _ _, _ |- _ => destruct H as [? [? [?|?]]]; discriminate end.
      * destruct (ocon_dec a) as [[->|[V [f ->]]]|Ha].
        -- do 3 right; left. eauto 10.
        -- do 4 right; left. eauto 10.
        -- do 8 right. rewrite cd_RO_nocon by exact Ha. repeat split; intros; try discriminate.
           ++ match goal with H : app _ _ _ = app _ _ _ |- _ => injection H as <- <- <- <- <-; exact Ha end.
           ++ match goal with H : exists _ _, _ |- _ => destruct H as [? [? [?|?]]]; discriminate end.
      * destruct H0; try (rest; fail).
        destruct (is_num c) as [m|] eqn:E.
        -- do 5 right; left. eauto 12.
        -- do 8 right. rewrite cd_app_eq. unfold cd_top. cbv beta iota zeta. rewrite E.
           repeat split; intros; try discriminate;
           first [ exact E
                 | match goal with H : exists _ _, _ |- _ => destruct H as [? [? [?|?]]]; discriminate end ].
Qed.

Lemma par_atom M N : par M N -> (forall A F c, M <> app A F c) -> N = M.
Proof. intros H Hm. inversion H; subst; auto; exfalso; eapply Hm; eauto. Qed.

Lemma par_num n N : par (num n) N -> N = num n.
Proof.
  revert N. induction n as [|n IH]; intros N H.
  - apply (par_atom _ _ H). intros; discriminate.
  - inversion H; subst; auto.
    match goal with Hs : par Suc _, Hn : par (num n) _ |- _ =>
      apply par_atom in Hs; [|intros; discriminate]; apply IH in Hn; subst; reflexivity end.
Qed.

Ltac par_head :=
  match goal with Hs : par ?K _ |- _ =>
    apply par_atom in Hs; [|intros; discriminate]; subst; eauto end.

Lemma par_K1 X A B a N : par (app X (Kc A B) a) N -> exists a', N = app X (Kc A B) a' /\ par a a'.
Proof. intro H. inversion H; subst; eauto using par. par_head. Qed.

Lemma par_S1 X A B C a N : par (app X (Sc A B C) a) N -> exists a', N = app X (Sc A B C) a' /\ par a a'.
Proof. intro H. inversion H; subst; eauto using par. par_head. Qed.

Lemma par_S2 Y X A B C a b N : par (app Y (app X (Sc A B C) a) b) N ->
  exists a' b', N = app Y (app X (Sc A B C) a') b' /\ par a a' /\ par b b'.
Proof.
  intro H. inversion H; subst; eauto 6 using par.
  match goal with Hs : par (app _ (Sc _ _ _) _) _ |- _ => apply par_S1 in Hs as [a' [-> Ha]]; eauto end.
Qed.

Lemma par_R1 X C t N : par (app X (Rc C) t) N -> exists t', N = app X (Rc C) t' /\ par t t'.
Proof. intro H. inversion H; subst; eauto using par. par_head. Qed.

Lemma par_R2 Y X C t a N : par (app Y (app X (Rc C) t) a) N ->
  exists t' a', N = app Y (app X (Rc C) t') a' /\ par t t' /\ par a a'.
Proof.
  intro H. inversion H; subst; eauto 6 using par.
  match goal with Hs : par (app _ (Rc _) _) _ |- _ => apply par_R1 in Hs as [t' [-> Ht]]; eauto end.
Qed.

Lemma par_RO1 X C t N : par (app X (ROc C) t) N -> exists t', N = app X (ROc C) t' /\ par t t'.
Proof. intro H. inversion H; subst; eauto using par. par_head. Qed.

Lemma par_RO2 Y X C t a N : par (app Y (app X (ROc C) t) a) N ->
  exists t' a', N = app Y (app X (ROc C) t') a' /\ par t t' /\ par a a'.
Proof.
  intro H. inversion H; subst; eauto 6 using par.
  match goal with Hs : par (app _ (ROc _) _) _ |- _ => apply par_RO1 in Hs as [t' [-> Ht]]; eauto end.
Qed.

Lemma par_RF1 X C f N : par (app X (RFc C) f) N -> exists f', N = app X (RFc C) f' /\ par f f'.
Proof. intro H. inversion H; subst; eauto using par. par_head. Qed.

Lemma par_RF2 Y X C f a N : par (app Y (app X (RFc C) f) a) N ->
  exists f' a', N = app Y (app X (RFc C) f') a' /\ par f f' /\ par a a'.
Proof.
  intro H. inversion H; subst; eauto 6 using par.
  match goal with Hs : par (app _ (RFc _) _) _ |- _ => apply par_RF1 in Hs as [f' [-> Hf]]; eauto end.
Qed.

Lemma par_RF3 W Y X C f a b N : par (app W (app Y (app X (RFc C) f) a) b) N ->
  exists f' a' b', N = app W (app Y (app X (RFc C) f') a') b' /\ par f f' /\ par a a' /\ par b b'.
Proof.
  intro H. inversion H; subst; eauto 8 using par.
  match goal with Hs : par (app _ (app _ (RFc _) _) _) _ |- _ =>
    apply par_RF2 in Hs as [f' [a' [-> [Hf Ha]]]]; eauto 8 end.
Qed.

Lemma par_Sup1 V f N : par (app V Supc f) N -> exists f', N = app V Supc f' /\ par f f'.
Proof. intro H. inversion H; subst; eauto using par. par_head. Qed.

Lemma par_Pc1 X A B a N : par (app X (Pc A B) a) N -> exists a', N = app X (Pc A B) a' /\ par a a'.
Proof. intro H. inversion H; subst; eauto using par. par_head. Qed.

Lemma par_Pc2 Y X A B a b N : par (app Y (app X (Pc A B) a) b) N ->
  exists a' b', N = app Y (app X (Pc A B) a') b' /\ par a a' /\ par b b'.
Proof.
  intro H. inversion H; subst; eauto 6 using par.
  match goal with Hs : par (app _ (Pc _ _) _) _ |- _ => apply par_Pc1 in Hs as [a' [-> Ha]]; eauto end.
Qed.

Lemma par_rostep C f f' a a' b b' : par f f' -> par a a' -> par b b' ->
  par (rostep C f a b) (rostep C f' a' b').
Proof. intros. unfold rostep, rfapp. repeat apply p_app; auto using p_refl. Qed.

Lemma par_roapp C t t' a a' b b' : par t t' -> par a a' -> par b b' ->
  par (roapp C t a b) (roapp C t' a' b').
Proof. intros. unfold roapp. repeat apply p_app; auto using p_refl. Qed.

Ltac cd1 :=
  match goal with |- context [cd (app ?W ?F ?c)] =>
    rewrite (cd_app_eq W F c); unfold cd_top; cbv beta iota zeta end.

Lemma par_self_cd M : par M (cd M).
Proof.
  induction M as [| | | | | | | | | | | | |W F IHF c IHc]; try apply p_refl.
  destruct (app_view W F c) as [[X [A [B [a ->]]]] | [[Y [X [A [B [C [a [b ->]]]]]]] |
                                [[Y [X [C [t [a [n [-> Hn]]]]]]] |
                                [[Y [X [C [a ->]]]] |
                                [[Y [X [C [V [f [a ->]]]]]] |
                                [[V [Y [X [C [f [a [b [m [-> Hm]]]]]]]]] |
                                [[A [B [Y [Z [C [D [a [b [-> ->]]]]]]]]] |
                                [[A [B [Y [Z [C [D [a [b [-> ->]]]]]]]]] | [Hcd _]]]]]]]]].
  - simpl in IHF. apply par_K1 in IHF as [a' [E Ha]]. injection E as <-.
    simpl. apply p_K. exact Ha.
  - simpl in IHF. apply par_S2 in IHF as [a' [b' [E [Ha Hb]]]]. injection E as <- <-.
    simpl. apply p_S; auto.
  - simpl in IHF.
    apply par_R2 in IHF as [t' [a' [E [_ Ha]]]]. injection E as <- <-.
    simpl. rewrite Hn. destruct n; [apply p_R0 | apply p_RS]; auto.
  - simpl in IHF. apply par_RO2 in IHF as [t' [a' [E [_ Ha]]]]. injection E as <- <-.
    simpl. apply p_RO0. exact Ha.
  - simpl in IHF. apply par_RO2 in IHF as [t' [a' [E [Ht Ha]]]]. injection E as <- <-.
    apply par_Sup1 in Ht as [f' [E Hf]]. injection E as <-.
    simpl. apply p_ROS; auto.
  - simpl in IHF. apply par_RF3 in IHF as [f' [a' [b' [E [Hf [Ha Hb]]]]]].
    injection E as <- <- <-. cd1. rewrite Hm. eapply p_RF; eauto.
  - simpl in IHc. apply par_Pc2 in IHc as [a' [b' [E [Ha Hb]]]]. injection E as <- <-.
    simpl. apply p_P1. exact Ha.
  - simpl in IHc. apply par_Pc2 in IHc as [a' [b' [E [Ha Hb]]]]. injection E as <- <-.
    simpl. apply p_P2. exact Hb.
  - rewrite Hcd. apply p_app; auto.
Qed.

Theorem par_cd M N : par M N -> par N (cd M).
Proof.
  induction 1 as [M | W F F' c c' HF IHF Hc IHc | A B X Y a a' b Ha IHa
                 | A B C X Y W a a' b b' c c' Ha IHa Hb IHb Hc IHc
                 | C X Y W t a a' b Ht Ha IHa | C X Y W t n a a' b b' Ht Ha IHa Hb IHb
                 | C X Y W a a' b Ha IHa | C X Y W V f f' a a' b b' Hf IHf Ha IHa Hb IHb
                 | C X Y W U f f' a a' b b' n m Hnm Hf IHf Ha IHa Hb IHb
                 | A B C D X Y Z a a' b Ha IHa | A B C D X Y Z a b b' Hb IHb].
  - apply par_self_cd.
  - destruct (app_view W F c) as [[X [A [B [a ->]]]] | [[Y [X [A [B [C [a [b ->]]]]]]] |
                                  [[Y [X [C [t [a [n [-> Hn]]]]]]] |
                                  [[Y [X [C [a ->]]]] |
                                  [[Y [X [C [V [f [a ->]]]]]] |
                                  [[V [Y [X [C [f [a [b [m [-> Hm]]]]]]]]] |
                                  [[A [B [Y [Z [C [D [a [b [-> ->]]]]]]]]] |
                                  [[A [B [Y [Z [C [D [a [b [-> ->]]]]]]]]] | [Hcd _]]]]]]]]].
    + apply par_K1 in HF as [a' [-> Ha]]. simpl in IHF.
      apply par_K1 in IHF as [a'' [E Ha']]. injection E as <-.
      simpl. apply p_K. exact Ha'.
    + apply par_S2 in HF as [a' [b' [-> [Ha Hb]]]]. simpl in IHF.
      apply par_S2 in IHF as [a'' [b'' [E [Ha' Hb']]]]. injection E as <- <-.
      simpl. apply p_S; auto.
    + apply par_R2 in HF as [t' [a' [-> [Ht Ha]]]]. simpl in IHF.
      apply par_R2 in IHF as [t'' [a'' [E [Ht' Ha']]]]. injection E as <- <-.
      apply is_num_spec in Hn as Et. subst t. apply par_num in Ht. subst t'.
      simpl. rewrite is_num_num. destruct n; [apply p_R0 | apply p_RS]; auto using is_num_num.
    + apply par_RO2 in HF as [t' [a' [-> [Ht Ha]]]]. simpl in IHF.
      apply par_RO2 in IHF as [t'' [a'' [E [Ht' Ha']]]]. injection E as <- <-.
      apply par_atom in Ht; [|intros; discriminate]. subst t'.
      simpl. apply p_RO0. exact Ha'.
    + apply par_RO2 in HF as [t' [a' [-> [Ht Ha]]]]. simpl in IHF.
      apply par_RO2 in IHF as [t'' [a'' [E [Ht' Ha']]]]. injection E as <- <-.
      apply par_Sup1 in Ht as [f' [-> Hf]].
      apply par_Sup1 in Ht' as [f'' [E Hf']]. injection E as <-.
      simpl. apply p_ROS; auto.
    + apply par_RF3 in HF as [f' [a' [b' [-> [Hf [Ha Hb]]]]]]. simpl in IHF.
      apply par_RF3 in IHF as [f'' [a'' [b'' [E [Hf' [Ha' Hb']]]]]]. injection E as <- <- <-.
      apply is_num_spec in Hm as Ec. subst c. apply par_num in Hc. subst c'.
      cd1. rewrite is_num_num. eapply p_RF; eauto using is_num_num.
    + apply par_atom in HF; [|intros; discriminate]. subst F'.
      apply par_Pc2 in Hc as [a' [b' [-> [Ha Hb]]]]. simpl in IHc.
      apply par_Pc2 in IHc as [a'' [b'' [E [Ha' Hb']]]]. injection E as <- <-.
      simpl. apply p_P1. exact Ha'.
    + apply par_atom in HF; [|intros; discriminate]. subst F'.
      apply par_Pc2 in Hc as [a' [b' [-> [Ha Hb]]]]. simpl in IHc.
      apply par_Pc2 in IHc as [a'' [b'' [E [Ha' Hb']]]]. injection E as <- <-.
      simpl. apply p_P2. exact Hb'.
    + rewrite Hcd. apply p_app; auto.
  - simpl. exact IHa.
  - simpl. repeat apply p_app; auto.
  - simpl. rewrite Ht. exact IHa.
  - simpl. rewrite Ht. repeat apply p_app; auto using p_refl.
  - simpl. exact IHa.
  - simpl. apply par_rostep; auto.
  - cd1. rewrite Hnm. apply par_roapp; auto. apply p_app; auto using p_refl.
  - simpl. exact IHa.
  - simpl. exact IHb.
Qed.

Lemma strip M N1 N2 : par M N1 -> star M N2 -> exists P, star N1 P /\ par N2 P.
Proof.
  intros H1 H2. revert N1 H1. induction H2 as [M | M M1 N2 Hs _ IH]; intros N1 H1.
  - exists N1. split; [apply star_refl | exact H1].
  - destruct (IH (cd M) (par_cd _ _ (step_par _ _ Hs))) as [P [HP1 HP2]].
    exists P. split; auto. eapply star_trans; [apply par_star, par_cd, H1 | exact HP1].
Qed.

Theorem confluence M N1 N2 : star M N1 -> star M N2 -> exists P, star N1 P /\ star N2 P.
Proof.
  intro H1. revert N2. induction H1 as [M | M M1 N1 Hs _ IH]; intros N2 H2.
  - exists N2. split; [exact H2 | apply star_refl].
  - destruct (strip _ _ _ (step_par _ _ Hs) H2) as [Q [HQ1 HQ2]].
    destruct (IH Q HQ1) as [P [HP1 HP2]].
    exists P. split; auto. eapply star_trans; [apply par_star, HQ2 | exact HP2].
Qed.

(** ** Normal forms and strong normalization *)

Definition normal (M:term) : Prop := forall N, ~ step M N.

Definition SN (M:term) : Prop := Acc (fun N M => step M N) M.

Lemma step_or_normal M : (exists N, step M N) \/ normal M.
Proof.
  induction M as [| | | | | | | | | | | | |W F IHF c IHc];
    try (right; intros N H; inversion H; fail).
  destruct IHF as [[F' HF]|HF]; [left; eauto using step|].
  destruct IHc as [[c' Hc]|Hc]; [left; eauto using step|].
  destruct (app_view W F c) as [[X [A [B [a ->]]]] | [[Y [X [A [B [C [a [b ->]]]]]]] |
                                [[Y [X [C [t [a [n [-> Hn]]]]]]] |
                                [[Y [X [C [a ->]]]] |
                                [[Y [X [C [V [f [a ->]]]]]] |
                                [[V [Y [X [C [f [a [b [m [-> Hm]]]]]]]]] |
                                [[A [B [Y [Z [C [D [a [b [-> ->]]]]]]]]] |
                                [[A [B [Y [Z [C [D [a [b [-> ->]]]]]]]]] |
                                [_ [HK [HS [HR [HRO [HRF HP]]]]]]]]]]]]]].
  - left. eauto using step.
  - left. eauto using step.
  - left. destruct n; eauto using step.
  - left. eauto using step.
  - left. eauto using step.
  - left. eauto using step.
  - left. eauto using step.
  - left. eauto using step.
  - right. intros N H. inversion H; subst.
    + eapply HK; eauto.
    + eapply HS; eauto.
    + rewrite (HR _ _ _ _ _ eq_refl) in *. discriminate.
    + rewrite (HR _ _ _ _ _ eq_refl) in *. discriminate.
    + eapply (HRO _ _ _ _ _ eq_refl). left; reflexivity.
    + eapply (HRO _ _ _ _ _ eq_refl). right; eauto.
    + rewrite (HRF _ _ _ _ _ _ _ eq_refl) in *. discriminate.
    + apply HP; [eauto | unfold is_pair; eauto 10].
    + apply HP; [eauto | unfold is_pair; eauto 10].
    + eapply HF; eauto.
    + eapply Hc; eauto.
Qed.

Lemma SN_normal_form M : SN M -> exists N, star M N /\ normal N.
Proof.
  induction 1 as [M _ IH].
  destruct (step_or_normal M) as [[M' Hs]|Hn].
  - destruct (IH M' Hs) as [N [HN1 HN2]]. exists N. split; eauto using star.
  - exists M. split; [apply star_refl | exact Hn].
Qed.

Lemma star_typing Γ M N A : star M N -> typing Γ M A -> typing Γ N A.
Proof. induction 1; eauto using subject_reduction. Qed.

Lemma star_normal M N : normal M -> star M N -> N = M.
Proof. intros Hn H. destruct H; auto. elim (Hn _ H). Qed.

(** ** Closed normal terms

    Closed normal terms are numerals, the tree constructors applied to
    values, pairs, or partial applications of constants. *)
Inductive value : term -> Prop :=
| v_num n : value (num n)
| v_Suc : value Suc
| v_K A B : value (Kc A B)
| v_K1 X A B a : value (app X (Kc A B) a)
| v_S A B C : value (Sc A B C)
| v_S1 X A B C a : value (app X (Sc A B C) a)
| v_S2 Y X A B C a b : value (app Y (app X (Sc A B C) a) b)
| v_R C : value (Rc C)
| v_R1 X C n : value (app X (Rc C) (num n))
| v_R2 Y X C n a : value (app Y (app X (Rc C) (num n)) a)
| v_ZO : value ZOc
| v_Sup : value Supc
| v_Sup1 X f : value (app X Supc f)
| v_RO C : value (ROc C)
| v_RO1 X C t : value t -> value (app X (ROc C) t)
| v_RO2 Y X C t a : value t -> value (app Y (app X (ROc C) t) a)
| v_P A B : value (Pc A B)
| v_P1 X A B a : value (app X (Pc A B) a)
| v_P2 Y X A B a b : value (app Y (app X (Pc A B) a) b)
| v_Fst A B : value (P1c A B)
| v_Snd A B : value (P2c A B)
| v_RF C : value (RFc C)
| v_RF1 X C f : value (app X (RFc C) f)
| v_RF2 Y X C f a : value (app Y (app X (RFc C) f) a)
| v_RF3 W Y X C f a b : value (app W (app Y (app X (RFc C) f) a) b).

Ltac value_shape :=
  repeat match goal with H : typing _ (app _ _ _) _ |- _ => apply typing_app in H as [H _] end;
  match goal with H : typing _ _ _ |- _ => inversion H; subst; try congruence end.

Lemma value_nat Γ M : value M -> typing Γ M TN -> exists n, M = num n.
Proof.
  intros Hv Ht. destruct Hv; eauto; exfalso; value_shape;
    unfold ROty, RFty, GO in *; congruence.
Qed.

Lemma value_O Γ M : value M -> typing Γ M TO -> is_ocon M.
Proof.
  unfold is_ocon. intros Hv Ht. destruct Hv; eauto; exfalso;
    try (pose proof (typing_unique _ _ _ Ht _ (typing_num Γ n)); discriminate);
    value_shape; unfold ROty, RFty, GO in *; congruence.
Qed.

Lemma value_pair Γ M A B : value M -> typing Γ M (TPr A B) ->
  exists Y X C D a b, M = app Y (app X (Pc C D) a) b.
Proof.
  intros Hv Ht. destruct Hv; eauto 10; exfalso;
    try (pose proof (typing_unique _ _ _ Ht _ (typing_num Γ n)); discriminate);
    value_shape; unfold ROty, RFty, GO in *; congruence.
Qed.

Lemma normal_app_l A M N : normal (app A M N) -> normal M.
Proof. intros H M' Hs. eapply H, st_l, Hs. Qed.

Lemma normal_app_r A M N : normal (app A M N) -> normal N.
Proof. intros H N' Hs. eapply H, st_r, Hs. Qed.

Lemma closed_normal_value M A : typing [] M A -> normal M -> value M.
Proof.
  remember [] as Γ. intro H.
  induction H as [x A Hx | | | | | | | | | | | | | A B F N HF IHF HN IHN]; intros Hn; subst;
    try constructor.
  - destruct x; discriminate.
  - apply (v_num 0).
  - specialize (IHF (normal_app_l _ _ _ Hn)).
    specialize (IHN (normal_app_r _ _ _ Hn)).
    destruct IHF; try (constructor; auto; fail).
    + exfalso. pose proof (typing_unique _ _ _ HF _ (typing_num [] n)). discriminate.
    + inversion HF; subst. destruct (value_nat _ _ IHN HN) as [m ->]. apply (v_num (S m)).
    + elim (Hn _ (st_K _ _ _ _ _ _)).
    + elim (Hn _ (st_S _ _ _ _ _ _ _ _ _)).
    + inversion HF; subst. destruct (value_nat _ _ IHN HN) as [m ->]. constructor.
    + destruct n.
      * elim (Hn _ (st_R0 _ _ _ _ _ _ _ (is_num_num 0))).
      * elim (Hn _ (st_RS _ _ _ _ _ _ _ _ (is_num_num (S n)))).
    + exfalso. value_shape.
    + exfalso. value_shape.
    + apply typing_app in HF as [HF Ha]. apply typing_app in HF as [HF Ht].
      inversion HF; subst.
      match goal with Hv : value t |- _ => destruct (value_O _ _ Hv Ht) as [->|[V [f ->]]] end.
      * elim (Hn _ (st_RO0 _ _ _ _ _ _)).
      * elim (Hn _ (st_ROS _ _ _ _ _ _ _ _)).
    + exfalso. value_shape.
    + inversion HF; subst. destruct (value_pair _ _ _ _ IHN HN) as [Y [X [C [D [a [b ->]]]]]].
      elim (Hn _ (st_P1 _ _ _ _ _ _ _ _ _)).
    + inversion HF; subst. destruct (value_pair _ _ _ _ IHN HN) as [Y [X [C [D [a [b ->]]]]]].
      elim (Hn _ (st_P2 _ _ _ _ _ _ _ _ _)).
    + assert (EA : A = TN).
      { assert (H1 := HF). apply typing_app in H1 as [H1 _]. apply typing_app in H1 as [H1 _].
        apply typing_app in H1 as [H1 _]. inversion H1; subst. unfold RFty in *. congruence. }
      subst A. destruct (value_nat _ _ IHN HN) as [m ->].
      elim (Hn _ (st_RF _ _ _ _ _ _ _ _ _ _ (is_num_num m))).
Qed.

(** ** Evaluation, given strong normalization

    Every strongly normalizing closed term of type [N] reduces to a
    unique numeral, and every one of type [O] to a constructor. *)
Theorem T_value_of_SN M : SN M -> typing [] M TN ->
  exists n, star M (num n) /\ forall m, star M (num m) -> m = n.
Proof.
  intros HSN H. destruct (SN_normal_form _ HSN) as [N [HMN HN]].
  pose proof (star_typing _ _ _ _ HMN H) as HNt.
  destruct (value_nat _ _ (closed_normal_value _ _ HNt HN) HNt) as [n ->].
  exists n. split; auto. intros m Hm.
  destruct (confluence _ _ _ HMN Hm) as [P [HP1 HP2]].
  apply star_normal in HP1; [|intros ? ?; eapply num_normal; eauto].
  apply star_normal in HP2; [|intros ? ?; eapply num_normal; eauto].
  rewrite HP1 in HP2. apply (f_equal is_num) in HP2. rewrite !is_num_num in HP2. congruence.
Qed.

Theorem O_value_of_SN M : SN M -> typing [] M TO ->
  star M ZOc \/ exists V f, star M (app V Supc f) /\ typing [] f (TAr TN TO).
Proof.
  intros HSN H. destruct (SN_normal_form _ HSN) as [N [HMN HN]].
  pose proof (star_typing _ _ _ _ HMN H) as HNt.
  destruct (value_O _ _ (closed_normal_value _ _ HNt HN) HNt) as [->|[V [f ->]]].
  - left. exact HMN.
  - right. exists V, f. split; auto.
    apply typing_app in HNt as [Hs Hf]. inversion Hs; subst. exact Hf.
Qed.

(** ** Derived functions

    The finite trees [J n], with [J 0 = 0_O] and
    [J (n+1) = Sup (λ_. J n)] (not Howard's embedding of numbers as
    minimal objects), and the predecessor function
    [δ : O → N → O], with [δ 0_O n = 0_O] and [δ (Sup f) n = f n]. *)

(** [λx. Sup (λ_. x)] as [S (K Sup) K_{O,N}]. *)
Definition supK : term :=
  app (TAr TO (TAr TN TO))
      (app (TAr TO (TAr (TAr TN TO) TO)) (Sc TO (TAr TN TO) TO)
           (app (TAr (TAr TN TO) TO) (Kc (TAr (TAr TN TO) TO) TO) Supc))
      (Kc TO TN).

Definition Jt (n:term) : term :=
  app (TAr TN (TAr TO TO)) (app TO (app TN (Rc TO) n) ZOc)
      (app (TAr TO TO) (Kc (TAr TO TO) TN) supK).

Lemma typing_supK Γ : typing Γ supK (TAr TO TO).
Proof. unfold supK. repeat econstructor. Qed.

Lemma typing_Jt Γ n : typing Γ n TN -> typing Γ (Jt n) TO.
Proof. intro H. unfold Jt. repeat (econstructor; eauto using typing_supK). Qed.

Lemma Jt_0 : star (Jt (num 0)) ZOc.
Proof. apply star_one, st_R0, is_num_num. Qed.

Lemma Jt_S n : star (Jt (num (S n))) (app (TAr TN TO) Supc (app TO (Kc TO TN) (Jt (num n)))).
Proof.
  unfold Jt. eapply star_step; [apply st_RS, is_num_num|].
  eapply star_trans; [apply star_app_l; apply star_one, st_K|].
  unfold supK. eapply star_step; [apply st_S|].
  eapply star_trans; [apply star_app_l; apply star_one, st_K|].
  apply star_refl.
Qed.

Definition deltaC : ty := TAr TN TO.

Definition deltat (z:term) : term :=
  roapp deltaC z (app TO (Kc TO TN) ZOc) (Kc (TAr TN TO) (TAr TN deltaC)).

Lemma typing_deltat Γ z : typing Γ z TO -> typing Γ (deltat z) (TAr TN TO).
Proof. intro H. unfold deltat. apply typing_roapp; auto; repeat econstructor. Qed.

Lemma deltat_0 n : star (app TN (deltat ZOc) n) ZOc.
Proof.
  unfold deltat. eapply star_trans; [apply star_app_l, star_RO0|].
  apply star_one, st_K.
Qed.

Lemma deltat_Sup V f n : star (app TN (deltat (app V Supc f)) n) (app TN f n).
Proof.
  unfold deltat. eapply star_trans; [apply star_app_l, star_ROS|].
  unfold rostep. eapply star_trans; [apply star_app_l, star_one, st_K|].
  apply star_refl.
Qed.
