From Stdlib Require Import Arith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
From Stdlib Require Import Morphisms.
From Stdlib Require Import Wellfounded.
Import ListNotations.

From Ordinal Require Import Defs.
From Ordinal Require Import Operators.
From Ordinal Require Import Arith.
From Ordinal Require Import Cantor.
From Ordinal Require Import Fixpoints.
From Ordinal Require Import Reflection.
From Ordinal Require Import NaturalArith.
From Ordinal Require Import VeblenFacts.
From Ordinal Require Import Notation.VNotation.
From Ordinal Require Import Notation.CantorDecomposition.
From Ordinal Require Import Analysis.HowardVectors.

(** * Strong normalization of combinatory System T below ε₀

    Gödel's T in combinatory form, with pairs, and the ordinal assignment
    of Howard and Schütte: each term gets a vector of ordinals below ε₀,
    indexed by type levels, and every reduction step decreases it.  The
    projections reduce like [K], so pairs need nothing new.

    The vectors and their combinatorics ([box], the decrease lemmas for
    [S] and the recursor) are those of [HowardVectors], which develops
    them for any Cantor notation system; here they are instantiated with
    the normal V forms ([VNotation]), so every ordinal is below ε₀. *)

Open Scope ord_scope.

(** ** Ordinals: normal V forms

    The entries of the vectors are normal V forms, with the natural sum
    and products by powers of ω of [HowardVectors]. *)

Local Abbreviation VFX := VF_has_cantor_decomposition.

Abbreviation ON := (CN VForm VF_normal).
Abbreviation vec := (HowardVectors.vec VForm VF_normal).
Local Abbreviation box := (HowardVectors.box VForm VF_denote VF_normal VFX).
Local Abbreviation wm := (HowardVectors.wm VForm VF_denote VF_normal VFX).
Local Abbreviation oadd := (HowardVectors.oadd VForm VF_denote VF_normal VFX).
Local Abbreviation oexp := (HowardVectors.oexp VForm VF_denote VF_normal VFX).
Local Abbreviation oone := (HowardVectors.oone VForm VF_denote VF_normal VFX).
Local Abbreviation onat := (HowardVectors.onat VForm VF_denote VF_normal VFX).
Local Abbreviation oomega := (HowardVectors.oomega VForm VF_denote VF_normal VFX).
Local Abbreviation gen := (HowardVectors.gen VForm VF_denote VF_normal VFX).
Local Abbreviation vspec := (HowardVectors.vspec VForm VF_denote VF_normal VFX).

Infix "⊕'" := oadd (at level 45, right associativity).

(** The ordinal denoted by an entry. *)
Local Abbreviation szV := (@sz (CNo VForm VF_denote VF_normal)).
Local Notation "x ◃' y" := (szV x < szV y) (at level 80, no associativity).
Local Notation "x ⊴' y" := (szV x ≤ szV y) (at level 80, no associativity).

Lemma ON_below_ε0 (x:ON) : szV x < ε 0.
Proof. apply VNotation_below_ε₀. Qed.

(** ** Combinatory System T

    Base type [N], function types and product types.  [lev (A × B)] is
    the larger of the two levels. *)

Inductive ty : Set :=
| TN : ty
| TAr : ty -> ty -> ty
| TPr : ty -> ty -> ty.

Fixpoint lev (A:ty) : nat :=
  match A with
  | TN => 0
  | TAr A B => Nat.max (S (lev A)) (lev B)
  | TPr A B => Nat.max (lev A) (lev B)
  end.

(** Applications are annotated with the type of the argument. *)
Inductive term : Set :=
| var : nat -> term
| Kc : ty -> ty -> term            (* [K_{A,B} : A → B → A] *)
| Sc : ty -> ty -> ty -> term      (* [S_{A,B,C} : (A → B → C) → (A → B) → A → C] *)
| Zc : term
| Suc : term
| Rc : ty -> term                  (* [R_C : N → C → (N → C → C) → C] *)
| Pc : ty -> ty -> term            (* [P_{A,B} : A → B → A × B] *)
| P1c : ty -> ty -> term           (* [π₁ : A × B → A] *)
| P2c : ty -> ty -> term           (* [π₂ : A × B → B] *)
| app : ty -> term -> term -> term.

Inductive typing (Γ:list ty) : term -> ty -> Prop :=
| T_var x A : nth_error Γ x = Some A -> typing Γ (var x) A
| T_K A B : typing Γ (Kc A B) (TAr A (TAr B A))
| T_S A B C : typing Γ (Sc A B C) (TAr (TAr A (TAr B C)) (TAr (TAr A B) (TAr A C)))
| T_Z : typing Γ Zc TN
| T_Suc : typing Γ Suc (TAr TN TN)
| T_R C : typing Γ (Rc C) (TAr TN (TAr C (TAr (TAr TN (TAr C C)) C)))
| T_P A B : typing Γ (Pc A B) (TAr A (TAr B (TPr A B)))
| T_P1 A B : typing Γ (P1c A B) (TAr (TPr A B) A)
| T_P2 A B : typing Γ (P2c A B) (TAr (TPr A B) B)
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
  revert n. induction t as [| | | | | | | | |A M _ N IHN]; intros m H; simpl in H; try discriminate.
  - injection H as <-. reflexivity.
  - destruct A; try discriminate. destruct M; try discriminate.
    destruct (is_num N) as [k|] eqn:E; simpl in H; try discriminate.
    injection H as <-. simpl. rewrite (IHN k eq_refl). reflexivity.
Qed.

(** Reduction.  The recursor reduces when its first argument is a
    numeral, as in Howard (1970); every closed term of type [N] still
    reduces to a numeral ([T_value]). *)
Inductive step : term -> term -> Prop :=
| st_K A B X Y a b : step (app Y (app X (Kc A B) a) b) a
| st_S A B C X Y W a b c :
    step (app W (app Y (app X (Sc A B C) a) b) c) (app B (app A a c) (app A b c))
| st_R0 C X Y W t a b : is_num t = Some O -> step (app W (app Y (app X (Rc C) t) a) b) a
| st_RS C X Y W t n a b : is_num t = Some (S n) ->
    step (app W (app Y (app X (Rc C) t) a) b)
         (app C (app TN b (num n)) (app (TAr TN (TAr C C)) (app C (app TN (Rc C) (num n)) a) b))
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
  - apply typing_app in HT as [H1 Hp]. inversion H1; subst.
    apply typing_app in Hp as [H2 _]. apply typing_app in H2 as [H3 Ha].
    inversion H3; subst. exact Ha.
  - apply typing_app in HT as [H1 Hp]. inversion H1; subst.
    apply typing_app in Hp as [H2 Hb]. apply typing_app in H2 as [H3 _].
    inversion H3; subst. exact Hb.
  - apply typing_app in HT as [H1 H2]. econstructor; eauto.
  - apply typing_app in HT as [H1 H2]. econstructor; eauto.
Qed.

(** ** The ordinal assignment *)

Definition ones : vec := fun _ => oone.

Fixpoint meas (M:term) : vec :=
  match M with
  | Rc C => gen (lev C)
  | app A M N =>
      match M with
      | Rc C =>
          match is_num N with
          | Some n => vspec (lev C) n
          | None => box (lev A) (gen (lev C)) (meas N)
          end
      | _ => box (lev A) (meas M) (meas N)
      end
  | _ => ones
  end.

Lemma meas_app A M N : (forall C, M <> Rc C) -> meas (app A M N) = box (lev A) (meas M) (meas N).
Proof. intro H. destruct M; simpl; auto. elim (H t); auto. Qed.

Lemma meas_app_nonum A M N : is_num N = None -> meas (app A M N) = box (lev A) (meas M) (meas N).
Proof. intro H. destruct M; simpl; auto. rewrite H. reflexivity. Qed.

Lemma vspec_le_gen k n j : vspec k n j ⊴' gen k j.
Proof.
  unfold HowardVectors.vspec, HowardVectors.gen. destruct (j =? S (S k)); [|reflexivity].
  apply ord_lt_le. rewrite onat_eq, oomega_eq. apply index_lt.
Qed.

(** The vector of a numeral-applied recursor is at most that of the
    unapplied recursor applied to the numeral. *)
Lemma meas_app_le A M N j : meas (app A M N) j ⊴' box (lev A) (meas M) (meas N) j.
Proof.
  destruct M; simpl; try reflexivity.
  destruct (is_num N); [|reflexivity].
  eapply ord_le_trans; [apply vspec_le_gen | apply box_ge_f].
Qed.

Lemma ones_pos j : 0 < szV (ones j).
Proof. apply oone_pos. Qed.

Lemma meas_pos M j : 0 < szV (meas M j).
Proof.
  revert j. induction M as [| | | | | C | | | | A M IHM N IHN]; intro j; try apply ones_pos.
  - apply gen_pos.
  - destruct M; try (rewrite meas_app by discriminate; apply box_pos; auto; fail).
    simpl. destruct (is_num N); [apply vspec_pos | apply box_pos, gen_pos].
Qed.

Lemma one_lt_oexp_onat n : oone ◃' oexp (onat (S n)).
Proof.
  rewrite oone_eq, oexp_eq, onat_eq.
  apply ord_le_lt_trans with (expOrd ω 0); [rewrite expOrd_zero; reflexivity|].
  apply expOrd_increasing; [apply omega_gt1 | apply (natOrdSize_increasing 0 (S n)); lia].
Qed.

Lemma num_meas n : meas (num n) 0%nat ◃' oexp (onat (S n)).
Proof.
  induction n as [|n IH].
  - apply one_lt_oexp_onat.
  - change (num (S n)) with (app TN Suc (num n)).
    rewrite meas_app by (intros ? ?; discriminate). change (meas Suc) with ones. change (lev TN) with 0%nat.
    rewrite (box_lo _ _ _ VFX 0 ones (meas (num n)) 0%nat), (box_hi _ _ _ VFX 0 ones (meas (num n)) 1%nat) by lia.
    eapply ord_lt_le_trans; [apply (wm_increasing _ _ _ VFX _ _ (oexp (onat (S n))))|].
    + rewrite oadd_eq. apply below_oexp; [apply one_lt_oexp_onat | exact IH].
    + unfold ones. rewrite wm_oexp, !oexp_eq. apply expOrd_monotone.
      rewrite oadd_eq, oone_eq, !onat_eq. rewrite naddOrd_comm.
      change (natOrdSize (S n) ⊕ succOrd 0 ≤ succOrd (natOrdSize (S n))).
      rewrite naddOrd_succ2, naddOrd_zero_r. reflexivity.
Qed.

(** ** Every reduction step decreases the assignment

    [decr m f g]: [g] is at most [f] at every level up to [m], and below
    it at level [0]. *)

Definition decr (m:nat) (f g:vec) : Prop :=
  (g 0%nat ◃' f 0%nat) /\ forall i, (i <= m)%nat -> (g i ⊴' f i).

Lemma decr_of_lt m (f g:vec) : (forall i, (i <= m)%nat -> g i ◃' f i) -> decr m f g.
Proof. intro H. split; [apply H; lia | intros; apply ord_lt_le, H; auto]. Qed.

Lemma meas_R_num A C t n : is_num t = Some n -> meas (app A (Rc C) t) = vspec (lev C) n.
Proof. intro H. simpl. rewrite H. reflexivity. Qed.

Lemma lev_rec_step C : lev (TAr TN (TAr C C)) = S (lev C).
Proof. cbn [lev]. lia. Qed.

Lemma step_not_Rc C M : step (Rc C) M -> False.
Proof. intro H. inversion H. Qed.

Ltac not_Rc := intros ? ?; discriminate.

Theorem step_decreases M M' : step M M' ->
  forall Γ A, typing Γ M A -> decr (lev A) (meas M) (meas M').
Proof.
  induction 1 as [A B X Y a b | A B C X Y W a b c | C X Y W t a b Ht | C X Y W t n a b Ht
                 | A B C D X Y Z a b | A B C D X Y Z a b
                 | A0 M M' N Hs IH | A0 M N N' Hs IH]; intros Γ T HT.
  - (* K *)
    apply typing_app in HT as [H1 Hb]. apply typing_app in H1 as [H1 Ha].
    inversion H1; subst.
    do 2 (rewrite meas_app by not_Rc). change (meas (Kc _ _)) with ones.
    apply decr_of_lt. intros i Hi.
    eapply ord_lt_le_trans; [|apply box_ge_f].
    eapply ord_lt_le_trans; [|apply box_ge_sum; auto]. apply oadd_lt2, ones_pos.
  - (* S *)
    apply typing_app in HT as [H1 Hc]. apply typing_app in H1 as [H1 Hb].
    apply typing_app in H1 as [H1 Ha]. inversion H1; subst.
    do 3 (rewrite meas_app by not_Rc). change (meas (Sc _ _ _)) with ones.
    apply decr_of_lt. intros i Hi.
    eapply ord_le_lt_trans.
    { eapply ord_le_trans; [apply meas_app_le|].
      apply box_mono_all; intro j; apply meas_app_le. }
    apply S_decrease with (t := lev T); auto using ones_pos, meas_pos; cbn [lev]; lia.
  - (* R 0 *)
    apply typing_app in HT as [H1 Hb]. apply typing_app in H1 as [H1 Ha].
    apply typing_app in H1 as [H1 _]. inversion H1; subst.
    do 2 (rewrite meas_app by not_Rc). rewrite (meas_R_num _ _ _ _ Ht).
    apply decr_of_lt. intros i Hi.
    eapply ord_lt_le_trans; [|apply box_ge_f].
    eapply ord_lt_le_trans; [|apply box_ge_sum; auto]. apply oadd_lt2, vspec_pos.
  - (* R (n+1) *)
    apply typing_app in HT as [H1 Hb]. apply typing_app in H1 as [H1 Ha].
    apply typing_app in H1 as [H1 _]. inversion H1; subst.
    do 2 (rewrite meas_app by not_Rc). rewrite (meas_R_num _ _ _ _ Ht). rewrite lev_rec_step.
    apply decr_of_lt. intros i Hi.
    eapply ord_le_lt_trans.
    { eapply ord_le_trans; [apply meas_app_le|].
      apply box_mono_all; intro j.
      - apply meas_app_le.
      - do 2 (rewrite meas_app by not_Rc).
        rewrite (meas_R_num _ _ _ _ (is_num_num n)), lev_rec_step. reflexivity. }
    apply R_decrease; auto using meas_pos, num_meas.
  - (* first projection *)
    apply typing_app in HT as [H1 Hp]. inversion H1; subst.
    apply typing_app in Hp as [H2 _]. apply typing_app in H2 as [H3 _]. inversion H3; subst.
    do 3 (rewrite meas_app by not_Rc).
    change (meas (P1c _ _)) with ones. change (meas (Pc _ _)) with ones.
    apply decr_of_lt. intros i Hi.
    eapply ord_lt_le_trans; [|apply box_ge_sum; cbn [lev]; lia].
    eapply ord_lt_le_trans; [apply (oadd_lt2 _ _ _ VFX (ones i) (meas a i)), ones_pos|].
    apply oadd_mono; [reflexivity|].
    eapply ord_le_trans; [|apply box_ge_f].
    eapply ord_le_trans; [|apply box_ge_sum; lia]. apply oadd_le2.
  - (* second projection *)
    apply typing_app in HT as [H1 Hp]. inversion H1; subst.
    apply typing_app in Hp as [H2 _]. apply typing_app in H2 as [H3 _]. inversion H3; subst.
    do 3 (rewrite meas_app by not_Rc).
    change (meas (P2c _ _)) with ones. change (meas (Pc _ _)) with ones.
    apply decr_of_lt. intros i Hi.
    eapply ord_lt_le_trans; [|apply box_ge_sum; cbn [lev]; lia].
    eapply ord_lt_le_trans; [apply (oadd_lt2 _ _ _ VFX (ones i) (meas b i)), ones_pos|].
    apply oadd_mono; [reflexivity|].
    eapply ord_le_trans; [|apply box_ge_sum; lia]. apply oadd_le2.
  - (* left congruence *)
    apply typing_app in HT as [HM HN].
    destruct (IH _ _ HM) as [IH0 IHle].
    rewrite (meas_app A0 M) by (intros C ->; eapply step_not_Rc; eauto).
    split.
    + eapply ord_le_lt_trans; [apply meas_app_le|].
      apply box_lt0 with (m := lev (TAr A0 T)); auto; [cbn [lev]; lia | intros; reflexivity].
    + intros i Hi. eapply ord_le_trans; [apply meas_app_le|].
      apply box_mono with (m := lev (TAr A0 T)); auto; [cbn [lev]; lia | intros; reflexivity |].
      cbn [lev]. lia.
  - (* right congruence *)
    apply typing_app in HT as [HM HN].
    destruct (IH _ _ HN) as [IH0 IHle].
    assert (Hn : is_num N = None).
    { destruct (is_num N) as [k|] eqn:E; auto. apply is_num_spec in E. subst.
      elim (num_normal _ _ Hs). }
    rewrite (meas_app_nonum A0 M N Hn).
    split.
    + eapply ord_le_lt_trans; [apply meas_app_le|].
      apply box_lt0 with (m := lev (TAr A0 T)); auto; [cbn [lev]; lia | intros; reflexivity].
    + intros i Hi. eapply ord_le_trans; [apply meas_app_le|].
      apply box_mono with (m := lev (TAr A0 T)); auto; [cbn [lev]; lia | intros; reflexivity |].
      cbn [lev]. lia.
Qed.

(** ** Strong normalization *)

Definition SN (M:term) : Prop := Acc (fun N M => step M N) M.

Theorem typed_SN Γ M A : typing Γ M A -> SN M.
Proof.
  revert Γ A.
  induction M as [M IH] using
    (well_founded_induction (wf_inverse_image _ _ ord_lt (fun M => szV (meas M 0%nat)) ord_lt_wf)).
  intros Γ A H. constructor. intros M' Hs.
  apply IH with Γ A.
  - apply (step_decreases _ _ Hs _ _ H).
  - eapply subject_reduction; eauto.
Qed.

(** The ordinal of a term is a notation, so below ε₀. *)
Theorem meas_below_ε0 M : szV (meas M 0%nat) < ε 0.
Proof. apply ON_below_ε0. Qed.

(** ** Confluence

    By Takahashi's method: parallel reduction, and the complete
    development [cd M], which contracts every redex of [M] at once. *)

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
| p_P1 A B C D X Y Z a a' b : par a a' -> par (app X (P1c A B) (app Y (app Z (Pc C D) a) b)) a'
| p_P2 A B C D X Y Z a b b' : par b b' -> par (app X (P2c A B) (app Y (app Z (Pc C D) a) b)) b'.

Lemma step_par M N : step M N -> par M N.
Proof. induction 1; eauto using par. Qed.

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
  - eapply star_step; [apply st_P1 | auto].
  - eapply star_step; [apply st_P2 | auto].
Qed.

Fixpoint cd (M:term) : term :=
  match M with
  | app W F c =>
      match F with
      | app _ (Kc _ _) a => cd a
      | app Y (app X (Sc A B C) a) b => app B (app A (cd a) (cd c)) (app A (cd b) (cd c))
      | app Y (app X (Rc C) t) a =>
          match is_num t with
          | Some O => cd a
          | Some (S n) =>
              app C (app TN (cd c) (num n))
                  (app (TAr TN (TAr C C)) (app C (app TN (Rc C) (num n)) (cd a)) (cd c))
          | None => app W (cd F) (cd c)
          end
      | P1c _ _ =>
          match c with
          | app _ (app _ (Pc _ _) a) _ => cd a
          | _ => app W F (cd c)
          end
      | P2c _ _ =>
          match c with
          | app _ (app _ (Pc _ _) _) b => cd b
          | _ => app W F (cd c)
          end
      | _ => app W (cd F) (cd c)
      end
  | _ => M
  end.

(** The shapes of an application, as [cd] sees them. *)
Definition is_pair (c:term) : Prop := exists Y Z C D a b, c = app Y (app Z (Pc C D) a) b.

Lemma pair_dec c : is_pair c \/ ~ is_pair c.
Proof.
  destruct c as [| | | | | | | | |Y G b];
    try (right; intros [? [? [? [? [? [? E]]]]]]; discriminate).
  destruct G as [| | | | | | | | |Z H a];
    try (right; intros [? [? [? [? [? [? E]]]]]]; discriminate).
  destruct H; try (right; intros [? [? [? [? [? [? E]]]]]]; discriminate).
  left. unfold is_pair. do 6 eexists. reflexivity.
Qed.

Lemma cd_P1_nopair W A B c : ~ is_pair c -> cd (app W (P1c A B) c) = app W (P1c A B) (cd c).
Proof.
  intro Hc. destruct c as [| | | | | | | | |Y G b]; try reflexivity.
  destruct G as [| | | | | | | | |Z H a]; try reflexivity.
  destruct H; try reflexivity. elim Hc. unfold is_pair. do 6 eexists. reflexivity.
Qed.

Lemma cd_P2_nopair W A B c : ~ is_pair c -> cd (app W (P2c A B) c) = app W (P2c A B) (cd c).
Proof.
  intro Hc. destruct c as [| | | | | | | | |Y G b]; try reflexivity.
  destruct G as [| | | | | | | | |Z H a]; try reflexivity.
  destruct H; try reflexivity. elim Hc. unfold is_pair. do 6 eexists. reflexivity.
Qed.

Lemma app_view W F c :
  (exists X A B a, F = app X (Kc A B) a) \/
  (exists Y X A B C a b, F = app Y (app X (Sc A B C) a) b) \/
  (exists Y X C t a n, F = app Y (app X (Rc C) t) a /\ is_num t = Some n) \/
  (exists A B Y Z C D a b, F = P1c A B /\ c = app Y (app Z (Pc C D) a) b) \/
  (exists A B Y Z C D a b, F = P2c A B /\ c = app Y (app Z (Pc C D) a) b) \/
  (cd (app W F c) = app W (cd F) (cd c) /\
   (forall X A B a, F <> app X (Kc A B) a) /\
   (forall Y X A B C a b, F <> app Y (app X (Sc A B C) a) b) /\
   (forall Y X C t a, F = app Y (app X (Rc C) t) a -> is_num t = None) /\
   ((exists A B, F = P1c A B \/ F = P2c A B) -> ~ is_pair c)).
Proof.
  destruct F as [| | | | | | | A B | A B |Y G b];
    try (right; right; right; right; right; repeat split; intros;
         try discriminate; try reflexivity;
         match goal with H : exists _ _, _ |- _ => destruct H as [? [? [?|?]]]; discriminate end).
  - destruct (pair_dec c) as [[Y [Z [C [D [a [b ->]]]]]]|Hc]; [right; right; right; left; do 8 eexists; split; reflexivity|].
    right; right; right; right; right. rewrite cd_P1_nopair by exact Hc.
    repeat split; intros; try discriminate. exact Hc.
  - destruct (pair_dec c) as [[Y [Z [C [D [a [b ->]]]]]]|Hc]; [right; right; right; right; left; do 8 eexists; split; reflexivity|].
    right; right; right; right; right. rewrite cd_P2_nopair by exact Hc.
    repeat split; intros; try discriminate. exact Hc.
  - destruct G as [| | | | | | | | |X H a];
      try (right; right; right; right; right; repeat split; intros; try discriminate; try reflexivity;
           match goal with H : exists _ _, _ |- _ => destruct H as [? [? [?|?]]]; discriminate end).
    + left. eauto.
    + destruct H as [| | | | | | | | |];
        try (right; right; right; right; right; repeat split; intros; try discriminate; try reflexivity;
             match goal with H : exists _ _, _ |- _ => destruct H as [? [? [?|?]]]; discriminate end).
      * right; left. eauto 10.
      * destruct (is_num a) as [n|] eqn:E.
        -- right; right; left. eauto 10.
        -- right; right; right; right; right. simpl. rewrite E. repeat split; intros; try discriminate.
           ++ congruence.
           ++ match goal with H : exists _ _, _ |- _ => destruct H as [? [? [?|?]]]; discriminate end.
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

Lemma par_K1 X A B a N : par (app X (Kc A B) a) N -> exists a', N = app X (Kc A B) a' /\ par a a'.
Proof.
  intro H. inversion H; subst; eauto using par.
  match goal with Hs : par ?K _ |- _ =>
    apply par_atom in Hs; [|intros; discriminate]; subst; eauto end.
Qed.

Lemma par_S1 X A B C a N : par (app X (Sc A B C) a) N -> exists a', N = app X (Sc A B C) a' /\ par a a'.
Proof.
  intro H. inversion H; subst; eauto using par.
  match goal with Hs : par ?K _ |- _ =>
    apply par_atom in Hs; [|intros; discriminate]; subst; eauto end.
Qed.

Lemma par_S2 Y X A B C a b N : par (app Y (app X (Sc A B C) a) b) N ->
  exists a' b', N = app Y (app X (Sc A B C) a') b' /\ par a a' /\ par b b'.
Proof.
  intro H. inversion H; subst; eauto 6 using par.
  match goal with Hs : par (app _ (Sc _ _ _) _) _ |- _ => apply par_S1 in Hs as [a' [-> Ha]]; eauto end.
Qed.

Lemma par_R1 X C t N : par (app X (Rc C) t) N -> exists t', N = app X (Rc C) t' /\ par t t'.
Proof.
  intro H. inversion H; subst; eauto using par.
  match goal with Hs : par ?K _ |- _ =>
    apply par_atom in Hs; [|intros; discriminate]; subst; eauto end.
Qed.

Lemma par_R2 Y X C t a N : par (app Y (app X (Rc C) t) a) N ->
  exists t' a', N = app Y (app X (Rc C) t') a' /\ par t t' /\ par a a'.
Proof.
  intro H. inversion H; subst; eauto 6 using par.
  match goal with Hs : par (app _ (Rc _) _) _ |- _ => apply par_R1 in Hs as [t' [-> Ht]]; eauto end.
Qed.

Lemma par_Pc1 X A B a N : par (app X (Pc A B) a) N -> exists a', N = app X (Pc A B) a' /\ par a a'.
Proof.
  intro H. inversion H; subst; eauto using par.
  match goal with Hs : par ?K _ |- _ =>
    apply par_atom in Hs; [|intros; discriminate]; subst; eauto end.
Qed.

Lemma par_Pc2 Y X A B a b N : par (app Y (app X (Pc A B) a) b) N ->
  exists a' b', N = app Y (app X (Pc A B) a') b' /\ par a a' /\ par b b'.
Proof.
  intro H. inversion H; subst; eauto 6 using par.
  match goal with Hs : par (app _ (Pc _ _) _) _ |- _ => apply par_Pc1 in Hs as [a' [-> Ha]]; eauto end.
Qed.

Lemma par_self_cd M : par M (cd M).
Proof.
  induction M as [| | | | | | | | |W F IHF c IHc]; try apply p_refl.
  destruct (app_view W F c) as [[X [A [B [a ->]]]] | [[Y [X [A [B [C [a [b ->]]]]]]] |
                                [[Y [X [C [t [a [n [-> Hn]]]]]]] |
                                [[A [B [Y [Z [C [D [a [b [-> ->]]]]]]]]] |
                                [[A [B [Y [Z [C [D [a [b [-> ->]]]]]]]]] | [Hcd _]]]]]].
  - simpl in IHF. apply par_K1 in IHF as [a' [E Ha]]. injection E as <-.
    simpl. apply p_K. exact Ha.
  - simpl in IHF. apply par_S2 in IHF as [a' [b' [E [Ha Hb]]]]. injection E as <- <-.
    simpl. apply p_S; auto.
  - simpl in IHF.
    apply par_R2 in IHF as [t' [a' [E [_ Ha]]]]. injection E as <- <-.
    simpl. rewrite Hn. destruct n; [apply p_R0 | apply p_RS]; auto.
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
                 | A B C D X Y Z a a' b Ha IHa | A B C D X Y Z a b b' Hb IHb].
  - apply par_self_cd.
  - destruct (app_view W F c) as [[X [A [B [a ->]]]] | [[Y [X [A [B [C [a [b ->]]]]]]] |
                                  [[Y [X [C [t [a [n [-> Hn]]]]]]] |
                                  [[A [B [Y [Z [C [D [a [b [-> ->]]]]]]]]] |
                                  [[A [B [Y [Z [C [D [a [b [-> ->]]]]]]]]] | [Hcd _]]]]]].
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

(** ** Closed terms of type [N] evaluate to numerals *)

Definition normal (M:term) : Prop := forall N, ~ step M N.

Lemma step_or_normal M : (exists N, step M N) \/ normal M.
Proof.
  induction M as [| | | | | | | | |W F IHF c IHc];
    try (right; intros N H; inversion H; fail).
  destruct IHF as [[F' HF]|HF]; [left; eauto using step|].
  destruct IHc as [[c' Hc]|Hc]; [left; eauto using step|].
  destruct (app_view W F c) as [[X [A [B [a ->]]]] | [[Y [X [A [B [C [a [b ->]]]]]]] |
                                [[Y [X [C [t [a [n [-> Hn]]]]]]] |
                                [[A [B [Y [Z [C [D [a [b [-> ->]]]]]]]]] |
                                [[A [B [Y [Z [C [D [a [b [-> ->]]]]]]]]] | [_ [HK [HS [HR HP]]]]]]]]].
  - left. eauto using step.
  - left. eauto using step.
  - left. destruct n; eauto using step.
  - left. eauto using step.
  - left. eauto using step.
  - right. intros N H. inversion H; subst.
    + eapply HK; eauto.
    + eapply HS; eauto.
    + rewrite (HR _ _ _ _ _ eq_refl) in *. discriminate.
    + rewrite (HR _ _ _ _ _ eq_refl) in *. discriminate.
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

(** Closed normal terms are numerals, pairs, or partial applications
    of constants. *)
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
| v_P A B : value (Pc A B)
| v_P1 X A B a : value (app X (Pc A B) a)
| v_P2 Y X A B a b : value (app Y (app X (Pc A B) a) b)
| v_Fst A B : value (P1c A B)
| v_Snd A B : value (P2c A B).

Ltac value_shape :=
  repeat match goal with H : typing _ (app _ _ _) _ |- _ => apply typing_app in H as [H _] end;
  match goal with H : typing _ _ _ |- _ => inversion H; subst; try congruence end.

Lemma value_nat Γ M : value M -> typing Γ M TN -> exists n, M = num n.
Proof. intros Hv Ht. destruct Hv; eauto; exfalso; value_shape. Qed.

Lemma value_pair Γ M A B : value M -> typing Γ M (TPr A B) ->
  exists Y X C D a b, M = app Y (app X (Pc C D) a) b.
Proof.
  intros Hv Ht. destruct Hv; eauto 10; exfalso;
    try (pose proof (typing_unique _ _ _ Ht _ (typing_num Γ n)); discriminate); value_shape.
Qed.

Lemma normal_app_l A M N : normal (app A M N) -> normal M.
Proof. intros H M' Hs. eapply H, st_l, Hs. Qed.

Lemma normal_app_r A M N : normal (app A M N) -> normal N.
Proof. intros H N' Hs. eapply H, st_r, Hs. Qed.

Lemma closed_normal_value M A : typing [] M A -> normal M -> value M.
Proof.
  remember [] as Γ. intro H.
  induction H as [x A Hx | | | | | | | | | A B F N HF IHF HN IHN]; intros Hn; subst;
    try constructor.
  - destruct x; discriminate.
  - apply (v_num 0).
  - specialize (IHF (normal_app_l _ _ _ Hn)).
    specialize (IHN (normal_app_r _ _ _ Hn)).
    destruct IHF; try constructor.
    + exfalso. pose proof (typing_unique _ _ _ HF _ (typing_num [] n)). discriminate.
    + inversion HF; subst. destruct (value_nat _ _ IHN HN) as [m ->]. apply (v_num (S m)).
    + elim (Hn _ (st_K _ _ _ _ _ _)).
    + elim (Hn _ (st_S _ _ _ _ _ _ _ _ _)).
    + inversion HF; subst. destruct (value_nat _ _ IHN HN) as [m ->]. constructor.
    + destruct n.
      * elim (Hn _ (st_R0 _ _ _ _ _ _ _ (is_num_num 0))).
      * elim (Hn _ (st_RS _ _ _ _ _ _ _ _ (is_num_num (S n)))).
    + exfalso. value_shape.
    + inversion HF; subst. destruct (value_pair _ _ _ _ IHN HN) as [Y [X [C [D [a [b ->]]]]]].
      elim (Hn _ (st_P1 _ _ _ _ _ _ _ _ _)).
    + inversion HF; subst. destruct (value_pair _ _ _ _ IHN HN) as [Y [X [C [D [a [b ->]]]]]].
      elim (Hn _ (st_P2 _ _ _ _ _ _ _ _ _)).
Qed.

(** Every closed term of type [N] reduces to a unique numeral. *)
Theorem T_value M : typing [] M TN ->
  exists n, star M (num n) /\ forall m, star M (num m) -> m = n.
Proof.
  intro H. destruct (SN_normal_form _ (typed_SN _ _ _ H)) as [N [HMN HN]].
  pose proof (star_typing _ _ _ _ HMN H) as HNt.
  destruct (value_nat _ _ (closed_normal_value _ _ HNt HN) HNt) as [n ->].
  exists n. split; auto. intros m Hm.
  destruct (confluence _ _ _ HMN Hm) as [P [HP1 HP2]].
  apply star_normal in HP1; [|intros ? ?; eapply num_normal; eauto].
  apply star_normal in HP2; [|intros ? ?; eapply num_normal; eauto].
  rewrite HP1 in HP2. apply (f_equal is_num) in HP2. rewrite !is_num_num in HP2. congruence.
Qed.
