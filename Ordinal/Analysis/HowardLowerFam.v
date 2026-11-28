From Stdlib Require Import Arith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
Import ListNotations.

From Ordinal Require Import Defs.
From Ordinal Require Import Operators.
From Ordinal Require Import Analysis.SystemTO.
From Ordinal Require Import Analysis.SystemTOModel.
From Ordinal Require Import Analysis.SystemTOTerms.
From Ordinal Require Import Analysis.HowardLowerKit.

Open Scope nat_scope.

(** * Families of terms: composition and unions

    A family is a term of type [N → X].  The union of a family of
    families [S : N → (N → X)] is the family [n ↦ S i j], where [(i, j)]
    is the [n]-th pair in the enumeration along the diagonals, computed
    with the recursor on [N].  Every pair is reached ([UNION_hit]).  The
    combinators here have no binders around their arguments, so they may
    be used inside open terms. *)


(** ** Composition [λx. g (f x)], as [S (K g) f] *)

Definition COMP (X Y Z:ty) (g f:term) : term :=
  app (TAr X Y) (app (TAr X (TAr Y Z)) (Sc X Y Z) (Kt (TAr Y Z) X g)) f.

Lemma wt_COMP Γ X Y Z g f : wt Γ g (TAr Y Z) -> wt Γ f (TAr X Y) -> wt Γ (COMP X Y Z g f) (TAr X Z).
Proof.
  intros Hg Hf. unfold COMP.
  econstructor; [ econstructor; [ constructor | apply wt_Kt, Hg ] | exact Hf ].
Qed.

Lemma typing_COMP X Y Z g f : typing [] g (TAr Y Z) -> typing [] f (TAr X Y) ->
  typing [] (COMP X Y Z g f) (TAr X Z).
Proof.
  intros Hg Hf. unfold COMP, Kt.
  econstructor; [ econstructor; [ constructor | econstructor; [ constructor | exact Hg ] ] | exact Hf ].
Qed.

Lemma tsub_COMP ρ X Y Z g f : tsub ρ (COMP X Y Z g f) = COMP X Y Z (tsub ρ g) (tsub ρ f).
Proof. reflexivity. Qed.

Lemma fvb_COMP j X Y Z g f : fvb j g -> fvb j f -> fvb j (COMP X Y Z g f).
Proof. intros. simpl. tauto. Qed.

Lemma COMP_red X Y Z g f x W : star (app W (COMP X Y Z g f) x) (app Y g (app X f x)).
Proof.
  unfold COMP, Kt. eapply star_step; [ apply st_S | ]. apply star_app_l. apply star_one, st_K.
Qed.

(** ** Enumeration of pairs *)

Fixpoint enum (n:nat) : nat * nat :=
  match n with
  | O => (0, 0)
  | S n => let (i, j) := enum n in
           match j with O => (0, S i) | S j' => (S i, j') end
  end.

Lemma enum_diag : forall d i, i <= d -> exists n, enum n = (i, d - i).
Proof.
  induction d as [|d IH]; intros i Hi.
  - exists 0. replace i with 0 by lia. reflexivity.
  - induction i as [|i IHi].
    + destruct (IH d (Nat.le_refl d)) as [n Hn]. exists (S n). simpl. rewrite Hn.
      replace (d - d) with 0 by lia. simpl. f_equal; lia.
    + destruct IHi as [n Hn]; [ lia | ]. exists (S n). simpl. rewrite Hn.
      destruct (S d - i) as [|k] eqn:E; [ lia | ]. f_equal; lia.
Qed.

Lemma enum_onto i j : exists n, enum n = (i, j).
Proof.
  destruct (enum_diag (i + j) i) as [n Hn]; [ lia | ].
  exists n. rewrite Hn. f_equal. lia.
Qed.

Definition NN : ty := TPr TN TN.

(** One step of the enumeration: [(i, 0) ↦ (0, i+1)], [(i, j+1) ↦ (i+1, j)]. *)
Definition STEPP : term :=
  Lam NN [] (caseN NN (pi2 TN TN (var 0))
                   (tpair TN TN Zc (app TN Suc (pi1 TN TN (var 0))))
                   (app TN (Pc TN TN) (app TN Suc (pi1 TN TN (var 0))))).

Lemma typing_STEPP : typing [] STEPP (TAr NN NN).
Proof.
  apply typing_of_wt; [ | unfold STEPP; simpl; repeat (split || lia || exact Logic.I) ].
  apply wt_Lam, wt_caseN.
  - apply wt_pi2, wt_var'. reflexivity.
  - apply wt_tpair; [ constructor | ]. econstructor; [ constructor | ].
    apply wt_pi1, wt_var'. reflexivity.
  - econstructor; [ constructor | ]. econstructor; [ constructor | ].
    apply wt_pi1, wt_var'. reflexivity.
Qed.

Definition ST (n:term) : term := iterN NN n STEPP (tpair TN TN Zc Zc).

Lemma typing_ST n : typing [] n TN -> typing [] (ST n) NN.
Proof.
  intro Hn. apply typing_iterN; [ exact Hn | apply typing_STEPP | ].
  unfold tpair. repeat econstructor.
Qed.

Lemma STEPP_red p i j : star p (tpair TN TN (num i) (num j)) ->
  star (app NN STEPP p) (tpair TN TN (num (fst (match j with O => (0, S i) | S j' => (S i, j') end)))
                                     (num (snd (match j with O => (0, S i) | S j' => (S i, j') end)))).
Proof.
  intro Hp.
  eapply star_trans; [ apply beta | ].
  cbn [tsub ins Nat.ltb Nat.leb Nat.eqb pred]. rewrite tsub_caseN. cbn [tsub ins Nat.ltb Nat.leb Nat.eqb pred].
  eapply star_trans; [ apply star_caseN, (star_pi2' _ _ _ _ _ _ _ Hp) | ].
  destruct j as [|j]; simpl fst; simpl snd.
  - eapply star_trans; [ apply caseN_0 | ]. unfold tpair.
    apply star_app_r, star_app_r. apply (star_pi1' _ _ _ _ _ _ _ Hp).
  - eapply star_trans; [ apply caseN_S | ]. unfold tpair.
    apply star_app_l, star_app_r, star_app_r. apply (star_pi1' _ _ _ _ _ _ _ Hp).
Qed.

Lemma ST_red n : star (ST (num n)) (tpair TN TN (num (fst (enum n))) (num (snd (enum n)))).
Proof.
  induction n as [|n IH].
  - apply iterN_0.
  - unfold ST. eapply star_trans; [ apply iterN_S | ].
    eapply star_trans; [ apply (STEPP_red _ _ _ IH) | ].
    simpl. destruct (enum n) as [i j]. apply star_refl.
Qed.

(** ** Unions *)

Definition UNION (X:ty) : term :=
  Lam (TAr TN (TAr TN X)) [] (Lam TN [TAr TN (TAr TN X)]
    (app TN (app TN (var 1) (pi1 TN TN (ST (var 0)))) (pi2 TN TN (ST (var 0))))).

Lemma typing_UNION X : typing [] (UNION X) (TAr (TAr TN (TAr TN X)) (TAr TN X)).
Proof.
  apply typing_of_wt; [ | unfold UNION, ST; simpl; repeat (split || lia || exact Logic.I) ].
  apply wt_Lam, wt_Lam. econstructor; [ econstructor; [ apply wt_var'; reflexivity | ] | ].
  - apply wt_pi1, wt_iterN; [ apply wt_var'; reflexivity | apply typing_wt, typing_STEPP | ].
    unfold tpair. repeat econstructor.
  - apply wt_pi2, wt_iterN; [ apply wt_var'; reflexivity | apply typing_wt, typing_STEPP | ].
    unfold tpair. repeat econstructor.
Qed.

#[export] Hint Resolve typing_UNION typing_STEPP : closed.

(** Every member of every family is a member of the union. *)
Lemma UNION_hit X S i j : typing [] S (TAr TN (TAr TN X)) -> exists n,
  star (app TN (app (TAr TN (TAr TN X)) (UNION X) S) (num n)) (app TN (app TN S (num i)) (num j)).
Proof.
  intro HS. destruct (enum_onto i j) as [n Hn]. exists n.
  eapply star_trans; [ apply star_app_l, beta | ].
  eapply star_trans; [ apply star_Lam | ].
  unfold pi1, pi2, ST, iterN, Kt. cbn [tsub ins Nat.ltb Nat.leb Nat.eqb pred].
  rewrite (typing_closed _ _ typing_STEPP).
  fold (Kt (TAr NN NN) TN STEPP). fold (iterN NN (num n) STEPP (tpair TN TN Zc Zc)).
  fold (ST (num n)). fold (pi1 TN TN (ST (num n))). fold (pi2 TN TN (ST (num n))).
  assert (H := ST_red n). unfold ST in H. rewrite Hn in H. simpl in H.
  apply star_app; [ apply star_app_r | ].
  - apply (star_pi1' _ _ _ _ _ _ _ H).
  - apply (star_pi2' _ _ _ _ _ _ _ H).
Qed.

(** Two families as a family of families. *)
Definition TWOF (X:ty) : term :=
  Lam (TAr TN X) [] (Lam (TAr TN X) [TAr TN X] (Lam TN [TAr TN X; TAr TN X]
    (caseN (TAr TN X) (var 0) (var 2) (Kt (TAr TN X) TN (var 1))))).

Lemma typing_TWOF X : typing [] (TWOF X) (TAr (TAr TN X) (TAr (TAr TN X) (TAr TN (TAr TN X)))).
Proof.
  apply typing_of_wt; [ | unfold TWOF; fvb_tac ].
  apply wt_Lam, wt_Lam, wt_Lam, wt_caseN; try (apply wt_var'; reflexivity).
  apply wt_Kt, wt_var'. reflexivity.
Qed.

#[export] Hint Resolve typing_TWOF : closed.

Definition UNION2 (X:ty) (F1 F2:term) : term :=
  app (TAr TN (TAr TN X)) (UNION X) (app (TAr TN X) (app (TAr TN X) (TWOF X) F1) F2).

Lemma wt_UNION2 Γ X F1 F2 : wt Γ F1 (TAr TN X) -> wt Γ F2 (TAr TN X) -> wt Γ (UNION2 X F1 F2) (TAr TN X).
Proof.
  intros H1 H2. unfold UNION2.
  econstructor; [ apply typing_wt, typing_UNION | ].
  econstructor; [ econstructor; [ apply typing_wt, typing_TWOF | exact H1 ] | exact H2 ].
Qed.

Lemma typing_UNION2 X F1 F2 : typing [] F1 (TAr TN X) -> typing [] F2 (TAr TN X) ->
  typing [] (UNION2 X F1 F2) (TAr TN X).
Proof.
  intros H1 H2. unfold UNION2.
  econstructor; [ apply typing_UNION | ].
  econstructor; [ econstructor; [ apply typing_TWOF | exact H1 ] | exact H2 ].
Qed.

Lemma tsub_UNION2 ρ X F1 F2 : tsub ρ (UNION2 X F1 F2) =
  app (TAr TN (TAr TN X)) (tsub ρ (UNION X))
      (app (TAr TN X) (app (TAr TN X) (tsub ρ (TWOF X)) (tsub ρ F1)) (tsub ρ F2)).
Proof. reflexivity. Qed.

Lemma fvb_UNION2 j X F1 F2 : fvb j F1 -> fvb j F2 -> fvb j (UNION2 X F1 F2).
Proof.
  intros H1 H2. unfold UNION2.
  pose proof (typing_fvb _ _ (typing_UNION X) j). pose proof (typing_fvb _ _ (typing_TWOF X) j).
  change (fvb j (UNION X) /\ ((fvb j (TWOF X) /\ fvb j F1) /\ fvb j F2)). tauto.
Qed.

Lemma TWOF_red X F1 F2 k : typing [] F1 (TAr TN X) -> typing [] F2 (TAr TN X) ->
  star (app TN (app (TAr TN X) (app (TAr TN X) (TWOF X) F1) F2) (num k))
       (match k with O => F1 | S _ => F2 end).
Proof.
  intros H1 H2.
  eapply star_trans; [ apply star_app_l, star_app_l, beta | ].
  eapply star_trans; [ apply star_app_l, star_Lam | ].
  eapply star_trans; [ apply star_Lam | ].
  rewrite tsub_caseN. cbn [tsub ins Nat.ltb Nat.leb Nat.eqb pred].
  destruct k as [|k]; [ apply caseN_0 | ].
  eapply star_trans; [ apply caseN_S | ]. unfold Kt. apply star_one, st_K.
Qed.

Lemma UNION2_hit1 X F1 F2 j : typing [] F1 (TAr TN X) -> typing [] F2 (TAr TN X) ->
  exists n, star (app TN (UNION2 X F1 F2) (num n)) (app TN F1 (num j)).
Proof.
  intros H1 H2.
  assert (HS : typing [] (app (TAr TN X) (app (TAr TN X) (TWOF X) F1) F2) (TAr TN (TAr TN X))).
  { econstructor; [ econstructor; [ apply typing_TWOF | exact H1 ] | exact H2 ]. }
  destruct (UNION_hit X _ 0 j HS) as [n Hn]. exists n.
  eapply star_trans; [ exact Hn | ]. apply star_app_l. apply (TWOF_red X F1 F2 0); auto.
Qed.

Lemma UNION2_hit2 X F1 F2 j : typing [] F1 (TAr TN X) -> typing [] F2 (TAr TN X) ->
  exists n, star (app TN (UNION2 X F1 F2) (num n)) (app TN F2 (num j)).
Proof.
  intros H1 H2.
  assert (HS : typing [] (app (TAr TN X) (app (TAr TN X) (TWOF X) F1) F2) (TAr TN (TAr TN X))).
  { econstructor; [ econstructor; [ apply typing_TWOF | exact H1 ] | exact H2 ]. }
  destruct (UNION_hit X _ 1 j HS) as [n Hn]. exists n.
  eapply star_trans; [ exact Hn | ]. apply star_app_l. apply (TWOF_red X F1 F2 1); auto.
Qed.
