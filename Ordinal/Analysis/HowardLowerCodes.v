From Stdlib Require Import Arith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
Import ListNotations.

From Ordinal Require Import Defs.
From Ordinal Require Import Operators.
From Ordinal Require Import Arith.
From Ordinal Require Import BachmannDefs.
From Ordinal Require Import BachmannAssoc.
From Ordinal Require Import Analysis.SystemTO.
From Ordinal Require Import Analysis.SystemTOModel.
From Ordinal Require Import Analysis.SystemTOTerms.
From Ordinal Require Import Analysis.HowardLowerKit.
From Ordinal Require Import Analysis.HowardLowerCFE.
From Ordinal Require Import Analysis.HowardLowerFam.

(** * Index trees as codes

    A node of an index tree is read through its children only: the small
    children, and the Ω-families, read at the heights of closed terms.
    For a result type [R], a family is a pair of a small family [N → R]
    and a big family [N → O → R]; an algebra builds a result from a
    family, and a code maps every algebra to the family of results of the
    children of the tree.  A code represents a tree when, for every
    relation [ρ] closed under reduction and downward closed under [bsub],
    and every algebra respecting [ρ], the family covers the children of
    the tree.  See [HowardPlan.md], milestone 6 design. *)

Open Scope ord_scope.

Definition FamR (R:ty) : ty := TPr (TAr TN R) (TAr TN (TAr TO R)).
Definition AlgR (R:ty) : ty := TAr (FamR R) R.
Definition KC (R:ty) : ty := TAr (AlgR R) (FamR R).

(** A closed inhabitant of every type. *)
Fixpoint inh (A:ty) : term :=
  match A with
  | TN => Zc
  | TO => ZOc
  | TAr A B => Kt B A (inh B)
  | TPr A B => tpair A B (inh A) (inh B)
  end.

Lemma typing_inh A : typing [] (inh A) A.
Proof.
  induction A as [| |A IHA B IHB|A IHA B IHB]; simpl.
  - constructor.
  - constructor.
  - unfold Kt. econstructor; [ constructor | exact IHB ].
  - unfold tpair. econstructor; [ econstructor; [ constructor | exact IHA ] | exact IHB ].
Qed.

#[export] Hint Resolve typing_inh : closed.

Definition smallF (R:ty) (fam:term) : term := pi1 (TAr TN R) (TAr TN (TAr TO R)) fam.
Definition bigF (R:ty) (fam:term) : term := pi2 (TAr TN R) (TAr TN (TAr TO R)) fam.

(** ** Relations and representation *)

Definition starclosed (R:ty) (ρ:term -> BOrd -> Prop) : Prop :=
  forall M M' T, star M M' -> typing [] M R -> ρ M' T -> ρ M T.

Definition bsubclosed (ρ:term -> BOrd -> Prop) : Prop :=
  forall r T T', bsub T' T -> ρ r T -> ρ r T'.

Definition good (R:ty) (ρ:term -> BOrd -> Prop) : Prop := starclosed R ρ /\ bsubclosed ρ.

Definition covers (R:ty) (ρ:term -> BOrd -> Prop) (fam:term) (T:BOrd) : Prop :=
  (forall a : bsmall T, exists n, ρ (app TN (smallF R fam) (num n)) (bsmallSz T a)) /\
  (forall c : bbig T, exists n, forall u, typing [] u TO ->
     ρ (app TO (app TN (bigF R fam) (num n)) u) (bbigSz T c (term_height u))).

Definition respects (R:ty) (ρ:term -> BOrd -> Prop) (a:term) : Prop :=
  forall fam T, typing [] fam (FamR R) -> covers R ρ fam T -> ρ (app (FamR R) a fam) T.

Definition rep (R:ty) (κ:term) (T:BOrd) : Prop :=
  typing [] κ (KC R) /\
  forall ρ a, good R ρ -> typing [] a (AlgR R) -> respects R ρ a -> covers R ρ (app (AlgR R) κ a) T.

Lemma typing_smallF R fam : typing [] fam (FamR R) -> typing [] (smallF R fam) (TAr TN R).
Proof. intro H. apply typing_pi1, H. Qed.

Lemma typing_bigF R fam : typing [] fam (FamR R) -> typing [] (bigF R fam) (TAr TN (TAr TO R)).
Proof. intro H. apply typing_pi2, H. Qed.

Lemma covers_star R ρ fam fam' T : good R ρ -> star fam fam' -> typing [] fam (FamR R) ->
  covers R ρ fam' T -> covers R ρ fam T.
Proof.
  intros [Hs _] Hred Hf [H1 H2]. split.
  - intro x. destruct (H1 x) as [n Hn]. exists n. eapply Hs; [ | | exact Hn ].
    + unfold smallF, pi1. apply star_app_l, star_app_r, Hred.
    + econstructor; [ apply typing_smallF, Hf | apply typing_num ].
  - intro c. destruct (H2 c) as [n Hn]. exists n. intros u Hu. eapply Hs; [ | | apply Hn, Hu ].
    + unfold bigF, pi2. apply star_app_l, star_app_l, star_app_r, Hred.
    + econstructor; [ econstructor; [ apply typing_bigF, Hf | apply typing_num ] | exact Hu ].
Qed.

Lemma covers_bsub R ρ fam T T' : good R ρ -> bsub T' T -> covers R ρ fam T -> covers R ρ fam T'.
Proof.
  intros [_ Hb] HT [H1 H2]. split.
  - intro x. destruct (bsub_small _ _ HT x) as [y Hy]. destruct (H1 y) as [n Hn].
    exists n. eapply Hb; eauto.
  - intro c. destruct (bsub_big _ _ HT c) as [d Hd]. destruct (H2 d) as [n Hn].
    exists n. intros u Hu. eapply Hb; [ apply Hd | apply Hn, Hu ].
Qed.

Lemma rep_bsub R κ T T' : rep R κ T -> bsub T' T -> rep R κ T'.
Proof.
  intros [Hκ H] HT. split; auto. intros ρ a Hρ Ha Hr. eapply covers_bsub; eauto.
Qed.

Lemma rep_star R κ κ' T : star κ κ' -> typing [] κ (KC R) -> rep R κ' T -> rep R κ T.
Proof.
  intros Hs Hκ [_ H]. split; auto. intros ρ a Hρ Ha Hr.
  eapply covers_star; [ exact Hρ | apply star_app_l, Hs | econstructor; eauto | apply H; auto ].
Qed.

(** Folding a code with a respecting algebra. *)
Lemma rep_fold R κ T ρ a : rep R κ T -> good R ρ -> typing [] a (AlgR R) -> respects R ρ a ->
  ρ (app (FamR R) a (app (AlgR R) κ a)) T.
Proof.
  intros [Hκ H] Hρ Ha Hr. apply Hr; [ econstructor; eauto | apply H; auto ].
Qed.

(** ** Codes of trees without children, nodes, joins and suprema *)

Definition KZERO (R:ty) : term := Kt (FamR R) (AlgR R) (inh (FamR R)).

Lemma typing_KZERO R : typing [] (KZERO R) (KC R).
Proof. unfold KZERO, Kt. econstructor; [ constructor | apply typing_inh ]. Qed.

#[export] Hint Resolve typing_KZERO : closed.

Lemma rep_empty R T : (bsmall T -> False) -> (bbig T -> False) -> rep R (KZERO R) T.
Proof.
  intros H1 H2. split; [ apply typing_KZERO | ].
  intros ρ a _ _ _. split; [ intro x; elim (H1 x) | intro c; elim (H2 c) ].
Qed.

Definition KsT (R:ty) : ty := TAr TN (KC R).
Definition KbT (R:ty) : ty := TAr TN (TAr TO (KC R)).

(** [NODE Ks Kb a = (n ↦ a (Ks n a), n u ↦ a (Kb n u a))]. *)
Definition NODE (R:ty) : term :=
  Lam (KsT R) [] (Lam (KbT R) [KsT R] (Lam (AlgR R) [KbT R; KsT R]
    (tpair (TAr TN R) (TAr TN (TAr TO R))
      (Lam TN [AlgR R; KbT R; KsT R]
         (app (FamR R) (var 1) (app (AlgR R) (app TN (var 3) (var 0)) (var 1))))
      (Lam TN [AlgR R; KbT R; KsT R] (Lam TO [TN; AlgR R; KbT R; KsT R]
         (app (FamR R) (var 2) (app (AlgR R) (app TO (app TN (var 3) (var 1)) (var 0)) (var 2)))))))).

Lemma typing_NODE R : typing [] (NODE R) (TAr (KsT R) (TAr (KbT R) (KC R))).
Proof.
  apply typing_of_wt; [ | unfold NODE, tpair; fvb_tac ].
  apply wt_Lam, wt_Lam, wt_Lam, wt_tpair.
  - apply wt_Lam. econstructor; [ apply wt_var'; reflexivity | ].
    econstructor; [ econstructor | ]; apply wt_var'; reflexivity.
  - apply wt_Lam, wt_Lam. econstructor; [ apply wt_var'; reflexivity | ].
    econstructor; [ econstructor; [ econstructor | ] | ]; apply wt_var'; reflexivity.
Qed.

#[export] Hint Resolve typing_NODE : closed.

Definition NODEi (R:ty) (Ks Kb:term) : term := app (KbT R) (app (KsT R) (NODE R) Ks) Kb.

Lemma typing_NODEi R Ks Kb : typing [] Ks (KsT R) -> typing [] Kb (KbT R) -> typing [] (NODEi R Ks Kb) (KC R).
Proof. intros. unfold NODEi. econstructor; [ econstructor; [ apply typing_NODE | eauto ] | eauto ]. Qed.

Lemma NODE_small R Ks Kb a n : typing [] Ks (KsT R) -> typing [] Kb (KbT R) -> typing [] a (AlgR R) ->
  star (app TN (smallF R (app (AlgR R) (NODEi R Ks Kb) a)) (num n))
       (app (FamR R) a (app (AlgR R) (app TN Ks (num n)) a)).
Proof.
  intros HKs HKb Ha. unfold smallF, NODEi, NODE at 1.
  eapply star_trans; [ apply star_app_l, star_app_r, beta3 | ].
  eapply star_trans; [ apply star_app_l, star_pi1 | ].
  eapply star_trans; [ apply star_Lam | ]. apply star_refl.
Qed.

Lemma NODE_big R Ks Kb a n u : typing [] Ks (KsT R) -> typing [] Kb (KbT R) -> typing [] a (AlgR R) ->
  star (app TO (app TN (bigF R (app (AlgR R) (NODEi R Ks Kb) a)) (num n)) u)
       (app (FamR R) a (app (AlgR R) (app TO (app TN Kb (num n)) u) a)).
Proof.
  intros HKs HKb Ha. unfold bigF, NODEi, NODE at 1.
  eapply star_trans; [ apply star_app_l, star_app_l, star_app_r, beta3 | ].
  eapply star_trans; [ apply star_app_l, star_app_l, star_pi2 | ].
  eapply star_trans; [ apply star_app_l, star_Lam | ].
  eapply star_trans; [ apply star_Lam | ]. apply star_refl.
Qed.

Lemma rep_node R Ks Kb A g C h : typing [] Ks (KsT R) -> typing [] Kb (KbT R) ->
  (forall x : A, exists n, rep R (app TN Ks (num n)) (g x)) ->
  (forall c : C, exists n, forall u, typing [] u TO -> rep R (app TO (app TN Kb (num n)) u) (h c (term_height u))) ->
  rep R (NODEi R Ks Kb) (bnode A g C h).
Proof.
  intros HKs HKb Hs Hb. split; [ apply typing_NODEi; auto | ].
  intros ρ a Hρ Ha Hr. split.
  - intro x. destruct (Hs x) as [n Hn]. exists n.
    eapply (proj1 Hρ); [ apply NODE_small; auto | | apply rep_fold; auto ].
    econstructor; [ apply typing_smallF; econstructor; [ apply typing_NODEi; auto | exact Ha ] | apply typing_num ].
  - intro c. destruct (Hb c) as [n Hn]. exists n. intros u Hu.
    eapply (proj1 Hρ); [ apply NODE_big; auto | | apply rep_fold; auto; apply Hn, Hu ].
    econstructor; [ econstructor; [ apply typing_bigF; econstructor; [ apply typing_NODEi; auto | exact Ha ]
                                  | apply typing_num ] | exact Hu ].
Qed.

(** *** Union of two families *)

Definition famU (R:ty) (f1 f2:term) : term :=
  tpair (TAr TN R) (TAr TN (TAr TO R)) (UNION2 R (smallF R f1) (smallF R f2))
        (UNION2 (TAr TO R) (bigF R f1) (bigF R f2)).

Lemma wt_famU Γ R f1 f2 : wt Γ f1 (FamR R) -> wt Γ f2 (FamR R) -> wt Γ (famU R f1 f2) (FamR R).
Proof.
  intros H1 H2. unfold famU. apply wt_tpair; apply wt_UNION2; first [ apply wt_pi1 | apply wt_pi2 ]; auto.
Qed.

Lemma typing_famU R f1 f2 : typing [] f1 (FamR R) -> typing [] f2 (FamR R) -> typing [] (famU R f1 f2) (FamR R).
Proof.
  intros H1 H2. unfold famU, tpair.
  econstructor; [ econstructor; [ constructor | ] | ]; apply typing_UNION2;
    first [ apply typing_smallF | apply typing_bigF ]; auto.
Qed.

Lemma fvb_famU j R f1 f2 : fvb j f1 -> fvb j f2 -> fvb j (famU R f1 f2).
Proof.
  intros H1 H2. unfold famU, tpair. cbn [fvb].
  split; [ split; [ exact Logic.I | ] | ]; apply fvb_UNION2; unfold smallF, bigF, pi1, pi2; cbn [fvb]; auto.
Qed.

Lemma tsub_famU ρ R f1 f2 : tsub ρ (famU R f1 f2) =
  tpair (TAr TN R) (TAr TN (TAr TO R))
    (app (TAr TN (TAr TN R)) (tsub ρ (UNION R))
       (app (TAr TN R) (app (TAr TN R) (tsub ρ (TWOF R)) (smallF R (tsub ρ f1))) (smallF R (tsub ρ f2))))
    (app (TAr TN (TAr TN (TAr TO R))) (tsub ρ (UNION (TAr TO R)))
       (app (TAr TN (TAr TO R)) (app (TAr TN (TAr TO R)) (tsub ρ (TWOF (TAr TO R))) (bigF R (tsub ρ f1)))
          (bigF R (tsub ρ f2)))).
Proof. reflexivity. Qed.

Ltac closed_famU R :=
  rewrite ?tsub_famU, ?(typing_closed _ _ (typing_UNION R)), ?(typing_closed _ _ (typing_UNION (TAr TO R))),
    ?(typing_closed _ _ (typing_TWOF R)), ?(typing_closed _ _ (typing_TWOF (TAr TO R))).

Lemma covers_famU R ρ f1 f2 x y : good R ρ -> typing [] f1 (FamR R) -> typing [] f2 (FamR R) ->
  covers R ρ f1 x -> covers R ρ f2 y -> covers R ρ (famU R f1 f2) (blub x y).
Proof.
  intros Hρ H1 H2 [Hx1 Hx2] [Hy1 Hy2]. destruct x as [A g C h], y as [B g' D h']. split.
  - intros [a|b].
    + destruct (Hx1 a) as [n Hn].
      destruct (UNION2_hit1 R (smallF R f1) (smallF R f2) n) as [m Hm];
        try apply typing_smallF; auto.
      exists m. eapply (proj1 Hρ); [ | | exact Hn ].
      * eapply star_trans; [ apply star_app_l, star_pi1 | exact Hm ].
      * econstructor; [ apply typing_smallF, typing_famU; auto | apply typing_num ].
    + destruct (Hy1 b) as [n Hn].
      destruct (UNION2_hit2 R (smallF R f1) (smallF R f2) n) as [m Hm];
        try apply typing_smallF; auto.
      exists m. eapply (proj1 Hρ); [ | | exact Hn ].
      * eapply star_trans; [ apply star_app_l, star_pi1 | exact Hm ].
      * econstructor; [ apply typing_smallF, typing_famU; auto | apply typing_num ].
  - intros [c|d].
    + destruct (Hx2 c) as [n Hn].
      destruct (UNION2_hit1 (TAr TO R) (bigF R f1) (bigF R f2) n) as [m Hm];
        try apply typing_bigF; auto.
      exists m. intros u Hu. eapply (proj1 Hρ); [ | | apply Hn, Hu ].
      * apply star_app_l. eapply star_trans; [ apply star_app_l, star_pi2 | exact Hm ].
      * econstructor; [ econstructor; [ apply typing_bigF, typing_famU; auto | apply typing_num ] | exact Hu ].
    + destruct (Hy2 d) as [n Hn].
      destruct (UNION2_hit2 (TAr TO R) (bigF R f1) (bigF R f2) n) as [m Hm];
        try apply typing_bigF; auto.
      exists m. intros u Hu. eapply (proj1 Hρ); [ | | apply Hn, Hu ].
      * apply star_app_l. eapply star_trans; [ apply star_app_l, star_pi2 | exact Hm ].
      * econstructor; [ econstructor; [ apply typing_bigF, typing_famU; auto | apply typing_num ] | exact Hu ].
Qed.

(** *** Joins *)

Definition LUB (R:ty) : term :=
  Lam (KC R) [] (Lam (KC R) [KC R] (Lam (AlgR R) [KC R; KC R]
    (famU R (app (AlgR R) (var 2) (var 0)) (app (AlgR R) (var 1) (var 0))))).

Lemma typing_LUB R : typing [] (LUB R) (TAr (KC R) (TAr (KC R) (KC R))).
Proof.
  apply typing_of_wt; [ | unfold LUB; repeat apply fvb_Lam; apply fvb_famU; simpl; lia ].
  apply wt_Lam, wt_Lam, wt_Lam, wt_famU; econstructor; apply wt_var'; reflexivity.
Qed.

#[export] Hint Resolve typing_LUB : closed.

Definition LUBi (R:ty) (κ1 κ2:term) : term := app (KC R) (app (KC R) (LUB R) κ1) κ2.

Lemma typing_LUBi R κ1 κ2 : typing [] κ1 (KC R) -> typing [] κ2 (KC R) -> typing [] (LUBi R κ1 κ2) (KC R).
Proof. intros. unfold LUBi. econstructor; [ econstructor; [ apply typing_LUB | eauto ] | eauto ]. Qed.

Lemma LUB_red R κ1 κ2 a :
  star (app (AlgR R) (LUBi R κ1 κ2) a) (famU R (app (AlgR R) κ1 a) (app (AlgR R) κ2 a)).
Proof.
  unfold LUBi, LUB at 1. eapply star_trans; [ apply beta3 | ].
  closed_famU R. apply star_refl.
Qed.

Lemma rep_lub R κ1 κ2 x y : rep R κ1 x -> rep R κ2 y -> rep R (LUBi R κ1 κ2) (blub x y).
Proof.
  intros [H1 Hx] [H2 Hy]. split; [ apply typing_LUBi; auto | ].
  intros ρ a Hρ Ha Hr.
  eapply covers_star; [ exact Hρ | apply LUB_red | econstructor; [ apply typing_LUBi; auto | exact Ha ] | ].
  apply covers_famU; auto; econstructor; eauto.
Qed.

(** *** Suprema of countable families *)

(** [Fa = λi. Kf i a], as [S Kf (K a)]. *)
Definition Fa (R:ty) (Kf a:term) : term :=
  app (TAr TN (AlgR R)) (app (KsT R) (Sc TN (AlgR R) (FamR R)) Kf) (Kt (AlgR R) TN a).

Definition SUPK (R:ty) : term :=
  Lam (KsT R) [] (Lam (AlgR R) [KsT R]
    (tpair (TAr TN R) (TAr TN (TAr TO R))
       (app (TAr TN (TAr TN R)) (UNION R)
          (COMP TN (FamR R) (TAr TN R) (P1c (TAr TN R) (TAr TN (TAr TO R))) (Fa R (var 1) (var 0))))
       (app (TAr TN (TAr TN (TAr TO R))) (UNION (TAr TO R))
          (COMP TN (FamR R) (TAr TN (TAr TO R)) (P2c (TAr TN R) (TAr TN (TAr TO R))) (Fa R (var 1) (var 0)))))).

Lemma wt_Fa Γ R Kf a : wt Γ Kf (KsT R) -> wt Γ a (AlgR R) -> wt Γ (Fa R Kf a) (TAr TN (FamR R)).
Proof.
  intros H1 H2. unfold Fa. econstructor; [ econstructor; [ constructor | exact H1 ] | apply wt_Kt, H2 ].
Qed.

Lemma typing_SUPK R : typing [] (SUPK R) (TAr (KsT R) (KC R)).
Proof.
  apply typing_of_wt.
  - apply wt_Lam, wt_Lam, wt_tpair.
    + apply (wt_app _ (TAr TN (TAr TN R))); [ apply typing_wt, typing_UNION | ].
      apply wt_COMP; [ constructor | apply wt_Fa; apply wt_var'; reflexivity ].
    + apply (wt_app _ (TAr TN (TAr TN (TAr TO R)))); [ apply typing_wt, typing_UNION | ].
      apply wt_COMP; [ constructor | apply wt_Fa; apply wt_var'; reflexivity ].
  - unfold SUPK, tpair, COMP, Fa, Kt. repeat apply fvb_Lam.
    pose proof (typing_fvb _ _ (typing_UNION R) 2). pose proof (typing_fvb _ _ (typing_UNION (TAr TO R)) 2).
    simpl. repeat (split || assumption || lia || exact Logic.I).
Qed.

#[export] Hint Resolve typing_SUPK : closed.

Definition SUPKi (R:ty) (Kf:term) : term := app (KsT R) (SUPK R) Kf.

Lemma typing_SUPKi R Kf : typing [] Kf (KsT R) -> typing [] (SUPKi R Kf) (KC R).
Proof. intros. unfold SUPKi. econstructor; [ apply typing_SUPK | eauto ]. Qed.

Lemma Fa_red R Kf a i : star (app TN (Fa R Kf a) (num i)) (app (AlgR R) (app TN Kf (num i)) a).
Proof.
  unfold Fa, Kt. eapply star_step; [ apply st_S | ]. apply star_app_r. apply star_one, st_K.
Qed.

Lemma rep_sup R {I:Type} (F:I -> BOrd) Kf : typing [] Kf (KsT R) ->
  (forall i, exists n, rep R (app TN Kf (num n)) (F i)) -> rep R (SUPKi R Kf) (bsup F).
Proof.
  intros HKf HF. split; [ apply typing_SUPKi; auto | ].
  intros ρ a Hρ Ha Hr.
  set (Fa' := Fa R Kf a).
  assert (HFa : typing [] Fa' (TAr TN (FamR R))).
  { unfold Fa', Fa, Kt. econstructor; [ econstructor; [ constructor | exact HKf ] | ].
    econstructor; [ constructor | exact Ha ]. }
  assert (Hred : star (app (AlgR R) (SUPKi R Kf) a)
    (tpair (TAr TN R) (TAr TN (TAr TO R))
       (app (TAr TN (TAr TN R)) (UNION R) (COMP TN (FamR R) (TAr TN R) (P1c (TAr TN R) (TAr TN (TAr TO R))) Fa'))
       (app (TAr TN (TAr TN (TAr TO R))) (UNION (TAr TO R))
          (COMP TN (FamR R) (TAr TN (TAr TO R)) (P2c (TAr TN R) (TAr TN (TAr TO R))) Fa')))).
  { unfold SUPKi, SUPK at 1. eapply star_trans; [ apply beta2 | ].
    unfold tpair. cbn [tsub ins Nat.ltb Nat.leb Nat.eqb pred]. rewrite tsub_COMP, tsub_COMP.
    rewrite (typing_closed _ _ (typing_UNION R)), (typing_closed _ _ (typing_UNION (TAr TO R))).
    apply star_refl. }
  assert (HP1 : typing [] (COMP TN (FamR R) (TAr TN R) (P1c (TAr TN R) (TAr TN (TAr TO R))) Fa')
                       (TAr TN (TAr TN R))) by (apply typing_COMP; [ constructor | exact HFa ]).
  assert (HP2 : typing [] (COMP TN (FamR R) (TAr TN (TAr TO R)) (P2c (TAr TN R) (TAr TN (TAr TO R))) Fa')
                       (TAr TN (TAr TN (TAr TO R)))) by (apply typing_COMP; [ constructor | exact HFa ]).
  assert (Hm : forall i, typing [] (app (AlgR R) (app TN Kf (num i)) a) (FamR R)).
  { intro i. econstructor; [ econstructor; [ exact HKf | apply typing_num ] | exact Ha ]. }
  eapply covers_star; [ exact Hρ | exact Hred | econstructor; [ apply typing_SUPKi; auto | exact Ha ] | ].
  split.
  - intros [i x]. destruct (HF i) as [k Hk]. destruct (proj1 (proj2 Hk ρ a Hρ Ha Hr) x) as [j Hj].
    destruct (UNION_hit R _ k j HP1) as [m Hm']. exists m.
    eapply (proj1 Hρ); [ | | exact Hj ].
    + eapply star_trans; [ apply star_app_l, star_pi1 | ]. eapply star_trans; [ exact Hm' | ].
      apply star_app_l. eapply star_trans; [ apply COMP_red | ].
      unfold smallF, pi1. apply star_app_r, Fa_red.
    + econstructor; [ apply typing_pi1; unfold tpair; econstructor;
        [ econstructor; [ constructor | econstructor; [ apply typing_UNION | exact HP1 ] ]
        | econstructor; [ apply typing_UNION | exact HP2 ] ] | apply typing_num ].
  - intros [i c]. destruct (HF i) as [k Hk]. destruct (proj2 (proj2 Hk ρ a Hρ Ha Hr) c) as [j Hj].
    destruct (UNION_hit (TAr TO R) _ k j HP2) as [m Hm']. exists m. intros u Hu.
    eapply (proj1 Hρ); [ | | apply Hj, Hu ].
    + apply star_app_l. eapply star_trans; [ apply star_app_l, star_pi2 | ].
      eapply star_trans; [ exact Hm' | ].
      apply star_app_l. eapply star_trans; [ apply COMP_red | ].
      unfold bigF, pi2. apply star_app_r, Fa_red.
    + econstructor; [ econstructor; [ apply typing_pi2; unfold tpair; econstructor;
        [ econstructor; [ constructor | econstructor; [ apply typing_UNION | exact HP1 ] ]
        | econstructor; [ apply typing_UNION | exact HP2 ] ] | apply typing_num ] | exact Hu ].
Qed.

(** *** Successor *)

Definition SUCCi (R:ty) (κ:term) : term := NODEi R (Kt (KC R) TN κ) (inh (KbT R)).

Lemma rep_succ R κ x : rep R κ x -> rep R (SUCCi R κ) (bsucc x).
Proof.
  intros Hx. assert (Hκ := proj1 Hx).
  apply rep_node; [ unfold Kt; econstructor; [ constructor | exact Hκ ] | apply typing_inh | | ].
  - intros []. exists 0%nat. eapply rep_star; [ unfold Kt; apply star_one, st_K | | exact Hx ].
    unfold Kt. econstructor; [ econstructor; [ constructor | exact Hκ ] | apply typing_num ].
  - intros [].
Qed.

(** *** Addition: [badd M P] reads [M]'s children, and [P]'s children
    shifted by [M] (the algebra [a_M fam = a (κ_M a ∪ fam)]). *)

Definition AM (R:ty) : term :=
  Lam (FamR R) [AlgR R; KC R; KC R]
    (app (FamR R) (var 1) (famU R (app (AlgR R) (var 3) (var 1)) (var 0))).

Definition ADD (R:ty) : term :=
  Lam (KC R) [] (Lam (KC R) [KC R] (Lam (AlgR R) [KC R; KC R]
    (famU R (app (AlgR R) (var 2) (var 0)) (app (AlgR R) (var 1) (AM R))))).

Lemma wt_AM R : wt (ctx [AlgR R; KC R; KC R]) (AM R) (AlgR R).
Proof.
  apply wt_Lam. econstructor; [ apply wt_var'; reflexivity | ].
  apply wt_famU; [ econstructor | ]; apply wt_var'; reflexivity.
Qed.

Lemma typing_ADD R : typing [] (ADD R) (TAr (KC R) (TAr (KC R) (KC R))).
Proof.
  apply typing_of_wt.
  - apply wt_Lam, wt_Lam, wt_Lam, wt_famU; econstructor; try (apply wt_var'; reflexivity).
    apply wt_AM.
  - unfold ADD. repeat apply fvb_Lam. apply fvb_famU; [ simpl; lia | ].
    split; [ simpl; lia | ]. unfold AM. apply fvb_Lam.
    split; [ simpl; lia | ]. apply fvb_famU; simpl; lia.
Qed.

#[export] Hint Resolve typing_ADD : closed.

Definition ADDi (R:ty) (κM κP:term) : term := app (KC R) (app (KC R) (ADD R) κM) κP.

Lemma typing_ADDi R κM κP : typing [] κM (KC R) -> typing [] κP (KC R) -> typing [] (ADDi R κM κP) (KC R).
Proof. intros. unfold ADDi. econstructor; [ econstructor; [ apply typing_ADD | eauto ] | eauto ]. Qed.

Definition AMi (R:ty) (κM κP a:term) : term := tsub (ins 0 a (ins 0 κP (ins 0 κM var))) (AM R).

Lemma typing_AMi R κM κP a : typing [] κM (KC R) -> typing [] κP (KC R) -> typing [] a (AlgR R) ->
  typing [] (AMi R κM κP a) (AlgR R).
Proof.
  intros H1 H2 H3. apply (typing_inst [AlgR R; KC R; KC R]); [ apply wt_AM | | ].
  - unfold AM. apply fvb_Lam. split; [ simpl; lia | ]. apply fvb_famU; simpl; lia.
  - intros [|[|[|i]]] Hi; [ exact H3 | exact H2 | exact H1 | simpl in Hi; lia ].
Qed.

Lemma ADD_red R κM κP a : star (app (AlgR R) (ADDi R κM κP) a)
  (famU R (app (AlgR R) κM a) (app (AlgR R) κP (AMi R κM κP a))).
Proof.
  unfold ADDi, ADD at 1. eapply star_trans; [ apply beta3 | ].
  closed_famU R. apply star_refl.
Qed.

Lemma AM_red R κM κP a fam : star (app (FamR R) (AMi R κM κP a) fam)
  (app (FamR R) a (famU R (app (AlgR R) κM a) fam)).
Proof.
  unfold AMi, AM. eapply star_trans; [ apply star_Lam | ].
  closed_famU R. apply star_refl.
Qed.

Lemma rep_add R κM κP M P : rep R κM M -> rep R κP P -> rep R (ADDi R κM κP) (badd M P).
Proof.
  intros HM HP. assert (HκM := proj1 HM). assert (HκP := proj1 HP).
  split; [ apply typing_ADDi; auto | ].
  intros ρ a Hρ Ha Hr.
  assert (HAM : typing [] (AMi R κM κP a) (AlgR R)) by (apply typing_AMi; auto).
  assert (HcM : covers R ρ (app (AlgR R) κM a) M) by (apply (proj2 HM); auto).
  assert (HfM : typing [] (app (AlgR R) κM a) (FamR R)) by (econstructor; eauto).
  eapply covers_star; [ exact Hρ | apply ADD_red | econstructor; [ apply typing_ADDi; auto | exact Ha ] | ].
  destruct P as [B g D h]. cbn [badd].
  apply covers_famU; auto; [ econstructor; eauto | ].
  (* the children of [P], shifted by [M] *)
  set (ρM := fun r T => ρ r (badd M T)).
  assert (HρM : good R ρM).
  { split.
    - intros N N' T Hs HT HN. apply (proj1 Hρ) with N'; auto.
    - intros r T T' HT HN. apply (proj2 Hρ) with (badd M T); auto. apply bsub_badd_r, HT. }
  assert (HrM : respects R ρM (AMi R κM κP a)).
  { intros fam T Hfam HcT. unfold ρM.
    apply (proj1 Hρ) with (app (FamR R) a (famU R (app (AlgR R) κM a) fam)).
    - apply AM_red.
    - econstructor; [ exact HAM | exact Hfam ].
    - apply Hr; [ apply typing_famU; auto | ].
      destruct T as [B' g' D' h']. cbn [badd]. apply covers_famU; auto. }
  exact (proj2 HP ρM (AMi R κM κP a) HρM HAM HrM).
Qed.

(** *** [embed (height t)], by recursion on [t] *)

Definition STEPEMB (R:ty) : term :=
  Lam (TAr TN TO) [] (Lam (KsT R) [TAr TN TO] (NODEi R (var 0) (inh (KbT R)))).

Lemma typing_STEPEMB R : typing [] (STEPEMB R) (GO (KC R)).
Proof.
  apply typing_of_wt.
  - apply wt_Lam, wt_Lam. unfold NODEi.
    econstructor; [ econstructor; [ apply typing_wt, typing_NODE | apply wt_var'; reflexivity ] | ].
    apply typing_wt, typing_inh.
  - pose proof (typing_inh (KbT R)). unfold STEPEMB, NODEi. fvb_tac.
Qed.

#[export] Hint Resolve typing_STEPEMB : closed.

Definition EMBi (R:ty) (t:term) : term := roapp (KC R) t (KZERO R) (STEPEMB R).

Lemma typing_EMBi R t : typing [] t TO -> typing [] (EMBi R t) (KC R).
Proof. intro Ht. apply typing_roapp; auto using typing_KZERO, typing_STEPEMB. Qed.

Lemma ord_le_of_eq x y : x ≈ y -> x ≤ y.
Proof. intros [H _]. exact H. Qed.

Lemma rep_emb R t : typing [] t TO -> rep R (EMBi R t) (embed (term_height t)).
Proof.
  revert t. apply O_ind.
  - intros t t' Hs Ht IH. rewrite <- (term_height_star t t' Hs Ht).
    eapply rep_star; [ apply roapp_star, Hs | apply typing_EMBi, Ht | exact IH ].
  - rewrite term_height_ZO.
    eapply rep_star; [ apply roapp_ZO | apply typing_EMBi; constructor | ].
    apply rep_empty; intros [].
  - intros G HG IH.
    set (r := rfapp (KC R) G (KZERO R) (STEPEMB R)).
    assert (Hr : typing [] r (KsT R)) by (apply typing_rfapp; auto using typing_KZERO, typing_STEPEMB).
    eapply rep_bsub with (T := embed (ord nat (fun n => term_height (app TN G (num n))))).
    2: { apply bsub_embed, ord_le_of_eq, term_height_Sup, HG. }
    eapply rep_star; [ | apply typing_EMBi, typing_SupT, HG | ].
    { eapply star_trans; [ apply roapp_Sup | ]. unfold rostep, STEPEMB at 1.
      eapply star_trans; [ apply beta2 | ]. unfold NODEi. cbn [tsub ins Nat.ltb Nat.leb Nat.eqb pred].
      rewrite (typing_closed _ _ (typing_NODE R)), (typing_closed _ _ (typing_inh (KbT R))).
      apply star_refl. }
    apply rep_node; [ exact Hr | apply typing_inh | | intros [] ].
    intro n. exists n.
    eapply rep_star; [ apply rfapp_num | econstructor; [ exact Hr | apply typing_num ] | apply IH ].
Qed.

Definition EMBF (R:ty) : term := Lam TO [] (EMBi R (var 0)).

Lemma typing_EMBF R : typing [] (EMBF R) (TAr TO (KC R)).
Proof.
  apply typing_of_wt.
  - apply wt_Lam, wt_roapp; [ apply wt_var'; reflexivity | apply typing_wt, typing_KZERO
                            | apply typing_wt, typing_STEPEMB ].
  - pose proof (typing_KZERO R). pose proof (typing_STEPEMB R). unfold EMBF, EMBi. fvb_tac.
Qed.

#[export] Hint Resolve typing_EMBF : closed.

Lemma EMBF_red R t : star (app TO (EMBF R) t) (EMBi R t).
Proof.
  eapply star_trans; [ apply beta | ]. unfold EMBi. rewrite tsub_roapp.
  cbn [tsub ins Nat.ltb Nat.leb Nat.eqb pred].
  rewrite (typing_closed _ _ (typing_KZERO R)), (typing_closed _ _ (typing_STEPEMB R)). apply star_refl.
Qed.

(** *** Ω *)

Definition OMEGAK (R:ty) : term := NODEi R (inh (KsT R)) (Kt (TAr TO (KC R)) TN (EMBF R)).

Lemma typing_OMEGAK R : typing [] (OMEGAK R) (KC R).
Proof.
  apply typing_NODEi; [ apply typing_inh | ]. unfold Kt, KbT. econstructor; [ constructor | apply typing_EMBF ].
Qed.

Lemma rep_Omega R : rep R (OMEGAK R) bOmega.
Proof.
  apply rep_node; [ apply typing_inh | unfold Kt, KbT; econstructor; [ constructor | apply typing_EMBF ]
                  | intros [] | ].
  intros []. exists 0%nat. intros u Hu.
  eapply rep_star; [ | | apply rep_emb, Hu ].
  - eapply star_trans; [ apply star_app_l; unfold Kt; apply star_one, st_K | apply EMBF_red ].
  - econstructor; [ econstructor; [ unfold Kt; econstructor; [ constructor | apply typing_EMBF ]
                                  | apply typing_num ] | exact Hu ].
Qed.

(** *** [bmul P (embed (height t))], by recursion on [t] *)

(** [λx. ADD x κP], as [S ADD (K κP)]. *)
Definition ADDR (R:ty) (κP:term) : term :=
  app (TAr (KC R) (KC R)) (app (TAr (KC R) (TAr (KC R) (KC R))) (Sc (KC R) (KC R) (KC R)) (ADD R))
      (Kt (KC R) (KC R) κP).

Lemma wt_ADDR Γ R κP : wt Γ κP (KC R) -> wt Γ (ADDR R κP) (TAr (KC R) (KC R)).
Proof.
  intro H. unfold ADDR.
  econstructor; [ econstructor; [ constructor | apply typing_wt, typing_ADD ] | apply wt_Kt, H ].
Qed.

Lemma ADDR_red R κP x : star (app (KC R) (ADDR R κP) x) (ADDi R x κP).
Proof.
  unfold ADDR, ADDi, Kt. eapply star_step; [ apply st_S | ]. apply star_app_r. apply star_one, st_K.
Qed.

Definition STEPMF (R:ty) : term :=
  Lam (KC R) [] (Lam (TAr TN TO) [KC R] (Lam (KsT R) [TAr TN TO; KC R]
    (LUBi R (SUPKi R (COMP TN (KC R) (KC R) (ADDR R (var 2)) (var 0))) (KZERO R)))).

Lemma typing_STEPMF R : typing [] (STEPMF R) (TAr (KC R) (GO (KC R))).
Proof.
  apply typing_of_wt.
  - apply wt_Lam, wt_Lam, wt_Lam. unfold LUBi, SUPKi.
    econstructor; [ econstructor; [ apply typing_wt, typing_LUB | ] | apply typing_wt, typing_KZERO ].
    econstructor; [ apply typing_wt, typing_SUPK | ].
    apply wt_COMP; [ apply wt_ADDR | ]; apply wt_var'; reflexivity.
  - pose proof (typing_LUB R). pose proof (typing_SUPK R). pose proof (typing_KZERO R).
    pose proof (typing_ADD R).
    unfold STEPMF, LUBi, SUPKi, COMP, ADDR, Kt. fvb_tac.
Qed.

#[export] Hint Resolve typing_STEPMF : closed.

Definition MULE (R:ty) : term :=
  Lam (KC R) [] (Lam TO [KC R] (roapp (KC R) (var 0) (KZERO R) (app (KC R) (STEPMF R) (var 1)))).

Lemma typing_MULE R : typing [] (MULE R) (TAr (KC R) (TAr TO (KC R))).
Proof.
  apply typing_of_wt.
  - apply wt_Lam, wt_Lam, wt_roapp; [ apply wt_var'; reflexivity | apply typing_wt, typing_KZERO | ].
    econstructor; [ apply typing_wt, typing_STEPMF | apply wt_var'; reflexivity ].
  - pose proof (typing_KZERO R). pose proof (typing_STEPMF R). unfold MULE. fvb_tac.
Qed.

#[export] Hint Resolve typing_MULE : closed.

Definition MULEi (R:ty) (κP t:term) : term := app TO (app (KC R) (MULE R) κP) t.

Lemma MULE_red R κP t : star (MULEi R κP t) (roapp (KC R) t (KZERO R) (app (KC R) (STEPMF R) κP)).
Proof.
  unfold MULEi, MULE at 1. eapply star_trans; [ apply beta2 | ]. rewrite tsub_roapp.
  cbn [tsub ins Nat.ltb Nat.leb Nat.eqb pred].
  rewrite (typing_closed _ _ (typing_KZERO R)), (typing_closed _ _ (typing_STEPMF R)). apply star_refl.
Qed.

Lemma rep_mule R κP P : rep R κP P -> forall t, typing [] t TO -> rep R (MULEi R κP t) (bmul P (embed (term_height t))).
Proof.
  intros HP. assert (HκP := proj1 HP).
  set (STEP := app (KC R) (STEPMF R) κP).
  assert (HSTEP : typing [] STEP (GO (KC R))) by (econstructor; [ apply typing_STEPMF | exact HκP ]).
  intros t Ht.
  eapply rep_star; [ apply MULE_red | econstructor; [ econstructor; [ apply typing_MULE | exact HκP ] | exact Ht ] | ].
  fold STEP. revert t Ht. apply O_ind.
  - intros t t' Hs Ht IH. rewrite <- (term_height_star t t' Hs Ht).
    eapply rep_star; [ apply roapp_star, Hs | apply typing_roapp; auto using typing_KZERO | exact IH ].
  - rewrite term_height_ZO.
    eapply rep_star; [ apply roapp_ZO | apply typing_roapp; auto using typing_KZERO; constructor | ].
    apply rep_empty; cbn; [ intros [[[] _]|[]] | intros [[[] _]|[]] ].
  - intros G HG IH.
    set (r := rfapp (KC R) G (KZERO R) STEP).
    assert (Hr : typing [] r (KsT R)) by (apply typing_rfapp; auto using typing_KZERO).
    set (h := fun n => term_height (app TN G (num n))).
    eapply rep_bsub with (T := bmul P (embed (ord nat h))).
    2: { apply bsub_bmul_r, bsub_embed, ord_le_of_eq, term_height_Sup, HG. }
    set (Fam := COMP TN (KC R) (KC R) (ADDR R κP) r).
    assert (HFam : typing [] Fam (KsT R)).
    { apply typing_COMP; [ | exact Hr ]. unfold ADDR, Kt.
      econstructor; [ econstructor; [ constructor | apply typing_ADD ] | econstructor; [ constructor | exact HκP ] ]. }
    eapply rep_star; [ | apply typing_roapp; auto using typing_KZERO, typing_SupT | ].
    { eapply star_trans; [ apply roapp_Sup | ]. unfold rostep, STEP, STEPMF at 1.
      eapply star_trans; [ apply beta3 | ].
      unfold LUBi, SUPKi. cbn [tsub ins Nat.ltb Nat.leb Nat.eqb pred]. rewrite tsub_COMP.
      unfold ADDR. cbn [tsub ins Nat.ltb Nat.leb Nat.eqb pred].
      rewrite (typing_closed _ _ (typing_LUB R)), (typing_closed _ _ (typing_SUPK R)),
              (typing_closed _ _ (typing_KZERO R)), (typing_closed _ _ (typing_ADD R)).
      apply star_refl. }
    cbn [bmul embed].
    apply rep_lub; [ | apply rep_empty; cbn; intros [] ].
    apply rep_sup; [ exact HFam | ]. intro n. exists n.
    assert (Hrn : typing [] (app TN r (num n)) (KC R)) by (econstructor; [ exact Hr | apply typing_num ]).
    eapply rep_star; [ | econstructor; [ exact HFam | apply typing_num ] | ].
    { eapply star_trans; [ apply COMP_red | apply ADDR_red ]. }
    apply rep_add; [ | exact HP ].
    eapply rep_star; [ apply rfapp_num | exact Hrn | apply IH ].
Qed.

(** *** [bmul P Ω] *)

Definition MULOi (R:ty) (κP:term) : term :=
  LUBi R (SUPKi R (inh (KsT R))) (NODEi R (inh (KsT R)) (Kt (TAr TO (KC R)) TN (app (KC R) (MULE R) κP))).

Lemma wt_MULOi Γ R κP : wt Γ κP (KC R) -> wt Γ (MULOi R κP) (KC R).
Proof.
  intro H. unfold MULOi, LUBi, SUPKi, NODEi.
  econstructor; [ econstructor; [ apply typing_wt, typing_LUB | ] | ].
  - econstructor; [ apply typing_wt, typing_SUPK | apply typing_wt, typing_inh ].
  - econstructor; [ econstructor; [ apply typing_wt, typing_NODE | apply typing_wt, typing_inh ] | ].
    apply wt_Kt. econstructor; [ apply typing_wt, typing_MULE | exact H ].
Qed.

Lemma rep_mulO R κP P : rep R κP P -> rep R (MULOi R κP) (bmul P bOmega).
Proof.
  intro HP. assert (HκP := proj1 HP).
  cbn [bmul bOmega bstrictSupΩ]. apply rep_lub.
  - apply rep_sup; [ apply typing_inh | intros [] ].
  - apply rep_node; [ apply typing_inh | | intros [] | ].
    + unfold Kt, KbT. econstructor; [ constructor | econstructor; [ apply typing_MULE | exact HκP ] ].
    + intros []. exists 0%nat. intros u Hu.
      eapply rep_star; [ | | apply rep_mule; eauto ].
      * apply star_app_l. unfold Kt. apply star_one, st_K.
      * econstructor; [ econstructor; [ unfold Kt; econstructor; [ constructor | ]
                                      | apply typing_num ] | exact Hu ].
        econstructor; [ apply typing_MULE | exact HκP ].
Qed.

(** ** The exponential [bexpΩ], one type level up

    Folding the code of [y] at level [KC R] with the algebra [EXPALG]
    gives the code of [bexpΩ y] at level [R]: the algebra receives the
    codes of [bexpΩ] of the children of [y], and builds the code of
    [bexpΩ y = 1 ∪ ⋃_b (bexpΩ y_b)·Ω ∪ (ξ ↦ bexpΩ y_ξ)]. *)

Definition MULOF (R:ty) : term := Lam (KC R) [] (MULOi R (var 0)).

Lemma typing_MULOF R : typing [] (MULOF R) (TAr (KC R) (KC R)).
Proof.
  apply typing_of_wt; [ apply wt_Lam, wt_MULOi, wt_var'; reflexivity | ].
  pose proof (typing_LUB R). pose proof (typing_SUPK R). pose proof (typing_NODE R).
  pose proof (typing_MULE R). pose proof (typing_inh (KsT R)).
  unfold MULOF, MULOi, LUBi, SUPKi, NODEi. fvb_tac.
Qed.

#[export] Hint Resolve typing_MULOF : closed.

Lemma MULOF_red R κ : star (app (KC R) (MULOF R) κ) (MULOi R κ).
Proof.
  eapply star_trans; [ apply beta | ]. unfold MULOi, LUBi, SUPKi, NODEi, Kt.
  cbn [tsub ins Nat.ltb Nat.leb Nat.eqb pred].
  rewrite ?(typing_closed _ _ (typing_LUB R)), ?(typing_closed _ _ (typing_SUPK R)),
    ?(typing_closed _ _ (typing_NODE R)), ?(typing_closed _ _ (typing_MULE R)),
    ?(typing_closed _ _ (typing_inh (KsT R))).
  apply star_refl.
Qed.

Definition EXPALG (R:ty) : term :=
  Lam (FamR (KC R)) []
    (LUBi R (SUCCi R (KZERO R))
       (LUBi R (SUPKi R (COMP TN (KC R) (KC R) (MULOF R) (smallF (KC R) (var 0))))
               (NODEi R (inh (KsT R)) (bigF (KC R) (var 0))))).

Lemma typing_EXPALG R : typing [] (EXPALG R) (AlgR (KC R)).
Proof.
  apply typing_of_wt.
  - apply wt_Lam. unfold LUBi, SUCCi, SUPKi, NODEi.
    econstructor; [ econstructor; [ apply typing_wt, typing_LUB | ] | ].
    + econstructor; [ econstructor; [ apply typing_wt, typing_NODE | ] | apply typing_wt, typing_inh ].
      apply wt_Kt, typing_wt, typing_KZERO.
    + econstructor; [ econstructor; [ apply typing_wt, typing_LUB | ] | ].
      * econstructor; [ apply typing_wt, typing_SUPK | ].
        apply wt_COMP; [ apply typing_wt, typing_MULOF | apply wt_pi1, wt_var'; reflexivity ].
      * econstructor; [ econstructor; [ apply typing_wt, typing_NODE | apply typing_wt, typing_inh ] | ].
        apply wt_pi2, wt_var'. reflexivity.
  - pose proof (typing_LUB R). pose proof (typing_SUPK R). pose proof (typing_NODE R).
    pose proof (typing_KZERO R). pose proof (typing_MULOF R).
    pose proof (typing_inh (KsT R)). pose proof (typing_inh (KbT R)).
    unfold EXPALG, LUBi, SUCCi, SUPKi, NODEi, COMP, smallF, bigF, pi1, pi2, Kt. fvb_tac.
Qed.

#[export] Hint Resolve typing_EXPALG : closed.

Lemma EXPALG_red R fam : star (app (FamR (KC R)) (EXPALG R) fam)
  (LUBi R (SUCCi R (KZERO R))
     (LUBi R (SUPKi R (COMP TN (KC R) (KC R) (MULOF R) (smallF (KC R) fam)))
             (NODEi R (inh (KsT R)) (bigF (KC R) fam)))).
Proof.
  eapply star_trans; [ apply beta | ]. unfold LUBi, SUCCi, SUPKi, NODEi, smallF, bigF, pi1, pi2, Kt.
  cbn [tsub ins Nat.ltb Nat.leb Nat.eqb pred]. rewrite tsub_COMP.
  cbn [tsub ins Nat.ltb Nat.leb Nat.eqb pred].
  rewrite (typing_closed _ _ (typing_LUB R)), (typing_closed _ _ (typing_SUPK R)),
    (typing_closed _ _ (typing_NODE R)), (typing_closed _ _ (typing_KZERO R)),
    (typing_closed _ _ (typing_MULOF R)), (typing_closed _ _ (typing_inh (KsT R))),
    (typing_closed _ _ (typing_inh (KbT R))).
  apply star_refl.
Qed.

Definition ρexp (R:ty) (κ:term) (T:BOrd) : Prop := rep R κ (bexpΩ T).

Lemma good_ρexp R : good (KC R) (ρexp R).
Proof.
  split.
  - intros M M' T Hs HM H. eapply rep_star; eauto.
  - intros r T T' HT H. eapply rep_bsub; [ exact H | apply bsub_bexpΩ, HT ].
Qed.

Lemma respects_EXPALG R : respects (KC R) (ρexp R) (EXPALG R).
Proof.
  intros fam T Hfam [Hs Hb]. unfold ρexp.
  assert (HS : typing [] (smallF (KC R) fam) (KsT R)) by (apply typing_smallF, Hfam).
  assert (HB : typing [] (bigF (KC R) fam) (KbT R)) by (apply typing_bigF, Hfam).
  eapply rep_star; [ apply EXPALG_red | econstructor; [ apply typing_EXPALG | exact Hfam ] | ].
  destruct T as [B g D h]. cbn [bexpΩ].
  apply rep_lub; [ apply rep_succ, rep_empty; intros [] | ].
  apply rep_lub.
  - apply rep_sup; [ apply typing_COMP; [ apply typing_MULOF | exact HS ] | ].
    intro b. destruct (Hs b) as [n Hn]. exists n.
    eapply rep_star; [ | econstructor; [ apply typing_COMP; [ apply typing_MULOF | exact HS ] | apply typing_num ] | ].
    { eapply star_trans; [ apply COMP_red | apply MULOF_red ]. }
    apply rep_mulO, Hn.
  - apply rep_node; [ apply typing_inh | exact HB | intros [] | ].
    intro d. destruct (Hb d) as [n Hn]. exists n. exact Hn.
Qed.

Definition EXPi (R:ty) (κ':term) : term :=
  app (FamR (KC R)) (EXPALG R) (app (AlgR (KC R)) κ' (EXPALG R)).

Theorem rep_exp R κ' y : rep (KC R) κ' y -> rep R (EXPi R κ') (bexpΩ y).
Proof.
  intro H. exact (rep_fold (KC R) κ' y (ρexp R) (EXPALG R) H (good_ρexp R) (typing_EXPALG R) (respects_EXPALG R)).
Qed.

(** ** The tower

    [btower m] at level [k] comes from [btower 0 = Ω + 1] at level [k + m]
    by [m] exponentials, each lowering the level by one. *)

Fixpoint lvl (k:nat) : ty :=
  match k with O => TAr TO TO | S k => KC (lvl k) end.

Fixpoint tcode (m k:nat) : term :=
  match m with
  | O => SUCCi (lvl k) (OMEGAK (lvl k))
  | S m => EXPi (lvl k) (tcode m (S k))
  end.

Theorem rep_tcode m : forall k, rep (lvl k) (tcode m k) (btower m).
Proof.
  induction m as [|m IH]; intro k; simpl.
  - apply rep_succ, rep_Omega.
  - apply rep_exp. exact (IH (S k)).
Qed.
