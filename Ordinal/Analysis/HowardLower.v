From Stdlib Require Import Arith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
Import ListNotations.

From Ordinal Require Import Defs.
From Ordinal Require Import Operators.
From Ordinal Require Import Arith.
From Ordinal Require Import Fixpoints.
From Ordinal Require Import BachmannDefs.
From Ordinal Require Import BachmannAssoc.
From Ordinal Require Import BachmannCfe.
From Ordinal Require Import BachmannNormal.
From Ordinal Require Import BachmannEnumeration.
From Ordinal Require Import Analysis.SystemTO.
From Ordinal Require Import Analysis.SystemTOModel.
From Ordinal Require Import Analysis.SystemTOTerms.
From Ordinal Require Import Analysis.HowardMeasure.
From Ordinal Require Import Analysis.HowardLowerKit.
From Ordinal Require Import Analysis.HowardLowerCFE.
From Ordinal Require Import Analysis.HowardLowerFam.
From Ordinal Require Import Analysis.HowardLowerVeblen.
From Ordinal Require Import Analysis.HowardLowerCodes.

(** * The heights of the closed terms of T_O reach the Bachmann–Howard ordinal

    Folding the code of [btower m] ([HowardLowerCodes]) with the algebra
    that applies [CFE] at each node gives a closed term [PHIT m] that
    majorizes [φ_{btower m}] ([Maj_tower]).  The Bachmann–Howard ordinal
    [φ_{ε_{Ω+1}}(0)] is the supremum of the iterates of finite
    compositions of these functions, so it is below the supremum [Hts]
    of the heights of closed terms of type [O] ([BachmannHoward_le_Hts]).
    With the upper bound of [HowardMeasure], [Hts ≈ BachmannHoward].

    This is Howard's Theorem 4.4 ("A system of abstract constructive
    ordinals", JSL 37, 1972) for T_O.  Howard proves the lower half
    indirectly: transfinite induction up to any ordinal below the
    Bachmann–Howard ordinal is provable in Heyting arithmetic with the
    accessibility predicate (by Gerber's well-ordering proof), and the
    functional interpretation turns such proofs into closed terms of
    large size (his Theorems 4.1 and 4.3).  Here the terms are built
    directly.  Howard measures a tree by its size, with minimal objects of
    size 1, which is [1 + height]; the suprema agree since the
    Bachmann–Howard ordinal is a limit.  Howard writes the ordinal as
    Bachmann's [φ_c(1)], [c = ε_{Ω+1}], in Bachmann's numbering; here it
    is [bphi powOmega bεΩ1 0] ([BachmannHoward], certified against
    Bachmann's definition in [BachmannAgree]).  The two notations are
    identified by the standard calibration, not by a proof in this
    development. *)

Open Scope ord_scope.

Definition R0 : ty := TAr TO TO.

(** ** The evaluation algebra *)

(** [n u ↦ B n u 0]: the diagonals of the big family. *)
Definition DIAGS (fam:term) : term :=
  Lam TN [FamR R0] (Lam TO [TN; FamR R0]
    (app TO (app TO (app TN (bigF R0 (var 2)) (var 1)) (var 0)) ZOc)).

Definition ALG0 : term :=
  Lam (FamR R0) [] (app FT CFEW (UNION2 R0 (smallF R0 (var 0)) (DIAGS (var 0)))).

Lemma wt_DIAGS : wt (ctx [FamR R0]) (DIAGS (var 0)) FT.
Proof.
  apply wt_Lam, wt_Lam. econstructor; [ | constructor ].
  econstructor; [ econstructor; [ apply wt_pi2 | ] | ]; apply wt_var'; reflexivity.
Qed.

Lemma typing_ALG0 : typing [] ALG0 (AlgR R0).
Proof.
  apply typing_of_wt.
  - apply wt_Lam. econstructor; [ apply typing_wt, typing_CFEW | ].
    apply wt_UNION2; [ apply wt_pi1, wt_var'; reflexivity | apply wt_DIAGS ].
  - pose proof typing_CFEW. unfold ALG0. apply fvb_Lam. split; [ fvb_tac | ].
    apply fvb_UNION2; [ unfold smallF, pi1; simpl; lia | ].
    unfold DIAGS, bigF, pi2. fvb_tac.
Qed.

Definition DIAGSi (fam:term) : term := tsub (ins 0 fam var) (DIAGS (var 0)).

Lemma typing_DIAGSi fam : typing [] fam (FamR R0) -> typing [] (DIAGSi fam) FT.
Proof.
  intro H. apply (typing_inst [FamR R0]); [ apply wt_DIAGS | unfold DIAGS, bigF, pi2; fvb_tac | ].
  intros [|i] Hi; [ exact H | simpl in Hi; lia ].
Qed.

Lemma ALG0_red fam : star (app (FamR R0) ALG0 fam)
  (app FT CFEW (UNION2 R0 (smallF R0 fam) (DIAGSi fam))).
Proof.
  eapply star_trans; [ apply beta | ]. unfold UNION2, smallF, pi1, DIAGSi.
  cbn [tsub ins Nat.ltb Nat.leb Nat.eqb pred].
  rewrite (typing_closed _ _ typing_CFEW), (typing_closed _ _ (typing_UNION R0)),
    (typing_closed _ _ (typing_TWOF R0)).
  apply star_refl.
Qed.

Lemma DIAGSi_red fam n u : star (app TO (app TN (DIAGSi fam) (num n)) u)
  (app TO (app TO (app TN (bigF R0 fam) (num n)) u) ZOc).
Proof.
  unfold DIAGSi, DIAGS. eapply star_trans; [ apply star_app_l, star_Lam | ].
  eapply star_trans; [ apply star_Lam | ]. apply star_refl.
Qed.

(** The base relation: [r] majorizes [φ_{T'}] for every [T' ⊑ T] with
    monotone families. *)
Definition ρ0 (r:term) (T:BOrd) : Prop :=
  forall T', bsub T' T -> bfam T' -> Maj r (bphi powOmega T').

Lemma good_ρ0 : good R0 ρ0.
Proof.
  split.
  - intros M M' T Hs HM H T' HT HT'. eapply Maj_star; eauto.
  - intros r T T' HT H T'' H1 H2. apply H; [ eapply bsub_trans; eauto | exact H2 ].
Qed.

Lemma respects_ALG0 : respects R0 ρ0 ALG0.
Proof.
  intros fam T Hfam [Hs Hb] T' HT' Hf'.
  assert (HS : typing [] (smallF R0 fam) (TAr TN R0)) by (apply typing_smallF, Hfam).
  assert (HD : typing [] (DIAGSi fam) FT) by (apply typing_DIAGSi, Hfam).
  eapply Maj_star; [ apply ALG0_red | econstructor; [ apply typing_ALG0 | exact Hfam ] | ].
  rewrite bphi_unfold.
  destruct T' as [A g C h]. destruct Hf' as [Hg [Hh Hmono]].
  apply Maj_CFE; auto using typing_EXPW, Maj_EXPW, powOmega_monotone'.
  - apply typing_UNION2; auto.
  - intros [a|c] x y Hxy; simpl.
    + apply (proj1 (bphi_mono_index powOmega powOmega_monotone (g a) (Hg a))), Hxy.
    + apply (proj2 (bphi_mono_index powOmega powOmega_monotone (h c y) (Hh c y))). apply Hmono, Hxy.
  - intros [a|c]; simpl.
    + destruct (bsub_small _ _ HT' a) as [a' Ha']. destruct (Hs a') as [n Hn].
      destruct (UNION2_hit1 R0 (smallF R0 fam) (DIAGSi fam) n HS HD) as [m Hm].
      exists m. eapply Maj_star; [ exact Hm | econstructor; [ apply typing_UNION2; auto | apply typing_num ] | ].
      apply Hn; [ exact Ha' | apply Hg ].
    + destruct (bsub_big _ _ HT' c) as [d Hd]. destruct (Hb d) as [n Hn].
      destruct (UNION2_hit2 R0 (smallF R0 fam) (DIAGSi fam) n HS HD) as [m Hm].
      exists m. eapply Maj_star; [ exact Hm | econstructor; [ apply typing_UNION2; auto | apply typing_num ] | ].
      split; [ econstructor; [ exact HD | apply typing_num ] | ]. intros u Hu.
      rewrite <- (term_height_star _ _ (DIAGSi_red fam n u))
        by (econstructor; [ econstructor; [ exact HD | apply typing_num ] | exact Hu ]).
      rewrite <- term_height_ZO.
      apply Maj_app; [ | constructor ].
      apply (Hn u Hu); [ apply Hd | apply Hh ].
Qed.

(** ** Each level of the tower *)

Definition PHIT (m:nat) : term := app (FamR R0) ALG0 (app (AlgR R0) (tcode m 0) ALG0).

Theorem Maj_tower m : Maj (PHIT m) (bphi powOmega (btower m)).
Proof.
  apply (rep_fold R0 (tcode m 0) (btower m) ρ0 ALG0 (rep_tcode m 0) good_ρ0 typing_ALG0 respects_ALG0).
  - apply bsub_refl.
  - apply bfam_btower.
Qed.

(** ** The Bachmann–Howard ordinal *)

Lemma Maj_COMP Φ1 Φ2 G1 G2 : Maj Φ1 G1 -> Maj Φ2 G2 -> monotone G1 ->
  Maj (COMP TO TO TO Φ1 Φ2) (fun x => G1 (G2 x)).
Proof.
  intros [H1 M1] [H2 M2] Hm. split; [ apply typing_COMP; auto | ]. intros u Hu.
  rewrite <- (term_height_star _ _ (COMP_red TO TO TO Φ1 Φ2 u TO))
    by (econstructor; [ apply typing_COMP; auto | exact Hu ]).
  eapply ord_le_trans; [ apply Hm, M2, Hu | ]. apply M1. econstructor; eauto.
Qed.

Definition comp_fam (i:nat + False) : term :=
  match i with inl n => PHIT n | inr f => match f with end end.

Lemma Maj_comp_fam i : Maj (comp_fam i) (bphi_fam powOmega btower (False_rect (Ord -> BOrd)) i).
Proof. destruct i as [n|[]]. apply Maj_tower. Qed.

Fixpoint comps_term (L:list (nat + False)) : term :=
  match L with
  | [] => EXPW
  | i :: L => COMP TO TO TO (comp_fam i) (comps_term L)
  end.

Definition Fbho : nat + False -> Ord -> Ord := bphi_fam powOmega btower (False_rect (Ord -> BOrd)).

Lemma Fbho_mono i : monotone (Fbho i).
Proof.
  destruct i as [n|[]]. intros x y H.
  apply (proj1 (bphi_mono_index powOmega powOmega_monotone (btower n) (bfam_btower n))), H.
Qed.

Lemma Maj_comps L : Maj (comps_term L) (comps powOmega (nat + False) Fbho L).
Proof.
  induction L as [|i L IH]; simpl; [ apply Maj_EXPW | ].
  apply Maj_COMP; [ apply Maj_comp_fam | exact IH | apply Fbho_mono ].
Qed.

Lemma Maj_c1 p : Maj (COMP TO TO TO (comp_fam (fst p)) (comps_term (snd p))) (c1 powOmega (nat + False) Fbho p).
Proof.
  unfold c1. apply (Maj_COMP _ _ (Fbho (fst p)) (comps powOmega (nat + False) Fbho (snd p)));
    [ apply Maj_comp_fam | apply Maj_comps | apply Fbho_mono ].
Qed.

Theorem BachmannHoward_le_Hts : BachmannHoward ≤ Hts.
Proof.
  unfold BachmannHoward. rewrite bphi_unfold.
  change (cfe powOmega (nat + False) Fbho zeroOrd ≤ Hts).
  rewrite cfe_unroll. apply sup_least. intros [p|].
  - simpl. unfold fixOrd. apply sup_least. intro k.
    set (C := COMP TO TO TO (comp_fam (fst p)) (comps_term (snd p))).
    assert (HC : Maj C (c1 powOmega (nat + False) Fbho p)) by apply Maj_c1.
    assert (Hm : monotone (c1 powOmega (nat + False) Fbho p)).
    { intros x y H. apply c1_monotone_gen; auto using powOmega_monotone.
      intros i. apply Fbho_mono. }
    apply ord_lt_le. eapply ord_le_lt_trans; [ | apply (term_height_lt_Hts (iterN TO (num k) C ZOc)) ].
    + eapply ord_le_trans; [ | apply iterN_ge; [ exact HC | exact Hm | constructor ] ].
      apply iter_mono; [ exact Hm | ]. apply strict_sup_least. intros [].
    + apply typing_iterN; [ apply typing_num | apply HC | constructor ].
  - simpl. apply ord_lt_le.
    eapply ord_le_lt_trans; [ | apply (term_height_lt_Hts (app TO EXPW ZOc)) ].
    + rewrite <- term_height_ZO. apply Maj_app; [ apply Maj_EXPW | constructor ].
    + econstructor; [ apply typing_EXPW | constructor ].
Qed.

(** The supremum of the heights of the closed terms of type [O] is the
    Bachmann–Howard ordinal. *)
Theorem Hts_BachmannHoward : Hts ≈ BachmannHoward.
Proof. split; [ apply Hts_le_BHO | apply BachmannHoward_le_Hts ]. Qed.

(** Every ordinal below the Bachmann–Howard ordinal is bounded by the
    height of some closed term of type [O]. *)
Corollary height_cofinal α : α < BachmannHoward ->
  exists M, typing [] M TO /\ α ≤ term_height M.
Proof.
  intro H. assert (H' : α < Hts) by (eapply ord_lt_le_trans; [ exact H | apply BachmannHoward_le_Hts ]).
  unfold Hts in H'. rewrite ord_lt_unfold in H'. destruct H' as [[M HM] HMα].
  exists M. split; [ exact HM | exact HMα ].
Qed.
