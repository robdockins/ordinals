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
From Ordinal Require Import BachmannFacts.
From Ordinal Require Import BachmannEnumeration.
From Ordinal Require Import Analysis.SystemTO.
From Ordinal Require Import Analysis.SystemTOModel.
From Ordinal Require Import Analysis.SystemTOTerms.
From Ordinal Require Import Analysis.HowardLowerKit.
From Ordinal Require Import Analysis.HowardLowerCFE.

(** * First checkpoint of the lower bound: Veblen's hierarchy and Γ₀

    Bachmann's φ at an index [embed α] (a countable index, no Ω-families)
    is Veblen's hierarchy.  For a closed tree [t], the term [VEB t]
    majorizes [φ_{embed (height t)}], by recursion on [t] with the
    common-fixpoint term [CFE] at each node.  The index [Ω] has one
    Ω-family, [ξ ↦ φ_{embed ξ}(0)], majorized by [u ↦ VEB u 0]; so [CFE]
    majorizes [φ_Ω], and [φ_Ω(0)] (which is Γ₀) is below the heights of
    closed terms. *)

Open Scope ord_scope.

Lemma Maj_star Φ Φ' G : star Φ Φ' -> typing [] Φ (TAr TO TO) -> Maj Φ' G -> Maj Φ G.
Proof.
  intros Hs HT [HT' HM]. split; auto. intros u Hu.
  rewrite <- (term_height_star (app TO Φ u) (app TO Φ' u)).
  - apply HM, Hu.
  - apply star_app_l, Hs.
  - econstructor; eauto.
Qed.

Lemma bphi_monotone T : bfam T -> monotone (bphi powOmega T).
Proof. intros H x y Hxy. apply (proj1 (bphi_mono_index powOmega powOmega_monotone T H)), Hxy. Qed.

Lemma powOmega_monotone' : monotone powOmega.
Proof. exact powOmega_monotone. Qed.

(** ** Veblen's hierarchy *)

Definition JUNK : term := Kt (TAr TO TO) TN EXPW.

Lemma typing_JUNK : typing [] JUNK FT.
Proof. unfold JUNK, Kt, FT. econstructor; [ constructor | apply typing_EXPW ]. Qed.

Definition CFEW : term := CFE EXPW.

Lemma typing_CFEW : typing [] CFEW (TAr FT (TAr TO TO)).
Proof. apply typing_CFE, typing_EXPW. Qed.

Definition BASEV : term := app FT CFEW JUNK.
Definition STEPV : term := Kt (TAr FT (TAr TO TO)) (TAr TN TO) CFEW.

Lemma typing_STEPV : typing [] STEPV (GO (TAr TO TO)).
Proof. unfold STEPV, Kt, GO. econstructor; [ constructor | apply typing_CFEW ]. Qed.

Lemma typing_BASEV : typing [] BASEV (TAr TO TO).
Proof. unfold BASEV. econstructor; [ apply typing_CFEW | apply typing_JUNK ]. Qed.

Definition VEBt (t:term) : term := roapp (TAr TO TO) t BASEV STEPV.

Lemma typing_VEBt t : typing [] t TO -> typing [] (VEBt t) (TAr TO TO).
Proof. intro Ht. apply typing_roapp; auto using typing_BASEV, typing_STEPV. Qed.

Theorem Maj_VEB t : typing [] t TO -> Maj (VEBt t) (bphi powOmega (embed (term_height t))).
Proof.
  revert t. apply O_ind.
  - intros t t' Hs Ht IH.
    rewrite <- (term_height_star t t' Hs Ht).
    eapply Maj_star; [ apply roapp_star, Hs | apply typing_VEBt, Ht | exact IH ].
  - rewrite term_height_ZO.
    eapply Maj_star; [ apply roapp_ZO | apply typing_VEBt; constructor | ].
    rewrite bphi_unfold.
    apply Maj_CFE; auto using typing_EXPW, typing_JUNK, Maj_EXPW, powOmega_monotone'.
    + intros [[]|[]].
    + intros [[]|[]].
  - intros G HG IH.
    set (r := rfapp (TAr TO TO) G BASEV STEPV).
    assert (Hr : typing [] r FT) by (apply typing_rfapp; auto using typing_BASEV, typing_STEPV).
    eapply Maj_star; [ | apply typing_VEBt, typing_SupT, HG | ].
    { eapply star_trans; [ apply roapp_Sup | ]. unfold rostep, STEPV, Kt.
      apply star_app_l. apply star_one, st_K. }
    (* the index, up to [bequiv] *)
    set (h := fun n => term_height (app TN G (num n))).
    assert (Hb : bequiv (embed (term_height (SupT G))) (embed (ord nat h)))
      by (apply bequiv_embed, term_height_Sup, HG).
    apply (Maj_le _ (bphi powOmega (embed (ord nat h)))).
    { intro x. destruct (bphi_bequiv powOmega powOmega_monotone _ _ x Hb (bfam_embed _) (bfam_embed _))
        as [H1 _]. exact H1. }
    rewrite bphi_unfold.
    apply Maj_CFE; auto using typing_EXPW, Maj_EXPW, powOmega_monotone'.
    + intros [n|[]]. simpl. apply bphi_monotone, bfam_embed.
    + intros [n|[]]. exists n.
      eapply Maj_star; [ apply rfapp_num | econstructor; [ exact Hr | apply typing_num ] | ].
      apply IH.
Qed.

(** ** The index Ω *)

Definition VEBF : term := Lam TO [] (VEBt (var 0)).

Lemma typing_VEBF : typing [] VEBF (TAr TO (TAr TO TO)).
Proof.
  apply typing_of_wt.
  - apply wt_Lam, wt_roapp; [ apply wt_var'; reflexivity | apply typing_wt, typing_BASEV
                            | apply typing_wt, typing_STEPV ].
  - pose proof typing_BASEV. pose proof typing_STEPV. unfold VEBF, VEBt. fvb_tac.
Qed.

(** [u ↦ VEB u 0]. *)
Definition DIAG : term := Lam TO [] (app TO (app TO VEBF (var 0)) ZOc).

Lemma typing_DIAG : typing [] DIAG (TAr TO TO).
Proof.
  apply typing_of_wt.
  - apply wt_Lam. econstructor; [ econstructor; [ apply typing_wt, typing_VEBF | ] | ];
      [ apply wt_var'; reflexivity | constructor ].
  - pose proof typing_VEBF. unfold DIAG. fvb_tac.
Qed.

Lemma Maj_DIAG : Maj DIAG (fun ξ => bphi powOmega (embed ξ) 0).
Proof.
  split; [ apply typing_DIAG | ]. intros u Hu.
  assert (Hred : star (app TO DIAG u) (app TO (VEBt u) ZOc)).
  { eapply star_trans; [ apply beta | ]. cbn [tsub ins Nat.ltb Nat.leb Nat.eqb pred].
    rewrite (typing_closed _ _ typing_VEBF).
    apply star_app_l. eapply star_trans; [ apply beta | ].
    unfold VEBt. rewrite tsub_roapp. cbn [tsub ins Nat.ltb Nat.leb Nat.eqb pred].
    rewrite (typing_closed _ _ typing_BASEV), (typing_closed _ _ typing_STEPV). apply star_refl. }
  rewrite <- (term_height_star _ _ Hred) by (econstructor; [ apply typing_DIAG | exact Hu ]).
  rewrite <- term_height_ZO. apply Maj_app; [ apply Maj_VEB, Hu | constructor ].
Qed.

Definition FAMΩ : term := Kt (TAr TO TO) TN DIAG.

Lemma typing_FAMΩ : typing [] FAMΩ FT.
Proof. unfold FAMΩ, Kt, FT. econstructor; [ constructor | apply typing_DIAG ]. Qed.

Theorem Maj_Omega : Maj (app FT CFEW FAMΩ) (bphi powOmega bOmega).
Proof.
  rewrite bphi_unfold.
  apply Maj_CFE; auto using typing_EXPW, typing_FAMΩ, Maj_EXPW, powOmega_monotone'.
  - intros [[]|[]]. simpl. intros x y Hxy.
    apply (proj2 (bphi_mono_index powOmega powOmega_monotone (embed y) (bfam_embed y))).
    apply bsub_embed, Hxy.
  - intros [[]|[]]. exists 0%nat.
    eapply Maj_star; [ | econstructor; [ apply typing_FAMΩ | apply typing_num ] | apply Maj_DIAG ].
    unfold FAMΩ, Kt. apply star_one, st_K.
Qed.

(** φ_Ω(0) is below the heights of closed terms. *)
Corollary bphi_Omega_lt_Hts : bphi powOmega bOmega 0 < Hts.
Proof.
  eapply ord_le_lt_trans; [ | apply (term_height_lt_Hts (app TO (app FT CFEW FAMΩ) ZOc)) ].
  - rewrite <- term_height_ZO. apply Maj_app; [ apply Maj_Omega | constructor ].
  - econstructor; [ econstructor; [ apply typing_CFEW | apply typing_FAMΩ ] | constructor ].
Qed.
