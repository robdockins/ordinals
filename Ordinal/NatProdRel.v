From Stdlib Require Import List.
From Stdlib Require Import Relations.
From Stdlib Require Import Wellfounded.
Import ListNotations.

Unset Printing Records.

From Ordinal Require Import NatProdRelWF.
From Ordinal Require Import Defs Operators NaturalArith NaturalProduct WellFounded.
Open Scope ord_scope.

(** * The natural product of two well-founded relations

  Given well-founded relations [R] on [A] and [S] on [B], the
  well-founded relation [gstepP] of NatProdRelWF.v has order type the
  natural product [wf_order_type R ⊗ wf_order_type S] ([game_is_nmul]).  The relation
  and its well-foundedness proof live in NatProdRelWF.v, which uses no
  ordinals; this file only computes its order type.

  We read a side [[a1;..;an]] as the formal meet
  [wf a1 ⊓ .. ⊓ wf an ⊓ top], with [top = wf_order_type R].  We cannot decide
  which bound is least, so the meet stays formal, just as [cut] keeps
  glbs formal.  Under this reading the moves of the relational game
  are exactly the moves of the ordinal game of NaturalProduct.v.

  Everything here is constructive. *)

Section relational_game.
  Context {A B:Type} (R:A->A->Prop) (S:B->B->Prop).
  Hypothesis HR : well_founded R.
  Hypothesis HS : well_founded S.

  Local Abbreviation rregion := (NatProdRelWF.rregion A B).
  Local Abbreviation rmv := (NatProdRelWF.rmv R S).
  Local Abbreviation rmvpt := (NatProdRelWF.rmvpt R S).
  Local Abbreviation gstep := (NatProdRelWF.gstep R S).
  Local Abbreviation groot := (@NatProdRelWF.groot A B).
  Local Abbreviation posn := (NatProdRelWF.posn R S).
  Local Abbreviation gstepP := (NatProdRelWF.gstepP R S).
  Local Abbreviation gstepP_wf := (NatProdRelWF.gstepP_wf R S HR HS).

  (** ** Interpretation as ordinals *)

  (** One bound.  Defined with an explicit index type, rather than as
      [wf_rank a], so that its children are definitionally the
      [R]-predecessors of [a]. *)
  Definition bnd {X:Type} (Rx:X->X->Prop) (Hx:well_founded Rx) (a:X) : Ord :=
    ord {c:X | Rx c a} (fun c => (wf_rank X Rx (proj1_sig c) (Hx (proj1_sig c)))).

  Definition meet {X:Type} (Rx:X->X->Prop) (Hx:well_founded Rx) (l:list X) : Ord :=
    fold_right (fun a acc => bnd Rx Hx a ⊓ acc) (wf_order_type Rx Hx) l.

  Definition denote (D:rregion) : region :=
    map (fun r => (meet R HR (fst r), meet S HS (snd r))) D.

  (** ** Formal meets *)

  Section meets.
    Context {X:Type} (Rx:X->X->Prop) (Hx:well_founded Rx).

    Lemma bnd_eq a : bnd Rx Hx a ≈ (wf_rank X Rx a (Hx a)).
    Proof.
      unfold bnd. destruct (Hx a) as [H] eqn:E. simpl.
      split; rewrite ord_le_unfold; intros [c Hc]; simpl;
        rewrite ord_lt_unfold; exists (exist _ c Hc); simpl;
        apply wf_rank_Acc_irrelevant.
    Qed.

    Lemma bnd_lt_top a : bnd Rx Hx a < wf_order_type Rx Hx.
    Proof.
      rewrite bnd_eq. unfold wf_order_type. apply (strict_sup_lt _ (fun a => wf_rank X Rx a (Hx a))).
    Qed.

    Lemma meet_le_top l : meet Rx Hx l ≤ wf_order_type Rx Hx.
    Proof.
      destruct l as [|a l]; simpl.
      - reflexivity.
      - rewrite glb_le1. apply ord_lt_le. apply bnd_lt_top.
    Qed.

    Lemma glb_top_l y : y ≤ wf_order_type Rx Hx -> wf_order_type Rx Hx ⊓ y ≈ y.
    Proof.
      intro H. split.
      - apply glb_le2.
      - apply glb_greatest; auto. reflexivity.
    Qed.

    Lemma glb_assoc x y z : (x ⊓ y) ⊓ z ≈ x ⊓ (y ⊓ z).
    Proof.
      split; repeat apply glb_greatest.
      - rewrite glb_le1. apply glb_le1.
      - rewrite glb_le1. apply glb_le2.
      - apply glb_le2.
      - apply glb_le1.
      - rewrite glb_le2. apply glb_le1.
      - rewrite glb_le2. apply glb_le2.
    Qed.

    Lemma meet_app l l' : meet Rx Hx (l ++ l') ≈ meet Rx Hx l ⊓ meet Rx Hx l'.
    Proof.
      induction l as [|a l IH]; simpl.
      - symmetry. apply glb_top_l. apply meet_le_top.
      - rewrite IH. symmetry. apply glb_assoc.
    Qed.

    (** The children of a meet are exactly the side moves. *)
    Lemma meet_child_intro l (u:smv Rx l) :
      exists i:ordCarrier (meet Rx Hx l), ordSize (meet Rx Hx l) i ≈ meet Rx Hx (spt Rx l u).
    Proof.
      induction l as [|a l IH]; simpl in *.
      - exists u. simpl. symmetry.
        rewrite bnd_eq. split.
        + apply glb_le1.
        + apply glb_greatest; [reflexivity|].
          apply ord_lt_le. apply (strict_sup_lt _ (fun a => wf_rank X Rx a (Hx a))).
      - destruct u as [c u]. destruct (IH u) as [j Hj].
        revert j Hj. generalize (meet Rx Hx l) as y. intros [Y g] j Hj.
        rewrite glb_unfold. exists (c, j). simpl in *. rewrite Hj. rewrite bnd_eq. reflexivity.
    Qed.

    Lemma meet_child_elim l (i:ordCarrier (meet Rx Hx l)) :
      exists u:smv Rx l, ordSize (meet Rx Hx l) i ≈ meet Rx Hx (spt Rx l u).
    Proof.
      induction l as [|a l IH]; simpl in *.
      - exists i. simpl.
        rewrite bnd_eq. split.
        + apply glb_greatest; [reflexivity|].
          apply ord_lt_le. apply (strict_sup_lt _ (fun a => wf_rank X Rx a (Hx a))).
        + apply glb_le1.
      - revert i IH. generalize (meet Rx Hx l) as y. intros [Y g] i IH. revert i. rewrite glb_unfold. intros [c j].
        destruct (IH j) as [u Hu].
        exists (c, u). simpl in *. rewrite Hu. rewrite bnd_eq. reflexivity.
    Qed.
  End meets.

  (** ** Moves correspond to moves of the ordinal game *)

  Definition req (r s:Ord*Ord) := fst r ≈ fst s /\ snd r ≈ snd s.

  Lemma rsub_req D E : Forall2 req D E -> rsub D E.
  Proof.
    intros H r Hr. right.
    induction H as [|r0 s0 D E [H1 H2] HDE IH].
    - destruct Hr.
    - destruct Hr as [Hr|Hr].
      + subst r0. exists s0. split; [left; auto|]. split; [apply H1|apply H2].
      + destruct (IH Hr) as [s [Hs Hrs]]. exists s. split; [right; auto|auto].
  Qed.

  Lemma req_sym D E : Forall2 req D E -> Forall2 req E D.
  Proof.
    induction 1 as [|r s D E [H1 H2] _ IH]; constructor; auto.
    split; symmetry; auto.
  Qed.

  Definition same_region (D E:region) := rsub D E /\ rsub E D.

  Lemma same_region_req D E : Forall2 req D E -> same_region D E.
  Proof.
    intro H. split; apply rsub_req; auto. apply req_sym; auto.
  Qed.

  Definition dpt (p:list A * list B) : Ord * Ord :=
    (meet R HR (fst p), meet S HS (snd p)).

  Lemma denote_rcut p D : Forall2 req (denote (rcut p D)) (cut (dpt p) (denote D)).
  Proof.
    induction D as [|[l m] D IH]; simpl.
    - constructor.
    - constructor; [|constructor; auto].
      + split; simpl; [apply meet_app|reflexivity].
      + split; simpl; [reflexivity|apply meet_app].
  Qed.

  Lemma denote_move_fwd D (m:rmv D) :
    exists m':mv (denote D), req (mvpt (denote D) m') (dpt (rmvpt D m)).
  Proof.
    induction D as [|[l k] D IH]; simpl in *.
    - destruct m.
    - destruct m as [[i j]|m].
      + destruct (meet_child_intro R HR l i) as [i' Hi].
        destruct (meet_child_intro S HS k j) as [j' Hj].
        exists (inl (i',j')). split; simpl; auto.
      + destruct (IH m) as [m' Hm']. exists (inr m'). auto.
  Qed.

  Lemma denote_move_bwd D (m':mv (denote D)) :
    exists m:rmv D, req (mvpt (denote D) m') (dpt (rmvpt D m)).
  Proof.
    induction D as [|[l k] D IH]; simpl in *.
    - destruct m'.
    - destruct m' as [[i' j']|m'].
      + destruct (meet_child_elim R HR l i') as [i Hi].
        destruct (meet_child_elim S HS k j') as [j Hj].
        exists (inl (i,j)). split; simpl; auto.
      + destruct (IH m') as [m Hm]. exists (inr m). auto.
  Qed.

  (** The position after a relational move and the region after the
      matching ordinal move have the same rank. *)
  Lemma rk_move_match D (m:rmv D) (m':mv (denote D)) :
    req (mvpt (denote D) m') (dpt (rmvpt D m)) ->
    rk (denote (rcut (rmvpt D m) D)) ≈ rk (cut (mvpt (denote D) m') (denote D)).
  Proof.
    intros [H1 H2].
    destruct (same_region_req _ _ (denote_rcut (rmvpt D m) D)) as [Ha Hb].
    split; apply rk_mono.
    - eapply rsub_trans; [apply Ha|].
      apply cut_mono; [split; [apply H1|apply H2]|apply rsub_refl].
    - eapply rsub_trans; [|apply Hb].
      apply cut_mono; [split; [apply H1|apply H2]|apply rsub_refl].
  Qed.

  (** ** Ranks *)

  Lemma gstep_rk D' D : gstep D' D -> rk (denote D') < rk (denote D).
  Proof.
    intros [m ->].
    destruct (denote_move_fwd D m) as [m' Hm'].
    rewrite (rk_move_match D m m' Hm').
    apply rk_move_lt.
  Qed.

  Lemma rk_lt_move D i : i < rk (denote D) ->
    exists m:rmv D, i ≤ rk (denote (rcut (rmvpt D m) D)).
  Proof.
    intro Hi. destruct (rk_lt_elim _ _ Hi) as [m' Hm'].
    destruct (denote_move_bwd D m') as [m Hm].
    exists m. rewrite (rk_move_match D m m' Hm). auto.
  Qed.

  (** Accessibility comes from the ordinal-free proof in NatProdRelWF.v. *)
  Lemma gstep_Acc D : Acc gstep D.
  Proof. apply (NatProdRelWF.gstep_wf R S HR HS). Qed.

  (** A generic rank computation: any relation [T] that is the game on
      a set of positions closed under moves has the game's ranks. *)
  Section rank_transfer.
    Context {P:Type} (T:P->P->Prop) (f:P -> rregion).
    Hypothesis Tstep : forall x y, T y x -> gstep (f y) (f x).
    Hypothesis Tmoves : forall x (m:rmv (f x)),
        exists y, T y x /\ f y = rcut (rmvpt (f x) m) (f x).

    Lemma rank_transfer : forall x (H:Acc T x), wf_rank P T x H ≈ rk (denote (f x)).
    Proof.
      intros x H. revert x H.
      fix IH 2. intros x [H]. simpl. split.
      - rewrite ord_le_unfold. intros [y Hy]. simpl.
        rewrite (IH y (H y Hy)). apply gstep_rk. apply Tstep; auto.
      - apply ord_le_intro. intros i Hi.
        destruct (rk_lt_move _ _ Hi) as [m Hm].
        destruct (Tmoves x m) as [y [Hy Hfy]].
        rewrite Hm. rewrite <- Hfy. rewrite <- (IH y (H y Hy)).
        rewrite ord_lt_unfold. exists (exist _ y Hy). simpl. reflexivity.
    Qed.
  End rank_transfer.

  Theorem game_rank_denote D :
    wf_rank rregion gstep D (gstep_Acc D) ≈ rk (denote D).
  Proof.
    apply (rank_transfer gstep (fun D => D)); auto.
    intros x m. exists (rcut (rmvpt x m) x). split; auto. exists m. auto.
  Qed.

  (** The rank of the root is the natural product. *)
  Theorem game_rank_nmul :
    wf_rank rregion gstep groot (gstep_Acc groot)
      ≈ nmulOrd (wf_order_type R HR) (wf_order_type S HS).
  Proof.
    rewrite game_rank_denote. rewrite nmul_rk. reflexivity.
  Qed.

  (** ** The relation on positions *)

  Lemma gstepP_rank x : (wf_rank _ gstepP x (gstepP_wf x)) ≈ rk (denote (proj1_sig x)).
  Proof.
    apply (rank_transfer gstepP (@proj1_sig _ posn)); auto.
    intros [D HD] m.
    exists (exist _ (rcut (rmvpt D m) D) (t_trans _ _ _ D _ (t_step _ _ _ _ (ex_intro _ m eq_refl)) HD)).
    split; auto. exists m. reflexivity.
  Qed.

  Lemma posn_rk D : posn D -> rk (denote D) < rk (denote groot).
  Proof.
    induction 1 as [x y H|x y z _ IH1 _ IH2].
    - apply gstep_rk; auto.
    - transitivity (rk (denote y)); auto.
  Qed.

  (** Main theorem: the order type of the game on [R] and [S] is the
      natural product of their order types. *)
  Theorem game_is_nmul :
    wf_order_type gstepP gstepP_wf ≈ nmulOrd (wf_order_type R HR) (wf_order_type S HS).
  Proof.
    rewrite nmul_rk. change [(wf_order_type R HR, wf_order_type S HS)] with (denote groot).
    unfold wf_order_type. split.
    - apply strict_sup_least. intro x. rewrite gstepP_rank.
      apply posn_rk. apply (proj2_sig x).
    - apply ord_le_intro. intros i Hi.
      destruct (rk_lt_move _ _ Hi) as [m Hm].
      set (x := exist posn (rcut (rmvpt groot m) groot) (t_step _ _ _ _ (ex_intro _ m eq_refl))).
      rewrite Hm. apply ord_le_lt_trans with ((wf_rank _ gstepP x (gstepP_wf x))).
      + rewrite gstepP_rank. reflexivity.
      + apply (strict_sup_lt _ (fun a => wf_rank _ gstepP a (gstepP_wf a))).
  Qed.
End relational_game.
