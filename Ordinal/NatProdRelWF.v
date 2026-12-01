From Stdlib Require Import List.
From Stdlib Require Import Relations.
From Stdlib Require Import Wellfounded.
Import ListNotations.

(** * The cone-deletion game on two well-founded relations

  Given well-founded relations [R] on [A] and [S] on [B], we define the
  game relation [gstep] and its restriction [gstepP] to positions
  reachable from the root, and prove both well-founded.  This file
  deliberately imports nothing from the ordinal development: the
  definitions and the well-foundedness proof use only [R] and [S].
  NatProdRel.v computes the order type, which is the natural product.

  A side of a rectangle is a list [[a1;..;an]] of upper bounds, read as
  "below each [ai]".  A move picks a predecessor of each bound and one
  arbitrary further element; the cone above the chosen point is deleted
  by appending its lists to the sides, which only adds constraints.

  ** Proof outline

  - [slt]: [l' ≺ l] when [l'] contains the landing point of a move from
    [l].  It is well-founded ([slt_wf]): if [a ∈ l] and [l' ≺ l] then
    [l'] contains an [R]-predecessor of [a], so induction on [Acc R a]
    suffices.
  - [incl l l'] (more constraints in [l']) is the non-strict order;
    moves project along it ([smv_project]), so [≺] absorbs it on both
    sides.
  - [rlt]: one side strictly smaller, the other no larger.  Well-founded
    by nested induction ([rlt_wf]).
  - [rsplit]: replace one rectangle by two [rlt]-smaller ones, in
    place.  Well-founded without any multiset machinery
    ([rsplit_wf]), because a step on [D1 ++ D2] is a step on one side.
  - [gstep_sim]: [Acc gstep] is inherited by dominated regions.
  - [gstep_wf]: a move from [D] is dominated by the [rsplit]-smaller
    region that splits only the rectangle containing the point. *)

Definition rregion (A B:Type) := list (list A * list B).

(** ** Sides *)

(** Moves on a side: a predecessor for each bound, and an arbitrary
    element for the final top. *)
Fixpoint smv {X:Type} (Rx:X->X->Prop) (l:list X) : Type :=
  match l with
  | [] => X
  | a::l' => {c:X | Rx c a} * smv Rx l'
  end.

(** The point a side move lands on. *)
Fixpoint spt {X:Type} (Rx:X->X->Prop) (l:list X) : smv Rx l -> list X :=
  match l as l return smv Rx l -> list X with
  | [] => fun u => [u]
  | a::l' => fun cm => proj1_sig (fst cm) :: spt Rx l' (snd cm)
  end.

Section sides.
  Context {X:Type} (Rx:X->X->Prop).

  (** [slt l' l]: [l'] is at least as constrained as some move from [l]. *)
  Definition slt (l' l:list X) : Prop := exists i:smv Rx l, incl (spt Rx l i) l'.

  Lemma spt_pred l (i:smv Rx l) a : In a l -> exists c, Rx c a /\ In c (spt Rx l i).
  Proof.
    induction l as [|b l IH]; simpl; [intros []|].
    destruct i as [[c Hc] i]. intros [<-|Ha]; simpl.
    - exists c. auto.
    - destruct (IH i Ha) as [c' [Hc' Hin]]. exists c'. auto.
  Qed.

  Lemma spt_nonempty l (i:smv Rx l) : exists u, In u (spt Rx l i).
  Proof.
    destruct l as [|b l]; simpl.
    - exists i. auto.
    - destruct i as [[c Hc] i]. exists c. simpl. auto.
  Qed.

  (** A move from a more constrained side projects to a move from a less
      constrained one, landing on fewer constraints. *)
  Lemma smv_project l l' (i:smv Rx l') :
    incl l l' -> exists j:smv Rx l, incl (spt Rx l j) (spt Rx l' i).
  Proof.
    induction l as [|a l IH]; intro Hl.
    - destruct (spt_nonempty l' i) as [u Hu].
      exists u. simpl. intros x [<-|[]]. auto.
    - destruct (spt_pred l' i a (Hl a (or_introl eq_refl))) as [c [Hc Hin]].
      destruct IH as [j Hj].
      { intros x Hx. apply Hl. right. auto. }
      exists (exist _ c Hc, j). simpl.
      intros x [<-|Hx]; auto.
  Qed.

  Lemma slt_incl_l l'' l' l : incl l' l'' -> slt l' l -> slt l'' l.
  Proof.
    intros H [i Hi]. exists i. eapply incl_tran; eauto.
  Qed.

  Lemma slt_incl_r l' l0 l : incl l l0 -> slt l' l0 -> slt l' l.
  Proof.
    intros H [i Hi]. destruct (smv_project l l0 i H) as [j Hj].
    exists j. eapply incl_tran; eauto.
  Qed.

  Hypothesis Hx : well_founded Rx.

  Lemma slt_Acc_from a : Acc Rx a -> forall l, In a l -> Acc slt l.
  Proof.
    induction 1 as [a _ IH]. intros l Hl. constructor. intros l' [i Hi].
    destruct (spt_pred l i a Hl) as [c [Hc Hin]].
    apply (IH c Hc). apply Hi. auto.
  Qed.

  Theorem slt_wf : well_founded slt.
  Proof.
    intros [|a l].
    - constructor. intros l' [u Hu]. simpl in Hu.
      apply (slt_Acc_from u (Hx u)). apply Hu. left. auto.
    - apply (slt_Acc_from a (Hx a)). left. auto.
  Qed.
End sides.

(** ** The game *)

Section game.
  Context {A B:Type} (R:A->A->Prop) (S:B->B->Prop).

  Fixpoint rmv (D:rregion A B) : Type :=
    match D with
    | [] => False
    | (l,m)::D' => (smv R l * smv S m) + rmv D'
    end.

  Fixpoint rmvpt (D:rregion A B) : rmv D -> list A * list B :=
    match D as D return rmv D -> list A * list B with
    | [] => fun m => False_rect _ m
    | (l,m)::D' => fun x =>
        match x with
        | inl (i,j) => (spt R l i, spt S m j)
        | inr x' => rmvpt D' x'
        end
    end.

  (** Delete the cone above a point; each rectangle splits in two. *)
  Definition rcut (p:list A * list B) (D:rregion A B) : rregion A B :=
    flat_map (fun r => [ (fst r ++ fst p, snd r) ; (fst r, snd r ++ snd p) ]) D.

  (** The game relation: one move. *)
  Definition gstep (D' D:rregion A B) : Prop :=
    exists m:rmv D, D' = rcut (rmvpt D m) D.

  Definition groot : rregion A B := [([],[])].

  (** Positions reached by at least one move from the root. *)
  Definition posn (D:rregion A B) : Prop := clos_trans _ gstep D groot.

  Definition gstepP (x y:{D | posn D}) : Prop := gstep (proj1_sig x) (proj1_sig y).

  (** ** Moves and rectangles *)

  Lemma rmv_elim D (m:rmv D) : exists L1 L2 l k (i:smv R l) (j:smv S k),
      D = L1 ++ (l,k) :: L2 /\ rmvpt D m = (spt R l i, spt S k j).
  Proof.
    induction D as [|[l k] D IH]; simpl in m; [destruct m|].
    destruct m as [[i j]|m].
    - exists [], D, l, k, i, j. split; reflexivity.
    - destruct (IH m) as (L1 & L2 & l0 & k0 & i & j & HD & Hp).
      exists ((l,k)::L1), L2, l0, k0, i, j. split.
      + rewrite HD. reflexivity.
      + exact Hp.
  Qed.

  Lemma rmv_intro D r : In r D -> forall (i:smv R (fst r)) (j:smv S (snd r)),
      exists m:rmv D, rmvpt D m = (spt R (fst r) i, spt S (snd r) j).
  Proof.
    induction D as [|[l k] D IH]; simpl; [intros []|].
    intros [<-|Hr] i j.
    - exists (inl (i,j)). reflexivity.
    - destruct (IH Hr i j) as [m Hm]. exists (inr m). exact Hm.
  Qed.

  (** ** Rectangle orders *)

  (** [rdom r' r]: [r'] is contained in [r]. *)
  Definition rdom (r' r:list A * list B) : Prop :=
    incl (fst r) (fst r') /\ incl (snd r) (snd r').

  Definition rlt (r' r:list A * list B) : Prop :=
    (slt R (fst r') (fst r) /\ incl (snd r) (snd r')) \/
    (incl (fst r) (fst r') /\ slt S (snd r') (snd r)).

  Lemma rlt_Acc : forall l, Acc (slt R) l -> forall m, Acc (slt S) m ->
    forall r, rdom r (l,m) -> Acc rlt r.
  Proof.
    intros l Hl. induction Hl as [l _ IHl]. intros m Hm.
    induction Hm as [m Hm IHm]. intros [l0 m0] [H1 H2]. simpl in H1, H2.
    constructor. intros [l' m'] [[Ha Hb]|[Ha Hb]]; simpl in Ha, Hb.
    - apply (IHl l' (slt_incl_r R l' l0 l H1 Ha) m (Acc_intro _ Hm)).
      split; simpl; [apply incl_refl|eapply incl_tran; eauto].
    - apply (IHm m' (slt_incl_r S m' m0 m H2 Hb)).
      split; simpl; [eapply incl_tran; eauto|apply incl_refl].
  Qed.

  Hypothesis HR : well_founded R.
  Hypothesis HS : well_founded S.

  Theorem rlt_wf : well_founded rlt.
  Proof.
    intros [l m]. apply (rlt_Acc l (slt_wf R HR l) m (slt_wf S HS m)).
    split; apply incl_refl.
  Qed.

  (** ** Splitting one rectangle *)

  Inductive rsplit : rregion A B -> rregion A B -> Prop :=
  | rsplit_intro L1 L2 r r1 r2 :
      rlt r1 r -> rlt r2 r -> rsplit (L1 ++ r1 :: r2 :: L2) (L1 ++ r :: L2).

  Lemma rsplit_app_inv E D1 D2 : rsplit E (D1 ++ D2) ->
    (exists E1, rsplit E1 D1 /\ E = E1 ++ D2) \/
    (exists E2, rsplit E2 D2 /\ E = D1 ++ E2).
  Proof.
    remember (D1 ++ D2) as D eqn:HD. destruct 1 as [L1 L2 r r1 r2 H1 H2].
    destruct (app_eq_app _ _ _ _ HD) as [l [[HL1 HD2]|[HD1 Hl]]].
    - right. exists (l ++ r1 :: r2 :: L2). split.
      + rewrite HD2. constructor; auto.
      + rewrite HL1. rewrite <- app_assoc. reflexivity.
    - destruct l as [|x l]; simpl in Hl.
      + right. exists ([] ++ r1 :: r2 :: L2). split.
        * rewrite <- Hl. apply (rsplit_intro [] L2 r r1 r2); auto.
        * rewrite HD1, app_nil_r. reflexivity.
      + injection Hl as -> HL2. left.
        exists (L1 ++ r1 :: r2 :: l). split.
        * rewrite HD1. constructor; auto.
        * rewrite HL2, <- app_assoc. reflexivity.
  Qed.

  Lemma rsplit_app : forall D1, Acc rsplit D1 -> forall D2, Acc rsplit D2 ->
    Acc rsplit (D1 ++ D2).
  Proof.
    intros D1 HD1. induction HD1 as [D1 _ IH1]. intros D2 HD2.
    induction HD2 as [D2 HD2 IH2]. constructor. intros E HE.
    destruct (rsplit_app_inv E D1 D2 HE) as [[E1 [HE1 ->]]|[E2 [HE2 ->]]].
    - apply IH1; auto. constructor. auto.
    - apply IH2; auto.
  Qed.

  Lemma rsplit_single r : Acc rlt r -> Acc rsplit [r].
  Proof.
    induction 1 as [r _ IH]. constructor. intros E HE.
    remember [r] as D eqn:HD. destruct HE as [L1 L2 r0 r1 r2 H1 H2].
    destruct L1 as [|x L1]; simpl in HD.
    - injection HD as -> ->.
      apply (rsplit_app [r1] (IH r1 H1) [r2] (IH r2 H2)).
    - injection HD as _ HD. destruct L1; discriminate.
  Qed.

  Theorem rsplit_wf : well_founded rsplit.
  Proof.
    intro D. induction D as [|r D IH].
    - constructor. intros E HE. remember [] as D eqn:HD.
      destruct HE as [L1 L2 r0 r1 r2 _ _]. destruct L1; discriminate.
    - apply (rsplit_app [r] (rsplit_single r (rlt_wf r)) D IH).
  Qed.

  (** ** Domination and simulation *)

  Definition gdom (E D:rregion A B) : Prop :=
    forall e, In e E -> exists d, In d D /\ rdom e d.

  Lemma rcut_dom p q E D :
    incl (fst q) (fst p) -> incl (snd q) (snd p) -> gdom E D ->
    gdom (rcut p E) (rcut q D).
  Proof.
    intros Hq1 Hq2 HED e He.
    unfold rcut in He. apply in_flat_map in He. destruct He as [e0 [He0 He]].
    destruct (HED e0 He0) as [d0 [Hd0 [H1 H2]]].
    destruct He as [<-|[<-|[]]].
    - exists (fst d0 ++ fst q, snd d0). split.
      + apply in_flat_map. exists d0. simpl. auto.
      + split; simpl; [apply incl_app_app|]; auto.
    - exists (fst d0, snd d0 ++ snd q). split.
      + apply in_flat_map. exists d0. simpl. auto.
      + split; simpl; [|apply incl_app_app]; auto.
  Qed.

  (** A move from a dominated region is simulated by a move from the
      dominating one. *)
  Lemma gstep_sim : forall D, Acc gstep D -> forall E, gdom E D -> Acc gstep E.
  Proof.
    induction 1 as [D _ IH]. intros E HE. constructor. intros E' [m ->].
    destruct (rmv_elim E m) as (L1 & L2 & l & k & i & j & HEq & Hp).
    rewrite Hp.
    assert (Hin : In (l,k) E) by (rewrite HEq; apply in_or_app; simpl; auto).
    destruct (HE _ Hin) as [[dl dk] [Hd [H1 H2]]]. simpl in H1, H2.
    destruct (smv_project R dl l i H1) as [i' Hi'].
    destruct (smv_project S dk k j H2) as [j' Hj'].
    destruct (rmv_intro D (dl,dk) Hd i' j') as [m' Hm'].
    apply (IH (rcut (rmvpt D m') D)).
    - exists m'. reflexivity.
    - rewrite Hm'. apply rcut_dom; auto.
  Qed.

  (** ** Well-foundedness *)

  Lemma rdom_refl r : rdom r r.
  Proof. split; apply incl_refl. Qed.

  Lemma rcut_piece_dom p r e :
    In e [ (fst r ++ fst p, snd r) ; (fst r, snd r ++ snd p) ] -> rdom e r.
  Proof.
    intros [<-|[<-|[]]]; split; simpl;
      first [ apply incl_appl; apply incl_refl | apply incl_refl ].
  Qed.

  Theorem gstep_wf : well_founded gstep.
  Proof.
    intro D. induction D as [D IH] using (well_founded_ind rsplit_wf).
    constructor. intros E [m ->].
    destruct (rmv_elim D m) as (L1 & L2 & l & k & i & j & HD & Hp).
    rewrite Hp.
    apply (gstep_sim (L1 ++ (l ++ spt R l i, k) :: (l, k ++ spt S k j) :: L2)).
    - apply IH. rewrite HD. constructor.
      + left. split; simpl; [exists i; apply incl_appr, incl_refl|apply incl_refl].
      + right. split; simpl; [apply incl_refl|exists j; apply incl_appr, incl_refl].
    - intros e He. unfold rcut in He. apply in_flat_map in He.
      destruct He as [e0 [He0 He]]. rewrite HD in He0.
      apply in_app_or in He0. destruct He0 as [He0|[<-|He0]].
      + exists e0. split; [apply in_or_app; auto|eapply rcut_piece_dom; eauto].
      + exists e. split; [|apply rdom_refl].
        apply in_or_app. right. simpl in He |- *.
        destruct He as [<-|[<-|[]]]; auto.
      + exists e0. split; [apply in_or_app; simpl; auto|eapply rcut_piece_dom; eauto].
  Qed.

  Theorem gstepP_wf : well_founded gstepP.
  Proof.
    unfold gstepP. apply (wf_inverse_image _ _ gstep (@proj1_sig _ posn)).
    apply gstep_wf.
  Qed.
End game.
