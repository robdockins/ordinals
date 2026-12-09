From Stdlib Require Import ClassicalFacts.

From Ordinal Require Import Defs.
From Ordinal Require Import Operators.
From Ordinal Require Import WellFounded.
From Ordinal Require Import Aczel.

Open Scope ord_scope.

(** * Plumpness: lower subsets of ordinals are representable

    Taylor's plumpness condition (Intuitionistic Sets and Ordinals, Def 4.1)
    says that if [γ ⊂ β ≺ α], where [γ] is a subset of the carrier that is
    itself an ordinal, then [γ ≺ α].  Note that [γ] need not be a member of the
    carrier a priori.

    Here the carrier is [Ord] up to [≈], the relation is [<], and subset
    inclusion is [≤].  A subset is given by a predicate [P : Ord -> Prop] that
    respects [≈].  Any plump subset is lower for [≤] (apply plumpness to the
    subset itself), so we state the result for arbitrary [≈]-invariant lower
    subsets, which is more general than needed.  The last part of this file
    formalises Taylor's recursive definition of an ordinal subset and proves that
    such subsets are lower ([th_lower]) and that every element of [Ord] is an
    ordinal in his sense ([th_below]), so [Ord] is a plump ensemble.

    The result is that every such subset of [pred β] is [pred y] for an [y ≤ β].
    This needs no excluded middle.  The difficulty is that [pred β] is a large
    type, so we cannot index a tree by its elements.  We instead enumerate all
    the ordinals [≤ γ], up to [≈], by a small type of "hereditary subsets": a
    subset of the pairs [(a, s)] of a child index and a hereditary subset of that
    child.  The Prop-valued predicates stand in for Taylor's powerset (his plump
    successor is built from the lower subsets of an ordinal).  Because the
    representatives are described by predicates rather than by chosen witnesses,
    no choice is needed. *)

(** A small type enumerating the ordinals [≤ γ] up to [≈]. *)
Fixpoint hsub (γ:Ord) : Type :=
  match γ with
  | ord A g => (sigT (fun a:A => hsub (g a))) -> Prop
  end.

(** The ordinal denoted by a hereditary subset: the tree whose children are the
    chosen pairs, each read recursively. *)
Fixpoint hev (γ:Ord) : hsub γ -> Ord :=
  match γ as γ' return hsub γ' -> Ord with
  | ord A g => fun V =>
      ord {p : sigT (fun a:A => hsub (g a)) | V p}
          (fun q => hev (g (projT1 (proj1_sig q))) (projT2 (proj1_sig q)))
  end.

(** Every hereditary subset of [γ] denotes an ordinal [≤ γ]. *)
Lemma hev_le : forall γ (V:hsub γ), hev γ V ≤ γ.
Proof.
  induction γ as [A g IH]. intro V. simpl.
  rewrite ord_le_unfold. simpl. intros [[a s] Hv]. simpl.
  apply ord_le_lt_trans with (g a); [ apply IH | apply (index_lt (ord A g)) ].
Qed.

(** Every ordinal [≤ γ] is, up to [≈], the denotation of a hereditary subset. *)
Lemma hev_surj : forall γ z, z ≤ γ -> exists V:hsub γ, z ≈ hev γ V.
Proof.
  induction γ as [A g IH]. intros z Hz. destruct z as [B h].
  rewrite ord_le_unfold in Hz. simpl in Hz.
  exists (fun p => exists b:B, h b ≈ hev (g (projT1 p)) (projT2 p)). split.
  - rewrite ord_le_unfold. simpl. intro b.
    generalize (Hz b). intro Hb. rewrite ord_lt_unfold in Hb. destruct Hb as [a Ha].
    destruct (IH a (h b) Ha) as [s Hs].
    rewrite ord_lt_unfold. simpl.
    exists (exist _ (existT _ a s) (ex_intro _ b Hs)). simpl. apply Hs.
  - rewrite ord_le_unfold. simpl. intros [[a s] [b Hb]]. simpl.
    rewrite ord_lt_unfold. simpl. exists b. apply Hb.
Qed.

Section plump_rep.
  Variable P : Ord -> Prop.
  Hypothesis P_lower : forall x y, x ≤ y -> P y -> P x.

  Lemma P_eq : forall x y, x ≈ y -> P x -> P y.
  Proof.
    intros x y [??]; apply P_lower; auto.
  Qed.

  (** The tree whose children are the members of [P] among the ordinals [≤ β]. *)
  Definition plump_rep (β:Ord) : Ord :=
    ord {s : hsub β | P (hev β s)} (fun s => hev β (proj1_sig s)).

  Lemma plump_rep_le β : (forall w, P w -> w < β) -> plump_rep β ≤ β.
  Proof.
    intro HP. unfold plump_rep. rewrite ord_le_unfold. simpl.
    intros [s Hs]. simpl. apply HP. exact Hs.
  Qed.

  (** A lower subset of [pred β] is exactly [pred] of its representative. *)
  Theorem plump_rep_spec β : (forall w, P w -> w < β) ->
    forall w, w < plump_rep β <-> P w.
  Proof.
    intros HP w. unfold plump_rep. split.
    - rewrite ord_lt_unfold. simpl. intros [[s Hs] Hw]. simpl in Hw.
      exact (P_lower _ _ Hw Hs).
    - intro Hw.
      destruct (hev_surj β w (ord_lt_le _ _ (HP w Hw))) as [V HV].
      rewrite ord_lt_unfold. simpl.
      exists (exist _ V (P_eq _ _ HV Hw)). simpl. apply HV.
  Qed.
End plump_rep.

(** Plumpness in Taylor's form, for arbitrary lower subsets:
    if [P ⊂ pred β] and [β < α] then [P = pred y] for some [y < α]. *)
Theorem plump_ordinal (P:Ord -> Prop) :
  (forall x y, x ≤ y -> P y -> P x) ->
  forall β α, (forall w, P w -> w < β) -> β < α ->
  exists y, y < α /\ forall w, w < y <-> P w.
Proof.
  intros Hlow β α HP Hβ.
  exists (plump_rep P β). split.
  - apply ord_le_lt_trans with β; [ apply plump_rep_le; exact HP | exact Hβ ].
  - apply (plump_rep_spec P Hlow); exact HP.
Qed.

(** The representative of a subset is unique up to [≈]. *)
Lemma plump_rep_unique (y y':Ord) :
  (forall w, w < y <-> w < y') -> y ≈ y'.
Proof. intro H. apply ord_eq_intro. exact H. Qed.

(** ** Relation to the transitive closure

    [hsub x] and the transitive closure type of [x] are small types defined by
    recursion on the tree [x].  A node of the transitive closure is a single path
    to a subtree, so it denotes a subtree that literally occurs in [x].  An element
    of [hsub x] is a set of pairs of a child and a hereditary subset of it, and
    denotes a pruned or guarded copy of part of [x].  For example [hsub 1] is
    [Prop], with [hev 1 φ] the truth value [{0 | φ}], whereas the transitive
    closure of [2] has only the two nodes [1] and [0].

    Every node is represented in [hsub x].  The converse, that every ordinal
    below [x] represented there is a node, is equivalent to excluded middle, by
    [tc_realizes_iff_EM].  So [hsub] is the constructive replacement for
    [tc_realizes]. *)

Lemma tc_node_hsub x k :
  exists V : hsub x, ord_transitive_closure_ord x k ≈ hev x V.
Proof.
  apply hev_surj. apply ord_lt_le.
  apply ord_lt_le_trans with (ord_transitive_closure x);
    [ apply (index_lt (ord_transitive_closure x)) | apply ord_transitive_closure_le2 ].
Qed.

Theorem hsub_realized_iff_EM :
  (forall x (V:hsub x), hev x V < x ->
     exists k, ord_transitive_closure_ord x k ≈ hev x V) <-> excluded_middle.
Proof.
  split.
  - intro H. apply tc_realizes_EM. intros x z Hz.
    destruct (hev_surj x z (ord_lt_le _ _ Hz)) as [V HV].
    destruct (H x V (ord_le_lt_trans _ _ _ (proj2 HV) Hz)) as [k Hk].
    exists k. transitivity (hev x V); [ exact Hk | symmetry; exact HV ].
  - intros EM x V Hlt. exact (tc_realizes EM x (hev x V) Hlt).
Qed.

(** * Taylor's recursive notion of ordinal

    Taylor defines a subset [U] of the carrier to be an ordinal by a recursion
    (Intuitionistic Sets and Ordinals, Def 4.1 and Prop 4.3), whose truth value is

      ϑ(U) = ⋀{ ϑ(‖b‖) ∧ ϑ(V) ⇒ V ≺ U : V ⊂ b ∈ U }  ∧  ⋀{ ϑ(‖b‖) : b ∈ U }

    where [‖b‖] is the set of predecessors of [b], [V ⊂ b] means [V ⊂ ‖b‖] and
    [V ≺ U] means [V = ‖d‖] for some [d ∈ U].  The first clause is plumpness and
    the second makes the elements ordinals.  The recursion is on the bound [b], and
    ϑ occurs both positively and negatively, so this is not an inductive
    definition.  We read subsets as [≈]-invariant predicates on [Ord], with [<] as
    the relation.  We define [Th a U] for [U] bounded by [a], by well-founded
    recursion on [a], without using functional extensionality.  We then show that
    every [‖x‖] satisfies it, i.e. [Ord] is a plump ensemble, and that every
    subset satisfying it is [≤]-lower, which closes the gap in [plump_ordinal].
    All of this is constructive. *)

Definition Sub := Ord -> Prop.
Definition sub_inv (U:Sub) : Prop := forall x y, x ≈ y -> U x -> U y.
Definition below (b:Ord) : Sub := fun e => e < b.
Definition sub_in (V:Sub) (b:Ord) : Prop := forall e, V e -> e < b.
Definition sub_el (V U:Sub) : Prop := exists d, U d /\ forall e, V e <-> e < d.
Definition sub_lower (U:Sub) : Prop := forall x y, x ≤ y -> U y -> U x.

Lemma below_inv b : sub_inv (below b).
Proof.
  intros x y [H1 H2] Hx. unfold below in *. exact (ord_le_lt_trans _ _ _ H2 Hx).
Qed.

Definition ThF (a:Ord) (rec : forall b, b < a -> Sub -> Prop) (U:Sub) : Prop :=
  (forall b, U b -> b < a) /\
  (forall b (Hb : b < a), U b -> rec b Hb (below b)) /\
  (forall b (Hb : b < a), U b -> forall V, sub_inv V -> sub_in V b ->
     rec b Hb (below b) -> rec b Hb V -> sub_el V U).

(** [Th a U]: [U], which is bounded by [a], is an ordinal subset in Taylor's sense. *)
Definition Th (a:Ord) : Sub -> Prop :=
  Fix_F (fun _ => Sub -> Prop) ThF (ord_lt_wf a).

Lemma ThF_cong a (f g : forall b, b < a -> Sub -> Prop) U :
  (forall b Hb S, f b Hb S <-> g b Hb S) -> ThF a f U <-> ThF a g U.
Proof.
  intro H. unfold ThF. split; intros [A [B C]]; split; auto; split.
  - intros b Hb HU. apply H. apply B; auto.
  - intros b Hb HU V HV1 HV2 H1 H2. apply (C b Hb HU V HV1 HV2); apply H; auto.
  - intros b Hb HU. apply H. apply B; auto.
  - intros b Hb HU V HV1 HV2 H1 H2. apply (C b Hb HU V HV1 HV2); apply H; auto.
Qed.

Lemma Th_irrel : forall a (r1 r2 : Acc ord_lt a) U,
  Fix_F (fun _ => Sub -> Prop) ThF r1 U <-> Fix_F (fun _ => Sub -> Prop) ThF r2 U.
Proof.
  intro a. induction a as [a IH] using (well_founded_induction ord_lt_wf).
  intros r1 r2 U. destruct r1 as [r1]. destruct r2 as [r2]. simpl.
  apply ThF_cong. intros b Hb S. apply IH. exact Hb.
Qed.

(** The recursion is sound: [Th] satisfies Taylor's defining equation. *)
Lemma Th_eq : forall a U, Th a U <->
    ((forall b, U b -> b < a) /\
     (forall b, b < a -> U b -> Th b (below b)) /\
     (forall b, b < a -> U b -> forall V, sub_inv V -> sub_in V b ->
        Th b (below b) -> Th b V -> sub_el V U)).
Proof.
  intros a U. unfold Th at 1. rewrite <- Fix_F_eq.
  transitivity (ThF a (fun b _ => Th b) U).
  - apply ThF_cong. intros b Hb S. apply Th_irrel.
  - unfold ThF. tauto.
Qed.

(** The value does not depend on which bound is used. *)
Lemma Th_bound a a' U : sub_in U a -> sub_in U a' -> Th a U -> Th a' U.
Proof.
  intros Ha Ha' H. rewrite Th_eq in H. rewrite Th_eq.
  destruct H as [_ [H2 H3]]. split; [ exact Ha' | split ].
  - intros b _ HU. exact (H2 b (Ha b HU) HU).
  - intros b _ HU V HV1 HV2 Hb1 Hb2. exact (H3 b (Ha b HU) HU V HV1 HV2 Hb1 Hb2).
Qed.

(** An ordinal subset is lower for [≤], given that the ordinals below its bound
    are ordinals. *)
Lemma lower_of_th a U :
  sub_inv U -> Th a U -> (forall z, z < a -> Th z (below z)) -> sub_lower U.
Proof.
  intros HI H Hz x1 y Hle HUy.
  rewrite Th_eq in H. destruct H as [H1 [H2 H3]].
  assert (Hya : y < a) by exact (H1 y HUy).
  assert (Hx1a : x1 < a) by (eapply ord_le_lt_trans; eauto).
  assert (Hy : Th y (below y)) by exact (Hz y Hya).
  assert (Hsub : sub_in (below x1) y) by (intros e He; exact (ord_lt_le_trans _ _ _ He Hle)).
  assert (Hx1 : Th y (below x1)).
  { apply (Th_bound x1 y (below x1)).
    - intros e He. exact He.
    - exact Hsub.
    - exact (Hz x1 Hx1a). }
  destruct (H3 y Hya HUy (below x1) (below_inv x1) Hsub Hy Hx1) as [d [HUd Hd]].
  unfold below in Hd.
  apply (HI d x1); [ | exact HUd ].
  apply ord_eq_intro. intro e. split; intro He.
  - exact (proj2 (Hd e) He).
  - exact (proj1 (Hd e) He).
Qed.

(** Every element of [Ord] is an ordinal in Taylor's sense: [Ord] with [<] is a
    plump ensemble.  The key step uses [plump_ordinal]. *)
Theorem th_below : forall x, Th x (below x).
Proof.
  intro x. induction x as [x IH] using (well_founded_induction ord_lt_wf).
  rewrite Th_eq. split; [ | split ].
  - intros b Hb. exact Hb.
  - intros b Hb _. exact (IH b Hb).
  - intros b Hb _ V HVinv HVsub _ HVth.
    assert (Hlow : sub_lower V).
    { apply (lower_of_th b V HVinv HVth). intros z Hz. apply IH. eapply ord_lt_trans; eauto. }
    destruct (plump_ordinal V Hlow b x HVsub Hb) as [y [Hyx Hy]].
    exists y. split; [ exact Hyx | ]. intro e.
    destruct (Hy e) as [A B]. split; assumption.
Qed.

(** Taylor's ordinal subsets are lower for [≤], as [plump_ordinal] requires. *)
Corollary th_lower a U : sub_inv U -> Th a U -> sub_lower U.
Proof. intros HI H. apply (lower_of_th a U HI H). intros z _. apply th_below. Qed.

(** Plumpness for Taylor's ordinal subsets: such a subset bounded by [a < α] is
    [pred y] for some [y < α]. *)
Corollary th_plump a U α : sub_inv U -> Th a U -> a < α ->
  exists y, y < α /\ forall e, U e <-> e < y.
Proof.
  intros HI H Ha.
  assert (H1 : sub_in U a) by exact (proj1 (proj1 (Th_eq a U) H)).
  destruct (plump_ordinal U (th_lower a U HI H) a α H1 Ha) as [y [Hy Hy']].
  exists y. split; [ exact Hy | ]. intro e.
  destruct (Hy' e) as [A B]. split; [ exact B | exact A ].
Qed.
