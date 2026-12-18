From Stdlib Require Import Setoid.
From Stdlib Require Import Morphisms.
From Stdlib Require Import Program.Basics.
From Stdlib Require Import Permutation.
From Stdlib Require Import List.
From Stdlib Require Import Relations.
From Stdlib Require Import Program.Wf.
From Stdlib Require Import Wellfounded.
From Stdlib Require Import ClassicalFacts.

Import ListNotations.
Open Scope list.

Unset Printing Records.

From Ordinal Require Import Classical.
From Ordinal Require Import Defs.
From Ordinal Require Import Operators.
From Ordinal Require Import Arith.
From Ordinal Require Import NaturalArith.
From Ordinal Require Import VeblenCon.
From Ordinal Require Import WellFounded.

(** * The extensional collapse of the transitive closure

    Read as an Aczel set, an ordinal tree has its own extensional equality
    [ext_eq] (hereditary bisimulation), which is finer than [≈]: [≈]
    identifies trees of equal rank.  The round trip [wf_order_type (ord_R x)] is
    the Mostowski collapse of the transitive closure of [x].  Classically
    it is the von Neumann ordinal of [x], so it maps [≈]-equivalent trees
    to extensionally equal sets ([vn_collapse_ext_classical]); its
    extensional class determines [x] up to [≈] constructively
    ([vn_collapse_ext_reflects]).  But the collapse respects [≈] only if
    excluded middle holds ([vn_collapse_ext_EM]): the tree with children
    [1] and [s], where [s] has a child [0] for each proof of [P], is
    [≈ 2], and its collapse contains the truth-value set [{0 | P}]
    (Taylor's [{∅ : P}]), which is extensionally [0] or [1] only if [P] is
    decided.  So the canonical quotient of ordinals is classical; the
    trees are predicative names for Taylor's plump ordinals instead.  The
    next section makes the collapse exact. *)

Fixpoint ext_eq (x y:Ord) : Prop :=
  match x, y with
  | ord A f, ord B g =>
      (forall a:A, exists b:B, ext_eq (f a) (g b)) /\
      (forall b:B, exists a:A, ext_eq (f a) (g b))
  end.

(** Extensional (Aczel) equality of trees, hereditary bisimilarity. *)
Notation "x ≐ y" := (ext_eq x y) (at level 70, no associativity) : ord_scope.

Lemma ext_eq_intro (x y:Ord) :
  (forall i:x, exists j:y, x i ≐ y j) ->
  (forall j:y, exists i:x, x i ≐ y j) ->
  x ≐ y.
Proof. destruct x, y; simpl; auto. Qed.

Lemma ext_eq_refl : forall x, x ≐ x.
Proof. induction x as [A f IH]; simpl; split; intro a; exists a; auto. Qed.

Lemma ext_eq_sym : forall x y, x ≐ y -> y ≐ x.
Proof.
  induction x as [A f IH]. intros [B g] [H1 H2]; simpl; split.
  - intro b. destruct (H2 b) as [a Ha]. exists a. apply IH; auto.
  - intro a. destruct (H1 a) as [b Hb]. exists b. apply IH; auto.
Qed.

Lemma ext_eq_trans : forall x y z, x ≐ y -> y ≐ z -> x ≐ z.
Proof.
  induction x as [A f IH]. intros [B g] [C h] [H1 H2] [H3 H4]; simpl; split.
  - intro a. destruct (H1 a) as [b Hb]. destruct (H3 b) as [c Hc].
    exists c. apply IH with (g b); auto.
  - intro c. destruct (H4 c) as [b Hb]. destruct (H2 b) as [a Ha].
    exists a. apply IH with (g b); auto.
Qed.

Lemma ext_eq_ord_eq : forall x y, x ≐ y -> x ≈ y.
Proof.
  induction x as [A f Hx]. intros [B g] [H1 H2]. split.
  - rewrite ord_le_unfold; intro a. simpl.
    destruct (H1 a) as [b Hb].
    rewrite ord_lt_unfold. exists b.
    destruct (Hx a (g b) Hb); auto.
  - rewrite ord_le_unfold; intro b. simpl.
    destruct (H2 b) as [a Ha].
    rewrite ord_lt_unfold. exists a.
    destruct (Hx a (g b) Ha); auto.
Qed.

(** Membership up to extensional equality. *)
Definition ext_in (y x:Ord) : Prop :=
  match x with ord A f => exists a, y ≐ f a end.

(** Aczel membership of trees, up to extensional equality. *)
Notation "y ∈ x" := (ext_in y x) (at level 70, no associativity) : ord_scope.

Lemma ext_in_inv y (x:Ord) : y ∈ x -> exists i:x, y ≐ x i.
Proof. destruct x; simpl; auto. Qed.

Lemma ext_in_child (x:Ord) (i:x) : x i ∈ x.
Proof. destruct x; simpl. exists i. apply ext_eq_refl. Qed.

Lemma ext_in_eq_l y y' x : y ≐ y' -> y ∈ x -> y' ∈ x.
Proof.
  destruct x as [A f]. intros H [a Ha]. exists a.
  apply ext_eq_trans with y; auto. apply ext_eq_sym; auto.
Qed.

Lemma ext_in_eq_r y x x' : x ≐ x' -> y ∈ x -> y ∈ x'.
Proof.
  destruct x as [A f]; destruct x' as [B g]. intros [H1 _] [a Ha].
  destruct (H1 a) as [b Hb]. exists b. apply ext_eq_trans with (f a); auto.
Qed.

Lemma ext_in_lt y x : y ∈ x -> y < x.
Proof.
  intro H. destruct (ext_in_inv y x H) as [i Hi].
  apply ext_eq_ord_eq in Hi. rewrite Hi. apply index_lt.
Qed.

Lemma zero_is_empty_set: (forall x, x ∈ 0) <-> False.
Proof.
  intuition.
  simpl in H.
  destruct (H 0) as [[] _].
Qed.

Lemma succ_is_singleton y: forall x, x ∈ succOrd y <-> x ≐ y.
Proof.
  simpl; intuition.
  destruct H. auto.
  exists tt. auto.
Qed.

Lemma sup_is_union a b: forall x, x ∈ (a ⊔ b) <-> x ∈ a \/ x ∈ b.
Proof.
  simpl; intuition.
  - rewrite lub_unfold in H; simpl in *.
    destruct H as [[p|q] H].
    + left. destruct a as [A f]; simpl in *.
      exists p. auto.
    + right. destruct b as [B g]; simpl in *.
      exists q. auto.
  - rewrite lub_unfold.
    destruct a as [A f]; simpl in *.
    destruct H0 as [a H].
    exists (inl _ a). auto.
  - rewrite lub_unfold.
    destruct b as [B g]; simpl in *.
    destruct H0 as [b H].
    exists (inr _ b). auto.
Qed.

Lemma sup_is_Union (X:Ord) :
  forall x, x ∈ supOrd X <-> (exists a, x ∈ a /\ a ∈ X).
Proof.
  intuition.
  - rewrite sup_unfold in H. simpl in H.
    destruct H as [[a p] H]. simpl in H.
    exists (X a). split; auto.
    destruct (X a) as [Q q]. simpl.
    exists p. auto.
    destruct X as [X f]. simpl.
    exists a. apply ext_eq_refl.
  - destruct H as [a [H1 H2]].
    rewrite sup_unfold. simpl.
    destruct X as [X f]. simpl in *.
    destruct H2 as [q H2].
    assert (H3: x ∈ f q).
    { apply ext_in_eq_r with a; auto. }
    apply ext_in_inv in H3.
    destruct H3 as [i H3].
    exists (existT _ q i); simpl; auto.
Qed.

Definition thin_two := succOrd (succOrd zeroOrd).
Definition plump_two := succOrd (succOrd zeroOrd) ⊔ succOrd zeroOrd.

Lemma plump_thin_two_approx: thin_two ≈ plump_two.
Proof.
  unfold thin_two, plump_two.
  split; auto with ord.
  apply lub_least; auto with ord.
Qed.

Lemma plump_thin_two_neq: ~(thin_two ≐ plump_two).
Proof.
  unfold thin_two, plump_two.
  intro H.
  assert (0 ∈ 2).
  { apply ext_in_eq_r with (2 ⊔ 1); auto.
    apply ext_eq_sym; auto.
    apply sup_is_union. right.
    apply succ_is_singleton.
    apply ext_eq_refl; auto. }
  apply succ_is_singleton in H0.
  destruct H0.
  destruct (H1 tt) as [[] _].
Qed.

Lemma vn_collapse_ext_reflects x y :
  vn_collapse x ≐ vn_collapse y -> x ≈ y.
Proof.
  intro H. apply ext_eq_ord_eq in H. unfold vn_collapse in H.
  rewrite (ord_R_round_trip x), (ord_R_round_trip y) in H. exact H.
Qed.

(** * Aczel sets and the Mostowski collapse

    Reading trees as Aczel sets, with [ext_eq] as equality and [ext_in] as
    membership, [wf_rank] is exactly the Mostowski collapse of a
    well-founded relation: it satisfies the collapse equation
    [π(a) = {π(b) | b R a}] by definition, and is its unique solution
    ([mostowski_unique]); it is injective when the relation is extensional
    ([mostowski_injective]) and lands in transitive sets when the relation
    is transitive ([mostowski_transitive]).  All of this is constructive.

    So [vn_collapse x], the collapse of the strict order on the transitive
    closure of [x], is a von Neumann ordinal in the sense of constructive
    set theory, a transitive set of transitive sets
    ([vn_collapse_czf_ordinal]).  Classically these are exactly its fixed
    points ([vn_collapse_czf_fixed]), so [vn_collapse] identifies trees up
    to [≈] with von Neumann ordinals up to extensional equality
    ([vn_collapse_quotient_classical]).  That every von Neumann ordinal is
    a fixed point implies excluded middle ([vn_collapse_czf_fixed_EM]). *)

(** Transitive sets, and the constructive (CZF) notion of ordinal: a
    transitive set of transitive sets. *)
Definition transitive_set (x:Ord) : Prop :=
  forall y, y ∈ x -> forall v, v ∈ y -> v ∈ x.

Definition czf_ordinal (x:Ord) : Prop :=
  transitive_set x /\ forall y, y ∈ x -> transitive_set y.

Lemma transitive_set_eq x x' : x ≐ x' -> transitive_set x -> transitive_set x'.
Proof.
  intros H T y Hy v Hv.
  apply ext_in_eq_r with x; auto.
  apply T with y; auto.
  apply ext_in_eq_r with x'; auto. apply ext_eq_sym; auto.
Qed.

Lemma transitive_set_intro (x:Ord) :
  (forall (i:x) (j:x i), x i j ∈ x) -> transitive_set x.
Proof.
  intros H y Hy v Hv.
  destruct (ext_in_inv y x Hy) as [i Hi].
  apply (ext_in_eq_r _ _ _ Hi) in Hv.
  destruct (ext_in_inv v (x i) Hv) as [j Hj].
  apply ext_in_eq_l with (x i j); [apply ext_eq_sym; auto | apply H].
Qed.

Lemma czf_ordinal_eq x x' : x ≐ x' -> czf_ordinal x -> czf_ordinal x'.
Proof.
  intros H [T Tm]. split.
  - apply transitive_set_eq with x; auto.
  - intros y Hy. apply Tm. apply ext_in_eq_r with x'; auto. apply ext_eq_sym; auto.
Qed.

Lemma czf_member x y : czf_ordinal x -> y ∈ x -> czf_ordinal y.
Proof.
  intros [T Tm] Hy. split.
  - apply Tm; auto.
  - intros w Hw. apply Tm. apply T with y; auto.
Qed.

Section mostowski.
  Variable A : Type.
  Variable R : A -> A -> Prop.

  Lemma wf_rank_ext_irrelevant :
    forall a H1 H2, wf_rank A R a H1 ≐ wf_rank A R a H2.
  Proof.
    intros a Hacc. generalize Hacc. induction Hacc as [a _ IH].
    intros [H1] [H2]; simpl; split; intros [b Hb]; exists (exist _ b Hb); simpl; apply IH; auto.
  Qed.

  (** The collapse is the unique solution of its defining equation. *)
  Lemma mostowski_unique (g:A -> Ord) :
    (forall a, g a ≐ (ord { b:A | R b a } (fun b => g (proj1_sig b)))) ->
    forall a H, g a ≐ wf_rank A R a H.
  Proof.
    intros Hg a Hacc. generalize Hacc. induction Hacc as [a _ IH].
    intros [H]. apply ext_eq_trans with (ord { b:A | R b a } (fun b => g (proj1_sig b))); auto.
    simpl; split; intros [b Hb]; exists (exist _ b Hb); simpl; apply IH; auto.
  Qed.

  (** On an extensional relation, the collapse is injective. *)
  Lemma mostowski_injective :
    (forall a b, (forall c, R c a <-> R c b) -> a = b) ->
    forall a Ha b Hb, wf_rank A R a Ha ≐ wf_rank A R b Hb -> a = b.
  Proof.
    intros Hext a Hacc. generalize Hacc. induction Hacc as [a _ IH].
    intros [Ha] b [Hb] [H1 H2]. apply Hext. intro c. split; intro Hc.
    - destruct (H1 (exist _ c Hc)) as [[d Hd] Hcd]. simpl in Hcd.
      rewrite (IH c Hc _ d _ Hcd). exact Hd.
    - destruct (H2 (exist _ c Hc)) as [[d Hd] Hdc]. simpl in Hdc.
      rewrite <- (IH d Hd _ c _ Hdc). exact Hd.
  Qed.

  (** Conversely, if the collapse is injective then the relation is
      extensional.  So the collapse is injective exactly when the relation
      is extensional.  *)
  Lemma mostowski_injective_extensional :
    (forall a Ha b Hb, wf_rank A R a Ha ≐ wf_rank A R b Hb -> a = b) ->
    forall a b, Acc R a -> Acc R b -> (forall c, R c a <-> R c b) -> a = b.
  Proof.
    intros Hinj a b Ha Hb Hab. apply (Hinj a Ha b Hb).
    destruct Ha as [Ha]; destruct Hb as [Hb]; simpl; split.
    - intros [c Hc]. assert (Hc' : R c b) by (apply Hab; auto).
      exists (exist _ c Hc'). simpl. apply wf_rank_ext_irrelevant.
    - intros [c Hc]. assert (Hc' : R c a) by (apply Hab; auto).
      exists (exist _ c Hc'). simpl. apply wf_rank_ext_irrelevant.
  Qed.

  (** On an extensional relation, membership between collapsed elements
      reflects the relation: the collapse is an order embedding, onto an
      initial segment of the Aczel-set reading of [Ord]. *)
  Lemma mostowski_ext_in_iff :
    (forall a b, (forall c, R c a <-> R c b) -> a = b) ->
    forall a Ha b Hb,
      wf_rank A R b Hb ∈ wf_rank A R a Ha <-> R b a.
  Proof.
    intros Hext a Ha b Hb. split.
    - destruct Ha as [Ha]. simpl. intros [[c Hc] Hbc]. simpl in Hbc.
      assert (Hbc' : b = c) by (apply (mostowski_injective Hext b Hb c (Ha c Hc)); exact Hbc).
      rewrite Hbc'. exact Hc.
    - intro Hba. destruct Ha as [Ha]. simpl. exists (exist _ b Hba). simpl.
      apply wf_rank_ext_irrelevant.
  Qed.

  (** The same results hold with a setoid equivalence [eqv] on the carrier
      in place of Leibniz equality.  We need [eqv] to be symmetric, [R] to
      respect it on the left (if [eqv c d] and [R d b] then [R c b]), and
      [R] to be [eqv]-extensional.  Taking [eqv] to be [eq] recovers
      [mostowski_injective] and [mostowski_ext_in_iff]. *)
  Section setoid_collapse.
    Variable eqv : A -> A -> Prop.
    Hypothesis eqv_sym : forall a b, eqv a b -> eqv b a.
    Hypothesis R_left : forall a b c, eqv a b -> R a c -> R b c.
    Hypothesis R_ext : forall a b, (forall c, R c a <-> R c b) -> eqv a b.

    Lemma mostowski_injective_eqv :
      forall a Ha b Hb,
        wf_rank A R a Ha ≐ wf_rank A R b Hb -> eqv a b.
    Proof.
      intros a Hacc. generalize Hacc. induction Hacc as [a _ IH].
      intros [Ha] b [Hb] [H1 H2]. apply R_ext. intro c. split; intro Hc.
      - destruct (H1 (exist _ c Hc)) as [[d Hd] Hcd]. simpl in Hcd.
        apply (R_left d c b); [apply eqv_sym; exact (IH c Hc _ d _ Hcd) | exact Hd].
      - destruct (H2 (exist _ c Hc)) as [[d Hd] Hdc]. simpl in Hdc.
        apply (R_left d c a); [exact (IH d Hd _ c _ Hdc) | exact Hd].
    Qed.

    Lemma mostowski_ext_in_iff_eqv :
      forall a Ha b Hb,
        wf_rank A R b Hb ∈ wf_rank A R a Ha <-> R b a.
    Proof.
      intros a Ha b Hb. split.
      - destruct Ha as [Ha]. simpl. intros [[c Hc] Hbc]. simpl in Hbc.
        assert (Hbc' : eqv b c) by (apply (mostowski_injective_eqv b Hb c (Ha c Hc)); exact Hbc).
        apply (R_left c b a); [apply eqv_sym; exact Hbc' | exact Hc].
      - intro Hba. destruct Ha as [Ha]. simpl. exists (exist _ b Hba). simpl.
        apply wf_rank_ext_irrelevant.
    Qed.
  End setoid_collapse.

  (** On a transitive relation, the collapse lands in transitive sets. *)
  Lemma mostowski_transitive :
    (forall a b c, R a b -> R b c -> R a c) ->
    forall a H, transitive_set (wf_rank A R a H).
  Proof.
    intros Htrans a [H]. apply transitive_set_intro.
    intros [b Hb]. simpl. generalize (H b Hb). intros [Hb2] [c Hc]. simpl.
    exists (exist _ c (Htrans _ _ _ Hc Hb)). simpl. apply wf_rank_ext_irrelevant.
  Qed.

  Hypothesis Hwf : well_founded R.

  (** The image of the collapse is a transitive set. *)
  Lemma wf_order_type_transitive : transitive_set (wf_order_type R Hwf).
  Proof.
    unfold wf_order_type, strictSupOrd. apply transitive_set_intro. intro a. simpl. generalize (Hwf a). intros [H] [b Hb]. simpl.
    exists b. apply wf_rank_ext_irrelevant.
  Qed.

  Theorem wf_order_type_czf_ordinal :
    (forall a b c, R a b -> R b c -> R a c) -> czf_ordinal (wf_order_type R Hwf).
  Proof.
    intro Htrans. split; [apply wf_order_type_transitive|].
    intros y Hy. destruct (ext_in_inv _ _ Hy) as [a Ha].
    apply transitive_set_eq with (wf_order_type R Hwf a); [apply ext_eq_sym; auto|].
    apply mostowski_transitive; auto.
  Qed.
End mostowski.

(** [vn_collapse x] is a von Neumann ordinal, constructively. *)
Theorem vn_collapse_czf_ordinal x : czf_ordinal (vn_collapse x).
Proof.
  apply wf_order_type_czf_ordinal. unfold ord_R. intros a b c Hab Hbc. transitivity (ord_transitive_closure_ord x b); auto.
Qed.

(** Every node of the transitive closure is a hereditary member. *)
Lemma tc_node_closed (P:Ord -> Prop) :
  forall x:Ord,
    (forall i:x, P (x i)) ->
    (forall w v, P w -> v ∈ w -> P v) ->
    forall q, P (ord_transitive_closure_ord x q).
Proof.
  induction x as [A f IH]. intros Hch Hcl [i|[i q]]; simpl.
  - apply (Hch i).
  - apply IH; auto. intro j. apply Hcl with (f i); [apply (Hch i)|apply ext_in_child].
Qed.

Lemma tc_node_in x : transitive_set x -> forall q, ord_transitive_closure_ord x q ∈ x.
Proof.
  intro T. apply (tc_node_closed (fun w => w ∈ x) x).
  - apply ext_in_child.
  - intros w v Hw Hv. apply T with w; auto.
Qed.

Lemma tc_inj_eq (y:Ord) (j:y) : ord_transitive_closure_ord y (ord_transitive_closure_inj y j) = y j.
Proof. destruct y; reflexivity. Qed.

Lemma tc_collapse_eq :
  forall x i j, ord_transitive_closure_ord x (transitive_closure_collapse x i j) =
                ord_transitive_closure_ord x i j.
Proof.
  induction x as [A f IH]. intros [i|[i q]] j; simpl.
  - apply tc_inj_eq.
  - apply IH.
Qed.

Section vn_collapse_classical.
  Hypothesis EM : excluded_middle.

  (** Classically, every ordinal below a node of the transitive closure is
      realized, up to [≈], by another node. *)
  Lemma tc_realizes_below x :
    forall (a:ord_transitive_closure_type x) z,
      z < ord_transitive_closure_ord x a ->
      exists k, ord_transitive_closure_ord x k ≈ z.
  Proof.
    induction a as [a Hinda] using (size_induction (ord_transitive_closure x)).
    intros z Hz.
    rewrite ord_lt_unfold in Hz. destruct Hz as [q Hq].
    destruct (ord_transitive_closure_transitive x a q) as [k Hk].
    destruct (classical.order_total EM (ord_transitive_closure_ord x k) z) as [Hkz|Hzk].
    - exists k. split; auto. rewrite Hk. exact Hq.
    - apply (Hinda k); auto.
      simpl. rewrite Hk. apply (index_lt (ord_transitive_closure_ord x a)).
  Qed.

  Lemma tc_realizes x z :
    z < x -> exists k, ord_transitive_closure_ord x k ≈ z.
  Proof.
    intro Hz.
    rewrite <- (ord_transitive_closure_eq x) in Hz.
    rewrite ord_lt_unfold in Hz. destruct Hz as [j Hj].
    destruct (classical.order_total EM (ord_transitive_closure_ord x j) z) as [Hjz|Hzj].
    - exists j. split; auto.
    - apply (tc_realizes_below x j); auto.
  Qed.

  Lemma wf_rank_ord_R_ext x y :
    forall a b Ha Hb,
      ord_transitive_closure_ord x a ≈ ord_transitive_closure_ord y b ->
      wf_rank _ (ord_R x) a Ha ≐ wf_rank _ (ord_R y) b Hb.
  Proof.
    intro a.
    induction a as [a Hinda] using (well_founded_induction (ord_R_well_founded x)).
    intros b [Ha] [Hb] Hab. simpl. split.
    - intros [a' Ha']. unfold ord_R in Ha'.
      destruct (tc_realizes_below y b (ord_transitive_closure_ord x a')) as [k Hk].
      { rewrite <- Hab. exact Ha'. }
      assert (Hkb : ord_R y k b).
      { unfold ord_R. rewrite Hk, <- Hab. exact Ha'. }
      exists (exist _ k Hkb). simpl.
      apply Hinda; auto. symmetry. exact Hk.
    - intros [b' Hb']. unfold ord_R in Hb'.
      destruct (tc_realizes_below x a (ord_transitive_closure_ord y b')) as [k Hk].
      { rewrite Hab. exact Hb'. }
      assert (Hka : ord_R x k a).
      { unfold ord_R. rewrite Hk, Hab. exact Hb'. }
      exists (exist _ k Hka). simpl.
      apply Hinda; auto.
  Qed.

  Theorem vn_collapse_ext_classical x y :
    x ≈ y -> vn_collapse x ≐ vn_collapse y.
  Proof.
    intro Hxy. unfold vn_collapse, wf_order_type, strictSupOrd. simpl ext_eq. split.
    - intro a.
      destruct (tc_realizes y (ord_transitive_closure_ord x a)) as [k Hk].
      { apply ord_lt_le_trans with x; [| apply Hxy].
        apply ord_lt_le_trans with (ord_transitive_closure x);
          [apply (index_lt (ord_transitive_closure x)) | apply ord_transitive_closure_le2]. }
      exists k.
      apply wf_rank_ord_R_ext. symmetry. exact Hk.
    - intro b.
      destruct (tc_realizes x (ord_transitive_closure_ord y b)) as [k Hk].
      { apply ord_lt_le_trans with y; [| apply Hxy].
        apply ord_lt_le_trans with (ord_transitive_closure y);
          [apply (index_lt (ord_transitive_closure y)) | apply ord_transitive_closure_le2]. }
      exists k.
      apply wf_rank_ord_R_ext. exact Hk.
  Qed.
End vn_collapse_classical.

(** The classical results above are equivalences.  Realizing every ordinal below
    a tree by a node of its transitive closure implies excluded middle: the truth
    value [{0 | P}] is below [2], but a node of the transitive closure of [2] is
    [≈ 0] or [≈ 1], which decides [P]. *)
Theorem tc_realizes_EM :
  (forall x z, z < x -> exists k, ord_transitive_closure_ord x k ≈ z) ->
  excluded_middle.
Proof.
  intros H P.
  pose (s := ord P (fun _ => zeroOrd)).
  assert (Hs : s < 2).
  { apply ord_le_lt_trans with 1; [| apply succ_lt].
    rewrite ord_le_unfold; intro p; simpl. apply succ_lt. }
  destruct (H 2 s Hs) as [b Hb].
  assert (Hb' : s ≈ ord_transitive_closure_ord 2 b) by (symmetry; exact Hb).
  clear Hb.
  assert (Hcases : ord_transitive_closure_ord 2 b ≈ 0 \/ ord_transitive_closure_ord 2 b ≈ 1).
  { simpl in b.
    destruct b as [u|[u q]].
    - right. simpl. reflexivity.
    - simpl in q. destruct q as [u'|[u' r]].
      + left. simpl. reflexivity.
      + simpl in r. destruct r as [[]|[[] _]]. }
  destruct Hcases as [H0|H1'].
  - right. intro p.
    apply (ord_lt_irreflexive 0).
    apply ord_lt_le_trans with s.
    + rewrite ord_lt_unfold. exists p. simpl. reflexivity.
    + rewrite Hb'. apply H0.
  - left.
    assert (Hs0 : 0 < s).
    { apply ord_lt_le_trans with 1; [apply succ_lt|].
      rewrite Hb'. apply H1'. }
    rewrite ord_lt_unfold in Hs0. destruct Hs0 as [p _]. exact p.
Qed.

(** The image of the transitive closure collapse is closed downwards exactly when
    excluded middle holds. *)
Theorem tc_realizes_iff_EM :
  (forall x z, z < x -> exists k, ord_transitive_closure_ord x k ≈ z) <-> excluded_middle.
Proof.
  split; [ apply tc_realizes_EM | intros EM x z Hz; exact (tc_realizes EM x z Hz) ].
Qed.

Theorem vn_collapse_ext_EM :
  (forall x y, x ≈ y -> vn_collapse x ≐ vn_collapse y) ->
  excluded_middle.
Proof.
  intros H P.
  pose (s := ord P (fun _ => zeroOrd)).
  pose (y := ord bool (fun b => if b then 1 else s)).
  assert (Hy : y ≈ 2).
  { split.
    - rewrite ord_le_unfold; intros [|]; simpl.
      + apply succ_lt.
      + apply ord_le_lt_trans with 1; [| apply succ_lt].
        rewrite ord_le_unfold; intro p; simpl. apply succ_lt.
    - rewrite ord_le_unfold; intros []. simpl.
      rewrite ord_lt_unfold. exists true. simpl. reflexivity. }
  generalize (H y 2 Hy). unfold vn_collapse, wf_order_type, strictSupOrd. simpl ext_eq.
  intros [H1 _].
  destruct (H1 (inl false)) as [b Hb].
  apply ext_eq_ord_eq in Hb.
  assert (Hb' : s ≈ ord_transitive_closure_ord 2 b).
  { transitivity (wf_rank _ (ord_R y) (inl false) (ord_R_well_founded y (inl false))).
    - symmetry. exact (ord_R_elt_eq y (inl false)).
    - transitivity (wf_rank _ (ord_R 2) b (ord_R_well_founded 2 b)).
      + exact Hb.
      + apply ord_R_elt_eq. }
  clear Hb.
  assert (Hcases : ord_transitive_closure_ord 2 b ≈ 0 \/ ord_transitive_closure_ord 2 b ≈ 1).
  { simpl in b.
    destruct b as [u|[u q]].
    - right. simpl. reflexivity.
    - simpl in q. destruct q as [u'|[u' r]].
      + left. simpl. reflexivity.
      + simpl in r. destruct r as [[]|[[] _]]. }
  destruct Hcases as [H0|H1'].
  - right. intro p.
    apply (ord_lt_irreflexive 0).
    apply ord_lt_le_trans with s.
    + rewrite ord_lt_unfold. exists p. simpl. reflexivity.
    + rewrite Hb'. apply H0.
  - left.
    assert (Hs : 0 < s).
    { apply ord_lt_le_trans with 1; [apply succ_lt|].
      rewrite Hb'. apply H1'. }
    rewrite ord_lt_unfold in Hs. destruct Hs as [p _]. exact p.
Qed.

(** The collapse respects [≈] exactly when excluded middle holds. *)
Theorem vn_collapse_ext_iff_EM :
  (forall x y, x ≈ y <-> vn_collapse x ≐ vn_collapse y) <-> excluded_middle.
Proof.
  intuition.
  - apply vn_collapse_ext_EM. intros.
    apply H; auto.
  - apply vn_collapse_ext_classical; auto.
  - apply vn_collapse_ext_reflects; auto.
Qed.

Section vn_ordinals_classical.
  Hypothesis EM : excluded_middle.

  (** Classically, membership is trichotomous on von Neumann ordinals. *)
  Lemma czf_trichotomy :
    forall u v, czf_ordinal u -> czf_ordinal v -> u ∈ v \/ u ≐ v \/ v ∈ u.
  Proof.
    induction u as [A f IHu]. intros v Hu. induction v as [B g IHv]. intro Hv.
    destruct (EM (ord A f ∈ ord B g)) as [H|Hn1]; auto.
    destruct (EM (ord B g ∈ ord A f)) as [H|Hn2]; auto.
    right; left. simpl; split.
    - intro a.
      destruct (IHu a (ord B g) (czf_member _ _ Hu (ext_in_child (ord A f) a)) Hv) as [H|[H|H]].
      + exact H.
      + elim Hn2. exists a. apply ext_eq_sym; auto.
      + elim Hn2. destruct Hu as [Tu _]. apply Tu with (f a); auto. apply (ext_in_child (ord A f) a).
    - intro b.
      destruct (IHv b (czf_member _ _ Hv (ext_in_child (ord B g) b))) as [H|[H|H]].
      + elim Hn1. destruct Hv as [Tv _]. apply Tv with (g b); auto. apply (ext_in_child (ord B g) b).
      + elim Hn1. exists b. auto.
      + destruct H as [a Ha]. exists a. apply ext_eq_sym; auto.
  Qed.

  Lemma czf_lt_in u v : czf_ordinal u -> czf_ordinal v -> u < v -> u ∈ v.
  Proof.
    intros Hu Hv Hlt.
    destruct (czf_trichotomy u v Hu Hv) as [H|[H|H]]; auto.
    - apply ext_eq_ord_eq in H. elim (ord_lt_irreflexive v). rewrite <- H at 1. exact Hlt.
    - apply ext_in_lt in H. elim (ord_lt_irreflexive u). transitivity v; auto.
  Qed.

  (** Classically, every von Neumann ordinal is its own collapse. *)
  Theorem vn_collapse_czf_fixed z : czf_ordinal z -> vn_collapse z ≐ z.
  Proof.
    intro Hz.
    assert (Hnode : forall a, czf_ordinal (ord_transitive_closure_ord z a)).
    { intro a. exact (czf_member z _ Hz (tc_node_in z (proj1 Hz) a)). }
    assert (Hpi : forall a H, ord_transitive_closure_ord z a ≐ wf_rank _ (ord_R z) a H).
    { apply mostowski_unique. intro a. apply ext_eq_intro.
      - intro j.
        assert (Hr : ord_R z (transitive_closure_collapse z a j) a).
        { unfold ord_R. rewrite tc_collapse_eq. apply index_lt. }
        exists (exist _ (transitive_closure_collapse z a j) Hr). simpl.
        rewrite tc_collapse_eq. apply ext_eq_refl.
      - intros [b Hb]. simpl. unfold ord_R in Hb.
        destruct (ext_in_inv _ _ (czf_lt_in _ _ (Hnode b) (Hnode a) Hb)) as [j Hj].
        exists j. apply ext_eq_sym; auto. }
    unfold vn_collapse, wf_order_type, strictSupOrd. apply ext_eq_intro.
    - intro a. simpl.
      destruct (ext_in_inv _ _ (tc_node_in z (proj1 Hz) a)) as [i Hi].
      exists i. apply ext_eq_trans with (ord_transitive_closure_ord z a); auto.
      apply ext_eq_sym; auto.
    - intro i. exists (ord_transitive_closure_inj z i). simpl.
      rewrite <- (tc_inj_eq z i). apply ext_eq_sym; auto.
  Qed.

  (** Classically, [vn_collapse] identifies trees up to [≈] with von Neumann
      ordinals up to extensional equality. *)
  Theorem vn_collapse_quotient_classical :
    (forall x y, x ≈ y <-> vn_collapse x ≐ vn_collapse y) /\
    (forall z, czf_ordinal z <-> exists x, z ≐ vn_collapse x).
  Proof.
    split.
    - intros x y. split.
      + apply vn_collapse_ext_classical; auto.
      + apply vn_collapse_ext_reflects.
    - intro z. split.
      + intro Hz. exists z. apply ext_eq_sym. apply vn_collapse_czf_fixed; auto.
      + intros [x Hx]. apply czf_ordinal_eq with (vn_collapse x).
        * apply ext_eq_sym; auto.
        * apply vn_collapse_czf_ordinal.
  Qed.
End vn_ordinals_classical.

(** That every von Neumann ordinal is its own collapse implies excluded
    middle: [{0, 1, 2, {0 | P}}] is a von Neumann ordinal, and in its
    collapse the image of [{0 | P}] is a member of the image of [2]. *)
Theorem vn_collapse_czf_fixed_EM :
  (forall z, czf_ordinal z -> vn_collapse z ≐ z) -> excluded_middle.
Proof.
  intros H P.
  pose (v0 := ord False (fun e => match e with end)).
  pose (v1 := ord unit (fun _ => v0)).
  pose (v2 := ord bool (fun b => if b then v1 else v0)).
  pose (aP := ord P (fun _ => v0)).
  pose (z := ord (option (option bool))
               (fun o => match o with
                         | None => v0
                         | Some None => v1
                         | Some (Some true) => v2
                         | Some (Some false) => aP
                         end)).
  assert (Hz : czf_ordinal z).
  { split.
    - apply transitive_set_intro.
      intros [[[|]|]|] j; simpl in j.
      + destruct j; [exists (Some None) | exists None]; apply ext_eq_refl.
      + exists None. apply ext_eq_refl.
      + exists None. apply ext_eq_refl.
      + destruct j.
    - intros y Hy. destruct (ext_in_inv _ _ Hy) as [i Hi].
      apply transitive_set_eq with (z i); [apply ext_eq_sym; auto|].
      apply transitive_set_intro.
      destruct i as [[[|]|]|]; simpl; intros j k.
      + destruct j; simpl in k; [exists false; apply ext_eq_refl | destruct k].
      + destruct k.
      + destruct k.
      + destruct j. }
  specialize (H z Hz).
  unfold vn_collapse, wf_order_type, strictSupOrd in H. destruct H as [H1 _].
  pose (n2 := inl (Some (Some true)) : ord_transitive_closure_type z).
  pose (na := inl (Some (Some false)) : ord_transitive_closure_type z).
  assert (Hv01 : v0 < v1) by (rewrite ord_lt_unfold; exists tt; simpl; reflexivity).
  assert (Hv12 : v1 < v2) by (rewrite ord_lt_unfold; exists true; simpl; reflexivity).
  assert (HaP1 : aP ≤ v1) by (rewrite ord_le_unfold; intro p; simpl; exact Hv01).
  assert (Hrel : ord_R z na n2).
  { unfold ord_R. simpl. apply ord_le_lt_trans with v1; auto. }
  destruct (H1 n2) as [m Hm].
  assert (Hn2 : (wf_rank _ (ord_R z) n2 (ord_R_well_founded z n2)) ≈ v2).
  { rewrite ord_R_elt_eq. simpl. reflexivity. }
  assert (Hm' : (wf_rank _ (ord_R z) n2 (ord_R_well_founded z n2)) ≐ v2).
  { destruct m as [[[|]|]|]; cbv beta iota in Hm.
    - exact Hm.
    - apply ext_eq_ord_eq in Hm. rewrite Hn2 in Hm.
      elim (ord_lt_irreflexive v2). rewrite Hm at 1. apply ord_le_lt_trans with v1; auto.
    - apply ext_eq_ord_eq in Hm. rewrite Hn2 in Hm.
      elim (ord_lt_irreflexive v2). rewrite Hm at 1. exact Hv12.
    - apply ext_eq_ord_eq in Hm. rewrite Hn2 in Hm.
      elim (ord_lt_irreflexive v2). rewrite Hm at 1. transitivity v1; auto. }
  clear H1 m Hm Hn2.
  assert (Ha : (wf_rank _ (ord_R z) na (ord_R_well_founded z na)) ≈ aP).
  { rewrite ord_R_elt_eq. simpl. reflexivity. }

  revert Hm' Ha. generalize (ord_R_well_founded z na). generalize (ord_R_well_founded z n2).
  intros [Hacc] Hna [H2 _] Ha. simpl in H2.
  destruct (H2 (exist _ na Hrel)) as [b Hb]. simpl in Hb.
  apply ext_eq_ord_eq in Hb.
  assert (HbaP : wf_rank _ (ord_R z) na (Hacc na Hrel) ≈ aP).
  { rewrite <- Ha. split; apply wf_rank_Acc_irrelevant. }
  destruct b; simpl in Hb.
  - left. assert (Hb' : aP ≈ v1) by (rewrite <- HbaP; exact Hb).
    assert (H0 : v0 < aP) by (rewrite Hb'; exact Hv01).
    rewrite ord_lt_unfold in H0. destruct H0 as [p _]. exact p.
  - right. assert (Hb' : aP ≈ v0) by (rewrite <- HbaP; exact Hb).
    intro p. elim (ord_lt_irreflexive v0).
    apply ord_lt_le_trans with aP; [|apply Hb'].
    rewrite ord_lt_unfold. exists p. simpl. reflexivity.
Qed.

(** ** The collapse of the transitive closure is an embedding up to [≈]

    The transitive closure type of [x] is a small type of nodes, and
    [ord_R x] is the pullback of [<] along [ord_transitive_closure_ord x].
    It is not extensional for Leibniz equality (distinct nodes can have
    equivalent values), but it is extensional up to [≈] of the values, so
    the setoid versions of the Mostowski lemmas apply.  All of this is
    constructive. *)

Section tc_collapse.
  Variable x : Ord.
  Let N := ord_transitive_closure_type x.
  Let tc := ord_transitive_closure_ord x.
  Let eqv (a b : N) : Prop := tc a ≈ tc b.

  Lemma tc_eqv_sym a b : eqv a b -> eqv b a.
  Proof. intros [H1 H2]; split; auto. Qed.

  Lemma tc_R_left a b c : eqv a b -> ord_R x a c -> ord_R x b c.
  Proof.
    intros [H1 H2] H. unfold ord_R in *. eapply ord_le_lt_trans; eauto.
  Qed.

  (** Every ordinal below a node is bounded by a node that is [ord_R]-below it. *)
  Lemma tc_below_node a z :
    z < tc a -> exists k, ord_R x k a /\ z ≤ tc k.
  Proof.
    intro Hz. rewrite ord_lt_unfold in Hz. destruct Hz as [q Hq].
    destruct (ord_transitive_closure_transitive x a q) as [k [Hk1 Hk2]].
    exists k. split.
    - unfold ord_R. apply (ord_le_lt_trans _ (tc a q)); [exact Hk1 | apply (index_lt (tc a))].
    - apply (ord_le_trans _ (tc a q)); [exact Hq | exact Hk2].
  Qed.

  Lemma tc_R_ext a b : (forall c, ord_R x c a <-> ord_R x c b) -> eqv a b.
  Proof.
    intro H. unfold eqv. apply ord_eq_intro. intro z. split; intro Hz.
    - destruct (tc_below_node a z Hz) as [k [Hka Hzk]].
      apply (ord_le_lt_trans _ (tc k)); [exact Hzk | exact (proj1 (H k) Hka)].
    - destruct (tc_below_node b z Hz) as [k [Hkb Hzk]].
      apply (ord_le_lt_trans _ (tc k)); [exact Hzk | exact (proj2 (H k) Hkb)].
  Qed.

  (** The collapse identifies nodes only when their values are [≈]. *)
  Theorem tc_collapse_injective :
    forall a Ha b Hb,
      wf_rank N (ord_R x) a Ha ≐ wf_rank N (ord_R x) b Hb -> tc a ≈ tc b.
  Proof.
    exact (mostowski_injective_eqv N (ord_R x) eqv tc_eqv_sym tc_R_left tc_R_ext).
  Qed.

  (** Membership between collapsed nodes reflects [ord_R]. *)
  Theorem tc_collapse_in_iff :
    forall a Ha b Hb,
      wf_rank N (ord_R x) b Hb ∈ wf_rank N (ord_R x) a Ha <-> ord_R x b a.
  Proof.
    exact (mostowski_ext_in_iff_eqv N (ord_R x) eqv tc_eqv_sym tc_R_left tc_R_ext).
  Qed.
End tc_collapse.


(** * Bisimulation of relations

    Simulation of well-founded relations plays the role of [≤] between
    ordinals: [wf_order_type_simulates] relates [≤] on the ordinals of two relations to
    simulation of the relations, and [ord_R_simulates] relates [≤] on ordinals to
    simulation of their relations [ord_R].  Bisimulation plays the same role
    for extensional equality [≐].  A relation [F] is a bisimulation when it is a
    simulation in both directions.  Two relations are bisimilar when there is a
    bisimulation that is total and onto, so that it relates every element of each
    relation to some element of the other.

    - [wf_order_type_bisimilar]: [wf_order_type R ≐ wf_order_type S] iff [R] and [S] are bisimilar.
    - [vn_collapse_bisimilar]: [vn_collapse x ≐ vn_collapse y] iff [ord_R x] and
      [ord_R y] are bisimilar.

    The second is where the analogy with [≤] is not literal.  [ord_R_round_trip]
    gives [wf_order_type (ord_R x) ≈ x], so [x ≤ y] is simulation of [ord_R x] by
    [ord_R y].  But [wf_order_type (ord_R x)] is [vn_collapse x], which is [x] only up to
    [≈], not [≐].  So bisimilarity of [ord_R x] and [ord_R y] is equality of the
    von Neumann collapses, which implies [x ≈ y] but is implied by it only given
    excluded middle ([ord_R_bisimilar_iff_EM]).  For example, the thin [2 = {{0}}]
    and the von Neumann [2 = {0, {0}}] have bisimilar [ord_R] relations but are
    not [≐] ([ord_R_bisimilar_not_ext_eq]). *)

Definition bisimulation {A B:Type} (R:A -> A -> Prop) (S:B -> B -> Prop)
  (F:A -> B -> Prop) : Prop :=
  simulation R S F /\ simulation S R (fun b a => F a b).

Definition bisimilar {A B:Type} (R:A -> A -> Prop) (S:B -> B -> Prop) : Prop :=
  exists F, bisimulation R S F /\ total F /\ total (fun b a => F a b).

(** Bisimilar relations simulate each other, so they have equivalent ordinals. *)
Lemma bisimilar_simulates {A B:Type} (R:A -> A -> Prop) (S:B -> B -> Prop) :
  bisimilar R S -> simulates R S /\ simulates S R.
Proof.
  intros [F [[H1 H2] [H3 H4]]]. split.
  - exists F; split; auto.
  - exists (fun b a => F a b); split; auto.
Qed.

(** A bisimulation relates elements with extensionally equal collapses. *)
Lemma bisimulation_collapse {A B:Type} (R:A -> A -> Prop) (S:B -> B -> Prop)
  (F:A -> B -> Prop) :
  bisimulation R S F ->
  forall a Ha b Hb, F a b -> wf_rank A R a Ha ≐ wf_rank B S b Hb.
Proof.
  intros [Hf Hbk] a Hacc. generalize Hacc. induction Hacc as [a _ IH].
  intros [Ha] b [Hb] Hab. simpl. split.
  - intros [a' Ha']. destruct (Hf a a' b Ha' Hab) as [b' [Hb' Fab']].
    exists (exist _ b' Hb'). simpl. eapply IH; eauto.
  - intros [b' Hb']. destruct (Hbk b b' a Hb' Hab) as [a' [Ha' Fab']].
    exists (exist _ a' Ha'). simpl. eapply IH; eauto.
Qed.

Lemma wf_order_type_bisimilar1 {A B:Type} (R:A -> A -> Prop) (S:B -> B -> Prop)
  (HR:well_founded R) (HS:well_founded S) :
  bisimilar R S -> wf_order_type R HR ≐ wf_order_type S HS.
Proof.
  intros [F [HF [Htot Honto]]].
  unfold wf_order_type, strictSupOrd. simpl. split.
  - intro a. destruct (Htot a) as [b Hab]. exists b.
    eapply bisimulation_collapse; eauto.
  - intro b. destruct (Honto b) as [a Hab]. exists a.
    eapply bisimulation_collapse; eauto.
Qed.

(** Extensionally equal collapses form a bisimulation. *)
Lemma collapse_bisimulation {A B:Type} (R:A -> A -> Prop) (S:B -> B -> Prop) :
  bisimulation R S (fun a b => exists Ha Hb, wf_rank A R a Ha ≐ wf_rank B S b Hb).
Proof.
  split.
  - intros a a' b Ha' [[Ha] [[Hb] Hab]]. simpl in Hab. destruct Hab as [Hf _].
    destruct (Hf (exist _ a' Ha')) as [[b' Hb'] Hcd]. simpl in Hcd.
    exists b'. split; [exact Hb' | ].
    exists (Ha a' Ha'), (Hb b' Hb'). exact Hcd.
  - intros b b' a Hb' [[Ha] [[Hb] Hab]]. simpl in Hab. destruct Hab as [_ Hg].
    destruct (Hg (exist _ b' Hb')) as [[a' Ha'] Hcd]. simpl in Hcd.
    exists a'. split; [exact Ha' | ].
    exists (Ha a' Ha'), (Hb b' Hb'). exact Hcd.
Qed.

Lemma wf_order_type_bisimilar2 {A B:Type} (R:A -> A -> Prop) (S:B -> B -> Prop)
  (HR:well_founded R) (HS:well_founded S) :
  wf_order_type R HR ≐ wf_order_type S HS -> bisimilar R S.
Proof.
  intro H. unfold wf_order_type, strictSupOrd in H. simpl in H. destruct H as [H1 H2].
  exists (fun a b => exists Ha Hb, wf_rank A R a Ha ≐ wf_rank B S b Hb).
  split; [ apply collapse_bisimulation | split ].
  - intro a. destruct (H1 a) as [b Hb]. exists b. exists (HR a), (HS b). exact Hb.
  - intro b. destruct (H2 b) as [a Ha]. exists a. exists (HR a), (HS b). exact Ha.
Qed.

(** Bisimilarity of well-founded relations is extensional equality of their
    ordinals, as simulation is [≤] ([wf_order_type_simulates]). *)
Theorem wf_order_type_bisimilar {A B:Type} (R:A -> A -> Prop) (S:B -> B -> Prop)
  (HR:well_founded R) (HS:well_founded S) :
  wf_order_type R HR ≐ wf_order_type S HS <-> bisimilar R S.
Proof.
  split; [ apply wf_order_type_bisimilar2 | apply wf_order_type_bisimilar1 ].
Qed.

(** The counterpart of [ord_R_simulates], with the von Neumann collapse
    [vn_collapse x = wf_order_type (ord_R x)] in place of [x]. *)
Theorem vn_collapse_bisimilar x y :
  vn_collapse x ≐ vn_collapse y <-> bisimilar (ord_R x) (ord_R y).
Proof. unfold vn_collapse. apply wf_order_type_bisimilar. Qed.

(** Bisimilar [ord_R] relations give equivalent ordinals. *)
Corollary bisimilar_ord_R_eq x y : bisimilar (ord_R x) (ord_R y) -> x ≈ y.
Proof.
  intro H. apply vn_collapse_ext_reflects, vn_collapse_bisimilar. exact H.
Qed.

(** The converse holds exactly when excluded middle does. *)
Theorem ord_R_bisimilar_iff_EM :
  (forall x y, x ≈ y -> bisimilar (ord_R x) (ord_R y)) <-> excluded_middle.
Proof.
  rewrite <- vn_collapse_ext_iff_EM. intuition.
  - apply vn_collapse_bisimilar. auto.
  - apply vn_collapse_ext_reflects; auto.
  - apply vn_collapse_bisimilar. apply H; auto.
Qed.

(** An example showing that bisimilarity of [ord_R] is strictly weaker than
    [≐].  The thin [2], which is [{{0}}], and the von Neumann [2], which is
    [{0, {0}}], have bisimilar [ord_R] relations: each node is [≈ 0] or [≈ 1],
    and the nodes of value [0] and of value [1] match.  But they are not [≐]. *)

Definition vn_two : Ord := ord bool (fun b => if b then 1 else 0).

Lemma two_not_ext_eq_vn_two : ~ 2 ≐ vn_two.
Proof.
  intros [_ H]. destruct (H false) as [a Ha]. simpl in Ha.
  destruct Ha as [Ha _]. destruct (Ha tt) as [b _]. destruct b.
Qed.

Lemma two_nodes_01 n :
  ord_transitive_closure_ord 2 n ≈ 0 \/ ord_transitive_closure_ord 2 n ≈ 1.
Proof.
  destruct n as [u|[u q]].
  - right. simpl. reflexivity.
  - simpl in q. destruct q as [u'|[u' r]].
    + left. simpl. reflexivity.
    + simpl in r. destruct r as [[]|[[] _]].
Qed.

Lemma vn_two_nodes_01 n :
  ord_transitive_closure_ord vn_two n ≈ 0 \/ ord_transitive_closure_ord vn_two n ≈ 1.
Proof.
  destruct n as [b|[b q]].
  - destruct b; [right|left]; simpl; reflexivity.
  - destruct b; simpl in q.
    + destruct q as [u|[u r]].
      * left. simpl. reflexivity.
      * simpl in r. destruct r as [[]|[[] _]].
    + destruct q as [[]|[[] _]].
Qed.

(** Among ordinals that are [≈ 0] or [≈ 1], [p < q] forces [p ≈ 0] and [q ≈ 1]. *)
Lemma lt_01 (p q:Ord) :
  (p ≈ 0 \/ p ≈ 1) -> (q ≈ 0 \/ q ≈ 1) -> p < q -> p ≈ 0 /\ q ≈ 1.
Proof.
  intros [Hp|Hp] [Hq|Hq] H.
  - exfalso. rewrite Hq in H. exact (zero_lt _ H).
  - split; assumption.
  - exfalso. rewrite Hq in H. exact (zero_lt _ H).
  - exfalso. rewrite Hp in H at 1. rewrite Hq in H. exact (ord_lt_irreflexive _ H).
Qed.

Theorem two_vn_two_ord_R_bisimilar : bisimilar (ord_R 2) (ord_R vn_two).
Proof.
  set (n0 := inr (existT _ tt (inl tt)) : ord_transitive_closure_type 2).
  set (m0 := inl false : ord_transitive_closure_type vn_two).
  assert (Hn0 : ord_transitive_closure_ord 2 n0 ≈ 0) by (subst n0; simpl; reflexivity).
  assert (Hm0 : ord_transitive_closure_ord vn_two m0 ≈ 0) by (subst m0; simpl; reflexivity).
  exists (fun a b => ord_transitive_closure_ord 2 a ≈ ord_transitive_closure_ord vn_two b).
  split; [split|split].
  - intros a a' b Ha' Hab. unfold ord_R in Ha'.
    destruct (lt_01 _ _ (two_nodes_01 a') (two_nodes_01 a) Ha') as [Ha'0 Ha1].
    exists m0. split.
    + unfold ord_R. rewrite Hm0. rewrite <- Hab. rewrite Ha1. apply succ_lt.
    + rewrite Hm0. exact Ha'0.
  - intros b b' a Hb' Hab. unfold ord_R in Hb'.
    destruct (lt_01 _ _ (vn_two_nodes_01 b') (vn_two_nodes_01 b) Hb') as [Hb'0 Hb1].
    exists n0. split.
    + unfold ord_R. rewrite Hn0. rewrite Hab. rewrite Hb1. apply succ_lt.
    + rewrite Hn0. symmetry. exact Hb'0.
  - intro a. destruct (two_nodes_01 a) as [H|H].
    + exists m0. rewrite Hm0. exact H.
    + exists (inl true : ord_transitive_closure_type vn_two). simpl. exact H.
  - intro b. destruct (vn_two_nodes_01 b) as [H|H].
    + exists n0. rewrite Hn0. symmetry. exact H.
    + exists (inl tt : ord_transitive_closure_type 2). simpl. symmetry. exact H.
Qed.

Theorem ord_R_bisimilar_not_ext_eq :
  exists x y, bisimilar (ord_R x) (ord_R y) /\ ~ x ≐ y.
Proof.
  exists 2, vn_two. split;
    [ exact two_vn_two_ord_R_bisimilar | exact two_not_ext_eq_vn_two ].
Qed.

(** ** The child graph of a tree, with its root as the point

    [ord_R x] presents the tree [x] by the order [<] between the values of its
    subtrees.  Aczel's presentation of a set is instead an accessible pointed graph:
    a graph with a point from which every node is reachable, where an edge means
    membership.  For a tree [x] this is the graph of positions in [x], with an edge
    from a position to each of its immediate children, and the root as the point.

    The two presentations have almost the same nodes, the positions of [x] being
    the nodes of [ord_R x] together with the root.  They differ in the relation.
    [ord_R x] relates [a] to [b] when [val a < val b], and since [<] is the plump
    order this holds whenever [val a] is [≤] a child of [val b], so it contains
    grandchildren and is transitive.  The child graph has only the child edges.

    - [≤] corresponds to simulation of the order presentation:
      [ord_R_simulates].
    - [≐] corresponds to bisimulation of the child graph, with the roots related:
      [ext_eq_pbisimilar].

    Bisimulation of the order presentation does not give [≐], because it cannot
    distinguish trees with the same transitive closure ([vn_collapse_bisimilar],
    [ord_R_bisimilar_not_ext_eq]).  The thin [2] and the von Neumann [2] are the
    example: [two_vn_two_ord_R_bisimilar] but [two_vn_two_not_pbisimilar]. *)

(** Positions in a tree: the root, or a position inside one of the children. *)
Fixpoint tree_pos (x:Ord) : Type :=
  match x with ord A f => (unit + {a:A & tree_pos (f a)})%type end.

Definition tree_root (x:Ord) : tree_pos x :=
  match x return tree_pos x with ord A f => inl tt end.

Fixpoint tree_val (x:Ord) : tree_pos x -> Ord :=
  match x as x' return tree_pos x' -> Ord with
  | ord A f => fun p =>
      match p with
      | inl _ => ord A f
      | inr (existT _ a p') => tree_val (f a) p'
      end
  end.

(** [tree_child x q p]: [q] is an immediate child of [p]. *)
Fixpoint tree_child (x:Ord) : tree_pos x -> tree_pos x -> Prop :=
  match x as x' return tree_pos x' -> tree_pos x' -> Prop with
  | ord A f => fun q p =>
      match p with
      | inl _ => exists a, q = inr (existT _ a (tree_root (f a)))
      | inr (existT _ a p') => exists q', q = inr (existT _ a q') /\ tree_child (f a) q' p'
      end
  end.

Lemma tree_val_root x : tree_val x (tree_root x) = x.
Proof. destruct x; reflexivity. Qed.

Lemma tree_child_wf x : well_founded (tree_child x).
Proof.
  induction x as [A f IH].
  assert (Hshift : forall a q', Acc (tree_child (f a)) q' ->
            Acc (tree_child (ord A f)) (inr (existT _ a q'))).
  { intros a q' Hq. induction Hq as [q' _ IHq]. constructor.
    intros r Hr. simpl in Hr. destruct Hr as [r' [-> Hc]]. apply IHq. exact Hc. }
  intro p. destruct p as [u|[a p']].
  - constructor. intros q Hq. simpl in Hq. destruct Hq as [a Hq]. subst q.
    apply Hshift. apply IH.
  - apply Hshift. apply IH.
Qed.

(** The collapse at a position inside child [a] agrees with the collapse in that child. *)
Lemma tree_shift A f a : forall p' H H',
  wf_rank _ (tree_child (ord A f)) (inr (existT _ a p')) H
  ≐ wf_rank _ (tree_child (f a)) p' H'.
Proof.
  intros p' H H'. revert H. generalize H'. induction H' as [p' H'acc IH].
  intros H'' H. destruct H'' as [H''acc]. destruct H as [Hacc]. simpl. split.
  - intros [q Hq]. simpl in Hq. destruct Hq as [q' [-> Hc]].
    exists (exist _ q' Hc). simpl. exact (IH q' Hc _ _).
  - intros [q' Hc].
    exists (exist _ (inr (existT _ a q')) (ex_intro _ q' (conj eq_refl Hc))). simpl. exact (IH q' Hc _ _).
Qed.

(** The collapse of the child graph at any position is the value there. *)
Lemma tree_collapse x : forall p H, wf_rank _ (tree_child x) p H ≐ tree_val x p.
Proof.
  induction x as [A f IH]. intros p H. destruct p as [u|[a p']].
  - destruct H as [H]. simpl. split.
    + intros [q Hq]. simpl in Hq. destruct Hq as [a Hq]. subst q. exists a. simpl.
      apply ext_eq_trans with
        (wf_rank _ (tree_child (f a)) (tree_root (f a)) (tree_child_wf (f a) _)).
      * apply tree_shift.
      * generalize (IH a (tree_root (f a)) (tree_child_wf (f a) _)). rewrite tree_val_root. auto.
    + intro a.
      exists (exist _ (inr (existT _ a (tree_root (f a)))) (ex_intro _ a eq_refl)). simpl.
      apply ext_eq_trans with
        (wf_rank _ (tree_child (f a)) (tree_root (f a)) (tree_child_wf (f a) _)).
      * apply tree_shift.
      * generalize (IH a (tree_root (f a)) (tree_child_wf (f a) _)). rewrite tree_val_root. auto.
  - simpl. apply ext_eq_trans with
      (wf_rank _ (tree_child (f a)) p' (tree_child_wf (f a) _)).
    + apply tree_shift.
    + apply IH.
Qed.

Lemma tree_collapse_root x :
  wf_rank _ (tree_child x) (tree_root x) (tree_child_wf x _) ≐ x.
Proof.
  generalize (tree_collapse x (tree_root x) (tree_child_wf x _)). rewrite tree_val_root. auto.
Qed.

(** Pointed bisimilarity: a bisimulation that relates the two points. *)
Definition pbisimilar {A B:Type} (R:A -> A -> Prop) (S:B -> B -> Prop) (a0:A) (b0:B) : Prop :=
  exists F, bisimulation R S F /\ F a0 b0.

Lemma pbisimilar_collapse {A B:Type} (R:A -> A -> Prop) (S:B -> B -> Prop) a0 b0 :
  pbisimilar R S a0 b0 -> forall Ha Hb, wf_rank A R a0 Ha ≐ wf_rank B S b0 Hb.
Proof.
  intros [F [HF Hab]] Ha Hb. eapply bisimulation_collapse; eauto.
Qed.

Lemma collapse_pbisimilar {A B:Type} (R:A -> A -> Prop) (S:B -> B -> Prop) a0 b0 Ha Hb :
  wf_rank A R a0 Ha ≐ wf_rank B S b0 Hb -> pbisimilar R S a0 b0.
Proof.
  intro H. exists (fun a b => exists Ha Hb, wf_rank A R a Ha ≐ wf_rank B S b Hb).
  split; [ apply collapse_bisimulation | exists Ha, Hb; exact H ].
Qed.

(** The pointed counterpart of [wf_order_type_bisimilar]. *)
Theorem wf_rank_pbisimilar {A B:Type} (R:A -> A -> Prop) (S:B -> B -> Prop)
  (HR:well_founded R) (HS:well_founded S) a0 b0 :
  (wf_rank A R a0 (HR a0)) ≐ (wf_rank B S b0 (HS b0)) <-> pbisimilar R S a0 b0.
Proof.
  split.
  - intro H. exact (collapse_pbisimilar R S a0 b0 (HR a0) (HS b0) H).
  - intro H. exact (pbisimilar_collapse R S a0 b0 H (HR a0) (HS b0)).
Qed.

(** Extensional equality of trees is bisimilarity of their child graphs, with the
    roots as points. *)
Theorem ext_eq_pbisimilar x y :
  x ≐ y <-> pbisimilar (tree_child x) (tree_child y) (tree_root x) (tree_root y).
Proof.
  split.
  - intro H. apply (collapse_pbisimilar _ _ _ _ (tree_child_wf x _) (tree_child_wf y _)).
    apply ext_eq_trans with x; [apply tree_collapse_root|].
    apply ext_eq_trans with y; [exact H | apply ext_eq_sym; apply tree_collapse_root].
  - intro H.
    apply ext_eq_trans with (wf_rank _ (tree_child x) (tree_root x) (tree_child_wf x _)).
    + apply ext_eq_sym. apply tree_collapse_root.
    + apply ext_eq_trans with (wf_rank _ (tree_child y) (tree_root y) (tree_child_wf y _)).
      * apply pbisimilar_collapse. exact H.
      * apply tree_collapse_root.
Qed.

(** The thin and the von Neumann [2] have bisimilar [ord_R] relations
    ([two_vn_two_ord_R_bisimilar]) but their child graphs are not pointed
    bisimilar. *)
Theorem two_vn_two_not_pbisimilar :
  ~ pbisimilar (tree_child 2) (tree_child vn_two) (tree_root 2) (tree_root vn_two).
Proof.
  intro H. apply two_not_ext_eq_vn_two. apply ext_eq_pbisimilar. exact H.
Qed.
