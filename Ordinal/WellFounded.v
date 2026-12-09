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


Lemma well_founded_iff_ind (A:Type) (R:A->A->Prop) :
  well_founded R <->
    (forall P:(A -> Prop),
        (forall x, (forall y, R y x -> P y) -> P x) ->
        (forall x, P x)).
Proof.
  split.
  - intros. apply (well_founded_induction H); auto.
  - intros. hnf. intro a.
    apply H. intros. apply Acc_intro; auto.
Qed.

(** Simulations are ways to describe the way that well-founded relations
    are related to one another. If `simulates R S`, then every decrease
    via the relation `R` can be mimiced by some correspnding decrease in the
    relation `S`.

    This notion of simulation is reflexive and transitive, and the wellf-foundedness
    of `S` implies well-foundeness of `R`. As we will show below, simulation
    of wellfounded relations plays the same role between relations as `<=` does
    between ordinals. There is likewise a related notion of domination of relations
    that mirrors the relation of `<` between ordinals. *)

Section simulates.
  Context {A B: Type}.
  Variable R: A -> A -> Prop.
  Variable S: B -> B -> Prop.

  Definition simulation (F: A -> B -> Prop) :=
    forall (a a':A) (b:B), R a' a -> F a b -> exists b', S b' b /\ F a' b'.

  Definition total (F: A -> B -> Prop) :=
    forall (a:A), exists (b:B), F a b.

  Definition has_dominator (F: A -> B -> Prop) :=
    exists b, forall a, exists b', S b' b /\ F a b'.

  Lemma simulation_Acc: forall F,
      simulation F ->
      forall b,
      Acc S b ->
      forall a,
        F a b ->
        Acc R a.
  Proof.
    intros F HF b Hb.
    induction Hb as [b Hacc Hind].
    intros a Hab.
    constructor; intros a' Ha'.
    destruct (HF a a' b) as [b' [Hb'1 Hb'2]]; auto.
    apply Hind with b'; auto.
  Qed.

  Definition simulates := exists F, simulation F /\ total F.

  Definition dominates := exists F, simulation F /\ has_dominator F.

  Lemma simulates_wf:
    simulates ->
    well_founded S ->
    well_founded R.
  Proof.
    intros [F [HF1 HF2]] Hwf.
    intro a.
    destruct (HF2 a) as [b Hb].
    apply simulation_Acc with F b; auto.
  Qed.

  Lemma dominates_simulates: dominates -> simulates.
  Proof.
    intros [F [HF1 HF2]].
    destruct HF2 as [b HF2].
    exists F; split; auto.
    hnf; intros.
    destruct (HF2 a) as [b' [Hb1 Hb2]].
    eauto.
  Qed.
End simulates.

Definition transitive_simulation
  {A B C:Type} (F: A -> B -> Prop) (G:B -> C -> Prop) : A -> C -> Prop :=
  fun a c => exists b, F a b /\ G b c.

Lemma transitive_is_simulation (A B C:Type) (F: A -> B -> Prop) (G:B -> C -> Prop)
  (R: A -> A -> Prop)
  (S: B -> B -> Prop)
  (T: C -> C -> Prop) :

  simulation R S F ->
  simulation S T G ->
  simulation R T (transitive_simulation F G).
Proof.
  intros HsimF HsimG.
  intros a a' c HR [b [HF HG]].
  destruct (HsimF a a' b HR HF) as [b' [HS HF2]].
  destruct (HsimG b b' c HS HG) as [c' [HT HG2]].
  exists c'; split; auto.
  hnf. exists b'. split; auto.
Qed.

Lemma simulates_refl (A:Type) (R:A -> A -> Prop): simulates R R.
Proof.
  exists (@eq A). split.
  - hnf. intros; subst; eauto.
  - hnf; intros. eauto.
Qed.

Lemma simulates_transitive (A B C:Type)
  (R: A -> A -> Prop)
  (S: B -> B -> Prop)
  (T: C -> C -> Prop) :
  simulates R S -> simulates S T -> simulates R T.
Proof.
  intros [F [HF1 HF2]] [G [HG1 HG2]].
  exists (transitive_simulation F G).
  split. eapply transitive_is_simulation; eauto.
  hnf; intros.
  destruct (HF2 a) as [b Hb].
  destruct (HG2 b) as [c Hc].
  exists c. exists b. split; auto.
Qed.

Lemma sim_dom_dom (A B C:Type)
  (R: A -> A -> Prop)
  (S: B -> B -> Prop)
  (T: C -> C -> Prop) :
  simulates R S -> dominates S T -> dominates R T.
Proof.
  intros [F [HF1 HF2]].
  intros [G [HG1 HG2]].
  exists (transitive_simulation F G). split.
  eapply transitive_is_simulation; eauto.
  destruct HG2 as [c H].
  hnf.
  exists c.
  intros a.
  destruct (HF2 a) as [b Hb].
  destruct (H b) as [c' [Hc1 Hc2]].
  exists c'. split; auto.
  hnf. eauto.
Qed.

Lemma dom_sim_dom (A B C:Type)
  (R: A -> A -> Prop)
  (S: B -> B -> Prop)
  (T: C -> C -> Prop) :
  dominates R S -> simulates S T -> dominates R T.
Proof.
  intros [F [HF1 HF2]].
  intros [G [HG1 HG2]].
  exists (transitive_simulation F G). split.
  eapply transitive_is_simulation; eauto.
  destruct HF2 as [b Hb].
  destruct (HG2 b) as [c Hc].
  exists c.
  intros a.
  destruct (Hb a) as [b' [Hb1 Hb2]].
  destruct (HG1 b b' c) as [c' [Hc1 Hc2]]; auto.
  exists c'; split; auto.
  hnf; eauto.
Qed.

Lemma dominates_transitive (A B C:Type)
  (R: A -> A -> Prop)
  (S: B -> B -> Prop)
  (T: C -> C -> Prop) :
  dominates R S -> dominates S T -> dominates R T.
Proof.
  intros.
  eapply dom_sim_dom; eauto.
  apply dominates_simulates; auto.
Qed.

Lemma dominates_wf_irreflexive (A:Type) (R: A -> A -> Prop):
  well_founded R ->
  dominates R R ->
  False.
Proof.
  intro Hwf.
  intros [F [HF1 HF2]].
  destruct HF2 as [a H].
  destruct (H a) as [a' [Ha1 Ha2]].
  clear H.
  revert a' Ha1 Ha2.
  induction a as [a Hinda] using (well_founded_induction Hwf).
  intros.
  destruct (HF1 a a' a') as [x [Hx1 Hx2]]; auto.
  apply (Hinda a' Ha1 x Hx1 Hx2).
Qed.

Definition rel_compose {A B C:Type} (R:A -> B -> Prop) (S:B -> C -> Prop) : A -> C -> Prop :=
  fun a c => exists b, R a b /\ S b c.

Section wf_self_simulation.
  Variable A:Type.
  Variable R:A -> A -> Prop.
  Variable F:A -> A -> Prop.

  Hypothesis F_refl: reflexive A F.
  Hypothesis F_sym: symmetric A F.
  Hypothesis F_trans: transitive A F.

  Hypothesis F_sim: simulation R R F.

  Lemma self_simulation_prefix: simulates (rel_compose F R) R.
  Proof.
    hnf. exists (fun b a => F a b). split.
    - hnf; simpl.
      intros a b c [d [H1 H2]] H3.
      destruct (F_sim a d c) as [q [H4 H5]]; auto.
      exists q; split; auto.
      apply F_sym.
      apply F_trans with d; auto.
    - hnf. eauto.
  Qed.

  Lemma self_simulation_suffix: simulates (rel_compose R F) R.
  Proof.
    hnf. exists F. split.
    - hnf; simpl. intros a b c [d [H1 H2]] H3.
      hnf in F_sim.
      destruct (F_sim d b c) as [q [H4 H5]]; auto.
      { apply F_trans with a; auto. }
      exists q; split; auto.
    - hnf. intro a. exists a. apply F_refl.
  Qed.

  Lemma self_simulation_prefix': simulates R (rel_compose R F).
  Proof.
    exists (@eq A); split.
    - hnf. intros; subst.
      exists a'. split; auto.
      hnf. exists b; auto.
    - hnf. intro a. exists a. auto.
  Qed.

  Lemma self_simulation_suffix': simulates R (rel_compose F R).
  Proof.
    exists (@eq A); split.
    - hnf. intros; subst.
      exists a'. split; auto.
      hnf. exists a'; split; auto.
    - hnf. intro a. exists a. auto.
  Qed.

  Hypothesis Hwf: well_founded R.

  Lemma wf_self_simulation_prefix: well_founded (rel_compose F R).
  Proof.
    apply simulates_wf with R; auto.
    apply self_simulation_prefix.
  Qed.

  Lemma wf_self_simulation_suffix: well_founded (rel_compose R F).
  Proof.
    apply simulates_wf with R; auto.
    apply self_simulation_suffix.
  Qed.
End wf_self_simulation.


(** * Well-founded relations generate ordinals *)

Section wf_ord.
  Variable A:Type.
  Variable R:A -> A -> Prop.

  Fixpoint mk_wf_ord (a:A) (X:Acc R a) : Ord :=
    match X with
    | Acc_intro _ H => ord { a':A | R a' a } (fun x => mk_wf_ord (proj1_sig x) (H _ (proj2_sig x)))
    end.

  Lemma wf_ord_Acc_irrelevant: forall a H1 H2, mk_wf_ord a H1 ≤ mk_wf_ord a H2.
  Proof.
    intros a Hacc. generalize Hacc. induction Hacc.
    intros [H1] [H2]; simpl.
    rewrite ord_le_unfold; intros [a' Ha']. simpl.
    rewrite ord_lt_unfold; exists (exist _ a' Ha'); simpl.
    apply H0; auto.
  Qed.

  Lemma mk_wf_ord_lt : forall a Ha a' Ha', R a' a -> mk_wf_ord a' Ha' < mk_wf_ord a Ha.
  Proof.
    intros a Ha. generalize Ha.
    induction Ha. intros.
    destruct Ha as [Ha]. simpl.
    rewrite ord_lt_unfold. simpl.
    exists (exist _ a' H1); simpl.
    apply wf_ord_Acc_irrelevant.
  Qed.

  Lemma mk_wf_ord_lt_trans : forall a Ha a' Ha', clos_trans _ R a' a -> mk_wf_ord a' Ha' < mk_wf_ord a Ha.
  Proof.
    intros.
    apply clos_trans_tn1 in H.
    induction H.
    - apply mk_wf_ord_lt; auto.
    - destruct Ha. simpl.
      rewrite ord_lt_unfold; simpl.
      exists (exist _ y H). simpl.
      apply ord_lt_le. apply IHclos_trans_n1.
  Qed.

  Lemma mk_wf_ord_le_trans : forall a Ha a' Ha', clos_refl_trans _ R a' a -> mk_wf_ord a' Ha' ≤ mk_wf_ord a Ha.
  Proof.
    intros. apply clos_rt_rtn1 in H. induction H.
    - apply wf_ord_Acc_irrelevant.
    - destruct Ha as [Ha].
      rewrite (IHclos_refl_trans_n1 (Ha y H)).
      apply ord_lt_le.
      apply mk_wf_ord_lt; auto.
  Qed.

  Hypothesis Hwf : well_founded R.
  Definition wf_ord_elt (a:A) : Ord := mk_wf_ord a (Hwf a).

  Lemma wf_ord_lt : forall a a', R a' a -> wf_ord_elt a' < wf_ord_elt a.
  Proof.
    unfold wf_ord_elt. intros a a' H.
    apply mk_wf_ord_lt; auto.
  Qed.

  Lemma wf_ord_lt_trans : forall a a', clos_trans _ R a' a -> wf_ord_elt a' < wf_ord_elt a.
  Proof.
    unfold wf_ord_elt. intros a a' H.
    apply mk_wf_ord_lt_trans; auto.
  Qed.

  Lemma wf_ord_le_trans : forall a a', clos_refl_trans _ R a' a -> wf_ord_elt a' ≤ wf_ord_elt a.
  Proof.
    unfold wf_ord_elt. intros a a' H.
    apply mk_wf_ord_le_trans; auto.
  Qed.

End wf_ord.

Definition wf_ord {A:Type} (R: A -> A -> Prop) (H:well_founded R) : Ord :=
  strictSupOrd (wf_ord_elt A R H).

Lemma wf_ord_proof_irr_le: forall A (R: A -> A -> Prop) H1 H2,
  wf_ord R H1 <= wf_ord R H2.
Proof.
  unfold wf_ord. intros.
  apply strict_sup_least. intro i.
  rewrite ord_lt_unfold. simpl. exists i.
  apply wf_ord_Acc_irrelevant.
Qed.

(** The ordinal generated by a well-founded relation depends only on the relation,
   not on the proof of well-foundedness. *)
Theorem wf_ord_proof_irr: forall A (R: A -> A -> Prop) H1 H2,
  wf_ord R H1 ≈ wf_ord R H2.
Proof.
  intros; split; apply wf_ord_proof_irr_le; auto.
Qed.

(** Universal property of the rank.  Since [strictSupOrd f ≈ supOrd (succ . f)]
    ([sup_succ_strict_sup]), the rank of [a] is the supremum of the successors
    of the ranks of its predecessors.  This is Taylor's plump rank
    (Intuitionistic Sets and Ordinals, Thm 7.10), here built as a tree name
    and so without the axiom of replacement.  It lies below every strictly
    monotone map into the ordinals, which is what makes it the right
    complexity measure for termination arguments. *)
Lemma wf_ord_elt_least {A:Type} (R:A -> A -> Prop) (Hwf:well_founded R) (f:A -> Ord) :
  (forall a a', R a' a -> f a' < f a) ->
  forall a, wf_ord_elt A R Hwf a ≤ f a.
Proof.
  intros Hf a. induction a as [a IH] using (well_founded_induction Hwf).
  unfold wf_ord_elt. generalize (Hwf a). intros [Hacc]. simpl.
  rewrite ord_le_unfold. simpl. intros [a' Ha'].
  apply ord_le_lt_trans with (f a'); [ | apply Hf; exact Ha' ].
  eapply ord_le_trans; [ apply wf_ord_Acc_irrelevant | apply IH; exact Ha' ].
Qed.

(** The height of a well-founded relation is the least ordinal strictly above
    all the ranks. *)
Lemma wf_ord_least {A:Type} (R:A -> A -> Prop) (Hwf:well_founded R) (z:Ord) :
  (forall a, wf_ord_elt A R Hwf a < z) -> wf_ord R Hwf ≤ z.
Proof. intro H. unfold wf_ord. apply strict_sup_least. exact H. Qed.

(** The ordinal generated by the strict order on natural numbers is omega. *)
Theorem wf_ord_lt_nat_omega : wf_ord lt Wf_nat.lt_wf ≈ ω.
Proof.
  split.
  - rewrite ord_le_unfold. simpl; intro i.
    rewrite ord_lt_unfold. simpl. exists i.
    unfold wf_ord_elt. generalize (Wf_nat.lt_wf i).
    induction i using (well_founded_induction Wf_nat.lt_wf); simpl.
    intros [Hacc]; simpl.
    rewrite ord_le_unfold; simpl.
    intros [j Hj]. simpl.
    rewrite H; auto.
    apply natOrdSize_increasing; auto.
  - rewrite ord_le_unfold; intro i.
    rewrite ord_lt_unfold.
    simpl. exists i.
    unfold wf_ord_elt.
    generalize (Wf_nat.lt_wf i).
    induction i; simpl; intros; auto with ord.
    apply succ_least.
    destruct a; simpl.
    rewrite ord_lt_unfold; simpl.
    exists (exist _ i (PeanoNat.Nat.lt_succ_diag_r i)); simpl.
    apply IHi.
Qed.

(** This next ordinal construction is called "transitive closure".
    It doesn't change the ordinal's strength (as measured by ≈),
    but makes it so that the carrier set of the ordinal contains all
    of the possible intermediate states you could reach by following
    paths, using this ordinal as the root.

    The purpose of this construction is roughly to generate a "small"
    type that corresponds to the set of all ordinals less than x.
    If we just tried to build the subset type { a:Ord | a < x }, this
    would be a "large" type and will cause universe inconsistencies
    if we try to use it in places where a small type is expected.
    This transitive closure construction strikes a delicate balance,
    allowing us to convince Coq that a suitable small type exists.

    The primary use of this construction is to demonstrate that
    every ordinal generates a well-founded relation on a small type
    (the ord_R relation below). This allows us to feed this WF relation
    back into the construction that generates ordinals from WF relations
    and show that the round-trip produces an equivalent ordinal.
*)

Fixpoint ord_transitive_closure_type (x:Ord) : Type :=
  match x with
  | ord A f => A + sigT (fun i:A => ord_transitive_closure_type (f i))
  end.

Fixpoint ord_transitive_closure_ord (x:Ord): ord_transitive_closure_type x -> Ord :=
  match x as x' return ord_transitive_closure_type x' -> Ord with
  | ord A f =>
      fun q =>
        match q with
        | inl i => f i
        | inr (existT _ i q') => ord_transitive_closure_ord (f i) q'
        end
  end.

Definition ord_transitive_closure (x:Ord): Ord :=
  ord (ord_transitive_closure_type x) (ord_transitive_closure_ord x).

Definition ord_transitive_closure_inj (x:Ord) : x -> ord_transitive_closure x :=
  match x as x' return x' -> ord_transitive_closure_type x' with
  | ord A f => fun i => inl i
  end.

Lemma ord_transitive_closure_inj_correct: forall (x:Ord) (i:x),
    ord_transitive_closure_inj x i ≈ i.
Proof.
  intros [A f]; simpl.
  intro; auto with ord.
Qed.

Fixpoint transitive_closure_collapse (x:Ord) :
  forall (i:ord_transitive_closure_type x) (j: ord_transitive_closure_ord x i),
    ord_transitive_closure_type x :=

  match x as x' return
        forall (i:ord_transitive_closure_type x') (j: ord_transitive_closure_ord x' i),
          ord_transitive_closure_type x' with
  | ord A f =>
      fun i =>
        match i as i' return
              forall (j: ord_transitive_closure_ord (ord A f) i'), ord_transitive_closure_type (ord A f)
        with
        | inl i => fun j => inr (existT _ i (ord_transitive_closure_inj (f i) j))
        | inr (existT _ i q') => fun j => inr (existT _ i (transitive_closure_collapse (f i) q' j) )
        end
  end.

Lemma transitive_closure_collapse_correct:
  forall (x:Ord) (i:ord_transitive_closure_type x) (j: ord_transitive_closure_ord x i),
    ord_transitive_closure_ord x (transitive_closure_collapse x i j) ≈ j.
Proof.
  induction x as [A f Hind].
  intros [i|[i q]]; simpl.
  - intros; apply ord_transitive_closure_inj_correct.
  - intros. apply Hind.
Qed.

Definition transitive_ordinal (x:Ord): Prop :=
  forall (i:x) (j:i), exists (k:x), k ≈ j.

Lemma ord_transitive_closure_transitive (x:Ord):
  transitive_ordinal (ord_transitive_closure x).
Proof.
  unfold transitive_ordinal.
  simpl in *; intros.
  exists (transitive_closure_collapse x i j).
  apply transitive_closure_collapse_correct.
Qed.

Lemma ord_transitive_closure_le1: forall (x:Ord), x <= ord_transitive_closure x.
Proof.
  intros [A f]; simpl.
  rewrite ord_le_unfold. intro i. simpl.
  rewrite ord_lt_unfold; simpl.
  exists (inl i); auto with ord.
Qed.

Lemma ord_transitive_closure_le2: forall (x:Ord), ord_transitive_closure x <= x.
Proof.
  induction x as [A f Hind]; simpl.
  rewrite ord_le_unfold. intros [i|[i q]]; simpl.
  - simpl; auto with ord.
  - rewrite ord_lt_unfold; simpl.
    exists i. simpl.
    transitivity (ord_transitive_closure (f i)); simpl; auto with ord.
    apply ord_lt_le. rewrite ord_lt_unfold; simpl.
    exists q. auto with ord.
Qed.

Lemma ord_transitive_closure_eq : forall (x:Ord), ord_transitive_closure x ≈ x.
Proof.
  intros; split.
  apply ord_transitive_closure_le2.
  apply ord_transitive_closure_le1.
Qed.

Lemma ord_transitive_closure_lt (x:Ord):
  forall j,
    j < x ->
    exists k:ord_transitive_closure x, j <= k.
Proof.
  intros.
  rewrite <- (ord_transitive_closure_eq x) in H.
  rewrite ord_lt_unfold in H.
  destruct H as [i Hi].
  exists i. auto.
Qed.


Definition ord_R (x:Ord) (a:ord_transitive_closure_type x) (b:ord_transitive_closure_type x): Prop :=
  ord_transitive_closure_ord x a < ord_transitive_closure_ord x b.

Lemma ord_R_well_founded x: well_founded (ord_R x).
  intro a.
  induction a using (size_induction (ord_transitive_closure x)).
  constructor. intros y HR.
  unfold ord_R in HR.
  apply H. auto.
Qed.

Lemma ord_R_le1: forall (x:Ord),
    x <= wf_ord (ord_R x) (ord_R_well_founded x).
Proof.
  intros x.
  rewrite (ord_transitive_closure_le1) at 1.
  rewrite ord_le_unfold. simpl. intro a.
  rewrite ord_lt_unfold; simpl. exists a.
  induction a as [a Hinda] using (size_induction (ord_transitive_closure x)).
  rewrite ord_le_unfold; intro q.
  destruct (ord_transitive_closure_transitive x a q) as [k Hk].
  rewrite <- Hk.
  rewrite (Hinda k); auto with ord.
  - apply wf_ord_lt. hnf.
    rewrite Hk. auto with ord.
  - rewrite Hk. auto with ord.
Qed.

Lemma ord_R_le2: forall (x:Ord),
    wf_ord (ord_R x) (ord_R_well_founded x) <= x.
Proof.
  intros x.
  transitivity (ord_transitive_closure x); [ | apply ord_transitive_closure_eq ].
  rewrite ord_le_unfold. simpl. intro a.
  rewrite ord_lt_unfold; simpl. exists a.
  unfold wf_ord_elt.
  generalize (ord_R_well_founded x a).
  induction a as [a Hinda] using (size_induction (ord_transitive_closure x)).
  intros [Hacc]; simpl.
  rewrite ord_le_unfold; simpl.
  intros [q Hq]; simpl.
  unfold ord_R in Hq.
  rewrite Hinda; auto with ord.
Qed.

Lemma ord_R_simulates1: forall (x y: Ord),
    x <= y ->
    simulates (ord_R x) (ord_R y).
Proof.
  intros. red. simpl.
  exists (fun a b => ord_transitive_closure_ord x a <= ord_transitive_closure_ord y b).
  split.
  - hnf; simpl; intros.
    unfold ord_R in *.
    assert (H2: ord_transitive_closure_ord x a' < ord_transitive_closure_ord y b).
    { apply ord_lt_le_trans with (ord_transitive_closure_ord x a); auto. }
    rewrite ord_lt_unfold in H2.
    destruct H2 as [q Hq].
    destruct (ord_transitive_closure_transitive y b q) as [b' Hb'].
    exists b'; split; rewrite Hb'; auto with ord.
  - hnf; simpl; intros.
    assert (ord_transitive_closure x <= ord_transitive_closure y).
    { repeat rewrite ord_transitive_closure_eq; auto. }
    rewrite ord_le_unfold in H0.
    specialize (H0 a).
    rewrite ord_lt_unfold in H0. auto.
Qed.

Lemma ord_R_simulates2: forall (x y:Ord),
    simulates (ord_R x) (ord_R y) ->
    x <= y.
Proof.
  intros x y [F [HF1 HF2]].
  cut (ord_transitive_closure x <= ord_transitive_closure y).
  { repeat rewrite ord_transitive_closure_eq; auto. }
  hnf in HF1. unfold ord_R in HF1.
  rewrite ord_le_unfold. intro a.
  destruct (HF2 a) as [b Hb].
  rewrite ord_lt_unfold. exists b.
  clear HF2.
  revert b Hb.
  induction a as [a Hind] using size_induction.
  intros b Hb.
  rewrite ord_le_unfold; intro q.
  destruct (ord_transitive_closure_transitive x a q) as [k Hk].
  destruct (HF1 a k b) as [b' [Hb'1 Hb'2]]; auto.
  - rewrite Hk. auto with ord.
  - rewrite <- Hk.
    rewrite Hind with (b:=b'); auto with ord.
    rewrite Hk; auto with ord.
Qed.

Lemma ord_R_dominates1: forall (x y: Ord),
    x < y ->
    dominates (ord_R x) (ord_R y).
Proof.
  intros x y H.
  exists (fun a b => ord_transitive_closure_ord x a <= ord_transitive_closure_ord y b).
  split.
  - hnf; simpl; intros.
    unfold ord_R in *.
    assert (H2: ord_transitive_closure_ord x a' < ord_transitive_closure_ord y b).
    { apply ord_lt_le_trans with (ord_transitive_closure_ord x a); auto. }
    rewrite ord_lt_unfold in H2.
    destruct H2 as [q Hq].
    destruct (ord_transitive_closure_transitive y b q) as [b' Hb'].
    exists b'; split; rewrite Hb'; auto with ord.
  - hnf; simpl; intros.
    assert (ord_transitive_closure x < ord_transitive_closure y).
    { repeat rewrite ord_transitive_closure_eq; auto. }
    rewrite ord_lt_unfold in H0.
    destruct H0 as [b Hb].
    exists b. intros.
    rewrite ord_le_unfold in Hb.
    specialize (Hb a).
    rewrite ord_lt_unfold in Hb.
    destruct Hb as [q Hq].
    destruct (ord_transitive_closure_transitive y b q) as [b' Hb'].
    exists b'. split.
    hnf. rewrite Hb'. auto with ord.
    rewrite Hb'; auto.
Qed.

Lemma ord_R_dominates2: forall (x y: Ord),
    dominates (ord_R x) (ord_R y) ->
    x < y.
Proof.
  intros x y [F [HF1 HF2]].
  cut (ord_transitive_closure x < ord_transitive_closure y).
  { repeat rewrite ord_transitive_closure_eq; auto. }
  hnf in HF1. unfold ord_R in HF1.
  destruct HF2 as [b Hb].
  rewrite ord_lt_unfold. exists b.
  rewrite ord_le_unfold. intro a.
  destruct (Hb a) as [b' [Hb1 Hb2]].
  hnf in Hb1.
  apply ord_le_lt_trans with (ord_transitive_closure_ord y b'); auto.
  clear -HF1 Hb2.
  revert b' Hb2.
  induction a as [a Hind] using size_induction.
  intros b Hb.
  rewrite ord_le_unfold; intro q.
  destruct (ord_transitive_closure_transitive x a q) as [k Hk].
  destruct (HF1 a k b) as [b' [Hb'1 Hb'2]]; auto.
  - rewrite Hk. auto with ord.
  - rewrite <- Hk.
    rewrite Hind with (b':=b'); auto with ord.
    rewrite Hk; auto with ord.
Qed.


Lemma ord_R_simulates: forall x y, x <= y <-> simulates (ord_R x) (ord_R y).
Proof.
  intuition.
  apply ord_R_simulates1; auto.
  apply ord_R_simulates2; auto.
Qed.

Lemma ord_R_dominates: forall x y, x < y <-> dominates (ord_R x) (ord_R y).
Proof.
  intuition.
  apply ord_R_dominates1; auto.
  apply ord_R_dominates2; auto.
Qed.

Lemma wf_ord_simulates1:
  forall A B
    (R:A -> A -> Prop)
    (S:B -> B -> Prop)
    (HR: well_founded R)
    (HS: well_founded S),
    simulates R S -> wf_ord R HR <= wf_ord S HS.
Proof.
  intros A B R S HR HS [F [HF1 HF2]].
  unfold wf_ord.
  rewrite ord_le_unfold; simpl; intro a.
  rewrite ord_lt_unfold; simpl.
  destruct (HF2 a) as [b Hb].
  exists b.
  unfold wf_ord_elt.
  generalize (HR a) (HS b).
  intro Hacc.
  revert b Hb.
  induction a as [a Hind] using (well_founded_induction HR).
  destruct Hacc as [Hacc]; simpl.
  intros.
  rewrite ord_le_unfold. simpl.
  intros [a' Ha']; simpl.
  destruct (HF1 a a' b) as [b' [Hb'1 Hb'2]]; auto.
  destruct a0 as [a0].
  rewrite (Hind a') with (b:=b') (a:=a0 b' Hb'1); auto.
  rewrite ord_lt_unfold; simpl.
  exists (exist _  b' Hb'1); simpl.
  auto with ord.
Qed.

Lemma wf_ord_simulates2:
  forall A B
    (R:A -> A -> Prop)
    (S:B -> B -> Prop)
    (HR: well_founded R)
    (HS: well_founded S),
    wf_ord R HR <= wf_ord S HS ->
    simulates R S.
Proof.
  intros A B R S HR HS H.
  hnf.
  exists (fun a b => exists Ha, exists Hb,
              mk_wf_ord A R a Ha <= mk_wf_ord B S b Hb).
  split.
  - hnf; simpl.
    intros a a' b Hr [[Ha] [[Hb] HF]].
    simpl in *.
    rewrite ord_le_unfold in HF. simpl in HF.
    specialize (HF (exist _ a' Hr)); simpl in HF.
    rewrite ord_lt_unfold in HF.
    destruct HF as [[b' Hs] HF]. simpl in *.
    exists b'; split; eauto.
  - hnf. intros.
    unfold wf_ord in H; simpl in H.
    rewrite ord_le_unfold in H. simpl in H.
    specialize (H a).
    rewrite ord_lt_unfold in H. simpl in H.
    destruct H as [b Hb].
    exists b.
    exists (HR a).
    exists (HS b).
    auto.
Qed.

Lemma wf_ord_dominates1:
  forall A B
    (R:A -> A -> Prop)
    (S:B -> B -> Prop)
    (HR: well_founded R)
    (HS: well_founded S),
    dominates R S -> wf_ord R HR < wf_ord S HS.
Proof.
  intros A B R S HR HS [F [HF1 HF2]].
  unfold wf_ord.
  destruct HF2 as [b Hb].
  rewrite ord_lt_unfold. simpl. exists b.
  apply strict_sup_least; intro a.
  destruct (Hb a) as [b' [Hb1 Hb2]].
  rewrite ord_lt_unfold. unfold wf_ord_elt. simpl.
  destruct (HS b) as [Haccb]. simpl.
  exists (exist _ b' Hb1). simpl.
  generalize (HR a) (Haccb b' Hb1).
  intros HaccR HaccS.
  revert HaccR HaccS.
  clear -HF1 Hb2 HR.
  revert b' Hb2.
  induction a as [a Hind] using (well_founded_induction HR).
  intros b Hb [HaccR] [HaccS].
  rewrite ord_le_unfold. simpl.
  intros [a' Ha']; simpl.
  destruct (HF1 a a' b) as [b' [Hb'1 Hb'2]]; auto.
  rewrite (Hind a') with (b':=b') (HaccS:=HaccS b' Hb'1); auto.
  rewrite ord_lt_unfold; simpl.
  exists (exist _  b' Hb'1); simpl.
  auto with ord.
Qed.

Lemma wf_ord_dominates2:
  forall A B
    (R:A -> A -> Prop)
    (S:B -> B -> Prop)
    (HR: well_founded R)
    (HS: well_founded S),
    wf_ord R HR < wf_ord S HS ->
    dominates R S.
Proof.
  intros A B R S HR HS H.
  hnf.
  exists (fun a b => exists Ha, exists Hb,
              mk_wf_ord A R a Ha <= mk_wf_ord B S b Hb).
  split.
  - hnf; simpl.
    intros a a' b Hr [[Ha] [[Hb] HF]].
    simpl in *.
    rewrite ord_le_unfold in HF. simpl in HF.
    specialize (HF (exist _ a' Hr)); simpl in HF.
    rewrite ord_lt_unfold in HF.
    destruct HF as [[b' Hs] HF]. simpl in *.
    exists b'; split; eauto.
  - hnf. unfold wf_ord in H.
    rewrite ord_lt_unfold in H. simpl in H.
    destruct H as [b Hb].
    exists b.
    intro a.
    rewrite ord_le_unfold in Hb.
    specialize (Hb a).
    rewrite ord_lt_unfold in Hb.
    unfold wf_ord_elt in Hb.
    destruct (HS b). simpl in *.
    destruct Hb as [[b' Hb1] Hb2]. simpl in *.
    exists b'. split; auto.
    eauto.
Qed.

Lemma wf_ord_simulates:
  forall A B
    (R:A -> A -> Prop)
    (S:B -> B -> Prop)
    (HR: well_founded R)
    (HS: well_founded S),
    wf_ord R HR <= wf_ord S HS <-> simulates R S.
Proof.
  intros; split.
  apply wf_ord_simulates2.
  apply wf_ord_simulates1.
Qed.

Lemma wf_ord_dominates:
  forall A B
    (R:A -> A -> Prop)
    (S:B -> B -> Prop)
    (HR: well_founded R)
    (HS: well_founded S),
    wf_ord R HR < wf_ord S HS <-> dominates R S.
Proof.
  intros; split.
  apply wf_ord_dominates2.
  apply wf_ord_dominates1.
Qed.

Theorem ordinal_simulations:
  (forall (x y:Ord),
      x <= y <-> simulates (ord_R x) (ord_R y)) /\
  (forall A B
    (R:A -> A -> Prop)
    (S:B -> B -> Prop)
    (HR: well_founded R)
    (HS: well_founded S),
      wf_ord R HR <= wf_ord S HS <-> simulates R S).
Proof.
  split. apply ord_R_simulates. apply wf_ord_simulates.
Qed.

Theorem ordinal_dominations:
  (forall (x y:Ord),
      x < y <-> dominates (ord_R x) (ord_R y)) /\
  (forall A B
    (R:A -> A -> Prop)
    (S:B -> B -> Prop)
    (HR: well_founded R)
    (HS: well_founded S),
      wf_ord R HR < wf_ord S HS <-> dominates R S).
Proof.
  split. apply ord_R_dominates. apply wf_ord_dominates.
Qed.

Theorem ord_R_round_trip: forall (x:Ord),
    wf_ord (ord_R x) (ord_R_well_founded x) ≈ x.
Proof.
  intros; split.
  apply ord_R_le2.
  apply ord_R_le1.
Qed.

Theorem simulates_round_trip1:
  forall A (R:A -> A -> Prop) (HR: well_founded R),
    simulates R (ord_R (wf_ord R HR)).
Proof.
  intros A R HR. simpl.
  hnf. exists (fun a b => inl a = b). split.
  - hnf; simpl; intros; subst.
    exists (inl _ a'); simpl. split; auto.
    red. simpl.
    apply wf_ord_lt; auto.
  - hnf; simpl; intros.
    exists (inl a); auto.
Qed.

Theorem simulates_round_trip2:
  forall A (R: A -> A -> Prop) (HR: well_founded R),
    simulates (ord_R (wf_ord R HR)) R.
Proof.
  intros A R HR.
  hnf. simpl. unfold wf_ord_elt.

  exists (fun a b =>
            match a with
            | inl x => mk_wf_ord A R x (HR x) <= mk_wf_ord A R b (HR b)
            | inr (existT _ i q) => ord_transitive_closure_ord (mk_wf_ord A R i (HR i)) q <= mk_wf_ord A R b (HR b)
            end).
  split.
  - hnf; simpl.
    intros a a' b Ha Hab.
    destruct a as [a|[a q]]; simpl in *.
    + hnf in Ha. simpl in *.
      destruct a' as [a'|[a' q]].
      * unfold wf_ord_elt in *.
        rewrite Hab in Ha.
        destruct (HR b); simpl in *.
        rewrite ord_lt_unfold in Ha. simpl in Ha.
        destruct Ha as [[b' Hb'] Ha]. simpl in *.
        exists b'; split; auto.
        rewrite Ha.
        apply wf_ord_Acc_irrelevant; auto.
      * unfold wf_ord_elt in Ha.
        rewrite Hab in Ha.
        rewrite ord_lt_unfold in Ha.
        destruct (HR b); simpl in *.
        destruct Ha as [[b' Hb'] Ha]. simpl in *.
        exists b'; split; auto.
        rewrite Ha.
        apply wf_ord_Acc_irrelevant.
    + unfold ord_R in Ha. simpl in Ha.
      destruct a' as [a'|[a' q']].
      * simpl in *. rewrite Hab in Ha.
        rewrite ord_lt_unfold in Ha.
        destruct (HR b). simpl in *.
        destruct Ha as [[b' Hb'] Ha]. simpl in *.
        exists b'; split; auto.
        rewrite Ha.
        apply wf_ord_Acc_irrelevant.
      * rewrite Hab in Ha.
        destruct (HR b); simpl in *.
        rewrite ord_lt_unfold in Ha.
        destruct Ha as [[b' Hb'] Ha].
        simpl in *.
        exists b'. split; auto.
        rewrite Ha.
        apply wf_ord_Acc_irrelevant.
  - hnf; simpl.
    intros [i|[i q]]; eauto.
    exists i. auto with ord.
    destruct (HR i); simpl in *.
    destruct q as [[a' Ha']|[[a' Ha'] q']]; auto.
    + simpl.
      exists a'.
      apply wf_ord_Acc_irrelevant.
    + simpl in *.
      exists a'.
      transitivity (ord_transitive_closure (mk_wf_ord A R a' (a a' Ha'))).
      apply ord_lt_le. rewrite ord_lt_unfold; simpl. exists q'.
      auto with ord.
      rewrite ord_transitive_closure_eq.
      apply wf_ord_Acc_irrelevant.
Qed.

(** * The extensional collapse of the transitive closure

    Read as an Aczel set, an ordinal tree has its own extensional equality
    [ext_eq] (hereditary bisimulation), which is finer than [≈]: [≈]
    identifies trees of equal rank.  The round trip [wf_ord (ord_R x)] is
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

Lemma ext_eq_intro (x y:Ord) :
  (forall i:x, exists j:y, x i ≐ y j) ->
  (forall j:y, exists i:x, x i ≐ y j) ->
  x ≐ y.
Proof. destruct x, y; simpl; auto. Qed.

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

Definition vn_collapse (x:Ord) : Ord := wf_ord (ord_R x) (ord_R_well_founded x).

Lemma ord_R_elt_eq x a :
  wf_ord_elt _ (ord_R x) (ord_R_well_founded x) a ≈ ord_transitive_closure_ord x a.
Proof.
  unfold wf_ord_elt.
  generalize (ord_R_well_founded x a).
  induction a as [a Hinda] using (size_induction (ord_transitive_closure x)).
  intros [Hacc]; split.
  - simpl. rewrite ord_le_unfold; simpl.
    intros [q Hq]; simpl.
    unfold ord_R in Hq.
    apply ord_le_lt_trans with (ord_transitive_closure_ord x q); auto.
    apply Hinda; auto.
  - rewrite ord_le_unfold; intro q.
    destruct (ord_transitive_closure_transitive x a q) as [k Hk].
    simpl. rewrite ord_lt_unfold; simpl.
    assert (Hka : ord_R x k a).
    { unfold ord_R. rewrite Hk. apply (index_lt (ord_transitive_closure_ord x a)). }
    exists (exist _ k Hka); simpl.
    rewrite <- Hk.
    apply Hinda.
    exact Hka.
Qed.

Lemma vn_collapse_ext_reflects x y :
  vn_collapse x ≐ vn_collapse y -> x ≈ y.
Proof.
  intro H. apply ext_eq_ord_eq in H. unfold vn_collapse in H.
  rewrite (ord_R_round_trip x), (ord_R_round_trip y) in H. exact H.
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
  generalize (H y 2 Hy). unfold vn_collapse, wf_ord, strictSupOrd. simpl ext_eq.
  intros [H1 _].
  destruct (H1 (inl false)) as [b Hb].
  apply ext_eq_ord_eq in Hb.
  assert (Hb' : s ≈ ord_transitive_closure_ord 2 b).
  { transitivity (wf_ord_elt _ (ord_R y) (ord_R_well_founded y) (inl false)).
    - symmetry. exact (ord_R_elt_eq y (inl false)).
    - transitivity (wf_ord_elt _ (ord_R 2) (ord_R_well_founded 2) b).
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

  Lemma mk_wf_ord_ord_R_ext x y :
    forall a b Ha Hb,
      ord_transitive_closure_ord x a ≈ ord_transitive_closure_ord y b ->
      mk_wf_ord _ (ord_R x) a Ha ≐ mk_wf_ord _ (ord_R y) b Hb.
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
    intro Hxy. unfold vn_collapse, wf_ord, strictSupOrd. simpl ext_eq. split.
    - intro a.
      destruct (tc_realizes y (ord_transitive_closure_ord x a)) as [k Hk].
      { apply ord_lt_le_trans with x; [| apply Hxy].
        apply ord_lt_le_trans with (ord_transitive_closure x);
          [apply (index_lt (ord_transitive_closure x)) | apply ord_transitive_closure_le2]. }
      exists k. unfold wf_ord_elt.
      apply mk_wf_ord_ord_R_ext. symmetry. exact Hk.
    - intro b.
      destruct (tc_realizes x (ord_transitive_closure_ord y b)) as [k Hk].
      { apply ord_lt_le_trans with y; [| apply Hxy].
        apply ord_lt_le_trans with (ord_transitive_closure y);
          [apply (index_lt (ord_transitive_closure y)) | apply ord_transitive_closure_le2]. }
      exists k. unfold wf_ord_elt.
      apply mk_wf_ord_ord_R_ext. exact Hk.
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

(** The collapse respects [≈] exactly when excluded middle holds. *)
Theorem vn_collapse_ext_iff_EM :
  (forall x y, x ≈ y -> vn_collapse x ≐ vn_collapse y) <-> excluded_middle.
Proof.
  split; [ apply vn_collapse_ext_EM
         | intros EM x y Hxy; exact (vn_collapse_ext_classical EM x y Hxy) ].
Qed.

(** * Bisimulation of relations

    Simulation of well-founded relations plays the role of [≤] between
    ordinals: [wf_ord_simulates] relates [≤] on the ordinals of two relations to
    simulation of the relations, and [ord_R_simulates] relates [≤] on ordinals to
    simulation of their relations [ord_R].  Bisimulation plays the same role
    for extensional equality [≐].  A relation [F] is a bisimulation when it is a
    simulation in both directions.  Two relations are bisimilar when there is a
    bisimulation that is total and onto, so that it relates every element of each
    relation to some element of the other.

    - [wf_ord_bisimilar]: [wf_ord R ≐ wf_ord S] iff [R] and [S] are bisimilar.
    - [vn_collapse_bisimilar]: [vn_collapse x ≐ vn_collapse y] iff [ord_R x] and
      [ord_R y] are bisimilar.

    The second is where the analogy with [≤] is not literal.  [ord_R_round_trip]
    gives [wf_ord (ord_R x) ≈ x], so [x ≤ y] is simulation of [ord_R x] by
    [ord_R y].  But [wf_ord (ord_R x)] is [vn_collapse x], which is [x] only up to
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
  forall a Ha b Hb, F a b -> mk_wf_ord A R a Ha ≐ mk_wf_ord B S b Hb.
Proof.
  intros [Hf Hbk] a Hacc. generalize Hacc. induction Hacc as [a _ IH].
  intros [Ha] b [Hb] Hab. simpl. split.
  - intros [a' Ha']. destruct (Hf a a' b Ha' Hab) as [b' [Hb' Fab']].
    exists (exist _ b' Hb'). simpl. eapply IH; eauto.
  - intros [b' Hb']. destruct (Hbk b b' a Hb' Hab) as [a' [Ha' Fab']].
    exists (exist _ a' Ha'). simpl. eapply IH; eauto.
Qed.

Lemma wf_ord_bisimilar1 {A B:Type} (R:A -> A -> Prop) (S:B -> B -> Prop)
  (HR:well_founded R) (HS:well_founded S) :
  bisimilar R S -> wf_ord R HR ≐ wf_ord S HS.
Proof.
  intros [F [HF [Htot Honto]]].
  unfold wf_ord, strictSupOrd. simpl. split.
  - intro a. destruct (Htot a) as [b Hab]. exists b. unfold wf_ord_elt.
    eapply bisimulation_collapse; eauto.
  - intro b. destruct (Honto b) as [a Hab]. exists a. unfold wf_ord_elt.
    eapply bisimulation_collapse; eauto.
Qed.

(** Extensionally equal collapses form a bisimulation. *)
Lemma collapse_bisimulation {A B:Type} (R:A -> A -> Prop) (S:B -> B -> Prop) :
  bisimulation R S (fun a b => exists Ha Hb, mk_wf_ord A R a Ha ≐ mk_wf_ord B S b Hb).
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

Lemma wf_ord_bisimilar2 {A B:Type} (R:A -> A -> Prop) (S:B -> B -> Prop)
  (HR:well_founded R) (HS:well_founded S) :
  wf_ord R HR ≐ wf_ord S HS -> bisimilar R S.
Proof.
  intro H. unfold wf_ord, strictSupOrd in H. simpl in H. destruct H as [H1 H2].
  exists (fun a b => exists Ha Hb, mk_wf_ord A R a Ha ≐ mk_wf_ord B S b Hb).
  split; [ apply collapse_bisimulation | split ].
  - intro a. destruct (H1 a) as [b Hb]. exists b. exists (HR a), (HS b). exact Hb.
  - intro b. destruct (H2 b) as [a Ha]. exists a. exists (HR a), (HS b). exact Ha.
Qed.

(** Bisimilarity of well-founded relations is extensional equality of their
    ordinals, as simulation is [≤] ([wf_ord_simulates]). *)
Theorem wf_ord_bisimilar {A B:Type} (R:A -> A -> Prop) (S:B -> B -> Prop)
  (HR:well_founded R) (HS:well_founded S) :
  wf_ord R HR ≐ wf_ord S HS <-> bisimilar R S.
Proof.
  split; [ apply wf_ord_bisimilar2 | apply wf_ord_bisimilar1 ].
Qed.

(** The counterpart of [ord_R_simulates], with the von Neumann collapse
    [vn_collapse x = wf_ord (ord_R x)] in place of [x]. *)
Theorem vn_collapse_bisimilar x y :
  vn_collapse x ≐ vn_collapse y <-> bisimilar (ord_R x) (ord_R y).
Proof. unfold vn_collapse. apply wf_ord_bisimilar. Qed.

(** Bisimilar [ord_R] relations give equivalent ordinals. *)
Corollary bisimilar_ord_R_eq x y : bisimilar (ord_R x) (ord_R y) -> x ≈ y.
Proof.
  intro H. apply vn_collapse_ext_reflects, vn_collapse_bisimilar. exact H.
Qed.

(** The converse holds exactly when excluded middle does. *)
Theorem ord_R_bisimilar_iff_EM :
  (forall x y, x ≈ y -> bisimilar (ord_R x) (ord_R y)) <-> excluded_middle.
Proof.
  rewrite <- vn_collapse_ext_iff_EM. split; intros H x y Hxy.
  - apply vn_collapse_bisimilar. apply H. exact Hxy.
  - apply vn_collapse_bisimilar. apply H. exact Hxy.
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
  mk_wf_ord _ (tree_child (ord A f)) (inr (existT _ a p')) H
  ≐ mk_wf_ord _ (tree_child (f a)) p' H'.
Proof.
  intros p' H H'. revert H. generalize H'. induction H' as [p' H'acc IH].
  intros H'' H. destruct H'' as [H''acc]. destruct H as [Hacc]. simpl. split.
  - intros [q Hq]. simpl in Hq. destruct Hq as [q' [-> Hc]].
    exists (exist _ q' Hc). simpl. exact (IH q' Hc _ _).
  - intros [q' Hc].
    exists (exist _ (inr (existT _ a q')) (ex_intro _ q' (conj eq_refl Hc))). simpl. exact (IH q' Hc _ _).
Qed.

(** The collapse of the child graph at any position is the value there. *)
Lemma tree_collapse x : forall p H, mk_wf_ord _ (tree_child x) p H ≐ tree_val x p.
Proof.
  induction x as [A f IH]. intros p H. destruct p as [u|[a p']].
  - destruct H as [H]. simpl. split.
    + intros [q Hq]. simpl in Hq. destruct Hq as [a Hq]. subst q. exists a. simpl.
      apply ext_eq_trans with
        (mk_wf_ord _ (tree_child (f a)) (tree_root (f a)) (tree_child_wf (f a) _)).
      * apply tree_shift.
      * generalize (IH a (tree_root (f a)) (tree_child_wf (f a) _)). rewrite tree_val_root. auto.
    + intro a.
      exists (exist _ (inr (existT _ a (tree_root (f a)))) (ex_intro _ a eq_refl)). simpl.
      apply ext_eq_trans with
        (mk_wf_ord _ (tree_child (f a)) (tree_root (f a)) (tree_child_wf (f a) _)).
      * apply tree_shift.
      * generalize (IH a (tree_root (f a)) (tree_child_wf (f a) _)). rewrite tree_val_root. auto.
  - simpl. apply ext_eq_trans with
      (mk_wf_ord _ (tree_child (f a)) p' (tree_child_wf (f a) _)).
    + apply tree_shift.
    + apply IH.
Qed.

Lemma tree_collapse_root x :
  mk_wf_ord _ (tree_child x) (tree_root x) (tree_child_wf x _) ≐ x.
Proof.
  generalize (tree_collapse x (tree_root x) (tree_child_wf x _)). rewrite tree_val_root. auto.
Qed.

(** Pointed bisimilarity: a bisimulation that relates the two points. *)
Definition pbisimilar {A B:Type} (R:A -> A -> Prop) (S:B -> B -> Prop) (a0:A) (b0:B) : Prop :=
  exists F, bisimulation R S F /\ F a0 b0.

Lemma pbisimilar_collapse {A B:Type} (R:A -> A -> Prop) (S:B -> B -> Prop) a0 b0 :
  pbisimilar R S a0 b0 -> forall Ha Hb, mk_wf_ord A R a0 Ha ≐ mk_wf_ord B S b0 Hb.
Proof.
  intros [F [HF Hab]] Ha Hb. eapply bisimulation_collapse; eauto.
Qed.

Lemma collapse_pbisimilar {A B:Type} (R:A -> A -> Prop) (S:B -> B -> Prop) a0 b0 Ha Hb :
  mk_wf_ord A R a0 Ha ≐ mk_wf_ord B S b0 Hb -> pbisimilar R S a0 b0.
Proof.
  intro H. exists (fun a b => exists Ha Hb, mk_wf_ord A R a Ha ≐ mk_wf_ord B S b Hb).
  split; [ apply collapse_bisimulation | exists Ha, Hb; exact H ].
Qed.

(** The pointed counterpart of [wf_ord_bisimilar]. *)
Theorem wf_ord_elt_pbisimilar {A B:Type} (R:A -> A -> Prop) (S:B -> B -> Prop)
  (HR:well_founded R) (HS:well_founded S) a0 b0 :
  wf_ord_elt A R HR a0 ≐ wf_ord_elt B S HS b0 <-> pbisimilar R S a0 b0.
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
    apply ext_eq_trans with (mk_wf_ord _ (tree_child x) (tree_root x) (tree_child_wf x _)).
    + apply ext_eq_sym. apply tree_collapse_root.
    + apply ext_eq_trans with (mk_wf_ord _ (tree_child y) (tree_root y) (tree_child_wf y _)).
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


(** * Aczel sets and the Mostowski collapse

    Reading trees as Aczel sets, with [ext_eq] as equality and [ext_in] as
    membership, [mk_wf_ord] is exactly the Mostowski collapse of a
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

Section mostowski.
  Variable A : Type.
  Variable R : A -> A -> Prop.

  Lemma mk_wf_ord_ext_irrelevant :
    forall a H1 H2, mk_wf_ord A R a H1 ≐ mk_wf_ord A R a H2.
  Proof.
    intros a Hacc. generalize Hacc. induction Hacc as [a _ IH].
    intros [H1] [H2]; simpl; split; intros [b Hb]; exists (exist _ b Hb); simpl; apply IH; auto.
  Qed.

  (** The collapse is the unique solution of its defining equation. *)
  Lemma mostowski_unique (g:A -> Ord) :
    (forall a, g a ≐ (ord { b:A | R b a } (fun b => g (proj1_sig b)))) ->
    forall a H, g a ≐ mk_wf_ord A R a H.
  Proof.
    intros Hg a Hacc. generalize Hacc. induction Hacc as [a _ IH].
    intros [H]. apply ext_eq_trans with (ord { b:A | R b a } (fun b => g (proj1_sig b))); auto.
    simpl; split; intros [b Hb]; exists (exist _ b Hb); simpl; apply IH; auto.
  Qed.

  (** On an extensional relation, the collapse is injective. *)
  Lemma mostowski_injective :
    (forall a b, (forall c, R c a <-> R c b) -> a = b) ->
    forall a Ha b Hb, mk_wf_ord A R a Ha ≐ mk_wf_ord A R b Hb -> a = b.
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
    (forall a Ha b Hb, mk_wf_ord A R a Ha ≐ mk_wf_ord A R b Hb -> a = b) ->
    forall a b, Acc R a -> Acc R b -> (forall c, R c a <-> R c b) -> a = b.
  Proof.
    intros Hinj a b Ha Hb Hab. apply (Hinj a Ha b Hb).
    destruct Ha as [Ha]; destruct Hb as [Hb]; simpl; split.
    - intros [c Hc]. assert (Hc' : R c b) by (apply Hab; auto).
      exists (exist _ c Hc'). simpl. apply mk_wf_ord_ext_irrelevant.
    - intros [c Hc]. assert (Hc' : R c a) by (apply Hab; auto).
      exists (exist _ c Hc'). simpl. apply mk_wf_ord_ext_irrelevant.
  Qed.

  (** On an extensional relation, membership between collapsed elements
      reflects the relation: the collapse is an order embedding, onto an
      initial segment of the Aczel-set reading of [Ord]. *)
  Lemma mostowski_ext_in_iff :
    (forall a b, (forall c, R c a <-> R c b) -> a = b) ->
    forall a Ha b Hb,
      mk_wf_ord A R b Hb ∈ mk_wf_ord A R a Ha <-> R b a.
  Proof.
    intros Hext a Ha b Hb. split.
    - destruct Ha as [Ha]. simpl. intros [[c Hc] Hbc]. simpl in Hbc.
      assert (Hbc' : b = c) by (apply (mostowski_injective Hext b Hb c (Ha c Hc)); exact Hbc).
      rewrite Hbc'. exact Hc.
    - intro Hba. destruct Ha as [Ha]. simpl. exists (exist _ b Hba). simpl.
      apply mk_wf_ord_ext_irrelevant.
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
        mk_wf_ord A R a Ha ≐ mk_wf_ord A R b Hb -> eqv a b.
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
        mk_wf_ord A R b Hb ∈ mk_wf_ord A R a Ha <-> R b a.
    Proof.
      intros a Ha b Hb. split.
      - destruct Ha as [Ha]. simpl. intros [[c Hc] Hbc]. simpl in Hbc.
        assert (Hbc' : eqv b c) by (apply (mostowski_injective_eqv b Hb c (Ha c Hc)); exact Hbc).
        apply (R_left c b a); [apply eqv_sym; exact Hbc' | exact Hc].
      - intro Hba. destruct Ha as [Ha]. simpl. exists (exist _ b Hba). simpl.
        apply mk_wf_ord_ext_irrelevant.
    Qed.
  End setoid_collapse.

  (** On a transitive relation, the collapse lands in transitive sets. *)
  Lemma mostowski_transitive :
    (forall a b c, R a b -> R b c -> R a c) ->
    forall a H, transitive_set (mk_wf_ord A R a H).
  Proof.
    intros Htrans a [H]. apply transitive_set_intro.
    intros [b Hb]. simpl. generalize (H b Hb). intros [Hb2] [c Hc]. simpl.
    exists (exist _ c (Htrans _ _ _ Hc Hb)). simpl. apply mk_wf_ord_ext_irrelevant.
  Qed.

  Hypothesis Hwf : well_founded R.

  (** The image of the collapse is a transitive set. *)
  Lemma wf_ord_transitive : transitive_set (wf_ord R Hwf).
  Proof.
    unfold wf_ord, strictSupOrd, wf_ord_elt. apply transitive_set_intro.
    intro a. simpl. generalize (Hwf a). intros [H] [b Hb]. simpl.
    exists b. apply mk_wf_ord_ext_irrelevant.
  Qed.

  Theorem wf_ord_czf_ordinal :
    (forall a b c, R a b -> R b c -> R a c) -> czf_ordinal (wf_ord R Hwf).
  Proof.
    intro Htrans. split; [apply wf_ord_transitive|].
    intros y Hy. destruct (ext_in_inv _ _ Hy) as [a Ha].
    apply transitive_set_eq with (wf_ord R Hwf a); [apply ext_eq_sym; auto|].
    apply mostowski_transitive; auto.
  Qed.
End mostowski.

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
      mk_wf_ord N (ord_R x) a Ha ≐ mk_wf_ord N (ord_R x) b Hb -> tc a ≈ tc b.
  Proof.
    exact (mostowski_injective_eqv N (ord_R x) eqv tc_eqv_sym tc_R_left tc_R_ext).
  Qed.

  (** Membership between collapsed nodes reflects [ord_R]. *)
  Theorem tc_collapse_in_iff :
    forall a Ha b Hb,
      mk_wf_ord N (ord_R x) b Hb ∈ mk_wf_ord N (ord_R x) a Ha <-> ord_R x b a.
  Proof.
    exact (mostowski_ext_in_iff_eqv N (ord_R x) eqv tc_eqv_sym tc_R_left tc_R_ext).
  Qed.
End tc_collapse.

(** [vn_collapse x] is a von Neumann ordinal, constructively. *)
Theorem vn_collapse_czf_ordinal x : czf_ordinal (vn_collapse x).
Proof.
  apply wf_ord_czf_ordinal. unfold ord_R. intros a b c Hab Hbc. transitivity (ord_transitive_closure_ord x b); auto.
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
    assert (Hpi : forall a H, ord_transitive_closure_ord z a ≐ mk_wf_ord _ (ord_R z) a H).
    { apply mostowski_unique. intro a. apply ext_eq_intro.
      - intro j.
        assert (Hr : ord_R z (transitive_closure_collapse z a j) a).
        { unfold ord_R. rewrite tc_collapse_eq. apply index_lt. }
        exists (exist _ (transitive_closure_collapse z a j) Hr). simpl.
        rewrite tc_collapse_eq. apply ext_eq_refl.
      - intros [b Hb]. simpl. unfold ord_R in Hb.
        destruct (ext_in_inv _ _ (czf_lt_in _ _ (Hnode b) (Hnode a) Hb)) as [j Hj].
        exists j. apply ext_eq_sym; auto. }
    unfold vn_collapse, wf_ord, strictSupOrd, wf_ord_elt. apply ext_eq_intro.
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
  unfold vn_collapse, wf_ord, strictSupOrd in H. destruct H as [H1 _].
  pose (n2 := inl (Some (Some true)) : ord_transitive_closure_type z).
  pose (na := inl (Some (Some false)) : ord_transitive_closure_type z).
  assert (Hv01 : v0 < v1) by (rewrite ord_lt_unfold; exists tt; simpl; reflexivity).
  assert (Hv12 : v1 < v2) by (rewrite ord_lt_unfold; exists true; simpl; reflexivity).
  assert (HaP1 : aP ≤ v1) by (rewrite ord_le_unfold; intro p; simpl; exact Hv01).
  assert (Hrel : ord_R z na n2).
  { unfold ord_R. simpl. apply ord_le_lt_trans with v1; auto. }
  destruct (H1 n2) as [m Hm].
  assert (Hn2 : wf_ord_elt _ (ord_R z) (ord_R_well_founded z) n2 ≈ v2).
  { rewrite ord_R_elt_eq. simpl. reflexivity. }
  assert (Hm' : wf_ord_elt _ (ord_R z) (ord_R_well_founded z) n2 ≐ v2).
  { destruct m as [[[|]|]|]; cbv beta iota in Hm.
    - exact Hm.
    - apply ext_eq_ord_eq in Hm. rewrite Hn2 in Hm.
      elim (ord_lt_irreflexive v2). rewrite Hm at 1. apply ord_le_lt_trans with v1; auto.
    - apply ext_eq_ord_eq in Hm. rewrite Hn2 in Hm.
      elim (ord_lt_irreflexive v2). rewrite Hm at 1. exact Hv12.
    - apply ext_eq_ord_eq in Hm. rewrite Hn2 in Hm.
      elim (ord_lt_irreflexive v2). rewrite Hm at 1. transitivity v1; auto. }
  clear H1 m Hm Hn2.
  assert (Ha : wf_ord_elt _ (ord_R z) (ord_R_well_founded z) na ≈ aP).
  { rewrite ord_R_elt_eq. simpl. reflexivity. }
  unfold wf_ord_elt in Hm', Ha.
  revert Hm' Ha. generalize (ord_R_well_founded z na). generalize (ord_R_well_founded z n2).
  intros [Hacc] Hna [H2 _] Ha. simpl in H2.
  destruct (H2 (exist _ na Hrel)) as [b Hb]. simpl in Hb.
  apply ext_eq_ord_eq in Hb.
  assert (HbaP : mk_wf_ord _ (ord_R z) na (Hacc na Hrel) ≈ aP).
  { rewrite <- Ha. split; apply wf_ord_Acc_irrelevant. }
  destruct b; simpl in Hb.
  - left. assert (Hb' : aP ≈ v1) by (rewrite <- HbaP; exact Hb).
    assert (H0 : v0 < aP) by (rewrite Hb'; exact Hv01).
    rewrite ord_lt_unfold in H0. destruct H0 as [p _]. exact p.
  - right. assert (Hb' : aP ≈ v0) by (rewrite <- HbaP; exact Hb).
    intro p. elim (ord_lt_irreflexive v0).
    apply ord_lt_le_trans with aP; [|apply Hb'].
    rewrite ord_lt_unfold. exists p. simpl. reflexivity.
Qed.

(** Taylor (1996, Remark 8.10a) observes that the transitive closure does not
    preserve hereditary directedness for extensional relations.  For trees,
    where directedness is up to [≤] rather than membership, it does. *)
Lemma tc_below_child (x:Ord) :
  forall a:ord_transitive_closure_type x,
  exists i:x, ord_transitive_closure_ord x a ≤ x i.
Proof.
  destruct x as [A f]. intros [i|[i q]]; simpl.
  - exists i. reflexivity.
  - exists i. apply ord_lt_le.
    rewrite <- (ord_transitive_closure_eq (f i)) at 2.
    apply (index_lt (ord_transitive_closure (f i))).
Qed.

Lemma tc_complete_elts (x:Ord) :
  complete x -> forall a, complete (ord_transitive_closure_ord x a).
Proof.
  induction x as [A f Hind]. intros Hx [i|[i q]]; simpl.
  - apply (complete_subord (ord A f) Hx i).
  - apply Hind. apply (complete_subord (ord A f) Hx i).
Qed.

Theorem ord_transitive_closure_complete (x:Ord) :
  complete x -> complete (ord_transitive_closure x).
Proof.
  intro Hx. destruct x as [A f]. destruct Hx as [Hdir [Hinh Hsub]].
  simpl. split; [| split].
  - intros a1 a2.
    destruct (tc_below_child (ord A f) a1) as [i1 H1].
    destruct (tc_below_child (ord A f) a2) as [i2 H2].
    destruct (Hdir i1 i2) as [i [Hi1 Hi2]].
    exists (inl i). simpl. split.
    + rewrite H1. exact Hi1.
    + rewrite H2. exact Hi2.
  - destruct Hinh as [[i]|Hn].
    + left. exact (inhabits (inl i)).
    + right. intros [[i|[i _]]]; apply Hn; exact (inhabits i).
  - apply (tc_complete_elts (ord A f)). simpl. auto.
Qed.

Section inverse_image.
  Variables A B : Type.
  Variable R : B -> B -> Prop.
  Variable f : A -> B.

  Lemma Rof_simulates : simulates (fun x y => R (f x) (f y)) R.
  Proof.
    hnf. exists (fun a b => f a = b).
    split.
    - hnf. simpl; intros.
      subst b. exists (f a'); split; auto.
    - hnf. eauto.
  Qed.

  Hypothesis HwfR: well_founded R.

  Theorem inverse_image_ord: wf_ord _ (wf_inverse_image A B R f HwfR) <= wf_ord R HwfR.
  Proof.
    rewrite wf_ord_simulates. apply Rof_simulates.
  Qed.

End inverse_image.

Section inclusion.
  Variable A : Type.
  Variables R1 R2 : A -> A -> Prop.

  Hypothesis Hincl: inclusion A R1 R2.

  Lemma inclusion_simulates: simulates R1 R2.
  Proof.
    exists (@eq A).
    split.
    - hnf; simpl. intuition; subst; eauto.
    - hnf; simpl; intuition; eauto.
  Qed.

  Hypothesis HwfR2: well_founded R2.

  Theorem inclusion_ord: wf_ord R1 (wf_incl A R1 R2 Hincl HwfR2) <= wf_ord R2 HwfR2.
  Proof.
    rewrite wf_ord_simulates. apply inclusion_simulates.
  Qed.
End inclusion.

Section transitive_closure.
  Variable A: Type.
  Variable R: A -> A -> Prop.

  Lemma t_clos_simulates1: simulates R (clos_trans A R).
  Proof.
    hnf. exists (@eq A). split.
    - hnf; simpl; intuition subst.
      exists a'; split; auto.
      apply t_step; auto.
    - hnf; eauto.
  Qed.

  Lemma t_clos_simulates2: simulates (clos_trans A R) R.
  Proof.
    hnf. exists (fun x y => clos_refl_trans A R x y).
    split.
    - hnf; simpl; intros.
      assert (clos_trans A R a' b).
      { induction H0; subst; auto.
        apply t_trans with x; auto.
        apply t_step; auto. }
      apply clos_trans_tn1 in H1.
      inversion H1; subst.
      + exists a'; split; auto.
        apply rt_refl.
      + exists y; split; auto.
        apply clos_t_clos_rt.
        apply clos_tn1_trans; auto.
    - hnf. intros. exists a. apply rt_refl.
  Qed.

  Hypothesis HwfR: well_founded R.

  Theorem clos_trans_ord_eq: wf_ord (clos_trans A R) (wf_clos_trans A R HwfR) ≈ wf_ord R HwfR.
  Proof.
    split; rewrite wf_ord_simulates.
    apply t_clos_simulates2.
    apply t_clos_simulates1.
  Qed.
End transitive_closure.


Section zero_relation.
  Definition zero_R (x y:False) : Prop := False.

  Lemma zero_R_wf: well_founded zero_R.
  Proof.
    hnf; intros. elim a.
  Qed.

  Theorem zero_relation_is_zero: wf_ord zero_R zero_R_wf ≈ 0.
  Proof.
    split; unfold wf_ord; auto with ord.
    apply strict_sup_least. intros [].
  Qed.
End zero_relation.

Section succ_relation.
  Variable A: Type.
  Variable R: A -> A -> Prop.

  Hypothesis HwfR: well_founded R.

  Inductive succ_R : option A -> option A -> Prop :=
  | succ_R_start: forall a, succ_R (Some a) None
  | succ_R_step : forall a' a, R a' a -> succ_R (Some a') (Some a).

  Lemma succ_R_Some_Acc: forall a, Acc (succ_R) (Some a).
  Proof.
    induction a as [a Hinda] using (well_founded_induction HwfR).
    constructor; intros a' Ha'.
    inversion Ha'; subst.
    apply Hinda. auto.
  Qed.

  Lemma well_founded_succ_R: well_founded (succ_R).
  Proof.
    hnf. intros [a|].
    - apply succ_R_Some_Acc.
    - constructor; intros a' Ha'.
      inversion Ha'; subst.
      apply succ_R_Some_Acc.
  Qed.

  Lemma succ_R_some_elt:
    forall (a:A) Ha1 Ha2,
      mk_wf_ord (option A) succ_R (Some a) Ha1 ≈ mk_wf_ord A R a Ha2.
  Proof.
    intros a Ha1 Ha2. generalize Ha2. revert Ha1.
    induction Ha2. intros [Ha1] [Ha2]; simpl.
    split.
    - apply strict_sup_least; intros [a' Ha']; simpl.
      rewrite ord_lt_unfold. simpl.
      inversion Ha'; subst.
      exists (exist _ a'0  H3). simpl.
      apply H0; auto.
    - apply strict_sup_least; intros [a' Ha']; simpl.
      rewrite ord_lt_unfold. simpl.
      exists (exist _ (Some a') (succ_R_step _ _ Ha')). simpl.
      apply H0; auto.
  Qed.

  Theorem succ_R_is_succ: wf_ord succ_R well_founded_succ_R ≈ succOrd (wf_ord R HwfR).
  Proof.
    unfold wf_ord; split; simpl.
    - apply strict_sup_least. intros [a|]; simpl.
      + apply succ_trans.
        apply ord_lt_le. rewrite ord_lt_unfold; simpl.
        exists a. apply succ_R_some_elt.
      + unfold wf_ord_elt. destruct (well_founded_succ_R None); simpl; intros.
        apply succ_trans. apply strict_sup_least.
        intros [a' Ha]. simpl.
        inversion Ha; subst.
        rewrite ord_lt_unfold. simpl. exists a0.
        apply succ_R_some_elt.
    - apply succ_least.
      rewrite ord_lt_unfold. simpl.
      exists None.
      apply strict_sup_least. intro a.
      unfold wf_ord_elt. simpl.
      destruct (well_founded_succ_R None). simpl.
      rewrite ord_lt_unfold. simpl.
      exists (exist _ (Some a) (succ_R_start a)). simpl.
      apply succ_R_some_elt.
   Qed.
End succ_relation.

Section disjoint_union.
  Variables A B : Type.
  Variable R : A -> A -> Prop.
  Variable S : B -> B -> Prop.

  Hypothesis HwfR: well_founded R.
  Hypothesis HwfS: well_founded S.

  Lemma disj_union_is_add1: forall a Ha Hab,
      mk_wf_ord (A+B) (le_AsB A B R S) (inl _ a) Hab <= mk_wf_ord A R a Ha.
  Proof.
    induction a as [a Hinda] using (well_founded_induction HwfR).
    intros [Ha] [Hab]. simpl.
    apply strict_sup_least. intros [q Hq]. simpl.
    inversion Hq; subst.
    rewrite ord_lt_unfold. simpl.
    exists (exist _ x H1). simpl.
    apply Hinda; auto.
  Qed.

  Lemma disj_union_is_add2: forall b Hb Hab,
      mk_wf_ord (A+B) (le_AsB A B R S) (inr _ b) Hab <=
        (wf_ord R HwfR) + mk_wf_ord B S b Hb.
  Proof.
    induction b as [b Hindb] using (well_founded_induction HwfS).
    intros [Hb] [Hab]. simpl.
    apply strict_sup_least. intros [q Hq]. simpl.
    inversion Hq; subst.
    - rewrite addOrd_unfold. rewrite <- lub_le1.
      rewrite ord_lt_unfold. simpl.
      exists x. apply disj_union_is_add1.
    - rewrite addOrd_unfold. rewrite <- lub_le2. simpl.
      rewrite <- (sup_le _ _ (exist _ x H1)). simpl.
      apply succ_trans.
      apply Hindb; auto.
  Qed.

  Lemma disj_union_is_add3: forall a Ha Hab,
      mk_wf_ord A R a Ha <=
        mk_wf_ord (A+B) (le_AsB A B R S) (inl _ a) Hab.
  Proof.
    induction a as [a Hinda] using (well_founded_induction HwfR).
    intros [Ha] [Hab]. simpl.
    apply strict_sup_least. intros [a' Ha']. simpl.
    rewrite ord_lt_unfold. simpl.
    assert (H: le_AsB A B R S (inl a') (inl a)).
    { apply le_aa; auto. }
    exists (exist _ (inl a') H). simpl.
    apply Hinda; auto.
  Qed.

  Lemma disj_union_is_add4: forall b Hb Hab,
      (wf_ord R HwfR) + mk_wf_ord B S b Hb <=
        mk_wf_ord (A+B) (le_AsB A B R S) (inr _ b) Hab.
  Proof.
    induction b as [b Hindb] using (well_founded_induction HwfS).
    intros [Hb] [Hab]. simpl.
    rewrite addOrd_unfold; simpl. apply lub_least.
    - apply strict_sup_least. intro a.
      assert (H: le_AsB A B R S (inl a) (inr b)).
      { apply le_ab; auto. }
      rewrite ord_lt_unfold; simpl.
      exists (exist _ (inl a) H). simpl.
      apply disj_union_is_add3.
    - apply sup_least; intros [b' Hb']. apply succ_least; simpl.
      assert (H: le_AsB A B R S (inr b') (inr b)).
      { apply le_bb; auto. }
      rewrite ord_lt_unfold. simpl.
      exists (exist _ (inr b') H). simpl.
      apply Hindb. auto.
  Qed.

  Lemma disj_union_add1:
    wf_ord (le_AsB A B R S) (wf_disjoint_sum A B R S HwfR HwfS) <= wf_ord R HwfR + wf_ord S HwfS.
  Proof.
    apply strict_sup_least. intros [a|b].
    - rewrite addOrd_unfold. rewrite <- lub_le1.
      rewrite ord_lt_unfold. simpl. exists a.
      apply disj_union_is_add1.
    - rewrite addOrd_unfold. rewrite <- lub_le2. simpl.
      rewrite <- (sup_le _ _ b). apply succ_trans.
      apply disj_union_is_add2.
  Qed.

  Lemma disj_union_add2:
    wf_ord R HwfR + wf_ord S HwfS <= wf_ord (le_AsB A B R S) (wf_disjoint_sum A B R S HwfR HwfS).
  Proof.
    rewrite addOrd_unfold. apply lub_least.
    - apply strict_sup_least. intro a.
      rewrite ord_lt_unfold. simpl. exists (inl a).
      unfold wf_ord_elt.
      apply disj_union_is_add3.
    - simpl. apply sup_least. intro b.
      apply succ_least.
      rewrite ord_lt_unfold. simpl. exists (inr b).
      unfold wf_ord_elt.
      apply disj_union_is_add4.
  Qed.

  Theorem disj_union_add:
    wf_ord (le_AsB A B R S) (wf_disjoint_sum A B R S HwfR HwfS) ≈ wf_ord R HwfR + wf_ord S HwfS.
  Proof.
    split. apply disj_union_add1. apply disj_union_add2.
  Qed.
End disjoint_union.

Section symprod.
  Variable A : Type.
  Variable B : Type.
  Variable R : A -> A -> Prop.
  Variable S : B -> B -> Prop.

  Hypothesis HwfR: well_founded R.
  Hypothesis HwfS: well_founded S.

  Lemma symprod_elt_is_nadd1: forall a b Ha Hb Hab,
      mk_wf_ord (A*B) (symprod A B R S) (a,b) Hab <=
        mk_wf_ord A R a Ha ⊕ mk_wf_ord B S b Hb.
  Proof.
    induction a as [a Hinda] using (well_founded_induction HwfR).
    induction b as [b Hindb] using (well_founded_induction HwfS).
    intros [HaccR] [HaccS] [HaccProd]; simpl.
    apply strict_sup_least; intros [[a' b'] H]; simpl.
    inversion H; subst.
    - rewrite naddOrd_unfold.
      rewrite <- lub_le1.
      rewrite ord_lt_unfold; simpl.
      exists (exist _ a' H1); simpl.
      rewrite (Hinda a' H1 b (HaccR a' H1) (Acc_intro _ HaccS)).
      simpl; auto with ord.
    - rewrite naddOrd_unfold.
      rewrite <- lub_le2.
      rewrite ord_lt_unfold; simpl.
      exists (exist _ b' H1); simpl.
      rewrite (Hindb b' H1 (Acc_intro _ HaccR) (HaccS b' H1)).
      simpl; auto with ord.
  Qed.

  Lemma symprod_elt_is_nadd2: forall a b Ha Hb Hab,
      mk_wf_ord A R a Ha ⊕ mk_wf_ord B S b Hb <=
        mk_wf_ord (A*B) (symprod A B R S) (a,b) Hab.
  Proof.
    induction a as [a Hinda] using (well_founded_induction HwfR).
    induction b as [b Hindb] using (well_founded_induction HwfS).
    intros [Ha] [Hb] [Hab]; simpl.
    rewrite naddOrd_unfold; simpl.
    apply lub_least.
    - apply strict_sup_least; intros [a' Ha']; simpl.
      rewrite ord_lt_unfold. simpl.
      assert (Hab': symprod A B R S (a',b) (a,b)).
      { apply left_sym; auto. }
      exists (exist _ (a',b) Hab'); simpl.
      apply (Hinda a' Ha' b (Ha a' Ha') (Acc_intro _ Hb)).
    - apply strict_sup_least. intros [b' Hb']. simpl.
      rewrite ord_lt_unfold. simpl.
      assert (Hab': symprod A B R S (a,b') (a,b)).
      { apply right_sym; auto. }
      exists (exist _ (a,b') Hab'); simpl.
      apply (Hindb b' Hb' (Acc_intro _ Ha) (Hb b' Hb')).
  Qed.

  Lemma symprod_elt_is_nadd: forall a b,
      wf_ord_elt (A*B) (symprod A B R S) (wf_symprod A B R S HwfR HwfS) (a,b) ≈
                 wf_ord_elt A R HwfR a ⊕ wf_ord_elt B S HwfS b.
  Proof.
    intros. unfold wf_ord_elt. split.
    apply symprod_elt_is_nadd1.
    apply symprod_elt_is_nadd2.
  Qed.

  Theorem symprod_is_smash_sum:
    wf_ord (symprod A B R S) (wf_symprod A B R S HwfR HwfS) ≈ smash_sum (wf_ord R HwfR) (wf_ord S HwfS).
  Proof.
    split.
    - apply strict_sup_least. intros [a b]. simpl.
      unfold smash_sum.
      rewrite ord_lt_unfold. simpl.
      exists (a,b). apply symprod_elt_is_nadd.
    - apply strict_sup_least. intros [a b]. simpl.
      unfold wf_ord.
      rewrite ord_lt_unfold. simpl.
      exists (a,b). apply symprod_elt_is_nadd.
  Qed.

  Theorem symprod_le_nadd:
    wf_ord (symprod A B R S) (wf_symprod A B R S HwfR HwfS) ≤ wf_ord R HwfR ⊕ wf_ord S HwfS.
  Proof.
    unfold wf_ord. apply strict_sup_least.
    intros [a b]. simpl.
    rewrite naddOrd_unfold.
    rewrite <- lub_le1.
    rewrite ord_lt_unfold. simpl. exists a.
    rewrite naddOrd_unfold. rewrite <- lub_le2.
    apply ord_lt_le. rewrite ord_lt_unfold. simpl. exists b.
    apply symprod_elt_is_nadd1.
  Qed.
End symprod.

Section symprod'.
  Variable A : Type.
  Variable B : Type.
  Variable R : A -> A -> Prop.
  Variable S : B -> B -> Prop.

  Hypothesis HwfR: well_founded R.
  Hypothesis HwfS: well_founded S.

  Inductive symprod' : ((A + B) + A*B) -> ((A + B) + A*B) -> Prop :=
  | sym_A: forall a a', R a a' -> symprod' (inl (inl a)) (inl (inl a'))
  | sym_B: forall b b', S b b' -> symprod' (inl (inr b)) (inl (inr b'))
  | sym_A_to_pair: forall a b, symprod' (inr (a,b)) (inl (inl a))
  | sym_B_to_pair: forall a b, symprod' (inr (a,b)) (inl (inr b))
  | sym_left : forall a a' b, R a a' -> symprod' (inr (a,b)) (inr (a',b))
  | sym_right: forall a b' b, S b b' -> symprod' (inr (a,b)) (inr (a,b')).

  Lemma Acc_symprod'_pair : forall a b, Acc symprod' (inr (a,b)).
  Proof.
    induction a as [a Hinda] using (well_founded_induction HwfR).
    induction b as [b Hindb] using (well_founded_induction HwfS).
    apply Acc_intro. intros y Hy.
    inversion Hy; subst.
    - apply Hinda. auto.
    - apply Hindb. auto.
  Qed.

  Lemma wf_symprod' : well_founded symprod'.
  Proof.
    hnf. intros [[a|b]|[a b]].
    - induction a as [a Hinda] using (well_founded_induction HwfR).
      apply Acc_intro. intros y Hy.
      inversion Hy; subst.
      + apply Hinda; auto.
      + apply Acc_symprod'_pair.
    - induction b as [b Hindb] using (well_founded_induction HwfS).
      apply Acc_intro. intros y Hy.
      inversion Hy; subst.
      + apply Hindb; auto.
      + apply Acc_symprod'_pair.
    - apply Acc_symprod'_pair.
  Qed.

  Lemma symprod'_elt_is_nadd1: forall a b Ha Hb Hab,
      mk_wf_ord (A + B + A*B) symprod' (inr (a,b)) Hab <=
        mk_wf_ord A R a Ha ⊕ mk_wf_ord B S b Hb.
  Proof.
    induction a as [a Hinda] using (well_founded_induction HwfR).
    induction b as [b Hindb] using (well_founded_induction HwfS).
    intros [HaccR] [HaccS] [HaccProd]; simpl.
    apply strict_sup_least; intros [y H]; simpl.
    inversion H; subst.
    - rewrite naddOrd_unfold.
      rewrite <- lub_le1.
      rewrite ord_lt_unfold; simpl.
      exists (exist _ a0 H2); simpl.
      rewrite (Hinda a0 H2 b (HaccR a0 H2) (Acc_intro _ HaccS)).
      simpl; auto with ord.
    - rewrite naddOrd_unfold.
      rewrite <- lub_le2.
      rewrite ord_lt_unfold; simpl.
      exists (exist _ b0 H2); simpl.
      rewrite (Hindb b0 H2 (Acc_intro _ HaccR) (HaccS b0 H2)).
      simpl; auto with ord.
  Qed.

  Lemma symprod'_elt_is_nadd2: forall a b Ha Hb Hab,
      mk_wf_ord A R a Ha ⊕ mk_wf_ord B S b Hb <=
        mk_wf_ord (A+B+A*B) symprod' (inr (a,b)) Hab.
  Proof.
    induction a as [a Hinda] using (well_founded_induction HwfR).
    induction b as [b Hindb] using (well_founded_induction HwfS).
    intros [Ha] [Hb] [Hab]; simpl.
    rewrite naddOrd_unfold; simpl.
    apply lub_least.
    - apply strict_sup_least; intros [a' Ha']; simpl.
      rewrite ord_lt_unfold. simpl.
      assert (Hab': symprod' (inr (a',b)) (inr (a,b))).
      { apply sym_left; auto. }
      exists (exist _ (inr (a',b)) Hab'); simpl.
      apply (Hinda a' Ha' b (Ha a' Ha') (Acc_intro _ Hb)).
    - apply strict_sup_least. intros [b' Hb']. simpl.
      rewrite ord_lt_unfold. simpl.
      assert (Hab': symprod' (inr (a,b')) (inr (a,b))).
      { apply sym_right; auto. }
      exists (exist _ (inr (a,b')) Hab'); simpl.
      apply (Hindb b' Hb' (Acc_intro _ Ha) (Hb b' Hb')).
  Qed.

  Lemma symprod'_elt_is_nadd3: forall a Ha Hab,
      mk_wf_ord (A+B+A*B) symprod' (inl (inl a)) Hab <=
        mk_wf_ord A R a Ha ⊕ (wf_ord S HwfS).
  Proof.
    induction a as [a Hinda] using (well_founded_induction HwfR).
    intros Ha [Hab]. simpl.
    apply strict_sup_least. intros [y Hy]. simpl.
    inversion Hy; subst.
    - destruct Ha as [Ha].
      rewrite naddOrd_unfold. rewrite <- lub_le1.
      rewrite ord_lt_unfold. simpl.
      exists (exist _ a0 H1). simpl.
      apply Hinda; auto.
    - rewrite naddOrd_unfold. rewrite <- lub_le2.
      rewrite ord_lt_unfold. simpl.
      exists b.
      apply symprod'_elt_is_nadd1.
  Qed.

  Lemma symprod'_elt_is_nadd4: forall a Ha Hab,
      mk_wf_ord A R a Ha ⊕ (wf_ord S HwfS) <=
        mk_wf_ord (A+B+A*B) symprod' (inl (inl a)) Hab.
  Proof.
    induction a as [a Hinda] using (well_founded_induction HwfR).
    intros Ha [Hab]. simpl.
    rewrite naddOrd_unfold. apply lub_least; simpl.
    - destruct Ha as [Ha]. apply strict_sup_least. simpl.
      intros [a' Ha']. simpl.
      rewrite ord_lt_unfold. simpl.
      assert (H: symprod' (inl (inl a')) (inl (inl a))).
      { apply sym_A. auto. }
      exists (exist _ (inl (inl a')) H). simpl.
      apply Hinda; auto.
    - apply strict_sup_least. intro b.
      rewrite ord_lt_unfold. simpl.
      assert (H: symprod' (inr (a,b)) (inl (inl a))).
      { apply sym_A_to_pair. }
      exists (exist _ (inr (a,b)) H). simpl.
      apply symprod'_elt_is_nadd2.
  Qed.

  Lemma symprod'_elt_is_nadd5: forall b Hb Hab,
      mk_wf_ord (A+B+A*B) symprod' (inl (inr b)) Hab <=
        (wf_ord R HwfR) ⊕ mk_wf_ord B S b Hb.
  Proof.
    induction b as [b Hindb] using (well_founded_induction HwfS).
    intros Hb [Hab]. simpl.
    apply strict_sup_least. intros [y Hy]. simpl.
    inversion Hy; subst.
    - destruct Hb as [Hb].
      rewrite naddOrd_unfold. rewrite <- lub_le2.
      rewrite ord_lt_unfold; simpl.
      exists (exist _ b0 H1). simpl.
      apply Hindb; auto.
    - rewrite naddOrd_unfold. rewrite <- lub_le1.
      rewrite ord_lt_unfold; simpl.
      exists a.
      apply symprod'_elt_is_nadd1.
  Qed.

  Lemma symprod'_elt_is_nadd6: forall b Hb Hab,
      (wf_ord R HwfR) ⊕ mk_wf_ord B S b Hb <=
        mk_wf_ord (A+B+A*B) symprod' (inl (inr b)) Hab.
  Proof.
    induction b as [b Hindb] using (well_founded_induction HwfS).
    intros Hb [Hab]. simpl.
    rewrite naddOrd_unfold.
    apply lub_least.
    - apply strict_sup_least; simpl; intro a.
      rewrite ord_lt_unfold. simpl.
      assert (H: symprod' (inr (a,b)) (inl (inr b))).
      { apply sym_B_to_pair. }
      exists (exist _ (inr (a,b)) H). simpl.
      apply symprod'_elt_is_nadd2.
    - destruct Hb as [Hb]. apply strict_sup_least. simpl.
      intros [b' Hb']. simpl.
      rewrite ord_lt_unfold; simpl.
      assert (H: symprod' (inl (inr b')) (inl (inr b))).
      { apply sym_B. auto. }
      exists (exist _ (inl (inr b')) H). simpl.
      apply Hindb. auto.
  Qed.

  Theorem symprod'_is_nadd:
    wf_ord symprod' wf_symprod' ≈ wf_ord R HwfR ⊕ wf_ord S HwfS.
  Proof.
    unfold wf_ord.
    split.
    - apply strict_sup_least.
      intros [[a|b]|[a b]]; simpl.
      + rewrite naddOrd_unfold. rewrite <- lub_le1.
        rewrite ord_lt_unfold. simpl.
        exists a.
        apply symprod'_elt_is_nadd3.
      + rewrite naddOrd_unfold. rewrite <- lub_le2.
        rewrite ord_lt_unfold. simpl.
        exists b.
        apply symprod'_elt_is_nadd5.
      + rewrite naddOrd_unfold. simpl.
        rewrite <- lub_le1.
        rewrite ord_lt_unfold; simpl.
        exists a.
        rewrite naddOrd_unfold. simpl.
        rewrite <- lub_le2.
        apply ord_lt_le.
        rewrite ord_lt_unfold; simpl.
        exists b.
        apply symprod'_elt_is_nadd1.
    - rewrite naddOrd_unfold. apply lub_least.
      + apply strict_sup_least. simpl. intro a.
        rewrite ord_lt_unfold. simpl.
        exists (inl (inl a)).
        apply symprod'_elt_is_nadd4.
      + apply strict_sup_least. simpl. intro b.
        rewrite ord_lt_unfold. simpl.
        exists (inl (inr b)).
        apply symprod'_elt_is_nadd6.
  Qed.

  Lemma symprod_simulates: simulates (symprod A B R S) symprod'.
  Proof.
    hnf. exists (fun a b => inr a = b). split.
    - hnf; simpl; intuition subst.
      inversion H; subst.
      + exists (inr (a,b)). split; auto.
        apply sym_left; auto.
      + exists (inr (a0,b0)). split; auto.
        apply sym_right; auto.
    - hnf. eauto.
  Qed.

  Lemma symprod_ord_le:
    wf_ord (symprod A B R S) (wf_symprod A B R S HwfR HwfS) <= wf_ord symprod' wf_symprod'.
  Proof.
    rewrite wf_ord_simulates. apply symprod_simulates.
  Qed.
End symprod'.

Section slexprod.
  Variables A B:Type.
  Variable R: A -> A -> Prop.
  Variable S: B -> B -> Prop.

  Hypothesis HwfR: well_founded R.
  Hypothesis HwfS: well_founded S.

  Lemma slexprod_is_mul1:
    wf_ord (slexprod A B R S) (wf_slexprod A B R S HwfR HwfS) ≤
           (wf_ord S HwfS) * (wf_ord R HwfR).
  Proof.
    unfold wf_ord. apply strict_sup_least.
    intros [a b].
    rewrite mulOrd_unfold. simpl.
    rewrite <- (sup_le _ _ a); simpl.
    rewrite addOrd_unfold.
    rewrite <- lub_le2.
    rewrite <- (sup_le _ _ b); simpl.
    apply succ_trans.
    unfold wf_ord_elt; simpl.
    generalize (HwfS b).
    generalize (HwfR a).
    generalize (wf_slexprod A B R S HwfR HwfS (a, b)).
    revert b.
    induction a as [a Hinda] using (well_founded_induction HwfR).
    induction b as [b Hindb] using (well_founded_induction HwfS).
    intros [HAccLex] [HAccR] [HAccB]; simpl.
    rewrite ord_le_unfold; simpl.
    intros [[a' b'] H]; simpl.
    inversion H; simpl; subst.
    - rewrite <- addOrd_le1.
      rewrite mulOrd_unfold; simpl.
      rewrite <- (sup_le _ _ (exist _ a' H1)). simpl.
      rewrite addOrd_unfold. rewrite <- lub_le2.
      simpl. rewrite <- (sup_le _ _ b').
      apply succ_trans.
      apply Hinda; auto.
    - rewrite addOrd_unfold. rewrite <- lub_le2.
      simpl. rewrite <- (sup_le _ _ (exist _ b' H1)).
      apply succ_trans. simpl.
      rewrite (Hindb b' H1 _ (Acc_intro _ HAccR)); auto with ord.
  Qed.

  Lemma slexprod_is_mul2:
    (wf_ord S HwfS) * (wf_ord R HwfR) ≤
       wf_ord (slexprod A B R S) (wf_slexprod A B R S HwfR HwfS).
  Proof.
    unfold wf_ord. rewrite mulOrd_unfold. apply sup_least; simpl.
    unfold wf_ord_elt; simpl.
    intro a. generalize (HwfR a).
    induction a as [a Hinda] using (well_founded_induction HwfR).
    intros HaccR. simpl.
    rewrite addOrd_unfold. apply lub_least.
    - rewrite mulOrd_unfold. simpl.
      apply sup_least; simpl.
      destruct HaccR as [HaccR].
      intros [a' HR]. simpl.
      apply Hinda; auto.
    - simpl. apply sup_least; intro b.
      apply succ_least.
      clear Hinda.
      rewrite ord_lt_unfold. exists (a,b). simpl.
      generalize (wf_slexprod A B R S HwfR HwfS (a, b)).
      generalize (HwfS b).
      intros HaccS HaccLex.
      revert b HaccR HaccS HaccLex.
      induction a as [a Hinda2] using (well_founded_induction HwfR).
      induction b as [b Hindb] using (well_founded_induction HwfS).
      intros HaccR [HaccS] HaccLex; simpl.
      rewrite addOrd_unfold; simpl.
      apply lub_least.
      + destruct HaccR as [HaccR].
        rewrite mulOrd_unfold; simpl. apply sup_least.
        intros [a' HR]; simpl.
        rewrite addOrd_unfold. apply lub_least.
        * transitivity (strictSupOrd (fun a0 : B => mk_wf_ord B S a0 (HwfS a0)) * mk_wf_ord A R a' (HaccR a' HR) + mk_wf_ord B S b (HwfS b)); auto with ord.
           rewrite Hinda2 with (HaccLex := wf_slexprod A B R S HwfR HwfS (a',b)); auto with ord.
           rewrite <- (wf_ord_Acc_irrelevant _ _ (a,b) (wf_slexprod A B R S HwfR HwfS (a,b)) HaccLex).
           apply wf_ord_le_trans.
           apply rt_step.
           apply left_slex; auto.
        * simpl. apply sup_least; intro b'.
          apply succ_least.
          rewrite Hinda2 with (HaccLex := wf_slexprod A B R S HwfR HwfS (a',b')); auto with ord.
          rewrite <- (wf_ord_Acc_irrelevant _ _ (a,b) (wf_slexprod A B R S HwfR HwfS (a,b)) HaccLex).
           apply wf_ord_lt_trans.
           apply t_step.
           apply left_slex; auto.
      + apply sup_least; intros [b' HS].
        apply succ_least; simpl.
        rewrite Hindb with (HaccLex:=(wf_slexprod A B R S HwfR HwfS (a,b'))); auto.
        rewrite <- (wf_ord_Acc_irrelevant _ _ (a,b) (wf_slexprod A B R S HwfR HwfS (a,b)) HaccLex).
        apply wf_ord_lt_trans.
        apply t_step.
        apply right_slex; auto.
  Qed.

  Theorem slexprod_is_mul:
    wf_ord (slexprod A B R S) (wf_slexprod A B R S HwfR HwfS) ≈
           (wf_ord S HwfS) * (wf_ord R HwfR).
  Proof.
    split. apply slexprod_is_mul1. apply slexprod_is_mul2.
  Qed.
End slexprod.

Theorem slexprod_nat_omega2:
  wf_ord (slexprod nat nat lt lt) (wf_slexprod nat nat lt lt Wf_nat.lt_wf Wf_nat.lt_wf) ≈
    expOrd ω 2.
Proof.
  rewrite slexprod_is_mul.
  repeat rewrite wf_ord_lt_nat_omega.
  rewrite expOrd_succ; auto with ord.
  rewrite expOrd_one'; auto with ord.
Qed.

Section dep_lexprod.
  Variable A : Type.
  Variable B : A -> Type.
  Variable R : A -> A -> Prop.
  Variable S : forall x : A, B x -> B x -> Prop.

  Hypothesis HwfR: well_founded R.
  Hypothesis HwfS: forall i, well_founded (S i).

  Lemma lexprod_elt_le_mul: forall q0 Hacc Hacci Haccx,
    mk_wf_ord _ (lexprod A B R S) q0 Hacc ≤
      (supOrd (fun i =>
        (strictSupOrd (fun x =>
                   mk_wf_ord (B i) (S i) x (HwfS i x))))) *
      (mk_wf_ord A R (projT1 q0) Hacci) +
      (mk_wf_ord (B (projT1 q0)) (S (projT1 q0)) (projT2 q0) Haccx).
  Proof.
    induction q0 as [q0 Hind] using (well_founded_induction (wf_lexprod A B R S HwfR HwfS)).
    intros [Hacc] Hacci Haccx. simpl.
    apply strict_sup_least.
    intros [q Hq]. simpl.
    inversion Hq; subst.
    - rewrite <- addOrd_le1.
      rewrite mulOrd_unfold. simpl.
      destruct Hacci as [Hacci]. simpl.
      rewrite <- (sup_le _ _ (exist _ x H)). simpl.
      rewrite (Hind (existT _ x y) Hq _ (Hacci x H) (HwfS x y)).
      apply addOrd_increasing.
      rewrite <- (sup_le _ _ x).
      rewrite ord_lt_unfold. simpl.
      exists y. auto with ord.
    - destruct Haccx as [Haccx].
      rewrite (Hind (existT _ x y) Hq _ Hacci (Haccx y H)).
      simpl. apply addOrd_increasing.
      rewrite ord_lt_unfold. simpl.
      exists (exist _ y H). simpl.
      auto with ord.
  Qed.

  Theorem lexprod_le_mul:
    wf_ord (lexprod A B R S) (wf_lexprod A B R S HwfR HwfS) <=
      (supOrd (fun i:A => wf_ord (S i) (HwfS i))) * (wf_ord R HwfR).
  Proof.
    unfold wf_ord. apply strict_sup_least. intros [i x]. simpl.
    rewrite mulOrd_unfold. simpl.
    rewrite <- (sup_le _ _ i).
    rewrite addOrd_unfold. rewrite <- lub_le2.
    rewrite (sup_unfold A). simpl.
    rewrite <- (sup_le _ _ (existT _ i x)). simpl.
    apply succ_trans. unfold wf_ord_elt.
    apply (lexprod_elt_le_mul (existT _ i x)).
  Qed.
End dep_lexprod.

Section lex_exp.
  Variable A : Set.
  Variable R : A -> A -> Prop.

  Hypothesis HwfR: well_founded R.

  Fixpoint list_interp (xs:list A) : Ord :=
    match xs with
    | [] => 0
    | x::xs => expOrd ω (wf_ord_elt A R HwfR x) + list_interp xs
    end.

  Lemma list_interp_dominated: forall a x Hacc,
      Desc A R (a :: x) ->
      list_interp x <= expOrd ω (mk_wf_ord A R a Hacc) * natOrdSize (length x).
  Proof.
    intros.
    apply desc_hd in H.
    rewrite Forall_forall in H.
    induction x.
    { simpl in *; intuition auto with ord. }
    intros.
    replace (length (a0::x)) with (length x + 1)%nat by (simpl; auto with arith).
    rewrite natOrdSize_add.
    rewrite ordDistrib_left.
    simpl.
    rewrite mulOrd_one_r.
    apply addOrd_monotone; auto with ord.
    + apply expOrd_monotone; auto with ord.
      apply mk_wf_ord_le_trans.
      apply H; simpl; auto.
    + apply IHx. intuition.
      apply H. simpl in *; intuition.
  Qed.

  Lemma lex_exp_lt_interp:
    forall xs ys, Ltl A R xs ys -> Desc A R xs -> list_interp xs < list_interp ys.
  Proof.
    intros xs ys H. induction H; simpl; intros.
    - rewrite <- addOrd_le1. apply expOrd_nonzero.
    - rewrite <- (addOrd_le1 _ (list_interp y)).
      rewrite (expOrd_unfold _ (wf_ord_elt A R HwfR b)).
      rewrite <- lub_le2.
      unfold wf_ord_elt. simpl.
      destruct (HwfR b); simpl.
      rewrite <- (sup_le _ _ (exist _ a H)). simpl.
      rewrite mulOrd_unfold.
      rewrite <- (sup_le  _ _ (length x + 1)%nat). simpl.
      rewrite natOrdSize_add. rewrite ordDistrib_left.
      simpl.
      rewrite mulOrd_one_r.
      rewrite (wf_ord_Acc_irrelevant A R a (HwfR a) (a0 a H)).
      rewrite <- addOrd_assoc. apply addOrd_increasing.
      apply ord_lt_le_trans with (list_interp x + expOrd ω (mk_wf_ord A R a (a0 a H))).
      { rewrite <- addOrd_zero_r at 1.
        apply addOrd_increasing.
        apply expOrd_nonzero. }
      apply addOrd_monotone; auto with ord.
      apply list_interp_dominated; auto.
    - apply addOrd_increasing.
      apply IHLtl.
      apply (dist_Desc_concat _ _ [a] x) in H0. intuition.
  Qed.

  Lemma list_interp_correct1: forall (xs:Pow A R) Hacc,
    mk_wf_ord (Pow A R) (lex_exp A R) xs Hacc <= list_interp (proj1_sig xs).
  Proof.
    induction xs as [xs Hindxs] using (well_founded_induction (wf_clos_trans _ _ (wf_lex_exp A R HwfR))).
    intros [Hacc]; simpl.
    apply strict_sup_least. intros [ys Hys]. simpl.
    generalize (Hacc ys Hys). clear Hacc.
    revert Hindxs. red in Hys.
    destruct ys as [ys Hysdesc].
    destruct xs as [xs Hxsdesc]. simpl in *.
    induction Hys; simpl; intros.
    - apply ord_le_lt_trans with 0; auto with ord.
      + apply (Hindxs (exist _ [] Hysdesc)). apply t_step. apply Lt_nil.
      + rewrite <- addOrd_le1. rewrite expOrd_unfold. rewrite <- lub_le1. auto with ord.
    - rewrite <- addOrd_le1.
      rewrite expOrd_unfold.
      rewrite <- lub_le2. unfold wf_ord_elt. simpl.
      destruct (HwfR b) as [Haccb]. simpl.
      rewrite <- (sup_le _ _ (exist _ a H)). simpl.
      rewrite mulOrd_unfold; simpl.
      rewrite <- (sup_le _ _ (length x + 1)%nat).
      apply ord_le_lt_trans with
        (expOrd ω (mk_wf_ord A R a (Haccb a H)) * natOrdSize (length x + 1) + 0).
      2: { apply addOrd_increasing. apply expOrd_nonzero. }
      rewrite addOrd_zero_r.
      rewrite natOrdSize_add. simpl.
      rewrite ordDistrib_left.
      rewrite mulOrd_one_r.
      rewrite Hindxs; auto.
      2:{ apply t_step. auto. apply Lt_hd. auto. }
      simpl.
      apply addOrd_monotone.
      { apply expOrd_monotone. unfold wf_ord_elt. apply wf_ord_Acc_irrelevant. }
      apply list_interp_dominated; auto.

    - rewrite Hindxs.
      2:{ apply t_step; auto. apply Lt_tl; auto. }
      simpl. apply addOrd_increasing.
      apply lex_exp_lt_interp; auto.
      generalize (dist_Desc_concat _ _ [a] x Hysdesc).
      intuition.
  Qed.

  Lemma clos_trans_Lt_tail: forall x a b,
      clos_trans _ (Ltl A R) a b ->
      clos_trans _ (Ltl A R) (x::a) (x::b).
  Proof.
    intros x a b H. induction H.
    - apply t_step. apply Lt_tl. auto.
    - apply t_trans with (x::y); auto.
  Qed.

  Lemma Desc_frontways: forall xs x,
      Desc A R (x::xs) <->
      match xs with
      | [] => True
      | (x'::xs') => clos_refl A R x' x /\ Desc A R (x'::xs')
      end.
  Proof.
    intros xs. rewrite <- (rev_involutive xs).
    generalize (rev xs). clear xs.
    induction l; simpl; intuition.
    - apply d_one.
    - inversion H; subst.
      { clear -H2. induction l; simpl in *; intuition. }
      apply (app_inj_tail (l0++[y]) (x::rev l)) in H0.
      destruct H0; subst.
      rewrite H0 in H2.
      generalize H2.
      rewrite (IHl x).
      case_eq (rev l); simpl; intros.
      + rewrite H3 in H0.
        destruct l0; simpl in *; inversion H0; subst.
        * split; auto. apply d_one.
        * destruct l0; discriminate.
      + split; intuition.
        change (Desc A R ((a0 :: l1) ++ [a])).
        rewrite <- H3.
        destruct l; simpl.
        { apply d_one. }
        apply d_conc; auto.
        * simpl in H0.
          apply (app_inj_tail l0 (x::rev l)) in H0.
          intuition subst. auto.
        * rewrite <- H3 in H6. auto.
    - destruct l; simpl in *; intuition.
      + apply (d_conc A R a x []); auto.
        simpl. apply d_one.
      + case_eq (rev l); intros.
        * rewrite H0 in H. simpl in *.
          intuition.
          inversion H2; subst.
          apply (app_inj_tail (l0++[y]) ([a0])) in H.
          intuition subst.
          destruct l0; simpl in *; inversion H5; subst.
          ** apply (d_conc A R a a0 [x]); auto.
             simpl.
             apply (d_conc A R a0 x []); auto.
             simpl.
             apply d_one.
          ** destruct l0; discriminate.
        * simpl.
          rewrite H0 in H. simpl in *.
          intuition.
          inversion H2; subst.
          { destruct l0; discriminate. }
          apply (app_inj_tail (l1++[y]) (a1::l0++[a0])) in H.
          destruct H; subst; auto.
          apply (app_inj_tail l1 (a1::l0)) in H.
          destruct H; subst; simpl in *.
          apply (d_conc A R a a0 (x::a1::l0)); auto.
          rewrite <- H0.
          simpl.
          rewrite (IHl x).
          rewrite H0. simpl.
          split; auto.
  Qed.

  Lemma desc_ltl: forall xs x,
      Desc A R (x :: xs) ->
      Ltl A R xs (x::xs).
  Proof.
    induction xs; intros.
    { apply Lt_nil. }
    apply Desc_frontways in H. destruct H.
    inversion H; subst.
    - apply Lt_hd; auto.
    - apply Lt_tl. auto.
  Qed.

  Hypothesis R_trans: forall x y z, R x y -> R y z -> R x z.

  Lemma list_interp_correct2: forall (xs:Pow A R) Hacc,
    list_interp (proj1_sig xs) <= mk_wf_ord (Pow A R) (lex_exp A R) xs Hacc.
  Proof.
    induction xs as [xs Hindxs] using (well_founded_induction (wf_clos_trans _ _ (wf_lex_exp A R HwfR))).
    intros [Hacc]; simpl.
    destruct xs as [xs Hxs].
    destruct xs as [|x xs].
    { simpl; intros; auto with ord. }
    simpl.
    rewrite addOrd_unfold.
    apply lub_least.
    - simpl.
      rewrite expOrd_unfold. apply lub_least.
      { apply succ_least.
        rewrite ord_lt_unfold. simpl.
        exists (exist _ (exist _ [] (d_nil _ _)) (Lt_nil _ _ _ _)).
        auto with ord. }
      apply sup_least. simpl. unfold wf_ord_elt.
      destruct (HwfR x) as [Haccx]. simpl.
      intros [x' Hx']. simpl.
      rewrite mulOrd_unfold. simpl.
      apply sup_least; intro i.
      set (q := repeat x' (S i)).
      assert (Hq1: Desc A R q).
      { subst q.
        induction i; simpl.
        { apply d_one. }
        apply Desc_frontways; auto.
        split; auto. apply r_refl. }
      assert (Hq2: Ltl A R q (x::xs)).
      { apply Lt_hd; auto. }
      apply ord_lt_le.
      rewrite ord_lt_unfold. simpl.
      exists (exist _ (exist _ q Hq1) (Hq2)); simpl.
      rewrite <- Hindxs; auto.
      2:{ apply t_step. auto. }
      transitivity (expOrd ω (mk_wf_ord A R x' (Haccx x' Hx')) * natOrdSize (1+i)).
      { rewrite natOrdSize_add. simpl.
        rewrite ordDistrib_left.
        rewrite mulOrd_one_r.
        auto with ord. }
      simpl proj1_sig. subst q.
      simpl Nat.add.
      generalize (S i).
      induction n.
      { simpl. rewrite mulOrd_zero_r. auto with ord. }
      replace (S n) with (n+1)%nat at 1 by auto with arith.
      rewrite natOrdSize_add.
      rewrite ordDistrib_left.
      simpl.
      rewrite mulOrd_one_r.
      apply addOrd_monotone; auto.
      apply expOrd_monotone; auto.
      unfold wf_ord_elt.
      apply wf_ord_Acc_irrelevant.
    - apply sup_least. intro i. apply succ_least.
      assert (Hxs': Desc A R xs).
      { generalize Hxs. rewrite Desc_frontways.
        destruct xs; intuition. apply d_nil.
      }
      assert (Hi : i < mk_wf_ord (Pow A R) (lex_exp A R) (exist _ xs Hxs') (wf_lex_exp A R HwfR _)).
      { rewrite <- Hindxs; auto with ord.
        apply t_step. apply desc_ltl; auto. }
      destruct (wf_lex_exp A R HwfR (exist (Desc A R) xs Hxs')) as [Hacc']. simpl in Hi.
      rewrite ord_lt_unfold in Hi. simpl in Hi.
      destruct Hi as [[[q Hq1] Hq2] Hi]. simpl in *.
      assert (Hxq1: Desc A R (x::q)).
      { rewrite Desc_frontways. destruct q; split; auto.
        generalize Hxs. rewrite Desc_frontways.
        destruct xs; auto. intro.
        inversion Hq2. red in Hq2. simpl in Hq2.
        intuition.
        inversion Hq2; subst.
        inversion H; subst; auto.
        apply r_step. apply R_trans with a0; auto.
        inversion Hq2; subst.
        apply r_step; auto.
        apply r_refl.
        generalize Hxs. rewrite Desc_frontways.
        intuition. }
      assert (Hxq2: Ltl A R (x::q) (x::xs)).
      { apply Lt_tl; auto. }
      rewrite ord_lt_unfold. simpl.
      exists (exist _ (exist _ (x::q) Hxq1) Hxq2). simpl.
      rewrite <- Hindxs; simpl; auto.
      apply addOrd_monotone; auto with ord.
      rewrite Hi.
      apply list_interp_correct1.
      apply t_step. auto.
  Qed.

  Lemma list_interp_correct: forall (xs:Pow A R) Hacc,
      mk_wf_ord (Pow A R) (lex_exp A R) xs Hacc ≈ list_interp (proj1_sig xs).
  Proof.
    intros. split. apply list_interp_correct1. apply list_interp_correct2.
  Qed.

  Theorem lex_exp_eq:
    wf_ord (lex_exp A R) (wf_lex_exp A R HwfR) ≈ expOrd ω (wf_ord R HwfR).
  Proof.
    unfold wf_ord.
    split.
    - apply strict_sup_least.
      intros [q Hq]. simpl.
      destruct q. simpl.

      { rewrite expOrd_unfold.
        rewrite <- lub_le1. simpl.
        apply succ_trans. unfold wf_ord_elt. simpl.
        destruct (wf_lex_exp A R HwfR (exist (Desc A R) [] Hq)); simpl.
        apply strict_sup_least.
        intros [[q' Hq'] H]; simpl.
        inversion H. }
      rewrite expOrd_unfold. rewrite <- lub_le2. simpl.
      rewrite <- (sup_le _ _ a).
      unfold wf_ord_elt.
      rewrite list_interp_correct.
      simpl.
      rewrite mulOrd_unfold.
      rewrite <- (sup_le _ _ (length q+1)%nat). simpl.
      apply ord_le_lt_trans with
        (expOrd ω (mk_wf_ord A R a (HwfR a)) * natOrdSize (length q + 1) + 0).
      2:{ apply addOrd_increasing. apply expOrd_nonzero. }
      rewrite addOrd_zero_r.
      rewrite natOrdSize_add. rewrite ordDistrib_left. simpl.
      rewrite mulOrd_one_r.
      apply addOrd_monotone; auto with ord.
      apply list_interp_dominated; auto.
    - rewrite expOrd_unfold.
      apply lub_least.
      { apply succ_least.
        rewrite ord_lt_unfold. simpl.
        exists (exist _ [] (d_nil _ _)). auto with ord. }
      simpl. apply sup_least; intro a.
      rewrite mulOrd_unfold. apply sup_least; intro i.
      apply ord_lt_le. rewrite ord_lt_unfold. simpl.
      set (q := repeat a (S i)).
      assert (Hq: Desc A R q).
      { subst q.
        induction i; simpl.
        { apply d_one. }
        apply Desc_frontways; auto.
        split; auto. apply r_refl. }
      exists (exist _ q Hq).
      unfold wf_ord_elt.
      rewrite list_interp_correct. simpl.
      unfold wf_ord_elt.
      subst q. clear Hq.
      induction i.
      + simpl.
        rewrite addOrd_zero_r.
        rewrite mulOrd_zero_r.
        rewrite addOrd_zero_l.
        auto with ord.
      + replace (S i) with (i+1)%nat at 1 by auto with arith.
        rewrite natOrdSize_add. simpl.
        rewrite ordDistrib_left.
        rewrite mulOrd_one_r.
        rewrite <- addOrd_assoc.
        apply addOrd_monotone; auto with ord.
  Qed.
End lex_exp.

Section list_ext.
  Variable A:Type.
  Variable R:A -> A -> Prop.

  Hypothesis HwfR: well_founded R.

  Fixpoint list_ext_interp (xs:list A) : Ord :=
    match xs with
    | [] => 0
    | x::xs => tree_selection (mk_wf_ord A R x (HwfR x)) ⊕ list_ext_interp xs
    end.

  Lemma list_ext_interp_app: forall xs ys,
      list_ext_interp (xs++ys) ≈ list_ext_interp xs ⊕ list_ext_interp ys.
  Proof.
    induction xs; simpl; intros.
    - rewrite naddOrd_comm. rewrite naddOrd_zero_r. auto with ord.
    - rewrite IHxs.
      apply naddOrd_assoc.
  Qed.

  Lemma list_ext_nil: forall l,
      clos_refl_trans (list A) (list_ext A R) [] l.
  Proof.
    intros. destruct l. apply rt_refl.
    apply clos_t_clos_rt.
    apply clos_trans_list_ext_nil_l.
    discriminate.
  Qed.

  Lemma list_ext_interp_le: forall xs Hxs,
    mk_wf_ord (list A) (list_ext A R) xs Hxs <= list_ext_interp xs.
  Proof.
    induction xs using (well_founded_induction (wf_clos_trans _ _ (wf_list_ext A R HwfR))).
    intros [Hxs]. simpl. apply strict_sup_least.
    intros [ys Hys]. simpl.
    inversion Hys; subst.
    rewrite (H (l1 ++ bs ++ l2)); auto.
    2:{ apply t_step; auto. }
    repeat rewrite list_ext_interp_app; simpl.
    apply naddOrd_increasing2.
    apply naddOrd_increasing1.
    destruct (HwfR a). simpl.
    assert (Hqs: exists qs:list
                             (strictSupOrd
                                (fun a1 : {a' : A | R a' a} =>
                                   tree_selection (mk_wf_ord A R (proj1_sig a1) (a0 (proj1_sig a1) (proj2_sig a1))))),
               pairwise (fun x y => tree_selection (mk_wf_ord A R x (HwfR x)) <= sz y)
                                      bs qs).
    { cut (clos_trans _ (list_ext A R) bs (l1 ++ a :: l2)).
      { clear Hys.
        induction H0; simpl.
        { exists nil. constructor. }
        intros. destruct IHForall as [qs Hqs].
        { apply t_trans with (x::l); auto.
          change (clos_trans _ (list_ext A R) ([] ++ l) ([x]++l)).
          apply clos_trans_list_ext_app_l.
          apply clos_trans_list_ext_nil_l. discriminate.
          apply rt_refl.
        }
        assert (Hx: clos_trans _ (list_ext A R) [x] (l1 ++ a:: l2)).
        { apply clos_rt_t with (l1 ++ x :: l2).
          { apply rt_trans with ([x] ++ l2).
            rewrite <- (app_nil_r [x]) at 1.
            apply (clos_refl_trans_list_ext_app_l _ _ [x] nil l2).
            apply list_ext_nil.
            simpl.
            apply (clos_refl_trans_list_ext_app_r _ _ [] l1 (x::l2)).
            apply list_ext_nil.
          }
          apply t_step.
          apply (list_ext_intro _ _ a [x] l1 l2).
          constructor; auto.
        }
        generalize (H [x] Hx (wf_list_ext A R HwfR [x])).
        destruct (wf_list_ext A R HwfR [x]); simpl; intros.
        exists (exist _ x H0 :: qs).
        constructor; simpl; auto.
        apply tree_selection_monotone.
        apply wf_ord_Acc_irrelevant. }

      apply clos_rt_t with (l1 ++ bs ++ l2).
      2:{ apply t_step. auto. }
      apply rt_trans with (bs ++ l2).
      { apply rt_trans with (bs ++ []).
        rewrite app_nil_r. apply rt_refl.
        apply clos_refl_trans_list_ext_app_l.
        apply list_ext_nil. }
      change (bs ++ l2) with ([] ++ bs ++ l2).
      apply clos_refl_trans_list_ext_app_r.
      apply list_ext_nil. }

    destruct Hqs as [qs Hqs].
    unfold iterated_smash_sum.
    rewrite ord_lt_unfold. exists qs. simpl.
    clear -Hqs.
    induction Hqs; simpl; auto with ord.
    apply naddOrd_monotone; auto with ord.
  Qed.

  Lemma list_ext_interp_lt: forall xs q,
      q < list_ext_interp xs ->
      exists l1, exists x, exists l2, exists q',
        xs = l1 ++ x :: l2 /\
        q' < tree_selection (mk_wf_ord A R x (HwfR x)) /\
          q <= list_ext_interp l1 ⊕ q' ⊕ list_ext_interp l2.
  Proof.
    induction xs. simpl; intros.
    { elim (zero_lt q); auto. }
    simpl; intros q H.
    rewrite naddOrd_unfold in H.
    apply lub_lt in H. destruct H.
    - rewrite ord_lt_unfold in H.
      destruct H as [q' Hq]. simpl in *.
      exists []. exists a. exists xs.
      exists q'.
      simpl; intuition auto with ord.
      rewrite (naddOrd_comm 0).
      rewrite naddOrd_zero_r.
      auto.
    - rewrite ord_lt_unfold in H.
      destruct H as [q' Hq]; simpl in *.
      destruct (IHxs q' ) as [l1 [x [l2 [q'' [?[??]]]]]]; auto with ord.
      exists (a::l1), x, l2, q''. simpl; intuition.
      rewrite H; auto.
      rewrite  Hq.
      rewrite <- naddOrd_assoc.
      apply naddOrd_monotone; auto with ord.
  Qed.

  Lemma tree_selection_lt: forall q x Hacc,
      q < tree_selection (mk_wf_ord A R x Hacc) ->
      exists xs, Forall (fun b => R b x) xs /\ q <= list_ext_interp xs.
  Proof.
    intros q x [Hacc]; simpl. intro H.
    unfold iterated_smash_sum in H. simpl in H.
    rewrite ord_lt_unfold in H. simpl in H.
    destruct H as [xs Hxs].
    exists (map (@proj1_sig _ (fun z => R z x)) xs).
    rewrite Hxs. simpl.
    clear q Hxs.
    induction xs; simpl; intuition auto with ord.
    - constructor; auto.
      destruct a; auto.
    - apply naddOrd_monotone; auto with ord.
      apply tree_selection_monotone.
      apply wf_ord_Acc_irrelevant.
  Qed.

  Lemma list_ext_interp_le2: forall xs Hxs,
    list_ext_interp xs <= mk_wf_ord (list A) (list_ext A R) xs Hxs.
  Proof.
    induction xs using (well_founded_induction (wf_list_ext A R HwfR)).
    intros [Hxs]. simpl.
    apply ord_le_intro.
    intros q Hq.
    destruct (list_ext_interp_lt xs q Hq) as [l1 [x [l2 [q' [?[??]]]]]].
    rewrite H2.
    destruct (tree_selection_lt q' x (HwfR x)) as [qs [Hqs1 Hqs2]]; auto.
    rewrite ord_lt_unfold. simpl.
    assert (Hext: list_ext A R (l1++qs++l2) xs).
    { rewrite H0.
      apply (list_ext_intro _ _ x qs l1 l2); auto.
    }
    exists (exist _ (l1++qs++l2) Hext). simpl.
    rewrite <- H; auto.
    repeat rewrite list_ext_interp_app.
    repeat apply naddOrd_monotone; auto with ord.
  Qed.

  Theorem list_ext_is_tree_selection:
    wf_ord (list_ext A R) (wf_list_ext A R HwfR) ≈ tree_selection (wf_ord R HwfR).
  Proof.
    split.
    - unfold wf_ord. simpl.
      apply strict_sup_least. intro xs. unfold iterated_smash_sum.
      rewrite ord_lt_unfold; simpl.
      exists xs.
      apply list_ext_interp_le.
    - unfold wf_ord. simpl. unfold iterated_smash_sum.
      apply strict_sup_least. simpl.
      intros xs.
      rewrite ord_lt_unfold. exists xs.
      simpl.
      apply list_ext_interp_le2.
  Qed.

  Lemma list_ext_permutation: simulation (list_ext A R) (list_ext A R) (@Permutation A).
  Proof.
    hnf; intros.
    inversion H; subst.
    apply Permutation_sym in H0.
    destruct (Permutation_vs_elt_inv _ _ _ H0) as [l3 [l4 Hl]].
    subst b.
    exists (l3 ++ bs ++ l4); split.
    - apply list_ext_intro; auto.
    - apply (Permutation_app_inv_m [a0]) in H0.
      apply Permutation_app_middle; auto.
      apply Permutation_sym. auto.
  Qed.

  Lemma wf_list_ext_perm: well_founded (rel_compose (@Permutation A) (list_ext A R)).
  Proof.
    apply wf_self_simulation_prefix; auto.
    hnf. apply Permutation_refl.
    hnf. apply Permutation_sym.
    hnf. apply Permutation_trans.
    apply list_ext_permutation.
    apply wf_list_ext; auto.
  Qed.

  Lemma wf_list_ext_perm_both: well_founded (rel_compose (rel_compose (@Permutation A) (list_ext A R)) (@Permutation A)).
  Proof.
    apply wf_self_simulation_suffix; auto.
    hnf. apply Permutation_refl.
    hnf. apply Permutation_trans.
    { hnf; simpl.
      intros a a' b [c [H1 H2]] H3.
      destruct (list_ext_permutation a c b) as [q [H4 H5]]; auto.
      exists q; split; auto.
      - exists q; split; auto with ord.
      - apply Permutation_trans with c; auto. }
    apply wf_list_ext_perm; auto.
  Qed.

End list_ext.
