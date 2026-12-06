(** * Countable ordinals

    Countable (ω-branching) ordinals [countableOrd], the ordinal Ω of all of
    them, and presented operations on them, each shown to denote the
    corresponding operation on [Ord].  The file is organised as follows.

    - Presented operations: joins, countable suprema, iterated fixpoints.
    - Arithmetic: a generic fold, and from it addition, multiplication and
      exponentiation.
    - Fixpoint enumeration, Veblen functions and Schütte's column function,
      giving explicit trees for ε, φ, Γ₀, φ(ξ,0,x), the E-numbers and the
      small and large Veblen ordinals.
    - The ordinal Ω: it is the least ordinal closed under countable
      suprema, and the converse (regularity) is where choice enters.
      Presented families need no choice.
    - Intersections of closed unbounded subsets of Ω, proved choice-free
      for presented clubs and with dependent choice for semantic ones.

    Everything is axiom-free except for the explicit choice hypotheses
    named in the statements. *)

From Stdlib Require Import Setoid.
From Stdlib Require Import Morphisms.
From Stdlib Require Import Program.Basics.
From Stdlib Require Import ChoiceFacts.
From Stdlib Require Import Arith.
From Stdlib Require Import Lia.
From Stdlib Require Cantor.

Unset Printing Records.

From Ordinal Require Import Defs.
From Ordinal Require Import Operators.
From Ordinal Require Import Arith.
From Ordinal Require Import Reflection.
From Ordinal Require Import Fixpoints.
From Ordinal Require Import VeblenDefs.
From Ordinal Require Import SchutteColumn.
From Ordinal Require Import SchutteColumnFacts.

Open Scope ord_scope.

(** * Countable trees *)

Scheme All for option.

Inductive countableOrd : Set :=
  cord { cordSize :> nat -> option countableOrd }.

Fixpoint countableToOrd (x:countableOrd) : Ord :=
  match x with
  | cord f => ord { n:nat | f n <> None }
                (fun x => match f (proj1_sig x) with
                          | None => 0
                          | Some y => countableToOrd y
                          end)
  end.

Canonical Structure Ω := ord countableOrd countableToOrd.

(** * Presented operations on trees

    Each operation on trees is accompanied by a [reflects] lemma saying
    that it denotes the corresponding operation on [Ord]. *)

Definition czero: Ω := cord (fun _ => None).
Definition csucc (x:Ω) : Ω := cord (fun _ => Some x).

Definition club (x y:Ω) : Ω :=
  cord (fun n => match n mod 2 with
                 | O => cordSize x (n / 2)
                 | S _ => cordSize y (n / 2)
                 end).

Definition citer_f (f: Ω -> Ω) (base:Ω) : nat -> Ω :=
  fix citer_f (n:nat) : Ω :=
    match n with
    | 0 => base
    | S n' => f (citer_f n')
    end.

(** Countable supremum, by dovetailing the child sequences along the
    Cantor pairing function. *)
Definition csup (f: nat -> countableOrd) : countableOrd :=
  cord (fun k => let (i,j) := Cantor.of_nat k in cordSize (f i) j).

Definition cfixOrd (f: Ω -> Ω) (x:Ω): Ω := csup (citer_f f x).

Lemma some_neq_none: forall A (x:A), Some x <> None.
Proof.
  intros; discriminate.
Qed.


Definition reflects := reflects countableOrd countableToOrd (fun _ => True).

Lemma rapp S T f g x y :
  reflects (S ==> T) f g -> reflects S x y -> reflects T (f x) (g y).
Proof.
  intros; eapply reflects_app; eauto.
Qed.

Lemma reflects_czero: reflects ORD 0 czero.
Proof.
  hnf; simpl; intuition.
  split; rewrite ord_le_unfold; simpl.
  - intros [].
  - intros [n H]. elim H; auto.
Qed.

Lemma reflects_csucc: reflects (ORD ==> ORD) succOrd csucc.
Proof.
  hnf; simpl; intuition.
  split.
  - apply succ_least.
    rewrite ord_lt_unfold; simpl.
    exists (exist _ O (some_neq_none _ _ )).
    apply H0.
  - rewrite ord_le_unfold; simpl. intros _.
    rewrite ord_lt_unfold. simpl. exists tt.
    apply H0.
Qed.

Lemma cto_child (a:countableOrd) n y :
  cordSize a n = Some y -> countableToOrd y < countableToOrd a.
Proof.
  destruct a as [f]; simpl; intro H; simpl in H.
  rewrite ord_lt_unfold. simpl.
  assert (Hn: f n <> None) by (rewrite H; discriminate).
  exists (exist _ n Hn). simpl.
  rewrite H. apply ord_le_refl.
Qed.

Lemma cto_le (a:countableOrd) (z:Ord) :
  (forall n y, cordSize a n = Some y -> countableToOrd y < z) ->
  countableToOrd a <= z.
Proof.
  destruct a as [f]; simpl; intro H.
  rewrite ord_le_unfold; intros [n Hn]; simpl.
  simpl in H.
  case_eq (f n); [ intros y E | intro E; exfalso; apply Hn; exact E ].
  eapply H; exact E.
Qed.

Lemma club_correct (a1 a2:countableOrd) :
  countableToOrd a1 ⊔ countableToOrd a2 ≈ countableToOrd (club a1 a2).
Proof.
  split.
  - apply lub_least.
    + apply cto_le; intros n y Hy.
      eapply ord_lt_le_trans; [ eapply cto_child with (a := club a1 a2) (n := (2*n)%nat) | ].
      * unfold club; cbn [cordSize].
        assert (E1: ((2*n) mod 2 = 0)%nat) by (symmetry; apply Nat.mod_unique with (q:=n) (r:=0%nat); lia).
        assert (E2: ((2*n)/2 = n)%nat) by (symmetry; apply Nat.div_unique with (r:=0%nat); lia).
        rewrite E1, E2. exact Hy.
      * apply ord_le_refl.
    + apply cto_le; intros n y Hy.
      eapply ord_lt_le_trans; [ eapply cto_child with (a := club a1 a2) (n := (2*n+1)%nat) | ].
      * unfold club; cbn [cordSize].
        assert (E1: ((2*n+1) mod 2 = 1)%nat) by (symmetry; apply Nat.mod_unique with (q:=n) (r:=1%nat); lia).
        assert (E2: ((2*n+1)/2 = n)%nat) by (symmetry; apply Nat.div_unique with (r:=1%nat); lia).
        rewrite E1, E2. exact Hy.
      * apply ord_le_refl.
  - apply (cto_le (club a1 a2)); intros n y Hy.
    unfold club in Hy; cbn [cordSize] in Hy.
    destruct (n mod 2).
    + eapply ord_lt_le_trans; [ eapply cto_child; exact Hy | ].
      apply lub_le1.
    + eapply ord_lt_le_trans; [ eapply cto_child; exact Hy | ].
      apply lub_le2.
Qed.

Lemma reflects_club: reflects (ORD ==> ORD ==> ORD) lubOrd club.
Proof.
  hnf; simpl; intros x1 a1 [H1 _] x2 a2 [H2 _].
  split; auto.
  rewrite H1, H2. apply club_correct.
Qed.

Lemma csup_correct (f: nat -> countableOrd) :
  supOrd (fun i => countableToOrd (f i)) ≈ countableToOrd (csup f).
Proof.
  split.
  - apply sup_least; intro i.
    apply cto_le; intros n y Hy.
    eapply cto_child with (a := csup f) (n := Cantor.to_nat (i,n)).
    unfold csup; cbn [cordSize]. rewrite Cantor.cancel_of_to. exact Hy.
  - apply (cto_le (csup f)); intros k y Hy.
    unfold csup in Hy; cbn [cordSize] in Hy.
    destruct (Cantor.of_nat k) as [i j].
    eapply ord_lt_le_trans; [ eapply cto_child; exact Hy | ].
    apply (sup_le _ (fun i => countableToOrd (f i)) i).
Qed.

Lemma citer_reflects: forall f g x y,
    reflects (ORD ==> ORD) f g ->
    reflects ORD x y ->
    forall i, reflects ORD (iter_f f x i) (citer_f g y i).
Proof.
  intros f g x y Hfg Hxy.
  induction i; simpl; auto.
  apply reflects_app; auto.
Qed.

Lemma cfixOrd_reflects:
  reflects ((ORD ==> ORD) ==> ORD ==> ORD) fixOrd cfixOrd.
Proof.
  hnf; simpl; intros f g Hfg x y [Hxy _].
  split; auto.
  unfold fixOrd, cfixOrd.
  rewrite <- (csup_correct (citer_f g y)).
  split; apply sup_least; intro i;
    destruct (citer_reflects f g x y Hfg (conj Hxy I) i) as [[R1 R2] _].
  - apply ord_le_trans with (countableToOrd (citer_f g y i)); auto.
    apply (sup_le _ (fun i => countableToOrd (citer_f g y i)) i).
  - apply ord_le_trans with (iter_f f x i); auto.
    apply (sup_le _ (iter_f f x) i).
Qed.

(** * Arithmetic

    Addition, multiplication and exponentiation are all instances of
    [foldOrd].  We define the corresponding fold on countable trees by
    recursion over the tree, and show that it reflects [foldOrd]. *)

Fixpoint cfold (z:countableOrd) (s:countableOrd -> countableOrd) (x:countableOrd)
  : countableOrd :=
  match x with
  | cord f =>
      club z (csup (fun n => match f n with
                             | None => czero
                             | Some y => s (cfold z s y)
                             end))
  end.

Lemma cfold_correct z zc (s:Ord -> Ord) (sc:countableOrd -> countableOrd) :
  z ≈ countableToOrd zc ->
  (forall x a, x ≈ countableToOrd a -> s x ≈ countableToOrd (sc a)) ->
  forall a, foldOrd z s (countableToOrd a) ≈ countableToOrd (cfold zc sc a).
Proof.
  intros Hz Hs.
  induction a as [f IH].
  cbn [cfold].
  rewrite <- club_correct.
  rewrite <- (csup_correct (fun n => match f n with
                                     | None => czero
                                     | Some y => sc (cfold zc sc y)
                                     end)).
  rewrite <- Hz.
  split.
  - simpl. apply lub_least.
    + apply lub_le1.
    + apply sup_least. intros [n Hn]. simpl.
      destruct (f n) as [y|] eqn:E.
      * assert (Hy: foldOrd z s (countableToOrd y) ≈ countableToOrd (cfold zc sc y)).
        { specialize (IH n). rewrite E in IH. inversion IH; assumption. }
        rewrite (Hs _ _ Hy).
        apply ord_le_trans with (countableToOrd (sc (cfold zc sc y))).
        { apply ord_le_refl. }
        rewrite <- lub_le2.
        refine (ord_le_trans _ _ _ _ (sup_le _ _ n)). simpl.
        rewrite E. apply ord_le_refl.
      * exfalso; apply Hn; reflexivity.
  - apply lub_least.
    + apply lub_le1.
    + apply sup_least. intro n.
      destruct (f n) as [y|] eqn:E.
      * assert (Hy: foldOrd z s (countableToOrd y) ≈ countableToOrd (cfold zc sc y)).
        { specialize (IH n). rewrite E in IH. inversion IH; assumption. }
        rewrite <- (Hs _ _ Hy).
        simpl. rewrite <- lub_le2.
        assert (Hn: f n <> None) by (rewrite E; discriminate).
        rewrite <- (sup_le _ _ (exist _ n Hn)). simpl.
        rewrite E. apply ord_le_refl.
      * apply (cto_le czero); intros k y Hy; discriminate Hy.
Qed.

Fixpoint cnat (n:nat) : countableOrd :=
  match n with
  | O => czero
  | S k => csucc (cnat k)
  end.

Definition comega : countableOrd := cord (fun n => Some (cnat n)).

Lemma reflects_cnat: forall n, reflects ORD (natOrdSize n) (cnat n).
Proof.
  induction n; simpl.
  - apply reflects_czero.
  - exact (rapp _ _ _ _ _ _ reflects_csucc IHn).
Qed.

Lemma reflects_comega : reflects ORD ω comega.
Proof.
  split; [ | exact I ].
  split.
  - rewrite ord_le_unfold; intro n.
    destruct (reflects_cnat n) as [[R1 R2] _].
    simpl. rewrite R1.
    apply (cto_child comega n (cnat n)). reflexivity.
  - apply (cto_le comega); intros n y Hy.
    cbn [cordSize comega] in Hy. injection Hy as <-.
    destruct (reflects_cnat n) as [[R1 R2] _].
    rewrite ord_lt_unfold. exists n. exact R2.
Qed.

Lemma reflects_cone : reflects ORD 1 (csucc czero).
Proof.
  exact (rapp _ _ _ _ _ _ reflects_csucc reflects_czero).
Qed.

Local Transparent addOrd expOrd.

Definition cadd (x y:countableOrd) : countableOrd := cfold x csucc y.

Lemma reflects_cadd : reflects (ORD ==> ORD ==> ORD) addOrd cadd.
Proof.
  hnf; simpl; intros x1 a1 [H1 _] x2 a2 [H2 _].
  split; [ | exact I ].
  rewrite H1, H2. unfold addOrd, cadd.
  apply cfold_correct; [ reflexivity | ].
  intros x a Hx. exact (proj1 (rapp ORD ORD _ _ x a reflects_csucc (conj Hx I))).
Qed.

Lemma mulOrd_foldOrd x y : x * y ≈ foldOrd 0 (fun a => a + x) y.
Proof.
  induction y as [B g IH].
  rewrite mulOrd_unfold, foldOrd_unfold.
  split.
  - apply sup_least; intro i.
    rewrite <- lub_le2.
    rewrite <- (sup_le _ _ i).
    rewrite (IH i). apply ord_le_refl.
  - apply lub_least.
    + apply zero_least.
    + apply sup_least; intro i.
      rewrite <- (sup_le _ _ i).
      rewrite (IH i). apply ord_le_refl.
Qed.

Definition cmul (x y:countableOrd) : countableOrd :=
  cfold czero (fun a => cadd a x) y.

Lemma reflects_cmul : reflects (ORD ==> ORD ==> ORD) mulOrd cmul.
Proof.
  hnf; simpl; intros x1 a1 [H1 _] x2 a2 [H2 _].
  split; [ | exact I ].
  rewrite H1, H2. unfold cmul.
  rewrite mulOrd_foldOrd.
  apply cfold_correct.
  - exact (proj1 reflects_czero).
  - intros x a Hx.
    exact (proj1 (rapp ORD ORD _ _ _ _ (rapp ORD (ORD ==> ORD) _ _ x a reflects_cadd (conj Hx I)) (conj (reflexivity _) I))).
Qed.

Definition cexp (x y:countableOrd) : countableOrd :=
  cfold (csucc czero) (fun a => cmul a x) y.

Lemma reflects_cexp : reflects (ORD ==> ORD ==> ORD) expOrd cexp.
Proof.
  hnf; simpl; intros x1 a1 [H1 _] x2 a2 [H2 _].
  split; [ | exact I ].
  rewrite H1, H2. unfold cexp, expOrd.
  apply cfold_correct.
  - exact (proj1 reflects_cone).
  - intros x a Hx.
    exact (proj1 (rapp ORD ORD _ _ _ _ (rapp ORD (ORD ==> ORD) _ _ x a reflects_cmul (conj Hx I)) (conj (reflexivity _) I))).
Qed.


(** * Enumerating fixpoints and the Veblen functions on countable trees

    [enum_fixpoints] and [veblen] are defined by recursion on the structure
    of an [Ord].  Here we give the same recursions on [countableOrd] and show
    that they reflect the originals, so that Γ₀ and its relatives are
    realised by explicit countable trees.  No choice or regularity is
    used: everything is built from the presented operations [club], [csup]
    and [cfixOrd] of [Countable.v]. *)


(** ** Mapping over the children of a tree *)

Definition cmap (H : countableOrd -> countableOrd) (y : countableOrd)
  : countableOrd :=
  match y with
  | cord h => cord (fun n => match h n with
                             | None => None
                             | Some y' => Some (H y')
                             end)
  end.

Lemma strict_sup_children (y : countableOrd) (G : Ord -> Ord)
  (H : countableOrd -> countableOrd) :
  (forall n y', cordSize y n = Some y' ->
                G (countableToOrd y') ≈ countableToOrd (H y')) ->
  strictSupOrd (fun a : ordCarrier (countableToOrd y) => G (countableToOrd y a))
  ≈ countableToOrd (cmap H y).
Proof.
  destruct y as [h]; intro HG.
  split.
  - unfold strictSupOrd. rewrite ord_le_unfold. intros [n Hn]. simpl.
    destruct (h n) as [y'|] eqn:E.
    + eapply ord_le_lt_trans; [ exact (proj1 (HG n y' E)) | ].
      apply (cto_child (cmap H (cord h)) n (H y')).
      cbn [cmap cordSize]. rewrite E. reflexivity.
    + exfalso; apply Hn; reflexivity.
  - apply (cto_le (cmap H (cord h))); intros n y Hy.
    cbn [cmap cordSize] in Hy.
    destruct (h n) as [y'|] eqn:E; [ | discriminate ].
    injection Hy as <-.
    assert (Hn: h n <> None) by (rewrite E; discriminate).
    unfold strictSupOrd. rewrite ord_lt_unfold. exists (exist _ n Hn). simpl.
    rewrite E. exact (proj2 (HG n y' E)).
Qed.

Lemma sup_children (g : nat -> option countableOrd) (P : Ord -> Ord)
  (Q : countableOrd -> countableOrd) :
  (forall n y, g n = Some y -> P (countableToOrd y) ≈ countableToOrd (Q y)) ->
  supOrd (fun a : ordCarrier (countableToOrd (cord g)) =>
            P (countableToOrd (cord g) a))
  ≈ countableToOrd (csup (fun n => match g n with
                                   | None => czero
                                   | Some y => Q y
                                   end)).
Proof.
  intro HP.
  rewrite <- csup_correct.
  split.
  - apply sup_least. intros [n Hn]. simpl.
    destruct (g n) as [y|] eqn:E.
    + rewrite (HP n y E).
      refine (ord_le_trans _ _ _ _ (sup_le _ _ n)). simpl.
      rewrite E. apply ord_le_refl.
    + exfalso; apply Hn; reflexivity.
  - apply sup_least. intro n.
    destruct (g n) as [y|] eqn:E.
    + eapply ord_le_trans; [ exact (proj2 (HP n y E)) | ].
      assert (Hn: g n <> None) by (rewrite E; discriminate).
      refine (ord_le_trans _ _ _ _ (sup_le _ _ (exist _ n Hn))). simpl.
      rewrite E. apply ord_le_refl.
    + apply (cto_le czero); intros k y Hy; discriminate Hy.
Qed.

Lemma reflects_fn (f : Ord -> Ord) (fc : countableOrd -> countableOrd) :
  (forall x a, x ≈ countableToOrd a -> f x ≈ countableToOrd (fc a)) ->
  reflects (ORD ==> ORD) f fc.
Proof.
  intros H x a [Hx _]. split; [ exact (H x a Hx) | exact I ].
Qed.

Lemma fixOrd_correct (f : Ord -> Ord) (fc : countableOrd -> countableOrd)
  (Hf : forall x a, x ≈ countableToOrd a -> f x ≈ countableToOrd (fc a))
  (x : Ord) (a : countableOrd) :
  x ≈ countableToOrd a -> fixOrd f x ≈ countableToOrd (cfixOrd fc a).
Proof.
  intro Hx.
  exact (proj1 (rapp ORD ORD _ _ _ _
           (rapp (ORD ==> ORD) (ORD ==> ORD) _ _ _ _ cfixOrd_reflects
                 (reflects_fn f fc Hf))
           (conj Hx I))).
Qed.

(** ** Enumerating fixpoints *)

Fixpoint cenum (fc : countableOrd -> countableOrd) (x : countableOrd)
  : countableOrd :=
  match x with
  | cord g => cfixOrd fc (cord (fun n => match g n with
                                         | None => None
                                         | Some y => Some (cenum fc y)
                                         end))
  end.

Theorem cenum_correct (f : Ord -> Ord) (fc : countableOrd -> countableOrd)
  (Hf : forall x a, x ≈ countableToOrd a -> f x ≈ countableToOrd (fc a)) :
  forall x, enum_fixpoints f (countableToOrd x) ≈
            countableToOrd (cenum fc x).
Proof.
  induction x as [g IH].
  assert (E: enum_fixpoints f (countableToOrd (cord g)) =
             fixOrd f (strictSupOrd (fun a : ordCarrier (countableToOrd (cord g)) =>
                          enum_fixpoints f (countableToOrd (cord g) a)))).
  { reflexivity. }
  rewrite E.
  change (cenum fc (cord g)) with (cfixOrd fc (cmap (cenum fc) (cord g))).
  apply fixOrd_correct; auto.
  apply strict_sup_children.
  intros n y' Hy. cbn [cordSize] in Hy.
  specialize (IH n). rewrite Hy in IH. inversion IH; assumption.
Qed.

(** ** The Veblen hierarchy *)

Fixpoint cveblen (fc : countableOrd -> countableOrd) (b : countableOrd)
  : countableOrd -> countableOrd :=
  fix inner (y : countableOrd) : countableOrd :=
    match b, y with
    | cord g, cord h =>
        club (fc y)
             (csup (fun n =>
                      match g n with
                      | None => czero
                      | Some a =>
                          cfixOrd (cveblen fc a)
                                  (cord (fun k => match h k with
                                                  | None => None
                                                  | Some y' => Some (inner y')
                                                  end))
                      end))
    end.

Lemma cveblen_unfold fc g h :
  cveblen fc (cord g) (cord h) =
  club (fc (cord h))
       (csup (fun n =>
                match g n with
                | None => czero
                | Some a => cfixOrd (cveblen fc a)
                                    (cmap (cveblen fc (cord g)) (cord h))
                end)).
Proof. reflexivity. Qed.

Section veblen_correct.
  Variable f : Ord -> Ord.
  Variable fc : countableOrd -> countableOrd.
  Hypothesis Hmono : forall x y, x ≤ y -> f x ≤ f y.
  Hypothesis Hf : forall x a, x ≈ countableToOrd a ->
                              f x ≈ countableToOrd (fc a).

  Lemma veblen_proper b b' x x' :
    b ≈ b' -> x ≈ x' -> veblen f b x ≈ veblen f b' x'.
  Proof.
    intros [Hb1 Hb2] [Hx1 Hx2]; split.
    - transitivity (veblen f b x').
      + apply (veblen_monotone f Hmono b); exact Hx1.
      + apply (veblen_monotone_first f Hmono b'); exact Hb1.
    - transitivity (veblen f b' x).
      + apply (veblen_monotone f Hmono b'); exact Hx2.
      + apply (veblen_monotone_first f Hmono b); exact Hb2.
  Qed.

  Theorem cveblen_correct : forall b y,
    veblen f (countableToOrd b) (countableToOrd y) ≈
    countableToOrd (cveblen fc b y).
  Proof.
    induction b as [g IHg].
    intro y. induction y as [h IHh].
    rewrite (veblen_unroll f (countableToOrd (cord g)) (countableToOrd (cord h))).
    rewrite cveblen_unfold.
    rewrite <- club_correct.
    set (base := strictSupOrd (fun a : ordCarrier (countableToOrd (cord h)) =>
                   veblen f (countableToOrd (cord g)) (countableToOrd (cord h) a))).
    assert (Hbase : base ≈ countableToOrd (cmap (cveblen fc (cord g)) (cord h))).
    { apply strict_sup_children.
      intros k y' Hy. cbn [cordSize] in Hy.
      pose proof (IHh k) as IHk. rewrite Hy in IHk.
      inversion IHk; assumption. }
    assert (HB : supOrd (fun a : ordCarrier (countableToOrd (cord g)) =>
                   fixOrd (veblen f (countableToOrd (cord g) a)) base)
                 ≈ countableToOrd
                     (csup (fun n =>
                        match g n with
                        | None => czero
                        | Some a => cfixOrd (cveblen fc a)
                                      (cmap (cveblen fc (cord g)) (cord h))
                        end))).
    { refine (sup_children g (fun α => fixOrd (veblen f α) base)
               (fun a => cfixOrd (cveblen fc a)
                           (cmap (cveblen fc (cord g)) (cord h))) _).
      intros n a Hn.
      assert (IHa : forall y, veblen f (countableToOrd a) (countableToOrd y) ≈
                              countableToOrd (cveblen fc a y)).
      { pose proof (IHg n) as IHn. rewrite Hn in IHn.
        inversion IHn; assumption. }
      apply fixOrd_correct; [ | exact Hbase ].
      intros x xc Hx.
      rewrite (veblen_proper (countableToOrd a) (countableToOrd a) x
                 (countableToOrd xc) (reflexivity _) Hx).
      apply IHa. }
    rewrite (Hf _ _ (reflexivity _)).
    rewrite HB.
    reflexivity.
  Qed.
End veblen_correct.

(** ** Instances: ω^x, ε, φ and Γ *)

Definition cpowOmega (a : countableOrd) : countableOrd := cexp comega a.

Lemma cpowOmega_correct x a :
  x ≈ countableToOrd a -> powOmega x ≈ countableToOrd (cpowOmega a).
Proof.
  intro Hx.
  exact (proj1 (rapp ORD ORD _ _ _ _
           (rapp ORD (ORD ==> ORD) expOrd cexp ω comega
              reflects_cexp reflects_comega) (conj Hx I))).
Qed.

Definition cε (x : countableOrd) : countableOrd := cenum cpowOmega x.

Theorem cε_correct x : ε (countableToOrd x) ≈ countableToOrd (cε x).
Proof. exact (cenum_correct powOmega cpowOmega cpowOmega_correct x). Qed.

(** The tree operation [cε] denotes [ε] on every argument, not only on trees:
    [ε] respects [≈]. *)
Lemma reflects_cε : reflects (ORD ==> ORD) ε cε.
Proof.
  apply reflects_fn. intros x a [Hx1 Hx2].
  rewrite <- (cε_correct a).
  split; apply ε_monotone; assumption.
Qed.

(** The least ε-number. *)
Definition cε₀ : countableOrd := cε czero.

Theorem cε₀_correct : ε 0 ≈ countableToOrd cε₀.
Proof.
  exact (proj1 (rapp ORD ORD _ _ _ _ reflects_cε reflects_czero)).
Qed.

Definition cφ (a : countableOrd) : countableOrd -> countableOrd :=
  cveblen cpowOmega a.

Theorem cφ_correct a x :
  veblen powOmega (countableToOrd a) (countableToOrd x) ≈
  countableToOrd (cφ a x).
Proof.
  apply (cveblen_correct powOmega cpowOmega powOmega_monotone
           cpowOmega_correct).
Qed.

Definition cΓ (x : countableOrd) : countableOrd :=
  cenum (fun a => cφ a czero) x.

Theorem cΓ_correct x : Γ (countableToOrd x) ≈ countableToOrd (cΓ x).
Proof.
  unfold Γ, cΓ.
  apply cenum_correct.
  intros y a Hy.
  rewrite <- (cφ_correct a czero).
  apply veblen_proper; auto using powOmega_monotone, cpowOmega_correct.
  - exact (proj1 (reflects_czero)).
Qed.

Definition cΓ₀ : countableOrd := cΓ czero.

Theorem cΓ₀_correct : Γ 0 ≈ countableToOrd cΓ₀.
Proof.
  unfold cΓ₀. rewrite <- (cΓ_correct czero).
  destruct reflects_czero as [[Z1 Z2] _].
  split; apply Γ_monotone; assumption.
Qed.


(** ** Schütte's column function

    [schutte_column f β α x] recurses on three ordinals at once, and
    changes the base function [f] in its recursive calls.  The tree version
    follows the same recursion: the two [sup]s over the children of [β] and
    [α] become nested [csup]s, and the base of the inner fixpoint is the
    previous values at the children of [x]. *)

Fixpoint ccol (fc : countableOrd -> countableOrd) (b : countableOrd)
  : countableOrd -> countableOrd -> countableOrd :=
  fix inner_a (a : countableOrd) : countableOrd -> countableOrd :=
    fix inner_x (x : countableOrd) : countableOrd :=
      match b, a, x with
      | cord gb, cord ga, cord hx =>
          club (fc (cadd a x))
               (csup (fun n =>
                  match gb n with
                  | None => czero
                  | Some b' =>
                      csup (fun m =>
                        match ga m with
                        | None => czero
                        | Some a' =>
                            cfixOrd (fun d => ccol (inner_a a') b' d czero)
                                    (cord (fun k => match hx k with
                                                    | None => None
                                                    | Some x' => Some (inner_x x')
                                                    end))
                        end)
                  end))
      end.

Lemma ccol_unfold fc gb ga hx :
  ccol fc (cord gb) (cord ga) (cord hx) =
  club (fc (cadd (cord ga) (cord hx)))
       (csup (fun n =>
          match gb n with
          | None => czero
          | Some b' =>
              csup (fun m =>
                match ga m with
                | None => czero
                | Some a' =>
                    cfixOrd (fun d => ccol (ccol fc (cord gb) a') b' d czero)
                            (cmap (ccol fc (cord gb) (cord ga)) (cord hx))
                end)
          end)).
Proof. reflexivity. Qed.

Lemma cadd_correct a x :
  countableToOrd a + countableToOrd x ≈ countableToOrd (cadd a x).
Proof.
  exact (proj1 (rapp ORD ORD _ _ _ _
           (rapp ORD (ORD ==> ORD) addOrd cadd _ _ reflects_cadd
                 (conj (reflexivity _) I))
           (conj (reflexivity _) I))).
Qed.

Theorem ccol_correct : forall b f fc,
  (forall x y, x ≤ y -> f x ≤ f y) ->
  (forall x a, x ≈ countableToOrd a -> f x ≈ countableToOrd (fc a)) ->
  forall a x,
    schutte_column f (countableToOrd b) (countableToOrd a) (countableToOrd x) ≈
    countableToOrd (ccol fc b a x).
Proof.
  induction b as [gb IHb].
  intros f fc Hmono Hf a.
  induction a as [ga IHa].
  intro x. induction x as [hx IHx].
  rewrite (schutte_column_unroll f (countableToOrd (cord gb))
             (countableToOrd (cord ga)) (countableToOrd (cord hx))).
  rewrite ccol_unfold.
  rewrite <- club_correct.
  set (base := strictSupOrd (fun i : ordCarrier (countableToOrd (cord hx)) =>
                 schutte_column f (countableToOrd (cord gb))
                   (countableToOrd (cord ga)) (sz i))).
  assert (Hbase : base ≈ countableToOrd
            (cmap (ccol fc (cord gb) (cord ga)) (cord hx))).
  { apply strict_sup_children.
    intros k x' Hk. cbn [cordSize] in Hk.
    pose proof (IHx k) as IHk. rewrite Hk in IHk.
    inversion IHk; assumption. }
  assert (HB : supOrd (fun b : ordCarrier (countableToOrd (cord gb)) =>
                 supOrd (fun a : ordCarrier (countableToOrd (cord ga)) =>
                   fixOrd (fun d => schutte_column
                             (schutte_column f (countableToOrd (cord gb))
                                (sz a))
                             (sz b) d 0) base))
               ≈ countableToOrd
                   (csup (fun n =>
                     match gb n with
                     | None => czero
                     | Some b' =>
                         csup (fun m =>
                           match ga m with
                           | None => czero
                           | Some a' =>
                               cfixOrd (fun d => ccol (ccol fc (cord gb) a') b' d czero)
                                       (cmap (ccol fc (cord gb) (cord ga)) (cord hx))
                           end)
                     end))).
  { refine (sup_children gb
              (fun bv => supOrd (fun a : ordCarrier (countableToOrd (cord ga)) =>
                 fixOrd (fun d => schutte_column
                           (schutte_column f (countableToOrd (cord gb))
                              (sz a)) bv d 0) base))
              (fun b' => csup (fun m =>
                 match ga m with
                 | None => czero
                 | Some a' =>
                     cfixOrd (fun d => ccol (ccol fc (cord gb) a') b' d czero)
                             (cmap (ccol fc (cord gb) (cord ga)) (cord hx))
                 end)) _).
    intros n b' Hn.
    assert (IHb' : forall f fc,
              (forall x y, x ≤ y -> f x ≤ f y) ->
              (forall x a, x ≈ countableToOrd a -> f x ≈ countableToOrd (fc a)) ->
              forall a x, schutte_column f (countableToOrd b') (countableToOrd a)
                            (countableToOrd x) ≈ countableToOrd (ccol fc b' a x)).
    { pose proof (IHb n) as IHn. rewrite Hn in IHn. inversion IHn; assumption. }
    refine (sup_children ga
              (fun av => fixOrd (fun d => schutte_column
                           (schutte_column f (countableToOrd (cord gb)) av)
                           (countableToOrd b') d 0) base)
              (fun a' => cfixOrd (fun d => ccol (ccol fc (cord gb) a') b' d czero)
                                 (cmap (ccol fc (cord gb) (cord ga)) (cord hx))) _).
    intros m a' Hm.
    assert (IHa' : forall x, schutte_column f (countableToOrd (cord gb))
                       (countableToOrd a') (countableToOrd x) ≈
                       countableToOrd (ccol fc (cord gb) a' x)).
    { pose proof (IHa m) as IHm. rewrite Hm in IHm. inversion IHm; assumption. }
    set (f' := schutte_column f (countableToOrd (cord gb)) (countableToOrd a')).
    assert (Hmono' : forall x y, x ≤ y -> f' x ≤ f' y).
    { intros x y Hxy. unfold f'.
      apply schutte_column_monotone; auto. reflexivity. }
    assert (Hf' : forall x a, x ≈ countableToOrd a ->
                    f' x ≈ countableToOrd (ccol fc (cord gb) a' a)).
    { intros x xc Hx. unfold f'.
      transitivity (schutte_column f (countableToOrd (cord gb))
                      (countableToOrd a') (countableToOrd xc)).
      - split.
        + exact (schutte_column_monotone f _ _ _ _ _ Hmono (ord_le_refl _) (proj1 Hx)).
        + exact (schutte_column_monotone f _ _ _ _ _ Hmono (ord_le_refl _) (proj2 Hx)).
      - exact (IHa' xc). }
    apply fixOrd_correct; [ | exact Hbase ].
    intros d dc Hd.
    destruct reflects_czero as [[Z1 Z2] _].
    transitivity (schutte_column f' (countableToOrd b') (countableToOrd dc)
                    (countableToOrd czero)).
    - split.
      + exact (schutte_column_monotone f' _ _ _ _ _ Hmono' (proj1 Hd) Z1).
      + exact (schutte_column_monotone f' _ _ _ _ _ Hmono' (proj2 Hd) Z2).
    - exact (IHb' f' (ccol fc (cord gb) a') Hmono' Hf' dc czero). }
  rewrite (Hf _ _ (cadd_correct _ _)).
  rewrite HB.
  reflexivity.
Qed.


(** The column function is monotone in all its arguments, so the theorem
    holds for any ordinals equivalent to the trees. *)
Corollary ccol_reflects f fc :
  (forall x y, x ≤ y -> f x ≤ f y) ->
  (forall x a, x ≈ countableToOrd a -> f x ≈ countableToOrd (fc a)) ->
  forall β b α a x xc,
    β ≈ countableToOrd b -> α ≈ countableToOrd a -> x ≈ countableToOrd xc ->
    schutte_column f β α x ≈ countableToOrd (ccol fc b a xc).
Proof.
  intros Hmono Hf β b α a x xc [Hb1 Hb2] [Ha1 Ha2] [Hx1 Hx2].
  rewrite <- (ccol_correct b f fc Hmono Hf a xc).
  split.
  - exact (schutte_column_monotone_full f f _ _ _ _ _ _ Hmono Hmono
             (fun _ => ord_le_refl _) Hb1 Ha1 Hx1).
  - exact (schutte_column_monotone_full f f _ _ _ _ _ _ Hmono Hmono
             (fun _ => ord_le_refl _) Hb2 Ha2 Hx2).
Qed.

(** Instances over [ω^x]: the generalised Veblen functions. *)
Definition cψ (b : countableOrd) : countableOrd -> countableOrd -> countableOrd :=
  ccol cpowOmega b.

Theorem cψ_correct b a x :
  schutte_column powOmega (countableToOrd b) (countableToOrd a)
                 (countableToOrd x) ≈ countableToOrd (cψ b a x).
Proof.
  apply ccol_correct; [ exact powOmega_monotone | exact cpowOmega_correct ].
Qed.

(** The ternary Veblen function φ(ξ,0,x). *)
Definition cφ₃ (a x : countableOrd) : countableOrd := cψ (cnat 2) a x.

Theorem cφ₃_correct a x :
  schutte_column powOmega (natOrdSize 2) (countableToOrd a) (countableToOrd x)
  ≈ countableToOrd (cφ₃ a x).
Proof.
  apply (ccol_reflects powOmega cpowOmega powOmega_monotone cpowOmega_correct);
    try reflexivity.
  exact (proj1 (reflects_cnat 2)).
Qed.


(** ** E-numbers, the small and the large Veblen ordinals

    The E-numbers enumerate the fixpoints of [β ↦ schutte_column f β 1 0].
    The large Veblen ordinal is the first of them, and the small Veblen
    ordinal is the limit of the finite columns. *)

Definition cE (fc : countableOrd -> countableOrd) (n : countableOrd)
  : countableOrd :=
  cenum (fun b => ccol fc b (csucc czero) czero) n.

Lemma ccol_one_zero f fc :
  (forall x y, x ≤ y -> f x ≤ f y) ->
  (forall x a, x ≈ countableToOrd a -> f x ≈ countableToOrd (fc a)) ->
  forall β b, β ≈ countableToOrd b ->
    schutte_column f β 1 0 ≈ countableToOrd (ccol fc b (csucc czero) czero).
Proof.
  intros Hmono Hf β b Hb.
  apply (ccol_reflects f fc Hmono Hf); auto.
  - exact (proj1 reflects_cone).
  - exact (proj1 reflects_czero).
Qed.

Theorem cE_correct f fc
  (Hmono : forall x y, x ≤ y -> f x ≤ f y)
  (Hf : forall x a, x ≈ countableToOrd a -> f x ≈ countableToOrd (fc a)) :
  forall n, E_number f (countableToOrd n) ≈ countableToOrd (cE fc n).
Proof.
  intro n. unfold E_number, cE.
  apply cenum_correct.
  intros β b Hb. apply ccol_one_zero; auto.
Qed.

Definition cSVO : countableOrd := ccol cpowOmega comega (csucc czero) czero.

Theorem cSVO_correct : SmallVeblenOrdinal ≈ countableToOrd cSVO.
Proof.
  unfold SmallVeblenOrdinal, cSVO.
  apply (ccol_reflects (expOrd ω) cpowOmega powOmega_monotone
           cpowOmega_correct).
  - exact (proj1 reflects_comega).
  - exact (proj1 reflects_cone).
  - exact (proj1 reflects_czero).
Qed.

Definition cLVO : countableOrd :=
  cfixOrd (fun b => ccol cpowOmega b (csucc czero) czero) czero.

Theorem cLVO_correct : LargeVeblenOrdinal ≈ countableToOrd cLVO.
Proof.
  unfold LargeVeblenOrdinal, cLVO.
  apply fixOrd_correct.
  - intros β b Hb.
    apply (ccol_one_zero (expOrd ω) cpowOmega powOmega_monotone
             cpowOmega_correct); auto.
  - exact (proj1 reflects_czero).
Qed.


(** * The ordinal Ω

    Ω is the least ordinal closed under countable suprema.  The converse
    direction, that Ω itself is closed, is regularity, which is where
    choice enters. *)

Lemma countable_nonzero: 0 < Ω.
Proof.
  rewrite ord_lt_unfold. simpl.
  exists (cord (fun _ => Some czero)).
  auto with ord.
Qed.  

Lemma countable_closed (HC:FunctionalCountableChoice_on countableOrd):
  forall (f: nat -> Ord),
    (forall n, f n < Ω) ->
    strictSupOrd f < Ω.
Proof.
  intros f H.
  destruct (HC (fun x y => f x ≤ countableToOrd y)) as [g Hg].
  { intro n. specialize (H n). rewrite ord_lt_unfold in H.
    destruct H as [q Hq]. exists q. auto. }
  rewrite ord_lt_unfold. simpl.
  exists (cord (fun n => Some (g n))).
  rewrite ord_le_unfold; simpl; intro n.
  assert (Hsn: Some (g n) <> None) by discriminate.
  rewrite ord_lt_unfold. simpl.
  exists (exist _ n Hsn). simpl.
  apply Hg.
Qed.

Lemma countable_closed_least z:
  0 < z ->
  (forall (f: nat -> Ord), (forall n, f n < z) -> strictSupOrd f < z) ->
  Ω ≤ z.
Proof.
  intros Hzero H.
  rewrite ord_le_unfold; intro c. simpl in *.
  induction c as [c Hc].
  set (f:= fun n => match c n with None => 0 | Some y => countableToOrd y end).
  apply ord_le_lt_trans with (ord nat f).  
  - rewrite ord_le_unfold. simpl. intros [n Hn]; simpl.
    case_eq (c n); [ | intros; subst; elim Hn; auto ].
    intros. subst f. simpl.
    rewrite ord_lt_unfold. simpl.
    exists n. rewrite H0. auto with ord.
  - apply H. intro n.
    specialize (Hc n).
    inversion Hc; subst; auto.
    + unfold f. rewrite <- H0. auto.
    + unfold f. rewrite <- H1. auto.
Qed.      



(** * Regularity of Ω, and where choice enters

    [countable_closed] says that a countable family of ordinals below Ω has
    its limit below Ω.  The proof needs countable choice, and the reason is
    visible in the statement: "[f n < Ω]" is a proposition
    ("some tree bounds [f n]"), so to build the single tree
    [cord (fun n => Some (g n))] bounding the whole family we must choose a
    witness [g n] for every [n] at once.

    If the family comes with its trees, no choice is needed.  So regularity
    is really the statement that every countable family of ordinals below Ω
    that is given only semantically can be *presented* by trees. *)

Definition RegularΩ : Prop :=
  forall f : nat -> Ord, (forall n, f n < Ω) -> strictSupOrd f < Ω.

Lemma regularΩ_of_choice :
  FunctionalCountableChoice_on countableOrd -> RegularΩ.
Proof. exact countable_closed. Qed.

Lemma tree_lt_Ω (a:countableOrd) : countableToOrd a < Ω.
Proof.
  rewrite ord_lt_unfold. exists a. apply ord_le_refl.
Qed.

(** Regularity, restated: every semantic countable family below Ω is
    bounded by a tree. *)
Lemma regularΩ_presents : RegularΩ ->
  forall f : nat -> Ord, (forall n, f n < Ω) ->
  exists e:countableOrd, forall n, f n < countableToOrd e.
Proof.
  intros HR f Hf.
  generalize (HR f Hf); rewrite ord_lt_unfold; intros [e He].
  exists e. intro n.
  apply ord_lt_le_trans with (strictSupOrd f); [ | exact He ].
  exact (index_lt (strictSupOrd f) n).
Qed.

(** Presented families are bounded by trees with no choice. *)
Lemma presented_bound (g : nat -> countableOrd) :
  forall n, countableToOrd (g n) <
            countableToOrd (cord (fun n => Some (g n))).
Proof.
  intro n. apply (cto_child _ n). reflexivity.
Qed.

Lemma presented_closed (f : nat -> Ord) (g : nat -> countableOrd) :
  (forall n, f n ≤ countableToOrd (g n)) -> strictSupOrd f < Ω.
Proof.
  intro H.
  apply ord_le_lt_trans with (countableToOrd (cord (fun n => Some (g n)))).
  - rewrite ord_le_unfold; intro n.
    eapply ord_le_lt_trans; [ apply H | apply presented_bound ].
  - apply tree_lt_Ω.
Qed.

(** No presented sequence is cofinal in Ω.  This is the choice-free
    shadow of regularity. *)
Lemma presented_not_cofinal (g : nat -> countableOrd) :
  ~ (Ω ≤ strictSupOrd (fun n => countableToOrd (g n))).
Proof.
  intro H.
  set (e := cord (fun n => Some (g n))).
  rewrite ord_le_unfold in H.
  specialize (H (csucc e)).
  rewrite ord_lt_unfold in H. destruct H as [n Hn].
  assert (H1: countableToOrd e < countableToOrd (csucc e)).
  { apply (cto_child (csucc e) 0 e). reflexivity. }
  apply (ord_lt_irreflexive (countableToOrd e)).
  eapply ord_lt_trans.
  - eapply ord_lt_le_trans; [ exact H1 | exact Hn ].
  - apply (presented_bound g n).
Qed.

(** The same dichotomy for fixpoints.  A semantic function that maps the
    countable ordinals to themselves has its fixpoints below Ω only if Ω is
    regular; a function that is presented by an operation on trees needs
    nothing. *)
Lemma fixOrd_below_Ω (HR : RegularΩ) (f : Ord -> Ord) (x : Ord) :
  x < Ω -> (forall y, y < Ω -> f y < Ω) -> fixOrd f x < Ω.
Proof.
  intros Hx Hf.
  assert (Hit: forall n, iter_f f x n < Ω).
  { induction n; simpl; auto. }
  apply ord_le_lt_trans with (strictSupOrd (iter_f f x)).
  - unfold fixOrd. apply sup_least; intro n.
    apply ord_lt_le. exact (index_lt (strictSupOrd (iter_f f x)) n).
  - apply HR. exact Hit.
Qed.

Lemma fixOrd_presented_below_Ω f g x a :
  reflects (ORD ==> ORD) f g -> reflects ORD x a -> fixOrd f x < Ω.
Proof.
  intros Hfg Hxa.
  destruct (rapp ORD ORD _ _ _ _
              (rapp (ORD ==> ORD) (ORD ==> ORD) _ _ _ _ cfixOrd_reflects Hfg)
              Hxa) as [E _].
  rewrite E. apply tree_lt_Ω.
Qed.


(** * Intersections of closed unbounded subsets of Ω

    Classically, the intersection of countably many closed unbounded
    ("club") subsets of ω₁ is club.  The proof dovetails: starting from [a],
    repeatedly step to a larger element of [C n], cycling through every [n]
    infinitely often, and take the limit.  Regularity of ω₁ is used to see
    that the limit is still below ω₁, and choice is used to pick the steps.

    We prove the theorem twice, to see where each ingredient is used.

    - Presented clubs (on trees) come with a step function [cnxt] that
      is a *function* on trees.  The proof is choice-free and never mentions
      regularity: the limit of a sequence of trees is a tree.
    - Semantic clubs (predicates on [Ord]) are only *known* to be unbounded
      below Ω, i.e. there are bigger elements, which is a proposition.  The
      proof needs dependent choice for the steps, and regularity of Ω
      (itself a consequence of countable choice) for the limit. *)


(** ** Dovetailing

    Step [m] works on the club [fst (of_nat m)]. The indices at which club
    [n] is used are exactly [to_nat (n,k)], and they increase with [k]. *)

Definition slot (m:nat) : nat := fst (Cantor.of_nat m).
Definition occ (n k:nat) : nat := S (Cantor.to_nat (n,k)).

Lemma slot_occ n k : slot (Cantor.to_nat (n,k)) = n.
Proof.
  unfold slot. rewrite Cantor.cancel_of_to. reflexivity.
Qed.

Lemma occ_lt n k : (occ n k <= Cantor.to_nat (n, S k))%nat.
Proof.
  unfold occ, Cantor.to_nat.
  replace (S k + n)%nat with (S (k+n)) by lia.
  simpl. lia.
Qed.

Lemma occ_ge n k : (k <= occ n k)%nat.
Proof. unfold occ, Cantor.to_nat. lia. Qed.

(** ** Presented clubs *)

Record cclub := {
  cmem : countableOrd -> Prop;
  cmem_proper : forall a b,
      countableToOrd a ≈ countableToOrd b -> cmem a -> cmem b;
  cnxt : countableOrd -> countableOrd;
  cnxt_gt : forall a, countableToOrd a < countableToOrd (cnxt a);
  cnxt_mem : forall a, cmem (cnxt a);
  cclosed : forall g : nat -> countableOrd,
      (forall n, cmem (g n)) ->
      (forall n, countableToOrd (g n) < countableToOrd (g (S n))) ->
      cmem (csup g)
}.

Lemma csup_le (f g : nat -> countableOrd) :
  (forall k, exists j, countableToOrd (f k) ≤ countableToOrd (g j)) ->
  countableToOrd (csup f) ≤ countableToOrd (csup g).
Proof.
  intro H.
  rewrite <- (csup_correct f), <- (csup_correct g).
  apply sup_least; intro k.
  destruct (H k) as [j Hj].
  rewrite Hj.
  apply (sup_le _ (fun i => countableToOrd (g i)) j).
Qed.

Section Intersection.
  Variable C : nat -> cclub.
  Variable a : countableOrd.

  Fixpoint dove (m:nat) : countableOrd :=
    match m with
    | O => a
    | S m' => cnxt (C (slot m')) (dove m')
    end.

  Lemma dove_incr m :
    countableToOrd (dove m) < countableToOrd (dove (S m)).
  Proof. simpl. apply cnxt_gt. Qed.

  Lemma dove_mono m m' :
    (m <= m')%nat -> countableToOrd (dove m) ≤ countableToOrd (dove m').
  Proof.
    induction 1.
    - apply ord_le_refl.
    - eapply ord_le_trans; [ exact IHle | apply ord_lt_le, dove_incr ].
  Qed.

  Lemma dove_lt m m' :
    (m < m')%nat -> countableToOrd (dove m) < countableToOrd (dove m').
  Proof.
    intro H.
    eapply ord_lt_le_trans; [ apply dove_incr | apply dove_mono; lia ].
  Qed.

  Definition dlim : countableOrd := csup dove.

  Lemma dlim_gt : countableToOrd a < countableToOrd dlim.
  Proof.
    eapply ord_lt_le_trans; [ apply (dove_incr 0) | ].
    unfold dlim. rewrite <- (csup_correct dove).
    apply (sup_le _ (fun i => countableToOrd (dove i)) 1%nat).
  Qed.

  Lemma dlim_mem n : cmem (C n) dlim.
  Proof.
    set (t := fun k => dove (occ n k)).
    assert (Ht: forall k, cmem (C n) (t k)).
    { intro k. unfold t, occ. cbn [dove].
      rewrite slot_occ. apply cnxt_mem. }
    assert (Hinc: forall k, countableToOrd (t k) < countableToOrd (t (S k))).
    { intro k. unfold t. apply dove_lt.
      pose proof (occ_lt n k) as H. unfold occ in *. lia. }
    apply (cmem_proper (C n) (csup t)).
    - split.
      + apply csup_le. intro k. exists (occ n k). apply ord_le_refl.
      + apply csup_le. intro k. exists k.
        apply dove_mono. apply occ_ge.
    - exact (cclosed (C n) t Ht Hinc).
  Qed.
End Intersection.

Definition cinter (C : nat -> cclub) : cclub.
Proof.
  refine {| cmem := fun a => forall n, cmem (C n) a;
            cnxt := fun a => dlim C a |}.
  - intros a b E H n. exact (cmem_proper (C n) a b E (H n)).
  - intro a. apply dlim_gt.
  - intros a n. apply dlim_mem.
  - intros g Hg Hinc n. apply cclosed; auto.
Defined.

(** The members of the intersection are exactly the common members. *)
Lemma cinter_mem C a : cmem (cinter C) a <-> forall n, cmem (C n) a.
Proof. reflexivity. Qed.

(** ** Semantic clubs

    A semantic club is a predicate on [Ord], closed under limits of
    increasing sequences below Ω, and unbounded below Ω.  Unboundedness is
    only a proposition, and the dovetailing needs a *sequence* of choices,
    each depending on the last, so we assume dependent choice.  The state
    is restricted to ordinals below Ω so that the relation to choose along
    is total without any case analysis on [y < Ω]. *)

Definition SProper (C : Ord -> Prop) : Prop :=
  forall x y, x ≈ y -> C x -> C y.

Definition SUnb (C : Ord -> Prop) : Prop :=
  forall x, x < Ω -> exists y, y < Ω /\ C y /\ x < y.

Definition SClosed (C : Ord -> Prop) : Prop :=
  forall s : nat -> Ord,
    (forall n, s n < Ω) -> (forall n, C (s n)) ->
    (forall n, s n < s (S n)) -> C (strictSupOrd s).

Definition SClub (C : Ord -> Prop) : Prop :=
  SProper C /\ SUnb C /\ SClosed C.

Lemma seq_mono (y : nat -> Ord) :
  (forall k, y k < y (S k)) -> forall m m', (m <= m')%nat -> y m ≤ y m'.
Proof.
  intros H m m'. induction 1.
  - apply ord_le_refl.
  - eapply ord_le_trans; [ exact IHle | apply ord_lt_le, H ].
Qed.

Lemma seq_lt (y : nat -> Ord) :
  (forall k, y k < y (S k)) -> forall m m', (m < m')%nat -> y m < y m'.
Proof.
  intros H m m' Hm.
  eapply ord_lt_le_trans; [ apply H | apply seq_mono; auto; lia ].
Qed.

Theorem sclub_inter (DC : FunctionalDependentChoice)
  (C : nat -> Ord -> Prop) :
  (forall n, SClub (C n)) -> SClub (fun x => forall n, C n x).
Proof.
  intro HC.
  assert (HR: RegularΩ).
  { apply regularΩ_of_choice.
    pose proof (functional_dependent_choice_imp_functional_countable_choice DC)
      as H.
    exact (H countableOrd). }
  repeat split.
  - intros x y E H n. exact ((proj1 (HC n)) x y E (H n)).
  - intros x Hx.
    set (A := { p : nat * Ord | snd p < Ω }).
    set (R := fun (p q : A) =>
                fst (proj1_sig q) = S (fst (proj1_sig p)) /\
                C (slot (fst (proj1_sig p))) (snd (proj1_sig q)) /\
                snd (proj1_sig p) < snd (proj1_sig q)).
    assert (Htot: forall p : A, exists q : A, R p q).
    { intros [[m y] Hy]. simpl in Hy.
      destruct ((proj1 (proj2 (HC (slot m)))) y Hy) as [y' [Hy' [Cy' Lt]]].
      exists (exist _ (S m, y') Hy'). unfold R; simpl. auto. }
    destruct (DC A R Htot (exist _ (0%nat, x) Hx)) as [f [Hf0 Hfs]].
    set (y := fun k => snd (proj1_sig (f k))).
    assert (Hfst: forall k, fst (proj1_sig (f k)) = k).
    { induction k.
      - rewrite Hf0. reflexivity.
      - destruct (Hfs k) as [E _]. rewrite E, IHk. reflexivity. }
    assert (Hlt: forall k, y k < Ω) by (intro k; exact (proj2_sig (f k))).
    assert (Hinc: forall k, y k < y (S k)).
    { intro k. destruct (Hfs k) as [_ [_ L]]. exact L. }
    assert (Hmem: forall k, C (slot k) (y (S k))).
    { intro k. destruct (Hfs k) as [_ [M _]]. rewrite Hfst in M. exact M. }
    assert (Hy0: y 0%nat = x) by (unfold y; rewrite Hf0; reflexivity).
    exists (strictSupOrd y). repeat split.
    + apply HR. exact Hlt.
    + intro n.
      set (t := fun k => y (occ n k)).
      assert (Ht: forall k, C n (t k)).
      { intro k. unfold t, occ. 
        pose proof (Hmem (Cantor.to_nat (n,k))) as M.
        rewrite slot_occ in M. exact M. }
      assert (Htinc: forall k, t k < t (S k)).
      { intro k. unfold t. apply seq_lt; auto.
        pose proof (occ_lt n k) as H. unfold occ in *. lia. }
      assert (Hteq: strictSupOrd t ≈ strictSupOrd y).
      { split.
        - rewrite ord_le_unfold; intro k.
          exact (index_lt (strictSupOrd y) (occ n k)).
        - rewrite ord_le_unfold; intro k.
          eapply ord_le_lt_trans.
          + unfold t. apply seq_mono; [ exact Hinc | apply occ_ge ].
          + exact (index_lt (strictSupOrd t) k). }
      apply (proj1 (HC n) (strictSupOrd t) (strictSupOrd y) Hteq).
      exact ((proj2 (proj2 (HC n))) t (fun k => Hlt _) Ht Htinc).
    + rewrite <- Hy0.
      eapply ord_lt_trans; [ apply (Hinc 0%nat) | ].
      exact (index_lt (strictSupOrd y) 1%nat).
  - intros s Hs Hmem Hinc n.
    apply (proj2 (proj2 (HC n))); auto.
Qed.
