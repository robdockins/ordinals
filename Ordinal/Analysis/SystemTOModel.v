From Stdlib Require Import Arith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
From Stdlib Require Import Eqdep_dec.
Import ListNotations.

From Ordinal Require Import Defs.
From Ordinal Require Import Operators.
From Ordinal Require Import Analysis.SystemTO.

(** * The set-theoretic model of T_O, and the heights of its trees

    Types of [SystemTO] are read as Rocq types: [N] as [nat], [O] as the
    Brouwer trees [tree], arrows as functions and products as pairs.
    Closed terms denote values by [den]; since applications are typed by
    inference, [den] returns a value tagged with its type, and the type
    checks at applications are decided ([ty_eq_dec]).  Reduction
    preserves denotations ([den_step], [den_star]).

    A tree [tsup f] has the height [sup_n (height (f n) + 1)]
    ([height]).  The height of a closed term of type [O] is that of its
    denotation ([term_height]), and [Hts] is the least ordinal above all
    of them.  Howard's theorem, the subject of the later files, is that
    [Hts] is the Bachmann–Howard ordinal. *)

Open Scope ord_scope.

(** ** Types as Rocq types *)

Inductive tree : Set :=
| tz : tree
| tsup : (nat -> tree) -> tree.

Fixpoint tyD (A:ty) : Type :=
  match A with
  | TN => nat
  | TO => tree
  | TAr A B => tyD A -> tyD B
  | TPr A B => (tyD A * tyD B)%type
  end.

Definition ty_eq_dec (A B:ty) : {A = B} + {A <> B}.
Proof. decide equality. Defined.

Lemma ty_eq_dec_refl A : ty_eq_dec A A = left eq_refl.
Proof.
  destruct (ty_eq_dec A A) as [e|n]; [|elim n; reflexivity].
  f_equal. apply (UIP_dec ty_eq_dec).
Qed.

Definition natrec {C:Type} (n:nat) (a:C) (b:nat -> C -> C) : C :=
  nat_rect (fun _ => C) a b n.

Fixpoint treerec {C:Type} (t:tree) (a:C) (b:(nat -> tree) -> (nat -> C) -> C) : C :=
  match t with
  | tz => a
  | tsup f => b f (fun n => treerec (f n) a b)
  end.

(** ** Denotations *)

Definition dval : Type := option {A:ty & tyD A}.

Definition cst (M:term) : dval :=
  match M with
  | Kc A B => Some (existT tyD (TAr A (TAr B A)) (fun (x:tyD A) (_:tyD B) => x))
  | Sc A B C => Some (existT tyD (TAr (TAr A (TAr B C)) (TAr (TAr A B) (TAr A C)))
                       (fun (x:tyD A -> tyD B -> tyD C) (y:tyD A -> tyD B) (z:tyD A) => x z (y z)))
  | Zc => Some (existT tyD TN 0%nat)
  | Suc => Some (existT tyD (TAr TN TN) S)
  | Rc C => Some (existT tyD (TAr TN (TAr C (TAr (TAr TN (TAr C C)) C)))
                   (fun (n:nat) (a:tyD C) (b:nat -> tyD C -> tyD C) => natrec n a b))
  | ZOc => Some (existT tyD TO tz)
  | Supc => Some (existT tyD (TAr (TAr TN TO) TO) tsup)
  | ROc C => Some (existT tyD (TAr TO (TAr C (TAr (GO C) C)))
                   (fun (t:tree) (a:tyD C) (b:(nat -> tree) -> (nat -> tyD C) -> tyD C) => treerec t a b))
  | Pc A B => Some (existT tyD (TAr A (TAr B (TPr A B))) (fun (x:tyD A) (y:tyD B) => (x, y)))
  | P1c A B => Some (existT tyD (TAr (TPr A B) A) (fun p : tyD A * tyD B => fst p))
  | P2c A B => Some (existT tyD (TAr (TPr A B) B) (fun p : tyD A * tyD B => snd p))
  | _ => None
  end.

Definition dapp (F X:dval) : dval :=
  match F, X with
  | Some (existT _ T f), Some (existT _ A x) =>
      match T return tyD T -> dval with
      | TAr A' B => fun f =>
          match ty_eq_dec A A' with
          | left e => Some (existT tyD B (f (eq_rect A tyD x A' e)))
          | right _ => None
          end
      | _ => fun _ => None
      end f
  | _, _ => None
  end.

Fixpoint den (M:term) : dval :=
  match M with
  | var _ => None
  | app _ M N => dapp (den M) (den N)
  | c => cst c
  end.

Lemma dapp_eq A B (f:tyD A -> tyD B) (x:tyD A) :
  dapp (Some (existT tyD (TAr A B) f)) (Some (existT tyD A x)) = Some (existT tyD B (f x)).
Proof. simpl. rewrite ty_eq_dec_refl. reflexivity. Qed.

Lemma den_app A M N : den (app A M N) = dapp (den M) (den N).
Proof. reflexivity. Qed.

Lemma den_typing M A : typing [] M A -> exists v, den M = Some (existT tyD A v).
Proof.
  remember [] as Γ. intro H. induction H; subst; try (eexists; reflexivity).
  - destruct x; discriminate.
  - destruct IHtyping1 as [f Hf]; auto. destruct IHtyping2 as [x Hx]; auto.
    exists (f x). rewrite den_app, Hf, Hx. apply dapp_eq.
Qed.

Lemma den_num n : den (num n) = Some (existT tyD TN n).
Proof.
  induction n as [|n IH]; [reflexivity|].
  simpl num. rewrite den_app, IH. simpl cst. unfold den at 1. simpl. reflexivity.
Qed.

(** Rewrite the denotations of the typed subterms, then evaluate. *)
Ltac den_sub :=
  repeat match goal with
  | H : typing [] ?a ?A |- context [den ?a] =>
      is_var a;
      let v := fresh "v" in let E := fresh "E" in
      destruct (den_typing _ _ H) as [v E]; rewrite E; clear H
  end.

Ltac den_eval :=
  repeat (rewrite den_app || rewrite dapp_eq || rewrite den_num); cbn [den cst];
  repeat rewrite dapp_eq; try reflexivity.

Ltac app_inv :=
  repeat match goal with
  | H : typing _ (app _ _ _) _ |- _ => apply typing_app in H as [? ?]
  end.

Lemma den_rof C f a b vf va vb :
  den f = Some (existT tyD (TAr TN TO) vf) -> den a = Some (existT tyD C va) ->
  den b = Some (existT tyD (GO C) vb) ->
  den (rof C f a b) = Some (existT tyD (TAr TN C) (fun n => treerec (vf n) va vb)).
Proof.
  intros Hf Ha Hb. unfold rof; cbv zeta.
  rewrite !den_app, Hf, Ha, Hb. cbn [den cst]. unfold ROty.
  repeat rewrite dapp_eq. reflexivity.
Qed.

Theorem den_step M M' : step M M' -> forall A, typing [] M A -> den M' = den M.
Proof.
  induction 1; intros T HT.
  - app_inv. match goal with H : typing _ (Kc _ _) _ |- _ => inversion H; subst end.
    repeat rewrite den_app; den_sub; den_eval.
  - app_inv. match goal with H : typing _ (Sc _ _ _) _ |- _ => inversion H; subst end.
    repeat rewrite den_app; den_sub; den_eval.
  - apply is_num_spec in H. subst t.
    app_inv. match goal with H : typing _ (Rc _) _ |- _ => inversion H; subst end.
    repeat rewrite den_app; den_sub; den_eval.
  - apply is_num_spec in H. subst t.
    app_inv. match goal with H : typing _ (Rc _) _ |- _ => inversion H; subst end.
    repeat rewrite den_app; den_sub; den_eval.
  - app_inv. match goal with H : typing _ (ROc _) _ |- _ => inversion H; subst end.
    unfold ROty in *. repeat rewrite den_app; den_sub; den_eval.
  - app_inv. match goal with H : typing _ (ROc _) _ |- _ => inversion H; subst end.
    match goal with H : typing _ Supc _ |- _ => inversion H; subst end.
    destruct (den_typing _ _ H3) as [vf Ef].
    destruct (den_typing _ _ H1) as [va Ea].
    destruct (den_typing _ _ H0) as [vb Eb].
    unfold rostep. rewrite den_app, den_app.
    rewrite (den_rof _ _ _ _ _ _ _ Ef Ea Eb).
    rewrite !den_app, Ef, Ea, Eb. cbn [den cst]. unfold GO in *.
    repeat rewrite dapp_eq. reflexivity.
  - app_inv. match goal with H : typing _ (P1c _ _) _ |- _ => inversion H; subst end.
    match goal with H : typing _ (Pc _ _) _ |- _ => inversion H; subst end.
    repeat rewrite den_app; den_sub; den_eval.
  - app_inv. match goal with H : typing _ (P2c _ _) _ |- _ => inversion H; subst end.
    match goal with H : typing _ (Pc _ _) _ |- _ => inversion H; subst end.
    repeat rewrite den_app; den_sub; den_eval.
  - apply typing_app in HT as [H1 _]. rewrite !den_app, (IHstep _ H1). reflexivity.
  - apply typing_app in HT as [_ H2]. rewrite !den_app, (IHstep _ H2). reflexivity.
Qed.

Theorem den_star M M' A : star M M' -> typing [] M A -> den M' = den M.
Proof.
  induction 1; intro HT; [reflexivity|].
  rewrite (IHstar (subject_reduction _ _ _ _ H HT)). eapply den_step; eauto.
Qed.

(** ** Heights *)

Fixpoint height (t:tree) : Ord :=
  match t with
  | tz => zeroOrd
  | tsup f => ord nat (fun n => height (f n))
  end.

Lemma height_sup_lt f n : height (f n) < height (tsup f).
Proof. simpl. apply (index_lt (ord nat (fun n => height (f n))) n). Qed.

Lemma height_sup_least f β : (forall n, height (f n) < β) -> height (tsup f) ≤ β.
Proof. intro H. simpl. rewrite ord_le_unfold. exact H. Qed.

Lemma ord_nat_mono (g h:nat -> Ord) : (forall n, g n ≤ h n) -> ord nat g ≤ ord nat h.
Proof.
  intro H. rewrite ord_le_unfold. intro n.
  eapply ord_le_lt_trans; [apply H | apply (index_lt (ord nat h) n)].
Qed.

Lemma ord_nat_ext (g h:nat -> Ord) : (forall n, g n ≈ h n) -> ord nat g ≈ ord nat h.
Proof. intro H. split; apply ord_nat_mono; intro n; apply H. Qed.

(** The height of a closed term of type [O] is that of its denotation. *)
Definition dheight (d:dval) : Ord :=
  match d with
  | Some (existT _ T v) =>
      match T return tyD T -> Ord with
      | TO => fun t => height t
      | _ => fun _ => zeroOrd
      end v
  | None => zeroOrd
  end.

Definition term_height (M:term) : Ord := dheight (den M).

Lemma term_height_den M t : den M = Some (existT tyD TO t) -> term_height M = height t.
Proof. intro H. unfold term_height. rewrite H. reflexivity. Qed.

Lemma term_height_star M M' : star M M' -> typing [] M TO -> term_height M' = term_height M.
Proof. intros H HT. unfold term_height. rewrite (den_star _ _ _ H HT). reflexivity. Qed.

Lemma term_height_ZO : term_height ZOc = zeroOrd.
Proof. reflexivity. Qed.

Theorem term_height_Sup V f : typing [] f (TAr TN TO) ->
  term_height (app V Supc f) ≈ ord nat (fun n => term_height (app TN f (num n))).
Proof.
  intro Hf. destruct (den_typing _ _ Hf) as [vf E].
  rewrite (term_height_den (app V Supc f) (tsup vf)).
  - simpl. apply ord_nat_ext. intro n.
    rewrite (term_height_den _ (vf n)); [apply ord_eq_refl|].
    rewrite den_app, E, den_num. apply dapp_eq.
  - rewrite den_app, E. cbn [den cst]. apply dapp_eq.
Qed.

(** [Hts]: the least ordinal above the heights of all closed terms of
    type [O]. *)
Definition CTO : Type := { M : term | typing [] M TO }.

Definition Hts : Ord := ord CTO (fun M => term_height (proj1_sig M)).

Lemma term_height_lt_Hts M : typing [] M TO -> term_height M < Hts.
Proof. intro H. apply (index_lt Hts (exist _ M H)). Qed.

Lemma Hts_least β : (forall M, typing [] M TO -> term_height M < β) -> Hts ≤ β.
Proof.
  intro H. unfold Hts. rewrite ord_le_unfold. intros [M HM]. apply H, HM.
Qed.

(** ** Examples: [J n] has height [n], and [Sup J] has height [ω] *)

Theorem term_height_Jt n : term_height (Jt (num n)) ≈ natOrdSize n.
Proof.
  induction n as [|n IH].
  - rewrite <- (term_height_star _ _ Jt_0) by (apply typing_Jt, typing_num).
    apply ord_eq_refl.
  - rewrite <- (term_height_star _ _ (Jt_S n)) by (apply typing_Jt, typing_num).
    assert (HK : forall m, term_height (app TN (app TO (Kc TO TN) (Jt (num n))) (num m)) ≈ natOrdSize n).
    { intro m. rewrite <- (term_height_star _ _ (star_one _ _ (st_K _ _ _ _ _ _)))
        by (econstructor; [econstructor; [constructor | apply typing_Jt, typing_num] | apply typing_num]).
      exact IH. }
    rewrite term_height_Sup by (econstructor; [constructor | apply typing_Jt, typing_num]).
    simpl natOrdSize. split.
    + rewrite ord_le_unfold. intro m.
      apply ord_le_lt_trans with (natOrdSize n); [apply HK | apply succ_lt].
    + rewrite ord_le_unfold. intro u. simpl.
      apply ord_le_lt_trans with (term_height (app TN (app TO (Kc TO TN) (Jt (num n))) (num 0))).
      * apply HK.
      * apply (index_lt (ord nat (fun m => term_height (app TN (app TO (Kc TO TN) (Jt (num n))) (num m)))) 0%nat).
Qed.

(** [λn. J n] as a combinator: [S (S R (K 0_O)) (K s)], [s] the step of [J]. *)
Definition Jstep : term := app (TAr TO TO) (Kc (TAr TO TO) TN) supK.

Definition Jfun : term :=
  app (TAr TN (TAr TN (TAr TO TO)))
      (app (TAr TN (TAr (TAr TN (TAr TO TO)) TO)) (Sc TN (TAr TN (TAr TO TO)) TO)
           (app (TAr TN TO) (app (TAr TN (TAr TO (TAr (TAr TN (TAr TO TO)) TO)))
                                 (Sc TN TO (TAr (TAr TN (TAr TO TO)) TO)) (Rc TO))
                (app TO (Kc TO TN) ZOc)))
      (app (TAr TN (TAr TO TO)) (Kc (TAr TN (TAr TO TO)) TN) Jstep).

Lemma typing_Jfun Γ : typing Γ Jfun (TAr TN TO).
Proof. unfold Jfun, Jstep. repeat (econstructor || apply typing_supK). Qed.

Lemma Jfun_star n : star (app TN Jfun n) (Jt n).
Proof.
  unfold Jfun, Jt. eapply star_step; [apply st_S|].
  eapply star_trans; [apply star_app_l; eapply star_step; [apply st_S|]; apply star_refl|].
  eapply star_trans; [apply star_app_l; apply star_app_r; apply star_one, st_K|].
  eapply star_trans; [apply star_app_r; apply star_one, st_K|].
  apply star_refl.
Qed.

Theorem term_height_SupJ : term_height (app (TAr TN TO) Supc Jfun) ≈ ω.
Proof.
  rewrite term_height_Sup by apply typing_Jfun.
  unfold ω. apply ord_nat_ext. intro n.
  rewrite <- (term_height_star _ _ (Jfun_star (num n)))
    by (econstructor; [apply typing_Jfun | apply typing_num]).
  apply term_height_Jt.
Qed.
