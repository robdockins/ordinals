From Stdlib Require Import List.
Import ListNotations.

From Ordinal Require Import Defs.
From Ordinal Require Import BachmannNormal.
From Ordinal Require Import Analysis.SystemTO.
From Ordinal Require Import Analysis.SystemTOTerms.
From Ordinal Require Import Analysis.SystemTOModel.
From Ordinal Require Import Analysis.HowardMeasure.
From Ordinal Require Import Analysis.HAO.
From Ordinal Require Import Analysis.DialecticaO.

(** * Trees that HAO proves to exist are below the Bachmann–Howard ordinal

    A proof of [∃x^O A(x)] in [HAO] yields, by the functional
    interpretation ([HAO_sound]), a closed term of T_O whose first
    component is a closed tree [w]: a witness at which [A] holds in the
    sense of the interpretation.  Every closed tree of T_O has height
    below the Bachmann–Howard ordinal ([height_below_BHO]).  So every
    tree that [HAO] proves to exist has a witness of height below the
    Bachmann–Howard ordinal; for an equation, the witness makes both sides
    evaluate to the same numeral.

    The free variables of the formula are instantiated by any closed
    terms [ns] of their types. *)

Open Scope ord_scope.

Theorem HAO_Ex_O_witness Δ ns A : HAO Δ [] (Ex sO A) -> Ns Δ ns ->
  exists w x, typing [] w TO /\ term_height w < BachmannHoward /\ typing [] x (wty A) /\
    forall y, typing [] y (cty A) -> Dsem A x y (prepend [w] ns).
Proof.
  intros H Hn.
  destruct (HAO_sound Δ [] (Ex sO A) H (Forall_nil _)) as [t [s [Ht [_ HR]]]].
  set (T := tsub (prepend [] ns) t).
  assert (HT : typing [] T (wty (Ex sO A))) by (eapply inst_t; [ exact Ht | constructor | exact Hn ]).
  exists (pi1 TO (wty A) T), (pi2 TO (wty A) T).
  assert (Hw : typing [] (pi1 TO (wty A) T) TO) by (apply typing_pi1, HT).
  split; [ exact Hw | split; [ apply height_below_BHO, Hw | split; [ apply typing_pi2, HT | ] ] ].
  intros y Hy. apply (proj1 (D_ex sO A T y ns)).
  apply HR; [ constructor | exact Hy | exact Hn | intros i B HB; destruct i; discriminate ].
Qed.

(** For an equation between terms of type [N], which may compute with the
    tree [x], the witness satisfies it outright. *)
Corollary HAO_Ex_O_eq Δ ns a b : HAO Δ [] (Ex sO (Eq a b)) -> Ns Δ ns ->
  exists w, typing [] w TO /\ term_height w < BachmannHoward /\
    exists m, star (tsub (prepend [w] ns) a) (num m) /\ star (tsub (prepend [w] ns) b) (num m).
Proof.
  intros H Hn.
  assert (Hwf : wf Δ (Ex sO (Eq a b))) by (apply (prov_wf Δ [] _ H); constructor).
  destruct Hwf as [Ha Hb].
  destruct (HAO_Ex_O_witness Δ ns (Eq a b) H Hn) as [w [x [Hw [Hh [_ HD]]]]].
  exists w. split; [ exact Hw | split; [ exact Hh | ] ].
  apply (D_eq (scons sO Δ) a b x Zc (prepend [w] ns)); auto.
  - apply (Ns_cons Δ sO); auto.
  - apply HD. constructor.
Qed.
