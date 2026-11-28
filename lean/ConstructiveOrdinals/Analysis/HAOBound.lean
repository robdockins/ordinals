import ConstructiveOrdinals.Analysis.DialecticaO

/-!
# Trees that HAO proves to exist are below the Bachmann–Howard ordinal

Port of `Ordinal/Analysis/HAOBound.v`.

A proof of `∃x^O A(x)` in `HAO` yields, by the functional interpretation
(`HAO_sound`), a closed term of T_O whose first component is a closed tree
`w`: a witness at which `A` holds in the sense of the interpretation. Every
closed tree of T_O has height below the Bachmann–Howard ordinal
(`height_below_BHO`). So every tree that `HAO` proves to exist has a witness of
height below the Bachmann–Howard ordinal; for an equation, the witness makes
both sides evaluate to the same numeral.
-/

namespace ConstructiveOrdinals.DialecticaO

open SystemTO HAO Ty Term Form Bachmann

/-- Rocq: `Analysis.HAOBound.HAO_Ex_O_witness`. -/
theorem HAO_Ex_O_witness {Δ : Nat → sort} {ns : Nat → Term} {A : Form} (H : HAO Δ [] (.ex sO A))
    (Hn : Ns Δ ns) :
    ∃ w x, Typing [] w TO ∧ term_height w < BachmannHoward ∧ Typing [] x (wty A) ∧
      ∀ y, Typing [] y (cty A) → Dsem A x y (prepend [w] ns) := by
  obtain ⟨t, _, Ht, _, HR⟩ := HAO_sound H (fun _ h => nomatch h)
  have HT : Typing [] (tsub (prepend [] ns) t) (wty (.ex sO A)) := inst_t Ht .nil Hn
  have Hw : Typing [] (pi1 TO (wty A) (tsub (prepend [] ns) t)) TO := typing_pi1 HT
  exact ⟨_, _, Hw, height_below_BHO Hw, typing_pi2 HT, fun y Hy =>
    (D_ex sO A _ y ns).1 (HR [] y ns .nil Hy Hn (fun i _ hB => by cases i <;> cases hB))⟩

/-- For an equation between terms of type `N`, which may compute with the tree,
the witness satisfies it outright. Rocq: `Analysis.HAOBound.HAO_Ex_O_eq`. -/
theorem HAO_Ex_O_eq {Δ : Nat → sort} {ns : Nat → Term} {a b : tm} (H : HAO Δ [] (.ex sO (.eq a b)))
    (Hn : Ns Δ ns) :
    ∃ w, Typing [] w TO ∧ term_height w < BachmannHoward ∧
      ∃ m, Star (tsub (prepend [w] ns) a) (num m) ∧ Star (tsub (prepend [w] ns) b) (num m) := by
  have Hwf : wf Δ (.ex sO (.eq a b)) := prov_wf H (fun _ h => nomatch h)
  obtain ⟨Ha, Hb⟩ := Hwf
  obtain ⟨w, x, Hw, Hh, _, HD⟩ := HAO_Ex_O_witness H Hn
  exact ⟨w, Hw, Hh, (D_eq a b x Zc (Ns_cons (s := sO) Hw Hn) Ha Hb).1 (HD Zc .Z)⟩

end ConstructiveOrdinals.DialecticaO
