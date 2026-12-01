/-!
# Non-constructive principles, as plain propositions

Rocq's `Stdlib.Logic.ClassicalFacts` and `ChoiceFacts` define classical
principles as propositions, so theorems can take them as explicit hypotheses
rather than assuming them as axioms. These are the Lean counterparts.
The choice principles at the end are used by the countable ordinals.

Lean's own `Classical.em` and `Classical.choice` are never used.
-/

namespace ConstructiveOrdinals

universe u v

/-- The law of the excluded middle, as a hypothesis.
Rocq: `ClassicalFacts.excluded_middle`. -/
def ExcludedMiddle : Prop := ∀ P : Prop, P ∨ ¬P

/-- The weak law of the excluded middle, as a hypothesis.
Rocq: `ClassicalFacts.weak_excluded_middle`. -/
def WeakExcludedMiddle : Prop := ∀ P : Prop, ¬¬P ∨ ¬P

/-- Dependent functional choice for families in `Type u`, as a hypothesis.
Rocq: `ChoiceFacts.DependentFunctionalChoice`. -/
def DependentFunctionalChoice : Prop :=
  ∀ (A : Type u) (B : A → Type u) (R : ∀ x, B x → Prop),
    (∀ x, ∃ y, R x y) → ∃ f : (∀ x, B x), ∀ x, R x (f x)

/-- Functional countable choice on `A`, as a hypothesis.
Rocq: `ChoiceFacts.FunctionalCountableChoice_on`. -/
def FunctionalCountableChoice_on (A : Type u) : Prop :=
  ∀ R : Nat → A → Prop, (∀ n, ∃ y, R n y) → ∃ f : Nat → A, ∀ n, R n (f n)

/-- Functional dependent choice on `A`, as a hypothesis.
Rocq: `ChoiceFacts.FunctionalDependentChoice_on`. -/
def FunctionalDependentChoice_on (A : Type u) : Prop :=
  ∀ R : A → A → Prop, (∀ x, ∃ y, R x y) →
    ∀ x₀, ∃ f : Nat → A, f 0 = x₀ ∧ ∀ n, R (f n) (f (n + 1))

/-- Functional dependent choice for every type in `Type u`, as a hypothesis.
Rocq: `ChoiceFacts.FunctionalDependentChoice`. -/
def FunctionalDependentChoice : Prop :=
  ∀ A : Type u, FunctionalDependentChoice_on A

/-- Dependent choice implies countable choice. Rocq:
`ChoiceFacts.functional_dependent_choice_imp_functional_countable_choice`, at a
single type. Lean has no universe cumulativity, so the dependent choice is
taken on `ULift (Nat × A)`. -/
theorem FunctionalDependentChoice_on.countable {A : Type u}
    (h : FunctionalDependentChoice_on (ULift.{v} (Nat × A))) :
    FunctionalCountableChoice_on A := by
  intro R hR
  obtain ⟨y₀, hy₀⟩ := hR 0
  have htotal : ∀ p : ULift.{v} (Nat × A), ∃ q : ULift.{v} (Nat × A),
      q.down.1 = p.down.1 + 1 ∧ R q.down.1 q.down.2 := by
    intro p
    obtain ⟨y, hy⟩ := hR (p.down.1 + 1)
    exact ⟨⟨(p.down.1 + 1, y)⟩, rfl, hy⟩
  obtain ⟨f, hf0, hfs⟩ := h (fun p q => q.down.1 = p.down.1 + 1 ∧ R q.down.1 q.down.2)
    htotal ⟨(0, y₀)⟩
  have hfst : ∀ n, (f n).down.1 = n := by
    intro n
    induction n with
    | zero => rw [hf0]
    | succ n ih => rw [(hfs n).1, ih]
  refine ⟨fun n => (f n).down.2, fun n => ?_⟩
  cases n with
  | zero => show R 0 (f 0).down.2; rw [hf0]; exact hy₀
  | succ n =>
    have h₁ := (hfs n).2
    rw [hfst (n + 1)] at h₁
    exact h₁

end ConstructiveOrdinals
