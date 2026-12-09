import ConstructiveOrdinals.Defs
import ConstructiveOrdinals.WellFounded
import ConstructiveOrdinals.Aczel

/-!
# Plumpness: lower subsets of ordinals are representable

Port of `Ordinal/Plump.v`.

Taylor's plumpness condition (*Intuitionistic Sets and Ordinals*, Def 4.1) says
that if `γ ⊂ β ≺ α`, where `γ` is a subset of the carrier that is itself an
ordinal, then `γ ≺ α`. Here the carrier is `Ordinal` up to `≈`, the relation is
`<`, and inclusion is `≤`. A subset is a predicate `P : Ordinal → Prop` that
respects `≈`. Any plump subset is lower for `≤`, and a lower subset respects `≈`
automatically, so the result is stated for arbitrary lower subsets.

Every such subset of the predecessors of `β` is the set of predecessors of some
`y ≤ β`, with no excluded middle. The difficulty is that the predecessors of `β`
form a large type. We enumerate the ordinals `≤ γ`, up to `≈`, by a small type of
hereditary subsets (`hsub`): a subset of the pairs of a child index and a
hereditary subset of that child. The `Prop`-valued predicates stand in for
Taylor's powerset, and no choice is needed.

The last part formalises Taylor's recursive definition of an ordinal subset
(`Th`), and shows that such subsets are lower (`th_lower`) and that every element
of `Ordinal` is an ordinal in his sense (`th_below`), so `Ordinal` with `<` is a
plump ensemble. In Lean, `Th` is defined by `WellFounded.fix` and its defining
equation is `WellFounded.fix_eq`, so the Rocq lemmas about independence of the
accessibility proof are not needed.
-/

namespace ConstructiveOrdinals

universe u

namespace Ordinal

/-- A small type enumerating the ordinals `≤ γ` up to `≈`. Rocq: `Plump.hsub`. -/
def hsub : Ordinal.{u} → Type u
  | mk A g => (Σ a : A, hsub (g a)) → Prop

/-- The ordinal denoted by a hereditary subset: the tree whose children are the
chosen pairs, each read recursively. Rocq: `Plump.hev`. -/
def hev : (γ : Ordinal.{u}) → hsub γ → Ordinal.{u}
  | mk A g, V => mk {p : Σ a : A, hsub (g a) // V p} fun q => hev (g q.1.1) q.1.2

/-- Every hereditary subset of `γ` denotes an ordinal `≤ γ`. Rocq: `Plump.hev_le`. -/
theorem hev_le : ∀ (γ : Ordinal.{u}) (V : hsub γ), hev γ V ≤ γ
  | mk A g, _ => le_intro fun ⟨⟨a, s⟩, _⟩ =>
    lt_of_le_of_lt (hev_le (g a) s) (index_lt (mk A g) a)

/-- Every ordinal `≤ γ` is, up to `≈`, the denotation of a hereditary subset.
Rocq: `Plump.hev_surj`. -/
theorem hev_surj : ∀ (γ z : Ordinal.{u}), z ≤ γ → ∃ V : hsub γ, z ≈ hev γ V
  | mk A g, mk B h, hz => by
    refine ⟨fun p => ∃ b : B, h b ≈ hev (g p.1) p.2, equiv_intro ?_ ?_⟩
    · refine le_intro fun b => ?_
      obtain ⟨a, ha⟩ := lt_elim (le_elim hz b)
      obtain ⟨s, hs⟩ := hev_surj (g a) (h b) ha
      exact lt_intro ⟨⟨a, s⟩, ⟨b, hs⟩⟩ hs.le
    · refine le_intro fun ⟨⟨a, s⟩, hv⟩ => ?_
      obtain ⟨b, hb⟩ := hv
      exact lt_of_le_of_lt hb.ge (index_lt (mk B h) b)

section plump_rep

variable (P : Ordinal.{u} → Prop)

/-- A lower subset is invariant under `≈`. Rocq: `Plump.P_eq`. -/
theorem lower_inv (hLow : ∀ x y, x ≤ y → P y → P x) : ∀ x y, x ≈ y → P x → P y :=
  fun x y h hx => hLow y x h.ge hx

/-- The tree whose children are the members of `P` among the ordinals `≤ β`.
Rocq: `Plump.plump_rep`. -/
def plumpRep (β : Ordinal.{u}) : Ordinal.{u} :=
  mk {s : hsub β // P (hev β s)} fun s => hev β s.1

/-- Rocq: `Plump.plump_rep_le`. -/
theorem plump_rep_le {β : Ordinal.{u}} (hP : ∀ w, P w → w < β) : plumpRep P β ≤ β :=
  le_intro fun ⟨_, hs⟩ => hP _ hs

/-- A lower subset of the predecessors of `β` is exactly the predecessors of its representative.
Rocq: `Plump.plump_rep_spec`. -/
theorem plump_rep_spec (hLow : ∀ x y, x ≤ y → P y → P x)
    {β : Ordinal.{u}} (hP : ∀ w, P w → w < β) (w : Ordinal.{u}) :
    w < plumpRep P β ↔ P w := by
  constructor
  · intro h
    obtain ⟨⟨s, hs⟩, hw⟩ := lt_elim h
    exact hLow _ _ hw hs
  · intro hw
    obtain ⟨V, hV⟩ := hev_surj β w (le_of_lt (hP w hw))
    exact lt_intro ⟨V, lower_inv P hLow _ _ hV hw⟩ hV.le

end plump_rep

/-- Plumpness in Taylor's form, for arbitrary lower subsets: if `P ⊂ pred β` and
`β < α` then `P = pred y` for some `y < α`. Rocq: `Plump.plump_ordinal`. -/
theorem plump_ordinal (P : Ordinal.{u} → Prop)
    (hLow : ∀ x y, x ≤ y → P y → P x)
    (β α : Ordinal.{u}) (hP : ∀ w, P w → w < β) (hβ : β < α) :
    ∃ y, y < α ∧ ∀ w, w < y ↔ P w :=
  ⟨plumpRep P β, lt_of_le_of_lt (plump_rep_le P hP) hβ, plump_rep_spec P hLow hP⟩

/-- The representative of a subset is unique up to `≈`. Rocq: `Plump.plump_rep_unique`. -/
theorem plump_rep_unique {y y' : Ordinal.{u}} (h : ∀ w, w < y ↔ w < y') : y ≈ y' :=
  equiv_of_forall_lt_iff h

/-! ## Relation to the transitive closure

`hsub x` and the transitive closure type of `x` are small types defined by recursion on the
tree `x`. A node of the transitive closure is a single path to a subtree, so it denotes a subtree
that literally occurs in `x`. An element of `hsub x` is a set of pairs of a child and a hereditary
subset of it, and denotes a pruned or guarded copy of part of `x`. For example `hsub 1` is `Prop`,
with `hev 1 φ` the truth value `{0 | φ}`, whereas the transitive closure of `2` has only the two
nodes `1` and `0`.

Every node is represented in `hsub x`. The converse, that every ordinal below `x` represented
there is a node, is equivalent to the excluded middle, by `tc_realizes_iff_EM`. So `hsub` is the
constructive replacement for `tc_realizes`. -/

/-- Every node of the transitive closure is represented in `hsub`. Rocq: `Plump.tc_node_hsub`. -/
theorem tc_node_hsub (x : Ordinal.{u}) (k : ordTransitiveClosureType x) :
    ∃ V : hsub x, ordTransitiveClosureOrd x k ≈ hev x V :=
  hev_surj x _ (le_of_lt (lt_of_lt_of_le (index_lt (ordTransitiveClosure x) k)
    (ord_transitive_closure_le2 x)))

/-- Every ordinal below `x` that is represented in `hsub x` is a node exactly when the excluded
middle holds. Rocq: `Plump.hsub_realized_iff_EM`. -/
theorem hsub_realized_iff_EM :
    (∀ (x : Ordinal.{u}) (V : hsub x), hev x V < x →
      ∃ k, ordTransitiveClosureOrd x k ≈ hev x V) ↔ ExcludedMiddle :=
  ⟨fun h => tc_realizes_EM fun x z hz => by
      obtain ⟨V, hV⟩ := hev_surj x z (le_of_lt hz)
      obtain ⟨k, hk⟩ := h x V (lt_of_le_of_lt hV.ge hz)
      exact ⟨k, equiv_trans hk (equiv_symm hV)⟩,
   fun em x V hlt => tc_realizes em x (hev x V) hlt⟩

/-! ## Taylor's recursive notion of ordinal

Taylor defines a subset `U` of the carrier to be an ordinal by a recursion
(Def 4.1 and Prop 4.3) whose truth value is

  `ϑ(U) = ⋀{ ϑ(‖b‖) ∧ ϑ(V) ⇒ V ≺ U : V ⊂ b ∈ U } ∧ ⋀{ ϑ(‖b‖) : b ∈ U }`

where `‖b‖` is the set of predecessors of `b`, `V ⊂ b` means `V ⊂ ‖b‖` and `V ≺ U` means
`V = ‖d‖` for some `d ∈ U`. We define `Th a U` for `U` bounded by `a`, by well-founded recursion
on `a`. -/

/-- Rocq: `Plump.Sub`. -/
abbrev Sub : Type (u + 1) := Ordinal.{u} → Prop

/-- Rocq: `Plump.sub_inv`. -/
def SubInv (U : Sub.{u}) : Prop := ∀ x y : Ordinal.{u}, x ≈ y → U x → U y

/-- The predecessors `‖b‖` of `b`. Rocq: `Plump.below`. -/
def belowSet (b : Ordinal.{u}) : Sub.{u} := fun e => e < b

/-- `V ⊂ ‖b‖`. Rocq: `Plump.sub_in`. -/
def SubIn (V : Sub.{u}) (b : Ordinal.{u}) : Prop := ∀ e, V e → e < b

/-- `V ≺ U`: `V = ‖d‖` for some `d ∈ U`. Rocq: `Plump.sub_el`. -/
def SubEl (V U : Sub.{u}) : Prop := ∃ d, U d ∧ ∀ e, V e ↔ e < d

/-- Rocq: `Plump.sub_lower`. -/
def SubLower (U : Sub.{u}) : Prop := ∀ x y : Ordinal.{u}, x ≤ y → U y → U x

/-- Rocq: `Plump.below_inv`. -/
theorem below_inv (b : Ordinal.{u}) : SubInv (belowSet b) :=
  fun _ _ h hx => lt_of_le_of_lt h.ge hx

/-- One step of the recursion. Rocq: `Plump.ThF`. -/
def ThF (a : Ordinal.{u}) (rec : ∀ b, b < a → Sub.{u} → Prop) (U : Sub.{u}) : Prop :=
  (∀ b, U b → b < a) ∧
  (∀ b (hb : b < a), U b → rec b hb (belowSet b)) ∧
  (∀ b (hb : b < a), U b → ∀ V, SubInv V → SubIn V b →
    rec b hb (belowSet b) → rec b hb V → SubEl V U)

/-- `Th a U`: `U`, which is bounded by `a`, is an ordinal subset in Taylor's sense.
Rocq: `Plump.Th`. -/
def Th (a : Ordinal.{u}) : Sub.{u} → Prop :=
  lt_wf.fix (C := fun _ => Sub.{u} → Prop) ThF a

/-- Taylor's defining equation holds, so the recursion is sound. In Lean this is
`WellFounded.fix_eq`; Rocq's `ThF_cong` and `Th_irrel` are not needed. Rocq: `Plump.Th_eq`. -/
theorem Th_eq (a : Ordinal.{u}) (U : Sub.{u}) : Th a U ↔
    ((∀ b, U b → b < a) ∧
     (∀ b, b < a → U b → Th b (belowSet b)) ∧
     (∀ b, b < a → U b → ∀ V, SubInv V → SubIn V b →
        Th b (belowSet b) → Th b V → SubEl V U)) := by
  unfold Th
  rw [WellFounded.fix_eq]
  exact Iff.rfl

/-- The value does not depend on which bound is used. Rocq: `Plump.Th_bound`. -/
theorem Th_bound (a a' : Ordinal.{u}) (U : Sub.{u}) (ha : SubIn U a) (ha' : SubIn U a')
    (h : Th a U) : Th a' U := by
  obtain ⟨_, h2, h3⟩ := (Th_eq a U).1 h
  exact (Th_eq a' U).2 ⟨ha', fun b _ hU => h2 b (ha b hU) hU,
    fun b _ hU V hV1 hV2 hb1 hb2 => h3 b (ha b hU) hU V hV1 hV2 hb1 hb2⟩

/-- An ordinal subset is lower for `≤`, given that the ordinals below its bound are ordinals.
Rocq: `Plump.lower_of_th`. -/
theorem lower_of_th (a : Ordinal.{u}) (U : Sub.{u}) (hI : SubInv U) (h : Th a U)
    (hz : ∀ z, z < a → Th z (belowSet z)) : SubLower U := by
  intro x1 y hle hUy
  obtain ⟨h1, h2, h3⟩ := (Th_eq a U).1 h
  have hya : y < a := h1 y hUy
  have hx1a : x1 < a := lt_of_le_of_lt hle hya
  have hy : Th y (belowSet y) := hz y hya
  have hsub : SubIn (belowSet x1) y := fun e he => lt_of_lt_of_le he hle
  have hx1 : Th y (belowSet x1) :=
    Th_bound x1 y (belowSet x1) (fun e he => he) hsub (hz x1 hx1a)
  obtain ⟨d, hUd, hd⟩ := h3 y hya hUy (belowSet x1) (below_inv x1) hsub hy hx1
  exact hI d x1 (equiv_of_forall_lt_iff fun e => (hd e).symm) hUd

/-- Every element of `Ordinal` is an ordinal in Taylor's sense: `Ordinal` with `<` is a plump
ensemble. The key step uses `plump_ordinal`. Rocq: `Plump.th_below`. -/
theorem th_below (x : Ordinal.{u}) : Th x (belowSet x) := by
  induction x using ltRec with
  | ind x ih =>
    refine (Th_eq x (belowSet x)).2 ⟨fun b hb => hb, fun b hb _ => ih b hb, ?_⟩
    intro b hb _ V hVinv hVsub _ hVth
    have hlow : SubLower V :=
      lower_of_th b V hVinv hVth (fun z hz => ih z (lt_trans hz hb))
    obtain ⟨y, hyx, hy⟩ := plump_ordinal V hlow b x hVsub hb
    exact ⟨y, hyx, fun e => (hy e).symm⟩

/-- Taylor's ordinal subsets are lower for `≤`, as `plump_ordinal` requires.
Rocq: `Plump.th_lower`. -/
theorem th_lower (a : Ordinal.{u}) (U : Sub.{u}) (hI : SubInv U) (h : Th a U) : SubLower U :=
  lower_of_th a U hI h fun z _ => th_below z

/-- Plumpness for Taylor's ordinal subsets: such a subset bounded by `a < α` is `pred y` for some
`y < α`. Rocq: `Plump.th_plump`. -/
theorem th_plump (a : Ordinal.{u}) (U : Sub.{u}) (α : Ordinal.{u}) (hI : SubInv U) (h : Th a U)
    (ha : a < α) : ∃ y, y < α ∧ ∀ e, U e ↔ e < y := by
  have h1 : SubIn U a := ((Th_eq a U).1 h).1
  obtain ⟨y, hy, hy'⟩ := plump_ordinal U (th_lower a U hI h) a α h1 ha
  exact ⟨y, hy, fun e => (hy' e).symm⟩

end Ordinal

end ConstructiveOrdinals
