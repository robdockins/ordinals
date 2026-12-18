import ConstructiveOrdinals.NaturalArith
import ConstructiveOrdinals.Veblen.Constructive
import ConstructiveOrdinals.Prelude.Relations
import ConstructiveOrdinals.WellFounded

/-!
# Aczel sets and the Mostowski collapse

Port of `Ordinal/Aczel.v`.

An ordinal tree read as an Aczel set has its own extensional equality `ExtEq`
(`≐`, hereditary bisimilarity) and membership `ExtIn` (`∈`). The ordinal of a
well-founded relation (`wfOrderType`) is its Mostowski collapse, and the round trip
through the transitive closure (`vnCollapse`) is a von Neumann ordinal. This
file proves the collapse facts that hold constructively, and shows that the
classical ones (`≈`-invariance, the fixed-point property, downward closure of
the image, totality) are each equivalent to the excluded middle. It also
relates bisimulation of relations to `≐`, as simulation is related to `≤`,
using the child graph of a tree for the pointed version.
-/

namespace ConstructiveOrdinals

universe u v w

namespace Ordinal

/-! ## The extensional collapse of the transitive closure

Read as an Aczel set, an ordinal tree has its own extensional equality
`ExtEq` (hereditary bisimulation), finer than `≈`, which identifies trees of
equal rank. The round trip `wfOrderType (ordR x)` is the Mostowski collapse of the
transitive closure of `x`. Classically it is the von Neumann ordinal of `x`, so
`≈`-equivalent trees have extensionally equal collapses; constructively the
collapse determines `x` up to `≈`, but respects `≈` only if the excluded middle
holds. The witness is the tree with children `1` and `s`, where `s` has a child
`0` for each proof of `P`: it is `≈ 2`, and its collapse contains the
truth-value set `{0 | P}` (Taylor's `{∅ : P}`). The next section makes the
collapse exact. -/

/-- Extensional (Aczel) equality of trees: hereditary bisimulation.
Rocq: `Aczel.ext_eq`. -/
def ExtEq : Ordinal.{u} → Ordinal.{u} → Prop
  | mk A f, mk B g => (∀ a : A, ∃ b : B, ExtEq (f a) (g b)) ∧ (∀ b : B, ∃ a : A, ExtEq (f a) (g b))

/-- Extensional (Aczel) equality of trees. Rocq: `Aczel` notation `x ≐ y`. -/
infix:50 " ≐ " => ExtEq

theorem ExtEq.intro {A B : Type u} {f : A → Ordinal.{u}} {g : B → Ordinal.{u}}
    (h₁ : ∀ a, ∃ b, f a ≐ g b) (h₂ : ∀ b, ∃ a, f a ≐ g b) :
    mk A f ≐ mk B g :=
  show (∀ a, ∃ b, f a ≐ g b) ∧ (∀ b, ∃ a, f a ≐ g b) from ⟨h₁, h₂⟩

theorem ExtEq.elim {A B : Type u} {f : A → Ordinal.{u}} {g : B → Ordinal.{u}}
    (h : mk A f ≐ mk B g) :
    (∀ a, ∃ b, f a ≐ g b) ∧ (∀ b, ∃ a, f a ≐ g b) :=
  h

/-- Rocq: `Aczel.ext_eq_ord_eq`. -/
theorem ext_eq_ord_eq : ∀ x y : Ordinal.{u}, x ≐ y → x ≈ y
  | mk A f, mk B g, h =>
    equiv_intro
      (le_intro fun a =>
        let ⟨b, hb⟩ := (ExtEq.elim h).1 a
        lt_intro (show (mk B g).Carrier from b) (ext_eq_ord_eq (f a) (g b) hb).le)
      (le_intro fun b =>
        let ⟨a, ha⟩ := (ExtEq.elim h).2 b
        lt_intro (show (mk A f).Carrier from a) (ext_eq_ord_eq (f a) (g b) ha).ge)

/-- Rocq: `Aczel.vn_collapse_ext_reflects`. -/
theorem vn_collapse_ext_reflects {x y : Ordinal.{u}} (h : vnCollapse x ≐ vnCollapse y) :
    x ≈ y :=
  equiv_trans (equiv_symm (ord_R_round_trip x))
    (equiv_trans (ext_eq_ord_eq _ _ h) (ord_R_round_trip y))

private theorem tc_two_cases (b : ordTransitiveClosureType (2 : Ordinal.{u})) :
    ordTransitiveClosureOrd 2 b ≈ 0 ∨ ordTransitiveClosureOrd 2 b ≈ 1 :=
  match b with
  | .inl _ => .inr (equiv_refl _)
  | .inr ⟨_, .inl _⟩ => .inl (equiv_refl _)
  | .inr ⟨_, .inr ⟨_, .inl e⟩⟩ => e.elim
  | .inr ⟨_, .inr ⟨_, .inr ⟨e, _⟩⟩⟩ => e.elim

/-- The collapse respects `≈` only if the excluded middle holds.
Rocq: `Aczel.vn_collapse_ext_EM`. -/
theorem vn_collapse_ext_EM
    (h : ∀ x y : Ordinal.{u}, x ≈ y → vnCollapse x ≐ vnCollapse y) : ExcludedMiddle :=
  fun P => by
    let s : Ordinal.{u} := mk (ULift.{u} (PLift P)) fun _ => 0
    let y : Ordinal.{u} := mk (ULift.{u} Bool) fun b => cond b.down 1 s
    have hs1 : s ≤ 1 := le_intro fun _ => succ_lt 0
    have hy : y ≈ 2 := equiv_intro
      (le_intro fun ⟨b⟩ => by
        cases b with
        | true => exact succ_lt 1
        | false => exact lt_of_le_of_lt hs1 (succ_lt 1))
      (le_intro fun _ => lt_intro (show y.Carrier from ⟨true⟩) (le_refl _))
    have hc : mk _ ((fun w => wfRank (ordR y) w (((ord_R_well_founded y)).apply w))) ≐ mk _ ((fun w => wfRank (ordR 2) w (((ord_R_well_founded 2)).apply w))) := h y 2 hy
    obtain ⟨b, hb⟩ := (ExtEq.elim hc).1 (.inl ⟨false⟩)
    have hb' : s ≈ ordTransitiveClosureOrd 2 b :=
      equiv_trans (equiv_symm (ord_R_elt_eq y (.inl ⟨false⟩)))
        (equiv_trans (ext_eq_ord_eq _ _ hb) (ord_R_elt_eq 2 b))
    match tc_two_cases b with
    | .inl h0 =>
      exact .inr fun p => lt_irrefl 0
        (lt_of_lt_of_le (lt_intro (show s.Carrier from ⟨⟨p⟩⟩) (le_refl _)) (le_trans hb'.le h0.le))
    | .inr h1 =>
      obtain ⟨⟨⟨p⟩⟩, _⟩ := lt_elim (lt_of_lt_of_le (succ_lt 0) (le_trans h1.ge hb'.ge))
      exact .inl p

/-- Classically, every ordinal below a node of the transitive closure is
realized, up to `≈`, by another node. Rocq: `Aczel.tc_realizes_below`. -/
theorem tc_realizes_below (em : ExcludedMiddle) (x : Ordinal.{u}) :
    ∀ (a : ordTransitiveClosureType x) (z : Ordinal.{u}), z < ordTransitiveClosureOrd x a →
      ∃ k, ordTransitiveClosureOrd x k ≈ z := by
  intro a
  induction a using (ord_R_well_founded x).induction with
  | h a ih =>
    intro z hz
    obtain ⟨q, hq⟩ := lt_elim hz
    obtain ⟨k, hk⟩ := ord_transitive_closure_transitive x a q
    match order_total em (ordTransitiveClosureOrd x k) z with
    | .inl hkz => exact ⟨k, equiv_intro hkz (le_trans hq hk.ge)⟩
    | .inr hzk => exact ih k (lt_of_le_of_lt hk.le (index_lt _ q)) z hzk

/-- Rocq: `Aczel.tc_realizes`. -/
theorem tc_realizes (em : ExcludedMiddle) (x z : Ordinal.{u}) (hz : z < x) :
    ∃ k, ordTransitiveClosureOrd x k ≈ z := by
  obtain ⟨j, hj⟩ := lt_elim (lt_of_lt_of_le hz (ord_transitive_closure_eq x).ge)
  match order_total em (ordTransitiveClosureOrd x j) z with
  | .inl hjz => exact ⟨j, equiv_intro hjz hj⟩
  | .inr hzj => exact tc_realizes_below em x j z hzj

/-- Rocq: `Aczel.wf_rank_ord_R_ext`. -/
theorem wf_rank_ord_R_ext (em : ExcludedMiddle) (x y : Ordinal.{u}) :
    ∀ (a : ordTransitiveClosureType x) (b : ordTransitiveClosureType y)
      (ha : Acc (ordR x) a) (hb : Acc (ordR y) b),
      ordTransitiveClosureOrd x a ≈ ordTransitiveClosureOrd y b →
      wfRank (ordR x) a ha ≐ wfRank (ordR y) b hb := by
  intro a
  induction a using (ord_R_well_founded x).induction with
  | h a ih =>
    intro b ha hb hab
    rw [wfRank_unfold (ordR x) a ha, wfRank_unfold (ordR y) b hb]
    refine ExtEq.intro (fun ⟨a', ha'⟩ => ?_) (fun ⟨b', hb'⟩ => ?_)
    · obtain ⟨k, hk⟩ := tc_realizes_below em y b (ordTransitiveClosureOrd x a')
        (lt_of_lt_of_le ha' hab.le)
      have hkb : ordR y k b := lt_of_le_of_lt hk.le (lt_of_lt_of_le ha' hab.le)
      exact ⟨⟨k, hkb⟩, ih a' ha' k _ _ (equiv_symm hk)⟩
    · obtain ⟨k, hk⟩ := tc_realizes_below em x a (ordTransitiveClosureOrd y b')
        (lt_of_lt_of_le hb' hab.ge)
      have hka : ordR x k a := lt_of_le_of_lt hk.le (lt_of_lt_of_le hb' hab.ge)
      exact ⟨⟨k, hka⟩, ih k hka b' _ _ hk⟩

/-- Classically, the collapse maps `≈`-equivalent trees to extensionally equal
sets. Rocq: `Aczel.vn_collapse_ext_classical`. -/
theorem vn_collapse_ext_classical (em : ExcludedMiddle) {x y : Ordinal.{u}} (h : x ≈ y) :
    vnCollapse x ≐ vnCollapse y := by
  show mk _ ((fun w => wfRank (ordR x) w (((ord_R_well_founded x)).apply w))) ≐ mk _ ((fun w => wfRank (ordR y) w (((ord_R_well_founded y)).apply w)))
  refine ExtEq.intro (fun a => ?_) (fun b => ?_)
  · obtain ⟨k, hk⟩ := tc_realizes em y (ordTransitiveClosureOrd x a)
      (lt_of_lt_of_le (lt_of_lt_of_le (index_lt (ordTransitiveClosure x) a)
        (ord_transitive_closure_le2 x)) h.le)
    exact ⟨k, wf_rank_ord_R_ext em x y a k _ _ (equiv_symm hk)⟩
  · obtain ⟨k, hk⟩ := tc_realizes em x (ordTransitiveClosureOrd y b)
      (lt_of_lt_of_le (lt_of_lt_of_le (index_lt (ordTransitiveClosure y) b)
        (ord_transitive_closure_le2 y)) h.ge)
    exact ⟨k, wf_rank_ord_R_ext em x y k b _ _ hk⟩

/-- Conversely, realizing every ordinal below a tree by a node of its transitive closure implies
the excluded middle: the truth value `{0 | P}` is below `2`, but a node of the transitive closure
of `2` is `≈ 0` or `≈ 1`, which decides `P`. Rocq: `Aczel.tc_realizes_EM`. -/
theorem tc_realizes_EM
    (h : ∀ x z : Ordinal.{u}, z < x → ∃ k, ordTransitiveClosureOrd x k ≈ z) : ExcludedMiddle :=
  fun P => by
    let s : Ordinal.{u} := mk (ULift.{u} (PLift P)) fun _ => 0
    have hs1 : s ≤ 1 := le_intro fun _ => succ_lt 0
    obtain ⟨b, hb⟩ := h 2 s (lt_of_le_of_lt hs1 (succ_lt 1))
    match tc_two_cases b with
    | .inl h0 =>
      exact .inr fun p => lt_irrefl 0
        (lt_of_lt_of_le (lt_intro (show s.Carrier from ⟨⟨p⟩⟩) (le_refl _)) (le_trans hb.ge h0.le))
    | .inr h1 =>
      obtain ⟨⟨⟨p⟩⟩, _⟩ := lt_elim (lt_of_lt_of_le (succ_lt 0) (le_trans h1.ge hb.le))
      exact .inl p

/-- The image of the transitive closure collapse is closed downwards exactly when the excluded
middle holds. Rocq: `Aczel.tc_realizes_iff_EM`. -/
theorem tc_realizes_iff_EM :
    (∀ x z : Ordinal.{u}, z < x → ∃ k, ordTransitiveClosureOrd x k ≈ z) ↔ ExcludedMiddle :=
  ⟨tc_realizes_EM, fun em x z hz => tc_realizes em x z hz⟩

/-- The collapse respects `≈` exactly when the excluded middle holds.
Rocq: `Aczel.vn_collapse_ext_iff_EM`. -/
theorem vn_collapse_ext_iff_EM :
    (∀ x y : Ordinal.{u}, x ≈ y ↔ vnCollapse x ≐ vnCollapse y) ↔ ExcludedMiddle :=
  ⟨fun h => vn_collapse_ext_EM fun x y hxy => (h x y).1 hxy,
   fun em _ _ => ⟨fun h => vn_collapse_ext_classical em h, vn_collapse_ext_reflects⟩⟩

/-! ## Bisimulation of relations

Simulation of well-founded relations plays the role of `≤` between ordinals:
`wf_order_type_simulates` relates `≤` on the ordinals of two relations to simulation of the
relations, and `ord_R_simulates` relates `≤` on ordinals to simulation of their relations
`ordR`. Bisimulation plays the same role for extensional equality `≐`. A relation `F` is a
bisimulation when it is a simulation in both directions. Two relations are bisimilar when there
is a bisimulation that is total and onto, so it relates every element of each relation to some
element of the other.

* `wf_order_type_bisimilar`: `wfOrderType R ≐ wfOrderType S` iff `R` and `S` are bisimilar.
* `vn_collapse_bisimilar`: `vnCollapse x ≐ vnCollapse y` iff `ordR x` and `ordR y` are bisimilar.

The second is where the analogy with `≤` is not literal. `ord_R_round_trip` gives
`wfOrderType (ordR x) ≈ x`, so `x ≤ y` is simulation of `ordR x` by `ordR y`. But `wfOrderType (ordR x)` is
`vnCollapse x`, which is `x` only up to `≈`, not `≐`. So bisimilarity of `ordR x` and `ordR y` is
equality of the von Neumann collapses, which implies `x ≈ y` but is implied by it only given the
excluded middle (`ord_R_bisimilar_iff_EM`). For example the thin `2 = {{0}}` and the von Neumann
`2 = {0, {0}}` have bisimilar `ordR` relations but are not `≐` (`ord_R_bisimilar_not_ext_eq`). -/

section bisimulation

variable {A B : Type u}

/-- A simulation in both directions. Rocq: `Aczel.bisimulation`. -/
def Bisimulation (R : A → A → Prop) (S : B → B → Prop) (F : A → B → Prop) : Prop :=
  Simulation R S F ∧ Simulation S R (fun b a => F a b)

/-- Rocq: `Aczel.bisimilar`. -/
def Bisimilar (R : A → A → Prop) (S : B → B → Prop) : Prop :=
  ∃ F, Bisimulation R S F ∧ Total F ∧ Total (fun b a => F a b)

/-- Bisimilar relations simulate each other. Rocq: `Aczel.bisimilar_simulates`. -/
theorem bisimilar_simulates {R : A → A → Prop} {S : B → B → Prop} (h : Bisimilar R S) :
    Simulates R S ∧ Simulates S R := by
  obtain ⟨F, ⟨h1, h2⟩, h3, h4⟩ := h
  exact ⟨⟨F, h1, h3⟩, ⟨fun b a => F a b, h2, h4⟩⟩

/-- A bisimulation relates elements with extensionally equal collapses.
Rocq: `Aczel.bisimulation_collapse`. -/
theorem bisimulation_collapse {R : A → A → Prop} {S : B → B → Prop} {F : A → B → Prop}
    (hF : Bisimulation R S F) :
    ∀ a (ha : Acc R a) b (hb : Acc S b), F a b → wfRank R a ha ≐ wfRank S b hb := by
  obtain ⟨hf, hbk⟩ := hF
  intro a ha
  induction ha with
  | intro a _ ih =>
    intro b hb hab
    rw [wfRank_unfold R a, wfRank_unfold S b]
    refine ExtEq.intro (fun ⟨a', ha'⟩ => ?_) (fun ⟨b', hb'⟩ => ?_)
    · obtain ⟨b'', hb'', hF'⟩ := hf a a' b ha' hab
      exact ⟨⟨b'', hb''⟩, ih a' ha' b'' (hb.inv hb'') hF'⟩
    · obtain ⟨a'', ha'', hF'⟩ := hbk b b' a hb' hab
      exact ⟨⟨a'', ha''⟩, ih a'' ha'' b' (hb.inv hb') hF'⟩

/-- Rocq: `Aczel.wf_order_type_bisimilar1`. -/
theorem wf_order_type_bisimilar1 {R : A → A → Prop} {S : B → B → Prop} (HR : WellFounded R)
    (HS : WellFounded S) (h : Bisimilar R S) : wfOrderType R HR ≐ wfOrderType S HS := by
  obtain ⟨F, hF, htot, honto⟩ := h
  show ExtEq (mk _ ((fun w => wfRank R w (HR.apply w)))) (mk _ ((fun w => wfRank S w (HS.apply w))))
  refine ExtEq.intro (fun a => ?_) (fun b => ?_)
  · obtain ⟨b, hab⟩ := htot a
    exact ⟨b, bisimulation_collapse hF a (HR.apply a) b (HS.apply b) hab⟩
  · obtain ⟨a, hab⟩ := honto b
    exact ⟨a, bisimulation_collapse hF a (HR.apply a) b (HS.apply b) hab⟩

/-- Extensionally equal collapses form a bisimulation.
Rocq: `Aczel.collapse_bisimulation`. -/
theorem collapse_bisimulation (R : A → A → Prop) (S : B → B → Prop) :
    Bisimulation R S
      (fun a b => ∃ (ha : Acc R a) (hb : Acc S b), wfRank R a ha ≐ wfRank S b hb) := by
  refine ⟨?_, ?_⟩
  · intro a a' b ha' hF
    obtain ⟨ha, hb, hab⟩ := hF
    rw [wfRank_unfold R a, wfRank_unfold S b] at hab
    obtain ⟨⟨b', hb'⟩, hcd⟩ := (ExtEq.elim hab).1 ⟨a', ha'⟩
    exact ⟨b', hb', ha.inv ha', hb.inv hb', hcd⟩
  · intro b b' a hb' hF
    obtain ⟨ha, hb, hab⟩ := hF
    rw [wfRank_unfold R a, wfRank_unfold S b] at hab
    obtain ⟨⟨a', ha'⟩, hcd⟩ := (ExtEq.elim hab).2 ⟨b', hb'⟩
    exact ⟨a', ha', ha.inv ha', hb.inv hb', hcd⟩

/-- Rocq: `Aczel.wf_order_type_bisimilar2`. -/
theorem wf_order_type_bisimilar2 {R : A → A → Prop} {S : B → B → Prop} (HR : WellFounded R)
    (HS : WellFounded S) (h : wfOrderType R HR ≐ wfOrderType S HS) : Bisimilar R S := by
  obtain ⟨h1, h2⟩ := ExtEq.elim
    (show ExtEq (mk _ ((fun w => wfRank R w (HR.apply w)))) (mk _ ((fun w => wfRank S w (HS.apply w)))) from h)
  refine ⟨fun a b => ∃ (ha : Acc R a) (hb : Acc S b), wfRank R a ha ≐ wfRank S b hb,
    collapse_bisimulation R S, ?_, ?_⟩
  · intro a
    obtain ⟨b, hb⟩ := h1 a
    exact ⟨b, HR.apply a, HS.apply b, hb⟩
  · intro b
    obtain ⟨a, ha⟩ := h2 b
    exact ⟨a, HR.apply a, HS.apply b, ha⟩

/-- Bisimilarity of well-founded relations is extensional equality of their ordinals, as
simulation is `≤` (`wf_order_type_simulates`). Rocq: `Aczel.wf_order_type_bisimilar`. -/
theorem wf_order_type_bisimilar {R : A → A → Prop} {S : B → B → Prop} (HR : WellFounded R)
    (HS : WellFounded S) : wfOrderType R HR ≐ wfOrderType S HS ↔ Bisimilar R S :=
  ⟨wf_order_type_bisimilar2 HR HS, wf_order_type_bisimilar1 HR HS⟩

end bisimulation

/-- The counterpart of `ord_R_simulates`, with the von Neumann collapse
`vnCollapse x = wfOrderType (ordR x)` in place of `x`. Rocq: `Aczel.vn_collapse_bisimilar`. -/
theorem vn_collapse_bisimilar (x y : Ordinal.{u}) :
    vnCollapse x ≐ vnCollapse y ↔ Bisimilar (ordR x) (ordR y) :=
  wf_order_type_bisimilar (ord_R_well_founded x) (ord_R_well_founded y)

/-- Bisimilar `ordR` relations give equivalent ordinals.
Rocq: `Aczel.bisimilar_ord_R_eq`. -/
theorem bisimilar_ord_R_eq {x y : Ordinal.{u}} (h : Bisimilar (ordR x) (ordR y)) : x ≈ y :=
  vn_collapse_ext_reflects ((vn_collapse_bisimilar x y).2 h)

/-- The converse holds exactly when the excluded middle does.
Rocq: `Aczel.ord_R_bisimilar_iff_EM`. -/
theorem ord_R_bisimilar_iff_EM :
    (∀ x y : Ordinal.{u}, x ≈ y → Bisimilar (ordR x) (ordR y)) ↔ ExcludedMiddle :=
  ⟨fun h => vn_collapse_ext_EM fun x y hxy => (vn_collapse_bisimilar x y).2 (h x y hxy),
   fun em x y hxy => (vn_collapse_bisimilar x y).1 (vn_collapse_ext_classical em hxy)⟩

/-- The von Neumann `2 = {0, {0}}`. Rocq: `Aczel.vn_two`. -/
def vnTwo : Ordinal.{u} := mk (ULift.{u} Bool) fun b => cond b.down 1 0

/-- Rocq: `Aczel.two_not_ext_eq_vn_two`. -/
theorem two_not_ext_eq_vn_two : ¬ ((2 : Ordinal.{u}) ≐ vnTwo.{u}) := fun h => by
  obtain ⟨a, ha⟩ := (ExtEq.elim h).2 ⟨false⟩
  obtain ⟨b, _⟩ := (ExtEq.elim ha).1 PUnit.unit
  exact b.elim

/-- Rocq: `Aczel.two_nodes_01`. -/
theorem two_nodes_01 (b : ordTransitiveClosureType (2 : Ordinal.{u})) :
    ordTransitiveClosureOrd 2 b ≈ 0 ∨ ordTransitiveClosureOrd 2 b ≈ 1 :=
  tc_two_cases b

/-- Rocq: `Aczel.vn_two_nodes_01`. -/
theorem vn_two_nodes_01 (n : ordTransitiveClosureType vnTwo.{u}) :
    ordTransitiveClosureOrd vnTwo n ≈ 0 ∨ ordTransitiveClosureOrd vnTwo n ≈ 1 :=
  match n with
  | .inl ⟨true⟩ => .inr (equiv_refl _)
  | .inl ⟨false⟩ => .inl (equiv_refl _)
  | .inr ⟨⟨true⟩, .inl _⟩ => .inl (equiv_refl _)
  | .inr ⟨⟨true⟩, .inr ⟨_, .inl e⟩⟩ => e.elim
  | .inr ⟨⟨true⟩, .inr ⟨_, .inr ⟨e, _⟩⟩⟩ => e.elim
  | .inr ⟨⟨false⟩, .inl e⟩ => e.elim
  | .inr ⟨⟨false⟩, .inr ⟨e, _⟩⟩ => e.elim

/-- Among ordinals that are `≈ 0` or `≈ 1`, `p < q` forces `p ≈ 0` and `q ≈ 1`.
Rocq: `Aczel.lt_01`. -/
theorem lt_01 (p q : Ordinal.{u}) (hp : p ≈ 0 ∨ p ≈ 1) (hq : q ≈ 0 ∨ q ≈ 1) (h : p < q) :
    p ≈ 0 ∧ q ≈ 1 := by
  rcases hq with hq | hq
  · exact (zero_lt p (lt_of_lt_of_le h hq.le)).elim
  · rcases hp with hp | hp
    · exact ⟨hp, hq⟩
    · exact (lt_irrefl 1 (lt_of_le_of_lt hp.ge (lt_of_lt_of_le h hq.le))).elim

/-- Rocq: `Aczel.two_vn_two_ord_R_bisimilar`. -/
theorem two_vn_two_ord_R_bisimilar :
    Bisimilar (ordR (2 : Ordinal.{u})) (ordR vnTwo.{u}) := by
  let n0 : ordTransitiveClosureType (2 : Ordinal.{u}) := .inr ⟨PUnit.unit, .inl PUnit.unit⟩
  let m0 : ordTransitiveClosureType vnTwo.{u} := .inl ⟨false⟩
  have hn0 : ordTransitiveClosureOrd 2 n0 ≈ 0 := equiv_refl _
  have hm0 : ordTransitiveClosureOrd vnTwo m0 ≈ 0 := equiv_refl _
  refine ⟨fun a b => ordTransitiveClosureOrd 2 a ≈ ordTransitiveClosureOrd vnTwo b,
    ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a a' b ha' hab
    obtain ⟨ha'0, ha1⟩ := lt_01 _ _ (two_nodes_01 a') (two_nodes_01 a) ha'
    have hb1 : 1 ≤ ordTransitiveClosureOrd vnTwo b := (equiv_trans (equiv_symm hab) ha1).ge
    exact ⟨m0, lt_of_le_of_lt hm0.le (lt_of_lt_of_le (succ_lt 0) hb1),
      equiv_trans ha'0 (equiv_symm hm0)⟩
  · intro b b' a hb' hab
    obtain ⟨hb'0, hb1⟩ := lt_01 _ _ (vn_two_nodes_01 b') (vn_two_nodes_01 b) hb'
    have ha1 : 1 ≤ ordTransitiveClosureOrd 2 a := (equiv_trans hab hb1).ge
    exact ⟨n0, lt_of_le_of_lt hn0.le (lt_of_lt_of_le (succ_lt 0) ha1),
      equiv_trans hn0 (equiv_symm hb'0)⟩
  · intro a
    rcases two_nodes_01 a with h | h
    · exact ⟨m0, equiv_trans h (equiv_symm hm0)⟩
    · exact ⟨.inl ⟨true⟩, h⟩
  · intro b
    rcases vn_two_nodes_01 b with h | h
    · exact ⟨n0, equiv_trans hn0 (equiv_symm h)⟩
    · exact ⟨.inl PUnit.unit, equiv_symm h⟩

/-- Bisimilarity of `ordR` is strictly weaker than `≐`.
Rocq: `Aczel.ord_R_bisimilar_not_ext_eq`. -/
theorem ord_R_bisimilar_not_ext_eq :
    ∃ x y : Ordinal.{u}, Bisimilar (ordR x) (ordR y) ∧ ¬ x ≐ y :=
  ⟨2, vnTwo, two_vn_two_ord_R_bisimilar, two_not_ext_eq_vn_two⟩

/-! ## Aczel sets and the Mostowski collapse

Reading trees as Aczel sets, with `ExtEq` as equality and `ExtIn` as
membership, `wfRank` is exactly the Mostowski collapse of a well-founded
relation: it satisfies the collapse equation `π(a) = {π(b) | b R a}` by
definition, and is its unique solution (`mostowski_unique`); it is injective
when the relation is extensional (`mostowski_injective`) and lands in
transitive sets when the relation is transitive (`mostowski_transitive`). All
of this is constructive.

So `vnCollapse x` is a von Neumann ordinal in the sense of constructive set
theory, a transitive set of transitive sets (`vn_collapse_czf_ordinal`).
Classically these are exactly its fixed points (`vn_collapse_czf_fixed`), so
`vnCollapse` identifies trees up to `≈` with von Neumann ordinals up to
extensional equality (`vn_collapse_quotient_classical`). That every von
Neumann ordinal is a fixed point implies the excluded middle
(`vn_collapse_czf_fixed_EM`).

In Lean, `wfRank` does not depend on the accessibility proof, by definitional
proof irrelevance, so `wf_rank_ext_irrelevant` is reflexivity. -/

/-- Rocq: `Aczel.ext_eq_refl`. -/
theorem ext_eq_refl : ∀ x : Ordinal.{u}, x ≐ x
  | mk _ f => ExtEq.intro (fun a => ⟨a, ext_eq_refl (f a)⟩) (fun a => ⟨a, ext_eq_refl (f a)⟩)

/-- Rocq: `Aczel.ext_eq_sym`. -/
theorem ext_eq_symm : ∀ x y : Ordinal.{u}, x ≐ y → y ≐ x
  | mk _ _, mk _ _, h => ExtEq.intro
    (fun b => let ⟨a, ha⟩ := (ExtEq.elim h).2 b; ⟨a, ext_eq_symm _ _ ha⟩)
    (fun a => let ⟨b, hb⟩ := (ExtEq.elim h).1 a; ⟨b, ext_eq_symm _ _ hb⟩)

/-- Rocq: `Aczel.ext_eq_trans`. -/
theorem ext_eq_trans : ∀ x y z : Ordinal.{u}, x ≐ y → y ≐ z → x ≐ z
  | mk _ _, mk _ _, mk _ _, h₁, h₂ => ExtEq.intro
    (fun a =>
      let ⟨b, hb⟩ := (ExtEq.elim h₁).1 a
      let ⟨c, hc⟩ := (ExtEq.elim h₂).1 b
      ⟨c, ext_eq_trans _ _ _ hb hc⟩)
    (fun c =>
      let ⟨b, hb⟩ := (ExtEq.elim h₂).2 c
      let ⟨a, ha⟩ := (ExtEq.elim h₁).2 b
      ⟨a, ext_eq_trans _ _ _ ha hb⟩)

/-- Rocq: `Aczel.ext_eq_intro`. -/
theorem ext_eq_intro : ∀ x y : Ordinal.{u},
    (∀ i : x.Carrier, ∃ j : y.Carrier, x i ≐ y j) →
    (∀ j : y.Carrier, ∃ i : x.Carrier, x i ≐ y j) → x ≐ y
  | mk _ _, mk _ _, h₁, h₂ => ExtEq.intro h₁ h₂

/-- Membership up to extensional equality. Rocq's definition matches on `x`.
Rocq: `Aczel.ext_in`. -/
def ExtIn (y x : Ordinal.{u}) : Prop := ∃ i : x.Carrier, y ≐ x i

/-- Aczel membership of trees, so that `y ∈ x` means `ExtIn y x`.
Rocq: `Aczel` notation `y ∈ x`. -/
instance : Membership Ordinal.{u} Ordinal.{u} := ⟨fun x y => ExtIn y x⟩

/-- Rocq: `Aczel.ext_in_inv`. -/
theorem ext_in_inv {y x : Ordinal.{u}} (h : y ∈ x) : ∃ i : x.Carrier, y ≐ x i := h

/-- Rocq: `Aczel.ext_in_child`. -/
theorem ext_in_child (x : Ordinal.{u}) (i : x.Carrier) : x i ∈ x := ⟨i, ext_eq_refl _⟩

/-- Rocq: `Aczel.ext_in_eq_l`. -/
theorem ext_in_eq_l {y y' x : Ordinal.{u}} (h : y ≐ y') (hy : y ∈ x) : y' ∈ x :=
  let ⟨a, ha⟩ := hy
  ⟨a, ext_eq_trans _ _ _ (ext_eq_symm _ _ h) ha⟩

/-- Rocq: `Aczel.ext_in_eq_r`. -/
theorem ext_in_eq_r {y : Ordinal.{u}} : ∀ {x x' : Ordinal.{u}}, x ≐ x' → y ∈ x → y ∈ x'
  | mk _ _, mk _ _, h, ⟨a, ha⟩ =>
    let ⟨b, hb⟩ := (ExtEq.elim h).1 a
    ⟨b, ext_eq_trans _ _ _ ha hb⟩

/-- Rocq: `Aczel.ext_in_lt`. -/
theorem ext_in_lt {y x : Ordinal.{u}} (h : y ∈ x) : y < x :=
  let ⟨i, hi⟩ := h
  lt_of_le_of_lt (ext_eq_ord_eq _ _ hi).le (index_lt x i)

/-- The empty tree has no members. Rocq: `Aczel.zero_is_empty_set`. -/
theorem zero_is_empty_set : (∀ x : Ordinal.{u}, x ∈ (0 : Ordinal.{u})) ↔ False :=
  ⟨fun h => (h 0).elim fun i => PEmpty.elim i, fun h => h.elim⟩

/-- The members of `succ y` are the sets extensionally equal to `y`.
Rocq: `Aczel.succ_is_singleton`. -/
theorem succ_is_singleton (y : Ordinal.{u}) : ∀ x : Ordinal.{u}, x ∈ succ y ↔ x ≐ y :=
  fun _ => ⟨fun ⟨_, h⟩ => h, fun h => ⟨PUnit.unit, h⟩⟩

/-- The binary supremum is the union. Rocq: `Aczel.sup_is_union`. -/
theorem sup_is_union (a b : Ordinal.{u}) : ∀ x : Ordinal.{u}, x ∈ a ⊔ b ↔ x ∈ a ∨ x ∈ b :=
  fun _ =>
    ⟨fun ⟨i, h⟩ => match i, h with
      | .inl p, h => .inl ⟨p, h⟩
      | .inr q, h => .inr ⟨q, h⟩,
     fun h => match h with
      | .inl ⟨p, h⟩ => ⟨.inl p, h⟩
      | .inr ⟨q, h⟩ => ⟨.inr q, h⟩⟩

/-- The supremum of the members of `X` is their union. Rocq: `Aczel.sup_is_Union`. -/
theorem sup_is_Union (X : Ordinal.{u}) :
    ∀ x : Ordinal.{u}, x ∈ sup X.size ↔ ∃ a : Ordinal.{u}, x ∈ a ∧ a ∈ X :=
  fun _ =>
    ⟨fun ⟨⟨i, p⟩, h⟩ => ⟨X i, ⟨p, h⟩, ext_in_child X i⟩,
     fun ⟨_, hxa, ⟨i, hai⟩⟩ =>
       match ext_in_eq_r hai hxa with
       | ⟨p, hp⟩ => ⟨⟨i, p⟩, hp⟩⟩

/-- The thin `2 = {{0}}`. Rocq: `Aczel.thin_two`. -/
def thinTwo : Ordinal.{u} := succ (succ 0)

/-- The plump `2`, the thin `2` joined with `1`. Rocq: `Aczel.plump_two`. -/
def plumpTwo : Ordinal.{u} := succ (succ 0) ⊔ succ 0

/-- The thin and the plump `2` are `≈`. Rocq: `Aczel.plump_thin_two_approx`. -/
theorem plump_thin_two_approx : thinTwo.{u} ≈ plumpTwo.{u} :=
  equiv_intro (lub_le1 _ _)
    (lub_least (le_refl _) (le_of_lt (succ_lt (succ 0))))

/-- The thin and the plump `2` are not extensionally equal.
Rocq: `Aczel.plump_thin_two_neq`. -/
theorem plump_thin_two_neq : ¬ (thinTwo.{u} ≐ plumpTwo.{u}) := fun h => by
  have h0 : (0 : Ordinal.{u}) ∈ (succ (succ 0) : Ordinal.{u}) :=
    ext_in_eq_r (x := plumpTwo.{u}) (ext_eq_symm _ _ h)
      ((sup_is_union (succ (succ 0)) (succ 0) 0).2
        (.inr ((succ_is_singleton 0 0).2 (ext_eq_refl 0))))
  have h1 : (0 : Ordinal.{u}) ≐ succ 0 := (succ_is_singleton (succ 0) 0).1 h0
  obtain ⟨a, _⟩ := (ExtEq.elim
    (show mk PEmpty.{u + 1} PEmpty.elim ≐ mk PUnit.{u + 1} (fun _ => (0 : Ordinal.{u})) from h1)).2
      PUnit.unit
  exact PEmpty.elim a

/-- Rocq: `Aczel.transitive_set`. -/
def TransitiveSet (x : Ordinal.{u}) : Prop :=
  ∀ y, y ∈ x → ∀ v, v ∈ y → v ∈ x

/-- The constructive (CZF) notion of ordinal: a transitive set of transitive
sets. Rocq: `Aczel.czf_ordinal`. -/
def CzfOrdinal (x : Ordinal.{u}) : Prop :=
  TransitiveSet x ∧ ∀ y, y ∈ x → TransitiveSet y

/-- Rocq: `Aczel.transitive_set_eq`. -/
theorem transitive_set_eq {x x' : Ordinal.{u}} (h : x ≐ x') (T : TransitiveSet x) :
    TransitiveSet x' := fun y hy v hv =>
  ext_in_eq_r h (T y (ext_in_eq_r (ext_eq_symm _ _ h) hy) v hv)

/-- Rocq: `Aczel.transitive_set_intro`. -/
theorem transitive_set_intro (x : Ordinal.{u})
    (h : ∀ (i : x.Carrier) (j : (x i).Carrier), x i j ∈ x) : TransitiveSet x :=
  fun _ ⟨i, hi⟩ _ hv =>
    let ⟨j, hj⟩ := ext_in_eq_r hi hv
    ext_in_eq_l (ext_eq_symm _ _ hj) (h i j)

/-- Rocq: `Aczel.czf_ordinal_eq`. -/
theorem czf_ordinal_eq {x x' : Ordinal.{u}} (h : x ≐ x') (hx : CzfOrdinal x) :
    CzfOrdinal x' :=
  ⟨transitive_set_eq h hx.1, fun y hy => hx.2 y (ext_in_eq_r (ext_eq_symm _ _ h) hy)⟩

/-- Rocq: `Aczel.czf_member`. -/
theorem czf_member {x y : Ordinal.{u}} (hx : CzfOrdinal x) (hy : y ∈ x) : CzfOrdinal y :=
  ⟨hx.2 y hy, fun w hw => hx.2 w (hx.1 y hy w hw)⟩

/-- Every node of the transitive closure is a hereditary member.
Rocq: `Aczel.tc_node_closed`. -/
theorem tc_node_closed (P : Ordinal.{u} → Prop) : ∀ x : Ordinal.{u},
    (∀ i : x.Carrier, P (x i)) → (∀ w v, P w → v ∈ w → P v) →
    ∀ q, P (ordTransitiveClosureOrd x q)
  | mk _ _, hch, _, .inl i => hch i
  | mk _ f, hch, hcl, .inr ⟨i, q⟩ =>
    tc_node_closed P (f i) (fun j => hcl _ _ (hch i) (ext_in_child (f i) j)) hcl q

/-- Rocq: `Aczel.tc_node_in`. -/
theorem tc_node_in (x : Ordinal.{u}) (T : TransitiveSet x) :
    ∀ q, ordTransitiveClosureOrd x q ∈ x :=
  tc_node_closed (fun w => w ∈ x) x (ext_in_child x) fun w v hw hv => T w hw v hv

/-- Rocq: `Aczel.tc_inj_eq`. -/
theorem tc_inj_eq : ∀ (y : Ordinal.{u}) (j : y.Carrier),
    ordTransitiveClosureOrd y (ordTransitiveClosureInj y j) = y j
  | mk _ _, _ => rfl

/-- Rocq: `Aczel.tc_collapse_eq`. -/
theorem tc_collapse_eq : ∀ (x : Ordinal.{u}) (i : ordTransitiveClosureType x)
    (j : (ordTransitiveClosureOrd x i).Carrier),
    ordTransitiveClosureOrd x (transitiveClosureCollapse x i j) = ordTransitiveClosureOrd x i j
  | mk _ f, .inl i, j => tc_inj_eq (f i) j
  | mk _ f, .inr ⟨i, q⟩, j => tc_collapse_eq (f i) q j

section mostowski

variable {A : Type u} {R : A → A → Prop}

/-- By definitional proof irrelevance. Rocq: `Aczel.wf_rank_ext_irrelevant`. -/
theorem wf_rank_ext_irrelevant (a : A) (h₁ h₂ : Acc R a) :
    wfRank R a h₁ ≐ wfRank R a h₂ :=
  ext_eq_refl _

/-- The collapse is the unique solution of its defining equation.
Rocq: `Aczel.mostowski_unique`. -/
theorem mostowski_unique (g : A → Ordinal.{u})
    (hg : ∀ a, g a ≐ (mk { b // R b a } fun b => g b.1)) :
    ∀ a (h : Acc R a), g a ≐ wfRank R a h := by
  intro a h
  induction h with
  | intro a _ ih =>
    rw [wfRank_unfold]
    exact ext_eq_trans _ _ _ (hg a)
      (ExtEq.intro (fun b => ⟨b, ih b.1 b.2⟩) (fun b => ⟨b, ih b.1 b.2⟩))

/-- On an extensional relation, the collapse is injective.
Rocq: `Aczel.mostowski_injective`. -/
theorem mostowski_injective (hext : ∀ a b, (∀ c, R c a ↔ R c b) → a = b) :
    ∀ a (ha : Acc R a) b (hb : Acc R b), wfRank R a ha ≐ wfRank R b hb → a = b := by
  intro a ha
  induction ha with
  | intro a _ ih =>
    intro b hb h
    rw [wfRank_unfold R a, wfRank_unfold R b] at h
    obtain ⟨h₁, h₂⟩ := ExtEq.elim h
    refine hext a b fun c => ⟨fun hc => ?_, fun hc => ?_⟩
    · obtain ⟨⟨d, hd⟩, hcd⟩ := h₁ ⟨c, hc⟩
      rw [ih c hc d _ hcd]; exact hd
    · obtain ⟨⟨d, hd⟩, hdc⟩ := h₂ ⟨c, hc⟩
      rw [← ih d hd c _ hdc]; exact hd

/-- Conversely, if the collapse is injective then the relation is extensional.
Rocq: `Aczel.mostowski_injective_extensional`. -/
theorem mostowski_injective_extensional
    (hinj : ∀ a (ha : Acc R a) b (hb : Acc R b),
      wfRank R a ha ≐ wfRank R b hb → a = b) :
    ∀ a b, Acc R a → Acc R b → (∀ c, R c a ↔ R c b) → a = b := by
  intro a b ha hb hab
  refine hinj a ha b hb ?_
  rw [wfRank_unfold R a, wfRank_unfold R b]
  refine ExtEq.intro (fun ⟨c, hc⟩ => ?_) (fun ⟨c, hc⟩ => ?_)
  · exact ⟨⟨c, (hab c).1 hc⟩, ext_eq_refl _⟩
  · exact ⟨⟨c, (hab c).2 hc⟩, ext_eq_refl _⟩

/-- On an extensional relation, membership between collapsed elements reflects the relation.
Rocq: `Aczel.mostowski_ext_in_iff`. -/
theorem mostowski_ext_in_iff (hext : ∀ a b, (∀ c, R c a ↔ R c b) → a = b)
    (a : A) (ha : Acc R a) (b : A) (hb : Acc R b) :
    wfRank R b hb ∈ wfRank R a ha ↔ R b a := by
  constructor
  · intro h
    rw [wfRank_unfold R a] at h
    obtain ⟨⟨c, hc⟩, hbc⟩ := h
    have hbc' : b = c := mostowski_injective hext b hb c (ha.inv hc) hbc
    rw [hbc']; exact hc
  · intro h
    rw [wfRank_unfold R a]
    exact ⟨⟨b, h⟩, ext_eq_refl _⟩

/-- Injectivity with a setoid equivalence `eqv` in place of Leibniz equality: `eqv` need only be
symmetric, `R` must respect it on the left, and `R` must be `eqv`-extensional.
Rocq: `Aczel.mostowski_injective_eqv`. -/
theorem mostowski_injective_eqv (eqv : A → A → Prop) (hsym : ∀ a b, eqv a b → eqv b a)
    (hleft : ∀ a b c, eqv a b → R a c → R b c)
    (hext : ∀ a b, (∀ c, R c a ↔ R c b) → eqv a b) :
    ∀ a (ha : Acc R a) b (hb : Acc R b),
      wfRank R a ha ≐ wfRank R b hb → eqv a b := by
  intro a ha
  induction ha with
  | intro a _ ih =>
    intro b hb h
    rw [wfRank_unfold R a, wfRank_unfold R b] at h
    obtain ⟨h₁, h₂⟩ := ExtEq.elim h
    refine hext a b fun c => ⟨fun hc => ?_, fun hc => ?_⟩
    · obtain ⟨⟨d, hd⟩, hcd⟩ := h₁ ⟨c, hc⟩
      exact hleft d c b (hsym c d (ih c hc d _ hcd)) hd
    · obtain ⟨⟨d, hd⟩, hdc⟩ := h₂ ⟨c, hc⟩
      exact hleft d c a (ih d hd c _ hdc) hd

/-- Rocq: `Aczel.mostowski_ext_in_iff_eqv`. -/
theorem mostowski_ext_in_iff_eqv (eqv : A → A → Prop) (hsym : ∀ a b, eqv a b → eqv b a)
    (hleft : ∀ a b c, eqv a b → R a c → R b c)
    (hext : ∀ a b, (∀ c, R c a ↔ R c b) → eqv a b)
    (a : A) (ha : Acc R a) (b : A) (hb : Acc R b) :
    wfRank R b hb ∈ wfRank R a ha ↔ R b a := by
  constructor
  · intro h
    rw [wfRank_unfold R a] at h
    obtain ⟨⟨c, hc⟩, hbc⟩ := h
    have hbc' : eqv b c := mostowski_injective_eqv eqv hsym hleft hext b hb c (ha.inv hc) hbc
    exact hleft c b a (hsym b c hbc') hc
  · intro h
    rw [wfRank_unfold R a]
    exact ⟨⟨b, h⟩, ext_eq_refl _⟩

/-- On a transitive relation, the collapse lands in transitive sets.
Rocq: `Aczel.mostowski_transitive`. -/
theorem mostowski_transitive (htrans : ∀ a b c, R a b → R b c → R a c) :
    ∀ a (h : Acc R a), TransitiveSet (wfRank R a h) := by
  intro a h
  rw [wfRank_unfold]
  refine transitive_set_intro _ fun ⟨b, hb⟩ => ?_
  show ∀ j : (wfRank R b (h.inv hb)).Carrier, wfRank R b (h.inv hb) j ∈ _
  rw [wfRank_unfold R b]
  exact fun ⟨c, hc⟩ => ⟨⟨c, htrans _ _ _ hc hb⟩, ext_eq_refl _⟩

/-- The image of the collapse is a transitive set.
Rocq: `Aczel.wf_order_type_transitive`. -/
theorem wf_order_type_transitive (hwf : WellFounded R) : TransitiveSet (wfOrderType R hwf) := by
  refine transitive_set_intro _ fun a => ?_
  show ∀ j : (wfRank R a (hwf.apply a)).Carrier, wfRank R a (hwf.apply a) j ∈ _
  rw [wfRank_unfold R a]
  exact fun ⟨b, _⟩ => ⟨b, ext_eq_refl _⟩

/-- Rocq: `Aczel.wf_order_type_czf_ordinal`. -/
theorem wf_order_type_czf_ordinal (hwf : WellFounded R) (htrans : ∀ a b c, R a b → R b c → R a c) :
    CzfOrdinal (wfOrderType R hwf) :=
  ⟨wf_order_type_transitive hwf, fun _ ⟨a, ha⟩ =>
    transitive_set_eq (ext_eq_symm _ _ ha) (mostowski_transitive htrans a _)⟩

end mostowski

/-! ## The collapse of the transitive closure is an embedding up to `≈`

The transitive closure type of `x` is a small type of nodes, and `ordR x` is the pullback of `<`
along `ordTransitiveClosureOrd x`. It is not extensional for Leibniz equality (distinct nodes can
have equivalent values), but it is extensional up to `≈` of the values, so the setoid versions of
the Mostowski lemmas apply. All of this is constructive. -/

section tc_collapse

variable (x : Ordinal.{u})

/-- Rocq: `Aczel.tc_eqv_sym`. -/
theorem tc_eqv_sym {a b : ordTransitiveClosureType x}
    (h : ordTransitiveClosureOrd x a ≈ ordTransitiveClosureOrd x b) :
    ordTransitiveClosureOrd x b ≈ ordTransitiveClosureOrd x a :=
  h.symm

/-- Rocq: `Aczel.tc_R_left`. -/
theorem tc_R_left {a b c : ordTransitiveClosureType x}
    (h : ordTransitiveClosureOrd x a ≈ ordTransitiveClosureOrd x b) (hr : ordR x a c) :
    ordR x b c :=
  lt_of_le_of_lt h.ge hr

/-- Every ordinal below a node is bounded by a node that is `ordR`-below it.
Rocq: `Aczel.tc_below_node`. -/
theorem tc_below_node (a : ordTransitiveClosureType x) (z : Ordinal.{u})
    (hz : z < ordTransitiveClosureOrd x a) :
    ∃ k, ordR x k a ∧ z ≤ ordTransitiveClosureOrd x k := by
  obtain ⟨q, hq⟩ := lt_elim hz
  obtain ⟨k, hk⟩ := ord_transitive_closure_transitive x a q
  refine ⟨k, ?_, le_trans hq hk.ge⟩
  exact lt_of_le_of_lt hk.le (index_lt (ordTransitiveClosureOrd x a) q)

/-- Rocq: `Aczel.tc_R_ext`. -/
theorem tc_R_ext (a b : ordTransitiveClosureType x)
    (h : ∀ c, ordR x c a ↔ ordR x c b) :
    ordTransitiveClosureOrd x a ≈ ordTransitiveClosureOrd x b := by
  refine equiv_of_forall_lt_iff fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · obtain ⟨k, hka, hzk⟩ := tc_below_node x a z hz
    exact lt_of_le_of_lt hzk ((h k).1 hka)
  · obtain ⟨k, hkb, hzk⟩ := tc_below_node x b z hz
    exact lt_of_le_of_lt hzk ((h k).2 hkb)

/-- The collapse identifies nodes only when their values are `≈`.
Rocq: `Aczel.tc_collapse_injective`. -/
theorem tc_collapse_injective :
    ∀ a (ha : Acc (ordR x) a) b (hb : Acc (ordR x) b),
      wfRank (ordR x) a ha ≐ wfRank (ordR x) b hb →
      ordTransitiveClosureOrd x a ≈ ordTransitiveClosureOrd x b :=
  mostowski_injective_eqv (R := ordR x)
    (fun a b => ordTransitiveClosureOrd x a ≈ ordTransitiveClosureOrd x b)
    (fun _ _ h => tc_eqv_sym x h) (fun _ _ _ h hr => tc_R_left x h hr)
    (fun a b h => tc_R_ext x a b h)

/-- Membership between collapsed nodes reflects `ordR`. Rocq: `Aczel.tc_collapse_in_iff`. -/
theorem tc_collapse_in_iff (a : ordTransitiveClosureType x) (ha : Acc (ordR x) a)
    (b : ordTransitiveClosureType x) (hb : Acc (ordR x) b) :
    wfRank (ordR x) b hb ∈ wfRank (ordR x) a ha ↔ ordR x b a :=
  mostowski_ext_in_iff_eqv (R := ordR x)
    (fun a b => ordTransitiveClosureOrd x a ≈ ordTransitiveClosureOrd x b)
    (fun _ _ h => tc_eqv_sym x h) (fun _ _ _ h hr => tc_R_left x h hr)
    (fun a b h => tc_R_ext x a b h) a ha b hb

end tc_collapse

/-! ## The child graph of a tree, with its root as the point

`ordR x` presents the tree `x` by the order `<` between the values of its subtrees. Aczel's
presentation of a set is instead an accessible pointed graph: a graph with a point from which
every node is reachable, where an edge means membership. For a tree `x` this is the graph of
positions in `x`, with an edge from a position to each of its immediate children, and the root
as the point.

The two presentations have almost the same nodes, the positions of `x` being the nodes of
`ordR x` together with the root. They differ in the relation. `ordR x` relates `a` to `b` when
`val a < val b`, and since `<` is the plump order this holds whenever `val a` is `≤` a child of
`val b`, so it contains grandchildren and is transitive. The child graph has only the child
edges.

* `≤` corresponds to simulation of the order presentation: `ord_R_simulates`.
* `≐` corresponds to bisimulation of the child graph, with the roots related:
  `ext_eq_pbisimilar`.

Bisimulation of the order presentation does not give `≐`, because it cannot distinguish trees
with the same transitive closure (`vn_collapse_bisimilar`, `ord_R_bisimilar_not_ext_eq`). The thin
`2` and the von Neumann `2` are the example: `two_vn_two_ord_R_bisimilar` but
`two_vn_two_not_pbisimilar`. -/

/-- Positions in a tree: the root, or a position inside one of the children.
Rocq: `Aczel.tree_pos`. -/
def TreePos : Ordinal.{u} → Type u
  | mk A f => PUnit.{u + 1} ⊕ Σ a : A, TreePos (f a)

/-- Rocq: `Aczel.tree_root`. -/
def treeRoot : (x : Ordinal.{u}) → TreePos x
  | mk _ _ => .inl PUnit.unit

/-- The subtree at a position. Rocq: `Aczel.tree_val`. -/
def treeVal : (x : Ordinal.{u}) → TreePos x → Ordinal.{u}
  | mk A f, .inl _ => mk A f
  | mk _ f, .inr ⟨a, p⟩ => treeVal (f a) p

/-- `TreeChild x q p`: `q` is an immediate child of `p`. Rocq: `Aczel.tree_child`. -/
def TreeChild : (x : Ordinal.{u}) → TreePos x → TreePos x → Prop
  | mk _ f, q, .inl _ => ∃ a, q = .inr ⟨a, treeRoot (f a)⟩
  | mk _ f, q, .inr ⟨a, p⟩ => ∃ q', q = .inr ⟨a, q'⟩ ∧ TreeChild (f a) q' p

/-- Rocq: `Aczel.tree_val_root`. -/
theorem tree_val_root : ∀ x : Ordinal.{u}, treeVal x (treeRoot x) = x
  | mk _ _ => rfl

/-- Rocq: `Aczel.tree_child_wf`. -/
theorem tree_child_wf : ∀ x : Ordinal.{u}, WellFounded (TreeChild x)
  | mk A f => by
    have shift : ∀ a q', Acc (TreeChild (f a)) q' → Acc (TreeChild (mk A f)) (.inr ⟨a, q'⟩) := by
      intro a q' hq
      induction hq with
      | intro q' _ ihq =>
        refine Acc.intro _ fun r hr => ?_
        obtain ⟨r', hr, hc⟩ := hr
        subst hr
        exact ihq r' hc
    refine ⟨fun p => ?_⟩
    match p with
    | .inl _ =>
      exact Acc.intro _ fun q hq => by
        obtain ⟨a, hq⟩ := hq
        subst hq
        exact shift a _ ((tree_child_wf (f a)).apply _)
    | .inr ⟨a, p'⟩ => exact shift a p' ((tree_child_wf (f a)).apply p')

/-- The collapse at a position inside child `a` agrees with the collapse in that child.
Rocq: `Aczel.tree_shift`. -/
theorem tree_shift {A : Type u} {f : A → Ordinal.{u}} (a : A) (p' : TreePos (f a)) :
    wfRank (TreeChild (mk A f)) (.inr ⟨a, p'⟩) ((tree_child_wf (mk A f)).apply _) ≐
      wfRank (TreeChild (f a)) p' ((tree_child_wf (f a)).apply p') := by
  induction p' using (tree_child_wf (f a)).induction with
  | _ p' ih =>
    rw [wfRank_unfold (TreeChild (mk A f)) (.inr ⟨a, p'⟩), wfRank_unfold (TreeChild (f a)) p']
    refine ExtEq.intro (fun ⟨q, hq⟩ => ?_) (fun ⟨q', hc⟩ => ?_)
    · obtain ⟨q', hq, hc⟩ := hq
      subst hq
      exact ⟨⟨q', hc⟩, ih q' hc⟩
    · exact ⟨⟨.inr ⟨a, q'⟩, q', rfl, hc⟩, ih q' hc⟩

/-- The collapse of the child graph at any position is the value there.
Rocq: `Aczel.tree_collapse`. -/
theorem tree_collapse : ∀ (x : Ordinal.{u}) (p : TreePos x),
    wfRank (TreeChild x) p ((tree_child_wf x).apply p) ≐ treeVal x p
  | mk A f, .inl _ => by
    have key : ∀ a, wfRank (TreeChild (mk A f)) (.inr ⟨a, treeRoot (f a)⟩)
        ((tree_child_wf (mk A f)).apply _) ≐ f a := by
      intro a
      have h := tree_collapse (f a) (treeRoot (f a))
      rw [tree_val_root] at h
      exact ext_eq_trans _ _ _ (tree_shift a (treeRoot (f a))) h
    rw [wfRank_unfold (TreeChild (mk A f)) (.inl PUnit.unit)]
    refine ExtEq.intro (fun ⟨q, hq⟩ => ?_) (fun a => ?_)
    · obtain ⟨a, hq⟩ := hq
      subst hq
      exact ⟨a, key a⟩
    · exact ⟨⟨.inr ⟨a, treeRoot (f a)⟩, a, rfl⟩, key a⟩
  | mk A f, .inr ⟨a, p'⟩ =>
    ext_eq_trans _ _ _ (tree_shift a p') (tree_collapse (f a) p')

/-- Rocq: `Aczel.tree_collapse_root`. -/
theorem tree_collapse_root (x : Ordinal.{u}) :
    wfRank (TreeChild x) (treeRoot x) ((tree_child_wf x).apply _) ≐ x := by
  have h := tree_collapse x (treeRoot x)
  rw [tree_val_root] at h
  exact h

/-- Pointed bisimilarity: a bisimulation that relates the two points.
Rocq: `Aczel.pbisimilar`. -/
def PBisimilar {A B : Type u} (R : A → A → Prop) (S : B → B → Prop) (a₀ : A) (b₀ : B) : Prop :=
  ∃ F, Bisimulation R S F ∧ F a₀ b₀

/-- Rocq: `Aczel.pbisimilar_collapse`. -/
theorem pbisimilar_collapse {A B : Type u} {R : A → A → Prop} {S : B → B → Prop} {a₀ : A}
    {b₀ : B} (h : PBisimilar R S a₀ b₀) (ha : Acc R a₀) (hb : Acc S b₀) :
    wfRank R a₀ ha ≐ wfRank S b₀ hb := by
  obtain ⟨F, hF, hab⟩ := h
  exact bisimulation_collapse hF a₀ ha b₀ hb hab

/-- Rocq: `Aczel.collapse_pbisimilar`. -/
theorem collapse_pbisimilar {A B : Type u} {R : A → A → Prop} {S : B → B → Prop} {a₀ : A}
    {b₀ : B} (ha : Acc R a₀) (hb : Acc S b₀) (h : wfRank R a₀ ha ≐ wfRank S b₀ hb) :
    PBisimilar R S a₀ b₀ :=
  ⟨fun a b => ∃ (ha : Acc R a) (hb : Acc S b), wfRank R a ha ≐ wfRank S b hb,
    collapse_bisimulation R S, ha, hb, h⟩

/-- The pointed counterpart of `wf_order_type_bisimilar`. Rocq: `Aczel.wf_rank_pbisimilar`. -/
theorem wf_rank_pbisimilar {A B : Type u} {R : A → A → Prop} {S : B → B → Prop}
    (HR : WellFounded R) (HS : WellFounded S) (a₀ : A) (b₀ : B) :
    (wfRank R a₀ (HR.apply a₀)) ≐ (wfRank S b₀ (HS.apply b₀)) ↔ PBisimilar R S a₀ b₀ :=
  ⟨fun h => collapse_pbisimilar (HR.apply a₀) (HS.apply b₀) h,
   fun h => pbisimilar_collapse h (HR.apply a₀) (HS.apply b₀)⟩

/-- Extensional equality of trees is bisimilarity of their child graphs, with the roots as
points. Rocq: `Aczel.ext_eq_pbisimilar`. -/
theorem ext_eq_pbisimilar (x y : Ordinal.{u}) :
    x ≐ y ↔ PBisimilar (TreeChild x) (TreeChild y) (treeRoot x) (treeRoot y) := by
  constructor
  · intro h
    refine collapse_pbisimilar ((tree_child_wf x).apply _) ((tree_child_wf y).apply _) ?_
    exact ext_eq_trans _ _ _ (tree_collapse_root x)
      (ext_eq_trans _ _ _ h (ext_eq_symm _ _ (tree_collapse_root y)))
  · intro h
    exact ext_eq_trans _ _ _ (ext_eq_symm _ _ (tree_collapse_root x))
      (ext_eq_trans _ _ _ (pbisimilar_collapse h ((tree_child_wf x).apply _)
        ((tree_child_wf y).apply _)) (tree_collapse_root y))

/-- The thin and the von Neumann `2` have bisimilar `ordR` relations
(`two_vn_two_ord_R_bisimilar`) but their child graphs are not pointed bisimilar.
Rocq: `Aczel.two_vn_two_not_pbisimilar`. -/
theorem two_vn_two_not_pbisimilar :
    ¬ PBisimilar (TreeChild (2 : Ordinal.{u})) (TreeChild vnTwo.{u}) (treeRoot 2) (treeRoot vnTwo) :=
  fun h => two_not_ext_eq_vn_two ((ext_eq_pbisimilar 2 vnTwo).2 h)

/-- `vnCollapse x` is a von Neumann ordinal, constructively.
Rocq: `Aczel.vn_collapse_czf_ordinal`. -/
theorem vn_collapse_czf_ordinal (x : Ordinal.{u}) : CzfOrdinal (vnCollapse x) :=
  wf_order_type_czf_ordinal _ fun _ _ _ hab hbc => lt_trans hab hbc

/-- The inner induction of `czf_trichotomy`, on `t`, for fixed `s`. -/
theorem czf_trichotomy_aux (em : ExcludedMiddle) (s : Ordinal.{u})
    (IHs : ∀ i : s.Carrier, ∀ t, CzfOrdinal (s i) → CzfOrdinal t →
      s i ∈ t ∨ s i ≐ t ∨ t ∈ s i) :
    ∀ t : Ordinal.{u}, CzfOrdinal s → CzfOrdinal t → s ∈ t ∨ s ≐ t ∨ t ∈ s
  | mk B g, hs, ht => by
    rcases em (s ∈ mk B g) with h₁ | n₁
    · exact .inl h₁
    rcases em (mk B g ∈ s) with h₂ | n₂
    · exact .inr (.inr h₂)
    refine .inr (.inl (ext_eq_intro _ _ (fun i => ?_) (fun b => ?_)))
    · rcases IHs i (mk B g) (czf_member hs (ext_in_child s i)) ht with h | h | h
      · exact h
      · exact absurd ⟨i, ext_eq_symm _ _ h⟩ n₂
      · exact absurd (hs.1 _ (ext_in_child s i) _ h) n₂
    · rcases czf_trichotomy_aux em s IHs (g b) hs
          (czf_member ht (ext_in_child (mk B g) b)) with h | h | h
      · exact absurd (ht.1 _ (ext_in_child (mk B g) b) _ h) n₁
      · exact absurd ⟨b, h⟩ n₁
      · obtain ⟨i, hi⟩ := h
        exact ⟨i, ext_eq_symm _ _ hi⟩

/-- Classically, membership is trichotomous on von Neumann ordinals.
Rocq: `Aczel.czf_trichotomy`. -/
theorem czf_trichotomy (em : ExcludedMiddle) : ∀ s t : Ordinal.{u},
    CzfOrdinal s → CzfOrdinal t → s ∈ t ∨ s ≐ t ∨ t ∈ s
  | mk _ f, t => czf_trichotomy_aux em (mk _ f) (fun i => czf_trichotomy em (f i)) t

/-- Rocq: `Aczel.czf_lt_in`. -/
theorem czf_lt_in (em : ExcludedMiddle) {s t : Ordinal.{u}} (hs : CzfOrdinal s)
    (ht : CzfOrdinal t) (hlt : s < t) : s ∈ t :=
  match czf_trichotomy em s t hs ht with
  | .inl h => h
  | .inr (.inl h) => absurd (lt_of_lt_of_le hlt (ext_eq_ord_eq _ _ h).ge) (lt_irrefl _)
  | .inr (.inr h) => absurd (lt_trans hlt (ext_in_lt h)) (lt_irrefl _)

/-- Classically, every von Neumann ordinal is its own collapse.
Rocq: `Aczel.vn_collapse_czf_fixed`. -/
theorem vn_collapse_czf_fixed (em : ExcludedMiddle) (z : Ordinal.{u}) (hz : CzfOrdinal z) :
    vnCollapse z ≐ z := by
  have hnode : ∀ a, CzfOrdinal (ordTransitiveClosureOrd z a) := fun a =>
    czf_member hz (tc_node_in z hz.1 a)
  have hpi : ∀ a (h : Acc (ordR z) a),
      ordTransitiveClosureOrd z a ≐ wfRank (ordR z) a h := by
    refine mostowski_unique _ fun a => ext_eq_intro _ _ (fun j => ?_) (fun ⟨b, hb⟩ => ?_)
    · have hr : ordR z (transitiveClosureCollapse z a j) a := by
        show ordTransitiveClosureOrd z _ < _
        rw [tc_collapse_eq]; exact index_lt _ j
      refine ⟨⟨transitiveClosureCollapse z a j, hr⟩, ?_⟩
      show _ ≐ ordTransitiveClosureOrd z (transitiveClosureCollapse z a j)
      rw [tc_collapse_eq]; exact ext_eq_refl _
    · obtain ⟨j, hj⟩ := czf_lt_in em (hnode b) (hnode a) hb
      exact ⟨j, ext_eq_symm _ _ hj⟩
  show mk _ ((fun w => wfRank (ordR z) w (((ord_R_well_founded z)).apply w))) ≐ z
  refine ext_eq_intro _ _ (fun a => ?_) (fun i => ?_)
  · obtain ⟨i, hi⟩ := tc_node_in z hz.1 a
    exact ⟨i, ext_eq_trans _ _ _ (ext_eq_symm _ _ (hpi a _)) hi⟩
  · refine ⟨ordTransitiveClosureInj z i, ?_⟩
    have h := hpi (ordTransitiveClosureInj z i) ((ord_R_well_founded z).apply _)
    rw [tc_inj_eq] at h
    exact ext_eq_symm _ _ h

/-- Classically, `vnCollapse` identifies trees up to `≈` with von Neumann
ordinals up to extensional equality.
Rocq: `Aczel.vn_collapse_quotient_classical`. -/
theorem vn_collapse_quotient_classical (em : ExcludedMiddle) :
    (∀ x y : Ordinal.{u}, x ≈ y ↔ vnCollapse x ≐ vnCollapse y) ∧
    (∀ z : Ordinal.{u}, CzfOrdinal z ↔ ∃ x, z ≐ vnCollapse x) :=
  ⟨fun _ _ => ⟨vn_collapse_ext_classical em, vn_collapse_ext_reflects⟩,
    fun z => ⟨fun hz => ⟨z, ext_eq_symm _ _ (vn_collapse_czf_fixed em z hz)⟩,
      fun ⟨x, hx⟩ => czf_ordinal_eq (ext_eq_symm _ _ hx) (vn_collapse_czf_ordinal x)⟩⟩

/-! The witness of `vn_collapse_czf_fixed_EM`: the von Neumann ordinals `0`,
`1`, `2`, the truth-value set `{0 | P}`, and `{0, 1, 2, {0 | P}}`. These are
the `pose`s of the Rocq proof. -/

private def vn0 : Ordinal.{u} := mk PEmpty.{u + 1} fun e => nomatch e
private def vn1 : Ordinal.{u} := mk PUnit.{u + 1} fun _ => vn0
private def vn2 : Ordinal.{u} := mk (ULift.{u} Bool) fun b => cond b.down vn1 vn0
private def vnP (P : Prop) : Ordinal.{u} := mk (ULift.{u} (PLift P)) fun _ => vn0
private def vnZ (P : Prop) : Ordinal.{u} :=
  mk (ULift.{u} (Option (Option Bool))) fun o =>
    match o.down with
    | none => vn0
    | some none => vn1
    | some (some true) => vn2
    | some (some false) => vnP P

private theorem vnZ_czf (P : Prop) : CzfOrdinal (vnZ.{u} P) := by
  refine ⟨transitive_set_intro _ fun ⟨o⟩ j => ?_, fun y ⟨⟨o⟩, hi⟩ => ?_⟩
  · match o, j with
    | none, j => exact nomatch j
    | some none, _ => exact ⟨⟨none⟩, ext_eq_refl _⟩
    | some (some true), ⟨true⟩ => exact ⟨⟨some none⟩, ext_eq_refl _⟩
    | some (some true), ⟨false⟩ => exact ⟨⟨none⟩, ext_eq_refl _⟩
    | some (some false), _ => exact ⟨⟨none⟩, ext_eq_refl _⟩
  · refine transitive_set_eq (ext_eq_symm _ _ hi) (transitive_set_intro _ fun j k => ?_)
    match o, j, k with
    | none, j, _ => exact nomatch j
    | some none, _, k => exact nomatch k
    | some (some true), ⟨true⟩, _ => exact ⟨⟨false⟩, ext_eq_refl _⟩
    | some (some true), ⟨false⟩, k => exact nomatch k
    | some (some false), _, k => exact nomatch k

/-- That every von Neumann ordinal is its own collapse implies the excluded
middle: `{0, 1, 2, {0 | P}}` is a von Neumann ordinal, and in its collapse the
image of `{0 | P}` is a member of the image of `2`.
Rocq: `Aczel.vn_collapse_czf_fixed_EM`. -/
theorem vn_collapse_czf_fixed_EM
    (H : ∀ z : Ordinal.{u}, CzfOrdinal z → vnCollapse z ≐ z) : ExcludedMiddle := by
  intro P
  have hv01 : vn0.{u} < vn1.{u} := lt_intro (show vn1.Carrier from PUnit.unit) (le_refl _)
  have hv12 : vn1.{u} < vn2.{u} := lt_intro (show vn2.Carrier from ⟨true⟩) (le_refl _)
  have haP1 : vnP.{u} P ≤ vn1 := le_intro fun _ => hv01
  let n2 : ordTransitiveClosureType (vnZ.{u} P) := .inl ⟨some (some true)⟩
  let na : ordTransitiveClosureType (vnZ.{u} P) := .inl ⟨some (some false)⟩
  have hrel : ordR (vnZ P) na n2 := lt_of_le_of_lt haP1 hv12
  have hz : mk _ ((fun w => wfRank (ordR (vnZ P)) w (((ord_R_well_founded (vnZ P))).apply w))) ≐ vnZ P :=
    H (vnZ P) (vnZ_czf P)
  obtain ⟨⟨m⟩, hm⟩ := (ExtEq.elim hz).1 n2
  have hn2 : (wfRank (ordR (vnZ P)) n2 (((ord_R_well_founded (vnZ P))).apply n2)) ≈ vn2 :=
    ord_R_elt_eq (vnZ P) n2
  have hm2 : (wfRank (ordR (vnZ P)) n2 (((ord_R_well_founded (vnZ P))).apply n2)) ≐ vn2 := by
    match m, hm with
    | some (some true), hm => exact hm
    | none, hm =>
      exact absurd (lt_of_le_of_lt (le_trans hn2.ge (ext_eq_ord_eq _ _ hm).le)
        (lt_trans hv01 hv12)) (lt_irrefl _)
    | some none, hm =>
      exact absurd (lt_of_le_of_lt (le_trans hn2.ge (ext_eq_ord_eq _ _ hm).le) hv12) (lt_irrefl _)
    | some (some false), hm =>
      exact absurd (lt_of_le_of_lt (le_trans hn2.ge (ext_eq_ord_eq _ _ hm).le)
        (lt_of_le_of_lt haP1 hv12)) (lt_irrefl _)
  have ha : (wfRank (ordR (vnZ P)) na (((ord_R_well_founded (vnZ P))).apply na)) ≈ vnP P :=
    ord_R_elt_eq (vnZ P) na
  revert hm2
  show wfRank (ordR (vnZ P)) n2 ((ord_R_well_founded (vnZ P)).apply n2) ≐ vn2 → _
  rw [wfRank_unfold]
  intro hm2
  obtain ⟨⟨b⟩, hb⟩ := (ExtEq.elim hm2).1 ⟨na, hrel⟩
  have hb' : vnP P ≈ cond b vn1 vn0 := equiv_trans (equiv_symm ha) (ext_eq_ord_eq _ _ hb)
  cases b with
  | true =>
    obtain ⟨⟨⟨p⟩⟩, _⟩ := lt_elim (lt_of_lt_of_le hv01 hb'.ge)
    exact .inl p
  | false =>
    exact .inr fun p => lt_irrefl vn0
      (lt_of_lt_of_le (lt_intro (show (vnP P).Carrier from ⟨⟨p⟩⟩) (le_refl _)) hb'.le)

end Ordinal

end ConstructiveOrdinals
