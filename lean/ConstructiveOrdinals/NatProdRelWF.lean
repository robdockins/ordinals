import ConstructiveOrdinals.Prelude.Relations

/-!
# The cone-deletion game on two well-founded relations

Port of `Ordinal/NatProdRelWF.v`.

Given well-founded relations `R` on `A` and `S` on `B`, we define the game
relation `GStep` and its restriction `GStepP` to positions reachable from the
root, and prove both well-founded. Like the Rocq file, this module imports
nothing from the ordinal development: the definitions and the
well-foundedness proof use only `R` and `S`. `NatProdRel.lean` computes the
order type, which is the natural product.

A side of a rectangle is a list `[a₁, …, aₙ]` of upper bounds, read as "below
each `aᵢ`". A move picks a predecessor of each bound and one arbitrary further
element; the cone above the chosen point is deleted by appending its lists to
the sides, which only adds constraints.

## Proof outline

- `Slt`: `l' ≺ l` when `l'` contains the landing point of a move from `l`. It
  is well-founded (`slt_wf`): if `a ∈ l` and `l' ≺ l` then `l'` contains an
  `R`-predecessor of `a`, so induction on `Acc R a` suffices.
- `Incl l l'` (more constraints in `l'`) is the non-strict order; moves project
  along it (`smv_project`), so `≺` absorbs it on both sides.
- `RLt`: one side strictly smaller, the other no larger. Well-founded by
  nested induction (`rlt_wf`).
- `RSplit`: replace one rectangle by two `RLt`-smaller ones, in place.
  Well-founded without any multiset machinery (`rsplit_wf`), because a step on
  `D₁ ++ D₂` is a step on one side.
- `gstep_sim`: `Acc GStep` is inherited by dominated regions.
- `gstep_wf`: a move from `D` is dominated by the `RSplit`-smaller region that
  splits only the rectangle containing the point.

Rocq's `rcut` is a `flat_map`; here it is the equivalent structural recursion,
as with `NaturalProduct.cut`. Rocq's inductive `rsplit` is an existential
here, which is easier to invert. List inclusion is the axiom-free `Incl`.
-/

namespace ConstructiveOrdinals

namespace NatProdRel

universe u

/-! ## Lists -/

section lists

variable {α : Type u}

/-- List inclusion (Rocq's standard `incl`). -/
def Incl (l l' : List α) : Prop := ∀ a, a ∈ l → a ∈ l'

theorem incl_refl (l : List α) : Incl l l := fun _ h => h

theorem incl_tran {l l' l'' : List α} (h₁ : Incl l l') (h₂ : Incl l' l'') : Incl l l'' :=
  fun a h => h₂ a (h₁ a h)

theorem incl_append_left (l m : List α) : Incl l (l ++ m) :=
  fun _ h => List.mem_append_left m h

theorem incl_append_right (l m : List α) : Incl m (l ++ m) :=
  fun _ h => List.mem_append_right l h

theorem mem_append_cases {a : α} : ∀ {xs ys : List α}, a ∈ xs ++ ys → a ∈ xs ∨ a ∈ ys
  | [], _, h => .inr h
  | _ :: _, _, .head _ => .inl (.head _)
  | _ :: _, _, .tail _ h => (mem_append_cases h).elim (fun h => .inl (.tail _ h)) .inr

theorem incl_app_app {l l' m m' : List α} (h₁ : Incl l l') (h₂ : Incl m m') :
    Incl (l ++ m) (l' ++ m') := fun a h =>
  (mem_append_cases h).elim (fun h => List.mem_append_left _ (h₁ a h))
    (fun h => List.mem_append_right _ (h₂ a h))

/-- Where a distinguished element sits in a split list. -/
theorem app_cons_eq_app {r : α} {L₂ D₂ : List α} : ∀ (D₁ L₁ : List α),
    L₁ ++ r :: L₂ = D₁ ++ D₂ →
      (∃ L, D₁ = L₁ ++ r :: L ∧ L₂ = L ++ D₂) ∨ (∃ L, L₁ = D₁ ++ L ∧ D₂ = L ++ r :: L₂)
  | [], L₁, h => .inr ⟨L₁, rfl, h.symm⟩
  | x :: D₁, [], h => by
    injection h with h₁ h₂
    subst h₁; subst h₂
    exact .inl ⟨D₁, rfl, rfl⟩
  | x :: D₁, y :: L₁, h => by
    injection h with h₁ h₂
    subst h₁
    rcases app_cons_eq_app D₁ L₁ h₂ with ⟨L, h₃, h₄⟩ | ⟨L, h₃, h₄⟩
    · exact .inl ⟨L, by rw [h₃]; rfl, h₄⟩
    · exact .inr ⟨L, by rw [h₃]; rfl, h₄⟩

end lists

/-- Rocq: `NatProdRelWF.rregion`. -/
abbrev RRegion (A B : Type u) := List (List A × List B)

/-! ## Sides -/

/-- Moves on a side: a predecessor for each bound, and an arbitrary element
for the final top. Rocq: `NatProdRelWF.smv`. -/
def Smv {X : Type u} (Rx : X → X → Prop) : List X → Type u
  | [] => X
  | a :: l => { c // Rx c a } × Smv Rx l

/-- The point a side move lands on. Rocq: `NatProdRelWF.spt`. -/
def spt {X : Type u} (Rx : X → X → Prop) : (l : List X) → Smv Rx l → List X
  | [], u => [u]
  | _ :: l, cm => cm.1.1 :: spt Rx l cm.2

section sides

variable {X : Type u} (Rx : X → X → Prop)

/-- `Slt l' l`: `l'` is at least as constrained as some move from `l`.
Rocq: `NatProdRelWF.slt`. -/
def Slt (l' l : List X) : Prop := ∃ i : Smv Rx l, Incl (spt Rx l i) l'

/-- Rocq: `NatProdRelWF.spt_pred`. -/
theorem spt_pred : ∀ (l : List X) (i : Smv Rx l) (a : X), a ∈ l →
    ∃ c, Rx c a ∧ c ∈ spt Rx l i
  | [], _, _, h => nomatch h
  | _ :: l, i, a, h => by
    cases h with
    | head => exact ⟨i.1.1, i.1.2, .head _⟩
    | tail _ h' =>
      obtain ⟨c, hc, hin⟩ := spt_pred l i.2 a h'
      exact ⟨c, hc, .tail _ hin⟩

/-- Rocq: `NatProdRelWF.spt_nonempty`. -/
theorem spt_nonempty : ∀ (l : List X) (i : Smv Rx l), ∃ u, u ∈ spt Rx l i
  | [], i => ⟨i, .head _⟩
  | _ :: _, i => ⟨i.1.1, .head _⟩

/-- A move from a more constrained side projects to a move from a less
constrained one, landing on fewer constraints.
Rocq: `NatProdRelWF.smv_project`. -/
theorem smv_project : ∀ (l : List X) {l' : List X} (i : Smv Rx l'), Incl l l' →
    ∃ j : Smv Rx l, Incl (spt Rx l j) (spt Rx l' i)
  | [], l', i, _ => by
    obtain ⟨u, hu⟩ := spt_nonempty Rx l' i
    refine ⟨u, fun x hx => ?_⟩
    change x ∈ [u] at hx
    cases hx with
    | head => exact hu
    | tail _ h => exact nomatch h
  | a :: l, l', i, hl => by
    obtain ⟨c, hc, hin⟩ := spt_pred Rx l' i a (hl a (.head _))
    obtain ⟨j, hj⟩ := smv_project l i (fun x hx => hl x (.tail _ hx))
    refine ⟨(⟨c, hc⟩, j), fun x hx => ?_⟩
    change x ∈ c :: spt Rx l j at hx
    cases hx with
    | head => exact hin
    | tail _ h => exact hj x h

/-- Rocq: `NatProdRelWF.slt_incl_l`. -/
theorem slt_incl_l {l'' l' l : List X} (h : Incl l' l'') (h' : Slt Rx l' l) : Slt Rx l'' l :=
  let ⟨i, hi⟩ := h'
  ⟨i, incl_tran hi h⟩

/-- Rocq: `NatProdRelWF.slt_incl_r`. -/
theorem slt_incl_r {l' l₀ l : List X} (h : Incl l l₀) (h' : Slt Rx l' l₀) : Slt Rx l' l :=
  let ⟨i, hi⟩ := h'
  let ⟨j, hj⟩ := smv_project Rx l i h
  ⟨j, incl_tran hj hi⟩

/-- Rocq: `NatProdRelWF.slt_Acc_from`. -/
theorem slt_Acc_from (a : X) (ha : Acc Rx a) : ∀ l, a ∈ l → Acc (Slt Rx) l := by
  induction ha with
  | intro a _ ih =>
    intro l hl
    refine Acc.intro l fun l' h => ?_
    obtain ⟨i, hi⟩ := h
    obtain ⟨c, hc, hin⟩ := spt_pred Rx l i a hl
    exact ih c hc l' (hi c hin)

/-- Rocq: `NatProdRelWF.slt_wf`. -/
theorem slt_wf (hx : WellFounded Rx) : WellFounded (Slt Rx) :=
  ⟨fun l => match l with
    | [] => Acc.intro [] fun l' h =>
      let ⟨u, hu⟩ := h
      slt_Acc_from Rx u (hx.apply u) l' (hu u (.head _))
    | a :: l => slt_Acc_from Rx a (hx.apply a) (a :: l) (.head _)⟩

end sides

/-! ## The game -/

section game

variable {A B : Type u}

/-- Rocq: `NatProdRelWF.rmv`. -/
def RMv (R : A → A → Prop) (S : B → B → Prop) : RRegion A B → Type u
  | [] => PEmpty
  | r :: D => (Smv R r.1 × Smv S r.2) ⊕ RMv R S D

/-- Rocq: `NatProdRelWF.rmvpt`. -/
def rmvpt (R : A → A → Prop) (S : B → B → Prop) :
    (D : RRegion A B) → RMv R S D → List A × List B
  | [], m => PEmpty.elim m
  | r :: _, .inl ij => (spt R r.1 ij.1, spt S r.2 ij.2)
  | _ :: D, .inr m => rmvpt R S D m

/-- Delete the cone above a point; each rectangle splits in two.
Rocq: `NatProdRelWF.rcut`. -/
def rcut (p : List A × List B) : RRegion A B → RRegion A B
  | [] => []
  | r :: D => (r.1 ++ p.1, r.2) :: (r.1, r.2 ++ p.2) :: rcut p D

/-- The game relation: one move. Rocq: `NatProdRelWF.gstep`. -/
def GStep (R : A → A → Prop) (S : B → B → Prop) (D' D : RRegion A B) : Prop :=
  ∃ m : RMv R S D, D' = rcut (rmvpt R S D m) D

/-- Rocq: `NatProdRelWF.groot`. -/
def groot : RRegion A B := [([], [])]

/-- Positions reached by at least one move from the root.
Rocq: `NatProdRelWF.posn`. -/
def Posn (R : A → A → Prop) (S : B → B → Prop) (D : RRegion A B) : Prop :=
  ClosTrans (GStep R S) D groot

/-- Rocq: `NatProdRelWF.gstepP`. -/
def GStepP (R : A → A → Prop) (S : B → B → Prop) (x y : { D // Posn R S D }) : Prop :=
  GStep R S x.1 y.1

variable (R : A → A → Prop) (S : B → B → Prop)

/-! ### Moves and rectangles -/

/-- Rocq: `NatProdRelWF.rmv_elim`. -/
theorem rmv_elim : ∀ (D : RRegion A B) (m : RMv R S D),
    ∃ (L₁ L₂ : RRegion A B) (l : List A) (k : List B) (i : Smv R l) (j : Smv S k),
      D = L₁ ++ (l, k) :: L₂ ∧ rmvpt R S D m = (spt R l i, spt S k j)
  | [], m => nomatch m
  | r :: D, .inl ij => ⟨[], D, r.1, r.2, ij.1, ij.2, rfl, rfl⟩
  | r :: D, .inr m => by
    obtain ⟨L₁, L₂, l, k, i, j, hD, hp⟩ := rmv_elim D m
    exact ⟨r :: L₁, L₂, l, k, i, j, by rw [hD]; rfl, hp⟩

/-- Rocq: `NatProdRelWF.rmv_intro`. -/
theorem rmv_intro : ∀ (D : RRegion A B) {r : List A × List B}, r ∈ D →
    ∀ (i : Smv R r.1) (j : Smv S r.2), ∃ m : RMv R S D, rmvpt R S D m = (spt R r.1 i, spt S r.2 j)
  | _ :: _, _, .head _, i, j => ⟨.inl (i, j), rfl⟩
  | _ :: D, _, .tail _ h, i, j =>
    let ⟨m, hm⟩ := rmv_intro D h i j
    ⟨.inr m, hm⟩

/-! ### Rectangle orders -/

/-- `RDom r' r`: `r'` is contained in `r`. Rocq: `NatProdRelWF.rdom`. -/
def RDom (r' r : List A × List B) : Prop := Incl r.1 r'.1 ∧ Incl r.2 r'.2

/-- Rocq: `NatProdRelWF.rlt`. -/
def RLt (r' r : List A × List B) : Prop :=
  (Slt R r'.1 r.1 ∧ Incl r.2 r'.2) ∨ (Incl r.1 r'.1 ∧ Slt S r'.2 r.2)

/-- Rocq: `NatProdRelWF.rlt_Acc`. -/
theorem rlt_Acc (l : List A) (hl : Acc (Slt R) l) : ∀ (m : List B), Acc (Slt S) m →
    ∀ r, RDom r (l, m) → Acc (RLt R S) r := by
  induction hl with
  | intro l _ ihl =>
    intro m hm
    induction hm with
    | intro m hm' ihm =>
      intro r hr
      obtain ⟨h₁, h₂⟩ := hr
      refine Acc.intro _ fun r' h => ?_
      rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ihl r'.1 (slt_incl_r R h₁ ha) m (Acc.intro m hm') r'
          ⟨incl_refl _, incl_tran h₂ hb⟩
      · exact ihm r'.2 (slt_incl_r S h₂ hb) r' ⟨incl_tran h₁ ha, incl_refl _⟩

/-- Rocq: `NatProdRelWF.rlt_wf`. -/
theorem rlt_wf (hR : WellFounded R) (hS : WellFounded S) : WellFounded (RLt R S) :=
  ⟨fun r => rlt_Acc R S r.1 ((slt_wf R hR).apply _) r.2 ((slt_wf S hS).apply _) r
    ⟨incl_refl _, incl_refl _⟩⟩

/-! ### Splitting one rectangle -/

/-- Replace one rectangle by two `RLt`-smaller ones, in place.
Rocq: `NatProdRelWF.rsplit`. -/
def RSplit (E D : RRegion A B) : Prop :=
  ∃ (L₁ L₂ : RRegion A B) (r r₁ r₂ : List A × List B), RLt R S r₁ r ∧ RLt R S r₂ r ∧
    E = L₁ ++ r₁ :: r₂ :: L₂ ∧ D = L₁ ++ r :: L₂

/-- Rocq: `NatProdRelWF.rsplit_app_inv`. -/
theorem rsplit_app_inv (E D₁ D₂ : RRegion A B) (h : RSplit R S E (D₁ ++ D₂)) :
    (∃ E₁, RSplit R S E₁ D₁ ∧ E = E₁ ++ D₂) ∨ (∃ E₂, RSplit R S E₂ D₂ ∧ E = D₁ ++ E₂) := by
  obtain ⟨L₁, L₂, r, r₁, r₂, h₁, h₂, hE, hD⟩ := h
  subst hE
  rcases app_cons_eq_app D₁ L₁ hD.symm with ⟨L, h₃, h₄⟩ | ⟨L, h₃, h₄⟩
  · subst h₃; subst h₄
    exact .inl ⟨L₁ ++ r₁ :: r₂ :: L, ⟨L₁, L, r, r₁, r₂, h₁, h₂, rfl, rfl⟩,
      (List.append_assoc L₁ (r₁ :: r₂ :: L) D₂).symm⟩
  · subst h₃; subst h₄
    exact .inr ⟨L ++ r₁ :: r₂ :: L₂, ⟨L, L₂, r, r₁, r₂, h₁, h₂, rfl, rfl⟩,
      List.append_assoc D₁ L (r₁ :: r₂ :: L₂)⟩

/-- Rocq: `NatProdRelWF.rsplit_app`. -/
theorem rsplit_app (D₁ : RRegion A B) (h₁ : Acc (RSplit R S) D₁) :
    ∀ D₂, Acc (RSplit R S) D₂ → Acc (RSplit R S) (D₁ ++ D₂) := by
  induction h₁ with
  | intro D₁ _ ih₁ =>
    intro D₂ h₂
    induction h₂ with
    | intro D₂ h₂' ih₂ =>
      refine Acc.intro _ fun E hE => ?_
      rcases rsplit_app_inv R S E D₁ D₂ hE with ⟨E₁, hE₁, h⟩ | ⟨E₂, hE₂, h⟩
      · subst h; exact ih₁ E₁ hE₁ D₂ (Acc.intro D₂ h₂')
      · subst h; exact ih₂ E₂ hE₂

/-- Rocq: `NatProdRelWF.rsplit_single`. -/
theorem rsplit_single (r : List A × List B) (h : Acc (RLt R S) r) : Acc (RSplit R S) [r] := by
  induction h with
  | intro r _ ih =>
    refine Acc.intro _ fun E hE => ?_
    obtain ⟨L₁, L₂, r₀, r₁, r₂, h₁, h₂, hE, hD⟩ := hE
    cases L₁ with
    | nil =>
      injection hD with h₃ h₄
      subst h₃; subst h₄; subst hE
      exact rsplit_app R S [r₁] (ih r₁ h₁) [r₂] (ih r₂ h₂)
    | cons x L₁ =>
      injection hD with _ h₄
      cases L₁ <;> cases h₄

/-- Rocq: `NatProdRelWF.rsplit_wf`. -/
theorem rsplit_wf (hR : WellFounded R) (hS : WellFounded S) : WellFounded (RSplit R S) := by
  refine ⟨fun D => ?_⟩
  induction D with
  | nil =>
    refine Acc.intro _ fun E hE => ?_
    obtain ⟨L₁, L₂, r₀, r₁, r₂, _, _, _, hD⟩ := hE
    cases L₁ <;> cases hD
  | cons r D ih => exact rsplit_app R S [r] (rsplit_single R S r ((rlt_wf R S hR hS).apply r)) D ih

/-! ### Domination and simulation -/

/-- Rocq: `NatProdRelWF.gdom`. -/
def GDom (E D : RRegion A B) : Prop := ∀ e, e ∈ E → ∃ d, d ∈ D ∧ RDom e d

/-- The rectangles of `rcut p D`. -/
theorem mem_rcut {p : List A × List B} :
    ∀ {D : RRegion A B} {e}, e ∈ rcut p D →
      ∃ e₀, e₀ ∈ D ∧ (e = (e₀.1 ++ p.1, e₀.2) ∨ e = (e₀.1, e₀.2 ++ p.2))
  | e₀ :: _, _, .head _ => ⟨e₀, .head _, .inl rfl⟩
  | e₀ :: _, _, .tail _ (.head _) => ⟨e₀, .head _, .inr rfl⟩
  | _ :: _, _, .tail _ (.tail _ h) =>
    let ⟨e₁, he₁, he⟩ := mem_rcut h
    ⟨e₁, .tail _ he₁, he⟩

theorem mem_rcut_left {p : List A × List B} :
    ∀ {D : RRegion A B} {e₀}, e₀ ∈ D → (e₀.1 ++ p.1, e₀.2) ∈ rcut p D
  | _ :: _, _, .head _ => .head _
  | _ :: _, _, .tail _ h => .tail _ (.tail _ (mem_rcut_left h))

theorem mem_rcut_right {p : List A × List B} :
    ∀ {D : RRegion A B} {e₀}, e₀ ∈ D → (e₀.1, e₀.2 ++ p.2) ∈ rcut p D
  | _ :: _, _, .head _ => .tail _ (.head _)
  | _ :: _, _, .tail _ h => .tail _ (.tail _ (mem_rcut_right h))

/-- Rocq: `NatProdRelWF.rcut_dom`. -/
theorem rcut_dom (p q : List A × List B) (E D : RRegion A B) (hq₁ : Incl q.1 p.1)
    (hq₂ : Incl q.2 p.2) (h : GDom E D) : GDom (rcut p E) (rcut q D) := fun e he => by
  obtain ⟨e₀, he₀, he⟩ := mem_rcut he
  obtain ⟨d₀, hd₀, h₁, h₂⟩ := h e₀ he₀
  rcases he with rfl | rfl
  · exact ⟨(d₀.1 ++ q.1, d₀.2), mem_rcut_left hd₀, incl_app_app h₁ hq₁, h₂⟩
  · exact ⟨(d₀.1, d₀.2 ++ q.2), mem_rcut_right hd₀, h₁, incl_app_app h₂ hq₂⟩

/-- A move from a dominated region is simulated by a move from the dominating
one. Rocq: `NatProdRelWF.gstep_sim`. -/
theorem gstep_sim (D : RRegion A B) (hD : Acc (GStep R S) D) :
    ∀ E, GDom E D → Acc (GStep R S) E := by
  induction hD with
  | intro D _ ih =>
    intro E hE
    refine Acc.intro _ fun E' hE' => ?_
    obtain ⟨m, hm⟩ := hE'
    subst hm
    obtain ⟨L₁, L₂, l, k, i, j, hEq, hp⟩ := rmv_elim R S E m
    rw [hp]
    have hin : (l, k) ∈ E := by rw [hEq]; exact List.mem_append_right L₁ (.head _)
    obtain ⟨⟨dl, dk⟩, hd, h₁, h₂⟩ := hE _ hin
    obtain ⟨i', hi'⟩ := smv_project R dl i h₁
    obtain ⟨j', hj'⟩ := smv_project S dk j h₂
    obtain ⟨m', hm'⟩ := rmv_intro R S D hd i' j'
    refine ih _ ⟨m', rfl⟩ _ ?_
    rw [hm']
    exact rcut_dom _ _ E D hi' hj' hE

/-! ### Well-foundedness -/

/-- Rocq: `NatProdRelWF.rdom_refl`. -/
theorem rdom_refl (r : List A × List B) : RDom r r := ⟨incl_refl _, incl_refl _⟩

/-- Rocq: `NatProdRelWF.rcut_piece_dom`. -/
theorem rcut_piece_dom (p e₀ e : List A × List B)
    (h : e = (e₀.1 ++ p.1, e₀.2) ∨ e = (e₀.1, e₀.2 ++ p.2)) : RDom e e₀ := by
  rcases h with rfl | rfl
  · exact ⟨incl_append_left _ _, incl_refl _⟩
  · exact ⟨incl_refl _, incl_append_left _ _⟩

/-- Rocq: `NatProdRelWF.gstep_wf`. -/
theorem gstep_wf (hR : WellFounded R) (hS : WellFounded S) : WellFounded (GStep R S) := by
  refine ⟨fun D => (rsplit_wf R S hR hS).induction D fun D ih => ?_⟩
  refine Acc.intro _ fun E hE => ?_
  obtain ⟨m, hm⟩ := hE
  subst hm
  obtain ⟨L₁, L₂, l, k, i, j, hD, hp⟩ := rmv_elim R S D m
  rw [hp]
  have hsplit : RSplit R S (L₁ ++ (l ++ spt R l i, k) :: (l, k ++ spt S k j) :: L₂) D :=
    ⟨L₁, L₂, (l, k), (l ++ spt R l i, k), (l, k ++ spt S k j),
      .inl ⟨⟨i, incl_append_right _ _⟩, incl_refl _⟩,
      .inr ⟨incl_refl _, ⟨j, incl_append_right _ _⟩⟩, rfl, hD⟩
  refine gstep_sim R S _ (ih _ hsplit) _ fun e he => ?_
  obtain ⟨e₀, he₀, he⟩ := mem_rcut he
  rw [hD] at he₀
  rcases mem_append_cases he₀ with he₀ | he₀
  · exact ⟨e₀, List.mem_append_left _ he₀, rcut_piece_dom _ _ _ he⟩
  · cases he₀ with
    | head =>
      rcases he with rfl | rfl
      · exact ⟨_, List.mem_append_right L₁ (.head _), rdom_refl _⟩
      · exact ⟨_, List.mem_append_right L₁ (.tail _ (.head _)), rdom_refl _⟩
    | tail _ he₀ =>
      exact ⟨e₀, List.mem_append_right L₁ (.tail _ (.tail _ he₀)), rcut_piece_dom _ _ _ he⟩

/-- Rocq: `NatProdRelWF.gstepP_wf`. -/
theorem gstepP_wf (hR : WellFounded R) (hS : WellFounded S) : WellFounded (GStepP R S) :=
  wf_inverse_image (GStep R S) Subtype.val (gstep_wf R S hR hS)

end game

end NatProdRel

end ConstructiveOrdinals
