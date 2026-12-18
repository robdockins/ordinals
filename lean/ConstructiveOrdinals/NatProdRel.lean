import ConstructiveOrdinals.NatProdRelWF
import ConstructiveOrdinals.NaturalProduct
import ConstructiveOrdinals.WellFounded

/-!
# The natural product of two well-founded relations

Port of `Ordinal/NatProdRel.v`.

Given well-founded relations `R` on `A` and `S` on `B`, the well-founded
relation `GStepP R S` of `NatProdRelWF.lean` has order type the natural
product `wfOrderType R ⊗ wfOrderType S` (`game_is_nmul`). The relation and its
well-foundedness proof live in `NatProdRelWF.lean`, which uses no ordinals;
this module only computes its order type.

We read a side `[a₁, …, aₙ]` as the formal meet `wf a₁ ⊓ … ⊓ wf aₙ ⊓ top`,
with `top = wfOrderType R`. We cannot decide which bound is least, so the meet stays
formal, just as `NaturalProduct.cut` keeps glbs formal. Under this reading the
moves of the relational game are exactly the moves of the ordinal game of
`NaturalProduct`.

Rocq's `Forall2 req` is the inductive `ReqAll` here.
-/

namespace ConstructiveOrdinals.NatProdRel

open Ordinal NaturalProduct

universe u

/-! ## Formal meets -/

section meets

variable {X : Type u} (Rx : X → X → Prop) (hx : WellFounded Rx)

/-- One bound, with an explicit index type, so that its children are
definitionally the `Rx`-predecessors of `a`. Rocq: `NatProdRel.bnd`. -/
def bnd (a : X) : Ordinal.{u} := mk { c // Rx c a } fun c => (wfRank Rx c.1 (hx.apply c.1))

/-- Rocq: `NatProdRel.meet`. -/
def meet : List X → Ordinal.{u}
  | [] => wfOrderType Rx hx
  | a :: l => bnd Rx hx a ⊓ meet l

/-- Rocq: `NatProdRel.bnd_eq`. -/
theorem bnd_eq (a : X) : bnd Rx hx a ≈ (wfRank Rx a (hx.apply a)) := by
  rw [wfRank_unfold]
  exact equiv_refl _

/-- Rocq: `NatProdRel.bnd_lt_top`. -/
theorem bnd_lt_top (a : X) : bnd Rx hx a < wfOrderType Rx hx :=
  lt_of_le_of_lt (bnd_eq Rx hx a).le (strict_sup_lt ((fun w => wfRank Rx w (hx.apply w))) a)

/-- Rocq: `NatProdRel.meet_le_top`. -/
theorem meet_le_top : ∀ l : List X, meet Rx hx l ≤ wfOrderType Rx hx
  | [] => le_refl _
  | a :: _ => le_trans (glb_le1 _ _) (le_of_lt (bnd_lt_top Rx hx a))

/-- Rocq: `NatProdRel.glb_top_l`. -/
theorem glb_top_l (y : Ordinal.{u}) (h : y ≤ wfOrderType Rx hx) : wfOrderType Rx hx ⊓ y ≈ y :=
  equiv_intro (glb_le2 _ _) (glb_greatest _ _ _ h (le_refl _))

end meets

/-- Rocq: `NatProdRel.glb_assoc`. -/
theorem glb_assoc (x y z : Ordinal.{u}) : (x ⊓ y) ⊓ z ≈ x ⊓ (y ⊓ z) :=
  equiv_intro
    (glb_greatest _ _ _ (le_trans (glb_le1 _ _) (glb_le1 _ _))
      (glb_greatest _ _ _ (le_trans (glb_le1 _ _) (glb_le2 _ _)) (glb_le2 _ _)))
    (glb_greatest _ _ _ (glb_greatest _ _ _ (glb_le1 _ _) (le_trans (glb_le2 _ _) (glb_le1 _ _)))
      (le_trans (glb_le2 _ _) (glb_le2 _ _)))

section meets2

variable {X : Type u} (Rx : X → X → Prop) (hx : WellFounded Rx)

/-- Rocq: `NatProdRel.meet_app`. -/
theorem meet_app : ∀ l l' : List X, meet Rx hx (l ++ l') ≈ meet Rx hx l ⊓ meet Rx hx l'
  | [], l' => (glb_top_l Rx hx _ (meet_le_top Rx hx l')).symm
  | a :: l, l' => (glb_congr (equiv_refl (bnd Rx hx a)) (meet_app l l')).trans (glb_assoc _ _ _).symm

theorem top_child (u : X) : (wfRank Rx u (hx.apply u)) ≈ bnd Rx hx u ⊓ wfOrderType Rx hx :=
  equiv_intro (glb_greatest _ _ _ (bnd_eq Rx hx u).ge (le_of_lt (strict_sup_lt ((fun w => wfRank Rx w (hx.apply w))) u)))
    (le_trans (glb_le1 _ _) (bnd_eq Rx hx u).le)

/-- The children of a meet are exactly the side moves.
Rocq: `NatProdRel.meet_child_intro`. -/
theorem meet_child_intro : ∀ (l : List X) (u : Smv Rx l),
    ∃ i : (meet Rx hx l).Carrier, meet Rx hx l i ≈ meet Rx hx (spt Rx l u)
  | [], u => ⟨u, top_child Rx hx u⟩
  | a :: l, u => by
    obtain ⟨j, hj⟩ := meet_child_intro l u.2
    show ∃ i : (bnd Rx hx a ⊓ meet Rx hx l).Carrier,
      (bnd Rx hx a ⊓ meet Rx hx l) i ≈ bnd Rx hx u.1.1 ⊓ meet Rx hx (spt Rx l u.2)
    rw [glb_unfold (bnd Rx hx a)]
    exact ⟨(u.1, j), glb_congr (bnd_eq Rx hx u.1.1).symm hj⟩

/-- Rocq: `NatProdRel.meet_child_elim`. -/
theorem meet_child_elim : ∀ (l : List X) (i : (meet Rx hx l).Carrier),
    ∃ u : Smv Rx l, meet Rx hx l i ≈ meet Rx hx (spt Rx l u)
  | [], i => ⟨i, top_child Rx hx i⟩
  | a :: l, i => by
    revert i
    show ∀ i : (bnd Rx hx a ⊓ meet Rx hx l).Carrier, ∃ u : Smv Rx (a :: l),
      (bnd Rx hx a ⊓ meet Rx hx l) i ≈ meet Rx hx (spt Rx (a :: l) u)
    rw [glb_unfold (bnd Rx hx a)]
    intro ci
    obtain ⟨u, hu⟩ := meet_child_elim l ci.2
    exact ⟨(ci.1, u), glb_congr (bnd_eq Rx hx ci.1.1).symm hu⟩

end meets2

/-! ## Moves correspond to moves of the ordinal game -/

/-- Rocq: `NatProdRel.req`. -/
def Req (r s : Ordinal.{u} × Ordinal.{u}) : Prop := r.1 ≈ s.1 ∧ r.2 ≈ s.2

/-- Pointwise `Req` (Rocq's `Forall2 req`). -/
inductive ReqAll : Region.{u} → Region.{u} → Prop
  | nil : ReqAll [] []
  | cons {r s : Ordinal.{u} × Ordinal.{u}} {D E : Region.{u}} :
      Req r s → ReqAll D E → ReqAll (r :: D) (s :: E)

/-- Rocq: `NatProdRel.rsub_req`. -/
theorem rsub_req {D E : Region.{u}} (h : ReqAll D E) : Rsub D E := by
  induction h with
  | nil => exact fun _ hr => nomatch hr
  | cons hrs _ ih =>
    intro r hr
    cases hr with
    | head => exact .inr ⟨_, .head _, hrs.1.le, hrs.2.le⟩
    | tail _ hr =>
      match ih r hr with
      | .inl hz => exact .inl hz
      | .inr ⟨s, hs, hle⟩ => exact .inr ⟨s, .tail _ hs, hle⟩

/-- Rocq: `NatProdRel.req_sym`. -/
theorem req_sym {D E : Region.{u}} (h : ReqAll D E) : ReqAll E D := by
  induction h with
  | nil => exact .nil
  | cons hrs _ ih => exact .cons ⟨hrs.1.symm, hrs.2.symm⟩ ih

/-- Rocq: `NatProdRel.same_region`. -/
def SameRegion (D E : Region.{u}) : Prop := Rsub D E ∧ Rsub E D

/-- Rocq: `NatProdRel.same_region_req`. -/
theorem same_region_req {D E : Region.{u}} (h : ReqAll D E) : SameRegion D E :=
  ⟨rsub_req h, rsub_req (req_sym h)⟩

section game

variable {A B : Type u} (R : A → A → Prop) (S : B → B → Prop)
  (hR : WellFounded R) (hS : WellFounded S)

/-- Rocq: `NatProdRel.denote`. -/
def denote (D : RRegion A B) : Region.{u} :=
  D.map fun r => (meet R hR r.1, meet S hS r.2)

/-- Rocq: `NatProdRel.dpt`. -/
def dpt (p : List A × List B) : Ordinal.{u} × Ordinal.{u} := (meet R hR p.1, meet S hS p.2)

/-- Rocq: `NatProdRel.denote_rcut`. -/
theorem denote_rcut (p : List A × List B) : ∀ D : RRegion A B,
    ReqAll (denote R S hR hS (rcut p D)) (cut (dpt R S hR hS p) (denote R S hR hS D))
  | [] => .nil
  | r :: D =>
    .cons ⟨meet_app R hR r.1 p.1, equiv_refl _⟩
      (.cons ⟨equiv_refl _, meet_app S hS r.2 p.2⟩ (denote_rcut p D))

/-- Rocq: `NatProdRel.denote_move_fwd`. -/
theorem denote_move_fwd : ∀ (D : RRegion A B) (m : RMv R S D),
    ∃ m' : Mv (denote R S hR hS D),
      Req (mvpt (denote R S hR hS D) m') (dpt R S hR hS (rmvpt R S D m))
  | [], m => nomatch m
  | r :: _, .inl ij =>
    let ⟨i', hi⟩ := meet_child_intro R hR r.1 ij.1
    let ⟨j', hj⟩ := meet_child_intro S hS r.2 ij.2
    ⟨.inl (i', j'), hi, hj⟩
  | _ :: D, .inr m =>
    let ⟨m', h⟩ := denote_move_fwd D m
    ⟨.inr m', h⟩

/-- Rocq: `NatProdRel.denote_move_bwd`. -/
theorem denote_move_bwd : ∀ (D : RRegion A B) (m' : Mv (denote R S hR hS D)),
    ∃ m : RMv R S D, Req (mvpt (denote R S hR hS D) m') (dpt R S hR hS (rmvpt R S D m))
  | [], m' => nomatch m'
  | r :: _, .inl ij =>
    let ⟨i, hi⟩ := meet_child_elim R hR r.1 ij.1
    let ⟨j, hj⟩ := meet_child_elim S hS r.2 ij.2
    ⟨.inl (i, j), hi, hj⟩
  | _ :: D, .inr m' =>
    let ⟨m, h⟩ := denote_move_bwd D m'
    ⟨.inr m, h⟩

/-- The position after a relational move and the region after the matching
ordinal move have the same rank. Rocq: `NatProdRel.rk_move_match`. -/
theorem rk_move_match (D : RRegion A B) (m : RMv R S D) (m' : Mv (denote R S hR hS D))
    (h : Req (mvpt (denote R S hR hS D) m') (dpt R S hR hS (rmvpt R S D m))) :
    rk (denote R S hR hS (rcut (rmvpt R S D m) D)) ≈
      rk (cut (mvpt (denote R S hR hS D) m') (denote R S hR hS D)) :=
  let ⟨ha, hb⟩ := same_region_req (denote_rcut R S hR hS (rmvpt R S D m) D)
  equiv_intro (rk_mono (rsub_trans ha (cut_mono ⟨h.1.ge, h.2.ge⟩ (rsub_refl _))))
    (rk_mono (rsub_trans (cut_mono ⟨h.1.le, h.2.le⟩ (rsub_refl _)) hb))

/-! ## Ranks -/

/-- Rocq: `NatProdRel.gstep_rk`. -/
theorem gstep_rk (D' D : RRegion A B) (h : GStep R S D' D) :
    rk (denote R S hR hS D') < rk (denote R S hR hS D) := by
  obtain ⟨m, rfl⟩ := h
  obtain ⟨m', hm'⟩ := denote_move_fwd R S hR hS D m
  exact lt_of_le_of_lt (rk_move_match R S hR hS D m m' hm').le (rk_move_lt _ m')

/-- Rocq: `NatProdRel.rk_lt_move`. -/
theorem rk_lt_move (D : RRegion A B) (i : Ordinal.{u}) (h : i < rk (denote R S hR hS D)) :
    ∃ m : RMv R S D, i ≤ rk (denote R S hR hS (rcut (rmvpt R S D m) D)) := by
  obtain ⟨m', hm'⟩ := rk_lt_elim _ i h
  obtain ⟨m, hm⟩ := denote_move_bwd R S hR hS D m'
  exact ⟨m, le_trans hm' (rk_move_match R S hR hS D m m' hm).ge⟩

include hR hS in
/-- Accessibility comes from the ordinal-free proof in `NatProdRelWF`.
Rocq: `NatProdRel.gstep_Acc`. -/
theorem gstep_Acc (D : RRegion A B) : Acc (GStep R S) D := (gstep_wf R S hR hS).apply D

/-- A generic rank computation: any relation `T` that is the game on a set of
positions closed under moves has the game's ranks.
Rocq: `NatProdRel.rank_transfer`. -/
theorem rank_transfer {P : Type u} (T : P → P → Prop) (f : P → RRegion A B)
    (hstep : ∀ x y, T y x → GStep R S (f y) (f x))
    (hmoves : ∀ x (m : RMv R S (f x)), ∃ y, T y x ∧ f y = rcut (rmvpt R S (f x) m) (f x)) :
    ∀ x (h : Acc T x), wfRank T x h ≈ rk (denote R S hR hS (f x)) := by
  intro x h
  induction h with
  | intro x hx ih =>
    rw [wfRank_unfold]
    refine equiv_intro (le_intro fun y => ?_) (le_of_forall_lt fun i hi => ?_)
    · exact lt_of_le_of_lt (ih y.1 y.2).le (gstep_rk R S hR hS _ _ (hstep _ _ y.2))
    · obtain ⟨m, hm⟩ := rk_lt_move R S hR hS (f x) i hi
      obtain ⟨y, hy, hfy⟩ := hmoves x m
      rw [← hfy] at hm
      exact lt_of_le_of_lt (le_trans hm (ih y hy).ge)
        (lt_intro (show { y // T y x } from ⟨y, hy⟩) (le_refl _))

/-- Rocq: `NatProdRel.game_rank_denote`. -/
theorem game_rank_denote (D : RRegion A B) :
    wfRank (GStep R S) D (gstep_Acc R S hR hS D) ≈ rk (denote R S hR hS D) :=
  rank_transfer R S hR hS (GStep R S) (fun D => D) (fun _ _ h => h)
    (fun _ m => ⟨_, ⟨m, rfl⟩, rfl⟩) D _

/-- The rank of the root is the natural product.
Rocq: `NatProdRel.game_rank_nmul`. -/
theorem game_rank_nmul :
    wfRank (GStep R S) groot (gstep_Acc R S hR hS groot) ≈ nmul (wfOrderType R hR) (wfOrderType S hS) :=
  (game_rank_denote R S hR hS groot).trans (nmul_rk _ _).symm

/-! ## The relation on positions -/

/-- Rocq: `NatProdRel.gstepP_rank`. -/
theorem gstepP_rank (x : { D // Posn R S D }) :
    (wfRank (GStepP R S) x (((gstepP_wf R S hR hS)).apply x)) ≈ rk (denote R S hR hS x.1) :=
  rank_transfer R S hR hS (GStepP R S) Subtype.val (fun _ _ h => h)
    (fun x m => ⟨⟨_, .trans (.step ⟨m, rfl⟩) x.2⟩, ⟨m, rfl⟩, rfl⟩) x _

theorem closTrans_rk {D E : RRegion A B} (h : ClosTrans (GStep R S) D E) :
    rk (denote R S hR hS D) < rk (denote R S hR hS E) := by
  induction h with
  | step h => exact gstep_rk R S hR hS _ _ h
  | trans _ _ ih₁ ih₂ => exact lt_trans ih₁ ih₂

/-- Rocq: `NatProdRel.posn_rk`. -/
theorem posn_rk (D : RRegion A B) (h : Posn R S D) :
    rk (denote R S hR hS D) < rk (denote R S hR hS groot) :=
  closTrans_rk R S hR hS h

/-- Main theorem: the order type of the game on `R` and `S` is the natural
product of their order types. Rocq: `NatProdRel.game_is_nmul`. -/
theorem game_is_nmul :
    wfOrderType (GStepP R S) (gstepP_wf R S hR hS) ≈ nmul (wfOrderType R hR) (wfOrderType S hS) := by
  refine equiv_trans ?_ (nmul_rk _ _).symm
  show strictSup ((fun w => wfRank (GStepP R S) w (((gstepP_wf R S hR hS)).apply w))) ≈ rk (denote R S hR hS groot)
  refine equiv_intro (strict_sup_least fun x => lt_of_le_of_lt (gstepP_rank R S hR hS x).le
    (posn_rk R S hR hS _ x.2)) (le_of_forall_lt fun i hi => ?_)
  obtain ⟨m, hm⟩ := rk_lt_move R S hR hS groot i hi
  exact lt_of_le_of_lt (le_trans hm (gstepP_rank R S hR hS ⟨_, .step ⟨m, rfl⟩⟩).ge)
    (strict_sup_lt (fun w => wfRank (GStepP R S) w ((gstepP_wf R S hR hS).apply w)) _)

end game

end ConstructiveOrdinals.NatProdRel
