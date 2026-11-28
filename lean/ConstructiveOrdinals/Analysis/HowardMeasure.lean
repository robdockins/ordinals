import ConstructiveOrdinals.Analysis.SystemTOModel
import ConstructiveOrdinals.Analysis.HowardVectors
import ConstructiveOrdinals.Notation.Bachmann.Collapse
import ConstructiveOrdinals.Notation.Bachmann.OrderType
import ConstructiveOrdinals.Notation.Bachmann.Improper

/-!
# An ordinal assignment for T_O, below the Bachmann–Howard ordinal

Port of `Ordinal/Analysis/HowardMeasure.v`.

Every term of T_O (`SystemTO`) gets a vector of Bachmann indices
(`BachmannIdxCantor`), one per type level, built with Howard's operation `box`
(`HowardVectors`). The method is that of Howard's assignment for T (1970, as in
`SystemTCL`), extended to tree ordinals:

- `O` has level 1, so that `Sup f` keeps `f` at levels 0 and 1;
- the unapplied recursors `R^O_C` and `Rf_C` carry Ω at the top level `L` of
  their types;
- an applied recursor carries a countable value there, the collapse of its
  argument: `R^O t` carries `φ_{Ω ⊕ t₀}(0)` and `Rf f` carries
  `φ_{Ω ⊕ β f}(0)`, where `β f = ω^(f₁) ⊗ (f₀ ⊕ ω^ω)` bounds `(f n)₀` for every
  numeral `n`.

Every step decreases the vector (`step_decreases`) and hence the collapse
`μ M = φ_{Ω ⊕ M₀}(0)` of its level-0 entry (`μ_decreases`). The collapse is
monotone because every coefficient of an index in the vector of `M` is built
from the countable values of the applied recursors inside `M`, and those lie
below `μ M` (`gens_below`). So strong normalization follows by induction on
notations below the Bachmann–Howard ordinal (`typed_SN`, `μ_below_BHO`), and
every closed term of type `O` denotes a tree of height at most `μ`
(`height_below_BHO`).
-/

namespace ConstructiveOrdinals.SystemTO

open Ordinal Ty Term Tree HowardVectors BachmannNotation Bachmann CantorDecomposition BSmall BIdx

/-! ## The ordinals: vectors of Bachmann indices -/

/-- The Cantor decomposition of Bachmann indices. -/
abbrev IX : HasCantorDecomposition I BI_nf := BI_has_cantor_decomposition

/-- Normal Bachmann indices. -/
abbrev IN : Type := CN I BI_nf

/-- Vectors of normal Bachmann indices. -/
abbrev ivec : Type := HowardVectors.vec I BI_nf

local notation "box" => HowardVectors.box IX
local notation "wm" => HowardVectors.wm IX
local notation "oexp" => HowardVectors.oexp IX
local notation "oone" => HowardVectors.oone IX
local notation "ozero" => HowardVectors.ozero IX
local notation "oomega" => HowardVectors.oomega IX
local notation "onat" => HowardVectors.onat IX
local notation "ones" => HowardVectors.ones IX
local notation "spec" => HowardVectors.spec IX
local notation "gen" => HowardVectors.gen IX
local notation "vspec" => HowardVectors.vspec IX
local infixr:65 " ⊕' " => HowardVectors.oadd IX

/-- Rocq: `Analysis.HowardMeasure.sz_IN`. -/
theorem sz_IN (x : IN) : sz x = I x.v := rfl

/-! ## Levels -/

/-- Rocq: `Analysis.HowardMeasure.lev`. -/
def lev : Ty → Nat
  | TN => 0
  | TO => 1
  | TAr A B => Nat.max (lev A + 1) (lev B)
  | TPr A B => Nat.max (lev A) (lev B)

/-- The top level of the types of `R^O_C` and `Rf_C`. Rocq: `Analysis.HowardMeasure.L_of`. -/
def L_of (C : Ty) : Nat := Nat.max 1 (lev C) + 2

theorem nmax_r {a b : Nat} (h : a ≤ b) : Nat.max a b = b := ite_eq_left h

theorem nmax_l {a b : Nat} (h : b ≤ a) : Nat.max a b = a := by
  show (if a ≤ b then b else a) = a
  by_cases h' : a ≤ b
  · rw [ite_eq_left h']; exact Nat.le_antisymm h h'
  · rw [ite_eq_right h']

/-- Rocq: `Analysis.HowardMeasure.lev_GO`. -/
theorem lev_GO (C : Ty) : lev (GO C) = Nat.max 1 (lev C) + 1 := by
  have h2 : lev (TAr (TAr TN C) C) = Nat.max 1 (lev C) + 1 :=
    nmax_l (Nat.le_succ_of_le (Nat.le_max_right 1 (lev C)))
  show Nat.max (lev (TAr TN TO) + 1) (lev (TAr (TAr TN C) C)) = _
  rw [h2]
  exact nmax_r (Nat.succ_le_succ (Nat.le_max_left 1 (lev C)))

theorem lev_GO2 (C : Ty) : lev (GO C) + 1 = L_of C := by rw [lev_GO]; rfl

/-- Rocq: `Analysis.HowardMeasure.lev_ROty`. -/
theorem lev_ROty (C : Ty) : lev (ROty C) = L_of C := by
  have h1 : lev (TAr (GO C) C) = L_of C := by
    show Nat.max (lev (GO C) + 1) (lev C) = _
    rw [lev_GO2]
    exact nmax_l (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_max_right 1 (lev C))))
  have h2 : lev (TAr C (TAr (GO C) C)) = L_of C := by
    show Nat.max (lev C + 1) (lev (TAr (GO C) C)) = _
    rw [h1]
    exact nmax_r (Nat.le_succ_of_le (Nat.succ_le_succ (Nat.le_max_right 1 (lev C))))
  show Nat.max (1 + 1) (lev (TAr C (TAr (GO C) C))) = _
  rw [h2]
  exact nmax_r (Nat.succ_le_succ (Nat.le_succ_of_le (Nat.le_max_left 1 (lev C))))

/-- Rocq: `Analysis.HowardMeasure.lev_RFty`. -/
theorem lev_RFty (C : Ty) : lev (RFty C) = L_of C := by
  have h0 : lev (TAr (GO C) (TAr TN C)) = L_of C := by
    show Nat.max (lev (GO C) + 1) (lev (TAr TN C)) = _
    rw [lev_GO2]
    exact nmax_l (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_refl _)))
  have h1 : lev (TAr C (TAr (GO C) (TAr TN C))) = L_of C := by
    show Nat.max (lev C + 1) (lev (TAr (GO C) (TAr TN C))) = _
    rw [h0]
    exact nmax_r (Nat.le_succ_of_le (Nat.succ_le_succ (Nat.le_max_right 1 (lev C))))
  show Nat.max (lev (TAr TN TO) + 1) (lev (TAr C (TAr (GO C) (TAr TN C)))) = _
  rw [h1]
  exact nmax_r (Nat.succ_le_succ (Nat.le_succ_of_le (Nat.le_max_left 1 (lev C))))

/-! ## The specialized values -/

/-- Rocq: `Analysis.HowardMeasure.Ωe`. -/
def Ωe : IN := ⟨Ωi, Ωi_nf⟩

/-- Rocq: `Analysis.HowardMeasure.Fe_nf`. -/
theorem Fe_nf (x : BIdx) : BI_nf (BIC BIZ (normSX (coll x)) BIZ) :=
  ⟨trivial, normSX_nf _, lt_of_lt_of_le (BS_pos _ _) (normSX_equal _).ge, trivial, trivial⟩

/-- The countable value `φ_{Ω ⊕ x}(0)`, as an index. Rocq: `Analysis.HowardMeasure.Fe`. -/
def Fe (x : IN) : IN := ⟨BIC BIZ (normSX (coll x.v)) BIZ, Fe_nf _⟩

/-- Rocq: `Analysis.HowardMeasure.I_Fe`. -/
theorem I_Fe (x : IN) : sz (Fe x) ≈ BS_denote (coll x.v) :=
  equiv_trans (add_zero _) (equiv_trans (mul_congr (pow_zero _) (equiv_refl _))
    (equiv_trans (one_mul _) (normSX_equal _)))

/-- Rocq: `Analysis.HowardMeasure.Fe_pos`. -/
theorem Fe_pos (x : IN) : 0 < sz (Fe x) := lt_of_lt_of_le (BS_pos _ _) (I_Fe x).ge

/-- Rocq: `Analysis.HowardMeasure.Ωe_pos`. -/
theorem Ωe_pos : 0 < sz Ωe := lt_of_lt_of_le Ωs_pos I_Ωi.ge

/-- Rocq: `Analysis.HowardMeasure.Fe_lt_Ωe`. -/
theorem Fe_lt_Ωe (x : IN) : sz (Fe x) < sz Ωe :=
  lt_of_le_of_lt (I_Fe x).le (lt_of_le_of_lt (normSX_equal _).ge
    (lt_of_lt_of_le (BS_lt_Ωs _ (normSX_nf _)) I_Ωi.ge))

/-- `β f = ω^(f₁) ⊗ (f₀ ⊕ ω^ω)`. Rocq: `Analysis.HowardMeasure.β`. -/
def β (f : ivec) : IN := wm (f 1) (f 0 ⊕' oexp oomega)

/-! ## The assignment -/

/-- The vector of an application, given those of the function and the
argument. -/
def measApp (A : Ty) (M N : Term) (mM mN : ivec) : ivec :=
  match M with
  | Rc C =>
    match isNum N with
    | some n => vspec (lev C) n
    | none => box (lev A) (gen (lev C)) mN
  | ROc C => box 1 (spec (L_of C) (Fe (mN 0))) mN
  | RFc C => box 1 (spec (L_of C) (Fe (β mN))) mN
  | var _ => box (lev A) mM mN
  | Kc _ _ => box (lev A) mM mN
  | Sc _ _ _ => box (lev A) mM mN
  | Zc => box (lev A) mM mN
  | Suc => box (lev A) mM mN
  | ZOc => box (lev A) mM mN
  | Supc => box (lev A) mM mN
  | Pc _ _ => box (lev A) mM mN
  | P1c _ _ => box (lev A) mM mN
  | P2c _ _ => box (lev A) mM mN
  | app _ _ _ => box (lev A) mM mN

/-- Rocq: `Analysis.HowardMeasure.meas`. -/
def meas : Term → ivec
  | Rc C => gen (lev C)
  | ROc C => spec (L_of C) Ωe
  | RFc C => spec (L_of C) Ωe
  | app A M N => measApp A M N (meas M) (meas N)
  | var _ => ones
  | Kc _ _ => ones
  | Sc _ _ _ => ones
  | Zc => ones
  | Suc => ones
  | ZOc => ones
  | Supc => ones
  | Pc _ _ => ones
  | P1c _ _ => ones
  | P2c _ _ => ones

/-- Rocq: `Analysis.HowardMeasure.special`. -/
def special : Term → Prop
  | Rc _ => True
  | ROc _ => True
  | RFc _ => True
  | var _ => False
  | Kc _ _ => False
  | Sc _ _ _ => False
  | Zc => False
  | Suc => False
  | ZOc => False
  | Supc => False
  | Pc _ _ => False
  | P1c _ _ => False
  | P2c _ _ => False
  | app _ _ _ => False

/-- Rocq: `Analysis.HowardMeasure.meas_app`. -/
theorem meas_app (A : Ty) {M : Term} (N : Term) (h : ¬ special M) :
    meas (app A M N) = box (lev A) (meas M) (meas N) := by
  cases M with
  | Rc _ => exact absurd trivial h
  | ROc _ => exact absurd trivial h
  | RFc _ => exact absurd trivial h
  | _ => rfl

theorem meas_R_none (A C : Ty) {N : Term} (h : isNum N = none) :
    meas (app A (Rc C) N) = box (lev A) (gen (lev C)) (meas N) := by
  show (match isNum N with
    | some n => vspec (lev C) n
    | none => box (lev A) (gen (lev C)) (meas N)) = _
  rw [h]

/-! ## Positivity -/

/-- Rocq: `Analysis.HowardMeasure.ones_pos`. -/
theorem ones_pos (j : Nat) : 0 < sz (ones j) := oone_pos

/-- Rocq: `Analysis.HowardMeasure.spec_pos'`. -/
theorem spec_pos' (L : Nat) (x : IN) (j : Nat) (h : 0 < sz x) : 0 < sz (spec L x j) := spec_pos L x h j

/-- Rocq: `Analysis.HowardMeasure.meas_pos`. -/
theorem meas_pos : ∀ (M : Term) (j : Nat), 0 < sz (meas M j)
  | Rc _, j => gen_pos _ j
  | ROc _, j => spec_pos' _ _ j Ωe_pos
  | RFc _, j => spec_pos' _ _ j Ωe_pos
  | app A M N, j => by
    cases M with
    | Rc C =>
      show 0 < sz ((match isNum N with
        | some n => vspec (lev C) n
        | none => box (lev A) (gen (lev C)) (meas N)) j)
      cases isNum N with
      | some n => exact vspec_pos _ _ _
      | none => exact box_pos _ _ _ (gen_pos _) j
    | ROc C => exact box_pos _ _ _ (fun i => spec_pos' _ _ i (Fe_pos _)) j
    | RFc C => exact box_pos _ _ _ (fun i => spec_pos' _ _ i (Fe_pos _)) j
    | _ => exact box_pos _ _ _ (meas_pos _) j
  | var _, _ => oone_pos
  | Kc _ _, _ => oone_pos
  | Sc _ _ _, _ => oone_pos
  | Zc, _ => oone_pos
  | Suc, _ => oone_pos
  | ZOc, _ => oone_pos
  | Supc, _ => oone_pos
  | Pc _ _, _ => oone_pos
  | P1c _ _, _ => oone_pos
  | P2c _ _, _ => oone_pos

/-! ## Coefficients

`Kv z v`: every coefficient of every entry of `v` is below `z`. -/

/-- Rocq: `Analysis.HowardMeasure.Kv`. -/
def Kv (z : Ordinal.{0}) (v : ivec) : Prop := ∀ j, Klt z (v j).v

/-- Rocq: `Analysis.HowardMeasure.Klt_IN_oadd`. -/
theorem Klt_IN_oadd (z : Ordinal.{0}) (x y : IN) (Hz : zcl z) (Hx : Klt z x.v) (Hy : Klt z y.v) :
    Klt z (x ⊕' y).v :=
  Klt_nadd z _ _ Hz x.n y.n Hx Hy

/-- Rocq: `Analysis.HowardMeasure.Klt_IN_oexp`. -/
theorem Klt_IN_oexp (z : Ordinal.{0}) (x : IN) (Hz : zcl z) (Hx : Klt z x.v) : Klt z (oexp x).v :=
  Klt_oexp z _ Hz x.n Hx

/-- Rocq: `Analysis.HowardMeasure.Klt_IN_wm`. -/
theorem Klt_IN_wm (z : Ordinal.{0}) (w y : IN) (Hz : zcl z) (Hw : Klt z w.v) (Hy : Klt z y.v) :
    Klt z (wm w y).v :=
  Klt_nmul z _ _ Hz (oexp w).n y.n (Klt_IN_oexp z w Hz Hw) Hy

/-- Rocq: `Analysis.HowardMeasure.Klt_ozero`. -/
theorem Klt_ozero (z : Ordinal.{0}) : Klt z (ozero).v := trivial

/-- Rocq: `Analysis.HowardMeasure.Klt_oone`. -/
theorem Klt_oone (z : Ordinal.{0}) (Hz : zcl z) : Klt z (oone).v := Klt_IN_oexp z _ Hz trivial

/-- Rocq: `Analysis.HowardMeasure.Klt_oomega`. -/
theorem Klt_oomega (z : Ordinal.{0}) (Hz : zcl z) : Klt z (oomega).v :=
  Klt_IN_oexp z _ Hz (Klt_oone z Hz)

/-- Rocq: `Analysis.HowardMeasure.Klt_onat`. -/
theorem Klt_onat (z : Ordinal.{0}) (Hz : zcl z) : ∀ n, Klt z (onat n).v
  | 0 => trivial
  | n + 1 => Klt_IN_oadd z _ _ Hz (Klt_onat z Hz n) (Klt_oone z Hz)

theorem Klt_ite (z : Ordinal.{0}) {c : Prop} [Decidable c] {x y : IN} (Hx : Klt z x.v) (Hy : Klt z y.v) :
    Klt z (if c then x else y).v := by
  by_cases h : c
  · rw [ite_eq_left h]; exact Hx
  · rw [ite_eq_right h]; exact Hy

/-- Rocq: `Analysis.HowardMeasure.Kv_ones`. -/
theorem Kv_ones (z : Ordinal.{0}) (Hz : zcl z) : Kv z ones := fun _ => Klt_oone z Hz

/-- Rocq: `Analysis.HowardMeasure.Kv_gen`. -/
theorem Kv_gen (z : Ordinal.{0}) (k : Nat) (Hz : zcl z) : Kv z (gen k) :=
  fun _ => Klt_ite z (Klt_oomega z Hz) (Klt_oone z Hz)

/-- Rocq: `Analysis.HowardMeasure.Kv_vspec`. -/
theorem Kv_vspec (z : Ordinal.{0}) (k n : Nat) (Hz : zcl z) : Kv z (vspec k n) :=
  fun _ => Klt_ite z (Klt_onat z Hz _) (Klt_oone z Hz)

/-- Rocq: `Analysis.HowardMeasure.Klt_Ωe`. -/
theorem Klt_Ωe (z : Ordinal.{0}) (Hz : zcl z) : Klt z Ωe.v :=
  have H1 : BS_denote one < z := lt_of_le_of_lt BS_denote_one.le Hz.one
  ⟨⟨trivial, H1, trivial⟩, H1, trivial⟩

/-- Rocq: `Analysis.HowardMeasure.Klt_Fe`. -/
theorem Klt_Fe (z : Ordinal.{0}) (x : IN) (H : BS_denote (coll x.v) < z) : Klt z (Fe x).v :=
  ⟨trivial, lt_of_le_of_lt (normSX_equal _).le H, trivial⟩

/-- Rocq: `Analysis.HowardMeasure.Kv_spec`. -/
theorem Kv_spec (z : Ordinal.{0}) (L : Nat) (x : IN) (Hz : zcl z) (Hx : Klt z x.v) : Kv z (spec L x) :=
  fun _ => Klt_ite z Hx (Klt_oone z Hz)

theorem Klt_boxd (z : Ordinal.{0}) (Hz : zcl z) (f g : ivec) (Hf : Kv z f) (Hg : Kv z g) :
    ∀ d i, Klt z (HowardVectors.boxd IX f g i d).v
  | 0, i => Klt_IN_wm z _ _ Hz (Hf (i + 1)) (Klt_IN_oadd z _ _ Hz (Hf i) (Hg i))
  | d + 1, i => Klt_IN_wm z _ _ Hz (Klt_boxd z Hz f g Hf Hg d (i + 1)) (Klt_IN_oadd z _ _ Hz (Hf i) (Hg i))

/-- Rocq: `Analysis.HowardMeasure.Kv_box`. -/
theorem Kv_box (z : Ordinal.{0}) (n : Nat) (f g : ivec) (Hz : zcl z) (Hf : Kv z f) (Hg : Kv z g) :
    Kv z (box n f g) := fun i => by
  show Klt z (if i ≤ n then HowardVectors.boxd IX f g i (n - i) else f i).v
  exact Klt_ite z (Klt_boxd z Hz f g Hf Hg _ _) (Hf i)

/-- Rocq: `Analysis.HowardMeasure.Klt_β`. -/
theorem Klt_β (z : Ordinal.{0}) (f : ivec) (Hz : zcl z) (Hf : Kv z f) : Klt z (β f).v :=
  Klt_IN_wm z _ _ Hz (Hf 1) (Klt_IN_oadd z _ _ Hz (Hf 0) (Klt_IN_oexp z _ Hz (Klt_oomega z Hz)))

/-- The side condition of an applied recursor. -/
def genCond (z : Ordinal.{0}) (M N : Term) : Prop :=
  match M with
  | ROc _ => BS_denote (coll (meas N 0).v) < z
  | RFc _ => BS_denote (coll (β (meas N)).v) < z
  | Rc _ => True
  | var _ => True
  | Kc _ _ => True
  | Sc _ _ _ => True
  | Zc => True
  | Suc => True
  | ZOc => True
  | Supc => True
  | Pc _ _ => True
  | P1c _ _ => True
  | P2c _ _ => True
  | app _ _ _ => True

/-- The countable values of the applied recursors inside `M` are below `z`.
Rocq: `Analysis.HowardMeasure.AllGen`. -/
def AllGen (z : Ordinal.{0}) : Term → Prop
  | app _ M N => AllGen z M ∧ AllGen z N ∧ genCond z M N
  | var _ => True
  | Kc _ _ => True
  | Sc _ _ _ => True
  | Zc => True
  | Suc => True
  | Rc _ => True
  | ZOc => True
  | Supc => True
  | ROc _ => True
  | Pc _ _ => True
  | P1c _ _ => True
  | P2c _ _ => True
  | RFc _ => True

/-- Rocq: `Analysis.HowardMeasure.meas_Klt`. -/
theorem meas_Klt (z : Ordinal.{0}) (Hz : zcl z) (M : Term) : AllGen z M → Kv z (meas M) := by
  induction M with
  | Rc C => exact fun _ => Kv_gen z _ Hz
  | ROc C => exact fun _ => Kv_spec z _ _ Hz (Klt_Ωe z Hz)
  | RFc C => exact fun _ => Kv_spec z _ _ Hz (Klt_Ωe z Hz)
  | app A M N ihM ihN =>
    intro ⟨H1, H2, H3⟩
    have IHM := ihM H1
    have IHN := ihN H2
    cases M with
    | Rc C =>
      show Kv z (match isNum N with
        | some n => vspec (lev C) n
        | none => box (lev A) (gen (lev C)) (meas N))
      cases isNum N with
      | some n => exact Kv_vspec z _ _ Hz
      | none => exact Kv_box z _ _ _ Hz (Kv_gen z _ Hz) IHN
    | ROc C => exact Kv_box z _ _ _ Hz (Kv_spec z _ _ Hz (Klt_Fe z _ H3)) IHN
    | RFc C => exact Kv_box z _ _ _ Hz (Kv_spec z _ _ Hz (Klt_Fe z _ H3)) IHN
    | _ => exact Kv_box z _ _ _ Hz IHM IHN
  | _ => exact fun _ => Kv_ones z Hz

/-! ## The collapse on entries -/

/-- Rocq: `Analysis.HowardMeasure.coll_lt_K`. -/
theorem coll_lt_K (x' x : IN) (Hlt : sz x' < sz x) (HK : Klt (BS_denote (coll x.v)) x'.v) :
    BS_denote (coll x'.v) < BS_denote (coll x.v) :=
  have Hz := coll_zcl x.v x.n
  coll_lt x'.v x.v x'.n x.n Hlt (Klt_nadd _ Ωi x'.v Hz Ωi_nf x'.n (Klt_Ωe _ Hz) HK)

/-- Rocq: `Analysis.HowardMeasure.oone_le`. -/
theorem oone_le (x : IN) (H : 0 < sz x) : sz oone ≤ sz x := oone_le_pos x H

/-- Rocq: `Analysis.HowardMeasure.box0_gt_g`. -/
theorem box0_gt_g (n : Nat) (f g : ivec) (H : 0 < sz (f 0)) : sz (g 0) < sz (box n f g 0) :=
  lt_of_lt_of_le (oadd_lt2 _ _ H) (box_ge_sum f g (Nat.zero_le n))

/-- Rocq: `Analysis.HowardMeasure.box0_ge_f`. -/
theorem box0_ge_f (n : Nat) (f g : ivec) : sz (f 0) ≤ sz (box n f g 0) := box_ge_f n f g 0

/-- `β v` lies below the level-0 entry of anything applied to `v` at level 1.
Rocq: `Analysis.HowardMeasure.β_lt`. -/
theorem β_lt (W v : ivec) (HW : ∀ j, 0 < sz (W j)) (Hv : ∀ j, 0 < sz (v j)) :
    sz (β v) < sz (box 1 W v 0) := by
  have Hy : 0 < sz (oone ⊕' v 0) := oadd_pos1 _ _ oone_pos
  have HLb : sz (wm oone (oone ⊕' v 1)) ≤ sz (box 1 W v 1) := by
    rw [box_lo W v (Nat.le_refl 1), box_hi W v (Nat.lt_succ_self 1)]
    exact wm_mono (oone_le _ (HW 2)) (oadd_mono (oone_le _ (HW 1)) (le_refl _))
  have Hyb : sz (oone ⊕' v 0) ≤ sz (W 0 ⊕' v 0) := oadd_mono (oone_le _ (HW 0)) (le_refl _)
  have Hw1 : sz (wm oone oone) ≈ ω :=
    equiv_trans (wm_oexp oone ozero) (equiv_trans (oexp_eq _)
      (equiv_trans (pow_congr (equiv_refl ω) (equiv_trans (oadd_eq _ _)
        (equiv_trans (nadd_congr oone_eq ozero_eq) (nadd_zero_r 1)))) (pow_one' omega_gt0)))
  have HEL : sz (v 1 ⊕' oomega) < sz (wm oone (oone ⊕' v 1)) := by
    refine lt_of_le_of_lt (oadd_eq _ _).le (lt_of_lt_of_le ?_ (wm_add _ _ _).ge)
    refine lt_of_le_of_lt (nadd_comm _ _).le (lt_of_le_of_lt (nadd_congr oomega_eq (equiv_refl _)).le ?_)
    refine lt_of_lt_of_le (nadd_increasing2 ω ?_) (nadd_congr Hw1 (equiv_refl _)).ge
    exact lt_of_le_of_lt (le_trans (nadd_zero_l _).ge (orep_eq 1 (v 1)).ge) (orep_below 1 (v 1) (Hv 1))
  rw [box_lo W v (Nat.zero_le 1)]
  refine lt_of_lt_of_le ?_ (wm_mono HLb Hyb)
  refine lt_of_le_of_lt ?_ (absorb (v 1 ⊕' oomega) (wm oone (oone ⊕' v 1)) (oone ⊕' v 0)
    [sz (wm (v 1) (v 0)), sz (wm (v 1) (oexp oomega))] Hy HEL ?_)
  · exact le_trans (wm_add _ _ _).le (nadd_congr (equiv_refl _) (nadd_zero_r _)).ge
  · intro u hu
    cases hu with
    | head => exact wm_mono (oadd_le1 _ _) (oadd_le2 _ _)
    | tail _ hu =>
      cases hu with
      | head => exact le_trans (wm_oexp _ _).le (wm_ge_exp _ _ Hy)
      | tail _ h => cases h

/-- Rocq: `Analysis.HowardMeasure.β_mono`. -/
theorem β_mono (f g : ivec) (H0 : sz (f 0) ≤ sz (g 0)) (H1 : sz (f 1) ≤ sz (g 1)) : sz (β f) ≤ sz (β g) :=
  wm_mono H1 (oadd_mono H0 (le_refl _))

/-- Rocq: `Analysis.HowardMeasure.β_lt_mono`. -/
theorem β_lt_mono (f g : ivec) (H0 : sz (f 0) < sz (g 0)) (H1 : sz (f 1) ≤ sz (g 1)) :
    sz (β f) < sz (β g) :=
  lt_of_lt_of_le (wm_increasing _ (lt_of_le_of_lt (oadd_eq _ _).le
    (lt_of_lt_of_le (nadd_increasing1 _ H0) (oadd_eq _ _).ge))) (wm_mono H1 (le_refl _))

/-- Rocq: `Analysis.HowardMeasure.β_ge0`. -/
theorem β_ge0 (f : ivec) : sz (f 0) ≤ sz (β f) := le_trans (oadd_le1 _ _) (wm_ge _ _)

/-! ## Coefficients lie below the collapse -/

/-- Rocq: `Analysis.HowardMeasure.AllGen_num`. -/
theorem AllGen_num (z : Ordinal.{0}) : ∀ n, AllGen z (num n)
  | 0 => trivial
  | n + 1 => ⟨trivial, AllGen_num z n, trivial⟩

/-- Rocq: `Analysis.HowardMeasure.gens_below`. -/
theorem gens_below (M : Term) : ∀ T : IN, sz (meas M 0) ≤ sz T → AllGen (BS_denote (coll T.v)) M := by
  induction M with
  | app A M N ihM ihN =>
    intro T HT
    have Hz := coll_zcl T.v T.n
    have Hgen : ¬ special M → AllGen (BS_denote (coll T.v)) M ∧ AllGen (BS_denote (coll T.v)) N := by
      intro Hs
      rw [meas_app A N Hs] at HT
      exact ⟨ihM T (le_trans (box0_ge_f _ _ _) HT),
        ihN T (le_trans (le_of_lt (box0_gt_g _ _ _ (meas_pos M 0))) HT)⟩
    cases M with
    | Rc C =>
      refine ⟨trivial, ?_, trivial⟩
      cases e : isNum N with
      | some n => rw [isNum_spec N n e]; exact AllGen_num _ n
      | none =>
        rw [meas_R_none A C e] at HT
        exact ihN T (le_trans (le_of_lt (box0_gt_g _ _ _ (gen_pos _ 0))) HT)
    | ROc C =>
      have HN : sz (meas N 0) < sz T :=
        lt_of_lt_of_le (box0_gt_g 1 _ _ (spec_pos' _ _ 0 (Fe_pos _))) HT
      have IH := ihN T (le_of_lt HN)
      exact ⟨trivial, IH, coll_lt_K _ _ HN (meas_Klt _ Hz N IH 0)⟩
    | RFc C =>
      have HN : sz (meas N 0) < sz T :=
        lt_of_lt_of_le (box0_gt_g 1 _ _ (spec_pos' _ _ 0 (Fe_pos _))) HT
      have IH := ihN T (le_of_lt HN)
      exact ⟨trivial, IH, coll_lt_K _ _
        (lt_of_lt_of_le (β_lt _ _ (fun i => spec_pos' _ _ i (Fe_pos _)) (meas_pos N)) HT)
        (Klt_β _ _ Hz (meas_Klt _ Hz N IH))⟩
    | _ => exact ⟨(Hgen id).1, (Hgen id).2, trivial⟩
  | _ => intro _ _; trivial

/-- Rocq: `Analysis.HowardMeasure.Kmeas_below`. -/
theorem Kmeas_below (M : Term) (x : IN) (H : sz (meas M 0) ≤ sz x) : Kv (BS_denote (coll x.v)) (meas M) :=
  meas_Klt _ (coll_zcl x.v x.n) M (gens_below M x H)

/-! ## Numerals -/

/-- Rocq: `Analysis.HowardMeasure.one_lt_oexp_onat`. -/
theorem one_lt_oexp_onat (n : Nat) : sz oone < sz (oexp (onat (n + 1))) :=
  lt_of_le_of_lt oone_eq.le
    (lt_of_le_of_lt (pow_zero ω).ge
      (lt_of_lt_of_le (pow_lt_pow_right omega_gt1
        (lt_of_lt_of_le (ofNat_increasing (Nat.zero_lt_succ n)) (onat_eq (n + 1)).ge))
        (oexp_eq _).ge))

/-- Rocq: `Analysis.HowardMeasure.meas_Suc`. -/
theorem meas_Suc : meas Suc = ones := rfl

/-- Rocq: `Analysis.HowardMeasure.num_meas`. -/
theorem num_meas : ∀ n : Nat, sz (meas (num n) 0) < sz (oexp (onat (n + 1)))
  | 0 => one_lt_oexp_onat 0
  | n + 1 => by
    show sz (box 0 ones (meas (num n)) 0) < _
    rw [box_lo ones _ (Nat.le_refl 0), box_hi ones (meas (num n)) Nat.zero_lt_one]
    refine lt_of_lt_of_le (wm_increasing _ (y' := oexp (onat (n + 1)))
      (lt_of_le_of_lt (oadd_eq _ _).le (below_oexp _ (one_lt_oexp_onat n) (num_meas n)))) ?_
    refine le_trans (wm_oexp _ _).le (oexp_mono ?_)
    refine le_trans (oadd_eq _ _).le (le_trans (nadd_congr oone_eq (onat_eq _)).le ?_)
    refine le_trans (nadd_comm _ _).le (le_trans (nadd_succ2 _ _).le ?_)
    exact le_trans (succ_congruence (nadd_zero_r _)).le (onat_eq (n + 2)).ge

/-- Rocq: `Analysis.HowardMeasure.num_small`. -/
theorem num_small (n : Nat) : sz (meas (num n) 0) < sz (oexp oomega) :=
  lt_trans (num_meas n) (oexp_increasing (lt_of_le_of_lt (onat_eq _).le
    (lt_of_lt_of_le (index_lt ω ⟨n + 1⟩) oomega_eq.ge)))

/-! ## The vector of an application -/

/-- Rocq: `Analysis.HowardMeasure.decr`. -/
def Decr (m : Nat) (f g : ivec) : Prop := sz (g 0) < sz (f 0) ∧ ∀ i, i ≤ m → sz (g i) ≤ sz (f i)

/-- Rocq: `Analysis.HowardMeasure.decr_of_lt`. -/
theorem decr_of_lt {m : Nat} {f g : ivec} (h : ∀ i, i ≤ m → sz (g i) < sz (f i)) : Decr m f g :=
  ⟨h 0 (Nat.zero_le m), fun i hi => le_of_lt (h i hi)⟩

/-- Rocq: `Analysis.HowardMeasure.vspec_le_gen`. -/
theorem vspec_le_gen (k n j : Nat) : sz (vspec k n j) ≤ sz (gen k j) := by
  show sz (if j = k + 2 then onat (n + 1) else oone) ≤ sz (if j = k + 2 then oomega else oone)
  by_cases h : j = k + 2
  · rw [ite_eq_left h, ite_eq_left h]
    exact le_of_lt (lt_of_le_of_lt (onat_eq _).le (lt_of_lt_of_le (index_lt ω ⟨n + 1⟩) oomega_eq.ge))
  · rw [ite_eq_right h, ite_eq_right h]

/-- Rocq: `Analysis.HowardMeasure.meas_R_num`. -/
theorem meas_R_num (A C : Ty) {t : Term} {n : Nat} (h : isNum t = some n) :
    meas (app A (Rc C) t) = vspec (lev C) n := by
  show (match isNum t with
    | some n => vspec (lev C) n
    | none => box (lev A) (gen (lev C)) (meas t)) = _
  rw [h]

/-- Rocq: `Analysis.HowardMeasure.typing_ROc_arg`. -/
theorem typing_ROc_arg {Γ : List Ty} {A C : Ty} {N : Term} {T : Ty} (h : Typing Γ (app A (ROc C) N) T) :
    A = TO ∧ T = TAr C (TAr (GO C) C) := by
  obtain ⟨h, _⟩ := typing_app h
  cases h
  exact ⟨rfl, rfl⟩

/-- Rocq: `Analysis.HowardMeasure.typing_RFc_arg`. -/
theorem typing_RFc_arg {Γ : List Ty} {A C : Ty} {N : Term} {T : Ty} (h : Typing Γ (app A (RFc C) N) T) :
    A = TAr TN TO ∧ T = TAr C (TAr (GO C) (TAr TN C)) := by
  obtain ⟨h, _⟩ := typing_app h
  cases h
  exact ⟨rfl, rfl⟩

/-- Rocq: `Analysis.HowardMeasure.Fe_mono`. -/
theorem Fe_mono (x y : IN) (H : BS_denote (coll x.v) ≤ BS_denote (coll y.v)) : sz (Fe x) ≤ sz (Fe y) :=
  le_trans (I_Fe x).le (le_trans H (I_Fe y).ge)

/-- Rocq: `Analysis.HowardMeasure.meas_app_le`. -/
theorem meas_app_le {Γ : List Ty} {A : Ty} {M N : Term} {T : Ty} (HT : Typing Γ (app A M N) T) (j : Nat) :
    sz (meas (app A M N) j) ≤ sz (box (lev A) (meas M) (meas N) j) := by
  cases M with
  | Rc C =>
    show sz ((match isNum N with
      | some n => vspec (lev C) n
      | none => box (lev A) (gen (lev C)) (meas N)) j) ≤ _
    cases isNum N with
    | some n => exact le_trans (vspec_le_gen _ _ _) (box_ge_f _ _ _ _)
    | none => exact le_refl _
  | ROc C =>
    obtain ⟨rfl, _⟩ := typing_ROc_arg HT
    exact box_mono_all 1 (fun i => spec_mono _ (le_of_lt (Fe_lt_Ωe _)) i) (fun _ => le_refl _) j
  | RFc C =>
    obtain ⟨rfl, _⟩ := typing_RFc_arg HT
    exact box_mono_all 1 (fun i => spec_mono _ (le_of_lt (Fe_lt_Ωe _)) i) (fun _ => le_refl _) j
  | _ => exact le_refl _

/-- Rocq: `Analysis.HowardMeasure.step_not_special`. -/
theorem step_not_special {M M' : Term} (h : Step M M') : ¬ special M := by
  intro Hs
  cases M <;> first | exact Hs | cases h

/-- Rocq: `Analysis.HowardMeasure.typed_fun_not_special`. -/
theorem typed_fun_not_special {Γ : List Ty} {f : Term} (H : Typing Γ f (TAr TN TO)) : ¬ special f := by
  intro Hs
  cases f <;> first | exact Hs | cases H

/-- Rocq: `Analysis.HowardMeasure.lev_rec_step`. -/
theorem lev_rec_step (C : Ty) : lev (TAr TN (TAr C C)) = lev C + 1 := by
  have h : lev (TAr C C) = lev C + 1 := nmax_l (Nat.le_succ _)
  show Nat.max (lev TN + 1) (lev (TAr C C)) = _
  rw [h]
  exact nmax_r (Nat.succ_le_succ (Nat.zero_le _))

/-- The collapse of an entry decreases with the entry. Rocq: `Analysis.HowardMeasure.Fe_lt_meas`. -/
theorem Fe_lt_meas (M : Term) (x : IN) (H : sz (meas M 0) < sz x) : sz (Fe (meas M 0)) ≤ sz (Fe x) :=
  Fe_mono _ _ (le_of_lt (coll_lt_K _ x H (Kmeas_below M x (le_of_lt H) 0)))

/-- Rocq: `Analysis.HowardMeasure.meas_ROc`. -/
theorem meas_ROc (A C : Ty) (N : Term) :
    meas (app A (ROc C) N) = box 1 (spec (L_of C) (Fe (meas N 0))) (meas N) := rfl

/-- Rocq: `Analysis.HowardMeasure.meas_RFc`. -/
theorem meas_RFc (A C : Ty) (N : Term) :
    meas (app A (RFc C) N) = box 1 (spec (L_of C) (Fe (β (meas N)))) (meas N) := rfl

/-- A branch `f n` of a typed function lies below `β f`. -/
theorem fun_num_lt_β {Γ : List Ty} {f : Term} (hf : Typing Γ f (TAr TN TO)) (m : Nat) :
    sz (meas (app TN f (num m)) 0) < sz (β (meas f)) := by
  rw [meas_app TN (num m) (typed_fun_not_special hf)]
  show sz (box 0 (meas f) (meas (num m)) 0) < _
  rw [box_lo _ _ (Nat.le_refl 0), box_hi _ _ Nat.zero_lt_one]
  exact wm_increasing _ (lt_of_le_of_lt (oadd_eq _ _).le
    (lt_of_lt_of_le (nadd_increasing2 _ (num_small m)) (oadd_eq _ _).ge))

/-- The collapse at the unfolded `Rf f` lies below the one at `R^O (Sup f)`. -/
theorem Fe_β_lt_Sup (f : Term) : sz (Fe (β (meas f))) < sz (Fe (box 1 ones (meas f) 0)) := by
  have Hz : zcl (BS_denote (coll (box 1 ones (meas f) 0).v)) := coll_zcl _ (CN.n _)
  exact lt_of_le_of_lt (I_Fe _).le (lt_of_lt_of_le (coll_lt_K _ _
    (β_lt ones (meas f) ones_pos (meas_pos f))
    (Klt_β _ _ Hz (Kmeas_below f (box 1 ones (meas f) 0)
      (le_of_lt (box0_gt_g _ _ _ (ones_pos 0)))))) (I_Fe _).ge)

theorem lt_max_succ (a b : Nat) : a < Nat.max (a + 1) b :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self a) (Nat.le_max_left _ _)

/-! ## Every step decreases the vector -/

/-- Rocq: `Analysis.HowardMeasure.step_decreases`. -/
theorem step_decreases {M M' : Term} (h : Step M M') :
    ∀ {Γ : List Ty} {T : Ty}, Typing Γ M T → Decr (lev T) (meas M) (meas M') := by
  induction h with
  | K A B X Y a b =>
    intro Γ T hT
    obtain ⟨h1, _⟩ := typing_app hT
    obtain ⟨h1, _⟩ := typing_app h1
    cases h1
    refine decr_of_lt (fun i hi => ?_)
    show sz (meas a i) < sz (box (lev B) (box (lev A) ones (meas a)) (meas b) i)
    exact lt_of_lt_of_le (oadd_lt2 _ _ (ones_pos i))
      (le_trans (box_ge_sum ones (meas a) hi) (box_ge_f _ _ _ _))
  | S A B C X Y W a b c =>
    intro Γ T hT
    have hT' := subject_reduction (.S A B C X Y W a b c) hT
    obtain ⟨hl, hr⟩ := typing_app hT'
    obtain ⟨h1, _⟩ := typing_app hT
    obtain ⟨h1, _⟩ := typing_app h1
    obtain ⟨h1, _⟩ := typing_app h1
    cases h1
    refine decr_of_lt (fun i hi => ?_)
    refine lt_of_le_of_lt (le_trans (meas_app_le hT' i)
      (box_mono_all _ (meas_app_le hl) (meas_app_le hr) i)) ?_
    exact S_decrease (lev (TAr A (TAr B C))) (lev (TAr A B)) (lev A) (lev B) (lev C) ones
      (meas a) (meas b) (meas c) ones_pos (meas_pos a) (meas_pos b) (meas_pos c)
      (lt_max_succ _ _) (lt_max_succ _ _) (Nat.le_max_right _ _)
      (Nat.lt_of_lt_of_le (lt_max_succ _ _) (Nat.le_max_right _ _))
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) i hi
  | R0 C X Y W t a b ht =>
    intro Γ T hT
    obtain ⟨h1, _⟩ := typing_app hT
    obtain ⟨h1, _⟩ := typing_app h1
    obtain ⟨h1, _⟩ := typing_app h1
    cases h1
    refine decr_of_lt (fun i hi => ?_)
    show sz (meas a i) < sz (box (lev (TAr TN (TAr C C))) (box (lev C) (meas (app TN (Rc C) t))
      (meas a)) (meas b) i)
    rw [meas_R_num TN C ht]
    exact lt_of_lt_of_le (oadd_lt2 _ _ (vspec_pos _ _ i))
      (le_trans (box_ge_sum _ _ hi) (box_ge_f _ _ _ _))
  | RS C X Y W t n a b ht =>
    intro Γ T hT
    have hT' := subject_reduction (.RS C X Y W t n a b ht) hT
    obtain ⟨hl, _⟩ := typing_app hT'
    obtain ⟨h1, _⟩ := typing_app hT
    obtain ⟨h1, _⟩ := typing_app h1
    obtain ⟨h1, _⟩ := typing_app h1
    cases h1
    have Erhs : meas (app (TAr TN (TAr C C)) (app C (app TN (Rc C) t) a) b) =
        box (lev C + 1) (box (lev C) (vspec (lev C) (n + 1)) (meas a)) (meas b) := by
      show box (lev (TAr TN (TAr C C))) (box (lev C) (meas (app TN (Rc C) t)) (meas a)) (meas b) = _
      rw [meas_R_num TN C ht, lev_rec_step]
    have Erec : meas (app (TAr TN (TAr C C)) (app C (app TN (Rc C) (num n)) a) b) =
        box (lev C + 1) (box (lev C) (vspec (lev C) n) (meas a)) (meas b) := by
      show box (lev (TAr TN (TAr C C))) (box (lev C) (meas (app TN (Rc C) (num n))) (meas a))
        (meas b) = _
      rw [meas_R_num TN C (isNum_num n), lev_rec_step]
    rw [Erhs]
    refine decr_of_lt (fun i hi => ?_)
    refine lt_of_le_of_lt (le_trans (meas_app_le hT' i)
      (box_mono_all _ (meas_app_le hl) (fun j => by rw [Erec]) i)) ?_
    exact R_decrease (lev C) n (meas a) (meas b) (meas (num n)) (meas_pos a) (meas_pos b)
      (num_meas n) i hi
  | RO0 C X Y W a b =>
    intro Γ T hT
    obtain ⟨h1, _⟩ := typing_app hT
    obtain ⟨h1, _⟩ := typing_app h1
    obtain ⟨rfl, E⟩ := typing_ROc_arg h1
    cases E
    refine decr_of_lt (fun i hi => ?_)
    show sz (meas a i) < sz (box _ (box (lev C) (meas (app TO (ROc C) ZOc)) (meas a)) (meas b) i)
    exact lt_of_lt_of_le (oadd_lt2 _ _ (meas_pos _ i))
      (le_trans (box_ge_sum _ _ hi) (box_ge_f _ _ _ _))
  | ROS C X Y W V f a b =>
    intro Γ T hT
    obtain ⟨h1, hb⟩ := typing_app hT
    obtain ⟨h1, ha⟩ := typing_app h1
    obtain ⟨rfl, E⟩ := typing_ROc_arg h1
    cases E
    obtain ⟨_, HS⟩ := typing_app h1
    obtain ⟨HSup, hf⟩ := typing_app HS
    cases HSup
    have hFF := Fe_β_lt_Sup f
    have E1 : meas (rostep C f a b) = box (Nat.max 1 (lev C)) (meas (app (TAr TN TO) b f))
        (box (Nat.max 1 (lev C) + 1) (box (lev C)
          (box 1 (spec (Nat.max 1 (lev C) + 2) (Fe (β (meas f)))) (meas f)) (meas a)) (meas b)) := by
      show box (lev (TAr TN C)) (meas (app (TAr TN TO) b f)) (box (lev (GO C))
        (box (lev C) (box 1 (spec (L_of C) (Fe (β (meas f)))) (meas f)) (meas a)) (meas b)) = _
      rw [lev_GO]; rfl
    have E2 : meas (app (GO C) (app C (app TO (ROc C) (app (TAr TN TO) Supc f)) a) b) =
        box (Nat.max 1 (lev C) + 1) (box (lev C) (box 1 (spec (Nat.max 1 (lev C) + 2)
          (Fe (box 1 ones (meas f) 0))) (box 1 ones (meas f))) (meas a)) (meas b) := by
      show box (lev (GO C)) (box (lev C) (box 1 (spec (L_of C) (Fe (box 1 ones (meas f) 0)))
        (box 1 ones (meas f))) (meas a)) (meas b) = _
      rw [lev_GO]; rfl
    rw [E1, E2]
    refine decr_of_lt fun i hi => ?_
    have Hbf : ∀ j, sz (meas (app (TAr TN TO) b f) j) ≤ sz (box 1 (meas b) (meas f) j) :=
      meas_app_le (.app _ _ _ _ hb hf)
    have Hle := box_mono_all (cX := IX) (Nat.max 1 (lev C)) Hbf
      (fun j => le_refl (sz (box (Nat.max 1 (lev C) + 1) (box (lev C)
        (box 1 (spec (Nat.max 1 (lev C) + 2) (Fe (β (meas f)))) (meas f)) (meas a)) (meas b) j))) i
    have Hdec := ROS_decrease (cX := IX) (lev C) (Nat.max 1 (lev C)) (Fe (box 1 ones (meas f) 0)) (Fe (β (meas f)))
      (meas a) (meas b) (meas f) (Nat.le_max_left _ _) (Nat.le_max_right _ _) (meas_pos a) (meas_pos b)
      (meas_pos f) (Fe_pos _) hFF i (Nat.le_trans hi (Nat.le_max_right _ _))
    exact lt_of_le_of_lt Hle Hdec
  | RF C X Y W U f a b n m hm =>
    intro Γ T hT
    obtain ⟨h1, _⟩ := typing_app hT
    obtain ⟨h1, _⟩ := typing_app h1
    obtain ⟨h1, _⟩ := typing_app h1
    obtain ⟨rfl, E⟩ := typing_RFc_arg h1
    cases E
    obtain ⟨_, hf⟩ := typing_app h1
    have En := isNum_spec n m hm
    subst En
    have Hfn : meas (app TN f (num m)) = box 0 (meas f) (meas (num m)) :=
      meas_app TN (num m) (typed_fun_not_special hf)
    have Hlt := fun_num_lt_β hf m
    have HFF : sz (Fe (meas (app TN f (num m)) 0)) < sz (Fe (β (meas f))) :=
      lt_of_le_of_lt (I_Fe _).le (lt_of_lt_of_le (coll_lt_K _ _ Hlt
        (Kmeas_below _ _ (le_of_lt Hlt) 0)) (I_Fe _).ge)
    rw [Hfn] at HFF
    have E1 : meas (roapp C (app TN f (num m)) a b) =
        box (Nat.max 1 (lev C) + 1) (box (lev C) (box 1 (spec (Nat.max 1 (lev C) + 2)
          (Fe (box 0 (meas f) (meas (num m)) 0))) (box 0 (meas f) (meas (num m)))) (meas a)) (meas b) := by
      show box (lev (GO C)) (box (lev C) (box 1 (spec (L_of C) (Fe (meas (app TN f (num m)) 0)))
        (meas (app TN f (num m)))) (meas a)) (meas b) = _
      rw [Hfn, lev_GO]; rfl
    have E2 : meas (app TN (app (GO C) (app C (app (TAr TN TO) (RFc C) f) a) b) (num m)) =
        box 0 (box (Nat.max 1 (lev C) + 1) (box (lev C) (box 1 (spec (Nat.max 1 (lev C) + 2)
          (Fe (β (meas f)))) (meas f)) (meas a)) (meas b)) (meas (num m)) := by
      show box (lev TN) (box (lev (GO C)) (box (lev C) (box 1 (spec (L_of C) (Fe (β (meas f))))
        (meas f)) (meas a)) (meas b)) (meas (num m)) = _
      rw [lev_GO]; rfl
    rw [E1, E2]
    refine decr_of_lt fun i hi => ?_
    exact RF_decrease (lev C) (Nat.max 1 (lev C)) _ _ (meas a) (meas b) (meas f) (meas (num m))
      (Nat.le_max_left _ _) (Nat.le_max_right _ _) (meas_pos a) (meas_pos b) (meas_pos f)
      (meas_pos _) (Fe_pos _) HFF i (Nat.le_trans hi (Nat.le_max_right _ _))
  | P1 A B C D X Y Z a b =>
    intro Γ T hT
    obtain ⟨h1, hp⟩ := typing_app hT
    cases h1
    obtain ⟨h2, _⟩ := typing_app hp
    obtain ⟨h3, _⟩ := typing_app h2
    cases h3
    refine decr_of_lt (fun i hi => ?_)
    show sz (meas a i) < sz (box (lev (TPr A B)) ones
      (box (lev B) (box (lev A) ones (meas a)) (meas b)) i)
    exact lt_of_lt_of_le (oadd_lt2 (ones i) (meas a i) (ones_pos i))
      (le_trans (oadd_mono (le_refl _) (le_trans (oadd_le2 _ _)
          (le_trans (box_ge_sum ones (meas a) hi) (box_ge_f _ _ _ _))))
        (box_ge_sum _ _ (Nat.le_trans hi (Nat.le_max_left _ _))))
  | P2 A B C D X Y Z a b =>
    intro Γ T hT
    obtain ⟨h1, hp⟩ := typing_app hT
    cases h1
    obtain ⟨h2, _⟩ := typing_app hp
    obtain ⟨h3, _⟩ := typing_app h2
    cases h3
    refine decr_of_lt (fun i hi => ?_)
    show sz (meas b i) < sz (box (lev (TPr A B)) ones
      (box (lev B) (box (lev A) ones (meas a)) (meas b)) i)
    exact lt_of_lt_of_le (oadd_lt2 (ones i) (meas b i) (ones_pos i))
      (le_trans (oadd_mono (le_refl _) (le_trans (oadd_le2 _ _) (box_ge_sum _ (meas b) hi)))
        (box_ge_sum _ _ (Nat.le_trans hi (Nat.le_max_right _ _))))
  | l A0 M M' N hs ih =>
    intro Γ T hT
    obtain ⟨hM, hN⟩ := typing_app hT
    obtain ⟨IH0, IHle⟩ := ih hM
    have HT' : Typing Γ (app A0 M' N) T := .app _ _ _ _ (subject_reduction hs hM) hN
    rw [meas_app A0 N (step_not_special hs)]
    have hnm : lev A0 < lev (TAr A0 T) := lt_max_succ _ _
    exact ⟨lt_of_le_of_lt (meas_app_le HT' 0)
        (box_lt0 hnm IHle (fun _ _ => le_refl _) (.inl IH0)),
      fun i hi => le_trans (meas_app_le HT' i)
        (box_mono hnm IHle (fun _ _ => le_refl _) i (Nat.le_trans hi (Nat.le_max_right _ _)))⟩
  | r A0 M N N' hs ih =>
    intro Γ T hT
    obtain ⟨hM, hN⟩ := typing_app hT
    obtain ⟨IH0, IHle⟩ := ih hN
    have HT' : Typing Γ (app A0 M N') T := .app _ _ _ _ hM (subject_reduction hs hN)
    have hn : isNum N = none := by
      cases e : isNum N with
      | none => rfl
      | some k => rw [isNum_spec N k e] at hs; exact (num_normal k _ hs).elim
    have generic : meas (app A0 M N) = box (lev A0) (meas M) (meas N) →
        Decr (lev T) (meas (app A0 M N)) (meas (app A0 M N')) := fun Heq => by
      rw [Heq]
      have hnm : lev A0 < lev (TAr A0 T) := lt_max_succ _ _
      exact ⟨lt_of_le_of_lt (meas_app_le HT' 0)
          (box_lt0 hnm (fun _ _ => le_refl _) IHle (.inr IH0)),
        fun i hi => le_trans (meas_app_le HT' i)
          (box_mono hnm (fun _ _ => le_refl _) IHle i (Nat.le_trans hi (Nat.le_max_right _ _)))⟩
    cases M with
    | Rc C => exact generic (meas_R_none A0 C hn)
    | ROc C =>
      obtain ⟨rfl, rfl⟩ := typing_ROc_arg hT
      have HF : sz (Fe (meas N' 0)) ≤ sz (Fe (meas N 0)) := Fe_lt_meas N' _ IH0
      rw [meas_ROc, meas_ROc]
      exact ⟨box_lt0 (m := 2) (Nat.lt_succ_self 1) (fun j _ => spec_mono _ HF j)
          (fun j hj => IHle j hj) (.inr IH0),
        fun i _ => box_mono (m := Nat.max i 2)
          (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_max_right _ _))
          (fun j _ => spec_mono _ HF j) (fun j hj => IHle j hj) i (Nat.le_max_left _ _)⟩
    | RFc C =>
      obtain ⟨rfl, rfl⟩ := typing_RFc_arg hT
      have Hβ : sz (β (meas N')) < sz (β (meas N)) := β_lt_mono _ _ IH0 (IHle 1 (Nat.le_refl 1))
      have HF : sz (Fe (β (meas N'))) ≤ sz (Fe (β (meas N))) :=
        Fe_mono _ _ (le_of_lt (coll_lt_K _ _ Hβ (Klt_β _ _ (coll_zcl _ (β (meas N)).n)
          (Kmeas_below N' (β (meas N)) (le_of_lt (lt_of_lt_of_le IH0 (β_ge0 _)))))))
      rw [meas_RFc, meas_RFc]
      exact ⟨box_lt0 (m := 2) (Nat.lt_succ_self 1) (fun j _ => spec_mono _ HF j)
          (fun j hj => IHle j hj) (.inr IH0),
        fun i _ => box_mono (m := Nat.max i 2)
          (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_max_right _ _))
          (fun j _ => spec_mono _ HF j) (fun j hj => IHle j hj) i (Nat.le_max_left _ _)⟩
    | _ => exact generic rfl

/-! ## Strong normalization below the Bachmann–Howard ordinal -/

/-- The ordinal of a term: the collapse of the level-0 entry of its vector.
Rocq: `Analysis.HowardMeasure.μ`. -/
def μ (M : Term) : Ordinal.{0} := BS_denote (coll (meas M 0).v)

/-- Rocq: `Analysis.HowardMeasure.μ_decreases`. -/
theorem μ_decreases {Γ : List Ty} {M M' : Term} {A : Ty} (hs : Step M M') (HT : Typing Γ M A) :
    μ M' < μ M :=
  have H0 := (step_decreases hs HT).1
  coll_lt_K _ _ H0 (Kmeas_below M' (meas M 0) (le_of_lt H0) 0)

/-- Rocq: `Analysis.HowardMeasure.μ_star`. -/
theorem μ_star {M M' : Term} {A : Ty} (h : Star M M') (HT : Typing [] M A) : μ M' ≤ μ M := by
  induction h with
  | refl => exact le_refl _
  | step _ _ _ hs _ ih => exact le_trans (ih (subject_reduction hs HT)) (le_of_lt (μ_decreases hs HT))

/-- Rocq: `Analysis.HowardMeasure.typed_SN`. -/
theorem typed_SN {Γ : List Ty} {M : Term} {A : Ty} (h : Typing Γ M A) : SN M := by
  have key : ∀ x : Ordinal.{0}, ∀ (M : Term) (A : Ty), Typing Γ M A → μ M ≤ x → SN M := by
    intro x
    induction x using lt_wf.induction with
    | _ x ih =>
      intro M A hM hx
      refine Acc.intro M (fun M' hs => ?_)
      exact ih _ (lt_of_lt_of_le (μ_decreases hs hM) hx) M' A (subject_reduction hs hM) (le_refl _)
  exact key _ M A h (le_refl _)

/-- The ordinal of every term is a normal notation. Rocq: `Analysis.HowardMeasure.μ_nf`. -/
theorem μ_nf (M : Term) : BS_nf (coll (meas M 0).v) :=
  have Hz := coll_zcl (meas M 0).v (meas M 0).n
  coll_nf _ (meas M 0).n (Klt_nadd _ Ωi _ Hz Ωi_nf (meas M 0).n (Klt_Ωe _ Hz)
    (Kmeas_below M (meas M 0) (le_refl _) 0))

/-- Rocq: `Analysis.HowardMeasure.μ_below_BHO`. -/
theorem μ_below_BHO (M : Term) : μ M < BachmannHoward :=
  lt_of_lt_of_le (BNotation_bounded.1 _ (μ_nf M)) BHO1_BachmannHoward.le

/-- Every closed term of type `N` evaluates to a unique numeral.
Rocq: `Analysis.HowardMeasure.T_value`. -/
theorem T_value {M : Term} (h : Typing [] M TN) : ∃ n, Star M (num n) ∧ ∀ m, Star M (num m) → m = n :=
  T_value_of_SN (typed_SN h) h

/-- Every closed term of type `O` evaluates to a constructor.
Rocq: `Analysis.HowardMeasure.O_value`. -/
theorem O_value {M : Term} (h : Typing [] M TO) :
    Star M ZOc ∨ ∃ V f, Star M (app V Supc f) ∧ Typing [] f (TAr TN TO) :=
  O_value_of_SN (typed_SN h) h

/-! ## Heights of trees -/

/-- Rocq: `Analysis.HowardMeasure.μ_branch`. -/
theorem μ_branch (V : Ty) (f : Term) (n : Nat) (HS : Typing [] (app V Supc f) TO) :
    μ (app TN f (num n)) < μ (app V Supc f) := by
  obtain ⟨HSup, hf⟩ := typing_app HS
  cases HSup
  have Hlt : sz (meas (app TN f (num n)) 0) < sz (meas (app (TAr TN TO) Supc f) 0) :=
    lt_trans (fun_num_lt_β hf n) (β_lt ones (meas f) ones_pos (meas_pos f))
  exact coll_lt_K _ _ Hlt (Kmeas_below _ _ (le_of_lt Hlt) 0)

/-- Rocq: `Analysis.HowardMeasure.term_height_le_μ`. -/
theorem term_height_le_μ {M : Term} (HM : Typing [] M TO) : term_height M ≤ μ M := by
  have key : ∀ x : Ordinal.{0}, ∀ M, Typing [] M TO → μ M ≤ x → term_height M ≤ μ M := by
    intro x
    induction x using lt_wf.induction with
    | _ x IH =>
      intro M HM hx
      rcases O_value HM with Hz | ⟨V, f, Hs, Hf⟩
      · rw [← term_height_star Hz HM, term_height_ZO]; exact zero_least _
      · have HS : Typing [] (app V Supc f) TO := star_typing Hs HM
        rw [← term_height_star Hs HM]
        refine le_trans (term_height_Sup V Hf).le (le_trans ?_ (μ_star Hs HM))
        refine le_intro fun n => ?_
        have Hb := μ_branch V f n HS
        have Hx : μ (app TN f (num n)) < x := lt_of_lt_of_le Hb (le_trans (μ_star Hs HM) hx)
        exact lt_of_le_of_lt (IH _ Hx _ (.app _ _ _ _ Hf (typing_num _ n)) (le_refl _)) Hb
  exact key _ M HM (le_refl _)

/-- Howard's bound: every closed term of type `O` denotes a tree of height below
the Bachmann–Howard ordinal. Rocq: `Analysis.HowardMeasure.height_below_BHO`. -/
theorem height_below_BHO {M : Term} (H : Typing [] M TO) : term_height M < BachmannHoward :=
  lt_of_le_of_lt (term_height_le_μ H) (μ_below_BHO M)

/-- Rocq: `Analysis.HowardMeasure.Hts_le_BHO`. -/
theorem Hts_le_BHO : Hts ≤ BachmannHoward := Hts_least _ fun _ H => height_below_BHO H

end ConstructiveOrdinals.SystemTO
