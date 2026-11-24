import ConstructiveOrdinals.Notation.CantorProduct
import ConstructiveOrdinals.NaturalExp

/-!
# Howard's vectors over any Cantor notation system

Port of `Ordinal/Analysis/HowardVectors.v`.

Howard's assignment for T (`SystemTCL`) gives each term a vector of ordinals,
one per type level, combined by `box n f g`: above level `n` the function's
vector, at level `i ≤ n` the value `ω^(box (i+1)) ⊗ (f i ⊕ g i)`. This file
develops that machinery for the notations of an arbitrary Cantor notation
system (`HasCantorDecomposition`): natural sums, and products by powers of ω,
computed on notations. The order laws of `ω^w ⊗ y` come from comparing Cantor
normal forms term by term (`shift_aux`), so no interpolants and no excluded
middle are needed.

On top of the toolkit, the combinatorial lemmas of the assignment: the
combinator `S` (`S_decrease`) and the recursor on `N` (`R_decrease`) of
`SystemTCL`, and the two recursion steps on tree ordinals of T_O
(`ROS_decrease`, `RF_decrease`).

Lean notes:

- Rocq's section variables `Ca cf cP cX` are `α cf cP cX`. Definitions take
  the decomposition `cX` explicitly, lemmas implicitly.
- `CN` carries the denotation `cf` as a parameter, so that the canonical
  structure `CNo` becomes the instance `Sized (CN cf cP)`.
- Arithmetic on levels is done by hand, since `omega` uses `propext`; list
  lemmas are proved by direct induction for the same reason.
- `ROS_decrease` and `RF_decrease` are proved through lemmas over abstract
  vectors (`ROS_core`, `RF_core`), in place of Rocq's `set`.
-/

namespace ConstructiveOrdinals.HowardVectors

open Ordinal NaturalProduct NaturalExp CantorDecomposition CantorProduct

/-! ## Notations and their arithmetic -/

/-- Normal notations of a Cantor system. Rocq: `Analysis.HowardVectors.CN`. -/
structure CN {α : Type} (cf : α → Ordinal.{0}) (cP : α → Prop) : Type where
  /-- The notation. Rocq field `cv`. -/
  v : α
  /-- It is normal. Rocq field `cn`. -/
  n : cP v

/-- A vector assigns a notation to each type level.
Rocq: `Analysis.HowardVectors.vec`. -/
abbrev vec {α : Type} (cf : α → Ordinal.{0}) (cP : α → Prop) : Type := Nat → CN cf cP

section howard_vectors

variable {α : Type} {cf : α → Ordinal.{0}} {cP : α → Prop}

/-- Rocq: `Analysis.HowardVectors.CN_denote`. -/
def CN.denote (x : CN cf cP) : Ordinal.{0} := cf x.v

/-- Rocq: `Analysis.HowardVectors.CNo`. -/
instance instSizedCN : Sized (CN cf cP) := ⟨CN.denote⟩

/-- Rocq: `Analysis.HowardVectors.CN_complete`. -/
theorem CN_complete (cX : HasCantorDecomposition cf cP) (x : CN cf cP) : Complete (sz x) :=
  cX.complete x.v

/-- Rocq: `Analysis.HowardVectors.single_ordered`. -/
theorem single_ordered (a : α) : CantorOrdered cf [a] := ⟨trivial, trivial⟩

variable (cX : HasCantorDecomposition cf cP)

/-- Rocq: `Analysis.HowardVectors.oadd`. -/
def oadd (x y : CN cf cP) : CN cf cP :=
  ⟨cantorNadd cX x.v y.v, (cantor_nadd_correct cX _ _ x.n y.n).1⟩
/-- Rocq: `Analysis.HowardVectors.oexp`. -/
def oexp (x : CN cf cP) : CN cf cP :=
  ⟨cX.recompose [x.v], (cX.recompose_correct [x.v] ⟨x.n, trivial⟩ (single_ordered x.v)).1⟩
/-- Rocq: `Analysis.HowardVectors.omul`. -/
def omul (x y : CN cf cP) : CN cf cP :=
  ⟨cantorNmul cX x.v y.v, (cantor_nmul_correct cX _ _ x.n y.n).1⟩
/-- Rocq: `Analysis.HowardVectors.ozero`. -/
def ozero : CN cf cP := ⟨cantorZero cX, (cantor_zero_reflects cX).2⟩
/-- Rocq: `Analysis.HowardVectors.oone`. -/
def oone : CN cf cP := oexp cX (ozero cX)
/-- Rocq: `Analysis.HowardVectors.onat`. -/
def onat : Nat → CN cf cP
  | 0 => ozero cX
  | n + 1 => oadd cX (onat n) (oone cX)
/-- Rocq: `Analysis.HowardVectors.oomega`. -/
def oomega : CN cf cP := oexp cX (oone cX)

set_option hygiene false
local infixr:65 " ⊕' " => oadd cX
set_option hygiene true

variable {cX}

/-- Rocq: `Analysis.HowardVectors.oadd_eq`. -/
theorem oadd_eq (x y : CN cf cP) : sz (x ⊕' y) ≈ sz x ♯ sz y := (cantor_nadd_correct cX _ _ x.n y.n).2

/-- Rocq: `Analysis.HowardVectors.oexp_eq`. -/
theorem oexp_eq (x : CN cf cP) : sz (oexp cX x) ≈ ω ^ sz x :=
  equiv_trans (equiv_symm (cX.recompose_correct [x.v] ⟨x.n, trivial⟩ (single_ordered x.v)).2)
    (add_zero _)

/-- Rocq: `Analysis.HowardVectors.ozero_eq`. -/
theorem ozero_eq : sz (ozero cX) ≈ 0 := equiv_symm (cantor_zero_reflects cX).1

/-- Rocq: `Analysis.HowardVectors.oone_eq`. -/
theorem oone_eq : sz (oone cX) ≈ 1 :=
  equiv_trans (oexp_eq _) (equiv_trans (pow_congr (equiv_refl ω) ozero_eq) (pow_zero ω))

/-- Rocq: `Analysis.HowardVectors.onat_eq`. -/
theorem onat_eq : ∀ n : Nat, sz (onat cX n) ≈ ofNat n
  | 0 => ozero_eq
  | n + 1 =>
    equiv_trans (oadd_eq (onat cX n) (oone cX))
      (equiv_trans (nadd_congr (onat_eq n) oone_eq)
        (equiv_trans (nadd_succ2 _ _) (succ_congruence (nadd_zero_r _))))

/-- Rocq: `Analysis.HowardVectors.oomega_eq`. -/
theorem oomega_eq : sz (oomega cX) ≈ ω :=
  equiv_trans (oexp_eq _) (equiv_trans (pow_congr (equiv_refl ω) oone_eq) (pow_one' omega_gt0))

/-! ### Comparing Cantor normal forms shifted by an exponent -/

variable (cX) in
/-- Rocq: `Analysis.HowardVectors.shiftL`. -/
def shiftL (w : α) (xs : List α) : List α := xs.map (cantorNadd cX w)

/-- Rocq: `Analysis.HowardVectors.f_shift`. -/
theorem f_shift {w x : α} (hw : cP w) (hx : cP x) : cf (cantorNadd cX w x) ≈ cf w ♯ cf x :=
  (cantor_nadd_correct cX _ _ hw hx).2

/-- Rocq: `Analysis.HowardVectors.shiftL_each`. -/
theorem shiftL_each {w : α} (hw : cP w) : ∀ xs : List α, Each cP xs → Each cP (shiftL cX w xs)
  | [], _ => trivial
  | _ :: xs, ⟨hx, hxs⟩ => ⟨(cantor_nadd_correct cX _ _ hw hx).1, shiftL_each hw xs hxs⟩

/-- Rocq: `Analysis.HowardVectors.shiftL_ordered`. -/
theorem shiftL_ordered {w : α} (hw : cP w) :
    ∀ xs : List α, Each cP xs → CantorOrdered cf xs → CantorOrdered cf (shiftL cX w xs)
  | [], _, _ => trivial
  | [_], _, _ => ⟨trivial, trivial⟩
  | _ :: x₂ :: xs, ⟨hx₁, hx₂, hxs⟩, ⟨ho₁, ho₂⟩ =>
    ⟨le_trans (f_shift hw hx₂).le
        (le_trans (nadd_le_nadd (le_refl _) ho₁) (f_shift hw hx₁).ge),
      shiftL_ordered hw (x₂ :: xs) ⟨hx₂, hxs⟩ ho₂⟩

/-- Rocq: `Analysis.HowardVectors.V_pos_cons`. -/
theorem V_pos_cons (x : α) (xs : List α) : 0 < V ((x :: xs).map cf) :=
  lt_of_lt_of_le (pow_pos ω _) (nadd_le1 _ _)

/-- Rocq: `Analysis.HowardVectors.each_In'`. -/
theorem each_In' (Q : α → Prop) (xs : List α) (x : α) (h : Each Q xs) (hx : x ∈ xs) : Q x :=
  each_in xs x h hx

/-- Rocq: `Analysis.HowardVectors.head_bound`. -/
theorem head_bound {w x : α} {xs : List α} (hw : cP w) (hxs : Each cP (x :: xs))
    (ho : CantorOrdered cf (x :: xs)) :
    ∀ z, z ∈ shiftL cX w (x :: xs) → cf z ≤ cf (cantorNadd cX w x) := by
  have key : ∀ ys : List α, (∀ y, y ∈ ys → cP y ∧ cf y ≤ cf x) →
      ∀ z, z ∈ shiftL cX w ys → cf z ≤ cf (cantorNadd cX w x) := by
    intro ys
    induction ys with
    | nil => intro _ z hz; change z ∈ ([] : List α) at hz; nomatch hz
    | cons y ys ih =>
      intro h z hz
      change z ∈ cantorNadd cX w y :: shiftL cX w ys at hz
      cases hz with
      | head =>
        obtain ⟨hy, hle⟩ := h y (.head _)
        exact le_trans (f_shift hw hy).le
          (le_trans (nadd_le_nadd (le_refl _) hle) (f_shift hw hxs.1).ge)
      | tail _ hz => exact ih (fun y' hy' => h y' (.tail _ hy')) z hz
  exact key (x :: xs) (fun y hy => ⟨each_in _ _ hxs hy, ordered_head_le cf xs x ho y hy⟩)

/-- Shifting by `ω^w` preserves the order of Cantor normal forms.
Rocq: `Analysis.HowardVectors.shift_aux`. -/
theorem shift_aux {w : α} (hw : cP w) : ∀ xs ys : List α, Each cP xs → Each cP ys →
    CantorOrdered cf xs → CantorOrdered cf ys →
    (V (xs.map cf) ≤ V (ys.map cf) → V ((shiftL cX w xs).map cf) ≤ V ((shiftL cX w ys).map cf)) ∧
    (V (xs.map cf) < V (ys.map cf) → V ((shiftL cX w xs).map cf) < V ((shiftL cX w ys).map cf))
  | [], [], _, _, _, _ => ⟨fun _ => zero_least _, fun h => (lt_irrefl 0 h).elim⟩
  | [], y :: ys, _, _, _, _ =>
    ⟨fun _ => zero_least _, fun _ => V_pos_cons (cantorNadd cX w y) (shiftL cX w ys)⟩
  | x :: xs, [], _, _, _, _ =>
    have hc : ¬ V ((x :: xs).map cf) ≤ 0 := fun h => lt_irrefl 0 (lt_of_lt_of_le (V_pos_cons x xs) h)
    ⟨fun h => (hc h).elim, fun h => (hc (le_of_lt h)).elim⟩
  | x :: xs, y :: ys, ⟨hx, hxs⟩, ⟨hy, hys⟩, hox, hoy => by
    have IH := shift_aux hw xs ys hxs hys hox.2 hoy.2
    have hc := cX.compare_correct x y hx hy
    revert hc
    cases cX.compare x y with
    | lt =>
      intro hc
      have Hlt : V ((shiftL cX w (x :: xs)).map cf) < V ((shiftL cX w (y :: ys)).map cf) :=
        lt_of_lt_of_le
          (V_below_power cf (shiftL cX w (x :: xs)) (cf (cantorNadd cX w x)) (cf (cantorNadd cX w y))
            (head_bound hw ⟨hx, hxs⟩ hox)
            (lt_of_le_of_lt (f_shift hw hx).le
              (lt_of_lt_of_le (nadd_increasing2 _ hc) (f_shift hw hy).ge))
            (cX.complete _))
          (nadd_le1 _ _)
      exact ⟨fun _ => le_of_lt Hlt, fun _ => Hlt⟩
    | eq =>
      intro hc
      have Hh : ω ^ cf (cantorNadd cX w x) ≈ ω ^ cf (cantorNadd cX w y) :=
        pow_congr (equiv_refl ω) (equiv_trans (f_shift hw hx)
          (equiv_trans (nadd_congr (equiv_refl _) hc) (equiv_symm (f_shift hw hy))))
      have hp : ω ^ cf y ≤ ω ^ cf x := (pow_congr (equiv_refl ω) hc).ge
      refine ⟨fun h => nadd_le_nadd Hh.le (IH.1 ?_), fun h =>
        lt_of_le_of_lt (nadd_le_nadd Hh.le (le_refl _)) (nadd_increasing2 _ (IH.2 ?_))⟩
      · exact nadd_cancel_le (z := ω ^ cf x) (le_trans (nadd_comm _ _).le
          (le_trans h (le_trans (nadd_le_nadd hp (le_refl _)) (nadd_comm _ _).le)))
      · exact nadd_cancel _ _ (ω ^ cf x) (lt_of_le_of_lt (nadd_comm _ _).le
          (lt_of_lt_of_le h (le_trans (nadd_le_nadd hp (le_refl _)) (nadd_comm _ _).le)))
    | gt =>
      intro hc
      have Hlt : V ((y :: ys).map cf) < V ((x :: xs).map cf) :=
        lt_of_lt_of_le (V_below_power cf (y :: ys) (cf y) (cf x) (ordered_head_le cf ys y hoy) hc
          (cX.complete x)) (nadd_le1 _ _)
      exact ⟨fun h => (lt_irrefl _ (lt_of_le_of_lt h Hlt)).elim,
        fun h => (lt_irrefl _ (lt_trans h Hlt)).elim⟩

/-! ### Products by powers of ω -/

variable (cX) in
/-- `ω^w ⊗ y`. Rocq: `Analysis.HowardVectors.wm`. -/
def wm (w y : CN cf cP) : CN cf cP := omul cX (oexp cX w) y

variable (cX) in
/-- Rocq: `Analysis.HowardVectors.dec`. -/
def dec (x : CN cf cP) : List α := cX.decompose x.v

/-- Rocq: `Analysis.HowardVectors.dec_each`. -/
theorem dec_each (x : CN cf cP) : Each cP (dec cX x) := (cX.decompose_correct x.v x.n).1

/-- Rocq: `Analysis.HowardVectors.dec_ordered`. -/
theorem dec_ordered (x : CN cf cP) : CantorOrdered cf (dec cX x) := (cX.decompose_correct x.v x.n).2.1

/-- Rocq: `Analysis.HowardVectors.dec_V`. -/
theorem dec_V (x : CN cf cP) : sz x ≈ V ((dec cX x).map cf) := dec_value cX x.v x.n

/-- Rocq: `Analysis.HowardVectors.dec_oexp`. -/
theorem dec_oexp (w : CN cf cP) : Forall₂ (· ≈ ·) ((dec cX (oexp cX w)).map cf) [sz w] :=
  cantor_nadd_unique cX (dec cX (oexp cX w)) [w.v] (dec_each _) ⟨w.n, trivial⟩ (dec_ordered _)
    (single_ordered _)
    (equiv_trans (equiv_symm (dec_V _)) (equiv_trans (oexp_eq w) (equiv_symm (nadd_zero_r _))))

theorem V_shift_terms {w : α} (hw : cP w) (a : Ordinal.{0}) (ha : a ≈ cf w) :
    ∀ ys : List α, Each cP ys →
      V (cnfProd [a] (ys.map cf)) ≈ V ((shiftL cX w ys).map cf)
  | [], _ => equiv_refl _
  | _ :: ys, ⟨hy, hys⟩ =>
    nadd_congr (pow_congr (equiv_refl ω)
        (equiv_trans (nadd_congr ha (equiv_refl _)) (equiv_symm (f_shift hw hy))))
      (V_shift_terms hw a ha ys hys)

/-- The terms of `ω^w ⊗ y` are those of `y`, shifted by `w`.
Rocq: `Analysis.HowardVectors.wm_sem`. -/
theorem wm_sem (w y : CN cf cP) : sz (wm cX w y) ≈ V ((shiftL cX w.v (dec cX y)).map cf) := by
  refine equiv_trans (cantor_nmul_correct cX _ _ (oexp cX w).n y.n).2 ?_
  show V (cnfProd ((dec cX (oexp cX w)).map cf) ((dec cX y).map cf)) ≈ _
  have h2 := dec_oexp (cX := cX) w
  generalize (dec cX (oexp cX w)).map cf = L at h2 ⊢
  cases h2 with
  | cons ha hl =>
    cases hl
    exact V_shift_terms w.n _ ha (dec cX y) (dec_each y)

/-- Rocq: `Analysis.HowardVectors.wm_mono_r`. -/
theorem wm_mono_r (w : CN cf cP) {y y' : CN cf cP} (h : sz y ≤ sz y') :
    sz (wm cX w y) ≤ sz (wm cX w y') :=
  le_trans (wm_sem w y).le (le_trans
    ((shift_aux w.n _ _ (dec_each y) (dec_each y') (dec_ordered y) (dec_ordered y')).1
      (le_trans (dec_V y).ge (le_trans h (dec_V y').le))) (wm_sem w y').ge)

/-- Rocq: `Analysis.HowardVectors.wm_increasing`. -/
theorem wm_increasing (w : CN cf cP) {y y' : CN cf cP} (h : sz y < sz y') :
    sz (wm cX w y) < sz (wm cX w y') :=
  lt_of_le_of_lt (wm_sem w y).le (lt_of_lt_of_le
    ((shift_aux w.n _ _ (dec_each y) (dec_each y') (dec_ordered y) (dec_ordered y')).2
      (lt_of_le_of_lt (dec_V y).ge (lt_of_lt_of_le h (dec_V y').le))) (wm_sem w y').ge)

/-- Rocq: `Analysis.HowardVectors.V_map_mono`. -/
theorem V_map_mono (g h : α → α) : ∀ xs : List α, (∀ x, x ∈ xs → cf (g x) ≤ cf (h x)) →
    V ((xs.map g).map cf) ≤ V ((xs.map h).map cf)
  | [], _ => le_refl _
  | x :: xs, H =>
    nadd_le_nadd (pow_le_pow_right ω (H x (.head _)))
      (V_map_mono g h xs (fun z hz => H z (.tail _ hz)))

/-- Rocq: `Analysis.HowardVectors.wm_mono_l`. -/
theorem wm_mono_l {w w' : CN cf cP} (y : CN cf cP) (h : sz w ≤ sz w') :
    sz (wm cX w y) ≤ sz (wm cX w' y) :=
  le_trans (wm_sem w y).le (le_trans
    (V_map_mono _ _ (dec cX y) fun _ hx =>
      let hpx := each_in _ _ (dec_each y) hx
      le_trans (f_shift w.n hpx).le
        (le_trans (nadd_le_nadd h (le_refl _)) (f_shift w'.n hpx).ge))
    (wm_sem w' y).ge)

/-- Rocq: `Analysis.HowardVectors.wm_mono`. -/
theorem wm_mono {w w' y y' : CN cf cP} (hw : sz w ≤ sz w') (hy : sz y ≤ sz y') :
    sz (wm cX w y) ≤ sz (wm cX w' y') :=
  le_trans (wm_mono_r w hy) (wm_mono_l y' hw)

theorem V_le_shift {w : α} (hw : cP w) : ∀ xs : List α, Each cP xs →
    V (xs.map cf) ≤ V ((shiftL cX w xs).map cf)
  | [], _ => le_refl _
  | _ :: xs, ⟨hx, hxs⟩ =>
    nadd_le_nadd (pow_le_pow_right ω (le_trans (nadd_le2 _ _) (f_shift hw hx).ge))
      (V_le_shift hw xs hxs)

/-- Rocq: `Analysis.HowardVectors.wm_ge`. -/
theorem wm_ge (w y : CN cf cP) : sz y ≤ sz (wm cX w y) :=
  le_trans (dec_V y).le (le_trans (V_le_shift w.n _ (dec_each y)) (wm_sem w y).ge)

/-- Rocq: `Analysis.HowardVectors.wm_pos`. -/
theorem wm_pos (w y : CN cf cP) (h : 0 < sz y) : 0 < sz (wm cX w y) :=
  lt_of_lt_of_le h (wm_ge w y)

/-- Rocq: `Analysis.HowardVectors.wm_ge_exp`. -/
theorem wm_ge_exp (w y : CN cf cP) (h : 0 < sz y) : sz (oexp cX w) ≤ sz (wm cX w y) := by
  refine le_trans (oexp_eq w).le (le_trans ?_ (wm_sem w y).ge)
  have hy := lt_of_lt_of_le h (dec_V (cX := cX) y).le
  have hd := dec_each (cX := cX) y
  revert hy hd
  cases dec cX y with
  | nil => intro hy; exact (lt_irrefl 0 hy).elim
  | cons b bs =>
    intro _ hd
    exact le_trans (pow_le_pow_right ω (le_trans (nadd_le1 _ _) (f_shift w.n hd.1).ge))
      (nadd_le1 _ _)

/-- Rocq: `Analysis.HowardVectors.wm_add`. -/
theorem wm_add (w y z : CN cf cP) : sz (wm cX w (y ⊕' z)) ≈ sz (wm cX w y) ♯ sz (wm cX w z) :=
  equiv_trans (cantor_nmul_nadd_r cX _ _ _ (oexp cX w).n y.n z.n)
    (cantor_nadd_correct cX _ _ (cantor_nmul_correct cX _ _ (oexp cX w).n y.n).1
      (cantor_nmul_correct cX _ _ (oexp cX w).n z.n).1).2

/-- Rocq: `Analysis.HowardVectors.wm_wm`. -/
theorem wm_wm (a b y : CN cf cP) : sz (wm cX a (wm cX b y)) ≈ sz (wm cX (a ⊕' b) y) :=
  equiv_trans (equiv_symm (cantor_nmul_assoc cX _ _ _ (oexp cX a).n (oexp cX b).n y.n))
    (cantor_nmul_proper cX _ _ _ _ (cantor_nmul_correct cX _ _ (oexp cX a).n (oexp cX b).n).1
      (oexp cX (a ⊕' b)).n y.n y.n (cantor_nmul_exp cX a.v b.v a.n b.n) (equiv_refl _))

/-- Rocq: `Analysis.HowardVectors.wm_oexp`. -/
theorem wm_oexp (a b : CN cf cP) : sz (wm cX a (oexp cX b)) ≈ sz (oexp cX (a ⊕' b)) :=
  cantor_nmul_exp cX a.v b.v a.n b.n

theorem V_shift_zero {w : α} (hw : cP w) (h0 : cf w ≈ 0) : ∀ xs : List α, Each cP xs →
    V ((shiftL cX w xs).map cf) ≈ V (xs.map cf)
  | [], _ => equiv_refl _
  | _ :: xs, ⟨hx, hxs⟩ =>
    nadd_congr (pow_congr (equiv_refl ω) (equiv_trans (f_shift hw hx)
        (equiv_trans (nadd_congr h0 (equiv_refl _)) (nadd_zero_l _))))
      (V_shift_zero hw h0 xs hxs)

/-- Rocq: `Analysis.HowardVectors.wm_zero`. -/
theorem wm_zero (y : CN cf cP) : sz (wm cX (ozero cX) y) ≈ sz y :=
  equiv_trans (wm_sem _ y)
    (equiv_trans (V_shift_zero (ozero cX).n ozero_eq _ (dec_each y)) (equiv_symm (dec_V y)))

/-- Rocq: `Analysis.HowardVectors.wm_ozero_r`. -/
theorem wm_ozero_r (w : CN cf cP) : sz (wm cX w (ozero cX)) ≈ 0 := by
  refine equiv_trans (wm_sem w (ozero cX)) ?_
  have H := equiv_trans (equiv_symm (dec_V (cX := cX) (ozero cX))) (ozero_eq (cX := cX))
  revert H
  cases dec cX (ozero cX) with
  | nil => intro _; exact equiv_refl _
  | cons b bs => intro H; exact (lt_irrefl 0 (lt_of_lt_of_le (V_pos_cons b bs) H.le)).elim

/-! ### The order laws used by the assignment -/

/-- Rocq: `Analysis.HowardVectors.oadd_mono`. -/
theorem oadd_mono {x x' y y' : CN cf cP} (hx : sz x ≤ sz x') (hy : sz y ≤ sz y') :
    sz (x ⊕' y) ≤ sz (x' ⊕' y') :=
  le_trans (oadd_eq x y).le (le_trans (nadd_le_nadd hx hy) (oadd_eq x' y').ge)

/-- Rocq: `Analysis.HowardVectors.oadd_le1`. -/
theorem oadd_le1 (x y : CN cf cP) : sz x ≤ sz (x ⊕' y) := le_trans (nadd_le1 _ _) (oadd_eq x y).ge

/-- Rocq: `Analysis.HowardVectors.oadd_le2`. -/
theorem oadd_le2 (x y : CN cf cP) : sz y ≤ sz (x ⊕' y) := le_trans (nadd_le2 _ _) (oadd_eq x y).ge

/-- Rocq: `Analysis.HowardVectors.oadd_lt1`. -/
theorem oadd_lt1 (x y : CN cf cP) (h : 0 < sz y) : sz x < sz (x ⊕' y) :=
  lt_of_le_of_lt (nadd_zero_r (sz x)).ge (lt_of_lt_of_le (nadd_increasing2 _ h) (oadd_eq x y).ge)

/-- Rocq: `Analysis.HowardVectors.oadd_lt2`. -/
theorem oadd_lt2 (x y : CN cf cP) (h : 0 < sz x) : sz y < sz (x ⊕' y) :=
  lt_of_le_of_lt (nadd_zero_l (sz y)).ge (lt_of_lt_of_le (nadd_increasing1 _ h) (oadd_eq x y).ge)

/-- Rocq: `Analysis.HowardVectors.oadd_pos1`. -/
theorem oadd_pos1 (x y : CN cf cP) (h : 0 < sz x) : 0 < sz (x ⊕' y) := lt_of_lt_of_le h (oadd_le1 x y)

/-- Rocq: `Analysis.HowardVectors.oexp_mono`. -/
theorem oexp_mono {x y : CN cf cP} (h : sz x ≤ sz y) : sz (oexp cX x) ≤ sz (oexp cX y) :=
  le_trans (oexp_eq x).le (le_trans (pow_le_pow_right ω h) (oexp_eq y).ge)

/-- Rocq: `Analysis.HowardVectors.oexp_increasing`. -/
theorem oexp_increasing {x y : CN cf cP} (h : sz x < sz y) : sz (oexp cX x) < sz (oexp cX y) :=
  lt_of_le_of_lt (oexp_eq x).le (lt_of_lt_of_le (pow_lt_pow_right omega_gt1 h) (oexp_eq y).ge)

/-- Rocq: `Analysis.HowardVectors.oexp_pos`. -/
theorem oexp_pos (x : CN cf cP) : 0 < sz (oexp cX x) := lt_of_lt_of_le (pow_pos ω _) (oexp_eq x).ge

/-- Rocq: `Analysis.HowardVectors.oexp_ge`. -/
theorem oexp_ge (x : CN cf cP) : sz x ≤ sz (oexp cX x) :=
  le_trans (CantorProduct.le_powOmega _) (oexp_eq x).ge

/-- `ω^c` is closed under the natural sum. Rocq: `Analysis.HowardVectors.below_oexp`. -/
theorem below_oexp (c : CN cf cP) {x y : Ordinal.{0}} (hx : x < sz (oexp cX c)) (hy : y < sz (oexp cX c)) :
    x ♯ y < sz (oexp cX c) :=
  lt_of_lt_of_le
    (nadd_closed_con _ x y (CN_complete cX c) (lt_of_lt_of_le hx (oexp_eq c).le)
      (lt_of_lt_of_le hy (oexp_eq c).le))
    (oexp_eq c).ge

/-- Rocq: `Analysis.HowardVectors.sumO`. -/
def sumO : List Ordinal.{0} → Ordinal.{0}
  | [] => 0
  | u :: us => u ♯ sumO us

theorem sumO_le_nrep (X : Ordinal.{0}) : ∀ us : List Ordinal.{0}, (∀ u, u ∈ us → u ≤ X) →
    sumO us ≤ nrep us.length X
  | [], _ => le_refl _
  | u :: us, h =>
    le_trans (nadd_comm _ _).le
      (nadd_le_nadd (sumO_le_nrep X us (fun v hv => h v (.tail _ hv))) (h u (.head _)))

variable (cX) in
/-- Rocq: `Analysis.HowardVectors.orep`. -/
def orep : Nat → CN cf cP → CN cf cP
  | 0, _ => ozero cX
  | k + 1, y => orep k y ⊕' y

/-- Rocq: `Analysis.HowardVectors.wm_orep`. -/
theorem wm_orep : ∀ (k : Nat) (w y : CN cf cP), sz (wm cX w (orep cX k y)) ≈ nrep k (sz (wm cX w y))
  | 0, w, _ => wm_ozero_r w
  | k + 1, w, y => equiv_trans (wm_add w (orep cX k y) y) (nadd_congr (wm_orep k w y) (equiv_refl _))

/-- Rocq: `Analysis.HowardVectors.orep_eq`. -/
theorem orep_eq : ∀ (k : Nat) (y : CN cf cP), sz (orep cX k y) ≈ nrep k (sz y)
  | 0, _ => ozero_eq
  | k + 1, y => equiv_trans (oadd_eq _ _) (nadd_congr (orep_eq k y) (equiv_refl _))

/-- Rocq: `Analysis.HowardVectors.nrep_zero`. -/
theorem nrep_zero : ∀ k : Nat, nrep k (0 : Ordinal.{0}) ≈ 0
  | 0 => equiv_refl _
  | k + 1 => equiv_trans (nadd_congr (nrep_zero k) (equiv_refl 0)) (nadd_zero_r 0)

/-- Rocq: `Analysis.HowardVectors.nrep_below`. -/
theorem nrep_below (x d : Ordinal.{0}) (hd : Complete d) (hx : x < ω ^ d) :
    ∀ k : Nat, nrep k x < ω ^ d
  | 0 => pow_pos ω d
  | k + 1 => nadd_closed_con d _ _ hd (nrep_below x d hd hx k) hx

theorem nrep_le (k : Nat) {x y : Ordinal.{0}} (h : x ≤ y) : nrep k x ≤ nrep k y := by
  induction k with
  | zero => exact le_refl _
  | succ k ih => exact nadd_le_nadd ih h

/-- Rocq: `Analysis.HowardVectors.nrep_V_lt`. -/
theorem nrep_V_lt (k : Nat) : ∀ xs : List α, xs ≠ [] → Each cP xs →
    nrep k (V (xs.map cf)) < V ((shiftL cX (oone cX).v xs).map cf)
  | [], hne, _ => (hne rfl).elim
  | x :: xs, _, ⟨hx, hxs⟩ =>
    have h1 : nrep k (ω ^ cf x) < ω ^ cf (cantorNadd cX (oone cX).v x) :=
      nrep_below _ _ (cX.complete _) (pow_lt_pow_right omega_gt1
        (lt_of_le_of_lt (nadd_zero_l (cf x)).ge
          (lt_of_lt_of_le (nadd_increasing1 (cf x) (lt_of_lt_of_le (succ_lt 0) oone_eq.ge))
            (f_shift (oone cX).n hx).ge))) k
    have h2 : nrep k (V (xs.map cf)) ≤ V ((shiftL cX (oone cX).v xs).map cf) :=
      match xs, hxs with
      | [], _ => (nrep_zero k).le
      | x' :: xs', hxs => le_of_lt (nrep_V_lt k (x' :: xs') (fun h => nomatch h) hxs)
    lt_of_le_of_lt (nrep_nadd k _ _).le ((nadd_increasing_both _ _ _ _).1 h1 h2)

/-- Rocq: `Analysis.HowardVectors.orep_below`. -/
theorem orep_below (k : Nat) (y : CN cf cP) (hy : 0 < sz y) : sz (orep cX k y) < sz (wm cX (oone cX) y) := by
  have hne : dec cX y ≠ [] := fun E => by
    have h := lt_of_lt_of_le hy (dec_V (cX := cX) y).le
    rw [E] at h
    exact lt_irrefl 0 h
  exact lt_of_le_of_lt (orep_eq k y).le (lt_of_le_of_lt (nrep_le k (dec_V y).le)
    (lt_of_lt_of_le (nrep_V_lt k _ hne (dec_each y)) (wm_sem _ y).ge))

/-- Absorption: a finite natural sum of ordinals below `ω^E ⊗ y` is below
`ω^L ⊗ y`, when `E < L` and `y > 0`. Rocq: `Analysis.HowardVectors.absorb`. -/
theorem absorb (E L y : CN cf cP) (us : List Ordinal.{0}) (hy : 0 < sz y) (hEL : sz E < sz L)
    (hus : ∀ u, u ∈ us → u ≤ sz (wm cX E y)) : sumO us < sz (wm cX L y) :=
  lt_of_le_of_lt (sumO_le_nrep _ us hus)
    (lt_of_le_of_lt (wm_orep _ E y).ge
      (lt_of_lt_of_le (wm_increasing E (orep_below _ y hy))
        (le_trans (wm_wm E (oone cX) y).le
          (wm_mono
            (le_trans (oadd_eq E (oone cX)).le
              (le_trans (nadd_congr (equiv_refl _) oone_eq).le
                (le_trans (nadd_succ2 _ _).le
                  (le_trans (succ_congruence (nadd_zero_r _)).le (succ_least hEL)))))
            (le_refl _)))))

/-- Rocq: `Analysis.HowardVectors.ozero_lt`. -/
theorem ozero_lt (x : CN cf cP) (h : 0 < sz x) : sz (ozero cX) < sz x :=
  lt_of_le_of_lt ozero_eq.le h

/-- Rocq: `Analysis.HowardVectors.oadd_lt_mono`. -/
theorem oadd_lt_mono {x x' y y' : CN cf cP} (hx : sz x' < sz x) (hy : sz y' ≤ sz y) :
    sz (x' ⊕' y') < sz (x ⊕' y) :=
  lt_of_le_of_lt (oadd_eq _ _).le
    (lt_of_lt_of_le ((nadd_increasing_both _ _ _ _).1 hx hy) (oadd_eq _ _).ge)

/-- Rocq: `Analysis.HowardVectors.oadd_lt_mono2`. -/
theorem oadd_lt_mono2 {x x' y y' : CN cf cP} (hx : sz x' ≤ sz x) (hy : sz y' < sz y) :
    sz (x' ⊕' y') < sz (x ⊕' y) :=
  lt_of_le_of_lt (oadd_eq _ _).le
    (lt_of_lt_of_le ((nadd_increasing_both _ _ _ _).2 hx hy) (oadd_eq _ _).ge)

/-! ## Arithmetic on levels

Core's lemmas about subtraction use `propext`; these are the few the port
needs. -/

theorem succ_ne_zero' (n : Nat) : n + 1 ≠ 0 := fun h => Nat.noConfusion h

theorem sub_eq_zero_of_le' : ∀ {n i : Nat}, n ≤ i → n - i = 0
  | 0, i, _ => Nat.zero_sub i
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, i + 1, h => (Nat.succ_sub_succ n i).trans (sub_eq_zero_of_le' (Nat.le_of_succ_le_succ h))

theorem le_of_sub_eq_zero' : ∀ {n i : Nat}, n - i = 0 → n ≤ i
  | 0, _, _ => Nat.zero_le _
  | n + 1, 0, h => absurd h (succ_ne_zero' n)
  | n + 1, i + 1, h => Nat.succ_le_succ (le_of_sub_eq_zero' ((Nat.succ_sub_succ n i).symm.trans h))

theorem lt_of_sub_eq_succ {n i d : Nat} (h : n - i = d + 1) : i < n :=
  Nat.lt_of_not_le fun hle => succ_ne_zero' d (h.symm.trans (sub_eq_zero_of_le' hle))

theorem sub_succ_eq {n i d : Nat} (h : n - i = d + 1) : n - (i + 1) = d :=
  (Nat.sub_succ n i).trans (congrArg Nat.pred h)

theorem lt_or_le (a b : Nat) : a < b ∨ b ≤ a :=
  match Nat.lt_or_ge a b with
  | .inl h => .inl h
  | .inr h => .inr h

/-! ## Vectors and Howard's operation

A vector assigns an ordinal to each type level. Applying a function with
vector `f` to an argument of level `n` with vector `g` gives `box n f g`:
above `n` the vector of the function, and at level `i ≤ n` the value
`ω^(box n f g (i+1)) ⊗ (f i ⊕ g i)`. Each level exponentiates the one above
it, as cut elimination does. -/


variable (cX) in
/-- Rocq: `Analysis.HowardVectors.boxd`. -/
def boxd (f g : vec cf cP) : Nat → Nat → CN cf cP
  | i, 0 => wm cX (f (i + 1)) (f i ⊕' g i)
  | i, d + 1 => wm cX (boxd f g (i + 1) d) (f i ⊕' g i)

variable (cX) in
/-- Rocq: `Analysis.HowardVectors.box`. -/
def box (n : Nat) (f g : vec cf cP) : vec cf cP := fun i => if i ≤ n then boxd cX f g i (n - i) else f i

/-- Rocq: `Analysis.HowardVectors.box_hi`. -/
theorem box_hi {n : Nat} (f g : vec cf cP) {i : Nat} (h : n < i) : box cX n f g i = f i :=
  ite_eq_right (Nat.not_le_of_gt h)

/-- Rocq: `Analysis.HowardVectors.box_lo`. -/
theorem box_lo {n : Nat} (f g : vec cf cP) {i : Nat} (h : i ≤ n) :
    box cX n f g i = wm cX (box cX n f g (i + 1)) (f i ⊕' g i) := by
  show (if i ≤ n then boxd cX f g i (n - i) else f i) = _
  rw [ite_eq_left h]
  cases hd : n - i with
  | zero =>
    have hn : n = i := Nat.le_antisymm (le_of_sub_eq_zero' hd) h
    rw [box_hi f g (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.succ_le_succ (Nat.le_of_eq hn)))]
    rfl
  | succ d =>
    have hlt := lt_of_sub_eq_succ hd
    show wm cX (boxd cX f g (i + 1) d) _ = _
    show _ = wm cX (if i + 1 ≤ n then boxd cX f g (i + 1) (n - (i + 1)) else f (i + 1)) _
    rw [ite_eq_left (show i + 1 ≤ n from hlt), sub_succ_eq hd]

/-- Downward induction on levels. Rocq: `Analysis.HowardVectors.down_ind`. -/
theorem down_ind (P : Nat → Prop) (m : Nat)
    (H : ∀ i, i ≤ m → (∀ j, i < j → j ≤ m → P j) → P i) : ∀ i, i ≤ m → P i := by
  have key : ∀ d i, i ≤ m → m ≤ i + d → P i := by
    intro d
    induction d with
    | zero =>
      intro i hi hmi
      exact H i hi (fun j hij hjm =>
        absurd (Nat.lt_of_lt_of_le hij (Nat.le_trans hjm hmi)) (Nat.lt_irrefl i))
    | succ d ih =>
      intro i hi hmi
      refine H i hi (fun j hij hjm => ih j hjm ?_)
      have : i + (d + 1) ≤ j + d := by
        rw [Nat.add_comm d 1, ← Nat.add_assoc]
        exact Nat.add_le_add_right hij d
      exact Nat.le_trans hmi this
  intro i hi
  exact key m i hi (Nat.le_add_left m i)

/-- Rocq: `Analysis.HowardVectors.box_ge_f`. -/
theorem box_ge_f (n : Nat) (f g : vec cf cP) (i : Nat) : sz (f i) ≤ sz (box cX n f g i) :=
  match lt_or_le n i with
  | .inl h => by rw [box_hi f g h]
  | .inr h => by rw [box_lo f g h]; exact le_trans (oadd_le1 _ _) (wm_ge _ _)

/-- Rocq: `Analysis.HowardVectors.box_ge_sum`. -/
theorem box_ge_sum {n : Nat} (f g : vec cf cP) {i : Nat} (h : i ≤ n) :
    sz (f i ⊕' g i) ≤ sz (box cX n f g i) := by
  rw [box_lo f g h]; exact wm_ge _ _

/-- Rocq: `Analysis.HowardVectors.box_pos`. -/
theorem box_pos (n : Nat) (f g : vec cf cP) (hf : ∀ j, 0 < sz (f j)) (i : Nat) : 0 < sz (box cX n f g i) :=
  lt_of_lt_of_le (hf i) (box_ge_f n f g i)

/-- Rocq: `Analysis.HowardVectors.box_mono`. -/
theorem box_mono {m n : Nat} {f f' g g' : vec cf cP} (hnm : n < m)
    (hf : ∀ j, j ≤ m → sz (f' j) ≤ sz (f j)) (hg : ∀ j, j ≤ n → sz (g' j) ≤ sz (g j)) :
    ∀ i, i ≤ m → sz (box cX n f' g' i) ≤ sz (box cX n f g i) := by
  refine down_ind _ m (fun i hi ih => ?_)
  match lt_or_le n i with
  | .inl h => rw [box_hi f' g' h, box_hi f g h]; exact hf i hi
  | .inr h =>
    rw [box_lo f' g' h, box_lo f g h]
    exact wm_mono (ih (i + 1) (Nat.lt_succ_self i) (Nat.lt_of_le_of_lt h hnm))
      (oadd_mono (hf i hi) (hg i h))

/-- Rocq: `Analysis.HowardVectors.box_mono_all`. -/
theorem box_mono_all (n : Nat) {f f' g g' : vec cf cP} (hf : ∀ j, sz (f' j) ≤ sz (f j))
    (hg : ∀ j, sz (g' j) ≤ sz (g j)) (i : Nat) : sz (box cX n f' g' i) ≤ sz (box cX n f g i) :=
  box_mono (m := n + 1 + i) (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_add_right _ _))
    (fun j _ => hf j) (fun j _ => hg j) i (Nat.le_add_left _ _)

/-- Rocq: `Analysis.HowardVectors.box_lt0`. -/
theorem box_lt0 {m n : Nat} {f f' g g' : vec cf cP} (hnm : n < m)
    (hf : ∀ j, j ≤ m → sz (f' j) ≤ sz (f j)) (hg : ∀ j, j ≤ n → sz (g' j) ≤ sz (g j))
    (h0 : sz (f' 0) < sz (f 0) ∨ sz (g' 0) < sz (g 0)) :
    sz (box cX n f' g' 0) < sz (box cX n f g 0) := by
  rw [box_lo f' g' (Nat.zero_le n), box_lo f g (Nat.zero_le n)]
  refine lt_of_le_of_lt (wm_mono (box_mono hnm hf hg 1 (Nat.lt_of_le_of_lt (Nat.zero_le n) hnm))
    (le_refl _)) (wm_increasing _ ?_)
  match h0 with
  | .inl h => exact oadd_lt_mono h (hg 0 (Nat.zero_le n))
  | .inr h => exact oadd_lt_mono2 (hf 0 (Nat.zero_le m)) h

/-- Rocq: `Analysis.HowardVectors.box_ext`. -/
theorem box_ext (n : Nat) {f f' g g' : vec cf cP} (i0 : Nat)
    (hf : ∀ j, i0 ≤ j → j ≤ n + 1 → f j = f' j) (hg : ∀ j, i0 ≤ j → j ≤ n → g j = g' j) :
    ∀ i, i0 ≤ i → i ≤ n + 1 → box cX n f g i = box cX n f' g' i := by
  intro i hi0 hi
  revert hi0
  refine down_ind (fun i => i0 ≤ i → box cX n f g i = box cX n f' g' i) (n + 1) (fun k hk ih hk0 => ?_) i hi
  match lt_or_le n k with
  | .inl h => rw [box_hi f g h, box_hi f' g' h]; exact hf k hk0 hk
  | .inr h =>
    rw [box_lo f g h, box_lo f' g' h, ih (k + 1) (Nat.lt_succ_self k) (Nat.succ_le_succ h)
      (Nat.le_succ_of_le hk0), hf k hk0 hk, hg k hk0 h]

/-- Rocq: `Analysis.HowardVectors.sumO3`. -/
theorem sumO3 (a b c : Ordinal.{0}) : sumO [a, b, c] ≈ a ♯ (b ♯ c) :=
  nadd_congr (equiv_refl a) (nadd_congr (equiv_refl b) (nadd_zero_r c))

/-- Rocq: `Analysis.HowardVectors.le_sumO3`. -/
theorem le_sumO3 (a b c : Ordinal.{0}) : a ≤ sumO [a, b, c] := nadd_le1 _ _

/-- Regrouping sums. Rocq: `Analysis.HowardVectors.split_head`. -/
theorem split_head (u a b : Ordinal.{0}) (us : List Ordinal.{0}) (h : u ≤ a ♯ b) :
    sumO (u :: us) ≤ sumO (a :: b :: us) :=
  le_trans (nadd_le_nadd h (le_refl _)) (nadd_assoc a b (sumO us)).ge

/-- Rocq: `Analysis.HowardVectors.le_sumO4`. -/
theorem le_sumO4 (a b c d : Ordinal.{0}) : a ♯ (b ♯ (c ♯ d)) ≤ sumO [a, b, c, d] :=
  nadd_le_nadd (le_refl a) (nadd_le_nadd (le_refl b) (nadd_le_nadd (le_refl c) (nadd_zero_r d).ge))

/-- Rocq: `Analysis.HowardVectors.split_sum3`. -/
theorem split_sum3 (u a b c : Ordinal.{0}) (h : u ≤ (a ♯ b) ♯ c) : u ≤ sumO [a, b, c] :=
  le_trans h (le_trans (nadd_assoc a b c).ge (sumO3 a b c).ge)

/-- Every element of a list is at most `X`. -/
def AllLe (X : Ordinal.{0}) : List Ordinal.{0} → Prop
  | [] => True
  | u :: us => u ≤ X ∧ AllLe X us

theorem AllLe.mem {X : Ordinal.{0}} : ∀ {us : List Ordinal.{0}}, AllLe X us → ∀ u, u ∈ us → u ≤ X
  | _ :: _, h, _, .head _ => h.1
  | _ :: _, h, _, .tail _ hu => AllLe.mem h.2 _ hu

/-! ## The key inequalities

The combinator `S`: `S a b d` at levels `p, q, r` (the levels of the types of
`a`, `b`, `d`) has a larger vector than `a d (b d)`, whose middle application
is at level `s`, at every level up to `t`. This is Howard's lemma: above `r`
the vector of `S a b` dominates that of `a b` with room to spare, and below
`r` the duplicated `d` is paid for by one extra power of ω at each level. -/

/-- Rocq: `Analysis.HowardVectors.S_decrease`. -/
theorem S_decrease (p q r s t : Nat) (Sv A B D : vec cf cP) (hS : ∀ j, 0 < sz (Sv j))
    (_hA : ∀ j, 0 < sz (A j)) (_hB : ∀ j, 0 < sz (B j)) (_hD : ∀ j, 0 < sz (D j))
    (h1 : r < p) (h2 : r < q) (h3 : s ≤ q) (h4 : s < p) (h5 : t ≤ p) :
    ∀ i, i ≤ t →
      sz (box cX s (box cX r A D) (box cX r B D) i) < sz (box cX r (box cX q (box cX p Sv A) B) D i) := by
  have hSa : ∀ j, 0 < sz (box cX p Sv A j) := box_pos p Sv A hS
  have hc : ∀ j, 0 < sz (box cX q (box cX p Sv A) B j) := box_pos q _ B hSa
  have HRb : ∀ i, r < i → box cX s (box cX r A D) (box cX r B D) i = box cX s A B i := by
    intro i hi
    match lt_or_le (s + 1) i with
    | .inl hgt =>
      have hsi : s < i := Nat.lt_trans (Nat.lt_succ_self s) hgt
      rw [box_hi _ _ hsi, box_hi _ _ hsi, box_hi _ _ hi]
    | .inr hle =>
      exact box_ext s (r + 1) (fun j hj _ => box_hi A D hj) (fun j hj _ => box_hi B D hj) i hi hle
  -- Above `r`: `S a b` against `a b`.
  have Hup : ∀ i, i ≤ p → r + 1 ≤ i →
      (i ≤ q → sumO [sz (box cX s A B i), sz (A i), sz (B i)] < sz (box cX q (box cX p Sv A) B i)) ∧
        sz (box cX s A B i) < sz (box cX q (box cX p Sv A) B i) := by
    refine down_ind _ p (fun i hip ih hri => ?_)
    match lt_or_le q i with
    | .inl hqi =>
      refine ⟨fun h => absurd (Nat.lt_of_lt_of_le hqi h) (Nat.lt_irrefl q), ?_⟩
      rw [box_hi _ _ hqi, box_hi _ _ (Nat.lt_of_le_of_lt h3 hqi)]
      exact lt_of_lt_of_le (oadd_lt2 _ _ (hS i)) (box_ge_sum Sv A hip)
    | .inr hiq =>
      have HSai : sz (Sv i ⊕' A i) ≤ sz (box cX p Sv A i) := box_ge_sum Sv A hip
      have HAS : sz (A i) < sz (box cX p Sv A i) := lt_of_lt_of_le (oadd_lt2 _ _ (hS i)) HSai
      have HAy : sz (A i) < sz (box cX p Sv A i ⊕' B i) := lt_of_lt_of_le HAS (oadd_le1 _ _)
      have HBy : sz (B i) ≤ sz (box cX p Sv A i ⊕' B i) := oadd_le2 _ _
      have Hy : 0 < sz (box cX p Sv A i ⊕' B i) := oadd_pos1 _ _ (hSa i)
      have Hfirst : sumO [sz (box cX s A B i), sz (A i), sz (B i)] < sz (box cX q (box cX p Sv A) B i) := by
        rw [box_lo _ _ hiq]
        match lt_or_le s i with
        | .inr his =>
          have IH1 := (ih (i + 1) (Nat.lt_succ_self i) (Nat.lt_of_le_of_lt his h4)
            (Nat.le_succ_of_le hri)).2
          refine absorb _ _ _ _ Hy IH1 (AllLe.mem ⟨?_, le_trans (le_of_lt HAy) (wm_ge _ _),
            le_trans HBy (wm_ge _ _), trivial⟩)
          rw [box_lo A B his]
          exact wm_mono (le_refl _) (oadd_mono (le_of_lt HAS) (le_refl _))
        | .inl hsi =>
          rw [box_hi A B hsi]
          refine absorb (ozero cX) _ _ _ Hy (ozero_lt _ (hc (i + 1))) (AllLe.mem ⟨?_, ?_, ?_, trivial⟩)
          · exact le_trans (le_of_lt HAy) (wm_zero _).ge
          · exact le_trans (le_of_lt HAy) (wm_zero _).ge
          · exact le_trans HBy (wm_zero _).ge
      exact ⟨fun _ => Hfirst, lt_of_le_of_lt (le_sumO3 _ _ _) Hfirst⟩
  -- Below `r`: the duplicated argument.
  have Hlow : ∀ i, i ≤ r + 1 →
      sumO [sz (box cX s (box cX r A D) (box cX r B D) i), sz (box cX r A D i), sz (box cX r B D i)] <
        sz (box cX r (box cX q (box cX p Sv A) B) D i) := by
    refine down_ind _ (r + 1) (fun i hi ih => ?_)
    match Nat.eq_or_lt_of_le hi with
    | .inl hir =>
      subst hir
      rw [HRb (r + 1) (Nat.lt_succ_self r), box_hi A D (Nat.lt_succ_self r),
        box_hi B D (Nat.lt_succ_self r), box_hi _ D (Nat.lt_succ_self r)]
      exact (Hup (r + 1) h1 (Nat.le_refl _)).1 h2
    | .inr hir =>
      have hir : i ≤ r := Nat.le_of_lt_succ hir
      let E := box cX s (box cX r A D) (box cX r B D) (i + 1) ⊕' (box cX r A D (i + 1) ⊕' box cX r B D (i + 1))
      have HE : sz E < sz (box cX r (box cX q (box cX p Sv A) B) D (i + 1)) :=
        lt_of_le_of_lt
          (le_trans (oadd_eq _ _).le (le_trans (nadd_le_nadd (le_refl _) (oadd_eq _ _).le)
            (sumO3 _ _ _).ge))
          (ih (i + 1) (Nat.lt_succ_self i) (Nat.succ_le_succ hir))
      have hiq : i ≤ q := Nat.le_of_lt (Nat.lt_of_le_of_lt hir h2)
      have hip : i ≤ p := Nat.le_of_lt (Nat.lt_of_le_of_lt hir h1)
      have HAc : sz (A i) ≤ sz (box cX q (box cX p Sv A) B i) :=
        le_trans (oadd_le2 _ _) (le_trans (box_ge_sum Sv A hip)
          (le_trans (oadd_le1 _ _) (box_ge_sum _ B hiq)))
      have HBc : sz (B i) ≤ sz (box cX q (box cX p Sv A) B i) :=
        le_trans (oadd_le2 _ _) (box_ge_sum _ B hiq)
      have Hy : 0 < sz (box cX q (box cX p Sv A) B i ⊕' D i) := oadd_pos1 _ _ (hc i)
      have HX : sz (box cX r A D i) ≤ sz (wm cX E (box cX q (box cX p Sv A) B i ⊕' D i)) := by
        rw [box_lo A D hir]
        exact wm_mono (le_trans (oadd_le1 _ _) (oadd_le2 _ _)) (oadd_mono HAc (le_refl _))
      have HY : sz (box cX r B D i) ≤ sz (wm cX E (box cX q (box cX p Sv A) B i ⊕' D i)) := by
        rw [box_lo B D hir]
        exact wm_mono (le_trans (oadd_le2 _ _) (oadd_le2 _ _)) (oadd_mono HBc (le_refl _))
      rw [box_lo (box cX q (box cX p Sv A) B) D hir]
      match lt_or_le s i with
      | .inr his =>
        rw [box_lo (box cX r A D) (box cX r B D) his]
        refine lt_of_le_of_lt (split_head _ _ _ _ (wm_add _ _ _).le) ?_
        refine absorb E _ _ [_, _, _, _] Hy HE (AllLe.mem ⟨?_, ?_, HX, HY, trivial⟩)
        · rw [box_lo A D hir]
          exact le_trans (wm_wm _ _ _).le
            (wm_mono (oadd_mono (le_refl _) (oadd_le1 _ _)) (oadd_mono HAc (le_refl _)))
        · rw [box_lo B D hir]
          exact le_trans (wm_wm _ _ _).le
            (wm_mono (oadd_mono (le_refl _) (oadd_le2 _ _)) (oadd_mono HBc (le_refl _)))
      | .inl hsi =>
        rw [box_hi (box cX r A D) (box cX r B D) hsi]
        exact absorb E _ _ [_, _, _] Hy HE (AllLe.mem ⟨HX, HX, HY, trivial⟩)
  intro i hi
  match lt_or_le r i with
  | .inl hri =>
    rw [HRb i hri, box_hi _ D hri]
    exact (Hup i (Nat.le_trans hi h5) hri).2
  | .inr hir => exact lt_of_le_of_lt (le_sumO3 _ _ _) (Hlow i (Nat.le_succ_of_le hir))

/-! The recursor. `R n̄` at a type of level `k` has the vector `vspec k n`:
`n+1` at level `k+2`, the level of the recursor, and `1` elsewhere; the
unapplied recursor has `ω` there instead (`gen`). -/

variable (cX) in
/-- Rocq: `Analysis.HowardVectors.vspec`. -/
def vspec (k n : Nat) : vec cf cP := fun j => if j = k + 2 then onat cX (n + 1) else (oone cX)
variable (cX) in
/-- Rocq: `Analysis.HowardVectors.gen`. -/
def gen (k : Nat) : vec cf cP := fun j => if j = k + 2 then (oomega cX) else (oone cX)

/-- Rocq: `Analysis.HowardVectors.oone_pos`. -/
theorem oone_pos : 0 < sz (oone cX) := lt_of_lt_of_le (succ_lt 0) oone_eq.ge

/-- Rocq: `Analysis.HowardVectors.onat_pos`. -/
theorem onat_pos (n : Nat) : 0 < sz (onat cX (n + 1)) :=
  lt_of_lt_of_le (ofNat_increasing (Nat.zero_lt_succ n)) (onat_eq (n + 1)).ge

/-- Rocq: `Analysis.HowardVectors.vspec_pos`. -/
theorem vspec_pos (k n j : Nat) : 0 < sz (vspec cX k n j) := by
  show 0 < sz (if j = k + 2 then onat cX (n + 1) else (oone cX))
  by_cases h : j = k + 2
  · rw [ite_eq_left h]; exact onat_pos n
  · rw [ite_eq_right h]; exact oone_pos

/-- Rocq: `Analysis.HowardVectors.gen_pos`. -/
theorem gen_pos (k j : Nat) : 0 < sz (gen cX k j) := by
  show 0 < sz (if j = k + 2 then (oomega cX) else (oone cX))
  by_cases h : j = k + 2
  · rw [ite_eq_left h]; exact lt_of_lt_of_le omega_gt0 oomega_eq.ge
  · rw [ite_eq_right h]; exact oone_pos

/-- Rocq: `Analysis.HowardVectors.sumO4`. -/
theorem sumO4 (a b c d : Ordinal.{0}) : sumO [a, b, c, d] ≈ a ♯ (b ♯ (c ♯ d)) :=
  nadd_congr (equiv_refl a) (nadd_congr (equiv_refl b) (nadd_congr (equiv_refl c) (nadd_zero_r d)))

theorem oadd_sumO4 (a b c d : CN cf cP) : sz (a ⊕' (b ⊕' (c ⊕' d))) ≤ sumO [sz a, sz b, sz c, sz d] :=
  le_trans (oadd_eq _ _).le (le_trans (nadd_le_nadd (le_refl _)
    (le_trans (oadd_eq _ _).le (nadd_le_nadd (le_refl _) (oadd_eq _ _).le))) (le_sumO4 _ _ _ _))

/-- The recursion step `R (n+1) a b ↦ b n (R n a b)`, at a type of level `k`:
the vector of the redex is larger at every level up to `k`. The extra power
of ω at level `k+1`, from `n+2` against `n+1`, pays for the extra application
of `b`. Rocq: `Analysis.HowardVectors.R_decrease`. -/
theorem R_decrease (k n : Nat) (A B Nv : vec cf cP) (_hA : ∀ j, 0 < sz (A j)) (_hB : ∀ j, 0 < sz (B j))
    (hN : sz (Nv 0) < sz (oexp cX (onat cX (n + 1)))) :
    ∀ i, i ≤ k →
      sz (box cX k (box cX 0 B Nv) (box cX (k + 1) (box cX k (vspec cX k n) A) B) i) <
        sz (box cX (k + 1) (box cX k (vspec cX k (n + 1)) A) B i) := by
  have hne : ∀ j, j ≤ k + 1 → ¬ j = k + 2 := fun j hj e =>
    Nat.lt_irrefl (k + 2) (Nat.lt_of_le_of_lt (Nat.le_of_eq e.symm) (Nat.lt_succ_of_le hj))
  have HPP : ∀ j, j ≤ k + 1 → box cX k (vspec cX k n) A j = box cX k (vspec cX k (n + 1)) A j := fun j hj =>
    box_ext k 0 (fun j' _ hj' => (ite_eq_right (hne j' hj')).trans (ite_eq_right (hne j' hj')).symm)
      (fun _ _ _ => rfl) j (Nat.zero_le j) hj
  have HP : ∀ j, 0 < sz (box cX k (vspec cX k n) A j) := box_pos k _ A (vspec_pos k n)
  have hk1 : k < k + 1 := Nat.lt_succ_self k
  have hk2 : k < k + 2 := Nat.lt_trans hk1 (Nat.lt_succ_self _)
  have HW1 : box cX (k + 1) (box cX k (vspec cX k n) A) B (k + 1) = wm cX (onat cX (n + 1)) ((oone cX) ⊕' B (k + 1)) := by
    rw [box_lo _ B (Nat.le_refl _), box_hi _ B (Nat.lt_succ_self _), box_hi _ A hk2, box_hi _ A hk1]
    show wm cX (if k + 2 = k + 2 then onat cX (n + 1) else (oone cX))
      ((if k + 1 = k + 2 then onat cX (n + 1) else (oone cX)) ⊕' B (k + 1)) = _
    rw [ite_eq_left rfl, ite_eq_right (hne (k + 1) (Nat.le_refl _))]
  have HL1 : box cX (k + 1) (box cX k (vspec cX k (n + 1)) A) B (k + 1) =
      wm cX (onat cX (n + 2)) ((oone cX) ⊕' B (k + 1)) := by
    rw [box_lo _ B (Nat.le_refl _), box_hi _ B (Nat.lt_succ_self _), box_hi _ A hk2, box_hi _ A hk1]
    show wm cX (if k + 2 = k + 2 then onat cX (n + 1 + 1) else (oone cX))
      ((if k + 1 = k + 2 then onat cX (n + 1 + 1) else (oone cX)) ⊕' B (k + 1)) = _
    rw [ite_eq_left rfl, ite_eq_right (hne (k + 1) (Nat.le_refl _))]
  have Hup : ∀ i, i ≤ k + 1 → 1 ≤ i →
      sumO [sz (box cX k (box cX 0 B Nv) (box cX (k + 1) (box cX k (vspec cX k n) A) B) i),
            sz (box cX (k + 1) (box cX k (vspec cX k n) A) B i), sz (B i), sz (onat cX (n + 1))] <
        sz (box cX (k + 1) (box cX k (vspec cX k (n + 1)) A) B i) := by
    refine down_ind _ (k + 1) (fun i hi ih h1i => ?_)
    match Nat.eq_or_lt_of_le hi with
    | .inl hik =>
      subst hik
      rw [box_hi (box cX 0 B Nv) _ hk1, box_hi B Nv (Nat.zero_lt_succ k), HW1, HL1]
      have Hy : 0 < sz ((oone cX) ⊕' B (k + 1)) := oadd_pos1 _ _ oone_pos
      refine absorb (onat cX (n + 1)) _ _ [_, _, _, _] Hy ?_
        (AllLe.mem ⟨le_trans (oadd_le2 _ _) (wm_ge _ _), le_refl _,
          le_trans (oadd_le2 _ _) (wm_ge _ _), le_trans (oexp_ge _) (wm_ge_exp _ _ Hy), trivial⟩)
      exact lt_of_le_of_lt (onat_eq _).le
        (lt_of_lt_of_le (ofNat_increasing (Nat.lt_succ_self (n + 1))) (onat_eq _).ge)
    | .inr hik =>
      have hik : i ≤ k := Nat.le_of_lt_succ hik
      have Hy : 0 < sz (box cX k (vspec cX k n) A i ⊕' B i) := oadd_pos1 _ _ (HP i)
      let E := box cX k (box cX 0 B Nv) (box cX (k + 1) (box cX k (vspec cX k n) A) B) (i + 1) ⊕'
        (box cX (k + 1) (box cX k (vspec cX k n) A) B (i + 1) ⊕' (B (i + 1) ⊕' onat cX (n + 1)))
      have HE : sz E < sz (box cX (k + 1) (box cX k (vspec cX k (n + 1)) A) B (i + 1)) :=
        lt_of_le_of_lt (oadd_sumO4 _ _ _ _)
          (ih (i + 1) (Nat.lt_succ_self i) (Nat.succ_le_succ hik) (Nat.le_succ_of_le h1i))
      have HWi : box cX (k + 1) (box cX k (vspec cX k n) A) B i =
          wm cX (box cX (k + 1) (box cX k (vspec cX k n) A) B (i + 1)) (box cX k (vspec cX k n) A i ⊕' B i) :=
        box_lo _ B hi
      rw [box_lo (box cX k (vspec cX k (n + 1)) A) B hi, ← HPP i hi]
      refine lt_of_le_of_lt (split_head _
        (sz (wm cX (box cX k (box cX 0 B Nv) (box cX (k + 1) (box cX k (vspec cX k n) A) B) (i + 1)) (B i)))
        (sz (wm cX (box cX k (box cX 0 B Nv) (box cX (k + 1) (box cX k (vspec cX k n) A) B) (i + 1))
          (box cX (k + 1) (box cX k (vspec cX k n) A) B i))) _ ?_) ?_
      · rw [box_lo (box cX 0 B Nv) _ hik, box_hi B Nv (Nat.lt_of_lt_of_le Nat.zero_lt_one h1i)]
        exact (wm_add _ _ _).le
      refine absorb E _ _ [_, _, _, _, _] Hy HE (AllLe.mem ⟨?_, ?_, ?_, ?_, ?_, trivial⟩)
      · exact wm_mono (oadd_le1 _ _) (oadd_le2 _ _)
      · rw [HWi]
        exact le_trans (wm_wm _ _ _).le (wm_mono (oadd_mono (le_refl _) (oadd_le1 _ _)) (le_refl _))
      · rw [HWi]
        exact wm_mono (le_trans (oadd_le1 _ _) (oadd_le2 _ _)) (le_refl _)
      · exact le_trans (oadd_le2 _ _) (wm_ge _ _)
      · exact le_trans (le_trans (le_trans (oadd_le2 _ _) (le_trans (oadd_le2 _ _) (oadd_le2 _ _)))
          (oexp_ge E)) (wm_ge_exp _ _ Hy)
  intro i hi
  match i with
  | 0 =>
    have HB0 : box cX 0 B Nv 0 = wm cX (B 1) (B 0 ⊕' Nv 0) := by
      rw [box_lo B Nv (Nat.le_refl 0), box_hi B Nv Nat.zero_lt_one]
    have HW0 : box cX (k + 1) (box cX k (vspec cX k n) A) B 0 =
        wm cX (box cX (k + 1) (box cX k (vspec cX k n) A) B 1) (box cX k (vspec cX k n) A 0 ⊕' B 0) :=
      box_lo _ B (Nat.zero_le _)
    have HR0 : box cX k (box cX 0 B Nv) (box cX (k + 1) (box cX k (vspec cX k n) A) B) 0 =
        wm cX (box cX k (box cX 0 B Nv) (box cX (k + 1) (box cX k (vspec cX k n) A) B) 1)
          (box cX 0 B Nv 0 ⊕' box cX (k + 1) (box cX k (vspec cX k n) A) B 0) :=
      box_lo _ _ (Nat.zero_le _)
    have Hy : 0 < sz (box cX k (vspec cX k n) A 0 ⊕' B 0) := oadd_pos1 _ _ (HP 0)
    let Rh1 := box cX k (box cX 0 B Nv) (box cX (k + 1) (box cX k (vspec cX k n) A) B) 1
    let E := Rh1 ⊕' (box cX (k + 1) (box cX k (vspec cX k n) A) B 1 ⊕' (B 1 ⊕' onat cX (n + 1)))
    have HE : sz E < sz (box cX (k + 1) (box cX k (vspec cX k (n + 1)) A) B 1) :=
      lt_of_le_of_lt (oadd_sumO4 _ _ _ _) (Hup 1 (Nat.succ_le_succ (Nat.zero_le k)) (Nat.le_refl 1))
    rw [box_lo (box cX k (vspec cX k (n + 1)) A) B (Nat.zero_le _), ← HPP 0 (Nat.zero_le _)]
    refine lt_of_le_of_lt (split_sum3 _ (sz (wm cX (Rh1 ⊕' B 1) (B 0))) (sz (wm cX (Rh1 ⊕' B 1) (Nv 0)))
      (sz (wm cX Rh1 (box cX (k + 1) (box cX k (vspec cX k n) A) B 0))) ?_) ?_
    · rw [HR0]
      refine le_trans (wm_add _ _ _).le (nadd_le_nadd ?_ (le_refl _))
      rw [HB0]
      exact le_trans (wm_wm _ _ _).le (wm_add _ _ _).le
    refine absorb E _ _ [_, _, _] Hy HE (AllLe.mem ⟨?_, ?_, ?_, trivial⟩)
    · exact wm_mono (oadd_mono (le_refl _) (le_trans (oadd_le1 _ _) (oadd_le2 _ _))) (oadd_le2 _ _)
    · refine le_trans (wm_mono (le_refl _) (le_of_lt hN)) (le_trans (wm_oexp _ _).le ?_)
      refine le_trans (oexp_mono ?_) (wm_ge_exp _ _ Hy)
      exact le_trans (oadd_eq _ _).le (le_trans (nadd_le_nadd (oadd_eq _ _).le (le_refl _))
        (le_trans (nadd_assoc _ _ _).ge (le_trans (nadd_le_nadd (le_refl _)
          (le_trans (oadd_eq _ _).ge (oadd_le2 _ _))) (oadd_eq _ _).ge)))
    · rw [HW0]
      exact le_trans (wm_wm _ _ _).le (wm_mono (oadd_mono (le_refl _) (oadd_le1 _ _)) (le_refl _))
  | i + 1 =>
    exact lt_of_le_of_lt (nadd_le1 _ _)
      (Hup (i + 1) (Nat.le_succ_of_le hi) (Nat.succ_le_succ (Nat.zero_le i)))


/-! ## The recursion steps on tree ordinals -/

variable (cX) in
/-- Rocq: `Analysis.HowardVectors.ones`. -/
def ones : vec cf cP := fun _ => oone cX

variable (cX) in
/-- `x` at level `L`, `1` elsewhere. Rocq: `Analysis.HowardVectors.spec`. -/
def spec (L : Nat) (x : CN cf cP) : vec cf cP := fun j => if j = L then x else oone cX

/-- Rocq: `Analysis.HowardVectors.spec_pos`. -/
theorem spec_pos (L : Nat) (x : CN cf cP) (hx : 0 < sz x) (j : Nat) : 0 < sz (spec cX L x j) := by
  show 0 < sz (if j = L then x else oone cX)
  by_cases h : j = L
  · rw [ite_eq_left h]; exact hx
  · rw [ite_eq_right h]; exact oone_pos

/-- Rocq: `Analysis.HowardVectors.spec_at`. -/
theorem spec_at (L : Nat) (x : CN cf cP) : spec cX L x L = x := ite_eq_left rfl

/-- Rocq: `Analysis.HowardVectors.spec_off`. -/
theorem spec_off (L : Nat) (x : CN cf cP) {j : Nat} (h : j ≠ L) : spec cX L x j = oone cX :=
  ite_eq_right h

/-- Rocq: `Analysis.HowardVectors.spec_mono`. -/
theorem spec_mono (L : Nat) {x x' : CN cf cP} (h : sz x ≤ sz x') (j : Nat) :
    sz (spec cX L x j) ≤ sz (spec cX L x' j) := by
  show sz (if j = L then x else oone cX) ≤ sz (if j = L then x' else oone cX)
  by_cases hj : j = L
  · rw [ite_eq_left hj, ite_eq_left hj]; exact h
  · rw [ite_eq_right hj, ite_eq_right hj]

/-- Rocq: `Analysis.HowardVectors.wm_lt_w`. -/
theorem wm_lt_w {w w' : CN cf cP} (y : CN cf cP) (hw : sz w < sz w') (hy : 0 < sz y) :
    sz (wm cX w y) < sz (wm cX w' y) :=
  lt_of_le_of_lt (nadd_zero_r _).ge
    (absorb w w' y [sz (wm cX w y)] hy hw (AllLe.mem ⟨le_refl _, trivial⟩))

/-- Rocq: `Analysis.HowardVectors.wm_lt_both`. -/
theorem wm_lt_both {w w' y y' : CN cf cP} (hw : sz w < sz w') (hy : sz y ≤ sz y')
    (hy' : 0 < sz y') : sz (wm cX w y) < sz (wm cX w' y') :=
  lt_of_le_of_lt (wm_mono (le_refl _) hy) (wm_lt_w y' hw hy')

/-- `box` is monotone above a level `i0`: levels below `i0` do not enter.
Rocq: `Analysis.HowardVectors.box_mono_from`. -/
theorem box_mono_from (i0 : Nat) {m n : Nat} {f f' g g' : vec cf cP} (hnm : n < m)
    (hf : ∀ j, i0 ≤ j → j ≤ m → sz (f' j) ≤ sz (f j))
    (hg : ∀ j, i0 ≤ j → j ≤ n → sz (g' j) ≤ sz (g j)) :
    ∀ i, i0 ≤ i → i ≤ m → sz (box cX n f' g' i) ≤ sz (box cX n f g i) := by
  intro i hi0 hi
  revert hi0
  refine down_ind (fun i => i0 ≤ i → sz (box cX n f' g' i) ≤ sz (box cX n f g i)) m
    (fun j hj ih hj0 => ?_) i hi
  match lt_or_le n j with
  | .inl h => rw [box_hi f' g' h, box_hi f g h]; exact hf j hj0 hj
  | .inr h =>
    rw [box_lo f' g' h, box_lo f g h]
    exact wm_mono (ih (j + 1) (Nat.lt_succ_self j) (Nat.lt_of_le_of_lt h hnm) (Nat.le_succ_of_le hj0))
      (oadd_mono (hf j hj0 hj) (hg j hj0 h))

/-- Rocq: `Analysis.HowardVectors.nadd3_le`. -/
theorem nadd3_le (a b c d : Ordinal.{0}) : (a ♯ b) ♯ c ≤ a ♯ (b ♯ (c ♯ d)) :=
  le_trans (nadd_assoc a b c).ge (nadd_le_nadd (le_refl a) (nadd_le_nadd (le_refl b) (nadd_le1 c d)))

/-- Rocq: `Analysis.HowardVectors.nadd4_le`. -/
theorem nadd4_le (a b c d : Ordinal.{0}) : ((a ♯ b) ♯ c) ♯ d ≤ a ♯ (b ♯ (c ♯ d)) :=
  le_trans (nadd_assoc (a ♯ b) c d).ge (nadd_assoc a b (c ♯ d)).ge

/-- Rocq: `Analysis.HowardVectors.sum4_perm`. -/
theorem sum4_perm (a b c d : Ordinal.{0}) : ((c ♯ d) ♯ b) ♯ a ≤ sumO [a, b, c, d] :=
  le_trans (nadd_comm _ a).le (nadd_le_nadd (le_refl a) (le_trans (nadd_comm _ b).le
    (nadd_le_nadd (le_refl b) (nadd_le_nadd (le_refl c) (nadd_zero_r d).ge))))

theorem oadd3_ge (a b c d : CN cf cP) : sz a ♯ (sz b ♯ (sz c ♯ sz d)) ≤ sz (a ⊕' (b ⊕' (c ⊕' d))) :=
  le_trans (nadd_le_nadd (le_refl _) (le_trans (nadd_le_nadd (le_refl _) (oadd_eq c d).ge)
    (oadd_eq b _).ge)) (oadd_eq a _).ge

/-- Rocq: `Analysis.HowardVectors.oadd3_le`. -/
theorem oadd3_le (a b c d : CN cf cP) : sz ((a ⊕' b) ⊕' c) ≤ sz (a ⊕' (b ⊕' (c ⊕' d))) :=
  le_trans (oadd_eq _ _).le (le_trans (nadd_le_nadd (oadd_eq a b).le (le_refl _))
    (le_trans (nadd3_le _ _ _ (sz d)) (oadd3_ge a b c d)))

/-- Rocq: `Analysis.HowardVectors.oadd4_le`. -/
theorem oadd4_le (a b c d : CN cf cP) : sz (((a ⊕' b) ⊕' c) ⊕' d) ≤ sz (a ⊕' (b ⊕' (c ⊕' d))) :=
  le_trans (oadd_eq _ _).le (le_trans (nadd_le_nadd (le_trans (oadd_eq _ _).le
    (nadd_le_nadd (oadd_eq a b).le (le_refl _))) (le_refl _))
    (le_trans (nadd4_le _ _ _ _) (oadd3_ge a b c d)))

/-- Rocq: `Analysis.HowardVectors.oadd_pos2`. -/
theorem oadd_pos2 (x y : CN cf cP) (h : 0 < sz y) : 0 < sz (x ⊕' y) := lt_of_lt_of_le h (oadd_le2 x y)

/-- Rocq: `Analysis.HowardVectors.oone_le_pos`. -/
theorem oone_le_pos (y : CN cf cP) (h : 0 < sz y) : sz (oone cX) ≤ sz y :=
  le_trans oone_eq.le (succ_least h)

/-! ### The step `R^O (Sup f) a b ⇒ b f (Rf f a b)`

The redex: `R^O (Sup f)` has `F` at level `L` and reads `Sup f = box 1 ones Fv`;
it is applied to `a` (level `k`) and `b` (level `k1+1`). The contractum applies
`b` to `f` (level 1) and to `Rf f a b` (level `k1`), where `Rf f` has `F' < F`
at level `L`. The gap at level `L` becomes a power of ω at level `k1+1`, which
absorbs the second copies of `b` and `f`; `f` is paid for by `Sup f`, which the
redex reads at the same levels. The core of the argument, over the vectors
`Q` and `Q'` of `R^O (Sup f) a` and `Rf f a`. -/

theorem ROS_core (k1 : Nat) (F F' : CN cf cP) (Q Q' B Fv : vec cf cP) (hk1 : 1 ≤ k1)
    (hQpos : ∀ j, 0 < sz (Q j)) (HQ'Q : ∀ j, sz (Q' j) ≤ sz (Q j))
    (HFvQ : ∀ j, j ≤ 1 → sz (Fv j) ≤ sz (Q j))
    (HQL : Q (k1 + 1 + 1) = F) (HQ'L : Q' (k1 + 1 + 1) = F') (hFF : sz F' < sz F) :
    ∀ i, i ≤ k1 →
      sz (box cX k1 (box cX 1 B Fv) (box cX (k1 + 1) Q' B) i) < sz (box cX (k1 + 1) Q B i) := by
  have h1 : 1 < k1 + 1 := Nat.lt_succ_of_le hk1
  have Hup : ∀ i, i ≤ k1 + 1 →
      sumO [sz (box cX k1 (box cX 1 B Fv) (box cX (k1 + 1) Q' B) i),
        sz (box cX (k1 + 1) Q' B i), sz (box cX 1 B Fv i)] < sz (box cX (k1 + 1) Q B i) := by
    refine down_ind _ (k1 + 1) (fun i hi ih => ?_)
    have Hy : 0 < sz (Q i ⊕' B i) := oadd_pos1 _ _ (hQpos i)
    have HWy : sz (Q' i ⊕' B i) ≤ sz (Q i ⊕' B i) := oadd_mono (HQ'Q i) (le_refl _)
    have HBy : sz (B i) ≤ sz (Q i ⊕' B i) := oadd_le2 _ _
    have HWi := box_lo (cX := cX) Q' B hi
    rw [box_lo Q B hi]
    match Nat.eq_or_lt_of_le hi with
    | .inl e =>
      subst e
      rw [box_hi (box cX 1 B Fv) _ (Nat.lt_succ_self k1), box_hi B Fv h1, HWi,
        box_hi Q B (Nat.lt_succ_self _), box_hi Q' B (Nat.lt_succ_self _), HQL, HQ'L]
      exact absorb F' F _ [_, _, _] Hy hFF (AllLe.mem ⟨le_trans HBy (wm_ge _ _),
        wm_mono (le_refl _) HWy, le_trans HBy (wm_ge _ _), trivial⟩)
    | .inr hlt =>
      have hik : i ≤ k1 := Nat.le_of_lt_succ hlt
      let E := box cX k1 (box cX 1 B Fv) (box cX (k1 + 1) Q' B) (i + 1) ⊕'
        (box cX (k1 + 1) Q' B (i + 1) ⊕' box cX 1 B Fv (i + 1))
      have HE : sz E < sz (box cX (k1 + 1) Q B (i + 1)) :=
        lt_of_le_of_lt
          (le_trans (oadd_eq _ _).le (le_trans (nadd_le_nadd (le_refl _) (oadd_eq _ _).le)
            (sumO3 _ _ _).ge))
          (ih (i + 1) (Nat.lt_succ_self i) (Nat.succ_le_succ hik))
      have HWE : sz (box cX (k1 + 1) Q' B (i + 1)) ≤ sz E := le_trans (oadd_le1 _ _) (oadd_le2 _ _)
      have HXE : sz (box cX 1 B Fv (i + 1)) ≤ sz E := le_trans (oadd_le2 _ _) (oadd_le2 _ _)
      have HXbound : sz (box cX 1 B Fv i) ≤ sz (wm cX E (Q i ⊕' B i)) ∧
          sz (wm cX (box cX k1 (box cX 1 B Fv) (box cX (k1 + 1) Q' B) (i + 1)) (box cX 1 B Fv i)) ≤
            sz (wm cX E (Q i ⊕' B i)) := by
        match lt_or_le 1 i with
        | .inr hi1 =>
          have HBF : sz (B i ⊕' Fv i) ≤ sz (Q i ⊕' B i) :=
            le_trans (oadd_eq _ _).le (le_trans (nadd_comm _ _).le
              (le_trans (nadd_le_nadd (HFvQ i hi1) (le_refl _)) (oadd_eq _ _).ge))
          rw [box_lo B Fv hi1]
          exact ⟨wm_mono HXE HBF, le_trans (wm_wm _ _ _).le
            (wm_mono (oadd_mono (le_refl _) (oadd_le2 _ _)) HBF)⟩
        | .inl hi1 =>
          rw [box_hi B Fv hi1]
          exact ⟨le_trans HBy (wm_ge _ _), wm_mono (oadd_le1 _ _) HBy⟩
      refine lt_of_le_of_lt (split_head _
        (sz (wm cX (box cX k1 (box cX 1 B Fv) (box cX (k1 + 1) Q' B) (i + 1)) (box cX 1 B Fv i)))
        (sz (wm cX (box cX k1 (box cX 1 B Fv) (box cX (k1 + 1) Q' B) (i + 1))
          (box cX (k1 + 1) Q' B i))) _ ?_) ?_
      · rw [box_lo (box cX 1 B Fv) _ hik]; exact (wm_add _ _ _).le
      refine absorb E _ _ [_, _, _, _] Hy HE (AllLe.mem ⟨HXbound.2, ?_, ?_, HXbound.1, trivial⟩)
      · rw [HWi]
        exact le_trans (wm_wm _ _ _).le (wm_mono (oadd_mono (le_refl _) (oadd_le1 _ _)) HWy)
      · rw [HWi]; exact wm_mono HWE HWy
  intro i hi
  exact lt_of_le_of_lt (le_sumO3 _ _ _) (Hup i (Nat.le_succ_of_le hi))

/-- Rocq: `Analysis.HowardVectors.ROS_decrease`. -/
theorem ROS_decrease (k k1 : Nat) (F F' : CN cf cP) (A B Fv : vec cf cP)
    (hk1 : 1 ≤ k1) (hk : k ≤ k1) (_hA : ∀ j, 0 < sz (A j)) (_hB : ∀ j, 0 < sz (B j))
    (_hFv : ∀ j, 0 < sz (Fv j)) (hF' : 0 < sz F') (hFF : sz F' < sz F) :
    ∀ i, i ≤ k1 →
      sz (box cX k1 (box cX 1 B Fv)
          (box cX (k1 + 1) (box cX k (box cX 1 (spec cX (k1 + 2) F') Fv) A) B) i) <
        sz (box cX (k1 + 1) (box cX k (box cX 1 (spec cX (k1 + 2) F) (box cX 1 (ones cX) Fv)) A) B i) := by
  have hF : 0 < sz F := lt_trans hF' hFF
  have hkL : k < k1 + 1 + 1 := Nat.lt_succ_of_le (Nat.le_succ_of_le hk)
  have h1L : 1 < k1 + 1 + 1 := Nat.lt_succ_of_le (Nat.le_succ_of_le hk1)
  have HQpos : ∀ j, 0 < sz (box cX k (box cX 1 (spec cX (k1 + 2) F) (box cX 1 (ones cX) Fv)) A j) :=
    box_pos k _ A (box_pos 1 _ _ (spec_pos _ _ hF))
  have HP'P : ∀ j, sz (box cX 1 (spec cX (k1 + 2) F') Fv j) ≤
      sz (box cX 1 (spec cX (k1 + 2) F) (box cX 1 (ones cX) Fv) j) := fun j =>
    box_mono (m := j + 2) (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_add_left 2 j))
      (fun j' _ => spec_mono _ (le_of_lt hFF) j')
      (fun j' hj' => le_trans (oadd_le2 _ _) (box_ge_sum _ _ hj')) j (Nat.le_add_right j 2)
  refine ROS_core k1 F F' _ _ B Fv hk1 HQpos (box_mono_all k HP'P (fun _ => le_refl _)) ?_ ?_ ?_ hFF
  · intro j hj
    exact le_trans (le_trans (oadd_le2 _ _) (box_ge_sum _ _ hj))
      (le_trans (oadd_le2 _ _) (le_trans (box_ge_sum _ _ hj) (box_ge_f _ _ _ _)))
  · rw [box_hi _ _ hkL, box_hi _ _ h1L]; exact spec_at _ _
  · rw [box_hi _ _ hkL, box_hi _ _ h1L]; exact spec_at _ _

/-! ### The step `Rf f a b n ⇒ R^O (f n) a b`

The redex: `Rf f` has `F'` at level `L` and reads `f`; it is applied to `a`,
`b` and finally to the numeral `n` (level 0). The contractum is
`R^O (f n) a b`, where `R^O (f n)` has `F < F'` and reads `f n = box 0 Fv Nv`.
Above level 0 the contractum is below `Rf f a b` by the gap at `L`; at level 0
the extra factor `ω^(f₁)` in `(f n)₀` is absorbed by the power of ω the redex
gains from `Rf f a b` at level 1. The core of the argument, over the vectors
`P`, `Mv`, `Q` and `Q'` of `R^O (f n)`, `f n`, `R^O (f n) a` and `Rf f a`. -/

theorem RF_core (k1 : Nat) (F F' : CN cf cP) (A B Fv Nv P Mv Q Q' : vec cf cP) (hk1 : 1 ≤ k1)
    (hQ'pos : ∀ j, 0 < sz (Q' j)) (hFF : sz F < sz F')
    (HQL : Q (k1 + 1 + 1) = F) (HQ'L : Q' (k1 + 1 + 1) = F')
    (HQQ : ∀ j, 1 ≤ j → sz (Q j) ≤ sz (Q' j))
    (hQ0 : Q 0 = wm cX (Q 1) (P 0 ⊕' A 0)) (hP0 : P 0 = wm cX (P 1) (oone cX ⊕' Mv 0))
    (hMv0 : Mv 0 = wm cX (Fv 1) (Fv 0 ⊕' Nv 0)) (hPQ1 : sz (P 1) ≤ sz (Q 1))
    (hFvQ' : ∀ j, j ≤ 1 → sz (Fv j) ≤ sz (Q' j)) (hAQ'0 : sz (A 0) ≤ sz (Q' 0)) :
    ∀ i, i ≤ k1 →
      sz (box cX (k1 + 1) Q B i) < sz (box cX 0 (box cX (k1 + 1) Q' B) Nv i) := by
  have hWpos : ∀ j, 0 < sz (box cX (k1 + 1) Q' B j) := box_pos _ _ _ hQ'pos
  have h1k : 1 ≤ k1 + 1 := Nat.le_succ_of_le hk1
  -- Above level 0, the contractum is below `Rf f a b`.
  have HC : ∀ i, i ≤ k1 + 1 + 1 → 1 ≤ i →
      sz (box cX (k1 + 1) Q B i) < sz (box cX (k1 + 1) Q' B i) := by
    refine down_ind _ (k1 + 1 + 1) (fun i hi ih h1i => ?_)
    match Nat.eq_or_lt_of_le hi with
    | .inl e =>
      subst e
      rw [box_hi Q B (Nat.lt_succ_self _), box_hi Q' B (Nat.lt_succ_self _), HQL, HQ'L]
      exact hFF
    | .inr hlt =>
      have hi' : i ≤ k1 + 1 := Nat.le_of_lt_succ hlt
      rw [box_lo Q B hi', box_lo Q' B hi']
      exact wm_lt_both (ih (i + 1) (Nat.lt_succ_self i) (Nat.succ_le_of_lt hlt) (Nat.le_succ_of_le h1i))
        (oadd_mono (HQQ i h1i) (le_refl _)) (oadd_pos1 _ _ (hQ'pos i))
  -- Level 1, with room for the exponents that level 0 needs.
  have H1 : sumO [sz (box cX (k1 + 1) Q B 1), sz (Q 1), sz (P 1), sz (Fv 1)] <
      sz (box cX (k1 + 1) Q' B 1) := by
    have Hy : 0 < sz (Q' 1 ⊕' B 1) := oadd_pos1 _ _ (hQ'pos 1)
    have HQy : sz (Q 1) ≤ sz (wm cX (box cX (k1 + 1) Q B (1 + 1)) (Q' 1 ⊕' B 1)) :=
      le_trans (HQQ 1 (Nat.le_refl 1)) (le_trans (oadd_le1 _ _) (wm_ge _ _))
    rw [box_lo Q' B h1k]
    refine absorb (box cX (k1 + 1) Q B (1 + 1)) _ _ [_, _, _, _] Hy
      (HC (1 + 1) (Nat.le_succ_of_le (Nat.succ_le_succ hk1)) (Nat.le_succ 1))
      (AllLe.mem ⟨?_, HQy, le_trans hPQ1 HQy, ?_, trivial⟩)
    · rw [box_lo Q B h1k]
      exact wm_mono (le_refl _) (oadd_mono (HQQ 1 (Nat.le_refl 1)) (le_refl _))
    · exact le_trans (hFvQ' 1 (Nat.le_refl 1)) (le_trans (oadd_le1 _ _) (wm_ge _ _))
  -- Level 0.
  have H0 : sz (box cX (k1 + 1) Q B 0) < sz (box cX 0 (box cX (k1 + 1) Q' B) Nv 0) := by
    rw [box_lo (box cX (k1 + 1) Q' B) Nv (Nat.le_refl 0), box_hi (box cX (k1 + 1) Q' B) Nv Nat.zero_lt_one]
    have Hy0 : 0 < sz (box cX (k1 + 1) Q' B 0 ⊕' Nv 0) := oadd_pos1 _ _ (hWpos 0)
    let R1 := box cX (k1 + 1) Q B 1
    let E0 := R1 ⊕' (Q 1 ⊕' (P 1 ⊕' Fv 1))
    have HE0 : sz E0 < sz (box cX (k1 + 1) Q' B 1) := lt_of_le_of_lt (oadd_sumO4 _ _ _ _) H1
    let RQ := R1 ⊕' Q 1
    let RQP := RQ ⊕' P 1
    have E1 : sz (box cX (k1 + 1) Q B 0) ≈ sz (wm cX R1 (Q 0)) ♯ sz (wm cX R1 (B 0)) := by
      rw [box_lo Q B (Nat.zero_le _)]; exact wm_add _ _ _
    have E2 : sz (wm cX R1 (Q 0)) ≈ sz (wm cX RQ (P 0)) ♯ sz (wm cX RQ (A 0)) := by
      rw [hQ0]; exact equiv_trans (wm_wm _ _ _) (wm_add _ _ _)
    have E3 : sz (wm cX RQ (P 0)) ≈ sz (wm cX RQP (oone cX)) ♯ sz (wm cX RQP (Mv 0)) := by
      rw [hP0]; exact equiv_trans (wm_wm _ _ _) (wm_add _ _ _)
    have E4 : sz (wm cX RQP (Mv 0)) ≈ sz (wm cX (RQP ⊕' Fv 1) (Fv 0 ⊕' Nv 0)) := by
      rw [hMv0]; exact wm_wm _ _ _
    refine lt_of_le_of_lt (le_trans E1.le (le_trans (nadd_le_nadd (le_trans E2.le
      (nadd_le_nadd (le_trans E3.le (nadd_le_nadd (le_refl _) E4.le)) (le_refl _))) (le_refl _))
      (sum4_perm _ _ _ _))) ?_
    have hQ'W : sz (Q' 0) ≤ sz (box cX (k1 + 1) Q' B 0) := box_ge_f _ _ _ 0
    have hBW : sz (B 0) ≤ sz (box cX (k1 + 1) Q' B 0) := by
      rw [box_lo Q' B (Nat.zero_le _)]; exact le_trans (oadd_le2 _ _) (wm_ge _ _)
    refine absorb E0 _ _ [_, _, _, _] Hy0 HE0 (AllLe.mem ⟨?_, ?_, ?_, ?_, trivial⟩)
    · exact wm_mono (oadd_le1 _ _) (le_trans hBW (oadd_le1 _ _))
    · exact wm_mono (oadd_mono (le_refl _) (oadd_le1 _ _))
        (le_trans hAQ'0 (le_trans hQ'W (oadd_le1 _ _)))
    · exact wm_mono (oadd3_le _ _ _ (Fv 1)) (oone_le_pos _ Hy0)
    · exact wm_mono (oadd4_le _ _ _ _)
        (oadd_mono (le_trans (hFvQ' 0 (Nat.zero_le 1)) hQ'W) (le_refl _))
  intro i hi
  match i with
  | 0 => exact H0
  | i + 1 =>
    rw [box_hi (box cX (k1 + 1) Q' B) Nv (Nat.zero_lt_succ i)]
    exact HC (i + 1) (Nat.le_succ_of_le (Nat.le_succ_of_le hi)) (Nat.succ_le_succ (Nat.zero_le i))

/-- Rocq: `Analysis.HowardVectors.RF_decrease`. -/
theorem RF_decrease (k k1 : Nat) (F F' : CN cf cP) (A B Fv Nv : vec cf cP)
    (hk1 : 1 ≤ k1) (hk : k ≤ k1) (_hA : ∀ j, 0 < sz (A j)) (_hB : ∀ j, 0 < sz (B j))
    (_hFv : ∀ j, 0 < sz (Fv j)) (_hNv : ∀ j, 0 < sz (Nv j)) (hF : 0 < sz F) (hFF : sz F < sz F') :
    ∀ i, i ≤ k1 →
      sz (box cX (k1 + 1) (box cX k (box cX 1 (spec cX (k1 + 2) F) (box cX 0 Fv Nv)) A) B i) <
        sz (box cX 0 (box cX (k1 + 1) (box cX k (box cX 1 (spec cX (k1 + 2) F') Fv) A) B) Nv i) := by
  have hF' : 0 < sz F' := lt_trans hF hFF
  have hkL : k < k1 + 1 + 1 := Nat.lt_succ_of_le (Nat.le_succ_of_le hk)
  have h1L : 1 < k1 + 1 + 1 := Nat.lt_succ_of_le (Nat.le_succ_of_le hk1)
  have HMv1 : ∀ j, 1 ≤ j → box cX 0 Fv Nv j = Fv j := fun j hj => box_hi Fv Nv hj
  have HPP : ∀ j, 1 ≤ j → sz (box cX 1 (spec cX (k1 + 2) F) (box cX 0 Fv Nv) j) ≤
      sz (box cX 1 (spec cX (k1 + 2) F') Fv j) := fun j hj =>
    box_mono_from 1 (m := j + 2) (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_add_left 2 j))
      (fun j' _ _ => spec_mono _ (le_of_lt hFF) j')
      (fun j' h1 _ => by rw [HMv1 j' h1]) j hj (Nat.le_add_right j 2)
  have h0L : (0 : Nat) ≠ k1 + 2 := fun h => succ_ne_zero' (k1 + 1) h.symm
  refine RF_core k1 F F' A B Fv Nv _ (box cX 0 Fv Nv) _ _ hk1
    (box_pos k _ A (box_pos 1 _ Fv (spec_pos _ _ hF'))) hFF ?_ ?_
    (fun j hj => box_mono_from 1 (m := j + k + 1) (Nat.lt_succ_of_le (Nat.le_add_left k j))
      (fun j' h1 _ => HPP j' h1) (fun _ _ _ => le_refl _) j hj
      (Nat.le_succ_of_le (Nat.le_add_right j k)))
    (box_lo _ A (Nat.zero_le k)) ?_ ?_ (box_ge_f k _ A 1)
    (fun j hj => le_trans (oadd_le2 _ _) (le_trans (box_ge_sum _ _ hj) (box_ge_f _ _ _ _)))
    (le_trans (oadd_le2 _ _) (box_ge_sum _ _ (Nat.zero_le k)))
  · rw [box_hi _ _ hkL, box_hi _ _ h1L]; exact spec_at _ _
  · rw [box_hi _ _ hkL, box_hi _ _ h1L]; exact spec_at _ _
  · rw [box_lo _ _ (Nat.zero_le 1), spec_off _ _ h0L]
  · rw [box_lo Fv Nv (Nat.le_refl 0), box_hi Fv Nv Nat.zero_lt_one]

end howard_vectors

end ConstructiveOrdinals.HowardVectors
