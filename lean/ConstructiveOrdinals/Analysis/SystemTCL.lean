import ConstructiveOrdinals.Notation.V
import ConstructiveOrdinals.Analysis.HowardVectors

/-!
# Strong normalization of combinatory System T below ε₀

Port of `Ordinal/Analysis/SystemTCL.v`.

Gödel's T in combinatory form, with pairs, and the ordinal assignment of
Howard and Schütte: each term gets a vector of ordinals below ε₀, indexed by
type levels, and every reduction step decreases it. The projections reduce
like `K`, so pairs need nothing new.

The vectors and their combinatorics (`box`, the decrease lemmas for `S` and
the recursor) are those of `HowardVectors`, which develops them for any
Cantor notation system; here they are instantiated with the normal V forms
(`VNotation`), so every ordinal is below ε₀.

Lean notes:

- Rocq's abbreviations for the instantiated toolkit are local notations.
- Arithmetic on levels is done by hand, since `omega` uses `propext`.
-/

namespace ConstructiveOrdinals.SystemTCL

open Ordinal VNotation NaturalProduct CantorDecomposition HowardVectors

/-! ## Ordinals: normal V forms

The entries of the vectors are normal V forms, with the natural sum and
products by powers of ω of `HowardVectors`. -/

/-- The Cantor decomposition of V forms. -/
abbrev VFX : HasCantorDecomposition VForm.denote VForm.IsNormal := VForm.hasCantorDecomposition

/-- Normal V forms. -/
abbrev ON : Type := CN VForm.denote VForm.IsNormal

/-- Vectors of normal V forms. -/
abbrev vec : Type := HowardVectors.vec VForm.denote VForm.IsNormal

local notation "box" => HowardVectors.box VFX
local notation "vspec" => HowardVectors.vspec VFX
local notation "gen" => HowardVectors.gen VFX
local notation "oone" => HowardVectors.oone VFX
local notation "onat" => HowardVectors.onat VFX
local notation "oexp" => HowardVectors.oexp VFX
local notation "oomega" => HowardVectors.oomega VFX

/-- Rocq: `Analysis.SystemTCL.ON_below_ε0`. -/
theorem ON_below_ε0 (x : ON) : sz x < ε 0 := VForm.below_ε₀ x.v

/-! ## Combinatory System T

Base type `N`, function types and product types. `lev (A × B)` is the larger
of the two levels. -/

/-- Rocq: `Analysis.SystemTCL.ty`. -/
inductive Ty : Type where
  | TN : Ty
  | TAr : Ty → Ty → Ty
  | TPr : Ty → Ty → Ty
  deriving DecidableEq

open Ty

/-- Rocq: `Analysis.SystemTCL.lev`. -/
def lev : Ty → Nat
  | TN => 0
  | TAr A B => Nat.max (lev A + 1) (lev B)
  | TPr A B => Nat.max (lev A) (lev B)

/-- Terms; applications are annotated with the type of the argument.
Rocq: `Analysis.SystemTCL.term`. -/
inductive Term : Type where
  | var : Nat → Term
  /-- `K_{A,B} : A → B → A` -/
  | Kc : Ty → Ty → Term
  /-- `S_{A,B,C} : (A → B → C) → (A → B) → A → C` -/
  | Sc : Ty → Ty → Ty → Term
  | Zc : Term
  | Suc : Term
  /-- `R_C : N → C → (N → C → C) → C` -/
  | Rc : Ty → Term
  /-- `P_{A,B} : A → B → A × B` -/
  | Pc : Ty → Ty → Term
  /-- `π₁ : A × B → A` -/
  | P1c : Ty → Ty → Term
  /-- `π₂ : A × B → B` -/
  | P2c : Ty → Ty → Term
  | app : Ty → Term → Term → Term

open Term

/-- Rocq: `Analysis.SystemTCL.typing`. -/
inductive Typing (Γ : List Ty) : Term → Ty → Prop where
  | var (x : Nat) (A : Ty) : List.nthError Γ x = some A → Typing Γ (var x) A
  | K (A B : Ty) : Typing Γ (Kc A B) (TAr A (TAr B A))
  | S (A B C : Ty) : Typing Γ (Sc A B C) (TAr (TAr A (TAr B C)) (TAr (TAr A B) (TAr A C)))
  | Z : Typing Γ Zc TN
  | Suc : Typing Γ Suc (TAr TN TN)
  | R (C : Ty) : Typing Γ (Rc C) (TAr TN (TAr C (TAr (TAr TN (TAr C C)) C)))
  | P (A B : Ty) : Typing Γ (Pc A B) (TAr A (TAr B (TPr A B)))
  | P1 (A B : Ty) : Typing Γ (P1c A B) (TAr (TPr A B) A)
  | P2 (A B : Ty) : Typing Γ (P2c A B) (TAr (TPr A B) B)
  | app (A B : Ty) (M N : Term) : Typing Γ M (TAr A B) → Typing Γ N A → Typing Γ (app A M N) B

/-- Rocq: `Analysis.SystemTCL.num`. -/
def num : Nat → Term
  | 0 => Zc
  | n + 1 => app TN Suc (num n)

/-- The numeral, if any, given a function term applied at type `ty` and the
numeral of the argument; every case is spelled out, since a wildcard would
make the definition depend on `propext`. -/
def isNumApp : Ty → Term → Option Nat → Option Nat
  | TN, Suc, o => o.map Nat.succ
  | TN, var _, _ => none
  | TN, Kc _ _, _ => none
  | TN, Sc _ _ _, _ => none
  | TN, Zc, _ => none
  | TN, Rc _, _ => none
  | TN, Pc _ _, _ => none
  | TN, P1c _ _, _ => none
  | TN, P2c _ _, _ => none
  | TN, app _ _ _, _ => none
  | TAr _ _, _, _ => none
  | TPr _ _, _, _ => none

/-- Rocq: `Analysis.SystemTCL.is_num`. -/
def isNum : Term → Option Nat
  | Zc => some 0
  | app A M t => isNumApp A M (isNum t)
  | var _ => none
  | Kc _ _ => none
  | Sc _ _ _ => none
  | Suc => none
  | Rc _ => none
  | Pc _ _ => none
  | P1c _ _ => none
  | P2c _ _ => none

/-- Rocq: `Analysis.SystemTCL.is_num_num`. -/
theorem isNum_num : ∀ n, isNum (num n) = some n
  | 0 => rfl
  | n + 1 => by
    show (isNum (num n)).map Nat.succ = some (n + 1)
    rw [isNum_num n]; rfl

theorem isNumApp_spec : ∀ (A : Ty) (M : Term) (o : Option Nat) (n : Nat),
    isNumApp A M o = some n → A = TN ∧ M = Suc ∧ ∃ k, o = some k ∧ n = k + 1
  | TN, Suc, some k, _, h => ⟨rfl, rfl, k, rfl, (Option.some.inj h).symm⟩
  | TN, Suc, none, _, h => nomatch h
  | TN, var _, _, _, h => nomatch h
  | TN, Kc _ _, _, _, h => nomatch h
  | TN, Sc _ _ _, _, _, h => nomatch h
  | TN, Zc, _, _, h => nomatch h
  | TN, Rc _, _, _, h => nomatch h
  | TN, Pc _ _, _, _, h => nomatch h
  | TN, P1c _ _, _, _, h => nomatch h
  | TN, P2c _ _, _, _, h => nomatch h
  | TN, app _ _ _, _, _, h => nomatch h
  | TAr _ _, _, _, _, h => nomatch h
  | TPr _ _, _, _, _, h => nomatch h

/-- Rocq: `Analysis.SystemTCL.is_num_spec`. -/
theorem isNum_spec : ∀ (t : Term) (n : Nat), isNum t = some n → t = num n
  | Zc, n, h => by cases h; rfl
  | app A M t, n, h => by
    obtain ⟨rfl, rfl, k, hk, rfl⟩ := isNumApp_spec A M (isNum t) n h
    rw [isNum_spec t k hk]; rfl
  | var _, _, h => nomatch h
  | Kc _ _, _, h => nomatch h
  | Sc _ _ _, _, h => nomatch h
  | Suc, _, h => nomatch h
  | Rc _, _, h => nomatch h
  | Pc _ _, _, h => nomatch h
  | P1c _ _, _, h => nomatch h
  | P2c _ _, _, h => nomatch h

/-- Reduction. The recursor reduces when its first argument is a numeral, as
in Howard (1970); every closed term of type `N` still reduces to a numeral
(`T_value`). Rocq: `Analysis.SystemTCL.step`. -/
inductive Step : Term → Term → Prop where
  | K (A B X Y : Ty) (a b : Term) : Step (app Y (app X (Kc A B) a) b) a
  | S (A B C X Y W : Ty) (a b c : Term) :
      Step (app W (app Y (app X (Sc A B C) a) b) c) (app B (app A a c) (app A b c))
  | R0 (C X Y W : Ty) (t a b : Term) : isNum t = some 0 → Step (app W (app Y (app X (Rc C) t) a) b) a
  | RS (C X Y W : Ty) (t : Term) (n : Nat) (a b : Term) : isNum t = some (n + 1) →
      Step (app W (app Y (app X (Rc C) t) a) b)
        (app C (app TN b (num n)) (app (TAr TN (TAr C C)) (app C (app TN (Rc C) (num n)) a) b))
  | P1 (A B C D X Y Z : Ty) (a b : Term) : Step (app X (P1c A B) (app Y (app Z (Pc C D) a) b)) a
  | P2 (A B C D X Y Z : Ty) (a b : Term) : Step (app X (P2c A B) (app Y (app Z (Pc C D) a) b)) b
  | l (A : Ty) (M M' N : Term) : Step M M' → Step (app A M N) (app A M' N)
  | r (A : Ty) (M N N' : Term) : Step N N' → Step (app A M N) (app A M N')

/-- Rocq: `Analysis.SystemTCL.num_normal`. -/
theorem num_normal : ∀ (n : Nat) (M : Term), Step (num n) M → False
  | 0, _, h => nomatch h
  | n + 1, _, h => by
    cases h with
    | l _ _ _ _ h => nomatch h
    | r _ _ _ _ h => exact num_normal n _ h

/-! ## Typing facts -/

/-- Rocq: `Analysis.SystemTCL.typing_app`. -/
theorem typing_app {Γ : List Ty} {A : Ty} {M N : Term} {T : Ty} (h : Typing Γ (app A M N) T) :
    Typing Γ M (TAr A T) ∧ Typing Γ N A := by
  cases h with
  | app _ _ _ _ h1 h2 => exact ⟨h1, h2⟩

/-- Rocq: `Analysis.SystemTCL.typing_unique`. -/
theorem typing_unique {Γ : List Ty} {M : Term} {A : Ty} (h : Typing Γ M A) :
    ∀ {B : Ty}, Typing Γ M B → A = B := by
  induction h with
  | var x A hx => intro B hB; cases hB with | var _ _ hx' => exact Option.some.inj (hx.symm.trans hx')
  | K => intro B hB; cases hB; rfl
  | S => intro B hB; cases hB; rfl
  | Z => intro B hB; cases hB; rfl
  | Suc => intro B hB; cases hB; rfl
  | R => intro B hB; cases hB; rfl
  | P => intro B hB; cases hB; rfl
  | P1 => intro B hB; cases hB; rfl
  | P2 => intro B hB; cases hB; rfl
  | app A B M N _ _ ihM _ =>
    intro B' hB
    cases hB with
    | app _ _ _ _ h1 _ => cases ihM h1; rfl

/-- Rocq: `Analysis.SystemTCL.typing_num`. -/
theorem typing_num (Γ : List Ty) : ∀ n, Typing Γ (num n) TN
  | 0 => .Z
  | n + 1 => .app _ _ _ _ .Suc (typing_num Γ n)

/-- Rocq: `Analysis.SystemTCL.subject_reduction`. -/
theorem subject_reduction {Γ : List Ty} {M M' : Term} (h : Step M M') :
    ∀ {A : Ty}, Typing Γ M A → Typing Γ M' A := by
  induction h with
  | K A B X Y a b =>
    intro T hT
    obtain ⟨h1, _⟩ := typing_app hT
    obtain ⟨h1, h2⟩ := typing_app h1
    cases h1; exact h2
  | S A B C X Y W a b c =>
    intro T hT
    obtain ⟨h1, hc⟩ := typing_app hT
    obtain ⟨h1, hb⟩ := typing_app h1
    obtain ⟨h1, ha⟩ := typing_app h1
    cases h1
    exact .app _ _ _ _ (.app _ _ _ _ ha hc) (.app _ _ _ _ hb hc)
  | R0 C X Y W t a b _ =>
    intro T hT
    obtain ⟨h1, _⟩ := typing_app hT
    obtain ⟨h1, ha⟩ := typing_app h1
    obtain ⟨h1, _⟩ := typing_app h1
    cases h1; exact ha
  | RS C X Y W t n a b _ =>
    intro T hT
    obtain ⟨h1, hb⟩ := typing_app hT
    obtain ⟨h1, ha⟩ := typing_app h1
    obtain ⟨h1, _⟩ := typing_app h1
    cases h1
    exact .app _ _ _ _ (.app _ _ _ _ hb (typing_num Γ n))
      (.app _ _ _ _ (.app _ _ _ _ (.app _ _ _ _ (.R _) (typing_num Γ n)) ha) hb)
  | P1 A B C D X Y Z a b =>
    intro T hT
    obtain ⟨h1, hp⟩ := typing_app hT
    cases h1
    obtain ⟨h2, _⟩ := typing_app hp
    obtain ⟨h3, ha⟩ := typing_app h2
    cases h3; exact ha
  | P2 A B C D X Y Z a b =>
    intro T hT
    obtain ⟨h1, hp⟩ := typing_app hT
    cases h1
    obtain ⟨h2, hb⟩ := typing_app hp
    obtain ⟨h3, _⟩ := typing_app h2
    cases h3; exact hb
  | l A M M' N _ ih =>
    intro T hT
    obtain ⟨h1, h2⟩ := typing_app hT
    exact .app _ _ _ _ (ih h1) h2
  | r A M N N' _ ih =>
    intro T hT
    obtain ⟨h1, h2⟩ := typing_app hT
    exact .app _ _ _ _ h1 (ih h2)

/-! ## The ordinal assignment -/

/-- Rocq: `Analysis.SystemTCL.ones`. -/
def ones : vec := fun _ => oone

/-- The vector of an application, given those of the function and the
argument. A recursor applied to a numeral gets `vspec`. -/
def measApp (A : Ty) (M N : Term) (mM mN : vec) : vec :=
  match M with
  | Rc C =>
    match isNum N with
    | some n => vspec (lev C) n
    | none => box (lev A) (gen (lev C)) mN
  | var _ => box (lev A) mM mN
  | Kc _ _ => box (lev A) mM mN
  | Sc _ _ _ => box (lev A) mM mN
  | Zc => box (lev A) mM mN
  | Suc => box (lev A) mM mN
  | Pc _ _ => box (lev A) mM mN
  | P1c _ _ => box (lev A) mM mN
  | P2c _ _ => box (lev A) mM mN
  | app _ _ _ => box (lev A) mM mN

/-- Rocq: `Analysis.SystemTCL.meas`. -/
def meas : Term → vec
  | Rc C => gen (lev C)
  | app A M N => measApp A M N (meas M) (meas N)
  | var _ => ones
  | Kc _ _ => ones
  | Sc _ _ _ => ones
  | Zc => ones
  | Suc => ones
  | Pc _ _ => ones
  | P1c _ _ => ones
  | P2c _ _ => ones

/-- Rocq: `Analysis.SystemTCL.meas_app`. -/
theorem meas_app (A : Ty) {M : Term} (N : Term) (h : ∀ C, M ≠ Rc C) :
    meas (app A M N) = box (lev A) (meas M) (meas N) := by
  cases M with
  | Rc C => exact absurd rfl (h C)
  | _ => rfl

/-- Rocq: `Analysis.SystemTCL.meas_app_nonum`. -/
theorem meas_app_nonum (A : Ty) (M : Term) {N : Term} (h : isNum N = none) :
    meas (app A M N) = box (lev A) (meas M) (meas N) := by
  cases M with
  | Rc C =>
    show (match isNum N with
      | some n => vspec (lev C) n
      | none => box (lev A) (gen (lev C)) (meas N)) = _
    rw [h]; rfl
  | _ => rfl

/-- Rocq: `Analysis.SystemTCL.vspec_le_gen`. -/
theorem vspec_le_gen (k n j : Nat) : sz (vspec k n j) ≤ sz (gen k j) := by
  show sz (if j = k + 2 then onat (n + 1) else oone) ≤ sz (if j = k + 2 then oomega else oone)
  by_cases h : j = k + 2
  · rw [ite_eq_left h, ite_eq_left h]
    exact le_of_lt (lt_of_le_of_lt (onat_eq _).le (lt_of_lt_of_le (index_lt ω ⟨n + 1⟩) oomega_eq.ge))
  · rw [ite_eq_right h, ite_eq_right h]

/-- The vector of a numeral-applied recursor is at most that of the unapplied
recursor applied to the numeral. Rocq: `Analysis.SystemTCL.meas_app_le`. -/
theorem meas_app_le (A : Ty) (M N : Term) (j : Nat) :
    sz (meas (app A M N) j) ≤ sz (box (lev A) (meas M) (meas N) j) := by
  cases M with
  | Rc C =>
    show sz ((match isNum N with
      | some n => vspec (lev C) n
      | none => box (lev A) (gen (lev C)) (meas N)) j) ≤ _
    cases isNum N with
    | some n => exact le_trans (vspec_le_gen _ _ _) (box_ge_f _ _ _ _)
    | none => exact le_refl _
  | _ => exact le_refl _

/-- Rocq: `Analysis.SystemTCL.ones_pos`. -/
theorem ones_pos (j : Nat) : 0 < sz (ones j) := oone_pos

/-- Rocq: `Analysis.SystemTCL.meas_pos`. -/
theorem meas_pos : ∀ (M : Term) (j : Nat), 0 < sz (meas M j)
  | Rc C, j => gen_pos _ j
  | app A M N, j => by
    cases M with
    | Rc C =>
      show 0 < sz ((match isNum N with
        | some n => vspec (lev C) n
        | none => box (lev A) (gen (lev C)) (meas N)) j)
      cases isNum N with
      | some n => exact vspec_pos _ _ _
      | none => exact box_pos _ _ _ (gen_pos _) j
    | _ => exact box_pos _ _ _ (meas_pos _) j
  | var _, _ => oone_pos
  | Kc _ _, _ => oone_pos
  | Sc _ _ _, _ => oone_pos
  | Zc, _ => oone_pos
  | Suc, _ => oone_pos
  | Pc _ _, _ => oone_pos
  | P1c _ _, _ => oone_pos
  | P2c _ _, _ => oone_pos

/-- Rocq: `Analysis.SystemTCL.one_lt_oexp_onat`. -/
theorem one_lt_oexp_onat (n : Nat) : sz oone < sz (oexp (onat (n + 1))) :=
  lt_of_le_of_lt oone_eq.le
    (lt_of_le_of_lt (pow_zero ω).ge
      (lt_of_lt_of_le (pow_lt_pow_right omega_gt1
        (lt_of_lt_of_le (ofNat_increasing (Nat.zero_lt_succ n)) (onat_eq (n + 1)).ge))
        (oexp_eq _).ge))

/-- Rocq: `Analysis.SystemTCL.num_meas`. -/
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

/-! ## Every reduction step decreases the assignment

`decr m f g`: `g` is at most `f` at every level up to `m`, and below it at
level `0`. -/

/-- Rocq: `Analysis.SystemTCL.decr`. -/
def Decr (m : Nat) (f g : vec) : Prop := sz (g 0) < sz (f 0) ∧ ∀ i, i ≤ m → sz (g i) ≤ sz (f i)

/-- Rocq: `Analysis.SystemTCL.decr_of_lt`. -/
theorem decr_of_lt {m : Nat} {f g : vec} (h : ∀ i, i ≤ m → sz (g i) < sz (f i)) : Decr m f g :=
  ⟨h 0 (Nat.zero_le m), fun i hi => le_of_lt (h i hi)⟩

/-- Rocq: `Analysis.SystemTCL.meas_R_num`. -/
theorem meas_R_num (A C : Ty) {t : Term} {n : Nat} (h : isNum t = some n) :
    meas (app A (Rc C) t) = vspec (lev C) n := by
  show (match isNum t with
    | some n => vspec (lev C) n
    | none => box (lev A) (gen (lev C)) (meas t)) = _
  rw [h]

theorem max_succ_self (k : Nat) : Nat.max (k + 1) k = k + 1 :=
  ite_eq_right (Nat.not_succ_le_self k)

/-- Rocq: `Analysis.SystemTCL.lev_rec_step`. -/
theorem lev_rec_step (C : Ty) : lev (TAr TN (TAr C C)) = lev C + 1 := by
  show Nat.max (0 + 1) (Nat.max (lev C + 1) (lev C)) = lev C + 1
  rw [max_succ_self]
  exact ite_eq_left (Nat.succ_le_succ (Nat.zero_le _))

/-- Rocq: `Analysis.SystemTCL.step_not_Rc`. -/
theorem step_not_Rc (C : Ty) (M : Term) (h : Step (Rc C) M) : False := nomatch h

theorem lt_max_succ (a b : Nat) : a < Nat.max (a + 1) b :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self a) (Nat.le_max_left _ _)

/-- Rocq: `Analysis.SystemTCL.step_decreases`. -/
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
    obtain ⟨h1, _⟩ := typing_app hT
    obtain ⟨h1, _⟩ := typing_app h1
    obtain ⟨h1, _⟩ := typing_app h1
    cases h1
    refine decr_of_lt (fun i hi => ?_)
    refine lt_of_le_of_lt (le_trans (meas_app_le _ _ _ i)
      (box_mono_all _ (meas_app_le _ _ _) (meas_app_le _ _ _) i)) ?_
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
    refine lt_of_le_of_lt (le_trans (meas_app_le _ _ _ i)
      (box_mono_all _ (meas_app_le _ _ _) (fun j => by rw [Erec]) i)) ?_
    exact R_decrease (lev C) n (meas a) (meas b) (meas (num n)) (meas_pos a) (meas_pos b)
      (num_meas n) i hi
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
    obtain ⟨hM, _⟩ := typing_app hT
    obtain ⟨IH0, IHle⟩ := ih hM
    have hnr : ∀ C, M ≠ Rc C := fun C e => by subst e; exact step_not_Rc C _ hs
    rw [meas_app A0 N hnr]
    have hnm : lev A0 < lev (TAr A0 T) := lt_max_succ _ _
    exact ⟨lt_of_le_of_lt (meas_app_le _ _ _ 0)
        (box_lt0 hnm IHle (fun _ _ => le_refl _) (.inl IH0)),
      fun i hi => le_trans (meas_app_le _ _ _ i)
        (box_mono hnm IHle (fun _ _ => le_refl _) i (Nat.le_trans hi (Nat.le_max_right _ _)))⟩
  | r A0 M N N' hs ih =>
    intro Γ T hT
    obtain ⟨_, hN⟩ := typing_app hT
    obtain ⟨IH0, IHle⟩ := ih hN
    have hn : isNum N = none := by
      cases e : isNum N with
      | none => rfl
      | some k => rw [isNum_spec N k e] at hs; exact (num_normal k _ hs).elim
    rw [meas_app_nonum A0 M hn]
    have hnm : lev A0 < lev (TAr A0 T) := lt_max_succ _ _
    exact ⟨lt_of_le_of_lt (meas_app_le _ _ _ 0)
        (box_lt0 hnm (fun _ _ => le_refl _) IHle (.inr IH0)),
      fun i hi => le_trans (meas_app_le _ _ _ i)
        (box_mono hnm (fun _ _ => le_refl _) IHle i (Nat.le_trans hi (Nat.le_max_right _ _)))⟩

/-! ## Strong normalization -/

/-- Rocq: `Analysis.SystemTCL.SN`. -/
def SN (M : Term) : Prop := Acc (fun N M => Step M N) M

/-- Rocq: `Analysis.SystemTCL.typed_SN`. -/
theorem typed_SN {Γ : List Ty} {M : Term} {A : Ty} (h : Typing Γ M A) : SN M := by
  have key : ∀ x : Ordinal.{0}, ∀ (M : Term) (A : Ty), Typing Γ M A → sz (meas M 0) ≤ x → SN M := by
    intro x
    induction x using lt_wf.induction with
    | _ x ih =>
      intro M A hM hx
      refine Acc.intro M (fun M' hs => ?_)
      exact ih _ (lt_of_lt_of_le (step_decreases hs hM).1 hx) M' A (subject_reduction hs hM) (le_refl _)
  exact key _ M A h (le_refl _)

/-- The ordinal of a term is a notation, so below ε₀. Rocq: `Analysis.SystemTCL.meas_below_ε0`. -/
theorem meas_below_ε0 (M : Term) : sz (meas M 0) < ε 0 := ON_below_ε0 _

/-! ## Confluence

By Takahashi's method: parallel reduction, and the complete development
`cd M`, which contracts every redex of `M` at once. -/

/-- Rocq: `Analysis.SystemTCL.star`. -/
inductive Star : Term → Term → Prop where
  | refl (M : Term) : Star M M
  | step (M N P : Term) : Step M N → Star N P → Star M P

/-- Rocq: `Analysis.SystemTCL.star_trans`. -/
theorem star_trans {M N P : Term} (h : Star M N) (h' : Star N P) : Star M P := by
  induction h with
  | refl => exact h'
  | step _ _ _ hs _ ih => exact .step _ _ _ hs (ih h')

/-- Rocq: `Analysis.SystemTCL.star_one`. -/
theorem star_one {M N : Term} (h : Step M N) : Star M N := .step _ _ _ h (.refl _)

/-- Rocq: `Analysis.SystemTCL.star_app_l`. -/
theorem star_app_l (A : Ty) {M M' : Term} (N : Term) (h : Star M M') : Star (app A M N) (app A M' N) := by
  induction h with
  | refl => exact .refl _
  | step _ _ _ hs _ ih => exact .step _ _ _ (.l _ _ _ _ hs) ih

/-- Rocq: `Analysis.SystemTCL.star_app_r`. -/
theorem star_app_r (A : Ty) (M : Term) {N N' : Term} (h : Star N N') : Star (app A M N) (app A M N') := by
  induction h with
  | refl => exact .refl _
  | step _ _ _ hs _ ih => exact .step _ _ _ (.r _ _ _ _ hs) ih

/-- Rocq: `Analysis.SystemTCL.star_app`. -/
theorem star_app (A : Ty) {M M' N N' : Term} (hM : Star M M') (hN : Star N N') :
    Star (app A M N) (app A M' N') :=
  star_trans (star_app_l A N hM) (star_app_r A M' hN)

/-- Rocq: `Analysis.SystemTCL.par`. -/
inductive Par : Term → Term → Prop where
  | refl (M : Term) : Par M M
  | app (A : Ty) (M M' N N' : Term) : Par M M' → Par N N' → Par (app A M N) (app A M' N')
  | K (A B X Y : Ty) (a a' b : Term) : Par a a' → Par (app Y (app X (Kc A B) a) b) a'
  | S (A B C X Y W : Ty) (a a' b b' c c' : Term) : Par a a' → Par b b' → Par c c' →
      Par (app W (app Y (app X (Sc A B C) a) b) c) (app B (app A a' c') (app A b' c'))
  | R0 (C X Y W : Ty) (t a a' b : Term) : isNum t = some 0 → Par a a' →
      Par (app W (app Y (app X (Rc C) t) a) b) a'
  | RS (C X Y W : Ty) (t : Term) (n : Nat) (a a' b b' : Term) : isNum t = some (n + 1) →
      Par a a' → Par b b' →
      Par (app W (app Y (app X (Rc C) t) a) b)
        (app C (app TN b' (num n)) (app (TAr TN (TAr C C)) (app C (app TN (Rc C) (num n)) a') b'))
  | P1 (A B C D X Y Z : Ty) (a a' b : Term) : Par a a' →
      Par (app X (P1c A B) (app Y (app Z (Pc C D) a) b)) a'
  | P2 (A B C D X Y Z : Ty) (a b b' : Term) : Par b b' →
      Par (app X (P2c A B) (app Y (app Z (Pc C D) a) b)) b'

/-- Rocq: `Analysis.SystemTCL.step_par`. -/
theorem step_par {M N : Term} (h : Step M N) : Par M N := by
  induction h with
  | K => exact .K _ _ _ _ _ _ _ (.refl _)
  | S => exact .S _ _ _ _ _ _ _ _ _ _ _ _ (.refl _) (.refl _) (.refl _)
  | R0 _ _ _ _ _ _ _ ht => exact .R0 _ _ _ _ _ _ _ _ ht (.refl _)
  | RS _ _ _ _ _ _ _ _ ht => exact .RS _ _ _ _ _ _ _ _ _ _ ht (.refl _) (.refl _)
  | P1 => exact .P1 _ _ _ _ _ _ _ _ _ _ (.refl _)
  | P2 => exact .P2 _ _ _ _ _ _ _ _ _ _ (.refl _)
  | l _ _ _ _ _ ih => exact .app _ _ _ _ _ ih (.refl _)
  | r _ _ _ _ _ ih => exact .app _ _ _ _ _ (.refl _) ih

/-- Rocq: `Analysis.SystemTCL.par_star`. -/
theorem par_star {M N : Term} (h : Par M N) : Star M N := by
  induction h with
  | refl => exact .refl _
  | app _ _ _ _ _ _ _ ih1 ih2 => exact star_app _ ih1 ih2
  | K _ _ _ _ _ _ _ _ ih => exact .step _ _ _ (.K _ _ _ _ _ _) ih
  | S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ iha ihb ihc =>
    exact star_trans (star_app _ (star_app _ (star_app_r _ _ iha) ihb) ihc) (star_one (.S _ _ _ _ _ _ _ _ _))
  | R0 _ _ _ _ _ _ _ _ ht _ ih => exact .step _ _ _ (.R0 _ _ _ _ _ _ _ ht) ih
  | RS _ _ _ _ _ _ _ _ _ _ ht _ _ iha ihb =>
    exact star_trans (star_app _ (star_app_r _ _ iha) ihb) (star_one (.RS _ _ _ _ _ _ _ _ ht))
  | P1 _ _ _ _ _ _ _ _ _ _ _ ih => exact .step _ _ _ (.P1 _ _ _ _ _ _ _ _ _) ih
  | P2 _ _ _ _ _ _ _ _ _ _ _ ih => exact .step _ _ _ (.P2 _ _ _ _ _ _ _ _ _) ih

/-- The complete development, which contracts every redex at once. Every case
is spelled out, since a wildcard would make it depend on `propext`.
Rocq: `Analysis.SystemTCL.cd`. -/
def cd : Term → Term
  | var i => var i
  | Kc A B => Kc A B
  | Sc A B C => Sc A B C
  | Zc => Zc
  | Suc => Suc
  | Rc C => Rc C
  | Pc A B => Pc A B
  | P1c A B => P1c A B
  | P2c A B => P2c A B
  | app W F c =>
    let cF := cd F
    let cc := cd c
    match F with
    | app _ G b =>
      match G with
      | Kc _ _ => cd b
      | app _ H a =>
        match H with
        | Sc A B _ => app B (app A (cd a) cc) (app A (cd b) cc)
        | Rc C =>
          match isNum a with
          | some 0 => cd b
          | some (n + 1) =>
            app C (app TN cc (num n))
              (app (TAr TN (TAr C C)) (app C (app TN (Rc C) (num n)) (cd b)) cc)
          | none => app W cF cc
        | var _ => app W cF cc
        | Kc _ _ => app W cF cc
        | Zc => app W cF cc
        | Suc => app W cF cc
        | Pc _ _ => app W cF cc
        | P1c _ _ => app W cF cc
        | P2c _ _ => app W cF cc
        | app _ _ _ => app W cF cc
      | var _ => app W cF cc
      | Sc _ _ _ => app W cF cc
      | Zc => app W cF cc
      | Suc => app W cF cc
      | Rc _ => app W cF cc
      | Pc _ _ => app W cF cc
      | P1c _ _ => app W cF cc
      | P2c _ _ => app W cF cc
    | P1c _ _ =>
      match c with
      | app _ G _ =>
        match G with
        | app _ H a =>
          match H with
          | Pc _ _ => cd a
          | var _ => app W F cc
          | Kc _ _ => app W F cc
          | Sc _ _ _ => app W F cc
          | Zc => app W F cc
          | Suc => app W F cc
          | Rc _ => app W F cc
          | P1c _ _ => app W F cc
          | P2c _ _ => app W F cc
          | app _ _ _ => app W F cc
        | var _ => app W F cc
        | Kc _ _ => app W F cc
        | Sc _ _ _ => app W F cc
        | Zc => app W F cc
        | Suc => app W F cc
        | Rc _ => app W F cc
        | Pc _ _ => app W F cc
        | P1c _ _ => app W F cc
        | P2c _ _ => app W F cc
      | var _ => app W F cc
      | Kc _ _ => app W F cc
      | Sc _ _ _ => app W F cc
      | Zc => app W F cc
      | Suc => app W F cc
      | Rc _ => app W F cc
      | Pc _ _ => app W F cc
      | P1c _ _ => app W F cc
      | P2c _ _ => app W F cc
    | P2c _ _ =>
      match c with
      | app _ G b =>
        match G with
        | app _ H _ =>
          match H with
          | Pc _ _ => cd b
          | var _ => app W F cc
          | Kc _ _ => app W F cc
          | Sc _ _ _ => app W F cc
          | Zc => app W F cc
          | Suc => app W F cc
          | Rc _ => app W F cc
          | P1c _ _ => app W F cc
          | P2c _ _ => app W F cc
          | app _ _ _ => app W F cc
        | var _ => app W F cc
        | Kc _ _ => app W F cc
        | Sc _ _ _ => app W F cc
        | Zc => app W F cc
        | Suc => app W F cc
        | Rc _ => app W F cc
        | Pc _ _ => app W F cc
        | P1c _ _ => app W F cc
        | P2c _ _ => app W F cc
      | var _ => app W F cc
      | Kc _ _ => app W F cc
      | Sc _ _ _ => app W F cc
      | Zc => app W F cc
      | Suc => app W F cc
      | Rc _ => app W F cc
      | Pc _ _ => app W F cc
      | P1c _ _ => app W F cc
      | P2c _ _ => app W F cc
    | var _ => app W cF cc
    | Kc _ _ => app W cF cc
    | Sc _ _ _ => app W cF cc
    | Zc => app W cF cc
    | Suc => app W cF cc
    | Rc _ => app W cF cc
    | Pc _ _ => app W cF cc

/-- Rocq: `Analysis.SystemTCL.is_pair`. -/
def IsPair (c : Term) : Prop := ∃ Y Z C D a b, c = app Y (app Z (Pc C D) a) b

/-- Rocq: `Analysis.SystemTCL.pair_dec`. -/
theorem pair_dec (c : Term) : IsPair c ∨ ¬ IsPair c := by
  cases c with
  | app Y G b =>
    cases G with
    | app Z H a =>
      cases H with
      | Pc C D => exact .inl ⟨Y, Z, C, D, a, b, rfl⟩
      | _ => exact .inr fun ⟨_, _, _, _, _, _, h⟩ => by cases h
    | _ => exact .inr fun ⟨_, _, _, _, _, _, h⟩ => by cases h
  | _ => exact .inr fun ⟨_, _, _, _, _, _, h⟩ => by cases h

/-- Rocq: `Analysis.SystemTCL.cd_P1_nopair`. -/
theorem cd_P1_nopair (W A B : Ty) (c : Term) (hc : ¬ IsPair c) :
    cd (app W (P1c A B) c) = app W (P1c A B) (cd c) := by
  cases c with
  | app Y G b =>
    cases G with
    | app Z H a =>
      cases H with
      | Pc C D => exact absurd ⟨Y, Z, C, D, a, b, rfl⟩ hc
      | _ => rfl
    | _ => rfl
  | _ => rfl

/-- Rocq: `Analysis.SystemTCL.cd_P2_nopair`. -/
theorem cd_P2_nopair (W A B : Ty) (c : Term) (hc : ¬ IsPair c) :
    cd (app W (P2c A B) c) = app W (P2c A B) (cd c) := by
  cases c with
  | app Y G b =>
    cases G with
    | app Z H a =>
      cases H with
      | Pc C D => exact absurd ⟨Y, Z, C, D, a, b, rfl⟩ hc
      | _ => rfl
    | _ => rfl
  | _ => rfl

/-- The default branch of `app_view`. -/
local macro "view_default" : tactic => `(tactic| (
  refine .inr (.inr (.inr (.inr (.inr ⟨rfl, ?_, ?_, ?_, ?_⟩))))
  · intro _ _ _ _ h; cases h
  · intro _ _ _ _ _ _ _ h; cases h
  · intro _ _ _ _ _ h; cases h
  · intro ⟨_, _, h⟩; cases h with | inl h => cases h | inr h => cases h))

/-- The shapes of an application, as `cd` sees them. Rocq: `Analysis.SystemTCL.app_view`. -/
theorem app_view (W : Ty) (F c : Term) :
    (∃ X A B a, F = app X (Kc A B) a) ∨
    (∃ Y X A B C a b, F = app Y (app X (Sc A B C) a) b) ∨
    (∃ Y X C t a n, F = app Y (app X (Rc C) t) a ∧ isNum t = some n) ∨
    (∃ A B Y Z C D a b, F = P1c A B ∧ c = app Y (app Z (Pc C D) a) b) ∨
    (∃ A B Y Z C D a b, F = P2c A B ∧ c = app Y (app Z (Pc C D) a) b) ∨
    (cd (app W F c) = app W (cd F) (cd c) ∧
     (∀ X A B a, F ≠ app X (Kc A B) a) ∧
     (∀ Y X A B C a b, F ≠ app Y (app X (Sc A B C) a) b) ∧
     (∀ Y X C t a, F = app Y (app X (Rc C) t) a → isNum t = none) ∧
     ((∃ A B, F = P1c A B ∨ F = P2c A B) → ¬ IsPair c)) := by
  cases F with
  | app Y G b =>
    cases G with
    | Kc A B => exact .inl ⟨_, _, _, _, rfl⟩
    | app X H a =>
      cases H with
      | Sc A B C => exact .inr (.inl ⟨_, _, _, _, _, _, _, rfl⟩)
      | Rc C =>
        cases e : isNum a with
        | some n => exact .inr (.inr (.inl ⟨_, _, _, _, _, _, rfl, e⟩))
        | none =>
          refine .inr (.inr (.inr (.inr (.inr ⟨?_, ?_, ?_, ?_, ?_⟩))))
          · dsimp only [cd]; rw [e]
          · intro _ _ _ _ h; cases h
          · intro _ _ _ _ _ _ _ h; cases h
          · intro _ _ _ _ _ h; cases h; exact e
          · intro ⟨_, _, h⟩; cases h with | inl h => cases h | inr h => cases h
      | var _ => view_default
      | Kc _ _ => view_default
      | Zc => view_default
      | Suc => view_default
      | Pc _ _ => view_default
      | P1c _ _ => view_default
      | P2c _ _ => view_default
      | app _ _ _ => view_default
    | var _ => view_default
    | Sc _ _ _ => view_default
    | Zc => view_default
    | Suc => view_default
    | Rc _ => view_default
    | Pc _ _ => view_default
    | P1c _ _ => view_default
    | P2c _ _ => view_default
  | P1c A B =>
    cases pair_dec c with
    | inl hp =>
      obtain ⟨Y, Z, C, D, a, b, rfl⟩ := hp
      exact .inr (.inr (.inr (.inl ⟨_, _, _, _, _, _, _, _, rfl, rfl⟩)))
    | inr hp =>
      refine .inr (.inr (.inr (.inr (.inr ⟨cd_P1_nopair W A B c hp, ?_, ?_, ?_, fun _ => hp⟩))))
      · intro _ _ _ _ h; cases h
      · intro _ _ _ _ _ _ _ h; cases h
      · intro _ _ _ _ _ h; cases h
  | P2c A B =>
    cases pair_dec c with
    | inl hp =>
      obtain ⟨Y, Z, C, D, a, b, rfl⟩ := hp
      exact .inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, _, _, _, rfl, rfl⟩))))
    | inr hp =>
      refine .inr (.inr (.inr (.inr (.inr ⟨cd_P2_nopair W A B c hp, ?_, ?_, ?_, fun _ => hp⟩))))
      · intro _ _ _ _ h; cases h
      · intro _ _ _ _ _ _ _ h; cases h
      · intro _ _ _ _ _ h; cases h
  | var _ => view_default
  | Kc _ _ => view_default
  | Sc _ _ _ => view_default
  | Zc => view_default
  | Suc => view_default
  | Rc _ => view_default
  | Pc _ _ => view_default

/-- Rocq: `Analysis.SystemTCL.par_atom`. -/
theorem par_atom {M N : Term} (h : Par M N) (hm : ∀ A F c, M ≠ app A F c) : N = M := by
  cases h with
  | refl => rfl
  | _ => exact absurd rfl (hm _ _ _)

/-- Rocq: `Analysis.SystemTCL.par_num`. -/
theorem par_num : ∀ (n : Nat) {N : Term}, Par (num n) N → N = num n
  | 0, _, h => par_atom h (fun _ _ _ e => by cases e)
  | n + 1, _, h => by
    cases h with
    | refl => rfl
    | app _ _ _ _ _ hs hn =>
      rw [par_atom hs (fun _ _ _ e => by cases e), par_num n hn]; rfl

/-- Rocq: `Analysis.SystemTCL.par_K1`. -/
theorem par_K1 {X A B : Ty} {a N : Term} (h : Par (app X (Kc A B) a) N) :
    ∃ a', N = app X (Kc A B) a' ∧ Par a a' := by
  cases h with
  | refl => exact ⟨a, rfl, .refl _⟩
  | app _ _ _ _ _ hK ha => rw [par_atom hK (fun _ _ _ e => by cases e)]; exact ⟨_, rfl, ha⟩

/-- Rocq: `Analysis.SystemTCL.par_S1`. -/
theorem par_S1 {X A B C : Ty} {a N : Term} (h : Par (app X (Sc A B C) a) N) :
    ∃ a', N = app X (Sc A B C) a' ∧ Par a a' := by
  cases h with
  | refl => exact ⟨a, rfl, .refl _⟩
  | app _ _ _ _ _ hK ha => rw [par_atom hK (fun _ _ _ e => by cases e)]; exact ⟨_, rfl, ha⟩

/-- Rocq: `Analysis.SystemTCL.par_S2`. -/
theorem par_S2 {Y X A B C : Ty} {a b N : Term} (h : Par (app Y (app X (Sc A B C) a) b) N) :
    ∃ a' b', N = app Y (app X (Sc A B C) a') b' ∧ Par a a' ∧ Par b b' := by
  cases h with
  | refl => exact ⟨a, b, rfl, .refl _, .refl _⟩
  | app _ _ _ _ _ hF hb =>
    obtain ⟨a', rfl, ha⟩ := par_S1 hF
    exact ⟨a', _, rfl, ha, hb⟩

/-- Rocq: `Analysis.SystemTCL.par_R1`. -/
theorem par_R1 {X C : Ty} {t N : Term} (h : Par (app X (Rc C) t) N) :
    ∃ t', N = app X (Rc C) t' ∧ Par t t' := by
  cases h with
  | refl => exact ⟨t, rfl, .refl _⟩
  | app _ _ _ _ _ hK ht => rw [par_atom hK (fun _ _ _ e => by cases e)]; exact ⟨_, rfl, ht⟩

/-- Rocq: `Analysis.SystemTCL.par_R2`. -/
theorem par_R2 {Y X C : Ty} {t a N : Term} (h : Par (app Y (app X (Rc C) t) a) N) :
    ∃ t' a', N = app Y (app X (Rc C) t') a' ∧ Par t t' ∧ Par a a' := by
  cases h with
  | refl => exact ⟨t, a, rfl, .refl _, .refl _⟩
  | app _ _ _ _ _ hF ha =>
    obtain ⟨t', rfl, ht⟩ := par_R1 hF
    exact ⟨t', _, rfl, ht, ha⟩

/-- Rocq: `Analysis.SystemTCL.par_Pc1`. -/
theorem par_Pc1 {X A B : Ty} {a N : Term} (h : Par (app X (Pc A B) a) N) :
    ∃ a', N = app X (Pc A B) a' ∧ Par a a' := by
  cases h with
  | refl => exact ⟨a, rfl, .refl _⟩
  | app _ _ _ _ _ hK ha => rw [par_atom hK (fun _ _ _ e => by cases e)]; exact ⟨_, rfl, ha⟩

/-- Rocq: `Analysis.SystemTCL.par_Pc2`. -/
theorem par_Pc2 {Y X A B : Ty} {a b N : Term} (h : Par (app Y (app X (Pc A B) a) b) N) :
    ∃ a' b', N = app Y (app X (Pc A B) a') b' ∧ Par a a' ∧ Par b b' := by
  cases h with
  | refl => exact ⟨a, b, rfl, .refl _, .refl _⟩
  | app _ _ _ _ _ hF hb =>
    obtain ⟨a', rfl, ha⟩ := par_Pc1 hF
    exact ⟨a', _, rfl, ha, hb⟩

theorem cd_num : ∀ n, cd (num n) = num n
  | 0 => rfl
  | n + 1 => by show app TN Suc (cd (num n)) = _; rw [cd_num n]; rfl

/-- Rocq: `Analysis.SystemTCL.par_self_cd`. -/
theorem par_self_cd : ∀ M : Term, Par M (cd M)
  | var _ => .refl _
  | Kc _ _ => .refl _
  | Sc _ _ _ => .refl _
  | Zc => .refl _
  | Suc => .refl _
  | Rc _ => .refl _
  | Pc _ _ => .refl _
  | P1c _ _ => .refl _
  | P2c _ _ => .refl _
  | app W F c => by
    have ihF := par_self_cd F
    have ihc := par_self_cd c
    rcases app_view W F c with ⟨X, A, B, a, rfl⟩ | ⟨Y, X, A, B, C, a, b, rfl⟩ |
        ⟨Y, X, C, t, a, n, rfl, hn⟩ | ⟨A, B, Y, Z, C, D, a, b, rfl, rfl⟩ |
        ⟨A, B, Y, Z, C, D, a, b, rfl, rfl⟩ | ⟨hcd, -⟩
    · obtain ⟨a', E, ha⟩ := par_K1 ihF
      have E' : app X (Kc A B) (cd a) = app X (Kc A B) a' := E
      injection E' with _ _ e
      show Par _ (cd a)
      rw [e]; exact .K _ _ _ _ _ _ _ ha
    · obtain ⟨a', b', E, ha, hb⟩ := par_S2 ihF
      have E' : app Y (app X (Sc A B C) (cd a)) (cd b) = app Y (app X (Sc A B C) a') b' := E
      injection E' with _ e1 e2
      injection e1 with _ _ e1
      show Par _ (app B (app A (cd a) (cd c)) (app A (cd b) (cd c)))
      rw [e1, e2]; exact .S _ _ _ _ _ _ _ _ _ _ _ _ ha hb ihc
    · obtain ⟨t', a', E, _, ha⟩ := par_R2 ihF
      have E' : app Y (app X (Rc C) (cd t)) (cd a) = app Y (app X (Rc C) t') a' := E
      injection E' with _ _ e
      dsimp only [cd]
      rw [hn]
      cases n with
      | zero => rw [e]; exact .R0 _ _ _ _ _ _ _ _ hn ha
      | succ n => rw [e]; exact .RS _ _ _ _ _ _ _ _ _ _ hn ha ihc
    · obtain ⟨a', b', E, ha, _⟩ := par_Pc2 ihc
      have E' : app Y (app Z (Pc C D) (cd a)) (cd b) = app Y (app Z (Pc C D) a') b' := E
      injection E' with _ e1 _
      injection e1 with _ _ e1
      show Par _ (cd a)
      rw [e1]; exact .P1 _ _ _ _ _ _ _ _ _ _ ha
    · obtain ⟨a', b', E, _, hb⟩ := par_Pc2 ihc
      have E' : app Y (app Z (Pc C D) (cd a)) (cd b) = app Y (app Z (Pc C D) a') b' := E
      injection E' with _ _ e2
      show Par _ (cd b)
      rw [e2]; exact .P2 _ _ _ _ _ _ _ _ _ _ hb
    · rw [hcd]; exact .app _ _ _ _ _ ihF ihc

/-- Rocq: `Analysis.SystemTCL.par_cd`. -/
theorem par_cd {M N : Term} (h : Par M N) : Par N (cd M) := by
  induction h with
  | refl M => exact par_self_cd M
  | app W F F' c c' hF hc ihF ihc =>
    rcases app_view W F c with ⟨X, A, B, a, rfl⟩ | ⟨Y, X, A, B, C, a, b, rfl⟩ |
        ⟨Y, X, C, t, a, n, rfl, hn⟩ | ⟨A, B, Y, Z, C, D, a, b, rfl, rfl⟩ |
        ⟨A, B, Y, Z, C, D, a, b, rfl, rfl⟩ | ⟨hcd, -⟩
    · obtain ⟨a', rfl, _⟩ := par_K1 hF
      obtain ⟨a'', E, ha'⟩ := par_K1 ihF
      have E' : app X (Kc A B) (cd a) = app X (Kc A B) a'' := E
      injection E' with _ _ e
      show Par _ (cd a)
      rw [e]; exact .K _ _ _ _ _ _ _ ha'
    · obtain ⟨a', b', rfl, _, _⟩ := par_S2 hF
      obtain ⟨a'', b'', E, ha', hb'⟩ := par_S2 ihF
      have E' : app Y (app X (Sc A B C) (cd a)) (cd b) = app Y (app X (Sc A B C) a'') b'' := E
      injection E' with _ e1 e2
      injection e1 with _ _ e1
      show Par _ (app B (app A (cd a) (cd c)) (app A (cd b) (cd c)))
      rw [e1, e2]; exact .S _ _ _ _ _ _ _ _ _ _ _ _ ha' hb' ihc
    · obtain ⟨t', a', rfl, ht, _⟩ := par_R2 hF
      have Et := isNum_spec t n hn
      subst Et
      have Et' := par_num n ht
      subst Et'
      obtain ⟨t'', a'', E, _, ha'⟩ := par_R2 ihF
      have E' : app Y (app X (Rc C) (cd (num n))) (cd a) = app Y (app X (Rc C) t'') a'' := E
      injection E' with _ _ e
      dsimp only [cd]
      rw [isNum_num]
      cases n with
      | zero => rw [e]; exact .R0 _ _ _ _ _ _ _ _ (isNum_num 0) ha'
      | succ n => rw [e]; exact .RS _ _ _ _ _ _ _ _ _ _ (isNum_num (n + 1)) ha' ihc
    · rw [par_atom hF (fun _ _ _ e => by cases e)]
      obtain ⟨a', b', rfl, _, _⟩ := par_Pc2 hc
      obtain ⟨a'', b'', E, ha', _⟩ := par_Pc2 ihc
      have E' : app Y (app Z (Pc C D) (cd a)) (cd b) = app Y (app Z (Pc C D) a'') b'' := E
      injection E' with _ e1 _
      injection e1 with _ _ e1
      show Par _ (cd a)
      rw [e1]; exact .P1 _ _ _ _ _ _ _ _ _ _ ha'
    · rw [par_atom hF (fun _ _ _ e => by cases e)]
      obtain ⟨a', b', rfl, _, _⟩ := par_Pc2 hc
      obtain ⟨a'', b'', E, _, hb'⟩ := par_Pc2 ihc
      have E' : app Y (app Z (Pc C D) (cd a)) (cd b) = app Y (app Z (Pc C D) a'') b'' := E
      injection E' with _ _ e2
      show Par _ (cd b)
      rw [e2]; exact .P2 _ _ _ _ _ _ _ _ _ _ hb'
    · rw [hcd]; exact .app _ _ _ _ _ ihF ihc
  | K _ _ _ _ _ _ _ _ iha => exact iha
  | S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ iha ihb ihc =>
    exact .app _ _ _ _ _ (.app _ _ _ _ _ iha ihc) (.app _ _ _ _ _ ihb ihc)
  | R0 _ _ _ _ _ _ _ _ ht _ iha => dsimp only [cd]; rw [ht]; exact iha
  | RS _ _ _ _ _ _ _ _ _ _ ht _ _ iha ihb =>
    dsimp only [cd]; rw [ht]
    exact .app _ _ _ _ _ (.app _ _ _ _ _ ihb (.refl _)) (.app _ _ _ _ _ (.app _ _ _ _ _ (.refl _) iha) ihb)
  | P1 _ _ _ _ _ _ _ _ _ _ _ iha => exact iha
  | P2 _ _ _ _ _ _ _ _ _ _ _ ihb => exact ihb

/-- Rocq: `Analysis.SystemTCL.strip`. -/
theorem strip {M N1 N2 : Term} (h1 : Par M N1) (h2 : Star M N2) : ∃ P, Star N1 P ∧ Par N2 P := by
  induction h2 generalizing N1 with
  | refl => exact ⟨N1, .refl _, h1⟩
  | step M M1 N2 hs _ ih =>
    obtain ⟨P, hP1, hP2⟩ := ih (par_cd (step_par hs))
    exact ⟨P, star_trans (par_star (par_cd h1)) hP1, hP2⟩

/-- Rocq: `Analysis.SystemTCL.confluence`. -/
theorem confluence {M N1 N2 : Term} (h1 : Star M N1) (h2 : Star M N2) :
    ∃ P, Star N1 P ∧ Star N2 P := by
  induction h1 generalizing N2 with
  | refl => exact ⟨N2, h2, .refl _⟩
  | step M M1 N1 hs _ ih =>
    obtain ⟨Q, hQ1, hQ2⟩ := strip (step_par hs) h2
    obtain ⟨P, hP1, hP2⟩ := ih hQ1
    exact ⟨P, hP1, star_trans (par_star hQ2) hP2⟩

/-! ## Closed terms of type `N` evaluate to numerals -/

/-- Rocq: `Analysis.SystemTCL.normal`. -/
def Normal (M : Term) : Prop := ∀ N, ¬ Step M N

/-- Rocq: `Analysis.SystemTCL.step_or_normal`. -/
theorem step_or_normal : ∀ M : Term, (∃ N, Step M N) ∨ Normal M
  | var _ => .inr fun _ h => nomatch h
  | Kc _ _ => .inr fun _ h => nomatch h
  | Sc _ _ _ => .inr fun _ h => nomatch h
  | Zc => .inr fun _ h => nomatch h
  | Suc => .inr fun _ h => nomatch h
  | Rc _ => .inr fun _ h => nomatch h
  | Pc _ _ => .inr fun _ h => nomatch h
  | P1c _ _ => .inr fun _ h => nomatch h
  | P2c _ _ => .inr fun _ h => nomatch h
  | app W F c => by
    rcases step_or_normal F with ⟨F', hF⟩ | hF
    · exact .inl ⟨_, .l _ _ _ _ hF⟩
    rcases step_or_normal c with ⟨c', hc⟩ | hc
    · exact .inl ⟨_, .r _ _ _ _ hc⟩
    rcases app_view W F c with ⟨X, A, B, a, rfl⟩ | ⟨Y, X, A, B, C, a, b, rfl⟩ |
        ⟨Y, X, C, t, a, n, rfl, hn⟩ | ⟨A, B, Y, Z, C, D, a, b, rfl, rfl⟩ |
        ⟨A, B, Y, Z, C, D, a, b, rfl, rfl⟩ | ⟨_, HK, HS, HR, HP⟩
    · exact .inl ⟨_, .K _ _ _ _ _ _⟩
    · exact .inl ⟨_, .S _ _ _ _ _ _ _ _ _⟩
    · cases n with
      | zero => exact .inl ⟨_, .R0 _ _ _ _ _ _ _ hn⟩
      | succ n => exact .inl ⟨_, .RS _ _ _ _ _ _ _ _ hn⟩
    · exact .inl ⟨_, .P1 _ _ _ _ _ _ _ _ _⟩
    · exact .inl ⟨_, .P2 _ _ _ _ _ _ _ _ _⟩
    · refine .inr fun N h => ?_
      cases h with
      | K => exact HK _ _ _ _ rfl
      | S => exact HS _ _ _ _ _ _ _ rfl
      | R0 _ _ _ _ _ _ _ ht => rw [HR _ _ _ _ _ rfl] at ht; cases ht
      | RS _ _ _ _ _ _ _ _ ht => rw [HR _ _ _ _ _ rfl] at ht; cases ht
      | P1 => exact HP ⟨_, _, .inl rfl⟩ ⟨_, _, _, _, _, _, rfl⟩
      | P2 => exact HP ⟨_, _, .inr rfl⟩ ⟨_, _, _, _, _, _, rfl⟩
      | l _ _ _ _ h => exact hF _ h
      | r _ _ _ _ h => exact hc _ h

/-- Rocq: `Analysis.SystemTCL.SN_normal_form`. -/
theorem SN_normal_form {M : Term} (h : SN M) : ∃ N, Star M N ∧ Normal N := by
  induction h with
  | intro M _ ih =>
    rcases step_or_normal M with ⟨M', hs⟩ | hn
    · obtain ⟨N, hN1, hN2⟩ := ih M' hs
      exact ⟨N, .step _ _ _ hs hN1, hN2⟩
    · exact ⟨M, .refl _, hn⟩

/-- Rocq: `Analysis.SystemTCL.star_typing`. -/
theorem star_typing {Γ : List Ty} {M N : Term} {A : Ty} (h : Star M N) (ht : Typing Γ M A) :
    Typing Γ N A := by
  induction h with
  | refl => exact ht
  | step _ _ _ hs _ ih => exact ih (subject_reduction hs ht)

/-- Rocq: `Analysis.SystemTCL.star_normal`. -/
theorem star_normal {M N : Term} (hn : Normal M) (h : Star M N) : N = M := by
  cases h with
  | refl => rfl
  | step _ _ _ hs _ => exact (hn _ hs).elim

/-- Closed normal terms are numerals, pairs, or partial applications of
constants. Rocq: `Analysis.SystemTCL.value`. -/
inductive Value : Term → Prop where
  | numeral (n : Nat) : Value (num n)
  | Suc : Value Suc
  | K (A B : Ty) : Value (Kc A B)
  | K1 (X A B : Ty) (a : Term) : Value (app X (Kc A B) a)
  | S (A B C : Ty) : Value (Sc A B C)
  | S1 (X A B C : Ty) (a : Term) : Value (app X (Sc A B C) a)
  | S2 (Y X A B C : Ty) (a b : Term) : Value (app Y (app X (Sc A B C) a) b)
  | R (C : Ty) : Value (Rc C)
  | R1 (X C : Ty) (n : Nat) : Value (app X (Rc C) (num n))
  | R2 (Y X C : Ty) (n : Nat) (a : Term) : Value (app Y (app X (Rc C) (num n)) a)
  | P (A B : Ty) : Value (Pc A B)
  | P1 (X A B : Ty) (a : Term) : Value (app X (Pc A B) a)
  | P2 (Y X A B : Ty) (a b : Term) : Value (app Y (app X (Pc A B) a) b)
  | Fst (A B : Ty) : Value (P1c A B)
  | Snd (A B : Ty) : Value (P2c A B)

/-- Rocq: `Analysis.SystemTCL.value_nat`. -/
theorem value_nat {Γ : List Ty} {M : Term} (hv : Value M) (ht : Typing Γ M TN) : ∃ n, M = num n := by
  cases hv with
  | numeral n => exact ⟨n, rfl⟩
  | Suc => cases ht
  | K => cases ht
  | K1 => obtain ⟨h, _⟩ := typing_app ht; cases h
  | S => cases ht
  | S1 => obtain ⟨h, _⟩ := typing_app ht; cases h
  | S2 => obtain ⟨h, _⟩ := typing_app ht; obtain ⟨h, _⟩ := typing_app h; cases h
  | R => cases ht
  | R1 => obtain ⟨h, _⟩ := typing_app ht; cases h
  | R2 => obtain ⟨h, _⟩ := typing_app ht; obtain ⟨h, _⟩ := typing_app h; cases h
  | P => cases ht
  | P1 => obtain ⟨h, _⟩ := typing_app ht; cases h
  | P2 => obtain ⟨h, _⟩ := typing_app ht; obtain ⟨h, _⟩ := typing_app h; cases h
  | Fst => cases ht
  | Snd => cases ht

/-- Rocq: `Analysis.SystemTCL.value_pair`. -/
theorem value_pair {Γ : List Ty} {M : Term} {A B : Ty} (hv : Value M) (ht : Typing Γ M (TPr A B)) :
    ∃ Y X C D a b, M = app Y (app X (Pc C D) a) b := by
  cases hv with
  | numeral n => cases typing_unique ht (typing_num Γ n)
  | Suc => cases ht
  | K => cases ht
  | K1 => obtain ⟨h, _⟩ := typing_app ht; cases h
  | S => cases ht
  | S1 => obtain ⟨h, _⟩ := typing_app ht; cases h
  | S2 => obtain ⟨h, _⟩ := typing_app ht; obtain ⟨h, _⟩ := typing_app h; cases h
  | R => cases ht
  | R1 => obtain ⟨h, _⟩ := typing_app ht; cases h
  | R2 => obtain ⟨h, _⟩ := typing_app ht; obtain ⟨h, _⟩ := typing_app h; cases h
  | P => cases ht
  | P1 => obtain ⟨h, _⟩ := typing_app ht; cases h
  | P2 Y X C D a b => exact ⟨Y, X, C, D, a, b, rfl⟩
  | Fst => cases ht
  | Snd => cases ht

/-- Rocq: `Analysis.SystemTCL.normal_app_l`. -/
theorem normal_app_l {A : Ty} {M N : Term} (h : Normal (app A M N)) : Normal M :=
  fun _ hs => h _ (.l _ _ _ _ hs)

/-- Rocq: `Analysis.SystemTCL.normal_app_r`. -/
theorem normal_app_r {A : Ty} {M N : Term} (h : Normal (app A M N)) : Normal N :=
  fun _ hs => h _ (.r _ _ _ _ hs)

/-- Rocq: `Analysis.SystemTCL.closed_normal_value`. -/
theorem closed_normal_value {M : Term} {A : Ty} (h : Typing [] M A) (hn : Normal M) : Value M := by
  induction h with
  | var x A hx => cases x <;> cases hx
  | K => exact .K _ _
  | S => exact .S _ _ _
  | Z => exact .numeral 0
  | Suc => exact .Suc
  | R => exact .R _
  | P => exact .P _ _
  | P1 => exact .Fst _ _
  | P2 => exact .Snd _ _
  | app A B F N hF hN ihF ihN =>
    have vF := ihF (normal_app_l hn)
    have vN := ihN (normal_app_r hn)
    cases vF with
    | numeral n => cases typing_unique hF (typing_num [] n)
    | Suc =>
      cases hF
      obtain ⟨m, rfl⟩ := value_nat vN hN
      exact .numeral (m + 1)
    | K => exact .K1 _ _ _ _
    | K1 => exact (hn _ (.K _ _ _ _ _ _)).elim
    | S => exact .S1 _ _ _ _ _
    | S1 => exact .S2 _ _ _ _ _ _ _
    | S2 => exact (hn _ (.S _ _ _ _ _ _ _ _ _)).elim
    | R =>
      cases hF
      obtain ⟨m, rfl⟩ := value_nat vN hN
      exact .R1 _ _ _
    | R1 => exact .R2 _ _ _ _ _
    | R2 _ _ _ n =>
      cases n with
      | zero => exact (hn _ (.R0 _ _ _ _ _ _ _ (isNum_num 0))).elim
      | succ n => exact (hn _ (.RS _ _ _ _ _ _ _ _ (isNum_num (n + 1)))).elim
    | P => exact .P1 _ _ _ _
    | P1 => exact .P2 _ _ _ _ _ _
    | P2 => obtain ⟨h, _⟩ := typing_app hF; obtain ⟨h, _⟩ := typing_app h; cases h
    | Fst =>
      cases hF
      obtain ⟨Y, X, C, D, a, b, rfl⟩ := value_pair vN hN
      exact (hn _ (.P1 _ _ _ _ _ _ _ _ _)).elim
    | Snd =>
      cases hF
      obtain ⟨Y, X, C, D, a, b, rfl⟩ := value_pair vN hN
      exact (hn _ (.P2 _ _ _ _ _ _ _ _ _)).elim

theorem num_inj' {n m : Nat} (h : num n = num m) : n = m := by
  have h' := congrArg isNum h
  rw [isNum_num, isNum_num] at h'
  exact Option.some.inj h'

/-- Every closed term of type `N` reduces to a unique numeral. Rocq: `Analysis.SystemTCL.T_value`. -/
theorem T_value {M : Term} (h : Typing [] M TN) : ∃ n, Star M (num n) ∧ ∀ m, Star M (num m) → m = n := by
  obtain ⟨N, hMN, hN⟩ := SN_normal_form (typed_SN h)
  have hNt := star_typing hMN h
  obtain ⟨n, rfl⟩ := value_nat (closed_normal_value hNt hN) hNt
  refine ⟨n, hMN, fun m hm => ?_⟩
  obtain ⟨P, hP1, hP2⟩ := confluence hMN hm
  have e1 := star_normal (fun _ hs => num_normal n _ hs) hP1
  have e2 := star_normal (fun _ hs => num_normal m _ hs) hP2
  exact num_inj' (e2.symm.trans e1)

end ConstructiveOrdinals.SystemTCL
