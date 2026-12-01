import ConstructiveOrdinals.Prelude.List

/-!
# Combinatory System T with tree ordinals: Howard's T_O

Port of `Ordinal/Analysis/SystemTO.v`.

Gödel's T in combinatory form with pairs (`SystemTCL`), extended by a type `O`
of tree ordinals, after Howard, "A system of abstract constructive ordinals"
(JSL 37, 1972). The new constants are

- `0_O : O` and `Sup : (N → O) → O`, the constructors, and
- the recursor `R^O_C : O → C → ((N → O) → (N → C) → C) → C`, with
  `R^O 0_O a b ⇒ a` and `R^O (Sup f) a b ⇒ b f (Rf f a b)`, and
- its unfolding `Rf_C : (N → O) → C → GO C → N → C`, with
  `Rf f a b n ⇒ R^O (f n) a b` for a numeral `n`.

As the recursor on `N` fires only on numerals, the recursor on `O` fires only
when its first argument has the form of a constructor.

This file gives the syntax, typing, subject reduction, confluence (Takahashi's
method, as in `SystemTCL`), and the shape of closed normal terms. Strong
normalization comes from the ordinal assignment of `HowardMeasure`; here the
evaluation theorems take it as a hypothesis.

Lean notes: every case of a definition by pattern matching is spelled out,
since a wildcard would make it depend on `propext`.
-/

namespace ConstructiveOrdinals.SystemTO

/-! ## Types and terms -/

/-- Rocq: `Analysis.SystemTO.ty`. -/
inductive Ty : Type where
  | TN : Ty
  | TO : Ty
  | TAr : Ty → Ty → Ty
  | TPr : Ty → Ty → Ty
  deriving DecidableEq

open Ty

/-- Terms; applications are annotated with the type of the argument.
Rocq: `Analysis.SystemTO.term`. -/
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
  /-- `0_O : O` -/
  | ZOc : Term
  /-- `Sup : (N → O) → O` -/
  | Supc : Term
  /-- `R^O_C : O → C → ((N → O) → (N → C) → C) → C` -/
  | ROc : Ty → Term
  /-- `P_{A,B} : A → B → A × B` -/
  | Pc : Ty → Ty → Term
  /-- `π₁ : A × B → A` -/
  | P1c : Ty → Ty → Term
  /-- `π₂ : A × B → B` -/
  | P2c : Ty → Ty → Term
  /-- `Rf_C : (N → O) → C → GO C → N → C` -/
  | RFc : Ty → Term
  | app : Ty → Term → Term → Term


open Term

/-- The type of the step argument of `R^O_C`. Rocq: `Analysis.SystemTO.GO`. -/
abbrev GO (C : Ty) : Ty := TAr (TAr TN TO) (TAr (TAr TN C) C)

/-- Rocq: `Analysis.SystemTO.ROty`. -/
abbrev ROty (C : Ty) : Ty := TAr TO (TAr C (TAr (GO C) C))

/-- Rocq: `Analysis.SystemTO.RFty`. -/
abbrev RFty (C : Ty) : Ty := TAr (TAr TN TO) (TAr C (TAr (GO C) (TAr TN C)))

/-- Rocq: `Analysis.SystemTO.typing`. -/
inductive Typing (Γ : List Ty) : Term → Ty → Prop where
  | var (x : Nat) (A : Ty) : List.nthError Γ x = some A → Typing Γ (var x) A
  | K (A B : Ty) : Typing Γ (Kc A B) (TAr A (TAr B A))
  | S (A B C : Ty) : Typing Γ (Sc A B C) (TAr (TAr A (TAr B C)) (TAr (TAr A B) (TAr A C)))
  | Z : Typing Γ Zc TN
  | Suc : Typing Γ Suc (TAr TN TN)
  | R (C : Ty) : Typing Γ (Rc C) (TAr TN (TAr C (TAr (TAr TN (TAr C C)) C)))
  | ZO : Typing Γ ZOc TO
  | Sup : Typing Γ Supc (TAr (TAr TN TO) TO)
  | RO (C : Ty) : Typing Γ (ROc C) (ROty C)
  | P (A B : Ty) : Typing Γ (Pc A B) (TAr A (TAr B (TPr A B)))
  | P1 (A B : Ty) : Typing Γ (P1c A B) (TAr (TPr A B) A)
  | P2 (A B : Ty) : Typing Γ (P2c A B) (TAr (TPr A B) B)
  | RF (C : Ty) : Typing Γ (RFc C) (RFty C)
  | app (A B : Ty) (M N : Term) : Typing Γ M (TAr A B) → Typing Γ N A → Typing Γ (app A M N) B

/-- Rocq: `Analysis.SystemTO.num`. -/
def num : Nat → Term
  | 0 => Zc
  | n + 1 => app TN Suc (num n)

/-- The numeral, if any, given a function term applied at a type and the
numeral of the argument. -/
def isNumApp : Ty → Term → Option Nat → Option Nat
  | TN, Suc, o => o.map Nat.succ
  | TN, var _, _ => none
  | TN, Kc _ _, _ => none
  | TN, Sc _ _ _, _ => none
  | TN, Zc, _ => none
  | TN, Rc _, _ => none
  | TN, ZOc, _ => none
  | TN, Supc, _ => none
  | TN, ROc _, _ => none
  | TN, Pc _ _, _ => none
  | TN, P1c _ _, _ => none
  | TN, P2c _ _, _ => none
  | TN, RFc _, _ => none
  | TN, app _ _ _, _ => none
  | TO, _, _ => none
  | TAr _ _, _, _ => none
  | TPr _ _, _, _ => none

/-- Rocq: `Analysis.SystemTO.is_num`. -/
def isNum : Term → Option Nat
  | Zc => some 0
  | app A M t => isNumApp A M (isNum t)
  | var _ => none
  | Kc _ _ => none
  | Sc _ _ _ => none
  | Suc => none
  | Rc _ => none
  | ZOc => none
  | Supc => none
  | ROc _ => none
  | Pc _ _ => none
  | P1c _ _ => none
  | P2c _ _ => none
  | RFc _ => none

/-- Rocq: `Analysis.SystemTO.is_num_num`. -/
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
  | TN, ZOc, _, _, h => nomatch h
  | TN, Supc, _, _, h => nomatch h
  | TN, ROc _, _, _, h => nomatch h
  | TN, Pc _ _, _, _, h => nomatch h
  | TN, P1c _ _, _, _, h => nomatch h
  | TN, P2c _ _, _, _, h => nomatch h
  | TN, RFc _, _, _, h => nomatch h
  | TN, app _ _ _, _, _, h => nomatch h
  | TO, _, _, _, h => nomatch h
  | TAr _ _, _, _, _, h => nomatch h
  | TPr _ _, _, _, _, h => nomatch h

/-- Rocq: `Analysis.SystemTO.is_num_spec`. -/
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
  | ZOc, _, h => nomatch h
  | Supc, _, h => nomatch h
  | ROc _, _, h => nomatch h
  | Pc _ _, _, h => nomatch h
  | P1c _ _, _, h => nomatch h
  | P2c _ _, _, h => nomatch h
  | RFc _, _, h => nomatch h

/-! ## The recursion step for `O` -/

/-- `Rf_C f a b`, fully applied but for the numeral. Rocq: `Analysis.SystemTO.rfapp`. -/
def rfapp (C : Ty) (f a b : Term) : Term := app (GO C) (app C (app (TAr TN TO) (RFc C) f) a) b

/-- The contractum of `R^O_C (Sup f) a b`. Rocq: `Analysis.SystemTO.rostep`. -/
def rostep (C : Ty) (f a b : Term) : Term := app (TAr TN C) (app (TAr TN TO) b f) (rfapp C f a b)

/-- `R^O_C t a b`, fully applied. Rocq: `Analysis.SystemTO.roapp`. -/
def roapp (C : Ty) (t a b : Term) : Term := app (GO C) (app C (app TO (ROc C) t) a) b

/-! ## Reduction -/

/-- The recursor on `N` reduces when its first argument is a numeral; the
recursor on `O` when its first argument is a constructor.
Rocq: `Analysis.SystemTO.step`. -/
inductive Step : Term → Term → Prop where
  | K (A B X Y : Ty) (a b : Term) : Step (app Y (app X (Kc A B) a) b) a
  | S (A B C X Y W : Ty) (a b c : Term) :
      Step (app W (app Y (app X (Sc A B C) a) b) c) (app B (app A a c) (app A b c))
  | R0 (C X Y W : Ty) (t a b : Term) : isNum t = some 0 → Step (app W (app Y (app X (Rc C) t) a) b) a
  | RS (C X Y W : Ty) (t : Term) (n : Nat) (a b : Term) : isNum t = some (n + 1) →
      Step (app W (app Y (app X (Rc C) t) a) b)
        (app C (app TN b (num n)) (app (TAr TN (TAr C C)) (app C (app TN (Rc C) (num n)) a) b))
  | RO0 (C X Y W : Ty) (a b : Term) : Step (app W (app Y (app X (ROc C) ZOc) a) b) a
  | ROS (C X Y W V : Ty) (f a b : Term) :
      Step (app W (app Y (app X (ROc C) (app V Supc f)) a) b) (rostep C f a b)
  | RF (C X Y W U : Ty) (f a b n : Term) (m : Nat) : isNum n = some m →
      Step (app U (app W (app Y (app X (RFc C) f) a) b) n) (roapp C (app TN f n) a b)
  | P1 (A B C D X Y Z : Ty) (a b : Term) : Step (app X (P1c A B) (app Y (app Z (Pc C D) a) b)) a
  | P2 (A B C D X Y Z : Ty) (a b : Term) : Step (app X (P2c A B) (app Y (app Z (Pc C D) a) b)) b
  | l (A : Ty) (M M' N : Term) : Step M M' → Step (app A M N) (app A M' N)
  | r (A : Ty) (M N N' : Term) : Step N N' → Step (app A M N) (app A M N')

/-- Rocq: `Analysis.SystemTO.num_normal`. -/
theorem num_normal : ∀ (n : Nat) (M : Term), Step (num n) M → False
  | 0, _, h => nomatch h
  | n + 1, _, h => by
    cases h with
    | l _ _ _ _ h => nomatch h
    | r _ _ _ _ h => exact num_normal n _ h

/-! ## Typing facts -/

/-- Rocq: `Analysis.SystemTO.typing_app`. -/
theorem typing_app {Γ : List Ty} {A : Ty} {M N : Term} {T : Ty} (h : Typing Γ (app A M N) T) :
    Typing Γ M (TAr A T) ∧ Typing Γ N A := by
  cases h with
  | app _ _ _ _ h1 h2 => exact ⟨h1, h2⟩

/-- Rocq: `Analysis.SystemTO.typing_unique`. -/
theorem typing_unique {Γ : List Ty} {M : Term} {A : Ty} (h : Typing Γ M A) :
    ∀ {B : Ty}, Typing Γ M B → A = B := by
  induction h with
  | var x A hx => intro B hB; cases hB with | var _ _ hx' => exact Option.some.inj (hx.symm.trans hx')
  | K => intro B hB; cases hB; rfl
  | S => intro B hB; cases hB; rfl
  | Z => intro B hB; cases hB; rfl
  | Suc => intro B hB; cases hB; rfl
  | R => intro B hB; cases hB; rfl
  | ZO => intro B hB; cases hB; rfl
  | Sup => intro B hB; cases hB; rfl
  | RO => intro B hB; cases hB; rfl
  | P => intro B hB; cases hB; rfl
  | P1 => intro B hB; cases hB; rfl
  | P2 => intro B hB; cases hB; rfl
  | RF => intro B hB; cases hB; rfl
  | app A B M N _ _ ihM _ =>
    intro B' hB
    cases hB with
    | app _ _ _ _ h1 _ => cases ihM h1; rfl

/-- Rocq: `Analysis.SystemTO.typing_num`. -/
theorem typing_num (Γ : List Ty) : ∀ n, Typing Γ (num n) TN
  | 0 => .Z
  | n + 1 => .app _ _ _ _ .Suc (typing_num Γ n)

/-- Rocq: `Analysis.SystemTO.typing_rfapp`. -/
theorem typing_rfapp {Γ : List Ty} {C : Ty} {f a b : Term} (hf : Typing Γ f (TAr TN TO))
    (ha : Typing Γ a C) (hb : Typing Γ b (GO C)) : Typing Γ (rfapp C f a b) (TAr TN C) :=
  .app _ _ _ _ (.app _ _ _ _ (.app _ _ _ _ (.RF C) hf) ha) hb

/-- Rocq: `Analysis.SystemTO.typing_rostep`. -/
theorem typing_rostep {Γ : List Ty} {C : Ty} {f a b : Term} (hf : Typing Γ f (TAr TN TO))
    (ha : Typing Γ a C) (hb : Typing Γ b (GO C)) : Typing Γ (rostep C f a b) C :=
  .app _ _ _ _ (.app _ _ _ _ hb hf) (typing_rfapp hf ha hb)

/-- Rocq: `Analysis.SystemTO.typing_roapp`. -/
theorem typing_roapp {Γ : List Ty} {C : Ty} {t a b : Term} (ht : Typing Γ t TO)
    (ha : Typing Γ a C) (hb : Typing Γ b (GO C)) : Typing Γ (roapp C t a b) C :=
  .app _ _ _ _ (.app _ _ _ _ (.app _ _ _ _ (.RO C) ht) ha) hb

/-- Rocq: `Analysis.SystemTO.subject_reduction`. -/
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
  | RO0 C X Y W a b =>
    intro T hT
    obtain ⟨h1, _⟩ := typing_app hT
    obtain ⟨h1, ha⟩ := typing_app h1
    obtain ⟨h1, _⟩ := typing_app h1
    cases h1; exact ha
  | ROS C X Y W V f a b =>
    intro T hT
    obtain ⟨h1, hb⟩ := typing_app hT
    obtain ⟨h1, ha⟩ := typing_app h1
    obtain ⟨h1, ht⟩ := typing_app h1
    cases h1
    obtain ⟨hs, hf⟩ := typing_app ht
    cases hs
    exact typing_rostep hf ha hb
  | RF C X Y W U f a b n m _ =>
    intro T hT
    obtain ⟨h1, hn⟩ := typing_app hT
    obtain ⟨h1, hb⟩ := typing_app h1
    obtain ⟨h1, ha⟩ := typing_app h1
    obtain ⟨h1, hf⟩ := typing_app h1
    cases h1
    exact typing_roapp (.app _ _ _ _ hf hn) ha hb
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

/-! ## Reduction sequences -/

/-- Rocq: `Analysis.SystemTO.star`. -/
inductive Star : Term → Term → Prop where
  | refl (M : Term) : Star M M
  | step (M N P : Term) : Step M N → Star N P → Star M P

/-- Rocq: `Analysis.SystemTO.star_trans`. -/
theorem star_trans {M N P : Term} (h : Star M N) (h' : Star N P) : Star M P := by
  induction h with
  | refl => exact h'
  | step _ _ _ hs _ ih => exact .step _ _ _ hs (ih h')

/-- Rocq: `Analysis.SystemTO.star_one`. -/
theorem star_one {M N : Term} (h : Step M N) : Star M N := .step _ _ _ h (.refl _)

/-- Rocq: `Analysis.SystemTO.star_app_l`. -/
theorem star_app_l (A : Ty) {M M' : Term} (N : Term) (h : Star M M') : Star (app A M N) (app A M' N) := by
  induction h with
  | refl => exact .refl _
  | step _ _ _ hs _ ih => exact .step _ _ _ (.l _ _ _ _ hs) ih

/-- Rocq: `Analysis.SystemTO.star_app_r`. -/
theorem star_app_r (A : Ty) (M : Term) {N N' : Term} (h : Star N N') : Star (app A M N) (app A M N') := by
  induction h with
  | refl => exact .refl _
  | step _ _ _ hs _ ih => exact .step _ _ _ (.r _ _ _ _ hs) ih

/-- Rocq: `Analysis.SystemTO.star_app`. -/
theorem star_app (A : Ty) {M M' N N' : Term} (hM : Star M M') (hN : Star N N') :
    Star (app A M N) (app A M' N') :=
  star_trans (star_app_l A N hM) (star_app_r A M' hN)

/-- Rocq: `Analysis.SystemTO.star_RF`. -/
theorem star_RF (C : Ty) (f a b : Term) (n : Nat) :
    Star (app TN (rfapp C f a b) (num n)) (roapp C (app TN f (num n)) a b) :=
  star_one (.RF _ _ _ _ _ _ _ _ _ n (isNum_num n))

/-- Rocq: `Analysis.SystemTO.star_RO0`. -/
theorem star_RO0 (C : Ty) (a b : Term) : Star (roapp C ZOc a b) a := star_one (.RO0 _ _ _ _ _ _)

/-- Rocq: `Analysis.SystemTO.star_ROS`. -/
theorem star_ROS (C V : Ty) (f a b : Term) : Star (roapp C (app V Supc f) a b) (rostep C f a b) :=
  star_one (.ROS _ _ _ _ _ _ _ _)

/-! ## Confluence

By Takahashi's method: parallel reduction, and the complete development
`cd M`, which contracts every redex of `M` at once. -/

/-- Rocq: `Analysis.SystemTO.par`. -/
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
  | RO0 (C X Y W : Ty) (a a' b : Term) : Par a a' → Par (app W (app Y (app X (ROc C) ZOc) a) b) a'
  | ROS (C X Y W V : Ty) (f f' a a' b b' : Term) : Par f f' → Par a a' → Par b b' →
      Par (app W (app Y (app X (ROc C) (app V Supc f)) a) b) (rostep C f' a' b')
  | RF (C X Y W U : Ty) (f f' a a' b b' n : Term) (m : Nat) : isNum n = some m → Par f f' →
      Par a a' → Par b b' →
      Par (app U (app W (app Y (app X (RFc C) f) a) b) n) (roapp C (app TN f' n) a' b')
  | P1 (A B C D X Y Z : Ty) (a a' b : Term) : Par a a' →
      Par (app X (P1c A B) (app Y (app Z (Pc C D) a) b)) a'
  | P2 (A B C D X Y Z : Ty) (a b b' : Term) : Par b b' →
      Par (app X (P2c A B) (app Y (app Z (Pc C D) a) b)) b'

/-- Rocq: `Analysis.SystemTO.step_par`. -/
theorem step_par {M N : Term} (h : Step M N) : Par M N := by
  induction h with
  | K => exact .K _ _ _ _ _ _ _ (.refl _)
  | S => exact .S _ _ _ _ _ _ _ _ _ _ _ _ (.refl _) (.refl _) (.refl _)
  | R0 _ _ _ _ _ _ _ ht => exact .R0 _ _ _ _ _ _ _ _ ht (.refl _)
  | RS _ _ _ _ _ _ _ _ ht => exact .RS _ _ _ _ _ _ _ _ _ _ ht (.refl _) (.refl _)
  | RO0 => exact .RO0 _ _ _ _ _ _ _ (.refl _)
  | ROS => exact .ROS _ _ _ _ _ _ _ _ _ _ _ (.refl _) (.refl _) (.refl _)
  | RF _ _ _ _ _ _ _ _ _ _ ht => exact .RF _ _ _ _ _ _ _ _ _ _ _ _ _ ht (.refl _) (.refl _) (.refl _)
  | P1 => exact .P1 _ _ _ _ _ _ _ _ _ _ (.refl _)
  | P2 => exact .P2 _ _ _ _ _ _ _ _ _ _ (.refl _)
  | l _ _ _ _ _ ih => exact .app _ _ _ _ _ ih (.refl _)
  | r _ _ _ _ _ ih => exact .app _ _ _ _ _ (.refl _) ih

/-- Rocq: `Analysis.SystemTO.star_rostep`. -/
theorem star_rostep (C : Ty) {f f' a a' b b' : Term} (hf : Star f f') (ha : Star a a') (hb : Star b b') :
    Star (rostep C f a b) (rostep C f' a' b') :=
  star_app _ (star_app _ hb hf) (star_app _ (star_app _ (star_app _ (.refl _) hf) ha) hb)

/-- Rocq: `Analysis.SystemTO.star_roapp`. -/
theorem star_roapp (C : Ty) {t t' a a' b b' : Term} (ht : Star t t') (ha : Star a a') (hb : Star b b') :
    Star (roapp C t a b) (roapp C t' a' b') :=
  star_app _ (star_app _ (star_app _ (.refl _) ht) ha) hb

/-- Rocq: `Analysis.SystemTO.par_star`. -/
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
  | RO0 _ _ _ _ _ _ _ _ ih => exact .step _ _ _ (.RO0 _ _ _ _ _ _) ih
  | ROS _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihf iha ihb =>
    exact .step _ _ _ (.ROS _ _ _ _ _ _ _ _) (star_rostep _ ihf iha ihb)
  | RF _ _ _ _ _ _ _ _ _ _ _ _ _ ht _ _ _ ihf iha ihb =>
    exact .step _ _ _ (.RF _ _ _ _ _ _ _ _ _ _ ht) (star_roapp _ (star_app _ ihf (.refl _)) iha ihb)
  | P1 _ _ _ _ _ _ _ _ _ _ _ ih => exact .step _ _ _ (.P1 _ _ _ _ _ _ _ _ _) ih
  | P2 _ _ _ _ _ _ _ _ _ _ _ ih => exact .step _ _ _ (.P2 _ _ _ _ _ _ _ _ _) ih

/-- The complete development, which contracts every redex at once.
Rocq: `Analysis.SystemTO.cd`. -/
def cd : Term → Term
  | var x0 => var x0
  | Kc x0 x1 => Kc x0 x1
  | Sc x0 x1 x2 => Sc x0 x1 x2
  | Zc => Zc
  | Suc => Suc
  | Rc x0 => Rc x0
  | ZOc => ZOc
  | Supc => Supc
  | ROc x0 => ROc x0
  | Pc x0 x1 => Pc x0 x1
  | P1c x0 x1 => P1c x0 x1
  | P2c x0 x1 => P2c x0 x1
  | RFc x0 => RFc x0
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
        | ROc C =>
          match a with
          | ZOc => cd b
          | app _ K f =>
            match K with
            | Supc => rostep C (cd f) (cd b) cc
            | var _ => app W cF cc
            | Kc _ _ => app W cF cc
            | Sc _ _ _ => app W cF cc
            | Zc => app W cF cc
            | Suc => app W cF cc
            | Rc _ => app W cF cc
            | ZOc => app W cF cc
            | ROc _ => app W cF cc
            | Pc _ _ => app W cF cc
            | P1c _ _ => app W cF cc
            | P2c _ _ => app W cF cc
            | RFc _ => app W cF cc
            | app _ _ _ => app W cF cc
          | var _ => app W cF cc
          | Kc _ _ => app W cF cc
          | Sc _ _ _ => app W cF cc
          | Zc => app W cF cc
          | Suc => app W cF cc
          | Rc _ => app W cF cc
          | Supc => app W cF cc
          | ROc _ => app W cF cc
          | Pc _ _ => app W cF cc
          | P1c _ _ => app W cF cc
          | P2c _ _ => app W cF cc
          | RFc _ => app W cF cc
        | app _ K f =>
          match K with
          | RFc C =>
            match isNum c with
            | some _ => roapp C (app TN (cd f) c) (cd a) (cd b)
            | none => app W cF cc
          | var _ => app W cF cc
          | Kc _ _ => app W cF cc
          | Sc _ _ _ => app W cF cc
          | Zc => app W cF cc
          | Suc => app W cF cc
          | Rc _ => app W cF cc
          | ZOc => app W cF cc
          | Supc => app W cF cc
          | ROc _ => app W cF cc
          | Pc _ _ => app W cF cc
          | P1c _ _ => app W cF cc
          | P2c _ _ => app W cF cc
          | app _ _ _ => app W cF cc
        | var _ => app W cF cc
        | Kc _ _ => app W cF cc
        | Zc => app W cF cc
        | Suc => app W cF cc
        | ZOc => app W cF cc
        | Supc => app W cF cc
        | Pc _ _ => app W cF cc
        | P1c _ _ => app W cF cc
        | P2c _ _ => app W cF cc
        | RFc _ => app W cF cc
      | var _ => app W cF cc
      | Sc _ _ _ => app W cF cc
      | Zc => app W cF cc
      | Suc => app W cF cc
      | Rc _ => app W cF cc
      | ZOc => app W cF cc
      | Supc => app W cF cc
      | ROc _ => app W cF cc
      | Pc _ _ => app W cF cc
      | P1c _ _ => app W cF cc
      | P2c _ _ => app W cF cc
      | RFc _ => app W cF cc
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
          | ZOc => app W F cc
          | Supc => app W F cc
          | ROc _ => app W F cc
          | P1c _ _ => app W F cc
          | P2c _ _ => app W F cc
          | RFc _ => app W F cc
          | app _ _ _ => app W F cc
        | var _ => app W F cc
        | Kc _ _ => app W F cc
        | Sc _ _ _ => app W F cc
        | Zc => app W F cc
        | Suc => app W F cc
        | Rc _ => app W F cc
        | ZOc => app W F cc
        | Supc => app W F cc
        | ROc _ => app W F cc
        | Pc _ _ => app W F cc
        | P1c _ _ => app W F cc
        | P2c _ _ => app W F cc
        | RFc _ => app W F cc
      | var _ => app W F cc
      | Kc _ _ => app W F cc
      | Sc _ _ _ => app W F cc
      | Zc => app W F cc
      | Suc => app W F cc
      | Rc _ => app W F cc
      | ZOc => app W F cc
      | Supc => app W F cc
      | ROc _ => app W F cc
      | Pc _ _ => app W F cc
      | P1c _ _ => app W F cc
      | P2c _ _ => app W F cc
      | RFc _ => app W F cc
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
          | ZOc => app W F cc
          | Supc => app W F cc
          | ROc _ => app W F cc
          | P1c _ _ => app W F cc
          | P2c _ _ => app W F cc
          | RFc _ => app W F cc
          | app _ _ _ => app W F cc
        | var _ => app W F cc
        | Kc _ _ => app W F cc
        | Sc _ _ _ => app W F cc
        | Zc => app W F cc
        | Suc => app W F cc
        | Rc _ => app W F cc
        | ZOc => app W F cc
        | Supc => app W F cc
        | ROc _ => app W F cc
        | Pc _ _ => app W F cc
        | P1c _ _ => app W F cc
        | P2c _ _ => app W F cc
        | RFc _ => app W F cc
      | var _ => app W F cc
      | Kc _ _ => app W F cc
      | Sc _ _ _ => app W F cc
      | Zc => app W F cc
      | Suc => app W F cc
      | Rc _ => app W F cc
      | ZOc => app W F cc
      | Supc => app W F cc
      | ROc _ => app W F cc
      | Pc _ _ => app W F cc
      | P1c _ _ => app W F cc
      | P2c _ _ => app W F cc
      | RFc _ => app W F cc
    | var _ => app W cF cc
    | Kc _ _ => app W cF cc
    | Sc _ _ _ => app W cF cc
    | Zc => app W cF cc
    | Suc => app W cF cc
    | Rc _ => app W cF cc
    | ZOc => app W cF cc
    | Supc => app W cF cc
    | ROc _ => app W cF cc
    | Pc _ _ => app W cF cc
    | RFc _ => app W cF cc

/-- Rocq: `Analysis.SystemTO.is_pair`. -/
def IsPair (c : Term) : Prop := ∃ Y Z C D a b, c = app Y (app Z (Pc C D) a) b

/-- Rocq: `Analysis.SystemTO.is_ocon`. -/
def IsOcon (t : Term) : Prop := t = ZOc ∨ ∃ V f, t = app V Supc f

/-- Rocq: `Analysis.SystemTO.pair_dec`. -/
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

/-- Rocq: `Analysis.SystemTO.cd_P1_nopair`. -/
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

/-- Rocq: `Analysis.SystemTO.cd_P2_nopair`. -/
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

/-- Rocq: `Analysis.SystemTO.ocon_dec`. -/
theorem ocon_dec (t : Term) : IsOcon t ∨ ¬ IsOcon t := by
  cases t with
  | ZOc => exact .inl (.inl rfl)
  | app V G f =>
    cases G with
    | Supc => exact .inl (.inr ⟨V, f, rfl⟩)
    | _ => exact .inr fun h => by rcases h with h | ⟨_, _, h⟩ <;> cases h
  | _ => exact .inr fun h => by rcases h with h | ⟨_, _, h⟩ <;> cases h

/-- Rocq: `Analysis.SystemTO.cd_RO_nocon`. -/
theorem cd_RO_nocon (W Y X C : Ty) (t a c : Term) (ht : ¬ IsOcon t) :
    cd (app W (app Y (app X (ROc C) t) a) c) = app W (cd (app Y (app X (ROc C) t) a)) (cd c) := by
  cases t with
  | ZOc => exact absurd (.inl rfl) ht
  | app V G f =>
    cases G with
    | Supc => exact absurd (.inr ⟨V, f, rfl⟩) ht
    | _ => rfl
  | _ => rfl

/-- The redex shapes, and what `cd` does on the rest. Rocq: `Analysis.SystemTO.app_rest`. -/
abbrev app_rest (W : Ty) (F c : Term) : Prop :=
  cd (app W F c) = app W (cd F) (cd c) ∧
  (∀ X A B a, F ≠ app X (Kc A B) a) ∧
  (∀ Y X A B C a b, F ≠ app Y (app X (Sc A B C) a) b) ∧
  (∀ Y X C t a, F = app Y (app X (Rc C) t) a → isNum t = none) ∧
  (∀ Y X C t a, F = app Y (app X (ROc C) t) a → ¬ IsOcon t) ∧
  (∀ V Y X C f a b, F = app V (app Y (app X (RFc C) f) a) b → isNum c = none) ∧
  ((∃ A B, F = P1c A B ∨ F = P2c A B) → ¬ IsPair c)

/-- The default branch of `app_view`. -/
local macro "view_default" : tactic => `(tactic| (
  refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩)))))))
  · intro _ _ _ _ h; cases h
  · intro _ _ _ _ _ _ _ h; cases h
  · intro _ _ _ _ _ h; cases h
  · intro _ _ _ _ _ h; cases h
  · intro _ _ _ _ _ _ _ h; cases h
  · intro ⟨_, _, h⟩; cases h with | inl h => cases h | inr h => cases h))

/-- The shapes of an application, as `cd` sees them. Rocq: `Analysis.SystemTO.app_view`. -/
theorem app_view (W : Ty) (F c : Term) :
    (∃ X A B a, F = app X (Kc A B) a) ∨
    (∃ Y X A B C a b, F = app Y (app X (Sc A B C) a) b) ∨
    (∃ Y X C t a n, F = app Y (app X (Rc C) t) a ∧ isNum t = some n) ∨
    (∃ Y X C a, F = app Y (app X (ROc C) ZOc) a) ∨
    (∃ Y X C V f a, F = app Y (app X (ROc C) (app V Supc f)) a) ∨
    (∃ V Y X C f a b m, F = app V (app Y (app X (RFc C) f) a) b ∧ isNum c = some m) ∨
    (∃ A B Y Z C D a b, F = P1c A B ∧ c = app Y (app Z (Pc C D) a) b) ∨
    (∃ A B Y Z C D a b, F = P2c A B ∧ c = app Y (app Z (Pc C D) a) b) ∨
    app_rest W F c := by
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
          refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)))))))
          · dsimp only [cd]; rw [e]
          · intro _ _ _ _ h; cases h
          · intro _ _ _ _ _ _ _ h; cases h
          · intro _ _ _ _ _ h; cases h; exact e
          · intro _ _ _ _ _ h; cases h
          · intro _ _ _ _ _ _ _ h; cases h
          · intro ⟨_, _, h⟩; cases h with | inl h => cases h | inr h => cases h
      | ROc C =>
        rcases ocon_dec a with (rfl | ⟨V, f, rfl⟩) | ha
        · exact .inr (.inr (.inr (.inl ⟨_, _, _, _, rfl⟩)))
        · exact .inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, _, rfl⟩))))
        · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
            ⟨cd_RO_nocon _ _ _ _ _ _ _ ha, ?_, ?_, ?_, ?_, ?_, ?_⟩)))))))
          · intro _ _ _ _ h; cases h
          · intro _ _ _ _ _ _ _ h; cases h
          · intro _ _ _ _ _ h; cases h
          · intro _ _ _ _ _ h; cases h; exact ha
          · intro _ _ _ _ _ _ _ h; cases h
          · intro ⟨_, _, h⟩; cases h with | inl h => cases h | inr h => cases h
      | app X0 K f =>
        cases K with
        | RFc C =>
          cases e : isNum c with
          | some m => exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, _, _, m, rfl, rfl⟩)))))
          | none =>
            refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)))))))
            · dsimp only [cd]; rw [e]
            · intro _ _ _ _ h; cases h
            · intro _ _ _ _ _ _ _ h; cases h
            · intro _ _ _ _ _ h; cases h
            · intro _ _ _ _ _ h; cases h
            · intro _ _ _ _ _ _ _ _; exact e
            · intro ⟨_, _, h⟩; cases h with | inl h => cases h | inr h => cases h
        | _ => view_default
      | _ => view_default
    | _ => view_default
  | P1c A B =>
    cases pair_dec c with
    | inl hp =>
      obtain ⟨Y, Z, C, D, a, b, rfl⟩ := hp
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, _, _, _, rfl, rfl⟩))))))
    | inr hp =>
      refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        ⟨cd_P1_nopair W A B c hp, ?_, ?_, ?_, ?_, ?_, fun _ => hp⟩)))))))
      · intro _ _ _ _ h; cases h
      · intro _ _ _ _ _ _ _ h; cases h
      · intro _ _ _ _ _ h; cases h
      · intro _ _ _ _ _ h; cases h
      · intro _ _ _ _ _ _ _ h; cases h
  | P2c A B =>
    cases pair_dec c with
    | inl hp =>
      obtain ⟨Y, Z, C, D, a, b, rfl⟩ := hp
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, _, _, _, rfl, rfl⟩)))))))
    | inr hp =>
      refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        ⟨cd_P2_nopair W A B c hp, ?_, ?_, ?_, ?_, ?_, fun _ => hp⟩)))))))
      · intro _ _ _ _ h; cases h
      · intro _ _ _ _ _ _ _ h; cases h
      · intro _ _ _ _ _ h; cases h
      · intro _ _ _ _ _ h; cases h
      · intro _ _ _ _ _ _ _ h; cases h
  | _ => view_default

/-- Rocq: `Analysis.SystemTO.par_atom`. -/
theorem par_atom {M N : Term} (h : Par M N) (hm : ∀ A F c, M ≠ app A F c) : N = M := by
  cases h with
  | refl => rfl
  | _ => exact absurd rfl (hm _ _ _)

/-- Rocq: `Analysis.SystemTO.par_num`. -/
theorem par_num : ∀ (n : Nat) {N : Term}, Par (num n) N → N = num n
  | 0, _, h => par_atom h (fun _ _ _ e => by cases e)
  | n + 1, _, h => by
    cases h with
    | refl => rfl
    | app _ _ _ _ _ hs hn =>
      rw [par_atom hs (fun _ _ _ e => by cases e), par_num n hn]; rfl

/-- Rocq: `Analysis.SystemTO.par_K1`. -/
theorem par_K1 {X A B : Ty} {a N : Term} (h : Par (app X (Kc A B) a) N) :
    ∃ a', N = app X (Kc A B) a' ∧ Par a a' := by
  cases h with
  | refl => exact ⟨a, rfl, .refl _⟩
  | app _ _ _ _ _ hK ha => rw [par_atom hK (fun _ _ _ e => by cases e)]; exact ⟨_, rfl, ha⟩

/-- Rocq: `Analysis.SystemTO.par_S1`. -/
theorem par_S1 {X A B C : Ty} {a N : Term} (h : Par (app X (Sc A B C) a) N) :
    ∃ a', N = app X (Sc A B C) a' ∧ Par a a' := by
  cases h with
  | refl => exact ⟨a, rfl, .refl _⟩
  | app _ _ _ _ _ hK ha => rw [par_atom hK (fun _ _ _ e => by cases e)]; exact ⟨_, rfl, ha⟩

/-- Rocq: `Analysis.SystemTO.par_S2`. -/
theorem par_S2 {Y X A B C : Ty} {a b N : Term} (h : Par (app Y (app X (Sc A B C) a) b) N) :
    ∃ a' b', N = app Y (app X (Sc A B C) a') b' ∧ Par a a' ∧ Par b b' := by
  cases h with
  | refl => exact ⟨a, b, rfl, .refl _, .refl _⟩
  | app _ _ _ _ _ hF hb =>
    obtain ⟨a', rfl, ha⟩ := par_S1 hF
    exact ⟨a', _, rfl, ha, hb⟩

/-- Rocq: `Analysis.SystemTO.par_R1`. -/
theorem par_R1 {X C : Ty} {t N : Term} (h : Par (app X (Rc C) t) N) :
    ∃ t', N = app X (Rc C) t' ∧ Par t t' := by
  cases h with
  | refl => exact ⟨t, rfl, .refl _⟩
  | app _ _ _ _ _ hK ht => rw [par_atom hK (fun _ _ _ e => by cases e)]; exact ⟨_, rfl, ht⟩

/-- Rocq: `Analysis.SystemTO.par_R2`. -/
theorem par_R2 {Y X C : Ty} {t a N : Term} (h : Par (app Y (app X (Rc C) t) a) N) :
    ∃ t' a', N = app Y (app X (Rc C) t') a' ∧ Par t t' ∧ Par a a' := by
  cases h with
  | refl => exact ⟨t, a, rfl, .refl _, .refl _⟩
  | app _ _ _ _ _ hF ha =>
    obtain ⟨t', rfl, ht⟩ := par_R1 hF
    exact ⟨t', _, rfl, ht, ha⟩

/-- Rocq: `Analysis.SystemTO.par_RO1`. -/
theorem par_RO1 {X C : Ty} {t N : Term} (h : Par (app X (ROc C) t) N) :
    ∃ t', N = app X (ROc C) t' ∧ Par t t' := by
  cases h with
  | refl => exact ⟨t, rfl, .refl _⟩
  | app _ _ _ _ _ hK ht => rw [par_atom hK (fun _ _ _ e => by cases e)]; exact ⟨_, rfl, ht⟩

/-- Rocq: `Analysis.SystemTO.par_RO2`. -/
theorem par_RO2 {Y X C : Ty} {t a N : Term} (h : Par (app Y (app X (ROc C) t) a) N) :
    ∃ t' a', N = app Y (app X (ROc C) t') a' ∧ Par t t' ∧ Par a a' := by
  cases h with
  | refl => exact ⟨t, a, rfl, .refl _, .refl _⟩
  | app _ _ _ _ _ hF ha =>
    obtain ⟨t', rfl, ht⟩ := par_RO1 hF
    exact ⟨t', _, rfl, ht, ha⟩

/-- Rocq: `Analysis.SystemTO.par_RF1`. -/
theorem par_RF1 {X C : Ty} {f N : Term} (h : Par (app X (RFc C) f) N) :
    ∃ f', N = app X (RFc C) f' ∧ Par f f' := by
  cases h with
  | refl => exact ⟨f, rfl, .refl _⟩
  | app _ _ _ _ _ hK hf => rw [par_atom hK (fun _ _ _ e => by cases e)]; exact ⟨_, rfl, hf⟩

/-- Rocq: `Analysis.SystemTO.par_RF2`. -/
theorem par_RF2 {Y X C : Ty} {f a N : Term} (h : Par (app Y (app X (RFc C) f) a) N) :
    ∃ f' a', N = app Y (app X (RFc C) f') a' ∧ Par f f' ∧ Par a a' := by
  cases h with
  | refl => exact ⟨f, a, rfl, .refl _, .refl _⟩
  | app _ _ _ _ _ hF ha =>
    obtain ⟨f', rfl, hf⟩ := par_RF1 hF
    exact ⟨f', _, rfl, hf, ha⟩

/-- Rocq: `Analysis.SystemTO.par_RF3`. -/
theorem par_RF3 {W Y X C : Ty} {f a b N : Term} (h : Par (app W (app Y (app X (RFc C) f) a) b) N) :
    ∃ f' a' b', N = app W (app Y (app X (RFc C) f') a') b' ∧ Par f f' ∧ Par a a' ∧ Par b b' := by
  cases h with
  | refl => exact ⟨f, a, b, rfl, .refl _, .refl _, .refl _⟩
  | app _ _ _ _ _ hF hb =>
    obtain ⟨f', a', rfl, hf, ha⟩ := par_RF2 hF
    exact ⟨f', a', _, rfl, hf, ha, hb⟩

/-- Rocq: `Analysis.SystemTO.par_Sup1`. -/
theorem par_Sup1 {V : Ty} {f N : Term} (h : Par (app V Supc f) N) :
    ∃ f', N = app V Supc f' ∧ Par f f' := by
  cases h with
  | refl => exact ⟨f, rfl, .refl _⟩
  | app _ _ _ _ _ hK hf => rw [par_atom hK (fun _ _ _ e => by cases e)]; exact ⟨_, rfl, hf⟩

/-- Rocq: `Analysis.SystemTO.par_Pc1`. -/
theorem par_Pc1 {X A B : Ty} {a N : Term} (h : Par (app X (Pc A B) a) N) :
    ∃ a', N = app X (Pc A B) a' ∧ Par a a' := by
  cases h with
  | refl => exact ⟨a, rfl, .refl _⟩
  | app _ _ _ _ _ hK ha => rw [par_atom hK (fun _ _ _ e => by cases e)]; exact ⟨_, rfl, ha⟩

/-- Rocq: `Analysis.SystemTO.par_Pc2`. -/
theorem par_Pc2 {Y X A B : Ty} {a b N : Term} (h : Par (app Y (app X (Pc A B) a) b) N) :
    ∃ a' b', N = app Y (app X (Pc A B) a') b' ∧ Par a a' ∧ Par b b' := by
  cases h with
  | refl => exact ⟨a, b, rfl, .refl _, .refl _⟩
  | app _ _ _ _ _ hF hb =>
    obtain ⟨a', rfl, ha⟩ := par_Pc1 hF
    exact ⟨a', _, rfl, ha, hb⟩

/-- Rocq: `Analysis.SystemTO.par_rostep`. -/
theorem par_rostep (C : Ty) {f f' a a' b b' : Term} (hf : Par f f') (ha : Par a a') (hb : Par b b') :
    Par (rostep C f a b) (rostep C f' a' b') :=
  .app _ _ _ _ _ (.app _ _ _ _ _ hb hf)
    (.app _ _ _ _ _ (.app _ _ _ _ _ (.app _ _ _ _ _ (.refl _) hf) ha) hb)

/-- Rocq: `Analysis.SystemTO.par_roapp`. -/
theorem par_roapp (C : Ty) {t t' a a' b b' : Term} (ht : Par t t') (ha : Par a a') (hb : Par b b') :
    Par (roapp C t a b) (roapp C t' a' b') :=
  .app _ _ _ _ _ (.app _ _ _ _ _ (.app _ _ _ _ _ (.refl _) ht) ha) hb

theorem cd_num : ∀ n, cd (num n) = num n
  | 0 => rfl
  | n + 1 => by show app TN Suc (cd (num n)) = _; rw [cd_num n]; rfl

/-- Rocq: `Analysis.SystemTO.par_self_cd`. -/
theorem par_self_cd : ∀ M : Term, Par M (cd M)
  | var _ => .refl _
  | Kc _ _ => .refl _
  | Sc _ _ _ => .refl _
  | Zc => .refl _
  | Suc => .refl _
  | Rc _ => .refl _
  | ZOc => .refl _
  | Supc => .refl _
  | ROc _ => .refl _
  | Pc _ _ => .refl _
  | P1c _ _ => .refl _
  | P2c _ _ => .refl _
  | RFc _ => .refl _
  | app W F c => by
    have ihF := par_self_cd F
    have ihc := par_self_cd c
    rcases app_view W F c with ⟨X, A, B, a, rfl⟩ | ⟨Y, X, A, B, C, a, b, rfl⟩ |
        ⟨Y, X, C, t, a, n, rfl, hn⟩ | ⟨Y, X, C, a, rfl⟩ | ⟨Y, X, C, V, f, a, rfl⟩ |
        ⟨V, Y, X, C, f, a, b, m, rfl, hm⟩ | ⟨A, B, Y, Z, C, D, a, b, rfl, rfl⟩ |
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
    · obtain ⟨t', a', E, _, ha⟩ := par_RO2 ihF
      have E' : app Y (app X (ROc C) ZOc) (cd a) = app Y (app X (ROc C) t') a' := E
      injection E' with _ _ e
      show Par _ (cd a)
      rw [e]; exact .RO0 _ _ _ _ _ _ _ ha
    · obtain ⟨t', a', E, ht, ha⟩ := par_RO2 ihF
      have E' : app Y (app X (ROc C) (app V Supc (cd f))) (cd a) = app Y (app X (ROc C) t') a' := E
      injection E' with _ e1 e2
      injection e1 with _ _ e1
      subst e1
      obtain ⟨f', E2, hf⟩ := par_Sup1 ht
      injection E2 with _ _ e3
      show Par _ (rostep C (cd f) (cd a) (cd c))
      rw [e3, e2]; exact .ROS _ _ _ _ _ _ _ _ _ _ _ hf ha ihc
    · obtain ⟨f', a', b', E, hf, ha, hb⟩ := par_RF3 ihF
      have E' : app V (app Y (app X (RFc C) (cd f)) (cd a)) (cd b) =
          app V (app Y (app X (RFc C) f') a') b' := E
      injection E' with _ e1 e3
      injection e1 with _ e1 e2
      injection e1 with _ _ e1
      dsimp only [cd]
      rw [hm, e1, e2, e3]; exact .RF _ _ _ _ _ _ _ _ _ _ _ _ _ hm hf ha hb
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

/-- Rocq: `Analysis.SystemTO.par_cd`. -/
theorem par_cd {M N : Term} (h : Par M N) : Par N (cd M) := by
  induction h with
  | refl M => exact par_self_cd M
  | app W F F' c c' hF hc ihF ihc =>
    rcases app_view W F c with ⟨X, A, B, a, rfl⟩ | ⟨Y, X, A, B, C, a, b, rfl⟩ |
        ⟨Y, X, C, t, a, n, rfl, hn⟩ | ⟨Y, X, C, a, rfl⟩ | ⟨Y, X, C, V, f, a, rfl⟩ |
        ⟨V, Y, X, C, f, a, b, m, rfl, hm⟩ | ⟨A, B, Y, Z, C, D, a, b, rfl, rfl⟩ |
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
    · obtain ⟨t', a', rfl, ht, _⟩ := par_RO2 hF
      rw [par_atom ht (fun _ _ _ e => by cases e)]
      obtain ⟨t'', a'', E, _, ha'⟩ := par_RO2 ihF
      have E' : app Y (app X (ROc C) ZOc) (cd a) = app Y (app X (ROc C) t'') a'' := E
      injection E' with _ _ e
      show Par _ (cd a)
      rw [e]; exact .RO0 _ _ _ _ _ _ _ ha'
    · obtain ⟨t', a', rfl, ht, _⟩ := par_RO2 hF
      obtain ⟨f', rfl, _⟩ := par_Sup1 ht
      obtain ⟨t'', a'', E, ht', ha'⟩ := par_RO2 ihF
      have E' : app Y (app X (ROc C) (app V Supc (cd f))) (cd a) = app Y (app X (ROc C) t'') a'' := E
      injection E' with _ e1 e2
      injection e1 with _ _ e1
      subst e1
      obtain ⟨f'', E2, hf'⟩ := par_Sup1 ht'
      injection E2 with _ _ e3
      show Par _ (rostep C (cd f) (cd a) (cd c))
      rw [e3, e2]; exact .ROS _ _ _ _ _ _ _ _ _ _ _ hf' ha' ihc
    · obtain ⟨f', a', b', rfl, _, _, _⟩ := par_RF3 hF
      have Ec := isNum_spec c m hm
      subst Ec
      have Ec' := par_num m hc
      subst Ec'
      obtain ⟨f'', a'', b'', E, hf', ha', hb'⟩ := par_RF3 ihF
      have E' : app V (app Y (app X (RFc C) (cd f)) (cd a)) (cd b) =
          app V (app Y (app X (RFc C) f'') a'') b'' := E
      injection E' with _ e1 e3
      injection e1 with _ e1 e2
      injection e1 with _ _ e1
      dsimp only [cd]
      rw [isNum_num, e1, e2, e3]; exact .RF _ _ _ _ _ _ _ _ _ _ _ _ _ (isNum_num m) hf' ha' hb'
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
  | RO0 _ _ _ _ _ _ _ _ iha => exact iha
  | ROS C _ _ _ _ _ _ _ _ _ _ _ _ _ ihf iha ihb => exact par_rostep C ihf iha ihb
  | RF C _ _ _ _ _ _ _ _ _ _ _ _ ht _ _ _ ihf iha ihb =>
    dsimp only [cd]; rw [ht]
    exact par_roapp C (.app _ _ _ _ _ ihf (.refl _)) iha ihb
  | P1 _ _ _ _ _ _ _ _ _ _ _ iha => exact iha
  | P2 _ _ _ _ _ _ _ _ _ _ _ ihb => exact ihb

/-- Rocq: `Analysis.SystemTO.strip`. -/
theorem strip {M N1 N2 : Term} (h1 : Par M N1) (h2 : Star M N2) : ∃ P, Star N1 P ∧ Par N2 P := by
  induction h2 generalizing N1 with
  | refl => exact ⟨N1, .refl _, h1⟩
  | step M M1 N2 hs _ ih =>
    obtain ⟨P, hP1, hP2⟩ := ih (par_cd (step_par hs))
    exact ⟨P, star_trans (par_star (par_cd h1)) hP1, hP2⟩

/-- Rocq: `Analysis.SystemTO.confluence`. -/
theorem confluence {M N1 N2 : Term} (h1 : Star M N1) (h2 : Star M N2) :
    ∃ P, Star N1 P ∧ Star N2 P := by
  induction h1 generalizing N2 with
  | refl => exact ⟨N2, h2, .refl _⟩
  | step M M1 N1 hs _ ih =>
    obtain ⟨Q, hQ1, hQ2⟩ := strip (step_par hs) h2
    obtain ⟨P, hP1, hP2⟩ := ih hQ1
    exact ⟨P, hP1, star_trans (par_star hQ2) hP2⟩

/-! ## Normal forms and strong normalization -/

/-- Rocq: `Analysis.SystemTO.normal`. -/
def Normal (M : Term) : Prop := ∀ N, ¬ Step M N

/-- Rocq: `Analysis.SystemTO.SN`. -/
def SN (M : Term) : Prop := Acc (fun N M => Step M N) M

/-- Rocq: `Analysis.SystemTO.step_or_normal`. -/
theorem step_or_normal : ∀ M : Term, (∃ N, Step M N) ∨ Normal M
  | var _ => .inr fun _ h => nomatch h
  | Kc _ _ => .inr fun _ h => nomatch h
  | Sc _ _ _ => .inr fun _ h => nomatch h
  | Zc => .inr fun _ h => nomatch h
  | Suc => .inr fun _ h => nomatch h
  | Rc _ => .inr fun _ h => nomatch h
  | ZOc => .inr fun _ h => nomatch h
  | Supc => .inr fun _ h => nomatch h
  | ROc _ => .inr fun _ h => nomatch h
  | Pc _ _ => .inr fun _ h => nomatch h
  | P1c _ _ => .inr fun _ h => nomatch h
  | P2c _ _ => .inr fun _ h => nomatch h
  | RFc _ => .inr fun _ h => nomatch h
  | app W F c => by
    rcases step_or_normal F with ⟨F', hF⟩ | hF
    · exact .inl ⟨_, .l _ _ _ _ hF⟩
    rcases step_or_normal c with ⟨c', hc⟩ | hc
    · exact .inl ⟨_, .r _ _ _ _ hc⟩
    rcases app_view W F c with ⟨X, A, B, a, rfl⟩ | ⟨Y, X, A, B, C, a, b, rfl⟩ |
        ⟨Y, X, C, t, a, n, rfl, hn⟩ | ⟨Y, X, C, a, rfl⟩ | ⟨Y, X, C, V, f, a, rfl⟩ |
        ⟨V, Y, X, C, f, a, b, m, rfl, hm⟩ | ⟨A, B, Y, Z, C, D, a, b, rfl, rfl⟩ |
        ⟨A, B, Y, Z, C, D, a, b, rfl, rfl⟩ | ⟨_, HK, HS, HR, HRO, HRF, HP⟩
    · exact .inl ⟨_, .K _ _ _ _ _ _⟩
    · exact .inl ⟨_, .S _ _ _ _ _ _ _ _ _⟩
    · cases n with
      | zero => exact .inl ⟨_, .R0 _ _ _ _ _ _ _ hn⟩
      | succ n => exact .inl ⟨_, .RS _ _ _ _ _ _ _ _ hn⟩
    · exact .inl ⟨_, .RO0 _ _ _ _ _ _⟩
    · exact .inl ⟨_, .ROS _ _ _ _ _ _ _ _⟩
    · exact .inl ⟨_, .RF _ _ _ _ _ _ _ _ _ _ hm⟩
    · exact .inl ⟨_, .P1 _ _ _ _ _ _ _ _ _⟩
    · exact .inl ⟨_, .P2 _ _ _ _ _ _ _ _ _⟩
    · refine .inr fun N h => ?_
      cases h with
      | K => exact HK _ _ _ _ rfl
      | S => exact HS _ _ _ _ _ _ _ rfl
      | R0 _ _ _ _ _ _ _ ht => rw [HR _ _ _ _ _ rfl] at ht; cases ht
      | RS _ _ _ _ _ _ _ _ ht => rw [HR _ _ _ _ _ rfl] at ht; cases ht
      | RO0 => exact HRO _ _ _ _ _ rfl (.inl rfl)
      | ROS => exact HRO _ _ _ _ _ rfl (.inr ⟨_, _, rfl⟩)
      | RF _ _ _ _ _ _ _ _ _ _ ht => rw [HRF _ _ _ _ _ _ _ rfl] at ht; cases ht
      | P1 => exact HP ⟨_, _, .inl rfl⟩ ⟨_, _, _, _, _, _, rfl⟩
      | P2 => exact HP ⟨_, _, .inr rfl⟩ ⟨_, _, _, _, _, _, rfl⟩
      | l _ _ _ _ h => exact hF _ h
      | r _ _ _ _ h => exact hc _ h

/-- Rocq: `Analysis.SystemTO.SN_normal_form`. -/
theorem SN_normal_form {M : Term} (h : SN M) : ∃ N, Star M N ∧ Normal N := by
  induction h with
  | intro M _ ih =>
    rcases step_or_normal M with ⟨M', hs⟩ | hn
    · obtain ⟨N, hN1, hN2⟩ := ih M' hs
      exact ⟨N, .step _ _ _ hs hN1, hN2⟩
    · exact ⟨M, .refl _, hn⟩

/-- Rocq: `Analysis.SystemTO.star_typing`. -/
theorem star_typing {Γ : List Ty} {M N : Term} {A : Ty} (h : Star M N) (ht : Typing Γ M A) :
    Typing Γ N A := by
  induction h with
  | refl => exact ht
  | step _ _ _ hs _ ih => exact ih (subject_reduction hs ht)

/-- Rocq: `Analysis.SystemTO.star_normal`. -/
theorem star_normal {M N : Term} (hn : Normal M) (h : Star M N) : N = M := by
  cases h with
  | refl => rfl
  | step _ _ _ hs _ => exact (hn _ hs).elim

/-! ## Closed normal terms -/

/-- Closed normal terms are numerals, the tree constructors applied to values,
pairs, or partial applications of constants. Rocq: `Analysis.SystemTO.value`. -/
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
  | ZO : Value ZOc
  | Sup : Value Supc
  | Sup1 (X : Ty) (f : Term) : Value (app X Supc f)
  | RO (C : Ty) : Value (ROc C)
  | RO1 (X C : Ty) (t : Term) : Value t → Value (app X (ROc C) t)
  | RO2 (Y X C : Ty) (t a : Term) : Value t → Value (app Y (app X (ROc C) t) a)
  | P (A B : Ty) : Value (Pc A B)
  | P1 (X A B : Ty) (a : Term) : Value (app X (Pc A B) a)
  | P2 (Y X A B : Ty) (a b : Term) : Value (app Y (app X (Pc A B) a) b)
  | Fst (A B : Ty) : Value (P1c A B)
  | Snd (A B : Ty) : Value (P2c A B)
  | RF (C : Ty) : Value (RFc C)
  | RF1 (X C : Ty) (f : Term) : Value (app X (RFc C) f)
  | RF2 (Y X C : Ty) (f a : Term) : Value (app Y (app X (RFc C) f) a)
  | RF3 (W Y X C : Ty) (f a b : Term) : Value (app W (app Y (app X (RFc C) f) a) b)

/-- Value shapes that are not of a base or pair type: the head constant's type
is an arrow too long to fit. -/
local macro "value_shape" : tactic => `(tactic| first
  | (obtain ⟨h, _⟩ := typing_app ‹Typing _ _ _›; obtain ⟨h, _⟩ := typing_app h;
     obtain ⟨h, _⟩ := typing_app h; cases h; done)
  | (obtain ⟨h, _⟩ := typing_app ‹Typing _ _ _›; obtain ⟨h, _⟩ := typing_app h; cases h; done)
  | (obtain ⟨h, _⟩ := typing_app ‹Typing _ _ _›; cases h; done)
  | (cases ‹Typing _ _ _›; done))

/-- Rocq: `Analysis.SystemTO.value_nat`. -/
theorem value_nat {Γ : List Ty} {M : Term} (hv : Value M) (ht : Typing Γ M TN) : ∃ n, M = num n := by
  cases hv with
  | numeral n => exact ⟨n, rfl⟩
  | _ => exfalso; value_shape

/-- Rocq: `Analysis.SystemTO.value_O`. -/
theorem value_O {Γ : List Ty} {M : Term} (hv : Value M) (ht : Typing Γ M TO) : IsOcon M := by
  cases hv with
  | numeral n => cases typing_unique ht (typing_num Γ n)
  | ZO => exact .inl rfl
  | Sup1 X f => exact .inr ⟨X, f, rfl⟩
  | _ => exfalso; value_shape

/-- Rocq: `Analysis.SystemTO.value_pair`. -/
theorem value_pair {Γ : List Ty} {M : Term} {A B : Ty} (hv : Value M) (ht : Typing Γ M (TPr A B)) :
    ∃ Y X C D a b, M = app Y (app X (Pc C D) a) b := by
  cases hv with
  | numeral n => cases typing_unique ht (typing_num Γ n)
  | P2 Y X C D a b => exact ⟨Y, X, C, D, a, b, rfl⟩
  | _ => exfalso; value_shape

/-- Rocq: `Analysis.SystemTO.normal_app_l`. -/
theorem normal_app_l {A : Ty} {M N : Term} (h : Normal (app A M N)) : Normal M :=
  fun _ hs => h _ (.l _ _ _ _ hs)

/-- Rocq: `Analysis.SystemTO.normal_app_r`. -/
theorem normal_app_r {A : Ty} {M N : Term} (h : Normal (app A M N)) : Normal N :=
  fun _ hs => h _ (.r _ _ _ _ hs)

/-- Rocq: `Analysis.SystemTO.closed_normal_value`. -/
theorem closed_normal_value {M : Term} {A : Ty} (h : Typing [] M A) (hn : Normal M) : Value M := by
  induction h with
  | var x A hx => cases x <;> cases hx
  | K => exact .K _ _
  | S => exact .S _ _ _
  | Z => exact .numeral 0
  | Suc => exact .Suc
  | R => exact .R _
  | ZO => exact .ZO
  | Sup => exact .Sup
  | RO => exact .RO _
  | P => exact .P _ _
  | P1 => exact .Fst _ _
  | P2 => exact .Snd _ _
  | RF => exact .RF _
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
    | ZO => cases hF
    | Sup => exact .Sup1 _ _
    | Sup1 => obtain ⟨h, _⟩ := typing_app hF; cases h
    | RO => exact .RO1 _ _ _ vN
    | RO1 _ _ _ vt => exact .RO2 _ _ _ _ _ vt
    | RO2 _ _ _ t _ vt =>
      obtain ⟨h1, _⟩ := typing_app hF
      obtain ⟨h1, ht⟩ := typing_app h1
      cases h1
      rcases value_O vt ht with rfl | ⟨V, f, rfl⟩
      · exact (hn _ (.RO0 _ _ _ _ _ _)).elim
      · exact (hn _ (.ROS _ _ _ _ _ _ _ _)).elim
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
    | RF => exact .RF1 _ _ _
    | RF1 => exact .RF2 _ _ _ _ _
    | RF2 => exact .RF3 _ _ _ _ _ _ _
    | RF3 =>
      obtain ⟨h1, _⟩ := typing_app hF
      obtain ⟨h1, _⟩ := typing_app h1
      obtain ⟨h1, _⟩ := typing_app h1
      cases h1
      obtain ⟨m, rfl⟩ := value_nat vN hN
      exact (hn _ (.RF _ _ _ _ _ _ _ _ _ _ (isNum_num m))).elim

theorem num_inj' {n m : Nat} (h : num n = num m) : n = m := by
  have h' := congrArg isNum h
  rw [isNum_num, isNum_num] at h'
  exact Option.some.inj h'

/-! ## Evaluation, given strong normalization -/

/-- Every strongly normalizing closed term of type `N` reduces to a unique
numeral. Rocq: `Analysis.SystemTO.T_value_of_SN`. -/
theorem T_value_of_SN {M : Term} (hSN : SN M) (h : Typing [] M TN) :
    ∃ n, Star M (num n) ∧ ∀ m, Star M (num m) → m = n := by
  obtain ⟨N, hMN, hN⟩ := SN_normal_form hSN
  have hNt := star_typing hMN h
  obtain ⟨n, rfl⟩ := value_nat (closed_normal_value hNt hN) hNt
  refine ⟨n, hMN, fun m hm => ?_⟩
  obtain ⟨P, hP1, hP2⟩ := confluence hMN hm
  have e1 := star_normal (fun _ hs => num_normal n _ hs) hP1
  have e2 := star_normal (fun _ hs => num_normal m _ hs) hP2
  exact num_inj' (e2.symm.trans e1)

/-- Every strongly normalizing closed term of type `O` reduces to a
constructor. Rocq: `Analysis.SystemTO.O_value_of_SN`. -/
theorem O_value_of_SN {M : Term} (hSN : SN M) (h : Typing [] M TO) :
    Star M ZOc ∨ ∃ V f, Star M (app V Supc f) ∧ Typing [] f (TAr TN TO) := by
  obtain ⟨N, hMN, hN⟩ := SN_normal_form hSN
  have hNt := star_typing hMN h
  rcases value_O (closed_normal_value hNt hN) hNt with rfl | ⟨V, f, rfl⟩
  · exact .inl hMN
  · refine .inr ⟨V, f, hMN, ?_⟩
    obtain ⟨hs, hf⟩ := typing_app hNt
    cases hs
    exact hf

/-! ## Derived functions

The finite trees `J n`, with `J 0 = 0_O` and `J (n+1) = Sup (λ_. J n)`, and
the predecessor function `δ : O → N → O`, with `δ 0_O n = 0_O` and
`δ (Sup f) n = f n`. -/

/-- `λx. Sup (λ_. x)` as `S (K Sup) K_{O,N}`. Rocq: `Analysis.SystemTO.supK`. -/
def supK : Term :=
  app (TAr TO (TAr TN TO))
    (app (TAr TO (TAr (TAr TN TO) TO)) (Sc TO (TAr TN TO) TO)
      (app (TAr (TAr TN TO) TO) (Kc (TAr (TAr TN TO) TO) TO) Supc))
    (Kc TO TN)

/-- Rocq: `Analysis.SystemTO.Jt`. -/
def Jt (n : Term) : Term :=
  app (TAr TN (TAr TO TO)) (app TO (app TN (Rc TO) n) ZOc) (app (TAr TO TO) (Kc (TAr TO TO) TN) supK)

/-- Rocq: `Analysis.SystemTO.typing_supK`. -/
theorem typing_supK (Γ : List Ty) : Typing Γ supK (TAr TO TO) :=
  .app _ _ _ _ (.app _ _ _ _ (.S _ _ _) (.app _ _ _ _ (.K _ _) .Sup)) (.K _ _)

/-- Rocq: `Analysis.SystemTO.typing_Jt`. -/
theorem typing_Jt {Γ : List Ty} {n : Term} (h : Typing Γ n TN) : Typing Γ (Jt n) TO :=
  .app _ _ _ _ (.app _ _ _ _ (.app _ _ _ _ (.R _) h) .ZO) (.app _ _ _ _ (.K _ _) (typing_supK Γ))

/-- Rocq: `Analysis.SystemTO.Jt_0`. -/
theorem Jt_0 : Star (Jt (num 0)) ZOc := star_one (.R0 _ _ _ _ _ _ _ (isNum_num 0))

/-- Rocq: `Analysis.SystemTO.Jt_S`. -/
theorem Jt_S (n : Nat) :
    Star (Jt (num (n + 1))) (app (TAr TN TO) Supc (app TO (Kc TO TN) (Jt (num n)))) := by
  refine .step _ _ _ (.RS _ _ _ _ _ n _ _ (isNum_num (n + 1))) ?_
  refine star_trans (star_app_l _ _ (star_one (.K _ _ _ _ _ _))) ?_
  refine .step _ _ _ (.S _ _ _ _ _ _ _ _ _) ?_
  exact star_trans (star_app_l _ _ (star_one (.K _ _ _ _ _ _))) (.refl _)

/-- Rocq: `Analysis.SystemTO.deltaC`. -/
def deltaC : Ty := TAr TN TO

/-- Rocq: `Analysis.SystemTO.deltat`. -/
def deltat (z : Term) : Term :=
  roapp deltaC z (app TO (Kc TO TN) ZOc) (Kc (TAr TN TO) (TAr TN deltaC))

/-- Rocq: `Analysis.SystemTO.typing_deltat`. -/
theorem typing_deltat {Γ : List Ty} {z : Term} (h : Typing Γ z TO) : Typing Γ (deltat z) (TAr TN TO) :=
  typing_roapp h (.app _ _ _ _ (.K _ _) .ZO) (.K _ _)

/-- Rocq: `Analysis.SystemTO.deltat_0`. -/
theorem deltat_0 (n : Term) : Star (app TN (deltat ZOc) n) ZOc :=
  star_trans (star_app_l _ _ (star_RO0 _ _ _)) (star_one (.K _ _ _ _ _ _))

/-- Rocq: `Analysis.SystemTO.deltat_Sup`. -/
theorem deltat_Sup (V : Ty) (f n : Term) : Star (app TN (deltat (app V Supc f)) n) (app TN f n) :=
  star_trans (star_app_l _ _ (star_ROS _ _ _ _ _)) (star_app_l _ _ (star_one (.K _ _ _ _ _ _)))

end ConstructiveOrdinals.SystemTO
