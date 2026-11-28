import ConstructiveOrdinals.Analysis.HowardMeasure

/-!
# Terms of T_O with free variables

Port of `Ordinal/Analysis/SystemTOTerms.v`.

Substitution, typing in a context, bracket abstraction (`lamAt`), evaluation
of closed terms of type `N` (`Holds`, `T_eval`), and arithmetic as terms. Used
by the functional interpretation (`DialecticaO`) and by the lower bound
(`HowardLower*`). Evaluation rests on strong normalization of T_O
(`HowardMeasure`). The System T versions are in `Dialectica`; this file
extends them to the tree constructors and recursors.

Lean notes: matches spell out every constructor instead of using a wildcard,
which would make the definitions depend on `propext`.
-/

namespace ConstructiveOrdinals.SystemTO

open Ty Term

/-! ## Arithmetic and list helpers -/

theorem congrArg₂ {α β γ : Type} (f : α → β → γ) {a a' : α} {b b' : β} (ha : a = a') (hb : b = b') :
    f a b = f a' b' := by
  subst ha; subst hb; rfl

theorem add_eq_zero {a : Nat} : ∀ {b : Nat}, a + b = 0 → a = 0 ∧ b = 0
  | 0, h => ⟨h, rfl⟩
  | _ + 1, h => Nat.noConfusion h

theorem sub_self' : ∀ n : Nat, n - n = 0
  | 0 => rfl
  | n + 1 => (Nat.succ_sub_succ n n).trans (sub_self' n)

/-- The `i`th element of a list, or `d`. Rocq: `List.nth`. -/
def nthD {α : Type} : List α → Nat → α → α
  | [], _, d => d
  | a :: _, 0, _ => a
  | _ :: l, i + 1, d => nthD l i d

/-- Rocq: `List.Forall2`. -/
inductive Forall2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : Forall2 R [] []
  | cons {a : α} {b : β} {l : List α} {l' : List β} : R a b → Forall2 R l l' → Forall2 R (a :: l) (b :: l')

theorem Forall2.length_eq {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : Forall2 R l l') : l.length = l'.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg (· + 1) ih

/-! ## Terms with free variables

Terms of T have no binders, so substitution is a plain map over the
variables. -/

/-- Rocq: `Analysis.SystemTOTerms.tsub`. -/
def tsub (ρ : Nat → Term) : Term → Term
  | var i => ρ i
  | app A M N => app A (tsub ρ M) (tsub ρ N)
  | Kc A B => Kc A B
  | Sc A B C => Sc A B C
  | Zc => Zc
  | Suc => Suc
  | Rc C => Rc C
  | Pc A B => Pc A B
  | P1c A B => P1c A B
  | P2c A B => P2c A B
  | ZOc => ZOc
  | Supc => Supc
  | ROc C => ROc C
  | RFc C => RFc C

/-- Rocq: `Analysis.SystemTOTerms.tsub_ext`. -/
theorem tsub_ext {ρ ρ' : Nat → Term} (h : ∀ i, ρ i = ρ' i) : ∀ M, tsub ρ M = tsub ρ' M
  | var i => h i
  | app A M N => congrArg₂ (app A) (tsub_ext h M) (tsub_ext h N)
  | Kc _ _ => rfl
  | Sc _ _ _ => rfl
  | Zc => rfl
  | Suc => rfl
  | Rc _ => rfl
  | Pc _ _ => rfl
  | P1c _ _ => rfl
  | P2c _ _ => rfl
  | ZOc => rfl
  | Supc => rfl
  | ROc _ => rfl
  | RFc _ => rfl

/-- Rocq: `Analysis.SystemTOTerms.tsub_comp`. -/
theorem tsub_comp (σ ρ : Nat → Term) : ∀ M, tsub σ (tsub ρ M) = tsub (fun i => tsub σ (ρ i)) M
  | var _ => rfl
  | app A M N => congrArg₂ (app A) (tsub_comp σ ρ M) (tsub_comp σ ρ N)
  | Kc _ _ => rfl
  | Sc _ _ _ => rfl
  | Zc => rfl
  | Suc => rfl
  | Rc _ => rfl
  | Pc _ _ => rfl
  | P1c _ _ => rfl
  | P2c _ _ => rfl
  | ZOc => rfl
  | Supc => rfl
  | ROc _ => rfl
  | RFc _ => rfl

/-- Rocq: `Analysis.SystemTOTerms.tsub_num`. -/
theorem tsub_num (ρ : Nat → Term) : ∀ n, tsub ρ (num n) = num n
  | 0 => rfl
  | n + 1 => congrArg (app TN Suc) (tsub_num ρ n)

/-- Rocq: `Analysis.SystemTOTerms.tsub_id`. -/
theorem tsub_id : ∀ M, tsub var M = M
  | var _ => rfl
  | app A M N => congrArg₂ (app A) (tsub_id M) (tsub_id N)
  | Kc _ _ => rfl
  | Sc _ _ _ => rfl
  | Zc => rfl
  | Suc => rfl
  | Rc _ => rfl
  | Pc _ _ => rfl
  | P1c _ _ => rfl
  | P2c _ _ => rfl
  | ZOc => rfl
  | Supc => rfl
  | ROc _ => rfl
  | RFc _ => rfl

/-- Rocq: `Analysis.SystemTOTerms.prepend`. -/
def prepend {X : Type} : List X → (Nat → X) → Nat → X
  | [], f, i => f i
  | a :: _, _, 0 => a
  | _ :: l, f, i + 1 => prepend l f i

/-- Rocq: `Analysis.SystemTOTerms.prepend_lt`. -/
theorem prepend_lt {X : Type} : ∀ (l : List X) (f : Nat → X) (i : Nat) (d : X),
    i < l.length → prepend l f i = nthD l i d
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _, _ => rfl
  | _ :: l, f, i + 1, d, h => prepend_lt l f i d (Nat.lt_of_succ_lt_succ h)

/-- Rocq: `Analysis.SystemTOTerms.prepend_ge`. -/
theorem prepend_ge {X : Type} : ∀ (l : List X) (f : Nat → X) (j : Nat), prepend l f (l.length + j) = f j
  | [], _, j => congrArg _ (Nat.zero_add j)
  | _ :: l, f, j => by
    show prepend (_ :: l) f (l.length + 1 + j) = f j
    rw [Nat.add_right_comm]
    exact prepend_ge l f j

/-- Rocq: `Analysis.SystemTOTerms.prepend_ge'`. -/
theorem prepend_ge' {X : Type} (l : List X) (f : Nat → X) (i : Nat) (h : l.length ≤ i) :
    prepend l f i = f (i - l.length) := by
  have e : l.length + (i - l.length) = i := by
    rw [Nat.add_comm]; exact Nat.sub_add_cancel h
  have := prepend_ge l f (i - l.length)
  rw [e] at this
  exact this

/-- Rocq: `Analysis.SystemTOTerms.prepend_app`. -/
theorem prepend_app {X : Type} : ∀ (l1 l2 : List X) (f : Nat → X) (i : Nat),
    prepend (l1 ++ l2) f i = prepend l1 (prepend l2 f) i
  | [], _, _, _ => rfl
  | _ :: _, _, _, 0 => rfl
  | _ :: l1, l2, f, i + 1 => prepend_app l1 l2 f i

/-- Typing with a context that assigns a type to every variable.
Rocq: `Analysis.SystemTOTerms.wt`. -/
inductive Wt (Γ : Nat → Ty) : Term → Ty → Prop where
  | var (i : Nat) : Wt Γ (var i) (Γ i)
  | K (A B : Ty) : Wt Γ (Kc A B) (TAr A (TAr B A))
  | S (A B C : Ty) : Wt Γ (Sc A B C) (TAr (TAr A (TAr B C)) (TAr (TAr A B) (TAr A C)))
  | Z : Wt Γ Zc TN
  | Suc : Wt Γ Suc (TAr TN TN)
  | R (C : Ty) : Wt Γ (Rc C) (TAr TN (TAr C (TAr (TAr TN (TAr C C)) C)))
  | P (A B : Ty) : Wt Γ (Pc A B) (TAr A (TAr B (TPr A B)))
  | P1 (A B : Ty) : Wt Γ (P1c A B) (TAr (TPr A B) A)
  | P2 (A B : Ty) : Wt Γ (P2c A B) (TAr (TPr A B) B)
  | ZO : Wt Γ ZOc TO
  | Sup : Wt Γ Supc (TAr (TAr TN TO) TO)
  | RO (C : Ty) : Wt Γ (ROc C) (ROty C)
  | RF (C : Ty) : Wt Γ (RFc C) (RFty C)
  | app (A B : Ty) (M N : Term) : Wt Γ M (TAr A B) → Wt Γ N A → Wt Γ (app A M N) B

/-- Rocq: `Analysis.SystemTOTerms.wt_var'`. -/
theorem wt_var' {Γ : Nat → Ty} {i : Nat} {A : Ty} (h : Γ i = A) : Wt Γ (var i) A := h ▸ .var i

/-- Rocq: `Analysis.SystemTOTerms.wt_tsub`. -/
theorem wt_tsub {Γ Δ : Nat → Ty} {ρ : Nat → Term} {M : Term} {A : Ty} (h : Wt Γ M A)
    (hρ : ∀ i, Wt Δ (ρ i) (Γ i)) : Wt Δ (tsub ρ M) A := by
  induction h with
  | var i => exact hρ i
  | K => exact .K _ _
  | S => exact .S _ _ _
  | Z => exact .Z
  | Suc => exact .Suc
  | R => exact .R _
  | P => exact .P _ _
  | P1 => exact .P1 _ _
  | P2 => exact .P2 _ _
  | ZO => exact .ZO
  | Sup => exact .Sup
  | RO => exact (.RO _)
  | RF => exact (.RF _)
  | app _ _ _ _ _ _ ih1 ih2 => exact .app _ _ _ _ ih1 ih2

/-- Rocq: `Analysis.SystemTOTerms.wt_typing`. -/
theorem wt_typing {Γ : Nat → Ty} {ρ : Nat → Term} {M : Term} {A : Ty} (h : Wt Γ M A)
    (hρ : ∀ i, Typing [] (ρ i) (Γ i)) : Typing [] (tsub ρ M) A := by
  induction h with
  | var i => exact hρ i
  | K => exact .K _ _
  | S => exact .S _ _ _
  | Z => exact .Z
  | Suc => exact .Suc
  | R => exact .R _
  | P => exact .P _ _
  | P1 => exact .P1 _ _
  | P2 => exact .P2 _ _
  | ZO => exact .ZO
  | Sup => exact .Sup
  | RO => exact (.RO _)
  | RF => exact (.RF _)
  | app _ _ _ _ _ _ ih1 ih2 => exact .app _ _ _ _ ih1 ih2

/-- Rocq: `Analysis.SystemTOTerms.typing_wt`. -/
theorem typing_wt {M : Term} {A : Ty} (h : Typing [] M A) (Γ : Nat → Ty) : Wt Γ M A := by
  induction h with
  | var x _ hx => cases x <;> cases hx
  | K => exact .K _ _
  | S => exact .S _ _ _
  | Z => exact .Z
  | Suc => exact .Suc
  | R => exact .R _
  | P => exact .P _ _
  | P1 => exact .P1 _ _
  | P2 => exact .P2 _ _
  | ZO => exact .ZO
  | Sup => exact .Sup
  | RO => exact (.RO _)
  | RF => exact (.RF _)
  | app _ _ _ _ _ _ ih1 ih2 => exact .app _ _ _ _ ih1 ih2

/-- Rocq: `Analysis.SystemTOTerms.typing_closed`. -/
theorem typing_closed {M : Term} {A : Ty} (h : Typing [] M A) (ρ : Nat → Term) : tsub ρ M = M := by
  induction h with
  | var x _ hx => cases x <;> cases hx
  | app _ _ _ _ _ _ ih1 ih2 => exact congrArg₂ (app _) ih1 ih2
  | _ => rfl

/-- Rocq: `Analysis.SystemTOTerms.prepend_typing`. -/
theorem prepend_typing {xs : List Term} {Ts : List Ty} {ns : Nat → Term} {f : Nat → Ty}
    (h : Forall2 (fun x T => Typing [] x T) xs Ts) (hn : ∀ j, Typing [] (ns j) (f j)) :
    ∀ i, Typing [] (prepend xs ns i) (prepend Ts f i) := by
  induction h with
  | nil => exact hn
  | cons hx _ ih =>
    intro i
    cases i with
    | zero => exact hx
    | succ i => exact ih i

/-! ## Bracket abstraction -/

/-- Rocq: `Analysis.SystemTOTerms.infer`. -/
def infer (Γ : Nat → Ty) : Term → Option Ty
  | var i => some (Γ i)
  | Kc A B => some (TAr A (TAr B A))
  | Sc A B C => some (TAr (TAr A (TAr B C)) (TAr (TAr A B) (TAr A C)))
  | Zc => some TN
  | Suc => some (TAr TN TN)
  | Rc C => some (TAr TN (TAr C (TAr (TAr TN (TAr C C)) C)))
  | Pc A B => some (TAr A (TAr B (TPr A B)))
  | P1c A B => some (TAr (TPr A B) A)
  | P2c A B => some (TAr (TPr A B) B)
  | ZOc => some TO
  | Supc => some (TAr (TAr TN TO) TO)
  | ROc C => some (ROty C)
  | RFc C => some (RFty C)
  | app _ M _ =>
    match infer Γ M with
    | some (TAr _ B) => some B
    | some TN => none
    | some (TPr _ _) => none
    | some TO => none
    | none => none

/-- Rocq: `Analysis.SystemTOTerms.infer_wt`. -/
theorem infer_wt {Γ : Nat → Ty} {M : Term} {A : Ty} (h : Wt Γ M A) : infer Γ M = some A := by
  induction h with
  | app _ _ M _ _ _ ih _ =>
    show (match infer Γ M with
      | some (TAr _ B) => some B
      | some TN => none
      | some (TPr _ _) => none
      | some TO => none
      | none => none) = _
    rw [ih]
  | _ => rfl

/-- Rocq: `Analysis.SystemTOTerms.tyof`. -/
def tyof (Γ : Nat → Ty) (M : Term) : Ty :=
  match infer Γ M with
  | some A => A
  | none => TN

/-- `Kt T A M = λ_:A. M`. Rocq: `Analysis.SystemTOTerms.Kt`. -/
def Kt (T A : Ty) (M : Term) : Term := app T (Kc T A) M

/-- The identity. Rocq: `Analysis.SystemTOTerms.It`. -/
def It (A : Ty) : Term :=
  app (TAr A (TAr A A)) (app (TAr A (TAr (TAr A A) A)) (Sc A (TAr A A) A) (Kc A (TAr A A))) (Kc A A)

/-- Rocq: `Analysis.SystemTOTerms.rem`. -/
def rem (j : Nat) (Γ : Nat → Ty) : Nat → Ty := fun i => if i < j then Γ i else Γ (i + 1)

/-- Rocq: `Analysis.SystemTOTerms.ins`. -/
def ins {X : Type} (j : Nat) (a : X) (f : Nat → X) : Nat → X :=
  fun i => if i < j then f i else if i = j then a else f (Nat.pred i)

/-- `lamAt Γ j M` abstracts the variable `j` of `M`. Rocq: `Analysis.SystemTOTerms.lam_at`. -/
def lamAt (Γ : Nat → Ty) (j : Nat) : Term → Term
  | var i => if i = j then It (Γ j) else Kt (Γ i) (Γ j) (var (if i < j then i else Nat.pred i))
  | app B P Q =>
    app (TAr (Γ j) B) (app (TAr (Γ j) (TAr B (tyof Γ (app B P Q)))) (Sc (Γ j) B (tyof Γ (app B P Q)))
      (lamAt Γ j P)) (lamAt Γ j Q)
  | Kc A B => Kt (tyof Γ (Kc A B)) (Γ j) (Kc A B)
  | Sc A B C => Kt (tyof Γ (Sc A B C)) (Γ j) (Sc A B C)
  | Zc => Kt (tyof Γ Zc) (Γ j) Zc
  | Suc => Kt (tyof Γ Suc) (Γ j) Suc
  | Rc C => Kt (tyof Γ (Rc C)) (Γ j) (Rc C)
  | Pc A B => Kt (tyof Γ (Pc A B)) (Γ j) (Pc A B)
  | P1c A B => Kt (tyof Γ (P1c A B)) (Γ j) (P1c A B)
  | P2c A B => Kt (tyof Γ (P2c A B)) (Γ j) (P2c A B)
  | ZOc => Kt (tyof Γ ZOc) (Γ j) ZOc
  | Supc => Kt (tyof Γ Supc) (Γ j) Supc
  | ROc C => Kt (tyof Γ (ROc C)) (Γ j) (ROc C)
  | RFc C => Kt (tyof Γ (RFc C)) (Γ j) (RFc C)

/-- Rocq: `Analysis.SystemTOTerms.wt_It`. -/
theorem wt_It (Γ : Nat → Ty) (A : Ty) : Wt Γ (It A) (TAr A A) :=
  .app _ _ _ _ (.app _ _ _ _ (.S _ _ _) (.K _ _)) (.K _ _)

/-- Rocq: `Analysis.SystemTOTerms.wt_Kt`. -/
theorem wt_Kt {Γ : Nat → Ty} {T : Ty} (A : Ty) {M : Term} (h : Wt Γ M T) : Wt Γ (Kt T A M) (TAr A T) :=
  .app _ _ _ _ (.K _ _) h

/-- Rocq: `Analysis.SystemTOTerms.wt_lam_at`. -/
theorem wt_lam_at {Γ : Nat → Ty} (j : Nat) {M : Term} {T : Ty} (h : Wt Γ M T) :
    Wt (rem j Γ) (lamAt Γ j M) (TAr (Γ j) T) := by
  induction h with
  | var i =>
    show Wt _ (if i = j then It (Γ j) else Kt (Γ i) (Γ j) (var (if i < j then i else Nat.pred i))) _
    by_cases hij : i = j
    · rw [ite_eq_left hij]; subst hij; exact wt_It _ _
    · rw [ite_eq_right hij]
      refine wt_Kt _ (wt_var' ?_)
      by_cases hlt : i < j
      · rw [ite_eq_left hlt]; exact ite_eq_left hlt
      · rw [ite_eq_right hlt]
        cases i with
        | zero => exact absurd (Nat.lt_of_le_of_ne (Nat.zero_le j) hij) hlt
        | succ i =>
          exact ite_eq_right (fun h => hlt (Nat.lt_of_le_of_ne (Nat.succ_le_of_lt h) hij))
  | K A B => exact wt_Kt _ (.K _ _)
  | S A B C => exact wt_Kt _ (.S _ _ _)
  | Z => exact wt_Kt _ .Z
  | Suc => exact wt_Kt _ .Suc
  | R C => exact wt_Kt _ (.R _)
  | P A B => exact wt_Kt _ (.P _ _)
  | P1 A B => exact wt_Kt _ (.P1 _ _)
  | P2 A B => exact wt_Kt _ (.P2 _ _)
  | ZO => exact wt_Kt _ .ZO
  | Sup => exact wt_Kt _ .Sup
  | RO C => exact wt_Kt _ (.RO _)
  | RF C => exact wt_Kt _ (.RF _)
  | app A B M N hM hN ihM ihN =>
    have e : tyof Γ (app A M N) = B := by
      unfold tyof; rw [infer_wt (.app _ _ _ _ hM hN)]
    show Wt _ (app (TAr (Γ j) A) (app (TAr (Γ j) (TAr A (tyof Γ (app A M N))))
      (Sc (Γ j) A (tyof Γ (app A M N))) (lamAt Γ j M)) (lamAt Γ j N)) _
    rw [e]
    exact .app _ _ _ _ (.app _ _ _ _ (.S _ _ _) ihM) ihN

/-- Rocq: `Analysis.SystemTOTerms.star_It`. -/
theorem star_It (X A : Ty) (N : Term) : Star (app X (It A) N) N :=
  .step _ _ _ (.S _ _ _ _ _ _ _ _ _) (.step _ _ _ (.K _ _ _ _ _ _) (.refl _))

/-- Rocq: `Analysis.SystemTOTerms.star_lam_at`. -/
theorem star_lam_at (Γ : Nat → Ty) (j : Nat) : ∀ (M : Term) (ρ : Nat → Term) (X : Ty) (N : Term),
    Star (app X (tsub ρ (lamAt Γ j M)) N) (tsub (ins j N ρ) M)
  | var i, ρ, X, N => by
    by_cases hij : i = j
    · subst hij
      show Star (app X (tsub ρ (if i = i then It (Γ i) else _)) N) (if i < i then ρ i else if i = i then N else _)
      rw [ite_eq_left rfl, ite_eq_right (Nat.lt_irrefl i), ite_eq_left rfl]
      exact star_It _ _ _
    · show Star (app X (tsub ρ (if i = j then It (Γ j) else Kt (Γ i) (Γ j)
          (var (if i < j then i else Nat.pred i)))) N)
        (if i < j then ρ i else if i = j then N else ρ (Nat.pred i))
      rw [ite_eq_right hij, ite_eq_right hij]
      refine .step _ _ _ (.K _ _ _ _ _ _) ?_
      by_cases hlt : i < j
      · rw [ite_eq_left hlt, ite_eq_left hlt]; exact .refl _
      · rw [ite_eq_right hlt, ite_eq_right hlt]; exact .refl _
  | app B P Q, ρ, X, N =>
    .step _ _ _ (.S _ _ _ _ _ _ _ _ _) (star_app _ (star_lam_at Γ j P ρ _ N) (star_lam_at Γ j Q ρ _ N))
  | Kc _ _, _, _, _ => star_one (.K _ _ _ _ _ _)
  | Sc _ _ _, _, _, _ => star_one (.K _ _ _ _ _ _)
  | Zc, _, _, _ => star_one (.K _ _ _ _ _ _)
  | Suc, _, _, _ => star_one (.K _ _ _ _ _ _)
  | Rc _, _, _, _ => star_one (.K _ _ _ _ _ _)
  | Pc _ _, _, _, _ => star_one (.K _ _ _ _ _ _)
  | P1c _ _, _, _, _ => star_one (.K _ _ _ _ _ _)
  | P2c _ _, _, _, _ => star_one (.K _ _ _ _ _ _)
  | ZOc, _, _, _ => star_one (.K _ _ _ _ _ _)
  | Supc, _, _, _ => star_one (.K _ _ _ _ _ _)
  | ROc _, _, _, _ => star_one (.K _ _ _ _ _ _)
  | RFc _, _, _, _ => star_one (.K _ _ _ _ _ _)

/-- Rocq: `Analysis.SystemTOTerms.star_tsub`. -/
theorem star_tsub {ρ ρ' : Nat → Term} (h : ∀ i, Star (ρ i) (ρ' i)) : ∀ M, Star (tsub ρ M) (tsub ρ' M)
  | var i => h i
  | app _ M N => star_app _ (star_tsub h M) (star_tsub h N)
  | Kc _ _ => .refl _
  | Sc _ _ _ => .refl _
  | Zc => .refl _
  | Suc => .refl _
  | Rc _ => .refl _
  | Pc _ _ => .refl _
  | P1c _ _ => .refl _
  | P2c _ _ => .refl _
  | ZOc => .refl _
  | Supc => .refl _
  | ROc _ => .refl _
  | RFc _ => .refl _

/-! ## Evaluation

A closed term of type `N` is read as true when it reduces to `0`. -/

/-- Rocq: `Analysis.SystemTOTerms.holds`. -/
def Holds (M : Term) : Prop := Star M (num 0)

/-- Rocq: `Analysis.SystemTOTerms.num_inj`. -/
theorem num_inj {n m : Nat} (h : num n = num m) : n = m := num_inj' h

/-- Rocq: `Analysis.SystemTOTerms.star_from_num`. -/
theorem star_from_num {n : Nat} {N : Term} (h : Star (num n) N) : N = num n :=
  star_normal (fun _ hs => num_normal n _ hs) h

/-- Rocq: `Analysis.SystemTOTerms.star_num_unique`. -/
theorem star_num_unique {M : Term} {n m : Nat} (h1 : Star M (num n)) (h2 : Star M (num m)) : n = m := by
  obtain ⟨P, hP1, hP2⟩ := confluence h1 h2
  exact num_inj ((star_from_num hP1).symm.trans (star_from_num hP2))

/-- Rocq: `Analysis.SystemTOTerms.evals_star`. -/
theorem evals_star {M M' : Term} {n : Nat} (h : Star M M') : Star M (num n) ↔ Star M' (num n) :=
  ⟨fun hn => by
    obtain ⟨P, hP1, hP2⟩ := confluence h hn
    rw [star_from_num hP2] at hP1
    exact hP1,
   fun hn => star_trans h hn⟩

/-- Rocq: `Analysis.SystemTOTerms.holds_star`. -/
theorem holds_star {M M' : Term} (h : Star M M') : Holds M ↔ Holds M' := evals_star h

/-- Rocq: `Analysis.SystemTOTerms.T_eval`. -/
theorem T_eval {M : Term} (h : Typing [] M TN) : ∃ n, Star M (num n) :=
  let ⟨n, hn, _⟩ := T_value h
  ⟨n, hn⟩

/-- Rocq: `Analysis.SystemTOTerms.holds_dec`. -/
theorem holds_dec {M : Term} (h : Typing [] M TN) : Holds M ∨ ∃ m, Star M (num (m + 1)) :=
  match T_eval h with
  | ⟨0, h0⟩ => .inl h0
  | ⟨m + 1, hm⟩ => .inr ⟨m, hm⟩

/-- Rocq: `Analysis.SystemTOTerms.not_holds`. -/
theorem not_holds {M : Term} {m : Nat} (h : Star M (num (m + 1))) : ¬ Holds M := fun h' =>
  Nat.noConfusion (star_num_unique h h')

/-! ## Pairs, definition by cases and arithmetic -/

/-- Rocq: `Analysis.SystemTOTerms.tpair`. -/
def tpair (A B : Ty) (a b : Term) : Term := app B (app A (Pc A B) a) b
/-- Rocq: `Analysis.SystemTOTerms.pi1`. -/
def pi1 (A B : Ty) (M : Term) : Term := app (TPr A B) (P1c A B) M
/-- Rocq: `Analysis.SystemTOTerms.pi2`. -/
def pi2 (A B : Ty) (M : Term) : Term := app (TPr A B) (P2c A B) M

/-- Rocq: `Analysis.SystemTOTerms.star_pi1`. -/
theorem star_pi1 (A B C D : Ty) (a b : Term) : Star (pi1 A B (tpair C D a b)) a :=
  star_one (.P1 _ _ _ _ _ _ _ _ _)

/-- Rocq: `Analysis.SystemTOTerms.star_pi2`. -/
theorem star_pi2 (A B C D : Ty) (a b : Term) : Star (pi2 A B (tpair C D a b)) b :=
  star_one (.P2 _ _ _ _ _ _ _ _ _)

/-- Rocq: `Analysis.SystemTOTerms.star_pi1'`. -/
theorem star_pi1' (A B : Ty) {M a b : Term} {C D : Ty} (h : Star M (tpair C D a b)) :
    Star (pi1 A B M) a :=
  star_trans (star_app_r _ _ h) (star_pi1 _ _ _ _ _ _)

/-- Rocq: `Analysis.SystemTOTerms.star_pi2'`. -/
theorem star_pi2' (A B : Ty) {M a b : Term} {C D : Ty} (h : Star M (tpair C D a b)) :
    Star (pi2 A B M) b :=
  star_trans (star_app_r _ _ h) (star_pi2 _ _ _ _ _ _)

/-- Rocq: `Analysis.SystemTOTerms.wt_tpair`. -/
theorem wt_tpair {Γ : Nat → Ty} {A B : Ty} {a b : Term} (ha : Wt Γ a A) (hb : Wt Γ b B) :
    Wt Γ (tpair A B a b) (TPr A B) :=
  .app _ _ _ _ (.app _ _ _ _ (.P _ _) ha) hb

/-- Rocq: `Analysis.SystemTOTerms.wt_pi1`. -/
theorem wt_pi1 {Γ : Nat → Ty} {A B : Ty} {M : Term} (h : Wt Γ M (TPr A B)) : Wt Γ (pi1 A B M) A :=
  .app _ _ _ _ (.P1 _ _) h

/-- Rocq: `Analysis.SystemTOTerms.wt_pi2`. -/
theorem wt_pi2 {Γ : Nat → Ty} {A B : Ty} {M : Term} (h : Wt Γ M (TPr A B)) : Wt Γ (pi2 A B M) B :=
  .app _ _ _ _ (.P2 _ _) h

/-- `cond σ z a b` is `a` if `z = 0`, and `b` otherwise. Rocq: `Analysis.SystemTOTerms.cond`. -/
def cond (σ : Ty) (z a b : Term) : Term :=
  app (TAr TN (TAr σ σ)) (app σ (app TN (Rc σ) z) a) (Kt (TAr σ σ) TN (Kt σ σ b))

/-- Rocq: `Analysis.SystemTOTerms.wt_cond`. -/
theorem wt_cond {Γ : Nat → Ty} {σ : Ty} {z a b : Term} (hz : Wt Γ z TN) (ha : Wt Γ a σ) (hb : Wt Γ b σ) :
    Wt Γ (cond σ z a b) σ :=
  .app _ _ _ _ (.app _ _ _ _ (.app _ _ _ _ (.R _) hz) ha) (wt_Kt _ (wt_Kt _ hb))

/-- Rocq: `Analysis.SystemTOTerms.cond_0`. -/
theorem cond_0 (σ : Ty) {z : Term} (a b : Term) (h : Star z (num 0)) : Star (cond σ z a b) a :=
  star_trans (star_app_l _ _ (star_app_l _ _ (star_app_r _ _ h))) (star_one (.R0 _ _ _ _ _ _ _ rfl))

/-- Rocq: `Analysis.SystemTOTerms.cond_S`. -/
theorem cond_S (σ : Ty) {z : Term} (a b : Term) {m : Nat} (h : Star z (num (m + 1))) :
    Star (cond σ z a b) b :=
  star_trans (star_app_l _ _ (star_app_l _ _ (star_app_r _ _ h)))
    (.step _ _ _ (.RS _ _ _ _ _ _ _ _ (isNum_num (m + 1)))
      (.step _ _ _ (.l _ _ _ _ (.K _ _ _ _ _ _)) (.step _ _ _ (.K _ _ _ _ _ _) (.refl _))))

/-- Rocq: `Analysis.SystemTOTerms.recN`. -/
def recN (y x g : Term) : Term := app (TAr TN (TAr TN TN)) (app TN (app TN (Rc TN) y) x) g

/-- Rocq: `Analysis.SystemTOTerms.wt_recN`. -/
theorem wt_recN {Γ : Nat → Ty} {y x g : Term} (hy : Wt Γ y TN) (hx : Wt Γ x TN)
    (hg : Wt Γ g (TAr TN (TAr TN TN))) : Wt Γ (recN y x g) TN :=
  .app _ _ _ _ (.app _ _ _ _ (.app _ _ _ _ (.R _) hy) hx) hg

/-- Rocq: `Analysis.SystemTOTerms.recN_star`. -/
theorem recN_star {y y' x x' : Term} (g : Term) (hy : Star y y') (hx : Star x x') :
    Star (recN y x g) (recN y' x' g) :=
  star_app_l _ _ (star_app _ (star_app_r _ _ hy) hx)

/-- Rocq: `Analysis.SystemTOTerms.recN_0`. -/
theorem recN_0 (x g : Term) : Star (recN (num 0) x g) x := star_one (.R0 _ _ _ _ _ _ _ rfl)

/-- Rocq: `Analysis.SystemTOTerms.recN_S`. -/
theorem recN_S (n : Nat) (x f : Term) :
    Star (recN (num (n + 1)) x (Kt (TAr TN TN) TN f)) (app TN f (recN (num n) x (Kt (TAr TN TN) TN f))) :=
  .step _ _ _ (.RS _ _ _ _ _ _ _ _ (isNum_num (n + 1))) (.step _ _ _ (.l _ _ _ _ (.K _ _ _ _ _ _)) (.refl _))

/-- Rocq: `Analysis.SystemTOTerms.addT`. -/
def addT (x y : Term) : Term := recN y x (Kt (TAr TN TN) TN Suc)

/-- Rocq: `Analysis.SystemTOTerms.TN0`. -/
def TN0 : Nat → Ty := fun _ => TN

/-- `ADDR x w = w + x`. Rocq: `Analysis.SystemTOTerms.ADDR`. -/
def ADDR : Term := lamAt TN0 0 (lamAt TN0 0 (addT (var 0) (var 1)))
/-- Rocq: `Analysis.SystemTOTerms.predT`. -/
def predT (n : Term) : Term := recN n Zc (Kc TN TN)
/-- `PREDF n = n - 1`. Rocq: `Analysis.SystemTOTerms.PREDF`. -/
def PREDF : Term := lamAt TN0 0 (predT (var 0))

/-- Rocq: `Analysis.SystemTOTerms.mulT`. -/
def mulT (x y : Term) : Term := recN y Zc (Kt (TAr TN TN) TN (app TN ADDR x))
/-- Rocq: `Analysis.SystemTOTerms.subT`. -/
def subT (x y : Term) : Term := recN y x (Kt (TAr TN TN) TN PREDF)
/-- Rocq: `Analysis.SystemTOTerms.eqT`. -/
def eqT (x y : Term) : Term := addT (subT x y) (subT y x)

/-- Rocq: `Analysis.SystemTOTerms.wt_addT`. -/
theorem wt_addT {Γ : Nat → Ty} {x y : Term} (hx : Wt Γ x TN) (hy : Wt Γ y TN) : Wt Γ (addT x y) TN :=
  wt_recN hy hx (wt_Kt _ .Suc)

/-- Rocq: `Analysis.SystemTOTerms.wt_ext`. -/
theorem wt_ext {Γ Δ : Nat → Ty} (E : ∀ i, Γ i = Δ i) {M : Term} {A : Ty} (h : Wt Γ M A) : Wt Δ M A := by
  induction h with
  | var i => exact wt_var' (E i).symm
  | K => exact .K _ _
  | S => exact .S _ _ _
  | Z => exact .Z
  | Suc => exact .Suc
  | R => exact .R _
  | P => exact .P _ _
  | P1 => exact .P1 _ _
  | P2 => exact .P2 _ _
  | ZO => exact .ZO
  | Sup => exact .Sup
  | RO => exact (.RO _)
  | RF => exact (.RF _)
  | app _ _ _ _ _ _ ih1 ih2 => exact .app _ _ _ _ ih1 ih2

/-- Closed terms typed in `TN0` are typed everywhere. Rocq: `Analysis.SystemTOTerms.wt_TN0_closed`. -/
theorem wt_TN0_closed (Γ : Nat → Ty) {M : Term} {A : Ty} (h : Wt TN0 M A)
    (hc : ∀ ρ, tsub ρ M = M) : Wt Γ M A := by
  rw [← hc (fun _ => Zc)]
  exact typing_wt (wt_typing h (fun _ => .Z)) Γ

/-- Rocq: `Analysis.SystemTOTerms.wt_ADDR`. -/
theorem wt_ADDR (Γ : Nat → Ty) : Wt Γ ADDR (TAr TN (TAr TN TN)) :=
  have h1 : Wt TN0 (addT (var 0) (var 1)) TN := wt_addT (wt_var' rfl) (wt_var' rfl)
  have h2 : Wt TN0 (lamAt TN0 0 (addT (var 0) (var 1))) (TAr TN TN) :=
    wt_ext (Γ := rem 0 TN0) (fun _ => rfl) (wt_lam_at 0 h1)
  wt_TN0_closed Γ (wt_ext (Γ := rem 0 TN0) (fun _ => rfl) (wt_lam_at 0 h2)) (fun _ => rfl)

/-- Rocq: `Analysis.SystemTOTerms.wt_predT`. -/
theorem wt_predT {Γ : Nat → Ty} {n : Term} (h : Wt Γ n TN) : Wt Γ (predT n) TN :=
  wt_recN h .Z (.K _ _)

/-- Rocq: `Analysis.SystemTOTerms.wt_PREDF`. -/
theorem wt_PREDF (Γ : Nat → Ty) : Wt Γ PREDF (TAr TN TN) :=
  have h1 : Wt TN0 (predT (var 0)) TN := wt_predT (wt_var' rfl)
  wt_TN0_closed Γ (wt_ext (Γ := rem 0 TN0) (fun _ => rfl) (wt_lam_at 0 h1)) (fun _ => rfl)

/-- Rocq: `Analysis.SystemTOTerms.wt_mulT`. -/
theorem wt_mulT {Γ : Nat → Ty} {x y : Term} (hx : Wt Γ x TN) (hy : Wt Γ y TN) : Wt Γ (mulT x y) TN :=
  wt_recN hy .Z (wt_Kt _ (.app _ _ _ _ (wt_ADDR Γ) hx))

/-- Rocq: `Analysis.SystemTOTerms.wt_subT`. -/
theorem wt_subT {Γ : Nat → Ty} {x y : Term} (hx : Wt Γ x TN) (hy : Wt Γ y TN) : Wt Γ (subT x y) TN :=
  wt_recN hy hx (wt_Kt _ (wt_PREDF Γ))

/-- Rocq: `Analysis.SystemTOTerms.wt_eqT`. -/
theorem wt_eqT {Γ : Nat → Ty} {x y : Term} (hx : Wt Γ x TN) (hy : Wt Γ y TN) : Wt Γ (eqT x y) TN :=
  wt_addT (wt_subT hx hy) (wt_subT hy hx)

/-! Their values. -/

/-- Rocq: `Analysis.SystemTOTerms.addT_num`. -/
theorem addT_num (m : Nat) : ∀ k, Star (addT (num m) (num k)) (num (m + k))
  | 0 => recN_0 _ _
  | k + 1 => star_trans (recN_S _ _ _) (star_app_r _ _ (addT_num m k))

/-- Rocq: `Analysis.SystemTOTerms.addT_eval`. -/
theorem addT_eval {x y : Term} {m k : Nat} (hx : Star x (num m)) (hy : Star y (num k)) :
    Star (addT x y) (num (m + k)) :=
  star_trans (recN_star _ hy hx) (addT_num m k)

/-- Rocq: `Analysis.SystemTOTerms.ADDR_eval`. -/
theorem ADDR_eval (X Y : Ty) (x w : Term) : Star (app X (app Y ADDR x) w) (addT w x) := by
  rw [← tsub_id ADDR]
  exact star_trans (star_app_l _ _ (star_lam_at TN0 0 _ var Y x))
    (star_lam_at TN0 0 (addT (var 0) (var 1)) (ins 0 x var) X w)

/-- Rocq: `Analysis.SystemTOTerms.mulT_num`. -/
theorem mulT_num (m : Nat) : ∀ k, Star (mulT (num m) (num k)) (num (m * k))
  | 0 => recN_0 _ _
  | k + 1 => star_trans (recN_S _ _ _) (star_trans (ADDR_eval _ _ _ _)
      (addT_eval (mulT_num m k) (.refl _)))

/-- Rocq: `Analysis.SystemTOTerms.mulT_eval`. -/
theorem mulT_eval {x y : Term} {m k : Nat} (hx : Star x (num m)) (hy : Star y (num k)) :
    Star (mulT x y) (num (m * k)) :=
  star_trans (recN_star _ hy (.refl _))
    (star_trans (star_app_r _ _ (star_app_r _ _ (star_app_r _ _ hx))) (mulT_num m k))

/-- Rocq: `Analysis.SystemTOTerms.predT_num`. -/
theorem predT_num : ∀ n, Star (predT (num n)) (num (Nat.pred n))
  | 0 => recN_0 _ _
  | n + 1 => .step _ _ _ (.RS _ _ _ _ _ _ _ _ (isNum_num (n + 1))) (.step _ _ _ (.K _ _ _ _ _ _) (.refl _))

/-- Rocq: `Analysis.SystemTOTerms.PREDF_eval`. -/
theorem PREDF_eval (X : Ty) {x : Term} {n : Nat} (h : Star x (num n)) :
    Star (app X PREDF x) (num (Nat.pred n)) := by
  rw [← tsub_id PREDF]
  exact star_trans (star_lam_at TN0 0 (predT (var 0)) var X x)
    (star_trans (recN_star _ h (.refl _)) (predT_num n))

/-- Rocq: `Analysis.SystemTOTerms.subT_num`. -/
theorem subT_num (m : Nat) : ∀ k, Star (subT (num m) (num k)) (num (m - k))
  | 0 => recN_0 _ _
  | k + 1 => by
    rw [Nat.sub_succ]
    exact star_trans (recN_S _ _ _) (PREDF_eval _ (subT_num m k))

/-- Rocq: `Analysis.SystemTOTerms.subT_eval`. -/
theorem subT_eval {x y : Term} {m k : Nat} (hx : Star x (num m)) (hy : Star y (num k)) :
    Star (subT x y) (num (m - k)) :=
  star_trans (recN_star _ hy hx) (subT_num m k)

/-- Rocq: `Analysis.SystemTOTerms.eqT_eval`. -/
theorem eqT_eval {x y : Term} {m k : Nat} (hx : Star x (num m)) (hy : Star y (num k)) :
    ∃ d, Star (eqT x y) (num d) ∧ (d = 0 ↔ m = k) :=
  ⟨(m - k) + (k - m), addT_eval (subT_eval hx hy) (subT_eval hy hx),
    fun h =>
      let ⟨h1, h2⟩ := add_eq_zero h
      Nat.le_antisymm (HowardVectors.le_of_sub_eq_zero' h1) (HowardVectors.le_of_sub_eq_zero' h2),
    fun h => by subst h; rw [sub_self']⟩

/-- Rocq: `Analysis.SystemTOTerms.typing_pi1`. -/
theorem typing_pi1 (A B : Ty) {M : Term} (h : Typing [] M (TPr A B)) : Typing [] (pi1 A B M) A :=
  .app _ _ _ _ (.P1 _ _) h

/-- Rocq: `Analysis.SystemTOTerms.typing_pi2`. -/
theorem typing_pi2 (A B : Ty) {M : Term} (h : Typing [] M (TPr A B)) : Typing [] (pi2 A B M) B :=
  .app _ _ _ _ (.P2 _ _) h

/-! ## Reduction is stable under substitution -/

/-- Rocq: `Analysis.SystemTOTerms.is_num_tsub`. -/
theorem is_num_tsub (ρ : Nat → Term) {t : Term} {n : Nat} (h : isNum t = some n) :
    isNum (tsub ρ t) = some n := by
  rw [isNum_spec t n h, tsub_num, isNum_num]

/-- Rocq: `Analysis.SystemTOTerms.step_tsub`. -/
theorem step_tsub (ρ : Nat → Term) {M M' : Term} (h : Step M M') : Step (tsub ρ M) (tsub ρ M') := by
  induction h with
  | K => exact .K _ _ _ _ _ _
  | S => exact .S _ _ _ _ _ _ _ _ _
  | R0 _ _ _ _ _ _ _ ht => exact .R0 _ _ _ _ _ _ _ (is_num_tsub ρ ht)
  | RS C X Y W t n a b ht =>
    show Step (app W (app Y (app X (Rc C) (tsub ρ t)) (tsub ρ a)) (tsub ρ b))
      (app C (app TN (tsub ρ b) (tsub ρ (num n)))
        (app (TAr TN (TAr C C)) (app C (app TN (Rc C) (tsub ρ (num n))) (tsub ρ a)) (tsub ρ b)))
    rw [tsub_num]
    exact .RS _ _ _ _ _ _ _ _ (is_num_tsub ρ ht)
  | RO0 => exact .RO0 _ _ _ _ _ _
  | ROS => exact .ROS _ _ _ _ _ _ _ _
  | RF _ _ _ _ _ _ _ _ _ _ hm => exact .RF _ _ _ _ _ _ _ _ _ _ (is_num_tsub ρ hm)
  | P1 => exact .P1 _ _ _ _ _ _ _ _ _
  | P2 => exact .P2 _ _ _ _ _ _ _ _ _
  | l _ _ _ _ _ ih => exact .l _ _ _ _ ih
  | r _ _ _ _ _ ih => exact .r _ _ _ _ ih

/-- Rocq: `Analysis.SystemTOTerms.star_tsub'`. -/
theorem star_tsub' (ρ : Nat → Term) {M M' : Term} (h : Star M M') : Star (tsub ρ M) (tsub ρ M') := by
  induction h with
  | refl => exact .refl _
  | step _ _ _ hs _ ih => exact .step _ _ _ (step_tsub ρ hs) ih

/-! ## Open reduction

The recursors of T_O fire only on numerals. For equations with free
variables, `OStep` also fires `R` on a successor `Suc t` and `Rf` on any
argument. On closed terms such a step has a common reduct with ordinary
reduction, since the argument evaluates to a numeral (`ostep_join`). -/

/-- Rocq: `Analysis.SystemTOTerms.ostep`. -/
inductive OStep : Term → Term → Prop where
  | step (M M' : Term) : Step M M' → OStep M M'
  | RS (C X Y W : Ty) (t a b : Term) :
      OStep (app W (app Y (app X (Rc C) (app TN Suc t)) a) b)
        (app C (app TN b t) (app (TAr TN (TAr C C)) (app C (app TN (Rc C) t) a) b))
  | RF (C X Y W : Ty) (f a b n : Term) :
      OStep (app TN (app W (app Y (app X (RFc C) f) a) b) n) (roapp C (app TN f n) a b)
  | l (A : Ty) (M M' N : Term) : OStep M M' → OStep (app A M N) (app A M' N)
  | r (A : Ty) (M N N' : Term) : OStep N N' → OStep (app A M N) (app A M N')

/-- Rocq: `Analysis.SystemTOTerms.ostep_tsub`. -/
theorem ostep_tsub (ρ : Nat → Term) {M M' : Term} (h : OStep M M') : OStep (tsub ρ M) (tsub ρ M') := by
  induction h with
  | step _ _ h => exact .step _ _ (step_tsub ρ h)
  | RS => exact .RS _ _ _ _ _ _ _
  | RF => exact .RF _ _ _ _ _ _ _ _
  | l _ _ _ _ _ ih => exact .l _ _ _ _ ih
  | r _ _ _ _ _ ih => exact .r _ _ _ _ ih

/-- Rocq: `Analysis.SystemTOTerms.ostep_join`. -/
theorem ostep_join {M M' : Term} {A : Ty} (h : OStep M M') (HT : Typing [] M A) :
    ∃ N, Star M N ∧ Star M' N := by
  induction h generalizing A with
  | step M M' h => exact ⟨M', star_one h, .refl _⟩
  | RS C X Y W t a b =>
    obtain ⟨HT1, _⟩ := typing_app HT
    obtain ⟨HT2, _⟩ := typing_app HT1
    obtain ⟨_, Ht⟩ := typing_app HT2
    obtain ⟨_, Ht⟩ := typing_app Ht
    obtain ⟨k, Hk⟩ := T_eval Ht
    refine ⟨app C (app TN b (num k)) (app (TAr TN (TAr C C)) (app C (app TN (Rc C) (num k)) a) b), ?_, ?_⟩
    · exact star_trans (star_app_l _ _ (star_app_l _ _ (star_app_r _ _ (star_app_r _ _ Hk))))
        (star_one (.RS C X Y W (num (k + 1)) k a b (isNum_num (k + 1))))
    · exact star_app _ (star_app_r _ _ Hk) (star_app_l _ _ (star_app_l _ _ (star_app_r _ _ Hk)))
  | RF C X Y W f a b n =>
    obtain ⟨_, Hn⟩ := typing_app HT
    obtain ⟨k, Hk⟩ := T_eval Hn
    refine ⟨roapp C (app TN f (num k)) a b, ?_, ?_⟩
    · exact star_trans (star_app_r _ _ Hk) (star_one (.RF _ _ _ _ _ _ _ _ _ k (isNum_num k)))
    · exact star_app_l _ _ (star_app_l _ _ (star_app_r _ _ (star_app_r _ _ Hk)))
  | l A0 M M' N _ ih =>
    obtain ⟨HM, _⟩ := typing_app HT
    obtain ⟨P, H1, H2⟩ := ih HM
    exact ⟨app A0 P N, star_app_l _ _ H1, star_app_l _ _ H2⟩
  | r A0 M N N' _ ih =>
    obtain ⟨_, HN⟩ := typing_app HT
    obtain ⟨P, H1, H2⟩ := ih HN
    exact ⟨app A0 M P, star_app_r _ _ H1, star_app_r _ _ H2⟩

/-- An open step preserves the value of a closed term of type `N`.
Rocq: `Analysis.SystemTOTerms.ostep_value`. -/
theorem ostep_value {M M' : Term} {k : Nat} (H : OStep M M') (HT : Typing [] M TN)
    (Hk : Star M' (num k)) : Star M (num k) := by
  obtain ⟨P, H1, H2⟩ := ostep_join H HT
  obtain ⟨Q, HQ1, HQ2⟩ := confluence H2 Hk
  rw [star_from_num HQ2] at HQ1
  exact star_trans H1 HQ1

/-- Rocq: `Analysis.SystemTOTerms.ostep_SR`. -/
theorem ostep_SR {Γ : List Ty} {M M' : Term} {A : Ty} (H : OStep M M') (HT : Typing Γ M A) :
    Typing Γ M' A := by
  induction H generalizing A with
  | step _ _ h => exact subject_reduction h HT
  | RS C X Y W t a b =>
    obtain ⟨H1, Hb⟩ := typing_app HT
    obtain ⟨H1, Ha⟩ := typing_app H1
    obtain ⟨H1, Ht⟩ := typing_app H1
    cases H1
    obtain ⟨_, Ht⟩ := typing_app Ht
    exact .app _ _ _ _ (.app _ _ _ _ Hb Ht) (.app _ _ _ _ (.app _ _ _ _ (.app _ _ _ _ (.R _) Ht) Ha) Hb)
  | RF C X Y W f a b n =>
    obtain ⟨H1, Hn⟩ := typing_app HT
    obtain ⟨H1, Hb⟩ := typing_app H1
    obtain ⟨H1, Ha⟩ := typing_app H1
    obtain ⟨H1, Hf⟩ := typing_app H1
    cases H1
    exact typing_roapp (.app _ _ _ _ Hf Hn) Ha Hb
  | l _ _ _ _ _ ih =>
    obtain ⟨HM, HN⟩ := typing_app HT
    exact .app _ _ _ _ (ih HM) HN
  | r _ _ _ _ _ ih =>
    obtain ⟨HM, HN⟩ := typing_app HT
    exact .app _ _ _ _ HM (ih HN)

/-- Chains of open steps. Rocq: `Analysis.SystemTOTerms.ostar`. -/
inductive OStar : Term → Term → Prop where
  | refl (M : Term) : OStar M M
  | step (M N P : Term) : OStep M N → OStar N P → OStar M P

/-- Rocq: `Analysis.SystemTOTerms.ostar_trans`. -/
theorem ostar_trans {M N P : Term} (h : OStar M N) (h' : OStar N P) : OStar M P := by
  induction h with
  | refl => exact h'
  | step _ _ _ hs _ ih => exact .step _ _ _ hs (ih h')

/-- Rocq: `Analysis.SystemTOTerms.ostar_of_star`. -/
theorem ostar_of_star {M N : Term} (h : Star M N) : OStar M N := by
  induction h with
  | refl => exact .refl _
  | step _ _ _ hs _ ih => exact .step _ _ _ (.step _ _ hs) ih

/-- Rocq: `Analysis.SystemTOTerms.ostar_one`. -/
theorem ostar_one {M N : Term} (h : OStep M N) : OStar M N := .step _ _ _ h (.refl _)

/-- Rocq: `Analysis.SystemTOTerms.ostar_app_l`. -/
theorem ostar_app_l (A : Ty) {M M' : Term} (N : Term) (h : OStar M M') : OStar (app A M N) (app A M' N) := by
  induction h with
  | refl => exact .refl _
  | step _ _ _ hs _ ih => exact .step _ _ _ (.l _ _ _ _ hs) ih

/-- Rocq: `Analysis.SystemTOTerms.ostar_app_r`. -/
theorem ostar_app_r (A : Ty) (M : Term) {N N' : Term} (h : OStar N N') : OStar (app A M N) (app A M N') := by
  induction h with
  | refl => exact .refl _
  | step _ _ _ hs _ ih => exact .step _ _ _ (.r _ _ _ _ hs) ih

/-- Rocq: `Analysis.SystemTOTerms.ostar_tsub`. -/
theorem ostar_tsub (ρ : Nat → Term) {M M' : Term} (h : OStar M M') : OStar (tsub ρ M) (tsub ρ M') := by
  induction h with
  | refl => exact .refl _
  | step _ _ _ hs _ ih => exact .step _ _ _ (ostep_tsub ρ hs) ih

/-- Rocq: `Analysis.SystemTOTerms.ostar_value`. -/
theorem ostar_value {M M' : Term} {k : Nat} (h : OStar M M') (HT : Typing [] M TN)
    (Hk : Star M' (num k)) : Star M (num k) := by
  induction h with
  | refl => exact Hk
  | step _ _ _ hs _ ih => exact ostep_value hs HT (ih (ostep_SR hs HT) Hk)

end ConstructiveOrdinals.SystemTO
