import ConstructiveOrdinals.Analysis.SystemTOTerms

/-!
# A toolkit for the lower bound: closed terms of T_O and their heights

Port of `Ordinal/Analysis/HowardLowerKit.v`.

The lower bound builds closed terms of T_O whose heights majorize given ordinal
functions. This file has the generic part:

- closed λ-abstractions (`Lam`, by the bracket abstraction `lamAt`) with their
  β-rule, and a syntactic check that a term is closed;
- induction on closed terms of type `O` (`O_ind`), by the measure of
  `HowardMeasure`;
- majorization `Maj Φ G`: the term `Φ : O → O` lifts every height
  `term_height u` above `G (term_height u)`;
- case distinction and iteration on `N`, suprema, and the ordinal operations
  `x + y`, `x·ω` and `ω^x` on trees.

Lean notes: closedness (`fvb`) of concrete terms is decided by `decide`, through
the instance `fvbDec`, where Rocq uses the tactic `fvb_tac`.
-/

namespace ConstructiveOrdinals.HowardLower

open Ordinal SystemTO Ty Term

/-! ## Closed λ-abstractions -/

/-- Rocq: `Analysis.HowardLowerKit.ctx`. -/
def ctx (l : List Ty) : Nat → Ty := prepend l (fun _ => TN)

/-- `Lam A l M` binds variable `0` of `M`, of type `A`; the variables
`1, 2, …` of `M` become `0, 1, …`, typed by `l`. Rocq: `Analysis.HowardLowerKit.Lam`. -/
def Lam (A : Ty) (l : List Ty) (M : Term) : Term := lamAt (ctx (A :: l)) 0 M

/-- Rocq: `Analysis.HowardLowerKit.wt_Lam`. -/
theorem wt_Lam {A : Ty} {l : List Ty} {M : Term} {B : Ty} (H : Wt (ctx (A :: l)) M B) :
    Wt (ctx l) (Lam A l M) (TAr A B) :=
  wt_ext (Γ := rem 0 (ctx (A :: l))) (fun _ => rfl) (wt_lam_at 0 H)

/-- Rocq: `Analysis.HowardLowerKit.star_Lam`. -/
theorem star_Lam (A : Ty) (l : List Ty) (M : Term) (ρ : Nat → Term) (X : Ty) (N : Term) :
    Star (app X (tsub ρ (Lam A l M)) N) (tsub (ins 0 N ρ) M) :=
  star_lam_at _ 0 M ρ X N

/-! ### Closed terms -/

/-- All variables of `M` are below `k`. Rocq: `Analysis.HowardLowerKit.fvb`. -/
def fvb (k : Nat) : Term → Prop
  | var i => i < k
  | app _ P Q => fvb k P ∧ fvb k Q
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

instance fvbDec (k : Nat) : (M : Term) → Decidable (fvb k M)
  | var i => Nat.decLt i k
  | app _ P Q => @instDecidableAnd _ _ (fvbDec k P) (fvbDec k Q)
  | Kc _ _ => isTrue trivial
  | Sc _ _ _ => isTrue trivial
  | Zc => isTrue trivial
  | Suc => isTrue trivial
  | Rc _ => isTrue trivial
  | ZOc => isTrue trivial
  | Supc => isTrue trivial
  | ROc _ => isTrue trivial
  | Pc _ _ => isTrue trivial
  | P1c _ _ => isTrue trivial
  | P2c _ _ => isTrue trivial
  | RFc _ => isTrue trivial

/-- Rocq: `Analysis.HowardLowerKit.fvb_tsub`. -/
theorem fvb_tsub (k : Nat) {ρ ρ' : Nat → Term} (Hρ : ∀ i, i < k → ρ i = ρ' i) :
    ∀ M, fvb k M → tsub ρ M = tsub ρ' M
  | var i, H => Hρ i H
  | app _ P Q, ⟨H1, H2⟩ => congrArg₂ (app _) (fvb_tsub k Hρ P H1) (fvb_tsub k Hρ Q H2)
  | Kc _ _, _ => rfl
  | Sc _ _ _, _ => rfl
  | Zc, _ => rfl
  | Suc, _ => rfl
  | Rc _, _ => rfl
  | ZOc, _ => rfl
  | Supc, _ => rfl
  | ROc _, _ => rfl
  | Pc _ _, _ => rfl
  | P1c _ _, _ => rfl
  | P2c _ _, _ => rfl
  | RFc _, _ => rfl

/-- Rocq: `Analysis.HowardLowerKit.fvb_closed`. -/
theorem fvb_closed {M : Term} (H : fvb 0 M) (ρ : Nat → Term) : tsub ρ M = M :=
  (fvb_tsub 0 (ρ' := var) (fun _ h => absurd h (Nat.not_lt_zero _)) M H).trans (tsub_id M)

/-- Rocq: `Analysis.HowardLowerKit.fvb_mono`. -/
theorem fvb_mono {k k' : Nat} (Hk : k ≤ k') : ∀ M, fvb k M → fvb k' M
  | var _, H => Nat.lt_of_lt_of_le H Hk
  | app _ P Q, ⟨H1, H2⟩ => ⟨fvb_mono Hk P H1, fvb_mono Hk Q H2⟩
  | Kc _ _, _ => trivial
  | Sc _ _ _, _ => trivial
  | Zc, _ => trivial
  | Suc, _ => trivial
  | Rc _, _ => trivial
  | ZOc, _ => trivial
  | Supc, _ => trivial
  | ROc _, _ => trivial
  | Pc _ _, _ => trivial
  | P1c _ _, _ => trivial
  | P2c _ _, _ => trivial
  | RFc _, _ => trivial

/-- Rocq: `Analysis.HowardLowerKit.typing_fvb`. -/
theorem typing_fvb {M : Term} {A : Ty} (H : Typing [] M A) (k : Nat) : fvb k M := by
  induction H with
  | var x _ hx => cases x <;> cases hx
  | app _ _ _ _ _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | _ => trivial

/-- Rocq: `Analysis.HowardLowerKit.fvb_It`. -/
theorem fvb_It (k : Nat) (A : Ty) : fvb k (It A) := ⟨⟨trivial, trivial⟩, trivial⟩

/-- Rocq: `Analysis.HowardLowerKit.fvb_lam_at`. -/
theorem fvb_lam_at (Γ : Nat → Ty) (k : Nat) : ∀ M, fvb (k + 1) M → fvb k (lamAt Γ 0 M)
  | var i, H => by
    show fvb k (if i = 0 then It (Γ 0) else Kt (Γ i) (Γ 0) (var (if i < 0 then i else Nat.pred i)))
    by_cases h : i = 0
    · rw [ite_eq_left h]; exact fvb_It k _
    · rw [ite_eq_right h]
      refine ⟨trivial, ?_⟩
      show (if i < 0 then i else Nat.pred i) < k
      rw [ite_eq_right (Nat.not_lt_zero i)]
      cases i with
      | zero => exact absurd rfl h
      | succ i => exact Nat.lt_of_succ_lt_succ H
  | app _ P Q, ⟨H1, H2⟩ => ⟨⟨trivial, fvb_lam_at Γ k P H1⟩, fvb_lam_at Γ k Q H2⟩
  | Kc _ _, _ => ⟨trivial, trivial⟩
  | Sc _ _ _, _ => ⟨trivial, trivial⟩
  | Zc, _ => ⟨trivial, trivial⟩
  | Suc, _ => ⟨trivial, trivial⟩
  | Rc _, _ => ⟨trivial, trivial⟩
  | ZOc, _ => ⟨trivial, trivial⟩
  | Supc, _ => ⟨trivial, trivial⟩
  | ROc _, _ => ⟨trivial, trivial⟩
  | Pc _ _, _ => ⟨trivial, trivial⟩
  | P1c _ _, _ => ⟨trivial, trivial⟩
  | P2c _ _, _ => ⟨trivial, trivial⟩
  | RFc _, _ => ⟨trivial, trivial⟩

/-- Rocq: `Analysis.HowardLowerKit.fvb_Lam`. -/
theorem fvb_Lam (A : Ty) (l : List Ty) {k : Nat} {M : Term} (H : fvb (k + 1) M) : fvb k (Lam A l M) :=
  fvb_lam_at _ k M H

/-- Closedness of terms built from closed pieces. -/
macro "fvb_tac" : tactic => `(tactic| repeat (first
  | exact typing_fvb (by assumption) _
  | apply fvb_lam_at
  | (show _ < _; decide)
  | refine ⟨?_, ?_⟩
  | exact trivial))

/-- A closed, well-typed term is typed in the empty context.
Rocq: `Analysis.HowardLowerKit.typing_of_wt`. -/
theorem typing_of_wt {M : Term} {A : Ty} (H : Wt (ctx []) M A) (Hc : fvb 0 M) : Typing [] M A := by
  rw [← fvb_closed Hc (fun _ => num 0)]
  exact wt_typing H (fun _ => typing_num [] 0)

/-- Rocq: `Analysis.HowardLowerKit.ctx_ge`. -/
theorem ctx_ge (l : List Ty) {i : Nat} (H : l.length ≤ i) : ctx l i = TN := by
  unfold ctx; rw [prepend_ge' _ _ _ H]

/-- Instances of open terms: only the variables below `length l` matter.
Rocq: `Analysis.HowardLowerKit.typing_inst`. -/
theorem typing_inst (l : List Ty) {M : Term} {T : Ty} {ρ : Nat → Term} (H : Wt (ctx l) M T)
    (Hf : fvb l.length M) (Hρ : ∀ i, i < l.length → Typing [] (ρ i) (ctx l i)) : Typing [] (tsub ρ M) T := by
  let ρ' := fun i => if i < l.length then ρ i else num 0
  rw [fvb_tsub l.length (ρ' := ρ') (fun i hi => (ite_eq_left hi).symm) M Hf]
  refine wt_typing H (fun i => ?_)
  by_cases hi : i < l.length
  · show Typing [] (if i < l.length then ρ i else num 0) _
    rw [ite_eq_left hi]; exact Hρ i hi
  · show Typing [] (if i < l.length then ρ i else num 0) _
    rw [ite_eq_right hi, ctx_ge l (Nat.le_of_not_lt hi)]; exact typing_num [] 0

/-- β for a closed abstraction. Rocq: `Analysis.HowardLowerKit.beta`. -/
theorem beta (A : Ty) (l : List Ty) (M : Term) (X : Ty) (N : Term) :
    Star (app X (Lam A l M) N) (tsub (ins 0 N var) M) := by
  have := star_Lam A l M var X N
  rw [tsub_id] at this
  exact this

/-- Rocq: `Analysis.HowardLowerKit.ins0_0`. -/
theorem ins0_0 {X : Type} (a : X) (f : Nat → X) : ins 0 a f 0 = a := rfl

/-- Rocq: `Analysis.HowardLowerKit.ins0_S`. -/
theorem ins0_S {X : Type} (a : X) (f : Nat → X) (i : Nat) : ins 0 a f (i + 1) = f i := rfl

theorem lt_one_eq : ∀ {i : Nat}, i < 1 → i = 0
  | 0, _ => rfl
  | _ + 1, h => absurd (Nat.le_of_lt_succ h) (Nat.not_succ_le_zero _)

theorem lt_two_cases : ∀ {i : Nat}, i < 2 → i = 0 ∨ i = 1
  | 0, _ => .inl rfl
  | 1, _ => .inr rfl
  | _ + 2, h => absurd (Nat.le_of_lt_succ (Nat.le_of_lt_succ h)) (Nat.not_succ_le_zero _)

/-! ## Heights and reduction -/

/-- Rocq: `Analysis.HowardLowerKit.term_height_star'`. -/
theorem term_height_star' {M M' : Term} (H : Star M M') (HT : Typing [] M TO) :
    term_height M ≈ term_height M' := by
  rw [term_height_star H HT]

/-- Rocq: `Analysis.HowardLowerKit.typing_star`. -/
theorem typing_star {M M' : Term} {A : Ty} (H : Star M M') (HT : Typing [] M A) : Typing [] M' A :=
  star_typing H HT

/-- `Sup F` is strictly above every `F n`. Rocq: `Analysis.HowardLowerKit.term_height_Sup_lt`. -/
theorem term_height_Sup_lt (V : Ty) {F : Term} (n : Nat) (HF : Typing [] F (TAr TN TO)) :
    term_height (app TN F (num n)) < term_height (app V Supc F) :=
  lt_of_lt_of_le (index_lt (Ordinal.mk Nat fun n => term_height (app TN F (num n))) n)
    (term_height_Sup V HF).ge

/-- Rocq: `Analysis.HowardLowerKit.term_height_Sup_least`. -/
theorem term_height_Sup_least (V : Ty) {F : Term} {β : Ordinal.{0}} (HF : Typing [] F (TAr TN TO))
    (H : ∀ n, term_height (app TN F (num n)) < β) : term_height (app V Supc F) ≤ β :=
  le_trans (term_height_Sup V HF).le (le_intro H)

/-- Rocq: `Analysis.HowardLowerKit.SupT`. -/
def SupT (F : Term) : Term := app (TAr TN TO) Supc F

/-- Rocq: `Analysis.HowardLowerKit.typing_SupT`. -/
theorem typing_SupT {F : Term} (H : Typing [] F (TAr TN TO)) : Typing [] (SupT F) TO := .app _ _ _ _ .Sup H

/-! ## Induction on closed terms of type `O` -/

/-- Rocq: `Analysis.HowardLowerKit.O_ind`. -/
theorem O_ind (P : Term → Prop)
    (Hstar : ∀ u u', Star u u' → Typing [] u TO → P u' → P u) (H0 : P ZOc)
    (HS : ∀ F, Typing [] F (TAr TN TO) → (∀ n, P (app TN F (num n))) → P (SupT F)) :
    ∀ u, Typing [] u TO → P u := by
  have key : ∀ x : Ordinal.{0}, ∀ u, Typing [] u TO → μ u ≤ x → P u := by
    intro x
    induction x using lt_wf.induction with
    | _ x IH =>
      intro u Hu hx
      rcases O_value Hu with Hz | ⟨V, F, Hs, HF⟩
      · exact Hstar _ _ Hz Hu H0
      · have HSF : Typing [] (app V Supc F) TO := star_typing Hs Hu
        have EV : V = TAr TN TO := by
          obtain ⟨HS', _⟩ := typing_app HSF
          cases HS'; rfl
        subst EV
        refine Hstar _ _ Hs Hu (HS F HF fun n => IH _ ?_ _ (.app _ _ _ _ HF (typing_num [] n)) (le_refl _))
        exact lt_of_lt_of_le (μ_branch _ F n HSF) (le_trans (μ_star Hs Hu) hx)
  exact fun u Hu => key _ u Hu (le_refl _)

/-! ## Majorization -/

/-- Rocq: `Analysis.HowardLowerKit.Maj`. -/
def Maj (Φ : Term) (G : Ordinal.{0} → Ordinal.{0}) : Prop :=
  Typing [] Φ (TAr TO TO) ∧ ∀ u, Typing [] u TO → G (term_height u) ≤ term_height (app TO Φ u)

/-- Rocq: `Analysis.HowardLowerKit.monotone`. -/
def monotone (G : Ordinal.{0} → Ordinal.{0}) : Prop := ∀ x y, x ≤ y → G x ≤ G y

/-- Rocq: `Analysis.HowardLowerKit.Maj_le`. -/
theorem Maj_le {Φ : Term} {G G' : Ordinal.{0} → Ordinal.{0}} (H : ∀ x, G' x ≤ G x) (HM : Maj Φ G) :
    Maj Φ G' :=
  ⟨HM.1, fun u Hu => le_trans (H _) (HM.2 u Hu)⟩

/-- Rocq: `Analysis.HowardLowerKit.Maj_app`. -/
theorem Maj_app {Φ : Term} {G : Ordinal.{0} → Ordinal.{0}} {u : Term} (HM : Maj Φ G) (Hu : Typing [] u TO) :
    G (term_height u) ≤ term_height (app TO Φ u) :=
  HM.2 u Hu

/-- Rocq: `Analysis.HowardLowerKit.typing_appO`. -/
theorem typing_appO {Φ : Term} {G : Ordinal.{0} → Ordinal.{0}} {u : Term} (HM : Maj Φ G)
    (Hu : Typing [] u TO) : Typing [] (app TO Φ u) TO :=
  .app _ _ _ _ HM.1 Hu

/-! ## Case distinction and iteration on `N` -/

/-- Rocq: `Analysis.HowardLowerKit.KK`. -/
def KK (σ : Ty) : Term := Kt (TAr σ (TAr σ σ)) TN (Kc σ σ)

/-- `caseN σ n a b` is `a` when `n = 0` and `b k` when `n = k + 1`. The step
`λk acc. b k` is `S (K K) b`, so `b` may be open. Rocq: `Analysis.HowardLowerKit.caseN`. -/
def caseN (σ : Ty) (n a b : Term) : Term :=
  app (TAr TN (TAr σ σ)) (app σ (app TN (Rc σ) n) a)
    (app (TAr TN σ) (app (TAr TN (TAr σ (TAr σ σ))) (Sc TN σ (TAr σ σ)) (KK σ)) b)

/-- Rocq: `Analysis.HowardLowerKit.wt_caseN`. -/
theorem wt_caseN {Γ : Nat → Ty} {σ : Ty} {n a b : Term} (Hn : Wt Γ n TN) (Ha : Wt Γ a σ)
    (Hb : Wt Γ b (TAr TN σ)) : Wt Γ (caseN σ n a b) σ :=
  .app _ _ _ _ (.app _ _ _ _ (.app _ _ _ _ (.R _) Hn) Ha)
    (.app _ _ _ _ (.app _ _ _ _ (.S _ _ _) (.app _ _ _ _ (.K _ _) (.K _ _))) Hb)

/-- Rocq: `Analysis.HowardLowerKit.typing_caseN`. -/
theorem typing_caseN {σ : Ty} {n a b : Term} (Hn : Typing [] n TN) (Ha : Typing [] a σ)
    (Hb : Typing [] b (TAr TN σ)) : Typing [] (caseN σ n a b) σ :=
  .app _ _ _ _ (.app _ _ _ _ (.app _ _ _ _ (.R _) Hn) Ha)
    (.app _ _ _ _ (.app _ _ _ _ (.S _ _ _) (.app _ _ _ _ (.K _ _) (.K _ _))) Hb)

/-- Rocq: `Analysis.HowardLowerKit.tsub_caseN`. -/
theorem tsub_caseN (ρ : Nat → Term) (σ : Ty) (n a b : Term) :
    tsub ρ (caseN σ n a b) = caseN σ (tsub ρ n) (tsub ρ a) (tsub ρ b) := rfl

/-- Rocq: `Analysis.HowardLowerKit.fvb_caseN`. -/
theorem fvb_caseN {j : Nat} (σ : Ty) {n a b : Term} (Hn : fvb j n) (Ha : fvb j a) (Hb : fvb j b) :
    fvb j (caseN σ n a b) :=
  ⟨⟨⟨trivial, Hn⟩, Ha⟩, ⟨⟨trivial, ⟨trivial, trivial⟩⟩, Hb⟩⟩

/-- Rocq: `Analysis.HowardLowerKit.caseN_0`. -/
theorem caseN_0 (σ : Ty) (a b : Term) : Star (caseN σ (num 0) a b) a := star_one (.R0 _ _ _ _ _ _ _ rfl)

/-- Rocq: `Analysis.HowardLowerKit.caseN_S`. -/
theorem caseN_S (σ : Ty) (a b : Term) (k : Nat) : Star (caseN σ (num (k + 1)) a b) (app TN b (num k)) :=
  .step _ _ _ (.RS _ _ _ _ _ k _ _ (isNum_num (k + 1)))
    (.step _ _ _ (.l _ _ _ _ (.S _ _ _ _ _ _ _ _ _))
      (.step _ _ _ (.l _ _ _ _ (.l _ _ _ _ (.K _ _ _ _ _ _))) (star_one (.K _ _ _ _ _ _))))

/-- Rocq: `Analysis.HowardLowerKit.star_caseN`. -/
theorem star_caseN (σ : Ty) {n n' : Term} (a b : Term) (H : Star n n') :
    Star (caseN σ n a b) (caseN σ n' a b) :=
  star_app_l _ _ (star_app_l _ _ (star_app_r _ _ H))

/-- `iterN σ k F s` is `F^k s`. Rocq: `Analysis.HowardLowerKit.iterN`. -/
def iterN (σ : Ty) (k F s : Term) : Term :=
  app (TAr TN (TAr σ σ)) (app σ (app TN (Rc σ) k) s) (Kt (TAr σ σ) TN F)

/-- Rocq: `Analysis.HowardLowerKit.typing_iterN`. -/
theorem typing_iterN {σ : Ty} {k F s : Term} (Hk : Typing [] k TN) (HF : Typing [] F (TAr σ σ))
    (Hs : Typing [] s σ) : Typing [] (iterN σ k F s) σ :=
  .app _ _ _ _ (.app _ _ _ _ (.app _ _ _ _ (.R _) Hk) Hs) (.app _ _ _ _ (.K _ _) HF)

/-- Rocq: `Analysis.HowardLowerKit.iterN_0`. -/
theorem iterN_0 (σ : Ty) (F s : Term) : Star (iterN σ (num 0) F s) s := star_one (.R0 _ _ _ _ _ _ _ rfl)

/-- Rocq: `Analysis.HowardLowerKit.iterN_S`. -/
theorem iterN_S (σ : Ty) (F s : Term) (k : Nat) :
    Star (iterN σ (num (k + 1)) F s) (app σ F (iterN σ (num k) F s)) :=
  .step _ _ _ (.RS _ _ _ _ _ k _ _ (isNum_num (k + 1))) (star_app_l _ _ (star_one (.K _ _ _ _ _ _)))

/-! ### Open versions -/

/-- Rocq: `Analysis.HowardLowerKit.tsub_iterN`. -/
theorem tsub_iterN (ρ : Nat → Term) (σ : Ty) (k F s : Term) :
    tsub ρ (iterN σ k F s) = iterN σ (tsub ρ k) (tsub ρ F) (tsub ρ s) := rfl

/-- Rocq: `Analysis.HowardLowerKit.wt_iterN`. -/
theorem wt_iterN {Γ : Nat → Ty} {σ : Ty} {k F s : Term} (Hk : Wt Γ k TN) (HF : Wt Γ F (TAr σ σ))
    (Hs : Wt Γ s σ) : Wt Γ (iterN σ k F s) σ :=
  .app _ _ _ _ (.app _ _ _ _ (.app _ _ _ _ (.R _) Hk) Hs) (.app _ _ _ _ (.K _ _) HF)

/-- Rocq: `Analysis.HowardLowerKit.fvb_iterN`. -/
theorem fvb_iterN {j : Nat} (σ : Ty) {k F s : Term} (Hk : fvb j k) (HF : fvb j F) (Hs : fvb j s) :
    fvb j (iterN σ k F s) :=
  ⟨⟨⟨trivial, Hk⟩, Hs⟩, ⟨trivial, HF⟩⟩

/-- Rocq: `Analysis.HowardLowerKit.star_iterN`. -/
theorem star_iterN (σ : Ty) {k k' : Term} (F s : Term) (H : Star k k') :
    Star (iterN σ k F s) (iterN σ k' F s) :=
  star_app_l _ _ (star_app_l _ _ (star_app_r _ _ H))

/-! ### The recursor on trees -/

/-- Rocq: `Analysis.HowardLowerKit.wt_roapp`. -/
theorem wt_roapp {Γ : Nat → Ty} {C : Ty} {u a b : Term} (Hu : Wt Γ u TO) (Ha : Wt Γ a C)
    (Hb : Wt Γ b (GO C)) : Wt Γ (roapp C u a b) C :=
  .app _ _ _ _ (.app _ _ _ _ (.app _ _ _ _ (.RO _) Hu) Ha) Hb

/-- Rocq: `Analysis.HowardLowerKit.tsub_roapp`. -/
theorem tsub_roapp (ρ : Nat → Term) (C : Ty) (u a b : Term) :
    tsub ρ (roapp C u a b) = roapp C (tsub ρ u) (tsub ρ a) (tsub ρ b) := rfl

/-- Rocq: `Analysis.HowardLowerKit.fvb_roapp`. -/
theorem fvb_roapp {j : Nat} (C : Ty) {u a b : Term} (Hu : fvb j u) (Ha : fvb j a) (Hb : fvb j b) :
    fvb j (roapp C u a b) :=
  ⟨⟨⟨trivial, Hu⟩, Ha⟩, Hb⟩

/-- Rocq: `Analysis.HowardLowerKit.roapp_star`. -/
theorem roapp_star (C : Ty) {u u' : Term} (a b : Term) (H : Star u u') :
    Star (roapp C u a b) (roapp C u' a b) :=
  star_app_l _ _ (star_app_l _ _ (star_app_r _ _ H))

/-- Rocq: `Analysis.HowardLowerKit.roapp_ZO`. -/
theorem roapp_ZO (C : Ty) (a b : Term) : Star (roapp C ZOc a b) a := star_one (.RO0 _ _ _ _ _ _)

/-- Rocq: `Analysis.HowardLowerKit.roapp_Sup`. -/
theorem roapp_Sup (C : Ty) (F a b : Term) : Star (roapp C (SupT F) a b) (rostep C F a b) :=
  star_one (.ROS _ _ _ _ _ _ _ _)

/-- Rocq: `Analysis.HowardLowerKit.rfapp_num`. -/
theorem rfapp_num (C : Ty) (F a b : Term) (n : Nat) :
    Star (app TN (rfapp C F a b) (num n)) (roapp C (app TN F (num n)) a b) :=
  star_one (.RF _ _ _ _ _ _ _ _ _ n (isNum_num n))

/-! ## Ordinal arithmetic on trees -/

/-- Rocq: `Analysis.HowardLowerKit.wt_SupT`. -/
theorem wt_SupT {Γ : Nat → Ty} {F : Term} (H : Wt Γ F (TAr TN TO)) : Wt Γ (SupT F) TO := .app _ _ _ _ .Sup H

/-- `λg. Sup`: the step that takes the supremum of the recursive values.
Rocq: `Analysis.HowardLowerKit.STEPSUP`. -/
def STEPSUP : Term := Kt (TAr (TAr TN TO) TO) (TAr TN TO) Supc

/-- Rocq: `Analysis.HowardLowerKit.typing_STEPSUP`. -/
theorem typing_STEPSUP : Typing [] STEPSUP (GO TO) := .app _ _ _ _ (.K _ _) .Sup

/-- `x + y`, by recursion on `y`. Rocq: `Analysis.HowardLowerKit.plusT`. -/
def plusT (x y : Term) : Term := roapp TO y x STEPSUP

/-- Rocq: `Analysis.HowardLowerKit.wt_plusT`. -/
theorem wt_plusT {Γ : Nat → Ty} {x y : Term} (Hx : Wt Γ x TO) (Hy : Wt Γ y TO) : Wt Γ (plusT x y) TO :=
  wt_roapp Hy Hx (typing_wt typing_STEPSUP Γ)

/-- Rocq: `Analysis.HowardLowerKit.typing_plusT`. -/
theorem typing_plusT {x y : Term} (Hx : Typing [] x TO) (Hy : Typing [] y TO) : Typing [] (plusT x y) TO :=
  typing_roapp Hy Hx typing_STEPSUP

/-- Rocq: `Analysis.HowardLowerKit.fvb_SupT`. -/
theorem fvb_SupT {k : Nat} {F : Term} (H : fvb k F) : fvb k (SupT F) := ⟨trivial, H⟩

/-- Rocq: `Analysis.HowardLowerKit.fvb_typed`. -/
theorem fvb_typed (k : Nat) {M : Term} {A : Ty} (H : Typing [] M A) : fvb k M := typing_fvb H k

/-- Rocq: `Analysis.HowardLowerKit.plusT_height`. -/
theorem plusT_height {x : Term} (Hx : Typing [] x TO) :
    ∀ y, Typing [] y TO → term_height x + term_height y ≤ term_height (plusT x y) := by
  refine O_ind _ ?_ ?_ ?_
  · intro y y' Hs Hy IH
    rw [← term_height_star Hs Hy, ← term_height_star (M := plusT x y) (M' := plusT x y')
      (roapp_star TO x STEPSUP Hs) (typing_plusT Hx Hy)]
    exact IH
  · rw [term_height_ZO, ← term_height_star (M := plusT x ZOc) (roapp_ZO TO x STEPSUP) (typing_plusT Hx .ZO)]
    exact (add_zero _).le
  · intro F HF IH
    let r := rfapp TO F x STEPSUP
    have Hr : Typing [] r (TAr TN TO) := typing_rfapp HF Hx typing_STEPSUP
    have Hred : Star (plusT x (SupT F)) (SupT r) :=
      star_trans (roapp_Sup _ _ _ _) (star_app_l _ _ (star_one (.K _ _ _ _ _ _)))
    rw [← term_height_star Hred (typing_plusT Hx (typing_SupT HF))]
    have Hrn : ∀ n, term_height (plusT x (app TN F (num n))) = term_height (app TN r (num n)) :=
      fun n => term_height_star (rfapp_num TO F x STEPSUP n) (.app _ _ _ _ Hr (typing_num [] n))
    refine le_trans (add_le_add (le_refl _) (term_height_Sup _ HF).le) (le_trans ?_ (term_height_Sup _ Hr).ge)
    rw [add_unfold]
    refine lub_least ?_ (sup_least fun n => succ_least ?_)
    · refine le_trans ?_ (index_le (Ordinal.mk Nat fun n => term_height (app TN r (num n))) 0)
      show term_height x ≤ term_height (app TN r (num 0))
      rw [← Hrn 0]
      exact le_trans (le_add_right _ _) (IH 0)
    · show term_height x + term_height (app TN F (num n)) < Ordinal.mk Nat fun n => term_height (app TN r (num n))
      refine lt_of_le_of_lt (IH n) ?_
      rw [Hrn n]
      exact index_lt (Ordinal.mk Nat fun n => term_height (app TN r (num n))) n

/-- `x·k`, as the `k`-fold iterate of `· + x` from `0`.
Rocq: `Analysis.HowardLowerKit.iter_plus_height`. -/
theorem iter_plus_height {P x : Term} (Hx : Typing [] x TO) (HP : Typing [] P (TAr TO TO))
    (HPx : ∀ acc, Typing [] acc TO → Star (app TO P acc) (plusT acc x)) :
    ∀ k, term_height x * ofNat k ≤ term_height (iterN TO (num k) P ZOc)
  | 0 => by rw [mul_unfold]; exact sup_least fun i => PEmpty.elim i
  | k + 1 => by
    have Hk : Typing [] (iterN TO (num k) P ZOc) TO := typing_iterN (typing_num [] k) HP .ZO
    rw [← term_height_star (star_trans (iterN_S TO P ZOc k) (HPx _ Hk))
      (typing_iterN (typing_num [] (k + 1)) HP .ZO)]
    rw [mul_unfold]
    exact sup_least fun _ => le_trans (add_le_add (iter_plus_height Hx HP HPx k) (le_refl _))
      (plusT_height Hk x Hx)

/-- `x·ω = sup_n x·(n+1)`. Rocq: `Analysis.HowardLowerKit.MULWF`. -/
def MULWF : Term :=
  Lam TO [] (SupT (Lam TN [TO] (iterN TO (app TN Suc (var 0)) (Lam TO [TN, TO] (plusT (var 0) (var 2))) ZOc)))

theorem wt_MULWF0 : Wt (ctx []) MULWF (TAr TO TO) :=
  wt_Lam (wt_SupT (wt_Lam (wt_iterN (.app _ _ _ _ .Suc (wt_var' rfl))
    (wt_Lam (wt_plusT (wt_var' rfl) (wt_var' rfl))) .ZO)))

/-- Rocq: `Analysis.HowardLowerKit.typing_MULWF`. -/
theorem typing_MULWF : Typing [] MULWF (TAr TO TO) := typing_of_wt wt_MULWF0 (by decide)

/-- Rocq: `Analysis.HowardLowerKit.wt_MULWF`. -/
theorem wt_MULWF (Γ : Nat → Ty) : Wt Γ MULWF (TAr TO TO) := typing_wt typing_MULWF Γ

/-- Rocq: `Analysis.HowardLowerKit.MULWF_height`. -/
theorem MULWF_height {x : Term} (Hx : Typing [] x TO) : term_height x * ω ≤ term_height (app TO MULWF x) := by
  let G := tsub (ins 0 x var) (Lam TN [TO] (iterN TO (app TN Suc (var 0))
    (Lam TO [TN, TO] (plusT (var 0) (var 2))) ZOc))
  have HG : Typing [] G (TAr TN TO) :=
    typing_inst [TO] (wt_Lam (wt_iterN (.app _ _ _ _ .Suc (wt_var' rfl))
      (wt_Lam (wt_plusT (wt_var' rfl) (wt_var' rfl))) .ZO)) (by decide)
      (fun i hi => by rw [lt_one_eq hi]; exact Hx)
  have Hred : Star (app TO MULWF x) (SupT G) := beta _ _ _ _ _
  rw [← term_height_star Hred (.app _ _ _ _ typing_MULWF Hx)]
  refine le_trans ?_ (term_height_Sup _ HG).ge
  rw [mul_unfold]
  refine sup_least fun i => ?_
  let n := i.down
  let P := tsub (ins 0 (num n) (ins 0 x var)) (Lam TO [TN, TO] (plusT (var 0) (var 2)))
  have HP : Typing [] P (TAr TO TO) :=
    typing_inst [TN, TO] (wt_Lam (wt_plusT (wt_var' rfl) (wt_var' rfl))) (by decide)
      (fun i hi => by rcases lt_two_cases hi with rfl | rfl; exact typing_num [] n; exact Hx)
  have HPx : ∀ acc, Typing [] acc TO → Star (app TO P acc) (plusT acc x) := fun acc _ =>
    star_Lam _ _ _ _ _ acc
  have Hn : Star (app TN G (num n)) (iterN TO (num (n + 1)) P ZOc) := star_Lam _ _ _ _ _ (num n)
  refine le_trans ?_ (index_le (Ordinal.mk Nat fun n => term_height (app TN G (num n))) n)
  show term_height x * ofNat n + term_height x ≤ term_height (app TN G (num n))
  rw [← term_height_star Hn (.app _ _ _ _ HG (typing_num [] n))]
  refine le_trans ?_ (iter_plus_height Hx HP HPx (n + 1))
  rw [mul_unfold (term_height x) (ofNat (n + 1))]
  exact sup_le (fun _ : PUnit => term_height x * ofNat n + term_height x) PUnit.unit

/-- `ω^x`, by recursion on `x`: `ω^0 = 1` and `ω^(sup_n x_n+1) = sup_n ω^{x_n}·ω`.
Rocq: `Analysis.HowardLowerKit.ONE`. -/
def ONE : Term := SupT (Kt TO TN ZOc)

/-- Rocq: `Analysis.HowardLowerKit.typing_ONE`. -/
theorem typing_ONE : Typing [] ONE TO := typing_SupT (.app _ _ _ _ (.K _ _) .ZO)

/-- Rocq: `Analysis.HowardLowerKit.STEPEXP`. -/
def STEPEXP : Term :=
  Lam (TAr TN TO) [] (Lam (TAr TN TO) [TAr TN TO]
    (SupT (Lam TN [TAr TN TO, TAr TN TO] (app TO MULWF (app TN (var 1) (var 0))))))

/-- Rocq: `Analysis.HowardLowerKit.typing_STEPEXP`. -/
theorem typing_STEPEXP : Typing [] STEPEXP (GO TO) :=
  typing_of_wt (wt_Lam (wt_Lam (wt_SupT (wt_Lam (.app _ _ _ _ (wt_MULWF _)
    (.app _ _ _ _ (wt_var' rfl) (wt_var' rfl))))))) (by decide)

/-- Rocq: `Analysis.HowardLowerKit.EXPW`. -/
def EXPW : Term := Lam TO [] (roapp TO (var 0) ONE STEPEXP)

/-- Rocq: `Analysis.HowardLowerKit.typing_EXPW`. -/
theorem typing_EXPW : Typing [] EXPW (TAr TO TO) :=
  typing_of_wt (wt_Lam (wt_roapp (wt_var' rfl) (typing_wt typing_ONE _) (typing_wt typing_STEPEXP _)))
    (by decide)

/-- Rocq: `Analysis.HowardLowerKit.height_ONE`. -/
theorem height_ONE : 1 ≤ term_height ONE :=
  le_trans (succ_least (lt_of_le_of_lt (zero_least _)
    (index_lt (Ordinal.mk Nat fun n => term_height (app TN (Kt TO TN ZOc) (num n))) 0)))
    (term_height_Sup _ (.app _ _ _ _ (.K _ _) .ZO)).ge

/-- Rocq: `Analysis.HowardLowerKit.EXPW_beta`. -/
theorem EXPW_beta (u : Term) : Star (app TO EXPW u) (roapp TO u ONE STEPEXP) := by
  have e : tsub (ins 0 u var) (roapp TO (var 0) ONE STEPEXP) = roapp TO u ONE STEPEXP := by
    show roapp TO u (tsub _ ONE) (tsub _ STEPEXP) = _
    rw [typing_closed typing_ONE, typing_closed typing_STEPEXP]
  exact e ▸ beta _ _ _ _ _

theorem typing_roapp_EXP {u : Term} (Hu : Typing [] u TO) : Typing [] (roapp TO u ONE STEPEXP) TO :=
  typing_roapp Hu typing_ONE typing_STEPEXP

/-- Rocq: `Analysis.HowardLowerKit.Maj_EXPW`. -/
theorem Maj_EXPW : Maj EXPW powOmega := by
  refine ⟨typing_EXPW, fun u Hu => ?_⟩
  rw [← term_height_star (EXPW_beta u) (.app _ _ _ _ typing_EXPW Hu)]
  revert u
  refine O_ind _ ?_ ?_ ?_
  · intro u u' Hs Hu IH
    rw [← term_height_star Hs Hu, ← term_height_star (roapp_star TO ONE STEPEXP Hs) (typing_roapp_EXP Hu)]
    exact IH
  · rw [term_height_ZO, ← term_height_star (roapp_ZO TO ONE STEPEXP) (typing_roapp_EXP .ZO)]
    show ω ^ (0 : Ordinal.{0}) ≤ _
    rw [pow_unfold]
    exact lub_least height_ONE (sup_least fun i => PEmpty.elim i)
  · intro F HF IH
    let r := rfapp TO F ONE STEPEXP
    have Hr : Typing [] r (TAr TN TO) := typing_rfapp HF typing_ONE typing_STEPEXP
    let G := tsub (ins 0 r (ins 0 F var)) (Lam TN [TAr TN TO, TAr TN TO] (app TO MULWF (app TN (var 1) (var 0))))
    have HG : Typing [] G (TAr TN TO) :=
      typing_inst [TAr TN TO, TAr TN TO] (wt_Lam (.app _ _ _ _ (wt_MULWF _)
        (.app _ _ _ _ (wt_var' rfl) (wt_var' rfl)))) (by decide)
        (fun i hi => by rcases lt_two_cases hi with rfl | rfl; exact Hr; exact HF)
    have Hred : Star (roapp TO (SupT F) ONE STEPEXP) (SupT G) :=
      star_trans (roapp_Sup _ _ _ _) (star_trans (star_app_l _ _ (beta _ _ _ _ F))
        (star_Lam _ _ _ (ins 0 F var) _ r))
    rw [← term_height_star Hred (typing_roapp_EXP (typing_SupT HF))]
    refine le_trans (pow_le_pow_right ω (term_height_Sup _ HF).le) (le_trans ?_ (term_height_Sup _ HG).ge)
    rw [pow_unfold]
    refine lub_least (succ_least (lt_of_le_of_lt (zero_least _)
      (index_lt (Ordinal.mk Nat fun n => term_height (app TN G (num n))) 0))) (sup_least fun n => ?_)
    refine le_trans ?_ (index_le (Ordinal.mk Nat fun n => term_height (app TN G (num n))) n)
    show ω ^ term_height (app TN F (num n)) * ω ≤ term_height (app TN G (num n))
    have Hrn : Typing [] (app TN r (num n)) TO := .app _ _ _ _ Hr (typing_num [] n)
    have HGn : Star (app TN G (num n)) (app TO MULWF (app TN r (num n))) := by
      have := star_Lam TN [TAr TN TO, TAr TN TO] (app TO MULWF (app TN (var 1) (var 0)))
        (ins 0 r (ins 0 F var)) TN (num n)
      have e : tsub (ins 0 (num n) (ins 0 r (ins 0 F var))) (app TO MULWF (app TN (var 1) (var 0))) =
          app TO MULWF (app TN r (num n)) := by
        show app TO (tsub _ MULWF) _ = _
        rw [typing_closed typing_MULWF]; rfl
      rw [e] at this
      exact this
    rw [← term_height_star HGn (.app _ _ _ _ HG (typing_num [] n))]
    refine le_trans (mul_le_mul_right ω ?_) (MULWF_height Hrn)
    rw [← term_height_star (rfapp_num TO F ONE STEPEXP n) Hrn]
    exact IH n

end ConstructiveOrdinals.HowardLower
