import ConstructiveOrdinals.Analysis.HowardLowerKit

/-!
# Families of terms: composition and unions

Port of `Ordinal/Analysis/HowardLowerFam.v`.

A family is a term of type `N → X`. The union of a family of families
`S : N → (N → X)` is the family `n ↦ S i j`, where `(i, j)` is the `n`-th pair
in the enumeration along the diagonals, computed with the recursor on `N`.
Every pair is reached (`UNION_hit`). The combinators here have no binders
around their arguments, so they may be used inside open terms.
-/

namespace ConstructiveOrdinals.HowardLower

open SystemTO Ty Term

/-! ## Composition `λx. g (f x)`, as `S (K g) f` -/

/-- Rocq: `Analysis.HowardLowerFam.COMP`. -/
def COMP (X Y Z : Ty) (g f : Term) : Term :=
  app (TAr X Y) (app (TAr X (TAr Y Z)) (Sc X Y Z) (Kt (TAr Y Z) X g)) f

/-- Rocq: `Analysis.HowardLowerFam.wt_COMP`. -/
theorem wt_COMP {Γ : Nat → Ty} {X Y Z : Ty} {g f : Term} (Hg : Wt Γ g (TAr Y Z)) (Hf : Wt Γ f (TAr X Y)) :
    Wt Γ (COMP X Y Z g f) (TAr X Z) :=
  .app _ _ _ _ (.app _ _ _ _ (.S _ _ _) (wt_Kt _ Hg)) Hf

/-- Rocq: `Analysis.HowardLowerFam.typing_COMP`. -/
theorem typing_COMP {X Y Z : Ty} {g f : Term} (Hg : Typing [] g (TAr Y Z)) (Hf : Typing [] f (TAr X Y)) :
    Typing [] (COMP X Y Z g f) (TAr X Z) :=
  .app _ _ _ _ (.app _ _ _ _ (.S _ _ _) (.app _ _ _ _ (.K _ _) Hg)) Hf

/-- Rocq: `Analysis.HowardLowerFam.tsub_COMP`. -/
theorem tsub_COMP (ρ : Nat → Term) (X Y Z : Ty) (g f : Term) :
    tsub ρ (COMP X Y Z g f) = COMP X Y Z (tsub ρ g) (tsub ρ f) := rfl

/-- Rocq: `Analysis.HowardLowerFam.fvb_COMP`. -/
theorem fvb_COMP {j : Nat} (X Y Z : Ty) {g f : Term} (Hg : fvb j g) (Hf : fvb j f) : fvb j (COMP X Y Z g f) :=
  ⟨⟨trivial, ⟨trivial, Hg⟩⟩, Hf⟩

/-- Rocq: `Analysis.HowardLowerFam.COMP_red`. -/
theorem COMP_red (X Y Z : Ty) (g f x : Term) (W : Ty) :
    Star (app W (COMP X Y Z g f) x) (app Y g (app X f x)) :=
  .step _ _ _ (.S _ _ _ _ _ _ _ _ _) (star_app_l _ _ (star_one (.K _ _ _ _ _ _)))

/-! ## Enumeration of pairs -/

/-- One step along the diagonals: `(i, 0) ↦ (0, i+1)`, `(i, j+1) ↦ (i+1, j)`. -/
def enumStep : Nat × Nat → Nat × Nat
  | (i, 0) => (0, i + 1)
  | (i, j + 1) => (i + 1, j)

/-- Rocq: `Analysis.HowardLowerFam.enum`. -/
def enum : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 => enumStep (enum n)

theorem succ_sub' : ∀ {n m : Nat}, m ≤ n → n + 1 - m = (n - m) + 1
  | _, 0, _ => rfl
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, m + 1, h => (Nat.succ_sub_succ (n + 1) m).trans ((succ_sub' (Nat.le_of_succ_le_succ h)).trans
      (congrArg (· + 1) (Nat.succ_sub_succ n m).symm))

theorem add_sub_cancel_left' : ∀ (i j : Nat), i + j - i = j
  | 0, j => (Nat.sub_zero _).trans (Nat.zero_add j)
  | i + 1, j => by rw [Nat.succ_add, Nat.succ_sub_succ]; exact add_sub_cancel_left' i j

/-- Rocq: `Analysis.HowardLowerFam.enum_diag`. -/
theorem enum_diag (d : Nat) : ∀ i, i ≤ d → ∃ n, enum n = (i, d - i) := by
  induction d with
  | zero =>
    intro i Hi
    rw [Nat.le_zero.mp Hi]
    exact ⟨0, rfl⟩
  | succ d IH =>
    intro i
    induction i with
    | zero =>
      intro _
      obtain ⟨n, hn⟩ := IH d (Nat.le_refl d)
      refine ⟨n + 1, ?_⟩
      show enumStep (enum n) = _
      rw [hn, Nat.sub_self]
      rfl
    | succ i IHi =>
      intro Hi
      obtain ⟨n, hn⟩ := IHi (Nat.le_of_succ_le Hi)
      refine ⟨n + 1, ?_⟩
      show enumStep (enum n) = _
      rw [hn, succ_sub' (Nat.le_of_succ_le_succ Hi), Nat.succ_sub_succ]
      rfl

/-- Rocq: `Analysis.HowardLowerFam.enum_onto`. -/
theorem enum_onto (i j : Nat) : ∃ n, enum n = (i, j) := by
  obtain ⟨n, hn⟩ := enum_diag (i + j) i (Nat.le_add_right i j)
  exact ⟨n, by rw [hn, add_sub_cancel_left']⟩

/-- Rocq: `Analysis.HowardLowerFam.NN`. -/
def NN : Ty := TPr TN TN

/-- One step of the enumeration. Rocq: `Analysis.HowardLowerFam.STEPP`. -/
def STEPP : Term :=
  Lam NN [] (caseN NN (pi2 TN TN (var 0))
    (tpair TN TN Zc (app TN Suc (pi1 TN TN (var 0))))
    (app TN (Pc TN TN) (app TN Suc (pi1 TN TN (var 0)))))

/-- Rocq: `Analysis.HowardLowerFam.typing_STEPP`. -/
theorem typing_STEPP : Typing [] STEPP (TAr NN NN) :=
  typing_of_wt (wt_Lam (wt_caseN (wt_pi2 (wt_var' rfl))
    (wt_tpair .Z (.app _ _ _ _ .Suc (wt_pi1 (wt_var' rfl))))
    (.app _ _ _ _ (.P _ _) (.app _ _ _ _ .Suc (wt_pi1 (wt_var' rfl)))))) (by decide)

/-- Rocq: `Analysis.HowardLowerFam.ST`. -/
def ST (n : Term) : Term := iterN NN n STEPP (tpair TN TN Zc Zc)

/-- Rocq: `Analysis.HowardLowerFam.typing_ST`. -/
theorem typing_ST {n : Term} (Hn : Typing [] n TN) : Typing [] (ST n) NN :=
  typing_iterN Hn typing_STEPP (.app _ _ _ _ (.app _ _ _ _ (.P _ _) .Z) .Z)

/-- Rocq: `Analysis.HowardLowerFam.STEPP_red`. -/
theorem STEPP_red {p : Term} {i j : Nat} (Hp : Star p (tpair TN TN (num i) (num j))) :
    Star (app NN STEPP p) (tpair TN TN (num (enumStep (i, j)).1) (num (enumStep (i, j)).2)) := by
  refine star_trans (beta _ _ _ _ _) (star_trans (star_caseN NN _ _ (star_pi2' _ _ Hp)) ?_)
  cases j with
  | zero => exact star_trans (caseN_0 _ _ _) (star_app_r _ _ (star_app_r _ _ (star_pi1' _ _ Hp)))
  | succ j =>
    exact star_trans (caseN_S _ _ _ j) (star_app_l _ _ (star_app_r _ _ (star_app_r _ _ (star_pi1' _ _ Hp))))

/-- Rocq: `Analysis.HowardLowerFam.ST_red`. -/
theorem ST_red : ∀ n, Star (ST (num n)) (tpair TN TN (num (enum n).1) (num (enum n).2))
  | 0 => iterN_0 _ _ _
  | n + 1 => star_trans (iterN_S NN STEPP _ n) (STEPP_red (ST_red n))

/-! ## Unions -/

/-- Rocq: `Analysis.HowardLowerFam.UNION`. -/
def UNION (X : Ty) : Term :=
  Lam (TAr TN (TAr TN X)) [] (Lam TN [TAr TN (TAr TN X)]
    (app TN (app TN (var 1) (pi1 TN TN (ST (var 0)))) (pi2 TN TN (ST (var 0)))))

/-- Rocq: `Analysis.HowardLowerFam.typing_UNION`. -/
theorem typing_UNION (X : Ty) : Typing [] (UNION X) (TAr (TAr TN (TAr TN X)) (TAr TN X)) :=
  have H := typing_STEPP
  have Hp : ∀ Γ, Wt Γ (tpair TN TN Zc Zc) NN := fun _ => wt_tpair .Z .Z
  typing_of_wt (wt_Lam (wt_Lam (.app _ _ _ _ (.app _ _ _ _ (wt_var' rfl)
    (wt_pi1 (wt_iterN (wt_var' rfl) (typing_wt H _) (Hp _))))
    (wt_pi2 (wt_iterN (wt_var' rfl) (typing_wt H _) (Hp _))))))
    (by unfold UNION ST; fvb_tac)

/-- Every member of every family is a member of the union.
Rocq: `Analysis.HowardLowerFam.UNION_hit`. -/
theorem UNION_hit (X : Ty) {S : Term} (i j : Nat) (_HS : Typing [] S (TAr TN (TAr TN X))) :
    ∃ n, Star (app TN (app (TAr TN (TAr TN X)) (UNION X) S) (num n)) (app TN (app TN S (num i)) (num j)) := by
  obtain ⟨n, hn⟩ := enum_onto i j
  refine ⟨n, ?_⟩
  have h := star_trans (star_app_l TN (num n) (beta (TAr TN (TAr TN X)) [] (Lam TN [TAr TN (TAr TN X)]
    (app TN (app TN (var 1) (pi1 TN TN (ST (var 0)))) (pi2 TN TN (ST (var 0))))) (TAr TN (TAr TN X)) S))
    (star_Lam TN [TAr TN (TAr TN X)]
    (app TN (app TN (var 1) (pi1 TN TN (ST (var 0)))) (pi2 TN TN (ST (var 0)))) (ins 0 S var) TN (num n))
  have e : tsub (ins 0 (num n) (ins 0 S var))
      (app TN (app TN (var 1) (pi1 TN TN (ST (var 0)))) (pi2 TN TN (ST (var 0)))) =
      app TN (app TN S (pi1 TN TN (ST (num n)))) (pi2 TN TN (ST (num n))) := by
    show app TN (app TN S (pi1 TN TN (iterN NN (num n) (tsub _ STEPP) _)))
      (pi2 TN TN (iterN NN (num n) (tsub _ STEPP) _)) = _
    rw [typing_closed typing_STEPP]; rfl
  rw [e] at h
  have H := ST_red n
  rw [hn] at H
  exact star_trans h (star_app _ (star_app_r _ _ (star_pi1' _ _ H)) (star_pi2' _ _ H))

/-- Two families as a family of families. Rocq: `Analysis.HowardLowerFam.TWOF`. -/
def TWOF (X : Ty) : Term :=
  Lam (TAr TN X) [] (Lam (TAr TN X) [TAr TN X] (Lam TN [TAr TN X, TAr TN X]
    (caseN (TAr TN X) (var 0) (var 2) (Kt (TAr TN X) TN (var 1)))))

/-- Rocq: `Analysis.HowardLowerFam.typing_TWOF`. -/
theorem typing_TWOF (X : Ty) : Typing [] (TWOF X) (TAr (TAr TN X) (TAr (TAr TN X) (TAr TN (TAr TN X)))) :=
  typing_of_wt (wt_Lam (wt_Lam (wt_Lam (wt_caseN (wt_var' rfl) (wt_var' rfl) (wt_Kt _ (wt_var' rfl))))))
    (by unfold TWOF; fvb_tac)

/-- Rocq: `Analysis.HowardLowerFam.UNION2`. -/
def UNION2 (X : Ty) (F1 F2 : Term) : Term :=
  app (TAr TN (TAr TN X)) (UNION X) (app (TAr TN X) (app (TAr TN X) (TWOF X) F1) F2)

/-- Rocq: `Analysis.HowardLowerFam.wt_UNION2`. -/
theorem wt_UNION2 {Γ : Nat → Ty} {X : Ty} {F1 F2 : Term} (H1 : Wt Γ F1 (TAr TN X)) (H2 : Wt Γ F2 (TAr TN X)) :
    Wt Γ (UNION2 X F1 F2) (TAr TN X) :=
  .app _ _ _ _ (typing_wt (typing_UNION X) _) (.app _ _ _ _ (.app _ _ _ _ (typing_wt (typing_TWOF X) _) H1) H2)

/-- Rocq: `Analysis.HowardLowerFam.typing_UNION2`. -/
theorem typing_UNION2 {X : Ty} {F1 F2 : Term} (H1 : Typing [] F1 (TAr TN X)) (H2 : Typing [] F2 (TAr TN X)) :
    Typing [] (UNION2 X F1 F2) (TAr TN X) :=
  .app _ _ _ _ (typing_UNION X) (.app _ _ _ _ (.app _ _ _ _ (typing_TWOF X) H1) H2)

/-- Rocq: `Analysis.HowardLowerFam.tsub_UNION2`. -/
theorem tsub_UNION2 (ρ : Nat → Term) (X : Ty) (F1 F2 : Term) :
    tsub ρ (UNION2 X F1 F2) = app (TAr TN (TAr TN X)) (tsub ρ (UNION X))
      (app (TAr TN X) (app (TAr TN X) (tsub ρ (TWOF X)) (tsub ρ F1)) (tsub ρ F2)) := rfl

/-- Rocq: `Analysis.HowardLowerFam.fvb_UNION2`. -/
theorem fvb_UNION2 {j : Nat} (X : Ty) {F1 F2 : Term} (H1 : fvb j F1) (H2 : fvb j F2) : fvb j (UNION2 X F1 F2) :=
  ⟨typing_fvb (typing_UNION X) j, ⟨⟨typing_fvb (typing_TWOF X) j, H1⟩, H2⟩⟩

/-- Rocq: `Analysis.HowardLowerFam.TWOF_red`. -/
theorem TWOF_red (X : Ty) (F1 F2 : Term) (k : Nat) :
    Star (app TN (app (TAr TN X) (app (TAr TN X) (TWOF X) F1) F2) (num k))
      (match k with
        | 0 => F1
        | _ + 1 => F2) := by
  refine star_trans (star_app_l _ _ (star_app_l _ _ (beta _ _ _ _ _)))
    (star_trans (star_app_l _ _ (star_Lam _ _ _ _ _ _)) (star_trans (star_Lam _ _ _ _ _ _) ?_))
  cases k with
  | zero => exact caseN_0 _ _ _
  | succ k => exact star_trans (caseN_S _ _ _ k) (star_one (.K _ _ _ _ _ _))

/-- Rocq: `Analysis.HowardLowerFam.UNION2_hit1`. -/
theorem UNION2_hit1 (X : Ty) {F1 F2 : Term} (j : Nat) (H1 : Typing [] F1 (TAr TN X))
    (H2 : Typing [] F2 (TAr TN X)) : ∃ n, Star (app TN (UNION2 X F1 F2) (num n)) (app TN F1 (num j)) :=
  let ⟨n, hn⟩ := UNION_hit X 0 j (.app _ _ _ _ (.app _ _ _ _ (typing_TWOF X) H1) H2)
  ⟨n, star_trans hn (star_app_l _ _ (TWOF_red X F1 F2 0))⟩

/-- Rocq: `Analysis.HowardLowerFam.UNION2_hit2`. -/
theorem UNION2_hit2 (X : Ty) {F1 F2 : Term} (j : Nat) (H1 : Typing [] F1 (TAr TN X))
    (H2 : Typing [] F2 (TAr TN X)) : ∃ n, Star (app TN (UNION2 X F1 F2) (num n)) (app TN F2 (num j)) :=
  let ⟨n, hn⟩ := UNION_hit X 1 j (.app _ _ _ _ (.app _ _ _ _ (typing_TWOF X) H1) H2)
  ⟨n, star_trans hn (star_app_l _ _ (TWOF_red X F1 F2 1))⟩

end ConstructiveOrdinals.HowardLower
