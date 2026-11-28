import ConstructiveOrdinals.Analysis.HowardLowerKit
import ConstructiveOrdinals.Bachmann.Cfe

/-!
# Common fixpoints in T_O

Port of `Ordinal/Analysis/HowardLowerCFE.v`.

Bachmann's φ applies, at each node of the index tree, the enumerator
`cfe f I F` of the common fixpoints of the node's components (`F i`), above
the base function `f` (`BachmannCfe`). Here: given a term majorizing `f` and a
family `Fam : N → (O → O)` whose members majorize the components, a closed term
`CFE` majorizes `cfe f I F`.

Only monotonicity of `f` and of the components is used. The terms are made
inflationary by construction (each supremum also contains its argument), so
that a finite composition of components, iterated `k` times, is dominated by one
term of a single sequence.

Lean notes: Rocq's section variables `Φf`, `Fam`, `f`, `F` are explicit
arguments; closedness of terms built from `Φf` is checked by `fvb_tac`.
-/

namespace ConstructiveOrdinals.HowardLower

open Ordinal Bachmann SystemTO Ty Term

/-! ## Semantic domination -/

section domination

variable {f : Ordinal.{0} → Ordinal.{0}} {I : Type} {F : I → Ordinal.{0} → Ordinal.{0}}

/-- Rocq: `Analysis.HowardLowerCFE.GJ`. -/
def GJ (I : Type) (F : I → Ordinal.{0} → Ordinal.{0}) (x : Ordinal.{0}) : Ordinal.{0} :=
  x ⊔ sup fun i => F i x

/-- Rocq: `Analysis.HowardLowerCFE.f'`. -/
def f' (f : Ordinal.{0} → Ordinal.{0}) (x : Ordinal.{0}) : Ordinal.{0} := x ⊔ f x

/-- Rocq: `Analysis.HowardLowerCFE.Hs`. -/
def Hs (f : Ordinal.{0} → Ordinal.{0}) (I : Type) (F : I → Ordinal.{0} → Ordinal.{0}) (k : Nat)
    (x : Ordinal.{0}) : Ordinal.{0} :=
  iterF (GJ I F) (f' f x) k

/-- Rocq: `Analysis.HowardLowerCFE.GJ_mono`. -/
theorem GJ_mono (HF : ∀ i, monotone (F i)) : monotone (GJ I F) := fun x y H =>
  lub_least (le_trans H (lub_le1 _ _))
    (sup_least fun i => le_trans (HF i x y H) (le_trans (sup_le (fun i => F i y) i) (lub_le2 _ _)))

/-- Rocq: `Analysis.HowardLowerCFE.GJ_infl`. -/
theorem GJ_infl (x : Ordinal.{0}) : x ≤ GJ I F x := lub_le1 _ _

/-- Rocq: `Analysis.HowardLowerCFE.GJ_ge`. -/
theorem GJ_ge (i : I) (x : Ordinal.{0}) : F i x ≤ GJ I F x :=
  le_trans (sup_le (fun i => F i x) i) (lub_le2 _ _)

/-- Rocq: `Analysis.HowardLowerCFE.f'_mono`. -/
theorem f'_mono (Hf : monotone f) : monotone (f' f) := fun x y H =>
  lub_least (le_trans H (lub_le1 _ _)) (le_trans (Hf x y H) (lub_le2 _ _))

/-- Rocq: `Analysis.HowardLowerCFE.iter_mono`. -/
theorem iter_mono {h : Ordinal.{0} → Ordinal.{0}} (Hh : monotone h) :
    ∀ k x y, x ≤ y → iterF h x k ≤ iterF h y k
  | 0, _, _, H => H
  | k + 1, x, y, H => Hh _ _ (iter_mono Hh k x y H)

/-- Rocq: `Analysis.HowardLowerCFE.iter_infl`. -/
theorem iter_infl {h : Ordinal.{0} → Ordinal.{0}} (Hh : ∀ x, x ≤ h x) (k : Nat) :
    ∀ k' x, k ≤ k' → iterF h x k ≤ iterF h x k'
  | k', x, Hk => by
    induction Hk with
    | refl => exact le_refl _
    | step _ ih => exact le_trans ih (Hh _)

/-- Rocq: `Analysis.HowardLowerCFE.Hs_mono`. -/
theorem Hs_mono (Hf : monotone f) (HF : ∀ i, monotone (F i)) (k : Nat) : monotone (Hs f I F k) :=
  fun x y H => iter_mono (GJ_mono HF) k _ _ (f'_mono Hf x y H)

/-- Rocq: `Analysis.HowardLowerCFE.Hs_infl`. -/
theorem Hs_infl (k : Nat) (x : Ordinal.{0}) : x ≤ Hs f I F k x :=
  le_trans (lub_le1 _ _) (iter_infl (GJ_infl (I := I) (F := F)) 0 k (f' f x) (Nat.zero_le k))

/-- Rocq: `Analysis.HowardLowerCFE.Hs_index`. -/
theorem Hs_index {k k' : Nat} (x : Ordinal.{0}) (H : k ≤ k') : Hs f I F k x ≤ Hs f I F k' x :=
  iter_infl GJ_infl k k' _ H

/-- Rocq: `Analysis.HowardLowerCFE.comps_le`. -/
theorem comps_le (HF : ∀ i, monotone (F i)) :
    ∀ (L : List I) (x : Ordinal.{0}), comps f I F L x ≤ iterF (GJ I F) (f' f x) L.length
  | [], _ => lub_le2 _ _
  | i :: L, x => le_trans (GJ_ge i _) (GJ_mono HF _ _ (comps_le HF L x))

/-- Rocq: `Analysis.HowardLowerCFE.c1_le`. -/
theorem c1_le (HF : ∀ i, monotone (F i)) (p : I × List I) (x : Ordinal.{0}) :
    c1 f I F p x ≤ Hs f I F (p.2.length + 1) x :=
  le_trans (GJ_ge p.1 _) (GJ_mono HF _ _ (comps_le HF p.2 x))

/-- Rocq: `Analysis.HowardLowerCFE.iter_c1_le_K`. -/
theorem iter_c1_le_K (Hf : monotone f) (HF : ∀ i, monotone (F i)) (p : I × List I) (s : Ordinal.{0})
    {K : Nat} (HK : p.2.length + 1 ≤ K) : ∀ k, iterF (c1 f I F p) s k ≤ iterF (Hs f I F K) s k
  | 0 => le_refl _
  | k + 1 =>
    le_trans (c1_le HF p _) (le_trans (Hs_index _ HK)
      (Hs_mono Hf HF K _ _ (iter_c1_le_K Hf HF p s HK k)))

/-- A composition iterated `k` times is below `(Hs K)^K` for large `K`.
Rocq: `Analysis.HowardLowerCFE.iter_c1_le`. -/
theorem iter_c1_le (Hf : monotone f) (HF : ∀ i, monotone (F i)) (p : I × List I) (s : Ordinal.{0})
    (k : Nat) :
    iterF (c1 f I F p) s k ≤
      iterF (Hs f I F (Nat.max (p.2.length + 1) k)) s (Nat.max (p.2.length + 1) k) :=
  le_trans (iter_c1_le_K Hf HF p s (Nat.le_max_left _ _) k)
    (iter_infl (Hs_infl _) k _ _ (Nat.le_max_right _ _))

end domination

/-- Rocq: `Analysis.HowardLowerCFE.tsub_SupT`. -/
theorem tsub_SupT (ρ : Nat → Term) (F : Term) : tsub ρ (SupT F) = SupT (tsub ρ F) := rfl

/-- Rocq: `Analysis.HowardLowerCFE.tsub_Kt`. -/
theorem tsub_Kt (ρ : Nat → Term) (T A : Ty) (M : Term) : tsub ρ (Kt T A M) = Kt T A (tsub ρ M) := rfl

/-! ## Heights of suprema and iterations -/

/-- Every branch of a supremum is below it. Rocq: `Analysis.HowardLowerCFE.Sup_branch`. -/
theorem Sup_branch {Λ : Term} (k : Nat) {M : Term} (HΛ : Typing [] Λ (TAr TN TO))
    (Hs : Star (app TN Λ (num k)) M) : term_height M < term_height (SupT Λ) := by
  rw [term_height_star Hs (.app _ _ _ _ HΛ (typing_num [] k))]
  exact term_height_Sup_lt _ k HΛ

/-- Rocq: `Analysis.HowardLowerCFE.Sup_branch_le`. -/
theorem Sup_branch_le {Λ : Term} (k : Nat) {M : Term} (HΛ : Typing [] Λ (TAr TN TO))
    (Hs : Star (app TN Λ (num k)) M) : term_height M ≤ term_height (SupT Λ) :=
  le_of_lt (Sup_branch k HΛ Hs)

/-- Rocq: `Analysis.HowardLowerCFE.iterN_ge`. -/
theorem iterN_ge {Ψ : Term} {G : Ordinal.{0} → Ordinal.{0}} (HM : Maj Ψ G) (HG : monotone G) :
    ∀ k s, Typing [] s TO → iterF G (term_height s) k ≤ term_height (iterN TO (num k) Ψ s)
  | 0, s, Hs => by
    rw [← term_height_star (iterN_0 TO Ψ s) (typing_iterN (typing_num [] 0) HM.1 Hs)]
    exact le_refl _
  | k + 1, s, Hs => by
    have Hk : Typing [] (iterN TO (num k) Ψ s) TO := typing_iterN (typing_num [] k) HM.1 Hs
    rw [← term_height_star (iterN_S TO Ψ s k) (typing_iterN (typing_num [] (k + 1)) HM.1 Hs)]
    exact le_trans (HG _ _ (iterN_ge HM HG k s Hs)) (Maj_app HM Hk)

/-! ## The terms -/

/-- The type of families. Rocq: `Analysis.HowardLowerCFE.FT`. -/
def FT : Ty := TAr TN (TAr TO TO)

/-- Rocq: `Analysis.HowardLowerCFE.Sfam`. -/
def Sfam (b u : Term) : Term :=
  app (TAr TN TO) (app (TAr TN (TAr TO TO)) (Sc TN TO TO) b) (Kt TO TN u)

/-- Rocq: `Analysis.HowardLowerCFE.wt_Sfam`. -/
theorem wt_Sfam {Γ : Nat → Ty} {b u : Term} (Hb : Wt Γ b FT) (Hu : Wt Γ u TO) : Wt Γ (Sfam b u) (TAr TN TO) :=
  .app _ _ _ _ (.app _ _ _ _ (.S _ _ _) Hb) (wt_Kt _ Hu)

/-- Rocq: `Analysis.HowardLowerCFE.tsub_Sfam`. -/
theorem tsub_Sfam (ρ : Nat → Term) (b u : Term) : tsub ρ (Sfam b u) = Sfam (tsub ρ b) (tsub ρ u) := rfl

/-- Rocq: `Analysis.HowardLowerCFE.fvb_Sfam`. -/
theorem fvb_Sfam {j : Nat} {b u : Term} (Hb : fvb j b) (Hu : fvb j u) : fvb j (Sfam b u) :=
  ⟨⟨trivial, Hb⟩, ⟨trivial, Hu⟩⟩

/-- Rocq: `Analysis.HowardLowerCFE.Sfam_red`. -/
theorem Sfam_red (b u : Term) (n : Nat) : Star (app TN (Sfam b u) (num n)) (app TO (app TN b (num n)) u) :=
  .step _ _ _ (.S _ _ _ _ _ _ _ _ _) (star_app_r _ _ (star_one (.K _ _ _ _ _ _)))

/-- Closedness of terms built from closed pieces. -/
macro "fvb_tac" : tactic => `(tactic| repeat (first
  | exact typing_fvb (by assumption) _
  | apply fvb_lam_at
  | (show _ < _; decide)
  | refine ⟨?_, ?_⟩
  | exact trivial))

theorem lt_three_cases : ∀ {i : Nat}, i < 3 → i = 0 ∨ i = 1 ∨ i = 2
  | 0, _ => .inl rfl
  | 1, _ => .inr (.inl rfl)
  | 2, _ => .inr (.inr rfl)
  | _ + 3, h => absurd (Nat.le_of_lt_succ (Nat.le_of_lt_succ (Nat.le_of_lt_succ h))) (Nat.not_succ_le_zero _)

/-- Reduction of a closed term applied to two arguments. Rocq: `Analysis.HowardLowerCFE.beta2`. -/
theorem beta2 (A B : Ty) (M : Term) (X Y : Ty) (a b : Term) :
    Star (app Y (app X (Lam A [] (Lam B [A] M)) a) b) (tsub (ins 0 b (ins 0 a var)) M) :=
  star_trans (star_app_l _ _ (beta _ _ _ _ _)) (star_Lam _ _ _ _ _ _)

/-- Rocq: `Analysis.HowardLowerCFE.beta3`. -/
theorem beta3 (A B C : Ty) (M : Term) (X Y Z : Ty) (a b c : Term) :
    Star (app Z (app Y (app X (Lam A [] (Lam B [A] (Lam C [B, A] M))) a) b) c)
      (tsub (ins 0 c (ins 0 b (ins 0 a var))) M) :=
  star_trans (star_app_l _ _ (star_app_l _ _ (beta _ _ _ _ _)))
    (star_trans (star_app_l _ _ (star_Lam _ _ _ _ _ _)) (star_Lam _ _ _ _ _ _))

section CFE

variable (Φf : Term)

/-- `x ⊔ Φf x`, as `Sup (0 ↦ x ; _ ↦ Φf x)`. Rocq: `Analysis.HowardLowerCFE.PHI1`. -/
def PHI1 : Term :=
  Lam TO [] (SupT (Lam TN [TO] (caseN TO (var 0) (var 1) (Kt TO TN (app TO Φf (var 1))))))

/-- `J Fam u = Sup (0 ↦ u ; n+1 ↦ Fam n u)`. Rocq: `Analysis.HowardLowerCFE.JJ`. -/
def JJ : Term :=
  Lam FT [] (Lam TO [FT] (SupT (Lam TN [TO, FT] (caseN TO (var 0) (var 1) (Sfam (var 2) (var 1))))))

/-- `HF Fam k x = (J Fam)^k (PHI1 x)`. Rocq: `Analysis.HowardLowerCFE.HF`. -/
def HF : Term :=
  Lam FT [] (Lam TN [FT] (Lam TO [TN, FT] (iterN TO (var 1) (app FT JJ (var 2)) (app TO (PHI1 Φf) (var 0)))))

/-- `ITER2 Fam k s = (HF Fam k)^k s`. Rocq: `Analysis.HowardLowerCFE.ITER2`. -/
def ITER2 : Term :=
  Lam FT [] (Lam TN [FT] (Lam TO [TN, FT]
    (iterN TO (var 1) (app TN (app FT (HF Φf) (var 2)) (var 1)) (var 0))))

/-- `BODY Fam x s = Sup (0 ↦ PHI1 x ; k+1 ↦ ITER2 Fam k s)`. Rocq: `Analysis.HowardLowerCFE.BODY`. -/
def BODY : Term :=
  Lam FT [] (Lam TO [FT] (Lam TO [TO, FT] (SupT (Lam TN [TO, TO, FT]
    (caseN TO (var 0) (app TO (PHI1 Φf) (var 2)) (Sfam (app FT (ITER2 Φf) (var 3)) (var 1)))))))

/-- Rocq: `Analysis.HowardLowerCFE.STEPC`. -/
def STEPC : Term :=
  Lam FT [] (Lam (TAr TN TO) [FT] (Lam (TAr TN TO) [TAr TN TO, FT]
    (app TO (app TO (app FT (BODY Φf) (var 2)) (SupT (var 1))) (SupT (var 0)))))

/-- Rocq: `Analysis.HowardLowerCFE.CFE`. -/
def CFE : Term :=
  Lam FT [] (Lam TO [FT] (roapp TO (var 0) (app TO (app TO (app FT (BODY Φf) (var 1)) ZOc) ZOc)
    (app FT (STEPC Φf) (var 1))))

variable {Φf}

/-! ### Typing -/

/-- Rocq: `Analysis.HowardLowerCFE.typing_PHI1`. -/
theorem typing_PHI1 (HΦf : Typing [] Φf (TAr TO TO)) : Typing [] (PHI1 Φf) (TAr TO TO) :=
  typing_of_wt (wt_Lam (wt_SupT (wt_Lam (wt_caseN (wt_var' rfl) (wt_var' rfl)
    (wt_Kt _ (.app _ _ _ _ (typing_wt HΦf _) (wt_var' rfl))))))) (by unfold PHI1; fvb_tac)

/-- Rocq: `Analysis.HowardLowerCFE.typing_JJ`. -/
theorem typing_JJ : Typing [] JJ (TAr FT (TAr TO TO)) :=
  typing_of_wt (wt_Lam (wt_Lam (wt_SupT (wt_Lam (wt_caseN (wt_var' rfl) (wt_var' rfl)
    (wt_Sfam (wt_var' rfl) (wt_var' rfl))))))) (by decide)

/-- Rocq: `Analysis.HowardLowerCFE.typing_HF`. -/
theorem typing_HF (HΦf : Typing [] Φf (TAr TO TO)) : Typing [] (HF Φf) (TAr FT (TAr TN (TAr TO TO))) :=
  have H1 := typing_PHI1 HΦf
  have H2 := typing_JJ
  typing_of_wt (wt_Lam (wt_Lam (wt_Lam (wt_iterN (wt_var' rfl)
    (.app _ _ _ _ (typing_wt H2 _) (wt_var' rfl)) (.app _ _ _ _ (typing_wt H1 _) (wt_var' rfl))))))
    (by unfold HF; fvb_tac)

/-- Rocq: `Analysis.HowardLowerCFE.typing_ITER2`. -/
theorem typing_ITER2 (HΦf : Typing [] Φf (TAr TO TO)) : Typing [] (ITER2 Φf) (TAr FT (TAr TN (TAr TO TO))) :=
  have H1 := typing_HF HΦf
  typing_of_wt (wt_Lam (wt_Lam (wt_Lam (wt_iterN (wt_var' rfl)
    (.app _ _ _ _ (.app _ _ _ _ (typing_wt H1 _) (wt_var' rfl)) (wt_var' rfl)) (wt_var' rfl)))))
    (by unfold ITER2; fvb_tac)

/-- Rocq: `Analysis.HowardLowerCFE.typing_BODY`. -/
theorem typing_BODY (HΦf : Typing [] Φf (TAr TO TO)) : Typing [] (BODY Φf) (TAr FT (TAr TO (TAr TO TO))) :=
  have H1 := typing_PHI1 HΦf
  have H2 := typing_ITER2 HΦf
  typing_of_wt (wt_Lam (wt_Lam (wt_Lam (wt_SupT (wt_Lam (wt_caseN (wt_var' rfl)
    (.app _ _ _ _ (typing_wt H1 _) (wt_var' rfl))
    (wt_Sfam (.app _ _ _ _ (typing_wt H2 _) (wt_var' rfl)) (wt_var' rfl))))))))
    (by unfold BODY; fvb_tac)

/-- Rocq: `Analysis.HowardLowerCFE.typing_STEPC`. -/
theorem typing_STEPC (HΦf : Typing [] Φf (TAr TO TO)) : Typing [] (STEPC Φf) (TAr FT (GO TO)) :=
  have H1 := typing_BODY HΦf
  typing_of_wt (wt_Lam (wt_Lam (wt_Lam (.app _ _ _ _ (.app _ _ _ _ (.app _ _ _ _ (typing_wt H1 _)
    (wt_var' rfl)) (wt_SupT (wt_var' rfl))) (wt_SupT (wt_var' rfl))))))
    (by unfold STEPC; fvb_tac)

/-- Rocq: `Analysis.HowardLowerCFE.typing_CFE`. -/
theorem typing_CFE (HΦf : Typing [] Φf (TAr TO TO)) : Typing [] (CFE Φf) (TAr FT (TAr TO TO)) :=
  have H1 := typing_BODY HΦf
  have H2 := typing_STEPC HΦf
  typing_of_wt (wt_Lam (wt_Lam (wt_roapp (wt_var' rfl)
    (.app _ _ _ _ (.app _ _ _ _ (.app _ _ _ _ (typing_wt H1 _) (wt_var' rfl)) .ZO) .ZO)
    (.app _ _ _ _ (typing_wt H2 _) (wt_var' rfl)))))
    (by unfold CFE; fvb_tac)

/-! ### Reductions

Substitutions are never pushed into the closed constants by conversion: the
constants are rewritten with `typing_closed`. -/

/-- Rocq: `Analysis.HowardLowerCFE.ΛPHI1`. -/
def ΛPHI1 (Φf x : Term) : Term :=
  tsub (ins 0 x var) (Lam TN [TO] (caseN TO (var 0) (var 1) (Kt TO TN (app TO Φf (var 1)))))

/-- Rocq: `Analysis.HowardLowerCFE.typing_ΛPHI1`. -/
theorem typing_ΛPHI1 (HΦf : Typing [] Φf (TAr TO TO)) {x : Term} (Hx : Typing [] x TO) :
    Typing [] (ΛPHI1 Φf x) (TAr TN TO) :=
  typing_inst [TO] (wt_Lam (wt_caseN (wt_var' rfl) (wt_var' rfl)
    (wt_Kt _ (.app _ _ _ _ (typing_wt HΦf _) (wt_var' rfl))))) (by fvb_tac)
    (fun i hi => by rw [lt_one_eq hi]; exact Hx)

/-- Rocq: `Analysis.HowardLowerCFE.PHI1_red`. -/
theorem PHI1_red (Φf x : Term) : Star (app TO (PHI1 Φf) x) (SupT (ΛPHI1 Φf x)) := beta _ _ _ _ _

/-- Rocq: `Analysis.HowardLowerCFE.ΛJJ`. -/
def ΛJJ (Fam u : Term) : Term :=
  tsub (ins 0 u (ins 0 Fam var)) (Lam TN [TO, FT] (caseN TO (var 0) (var 1) (Sfam (var 2) (var 1))))

/-- Rocq: `Analysis.HowardLowerCFE.typing_ΛJJ`. -/
theorem typing_ΛJJ {Fam u : Term} (HFam : Typing [] Fam FT) (Hu : Typing [] u TO) :
    Typing [] (ΛJJ Fam u) (TAr TN TO) :=
  typing_inst [TO, FT] (wt_Lam (wt_caseN (wt_var' rfl) (wt_var' rfl) (wt_Sfam (wt_var' rfl) (wt_var' rfl))))
    (by decide) (fun i hi => by rcases lt_two_cases hi with rfl | rfl; exact Hu; exact HFam)

/-- Rocq: `Analysis.HowardLowerCFE.JJ_red`. -/
theorem JJ_red (Fam u : Term) : Star (app TO (app FT JJ Fam) u) (SupT (ΛJJ Fam u)) := beta2 _ _ _ _ _ _ _

/-- Rocq: `Analysis.HowardLowerCFE.HF_red`. -/
theorem HF_red (HΦf : Typing [] Φf (TAr TO TO)) (Fam : Term) (k : Nat) (x : Term) :
    Star (app TO (app TN (app FT (HF Φf) Fam) (num k)) x)
      (iterN TO (num k) (app FT JJ Fam) (app TO (PHI1 Φf) x)) := by
  have h := beta3 FT TN TO (iterN TO (var 1) (app FT JJ (var 2)) (app TO (PHI1 Φf) (var 0))) FT TN TO Fam (num k) x
  have e : tsub (ins 0 x (ins 0 (num k) (ins 0 Fam var))) (iterN TO (var 1) (app FT JJ (var 2))
      (app TO (PHI1 Φf) (var 0))) = iterN TO (num k) (app FT JJ Fam) (app TO (PHI1 Φf) x) := by
    show iterN TO _ (app FT (tsub _ JJ) _) (app TO (tsub _ (PHI1 Φf)) _) = _
    rw [typing_closed typing_JJ, typing_closed (typing_PHI1 HΦf)]; rfl
  rw [e] at h
  exact h

/-- Rocq: `Analysis.HowardLowerCFE.ITER2_red`. -/
theorem ITER2_red (HΦf : Typing [] Φf (TAr TO TO)) (Fam : Term) (k : Nat) (s : Term) :
    Star (app TO (app TN (app FT (ITER2 Φf) Fam) (num k)) s)
      (iterN TO (num k) (app TN (app FT (HF Φf) Fam) (num k)) s) := by
  have h := beta3 FT TN TO (iterN TO (var 1) (app TN (app FT (HF Φf) (var 2)) (var 1)) (var 0)) FT TN TO
    Fam (num k) s
  have e : tsub (ins 0 s (ins 0 (num k) (ins 0 Fam var))) (iterN TO (var 1)
      (app TN (app FT (HF Φf) (var 2)) (var 1)) (var 0)) =
      iterN TO (num k) (app TN (app FT (HF Φf) Fam) (num k)) s := by
    show iterN TO _ (app TN (app FT (tsub _ (HF Φf)) _) _) _ = _
    rw [typing_closed (typing_HF HΦf)]; rfl
  rw [e] at h
  exact h

/-- Rocq: `Analysis.HowardLowerCFE.ΛBODY`. -/
def ΛBODY (Φf Fam x s : Term) : Term :=
  tsub (ins 0 s (ins 0 x (ins 0 Fam var))) (Lam TN [TO, TO, FT]
    (caseN TO (var 0) (app TO (PHI1 Φf) (var 2)) (Sfam (app FT (ITER2 Φf) (var 3)) (var 1))))

/-- Rocq: `Analysis.HowardLowerCFE.typing_ΛBODY`. -/
theorem typing_ΛBODY (HΦf : Typing [] Φf (TAr TO TO)) {Fam x s : Term} (HFam : Typing [] Fam FT)
    (Hx : Typing [] x TO) (Hs : Typing [] s TO) : Typing [] (ΛBODY Φf Fam x s) (TAr TN TO) := by
  have H1 := typing_PHI1 HΦf
  have H2 := typing_ITER2 HΦf
  refine typing_inst [TO, TO, FT] (wt_Lam (wt_caseN (wt_var' rfl)
    (.app _ _ _ _ (typing_wt H1 _) (wt_var' rfl))
    (wt_Sfam (.app _ _ _ _ (typing_wt H2 _) (wt_var' rfl)) (wt_var' rfl)))) (by fvb_tac) ?_
  intro i hi
  rcases lt_three_cases hi with rfl | rfl | rfl
  · exact Hs
  · exact Hx
  · exact HFam

/-- Rocq: `Analysis.HowardLowerCFE.BODY_red`. -/
theorem BODY_red (Φf Fam x s : Term) :
    Star (app TO (app TO (app FT (BODY Φf) Fam) x) s) (SupT (ΛBODY Φf Fam x s)) :=
  beta3 _ _ _ _ _ _ _ _ _ _

/-- Rocq: `Analysis.HowardLowerCFE.BASEC`. -/
def BASEC (Φf Fam : Term) : Term := app TO (app TO (app FT (BODY Φf) Fam) ZOc) ZOc

/-- Rocq: `Analysis.HowardLowerCFE.CFE_red`. -/
theorem CFE_red (HΦf : Typing [] Φf (TAr TO TO)) (Fam u : Term) :
    Star (app TO (app FT (CFE Φf) Fam) u) (roapp TO u (BASEC Φf Fam) (app FT (STEPC Φf) Fam)) := by
  have h := beta2 FT TO (roapp TO (var 0) (app TO (app TO (app FT (BODY Φf) (var 1)) ZOc) ZOc)
    (app FT (STEPC Φf) (var 1))) FT TO Fam u
  have e : tsub (ins 0 u (ins 0 Fam var)) (roapp TO (var 0) (app TO (app TO (app FT (BODY Φf) (var 1)) ZOc) ZOc)
      (app FT (STEPC Φf) (var 1))) = roapp TO u (BASEC Φf Fam) (app FT (STEPC Φf) Fam) := by
    show roapp TO _ (app TO (app TO (app FT (tsub _ (BODY Φf)) _) _) _) (app FT (tsub _ (STEPC Φf)) _) = _
    rw [typing_closed (typing_BODY HΦf), typing_closed (typing_STEPC HΦf)]; rfl
  rw [e] at h
  exact h

/-- Rocq: `Analysis.HowardLowerCFE.STEPC_red`. -/
theorem STEPC_red (HΦf : Typing [] Φf (TAr TO TO)) (Fam g r : Term) :
    Star (app (TAr TN TO) (app (TAr TN TO) (app FT (STEPC Φf) Fam) g) r)
      (app TO (app TO (app FT (BODY Φf) Fam) (SupT g)) (SupT r)) := by
  have h := beta3 FT (TAr TN TO) (TAr TN TO)
    (app TO (app TO (app FT (BODY Φf) (var 2)) (SupT (var 1))) (SupT (var 0))) FT (TAr TN TO) (TAr TN TO) Fam g r
  have e : tsub (ins 0 r (ins 0 g (ins 0 Fam var)))
      (app TO (app TO (app FT (BODY Φf) (var 2)) (SupT (var 1))) (SupT (var 0))) =
      app TO (app TO (app FT (BODY Φf) Fam) (SupT g)) (SupT r) := by
    show app TO (app TO (app FT (tsub _ (BODY Φf)) _) _) _ = _
    rw [typing_closed (typing_BODY HΦf)]; rfl
  rw [e] at h
  exact h

/-! ### Heights -/

section heights

variable {Fam : Term} {f : Ordinal.{0} → Ordinal.{0}} {I : Type} {F : I → Ordinal.{0} → Ordinal.{0}}

/-- Rocq: `Analysis.HowardLowerCFE.typing_BASEC`. -/
theorem typing_BASEC (HΦf : Typing [] Φf (TAr TO TO)) (HFam : Typing [] Fam FT) :
    Typing [] (BASEC Φf Fam) TO :=
  .app _ _ _ _ (.app _ _ _ _ (.app _ _ _ _ (typing_BODY HΦf) HFam) .ZO) .ZO

/-- Rocq: `Analysis.HowardLowerCFE.typing_STEPCi`. -/
theorem typing_STEPCi (HΦf : Typing [] Φf (TAr TO TO)) (HFam : Typing [] Fam FT) :
    Typing [] (app FT (STEPC Φf) Fam) (GO TO) :=
  .app _ _ _ _ (typing_STEPC HΦf) HFam

/-- Rocq: `Analysis.HowardLowerCFE.PHI1_ge`. -/
theorem PHI1_ge (HΦf : Typing [] Φf (TAr TO TO)) (HMf : Maj Φf f) {x : Term} (Hx : Typing [] x TO) :
    f' f (term_height x) ≤ term_height (app TO (PHI1 Φf) x) := by
  rw [← term_height_star (PHI1_red Φf x) (.app _ _ _ _ (typing_PHI1 HΦf) Hx)]
  have HΛ := typing_ΛPHI1 HΦf Hx
  refine lub_least (Sup_branch_le 0 HΛ (star_trans (star_Lam _ _ _ _ _ _) (caseN_0 _ _ _))) ?_
  refine le_trans (Maj_app HMf Hx) (Sup_branch_le 1 HΛ ?_)
  have h := star_Lam TN [TO] (caseN TO (var 0) (var 1) (Kt TO TN (app TO Φf (var 1)))) (ins 0 x var) TN (num 1)
  have e : tsub (ins 0 (num 1) (ins 0 x var)) (caseN TO (var 0) (var 1) (Kt TO TN (app TO Φf (var 1)))) =
      caseN TO (num 1) x (Kt TO TN (app TO Φf x)) := by
    show caseN TO _ _ (Kt TO TN (app TO (tsub _ Φf) _)) = _
    rw [typing_closed HΦf]; rfl
  rw [e] at h
  exact star_trans h (star_trans (caseN_S _ _ _ 0) (star_one (.K _ _ _ _ _ _)))

/-- Rocq: `Analysis.HowardLowerCFE.JJ_ge`. -/
theorem JJ_ge (HFam : Typing [] Fam FT) (Hcov : ∀ i, ∃ n, Maj (app TN Fam (num n)) (F i)) {u : Term}
    (Hu : Typing [] u TO) : GJ I F (term_height u) ≤ term_height (app TO (app FT JJ Fam) u) := by
  rw [← term_height_star (JJ_red Fam u) (.app _ _ _ _ (.app _ _ _ _ typing_JJ HFam) Hu)]
  have HΛ := typing_ΛJJ HFam Hu
  refine lub_least (Sup_branch_le 0 HΛ (star_trans (star_Lam _ _ _ _ _ _) (caseN_0 _ _ _)))
    (sup_least fun i => ?_)
  obtain ⟨n, Hn⟩ := Hcov i
  exact le_trans (Maj_app Hn Hu) (Sup_branch_le (n + 1) HΛ
    (star_trans (star_Lam _ _ _ _ _ _) (star_trans (caseN_S _ _ _ n) (Sfam_red _ _ n))))

/-- Rocq: `Analysis.HowardLowerCFE.Maj_JJ`. -/
theorem Maj_JJ (HFam : Typing [] Fam FT) (Hcov : ∀ i, ∃ n, Maj (app TN Fam (num n)) (F i)) :
    Maj (app FT JJ Fam) (GJ I F) :=
  ⟨.app _ _ _ _ typing_JJ HFam, fun _ Hu => JJ_ge HFam Hcov Hu⟩

/-- Rocq: `Analysis.HowardLowerCFE.Maj_HF`. -/
theorem Maj_HF (HΦf : Typing [] Φf (TAr TO TO)) (HFam : Typing [] Fam FT) (HMf : Maj Φf f)
    (HFmono : ∀ i, monotone (F i)) (Hcov : ∀ i, ∃ n, Maj (app TN Fam (num n)) (F i)) (k : Nat) :
    Maj (app TN (app FT (HF Φf) Fam) (num k)) (Hs f I F k) := by
  refine ⟨.app _ _ _ _ (.app _ _ _ _ (typing_HF HΦf) HFam) (typing_num [] k), fun x Hx => ?_⟩
  rw [← term_height_star (HF_red HΦf Fam k x)
    (.app _ _ _ _ (.app _ _ _ _ (.app _ _ _ _ (typing_HF HΦf) HFam) (typing_num [] k)) Hx)]
  exact le_trans (iter_mono (GJ_mono HFmono) k _ _ (PHI1_ge HΦf HMf Hx))
    (iterN_ge (Maj_JJ HFam Hcov) (GJ_mono HFmono) k _ (.app _ _ _ _ (typing_PHI1 HΦf) Hx))

/-- Rocq: `Analysis.HowardLowerCFE.ITER2_ge`. -/
theorem ITER2_ge (HΦf : Typing [] Φf (TAr TO TO)) (HFam : Typing [] Fam FT) (Hf : monotone f)
    (HMf : Maj Φf f) (HFmono : ∀ i, monotone (F i)) (Hcov : ∀ i, ∃ n, Maj (app TN Fam (num n)) (F i))
    (k : Nat) {s : Term} (Hs0 : Typing [] s TO) :
    iterF (Hs f I F k) (term_height s) k ≤ term_height (app TO (app TN (app FT (ITER2 Φf) Fam) (num k)) s) := by
  rw [← term_height_star (ITER2_red HΦf Fam k s)
    (.app _ _ _ _ (.app _ _ _ _ (.app _ _ _ _ (typing_ITER2 HΦf) HFam) (typing_num [] k)) Hs0)]
  exact iterN_ge (Maj_HF HΦf HFam HMf HFmono Hcov k) (Hs_mono Hf HFmono k) k s Hs0

/-- Rocq: `Analysis.HowardLowerCFE.BODY_ge`. -/
theorem BODY_ge (HΦf : Typing [] Φf (TAr TO TO)) (HFam : Typing [] Fam FT) (Hf : monotone f)
    (HMf : Maj Φf f) (HFmono : ∀ i, monotone (F i)) (Hcov : ∀ i, ∃ n, Maj (app TN Fam (num n)) (F i))
    {x s : Term} (Hx : Typing [] x TO) (Hs0 : Typing [] s TO) :
    f' f (term_height x) ≤ term_height (app TO (app TO (app FT (BODY Φf) Fam) x) s) ∧
      ∀ k, iterF (Hs f I F k) (term_height s) k ≤ term_height (app TO (app TO (app FT (BODY Φf) Fam) x) s) := by
  rw [← term_height_star (BODY_red Φf Fam x s)
    (.app _ _ _ _ (.app _ _ _ _ (.app _ _ _ _ (typing_BODY HΦf) HFam) Hx) Hs0)]
  have HΛ := typing_ΛBODY HΦf HFam Hx Hs0
  have h0 := star_Lam TN [TO, TO, FT]
      (caseN TO (var 0) (app TO (PHI1 Φf) (var 2)) (Sfam (app FT (ITER2 Φf) (var 3)) (var 1)))
      (ins 0 s (ins 0 x (ins 0 Fam var))) TN (num 0)
  have e0 : tsub (ins 0 (num 0) (ins 0 s (ins 0 x (ins 0 Fam var))))
      (caseN TO (var 0) (app TO (PHI1 Φf) (var 2)) (Sfam (app FT (ITER2 Φf) (var 3)) (var 1))) =
      caseN TO (num 0) (app TO (PHI1 Φf) x) (Sfam (app FT (ITER2 Φf) Fam) s) := by
    show caseN TO _ (app TO (tsub _ (PHI1 Φf)) _) (Sfam (app FT (tsub _ (ITER2 Φf)) _) _) = _
    rw [typing_closed (typing_PHI1 HΦf), typing_closed (typing_ITER2 HΦf)]; rfl
  rw [e0] at h0
  refine ⟨le_trans (PHI1_ge HΦf HMf Hx) (Sup_branch_le 0 HΛ (star_trans h0 (caseN_0 _ _ _))),
    fun k => le_trans (ITER2_ge HΦf HFam Hf HMf HFmono Hcov k Hs0) (Sup_branch_le (k + 1) HΛ ?_)⟩
  have h := star_Lam TN [TO, TO, FT]
      (caseN TO (var 0) (app TO (PHI1 Φf) (var 2)) (Sfam (app FT (ITER2 Φf) (var 3)) (var 1)))
      (ins 0 s (ins 0 x (ins 0 Fam var))) TN (num (k + 1))
  have e : tsub (ins 0 (num (k + 1)) (ins 0 s (ins 0 x (ins 0 Fam var))))
      (caseN TO (var 0) (app TO (PHI1 Φf) (var 2)) (Sfam (app FT (ITER2 Φf) (var 3)) (var 1))) =
      caseN TO (num (k + 1)) (app TO (PHI1 Φf) x) (Sfam (app FT (ITER2 Φf) Fam) s) := by
    show caseN TO _ (app TO (tsub _ (PHI1 Φf)) _) (Sfam (app FT (tsub _ (ITER2 Φf)) _) _) = _
    rw [typing_closed (typing_PHI1 HΦf), typing_closed (typing_ITER2 HΦf)]; rfl
  rw [e] at h
  exact star_trans h (star_trans (caseN_S _ _ _ k) (Sfam_red _ _ k))

/-- The enumerator, at an ordinal below the arguments of `BODY`.
Rocq: `Analysis.HowardLowerCFE.cfe_le_BODY`. -/
theorem cfe_le_BODY (HΦf : Typing [] Φf (TAr TO TO)) (HFam : Typing [] Fam FT) (Hf : monotone f)
    (HMf : Maj Φf f) (HFmono : ∀ i, monotone (F i)) (Hcov : ∀ i, ∃ n, Maj (app TN Fam (num n)) (F i))
    (Y : Type) (h : Y → Ordinal.{0}) {x s : Term} (Hx : Typing [] x TO) (Hs0 : Typing [] s TO)
    (Hy : Ordinal.mk Y h ≤ term_height x) (Hst : lim (fun j => cfe f I F (h j)) ≤ term_height s) :
    cfe f I F (Ordinal.mk Y h) ≤ term_height (app TO (app TO (app FT (BODY Φf) Fam) x) s) := by
  obtain ⟨H0, Hk⟩ := BODY_ge HΦf HFam Hf HMf HFmono Hcov Hx Hs0
  rw [cfe_unroll]
  refine sup_least fun o => ?_
  match o with
  | some p =>
    refine sup_least fun k => ?_
    exact le_trans (iter_c1_le Hf HFmono p _ k.down)
      (le_trans (iter_mono (Hs_mono Hf HFmono _) _ _ _ Hst) (Hk _))
  | none => exact le_trans (le_trans (Hf _ _ Hy) (lub_le2 _ _)) H0

/-- Rocq: `Analysis.HowardLowerCFE.Maj_CFE`. -/
theorem Maj_CFE (HΦf : Typing [] Φf (TAr TO TO)) (HFam : Typing [] Fam FT) (Hf : monotone f)
    (HMf : Maj Φf f) (HFmono : ∀ i, monotone (F i)) (Hcov : ∀ i, ∃ n, Maj (app TN Fam (num n)) (F i)) :
    Maj (app FT (CFE Φf) Fam) (cfe f I F) := by
  have HB := typing_BASEC HΦf HFam
  have HS := typing_STEPCi HΦf HFam
  refine ⟨.app _ _ _ _ (typing_CFE HΦf) HFam, fun u Hu => ?_⟩
  rw [← term_height_star (CFE_red HΦf Fam u) (.app _ _ _ _ (.app _ _ _ _ (typing_CFE HΦf) HFam) Hu)]
  revert u
  refine O_ind _ ?_ ?_ ?_
  · intro u u' Hs Hu IH
    rw [← term_height_star Hs Hu, ← term_height_star (roapp_star TO _ _ Hs) (typing_roapp Hu HB HS)]
    exact IH
  · rw [term_height_ZO, ← term_height_star (roapp_ZO TO _ _) (typing_roapp .ZO HB HS)]
    exact cfe_le_BODY HΦf HFam Hf HMf HFmono Hcov PEmpty PEmpty.elim .ZO .ZO
      (by rw [term_height_ZO]; exact le_refl _) (limit_least fun i => PEmpty.elim i)
  · intro G HG IH
    let r := rfapp TO G (BASEC Φf Fam) (app FT (STEPC Φf) Fam)
    have Hr : Typing [] r (TAr TN TO) := typing_rfapp HG HB HS
    have Hred : Star (roapp TO (SupT G) (BASEC Φf Fam) (app FT (STEPC Φf) Fam))
        (app TO (app TO (app FT (BODY Φf) Fam) (SupT G)) (SupT r)) :=
      star_trans (roapp_Sup _ _ _ _) (STEPC_red HΦf Fam G r)
    rw [← term_height_star Hred (typing_roapp (typing_SupT HG) HB HS)]
    refine le_trans (cfe_monotone_gen f I F Hf (fun i => HFmono i) _ _ (term_height_Sup _ HG).le) ?_
    refine cfe_le_BODY HΦf HFam Hf HMf HFmono Hcov Nat _ (typing_SupT HG) (typing_SupT Hr)
      (term_height_Sup _ HG).ge (le_trans ?_ (term_height_Sup _ Hr).ge)
    refine ord_nat_mono _ _ fun n => ?_
    rw [← term_height_star (rfapp_num TO G (BASEC Φf Fam) (app FT (STEPC Φf) Fam) n)
      (.app _ _ _ _ Hr (typing_num [] n))]
    exact IH n

end heights

end CFE

end ConstructiveOrdinals.HowardLower
