import ConstructiveOrdinals.Analysis.HowardLowerCFE
import ConstructiveOrdinals.Bachmann.Enumeration
import ConstructiveOrdinals.Bachmann.Facts

/-!
# First checkpoint of the lower bound: Veblen's hierarchy and Γ₀

Port of `Ordinal/Analysis/HowardLowerVeblen.v`.

Bachmann's φ at an index `embed α` (a countable index, no Ω-families) is
Veblen's hierarchy. For a closed tree `t`, the term `VEB t` majorizes
`φ_{embed (height t)}`, by recursion on `t` with the common-fixpoint term
`CFE` at each node. The index `Ω` has one Ω-family, `ξ ↦ φ_{embed ξ}(0)`,
majorized by `u ↦ VEB u 0`; so `CFE` majorizes `φ_Ω`, and `φ_Ω(0)` (which is
Γ₀) is below the heights of closed terms.
-/

namespace ConstructiveOrdinals.HowardLower

open Ordinal Bachmann SystemTO Ty Term

/-- Rocq: `Analysis.HowardLowerVeblen.Maj_star`. -/
theorem Maj_star {Φ Φ' : Term} {G : Ordinal.{0} → Ordinal.{0}} (Hs : Star Φ Φ') (HT : Typing [] Φ (TAr TO TO))
    (HM : Maj Φ' G) : Maj Φ G :=
  ⟨HT, fun u Hu => by
    rw [← term_height_star (star_app_l _ _ Hs) (.app _ _ _ _ HT Hu)]
    exact HM.2 u Hu⟩

/-- Rocq: `Analysis.HowardLowerVeblen.powOmega_monotone'`. -/
theorem powOmega_monotone' : monotone powOmega := fun _ _ h => Ordinal.powOmega_monotone h

/-- Rocq: `Analysis.HowardLowerVeblen.bphi_monotone`. -/
theorem bphi_monotone (T : BOrd.{0}) (H : BFam T) : monotone (bphi powOmega T) :=
  (bphi_mono_index powOmega HowardLower.powOmega_monotone' T H).1

/-! ## Veblen's hierarchy -/

/-- Rocq: `Analysis.HowardLowerVeblen.JUNK`. -/
def JUNK : Term := Kt (TAr TO TO) TN EXPW

/-- Rocq: `Analysis.HowardLowerVeblen.typing_JUNK`. -/
theorem typing_JUNK : Typing [] JUNK FT := .app _ _ _ _ (.K _ _) typing_EXPW

/-- Rocq: `Analysis.HowardLowerVeblen.CFEW`. -/
def CFEW : Term := CFE EXPW

/-- Rocq: `Analysis.HowardLowerVeblen.typing_CFEW`. -/
theorem typing_CFEW : Typing [] CFEW (TAr FT (TAr TO TO)) := typing_CFE typing_EXPW

/-- Rocq: `Analysis.HowardLowerVeblen.BASEV`. -/
def BASEV : Term := app FT CFEW JUNK

/-- Rocq: `Analysis.HowardLowerVeblen.STEPV`. -/
def STEPV : Term := Kt (TAr FT (TAr TO TO)) (TAr TN TO) CFEW

/-- Rocq: `Analysis.HowardLowerVeblen.typing_STEPV`. -/
theorem typing_STEPV : Typing [] STEPV (GO (TAr TO TO)) := .app _ _ _ _ (.K _ _) typing_CFEW

/-- Rocq: `Analysis.HowardLowerVeblen.typing_BASEV`. -/
theorem typing_BASEV : Typing [] BASEV (TAr TO TO) := .app _ _ _ _ typing_CFEW typing_JUNK

/-- Rocq: `Analysis.HowardLowerVeblen.VEBt`. -/
def VEBt (t : Term) : Term := roapp (TAr TO TO) t BASEV STEPV

/-- Rocq: `Analysis.HowardLowerVeblen.typing_VEBt`. -/
theorem typing_VEBt {t : Term} (Ht : Typing [] t TO) : Typing [] (VEBt t) (TAr TO TO) :=
  typing_roapp Ht typing_BASEV typing_STEPV

/-- Rocq: `Analysis.HowardLowerVeblen.Maj_VEB`. -/
theorem Maj_VEB : ∀ t, Typing [] t TO → Maj (VEBt t) (bphi powOmega (embed (term_height t))) := by
  refine O_ind _ ?_ ?_ ?_
  · intro t t' Hs Ht IH
    rw [← term_height_star Hs Ht]
    exact Maj_star (roapp_star _ _ _ Hs) (typing_VEBt Ht) IH
  · rw [term_height_ZO]
    refine Maj_star (roapp_ZO _ _ _) (typing_VEBt .ZO) ?_
    rw [bphi_unfold]
    exact Maj_CFE typing_EXPW typing_JUNK HowardLower.powOmega_monotone' Maj_EXPW
      (Sum.rec (fun e => PEmpty.elim e) (fun e => PEmpty.elim e))
      (Sum.rec (fun e => PEmpty.elim e) (fun e => PEmpty.elim e))
  · intro G HG IH
    let r := rfapp (TAr TO TO) G BASEV STEPV
    have Hr : Typing [] r FT := typing_rfapp HG typing_BASEV typing_STEPV
    refine Maj_star (star_trans (roapp_Sup _ _ _ _) (star_app_l _ _ (star_one (.K _ _ _ _ _ _))))
      (typing_VEBt (typing_SupT HG)) ?_
    let h := fun n => term_height (app TN G (num n))
    have Hb : BEquiv (embed (term_height (SupT G))) (embed (Ordinal.mk Nat h)) :=
      bequiv_embed _ _ (term_height_Sup _ HG)
    refine Maj_le (G := bphi powOmega (embed (Ordinal.mk Nat h))) (fun x =>
      (bphi_bequiv powOmega HowardLower.powOmega_monotone' _ _ x Hb (bfam_embed _) (bfam_embed _)).le) ?_
    rw [bphi_unfold]
    exact Maj_CFE typing_EXPW Hr HowardLower.powOmega_monotone' Maj_EXPW
      (Sum.rec (fun _ => bphi_monotone _ (bfam_embed _)) (fun e => PEmpty.elim e))
      (Sum.rec (fun n => ⟨n, Maj_star (rfapp_num _ _ _ _ n) (.app _ _ _ _ Hr (typing_num [] n)) (IH n)⟩)
        (fun e => PEmpty.elim e))

/-! ## The index Ω -/

/-- Rocq: `Analysis.HowardLowerVeblen.VEBF`. -/
def VEBF : Term := Lam TO [] (VEBt (var 0))

/-- Rocq: `Analysis.HowardLowerVeblen.typing_VEBF`. -/
theorem typing_VEBF : Typing [] VEBF (TAr TO (TAr TO TO)) :=
  have H1 := typing_BASEV
  have H2 := typing_STEPV
  typing_of_wt (wt_Lam (wt_roapp (wt_var' rfl) (typing_wt H1 _) (typing_wt H2 _)))
    (by unfold VEBF VEBt; fvb_tac)

/-- `u ↦ VEB u 0`. Rocq: `Analysis.HowardLowerVeblen.DIAG`. -/
def DIAG : Term := Lam TO [] (app TO (app TO VEBF (var 0)) ZOc)

/-- Rocq: `Analysis.HowardLowerVeblen.typing_DIAG`. -/
theorem typing_DIAG : Typing [] DIAG (TAr TO TO) :=
  have H1 := typing_VEBF
  typing_of_wt (wt_Lam (.app _ _ _ _ (.app _ _ _ _ (typing_wt H1 _) (wt_var' rfl)) .ZO))
    (by unfold DIAG; fvb_tac)

/-- Rocq: `Analysis.HowardLowerVeblen.Maj_DIAG`. -/
theorem Maj_DIAG : Maj DIAG (fun ξ => bphi powOmega (embed ξ) 0) := by
  refine ⟨typing_DIAG, fun u Hu => ?_⟩
  have Hred : Star (app TO DIAG u) (app TO (VEBt u) ZOc) := by
    have h1 := beta TO [] (app TO (app TO VEBF (var 0)) ZOc) TO u
    have e1 : tsub (ins 0 u var) (app TO (app TO VEBF (var 0)) ZOc) = app TO (app TO VEBF u) ZOc := by
      show app TO (app TO (tsub _ VEBF) _) _ = _
      rw [typing_closed typing_VEBF]; rfl
    rw [e1] at h1
    have h2 := beta TO [] (VEBt (var 0)) TO u
    have e2 : tsub (ins 0 u var) (VEBt (var 0)) = VEBt u := by
      show roapp _ _ (tsub _ BASEV) (tsub _ STEPV) = _
      rw [typing_closed typing_BASEV, typing_closed typing_STEPV]; rfl
    rw [e2] at h2
    exact star_trans h1 (star_app_l _ _ h2)
  rw [← term_height_star Hred (.app _ _ _ _ typing_DIAG Hu)]
  have := Maj_app (Maj_VEB u Hu) (u := ZOc) .ZO
  rw [term_height_ZO] at this
  exact this

/-- Rocq: `Analysis.HowardLowerVeblen.FAMΩ`. -/
def FAMΩ : Term := Kt (TAr TO TO) TN DIAG

/-- Rocq: `Analysis.HowardLowerVeblen.typing_FAMΩ`. -/
theorem typing_FAMΩ : Typing [] FAMΩ FT := .app _ _ _ _ (.K _ _) typing_DIAG

/-- Rocq: `Analysis.HowardLowerVeblen.Maj_Omega`. -/
theorem Maj_Omega : Maj (app FT CFEW FAMΩ) (bphi powOmega bOmega) := by
  rw [bphi_unfold]
  exact Maj_CFE typing_EXPW typing_FAMΩ HowardLower.powOmega_monotone' Maj_EXPW
    (Sum.rec (fun e => PEmpty.elim e) (fun _ x y Hxy =>
      (bphi_mono_index powOmega HowardLower.powOmega_monotone' (embed y) (bfam_embed y)).2 _
        (bsub_embed x y Hxy) 0))
    (Sum.rec (fun e => PEmpty.elim e) (fun _ =>
      ⟨0, Maj_star (star_one (.K _ _ _ _ _ _)) (.app _ _ _ _ typing_FAMΩ (typing_num [] 0)) Maj_DIAG⟩))

/-- φ_Ω(0) is below the heights of closed terms. Rocq: `Analysis.HowardLowerVeblen.bphi_Omega_lt_Hts`. -/
theorem bphi_Omega_lt_Hts : bphi powOmega bOmega 0 < Hts := by
  have := Maj_app Maj_Omega (u := ZOc) .ZO
  rw [term_height_ZO] at this
  exact lt_of_le_of_lt this (term_height_lt_Hts (.app _ _ _ _ (.app _ _ _ _ typing_CFEW typing_FAMΩ) .ZO))

end ConstructiveOrdinals.HowardLower
