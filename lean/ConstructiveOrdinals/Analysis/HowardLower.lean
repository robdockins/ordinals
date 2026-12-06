import ConstructiveOrdinals.Analysis.HowardLowerVeblen
import ConstructiveOrdinals.Analysis.HowardLowerCodes

/-!
# The heights of the closed terms of T_O reach the Bachmann–Howard ordinal

Port of `Ordinal/Analysis/HowardLower.v`.

Folding the code of `btower m` (`HowardLowerCodes`) with the algebra that
applies `CFE` at each node gives a closed term `PHIT m` that majorizes
`φ_{btower m}` (`Maj_tower`). The Bachmann–Howard ordinal `φ_{ε_{Ω+1}}(0)` is
the supremum of the iterates of finite compositions of these functions, so it
is below the supremum `Hts` of the heights of closed terms of type `O`
(`BachmannHoward_le_Hts`). With the upper bound of `HowardMeasure`,
`Hts ≈ BachmannHoward` (Howard's Theorem 4.4 for T_O).

Lean notes: the small branches of `bεΩ1` are indexed by `ULift Nat`, so the
index type of the components is `ULift Nat ⊕ PEmpty` (Rocq: `nat + False`).
-/

namespace ConstructiveOrdinals.HowardLower

open Ordinal Bachmann SystemTO Ty Term

/-- Rocq: `Analysis.HowardLower.R0`. -/
def R0 : Ty := TAr TO TO

/-! ## The evaluation algebra -/

/-- `n u ↦ B n u 0`: the diagonals of the big family. Rocq: `Analysis.HowardLower.DIAGS`. -/
def DIAGS (_fam : Term) : Term :=
  Lam TN [FamR R0] (Lam TO [TN, FamR R0] (app TO (app TO (app TN (bigF R0 (var 2)) (var 1)) (var 0)) ZOc))

/-- Rocq: `Analysis.HowardLower.ALG0`. -/
def ALG0 : Term := Lam (FamR R0) [] (app FT CFEW (UNION2 R0 (smallF R0 (var 0)) (DIAGS (var 0))))

/-- Rocq: `Analysis.HowardLower.wt_DIAGS`. -/
theorem wt_DIAGS : Wt (ctx [FamR R0]) (DIAGS (var 0)) FT :=
  wt_Lam (wt_Lam (.app _ _ _ _ (.app _ _ _ _ (.app _ _ _ _ (wt_pi2 (wt_var' rfl)) (wt_var' rfl)) (wt_var' rfl)) .ZO))

/-- Rocq: `Analysis.HowardLower.typing_ALG0`. -/
theorem typing_ALG0 : Typing [] ALG0 (AlgR R0) :=
  have H1 := typing_CFEW
  have H2 := typing_UNION R0
  have H3 := typing_TWOF R0
  typing_of_wt (wt_Lam (.app _ _ _ _ (typing_wt H1 _) (wt_UNION2 (wt_pi1 (wt_var' rfl)) wt_DIAGS)))
    (by unfold ALG0 UNION2 DIAGS; fvb_tac)

/-- Rocq: `Analysis.HowardLower.DIAGSi`. -/
def DIAGSi (fam : Term) : Term := tsub (ins 0 fam var) (DIAGS (var 0))

/-- Rocq: `Analysis.HowardLower.typing_DIAGSi`. -/
theorem typing_DIAGSi {fam : Term} (H : Typing [] fam (FamR R0)) : Typing [] (DIAGSi fam) FT :=
  typing_inst [FamR R0] wt_DIAGS (by show fvb 1 _; unfold DIAGS; fvb_tac)
    (fun i hi => by rw [lt_one_eq hi]; exact H)

/-- Rocq: `Analysis.HowardLower.ALG0_red`. -/
theorem ALG0_red (fam : Term) :
    Star (app (FamR R0) ALG0 fam) (app FT CFEW (UNION2 R0 (smallF R0 fam) (DIAGSi fam))) := by
  have h := beta (FamR R0) [] (app FT CFEW (UNION2 R0 (smallF R0 (var 0)) (DIAGS (var 0)))) (FamR R0) fam
  have e : tsub (ins 0 fam var) (app FT CFEW (UNION2 R0 (smallF R0 (var 0)) (DIAGS (var 0)))) =
      app FT CFEW (UNION2 R0 (smallF R0 fam) (DIAGSi fam)) := by
    show app _ (tsub _ CFEW) (app _ (tsub _ (UNION R0)) (app _ (app _ (tsub _ (TWOF R0)) _) _)) = _
    rw [typing_closed typing_CFEW, typing_closed (typing_UNION R0), typing_closed (typing_TWOF R0)]; rfl
  rw [e] at h
  exact h

/-- Rocq: `Analysis.HowardLower.DIAGSi_red`. -/
theorem DIAGSi_red (fam : Term) (n : Nat) (u : Term) :
    Star (app TO (app TN (DIAGSi fam) (num n)) u) (app TO (app TO (app TN (bigF R0 fam) (num n)) u) ZOc) :=
  star_trans (star_app_l _ _ (star_Lam _ _ _ _ _ _)) (star_Lam _ _ _ _ _ _)

/-- The base relation: `r` majorizes `φ_{T'}` for every `T' ⊑ T` with monotone
families. Rocq: `Analysis.HowardLower.ρ0`. -/
def ρ0 (r : Term) (T : BOrd.{0}) : Prop := ∀ T', bsub T' T → BFam T' → Maj r (bphi powOmega T')

/-- Rocq: `Analysis.HowardLower.good_ρ0`. -/
theorem good_ρ0 : good R0 ρ0 :=
  ⟨fun _ _ _ Hs HM H T' HT HT' => Maj_star Hs HM (H T' HT HT'),
   fun _ _ _ HT H T'' H1 H2 => H T'' (bsub_trans H1 HT) H2⟩

/-- Rocq: `Analysis.HowardLower.respects_ALG0`. -/
theorem respects_ALG0 : respects R0 ρ0 ALG0 := by
  intro fam T Hfam HcT T' HT' Hf'
  have HS : Typing [] (smallF R0 fam) (TAr TN R0) := typing_smallF Hfam
  have HD : Typing [] (DIAGSi fam) FT := typing_DIAGSi Hfam
  refine Maj_star (ALG0_red fam) (.app _ _ _ _ typing_ALG0 Hfam) ?_
  cases T' with
  | bnode A g C h =>
    obtain ⟨Hg, Hh, Hmono⟩ := Hf'
    rw [bphi_unfold]
    refine Maj_CFE typing_EXPW (typing_UNION2 HS HD) HowardLower.powOmega_monotone' Maj_EXPW
      (Sum.rec (fun a x y Hxy => (bphi_mono_index powOmega HowardLower.powOmega_monotone' (g a) (Hg a)).1 _ _ Hxy)
        (fun c x y Hxy => (bphi_mono_index powOmega HowardLower.powOmega_monotone' (h c y) (Hh c y)).2 _
          (Hmono c x y Hxy) 0)) (Sum.rec (fun a => ?_) (fun c => ?_))
    · obtain ⟨a', Ha'⟩ := bsub_small _ _ HT' a
      obtain ⟨n, Hn⟩ := HcT.1 a'
      obtain ⟨m, Hm⟩ := UNION2_hit1 R0 n HS HD
      exact ⟨m, Maj_star Hm (.app _ _ _ _ (typing_UNION2 HS HD) (typing_num [] m)) (Hn _ Ha' (Hg a))⟩
    · obtain ⟨d, Hd⟩ := bsub_big _ _ HT' c
      obtain ⟨n, Hn⟩ := HcT.2 d
      obtain ⟨m, Hm⟩ := UNION2_hit2 R0 n HS HD
      refine ⟨m, Maj_star Hm (.app _ _ _ _ (typing_UNION2 HS HD) (typing_num [] m))
        ⟨.app _ _ _ _ HD (typing_num [] n), fun u Hu => ?_⟩⟩
      rw [← term_height_star (DIAGSi_red fam n u) (.app _ _ _ _ (.app _ _ _ _ HD (typing_num [] n)) Hu)]
      have := Maj_app (Hn u Hu _ (Hd _) (Hh c _)) (u := ZOc) .ZO
      rw [term_height_ZO] at this
      exact this

/-! ## Each level of the tower -/

/-- Rocq: `Analysis.HowardLower.PHIT`. -/
def PHIT (m : Nat) : Term := app (FamR R0) ALG0 (app (AlgR R0) (tcode m 0) ALG0)

/-- Rocq: `Analysis.HowardLower.Maj_tower`. -/
theorem Maj_tower (m : Nat) : Maj (PHIT m) (bphi powOmega (btower m)) :=
  rep_fold (ρ := ρ0) (rep_tcode m 0) good_ρ0 typing_ALG0 respects_ALG0 _ (bsub_refl _) (bfam_btower m)

/-! ## The Bachmann–Howard ordinal -/

/-- Rocq: `Analysis.HowardLower.Maj_COMP`. -/
theorem Maj_COMP {Φ1 Φ2 : Term} {G1 G2 : Ordinal.{0} → Ordinal.{0}} (H1 : Maj Φ1 G1) (H2 : Maj Φ2 G2)
    (Hm : monotone G1) : Maj (COMP TO TO TO Φ1 Φ2) (fun x => G1 (G2 x)) :=
  ⟨typing_COMP H1.1 H2.1, fun u Hu => by
    rw [← term_height_star (COMP_red TO TO TO Φ1 Φ2 u TO) (.app _ _ _ _ (typing_COMP H1.1 H2.1) Hu)]
    exact le_trans (Hm _ _ (H2.2 u Hu)) (H1.2 _ (.app _ _ _ _ H2.1 Hu))⟩

/-- The components of `bεΩ1`. Rocq: `Analysis.HowardLower.Fbho`. -/
def Fbho : ULift Nat ⊕ PEmpty → Ordinal.{0} → Ordinal.{0} :=
  bphi_fam powOmega (fun n : ULift Nat => btower n.down) PEmpty.elim

/-- Rocq: `Analysis.HowardLower.comp_fam`. -/
def comp_fam : ULift Nat ⊕ PEmpty → Term := Sum.elim (fun n => PHIT n.down) (fun e => PEmpty.elim e)

/-- Rocq: `Analysis.HowardLower.Maj_comp_fam`. -/
theorem Maj_comp_fam : ∀ i, Maj (comp_fam i) (Fbho i)
  | .inl n => Maj_tower n.down
  | .inr e => PEmpty.elim e

/-- Rocq: `Analysis.HowardLower.comps_term`. -/
def comps_term : List (ULift Nat ⊕ PEmpty) → Term
  | [] => EXPW
  | i :: L => COMP TO TO TO (comp_fam i) (comps_term L)

/-- Rocq: `Analysis.HowardLower.Fbho_mono`. -/
theorem Fbho_mono : ∀ i, monotone (Fbho i)
  | .inl n => (bphi_mono_index powOmega HowardLower.powOmega_monotone' (btower n.down) (bfam_btower _)).1
  | .inr e => PEmpty.elim e

/-- Rocq: `Analysis.HowardLower.Maj_comps`. -/
theorem Maj_comps : ∀ L, Maj (comps_term L) (comps powOmega (ULift Nat ⊕ PEmpty) Fbho L)
  | [] => Maj_EXPW
  | i :: L => Maj_COMP (G1 := Fbho i) (G2 := comps powOmega _ Fbho L) (Maj_comp_fam i) (Maj_comps L) (Fbho_mono i)

/-- Rocq: `Analysis.HowardLower.Maj_c1`. -/
theorem Maj_c1 (p : (ULift Nat ⊕ PEmpty) × List (ULift Nat ⊕ PEmpty)) :
    Maj (COMP TO TO TO (comp_fam p.1) (comps_term p.2)) (c1 powOmega (ULift Nat ⊕ PEmpty) Fbho p) :=
  Maj_COMP (G1 := Fbho p.1) (G2 := comps powOmega _ Fbho p.2) (Maj_comp_fam _) (Maj_comps _) (Fbho_mono _)

/-- Rocq: `Analysis.HowardLower.BachmannHoward_le_Hts`. -/
theorem BachmannHoward_le_Hts : BachmannHoward.{0} ≤ Hts := by
  show bphi powOmega bεΩ1 0 ≤ Hts
  rw [bphi_unfold]
  show cfe powOmega (ULift Nat ⊕ PEmpty) Fbho 0 ≤ Hts
  rw [cfe_unroll]
  refine sup_least fun o => ?_
  match o with
  | some p =>
    refine sup_least fun k => ?_
    let C := COMP TO TO TO (comp_fam p.1) (comps_term p.2)
    have HC : Maj C (c1 powOmega (ULift Nat ⊕ PEmpty) Fbho p) := Maj_c1 p
    have Hm : monotone (c1 powOmega (ULift Nat ⊕ PEmpty) Fbho p) := fun x y H =>
      c1_monotone_gen powOmega _ Fbho (fun _ _ h => Ordinal.powOmega_monotone h) (fun i => Fbho_mono i) p x y H
    have HT : Typing [] (iterN TO (num k.down) C ZOc) TO := typing_iterN (typing_num [] k.down) HC.1 .ZO
    exact le_of_lt (lt_of_le_of_lt (le_trans (iter_mono Hm k.down _ (term_height ZOc)
      (strict_sup_least fun i => PEmpty.elim i)) (iterN_ge HC Hm k.down ZOc .ZO)) (term_height_lt_Hts HT))
  | none =>
    exact le_of_lt (lt_of_le_of_lt (Maj_app Maj_EXPW (u := ZOc) .ZO)
      (term_height_lt_Hts (.app _ _ _ _ typing_EXPW .ZO)))

/-- The supremum of the heights of the closed terms of type `O` is the
Bachmann–Howard ordinal. Rocq: `Analysis.HowardLower.Hts_BachmannHoward`. -/
theorem Hts_BachmannHoward : Hts ≈ BachmannHoward.{0} := equiv_intro Hts_le_BHO BachmannHoward_le_Hts

/-- Every ordinal below the Bachmann–Howard ordinal is bounded by the height of
some closed term of type `O`. Rocq: `Analysis.HowardLower.height_cofinal`. -/
theorem height_cofinal {α : Ordinal.{0}} (H : α < BachmannHoward.{0}) :
    ∃ M, Typing [] M TO ∧ α ≤ term_height M :=
  let ⟨⟨M, HM⟩, h⟩ := lt_elim (lt_of_lt_of_le H BachmannHoward_le_Hts)
  ⟨M, HM, h⟩

end ConstructiveOrdinals.HowardLower
