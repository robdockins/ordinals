import ConstructiveOrdinals.Notation.Bachmann.IdxCantor
import ConstructiveOrdinals.Notation.CantorProduct

/-!
# Collapsing indices, and control of coefficients

Port of Rocq `Notation/BachmannCollapse.v`.

Howard's assignment for T_O collapses the level-0 entry `x` of a vector of
indices to the countable notation `coll x = φ_{Ω ⊕ x}(0)`.  The collapse is
monotone only under Bachmann's condition on coefficients: if `x' < x` and every
coefficient of `Ω ⊕ x'` lies below `coll x`, then `coll x' < coll x`
(`coll_lt`).  The values of the collapse are ε-numbers (`coll_zcl`), and every
operation of the index arithmetic keeps the coefficients below such a bound
(`Klt_nadd`, `Klt_nmul`, `Klt_oexp`).
-/

namespace ConstructiveOrdinals

namespace BachmannNotation

open Ordinal Bachmann BOrd BSmall BIdx CantorDecomposition CantorProduct

/-! ## Bounds closed under the coefficient operations -/

/-- Rocq: `Notation.BachmannCollapse.zcl`. -/
structure zcl (z : Ordinal.{0}) : Prop where
  /-- Rocq: `Notation.BachmannCollapse.zcl_add`. -/
  add : ∀ a b, a < z → b < z → a + b < z
  /-- Rocq: `Notation.BachmannCollapse.zcl_exp`. -/
  exp : ∀ a, a < z → ω ^ a < z
  /-- Rocq: `Notation.BachmannCollapse.zcl_one`. -/
  one : 1 < z

/-- Rocq: `Notation.BachmannCollapse.Klt_mono`. -/
theorem Klt_mono {z z' : Ordinal.{0}} (Hz : z ≤ z') : ∀ T : BIdx, Klt z T → Klt z' T
  | BIZ, _ => trivial
  | BIC e _ r, ⟨H1, H2, H3⟩ => ⟨Klt_mono Hz e H1, lt_of_lt_of_le H2 Hz, Klt_mono Hz r H3⟩

/-- Rocq: `Notation.BachmannCollapse.Klt_onep`. -/
theorem Klt_onep (z : Ordinal.{0}) (e : BIdx) (Hz : zcl z) (H : Klt z e) : Klt z (onep e) := by
  match e, H with
  | BIZ, _ =>
    exact ⟨trivial, lt_of_le_of_lt (le_trans (BS_denote_onePlus BZ).le (add_zero 1).le) Hz.one, trivial⟩
  | BIC (BIC _ _ _) _ _, H => exact H
  | BIC BIZ BZ _, H => exact H
  | BIC BIZ (BN (BIC _ _ _) _) _, H => exact H
  | BIC BIZ (BN BIZ _) _, ⟨H1, H2, H3⟩ =>
    exact ⟨H1, lt_of_le_of_lt (BS_denote_onePlus _).le (Hz.add 1 _ Hz.one H2), H3⟩

/-- Rocq: `Notation.BachmannCollapse.Klt_pred1`. -/
theorem Klt_pred1 (z : Ordinal.{0}) (e : BIdx) (H : Klt z e) : Klt z (pred1 e) := by
  match e, H with
  | BIZ, H => exact H
  | BIC (BIC _ _ _) _ _, H => exact H
  | BIC BIZ BZ _, H => exact H
  | BIC BIZ (BN (BIC _ _ _) _) _, H => exact H
  | BIC BIZ (BN BIZ BZ) _, ⟨_, _, H3⟩ => exact H3
  | BIC BIZ (BN BIZ (BN _ _)) _, ⟨H1, H2, H3⟩ =>
    exact ⟨H1, lt_of_le_of_lt (le_trans (le_add_left _ _) (BS_denote_onePlus _).ge) H2, H3⟩

/-- Rocq: `Notation.BachmannCollapse.Klt_omul1`. -/
theorem Klt_omul1 (z : Ordinal.{0}) (Hz : zcl z) : ∀ e : BIdx, Klt z e → Klt z (omul1 e)
  | BIZ, _ => trivial
  | BIC f _ r, ⟨H1, H2, H3⟩ => ⟨Klt_onep z f Hz H1, H2, Klt_omul1 z Hz r H3⟩

/-- Rocq: `Notation.BachmannCollapse.Klt_divΩ`. -/
theorem Klt_divΩ (z : Ordinal.{0}) : ∀ x : BIdx, Klt z x → Klt z (divΩ x)
  | BIZ, _ => trivial
  | BIC f _ r, ⟨H1, H2, H3⟩ => ⟨Klt_pred1 z f H1, H2, Klt_divΩ z r H3⟩

/-- Rocq: `Notation.BachmannCollapse.Klt_app0`. -/
theorem Klt_app0 (z : Ordinal.{0}) : ∀ (x : BIdx) (g : BSmall), Klt z x → BS_denote g < z → Klt z (app0 x g)
  | BIZ, BZ, _, _ => trivial
  | BIZ, BN _ _, _, Hg => ⟨trivial, Hg, trivial⟩
  | BIC _ _ r, g, ⟨H1, H2, H3⟩, Hg => ⟨H1, H2, Klt_app0 z r g H3 Hg⟩

/-- Rocq: `Notation.BachmannCollapse.Klt_splitT`. -/
theorem Klt_splitT (z : Ordinal.{0}) : ∀ d : BIdx, Klt z d → 0 < z →
    Klt z (splitT d).1 ∧ BS_denote (splitT d).2 < z
  | BIZ, _, Hz => ⟨trivial, Hz⟩
  | BIC BIZ _ _, ⟨_, H2, _⟩, _ => ⟨trivial, H2⟩
  | BIC (BIC _ _ _) _ r, ⟨H1, H2, H3⟩, Hz =>
    let ⟨K1, K2⟩ := Klt_splitT z r H3 Hz
    ⟨⟨H1, H2, K1⟩, K2⟩

/-- Rocq: `Notation.BachmannCollapse.Klt_D`. -/
theorem Klt_D (z : Ordinal.{0}) (e : BIdx) (g : BSmall) (Hz : zcl z) (He : Klt z e) (Hg : BS_denote g < z) :
    Klt z (D e g) :=
  Klt_app0 z _ g (Klt_omul1 z Hz e He) Hg

/-- The exponents of the Cantor form of `c` are at most `c`.
Rocq: `Notation.BachmannCollapse.cd_elem_le`. -/
theorem cd_elem_le (g : BSmall) : ∀ gs : List BSmall, g ∈ gs → BS_denote g ≤ cantorDenote BS_denote gs
  | _ :: _, .head _ => le_trans (le_powOmega _) (le_add_right _ _)
  | _ :: gs, .tail _ h => le_trans (cd_elem_le g gs h) (le_add_left _ _)

/-- Rocq: `Notation.BachmannCollapse.BS_dec_lt`. -/
theorem BS_dec_lt (z : Ordinal.{0}) (c g : BSmall) (Hc : BS_nf c) (Hz : BS_denote c < z)
    (Hg : g ∈ BS_decompose c) : BS_denote g < z :=
  let ⟨_, _, H3⟩ := BS_has_cantor_decomposition.decompose_correct c Hc
  lt_of_le_of_lt (le_trans (cd_elem_le g _ Hg) H3.ge) Hz

/-- Rocq: `Notation.BachmannCollapse.each_forall`. -/
theorem each_forall {X : Type} (Q : X → Prop) : ∀ xs : List X, (∀ x, x ∈ xs → Q x) → Each Q xs
  | [], _ => trivial
  | x :: xs, H => ⟨H x (.head _), each_forall Q xs (fun y hy => H y (.tail _ hy))⟩

/-- Rocq: `Notation.BachmannCollapse.forall_each`. -/
theorem forall_each {X : Type} (Q : X → Prop) (xs : List X) (H : Each Q xs) : ∀ x, x ∈ xs → Q x :=
  fun x hx => each_In Q xs x H hx

/-- Rocq: `Notation.BachmannCollapse.Klt_decompose`. -/
theorem Klt_decompose (z : Ordinal.{0}) (Hz : zcl z) : ∀ x : BIdx, BI_nf x → Klt z x →
    Each (Klt z) (BI_decompose x)
  | BIZ, _, _ => trivial
  | BIC e c r, ⟨_, Hc, _, Hr, _⟩, ⟨K1, K2, K3⟩ => by
    refine each_app' _ _ _ (each_forall _ _ fun d Hd => ?_) (Klt_decompose z Hz r Hr K3)
    obtain ⟨g, Hg, E⟩ := mem_map_inv Hd
    subst E
    exact Klt_D z e g Hz K1 (BS_dec_lt z c g Hc K2 Hg)

/-- Rocq: `Notation.BachmannCollapse.Klt_addterm`. -/
theorem Klt_addterm (z : Ordinal.{0}) (d acc : BIdx) (Hz : zcl z) (Hd : BI_nf d) (Hacc : BI_nf acc)
    (Kd : Klt z d) (Kacc : Klt z acc) : Klt z (addterm d acc) := by
  have Hz0 : 0 < z := lt_of_le_of_lt (zero_least 1) Hz.one
  obtain ⟨Ka, Kg⟩ := Klt_splitT z d Kd Hz0
  obtain ⟨_, Hg⟩ := splitD_nf d Hd
  obtain ⟨Hw1, Hw2⟩ := wg_spec _ Hg
  have Kw : BS_denote (wg (splitD d).2) < z := lt_of_le_of_lt Hw2.le (Hz.exp _ Kg)
  have Ka' : Klt z (splitD d).1 := Klt_divΩ z _ Ka
  cases acc with
  | BIZ => exact ⟨Ka', Kw, trivial⟩
  | BIC a' c' r' =>
    obtain ⟨K1, K2, K3⟩ := Kacc
    obtain ⟨_, Hc', _⟩ := Hacc
    show Klt z (match icmp (splitD d).1 a' with
      | .lt => BIC (splitD d).1 (wg (splitD d).2) (BIC a' c' r')
      | .eq => BIC a' (BS_add (wg (splitD d).2) c') r'
      | .gt => BIC (splitD d).1 (wg (splitD d).2) (BIC a' c' r'))
    cases icmp (splitD d).1 a' with
    | lt => exact ⟨Ka', Kw, K1, K2, K3⟩
    | eq => exact ⟨K1, lt_of_le_of_lt (BS_add_ok _ c' Hw1 Hc').1.le (Hz.add _ _ Kw K2), K3⟩
    | gt => exact ⟨Ka', Kw, K1, K2, K3⟩

/-- Rocq: `Notation.BachmannCollapse.Klt_recompose`. -/
theorem Klt_recompose (z : Ordinal.{0}) (Hz : zcl z) : ∀ ds : List BIdx, Each BI_nf ds → CantorOrdered I ds →
    Each (Klt z) ds → Klt z (BI_recompose ds)
  | [], _, _, _ => trivial
  | d :: ds, ⟨Hd, Hn⟩, ⟨_, Ho'⟩, ⟨Kd, HK⟩ =>
    Klt_addterm z d (BI_recompose ds) Hz Hd (BI_recompose_correct ds Hn Ho').1 Kd
      (Klt_recompose z Hz ds Hn Ho' HK)

/-! ## The arithmetic keeps coefficients below a closed bound -/

/-- Rocq: `Notation.BachmannCollapse.each_nadd_list`. -/
theorem each_nadd_list (Q : BIdx → Prop) (xs ys : List BIdx) (Hx : Each Q xs) (Hy : Each Q ys) :
    Each Q (cantorNaddList BI_has_cantor_decomposition xs ys) :=
  each_forall Q _ fun x hx =>
    match mem_app_or (Permutation.mem (nadd_list_perm BI_has_cantor_decomposition xs ys) hx) with
    | .inl h => forall_each Q xs Hx x h
    | .inr h => forall_each Q ys Hy x h

/-- Rocq: `Notation.BachmannCollapse.Klt_nadd`. -/
theorem Klt_nadd (z : Ordinal.{0}) (x y : BIdx) (Hz : zcl z) (Hx : BI_nf x) (Hy : BI_nf y)
    (Kx : Klt z x) (Ky : Klt z y) : Klt z (cantorNadd BI_has_cantor_decomposition x y) :=
  let ⟨Hx1, Hx2, _⟩ := BI_decompose_correct x Hx
  let ⟨Hy1, Hy2, _⟩ := BI_decompose_correct y Hy
  let ⟨H1, H2, _⟩ := cantor_nadd_list_correct BI_has_cantor_decomposition _ _ Hx1 Hy1 Hx2 Hy2
  Klt_recompose z Hz _ H1 H2
    (each_nadd_list _ _ _ (Klt_decompose z Hz x Hx Kx) (Klt_decompose z Hz y Hy Ky))

theorem mem_pairs {d : BIdx} : ∀ xs ys : List BIdx, d ∈ cantorPairs BI_has_cantor_decomposition xs ys →
    ∃ a b, a ∈ xs ∧ b ∈ ys ∧ cantorNadd BI_has_cantor_decomposition a b = d
  | [], _, h => by cases h
  | x :: xs, ys, h =>
    match mem_app_or h with
    | .inl h => let ⟨b, hb, e⟩ := mem_map_inv h; ⟨x, b, .head _, hb, e⟩
    | .inr h => let ⟨a, b, ha, hb, e⟩ := mem_pairs xs ys h; ⟨a, b, .tail _ ha, hb, e⟩

/-- Rocq: `Notation.BachmannCollapse.Klt_nmul`. -/
theorem Klt_nmul (z : Ordinal.{0}) (x y : BIdx) (Hz : zcl z) (Hx : BI_nf x) (Hy : BI_nf y)
    (Kx : Klt z x) (Ky : Klt z y) : Klt z (cantorNmul BI_has_cantor_decomposition x y) := by
  obtain ⟨Hx1, _⟩ := BI_decompose_correct x Hx
  obtain ⟨Hy1, _⟩ := BI_decompose_correct y Hy
  obtain ⟨Hp, _⟩ := cantor_pairs_correct BI_has_cantor_decomposition _ _ Hx1 Hy1
  obtain ⟨Hs1, Hs2, Hs3⟩ := cantor_sort_correct BI_has_cantor_decomposition _ Hp
  refine Klt_recompose z Hz _ Hs1 Hs2 (each_forall _ _ fun d Hd => ?_)
  obtain ⟨a, b, Ha, Hb, E⟩ := mem_pairs _ _ (Permutation.mem Hs3 Hd)
  subst E
  exact Klt_nadd z a b Hz (forall_each _ _ Hx1 a Ha) (forall_each _ _ Hy1 b Hb)
    (forall_each _ _ (Klt_decompose z Hz x Hx Kx) a Ha) (forall_each _ _ (Klt_decompose z Hz y Hy Ky) b Hb)

/-- Rocq: `Notation.BachmannCollapse.Klt_oexp`. -/
theorem Klt_oexp (z : Ordinal.{0}) (x : BIdx) (Hz : zcl z) (Hx : BI_nf x) (Kx : Klt z x) :
    Klt z (BI_has_cantor_decomposition.recompose [x]) :=
  Klt_recompose z Hz [x] ⟨Hx, trivial⟩ ⟨trivial, trivial⟩ ⟨Kx, trivial⟩

/-! ## The collapse -/

/-- Rocq: `Notation.BachmannCollapse.Ωi`. -/
def Ωi : BIdx := BIC (BIC BIZ one BIZ) one BIZ

/-- Rocq: `Notation.BachmannCollapse.Ωi_nf`. -/
theorem Ωi_nf : BI_nf Ωi := ⟨⟨trivial, one_nf, one_pos, trivial, trivial⟩, one_nf, one_pos, trivial, trivial⟩

/-- Rocq: `Notation.BachmannCollapse.iadd`. -/
def iadd (x y : BIdx) : BIdx := cantorNadd BI_has_cantor_decomposition x y

/-- Rocq: `Notation.BachmannCollapse.iadd_ok`. -/
theorem iadd_ok (x y : BIdx) (Hx : BI_nf x) (Hy : BI_nf y) : BI_nf (iadd x y) ∧ I (iadd x y) ≈ I x ♯ I y :=
  cantor_nadd_correct BI_has_cantor_decomposition x y Hx Hy

/-- Rocq: `Notation.BachmannCollapse.coll`. -/
def coll (x : BIdx) : BSmall := BN (iadd Ωi x) BZ

theorem BS_denote_one : BS_denote one ≈ 1 := equiv_trans (BS_denote_onePlus BZ) (add_zero 1)

/-- Rocq: `Notation.BachmannCollapse.I_Ωi`. -/
theorem I_Ωi : I Ωi ≈ Ωs := by
  have h1 : I (BIC BIZ one BIZ) ≈ 1 :=
    equiv_trans (add_zero _) (equiv_trans (mul_congr (pow_zero _) BS_denote_one) (one_mul 1))
  exact equiv_trans (add_zero _) (equiv_trans (mul_congr (pow_congr (equiv_refl _) h1) BS_denote_one)
    (equiv_trans (mul_one _) (pow_one' Ωs_pos)))

/-- An index at least Ωs has a nonzero leading exponent. Rocq: `Notation.BachmannCollapse.big_lead`. -/
theorem big_lead (T : BIdx) (HT : BI_nf T) (H : Ωs ≤ I T) : ∃ e c r, T = BIC e c r ∧ e ≠ BIZ := by
  match T, HT, H with
  | BIZ, _, H => exact absurd (lt_of_lt_of_le Ωs_pos H) (lt_irrefl 0)
  | BIC (BIC a b c') c r, _, _ => exact ⟨BIC a b c', c, r, rfl, fun h => (nomatch h)⟩
  | BIC BIZ c r, HT, H =>
    exfalso
    have Er := nf_exp0_tail c r HT
    subst Er
    refine lt_irrefl Ωs (lt_of_le_of_lt H ?_)
    show Ωs ^ (0 : Ordinal.{0}) * BS_denote c + 0 < Ωs
    exact lt_of_le_of_lt (equiv_trans (add_zero _) (equiv_trans (mul_congr (pow_zero _) (equiv_refl _))
      (one_mul _))).le (BS_lt_Ωs c HT.2.1)

/-- Rocq: `Notation.BachmannCollapse.coll_idx`. -/
theorem coll_idx (x : BIdx) (Hx : BI_nf x) :
    BI_nf (iadd Ωi x) ∧ ∃ e c r, iadd Ωi x = BIC e c r ∧ e ≠ BIZ :=
  let ⟨H1, H2⟩ := iadd_ok Ωi x Ωi_nf Hx
  ⟨H1, big_lead _ H1 (le_trans (le_trans I_Ωi.ge (nadd_le1 _ _)) H2.ge)⟩

/-- `BN_eps`, needing only the normality of the index. Rocq: `Notation.BachmannCollapse.BN_eps'`. -/
theorem BN_eps' (e : BIdx) (c : BSmall) (r : BIdx) (y : BSmall) (HT : BI_nf (BIC e c r)) (He : e ≠ BIZ) :
    ω ^ BS_denote (BN (BIC e c r) y) ≤ BS_denote (BN (BIC e c r) y) := by
  have Hv : OInf (BS_denote (BN (BIC e c r) y)) := BN_inf _ y HT (fun h => (nomatch h))
  have Hc : 0 < BS_denote c := HT.2.2.1
  have Hepos : bpos (BI_denote e) := by
    cases e with
    | BIZ => exact absurd rfl He
    | BIC e1 c1 r1 => exact lead_pos e1 c1 r1 HT.1.2.2.1
  have HZ : bleZ (BS_denote (BN (BIC e c r) y)) (bmul (bexpΩ bzero) (embed (BS_denote (BN (BIC e c r) y))))
      (BI_denote (BIC e c r)) :=
    bleZ_mono_r _ _ _ _ (zlt_exp _ _ _ (zlt_bslt _ _ _ Hepos) Hv)
      (bsub_trans (bsub_P_Pz _ _ Hc) (bsub_le_badd _ _))
  have Hfix : bphi (fun x => 1 + x) (bmul (bexpΩ bzero) (embed (BS_denote (BN (BIC e c r) y)))) 0 ≤
      BS_denote (BN (BIC e c r) y) :=
    bleZ_sound (fun x => 1 + x) onePlus_normal _ _ _ HZ (BI_denote (BIC e c r)) (bsub_refl _)
      (BI_good _) (BI_bfam _) (BS_complete (BN (BIC e c r) y))
      (bfix_value_full (fun x => 1 + x) onePlus_normal (BI_denote (BIC e c r)) (BS_denote y)
        (BI_good _) (BI_inh e c r Hc) (BS_complete y))
  refine le_trans (le_add_right _ 0) (le_trans (bphi_onePlus_embed _ 0 (BS_complete _) zero_complete).ge
    (le_trans ?_ Hfix))
  exact (bphi_bequiv (fun x => 1 + x) onePlus_normal.monotone _ _ _ (bequiv_sym (bequiv_one_mul _))
    (bfam_embed _) (bfam_bmul _ _ (bfam_bexpΩ _ bfam_bzero) (bfam_embed _))).le

/-- Rocq: `Notation.BachmannCollapse.coll_zcl`. -/
theorem coll_zcl (x : BIdx) (Hx : BI_nf x) : zcl (BS_denote (coll x)) := by
  obtain ⟨HT, e, c, r, E, He⟩ := coll_idx x Hx
  show zcl (BS_denote (BN (iadd Ωi x) BZ))
  rw [E] at HT ⊢
  have Heps := BN_eps' e c r BZ HT He
  refine ⟨additively_closed_eq (equiv_intro Heps (le_powOmega _)) (powOmega_additively_closed (BS_complete _)),
    fun a Ha => lt_of_lt_of_le (pow_lt_pow_right omega_gt1 Ha) Heps, ?_⟩
  exact lt_of_lt_of_le (lt_of_le_of_lt (pow_zero ω).ge (pow_lt_pow_right omega_gt1 (BS_pos _ _))) Heps

/-- Bachmann's rule, needing only the normality of the indices.
Rocq: `Notation.BachmannCollapse.nest_lt'`. -/
theorem nest_lt' (T : BIdx) (a : BSmall) (T' : BIdx) (b : BSmall) (HT : BI_nf T) (HT' : BI_nf T')
    (Hlt : ilt T T') (Ha : BS_denote a < BS_denote (BN T' b)) (Hc : Klt (BS_denote (BN T' b)) T) :
    BS_denote (BN T a) < BS_denote (BN T' b) := by
  have Hne : T' ≠ BIZ := by intro E; subst E; cases Hlt
  have Hz : zlt (BS_denote (BN T' b)) (BI_denote T) (BI_denote T') :=
    (nest _ (BN_inf T' b HT' Hne) (BI_size T + 1) T (Nat.lt_succ_self _) HT Hc).1 T' HT' Hlt
  have Hi : Nonempty (bsmall (BI_denote T') ⊕ bbig (BI_denote T')) := by
    cases T' with
    | BIZ => exact absurd rfl Hne
    | BIC e' c' r' => exact BI_inh e' c' r' HT'.2.2.1
  have Hfix := zlt_value (fun x => 1 + x) onePlus_normal (BI_denote T) (BI_denote T') (BS_denote b)
    Hz (BI_good T') (BI_bfam T') Hi (BS_complete b)
  exact lt_of_lt_of_le ((BI_normal T).increasing _ _ (BS_complete (BN T' b)) Ha) Hfix

/-- The collapse is monotone under Bachmann's condition. Rocq: `Notation.BachmannCollapse.coll_lt`. -/
theorem coll_lt (x' x : BIdx) (Hx' : BI_nf x') (Hx : BI_nf x) (Hlt : I x' < I x)
    (HK : Klt (BS_denote (coll x)) (iadd Ωi x')) : BS_denote (coll x') < BS_denote (coll x) :=
  let ⟨H1', H2'⟩ := iadd_ok Ωi x' Ωi_nf Hx'
  let ⟨H1, H2⟩ := iadd_ok Ωi x Ωi_nf Hx
  nest_lt' _ BZ _ BZ H1' H1
    (I_lt_ilt H1' H1 (lt_of_le_of_lt H2'.le (lt_of_lt_of_le (nadd_increasing2 _ Hlt) H2.ge)))
    (BS_pos _ _) HK

/-- A collapse whose index has its coefficients below its value is a normal notation.
Rocq: `Notation.BachmannCollapse.coll_nf`. -/
theorem coll_nf (x : BIdx) (Hx : BI_nf x) (HK : Klt (BS_denote (coll x)) (iadd Ωi x)) : BS_nf (coll x) :=
  ⟨(iadd_ok Ωi x Ωi_nf Hx).1, trivial, BS_pos _ _, HK⟩

end BachmannNotation

end ConstructiveOrdinals
