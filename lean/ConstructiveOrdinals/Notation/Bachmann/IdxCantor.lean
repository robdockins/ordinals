import ConstructiveOrdinals.Notation.Bachmann.Bound
import ConstructiveOrdinals.Notation.Bachmann.Cantor

/-!
# Bachmann indices as a Cantor notation system

Port of `Ordinal/Notation/BachmannIdxCantor.v`.

An index `Ω^e·c + r` (`BIdx`) is read as an ordinal by interpreting Ω as an
ε-number `Ωs` above every countable notation:
`I (Ω^e·c + r) = Ωs^(I e) · c + I r`. Under this reading the normal indices
(`BI_nf`) form a Cantor notation system (`BI_has_cantor_decomposition`), so
they inherit natural sum, natural product and ω-exponentiation with all
their laws. This is the ordinal arithmetic of the assignment for T_O
(`HowardMeasure`): vectors of indices, whose level-0 entry is collapsed by
Bachmann's φ.

The decomposition writes `Ωs^e · ω^γ` as `ω^(Ωs·e + γ)`; the index for
`Ωs·e + γ` multiplies the exponents of `e` by Ω on the left (`omul1`, using
`1 + f`, `onep`) and appends `γ` (`app0`). Recomposition inverts this
(`splitD`, `divΩ`) and merges terms with equal Ω-exponents.
-/

namespace ConstructiveOrdinals

namespace BachmannNotation

open Ordinal Bachmann BOrd BSmall BIdx CantorDecomposition

/-! ## The reading of Ω -/

/-- Rocq: `Notation.BachmannIdxCantor.Ωs`. -/
def Ωs : Ordinal.{0} := ε BHO1

/-- Rocq: `Notation.BachmannIdxCantor.Ωs_complete`. -/
theorem Ωs_complete : Complete Ωs := ε_complete BHO1_complete

/-- Rocq: `Notation.BachmannIdxCantor.Ωs_fix`. -/
theorem Ωs_fix : ω ^ Ωs ≈ Ωs := equiv_symm (ε_fixpoint _)

/-- Rocq: `Notation.BachmannIdxCantor.BHO1_le_Ωs`. -/
theorem BHO1_le_Ωs : BHO1 ≤ Ωs := increasing_inflationary (fun _ _ h => ε_increasing h) _

/-- Rocq: `Notation.BachmannIdxCantor.BS_lt_Ωs`. -/
theorem BS_lt_Ωs (x : BSmall) (H : BS_nf x) : BS_denote x < Ωs :=
  lt_of_lt_of_le (BNotation_bounded.1 x H) BHO1_le_Ωs

/-- Rocq: `Notation.BachmannIdxCantor.Ωs_pos`. -/
theorem Ωs_pos : 0 < Ωs := lt_of_lt_of_le (pow_pos ω _) Ωs_fix.le

/-- Rocq: `Notation.BachmannIdxCantor.Ωs_gt1`. -/
theorem Ωs_gt1 : 1 < Ωs :=
  lt_of_lt_of_le (ofNat_increasing (Nat.lt_succ_self 1)) (le_trans (BHO1_inf 2) BHO1_le_Ωs)

/-! ## The reading of indices -/

/-- Rocq: `Notation.BachmannIdxCantor.I`. -/
def I : BIdx → Ordinal.{0}
  | BIZ => 0
  | BIC e c r => Ωs ^ I e * BS_denote c + I r

/-- Rocq: `Notation.BachmannIdxCantor.I_complete`. -/
theorem I_complete : ∀ T : BIdx, Complete (I T)
  | BIZ => zero_complete
  | BIC e c r =>
    add_complete (mul_complete (pow_complete Ωs_pos Ωs_complete (I_complete e)) _ (BS_complete c))
      (I_complete r)

/-- Rocq: `Notation.BachmannIdxCantor.pow_pos`. -/
theorem pow_pos' (a : Ordinal.{0}) : 0 < Ωs ^ a := pow_pos _ _

/-- `Ωs^a · c + t < Ωs^a · (c+1)` when `t < Ωs^a`.
Rocq: `Notation.BachmannIdxCantor.term_lt_succ`. -/
theorem term_lt_succ (a c t : Ordinal.{0}) (Ht : t < Ωs ^ a) : Ωs ^ a * c + t < Ωs ^ a * succ c :=
  lt_of_lt_of_le (add_lt_add_left _ Ht) (mul_succ _ _).ge

/-- Rocq: `Notation.BachmannIdxCantor.term_lt_pow`. -/
theorem term_lt_pow (a b c t : Ordinal.{0}) (Hc : c < Ωs) (Hab : a < b) (Ht : t < Ωs ^ a) :
    Ωs ^ a * c + t < Ωs ^ b :=
  lt_of_lt_of_le (term_lt_succ a c t Ht)
    (le_trans (mul_le_mul_left _ (succ_least Hc))
      (le_trans (pow_succ a Ωs_pos).ge (pow_le_pow_right _ (succ_least Hab))))

/-- Rocq: `Notation.BachmannIdxCantor.pow_le_term`. -/
theorem pow_le_term (a c t : Ordinal.{0}) (Hc : 0 < c) : Ωs ^ a ≤ Ωs ^ a * c + t :=
  le_trans (mul_one _).ge (le_trans (mul_le_mul_left _ (succ_least Hc)) (le_add_right _ _))

/-- Rocq: `Notation.BachmannIdxCantor.ieq_I`. -/
theorem ieq_I {T T' : BIdx} (H : ieq T T') : I T ≈ I T' := by
  induction H with
  | nil => exact equiv_refl _
  | cons e c r e' c' r' _ hc _ ihe ihr =>
    exact add_congr (mul_congr (pow_congr (equiv_refl _) ihe) hc) ihr

/-- Rocq: `Notation.BachmannIdxCantor.lead_lt`. -/
def lead_lt (T a : BIdx) : Prop :=
  match T with
  | BIZ => True
  | BIC e _ _ => ilt e a

theorem size_re (e : BIdx) (c : BSmall) (r : BIdx) : BI_size r + BI_size e < BI_size (BIC e c r) := by
  show BI_size r + BI_size e < BI_size e + BS_size c + BI_size r + 1
  rw [Nat.add_comm (BI_size r)]
  exact Nat.lt_succ_of_le (Nat.add_le_add_right (Nat.le_add_right _ _) _)

theorem lt_pred_add {a b c n : Nat} (h : b + c < n + 1) (ha : a < b) : a < n :=
  Nat.lt_of_lt_of_le ha (Nat.le_of_lt_succ (Nat.lt_of_le_of_lt (Nat.le_add_right b c) h))

/-- Rocq: `Notation.BachmannIdxCantor.ilt_I_aux`. -/
theorem ilt_I_aux (n : Nat) :
    (∀ x y, BI_size x + BI_size y < n → BI_nf x → BI_nf y → ilt x y → I x < I y) ∧
    (∀ T a, BI_size T + BI_size a < n → BI_nf T → BI_nf a → lead_lt T a → I T < Ωs ^ I a) := by
  induction n with
  | zero => exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨IH1, IH2⟩ := ih
    refine ⟨fun x y Hsz Hx Hy Hlt => ?_, fun T a Hsz HT Ha Hl => ?_⟩
    · cases Hlt with
      | nil e' c' r' =>
        exact lt_of_lt_of_le (pow_pos' _) (pow_le_term _ _ _ Hy.2.2.1)
      | exp e c r e' c' r' Hee =>
        obtain ⟨He, Hc, _, Hr, Hl⟩ := Hx
        obtain ⟨He', _, Hc', _⟩ := Hy
        refine lt_of_lt_of_le ?_ (pow_le_term _ _ _ Hc')
        refine term_lt_pow _ _ _ _ (BS_lt_Ωs _ Hc)
          (IH1 _ _ (size_add_lt Hsz (size_C_e _ _ _) (Nat.le_of_lt (size_C_e _ _ _))) He He' Hee) ?_
        exact IH2 _ _ (lt_pred_add Hsz (size_re _ _ _)) Hr He (by cases r <;> exact Hl)
      | coef e c r e' c' r' Hee Hcc =>
        obtain ⟨He, Hc, _, Hr, Hl⟩ := Hx
        show Ωs ^ I e * BS_denote c + I r < Ωs ^ I e' * BS_denote c' + I r'
        have Hie := ieq_I Hee
        refine lt_of_lt_of_le (term_lt_succ _ _ _
          (IH2 _ _ (lt_pred_add Hsz (size_re _ _ _)) Hr He (by cases r <;> exact Hl))) ?_
        refine le_trans (mul_le_mul (pow_congr (equiv_refl _) Hie).le (succ_least Hcc)) (le_add_right _ _)
      | tail e c r e' c' r' Hee Hcc Hrr =>
        obtain ⟨_, _, _, Hr, _⟩ := Hx
        obtain ⟨_, _, _, Hr', _⟩ := Hy
        show Ωs ^ I e * BS_denote c + I r < Ωs ^ I e' * BS_denote c' + I r'
        exact lt_of_le_of_lt (add_le_add (mul_congr (pow_congr (equiv_refl _) (ieq_I Hee)) Hcc).le (le_refl _))
          (add_lt_add_left _ (IH1 _ _ (size_add_lt Hsz (size_C_r _ _ _) (Nat.le_of_lt (size_C_r _ _ _)))
            Hr Hr' Hrr))
    · cases T with
      | BIZ => exact pow_pos' _
      | BIC e c r =>
        obtain ⟨He, Hc, _, Hr, Hlb⟩ := HT
        refine term_lt_pow _ _ _ _ (BS_lt_Ωs _ Hc)
          (IH1 _ _ (size_add_lt Hsz (size_C_e _ _ _) (Nat.le_refl _)) He Ha Hl) ?_
        exact IH2 _ _ (lt_pred_add Hsz (size_re _ _ _)) Hr He (by cases r <;> exact Hlb)

/-- Rocq: `Notation.BachmannIdxCantor.ilt_I`. -/
theorem ilt_I {x y : BIdx} (Hx : BI_nf x) (Hy : BI_nf y) (H : ilt x y) : I x < I y :=
  (ilt_I_aux (BI_size x + BI_size y + 1)).1 x y (Nat.lt_succ_self _) Hx Hy H

/-- Rocq: `Notation.BachmannIdxCantor.tail_lt`. -/
theorem tail_lt {T a : BIdx} (HT : BI_nf T) (Ha : BI_nf a) (H : lead_lt T a) : I T < Ωs ^ I a :=
  (ilt_I_aux (BI_size T + BI_size a + 1)).2 T a (Nat.lt_succ_self _) HT Ha H

/-! ## Comparison -/

/-- Rocq: `Notation.BachmannIdxCantor.icmp`. -/
def icmp (x y : BIdx) : Ordering := cmpI (BI_size x + BI_size y + 1) x y

/-- Rocq: `Notation.BachmannIdxCantor.icmp_ok`. -/
theorem icmp_ok {x y : BIdx} (Hx : BI_nf x) (Hy : BI_nf y) : cmpI_ok (icmp x y) x y :=
  (cmp_correct (BI_size x + BI_size y + 1)).2 x y (Nat.lt_succ_self _) Hx Hy

/-- Rocq: `Notation.BachmannIdxCantor.icmp_correct`. -/
theorem icmp_correct (x y : BIdx) (Hx : BI_nf x) (Hy : BI_nf y) :
    OrderingCorrect (icmp x y) (I x) (I y) := by
  have H := icmp_ok Hx Hy
  revert H
  cases icmp x y with
  | lt => exact fun H => ilt_I Hx Hy H
  | eq => exact fun H => ieq_I H
  | gt => exact fun H => ilt_I Hy Hx H

/-- Rocq: `Notation.BachmannIdxCantor.icmp_eq`. -/
theorem icmp_eq {x y : BIdx} (Hx : BI_nf x) (Hy : BI_nf y) (H : icmp x y = .eq) : x = y :=
  (cmp_eq (BI_size x + BI_size y + 1)).2 x y (Nat.lt_succ_self _) Hx Hy H

/-- Rocq: `Notation.BachmannIdxCantor.I_lt_ilt`. -/
theorem I_lt_ilt {x y : BIdx} (Hx : BI_nf x) (Hy : BI_nf y) (H : I x < I y) : ilt x y := by
  have Hok := icmp_ok Hx Hy
  have Hc := icmp_correct x y Hx Hy
  revert Hok Hc
  cases icmp x y with
  | lt => exact fun Hok _ => Hok
  | eq => exact fun _ Hc => absurd (lt_of_lt_of_le H Hc.ge) (lt_irrefl _)
  | gt => exact fun _ Hc => absurd (lt_trans H Hc) (lt_irrefl _)

/-- Rocq: `Notation.BachmannIdxCantor.I_inj`. -/
theorem I_inj {x y : BIdx} (Hx : BI_nf x) (Hy : BI_nf y) (H : I x ≈ I y) : x = y := by
  have Hc := icmp_correct x y Hx Hy
  have He := @icmp_eq x y Hx Hy
  revert Hc He
  cases icmp x y with
  | lt => exact fun Hc _ => absurd (lt_of_lt_of_le Hc H.ge) (lt_irrefl _)
  | eq => exact fun _ He => He rfl
  | gt => exact fun Hc _ => absurd (lt_of_lt_of_le Hc H.le) (lt_irrefl _)

/-! ## Absorbing `1+` -/

/-- Rocq: `Notation.BachmannIdxCantor.additively_closed_eq`. -/
theorem additively_closed_eq {x y : Ordinal.{0}} (Hxy : x ≈ y) (H : AdditivelyClosed x) : AdditivelyClosed y :=
  fun a b ha hb => lt_of_lt_of_le (H a b (lt_of_lt_of_le ha Hxy.ge) (lt_of_lt_of_le hb Hxy.ge)) Hxy.le

/-- Rocq: `Notation.BachmannIdxCantor.pow_closed`. -/
theorem pow_closed (a : Ordinal.{0}) (Ha : Complete a) : AdditivelyClosed (Ωs ^ a) :=
  additively_closed_eq (equiv_trans (pow_mul ω Ωs a) (pow_congr Ωs_fix (equiv_refl _)))
    (powOmega_additively_closed (mul_complete Ωs_complete a Ha))

/-- Rocq: `Notation.BachmannIdxCantor.pow_gt1`. -/
theorem pow_gt1 (a : Ordinal.{0}) (Ha : 0 < a) : 1 < Ωs ^ a :=
  lt_of_lt_of_le Ωs_gt1 (le_trans (pow_one' Ωs_pos).ge (pow_le_pow_right _ (succ_least Ha)))

/-- Rocq: `Notation.BachmannIdxCantor.onePlus_mul_closed`. -/
theorem onePlus_mul_closed (x : Ordinal.{0}) (Hx : AdditivelyClosed x) (H1 : 1 < x) :
    ∀ c : Ordinal.{0}, Complete c → 0 < c → 1 + x * c ≤ x * c := by
  intro c
  induction c using ltRec with
  | ind c IH =>
    intro Hc Hc0
    cases c with
    | mk C h =>
      obtain ⟨i0, _⟩ := lt_elim Hc0
      rw [mul_unfold]
      refine le_trans (add_continuous 1 C (fun i => x * h i + x) i0) (sup_least fun i => ?_)
      refine le_trans ?_ (sup_le (fun i => x * h i + x) i)
      refine le_trans (add_assoc 1 (x * h i) x).le ?_
      have Hci : Complete (h i) := complete_subord Hc i
      match complete_zeroDec Hci with
      | .inl Hz =>
        refine le_trans (add_le_add (add_le_add (le_refl 1)
          (le_trans (mul_le_mul_left x Hz) (mul_zero x).le)) (le_refl x)) ?_
        refine le_trans (add_le_add (add_zero 1).le (le_refl x)) ?_
        exact le_trans (additively_closed_collapse Hx H1) (le_add_left _ _)
      | .inr Hp =>
        exact add_le_add (IH (h i) (index_lt (mk C h) i) Hci Hp) (le_refl x)

/-! ## Ω times an index: `1 + e`, `e - 1`, `Ω·e`, `x + γ` -/

/-- Rocq: `Notation.BachmannIdxCantor.one`. -/
def one : BSmall := BN BIZ BZ

/-- Rocq: `Notation.BachmannIdxCantor.onep`. -/
def onep : BIdx → BIdx
  | BIZ => BIC BIZ one BIZ
  | BIC BIZ (BN BIZ y) r => BIC BIZ (BN BIZ (BN BIZ y)) r
  | BIC BIZ (BN (BIC a b c) y) r => BIC BIZ (BN (BIC a b c) y) r
  | BIC BIZ BZ r => BIC BIZ BZ r
  | BIC (BIC a b c) cc r => BIC (BIC a b c) cc r

/-- Rocq: `Notation.BachmannIdxCantor.pred1`. -/
def pred1 : BIdx → BIdx
  | BIZ => BIZ
  | BIC BIZ (BN BIZ BZ) r => r
  | BIC BIZ (BN BIZ (BN T y)) r => BIC BIZ (BN T y) r
  | BIC BIZ (BN (BIC a b c) y) r => BIC BIZ (BN (BIC a b c) y) r
  | BIC BIZ BZ r => BIC BIZ BZ r
  | BIC (BIC a b c) cc r => BIC (BIC a b c) cc r

/-- Rocq: `Notation.BachmannIdxCantor.nf_exp0_tail`. -/
theorem nf_exp0_tail (c : BSmall) (r : BIdx) (H : BI_nf (BIC BIZ c r)) : r = BIZ := by
  cases r with
  | BIZ => rfl
  | BIC e2 c2 r2 => exact (nomatch H.2.2.2.2)

/-- Rocq: `Notation.BachmannIdxCantor.BS_denote_BZ`. -/
theorem BS_denote_BZ : BS_denote BZ = 0 := rfl

/-- Rocq: `Notation.BachmannIdxCantor.one_nf`. -/
theorem one_nf : BS_nf one := ⟨trivial, trivial, BS_pos BIZ BZ, trivial⟩

/-- Rocq: `Notation.BachmannIdxCantor.one_pos`. -/
theorem one_pos : 0 < BS_denote one := BS_pos BIZ BZ

/-- Rocq: `Notation.BachmannIdxCantor.BN_onePlus_nf`. -/
theorem BN_onePlus_nf (y : BSmall) (H : BS_nf (BN BIZ y)) : BS_nf (BN BIZ (BN BIZ y)) :=
  ⟨trivial, H, lt_of_le_of_lt (BS_denote_onePlus y).le
    (lt_of_lt_of_le (add_lt_add_left 1 H.2.2.1) (BS_denote_onePlus (BN BIZ y)).ge), trivial⟩

/-- A normal `1 + y` has `y` finite: zero or another `1 + y'`.
Rocq: `Notation.BachmannIdxCantor.BS_fin`. -/
theorem BS_fin (y : BSmall) (H : BS_nf (BN BIZ y)) : y = BZ ∨ ∃ y', y = BN BIZ y' := by
  obtain ⟨_, Hy, Hlt, _⟩ := H
  cases y with
  | BZ => exact .inl rfl
  | BN T z =>
    cases T with
    | BIZ => exact .inr ⟨z, rfl⟩
    | BIC e c r =>
      exfalso
      obtain ⟨HT, _, _, _⟩ := Hy
      have Habs := bphi_onePlus_absorb (BI_denote (BIC e c r)) (BS_denote z) (BI_good _)
        (BI_inh e c r HT.2.2.1) (BS_complete z)
      exact lt_irrefl _ (lt_of_lt_of_le Hlt (le_trans (BS_denote_onePlus _).le Habs.le))

/-- Rocq: `Notation.BachmannIdxCantor.onep_nf`. -/
theorem onep_nf (e : BIdx) (H : BI_nf e) : BI_nf (onep e) := by
  match e, H with
  | BIZ, _ => exact ⟨trivial, one_nf, one_pos, trivial, trivial⟩
  | BIC (BIC _ _ _) _ _, H => exact H
  | BIC BIZ BZ _, H => exact H
  | BIC BIZ (BN (BIC _ _ _) _) _, H => exact H
  | BIC BIZ (BN BIZ y) r, ⟨Hf, Hc, _, Hr, Hl⟩ =>
    exact ⟨trivial, BN_onePlus_nf y Hc, BS_pos _ _, Hr, Hl⟩

/-- Rocq: `Notation.BachmannIdxCantor.onep_ne`. -/
theorem onep_ne (e : BIdx) : onep e ≠ BIZ := by
  match e with
  | BIZ => exact fun h => nomatch h
  | BIC (BIC _ _ _) _ _ => exact fun h => nomatch h
  | BIC BIZ BZ _ => exact fun h => nomatch h
  | BIC BIZ (BN (BIC _ _ _) _) _ => exact fun h => nomatch h
  | BIC BIZ (BN BIZ _) _ => exact fun h => nomatch h

/-- Rocq: `Notation.BachmannIdxCantor.I_onep`. -/
theorem I_onep (e : BIdx) (H : BI_nf e) : I (onep e) ≈ 1 + I e := by
  match e, H with
  | BIZ, _ =>
    show Ωs ^ (0 : Ordinal.{0}) * BS_denote one + 0 ≈ 1 + 0
    refine equiv_trans (add_zero _) (equiv_trans (mul_congr (pow_zero _) (equiv_refl _))
      (equiv_trans (one_mul _) (equiv_trans (BS_denote_onePlus BZ) ?_)))
    exact equiv_refl _
  | BIC BIZ BZ r, H => exact absurd H.2.2.1 (lt_irrefl _)
  | BIC BIZ (BN BIZ y) r, H =>
    have Er := nf_exp0_tail _ _ H
    subst Er
    show Ωs ^ (0 : Ordinal.{0}) * BS_denote (BN BIZ (BN BIZ y)) + 0 ≈
      1 + (Ωs ^ (0 : Ordinal.{0}) * BS_denote (BN BIZ y) + 0)
    exact equiv_trans (add_zero _) (equiv_trans (equiv_trans (mul_congr (pow_zero _) (equiv_refl _)) (one_mul _))
      (equiv_trans (BS_denote_onePlus _) (add_congr (equiv_refl 1)
        (equiv_symm (equiv_trans (add_zero _) (equiv_trans (mul_congr (pow_zero _) (equiv_refl _)) (one_mul _)))))))
  | BIC BIZ (BN (BIC e2 c2 r2) y) r, H =>
    have Er := nf_exp0_tail _ _ H
    subst Er
    obtain ⟨_, Hc, _⟩ := H
    obtain ⟨HT, _, _⟩ := Hc
    show Ωs ^ (0 : Ordinal.{0}) * BS_denote (BN (BIC e2 c2 r2) y) + 0 ≈
      1 + (Ωs ^ (0 : Ordinal.{0}) * BS_denote (BN (BIC e2 c2 r2) y) + 0)
    have E : Ωs ^ (0 : Ordinal.{0}) * BS_denote (BN (BIC e2 c2 r2) y) + 0 ≈ BS_denote (BN (BIC e2 c2 r2) y) :=
      equiv_trans (add_zero _) (equiv_trans (mul_congr (pow_zero _) (equiv_refl _)) (one_mul _))
    refine equiv_trans E (equiv_trans (equiv_symm ?_) (add_congr (equiv_refl 1) (equiv_symm E)))
    exact bphi_onePlus_absorb (BI_denote (BIC e2 c2 r2)) (BS_denote y) (BI_good _)
      (BI_inh e2 c2 r2 HT.2.2.1) (BS_complete y)
  | BIC (BIC f1 c1 r1) c r, H =>
    obtain ⟨Hf, Hc, Hc0, _⟩ := H
    show Ωs ^ I (BIC f1 c1 r1) * BS_denote c + I r ≈ 1 + (Ωs ^ I (BIC f1 c1 r1) * BS_denote c + I r)
    refine equiv_intro (le_add_left _ _) ?_
    refine le_trans (add_assoc _ _ _).le (add_le_add ?_ (le_refl _))
    exact onePlus_mul_closed _ (pow_closed _ (I_complete _))
      (pow_gt1 _ (ilt_I (x := BIZ) trivial Hf (.nil _ _ _))) _ (BS_complete c) Hc0

/-- Rocq: `Notation.BachmannIdxCantor.onep_pred1`. -/
theorem onep_pred1 (e : BIdx) (H : BI_nf e) (Hne : e ≠ BIZ) : onep (pred1 e) = e ∧ BI_nf (pred1 e) := by
  match e, H, Hne with
  | BIZ, _, Hne => exact absurd rfl Hne
  | BIC (BIC _ _ _) _ _, H, _ => exact ⟨rfl, H⟩
  | BIC BIZ BZ _, H, _ => exact ⟨rfl, H⟩
  | BIC BIZ (BN (BIC _ _ _) _) _, H, _ => exact ⟨rfl, H⟩
  | BIC BIZ (BN BIZ y) r, H, _ =>
    have Er := nf_exp0_tail _ _ H
    subst Er
    have Hy : BS_nf (BN BIZ y) := H.2.1
    match y, Hy with
    | BZ, _ => exact ⟨rfl, trivial⟩
    | BN (BIC _ _ _) _, Hy =>
      exact absurd (BS_fin _ Hy) (fun h => match h with | .inl h => nomatch h | .inr ⟨_, h⟩ => nomatch h)
    | BN BIZ y', Hy =>
      exact ⟨rfl, trivial, Hy.2.1, BS_pos _ _, trivial, trivial⟩

/-- Rocq: `Notation.BachmannIdxCantor.I_pred1`. -/
theorem I_pred1 (e : BIdx) (H : BI_nf e) (Hne : e ≠ BIZ) : 1 + I (pred1 e) ≈ I e := by
  obtain ⟨E, Hn⟩ := onep_pred1 e H Hne
  have := I_onep (pred1 e) Hn
  rw [E] at this
  exact equiv_symm this

/-- Rocq: `Notation.BachmannIdxCantor.omul1`. -/
def omul1 : BIdx → BIdx
  | BIZ => BIZ
  | BIC f c r => BIC (onep f) c (omul1 r)

/-- Rocq: `Notation.BachmannIdxCantor.divΩ`. -/
def divΩ : BIdx → BIdx
  | BIZ => BIZ
  | BIC f c r => BIC (pred1 f) c (divΩ r)

/-- All Ω-exponents are nonzero. Rocq: `Notation.BachmannIdxCantor.nzx`. -/
def nzx : BIdx → Prop
  | BIZ => True
  | BIC f _ r => f ≠ BIZ ∧ nzx r

/-- Rocq: `Notation.BachmannIdxCantor.Ωs_pow_succ`. -/
theorem Ωs_pow_succ (a : Ordinal.{0}) : Ωs * Ωs ^ a ≈ Ωs ^ (1 + a) :=
  equiv_symm (equiv_trans (pow_add Ωs 1 a) (mul_congr (pow_one' Ωs_pos) (equiv_refl _)))

/-- Rocq: `Notation.BachmannIdxCantor.I_omul1`. -/
theorem I_omul1 : ∀ e : BIdx, BI_nf e → I (omul1 e) ≈ Ωs * I e
  | BIZ, _ => equiv_symm (mul_zero Ωs)
  | BIC f _ r, ⟨Hf, _, _, Hr, _⟩ =>
    equiv_symm (equiv_trans (mul_add Ωs _ _) (add_congr
      (equiv_trans (mul_assoc _ _ _) (mul_congr (equiv_trans (Ωs_pow_succ _)
        (pow_congr (equiv_refl _) (equiv_symm (I_onep f Hf)))) (equiv_refl _)))
      (equiv_symm (I_omul1 r Hr))))

/-- Rocq: `Notation.BachmannIdxCantor.onep_lt`. -/
theorem onep_lt (f2 f : BIdx) (H2 : BI_nf f2) (H : BI_nf f) (Hlt : ilt f2 f) : ilt (onep f2) (onep f) :=
  I_lt_ilt (onep_nf _ H2) (onep_nf _ H)
    (lt_of_le_of_lt (I_onep _ H2).le (lt_of_lt_of_le (add_lt_add_left 1 (ilt_I H2 H Hlt)) (I_onep _ H).ge))

/-- Rocq: `Notation.BachmannIdxCantor.omul1_nf`. -/
theorem omul1_nf : ∀ e : BIdx, BI_nf e → BI_nf (omul1 e) ∧ nzx (omul1 e)
  | BIZ, _ => ⟨trivial, trivial⟩
  | BIC f c r, ⟨Hf, Hc, Hc0, Hr, Hl⟩ => by
    obtain ⟨IH1, IH2⟩ := omul1_nf r Hr
    refine ⟨⟨onep_nf f Hf, Hc, Hc0, IH1, ?_⟩, onep_ne f, IH2⟩
    cases r with
    | BIZ => exact trivial
    | BIC f2 c2 r2 => exact onep_lt f2 f Hr.1 Hf Hl

/-- Rocq: `Notation.BachmannIdxCantor.omul1_divΩ`. -/
theorem omul1_divΩ : ∀ x : BIdx, BI_nf x → nzx x → omul1 (divΩ x) = x
  | BIZ, _, _ => rfl
  | BIC f c r, ⟨Hfn, _, _, Hr, _⟩, ⟨Hf, Hz⟩ => by
    show BIC (onep (pred1 f)) c (omul1 (divΩ r)) = BIC f c r
    rw [(onep_pred1 f Hfn Hf).1, omul1_divΩ r Hr Hz]

/-- Rocq: `Notation.BachmannIdxCantor.pred1_lt`. -/
theorem pred1_lt (f2 f : BIdx) (H2 : BI_nf f2) (H : BI_nf f) (Hn2 : f2 ≠ BIZ) (Hn : f ≠ BIZ)
    (Hlt : ilt f2 f) : ilt (pred1 f2) (pred1 f) :=
  I_lt_ilt (onep_pred1 f2 H2 Hn2).2 (onep_pred1 f H Hn).2
    (onePlus_lt_cancel _ _ (lt_of_le_of_lt (I_pred1 f2 H2 Hn2).le
      (lt_of_lt_of_le (ilt_I H2 H Hlt) (I_pred1 f H Hn).ge)))

/-- Rocq: `Notation.BachmannIdxCantor.divΩ_nf`. -/
theorem divΩ_nf : ∀ x : BIdx, BI_nf x → nzx x → BI_nf (divΩ x)
  | BIZ, _, _ => trivial
  | BIC f c r, ⟨Hfn, Hc, Hc0, Hr, Hl⟩, ⟨Hf, Hz⟩ => by
    refine ⟨(onep_pred1 f Hfn Hf).2, Hc, Hc0, divΩ_nf r Hr Hz, ?_⟩
    cases r with
    | BIZ => exact trivial
    | BIC f2 c2 r2 => exact pred1_lt f2 f Hr.1 Hfn Hz.1 Hf Hl

/-- Rocq: `Notation.BachmannIdxCantor.app0`. -/
def app0 : BIdx → BSmall → BIdx
  | BIZ, BZ => BIZ
  | BIZ, BN T y => BIC BIZ (BN T y) BIZ
  | BIC f c r, g => BIC f c (app0 r g)

/-- Rocq: `Notation.BachmannIdxCantor.I_app0`. -/
theorem I_app0 : ∀ (x : BIdx) (g : BSmall), I (app0 x g) ≈ I x + BS_denote g
  | BIZ, BZ => equiv_symm (add_zero _)
  | BIZ, BN T y =>
    show Ωs ^ (0 : Ordinal.{0}) * BS_denote (BN T y) + 0 ≈ 0 + BS_denote (BN T y) from
    equiv_trans (add_zero _) (equiv_trans (equiv_trans (mul_congr (pow_zero _) (equiv_refl _)) (one_mul _))
      (equiv_symm (zero_add _)))
  | BIC _ _ r, g =>
    equiv_trans (add_congr (equiv_refl _) (I_app0 r g)) (add_assoc _ _ _)

/-- Rocq: `Notation.BachmannIdxCantor.app0_nf`. -/
theorem app0_nf : ∀ (x : BIdx) (g : BSmall), BI_nf x → nzx x → BS_nf g →
    BI_nf (app0 x g) ∧ ∀ f, f ≠ BIZ → lead_below x f → lead_below (app0 x g) f
  | BIZ, BZ, _, _, _ => ⟨trivial, fun _ _ h => h⟩
  | BIZ, BN T y, _, _, Hg =>
    ⟨⟨trivial, Hg, BS_pos _ _, trivial, trivial⟩, fun f Hf _ => by
      cases f with
      | BIZ => exact absurd rfl Hf
      | BIC _ _ _ => exact .nil _ _ _⟩
  | BIC f c r, g, ⟨Hfn, Hc, Hc0, Hr, Hl⟩, ⟨Hf, Hz⟩, Hg => by
    obtain ⟨IH1, IH2⟩ := app0_nf r g Hr Hz Hg
    exact ⟨⟨Hfn, Hc, Hc0, IH1, IH2 f Hf Hl⟩, fun _ _ h => h⟩

/-- Splitting an exponent `Ωs·a + γ` into `a` and `γ`. Rocq: `Notation.BachmannIdxCantor.splitT`. -/
def splitT : BIdx → BIdx × BSmall
  | BIZ => (BIZ, BZ)
  | BIC BIZ c _ => (BIZ, c)
  | BIC (BIC a b c') c r => (BIC (BIC a b c') c (splitT r).1, (splitT r).2)

/-- Rocq: `Notation.BachmannIdxCantor.splitT_spec`. -/
theorem splitT_spec : ∀ d : BIdx, BI_nf d →
    app0 (splitT d).1 (splitT d).2 = d ∧ nzx (splitT d).1 ∧ BI_nf (splitT d).1 ∧ BS_nf (splitT d).2 ∧
      ∀ f, lead_below d f → lead_below (splitT d).1 f
  | BIZ, _ => ⟨rfl, trivial, trivial, trivial, fun _ _ => trivial⟩
  | BIC BIZ c r, H => by
    have Er := nf_exp0_tail _ _ H
    subst Er
    obtain ⟨_, Hc, Hc0, _⟩ := H
    cases c with
    | BZ => exact absurd Hc0 (lt_irrefl _)
    | BN T y => exact ⟨rfl, trivial, trivial, Hc, fun _ _ => trivial⟩
  | BIC (BIC f1 c1 r1) c r, ⟨Hfn, Hc, Hc0, Hr, Hl⟩ => by
    obtain ⟨E, Hz, Hn, Hg, Hlb⟩ := splitT_spec r Hr
    refine ⟨?_, ⟨fun h => (nomatch h), Hz⟩, ⟨Hfn, Hc, Hc0, Hn, Hlb _ Hl⟩, Hg, fun _ h => h⟩
    show BIC (BIC f1 c1 r1) c (app0 (splitT r).1 (splitT r).2) = BIC (BIC f1 c1 r1) c r
    rw [E]

/-- Rocq: `Notation.BachmannIdxCantor.splitD`. -/
def splitD (d : BIdx) : BIdx × BSmall := (divΩ (splitT d).1, (splitT d).2)

/-- Rocq: `Notation.BachmannIdxCantor.I_splitD`. -/
theorem I_splitD (d : BIdx) (H : BI_nf d) : I d ≈ Ωs * I (splitD d).1 + BS_denote (splitD d).2 := by
  obtain ⟨E, Hz, Hn, _, _⟩ := splitT_spec d H
  have h1 : I (app0 (splitT d).1 (splitT d).2) ≈ I (splitT d).1 + BS_denote (splitT d).2 := I_app0 _ _
  rw [E] at h1
  have h2 : I (splitT d).1 ≈ Ωs * I (divΩ (splitT d).1) := by
    have h := I_omul1 (divΩ (splitT d).1) (divΩ_nf _ Hn Hz)
    rw [omul1_divΩ _ Hn Hz] at h
    exact h
  exact equiv_trans h1 (add_congr h2 (equiv_refl _))

/-- Rocq: `Notation.BachmannIdxCantor.splitD_nf`. -/
theorem splitD_nf (d : BIdx) (H : BI_nf d) : BI_nf (splitD d).1 ∧ BS_nf (splitD d).2 :=
  let ⟨_, Hz, Hn, Hg, _⟩ := splitT_spec d H
  ⟨divΩ_nf _ Hn Hz, Hg⟩

/-- Rocq: `Notation.BachmannIdxCantor.D`. -/
def D (e : BIdx) (g : BSmall) : BIdx := app0 (omul1 e) g

/-- Rocq: `Notation.BachmannIdxCantor.I_D`. -/
theorem I_D (e : BIdx) (g : BSmall) (H : BI_nf e) : I (D e g) ≈ Ωs * I e + BS_denote g :=
  equiv_trans (I_app0 _ _) (add_congr (I_omul1 e H) (equiv_refl _))

/-- Rocq: `Notation.BachmannIdxCantor.D_nf`. -/
theorem D_nf (e : BIdx) (g : BSmall) (He : BI_nf e) (Hg : BS_nf g) : BI_nf (D e g) :=
  let ⟨H1, H2⟩ := omul1_nf e He
  (app0_nf _ _ H1 H2 Hg).1

/-! ## Decomposition -/

/-- Rocq: `Notation.BachmannIdxCantor.pow_split`. -/
theorem pow_split (a g : Ordinal.{0}) : Ωs ^ a * ω ^ g ≈ ω ^ (Ωs * a + g) :=
  equiv_symm (equiv_trans (pow_add ω _ g)
    (mul_congr (equiv_trans (pow_mul ω Ωs a) (pow_congr Ωs_fix (equiv_refl _))) (equiv_refl _)))

/-- Rocq: `Notation.BachmannIdxCantor.BI_decompose`. -/
def BI_decompose : BIdx → List BIdx
  | BIZ => []
  | BIC e c r => (BS_decompose c).map (D e) ++ BI_decompose r

/-- Rocq: `Notation.BachmannIdxCantor.each_In`. -/
theorem each_In {A : Type} (P : A → Prop) : ∀ (xs : List A) (x : A), Each P xs → x ∈ xs → P x
  | _ :: _, _, ⟨h, _⟩, .head _ => h
  | _ :: ys, x, ⟨_, h⟩, .tail _ hx => each_In P ys x h hx

/-- Rocq: `Notation.BachmannIdxCantor.each_app'`. -/
theorem each_app' {A : Type} (P : A → Prop) (xs ys : List A) (H1 : Each P xs) (H2 : Each P ys) :
    Each P (xs ++ ys) :=
  (CantorDecomposition.each_app P xs ys).2 ⟨H1, H2⟩

theorem mem_app_or {A : Type} {x : A} : ∀ {xs ys : List A}, x ∈ xs ++ ys → x ∈ xs ∨ x ∈ ys
  | [], _, h => .inr h
  | _ :: _, _, .head _ => .inl (.head _)
  | _ :: xs, _, .tail _ h =>
    match mem_app_or (xs := xs) h with
    | .inl h => .inl (.tail _ h)
    | .inr h => .inr h

theorem mem_map_inv {A B : Type} {g : A → B} {y : B} : ∀ {xs : List A}, y ∈ xs.map g → ∃ x, x ∈ xs ∧ g x = y
  | _ :: _, .head _ => ⟨_, .head _, rfl⟩
  | _ :: _, .tail _ h => let ⟨x, hx, e⟩ := mem_map_inv h; ⟨x, .tail _ hx, e⟩

/-- Rocq: `Notation.BachmannIdxCantor.cd_app`. -/
theorem cd_app : ∀ xs ys : List BIdx, cantorDenote I (xs ++ ys) ≈ cantorDenote I xs + cantorDenote I ys
  | [], _ => equiv_symm (zero_add _)
  | _ :: xs, ys => equiv_trans (add_congr (equiv_refl _) (cd_app xs ys)) (add_assoc _ _ _)

/-- Rocq: `Notation.BachmannIdxCantor.cd_map_D`. -/
theorem cd_map_D (e : BIdx) (He : BI_nf e) : ∀ gs : List BSmall, Each BS_nf gs →
    cantorDenote I (gs.map (D e)) ≈ Ωs ^ I e * cantorDenote BS_denote gs
  | [], _ => equiv_symm (mul_zero _)
  | g :: gs, ⟨_, Hgs⟩ =>
    equiv_trans (add_congr (equiv_trans (pow_congr (equiv_refl _) (I_D e g He)) (equiv_symm (pow_split _ _)))
      (cd_map_D e He gs Hgs)) (equiv_symm (mul_add _ _ _))

/-- Rocq: `Notation.BachmannIdxCantor.cantor_ordered_app`. -/
theorem cantor_ordered_app {A : Type} (f : A → Ordinal.{0}) : ∀ xs ys : List A,
    CantorOrdered f xs → CantorOrdered f ys → (∀ x y, x ∈ xs → y ∈ ys → f y ≤ f x) →
    CantorOrdered f (xs ++ ys)
  | [], _, _, Hy, _ => Hy
  | x1 :: xs1, ys, ⟨H1, H2⟩, Hy, Hxy => by
    refine ⟨?_, cantor_ordered_app f xs1 ys H2 Hy (fun x y hx hy => Hxy x y (.tail _ hx) hy)⟩
    cases xs1 with
    | nil =>
      cases ys with
      | nil => exact trivial
      | cons y _ => exact Hxy x1 y (.head _) (.head _)
    | cons x2 _ => exact H1

/-- Rocq: `Notation.BachmannIdxCantor.ordered_map_D`. -/
theorem ordered_map_D (e : BIdx) (He : BI_nf e) : ∀ gs : List BSmall, Each BS_nf gs →
    CantorOrdered BS_denote gs → CantorOrdered I (gs.map (D e))
  | [], _, _ => trivial
  | g1 :: gs, ⟨_, Hgs⟩, ⟨Ho1, Ho2⟩ => by
    refine ⟨?_, ordered_map_D e He gs Hgs Ho2⟩
    cases gs with
    | nil => exact trivial
    | cons g2 _ =>
      exact le_trans (I_D e g2 He).le (le_trans (add_le_add (le_refl _) Ho1) (I_D e g1 He).ge)

/-- Rocq: `Notation.BachmannIdxCantor.decomp_bound`. -/
theorem decomp_bound : ∀ (r e : BIdx), BI_nf r → BI_nf e → lead_lt r e →
    ∀ y, y ∈ BI_decompose r → I y < Ωs * I e
  | BIZ, _, _, _, _, _, h => nomatch h
  | BIC e2 c2 r2, e, ⟨He2, Hc2, _, Hr2, Hl2⟩, He, Hl, y, Hy => by
    have Hle : Ωs * succ (I e2) ≤ Ωs * I e := mul_le_mul_left _ (succ_least (ilt_I He2 He Hl))
    match mem_app_or Hy with
    | .inl Hy =>
      obtain ⟨g, Hg, E⟩ := mem_map_inv Hy
      subst E
      have Hgn : BS_nf g := each_In _ _ _ (BS_has_cantor_decomposition.decompose_correct c2 Hc2).1 Hg
      refine lt_of_le_of_lt (I_D e2 g He2).le (lt_of_lt_of_le ?_ Hle)
      exact lt_of_lt_of_le (add_lt_add_left _ (BS_lt_Ωs g Hgn)) (mul_succ _ _).ge
    | .inr Hy =>
      refine lt_of_lt_of_le (decomp_bound r2 e2 Hr2 He2 (by cases r2 <;> exact Hl2) y Hy) ?_
      exact le_trans (mul_le_mul_left _ (le_of_lt (succ_lt _))) Hle

theorem each_map_D (e : BIdx) (He : BI_nf e) : ∀ gs : List BSmall, Each BS_nf gs → Each BI_nf (gs.map (D e))
  | [], _ => trivial
  | g :: gs, ⟨Hg, Hgs⟩ => ⟨D_nf e g He Hg, each_map_D e He gs Hgs⟩

/-- Rocq: `Notation.BachmannIdxCantor.BI_decompose_correct`. -/
theorem BI_decompose_correct : ∀ x : BIdx, BI_nf x →
    Each BI_nf (BI_decompose x) ∧ CantorOrdered I (BI_decompose x) ∧ I x ≈ cantorDenote I (BI_decompose x)
  | BIZ, _ => ⟨trivial, trivial, equiv_refl _⟩
  | BIC e c r, ⟨He, Hc, _, Hr, Hl⟩ => by
    obtain ⟨Hd1, Hd2, Hd3⟩ := BS_has_cantor_decomposition.decompose_correct c Hc
    obtain ⟨IH1, IH2, IH3⟩ := BI_decompose_correct r Hr
    refine ⟨each_app' _ _ _ (each_map_D e He _ Hd1) IH1, ?_, ?_⟩
    · refine cantor_ordered_app I _ _ (ordered_map_D e He _ Hd1 Hd2) IH2 (fun x y Hx Hy => ?_)
      obtain ⟨g, _, E⟩ := mem_map_inv Hx
      subst E
      refine le_of_lt (lt_of_lt_of_le (decomp_bound r e Hr He (by cases r <;> exact Hl) y Hy) ?_)
      exact le_trans (le_add_right _ _) (I_D e g He).ge
    · show Ωs ^ I e * BS_denote c + I r ≈ cantorDenote I ((BS_decompose c).map (D e) ++ BI_decompose r)
      exact equiv_trans (add_congr (mul_congr (equiv_refl _) Hd3) IH3)
        (equiv_symm (equiv_trans (cd_app _ _) (add_congr (cd_map_D e He _ Hd1) (equiv_refl _))))

/-! ## Recomposition -/

/-- Rocq: `Notation.BachmannIdxCantor.wg`. -/
def wg (g : BSmall) : BSmall := BS_has_cantor_decomposition.recompose [g]

/-- Rocq: `Notation.BachmannIdxCantor.wg_spec`. -/
theorem wg_spec (g : BSmall) (Hg : BS_nf g) : BS_nf (wg g) ∧ BS_denote (wg g) ≈ ω ^ BS_denote g :=
  let h := BS_has_cantor_decomposition.recompose_correct [g] ⟨Hg, trivial⟩ ⟨trivial, trivial⟩
  ⟨h.1, equiv_trans (equiv_symm h.2) (add_zero _)⟩

/-- Rocq: `Notation.BachmannIdxCantor.BS_add_ok`. -/
theorem BS_add_ok (a b : BSmall) (Ha : BS_nf a) (Hb : BS_nf b) :
    BS_denote (BS_add a b) ≈ BS_denote a + BS_denote b ∧ BS_nf (BS_add a b) :=
  let h := BS_add_reflects (BS_denote a) a ⟨equiv_refl _, Ha⟩ (BS_denote b) b ⟨equiv_refl _, Hb⟩
  ⟨equiv_symm h.1, h.2⟩

/-- Rocq: `Notation.BachmannIdxCantor.addterm`. -/
def addterm (d acc : BIdx) : BIdx :=
  match acc with
  | BIZ => BIC (splitD d).1 (wg (splitD d).2) BIZ
  | BIC a' c' r' =>
    match icmp (splitD d).1 a' with
    | .lt => BIC (splitD d).1 (wg (splitD d).2) acc
    | .eq => BIC a' (BS_add (wg (splitD d).2) c') r'
    | .gt => BIC (splitD d).1 (wg (splitD d).2) acc

/-- Rocq: `Notation.BachmannIdxCantor.BI_recompose`. -/
def BI_recompose (ds : List BIdx) : BIdx := ds.foldr addterm BIZ

/-- Rocq: `Notation.BachmannIdxCantor.I_term`. -/
theorem I_term (d : BIdx) (Hd : BI_nf d) :
    Ωs ^ I (splitD d).1 * BS_denote (wg (splitD d).2) ≈ ω ^ I d :=
  let ⟨_, Hg⟩ := splitD_nf d Hd
  equiv_trans (mul_congr (equiv_refl _) (wg_spec _ Hg).2)
    (equiv_trans (pow_split _ _) (pow_congr (equiv_refl _) (equiv_symm (I_splitD d Hd))))

/-- Rocq: `Notation.BachmannIdxCantor.BI_recompose_correct`. -/
theorem BI_recompose_correct : ∀ ds : List BIdx, Each BI_nf ds → CantorOrdered I ds →
    BI_nf (BI_recompose ds) ∧ cantorDenote I ds ≈ I (BI_recompose ds) ∧
      ∀ d ds', ds = d :: ds' → ∃ c r, BI_recompose ds = BIC (splitD d).1 c r
  | [], _, _ => ⟨trivial, equiv_refl _, fun _ _ h => nomatch h⟩
  | d :: ds, ⟨Hd, Hn'⟩, ⟨Ho1, Ho'⟩ => by
    obtain ⟨IH1, IH2, IH3⟩ := BI_recompose_correct ds Hn' Ho'
    obtain ⟨Ha, Hg⟩ := splitD_nf d Hd
    obtain ⟨Hw1, Hw2⟩ := wg_spec _ Hg
    have Hw0 : 0 < BS_denote (wg (splitD d).2) := lt_of_lt_of_le (pow_pos _ _) Hw2.ge
    show BI_nf (addterm d (BI_recompose ds)) ∧ ω ^ I d + cantorDenote I ds ≈ I (addterm d (BI_recompose ds)) ∧
      ∀ d0 ds0, d :: ds = d0 :: ds0 → ∃ c r, addterm d (BI_recompose ds) = BIC (splitD d0).1 c r
    revert IH1 IH2 IH3
    cases Eacc : BI_recompose ds with
    | BIZ =>
      intro _ IH2 _
      refine ⟨⟨Ha, Hw1, Hw0, trivial, trivial⟩, ?_, fun d0 ds0 E => ?_⟩
      · show ω ^ I d + cantorDenote I ds ≈ Ωs ^ I (splitD d).1 * BS_denote (wg (splitD d).2) + 0
        exact equiv_trans (add_congr (equiv_refl _) IH2)
          (equiv_trans (add_zero _) (equiv_trans (equiv_symm (I_term d Hd)) (equiv_symm (add_zero _))))
      · cases E
        exact ⟨_, _, rfl⟩
    | BIC a' c' r' =>
      intro IH1 IH2 IH3
      cases ds with
      | nil => exact absurd Eacc (fun h => nomatch h)
      | cons d1 ds1 =>
        obtain ⟨c0, r0, E0⟩ := IH3 d1 ds1 rfl
        cases E0
        obtain ⟨Ha', Hc', _, Hr', Hl'⟩ := IH1
        have Hd1 : BI_nf d1 := Hn'.1
        have Hcmp := icmp_correct (splitD d).1 (splitD d1).1 Ha Ha'
        have Heq := @icmp_eq (splitD d).1 (splitD d1).1 Ha Ha'
        revert Hcmp Heq
        show OrderingCorrect (icmp (splitD d).1 (splitD d1).1) _ _ → (icmp (splitD d).1 (splitD d1).1 = .eq → _) →
          BI_nf (match icmp (splitD d).1 (splitD d1).1 with
            | .lt => BIC (splitD d).1 (wg (splitD d).2) (BIC (splitD d1).1 c' r')
            | .eq => BIC (splitD d1).1 (BS_add (wg (splitD d).2) c') r'
            | .gt => BIC (splitD d).1 (wg (splitD d).2) (BIC (splitD d1).1 c' r')) ∧
          ω ^ I d + cantorDenote I (d1 :: ds1) ≈ I (match icmp (splitD d).1 (splitD d1).1 with
            | .lt => BIC (splitD d).1 (wg (splitD d).2) (BIC (splitD d1).1 c' r')
            | .eq => BIC (splitD d1).1 (BS_add (wg (splitD d).2) c') r'
            | .gt => BIC (splitD d).1 (wg (splitD d).2) (BIC (splitD d1).1 c' r')) ∧
          ∀ d0 ds0, d :: d1 :: ds1 = d0 :: ds0 → ∃ c r, (match icmp (splitD d).1 (splitD d1).1 with
            | .lt => BIC (splitD d).1 (wg (splitD d).2) (BIC (splitD d1).1 c' r')
            | .eq => BIC (splitD d1).1 (BS_add (wg (splitD d).2) c') r'
            | .gt => BIC (splitD d).1 (wg (splitD d).2) (BIC (splitD d1).1 c' r')) = BIC (splitD d0).1 c r
        cases icmp (splitD d).1 (splitD d1).1 with
        | lt =>
          intro Hcmp _
          exfalso
          refine lt_irrefl (I d) (lt_of_le_of_lt (I_splitD d Hd).le (lt_of_lt_of_le ?_ Ho1))
          refine lt_of_lt_of_le (lt_of_lt_of_le (add_lt_add_left _ (BS_lt_Ωs _ Hg)) (mul_succ _ _).ge) ?_
          exact le_trans (mul_le_mul_left _ (succ_least Hcmp))
            (le_trans (le_add_right _ _) (I_splitD d1 Hd1).ge)
        | eq =>
          intro _ Heq
          have Ea := Heq rfl
          obtain ⟨Hs1, Hs2⟩ := BS_add_ok _ _ Hw1 Hc'
          refine ⟨⟨Ha', Hs2, lt_of_lt_of_le Hw0 (le_trans (le_add_right _ _) Hs1.ge), Hr', Hl'⟩, ?_,
            fun d0 ds0 E => ?_⟩
          · show ω ^ I d + cantorDenote I (d1 :: ds1) ≈
              Ωs ^ I (splitD d1).1 * BS_denote (BS_add (wg (splitD d).2) c') + I r'
            refine equiv_trans (add_congr (equiv_refl _) IH2) ?_
            show ω ^ I d + (Ωs ^ I (splitD d1).1 * BS_denote c' + I r') ≈ _
            refine equiv_trans (add_assoc _ _ _) (add_congr ?_ (equiv_refl _))
            refine equiv_symm (equiv_trans (mul_congr (equiv_refl _) Hs1) (equiv_trans (mul_add _ _ _) ?_))
            refine add_congr ?_ (equiv_refl _)
            rw [← Ea]
            exact I_term d Hd
          · cases E
            exact ⟨_, _, by rw [Ea]⟩
        | gt =>
          intro Hcmp _
          refine ⟨⟨Ha, Hw1, Hw0, ⟨Ha', Hc', ‹_›, Hr', Hl'⟩, I_lt_ilt Ha' Ha Hcmp⟩, ?_, fun d0 ds0 E => ?_⟩
          · show ω ^ I d + cantorDenote I (d1 :: ds1) ≈
              Ωs ^ I (splitD d).1 * BS_denote (wg (splitD d).2) + I (BIC (splitD d1).1 c' r')
            exact add_congr (equiv_symm (I_term d Hd)) IH2
          · cases E
            exact ⟨_, _, rfl⟩

/-- Rocq: `Notation.BachmannIdxCantor.BI_has_cantor_decomposition`. -/
def BI_has_cantor_decomposition : HasCantorDecomposition I BI_nf where
  compare := icmp
  decompose := BI_decompose
  recompose := BI_recompose
  complete := I_complete
  compare_correct := icmp_correct
  decompose_correct := BI_decompose_correct
  recompose_correct := fun xs h1 h2 =>
    ⟨(BI_recompose_correct xs h1 h2).1, (BI_recompose_correct xs h1 h2).2.1⟩

end BachmannNotation

end ConstructiveOrdinals
