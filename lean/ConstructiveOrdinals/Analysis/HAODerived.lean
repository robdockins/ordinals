import ConstructiveOrdinals.Analysis.HAO

/-!
# Derived rules of HAO

Port of `Ordinal/Analysis/HAODerived.v`.

Equality reasoning (symmetry, transitivity, congruence) by Leibniz's rule,
conversion chains, variants of the quantifier rules that take the instantiated
formula as an equation, and the case distinction `k = 0 ∨ ∃j k = S j`.
-/

namespace ConstructiveOrdinals.HAO

open SystemTO Ty Term Form

/-- Rocq: `Analysis.HAODerived.tsub_inst1_shift`. -/
theorem tsub_inst1_shift (r M : tm) : tsubst (inst1 r) (tsubst shiftSub M) = M := by
  rw [tsubst_comp]
  exact (tsub_ext (fun _ => rfl) M).trans (tsub_id M)

/-- Rocq: `Analysis.HAODerived.wsort_shift`. -/
theorem wsort_shift (Δ : Nat → sort) (s : sort) {t : tm} {T : sort} (H : wsort Δ t T) :
    wsort (scons s Δ) (tsubst shiftSub t) T :=
  wsort_subst (ssub_shift Δ s) H

section derived

variable {Δ : Nat → sort}

/-- Rocq: `Analysis.HAODerived.h_allE`. -/
theorem h_allE (Γ : List Form) (s : sort) (A : Form) (t : tm) {F : Form} (Ht : wsort Δ t s)
    (H : Prov Δ Γ (all s A)) (E : sub1 A t = F) : Prov Δ Γ F :=
  E ▸ .allE _ _ _ _ _ Ht H

/-- Rocq: `Analysis.HAODerived.h_exI`. -/
theorem h_exI (Γ : List Form) (s : sort) (A : Form) (t : tm) (Ht : wsort Δ t s) (HA : wf (scons s Δ) A)
    (H : Prov Δ Γ (sub1 A t)) : Prov Δ Γ (ex s A) :=
  .exI _ _ _ _ _ Ht HA H

/-- Rocq: `Analysis.HAODerived.h_leib`. -/
theorem h_leib (Γ : List Form) (A : Form) (s t : tm) {F G : Form} (HA : wf (scons sN Δ) A)
    (H1 : Prov Δ Γ (eq s t)) (E1 : sub1 A s = F) (E2 : sub1 A t = G) (H2 : Prov Δ Γ F) : Prov Δ Γ G := by
  subst E1; subst E2; exact .leib _ _ _ _ _ HA H1 H2

/-- Rocq: `Analysis.HAODerived.h_sym`. -/
theorem h_sym (Γ : List Form) {s t : tm} (Hs : wsort Δ s sN) (H : Prov Δ Γ (eq s t)) : Prov Δ Γ (eq t s) :=
  h_leib Γ (eq (tv 0) (tsubst shiftSub s)) s t ⟨ws_v' rfl, wsort_shift Δ sN Hs⟩ H
    (by show eq _ (tsubst (inst1 s) (tsubst shiftSub s)) = _; rw [tsub_inst1_shift]; rfl)
    (by show eq _ (tsubst (inst1 t) (tsubst shiftSub s)) = _; rw [tsub_inst1_shift]; rfl)
    (p_refl Γ Hs)

/-- Rocq: `Analysis.HAODerived.h_trans`. -/
theorem h_trans (Γ : List Form) {s t r : tm} (Hs : wsort Δ s sN) (H1 : Prov Δ Γ (eq s t))
    (H2 : Prov Δ Γ (eq t r)) : Prov Δ Γ (eq s r) :=
  h_leib Γ (eq (tsubst shiftSub s) (tv 0)) t r ⟨wsort_shift Δ sN Hs, ws_v' rfl⟩ H2
    (by show eq (tsubst (inst1 t) (tsubst shiftSub s)) _ = _; rw [tsub_inst1_shift]; rfl)
    (by show eq (tsubst (inst1 r) (tsubst shiftSub s)) _ = _; rw [tsub_inst1_shift]; rfl)
    H1

/-- Congruence: `K` has a hole at variable `0`. Rocq: `Analysis.HAODerived.h_congr`. -/
theorem h_congr (Γ : List Form) {K s t : tm} (HK : wsort (scons sN Δ) K sN) (Hs : wsort Δ s sN)
    (H : Prov Δ Γ (eq s t)) : Prov Δ Γ (eq (tsubst (inst1 s) K) (tsubst (inst1 t) K)) :=
  have HKs : wsort Δ (tsubst (inst1 s) K) sN := wsort_subst (ssub_inst1 Hs) HK
  h_leib Γ (eq (tsubst shiftSub (tsubst (inst1 s) K)) K) s t ⟨wsort_shift Δ sN HKs, HK⟩ H
    (by show eq (tsubst (inst1 s) (tsubst shiftSub (tsubst (inst1 s) K))) _ = _; rw [tsub_inst1_shift])
    (by show eq (tsubst (inst1 t) (tsubst shiftSub (tsubst (inst1 s) K))) _ = _; rw [tsub_inst1_shift])
    (p_refl Γ HKs)

/-- Rocq: `Analysis.HAODerived.h_conv`. -/
theorem h_conv (Γ : List Form) {s t : tm} (Hs : wsort Δ s sN) (Ht : wsort Δ t sN) (H : OStar s t) :
    Prov Δ Γ (eq s t) :=
  .oconv _ _ _ _ Hs Ht H

end derived

/-- `∀x (x = 0 ∨ ∃j x = S j)`, by induction. Rocq: `Analysis.HAODerived.casesF`. -/
def casesF : Form := disj (eq (tv 0) tz) (ex sN (eq (tv 1) (ts (tv 0))))

/-- Rocq: `Analysis.HAODerived.wf_casesF`. -/
theorem wf_casesF (Δ : Nat → sort) : wf (scons sN Δ) casesF :=
  ⟨⟨ws_v' rfl, .Z⟩, ⟨ws_v' rfl, .app _ _ _ _ .Suc (ws_v' rfl)⟩⟩

/-- Rocq: `Analysis.HAODerived.h_cases_all`. -/
theorem h_cases_all (Δ : Nat → sort) (Γ : List Form) : Prov Δ Γ (all sN casesF) :=
  .ind _ _ _ (wf_casesF Δ)
    (.orI1 _ _ _ _ ⟨.Z, .app _ _ _ _ .Suc (ws_v' rfl)⟩ (p_refl _ .Z))
    (.orI2 _ _ _ _ ⟨.app _ _ _ _ .Suc (ws_v' rfl), .Z⟩
      (h_exI _ sN _ (tv 0) (ws_v' rfl) ⟨.app _ _ _ _ .Suc (ws_v' rfl), .app _ _ _ _ .Suc (ws_v' rfl)⟩
        (p_refl _ (.app _ _ _ _ .Suc (ws_v' rfl)))))

/-- Rocq: `Analysis.HAODerived.h_cases`. -/
theorem h_cases (Δ : Nat → sort) (Γ : List Form) {k : tm} (Hk : wsort Δ k sN) :
    Prov Δ Γ (disj (eq k tz) (ex sN (eq (tsubst shiftSub k) (ts (tv 0))))) :=
  h_allE Γ sN casesF k Hk (h_cases_all Δ Γ) rfl

end ConstructiveOrdinals.HAO
