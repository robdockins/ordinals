import ConstructiveOrdinals.Analysis.HAO

/-!
# Consistency of HAO by Howard's functional interpretation

Port of `Ordinal/Analysis/DialecticaO.v`.

Howard extends Gödel's functional interpretation to abstract constructive
ordinals ("A system of abstract constructive ordinals", JSL 37, 1972): from a
proof in `HAO` (Heyting arithmetic with tree ordinals) it extracts terms of
T_O realizing the Dialectica matrix. This file follows `Dialectica`, which does
the same for Heyting arithmetic and T, with these changes:

- variables range over all finite types of T_O, and the terms of `HAO` are
  already terms of T_O, so their translation `tr` is the identity; conversion
  is realized because reduction is stable under substitution (`step_tsub`);
- induction on trees is realized by the recursor `R^O`, and its correctness is
  proved by induction on the ordinal of the tree, which decreases from
  `Sup f` to every branch `f n` (`μ_branch`);
- choice, in all types, is realized essentially by the identity.

What makes the interpretation sound is that closed terms of type `N` evaluate
to numerals and those of type `O` to constructors, which rests on strong
normalization of T_O below the Bachmann–Howard ordinal (`HowardMeasure`). So
the consistency of `HAO` follows from induction on notations below that
ordinal (`HAO_consistent`).

Lean notes: Rocq's `nth` with a default is `Dialectica.nthD`-style `nthD`,
and `Forall2` is `Forall2`, both defined in `SystemTOTerms`; Rocq's
`Forall (wf Δ) Γ` is `∀ B, B ∈ Γ → wf Δ B`.
-/

namespace ConstructiveOrdinals.DialecticaO

open SystemTO HAO Ty Term Form

/-- The type of a variable of sort `s`: the identity, kept from the
three-sorted version. Rocq: `Analysis.DialecticaO.sty`. -/
abbrev sty (s : sort) : Ty := s

/-- Rocq: `Analysis.DialecticaO.Vty`. -/
abbrev Vty (Δ : Nat → sort) : Nat → Ty := fun j => sty (Δ j)

/-- The terms of `HAO` are terms of T_O. Rocq: `Analysis.DialecticaO.tr`. -/
abbrev tr (t : tm) : Term := t

/-- Rocq: `Analysis.DialecticaO.tsub_addT`. -/
theorem tsub_addT (ρ : Nat → Term) (x y : Term) : tsub ρ (addT x y) = addT (tsub ρ x) (tsub ρ y) := rfl

/-- Rocq: `Analysis.DialecticaO.tsub_mulT`. -/
theorem tsub_mulT (ρ : Nat → Term) (x y : Term) : tsub ρ (mulT x y) = mulT (tsub ρ x) (tsub ρ y) := rfl

/-- Rocq: `Analysis.DialecticaO.tsub_eqT`. -/
theorem tsub_eqT (ρ : Nat → Term) (x y : Term) : tsub ρ (eqT x y) = eqT (tsub ρ x) (tsub ρ y) := rfl

/-- Rocq: `Analysis.DialecticaO.tsub_cond`. -/
theorem tsub_cond (ρ : Nat → Term) (σ : Ty) (z a b : Term) :
    tsub ρ (cond σ z a b) = cond σ (tsub ρ z) (tsub ρ a) (tsub ρ b) := rfl

/-- Rocq: `Analysis.DialecticaO.tr_asubst`. -/
theorem tr_asubst (σ : Nat → tm) (t : tm) : tr (tsubst σ t) = tsub (fun i => tr (σ i)) (tr t) := rfl

/-- Rocq: `Analysis.DialecticaO.wt_tr`. -/
theorem wt_tr {Γ : Nat → Ty} {Δ : Nat → sort} {t : tm} {s : sort} (H : ∀ i, Γ i = sty (Δ i))
    (Hs : wsort Δ t s) : Wt Γ (tr t) (sty s) :=
  wt_ext (fun i => (H i).symm) Hs

/-- Closed instances of the variables, at their sorts. Rocq: `Analysis.DialecticaO.Ns`. -/
def Ns (Δ : Nat → sort) (ns : Nat → Term) : Prop := ∀ j, Typing [] (ns j) (sty (Δ j))

/-- Rocq: `Analysis.DialecticaO.typing_tr`. -/
theorem typing_tr {Δ : Nat → sort} {ns : Nat → Term} {t : tm} {s : sort} (H : Ns Δ ns)
    (Hs : wsort Δ t s) : Typing [] (tsub ns (tr t)) (sty s) :=
  wt_typing (Γ := Vty Δ) Hs H

/-! ## The Dialectica interpretation

`wty A` is the type of witnesses of `A`, `cty A` the type of its
counterexamples, and `dia A` the quantifier-free matrix `A_D`: a term of type
`N` whose variable `0` is the counterexample, variable `1` the witness, and
variables `2 + j` the free variables of `A`. -/

mutual
/-- Rocq: `Analysis.DialecticaO.wty`. -/
def wty : Form → Ty
  | .eq _ _ => TN
  | .bot => TN
  | .conj A B => TPr (wty A) (wty B)
  | .disj A B => TPr TN (TPr (wty A) (wty B))
  | .imp A B => TPr (TAr (wty A) (wty B)) (TAr (wty A) (TAr (cty B) (cty A)))
  | .all s A => TAr (sty s) (wty A)
  | .ex s A => TPr (sty s) (wty A)
/-- Rocq: `Analysis.DialecticaO.cty`. -/
def cty : Form → Ty
  | .eq _ _ => TN
  | .bot => TN
  | .conj A B => TPr (cty A) (cty B)
  | .disj A B => TPr (cty A) (cty B)
  | .imp A B => TPr (wty A) (cty B)
  | .all s A => TPr (sty s) (cty A)
  | .ex _ A => cty A
end

/-- Rocq: `Analysis.DialecticaO.wty_cty_subst`. -/
theorem wty_cty_subst : ∀ (A : Form) (σ : Nat → tm), wty (fsubst σ A) = wty A ∧ cty (fsubst σ A) = cty A
  | .eq _ _, _ => ⟨rfl, rfl⟩
  | .bot, _ => ⟨rfl, rfl⟩
  | .conj A B, σ => by
    show TPr _ _ = _ ∧ TPr _ _ = _
    rw [(wty_cty_subst A σ).1, (wty_cty_subst A σ).2, (wty_cty_subst B σ).1, (wty_cty_subst B σ).2]
    exact ⟨rfl, rfl⟩
  | .disj A B, σ => by
    show TPr _ _ = _ ∧ TPr _ _ = _
    rw [(wty_cty_subst A σ).1, (wty_cty_subst A σ).2, (wty_cty_subst B σ).1, (wty_cty_subst B σ).2]
    exact ⟨rfl, rfl⟩
  | .imp A B, σ => by
    show TPr _ _ = _ ∧ TPr _ _ = _
    rw [(wty_cty_subst A σ).1, (wty_cty_subst A σ).2, (wty_cty_subst B σ).1, (wty_cty_subst B σ).2]
    exact ⟨rfl, rfl⟩
  | .all _ A, σ => by
    show TAr _ _ = _ ∧ TPr _ _ = _
    rw [(wty_cty_subst A (up σ)).1, (wty_cty_subst A (up σ)).2]
    exact ⟨rfl, rfl⟩
  | .ex _ A, σ => by
    show TPr _ _ = _ ∧ _ = _
    rw [(wty_cty_subst A (up σ)).1]
    exact ⟨rfl, (wty_cty_subst A (up σ)).2⟩

/-- Rocq: `Analysis.DialecticaO.wty_subst`. -/
theorem wty_subst (A : Form) (σ : Nat → tm) : wty (fsubst σ A) = wty A := (wty_cty_subst A σ).1

/-- Rocq: `Analysis.DialecticaO.cty_subst`. -/
theorem cty_subst (A : Form) (σ : Nat → tm) : cty (fsubst σ A) = cty A := (wty_cty_subst A σ).2

/-- Rocq: `Analysis.DialecticaO.dsub`. -/
def dsub {X : Type} (y x : X) (f : Nat → X) : Nat → X
  | 0 => y
  | 1 => x
  | j + 2 => f j

/-- Rocq: `Analysis.DialecticaO.nvars`. -/
def nvars : Nat → Term := fun j => var (j + 2)

/-- Rocq: `Analysis.DialecticaO.dia`. -/
def dia : Form → Term
  | .eq s t => eqT (tsub nvars (tr s)) (tsub nvars (tr t))
  | .bot => num 1
  | .conj A B =>
    addT (tsub (dsub (pi1 (cty A) (cty B) (var 0)) (pi1 (wty A) (wty B) (var 1)) nvars) (dia A))
      (tsub (dsub (pi2 (cty A) (cty B) (var 0)) (pi2 (wty A) (wty B) (var 1)) nvars) (dia B))
  | .disj A B =>
    cond TN (pi1 TN (TPr (wty A) (wty B)) (var 1))
      (tsub (dsub (pi1 (cty A) (cty B) (var 0))
        (pi1 (wty A) (wty B) (pi2 TN (TPr (wty A) (wty B)) (var 1))) nvars) (dia A))
      (tsub (dsub (pi2 (cty A) (cty B) (var 0))
        (pi2 (wty A) (wty B) (pi2 TN (TPr (wty A) (wty B)) (var 1))) nvars) (dia B))
  | .imp A B =>
    cond TN
      (tsub (dsub (app (cty B) (app (wty A)
          (pi2 (TAr (wty A) (wty B)) (TAr (wty A) (TAr (cty B) (cty A))) (var 1))
          (pi1 (wty A) (cty B) (var 0))) (pi2 (wty A) (cty B) (var 0)))
        (pi1 (wty A) (cty B) (var 0)) nvars) (dia A))
      (tsub (dsub (pi2 (wty A) (cty B) (var 0))
        (app (wty A) (pi1 (TAr (wty A) (wty B)) (TAr (wty A) (TAr (cty B) (cty A))) (var 1))
          (pi1 (wty A) (cty B) (var 0))) nvars) (dia B)) Zc
  | .all s A =>
    tsub (dsub (pi2 (sty s) (cty A) (var 0)) (app (sty s) (var 1) (pi1 (sty s) (cty A) (var 0)))
      (prepend [pi1 (sty s) (cty A) (var 0)] nvars)) (dia A)
  | .ex s A =>
    tsub (dsub (var 0) (pi2 (sty s) (wty A) (var 1)) (prepend [pi1 (sty s) (wty A) (var 1)] nvars)) (dia A)

/-- Rocq: `Analysis.DialecticaO.dctx`. -/
def dctx (A : Form) (Δ : Nat → sort) : Nat → Ty := dsub (cty A) (wty A) (Vty Δ)

theorem wt_dsub {Γ Δ : Nat → Ty} {Y X : Term} {F : Nat → Term} (hy : Wt Δ Y (Γ 0)) (hx : Wt Δ X (Γ 1))
    (hf : ∀ j, Wt Δ (F j) (Γ (j + 2))) : ∀ i, Wt Δ (dsub Y X F i) (Γ i)
  | 0 => hy
  | 1 => hx
  | j + 2 => hf j

/-- Rocq: `Analysis.DialecticaO.wt_dia`. -/
theorem wt_dia : ∀ (A : Form) (Δ : Nat → sort), wf Δ A → Wt (dctx A Δ) (dia A) TN
  | .eq _ _, Δ, ⟨H1, H2⟩ => wt_eqT (wt_tsub (wt_tr (Γ := Vty Δ) (fun _ => rfl) H1) (fun _ => wt_var' rfl))
      (wt_tsub (wt_tr (Γ := Vty Δ) (fun _ => rfl) H2) (fun _ => wt_var' rfl))
  | .bot, _, _ => .app _ _ _ _ .Suc .Z
  | .conj A B, Δ, ⟨HA, HB⟩ => wt_addT
      (wt_tsub (wt_dia A Δ HA) (wt_dsub (wt_pi1 (wt_var' rfl)) (wt_pi1 (wt_var' rfl)) (fun _ => wt_var' rfl)))
      (wt_tsub (wt_dia B Δ HB) (wt_dsub (wt_pi2 (wt_var' rfl)) (wt_pi2 (wt_var' rfl)) (fun _ => wt_var' rfl)))
  | .disj A B, Δ, ⟨HA, HB⟩ => wt_cond (wt_pi1 (wt_var' rfl))
      (wt_tsub (wt_dia A Δ HA) (wt_dsub (wt_pi1 (wt_var' rfl)) (wt_pi1 (wt_pi2 (wt_var' rfl)))
        (fun _ => wt_var' rfl)))
      (wt_tsub (wt_dia B Δ HB) (wt_dsub (wt_pi2 (wt_var' rfl)) (wt_pi2 (wt_pi2 (wt_var' rfl)))
        (fun _ => wt_var' rfl)))
  | .imp A B, Δ, ⟨HA, HB⟩ => wt_cond
      (wt_tsub (wt_dia A Δ HA) (wt_dsub
        (.app _ _ _ _ (.app _ _ _ _ (wt_pi2 (wt_var' rfl)) (wt_pi1 (wt_var' rfl))) (wt_pi2 (wt_var' rfl)))
        (wt_pi1 (wt_var' rfl)) (fun _ => wt_var' rfl)))
      (wt_tsub (wt_dia B Δ HB) (wt_dsub (wt_pi2 (wt_var' rfl))
        (.app _ _ _ _ (wt_pi1 (wt_var' rfl)) (wt_pi1 (wt_var' rfl))) (fun _ => wt_var' rfl)))
      .Z
  | .all s A, Δ, HA => wt_tsub (wt_dia A (scons s Δ) HA) (wt_dsub (wt_pi2 (wt_var' rfl))
      (.app _ _ _ _ (wt_var' rfl) (wt_pi1 (wt_var' rfl)))
      (fun | 0 => wt_pi1 (wt_var' rfl) | _ + 1 => wt_var' rfl))
  | .ex s A, Δ, HA => wt_tsub (wt_dia A (scons s Δ) HA) (wt_dsub (wt_var' rfl) (wt_pi2 (wt_var' rfl))
      (fun | 0 => wt_pi1 (wt_var' rfl) | _ + 1 => wt_var' rfl))

/-! ## Truth of the matrix on closed instances -/

/-- Rocq: `Analysis.DialecticaO.Dsem`. -/
def Dsem (A : Form) (x y : Term) (ns : Nat → Term) : Prop := Holds (tsub (dsub y x ns) (dia A))

/-- Rocq: `Analysis.DialecticaO.DT`. -/
def DT (A : Form) (Δ : Nat → sort) (x y : Term) (ns : Nat → Term) : Prop :=
  wf Δ A ∧ Typing [] x (wty A) ∧ Typing [] y (cty A) ∧ Ns Δ ns

/-- Rocq: `Analysis.DialecticaO.dia_typing`. -/
theorem dia_typing {A : Form} {Δ : Nat → sort} {x y : Term} {ns : Nat → Term} (h : DT A Δ x y ns) :
    Typing [] (tsub (dsub y x ns) (dia A)) TN :=
  wt_typing (wt_dia A Δ h.1) (fun | 0 => h.2.2.1 | 1 => h.2.1 | j + 2 => h.2.2.2 j)

/-- Rocq: `Analysis.DialecticaO.tsub_dsub`. -/
theorem tsub_dsub (σ : Nat → Term) (Y X : Term) (NF : Nat → Term) (M : Term) :
    tsub σ (tsub (dsub Y X NF) M) = tsub (dsub (tsub σ Y) (tsub σ X) (fun j => tsub σ (NF j))) M :=
  (tsub_comp _ _ _).trans (tsub_ext (ρ := fun i => tsub σ (dsub Y X NF i))
    (ρ' := dsub (tsub σ Y) (tsub σ X) (fun j => tsub σ (NF j))) (fun | 0 => rfl | 1 => rfl | _ + 2 => rfl) M)

/-- Rocq: `Analysis.DialecticaO.Dsem_star`. -/
theorem Dsem_star (A : Form) {x x' y y' : Term} {ns ns' : Nat → Term} (hx : Star x x') (hy : Star y y')
    (hn : ∀ j, Star (ns j) (ns' j)) : Dsem A x y ns ↔ Dsem A x' y' ns' :=
  holds_star (star_tsub (fun | 0 => hy | 1 => hx | j + 2 => hn j) _)

/-- Rocq: `Analysis.DialecticaO.Dsem_ext`. -/
theorem Dsem_ext (A : Form) (x y : Term) {ns ns' : Nat → Term} (E : ∀ j, ns j = ns' j) :
    Dsem A x y ns ↔ Dsem A x y ns' := by
  unfold Dsem
  rw [tsub_ext (ρ := dsub y x ns) (ρ' := dsub y x ns') (fun | 0 => rfl | 1 => rfl | j + 2 => E j)]

/-- Rocq: `Analysis.DialecticaO.holds_addT`. -/
theorem holds_addT {p q : Term} (hp : Typing [] p TN) (hq : Typing [] q TN) :
    Holds (addT p q) ↔ Holds p ∧ Holds q := by
  obtain ⟨m, hm⟩ := T_eval hp
  obtain ⟨k, hk⟩ := T_eval hq
  have ha := addT_eval hm hk
  refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · obtain ⟨e1, e2⟩ := add_eq_zero (star_num_unique ha h)
    subst e1; subst e2
    exact ⟨hm, hk⟩
  · rw [star_num_unique hm h1, star_num_unique hk h2] at ha
    exact ha

/-- Rocq: `Analysis.DialecticaO.holds_cond`. -/
theorem holds_cond {z : Term} (p q : Term) (hz : Typing [] z TN) :
    Holds (cond TN z p q) ↔ (Holds z ∧ Holds p) ∨ ((∃ m, Star z (num (m + 1))) ∧ Holds q) :=
  match holds_dec hz with
  | .inl h0 =>
    let hs := holds_star (cond_0 TN p q h0)
    ⟨fun h => .inl ⟨h0, hs.1 h⟩, fun
      | .inl ⟨_, h⟩ => hs.2 h
      | .inr ⟨⟨_, hm⟩, _⟩ => absurd h0 (not_holds hm)⟩
  | .inr ⟨m, hm⟩ =>
    let hs := holds_star (cond_S TN p q hm)
    ⟨fun h => .inr ⟨⟨m, hm⟩, hs.1 h⟩, fun
      | .inl ⟨h, _⟩ => absurd h (not_holds hm)
      | .inr ⟨_, h⟩ => hs.2 h⟩

/-- Rocq: `Analysis.DialecticaO.holds_imp`. -/
theorem holds_imp {p : Term} (q : Term) (hp : Typing [] p TN) :
    Holds (cond TN p q Zc) ↔ (Holds p → Holds q) :=
  let hc := holds_cond q Zc hp
  ⟨fun h h' => match hc.1 h with
    | .inl ⟨_, h⟩ => h
    | .inr ⟨⟨_, hm⟩, _⟩ => absurd h' (not_holds hm),
   fun h => hc.2 (match holds_dec hp with
    | .inl h0 => .inl ⟨h0, h h0⟩
    | .inr hm => .inr ⟨hm, .refl _⟩)⟩

/-- Rocq: `Analysis.DialecticaO.Ns_cons`. -/
theorem Ns_cons {Δ : Nat → sort} {s : sort} {z : Term} {ns : Nat → Term} (hz : Typing [] z (sty s))
    (hn : Ns Δ ns) : Ns (scons s Δ) (prepend [z] ns)
  | 0 => hz
  | j + 1 => hn j

/-! The clauses of the interpretation. -/

/-- Rocq: `Analysis.DialecticaO.D_bot`. -/
theorem D_bot (x y : Term) (ns : Nat → Term) : ¬ Dsem .bot x y ns := fun h =>
  not_holds (m := 0) (.refl _) h

/-- Rocq: `Analysis.DialecticaO.D_eq`. -/
theorem D_eq {Δ : Nat → sort} (s t : tm) (x y : Term) {ns : Nat → Term} (hn : Ns Δ ns)
    (hs : wsort Δ s sN) (ht : wsort Δ t sN) :
    Dsem (.eq s t) x y ns ↔ ∃ m, Star (tsub ns (tr s)) (num m) ∧ Star (tsub ns (tr t)) (num m) := by
  unfold Dsem
  show Holds (eqT (tsub _ (tsub nvars (tr s))) (tsub _ (tsub nvars (tr t)))) ↔ _
  rw [tsub_comp, tsub_comp]
  obtain ⟨m, hm⟩ := T_eval (typing_tr hn hs)
  obtain ⟨k, hk⟩ := T_eval (typing_tr hn ht)
  obtain ⟨d, hd, Ed⟩ := eqT_eval hm hk
  refine ⟨fun h => ?_, fun ⟨m', h1, h2⟩ => ?_⟩
  · have e := Ed.1 (star_num_unique hd h)
    subst e
    exact ⟨m, hm, hk⟩
  · have e1 := star_num_unique hm h1
    have e2 := star_num_unique hk h2
    subst e1; subst e2
    rw [Ed.2 rfl] at hd
    exact hd

/-- Rocq: `Analysis.DialecticaO.D_and`. -/
theorem D_and (A B : Form) {Δ : Nat → sort} {x y : Term} {ns : Nat → Term} (h : DT (.conj A B) Δ x y ns) :
    Dsem (.conj A B) x y ns ↔
      Dsem A (pi1 (wty A) (wty B) x) (pi1 (cty A) (cty B) y) ns ∧
      Dsem B (pi2 (wty A) (wty B) x) (pi2 (cty A) (cty B) y) ns := by
  obtain ⟨⟨hA, hB⟩, hx, hy, hn⟩ := h
  unfold Dsem
  show Holds (addT (tsub _ (tsub _ (dia A))) (tsub _ (tsub _ (dia B)))) ↔ _
  rw [tsub_dsub, tsub_dsub]
  exact holds_addT (dia_typing ⟨hA, typing_pi1 hx, typing_pi1 hy, hn⟩)
    (dia_typing ⟨hB, typing_pi2 hx, typing_pi2 hy, hn⟩)

/-- Rocq: `Analysis.DialecticaO.D_or`. -/
theorem D_or (A B : Form) {Δ : Nat → sort} {x y : Term} {ns : Nat → Term} (h : DT (.disj A B) Δ x y ns) :
    Dsem (.disj A B) x y ns ↔
      (Holds (pi1 TN (TPr (wty A) (wty B)) x) ∧
        Dsem A (pi1 (wty A) (wty B) (pi2 TN (TPr (wty A) (wty B)) x)) (pi1 (cty A) (cty B) y) ns) ∨
      ((∃ m, Star (pi1 TN (TPr (wty A) (wty B)) x) (num (m + 1))) ∧
        Dsem B (pi2 (wty A) (wty B) (pi2 TN (TPr (wty A) (wty B)) x)) (pi2 (cty A) (cty B) y) ns) := by
  obtain ⟨_, hx, _, _⟩ := h
  unfold Dsem
  show Holds (cond TN _ (tsub _ (tsub _ (dia A))) (tsub _ (tsub _ (dia B)))) ↔ _
  rw [tsub_dsub, tsub_dsub]
  exact holds_cond _ _ (typing_pi1 hx)

/-- Rocq: `Analysis.DialecticaO.D_imp`. -/
theorem D_imp (A B : Form) {Δ : Nat → sort} {x y : Term} {ns : Nat → Term} (h : DT (.imp A B) Δ x y ns) :
    Dsem (.imp A B) x y ns ↔
      (Dsem A (pi1 (wty A) (cty B) y)
          (app (cty B) (app (wty A) (pi2 (TAr (wty A) (wty B)) (TAr (wty A) (TAr (cty B) (cty A))) x)
            (pi1 (wty A) (cty B) y)) (pi2 (wty A) (cty B) y)) ns →
        Dsem B (app (wty A) (pi1 (TAr (wty A) (wty B)) (TAr (wty A) (TAr (cty B) (cty A))) x)
          (pi1 (wty A) (cty B) y)) (pi2 (wty A) (cty B) y) ns) := by
  obtain ⟨⟨hA, _⟩, hx, hy, hn⟩ := h
  unfold Dsem
  show Holds (cond TN (tsub _ (tsub _ (dia A))) (tsub _ (tsub _ (dia B))) Zc) ↔ _
  rw [tsub_dsub, tsub_dsub]
  exact holds_imp _ (dia_typing ⟨hA, typing_pi1 hy,
    .app _ _ _ _ (.app _ _ _ _ (typing_pi2 hx) (typing_pi1 hy)) (typing_pi2 hy), hn⟩)

/-- Rocq: `Analysis.DialecticaO.D_all`. -/
theorem D_all (s : sort) (A : Form) (x y : Term) (ns : Nat → Term) :
    Dsem (.all s A) x y ns ↔
      Dsem A (app (sty s) x (pi1 (sty s) (cty A) y)) (pi2 (sty s) (cty A) y)
        (prepend [pi1 (sty s) (cty A) y] ns) := by
  have e : tsub (dsub y x ns) (tsub (dsub (pi2 (sty s) (cty A) (var 0))
      (app (sty s) (var 1) (pi1 (sty s) (cty A) (var 0)))
      (prepend [pi1 (sty s) (cty A) (var 0)] nvars)) (dia A)) =
      tsub (dsub (pi2 (sty s) (cty A) y) (app (sty s) x (pi1 (sty s) (cty A) y))
        (prepend [pi1 (sty s) (cty A) y] ns)) (dia A) :=
    by
      rw [tsub_comp]
      refine tsub_ext ?_ _
      intro i
      match i with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | _ + 3 => rfl
  unfold Dsem
  show Holds (tsub _ (tsub _ (dia A))) ↔ _
  rw [e]

/-- Rocq: `Analysis.DialecticaO.D_ex`. -/
theorem D_ex (s : sort) (A : Form) (x y : Term) (ns : Nat → Term) :
    Dsem (.ex s A) x y ns ↔ Dsem A (pi2 (sty s) (wty A) x) y (prepend [pi1 (sty s) (wty A) x] ns) := by
  have e : tsub (dsub y x ns) (tsub (dsub (var 0) (pi2 (sty s) (wty A) (var 1))
      (prepend [pi1 (sty s) (wty A) (var 1)] nvars)) (dia A)) =
      tsub (dsub y (pi2 (sty s) (wty A) x) (prepend [pi1 (sty s) (wty A) x] ns)) (dia A) :=
    by
      rw [tsub_comp]
      refine tsub_ext ?_ _
      intro i
      match i with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | _ + 3 => rfl
  unfold Dsem
  show Holds (tsub _ (tsub _ (dia A))) ↔ _
  rw [e]

theorem tsub_nvars_tr (y x : Term) (ns : Nat → Term) (σ : Nat → tm) (s : tm) :
    tsub (dsub y x ns) (tsub nvars (tr (tsubst σ s))) =
      tsub (dsub y x (fun j => tsub ns (tr (σ j)))) (tsub nvars (tr s)) := by
  show tsub (dsub y x ns) (tsub nvars (tsub σ s)) = tsub (dsub y x (fun j => tsub ns (σ j))) (tsub nvars s)
  rw [tsub_comp, tsub_comp, tsub_comp]
  rfl

/-- Substituting in the formula is substituting in the variables.
Rocq: `Analysis.DialecticaO.dia_subst`. -/
theorem dia_subst : ∀ (A : Form) (σ : Nat → tm) (y x : Term) (ns : Nat → Term),
    tsub (dsub y x ns) (dia (fsubst σ A)) = tsub (dsub y x (fun j => tsub ns (tr (σ j)))) (dia A)
  | .eq s t, σ, y, x, ns => congrArg₂ eqT (tsub_nvars_tr y x ns σ s) (tsub_nvars_tr y x ns σ t)
  | .bot, _, _, _, _ => rfl
  | .conj A B, σ, y, x, ns => by
    show tsub _ (addT (tsub (dsub (pi1 (cty (fsubst σ A)) (cty (fsubst σ B)) (var 0))
      (pi1 (wty (fsubst σ A)) (wty (fsubst σ B)) (var 1)) nvars) (dia (fsubst σ A)))
      (tsub (dsub (pi2 (cty (fsubst σ A)) (cty (fsubst σ B)) (var 0))
      (pi2 (wty (fsubst σ A)) (wty (fsubst σ B)) (var 1)) nvars) (dia (fsubst σ B)))) = _
    rw [cty_subst, cty_subst, wty_subst, wty_subst]
    show addT (tsub _ (tsub _ _)) (tsub _ (tsub _ _)) = addT (tsub _ (tsub _ _)) (tsub _ (tsub _ _))
    rw [tsub_dsub, tsub_dsub, tsub_dsub, tsub_dsub, dia_subst A σ, dia_subst B σ]
    rfl
  | .disj A B, σ, y, x, ns => by
    show tsub _ (cond TN (pi1 TN (TPr (wty (fsubst σ A)) (wty (fsubst σ B))) (var 1))
      (tsub (dsub (pi1 (cty (fsubst σ A)) (cty (fsubst σ B)) (var 0))
        (pi1 (wty (fsubst σ A)) (wty (fsubst σ B)) (pi2 TN (TPr (wty (fsubst σ A)) (wty (fsubst σ B)))
          (var 1))) nvars) (dia (fsubst σ A)))
      (tsub (dsub (pi2 (cty (fsubst σ A)) (cty (fsubst σ B)) (var 0))
        (pi2 (wty (fsubst σ A)) (wty (fsubst σ B)) (pi2 TN (TPr (wty (fsubst σ A)) (wty (fsubst σ B)))
          (var 1))) nvars) (dia (fsubst σ B)))) = _
    rw [cty_subst, cty_subst, wty_subst, wty_subst]
    show cond TN _ (tsub _ (tsub _ _)) (tsub _ (tsub _ _)) =
      cond TN _ (tsub _ (tsub _ _)) (tsub _ (tsub _ _))
    rw [tsub_dsub, tsub_dsub, tsub_dsub, tsub_dsub, dia_subst A σ, dia_subst B σ]
    rfl
  | .imp A B, σ, y, x, ns => by
    show tsub _ (cond TN
      (tsub (dsub (app (cty (fsubst σ B)) (app (wty (fsubst σ A))
          (pi2 (TAr (wty (fsubst σ A)) (wty (fsubst σ B)))
            (TAr (wty (fsubst σ A)) (TAr (cty (fsubst σ B)) (cty (fsubst σ A)))) (var 1))
          (pi1 (wty (fsubst σ A)) (cty (fsubst σ B)) (var 0))) (pi2 (wty (fsubst σ A)) (cty (fsubst σ B)) (var 0)))
        (pi1 (wty (fsubst σ A)) (cty (fsubst σ B)) (var 0)) nvars) (dia (fsubst σ A)))
      (tsub (dsub (pi2 (wty (fsubst σ A)) (cty (fsubst σ B)) (var 0))
        (app (wty (fsubst σ A)) (pi1 (TAr (wty (fsubst σ A)) (wty (fsubst σ B)))
            (TAr (wty (fsubst σ A)) (TAr (cty (fsubst σ B)) (cty (fsubst σ A)))) (var 1))
          (pi1 (wty (fsubst σ A)) (cty (fsubst σ B)) (var 0))) nvars) (dia (fsubst σ B))) Zc) = _
    rw [cty_subst, cty_subst, wty_subst, wty_subst]
    show cond TN (tsub _ (tsub _ _)) (tsub _ (tsub _ _)) Zc =
      cond TN (tsub _ (tsub _ _)) (tsub _ (tsub _ _)) Zc
    rw [tsub_dsub, tsub_dsub, tsub_dsub, tsub_dsub, dia_subst A σ, dia_subst B σ]
    rfl
  | .all s A, σ, y, x, ns => by
    show tsub _ (tsub (dsub (pi2 (sty s) (cty (fsubst (up σ) A)) (var 0))
      (app (sty s) (var 1) (pi1 (sty s) (cty (fsubst (up σ) A)) (var 0)))
      (prepend [pi1 (sty s) (cty (fsubst (up σ) A)) (var 0)] nvars)) (dia (fsubst (up σ) A))) = _
    rw [cty_subst]
    show tsub _ (tsub _ _) = tsub _ (tsub _ _)
    rw [tsub_dsub, tsub_dsub, dia_subst A (up σ)]
    refine tsub_ext ?_ _
    intro i
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | k + 3 =>
      show tsub _ (tsub shiftSub (σ k)) = _
      rw [tsub_comp]
      rfl
  | .ex s A, σ, y, x, ns => by
    show tsub _ (tsub (dsub (var 0) (pi2 (sty s) (wty (fsubst (up σ) A)) (var 1))
      (prepend [pi1 (sty s) (wty (fsubst (up σ) A)) (var 1)] nvars)) (dia (fsubst (up σ) A))) = _
    rw [wty_subst]
    show tsub _ (tsub _ _) = tsub _ (tsub _ _)
    rw [tsub_dsub, tsub_dsub, dia_subst A (up σ)]
    refine tsub_ext ?_ _
    intro i
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | k + 3 =>
      show tsub _ (tsub shiftSub (σ k)) = _
      rw [tsub_comp]
      rfl

/-- Rocq: `Analysis.DialecticaO.D_subst`. -/
theorem D_subst (A : Form) (σ : Nat → tm) (x y : Term) (ns : Nat → Term) :
    Dsem (fsubst σ A) x y ns ↔ Dsem A x y (fun j => tsub ns (tr (σ j))) := by
  unfold Dsem
  rw [dia_subst]

/-- Rocq: `Analysis.DialecticaO.D_shift`. -/
theorem D_shift (A : Form) (x y : Term) (ns : Nat → Term) :
    Dsem (fshift A) x y ns ↔ Dsem A x y (fun j => ns (j + 1)) := D_subst A _ x y ns

/-- Rocq: `Analysis.DialecticaO.D_sub1`. -/
theorem D_sub1 (A : Form) (t : tm) (x y : Term) (ns : Nat → Term) :
    Dsem (sub1 A t) x y ns ↔ Dsem A x y (prepend [tsub ns (tr t)] ns) :=
  (D_subst A _ x y ns).trans (Dsem_ext A x y (fun | 0 => rfl | _ + 1 => rfl))

/-! ## Realizers of derivations

For a derivation of `Γ ⊢ A`, a witness term `t` for `A`, whose variables are
the witnesses `x_i` of the hypotheses followed by the number variables, and
for each hypothesis a counterexample term `s i`, which may also use the
counterexample `y` of `A` (variable `0`). If the counterexamples `s i` do not
refute the hypotheses, then `y` does not refute `t`. -/

theorem length_map' {α β : Type} (f : α → β) : ∀ l : List α, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg (· + 1) (length_map' f l)

/-- Rocq: `Analysis.DialecticaO.hctx`. -/
def hctx (Δ : Nat → sort) (Γ : List Form) : Nat → Ty := prepend (Γ.map wty) (Vty Δ)
/-- Rocq: `Analysis.DialecticaO.sctx`. -/
def sctx (Δ : Nat → sort) (A : Form) (Γ : List Form) : Nat → Ty := prepend (cty A :: Γ.map wty) (Vty Δ)

/-- Rocq: `Analysis.DialecticaO.XT`. -/
def XT (Γ : List Form) (xs : List Term) : Prop := Forall2 (fun x B => Typing [] x (wty B)) xs Γ

/-- Rocq: `Analysis.DialecticaO.Hyps`. -/
def Hyps (Γ : List Form) (xs : List Term) (ys : Nat → Term) (ns : Nat → Term) : Prop :=
  ∀ i B, List.nthError Γ i = some B → Dsem B (nthD xs i Zc) (ys i) ns

/-- Rocq: `Analysis.DialecticaO.Real`. -/
def Real (Δ : Nat → sort) (Γ : List Form) (A : Form) : Prop :=
  ∃ (t : Term) (s : Nat → Term),
    Wt (hctx Δ Γ) t (wty A) ∧
    (∀ i B, List.nthError Γ i = some B → Wt (sctx Δ A Γ) (s i) (cty B)) ∧
    ∀ xs y ns, XT Γ xs → Typing [] y (cty A) → Ns Δ ns →
      Hyps Γ xs (fun i => tsub (prepend (y :: xs) ns) (s i)) ns →
      Dsem A (tsub (prepend xs ns) t) y ns

/-- Rocq: `Analysis.DialecticaO.XT_length`. -/
theorem XT_length {Γ : List Form} {xs : List Term} (h : XT Γ xs) : xs.length = Γ.length :=
  Forall2.length_eq h

/-- Rocq: `Analysis.DialecticaO.XT_nth`. -/
theorem XT_nth {Γ : List Form} {xs : List Term} (h : XT Γ xs) :
    ∀ {i B}, List.nthError Γ i = some B → Typing [] (nthD xs i Zc) (wty B) := by
  induction h with
  | nil => intro i B hB; cases hB
  | cons hx _ ih =>
    intro i B hB
    cases i with
    | zero => cases hB; exact hx
    | succ i => exact ih hB

/-- Rocq: `Analysis.DialecticaO.XT_map`. -/
theorem XT_map {Γ : List Form} {xs : List Term} (h : XT Γ xs) :
    Forall2 (fun x T => Typing [] x T) xs (Γ.map wty) := by
  induction h with
  | nil => exact .nil
  | cons hx _ ih => exact .cons hx ih

/-- Rocq: `Analysis.DialecticaO.hctx_typed`. -/
theorem hctx_typed {Δ : Nat → sort} {Γ : List Form} {xs : List Term} {ns : Nat → Term} (h : XT Γ xs) (hn : Ns Δ ns) :
    ∀ i, Typing [] (prepend xs ns i) (hctx Δ Γ i) :=
  prepend_typing (XT_map h) hn

/-- Rocq: `Analysis.DialecticaO.sctx_typed`. -/
theorem sctx_typed {Δ : Nat → sort} {A : Form} {Γ : List Form} {xs : List Term} {y : Term} {ns : Nat → Term}
    (h : XT Γ xs) (hy : Typing [] y (cty A)) (hn : Ns Δ ns) :
    ∀ i, Typing [] (prepend (y :: xs) ns i) (sctx Δ A Γ i)
  | 0 => hy
  | i + 1 => hctx_typed h hn i

/-- Rocq: `Analysis.DialecticaO.hctx_nth`. -/
theorem hctx_nth {Δ : Nat → sort} : ∀ {Γ : List Form} {i : Nat} {B : Form}, List.nthError Γ i = some B → hctx Δ Γ i = wty B
  | _ :: _, 0, _, h => by cases h; rfl
  | _ :: Γ, i + 1, _, h => hctx_nth (Δ := Δ) (Γ := Γ) h

/-- Rocq: `Analysis.DialecticaO.hctx_ge`. -/
theorem hctx_ge {Δ : Nat → sort} (Γ : List Form) {i : Nat} (h : Γ.length ≤ i) :
    hctx Δ Γ i = Vty Δ (i - Γ.length) := by
  unfold hctx
  rw [prepend_ge' _ _ _ (by rw [length_map']; exact h), length_map']

/-- Rocq: `Analysis.DialecticaO.hctx_plus`. -/
theorem hctx_plus {Δ : Nat → sort} (Γ : List Form) (j : Nat) : hctx Δ Γ (Γ.length + j) = Vty Δ j := by
  unfold hctx
  rw [← length_map' wty Γ]
  exact prepend_ge _ _ j

/-- Rocq: `Analysis.DialecticaO.inst_t`. -/
theorem inst_t {Δ : Nat → sort} {Γ : List Form} {t : Term} {T : Ty} {xs : List Term} {ns : Nat → Term}
    (h : Wt (hctx Δ Γ) t T) (hx : XT Γ xs) (hn : Ns Δ ns) : Typing [] (tsub (prepend xs ns) t) T :=
  wt_typing h (hctx_typed hx hn)

/-- Rocq: `Analysis.DialecticaO.inst_s`. -/
theorem inst_s {Δ : Nat → sort} {A : Form} {Γ : List Form} {s : Term} {T : Ty} {xs : List Term} {y : Term}
    {ns : Nat → Term} (h : Wt (sctx Δ A Γ) s T) (hx : XT Γ xs) (hy : Typing [] y (cty A)) (hn : Ns Δ ns) :
    Typing [] (tsub (prepend (y :: xs) ns) s) T :=
  wt_typing h (sctx_typed hx hy hn)

/-! Moving terms between the two kinds of context. -/

/-- Rocq: `Analysis.DialecticaO.shs`. -/
def shs : Nat → Term := fun i => var (i + 1)
/-- Rocq: `Analysis.DialecticaO.ysub`. -/
def ysub (Y : Term) : Nat → Term := prepend [Y] shs

/-- Rocq: `Analysis.DialecticaO.inst_shs`. -/
theorem inst_shs (y : Term) (xs : List Term) (ns : Nat → Term) (M : Term) :
    tsub (prepend (y :: xs) ns) (tsub shs M) = tsub (prepend xs ns) M := by
  rw [tsub_comp]; rfl

/-- Rocq: `Analysis.DialecticaO.inst_ysub`. -/
theorem inst_ysub (y : Term) (xs : List Term) (ns : Nat → Term) (Y M : Term) :
    tsub (prepend (y :: xs) ns) (tsub (ysub Y) M) = tsub (prepend (tsub (prepend (y :: xs) ns) Y :: xs) ns) M := by
  rw [tsub_comp]
  refine tsub_ext ?_ _
  intro i
  match i with
  | 0 => rfl
  | _ + 1 => rfl

/-- Rocq: `Analysis.DialecticaO.wt_shs`. -/
theorem wt_shs {Δ : Nat → sort} (A : Form) {Γ : List Form} {M : Term} {T : Ty} (h : Wt (hctx Δ Γ) M T) :
    Wt (sctx Δ A Γ) (tsub shs M) T :=
  wt_tsub h (fun _ => wt_var' rfl)

/-- Rocq: `Analysis.DialecticaO.wt_ysub`. -/
theorem wt_ysub {Δ : Nat → sort} {A A' : Form} {Γ : List Form} {Y M : Term} {T : Ty} (h : Wt (sctx Δ A' Γ) M T)
    (hY : Wt (sctx Δ A Γ) Y (cty A')) : Wt (sctx Δ A Γ) (tsub (ysub Y) M) T :=
  wt_tsub h (fun | 0 => hY | _ + 1 => wt_var' rfl)

/-- Rocq: `Analysis.DialecticaO.Hyps_star`. -/
theorem Hyps_star (Γ : List Form) (xs : List Term) {ys ys' : Nat → Term} (ns : Nat → Term)
    (h : ∀ i, Star (ys i) (ys' i)) : Hyps Γ xs ys ns ↔ Hyps Γ xs ys' ns :=
  ⟨fun hh i B hB => (Dsem_star B (.refl _) (h i) (fun _ => .refl _)).1 (hh i B hB),
   fun hh i B hB => (Dsem_star B (.refl _) (h i) (fun _ => .refl _)).2 (hh i B hB)⟩

/-- Rocq: `Analysis.DialecticaO.Hyps_ext`. -/
theorem Hyps_ext (Γ : List Form) (xs : List Term) {ys ys' : Nat → Term} (ns : Nat → Term)
    (h : ∀ i, ys i = ys' i) : Hyps Γ xs ys ns ↔ Hyps Γ xs ys' ns :=
  Hyps_star Γ xs ns (fun i => h i ▸ .refl _)

/-- Default terms of every type. Rocq: `Analysis.DialecticaO.zero`. -/
def zero : Ty → Term
  | TN => Zc
  | TO => ZOc
  | TAr A B => Kt B A (zero B)
  | TPr A B => tpair A B (zero A) (zero B)

/-- Rocq: `Analysis.DialecticaO.wt_zero`. -/
theorem wt_zero (Γ : Nat → Ty) : ∀ T, Wt Γ (zero T) T
  | TN => .Z
  | TO => .ZO
  | TAr _ B => wt_Kt _ (wt_zero Γ B)
  | TPr A B => wt_tpair (wt_zero Γ A) (wt_zero Γ B)

/-- Rocq: `Analysis.DialecticaO.tsub_zero`. -/
theorem tsub_zero (ρ : Nat → Term) : ∀ T, tsub ρ (zero T) = zero T
  | TN => rfl
  | TO => rfl
  | TAr A B => congrArg (app B (Kc B A)) (tsub_zero ρ B)
  | TPr A B => congrArg₂ (fun a b => app B (app A (Pc A B) a) b) (tsub_zero ρ A) (tsub_zero ρ B)

/-- Rocq: `Analysis.DialecticaO.typing_zero`. -/
theorem typing_zero (T : Ty) : Typing [] (zero T) T := by
  have := wt_typing (wt_zero TN0 T) (ρ := fun _ => Zc) (fun _ => .Z)
  rw [tsub_zero] at this
  exact this

/-- Rocq: `Analysis.DialecticaO.zeros`. -/
def zeros (Γ : List Form) : Nat → Term := fun i => zero (cty (nthD Γ i .bot))

/-- Rocq: `Analysis.DialecticaO.nth_error_nth'`. -/
theorem nthError_nthD : ∀ {Γ : List Form} {i : Nat} {B : Form}, List.nthError Γ i = some B → nthD Γ i .bot = B
  | _ :: _, 0, _, h => by cases h; rfl
  | _ :: Γ, i + 1, _, h => nthError_nthD (Γ := Γ) h

/-- Rocq: `Analysis.DialecticaO.wt_zeros`. -/
theorem wt_zeros {Δ : Nat → sort} (A : Form) {Γ : List Form} {i : Nat} {B : Form} (h : List.nthError Γ i = some B) :
    Wt (sctx Δ A Γ) (zeros Γ i) (cty B) := by
  unfold zeros; rw [nthError_nthD h]; exact wt_zero _ _

/-- Merging two lists of counterexamples: for each hypothesis, keep the first
candidate if it refutes the hypothesis, and the second otherwise. This is
where the matrices must be decidable. Rocq: `Analysis.DialecticaO.merge1`. -/
def merge1 (n : Nat) (B : Form) (i : Nat) (a b : Term) : Term :=
  cond (cty B) (tsub (dsub a (var (i + 1)) (fun j => var (n + j + 1))) (dia B)) b a

/-- Rocq: `Analysis.DialecticaO.mergeS`. -/
def mergeS (Γ : List Form) (a b : Nat → Term) : Nat → Term :=
  fun i => merge1 Γ.length (nthD Γ i .bot) i (a i) (b i)

/-- Rocq: `Analysis.DialecticaO.nth_error_lt`. -/
theorem nthError_lt {X : Type} : ∀ {l : List X} {i : Nat} {a : X}, List.nthError l i = some a → i < l.length
  | _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: l, _ + 1, _, h => Nat.succ_lt_succ (nthError_lt (l := l) h)

/-- Rocq: `Analysis.DialecticaO.wt_mergeS`. -/
theorem wt_mergeS {Δ : Nat → sort} (A : Form) {Γ : List Form} {a b : Nat → Term} {i : Nat} {B : Form}
    (hB : List.nthError Γ i = some B) (hwB : wf Δ B) (ha : Wt (sctx Δ A Γ) (a i) (cty B))
    (hb : Wt (sctx Δ A Γ) (b i) (cty B)) :
    Wt (sctx Δ A Γ) (mergeS Γ a b i) (cty B) := by
  unfold mergeS merge1
  rw [nthError_nthD hB]
  refine wt_cond (wt_tsub (wt_dia B Δ hwB) (wt_dsub ha (wt_var' (hctx_nth hB)) (fun j => wt_var' ?_))) hb ha
  show hctx Δ Γ (Γ.length + j) = Vty Δ j
  exact hctx_plus Γ j

theorem nthError_mem {X : Type} : ∀ {l : List X} {i : Nat} {a : X}, List.nthError l i = some a → a ∈ l
  | _ :: _, 0, _, h => by cases h; exact .head _
  | _ :: l, _ + 1, _, h => .tail _ (nthError_mem (l := l) h)

/-- Rocq: `Analysis.DialecticaO.wf_nth`. -/
theorem wf_nth {Δ : Nat → sort} {Γ : List Form} {i : Nat} {C : Form} (H : ∀ B, B ∈ Γ → wf Δ B)
    (HC : List.nthError Γ i = some C) : wf Δ C :=
  H C (nthError_mem HC)

/-- Rocq: `Analysis.DialecticaO.merge_sem`. -/
theorem merge_sem {Δ : Nat → sort} {Γ : List Form} {a b : Nat → Term} {xs : List Term} {y : Term} {ns : Nat → Term}
    (hx : XT Γ xs) (hn : Ns Δ ns) (hwΓ : ∀ B, B ∈ Γ → wf Δ B)
    (ha : ∀ i B, List.nthError Γ i = some B → Typing [] (tsub (prepend (y :: xs) ns) (a i)) (cty B))
    (h : Hyps Γ xs (fun i => tsub (prepend (y :: xs) ns) (mergeS Γ a b i)) ns) :
    Hyps Γ xs (fun i => tsub (prepend (y :: xs) ns) (a i)) ns ∧
      Hyps Γ xs (fun i => tsub (prepend (y :: xs) ns) (b i)) ns := by
  have hlen := XT_length hx
  have hboth : ∀ i B, List.nthError Γ i = some B →
      Dsem B (nthD xs i Zc) (tsub (prepend (y :: xs) ns) (a i)) ns ∧
        Dsem B (nthD xs i Zc) (tsub (prepend (y :: xs) ns) (b i)) ns := by
    intro i B hB
    have hi := h i B hB
    have Ez : tsub (prepend (y :: xs) ns) (tsub (dsub (a i) (var (i + 1))
        (fun j => var (Γ.length + j + 1))) (dia B)) =
        tsub (dsub (tsub (prepend (y :: xs) ns) (a i)) (nthD xs i Zc) ns) (dia B) := by
      rw [tsub_comp]
      refine tsub_ext ?_ _
      intro k
      match k with
      | 0 => rfl
      | 1 =>
        show prepend xs ns i = nthD xs i Zc
        exact prepend_lt xs ns i Zc (hlen ▸ nthError_lt hB)
      | j + 2 =>
        show prepend xs ns (Γ.length + j) = ns j
        rw [← hlen]; exact prepend_ge xs ns j
    have hiz : Dsem B (nthD xs i Zc) (cond (cty B) (tsub (dsub (tsub (prepend (y :: xs) ns) (a i))
        (nthD xs i Zc) ns) (dia B)) (tsub (prepend (y :: xs) ns) (b i))
        (tsub (prepend (y :: xs) ns) (a i))) ns := by
      have hi' : Dsem B (nthD xs i Zc)
          (tsub (prepend (y :: xs) ns) (merge1 Γ.length (nthD Γ i .bot) i (a i) (b i))) ns := hi
      rw [nthError_nthD hB] at hi'
      unfold merge1 at hi'
      rw [tsub_cond, Ez] at hi'
      exact hi'
    have hz : Typing [] (tsub (dsub (tsub (prepend (y :: xs) ns) (a i)) (nthD xs i Zc) ns) (dia B)) TN :=
      dia_typing ⟨wf_nth hwΓ hB, XT_nth hx hB, ha i B hB, hn⟩
    match holds_dec hz with
    | .inl h0 =>
      exact ⟨h0, (Dsem_star B (.refl _) (cond_0 _ _ _ h0) (fun _ => .refl _)).1 hiz⟩
    | .inr ⟨_, hm⟩ =>
      exact absurd ((Dsem_star B (.refl _) (cond_S _ _ _ hm) (fun _ => .refl _)).1 hiz) (not_holds hm)
  exact ⟨fun i B hB => (hboth i B hB).1, fun i B hB => (hboth i B hB).2⟩

/-- Rocq: `Analysis.DialecticaO.Hyps_ext'`. -/
theorem Hyps_ext' {Γ : List Form} {xs : List Term} {ys ys' : Nat → Term} {ns : Nat → Term}
    (h : Hyps Γ xs ys ns) (E : ∀ i, ys i = ys' i) : Hyps Γ xs ys' ns :=
  (Hyps_ext Γ xs ns E).1 h

/-- Rocq: `Analysis.DialecticaO.Hyps_red`. -/
theorem Hyps_red {Γ : List Form} {xs : List Term} {ys ys' : Nat → Term} {ns : Nat → Term}
    (h : Hyps Γ xs ys' ns) (E : ∀ i, Star (ys i) (ys' i)) : Hyps Γ xs ys ns :=
  (Hyps_star Γ xs ns E).2 h

/-- Rocq: `Analysis.DialecticaO.Dsem_red`. -/
theorem Dsem_red {A : Form} {x x' y y' : Term} {ns : Nat → Term} (hx : Star x x') (hy : Star y y')
    (h : Dsem A x' y' ns) : Dsem A x y ns :=
  (Dsem_star A hx hy (fun _ => .refl _)).2 h

/-- Rocq: `Analysis.DialecticaO.Dsem_fwd`. -/
theorem Dsem_fwd {A : Form} {x x' y y' : Term} {ns : Nat → Term} (hx : Star x x') (hy : Star y y')
    (h : Dsem A x y ns) : Dsem A x' y' ns :=
  (Dsem_star A hx hy (fun _ => .refl _)).1 h

/-- Rocq: `Analysis.DialecticaO.XT_cons`. -/
theorem XT_cons {Γ : List Form} {xs : List Term} {A : Form} {x : Term} (hx : Typing [] x (wty A))
    (h : XT Γ xs) : XT (A :: Γ) (x :: xs) :=
  .cons hx h

/-! ## Soundness, rule by rule -/

theorem mem_nthError {A : Form} : ∀ {Γ : List Form}, A ∈ Γ → ∃ p, List.nthError Γ p = some A
  | _ :: _, .head _ => ⟨0, rfl⟩
  | _ :: _, .tail _ h => let ⟨p, hp⟩ := mem_nthError h; ⟨p + 1, hp⟩

/-- Rocq: `Analysis.DialecticaO.R_hyp`. -/
theorem R_hyp {Δ : Nat → sort} {Γ : List Form} {A : Form} (h : A ∈ Γ) : Real Δ Γ A := by
  obtain ⟨p, hp⟩ := mem_nthError h
  refine ⟨var p, fun i => if i = p then var 0 else zeros Γ i, wt_var' (hctx_nth hp), ?_, ?_⟩
  · intro i B hB
    by_cases hi : i = p
    · subst hi
      rw [hp] at hB; cases hB
      show Wt _ (if i = i then var 0 else _) _
      rw [ite_eq_left rfl]; exact wt_var' rfl
    · show Wt _ (if i = p then var 0 else _) _
      rw [ite_eq_right hi]; exact wt_zeros A hB
  · intro xs y ns hx _ _ hh
    have H := hh p A hp
    have e : (fun i => tsub (prepend (y :: xs) ns) (if i = p then var 0 else zeros Γ i)) p = y := by
      show tsub _ (if p = p then var 0 else _) = y
      rw [ite_eq_left rfl]; rfl
    rw [e] at H
    show Dsem A (prepend xs ns p) y ns
    rw [prepend_lt xs ns p Zc (XT_length hx ▸ nthError_lt hp)]
    exact H

/-- Rocq: `Analysis.DialecticaO.R_botE`. -/
theorem R_botE {Δ : Nat → sort} {Γ : List Form} {A : Form} (h : Real Δ Γ .bot) : Real Δ Γ A := by
  obtain ⟨t, s, _, hs, H⟩ := h
  refine ⟨zero (wty A), fun i => tsub (ysub Zc) (s i), wt_zero _ _,
    fun i B hB => wt_ysub (A' := .bot) (hs i B hB) .Z, ?_⟩
  intro xs y ns hx _ hn hh
  refine absurd (H xs Zc ns hx .Z hn ?_) (D_bot _ _ _)
  exact Hyps_ext' hh (fun i => inst_ysub y xs ns Zc (s i))

/-- Rocq: `Analysis.DialecticaO.R_andI`. -/
theorem R_andI {Δ : Nat → sort} {Γ : List Form} {A B : Form} (HwΓ : ∀ B, B ∈ Γ → wf Δ B)
    (HwAB : wf Δ (.conj A B)) (h1 : Real Δ Γ A) (h2 : Real Δ Γ B) : Real Δ Γ (.conj A B) := by
  obtain ⟨t1, s1, ht1, hs1, H1⟩ := h1
  obtain ⟨t2, s2, ht2, hs2, H2⟩ := h2
  let a := fun i => tsub (ysub (pi1 (cty A) (cty B) (var 0))) (s1 i)
  let b := fun i => tsub (ysub (pi2 (cty A) (cty B) (var 0))) (s2 i)
  have ha : ∀ i C, List.nthError Γ i = some C → Wt (sctx Δ (.conj A B) Γ) (a i) (cty C) :=
    fun i C hC => wt_ysub (hs1 i C hC) (wt_pi1 (wt_var' rfl))
  have hb : ∀ i C, List.nthError Γ i = some C → Wt (sctx Δ (.conj A B) Γ) (b i) (cty C) :=
    fun i C hC => wt_ysub (hs2 i C hC) (wt_pi2 (wt_var' rfl))
  refine ⟨tpair (wty A) (wty B) t1 t2, mergeS Γ a b, wt_tpair ht1 ht2,
    fun i C hC => wt_mergeS _ hC (wf_nth HwΓ hC) (ha i C hC) (hb i C hC), ?_⟩
  intro xs y ns hx hy hn hh
  obtain ⟨hha, hhb⟩ := merge_sem hx hn HwΓ (fun i C hC => inst_s (ha i C hC) hx hy hn) hh
  have hA := inst_t ht1 hx hn
  have hB := inst_t ht2 hx hn
  refine (D_and A B ⟨HwAB, .app _ _ _ _ (.app _ _ _ _ (.P _ _) hA) hB, hy, hn⟩).2 ⟨?_, ?_⟩
  · refine Dsem_red (star_pi1 _ _ _ _ _ _) (.refl _) ?_
    exact H1 xs _ ns hx (typing_pi1 hy) hn (Hyps_ext' hha (fun i => inst_ysub y xs ns _ (s1 i)))
  · refine Dsem_red (star_pi2 _ _ _ _ _ _) (.refl _) ?_
    exact H2 xs _ ns hx (typing_pi2 hy) hn (Hyps_ext' hhb (fun i => inst_ysub y xs ns _ (s2 i)))

/-- Rocq: `Analysis.DialecticaO.R_andE1`. -/
theorem R_andE1 {Δ : Nat → sort} {Γ : List Form} {A B : Form} (HwAB : wf Δ (.conj A B)) (h : Real Δ Γ (.conj A B)) : Real Δ Γ A := by
  obtain ⟨t, s, ht, hs, H⟩ := h
  refine ⟨pi1 (wty A) (wty B) t, fun i => tsub (ysub (tpair (cty A) (cty B) (var 0) (zero (cty B)))) (s i),
    wt_pi1 ht, fun i C hC => wt_ysub (hs i C hC) (wt_tpair (wt_var' rfl) (wt_zero _ _)), ?_⟩
  intro xs y ns hx hy hn hh
  have hy' : Typing [] (tpair (cty A) (cty B) y (zero (cty B))) (cty (.conj A B)) :=
    .app _ _ _ _ (.app _ _ _ _ (.P _ _) hy) (typing_zero _)
  have HD := H xs _ ns hx hy' hn (Hyps_ext' hh (fun i => by
    rw [inst_ysub]; show tsub (prepend (tpair _ _ y (tsub _ (zero (cty B))) :: xs) ns) (s i) = _
    rw [tsub_zero]))
  have HD' := ((D_and A B ⟨HwAB, inst_t ht hx hn, hy', hn⟩).1 HD).1
  exact Dsem_fwd (.refl _) (star_pi1 _ _ _ _ _ _) HD'

/-- Rocq: `Analysis.DialecticaO.R_andE2`. -/
theorem R_andE2 {Δ : Nat → sort} {Γ : List Form} {A B : Form} (HwAB : wf Δ (.conj A B)) (h : Real Δ Γ (.conj A B)) : Real Δ Γ B := by
  obtain ⟨t, s, ht, hs, H⟩ := h
  refine ⟨pi2 (wty A) (wty B) t, fun i => tsub (ysub (tpair (cty A) (cty B) (zero (cty A)) (var 0))) (s i),
    wt_pi2 ht, fun i C hC => wt_ysub (hs i C hC) (wt_tpair (wt_zero _ _) (wt_var' rfl)), ?_⟩
  intro xs y ns hx hy hn hh
  have hy' : Typing [] (tpair (cty A) (cty B) (zero (cty A)) y) (cty (.conj A B)) :=
    .app _ _ _ _ (.app _ _ _ _ (.P _ _) (typing_zero _)) hy
  have HD := H xs _ ns hx hy' hn (Hyps_ext' hh (fun i => by
    rw [inst_ysub]; show tsub (prepend (tpair _ _ (tsub _ (zero (cty A))) y :: xs) ns) (s i) = _
    rw [tsub_zero]))
  have HD' := ((D_and A B ⟨HwAB, inst_t ht hx hn, hy', hn⟩).1 HD).2
  exact Dsem_fwd (.refl _) (star_pi2 _ _ _ _ _ _) HD'

/-- Rocq: `Analysis.DialecticaO.ins0`. -/
theorem ins0 {X : Type} (a : X) (f : Nat → X) : ∀ i, ins 0 a f i = prepend [a] f i
  | 0 => rfl
  | _ + 1 => rfl

/-- Rocq: `Analysis.DialecticaO.inst_ysub_eq`. -/
theorem inst_ysub_eq {y : Term} {xs : List Term} {ns : Nat → Term} {Y Y' : Term} (M : Term)
    (h : tsub (prepend (y :: xs) ns) Y = Y') :
    tsub (prepend (y :: xs) ns) (tsub (ysub Y) M) = tsub (prepend (Y' :: xs) ns) M := by
  rw [inst_ysub, h]

/-- Rocq: `Analysis.DialecticaO.R_orI1`. -/
theorem R_orI1 {Δ : Nat → sort} {Γ : List Form} {A B : Form} (HwAB : wf Δ (.disj A B)) (h : Real Δ Γ A) : Real Δ Γ (.disj A B) := by
  obtain ⟨t, s, ht, hs, H⟩ := h
  refine ⟨tpair TN (TPr (wty A) (wty B)) Zc (tpair (wty A) (wty B) t (zero (wty B))),
    fun i => tsub (ysub (pi1 (cty A) (cty B) (var 0))) (s i),
    wt_tpair .Z (wt_tpair ht (wt_zero _ _)), fun i C hC => wt_ysub (hs i C hC) (wt_pi1 (wt_var' rfl)), ?_⟩
  intro xs y ns hx hy hn hh
  have ht' := inst_t ht hx hn
  have hT : Typing [] (tsub (prepend xs ns) (tpair TN (TPr (wty A) (wty B)) Zc
      (tpair (wty A) (wty B) t (zero (wty B))))) (wty (.disj A B)) := by
    show Typing [] (tpair _ _ Zc (tpair _ _ _ (tsub _ (zero (wty B))))) _
    rw [tsub_zero]
    exact .app _ _ _ _ (.app _ _ _ _ (.P _ _) .Z) (.app _ _ _ _ (.app _ _ _ _ (.P _ _) ht') (typing_zero _))
  refine (D_or A B ⟨HwAB, hT, hy, hn⟩).2 (.inl ⟨star_pi1 _ _ _ _ _ _, ?_⟩)
  refine Dsem_red (star_pi1' _ _ (star_pi2 _ _ _ _ _ _)) (.refl _) ?_
  exact H xs _ ns hx (typing_pi1 hy) hn (Hyps_ext' hh (fun i => inst_ysub_eq _ rfl))

/-- Rocq: `Analysis.DialecticaO.R_orI2`. -/
theorem R_orI2 {Δ : Nat → sort} {Γ : List Form} {A B : Form} (HwAB : wf Δ (.disj A B)) (h : Real Δ Γ B) : Real Δ Γ (.disj A B) := by
  obtain ⟨t, s, ht, hs, H⟩ := h
  refine ⟨tpair TN (TPr (wty A) (wty B)) (num 1) (tpair (wty A) (wty B) (zero (wty A)) t),
    fun i => tsub (ysub (pi2 (cty A) (cty B) (var 0))) (s i),
    wt_tpair (.app _ _ _ _ .Suc .Z) (wt_tpair (wt_zero _ _) ht),
    fun i C hC => wt_ysub (hs i C hC) (wt_pi2 (wt_var' rfl)), ?_⟩
  intro xs y ns hx hy hn hh
  have ht' := inst_t ht hx hn
  have hT : Typing [] (tsub (prepend xs ns) (tpair TN (TPr (wty A) (wty B)) (num 1)
      (tpair (wty A) (wty B) (zero (wty A)) t))) (wty (.disj A B)) := by
    show Typing [] (tpair _ _ (num 1) (tpair _ _ (tsub _ (zero (wty A))) _)) _
    rw [tsub_zero]
    exact .app _ _ _ _ (.app _ _ _ _ (.P _ _) (typing_num [] 1))
      (.app _ _ _ _ (.app _ _ _ _ (.P _ _) (typing_zero _)) ht')
  refine (D_or A B ⟨HwAB, hT, hy, hn⟩).2 (.inr ⟨⟨0, star_pi1 _ _ _ _ _ _⟩, ?_⟩)
  refine Dsem_red (star_pi2' _ _ (star_pi2 _ _ _ _ _ _)) (.refl _) ?_
  exact H xs _ ns hx (typing_pi2 hy) hn (Hyps_ext' hh (fun i => inst_ysub_eq _ rfl))

/-- Rocq: `Analysis.DialecticaO.Hyps_cons`. -/
theorem Hyps_cons {A : Form} {Γ : List Form} {x : Term} {xs : List Term} {ys : Nat → Term}
    {ns : Nat → Term} (h0 : Dsem A x (ys 0) ns) (h : Hyps Γ xs (fun i => ys (i + 1)) ns) :
    Hyps (A :: Γ) (x :: xs) ys ns
  | 0, _, hB => by cases hB; exact h0
  | i + 1, B, hB => h i B hB

/-- Rocq: `Analysis.DialecticaO.R_impI`. -/
theorem R_impI {Δ : Nat → sort} {Γ : List Form} {A B : Form} (HwAB : wf Δ (.imp A B)) (h : Real Δ (A :: Γ) B) : Real Δ Γ (.imp A B) := by
  obtain ⟨t, s, ht, hs, H⟩ := h
  let FA := TAr (wty A) (wty B)
  let GA := TAr (wty A) (TAr (cty B) (cty A))
  let f := lamAt (hctx Δ (A :: Γ)) 0 t
  let g := lamAt (hctx Δ (A :: Γ)) 0 (lamAt (sctx Δ B (A :: Γ)) 0 (s 0))
  let ρ := dsub (pi2 (wty A) (cty B) (var 0)) (pi1 (wty A) (cty B) (var 0)) shs
  have hf : Wt (hctx Δ Γ) f FA := wt_ext (Γ := rem 0 (hctx Δ (A :: Γ))) (fun _ => rfl) (wt_lam_at 0 ht)
  have hg : Wt (hctx Δ Γ) g GA :=
    wt_ext (Γ := rem 0 (hctx Δ (A :: Γ))) (fun _ => rfl)
      (wt_lam_at 0 (wt_ext (Γ := rem 0 (sctx Δ B (A :: Γ))) (fun _ => rfl) (wt_lam_at 0 (hs 0 A rfl))))
  refine ⟨tpair FA GA f g, fun i => tsub ρ (s (i + 1)), wt_tpair hf hg, ?_, ?_⟩
  · intro i C hC
    exact wt_tsub (hs (i + 1) C hC)
      (fun | 0 => wt_pi2 (wt_var' rfl) | 1 => wt_pi1 (wt_var' rfl) | _ + 2 => wt_var' rfl)
  · intro xs y ns hx hy hn hh
    have hT : Typing [] (tsub (prepend xs ns) (tpair FA GA f g)) (wty (.imp A B)) :=
      inst_t (wt_tpair hf hg) hx hn
    refine (D_imp A B ⟨HwAB, hT, hy, hn⟩).2 (fun HA => ?_)
    have Ef : Star (app (wty A) (pi1 FA GA (tsub (prepend xs ns) (tpair FA GA f g))) (pi1 (wty A) (cty B) y))
        (tsub (prepend (pi1 (wty A) (cty B) y :: xs) ns) t) := by
      refine star_trans (star_app_l _ _ (star_pi1 _ _ _ _ _ _))
        (star_trans (star_lam_at _ 0 t (prepend xs ns) _ _) ?_)
      have e : tsub (ins 0 (pi1 (wty A) (cty B) y) (prepend xs ns)) t =
          tsub (prepend (pi1 (wty A) (cty B) y :: xs) ns) t := by
        refine tsub_ext ?_ t
        intro i
        match i with
        | 0 => rfl
        | _ + 1 => rfl
      rw [e]; exact .refl _
    have Eg : Star (app (cty B) (app (wty A) (pi2 FA GA (tsub (prepend xs ns) (tpair FA GA f g)))
          (pi1 (wty A) (cty B) y)) (pi2 (wty A) (cty B) y))
        (tsub (prepend (pi2 (wty A) (cty B) y :: pi1 (wty A) (cty B) y :: xs) ns) (s 0)) := by
      refine star_trans (star_app_l _ _ (star_app_l _ _ (star_pi2 _ _ _ _ _ _)))
        (star_trans (star_app_l _ _ (star_lam_at _ 0 _ (prepend xs ns) _ _))
          (star_trans (star_lam_at _ 0 (s 0) _ _ _) ?_))
      have e : tsub (ins 0 (pi2 (wty A) (cty B) y) (ins 0 (pi1 (wty A) (cty B) y) (prepend xs ns))) (s 0) =
          tsub (prepend (pi2 (wty A) (cty B) y :: pi1 (wty A) (cty B) y :: xs) ns) (s 0) := by
        refine tsub_ext ?_ (s 0)
        intro i
        match i with
        | 0 => rfl
        | 1 => rfl
        | _ + 2 => rfl
      rw [e]; exact .refl _
    refine Dsem_red Ef (.refl _) (H _ _ ns (XT_cons (typing_pi1 hy) hx) (typing_pi2 hy) hn ?_)
    refine Hyps_cons (Dsem_fwd (.refl _) Eg HA) (Hyps_ext' hh (fun i => ?_))
    show tsub (prepend (y :: xs) ns) (tsub ρ (s (i + 1))) = _
    rw [tsub_comp]
    refine tsub_ext ?_ _
    intro k
    match k with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl

/-- Rocq: `Analysis.DialecticaO.R_impE`. -/
theorem R_impE {Δ : Nat → sort} {Γ : List Form} {A B : Form} (HwΓ : ∀ B, B ∈ Γ → wf Δ B)
    (HwAB : wf Δ (.imp A B)) (h1 : Real Δ Γ (.imp A B)) (h2 : Real Δ Γ A) : Real Δ Γ B := by
  obtain ⟨t1, s1, ht1, hs1, H1⟩ := h1
  obtain ⟨t2, s2, ht2, hs2, H2⟩ := h2
  let FA := TAr (wty A) (wty B)
  let GA := TAr (wty A) (TAr (cty B) (cty A))
  let a := fun i => tsub (ysub (tpair (wty A) (cty B) (tsub shs t2) (var 0))) (s1 i)
  let b := fun i => tsub (ysub (app (cty B) (app (wty A) (pi2 FA GA (tsub shs t1)) (tsub shs t2)) (var 0))) (s2 i)
  have ha : ∀ i C, List.nthError Γ i = some C → Wt (sctx Δ B Γ) (a i) (cty C) :=
    fun i C hC => wt_ysub (hs1 i C hC) (wt_tpair (wt_shs _ ht2) (wt_var' rfl))
  have hb : ∀ i C, List.nthError Γ i = some C → Wt (sctx Δ B Γ) (b i) (cty C) :=
    fun i C hC => wt_ysub (hs2 i C hC)
      (.app _ _ _ _ (.app _ _ _ _ (wt_pi2 (wt_shs _ ht1)) (wt_shs _ ht2)) (wt_var' rfl))
  refine ⟨app (wty A) (pi1 FA GA t1) t2, mergeS Γ a b, .app _ _ _ _ (wt_pi1 ht1) ht2,
    fun i C hC => wt_mergeS _ hC (wf_nth HwΓ hC) (ha i C hC) (hb i C hC), ?_⟩
  intro xs y ns hx hy hn hh
  obtain ⟨hha, hhb⟩ := merge_sem hx hn HwΓ (fun i C hC => inst_s (ha i C hC) hx hy hn) hh
  have ht1i : Typing [] (tsub (prepend xs ns) t1) (wty (.imp A B)) := inst_t ht1 hx hn
  have ht2i : Typing [] (tsub (prepend xs ns) t2) (wty A) := inst_t ht2 hx hn
  have HI : Dsem (.imp A B) (tsub (prepend xs ns) t1) (tpair (wty A) (cty B) (tsub (prepend xs ns) t2) y) ns :=
    H1 xs _ ns hx (.app _ _ _ _ (.app _ _ _ _ (.P _ _) ht2i) hy) hn
      (Hyps_ext' hha (fun i => inst_ysub_eq _ (by
        show tpair _ _ (tsub _ (tsub shs t2)) y = _
        rw [inst_shs])))
  have HA : Dsem A (tsub (prepend xs ns) t2)
      (app (cty B) (app (wty A) (pi2 FA GA (tsub (prepend xs ns) t1)) (tsub (prepend xs ns) t2)) y) ns :=
    H2 xs _ ns hx (.app _ _ _ _ (.app _ _ _ _ (typing_pi2 ht1i) ht2i) hy) hn
      (Hyps_ext' hhb (fun i => inst_ysub_eq _ (by
        show app _ (app _ (pi2 FA GA (tsub _ (tsub shs t1))) (tsub _ (tsub shs t2))) y = _
        rw [inst_shs, inst_shs])))
  have HI' := (D_imp A B ⟨HwAB, ht1i, .app _ _ _ _ (.app _ _ _ _ (.P _ _) ht2i) hy, hn⟩).1 HI
  refine Dsem_fwd (star_app_r _ _ (star_pi1 _ _ _ _ _ _)) (star_pi2 _ _ _ _ _ _) (HI' ?_)
  exact Dsem_red (star_pi1 _ _ _ _ _ _)
    (star_app _ (star_app_r _ _ (star_pi1 _ _ _ _ _ _)) (star_pi2 _ _ _ _ _ _)) HA

/-! Context maps for a hypothesis added at the front. -/

/-- Rocq: `Analysis.DialecticaO.xsub`. -/
def xsub (X : Term) : Nat → Term := prepend [var 0, tsub shs X] shs

/-- Rocq: `Analysis.DialecticaO.inst_xsub`. -/
theorem inst_xsub (y : Term) (xs : List Term) (ns : Nat → Term) (X M : Term) :
    tsub (prepend (y :: xs) ns) (tsub (xsub X) M) = tsub (prepend (y :: tsub (prepend xs ns) X :: xs) ns) M := by
  rw [tsub_comp]
  refine tsub_ext ?_ _
  intro i
  match i with
  | 0 => rfl
  | 1 => exact inst_shs y xs ns X
  | _ + 2 => rfl

/-- Rocq: `Analysis.DialecticaO.wt_xsub`. -/
theorem wt_xsub {Δ : Nat → sort} {C D : Form} {Γ : List Form} {X M : Term} {T : Ty} (h : Wt (sctx Δ C (D :: Γ)) M T)
    (hX : Wt (hctx Δ Γ) X (wty D)) : Wt (sctx Δ C Γ) (tsub (xsub X) M) T :=
  wt_tsub h (fun | 0 => wt_var' rfl | 1 => wt_shs _ hX | _ + 2 => wt_var' rfl)

/-- Rocq: `Analysis.DialecticaO.inst_hsub`. -/
theorem inst_hsub (xs : List Term) (ns : Nat → Term) (X M : Term) :
    tsub (prepend xs ns) (tsub (prepend [X] var) M) = tsub (prepend (tsub (prepend xs ns) X :: xs) ns) M := by
  rw [tsub_comp]
  refine tsub_ext ?_ _
  intro i
  match i with
  | 0 => rfl
  | _ + 1 => rfl

/-- Rocq: `Analysis.DialecticaO.wt_hsub`. -/
theorem wt_hsub {Δ : Nat → sort} {D : Form} {Γ : List Form} {X M : Term} {T : Ty} (h : Wt (hctx Δ (D :: Γ)) M T)
    (hX : Wt (hctx Δ Γ) X (wty D)) : Wt (hctx Δ Γ) (tsub (prepend [X] var) M) T :=
  wt_tsub h (fun | 0 => hX | _ + 1 => wt_var' rfl)

/-- Rocq: `Analysis.DialecticaO.R_orE`. -/
theorem R_orE {Δ : Nat → sort} {Γ : List Form} {A B C : Form} (HwΓ : ∀ B, B ∈ Γ → wf Δ B)
    (HwAB : wf Δ (.disj A B)) (h0 : Real Δ Γ (.disj A B)) (h1 : Real Δ (A :: Γ) C)
    (h2 : Real Δ (B :: Γ) C) : Real Δ Γ C := by
  obtain ⟨t0, s0, ht0, hs0, H0⟩ := h0
  obtain ⟨t1, s1, ht1, hs1, H1⟩ := h1
  obtain ⟨t2, s2, ht2, hs2, H2⟩ := h2
  let WAB := TPr (wty A) (wty B)
  let xa := pi1 (wty A) (wty B) (pi2 TN WAB t0)
  let xb := pi2 (wty A) (wty B) (pi2 TN WAB t0)
  let zt := pi1 TN WAB t0
  have hxa : Wt (hctx Δ Γ) xa (wty A) := wt_pi1 (wt_pi2 ht0)
  have hxb : Wt (hctx Δ Γ) xb (wty B) := wt_pi2 (wt_pi2 ht0)
  have hzt : Wt (hctx Δ Γ) zt TN := wt_pi1 ht0
  let ymain := tpair (cty A) (cty B) (tsub (xsub xa) (s1 0)) (tsub (xsub xb) (s2 0))
  let sm := fun i => tsub (ysub ymain) (s0 i)
  let sc := fun i => cond (cty (nthD Γ i .bot)) (tsub shs zt) (tsub (xsub xa) (s1 (i + 1)))
    (tsub (xsub xb) (s2 (i + 1)))
  have hym : Wt (sctx Δ C Γ) ymain (cty (.disj A B)) :=
    wt_tpair (wt_xsub (hs1 0 A rfl) hxa) (wt_xsub (hs2 0 B rfl) hxb)
  have hsm : ∀ i D, List.nthError Γ i = some D → Wt (sctx Δ C Γ) (sm i) (cty D) :=
    fun i D hD => wt_ysub (hs0 i D hD) hym
  have hsc : ∀ i D, List.nthError Γ i = some D → Wt (sctx Δ C Γ) (sc i) (cty D) := by
    intro i D hD
    show Wt _ (cond (cty (nthD Γ i .bot)) _ _ _) _
    rw [nthError_nthD hD]
    exact wt_cond (wt_shs _ hzt) (wt_xsub (hs1 (i + 1) D hD) hxa) (wt_xsub (hs2 (i + 1) D hD) hxb)
  refine ⟨cond (wty C) zt (tsub (prepend [xa] var) t1) (tsub (prepend [xb] var) t2), mergeS Γ sm sc,
    wt_cond hzt (wt_hsub ht1 hxa) (wt_hsub ht2 hxb), fun i D hD => wt_mergeS _ hD (wf_nth HwΓ hD) (hsm i D hD) (hsc i D hD), ?_⟩
  intro xs y ns hx hy hn hh
  obtain ⟨hhm, hhc⟩ := merge_sem hx hn HwΓ (fun i D hD => inst_s (hsm i D hD) hx hy hn) hh
  have ht0i : Typing [] (tsub (prepend xs ns) t0) (wty (.disj A B)) := inst_t ht0 hx hn
  have hymi : Typing [] (tsub (prepend (y :: xs) ns) ymain) (cty (.disj A B)) := inst_s hym hx hy hn
  have HO : Dsem (.disj A B) (tsub (prepend xs ns) t0) (tsub (prepend (y :: xs) ns) ymain) ns :=
    H0 xs _ ns hx hymi hn (Hyps_ext' hhm (fun i => inst_ysub y xs ns ymain (s0 i)))
  have hxai : Typing [] (tsub (prepend xs ns) xa) (wty A) := inst_t hxa hx hn
  have hxbi : Typing [] (tsub (prepend xs ns) xb) (wty B) := inst_t hxb hx hn
  rcases (D_or A B ⟨HwAB, ht0i, hymi, hn⟩).1 HO with ⟨hz, HA⟩ | ⟨⟨m, hm⟩, HB⟩
  · refine Dsem_red (cond_0 _ _ _ hz) (.refl _) ?_
    rw [inst_hsub]
    refine H1 _ y ns (XT_cons hxai hx) hy hn (Hyps_cons ?_ ?_)
    · show Dsem A _ (tsub (prepend (y :: tsub (prepend xs ns) xa :: xs) ns) (s1 0)) ns
      rw [← inst_xsub]
      exact Dsem_fwd (.refl _) (star_pi1 _ _ _ _ _ _) HA
    · intro i D hD
      have hc := hhc i D hD
      have hc' : Dsem D (nthD xs i Zc) (tsub (prepend (y :: xs) ns)
          (cond (cty (nthD Γ i .bot)) (tsub shs zt) (tsub (xsub xa) (s1 (i + 1)))
            (tsub (xsub xb) (s2 (i + 1))))) ns := hc
      rw [tsub_cond, inst_shs, inst_xsub] at hc'
      exact Dsem_fwd (.refl _) (cond_0 _ _ _ hz) hc'
  · refine Dsem_red (cond_S _ _ _ hm) (.refl _) ?_
    rw [inst_hsub]
    refine H2 _ y ns (XT_cons hxbi hx) hy hn (Hyps_cons ?_ ?_)
    · show Dsem B _ (tsub (prepend (y :: tsub (prepend xs ns) xb :: xs) ns) (s2 0)) ns
      rw [← inst_xsub]
      exact Dsem_fwd (.refl _) (star_pi2 _ _ _ _ _ _) HB
    · intro i D hD
      have hc := hhc i D hD
      have hc' : Dsem D (nthD xs i Zc) (tsub (prepend (y :: xs) ns)
          (cond (cty (nthD Γ i .bot)) (tsub shs zt) (tsub (xsub xa) (s1 (i + 1)))
            (tsub (xsub xb) (s2 (i + 1))))) ns := hc
      rw [tsub_cond, inst_shs, inst_xsub, inst_xsub] at hc'
      exact Dsem_fwd (.refl _) (cond_S _ _ _ hm) hc'

/-! Inserting a variable after the hypotheses. -/

/-- Rocq: `Analysis.DialecticaO.prepend_lt_indep`. -/
theorem prepend_lt_indep {X : Type} : ∀ (xs : List X) (f g : Nat → X) (k : Nat), k < xs.length →
    prepend xs f k = prepend xs g k
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, _, 0, _ => rfl
  | _ :: xs, f, g, k + 1, h => prepend_lt_indep xs f g k (Nat.lt_of_succ_lt_succ h)

theorem exists_add_of_lt : ∀ {n k : Nat}, n < k → ∃ j, k = n + j + 1
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, k + 1, _ => ⟨k, by rw [Nat.zero_add]⟩
  | n + 1, k + 1, h =>
    let ⟨j, e⟩ := exists_add_of_lt (Nat.lt_of_succ_lt_succ h)
    ⟨j, by rw [e, Nat.add_right_comm n 1 j]⟩

theorem ins_spec {X : Type} (n : Nat) (a : X) (f : Nat → X) (k : Nat) :
    (k < n ∧ ins n a f k = f k) ∨ (k = n ∧ ins n a f k = a) ∨
      (∃ j, k = n + j + 1 ∧ ins n a f k = f (n + j)) := by
  by_cases h1 : k < n
  · exact .inl ⟨h1, ite_eq_left h1⟩
  · by_cases h2 : k = n
    · exact .inr (.inl ⟨h2, (ite_eq_right h1).trans (ite_eq_left h2)⟩)
    · obtain ⟨j, rfl⟩ := exists_add_of_lt (Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (fun e => h2 e.symm))
      exact .inr (.inr ⟨j, rfl, (ite_eq_right h1).trans (ite_eq_right h2)⟩)

/-- Rocq: `Analysis.DialecticaO.ins_prepend`. -/
theorem ins_prepend {X : Type} (xs : List X) (ns : Nat → X) (a : X) (k : Nat) :
    ins xs.length a (prepend xs ns) k = prepend xs (prepend [a] ns) k := by
  rcases ins_spec xs.length a (prepend xs ns) k with ⟨h, e⟩ | ⟨rfl, e⟩ | ⟨j, rfl, e⟩
  · rw [e]; exact prepend_lt_indep xs _ _ k h
  · rw [e]; exact (prepend_ge xs (prepend [a] ns) 0).symm
  · rw [e, prepend_ge]; exact (prepend_ge xs (prepend [a] ns) (j + 1)).symm

/-- Rocq: `Analysis.DialecticaO.tsub_ins`. -/
theorem tsub_ins (ρ : Nat → Term) (n : Nat) (a : Term) (f : Nat → Term) (k : Nat) :
    tsub ρ (ins n a f k) = ins n (tsub ρ a) (fun k => tsub ρ (f k)) k := by
  show tsub ρ (if k < n then f k else if k = n then a else f (Nat.pred k)) =
    (if k < n then tsub ρ (f k) else if k = n then tsub ρ a else tsub ρ (f (Nat.pred k)))
  by_cases h1 : k < n
  · rw [ite_eq_left h1, ite_eq_left h1]
  · by_cases h2 : k = n
    · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left h2, ite_eq_left h2]
    · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, ite_eq_right h2]

/-- Rocq: `Analysis.DialecticaO.ins_ext`. -/
theorem ins_ext {X : Type} (n : Nat) (a : X) {f g : Nat → X} (h : ∀ k, f k = g k) (k : Nat) :
    ins n a f k = ins n a g k := by
  show (if k < n then f k else if k = n then a else f (Nat.pred k)) =
    (if k < n then g k else if k = n then a else g (Nat.pred k))
  rw [h k, h (Nat.pred k)]

/-- Rocq: `Analysis.DialecticaO.wt_ins`. -/
theorem wt_ins {Δ Γ : Nat → Ty} {n : Nat} {a : Term} {f : Nat → Term}
    (h1 : ∀ k, k < n → Wt Δ (f k) (Γ k)) (h2 : Wt Δ a (Γ n))
    (h3 : ∀ j, Wt Δ (f (n + j)) (Γ (n + j + 1))) : ∀ k, Wt Δ (ins n a f k) (Γ k) := by
  intro k
  rcases ins_spec n a f k with ⟨h, e⟩ | ⟨rfl, e⟩ | ⟨j, rfl, e⟩
  · rw [e]; exact h1 k h
  · rw [e]; exact h2
  · rw [e]; exact h3 j

theorem map_map {α β γ : Type} (f : α → β) (g : β → γ) : ∀ l : List α, (l.map f).map g = l.map (fun x => g (f x))
  | [] => rfl
  | _ :: l => congrArg (_ :: ·) (map_map f g l)

theorem map_ext {α β : Type} {f g : α → β} (h : ∀ a, f a = g a) : ∀ l : List α, l.map f = l.map g
  | [] => rfl
  | a :: l => congrArg₂ (· :: ·) (h a) (map_ext h l)

/-- Rocq: `Analysis.DialecticaO.hctx_shift`. -/
theorem hctx_shift {Δ : Nat → sort} (Γ : List Form) : hctx Δ (Γ.map fshift) = hctx Δ Γ := by
  unfold hctx
  rw [map_map, map_ext (f := fun x => wty (fshift x)) (g := wty) (fun A => wty_subst A shiftSub) Γ]

/-- Rocq: `Analysis.DialecticaO.sctx_shift`. -/
theorem sctx_shift {Δ : Nat → sort} (A : Form) (Γ : List Form) : sctx Δ A (Γ.map fshift) = sctx Δ A Γ := by
  unfold sctx
  rw [map_map, map_ext (f := fun x => wty (fshift x)) (g := wty) (fun A => wty_subst A shiftSub) Γ]

/-- Rocq: `Analysis.DialecticaO.XT_shift`. -/
theorem XT_shift {Γ : List Form} {xs : List Term} (h : XT Γ xs) : XT (Γ.map fshift) xs := by
  induction h with
  | nil => exact .nil
  | cons hx _ ih => exact .cons (by show Typing [] _ (wty (fshift _)); rw [fshift, wty_subst]; exact hx) ih

/-- Rocq: `Analysis.DialecticaO.XT_unshift`. -/
theorem XT_unshift : ∀ {Γ : List Form} {xs : List Term}, XT (Γ.map fshift) xs → XT Γ xs
  | [], _, h => by cases h; exact .nil
  | _ :: _, _, h => by
    cases h with
    | cons hx h' =>
      refine .cons ?_ (XT_unshift h')
      have hx' : Typing [] _ (wty (fsubst shiftSub _)) := hx
      rw [wty_subst] at hx'
      exact hx'

/-- Rocq: `Analysis.DialecticaO.nth_error_shift`. -/
theorem nthError_shift : ∀ {Γ : List Form} {i : Nat} {D : Form}, List.nthError (Γ.map fshift) i = some D →
    ∃ D', D = fshift D' ∧ List.nthError Γ i = some D'
  | _ :: _, 0, _, h => by cases h; exact ⟨_, rfl, rfl⟩
  | _ :: Γ, i + 1, _, h => nthError_shift (Γ := Γ) (i := i) h

/-- Rocq: `Analysis.DialecticaO.nth_error_shift'`. -/
theorem nthError_shift' : ∀ {Γ : List Form} {i : Nat} {D : Form}, List.nthError Γ i = some D →
    List.nthError (Γ.map fshift) i = some (fshift D)
  | _ :: _, 0, _, h => by cases h; rfl
  | _ :: Γ, i + 1, _, h => nthError_shift' (Γ := Γ) (i := i) h

/-- Rocq: `Analysis.DialecticaO.D_shift1`. -/
theorem D_shift1 (A : Form) (x y z : Term) (ns : Nat → Term) :
    Dsem (fshift A) x y (prepend [z] ns) ↔ Dsem A x y ns :=
  (D_shift A x y _).trans (Dsem_ext A x y (fun _ => rfl))

/-- Rocq: `Analysis.DialecticaO.Ns_star`. -/
theorem Ns_star (ns : Nat → Term) {z z' : Term} (h : Star z z') :
    ∀ j, Star (prepend [z] ns j) (prepend [z'] ns j)
  | 0 => h
  | _ + 1 => .refl _

/-! The hypothesis context, with a variable of sort `s` inserted after the
hypotheses. -/

/-- Rocq: `Analysis.DialecticaO.hctx_lt'`. -/
theorem hctx_lt' {Δ Δ' : Nat → sort} (Γ : List Form) (k : Nat) (H : k < Γ.length) :
    hctx Δ Γ k = hctx Δ' Γ k :=
  prepend_lt_indep _ _ _ k (by rw [length_map']; exact H)

/-- Rocq: `Analysis.DialecticaO.hctx_n`. -/
theorem hctx_n {Δ : Nat → sort} (s : sort) (Γ : List Form) : hctx (scons s Δ) Γ Γ.length = sty s :=
  hctx_plus Γ 0

/-- Rocq: `Analysis.DialecticaO.hctx_gt`. -/
theorem hctx_gt {Δ : Nat → sort} (s : sort) (Γ : List Form) (k : Nat) (H : Γ.length < k) :
    hctx (scons s Δ) Γ k = hctx Δ Γ (Nat.pred k) := by
  obtain ⟨j, rfl⟩ := exists_add_of_lt H
  exact (hctx_plus (Δ := scons s Δ) Γ (j + 1)).trans (hctx_plus (Δ := Δ) Γ j).symm

/-- Rocq: `Analysis.DialecticaO.rem_hctx`. -/
theorem rem_hctx {Δ : Nat → sort} (s : sort) (Γ : List Form) (k : Nat) :
    rem Γ.length (hctx (scons s Δ) Γ) k = hctx Δ Γ k := by
  by_cases h : k < Γ.length
  · exact (ite_eq_left h).trans (hctx_lt' Γ k h)
  · exact (ite_eq_right h).trans (hctx_gt s Γ (k + 1) (Nat.lt_succ_of_le (Nat.le_of_not_lt h)))

/-- Rocq: `Analysis.DialecticaO.R_allI`. -/
theorem R_allI {Δ : Nat → sort} {Γ : List Form} {s : sort} {A : Form}
    (h : Real (scons s Δ) (Γ.map fshift) A) : Real Δ Γ (.all s A) := by
  obtain ⟨t, s0, ht, hs, H⟩ := h
  rw [hctx_shift] at ht
  let ρ := prepend [pi2 (sty s) (cty A) (var 0)] (ins Γ.length (pi1 (sty s) (cty A) (var 0)) shs)
  refine ⟨lamAt (hctx (scons s Δ) Γ) Γ.length t, fun i => tsub ρ (s0 i), ?_, ?_, ?_⟩
  · have := wt_lam_at Γ.length ht
    rw [hctx_n] at this
    exact wt_ext (rem_hctx s Γ) this
  · intro i D hD
    have hsi : Wt (sctx (scons s Δ) A Γ) (s0 i) (cty D) := by
      have := hs i (fshift D) (nthError_shift' hD)
      rw [sctx_shift] at this
      exact (cty_subst D shiftSub) ▸ this
    refine wt_tsub hsi ?_
    intro k
    match k with
    | 0 => exact wt_pi2 (wt_var' rfl)
    | k + 1 =>
      show Wt _ (ins Γ.length _ shs k) (hctx (scons s Δ) Γ k)
      refine wt_ins (Δ := sctx Δ (.all s A) Γ) (Γ := hctx (scons s Δ) Γ) (n := Γ.length) (f := shs)
        (fun k hk => wt_var' (hctx_lt' Γ k hk)) ?_ (fun j => wt_var' ?_) k
      · rw [hctx_n]; exact wt_pi1 (wt_var' rfl)
      · show hctx Δ Γ (Γ.length + j) = hctx (scons s Δ) Γ (Γ.length + (j + 1))
        rw [hctx_plus, hctx_plus]; rfl
  · intro xs y ns hx hy hn hh
    have hlen := XT_length hx
    have hz : Typing [] (pi1 (sty s) (cty A) y) (sty s) := typing_pi1 hy
    refine (D_all s A _ y ns).2 (Dsem_red (star_lam_at _ Γ.length t (prepend xs ns) _ _) (.refl _) ?_)
    have e : tsub (ins Γ.length (pi1 (sty s) (cty A) y) (prepend xs ns)) t =
        tsub (prepend xs (prepend [pi1 (sty s) (cty A) y] ns)) t := by
      refine tsub_ext ?_ t
      intro k
      show ins Γ.length _ _ k = _
      rw [← hlen]; exact ins_prepend xs ns _ k
    rw [e]
    refine H xs _ _ (XT_shift hx) (typing_pi2 hy) (Ns_cons hz hn) ?_
    intro i D' hD'
    obtain ⟨D, rfl, hD⟩ := nthError_shift hD'
    refine (D_shift1 D _ _ _ ns).2 ?_
    have hhi := hh i D hD
    have e2 : tsub (prepend (y :: xs) ns) (tsub ρ (s0 i)) =
        tsub (prepend (pi2 (sty s) (cty A) y :: xs) (prepend [pi1 (sty s) (cty A) y] ns)) (s0 i) := by
      rw [tsub_comp]
      refine tsub_ext ?_ _
      intro k
      match k with
      | 0 => rfl
      | k + 1 =>
        show tsub (prepend (y :: xs) ns) (ins Γ.length (pi1 (sty s) (cty A) (var 0)) shs k) = prepend xs _ k
        rw [tsub_ins]
        refine (ins_ext Γ.length _ (g := prepend xs ns) (fun _ => rfl) k).trans ?_
        rw [← hlen]; exact ins_prepend xs ns (pi1 (sty s) (cty A) y) k
    have hhi' : Dsem D (nthD xs i Zc) (tsub (prepend (y :: xs) ns) (tsub ρ (s0 i))) ns := hhi
    rw [e2] at hhi'
    exact hhi'

/-- Rocq: `Analysis.DialecticaO.wt_tr_at`. -/
theorem wt_tr_at {Δ : Nat → sort} {Γ' : Nat → Ty} {k : Nat} (h : ∀ j, Γ' (k + j) = Vty Δ j) {t : tm}
    {s : sort} (ht : wsort Δ t s) : Wt Γ' (tsub (fun j => var (k + j)) (tr t)) (sty s) :=
  wt_tsub (wt_tr (Γ := Vty Δ) (fun _ => rfl) ht) (fun j => wt_var' (h j))

/-- Rocq: `Analysis.DialecticaO.inst_tr_at`. -/
theorem inst_tr_at (xs : List Term) (ns : Nat → Term) (t : tm) :
    tsub (prepend xs ns) (tsub (fun j => var (xs.length + j)) (tr t)) = tsub ns (tr t) := by
  rw [tsub_comp]
  refine tsub_ext ?_ _
  intro j
  exact prepend_ge xs ns j

theorem inst_tr_at' (y : Term) (xs : List Term) (ns : Nat → Term) (t : tm) :
    tsub (prepend (y :: xs) ns) (tsub (fun j => var (xs.length + j + 1)) (tr t)) = tsub ns (tr t) := by
  rw [tsub_comp]
  refine tsub_ext ?_ _
  intro j
  exact prepend_ge xs ns j

/-- Rocq: `Analysis.DialecticaO.R_allE`. -/
theorem R_allE {Δ : Nat → sort} {Γ : List Form} {s : sort} {A : Form} {r : tm} (Hr : wsort Δ r s)
    (h : Real Δ Γ (.all s A)) : Real Δ Γ (sub1 A r) := by
  obtain ⟨t, s0, ht, hs, H⟩ := h
  have hrt : Wt (hctx Δ Γ) (tsub (fun j => var (Γ.length + j)) (tr r)) (sty s) :=
    wt_tr_at (fun j => hctx_plus Γ j) Hr
  have hrts : Wt (sctx Δ (sub1 A r) Γ) (tsub (fun j => var (Γ.length + j + 1)) (tr r)) (sty s) :=
    wt_tsub (wt_tr (Γ := Vty Δ) (fun _ => rfl) Hr) (fun j => wt_var' (hctx_plus Γ j))
  refine ⟨app (sty s) t (tsub (fun j => var (Γ.length + j)) (tr r)),
    fun i => tsub (ysub (tpair (sty s) (cty A) (tsub (fun j => var (Γ.length + j + 1)) (tr r)) (var 0))) (s0 i),
    ?_, ?_, ?_⟩
  · show Wt _ _ (wty (fsubst _ A)); rw [wty_subst]; exact .app _ _ _ _ ht hrt
  · intro i D hD
    exact wt_ysub (A' := .all s A) (hs i D hD) (wt_tpair hrts (wt_var' (cty_subst A _)))
  · intro xs y ns hx hy hn hh
    have hlen := XT_length hx
    have hrr : Typing [] (tsub ns (tr r)) (sty s) := typing_tr hn Hr
    have Erts : tsub (prepend (y :: xs) ns) (tsub (fun j => var (Γ.length + j + 1)) (tr r)) = tsub ns (tr r) := by
      rw [← hlen]; exact inst_tr_at' y xs ns r
    have Ert : tsub (prepend xs ns) (tsub (fun j => var (Γ.length + j)) (tr r)) = tsub ns (tr r) := by
      rw [← hlen]; exact inst_tr_at xs ns r
    have hy' : Typing [] y (cty A) := by
      have h' : Typing [] y (cty (fsubst (inst1 r) A)) := hy
      rw [cty_subst] at h'; exact h'
    have HA : Dsem (.all s A) (tsub (prepend xs ns) t) (tpair (sty s) (cty A) (tsub ns (tr r)) y) ns :=
      H xs _ ns hx (.app _ _ _ _ (.app _ _ _ _ (.P _ _) hrr) hy') hn
        (Hyps_ext' hh (fun i => inst_ysub_eq _ (by
          show tpair _ _ (tsub _ (tsub (fun j => var (Γ.length + j + 1)) (tr r))) y = _
          rw [Erts])))
    have HA' := (D_all s A _ _ ns).1 HA
    refine (D_sub1 A r _ y ns).2 ?_
    show Dsem A (app (sty s) (tsub (prepend xs ns) t) (tsub (prepend xs ns) (tsub _ (tr r)))) y _
    rw [Ert]
    exact (Dsem_star A (star_app_r _ _ (star_pi1 _ _ _ _ _ _)) (star_pi2 _ _ _ _ _ _)
      (Ns_star ns (star_pi1 _ _ _ _ _ _))).1 HA'

/-- Rocq: `Analysis.DialecticaO.R_exI`. -/
theorem R_exI {Δ : Nat → sort} {Γ : List Form} {s : sort} {A : Form} {r : tm} (Hr : wsort Δ r s)
    (h : Real Δ Γ (sub1 A r)) : Real Δ Γ (.ex s A) := by
  obtain ⟨t, s0, ht, hs, H⟩ := h
  have hrt : Wt (hctx Δ Γ) (tsub (fun j => var (Γ.length + j)) (tr r)) (sty s) :=
    wt_tr_at (fun j => hctx_plus Γ j) Hr
  have ES : sctx Δ (sub1 A r) Γ = sctx Δ (.ex s A) Γ := by
    unfold sctx; show prepend (cty (fsubst _ A) :: _) (Vty Δ) = _; rw [cty_subst]; rfl
  refine ⟨tpair (sty s) (wty A) (tsub (fun j => var (Γ.length + j)) (tr r)) t, s0, ?_, ?_, ?_⟩
  · have ht' : Wt (hctx Δ Γ) t (wty (fsubst (inst1 r) A)) := ht
    rw [wty_subst] at ht'
    exact wt_tpair hrt ht'
  · intro i D hD; rw [← ES]; exact hs i D hD
  · intro xs y ns hx hy hn hh
    have hlen := XT_length hx
    have Ert : tsub (prepend xs ns) (tsub (fun j => var (Γ.length + j)) (tr r)) = tsub ns (tr r) := by
      rw [← hlen]; exact inst_tr_at xs ns r
    have hy' : Typing [] y (cty (sub1 A r)) := by
      show Typing [] y (cty (fsubst _ A)); rw [cty_subst]; exact hy
    have HA := (D_sub1 A r _ y ns).1 (H xs y ns hx hy' hn hh)
    refine (D_ex s A _ y ns).2 ((Dsem_star A (star_pi2 _ _ _ _ _ _) (.refl _) ?_).2 HA)
    intro j
    match j with
    | 0 =>
      show Star (pi1 (sty s) (wty A) (tpair (sty s) (wty A) (tsub (prepend xs ns) (tsub _ (tr r))) _)) _
      rw [Ert]; exact star_pi1 _ _ _ _ _ _
    | _ + 1 => exact .refl _

/-- Rocq: `Analysis.DialecticaO.R_exE`. -/
theorem R_exE {Δ : Nat → sort} {Γ : List Form} {s : sort} {A B : Form} (HwΓ : ∀ B, B ∈ Γ → wf Δ B)
    (h0 : Real Δ Γ (.ex s A)) (h1 : Real (scons s Δ) (A :: Γ.map fshift) (fshift B)) : Real Δ Γ B := by
  obtain ⟨t0, s0, ht0, hs0, H0⟩ := h0
  obtain ⟨t1, s1, ht1, hs1, H1⟩ := h1
  have hxa : Wt (hctx Δ Γ) (pi2 (sty s) (wty A) t0) (wty A) := wt_pi2 ht0
  have hzt : Wt (hctx Δ Γ) (pi1 (sty s) (wty A) t0) (sty s) := wt_pi1 ht0
  let σ := prepend [pi2 (sty s) (wty A) t0] (ins Γ.length (pi1 (sty s) (wty A) t0) var)
  let τ := prepend [var 0, tsub shs (pi2 (sty s) (wty A) t0)]
    (ins Γ.length (tsub shs (pi1 (sty s) (wty A) t0)) shs)
  have hτ : ∀ M T, Wt (sctx (scons s Δ) (fshift B) (A :: Γ.map fshift)) M T →
      Wt (sctx Δ B Γ) (tsub τ M) T := by
    intro M T hM
    refine wt_tsub hM ?_
    intro k
    match k with
    | 0 => exact wt_var' (cty_subst B shiftSub).symm
    | 1 => exact wt_shs _ hxa
    | k + 2 =>
      show Wt _ (ins Γ.length _ shs k) (hctx (scons s Δ) (Γ.map fshift) k)
      rw [hctx_shift]
      refine wt_ins (Δ := sctx Δ B Γ) (Γ := hctx (scons s Δ) Γ) (n := Γ.length) (f := shs)
        (fun k hk => wt_var' (hctx_lt' Γ k hk)) ?_ (fun j => wt_var' ?_) k
      · rw [hctx_n]; exact wt_shs _ hzt
      · show hctx Δ Γ (Γ.length + j) = hctx (scons s Δ) Γ (Γ.length + (j + 1))
        rw [hctx_plus, hctx_plus]; rfl
  let sm := fun i => tsub (ysub (tsub τ (s1 0))) (s0 i)
  let ss := fun i => tsub τ (s1 (i + 1))
  have hsm : ∀ i D, List.nthError Γ i = some D → Wt (sctx Δ B Γ) (sm i) (cty D) :=
    fun i D hD => wt_ysub (hs0 i D hD) (hτ _ _ (hs1 0 A rfl))
  have hss : ∀ i D, List.nthError Γ i = some D → Wt (sctx Δ B Γ) (ss i) (cty D) := by
    intro i D hD
    have := hτ _ _ (hs1 (i + 1) (fshift D) (nthError_shift' hD))
    exact (cty_subst D shiftSub) ▸ this
  refine ⟨tsub σ t1, mergeS Γ sm ss, ?_,
    fun i D hD => wt_mergeS _ hD (wf_nth HwΓ hD) (hsm i D hD) (hss i D hD), ?_⟩
  · have ht1' : Wt (hctx (scons s Δ) (A :: Γ.map fshift)) t1 (wty B) := by
      have h' : Wt (hctx (scons s Δ) (A :: Γ.map fshift)) t1 (wty (fsubst shiftSub B)) := ht1
      rw [wty_subst] at h'; exact h'
    refine wt_tsub ht1' ?_
    intro k
    match k with
    | 0 => exact hxa
    | k + 1 =>
      show Wt _ (ins Γ.length _ var k) (hctx (scons s Δ) (Γ.map fshift) k)
      rw [hctx_shift]
      refine wt_ins (Δ := hctx Δ Γ) (Γ := hctx (scons s Δ) Γ) (n := Γ.length) (f := var)
        (fun k hk => wt_var' (hctx_lt' Γ k hk)) ?_ (fun j => wt_var' ?_) k
      · rw [hctx_n]; exact hzt
      · show hctx Δ Γ (Γ.length + j) = hctx (scons s Δ) Γ (Γ.length + (j + 1))
        rw [hctx_plus, hctx_plus]; rfl
  · intro xs y ns hx hy hn hh
    have hlen := XT_length hx
    obtain ⟨hhm, hhs⟩ := merge_sem hx hn HwΓ (fun i D hD => inst_s (hsm i D hD) hx hy hn) hh
    have ht0i : Typing [] (tsub (prepend xs ns) t0) (wty (.ex s A)) := inst_t ht0 hx hn
    have hxai : Typing [] (pi2 (sty s) (wty A) (tsub (prepend xs ns) t0)) (wty A) := typing_pi2 ht0i
    have hzti : Typing [] (pi1 (sty s) (wty A) (tsub (prepend xs ns) t0)) (sty s) := typing_pi1 ht0i
    have Eτ : ∀ M, tsub (prepend (y :: xs) ns) (tsub τ M) =
        tsub (prepend (y :: pi2 (sty s) (wty A) (tsub (prepend xs ns) t0) :: xs)
          (prepend [pi1 (sty s) (wty A) (tsub (prepend xs ns) t0)] ns)) M := by
      intro M
      rw [tsub_comp]
      refine tsub_ext ?_ _
      intro k
      match k with
      | 0 => rfl
      | 1 => exact inst_shs _ _ _ _
      | k + 2 =>
        show tsub (prepend (y :: xs) ns) (ins Γ.length (tsub shs (pi1 (sty s) (wty A) t0)) shs k) =
          prepend xs _ k
        rw [tsub_ins, inst_shs]
        refine (ins_ext Γ.length _ (g := prepend xs ns) (fun _ => rfl) k).trans ?_
        rw [← hlen]; exact ins_prepend xs ns _ k
    have Eσ : tsub (prepend xs ns) (tsub σ t1) =
        tsub (prepend (pi2 (sty s) (wty A) (tsub (prepend xs ns) t0) :: xs)
          (prepend [pi1 (sty s) (wty A) (tsub (prepend xs ns) t0)] ns)) t1 := by
      rw [tsub_comp]
      refine tsub_ext ?_ _
      intro k
      match k with
      | 0 => rfl
      | k + 1 =>
        show tsub (prepend xs ns) (ins Γ.length (pi1 (sty s) (wty A) t0) var k) = prepend xs _ k
        rw [tsub_ins]
        refine (ins_ext Γ.length _ (g := prepend xs ns) (fun _ => rfl) k).trans ?_
        rw [← hlen]; exact ins_prepend xs ns _ k
    have hyi : Typing [] (tsub (prepend (y :: xs) ns) (tsub τ (s1 0))) (cty A) :=
      inst_s (hτ _ _ (hs1 0 A rfl)) hx hy hn
    have HE : Dsem (.ex s A) (tsub (prepend xs ns) t0) (tsub (prepend (y :: xs) ns) (tsub τ (s1 0))) ns :=
      H0 xs _ ns hx hyi hn (Hyps_ext' hhm (fun i => inst_ysub y xs ns _ (s0 i)))
    have HE' := (D_ex s A _ _ ns).1 HE
    rw [Eτ] at HE'
    rw [Eσ]
    refine (D_shift1 B _ y _ ns).1 (H1 _ y _ (XT_cons hxai (XT_shift hx))
      (by show Typing [] y (cty (fsubst _ B)); rw [cty_subst]; exact hy) (Ns_cons hzti hn) (Hyps_cons HE' ?_))
    intro i D' hD'
    obtain ⟨D, rfl, hD⟩ := nthError_shift hD'
    refine (D_shift1 D _ _ _ ns).2 ?_
    have hsi : Dsem D (nthD xs i Zc) (tsub (prepend (y :: xs) ns) (tsub τ (s1 (i + 1)))) ns := hhs i D hD
    rw [Eτ] at hsi
    exact hsi

/-- Axioms with trivial realizers. Rocq: `Analysis.DialecticaO.R_axiom`. -/
theorem R_axiom {Δ : Nat → sort} (Γ : List Form) {A : Form} (Hw : wf Δ A)
    (h : ∀ x y ns, DT A Δ x y ns → Dsem A x y ns) : Real Δ Γ A :=
  ⟨zero (wty A), zeros Γ, wt_zero _ _, fun _ _ hB => wt_zeros A hB, fun _ y ns _ hy hn _ => by
    rw [tsub_zero]; exact h _ y ns ⟨Hw, typing_zero _, hy, hn⟩⟩

/-- Rocq: `Analysis.DialecticaO.tr_value`. -/
theorem tr_value {Δ : Nat → sort} {ns : Nat → Term} {t : tm} (hn : Ns Δ ns) (ht : wsort Δ t sN) :
    ∃ k, Star (tsub ns (tr t)) (num k) :=
  T_eval (typing_tr hn ht)

/-- Rocq: `Analysis.DialecticaO.R_refl`. -/
theorem R_refl {Δ : Nat → sort} (Γ : List Form) {t : tm} (Ht : wsort Δ t sN) : Real Δ Γ (.eq t t) :=
  R_axiom Γ ⟨Ht, Ht⟩ fun x y _ ⟨_, _, _, hn⟩ =>
    (D_eq t t x y hn Ht Ht).2 (let ⟨k, hk⟩ := tr_value hn Ht; ⟨k, hk, hk⟩)

/-- Conversion: the equations of all the constants. Rocq: `Analysis.DialecticaO.R_conv`. -/
theorem R_conv {Δ : Nat → sort} (Γ : List Form) {s t : tm} (Hs : wsort Δ s sN) (Ht : wsort Δ t sN)
    (Hst : Star s t) : Real Δ Γ (.eq s t) :=
  R_axiom Γ ⟨Hs, Ht⟩ fun x y ns ⟨_, _, _, hn⟩ =>
    (D_eq s t x y hn Hs Ht).2 (let ⟨k, hk⟩ := tr_value hn Ht; ⟨k, star_trans (star_tsub' ns Hst) hk, hk⟩)

/-- Open conversion: the recursion equations at symbolic arguments.
Rocq: `Analysis.DialecticaO.R_oconv`. -/
theorem R_oconv {Δ : Nat → sort} (Γ : List Form) {s t : tm} (Hs : wsort Δ s sN) (Ht : wsort Δ t sN)
    (Hst : OStar s t) : Real Δ Γ (.eq s t) :=
  R_axiom Γ ⟨Hs, Ht⟩ fun x y ns ⟨_, _, _, hn⟩ =>
    (D_eq s t x y hn Hs Ht).2 (let ⟨k, hk⟩ := tr_value hn Ht;
      ⟨k, ostar_value (ostar_tsub ns Hst) (typing_tr hn Hs) hk, hk⟩)

/-- Rocq: `Analysis.DialecticaO.R_succ_ne`. -/
theorem R_succ_ne {Δ : Nat → sort} (Γ : List Form) {t : tm} (Ht : wsort Δ t sN) :
    Real Δ Γ (Form.eq (ts t) tz).neg :=
  R_axiom Γ ⟨⟨.app _ _ _ _ .Suc Ht, .Z⟩, trivial⟩ fun _ _ ns hT => (D_imp _ _ hT).2 fun HE => by
    obtain ⟨_, _, _, hn⟩ := hT
    obtain ⟨m, h1, h2⟩ := (D_eq _ _ _ _ hn (.app _ _ _ _ .Suc Ht) .Z).1 HE
    have e : m = 0 := num_inj (star_from_num (n := 0) h2)
    subst e
    obtain ⟨k, hk⟩ := tr_value hn Ht
    have hk' : Star (tsub ns (tr (ts t))) (num (k + 1)) := star_app_r TN Suc hk
    exact Nat.noConfusion (star_num_unique hk' h1)

/-- Rocq: `Analysis.DialecticaO.R_succ_inj`. -/
theorem R_succ_inj {Δ : Nat → sort} {Γ : List Form} {s t : tm} (Hs' : wsort Δ s sN) (Ht' : wsort Δ t sN)
    (h : Real Δ Γ (.eq (ts s) (ts t))) : Real Δ Γ (.eq s t) := by
  obtain ⟨t0, s0, ht, hs, H⟩ := h
  refine ⟨t0, s0, ht, hs, fun xs y ns hx hy hn hh => ?_⟩
  obtain ⟨m, h1, h2⟩ :=
    (D_eq _ _ _ _ hn (.app _ _ _ _ .Suc Hs') (.app _ _ _ _ .Suc Ht')).1 (H xs y ns hx hy hn hh)
  refine (D_eq _ _ _ _ hn Hs' Ht').2 ?_
  obtain ⟨a, ha⟩ := tr_value hn Hs'
  obtain ⟨b, hb⟩ := tr_value hn Ht'
  have ha' : Star (tsub ns (tr (ts s))) (num (a + 1)) := star_app_r TN Suc ha
  have hb' : Star (tsub ns (tr (ts t))) (num (b + 1)) := star_app_r TN Suc hb
  have e1 := star_num_unique ha' h1
  have e2 := star_num_unique hb' h2
  have e : a = b := Nat.succ.inj (e1.trans e2.symm)
  subst e
  exact ⟨a, ha, hb⟩

/-- Rocq: `Analysis.DialecticaO.sctx_cty`. -/
theorem sctx_cty {Δ : Nat → sort} {A A' : Form} (Γ : List Form) (E : cty A = cty A') :
    sctx Δ A Γ = sctx Δ A' Γ := by
  unfold sctx; rw [E]

/-- Rocq: `Analysis.DialecticaO.R_leib`. -/
theorem R_leib {Δ : Nat → sort} {Γ : List Form} {A : Form} {a b : tm} (HwΓ : ∀ B, B ∈ Γ → wf Δ B)
    (Ha' : wsort Δ a sN) (Hb' : wsort Δ b sN) (h1 : Real Δ Γ (.eq a b)) (h2 : Real Δ Γ (sub1 A a)) :
    Real Δ Γ (sub1 A b) := by
  obtain ⟨t1, s1, _, hs1, H1⟩ := h1
  obtain ⟨t2, s2, ht2, hs2, H2⟩ := h2
  have EW : wty (sub1 A a) = wty (sub1 A b) := (wty_subst A _).trans (wty_subst A _).symm
  have EC : cty (sub1 A a) = cty (sub1 A b) := (cty_subst A _).trans (cty_subst A _).symm
  let sa := fun i => tsub (ysub Zc) (s1 i)
  have hsa : ∀ i D, List.nthError Γ i = some D → Wt (sctx Δ (sub1 A b) Γ) (sa i) (cty D) :=
    fun i D hD => wt_ysub (A' := .eq a b) (hs1 i D hD) .Z
  have hs2' : ∀ i D, List.nthError Γ i = some D → Wt (sctx Δ (sub1 A b) Γ) (s2 i) (cty D) := by
    intro i D hD; rw [← sctx_cty Γ EC]; exact hs2 i D hD
  refine ⟨t2, mergeS Γ sa s2, EW ▸ ht2,
    fun i D hD => wt_mergeS _ hD (wf_nth HwΓ hD) (hsa i D hD) (hs2' i D hD), ?_⟩
  intro xs y ns hx hy hn hh
  obtain ⟨hha, hhb⟩ := merge_sem hx hn HwΓ (fun i C hC => inst_s (hsa i C hC) hx hy hn) hh
  have HE : Dsem (.eq a b) (tsub (prepend xs ns) t1) Zc ns :=
    H1 xs Zc ns hx .Z hn (Hyps_ext' hha (fun i => inst_ysub y xs ns Zc (s1 i)))
  obtain ⟨m, ham, hbm⟩ := (D_eq _ _ _ _ hn Ha' Hb').1 HE
  have HA := (D_sub1 A a _ y ns).1 (H2 xs y ns hx (EC ▸ hy) hn hhb)
  refine (D_sub1 A b _ y ns).2 ((Dsem_star A (.refl _) (.refl _) (Ns_star ns hbm)).2 ?_)
  exact (Dsem_star A (.refl _) (.refl _) (Ns_star ns ham)).1 HA

/-- Induction: the witness of `∀x A` is defined by the recursor, at the type
of the witnesses of `A`. Rocq: `Analysis.DialecticaO.R_ind`. -/
theorem R_ind {Δ : Nat → sort} (Γ : List Form) {A : Form} (h0 : Real Δ [] (sub1 A tz))
    (h1 : Real (scons sN Δ) [A] (fsubst sucSub A)) : Real Δ Γ (.all sN A) := by
  obtain ⟨t0, _, ht0, _, H0⟩ := h0
  obtain ⟨t1, s1, ht1, hs1, H1⟩ := h1
  have ht0' : Wt (hctx Δ []) t0 (wty A) := by
    have h' : Wt (hctx Δ []) t0 (wty (fsubst (inst1 tz) A)) := ht0
    rw [wty_subst] at h'; exact h'
  have ht1' : Wt (hctx (scons sN Δ) [A]) t1 (wty A) := by
    have h' : Wt (hctx (scons sN Δ) [A]) t1 (wty (fsubst sucSub A)) := ht1
    rw [wty_subst] at h'; exact h'
  let HΓ := hctx (scons sN Δ) Γ
  let C2 := prepend [wty A, TN] HΓ
  let base := tsub (fun j => var (Γ.length + j + 1)) t0
  let M := tsub (dsub (var 0) (var 1) (fun j => var (Γ.length + j + 3))) t1
  let stepF := lamAt (prepend [TN] HΓ) 0 (lamAt C2 0 M)
  let recT := app (TAr TN (TAr (wty A) (wty A))) (app (wty A) (app TN (Rc (wty A)) (var Γ.length)) base) stepF
  have hbase : Wt HΓ base (wty A) :=
    wt_tsub ht0' (fun j => wt_var' (hctx_plus (Δ := scons sN Δ) Γ (j + 1)))
  have hM : Wt C2 M (wty A) :=
    wt_tsub ht1' (fun
      | 0 => wt_var' rfl
      | 1 => wt_var' rfl
      | j + 2 => wt_var' (hctx_plus (Δ := scons sN Δ) Γ (j + 1)))
  have hstep : Wt HΓ stepF (TAr TN (TAr (wty A) (wty A))) :=
    wt_ext (Γ := rem 0 (prepend [TN] HΓ)) (fun _ => rfl)
      (wt_lam_at 0 (wt_ext (Γ := rem 0 C2) (fun | 0 => rfl | _ + 1 => rfl) (wt_lam_at 0 hM)))
  have hrec : Wt HΓ recT (wty A) :=
    .app _ _ _ _ (.app _ _ _ _ (.app _ _ _ _ (.R _) (wt_var' (hctx_n sN Γ))) hbase) hstep
  refine ⟨lamAt HΓ Γ.length recT, zeros Γ, ?_, fun _ _ hD => wt_zeros _ hD, ?_⟩
  · have := wt_lam_at Γ.length hrec
    have e : HΓ Γ.length = sty sN := hctx_n sN Γ
    rw [e] at this
    exact wt_ext (rem_hctx sN Γ) this
  intro xs y ns hx hy hn _
  have hlen := XT_length hx
  have hz : Typing [] (pi1 (sty sN) (cty A) y) TN := typing_pi1 hy
  let ρ' := prepend xs (prepend [pi1 (sty sN) (cty A) y] ns)
  have hρ' : ∀ i, Typing [] (ρ' i) (HΓ i) := hctx_typed hx (Ns_cons hz hn)
  have Ebase : tsub ρ' base = tsub ns t0 := by
    rw [tsub_comp]
    refine tsub_ext ?_ _
    intro j
    show prepend xs _ (Γ.length + j + 1) = ns j
    rw [← hlen]; exact prepend_ge xs _ (j + 1)
  let Fm := fun m => app (TAr TN (TAr (wty A) (wty A)))
    (app (wty A) (app TN (Rc (wty A)) (num m)) (tsub ρ' base)) (tsub ρ' stepF)
  have hbaseT : Typing [] (tsub ρ' base) (wty A) := wt_typing hbase hρ'
  have hstepT : Typing [] (tsub ρ' stepF) (TAr TN (TAr (wty A) (wty A))) := wt_typing hstep hρ'
  have hF : ∀ m, Typing [] (Fm m) (wty A) := fun m =>
    .app _ _ _ _ (.app _ _ _ _ (.app _ _ _ _ (.R _) (typing_num [] m)) hbaseT) hstepT
  have hclaim : ∀ m y', Typing [] y' (cty A) → Dsem A (Fm m) y' (prepend [num m] ns) := by
    intro m
    induction m with
    | zero =>
      intro y' hy'
      refine Dsem_red (star_one (.R0 _ _ _ _ _ _ _ rfl)) (.refl _) ?_
      rw [Ebase]
      have hy'' : Typing [] y' (cty (sub1 A tz)) := by
        show Typing [] y' (cty (fsubst _ A)); rw [cty_subst]; exact hy'
      have H := (D_sub1 A tz _ y' ns).1 (H0 [] y' ns .nil hy'' hn (fun i _ hD => by cases i <;> cases hD))
      have e : tsub (prepend [] ns) t0 = tsub ns t0 := tsub_ext (fun _ => rfl) t0
      rw [e] at H
      exact H
    | succ m ih =>
      intro y' hy'
      refine Dsem_red (star_one (.RS _ _ _ _ _ _ _ _ (isNum_num (m + 1)))) (.refl _) ?_
      refine Dsem_red (star_trans (star_app_l _ _ (star_lam_at _ 0 _ ρ' _ _)) (star_lam_at C2 0 M _ _ (Fm m)))
        (.refl _) ?_
      have EM : tsub (ins 0 (Fm m) (ins 0 (num m) ρ')) M = tsub (prepend [Fm m] (prepend [num m] ns)) t1 := by
        rw [tsub_comp]
        refine tsub_ext ?_ _
        intro k
        match k with
        | 0 => rfl
        | 1 => rfl
        | j + 2 =>
          show prepend xs _ (Γ.length + j + 1) = ns j
          rw [← hlen]; exact prepend_ge xs _ (j + 1)
      rw [EM]
      have HXT : XT [A] [Fm m] := .cons (hF m) .nil
      have hy'' : Typing [] y' (cty (fsubst sucSub A)) := by rw [cty_subst]; exact hy'
      have hn' : Ns (scons sN Δ) (prepend [num m] ns) := Ns_cons (typing_num [] m) hn
      have HH : Hyps [A] [Fm m] (fun i => tsub (prepend [y', Fm m] (prepend [num m] ns)) (s1 i))
          (prepend [num m] ns) :=
        Hyps_cons (ih _ (inst_s (hs1 0 A rfl) HXT hy'' hn')) (fun i _ hD => by cases i <;> cases hD)
      have H := (D_subst A sucSub _ y' _).1 (H1 [Fm m] y' (prepend [num m] ns) HXT hy'' hn' HH)
      exact (Dsem_ext (ns := fun j => tsub (prepend [num m] ns) (tr (sucSub j)))
        (ns' := prepend [num (m + 1)] ns) A _ y' (fun | 0 => rfl | _ + 1 => rfl)).1 H
  refine (D_all sN A _ y ns).2 ?_
  obtain ⟨k, hk⟩ := T_eval hz
  refine Dsem_red (star_lam_at _ Γ.length recT (prepend xs ns) _ _) (.refl _) ?_
  have e : tsub (ins Γ.length (pi1 (sty sN) (cty A) y) (prepend xs ns)) recT = tsub ρ' recT := by
    refine tsub_ext ?_ recT
    intro i
    show ins Γ.length _ _ i = prepend xs _ i
    rw [← hlen]; exact ins_prepend xs ns _ i
  rw [e]
  have hzL : Star (ρ' Γ.length) (num k) := by
    show Star (prepend xs _ Γ.length) _
    rw [← hlen]
    exact (prepend_ge xs (prepend [pi1 (sty sN) (cty A) y] ns) 0) ▸ hk
  exact (Dsem_star A (star_app_l _ _ (star_app_l _ _ (star_app_r _ _ hzL))) (.refl _) (Ns_star ns hk)).2
    (hclaim k _ (typing_pi2 hy))

/-- Induction on trees: the witness of `∀x^O A` is defined by the recursor
`R^O`. Its correctness is proved by induction on the ordinal `μ` of the tree,
which is smaller at every branch. Rocq: `Analysis.DialecticaO.R_indO`. -/
theorem R_indO {Δ : Nat → sort} (Γ : List Form) {A : Form} (h0 : Real Δ [] (sub1 A tzO))
    (h1 : Real (scons sF Δ) [.all sN (fsubst fapSub A)] (fsubst supSub A)) : Real Δ Γ (.all sO A) := by
  obtain ⟨t0, _, ht0, _, H0⟩ := h0
  obtain ⟨t1, s1, ht1, hs1, H1⟩ := h1
  have EWH : wty (.all sN (fsubst fapSub A)) = TAr TN (wty A) := by
    show TAr (sty sN) (wty (fsubst fapSub A)) = _; rw [wty_subst]
  have ht0' : Wt (hctx Δ []) t0 (wty A) := by
    have h' : Wt (hctx Δ []) t0 (wty (fsubst (inst1 tzO) A)) := ht0
    rw [wty_subst] at h'; exact h'
  have ht1' : Wt (hctx (scons sF Δ) [.all sN (fsubst fapSub A)]) t1 (wty A) := by
    have h' : Wt (hctx (scons sF Δ) [.all sN (fsubst fapSub A)]) t1 (wty (fsubst supSub A)) := ht1
    rw [wty_subst] at h'; exact h'
  let WA := wty A
  let HΓ := hctx (scons sO Δ) Γ
  let C2 := prepend [TAr TN WA, TAr TN TO] HΓ
  let base := tsub (fun j => var (Γ.length + j + 1)) t0
  let M := tsub (dsub (var 0) (var 1) (fun j => var (Γ.length + j + 3))) t1
  let stepF := lamAt (prepend [TAr TN TO] HΓ) 0 (lamAt C2 0 M)
  let recT := app (GO WA) (app WA (app TO (ROc WA) (var Γ.length)) base) stepF
  have hbase : Wt HΓ base WA :=
    wt_tsub ht0' (fun j => wt_var' (hctx_plus (Δ := scons sO Δ) Γ (j + 1)))
  have hM : Wt C2 M WA :=
    wt_tsub ht1' (fun
      | 0 => wt_var' EWH.symm
      | 1 => wt_var' rfl
      | j + 2 => wt_var' (hctx_plus (Δ := scons sO Δ) Γ (j + 1)))
  have hstep : Wt HΓ stepF (GO WA) :=
    wt_ext (Γ := rem 0 (prepend [TAr TN TO] HΓ)) (fun _ => rfl)
      (wt_lam_at 0 (wt_ext (Γ := rem 0 C2) (fun | 0 => rfl | _ + 1 => rfl) (wt_lam_at 0 hM)))
  have hrec : Wt HΓ recT WA :=
    .app _ _ _ _ (.app _ _ _ _ (.app _ _ _ _ (.RO _) (wt_var' (hctx_n sO Γ))) hbase) hstep
  refine ⟨lamAt HΓ Γ.length recT, zeros Γ, ?_, fun _ _ hD => wt_zeros _ hD, ?_⟩
  · have := wt_lam_at Γ.length hrec
    have e : HΓ Γ.length = sty sO := hctx_n sO Γ
    rw [e] at this
    exact wt_ext (rem_hctx sO Γ) this
  intro xs y ns hx hy hn _
  have hlen := XT_length hx
  have hz : Typing [] (pi1 (sty sO) (cty A) y) TO := typing_pi1 hy
  let ρ' := prepend xs (prepend [pi1 (sty sO) (cty A) y] ns)
  have hρ' : ∀ i, Typing [] (ρ' i) (HΓ i) := hctx_typed hx (Ns_cons hz hn)
  have Ebase : tsub ρ' base = tsub ns t0 := by
    rw [tsub_comp]
    refine tsub_ext ?_ _
    intro j
    show prepend xs _ (Γ.length + j + 1) = ns j
    rw [← hlen]; exact prepend_ge xs _ (j + 1)
  have hbaseT : Typing [] (tsub ρ' base) WA := wt_typing hbase hρ'
  have hstepT : Typing [] (tsub ρ' stepF) (GO WA) := wt_typing hstep hρ'
  let Fτ := fun τ => app (GO WA) (app WA (app TO (ROc WA) τ) (tsub ρ' base)) (tsub ρ' stepF)
  have EM : ∀ f G, tsub (ins 0 G (ins 0 f ρ')) M = tsub (prepend [G] (prepend [f] ns)) t1 := by
    intro f G
    rw [tsub_comp]
    refine tsub_ext ?_ _
    intro k
    match k with
    | 0 => rfl
    | 1 => rfl
    | j + 2 =>
      show prepend xs _ (Γ.length + j + 1) = ns j
      rw [← hlen]; exact prepend_ge xs _ (j + 1)
  have key : ∀ x : Ordinal.{0}, ∀ τ, Typing [] τ TO → μ τ ≤ x → ∀ y', Typing [] y' (cty A) →
      Dsem A (Fτ τ) y' (prepend [τ] ns) := by
    intro x
    induction x using Ordinal.lt_wf.induction with
    | _ x IH =>
      intro τ Hτ hx' y' Hy'
      rcases O_value Hτ with Hz0 | ⟨V, f, Hs, Hf⟩
      · -- the tree `0_O`
        have Hred : Star (Fτ τ) (tsub ρ' base) :=
          star_trans (star_app_l _ _ (star_app_l _ _ (star_app_r _ _ Hz0))) (star_one (.RO0 _ _ _ _ _ _))
        refine (Dsem_star A Hred (.refl _) (Ns_star ns Hz0)).2 ?_
        rw [Ebase]
        have hy'' : Typing [] y' (cty (sub1 A tzO)) := by
          show Typing [] y' (cty (fsubst _ A)); rw [cty_subst]; exact Hy'
        have H := (D_sub1 A tzO _ y' ns).1 (H0 [] y' ns .nil hy'' hn (fun i _ hD => by cases i <;> cases hD))
        have e : tsub (prepend [] ns) t0 = tsub ns t0 := tsub_ext (fun _ => rfl) t0
        rw [e] at H
        exact H
      · -- the tree `Sup f`
        have Hsup : Typing [] (app V Supc f) TO := star_typing Hs Hτ
        have EV : V = TAr TN TO := by
          obtain ⟨HS, _⟩ := typing_app Hsup
          cases HS; rfl
        subst EV
        let G := rfapp WA f (tsub ρ' base) (tsub ρ' stepF)
        have HG : Typing [] G (TAr TN WA) := typing_rfapp Hf hbaseT hstepT
        have Hred : Star (Fτ τ) (tsub (prepend [G] (prepend [f] ns)) t1) := by
          refine star_trans (star_app_l _ _ (star_app_l _ _ (star_app_r _ _ Hs))) ?_
          refine .step _ _ _ (.ROS _ _ _ _ _ _ _ _) ?_
          refine star_trans (star_app_l _ _ (star_lam_at _ 0 _ ρ' _ _)) ?_
          refine star_trans (star_lam_at C2 0 M _ _ G) ?_
          rw [EM]; exact .refl _
        refine (Dsem_star A Hred (.refl _) (Ns_star ns Hs)).2 ?_
        have HXT : XT [.all sN (fsubst fapSub A)] [G] := .cons (by rw [EWH]; exact HG) .nil
        have hy'' : Typing [] y' (cty (fsubst supSub A)) := by rw [cty_subst]; exact Hy'
        have hn' : Ns (scons sF Δ) (prepend [f] ns) := Ns_cons Hf hn
        have HH : Hyps [.all sN (fsubst fapSub A)] [G]
            (fun i => tsub (prepend [y', G] (prepend [f] ns)) (s1 i)) (prepend [f] ns) := by
          refine Hyps_cons ?_ (fun i _ hD => by cases i <;> cases hD)
          have Hc : Typing [] (tsub (prepend [y', G] (prepend [f] ns)) (s1 0))
              (cty (.all sN (fsubst fapSub A))) := inst_s (hs1 0 _ rfl) HXT hy'' hn'
          have Hc' : Typing [] (tsub (prepend [y', G] (prepend [f] ns)) (s1 0)) (TPr TN (cty A)) := by
            have h' : Typing [] _ (TPr (sty sN) (cty (fsubst fapSub A))) := Hc
            rw [cty_subst] at h'; exact h'
          refine (D_all sN _ G _ _).2 ?_
          rw [cty_subst A fapSub]
          refine (D_subst A fapSub _ _ _).2 ?_
          obtain ⟨m, Hm⟩ := T_eval (typing_pi1 Hc')
          have Hlt : μ (app TN f (num m)) < x :=
            Ordinal.lt_of_lt_of_le (μ_branch _ f m Hsup) (Ordinal.le_trans (μ_star Hs Hτ) hx')
          have IHm := IH _ Hlt (app TN f (num m)) (.app _ _ _ _ Hf (typing_num [] m)) (Ordinal.le_refl _)
            _ (typing_pi2 Hc')
          refine (Dsem_star A ?_ (.refl _) ?_).2 IHm
          · exact star_trans (star_app_r _ _ Hm) (star_one (.RF _ _ _ _ _ _ _ _ _ m (isNum_num m)))
          · intro j
            match j with
            | 0 => exact star_app_r _ _ Hm
            | _ + 1 => exact .refl _
        have H := (D_subst A supSub _ y' _).1 (H1 [G] y' (prepend [f] ns) HXT hy'' hn' HH)
        exact (Dsem_ext (ns := fun j => tsub (prepend [f] ns) (tr (supSub j)))
          (ns' := prepend [app (TAr TN TO) Supc f] ns) A _ y' (fun | 0 => rfl | _ + 1 => rfl)).1 H
  refine (D_all sO A _ y ns).2 ?_
  refine Dsem_red (star_lam_at _ Γ.length recT (prepend xs ns) _ _) (.refl _) ?_
  have e : tsub (ins Γ.length (pi1 (sty sO) (cty A) y) (prepend xs ns)) recT = tsub ρ' recT := by
    refine tsub_ext ?_ recT
    intro i
    show ins Γ.length _ _ i = prepend xs _ i
    rw [← hlen]; exact ins_prepend xs ns _ i
  rw [e]
  have hzL : ρ' Γ.length = pi1 (sty sO) (cty A) y := by
    show prepend xs _ Γ.length = _
    rw [← hlen]
    exact prepend_ge xs (prepend [pi1 (sty sO) (cty A) y] ns) 0
  have eF : tsub ρ' recT = Fτ (pi1 (sty sO) (cty A) y) := by
    show app _ (app _ (app _ _ (ρ' Γ.length)) _) _ = _
    rw [hzL]; rfl
  rw [eF]
  exact key _ _ hz (Ordinal.le_refl _) _ (typing_pi2 hy)

/-- Composition `λx. f (g x)`, as `S (K f) g`. Rocq: `Analysis.DialecticaO.comp`. -/
def comp (X Y Z : Ty) (f g : Term) : Term :=
  app (TAr X Y) (app (TAr X (TAr Y Z)) (Sc X Y Z) (Kt (TAr Y Z) X f)) g

/-- Rocq: `Analysis.DialecticaO.wt_comp`. -/
theorem wt_comp {Γ : Nat → Ty} {X Y Z : Ty} {f g : Term} (hf : Wt Γ f (TAr Y Z)) (hg : Wt Γ g (TAr X Y)) :
    Wt Γ (comp X Y Z f g) (TAr X Z) :=
  .app _ _ _ _ (.app _ _ _ _ (.S _ _ _) (wt_Kt _ hf)) hg

/-- Rocq: `Analysis.DialecticaO.star_comp`. -/
theorem star_comp (X Y Z : Ty) (f g : Term) (W : Ty) (x : Term) :
    Star (app W (comp X Y Z f g) x) (app Y f (app X g x)) :=
  .step _ _ _ (.S _ _ _ _ _ _ _ _ _) (.step _ _ _ (.l _ _ _ _ (.K _ _ _ _ _ _)) (.refl _))

/-- Rocq: `Analysis.DialecticaO.tsub_comp_t`. -/
theorem tsub_comp_t (ρ : Nat → Term) (X Y Z : Ty) (f g : Term) :
    tsub ρ (comp X Y Z f g) = comp X Y Z (tsub ρ f) (tsub ρ g) := rfl

/-- Choice in all types: `∀x^σ ∃y^τ A(x,y) → ∃f ∀x A(x, f x)` is realized by
`Φ ↦ (π₁ ∘ Φ, π₂ ∘ Φ)`, with the counterexample passed back unchanged.
Rocq: `Analysis.DialecticaO.R_ac`. -/
theorem R_ac {Δ : Nat → sort} (Γ : List Form) {σ τ : sort} {A : Form} (HwA : wf (scons τ (scons σ Δ)) A) :
    Real Δ Γ (.imp (.all σ (.ex τ A)) (.ex (TAr σ τ) (.all σ (fsubst (acSub σ) A)))) := by
  let P := Form.all σ (.ex τ A)
  let A' := fsubst (acSub σ) A
  let Q := Form.ex (TAr σ τ) (.all σ A')
  have EW' : wty A' = wty A := wty_subst A _
  have EC' : cty A' = cty A := cty_subst A _
  let WA := wty A
  let CA := cty A
  have EWQ : wty Q = TPr (TAr σ τ) (TAr σ WA) := by
    show TPr (sty (TAr σ τ)) (TAr (sty σ) (wty A')) = _; rw [EW']
  have ECPQ : cty P = cty Q := by
    show TPr (sty σ) (cty A) = TPr (sty σ) (cty A'); rw [EC']
  let ctx := prepend [wty P] (hctx Δ Γ)
  let body := tpair (TAr σ τ) (TAr σ WA)
    (comp σ (TPr τ WA) τ (P1c τ WA) (var 0)) (comp σ (TPr τ WA) WA (P2c τ WA) (var 0))
  let f := lamAt ctx 0 body
  let g := Kt (TAr (cty Q) (cty Q)) (wty P) (It (cty Q))
  have Hbody : Wt ctx body (wty Q) := by
    rw [EWQ]
    exact wt_tpair (wt_comp (.P1 _ _) (wt_var' rfl)) (wt_comp (.P2 _ _) (wt_var' rfl))
  have Hf : Wt (hctx Δ Γ) f (TAr (wty P) (wty Q)) :=
    wt_ext (Γ := rem 0 ctx) (fun _ => rfl) (wt_lam_at 0 Hbody)
  have Hg : Wt (hctx Δ Γ) g (TAr (wty P) (TAr (cty Q) (cty P))) := by
    rw [ECPQ]; exact wt_Kt _ (wt_It _ _)
  refine ⟨tpair (TAr (wty P) (wty Q)) (TAr (wty P) (TAr (cty Q) (cty P))) f g, zeros Γ, wt_tpair Hf Hg,
    fun _ _ hD => wt_zeros _ hD, ?_⟩
  intro xs y ns hx hy hn _
  let ti := tsub (prepend xs ns) (tpair (TAr (wty P) (wty Q)) (TAr (wty P) (TAr (cty Q) (cty P))) f g)
  have Hti : Typing [] ti (wty (.imp P Q)) := inst_t (wt_tpair Hf Hg) hx hn
  refine (D_imp P Q ⟨⟨HwA, wf_ac HwA⟩, Hti, hy, hn⟩).2 fun HP => ?_
  let a := pi1 (wty P) (cty Q) y
  let v := pi2 (wty P) (cty Q) y
  have Eg : Star (app (cty Q) (app (wty P) (pi2 (TAr (wty P) (wty Q)) (TAr (wty P) (TAr (cty Q) (cty P))) ti) a) v)
      v :=
    star_trans (star_app_l _ _ (star_app_l _ _ (star_pi2 _ _ _ _ _ _)))
      (.step _ _ _ (.l _ _ _ _ (.K _ _ _ _ _ _)) (star_It _ _ _))
  have HP' := Dsem_fwd (.refl _) Eg HP
  have Ef : Star (app (wty P) (pi1 (TAr (wty P) (wty Q)) (TAr (wty P) (TAr (cty Q) (cty P))) ti) a)
      (tsub (ins 0 a (prepend xs ns)) body) :=
    star_trans (star_app_l _ _ (star_pi1 _ _ _ _ _ _)) (star_lam_at ctx 0 body (prepend xs ns) _ a)
  refine Dsem_red Ef (.refl _) ?_
  let F1 := comp σ (TPr τ WA) τ (P1c τ WA) a
  let F2 := comp σ (TPr τ WA) WA (P2c τ WA) a
  have Eb : tsub (ins 0 a (prepend xs ns)) body = tpair (TAr σ τ) (TAr σ WA) F1 F2 := rfl
  rw [Eb]
  refine (D_ex (TAr σ τ) (.all σ A') _ v ns).2 ?_
  refine (Dsem_star _ (star_pi2 _ _ _ _ _ _) (.refl _) (Ns_star ns (star_pi1 _ _ _ _ _ _))).2 ?_
  refine (D_all σ A' F2 v _).2 ?_
  rw [EC']
  refine (D_subst A (acSub σ) _ _ _).2 ?_
  have HP2 := (D_ex τ A _ _ _).1 ((D_all σ (.ex τ A) a v ns).1 HP')
  refine (Dsem_star A (star_comp _ _ _ _ _ _ _) (.refl _) ?_).2 HP2
  intro j
  match j with
  | 0 => exact star_comp _ _ _ _ _ _ _
  | 1 => exact .refl _
  | _ + 2 => exact .refl _

/-! ## Soundness and consistency -/

theorem wf_cons {Δ : Nat → sort} {Γ : List Form} {A : Form} (hA : wf Δ A) (HΓ : ∀ B, B ∈ Γ → wf Δ B) :
    ∀ B, B ∈ A :: Γ → wf Δ B
  | _, .head _ => hA
  | B, .tail _ hB => HΓ B hB

/-- Rocq: `Analysis.DialecticaO.HAO_sound`. -/
theorem HAO_sound {Δ : Nat → sort} {Γ : List Form} {A : Form} (H : HAO Δ Γ A) :
    (∀ B, B ∈ Γ → wf Δ B) → Real Δ Γ A := by
  induction H with
  | hyp _ _ _ hA => exact fun _ => R_hyp hA
  | botE _ _ _ _ _ ih => exact fun HΓ => R_botE (ih HΓ)
  | andI _ _ _ _ h1 h2 ih1 ih2 =>
    exact fun HΓ => R_andI HΓ ⟨prov_wf h1 HΓ, prov_wf h2 HΓ⟩ (ih1 HΓ) (ih2 HΓ)
  | andE1 _ _ _ _ h ih => exact fun HΓ => R_andE1 (prov_wf h HΓ) (ih HΓ)
  | andE2 _ _ _ _ h ih => exact fun HΓ => R_andE2 (prov_wf h HΓ) (ih HΓ)
  | orI1 _ _ _ _ hB h ih => exact fun HΓ => R_orI1 ⟨prov_wf h HΓ, hB⟩ (ih HΓ)
  | orI2 _ _ _ _ hA h ih => exact fun HΓ => R_orI2 ⟨hA, prov_wf h HΓ⟩ (ih HΓ)
  | orE _ _ _ _ _ h0 _ _ ih0 ih1 ih2 =>
    exact fun HΓ =>
      have Hw := prov_wf h0 HΓ
      R_orE HΓ Hw (ih0 HΓ) (ih1 (wf_cons Hw.1 HΓ)) (ih2 (wf_cons Hw.2 HΓ))
  | impI _ _ _ _ hA h ih =>
    exact fun HΓ => R_impI ⟨hA, prov_wf h (wf_cons hA HΓ)⟩ (ih (wf_cons hA HΓ))
  | impE _ _ _ _ h1 _ ih1 ih2 => exact fun HΓ => R_impE HΓ (prov_wf h1 HΓ) (ih1 HΓ) (ih2 HΓ)
  | allI _ _ s _ _ ih => exact fun HΓ => R_allI (ih (Forall_wf_shift s HΓ))
  | allE _ _ _ _ _ ht _ ih => exact fun HΓ => R_allE ht (ih HΓ)
  | exI _ _ _ _ _ ht _ _ ih => exact fun HΓ => R_exI ht (ih HΓ)
  | exE _ _ s _ _ h0 _ ih0 ih1 =>
    intro HΓ
    have Hw : wf _ (.ex s _) := prov_wf h0 HΓ
    exact R_exE HΓ (ih0 HΓ) (ih1 (wf_cons Hw (Forall_wf_shift s HΓ)))
  | conv _ Γ _ _ hs ht h => exact fun _ => R_conv Γ hs ht h
  | oconv _ Γ _ _ hs ht h => exact fun _ => R_oconv Γ hs ht h
  | leib _ _ _ _ _ _ h1 _ ih1 ih2 =>
    exact fun HΓ =>
      have Hw := prov_wf h1 HΓ
      R_leib HΓ Hw.1 Hw.2 (ih1 HΓ) (ih2 HΓ)
  | succNe _ Γ _ ht => exact fun _ => R_succ_ne Γ ht
  | succInj _ _ _ _ h ih =>
    intro HΓ
    obtain ⟨Hs, Ht⟩ := prov_wf h HΓ
    cases Hs with
    | app _ _ _ _ _ Hs =>
      cases Ht with
      | app _ _ _ _ _ Ht => exact R_succ_inj Hs Ht (ih HΓ)
  | ind _ Γ _ hA _ _ ih0 ih1 =>
    exact fun _ => R_ind Γ (ih0 fun _ h => nomatch h) (ih1 (wf_cons hA fun _ h => nomatch h))
  | indO _ Γ _ hA _ _ ih0 ih1 =>
    exact fun _ => R_indO Γ (ih0 fun _ h => nomatch h) (ih1 (wf_cons (wf_fap hA) fun _ h => nomatch h))
  | ac _ Γ _ _ _ hA => exact fun _ => R_ac Γ hA

/-- The theory is consistent. Rocq: `Analysis.DialecticaO.HAO_consistent`. -/
theorem HAO_consistent (Δ : Nat → sort) : ¬ HAO Δ [] .bot := fun H =>
  let ⟨t, _, _, _, HR⟩ := HAO_sound H (fun _ h => nomatch h)
  D_bot (tsub (prepend [] (fun j => zero (sty (Δ j)))) t) Zc (fun j => zero (sty (Δ j)))
    (HR [] Zc _ .nil .Z (fun j => typing_zero _) (fun i _ hB => by cases i <;> cases hB))

end ConstructiveOrdinals.DialecticaO
