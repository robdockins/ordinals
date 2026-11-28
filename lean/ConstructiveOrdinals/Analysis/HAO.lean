import ConstructiveOrdinals.Analysis.SystemTOTerms

/-!
# Heyting arithmetic in all finite types with tree ordinals

Port of `Ordinal/Analysis/HAO.v`.

The theory of Howard's "A system of abstract constructive ordinals" (JSL 37,
1972), in the language of finite types: Heyting arithmetic over the types of
T_O (`SystemTO`), whose terms are the terms of T_O with free variables. In
particular the theory has the tree ordinals (type `O`), `0_O`, `Sup`, and the
recursors `R` on `N` and `R^O` on `O` as terms; formulas observe trees through
terms of type `N` computed from them.

- Atoms are equations between terms of type `N`.
- Conversion (`Prov.conv`): `s = t` when `s` reduces to `t`; `Prov.oconv`
  gives the recursion equations at symbolic arguments.
- Leibniz's rule for equations, and the successor axioms.
- Induction on `N`, and induction on trees (`Prov.indO`).
- Choice in all types (`Prov.ac`).

There is no equality at higher types and no extensionality; this is the
intensional theory interpreted by Dialectica in T_O (`DialecticaO`).

Variables are de Bruijn indices; a context `Δ` gives their types.

Lean notes: Rocq's `Forall P Γ` is written `∀ B, B ∈ Γ → P B`, and the
equivalences of `wsort_ren` and `wf_ren` are used through `.1`/`.2` rather than
rewriting, which would use `propext`.
-/

namespace ConstructiveOrdinals.HAO

open SystemTO Ty Term

/-! ## Syntax -/

/-- Rocq: `Analysis.HAO.sort`. -/
abbrev sort : Type := Ty
/-- Rocq: `Analysis.HAO.sN`. -/
abbrev sN : sort := TN
/-- Rocq: `Analysis.HAO.sO`. -/
abbrev sO : sort := TO
/-- Rocq: `Analysis.HAO.sF`. -/
abbrev sF : sort := TAr TN TO

/-- Rocq: `Analysis.HAO.tm`. -/
abbrev tm : Type := Term
/-- Rocq: `Analysis.HAO.tv`. -/
abbrev tv (i : Nat) : tm := var i
/-- Rocq: `Analysis.HAO.tz`. -/
abbrev tz : tm := Zc
/-- Rocq: `Analysis.HAO.ts`. -/
abbrev ts (t : tm) : tm := app TN Suc t
/-- Rocq: `Analysis.HAO.tzO`. -/
abbrev tzO : tm := ZOc
/-- Rocq: `Analysis.HAO.tsup`. -/
abbrev tsup (f : tm) : tm := app (TAr TN TO) Supc f
/-- Rocq: `Analysis.HAO.tfap`. -/
abbrev tfap (f n : tm) : tm := app TN f n

/-- Rocq: `Analysis.HAO.form`. -/
inductive Form : Type where
  | eq : tm → tm → Form
  | bot : Form
  | conj : Form → Form → Form
  | disj : Form → Form → Form
  | imp : Form → Form → Form
  | all : sort → Form → Form
  | ex : sort → Form → Form

open Form

/-- Rocq: `Analysis.HAO.Neg`. -/
def Form.neg (A : Form) : Form := imp A bot

/-! ## Typing -/

/-- Rocq: `Analysis.HAO.scons`. -/
def scons (s : sort) (Δ : Nat → sort) : Nat → sort
  | 0 => s
  | i + 1 => Δ i

/-- Rocq: `Analysis.HAO.wsort`. -/
abbrev wsort (Δ : Nat → sort) (t : tm) (s : sort) : Prop := Wt Δ t s

/-- Rocq: `Analysis.HAO.ws_v'`. -/
theorem ws_v' {Δ : Nat → sort} {i : Nat} {s : sort} (h : Δ i = s) : wsort Δ (tv i) s := wt_var' h

/-- Rocq: `Analysis.HAO.wf`. -/
def wf (Δ : Nat → sort) : Form → Prop
  | eq s t => wsort Δ s sN ∧ wsort Δ t sN
  | bot => True
  | conj A B => wf Δ A ∧ wf Δ B
  | disj A B => wf Δ A ∧ wf Δ B
  | imp A B => wf Δ A ∧ wf Δ B
  | all s A => wf (scons s Δ) A
  | ex s A => wf (scons s Δ) A

/-! ## Substitution -/

/-- Rocq: `Analysis.HAO.tsubst`. -/
abbrev tsubst : (Nat → tm) → tm → tm := tsub

/-- Rocq: `Analysis.HAO.shift_sub`. -/
def shiftSub : Nat → tm := fun i => tv (i + 1)

/-- Rocq: `Analysis.HAO.up`. -/
def up (σ : Nat → tm) : Nat → tm
  | 0 => tv 0
  | i + 1 => tsubst shiftSub (σ i)

/-- Rocq: `Analysis.HAO.fsubst`. -/
def fsubst : (Nat → tm) → Form → Form
  | σ, eq s t => eq (tsubst σ s) (tsubst σ t)
  | _, bot => bot
  | σ, conj A B => conj (fsubst σ A) (fsubst σ B)
  | σ, disj A B => disj (fsubst σ A) (fsubst σ B)
  | σ, imp A B => imp (fsubst σ A) (fsubst σ B)
  | σ, all s A => all s (fsubst (up σ) A)
  | σ, ex s A => ex s (fsubst (up σ) A)

/-- Rocq: `Analysis.HAO.fshift`. -/
def fshift (A : Form) : Form := fsubst shiftSub A

/-- Rocq: `Analysis.HAO.inst1`. -/
def inst1 (t : tm) : Nat → tm
  | 0 => t
  | i + 1 => tv i

/-- Rocq: `Analysis.HAO.sub1`. -/
def sub1 (A : Form) (t : tm) : Form := fsubst (inst1 t) A

/-- Rocq: `Analysis.HAO.suc_sub`. -/
def sucSub : Nat → tm
  | 0 => ts (tv 0)
  | i + 1 => tv (i + 1)

/-- For tree induction: variable `0` becomes `Sup (tv 0)` under a new sequence
variable. Rocq: `Analysis.HAO.sup_sub`. -/
def supSub : Nat → tm
  | 0 => tsup (tv 0)
  | i + 1 => tv (i + 1)

/-- Variable `0` becomes `(tv 1) (tv 0)` under a new number variable inside a
new sequence variable. Rocq: `Analysis.HAO.fap_sub`. -/
def fapSub : Nat → tm
  | 0 => tfap (tv 1) (tv 0)
  | i + 1 => tv (i + 2)

/-- For choice: under `∃f ∀x`, the variable `y` becomes `f x`.
Rocq: `Analysis.HAO.ac_sub`. -/
def acSub (σ : sort) : Nat → tm
  | 0 => app σ (tv 1) (tv 0)
  | 1 => tv 0
  | i + 2 => tv (i + 2)

/-- Rocq: `Analysis.HAO.tsubst_ext`. -/
theorem tsubst_ext {σ τ : Nat → tm} (t : tm) (h : ∀ i, σ i = τ i) : tsubst σ t = tsubst τ t :=
  tsub_ext h t

/-- Rocq: `Analysis.HAO.up_ext`. -/
theorem up_ext {σ τ : Nat → tm} (h : ∀ i, σ i = τ i) : ∀ i, up σ i = up τ i
  | 0 => rfl
  | i + 1 => congrArg (tsubst shiftSub) (h i)

/-- Rocq: `Analysis.HAO.fsubst_ext`. -/
theorem fsubst_ext : ∀ (A : Form) {σ τ : Nat → tm}, (∀ i, σ i = τ i) → fsubst σ A = fsubst τ A
  | eq s t, _, _, h => congrArg₂ eq (tsubst_ext s h) (tsubst_ext t h)
  | bot, _, _, _ => rfl
  | conj A B, _, _, h => congrArg₂ conj (fsubst_ext A h) (fsubst_ext B h)
  | disj A B, _, _, h => congrArg₂ disj (fsubst_ext A h) (fsubst_ext B h)
  | imp A B, _, _, h => congrArg₂ imp (fsubst_ext A h) (fsubst_ext B h)
  | all s A, _, _, h => congrArg (all s) (fsubst_ext A (up_ext h))
  | ex s A, _, _, h => congrArg (ex s) (fsubst_ext A (up_ext h))

/-- Rocq: `Analysis.HAO.tsubst_comp`. -/
theorem tsubst_comp (σ τ : Nat → tm) (t : tm) :
    tsubst σ (tsubst τ t) = tsubst (fun i => tsubst σ (τ i)) t :=
  tsub_comp σ τ t

/-- Rocq: `Analysis.HAO.tsubst_id`. -/
theorem tsubst_id (t : tm) : tsubst tv t = t := tsub_id t

/-- Rocq: `Analysis.HAO.up_comp`. -/
theorem up_comp (σ τ : Nat → tm) : ∀ i, tsubst (up σ) (up τ i) = up (fun j => tsubst σ (τ j)) i
  | 0 => rfl
  | i + 1 => by
    show tsubst (up σ) (tsubst shiftSub (τ i)) = tsubst shiftSub (tsubst σ (τ i))
    rw [tsubst_comp, tsubst_comp]
    exact tsub_ext (fun _ => rfl) _

/-- Rocq: `Analysis.HAO.fsubst_comp`. -/
theorem fsubst_comp : ∀ (A : Form) (σ τ : Nat → tm),
    fsubst σ (fsubst τ A) = fsubst (fun i => tsubst σ (τ i)) A
  | eq s t, σ, τ => congrArg₂ eq (tsubst_comp σ τ s) (tsubst_comp σ τ t)
  | bot, _, _ => rfl
  | conj A B, σ, τ => congrArg₂ conj (fsubst_comp A σ τ) (fsubst_comp B σ τ)
  | disj A B, σ, τ => congrArg₂ disj (fsubst_comp A σ τ) (fsubst_comp B σ τ)
  | imp A B, σ, τ => congrArg₂ imp (fsubst_comp A σ τ) (fsubst_comp B σ τ)
  | all s A, σ, τ => congrArg (all s) ((fsubst_comp A _ _).trans (fsubst_ext A (up_comp σ τ)))
  | ex s A, σ, τ => congrArg (ex s) ((fsubst_comp A _ _).trans (fsubst_ext A (up_comp σ τ)))

theorem up_id {σ : Nat → tm} (h : ∀ i, σ i = tv i) : ∀ i, up σ i = tv i
  | 0 => rfl
  | i + 1 => by show tsubst shiftSub (σ i) = _; rw [h i]; rfl

/-- Rocq: `Analysis.HAO.fsubst_id`. -/
theorem fsubst_id : ∀ (A : Form) {σ : Nat → tm}, (∀ i, σ i = tv i) → fsubst σ A = A
  | eq s t, σ, h => congrArg₂ eq ((tsubst_ext s h).trans (tsubst_id s)) ((tsubst_ext t h).trans (tsubst_id t))
  | bot, _, _ => rfl
  | conj A B, _, h => congrArg₂ conj (fsubst_id A h) (fsubst_id B h)
  | disj A B, _, h => congrArg₂ disj (fsubst_id A h) (fsubst_id B h)
  | imp A B, _, h => congrArg₂ imp (fsubst_id A h) (fsubst_id B h)
  | all s A, _, h => congrArg (all s) (fsubst_id A (up_id h))
  | ex s A, _, h => congrArg (ex s) (fsubst_id A (up_id h))

/-- Substitutions that respect types. Rocq: `Analysis.HAO.ssub`. -/
def ssub (Δ Δ' : Nat → sort) (σ : Nat → tm) : Prop := ∀ i, wsort Δ' (σ i) (Δ i)

/-- Rocq: `Analysis.HAO.wsort_subst`. -/
theorem wsort_subst {Δ Δ' : Nat → sort} {σ : Nat → tm} {t : tm} {s : sort} (hσ : ssub Δ Δ' σ)
    (h : wsort Δ t s) : wsort Δ' (tsubst σ t) s :=
  wt_tsub h hσ

/-- Rocq: `Analysis.HAO.ssub_up`. -/
theorem ssub_up {Δ Δ' : Nat → sort} {σ : Nat → tm} (s : sort) (hσ : ssub Δ Δ' σ) :
    ssub (scons s Δ) (scons s Δ') (up σ)
  | 0 => ws_v' rfl
  | i + 1 => wsort_subst (Δ := Δ') (fun _ => ws_v' rfl) (hσ i)

/-- Rocq: `Analysis.HAO.wf_subst`. -/
theorem wf_subst : ∀ (A : Form) {Δ Δ' : Nat → sort} {σ : Nat → tm}, ssub Δ Δ' σ → wf Δ A → wf Δ' (fsubst σ A)
  | eq _ _, _, _, _, hσ, ⟨h1, h2⟩ => ⟨wsort_subst hσ h1, wsort_subst hσ h2⟩
  | bot, _, _, _, _, h => h
  | conj A B, _, _, _, hσ, ⟨h1, h2⟩ => ⟨wf_subst A hσ h1, wf_subst B hσ h2⟩
  | disj A B, _, _, _, hσ, ⟨h1, h2⟩ => ⟨wf_subst A hσ h1, wf_subst B hσ h2⟩
  | imp A B, _, _, _, hσ, ⟨h1, h2⟩ => ⟨wf_subst A hσ h1, wf_subst B hσ h2⟩
  | all s A, _, _, _, hσ, h => wf_subst A (ssub_up s hσ) h
  | ex s A, _, _, _, hσ, h => wf_subst A (ssub_up s hσ) h

/-- Rocq: `Analysis.HAO.ssub_shift`. -/
theorem ssub_shift (Δ : Nat → sort) (s : sort) : ssub Δ (scons s Δ) shiftSub := fun _ => ws_v' rfl

/-- Rocq: `Analysis.HAO.ssub_inst1`. -/
theorem ssub_inst1 {Δ : Nat → sort} {s : sort} {t : tm} (h : wsort Δ t s) : ssub (scons s Δ) Δ (inst1 t)
  | 0 => h
  | _ + 1 => ws_v' rfl

/-- Rocq: `Analysis.HAO.wf_shift`. -/
theorem wf_shift {Δ : Nat → sort} (s : sort) {A : Form} (h : wf Δ A) : wf (scons s Δ) (fshift A) :=
  wf_subst A (ssub_shift Δ s) h

/-- Rocq: `Analysis.HAO.wf_sub1`. -/
theorem wf_sub1 {Δ : Nat → sort} {s : sort} {A : Form} {t : tm} (ht : wsort Δ t s) (h : wf (scons s Δ) A) :
    wf Δ (sub1 A t) :=
  wf_subst A (ssub_inst1 ht) h

/-! ## Natural deduction

`Prov Δ Γ A`: `A` is provable from the hypotheses `Γ`, whose free variables
have the types `Δ`. -/

/-- Rocq: `Analysis.HAO.prov`. -/
inductive Prov : (Nat → sort) → List Form → Form → Prop where
  | hyp (Δ : Nat → sort) (Γ : List Form) (A : Form) : A ∈ Γ → Prov Δ Γ A
  | botE (Δ : Nat → sort) (Γ : List Form) (A : Form) : wf Δ A → Prov Δ Γ bot → Prov Δ Γ A
  | andI (Δ : Nat → sort) (Γ : List Form) (A B : Form) : Prov Δ Γ A → Prov Δ Γ B → Prov Δ Γ (conj A B)
  | andE1 (Δ : Nat → sort) (Γ : List Form) (A B : Form) : Prov Δ Γ (conj A B) → Prov Δ Γ A
  | andE2 (Δ : Nat → sort) (Γ : List Form) (A B : Form) : Prov Δ Γ (conj A B) → Prov Δ Γ B
  | orI1 (Δ : Nat → sort) (Γ : List Form) (A B : Form) : wf Δ B → Prov Δ Γ A → Prov Δ Γ (disj A B)
  | orI2 (Δ : Nat → sort) (Γ : List Form) (A B : Form) : wf Δ A → Prov Δ Γ B → Prov Δ Γ (disj A B)
  | orE (Δ : Nat → sort) (Γ : List Form) (A B C : Form) : Prov Δ Γ (disj A B) → Prov Δ (A :: Γ) C →
      Prov Δ (B :: Γ) C → Prov Δ Γ C
  | impI (Δ : Nat → sort) (Γ : List Form) (A B : Form) : wf Δ A → Prov Δ (A :: Γ) B → Prov Δ Γ (imp A B)
  | impE (Δ : Nat → sort) (Γ : List Form) (A B : Form) : Prov Δ Γ (imp A B) → Prov Δ Γ A → Prov Δ Γ B
  | allI (Δ : Nat → sort) (Γ : List Form) (s : sort) (A : Form) :
      Prov (scons s Δ) (Γ.map fshift) A → Prov Δ Γ (all s A)
  | allE (Δ : Nat → sort) (Γ : List Form) (s : sort) (A : Form) (t : tm) :
      wsort Δ t s → Prov Δ Γ (all s A) → Prov Δ Γ (sub1 A t)
  | exI (Δ : Nat → sort) (Γ : List Form) (s : sort) (A : Form) (t : tm) :
      wsort Δ t s → wf (scons s Δ) A → Prov Δ Γ (sub1 A t) → Prov Δ Γ (ex s A)
  | exE (Δ : Nat → sort) (Γ : List Form) (s : sort) (A B : Form) :
      Prov Δ Γ (ex s A) → Prov (scons s Δ) (A :: Γ.map fshift) (fshift B) → Prov Δ Γ B
  | conv (Δ : Nat → sort) (Γ : List Form) (s t : tm) :
      wsort Δ s sN → wsort Δ t sN → Star s t → Prov Δ Γ (eq s t)
  | oconv (Δ : Nat → sort) (Γ : List Form) (s t : tm) :
      wsort Δ s sN → wsort Δ t sN → OStar s t → Prov Δ Γ (eq s t)
  | leib (Δ : Nat → sort) (Γ : List Form) (A : Form) (s t : tm) :
      wf (scons sN Δ) A → Prov Δ Γ (eq s t) → Prov Δ Γ (sub1 A s) → Prov Δ Γ (sub1 A t)
  | succNe (Δ : Nat → sort) (Γ : List Form) (t : tm) : wsort Δ t sN → Prov Δ Γ (eq (ts t) tz).neg
  | succInj (Δ : Nat → sort) (Γ : List Form) (s t : tm) : Prov Δ Γ (eq (ts s) (ts t)) → Prov Δ Γ (eq s t)
  | ind (Δ : Nat → sort) (Γ : List Form) (A : Form) : wf (scons sN Δ) A →
      Prov Δ [] (sub1 A tz) → Prov (scons sN Δ) [A] (fsubst sucSub A) → Prov Δ Γ (all sN A)
  | indO (Δ : Nat → sort) (Γ : List Form) (A : Form) : wf (scons sO Δ) A → Prov Δ [] (sub1 A tzO) →
      Prov (scons sF Δ) [all sN (fsubst fapSub A)] (fsubst supSub A) → Prov Δ Γ (all sO A)
  | ac (Δ : Nat → sort) (Γ : List Form) (σ τ : sort) (A : Form) : wf (scons τ (scons σ Δ)) A →
      Prov Δ Γ (imp (all σ (ex τ A)) (ex (TAr σ τ) (all σ (fsubst (acSub σ) A))))

/-- The theory HAO. -/
abbrev HAO := Prov

/-- Reflexivity, from conversion. Rocq: `Analysis.HAO.p_refl`. -/
theorem p_refl {Δ : Nat → sort} (Γ : List Form) {t : tm} (h : wsort Δ t sN) : Prov Δ Γ (eq t t) :=
  .conv _ _ _ _ h h (.refl _)

theorem mem_map_of_mem {α β : Type} (f : α → β) {a : α} : ∀ {l : List α}, a ∈ l → f a ∈ l.map f
  | _ :: _, .head _ => .head _
  | _ :: _, .tail _ h => .tail _ (mem_map_of_mem f h)

theorem exists_of_mem_map {α β : Type} {f : α → β} {b : β} :
    ∀ {l : List α}, b ∈ l.map f → ∃ a, a ∈ l ∧ f a = b
  | _ :: _, .head _ => ⟨_, .head _, rfl⟩
  | _ :: _, .tail _ h => let ⟨a, ha, e⟩ := exists_of_mem_map h; ⟨a, .tail _ ha, e⟩

theorem incl_map {α β : Type} (f : α → β) {l l' : List α} (h : ∀ a, a ∈ l → a ∈ l') :
    ∀ b, b ∈ l.map f → b ∈ l'.map f := fun _ hb =>
  let ⟨_, ha, e⟩ := exists_of_mem_map hb
  e ▸ mem_map_of_mem f (h _ ha)

theorem incl_cons' {α : Type} {a : α} {l l' : List α} (h : ∀ b, b ∈ l → b ∈ l') :
    ∀ b, b ∈ a :: l → b ∈ a :: l'
  | _, .head _ => .head _
  | _, .tail _ hb => .tail _ (h _ hb)

/-- Rocq: `Analysis.HAO.prov_weaken`. -/
theorem prov_weaken {Δ : Nat → sort} {Γ : List Form} {A : Form} (h : Prov Δ Γ A) :
    ∀ Γ' : List Form, (∀ B, B ∈ Γ → B ∈ Γ') → Prov Δ Γ' A := by
  induction h with
  | hyp _ _ _ hA => exact fun Γ' hi => .hyp _ _ _ (hi _ hA)
  | botE _ _ _ hA _ ih => exact fun Γ' hi => .botE _ _ _ hA (ih Γ' hi)
  | andI _ _ _ _ _ _ ih1 ih2 => exact fun Γ' hi => .andI _ _ _ _ (ih1 Γ' hi) (ih2 Γ' hi)
  | andE1 _ _ _ B _ ih => exact fun Γ' hi => .andE1 _ _ _ B (ih Γ' hi)
  | andE2 _ _ A _ _ ih => exact fun Γ' hi => .andE2 _ _ A _ (ih Γ' hi)
  | orI1 _ _ _ _ hB _ ih => exact fun Γ' hi => .orI1 _ _ _ _ hB (ih Γ' hi)
  | orI2 _ _ _ _ hA _ ih => exact fun Γ' hi => .orI2 _ _ _ _ hA (ih Γ' hi)
  | orE _ _ A B _ _ _ _ ih1 ih2 ih3 =>
    exact fun Γ' hi => .orE _ _ A B _ (ih1 Γ' hi) (ih2 _ (incl_cons' hi)) (ih3 _ (incl_cons' hi))
  | impI _ _ _ _ hA _ ih => exact fun Γ' hi => .impI _ _ _ _ hA (ih _ (incl_cons' hi))
  | impE _ _ A _ _ _ ih1 ih2 => exact fun Γ' hi => .impE _ _ A _ (ih1 Γ' hi) (ih2 Γ' hi)
  | allI _ _ _ _ _ ih => exact fun Γ' hi => .allI _ _ _ _ (ih _ (incl_map fshift hi))
  | allE _ _ _ _ _ ht _ ih => exact fun Γ' hi => .allE _ _ _ _ _ ht (ih Γ' hi)
  | exI _ _ _ _ _ ht hA _ ih => exact fun Γ' hi => .exI _ _ _ _ _ ht hA (ih Γ' hi)
  | exE _ _ s A _ _ _ ih1 ih2 =>
    exact fun Γ' hi => .exE _ _ s A _ (ih1 Γ' hi) (ih2 _ (incl_cons' (incl_map fshift hi)))
  | conv _ _ _ _ hs ht h => exact fun Γ' _ => .conv _ _ _ _ hs ht h
  | oconv _ _ _ _ hs ht h => exact fun Γ' _ => .oconv _ _ _ _ hs ht h
  | leib _ _ A s t hA _ _ ih1 ih2 => exact fun Γ' hi => .leib _ _ A s t hA (ih1 Γ' hi) (ih2 Γ' hi)
  | succNe _ _ _ ht => exact fun Γ' _ => .succNe _ _ _ ht
  | succInj _ _ _ _ _ ih => exact fun Γ' hi => .succInj _ _ _ _ (ih Γ' hi)
  | ind _ _ _ hA h0 h1 _ _ => exact fun Γ' _ => .ind _ _ _ hA h0 h1
  | indO _ _ _ hA h0 h1 _ _ => exact fun Γ' _ => .indO _ _ _ hA h0 h1
  | ac _ _ _ _ _ hA => exact fun Γ' _ => .ac _ _ _ _ _ hA

/-! ## Derivable formulas are well-typed -/

/-- Rocq: `Analysis.HAO.wf_fap`. -/
theorem wf_fap {Δ : Nat → sort} {A : Form} (h : wf (scons sO Δ) A) :
    wf (scons sN (scons sF Δ)) (fsubst fapSub A) :=
  wf_subst A (Δ := scons sO Δ) (fun i => match i with
    | 0 => .app _ _ _ _ (ws_v' rfl) (ws_v' rfl)
    | _ + 1 => ws_v' rfl) h

/-- Rocq: `Analysis.HAO.wf_sup`. -/
theorem wf_sup {Δ : Nat → sort} {A : Form} (h : wf (scons sO Δ) A) : wf (scons sF Δ) (fsubst supSub A) :=
  wf_subst A (Δ := scons sO Δ) (fun i => match i with
    | 0 => .app _ _ _ _ .Sup (ws_v' rfl)
    | _ + 1 => ws_v' rfl) h

/-- Rocq: `Analysis.HAO.wf_ac`. -/
theorem wf_ac {Δ : Nat → sort} {σ τ : sort} {A : Form} (h : wf (scons τ (scons σ Δ)) A) :
    wf (scons σ (scons (TAr σ τ) Δ)) (fsubst (acSub σ) A) :=
  wf_subst A (Δ := scons τ (scons σ Δ)) (fun i => match i with
    | 0 => .app _ _ _ _ (ws_v' rfl) (ws_v' rfl)
    | 1 => ws_v' rfl
    | _ + 2 => ws_v' rfl) h

/-- Rocq: `Analysis.HAO.wf_suc`. -/
theorem wf_suc {Δ : Nat → sort} {A : Form} (h : wf (scons sN Δ) A) : wf (scons sN Δ) (fsubst sucSub A) :=
  wf_subst A (Δ := scons sN Δ) (fun i => match i with
    | 0 => .app _ _ _ _ .Suc (ws_v' rfl)
    | _ + 1 => ws_v' rfl) h

/-- Renamings. Rocq: `Analysis.HAO.ren`. -/
def ren (r : Nat → Nat) : Nat → tm := fun i => tv (r i)

/-- Rocq: `Analysis.HAO.rup`. -/
def rup (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => r i + 1

/-- Rocq: `Analysis.HAO.up_ren`. -/
theorem up_ren (r : Nat → Nat) : ∀ i, up (ren r) i = ren (rup r) i
  | 0 => rfl
  | _ + 1 => rfl

/-- Typing is invariant under a type-preserving renaming, in both directions.
Rocq: `Analysis.HAO.wsort_ren`. -/
theorem wsort_ren {Δ Δ' : Nat → sort} {r : Nat → Nat} (Hr : ∀ i, Δ' (r i) = Δ i) (t : tm) (s : sort) :
    wsort Δ' (tsubst (ren r) t) s ↔ wsort Δ t s := by
  refine ⟨fun H => ?_, fun H => wsort_subst (fun i => ws_v' (Hr i)) H⟩
  induction t generalizing s with
  | var i => cases H; exact wt_var' (Hr i).symm
  | app B M N ihM ihN =>
    cases H with
    | app _ _ _ _ h1 h2 => exact .app _ _ _ _ (ihM _ h1) (ihN _ h2)
  | _ => cases H <;> constructor

/-- Rocq: `Analysis.HAO.wf_ren`. -/
theorem wf_ren : ∀ (A : Form) {Δ Δ' : Nat → sort} {r : Nat → Nat}, (∀ i, Δ' (r i) = Δ i) →
    (wf Δ' (fsubst (ren r) A) ↔ wf Δ A)
  | eq s t, _, _, _, Hr =>
    ⟨fun ⟨h1, h2⟩ => ⟨(wsort_ren Hr s _).1 h1, (wsort_ren Hr t _).1 h2⟩,
     fun ⟨h1, h2⟩ => ⟨(wsort_ren Hr s _).2 h1, (wsort_ren Hr t _).2 h2⟩⟩
  | bot, _, _, _, _ => ⟨id, id⟩
  | conj A B, _, _, _, Hr =>
    ⟨fun ⟨h1, h2⟩ => ⟨(wf_ren A Hr).1 h1, (wf_ren B Hr).1 h2⟩,
     fun ⟨h1, h2⟩ => ⟨(wf_ren A Hr).2 h1, (wf_ren B Hr).2 h2⟩⟩
  | disj A B, _, _, _, Hr =>
    ⟨fun ⟨h1, h2⟩ => ⟨(wf_ren A Hr).1 h1, (wf_ren B Hr).1 h2⟩,
     fun ⟨h1, h2⟩ => ⟨(wf_ren A Hr).2 h1, (wf_ren B Hr).2 h2⟩⟩
  | imp A B, _, _, _, Hr =>
    ⟨fun ⟨h1, h2⟩ => ⟨(wf_ren A Hr).1 h1, (wf_ren B Hr).1 h2⟩,
     fun ⟨h1, h2⟩ => ⟨(wf_ren A Hr).2 h1, (wf_ren B Hr).2 h2⟩⟩
  | all s A, Δ, Δ', r, Hr => by
    have Hr' : ∀ i, scons s Δ' (rup r i) = scons s Δ i := fun i => match i with
      | 0 => rfl
      | i + 1 => Hr i
    show wf (scons s Δ') (fsubst (up (ren r)) A) ↔ wf (scons s Δ) A
    rw [fsubst_ext A (up_ren r)]
    exact wf_ren A Hr'
  | ex s A, Δ, Δ', r, Hr => by
    have Hr' : ∀ i, scons s Δ' (rup r i) = scons s Δ i := fun i => match i with
      | 0 => rfl
      | i + 1 => Hr i
    show wf (scons s Δ') (fsubst (up (ren r)) A) ↔ wf (scons s Δ) A
    rw [fsubst_ext A (up_ren r)]
    exact wf_ren A Hr'

/-- Rocq: `Analysis.HAO.wf_unshift`. -/
theorem wf_unshift {Δ : Nat → sort} {s : sort} {B : Form} (H : wf (scons s Δ) (fshift B)) : wf Δ B :=
  (wf_ren B (Δ' := scons s Δ) (r := Nat.succ) (fun _ => rfl)).1 H

/-- Rocq: `Analysis.HAO.Forall_wf_shift`. -/
theorem Forall_wf_shift {Δ : Nat → sort} (s : sort) {Γ : List Form} (H : ∀ B, B ∈ Γ → wf Δ B) :
    ∀ B, B ∈ Γ.map fshift → wf (scons s Δ) B := fun _ hB =>
  let ⟨_, hA, e⟩ := exists_of_mem_map hB
  e ▸ wf_shift s (H _ hA)

/-- If the hypotheses are well-typed, so is the conclusion. Rocq: `Analysis.HAO.prov_wf`. -/
theorem prov_wf {Δ : Nat → sort} {Γ : List Form} {A : Form} (h : Prov Δ Γ A) :
    (∀ B, B ∈ Γ → wf Δ B) → wf Δ A := by
  induction h with
  | hyp _ _ _ hA => exact fun HΓ => HΓ _ hA
  | botE _ _ _ hA _ _ => exact fun _ => hA
  | andI _ _ _ _ _ _ ih1 ih2 => exact fun HΓ => ⟨ih1 HΓ, ih2 HΓ⟩
  | andE1 _ _ _ _ _ ih => exact fun HΓ => (ih HΓ).1
  | andE2 _ _ _ _ _ ih => exact fun HΓ => (ih HΓ).2
  | orI1 _ _ _ _ hB _ ih => exact fun HΓ => ⟨ih HΓ, hB⟩
  | orI2 _ _ _ _ hA _ ih => exact fun HΓ => ⟨hA, ih HΓ⟩
  | orE _ _ _ _ _ _ _ _ ih1 ih2 _ =>
    exact fun HΓ => ih2 fun B hB => match hB with
      | .head _ => (ih1 HΓ).1
      | .tail _ hB => HΓ _ hB
  | impI _ _ _ _ hA _ ih =>
    exact fun HΓ => ⟨hA, ih fun B hB => match hB with
      | .head _ => hA
      | .tail _ hB => HΓ _ hB⟩
  | impE _ _ _ _ _ _ ih1 _ => exact fun HΓ => (ih1 HΓ).2
  | allI _ _ s _ _ ih => exact fun HΓ => ih (Forall_wf_shift s HΓ)
  | allE _ _ _ _ _ ht _ ih => exact fun HΓ => wf_sub1 ht (ih HΓ)
  | exI _ _ _ _ _ _ hA _ _ => exact fun _ => hA
  | exE _ _ s _ _ _ _ ih1 ih2 =>
    exact fun HΓ => wf_unshift (ih2 fun B hB => match hB with
      | .head _ => ih1 HΓ
      | .tail _ hB => Forall_wf_shift s HΓ _ hB)
  | conv _ _ _ _ hs ht _ => exact fun _ => ⟨hs, ht⟩
  | oconv _ _ _ _ hs ht _ => exact fun _ => ⟨hs, ht⟩
  | leib _ _ _ _ _ hA _ _ ih1 _ => exact fun HΓ => wf_sub1 (ih1 HΓ).2 hA
  | succNe _ _ _ ht => exact fun _ => ⟨⟨.app _ _ _ _ .Suc ht, .Z⟩, trivial⟩
  | succInj _ _ _ _ _ ih =>
    intro HΓ
    obtain ⟨h1, h2⟩ := ih HΓ
    cases h1 with
    | app _ _ _ _ _ h1 =>
      cases h2 with
      | app _ _ _ _ _ h2 => exact ⟨h1, h2⟩
  | ind _ _ _ hA _ _ _ _ => exact fun _ => hA
  | indO _ _ _ hA _ _ _ _ => exact fun _ => hA
  | ac _ _ _ _ _ hA => exact fun _ => ⟨hA, wf_ac hA⟩

end ConstructiveOrdinals.HAO
