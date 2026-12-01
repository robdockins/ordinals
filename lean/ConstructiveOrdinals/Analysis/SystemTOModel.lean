import ConstructiveOrdinals.Operators
import ConstructiveOrdinals.Analysis.SystemTO

/-!
# The set-theoretic model of T_O, and the heights of its trees

Port of `Ordinal/Analysis/SystemTOModel.v`.

Types of `SystemTO` are read as Lean types: `N` as `Nat`, `O` as the Brouwer
trees `Tree`, arrows as functions and products as pairs. Closed terms denote
values by `den`; since applications are typed by inference, `den` returns a
value tagged with its type, and the type checks at applications are decided
(`tyEqDec`). Reduction preserves denotations (`den_step`, `den_star`).

A tree `tsup f` has the height `sup_n (height (f n) + 1)` (`height`). The
height of a closed term of type `O` is that of its denotation (`term_height`),
and `Hts` is the least ordinal above all of them.
-/

namespace ConstructiveOrdinals.SystemTO

open Ordinal Ty Term

/-! ## Types as Lean types -/

/-- Rocq: `Analysis.SystemTOModel.tree`. -/
inductive Tree : Type where
  | tz : Tree
  | tsup : (Nat → Tree) → Tree

open Tree

/-- Reducible, so that rewriting sees `tyD (A → B)` as a function type.
Rocq: `Analysis.SystemTOModel.tyD`. -/
@[reducible] def tyD : Ty → Type
  | TN => Nat
  | TO => Tree
  | TAr A B => tyD A → tyD B
  | TPr A B => tyD A × tyD B

/-- Rocq: `Analysis.SystemTOModel.ty_eq_dec`. -/
def tyEqDec (A B : Ty) : Decidable (A = B) := decEq A B

/-- Rocq: `Analysis.SystemTOModel.ty_eq_dec_refl`. -/
theorem tyEqDec_refl (A : Ty) : tyEqDec A A = isTrue rfl := by
  cases h : tyEqDec A A with
  | isTrue _ => rfl
  | isFalse n => exact absurd rfl n

/-- Rocq: `Analysis.SystemTOModel.natrec`. -/
def natrec {C : Type} (n : Nat) (a : C) (b : Nat → C → C) : C := Nat.rec (motive := fun _ => C) a b n

/-- Rocq: `Analysis.SystemTOModel.treerec`. -/
def treerec {C : Type} : Tree → C → ((Nat → Tree) → (Nat → C) → C) → C
  | tz, a, _ => a
  | tsup f, a, b => b f (fun n => treerec (f n) a b)

/-! ## Denotations -/

/-- Rocq: `Analysis.SystemTOModel.dval`. -/
abbrev dval : Type := Option ((A : Ty) × tyD A)

/-- Rocq: `Analysis.SystemTOModel.cst`. -/
def cst : Term → dval
  | Kc A B => some ⟨TAr A (TAr B A), fun (x : tyD A) (_ : tyD B) => x⟩
  | Sc A B C => some ⟨TAr (TAr A (TAr B C)) (TAr (TAr A B) (TAr A C)),
      fun (x : tyD A → tyD B → tyD C) (y : tyD A → tyD B) (z : tyD A) => x z (y z)⟩
  | Zc => some ⟨TN, (0 : Nat)⟩
  | Suc => some ⟨TAr TN TN, Nat.succ⟩
  | Rc C => some ⟨TAr TN (TAr C (TAr (TAr TN (TAr C C)) C)),
      fun (n : Nat) (a : tyD C) (b : Nat → tyD C → tyD C) => natrec n a b⟩
  | ZOc => some ⟨TO, tz⟩
  | Supc => some ⟨TAr (TAr TN TO) TO, tsup⟩
  | ROc C => some ⟨TAr TO (TAr C (TAr (GO C) C)),
      fun (t : Tree) (a : tyD C) (b : (Nat → Tree) → (Nat → tyD C) → tyD C) => treerec t a b⟩
  | Pc A B => some ⟨TAr A (TAr B (TPr A B)), fun (x : tyD A) (y : tyD B) => (x, y)⟩
  | P1c A B => some ⟨TAr (TPr A B) A, fun p : tyD A × tyD B => p.1⟩
  | P2c A B => some ⟨TAr (TPr A B) B, fun p : tyD A × tyD B => p.2⟩
  | RFc C => some ⟨TAr (TAr TN TO) (TAr C (TAr (GO C) (TAr TN C))),
      fun (f : Nat → Tree) (a : tyD C) (b : (Nat → Tree) → (Nat → tyD C) → tyD C) (n : Nat) =>
        treerec (f n) a b⟩
  | var _ => none
  | app _ _ _ => none

/-- Rocq: `Analysis.SystemTOModel.dapp`. -/
def dapp : dval → dval → dval
  | some ⟨TAr A' B, f⟩, some ⟨A, x⟩ =>
    match tyEqDec A A' with
    | isTrue e => some ⟨B, f (e ▸ x)⟩
    | isFalse _ => none
  | some ⟨TAr _ _, _⟩, none => none
  | some ⟨TN, _⟩, _ => none
  | some ⟨TO, _⟩, _ => none
  | some ⟨TPr _ _, _⟩, _ => none
  | none, _ => none

/-- Rocq: `Analysis.SystemTOModel.den`. -/
def den : Term → dval
  | var _ => none
  | app _ M N => dapp (den M) (den N)
  | Kc A B => cst (Kc A B)
  | Sc A B C => cst (Sc A B C)
  | Zc => cst Zc
  | Suc => cst Suc
  | Rc C => cst (Rc C)
  | ZOc => cst ZOc
  | Supc => cst Supc
  | ROc C => cst (ROc C)
  | Pc A B => cst (Pc A B)
  | P1c A B => cst (P1c A B)
  | P2c A B => cst (P2c A B)
  | RFc C => cst (RFc C)

/-- Rocq: `Analysis.SystemTOModel.dapp_eq`. -/
theorem dapp_eq (A B : Ty) (f : tyD (TAr A B)) (x : tyD A) :
    dapp (some ⟨TAr A B, f⟩) (some ⟨A, x⟩) = some ⟨B, f x⟩ := by
  dsimp only [dapp]
  rw [tyEqDec_refl]

/-- Rocq: `Analysis.SystemTOModel.den_app`. -/
theorem den_app (A : Ty) (M N : Term) : den (app A M N) = dapp (den M) (den N) := rfl

/-- Rocq: `Analysis.SystemTOModel.den_typing`. -/
theorem den_typing {M : Term} {A : Ty} (h : Typing [] M A) : ∃ v, den M = some ⟨A, v⟩ := by
  induction h with
  | var x A hx => cases x <;> cases hx
  | app A B M N _ _ ihM ihN =>
    obtain ⟨f, hf⟩ := ihM
    obtain ⟨x, hx⟩ := ihN
    exact ⟨f x, by rw [den_app, hf, hx, dapp_eq]⟩
  | _ => exact ⟨_, rfl⟩

/-- Rocq: `Analysis.SystemTOModel.den_num`. -/
theorem den_num : ∀ n : Nat, den (num n) = some ⟨TN, n⟩
  | 0 => rfl
  | n + 1 => by
    show dapp (cst Suc) (den (num n)) = _
    rw [den_num n]
    exact dapp_eq TN TN Nat.succ n

/-- Rocq: `Analysis.SystemTOModel.den_step`. -/
theorem den_step {M M' : Term} (h : Step M M') : ∀ {A : Ty}, Typing [] M A → den M' = den M := by
  induction h with
  | K A B X Y a b =>
    intro T hT
    obtain ⟨h1, hb⟩ := typing_app hT
    obtain ⟨h1, ha⟩ := typing_app h1
    cases h1
    obtain ⟨va, Ea⟩ := den_typing ha
    obtain ⟨vb, Eb⟩ := den_typing hb
    dsimp only [den, cst]
    rw [Ea, Eb]
    repeat rw [dapp_eq]
    try rfl
  | S A B C X Y W a b c =>
    intro T hT
    obtain ⟨h1, hc⟩ := typing_app hT
    obtain ⟨h1, hb⟩ := typing_app h1
    obtain ⟨h1, ha⟩ := typing_app h1
    cases h1
    obtain ⟨va, Ea⟩ := den_typing ha
    obtain ⟨vb, Eb⟩ := den_typing hb
    obtain ⟨vc, Ec⟩ := den_typing hc
    dsimp only [den, cst]
    rw [Ea, Eb, Ec]
    repeat rw [dapp_eq]
    try rfl
  | R0 C X Y W t a b ht =>
    intro T hT
    have Et := isNum_spec t 0 ht
    subst Et
    obtain ⟨h1, hb⟩ := typing_app hT
    obtain ⟨h1, ha⟩ := typing_app h1
    obtain ⟨h1, _⟩ := typing_app h1
    cases h1
    obtain ⟨va, Ea⟩ := den_typing ha
    obtain ⟨vb, Eb⟩ := den_typing hb
    dsimp only [den, cst]
    repeat rw [den_num]
    rw [Ea, Eb]
    repeat rw [dapp_eq]
    try rfl
  | RS C X Y W t n a b ht =>
    intro T hT
    have Et := isNum_spec t (n + 1) ht
    subst Et
    obtain ⟨h1, hb⟩ := typing_app hT
    obtain ⟨h1, ha⟩ := typing_app h1
    obtain ⟨h1, _⟩ := typing_app h1
    cases h1
    obtain ⟨va, Ea⟩ := den_typing ha
    obtain ⟨vb, Eb⟩ := den_typing hb
    dsimp only [den, cst]
    repeat rw [den_num]
    rw [Ea, Eb]
    repeat rw [dapp_eq]
    try rfl
  | RO0 C X Y W a b =>
    intro T hT
    obtain ⟨h1, hb⟩ := typing_app hT
    obtain ⟨h1, ha⟩ := typing_app h1
    obtain ⟨h1, _⟩ := typing_app h1
    cases h1
    obtain ⟨va, Ea⟩ := den_typing ha
    obtain ⟨vb, Eb⟩ := den_typing hb
    dsimp only [den, cst]
    rw [Ea, Eb]
    repeat rw [dapp_eq]
    try rfl
  | ROS C X Y W V f a b =>
    intro T hT
    obtain ⟨h1, hb⟩ := typing_app hT
    obtain ⟨h1, ha⟩ := typing_app h1
    obtain ⟨h1, ht⟩ := typing_app h1
    cases h1
    obtain ⟨hs, hf⟩ := typing_app ht
    cases hs
    obtain ⟨vf, Ef⟩ := den_typing hf
    obtain ⟨va, Ea⟩ := den_typing ha
    obtain ⟨vb, Eb⟩ := den_typing hb
    dsimp only [den, cst, rostep, rfapp]
    rw [Ef, Ea, Eb]
    repeat rw [dapp_eq]
    try rfl
  | RF C X Y W U f a b n m _ =>
    intro T hT
    obtain ⟨h1, hn⟩ := typing_app hT
    obtain ⟨h1, hb⟩ := typing_app h1
    obtain ⟨h1, ha⟩ := typing_app h1
    obtain ⟨h1, hf⟩ := typing_app h1
    cases h1
    obtain ⟨vf, Ef⟩ := den_typing hf
    obtain ⟨va, Ea⟩ := den_typing ha
    obtain ⟨vb, Eb⟩ := den_typing hb
    obtain ⟨vn, En⟩ := den_typing hn
    dsimp only [den, cst, roapp]
    rw [Ef, Ea, Eb, En]
    repeat rw [dapp_eq]
    try rfl
  | P1 A B C D X Y Z a b =>
    intro T hT
    obtain ⟨h1, hp⟩ := typing_app hT
    cases h1
    obtain ⟨h2, hb⟩ := typing_app hp
    obtain ⟨h3, ha⟩ := typing_app h2
    cases h3
    obtain ⟨va, Ea⟩ := den_typing ha
    obtain ⟨vb, Eb⟩ := den_typing hb
    dsimp only [den, cst]
    rw [Ea, Eb]
    repeat rw [dapp_eq]
    try rfl
  | P2 A B C D X Y Z a b =>
    intro T hT
    obtain ⟨h1, hp⟩ := typing_app hT
    cases h1
    obtain ⟨h2, hb⟩ := typing_app hp
    obtain ⟨h3, ha⟩ := typing_app h2
    cases h3
    obtain ⟨va, Ea⟩ := den_typing ha
    obtain ⟨vb, Eb⟩ := den_typing hb
    dsimp only [den, cst]
    rw [Ea, Eb]
    repeat rw [dapp_eq]
    try rfl
  | l A M M' N _ ih =>
    intro T hT
    obtain ⟨h1, _⟩ := typing_app hT
    rw [den_app, den_app, ih h1]
  | r A M N N' _ ih =>
    intro T hT
    obtain ⟨_, h2⟩ := typing_app hT
    rw [den_app, den_app, ih h2]

/-- Rocq: `Analysis.SystemTOModel.den_star`. -/
theorem den_star {M M' : Term} {A : Ty} (h : Star M M') (hT : Typing [] M A) : den M' = den M := by
  induction h with
  | refl => rfl
  | step _ _ _ hs _ ih => rw [ih (subject_reduction hs hT)]; exact den_step hs hT

/-! ## Heights -/

/-- Rocq: `Analysis.SystemTOModel.height`. -/
def height : Tree → Ordinal.{0}
  | tz => 0
  | tsup f => Ordinal.mk Nat fun n => height (f n)

/-- Rocq: `Analysis.SystemTOModel.height_sup_lt`. -/
theorem height_sup_lt (f : Nat → Tree) (n : Nat) : height (f n) < height (tsup f) :=
  index_lt (Ordinal.mk Nat fun n => height (f n)) n

/-- Rocq: `Analysis.SystemTOModel.height_sup_least`. -/
theorem height_sup_least (f : Nat → Tree) (β : Ordinal.{0}) (H : ∀ n, height (f n) < β) :
    height (tsup f) ≤ β :=
  le_intro H

/-- Rocq: `Analysis.SystemTOModel.ord_nat_mono`. -/
theorem ord_nat_mono (g h : Nat → Ordinal.{0}) (H : ∀ n, g n ≤ h n) : Ordinal.mk Nat g ≤ Ordinal.mk Nat h :=
  le_intro fun n => lt_of_le_of_lt (H n) (index_lt (Ordinal.mk Nat h) n)

/-- Rocq: `Analysis.SystemTOModel.ord_nat_ext`. -/
theorem ord_nat_ext (g h : Nat → Ordinal.{0}) (H : ∀ n, g n ≈ h n) : Ordinal.mk Nat g ≈ Ordinal.mk Nat h :=
  equiv_intro (ord_nat_mono g h fun n => (H n).le) (ord_nat_mono h g fun n => (H n).ge)

/-- The height of a closed term of type `O` is that of its denotation.
Rocq: `Analysis.SystemTOModel.dheight`. -/
def dheight : dval → Ordinal.{0}
  | some ⟨TO, t⟩ => height t
  | some ⟨TN, _⟩ => 0
  | some ⟨TAr _ _, _⟩ => 0
  | some ⟨TPr _ _, _⟩ => 0
  | none => 0

/-- Rocq: `Analysis.SystemTOModel.term_height`. -/
def term_height (M : Term) : Ordinal.{0} := dheight (den M)

/-- Rocq: `Analysis.SystemTOModel.term_height_den`. -/
theorem term_height_den {M : Term} {t : Tree} (H : den M = some ⟨TO, t⟩) : term_height M = height t := by
  unfold term_height; rw [H]; rfl

/-- Rocq: `Analysis.SystemTOModel.term_height_star`. -/
theorem term_height_star {M M' : Term} (H : Star M M') (HT : Typing [] M TO) :
    term_height M' = term_height M := by
  unfold term_height; rw [den_star H HT]

/-- Rocq: `Analysis.SystemTOModel.term_height_ZO`. -/
theorem term_height_ZO : term_height ZOc = 0 := rfl

/-- Rocq: `Analysis.SystemTOModel.term_height_Sup`. -/
theorem term_height_Sup (V : Ty) {f : Term} (Hf : Typing [] f (TAr TN TO)) :
    term_height (app V Supc f) ≈ Ordinal.mk Nat fun n => term_height (app TN f (num n)) := by
  obtain ⟨vf, E⟩ := den_typing Hf
  rw [term_height_den (t := tsup vf) (by rw [den_app, E]; exact dapp_eq (TAr TN TO) TO tsup vf)]
  refine ord_nat_ext _ _ fun n => ?_
  rw [term_height_den (t := vf n) (by rw [den_app, E, den_num]; try exact dapp_eq _ _ vf n)]
  try exact equiv_refl _

/-- The closed terms of type `O`. Rocq: `Analysis.SystemTOModel.CTO`. -/
def CTO : Type := { M : Term // Typing [] M TO }

/-- The least ordinal above the heights of all closed terms of type `O`.
Rocq: `Analysis.SystemTOModel.Hts`. -/
def Hts : Ordinal.{0} := Ordinal.mk CTO fun M => term_height M.1

/-- Rocq: `Analysis.SystemTOModel.term_height_lt_Hts`. -/
theorem term_height_lt_Hts {M : Term} (H : Typing [] M TO) : term_height M < Hts :=
  index_lt Hts ⟨M, H⟩

/-- Rocq: `Analysis.SystemTOModel.Hts_least`. -/
theorem Hts_least (β : Ordinal.{0}) (H : ∀ M, Typing [] M TO → term_height M < β) : Hts ≤ β :=
  le_intro fun M => H M.1 M.2

/-! ## Examples: `J n` has height `n`, and `Sup J` has height `ω` -/

/-- Rocq: `Analysis.SystemTOModel.term_height_Jt`. -/
theorem term_height_Jt : ∀ n : Nat, term_height (Jt (num n)) ≈ ofNat n
  | 0 => by rw [← term_height_star Jt_0 (typing_Jt (typing_num _ 0))]; exact equiv_refl _
  | n + 1 => by
    have IH := term_height_Jt n
    rw [← term_height_star (Jt_S n) (typing_Jt (typing_num _ (n + 1)))]
    have HK : ∀ m, term_height (app TN (app TO (Kc TO TN) (Jt (num n))) (num m)) ≈ ofNat n := fun m => by
      rw [← term_height_star (star_one (.K _ _ _ _ _ _))
        (.app _ _ _ _ (.app _ _ _ _ (.K _ _) (typing_Jt (typing_num _ n))) (typing_num _ m))]
      exact IH
    refine equiv_trans (term_height_Sup _ (.app _ _ _ _ (.K _ _) (typing_Jt (typing_num _ n)))) ?_
    exact equiv_intro (le_intro fun m => lt_of_le_of_lt (HK m).le (succ_lt _))
      (succ_least (lt_of_le_of_lt (HK 0).ge (index_lt (Ordinal.mk Nat fun m =>
        term_height (app TN (app TO (Kc TO TN) (Jt (num n))) (num m))) 0)))

/-- The step of `J`. Rocq: `Analysis.SystemTOModel.Jstep`. -/
def Jstep : Term := app (TAr TO TO) (Kc (TAr TO TO) TN) supK

/-- `λn. J n` as a combinator: `S (S R (K 0_O)) (K s)`, `s` the step of `J`.
Rocq: `Analysis.SystemTOModel.Jfun`. -/
def Jfun : Term :=
  app (TAr TN (TAr TN (TAr TO TO)))
    (app (TAr TN (TAr (TAr TN (TAr TO TO)) TO)) (Sc TN (TAr TN (TAr TO TO)) TO)
      (app (TAr TN TO) (app (TAr TN (TAr TO (TAr (TAr TN (TAr TO TO)) TO)))
        (Sc TN TO (TAr (TAr TN (TAr TO TO)) TO)) (Rc TO))
        (app TO (Kc TO TN) ZOc)))
    (app (TAr TN (TAr TO TO)) (Kc (TAr TN (TAr TO TO)) TN) Jstep)

/-- Rocq: `Analysis.SystemTOModel.typing_Jfun`. -/
theorem typing_Jfun (Γ : List Ty) : Typing Γ Jfun (TAr TN TO) :=
  .app _ _ _ _ (.app _ _ _ _ (.S _ _ _) (.app _ _ _ _ (.app _ _ _ _ (.S _ _ _) (.R _))
    (.app _ _ _ _ (.K _ _) .ZO))) (.app _ _ _ _ (.K _ _) (.app _ _ _ _ (.K _ _) (typing_supK Γ)))

/-- Rocq: `Analysis.SystemTOModel.Jfun_star`. -/
theorem Jfun_star (n : Term) : Star (app TN Jfun n) (Jt n) := by
  refine .step _ _ _ (.S _ _ _ _ _ _ _ _ _) ?_
  refine star_trans (star_app_l _ _ (.step _ _ _ (.S _ _ _ _ _ _ _ _ _) (.refl _))) ?_
  refine star_trans (star_app_l _ _ (star_app_r _ _ (star_one (.K _ _ _ _ _ _)))) ?_
  exact star_trans (star_app_r _ _ (star_one (.K _ _ _ _ _ _))) (.refl _)

/-- Rocq: `Analysis.SystemTOModel.term_height_SupJ`. -/
theorem term_height_SupJ : term_height (app (TAr TN TO) Supc Jfun) ≈ ω := by
  refine equiv_trans (term_height_Sup _ (typing_Jfun [])) ?_
  have H : ∀ n : Nat, term_height (app TN Jfun (num n)) ≈ ofNat n := fun n => by
    rw [← term_height_star (Jfun_star (num n)) (.app _ _ _ _ (typing_Jfun []) (typing_num _ n))]
    exact term_height_Jt n
  exact equiv_intro
    (le_intro fun n => lt_of_le_of_lt (H n).le (index_lt ω ⟨n⟩))
    (le_intro fun n => lt_of_le_of_lt (H n.down).ge
      (index_lt (Ordinal.mk Nat fun n => term_height (app TN Jfun (num n))) n.down))

end ConstructiveOrdinals.SystemTO
