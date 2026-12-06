import ConstructiveOrdinals.Reflection
import ConstructiveOrdinals.Veblen.Defs
import ConstructiveOrdinals.Schutte.ColumnFacts
import ConstructiveOrdinals.Prelude.Pairing
import ConstructiveOrdinals.Prelude.Logic

/-!
# Countable ordinals

Port of `Ordinal/Countable.v`.

Countable (ω-branching) ordinals `CountableOrd`, the ordinal `Ω` of all of
them, and presented operations on them, each shown to denote the corresponding
operation on `Ordinal`. The file is organised as follows.

* Presented operations: joins, countable suprema, iterated fixpoints.
* Arithmetic: a generic fold, and from it addition, multiplication and
  exponentiation.
* Fixpoint enumeration, Veblen functions and Schütte's column function,
  giving explicit trees for ε, φ, Γ₀, φ(ξ,0,x), the E-numbers and the small
  and large Veblen ordinals.
* The ordinal `Ω`: it is the least ordinal closed under countable suprema, and
  the converse (regularity) is where choice enters. Presented families need no
  choice.
* Intersections of closed unbounded subsets of `Ω`, proved choice-free for
  presented clubs and with dependent choice for semantic ones.

Everything is axiom-free except for the explicit choice hypotheses named in
the statements.

Rocq's `countableOrd` has children `nat -> option countableOrd`. Lean cannot
recurse structurally through a nested `Option`, so the option is a second type
in a mutual inductive (`COption`), and every function on trees is a pair of
mutually recursive functions, one on trees and one on options. Proofs about
them are mutual inductions of the same shape (Rocq's `Scheme All for option`).
The Cantor pairing function, which Rocq takes from the standard library, is
`Pairing.toNat`/`Pairing.ofNat`.
-/

namespace ConstructiveOrdinals.Countable

open Ordinal

mutual
/-- Countable ordinals: trees with countably many (possibly missing) children.
Rocq: `Countable.countableOrd`. -/
inductive CountableOrd : Type where
  | cord (size : Nat → COption)

/-- An optional child, as in Rocq's `option countableOrd`. -/
inductive COption : Type where
  | none
  | some (x : CountableOrd)
end

open CountableOrd

/-- The children of a tree. Rocq: the field `cordSize` of `Countable.countableOrd`. -/
def CountableOrd.size : CountableOrd → Nat → COption
  | cord f => f

mutual
/-- The ordinal denoted by a tree. Rocq: `Countable.countableToOrd`. -/
def CountableOrd.toOrd : CountableOrd → Ordinal.{0}
  | cord f => Ordinal.mk {n : Nat // f n ≠ COption.none} fun x => COption.toOrd (f x.1)

/-- The denotation of an optional child: `0` if it is missing. -/
def COption.toOrd : COption → Ordinal.{0}
  | .none => 0
  | .some y => CountableOrd.toOrd y
end

/-- The ordinal of all countable ordinals. Rocq: `Countable.Ω`. -/
def Ω : Ordinal.{0} := Ordinal.mk CountableOrd CountableOrd.toOrd

/-! ## Presented operations on trees

Each operation on trees is accompanied by a `reflects` lemma saying that it
denotes the corresponding operation on `Ordinal`. -/

/-- Rocq: `Countable.czero`. -/
def czero : CountableOrd := cord fun _ => .none

/-- Rocq: `Countable.csucc`. -/
def csucc (x : CountableOrd) : CountableOrd := cord fun _ => .some x

/-- Binary join, by interleaving the children. Rocq: `Countable.club`. -/
def club (x y : CountableOrd) : CountableOrd :=
  cord fun n =>
    match Nat.mod n 2 with
    | 0 => x.size (Nat.div n 2)
    | _ + 1 => y.size (Nat.div n 2)

/-- Rocq: `Countable.citer_f`. -/
def citerF (f : CountableOrd → CountableOrd) (base : CountableOrd) : Nat → CountableOrd
  | 0 => base
  | n + 1 => f (citerF f base n)

/-- Countable supremum, by dovetailing the child sequences along the Cantor
pairing function. Rocq: `Countable.csup`. -/
def csup (f : Nat → CountableOrd) : CountableOrd :=
  cord fun k => (f (Pairing.ofNat k).1).size (Pairing.ofNat k).2

/-- Rocq: `Countable.cfixOrd`. -/
def cfixOrd (f : CountableOrd → CountableOrd) (x : CountableOrd) : CountableOrd :=
  csup (citerF f x)

/-- Rocq: `Countable.some_neq_none`. -/
theorem some_neq_none {A : Type} (x : A) : (some x : Option A) ≠ none := nofun

/-- `a` reflects the ordinal `x` at shape `S`. Rocq: `Countable.reflects`. -/
def reflects (S : Shape) : ordShape.{0} S → reflShape S CountableOrd → Prop :=
  Reflects CountableOrd CountableOrd.toOrd (fun _ => True) S

/-- Rocq: `Countable.rapp`. -/
theorem rapp {S T : Shape} {f : ordShape.{0} (S ==> T)} {g : reflShape (S ==> T) CountableOrd}
    {x : ordShape.{0} S} {y : reflShape S CountableOrd}
    (hfg : reflects (S ==> T) f g) (hxy : reflects S x y) : reflects T (f x) (g y) :=
  hfg x y hxy

/-- Rocq: `Countable.reflects_czero`. -/
theorem reflects_czero : reflects .ord (0 : Ordinal.{0}) czero :=
  ⟨equiv_intro (le_intro fun a => nomatch a)
    (le_intro fun ⟨_, hn⟩ => absurd rfl hn), trivial⟩

/-- Rocq: `Countable.reflects_csucc`. -/
theorem reflects_csucc : reflects (.ord ==> .ord) succ csucc := by
  intro x a hxa
  refine ⟨equiv_intro ?_ ?_, trivial⟩
  · refine succ_least (lt_intro ⟨0, nofun⟩ ?_)
    exact hxa.1.le
  · refine le_intro fun _ => ?_
    exact lt_intro PUnit.unit hxa.1.ge

/-- Rocq: `Countable.cto_child`. -/
theorem toOrd_child (a : CountableOrd) (n : Nat) (y : CountableOrd)
    (h : a.size n = .some y) : y.toOrd < a.toOrd := by
  cases a with
  | cord f =>
    have h' : f n = .some y := h
    have hn : f n ≠ COption.none := by rw [h']; nofun
    refine lt_intro ⟨n, hn⟩ ?_
    show y.toOrd ≤ COption.toOrd (f n)
    rw [h']
    exact le_refl _

/-- Rocq: `Countable.cto_le`. -/
theorem toOrd_le (a : CountableOrd) (z : Ordinal.{0})
    (h : ∀ n y, a.size n = .some y → y.toOrd < z) : a.toOrd ≤ z := by
  cases a with
  | cord f =>
    refine le_intro fun ⟨n, hn⟩ => ?_
    show COption.toOrd (f n) < z
    cases hfn : f n with
    | none => exact absurd hfn hn
    | some y => exact h n y hfn

theorem club_size_even (a b : CountableOrd) (n : Nat) : (club a b).size (2 * n) = a.size n := by
  show (match Nat.mod (2 * n) 2 with
        | 0 => a.size (Nat.div (2 * n) 2)
        | _ + 1 => b.size (Nat.div (2 * n) 2)) = a.size n
  rw [Nat.mod_two_double, Nat.div_two_double]

theorem club_size_odd (a b : CountableOrd) (n : Nat) :
    (club a b).size (2 * n + 1) = b.size n := by
  show (match Nat.mod (2 * n + 1) 2 with
        | 0 => a.size (Nat.div (2 * n + 1) 2)
        | _ + 1 => b.size (Nat.div (2 * n + 1) 2)) = b.size n
  rw [Nat.mod_two_double_succ, Nat.div_two_double_succ]

/-- Rocq: `Countable.club_correct`. -/
theorem club_correct (a₁ a₂ : CountableOrd) :
    a₁.toOrd ⊔ a₂.toOrd ≈ (club a₁ a₂).toOrd := by
  refine equiv_intro (lub_least ?_ ?_) ?_
  · refine toOrd_le _ _ fun n y hy => ?_
    refine lt_of_lt_of_le (toOrd_child (club a₁ a₂) (2 * n) y ?_) (le_refl _)
    rw [club_size_even]; exact hy
  · refine toOrd_le _ _ fun n y hy => ?_
    refine lt_of_lt_of_le (toOrd_child (club a₁ a₂) (2 * n + 1) y ?_) (le_refl _)
    rw [club_size_odd]; exact hy
  · refine toOrd_le _ _ fun n y hy => ?_
    have hy' : (match Nat.mod n 2 with
        | 0 => a₁.size (Nat.div n 2)
        | _ + 1 => a₂.size (Nat.div n 2)) = .some y := hy
    revert hy'
    generalize Nat.mod n 2 = m
    cases m with
    | zero =>
      intro hy'
      exact lt_of_lt_of_le (toOrd_child a₁ _ y hy') (lub_le1 _ _)
    | succ m =>
      intro hy'
      exact lt_of_lt_of_le (toOrd_child a₂ _ y hy') (lub_le2 _ _)

/-- Rocq: `Countable.reflects_club`. -/
theorem reflects_club : reflects (.ord ==> .ord ==> .ord) lub club := by
  intro x₁ a₁ h₁ x₂ a₂ h₂
  refine ⟨?_, trivial⟩
  exact equiv_trans (lub_congr h₁.1 h₂.1) (club_correct a₁ a₂)

/-- Rocq: `Countable.csup_correct`. -/
theorem csup_correct (f : Nat → CountableOrd) :
    sup (fun i => (f i).toOrd) ≈ (csup f).toOrd := by
  refine equiv_intro (sup_least fun i => toOrd_le _ _ fun n y hy => ?_) ?_
  · refine toOrd_child (csup f) (Pairing.toNat (i, n)) y ?_
    show (f (Pairing.ofNat (Pairing.toNat (i, n))).1).size
      (Pairing.ofNat (Pairing.toNat (i, n))).2 = .some y
    rw [Pairing.cancel_of_to]; exact hy
  · refine toOrd_le _ _ fun k y hy => ?_
    have hy' : (f (Pairing.ofNat k).1).size (Pairing.ofNat k).2 = .some y := hy
    exact lt_of_lt_of_le (toOrd_child _ _ y hy')
      (sup_le (fun i => (f i).toOrd) (Pairing.ofNat k).1)

/-- Rocq: `Countable.citer_reflects`. -/
theorem citer_reflects (f : Ordinal.{0} → Ordinal.{0}) (g : CountableOrd → CountableOrd)
    (x : Ordinal.{0}) (y : CountableOrd)
    (hfg : reflects (.ord ==> .ord) f g) (hxy : reflects .ord x y) :
    ∀ i, reflects .ord (iterF f x i) (citerF g y i)
  | 0 => hxy
  | i + 1 => rapp hfg (citer_reflects f g x y hfg hxy i)

/-- Rocq: `Countable.cfixOrd_reflects`. -/
theorem cfixOrd_reflects :
    reflects ((.ord ==> .ord) ==> .ord ==> .ord) fixOrd cfixOrd := by
  intro f g hfg x y hxy
  refine ⟨?_, trivial⟩
  refine equiv_trans ?_ (csup_correct (citerF g y))
  refine equiv_intro (sup_least fun ⟨i⟩ => ?_) (sup_least fun i => ?_)
  · have h := (citer_reflects f g x y hfg hxy i).1
    exact le_trans h.le (sup_le (fun i => (citerF g y i).toOrd) i)
  · have h := (citer_reflects f g x y hfg hxy i).1
    exact le_trans h.ge (sup_le (fun n : ULift.{0} Nat => iterF f x n.down) ⟨i⟩)

/-! ## Induction on trees

Rocq's `induction` on `countableOrd` gives, for each child, the hypothesis for
the child if it is present (the scheme `option_all` from `Scheme All for
option`). `COption.All P` is that predicate. -/

/-- `P` holds of the child, if there is one. Rocq: `option_all`. -/
def COption.All (P : CountableOrd → Prop) : COption → Prop
  | .none => True
  | .some y => P y

mutual
/-- Induction on trees. Rocq: the induction principle of `countableOrd`. -/
theorem CountableOrd.ind {P : CountableOrd → Prop}
    (h : ∀ f : Nat → COption, (∀ n, COption.All P (f n)) → P (cord f)) :
    ∀ a : CountableOrd, P a
  | cord f => h f fun n => COption.all_ind h (f n)

theorem COption.all_ind {P : CountableOrd → Prop}
    (h : ∀ f : Nat → COption, (∀ n, COption.All P (f n)) → P (cord f)) :
    ∀ o : COption, COption.All P o
  | .none => trivial
  | .some y => CountableOrd.ind h y
end

/-! ## Arithmetic

Addition, multiplication and exponentiation are all instances of `fold`. We
define the corresponding fold on countable trees by recursion over the tree,
and show that it reflects `fold`. -/

mutual
/-- Rocq: `Countable.cfold`. -/
def cfold (z : CountableOrd) (s : CountableOrd → CountableOrd) : CountableOrd → CountableOrd
  | cord f => club z (csup fun n => cfoldOpt z s (f n))

/-- The term of `cfold` for an optional child. -/
def cfoldOpt (z : CountableOrd) (s : CountableOrd → CountableOrd) : COption → CountableOrd
  | .none => czero
  | .some y => s (cfold z s y)
end

theorem toOrd_czero_le (z : Ordinal.{0}) : czero.toOrd ≤ z :=
  toOrd_le czero z fun _ _ hy => nomatch hy

/-- Rocq: `Countable.cfold_correct`. -/
theorem cfold_correct (z : Ordinal.{0}) (zc : CountableOrd) (s : Ordinal.{0} → Ordinal.{0})
    (sc : CountableOrd → CountableOrd) (hz : z ≈ zc.toOrd)
    (hs : ∀ x a, x ≈ a.toOrd → s x ≈ (sc a).toOrd) :
    ∀ a : CountableOrd, fold z s a.toOrd ≈ (cfold zc sc a).toOrd := by
  intro a
  induction a using CountableOrd.ind with
  | h f ih =>
    refine equiv_trans ?_ (club_correct zc (csup fun n => cfoldOpt zc sc (f n)))
    rw [fold_unfold]
    refine lub_congr hz (equiv_trans (equiv_intro ?_ ?_) (csup_correct _))
    · refine sup_least fun ⟨n, hn⟩ => ?_
      show s (fold z s (COption.toOrd (f n))) ≤ _
      cases hfn : f n with
      | none => exact absurd hfn hn
      | some y =>
        have hy : fold z s y.toOrd ≈ (cfold zc sc y).toOrd := by
          have := ih n; rw [hfn] at this; exact this
        refine le_trans (hs _ _ hy).le ?_
        have := sup_le (fun n => (cfoldOpt zc sc (f n)).toOrd) n
        rw [hfn] at this
        exact this
    · refine sup_least fun n => ?_
      cases hfn : f n with
      | none => exact toOrd_czero_le _
      | some y =>
        have hy : fold z s y.toOrd ≈ (cfold zc sc y).toOrd := by
          have := ih n; rw [hfn] at this; exact this
        have hn : f n ≠ COption.none := by rw [hfn]; nofun
        refine le_trans (hs _ _ hy).ge ?_
        refine le_trans ?_ (sup_le (fun i : (cord f).toOrd =>
          s (fold z s ((cord f).toOrd i))) ⟨n, hn⟩)
        show s (fold z s y.toOrd) ≤ s (fold z s (COption.toOrd (f n)))
        rw [hfn]
        exact le_refl _

/-- Rocq: `Countable.cnat`. -/
def cnat : Nat → CountableOrd
  | 0 => czero
  | n + 1 => csucc (cnat n)

/-- Rocq: `Countable.comega`. -/
def comega : CountableOrd := cord fun n => .some (cnat n)

/-- Rocq: `Countable.reflects_cnat`. -/
theorem reflects_cnat : ∀ n : Nat, reflects .ord (ofNat n : Ordinal.{0}) (cnat n)
  | 0 => reflects_czero
  | n + 1 => rapp reflects_csucc (reflects_cnat n)

/-- Rocq: `Countable.reflects_comega`. -/
theorem reflects_comega : reflects .ord (ω : Ordinal.{0}) comega := by
  refine ⟨equiv_intro ?_ ?_, trivial⟩
  · refine le_intro fun ⟨n⟩ => ?_
    have h := (reflects_cnat n).1
    exact lt_of_le_of_lt h.le (toOrd_child comega n (cnat n) rfl)
  · refine toOrd_le comega _ fun n y hy => ?_
    have hy' : cnat n = y := by injection hy
    subst hy'
    exact lt_intro ⟨n⟩ (reflects_cnat n).1.ge

/-- Rocq: `Countable.reflects_cone`. -/
theorem reflects_cone : reflects .ord (1 : Ordinal.{0}) (csucc czero) :=
  rapp reflects_csucc reflects_czero

/-- Rocq: `Countable.cadd`. -/
def cadd (x y : CountableOrd) : CountableOrd := cfold x csucc y

/-- Rocq: `Countable.reflects_cadd`. -/
theorem reflects_cadd : reflects (.ord ==> .ord ==> .ord) (· + ·) cadd := by
  intro x₁ a₁ h₁ x₂ a₂ h₂
  refine ⟨?_, trivial⟩
  refine equiv_trans (add_congr h₁.1 h₂.1) ?_
  rw [add_def]
  exact cfold_correct _ _ _ _ (equiv_refl _)
    (fun x a hx => (rapp reflects_csucc (⟨hx, trivial⟩ : reflects .ord x a)).1) a₂

/-- Rocq: `Countable.mulOrd_foldOrd`. -/
theorem mul_fold (x : Ordinal.{0}) : ∀ y : Ordinal.{0}, x * y ≈ fold 0 (fun a => a + x) y
  | mk B g => by
    rw [mul_unfold, fold_unfold]
    refine equiv_intro (sup_least fun i => ?_) (lub_least (zero_least _) (sup_least fun i => ?_))
    · refine le_trans (add_congr (mul_fold x (g i)) (equiv_refl x)).le ?_
      exact le_trans (sup_le (fun i : B => fold 0 (fun a => a + x) (g i) + x) i) (lub_le2 _ _)
    · refine le_trans (add_congr (mul_fold x (g i)) (equiv_refl x)).ge ?_
      exact sup_le (fun i : B => x * g i + x) i

/-- Rocq: `Countable.cmul`. -/
def cmul (x y : CountableOrd) : CountableOrd := cfold czero (fun a => cadd a x) y

/-- Rocq: `Countable.reflects_cmul`. -/
theorem reflects_cmul : reflects (.ord ==> .ord ==> .ord) (· * ·) cmul := by
  intro x₁ a₁ h₁ x₂ a₂ h₂
  refine ⟨?_, trivial⟩
  refine equiv_trans (mul_congr h₁.1 h₂.1) ?_
  refine equiv_trans (mul_fold _ _) ?_
  exact cfold_correct _ _ _ _ reflects_czero.1
    (fun x a hx => (rapp (rapp reflects_cadd (⟨hx, trivial⟩ : reflects .ord x a))
      (⟨equiv_refl _, trivial⟩ : reflects .ord a₁.toOrd a₁)).1) a₂

/-- Rocq: `Countable.cexp`. -/
def cexp (x y : CountableOrd) : CountableOrd := cfold (csucc czero) (fun a => cmul a x) y

/-- Rocq: `Countable.reflects_cexp`. -/
theorem reflects_cexp : reflects (.ord ==> .ord ==> .ord) (· ^ ·) cexp := by
  intro x₁ a₁ h₁ x₂ a₂ h₂
  refine ⟨?_, trivial⟩
  refine equiv_trans (pow_congr h₁.1 h₂.1) ?_
  rw [pow_def]
  exact cfold_correct _ _ _ _ reflects_cone.1
    (fun x a hx => (rapp (rapp reflects_cmul (⟨hx, trivial⟩ : reflects .ord x a))
      (⟨equiv_refl _, trivial⟩ : reflects .ord a₁.toOrd a₁)).1) a₂

/-! ## Enumerating fixpoints and the Veblen functions on countable trees

`enumFixpoints` and `veblen` are defined by recursion on the structure of an
`Ordinal`. Here we give the same recursions on `CountableOrd` and show that
they reflect the originals, so that Γ₀ and its relatives are realised by
explicit countable trees. No choice or regularity is used: everything is built
from the presented operations `club`, `csup` and `cfixOrd`. -/

/-! ### Mapping over the children of a tree -/

/-- Apply `H` to a child, if there is one. -/
def COption.map (H : CountableOrd → CountableOrd) : COption → COption
  | .none => .none
  | .some y => .some (H y)

/-- `Q` applied to the child, or `czero` if there is none. This is the
`match f n with None => czero | Some y => Q y` of Rocq. -/
def COption.orZero (Q : CountableOrd → CountableOrd) : COption → CountableOrd
  | .none => czero
  | .some y => Q y

/-- Rocq: `Countable.cmap`. -/
def cmap (H : CountableOrd → CountableOrd) : CountableOrd → CountableOrd
  | cord h => cord fun n => (h n).map H

/-- `strict_sup_children`, with the children mapped by any function `K` on options
that acts as `H` on present children. -/
theorem strict_sup_children_gen (y : CountableOrd) (G : Ordinal.{0} → Ordinal.{0})
    (K : COption → COption) (H : CountableOrd → CountableOrd)
    (hK : ∀ y', K (.some y') = .some (H y')) (hK0 : K .none = .none)
    (hG : ∀ n y', y.size n = .some y' → G y'.toOrd ≈ (H y').toOrd) :
    strictSup (fun a : y.toOrd.Carrier => G (y.toOrd a)) ≈ (cord fun n => K (y.size n)).toOrd := by
  cases y with
  | cord f =>
    refine equiv_intro (le_intro fun ⟨n, hn⟩ => ?_) (toOrd_le _ _ fun n y hy => ?_)
    · show G (COption.toOrd (f n)) < _
      cases hfn : f n with
      | none => exact absurd hfn hn
      | some y' =>
        refine lt_of_le_of_lt (hG n y' hfn).le (toOrd_child (cord fun n => K (f n)) n (H y') ?_)
        show K (f n) = _
        rw [hfn, hK]
    · have hy' : K (f n) = .some y := hy
      cases hfn : f n with
      | none => rw [hfn, hK0] at hy'; exact nomatch hy'
      | some y' =>
        rw [hfn, hK] at hy'
        have hyy : H y' = y := by injection hy'
        subst hyy
        have hn : f n ≠ COption.none := by rw [hfn]; nofun
        refine lt_intro ⟨n, hn⟩ ?_
        show (H y').toOrd ≤ G (COption.toOrd (f n))
        rw [hfn]
        exact (hG n y' hfn).ge

/-- Rocq: `Countable.strict_sup_children`. -/
theorem strict_sup_children (y : CountableOrd) (G : Ordinal.{0} → Ordinal.{0})
    (H : CountableOrd → CountableOrd)
    (hG : ∀ n y', y.size n = .some y' → G y'.toOrd ≈ (H y').toOrd) :
    strictSup (fun a : y.toOrd.Carrier => G (y.toOrd a)) ≈ (cmap H y).toOrd := by
  cases y with
  | cord f => exact strict_sup_children_gen (cord f) G (COption.map H) H (fun _ => rfl) rfl hG

/-- `sup_children`, with the term for each child given by any family of
trees that is `czero` where the child is missing. -/
theorem sup_children_gen (g : Nat → COption) (P : Ordinal.{0} → Ordinal.{0})
    (Q : Nat → CountableOrd)
    (hQ : ∀ n y, g n = .some y → P y.toOrd ≈ (Q n).toOrd)
    (hQ0 : ∀ n, g n = .none → Q n = czero) :
    sup (fun a : (cord g).toOrd.Carrier => P ((cord g).toOrd a)) ≈ (csup Q).toOrd := by
  refine equiv_trans ?_ (csup_correct Q)
  refine equiv_intro (sup_least fun ⟨n, hn⟩ => ?_) (sup_least fun n => ?_)
  · show P (COption.toOrd (g n)) ≤ _
    cases hgn : g n with
    | none => exact absurd hgn hn
    | some y =>
      refine le_trans (hQ n y hgn).le ?_
      exact sup_le (fun n => (Q n).toOrd) n
  · cases hgn : g n with
    | none => rw [hQ0 n hgn]; exact toOrd_czero_le _
    | some y =>
      have hn : g n ≠ COption.none := by rw [hgn]; nofun
      refine le_trans (hQ n y hgn).ge ?_
      refine le_trans ?_ (sup_le (fun a : (cord g).toOrd.Carrier => P ((cord g).toOrd a)) ⟨n, hn⟩)
      show P y.toOrd ≤ P (COption.toOrd (g n))
      rw [hgn]
      exact le_refl _

/-- Rocq: `Countable.sup_children`. -/
theorem sup_children (g : Nat → COption) (P : Ordinal.{0} → Ordinal.{0})
    (Q : CountableOrd → CountableOrd)
    (hQ : ∀ n y, g n = .some y → P y.toOrd ≈ (Q y).toOrd) :
    sup (fun a : (cord g).toOrd.Carrier => P ((cord g).toOrd a)) ≈
      (csup fun n => (g n).orZero Q).toOrd := by
  refine sup_children_gen g P (fun n => (g n).orZero Q) ?_ ?_
  · intro n y hy
    show _ ≈ ((g n).orZero Q).toOrd
    rw [hy]
    exact hQ n y hy
  · intro n hn
    rw [hn]
    rfl

/-- Rocq: `Countable.reflects_fn`. -/
theorem reflects_fn (f : Ordinal.{0} → Ordinal.{0}) (fc : CountableOrd → CountableOrd)
    (h : ∀ x a, x ≈ a.toOrd → f x ≈ (fc a).toOrd) : reflects (.ord ==> .ord) f fc :=
  fun x a hx => ⟨h x a hx.1, trivial⟩

/-- Rocq: `Countable.fixOrd_correct`. -/
theorem fixOrd_correct (f : Ordinal.{0} → Ordinal.{0}) (fc : CountableOrd → CountableOrd)
    (hf : ∀ x a, x ≈ a.toOrd → f x ≈ (fc a).toOrd) (x : Ordinal.{0}) (a : CountableOrd)
    (hx : x ≈ a.toOrd) : fixOrd f x ≈ (cfixOrd fc a).toOrd :=
  (rapp (rapp cfixOrd_reflects (reflects_fn f fc hf)) (⟨hx, trivial⟩ : reflects .ord x a)).1

theorem COption.all_some {P : CountableOrd → Prop} {o : COption} {y : CountableOrd}
    (h : COption.All P o) (e : o = .some y) : P y := by
  subst e; exact h

/-! ### Enumerating fixpoints -/

mutual
/-- Rocq: `Countable.cenum`. -/
def cenum (fc : CountableOrd → CountableOrd) : CountableOrd → CountableOrd
  | cord g => cfixOrd fc (cord fun n => cenumOpt fc (g n))

/-- `cenum` on an optional child. -/
def cenumOpt (fc : CountableOrd → CountableOrd) : COption → COption
  | .none => .none
  | .some y => .some (cenum fc y)
end

/-- Rocq: `Countable.cenum_correct`. -/
theorem cenum_correct (f : Ordinal.{0} → Ordinal.{0}) (fc : CountableOrd → CountableOrd)
    (hf : ∀ x a, x ≈ a.toOrd → f x ≈ (fc a).toOrd) :
    ∀ x : CountableOrd, enumFixpoints f x.toOrd ≈ (cenum fc x).toOrd := by
  intro x
  induction x using CountableOrd.ind with
  | h g ih =>
    rw [enumFixpoints_unfold]
    refine fixOrd_correct f fc hf _ (cord fun n => cenumOpt fc (g n)) ?_
    refine strict_sup_children_gen (cord g) (enumFixpoints f) (cenumOpt fc) (cenum fc)
      (fun _ => rfl) rfl ?_
    intro n y' hy
    exact COption.all_some (ih n) hy

/-! ### The Veblen hierarchy

As for `veblen`, the nested recursion of the Rocq definition is split: the
recursion on the argument is `cveblenInner`, parameterised by the outer
recursive calls `outer n = cveblen fc a` for the `n`-th child `a` of the index. -/

mutual
/-- The recursion of `cveblen` on its argument. -/
def cveblenInner (fc : CountableOrd → CountableOrd) (g : Nat → COption)
    (outer : Nat → CountableOrd → CountableOrd) : CountableOrd → CountableOrd
  | cord h =>
    club (fc (cord h))
      (csup fun n => (g n).orZero fun _ =>
        cfixOrd (outer n) (cord fun k => cveblenInnerOpt fc g outer (h k)))

/-- `cveblenInner` on an optional child. -/
def cveblenInnerOpt (fc : CountableOrd → CountableOrd) (g : Nat → COption)
    (outer : Nat → CountableOrd → CountableOrd) : COption → COption
  | .none => .none
  | .some y => .some (cveblenInner fc g outer y)
end

mutual
/-- Rocq: `Countable.cveblen`. -/
def cveblen (fc : CountableOrd → CountableOrd) : CountableOrd → CountableOrd → CountableOrd
  | cord g => cveblenInner fc g fun n => cveblenOpt fc (g n)

/-- `cveblen` at an optional index: the zero function if it is missing. -/
def cveblenOpt (fc : CountableOrd → CountableOrd) : COption → CountableOrd → CountableOrd
  | .none => fun _ => czero
  | .some a => cveblen fc a
end

/-- Rocq: `Countable.cveblen_unfold`. -/
theorem cveblen_unfold (fc : CountableOrd → CountableOrd) (g h : Nat → COption) :
    cveblen fc (cord g) (cord h) =
      club (fc (cord h))
        (csup fun n => (g n).orZero fun _ =>
          cfixOrd (cveblenOpt fc (g n))
            (cord fun k => cveblenInnerOpt fc g (fun n => cveblenOpt fc (g n)) (h k))) :=
  rfl

section veblenCorrect

variable (f : Ordinal.{0} → Ordinal.{0}) (fc : CountableOrd → CountableOrd)

/-- Rocq: `Countable.veblen_proper`. -/
theorem veblen_proper (hmono : ∀ x y, x ≤ y → f x ≤ f y) {b b' x x' : Ordinal.{0}}
    (hb : b ≈ b') (hx : x ≈ x') : veblen f b x ≈ veblen f b' x' :=
  equiv_intro
    (le_trans (veblen_monotone hmono b x x' hx.le) (veblen_monotone_first hmono b' b x' hb.le))
    (le_trans (veblen_monotone hmono b' x' x hx.ge) (veblen_monotone_first hmono b b' x hb.ge))

/-- Rocq: `Countable.cveblen_correct`. -/
theorem cveblen_correct (hmono : ∀ x y, x ≤ y → f x ≤ f y)
    (hf : ∀ x a, x ≈ a.toOrd → f x ≈ (fc a).toOrd) :
    ∀ b y : CountableOrd, veblen f b.toOrd y.toOrd ≈ (cveblen fc b y).toOrd := by
  intro b
  induction b using CountableOrd.ind with
  | h g ihg =>
    intro y
    induction y using CountableOrd.ind with
    | h h ihh =>
      rw [veblen_unroll f (cord g).toOrd (cord h).toOrd, cveblen_unfold]
      refine equiv_trans ?_ (club_correct _ _)
      have hbase : strictSup (fun x : (cord h).toOrd.Carrier => veblen f (cord g).toOrd ((cord h).toOrd x))
          ≈ (cord fun k => cveblenInnerOpt fc g (fun n => cveblenOpt fc (g n)) (h k)).toOrd := by
        refine strict_sup_children_gen (cord h) (veblen f (cord g).toOrd)
          (cveblenInnerOpt fc g (fun n => cveblenOpt fc (g n)))
          (cveblenInner fc g (fun n => cveblenOpt fc (g n))) (fun _ => rfl) rfl ?_
        intro k y' hy
        exact COption.all_some (ihh k) hy
      refine lub_congr (hf _ _ (equiv_refl _)) ?_
      refine sup_children_gen g
        (fun α => fixOrd (veblen f α) (strictSup fun x : (cord h).toOrd.Carrier =>
          veblen f (cord g).toOrd ((cord h).toOrd x))) _ ?_ ?_
      · intro n a' hn
        have ha : ∀ y, veblen f a'.toOrd y.toOrd ≈ (cveblen fc a' y).toOrd :=
          COption.all_some (ihg n) hn
        show _ ≈ ((g n).orZero fun _ => cfixOrd (cveblenOpt fc (g n)) _).toOrd
        rw [hn]
        refine fixOrd_correct (veblen f a'.toOrd) (cveblen fc a') ?_ _ _ hbase
        intro x xc hx
        exact equiv_trans (veblen_proper f hmono (equiv_refl _) hx) (ha xc)
      · intro n hn
        rw [hn]
        rfl

end veblenCorrect

/-! ### Instances: `ω ^ x`, `ε`, `φ` and `Γ` -/

/-- Rocq: `Countable.cpowOmega`. -/
def cpowOmega (a : CountableOrd) : CountableOrd := cexp comega a

/-- Rocq: `Countable.cpowOmega_correct`. -/
theorem cpowOmega_correct (x : Ordinal.{0}) (a : CountableOrd) (hx : x ≈ a.toOrd) :
    powOmega x ≈ (cpowOmega a).toOrd :=
  (rapp (rapp reflects_cexp reflects_comega) (⟨hx, trivial⟩ : reflects .ord x a)).1

/-- Rocq: `Countable.cε`. -/
def cε (x : CountableOrd) : CountableOrd := cenum cpowOmega x

/-- Rocq: `Countable.cε_correct`. -/
theorem cε_correct (x : CountableOrd) : ε x.toOrd ≈ (cε x).toOrd :=
  cenum_correct powOmega cpowOmega cpowOmega_correct x

/-- The tree operation `cε` denotes `ε` on every argument, not only on trees:
`ε` respects `≈`. Rocq: `Countable.reflects_cε`. -/
theorem reflects_cε : reflects (.ord ==> .ord) ε cε :=
  reflects_fn ε cε fun _ a hx =>
    equiv_trans (equiv_intro (ε_monotone hx.le) (ε_monotone hx.ge)) (cε_correct a)

/-- The least ε-number. Rocq: `Countable.cε₀`. -/
def cε₀ : CountableOrd := cε czero

/-- Rocq: `Countable.cε₀_correct`. -/
theorem cε₀_correct : ε 0 ≈ cε₀.toOrd :=
  (rapp reflects_cε reflects_czero).1

/-- Rocq: `Countable.cφ`. -/
def cφ (a : CountableOrd) : CountableOrd → CountableOrd := cveblen cpowOmega a

/-- Rocq: `Countable.cφ_correct`. -/
theorem cφ_correct (a x : CountableOrd) :
    veblen powOmega a.toOrd x.toOrd ≈ (cφ a x).toOrd :=
  cveblen_correct powOmega cpowOmega (fun _ _ h => powOmega_monotone h) cpowOmega_correct a x

/-- Rocq: `Countable.cΓ`. -/
def cΓ (x : CountableOrd) : CountableOrd := cenum (fun a => cφ a czero) x

/-- Rocq: `Countable.cΓ_correct`. -/
theorem cΓ_correct (x : CountableOrd) : Γ x.toOrd ≈ (cΓ x).toOrd :=
  cenum_correct (fun b => veblen powOmega b 0) (fun a => cφ a czero)
    (fun _ a hy => equiv_trans
      (veblen_proper powOmega (fun _ _ h => powOmega_monotone h) hy reflects_czero.1)
      (cφ_correct a czero)) x

/-- Rocq: `Countable.cΓ₀`. -/
def cΓ₀ : CountableOrd := cΓ czero

/-- Rocq: `Countable.cΓ₀_correct`. -/
theorem cΓ₀_correct : Γ 0 ≈ cΓ₀.toOrd :=
  equiv_trans (equiv_intro (Γ_monotone reflects_czero.1.le) (Γ_monotone reflects_czero.1.ge))
    (cΓ_correct czero)

/-! ### Schütte's column function

`schutteColumn f β α x` recurses on three ordinals at once, and changes the
base function `f` in its recursive calls. The tree version follows the same
recursion: the two `sup`s over the children of `β` and `α` become nested
`csup`s, and the base of the inner fixpoint is the previous values at the
children of `x`. As for `schutteColumn`, the nested `fix`es of the Rocq
definition are separate functions, parameterised by the outer recursive
calls: `ccolX` recurses on `x`, `ccolA` on `α`, and `ccol` on `β`. -/

mutual
/-- The innermost recursion of `ccol`, on `x`. -/
def ccolX (fc : CountableOrd → CountableOrd) (gb : Nat → COption)
    (outer : Nat → (CountableOrd → CountableOrd) → CountableOrd → CountableOrd → CountableOrd)
    (a : CountableOrd) (ga : Nat → COption) (innerA : Nat → CountableOrd → CountableOrd) :
    CountableOrd → CountableOrd
  | cord hx =>
    club (fc (cadd a (cord hx)))
      (csup fun n => (gb n).orZero fun _ => csup fun m => (ga m).orZero fun _ =>
        cfixOrd (fun d => outer n (innerA m) d czero)
          (cord fun k => ccolXOpt fc gb outer a ga innerA (hx k)))

/-- `ccolX` on an optional child. -/
def ccolXOpt (fc : CountableOrd → CountableOrd) (gb : Nat → COption)
    (outer : Nat → (CountableOrd → CountableOrd) → CountableOrd → CountableOrd → CountableOrd)
    (a : CountableOrd) (ga : Nat → COption) (innerA : Nat → CountableOrd → CountableOrd) :
    COption → COption
  | .none => .none
  | .some y => .some (ccolX fc gb outer a ga innerA y)
end

mutual
/-- The middle recursion of `ccol`, on `α`. -/
def ccolA (fc : CountableOrd → CountableOrd) (gb : Nat → COption)
    (outer : Nat → (CountableOrd → CountableOrd) → CountableOrd → CountableOrd → CountableOrd) :
    CountableOrd → CountableOrd → CountableOrd
  | cord ga => ccolX fc gb outer (cord ga) ga fun m => ccolAOpt fc gb outer (ga m)

/-- `ccolA` at an optional `α`: the zero function if it is missing. -/
def ccolAOpt (fc : CountableOrd → CountableOrd) (gb : Nat → COption)
    (outer : Nat → (CountableOrd → CountableOrd) → CountableOrd → CountableOrd → CountableOrd) :
    COption → CountableOrd → CountableOrd
  | .none => fun _ => czero
  | .some a => ccolA fc gb outer a
end

mutual
/-- Rocq: `Countable.ccol`. -/
def ccol : (CountableOrd → CountableOrd) → CountableOrd → CountableOrd → CountableOrd →
    CountableOrd
  | fc, cord gb => ccolA fc gb fun n g => ccolOpt g (gb n)

/-- `ccol` at an optional `β`: the zero function if it is missing. -/
def ccolOpt : (CountableOrd → CountableOrd) → COption → CountableOrd → CountableOrd →
    CountableOrd
  | _, .none => fun _ _ => czero
  | fc, .some b => ccol fc b
end

/-- The outer recursive calls of `ccol`: `ccolOuter gb n g = ccol g (gb n)`. -/
def ccolOuter (gb : Nat → COption) :
    Nat → (CountableOrd → CountableOrd) → CountableOrd → CountableOrd → CountableOrd :=
  fun n g => ccolOpt g (gb n)

/-- The middle recursive calls of `ccol`. -/
def ccolInnerA (fc : CountableOrd → CountableOrd) (gb ga : Nat → COption) :
    Nat → CountableOrd → CountableOrd :=
  fun m => ccolAOpt fc gb (ccolOuter gb) (ga m)

/-- The base of the inner fixpoint of `ccol`: the values at the children of `x`. -/
def ccolBase (fc : CountableOrd → CountableOrd) (gb ga hx : Nat → COption) : CountableOrd :=
  cord fun k => ccolXOpt fc gb (ccolOuter gb) (cord ga) ga (ccolInnerA fc gb ga) (hx k)

/-- Rocq: `Countable.ccol_unfold`. -/
theorem ccol_unfold (fc : CountableOrd → CountableOrd) (gb ga hx : Nat → COption) :
    ccol fc (cord gb) (cord ga) (cord hx) =
      club (fc (cadd (cord ga) (cord hx)))
        (csup fun n => (gb n).orZero fun _ => csup fun m => (ga m).orZero fun _ =>
          cfixOrd (fun d => ccolOuter gb n (ccolInnerA fc gb ga m) d czero)
            (ccolBase fc gb ga hx)) :=
  rfl

/-- Rocq: `Countable.cadd_correct`. -/
theorem cadd_correct (a x : CountableOrd) : a.toOrd + x.toOrd ≈ (cadd a x).toOrd :=
  (rapp (rapp reflects_cadd (⟨equiv_refl _, trivial⟩ : reflects .ord a.toOrd a))
    (⟨equiv_refl _, trivial⟩ : reflects .ord x.toOrd x)).1

/-- Rocq: `Countable.ccol_correct`. -/
theorem ccol_correct : ∀ b : CountableOrd, ∀ (f : Ordinal.{0} → Ordinal.{0})
    (fc : CountableOrd → CountableOrd),
    (∀ x y, x ≤ y → f x ≤ f y) → (∀ x a, x ≈ a.toOrd → f x ≈ (fc a).toOrd) →
    ∀ a x : CountableOrd,
      schutteColumn f b.toOrd a.toOrd x.toOrd ≈ (ccol fc b a x).toOrd := by
  intro b
  induction b using CountableOrd.ind with
  | h gb ihb =>
    intro f fc hmono hf a
    induction a using CountableOrd.ind with
    | h ga iha =>
      intro x
      induction x using CountableOrd.ind with
      | h hx ihx =>
        rw [schutte_column_unroll f (cord gb).toOrd (cord ga).toOrd (cord hx).toOrd, ccol_unfold]
        refine equiv_trans ?_ (club_correct _ _)
        refine lub_congr (hf _ _ (cadd_correct _ _)) ?_
        have hbase : strictSup (fun i : (cord hx).toOrd.Carrier =>
              schutteColumn f (cord gb).toOrd (cord ga).toOrd ((cord hx).toOrd i)) ≈
            (ccolBase fc gb ga hx).toOrd := by
          refine strict_sup_children_gen (cord hx) (schutteColumn f (cord gb).toOrd (cord ga).toOrd)
            (ccolXOpt fc gb (ccolOuter gb) (cord ga) ga (ccolInnerA fc gb ga))
            (ccolX fc gb (ccolOuter gb) (cord ga) ga (ccolInnerA fc gb ga)) (fun _ => rfl) rfl ?_
          intro k x' hk
          exact COption.all_some (ihx k) hk
        refine sup_children_gen gb
          (fun β' => sup fun a : (cord ga).toOrd.Carrier =>
            fixOrd (fun δ => schutteColumn
              (schutteColumn f (cord gb).toOrd ((cord ga).toOrd a)) β' δ 0)
              (strictSup fun i : (cord hx).toOrd.Carrier =>
                schutteColumn f (cord gb).toOrd (cord ga).toOrd ((cord hx).toOrd i))) _ ?_ ?_
        · intro n b' hn
          have ihb' : ∀ (f : Ordinal.{0} → Ordinal.{0}) (fc : CountableOrd → CountableOrd),
              (∀ x y, x ≤ y → f x ≤ f y) → (∀ x a, x ≈ a.toOrd → f x ≈ (fc a).toOrd) →
              ∀ a x : CountableOrd,
                schutteColumn f b'.toOrd a.toOrd x.toOrd ≈ (ccol fc b' a x).toOrd :=
            COption.all_some (ihb n) hn
          show _ ≈ ((gb n).orZero _).toOrd
          rw [hn]
          show _ ≈ (csup fun m => (ga m).orZero fun _ =>
            cfixOrd (fun d => ccolOuter gb n (ccolInnerA fc gb ga m) d czero)
              (ccolBase fc gb ga hx)).toOrd
          refine sup_children_gen ga
            (fun av => fixOrd (fun δ => schutteColumn
              (schutteColumn f (cord gb).toOrd av) b'.toOrd δ 0)
              (strictSup fun i : (cord hx).toOrd.Carrier =>
                schutteColumn f (cord gb).toOrd (cord ga).toOrd ((cord hx).toOrd i))) _ ?_ ?_
          · intro m a' hm
            have iha' : ∀ x, schutteColumn f (cord gb).toOrd a'.toOrd x.toOrd ≈
                (ccolA fc gb (ccolOuter gb) a' x).toOrd := COption.all_some (iha m) hm
            have e₁ : ccolInnerA fc gb ga m = ccolA fc gb (ccolOuter gb) a' := by
              show ccolAOpt fc gb (ccolOuter gb) (ga m) = _
              rw [hm]; rfl
            have e₂ : ∀ g, ccolOuter gb n g = ccol g b' := by
              intro g
              show ccolOpt g (gb n) = _
              rw [hn]; rfl
            show _ ≈ ((ga m).orZero _).toOrd
            rw [hm]
            have hmono' : ∀ x y, x ≤ y →
                schutteColumn f (cord gb).toOrd a'.toOrd x ≤
                  schutteColumn f (cord gb).toOrd a'.toOrd y :=
              fun x y hxy => schutte_column_monotone f _ _ _ _ _ hmono (le_refl _) hxy
            have hf' : ∀ x a, x ≈ a.toOrd →
                schutteColumn f (cord gb).toOrd a'.toOrd x ≈
                  (ccolA fc gb (ccolOuter gb) a' a).toOrd := by
              intro x xc hx
              refine equiv_trans (equiv_intro ?_ ?_) (iha' xc)
              · exact schutte_column_monotone f _ _ _ _ _ hmono (le_refl _) hx.le
              · exact schutte_column_monotone f _ _ _ _ _ hmono (le_refl _) hx.ge
            show _ ≈ (cfixOrd (fun d => ccolOuter gb n (ccolInnerA fc gb ga m) d czero)
              (ccolBase fc gb ga hx)).toOrd
            rw [e₁, e₂]
            refine fixOrd_correct _ _ ?_ _ _ hbase
            intro d dc hd
            refine equiv_trans (equiv_intro ?_ ?_)
              (ihb' _ (ccolA fc gb (ccolOuter gb) a') hmono' hf' dc czero)
            · exact schutte_column_monotone _ _ _ _ _ _ hmono' hd.le reflects_czero.1.le
            · exact schutte_column_monotone _ _ _ _ _ _ hmono' hd.ge reflects_czero.1.ge
          · intro m hm
            rw [hm]
            rfl
        · intro n hn
          rw [hn]
          rfl

/-- The column function is monotone in all its arguments, so the theorem holds
for any ordinals equivalent to the trees. Rocq: `Countable.ccol_reflects`. -/
theorem ccol_reflects (f : Ordinal.{0} → Ordinal.{0}) (fc : CountableOrd → CountableOrd)
    (hmono : ∀ x y, x ≤ y → f x ≤ f y) (hf : ∀ x a, x ≈ a.toOrd → f x ≈ (fc a).toOrd)
    {β α x : Ordinal.{0}} {b a xc : CountableOrd}
    (hb : β ≈ b.toOrd) (ha : α ≈ a.toOrd) (hx : x ≈ xc.toOrd) :
    schutteColumn f β α x ≈ (ccol fc b a xc).toOrd :=
  equiv_trans
    (equiv_intro
      (schutte_column_monotone_full f f _ _ _ _ _ _ hmono hmono (fun _ => le_refl _)
        hb.le ha.le hx.le)
      (schutte_column_monotone_full f f _ _ _ _ _ _ hmono hmono (fun _ => le_refl _)
        hb.ge ha.ge hx.ge))
    (ccol_correct b f fc hmono hf a xc)

/-- Instances over `ω ^ x`: the generalised Veblen functions. Rocq: `Countable.cψ`. -/
def cψ (b : CountableOrd) : CountableOrd → CountableOrd → CountableOrd := ccol cpowOmega b

/-- Rocq: `Countable.cψ_correct`. -/
theorem cψ_correct (b a x : CountableOrd) :
    schutteColumn powOmega b.toOrd a.toOrd x.toOrd ≈ (cψ b a x).toOrd :=
  ccol_correct b powOmega cpowOmega (fun _ _ h => powOmega_monotone h) cpowOmega_correct a x

/-- The ternary Veblen function φ(ξ,0,x). Rocq: `Countable.cφ₃`. -/
def cφ₃ (a x : CountableOrd) : CountableOrd := cψ (cnat 2) a x

/-- Rocq: `Countable.cφ₃_correct`. -/
theorem cφ₃_correct (a x : CountableOrd) :
    schutteColumn powOmega (ofNat 2 : Ordinal.{0}) a.toOrd x.toOrd ≈ (cφ₃ a x).toOrd :=
  ccol_reflects powOmega cpowOmega (fun _ _ h => powOmega_monotone h) cpowOmega_correct
    (reflects_cnat 2).1 (equiv_refl _) (equiv_refl _)

/-! ### E-numbers, the small and the large Veblen ordinals

The E-numbers enumerate the fixpoints of `β ↦ schutteColumn f β 1 0`. The
large Veblen ordinal is the first of them, and the small Veblen ordinal is the
limit of the finite columns. -/

/-- Rocq: `Countable.cE`. -/
def cE (fc : CountableOrd → CountableOrd) (n : CountableOrd) : CountableOrd :=
  cenum (fun b => ccol fc b (csucc czero) czero) n

/-- Rocq: `Countable.ccol_one_zero`. -/
theorem ccol_one_zero (f : Ordinal.{0} → Ordinal.{0}) (fc : CountableOrd → CountableOrd)
    (hmono : ∀ x y, x ≤ y → f x ≤ f y) (hf : ∀ x a, x ≈ a.toOrd → f x ≈ (fc a).toOrd)
    (β : Ordinal.{0}) (b : CountableOrd) (hb : β ≈ b.toOrd) :
    schutteColumn f β 1 0 ≈ (ccol fc b (csucc czero) czero).toOrd :=
  ccol_reflects f fc hmono hf hb reflects_cone.1 reflects_czero.1

/-- Rocq: `Countable.cE_correct`. -/
theorem cE_correct (f : Ordinal.{0} → Ordinal.{0}) (fc : CountableOrd → CountableOrd)
    (hmono : ∀ x y, x ≤ y → f x ≤ f y) (hf : ∀ x a, x ≈ a.toOrd → f x ≈ (fc a).toOrd)
    (n : CountableOrd) : eNumber f n.toOrd ≈ (cE fc n).toOrd :=
  cenum_correct (fun β => schutteColumn f β 1 0) (fun b => ccol fc b (csucc czero) czero)
    (fun β b hb => ccol_one_zero f fc hmono hf β b hb) n

/-- Rocq: `Countable.cSVO`. -/
def cSVO : CountableOrd := ccol cpowOmega comega (csucc czero) czero

/-- Rocq: `Countable.cSVO_correct`. -/
theorem cSVO_correct : SmallVeblenOrdinal ≈ cSVO.toOrd :=
  ccol_reflects powOmega cpowOmega (fun _ _ h => powOmega_monotone h) cpowOmega_correct
    reflects_comega.1 reflects_cone.1 reflects_czero.1

/-- Rocq: `Countable.cLVO`. -/
def cLVO : CountableOrd := cfixOrd (fun b => ccol cpowOmega b (csucc czero) czero) czero

/-- Rocq: `Countable.cLVO_correct`. -/
theorem cLVO_correct : LargeVeblenOrdinal ≈ cLVO.toOrd :=
  fixOrd_correct (fun β => schutteColumn powOmega β 1 0) _
    (fun β b hb => ccol_one_zero powOmega cpowOmega (fun _ _ h => powOmega_monotone h)
      cpowOmega_correct β b hb) 0 czero reflects_czero.1

/-! ## The ordinal Ω

Ω is the least ordinal closed under countable suprema. The converse direction,
that Ω itself is closed, is regularity, which is where choice enters. -/

/-- Rocq: `Countable.countable_nonzero`. -/
theorem countable_nonzero : (0 : Ordinal.{0}) < Ω :=
  lt_intro (cord fun _ => .some czero) (zero_least _)

/-- Rocq: `Countable.countable_closed`. -/
theorem countable_closed (hc : FunctionalCountableChoice_on CountableOrd) :
    ∀ f : Nat → Ordinal.{0}, (∀ n, f n < Ω) → strictSup f < Ω := by
  intro f h
  obtain ⟨g, hg⟩ := hc (fun x y => f x ≤ y.toOrd) fun n => lt_elim (h n)
  refine lt_intro (cord fun n => .some (g n)) (le_intro fun n => ?_)
  exact lt_intro ⟨n, nofun⟩ (hg n)

/-- Rocq: `Countable.countable_closed_least`. -/
theorem countable_closed_least (z : Ordinal.{0}) (hz : 0 < z)
    (h : ∀ f : Nat → Ordinal.{0}, (∀ n, f n < z) → strictSup f < z) : Ω ≤ z := by
  refine le_intro fun c => ?_
  show c.toOrd < z
  induction c using CountableOrd.ind with
  | h f ih =>
    refine lt_of_le_of_lt (b := strictSup fun n => COption.toOrd (f n))
      (le_intro fun ⟨n, _⟩ => strict_sup_lt (fun n => COption.toOrd (f n)) n) ?_
    refine h _ fun n => ?_
    cases hfn : f n with
    | none => exact hz
    | some y =>
      have := COption.all_some (ih n) hfn
      exact this

/-! ## Regularity of Ω, and where choice enters

`countable_closed` says that a countable family of ordinals below Ω has its
limit below Ω. The proof needs countable choice, and the reason is visible in
the statement: "`f n < Ω`" is a proposition ("some tree bounds `f n`"), so to
build the single tree `cord fun n => some (g n)` bounding the whole family we
must choose a witness `g n` for every `n` at once.

If the family comes with its trees, no choice is needed. So regularity is
really the statement that every countable family of ordinals below Ω that is
given only semantically can be *presented* by trees. -/

/-- Rocq: `Countable.RegularΩ`. -/
def RegularΩ : Prop := ∀ f : Nat → Ordinal.{0}, (∀ n, f n < Ω) → strictSup f < Ω

/-- Rocq: `Countable.regularΩ_of_choice`. -/
theorem regularΩ_of_choice : FunctionalCountableChoice_on CountableOrd → RegularΩ :=
  countable_closed

/-- Rocq: `Countable.tree_lt_Ω`. -/
theorem tree_lt_Ω (a : CountableOrd) : a.toOrd < Ω := lt_intro a (le_refl _)

/-- Regularity, restated: every semantic countable family below Ω is bounded by
a tree. Rocq: `Countable.regularΩ_presents`. -/
theorem regularΩ_presents (hr : RegularΩ) (f : Nat → Ordinal.{0}) (hf : ∀ n, f n < Ω) :
    ∃ e : CountableOrd, ∀ n, f n < e.toOrd := by
  obtain ⟨e, he⟩ := lt_elim (hr f hf)
  exact ⟨e, fun n => lt_of_lt_of_le (strict_sup_lt f n) he⟩

/-- Presented families are bounded by trees with no choice.
Rocq: `Countable.presented_bound`. -/
theorem presented_bound (g : Nat → CountableOrd) (n : Nat) :
    (g n).toOrd < (cord fun n => .some (g n)).toOrd :=
  toOrd_child _ n _ rfl

/-- Rocq: `Countable.presented_closed`. -/
theorem presented_closed (f : Nat → Ordinal.{0}) (g : Nat → CountableOrd)
    (h : ∀ n, f n ≤ (g n).toOrd) : strictSup f < Ω :=
  lt_of_le_of_lt (le_intro fun n => lt_of_le_of_lt (h n) (presented_bound g n))
    (tree_lt_Ω (cord fun n => .some (g n)))

/-- No presented sequence is cofinal in Ω. This is the choice-free shadow of
regularity. Rocq: `Countable.presented_not_cofinal`. -/
theorem presented_not_cofinal (g : Nat → CountableOrd) :
    ¬ (Ω ≤ strictSup fun n => (g n).toOrd) := by
  intro h
  obtain ⟨n, hn⟩ := lt_elim (le_elim h (csucc (cord fun n => .some (g n))))
  have h₁ : (cord fun n => COption.some (g n)).toOrd < (csucc (cord fun n => .some (g n))).toOrd :=
    toOrd_child (csucc (cord fun n => .some (g n))) 0 _ rfl
  exact lt_irrefl _ (lt_trans (lt_of_lt_of_le h₁ hn) (presented_bound g n))

/-- The same dichotomy for fixpoints. A semantic function that maps the
countable ordinals to themselves has its fixpoints below Ω only if Ω is
regular; a function that is presented by an operation on trees needs nothing.
Rocq: `Countable.fixOrd_below_Ω`. -/
theorem fixOrd_below_Ω (hr : RegularΩ) (f : Ordinal.{0} → Ordinal.{0}) (x : Ordinal.{0})
    (hx : x < Ω) (hf : ∀ y, y < Ω → f y < Ω) : fixOrd f x < Ω := by
  have hit : ∀ n, iterF f x n < Ω := by
    intro n
    induction n with
    | zero => exact hx
    | succ n ih => exact hf _ ih
  refine lt_of_le_of_lt (sup_least fun ⟨n⟩ => le_of_lt (strict_sup_lt (fun n => iterF f x n) n)) ?_
  exact hr (fun n => iterF f x n) hit

/-- Rocq: `Countable.fixOrd_presented_below_Ω`. -/
theorem fixOrd_presented_below_Ω (f : Ordinal.{0} → Ordinal.{0}) (g : CountableOrd → CountableOrd)
    (x : Ordinal.{0}) (a : CountableOrd) (hfg : reflects (.ord ==> .ord) f g)
    (hxa : reflects .ord x a) : fixOrd f x < Ω :=
  lt_of_le_of_lt (rapp (rapp cfixOrd_reflects hfg) hxa).1.le (tree_lt_Ω _)

/-! ## Intersections of closed unbounded subsets of Ω

Classically, the intersection of countably many closed unbounded ("club")
subsets of ω₁ is club. The proof dovetails: starting from `a`, repeatedly step
to a larger element of `C n`, cycling through every `n` infinitely often, and
take the limit. Regularity of ω₁ is used to see that the limit is still below
ω₁, and choice is used to pick the steps.

We prove the theorem twice, to see where each ingredient is used.

* Presented clubs (on trees) come with a step function `nxt` that is a
  *function* on trees. The proof is choice-free and never mentions regularity:
  the limit of a sequence of trees is a tree.
* Semantic clubs (predicates on `Ordinal`) are only *known* to be unbounded
  below Ω, i.e. there are bigger elements, which is a proposition. The proof
  needs dependent choice for the steps, and regularity of Ω (itself a
  consequence of countable choice) for the limit. -/

/-! ### Dovetailing

Step `m` works on the club `(ofNat m).1`. The indices at which club `n` is used
are exactly `toNat (n, k)`, and they increase with `k`. -/

/-- Rocq: `Countable.slot`. -/
def slot (m : Nat) : Nat := (Pairing.ofNat m).1

/-- Rocq: `Countable.occ`. -/
def occ (n k : Nat) : Nat := Pairing.toNat (n, k) + 1

/-- Rocq: `Countable.slot_occ`. -/
theorem slot_occ (n k : Nat) : slot (Pairing.toNat (n, k)) = n := by
  unfold slot
  rw [Pairing.cancel_of_to]

/-- Rocq: `Countable.occ_lt`. -/
theorem occ_lt (n k : Nat) : occ n k ≤ Pairing.toNat (n, k + 1) :=
  Pairing.toNat_lt_succ_snd n k

/-- Rocq: `Countable.occ_ge`. -/
theorem occ_ge (n k : Nat) : k ≤ occ n k :=
  Nat.le_trans (Pairing.le_toNat_snd n k) (Nat.le_succ _)

/-! ### Presented clubs -/

/-- A presented club: a membership predicate on trees, with a step function
witnessing unboundedness. Rocq: `Countable.cclub`. -/
structure CClub where
  /-- Membership. Rocq: `cmem`. -/
  mem : CountableOrd → Prop
  /-- Membership respects `≈`. Rocq: `cmem_proper`. -/
  mem_proper : ∀ a b, a.toOrd ≈ b.toOrd → mem a → mem b
  /-- The step function. Rocq: `cnxt`. -/
  nxt : CountableOrd → CountableOrd
  /-- Rocq: `cnxt_gt`. -/
  nxt_gt : ∀ a, a.toOrd < (nxt a).toOrd
  /-- Rocq: `cnxt_mem`. -/
  nxt_mem : ∀ a, mem (nxt a)
  /-- Closure under limits of increasing sequences. Rocq: `cclosed`. -/
  closed : ∀ g : Nat → CountableOrd, (∀ n, mem (g n)) →
    (∀ n, (g n).toOrd < (g (n + 1)).toOrd) → mem (csup g)

/-- Rocq: `Countable.csup_le`. -/
theorem csup_le (f g : Nat → CountableOrd)
    (h : ∀ k, ∃ j, (f k).toOrd ≤ (g j).toOrd) : (csup f).toOrd ≤ (csup g).toOrd := by
  refine le_trans (csup_correct f).ge (le_trans (sup_least fun k => ?_) (csup_correct g).le)
  obtain ⟨j, hj⟩ := h k
  exact le_trans hj (sup_le (fun i => (g i).toOrd) j)

section Intersection

variable (C : Nat → CClub) (a : CountableOrd)

/-- The dovetailed sequence. Rocq: `Countable.dove`. -/
def dove : Nat → CountableOrd
  | 0 => a
  | m + 1 => (C (slot m)).nxt (dove m)

/-- Rocq: `Countable.dove_incr`. -/
theorem dove_incr (m : Nat) : (dove C a m).toOrd < (dove C a (m + 1)).toOrd :=
  (C (slot m)).nxt_gt _

/-- Rocq: `Countable.dove_mono`. -/
theorem dove_mono {m m' : Nat} (h : m ≤ m') : (dove C a m).toOrd ≤ (dove C a m').toOrd := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => exact le_trans ih (le_of_lt (dove_incr C a _))

/-- Rocq: `Countable.dove_lt`. -/
theorem dove_lt {m m' : Nat} (h : m < m') : (dove C a m).toOrd < (dove C a m').toOrd :=
  lt_of_lt_of_le (dove_incr C a m) (dove_mono C a h)

/-- Rocq: `Countable.dlim`. -/
def dlim : CountableOrd := csup (dove C a)

/-- Rocq: `Countable.dlim_gt`. -/
theorem dlim_gt : a.toOrd < (dlim C a).toOrd :=
  lt_of_lt_of_le (dove_incr C a 0)
    (le_trans (sup_le (fun i => (dove C a i).toOrd) 1) (csup_correct (dove C a)).le)

/-- Rocq: `Countable.dlim_mem`. -/
theorem dlim_mem (n : Nat) : (C n).mem (dlim C a) := by
  have ht : ∀ k, (C n).mem (dove C a (occ n k)) := by
    intro k
    show (C n).mem ((C (slot (Pairing.toNat (n, k)))).nxt (dove C a (Pairing.toNat (n, k))))
    rw [slot_occ]
    exact (C n).nxt_mem _
  have hinc : ∀ k, (dove C a (occ n k)).toOrd < (dove C a (occ n (k + 1))).toOrd := by
    intro k
    exact dove_lt C a (Nat.lt_of_le_of_lt (occ_lt n k) (Nat.lt_succ_self _))
  refine (C n).mem_proper (csup fun k => dove C a (occ n k)) _ ?_
    ((C n).closed _ ht hinc)
  exact equiv_intro (csup_le _ _ fun k => ⟨occ n k, le_refl _⟩)
    (csup_le _ _ fun k => ⟨k, dove_mono C a (occ_ge n k)⟩)

end Intersection

/-- The intersection of countably many presented clubs. Rocq: `Countable.cinter`. -/
def cinter (C : Nat → CClub) : CClub where
  mem a := ∀ n, (C n).mem a
  mem_proper a b e h n := (C n).mem_proper a b e (h n)
  nxt a := dlim C a
  nxt_gt a := dlim_gt C a
  nxt_mem a n := dlim_mem C a n
  closed g hg hinc n := (C n).closed g (fun k => hg k n) hinc

/-- The members of the intersection are exactly the common members.
Rocq: `Countable.cinter_mem`. -/
theorem cinter_mem (C : Nat → CClub) (a : CountableOrd) :
    (cinter C).mem a ↔ ∀ n, (C n).mem a :=
  Iff.rfl

/-! ### Semantic clubs

A semantic club is a predicate on `Ordinal`, closed under limits of increasing
sequences below Ω, and unbounded below Ω. Unboundedness is only a proposition,
and the dovetailing needs a *sequence* of choices, each depending on the last,
so we assume dependent choice. The state is restricted to ordinals below Ω so
that the relation to choose along is total without any case analysis on
`y < Ω`.

Lean has no universe cumulativity, so the dependent choice is the instance for
`Type 1` (the state type contains `Ordinal.{0} : Type 1`), and countable choice
for `CountableOrd` is derived from it through `ULift`. -/

/-- Rocq: `Countable.SProper`. -/
def SProper (C : Ordinal.{0} → Prop) : Prop := ∀ x y, x ≈ y → C x → C y

/-- Rocq: `Countable.SUnb`. -/
def SUnb (C : Ordinal.{0} → Prop) : Prop := ∀ x, x < Ω → ∃ y, y < Ω ∧ C y ∧ x < y

/-- Rocq: `Countable.SClosed`. -/
def SClosed (C : Ordinal.{0} → Prop) : Prop :=
  ∀ s : Nat → Ordinal.{0}, (∀ n, s n < Ω) → (∀ n, C (s n)) → (∀ n, s n < s (n + 1)) → C (strictSup s)

/-- Rocq: `Countable.SClub`. -/
def SClub (C : Ordinal.{0} → Prop) : Prop := SProper C ∧ SUnb C ∧ SClosed C

/-- Rocq: `Countable.seq_mono`. -/
theorem seq_mono (y : Nat → Ordinal.{0}) (h : ∀ k, y k < y (k + 1)) {m m' : Nat}
    (hm : m ≤ m') : y m ≤ y m' := by
  induction hm with
  | refl => exact le_refl _
  | step _ ih => exact le_trans ih (le_of_lt (h _))

/-- Rocq: `Countable.seq_lt`. -/
theorem seq_lt (y : Nat → Ordinal.{0}) (h : ∀ k, y k < y (k + 1)) {m m' : Nat}
    (hm : m < m') : y m < y m' :=
  lt_of_lt_of_le (h m) (seq_mono y h hm)

/-- The intersection of countably many semantic clubs is a club, from dependent
choice. Rocq: `Countable.sclub_inter`. -/
theorem sclub_inter (dc : FunctionalDependentChoice.{1}) (C : Nat → Ordinal.{0} → Prop)
    (hC : ∀ n, SClub (C n)) : SClub fun x => ∀ n, C n x := by
  have hR : RegularΩ :=
    regularΩ_of_choice (FunctionalDependentChoice_on.countable.{0, 1} (dc _))
  refine ⟨fun x y e h n => (hC n).1 x y e (h n), ?_, ?_⟩
  · intro x hx
    let A : Type 1 := {p : Nat × Ordinal.{0} // p.2 < Ω}
    let R : A → A → Prop := fun p q =>
      q.1.1 = p.1.1 + 1 ∧ C (slot p.1.1) q.1.2 ∧ p.1.2 < q.1.2
    have htot : ∀ p : A, ∃ q : A, R p q := by
      intro ⟨⟨m, y⟩, hy⟩
      obtain ⟨y', hy', cy', lt⟩ := (hC (slot m)).2.1 y hy
      exact ⟨⟨(m + 1, y'), hy'⟩, rfl, cy', lt⟩
    obtain ⟨f, hf0, hfs⟩ := dc A R htot ⟨(0, x), hx⟩
    have hfst : ∀ k, (f k).1.1 = k := by
      intro k
      induction k with
      | zero => rw [hf0]
      | succ k ih => rw [(hfs k).1, ih]
    have hlt : ∀ k, (f k).1.2 < Ω := fun k => (f k).2
    have hinc : ∀ k, (f k).1.2 < (f (k + 1)).1.2 := fun k => (hfs k).2.2
    have hmem : ∀ k, C (slot k) (f (k + 1)).1.2 := by
      intro k
      have h := (hfs k).2.1
      rw [hfst k] at h
      exact h
    have hy0 : (f 0).1.2 = x := by rw [hf0]
    refine ⟨strictSup fun k => (f k).1.2, hR _ hlt, ?_, ?_⟩
    · intro n
      have ht : ∀ k, C n (f (occ n k)).1.2 := by
        intro k
        have h := hmem (Pairing.toNat (n, k))
        rw [slot_occ] at h
        exact h
      have htinc : ∀ k, (f (occ n k)).1.2 < (f (occ n (k + 1))).1.2 := by
        intro k
        exact seq_lt (fun k => (f k).1.2) hinc
          (Nat.lt_of_le_of_lt (occ_lt n k) (Nat.lt_succ_self _))
      have hteq : (strictSup fun k => (f (occ n k)).1.2) ≈ strictSup fun k => (f k).1.2 := by
        refine equiv_intro (le_intro fun k => ?_) (le_intro fun k => ?_)
        · exact index_lt (strictSup fun k => (f k).1.2) (occ n k)
        · exact lt_of_le_of_lt (seq_mono (fun k => (f k).1.2) hinc (occ_ge n k))
            (index_lt (strictSup fun k => (f (occ n k)).1.2) k)
      exact (hC n).1 _ _ hteq ((hC n).2.2 _ (fun k => hlt _) ht htinc)
    · rw [← hy0]
      exact lt_trans (hinc 0) (index_lt (strictSup fun k => (f k).1.2) (1 : Nat))
  · intro s hs hmem hinc n
    exact (hC n).2.2 s hs (fun k => hmem k n) hinc

end ConstructiveOrdinals.Countable
