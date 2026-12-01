import ConstructiveOrdinals.Prelude.Nat

/-!
# The Cantor pairing function and parity

`Countable.lean` dovetails countably many sequences along the Cantor pairing
function. Rocq takes it from the standard library (`Stdlib.Arith.Cantor`); this
file defines it again, with the lemmas the port needs, axiom-free.

It also has the facts about division and remainder by 2 that the interleaving
of two sequences needs, in terms of the repeated-subtraction `Nat.div` and
`Nat.mod` of `Prelude/Nat.lean`.
-/

namespace ConstructiveOrdinals.Pairing

/-- The `n`-th triangular number. -/
def tri : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) + tri n

/-- The Cantor pairing function. Rocq standard library: Cantor.to_nat. -/
def toNat (p : Nat × Nat) : Nat := p.2 + tri (p.2 + p.1)

/-- The step from one pair to the next along the diagonals. -/
def step : Nat × Nat → Nat × Nat
  | (0, y) => (y + 1, 0)
  | (x + 1, y) => (x, y + 1)

/-- The inverse of the Cantor pairing function. Rocq standard library: Cantor.of_nat. -/
def ofNat : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 => step (ofNat n)

theorem toNat_succ_snd (x y : Nat) : toNat (x, y + 1) = toNat (x + 1, y) + 1 := by
  show (y + 1) + tri (y + 1 + x) = (y + tri (y + (x + 1))) + 1
  rw [_root_.Nat.add_right_comm y 1 x, _root_.Nat.succ_add]
  rfl

theorem toNat_zero_snd (x : Nat) : toNat (x, 0) = tri x := by
  show 0 + tri (0 + x) = tri x
  rw [_root_.Nat.zero_add, _root_.Nat.zero_add]

theorem toNat_succ_zero (s : Nat) : toNat (s + 1, 0) = toNat (0, s) + 1 := by
  rw [toNat_zero_snd]
  show (s + 1) + tri s = (s + tri (s + 0)) + 1
  rw [_root_.Nat.succ_add]
  rfl

private theorem cancel_aux : ∀ (y x z : Nat), x + y = z →
    ofNat (toNat (z, 0)) = (z, 0) → ofNat (toNat (x, y)) = (x, y)
  | 0, x, z, h, hz => by
    have hx : x = z := h
    subst hx
    exact hz
  | y + 1, x, z, h, hz => by
    have h' : x + 1 + y = z := by
      rw [_root_.Nat.add_right_comm x 1 y]
      exact h
    have ih := cancel_aux y (x + 1) z h' hz
    rw [toNat_succ_snd]
    show step (ofNat (toNat (x + 1, y))) = (x, y + 1)
    rw [ih]
    rfl

private theorem cancel_diag : ∀ s : Nat, ofNat (toNat (s, 0)) = (s, 0)
  | 0 => rfl
  | s + 1 => by
    rw [toNat_succ_zero]
    show step (ofNat (toNat (0, s))) = (s + 1, 0)
    have h := cancel_aux s 0 s (_root_.Nat.zero_add s) (cancel_diag s)
    rw [h]
    rfl

/-- Rocq standard library: Cantor.cancel_of_to. -/
theorem cancel_of_to (p : Nat × Nat) : ofNat (toNat p) = p := by
  obtain ⟨x, y⟩ := p
  exact cancel_aux y x (x + y) rfl (cancel_diag (x + y))

theorem tri_le_succ (s : Nat) : tri s ≤ tri (s + 1) :=
  _root_.Nat.le_add_left _ _

/-- The pairing function is strictly increasing in the second component. -/
theorem toNat_lt_succ_snd (n k : Nat) : toNat (n, k) < toNat (n, k + 1) := by
  rw [toNat_succ_snd]
  refine _root_.Nat.succ_le_succ ?_
  show k + tri (k + n) ≤ k + tri (k + (n + 1))
  exact _root_.Nat.add_le_add_left (tri_le_succ (k + n)) k

theorem le_toNat_snd (n k : Nat) : k ≤ toNat (n, k) :=
  _root_.Nat.le_add_right _ _

end ConstructiveOrdinals.Pairing

namespace ConstructiveOrdinals.Nat

theorem div_mod_unique_aux {b q q' r r' : Nat} (hr : r < b)
    (h : q * b + r = q' * b + r') (hq : q < q') : False := by
  have h₁ : (q + 1) * b ≤ q' * b := _root_.Nat.mul_le_mul_right b hq
  have h₂ : (q + 1) * b = q * b + b := by
    rw [Nat.add_mul, _root_.Nat.one_mul]
  have h₃ : q' * b ≤ q' * b + r' := _root_.Nat.le_add_right _ _
  have h₄ : q * b + b ≤ q * b + r := by
    rw [h₂] at h₁
    rw [h]
    exact _root_.Nat.le_trans h₁ h₃
  exact _root_.Nat.not_lt_of_le h₄ (_root_.Nat.add_lt_add_left hr (q * b))

/-- Uniqueness of quotient and remainder. -/
theorem div_mod_unique {b q q' r r' : Nat} (hr : r < b) (hr' : r' < b)
    (h : q * b + r = q' * b + r') : q = q' ∧ r = r' := by
  have hq : q = q' := by
    cases _root_.Nat.lt_trichotomy q q' with
    | inl hlt => exact (div_mod_unique_aux hr h hlt).elim
    | inr h' =>
      cases h' with
      | inl heq => exact heq
      | inr hgt => exact (div_mod_unique_aux hr' h.symm hgt).elim
  subst hq
  exact ⟨rfl, Nat.add_left_cancel h⟩

private theorem two_pos : 0 < 2 := _root_.Nat.succ_pos 1

theorem mod_two_double (n : Nat) : mod (2 * n) 2 = 0 :=
  (div_mod_unique (mod_lt (2 * n) two_pos) (_root_.Nat.succ_pos 1)
    (q := div (2 * n) 2) (q' := n) (r' := 0)
    (by rw [div_add_mod (2 * n) two_pos, _root_.Nat.mul_comm n 2]; rfl)).2

theorem div_two_double (n : Nat) : div (2 * n) 2 = n :=
  (div_mod_unique (mod_lt (2 * n) two_pos) (_root_.Nat.succ_pos 1)
    (q := div (2 * n) 2) (q' := n) (r' := 0)
    (by rw [div_add_mod (2 * n) two_pos, _root_.Nat.mul_comm n 2]; rfl)).1

theorem mod_two_double_succ (n : Nat) : mod (2 * n + 1) 2 = 1 :=
  (div_mod_unique (mod_lt (2 * n + 1) two_pos) (_root_.Nat.lt_succ_self 1)
    (q := div (2 * n + 1) 2) (q' := n) (r' := 1)
    (by rw [div_add_mod (2 * n + 1) two_pos, _root_.Nat.mul_comm n 2])).2

theorem div_two_double_succ (n : Nat) : div (2 * n + 1) 2 = n :=
  (div_mod_unique (mod_lt (2 * n + 1) two_pos) (_root_.Nat.lt_succ_self 1)
    (q := div (2 * n + 1) 2) (q' := n) (r' := 1)
    (by rw [div_add_mod (2 * n + 1) two_pos, _root_.Nat.mul_comm n 2])).1

end ConstructiveOrdinals.Nat
