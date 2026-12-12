import Mathlib.Data.Nat.ModEq
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Max

/-! Basic arithmetic of digit sums for a fixed base and digit weight. -/

namespace Orbit

/-- Only the values of `f` on digits below `b` are used. -/
structure Rule where
  b : ℕ
  f : ℕ → ℕ
  base : 2 ≤ b
  zero : f 0 = 0
  one : f 1 = 1
  top : 0 < f (b - 1)

namespace Rule

variable (R : Rule)

/-- Sum of the weights of the base-`b` digits, starting at the units digit. -/
noncomputable def S (n : ℕ) : ℕ :=
  if _h : n = 0 then 0 else R.f (n % R.b) + S (n / R.b)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero _h) R.base

@[simp] theorem S_zero : R.S 0 = 0 := by
  rw [S, dif_pos rfl]

theorem S_eq (n : ℕ) : R.S n = R.f (n % R.b) + R.S (n / R.b) := by
  by_cases h : n = 0
  · simp [h, R.zero]
  · rw [S, dif_neg h]

theorem S_digit {d : ℕ} (hd : d < R.b) : R.S d = R.f d := by
  rw [R.S_eq, Nat.mod_eq_of_lt hd, Nat.div_eq_of_lt hd, R.S_zero, add_zero]

@[simp] theorem S_one : R.S 1 = 1 := by
  rw [R.S_digit R.base, R.one]

theorem base_pos : 0 < R.b := Nat.lt_trans Nat.zero_lt_one R.base

/-- Concatenating digit blocks is additive when the low block fits. -/
theorem split (x k : ℕ) {y : ℕ} (hy : y < R.b ^ k) :
    R.S (x * R.b ^ k + y) = R.S x + R.S y := by
  induction k generalizing y with
  | zero =>
    rw [pow_zero] at hy
    have : y = 0 := by omega
    simp [this]
  | succ k ih =>
    rw [pow_succ] at hy
    have hdiv := (Nat.div_lt_iff_lt_mul R.base_pos).mpr hy
    rw [pow_succ, ← mul_assoc, mul_comm _ R.b, R.S_eq, Nat.mul_add_mod,
      Nat.mul_add_div R.base_pos, ih hdiv, R.S_eq y, add_left_comm]

/-- A block of `k` maximal digits. -/
theorem nines (k : ℕ) : R.S (R.b ^ k - 1) = R.f (R.b - 1) * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos := R.base_pos
    have hd : R.b - 1 < R.b := by omega
    have heq : R.b ^ (k + 1) - 1 = (R.b ^ k - 1) * R.b ^ 1 + (R.b - 1) := by
      rw [pow_succ, pow_one, Nat.sub_mul, one_mul]
      have hle : R.b ≤ R.b ^ k * R.b :=
        Nat.le_mul_of_pos_left _ (Nat.pow_pos hpos)
      omega
    rw [heq, R.split _ 1 (by simpa using hd), ih, R.S_digit hd, Nat.mul_succ]

/-- Appending a one increases the sum by exactly one. -/
theorem onto (n : ℕ) : ∃ x, R.S x = n := by
  induction n with
  | zero => exact ⟨0, R.S_zero⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ := ih
    refine ⟨x * R.b ^ 1 + 1, ?_⟩
    rw [R.split _ 1 (by simpa using R.base), hx, R.S_one]

theorem large (n : ℕ) : n < R.b ^ n :=
  Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left R.base n)

/-- Digitwise and base congruences extend to the whole number. -/
theorem invariant {g : ℕ} (hb : R.b ≡ 1 [MOD g])
    (hf : ∀ d, d < R.b → R.f d ≡ d [MOD g]) (n : ℕ) :
    R.S n ≡ n [MOD g] := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · rw [hn, R.S_zero]
    have hq := ih (n / R.b) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) R.base)
    rw [R.S_eq]
    simpa only [one_mul, Nat.mod_add_div] using
      (hf _ (Nat.mod_lt n R.base_pos)).add (hb.symm.mul hq)

theorem S_pos (hf : ∀ d, 0 < d → d < R.b → 0 < R.f d)
    {n : ℕ} (hn : 0 < n) : 0 < R.S n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hd : n < R.b
    · rw [R.S_digit hd]
      exact hf _ hn hd
    have hq := ih (n / R.b) (Nat.div_lt_self hn R.base)
      (Nat.div_pos (Nat.le_of_not_gt hd) R.base_pos)
    rw [R.S_eq]
    omega

end Rule
end Orbit
