import Orbit.Defs

/-! Square digit weights in odd bases and the obstruction at equal times. -/

namespace Orbit

/-- The rule underlying the augmented happy function. -/
noncomputable def square (b : ℕ) (hb : 2 < b) : Rule where
  b := b
  f := fun d => d ^ 2
  base := hb.le
  zero := rfl
  one := rfl
  top := Nat.pow_pos (by omega)

theorem square_pos (b : ℕ) (hb : 2 < b) :
    ∀ d, 0 < d → d < (square b hb).b → 0 < (square b hb).f d := by
  intro d hd _
  exact Nat.pow_pos hd

/-- Parity is preserved, and the digit 2 rules out any larger modulus. -/
theorem square_modulus (b : ℕ) (hb : 2 < b) (ho : b % 2 = 1) :
    (square b hb).Modulus 2 := by
  refine ⟨by decide, (square b hb).invariant ho ?_, ?_⟩
  · intro d _
    change d ^ 2 % 2 = d % 2
    rw [pow_two, Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one d with h | h <;> rw [h]
  · intro d hd
    have h := hd 2
    rw [(square b hb).S_digit hb] at h
    change 4 ≡ 2 [MOD d] at h
    exact (Nat.modEq_iff_dvd' (show 2 ≤ 4 by decide)).mp h.symm

/-- Consecutive initial values never agree at the same iterate. -/
theorem square_adjacent_ne (b : ℕ) (hb : 2 < b) (ho : b % 2 = 1) (c k n : ℕ) :
    ((square b hb).F c)^[k] n ≠ ((square b hb).F c)^[k] (n + 1) := by
  intro heq
  have h := (square b hb).iter_mod (square_modulus b hb ho) c k
  have hn := h n
  rw [heq] at hn
  have hpar := Nat.ModEq.add_right_cancel' (k * c) (hn.symm.trans (h (n + 1)))
  unfold Nat.ModEq at hpar
  omega

end Orbit
