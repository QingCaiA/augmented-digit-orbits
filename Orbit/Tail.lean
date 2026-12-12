import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.ModEq

namespace Orbit

/-- A nonzero additive submonoid of the naturals contains exactly the multiples
of its greatest common divisor from some point onwards. -/
theorem additive_tail (P : ℕ → Prop) (h0 : P 0)
    (ha : ∀ {x y}, P x → P y → P (x + y)) (hp : ∃ x, 0 < x ∧ P x) :
    ∃ g : ℕ, 0 < g ∧ (∀ x, P x → g ∣ x) ∧
      (∀ d : ℕ, (∀ x, P x → d ∣ x) → d ∣ g) ∧
      ∃ T : ℕ, ∀ x : ℕ, T ≤ x → g ∣ x → P x := by
  classical
  have multiple (x : ℕ) (hx : P x) (n : ℕ) : P (x * n) := by
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      rw [Nat.mul_succ]
      exact ha ih hx
  -- Choose the least positive difference of two members of P.
  have gap : ∃ g : ℕ, 0 < g ∧ ∃ a, P a ∧ P (a + g) := by
    obtain ⟨x, hx, hPx⟩ := hp
    exact ⟨x, hx, 0, h0, by simpa using hPx⟩
  let g := Nat.find gap
  obtain ⟨hg, a, pa, pag⟩ : 0 < g ∧ ∃ a, P a ∧ P (a + g) := Nat.find_spec gap
  have divides (x : ℕ) (px : P x) : g ∣ x := by
    -- The remainder is the difference between a*q + x and (a+g)*q.
    apply Nat.dvd_of_mod_eq_zero
    by_contra hn
    have hrem : P ((a + g) * (x / g) + x % g) := by
      rw [Nat.add_mul, Nat.add_assoc, Nat.div_add_mod]
      exact ha (multiple a pa _) px
    have hle : g ≤ x % g :=
      Nat.find_min' gap ⟨Nat.pos_of_ne_zero hn, _, multiple _ pag _, hrem⟩
    exact (Nat.not_le_of_lt (Nat.mod_lt x hg)) hle
  refine ⟨g, hg, divides, ?_, a * a, ?_⟩
  · intro d hd
    exact (Nat.dvd_add_iff_right (hd a pa)).mpr (hd _ pag)
  · intro x hx hdx
    by_cases h : a = 0
    · obtain ⟨n, rfl⟩ := hdx
      exact multiple g (by simpa [h] using pag) n
    -- Write x = a*q + g*k. When x ≥ a², k ≤ q, so we may replace
    -- k of the q copies of a by copies of a + g.
    have ha0 := Nat.pos_of_ne_zero h
    obtain ⟨k, hk⟩ := (Nat.dvd_mod_iff (divides a pa)).mpr hdx
    have hkle : k ≤ x / a := by
      calc
        k ≤ g * k := Nat.le_mul_of_pos_left k hg
        _ = x % a := hk.symm
        _ ≤ a := (Nat.mod_lt x ha0).le
        _ ≤ x / a := (Nat.le_div_iff_mul_le ha0).mpr hx
    have heq : a * (x / a - k) + (a + g) * k = x := by
      rw [Nat.add_mul, ← Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel hkle,
        ← hk, Nat.div_add_mod]
    exact heq ▸ ha (multiple a pa (x / a - k)) (multiple _ pag k)

end Orbit
