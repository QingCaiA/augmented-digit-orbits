import Orbit.Spectrum

/-! Arithmetic progressions as sources of exact iterated preimages. -/

namespace Orbit.Rule

variable (R : Rule)

/-- A positive number can be shifted arbitrarily far without changing its weight. -/
theorem high_copy {x : ℕ} (hx : 0 < x) (B : ℕ) :
    ∃ y, B < y ∧ R.S y = R.S x :=
  ⟨x * R.b ^ B, (R.large B).trans_le (Nat.le_mul_of_pos_left _ hx), R.shift x B⟩

private theorem first_preimage {u c : ℕ} (hu : c < u) (B : ℕ) :
    ∃ y, B < y ∧ R.F c y = u := by
  obtain ⟨x, hx⟩ := R.onto (u - c)
  have hx0 : 0 < x := by
    apply Nat.pos_of_ne_zero
    intro hh
    rw [hh, R.S_zero] at hx
    omega
  obtain ⟨y, hy, he⟩ := R.high_copy hx0 B
  exact ⟨y, hy, by rw [F, he, hx]; omega⟩

theorem ancestors {u c : ℕ} (hu : c < u) (k B : ℕ) :
    ∃ y, B < y ∧ (R.F c)^[k + 1] y = u := by
  induction k generalizing B with
  | zero => exact R.first_preimage hu B
  | succ k ih =>
    obtain ⟨x, hx, he⟩ := ih c
    obtain ⟨y, hy, hyx⟩ := R.first_preimage hx B
    exact ⟨y, hy, by rw [Function.iterate_succ_apply, hyx, he]⟩

/-- From the second iterate on, there is no size threshold on the target
apart from being strictly above c. The progression step is arbitrary. -/
theorem iterated_progression {g m c u k : ℕ} (hg : R.Modulus g) (hm : 0 < m)
    (hu : c < u) (hk : 2 ≤ k) (r : ℕ) :
    (∀ B, ∃ n, B < n ∧ n ≡ r [MOD m] ∧ (R.F c)^[k] n = u) ↔
      u ≡ r + k * c [MOD g.gcd m] := by
  constructor
  · intro h
    obtain ⟨n, _, hn, he⟩ := h 0
    rw [← he]
    exact ((R.iter_mod hg c k n).of_dvd (Nat.gcd_dvd_left _ _)).trans
      ((hn.of_dvd (Nat.gcd_dvd_right _ _)).add_right _)
  · intro h B
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 + 1 := ⟨k - 2, by omega⟩
    obtain ⟨T, hT⟩ := R.progression hg hm r
    obtain ⟨y, hy, he⟩ := R.ancestors hu j (T + c)
    have hv : y - c ≡ r [MOD g.gcd m] := by
      have hh := R.iter_mod hg c (j + 1) y
      rw [he] at hh
      rw [Nat.succ_mul _ c, ← Nat.add_assoc, Nat.add_right_comm] at h
      have hc := Nat.ModEq.add_right_cancel' ((j + 1) * c)
        ((hh.of_dvd (Nat.gcd_dvd_left g m)).symm.trans h)
      apply Nat.ModEq.add_right_cancel' c
      rw [Nat.sub_add_cancel (by omega : c ≤ y)]
      exact hc
    obtain ⟨n, hn, hnr, hnS⟩ := (hT (y - c) (by omega)).mpr hv B
    have hF : R.F c n = y := by rw [F, hnS]; omega
    exact ⟨n, hn, hnr, by rw [Function.iterate_succ_apply, hF, he]⟩

end Orbit.Rule
