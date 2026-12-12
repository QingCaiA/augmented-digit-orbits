import Orbit.Defs
import Mathlib.Data.Fintype.Pigeonhole

/-! Positive periodic points for rules with positive nonzero digit weights. -/

namespace Orbit.Rule

variable (R : Rule)

/-- The forward orbit of 1 stays in a bounded positive interval and repeats. -/
theorem periodic_exists (c : ℕ) (hf : ∀ d, 0 < d → d < R.b → 0 < R.f d) :
    ∃ u : ℕ, 0 < u ∧ ∃ p : ℕ, 0 < p ∧ (R.F c)^[p] u = u := by
  let M := (Finset.range R.b).sup R.f
  have digit (n : ℕ) : R.f (n % R.b) ≤ M :=
    Finset.le_sup (f := R.f) (Finset.mem_range.mpr (Nat.mod_lt n R.base_pos))
  have half (n : ℕ) : 2 * (n / R.b) ≤ n :=
    (Nat.mul_le_mul_right _ R.base).trans (Nat.mul_div_le n R.b)
  have rough (n : ℕ) : R.S n ≤ n * M := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n = 0
      · simp [hn]
      have hq := Nat.div_lt_self (Nat.pos_of_ne_zero hn) R.base
      calc
        R.S n = R.S (n / R.b) + R.f (n % R.b) := by rw [R.S_eq n, add_comm]
        _ ≤ n / R.b * M + M := Nat.add_le_add (ih _ hq) (digit n)
        _ = (n / R.b + 1) * M := (Nat.succ_mul _ _).symm
        _ ≤ n * M := Nat.mul_le_mul_right M hq
  -- Beyond 2M, dropping a digit reduces the input by at least M.
  have bound (n : ℕ) : R.S n ≤ n + 2 * M * M := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hs : n ≤ 2 * M
      · exact (rough n).trans ((Nat.mul_le_mul_right M hs).trans (Nat.le_add_left _ _))
      have hq := ih _ (Nat.div_lt_self (by omega : 0 < n) R.base)
      have hd := digit n
      have hh := half n
      rw [R.S_eq n]
      omega
  let U := 2 * (c + M + 2 * M * M) + 1
  have orbit (i : ℕ) : 0 < (R.F c)^[i] 1 ∧ (R.F c)^[i] 1 ≤ U := by
    induction i with
    | zero => exact ⟨Nat.one_pos, Nat.succ_pos _⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply', F]
      refine ⟨Nat.add_pos_right c (R.S_pos hf ih.1), ?_⟩
      let x := (R.F c)^[i] 1
      have hx : x ≤ U := ih.2
      have hd := digit x
      have hh := half x
      have hq := bound (x / R.b)
      rw [R.S_eq x]
      dsimp [U] at hx ⊢
      omega
  let w : ℕ → Fin (U + 1) := fun i => ⟨(R.F c)^[i] 1, Nat.lt_succ_of_le (orbit i).2⟩
  obtain ⟨i, j, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite w
  obtain ⟨i, j, hij, h⟩ : ∃ i j, i < j ∧ w i = w j := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨i, j, h, he⟩
    · exact ⟨j, i, h, he.symm⟩
  refine ⟨_, (orbit i).1, j - i, Nat.sub_pos_of_lt hij, ?_⟩
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le]
  exact congrArg Fin.val h.symm

end Orbit.Rule
