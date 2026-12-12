import Orbit.Basic

/-! Congruence and synchronization for augmented digit sums. -/

namespace Orbit.Rule

variable (R : Rule)

/-- The augmented digit function, extended to zero by F(c,0) = c. -/
noncomputable def F (c x : ℕ) : ℕ := c + R.S x

/-- Greatest modulus for which the unaugmented digit sum preserves residues. -/
structure Modulus (g : ℕ) : Prop where
  pos : 0 < g
  inv : ∀ n, R.S n ≡ n [MOD g]
  greatest : ∀ d : ℕ, (∀ n, R.S n ≡ n [MOD d]) → d ∣ g

/-- At one prescribed time, route each offset to a target indexed by its residue. -/
def Routing (g c : ℕ) : Prop :=
  ∀ (L M k : ℕ) (t : ℕ → ℕ), L + 2 ≤ k →
    (∀ r < g, c < t r ∧ t r ≡ r [MOD g]) →
    ∃ n : ℕ, M < n ∧ ∀ i < L, (R.F c)^[k] (n + i) = t (i % g)

theorem iter_mod {g : ℕ} (hg : R.Modulus g) (c k n : ℕ) :
    (R.F c)^[k] n ≡ n + k * c [MOD g] := by
  induction k with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    rw [Function.iterate_succ_apply', F, Nat.succ_mul, ← Nat.add_assoc, Nat.add_comm c]
    exact ((hg.inv _).trans ih).add_right c

end Orbit.Rule
