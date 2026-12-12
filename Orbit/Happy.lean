import Orbit.Phase
import Orbit.Square

/-!
## The odd-base, odd-augmentation conjecture

Baker Swart et al., arXiv:1410.0297, Conjecture 2.3 in v1
and Conjecture 3.3 in v2. All input points in the statement are positive.
-/

namespace Orbit

/-- The original conjecture. The hit time may depend on the offset. -/
theorem conjecture_3_3 (b c : ℕ) (hb : 2 < b) (hbo : b % 2 = 1)
    (hc : 0 < c) (hco : c % 2 = 1)
    (u : ℕ) (hu : 0 < u) (hcycle : ∃ p : ℕ, 0 < p ∧ ((square b hb).F c)^[p] u = u)
    (L : ℕ) :
    ∃ n : ℕ, 0 < n ∧ ∀ i < L, ∃ j : ℕ, ((square b hb).F c)^[j] (n + i) = u := by
  have hcop : Nat.Coprime 2 c := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, hco]
    rfl
  obtain ⟨n, hn, hits⟩ := ((square b hb).phase_criterion
    (square_modulus b hb hbo) hu hcycle).mpr hcop L c
  exact ⟨n, hc.trans hn, hits⟩

/-- At prescribed times k and k+1 the parities hit alternately.
The target need not be periodic. The translate can be taken in any
prescribed arithmetic progression, as far out as desired.
These are visits, not necessarily first visits. -/
theorem alternating_visits (b c : ℕ) (hb : 2 < b) (hbo : b % 2 = 1)
    (hco : c % 2 = 1) (u : ℕ) (hu : c < u)
    (A : Finset ℕ) (hA : A.Nonempty) (m r B k : ℕ) (hm : 0 < m)
    (hk : A.card + 2 ≤ k) :
    ∃ n, B < n ∧ n ≡ r [MOD m] ∧ n ≡ r [MOD 2] ∧ ∀ i ∈ A, ∀ j ≤ 1,
      (((square b hb).F c)^[k + j] (n + i) = u ↔ (r + i + k + j) % 2 = u % 2) := by
  let R := square b hb
  have hg : R.Modulus 2 := square_modulus b hb hbo
  obtain ⟨w, hw, hw'⟩ := R.ancestors hu 0 c
  change R.F c w = u at hw'
  have hp : u ≡ w + 1 [MOD 2] := by
    rw [← hw', Rule.F, Nat.add_comm]
    exact (hg.inv w).add (show c ≡ 1 [MOD 2] from hco)
  let t : ℕ → ℕ := fun v => if v = u % 2 then u else w
  have ht : ∀ v < 2, c < t v ∧ t v ≡ v [MOD 2] := by
    intro v hv
    unfold t
    split
    · exact ⟨hu, by unfold Nat.ModEq; omega⟩
    · refine ⟨hw, ?_⟩
      unfold Nat.ModEq at hp ⊢
      omega
  let o := r + k * c
  have hkc : k * c ≡ k [MOD 2] := by
    simpa only [Nat.mul_one] using (show c ≡ 1 [MOD 2] from hco).mul_left k
  obtain ⟨n, hn, hnr, hits⟩ := (R.routing_progression hg hm t ht hA o r k hk).mpr
    (Nat.ModEq.refl _) B
  have hpar : n ≡ r [MOD 2] := by
    obtain ⟨i, hi⟩ := hA
    have h := R.iter_mod hg c k (n + i)
    rw [hits i hi, Nat.add_right_comm n] at h
    have ha := (ht _ (Nat.mod_lt (o + i) (by decide : 0 < 2))).2
    exact Nat.ModEq.add_right_cancel' (k * c) (Nat.ModEq.add_right_cancel' i
      (h.symm.trans (ha.trans (Nat.mod_modEq _ _))))
  refine ⟨n, hn, hnr, hpar, ?_⟩
  intro i hi j hj
  change (R.F c)^[k + j] (n + i) = u ↔ _
  constructor
  · intro he
    have hv : (k + j) * c ≡ k + j [MOD 2] := by
      simpa only [Nat.mul_one] using (show c ≡ 1 [MOD 2] from hco).mul_left (k + j)
    have hh := R.iter_mod hg c (k + j) (n + i)
    rw [he] at hh
    rw [Nat.add_assoc (r + i)]
    exact (hh.trans ((hpar.add_right i).add hv)).symm
  · intro he
    have hi' : (o + i) % 2 = (r + i + k) % 2 := by
      rw [Nat.add_right_comm r i]
      exact (hkc.add_left r).add_right i
    rw [Nat.add_comm k j, Function.iterate_add_apply, hits i hi, hi']
    rcases (show j = 0 ∨ j = 1 by omega) with h | h
    · subst j
      rw [Function.iterate_zero_apply]
      exact if_pos (by omega : (r + i + k) % 2 = u % 2)
    · subst j
      unfold t
      rw [if_neg (by omega : (r + i + k) % 2 ≠ u % 2)]
      exact hw'

end Orbit
