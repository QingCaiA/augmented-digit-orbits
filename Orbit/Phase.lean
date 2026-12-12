import Orbit.Routing

/-! Finite translates in the basin of a periodic point. -/

namespace Orbit.Rule

variable (R : Rule) {g c : ℕ}

/-- Hitting a common point forces a common residue, regardless of the hit time. -/
theorem basin_residue (hg : R.Modulus g) {x u : ℕ}
    (hx : ∃ k : ℕ, (R.F c)^[k] x = u) : x ≡ u [MOD g.gcd c] := by
  obtain ⟨k, rfl⟩ := hx
  have h := (R.iter_mod hg c k x).of_dvd (Nat.gcd_dvd_left g c)
  have hkc : k * c ≡ 0 [MOD g.gcd c] :=
    Nat.modEq_zero_iff_dvd.mpr ((Nat.gcd_dvd_right g c).trans (Nat.dvd_mul_left c k))
  simpa only [Nat.add_zero] using ((h.trans (hkc.add_left x)).symm)

/-- Even two adjacent inputs cannot hit a common point in the noncoprime case. -/
theorem no_adjacent (hg : R.Modulus g) (h : ¬ Nat.Coprime g c) (n u : ℕ) :
    ¬ ((∃ j : ℕ, (R.F c)^[j] n = u) ∧ (∃ k : ℕ, (R.F c)^[k] (n + 1) = u)) := by
  rintro ⟨hn, hs⟩
  have hpair := (R.basin_residue hg hs).trans (R.basin_residue hg hn).symm
  have hone : 1 ≡ 0 [MOD g.gcd c] :=
    Nat.ModEq.add_left_cancel' n (by simpa using hpair)
  exact h (Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp (Nat.modEq_zero_iff_dvd.mp hone)))

/-- Every phase of a positive cycle is strictly above the augmentation. -/
theorem cycle_above (hf : ∀ d, 0 < d → d < R.b → 0 < R.f d)
    {u : ℕ} (hu : 0 < u) (hc : ∃ p : ℕ, 0 < p ∧ (R.F c)^[p] u = u)
    (k : ℕ) : c < (R.F c)^[k] u := by
  have step (j : ℕ) : c < (R.F c)^[j.succ] u := by
    induction j with
    | zero =>
      rw [Function.iterate_succ_apply', Function.iterate_zero_apply, F]
      exact Nat.lt_add_of_pos_right (R.S_pos hf hu)
    | succ j ih =>
      rw [Function.iterate_succ_apply', F]
      exact Nat.lt_add_of_pos_right (R.S_pos hf (Nat.lt_of_le_of_lt (Nat.zero_le c) ih))
  cases k with
  | succ j => exact step j
  | zero =>
    obtain ⟨p, hp, he⟩ := hc
    cases p with
    | zero => omega
    | succ j => simpa only [he, Function.iterate_zero_apply] using step j

/-- From each phase there is a forward return to the chosen point. -/
theorem cycle_return {u : ℕ} (hc : ∃ p : ℕ, 0 < p ∧ (R.F c)^[p] u = u)
    (k : ℕ) : ∃ j : ℕ, (R.F c)^[j] ((R.F c)^[k] u) = u := by
  obtain ⟨p, hp, he⟩ := hc
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    obtain ⟨j, hj⟩ := ih
    refine ⟨p - 1 + j, ?_⟩
    rw [← Function.iterate_add_apply, show p - 1 + j + k.succ = p + (j + k) by omega,
      Function.iterate_add_apply, Function.iterate_add_apply, hj, he]

/-- Any compatible residue class contains a target strictly above c
that eventually reaches u. Zero weights on some positive digits are allowed. -/
theorem phase_target (hg : R.Modulus g)
    {u : ℕ} (hu : 0 < u) (hc : ∃ p : ℕ, 0 < p ∧ (R.F c)^[p] u = u)
    {r : ℕ} (hr : r ≡ u [MOD g.gcd c]) :
    ∃ t : ℕ, c < t ∧ t ≡ r [MOD g] ∧ ∃ j : ℕ, (R.F c)^[j] t = u := by
  obtain ⟨s, hs⟩ := subtract_residue hg.pos u r
  have hs0 : s ≡ 0 [MOD g.gcd c] := by
    apply Nat.ModEq.add_right_cancel' u
    simpa only [Nat.zero_add] using ((hs.of_dvd (Nat.gcd_dvd_left g c)).trans hr)
  obtain ⟨z, hz, hz0⟩ := Nat.chineseRemainder' hs0
  obtain ⟨k, rfl⟩ := Nat.modEq_zero_iff_dvd.mp hz0
  let y := (R.F c)^[k] u
  have hyr : y ≡ r [MOD g] := by
    apply (R.iter_mod hg c k u).trans
    rw [Nat.add_comm u, Nat.mul_comm k]
    exact (hz.add_right u).trans hs
  have hy : 0 < y := by
    by_cases h : c = 0
    · obtain ⟨j, hj⟩ := R.cycle_return hc k
      have fix (i : ℕ) : (R.F c)^[i] 0 = 0 := by
        induction i with
        | zero => rfl
        | succ i ih => rw [Function.iterate_succ_apply', ih, F, R.S_zero, h, add_zero]
      apply Nat.pos_of_ne_zero
      intro he
      change (R.F c)^[j] y = u at hj
      rw [he, fix] at hj
      exact hu.ne hj
    · cases k with
      | zero => exact hu
      | succ j =>
        unfold y
        rw [Function.iterate_succ_apply', F]
        exact Nat.add_pos_left (Nat.pos_of_ne_zero h) _
  obtain ⟨t, ht, he⟩ := R.high_copy hy c
  have htr : t ≡ r [MOD g] := by
    apply (hg.inv t).symm.trans
    rw [he]
    exact (hg.inv y).trans hyr
  obtain ⟨j, hj⟩ := R.cycle_return hc (k + 1)
  have hF : R.F c t = R.F c y := by rw [F, F, he]
  refine ⟨t, ht, htr, j + 1, ?_⟩
  rw [Function.iterate_succ_apply, hF]
  rw [Function.iterate_succ_apply'] at hj
  exact hj

/-- With a prescribed progression for the shift, the exact obstruction is
the existence of a shift satisfying just the linear congruences. -/
theorem basin_progression (hg : R.Modulus g) {m : ℕ} (hm : 0 < m)
    {u : ℕ} (hu : 0 < u) (hc : ∃ p : ℕ, 0 < p ∧ (R.F c)^[p] u = u)
    (A : Finset ℕ) (r : ℕ) :
    (∀ B, ∃ n, B < n ∧ n ≡ r [MOD m] ∧
      ∀ i ∈ A, ∃ j, (R.F c)^[j] (n + i) = u) ↔
    (∃ s, s ≡ r [MOD m] ∧ ∀ i ∈ A, s + i ≡ u [MOD g.gcd c]) := by
  constructor
  · intro h
    obtain ⟨n, _, hr, hn⟩ := h 0
    exact ⟨n, hr, fun i hi => R.basin_residue hg (hn i hi)⟩
  rintro ⟨s, hs, h⟩ B
  by_cases hA : A.Nonempty
  swap
  · refine ⟨(B + 1) * m + r, ?_, ?_, fun i hi => (hA ⟨i, hi⟩).elim⟩
    · have := Nat.le_mul_of_pos_right (B + 1) hm
      omega
    · simpa only [zero_add] using (dvd_mul_left m (B + 1)).modEq_zero_nat.add_right r
  have targets (v : ℕ) : ∃ t : ℕ, c < t ∧ t ≡ v [MOD g] ∧
      (v ≡ u [MOD g.gcd c] → ∃ j : ℕ, (R.F c)^[j] t = u) := by
    by_cases hv : v ≡ u [MOD g.gcd c]
    · obtain ⟨t, ht, htr, htu⟩ := R.phase_target hg hu hc hv
      exact ⟨t, ht, htr, fun _ => htu⟩
    · obtain ⟨a, ha⟩ := subtract_residue hg.pos (c + 1) v
      exact ⟨a + (c + 1), by omega, ha, fun h' => (hv h').elim⟩
  let t (v : ℕ) := Classical.choose (targets v)
  have ht (v : ℕ) := Classical.choose_spec (targets v)
  let k := A.card + 2
  let o := s + k * c
  have ho : o ≡ r + k * c [MOD g.gcd m] := (hs.of_dvd (Nat.gcd_dvd_right g m)).add_right _
  obtain ⟨n, hn, hn', hits⟩ := (R.routing_progression hg hm t
    (fun v _ => ⟨(ht v).1, (ht v).2.1⟩) hA o r k le_rfl).mpr ho B
  refine ⟨n, hn, hn', ?_⟩
  intro i hi
  have hv : (o + i) % g ≡ u [MOD g.gcd c] := by
    apply ((Nat.mod_modEq _ _).of_dvd (Nat.gcd_dvd_left g c)).trans
    have hk : k * c ≡ 0 [MOD g.gcd c] :=
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_right g c) k).modEq_zero_nat
    simpa only [Nat.add_zero] using (((hk.add_left s).add_right i).trans
      (show s + 0 + i ≡ u [MOD g.gcd c] by simpa only [Nat.add_zero] using h i hi))
  obtain ⟨j, hj⟩ := (ht _).2.2 hv
  exact ⟨j + k, by rw [Function.iterate_add_apply, hits i hi, hj]⟩

/-- A finite set admits arbitrarily far translates in the basin of u exactly
when all its offsets agree modulo gcd(g,c). This includes the empty set. -/
theorem phase_pattern (hg : R.Modulus g)
    {u : ℕ} (hu : 0 < u) (hc : ∃ p : ℕ, 0 < p ∧ (R.F c)^[p] u = u)
    (A : Finset ℕ) :
    (∀ M : ℕ, ∃ n : ℕ, M < n ∧ ∀ i ∈ A, ∃ k : ℕ, (R.F c)^[k] (n + i) = u) ↔
      ∀ i ∈ A, ∀ j ∈ A, i ≡ j [MOD g.gcd c] := by
  constructor
  · intro h i hi j hj
    obtain ⟨n, _, hn⟩ := h 0
    exact Nat.ModEq.add_left_cancel' n ((R.basin_residue hg (hn i hi)).trans
      (R.basin_residue hg (hn j hj)).symm)
  intro h M
  have shift : ∃ s : ℕ, ∀ i ∈ A, s + i ≡ u [MOD g.gcd c] := by
    by_cases ha : A.Nonempty
    · obtain ⟨a, ha⟩ := ha
      obtain ⟨s, hs⟩ := subtract_residue (Nat.gcd_pos_of_pos_left c hg.pos) a u
      exact ⟨s, fun i hi => ((h i hi a ha).add_left s).trans hs⟩
    · exact ⟨0, fun i hi => (ha ⟨i, hi⟩).elim⟩
  obtain ⟨s, hs⟩ := shift
  exact ((R.basin_progression hg (m := 1) (by decide) hu hc A 0).mpr
    ⟨s, Nat.modEq_one, hs⟩ M).imp (fun _ h' => ⟨h'.1, h'.2.2⟩)

/-- Consecutive blocks of every length occur arbitrarily far out in the basin
of a positive periodic u exactly when g and c are coprime. -/
theorem phase_criterion (hg : R.Modulus g)
    {u : ℕ} (hu : 0 < u) (hc : ∃ p : ℕ, 0 < p ∧ (R.F c)^[p] u = u) :
    (∀ L M : ℕ, ∃ n : ℕ, M < n ∧ ∀ i < L, ∃ k : ℕ, (R.F c)^[k] (n + i) = u) ↔
      Nat.Coprime g c := by
  constructor
  · intro h
    obtain ⟨n, _, hn⟩ := h 2 0
    by_contra hnc
    exact R.no_adjacent hg hnc n u ⟨by simpa using hn 0 (by decide), hn 1 (by decide)⟩
  · intro co L M
    have h := (R.phase_pattern hg hu hc (Finset.range L)).mpr
      (fun _ _ _ _ => by rw [co.gcd_eq_one]; exact Nat.modEq_one)
    simpa only [Finset.mem_range] using h M

end Orbit.Rule
