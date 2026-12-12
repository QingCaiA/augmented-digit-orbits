import Orbit.Phase
import Orbit.Periodic
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.IntegralDomain

/-! Prime obstructions for power weights. -/

namespace Orbit

noncomputable def power (b e : ℕ) (hb : 2 ≤ b) (he : 2 ≤ e) : Rule where
  b := b
  f := fun d => d ^ e
  base := hb
  zero := zero_pow (by omega)
  one := one_pow _
  top := Nat.pow_pos (by omega)

theorem power_pos (b e : ℕ) (hb : 2 ≤ b) (he : 2 ≤ e) :
    ∀ d, 0 < d → d < (power b e hb he).b → 0 < (power b e hb he).f d :=
  fun _ hd _ => Nat.pow_pos hd

private theorem prime_digits {p e b : ℕ} (hp : p.Prime) (hpb : p < b) (he : 2 ≤ e) :
    (∀ a < b, a ^ e ≡ a [MOD p]) ↔ p - 1 ∣ e - 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have card : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hpw : e - 1 + 1 = e := by omega
  constructor
  · intro h
    obtain ⟨x, hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
    have hx' : x ^ e = x := by
      have heq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr
        (h (x : ZMod p).val (lt_trans (ZMod.val_lt _) hpb))
      rw [Nat.cast_pow, ZMod.natCast_zmod_val] at heq
      exact Units.ext (by rw [Units.val_pow_eq_pow_val]; exact heq)
    rw [← card, ← hx, orderOf_dvd_iff_pow_eq_one]
    suffices x ^ (e - 1) * x = 1 * x from mul_right_cancel this
    rw [← pow_succ, hpw, hx', one_mul]
  · intro h a _
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow]
    by_cases ha : (a : ZMod p) = 0
    · rw [ha, zero_pow (by omega : e ≠ 0)]
    let x : (ZMod p)ˣ := Units.mk0 (a : ZMod p) ha
    rw [← card] at h
    have hx : x ^ (e - 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard x).trans h)
    have hx' : x ^ e = x := by
      calc
        _ = x ^ (e - 1 + 1) := by rw [hpw]
        _ = x := by rw [pow_succ, hx, one_mul]
    have hh := congrArg (fun y : (ZMod p)ˣ => (y : ZMod p)) hx'
    simpa only [Units.val_pow_eq_pow_val, x, Units.val_mk0] using hh

theorem power_prime {b e g p : ℕ} {hb : 2 ≤ b} {he : 2 ≤ e}
    (hg : (power b e hb he).Modulus g) (hp : p.Prime) :
    p ∣ g ↔ p ∣ b - 1 ∧ p - 1 ∣ e - 1 := by
  let R := power b e hb he
  have heq : p ∣ g ↔ ∀ n, R.S n ≡ n [MOD p] :=
    ⟨fun h n => (hg.inv n).of_dvd h, hg.greatest p⟩
  rw [heq, R.invariant_iff]
  change (b ≡ 1 [MOD p] ∧ ∀ a < b, a ^ e ≡ a [MOD p]) ↔ _
  rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' (by omega : 1 ≤ b)]
  exact and_congr_right fun hd => prime_digits hp
    (by have := Nat.le_of_dvd (by omega : 0 < b - 1) hd; omega) he

/-- The classification for an individual periodic target. -/
theorem power_target (b e c : ℕ) (hb : 2 ≤ b) (he : 2 ≤ e)
    (u : ℕ) (hu : 0 < u) (hc : ∃ j : ℕ, 0 < j ∧ ((power b e hb he).F c)^[j] u = u) :
    (∀ L M : ℕ, ∃ n, M < n ∧ ∀ i < L, ∃ k, ((power b e hb he).F c)^[k] (n + i) = u) ↔
      ¬ ∃ p : ℕ, p.Prime ∧ p ∣ b - 1 ∧ p ∣ c ∧ p - 1 ∣ e - 1 := by
  obtain ⟨g, hg⟩ := (power b e hb he).modulus_exists
  rw [(power b e hb he).phase_criterion hg hu hc]
  constructor
  · rintro h ⟨p, hp, hpb, hpc, hpe⟩
    exact Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p, hp, (power_prime hg hp).mpr ⟨hpb, hpe⟩, hpc⟩ h
  · intro h
    by_contra hn
    obtain ⟨p, hp, hpg, hpc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    obtain ⟨hpb, hpe⟩ := (power_prime hg hp).mp hpg
    exact h ⟨p, hp, hpb, hpc, hpe⟩

/-- Task 3 of the Principia write-up for MathDB 328940, also including e = 2.
The statement uses positive starts. The quantifier over cycles is nonvacuous. -/
theorem power_classification (b e c : ℕ) (hb : 2 ≤ b) (he : 2 ≤ e) :
    (∀ u : ℕ, 0 < u → (∃ j : ℕ, 0 < j ∧ ((power b e hb he).F c)^[j] u = u) →
      ∀ L : ℕ, ∃ n, 0 < n ∧ ∀ i < L, ∃ k, ((power b e hb he).F c)^[k] (n + i) = u) ↔
      ¬ ∃ p : ℕ, p.Prime ∧ p ∣ b - 1 ∧ p ∣ c ∧ p - 1 ∣ e - 1 := by
  constructor
  · intro h
    obtain ⟨u, hu, hc⟩ := (power b e hb he).periodic_exists c (power_pos b e hb he)
    apply (power_target b e c hb he u hu hc).mp
    intro L M
    obtain ⟨n, hn, hv⟩ := h u hu hc (M + L)
    refine ⟨n + M, by omega, ?_⟩
    intro i hi
    rw [Nat.add_assoc]
    exact hv (M + i) (by omega)
  · intro h u hu hc L
    exact (power_target b e c hb he u hu hc).mpr h L 0

end Orbit
