import Orbit.Defs
import Orbit.Tail
import Mathlib.Data.Fintype.Pigeonhole

/-!
## Digit sums on an arbitrary arithmetic progression

A zero residue block can always be prefixed. Its attainable weights form
an additive submonoid. We identify its gcd without assuming that the base
is a unit modulo the progression step.
-/

namespace Orbit.Rule

variable (R : Rule)

theorem shift (x i : ℕ) : R.S (x * R.b ^ i) = R.S x := by
  simpa using R.split x i (y := 0) (Nat.pow_pos R.base_pos)

theorem invariant_iff (d : ℕ) : (∀ n, R.S n ≡ n [MOD d]) ↔
    R.b ≡ 1 [MOD d] ∧ ∀ a, a < R.b → R.f a ≡ a [MOD d] := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => R.invariant h.1 h.2⟩
  · have he : R.S R.b = 1 := by simpa using R.shift 1 1
    simpa only [he] using (h R.b).symm
  · intro a ha
    rw [← R.S_digit ha]
    exact h _

theorem top_dvd_of_inv {d : ℕ} (hd : ∀ n, R.S n ≡ n [MOD d]) :
    d ∣ R.f (R.b - 1) := by
  have h := (R.invariant_iff d).mp hd
  have h₁ := (Nat.modEq_iff_dvd' R.base_pos).mp h.1.symm
  exact Nat.modEq_zero_iff_dvd.mp
    ((h.2 _ (Nat.sub_lt R.base_pos Nat.one_pos)).trans h₁.modEq_zero_nat)

private theorem repeat_power {m : ℕ} (hm : 0 < m) :
    ∃ i h : ℕ, 0 < h ∧ R.b ^ h * R.b ^ i ≡ R.b ^ i [MOD m] := by
  let w : ℕ → Fin m := fun j => ⟨R.b ^ j % m, Nat.mod_lt _ hm⟩
  obtain ⟨x, y, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite w
  have aux (i j : ℕ) (hij : i < j) (hw : w i = w j) :
      ∃ h : ℕ, 0 < h ∧ R.b ^ h * R.b ^ i ≡ R.b ^ i [MOD m] := by
    refine ⟨j - i, by omega, ?_⟩
    rw [← pow_add, Nat.sub_add_cancel hij.le]
    exact congrArg Fin.val hw.symm
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨x, aux x y h he⟩
  · exact ⟨y, aux y x h he.symm⟩

private def Weight (m v : ℕ) : Prop := ∃ x, m ∣ x ∧ R.S x = v

/-- Append isolated ones in a repeating part of the power sequence modulo m. -/
private theorem pad {m : ℕ} (hm : 0 < m) (n k : ℕ) (hn : m ∣ n + k) :
    R.Weight m (R.S n + k) := by
  obtain ⟨i, h, hh, he⟩ := R.repeat_power hm
  have aux (j : ℕ) : ∃ x, R.S x = R.S n + j ∧
      x * R.b ^ i ≡ (n + j) * R.b ^ i [MOD m] := by
    induction j with
    | zero => exact ⟨n, by simp, by simp [Nat.ModEq]⟩
    | succ j ih =>
      obtain ⟨x, hx, hx'⟩ := ih
      refine ⟨x * R.b ^ h + 1, ?_, ?_⟩
      · rw [R.split _ h (Nat.one_lt_pow hh.ne' R.base), hx, R.S_one, Nat.add_assoc]
      · rw [Nat.add_mul, Nat.mul_assoc, Nat.add_succ, one_mul, Nat.succ_mul]
        exact ((he.mul_left x).trans hx').add_right _
  obtain ⟨x, hx, hx'⟩ := aux k
  exact ⟨x * R.b ^ i, (hx'.dvd_iff (dvd_refl m)).mpr (dvd_mul_of_dvd_left hn _),
    (R.shift x i).trans hx⟩

private theorem block_tail {m : ℕ} (hm : 0 < m) :
    ∃ d : ℕ, 0 < d ∧ d ∣ m ∧ (∀ n, R.S n ≡ n [MOD d]) ∧
      (∀ e, e ∣ m → (∀ n, R.S n ≡ n [MOD e]) → e ∣ d) ∧
      ∃ T, ∀ v, T ≤ v → d ∣ v → R.Weight m v := by
  have h0 : R.Weight m 0 := ⟨0, dvd_zero m, R.S_zero⟩
  have ha : ∀ {x y}, R.Weight m x → R.Weight m y → R.Weight m (x + y) := by
    rintro x y ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨u * R.b ^ v + v, Nat.dvd_add (dvd_mul_of_dvd_left hu _) hv, R.split u v (R.large v)⟩
  have pm : R.Weight m m := by simpa using R.pad hm 0 m (by simp)
  obtain ⟨d, hd, hdw, hmax, ht⟩ := additive_tail _ h0 ha ⟨m, hm, pm⟩
  have hdm := hdw m pm
  refine ⟨d, hd, hdm, ?_, ?_, ht⟩
  · intro n
    let k := n * m - n
    have hk : m ∣ n + k := by
      dsimp [k]
      rw [Nat.add_sub_of_le (Nat.le_mul_of_pos_right n hm)]
      exact dvd_mul_left _ _
    have h₁ := hdw _ (R.pad hm n k hk)
    exact Nat.ModEq.add_right_cancel' k
      (h₁.modEq_zero_nat.trans (dvd_trans hdm hk).zero_modEq_nat)
  · intro e hem he
    apply hmax
    rintro _ ⟨x, hx, rfl⟩
    exact ((he x).dvd_iff (dvd_refl e)).mpr (dvd_trans hem hx)

theorem modulus_exists : ∃ g, R.Modulus g := by
  obtain ⟨d, hd, _, hi, hmax, _⟩ := R.block_tail R.top
  exact ⟨d, hd, hi, fun e he => hmax e (R.top_dvd_of_inv he) he⟩

/-- Exact eventual spectrum on each arithmetic progression. Every allowed
weight has arbitrarily large representatives, even for non-coprime steps. -/
theorem progression {g m : ℕ} (hg : R.Modulus g) (hm : 0 < m) (r : ℕ) :
    ∃ T : ℕ, ∀ v, T ≤ v → ((∀ B : ℕ, ∃ n, B < n ∧ n ≡ r [MOD m] ∧ R.S n = v) ↔
      v ≡ r [MOD Nat.gcd g m]) := by
  obtain ⟨d, _, hdm, hi, _, T, hT⟩ := R.block_tail hm
  have hgd := Nat.dvd_gcd (hg.greatest d hi) hdm
  refine ⟨T + R.S r + 1, fun v hv => ⟨?_, ?_⟩⟩
  · intro h
    obtain ⟨n, _, hn, he⟩ := h 0
    rw [← he]
    exact ((hg.inv n).of_dvd (Nat.gcd_dvd_left _ _)).trans
      (hn.of_dvd (Nat.gcd_dvd_right _ _))
  · intro h B
    have hdv : d ∣ v - R.S r :=
      (Nat.modEq_iff_dvd' (by omega : R.S r ≤ v)).mp
        ((hi r).trans (h.of_dvd hgd).symm)
    obtain ⟨u, hu, he⟩ := hT (v - R.S r) (by omega) hdv
    have hu0 : 0 < u := by
      by_contra! hh
      rw [show u = 0 by omega, R.S_zero] at he
      omega
    let k := B + r
    have hl : B + r < R.b ^ k := R.large k
    refine ⟨u * R.b ^ k + r, ?_, ?_, ?_⟩
    · have := Nat.le_mul_of_pos_left (R.b ^ k) hu0
      omega
    · simpa only [zero_add] using (dvd_mul_of_dvd_left hu (R.b ^ k)).modEq_zero_nat.add_right r
    · rw [R.split _ k (by omega), he]
      omega

end Orbit.Rule
