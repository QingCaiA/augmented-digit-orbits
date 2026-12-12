import Orbit.Preimage

/-!
## Routing a finite set of offsets

A run of maximal digits separates the least offset. The first image of
every other offset becomes independent of the run length. The least
offset supplies a free arithmetic progression for the remaining iterates.
-/

namespace Orbit.Rule

variable (R : Rule) {c g : ℕ}

private noncomputable def afterCarry (c a i : ℕ) : ℕ := c + 1 + R.S (i - a - 1)

private theorem carry (c a v B W s : ℕ) (hs : B + W + a + 1 ≤ s) :
    ∃ n, B < n ∧ R.F c (n + a) = v + c + R.f (R.b - 1) * s ∧
      ∀ i, a < i → i ≤ W → R.F c (n + i) = v + R.afterCarry c a i := by
  obtain ⟨z, hz⟩ := R.onto v
  have hl := R.large s
  have hl' : R.b ^ s + R.b ^ s ≤ R.b ^ (s+1) := by
    rw [pow_succ, ← Nat.mul_two]
    exact Nat.mul_le_mul_left _ R.base
  let n := z * R.b ^ (s + 1) + (R.b ^ s - 1 - a)
  refine ⟨n, by dsimp [n]; omega, ?_, ?_⟩
  · have he : n + a = z * R.b ^ (s + 1) + (R.b ^ s - 1) := by dsimp [n]; omega
    rw [he, F, R.split _ (s + 1) (by omega), hz, R.nines]
    omega
  · intro i hai hiW
    have he : n + i = z * R.b ^ (s + 1) + (1 * R.b ^ s + (i - a - 1)) := by
      rw [one_mul]
      dsimp [n]
      omega
    rw [he, F, R.split _ (s + 1) (by rw [one_mul]; omega),
        R.split 1 s (by omega), hz, R.S_one, afterCarry]
    omega

theorem subtract_residue {g : ℕ} (hg : 0 < g) (x y : ℕ) :
    ∃ q, q + x ≡ y [MOD g] := by
  refine ⟨y + (g - x % g), ?_⟩
  calc
    _ ≡ y + (g - x % g) + x % g [MOD g] := (Nat.mod_modEq x g).symm.add_left _
    _ = y + g := by rw [Nat.add_assoc, Nat.sub_add_cancel (Nat.mod_lt x hg).le]
    _ ≡ y [MOD g] := Nat.add_modEq_right

private theorem free_length (hg : R.Modulus g) {u k r : ℕ}
    (hu : c < u) (hk : 2 ≤ k) (hr : u ≡ r + k * c [MOD g]) (D : ℕ) :
    ∃ s, D ≤ s ∧ (R.F c)^[k] (r + R.f (R.b - 1) * s) = u := by
  have hv := R.iterated_progression hg R.top hu hk r
  rw [Nat.gcd_eq_left (R.top_dvd_of_inv hg.inv)] at hv
  obtain ⟨n, hn, hnr, he⟩ := hv.mpr hr (r + R.f (R.b - 1) * D)
  obtain ⟨s, hs⟩ := (Nat.modEq_iff_dvd' (by omega : r ≤ n)).mp hnr.symm
  refine ⟨s, Nat.le_of_mul_le_mul_left (by omega) R.top, ?_⟩
  rw [← hs, Nat.add_sub_of_le (by omega : r ≤ n), he]

private theorem phase_of_hit (hg : R.Modulus g) {t : ℕ → ℕ}
    (ht : ∀ r < g, c < t r ∧ t r ≡ r [MOD g]) {k n i o : ℕ}
    (he : (R.F c)^[k] (n + i) = t ((o + i) % g)) :
    n + k * c ≡ o [MOD g] := by
  have hi := R.iter_mod hg c k (n + i)
  rw [he, Nat.add_right_comm n] at hi
  exact Nat.ModEq.add_right_cancel' i
    (hi.symm.trans (((ht _ (Nat.mod_lt _ hg.pos)).2).trans (Nat.mod_modEq _ _)))

/-- A time bound in terms of the number of offsets, independent of their span.
The residue phase o is arbitrary. -/
theorem finite_routing (hg : R.Modulus g) (t : ℕ → ℕ)
    (ht : ∀ r < g, c < t r ∧ t r ≡ r [MOD g])
    (A : Finset ℕ) (o B k : ℕ) (hk : A.card + 1 ≤ k) :
    ∃ n, B < n ∧ ∀ i ∈ A, (R.F c)^[k] (n + i) = t ((o + i) % g) := by
  induction k generalizing A o with
  | zero => omega
  | succ k ih =>
    by_cases hn : A.Nonempty
    swap
    · exact ⟨B + 1, by omega, fun i hi => (hn ⟨i, hi⟩).elim⟩
    have hpos := Finset.card_pos.mpr hn
    let a := A.min' hn
    have ha : a ∈ A := A.min'_mem hn
    have htgt := ht ((o + a) % g) (Nat.mod_lt _ hg.pos)
    by_cases hsingle : A.card = 1
    · obtain ⟨y, hy, he⟩ := R.ancestors htgt.1 k (B + a)
      refine ⟨y - a, by omega, ?_⟩
      intro i hi
      have hi' : i = a := by
        obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hsingle
        rw [hj, Finset.mem_singleton] at hi ha
        exact hi.trans ha.symm
      rw [hi', Nat.sub_add_cancel (by omega : a ≤ y)]
      exact he
    have her : (A.erase a).card = A.card - 1 := Finset.card_erase_of_mem ha
    let D := (A.erase a).image (R.afterCarry c a)
    have hD : D.card ≤ (A.erase a).card := Finset.card_image_le
    obtain ⟨q, hq⟩ := subtract_residue hg.pos c (o + a)
    obtain ⟨v, _, hv⟩ := ih D q (by omega)
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < (A.erase a).card by omega)
    have hm := R.phase_of_hit hg ht (hv _ (Finset.mem_image_of_mem _ hj))
    have htarget : t ((o + a) % g) ≡ v + c + k * c [MOD g] := by
      rw [Nat.add_right_comm v]
      exact (htgt.2.trans (Nat.mod_modEq _ _)).trans (hq.symm.trans (hm.add_right c).symm)
    obtain ⟨s, hs, hit⟩ := R.free_length hg htgt.1 (by omega : 2 ≤ k) htarget
      (B + A.sup id + a + 1)
    obtain ⟨n, hB, hfirst, hrest⟩ := R.carry c a v B (A.sup id) s hs
    refine ⟨n, hB, ?_⟩
    intro i hi
    rw [Function.iterate_succ_apply]
    by_cases he : i = a
    · rw [he, hfirst, hit]
    have hai : a < i := lt_of_le_of_ne (A.min'_le i hi) (Ne.symm he)
    have hiW : i ≤ A.sup id := Finset.le_sup (f := id) hi
    have hmem : R.afterCarry c a i ∈ D :=
      Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨he, hi⟩)
    have hphase : q + R.afterCarry c a i ≡ o + i [MOD g] := by
      rw [afterCarry, ← Nat.add_assoc, ← Nat.add_assoc]
      apply ((hq.add_right 1).add (hg.inv _)).trans
      rw [show o + a + 1 + (i - a - 1) = o + i by omega]
    rw [hrest i hai hiW, hv _ hmem, (show (q + R.afterCarry c a i) % g =
      (o + i) % g from hphase)]

/-- Exact compatibility test when the translating integer must itself lie in
a prescribed arithmetic progression. Only one extra step is used. -/
theorem routing_progression (hg : R.Modulus g) {m : ℕ} (hm : 0 < m)
    (t : ℕ → ℕ) (ht : ∀ r < g, c < t r ∧ t r ≡ r [MOD g])
    {A : Finset ℕ} (hA : A.Nonempty) (o r k : ℕ) (hk : A.card + 2 ≤ k) :
    (∀ B, ∃ n, B < n ∧ n ≡ r [MOD m] ∧
      ∀ i ∈ A, (R.F c)^[k] (n + i) = t ((o + i) % g)) ↔
      o ≡ r + k * c [MOD g.gcd m] := by
  constructor
  · intro h
    obtain ⟨n, _, hn, he⟩ := h 0
    obtain ⟨i, hi⟩ := hA
    exact ((R.phase_of_hit hg ht (he i hi)).symm.of_dvd (Nat.gcd_dvd_left g m)).trans
      ((hn.of_dvd (Nat.gcd_dvd_right g m)).add_right _)
  · intro h B
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨T, hT⟩ := R.progression hg hm 0
    obtain ⟨q, hq⟩ := subtract_residue hg.pos (c + r) o
    let f := fun i => R.F c (r + i)
    have hf : (A.image f).card + 1 ≤ j :=
      Nat.le_trans (Nat.add_le_add_right Finset.card_image_le 1) (by omega)
    obtain ⟨w, hw, he⟩ := R.finite_routing hg t ht (A.image f) q T j hf
    obtain ⟨a, ha⟩ := hA
    have hv := R.phase_of_hit hg ht (he _ (Finset.mem_image_of_mem _ ha))
    have hw0 : w ≡ 0 [MOD g.gcd m] := by
      have h₁ := ((hv.add_right (c + r)).trans hq).of_dvd (Nat.gcd_dvd_left g m)
      apply Nat.ModEq.add_right_cancel' (j * c + (c + r))
      rw [Nat.zero_add, ← Nat.add_assoc]
      apply h₁.trans
      convert h using 1
      rw [Nat.succ_mul]
      omega
    obtain ⟨z, hz, hzm, hzw⟩ := (hT w hw.le).mpr hw0 B
    let l := r + A.sup id
    refine ⟨z * R.b ^ l + r, ?_, ?_, ?_⟩
    · have := Nat.le_mul_of_pos_right z (Nat.pow_pos (n := l) R.base_pos)
      omega
    · have hd := Nat.modEq_zero_iff_dvd.mp hzm
      simpa only [zero_add] using (dvd_mul_of_dvd_left hd (R.b ^ l)).modEq_zero_nat.add_right r
    · intro i hi
      have hle : i ≤ A.sup id := Finset.le_sup (f := id) hi
      have hlt : r + i < R.b ^ l := lt_of_le_of_lt (Nat.add_le_add_left hle r) (R.large l)
      have hF : R.F c (z * R.b ^ l + r + i) = w + f i := by
        unfold f F
        rw [Nat.add_assoc _ r i, R.split _ l hlt, hzw, Nat.add_left_comm]
      have hphase : q + f i ≡ o + i [MOD g] := by
        apply ((hg.inv (r + i)).add_left c |>.add_left q).trans
        rw [← Nat.add_assoc c, ← Nat.add_assoc q]
        exact hq.add_right i
      rw [Function.iterate_succ_apply, hF, he _ (Finset.mem_image_of_mem f hi),
        (show (q + f i) % g = (o + i) % g from hphase)]

theorem routing (hg : R.Modulus g) (c : ℕ) : R.Routing g c := by
  intro L M k t hk ht
  simpa only [Finset.mem_range, Nat.zero_add] using
    R.finite_routing hg t ht (Finset.range L) 0 M k (by rw [Finset.card_range]; omega)

end Orbit.Rule
