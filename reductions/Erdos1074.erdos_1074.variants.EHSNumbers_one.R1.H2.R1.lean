import OMAReductions.R_Erdos1074_erdos_1074_variants_EHSNumbers_one_R1

namespace OMA.R_Erdos1074_erdos_1074_variants_EHSNumbers_one_R1_H2_R1

open Filter

/-- Finite sieve. By CRT the surviving proportion is the product of
(1 - 1/q), which can be made arbitrarily small by Euler's product. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ s : Finset ℕ, (∀ q ∈ s, Nat.Prime q ∧ 2 < q) ∧
    ∀ᶠ n : ℕ in atTop, K * {m : ℕ | m < n ∧ (m = 0 ∨ ∀ q ∈ s, ¬ q ∣ m)}.ncard ≤ n

/-- For each fixed odd prime, multiples whose factorial plus one has
all prime factors in the identity residue class are sparse. -/
def H2 : Prop :=
  ∀ q : ℕ, Nat.Prime q → 2 < q → ∀ K : ℕ,
    ∀ᶠ n : ℕ in atTop, K * {m : ℕ | m < n ∧ q ∣ m ∧ ∀ p : ℕ, p.Prime → p ∣ Nat.factorial m + 1 → Nat.ModEq q p 1}.ncard ≤ n

theorem main : H1 → H2 → OMA.R_Erdos1074_erdos_1074_variants_EHSNumbers_one_R1.H2 := by
  intro h₁ h₂ M
  let missed (s : Finset ℕ) (n : ℕ) : Set ℕ :=
    {m | m < n ∧ (m = 0 ∨ ∀ q ∈ s, ¬ q ∣ m)}
  let exceptional (n q : ℕ) : Set ℕ :=
    {m | m < n ∧ q ∣ m ∧ ∀ p : ℕ, p.Prime → p ∣ Nat.factorial m + 1 → Nat.ModEq q p 1}
  obtain ⟨s, hs, ha⟩ := h₁ (2 * M)
  have hb : ∀ᶠ n in atTop, ∀ q ∈ s,
      s.card * (2 * M) * (exceptional n q).ncard ≤ n :=
    (eventually_all_finset s).2 fun q hq => h₂ q (hs q hq).1 (hs q hq).2 _
  apply eventually_atTop.1
  filter_upwards [ha, hb] with n hn he
  let U := ⋃ q ∈ s, exceptional n q
  let C := Erdos1074.EHSNumbers ∩ Set.Iio n
  have cover : Set.Iio n ⊆ C ∪ missed s n ∪ U := by
    intro m hm
    by_cases hc : m ∈ Erdos1074.EHSNumbers
    · exact Or.inl (Or.inl ⟨hc, hm⟩)
    by_cases hd : m = 0 ∨ ∀ q ∈ s, ¬ q ∣ m
    · exact Or.inl (Or.inr ⟨hm, hd⟩)
    push Not at hd
    obtain ⟨hm0, q, hq, hdiv⟩ := hd
    refine Or.inr (Set.mem_iUnion₂.mpr ⟨q, hq, hm, hdiv, ?_⟩)
    intro p hp hfac
    by_contra h
    exact hc ⟨Nat.one_le_iff_ne_zero.mpr hm0, p, hp,
      fun hmod => h (Nat.ModEq.of_dvd hdiv hmod), hfac⟩
  have fin : (C ∪ missed s n ∪ U).Finite := by
    apply (Set.finite_Iio n).subset
    rintro m ((hc | hd) | hu)
    · exact hc.2
    · exact hd.1
    · obtain ⟨q, _, hq⟩ := Set.mem_iUnion₂.mp hu
      exact hq.1
  have count : n ≤ C.ncard + {m | m < n ∧ (m = 0 ∨ ∀ q ∈ s, ¬ q ∣ m)}.ncard + U.ncard := by
    simpa using (Set.ncard_le_ncard cover fin).trans
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _))
  have bound : 2 * M * U.ncard ≤ n := by
    by_cases h : s.card = 0
    · simp [U, Finset.card_eq_zero.mp h]
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero h)
    rw [← mul_assoc]
    apply (Nat.mul_le_mul_left _ (s.set_ncard_biUnion_le (exceptional n))).trans
    rw [Finset.mul_sum]
    simpa using Finset.sum_le_sum he
  change M * n ≤ M * C.ncard + n
  have total := Nat.mul_le_mul_left (2 * M) count
  simp only [mul_add, mul_assoc] at total hn bound
  omega

end OMA.R_Erdos1074_erdos_1074_variants_EHSNumbers_one_R1_H2_R1
