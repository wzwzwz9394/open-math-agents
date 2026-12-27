import OMAReductions.R_OeisA1146_conjecture_R2_H1_R1_H3_R1

-- Step OeisA1146.conjecture.R2.H1.R1.H3.R1.H1: hypothesis H1 of reduction OeisA1146.conjecture.R2.H1.R1.H3.R1
-- Credit: @chrisneeley
-- H1 := ∀ k q p : ℕ, k ≤ 300 → p.Prime → 5 ≤ p →     4 * p ∣ k → 4 * p ^ 2 ≤ k →     k ^ 4 - 1 ∣ 2 ^ k - 1 →     q.Prime → q ∣ k - 1 → q % 4 = 3 →     2 * p ∣ q - 1 → 2 * p ∣ (k - 1) / q + 1 →     ((k - 1) / q) % 4 = 1 →     p ∣ orderOf (2 : ZMod q) →     False

theorem OMA.solution : OMA.R_OeisA1146_conjecture_R2_H1_R1_H3_R1.H1 := by
  intro k q p hk hp hp5 h4pk h4p2 hdiv hq hqk hq4 h2pq h2pm hm4 _
  have hp8 : p ≤ 8 := by nlinarith
  have hk100 : 100 ≤ k := by nlinarith
  have hk1 : 0 < k - 1 := by omega
  have hqk_le : q ≤ k - 1 := Nat.le_of_dvd hk1 hqk
  have hsmall : k = 100 ∨ k = 280 := by
    have hp_cases : p = 5 ∨ p = 7 := by
      interval_cases p
      · exact Or.inl rfl
      · exact absurd hp (by decide)
      · exact Or.inr rfl
      · exact absurd hp (by decide)
    rcases hp_cases with rfl | rfl
    · rcases h4pk with ⟨t, rfl⟩
      have ht : 5 ≤ t ∧ t ≤ 15 := by omega
      have hq_form : ∃ s ≤ 14, q = 20 * s + 11 := by
        rcases h2pq with ⟨u, hu⟩
        refine ⟨(q - 11) / 20, by omega, by omega⟩
      rcases hq_form with ⟨s, hs, rfl⟩
      have hdec : ∀ t ∈ Finset.Icc 5 15, ∀ s ∈ Finset.Icc 0 14,
          (20 * s + 11) ∣ (20 * t - 1) →
          10 ∣ ((20 * t - 1) / (20 * s + 11) + 1) →
          ((20 * t - 1) / (20 * s + 11)) % 4 = 1 →
          20 * t = 100 ∨ 20 * t = 280 := by decide
      exact hdec t (Finset.mem_Icc.mpr ht) s (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hs⟩) hqk h2pm hm4
    · rcases h4pk with ⟨t, rfl⟩
      have ht : 7 ≤ t ∧ t ≤ 10 := by omega
      have hq_form : ∃ s ≤ 10, q = 28 * s + 15 := by
        rcases h2pq with ⟨u, hu⟩
        refine ⟨(q - 15) / 28, by omega, by omega⟩
      rcases hq_form with ⟨s, hs, rfl⟩
      have hs0 : s ≠ 0 := by
        rintro rfl
        exact absurd hq (by decide)
      have hdec : ∀ t ∈ Finset.Icc 7 10, ∀ s ∈ Finset.Icc 1 10,
          (28 * s + 15) ∣ (28 * t - 1) →
          14 ∣ ((28 * t - 1) / (28 * s + 15) + 1) →
          ((28 * t - 1) / (28 * s + 15)) % 4 = 1 →
          False := by decide
      exact False.elim (hdec t (Finset.mem_Icc.mpr ht) s (Finset.mem_Icc.mpr ⟨by omega, hs⟩) hqk h2pm hm4)
  rcases hsmall with rfl | rfl
  · have h9 : 9 ∣ 2 ^ 100 - 1 := dvd_trans (by norm_num : 9 ∣ 100 ^ 4 - 1) hdiv
    exact absurd h9 (by norm_num)
  · have h9 : 9 ∣ 2 ^ 280 - 1 := dvd_trans (by norm_num : 9 ∣ 280 ^ 4 - 1) hdiv
    have hmod : 2 ^ 280 % 9 = 7 := by
      rw [show 280 = 6 * 46 + 4 from rfl, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
      norm_num
    have hpos : 1 ≤ 2 ^ 280 := Nat.one_le_pow _ _ (by omega)
    omega

