import OMAReductions.R_OeisA67720_prime_add_one_of_a_R2_H2_R1

-- Step OeisA67720.prime_add_one_of_a.R2.H2.R1.H1: hypothesis H1 of reduction OeisA67720.prime_add_one_of_a.R2.H2.R1
-- Credit: @chrisneeley
-- H1 := ∀ k p a : ℕ, k ≤ 300 → 3 ≤ k → p.Prime → Odd p → 2 ≤ a → k + 1 = p ^ a →     (k ^ 2 + 1).totient = k * (k + 1).totient →     Squarefree (k ^ 2 + 1) →     3 ≤ (k ^ 2 + 1).primeFactors.card →     (k ^ 2 + 1).primeFactors.card < 2 * a →     (∀ q ∈ (k ^ 2 + 1).primeFactors, p < q ∧ q % 4 = 1) →     (∃ q ∈ (k ^ 2 + 1).primeFactors, p ∣ q - 1) →     64 ∣ k * (k + 1).totient → False

theorem OMA.solution : OMA.R_OeisA67720_prime_add_one_of_a_R2_H2_R1.H1 := by
  intro k p a hk300 hk3 hp hodd ha hka _ _ _ _ hall _ h64
  have hp3 : 3 ≤ p := by
    have h2 := hp.two_le
    rcases hodd with ⟨m, hm⟩
    omega
  have hp2_le : p ^ 2 ≤ p ^ a := Nat.pow_le_pow_right (by omega) ha
  have hp17 : p ≤ 17 := by nlinarith
  have ha5 : a ≤ 5 := by
    by_contra h
    push_neg at h
    have h1 : 3 ^ 6 ≤ 3 ^ a := Nat.pow_le_pow_right (by decide) h
    have h2 : 3 ^ a ≤ p ^ a := Nat.pow_le_pow_left hp3 a
    omega
  have hphi : (k + 1).totient = p ^ (a - 1) * (p - 1) := by
    rw [hka, Nat.totient_prime_pow hp (by omega)]
  rw [hphi] at h64
  have hk_eq : k = p ^ a - 1 := by omega
  by_cases h17 : p = 17 ∧ a = 2
  · rcases h17 with ⟨rfl, rfl⟩
    have hk288 : k = 288 := by omega
    subst hk288
    have h5mem : 5 ∈ (288 ^ 2 + 1).primeFactors := by
      rw [Nat.mem_primeFactors]
      exact ⟨by decide, by decide, by decide⟩
    have hlt := (hall 5 h5mem).1
    omega
  · have hdec : ∀ p ∈ Finset.Icc 3 17, ∀ a ∈ Finset.Icc 2 5,
        p % 2 = 1 → (p ≠ 9 ∧ p ≠ 15) → p ^ a ≤ 301 → ¬ (p = 17 ∧ a = 2) →
        ¬ (64 ∣ (p ^ a - 1) * (p ^ (a - 1) * (p - 1))) := by decide
    have hpmod2 : p % 2 = 1 := by rcases hodd with ⟨m, hm⟩; omega
    have hp915 : p ≠ 9 ∧ p ≠ 15 := ⟨by rintro rfl; exact absurd hp (by decide), by rintro rfl; exact absurd hp (by decide)⟩
    rw [hk_eq] at h64
    exact hdec p (Finset.mem_Icc.mpr ⟨hp3, hp17⟩) a (Finset.mem_Icc.mpr ⟨ha, ha5⟩) hpmod2 hp915 (by omega) h17 h64

