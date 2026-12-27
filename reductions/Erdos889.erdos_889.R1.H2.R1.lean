import OMAReductions.R_Erdos889_erdos_889_R1

namespace OMA.R_Erdos889_erdos_889_R1_H2_R1

open Finset

/-- A fixed power band can carry arbitrarily large reciprocal prime mass.
This follows from Mertens' second theorem by taking the exponent large. -/
def H1 : Prop :=
  ∀ M : ℕ, ∃ A K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
    (M : ℚ) + 1 ≤ ∑ p ∈ (Ioc K (K ^ A)).filter Nat.Prime, (1 : ℚ) / p

/-- For each fixed exponent, every sufficiently late starting point admits
a block of at least the prescribed length where the aggregate deficit in
counts of multiples across the prime band is at most the block length. -/
def H2 : Prop :=
  ∀ A L : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ K : ℕ, L ≤ K ∧
    (∑ p ∈ (Ioc K (K ^ A)).filter Nat.Prime,
      ((K : ℚ) / p - ((range K).filter (fun k => p ∣ n + k)).card)) ≤ (K : ℚ)

theorem main : H1 → H2 → OMA.R_Erdos889_erdos_889_R1.H2 := by
  intro mass deficit M
  obtain ⟨A, B, hB⟩ := mass M
  obtain ⟨N, hN⟩ := deficit A (B + 1)
  refine ⟨N + 1, ?_⟩
  intro n hn
  obtain ⟨K, hK, hd⟩ := hN n (by omega)
  let P := (Ioc K (K ^ A)).filter Nat.Prime
  have hm := mul_le_mul_of_nonneg_left (hB K (by omega)) (Nat.cast_nonneg (α := ℚ) K)
  rw [mul_sum] at hm
  simp only [← mul_div_assoc, mul_one] at hm
  rw [sum_sub_distrib] at hd
  have lower : (K : ℚ) * M ≤
      ∑ p ∈ P, (((range K).filter (fun k => p ∣ n + k)).card : ℚ) := by
    dsimp [P]
    linarith
  have swap : (∑ p ∈ P, (((range K).filter (fun k => p ∣ n + k)).card : ℚ)) =
      ∑ k ∈ range K, ((P.filter (fun p => p ∣ n + k)).card : ℚ) := by
    simp only [← sum_boole, sum_comm (s := P) (t := range K)]
  rw [swap] at lower
  by_contra! bad
  have upper : (∑ k ∈ range K, ((P.filter (fun p => p ∣ n + k)).card : ℚ)) <
      ∑ _k ∈ range K, (M : ℚ) := by
    apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega))
    intro k hk
    have sub : P.filter (fun p => p ∣ n + k) ⊆
        (n + k).primeFactors.filter (fun p => k < p) := by
      intro p hp
      obtain ⟨hpP, hdvd⟩ := mem_filter.mp hp
      obtain ⟨hi, hprime⟩ := mem_filter.mp hpP
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime, hdvd, by omega⟩,
        lt_trans (mem_range.mp hk) (mem_Ioc.mp hi).1⟩
    exact_mod_cast lt_of_le_of_lt (card_le_card sub) (bad k)
  rw [sum_const, card_range, nsmul_eq_mul] at upper
  exact (not_lt_of_ge lower) upper

end OMA.R_Erdos889_erdos_889_R1_H2_R1
