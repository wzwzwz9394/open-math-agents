import OMAReductions.R_Erdos242_erdos_242_variants_schinzel_generalization_R3

/-!
H1 is the explicit class n = ax - 1. After subtracting 1/x, split
1/(nx) into 1/(nx+1) and 1/(nx(nx+1)).
H2 asks only for the remaining large prime powers, uniformly in the base
and exponent. Every n above B! has a prime power divisor above B, since
otherwise the prime power criterion for divisibility gives n ∣ B!.
Scaling all three denominators by the complementary factor finishes.
-/

namespace OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R3_H3_R1

def H1 : Prop :=
  ∀ a n : ℕ, 5 ≤ a → 2 ≤ n → a ∣ n + 1 →
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (a / n : ℚ) = 1 / x + 1 / y + 1 / z

def H2 : Prop :=
  ∀ a : ℕ, 5 ≤ a → ∃ B : ℕ, ∀ p k : ℕ, Nat.Prime p → 0 < k →
    B < p ^ k → ¬ a ∣ p ^ k + 1 →
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (a / (p ^ k : ℕ) : ℚ) = 1 / x + 1 / y + 1 / z

theorem main : H1 → H2 → OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R3.H3 := by
  intro h1 h2 a ha
  obtain ⟨B, hB⟩ := h2 a ha
  refine Filter.eventually_atTop.2 ⟨(B + 1).factorial + 1, ?_⟩
  intro n hn
  have hn0 : 0 < n := by omega
  have large : ∃ p k : ℕ, Nat.Prime p ∧ p ^ k ∣ n ∧ B + 1 < p ^ k := by
    by_contra! h
    have hd : n ∣ (B + 1).factorial := by
      refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2 fun p k hp hd => ?_
      exact Nat.dvd_factorial (pow_pos hp.pos k) (h p k hp hd)
    have := Nat.le_of_dvd (Nat.factorial_pos _) hd
    omega
  obtain ⟨p, k, hp, hd, hl⟩ := large
  have hk : 0 < k := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hl
  have sol : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (a / (p ^ k : ℕ) : ℚ) = 1 / x + 1 / y + 1 / z := by
    by_cases hc : a ∣ p ^ k + 1
    · exact h1 a _ ha (by omega) hc
    · exact hB p k hp hk (by omega) hc
  obtain ⟨x, y, z, hx, hy, hz, he⟩ := sol
  obtain ⟨m, rfl⟩ := hd
  have hm : 0 < m := Nat.pos_of_mul_pos_left hn0
  refine ⟨x * m, y * m, z * m, Nat.mul_pos hx hm,
    Nat.mul_lt_mul_of_pos_right hy hm, Nat.mul_lt_mul_of_pos_right hz hm, ?_⟩
  simp only [Nat.cast_mul, ← div_div, ← add_div]
  rw [he]

end OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R3_H3_R1
