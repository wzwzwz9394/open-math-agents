import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R4_H1_R1_H1_R1

/-!
Split H1 at k = 305.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R4_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → k ≤ 305 → ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ 2 * k → p ^ ((k + 1) ^ 2) ∣ n + 1) ∧
    ∀ i : ℕ, i ≤ k → ∀ p : ℕ, p.Prime → 2 * k < p → p ∣ n - i →
      ¬ p ^ 2 ∣ n - i ∧ ∃ j : ℕ, p ^ j ≤ 2 * ((n - i) % p ^ j)

def H2 : Prop :=
  ∀ k : ℕ, 305 < k → ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ 2 * k → p ^ ((k + 1) ^ 2) ∣ n + 1) ∧
    ∀ i : ℕ, i ≤ k → ∀ p : ℕ, p.Prime → 2 * k < p → p ∣ n - i →
      ¬ p ^ 2 ∣ n - i ∧ ∃ j : ℕ, p ^ j ≤ 2 * ((n - i) % p ^ j)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R4_H1_R1_H1_R1.H1 := by
  intro h1 h2 k hn
  by_cases h : k ≤ 305
  · exact h1 k hn h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R4_H1_R1_H1_R1_H1_R1
