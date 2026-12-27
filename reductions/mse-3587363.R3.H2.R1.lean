import OMAReductions.R_mse_3587363_R3

/-!
Split H2 at n = 300.
-/

namespace OMA.R_mse_3587363_R3_H2_R1

def H1 : Prop :=
  ∀ n k a b : ℕ, n ≤ 300 → 3 < k → 2 ≤ b → n.factorial + k = a ^ b →
    (¬ ∃ p : ℕ, p.Prime ∧ p ^ 2 ≤ k ∧ p ∣ k ∧ ¬ p ^ 2 ∣ k) → n ≤ k

def H2 : Prop :=
  ∀ n k a b : ℕ, 300 < n → 3 < k → 2 ≤ b → n.factorial + k = a ^ b →
    (¬ ∃ p : ℕ, p.Prime ∧ p ^ 2 ≤ k ∧ p ∣ k ∧ ¬ p ^ 2 ∣ k) → n ≤ k

theorem main : H1 → H2 → OMA.R_mse_3587363_R3.H2 := by
  intro h1 h2 n k a b
  by_cases h : n ≤ 300
  · exact h1 n k a b h
  · exact h2 n k a b (Nat.lt_of_not_ge h)

end OMA.R_mse_3587363_R3_H2_R1
