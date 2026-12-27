import OMAReductions.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R2_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n k b t e : ℕ, n ≤ 300 → 16 < n → 2 ≤ k → k < b → 7 ≤ b → b ≤ n - k →
    (∀ p : ℕ, p.Prime → p ∣ n.choose k → p ≤ b) →
    n.choose k = (b.factorial / k.factorial) * t →
    (∀ p : ℕ, p.Prime → p ∣ t → p.factorial ∣ t) →
    2 ^ e ∣ t → b ^ (2 * e) < t

def H2 : Prop :=
  ∀ n k b t e : ℕ, 300 < n → 16 < n → 2 ≤ k → k < b → 7 ≤ b → b ≤ n - k →
    (∀ p : ℕ, p.Prime → p ∣ n.choose k → p ≤ b) →
    n.choose k = (b.factorial / k.factorial) * t →
    (∀ p : ℕ, p.Prime → p ∣ t → p.factorial ∣ t) →
    2 ^ e ∣ t → b ^ (2 * e) < t

theorem main : H1 → H2 → OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 n k b t e
  by_cases h : n ≤ 300
  · exact h1 n k b t e h
  · exact h2 n k b t e (Nat.lt_of_not_ge h)

end OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R2_H2_R1_H2_R1
