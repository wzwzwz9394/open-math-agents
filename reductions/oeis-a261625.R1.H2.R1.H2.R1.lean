import OMAReductions.R_oeis_a261625_R1_H2_R1

/-!
Split H2 at n = 1301.
-/

namespace OMA.R_oeis_a261625_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1001 < n → n ≤ 1301 → n % 3 ≠ 2 →
    ¬ (n + 1).Prime → ¬ (2 * n + 1).Prime →
    ∃ k r : ℕ, (r = 4 ∨ r = 6) ∧ 6 * k + r + 1 ≤ n ∧
      (6 * k + r + 1).Prime ∧
      ((6 * k + r) * n + 1).Coprime ((6 * k + r) * n + 1).sqrt.factorial

def H2 : Prop :=
  ∀ n : ℕ, 1301 < n → n % 3 ≠ 2 →
    ¬ (n + 1).Prime → ¬ (2 * n + 1).Prime →
    ∃ k r : ℕ, (r = 4 ∨ r = 6) ∧ 6 * k + r + 1 ≤ n ∧
      (6 * k + r + 1).Prime ∧
      ((6 * k + r) * n + 1).Coprime ((6 * k + r) * n + 1).sqrt.factorial

theorem main : H1 → H2 → OMA.R_oeis_a261625_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 1301
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a261625_R1_H2_R1_H2_R1
