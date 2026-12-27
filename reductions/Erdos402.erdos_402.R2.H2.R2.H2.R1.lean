import OMAReductions.R_Erdos402_erdos_402_R2_H2_R2

/-!
Split H2 at N = 300.
-/

namespace OMA.R_Erdos402_erdos_402_R2_H2_R2_H2_R1

open scoped Pointwise

def H1 : Prop :=
  ∀ N u v : ℕ, N ≤ 300 → 300000000 < N → N ≤ v → v ≤ 2 * N → u ≤ v →
    (N : ℝ) ≤ 60 * Real.log N ^ 2 * (Real.log N - 18) * ((v : ℝ) - u) →
    3 * ((v : ℝ) - u) ≤
      4 * Real.log v * (((Finset.Icc u v).filter Nat.Prime).card : ℝ)

def H2 : Prop :=
  ∀ N u v : ℕ, 300 < N → 300000000 < N → N ≤ v → v ≤ 2 * N → u ≤ v →
    (N : ℝ) ≤ 60 * Real.log N ^ 2 * (Real.log N - 18) * ((v : ℝ) - u) →
    3 * ((v : ℝ) - u) ≤
      4 * Real.log v * (((Finset.Icc u v).filter Nat.Prime).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos402_erdos_402_R2_H2_R2.H2 := by
  intro h1 h2 N u v
  by_cases h : N ≤ 300
  · exact h1 N u v h
  · exact h2 N u v (Nat.lt_of_not_ge h)

end OMA.R_Erdos402_erdos_402_R2_H2_R2_H2_R1
