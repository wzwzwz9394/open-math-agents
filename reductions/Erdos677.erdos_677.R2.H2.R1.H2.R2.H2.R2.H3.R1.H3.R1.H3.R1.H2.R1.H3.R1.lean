import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H3_R1_H3_R1_H3_R1_H2_R1

/-!
Split H3 at m = 300.
-/

namespace OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1

open Finset

def H1 : Prop :=
  ∀ m n k : ℕ, m ≤ 300 → 16416 ≤ k → 2 ^ 32 < n → m ≥ n + k → 5 * k < m →
    m ≤ n + 4 * k → k ^ 12 < m + k →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

def H2 : Prop :=
  ∀ m n k : ℕ, 300 < m → 16416 ≤ k → 2 ^ 32 < n → m ≥ n + k → 5 * k < m →
    m ≤ n + 4 * k → k ^ 12 < m + k →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro h1 h2 m n k
  by_cases h : m ≤ 300
  · exact h1 m n k h
  · exact h2 m n k (Nat.lt_of_not_ge h)

end OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
