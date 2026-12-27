import OMAReductions.R_Erdos699_erdos_699_R1_H2_R2_H1_R1
import Mathlib

-- Reduction Erdos699.erdos_699.R1.H2.R2.H1.R1.H2.R1
-- Split the unbounded cubic tail at height h = 59 versus h >= 60.

namespace OMA.R_Erdos699_erdos_699_R1_H2_R2_H1_R1_H2_R1

private def Tall (h u j : ℕ) : Prop :=
  58 < h ∧ Odd u ∧ 3 * u ^ 3 < 2 ^ h ∧
  10 ^ 23 < 2 ^ h * u ∧ 3 < j ∧ 2 * j ≤ 2 ^ h * u ∧
  u * (2 ^ h * u - 1) ∣ 3 * j * (2 ^ h * u - j) ∧
  u * (2 ^ h * u - 1) * (2 ^ h * u - 2) ∣ j * (j - 1) * (j - 2)

private def Concl (h u j : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd ((2 ^ h * u).choose 3) ((2 ^ h * u).choose j)

def H1 : Prop := ∀ h u j : ℕ, Tall h u j → h = 59 → Concl h u j
def H2 : Prop := ∀ h u j : ℕ, Tall h u j → 60 ≤ h → Concl h u j

theorem main : H1 → H2 →
    OMA.R_Erdos699_erdos_699_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 h u j hgt ho hcube
  dsimp only
  intro hn hj hjn hd1 hd2
  have hbase : Tall h u j := ⟨hgt, ho, hcube, hn, hj, hjn, hd1, hd2⟩
  by_cases h59 : h = 59
  · exact h1 h u j hbase h59
  · have h60 : 60 ≤ h := by omega
    exact h2 h u j hbase h60

end OMA.R_Erdos699_erdos_699_R1_H2_R2_H1_R1_H2_R1
