import OMAReductions.R_Erdos699_erdos_699_R1_H2_R3_H1_R1
import Mathlib

-- Reduction Erdos699.erdos_699.R1.H2.R3.H1.R1.H2.R1
-- Split the odd-part cubic leaf at h = 2 versus h >= 3.

namespace OMA.R_Erdos699_erdos_699_R1_H2_R3_H1_R1_H2_R1

private def PriorBounds (n j : ℕ) : Prop :=
  let C := 3 * 2 ^ (n.factorization 2)
  ∃ d : ℕ, 0 < d ∧ 2 * d < C ∧ C * j = n * d ∧
    (n - 1) ∣ 3 * (d * (C - d)) ∧ 4 * (n - 1) ≤ 3 * C ^ 2 ∧
    (4 ∣ n → (n - 1) * ((n - 2) / 2) ∣ 3 * (d * (C - d) * (C - 2 * d)) ∧
      4 * ((n - 1) * ((n - 2) / 2)) ≤ 3 * C ^ 3)

private def Carries (n j : ℕ) : Prop :=
  ∃ p a b : ℕ, p.Prime ∧ 3 ≤ p ∧ 0 < a ∧ 0 < b ∧
    n % p ^ a < 3 % p ^ a ∧ n % p ^ b < j % p ^ b

def H1 : Prop := ∀ h u j : ℕ, 2 ≤ h → h = 2 → 3 ≤ u → Odd u →
  3 * u ^ 3 < 2 ^ h → 4 < j → 2 * j ≤ 2 ^ h * u → 2 ^ h * u ≤ j ^ 2 →
  PriorBounds (2 ^ h * u) j → Carries (2 ^ h * u) j

def H2 : Prop := ∀ h u j : ℕ, 2 ≤ h → 3 ≤ h → 3 ≤ u → Odd u →
  3 * u ^ 3 < 2 ^ h → 4 < j → 2 * j ≤ 2 ^ h * u → 2 ^ h * u ≤ j ^ 2 →
  PriorBounds (2 ^ h * u) j → Carries (2 ^ h * u) j

theorem main : H1 → H2 →
    OMA.R_Erdos699_erdos_699_R1_H2_R3_H1_R1.H2 := by
  intro h1 h2 h u j hh hu2 hu hodd hcube hj hle hsq
  by_cases hh2 : h = 2
  · exact h1 h u j hh hh2 hu2 hu hodd hcube hj hle hsq
  · have hh3 : 3 ≤ h := by omega
    exact h2 h u j hh hh3 hu2 hu hodd hcube hj hle hsq

end OMA.R_Erdos699_erdos_699_R1_H2_R3_H1_R1_H2_R1
