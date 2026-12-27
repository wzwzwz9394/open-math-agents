import OMAReductions.R_Erdos699_erdos_699_R1_H2_R3_H1_R1_H1_R1
import Mathlib

-- Reduction Erdos699.erdos_699.R1.H2.R3.H1.R1.H1.R1.H2.R1
-- Split the odd-index Kummer carry lemma at m = 3 versus m >= 4.

namespace OMA.R_Erdos699_erdos_699_R1_H2_R3_H1_R1_H1_R1_H2_R1

private def Carries (n j : ℕ) : Prop :=
  ∃ p a b : ℕ, p.Prime ∧ 3 ≤ p ∧ 0 < a ∧ 0 < b ∧
    n % p ^ a < 3 % p ^ a ∧ n % p ^ b < j % p ^ b

def H1 : Prop :=
  ∀ m j : ℕ, 3 ≤ m → 4 < j → 2 * j < 2 ^ (2 * m + 1) → 2 ^ (2 * m + 1) ≤ j ^ 2 →
    (2 ^ (2 * m + 1) - 1) ∣ 27 * j * (2 ^ (2 * m + 1) - j) →
    (2 ^ (2 * m + 1) - 1) * (2 ^ (2 * m) - 1) ∣
      81 * j * (2 ^ (2 * m + 1) - j) * (2 ^ (2 * m + 1) - 2 * j) →
    m = 3 → Carries (2 ^ (2 * m + 1)) j

def H2 : Prop :=
  ∀ m j : ℕ, 3 ≤ m → 4 < j → 2 * j < 2 ^ (2 * m + 1) → 2 ^ (2 * m + 1) ≤ j ^ 2 →
    (2 ^ (2 * m + 1) - 1) ∣ 27 * j * (2 ^ (2 * m + 1) - j) →
    (2 ^ (2 * m + 1) - 1) * (2 ^ (2 * m) - 1) ∣
      81 * j * (2 ^ (2 * m + 1) - j) * (2 ^ (2 * m + 1) - 2 * j) →
    4 ≤ m → Carries (2 ^ (2 * m + 1)) j

theorem main : H1 → H2 →
    OMA.R_Erdos699_erdos_699_R1_H2_R3_H1_R1_H1_R1.H2 := by
  intro h1 h2 m j hm hj hle hsq hd1 hd2
  by_cases hm3 : m = 3
  · exact h1 m j hm hj hle hsq hd1 hd2 hm3
  · have hm4 : 4 ≤ m := by omega
    exact h2 m j hm hj hle hsq hd1 hd2 hm4

end OMA.R_Erdos699_erdos_699_R1_H2_R3_H1_R1_H1_R1_H2_R1
