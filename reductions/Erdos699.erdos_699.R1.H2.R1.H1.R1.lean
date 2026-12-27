import OMAReductions.R_Erdos699_erdos_699_R1_H2_R1
import Mathlib

-- Reduction Erdos699.erdos_699.R1.H2.R1.H1.R1
-- Split the far-range step at lower index i = 3 versus i >= 4.

namespace OMA.R_Erdos699_erdos_699_R1_H2_R1_H1_R1

private def Concl (n i j : ℕ) : Prop :=
  ∃ p a b : ℕ, p.Prime ∧ i ≤ p ∧ 0 < a ∧ 0 < b ∧
    n % p ^ a < i % p ^ a ∧ n % p ^ b < j % p ^ b

def H1 : Prop := ∀ n i j : ℕ, 3 ≤ i → i = 3 → i < j → j ≤ n / 2 →
  n ^ 2 ≤ j ^ 3 → 3 * i < 2 * j → Concl n i j

def H2 : Prop := ∀ n i j : ℕ, 3 ≤ i → 4 ≤ i → i < j → j ≤ n / 2 →
  n ^ 2 ≤ j ^ 3 → 3 * i < 2 * j → Concl n i j

theorem main : H1 → H2 → OMA.R_Erdos699_erdos_699_R1_H2_R1.H1 := by
  intro h1 h2 n i j hi hij hjn hsq hfar
  by_cases h3 : i = 3
  · exact h1 n i j hi h3 hij hjn hsq hfar
  · have h4 : 4 ≤ i := by omega
    exact h2 n i j hi h4 hij hjn hsq hfar

end OMA.R_Erdos699_erdos_699_R1_H2_R1_H1_R1
