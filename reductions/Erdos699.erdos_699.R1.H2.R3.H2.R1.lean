import OMAReductions.R_Erdos699_erdos_699_R1_H2_R3
import Mathlib

-- Reduction Erdos699.erdos_699.R1.H2.R3.H2.R1
-- Split the higher-column digit-containment leaf at i = 4 versus i >= 5.

namespace OMA.R_Erdos699_erdos_699_R1_H2_R3_H2_R1

private def Concl (n i j : ℕ) : Prop :=
  ∃ p a b : ℕ, p.Prime ∧ i ≤ p ∧ 0 < a ∧ 0 < b ∧
    n % p ^ a < i % p ^ a ∧ n % p ^ b < j % p ^ b

def H1 : Prop := ∀ n i j : ℕ, 4 ≤ i → i = 4 → i < j → j ≤ n / 2 → n ≤ j ^ 2 →
  3 * i < 2 * j →
  (∀ r p : ℕ, r < i → p.Prime → i ≤ p →
    let q := p ^ (n - r).factorization p
    i < q → j % q ≤ r) →
  Concl n i j

def H2 : Prop := ∀ n i j : ℕ, 4 ≤ i → 5 ≤ i → i < j → j ≤ n / 2 → n ≤ j ^ 2 →
  3 * i < 2 * j →
  (∀ r p : ℕ, r < i → p.Prime → i ≤ p →
    let q := p ^ (n - r).factorization p
    i < q → j % q ≤ r) →
  Concl n i j

theorem main : H1 → H2 → OMA.R_Erdos699_erdos_699_R1_H2_R3.H2 := by
  intro h1 h2 n i j hi hij hjn hsq hfar hdigit
  by_cases h4 : i = 4
  · exact h1 n i j hi h4 hij hjn hsq hfar hdigit
  · have h5 : 5 ≤ i := by omega
    exact h2 n i j hi h5 hij hjn hsq hfar hdigit

end OMA.R_Erdos699_erdos_699_R1_H2_R3_H2_R1
