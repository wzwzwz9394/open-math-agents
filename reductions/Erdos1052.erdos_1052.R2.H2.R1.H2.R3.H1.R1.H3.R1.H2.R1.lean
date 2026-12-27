import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R1_H3_R1

/-!
Split H2 at q = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R1_H3_R1_H2_R1

open Finset
open Finset
open Finset
open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ q k₀ j : ℕ, q ≤ 300 → q.Prime → q ≠ 2 → 2 ≤ k₀ → 1 ≤ j → 2 ^ (k₀ - 1) < q ^ j →
    {a : ℕ | Odd a ∧ k₀ ≤ a ∧ ¬ q ∣ 2 ^ a + 1 ∧ Squarefree (2 ^ a + 1) ∧
      ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
        2 ^ a + 1 ∣ ∏ p ∈ S', p ∧ q ^ j ∣ ∏ p ∈ S', (1 + p) ∧
        (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p ∧
        (∑ p ∈ S', (1 + p).factorization 2) = a + 1 - k₀ ∧
        (∏ p ∈ S', ordCompl[2] (1 + p)) ∣ q ^ j * (∏ p ∈ S', p) ∧
        (∀ p ∈ S', 2 * ordCompl[2] (1 + p) ≤ 1 + p ∧ ordCompl[2] (1 + p) < p) ∧
        q%3=2 ∧ a.primeFactors.card ≤ j ∧ (7∣a → q=11) ∧ (13∣a → q=683) ∧
        (19∣a → q=43691) ∧ ∀ ℓ∈a.primeFactors, ℓ%6=1 ∧ ∃ r∈S', r≠3 ∧ r%8=3 ∧
          r∣2^ℓ+1 ∧ q∣1+r ∧ orderOf (-2 : ZMod r)=ℓ}.Finite

def H2 : Prop :=
  ∀ q k₀ j : ℕ, 300 < q → q.Prime → q ≠ 2 → 2 ≤ k₀ → 1 ≤ j → 2 ^ (k₀ - 1) < q ^ j →
    {a : ℕ | Odd a ∧ k₀ ≤ a ∧ ¬ q ∣ 2 ^ a + 1 ∧ Squarefree (2 ^ a + 1) ∧
      ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
        2 ^ a + 1 ∣ ∏ p ∈ S', p ∧ q ^ j ∣ ∏ p ∈ S', (1 + p) ∧
        (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p ∧
        (∑ p ∈ S', (1 + p).factorization 2) = a + 1 - k₀ ∧
        (∏ p ∈ S', ordCompl[2] (1 + p)) ∣ q ^ j * (∏ p ∈ S', p) ∧
        (∀ p ∈ S', 2 * ordCompl[2] (1 + p) ≤ 1 + p ∧ ordCompl[2] (1 + p) < p) ∧
        q%3=2 ∧ a.primeFactors.card ≤ j ∧ (7∣a → q=11) ∧ (13∣a → q=683) ∧
        (19∣a → q=43691) ∧ ∀ ℓ∈a.primeFactors, ℓ%6=1 ∧ ∃ r∈S', r≠3 ∧ r%8=3 ∧
          r∣2^ℓ+1 ∧ q∣1+r ∧ orderOf (-2 : ZMod r)=ℓ}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R1_H3_R1.H2 := by
  intro h1 h2 q k₀ j
  by_cases h : q ≤ 300
  · exact h1 q k₀ j h
  · exact h2 q k₀ j (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R1_H3_R1_H2_R1
