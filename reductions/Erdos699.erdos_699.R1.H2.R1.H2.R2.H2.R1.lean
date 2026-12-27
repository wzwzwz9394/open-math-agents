import OMAReductions.R_Erdos699_erdos_699_R1_H2_R1_H2_R2
import Mathlib

open scoped BigOperators

-- Reduction Erdos699.erdos_699.R1.H2.R1.H2.R2.H2.R1
-- Split the exponent-32 contradiction by parity of n.

namespace OMA.R_Erdos699_erdos_699_R1_H2_R1_H2_R2_H2_R1

def H1 : Prop := ∀ n j : ℕ, j ≤ n / 2 → n ≤ j ^ 2 → j ^ 3 < n ^ 2 →
    n ^ 21 ≤ j ^ 32 → 96 < 2 * j → Even n →
    (∀ u < 32, ∀ p ∈ (n - u).primeFactors, 32 ≤ p →
      let q := p ^ (n - u).factorization p
      32 < q → j % q + (n - j) % q = u ∧ ¬ p ∣ (n / q).choose (j / q)) →
    False

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in

def H2 : Prop := ∀ n j : ℕ, j ≤ n / 2 → n ≤ j ^ 2 → j ^ 3 < n ^ 2 →
    n ^ 21 ≤ j ^ 32 → 96 < 2 * j → Odd n →
    (∀ u < 32, ∀ p ∈ (n - u).primeFactors, 32 ≤ p →
      let q := p ^ (n - u).factorization p
      32 < q → j % q + (n - j) % q = u ∧ ¬ p ∣ (n / q).choose (j / q)) →
    False

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in

theorem main : H1 → H2 →
    OMA.R_Erdos699_erdos_699_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 n j hjn hsq hfar hpow hbig hno
  by_cases he : Even n
  · exact h1 n j hjn hsq hfar hpow hbig he hno
  · have ho : Odd n := Nat.not_even_iff_odd.mp he
    exact h2 n j hjn hsq hfar hpow hbig ho hno

end OMA.R_Erdos699_erdos_699_R1_H2_R1_H2_R2_H2_R1
