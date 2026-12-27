import OMAReductions.R_Erdos931_erdos_931_variants_exists_prime_R4
import Mathlib

open Finset

-- Reduction Erdos931.erdos_931.variants.exists_prime.R4.H2.R1
-- Split the long-block final-prime step at b = 3 versus b >= 4.

namespace OMA.R_Erdos931_erdos_931_variants_exists_prime_R4_H2_R1

private def Concl (b m t : ℕ) : Prop :=
  let S := (∏ j ∈ Icc 1 b, (m + j)).primeFactors
  let r := S.sup (fun p => t % p)
  b ≤ r → r < t → (∃ q ∈ S, r < q ∧ q ∣ t) →
  (∀ x ∈ Icc (t - r) t, x.primeFactors ⊆ S) →
  ∃ p : ℕ, p.Prime ∧ t - (r + 1) ≤ p ∧ p ≤ m

def H1 : Prop := ∀ b m t : ℕ, 3 ≤ b → b = 3 → t ≤ m → Concl b m t
def H2 : Prop := ∀ b m t : ℕ, 3 ≤ b → 4 ≤ b → t ≤ m → Concl b m t

theorem main : H1 → H2 →
    OMA.R_Erdos931_erdos_931_variants_exists_prime_R4.H2 := by
  intro h1 h2 b m t hb htm
  by_cases hb3 : b = 3
  · exact h1 b m t hb hb3 htm
  · have hb4 : 4 ≤ b := by omega
    exact h2 b m t hb hb4 htm

end OMA.R_Erdos931_erdos_931_variants_exists_prime_R4_H2_R1
