import OMAReductions.R_Erdos317_erdos_317_variants_claim2_R1_H2_R1
import Mathlib

open Filter Finset

-- Reduction Erdos317.erdos_317.variants.claim2.R1.H2.R1.H1.R1
-- Split the prime-predecessor obstruction at u = 2 versus u >= 3.

namespace OMA.R_Erdos317_erdos_317_variants_claim2_R1_H2_R1_H1_R1

def H1 : Prop := ∀ᶠ u : ℕ in atTop, u.Prime → u = 2 →
    let n := u - 1
    ∃ q ∈ Nat.primesLE n, ¬ ∃ δ : Fin n → ℤ,
        (∀ i, δ i = -1 ∨ δ i = 0 ∨ δ i = 1) ∧
        (∀ i, ¬ (q ^ Nat.log q n ∣ i.val + 1) → δ i = 0) ∧
        (q : ℤ) ∣ 1 - ∑ i : Fin n, δ i * ((Nat.lcmUpto n / (i.val + 1) : ℕ) : ℤ)

def H2 : Prop := ∀ᶠ u : ℕ in atTop, u.Prime → 3 ≤ u →
    let n := u - 1
    ∃ q ∈ Nat.primesLE n, ¬ ∃ δ : Fin n → ℤ,
        (∀ i, δ i = -1 ∨ δ i = 0 ∨ δ i = 1) ∧
        (∀ i, ¬ (q ^ Nat.log q n ∣ i.val + 1) → δ i = 0) ∧
        (q : ℤ) ∣ 1 - ∑ i : Fin n, δ i * ((Nat.lcmUpto n / (i.val + 1) : ℕ) : ℤ)

theorem main : H1 → H2 →
    OMA.R_Erdos317_erdos_317_variants_claim2_R1_H2_R1.H1 := by
  intro h1 h2
  filter_upwards [h1, h2] with u hu1 hu2 hp
  by_cases hu_eq2 : u = 2
  · exact hu1 hp hu_eq2
  · have hu3 : 3 ≤ u := by
      have := hp.two_le
      omega
    exact hu2 hp hu3

end OMA.R_Erdos317_erdos_317_variants_claim2_R1_H2_R1_H1_R1
