import OMAReductions.R_Erdos317_erdos_317_variants_claim2_R1_H2_R1_H2_R1
import Mathlib

open Filter Finset

-- Reduction Erdos317.erdos_317.variants.claim2.R1.H2.R1.H2.R1.H2.R1
-- Split the prime-power exceptional-prime bound at exponent e = 2 versus e >= 3.

namespace OMA.R_Erdos317_erdos_317_variants_claim2_R1_H2_R1_H2_R1_H2_R1

private def Bound (u : ℕ) (P : ℕ → ℕ → Prop) : Prop :=
  let n := u - 1
  let upper := (Nat.primesLE n).filter fun q => n < 2 * q
  (upper.filter fun q =>
    let w : ℤ := (Nat.lcmUpto n / q : ℕ)
    (q : ℤ) ∣ 1 - w ∨ (q : ℤ) ∣ 1 + w).card ≤ n / (4 * Nat.log 2 n)

def H1 : Prop := ∀ᶠ u : ℕ in atTop, ∀ p e : ℕ, p.Prime → e = 2 → p ^ e = u →
  let n := u - 1
  let upper := (Nat.primesLE n).filter fun q => n < 2 * q
  (upper.filter fun q =>
    let w : ℤ := (Nat.lcmUpto n / q : ℕ)
    (q : ℤ) ∣ 1 - w ∨ (q : ℤ) ∣ 1 + w).card ≤ n / (4 * Nat.log 2 n)

def H2 : Prop := ∀ᶠ u : ℕ in atTop, ∀ p e : ℕ, p.Prime → 3 ≤ e → p ^ e = u →
  let n := u - 1
  let upper := (Nat.primesLE n).filter fun q => n < 2 * q
  (upper.filter fun q =>
    let w : ℤ := (Nat.lcmUpto n / q : ℕ)
    (q : ℤ) ∣ 1 - w ∨ (q : ℤ) ∣ 1 + w).card ≤ n / (4 * Nat.log 2 n)

theorem main : H1 → H2 →
    OMA.R_Erdos317_erdos_317_variants_claim2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  filter_upwards [h1, h2] with u hu1 hu2 p e hp he hpow
  by_cases he2 : e = 2
  · exact hu1 p e hp he2 hpow
  · have he3 : 3 ≤ e := by omega
    exact hu2 p e hp he3 hpow

end OMA.R_Erdos317_erdos_317_variants_claim2_R1_H2_R1_H2_R1_H2_R1
