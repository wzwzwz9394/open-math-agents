import OMAReductions.R_oeis_a064114_R2

/-!
Split H1 at m = 300.
-/

namespace OMA.R_oeis_a064114_R2_H1_R1

open OMA.S_oeis_a064114

def H1 : Prop :=
  ∀ m p a q D e : ℕ, m ≤ 300 → 0 < m → p.Prime → 0 < a → q = p ^ a → ¬ p ∣ m →
    ¬ 10 ∣ q * m → 0 < D → usigma m + D = 2 * m →
    0 < e → usigma m = q * D + e → e < q →
    ∃ s ⊆ unitaryDivisors m, ∑ d ∈ s, d = e

def H2 : Prop :=
  ∀ m p a q D e : ℕ, 300 < m → 0 < m → p.Prime → 0 < a → q = p ^ a → ¬ p ∣ m →
    ¬ 10 ∣ q * m → 0 < D → usigma m + D = 2 * m →
    0 < e → usigma m = q * D + e → e < q →
    ∃ s ⊆ unitaryDivisors m, ∑ d ∈ s, d = e

theorem main : H1 → H2 → OMA.R_oeis_a064114_R2.H1 := by
  intro h1 h2 m p a q D e
  by_cases h : m ≤ 300
  · exact h1 m p a q D e h
  · exact h2 m p a q D e (Nat.lt_of_not_ge h)

end OMA.R_oeis_a064114_R2_H1_R1
