import OMAReductions.R_oeis_a391938_R3

/-!
Split H1 at k = 300.
-/

namespace OMA.R_oeis_a391938_R3_H1_R1

open OMA.S_oeis_a391938 Nat Finset

def H1 : Prop :=
  ∀ k b q r : ℕ, k ≤ 300 → NoPP k → ¬ 2 ∣ k → Squarefree k → Squarefree (primorialLog k) →
    q.Prime → r.Prime → q < r → (∀ p ∈ k.primeFactors, p < q) →
    primorialLog k = b*(q*r) → k ≠ b*(q+r) + q*r*arithDeriv b

def H2 : Prop :=
  ∀ k b q r : ℕ, 300 < k → NoPP k → ¬ 2 ∣ k → Squarefree k → Squarefree (primorialLog k) →
    q.Prime → r.Prime → q < r → (∀ p ∈ k.primeFactors, p < q) →
    primorialLog k = b*(q*r) → k ≠ b*(q+r) + q*r*arithDeriv b

theorem main : H1 → H2 → OMA.R_oeis_a391938_R3.H1 := by
  intro h1 h2 k b q r
  by_cases h : k ≤ 300
  · exact h1 k b q r h
  · exact h2 k b q r (Nat.lt_of_not_ge h)

end OMA.R_oeis_a391938_R3_H1_R1
