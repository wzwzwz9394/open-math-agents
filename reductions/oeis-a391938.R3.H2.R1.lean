import OMAReductions.R_oeis_a391938_R3

/-!
Split H2 at k = 300.
-/

namespace OMA.R_oeis_a391938_R3_H2_R1

open OMA.S_oeis_a391938 Nat Finset

def H1 : Prop :=
  ∀ k b r : ℕ, k ≤ 300 → NoPP k → (2 ∣ k ∨ ¬ Squarefree k) →
    Squarefree (primorialLog k) → (primorialLog k).Coprime k →
    r.Prime → (∀ p ∈ b.primeFactors, p < r) →
    primorialLog k = b*r → k ≠ b + r*arithDeriv b

def H2 : Prop :=
  ∀ k b r : ℕ, 300 < k → NoPP k → (2 ∣ k ∨ ¬ Squarefree k) →
    Squarefree (primorialLog k) → (primorialLog k).Coprime k →
    r.Prime → (∀ p ∈ b.primeFactors, p < r) →
    primorialLog k = b*r → k ≠ b + r*arithDeriv b

theorem main : H1 → H2 → OMA.R_oeis_a391938_R3.H2 := by
  intro h1 h2 k b r
  by_cases h : k ≤ 300
  · exact h1 k b r h
  · exact h2 k b r (Nat.lt_of_not_ge h)

end OMA.R_oeis_a391938_R3_H2_R1
