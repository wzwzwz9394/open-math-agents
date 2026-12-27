import OMAReductions.R_oeis_a138004_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_oeis_a138004_R1_H1_R1

open Finset OMA.S_oeis_a138004

def H1 : Prop :=
  ∀ p r m : ℕ, p ≤ 300 → Nat.Prime p → Odd p → Odd r → 0 < r →
    p ^ 2 ∣ 2 ^ r - 1 → p ^ 2 ∣ 2 ^ (p - 1) - 1 →
    (∀ t, 0 < t → t < r → ¬ p ∣ 2 ^ t - 1) →
    m ∣ 2 ^ r - 1 →
    nontrivialCycleLengths (p ^ 2) ≠ {m}

def H2 : Prop :=
  ∀ p r m : ℕ, 300 < p → Nat.Prime p → Odd p → Odd r → 0 < r →
    p ^ 2 ∣ 2 ^ r - 1 → p ^ 2 ∣ 2 ^ (p - 1) - 1 →
    (∀ t, 0 < t → t < r → ¬ p ∣ 2 ^ t - 1) →
    m ∣ 2 ^ r - 1 →
    nontrivialCycleLengths (p ^ 2) ≠ {m}

theorem main : H1 → H2 → OMA.R_oeis_a138004_R1.H1 := by
  intro h1 h2 p r m
  by_cases h : p ≤ 300
  · exact h1 p r m h
  · exact h2 p r m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a138004_R1_H1_R1
