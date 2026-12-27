import OMAReductions.R_oeis_a258024_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a258024_R1_H2_R1

open OMA.S_oeis_a258024

def H1 : Prop :=
  ∀ n i period : ℕ, n ≤ 300 → 1 < period →
    g^[i + period] (n : ℤ) = g^[i] (n : ℤ) →
    g (g^[i] (n : ℤ)) ≠ g^[i] (n : ℤ) →
    |g (g^[i] (n : ℤ))| < |g^[i] (n : ℤ)|

def H2 : Prop :=
  ∀ n i period : ℕ, 300 < n → 1 < period →
    g^[i + period] (n : ℤ) = g^[i] (n : ℤ) →
    g (g^[i] (n : ℤ)) ≠ g^[i] (n : ℤ) →
    |g (g^[i] (n : ℤ))| < |g^[i] (n : ℤ)|

theorem main : H1 → H2 → OMA.R_oeis_a258024_R1.H2 := by
  intro h1 h2 n i period
  by_cases h : n ≤ 300
  · exact h1 n i period h
  · exact h2 n i period (Nat.lt_of_not_ge h)

end OMA.R_oeis_a258024_R1_H2_R1
