import OMAReductions.R_oeis_a187054_R1_H3_R1_H2_R1_H2_R1

/-!
Split H2 at n = 1263931.
-/

namespace OMA.R_oeis_a187054_R1_H3_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1263631 < n → n ≤ 1263931 → Squarefree n → n%8 = 7 → ¬ 5 ∣ n →
    ∃ z : ℕ, Odd z ∧ 125*z^2 < n ∧
      ∀ p : ℕ, p.Prime → p%4 = 3 → p*p < (n-125*z^2)/2 → Even (padicValNat p ((n-125*z^2)/2))

def H2 : Prop :=
  ∀ n : ℕ, 1263931 < n → Squarefree n → n%8 = 7 → ¬ 5 ∣ n →
    ∃ z : ℕ, Odd z ∧ 125*z^2 < n ∧
      ∀ p : ℕ, p.Prime → p%4 = 3 → p*p < (n-125*z^2)/2 → Even (padicValNat p ((n-125*z^2)/2))

theorem main : H1 → H2 → OMA.R_oeis_a187054_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 1263931
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a187054_R1_H3_R1_H2_R1_H2_R1_H2_R1
