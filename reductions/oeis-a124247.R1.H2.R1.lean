import OMAReductions.R_oeis_a124247_R1

/-!
Split H2 at n = 643.
-/

namespace OMA.R_oeis_a124247_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 343 ≤ n → n ≤ 643 → n % 4 = 3 → ¬ OMA.S_oeis_a124247.InSeq n

def H2 : Prop :=
  ∀ n : ℕ, 643 < n → n % 4 = 3 → ¬ OMA.S_oeis_a124247.InSeq n

theorem main : H1 → H2 → OMA.R_oeis_a124247_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 643
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a124247_R1_H2_R1
