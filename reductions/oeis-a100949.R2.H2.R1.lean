import OMAReductions.R_oeis_a100949_R2

/-!
Split H2 at n = 12300.
-/

namespace OMA.R_oeis_a100949_R2_H2_R1

open OMA.S_oeis_a100949

def H1 : Prop :=
  ∀ n : ℕ, 12000 < n → n ≤ 12300 → Even n → 0 < a n

def H2 : Prop :=
  ∀ n : ℕ, 12300 < n → Even n → 0 < a n

theorem main : H1 → H2 → OMA.R_oeis_a100949_R2.H2 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 12300
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a100949_R2_H2_R1
