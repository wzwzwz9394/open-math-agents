import OMAReductions.R_oeis_a047949_R2_H3_R1_H2_R1_H4_R1

/-!
Split H2 at n = 104300.
-/

namespace OMA.R_oeis_a047949_R2_H3_R1_H2_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 104000 < n → n ≤ 104300 → 2 <= n → Odd n →
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m)

def H2 : Prop :=
  ∀ n : ℕ, 104300 < n → 2 <= n → Odd n →
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m)

theorem main : H1 → H2 → OMA.R_oeis_a047949_R2_H3_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 104300
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a047949_R2_H3_R1_H2_R1_H4_R1_H2_R1
