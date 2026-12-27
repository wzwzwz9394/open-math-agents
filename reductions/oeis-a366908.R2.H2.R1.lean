import OMAReductions.R_oeis_a366908_R2

/-!
Split H2 at q = 300.
-/

namespace OMA.R_oeis_a366908_R2_H2_R1

def H1 : Prop :=
  ∀ q : ℕ, q.Prime → q ≤ 300 → 11 < q → ∀ m : ℕ, 0 < m → m < q → Even m →
    ∃ i : ℕ, 1 ≤ i ∧ i < 2 * q ∧ OMA.S_oeis_a366908.a i = m

def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 300 < q → 11 < q → ∀ m : ℕ, 0 < m → m < q → Even m →
    ∃ i : ℕ, 1 ≤ i ∧ i < 2 * q ∧ OMA.S_oeis_a366908.a i = m

theorem main : H1 → H2 → OMA.R_oeis_a366908_R2.H2 := by
  intro h1 h2 q hg
  by_cases h : q ≤ 300
  · exact h1 q hg h
  · exact h2 q hg (Nat.lt_of_not_ge h)

end OMA.R_oeis_a366908_R2_H2_R1
