import OMAReductions.R_oeis_a262785_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a262785_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, Odd n → n ≤ 300 → n ∉ ({1, 9, 45, 49, 97, 241, 337} : Finset ℕ) →
    ∃ t1 t2 : ℕ × ℕ × ℕ × ℤ, t1 ≠ t2 ∧
      OMA.S_oeis_a262785.P n t1.1 t1.2.1 t1.2.2.1 t1.2.2.2 ∧
      OMA.S_oeis_a262785.P n t2.1 t2.2.1 t2.2.2.1 t2.2.2.2

def H2 : Prop :=
  ∀ n : ℕ, Odd n → 300 < n → n ∉ ({1, 9, 45, 49, 97, 241, 337} : Finset ℕ) →
    ∃ t1 t2 : ℕ × ℕ × ℕ × ℤ, t1 ≠ t2 ∧
      OMA.S_oeis_a262785.P n t1.1 t1.2.1 t1.2.2.1 t1.2.2.2 ∧
      OMA.S_oeis_a262785.P n t2.1 t2.2.1 t2.2.2.1 t2.2.2.2

theorem main : H1 → H2 → OMA.R_oeis_a262785_R1.H2 := by
  intro h1 h2 n hg
  by_cases h : n ≤ 300
  · exact h1 n hg h
  · exact h2 n hg (Nat.lt_of_not_ge h)

end OMA.R_oeis_a262785_R1_H2_R1
