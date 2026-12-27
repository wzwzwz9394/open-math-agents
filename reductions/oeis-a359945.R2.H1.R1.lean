import OMAReductions.R_oeis_a359945_R2

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a359945_R2_H1_R1

open OMA.S_oeis_a359945

def H1 : Prop :=
  ∀ n k m : ℕ, n ≤ 300 → 2 ≤ k → k + 1 < m → m < n → n ≠ 10 → (¬ ∃ j : ℕ, n = Nat.factorial j) →
    Nat.factorial n ≠ Nat.factorial k * Nat.factorial m

def H2 : Prop :=
  ∀ n k m : ℕ, 300 < n → 2 ≤ k → k + 1 < m → m < n → n ≠ 10 → (¬ ∃ j : ℕ, n = Nat.factorial j) →
    Nat.factorial n ≠ Nat.factorial k * Nat.factorial m

theorem main : H1 → H2 → OMA.R_oeis_a359945_R2.H1 := by
  intro h1 h2 n k m
  by_cases h : n ≤ 300
  · exact h1 n k m h
  · exact h2 n k m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a359945_R2_H1_R1
