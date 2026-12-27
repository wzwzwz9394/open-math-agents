import OMAReductions.R_Mathoverflow17560_mathoverflow_17560_R2

/-!
Split H2 at n = 301.
-/

namespace OMA.R_Mathoverflow17560_mathoverflow_17560_R2_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 301 → ¬ 3 ∣ n →
    ∀ m : ℕ, (2 : ℝ) ^ (Real.log n / Real.log 3) ≠ m

def H2 : Prop :=
  ∀ n : ℕ, 301 < n → ¬ 3 ∣ n →
    ∀ m : ℕ, (2 : ℝ) ^ (Real.log n / Real.log 3) ≠ m

theorem main : H1 → H2 → OMA.R_Mathoverflow17560_mathoverflow_17560_R2.H2 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 301
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_Mathoverflow17560_mathoverflow_17560_R2_H2_R1
