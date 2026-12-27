import OMAReductions.R_Brocard_brocard_conjecture_R1_H2_R1

namespace OMA.R_Brocard_brocard_conjecture_R1_H2_R1_H2_R1

open Finset ArithmeticFunction

def H1 : Prop :=
  ∀ x : ℕ, 256 ≤ x → x ≤ 265 →
    ((2 * Nat.log 2 (x + 1) : ℕ) : ℝ) * Real.log (x + 1) <
      ∑ m ∈ Finset.Ioo (x * (x + 1)) ((x + 1) ^ 2), Λ m

def H2 : Prop :=
  ∀ x : ℕ, 265 < x →
    ((2 * Nat.log 2 (x + 1) : ℕ) : ℝ) * Real.log (x + 1) <
      ∑ m ∈ Finset.Ioo (x * (x + 1)) ((x + 1) ^ 2), Λ m

theorem main :
    H1 → H2 → OMA.R_Brocard_brocard_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 x hx
  by_cases hle : x ≤ 265
  · exact h1 x hx hle
  · exact h2 x (by omega)

end OMA.R_Brocard_brocard_conjecture_R1_H2_R1_H2_R1
