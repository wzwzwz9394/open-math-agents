import OMAReductions.R_oeis_a074208_R2

/-!
Split H2 at ε = 0.
-/

namespace OMA.R_oeis_a074208_R2_H2_R1

open OMA.S_oeis_a074208 (a)
open Asymptotics Filter
open scoped Classical BigOperators

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ X t : ℕ, 1 ≤ X → 1 ≤ t → t ≤ X ^ 2 →
    (t : ℝ) * (((Finset.Icc 1 X).filter (fun n =>
      ∀ m ∈ Finset.Ico 2 t, ¬ (n ∣ (∑ d ∈ m.divisors, d) - m))).card : ℝ) ≤
      C * (X : ℝ) ^ (2 + ε)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ X t : ℕ, 1 ≤ X → 1 ≤ t → t ≤ X ^ 2 →
    (t : ℝ) * (((Finset.Icc 1 X).filter (fun n =>
      ∀ m ∈ Finset.Ico 2 t, ¬ (n ∣ (∑ d ∈ m.divisors, d) - m))).card : ℝ) ≤
      C * (X : ℝ) ^ (2 + ε)

theorem main : H1 → H2 → OMA.R_oeis_a074208_R2.H2 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_oeis_a074208_R2_H2_R1
