import OMAReductions.R_oeis_a038589_R2

/-!
Split H2 at ε = 0.
-/

namespace OMA.R_oeis_a038589_R2_H2_R1

open Filter Asymptotics

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε →
    (fun n : ℕ =>
      (∑ k ∈ Finset.range (n + 1),
        (((n / (3 * k + 1) : ℕ) : ℝ) - ((n / (3 * k + 2) : ℕ) : ℝ))) -
        Real.pi / (3 * Real.sqrt 3) * n) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 4 + ε)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε →
    (fun n : ℕ =>
      (∑ k ∈ Finset.range (n + 1),
        (((n / (3 * k + 1) : ℕ) : ℝ) - ((n / (3 * k + 2) : ℕ) : ℝ))) -
        Real.pi / (3 * Real.sqrt 3) * n) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 4 + ε)

theorem main : H1 → H2 → OMA.R_oeis_a038589_R2.H2 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_oeis_a038589_R2_H2_R1
