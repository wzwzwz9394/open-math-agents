import OMAReductions.R_oeis_a038589_R1

/-!
Split H3 at ε = 0.
-/

namespace OMA.R_oeis_a038589_R1_H3_R1

open Filter Asymptotics

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε →
    (fun n : ℕ =>
      ∑ x ∈ Finset.Icc (-(⌊Real.sqrt (4 * (n : ℝ) / 3)⌋₊ : ℤ))
          (⌊Real.sqrt (4 * (n : ℝ) / 3)⌋₊ : ℤ),
        (((Int.toNat
          (⌊(Real.sqrt (4 * (n : ℝ) - 3 * (x : ℝ)^2) - (x : ℝ)) / 2⌋ -
            ⌈(-(x : ℝ) - Real.sqrt (4 * (n : ℝ) - 3 * (x : ℝ)^2)) / 2⌉ + 1)) : ℝ) -
        Real.sqrt (4 * (n : ℝ) - 3 * (x : ℝ)^2))) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 4 + ε)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε →
    (fun n : ℕ =>
      ∑ x ∈ Finset.Icc (-(⌊Real.sqrt (4 * (n : ℝ) / 3)⌋₊ : ℤ))
          (⌊Real.sqrt (4 * (n : ℝ) / 3)⌋₊ : ℤ),
        (((Int.toNat
          (⌊(Real.sqrt (4 * (n : ℝ) - 3 * (x : ℝ)^2) - (x : ℝ)) / 2⌋ -
            ⌈(-(x : ℝ) - Real.sqrt (4 * (n : ℝ) - 3 * (x : ℝ)^2)) / 2⌉ + 1)) : ℝ) -
        Real.sqrt (4 * (n : ℝ) - 3 * (x : ℝ)^2))) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 4 + ε)

theorem main : H1 → H2 → OMA.R_oeis_a038589_R1.H3 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_oeis_a038589_R1_H3_R1
