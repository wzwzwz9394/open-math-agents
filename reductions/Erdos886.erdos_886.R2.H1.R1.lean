import OMAReductions.R_Erdos886_erdos_886_R2

/-!
Split H1 at ε = 0.
-/

namespace OMA.R_Erdos886_erdos_886_R2_H1_R1

open Finset Filter Erdos886
open scoped Classical in

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ∃ k : ℕ, 2 ≤ k ∧ ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
    ∀ x : Fin k → ℕ, Function.Injective x → (∀ i, x i ∈ Erdos886Divisors n ε 1) →
    ∀ R : ℝ, ε * Real.log n ≤ R → R ≤ Real.log n →
    ∃ a : Finset (Fin k), a.Nonempty ∧ aᶜ.Nonempty ∧
      η * R < |Real.log (a.gcd x : ℕ) - Real.log ((a.gcd x).gcd (aᶜ.lcm x)) - (1/2)^k * R|

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ∃ k : ℕ, 2 ≤ k ∧ ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
    ∀ x : Fin k → ℕ, Function.Injective x → (∀ i, x i ∈ Erdos886Divisors n ε 1) →
    ∀ R : ℝ, ε * Real.log n ≤ R → R ≤ Real.log n →
    ∃ a : Finset (Fin k), a.Nonempty ∧ aᶜ.Nonempty ∧
      η * R < |Real.log (a.gcd x : ℕ) - Real.log ((a.gcd x).gcd (aᶜ.lcm x)) - (1/2)^k * R|

theorem main : H1 → H2 → OMA.R_Erdos886_erdos_886_R2.H1 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_Erdos886_erdos_886_R2_H1_R1
