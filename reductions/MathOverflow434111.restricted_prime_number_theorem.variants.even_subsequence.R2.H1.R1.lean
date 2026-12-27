import OMAReductions.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R2

/-!
Split H1 at ε = 0.
-/

namespace OMA.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R2_H1_R1

open MathOverflow434111 Filter Topology Asymptotics
open scoped Classical

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ∀ᶠ m : ℕ in atTop,
    (1 - ε) * ((m : ℝ) / Real.log m) ≤
      (((Finset.Icc 1 m).filter (fun k => ∀ i < 2 * k, ¬ Nat.nth Nat.Prime i ∣ S (2 * k))).card : ℝ)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ∀ᶠ m : ℕ in atTop,
    (1 - ε) * ((m : ℝ) / Real.log m) ≤
      (((Finset.Icc 1 m).filter (fun k => ∀ i < 2 * k, ¬ Nat.nth Nat.Prime i ∣ S (2 * k))).card : ℝ)

theorem main : H1 → H2 → OMA.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R2.H1 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R2_H1_R1
