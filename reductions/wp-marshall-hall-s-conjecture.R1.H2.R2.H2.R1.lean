import OMAReductions.R_wp_marshall_hall_s_conjecture_R1_H2_R2

/-!
Split H2 at ε = 0.
-/

namespace OMA.R_wp_marshall_hall_s_conjecture_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ x y : ℤ,
    0 < x → 0 < y → (¬ ∃ k : ℤ, 0 < k ∧ x = k ^ 2) →
    (¬ ∃ k a : ℤ, 8 ≤ k ∧ a ≠ 0 ∧ 40 * |a| ^ 3 ≤ k ^ 2 ∧ x = k ^ 2 + a) →
    0 < x ^ 3 - y ^ 2 → (32 * (x ^ 3 - y ^ 2)) ^ 2 < x →
    c * |(x : ℝ)| ^ ((1 : ℝ)/2 - ε) < (x : ℝ) ^ 3 - (y : ℝ) ^ 2

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ x y : ℤ,
    0 < x → 0 < y → (¬ ∃ k : ℤ, 0 < k ∧ x = k ^ 2) →
    (¬ ∃ k a : ℤ, 8 ≤ k ∧ a ≠ 0 ∧ 40 * |a| ^ 3 ≤ k ^ 2 ∧ x = k ^ 2 + a) →
    0 < x ^ 3 - y ^ 2 → (32 * (x ^ 3 - y ^ 2)) ^ 2 < x →
    c * |(x : ℝ)| ^ ((1 : ℝ)/2 - ε) < (x : ℝ) ^ 3 - (y : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_wp_marshall_hall_s_conjecture_R1_H2_R2.H2 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_wp_marshall_hall_s_conjecture_R1_H2_R2_H2_R1
