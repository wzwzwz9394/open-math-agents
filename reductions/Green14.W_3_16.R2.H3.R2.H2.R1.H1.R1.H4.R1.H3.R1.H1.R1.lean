import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1
import Mathlib

/- Range split of `OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1.H1` on the innermost unequal reflection pair position `p`. -/

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1

/-- Innermost unequal reflection pair in [102, 102]. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, ∀ p : ℕ, 102 ≤ p → p ≤ 102 →
    c p = true → c (237 - p) = false →
    (∀ z : ℕ, p < z → z ≤ 118 → c (237 - z) = c z) →
    c 110 = false → c 127 = false →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) → False

/-- Innermost unequal reflection pair in [103, 103]. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, ∀ p : ℕ, 103 ≤ p → p ≤ 103 →
    c p = true → c (237 - p) = false →
    (∀ z : ℕ, p < z → z ≤ 118 → c (237 - z) = c z) →
    c 110 = false → c 127 = false →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) → False

/-- Innermost unequal reflection pair in [104, 104]. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, ∀ p : ℕ, 104 ≤ p → p ≤ 104 →
    c p = true → c (237 - p) = false →
    (∀ z : ℕ, p < z → z ≤ 118 → c (237 - z) = c z) →
    c 110 = false → c 127 = false →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) → False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
  intro h1 h2 h3 c p hlo hhi hp1 hp2 hsym h110 h127 hr hb
  have hs : (102 ≤ p ∧ p ≤ 102) ∨ (103 ≤ p ∧ p ≤ 103) ∨ (104 ≤ p ∧ p ≤ 104) := by omega
  rcases hs with ⟨hlo', hhi'⟩ | ⟨hlo', hhi'⟩ | ⟨hlo', hhi'⟩
  · exact h1 c p hlo' hhi' hp1 hp2 hsym h110 h127 hr hb
  · exact h2 c p hlo' hhi' hp1 hp2 hsym h110 h127 hr hb
  · exact h3 c p hlo' hhi' hp1 hp2 hsym h110 h127 hr hb

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
