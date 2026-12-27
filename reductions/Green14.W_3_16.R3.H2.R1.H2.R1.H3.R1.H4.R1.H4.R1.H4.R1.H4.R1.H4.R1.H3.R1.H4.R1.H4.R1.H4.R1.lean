import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1
import Mathlib

/-! Split of the innermost unequal reflection pair range p in [117, 119] into 4 subcases:
p = 117 with c 118 = 0 and c 119 = 1, p = 117 with c 118 = 1, p = 118 with c 119 = 1, and p = 119.
The omitted cases (p = 117, c 118 = c 119 = 0) and (p = 118, c 119 = 0) immediately yield a red 3-AP. -/
-- Credit: @ordinarybob

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1

/-- The slice p = 117, part 1: the colouring extends one of the listed partial colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 117 ≤ p → p ≤ 117 →
    (∃ F ∈ ([
      [(118, 0), (119, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 117, part 2: the colouring extends one of the listed partial colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 117 ≤ p → p ≤ 117 →
    (∃ F ∈ ([
      [(118, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 118, part 3: the colouring extends one of the listed partial colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 118 ≤ p → p ≤ 118 →
    (∃ F ∈ ([
      [(119, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- No avoiding colouring of {1,...,238} has its innermost unequal reflection pair at p = 119. -/
def H4 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 119 ≤ p → p ≤ 119 →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1.H4 := by
  intro k1 k2 k3 k4 c p hlo hhi hr hb hs h3 h16
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  have h1 : 117 ≤ p := hlo
  have h2 : p ≤ 119 := hhi
  have hcases : p = 117 ∨ p = 118 ∨ p = 119 := by omega
  rcases hcases with rfl | rfl | rfl
  · rcases two (c 118) with w118 | w118
    · rcases two (c 119) with w119 | w119
      · obtain ⟨i, hi, hc1⟩ := h3 117 1 (by decide) (by decide) (by decide)
        interval_cases i
        · rw [show 117 + 0 * 1 = 117 by decide, hr] at hc1; exact absurd hc1 (by decide)
        · rw [show 117 + 1 * 1 = 118 by decide, w118] at hc1; exact absurd hc1 (by decide)
        · rw [show 117 + 2 * 1 = 119 by decide, w119] at hc1; exact absurd hc1 (by decide)
      · exact k1 c 117 (by decide) (by decide) ⟨[(118, 0), (119, 1)], by decide, by simp [w118, w119]⟩ hr hb hs h3 h16
    · exact k2 c 117 (by decide) (by decide) ⟨[(118, 1)], by decide, by simp [w118]⟩ hr hb hs h3 h16
  · rcases two (c 119) with w119 | w119
    · have w120 : c 120 = 0 := by
        have hsym := hs 119 (by decide) (by decide)
        rw [show 239 - 119 = 120 by decide, w119] at hsym
        exact hsym
      obtain ⟨i, hi, hc1⟩ := h3 118 1 (by decide) (by decide) (by decide)
      interval_cases i
      · rw [show 118 + 0 * 1 = 118 by decide, hr] at hc1; exact absurd hc1 (by decide)
      · rw [show 118 + 1 * 1 = 119 by decide, w119] at hc1; exact absurd hc1 (by decide)
      · rw [show 118 + 2 * 1 = 120 by decide, w120] at hc1; exact absurd hc1 (by decide)
    · exact k3 c 118 (by decide) (by decide) ⟨[(119, 1)], by decide, by simp [w119]⟩ hr hb hs h3 h16
  · exact k4 c 119 (by decide) (by decide) hr hb hs h3 h16

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1
