import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1
import Mathlib

/-! Split of the slice with innermost unequal reflection pair p = 114 into 4 balanced parts
by branching on the 5 inner mirror pairs 119..115 and, when all 5 are blue (forcing 115..125 blue),
on the first red cell in 126..130 forced by the step-1 16-AP 115..130. -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1

/-- Slice p = 114, part 1: colouring extends one of the listed partial colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 114 ≤ p → p ≤ 114 →
    (∃ F ∈ ([
      [(119, 0)],
      [(119, 1), (118, 0)],
      [(119, 1), (118, 1), (117, 0)],
      [(119, 1), (118, 1), (117, 1), (116, 0)],
      [(119, 1), (118, 1), (117, 1), (116, 1), (115, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Slice p = 114, part 2: colouring extends one of the listed partial colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 114 ≤ p → p ≤ 114 →
    (∃ F ∈ ([
      [(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 0)],
      [(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 1), (127, 1), (128, 1), (129, 1), (130, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Slice p = 114, part 3: colouring extends one of the listed partial colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 114 ≤ p → p ≤ 114 →
    (∃ F ∈ ([
      [(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 1), (127, 1), (128, 0)],
      [(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 1), (127, 1), (128, 1), (129, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Slice p = 114, part 4: colouring extends one of the listed partial colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 114 ≤ p → p ≤ 114 →
    (∃ F ∈ ([
      [(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 1), (127, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1.H1 := by
  intro k1 k2 k3 k4 c p hlo hhi hp hq hsym hr hb
  have hpv : p = 114 := by omega
  subst hpv
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  rcases two (c 119) with w119 | w119
  · exact k1 c 114 le_rfl le_rfl ⟨[(119, 0)], by decide, by simp [w119]⟩ hp hq hsym hr hb
  · rcases two (c 118) with w118 | w118
    · exact k1 c 114 le_rfl le_rfl ⟨[(119, 1), (118, 0)], by decide, by simp [w119, w118]⟩ hp hq hsym hr hb
    · rcases two (c 117) with w117 | w117
      · exact k1 c 114 le_rfl le_rfl ⟨[(119, 1), (118, 1), (117, 0)], by decide, by simp [w119, w118, w117]⟩ hp hq hsym hr hb
      · rcases two (c 116) with w116 | w116
        · exact k1 c 114 le_rfl le_rfl ⟨[(119, 1), (118, 1), (117, 1), (116, 0)], by decide, by simp [w119, w118, w117, w116]⟩ hp hq hsym hr hb
        · rcases two (c 115) with w115 | w115
          · exact k1 c 114 le_rfl le_rfl ⟨[(119, 1), (118, 1), (117, 1), (116, 1), (115, 0)], by decide, by simp [w119, w118, w117, w116, w115]⟩ hp hq hsym hr hb
          · rcases two (c 126) with w126 | w126
            · exact k2 c 114 le_rfl le_rfl ⟨[(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 0)], by decide, by simp [w119, w118, w117, w116, w115, w126]⟩ hp hq hsym hr hb
            · rcases two (c 127) with w127 | w127
              · exact k4 c 114 le_rfl le_rfl ⟨[(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 1), (127, 0)], by decide, by simp [w119, w118, w117, w116, w115, w126, w127]⟩ hp hq hsym hr hb
              · rcases two (c 128) with w128 | w128
                · exact k3 c 114 le_rfl le_rfl ⟨[(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 1), (127, 1), (128, 0)], by decide, by simp [w119, w118, w117, w116, w115, w126, w127, w128]⟩ hp hq hsym hr hb
                · rcases two (c 129) with w129 | w129
                  · exact k3 c 114 le_rfl le_rfl ⟨[(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 1), (127, 1), (128, 1), (129, 0)], by decide, by simp [w119, w118, w117, w116, w115, w126, w127, w128, w129]⟩ hp hq hsym hr hb
                  · rcases two (c 130) with w130 | w130
                    · exact k2 c 114 le_rfl le_rfl ⟨[(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 1), (127, 1), (128, 1), (129, 1), (130, 0)], by decide, by simp [w119, w118, w117, w116, w115, w126, w127, w128, w129, w130]⟩ hp hq hsym hr hb
                    · have w120 : c 120 = 1 := (hsym 119 (by decide) (by decide)).trans w119
                      have w121 : c 121 = 1 := (hsym 118 (by decide) (by decide)).trans w118
                      have w122 : c 122 = 1 := (hsym 117 (by decide) (by decide)).trans w117
                      have w123 : c 123 = 1 := (hsym 116 (by decide) (by decide)).trans w116
                      have w124 : c 124 = 1 := (hsym 115 (by decide) (by decide)).trans w115
                      have w125 : c 125 = 1 := hq
                      obtain ⟨i, hi, hc0⟩ := hb 115 1 (by decide) (by decide) (by decide)
                      interval_cases i <;> simp [w115, w116, w117, w118, w119, w120, w121, w122, w123, w124, w125, w126, w127, w128, w129, w130] at hc0

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1
