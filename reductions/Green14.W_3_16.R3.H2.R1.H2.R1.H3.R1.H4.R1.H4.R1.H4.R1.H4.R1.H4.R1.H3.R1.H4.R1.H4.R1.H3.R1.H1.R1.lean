import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1
import Mathlib

/-! Decision-tree cube split of `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H1` into 4 balanced leaves (p = 116). -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1

/-- Leaf 1 of decision-tree split for p = 116. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 116 ≤ p → p ≤ 116 →
    (∃ F ∈ ([
      [(117, 0), (118, 1), (119, 1), (130, 0), (96, 0)],
      [(117, 0), (118, 1), (119, 1), (130, 0), (96, 1), (90, 1)],
      [(117, 0), (118, 1), (119, 1), (130, 1), (133, 0), (135, 0)],
      [(117, 0), (118, 1), (119, 1), (130, 1), (133, 0), (135, 1), (95, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf 2 of decision-tree split for p = 116. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 116 ≤ p → p ≤ 116 →
    (∃ F ∈ ([
      [(117, 0), (118, 1), (119, 1), (130, 1), (133, 1), (109, 1), (106, 0)],
      [(117, 0), (118, 1), (119, 1), (130, 1), (133, 1), (109, 1), (106, 1), (103, 0), (136, 0)],
      [(117, 0), (118, 1), (119, 1), (130, 1), (133, 1), (109, 1), (106, 1), (103, 0), (136, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf 3 of decision-tree split for p = 116. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 116 ≤ p → p ≤ 116 →
    (∃ F ∈ ([
      [(117, 0), (118, 1), (119, 1), (130, 0), (96, 1), (90, 0)],
      [(117, 0), (118, 1), (119, 1), (130, 1), (133, 1), (109, 1), (106, 1), (103, 1), (124, 0)],
      [(117, 0), (118, 1), (119, 1), (130, 1), (133, 1), (109, 1), (106, 1), (103, 1), (124, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf 4 of decision-tree split for p = 116. -/
def H4 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 116 ≤ p → p ≤ 116 →
    (∃ F ∈ ([
      [(117, 0), (118, 1), (119, 1), (130, 1), (133, 0), (135, 1), (95, 1)],
      [(117, 0), (118, 1), (119, 1), (130, 1), (133, 1), (109, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 c p hlo hhi hc hp hq hsym hr hb
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  have hb0 : c 117 = 0 := hmem (117, 0) (by decide)
  have hb1 : c 118 = 1 := hmem (118, 1) (by decide)
  have hb2 : c 119 = 1 := hmem (119, 1) (by decide)
  rcases two (c 130) with hw130_0 | hw130_0
  ·
    rcases two (c 96) with hw96_1 | hw96_1
    ·
      exact h1 c p hlo hhi ⟨[(117, 0), (118, 1), (119, 1), (130, 0), (96, 0)], by decide, by simp [hb0, hb1, hb2, hw130_0, hw96_1]⟩ hp hq hsym hr hb
    ·
      rcases two (c 90) with hw90_2 | hw90_2
      ·
        exact h3 c p hlo hhi ⟨[(117, 0), (118, 1), (119, 1), (130, 0), (96, 1), (90, 0)], by decide, by simp [hb0, hb1, hb2, hw130_0, hw96_1, hw90_2]⟩ hp hq hsym hr hb
      ·
        exact h1 c p hlo hhi ⟨[(117, 0), (118, 1), (119, 1), (130, 0), (96, 1), (90, 1)], by decide, by simp [hb0, hb1, hb2, hw130_0, hw96_1, hw90_2]⟩ hp hq hsym hr hb
  ·
    rcases two (c 133) with hw133_1 | hw133_1
    ·
      rcases two (c 135) with hw135_2 | hw135_2
      ·
        exact h1 c p hlo hhi ⟨[(117, 0), (118, 1), (119, 1), (130, 1), (133, 0), (135, 0)], by decide, by simp [hb0, hb1, hb2, hw130_0, hw133_1, hw135_2]⟩ hp hq hsym hr hb
      ·
        rcases two (c 95) with hw95_3 | hw95_3
        ·
          exact h1 c p hlo hhi ⟨[(117, 0), (118, 1), (119, 1), (130, 1), (133, 0), (135, 1), (95, 0)], by decide, by simp [hb0, hb1, hb2, hw130_0, hw133_1, hw135_2, hw95_3]⟩ hp hq hsym hr hb
        ·
          exact h4 c p hlo hhi ⟨[(117, 0), (118, 1), (119, 1), (130, 1), (133, 0), (135, 1), (95, 1)], by decide, by simp [hb0, hb1, hb2, hw130_0, hw133_1, hw135_2, hw95_3]⟩ hp hq hsym hr hb
    ·
      rcases two (c 109) with hw109_2 | hw109_2
      ·
        exact h4 c p hlo hhi ⟨[(117, 0), (118, 1), (119, 1), (130, 1), (133, 1), (109, 0)], by decide, by simp [hb0, hb1, hb2, hw130_0, hw133_1, hw109_2]⟩ hp hq hsym hr hb
      ·
        rcases two (c 106) with hw106_3 | hw106_3
        ·
          exact h2 c p hlo hhi ⟨[(117, 0), (118, 1), (119, 1), (130, 1), (133, 1), (109, 1), (106, 0)], by decide, by simp [hb0, hb1, hb2, hw130_0, hw133_1, hw109_2, hw106_3]⟩ hp hq hsym hr hb
        ·
          rcases two (c 103) with hw103_4 | hw103_4
          ·
            rcases two (c 136) with hw136_5 | hw136_5
            ·
              exact h2 c p hlo hhi ⟨[(117, 0), (118, 1), (119, 1), (130, 1), (133, 1), (109, 1), (106, 1), (103, 0), (136, 0)], by decide, by simp [hb0, hb1, hb2, hw130_0, hw133_1, hw109_2, hw106_3, hw103_4, hw136_5]⟩ hp hq hsym hr hb
            ·
              exact h2 c p hlo hhi ⟨[(117, 0), (118, 1), (119, 1), (130, 1), (133, 1), (109, 1), (106, 1), (103, 0), (136, 1)], by decide, by simp [hb0, hb1, hb2, hw130_0, hw133_1, hw109_2, hw106_3, hw103_4, hw136_5]⟩ hp hq hsym hr hb
          ·
            rcases two (c 124) with hw124_5 | hw124_5
            ·
              exact h3 c p hlo hhi ⟨[(117, 0), (118, 1), (119, 1), (130, 1), (133, 1), (109, 1), (106, 1), (103, 1), (124, 0)], by decide, by simp [hb0, hb1, hb2, hw130_0, hw133_1, hw109_2, hw106_3, hw103_4, hw124_5]⟩ hp hq hsym hr hb
            ·
              exact h3 c p hlo hhi ⟨[(117, 0), (118, 1), (119, 1), (130, 1), (133, 1), (109, 1), (106, 1), (103, 1), (124, 1)], by decide, by simp [hb0, hb1, hb2, hw130_0, hw133_1, hw109_2, hw106_3, hw103_4, hw124_5]⟩ hp hq hsym hr hb

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1
