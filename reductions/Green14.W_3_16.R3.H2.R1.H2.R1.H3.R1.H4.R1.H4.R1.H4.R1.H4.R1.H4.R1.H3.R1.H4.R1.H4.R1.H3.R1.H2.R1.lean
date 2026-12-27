import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1
import Mathlib

/-! Decision-tree cube split of `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H2` into 4 balanced leaves (p = 116). -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1

/-- Leaf 1 of decision-tree split for p = 116. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 116 ≤ p → p ≤ 116 →
    (∃ F ∈ ([
      [(117, 1), (118, 0), (119, 1), (129, 0), (95, 0)],
      [(117, 1), (118, 0), (119, 1), (129, 1), (108, 1), (132, 0), (105, 1), (102, 0)],
      [(117, 1), (118, 0), (119, 1), (129, 1), (108, 1), (132, 1), (135, 0), (99, 1), (105, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf 2 of decision-tree split for p = 116. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 116 ≤ p → p ≤ 116 →
    (∃ F ∈ ([
      [(117, 1), (118, 0), (119, 1), (129, 1), (108, 0)],
      [(117, 1), (118, 0), (119, 1), (129, 1), (108, 1), (132, 1), (135, 0), (99, 0)],
      [(117, 1), (118, 0), (119, 1), (129, 1), (108, 1), (132, 1), (135, 1), (105, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf 3 of decision-tree split for p = 116. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 116 ≤ p → p ≤ 116 →
    (∃ F ∈ ([
      [(117, 1), (118, 0), (119, 1), (129, 1), (108, 1), (132, 0), (105, 1), (102, 1)],
      [(117, 1), (118, 0), (119, 1), (129, 1), (108, 1), (132, 1), (135, 0), (99, 1), (105, 0)],
      [(117, 1), (118, 0), (119, 1), (129, 1), (108, 1), (132, 1), (135, 1), (105, 1), (102, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf 4 of decision-tree split for p = 116. -/
def H4 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 116 ≤ p → p ≤ 116 →
    (∃ F ∈ ([
      [(117, 1), (118, 0), (119, 1), (129, 0), (95, 1)],
      [(117, 1), (118, 0), (119, 1), (129, 1), (108, 1), (132, 0), (105, 0)],
      [(117, 1), (118, 0), (119, 1), (129, 1), (108, 1), (132, 1), (135, 1), (105, 1), (102, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 c p hlo hhi hc hp hq hsym hr hb
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  have hb0 : c 117 = 1 := hmem (117, 1) (by decide)
  have hb1 : c 118 = 0 := hmem (118, 0) (by decide)
  have hb2 : c 119 = 1 := hmem (119, 1) (by decide)
  rcases two (c 129) with hw129_0 | hw129_0
  ·
    rcases two (c 95) with hw95_1 | hw95_1
    ·
      exact h1 c p hlo hhi ⟨[(117, 1), (118, 0), (119, 1), (129, 0), (95, 0)], by decide, by simp [hb0, hb1, hb2, hw129_0, hw95_1]⟩ hp hq hsym hr hb
    ·
      exact h4 c p hlo hhi ⟨[(117, 1), (118, 0), (119, 1), (129, 0), (95, 1)], by decide, by simp [hb0, hb1, hb2, hw129_0, hw95_1]⟩ hp hq hsym hr hb
  ·
    rcases two (c 108) with hw108_1 | hw108_1
    ·
      exact h2 c p hlo hhi ⟨[(117, 1), (118, 0), (119, 1), (129, 1), (108, 0)], by decide, by simp [hb0, hb1, hb2, hw129_0, hw108_1]⟩ hp hq hsym hr hb
    ·
      rcases two (c 132) with hw132_2 | hw132_2
      ·
        rcases two (c 105) with hw105_3 | hw105_3
        ·
          exact h4 c p hlo hhi ⟨[(117, 1), (118, 0), (119, 1), (129, 1), (108, 1), (132, 0), (105, 0)], by decide, by simp [hb0, hb1, hb2, hw129_0, hw108_1, hw132_2, hw105_3]⟩ hp hq hsym hr hb
        ·
          rcases two (c 102) with hw102_4 | hw102_4
          ·
            exact h1 c p hlo hhi ⟨[(117, 1), (118, 0), (119, 1), (129, 1), (108, 1), (132, 0), (105, 1), (102, 0)], by decide, by simp [hb0, hb1, hb2, hw129_0, hw108_1, hw132_2, hw105_3, hw102_4]⟩ hp hq hsym hr hb
          ·
            exact h3 c p hlo hhi ⟨[(117, 1), (118, 0), (119, 1), (129, 1), (108, 1), (132, 0), (105, 1), (102, 1)], by decide, by simp [hb0, hb1, hb2, hw129_0, hw108_1, hw132_2, hw105_3, hw102_4]⟩ hp hq hsym hr hb
      ·
        rcases two (c 135) with hw135_3 | hw135_3
        ·
          rcases two (c 99) with hw99_4 | hw99_4
          ·
            exact h2 c p hlo hhi ⟨[(117, 1), (118, 0), (119, 1), (129, 1), (108, 1), (132, 1), (135, 0), (99, 0)], by decide, by simp [hb0, hb1, hb2, hw129_0, hw108_1, hw132_2, hw135_3, hw99_4]⟩ hp hq hsym hr hb
          ·
            rcases two (c 105) with hw105_5 | hw105_5
            ·
              exact h3 c p hlo hhi ⟨[(117, 1), (118, 0), (119, 1), (129, 1), (108, 1), (132, 1), (135, 0), (99, 1), (105, 0)], by decide, by simp [hb0, hb1, hb2, hw129_0, hw108_1, hw132_2, hw135_3, hw99_4, hw105_5]⟩ hp hq hsym hr hb
            ·
              exact h1 c p hlo hhi ⟨[(117, 1), (118, 0), (119, 1), (129, 1), (108, 1), (132, 1), (135, 0), (99, 1), (105, 1)], by decide, by simp [hb0, hb1, hb2, hw129_0, hw108_1, hw132_2, hw135_3, hw99_4, hw105_5]⟩ hp hq hsym hr hb
        ·
          rcases two (c 105) with hw105_4 | hw105_4
          ·
            exact h2 c p hlo hhi ⟨[(117, 1), (118, 0), (119, 1), (129, 1), (108, 1), (132, 1), (135, 1), (105, 0)], by decide, by simp [hb0, hb1, hb2, hw129_0, hw108_1, hw132_2, hw135_3, hw105_4]⟩ hp hq hsym hr hb
          ·
            rcases two (c 102) with hw102_5 | hw102_5
            ·
              exact h3 c p hlo hhi ⟨[(117, 1), (118, 0), (119, 1), (129, 1), (108, 1), (132, 1), (135, 1), (105, 1), (102, 0)], by decide, by simp [hb0, hb1, hb2, hw129_0, hw108_1, hw132_2, hw135_3, hw105_4, hw102_5]⟩ hp hq hsym hr hb
            ·
              exact h4 c p hlo hhi ⟨[(117, 1), (118, 0), (119, 1), (129, 1), (108, 1), (132, 1), (135, 1), (105, 1), (102, 1)], by decide, by simp [hb0, hb1, hb2, hw129_0, hw108_1, hw132_2, hw135_3, hw105_4, hw102_5]⟩ hp hq hsym hr hb

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1
