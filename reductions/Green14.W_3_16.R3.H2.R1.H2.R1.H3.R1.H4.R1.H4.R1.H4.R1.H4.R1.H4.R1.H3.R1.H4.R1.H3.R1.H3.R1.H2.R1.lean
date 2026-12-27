import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1
import Mathlib

/-! Decision-tree cube split of `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H2` into 4 balanced branches (p = 113). -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1

/-- Branch 1 of decision-tree split for p = 113. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 113 ≤ p → p ≤ 113 →
    (∃ F ∈ ([
      [(119, 1), (117, 1), (111, 1), (129, 1), (105, 0), (116, 0)],
      [(119, 1), (117, 1), (111, 1), (129, 1), (105, 0), (116, 1), (115, 1), (114, 0)],
      [(119, 1), (117, 1), (111, 1), (129, 1), (105, 0), (116, 1), (115, 1), (114, 1), (127, 1), (103, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Branch 2 of decision-tree split for p = 113. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 113 ≤ p → p ≤ 113 →
    (∃ F ∈ ([
      [(119, 1), (117, 1), (111, 1), (129, 1), (105, 0), (116, 1), (115, 1), (114, 1), (127, 0), (144, 1), (132, 1), (135, 0)],
      [(119, 1), (117, 1), (111, 1), (129, 1), (105, 0), (116, 1), (115, 1), (114, 1), (127, 0), (144, 1), (132, 1), (135, 1), (138, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Branch 3 of decision-tree split for p = 113. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 113 ≤ p → p ≤ 113 →
    (∃ F ∈ ([
      [(119, 1), (117, 1), (111, 1), (129, 1), (105, 0), (116, 1), (115, 0)],
      [(119, 1), (117, 1), (111, 1), (129, 1), (105, 0), (116, 1), (115, 1), (114, 1), (127, 0), (144, 0)],
      [(119, 1), (117, 1), (111, 1), (129, 1), (105, 0), (116, 1), (115, 1), (114, 1), (127, 1), (103, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Branch 4 of decision-tree split for p = 113. -/
def H4 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 113 ≤ p → p ≤ 113 →
    (∃ F ∈ ([
      [(119, 1), (117, 1), (111, 1), (129, 1), (105, 0), (116, 1), (115, 1), (114, 1), (127, 0), (144, 1), (132, 0)],
      [(119, 1), (117, 1), (111, 1), (129, 1), (105, 0), (116, 1), (115, 1), (114, 1), (127, 0), (144, 1), (132, 1), (135, 1), (138, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 c p hlo hhi hc hp hq hsym hr hb
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  have hb0 : c 119 = 1 := hmem (119, 1) (by decide)
  have hb1 : c 117 = 1 := hmem (117, 1) (by decide)
  have hb2 : c 111 = 1 := hmem (111, 1) (by decide)
  have hb3 : c 129 = 1 := hmem (129, 1) (by decide)
  have hb4 : c 105 = 0 := hmem (105, 0) (by decide)
  rcases two (c 116) with hw116_0 | hw116_0
  ·
    exact h1 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 1), (129, 1), (105, 0), (116, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hw116_0]⟩ hp hq hsym hr hb
  ·
    rcases two (c 115) with hw115_1 | hw115_1
    ·
      exact h3 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 1), (129, 1), (105, 0), (116, 1), (115, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hw116_0, hw115_1]⟩ hp hq hsym hr hb
    ·
      rcases two (c 114) with hw114_2 | hw114_2
      ·
        exact h1 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 1), (129, 1), (105, 0), (116, 1), (115, 1), (114, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hw116_0, hw115_1, hw114_2]⟩ hp hq hsym hr hb
      ·
        rcases two (c 127) with hw127_3 | hw127_3
        ·
          rcases two (c 144) with hw144_4 | hw144_4
          ·
            exact h3 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 1), (129, 1), (105, 0), (116, 1), (115, 1), (114, 1), (127, 0), (144, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hw116_0, hw115_1, hw114_2, hw127_3, hw144_4]⟩ hp hq hsym hr hb
          ·
            rcases two (c 132) with hw132_5 | hw132_5
            ·
              exact h4 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 1), (129, 1), (105, 0), (116, 1), (115, 1), (114, 1), (127, 0), (144, 1), (132, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hw116_0, hw115_1, hw114_2, hw127_3, hw144_4, hw132_5]⟩ hp hq hsym hr hb
            ·
              rcases two (c 135) with hw135_6 | hw135_6
              ·
                exact h2 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 1), (129, 1), (105, 0), (116, 1), (115, 1), (114, 1), (127, 0), (144, 1), (132, 1), (135, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hw116_0, hw115_1, hw114_2, hw127_3, hw144_4, hw132_5, hw135_6]⟩ hp hq hsym hr hb
              ·
                rcases two (c 138) with hw138_7 | hw138_7
                ·
                  exact h4 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 1), (129, 1), (105, 0), (116, 1), (115, 1), (114, 1), (127, 0), (144, 1), (132, 1), (135, 1), (138, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hw116_0, hw115_1, hw114_2, hw127_3, hw144_4, hw132_5, hw135_6, hw138_7]⟩ hp hq hsym hr hb
                ·
                  exact h2 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 1), (129, 1), (105, 0), (116, 1), (115, 1), (114, 1), (127, 0), (144, 1), (132, 1), (135, 1), (138, 1)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hw116_0, hw115_1, hw114_2, hw127_3, hw144_4, hw132_5, hw135_6, hw138_7]⟩ hp hq hsym hr hb
        ·
          rcases two (c 103) with hw103_4 | hw103_4
          ·
            exact h3 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 1), (129, 1), (105, 0), (116, 1), (115, 1), (114, 1), (127, 1), (103, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hw116_0, hw115_1, hw114_2, hw127_3, hw103_4]⟩ hp hq hsym hr hb
          ·
            exact h1 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 1), (129, 1), (105, 0), (116, 1), (115, 1), (114, 1), (127, 1), (103, 1)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hw116_0, hw115_1, hw114_2, hw127_3, hw103_4]⟩ hp hq hsym hr hb

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1
