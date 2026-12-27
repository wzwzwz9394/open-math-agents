import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1
import Mathlib

/-! Decision-tree cube split of `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H3` into 4 balanced branches (p = 113). -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1

/-- Branch 1 of decision-tree split for p = 113. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 113 ≤ p → p ≤ 113 →
    (∃ F ∈ ([
      [(119, 1), (117, 1), (111, 1), (129, 1), (105, 1), (135, 0), (118, 1), (116, 0)],
      [(119, 1), (117, 1), (111, 1), (129, 1), (105, 1), (135, 0), (118, 1), (116, 1), (114, 1), (143, 1), (128, 1), (108, 0)],
      [(119, 1), (117, 1), (111, 1), (129, 1), (105, 1), (135, 0), (118, 1), (116, 1), (114, 1), (143, 1), (128, 1), (108, 1), (102, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Branch 2 of decision-tree split for p = 113. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 113 ≤ p → p ≤ 113 →
    (∃ F ∈ ([
      [(119, 1), (117, 1), (111, 1), (129, 1), (105, 1), (135, 0), (118, 1), (116, 1), (114, 1), (143, 0)],
      [(119, 1), (117, 1), (111, 1), (129, 1), (105, 1), (135, 0), (118, 1), (116, 1), (114, 1), (143, 1), (128, 0), (96, 1), (90, 1), (108, 0)],
      [(119, 1), (117, 1), (111, 1), (129, 1), (105, 1), (135, 0), (118, 1), (116, 1), (114, 1), (143, 1), (128, 0), (96, 1), (90, 1), (108, 1), (102, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Branch 3 of decision-tree split for p = 113. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 113 ≤ p → p ≤ 113 →
    (∃ F ∈ ([
      [(119, 1), (117, 1), (111, 1), (129, 1), (105, 1), (135, 0), (118, 1), (116, 1), (114, 0)],
      [(119, 1), (117, 1), (111, 1), (129, 1), (105, 1), (135, 0), (118, 1), (116, 1), (114, 1), (143, 1), (128, 0), (96, 0)],
      [(119, 1), (117, 1), (111, 1), (129, 1), (105, 1), (135, 0), (118, 1), (116, 1), (114, 1), (143, 1), (128, 0), (96, 1), (90, 1), (108, 1), (102, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Branch 4 of decision-tree split for p = 113. -/
def H4 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 113 ≤ p → p ≤ 113 →
    (∃ F ∈ ([
      [(119, 1), (117, 1), (111, 1), (129, 1), (105, 1), (135, 0), (118, 0)],
      [(119, 1), (117, 1), (111, 1), (129, 1), (105, 1), (135, 0), (118, 1), (116, 1), (114, 1), (143, 1), (128, 0), (96, 1), (90, 0)],
      [(119, 1), (117, 1), (111, 1), (129, 1), (105, 1), (135, 0), (118, 1), (116, 1), (114, 1), (143, 1), (128, 1), (108, 1), (102, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 c p hlo hhi hc hp hq hsym hr hb
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  have hb0 : c 119 = 1 := hmem (119, 1) (by decide)
  have hb1 : c 117 = 1 := hmem (117, 1) (by decide)
  have hb2 : c 111 = 1 := hmem (111, 1) (by decide)
  have hb3 : c 129 = 1 := hmem (129, 1) (by decide)
  have hb4 : c 105 = 1 := hmem (105, 1) (by decide)
  have hb5 : c 135 = 0 := hmem (135, 0) (by decide)
  rcases two (c 118) with hw118_0 | hw118_0
  ·
    exact h4 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 1), (129, 1), (105, 1), (135, 0), (118, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hw118_0]⟩ hp hq hsym hr hb
  ·
    rcases two (c 116) with hw116_1 | hw116_1
    ·
      exact h1 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 1), (129, 1), (105, 1), (135, 0), (118, 1), (116, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hw118_0, hw116_1]⟩ hp hq hsym hr hb
    ·
      rcases two (c 114) with hw114_2 | hw114_2
      ·
        exact h3 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 1), (129, 1), (105, 1), (135, 0), (118, 1), (116, 1), (114, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hw118_0, hw116_1, hw114_2]⟩ hp hq hsym hr hb
      ·
        rcases two (c 143) with hw143_3 | hw143_3
        ·
          exact h2 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 1), (129, 1), (105, 1), (135, 0), (118, 1), (116, 1), (114, 1), (143, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hw118_0, hw116_1, hw114_2, hw143_3]⟩ hp hq hsym hr hb
        ·
          rcases two (c 128) with hw128_4 | hw128_4
          ·
            rcases two (c 96) with hw96_5 | hw96_5
            ·
              exact h3 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 1), (129, 1), (105, 1), (135, 0), (118, 1), (116, 1), (114, 1), (143, 1), (128, 0), (96, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hw118_0, hw116_1, hw114_2, hw143_3, hw128_4, hw96_5]⟩ hp hq hsym hr hb
            ·
              rcases two (c 90) with hw90_6 | hw90_6
              ·
                exact h4 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 1), (129, 1), (105, 1), (135, 0), (118, 1), (116, 1), (114, 1), (143, 1), (128, 0), (96, 1), (90, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hw118_0, hw116_1, hw114_2, hw143_3, hw128_4, hw96_5, hw90_6]⟩ hp hq hsym hr hb
              ·
                rcases two (c 108) with hw108_7 | hw108_7
                ·
                  exact h2 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 1), (129, 1), (105, 1), (135, 0), (118, 1), (116, 1), (114, 1), (143, 1), (128, 0), (96, 1), (90, 1), (108, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hw118_0, hw116_1, hw114_2, hw143_3, hw128_4, hw96_5, hw90_6, hw108_7]⟩ hp hq hsym hr hb
                ·
                  rcases two (c 102) with hw102_8 | hw102_8
                  ·
                    exact h2 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 1), (129, 1), (105, 1), (135, 0), (118, 1), (116, 1), (114, 1), (143, 1), (128, 0), (96, 1), (90, 1), (108, 1), (102, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hw118_0, hw116_1, hw114_2, hw143_3, hw128_4, hw96_5, hw90_6, hw108_7, hw102_8]⟩ hp hq hsym hr hb
                  ·
                    exact h3 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 1), (129, 1), (105, 1), (135, 0), (118, 1), (116, 1), (114, 1), (143, 1), (128, 0), (96, 1), (90, 1), (108, 1), (102, 1)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hw118_0, hw116_1, hw114_2, hw143_3, hw128_4, hw96_5, hw90_6, hw108_7, hw102_8]⟩ hp hq hsym hr hb
          ·
            rcases two (c 108) with hw108_5 | hw108_5
            ·
              exact h1 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 1), (129, 1), (105, 1), (135, 0), (118, 1), (116, 1), (114, 1), (143, 1), (128, 1), (108, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hw118_0, hw116_1, hw114_2, hw143_3, hw128_4, hw108_5]⟩ hp hq hsym hr hb
            ·
              rcases two (c 102) with hw102_6 | hw102_6
              ·
                exact h4 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 1), (129, 1), (105, 1), (135, 0), (118, 1), (116, 1), (114, 1), (143, 1), (128, 1), (108, 1), (102, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hw118_0, hw116_1, hw114_2, hw143_3, hw128_4, hw108_5, hw102_6]⟩ hp hq hsym hr hb
              ·
                exact h1 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 1), (129, 1), (105, 1), (135, 0), (118, 1), (116, 1), (114, 1), (143, 1), (128, 1), (108, 1), (102, 1)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hw118_0, hw116_1, hw114_2, hw143_3, hw128_4, hw108_5, hw102_6]⟩ hp hq hsym hr hb

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1
