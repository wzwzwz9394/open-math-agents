import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1
import Mathlib

/-! Balanced split of `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H1` into 3 CI-safe subsets for p = 113. -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1

/-- Subset 1 of partial colourings for p = 113. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 113 ≤ p → p ≤ 113 →
    (∃ F ∈ ([
      [(119, 1), (117, 1), (111, 1), (129, 0), (133, 0), (99, 1), (102, 0), (107, 1), (103, 1)],
      [(119, 1), (117, 1), (111, 1), (129, 0), (133, 0), (99, 1), (102, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Subset 2 of partial colourings for p = 113. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 113 ≤ p → p ≤ 113 →
    (∃ F ∈ ([
      [(119, 1), (117, 1), (111, 1), (129, 0), (133, 1), (127, 0), (116, 0)],
      [(119, 1), (117, 1), (111, 1), (129, 0), (133, 1), (127, 0), (116, 1), (115, 0)],
      [(119, 1), (117, 1), (111, 1), (129, 0), (133, 1), (127, 0), (116, 1), (115, 1), (110, 0)],
      [(119, 1), (117, 1), (111, 1), (129, 0), (133, 1), (127, 0), (116, 1), (115, 1), (110, 1), (108, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Subset 3 of partial colourings for p = 113. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 113 ≤ p → p ≤ 113 →
    (∃ F ∈ ([
      [(119, 1), (117, 1), (111, 1), (129, 0), (133, 1), (127, 0), (116, 1), (115, 1), (110, 1), (108, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 h3 c p hlo hhi hc hp hq hsym hr hb
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact h1 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 1), (129, 0), (133, 0), (99, 1), (102, 0), (107, 1), (103, 1)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h1 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 1), (129, 0), (133, 0), (99, 1), (102, 1)], by decide, hmem⟩ hp hq hsym hr hb
  ·
    rcases two (c 116) with hx_0 | hx_0
    ·
      refine h2 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 1), (129, 0), (133, 1), (127, 0), (116, 0)], by decide, ?_⟩ hp hq hsym hr hb
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hmem (119, 1) (by decide)
      · exact hmem (117, 1) (by decide)
      · exact hmem (111, 1) (by decide)
      · exact hmem (129, 0) (by decide)
      · exact hmem (133, 1) (by decide)
      · exact hmem (127, 0) (by decide)
      · exact hx_0
    ·
      rcases two (c 115) with hx_1 | hx_1
      ·
        refine h2 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 1), (129, 0), (133, 1), (127, 0), (116, 1), (115, 0)], by decide, ?_⟩ hp hq hsym hr hb
        intro q hq'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
        rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hmem (119, 1) (by decide)
        · exact hmem (117, 1) (by decide)
        · exact hmem (111, 1) (by decide)
        · exact hmem (129, 0) (by decide)
        · exact hmem (133, 1) (by decide)
        · exact hmem (127, 0) (by decide)
        · exact hx_0
        · exact hx_1
      ·
        rcases two (c 110) with hx_2 | hx_2
        ·
          refine h2 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 1), (129, 0), (133, 1), (127, 0), (116, 1), (115, 1), (110, 0)], by decide, ?_⟩ hp hq hsym hr hb
          intro q hq'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
          rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hmem (119, 1) (by decide)
          · exact hmem (117, 1) (by decide)
          · exact hmem (111, 1) (by decide)
          · exact hmem (129, 0) (by decide)
          · exact hmem (133, 1) (by decide)
          · exact hmem (127, 0) (by decide)
          · exact hx_0
          · exact hx_1
          · exact hx_2
        ·
          rcases two (c 108) with hx_3 | hx_3
          ·
            refine h2 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 1), (129, 0), (133, 1), (127, 0), (116, 1), (115, 1), (110, 1), (108, 0)], by decide, ?_⟩ hp hq hsym hr hb
            intro q hq'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
            rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hmem (119, 1) (by decide)
            · exact hmem (117, 1) (by decide)
            · exact hmem (111, 1) (by decide)
            · exact hmem (129, 0) (by decide)
            · exact hmem (133, 1) (by decide)
            · exact hmem (127, 0) (by decide)
            · exact hx_0
            · exact hx_1
            · exact hx_2
            · exact hx_3
          ·
            refine h3 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 1), (129, 0), (133, 1), (127, 0), (116, 1), (115, 1), (110, 1), (108, 1)], by decide, ?_⟩ hp hq hsym hr hb
            intro q hq'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
            rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hmem (119, 1) (by decide)
            · exact hmem (117, 1) (by decide)
            · exact hmem (111, 1) (by decide)
            · exact hmem (129, 0) (by decide)
            · exact hmem (133, 1) (by decide)
            · exact hmem (127, 0) (by decide)
            · exact hx_0
            · exact hx_1
            · exact hx_2
            · exact hx_3

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1
