import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1
import Mathlib

/-! Balanced 3-way cube split of `OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1` (p = 114). -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1

/-- Refined cube subset 1 for p = 114. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 114 ≤ p → p ≤ 114 →
    (∃ F ∈ ([
      [(119, 0), (116, 0)],
      [(119, 0), (116, 1), (136, 1), (127, 1), (106, 1), (133, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Refined cube subset 2 for p = 114. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 114 ≤ p → p ≤ 114 →
    (∃ F ∈ ([
      [(119, 0), (116, 1), (136, 0)],
      [(119, 0), (116, 1), (136, 1), (127, 1), (106, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Refined cube subset 3 for p = 114. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 114 ≤ p → p ≤ 114 →
    (∃ F ∈ ([
      [(119, 0), (116, 1), (136, 1), (127, 0)],
      [(119, 0), (116, 1), (136, 1), (127, 1), (106, 1), (133, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 c p hlo hhi hc hp hq hsym hr hb
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  rcases two (c 116) with e116_0 | e116_0
  ·
    refine h1 c p hlo hhi ⟨[(119, 0), (116, 0)], by decide, ?_⟩ hp hq hsym hr hb
    intro q hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl
    · exact hmem (119, 0) (by decide)
    · exact e116_0
  ·
    rcases two (c 136) with e136_1 | e136_1
    ·
      refine h2 c p hlo hhi ⟨[(119, 0), (116, 1), (136, 0)], by decide, ?_⟩ hp hq hsym hr hb
      intro q hqm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
      rcases hqm with rfl | rfl | rfl
      · exact hmem (119, 0) (by decide)
      · exact e116_0
      · exact e136_1
    ·
      rcases two (c 127) with e127_2 | e127_2
      ·
        refine h3 c p hlo hhi ⟨[(119, 0), (116, 1), (136, 1), (127, 0)], by decide, ?_⟩ hp hq hsym hr hb
        intro q hqm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
        rcases hqm with rfl | rfl | rfl | rfl
        · exact hmem (119, 0) (by decide)
        · exact e116_0
        · exact e136_1
        · exact e127_2
      ·
        rcases two (c 106) with e106_3 | e106_3
        ·
          refine h2 c p hlo hhi ⟨[(119, 0), (116, 1), (136, 1), (127, 1), (106, 0)], by decide, ?_⟩ hp hq hsym hr hb
          intro q hqm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
          rcases hqm with rfl | rfl | rfl | rfl | rfl
          · exact hmem (119, 0) (by decide)
          · exact e116_0
          · exact e136_1
          · exact e127_2
          · exact e106_3
        ·
          rcases two (c 133) with e133_4 | e133_4
          ·
            refine h3 c p hlo hhi ⟨[(119, 0), (116, 1), (136, 1), (127, 1), (106, 1), (133, 0)], by decide, ?_⟩ hp hq hsym hr hb
            intro q hqm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
            rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl
            · exact hmem (119, 0) (by decide)
            · exact e116_0
            · exact e136_1
            · exact e127_2
            · exact e106_3
            · exact e133_4
          ·
            refine h1 c p hlo hhi ⟨[(119, 0), (116, 1), (136, 1), (127, 1), (106, 1), (133, 1)], by decide, ?_⟩ hp hq hsym hr hb
            intro q hqm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
            rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl
            · exact hmem (119, 0) (by decide)
            · exact e116_0
            · exact e136_1
            · exact e127_2
            · exact e106_3
            · exact e133_4

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
