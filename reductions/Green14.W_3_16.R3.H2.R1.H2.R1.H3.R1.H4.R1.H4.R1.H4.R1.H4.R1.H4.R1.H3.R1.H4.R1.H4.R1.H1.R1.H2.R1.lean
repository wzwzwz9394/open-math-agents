import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1
import Mathlib

/-! Balanced 4-way cube split of `OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.H2` (p = 114). -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1

/-- Refined cube subset 1 for p = 114. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 114 ≤ p → p ≤ 114 →
    (∃ F ∈ ([
      [(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 0), (112, 1), (130, 1), (136, 1), (127, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Refined cube subset 2 for p = 114. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 114 ≤ p → p ≤ 114 →
    (∃ F ∈ ([
      [(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 0), (112, 1), (130, 1), (136, 0)],
      [(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 1), (127, 1), (128, 1), (129, 1), (130, 0), (113, 1), (131, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Refined cube subset 3 for p = 114. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 114 ≤ p → p ≤ 114 →
    (∃ F ∈ ([
      [(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 0), (112, 0)],
      [(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 1), (127, 1), (128, 1), (129, 1), (130, 0), (113, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Refined cube subset 4 for p = 114. -/
def H4 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 114 ≤ p → p ≤ 114 →
    (∃ F ∈ ([
      [(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 0), (112, 1), (130, 0)],
      [(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 0), (112, 1), (130, 1), (136, 1), (127, 0)],
      [(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 1), (127, 1), (128, 1), (129, 1), (130, 0), (113, 1), (131, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 c p hlo hhi hc hp hq hsym hr hb
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  ·
    rcases two (c 112) with e112_0 | e112_0
    ·
      refine h3 c p hlo hhi ⟨[(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 0), (112, 0)], by decide, ?_⟩ hp hq hsym hr hb
      intro q hqm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
      rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hmem (119, 1) (by decide)
      · exact hmem (118, 1) (by decide)
      · exact hmem (117, 1) (by decide)
      · exact hmem (116, 1) (by decide)
      · exact hmem (115, 1) (by decide)
      · exact hmem (126, 0) (by decide)
      · exact e112_0
    ·
      rcases two (c 130) with e130_1 | e130_1
      ·
        refine h4 c p hlo hhi ⟨[(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 0), (112, 1), (130, 0)], by decide, ?_⟩ hp hq hsym hr hb
        intro q hqm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
        rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hmem (119, 1) (by decide)
        · exact hmem (118, 1) (by decide)
        · exact hmem (117, 1) (by decide)
        · exact hmem (116, 1) (by decide)
        · exact hmem (115, 1) (by decide)
        · exact hmem (126, 0) (by decide)
        · exact e112_0
        · exact e130_1
      ·
        rcases two (c 136) with e136_2 | e136_2
        ·
          refine h2 c p hlo hhi ⟨[(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 0), (112, 1), (130, 1), (136, 0)], by decide, ?_⟩ hp hq hsym hr hb
          intro q hqm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
          rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hmem (119, 1) (by decide)
          · exact hmem (118, 1) (by decide)
          · exact hmem (117, 1) (by decide)
          · exact hmem (116, 1) (by decide)
          · exact hmem (115, 1) (by decide)
          · exact hmem (126, 0) (by decide)
          · exact e112_0
          · exact e130_1
          · exact e136_2
        ·
          rcases two (c 127) with e127_3 | e127_3
          ·
            refine h4 c p hlo hhi ⟨[(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 0), (112, 1), (130, 1), (136, 1), (127, 0)], by decide, ?_⟩ hp hq hsym hr hb
            intro q hqm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
            rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hmem (119, 1) (by decide)
            · exact hmem (118, 1) (by decide)
            · exact hmem (117, 1) (by decide)
            · exact hmem (116, 1) (by decide)
            · exact hmem (115, 1) (by decide)
            · exact hmem (126, 0) (by decide)
            · exact e112_0
            · exact e130_1
            · exact e136_2
            · exact e127_3
          ·
            refine h1 c p hlo hhi ⟨[(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 0), (112, 1), (130, 1), (136, 1), (127, 1)], by decide, ?_⟩ hp hq hsym hr hb
            intro q hqm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
            rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hmem (119, 1) (by decide)
            · exact hmem (118, 1) (by decide)
            · exact hmem (117, 1) (by decide)
            · exact hmem (116, 1) (by decide)
            · exact hmem (115, 1) (by decide)
            · exact hmem (126, 0) (by decide)
            · exact e112_0
            · exact e130_1
            · exact e136_2
            · exact e127_3
  ·
    rcases two (c 113) with e113_0 | e113_0
    ·
      refine h3 c p hlo hhi ⟨[(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 1), (127, 1), (128, 1), (129, 1), (130, 0), (113, 0)], by decide, ?_⟩ hp hq hsym hr hb
      intro q hqm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
      rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hmem (119, 1) (by decide)
      · exact hmem (118, 1) (by decide)
      · exact hmem (117, 1) (by decide)
      · exact hmem (116, 1) (by decide)
      · exact hmem (115, 1) (by decide)
      · exact hmem (126, 1) (by decide)
      · exact hmem (127, 1) (by decide)
      · exact hmem (128, 1) (by decide)
      · exact hmem (129, 1) (by decide)
      · exact hmem (130, 0) (by decide)
      · exact e113_0
    ·
      rcases two (c 131) with e131_1 | e131_1
      ·
        refine h4 c p hlo hhi ⟨[(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 1), (127, 1), (128, 1), (129, 1), (130, 0), (113, 1), (131, 0)], by decide, ?_⟩ hp hq hsym hr hb
        intro q hqm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
        rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hmem (119, 1) (by decide)
        · exact hmem (118, 1) (by decide)
        · exact hmem (117, 1) (by decide)
        · exact hmem (116, 1) (by decide)
        · exact hmem (115, 1) (by decide)
        · exact hmem (126, 1) (by decide)
        · exact hmem (127, 1) (by decide)
        · exact hmem (128, 1) (by decide)
        · exact hmem (129, 1) (by decide)
        · exact hmem (130, 0) (by decide)
        · exact e113_0
        · exact e131_1
      ·
        refine h2 c p hlo hhi ⟨[(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 1), (127, 1), (128, 1), (129, 1), (130, 0), (113, 1), (131, 1)], by decide, ?_⟩ hp hq hsym hr hb
        intro q hqm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
        rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hmem (119, 1) (by decide)
        · exact hmem (118, 1) (by decide)
        · exact hmem (117, 1) (by decide)
        · exact hmem (116, 1) (by decide)
        · exact hmem (115, 1) (by decide)
        · exact hmem (126, 1) (by decide)
        · exact hmem (127, 1) (by decide)
        · exact hmem (128, 1) (by decide)
        · exact hmem (129, 1) (by decide)
        · exact hmem (130, 0) (by decide)
        · exact e113_0
        · exact e131_1

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1
