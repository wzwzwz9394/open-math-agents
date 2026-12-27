import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1
import Mathlib

/-! Balanced 3-way cube split of `OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1.H2` (p = 113). -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1

/-- Refined cube subset 1 for p = 113. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 113 ≤ p → p ≤ 113 →
    (∃ F ∈ ([
      [(119, 0), (115, 1), (117, 0)],
      [(119, 0), (115, 1), (117, 1), (136, 1), (130, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Refined cube subset 2 for p = 113. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 113 ≤ p → p ≤ 113 →
    (∃ F ∈ ([
      [(119, 0), (115, 0)],
      [(119, 0), (115, 1), (117, 1), (136, 0)],
      [(119, 1), (117, 1), (111, 0), (118, 1), (116, 0)],
      [(119, 1), (117, 1), (111, 0), (118, 1), (116, 1), (114, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Refined cube subset 3 for p = 113. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 113 ≤ p → p ≤ 113 →
    (∃ F ∈ ([
      [(119, 0), (115, 1), (117, 1), (136, 1), (130, 0)],
      [(119, 1), (117, 1), (111, 0), (118, 0)],
      [(119, 1), (117, 1), (111, 1), (129, 0), (133, 0), (99, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 h3 c p hlo hhi hc hp hq hsym hr hb
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  ·
    rcases two (c 115) with e115_0 | e115_0
    ·
      refine h2 c p hlo hhi ⟨[(119, 0), (115, 0)], by decide, ?_⟩ hp hq hsym hr hb
      intro q hqm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
      rcases hqm with rfl | rfl
      · exact hmem (119, 0) (by decide)
      · exact e115_0
    ·
      rcases two (c 117) with e117_1 | e117_1
      ·
        refine h1 c p hlo hhi ⟨[(119, 0), (115, 1), (117, 0)], by decide, ?_⟩ hp hq hsym hr hb
        intro q hqm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
        rcases hqm with rfl | rfl | rfl
        · exact hmem (119, 0) (by decide)
        · exact e115_0
        · exact e117_1
      ·
        rcases two (c 136) with e136_2 | e136_2
        ·
          refine h2 c p hlo hhi ⟨[(119, 0), (115, 1), (117, 1), (136, 0)], by decide, ?_⟩ hp hq hsym hr hb
          intro q hqm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
          rcases hqm with rfl | rfl | rfl | rfl
          · exact hmem (119, 0) (by decide)
          · exact e115_0
          · exact e117_1
          · exact e136_2
        ·
          rcases two (c 130) with e130_3 | e130_3
          ·
            refine h3 c p hlo hhi ⟨[(119, 0), (115, 1), (117, 1), (136, 1), (130, 0)], by decide, ?_⟩ hp hq hsym hr hb
            intro q hqm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
            rcases hqm with rfl | rfl | rfl | rfl | rfl
            · exact hmem (119, 0) (by decide)
            · exact e115_0
            · exact e117_1
            · exact e136_2
            · exact e130_3
          ·
            refine h1 c p hlo hhi ⟨[(119, 0), (115, 1), (117, 1), (136, 1), (130, 1)], by decide, ?_⟩ hp hq hsym hr hb
            intro q hqm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
            rcases hqm with rfl | rfl | rfl | rfl | rfl
            · exact hmem (119, 0) (by decide)
            · exact e115_0
            · exact e117_1
            · exact e136_2
            · exact e130_3
  ·
    exact h3 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 0), (118, 0)], by decide, hmem⟩ hp hq hsym hr hb
  ·
    exact h2 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 0), (118, 1), (116, 0)], by decide, hmem⟩ hp hq hsym hr hb
  ·
    exact h2 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 0), (118, 1), (116, 1), (114, 0)], by decide, hmem⟩ hp hq hsym hr hb
  ·
    exact h3 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 1), (129, 0), (133, 0), (99, 0)], by decide, hmem⟩ hp hq hsym hr hb

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1
