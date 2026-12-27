import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1
import Mathlib

/-! Balanced 3-way cube split of `OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1.H2` (p = 114). -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1

/-- Refined cube subset 1 for p = 114. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 114 ≤ p → p ≤ 114 →
    (∃ F ∈ ([
      [(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 0), (112, 1), (130, 1), (136, 0), (139, 1), (143, 0)],
      [(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 0), (112, 1), (130, 1), (136, 0), (139, 1), (143, 1), (135, 1), (127, 0)],
      [(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 0), (112, 1), (130, 1), (136, 0), (139, 1), (143, 1), (135, 1), (127, 1)],
      [(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 1), (127, 1), (128, 1), (129, 1), (130, 0), (113, 1), (131, 1), (111, 1), (109, 1), (133, 0), (107, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Refined cube subset 2 for p = 114. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 114 ≤ p → p ≤ 114 →
    (∃ F ∈ ([
      [(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 0), (112, 1), (130, 1), (136, 0), (139, 0)],
      [(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 1), (127, 1), (128, 1), (129, 1), (130, 0), (113, 1), (131, 1), (111, 0), (137, 0)],
      [(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 1), (127, 1), (128, 1), (129, 1), (130, 0), (113, 1), (131, 1), (111, 1), (109, 1), (133, 0), (107, 0)],
      [(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 1), (127, 1), (128, 1), (129, 1), (130, 0), (113, 1), (131, 1), (111, 1), (109, 1), (133, 1), (107, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Refined cube subset 3 for p = 114. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 114 ≤ p → p ≤ 114 →
    (∃ F ∈ ([
      [(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 0), (112, 1), (130, 1), (136, 0), (139, 1), (143, 1), (135, 0)],
      [(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 1), (127, 1), (128, 1), (129, 1), (130, 0), (113, 1), (131, 1), (111, 0), (137, 1)],
      [(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 1), (127, 1), (128, 1), (129, 1), (130, 0), (113, 1), (131, 1), (111, 1), (109, 0)],
      [(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 1), (127, 1), (128, 1), (129, 1), (130, 0), (113, 1), (131, 1), (111, 1), (109, 1), (133, 1), (107, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 c p hlo hhi hc hp hq hsym hr hb
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  ·
    rcases two (c 139) with e139_0 | e139_0
    ·
      refine h2 c p hlo hhi ⟨[(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 0), (112, 1), (130, 1), (136, 0), (139, 0)], by decide, ?_⟩ hp hq hsym hr hb
      intro q hqm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
      rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hmem (119, 1) (by decide)
      · exact hmem (118, 1) (by decide)
      · exact hmem (117, 1) (by decide)
      · exact hmem (116, 1) (by decide)
      · exact hmem (115, 1) (by decide)
      · exact hmem (126, 0) (by decide)
      · exact hmem (112, 1) (by decide)
      · exact hmem (130, 1) (by decide)
      · exact hmem (136, 0) (by decide)
      · exact e139_0
    ·
      rcases two (c 143) with e143_1 | e143_1
      ·
        refine h1 c p hlo hhi ⟨[(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 0), (112, 1), (130, 1), (136, 0), (139, 1), (143, 0)], by decide, ?_⟩ hp hq hsym hr hb
        intro q hqm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
        rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hmem (119, 1) (by decide)
        · exact hmem (118, 1) (by decide)
        · exact hmem (117, 1) (by decide)
        · exact hmem (116, 1) (by decide)
        · exact hmem (115, 1) (by decide)
        · exact hmem (126, 0) (by decide)
        · exact hmem (112, 1) (by decide)
        · exact hmem (130, 1) (by decide)
        · exact hmem (136, 0) (by decide)
        · exact e139_0
        · exact e143_1
      ·
        rcases two (c 135) with e135_2 | e135_2
        ·
          refine h3 c p hlo hhi ⟨[(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 0), (112, 1), (130, 1), (136, 0), (139, 1), (143, 1), (135, 0)], by decide, ?_⟩ hp hq hsym hr hb
          intro q hqm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
          rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hmem (119, 1) (by decide)
          · exact hmem (118, 1) (by decide)
          · exact hmem (117, 1) (by decide)
          · exact hmem (116, 1) (by decide)
          · exact hmem (115, 1) (by decide)
          · exact hmem (126, 0) (by decide)
          · exact hmem (112, 1) (by decide)
          · exact hmem (130, 1) (by decide)
          · exact hmem (136, 0) (by decide)
          · exact e139_0
          · exact e143_1
          · exact e135_2
        ·
          rcases two (c 127) with e127_3 | e127_3
          ·
            refine h1 c p hlo hhi ⟨[(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 0), (112, 1), (130, 1), (136, 0), (139, 1), (143, 1), (135, 1), (127, 0)], by decide, ?_⟩ hp hq hsym hr hb
            intro q hqm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
            rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hmem (119, 1) (by decide)
            · exact hmem (118, 1) (by decide)
            · exact hmem (117, 1) (by decide)
            · exact hmem (116, 1) (by decide)
            · exact hmem (115, 1) (by decide)
            · exact hmem (126, 0) (by decide)
            · exact hmem (112, 1) (by decide)
            · exact hmem (130, 1) (by decide)
            · exact hmem (136, 0) (by decide)
            · exact e139_0
            · exact e143_1
            · exact e135_2
            · exact e127_3
          ·
            refine h1 c p hlo hhi ⟨[(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 0), (112, 1), (130, 1), (136, 0), (139, 1), (143, 1), (135, 1), (127, 1)], by decide, ?_⟩ hp hq hsym hr hb
            intro q hqm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
            rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hmem (119, 1) (by decide)
            · exact hmem (118, 1) (by decide)
            · exact hmem (117, 1) (by decide)
            · exact hmem (116, 1) (by decide)
            · exact hmem (115, 1) (by decide)
            · exact hmem (126, 0) (by decide)
            · exact hmem (112, 1) (by decide)
            · exact hmem (130, 1) (by decide)
            · exact hmem (136, 0) (by decide)
            · exact e139_0
            · exact e143_1
            · exact e135_2
            · exact e127_3
  ·
    rcases two (c 111) with e111_0 | e111_0
    ·
      rcases two (c 137) with e137_1 | e137_1
      ·
        refine h2 c p hlo hhi ⟨[(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 1), (127, 1), (128, 1), (129, 1), (130, 0), (113, 1), (131, 1), (111, 0), (137, 0)], by decide, ?_⟩ hp hq hsym hr hb
        intro q hqm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
        rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
        · exact hmem (113, 1) (by decide)
        · exact hmem (131, 1) (by decide)
        · exact e111_0
        · exact e137_1
      ·
        refine h3 c p hlo hhi ⟨[(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 1), (127, 1), (128, 1), (129, 1), (130, 0), (113, 1), (131, 1), (111, 0), (137, 1)], by decide, ?_⟩ hp hq hsym hr hb
        intro q hqm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
        rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
        · exact hmem (113, 1) (by decide)
        · exact hmem (131, 1) (by decide)
        · exact e111_0
        · exact e137_1
    ·
      rcases two (c 109) with e109_1 | e109_1
      ·
        refine h3 c p hlo hhi ⟨[(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 1), (127, 1), (128, 1), (129, 1), (130, 0), (113, 1), (131, 1), (111, 1), (109, 0)], by decide, ?_⟩ hp hq hsym hr hb
        intro q hqm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
        rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
        · exact hmem (113, 1) (by decide)
        · exact hmem (131, 1) (by decide)
        · exact e111_0
        · exact e109_1
      ·
        rcases two (c 133) with e133_2 | e133_2
        ·
          rcases two (c 107) with e107_3 | e107_3
          ·
            refine h2 c p hlo hhi ⟨[(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 1), (127, 1), (128, 1), (129, 1), (130, 0), (113, 1), (131, 1), (111, 1), (109, 1), (133, 0), (107, 0)], by decide, ?_⟩ hp hq hsym hr hb
            intro q hqm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
            rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
            · exact hmem (113, 1) (by decide)
            · exact hmem (131, 1) (by decide)
            · exact e111_0
            · exact e109_1
            · exact e133_2
            · exact e107_3
          ·
            refine h1 c p hlo hhi ⟨[(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 1), (127, 1), (128, 1), (129, 1), (130, 0), (113, 1), (131, 1), (111, 1), (109, 1), (133, 0), (107, 1)], by decide, ?_⟩ hp hq hsym hr hb
            intro q hqm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
            rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
            · exact hmem (113, 1) (by decide)
            · exact hmem (131, 1) (by decide)
            · exact e111_0
            · exact e109_1
            · exact e133_2
            · exact e107_3
        ·
          rcases two (c 107) with e107_3 | e107_3
          ·
            refine h2 c p hlo hhi ⟨[(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 1), (127, 1), (128, 1), (129, 1), (130, 0), (113, 1), (131, 1), (111, 1), (109, 1), (133, 1), (107, 0)], by decide, ?_⟩ hp hq hsym hr hb
            intro q hqm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
            rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
            · exact hmem (113, 1) (by decide)
            · exact hmem (131, 1) (by decide)
            · exact e111_0
            · exact e109_1
            · exact e133_2
            · exact e107_3
          ·
            refine h3 c p hlo hhi ⟨[(119, 1), (118, 1), (117, 1), (116, 1), (115, 1), (126, 1), (127, 1), (128, 1), (129, 1), (130, 0), (113, 1), (131, 1), (111, 1), (109, 1), (133, 1), (107, 1)], by decide, ?_⟩ hp hq hsym hr hb
            intro q hqm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
            rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
            · exact hmem (113, 1) (by decide)
            · exact hmem (131, 1) (by decide)
            · exact e111_0
            · exact e109_1
            · exact e133_2
            · exact e107_3

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1
