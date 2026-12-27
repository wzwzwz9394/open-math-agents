import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1
import Mathlib

/-! Balanced split of `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H1` into 4 CI-safe subsets for p = 115. -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1

/-- Subset 1 of partial colourings for p = 115. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 0), (117, 1), (118, 1), (119, 1), (134, 0), (103, 0)],
      [(116, 0), (117, 1), (118, 1), (119, 1), (134, 0), (103, 1), (89, 0)],
      [(116, 0), (117, 1), (118, 1), (119, 1), (134, 0), (103, 1), (89, 1), (138, 0)],
      [(116, 0), (117, 1), (118, 1), (119, 1), (134, 0), (103, 1), (89, 1), (138, 1), (110, 0)],
      [(116, 0), (117, 1), (118, 1), (119, 1), (134, 0), (103, 1), (89, 1), (138, 1), (110, 1), (82, 0)],
      [(116, 0), (117, 1), (118, 1), (119, 1), (134, 0), (103, 1), (89, 1), (138, 1), (110, 1), (82, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Subset 2 of partial colourings for p = 115. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 0), (117, 1), (118, 1), (119, 1), (134, 1), (138, 0), (144, 0)],
      [(116, 0), (117, 1), (118, 1), (119, 1), (134, 1), (138, 0), (144, 1), (104, 0)],
      [(116, 0), (117, 1), (118, 1), (119, 1), (134, 1), (138, 0), (144, 1), (104, 1), (99, 0)],
      [(116, 0), (117, 1), (118, 1), (119, 1), (134, 1), (138, 0), (144, 1), (104, 1), (99, 1)],
      [(116, 0), (117, 1), (118, 1), (119, 1), (134, 1), (138, 1), (142, 0), (139, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Subset 3 of partial colourings for p = 115. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 0), (117, 1), (118, 1), (119, 1), (134, 1), (138, 1), (142, 0), (139, 1)],
      [(116, 0), (117, 1), (118, 1), (119, 1), (134, 1), (138, 1), (142, 1), (136, 0)],
      [(116, 0), (117, 1), (118, 1), (119, 1), (134, 1), (138, 1), (142, 1), (136, 1), (140, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Subset 4 of partial colourings for p = 115. -/
def H4 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 0), (117, 1), (118, 1), (119, 1), (134, 1), (138, 1), (142, 1), (136, 1), (140, 1), (146, 0)],
      [(116, 0), (117, 1), (118, 1), (119, 1), (134, 1), (138, 1), (142, 1), (136, 1), (140, 1), (146, 1), (126, 0)],
      [(116, 0), (117, 1), (118, 1), (119, 1), (134, 1), (138, 1), (142, 1), (136, 1), (140, 1), (146, 1), (126, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 c p hlo hhi hc hp hq hsym hr hb
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  rcases two (c 134) with hx_0 | hx_0
  ·
    rcases two (c 103) with hx_1 | hx_1
    ·
      refine h1 c p hlo hhi ⟨[(116, 0), (117, 1), (118, 1), (119, 1), (134, 0), (103, 0)], by decide, ?_⟩ hp hq hsym hr hb
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hmem (116, 0) (by decide)
      · exact hmem (117, 1) (by decide)
      · exact hmem (118, 1) (by decide)
      · exact hmem (119, 1) (by decide)
      · exact hx_0
      · exact hx_1
    ·
      rcases two (c 89) with hx_2 | hx_2
      ·
        refine h1 c p hlo hhi ⟨[(116, 0), (117, 1), (118, 1), (119, 1), (134, 0), (103, 1), (89, 0)], by decide, ?_⟩ hp hq hsym hr hb
        intro q hq'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
        rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hmem (116, 0) (by decide)
        · exact hmem (117, 1) (by decide)
        · exact hmem (118, 1) (by decide)
        · exact hmem (119, 1) (by decide)
        · exact hx_0
        · exact hx_1
        · exact hx_2
      ·
        rcases two (c 138) with hx_3 | hx_3
        ·
          refine h1 c p hlo hhi ⟨[(116, 0), (117, 1), (118, 1), (119, 1), (134, 0), (103, 1), (89, 1), (138, 0)], by decide, ?_⟩ hp hq hsym hr hb
          intro q hq'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
          rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hmem (116, 0) (by decide)
          · exact hmem (117, 1) (by decide)
          · exact hmem (118, 1) (by decide)
          · exact hmem (119, 1) (by decide)
          · exact hx_0
          · exact hx_1
          · exact hx_2
          · exact hx_3
        ·
          rcases two (c 110) with hx_4 | hx_4
          ·
            refine h1 c p hlo hhi ⟨[(116, 0), (117, 1), (118, 1), (119, 1), (134, 0), (103, 1), (89, 1), (138, 1), (110, 0)], by decide, ?_⟩ hp hq hsym hr hb
            intro q hq'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
            rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hmem (116, 0) (by decide)
            · exact hmem (117, 1) (by decide)
            · exact hmem (118, 1) (by decide)
            · exact hmem (119, 1) (by decide)
            · exact hx_0
            · exact hx_1
            · exact hx_2
            · exact hx_3
            · exact hx_4
          ·
            rcases two (c 82) with hx_5 | hx_5
            ·
              refine h1 c p hlo hhi ⟨[(116, 0), (117, 1), (118, 1), (119, 1), (134, 0), (103, 1), (89, 1), (138, 1), (110, 1), (82, 0)], by decide, ?_⟩ hp hq hsym hr hb
              intro q hq'
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
              rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact hmem (116, 0) (by decide)
              · exact hmem (117, 1) (by decide)
              · exact hmem (118, 1) (by decide)
              · exact hmem (119, 1) (by decide)
              · exact hx_0
              · exact hx_1
              · exact hx_2
              · exact hx_3
              · exact hx_4
              · exact hx_5
            ·
              refine h1 c p hlo hhi ⟨[(116, 0), (117, 1), (118, 1), (119, 1), (134, 0), (103, 1), (89, 1), (138, 1), (110, 1), (82, 1)], by decide, ?_⟩ hp hq hsym hr hb
              intro q hq'
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
              rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact hmem (116, 0) (by decide)
              · exact hmem (117, 1) (by decide)
              · exact hmem (118, 1) (by decide)
              · exact hmem (119, 1) (by decide)
              · exact hx_0
              · exact hx_1
              · exact hx_2
              · exact hx_3
              · exact hx_4
              · exact hx_5
  ·
    rcases two (c 138) with hx_1 | hx_1
    ·
      rcases two (c 144) with hx_2 | hx_2
      ·
        refine h2 c p hlo hhi ⟨[(116, 0), (117, 1), (118, 1), (119, 1), (134, 1), (138, 0), (144, 0)], by decide, ?_⟩ hp hq hsym hr hb
        intro q hq'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
        rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hmem (116, 0) (by decide)
        · exact hmem (117, 1) (by decide)
        · exact hmem (118, 1) (by decide)
        · exact hmem (119, 1) (by decide)
        · exact hx_0
        · exact hx_1
        · exact hx_2
      ·
        rcases two (c 104) with hx_3 | hx_3
        ·
          refine h2 c p hlo hhi ⟨[(116, 0), (117, 1), (118, 1), (119, 1), (134, 1), (138, 0), (144, 1), (104, 0)], by decide, ?_⟩ hp hq hsym hr hb
          intro q hq'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
          rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hmem (116, 0) (by decide)
          · exact hmem (117, 1) (by decide)
          · exact hmem (118, 1) (by decide)
          · exact hmem (119, 1) (by decide)
          · exact hx_0
          · exact hx_1
          · exact hx_2
          · exact hx_3
        ·
          rcases two (c 99) with hx_4 | hx_4
          ·
            refine h2 c p hlo hhi ⟨[(116, 0), (117, 1), (118, 1), (119, 1), (134, 1), (138, 0), (144, 1), (104, 1), (99, 0)], by decide, ?_⟩ hp hq hsym hr hb
            intro q hq'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
            rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hmem (116, 0) (by decide)
            · exact hmem (117, 1) (by decide)
            · exact hmem (118, 1) (by decide)
            · exact hmem (119, 1) (by decide)
            · exact hx_0
            · exact hx_1
            · exact hx_2
            · exact hx_3
            · exact hx_4
          ·
            refine h2 c p hlo hhi ⟨[(116, 0), (117, 1), (118, 1), (119, 1), (134, 1), (138, 0), (144, 1), (104, 1), (99, 1)], by decide, ?_⟩ hp hq hsym hr hb
            intro q hq'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
            rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hmem (116, 0) (by decide)
            · exact hmem (117, 1) (by decide)
            · exact hmem (118, 1) (by decide)
            · exact hmem (119, 1) (by decide)
            · exact hx_0
            · exact hx_1
            · exact hx_2
            · exact hx_3
            · exact hx_4
    ·
      rcases two (c 142) with hx_2 | hx_2
      ·
        rcases two (c 139) with hx_3 | hx_3
        ·
          refine h2 c p hlo hhi ⟨[(116, 0), (117, 1), (118, 1), (119, 1), (134, 1), (138, 1), (142, 0), (139, 0)], by decide, ?_⟩ hp hq hsym hr hb
          intro q hq'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
          rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hmem (116, 0) (by decide)
          · exact hmem (117, 1) (by decide)
          · exact hmem (118, 1) (by decide)
          · exact hmem (119, 1) (by decide)
          · exact hx_0
          · exact hx_1
          · exact hx_2
          · exact hx_3
        ·
          refine h3 c p hlo hhi ⟨[(116, 0), (117, 1), (118, 1), (119, 1), (134, 1), (138, 1), (142, 0), (139, 1)], by decide, ?_⟩ hp hq hsym hr hb
          intro q hq'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
          rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hmem (116, 0) (by decide)
          · exact hmem (117, 1) (by decide)
          · exact hmem (118, 1) (by decide)
          · exact hmem (119, 1) (by decide)
          · exact hx_0
          · exact hx_1
          · exact hx_2
          · exact hx_3
      ·
        rcases two (c 136) with hx_3 | hx_3
        ·
          refine h3 c p hlo hhi ⟨[(116, 0), (117, 1), (118, 1), (119, 1), (134, 1), (138, 1), (142, 1), (136, 0)], by decide, ?_⟩ hp hq hsym hr hb
          intro q hq'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
          rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hmem (116, 0) (by decide)
          · exact hmem (117, 1) (by decide)
          · exact hmem (118, 1) (by decide)
          · exact hmem (119, 1) (by decide)
          · exact hx_0
          · exact hx_1
          · exact hx_2
          · exact hx_3
        ·
          rcases two (c 140) with hx_4 | hx_4
          ·
            refine h3 c p hlo hhi ⟨[(116, 0), (117, 1), (118, 1), (119, 1), (134, 1), (138, 1), (142, 1), (136, 1), (140, 0)], by decide, ?_⟩ hp hq hsym hr hb
            intro q hq'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
            rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hmem (116, 0) (by decide)
            · exact hmem (117, 1) (by decide)
            · exact hmem (118, 1) (by decide)
            · exact hmem (119, 1) (by decide)
            · exact hx_0
            · exact hx_1
            · exact hx_2
            · exact hx_3
            · exact hx_4
          ·
            rcases two (c 146) with hx_5 | hx_5
            ·
              refine h4 c p hlo hhi ⟨[(116, 0), (117, 1), (118, 1), (119, 1), (134, 1), (138, 1), (142, 1), (136, 1), (140, 1), (146, 0)], by decide, ?_⟩ hp hq hsym hr hb
              intro q hq'
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
              rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact hmem (116, 0) (by decide)
              · exact hmem (117, 1) (by decide)
              · exact hmem (118, 1) (by decide)
              · exact hmem (119, 1) (by decide)
              · exact hx_0
              · exact hx_1
              · exact hx_2
              · exact hx_3
              · exact hx_4
              · exact hx_5
            ·
              rcases two (c 126) with hx_6 | hx_6
              ·
                refine h4 c p hlo hhi ⟨[(116, 0), (117, 1), (118, 1), (119, 1), (134, 1), (138, 1), (142, 1), (136, 1), (140, 1), (146, 1), (126, 0)], by decide, ?_⟩ hp hq hsym hr hb
                intro q hq'
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
                rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact hmem (116, 0) (by decide)
                · exact hmem (117, 1) (by decide)
                · exact hmem (118, 1) (by decide)
                · exact hmem (119, 1) (by decide)
                · exact hx_0
                · exact hx_1
                · exact hx_2
                · exact hx_3
                · exact hx_4
                · exact hx_5
                · exact hx_6
              ·
                refine h4 c p hlo hhi ⟨[(116, 0), (117, 1), (118, 1), (119, 1), (134, 1), (138, 1), (142, 1), (136, 1), (140, 1), (146, 1), (126, 1)], by decide, ?_⟩ hp hq hsym hr hb
                intro q hq'
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
                rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact hmem (116, 0) (by decide)
                · exact hmem (117, 1) (by decide)
                · exact hmem (118, 1) (by decide)
                · exact hmem (119, 1) (by decide)
                · exact hx_0
                · exact hx_1
                · exact hx_2
                · exact hx_3
                · exact hx_4
                · exact hx_5
                · exact hx_6

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1
