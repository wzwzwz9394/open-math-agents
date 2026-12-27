import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
import Mathlib

/-! Split of `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H3` into 4 balanced cube subsets for fast kernel verification. -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1

/-- Subset 1 of partial colourings for p = 112. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 112 ≤ p → p ≤ 112 →
    (∃ F ∈ ([
      [(118, 1), (116, 1), (128, 0), (132, 0), (114, 1), (113, 1), (111, 1)],
      [(118, 1), (116, 1), (128, 0), (132, 0), (114, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Subset 2 of partial colourings for p = 112. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 112 ≤ p → p ≤ 112 →
    (∃ F ∈ ([
      [(118, 1), (116, 0), (129, 1), (117, 1), (113, 1), (115, 1), (133, 1), (141, 1), (137, 1)],
      [(118, 1), (116, 1), (128, 0), (132, 1), (138, 0), (106, 1), (134, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Subset 3 of partial colourings for p = 112. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 112 ≤ p → p ≤ 112 →
    (∃ F ∈ ([
      [(118, 1), (116, 0), (129, 1), (117, 1), (113, 1), (115, 1), (133, 1), (141, 1), (137, 0)],
      [(118, 1), (116, 1), (128, 0), (132, 1), (138, 0), (106, 0)],
      [(118, 1), (116, 1), (128, 0), (132, 0), (114, 1), (113, 1), (111, 0)],
      [(118, 1), (116, 0), (129, 1), (117, 1), (113, 0)],
      [(118, 1), (116, 0), (129, 1), (117, 1), (113, 1), (115, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Subset 4 of partial colourings for p = 112. -/
def H4 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 112 ≤ p → p ≤ 112 →
    (∃ F ∈ ([
      [(118, 1), (116, 0), (129, 1), (117, 1), (113, 1), (115, 1), (133, 0)],
      [(118, 1), (116, 0), (129, 0), (138, 1), (110, 1), (106, 1)],
      [(118, 1), (116, 0), (129, 1), (117, 1), (113, 1), (115, 1), (133, 1), (141, 0)],
      [(118, 1), (116, 1), (128, 0), (132, 0), (114, 1), (113, 0)],
      [(118, 1), (116, 0), (129, 1), (117, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 c p hlo hhi hc hp hq hsym hr hb
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  ·
    exact h4 c p hlo hhi ⟨[(118, 1), (116, 0), (129, 0), (138, 1), (110, 1), (106, 1)], by decide, hmem⟩ hp hq hsym hr hb
  ·
    rcases two (c 117) with hv0 | hv0
    ·
      refine h4 c p hlo hhi ⟨[(118, 1), (116, 0), (129, 1), (117, 0)], by decide, ?_⟩ hp hq hsym hr hb
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl
      · exact hmem (118, 1) (by decide)
      · exact hmem (116, 0) (by decide)
      · exact hmem (129, 1) (by decide)
      · exact hv0
    ·
      rcases two (c 113) with hv1 | hv1
      ·
        refine h3 c p hlo hhi ⟨[(118, 1), (116, 0), (129, 1), (117, 1), (113, 0)], by decide, ?_⟩ hp hq hsym hr hb
        intro q hq'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
        rcases hq' with rfl | rfl | rfl | rfl | rfl
        · exact hmem (118, 1) (by decide)
        · exact hmem (116, 0) (by decide)
        · exact hmem (129, 1) (by decide)
        · exact hv0
        · exact hv1
      ·
        rcases two (c 115) with hv2 | hv2
        ·
          refine h3 c p hlo hhi ⟨[(118, 1), (116, 0), (129, 1), (117, 1), (113, 1), (115, 0)], by decide, ?_⟩ hp hq hsym hr hb
          intro q hq'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
          rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hmem (118, 1) (by decide)
          · exact hmem (116, 0) (by decide)
          · exact hmem (129, 1) (by decide)
          · exact hv0
          · exact hv1
          · exact hv2
        ·
          rcases two (c 133) with hv3 | hv3
          ·
            refine h4 c p hlo hhi ⟨[(118, 1), (116, 0), (129, 1), (117, 1), (113, 1), (115, 1), (133, 0)], by decide, ?_⟩ hp hq hsym hr hb
            intro q hq'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
            rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hmem (118, 1) (by decide)
            · exact hmem (116, 0) (by decide)
            · exact hmem (129, 1) (by decide)
            · exact hv0
            · exact hv1
            · exact hv2
            · exact hv3
          ·
            rcases two (c 141) with hv4 | hv4
            ·
              refine h4 c p hlo hhi ⟨[(118, 1), (116, 0), (129, 1), (117, 1), (113, 1), (115, 1), (133, 1), (141, 0)], by decide, ?_⟩ hp hq hsym hr hb
              intro q hq'
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
              rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact hmem (118, 1) (by decide)
              · exact hmem (116, 0) (by decide)
              · exact hmem (129, 1) (by decide)
              · exact hv0
              · exact hv1
              · exact hv2
              · exact hv3
              · exact hv4
            ·
              rcases two (c 137) with hv5 | hv5
              ·
                refine h3 c p hlo hhi ⟨[(118, 1), (116, 0), (129, 1), (117, 1), (113, 1), (115, 1), (133, 1), (141, 1), (137, 0)], by decide, ?_⟩ hp hq hsym hr hb
                intro q hq'
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
                rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact hmem (118, 1) (by decide)
                · exact hmem (116, 0) (by decide)
                · exact hmem (129, 1) (by decide)
                · exact hv0
                · exact hv1
                · exact hv2
                · exact hv3
                · exact hv4
                · exact hv5
              ·
                refine h2 c p hlo hhi ⟨[(118, 1), (116, 0), (129, 1), (117, 1), (113, 1), (115, 1), (133, 1), (141, 1), (137, 1)], by decide, ?_⟩ hp hq hsym hr hb
                intro q hq'
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
                rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact hmem (118, 1) (by decide)
                · exact hmem (116, 0) (by decide)
                · exact hmem (129, 1) (by decide)
                · exact hv0
                · exact hv1
                · exact hv2
                · exact hv3
                · exact hv4
                · exact hv5
  ·
    rcases two (c 114) with hv0 | hv0
    ·
      refine h1 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 0), (132, 0), (114, 0)], by decide, ?_⟩ hp hq hsym hr hb
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl
      · exact hmem (118, 1) (by decide)
      · exact hmem (116, 1) (by decide)
      · exact hmem (128, 0) (by decide)
      · exact hmem (132, 0) (by decide)
      · exact hv0
    ·
      rcases two (c 113) with hv1 | hv1
      ·
        refine h4 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 0), (132, 0), (114, 1), (113, 0)], by decide, ?_⟩ hp hq hsym hr hb
        intro q hq'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
        rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hmem (118, 1) (by decide)
        · exact hmem (116, 1) (by decide)
        · exact hmem (128, 0) (by decide)
        · exact hmem (132, 0) (by decide)
        · exact hv0
        · exact hv1
      ·
        rcases two (c 111) with hv2 | hv2
        ·
          refine h3 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 0), (132, 0), (114, 1), (113, 1), (111, 0)], by decide, ?_⟩ hp hq hsym hr hb
          intro q hq'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
          rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hmem (118, 1) (by decide)
          · exact hmem (116, 1) (by decide)
          · exact hmem (128, 0) (by decide)
          · exact hmem (132, 0) (by decide)
          · exact hv0
          · exact hv1
          · exact hv2
        ·
          refine h1 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 0), (132, 0), (114, 1), (113, 1), (111, 1)], by decide, ?_⟩ hp hq hsym hr hb
          intro q hq'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
          rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hmem (118, 1) (by decide)
          · exact hmem (116, 1) (by decide)
          · exact hmem (128, 0) (by decide)
          · exact hmem (132, 0) (by decide)
          · exact hv0
          · exact hv1
          · exact hv2
  ·
    exact h3 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 0), (132, 1), (138, 0), (106, 0)], by decide, hmem⟩ hp hq hsym hr hb
  ·
    exact h2 c p hlo hhi ⟨[(118, 1), (116, 1), (128, 0), (132, 1), (138, 0), (106, 1), (134, 0)], by decide, hmem⟩ hp hq hsym hr hb

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1
