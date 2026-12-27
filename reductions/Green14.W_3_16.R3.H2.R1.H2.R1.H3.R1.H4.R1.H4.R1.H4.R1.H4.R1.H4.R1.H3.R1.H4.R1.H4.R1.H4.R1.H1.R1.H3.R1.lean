import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1
import Mathlib

/-! Balanced 3-way split of the slice with innermost unequal reflection pair 117
into 3 groups of cubes from one refutation tree. -/
-- Credit: @ordinarybob

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1

/-- The slice p = 117, part 1: the colouring extends one of the listed partial colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 117 ≤ p → p ≤ 117 →
    (∃ F ∈ ([
      [(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 1), (110, 0), (108, 1), (136, 1), (140, 1)],
      [(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 1), (110, 1), (107, 0), (140, 1), (136, 1), (132, 1)],
      [(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 1), (110, 0), (108, 1), (136, 1), (140, 0)],
      [(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 1), (110, 0), (108, 1), (136, 0)],
      [(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 1), (110, 0), (108, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 117, part 2: the colouring extends one of the listed partial colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 117 ≤ p → p ≤ 117 →
    (∃ F ∈ ([
      [(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 1), (110, 1), (107, 1), (131, 1), (134, 0), (101, 1)],
      [(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 0), (95, 1), (135, 0)],
      [(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 0), (95, 1), (135, 1), (105, 0)],
      [(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 1), (110, 1), (107, 0), (140, 1), (136, 0)],
      [(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 0), (95, 0), (126, 1), (102, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 117, part 3: the colouring extends one of the listed partial colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 117 ≤ p → p ≤ 117 →
    (∃ F ∈ ([
      [(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 0), (95, 0), (126, 1), (102, 1)],
      [(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 1), (110, 1), (107, 0), (140, 0)],
      [(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 1), (110, 1), (107, 1), (131, 1), (134, 0), (101, 0)],
      [(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 0), (95, 0), (126, 0)],
      [(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 1), (110, 1), (107, 0), (140, 1), (136, 1), (132, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1.H3 := by
  intro k1 k2 k3 c p hlo hhi hc q1 q2 q3 q4 q5
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · have w118 : c 118 = 0 := hq (118, 0) (by decide)
    have w119 : c 119 = 1 := hq (119, 1) (by decide)
    have w112 : c 112 = 1 := hq (112, 1) (by decide)
    have w113 : c 113 = 1 := hq (113, 1) (by decide)
    have w114 : c 114 = 1 := hq (114, 1) (by decide)
    have w104 : c 104 = 1 := hq (104, 1) (by decide)
    have w128 : c 128 = 1 := hq (128, 1) (by decide)
    have w110 : c 110 = 1 := hq (110, 1) (by decide)
    have w107 : c 107 = 0 := hq (107, 0) (by decide)
    rcases two (c 140) with w140 | w140
    · exact k3 c p hlo hhi ⟨[(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 1), (110, 1), (107, 0), (140, 0)], by decide, by simp [w118, w119, w112, w113, w114, w104, w128, w110, w107, w140]⟩ q1 q2 q3 q4 q5
    · rcases two (c 136) with w136 | w136
      · exact k2 c p hlo hhi ⟨[(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 1), (110, 1), (107, 0), (140, 1), (136, 0)], by decide, by simp [w118, w119, w112, w113, w114, w104, w128, w110, w107, w140, w136]⟩ q1 q2 q3 q4 q5
      · rcases two (c 132) with w132 | w132
        · exact k3 c p hlo hhi ⟨[(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 1), (110, 1), (107, 0), (140, 1), (136, 1), (132, 0)], by decide, by simp [w118, w119, w112, w113, w114, w104, w128, w110, w107, w140, w136, w132]⟩ q1 q2 q3 q4 q5
        · exact k1 c p hlo hhi ⟨[(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 1), (110, 1), (107, 0), (140, 1), (136, 1), (132, 1)], by decide, by simp [w118, w119, w112, w113, w114, w104, w128, w110, w107, w140, w136, w132]⟩ q1 q2 q3 q4 q5
  · have w118 : c 118 = 0 := hq (118, 0) (by decide)
    have w119 : c 119 = 1 := hq (119, 1) (by decide)
    have w112 : c 112 = 1 := hq (112, 1) (by decide)
    have w113 : c 113 = 1 := hq (113, 1) (by decide)
    have w114 : c 114 = 1 := hq (114, 1) (by decide)
    have w104 : c 104 = 1 := hq (104, 1) (by decide)
    have w128 : c 128 = 1 := hq (128, 1) (by decide)
    have w110 : c 110 = 0 := hq (110, 0) (by decide)
    rcases two (c 108) with w108 | w108
    · exact k1 c p hlo hhi ⟨[(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 1), (110, 0), (108, 0)], by decide, by simp [w118, w119, w112, w113, w114, w104, w128, w110, w108]⟩ q1 q2 q3 q4 q5
    · rcases two (c 136) with w136 | w136
      · exact k1 c p hlo hhi ⟨[(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 1), (110, 0), (108, 1), (136, 0)], by decide, by simp [w118, w119, w112, w113, w114, w104, w128, w110, w108, w136]⟩ q1 q2 q3 q4 q5
      · rcases two (c 140) with w140 | w140
        · exact k1 c p hlo hhi ⟨[(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 1), (110, 0), (108, 1), (136, 1), (140, 0)], by decide, by simp [w118, w119, w112, w113, w114, w104, w128, w110, w108, w136, w140]⟩ q1 q2 q3 q4 q5
        · exact k1 c p hlo hhi ⟨[(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 1), (110, 0), (108, 1), (136, 1), (140, 1)], by decide, by simp [w118, w119, w112, w113, w114, w104, w128, w110, w108, w136, w140]⟩ q1 q2 q3 q4 q5
  · have w118 : c 118 = 0 := hq (118, 0) (by decide)
    have w119 : c 119 = 1 := hq (119, 1) (by decide)
    have w112 : c 112 = 1 := hq (112, 1) (by decide)
    have w113 : c 113 = 1 := hq (113, 1) (by decide)
    have w114 : c 114 = 1 := hq (114, 1) (by decide)
    have w104 : c 104 = 0 := hq (104, 0) (by decide)
    have w95 : c 95 = 0 := hq (95, 0) (by decide)
    rcases two (c 126) with w126 | w126
    · exact k3 c p hlo hhi ⟨[(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 0), (95, 0), (126, 0)], by decide, by simp [w118, w119, w112, w113, w114, w104, w95, w126]⟩ q1 q2 q3 q4 q5
    · rcases two (c 102) with w102 | w102
      · exact k2 c p hlo hhi ⟨[(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 0), (95, 0), (126, 1), (102, 0)], by decide, by simp [w118, w119, w112, w113, w114, w104, w95, w126, w102]⟩ q1 q2 q3 q4 q5
      · exact k3 c p hlo hhi ⟨[(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 0), (95, 0), (126, 1), (102, 1)], by decide, by simp [w118, w119, w112, w113, w114, w104, w95, w126, w102]⟩ q1 q2 q3 q4 q5
  · have w118 : c 118 = 0 := hq (118, 0) (by decide)
    have w119 : c 119 = 1 := hq (119, 1) (by decide)
    have w112 : c 112 = 1 := hq (112, 1) (by decide)
    have w113 : c 113 = 1 := hq (113, 1) (by decide)
    have w114 : c 114 = 1 := hq (114, 1) (by decide)
    have w104 : c 104 = 1 := hq (104, 1) (by decide)
    have w128 : c 128 = 1 := hq (128, 1) (by decide)
    have w110 : c 110 = 1 := hq (110, 1) (by decide)
    have w107 : c 107 = 1 := hq (107, 1) (by decide)
    have w131 : c 131 = 1 := hq (131, 1) (by decide)
    have w134 : c 134 = 0 := hq (134, 0) (by decide)
    rcases two (c 101) with w101 | w101
    · exact k3 c p hlo hhi ⟨[(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 1), (110, 1), (107, 1), (131, 1), (134, 0), (101, 0)], by decide, by simp [w118, w119, w112, w113, w114, w104, w128, w110, w107, w131, w134, w101]⟩ q1 q2 q3 q4 q5
    · exact k2 c p hlo hhi ⟨[(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 1), (110, 1), (107, 1), (131, 1), (134, 0), (101, 1)], by decide, by simp [w118, w119, w112, w113, w114, w104, w128, w110, w107, w131, w134, w101]⟩ q1 q2 q3 q4 q5
  · have w118 : c 118 = 0 := hq (118, 0) (by decide)
    have w119 : c 119 = 1 := hq (119, 1) (by decide)
    have w112 : c 112 = 1 := hq (112, 1) (by decide)
    have w113 : c 113 = 1 := hq (113, 1) (by decide)
    have w114 : c 114 = 1 := hq (114, 1) (by decide)
    have w104 : c 104 = 0 := hq (104, 0) (by decide)
    have w95 : c 95 = 1 := hq (95, 1) (by decide)
    have w135 : c 135 = 0 := hq (135, 0) (by decide)
    exact k2 c p hlo hhi ⟨[(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 0), (95, 1), (135, 0)], by decide, by simp [w118, w119, w112, w113, w114, w104, w95, w135]⟩ q1 q2 q3 q4 q5
  · have w118 : c 118 = 0 := hq (118, 0) (by decide)
    have w119 : c 119 = 1 := hq (119, 1) (by decide)
    have w112 : c 112 = 1 := hq (112, 1) (by decide)
    have w113 : c 113 = 1 := hq (113, 1) (by decide)
    have w114 : c 114 = 1 := hq (114, 1) (by decide)
    have w104 : c 104 = 0 := hq (104, 0) (by decide)
    have w95 : c 95 = 1 := hq (95, 1) (by decide)
    have w135 : c 135 = 1 := hq (135, 1) (by decide)
    have w105 : c 105 = 0 := hq (105, 0) (by decide)
    exact k2 c p hlo hhi ⟨[(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 0), (95, 1), (135, 1), (105, 0)], by decide, by simp [w118, w119, w112, w113, w114, w104, w95, w135, w105]⟩ q1 q2 q3 q4 q5

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1
