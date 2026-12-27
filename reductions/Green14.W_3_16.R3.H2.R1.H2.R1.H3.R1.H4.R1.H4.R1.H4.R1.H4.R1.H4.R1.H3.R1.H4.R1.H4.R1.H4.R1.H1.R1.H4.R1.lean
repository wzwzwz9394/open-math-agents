import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1
import Mathlib

/-! Balanced 3-way split of the slice with innermost unequal reflection pair 117
into 3 groups of cubes from one refutation tree. -/
-- Credit: @ordinarybob

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1

/-- The slice p = 117, part 1: the colouring extends one of the listed partial colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 117 ≤ p → p ≤ 117 →
    (∃ F ∈ ([
      [(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 0), (95, 1), (135, 1), (105, 1), (110, 1), (100, 1), (140, 0)],
      [(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 0), (95, 1), (135, 1), (105, 1), (110, 0)],
      [(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 0), (107, 1), (111, 1), (103, 1), (109, 0)],
      [(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 1), (110, 1), (107, 1), (131, 1), (134, 1), (101, 0)],
      [(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 0), (107, 1), (111, 1), (103, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 117, part 2: the colouring extends one of the listed partial colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 117 ≤ p → p ≤ 117 →
    (∃ F ∈ ([
      [(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 0), (107, 1), (111, 1), (103, 1), (109, 1)],
      [(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 0), (107, 1), (111, 0)],
      [(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 1), (110, 1), (107, 1), (131, 1), (134, 1), (101, 1), (98, 0)],
      [(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 1), (110, 1), (107, 1), (131, 1), (134, 1), (101, 1), (98, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 117, part 3: the colouring extends one of the listed partial colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 117 ≤ p → p ≤ 117 →
    (∃ F ∈ ([
      [(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 0), (95, 1), (135, 1), (105, 1), (110, 1), (100, 1), (140, 1)],
      [(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 1), (110, 1), (107, 1), (131, 0)],
      [(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 0), (95, 1), (135, 1), (105, 1), (110, 1), (100, 0)],
      [(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 0), (107, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1.H4 := by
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
    have w104 : c 104 = 0 := hq (104, 0) (by decide)
    have w95 : c 95 = 1 := hq (95, 1) (by decide)
    have w135 : c 135 = 1 := hq (135, 1) (by decide)
    have w105 : c 105 = 1 := hq (105, 1) (by decide)
    rcases two (c 110) with w110 | w110
    · exact k1 c p hlo hhi ⟨[(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 0), (95, 1), (135, 1), (105, 1), (110, 0)], by decide, by simp [w118, w119, w112, w113, w114, w104, w95, w135, w105, w110]⟩ q1 q2 q3 q4 q5
    · rcases two (c 100) with w100 | w100
      · exact k3 c p hlo hhi ⟨[(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 0), (95, 1), (135, 1), (105, 1), (110, 1), (100, 0)], by decide, by simp [w118, w119, w112, w113, w114, w104, w95, w135, w105, w110, w100]⟩ q1 q2 q3 q4 q5
      · rcases two (c 140) with w140 | w140
        · exact k1 c p hlo hhi ⟨[(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 0), (95, 1), (135, 1), (105, 1), (110, 1), (100, 1), (140, 0)], by decide, by simp [w118, w119, w112, w113, w114, w104, w95, w135, w105, w110, w100, w140]⟩ q1 q2 q3 q4 q5
        · exact k3 c p hlo hhi ⟨[(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 0), (95, 1), (135, 1), (105, 1), (110, 1), (100, 1), (140, 1)], by decide, by simp [w118, w119, w112, w113, w114, w104, w95, w135, w105, w110, w100, w140]⟩ q1 q2 q3 q4 q5
  · have w118 : c 118 = 0 := hq (118, 0) (by decide)
    have w119 : c 119 = 1 := hq (119, 1) (by decide)
    have w112 : c 112 = 1 := hq (112, 1) (by decide)
    have w113 : c 113 = 1 := hq (113, 1) (by decide)
    have w114 : c 114 = 1 := hq (114, 1) (by decide)
    have w104 : c 104 = 1 := hq (104, 1) (by decide)
    have w128 : c 128 = 0 := hq (128, 0) (by decide)
    have w107 : c 107 = 1 := hq (107, 1) (by decide)
    rcases two (c 111) with w111 | w111
    · exact k2 c p hlo hhi ⟨[(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 0), (107, 1), (111, 0)], by decide, by simp [w118, w119, w112, w113, w114, w104, w128, w107, w111]⟩ q1 q2 q3 q4 q5
    · rcases two (c 103) with w103 | w103
      · exact k1 c p hlo hhi ⟨[(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 0), (107, 1), (111, 1), (103, 0)], by decide, by simp [w118, w119, w112, w113, w114, w104, w128, w107, w111, w103]⟩ q1 q2 q3 q4 q5
      · rcases two (c 109) with w109 | w109
        · exact k1 c p hlo hhi ⟨[(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 0), (107, 1), (111, 1), (103, 1), (109, 0)], by decide, by simp [w118, w119, w112, w113, w114, w104, w128, w107, w111, w103, w109]⟩ q1 q2 q3 q4 q5
        · exact k2 c p hlo hhi ⟨[(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 0), (107, 1), (111, 1), (103, 1), (109, 1)], by decide, by simp [w118, w119, w112, w113, w114, w104, w128, w107, w111, w103, w109]⟩ q1 q2 q3 q4 q5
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
    have w134 : c 134 = 1 := hq (134, 1) (by decide)
    have w101 : c 101 = 1 := hq (101, 1) (by decide)
    rcases two (c 98) with w98 | w98
    · exact k2 c p hlo hhi ⟨[(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 1), (110, 1), (107, 1), (131, 1), (134, 1), (101, 1), (98, 0)], by decide, by simp [w118, w119, w112, w113, w114, w104, w128, w110, w107, w131, w134, w101, w98]⟩ q1 q2 q3 q4 q5
    · exact k2 c p hlo hhi ⟨[(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 1), (110, 1), (107, 1), (131, 1), (134, 1), (101, 1), (98, 1)], by decide, by simp [w118, w119, w112, w113, w114, w104, w128, w110, w107, w131, w134, w101, w98]⟩ q1 q2 q3 q4 q5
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
    have w134 : c 134 = 1 := hq (134, 1) (by decide)
    have w101 : c 101 = 0 := hq (101, 0) (by decide)
    exact k1 c p hlo hhi ⟨[(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 1), (110, 1), (107, 1), (131, 1), (134, 1), (101, 0)], by decide, by simp [w118, w119, w112, w113, w114, w104, w128, w110, w107, w131, w134, w101]⟩ q1 q2 q3 q4 q5
  · have w118 : c 118 = 0 := hq (118, 0) (by decide)
    have w119 : c 119 = 1 := hq (119, 1) (by decide)
    have w112 : c 112 = 1 := hq (112, 1) (by decide)
    have w113 : c 113 = 1 := hq (113, 1) (by decide)
    have w114 : c 114 = 1 := hq (114, 1) (by decide)
    have w104 : c 104 = 1 := hq (104, 1) (by decide)
    have w128 : c 128 = 1 := hq (128, 1) (by decide)
    have w110 : c 110 = 1 := hq (110, 1) (by decide)
    have w107 : c 107 = 1 := hq (107, 1) (by decide)
    have w131 : c 131 = 0 := hq (131, 0) (by decide)
    exact k3 c p hlo hhi ⟨[(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 1), (110, 1), (107, 1), (131, 0)], by decide, by simp [w118, w119, w112, w113, w114, w104, w128, w110, w107, w131]⟩ q1 q2 q3 q4 q5
  · have w118 : c 118 = 0 := hq (118, 0) (by decide)
    have w119 : c 119 = 1 := hq (119, 1) (by decide)
    have w112 : c 112 = 1 := hq (112, 1) (by decide)
    have w113 : c 113 = 1 := hq (113, 1) (by decide)
    have w114 : c 114 = 1 := hq (114, 1) (by decide)
    have w104 : c 104 = 1 := hq (104, 1) (by decide)
    have w128 : c 128 = 0 := hq (128, 0) (by decide)
    have w107 : c 107 = 0 := hq (107, 0) (by decide)
    exact k3 c p hlo hhi ⟨[(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 0), (107, 0)], by decide, by simp [w118, w119, w112, w113, w114, w104, w128, w107]⟩ q1 q2 q3 q4 q5

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1
