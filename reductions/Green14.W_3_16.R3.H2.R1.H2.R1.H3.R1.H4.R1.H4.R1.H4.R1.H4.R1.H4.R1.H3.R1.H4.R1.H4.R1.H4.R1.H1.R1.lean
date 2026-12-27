import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-! Split of the slice p = 117 (with c 118 = 0, c 119 = 1) into 4 cube groups:
H1 and H2 are directly provable, and H3, H4 split the remaining branch into balanced halves. -/
-- Credit: @ordinarybob

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1

/-- The slice p = 117, part 1: the colouring extends one of the listed partial colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 117 ≤ p → p ≤ 117 →
    (∃ F ∈ ([
      [(118, 0), (119, 1), (112, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 117, part 2: the colouring extends one of the listed partial colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 117 ≤ p → p ≤ 117 →
    (∃ F ∈ ([
      [(118, 0), (119, 1), (112, 1), (113, 0)],
      [(118, 0), (119, 1), (112, 1), (113, 1), (114, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 117, part 3: the colouring extends one of the listed partial colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 117 ≤ p → p ≤ 117 →
    (∃ F ∈ ([
      [(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 1), (110, 1), (107, 0)],
      [(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 1), (110, 0)],
      [(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 0), (95, 0)],
      [(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 1), (110, 1), (107, 1), (131, 1), (134, 0)],
      [(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 0), (95, 1), (135, 0)],
      [(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 0), (95, 1), (135, 1), (105, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- The slice p = 117, part 4: the colouring extends one of the listed partial colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 117 ≤ p → p ≤ 117 →
    (∃ F ∈ ([
      [(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 0), (95, 1), (135, 1), (105, 1)],
      [(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 0), (107, 1)],
      [(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 1), (110, 1), (107, 1), (131, 1), (134, 1), (101, 1)],
      [(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 1), (110, 1), (107, 1), (131, 1), (134, 1), (101, 0)],
      [(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 1), (110, 1), (107, 1), (131, 0)],
      [(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 0), (107, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro k1 k2 k3 k4 c p hlo hhi hc q1 q2 q3 q4 q5
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  have w118 : c 118 = 0 := hq (118, 0) (by decide)
  have w119 : c 119 = 1 := hq (119, 1) (by decide)
  rcases two (c 112) with w112 | w112
  · exact k1 c p hlo hhi ⟨[(118, 0), (119, 1), (112, 0)], by decide, by simp [w118, w119, w112]⟩ q1 q2 q3 q4 q5
  · rcases two (c 113) with w113 | w113
    · exact k2 c p hlo hhi ⟨[(118, 0), (119, 1), (112, 1), (113, 0)], by decide, by simp [w118, w119, w112, w113]⟩ q1 q2 q3 q4 q5
    · rcases two (c 114) with w114 | w114
      · exact k2 c p hlo hhi ⟨[(118, 0), (119, 1), (112, 1), (113, 1), (114, 0)], by decide, by simp [w118, w119, w112, w113, w114]⟩ q1 q2 q3 q4 q5
      · rcases two (c 104) with w104 | w104
        · rcases two (c 95) with w95 | w95
          · exact k3 c p hlo hhi ⟨[(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 0), (95, 0)], by decide, by simp [w118, w119, w112, w113, w114, w104, w95]⟩ q1 q2 q3 q4 q5
          · rcases two (c 135) with w135 | w135
            · exact k3 c p hlo hhi ⟨[(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 0), (95, 1), (135, 0)], by decide, by simp [w118, w119, w112, w113, w114, w104, w95, w135]⟩ q1 q2 q3 q4 q5
            · rcases two (c 105) with w105 | w105
              · exact k3 c p hlo hhi ⟨[(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 0), (95, 1), (135, 1), (105, 0)], by decide, by simp [w118, w119, w112, w113, w114, w104, w95, w135, w105]⟩ q1 q2 q3 q4 q5
              · exact k4 c p hlo hhi ⟨[(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 0), (95, 1), (135, 1), (105, 1)], by decide, by simp [w118, w119, w112, w113, w114, w104, w95, w135, w105]⟩ q1 q2 q3 q4 q5
        · rcases two (c 128) with w128 | w128
          · rcases two (c 107) with w107 | w107
            · exact k4 c p hlo hhi ⟨[(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 0), (107, 0)], by decide, by simp [w118, w119, w112, w113, w114, w104, w128, w107]⟩ q1 q2 q3 q4 q5
            · exact k4 c p hlo hhi ⟨[(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 0), (107, 1)], by decide, by simp [w118, w119, w112, w113, w114, w104, w128, w107]⟩ q1 q2 q3 q4 q5
          · rcases two (c 110) with w110 | w110
            · exact k3 c p hlo hhi ⟨[(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 1), (110, 0)], by decide, by simp [w118, w119, w112, w113, w114, w104, w128, w110]⟩ q1 q2 q3 q4 q5
            · rcases two (c 107) with w107 | w107
              · exact k3 c p hlo hhi ⟨[(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 1), (110, 1), (107, 0)], by decide, by simp [w118, w119, w112, w113, w114, w104, w128, w110, w107]⟩ q1 q2 q3 q4 q5
              · rcases two (c 131) with w131 | w131
                · exact k4 c p hlo hhi ⟨[(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 1), (110, 1), (107, 1), (131, 0)], by decide, by simp [w118, w119, w112, w113, w114, w104, w128, w110, w107, w131]⟩ q1 q2 q3 q4 q5
                · rcases two (c 134) with w134 | w134
                  · exact k3 c p hlo hhi ⟨[(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 1), (110, 1), (107, 1), (131, 1), (134, 0)], by decide, by simp [w118, w119, w112, w113, w114, w104, w128, w110, w107, w131, w134]⟩ q1 q2 q3 q4 q5
                  · rcases two (c 101) with w101 | w101
                    · exact k4 c p hlo hhi ⟨[(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 1), (110, 1), (107, 1), (131, 1), (134, 1), (101, 0)], by decide, by simp [w118, w119, w112, w113, w114, w104, w128, w110, w107, w131, w134, w101]⟩ q1 q2 q3 q4 q5
                    · exact k4 c p hlo hhi ⟨[(118, 0), (119, 1), (112, 1), (113, 1), (114, 1), (104, 1), (128, 1), (110, 1), (107, 1), (131, 1), (134, 1), (101, 1)], by decide, by simp [w118, w119, w112, w113, w114, w104, w128, w110, w107, w131, w134, w101]⟩ q1 q2 q3 q4 q5

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1
