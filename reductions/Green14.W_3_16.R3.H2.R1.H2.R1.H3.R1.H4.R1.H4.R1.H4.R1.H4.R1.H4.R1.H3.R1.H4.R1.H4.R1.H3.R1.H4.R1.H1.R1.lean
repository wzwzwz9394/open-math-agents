import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1
import Mathlib

/-! Decision-tree cube split of `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H1` into 3 balanced leaves (p = 116). -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1

/-- Leaf 1 of decision-tree split for p = 116. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 116 ≤ p → p ≤ 116 →
    (∃ F ∈ ([
      [(117, 1), (118, 1), (119, 1), (115, 0), (124, 0), (138, 0), (102, 1), (90, 0)],
      [(117, 1), (118, 1), (119, 1), (115, 0), (124, 0), (138, 0), (102, 1), (90, 1)],
      [(117, 1), (118, 1), (119, 1), (115, 0), (124, 0), (138, 1), (135, 1), (141, 1), (126, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf 2 of decision-tree split for p = 116. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 116 ≤ p → p ≤ 116 →
    (∃ F ∈ ([
      [(117, 1), (118, 1), (119, 1), (115, 0), (124, 0), (138, 0), (102, 0)],
      [(117, 1), (118, 1), (119, 1), (115, 0), (124, 0), (138, 1), (135, 0), (98, 0)],
      [(117, 1), (118, 1), (119, 1), (115, 0), (124, 0), (138, 1), (135, 0), (98, 1)],
      [(117, 1), (118, 1), (119, 1), (115, 0), (124, 0), (138, 1), (135, 1), (141, 0), (93, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf 3 of decision-tree split for p = 116. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 116 ≤ p → p ≤ 116 →
    (∃ F ∈ ([
      [(117, 1), (118, 1), (119, 1), (115, 0), (124, 0), (138, 1), (135, 1), (141, 0), (93, 1)],
      [(117, 1), (118, 1), (119, 1), (115, 0), (124, 0), (138, 1), (135, 1), (141, 1), (126, 1), (129, 0)],
      [(117, 1), (118, 1), (119, 1), (115, 0), (124, 0), (138, 1), (135, 1), (141, 1), (126, 1), (129, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1.H1 := by
  intro h1 h2 h3 c p hlo hhi hc hp hq hsym hr hb
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  have hb0 : c 117 = 1 := hmem (117, 1) (by decide)
  have hb1 : c 118 = 1 := hmem (118, 1) (by decide)
  have hb2 : c 119 = 1 := hmem (119, 1) (by decide)
  have hb3 : c 115 = 0 := hmem (115, 0) (by decide)
  have hb4 : c 124 = 0 := hmem (124, 0) (by decide)
  rcases two (c 138) with hw138_0 | hw138_0
  ·
    rcases two (c 102) with hw102_1 | hw102_1
    ·
      exact h2 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 0), (124, 0), (138, 0), (102, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hw138_0, hw102_1]⟩ hp hq hsym hr hb
    ·
      rcases two (c 90) with hw90_2 | hw90_2
      ·
        exact h1 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 0), (124, 0), (138, 0), (102, 1), (90, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hw138_0, hw102_1, hw90_2]⟩ hp hq hsym hr hb
      ·
        exact h1 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 0), (124, 0), (138, 0), (102, 1), (90, 1)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hw138_0, hw102_1, hw90_2]⟩ hp hq hsym hr hb
  ·
    rcases two (c 135) with hw135_1 | hw135_1
    ·
      rcases two (c 98) with hw98_2 | hw98_2
      ·
        exact h2 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 0), (124, 0), (138, 1), (135, 0), (98, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hw138_0, hw135_1, hw98_2]⟩ hp hq hsym hr hb
      ·
        exact h2 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 0), (124, 0), (138, 1), (135, 0), (98, 1)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hw138_0, hw135_1, hw98_2]⟩ hp hq hsym hr hb
    ·
      rcases two (c 141) with hw141_2 | hw141_2
      ·
        rcases two (c 93) with hw93_3 | hw93_3
        ·
          exact h2 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 0), (124, 0), (138, 1), (135, 1), (141, 0), (93, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hw138_0, hw135_1, hw141_2, hw93_3]⟩ hp hq hsym hr hb
        ·
          exact h3 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 0), (124, 0), (138, 1), (135, 1), (141, 0), (93, 1)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hw138_0, hw135_1, hw141_2, hw93_3]⟩ hp hq hsym hr hb
      ·
        rcases two (c 126) with hw126_3 | hw126_3
        ·
          exact h1 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 0), (124, 0), (138, 1), (135, 1), (141, 1), (126, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hw138_0, hw135_1, hw141_2, hw126_3]⟩ hp hq hsym hr hb
        ·
          rcases two (c 129) with hw129_4 | hw129_4
          ·
            exact h3 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 0), (124, 0), (138, 1), (135, 1), (141, 1), (126, 1), (129, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hw138_0, hw135_1, hw141_2, hw126_3, hw129_4]⟩ hp hq hsym hr hb
          ·
            exact h3 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 0), (124, 0), (138, 1), (135, 1), (141, 1), (126, 1), (129, 1)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hw138_0, hw135_1, hw141_2, hw126_3, hw129_4]⟩ hp hq hsym hr hb

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1
