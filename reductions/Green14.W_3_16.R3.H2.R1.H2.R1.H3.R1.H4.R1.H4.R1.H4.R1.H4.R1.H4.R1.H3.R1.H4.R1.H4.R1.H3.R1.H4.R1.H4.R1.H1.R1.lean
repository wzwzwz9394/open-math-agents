import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1
import Mathlib

/-! Decision-tree cube split of `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H1` into 3 balanced leaves (p = 116). -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1

/-- Leaf 1 of decision-tree split for p = 116. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 116 ≤ p → p ≤ 116 →
    (∃ F ∈ ([
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 0), (125, 0), (127, 0), (97, 0)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 0), (125, 0), (127, 0), (97, 1)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 0), (125, 0), (127, 1), (133, 1), (130, 1), (109, 1), (106, 1), (139, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf 2 of decision-tree split for p = 116. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 116 ≤ p → p ≤ 116 →
    (∃ F ∈ ([
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 0), (125, 0), (127, 1), (133, 1), (130, 0)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 0), (125, 0), (127, 1), (133, 1), (130, 1), (109, 1), (106, 1), (139, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf 3 of decision-tree split for p = 116. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 116 ≤ p → p ≤ 116 →
    (∃ F ∈ ([
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 0), (125, 0), (127, 1), (133, 0)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 0), (125, 0), (127, 1), (133, 1), (130, 1), (109, 0)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 0), (125, 0), (127, 1), (133, 1), (130, 1), (109, 1), (106, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1.H1 := by
  intro h1 h2 h3 c p hlo hhi hc hp hq hsym hr hb
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  have hb0 : c 117 = 1 := hmem (117, 1) (by decide)
  have hb1 : c 118 = 1 := hmem (118, 1) (by decide)
  have hb2 : c 119 = 1 := hmem (119, 1) (by decide)
  have hb3 : c 115 = 1 := hmem (115, 1) (by decide)
  have hb4 : c 124 = 1 := hmem (124, 1) (by decide)
  have hb5 : c 114 = 0 := hmem (114, 0) (by decide)
  have hb6 : c 125 = 0 := hmem (125, 0) (by decide)
  rcases two (c 127) with hw127_0 | hw127_0
  ·
    rcases two (c 97) with hw97_1 | hw97_1
    ·
      exact h1 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 0), (125, 0), (127, 0), (97, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hw127_0, hw97_1]⟩ hp hq hsym hr hb
    ·
      exact h1 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 0), (125, 0), (127, 0), (97, 1)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hw127_0, hw97_1]⟩ hp hq hsym hr hb
  ·
    rcases two (c 133) with hw133_1 | hw133_1
    ·
      exact h3 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 0), (125, 0), (127, 1), (133, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hw127_0, hw133_1]⟩ hp hq hsym hr hb
    ·
      rcases two (c 130) with hw130_2 | hw130_2
      ·
        exact h2 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 0), (125, 0), (127, 1), (133, 1), (130, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hw127_0, hw133_1, hw130_2]⟩ hp hq hsym hr hb
      ·
        rcases two (c 109) with hw109_3 | hw109_3
        ·
          exact h3 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 0), (125, 0), (127, 1), (133, 1), (130, 1), (109, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hw127_0, hw133_1, hw130_2, hw109_3]⟩ hp hq hsym hr hb
        ·
          rcases two (c 106) with hw106_4 | hw106_4
          ·
            exact h3 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 0), (125, 0), (127, 1), (133, 1), (130, 1), (109, 1), (106, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hw127_0, hw133_1, hw130_2, hw109_3, hw106_4]⟩ hp hq hsym hr hb
          ·
            rcases two (c 139) with hw139_5 | hw139_5
            ·
              exact h2 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 0), (125, 0), (127, 1), (133, 1), (130, 1), (109, 1), (106, 1), (139, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hw127_0, hw133_1, hw130_2, hw109_3, hw106_4, hw139_5]⟩ hp hq hsym hr hb
            ·
              exact h1 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 0), (125, 0), (127, 1), (133, 1), (130, 1), (109, 1), (106, 1), (139, 1)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hw127_0, hw133_1, hw130_2, hw109_3, hw106_4, hw139_5]⟩ hp hq hsym hr hb

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1
