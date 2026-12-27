import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1
import Mathlib

/-! Balanced split of `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H4` into 2 CI-safe subsets for p = 113. -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1

/-- Subset 1 of partial colourings for p = 113. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 113 ≤ p → p ≤ 113 →
    (∃ F ∈ ([
      [(119, 1), (117, 1), (111, 1), (129, 0), (133, 1), (127, 1), (103, 1), (91, 1), (139, 1), (115, 1), (109, 1), (112, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Subset 2 of partial colourings for p = 113. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 113 ≤ p → p ≤ 113 →
    (∃ F ∈ ([
      [(119, 1), (117, 1), (111, 1), (129, 0), (133, 1), (127, 1), (103, 1), (91, 1), (139, 1), (115, 1), (109, 1), (112, 1), (130, 0)],
      [(119, 1), (117, 1), (111, 1), (129, 0), (133, 1), (127, 1), (103, 1), (91, 1), (139, 1), (115, 1), (109, 1), (112, 1), (130, 1), (106, 0)],
      [(119, 1), (117, 1), (111, 1), (129, 0), (133, 1), (127, 1), (103, 1), (91, 1), (139, 1), (115, 1), (109, 1), (112, 1), (130, 1), (106, 1), (136, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1.H4 := by
  intro h1 h2 c p hlo hhi hc hp hq hsym hr hb
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact h1 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 1), (129, 0), (133, 1), (127, 1), (103, 1), (91, 1), (139, 1), (115, 1), (109, 1), (112, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h2 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 1), (129, 0), (133, 1), (127, 1), (103, 1), (91, 1), (139, 1), (115, 1), (109, 1), (112, 1), (130, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h2 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 1), (129, 0), (133, 1), (127, 1), (103, 1), (91, 1), (139, 1), (115, 1), (109, 1), (112, 1), (130, 1), (106, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h2 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 1), (129, 0), (133, 1), (127, 1), (103, 1), (91, 1), (139, 1), (115, 1), (109, 1), (112, 1), (130, 1), (106, 1), (136, 0)], by decide, hmem⟩ hp hq hsym hr hb

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1
