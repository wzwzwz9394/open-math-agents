import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1
import Mathlib

/-! Split of p = 115 into the 4 center inner-symmetry patterns surviving red 3-APs. -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1

/-- Slice p = 115, (c 116, c 117, c 118, c 119) = (0, 1, 1, 1). -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([[(116, 0), (117, 1), (118, 1), (119, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Slice p = 115, (c 116, c 117, c 118, c 119) = (1, 0, 1, 1). -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([[(116, 1), (117, 0), (118, 1), (119, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Slice p = 115, (c 116, c 117, c 118, c 119) = (1, 1, 1, 0). -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([[(116, 1), (117, 1), (118, 1), (119, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Slice p = 115, (c 116, c 117, c 118, c 119) = (1, 1, 1, 1). -/
def H4 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([[(116, 1), (117, 1), (118, 1), (119, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4 c p hlo hhi hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  have h118 : c 118 = 1 := by
    rcases two (c 118) with h0 | h1'
    · obtain ⟨i, hi, hc1⟩ := hr 115 3 (by omega) (by omega) (by omega)
      have h121 : c 121 = 0 := by
        have hs := hsym 118 (by omega) (by omega)
        norm_num at hs
        rw [hs, h0]
      interval_cases i
      · simp [hp] at hc1
      · simp [h0] at hc1
      · simp [h121] at hc1
    · exact h1'
  have hmem_mk (v6 v7 v8 v9 : Fin 2) (e6 : c 116 = v6) (e7 : c 117 = v7) (e8 : c 118 = v8) (e9 : c 119 = v9) :
      ∃ F ∈ ([[(116, v6), (117, v7), (118, v8), (119, v9)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2 := by
    refine ⟨[(116, v6), (117, v7), (118, v8), (119, v9)], by simp, ?_⟩
    intro q hq'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl | rfl | rfl
    · exact e6
    · exact e7
    · exact e8
    · exact e9
  rcases two (c 116) with h6 | h6
  · rcases two (c 117) with h7 | h7
    · obtain ⟨i, hi, hc1⟩ := hr 115 1 (by omega) (by omega) (by omega)
      interval_cases i
      · simp [hp] at hc1
      · simp [h6] at hc1
      · simp [h7] at hc1
    · rcases two (c 119) with h9 | h9
      · obtain ⟨i, hi, hc1⟩ := hr 115 4 (by omega) (by omega) (by omega)
        have h123 : c 123 = 0 := by
          have hs := hsym 116 (by omega) (by omega)
          norm_num at hs
          rw [hs, h6]
        interval_cases i
        · simp [hp] at hc1
        · simp [h9] at hc1
        · simp [h123] at hc1
      · exact h1 c 115 hlo hhi (hmem_mk 0 1 1 1 h6 h7 h118 h9) hp hq hsym hr hb
  · rcases two (c 117) with h7 | h7
    · rcases two (c 119) with h9 | h9
      · obtain ⟨i, hi, hc1⟩ := hr 115 2 (by omega) (by omega) (by omega)
        interval_cases i
        · simp [hp] at hc1
        · simp [h7] at hc1
        · simp [h9] at hc1
      · exact h2 c 115 hlo hhi (hmem_mk 1 0 1 1 h6 h7 h118 h9) hp hq hsym hr hb
    · rcases two (c 119) with h9 | h9
      · exact h3 c 115 hlo hhi (hmem_mk 1 1 1 0 h6 h7 h118 h9) hp hq hsym hr hb
      · exact h4 c 115 hlo hhi (hmem_mk 1 1 1 1 h6 h7 h118 h9) hp hq hsym hr hb

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1
