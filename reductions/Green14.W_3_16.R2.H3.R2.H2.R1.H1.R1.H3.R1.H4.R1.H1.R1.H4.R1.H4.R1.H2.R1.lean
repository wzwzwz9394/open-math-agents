import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1
import Mathlib

/-! Balanced 2-way split of `OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1.H2` into refined cubes for compacted `rejectFast` verification. -/

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1

/-- Sub-case H1: the board extends one of the listed refined cubes. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 111 = false → c 126 = false → c 127 = false →
    (∃ F ∈ ([
      [(120,true),(122,false),(128,true),(118,false),(106,true),(142,false),(154,false),(138,false),(158,false),(162,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,true),(133,true),(166,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,true),(133,true),(166,false),(96,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,true),(133,true),(166,false),(96,false),(86,false),(76,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Sub-case H2: the board extends one of the listed refined cubes. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 111 = false → c 126 = false → c 127 = false →
    (∃ F ∈ ([
      [(120,true),(122,false),(128,true),(118,false),(106,true),(142,false),(154,false),(138,true)],
      [(120,true),(122,false),(128,true),(118,false),(106,true),(142,false),(154,false),(138,false),(158,true)],
      [(120,true),(122,false),(128,true),(118,false),(106,true),(142,false),(154,false),(138,false),(158,false),(162,false),(174,true)],
      [(120,true),(122,false),(128,true),(118,false),(106,true),(142,false),(154,false),(138,false),(158,false),(162,false),(174,false)],
      [(120,true),(122,false),(128,true),(118,false),(106,false),(109,true),(154,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro h1 h2 c hr hb h110 h111 h126 h127 hF
  rcases hF with ⟨F, hFmem, hq⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl | rfl
  ·
    cases e138_0 : c 138 with
    | true =>
      refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,true),(118,false),(106,true),(142,false),(154,false),(138,true)], by simp, ?_⟩
      intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hq (120, true) (by simp)
      · exact hq (122, false) (by simp)
      · exact hq (128, true) (by simp)
      · exact hq (118, false) (by simp)
      · exact hq (106, true) (by simp)
      · exact hq (142, false) (by simp)
      · exact hq (154, false) (by simp)
      · exact e138_0
    | false =>
      cases e158_1 : c 158 with
      | true =>
        refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,true),(118,false),(106,true),(142,false),(154,false),(138,false),(158,true)], by simp, ?_⟩
        intro q hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hq (120, true) (by simp)
        · exact hq (122, false) (by simp)
        · exact hq (128, true) (by simp)
        · exact hq (118, false) (by simp)
        · exact hq (106, true) (by simp)
        · exact hq (142, false) (by simp)
        · exact hq (154, false) (by simp)
        · exact e138_0
        · exact e158_1
      | false =>
        cases e162_2 : c 162 with
        | true =>
          refine h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,true),(118,false),(106,true),(142,false),(154,false),(138,false),(158,false),(162,true)], by simp, ?_⟩
          intro q hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hq (120, true) (by simp)
          · exact hq (122, false) (by simp)
          · exact hq (128, true) (by simp)
          · exact hq (118, false) (by simp)
          · exact hq (106, true) (by simp)
          · exact hq (142, false) (by simp)
          · exact hq (154, false) (by simp)
          · exact e138_0
          · exact e158_1
          · exact e162_2
        | false =>
          cases e174_3 : c 174 with
          | true =>
            refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,true),(118,false),(106,true),(142,false),(154,false),(138,false),(158,false),(162,false),(174,true)], by simp, ?_⟩
            intro q hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hq (120, true) (by simp)
            · exact hq (122, false) (by simp)
            · exact hq (128, true) (by simp)
            · exact hq (118, false) (by simp)
            · exact hq (106, true) (by simp)
            · exact hq (142, false) (by simp)
            · exact hq (154, false) (by simp)
            · exact e138_0
            · exact e158_1
            · exact e162_2
            · exact e174_3
          | false =>
            refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,true),(118,false),(106,true),(142,false),(154,false),(138,false),(158,false),(162,false),(174,false)], by simp, ?_⟩
            intro q hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hq (120, true) (by simp)
            · exact hq (122, false) (by simp)
            · exact hq (128, true) (by simp)
            · exact hq (118, false) (by simp)
            · exact hq (106, true) (by simp)
            · exact hq (142, false) (by simp)
            · exact hq (154, false) (by simp)
            · exact e138_0
            · exact e158_1
            · exact e162_2
            · exact e174_3
  ·
    exact h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,true),(118,false),(106,false),(109,true),(154,true)], by simp, hq⟩
  ·
    exact h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,true),(133,true),(166,true)], by simp, hq⟩
  ·
    exact h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,true),(133,true),(166,false),(96,true)], by simp, hq⟩
  ·
    exact h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,true),(133,true),(166,false),(96,false),(86,false),(76,true)], by simp, hq⟩

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1
