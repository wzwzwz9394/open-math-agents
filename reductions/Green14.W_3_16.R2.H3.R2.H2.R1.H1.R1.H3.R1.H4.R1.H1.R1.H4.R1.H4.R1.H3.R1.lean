import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1
import Mathlib

/-! Balanced 2-way split of `OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1.H3` into refined cubes for compacted `rejectFast` verification. -/

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1

/-- Sub-case H1: the board extends one of the listed refined cubes. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 111 = false → c 126 = false → c 127 = false →
    (∃ F ∈ ([
      [(120,true),(122,false),(128,true),(118,false),(106,false),(109,true),(154,false),(142,true),(138,true)],
      [(120,true),(122,false),(128,true),(118,false),(106,false),(109,true),(154,false),(142,true),(138,false),(82,false)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,true),(109,false),(121,false),(133,false),(103,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,true),(133,true),(166,false),(96,false),(86,false),(76,false),(66,false),(56,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Sub-case H2: the board extends one of the listed refined cubes. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 111 = false → c 126 = false → c 127 = false →
    (∃ F ∈ ([
      [(120,true),(122,false),(128,true),(118,false),(106,true),(142,false),(154,true)],
      [(120,true),(122,false),(128,true),(118,false),(106,false),(109,true),(154,false),(142,true),(138,false),(82,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,true),(133,true),(166,false),(96,false),(86,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,true),(133,true),(166,false),(96,false),(86,false),(76,false),(66,false),(56,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1.H3 := by
  intro h1 h2 c hr hb h110 h111 h126 h127 hF
  rcases hF with ⟨F, hFmem, hq⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl | rfl
  ·
    exact h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,true),(118,false),(106,true),(142,false),(154,true)], by simp, hq⟩
  ·
    cases e138_0 : c 138 with
    | true =>
      refine h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,true),(118,false),(106,false),(109,true),(154,false),(142,true),(138,true)], by simp, ?_⟩
      intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hq (120, true) (by simp)
      · exact hq (122, false) (by simp)
      · exact hq (128, true) (by simp)
      · exact hq (118, false) (by simp)
      · exact hq (106, false) (by simp)
      · exact hq (109, true) (by simp)
      · exact hq (154, false) (by simp)
      · exact hq (142, true) (by simp)
      · exact e138_0
    | false =>
      cases e82_1 : c 82 with
      | true =>
        refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,true),(118,false),(106,false),(109,true),(154,false),(142,true),(138,false),(82,true)], by simp, ?_⟩
        intro q hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hq (120, true) (by simp)
        · exact hq (122, false) (by simp)
        · exact hq (128, true) (by simp)
        · exact hq (118, false) (by simp)
        · exact hq (106, false) (by simp)
        · exact hq (109, true) (by simp)
        · exact hq (154, false) (by simp)
        · exact hq (142, true) (by simp)
        · exact e138_0
        · exact e82_1
      | false =>
        refine h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,true),(118,false),(106,false),(109,true),(154,false),(142,true),(138,false),(82,false)], by simp, ?_⟩
        intro q hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hq (120, true) (by simp)
        · exact hq (122, false) (by simp)
        · exact hq (128, true) (by simp)
        · exact hq (118, false) (by simp)
        · exact hq (106, false) (by simp)
        · exact hq (109, true) (by simp)
        · exact hq (154, false) (by simp)
        · exact hq (142, true) (by simp)
        · exact e138_0
        · exact e82_1
  ·
    exact h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,true),(109,false),(121,false),(133,false),(103,true)], by simp, hq⟩
  ·
    exact h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,true),(133,true),(166,false),(96,false),(86,true)], by simp, hq⟩
  ·
    cases e56_0 : c 56 with
    | true =>
      refine h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,true),(133,true),(166,false),(96,false),(86,false),(76,false),(66,false),(56,true)], by simp, ?_⟩
      intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hq (120, true) (by simp)
      · exact hq (122, false) (by simp)
      · exact hq (128, false) (by simp)
      · exact hq (108, false) (by simp)
      · exact hq (106, false) (by simp)
      · exact hq (136, false) (by simp)
      · exact hq (116, false) (by simp)
      · exact hq (94, false) (by simp)
      · exact hq (142, false) (by simp)
      · exact hq (148, true) (by simp)
      · exact hq (133, true) (by simp)
      · exact hq (166, false) (by simp)
      · exact hq (96, false) (by simp)
      · exact hq (86, false) (by simp)
      · exact hq (76, false) (by simp)
      · exact hq (66, false) (by simp)
      · exact e56_0
    | false =>
      refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,true),(133,true),(166,false),(96,false),(86,false),(76,false),(66,false),(56,false)], by simp, ?_⟩
      intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hq (120, true) (by simp)
      · exact hq (122, false) (by simp)
      · exact hq (128, false) (by simp)
      · exact hq (108, false) (by simp)
      · exact hq (106, false) (by simp)
      · exact hq (136, false) (by simp)
      · exact hq (116, false) (by simp)
      · exact hq (94, false) (by simp)
      · exact hq (142, false) (by simp)
      · exact hq (148, true) (by simp)
      · exact hq (133, true) (by simp)
      · exact hq (166, false) (by simp)
      · exact hq (96, false) (by simp)
      · exact hq (86, false) (by simp)
      · exact hq (76, false) (by simp)
      · exact hq (66, false) (by simp)
      · exact e56_0

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1
