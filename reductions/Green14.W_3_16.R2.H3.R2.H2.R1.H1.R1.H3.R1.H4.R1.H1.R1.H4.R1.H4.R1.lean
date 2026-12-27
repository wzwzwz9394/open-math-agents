import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1
import Mathlib

/-! Balanced 3-way split of `OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1.H4` into refined cubes for compacted `rejectFast` verification. -/

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1

/-- Sub-case H1: the board extends one of the listed refined cubes. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 111 = false → c 126 = false → c 127 = false →
    (∃ F ∈ ([
      [(120,true),(122,false),(128,true),(118,false),(106,true),(142,true)],
      [(120,true),(122,false),(128,true),(118,false),(106,false),(109,true),(154,false),(142,false),(148,true)],
      [(120,true),(122,false),(128,true),(118,false),(106,false),(109,true),(154,false),(142,false),(148,false)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,true),(133,true),(166,false),(96,false),(86,false),(76,false),(66,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Sub-case H2: the board extends one of the listed refined cubes. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 111 = false → c 126 = false → c 127 = false →
    (∃ F ∈ ([
      [(120,true),(122,false),(128,true),(118,false),(106,true),(142,false),(154,false)],
      [(120,true),(122,false),(128,true),(118,false),(106,false),(109,true),(154,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,true),(133,true),(166,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,true),(133,true),(166,false),(96,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,true),(133,true),(166,false),(96,false),(86,false),(76,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Sub-case H3: the board extends one of the listed refined cubes. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 111 = false → c 126 = false → c 127 = false →
    (∃ F ∈ ([
      [(120,true),(122,false),(128,true),(118,false),(106,true),(142,false),(154,true)],
      [(120,true),(122,false),(128,true),(118,false),(106,false),(109,true),(154,false),(142,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,true),(109,false),(121,false),(133,false),(103,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,true),(133,true),(166,false),(96,false),(86,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,true),(133,true),(166,false),(96,false),(86,false),(76,false),(66,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1.H4 := by
  intro h1 h2 h3 c hr hb h110 h111 h126 h127 hF
  rcases hF with ⟨F, hFmem, hq⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl
  ·
    cases e142_0 : c 142 with
    | true =>
      refine h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,true),(118,false),(106,true),(142,true)], by simp, ?_⟩
      intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hq (120, true) (by simp)
      · exact hq (122, false) (by simp)
      · exact hq (128, true) (by simp)
      · exact hq (118, false) (by simp)
      · exact hq (106, true) (by simp)
      · exact e142_0
    | false =>
      cases e154_1 : c 154 with
      | true =>
        refine h3 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,true),(118,false),(106,true),(142,false),(154,true)], by simp, ?_⟩
        intro q hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hq (120, true) (by simp)
        · exact hq (122, false) (by simp)
        · exact hq (128, true) (by simp)
        · exact hq (118, false) (by simp)
        · exact hq (106, true) (by simp)
        · exact e142_0
        · exact e154_1
      | false =>
        refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,true),(118,false),(106,true),(142,false),(154,false)], by simp, ?_⟩
        intro q hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hq (120, true) (by simp)
        · exact hq (122, false) (by simp)
        · exact hq (128, true) (by simp)
        · exact hq (118, false) (by simp)
        · exact hq (106, true) (by simp)
        · exact e142_0
        · exact e154_1
  ·
    cases e154_0 : c 154 with
    | true =>
      refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,true),(118,false),(106,false),(109,true),(154,true)], by simp, ?_⟩
      intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hq (120, true) (by simp)
      · exact hq (122, false) (by simp)
      · exact hq (128, true) (by simp)
      · exact hq (118, false) (by simp)
      · exact hq (106, false) (by simp)
      · exact hq (109, true) (by simp)
      · exact e154_0
    | false =>
      cases e142_1 : c 142 with
      | true =>
        refine h3 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,true),(118,false),(106,false),(109,true),(154,false),(142,true)], by simp, ?_⟩
        intro q hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hq (120, true) (by simp)
        · exact hq (122, false) (by simp)
        · exact hq (128, true) (by simp)
        · exact hq (118, false) (by simp)
        · exact hq (106, false) (by simp)
        · exact hq (109, true) (by simp)
        · exact e154_0
        · exact e142_1
      | false =>
        cases e148_2 : c 148 with
        | true =>
          refine h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,true),(118,false),(106,false),(109,true),(154,false),(142,false),(148,true)], by simp, ?_⟩
          intro q hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hq (120, true) (by simp)
          · exact hq (122, false) (by simp)
          · exact hq (128, true) (by simp)
          · exact hq (118, false) (by simp)
          · exact hq (106, false) (by simp)
          · exact hq (109, true) (by simp)
          · exact e154_0
          · exact e142_1
          · exact e148_2
        | false =>
          refine h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,true),(118,false),(106,false),(109,true),(154,false),(142,false),(148,false)], by simp, ?_⟩
          intro q hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hq (120, true) (by simp)
          · exact hq (122, false) (by simp)
          · exact hq (128, true) (by simp)
          · exact hq (118, false) (by simp)
          · exact hq (106, false) (by simp)
          · exact hq (109, true) (by simp)
          · exact e154_0
          · exact e142_1
          · exact e148_2
  ·
    exact h3 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,true),(109,false),(121,false),(133,false),(103,true)], by simp, hq⟩
  ·
    cases e166_0 : c 166 with
    | true =>
      refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,true),(133,true),(166,true)], by simp, ?_⟩
      intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · exact e166_0
    | false =>
      cases e96_1 : c 96 with
      | true =>
        refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,true),(133,true),(166,false),(96,true)], by simp, ?_⟩
        intro q hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
        · exact e166_0
        · exact e96_1
      | false =>
        cases e86_2 : c 86 with
        | true =>
          refine h3 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,true),(133,true),(166,false),(96,false),(86,true)], by simp, ?_⟩
          intro q hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
          · exact e166_0
          · exact e96_1
          · exact e86_2
        | false =>
          cases e76_3 : c 76 with
          | true =>
            refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,true),(133,true),(166,false),(96,false),(86,false),(76,true)], by simp, ?_⟩
            intro q hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
            · exact e166_0
            · exact e96_1
            · exact e86_2
            · exact e76_3
          | false =>
            cases e66_4 : c 66 with
            | true =>
              refine h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,true),(133,true),(166,false),(96,false),(86,false),(76,false),(66,true)], by simp, ?_⟩
              intro q hm
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
              · exact e166_0
              · exact e96_1
              · exact e86_2
              · exact e76_3
              · exact e66_4
            | false =>
              refine h3 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,true),(133,true),(166,false),(96,false),(86,false),(76,false),(66,false)], by simp, ?_⟩
              intro q hm
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
              · exact e166_0
              · exact e96_1
              · exact e86_2
              · exact e76_3
              · exact e66_4

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1
