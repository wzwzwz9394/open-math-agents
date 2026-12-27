import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1
import Mathlib

/- Balanced 4-way cube split for inner-symmetry case p = 108 (`OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1.H1`). -/

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1

/-- Sub-case H1: board extends one of the listed refined cubes for p = 108. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ z : ℕ, 108 < z → z ≤ 118 → c (237 - z) = c z) →
    c 108 = true → c 129 = false → c 110 = false → c 127 = false →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∃ F ∈ ([
      [(115,true)],
      [(115,false),(117,false),(118,false),(116,true),(114,false),(109,true)],
      [(115,false),(117,false),(118,false),(116,false),(114,false),(113,true)],
      [(115,false),(117,false),(118,false),(116,false),(114,false),(113,false),(111,false),(112,true),(109,false),(134,true)],
      [(115,false),(117,false),(118,false),(116,false),(114,false),(113,false),(111,false),(112,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Sub-case H2: board extends one of the listed refined cubes for p = 108. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ z : ℕ, 108 < z → z ≤ 118 → c (237 - z) = c z) →
    c 108 = true → c 129 = false → c 110 = false → c 127 = false →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∃ F ∈ ([
      [(115,false),(117,false),(118,false),(116,true),(114,false),(109,false),(135,true)],
      [(115,false),(117,false),(118,false),(116,false),(114,true)],
      [(115,false),(117,false),(118,false),(116,false),(114,false),(113,false),(111,false),(112,true),(109,false),(134,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Sub-case H3: board extends one of the listed refined cubes for p = 108. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ z : ℕ, 108 < z → z ≤ 118 → c (237 - z) = c z) →
    c 108 = true → c 129 = false → c 110 = false → c 127 = false →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∃ F ∈ ([
      [(115,false),(117,true)],
      [(115,false),(117,false),(118,true),(116,false),(112,false),(114,false),(111,false),(133,true)],
      [(115,false),(117,false),(118,true),(116,false),(112,false),(114,false),(111,false),(133,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Sub-case H4: board extends one of the listed refined cubes for p = 108. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ z : ℕ, 108 < z → z ≤ 118 → c (237 - z) = c z) →
    c 108 = true → c 129 = false → c 110 = false → c 127 = false →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∃ F ∈ ([
      [(115,false),(117,false),(118,true),(116,true)],
      [(115,false),(117,false),(118,true),(116,false),(112,true)],
      [(115,false),(117,false),(118,true),(116,false),(112,false),(114,true)],
      [(115,false),(117,false),(118,true),(116,false),(112,false),(114,false),(111,true)],
      [(115,false),(117,false),(118,false),(116,true),(114,true)],
      [(115,false),(117,false),(118,false),(116,true),(114,false),(109,false),(135,false)],
      [(115,false),(117,false),(118,false),(116,false),(114,false),(113,false),(111,true)],
      [(115,false),(117,false),(118,false),(116,false),(114,false),(113,false),(111,false),(112,true),(109,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4 c p hlo hhi hp1 hp2 hsym h110 h127 hr hb
  have hpeq : p = 108 := by omega
  subst hpeq
  cases e115_0 : c 115 with
  | true =>
    refine h1 c hsym hp1 hp2 h110 h127 hr hb ⟨[(115,true)], by simp, ?_⟩
    intro q hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst hm
    exact e115_0
  | false =>
    cases e117_1 : c 117 with
    | true =>
      refine h3 c hsym hp1 hp2 h110 h127 hr hb ⟨[(115,false),(117,true)], by simp, ?_⟩
      intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact e115_0
      · exact e117_1
    | false =>
      cases e118_2 : c 118 with
      | true =>
        cases e116_3 : c 116 with
        | true =>
          refine h4 c hsym hp1 hp2 h110 h127 hr hb ⟨[(115,false),(117,false),(118,true),(116,true)], by simp, ?_⟩
          intro q hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl
          · exact e115_0
          · exact e117_1
          · exact e118_2
          · exact e116_3
        | false =>
          cases e112_4 : c 112 with
          | true =>
            refine h4 c hsym hp1 hp2 h110 h127 hr hb ⟨[(115,false),(117,false),(118,true),(116,false),(112,true)], by simp, ?_⟩
            intro q hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl
            · exact e115_0
            · exact e117_1
            · exact e118_2
            · exact e116_3
            · exact e112_4
          | false =>
            cases e114_5 : c 114 with
            | true =>
              refine h4 c hsym hp1 hp2 h110 h127 hr hb ⟨[(115,false),(117,false),(118,true),(116,false),(112,false),(114,true)], by simp, ?_⟩
              intro q hm
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
              · exact e115_0
              · exact e117_1
              · exact e118_2
              · exact e116_3
              · exact e112_4
              · exact e114_5
            | false =>
              cases e111_6 : c 111 with
              | true =>
                refine h4 c hsym hp1 hp2 h110 h127 hr hb ⟨[(115,false),(117,false),(118,true),(116,false),(112,false),(114,false),(111,true)], by simp, ?_⟩
                intro q hm
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact e115_0
                · exact e117_1
                · exact e118_2
                · exact e116_3
                · exact e112_4
                · exact e114_5
                · exact e111_6
              | false =>
                cases e133_7 : c 133 with
                | true =>
                  refine h3 c hsym hp1 hp2 h110 h127 hr hb ⟨[(115,false),(117,false),(118,true),(116,false),(112,false),(114,false),(111,false),(133,true)], by simp, ?_⟩
                  intro q hm
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact e115_0
                  · exact e117_1
                  · exact e118_2
                  · exact e116_3
                  · exact e112_4
                  · exact e114_5
                  · exact e111_6
                  · exact e133_7
                | false =>
                  refine h3 c hsym hp1 hp2 h110 h127 hr hb ⟨[(115,false),(117,false),(118,true),(116,false),(112,false),(114,false),(111,false),(133,false)], by simp, ?_⟩
                  intro q hm
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact e115_0
                  · exact e117_1
                  · exact e118_2
                  · exact e116_3
                  · exact e112_4
                  · exact e114_5
                  · exact e111_6
                  · exact e133_7
      | false =>
        cases e116_3 : c 116 with
        | true =>
          cases e114_4 : c 114 with
          | true =>
            refine h4 c hsym hp1 hp2 h110 h127 hr hb ⟨[(115,false),(117,false),(118,false),(116,true),(114,true)], by simp, ?_⟩
            intro q hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl
            · exact e115_0
            · exact e117_1
            · exact e118_2
            · exact e116_3
            · exact e114_4
          | false =>
            cases e109_5 : c 109 with
            | true =>
              refine h1 c hsym hp1 hp2 h110 h127 hr hb ⟨[(115,false),(117,false),(118,false),(116,true),(114,false),(109,true)], by simp, ?_⟩
              intro q hm
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
              · exact e115_0
              · exact e117_1
              · exact e118_2
              · exact e116_3
              · exact e114_4
              · exact e109_5
            | false =>
              cases e135_6 : c 135 with
              | true =>
                refine h2 c hsym hp1 hp2 h110 h127 hr hb ⟨[(115,false),(117,false),(118,false),(116,true),(114,false),(109,false),(135,true)], by simp, ?_⟩
                intro q hm
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact e115_0
                · exact e117_1
                · exact e118_2
                · exact e116_3
                · exact e114_4
                · exact e109_5
                · exact e135_6
              | false =>
                refine h4 c hsym hp1 hp2 h110 h127 hr hb ⟨[(115,false),(117,false),(118,false),(116,true),(114,false),(109,false),(135,false)], by simp, ?_⟩
                intro q hm
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact e115_0
                · exact e117_1
                · exact e118_2
                · exact e116_3
                · exact e114_4
                · exact e109_5
                · exact e135_6
        | false =>
          cases e114_4 : c 114 with
          | true =>
            refine h2 c hsym hp1 hp2 h110 h127 hr hb ⟨[(115,false),(117,false),(118,false),(116,false),(114,true)], by simp, ?_⟩
            intro q hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl
            · exact e115_0
            · exact e117_1
            · exact e118_2
            · exact e116_3
            · exact e114_4
          | false =>
            cases e113_5 : c 113 with
            | true =>
              refine h1 c hsym hp1 hp2 h110 h127 hr hb ⟨[(115,false),(117,false),(118,false),(116,false),(114,false),(113,true)], by simp, ?_⟩
              intro q hm
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
              · exact e115_0
              · exact e117_1
              · exact e118_2
              · exact e116_3
              · exact e114_4
              · exact e113_5
            | false =>
              cases e111_6 : c 111 with
              | true =>
                refine h4 c hsym hp1 hp2 h110 h127 hr hb ⟨[(115,false),(117,false),(118,false),(116,false),(114,false),(113,false),(111,true)], by simp, ?_⟩
                intro q hm
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact e115_0
                · exact e117_1
                · exact e118_2
                · exact e116_3
                · exact e114_4
                · exact e113_5
                · exact e111_6
              | false =>
                cases e112_7 : c 112 with
                | true =>
                  cases e109_8 : c 109 with
                  | true =>
                    refine h4 c hsym hp1 hp2 h110 h127 hr hb ⟨[(115,false),(117,false),(118,false),(116,false),(114,false),(113,false),(111,false),(112,true),(109,true)], by simp, ?_⟩
                    intro q hm
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact e115_0
                    · exact e117_1
                    · exact e118_2
                    · exact e116_3
                    · exact e114_4
                    · exact e113_5
                    · exact e111_6
                    · exact e112_7
                    · exact e109_8
                  | false =>
                    cases e134_9 : c 134 with
                    | true =>
                      refine h1 c hsym hp1 hp2 h110 h127 hr hb ⟨[(115,false),(117,false),(118,false),(116,false),(114,false),(113,false),(111,false),(112,true),(109,false),(134,true)], by simp, ?_⟩
                      intro q hm
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact e115_0
                      · exact e117_1
                      · exact e118_2
                      · exact e116_3
                      · exact e114_4
                      · exact e113_5
                      · exact e111_6
                      · exact e112_7
                      · exact e109_8
                      · exact e134_9
                    | false =>
                      refine h2 c hsym hp1 hp2 h110 h127 hr hb ⟨[(115,false),(117,false),(118,false),(116,false),(114,false),(113,false),(111,false),(112,true),(109,false),(134,false)], by simp, ?_⟩
                      intro q hm
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact e115_0
                      · exact e117_1
                      · exact e118_2
                      · exact e116_3
                      · exact e114_4
                      · exact e113_5
                      · exact e111_6
                      · exact e112_7
                      · exact e109_8
                      · exact e134_9
                | false =>
                  refine h1 c hsym hp1 hp2 h110 h127 hr hb ⟨[(115,false),(117,false),(118,false),(116,false),(114,false),(113,false),(111,false),(112,false)], by simp, ?_⟩
                  intro q hm
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact e115_0
                  · exact e117_1
                  · exact e118_2
                  · exact e116_3
                  · exact e114_4
                  · exact e113_5
                  · exact e111_6
                  · exact e112_7

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1
