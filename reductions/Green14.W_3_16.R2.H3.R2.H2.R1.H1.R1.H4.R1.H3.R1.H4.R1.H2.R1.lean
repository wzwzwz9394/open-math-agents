import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1
import Mathlib

/- Balanced 4-way cube split for inner-symmetry case p = 109 (`OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1.H2`). -/

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1

/-- Sub-case H1: board extends one of the listed refined cubes for p = 109. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ z : ℕ, 109 < z → z ≤ 118 → c (237 - z) = c z) →
    c 109 = true → c 128 = false → c 110 = false → c 127 = false →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∃ F ∈ ([
      [(118,true),(111,true)],
      [(118,true),(111,false),(105,true)],
      [(118,false),(116,false),(117,false),(115,false),(114,false),(113,true)],
      [(118,false),(116,false),(117,false),(115,false),(114,false),(113,false),(141,true)],
      [(118,false),(116,false),(117,false),(115,false),(114,false),(113,false),(141,false),(112,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Sub-case H2: board extends one of the listed refined cubes for p = 109. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ z : ℕ, 109 < z → z ≤ 118 → c (237 - z) = c z) →
    c 109 = true → c 128 = false → c 110 = false → c 127 = false →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∃ F ∈ ([
      [(118,true),(111,false),(105,false),(108,true)],
      [(118,false),(116,false),(117,true)],
      [(118,false),(116,false),(117,false),(115,false),(114,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Sub-case H3: board extends one of the listed refined cubes for p = 109. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ z : ℕ, 109 < z → z ≤ 118 → c (237 - z) = c z) →
    c 109 = true → c 128 = false → c 110 = false → c 127 = false →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∃ F ∈ ([
      [(118,false),(116,false),(117,false),(115,true)],
      [(118,false),(116,false),(117,false),(115,false),(114,false),(113,false),(141,false),(112,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Sub-case H4: board extends one of the listed refined cubes for p = 109. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ z : ℕ, 109 < z → z ≤ 118 → c (237 - z) = c z) →
    c 109 = true → c 128 = false → c 110 = false → c 127 = false →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∃ F ∈ ([
      [(118,true),(111,false),(105,false),(108,false)],
      [(118,false),(116,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4 c p hlo hhi hp1 hp2 hsym h110 h127 hr hb
  have hpeq : p = 109 := by omega
  subst hpeq
  cases e118_0 : c 118 with
  | true =>
    cases e111_1 : c 111 with
    | true =>
      refine h1 c hsym hp1 hp2 h110 h127 hr hb ⟨[(118,true),(111,true)], by simp, ?_⟩
      intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact e118_0
      · exact e111_1
    | false =>
      cases e105_2 : c 105 with
      | true =>
        refine h1 c hsym hp1 hp2 h110 h127 hr hb ⟨[(118,true),(111,false),(105,true)], by simp, ?_⟩
        intro q hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · exact e118_0
        · exact e111_1
        · exact e105_2
      | false =>
        cases e108_3 : c 108 with
        | true =>
          refine h2 c hsym hp1 hp2 h110 h127 hr hb ⟨[(118,true),(111,false),(105,false),(108,true)], by simp, ?_⟩
          intro q hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl
          · exact e118_0
          · exact e111_1
          · exact e105_2
          · exact e108_3
        | false =>
          refine h4 c hsym hp1 hp2 h110 h127 hr hb ⟨[(118,true),(111,false),(105,false),(108,false)], by simp, ?_⟩
          intro q hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl
          · exact e118_0
          · exact e111_1
          · exact e105_2
          · exact e108_3
  | false =>
    cases e116_1 : c 116 with
    | true =>
      refine h4 c hsym hp1 hp2 h110 h127 hr hb ⟨[(118,false),(116,true)], by simp, ?_⟩
      intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact e118_0
      · exact e116_1
    | false =>
      cases e117_2 : c 117 with
      | true =>
        refine h2 c hsym hp1 hp2 h110 h127 hr hb ⟨[(118,false),(116,false),(117,true)], by simp, ?_⟩
        intro q hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · exact e118_0
        · exact e116_1
        · exact e117_2
      | false =>
        cases e115_3 : c 115 with
        | true =>
          refine h3 c hsym hp1 hp2 h110 h127 hr hb ⟨[(118,false),(116,false),(117,false),(115,true)], by simp, ?_⟩
          intro q hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl
          · exact e118_0
          · exact e116_1
          · exact e117_2
          · exact e115_3
        | false =>
          cases e114_4 : c 114 with
          | true =>
            refine h2 c hsym hp1 hp2 h110 h127 hr hb ⟨[(118,false),(116,false),(117,false),(115,false),(114,true)], by simp, ?_⟩
            intro q hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl
            · exact e118_0
            · exact e116_1
            · exact e117_2
            · exact e115_3
            · exact e114_4
          | false =>
            cases e113_5 : c 113 with
            | true =>
              refine h1 c hsym hp1 hp2 h110 h127 hr hb ⟨[(118,false),(116,false),(117,false),(115,false),(114,false),(113,true)], by simp, ?_⟩
              intro q hm
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
              · exact e118_0
              · exact e116_1
              · exact e117_2
              · exact e115_3
              · exact e114_4
              · exact e113_5
            | false =>
              cases e141_6 : c 141 with
              | true =>
                refine h1 c hsym hp1 hp2 h110 h127 hr hb ⟨[(118,false),(116,false),(117,false),(115,false),(114,false),(113,false),(141,true)], by simp, ?_⟩
                intro q hm
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact e118_0
                · exact e116_1
                · exact e117_2
                · exact e115_3
                · exact e114_4
                · exact e113_5
                · exact e141_6
              | false =>
                cases e112_7 : c 112 with
                | true =>
                  refine h3 c hsym hp1 hp2 h110 h127 hr hb ⟨[(118,false),(116,false),(117,false),(115,false),(114,false),(113,false),(141,false),(112,true)], by simp, ?_⟩
                  intro q hm
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact e118_0
                  · exact e116_1
                  · exact e117_2
                  · exact e115_3
                  · exact e114_4
                  · exact e113_5
                  · exact e141_6
                  · exact e112_7
                | false =>
                  refine h1 c hsym hp1 hp2 h110 h127 hr hb ⟨[(118,false),(116,false),(117,false),(115,false),(114,false),(113,false),(141,false),(112,false)], by simp, ?_⟩
                  intro q hm
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact e118_0
                  · exact e116_1
                  · exact e117_2
                  · exact e115_3
                  · exact e114_4
                  · exact e113_5
                  · exact e141_6
                  · exact e112_7

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1
