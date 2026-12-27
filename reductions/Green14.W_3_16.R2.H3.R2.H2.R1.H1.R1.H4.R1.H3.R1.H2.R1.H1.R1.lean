import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1
import Mathlib

/- Balanced 2-way cube split for inner-symmetry case p = 105 (`OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1`). -/

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1

/-- Sub-case H1: board extends one of the listed refined cubes for p = 105. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ z : ℕ, 105 < z → z ≤ 118 → c (237 - z) = c z) →
    c 105 = true → c 132 = false → c 110 = false → c 127 = false →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∃ F ∈ ([
      [(114,false),(117,false),(118,true)],
      [(114,false),(117,false),(118,false),(116,false),(115,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Sub-case H2: board extends one of the listed refined cubes for p = 105. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ z : ℕ, 105 < z → z ≤ 118 → c (237 - z) = c z) →
    c 105 = true → c 132 = false → c 110 = false → c 127 = false →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∃ F ∈ ([
      [(114,true)],
      [(114,false),(117,true)],
      [(114,false),(117,false),(118,false),(116,true)],
      [(114,false),(117,false),(118,false),(116,false),(115,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 c p hlo hhi hp1 hp2 hsym h110 h127 hr hb
  have hpeq : p = 105 := by omega
  subst hpeq
  cases e114_0 : c 114 with
  | true =>
    refine h2 c hsym hp1 hp2 h110 h127 hr hb ⟨[(114,true)], by simp, ?_⟩
    intro q hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst hm
    exact e114_0
  | false =>
    cases e117_1 : c 117 with
    | true =>
      refine h2 c hsym hp1 hp2 h110 h127 hr hb ⟨[(114,false),(117,true)], by simp, ?_⟩
      intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact e114_0
      · exact e117_1
    | false =>
      cases e118_2 : c 118 with
      | true =>
        refine h1 c hsym hp1 hp2 h110 h127 hr hb ⟨[(114,false),(117,false),(118,true)], by simp, ?_⟩
        intro q hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · exact e114_0
        · exact e117_1
        · exact e118_2
      | false =>
        cases e116_3 : c 116 with
        | true =>
          refine h2 c hsym hp1 hp2 h110 h127 hr hb ⟨[(114,false),(117,false),(118,false),(116,true)], by simp, ?_⟩
          intro q hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl
          · exact e114_0
          · exact e117_1
          · exact e118_2
          · exact e116_3
        | false =>
          cases e115_4 : c 115 with
          | true =>
            refine h2 c hsym hp1 hp2 h110 h127 hr hb ⟨[(114,false),(117,false),(118,false),(116,false),(115,true)], by simp, ?_⟩
            intro q hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl
            · exact e114_0
            · exact e117_1
            · exact e118_2
            · exact e116_3
            · exact e115_4
          | false =>
            refine h1 c hsym hp1 hp2 h110 h127 hr hb ⟨[(114,false),(117,false),(118,false),(116,false),(115,false)], by simp, ?_⟩
            intro q hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl
            · exact e114_0
            · exact e117_1
            · exact e118_2
            · exact e116_3
            · exact e115_4

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
