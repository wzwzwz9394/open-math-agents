import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1
import Mathlib

/- Balanced 2-way cube split for inner-symmetry case p = 106 (`OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2`). -/

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1

/-- Sub-case H1: board extends one of the listed refined cubes for p = 106. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ z : ℕ, 106 < z → z ≤ 118 → c (237 - z) = c z) →
    c 106 = true → c 131 = false → c 110 = false → c 127 = false →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∃ F ∈ ([
      [(116,false),(118,false),(117,true)],
      [(116,false),(118,false),(117,false),(115,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Sub-case H2: board extends one of the listed refined cubes for p = 106. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ z : ℕ, 106 < z → z ≤ 118 → c (237 - z) = c z) →
    c 106 = true → c 131 = false → c 110 = false → c 127 = false →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∃ F ∈ ([
      [(116,true)],
      [(116,false),(118,true)],
      [(116,false),(118,false),(117,false),(115,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 c p hlo hhi hp1 hp2 hsym h110 h127 hr hb
  have hpeq : p = 106 := by omega
  subst hpeq
  cases e116_0 : c 116 with
  | true =>
    refine h2 c hsym hp1 hp2 h110 h127 hr hb ⟨[(116,true)], by simp, ?_⟩
    intro q hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst hm
    exact e116_0
  | false =>
    cases e118_1 : c 118 with
    | true =>
      refine h2 c hsym hp1 hp2 h110 h127 hr hb ⟨[(116,false),(118,true)], by simp, ?_⟩
      intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact e116_0
      · exact e118_1
    | false =>
      cases e117_2 : c 117 with
      | true =>
        refine h1 c hsym hp1 hp2 h110 h127 hr hb ⟨[(116,false),(118,false),(117,true)], by simp, ?_⟩
        intro q hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · exact e116_0
        · exact e118_1
        · exact e117_2
      | false =>
        cases e115_3 : c 115 with
        | true =>
          refine h2 c hsym hp1 hp2 h110 h127 hr hb ⟨[(116,false),(118,false),(117,false),(115,true)], by simp, ?_⟩
          intro q hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl
          · exact e116_0
          · exact e118_1
          · exact e117_2
          · exact e115_3
        | false =>
          refine h1 c hsym hp1 hp2 h110 h127 hr hb ⟨[(116,false),(118,false),(117,false),(115,false)], by simp, ?_⟩
          intro q hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl
          · exact e116_0
          · exact e118_1
          · exact e117_2
          · exact e115_3

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1
