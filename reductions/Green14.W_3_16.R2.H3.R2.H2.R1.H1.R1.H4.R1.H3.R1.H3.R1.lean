import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1
import Mathlib

/- Balanced 3-way cube split for inner-symmetry case p = 107 (`OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1.H3`). -/

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1

/-- Sub-case H1: board extends one of the listed refined cubes for p = 107. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ z : ℕ, 107 < z → z ≤ 118 → c (237 - z) = c z) →
    c 107 = true → c 130 = false → c 110 = false → c 127 = false →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∃ F ∈ ([
      [(117,false),(118,false),(116,false),(115,false),(114,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Sub-case H2: board extends one of the listed refined cubes for p = 107. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ z : ℕ, 107 < z → z ≤ 118 → c (237 - z) = c z) →
    c 107 = true → c 130 = false → c 110 = false → c 127 = false →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∃ F ∈ ([
      [(117,true)],
      [(117,false),(118,false),(116,false),(115,false),(114,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Sub-case H3: board extends one of the listed refined cubes for p = 107. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ z : ℕ, 107 < z → z ≤ 118 → c (237 - z) = c z) →
    c 107 = true → c 130 = false → c 110 = false → c 127 = false →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∃ F ∈ ([
      [(117,false),(118,true)],
      [(117,false),(118,false),(116,true)],
      [(117,false),(118,false),(116,false),(115,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1.H3 := by
  intro h1 h2 h3 c p hlo hhi hp1 hp2 hsym h110 h127 hr hb
  have hpeq : p = 107 := by omega
  subst hpeq
  cases e117_0 : c 117 with
  | true =>
    refine h2 c hsym hp1 hp2 h110 h127 hr hb ⟨[(117,true)], by simp, ?_⟩
    intro q hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst hm
    exact e117_0
  | false =>
    cases e118_1 : c 118 with
    | true =>
      refine h3 c hsym hp1 hp2 h110 h127 hr hb ⟨[(117,false),(118,true)], by simp, ?_⟩
      intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact e117_0
      · exact e118_1
    | false =>
      cases e116_2 : c 116 with
      | true =>
        refine h3 c hsym hp1 hp2 h110 h127 hr hb ⟨[(117,false),(118,false),(116,true)], by simp, ?_⟩
        intro q hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · exact e117_0
        · exact e118_1
        · exact e116_2
      | false =>
        cases e115_3 : c 115 with
        | true =>
          refine h3 c hsym hp1 hp2 h110 h127 hr hb ⟨[(117,false),(118,false),(116,false),(115,true)], by simp, ?_⟩
          intro q hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl
          · exact e117_0
          · exact e118_1
          · exact e116_2
          · exact e115_3
        | false =>
          cases e114_4 : c 114 with
          | true =>
            refine h2 c hsym hp1 hp2 h110 h127 hr hb ⟨[(117,false),(118,false),(116,false),(115,false),(114,true)], by simp, ?_⟩
            intro q hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl
            · exact e117_0
            · exact e118_1
            · exact e116_2
            · exact e115_3
            · exact e114_4
          | false =>
            refine h1 c hsym hp1 hp2 h110 h127 hr hb ⟨[(117,false),(118,false),(116,false),(115,false),(114,false)], by simp, ?_⟩
            intro q hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl
            · exact e117_0
            · exact e118_1
            · exact e116_2
            · exact e115_3
            · exact e114_4

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1
