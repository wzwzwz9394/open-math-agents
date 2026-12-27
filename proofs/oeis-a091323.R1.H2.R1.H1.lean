import OMAReductions.R_oeis_a091323_R1_H2_R1
import Mathlib

private lemma fin3_third {a b c x : Fin 3}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hxa : x ≠ a) (hxb : x ≠ b) : x = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases x <;>
    first | rfl | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc |
      exact absurd rfl hxa | exact absurd rfl hxb

private lemma latin_order3 (L : Fin 3 → Fin 3 → Fin 3) (hL : OMA.S_oeis_a091323.IsLatin L) :
    ∃ σ : Equiv.Perm (Fin 3), Function.Injective fun i => L i (σ i) := by
  have r0_01 : L 0 0 ≠ L 0 1 := fun h => absurd ((hL.1 0).1 h) (by decide)
  have r0_02 : L 0 0 ≠ L 0 2 := fun h => absurd ((hL.1 0).1 h) (by decide)
  have r0_12 : L 0 1 ≠ L 0 2 := fun h => absurd ((hL.1 0).1 h) (by decide)
  by_cases h11 : L 1 1 = L 0 0
  · have h12_ne11 : L 1 2 ≠ L 0 0 := by
      rw [← h11]; exact fun h => absurd ((hL.1 1).1 h.symm) (by decide)
    have h12_ne02 : L 1 2 ≠ L 0 2 := fun h => absurd ((hL.2 2).1 h.symm) (by decide)
    have h12 : L 1 2 = L 0 1 := fin3_third r0_02 r0_01 r0_12.symm h12_ne11 h12_ne02
    have h21_ne11 : L 2 1 ≠ L 0 0 := by
      rw [← h11]; exact fun h => absurd ((hL.2 1).1 h.symm) (by decide)
    have h21_ne01 : L 2 1 ≠ L 0 1 := fun h => absurd ((hL.2 1).1 h.symm) (by decide)
    have h21 : L 2 1 = L 0 2 := fin3_third r0_01 r0_02 r0_12 h21_ne11 h21_ne01
    refine ⟨Equiv.swap 1 2, ?_⟩
    intro i j hij
    have heq_row0 : L 0 i = L 0 j := by
      fin_cases i <;> fin_cases j <;>
        simp [Equiv.swap_apply_def, h12, h21] at hij ⊢ <;>
        first | rfl | exact hij
    exact (hL.1 0).1 heq_row0
  · have h11_ne01 : L 1 1 ≠ L 0 1 := fun h => absurd ((hL.2 1).1 h.symm) (by decide)
    have h11_eq02 : L 1 1 = L 0 2 := fin3_third r0_01 r0_02 r0_12 h11 h11_ne01
    have h21_ne01 : L 2 1 ≠ L 0 1 := fun h => absurd ((hL.2 1).1 h.symm) (by decide)
    have h21_ne11 : L 2 1 ≠ L 0 2 := by
      rw [← h11_eq02]; exact fun h => absurd ((hL.2 1).1 h.symm) (by decide)
    have h21 : L 2 1 = L 0 0 := fin3_third r0_12 r0_01.symm r0_02.symm h21_ne01 h21_ne11
    have h22_ne21 : L 2 2 ≠ L 0 0 := by
      rw [← h21]; exact fun h => absurd ((hL.1 2).1 h.symm) (by decide)
    have h22_ne02 : L 2 2 ≠ L 0 2 := fun h => absurd ((hL.2 2).1 h.symm) (by decide)
    have h22 : L 2 2 = L 0 1 := fin3_third r0_02 r0_01 r0_12.symm h22_ne21 h22_ne02
    refine ⟨Equiv.refl (Fin 3), ?_⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [h11_eq02, h22] at hij ⊢
    · exact absurd hij r0_02
    · exact absurd hij r0_01
    · exact absurd hij.symm r0_02
    · exact absurd hij.symm r0_12
    · exact absurd hij.symm r0_01
    · exact absurd hij r0_12

theorem OMA.solution : OMA.R_oeis_a091323_R1_H2_R1.H1 := by
  intro n hle L hL
  rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
  · refine ⟨Equiv.refl _, ?_⟩
    intro i j _
    ext
    have hi := i.isLt
    have hj := j.isLt
    omega
  · exact latin_order3 L hL
