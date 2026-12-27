import OMAReductions.R_mo_501564_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open MvPolynomial
open OMA.R_mo_501564_R1_H1_R1

theorem OMA.solution : OMA.R_mo_501564_R1_H1_R1.H2 := by
  classical
  intro k a b s hs
  by_cases hab : ¬ (Int.ModEq k b 0 ∧ (Int.ModEq k a 1 ∨ Int.ModEq k a (-1)))
  · let U : MvPolynomial (Fin 2) ℤ := C k * X 0 + C a
    let V : MvPolynomial (Fin 2) ℤ := C k * X 1 + C b
    refine ⟨U ^ 2 - 1, C s * V ^ 2, ?_, ?_⟩
    · intro x y m h
      have h' : (k * x + a) ^ 2 - 1 = m * (s * (k * y + b) ^ 2) := by
        simpa [U, V] using h
      by_cases hv : k * y + b = 0
      · have hsq : (k * x + a) ^ 2 = (1 : ℤ) ^ 2 := by
          rw [one_pow]
          apply sub_eq_zero.mp
          simpa only [hv, zero_pow (by omega : (2 : ℕ) ≠ 0), mul_zero] using h'
        have ha : Int.ModEq k a (k * x + a) :=
          Int.modEq_iff_add_fac.mpr ⟨x, by ring⟩
        have hb : Int.ModEq k b 0 :=
          Int.modEq_iff_add_fac.mpr ⟨y, by linarith⟩
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hu | hu
        · exact (hab ⟨hb, Or.inl (hu ▸ ha)⟩).elim
        · exact (hab ⟨hb, Or.inr (hu ▸ ha)⟩).elim
      · have hpos : 0 < s * (k * y + b) ^ 2 := mul_pos hs (sq_pos_of_ne_zero hv)
        apply le_of_mul_le_mul_right _ hpos
        rw [← h']
        have hq : 1 ≤ s * (k * y + b) ^ 2 := by omega
        have hnonneg := sq_nonneg (k * x + a)
        omega
    · intro u v m hu hv _ heq
      obtain ⟨x, hx⟩ := Int.modEq_iff_add_fac.mp hu
      obtain ⟨y, hy⟩ := Int.modEq_iff_add_fac.mp hv
      refine ⟨x, y, ?_⟩
      have heq' : u ^ 2 - 1 = m * (s * v ^ 2) := by linear_combination heq
      rw [hx, hy] at heq'
      simpa [U, V, add_comm] using heq'
  · refine ⟨1, 0, ?_, ?_⟩
    · intro x y m h
      simp at h
    · intro u v m hu hv h _
      exact (hab h).elim

