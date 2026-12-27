import OMAReductions.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2
open Polynomial Finset

theorem solve_H2 : OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  classical
  intro n hn a w r hr_inj hdisj
  constructor
  · intro hunit
    let k0 : Fin (n + 1) := ⟨0, by omega⟩
    refine ⟨(r k0 : ℚ) + ∑ i : Fin n, w i / ((r k0 : ℚ) - (a i : ℚ)), ?_⟩
    intro k
    by_cases hk : k = k0
    · rw [hk]
    · have h1 := hunit k k0 hk
      have hmul : ∑ i : Fin n,
          ((r k : ℚ) - (r k0 : ℚ)) *
            (w i / (((r k : ℚ) - (a i : ℚ)) * ((r k0 : ℚ) - (a i : ℚ)))) =
          (r k : ℚ) - (r k0 : ℚ) := by
        rw [← Finset.mul_sum, h1, mul_one]
      have hterm : ∀ i : Fin n,
          ((r k : ℚ) - (r k0 : ℚ)) *
            (w i / (((r k : ℚ) - (a i : ℚ)) * ((r k0 : ℚ) - (a i : ℚ)))) =
          w i / ((r k0 : ℚ) - (a i : ℚ)) - w i / ((r k : ℚ) - (a i : ℚ)) := by
        intro i
        have hka : (r k : ℚ) - (a i : ℚ) ≠ 0 :=
          sub_ne_zero.mpr fun h => hdisj k i (Int.cast_injective h)
        have hk0a : (r k0 : ℚ) - (a i : ℚ) ≠ 0 :=
          sub_ne_zero.mpr fun h => hdisj k0 i (Int.cast_injective h)
        field_simp [hka, hk0a]
        ring
      rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib] at hmul
      linarith
  · intro P hP_monic hP_deg hP_eval
    let Q : Polynomial ℚ := ∏ k : Fin (n + 1), (X - C (r k : ℚ))
    have hQ_monic : Q.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C _
    have hQ_deg : Q.natDegree = n + 1 := by
      dsimp [Q]
      rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C _]
      simp_rw [Polynomial.natDegree_X_sub_C]
      simp
    let D : Polynomial ℚ := P - Q
    have hD_deg : D.natDegree < n + 1 := by
      have hle : D.natDegree ≤ n + 1 := by
        dsimp [D]
        exact (Polynomial.natDegree_sub_le _ _).trans
          (max_le (le_of_eq hP_deg) (le_of_eq hQ_deg))
      have hc0 : D.coeff (n + 1) = 0 := by
        dsimp [D]
        rw [Polynomial.coeff_sub]
        have hP1 : P.coeff (n + 1) = 1 := by rw [← hP_deg]; exact hP_monic.leadingCoeff
        have hQ1 : Q.coeff (n + 1) = 1 := by rw [← hQ_deg]; exact hQ_monic.leadingCoeff
        linarith
      by_cases hD0 : D = 0
      · rw [hD0, Polynomial.natDegree_zero]; omega
      · have hne : D.natDegree ≠ n + 1 := by
          intro heq
          have hlc : D.coeff (n + 1) ≠ 0 := by
            rw [← heq]; exact Polynomial.leadingCoeff_ne_zero.mpr hD0
          exact hlc hc0
        omega
    have hrQ_inj : Function.Injective (fun k : Fin (n + 1) => (r k : ℚ)) :=
      fun k l hkl => hr_inj (Int.cast_injective hkl)
    let s : Finset ℚ := Finset.univ.image (fun k : Fin (n + 1) => (r k : ℚ))
    have hs_card : s.card = n + 1 := by
      dsimp [s]
      rw [Finset.card_image_of_injective _ hrQ_inj, Finset.card_univ, Fintype.card_fin]
    have hD_eval : ∀ x ∈ s, D.eval x = 0 := by
      intro x hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      dsimp [D]
      rw [Polynomial.eval_sub, hP_eval k]
      have hQ0 : Q.eval (r k : ℚ) = 0 := by
        dsimp [Q]
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
      rw [hQ0, sub_self]
    have hD0 : D = 0 :=
      Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' D s hD_eval (by omega)
    exact sub_eq_zero.mp hD0

end OMA.P_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 :=
  OMA.P_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.solve_H2
