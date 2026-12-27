import OMAReductions.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Convert the even denominator and the two numerator parities to a simultaneous
approximation with target (1/2, 0). The dual obstruction is a small linear form
in the two periods. The box statement follows from dimension-three covering
transference, as in Banaszczyk, Theorem 2.2, doi:10.1007/BF01445125.
-/

open Real Matrix
open scoped Matrix

namespace OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1

-- Quantitative separation from integers for the two periods.
def H1 : Prop :=
  let ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  ∃ N : ℕ, ∀ B : ℕ, N ≤ B → ∀ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0) →
    |(a : ℝ)| ≤ 16 * (B : ℝ) → |(b : ℝ)| ≤ 16 * (B : ℝ) →
    16 / Real.exp ((89 * (10 : ℝ) ^ 8) * Real.log (B : ℝ)) <
      |(a : ℝ) * Real.pi + (b : ℝ) * ω - (c : ℝ)|

-- A translated unit box with no lattice point gives a short dual vector.
def H2 : Prop :=
  ∀ (M : Matrix (Fin 3) (Fin 3) ℝ), M.det ≠ 0 → ∀ t : Fin 3 → ℝ,
    (∀ n : Fin 3 → ℤ, ∃ i, 1 < |(M *ᵥ (fun j => (n j : ℝ))) i - t i|) →
    ∃ d : Fin 3 → ℝ, (∃ i, d i ≠ 0) ∧ (∀ i, |d i| ≤ 2) ∧
      ∀ j, ∃ c : ℤ, (d ᵥ* M) j = (c : ℝ)

-- Apply the box statement to the lattice for two simultaneous approximations.
theorem transfer :
  H2 → ∀ x y u v ε T : ℝ, 0 < ε → 16 < T →
    (∀ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0) →
      |(a : ℝ)| ≤ 2 / ε → |(b : ℝ)| ≤ 2 / ε →
      8 / T < |(a : ℝ) * x + (b : ℝ) * y - (c : ℝ)|) →
    ∃ n m l : ℤ, 0 < n ∧ (n : ℝ) ≤ T ∧
      |(n : ℝ) * x - (m : ℝ) - u| ≤ ε ∧
      |(n : ℝ) * y - (l : ℝ) - v| ≤ ε := by
  intro flat x y u v ε T hε hT hsep
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    !![4 / T, 0, 0; x / ε, -1 / ε, 0; y / ε, 0, -1 / ε]
  let t : Fin 3 → ℝ := ![2, u / ε, v / ε]
  have hTpos : 0 < T := by linarith
  have hdet : M.det ≠ 0 := by
    rw [Matrix.det_fin_three]
    simp [M, hTpos.ne', hε.ne']
  by_contra hmiss
  have hempty : ∀ n : Fin 3 → ℤ, ∃ i, 1 < |(M *ᵥ (fun j => (n j : ℝ))) i - t i| := by
    intro z
    by_contra hnone
    push Not at hnone
    have hz0 := hnone 0
    have hz1 := hnone 1
    have hz2 := hnone 2
    simp [M, t, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hz0 hz1 hz2
    have hz0' : |4 * (z 0 : ℝ) - 2 * T| ≤ T := by
      have heq : 4 / T * (z 0 : ℝ) - 2 = (4 * (z 0 : ℝ) - 2 * T) / T := by
        field_simp
      rw [heq, abs_div, abs_of_pos hTpos] at hz0
      simpa using (div_le_iff₀ hTpos).mp hz0
    have hnR : (0 : ℝ) < (z 0 : ℝ) := by linarith [(abs_le.mp hz0').1]
    have hnT : (z 0 : ℝ) ≤ T := by linarith [(abs_le.mp hz0').2]
    have hx : |(z 0 : ℝ) * x - (z 1 : ℝ) - u| ≤ ε := by
      rw [← abs_of_pos hε, ← div_le_one (abs_pos.mpr hε.ne'), ← abs_div]
      convert hz1 using 1
      congr 1
      ring
    have hy : |(z 0 : ℝ) * y - (z 2 : ℝ) - v| ≤ ε := by
      rw [← abs_of_pos hε, ← div_le_one (abs_pos.mpr hε.ne'), ← abs_div]
      convert hz2 using 1
      congr 1
      ring
    exact hmiss ⟨z 0, z 1, z 2, by exact_mod_cast hnR, hnT, hx, hy⟩
  obtain ⟨d, hdn, hdsmall, hdint⟩ := flat M hdet t hempty
  obtain ⟨c, hc⟩ := hdint 0
  obtain ⟨ma, ha⟩ := hdint 1
  obtain ⟨mb, hb⟩ := hdint 2
  simp [M, Matrix.vecMul, dotProduct, Fin.sum_univ_three] at hc ha hb
  let a : ℤ := -ma
  let b : ℤ := -mb
  have ha' : (a : ℝ) = d 1 / ε := by
    dsimp [a]
    push_cast
    rw [← ha]
    ring
  have hb' : (b : ℝ) = d 2 / ε := by
    dsimp [b]
    push_cast
    rw [← hb]
    ring
  have hc' : (a : ℝ) * x + (b : ℝ) * y - (c : ℝ) = -(4 / T * d 0) := by
    rw [ha', hb', ← hc]
    ring
  have hsmall : |(a : ℝ) * x + (b : ℝ) * y - (c : ℝ)| ≤ 8 / T := by
    rw [hc', abs_neg, abs_mul, abs_of_pos (by positivity : 0 < (4 : ℝ) / T)]
    calc
      4 / T * |d 0| ≤ 4 / T * 2 := mul_le_mul_of_nonneg_left (hdsmall 0) (by positivity)
      _ = 8 / T := by ring
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hab
    push Not at hab
    have hd1 : d 1 = 0 := by
      apply (div_eq_zero_iff.mp (by simpa [hab.1] using ha'.symm)).resolve_right hε.ne'
    have hd2 : d 2 = 0 := by
      apply (div_eq_zero_iff.mp (by simpa [hab.2] using hb'.symm)).resolve_right hε.ne'
    have hunit : 8 / T < 1 := (div_lt_one hTpos).mpr (by linarith)
    have hcz : c = 0 := by
      by_contra hcz
      have habsc : 1 ≤ |(c : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast (Int.one_le_abs hcz)
      simp [hab.1, hab.2] at hsmall
      linarith
    rw [hd1, hd2, hcz] at hc
    simp at hc
    have hd0 : d 0 = 0 := by
      simpa [hTpos.ne'] using hc
    obtain ⟨i, hi⟩ := hdn
    fin_cases i <;> contradiction
  exact (not_lt_of_ge hsmall) (hsep a b c hab
    (by rw [ha', abs_div, abs_of_pos hε]; exact div_le_div_of_nonneg_right (hdsmall 1) hε.le)
    (by rw [hb', abs_div, abs_of_pos hε]; exact div_le_div_of_nonneg_right (hdsmall 2) hε.le))

theorem main : H1 → H2 →
    OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
  rintro ⟨N, hsep⟩ hflat
  let ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  refine ⟨max N 33, ?_⟩
  intro B hB
  have hB₀ : N ≤ B := (le_max_left N 33).trans hB
  have hB₃₃ : (33 : ℝ) ≤ (B : ℝ) := by
    exact_mod_cast (le_max_right N 33).trans hB
  have hBpos : 0 < (B : ℝ) := by linarith
  let E := Real.exp ((89 * (10 : ℝ) ^ 8) * Real.log (B : ℝ))
  have hE : (B : ℝ) ≤ E := by
    calc
      (B : ℝ) = Real.exp (Real.log (B : ℝ)) := (Real.exp_log hBpos).symm
      _ ≤ E := by
        apply Real.exp_le_exp.mpr
        conv_lhs => rw [← one_mul (Real.log (B : ℝ))]
        exact mul_le_mul_of_nonneg_right (by norm_num)
          (Real.log_nonneg (by linarith))
  obtain ⟨n, m, l, hn, hnE, hx, hy⟩ :=
    transfer hflat Real.pi ω (1 / 2) 0 (1 / (8 * (B : ℝ))) (E / 2)
      (by positivity) (by linarith)
      (by
        intro a b c hab ha hb
        have hnorm : 2 / (1 / (8 * (B : ℝ))) = 16 * (B : ℝ) := by
          rw [div_div_eq_mul_div, div_one]
          ring
        rw [hnorm] at ha hb
        have hnorm' : 8 / (E / 2) = 16 / E := by
          rw [div_div_eq_mul_div]
          norm_num
        rw [hnorm']
        exact hsep B hB₀ a b c hab ha hb)
  have htol : 2 * (1 / (8 * (B : ℝ))) = 1 / (4 * (B : ℝ)) := by
    field_simp [hBpos.ne']
    ring
  refine ⟨2 * n, 2 * m + 1, 2 * l, by omega, ?_, by omega, by omega, by omega, ?_, ?_⟩
  · push_cast
    change 2 * (n : ℝ) ≤ E
    linarith
  · push_cast
    rw [show 2 * (n : ℝ) * Real.pi - (2 * (m : ℝ) + 1) =
      2 * ((n : ℝ) * Real.pi - (m : ℝ) - 1 / 2) by ring, abs_mul, abs_of_pos (by norm_num)]
    calc
      2 * |(n : ℝ) * Real.pi - (m : ℝ) - 1 / 2| ≤ 2 * (1 / (8 * (B : ℝ))) :=
        mul_le_mul_of_nonneg_left hx (by norm_num)
      _ = 1 / (4 * (B : ℝ)) := htol
  · push_cast
    change |2 * (n : ℝ) * ω - 2 * (l : ℝ)| ≤ 1 / (4 * (B : ℝ))
    rw [show 2 * (n : ℝ) * ω - 2 * (l : ℝ) =
      2 * ((n : ℝ) * ω - (l : ℝ) - 0) by ring, abs_mul, abs_of_pos (by norm_num)]
    calc
      2 * |(n : ℝ) * ω - (l : ℝ) - 0| ≤ 2 * (1 / (8 * (B : ℝ))) :=
        mul_le_mul_of_nonneg_left hy (by norm_num)
      _ = 1 / (4 * (B : ℝ)) := htol

end OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
