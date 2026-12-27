import OMAReductions.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1
import Mathlib

/-! The growth bound for the dyadic residue test. -/

-- Credit: @bigdegenenergy

namespace PhaseScaleGrowth

private noncomputable def phaseConstant : ℝ :=
  -Real.log (1/2) -
    ∑' j : ℕ, (Real.log (1+1/((j:ℝ)+1)/2) -
      Real.log (1-1/((j:ℝ)+1)/2) - Real.arctan (1/((j:ℝ)+1)))

private noncomputable def squarePhase (k : ℕ) : ℝ :=
  4 * Real.exp (-2*phaseConstant) * (Real.exp (2*Real.pi))^k

private def scale (k : ℕ) : ℕ := 2^(4*k)

private theorem scale_pos (k : ℕ) : 0 < scale k := by
  unfold scale
  positivity

private theorem constant_lt_one : phaseConstant < 1 := by
  have hc : phaseConstant = Real.eulerMascheroniConstant -
      ∑' j : ℕ, (1/((j:ℝ)+1) - Real.arctan (1/((j:ℝ)+1))) :=
    ArctanPhase.explicit_euler_correction.2
  have hts : 0 ≤ ∑' j : ℕ, (1/((j:ℝ)+1) - Real.arctan (1/((j:ℝ)+1))) := by
    apply tsum_nonneg
    intro j
    apply sub_nonneg.mpr
    let x : ℝ := 1/((j:ℝ)+1)
    change Real.arctan x ≤ x
    simpa only [Real.tan_arctan] using
      Real.le_tan (Real.arctan_nonneg.mpr (by positivity : 0 ≤ x)) (Real.arctan_lt_pi_div_two x)
  linarith only [hc, hts, Real.eulerMascheroniConstant_lt_two_thirds]

theorem growth : OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1.H2 := by
  intro k hk
  change 4*(256*(scale k:ℝ)+1)^2 ≤ squarePhase k
  let K : ℝ := k
  let z := K*Real.pi-phaseConstant
  have hK : 509 ≤ K := by
    change (509:ℝ) ≤ (k:ℝ)
    exact_mod_cast hk
  have hK0 : 0 ≤ K := by positivity
  have hp := mul_le_mul_of_nonneg_left Real.pi_gt_three.le hK0
  have hlog : Real.log 2 ≤ 7/10 := by
    linarith only [Real.log_two_lt_d9]
  have hcoef : 0 ≤ 4*K+9 := by positivity
  have h := mul_le_mul_of_nonneg_left hlog hcoef
  have hz : (4*K+9)*Real.log 2 ≤ z := by
    dsimp [z]
    linarith only [h, hp, hK, constant_lt_one]
  have hex := Real.exp_le_exp.mpr hz
  have he : Real.exp ((4*K+9)*Real.log 2) = 512*(scale k:ℝ) := by
    have hc : (4*K+9) = ((4*k+9 : ℕ):ℝ) := by
      dsimp only [K]
      push_cast
      rfl
    rw [hc, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2)]
    unfold scale
    push_cast
    rw [pow_add]
    norm_num
    ring
  rw [he] at hex
  have hd : (1:ℝ) ≤ scale k := by
    exact_mod_cast (scale_pos k)
  have hlo : 256*(scale k:ℝ)+1 ≤ Real.exp z := by linarith only [hex, hd]
  have hq : squarePhase k = 4*(Real.exp z)^2 := by
    unfold squarePhase
    rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add, ← Real.exp_nat_mul]
    congr 2
    dsimp only [z, K]
    push_cast
    ring
  rw [hq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlo 2) (by norm_num)

end PhaseScaleGrowth

theorem OMA.solution : OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1.H2 := PhaseScaleGrowth.growth
