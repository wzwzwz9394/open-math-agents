import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1
import Mathlib

/-! A simple zero of zeta changes the sign of Hardy's real function. -/

-- Credit: @bigdegenenergy

open Complex Filter Set Topology
open scoped ComplexConjugate

namespace OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2

private noncomputable def critical (t : ℝ) : ℂ :=
  1 / 2 + (t : ℂ) * Complex.I

private noncomputable def hardy (t : ℝ) : ℝ :=
  (Complex.Gammaℝ (critical t) / ‖Complex.Gammaℝ (critical t)‖ *
    riemannZeta (critical t)).re

private theorem critical_re (t : ℝ) : (critical t).re = 1 / 2 := by
  norm_num [critical]

private theorem critical_ne_zero (t : ℝ) : critical t ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  rw [critical_re] at h'
  norm_num at h'

private theorem critical_ne_one (t : ℝ) : critical t ≠ 1 := by
  intro h
  have h' := congrArg Complex.re h
  rw [critical_re] at h'
  norm_num at h'

private theorem gamma_ne (t : ℝ) : Gammaℝ (critical t) ≠ 0 :=
  Gammaℝ_ne_zero_of_re_pos (by rw [critical_re]; norm_num)

private theorem gamma_conj (s : ℂ) : Gammaℝ (conj s) = conj (Gammaℝ s) := by
  have hπ : (Real.pi : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]
    exact Real.pi_pos.ne
  have h := Complex.cpow_conj (Real.pi : ℂ) (-s / 2) hπ
  rw [Complex.conj_ofReal] at h
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, map_mul, ← Complex.Gamma_conj, ← h]
  congr 2 <;> simp [map_div₀, map_neg, map_ofNat]

private theorem completed_eq_mul {s : ℂ} (hs : 0 < s.re) :
    completedRiemannZeta s = riemannZeta s * Gammaℝ s := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  rw [riemannZeta_def_of_ne_zero hs0, div_mul_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos hs)]

private theorem completed_im (t : ℝ) : (completedRiemannZeta (critical t)).im = 0 := by
  let s := critical t
  have hre : 0 < s.re := by dsimp [s]; rw [critical_re]; norm_num
  have hcre : 0 < (conj s).re := by simpa using hre
  have hsym : 1 - s = conj s := by
    apply Complex.ext
    · simp [s, critical_re]; ring
    · simp [s]
  have h : completedRiemannZeta s = conj (completedRiemannZeta s) := by
    calc
      _ = completedRiemannZeta (1 - s) := (completedRiemannZeta_one_sub s).symm
      _ = completedRiemannZeta (conj s) := by rw [hsym]
      _ = _ := by
        rw [completed_eq_mul hcre, completed_eq_mul hre, riemannZeta_conj, gamma_conj, map_mul]
  have hi := congrArg Complex.im h
  change (completedRiemannZeta s).im = -(completedRiemannZeta s).im at hi
  change (completedRiemannZeta s).im = 0
  linarith

private noncomputable def realCompleted (t : ℝ) : ℝ :=
  (completedRiemannZeta (critical t)).re

private theorem hardy_eq (t : ℝ) :
    hardy t = realCompleted t / ‖Gammaℝ (critical t)‖ := by
  have hm : Gammaℝ (critical t) * riemannZeta (critical t) =
      completedRiemannZeta (critical t) := by
    rw [mul_comm, ← completed_eq_mul (by rw [critical_re]; norm_num : 0 < (critical t).re)]
  unfold hardy realCompleted
  rw [div_mul_eq_mul_div, hm, Complex.div_ofReal_re]

private theorem completed_deriv_ne {t : ℝ} (hz : riemannZeta (critical t) = 0)
    (hd : deriv riemannZeta (critical t) ≠ 0) :
    deriv completedRiemannZeta (critical t) ≠ 0 := by
  let s := critical t
  have hc := (differentiableAt_completedZeta (critical_ne_zero t) (critical_ne_one t)).hasDerivAt
  have hg := differentiable_Gammaℝ_inv.differentiableAt (x := s) |>.hasDerivAt
  have hprod := hc.mul hg
  have heq : (fun z => completedRiemannZeta z * (Gammaℝ z)⁻¹) =ᶠ[𝓝 s] riemannZeta := by
    filter_upwards [isOpen_ne.mem_nhds (critical_ne_zero t)] with z hz'
    have hz0 : z ≠ 0 := hz'
    rw [riemannZeta_def_of_ne_zero hz0, div_eq_mul_inv]
  have hev := (hprod.congr_of_eventuallyEq heq.symm).deriv
  have hz' : completedRiemannZeta s = 0 := by
    rw [completed_eq_mul (by dsimp [s]; rw [critical_re]; norm_num), hz, zero_mul]
  intro hzero
  apply hd
  simpa [s, hz', hzero] using hev

private theorem completed_real_derivative {t : ℝ} (hd : deriv completedRiemannZeta (critical t) ≠ 0) :
    ∃ d : ℝ, d ≠ 0 ∧ HasDerivAt realCompleted d t := by
  have hlin : HasDerivAt (fun z : ℂ => 1 / 2 + z * Complex.I) Complex.I (t : ℂ) := by
    simpa using ((hasDerivAt_id (t : ℂ)).mul_const Complex.I).const_add (1 / 2)
  have hc := (differentiableAt_completedZeta (critical_ne_zero t) (critical_ne_one t)).hasDerivAt
  have hdC := hc.comp (t : ℂ) hlin
  let d := deriv completedRiemannZeta (critical t) * Complex.I
  have hdR : HasDerivAt realCompleted d.re t := hdC.real_of_complex
  have hdC' : HasDerivAt (fun y : ℝ => completedRiemannZeta (critical y)) d t := hdC.comp_ofReal
  have heq : (fun y : ℝ => (realCompleted y : ℂ)) =
      (fun y : ℝ => completedRiemannZeta (critical y)) := by
    funext y
    exact Complex.ext (by simp [realCompleted]) (by simp [completed_im])
  have hdC'' : HasDerivAt (fun y : ℝ => completedRiemannZeta (critical y)) (d.re : ℂ) t := by
    rw [← heq]
    exact hdR.ofReal_comp
  have he : (d.re : ℂ) = d := hdC''.deriv.symm.trans hdC'.deriv
  refine ⟨d.re, ?_, hdR⟩
  intro h
  have hzero : d = 0 := by rw [← he, h, Complex.ofReal_zero]
  exact (mul_ne_zero hd Complex.I_ne_zero) hzero

private theorem opposite_near {f : ℝ → ℝ} {t d : ℝ}
    (hf : HasDerivAt f d t) (hz : f t = 0) (hd : d ≠ 0) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), f (t - e) * f (t + e) < 0 := by
  have hright : Tendsto (fun e : ℝ => (e⁻¹ * f (t + e))) (𝓝[>] 0) (𝓝 d) := by
    simpa only [hz, sub_zero, smul_eq_mul] using hf.tendsto_slope_zero_right
  have hleft : Tendsto (fun e : ℝ => ((-e)⁻¹ * f (t - e))) (𝓝[>] 0) (𝓝 d) := by
    have hn : Tendsto (fun e : ℝ => -e) (𝓝[>] (0 : ℝ)) (𝓝[<] 0) := by
      simpa using (tendsto_neg_nhdsGT_neg (a := (0 : ℝ)))
    simpa only [Function.comp_def, hz, sub_eq_add_neg, neg_zero, add_zero, smul_eq_mul]
      using hf.tendsto_slope_zero_left.comp hn
  have hprod := (hleft.mul hright).eventually (Ioi_mem_nhds (mul_self_pos.mpr hd))
  have hpos : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e := self_mem_nhdsWithin
  filter_upwards [hpos, hprod] with e he hp
  change 0 < ((-e)⁻¹ * f (t - e)) * (e⁻¹ * f (t + e)) at hp
  calc
    f (t - e) * f (t + e) =
      ((-e) * e) * (((-e)⁻¹ * f (t - e)) * (e⁻¹ * f (t + e))) := by
        field_simp [he.ne']
        <;> ring
    _ < 0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos he) he) hp

theorem crossing : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro t
  change riemannZeta (critical t) = 0 → deriv riemannZeta (critical t) ≠ 0 →
    ∀ᶠ e in 𝓝[>] (0 : ℝ), hardy (t - e) * hardy (t + e) < 0
  intro hz hd
  obtain ⟨d, hdn, hf⟩ := completed_real_derivative (completed_deriv_ne hz hd)
  have hzero : realCompleted t = 0 := by
    unfold realCompleted
    rw [completed_eq_mul (by rw [critical_re]; norm_num), hz, zero_mul, Complex.zero_re]
  filter_upwards [opposite_near hf hzero hdn] with e he
  rw [hardy_eq, hardy_eq, div_mul_div_comm]
  exact div_neg_of_neg_of_pos he (mul_pos
    (norm_pos_iff.mpr (gamma_ne _)) (norm_pos_iff.mpr (gamma_ne _)))

end OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 :=
  OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2.crossing
