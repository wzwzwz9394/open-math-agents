import OMAReductions.R_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open Filter Real
open scoped Topology

theorem OMA.solution : OMA.R_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro k hk
  let M : ℕ → ℝ := fun m => (m : ℝ) ^ ((1 : ℝ) / (k : ℝ))
  let L : ℕ → ℝ := fun m => Real.log (m : ℝ)
  let D : ℕ → ℝ := fun m => Real.sqrt (Real.log (L m))
  let X : ℕ → ℝ := fun m => M m * L m / D m
  change Tendsto (fun m : ℕ => (Nat.primeCounting ⌊X m⌋₊ : ℝ) / M m) atTop (𝓝 0)
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hL : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hD : Tendsto D atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp hL)
  have hInv : Tendsto (fun m => (2 * (k : ℝ) * Real.log 4) / D m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hD
  have hlogdiv : Tendsto (fun m => L m / M m) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop (one_div_pos.mpr hk')).tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop
  have hsqrt : Tendsto (fun m => Real.sqrt (L m / M m)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hlogdiv
  refine squeeze_zero' (Filter.Eventually.of_forall fun m => by
    exact div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) ?_
    (by simpa only [add_zero] using hInv.add hsqrt)
  filter_upwards [eventually_ge_atTop (2 : ℕ), hL.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp hL).eventually_ge_atTop 1] with m hm hl hll
  have hm' : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hm1 : 1 < M m := Real.one_lt_rpow hm' (one_div_pos.mpr hk')
  have hm0 : 0 < M m := zero_lt_one.trans hm1
  have hd1 : 1 ≤ D m := Real.one_le_sqrt.mpr hll
  have hd0 : 0 < D m := zero_lt_one.trans_le hd1
  have hdl : D m ≤ L m :=
    (Real.sqrt_le_self_iff.mpr (Or.inr hll)).trans (Real.log_le_self (by linarith))
  have hmx : M m ≤ X m := by
    change M m ≤ M m * L m / D m
    rw [le_div_iff₀ hd0]
    exact mul_le_mul_of_nonneg_left hdl hm0.le
  have hx1 : 1 < X m := hm1.trans_le hmx
  have hx0 : 0 < X m := zero_lt_one.trans hx1
  have hlogm : Real.log (M m) = L m / (k : ℝ) := by
    dsimp [M, L]
    rw [Real.log_rpow (by positivity)]
    ring
  have hlogx : L m / (2 * (k : ℝ)) ≤ Real.log (Real.sqrt (X m)) := by
    rw [Real.log_sqrt hx0.le]
    have h := Real.log_le_log hm0 hmx
    rw [hlogm] at h
    calc
      _ = (L m / (k : ℝ)) / 2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right h (by norm_num)
  have hpos : 0 < L m / (2 * (k : ℝ)) := div_pos (by linarith) (by positivity)
  have hpart1 : Real.log 4 * X m / Real.log (Real.sqrt (X m)) / M m ≤
      2 * (k : ℝ) * Real.log 4 / D m := by
    have h := div_le_div_of_nonneg_left
      (mul_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)) hx0.le) hpos hlogx
    calc
      _ ≤ (Real.log 4 * X m / (L m / (2 * (k : ℝ)))) / M m :=
        div_le_div_of_nonneg_right h hm0.le
      _ = _ := by
        dsimp only [X]
        field_simp [hd0.ne', hm0.ne', hk'.ne', show L m ≠ 0 by linarith] <;> ring
  have hpart2 : Real.sqrt (X m) / M m ≤ Real.sqrt (L m / M m) := by
    have hXL : X m ≤ M m * L m := div_le_self (mul_nonneg hm0.le (by linarith)) hd1
    have hh : X m / (M m) ^ 2 ≤ L m / M m := by
      apply (div_le_iff₀ (sq_pos_of_pos hm0)).2
      calc
        _ ≤ M m * L m := hXL
        _ = _ := by field_simp
    have hrew : Real.sqrt (X m) / M m = Real.sqrt (X m / (M m) ^ 2) := by
      rw [Real.sqrt_div hx0.le, Real.sqrt_sq hm0.le]
    rw [hrew]
    exact Real.sqrt_le_sqrt hh
  have hpi := div_le_div_of_nonneg_right (Chebyshev.pi_le_log4_mul_div hx1) hm0.le
  rw [add_div] at hpi
  exact hpi.trans (add_le_add hpart1 hpart2)
