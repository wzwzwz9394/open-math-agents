import OMAReductions.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace PhaseLog

private def scale : ℕ := 10 ^ 200 * 10 ^ 200 * 10 ^ 200 * 10 ^ 105
private def fine : ℕ := scale * 1000000
private theorem mul_num_cast (x : ℕ) : ((x*1000000 : ℕ) : ℝ) = (x : ℝ)*1000000 := by
  push_cast
  norm_num

theorem fine_cast : (fine : ℝ) = (scale : ℝ)*1000000 := mul_num_cast scale
private def logLo : ℕ := 0x217e0323d8395d9c2153e89d7c96555c789a7e9e15c8bde4c9964ebf08411ed5aba593f8a3ae68d32750f5cd5e5811d7102f1a98eed6290aaffc392de672f67c42ec616422fd4a3ae839fd2e2482811c323d6efdec67196f322f65e2addc8b7b8b00c990f5572c7860037c61b5d988aefd8dc09635b5543111ab379e2adf973882eeb17ed60e7a4e1e1b6352a382868b6b5817b8cf6751bb7e140648d7768f69f509e3da4538b3330dc147221c9f5f07c3c7ceb3525f74beeb259d42267582f2800c9a693edbe54ea1e146007e3fb54bf381e2e51603017f46fda222a907a2547adb1542da9b92d1269095d077c3e6d2309e65f0b8e6d1db6921b7ec547f07d48bdd99524f2c5ce3e643f7fc6762a4d71d1c4d67e9def3c8a11c1eebac71daf59286d662ef8

end PhaseLog

open Finset Filter MeasureTheory
open scoped Topology Interval


namespace PhaseTail

private noncomputable def moment (f : ℂ → ℂ) : ℝ :=
  (∫ x in (-1/2 : ℝ)..(1/2 : ℝ), (f (x : ℂ)).re) -
  (∫ x in (0 : ℝ)..(1 : ℝ), (f ((x : ℂ) * Complex.I)).re)

private def factors (j : ℕ) (z : ℂ) : ℂ := ∏ i ∈ range j, ((i : ℂ) - z)

private noncomputable def potential (m k : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Ico 1 m, factors j z / ((j : ℂ) * (k.ascFactorial j : ℂ))

private theorem asc_pos {k : ℕ} (hk : 0 < k) (j : ℕ) :
    0 < k.ascFactorial j :=
  (Nat.pow_pos hk).trans_le (Nat.pow_succ_le_ascFactorial k j)

private theorem asc_ne {k : ℕ} (hk : 0 < k) (j : ℕ) :
    (k.ascFactorial j : ℂ) ≠ 0 := by exact_mod_cast (asc_pos hk j).ne'

private theorem factors_bound (j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖factors j z‖ ≤ (j.factorial : ℝ) := by
  induction j with
  | zero => simp [factors]
  | succ j ih =>
    rw [factors, prod_range_succ, ← factors, norm_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have ht := norm_sub_le (j : ℂ) z
    rw [Complex.norm_natCast] at ht
    simpa [mul_comm] using mul_le_mul ih (ht.trans (add_le_add_right hz _))
      (norm_nonneg _) (by positivity : 0 ≤ (j.factorial : ℝ))

private theorem geometric (m : ℕ) {k : ℕ} (hk : 0 < k) {z : ℂ}
    (hz : (k : ℂ) + z ≠ 0) :
    ((k : ℂ) + z)⁻¹ =
      (∑ j ∈ range m, factors j z / (k.ascFactorial (j+1) : ℂ)) +
      (factors m z / (k.ascFactorial m : ℂ)) / ((k : ℂ) + z) := by
  induction m with
  | zero => simp [factors]
  | succ m ih =>
    have hf : factors (m+1) z = factors m z * ((m : ℂ) - z) :=
      prod_range_succ _ _
    rw [sum_range_succ, Nat.ascFactorial_succ (k := m), hf]
    rw [ih]
    have hd : (k : ℂ) + (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : k + m ≠ 0)
    simp only [Nat.cast_mul, Nat.cast_add]
    push_cast
    field_simp [asc_ne hk, hz, hd]
    <;> ring

private theorem asc_step {k j : ℕ} (hk : 0 < k) (hj : 0 < j) :
    ((j : ℂ) * (k.ascFactorial j : ℂ))⁻¹ -
      ((j : ℂ) * ((k+1).ascFactorial j : ℂ))⁻¹ =
      (k.ascFactorial (j+1) : ℂ)⁻¹ := by
  have hs : (k : ℂ) * ((k+1).ascFactorial j : ℂ) =
      ((k : ℂ) + j) * (k.ascFactorial j : ℂ) := by
    exact_mod_cast Nat.succ_ascFactorial k j
  rw [Nat.ascFactorial_succ]
  push_cast
  field_simp [asc_ne hk, asc_ne (show 0 < k+1 by omega), (by exact_mod_cast hk.ne' : (k : ℂ) ≠ 0),
    (by exact_mod_cast hj.ne' : (j : ℂ) ≠ 0),
    (by exact_mod_cast (by omega : k + j ≠ 0) : (k : ℂ) + j ≠ 0)]
  linear_combination hs

private theorem potential_step (m : ℕ) (hm : 0 < m) {k : ℕ} (hk : 0 < k) {z : ℂ}
    (hz : (k : ℂ) + z ≠ 0) :
    ((k : ℂ) + z)⁻¹ - (k : ℂ)⁻¹ -
      (potential m k z - potential m (k+1) z) =
      (factors m z / (k.ascFactorial m : ℂ)) / ((k : ℂ) + z) := by
  rw [geometric m hk hz]
  have hr : insert 0 (Ico 1 m) = range m := by
    ext i
    simp only [mem_insert, mem_Ico, mem_range]
    omega
  rw [← hr, sum_insert (by simp), show factors 0 z / (k.ascFactorial (0+1) : ℂ) =
      (k : ℂ)⁻¹ by simp [factors, Nat.ascFactorial_succ] ]
  unfold potential
  rw [← sum_sub_distrib]
  have ht : ∑ j ∈ Ico 1 m, (factors j z / ((j : ℂ) * (k.ascFactorial j : ℂ)) -
      factors j z / ((j : ℂ) * ((k+1).ascFactorial j : ℂ))) =
      ∑ j ∈ Ico 1 m, factors j z / (k.ascFactorial (j+1) : ℂ) := by
    apply sum_congr rfl
    intro j hj
    simp only [div_eq_mul_inv, ← mul_sub, asc_step hk (mem_Ico.mp hj).1]
  rw [ht]
  ring

private theorem inverse_bound {k : ℕ} (hk : 2 ≤ k) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 < ‖(k : ℂ) + z‖ ∧ (k : ℝ) / 2 ≤ ‖(k : ℂ) + z‖ := by
  have ht : ‖(k : ℂ)‖ ≤ ‖(k : ℂ) + z‖ + ‖z‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le ((k : ℂ) + z) z
  rw [Complex.norm_natCast] at ht
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  constructor <;> linarith

private theorem remainder_bound (m : ℕ) (hm : 0 < m) {k : ℕ} (hk : 2 ≤ k)
    (hmk : m ≤ k) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖((k : ℂ) + z)⁻¹ - (k : ℂ)⁻¹ -
      (potential m k z - potential m (k+1) z)‖ ≤
    4 * (m.factorial : ℝ) / (k.ascFactorial (m+1) : ℝ) := by
  obtain ⟨hp, hb⟩ := inverse_bound hk hz
  rw [potential_step m hm (by omega) (norm_pos_iff.mp hp), norm_div, norm_div, Complex.norm_natCast]
  have ha : 0 < (k.ascFactorial m : ℝ) := by exact_mod_cast asc_pos (by omega : 0 < k) m
  have hmkR : (m : ℝ) ≤ k := by exact_mod_cast hmk
  rw [Nat.ascFactorial_succ, Nat.cast_mul, Nat.cast_add, div_div]
  have hden : 0 < ((k : ℝ) + m) * (k.ascFactorial m : ℝ) := by positivity
  calc
    _ ≤ (m.factorial : ℝ) / ((k.ascFactorial m : ℝ) * ‖(k : ℂ) + z‖) :=
      div_le_div_of_nonneg_right (factors_bound m hz) (by positivity)
    _ ≤ _ := by
      apply (div_le_div_iff₀ (mul_pos ha hp) hden).2
      have h := mul_le_mul_of_nonneg_right (show (k : ℝ) + m ≤ 4 * ‖(k : ℂ) + z‖ by
        linarith only [hmkR, hb]) (show 0 ≤ (m.factorial : ℝ) * (k.ascFactorial m : ℝ) by positivity)
      nlinarith only [h]

private def momentIntegrable (f : ℂ → ℂ) : Prop :=
  IntervalIntegrable (fun x : ℝ => (f (x : ℂ)).re) volume (-1/2 : ℝ) (1/2 : ℝ) ∧
  IntervalIntegrable (fun x : ℝ => (f ((x : ℂ) * Complex.I)).re) volume 0 1

private theorem momentIntegrable_continuous {f : ℂ → ℂ} (hf : Continuous f) :
    momentIntegrable f := by
  constructor
  · exact (Complex.continuous_re.comp (hf.comp Complex.continuous_ofReal)).intervalIntegrable _ _
  · exact (Complex.continuous_re.comp (hf.comp (Complex.continuous_ofReal.mul continuous_const))).intervalIntegrable _ _

private theorem momentIntegrable_sub {f g : ℂ → ℂ} (hf : momentIntegrable f) (hg : momentIntegrable g) :
    momentIntegrable (fun z => f z - g z) := by
  constructor
  · simpa only [Complex.sub_re] using hf.1.sub hg.1
  · simpa only [Complex.sub_re] using hf.2.sub hg.2

private theorem moment_sub {f g : ℂ → ℂ} (hf : momentIntegrable f) (hg : momentIntegrable g) :
    moment (fun z => f z - g z) = moment f - moment g := by
  unfold moment
  simp only [Complex.sub_re, intervalIntegral.integral_sub hf.1 hg.1,
    intervalIntegral.integral_sub hf.2 hg.2]
  ring

private theorem moment_const (z : ℂ) : moment (fun _ => z) = 0 := by
  norm_num [moment, intervalIntegral.integral_const]

private theorem moment_bound {f : ℂ → ℂ} {E : ℝ} (h : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖f z‖ ≤ E) :
    |moment f| ≤ 2 * E := by
  have left : |∫ x in (-1/2 : ℝ)..(1/2 : ℝ), (f (x : ℂ)).re| ≤ E := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x : ℝ => (f (x : ℂ)).re) (a := -1/2) (b := 1/2) (C := E) (by
        intro x hx
        have hx' : x ∈ Set.Ioc (-1/2 : ℝ) (1/2 : ℝ) := by
          rwa [Set.uIoc_of_le (by norm_num : (-1/2 : ℝ) ≤ 1/2)] at hx
        rw [Real.norm_eq_abs]
        apply (Complex.abs_re_le_norm _).trans
        apply h
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith only [hx'.1, hx'.2])
    norm_num [Real.norm_eq_abs] at hb ⊢
    exact hb
  have right : |∫ x in (0 : ℝ)..(1 : ℝ), (f ((x : ℂ) * Complex.I)).re| ≤ E := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x : ℝ => (f ((x : ℂ) * Complex.I)).re) (a := 0) (b := 1) (C := E) (by
        intro x hx
        obtain ⟨hx₀, hx₁⟩ := Set.mem_Ioc.mp
          (by simpa only [Set.uIoc_of_le zero_le_one] using hx : x ∈ Set.Ioc (0 : ℝ) 1)
        rw [Real.norm_eq_abs]
        apply (Complex.abs_re_le_norm _).trans
        apply h
        simpa only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
          abs_of_nonneg hx₀.le] using hx₁)
    simpa [Real.norm_eq_abs] using hb
  exact (abs_sub _ _).trans (by linarith only [left, right])

private noncomputable def defect (x : ℝ) : ℝ :=
  Real.log (1 + x/2) - Real.log (1 - x/2) - Real.arctan x

private theorem inverse_real (k : ℕ) (x : ℝ) :
    (((k : ℂ) + (x : ℂ))⁻¹).re = 1 / ((k : ℝ) + x) := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]

private theorem inverse_imag (k : ℕ) (x : ℝ) :
    (((k : ℂ) + (x : ℂ)*Complex.I)⁻¹).re = (k : ℝ) / ((k : ℝ)^2 + x^2) := by
  rw [Complex.inv_re, Complex.normSq_apply]
  simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, pow_two]

private theorem integrable_inverse {k : ℕ} (hk : 2 ≤ k) :
    momentIntegrable (fun z => ((k : ℂ) + z)⁻¹) := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  constructor
  · simp_rw [inverse_real]
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.div (continuous_const.add continuous_id).continuousOn
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (-1/2 : ℝ) ≤ 1/2)] at hx
    change (k : ℝ) + x ≠ 0
    exact ne_of_gt (by linarith only [hkR, hx.1])
  · simp_rw [inverse_imag]
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.div (by fun_prop)
    intro x _
    have : 0 < (k : ℝ) := by linarith
    positivity

private theorem moment_inverse {k : ℕ} (hk : 2 ≤ k) :
    moment (fun z => ((k : ℂ) + z)⁻¹) = defect (1/(k : ℝ)) := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (k : ℝ) := by linarith
  unfold moment defect
  simp_rw [inverse_real, inverse_imag]
  have hr : (∫ x in (-1/2 : ℝ)..(1/2 : ℝ), 1/((k : ℝ)+x)) =
      Real.log ((k : ℝ)+1/2) - Real.log ((k : ℝ)-1/2) := by
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => Real.log ((k : ℝ)+x)) (f' := fun x => 1/((k : ℝ)+x))
      (a := (-1/2 : ℝ)) (b := 1/2) (by
        intro x hx
        rw [Set.uIcc_of_le (by norm_num : (-1/2 : ℝ) ≤ 1/2)] at hx
        have hd : 0 < (k : ℝ) + x := by linarith only [hkR, hx.1]
        simpa [one_div] using ((hasDerivAt_id x).const_add (k : ℝ)).log hd.ne')
      (by simpa only [inverse_real] using (integrable_inverse hk).1)
    simpa only [neg_div, ← sub_eq_add_neg] using hh
  have hi : (∫ x in (0 : ℝ)..(1 : ℝ), (k : ℝ)/((k : ℝ)^2+x^2)) =
      Real.arctan (1/(k : ℝ)) := by
    have he (x : ℝ) : (k : ℝ)/((k : ℝ)^2+x^2) =
        (1/(k : ℝ)) * (1/(1+(x/(k : ℝ))^2)) := by
      have hn : 0 < (k : ℝ)^2+x^2 := by positivity
      have hn' : 0 < 1+(x/(k : ℝ))^2 := by positivity
      field_simp [hp.ne', hn.ne', hn'.ne']
      <;> ring
    simp_rw [he]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_div (fun y : ℝ => 1/(1+y^2)) hp.ne', smul_eq_mul,
      zero_div, integral_one_div_one_add_sq, Real.arctan_zero, sub_zero]
    field_simp
  rw [hr, hi]
  have h₁ : (k : ℝ)+1/2 = k * (1+1/(k : ℝ)/2) := by field_simp
  have h₂ : (k : ℝ)-1/2 = k * (1-1/(k : ℝ)/2) := by field_simp
  have hn : 0 < 1-1/(k : ℝ)/2 := by
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hkR
    linarith
  rw [h₁, h₂, Real.log_mul hp.ne' (by positivity), Real.log_mul hp.ne' hn.ne']
  ring

private theorem potential_continuous (m k : ℕ) : Continuous (potential m k) := by
  unfold potential factors
  fun_prop

private theorem step_moment (m : ℕ) (hm : 0 < m) {k : ℕ} (hk : 2 ≤ k) (hmk : m ≤ k) :
    |defect (1/(k : ℝ)) - (moment (potential m k) - moment (potential m (k+1)))| ≤
    8 * (m.factorial : ℝ) / (k.ascFactorial (m+1) : ℝ) := by
  have ha := integrable_inverse hk
  have hc := momentIntegrable_continuous (continuous_const (y := ((k : ℂ)⁻¹)))
  have hp := momentIntegrable_continuous (potential_continuous m k)
  have hq := momentIntegrable_continuous (potential_continuous m (k+1))
  have hh := moment_bound (fun _ hz => remainder_bound m hm hk hmk hz)
  rw [moment_sub (momentIntegrable_sub ha hc) (momentIntegrable_sub hp hq), moment_sub ha hc,
      moment_sub hp hq, moment_const, sub_zero, moment_inverse hk] at hh
  convert hh using 1 <;> ring


private theorem potential_bound (m : ℕ) {k : ℕ} (hk : 0 < k) :
    |moment (potential m k)| ≤ 2*(∑ j ∈ Ico 1 m, (j.factorial : ℝ))/(k : ℝ) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkP : (0 : ℝ) < k := by positivity
  have h := moment_bound (f := potential m k)
    (E := (∑ j ∈ Ico 1 m, (j.factorial : ℝ))/(k : ℝ)) (by
      intro z hz
      unfold potential
      refine (norm_sum_le _ _).trans ?_
      rw [sum_div]
      apply sum_le_sum
      intro j hj
      have hj1 := (mem_Ico.mp hj).1
      have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj1
      have hkj : k ≤ k.ascFactorial j := by
        exact (by simpa using Nat.pow_le_pow_right hk hj1 : k ≤ k^j).trans
          (Nat.pow_succ_le_ascFactorial k j)
      have hkjR : (k : ℝ) ≤ k.ascFactorial j := by exact_mod_cast hkj
      rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      have hmul : (k.ascFactorial j : ℝ) ≤ (j : ℝ)*(k.ascFactorial j : ℝ) :=
        le_mul_of_one_le_left (by positivity) hjR
      exact div_le_div₀ (by positivity) (factors_bound j hz) hkP (hkjR.trans hmul))
  simpa only [← mul_div_assoc] using h

private theorem potential_limit (m k : ℕ) (hk : 0 < k) :
    Tendsto (fun r : ℕ => moment (potential m (k+r))) atTop (𝓝 0) := by
  have hkInf : Tendsto (fun r : ℕ => ((k+r : ℕ) : ℝ)) atTop atTop := by
    have hh : Tendsto (fun r : ℕ => ((r+k : ℕ) : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat k)
    simpa only [Nat.add_comm] using hh
  have hlim : Tendsto (fun r : ℕ => 2*(∑ j ∈ Ico 1 m, (j.factorial : ℝ))/((k+r : ℕ) : ℝ))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hkInf
  have hneg := hlim.neg
  rw [neg_zero] at hneg
  exact hneg.squeeze hlim (fun r => (abs_le.mp (potential_bound m (by omega : 0 < k+r))).1)
    (fun r => (abs_le.mp (potential_bound m (by omega : 0 < k+r))).2)

private theorem asc_step_real {k j : ℕ} (hk : 0 < k) (hj : 0 < j) :
    ((j : ℝ) * (k.ascFactorial j : ℝ))⁻¹ -
      ((j : ℝ) * ((k+1).ascFactorial j : ℝ))⁻¹ =
      (k.ascFactorial (j+1) : ℝ)⁻¹ := by
  have h := congrArg Complex.re (asc_step hk hj)
  rw [← Complex.ofReal_natCast j, ← Complex.ofReal_natCast (k.ascFactorial j),
    ← Complex.ofReal_natCast ((k+1).ascFactorial j), ← Complex.ofReal_natCast (k.ascFactorial (j+1))] at h
  simpa only [← Complex.ofReal_mul, ← Complex.ofReal_inv, ← Complex.ofReal_sub,
    Complex.ofReal_re] using h

private theorem moment_tail (m k : ℕ) (hm : 0 < m) (hk : 2 ≤ k) (hmk : m ≤ k)
    {T : ℝ} (hT : Tendsto (fun r : ℕ => ∑ i ∈ range r, defect (1/((k+i : ℕ) : ℝ)))
      atTop (𝓝 T)) :
    |T - moment (potential m k)| ≤
      8*(m.factorial : ℝ)/((m : ℝ)*(k.ascFactorial m : ℝ)) := by
  let b (i : ℕ) : ℝ := 8*(m.factorial : ℝ)/((m : ℝ)*((k+i).ascFactorial m : ℝ))
  let p (i : ℕ) : ℝ := moment (potential m (k+i))
  have hs (i : ℕ) : |defect (1/((k+i : ℕ) : ℝ)) - (p i-p (i+1))| ≤ b i-b (i+1) := by
    have he := asc_step_real (k := k+i) (j := m) (by omega) hm
    simp only [div_eq_mul_inv, b, ← mul_sub, ← Nat.add_assoc]
    rw [he]
    exact step_moment m hm (by omega) (by omega)
  have hfin (r : ℕ) :
      |(∑ i ∈ range r, defect (1/((k+i : ℕ) : ℝ))) - (p 0-p r)| ≤ b 0 := by
    rw [← sum_range_sub' p, ← sum_sub_distrib]
    calc
      _ ≤ ∑ i ∈ range r, |defect (1/((k+i : ℕ) : ℝ)) - (p i-p (i+1))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ range r, (b i-b (i+1)) := sum_le_sum fun i _ => hs i
      _ ≤ b 0 := by rw [sum_range_sub']; apply sub_le_self; dsimp [b]; positivity
  have hconst : Tendsto (fun _ : ℕ => p 0) atTop (𝓝 (p 0)) := tendsto_const_nhds
  have hlim := (hT.sub (hconst.sub (potential_limit m k (by omega)))).abs
  simp only [sub_zero] at hlim
  simpa only [p, b, Nat.add_zero] using le_of_tendsto hlim (Eventually.of_forall hfin)

end PhaseTail

namespace PhaseTail

private theorem moment_add {f g : ℂ → ℂ} (hf : momentIntegrable f) (hg : momentIntegrable g) :
    moment (fun z => f z + g z) = moment f + moment g := by
  unfold moment
  simp only [Complex.add_re, intervalIntegral.integral_add hf.1 hg.1,
    intervalIntegral.integral_add hf.2 hg.2]
  ring

private theorem moment_mul (r : ℝ) (f : ℂ → ℂ) :
    moment (fun z => (r : ℂ)*f z) = r*moment f := by
  unfold moment
  simp only [Complex.re_ofReal_mul, intervalIntegral.integral_const_mul, mul_sub]

private theorem moment_sum {s : Finset ℕ} {f : ℕ → ℂ → ℂ}
    (hf : ∀ i ∈ s, momentIntegrable (f i)) :
    moment (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, moment (f i) := by
  unfold moment
  simp only [Complex.re_sum,
    intervalIntegral.integral_finsetSum (fun i hi => (hf i hi).1),
    intervalIntegral.integral_finsetSum (fun i hi => (hf i hi).2), sum_sub_distrib]

private def addHead (c : ℤ) : List ℤ → List ℤ
  | [] => [c]
  | d :: ds => (c+d) :: ds

private def mulLinear (j : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: as => (j*a) :: addHead (-a) (mulLinear j as)

private def coeffs : ℕ → List ℤ
  | 0 => [1]
  | j+1 => mulLinear j (coeffs j)

private def polynomial (z : ℂ) : List ℤ → ℂ
  | [] => 0
  | a :: as => (a : ℂ) + z*polynomial z as

private theorem polynomial_addHead (z : ℂ) (a : ℤ) (cs : List ℤ) :
    polynomial z (addHead a cs) = (a : ℂ) + polynomial z cs := by
  cases cs <;> simp [addHead, polynomial, add_assoc]

private theorem polynomial_mulLinear (z : ℂ) (j : ℤ) (cs : List ℤ) :
    polynomial z (mulLinear j cs) = ((j : ℂ)-z)*polynomial z cs := by
  induction cs with
  | nil => simp [mulLinear, polynomial]
  | cons a as ih =>
    rw [mulLinear, polynomial, polynomial_addHead, ih, polynomial]
    push_cast
    ring

private theorem polynomial_coeffs (z : ℂ) (j : ℕ) :
    polynomial z (coeffs j) = factors j z := by
  induction j with
  | zero => simp [coeffs, polynomial, factors]
  | succ j ih =>
    rw [coeffs, polynomial_mulLinear, ih]
    simp [factors, prod_range_succ, mul_comm]

private theorem length_addHead_of_ne (a : ℤ) {cs : List ℤ} (h : cs ≠ []) :
    (addHead a cs).length = cs.length := by cases cs <;> simp_all [addHead]

private theorem length_mulLinear (i : ℤ) (a : ℤ) (cs : List ℤ) :
    (mulLinear i (a :: cs)).length = (a :: cs).length+1 := by
  induction cs generalizing a with
  | nil => simp [mulLinear, addHead]
  | cons c cs ih =>
    rw [mulLinear, List.length_cons, length_addHead_of_ne _ (by simp [mulLinear]), ih]
    simp [Nat.add_assoc]

private theorem length_coeffs (j : ℕ) : (coeffs j).length = j+1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    cases h : coeffs j with
    | nil => simp [h] at ih
    | cons a cs => rw [coeffs, h, length_mulLinear, ← h, ih]

private theorem polynomial_continuous (cs : List ℤ) : Continuous (fun z => polynomial z cs) := by
  induction cs with
  | nil => exact continuous_const
  | cons a as ih => exact continuous_const.add (continuous_id.mul ih)

private def momentDen : ℕ := 0x1823a725a960faa3fb9799a1f9c990dbba47a3400e9eb6ab1d4d94673052371793839aaae8c851c772068373568d7b09d71243f6209a3ecea52eff442a32536d4cd6935653d5aa10851f0be6f3c89335cd1b4f6a741d9522dc9989bf64e35e4950086ec027661c6ebc03456c430832a6486a4d2dae88c7a048faa3b941192224bc7ed437d82faf12ee92391aab0f371107ff6f7592f060d26f3f6a16a140b891b745fc2b2e4490ac534fe6b77e672f1096915cc2737cb994a5e61c97de74aa920d49554955434f7ac30c445788beed92637f3d9695f9ec78fa89b7245b4aed206f21f8119784fa7e90dd98cd7572fc47ee49bfecabe2bef593ede6a3c7535d47e7f95b9703bdef6a0ae03606033068976e47a7da056a0c55fe4ab5ddf1762aee95f88be8f5f5206fc0b1317f88ecbd770436544e64fd228b97dba9430cada8646124b75f70713df459e2ca8f1ea03e2d9180254b052533f3f2b26540aad11f8f798bbfca2166becf003717e97feea8350d44ff71558a9952b9e83d413706f10eeea351c4b1f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private theorem momentDen_eq : momentDen = (480 : ℕ).factorial * 2^480 := by
  decide +kernel

private theorem denominator_pos : 0 < momentDen := by
  rw [momentDen_eq]
  exact Nat.mul_pos (Nat.factorial_pos _) (pow_pos (by decide) _)

private def weight (i : ℕ) : ℤ :=
  if i%2=0 then
    (momentDen/((i+1)*2^i) : ℕ) - (-1 : ℤ)^(i/2)*(momentDen/(i+1) : ℕ)
  else 0

set_option maxRecDepth 4096 in
private theorem weight_spec {i : ℕ} (hi : i < 480) :
    (weight i : ℝ)/(momentDen : ℝ) =
      if i%2=0 then 1/(((i : ℝ)+1)*2^i)-(-1 : ℝ)^(i/2)/((i : ℝ)+1) else 0 := by
  have h₁ : i+1 ∣ (480 : ℕ).factorial := Nat.dvd_factorial (by omega) (by omega)
  have h₂ : 2^i ∣ (2 : ℕ)^480 := pow_dvd_pow _ hi.le
  have h₃ : (i+1)*2^i ∣ momentDen := by rw [momentDen_eq]; exact Nat.mul_dvd_mul h₁ h₂
  have h₄ : i+1 ∣ momentDen := by rw [momentDen_eq]; exact h₁.trans (Nat.dvd_mul_right _ _)
  have cast_div (d : ℕ) (hd : 0 < d) (hh : d ∣ momentDen) :
      ((momentDen/d : ℕ) : ℝ) = (momentDen : ℝ)/d := by
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    apply (eq_div_iff hdR.ne').mpr
    exact_mod_cast Nat.div_mul_cancel hh
  have hp : (momentDen : ℝ) ≠ 0 := by exact_mod_cast denominator_pos.ne'
  by_cases h : i%2=0
  · have hc₃ := cast_div _ (by positivity : 0 < (i+1)*2^i) h₃
    have hc₄ := cast_div _ (by positivity : 0 < i+1) h₄
    simp only [weight, if_pos h, Int.cast_sub, Int.cast_natCast, Int.cast_mul,
      Int.cast_pow, Int.cast_neg, Int.cast_one, hc₃, hc₄, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
    generalize (momentDen : ℝ) = D at hp ⊢
    have hi' : (i : ℝ)+1 ≠ 0 := by positivity
    field_simp [hp, hi']
  · simp only [weight, if_neg h, Int.cast_zero, zero_div]

private theorem moment_power (i : ℕ) :
    moment (fun z => z^i) =
      if i%2=0 then 1/(((i : ℝ)+1)*2^i)-(-1 : ℝ)^(i/2)/((i : ℝ)+1) else 0 := by
  have hl (x : ℝ) : (((x : ℂ)^i).re) = x^i := by simp [← Complex.ofReal_pow]
  have hr (x : ℝ) : ((((x : ℂ)*Complex.I)^i).re) = x^i*(Complex.I^i).re := by
    rw [mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  unfold moment
  simp_rw [hl, hr, mul_comm _ (Complex.I^i).re]
  rw [intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  have hz : (0:ℝ)^(i+1) = 0 := zero_pow (by omega)
  rw [hz, one_pow, sub_zero]
  obtain ⟨j, h | h⟩ : ∃ j : ℕ, i = 2*j ∨ i = 2*j+1 := ⟨i/2, by omega⟩
  · have hmod : i%2=0 := by omega
    have hdiv : i/2=j := by omega
    have he : (Complex.I^i).re = (-1 : ℝ)^j := by
      rw [h, pow_mul, Complex.I_sq]
      rw [← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_pow,
        Complex.ofReal_re]
    have hos : Odd (i+1) := ⟨j, by omega⟩
    rw [if_pos hmod, hdiv, he, show (-1/2:ℝ) = -(1/2) by ring, hos.neg_pow, sub_neg_eq_add]
    simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow, pow_succ, one_mul]
    ring
  · have hmod : i%2≠0 := by omega
    have he : (Complex.I^i).re = 0 := by
      rw [h, pow_succ, pow_mul, Complex.I_sq]
      rw [← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_pow,
        Complex.re_ofReal_mul, Complex.I_re, mul_zero]
    have hes : Even (i+1) := ⟨j+1, by omega⟩
    rw [if_neg hmod, he, zero_mul, sub_zero, show (-1/2:ℝ) = -(1/2) by ring, hes.neg_pow, sub_self, zero_div]

private def evalMoment (i : ℕ) : List ℤ → ℤ
  | [] => 0
  | a :: as => a * weight i + evalMoment (i+1) as

set_option maxRecDepth 4096 in
private theorem evalMoment_spec (i : ℕ) (cs : List ℤ) (hi : i+cs.length ≤ 480) :
    (evalMoment i cs : ℝ)/(momentDen : ℝ) = moment (fun z => z^i*polynomial z cs) := by
  induction cs generalizing i with
  | nil => simp only [evalMoment, Int.cast_zero, zero_div, polynomial, mul_zero, moment_const]
  | cons a as ih =>
    have hc : i+1+as.length ≤ 480 := by simp only [List.length_cons] at hi; omega
    have hsplit (z : ℂ) : z^i*polynomial z (a::as) =
        (a : ℂ)*z^i + z^(i+1)*polynomial z as := by rw [polynomial, pow_succ]; ring
    simp_rw [hsplit]
    have hp : Continuous (fun z : ℂ => (a : ℂ)*z^i) := by fun_prop
    have hq : Continuous (fun z : ℂ => z^(i+1)*polynomial z as) :=
      (continuous_id.pow _).mul (polynomial_continuous _)
    rw [moment_add (momentIntegrable_continuous hp) (momentIntegrable_continuous hq),
      ← Complex.ofReal_intCast, moment_mul, ← ih _ hc, evalMoment]
    push_cast
    have hweight := weight_spec (i := i) (by omega)
    rw [← moment_power] at hweight
    rw [← hweight]
    ring

private theorem moment_potential (m k : ℕ) (hm : m ≤ 480) :
    moment (potential m k) =
      ∑ j ∈ Ico 1 m, (evalMoment 0 (coeffs j) : ℝ)/
        ((momentDen : ℝ)*(j : ℝ)*(k.ascFactorial j : ℝ)) := by
  unfold potential
  have hc (j : ℕ) : Continuous (fun z : ℂ => factors j z / ((j : ℂ)*(k.ascFactorial j : ℂ))) := by
    simp_rw [← polynomial_coeffs]
    exact (polynomial_continuous _).div_const _
  rw [moment_sum (fun j _ => momentIntegrable_continuous (hc j))]
  apply sum_congr rfl
  intro j hj
  have hw := evalMoment_spec 0 (coeffs j) (by rw [length_coeffs]; have := (mem_Ico.mp hj).2; omega)
  simp_rw [pow_zero, one_mul, polynomial_coeffs] at hw
  have he (z : ℂ) : factors j z / ((j : ℂ)*(k.ascFactorial j : ℂ)) =
      ((((j : ℝ)*(k.ascFactorial j : ℝ))⁻¹ : ℝ) : ℂ)*factors j z := by
    rw [Complex.ofReal_inv, Complex.ofReal_mul]
    push_cast
    rw [div_eq_mul_inv, mul_comm]
  simp_rw [he]
  rw [moment_mul, ← hw]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end PhaseTail

namespace PhaseTail

private def mterm (j : ℕ) (cs : List ℤ) : ℤ :=
  (PhaseLog.fine : ℤ) * evalMoment 0 cs / (momentDen*j*(5501 : ℕ).ascFactorial j : ℕ)

private def loop : ℕ → ℕ → List ℤ → ℤ
  | 0, _, _ => 0
  | n+1, j, cs => mterm j cs + loop n (j+1) (mulLinear j cs)

private def mchunk (j n : ℕ) : ℤ := loop n j (coeffs j)

private theorem mchunk_succ (j n : ℕ) :
    mchunk j (n+1) = mterm j (coeffs j) + mchunk (j+1) n := rfl

theorem mchunk_add (j m n : ℕ) :
    mchunk j (m+n) = mchunk j m + mchunk (j+m) n := by
  induction m generalizing j with
  | zero => simp only [Nat.zero_add, Nat.add_zero, mchunk, loop, zero_add]
  | succ m ih =>
    rw [Nat.succ_add, mchunk_succ, mchunk_succ, ih]
    rw [show j+1+m = j+(m+1) by omega, add_assoc]

private theorem int_floor_bounds {a b : ℤ} (hb : 0 < b) :
    ((a/b : ℤ) : ℝ) ≤ (a : ℝ)/b ∧ (a : ℝ)/b ≤ ((a/b : ℤ) : ℝ)+1 := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  constructor
  · apply (le_div_iff₀ hbR).mpr
    exact_mod_cast Int.ediv_mul_le a hb.ne'
  · apply (div_le_iff₀ hbR).mpr
    have h₁ := Int.emod_lt_of_pos a hb
    have h₂ := Int.emod_add_ediv_mul a b
    have h₃ : a ≤ (a/b+1)*b := by nlinarith only [h₁, h₂]
    exact_mod_cast h₃

private noncomputable def realTerm (j : ℕ) : ℝ :=
  (PhaseLog.fine : ℝ) * ((evalMoment 0 (coeffs j) : ℝ)/
    ((momentDen : ℝ)*(j : ℝ)*((5501 : ℕ).ascFactorial j : ℝ)))

private theorem mterm_bounds (j : ℕ) (hj : 0 < j) :
    (mterm j (coeffs j) : ℝ) ≤ realTerm j ∧
      realTerm j ≤ (mterm j (coeffs j) : ℝ)+1 := by
  let b : ℕ := momentDen*j*(5501 : ℕ).ascFactorial j
  have hb : 0 < b := Nat.mul_pos (Nat.mul_pos denominator_pos hj) (asc_pos (by decide) _)
  have h := int_floor_bounds (a := (PhaseLog.fine : ℤ)*evalMoment 0 (coeffs j))
    (b := (b : ℤ)) (by exact_mod_cast hb)
  simp only [Int.cast_mul, Int.cast_natCast] at h
  have he : (((PhaseLog.fine : ℝ) * (evalMoment 0 (coeffs j) : ℝ)) / (b : ℝ)) = realTerm j := by
    unfold b realTerm
    push_cast
    ring
  rw [he] at h
  exact h

private theorem mchunk_bounds (j n : ℕ) (hj : 0 < j) :
    (mchunk j n : ℝ) ≤ ∑ i ∈ Ico j (j+n), realTerm i ∧
      (∑ i ∈ Ico j (j+n), realTerm i) ≤ (mchunk j n : ℝ)+n := by
  induction n generalizing j with
  | zero => simp only [mchunk, loop, Nat.add_zero, Ico_self, sum_empty, Int.cast_zero, Nat.cast_zero, add_zero, le_refl, and_self]
  | succ n ih =>
    have hset : insert j (Ico (j+1) ((j+1)+n)) = Ico j (j+(n+1)) := by
      ext i
      simp only [mem_insert, mem_Ico]
      omega
    rw [← hset, sum_insert (by simp), mchunk_succ]
    push_cast
    obtain ⟨h₁,h₂⟩ := mterm_bounds j hj
    obtain ⟨hl,hu⟩ := ih (j+1) (by omega)
    constructor <;> linarith only [h₁,h₂,hl,hu]

private def momentLo : ℕ := 0x7301cd5ce3d4506545da20b64b477997024f45356f765f56078b7488857470099a116c46d8f15f39b088132da49a19aefbcfeaaf03e81c35aa9ef912b277ea44f11f9291ac432587cae5454ed93a9551e11410c7a9c7b36d21e37eefdb0a00cb8b84423a0741a151a2a269114919ae1878945a09b51ef87b8aaae6b03a63ca7753329a281bf1a35a58fdb0581d3b5e9c1c6a346677f8e098a76fff3c4462123b177829a0de0cbb2dc983ed54daff993335d18eb2f4a3e18501da88d787bf3971c28f0ce58947340287231a4c9b5e48c67b9bc5d579677e0adbece6e7709ded7f53037036598a6cf11d19e30adf5ee9e910485054667c95431b509a6df3837a55f11fc9239573865c73ba2f84f0add47a308ce41fc3943339c8249d494a4fa14c91b

end PhaseTail

namespace OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
def H1 : Prop :=
  (PhaseLog.logLo : ℝ) ≤ (PhaseLog.scale : ℝ)*Real.log (11001/2) ∧
    (PhaseLog.scale : ℝ)*Real.log (11001/2) ≤ ((PhaseLog.logLo+1 : ℕ) : ℝ)

def H2 : Prop :=
  (1000000 : ℤ)*(PhaseTail.momentLo : ℤ) ≤ PhaseTail.mchunk 1 479 ∧
    PhaseTail.mchunk 1 479 + 479 ≤ (1000000 : ℤ)*((PhaseTail.momentLo : ℤ)+1)

open Finset

set_option maxRecDepth 4096 in
private theorem moment_anchor (hint : H2) :
    (PhaseTail.momentLo : ℝ) ≤ (PhaseLog.scale : ℝ)*PhaseTail.moment (PhaseTail.potential 480 5501) ∧
      (PhaseLog.scale : ℝ)*PhaseTail.moment (PhaseTail.potential 480 5501) ≤ ((PhaseTail.momentLo+1 : ℕ) : ℝ) := by
  obtain ⟨hl, hu⟩ := PhaseTail.mchunk_bounds 1 479 (by decide)
  have he :
      (∑ i ∈ Ico 1 (1+479), PhaseTail.realTerm i) =
        (PhaseLog.fine : ℝ)*PhaseTail.moment (PhaseTail.potential 480 5501) := by
    rw [PhaseTail.moment_potential 480 5501 le_rfl, mul_sum]
    rfl
  rw [he] at hl hu
  have hn₁ : (1000000 : ℤ)*(PhaseTail.momentLo : ℤ) ≤ PhaseTail.mchunk 1 479 := hint.1
  have hn₂ : PhaseTail.mchunk 1 479+479 ≤ (1000000 : ℤ)*((PhaseTail.momentLo : ℤ)+1) := hint.2
  have h₁ : (1000000 : ℝ)*(PhaseTail.momentLo : ℝ) ≤ (PhaseTail.mchunk 1 479 : ℝ) := by exact_mod_cast hn₁
  have h₂ : (PhaseTail.mchunk 1 479 : ℝ)+479 ≤ (1000000 : ℝ)*((PhaseTail.momentLo : ℝ)+1) := by exact_mod_cast hn₂
  rw [PhaseLog.fine_cast] at hl hu
  push_cast at hu ⊢
  constructor <;> linarith only [hl, hu, h₁, h₂]


open Arxiv.«2607.05739»
private lemma log_step {D : ℝ → ℝ} (hd : ∀ x, D x = Real.log (1+x/2) - Real.log (1-x/2) - Real.arctan x) (k : ℕ) :
    Real.arctan (1/((k:ℝ)+1)) + D (1/((k:ℝ)+1)) =
      Real.log ((k:ℝ)+1+1/2) - Real.log ((k:ℝ)+1/2) := by
  have h₁ : 1+(1/((k:ℝ)+1))/2 = ((k:ℝ)+1+1/2)/((k:ℝ)+1) := by
    field_simp
  have h₂ : 1-(1/((k:ℝ)+1))/2 = ((k:ℝ)+1/2)/((k:ℝ)+1) := by
    field_simp
    ring
  rw [hd, h₁, h₂, Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity)]
  ring

private lemma finite_telescope {D : ℝ → ℝ} (hd : ∀ x, D x = Real.log (1+x/2) - Real.log (1-x/2) - Real.arctan x) (n : ℕ) :
    angleSum n + ∑ k ∈ Finset.range n, D (1/((k:ℝ)+1)) =
      Real.log ((n:ℝ)+1/2) - Real.log (1/2) := by
  induction n with
  | zero => simp [angleSum]
  | succ n ih =>
    have h : angleSum (n+1) = angleSum n + Real.arctan (1/((n:ℝ)+1)) := by
      unfold angleSum
      rw [Finset.sum_Icc_succ_top (by omega : 1≤n+1)]
      simp
    rw [h, Finset.sum_range_succ, Nat.cast_succ]
    linarith only [ih, log_step hd n]


private noncomputable def phaseConstant : ℝ :=
  -Real.log (1/2) - ∑' r : ℕ, PhaseTail.defect (1/((r : ℝ)+1))

private theorem defect_partial (r : ℕ) :
    ∑ i ∈ range r, PhaseTail.defect (1/((5501+i : ℕ) : ℝ)) =
      angleSum 5500 - Real.log (11001/2) -
        (angleSum (5500+r) - Real.log (((5500+r : ℕ) : ℝ)+1/2)) := by
  have h₁ := finite_telescope (D := PhaseTail.defect) (fun _ => rfl) 5500
  have h₂ := finite_telescope (D := PhaseTail.defect) (fun _ => rfl) (5500+r)
  rw [sum_range_add] at h₂
  have he (i : ℕ) : ((5500+i : ℕ) : ℝ)+1 = ((5501+i : ℕ) : ℝ) := by
    push_cast
    ring
  simp only [he] at h₂
  rw [show ((5500 : ℕ) : ℝ)+1/2 = 11001/2 by norm_num] at h₁
  linarith only [h₁,h₂]

private theorem centered_limit :
    Tendsto (fun n : ℕ => angleSum n - Real.log ((n : ℝ)+1/2)) atTop (𝓝 phaseConstant) := by
  have h₁ : Tendsto (fun n : ℕ => angleSum n - Real.log (n : ℝ)) atTop (𝓝 phaseConstant) :=
    ArctanPhase.explicit_limit
  have h₂ := (Real.tendsto_log_comp_add_sub_log (1/2)).comp tendsto_natCast_atTop_atTop
  have hh := h₁.sub h₂
  rw [sub_zero] at hh
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_def]
  ring

private theorem tail_anchor :
    |angleSum 5500 - Real.log (11001/2) - phaseConstant -
      PhaseTail.moment (PhaseTail.potential 480 5501)| ≤
      8*((480 : ℕ).factorial : ℝ)/((480 : ℝ)*((5501 : ℕ).ascFactorial 480 : ℝ)) := by
  apply PhaseTail.moment_tail 480 5501 (by decide) (by decide) (by decide)
  simp_rw [defect_partial]
  have hcomp : Tendsto (fun r : ℕ => angleSum (5500+r) -
      Real.log (((5500+r : ℕ) : ℝ)+1/2)) atTop (𝓝 phaseConstant) := by
    simpa only [Function.comp_def, Nat.add_comm] using centered_limit.comp (tendsto_add_atTop_nat 5500)
  exact tendsto_const_nhds.sub hcomp

set_option maxRecDepth 4096 in
private theorem tail_error :
    (PhaseLog.scale : ℝ) *
      |angleSum 5500 - Real.log (11001/2) - phaseConstant -
        PhaseTail.moment (PhaseTail.potential 480 5501)| ≤ 1 := by
  have hn : PhaseLog.scale * (8*(480 : ℕ).factorial) ≤ 480*(5501 : ℕ).ascFactorial 480 := by
    decide +kernel
  have hr : (PhaseLog.scale : ℝ) * (8*((480 : ℕ).factorial : ℝ)) ≤
      (480 : ℝ)*((5501 : ℕ).ascFactorial 480 : ℝ) := by exact_mod_cast hn
  have hp : 0 < ((5501 : ℕ).ascFactorial 480 : ℝ) := by
    exact_mod_cast PhaseTail.asc_pos (by decide : 0 < (5501 : ℕ)) 480
  have hb := mul_le_mul_of_nonneg_left tail_anchor (show 0 ≤ (PhaseLog.scale : ℝ) by positivity)
  refine hb.trans ?_
  rw [← mul_div_assoc]
  exact (div_le_one (by positivity)).mpr hr

private def L : ℕ := 0x22aa4d23e34475cfd1ca799d30ec8ecb63897f596bbdc6884a63cb4bf6d954e52036b53a06e12e667e58e049300782296ace16ce63e08dd93b4cc70113feb7171014d9d80283ee5154252d53a535f216dab5ceec7b3841fb091c112da679eed362d86f80be736c8341c4c79d4934d694b56b597cf3841c0aa9b60c259157aab6cc74195b084862edd4afd532da1fd8da147f049c2de6c2c76990a0f9a0952f63f14b8d5ce4fa98dd4aa6886a93ac52e96dfc9941156c733e049ea9b696c4008c750462f254335caae7f45a4af821334bbecee913e2514ef55e9b890961e5a9aea0b7667c895bcb2c1b40251663ea7df06ad5f7db1dcc810d15d4ad99f3b4e4899ac9041c04a4bed8906f48ea257600687616e3ea9fea85d4876136be661401fde0fbf174a31
private def C : ℕ := 0x12c49ff98094ad6cca2409a6e7c18b89fa7872453a5c36e11571d36e70cc186ef1cb137c921594c7e168b4221275d24b604e286793a7a1f8768719d82ecc7881ab08e2eee671184bfa80a9db5ce2babcf3dca9cadbd17c42d24f7ddd6b9e467fccda5243d97fdd0da7fa9e9f0b8e4d46ec3eace453a6dcfe2ebdc0bdbcd2cce0f219d64df074e779aa2ce85dd9fa1f68beb8e4742153ca57383ba1821aea0bdb7df97478849bc095ed8861aad89068ccf35315a8d3b6fcc24d52aef6e73f4c26d388f1752c86a76bccbe047f2be63b32feebd6850b287a09e3668dbdcf12072b53e63ba5bbcc8249b252254cf0cb4135ad8a801549d5edd4636606a83e542471b67f073c45898d114b7ca914a592c0c684cc208857eadec22b0e498f17d89bf042579c2308

set_option maxRecDepth 4096 in
private theorem anchor_to_constant (hlog : H1) (hmoment : H2)
    (ha : (L : ℝ) ≤ (PhaseLog.scale : ℝ)*angleSum 5500 ∧
      (PhaseLog.scale : ℝ)*angleSum 5500 ≤ ((L+672783 : ℕ) : ℝ)) :
    (C : ℝ) ≤ (PhaseLog.scale : ℝ)*phaseConstant ∧
      (PhaseLog.scale : ℝ)*phaseConstant ≤ ((C+696630 : ℕ) : ℝ) := by
  have hx₁ : C + (PhaseLog.logLo+1) + (PhaseTail.momentLo+1) + 1 ≤ L := by decide +kernel
  have hx₂ : L+672783+1 ≤ C+696630+PhaseLog.logLo+PhaseTail.momentLo := by decide +kernel
  have hx₁r : (C : ℝ) + ((PhaseLog.logLo : ℝ)+1) + ((PhaseTail.momentLo : ℝ)+1) + 1 ≤ L := by
    exact_mod_cast hx₁
  have hx₂r : (L : ℝ)+672783+1 ≤ (C : ℝ)+696630+PhaseLog.logLo+PhaseTail.momentLo := by
    exact_mod_cast hx₂
  have ht := tail_error
  rw [← abs_of_nonneg (show 0 ≤ (PhaseLog.scale : ℝ) by positivity), ← abs_mul] at ht
  obtain ⟨htl, htu⟩ := abs_le.mp ht
  obtain ⟨hll, hlu⟩ := hlog
  obtain ⟨hml, hmu⟩ := moment_anchor hmoment
  obtain ⟨hal, hau⟩ := ha
  push_cast at hau hlu hmu ⊢
  constructor <;> linarith only [hal, hau, hll, hlu, hml, hmu, htl, htu, hx₁r, hx₂r]

theorem main : H1 → H2 → OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro hlog hmoment
  exact anchor_to_constant hlog hmoment

end OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
