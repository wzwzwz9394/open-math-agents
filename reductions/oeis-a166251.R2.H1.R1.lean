import OMAReductions.R_oeis_a166251_R2
import Mathlib

/-!
# Two invariances for the gap transform of A166251
Credit: @Zihanbubu. Source: https://oeis.org/A166251
The normalized gap d and transform target are from @teamwong111's R2.
For X = exp(-d) ask separately for reflection symmetry and invariance under
the tent map. Neither determines the uniform law alone: the point mass at
1/2 has reflection symmetry, and the point mass at 0 is tent-invariant.
The two inverse branches halve distances and preserve Lebesgue average
when mixed equally. This gives convergence without assuming a limiting law.
-/

namespace OMA.R_oeis_a166251_R2_H1_R1
open Filter Finset OMA.S_oeis_a166251
open scoped Topology

def H1 : Prop :=
  let p := Nat.nth Nat.Prime
  let x (i : ℕ) := Real.exp (-(((p (i+1) : ℝ) - p i) / Real.log (p i)))
  ∀ f : ℝ → ℝ, Continuous f →
    Tendsto (fun n : ℕ => (∑ i ∈ range n, (f (x i) - f (1 - x i))) / n) atTop (𝓝 0)

def H2 : Prop :=
  let p := Nat.nth Nat.Prime
  let x (i : ℕ) := Real.exp (-(((p (i+1) : ℝ) - p i) / Real.log (p i)))
  ∀ f : ℝ → ℝ, Continuous f →
    Tendsto (fun n : ℕ => (∑ i ∈ range n, (f (x i) - f (1 - |1 - 2 * x i|))) / n)
      atTop (𝓝 0)

lemma average_integral (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x in (0 : ℝ)..1, (f (x / 2) + f (1 - x / 2)) / 2) =
      ∫ x in (0 : ℝ)..1, f x := by
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    ((show Continuous (fun x : ℝ => f (x/2)) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun x : ℝ => f (1-x/2)) by fun_prop).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_comp_div f (by norm_num : (2 : ℝ) ≠ 0),
      intervalIntegral.integral_comp_div (fun y => f (1-y)) (by norm_num : (2 : ℝ) ≠ 0)]
  rw [intervalIntegral.integral_comp_sub_left f 1]
  norm_num [smul_eq_mul]
  have hi := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hf.intervalIntegrable (0:ℝ) (1/2)) (hf.intervalIntegrable (1/2) 1)
  linarith

lemma distribution (x : ℕ → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1)
    (hr : ∀ f : ℝ → ℝ, Continuous f →
      Tendsto (fun n : ℕ => (∑ i ∈ range n, (f (x i) - f (1 - x i))) / n) atTop (𝓝 0))
    (ht : ∀ f : ℝ → ℝ, Continuous f →
      Tendsto (fun n : ℕ => (∑ i ∈ range n, (f (x i) - f (1 - |1 - 2 * x i|))) / n)
        atTop (𝓝 0))
    (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun n : ℕ => (∑ i ∈ range n, f (x i)) / n) atTop
      (𝓝 (∫ y in (0:ℝ)..1, f y)) := by
  let A (g : ℝ → ℝ) (n : ℕ) := (∑ i ∈ range n, g (x i)) / (n:ℝ)
  let P (g : ℝ → ℝ) (y : ℝ) := (g (y/2) + g (1-y/2))/2
  have pc (g : ℝ → ℝ) (hg : Continuous g) : Continuous (P g) := by unfold P; fun_prop
  have approx (g : ℝ → ℝ) (hg : Continuous g) :
      Tendsto (fun n => A g n - A (P g) n) atTop (𝓝 0) := by
    have eq (u : ℝ) :
        P g (1 - |1 - 2*u|) = (g u + g (1-u))/2 := by
      unfold P
      rcases le_total 0 (1-2*u) with h|h
      · rw [abs_of_nonneg h, show (1-(1-2*u))/2 = u by ring]
      · rw [abs_of_nonpos h, show (1- -(1-2*u))/2 = 1-u by ring, sub_sub_cancel, add_comm]
    have lim := ((hr g hg).div_const 2).sub (ht (P g) (pc g hg))
    rw [zero_div, sub_zero] at lim
    refine lim.congr' (Eventually.of_forall fun n => ?_)
    dsimp only [A]
    simp_rw [eq, sum_sub_distrib, ← Finset.sum_div, sum_add_distrib]
    ring
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,δpos,δspec⟩ :=
    Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous
      (s := Set.Icc (0:ℝ) 1) hf.continuousOn) (ε/2) (by positivity)
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).eventually (gt_mem_nhds δpos)).exists
  have aux (j : ℕ) (g : ℝ → ℝ) (hg : Continuous g)
      (osc : ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ v ∈ Set.Icc (0:ℝ) 1,
        |u-v| ≤ (1/2:ℝ)^j → |g u - g v| ≤ ε/2) (b : ℝ) (hb : ε/2 < b) :
      ∀ᶠ n in atTop, |A g n - (∫ y in (0:ℝ)..1, g y)| < b := by
    induction j generalizing g b with
    | zero =>
      let I := ∫ y in (0:ℝ)..1, g y
      have point (i : ℕ) : |g (x i) - I| ≤ ε/2 := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (0:ℝ)) (b := 1) (C := ε/2) (f := fun y => g (x i) - g y) (by
            intro y hy
            rw [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hy
            rw [Real.norm_eq_abs]
            apply osc _ (hx i) _ ⟨hy.1.le, hy.2⟩
            have h1 := (hx i).1
            have h2 := (hx i).2
            rw [pow_zero, abs_le]
            constructor <;> linarith [hy.1, hy.2])
        rw [intervalIntegral.integral_sub (intervalIntegrable_const) (hg.intervalIntegrable _ _),
          intervalIntegral.integral_const] at h
        simpa [I, Real.norm_eq_abs] using h
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
      have ss := (abs_sum_le_sum_abs (fun i => g (x i) - I) (range n)).trans
        (sum_le_sum (fun i (_ : i ∈ range n) => point i))
      rw [sum_sub_distrib, sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul] at ss
      refine lt_of_le_of_lt ?_ hb
      change |(∑ i ∈ range n, g (x i)) / (n:ℝ) - I| ≤ _
      rw [div_sub' hn'.ne', abs_div, abs_of_pos hn', div_le_iff₀ hn']
      simpa only [mul_comm] using ss
    | succ j ih =>
      have small : ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ v ∈ Set.Icc (0:ℝ) 1,
          |u-v| ≤ (1/2:ℝ)^j → |P g u - P g v| ≤ ε/2 := by
        rintro u ⟨hu,hu'⟩ v ⟨hv,hv'⟩ huv
        rw [abs_le] at huv
        have s := osc (u/2) ⟨by linarith, by linarith⟩ (v/2) ⟨by linarith, by linarith⟩
          (by rw [pow_succ, abs_le]; constructor <;> linarith)
        have t := osc (1-u/2) ⟨by linarith, by linarith⟩ (1-v/2) ⟨by linarith, by linarith⟩
          (by rw [pow_succ, abs_le]; constructor <;> linarith)
        unfold P
        rw [abs_le] at s t ⊢
        constructor <;> linarith
      have e := ih (P g) (pc g hg) small ((b + ε/2)/2) (by linarith)
      have diff := Metric.tendsto_nhds.mp (approx g hg) ((b-ε/2)/2) (by linarith)
      filter_upwards [e,diff] with n he hd
      have pi' : (∫ y in (0:ℝ)..1, P g y) = ∫ y in (0:ℝ)..1, g y := average_integral g hg
      rw [pi', abs_lt] at he
      rw [Real.dist_eq, sub_zero, abs_lt] at hd
      rw [abs_lt]
      constructor <;> linarith
  simp only [Real.dist_eq]
  exact aux k f hf (fun u hu v hv huv => by
    have he := δspec u hu v hv (by rw [Real.dist_eq]; exact lt_of_le_of_lt huv hk)
    simpa only [Real.dist_eq] using he.le) ε (by linarith)

theorem main : H1 → H2 → OMA.R_oeis_a166251_R2.H1 := by
  intro hr ht
  let p := Nat.nth Nat.Prime
  let d (i : ℕ) := ((p (i+1) : ℝ) - p i) / Real.log (p i)
  let x (i : ℕ) := Real.exp (-d i)
  have hx (i : ℕ) : x i ∈ Set.Icc (0:ℝ) 1 := by
    have h : p i < p (i+1) := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
    have hd : 0 ≤ d i := div_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le))
      (Real.log_nonneg (by exact_mod_cast (Nat.prime_nth_prime i).one_lt.le))
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd)⟩
  intro t ht1 _ht2
  have hp : 0 < t := by linarith
  have h := distribution x hx hr ht (fun y : ℝ => y ^ t)
    (by fun_prop (disch := positivity))
  have e (i : ℕ) : x i ^ t = Real.exp (-t * d i) := by
    rw [Real.rpow_def_of_pos (show 0 < x i from Real.exp_pos _)]
    simp only [x, Real.log_exp]
    congr 1
    ring
  have integ : (∫ y in (0:ℝ)..1, y ^ t) = 1 / (1+t) := by
    rw [integral_rpow (Or.inl (by linarith : -1 < t))]
    rw [Real.one_rpow, Real.zero_rpow (by positivity), sub_zero, add_comm t]
  simp only [e, integ] at h
  exact h

end OMA.R_oeis_a166251_R2_H1_R1
