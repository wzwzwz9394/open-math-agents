import OMAReductions.R_oeis_a051699_R1
import Mathlib

-- Reduction oeis-a051699.R1.H1.R1 of step oeis-a051699.R1.H1
-- Credit: @kumagi
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/125013
-- Adapted from our tail integration arguments.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379666
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379713

/-!
# Truncated squared half gaps from their distribution

H1 is an exponential prediction at each fixed positive scale, on all
complete gaps. H2 asks only for a cubic upper bound below the binary
logarithm cutoff. Both are conjectural.

Discarding long gaps does not change the fixed-scale limit, by a
telescoping first moment bound. For the integral of the survival
functions use that same bound near zero and the cubic bound at infinity.
The coefficient 1/2 below is conditional and concerns the truncated sum.
-/

namespace OMA.R_oeis_a051699_R1_H1_R1

open Filter Finset Asymptotics MeasureTheory
open scoped Topology

/-- Frequency of complete gaps with half length larger than t log n. -/
def H1 : Prop :=
  let p := Nat.nth Nat.Prime
  let h := fun i : ℕ => (p (i+1)-p i)/2
  ∀ t : ℝ, 0 < t → Tendsto (fun n : ℕ =>
    Real.log n / n * (∑ i ∈ range (n.primeCounting-1),
      if t * Real.log n < (h i:ℝ) then (1:ℝ) else 0))
    atTop (𝓝 (Real.exp (-(2*t))))

/-- A cubic bound on just the retained sample. -/
def H2 : Prop :=
  let p := Nat.nth Nat.Prime
  let h := fun i : ℕ => (p (i+1)-p i)/2
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop,
    (∑ i ∈ range (n.primeCounting-1),
      if h i ≤ (Nat.log 2 n)^2 then (h i:ℝ)^3 else 0) ≤ B * n * (Real.log n)^2

lemma half_sum (n : ℕ) :
    let p := Nat.nth Nat.Prime
    (∑ i ∈ range (n.primeCounting-1), (((p (i+1)-p i)/2:ℕ):ℝ)) ≤ n := by
  intro p
  let k := n.primeCounting-1
  by_cases hn : n.primeCounting = 0
  · simp [hn]
  have hk : p k < n+1 := Nat.nth_lt_of_lt_count (p := Nat.Prime)
    (show k < n.primeCounting by unfold k; omega)
  have hm : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  calc
    _ ≤ ∑ i ∈ range k, ((p (i+1):ℝ) - p i) := by
      refine sum_le_sum fun i hi => ?_
      rw [← Nat.cast_sub (hm (Nat.lt_succ_self i)).le]
      exact Nat.cast_le.mpr (Nat.div_le_self _ _)
    _ ≤ _ := by
      rw [sum_range_sub (fun i => (p i:ℝ))]
      exact (sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr (by omega))

lemma cutoff_ratio :
    Tendsto (fun n : ℕ => Real.log n / (↑((Nat.log 2 n)^2):ℝ)) atTop (𝓝 0) := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := (tendsto_const_nhds (x := (2 * Real.log 2)^2)).div_atTop ht
  refine squeeze_zero' (Eventually.of_forall fun n =>
    div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)) ?_ h
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hl := Real.log_pos hn'
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hi : (1:ℝ) ≤ Nat.log 2 n := by
    exact_mod_cast (show 1 ≤ Nat.log 2 n from Nat.log_pos (by decide) hn)
  have hp := Real.log_le_log (by positivity : (0:ℝ) < n)
    (show (n:ℝ) ≤ 2^(Nat.log 2 n).succ by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le)
  rw [Real.log_pow,Nat.cast_succ] at hp
  have hm : Real.log n ≤ 2*Real.log 2 * (Nat.log 2 n:ℝ) := by nlinarith
  simp only [Function.comp_apply,Nat.cast_pow]
  have hpos : (0:ℝ) < Nat.log 2 n := by linarith
  rw [div_le_div_iff₀ (by positivity) hl,← sq,← mul_pow]
  exact pow_le_pow_left₀ hl.le hm 2

lemma discard (n L : ℕ) (hn : 1 < n) (hl : 0 < L) (t : ℝ)
    (S : Finset ℕ) (h : ℕ → ℕ) (hs : (∑ i ∈ S, (h i:ℝ)) ≤ n) :
    let Y := fun i => if h i ≤ L then (h i:ℝ) else 0
    |Real.log n / n * (∑ i ∈ S, if t < Y i / Real.log n then (1:ℝ) else 0) -
      Real.log n / n * (∑ i ∈ S, if t * Real.log n < (h i:ℝ) then (1:ℝ) else 0)| ≤
      Real.log n / L := by
  intro Y
  have hlog := Real.log_pos (show 1 < (n:ℝ) by exact_mod_cast hn)
  rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ Real.log n / (n:ℝ)),← sum_sub_distrib]
  calc
    _ ≤ Real.log n / n * ∑ i ∈ S, (h i:ℝ) / L := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
      by_cases he : h i ≤ L
      · simp only [Y,if_pos he,lt_div_iff₀ hlog,sub_self,abs_zero]
        positivity
      · have hh : 1 ≤ (h i:ℝ) / L := by
          rw [one_le_div (by positivity : (0:ℝ) < L)]
          exact_mod_cast le_of_not_ge he
        split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    _ ≤ Real.log n / n * ((n:ℝ)/L) := by
      rw [← sum_div]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs (by positivity))
        (by positivity)
    _ = _ := by field_simp

lemma retained (h₁ : H1) (t : ℝ) (ht : 0 < t) :
  let p := Nat.nth Nat.Prime
  let h := fun i : ℕ => (p (i+1)-p i)/2
  let Y := fun n i => if h i ≤ (Nat.log 2 n)^2 then (h i:ℝ) else 0
  Tendsto (fun n : ℕ => Real.log n / n * (∑ i ∈ range (n.primeCounting-1),
    if t < Y n i / Real.log n then (1:ℝ) else 0))
    atTop (𝓝 (Real.exp (-(2*t)))) := by
  intro p h Y
  let F := fun n : ℕ => Real.log n / n * (∑ i ∈ range (n.primeCounting-1),
    if t < Y n i / Real.log n then (1:ℝ) else 0)
  let G := fun n : ℕ => Real.log n / n * (∑ i ∈ range (n.primeCounting-1),
    if t * Real.log n < (h i:ℝ) then (1:ℝ) else 0)
  have he : Tendsto (fun n => F n - G n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ cutoff_ratio
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hp := Nat.log_pos (by decide : 1 < 2) hn
    exact discard n ((Nat.log 2 n)^2) hn (by positivity) t _ h (half_sum n)
  have hg : Tendsto G atTop (𝓝 (Real.exp (-(2*t)))) := h₁ t ht
  simpa only [sub_add_cancel,zero_add] using he.add hg

lemma weight (t y : ℝ) (ht : 0 < t) (hy : 0 ≤ y) :
    (t+1)^2 * (if t < y then 2*t else 0) ≤ 4*y + 4*y^3 := by
  split
  · rename_i h
    have h3 := pow_le_pow_left₀ ht.le h.le 3
    nlinarith [mul_nonneg ht.le (sq_nonneg (t-1))]
  · rw [mul_zero]
    positivity

lemma envelope (n : ℕ) (hn : 1 < n) (S : Finset ℕ) (Y : ℕ → ℝ)
    (hy : ∀ i, 0 ≤ Y i) (B : ℝ) (hs : (∑ i ∈ S, Y i) ≤ n)
    (hc : (∑ i ∈ S, (Y i)^3) ≤ B * n * (Real.log n)^2)
    (t : ℝ) (ht : 0 < t) :
    ‖Real.log n / n * (∑ i ∈ S, if t < Y i / Real.log n then 2*t else 0)‖ ≤
      (4+4*B) * (t+1)^(-2:ℝ) := by
  have hl := Real.log_pos (show 1 < (n:ℝ) by exact_mod_cast hn)
  have hsum : 0 ≤ (∑ i ∈ S, if t < Y i / Real.log n then 2*t else 0) :=
    sum_nonneg fun i _ => by split <;> positivity
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),Real.rpow_neg (by positivity),
    Real.rpow_two,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_assoc,mul_comm _ ((t+1)^2)]
  apply le_trans (mul_le_mul_of_nonneg_left (by
    rw [mul_sum]
    exact sum_le_sum fun i _ => weight t (Y i / Real.log n) ht (div_nonneg (hy i) hl.le) :
      (t+1)^2 * (∑ i ∈ S, if t < Y i / Real.log n then 2*t else 0) ≤
        ∑ i ∈ S, (4*(Y i / Real.log n) + 4*(Y i / Real.log n)^3))
      (by positivity : (0:ℝ) ≤ Real.log n / n))
  simp only [sum_add_distrib,← mul_sum,div_pow,← sum_div]
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs hl.le) (by norm_num : (0:ℝ) ≤ 4))
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc
      (by positivity : (0:ℝ) ≤ (Real.log n)^3)) (by norm_num : (0:ℝ) ≤ 4))) (by positivity))
  apply le_of_eq
  field_simp

lemma one_layer (y : ℝ) (hy : 0 ≤ y) :
    IntegrableOn (fun t : ℝ => if t < y then 2*t else 0) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0:ℝ), if t < y then 2*t else 0) = y^2 := by
  have he : (fun t : ℝ => if t < y then 2*t else 0) =
      (Set.Iio y).indicator (fun t => 2*t) := by
    ext t
    simp [Set.indicator]
  have hc : Continuous (fun t : ℝ => 2*t) := by fun_prop
  rw [he,integrableOn_indicator_iff measurableSet_Iio,
    setIntegral_indicator measurableSet_Iio,Set.inter_comm (Set.Iio y),Set.Ioi_inter_Iio]
  refine ⟨hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self,?_⟩
  have hd (t : ℝ) (_ : t ∈ Set.uIcc 0 y) :
      HasDerivAt (fun x : ℝ => x^2) (2*t) t := by
    simpa [Pi.pow_def] using (hasDerivAt_id' t).pow 2
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hy,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  norm_num

lemma layers (n : ℕ) (hn : 1 < n) (S : Finset ℕ) (Y : ℕ → ℝ) (hy : ∀ i, 0 ≤ Y i) :
    let F := fun t : ℝ => Real.log n / n * (∑ i ∈ S, if t < Y i / Real.log n then 2*t else 0)
    IntegrableOn F (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0:ℝ), F t) = (∑ i ∈ S, (Y i)^2) / (n*Real.log n) := by
  intro F
  have hl := Real.log_pos (show 1 < (n:ℝ) by exact_mod_cast hn)
  have h i := one_layer (Y i / Real.log n) (div_nonneg (hy i) hl.le)
  refine ⟨(integrable_finsetSum S (fun i _ => (h i).1)).const_mul _,?_⟩
  unfold F
  rw [integral_const_mul,integral_finsetSum S (fun i _ => (h i).1),mul_sum,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [(h i).2]
  field_simp

lemma limit_integral :
    (∫ t in Set.Ioi (0:ℝ), 2*t*Real.exp (-(2*t))) = 1/2 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (by norm_num : (0:ℝ) < 2) (by norm_num : (0:ℝ) < 2)
  have hg := Real.Gamma_nat_eq_factorial 1
  norm_num at hg
  norm_num [Real.rpow_two,hg] at h
  simp_rw [mul_assoc 2 _ (Real.exp _)]
  rw [integral_const_mul,h]
  norm_num

lemma second_moment (h₁ : H1) (h₂ : H2) :
  let p := Nat.nth Nat.Prime
  let h := fun i : ℕ => (p (i+1)-p i)/2
  Tendsto (fun n : ℕ => (∑ i ∈ range (n.primeCounting-1),
    if h i ≤ (Nat.log 2 n)^2 then (h i:ℝ)^2 else 0) / (n * Real.log n))
    atTop (𝓝 (1/2)) := by
  intro p h
  obtain ⟨B,hB,hc⟩ := h₂
  let S := fun n : ℕ => range (n.primeCounting-1)
  let Y := fun n i => if h i ≤ (Nat.log 2 n)^2 then (h i:ℝ) else 0
  let F := fun (n : ℕ) (t : ℝ) => Real.log n / n *
    ∑ i ∈ S n, if t < Y n i / Real.log n then 2*t else 0
  let μ := volume.restrict (Set.Ioi (0:ℝ))
  have hy (n i : ℕ) : 0 ≤ Y n i := by unfold Y; split <;> positivity
  have hs (n : ℕ) : (∑ i ∈ S n, Y n i) ≤ n := by
    apply le_trans _ (half_sum n)
    exact sum_le_sum fun i _ => by unfold Y h p; split <;> simp
  have hi : ∀ᶠ n in atTop, AEStronglyMeasurable (F n) μ := by
    filter_upwards [eventually_gt_atTop 1] with n hn
    exact (layers n hn (S n) (Y n) (hy n)).1.aestronglyMeasurable
  have hb : ∀ᶠ n in atTop, ∀ᵐ t ∂μ, ‖F n t‖ ≤ (4+4*B) * (t+1)^(-2:ℝ) := by
    filter_upwards [eventually_gt_atTop 1,hc] with n hn hcn
    have hc' : (∑ i ∈ S n, (Y n i)^3) ≤ B * n * (Real.log n)^2 := by
      simp [S,Y,ite_pow]
      exact hcn
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact envelope n hn (S n) (Y n) (hy n) B (hs n) hc' t ht
  have ht : ∀ᵐ t ∂μ, Tendsto (fun n => F n t) atTop (𝓝 (2*t*Real.exp (-(2*t)))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    refine ((retained h₁ t ht).const_mul (2*t)).congr fun n => ?_
    rw [mul_left_comm (2*t),mul_sum]
    simp only [F,Y,h,p,S,mul_ite,mul_one,mul_zero]
  have hg : Integrable (fun t : ℝ => (4+4*B) * (t+1)^(-2:ℝ)) μ :=
    (integrableOn_add_rpow_Ioi_of_lt (by norm_num : (-2:ℝ) < -1)
      (by norm_num : -(1:ℝ) < 0)).const_mul _
  have ha := tendsto_integral_filter_of_dominated_convergence _ hi hb hg ht
  rw [← limit_integral]
  refine ha.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  refine (layers n hn (S n) (Y n) (hy n)).2.trans ?_
  simp [S,Y,ite_pow]

theorem main : H1 → H2 → OMA.R_oeis_a051699_R1.H1 := by
  intro h₁ h₂
  refine ⟨1/2,by norm_num,?_⟩
  have hz : ∀ᶠ n : ℕ in atTop, (1/2:ℝ) * n * Real.log n ≠ 0 := by
    filter_upwards [eventually_gt_atTop 1] with n hn
    have hl := Real.log_pos (show 1 < (n:ℝ) by exact_mod_cast hn)
    positivity
  rw [isEquivalent_iff_tendsto_one hz]
  have h := (second_moment h₁ h₂).div_const (1/2:ℝ)
  rw [div_self (by norm_num : (1/2:ℝ) ≠ 0)] at h
  refine h.congr fun n => ?_
  rw [Pi.div_apply,div_div]
  ring
end OMA.R_oeis_a051699_R1_H1_R1
