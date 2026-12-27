-- Credit: @longvvy
import OMAReductions.R_oeis_a379775_R2_H1_R1

open Finset ArithmeticFunction Filter Topology

namespace MertensDirichlet

variable {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M}

private lemma period_bound (hχ : χ ≠ 1) (n : ℕ) :
    ‖∑ i ∈ range n, χ (i : ZMod M)‖ ≤ (M : ℝ) := by
  have hz : ∑ i ∈ range M, χ (i : ZMod M) = 0 := by
    refine Eq.trans ?_ (MulChar.sum_eq_zero_of_ne_one hχ)
    exact sum_bij' (fun i _ => (i : ZMod M)) (fun a _ => a.val)
      (fun _ _ => mem_univ _) (fun a _ => mem_range.mpr a.val_lt)
      (fun i hi => by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hi)])
      (fun a _ => a.natCast_zmod_val) (fun _ _ => rfl)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < M
    · refine (norm_sum_le_of_le (range n) (n := fun _ => (1 : ℝ))
        (fun i _ => χ.norm_le_one _)).trans ?_
      simpa using (Nat.cast_le.mpr hn.le : (n : ℝ) ≤ M)
    have hM := NeZero.pos M
    rw [← Nat.add_sub_of_le (le_of_not_gt hn), sum_range_add, hz]
    simpa only [Nat.cast_add, ZMod.natCast_self, zero_add] using ih (n - M) (by omega)

-- Abel summation with a nonnegative decreasing weight on the tail.
private lemma abel_bound (hχ : χ ≠ 1) (f : ℕ → ℝ) {m n : ℕ} (hmn : m < n)
    (hp : ∀ i ≥ m, 0 ≤ f i) (hd : ∀ i ≥ m, f (i + 1) ≤ f i) :
    ‖∑ i ∈ Ico m n, f i • χ (i : ZMod M)‖ ≤ 2 * M * f m := by
  let A := fun j => ∑ i ∈ range j, χ (i : ZMod M)
  have hb (t : ℝ) (j : ℕ) : ‖t • A j‖ ≤ |t| * M := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (period_bound hχ j) (abs_nonneg _)
  rw [sum_Ico_by_parts f (fun i => χ (i : ZMod M)) hmn]
  refine (norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add (hb _ _) (hb _ _)))
    (norm_sum_le_of_le _ (n := fun i => -((f (i + 1) - f i) * M)) ?_) |>.trans ?_)
  · intro i hi
    simpa only [abs_of_nonpos (sub_nonpos.mpr (hd i (mem_Ico.mp hi).1)), neg_mul] using
      hb (f (i + 1) - f i) (i + 1)
  · have h : m ≤ n - 1 := by omega
    rw [abs_of_nonneg (hp _ h), abs_of_nonneg (hp m le_rfl), sum_neg_distrib,
      ← sum_mul, sum_Ico_sub f h]
    exact le_of_eq (by ring)

private lemma sum_succ (f : ℕ → ℂ) (hf : f 0 = 0) (n : ℕ) :
    ∑ k ∈ range (n + 1), f k = ∑ k ∈ Ioc 0 n, f k := by
  rw [show range (n + 1) = insert 0 (Ioc 0 n) by ext i; simp,
    sum_insert (by simp), hf, zero_add]

-- The estimate is uniform for real s > 1. Pass to s = 1 by continuity.
private lemma harmonic_tail (hχ : χ ≠ 1) (K : ℕ) :
    ‖χ.LFunction 1 - ∑ k ∈ Ioc 0 K, χ (k : ZMod M) / (k : ℂ)‖ ≤
      2 * M / ((K : ℝ) + 1) := by
  let F := fun (s : ℝ) (k : ℕ) => ((k : ℝ) ^ s)⁻¹ • χ (k : ZMod M)
  have hc : ContinuousAt (fun s : ℝ => ‖χ.LFunction s - ∑ k ∈ Ioc 0 K, F s k‖) 1 := by
    apply ContinuousAt.norm
    refine ((DirichletCharacter.differentiable_LFunction hχ _).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).sub
      (tendsto_finsetSum (f := fun k s => F s k) _ fun k hk => ?_)
    have hk' : (0 : ℝ) < k := by exact_mod_cast (mem_Ioc.mp hk).1
    exact ((Real.continuousAt_const_rpow hk'.ne').inv₀ (by positivity)).smul continuousAt_const
  suffices ‖χ.LFunction ((1 : ℝ) : ℂ) - ∑ k ∈ Ioc 0 K, F 1 k‖ ≤ 2 * M / ((K : ℝ) + 1) by
    simpa only [F, Real.rpow_one, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_natCast, Complex.ofReal_one, div_eq_mul_inv, mul_comm] using this
  apply le_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1)))
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 1 < s at hs
  have hs' : 1 < (s : ℂ).re := hs
  have hsum : HasSum (F s) (χ.LFunction s) := by
    rw [χ.LFunction_eq_LSeries hs']
    have he : F s = LSeries.term (fun k : ℕ => χ (k : ZMod M)) s := by
      funext k
      rw [LSeries.term_of_ne_zero' (by exact_mod_cast (zero_lt_one.trans hs).ne')]
      simp only [F, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_cpow
        (Nat.cast_nonneg k), Complex.ofReal_natCast, div_eq_mul_inv, mul_comm]
    rw [he]
    exact (χ.LSeriesSummable_of_one_lt_re hs').LSeriesHasSum
  have h0 : F s 0 = 0 := by
    simp [F, Real.zero_rpow (zero_lt_one.trans hs).ne']
  rw [← sum_succ _ h0 K]
  refine le_of_tendsto (hsum.tendsto_sum_nat.sub_const _).norm ?_
  filter_upwards [eventually_gt_atTop (K + 1)] with n hn
  simp only [← sum_Ico_eq_sub _ hn.le]
  refine (abel_bound hχ (fun k => ((k : ℝ) ^ s)⁻¹) hn
    (fun i _ => by positivity) (fun i hi => ?_)).trans ?_
  · have : 0 < i := by omega
    exact inv_anti₀ (by positivity)
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_succ i)
        (zero_lt_one.trans hs).le)
  · rw [Nat.cast_add, Nat.cast_one, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.self_le_rpow_of_one_le (by simp) hs.le)

private lemma log_bound (hχ : χ ≠ 1) :
    ∃ B : ℝ, ∀ n : ℕ, 3 ≤ n →
      ‖∑ k ∈ Ioc 0 n, χ (k : ZMod M) * (Real.log k : ℂ) / (k : ℂ)‖ ≤ B := by
  let f := fun k : ℕ => Real.log k / (k : ℝ)
  let g := fun k : ℕ => f k • χ (k : ZMod M)
  refine ⟨‖∑ k ∈ range 3, g k‖ + 2 * M * f 3, fun n hn => ?_⟩
  have he (k : ℕ) : χ (k : ZMod M) * (Real.log k : ℂ) / (k : ℂ) = g k := by
    simp only [g, f, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_natCast]
    ring
  simp_rw [he]
  rw [← sum_succ g (by simp [g, f]), ← sum_range_add_sum_Ico g (Nat.le_succ_of_le hn)]
  refine (norm_add_le _ _).trans (add_le_add le_rfl (abel_bound hχ f (Nat.lt_succ_of_le hn)
    (fun i hi => ?_) (fun i hi => ?_)))
  · exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ i))) (by positivity)
  · have h : Real.exp 1 ≤ (i : ℝ) :=
      (show Real.exp 1 ≤ 3 by linarith [Real.exp_one_lt_d9]).trans (by exact_mod_cast hi)
    have h' : (i : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ i
    exact Real.log_div_self_antitoneOn h (h.trans h') h'

-- Convolution of the two weights χ(k)Λ(k)/k and χ(k)/k.
omit [NeZero M] in
private lemma convolution (χ : DirichletCharacter ℂ M) (n : ℕ) :
    (∑ k ∈ Ioc 0 n, χ (k : ZMod M) * (Λ k : ℂ) / (k : ℂ) *
        ∑ j ∈ Ioc 0 (n / k), χ (j : ZMod M) / (j : ℂ)) =
      ∑ r ∈ Ioc 0 n, χ (r : ZMod M) * (Real.log r : ℂ) / (r : ℂ) := by
  let a : ArithmeticFunction ℂ := ⟨fun k => χ (k : ZMod M) * (Λ k : ℂ) / (k : ℂ), by simp⟩
  let b : ArithmeticFunction ℂ := ⟨fun k => χ (k : ZMod M) / (k : ℂ), by simp⟩
  refine (sum_Ioc_mul_eq_sum_sum a b n).symm.trans (sum_congr rfl fun r _ => ?_)
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun i j => a i * b j),
    ← vonMangoldt_sum, Complex.ofReal_sum, mul_sum, sum_div]
  refine sum_congr rfl fun k hk => ?_
  have hr := Nat.mul_div_cancel' (Nat.mem_divisors.mp hk).1
  simp only [a, b, ArithmeticFunction.coe_mk, div_mul_div_comm, ← Nat.cast_mul, hr]
  rw [mul_right_comm, ← map_mul, ← Nat.cast_mul, hr]

-- Since n < k * (n / k + 1), the k-th error is at most 2M Λ(k) / n.
private lemma error_bound (hχ : χ ≠ 1) {n : ℕ} (hn : 0 < n) :
    ‖∑ k ∈ Ioc 0 n, χ (k : ZMod M) * (Λ k : ℂ) / (k : ℂ) *
      (χ.LFunction 1 - ∑ j ∈ Ioc 0 (n / k), χ (j : ZMod M) / (j : ℂ))‖ ≤
      (Real.log 4 + 4) * (2 * M) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  refine (norm_sum_le_of_le _ (n := fun k => Λ k * (2 * M) / (n : ℝ)) ?_).trans ?_
  · intro k hk
    have hΛ : 0 ≤ Λ k := vonMangoldt_nonneg
    rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hΛ]
    refine (mul_le_mul (div_le_div_of_nonneg_right
      (mul_le_of_le_one_left hΛ (χ.norm_le_one _)) (Nat.cast_nonneg _))
      (harmonic_tail hχ (n / k)) (norm_nonneg _) (by positivity)).trans ?_
    rw [div_mul_div_comm]
    exact div_le_div_of_nonneg_left (by positivity) hn'
      (by exact_mod_cast (Nat.lt_mul_div_succ n (mem_Ioc.mp hk).1).le)
  · have hψ := Chebyshev.psi_le_const_mul_self hn'.le
    rw [Chebyshev.psi, Nat.floor_natCast] at hψ
    rw [← sum_div, ← sum_mul, div_le_iff₀ hn', mul_right_comm _ (2 * (M : ℝ)) (n : ℝ)]
    exact mul_le_mul_of_nonneg_right hψ (by positivity)

private lemma mertens (hχ : χ ≠ 1) :
    ∃ C : ℝ, ∀ n : ℕ, ‖∑ k ∈ range n, χ (k : ZMod M) * (Λ k : ℂ) / (k : ℂ)‖ ≤ C := by
  let a := fun k : ℕ => χ (k : ZMod M) * (Λ k : ℂ) / (k : ℂ)
  -- A bound on the tail extends to the whole sequence by adjoining the finite prefix.
  suffices h : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => ‖∑ k ∈ range n, a k‖) by
    obtain ⟨C, hC⟩ := h.bddAbove_range
    exact ⟨C, fun n => hC (Set.mem_range_self n)⟩
  obtain ⟨B, hB⟩ := log_bound hχ
  refine ⟨((Real.log 4 + 4) * (2 * M) + B) / ‖χ.LFunction 1‖, eventually_map.mpr ?_⟩
  filter_upwards [eventually_gt_atTop 3] with n hn
  cases n with
  | zero => omega
  | succ n =>
    have he := error_bound hχ (show 0 < n by omega)
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, convolution χ n] at he
    rw [sum_succ a (by simp [a]), le_div_iff₀ (norm_pos_iff.mpr
      (DirichletCharacter.LFunction_apply_one_ne_zero hχ)), ← norm_mul]
    have h := (norm_add_le _ _).trans (add_le_add he (hB n (by omega)))
    rwa [sub_add_cancel] at h

end MertensDirichlet

theorem OMA.solution : OMA.R_oeis_a379775_R2_H1_R1.H2 := by
  intro M _ _ _ χ hχ
  exact MertensDirichlet.mertens (χ := χ) (fun he => hχ (by rw [he, one_pow]))
