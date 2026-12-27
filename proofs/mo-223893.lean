import OMAStatements.S_mo_223893

namespace OMA.Proof_mo_223893

open OMA.S_mo_223893 Complex Filter Topology

/-! ## Spectrum of the twisted Laplacians -/

lemma hasDerivAt_mode (k : ℤ) (t : ℝ) :
    HasDerivAt (mode k) (2 * Real.pi * Complex.I * k * mode k t) t := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
  have h2 := (h1.const_mul (2 * Real.pi * Complex.I * k)).cexp
  show HasDerivAt (fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * k * t)) _ t
  convert h2 using 1
  simp only [mode]
  ring

lemma deriv_mode (k : ℤ) :
    deriv (mode k) = fun t => 2 * Real.pi * Complex.I * k * mode k t :=
  funext fun t => (hasDerivAt_mode k t).deriv

lemma deriv_const_mul_mode (a : ℂ) (k : ℤ) :
    deriv (fun t => a * mode k t) = fun t => a * (2 * Real.pi * Complex.I * k * mode k t) := by
  funext t
  exact ((hasDerivAt_mode k t).const_mul a).deriv

lemma part1 (c : ℝ) (k : ℤ) :
    dTwAdj c (dTw c (mode k)) = fun t => (eig c k : ℂ) * mode k t := by
  unfold dTwAdj dTw
  simp only [deriv_mode, ← add_mul, deriv_const_mul_mode, eig]
  funext t
  push_cast
  linear_combination (-(2 * (Real.pi : ℂ) * k) ^ 2 * mode k t) * Complex.I_sq

lemma part2 (c : ℝ) (k : ℤ) :
    dTw c (dTwAdj c (mode k)) = fun t => (eig c k : ℂ) * mode k t := by
  unfold dTwAdj dTw
  simp only [deriv_mode, ← neg_mul, ← add_mul, deriv_const_mul_mode, eig]
  funext t
  push_cast
  linear_combination (-(2 * (Real.pi : ℂ) * k) ^ 2 * mode k t) * Complex.I_sq

/-! ## The domain -/

lemma isOpen_Dom : IsOpen Dom :=
  (isOpen_lt continuous_const continuous_re).inter <| (isOpen_lt continuous_re continuous_const).inter <|
    (isOpen_lt continuous_const continuous_im).inter <| (isOpen_lt continuous_im continuous_const).inter <|
      isOpen_lt (by fun_prop) continuous_im

lemma convex_Dom : Convex ℝ Dom :=
  convex_iff_pairwise_pos.2 fun _ ⟨_, _, _, _, _⟩ _ ⟨_, _, _, _, _⟩ _ _ _ _ _ _ => by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> nlinarith

lemma zero_mem_Dom : (0 : ℂ) ∈ Dom := by norm_num [Dom]

lemma norm_le_of_mem_Dom {s : ℂ} (hs : s ∈ Dom) : ‖s‖ ≤ 2 := by
  obtain ⟨h1, h2, h3, h4, _⟩ := hs
  linarith [Complex.norm_le_abs_re_add_abs_im s, abs_lt.2 ⟨(by linarith : -1 < s.re), h2⟩,
    abs_lt.2 ⟨h3, h4⟩]

lemma two_mul_ne_one_of_mem_Dom {s : ℂ} (hs : s ∈ Dom) : 2 * s ≠ 1 := fun h => by
  have h1 := congrArg re h
  have h2 := congrArg im h
  simp at h1 h2
  linarith [hs.2.2.2.2]

/-! ## Exponential form of real powers -/

lemma cpow_eq_exp {r : ℝ} (hr : 0 < r) (w : ℂ) :
    ((r : ℝ) : ℂ) ^ w = Complex.exp (w * (Real.log r : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hr.ne'), ← Complex.ofReal_log hr.le,
    mul_comm]

lemma norm_exp_sub_one_le' (w : ℂ) : ‖Complex.exp w - 1‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
  simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp w 1


/-! ## The continuation -/

noncomputable def pp (n : ℕ) : ℝ := 2 * Real.pi * (n + 1)

noncomputable def xx (c : ℝ) (n : ℕ) : ℝ := c ^ 2 / pp n ^ 2

noncomputable def gg (c : ℝ) (n : ℕ) (s : ℂ) : ℂ :=
  Complex.exp (-2 * s * (Real.log (pp n) : ℂ)) *
    (Complex.exp (-s * (Real.log (1 + xx c n) : ℂ)) - 1)

noncomputable def FF (c : ℝ) (s : ℂ) : ℂ :=
  Complex.exp (-s * (Real.log (c ^ 2) : ℂ)) +
    2 * Complex.exp (-2 * s * (Real.log (2 * Real.pi) : ℂ)) * riemannZeta (2 * s) +
    2 * ∑' n, gg c n s

noncomputable def uu (c : ℝ) (n : ℕ) : ℝ :=
  2 * Real.exp (2 * c ^ 2) * c ^ 2 * Real.exp (-(3 / 2) * Real.log (n + 1))

lemma pp_pos (n : ℕ) : 0 < pp n := by unfold pp; positivity

lemma le_pp (n : ℕ) : (n : ℝ) + 1 ≤ pp n := by
  unfold pp
  nlinarith [Real.pi_gt_three, (n.cast_nonneg : (0 : ℝ) ≤ n)]

lemma one_le_pp (n : ℕ) : 1 ≤ pp n := by
  linarith [le_pp n, (n.cast_nonneg : (0 : ℝ) ≤ n)]

lemma xx_nonneg (c : ℝ) (n : ℕ) : 0 ≤ xx c n := by unfold xx; positivity

lemma xx_le (c : ℝ) (n : ℕ) : xx c n ≤ c ^ 2 :=
  div_le_self (sq_nonneg c) (one_le_pow₀ (one_le_pp n))

lemma gg_bound (c : ℝ) (n : ℕ) {s : ℂ} (hs : s ∈ Dom) : ‖gg c n s‖ ≤ uu c n := by
  have hx := xx_nonneg c n
  have h0 : 0 ≤ Real.log (1 + xx c n) := Real.log_nonneg (by linarith)
  have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + xx c n)
  have hL := Real.log_nonneg (one_le_pp n)
  have hw : ‖-s * (Real.log (1 + xx c n) : ℂ)‖ ≤ 2 * xx c n := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg h0]
    nlinarith [norm_le_of_mem_Dom hs, norm_nonneg s]
  have hp : Real.exp (2 * Real.log (pp n)) = pp n ^ 2 := by
    rw [two_mul, Real.exp_add, Real.exp_log (pp_pos n), sq]
  rw [gg, norm_mul]
  calc _ ≤ Real.exp (1 / 2 * Real.log (pp n)) * (2 * xx c n * Real.exp (2 * c ^ 2)) := by
        refine mul_le_mul ?_ ((norm_exp_sub_one_le' _).trans (mul_le_mul hw
          (Real.exp_le_exp.2 (by linarith [xx_le c n])) (by positivity) (by positivity)))
          (norm_nonneg _) (by positivity)
        rw [Complex.norm_exp, Real.exp_le_exp]
        simp
        nlinarith [hs.1]
    _ = 2 * Real.exp (2 * c ^ 2) * c ^ 2 *
          Real.exp (1 / 2 * Real.log (pp n) - 2 * Real.log (pp n)) := by
        rw [Real.exp_sub, hp, xx]
        ring
    _ ≤ uu c n := by
        rw [uu]
        gcongr
        linarith [Real.log_le_log (by positivity) (le_pp n)]

lemma summable_uu (c : ℝ) : Summable (uu c) := by
  unfold uu
  apply Summable.mul_left
  have h := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow_inv.2 (by norm_num : (1 : ℝ) < 3 / 2))
  refine h.congr (fun n => ?_)
  push_cast
  rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_neg]
  congr 1
  ring

lemma gg_diff (c : ℝ) (n : ℕ) : Differentiable ℂ (gg c n) := by
  unfold gg
  fun_prop

lemma diffOn_sum (c : ℝ) : DifferentiableOn ℂ (fun s => ∑' n, gg c n s) Dom :=
  Complex.differentiableOn_tsum_of_summable_norm (summable_uu c)
    (fun n => (gg_diff c n).differentiableOn) isOpen_Dom (fun n _ hs => gg_bound c n hs)

lemma diffOn_FF (c : ℝ) : DifferentiableOn ℂ (FF c) Dom := fun s hs => by
  have := differentiableAt_riemannZeta (two_mul_ne_one_of_mem_Dom hs)
  have := (diffOn_sum c).differentiableAt (isOpen_Dom.mem_nhds hs)
  exact DifferentiableAt.differentiableWithinAt (by unfold FF; fun_prop)

lemma eig_pos {c : ℝ} (hc : c ≠ 0) (k : ℤ) : 0 < eig c k := by
  unfold eig
  positivity

lemma eig_succ (c : ℝ) (n : ℕ) : eig c ((n : ℤ) + 1) = pp n ^ 2 * (1 + xx c n) := by
  have h : (2 * Real.pi * ((n : ℝ) + 1)) ≠ 0 := by positivity
  unfold eig xx pp
  push_cast
  field_simp

lemma eig_neg (c : ℝ) (k : ℤ) : eig c (-k) = eig c k := by
  unfold eig
  push_cast
  ring

lemma eig_zero (c : ℝ) : eig c 0 = c ^ 2 := by simp [eig]

lemma term_succ {c : ℝ} (hc : c ≠ 0) (n : ℕ) (s : ℂ) :
    ((eig c ((n : ℤ) + 1) : ℝ) : ℂ) ^ (-s) =
      Complex.exp (-2 * s * (Real.log (2 * Real.pi) : ℂ)) *
        Complex.exp (-2 * s * (Real.log ((n : ℝ) + 1) : ℂ)) + gg c n s := by
  have := pp_pos n
  rw [cpow_eq_exp (eig_pos hc _), eig_succ, gg, Real.log_mul (by positivity)
    (by linarith [xx_nonneg c n]), Real.log_pow, pp, Real.log_mul (by positivity) (by positivity)]
  push_cast
  simp only [mul_sub, mul_one, ← Complex.exp_add]
  ring_nf

lemma zeta_hasSum {s : ℂ} (hs : 1 / 2 < s.re) :
    HasSum (fun n : ℕ => Complex.exp (-2 * s * (Real.log ((n : ℝ) + 1) : ℂ)))
      (riemannZeta (2 * s)) := by
  have h2 : 1 < (2 * s).re := by simp; linarith
  have hsum : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ (2 * s)) := by
    exact_mod_cast (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.2 h2)
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow h2]
  convert hsum.hasSum using 1
  funext n
  rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
    cpow_eq_exp (by positivity), one_div, ← Complex.exp_neg]
  congr 1
  ring

lemma agree {c : ℝ} (hc : c ≠ 0) {s : ℂ} (hs : s ∈ Dom) (hre : 1 / 2 < s.re) :
    FF c s = specZeta c s := by
  have h1 : HasSum (fun n : ℕ => ((eig c ((n : ℤ) + 1) : ℝ) : ℂ) ^ (-s))
      (Complex.exp (-2 * s * (Real.log (2 * Real.pi) : ℂ)) * riemannZeta (2 * s) +
        ∑' n, gg c n s) := by
    simpa only [term_succ hc] using ((zeta_hasSum hre).mul_left
      (Complex.exp (-2 * s * (Real.log (2 * Real.pi) : ℂ)))).add
        ((summable_uu c).of_norm_bounded fun n => gg_bound c n hs).hasSum
  rw [specZeta, (HasSum.of_add_one_of_neg_add_one (f := fun k : ℤ => ((eig c k : ℝ) : ℂ) ^ (-s))
    h1 (by simpa only [eig_neg] using h1)).tsum_eq, FF]
  simp only [eig_zero, cpow_eq_exp (by positivity : (0 : ℝ) < c ^ 2)]
  ring

/-! ## Derivative at zero -/

lemma hasDerivAt_e1 (L : ℝ) :
    HasDerivAt (fun s : ℂ => Complex.exp (-s * (L : ℂ))) (-(L : ℂ)) 0 :=
  ((hasDerivAt_id (0 : ℂ)).neg.mul_const (L : ℂ)).cexp.congr_deriv (by simp)

lemma hasDerivAt_e2 (L : ℝ) :
    HasDerivAt (fun s : ℂ => Complex.exp (-2 * s * (L : ℂ))) (-2 * (L : ℂ)) 0 :=
  (((hasDerivAt_id (0 : ℂ)).const_mul (-2 : ℂ)).mul_const (L : ℂ)).cexp.congr_deriv (by simp)

lemma deriv_gg (c : ℝ) (n : ℕ) : deriv (gg c n) 0 = -(Real.log (1 + xx c n) : ℂ) := by
  have h : HasDerivAt (gg c n) _ 0 := (hasDerivAt_e2 (Real.log (pp n))).mul
    ((hasDerivAt_e1 (Real.log (1 + xx c n))).sub_const 1)
  rw [h.deriv]
  simp

lemma sinh_half_ne {c : ℝ} (hc : c ≠ 0) : Real.sinh (c / 2) ≠ 0 := by simpa using hc

lemma euler {c : ℝ} (hc : c ≠ 0) :
    HasSum (fun n => Real.log (1 + xx c n)) (Real.log (Real.sinh (c / 2) / (c / 2))) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hP := tendsto_euler_sin_prod' (x := c / (2 * Real.pi) * I) (by simp [hc, Real.pi_ne_zero])
  rw [show (Real.pi : ℂ) * (c / (2 * Real.pi) * I) = (c / 2 : ℝ) * I by push_cast; field_simp,
    sin_mul_I, mul_div_mul_right _ _ I_ne_zero, ← ofReal_sinh, ← ofReal_div] at hP
  have hR : Tendsto (fun n => ∏ j ∈ Finset.range n, (1 + xx c j)) atTop
      (𝓝 (Real.sinh (c / 2) / (c / 2))) := by
    refine tendsto_ofReal_iff.1 (hP.congr fun n => ?_)
    push_cast
    refine Finset.prod_congr rfl fun j _ => ?_
    have hj : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    simp only [sineTerm, xx, pp, mul_pow, I_sq]
    push_cast
    field_simp
  rw [hasSum_iff_tendsto_nat_of_nonneg fun n => Real.log_nonneg (by linarith [xx_nonneg c n])]
  exact (hR.log (div_ne_zero (sinh_half_ne hc) (div_ne_zero hc two_ne_zero))).congr
    fun n => Real.log_prod fun j _ => by linarith [xx_nonneg c j]

lemma deriv_FF0 {c : ℝ} (hc : c ≠ 0) :
    deriv (FF c) 0 = -(Real.log (c ^ 2) : ℂ) +
      2 * (-((Real.log (Real.sinh (c / 2) / (c / 2)) : ℝ) : ℂ)) := by
  have h0 := zero_mem_Dom
  have hS := Complex.hasSum_deriv_of_summable_norm (summable_uu c)
    (fun n => (gg_diff c n).differentiableOn) isOpen_Dom (fun n _ hs => gg_bound c n hs) h0
  simp_rw [deriv_gg] at hS
  have hF : HasDerivAt (FF c) _ 0 := ((hasDerivAt_e1 (Real.log (c ^ 2))).add
    (((hasDerivAt_e2 (Real.log (2 * Real.pi))).const_mul (2 : ℂ)).mul
      ((differentiableAt_riemannZeta (by norm_num)).hasDerivAt.comp 0
        ((hasDerivAt_id (0 : ℂ)).const_mul (2 : ℂ))))).add
    (((diffOn_sum c).differentiableAt (isOpen_Dom.mem_nhds h0)).hasDerivAt.const_mul (2 : ℂ))
  rw [hF.deriv, hS.unique (Complex.hasSum_ofReal.2 (euler hc)).neg]
  simp only [Function.comp_apply, id, mul_zero, zero_mul, Complex.exp_zero, riemannZeta_zero,
    deriv_riemannZeta_zero, mul_one, ofReal_log (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    ofReal_mul, ofReal_ofNat]
  ring

lemma part3 (c : ℝ) (hc : c ≠ 0) : (∃ F, IsContinuation c F) ∧
    ∀ F, IsContinuation c F → -deriv F 0 = ((2 * Real.log |2 * Real.sinh (c / 2)| : ℝ) : ℂ) := by
  refine ⟨⟨_, diffOn_FF c, fun _ => agree hc⟩, fun G hG => ?_⟩
  have heq : Set.EqOn (FF c) G Dom := by
    apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      ((diffOn_FF c).analyticOnNhd isOpen_Dom) (hG.1.analyticOnNhd isOpen_Dom)
      convex_Dom.isPreconnected (z₀ := 3 / 4 + 9 / 10 * I) (by norm_num [Dom])
    filter_upwards [(isOpen_Dom.inter (isOpen_lt continuous_const continuous_re)).mem_nhds
      (show (3 / 4 + 9 / 10 * I : ℂ) ∈ Dom ∩ {s | 1 / 2 < s.re} by norm_num [Dom])] with s hs
    rw [agree hc hs.1 hs.2, hG.2 s hs.1 hs.2]
  rw [← (heq.eventuallyEq_of_mem (isOpen_Dom.mem_nhds zero_mem_Dom)).deriv_eq, deriv_FF0 hc,
    Real.log_pow, Real.log_abs, Real.log_div (sinh_half_ne hc) (div_ne_zero hc two_ne_zero),
    Real.log_div hc two_ne_zero, Real.log_mul two_ne_zero (sinh_half_ne hc)]
  push_cast
  ring

/-! ## Direct sums: comparison with Reidemeister torsion -/

lemma one_sub_exp_ne {c : ℝ} (hc : c ≠ 0) : 1 - Real.exp (-c) ≠ 0 :=
  sub_ne_zero.2 (Ne.symm (mt (Real.exp_eq_one_iff _).1 (neg_ne_zero.2 hc)))

lemma log_two_sinh {c : ℝ} (hc : c ≠ 0) :
    2 * Real.log |2 * Real.sinh (c / 2)| = 2 * Real.log |1 - Real.exp (-c)| + c := by
  have h1 : 2 * Real.sinh (c / 2) = Real.exp (c / 2) * (1 - Real.exp (-c)) := by
    rw [Real.sinh_eq, mul_sub, mul_one, ← Real.exp_add, show c / 2 + -c = -(c / 2) by ring]
    ring
  rw [h1, abs_mul, abs_of_pos (Real.exp_pos _),
    Real.log_mul (Real.exp_pos _).ne' (abs_ne_zero.2 (one_sub_exp_ne hc)), Real.log_exp]
  ring

lemma part4 (n : ℕ) (c : Fin n → ℝ) (hc : ∀ j, c j ≠ 0)
    (F : Fin n → ℂ → ℂ) (hF : ∀ j, IsContinuation (c j) (F j)) :
    (∑ j, -deriv (F j) 0 =
        ((2 * Real.log |(1 - hol c).det| - Real.log (hol c).det : ℝ) : ℂ)) ∧
      (∑ j, -deriv (F j) 0 = ((2 * Real.log |(1 - hol c).det| : ℝ) : ℂ) ↔
        (hol c).det = 1) := by
  have hval : ∀ j, -deriv (F j) 0 = ((2 * Real.log |1 - Real.exp (-c j)| + c j : ℝ) : ℂ) :=
    fun j => by rw [(part3 (c j) (hc j)).2 (F j) (hF j), log_two_sinh (hc j)]
  have hdet1 : (1 - hol c).det = ∏ j, (1 - Real.exp (-c j)) := by
    unfold hol
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.det_diagonal]
  have hdet : (hol c).det = Real.exp (-∑ j, c j) := by
    unfold hol
    rw [Matrix.det_diagonal, ← Real.exp_sum, Finset.sum_neg_distrib]
  have hsum : ∑ j, -deriv (F j) 0 =
      ((2 * Real.log |(1 - hol c).det| - Real.log (hol c).det : ℝ) : ℂ) := by
    rw [Finset.sum_congr rfl (fun j _ => hval j), hdet1, hdet, Real.log_exp, Finset.abs_prod,
      Real.log_prod (fun j _ => abs_ne_zero.2 (one_sub_exp_ne (hc j))),
      ← Complex.ofReal_sum]
    congr 1
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    ring
  exact ⟨hsum, by rw [hsum, ofReal_inj, hdet, Real.log_exp, Real.exp_eq_one_iff, sub_eq_self]⟩

end OMA.Proof_mo_223893

theorem OMA.solution : type_of% @OMA.S_mo_223893.main :=
  ⟨OMA.Proof_mo_223893.part1, OMA.Proof_mo_223893.part2, OMA.Proof_mo_223893.part3,
    OMA.Proof_mo_223893.part4⟩
