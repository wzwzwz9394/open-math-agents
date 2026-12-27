import OMAStatements.S_mse_3611711
import Mathlib

namespace OMA_H_O
open OMA.S_mse_3611711 Metric Filter Topology

lemma norm_pt_le (a : Pair) : ‖pt a‖ ≤ |(a.1 : ℝ)| + |(a.2 : ℝ)| := by
  unfold pt
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one]
  have h1 : ((a.1 : ℚ) : ℂ) = (((a.1 : ℚ) : ℝ) : ℂ) := by push_cast; rfl
  have h2 : ((a.2 : ℚ) : ℂ) = (((a.2 : ℚ) : ℝ) : ℂ) := by push_cast; rfl
  rw [h1, h2, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]

lemma bound_pos (n : ℕ) (a : Fin n → Pair) : 0 < bound n a := by
  unfold bound
  have : 0 ≤ ∑ j : Fin n, (|((a j).1 : ℝ)| + |((a j).2 : ℝ)|) * ((j.val:ℝ)+2) :=
    Finset.sum_nonneg fun j _ => by positivity
  linarith

lemma pow_lip (m : ℕ) (x y : ℂ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖x^m - y^m‖ ≤ m * ‖x - y‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : x^(m+1) - y^(m+1) = x^m * (x - y) + (x^m - y^m) * y := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    have h1 : ‖x‖^m ≤ 1 := pow_le_one₀ (norm_nonneg _) hx
    have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (x - y))
    have h3 := mul_le_mul_of_nonneg_left hy (norm_nonneg (x^m - y^m))
    push_cast
    linarith

lemma poly_lip (n : ℕ) (a : Fin n → Pair) (x y : ℂ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    dist (poly n a x) (poly n a y) ≤ bound n a * dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  have e : poly n a x - poly n a y
      = (x - y) + ∑ j : Fin n, pt (a j) * (x^(j.val+2) - y^(j.val+2)) := by
    simp only [poly, mul_sub, Finset.sum_sub_distrib]; ring
  rw [e, bound, add_mul, one_mul, Finset.sum_mul]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, mul_assoc]
  refine mul_le_mul (norm_pt_le _) ?_ (norm_nonneg _) (by positivity)
  simpa using pow_lip (j.val+2) x y hx hy

lemma round0 (k : ℕ) (hk : 0 < k) (x : ℝ) (hx : |x| ≤ 1) :
    ∃ m : ℤ, -(k:ℤ) ≤ m ∧ m ≤ k ∧ |(m:ℝ)/k| ≤ |x| ∧ |x - m/k| ≤ 1/k := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  obtain ⟨m, h1, h2⟩ : ∃ m : ℤ, |(m:ℝ)| ≤ |x * k| ∧ |x * k - m| ≤ 1 := by
    rcases le_total 0 (x * k) with h | h
    · refine ⟨⌊x * k⌋, ?_, ?_⟩
      · have h3 : (0:ℝ) ≤ ⌊x * k⌋ := by exact_mod_cast Int.floor_nonneg.mpr h
        rw [abs_of_nonneg h3, abs_of_nonneg h]; exact Int.floor_le _
      · rw [abs_le]; constructor <;> linarith [Int.floor_le (x*k), Int.lt_floor_add_one (x*k)]
    · refine ⟨⌈x * k⌉, ?_, ?_⟩
      · have h3 : (⌈x * k⌉:ℝ) ≤ 0 := by exact_mod_cast Int.ceil_le.mpr (by simpa using h)
        rw [abs_of_nonpos h3, abs_of_nonpos h]; linarith [Int.le_ceil (x*k)]
      · rw [abs_le]; constructor <;> linarith [Int.le_ceil (x*k), Int.ceil_lt_add_one (x*k)]
  have h3 : |(m:ℝ)| ≤ k := by
    refine h1.trans ?_
    rw [abs_mul, abs_of_pos hk']; nlinarith
  rw [abs_le] at h3
  refine ⟨m, by exact_mod_cast h3.1, by exact_mod_cast h3.2, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hk', div_le_iff₀ hk']
    rwa [abs_mul, abs_of_pos hk'] at h1
  · have : x - m/k = (x*k - m)/k := by field_simp
    rw [this, abs_div, abs_of_pos hk']
    gcongr

lemma mesh_near (k : ℕ) (hk : 0 < k) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ∃ y ∈ mesh k, dist z y ≤ 2 / k := by
  obtain ⟨m, a1, a2, a3, a4⟩ := round0 k hk z.re ((Complex.abs_re_le_norm z).trans hz)
  obtain ⟨l, b1, b2, b3, b4⟩ := round0 k hk z.im ((Complex.abs_im_le_norm z).trans hz)
  have e : ((m:ℂ) + (l:ℂ) * Complex.I) / k = ⟨(m:ℝ)/k, (l:ℝ)/k⟩ := by
    rw [Complex.mk_eq_add_mul_I]; push_cast; ring
  refine ⟨((m:ℂ) + (l:ℂ) * Complex.I) / k, ?_, ?_⟩
  · unfold mesh
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨(m, l), ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩, rfl⟩, ?_⟩
    refine le_trans ?_ hz
    rw [e, Complex.norm_def, Complex.norm_def]
    apply Real.sqrt_le_sqrt
    simp only [Complex.normSq_apply]
    have := sq_le_sq.mpr a3
    have := sq_le_sq.mpr b3
    nlinarith
  · rw [e, dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.sub_re, Complex.sub_im]
    have : (2:ℝ)/k = 1/k + 1/k := by ring
    linarith

lemma mesh_norm (k : ℕ) (z : ℂ) (hz : z ∈ mesh k) : ‖z‖ ≤ 1 := by
  unfold mesh at hz
  exact (Finset.mem_filter.mp hz).2

lemma poly_diff (n : ℕ) (a : Fin n → Pair) : Differentiable ℂ (poly n a) := by
  unfold poly; fun_prop

lemma poly_deriv (n : ℕ) (a : Fin n → Pair) : deriv (poly n a) 0 = 1 := by
  have h : HasDerivAt (poly n a) (1 + ∑ j : Fin n, pt (a j) * (((j.val+2 : ℕ):ℂ) * 0^(j.val+1))) 0 := by
    unfold poly
    refine (hasDerivAt_id _).add (HasDerivAt.fun_sum fun j _ => ?_)
    exact (hasDerivAt_pow (j.val+2) (0:ℂ)).const_mul _
  rw [h.deriv]; simp

lemma cert_to (R : ℝ) (h : certificate R) : ¬ guaranteed R := by
  obtain ⟨s, n, k, a, H, hs, hsR, hk, hm⟩ := h
  intro hg
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  obtain ⟨w, hw⟩ := hg (poly n a) (poly_diff n a).differentiableOn (poly_deriv n a) s hs' hsR
  obtain ⟨z, hz, hzw⟩ := hw (mem_ball_self hs')
  have key : ∀ x ∈ ball (0:ℂ) 1, ∃ y ∈ mesh k,
      dist (poly n a x) (poly n a y) ≤ bound n a * (2/k) := by
    intro x hx
    have hx' : ‖x‖ ≤ 1 := by simpa using (mem_ball.mp hx).le
    obtain ⟨y, hy, hd⟩ := mesh_near k hk x hx'
    exact ⟨y, hy, (poly_lip n a x y hx' (mesh_norm k y hy)).trans
      (mul_le_mul_of_nonneg_left hd (bound_pos n a).le)⟩
  obtain ⟨y, hy, hd⟩ := key z hz
  obtain ⟨u, hu, hud⟩ := (hm y hy).2
  have hub : pt u ∈ ball w (s:ℝ) := by
    rw [mem_ball, dist_comm, ← hzw]
    linarith [dist_triangle (poly n a z) (poly n a y) (pt u)]
  obtain ⟨x, hx, hxu⟩ := hw hub
  obtain ⟨y', hy', hd'⟩ := key x hx
  have := (hm y' hy').1 u hu
  rw [← hxu, dist_comm] at this
  linarith

lemma pt_dense (U : Set ℂ) (hU : IsOpen U) (hne : U.Nonempty) : ∃ a : Pair, pt a ∈ U := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨e, he, hb⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨p, h1, h2⟩ := exists_rat_btwn (show x.re < x.re + e/2 by linarith)
  obtain ⟨q, h3, h4⟩ := exists_rat_btwn (show x.im < x.im + e/2 by linarith)
  refine ⟨(p, q), hb ?_⟩
  rw [mem_ball, dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  have e1 : (pt (p,q) - x).re = p - x.re := by simp [pt]
  have e2 : (pt (p,q) - x).im = q - x.im := by simp [pt]
  rw [e1, e2, abs_of_pos (by linarith), abs_of_pos (by linarith)]
  linarith

/-- uniform approximation by the test polynomials -/
lemma approx (g : ℂ → ℂ) (T : ℝ) (hT : 1 < T) (hg : DifferentiableOn ℂ g (ball 0 T))
    (h0 : g 0 = 0) (h1 : deriv g 0 = 1) (e : ℝ) (he : 0 < e) :
    ∃ (n : ℕ) (a : Fin n → Pair), ∀ z : ℂ, ‖z‖ ≤ 1 → dist (poly n a z) (g z) < e := by
  obtain ⟨V, hV1, hVT⟩ := exists_between hT
  obtain ⟨W, hW1, hWV⟩ := exists_between hV1
  lift V to NNReal using by linarith
  lift W to NNReal using by linarith
  have hp := DifferentiableOn.hasFPowerSeriesOnBall (c := 0) (R := V)
    (hg.mono (closedBall_subset_ball hVT)) (by exact_mod_cast (zero_lt_one.trans hV1))
  set p := cauchyPowerSeries g 0 V
  have hu := hp.tendstoUniformlyOn (r' := W) (by exact_mod_cast hWV)
  rw [Metric.tendstoUniformlyOn_iff] at hu
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu (e/2) (by linarith))
  have hN := hN (N+2) (by omega)
  have c0 : p.coeff 0 = 0 := by
    have := hp.coeff_zero 1
    rw [h0] at this; exact this
  have c1 : p.coeff 1 = 1 := by
    have := hp.hasFPowerSeriesAt.deriv
    rw [h1] at this; exact this.symm
  have hd : (0:ℝ) < e/2/(N+1) := by positivity
  choose a ha using fun j : Fin N =>
    pt_dense (ball (p.coeff (j.val+2)) (e/2/(N+1))) isOpen_ball ⟨_, mem_ball_self hd⟩
  refine ⟨N, a, fun z hz => ?_⟩
  have h2 := hN z (by simp only [mem_ball, dist_zero_right]; exact hz.trans_lt hW1)
  rw [zero_add] at h2
  have h3 : p.partialSum (N+2) z = z + ∑ j : Fin N, p.coeff (j.val+2) * z^(j.val+2) := by
    unfold FormalMultilinearSeries.partialSum
    simp only [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul]
    rw [Finset.sum_range_succ', Finset.sum_range_succ', c0, c1, Fin.sum_univ_eq_sum_range
      (fun j => p.coeff (j+2) * z^(j+2)) N]
    simp only [zero_add, pow_one, mul_one, mul_zero, add_zero]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h4 : dist (poly N a z) (p.partialSum (N+2) z) ≤ e/2 := by
    rw [h3, poly, dist_eq_norm, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    have : ∀ j ∈ (Finset.univ : Finset (Fin N)),
        ‖pt (a j) * z^(j.val+2) - p.coeff (j.val+2) * z^(j.val+2)‖ ≤ e/2/(N+1) := by
      intro j _
      rw [← sub_mul, norm_mul, norm_pow]
      have h5 := ha j
      rw [mem_ball, dist_eq_norm] at h5
      have h6 : ‖z‖^(j.val+2) ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
      exact (mul_le_of_le_one_right (norm_nonneg _) h6).trans h5.le
    refine (norm_sum_le_of_le _ this).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  rw [dist_comm] at h2
  linarith [dist_triangle (poly N a z) (p.partialSum (N+2) z) (g z)]

lemma to_cert (R : ℝ) (h : ¬ guaranteed R) : certificate R := by
  unfold guaranteed at h
  push Not at h
  obtain ⟨f, hf, hf1, r, hr, hrR, hno⟩ := h
  obtain ⟨s, hrs, hsR⟩ := exists_rat_btwn hrR
  have hs : (0:ℝ) < s := hr.trans hrs
  obtain ⟨c, hc1, hc2⟩ := exists_between ((div_lt_one hs).mpr hrs)
  have hc : 0 < c := (div_pos hr hs).trans hc1
  have hcC : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hts : r / c < s := by
    rw [div_lt_iff₀ hs] at hc1
    rw [div_lt_iff₀ hc]; linarith
  have ht : 0 < r / c := div_pos hr hc
  set t := r / c with htd
  let g : ℂ → ℂ := fun z => (f (c * z) - f 0) / c
  have maps : ∀ z ∈ ball (0:ℂ) (1/c), (c:ℂ) * z ∈ ball (0:ℂ) 1 := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
    rw [lt_div_iff₀ hc] at hz; linarith
  have hT : 1 < 1/c := by rw [lt_div_iff₀ hc]; linarith
  have hg : DifferentiableOn ℂ g (ball 0 (1/c)) :=
    ((hf.comp (by fun_prop) maps).sub_const _).div_const _
  have hg1 : deriv g 0 = 1 := by
    have h1 : HasDerivAt f 1 (c * (0:ℂ)) := by
      rw [mul_zero, ← hf1]
      exact (hf.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
    have h2 : HasDerivAt (fun z : ℂ => (c:ℂ) * z) c 0 := by
      simpa using (hasDerivAt_id (0:ℂ)).const_mul (c:ℂ)
    have h3 := ((h1.comp (0:ℂ) h2).sub_const (f 0)).div_const (c:ℂ)
    have h4 : HasDerivAt g (1 * (c:ℂ) / c) 0 := h3
    rw [h4.deriv]; field_simp
  have hsub : closedBall (0:ℂ) 1 ⊆ ball 0 (1/c) := closedBall_subset_ball hT
  let K := g '' closedBall 0 1
  have hK : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn (hg.continuousOn.mono hsub)
  have hKne : K.Nonempty := ⟨g 0, 0, by simp, rfl⟩
  have hole : ∀ w : ℂ, ∃ u : Pair, pt u ∉ K ∧ dist w (pt u) < t := by
    intro w
    obtain ⟨u, hu⟩ := pt_dense (ball w t ∩ Kᶜ) (isOpen_ball.inter hK.isClosed.isOpen_compl) (by
      by_contra hne
      apply hno (c * w + f 0)
      intro y hy
      have hy2 : (y - f 0)/c ∈ ball w t := by
        rw [mem_ball, dist_eq_norm] at hy ⊢
        have : (y - f 0)/c - w = (y - (c*w + f 0))/c := by field_simp; ring
        rw [this, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, htd]
        gcongr
      have hy3 : (y - f 0)/c ∈ K := by
        by_contra hn
        exact hne ⟨_, hy2, hn⟩
      obtain ⟨z, hz, hzy⟩ := hy3
      refine ⟨c * z, maps z (hsub hz), ?_⟩
      have hzy' : (f (c * z) - f 0) / c = (y - f 0)/c := hzy
      rw [div_left_inj' hcC] at hzy'
      exact sub_left_injective hzy')
    exact ⟨u, hu.2, by rw [dist_comm]; exact hu.1⟩
  choose u hu1 hu2 using hole
  obtain ⟨F, hFK, hF⟩ := hK.elim_nhds_subcover (fun w => ball (pt (u w)) t)
    (fun w _ => isOpen_ball.mem_nhds (hu2 w))
  classical
  let H : Finset Pair := F.image u
  have hpos : ∀ v ∈ H, 0 < infDist (pt v) K := by
    intro v hv
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv
    exact (hK.isClosed.notMem_iff_infDist_pos hKne).mp (hu1 w)
  have hev : ∀ᶠ e : ℝ in 𝓝[>] 0, (∀ v ∈ H, 2 * e < infDist (pt v) K) ∧ 2 * e < s - t ∧ 0 < e := by
    have aux : ∀ d : ℝ, 0 < d → ∀ᶠ e : ℝ in 𝓝[>] 0, 2 * e < d := by
      intro d hd
      filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < d/2 by linarith)] with e he
      linarith [he.2]
    refine ((Filter.eventually_all_finset H).mpr fun v hv => aux _ (hpos v hv)).and
      ((aux _ (by linarith)).and self_mem_nhdsWithin)
  obtain ⟨e, he1, he2, he⟩ := hev.exists
  obtain ⟨n, a, ha⟩ := approx g (1/c) hT hg (by simp [g]) hg1 e he
  obtain ⟨k, hk⟩ := exists_nat_gt (bound n a * 2 / e)
  have hk0 : (0:ℝ) < k := lt_of_le_of_lt (by have := bound_pos n a; positivity) hk
  have hke : bound n a * (2/k) < e := by
    rw [div_lt_iff₀ he] at hk
    rw [mul_div_assoc', div_lt_iff₀ hk0]; linarith
  refine ⟨s, n, k, a, H, by exact_mod_cast hs, hsR, by exact_mod_cast hk0, fun z hz => ?_⟩
  have hz1 := mesh_norm k z hz
  have hzK : g z ∈ K := ⟨z, by simpa using hz1, rfl⟩
  have hd := ha z hz1
  constructor
  · intro v hv
    have h1 := he1 v hv
    have h2 := infDist_le_dist_of_mem (x := pt v) hzK
    have h3 := dist_triangle (pt v) (poly n a z) (g z)
    rw [dist_comm (pt v) (poly n a z)] at h3
    linarith
  · obtain ⟨w, hw, hwz⟩ := Set.mem_iUnion₂.mp (hF hzK)
    refine ⟨u w, Finset.mem_image_of_mem _ hw, ?_⟩
    rw [mem_ball] at hwz
    linarith [dist_triangle (poly n a z) (g z) (pt (u w))]

end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_mse_3611711.main := by
  intro R
  exact ⟨OMA_H_O.to_cert R, OMA_H_O.cert_to R⟩
