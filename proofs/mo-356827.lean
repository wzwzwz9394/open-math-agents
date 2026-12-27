import OMAStatements.S_mo_356827

section
open OMA.S_mo_356827 intervalIntegral MeasureTheory Set
open scoped ContDiff

namespace Work356827

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]

theorem diff {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (G : P × ℝ → F)
    (hG : ContDiff ℝ ∞ G) (x : P) : HasFDerivAt (fun z => ∫ s in 0..1, G (z, s))
      (∫ s in 0..1, (fderiv ℝ G (x, s)).comp (.inl ℝ P ℝ)) x := by
  have cD : Continuous fun q : P × ℝ => (fderiv ℝ G q).comp (.inl ℝ P ℝ) :=
    (hG.continuous_fderiv (by simp)).clm_comp continuous_const
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x 1).prod
    (isCompact_uIcc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn cD.continuousOn
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.closedBall_mem_nhds x one_pos)
    (.of_forall fun z => (hG.continuous.comp (.prodMk_right z)).aestronglyMeasurable)
    ((hG.continuous.comp (.prodMk_right x)).intervalIntegrable _ _)
    (cD.comp (.prodMk_right x)).aestronglyMeasurable
    (.of_forall fun s hs z hz => hC (z, s) ⟨hz, uIoc_subset_uIcc hs⟩) intervalIntegrable_const
    (.of_forall fun s _ z _ =>
      (hG.differentiable (by simp) (z, s)).hasFDerivAt.comp z (hasFDerivAt_prodMk_left z s))

theorem smoothN {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (G : P × ℝ → F) (hG : ContDiff ℝ ∞ G) (n : ℕ) :
    ContDiff ℝ n fun z => ∫ s in 0..1, G (z, s) := by
  induction n generalizing F G with
  | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun x => (diff G hG x).continuousAt)
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_hasFDerivAt]
    exact ⟨_, ih (fun q => (fderiv ℝ G q).comp (.inl ℝ P ℝ))
      ((contDiff_infty_iff_fderiv.1 hG).2.clm_comp contDiff_const), diff G hG⟩

theorem sw {f : ℝ → ℝ → ℂ} (h : Smooth2 f) : Smooth2 fun x y => f y x :=
  h.comp (contDiff_snd.prodMk contDiff_fst)

theorem dX {f : ℝ → ℝ → ℂ} (h : Smooth2 f) (x y : ℝ) :
    HasDerivAt (fun u => f u y) (deriv (fun u => f u y) x) x :=
  ((h.comp (contDiff_prodMk_left y)).differentiable (by simp) x).hasDerivAt

theorem dY {f : ℝ → ℝ → ℂ} (h : Smooth2 f) (x y : ℝ) :
    HasDerivAt (fun v => f x v) (deriv (fun v => f x v) y) y :=
  dX (sw h) y x

theorem smX {f : ℝ → ℝ → ℂ} (h : Smooth2 f) : Smooth2 fun x y => deriv (fun u => f u y) x :=
  (ContDiff.fderiv (f := fun (p : ℝ × ℝ) u => f u p.2) (h.comp (contDiff_snd.prodMk contDiff_fst.snd))
    contDiff_fst (by rfl)).clm_apply contDiff_const

theorem smY {f : ℝ → ℝ → ℂ} (h : Smooth2 f) : Smooth2 fun x y => deriv (fun v => f x v) y :=
  sw (smX (sw h))

theorem II {f : ℝ → ℝ → ℂ} (h : Smooth2 f) (x : ℝ) : IntervalIntegrable (f x) volume 0 1 :=
  (h.comp (contDiff_prodMk_right x)).continuous.intervalIntegrable _ _

theorem derivPer {g : ℝ → ℂ} (h : ∀ y, g (y + 1) = g y) (y : ℝ) : deriv g (y + 1) = deriv g y := by
  rw [← deriv_comp_add_const, funext h]

theorem smDiv {u v : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (h : ∀ y, v y ≠ 0) :
    ContDiff ℝ ∞ fun y => u y / v y := by
  simp_rw [div_eq_mul_inv]
  exact hu.mul (hv.inv h)

theorem ldSmooth {g : ℝ → ℂ} (h : Clutch g) : ContDiff ℝ ∞ fun y => deriv g y / g y :=
  smDiv (contDiff_infty_iff_deriv.1 h.1).2 h.1 h.2.2

theorem prim {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun y => ∫ t in 0..y, f t :=
  contDiff_infty_iff_deriv.2 ⟨fun y => (hf.continuous.integral_hasStrictDerivAt 0 y).hasDerivAt.differentiableAt,
    by rw [show deriv (fun y => ∫ t in 0..y, f t) = f from funext (hf.continuous.deriv_integral _ 0)]
       exact hf⟩

theorem per {f : ℝ → ℂ} (hf : Continuous f) (hp : ∀ x, f (x + 1) = f x) (y : ℝ) :
    ∫ t in 0..y + 1, f t = (∫ t in 0..y, f t) + ∫ t in 0..1, f t := by
  rw [Function.Periodic.intervalIntegral_add_eq_add hp 0 y fun _ _ => hf.intervalIntegrable _ _, zero_add]

noncomputable def lift (g : ℝ → ℂ) (y : ℝ) : ℂ := ∫ t in 0..y, deriv g t / g t

noncomputable def W (g : ℝ → ℂ) : ℂ := lift g 1

theorem liftExp {g : ℝ → ℂ} (h : Clutch g) (y : ℝ) : g y = g 0 * Complex.exp (lift g y) := by
  have hd : ∀ y, HasDerivAt (fun y => g y * Complex.exp (-lift g y)) 0 y := fun y =>
    ((h.1.differentiable (by simp) y).hasDerivAt.mul (HasDerivAt.neg (f := lift g)
      ((ldSmooth h).continuous.integral_hasStrictDerivAt 0 y).hasDerivAt).cexp).congr_deriv
      (by linear_combination (-Complex.exp ((-lift g) y)) * div_mul_cancel₀ (deriv g y) (h.2.2 y))
  have := is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt) (fun z => (hd z).deriv) y 0
  simp only [show lift g 0 = 0 from integral_same, neg_zero, Complex.exp_zero, mul_one] at this
  rw [← this, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

theorem pi2 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := Complex.two_pi_I_ne_zero

theorem winding {g : ℝ → ℂ} (h : Clutch g) : ∃ k : ℤ, W g = k * (2 * Real.pi * Complex.I) :=
  Complex.exp_eq_one_iff.1 (mul_left_cancel₀ (h.2.2 0)
    (by rw [mul_one, W, ← liftExp h 1]; simpa using h.2.1 0))

theorem Wdiv {g g' : ℝ → ℂ} (h : Clutch g) (h' : Clutch g') :
    Clutch (fun y => g' y / g y) ∧ W (fun y => g' y / g y) = W g' - W g := by
  refine ⟨⟨smDiv h'.1 h.1 h.2.2, fun y => by simp only [h.2.1, h'.2.1],
    fun y => div_ne_zero (h'.2.2 y) (h.2.2 y)⟩, ?_⟩
  simp only [W, lift]
  rw [← intervalIntegral.integral_sub ((ldSmooth h').continuous.intervalIntegrable _ _)
    ((ldSmooth h).continuous.intervalIntegrable _ _)]
  exact integral_congr fun y _ => logDeriv_div y (h'.2.2 y) (h.2.2 y)
    (h'.1.differentiable (by simp) y) (h.1.differentiable (by simp) y)

theorem connExists {g : ℝ → ℂ} (h : Clutch g) :
    Conn g (fun _ _ => 0) (fun x y => -(x : ℂ) * (deriv g y / g y)) :=
  ⟨contDiff_const, (Complex.ofRealCLM.contDiff.comp contDiff_fst).neg.mul ((ldSmooth h).comp contDiff_snd),
    fun _ _ => rfl, fun x y => by simp only [derivPer h.2.1, h.2.1], fun _ _ => rfl,
    fun x y => by push_cast; ring⟩

theorem totC (K : ℝ → ℝ → ℂ) :
    total K = -(∫ x in 0..1, ∫ y in 0..1, K x y) / (2 * Real.pi * Complex.I) := by
  simp only [total, div_eq_mul_inv, mul_inv, Complex.inv_I]
  ring

theorem totalW {g : ℝ → ℂ} {a b : ℝ → ℝ → ℂ} (hc : Conn g a b) :
    total (curv a b) = W g / (2 * Real.pi * Complex.I) := by
  obtain ⟨ha, hb, ha1, -, -, hb2⟩ := hc
  have e1 : ∀ x, ∫ y in 0..1, curv a b x y = ∫ y in 0..1, deriv (fun u => b u y) x := fun x => by
    simp only [curv]
    rw [intervalIntegral.integral_sub (II (smX hb) x) (II (smY ha) x),
      integral_eq_sub_of_hasDerivAt (fun y _ => dY ha x y) (II (smY ha) x)]
    simp [← ha1 x 0]
  have e2 : ∀ y, ∫ x in 0..1, deriv (fun u => b u y) x = -(deriv g y / g y) := fun y => by
    rw [integral_eq_sub_of_hasDerivAt (fun x _ => dX hb x y) (II (sw (smX hb)) y), ← zero_add (1 : ℝ),
      hb2]
    ring
  rw [totC]
  simp_rw [e1]
  rw [intervalIntegral_intervalIntegral_swap]
  · simp_rw [e2, intervalIntegral.integral_neg, neg_neg, W, lift]
  · exact ((smX hb).continuous.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

theorem obstruction {g : ℝ → ℂ} (h : Clutch g) : (∃ s, Sec g s ∧ ∀ x y, s x y ≠ 0) ↔ W g = 0 := by
  refine ⟨fun ⟨s, ⟨hs, hs1, hs2⟩, h0⟩ => ?_, fun hW => ⟨fun x y => Complex.exp (x * (Complex.log (g 0) +
    lift g y)), ⟨((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul (contDiff_const.add
    ((prim (ldSmooth h)).comp contDiff_snd))).cexp, fun x y => by
    simp only [show lift g (y + 1) = lift g y + W g from
      per (ldSmooth h).continuous (fun x => by simp only [derivPer h.2.1, h.2.1]) y, hW, add_zero],
    fun x y => by
    simp only [← Complex.exp_add, show g y = Complex.exp (Complex.log (g 0) + lift g y) by
      rw [Complex.exp_add, Complex.exp_log (h.2.2 0), ← liftExp h]]
    push_cast
    ring_nf⟩, fun _ _ => Complex.exp_ne_zero _⟩⟩
  have hcl : ∀ x, Clutch (s x) := fun x => ⟨hs.comp (contDiff_prodMk_right x), hs1 x, h0 x⟩
  choose k hk using fun x => winding (hcl x)
  have H : Continuous fun x => W (s x) := continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x y => deriv (s x) y / s x y) ((smY hs).continuous.div hs.continuous fun p => h0 p.1 p.2) 0 1
  have := (Wdiv (hcl 0) (hcl 1)).2
  rw [hk 1, hk 0, PreconnectedSpace.constant (f := k) (x := 1) (y := 0) inferInstance
    (Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 ((Complex.continuous_re.comp
      (H.div_const (2 * Real.pi * Complex.I))).congr fun x => by simp [hk x, Real.pi_ne_zero])),
    sub_self] at this
  rwa [show (fun y => s 1 y / s 0 y) = g from
    funext fun y => (div_eq_iff (h0 0 y)).2 (by simpa using hs2 0 y)] at this

noncomputable def model (k : ℤ) (y : ℝ) : ℂ := Complex.exp (k * (2 * Real.pi * Complex.I) * y)

theorem modelClutch (k : ℤ) :
    Clutch (model k) ∧ ∀ y, deriv (model k) y / model k y = k * (2 * Real.pi * Complex.I) := by
  refine ⟨⟨(contDiff_const.mul Complex.ofRealCLM.contDiff).cexp, fun y => ?_,
    fun _ => Complex.exp_ne_zero _⟩, fun y => ?_⟩
  · unfold model
    push_cast
    rw [mul_add, Complex.exp_add, mul_one, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · have h2 : HasDerivAt (model k) _ y := (Complex.ofRealCLM.hasDerivAt.const_mul _).cexp
    rw [h2.deriv]
    simp [model]

end Work356827

open Work356827

theorem OMA.solution : type_of% @OMA.S_mo_356827.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g h
    refine ⟨⟨_, _, connExists h⟩, fun a b s ⟨ha, hb, ha1, hb1, ha2, hb2⟩ ⟨hs, hs1, hs2⟩ =>
      ⟨⟨(smX hs).add (ha.mul hs), fun x y => by simp only [hs1, ha1], fun x y => ?_⟩,
        ⟨(smY hs).add (hb.mul hs), fun x y => by simp only [derivPer (hs1 x), hs1, hb1], fun x y => ?_⟩⟩⟩
    · simp only [← deriv_comp_add_const, hs2, deriv_const_mul_field, ha2]
      ring
    · have e : deriv (fun v => g v * s x v) y = deriv g y * s x y + g y * deriv (fun v => s x v) y :=
        ((h.1.differentiable (by simp) y).hasDerivAt.mul (dY hs x y)).deriv
      simp only [hs2, e, hb2]
      field_simp [h.2.2 y]
      ring
  · intro g h
    obtain ⟨k, hk⟩ := winding h
    exact ⟨k, fun a b hc => by rw [totalW hc, hk, mul_div_cancel_right₀ _ pi2],
      by rw [obstruction h, hk, mul_eq_zero, or_iff_left pi2, Int.cast_eq_zero]⟩
  · exact fun k => ⟨model k, (modelClutch k).1, fun a b hc => by
      simp [totalW hc, W, lift, (modelClutch k).2, Real.pi_ne_zero]⟩
  · intro g g' h h'
    trans W g = W g'
    · rw [eq_comm, ← sub_eq_zero, ← (Wdiv h h').2, ← obstruction (Wdiv h h').1]
      exact ⟨fun ⟨s, hs, h0, hs1, hs2⟩ => ⟨s, ⟨hs, hs1, fun x y => by
        rw [div_mul_eq_mul_div, eq_div_iff (h.2.2 y), hs2]⟩, h0⟩, fun ⟨s, ⟨hs, hs1, hs2⟩, h0⟩ =>
        ⟨s, hs, h0, hs1, fun x y => by rw [hs2, div_mul_eq_mul_div, div_mul_cancel₀ _ (h.2.2 y)]⟩⟩
    · exact ⟨fun e a b a' b' hc hc' => by rw [totalW hc, totalW hc', e], fun e => (div_left_inj' pi2).1
        (by rw [← totalW (connExists h), ← totalW (connExists h')]; exact e _ _ _ _ (connExists h) (connExists h'))⟩
  · intro K hK h1 h2
    refine ⟨fun ⟨g, a, b, h, hc, e⟩ => ?_, fun ⟨k, hk⟩ => ?_⟩
    · obtain ⟨k, hk⟩ := winding h
      exact ⟨k, by rw [show K = curv a b from funext fun x => funext fun y => (e x y).symm, totalW hc, hk,
        mul_div_cancel_right₀ _ pi2]⟩
    · have cK : ∀ x, Continuous (K x) := fun x => (hK.comp (contDiff_prodMk_right x)).continuous
      have sA : ContDiff ℝ ∞ fun p : ℝ × ℝ => ∫ t in 0..p.2, K p.1 t := by
        have e : ∀ x y : ℝ, ∫ t in 0..y, K x t = (y : ℂ) * ∫ s in 0..1, K x (y * s) := fun x y => by
          rw [← Complex.real_smul, smul_integral_comp_mul_left, mul_zero, mul_one]
        simp_rw [e]
        exact (Complex.ofRealCLM.contDiff.comp contDiff_snd).mul (contDiff_infty.2
          (smoothN (fun q : (ℝ × ℝ) × ℝ => K q.1.1 (q.1.2 * q.2))
            (hK.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.mul contDiff_snd)))))
      have hs : ContDiff ℝ ∞ fun x => ∫ t in 0..1, K x t := sA.comp (contDiff_prodMk_left 1)
      rw [totC, div_eq_iff pi2, neg_eq_iff_eq_neg] at hk
      exact ⟨model k, fun x y => y * (∫ t in 0..1, K x t) - ∫ t in 0..y, K x t,
        fun x _ => ∫ t in 0..x, ∫ s in 0..1, K t s, (modelClutch k).1,
        ⟨((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul (hs.comp contDiff_fst)).sub sA,
          (prim hs).comp contDiff_fst, fun x y => by simp only [per (cK x) (h2 x)]; push_cast; ring,
          fun _ _ => rfl, fun x y => by simp only [h1], fun x y => by
          simp only [per hs.continuous fun x => by simp only [h1], hk, (modelClutch k).2]; ring⟩,
        fun x y => by
          have da : HasDerivAt (fun v : ℝ => (v : ℂ) * (∫ t in 0..1, K x t) - ∫ t in 0..v, K x t)
              (1 * (∫ t in 0..1, K x t) - K x y) y :=
            (Complex.ofRealCLM.hasDerivAt.mul_const _).sub ((cK x).integral_hasStrictDerivAt 0 y).hasDerivAt
          simp only [curv]
          rw [hs.continuous.deriv_integral, da.deriv]
          ring⟩

end
