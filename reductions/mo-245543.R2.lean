import OMAStatements.S_mo_245543

-- Credit: @PythonProgrammer77
namespace OMA.R_mo_245543_R2


/-!
Real smoothness of functions holomorphic on a neighborhood in several complex variables.
Average over the complex lines through the evaluation point, then switch the order of
integration to reproduce the function by a smooth compactly supported convolution.
No global regularity outside the neighborhood is required.
-/
open Metric Set Filter Topology MeasureTheory Real
open scoped ContDiff Convolution
noncomputable section
namespace HolomorphicSmooth
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [MeasurableSpace H] [BorelSpace H]
variable [InnerProductSpace ℝ H] [IsScalarTower ℝ ℂ H] [FiniteDimensional ℝ H]

lemma rotate (a : ℂ) (ha : ‖a‖ = 1) (g : H → ℂ) :
    (∫ z : H, g (a • z)) = ∫ z : H, g z := by
  have hn : a ≠ 0 := norm_ne_zero_iff.mp (ha.symm ▸ one_ne_zero)
  let e : H ≃ₗᵢ[ℝ] H := {
    (LinearEquiv.smulOfNeZero ℂ H a hn).restrictScalars ℝ with
    norm_map' := fun z => by change ‖a • z‖ = ‖z‖; rw [norm_smul,ha,one_mul] }
  exact e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding g

lemma radial (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] {r : ℝ} (hr : 0 < r) :
    ∃ b : H → ℝ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ (0 < ∫ z, b z) ∧
      (∀ x y : H, ‖x‖ = ‖y‖ → b x = b y) ∧ (∀ x, r ≤ ‖x‖ → b x = 0) := by
  let f : ContDiffBump (0 : ℝ) := ⟨r^2/2,r^2,by positivity,by nlinarith⟩
  let b := fun x : H => f (‖x‖ ^ 2)
  have hb : ContDiff ℝ ∞ b := f.contDiff.comp (contDiff_norm_sq ℝ)
  have he (x : H) (hx : r ≤ ‖x‖) : b x = 0 := by
    apply f.zero_of_le_dist
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ hr.le hx _
  have hc : HasCompactSupport b := HasCompactSupport.intro (isCompact_closedBall (0:H) r)
    (fun z hz => he z (by rw [mem_closedBall,dist_zero_right,not_le] at hz;exact hz.le))
  refine ⟨b,hb,hc,?_,fun x y h => by simp only [b,h],he⟩
  apply integral_pos_of_integrable_nonneg_nonzero (x := (0:H)) hb.continuous
    (hb.continuous.integrable_of_hasCompactSupport hc) (fun x => f.nonneg)
  simpa only [b,norm_zero,ne_eq,zero_pow (by decide : 2 ≠ 0)] using
    (show f 0 ≠ 0 from (show f 0 = 1 from f.eventuallyEq_one.eq_of_nhds).symm ▸ one_ne_zero)

lemma swap (b : H → ℝ) (hc : HasCompactSupport b) (G : ℝ → H → ℂ)
    (hg : Continuous (Function.uncurry G)) (hgb : ∀ θ z, b z = 0 → G θ z = 0) :
    (∫ θ in (0:ℝ)..2*π, ∫ z, G θ z) = ∫ z, ∫ θ in (0:ℝ)..2*π, G θ z := by
  have he (g : ℝ → ℂ) : (∫ θ in (0:ℝ)..2*π, g θ) = ∫ θ : Icc (0:ℝ) (2*π), g θ ∂(Measure.comap Subtype.val volume) := by
    rw [intervalIntegral.integral_of_le (by positivity), integral_subtype_comap measurableSet_Icc,
        integral_Icc_eq_integral_Ioc]
  simp_rw [he]
  have : IsFiniteMeasureOnCompacts (Measure.comap (Subtype.val : Icc (0:ℝ) (2*π) → ℝ) volume) :=
    IsFiniteMeasureOnCompacts.comap' volume continuous_subtype_val
      (MeasurableEmbedding.subtype_coe measurableSet_Icc)
  apply integral_integral_swap_of_hasCompactSupport
  · exact hg.comp (continuous_subtype_val.prodMap continuous_id)
  · apply HasCompactSupport.intro (isCompact_univ.prod (show IsCompact (tsupport b) from hc))
    intro p hp
    apply hgb
    by_contra hn
    exact hp ⟨mem_univ _,subset_tsupport b hn⟩

lemma line {g : H → ℂ} (x z : H) {r : ℝ}
    (hd : ∀ w ∈ ball x r, DifferentiableAt ℂ g w) (hz : ‖z‖ < r) :
    (∫ θ in (0:ℝ)..2*π, g (x - circleMap 0 1 θ • z)) = (2 * π) • g x := by
  have hd' : DiffContOnCl ℂ (fun t : ℂ => g (x - t • z)) (ball 0 |(1:ℝ)|) := by
    apply DifferentiableOn.diffContOnCl
    rw [abs_one,closure_ball _ (by norm_num : (1:ℝ) ≠ 0)]
    intro t ht
    rw [mem_closedBall,dist_zero_right] at ht
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.comp t (hd (x - t • z) ?_) (by fun_prop : DifferentiableAt ℂ (fun a : ℂ => x - a • z) t)
    rw [mem_ball,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans_lt hz
  have h := hd'.circleAverage
  rw [circleAverage, zero_smul,sub_zero, inv_smul_eq_iff₀ (by positivity)] at h
  exact h

lemma average (b : H → ℝ) (hc : HasCompactSupport b) (hb : Continuous b)
    (hrad : ∀ x y : H, ‖x‖ = ‖y‖ → b x = b y) {r : ℝ}
    (hs : ∀ x, r ≤ ‖x‖ → b x = 0) {g : H → ℂ} (hg : Continuous g) (x : H)
    (hd : ∀ w ∈ ball x r, DifferentiableAt ℂ g w) :
    (∫ z, b z • g (x - z)) = (∫ z, b z) • g x := by
  let G := fun (θ : ℝ) (z : H) => b z • g (x - circleMap 0 1 θ • z)
  have hcirc := continuous_circleMap (0:ℂ) 1
  have he := swap b hc G (by unfold Function.uncurry G; fun_prop)
    (fun θ z hz => by simp only [G,hz,zero_smul])
  have ht (θ : ℝ) : (∫ z, G θ z) = ∫ z, b z • g (x - z) := by
    have hn : ‖circleMap 0 1 θ‖ = 1 := by simp [norm_circleMap_zero]
    rw [← rotate _ hn (fun z => b z • g (x - z))]
    apply integral_congr_ae
    filter_upwards with z
    exact congrArg (· • g (x - circleMap 0 1 θ • z))
      (hrad z _ (by rw [norm_smul, hn, one_mul]))
  have hz (z : H) : (∫ θ in (0:ℝ)..2*π, G θ z) = b z • ((2*π) • g x) := by
    unfold G
    rw [intervalIntegral.integral_smul]
    by_cases h : b z = 0
    · rw [h,zero_smul,zero_smul]
    rw [line x z hd (lt_of_not_ge (fun h' => h (hs z h')))]
  simp_rw [ht,hz] at he
  rw [intervalIntegral.integral_const,sub_zero,integral_smul_const,smul_comm (∫ z,b z)] at he
  exact (smul_right_injective ℂ (by positivity : (2:ℝ)*π ≠ 0)) he

theorem smooth {x : H} {f : H → ℂ} (hf : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ f z) :
    ContDiffAt ℝ ∞ f x := by
  obtain ⟨R,hR,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hf
  let r := R / 4
  have hr : 0 < r := by unfold r; positivity
  have hR' : R = 4*r := by unfold r; ring
  let u : ContDiffBump x := ⟨2*r,3*r,by positivity,by linarith⟩
  let g := fun z => u z • f z
  have hg : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z ∈ closedBall x R
    · have hd : DifferentiableAt ℂ f z := hsub hz
      exact u.continuous.continuousAt.smul hd.continuousAt
    · apply (continuousAt_const (y := (0:ℂ))).congr
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with w hw
      have hw' : R < dist w x := lt_of_not_ge hw
      change (0:ℂ) = u w • f w
      rw [u.zero_of_le_dist (show 3*r ≤ dist w x by linarith), zero_smul]
  have he (z : H) (hz : z ∈ ball x (2*r)) : g z = f z := by
    rw [show g z = u z • f z from rfl, u.one_of_mem_closedBall (ball_subset_closedBall hz),one_smul]
  obtain ⟨b,hb,hc,hm,hrad,hs⟩ := radial H hr
  have hconv := hc.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ (E:=ℂ) ℝ)
    hb (hg.locallyIntegrable (μ := volume))
  apply (hconv.const_smul (∫ z,b z)⁻¹).contDiffAt.congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds x hr] with y hy
  have hd : ∀ w ∈ ball y r, DifferentiableAt ℂ g w := by
    intro w hw
    have hw' : w ∈ ball x (2*r) := ball_subset_ball' (by
      rw [mem_ball] at hy;linarith : r + dist y x ≤ 2*r) hw
    have hd' : DifferentiableAt ℂ f w :=
      hsub (ball_subset_closedBall (ball_subset_ball (by linarith : 2*r ≤ R) hw'))
    exact hd'.congr_of_eventuallyEq (eventuallyEq_of_mem (isOpen_ball.mem_nhds hw') he)
  change f y = (∫ z,b z)⁻¹ • ∫ z, b z • g (y - z)
  rw [average b hc hb.continuous hrad hs hg y hd,inv_smul_smul₀ hm.ne',
    he y (ball_subset_ball (by linarith : r ≤ 2*r) hy)]

theorem scalar {n : ℕ} {x : Fin n → ℂ} {f : (Fin n → ℂ) → ℂ}
    (hf : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ f z) : ContDiffAt ℝ ∞ f x := by
  let e : EuclideanSpace ℂ (Fin n) ≃L[ℂ] (Fin n → ℂ) :=
    PiLp.continuousLinearEquiv 2 ℂ (fun _ => ℂ)
  let := InnerProductSpace.complexToReal (G := EuclideanSpace ℂ (Fin n))
  have hd : ∀ᶠ z in 𝓝 (e.symm x), DifferentiableAt ℂ (f ∘ e) z := by
    have h : Tendsto e (𝓝 (e.symm x)) (𝓝 x) := by
      simpa only [e.apply_symm_apply] using e.continuous.tendsto (e.symm x)
    filter_upwards [h.eventually hf] with z hz
    exact hz.comp z e.differentiableAt
  have he := (smooth hd).comp x (e.symm.contDiff.restrict_scalars ℝ).contDiffAt
  simpa only [Function.comp_assoc,
    ContinuousLinearEquiv.self_comp_symm, Function.comp_id] using he

theorem vector {n m : ℕ} {x : Fin n → ℂ} {f : (Fin n → ℂ) → Fin m → ℂ}
    (hf : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ f z) : ContDiffAt ℝ ∞ f x := by
  rw [contDiffAt_pi]
  intro i
  apply scalar
  filter_upwards [hf] with z hz
  exact (differentiableAt_pi.mp hz) i

end HolomorphicSmooth
end


/-!
Real alternating forms on paired complex frames. Change of complex frame multiplies
the real evaluation by a squared modulus. Reduce to a compact set by taking a
unitary frame of the image. Summing finitely many pulled back volume forms then
produces a form strictly positive on every complex plane of the given dimension.
-/
open OMA.S_mo_245543
open Set Filter Topology Module
open scoped ContDiff Matrix
noncomputable section
namespace FrameOrder
variable {n m p : ℕ} {X : Type} [TopologicalSpace X]

lemma paired (p : ℕ) : ∃ b : Basis (Fin (2 * p)) ℝ (E p),
    (∀ i, b (evenSlot i) = Pi.basisFun ℂ (Fin p) i) ∧
    (∀ i, b (oddSlot i) = Complex.I • Pi.basisFun ℂ (Fin p) i) := by
  let e := Pi.basisFun ℂ (Fin p)
  let index : Fin (2*p) → Fin p := fun i => ⟨i.val / 2,by omega⟩
  let v := fun i : Fin (2*p) =>
    if i.val % 2 = 0 then e (index i) else Complex.I • e (index i)
  have he (i : Fin p) : v (evenSlot i) = e i := by
    have hi : index (evenSlot i) = i := Fin.ext (by simp [index,evenSlot])
    unfold v
    rw [hi,if_pos (by simp [evenSlot])]
  have ho (i : Fin p) : v (oddSlot i) = Complex.I • e i := by
    have hi : index (oddSlot i) = i := Fin.ext (by simp only [index,oddSlot];omega)
    unfold v
    rw [hi,if_neg (by simp only [oddSlot];omega)]
  let S := Submodule.span ℝ (range v)
  have hspan : ⊤ ≤ S := by
    intro x _
    rw [← e.sum_repr x]
    apply S.sum_mem
    intro i _
    have he' : e i ∈ S := Submodule.subset_span ⟨_,he i⟩
    have ho' : Complex.I • e i ∈ S := Submodule.subset_span ⟨_,ho i⟩
    generalize (e.repr x) i = a
    rw [← Complex.re_add_im a,add_smul,mul_smul,Complex.coe_smul,Complex.coe_smul]
    exact S.add_mem (S.smul_mem _ he') (S.smul_mem _ ho')
  have hdim : Fintype.card (Fin (2*p)) = finrank ℝ (E p) := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (E p),Complex.finrank_real_complex,
      finrank_pi,Fintype.card_fin,Fintype.card_fin]
  refine ⟨basisOfTopLeSpanOfCardEqFinrank v hspan hdim,?_,?_⟩
  · rw [coe_basisOfTopLeSpanOfCardEqFinrank];exact he
  rw [coe_basisOfTopLeSpanOfCardEqFinrank];exact ho

lemma isFrame {b : Basis (Fin (2*p)) ℝ (E p)}
    (he : ∀ i, b (evenSlot i) = Pi.basisFun ℂ (Fin p) i)
    (ho : ∀ i, b (oddSlot i) = Complex.I • Pi.basisFun ℂ (Fin p) i)
    (v : Fin (2*p) → E n) :
    (LinearIndependent ℂ (fun i : Fin p => v (evenSlot i)) ∧
      (∀ i : Fin p, v (oddSlot i) = Complex.I • v (evenSlot i))) ↔
    ∃ L : E p →ₗ[ℂ] E n, Function.Injective L ∧ v = L ∘ b := by
  constructor
  · rintro ⟨hl,hv⟩
    let L := (Pi.basisFun ℂ (Fin p)).constr ℂ (fun i => v (evenSlot i))
    refine ⟨L,?_,?_⟩
    · exact (Pi.basisFun ℂ (Fin p)).injective_constr_of_linearIndependent hl
    funext i
    have h : ∃ j : Fin p, i = evenSlot j ∨ i = oddSlot j := by
      refine ⟨⟨i.val/2,by omega⟩,?_⟩
      simp only [Fin.ext_iff,evenSlot,oddSlot]
      omega
    obtain ⟨j,rfl|rfl⟩ := h
    · rw [Function.comp_apply,he]
      simp only [L,Basis.constr_basis]
    rw [Function.comp_apply,ho,map_smul,hv]
    simp only [L,Basis.constr_basis]
  · rintro ⟨L,hl,rfl⟩
    simp only [Function.comp_apply,he,ho,map_smul]
    exact ⟨(Pi.basisFun ℂ (Fin p)).linearIndependent.map' L (LinearMap.ker_eq_bot.mpr hl),
      fun _ => trivial⟩

lemma detValue (b : Basis (Fin (2*p)) ℝ (E p)) (U : E p →ₗ[ℂ] E p) :
    b.det (U ∘ b) = Complex.normSq (LinearMap.det U) := by
  change b.det ((U.restrictScalars ℝ) ∘ b) = _
  rw [b.det_comp, b.det_self, mul_one, LinearMap.det_restrictScalars,Algebra.norm_complex_eq]
  rfl

lemma scale (b : Basis (Fin (2*p)) ℝ (E p))
    (L : E p →ₗ[ℂ] E n) (U : E p →ₗ[ℂ] E p)
    (g : E n [⋀^Fin (2*p)]→L[ℝ] ℂ) :
    (g (L ∘ U ∘ b)).re = (g (L ∘ b)).re * Complex.normSq (LinearMap.det U) := by
  let f := Complex.reCLM.toLinearMap.compAlternatingMap
    (g.toAlternatingMap.compLinearMap (L.restrictScalars ℝ))
  change f (U ∘ b) = f b * _
  conv_lhs => rw [AlternatingMap.eq_smul_basis_det b f]
  rw [AlternatingMap.smul_apply,smul_eq_mul,detValue]

lemma scale_pos (U : E p →ₗ[ℂ] E p) (hU : Function.Injective U) :
    0 < Complex.normSq (LinearMap.det U) :=
  Complex.normSq_pos.mpr ((U.isUnit_iff_isUnit_det).mp
    ((LinearMap.isUnit_iff_ker_eq_bot U).mpr (LinearMap.ker_eq_bot.mpr hU))).ne_zero

lemma volume (b : Basis (Fin (2*p)) ℝ (E p)) (B : E n →ₗ[ℂ] E p) :
    ∃ g : E n [⋀^Fin (2*p)]→L[ℝ] ℂ, ∀ L : E p →ₗ[ℂ] E n,
      (g (L ∘ b)).re = Complex.normSq (LinearMap.det (B.comp L)) := by
  let f := Complex.ofRealCLM.toLinearMap.compAlternatingMap
    (b.det.compLinearMap (B.restrictScalars ℝ))
  have hf : Continuous f := by
    change Continuous (fun v : Fin (2*p) → E n => (b.det (B ∘ v) : ℂ))
    simp only [Basis.det_apply]
    apply Complex.continuous_ofReal.comp
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    exact (b.coord i).continuous_of_finiteDimensional.comp
      (B.continuous_of_finiteDimensional.comp (continuous_apply j))
  let g : E n [⋀^Fin (2*p)]→L[ℝ] ℂ :=
    { f.toMultilinearMap with
      cont := hf
      map_eq_zero_of_eq' := fun v i j => f.map_eq_zero_of_eq v }
  refine ⟨g,fun L => ?_⟩
  change ((b.det ((B.comp L) ∘ b) : ℂ)).re = _
  rw [Complex.ofReal_re,detValue]

lemma normalized (n p : ℕ) :
    ∃ K : Set (E p →L[ℂ] E n), IsCompact K ∧ (∀ L ∈ K, Function.Injective L) ∧
      ∀ M : E p →ₗ[ℂ] E n, Function.Injective M →
        ∃ L ∈ K, ∃ U : E p →ₗ[ℂ] E p, Function.Injective U ∧ M = L.toLinearMap.comp U := by
  let e := EuclideanSpace.equiv (Fin n) ℂ
  let a := EuclideanSpace.equiv (Fin p) ℂ
  let K : Set (E p →L[ℂ] E n) := {L | ∀ x, ‖e.symm (L x)‖ = ‖a.symm x‖}
  refine ⟨K,?_,?_,?_⟩
  · have hc : IsClosed K := by
      unfold K
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun x => isClosed_eq (by fun_prop) continuous_const
    apply IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E p →L[ℂ] E n)
      (‖e.toContinuousLinearMap‖ * ‖a.symm.toContinuousLinearMap‖)) hc
    intro L hL
    rw [Metric.mem_closedBall,dist_zero_right]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    have he : ‖e (e.symm (L x))‖ ≤ ‖e.toContinuousLinearMap‖ * ‖e.symm (L x)‖ :=
      e.toContinuousLinearMap.le_opNorm _
    rw [e.apply_symm_apply,hL x] at he
    rw [mul_assoc]
    exact he.trans (mul_le_mul_of_nonneg_left (a.symm.toContinuousLinearMap.le_opNorm x)
      (norm_nonneg _))
  · intro L hL x y he
    have h : ‖a.symm (x-y)‖ = 0 := by
      rw [← hL _,map_sub,he,sub_self,map_zero,norm_zero]
    exact sub_eq_zero.mp (a.symm.injective ((norm_eq_zero.mp h).trans (map_zero _).symm))
  intro M hm
  let F := e.symm.toLinearEquiv.toLinearMap.comp M
  have hF : Function.Injective F := e.symm.injective.comp hm
  have hd : finrank ℂ (LinearMap.range F) = p := by
    rw [LinearMap.finrank_range_of_inj hF,finrank_pi,Fintype.card_fin]
  let o := ((stdOrthonormalBasis ℂ (LinearMap.range F)).reindex (finCongr hd)).repr
  let U := a.toLinearEquiv.toLinearMap.comp (o.toLinearEquiv.toLinearMap.comp F.rangeRestrict)
  let J := e.toLinearEquiv.toLinearMap.comp ((LinearMap.range F).subtype.comp
    (o.symm.toLinearEquiv.toLinearMap.comp a.symm.toLinearEquiv.toLinearMap))
  refine ⟨J.toContinuousLinearMap,?_,U,?_,?_⟩
  · intro x
    change ‖e.symm (e (o.symm (a.symm x) : EuclideanSpace ℂ (Fin n)))‖ = _
    rw [e.symm_apply_apply]
    exact o.symm.norm_map _
  · intro x y h
    exact hF (congrArg Subtype.val (o.injective (a.injective h)))
  · apply LinearMap.ext
    intro x
    change M x = e (o.symm (a.symm (a (o (F.rangeRestrict x)))) : EuclideanSpace ℂ (Fin n))
    rw [a.symm_apply_apply,o.symm_apply_apply]
    exact (e.apply_symm_apply _).symm

theorem positive_volume (n : ℕ) (b : Basis (Fin (2*p)) ℝ (E p)) :
    ∃ g : E n [⋀^Fin (2*p)]→L[ℝ] ℂ, ∀ M : E p →ₗ[ℂ] E n,
      Function.Injective M → 0 < (g (M ∘ b)).re := by
  classical
  obtain ⟨K,hK,hi,hN⟩ := normalized n p
  choose g hg using volume (n := n) b
  let V := fun (B : E n →ₗ[ℂ] E p) => {L : E p →L[ℂ] E n | 0 < (g B (L ∘ b)).re}
  have ho (B : E n →ₗ[ℂ] E p) : IsOpen (V B) := by
    apply isOpen_lt continuous_const
    exact Complex.continuous_re.comp ((g B).cont.comp
      (continuous_pi fun j => continuous_id.clm_apply continuous_const))
  have hc : K ⊆ ⋃ B, V B := by
    intro L hL
    obtain ⟨B,hB⟩ := L.toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (hi L hL))
    apply mem_iUnion.mpr
    refine ⟨B,?_⟩
    change 0 < (g B (L.toLinearMap ∘ b)).re
    rw [hg,hB]
    exact scale_pos _ Function.injective_id
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover V ho hc
  refine ⟨∑ B ∈ t,g B,fun M hM => ?_⟩
  obtain ⟨L,hL,U,hU,rfl⟩ := hN M hM
  change 0 < ((∑ B ∈ t,g B) (L.toLinearMap ∘ U ∘ b)).re
  rw [scale,ContinuousAlternatingMap.sum_apply,Complex.re_sum]
  refine mul_pos (Finset.sum_pos' ?_ ?_) (scale_pos U hU)
  · intro B _
    rw [hg]
    exact Complex.normSq_nonneg _
  obtain ⟨B,hB,h⟩ := mem_iUnion₂.mp (ht hL)
  exact ⟨B,hB,h⟩

end FrameOrder
end

/-!
Smooth positive reference forms and uniform bounds over a compact complex atlas.
The form here is an order unit for evaluations on complex frames. No requirement
of closedness is made on the reference form, or on the form that it bounds.
-/
open OMA.S_mo_245543
open Set Filter Topology Module
open scoped ContDiff Matrix
noncomputable section
namespace FrameOrder
variable {n m p : ℕ} {X : Type} [TopologicalSpace X]

lemma eval_smooth {k : ℕ} {f : E n → E m [⋀^Fin k]→L[ℝ] ℂ} {z : E n}
    (hf : ∀ v, ContDiffAt ℝ ∞ (fun x => f x v) z) : ContDiffAt ℝ ∞ f z := by
  obtain ⟨b,_,_⟩ := paired m
  let T : (E m [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℝ] ((Fin k → Fin (2*m)) → ℂ) :=
    { toFun := fun g v => g (b ∘ v)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective T := by
    intro g h he
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    exact b.ext_alternating (fun v _ => congrFun he v)
  obtain ⟨S,hS⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have ht : ContDiffAt ℝ ∞ (fun x => T (f x)) z :=
    contDiffAt_pi.mpr (fun v => hf (b ∘ v))
  apply (S.toContinuousLinearMap.contDiff.contDiffAt.comp z ht).congr_of_eventuallyEq
  exact Eventually.of_forall fun x => (LinearMap.congr_fun hS (f x)).symm

lemma pull_smooth {k : ℕ} (g : E n [⋀^Fin k]→L[ℝ] ℂ)
    {T : E n → E n →L[ℝ] E n} {z : E n} (ht : ContDiffAt ℝ ∞ T z) :
    ContDiffAt ℝ ∞ (fun x => g.compContinuousLinearMap (T x)) z := by
  apply eval_smooth
  intro v
  have h : ContDiffAt ℝ ∞ (fun x i => T x (v i)) z :=
    contDiffAt_pi.mpr (fun _ => ht.clm_apply contDiffAt_const)
  exact g.toContinuousMultilinearMap.contDiff.contDiffAt.comp z h

variable {A : Atlas n X}

lemma transition (ha : ComplexAtlas A) (i j k x : X) (hi : x ∈ (A i).source)
    (hj : x ∈ (A j).source) (hk : x ∈ (A k).source) :
    fderiv ℝ (fun z => A k ((A i).symm z)) (A i x) =
      (fderiv ℝ (fun z => A k ((A j).symm z)) (A j x)).comp
        (fderiv ℝ (fun z => A j ((A i).symm z)) (A i x)) := by
  let T := fun i j z => A j ((A i).symm z)
  have he : T i j (A i x) = A j x := by simp only [T,(A i).left_inv hi]
  have hc : T i k =ᶠ[𝓝 (A i x)] T j k ∘ T i j := by
    have h : ∀ᶠ z in 𝓝 (A i x), (A i).symm z ∈ (A j).source := by
      apply ((A i).continuousAt_symm ((A i).map_source hi)).eventually
      rw [(A i).left_inv hi]
      exact (A j).open_source.eventually_mem hj
    filter_upwards [h] with z hz
    simp only [T,Function.comp_apply,(A j).left_inv hz]
  have hd : DifferentiableAt ℝ (T j k) (T i j (A i x)) := by
    rw [he]
    exact (ha.2 j k x hj hk).restrictScalars ℝ
  change fderiv ℝ (T i k) (A i x) = (fderiv ℝ (T j k) (A j x)).comp _
  rw [hc.fderiv_eq,fderiv_comp (A i x) hd ((ha.2 i j x hi hj).restrictScalars ℝ),he]

lemma tangent (ha : ComplexAtlas A) (i j x : X) (hi : x ∈ (A i).source)
    (hj : x ∈ (A j).source) :
    ∃ D : E n →ₗ[ℂ] E n, Function.Injective D ∧
      ∀ v, fderiv ℝ (fun z => A j ((A i).symm z)) (A i x) v = D v := by
  let T := fun i j z => A j ((A i).symm z)
  have ht := transition ha i j i x hi hj hi
  have he : T i i =ᶠ[𝓝 (A i x)] id :=
    eventuallyEq_of_mem ((A i).open_target.mem_nhds ((A i).map_source hi))
      (fun _ h => (A i).right_inv h)
  have hid : fderiv ℝ (T i i) (A i x) = ContinuousLinearMap.id ℝ (E n) := by
    rw [he.fderiv_eq,fderiv_id]
  rw [show fderiv ℝ (fun z => A i ((A i).symm z)) (A i x) = _ from hid,
    (ha.2 i j x hi hj).fderiv_restrictScalars ℝ] at ht
  refine ⟨(fderiv ℂ (T i j) (A i x)).toLinearMap,?_,fun v => ?_⟩
  · exact Function.LeftInverse.injective (f := ⇑(fderiv ℂ (T i j) (A i x)))
      (g := ⇑(fderiv ℝ (T j i) (A j x))) (fun v => DFunLike.congr_fun ht.symm v)
  rw [(ha.2 i j x hi hj).fderiv_restrictScalars ℝ]
  rfl

variable {A : Atlas n X}

lemma localForm [T2Space X] (ha : ComplexAtlas A) (i : X)
    (g : E n [⋀^Fin (2*p)]→L[ℝ] ℂ) :
    ∃ (b : X → ℝ) (F : Form n (2*p) X), Continuous b ∧ b i = 1 ∧
      (∀ x, 0 ≤ b x) ∧ (∀ x, b x ≠ 0 → x ∈ (A i).source) ∧ SmoothForm A F ∧
      ∀ j x, x ∈ (A j).source → F j (A j x) =
        b x • g.compContinuousLinearMap (fderiv ℝ (fun z => A i ((A j).symm z)) (A j x)) := by
  classical
  obtain ⟨f,hf,hc,hd,hr,h1⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    ((A i).open_target.mem_nhds ((A i).map_source (ha.1 i)))
  let K := (A i).symm '' tsupport f
  have hK : IsClosed K := (IsCompact.image_of_continuousOn hc
    ((A i).continuousOn_symm.mono hf)).isClosed
  have hk : K ⊆ (A i).source := by
    rintro _ ⟨z,hz,rfl⟩
    exact (A i).map_target (hf hz)
  let b := fun x => if x ∈ (A i).source then f (A i x) else 0
  have hb (x : X) (hx : b x ≠ 0) : x ∈ K := by
    by_cases h : x ∈ (A i).source
    · refine ⟨A i x,subset_tsupport f ?_,(A i).left_inv h⟩
      show f (A i x) ≠ 0
      intro he
      exact hx (by simp [b,h,he])
    exact False.elim (hx (if_neg h))
  let T := fun j z => A i ((A j).symm z)
  let F : Form n (2*p) X := fun j z => b ((A j).symm z) •
    g.compContinuousLinearMap (fderiv ℝ (T j) z)
  have ht (j x : X) (hj : x ∈ (A j).source) : F j (A j x) =
      b x • g.compContinuousLinearMap (fderiv ℝ (T j) (A j x)) := by
    simp only [F,(A j).left_inv hj]
  refine ⟨b,F,?_,by simp [b,ha.1 i,h1],?_,fun x hx => hk (hb x hx),⟨?_,?_⟩,ht⟩
  · rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ K
    · have h := hd.continuous
      apply (h.continuousAt.comp ((A i).continuousAt (hk hx))).congr
      filter_upwards [(A i).open_source.mem_nhds (hk hx)] with y hy
      exact (if_pos hy).symm
    apply (continuousAt_const (y := (0:ℝ))).congr
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
    exact (not_ne_iff.mp (mt (hb y) hy)).symm
  · intro x
    unfold b
    split
    · exact (hr (mem_range_self _)).1
    exact le_rfl
  · intro j z hz
    apply ContDiffAt.contDiffWithinAt
    have hcont := (A j).continuousAt_symm hz
    by_cases hx : (A j).symm z ∈ K
    · have h₁ := hcont.eventually ((A i).open_source.eventually_mem (hk hx))
      have h₂ := (A j).open_target.eventually_mem hz
      have he : ContDiffAt ℝ ∞ (T j) z := by
        apply HolomorphicSmooth.vector
        filter_upwards [h₁,h₂] with w hw hw'
        simpa only [(A j).right_inv hw'] using ha.2 j i _ ((A j).map_target hw') hw
      have hD : ContDiffAt ℝ ∞ (fderiv ℝ (T j)) z := he.fderiv_right (by simp)
      apply ((hd.contDiffAt.comp z he).smul (pull_smooth g hD)).congr_of_eventuallyEq
      filter_upwards [h₁] with w hw
      simp only [F,b,if_pos hw,T]
      rfl
    apply (contDiffAt_const (c := (0:E n [⋀^Fin (2*p)]→L[ℝ] ℂ))).congr_of_eventuallyEq
    filter_upwards [hcont.eventually (hK.isOpen_compl.eventually_mem hx)] with w hw
    apply ContinuousAlternatingMap.ext
    intro v
    simp only [F,not_ne_iff.mp (mt (hb _) hw),ContinuousAlternatingMap.smul_apply,
      zero_smul]
    rfl
  intro j k x hj hk'
  dsimp only
  rw [ht j x hj,ht k x hk']
  by_cases h : b x = 0
  · apply ContinuousAlternatingMap.ext
    intro v
    simp [h]
  have he : fderiv ℝ (T j) (A j x) =
      (fderiv ℝ (T k) (A k x)).comp (fderiv ℝ (fun z => A k ((A j).symm z)) (A j x)) :=
    transition ha _ _ _ _ hj hk' (hk (hb x h))
  rw [he]
  rfl

variable {A : Atlas n X} {k : ℕ}

lemma smooth_zero (A : Atlas n X) (k : ℕ) : SmoothForm A (0 : Form n k X) :=
  ⟨fun _ => contDiffOn_const,fun _ _ _ _ _ => rfl⟩

lemma smooth_add {f g : Form n k X} (hf : SmoothForm A f) (hg : SmoothForm A g) :
    SmoothForm A (f+g) := by
  refine ⟨fun i => (hf.1 i).add (hg.1 i),?_⟩
  intro i j x hi hj
  simp only [Pi.add_apply,hf.2 i j x hi hj,hg.2 i j x hi hj]
  rfl

lemma smooth_smul {f : Form n k X} (c : ℝ) (hf : SmoothForm A f) :
    SmoothForm A (c • f) := by
  refine ⟨fun i => (hf.1 i).const_smul c,?_⟩
  intro i j x hi hj
  simp only [Pi.smul_apply,hf.2 i j x hi hj]
  rfl

lemma smooth_sum {ι : Type} {F : ι → Form n k X}
    (hf : ∀ i, SmoothForm A (F i)) (t : Finset ι) : SmoothForm A (∑ i ∈ t, F i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact smooth_zero A k
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact smooth_add (hf i) ih

variable {A : Atlas n X}

theorem global_positive [T2Space X] [CompactSpace X] (ha : ComplexAtlas A)
    (b : Basis (Fin (2*p)) ℝ (E p)) :
    ∃ F : Form n (2*p) X, SmoothForm A F ∧
      ∀ i x, x ∈ (A i).source → ∀ L : E p →ₗ[ℂ] E n, Function.Injective L →
        0 < (F i (A i x) (L ∘ b)).re := by
  classical
  obtain ⟨g,hg⟩ := positive_volume n b
  choose u f hc h1 hn hs hf he using fun j => localForm ha j g
  let V := fun j => {x | 0 < u j x}
  have ho : ∀ i, IsOpen (V i) := fun i => isOpen_lt continuous_const (hc i)
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover V ho (fun x _ =>
    mem_iUnion.mpr ⟨x,show 0 < u x x by rw [h1];exact zero_lt_one⟩)
  refine ⟨∑ j ∈ t, f j,smooth_sum hf t,?_⟩
  intro i x hx L hL
  have hp (j : X) (h : 0 < u j x) : 0 < (f j i (A i x) (L ∘ b)).re := by
    obtain ⟨D,hD,hE⟩ := tangent ha i j x hx (hs j x h.ne')
    rw [he _ _ _ hx,ContinuousAlternatingMap.smul_apply,Complex.smul_re,smul_eq_mul]
    apply mul_pos h
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    simpa only [Function.comp_def,LinearMap.comp_apply,hE] using
      hg (D.comp L) (hD.comp hL)
  rw [Finset.sum_apply,Finset.sum_apply,ContinuousAlternatingMap.sum_apply,Complex.re_sum]
  apply Finset.sum_pos'
  · intro j _
    rcases (hn j x).eq_or_lt with h|h
    · rw [he _ _ _ hx,ContinuousAlternatingMap.smul_apply,← h,zero_smul,Complex.zero_re]
    exact (hp j h).le
  obtain ⟨j,hj,h⟩ := mem_iUnion₂.mp (ht (mem_univ x))
  exact ⟨j,hj,hp j h⟩

variable {A : Atlas n X}

lemma chart_bound (b : Basis (Fin (2*p)) ℝ (E p))
    {u f : Form n (2*p) X} (hu : SmoothForm A u) (hf : SmoothForm A f)
    (hp : ∀ i x, x ∈ (A i).source → ∀ M : E p →ₗ[ℂ] E n, Function.Injective M →
      0 < (u i (A i x) (M ∘ b)).re)
    (i : X) {K : Set (E n)} (hc : IsCompact K) (ht : K ⊆ (A i).target) :
    ∃ c : ℝ, ∀ z ∈ K, ∀ M : E p →ₗ[ℂ] E n, Function.Injective M →
      (f i z (M ∘ b)).re ≤ c * (u i z (M ∘ b)).re := by
  obtain ⟨S,hS,hi,hN⟩ := normalized n p
  let W := K ×ˢ S
  let V := fun (g : Form n (2*p) X) (q : E n × (E p →L[ℂ] E n)) =>
    (g i q.1 (q.2 ∘ b)).re
  have hV (g : Form n (2*p) X) (hg : SmoothForm A g) : ContinuousOn (V g) W := by
    have h₁ : ContinuousOn (fun q : E n × (E p →L[ℂ] E n) => g i q.1) W :=
      (hg.1 i).continuousOn.comp continuous_fst.continuousOn (fun q hq => ht hq.1)
    have h₂ : Continuous (fun q : E n × (E p →L[ℂ] E n) => q.2 ∘ b) :=
      continuous_pi fun _ => continuous_snd.clm_apply continuous_const
    exact Complex.continuous_re.comp_continuousOn (h₁.eval h₂.continuousOn)
  have hv (q : E n × (E p →L[ℂ] E n)) (hq : q ∈ W) : 0 < V u q := by
    have h := ht hq.1
    have h' := hp i _ ((A i).map_target h) q.2.toLinearMap (hi q.2 hq.2)
    rw [(A i).right_inv h] at h'
    exact h'
  obtain ⟨c,hl⟩ := (hc.prod hS).bddAbove_image
    ((hV f hf).div (hV u hu) (fun q hq => (hv q hq).ne'))
  refine ⟨c,fun z hz M hM => ?_⟩
  obtain ⟨L,hL,U,hU,rfl⟩ := hN M hM
  have hq : (z,L) ∈ W := ⟨hz,hL⟩
  have he : V f (z,L) / V u (z,L) ≤ c := hl (mem_image_of_mem _ hq)
  change (f i z (L.toLinearMap ∘ U ∘ b)).re ≤ c * (u i z (L.toLinearMap ∘ U ∘ b)).re
  rw [scale,scale,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (hv _ hq)).mp he) (scale_pos U hU).le

theorem dominates [CompactSpace X] (ha : ComplexAtlas A) (b : Basis (Fin (2*p)) ℝ (E p))
    {u f : Form n (2*p) X} (hu : SmoothForm A u) (hf : SmoothForm A f)
    (hp : ∀ i x, x ∈ (A i).source → ∀ M : E p →ₗ[ℂ] E n, Function.Injective M →
      0 < (u i (A i x) (M ∘ b)).re) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, ∀ M : E p →ₗ[ℂ] E n, Function.Injective M →
      (f x (A x x) (M ∘ b)).re ≤ c * (u x (A x x) (M ∘ b)).re := by
  classical
  have hloc (i : X) : ∃ (V : Set X) (c : ℝ), IsOpen V ∧ i ∈ V ∧
      ∀ x ∈ V, ∀ M : E p →ₗ[ℂ] E n, Function.Injective M →
        (f x (A x x) (M ∘ b)).re ≤ c * (u x (A x x) (M ∘ b)).re := by
    obtain ⟨r,hr,ht⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      ((A i).open_target.mem_nhds ((A i).map_source (ha.1 i)))
    obtain ⟨c,hc⟩ := chart_bound b hu hf hp i (isCompact_closedBall _ _) ht
    refine ⟨(A i).source ∩ (A i) ⁻¹' Metric.ball (A i i) r,c,
      (A i).continuousOn.isOpen_inter_preimage (A i).open_source Metric.isOpen_ball,
      ⟨ha.1 i,Metric.mem_ball_self hr⟩,?_⟩
    intro x hx M hM
    obtain ⟨D,hD,hE⟩ := tangent ha x i x (ha.1 x) hx.1
    rw [hf.2 x i x (ha.1 x) hx.1,hu.2 x i x (ha.1 x) hx.1]
    simpa only [ContinuousAlternatingMap.compContinuousLinearMap_apply,Function.comp_def,
      LinearMap.comp_apply,hE] using
        hc _ (Metric.ball_subset_closedBall hx.2) (D.comp M) (hD.comp hM)
  choose V c ho hi hl using hloc
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover V ho (fun x _ =>
    mem_iUnion.mpr ⟨x,hi x⟩)
  obtain ⟨C,hC⟩ := (t.finite_toSet.image c).bddAbove
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun x M hM => ?_⟩
  obtain ⟨i,hix,hx⟩ := mem_iUnion₂.mp (ht (mem_univ x))
  exact (hl i x hx M hM).trans (mul_le_mul_of_nonneg_right
    ((hC (mem_image_of_mem c hix)).trans (le_max_left _ _)) (hp x x (ha.1 x) M hM).le)

end FrameOrder
end


/-!
Algebraic separation for a family of linear tests with a common order unit.
If no translate of f by D is strictly positive, extend the value one on u
to a functional nonnegative on the cone generated by weakly positive
vectors, D, and the ray through the negative of f.
-/
open Submodule Set
open scoped NNReal
noncomputable section
namespace PositiveSeparation
variable {V : Type} [AddCommGroup V] [Module ℝ V] {ι : Type}

lemma cone (a : ι → V →ₗ[ℝ] ℝ) (D : Submodule ℝ V) (f : V) :
    ∃ K : PointedCone ℝ V, ∀ x, x ∈ K ↔
      ∃ d ∈ D, ∃ t : ℝ, 0 ≤ t ∧ ∀ i, 0 ≤ a i x + a i d + t * a i f := by
  refine ⟨{ carrier := {x | ∃ d ∈ D, ∃ t : ℝ, 0 ≤ t ∧ ∀ i, 0 ≤ a i x + a i d + t * a i f}
            zero_mem' := ⟨0,D.zero_mem,0,le_rfl,fun _ => by simp⟩
            add_mem' := ?_
            smul_mem' := ?_ },fun _ => Iff.rfl⟩
  · rintro x y ⟨d,hd,t,ht,hx⟩ ⟨e,he,s,hs,hy⟩
    refine ⟨d+e,D.add_mem hd he,t+s,add_nonneg ht hs,fun i => ?_⟩
    rw [map_add,map_add,add_mul]
    linarith [hx i,hy i]
  rintro c x ⟨d,hd,t,ht,hx⟩
  refine ⟨(c:ℝ) • d,D.smul_mem _ hd,(c:ℝ)*t,mul_nonneg c.2 ht,fun i => ?_⟩
  change 0 ≤ a i ((c:ℝ) • x) + _ + _
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_assoc,← mul_add,← mul_add]
  exact mul_nonneg c.2 (hx i)

lemma span_nonneg (a : ι → V →ₗ[ℝ] ℝ) (D : Submodule ℝ V) (f u : V)
    (hu : ∀ i, 0 < a i u) (hb : ∀ x, ∃ c : ℝ, 0 < c ∧ ∀ i, a i x ≤ c * a i u)
    (h : ¬ ∃ d ∈ D, ∀ i, 0 < a i (f+d)) {r : ℝ} {d : V} (hd : d ∈ D)
    {t : ℝ} (ht : 0 ≤ t) (hx : ∀ i, 0 ≤ a i (r • u) + a i d + t * a i f) : 0 ≤ r := by
  by_contra! hr
  apply h
  simp only [map_smul,smul_eq_mul] at hx
  rcases ht.eq_or_lt with he | hp
  · subst t
    obtain ⟨c,hc,hle⟩ := hb (-f)
    let b := (c+1) / (-r)
    have hpos : 0 < b := div_pos (by linarith) (by linarith)
    refine ⟨b • d,D.smul_mem _ hd,fun i => ?_⟩
    have he : (c+1) * a i u ≤ b * a i d := by
      calc
        _ = b * (-r * a i u) := by unfold b;rw [← mul_assoc, div_mul_cancel₀ _ (neg_ne_zero.mpr hr.ne)]
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hx i]) hpos.le
    have hl := hle i
    rw [map_neg] at hl
    rw [map_add,map_smul,smul_eq_mul]
    linarith [hu i]
  refine ⟨t⁻¹ • d,D.smul_mem _ hd,fun i => ?_⟩
  rw [map_add,map_smul,smul_eq_mul]
  apply pos_of_mul_pos_right _ hp.le
  rw [mul_add,mul_inv_cancel_left₀ hp.ne']
  linarith [hx i,mul_neg_of_neg_of_pos hr (hu i)]

theorem separate (a : ι → V →ₗ[ℝ] ℝ) (D : Submodule ℝ V) (f u : V)
    (hu : ∀ i, 0 < a i u) (hb : ∀ x, ∃ c : ℝ, 0 < c ∧ ∀ i, a i x ≤ c * a i u)
    (h : ¬ ∃ d ∈ D, ∀ i, 0 < a i (f+d)) :
    ∃ L : V →ₗ[ℝ] ℝ, L u = 1 ∧ (∀ x, (∀ i, 0 ≤ a i x) → 0 ≤ L x) ∧
      (∀ d ∈ D, L d = 0) ∧ L f ≤ 0 := by
  have hn : u ≠ 0 := by
    intro he
    apply h
    refine ⟨0,D.zero_mem,fun i => ?_⟩
    have hi := hu i
    rw [he,map_zero] at hi
    exact False.elim (lt_irrefl _ hi)
  obtain ⟨K,hK⟩ := cone a D f
  let e := LinearEquiv.toSpanNonzeroSingleton ℝ V u hn
  let l : V →ₗ.[ℝ] ℝ := ⟨ℝ ∙ u,e.symm.toLinearMap⟩
  have he (c : ℝ) : (e c : V) = c • u := rfl
  have hl (c : ℝ) : l (e c) = c := e.symm_apply_apply _
  have hp : ∀ x : l.domain, (x : V) ∈ K → 0 ≤ l x := by
    intro x hx
    obtain ⟨c,rfl⟩ := e.surjective x
    rw [hl]
    obtain ⟨d,hd,t,ht,hi⟩ := (hK _).mp hx
    exact span_nonneg a D f u hu hb h hd ht hi
  have hd : ∀ y : V, ∃ x : l.domain, (x : V) + y ∈ K := by
    intro y
    obtain ⟨c,_,hc⟩ := hb (-y)
    refine ⟨e c,(hK _).mpr ⟨0,D.zero_mem,0,le_rfl,fun i => ?_⟩⟩
    change 0 ≤ a i (c • u + y) + _ + _
    rw [map_add,map_smul,smul_eq_mul,map_zero]
    have hi := hc i
    rw [map_neg] at hi
    linarith
  obtain ⟨L,hL,hp'⟩ := riesz_extension K l hp hd
  have ha' (d : V) (hD : d ∈ D) : 0 ≤ L d := by
    exact hp' d ((hK _).mpr ⟨-d,D.neg_mem hD,0,le_rfl,fun i => by simp⟩)
  refine ⟨L,?_,?_,?_,?_⟩
  · have h1 := (hL (e 1)).trans (hl 1)
    rw [he,one_smul] at h1
    exact h1
  · intro x hx
    exact hp' x ((hK _).mpr ⟨0,D.zero_mem,0,le_rfl,fun i => by simpa using hx i⟩)
  · intro d hd'
    exact le_antisymm (by simpa using ha' _ (D.neg_mem hd')) (ha' _ hd')
  · have hh := hp' (-f) ((hK _).mpr ⟨0,D.zero_mem,1,zero_le_one,fun i => by simp⟩)
    simpa using hh

theorem test (a : ι → V →ₗ[ℝ] ℝ) (S D : Submodule ℝ V) (hD : D ≤ S)
    {f u : V} (hf : f ∈ S) (hu : u ∈ S) (hp : ∀ i, 0 < a i u)
    (hb : ∀ x ∈ S, ∃ c : ℝ, 0 < c ∧ ∀ i, a i x ≤ c * a i u)
    (H : ∀ L : V →ₗ[ℝ] ℝ, (∃ x ∈ S, L x ≠ 0) →
      (∀ x ∈ S, (∀ i, 0 ≤ a i x) → 0 ≤ L x) → (∀ d ∈ D, L d = 0) → 0 < L f) :
    ∃ d ∈ D, ∀ i, 0 < a i (f+d) := by
  by_contra h
  have hn : ¬ ∃ d ∈ D.comap S.subtype, ∀ i, 0 < (a i).comp S.subtype (⟨f,hf⟩ + d) := by
    rintro ⟨d,hd,hd'⟩
    exact h ⟨d,hd,hd'⟩
  obtain ⟨l,hl,hnn,hz,hf'⟩ := separate (fun i => (a i).comp S.subtype)
    (D.comap S.subtype) ⟨f,hf⟩ ⟨u,hu⟩ hp (fun x => hb x x.property) hn
  obtain ⟨L,hL⟩ := l.exists_extend
  have he (x : V) (hx : x ∈ S) : L x = l ⟨x,hx⟩ := LinearMap.congr_fun hL ⟨x,hx⟩
  have h₁ : L u ≠ 0 := by rw [he u hu,hl];exact one_ne_zero
  have h₂ (x : V) (hx : x ∈ S) (h : ∀ i, 0 ≤ a i x) : 0 ≤ L x :=
    (he x hx).symm ▸ hnn ⟨x,hx⟩ h
  have h₃ (d : V) (hd : d ∈ D) : L d = 0 := (he d (hD hd)).trans (hz _ hd)
  have h' := H L ⟨u,hu,h₁⟩ h₂ h₃
  rw [he f hf] at h'
  exact h'.not_ge hf'

end PositiveSeparation
end

/-!
A closed real form of type (p,p) admits a positive representative in the same
de Rham class if and only if it pairs strictly positively with every positive
linear functional nonzero on smooth forms and vanishing on exact closed real
forms of type (p,p). Positivity of a functional is tested on smooth forms by
the real part of their evaluation on the paired frames of the problem.
-/
open OMA.S_mo_245543
open Set Filter Topology Module
open scoped ContDiff Matrix
noncomputable section
namespace FrameOrder
variable {n m p : ℕ} {X : Type} [TopologicalSpace X]

variable {A : Atlas n X} {k : ℕ}

lemma diff (ha : ComplexAtlas A) {f : Form n k X} (hf : SmoothForm A f) (i : X) :
    DifferentiableAt ℝ (f i) (A i i) :=
  ((hf.1 i).contDiffAt ((A i).open_target.mem_nhds ((A i).map_source (ha.1 i)))).differentiableAt
    (by simp)

lemma exactZero (A : Atlas n X) (k : ℕ) :
    Exact A k (fun _ _ => 0) := by
  cases k with
  | zero => exact fun _ _ => rfl
  | succ k =>
    refine ⟨0,smooth_zero A k,fun x v => ?_⟩
    have he : extDeriv ((0:ℝ) • (0 : Form n k X) x) (A x x) v = 0 := by
      rw [extDeriv_smul,ContinuousAlternatingMap.smul_apply,zero_smul]
    have hz : (0:ℝ) • (0 : Form n k X) x = (0 : Form n k X) x := by
      funext y
      apply ContinuousAlternatingMap.ext
      intro w
      rw [Pi.smul_apply,ContinuousAlternatingMap.smul_apply,zero_smul]
      rfl
    rw [hz] at he
    exact he

lemma exactAdd (ha : ComplexAtlas A)
    {f g : X → (Fin k → E n) → ℂ} (hf : Exact A k f) (hg : Exact A k g) :
    Exact A k (fun x v => f x v + g x v) := by
  cases k with
  | zero =>
    simp only [Exact] at *
    intro x v
    rw [hf,hg,add_zero]
  | succ k =>
    obtain ⟨u,hu,hu'⟩ := hf
    obtain ⟨w,hw,hw'⟩ := hg
    refine ⟨u+w,smooth_add hu hw,fun x v => ?_⟩
    rw [Pi.add_apply,extDeriv_add (diff ha hu x) (diff ha hw x),
      ContinuousAlternatingMap.add_apply,hu',hw']

lemma exactSmul {f : X → (Fin k → E n) → ℂ} (c : ℝ) (hf : Exact A k f) :
    Exact A k (fun x v => c • f x v) := by
  cases k with
  | zero =>
    simp only [Exact] at *
    intro x v
    rw [hf,smul_zero]
  | succ k =>
    obtain ⟨u,hu,hu'⟩ := hf
    refine ⟨c • u,smooth_smul c hu,fun x v => ?_⟩
    rw [Pi.smul_apply,extDeriv_smul,ContinuousAlternatingMap.smul_apply,hu']

theorem smooth_space (A : Atlas n X) (k : ℕ) :
    ∃ S : Submodule ℝ (Form n k X), ∀ f, f ∈ S ↔ SmoothForm A f := by
  exact ⟨{ carrier := {f | SmoothForm A f}
           zero_mem' := smooth_zero A k
           add_mem' := fun hf hg => smooth_add hf hg
           smul_mem' := fun c _ hf => smooth_smul c hf },fun _ => Iff.rfl⟩

variable {A : Atlas n X}

lemma pure (ha : ComplexAtlas A) (p : ℕ) :
    ∃ T : Submodule ℝ (Form n (2*p) X), ∀ f, f ∈ T ↔ SmoothForm A f ∧
      ∀ x, extDeriv (f x) (A x x) = 0 ∧
        ∀ v, (f x (A x x) v).im = 0 ∧
          (∑ i, f x (A x x) (Function.update v i (Complex.I • v i))) = 0 := by
  let W : Set (Form n (2*p) X) := {f | SmoothForm A f ∧
      ∀ x, extDeriv (f x) (A x x) = 0 ∧
        ∀ v, (f x (A x x) v).im = 0 ∧
          (∑ i, f x (A x x) (Function.update v i (Complex.I • v i))) = 0}
  refine ⟨{carrier := W,zero_mem' := ?_,add_mem' := ?_,smul_mem' := ?_},fun _ => Iff.rfl⟩
  · rintro f g ⟨hf,hf'⟩ ⟨hg,hg'⟩
    refine ⟨smooth_add hf hg,fun x => ⟨?_,fun v => ?_⟩⟩
    · rw [Pi.add_apply,extDeriv_add (diff ha hf x) (diff ha hg x),
        (hf' x).1,(hg' x).1,add_zero]
    simp only [Pi.add_apply,ContinuousAlternatingMap.add_apply,Complex.add_im,
      ((hf' x).2 v).1,((hg' x).2 v).1,Finset.sum_add_distrib,
      ((hf' x).2 v).2,((hg' x).2 v).2,add_zero,and_self]
  · refine ⟨smooth_zero A _,fun x => ⟨?_,fun v => ?_⟩⟩
    · change extDeriv (fun _ => (0 : E n [⋀^Fin (2*p)]→L[ℝ] ℂ)) (A x x) = 0
      simp [extDeriv]
      apply ContinuousAlternatingMap.ext
      intro w
      rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
      exact Finset.sum_eq_zero fun _ _ => smul_zero _
    · exact ⟨rfl,Finset.sum_eq_zero fun _ _ => rfl⟩
  · rintro c f ⟨hf,hf'⟩
    refine ⟨smooth_smul c hf,fun x => ⟨?_,fun v => ?_⟩⟩
    · rw [Pi.smul_apply,extDeriv_smul,(hf' x).1,smul_zero]
    simp only [Pi.smul_apply,ContinuousAlternatingMap.smul_apply,Complex.smul_im,
      ((hf' x).2 v).1,← Finset.smul_sum,((hf' x).2 v).2,smul_zero,and_self]

lemma exact_space (ha : ComplexAtlas A) (k : ℕ) :
    ∃ B : Submodule ℝ (Form n k X), ∀ f, f ∈ B ↔
      Exact A k (fun x v => f x (A x x) v) := by
  refine ⟨{ carrier := {f | Exact A k (fun x v => f x (A x x) v)}
            zero_mem' := exactZero A k
            add_mem' := ?_
            smul_mem' := ?_ },fun _ => Iff.rfl⟩
  · intro f g hf hg
    exact exactAdd ha hf hg
  intro c f hf
  exact exactSmul c hf

variable {A : Atlas n X}

lemma strict [CompactSpace X] (ha : ComplexAtlas A) (b : Basis (Fin (2*p)) ℝ (E p))
    {f : Form n (2*p) X} (hf : SmoothForm A f)
    (hp : ∀ x, ∀ M : E p →ₗ[ℂ] E n, Function.Injective M → 0 < (f x (A x x) (M ∘ b)).re)
    {L : Form n (2*p) X →ₗ[ℝ] ℝ}
    (hne : ∃ g, SmoothForm A g ∧ L g ≠ 0)
    (hL : ∀ g, SmoothForm A g → (∀ x, ∀ M : E p →ₗ[ℂ] E n, Function.Injective M →
      0 ≤ (g x (A x x) (M ∘ b)).re) → 0 ≤ L g) : 0 < L f := by
  have hp' (i x : X) (hx : x ∈ (A i).source) (M : E p →ₗ[ℂ] E n)
      (hM : Function.Injective M) : 0 < (f i (A i x) (M ∘ b)).re := by
    obtain ⟨D,hD,hE⟩ := tangent ha i x x hx (ha.1 x)
    rw [hf.2 i x x hx (ha.1 x)]
    simpa only [ContinuousAlternatingMap.compContinuousLinearMap_apply,Function.comp_def,
      LinearMap.comp_apply,hE] using hp x (D.comp M) (hD.comp hM)
  by_contra! hn
  have hle (g : Form n (2*p) X) (hg : SmoothForm A g) : L g ≤ 0 := by
    obtain ⟨c,hc,h⟩ := dominates ha b hf hg hp'
    have hi := hL _ (smooth_add (smooth_smul c hf) (smooth_smul (-1) hg)) (by
      intro x M hM
      simp only [Pi.add_apply,Pi.smul_apply,ContinuousAlternatingMap.add_apply,
        ContinuousAlternatingMap.smul_apply,Complex.add_re,Complex.smul_re,smul_eq_mul]
      linarith [h x M hM])
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hi
    linarith [mul_nonpos_of_nonneg_of_nonpos hc.le hn]
  obtain ⟨g,hg,hn⟩ := hne
  have h := hle _ (smooth_smul (-1) hg)
  rw [map_smul,smul_eq_mul] at h
  exact hn (le_antisymm (hle _ hg) (by linarith))

variable {A : Atlas n X}

theorem dual [T2Space X] [CompactSpace X] (ha : ComplexAtlas A)
    {f : Form n (2*p) X} (hf : SmoothForm A f)
    (D : Submodule ℝ (Form n (2*p) X)) (hD : ∀ g ∈ D, SmoothForm A g) :
    (∃ g ∈ D, ∀ x, ∀ v : Fin (2*p) → E n,
      LinearIndependent ℂ (fun i : Fin p => v (evenSlot i)) →
      (∀ i : Fin p, v (oddSlot i) = Complex.I • v (evenSlot i)) →
      0 < ((f+g) x (A x x) v).re) ↔
    ∀ L : Form n (2*p) X →ₗ[ℝ] ℝ,
      (∃ g, SmoothForm A g ∧ L g ≠ 0) →
      (∀ g, SmoothForm A g → (∀ x, ∀ v : Fin (2*p) → E n,
        LinearIndependent ℂ (fun i : Fin p => v (evenSlot i)) →
        (∀ i : Fin p, v (oddSlot i) = Complex.I • v (evenSlot i)) →
        0 ≤ (g x (A x x) v).re) → 0 ≤ L g) →
      (∀ g ∈ D, L g = 0) → 0 < L f := by
  obtain ⟨b,he,ho⟩ := paired p
  constructor
  · rintro ⟨g,hg,hpos⟩ L hne hL hz
    have h : 0 < L (f+g) := by
      apply strict ha b (smooth_add hf (hD g hg)) _ hne
      · intro w hw h
        apply hL w hw
        intro x v hv hv'
        obtain ⟨M,hM,rfl⟩ := (isFrame he ho v).mp ⟨hv,hv'⟩
        exact h x M hM
      intro x M hM
      obtain ⟨hi,hj⟩ := (isFrame he ho (M ∘ b)).mpr ⟨M,hM,rfl⟩
      exact hpos x _ hi hj
    rwa [map_add,hz g hg,add_zero] at h
  intro H
  obtain ⟨u,hu,hu'⟩ := global_positive ha b
  obtain ⟨S,hS⟩ := smooth_space A (2*p)
  let I := X × {M : E p →ₗ[ℂ] E n // Function.Injective M}
  let a : I → Form n (2*p) X →ₗ[ℝ] ℝ := fun i =>
    { toFun := fun w => (w i.1 (A i.1 i.1) (i.2.val ∘ b)).re
      map_add' := fun w g => by
        rw [Pi.add_apply,Pi.add_apply,ContinuousAlternatingMap.add_apply,Complex.add_re]
      map_smul' := fun c w => by
        rw [Pi.smul_apply,Pi.smul_apply,ContinuousAlternatingMap.smul_apply,Complex.smul_re];rfl }
  have hDS : D ≤ S := fun g hg => (hS g).mpr (hD g hg)
  have hp : ∀ i, 0 < a i u := fun i => hu' _ _ (ha.1 i.1) _ i.2.property
  have hb : ∀ w ∈ S, ∃ c : ℝ, 0 < c ∧ ∀ i, a i w ≤ c * a i u := by
    intro w hw
    obtain ⟨c,hc,h⟩ := dominates ha b hu ((hS w).mp hw) hu'
    exact ⟨c,hc,fun i => h i.1 _ i.2.property⟩
  have hl (L : Form n (2*p) X →ₗ[ℝ] ℝ) (hne : ∃ w ∈ S, L w ≠ 0)
      (hn : ∀ w ∈ S, (∀ i, 0 ≤ a i w) → 0 ≤ L w) (hz : ∀ g ∈ D, L g = 0) : 0 < L f := by
    obtain ⟨w,hw,hw'⟩ := hne
    apply H L ⟨w,(hS w).mp hw,hw'⟩ _ hz
    intro z hZ hz'
    apply hn z ((hS z).mpr hZ)
    intro i
    obtain ⟨hi,hj⟩ := (isFrame he ho (i.2.val ∘ b)).mpr ⟨_,i.2.property,rfl⟩
    exact hz' i.1 _ hi hj
  obtain ⟨g,hg,hg'⟩ := PositiveSeparation.test a S D hDS
    ((hS f).mpr hf) ((hS u).mpr hu) hp hb hl
  refine ⟨g,hg,fun x v hv hv' => ?_⟩
  obtain ⟨M,hM,rfl⟩ := (isFrame he ho v).mp ⟨hv,hv'⟩
  exact hg' (x,⟨M,hM⟩)

variable {A : Atlas n X}

theorem criterion [T2Space X] [CompactSpace X] (ha : ComplexAtlas A)
    {f : Form n (2*p) X} (hf : SmoothForm A f)
    (ht : ∀ x, extDeriv (f x) (A x x) = 0 ∧
      ∀ v, (f x (A x x) v).im = 0 ∧
        (∑ i, f x (A x x) (Function.update v i (Complex.I • v i))) = 0) :
    (∃ w : Form n (2*p) X, SmoothForm A w ∧
      Exact A (2*p) (fun x v => w x (A x x) v - f x (A x x) v) ∧
      ∀ x, extDeriv (w x) (A x x) = 0 ∧
        ∀ v, (w x (A x x) v).im = 0 ∧
          (∑ i, w x (A x x) (Function.update v i (Complex.I • v i))) = 0 ∧
          (LinearIndependent ℂ (fun i : Fin p => v (evenSlot i)) →
            (∀ i : Fin p, v (oddSlot i) = Complex.I • v (evenSlot i)) →
            0 < (w x (A x x) v).re)) ↔
    ∀ L : Form n (2*p) X →ₗ[ℝ] ℝ,
      (∃ g, SmoothForm A g ∧ L g ≠ 0) →
      (∀ g, SmoothForm A g → (∀ x, ∀ v : Fin (2*p) → E n,
        LinearIndependent ℂ (fun i : Fin p => v (evenSlot i)) →
        (∀ i : Fin p, v (oddSlot i) = Complex.I • v (evenSlot i)) →
        0 ≤ (g x (A x x) v).re) → 0 ≤ L g) →
      (∀ g, SmoothForm A g →
        Exact A (2*p) (fun x v => g x (A x x) v) →
        (∀ x, extDeriv (g x) (A x x) = 0 ∧
          ∀ v, (g x (A x x) v).im = 0 ∧
            (∑ i, g x (A x x) (Function.update v i (Complex.I • v i))) = 0) →
        L g = 0) → 0 < L f := by
  obtain ⟨T,hT⟩ := pure ha p
  obtain ⟨B,hB⟩ := exact_space ha (2*p)
  let D := T ⊓ B
  have hD (g : Form n (2*p) X) (hg : g ∈ D) : SmoothForm A g := ((hT g).mp hg.1).1
  have hf' : f ∈ T := (hT f).mpr ⟨hf,ht⟩
  constructor
  · rintro ⟨w,hw,hex,hpos⟩ L hne hl hz
    have hw' : w ∈ T := (hT w).mpr ⟨hw,fun x => ⟨(hpos x).1,fun v =>
      ⟨((hpos x).2 v).1,((hpos x).2 v).2.1⟩⟩⟩
    have he : w-f ∈ D := by
      refine ⟨T.sub_mem hw' hf',(hB _).mpr ?_⟩
      simpa only [Pi.sub_apply,ContinuousAlternatingMap.sub_apply] using hex
    apply (dual ha hf D hD).mp _ L hne hl
    · exact fun g hg => hz g (hD g hg) ((hB g).mp hg.2) ((hT g).mp hg.1).2
    refine ⟨w-f,he,?_⟩
    rw [add_sub_cancel]
    exact fun x v => ((hpos x).2 v).2.2
  intro H
  have hall : ∃ g ∈ D, ∀ x, ∀ v : Fin (2*p) → E n,
      LinearIndependent ℂ (fun i : Fin p => v (evenSlot i)) →
      (∀ i : Fin p, v (oddSlot i) = Complex.I • v (evenSlot i)) →
      0 < ((f+g) x (A x x) v).re := by
    apply (dual ha hf D hD).mpr
    exact fun L hne hl hz => H L hne hl fun g hg he ht =>
      hz g ⟨(hT _).mpr ⟨hg,ht⟩,(hB _).mpr he⟩
  obtain ⟨g,hg,hpos⟩ := hall
  obtain ⟨hw,hw'⟩ := (hT _).mp (T.add_mem hf' hg.1)
  refine ⟨f+g,hw,?_,fun x => ⟨(hw' x).1,fun v => ⟨((hw' x).2 v).1,
    ((hw' x).2 v).2,hpos x v⟩⟩⟩
  simp only [Pi.add_apply,ContinuousAlternatingMap.add_apply,add_sub_cancel_left]
  exact (hB g).mp hg.2

end FrameOrder
end

open OMA.S_mo_245543
open Set Filter Topology
open scoped ContDiff Matrix
noncomputable section
namespace BundleProjection
variable {n r d : ℕ} {X : Type} [TopologicalSpace X]

open scoped ComplexOrder
lemma gram (L : Matrix (Fin d) (Fin r) ℂ) (h : Function.Injective L.mulVec) :
    IsUnit (Lᴴ * L).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.PosDef.conjTranspose_mul_self L h).isUnit

lemma hermitian (L : Matrix (Fin d) (Fin r) ℂ) :
    (L * (Lᴴ * L)⁻¹ * Lᴴ).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_nonsing_inv,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

lemma retract (L : Matrix (Fin d) (Fin r) ℂ) (h : Function.Injective L.mulVec) :
    L * (Lᴴ * L)⁻¹ * Lᴴ * L = L := by
  rw [Matrix.mul_assoc,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (gram L h),Matrix.mul_one]

lemma idem (L : Matrix (Fin d) (Fin r) ℂ) (h : Function.Injective L.mulVec) :
    (L * (Lᴴ * L)⁻¹ * Lᴴ) * (L * (Lᴴ * L)⁻¹ * Lᴴ) = (L * (Lᴴ * L)⁻¹ * Lᴴ) := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,retract L h]

lemma sameRange (L : Matrix (Fin d) (Fin r) ℂ) (h : Function.Injective L.mulVec) :
    range L.mulVec = range (L * (Lᴴ * L)⁻¹ * Lᴴ).mulVec := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨_,(Matrix.mulVec_mulVec x _ L).trans (by rw [retract L h])⟩
  · rintro _ ⟨x,rfl⟩
    rw [Matrix.mul_assoc,← Matrix.mulVec_mulVec]
    exact Set.mem_range_self _

lemma invariant (L M : Matrix (Fin d) (Fin r) ℂ)
    (h : Function.Injective L.mulVec) (k : Function.Injective M.mulVec)
    {U V : Mat r} (hu : L * U = M) (hv : M * V = L) :
    L * (Lᴴ * L)⁻¹ * Lᴴ = M * (Mᴴ * M)⁻¹ * Mᴴ := by
  let P := L * (Lᴴ * L)⁻¹ * Lᴴ
  let Q := M * (Mᴴ * M)⁻¹ * Mᴴ
  have h₁ : P * M = M := by rw [← hu,← Matrix.mul_assoc,show P * L = L from retract L h]
  have h₂ : Q * L = L := by rw [← hv,← Matrix.mul_assoc,show Q * M = M from retract M k]
  have h₃ : P * Q = Q := by
    change P * (M * _ * Mᴴ) = _
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h₁]
  have h₄ : Q * P = P := by
    change Q * (L * _ * Lᴴ) = _
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h₂]
  have he := congrArg Matrix.conjTranspose h₄
  rw [Matrix.conjTranspose_mul,show Pᴴ = P from hermitian L,show Qᴴ = Q from hermitian M,h₃] at he
  exact he.symm

variable {s : Set (E n)} {k : ℕ}

lemma mulSmooth {L : E n → Matrix (Fin d) (Fin r) ℂ}
    {B : E n → Matrix (Fin r) (Fin k) ℂ}
    (hL : ∀ i j, ContDiffOn ℝ ∞ (fun z => L z i j) s)
    (hB : ∀ i j, ContDiffOn ℝ ∞ (fun z => B z i j) s)
    (i : Fin d) (j : Fin k) : ContDiffOn ℝ ∞ (fun z => (L z * B z) i j) s := by
  simp only [Matrix.mul_apply]
  exact ContDiffOn.sum fun a _ => (hL i a).mul (hB a j)

lemma detSmooth {B : E n → Mat r}
    (hB : ∀ i j, ContDiffOn ℝ ∞ (fun z => B z i j) s) :
    ContDiffOn ℝ ∞ (fun z => (B z).det) s := by
  simp only [Matrix.det_apply]
  apply ContDiffOn.sum
  intro σ _
  apply ContDiffOn.const_smul
  exact contDiffOn_prod (fun i _ => hB (σ i) i)

lemma invSmooth {B : E n → Mat r}
    (hB : ∀ i j, ContDiffOn ℝ ∞ (fun z => B z i j) s)
    (hn : ∀ z ∈ s, IsUnit (B z).det) (i j : Fin r) :
    ContDiffOn ℝ ∞ (fun z => (B z)⁻¹ i j) s := by
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,
    Matrix.adjugate_apply]
  apply ((detSmooth hB).inv (fun z hz => (hn z hz).ne_zero)).mul
  apply detSmooth (B := fun z => (B z).updateRow j (Pi.single i 1))
  intro a b
  by_cases h : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact contDiffOn_const
  simp only [Matrix.updateRow_ne h]
  exact hB a b

lemma smooth {L : E n → Matrix (Fin d) (Fin r) ℂ}
    (hL : ∀ i j, ContDiffOn ℝ ∞ (fun z => L z i j) s)
    (hn : ∀ z ∈ s, Function.Injective (L z).mulVec) (i j : Fin d) :
    ContDiffOn ℝ ∞ (fun z => (L z * ((L z)ᴴ * L z)⁻¹ * (L z)ᴴ) i j) s := by
  have hT : ∀ i j, ContDiffOn ℝ ∞ (fun z => (L z)ᴴ i j) s := by
    intro a b
    exact (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff.comp_contDiffOn (hL b a)
  have hinv := invSmooth (B := fun z => (L z)ᴴ * L z)
    (mulSmooth hT hL) (fun z hz => gram _ (hn z hz))
  exact mulSmooth (L := fun z => L z * ((L z)ᴴ * L z)⁻¹)
    (B := fun z => (L z)ᴴ) (mulSmooth hL hinv) hT i j

variable {A : Atlas n X} {G : Frames r X}

lemma cutoff [T2Space X] (ha : ComplexAtlas A) (hg : BundleData A G) (i : X) :
    ∃ b : X → ℂ, Continuous b ∧ b i = 1 ∧ (∀ x, b x ≠ 0 → x ∈ (A i).source) ∧
      ∀ (j : X) (a c : Fin r), ContDiffOn ℝ ∞
        (fun z => b ((A j).symm z) * G j i ((A j).symm z) a c) (A j).target := by
  classical
  obtain ⟨f,hf,hc,hd,_,h1⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    ((A i).open_target.mem_nhds ((A i).map_source (ha.1 i)))
  let K := (A i).symm '' tsupport f
  have hK : IsClosed K := (IsCompact.image_of_continuousOn hc
    ((A i).continuousOn_symm.mono hf)).isClosed
  have hk : K ⊆ (A i).source := by
    rintro _ ⟨z,hz,rfl⟩
    exact (A i).map_target (hf hz)
  let b := fun x => if x ∈ (A i).source then (f (A i x) : ℂ) else 0
  have hb (x : X) (hx : b x ≠ 0) : x ∈ K := by
    by_cases h : x ∈ (A i).source
    · refine ⟨A i x,subset_tsupport f ?_,(A i).left_inv h⟩
      show f (A i x) ≠ 0
      intro he
      exact hx (by simp [b,h,he])
    exact False.elim (hx (if_neg h))
  refine ⟨b,?_,by simp [b,ha.1 i,h1],fun x hx => hk (hb x hx),?_⟩
  · rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ K
    · have h := Complex.continuous_ofReal.comp (hd.continuous)
      apply (h.continuousAt.comp ((A i).continuousAt (hk hx))).congr
      filter_upwards [(A i).open_source.mem_nhds (hk hx)] with y hy
      exact (if_pos hy).symm
    apply (continuousAt_const (y := (0:ℂ))).congr
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
    exact (not_ne_iff.mp (mt (hb y) hy)).symm
  intro j a c z hz
  apply ContDiffAt.contDiffWithinAt
  have ht := (A j).continuousAt_symm hz
  by_cases hx : (A j).symm z ∈ K
  · have h₁ := ht.eventually ((A i).open_source.eventually_mem (hk hx))
    have h₂ := (A j).open_target.eventually_mem hz
    have he : ContDiffAt ℝ ∞ (fun w => A i ((A j).symm w)) z := by
      apply HolomorphicSmooth.vector
      filter_upwards [h₁,h₂] with w hw hw'
      simpa only [(A j).right_inv hw'] using ha.2 j i _ ((A j).map_target hw') hw
    have hm : ContDiffAt ℝ ∞ (fun w => G j i ((A j).symm w) a c) z := by
      apply HolomorphicSmooth.scalar
      filter_upwards [h₁,h₂] with w hw hw'
      simpa only [(A j).right_inv hw'] using hg.2.2 j i _ ((A j).map_target hw') hw a c
    apply (((Complex.ofRealCLM.contDiff.comp hd).contDiffAt.comp z he).mul hm).congr_of_eventuallyEq
    filter_upwards [h₁] with w hw
    simp only [b,if_pos hw,Function.comp_apply,Complex.ofRealCLM_apply]
  apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
  filter_upwards [ht.eventually (hK.isOpen_compl.eventually_mem hx)] with w hw
  rw [not_ne_iff.mp (mt (hb _) hw),zero_mul]

variable {A : Atlas n X} {G : Frames r X}

theorem exists_projection [T2Space X] [CompactSpace X]
    (ha : ComplexAtlas A) (hg : BundleData A G) : ∃ d, ∃ P : X → Mat d, Projection A G P := by
  classical
  choose b hc h1 hb hs using cutoff ha hg
  let U := fun i => {x | b i x ≠ 0}
  have ho (i : X) : IsOpen (U i) := isOpen_ne_fun (hc i) continuous_const
  have hcov : (univ : Set X) ⊆ ⋃ i, U i := fun x _ =>
    mem_iUnion.mpr ⟨x,show b x x ≠ 0 by rw [h1];exact one_ne_zero⟩
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U ho hcov
  let D := Fintype.card (t × Fin r)
  let e : Fin D ≃ (t × Fin r) := (Fintype.equivFin _).symm
  let L := fun (j : X) (z : E n) => Matrix.of fun (a : Fin D) (c : Fin r) =>
    b (e a).1 ((A j).symm z) * G j (e a).1 ((A j).symm z) (e a).2 c
  have hL (j : X) (a : Fin D) (c : Fin r) :
      ContDiffOn ℝ ∞ (fun z => L j z a c) (A j).target := hs _ j _ c
  have htr (i j x : X) (hi : x ∈ (A i).source) (hj : x ∈ (A j).source) :
      L j (A j x) * G i j x = L i (A i x) := by
    ext a c
    simp only [Matrix.mul_apply,L,Matrix.of_apply,(A i).left_inv hi,(A j).left_inv hj,
      mul_assoc,← Finset.mul_sum]
    by_cases hn : b (e a).1 x = 0
    · rw [hn,zero_mul,zero_mul]
    rw [← Matrix.mul_apply, hg.2.1 i j _ x hi hj (hb _ x hn)]
  have hinj (i x : X) (hi : x ∈ (A i).source) :
      Function.Injective (L i (A i x)).mulVec := by
    obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp (ht (mem_univ x))
    have hn : b j x ≠ 0 := hx
    have hj' := hb j x hn
    have ha' : Function.Injective (L j (A j x)).mulVec := by
      intro u v h
      funext a
      have he := congrFun h (e.symm (⟨j,hj⟩,a))
      simp only [Matrix.mulVec,dotProduct,L,Matrix.of_apply,e.apply_symm_apply,
        (A j).left_inv hj',mul_assoc,← Finset.mul_sum] at he
      have he' : (G j j x).mulVec u a = (G j j x).mulVec v a := mul_left_cancel₀ hn he
      rwa [hg.1 j x hj',Matrix.one_mulVec, Matrix.one_mulVec] at he'
    intro u v h
    have he : (G i j x).mulVec u = (G i j x).mulVec v := by
      apply ha'
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,htr i j x hi hj',h]
    have he' := congrArg (G j i x).mulVec he
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,hg.2.1 i j i x hi hj' hi,
      hg.1 i x hi,Matrix.one_mulVec,Matrix.one_mulVec] at he'
  let Q := fun i z => L i z * ((L i z)ᴴ * L i z)⁻¹ * (L i z)ᴴ
  let P := fun x => Q x (A x x)
  refine ⟨D,P,L,hL,?_,htr,fun x =>
    ⟨hermitian _,idem _ (hinj x x (ha.1 x)),hinj x x (ha.1 x),sameRange _ (hinj x x (ha.1 x))⟩⟩
  intro i a c
  have hn (z : E n) (hz : z ∈ (A i).target) : Function.Injective (L i z).mulVec := by
    simpa only [(A i).right_inv hz] using hinj i _ ((A i).map_target hz)
  apply (smooth (L := L i) (hL i) hn a c).congr
  intro z hz
  let x := (A i).symm z
  have hi : x ∈ (A i).source := (A i).map_target hz
  have he : Q x (A x x) = Q i (A i x) := invariant _ _ (hinj x x (ha.1 x)) (hinj i x hi)
    (htr i x x hi (ha.1 x)) (htr x i x (ha.1 x) hi)
  rw [show A i x = z from (A i).right_inv hz] at he
  exact congrArg (fun B => B a c) he

end BundleProjection
end

/-!
The local identity for a line with frame V and dual W is tr(P dP ∧ dP P) = d(W dV).
For holomorphic projective coordinates the derivative normal to the line gives the
positive Fubini-Study form, including the scaling for the mth tensor power.
-/
open OMA.S_mo_245543
open Set Filter Topology Module
open scoped ContDiff Matrix ComplexConjugate
noncomputable section
namespace LinePositive
variable {n d m : ℕ} {X : Type} [TopologicalSpace X]

lemma dDot {V W : E n → E d} {z : E n}
    (hv : DifferentiableAt ℝ V z) (hw : DifferentiableAt ℝ W z) (u : E n) :
    fderiv ℝ (fun w => V w ⬝ᵥ W w) z u =
      V z ⬝ᵥ fderiv ℝ W z u + fderiv ℝ V z u ⬝ᵥ W z := by
  have hv' := differentiableAt_pi.mp hv
  have hw' := differentiableAt_pi.mp hw
  unfold dotProduct
  rw [fderiv_fun_sum (A := fun i w => V w i * W w i) (fun i _ => (hv' i).mul (hw' i)), sum_apply,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_fun_mul (hv' i) (hw' i),fderiv_apply hv,fderiv_apply hw,
    add_apply, smul_apply,
    smul_apply,smul_eq_mul,smul_eq_mul, mul_comm (W z i)]
  rfl

lemma dEval {f : E n → E d} {z : E n} (hf : ContDiffAt ℝ ∞ f z) (u v : E n) :
    fderiv ℝ (fun w => fderiv ℝ f w v) z u = fderiv ℝ (fderiv ℝ f) z u v := by
  have h : ContDiffAt ℝ ∞ (fderiv ℝ f) z := hf.fderiv_right (by simp)
  rw [fderiv_clm_apply (h.differentiableAt (by simp)) (differentiableAt_const v)]
  simp

lemma connection (V W : E n → E d) :
    ∃ α : E n → E n [⋀^Fin 1]→L[ℝ] ℂ, ∀ z v,
      α z v = W z ⬝ᵥ fderiv ℝ V z (v 0) := by
  let L := fun z => ∑ i : Fin d,
    W z i • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℂ) i).comp (fderiv ℝ V z)
  refine ⟨fun z => ContinuousAlternatingMap.ofSubsingleton ℝ _ _ (0 : Fin 1) (L z),?_⟩
  intro z v
  change L z (v 0) = _
  simp [L,dotProduct]

lemma conn_smooth {V W : E n → E d} {α : E n → E n [⋀^Fin 1]→L[ℝ] ℂ}
    (ha : ∀ z v, α z v = W z ⬝ᵥ fderiv ℝ V z (v 0))
    {z : E n} (hv : ContDiffAt ℝ ∞ V z) (hw : ContDiffAt ℝ ∞ W z) :
    ContDiffAt ℝ ∞ α z := by
  apply FrameOrder.eval_smooth
  intro v
  simp only [ha,dotProduct]
  have h : ContDiffAt ℝ ∞ (fderiv ℝ V) z := hv.fderiv_right (by simp)
  apply ContDiffAt.sum
  intro i _
  exact (contDiffAt_pi.mp hw i).mul
    (contDiffAt_pi.mp (h.clm_apply (contDiffAt_const (c := v 0))) i)

lemma dConn {V W : E n → E d} {α : E n → E n [⋀^Fin 1]→L[ℝ] ℂ}
    (ha : ∀ z v, α z v = W z ⬝ᵥ fderiv ℝ V z (v 0))
    {z : E n} (hv : ContDiffAt ℝ ∞ V z) (hw : ContDiffAt ℝ ∞ W z)
    (v : Fin 2 → E n) :
    extDeriv α z v = fderiv ℝ W z (v 0) ⬝ᵥ fderiv ℝ V z (v 1) -
      fderiv ℝ W z (v 1) ⬝ᵥ fderiv ℝ V z (v 0) := by
  have h : ContDiffAt ℝ ∞ (fderiv ℝ V) z := hv.fderiv_right (by simp)
  have hd (u : E n) : DifferentiableAt ℝ (fun w => fderiv ℝ V w u) z :=
    (h.clm_apply contDiffAt_const).differentiableAt (by simp)
  rw [extDeriv_apply ((conn_smooth ha hv hw).differentiableAt (by simp)),Fin.sum_univ_two]
  simp only [ha,show (0 : Fin 2).removeNth v 0 = v 1 from rfl,
    show (1 : Fin 2).removeNth v 0 = v 0 from rfl, Fin.val_zero,Fin.val_one,
    pow_zero,pow_one,one_smul,neg_smul,dDot (hw.differentiableAt (by simp)) (hd _),dEval hv]
  rw [(hv.isSymmSndFDerivAt (by simp;exact WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))).eq (v 0) (v 1)]
  abel

lemma two_le : minSmoothness ℝ 2 ≤ ∞ := by
  simp
  exact WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤)

lemma eval_diff {k : ℕ} {α : E n → E n [⋀^Fin k]→L[ℝ] ℂ}
    {z : E n} (ha : ContDiffAt ℝ ∞ α z) (v : Fin k → E n) :
    ContDiffAt ℝ ∞ (fun w => α w v) z :=
  (ContinuousAlternatingMap.apply ℝ (E n) ℂ v).contDiff.contDiffAt.comp z ha

lemma d_smooth {k : ℕ} {α : E n → E n [⋀^Fin k]→L[ℝ] ℂ}
    {z : E n} (ha : ContDiffAt ℝ ∞ α z) :
    ContDiffAt ℝ ∞ (extDeriv α) z := by
  apply FrameOrder.eval_smooth
  intro v
  simp only [extDeriv,ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ α) z := ha.fderiv_right (by simp)
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.const_smul
  exact eval_diff (hd.clm_apply contDiffAt_const) _

lemma d_scale {k : ℕ} {α : E n → E n [⋀^Fin k]→L[ℝ] ℂ}
    {z : E n} (ha : ContDiffAt ℝ ∞ α z) (c : ℂ) :
    extDeriv (c • α) z = c • extDeriv α z := by
  have h : ContDiffAt ℝ ∞ (c • α) z := ha.const_smul c
  apply ContinuousAlternatingMap.ext
  intro v
  rw [extDeriv_apply (h.differentiableAt (by simp)),ContinuousAlternatingMap.smul_apply,
    extDeriv_apply (ha.differentiableAt (by simp)),Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply,ContinuousAlternatingMap.smul_apply]
  rw [fderiv_fun_const_smul ((eval_diff ha (i.removeNth v)).differentiableAt (by simp)) c,smul_apply,
    smul_comm c]

open Matrix in
lemma trace_pair (V W U T R S : E d) (h : W ⬝ᵥ V = 1)
    (hu : W ⬝ᵥ U + R ⬝ᵥ V = 0) (ht : W ⬝ᵥ T + S ⬝ᵥ V = 0) :
    let P := vecMulVec V W
    let A := vecMulVec U W + vecMulVec V R
    let B := vecMulVec T W + vecMulVec V S
    (P * (A * B - B * A) * P).trace = R ⬝ᵥ T - S ⬝ᵥ U := by
  have hr : R ⬝ᵥ V = -(W ⬝ᵥ U) := eq_neg_of_add_eq_zero_right hu
  have hs : S ⬝ᵥ V = -(W ⬝ᵥ T) := eq_neg_of_add_eq_zero_right ht
  dsimp only
  simp only [mul_sub,sub_mul,trace_sub,mul_add,add_mul,trace_add,vecMulVec_mul_vecMulVec,
    smul_dotProduct,trace_vecMulVec,dotProduct_smul,smul_eq_mul,h,hr,hs,dotProduct_comm V W]
  ring

open Matrix in
lemma dProj {V W : E n → E d} {P : E n → Mat d} {z : E n}
    (hv : DifferentiableAt ℝ V z) (hw : DifferentiableAt ℝ W z)
    (hp : ∀ᶠ w in 𝓝 z, P w = vecMulVec (V w) (W w)) (u : E n) :
    (Matrix.of fun i j => fderiv ℝ (fun w => P w i j) z u) =
      vecMulVec (fderiv ℝ V z u) (W z) + vecMulVec (V z) (fderiv ℝ W z u) := by
  ext i j
  have he : (fun w => P w i j) =ᶠ[𝓝 z] fun w => V w i * W w j := by
    filter_upwards [hp] with w h
    rw [h,vecMulVec_apply]
  rw [Matrix.of_apply,he.fderiv_eq,
    fderiv_fun_mul (differentiableAt_pi.mp hv i) (differentiableAt_pi.mp hw j),
    fderiv_apply hv,fderiv_apply hw]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,Matrix.add_apply,vecMulVec_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply]
  ring

open Matrix in
lemma trace_dConn {V W : E n → E d} {P : E n → Mat d} {z : E n}
    {α : E n → E n [⋀^Fin 1]→L[ℝ] ℂ} (ha : ∀ z v, α z v = W z ⬝ᵥ fderiv ℝ V z (v 0))
    (hv : ContDiffAt ℝ ∞ V z) (hw : ContDiffAt ℝ ∞ W z)
    (hp : ∀ᶠ w in 𝓝 z, P w = vecMulVec (V w) (W w))
    (h : ∀ᶠ w in 𝓝 z, W w ⬝ᵥ V w = 1) (v : Fin 2 → E n) :
    let D := fun u : E n => Matrix.of fun i j => fderiv ℝ (fun w => P w i j) z u
    (P z * (D (v 0) * D (v 1) - D (v 1) * D (v 0)) * P z).trace = extDeriv α z v := by
  have hv' := hv.differentiableAt (by simp)
  have hw' := hw.differentiableAt (by simp)
  have h0 (u : E n) : W z ⬝ᵥ fderiv ℝ V z u + fderiv ℝ W z u ⬝ᵥ V z = 0 := by
    have he : (fun w => W w ⬝ᵥ V w) =ᶠ[𝓝 z] fun _ => 1 := h
    rw [← dDot hw' hv',he.fderiv_eq,fderiv_fun_const]
    rfl
  dsimp only
  rw [hp.self_of_nhds,dProj hv' hw' hp,dProj hv' hw' hp,dConn ha hv hw]
  exact trace_pair _ _ _ _ _ _ h.self_of_nhds (h0 _) (h0 _)

/- The degree-one coefficient and permutation calculations below are adapted from
@cenyejinxi in #354009, with arbitrary base dimension. -/
lemma chernPolynomial_one {N : ℕ} (B : Mat N) : chernPolynomial 1 B = Matrix.trace B := by
  have hK : (1 + Matrix.of (fun i j => PowerSeries.C (B i j) * PowerSeries.X) :
      Matrix (Fin N) (Fin N) (PowerSeries ℂ)) =
      (Polynomial.coeToPowerSeries.ringHom (R := ℂ)).mapMatrix
        (1 + (Polynomial.X : Polynomial ℂ) • B.map Polynomial.C) := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.add_apply, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.smul_apply, smul_eq_mul, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_X, Polynomial.coe_C, Matrix.one_apply]
    split_ifs
    · rw [Polynomial.coe_one, mul_comm]
    · rw [Polynomial.coe_zero, mul_comm]
  show PowerSeries.coeff 1
    (1 + Matrix.of (fun i j => PowerSeries.C (B i j) * PowerSeries.X) :
      Matrix (Fin N) (Fin N) (PowerSeries ℂ)).det = _
  rw [hK, ← RingHom.map_det, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe,
    Matrix.coeff_det_one_add_X_smul_one]

lemma perm_fin_two : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
  decide

lemma finset_fin_one : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by
  decide

lemma evenSlot_zero : (evenSlot (0 : Fin 1) : Fin 2) = 0 := rfl

lemma oddSlot_zero : (oddSlot (0 : Fin 1) : Fin 2) = 1 := rfl

/-- the Chern form of degree one is the antisymmetrized trace of the curvature -/
lemma chernForm_one {X : Type} [TopologicalSpace X] {N : ℕ} (A : Atlas n X) (P : X → Mat N)
    (x : X) (v : Fin 2 → E n) :
    chernForm A P 1 x v = (Matrix.trace (curvature A P x (v 0) (v 1)) -
      Matrix.trace (curvature A P x (v 1) (v 0))) / 2 := by
  show (∑ σ : Equiv.Perm (Fin 2), ((Equiv.Perm.sign σ).val : ℂ) *
    ∑ S : Finset (Fin 1), (-1 : ℂ) ^ (1 - S.card) *
      chernPolynomial 1 (∑ i ∈ S, curvature A P x (v (σ (evenSlot i))) (v (σ (oddSlot i))))) /
    (2 ^ 1 * (Nat.factorial 1 : ℂ)) = _
  rw [perm_fin_two, Finset.sum_pair (by decide), finset_fin_one]
  rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
  simp only [Finset.sum_empty, Finset.sum_singleton, chernPolynomial_one, evenSlot_zero,
    oddSlot_zero, Matrix.trace_zero]
  simp
  ring

lemma localChern {A : Atlas n X} {P : X → Mat d} (x : X)
    {V W : E n → E d}
    {α : E n → E n [⋀^Fin 1]→L[ℝ] ℂ} (ha : ∀ z v, α z v = W z ⬝ᵥ fderiv ℝ V z (v 0))
    (hv : ContDiffAt ℝ ∞ V (A x x)) (hw : ContDiffAt ℝ ∞ W (A x x))
    (hx : x ∈ (A x).source)
    (hp : ∀ᶠ w in 𝓝 (A x x), P ((A x).symm w) = Matrix.vecMulVec (V w) (W w))
    (h : ∀ᶠ w in 𝓝 (A x x), W w ⬝ᵥ V w = 1) (v : Fin 2 → E n) :
    chernForm A P 1 x v = Complex.I / (2 * Real.pi : ℂ) * extDeriv α (A x x) v := by
  have he : curvature A P x (v 1) (v 0) = -curvature A P x (v 0) (v 1) := by
    unfold curvature
    dsimp only
    rw [← smul_neg,← Matrix.neg_mul,← Matrix.mul_neg,neg_sub]
  rw [chernForm_one,he,Matrix.trace_neg,sub_neg_eq_add,← two_mul,mul_div_cancel_left₀ _
    (by norm_num : (2:ℂ) ≠ 0)]
  have ht := trace_dConn (P := fun w => P ((A x).symm w)) ha hv hw hp h v
  simp only [(A x).left_inv hx] at ht
  unfold curvature
  dsimp only
  rw [Matrix.trace_smul,smul_eq_mul,ht]

open scoped ComplexOrder in
lemma norm_ne {V : E d} (h : V ≠ 0) : star V ⬝ᵥ V ≠ 0 :=
  mt dotProduct_star_self_eq_zero.mp h

lemma norm_pos {V : E d} (h : V ≠ 0) : ∃ r : ℝ, 0 < r ∧ star V ⬝ᵥ V = (r : ℂ) := by
  refine ⟨∑ i, Complex.normSq (V i),?_,?_⟩
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg (V j))
      ⟨i,Finset.mem_univ _,Complex.normSq_pos.mpr hi⟩
  simp only [dotProduct,Pi.star_apply,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.star_def,mul_comm,Complex.mul_conj]

lemma dual_one {V : E d} (h : V ≠ 0) : ((star V ⬝ᵥ V)⁻¹ • star V) ⬝ᵥ V = 1 := by
  rw [smul_dotProduct,smul_eq_mul,inv_mul_cancel₀ (norm_ne h)]

lemma dual_transform (V : E d) {c : ℂ} (hc : c ≠ 0) :
    (star (c • V) ⬝ᵥ (c • V))⁻¹ • star (c • V) =
      c⁻¹ • ((star V ⬝ᵥ V)⁻¹ • star V) := by
  rw [star_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    smul_smul,smul_smul,mul_inv_rev,mul_inv_rev,mul_assoc, inv_mul_cancel₀
      (star_ne_zero.mpr hc),mul_one,mul_comm (star V ⬝ᵥ V)⁻¹]

lemma smooth_norm {V : E n → E d} {z : E n} (hv : ContDiffAt ℝ ∞ V z) :
    ContDiffAt ℝ ∞ (fun w => star (V w) ⬝ᵥ V w) z := by
  simp only [dotProduct,Pi.star_apply]
  exact ContDiffAt.sum fun i _ => ((starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff.contDiffAt.comp z (contDiffAt_pi.mp hv i)).mul (contDiffAt_pi.mp hv i)

lemma smooth_dual {V W : E n → E d} {z : E n} (hv : ContDiffAt ℝ ∞ V z) (hn : V z ≠ 0)
    (hw : ∀ w, W w = (star (V w) ⬝ᵥ V w)⁻¹ • star (V w)) : ContDiffAt ℝ ∞ W z := by
  rw [funext hw]
  exact ((smooth_norm hv).inv (norm_ne hn)).smul ((starL' ℝ : E d ≃L[ℝ] E d).contDiff.contDiffAt.comp z hv)

lemma horizontal (V W U R T : E d) (c e : ℂ)
    (hw : W = c • star V) (h : W ⬝ᵥ V = 1)
    (hr : R = c • star U + e • star V) (hd : W ⬝ᵥ U + R ⬝ᵥ V = 0) :
    R ⬝ᵥ T =
      c * (star (U - (W ⬝ᵥ U) • V) ⬝ᵥ (T - (W ⬝ᵥ T) • V)) - (W ⬝ᵥ T) * (W ⬝ᵥ U) := by
  have hc : c ≠ 0 := by
    intro hz
    rw [hw,hz,zero_smul,zero_dotProduct] at h
    exact zero_ne_one h
  have hperp : star V ⬝ᵥ (T - (W ⬝ᵥ T) • V) = 0 := by
    apply mul_left_cancel₀ hc
    rw [mul_zero,← smul_eq_mul,← smul_dotProduct,← hw,dotProduct_sub,dotProduct_smul,h,
      smul_eq_mul,mul_one,sub_self]
  have he : R ⬝ᵥ (T - (W ⬝ᵥ T) • V) =
      c * (star (U - (W ⬝ᵥ U) • V) ⬝ᵥ (T - (W ⬝ᵥ T) • V)) := by
    rw [hr,add_dotProduct,smul_dotProduct,smul_dotProduct,star_sub,star_smul,
      sub_dotProduct,smul_dotProduct,hperp,smul_zero,smul_zero,sub_zero,add_zero,smul_eq_mul]
  rw [← he,dotProduct_sub,dotProduct_smul,smul_eq_mul,eq_neg_of_add_eq_zero_right hd]
  ring

lemma dHorizontal {V W : E n → E d} {z : E n}
    (hv : ContDiffAt ℝ ∞ V z) (hn : V z ≠ 0)
    (hw : ∀ w, W w = (star (V w) ⬝ᵥ V w)⁻¹ • star (V w)) (u v : E n) :
    let D := fderiv ℝ V z
    let H := fun t => D t - (W z ⬝ᵥ D t) • V z
    fderiv ℝ W z u ⬝ᵥ D v = (star (V z) ⬝ᵥ V z)⁻¹ * (star (H u) ⬝ᵥ H v) -
      (W z ⬝ᵥ D v) * (W z ⬝ᵥ D u) := by
  let c := fun w => (star (V w) ⬝ᵥ V w)⁻¹
  have hd := hv.differentiableAt (by simp)
  have he : DifferentiableAt ℝ c z :=
    ((smooth_norm hv).inv (norm_ne hn)).differentiableAt (by simp)
  have hs : DifferentiableAt ℝ (fun w => star (V w)) z :=
    (starL' ℝ : E d ≃L[ℝ] E d).differentiableAt.comp z hd
  dsimp only
  apply horizontal _ _ _ _ _ _ (fderiv ℝ c z u) (hw z) (by rw [hw z];exact dual_one hn)
  · conv_lhs => rw [show W = fun w => c w • star (V w) from funext hw]
    rw [fderiv_fun_smul he hs,fderiv_star]
    rfl
  have h : (fun w => W w ⬝ᵥ V w) =ᶠ[𝓝 z] fun _ => 1 := by
    filter_upwards [hv.continuousAt.eventually_ne hn] with w h
    rw [hw,dual_one h]
  rw [← dDot ((smooth_dual hv hn hw).differentiableAt (by simp)) hd,h.fderiv_eq,
    fderiv_fun_const]
  rfl

lemma horizontal_form {V W : E n → E d} {z : E n}
    {α : E n → E n [⋀^Fin 1]→L[ℝ] ℂ} (ha : ∀ z v, α z v = W z ⬝ᵥ fderiv ℝ V z (v 0))
    (hv : ContDiffAt ℝ ∞ V z) (hn : V z ≠ 0)
    (hw : ∀ w, W w = (star (V w) ⬝ᵥ V w)⁻¹ • star (V w))
    (hc : DifferentiableAt ℂ V z)
    (hi : ∀ u (a : ℂ), fderiv ℂ V z u = a • V z → u = 0) (hm : 0 < m) :
    ∃ (H : E n →ₗ[ℂ] E d) (r : ℝ), Function.Injective H ∧ 0 < r ∧
      ∀ v : Fin 2 → E n, (-(Complex.I / (2 * Real.pi : ℂ)) / (m : ℂ)) * extDeriv α z v =
        -Complex.I * (r : ℂ) * (star (H (v 0)) ⬝ᵥ H (v 1) - star (H (v 1)) ⬝ᵥ H (v 0)) := by
  let D := fderiv ℂ V z
  let H : E n →ₗ[ℂ] E d := {
    toFun := fun u => D u - (W z ⬝ᵥ D u) • V z
    map_add' := by
      intro x y
      rw [map_add,dotProduct_add,add_smul]
      abel
    map_smul' := by
      intro a u
      simp only [RingHom.id_apply,map_smul,dotProduct_smul,smul_assoc,smul_sub] }
  obtain ⟨s,hs,he⟩ := norm_pos hn
  refine ⟨H,(2 * Real.pi * m * s)⁻¹,?_,by positivity,fun v => ?_⟩
  · apply LinearMap.ker_eq_bot.mp
    rw [eq_bot_iff]
    intro x hx
    exact hi x _ (sub_eq_zero.mp (show D x - (W z ⬝ᵥ D x) • V z = 0 from hx))
  rw [dConn ha hv (smooth_dual hv hn hw),dHorizontal hv hn hw,dHorizontal hv hn hw,
    he,hc.fderiv_restrictScalars ℝ]
  change _ * ((s:ℂ)⁻¹ * (star (H (v 0)) ⬝ᵥ H (v 1)) - (W z ⬝ᵥ D (v 1)) * (W z ⬝ᵥ D (v 0))
      - ((s:ℂ)⁻¹ * (star (H (v 1)) ⬝ᵥ H (v 0)) - (W z ⬝ᵥ D (v 0)) * (W z ⬝ᵥ D (v 1)))) = _
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

lemma positive_test {g : E n [⋀^Fin 2]→L[ℝ] ℂ}
    {H : E n →ₗ[ℂ] E d} {r : ℝ} (hi : Function.Injective H) (hr : 0 < r)
    (hg : ∀ v : Fin 2 → E n, g v =
      -Complex.I * (r : ℂ) * (star (H (v 0)) ⬝ᵥ H (v 1) - star (H (v 1)) ⬝ᵥ H (v 0))) :
    ∀ v : Fin 2 → E n, (g v).im = 0 ∧
      (∑ i, g (Function.update v i (Complex.I • v i))) = 0 ∧
      (LinearIndependent ℂ (fun i : Fin 1 => v (evenSlot i)) →
        (∀ i : Fin 1, v (oddSlot i) = Complex.I • v (evenSlot i)) →
        0 < (g v).re) := by
  intro v
  refine ⟨?_,?_,?_⟩
  · rw [hg,Matrix.star_dotProduct (H (v 1)) (H (v 0)),Complex.star_def]
    simp
  · rw [Fin.sum_univ_two,hg,hg]
    simp only [Function.update_self,Function.update_of_ne (by decide : (1:Fin 2) ≠ 0),
      Function.update_of_ne (by decide : (0:Fin 2) ≠ 1),map_smul,star_smul,smul_dotProduct,
      dotProduct_smul,smul_eq_mul,Complex.star_def,Complex.conj_I]
    ring
  intro hl hv
  have hn : v 0 ≠ 0 := hl.ne_zero 0
  have h0 : H (v 0) ≠ 0 := fun h => hn (hi (h.trans (map_zero H).symm))
  obtain ⟨s,hs,he⟩ := norm_pos h0
  rw [hg,show v 1 = Complex.I • v 0 from hv 0,map_smul,star_smul,smul_dotProduct,
    dotProduct_smul,he,smul_eq_mul,smul_eq_mul,Complex.star_def,Complex.conj_I]
  simp
  positivity

end LinePositive
end

open OMA.S_mo_245543
open Set Filter Topology Module
open scoped ContDiff Matrix ComplexConjugate
noncomputable section
namespace LinePositive
variable {n d m : ℕ} {X : Type} [TopologicalSpace X]

lemma logDerivative (g : E n → ℂ) :
    ∃ β : E n → E n [⋀^Fin 1]→L[ℝ] ℂ, (∀ z v, β z v = (g z)⁻¹ * fderiv ℝ g z (v 0)) ∧
      ∀ z, ContDiffAt ℝ ∞ g z → g z ≠ 0 → ContDiffAt ℝ ∞ β z ∧ extDeriv β z = 0 := by
  let V : E n → E 1 := fun z _ => g z
  let W : E n → E 1 := fun z _ => (g z)⁻¹
  let β := fun z => ContinuousAlternatingMap.ofSubsingleton ℝ (E n) ℂ (0 : Fin 1)
    ((g z)⁻¹ • fderiv ℝ g z)
  refine ⟨β,fun z v => rfl,fun z hg hn => ?_⟩
  have hv : ContDiffAt ℝ ∞ V z := contDiffAt_pi.mpr (fun _ => hg)
  have hw : ContDiffAt ℝ ∞ W z := contDiffAt_pi.mpr (fun _ => hg.inv hn)
  have hc : ContDiffAt ℝ ∞ β z := by
    apply FrameOrder.eval_smooth
    intro v
    have hd : ContDiffAt ℝ ∞ (fderiv ℝ g) z := hg.fderiv_right (by simp)
    exact (hg.inv hn).mul (hd.clm_apply (contDiffAt_const (c := v 0)))
  refine ⟨hc,?_⟩
  obtain ⟨α,ha⟩ := connection V W
  have he' : β =ᶠ[𝓝 z] α := by
    have hh : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ g w :=
      ((hg.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono
        (fun _ h => h.differentiableAt one_ne_zero)
    filter_upwards [hh] with w hd
    apply ContinuousAlternatingMap.ext
    intro v
    rw [ha,dotProduct,Fin.sum_univ_one]
    have hV : fderiv ℝ g w = _ := fderiv_apply
      (show DifferentiableAt ℝ V w from differentiableAt_pi.mpr fun _ => hd) (0:Fin 1)
    change (g w)⁻¹ * fderiv ℝ g w (v 0) = _
    rw [hV]
    rfl
  have he'' : extDeriv β z = extDeriv α z := by
    unfold extDeriv
    rw [he'.fderiv_eq]
  rw [he'']
  apply ContinuousAlternatingMap.ext
  intro v
  have hp : ∀ᶠ w in 𝓝 z, (1:Mat 1) = Matrix.vecMulVec (V w) (W w) := by
    filter_upwards [hg.continuousAt.eventually_ne hn] with w h
    ext a b
    rw [Matrix.one_apply,if_pos (Subsingleton.elim a b),Matrix.vecMulVec_apply]
    exact (mul_inv_cancel₀ h).symm
  have hq : ∀ᶠ w in 𝓝 z, W w ⬝ᵥ V w = 1 := by
    filter_upwards [hg.continuousAt.eventually_ne hn] with w h
    rw [dotProduct,Fin.sum_univ_one]
    exact inv_mul_cancel₀ h
  rw [← trace_dConn (P := fun _ => (1 : Mat 1)) ha hv hw hp hq]
  simp

lemma gauge {V B : E n → E d} {c : E n → ℂ} {z : E n}
    (hv : DifferentiableAt ℝ V z) (hn : V z ≠ 0)
    (hc : DifferentiableAt ℝ c z) (hne : c z ≠ 0)
    (hb : ∀ᶠ w in 𝓝 z, B w = c w • V w) (u : E n) :
    ((star (B z) ⬝ᵥ B z)⁻¹ • star (B z)) ⬝ᵥ fderiv ℝ B z u =
      ((star (V z) ⬝ᵥ V z)⁻¹ • star (V z)) ⬝ᵥ fderiv ℝ V z u +
      (c z)⁻¹ * fderiv ℝ c z u := by
  have he : B =ᶠ[𝓝 z] (fun w => c w • V w) := hb
  rw [hb.self_of_nhds,dual_transform _ hne,he.fderiv_eq,fderiv_fun_smul hc hv,
    add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,smul_dotProduct,
    dotProduct_add,dotProduct_smul,dotProduct_smul,dual_one hn,smul_eq_mul,smul_eq_mul,
    smul_eq_mul,mul_add,inv_mul_cancel_left₀ hne,mul_one]

lemma gaugePow {V B : E n → E d} {g : E n → ℂ} {z : E n}
    (hv : DifferentiableAt ℝ V z) (hn : V z ≠ 0)
    (hc : DifferentiableAt ℝ g z) (hne : g z ≠ 0)
    (hb : ∀ᶠ w in 𝓝 z, B w = g w ^ m • V w) (u : E n) :
    ((star (B z) ⬝ᵥ B z)⁻¹ • star (B z)) ⬝ᵥ fderiv ℝ B z u =
      ((star (V z) ⬝ᵥ V z)⁻¹ • star (V z)) ⬝ᵥ fderiv ℝ V z u +
      (m:ℂ) * ((g z)⁻¹ * fderiv ℝ g z u) := by
  rw [gauge hv hn (hc.pow m) (pow_ne_zero m hne) hb,Pi.pow_apply,fderiv_pow _ hc,smul_apply,
    smul_eq_mul,nsmul_eq_mul]
  cases m with
  | zero => simp
  | succ k =>
    rw [Nat.add_sub_cancel,pow_succ]
    have : g z ^ k ≠ 0 := pow_ne_zero _ hne
    field_simp

lemma transformed {V : E n → E d} {T : E n → E n} {z : E n}
    (hv : DifferentiableAt ℝ V (T z)) (ht : DifferentiableAt ℝ T z)
    {α : E n → E n [⋀^Fin 1]→L[ℝ] ℂ}
    (ha : ∀ z v, α z v = ((star (V z) ⬝ᵥ V z)⁻¹ • star (V z)) ⬝ᵥ fderiv ℝ V z (v 0))
    (v : Fin 1 → E n) :
    (α (T z)).compContinuousLinearMap (fderiv ℝ T z) v =
      ((star ((V ∘ T) z) ⬝ᵥ (V ∘ T) z)⁻¹ • star ((V ∘ T) z)) ⬝ᵥ
        fderiv ℝ (V ∘ T) z (v 0) := by
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,ha,fderiv_comp z hv ht]
  rfl

lemma pull_closed {T : E n → E n} {g : E n → ℂ} {z : E n}
    {α β : E n → E n [⋀^Fin 1]→L[ℝ] ℂ}
    (hT : ContDiffAt ℝ ∞ T z) (hg : ContDiffAt ℝ ∞ g z) (hn : g z ≠ 0)
    (ha : ContDiffAt ℝ ∞ α z) (hb : ContDiffAt ℝ ∞ β (T z)) (a : ℂ)
    (he : ∀ᶠ w in 𝓝 z, ∀ v, (β (T w)).compContinuousLinearMap (fderiv ℝ T w) v =
      α w v + a * ((g w)⁻¹ * fderiv ℝ g w (v 0))) :
    extDeriv α z = (extDeriv β (T z)).compContinuousLinearMap (fderiv ℝ T z) := by
  obtain ⟨γ,hγ,hd⟩ := logDerivative g
  obtain ⟨hc,hc'⟩ := hd z hg hn
  have h : (fun w => (β (T w)).compContinuousLinearMap (fderiv ℝ T w)) =ᶠ[𝓝 z] α + a • γ := by
    filter_upwards [he] with w hw
    apply ContinuousAlternatingMap.ext
    intro v
    rw [hw,Pi.add_apply,Pi.smul_apply,ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply,hγ,smul_eq_mul]
  rw [← extDeriv_pullback (hb.differentiableAt (by simp)) hT two_le]
  have he' : extDeriv (fun w => (β (T w)).compContinuousLinearMap (fderiv ℝ T w)) z =
      extDeriv (α + a • γ) z := by
    unfold extDeriv
    rw [h.fderiv_eq]
  rw [he',extDeriv_add (ω₂ := a • γ) (ha.differentiableAt (by simp))
    ((hc.const_smul a).differentiableAt (by simp)),d_scale hc,hc',smul_zero,add_zero]

open Matrix in
lemma projector {P : Mat d} {L : Matrix (Fin d) (Fin 1) ℂ}
    (h : P.IsHermitian) (hi : P * P = P)
    (hl : Function.Injective L.mulVec) (he : range L.mulVec = range P.mulVec) :
    L.col 0 ≠ 0 ∧ P = vecMulVec (L.col 0) ((star (L.col 0) ⬝ᵥ L.col 0)⁻¹ • star (L.col 0)) := by
  let V := L.col 0
  have hv : V ≠ 0 := by
    intro hz
    have hn : Pi.single (0:Fin 1) (1:ℂ) = 0 := hl (by rw [mulVec_single_one,mulVec_zero];exact hz)
    exact one_ne_zero (by simpa using congrFun hn 0 : (1:ℂ) = 0)
  have hfix : P *ᵥ V = V := by
    have hV : V ∈ range P.mulVec := by rw [← he];exact ⟨_,mulVec_single_one L 0⟩
    obtain ⟨w,hw⟩ := hV
    rw [← hw,mulVec_mulVec,hi]
  have hleft : star V ᵥ* P = star V := by
    have hz := congrArg star hfix
    rwa [star_mulVec,h.eq] at hz
  refine ⟨hv,?_⟩
  ext i j
  have hj : P.col j ∈ range L.mulVec := by rw [he];exact ⟨_,mulVec_single_one P j⟩
  obtain ⟨w,hw⟩ := hj
  have hcol : P.col j = w 0 • V := by
    rw [← hw]
    funext k
    simp only [mulVec,dotProduct,Fin.sum_univ_one,Pi.smul_apply,V,col_apply,smul_eq_mul]
    exact mul_comm _ _
  have hd : star V ⬝ᵥ P.col j = star V j := congrFun hleft j
  rw [hcol,dotProduct_smul,smul_eq_mul] at hd
  change P.col j i = V i * ((star V ⬝ᵥ V)⁻¹ * star V j)
  rw [hcol,Pi.smul_apply,smul_eq_mul,← hd,mul_comm (w 0) (star V ⬝ᵥ V),
    inv_mul_cancel_left₀ (norm_ne hv),mul_comm]

lemma scalar_change {A : Atlas n X} {G : Frames 1 X}
    (hg : BundleData A G) {i j x : X} (hi : x ∈ (A i).source) (hj : x ∈ (A j).source) :
    G i j x 0 0 ≠ 0 := by
  have he := congrArg (fun M : Mat 1 => M 0 0) (hg.2.1 i j i x hi hj hi)
  simp only [Matrix.mul_apply,Fin.sum_univ_one,hg.1 i x hi,Matrix.one_apply_eq] at he
  exact right_ne_zero_of_mul_eq_one he

variable {A : Atlas n X} {G : Frames 1 X}

lemma projected_frames (ha : ComplexAtlas A) (hg : BundleData A G)
    {P : X → Mat d} (hp : Projection A G P) :
    ∃ V : X → E n → E d, (∀ i z, z ∈ (A i).target → ContDiffAt ℝ ∞ (V i) z ∧
        V i z ≠ 0 ∧ P ((A i).symm z) =
          Matrix.vecMulVec (V i z) ((star (V i z) ⬝ᵥ V i z)⁻¹ • star (V i z))) ∧
      ∀ i j x, x ∈ (A i).source → x ∈ (A j).source →
        V i (A i x) = G i j x 0 0 • V j (A j x) := by
  obtain ⟨L,hL,_,htr,hP⟩ := hp
  let V := fun i z => (L i z).col 0
  have he (i j x : X) (hi : x ∈ (A i).source) (hj : x ∈ (A j).source) :
      V i (A i x) = G i j x 0 0 • V j (A j x) := by
    funext k
    simp only [V,← htr i j x hi hj,Matrix.col_apply,Matrix.mul_apply,Fin.sum_univ_one,
      Pi.smul_apply,smul_eq_mul,mul_comm]
  refine ⟨V,fun i z hz => ⟨?_,?_⟩,he⟩
  · exact contDiffAt_pi.mpr fun a => (hL i a 0).contDiffAt ((A i).open_target.mem_nhds hz)
  let x := (A i).symm z
  obtain ⟨hh,hi,hj,hk⟩ := hP x
  obtain ⟨hn,het⟩ := projector hh hi hj hk
  have hc := scalar_change hg ((A i).map_target hz) (ha.1 x)
  have hv : V i z = G i x x 0 0 • V x (A x x) := by
    simpa only [(A i).right_inv hz] using he i x _ ((A i).map_target hz) (ha.1 x)
  rw [hv]
  refine ⟨smul_ne_zero hc hn,?_⟩
  rw [dual_transform _ hc,Matrix.smul_vecMulVec,Matrix.vecMulVec_smul,smul_inv_smul₀ hc]
  exact het

lemma sections (ha : ComplexAtlas A) (hg : Ample A G) :
    ∃ m d : ℕ, ∃ S : X → E n → E d, 0 < m ∧
      (∀ i z, z ∈ (A i).target → DifferentiableAt ℂ (S i) z ∧
        ContDiffAt ℝ ∞ (S i) z ∧ S i z ≠ 0) ∧
      (∀ i j x, x ∈ (A i).source → x ∈ (A j).source →
        S j (A j x) = G i j x 0 0 ^ m • S i (A i x)) ∧
      ∀ x u (a : ℂ), fderiv ℂ (S x) (A x x) u = a • S x (A x x) → u = 0 := by
  obtain ⟨hG,m,d,F,hm,hF,htr,_,himm⟩ := hg
  let e : E 1 := fun _ => 1
  have he : e ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  let S := fun i z => F i (z,e)
  have ht (i j x : X) (hi : x ∈ (A i).source) (hj : x ∈ (A j).source) :
      S j (A j x) = G i j x 0 0 ^ m • S i (A i x) := by
    unfold S
    rw [htr i j x hi hj e,← (hF i (A i x) ((A i).map_source hi) e).2]
    congr 2
    funext k
    have hk : k = 0 := Subsingleton.elim _ _
    simp [Matrix.vecMul,dotProduct,e,hk]
  have hd (i : X) (z : E n) (hz : z ∈ (A i).target) :
      HasFDerivAt (S i) ((fderiv ℂ (F i) (z,e)).comp (ContinuousLinearMap.inl ℂ (E n) (E 1))) z :=
    (hF i z hz e).1.hasFDerivAt.comp z (hasFDerivAt_prodMk_left z e)
  refine ⟨m,d,S,hm,fun i z hz => ⟨(hd i z hz).differentiableAt,?_,?_⟩,ht,?_⟩
  · apply HolomorphicSmooth.vector
    filter_upwards [(A i).open_target.mem_nhds hz] with w hw
    exact (hd i w hw).differentiableAt
  · let x := (A i).symm z
    have h := ht i x x ((A i).map_target hz) (ha.1 x)
    rw [show A i x = z from (A i).right_inv hz] at h
    intro hn
    rw [hn,smul_zero] at h
    exact (himm x e he).1 h
  intro x u a h
  rw [(hd x _ ((A x).map_source (ha.1 x))).fderiv] at h
  exact ((himm x e he).2 (u,0) a h).1

variable {A : Atlas n X} {G : Frames 1 X}

lemma overlap (ha : ComplexAtlas A) (hg : BundleData A G)
    {i j : X} {z : E n} (hz : z ∈ (A i).target) (hj : (A i).symm z ∈ (A j).source) :
    let T := fun w => A j ((A i).symm w)
    let g := fun w => G i j ((A i).symm w) 0 0
    ContDiffAt ℝ ∞ T z ∧ ContDiffAt ℝ ∞ g z ∧ g z ≠ 0 ∧ T z ∈ (A j).target ∧
      ∀ᶠ w in 𝓝 z, w ∈ (A i).target ∧ (A i).symm w ∈ (A j).source := by
  have he := ((A i).open_target.eventually_mem hz).and
    (((A i).continuousAt_symm hz).eventually ((A j).open_source.eventually_mem hj))
  refine ⟨?_,?_,scalar_change hg ((A i).map_target hz) hj,(A j).map_source hj,he⟩
  · apply HolomorphicSmooth.vector
    filter_upwards [he] with w hw
    simpa only [(A i).right_inv hw.1] using ha.2 i j _ ((A i).map_target hw.1) hw.2
  apply HolomorphicSmooth.scalar
  filter_upwards [he] with w hw
  simpa only [(A i).right_inv hw.1] using hg.2.2 i j _ ((A i).map_target hw.1) hw.2 0 0

lemma section_change (ha : ComplexAtlas A) (hg : BundleData A G)
    {S : X → E n → E d} {β : Form n 1 X}
    (hs : ∀ i z, z ∈ (A i).target → DifferentiableAt ℂ (S i) z ∧
      ContDiffAt ℝ ∞ (S i) z ∧ S i z ≠ 0)
    (ht : ∀ i j x, x ∈ (A i).source → x ∈ (A j).source →
      S j (A j x) = G i j x 0 0 ^ m • S i (A i x))
    (hb : ∀ i z v, β i z v = ((star (S i z) ⬝ᵥ S i z)⁻¹ • star (S i z)) ⬝ᵥ
      fderiv ℝ (S i) z (v 0))
    {i j : X} {z : E n} (hz : z ∈ (A i).target) (hj : (A i).symm z ∈ (A j).source) :
    let T := fun w => A j ((A i).symm w)
    let g := fun w => G i j ((A i).symm w) 0 0
    ∀ v, (β j (T z)).compContinuousLinearMap (fderiv ℝ T z) v =
      β i z v + (m:ℂ) * ((g z)⁻¹ * fderiv ℝ g z (v 0)) := by
  let T := fun w => A j ((A i).symm w)
  let g := fun w => G i j ((A i).symm w) 0 0
  obtain ⟨hT,hg',hn,hZ,he⟩ := overlap ha hg hz hj
  have h : ∀ᶠ w in 𝓝 z, (S j ∘ T) w = g w ^ m • S i w := by
    filter_upwards [he] with w hw
    simpa only [Function.comp_apply,T,g,(A i).right_inv hw.1] using ht i j _ ((A i).map_target hw.1) hw.2
  intro T' g' v
  rw [transformed ((hs j _ hZ).2.1.differentiableAt (by simp))
    (hT.differentiableAt (by simp)) (hb j),hb]
  exact gaugePow ((hs i z hz).2.1.differentiableAt (by simp)) (hs i z hz).2.2
    (hg'.differentiableAt (by simp)) hn h _

variable {A : Atlas n X} {G : Frames 1 X}

lemma frame_change (ha : ComplexAtlas A) (hg : BundleData A G)
    {V : X → E n → E d} {α : Form n 1 X}
    (hv : ∀ i z, z ∈ (A i).target → ContDiffAt ℝ ∞ (V i) z ∧ V i z ≠ 0)
    (ht : ∀ i j x, x ∈ (A i).source → x ∈ (A j).source →
      V i (A i x) = G i j x 0 0 • V j (A j x))
    (hb : ∀ i z v, α i z v = ((star (V i z) ⬝ᵥ V i z)⁻¹ • star (V i z)) ⬝ᵥ
      fderiv ℝ (V i) z (v 0))
    {i j : X} {z : E n} (hz : z ∈ (A i).target) (hj : (A i).symm z ∈ (A j).source) :
    let T := fun w => A j ((A i).symm w)
    let g := fun w => G i j ((A i).symm w) 0 0
    ∀ v, α i z v = (α j (T z)).compContinuousLinearMap (fderiv ℝ T z) v +
      (g z)⁻¹ * fderiv ℝ g z (v 0) := by
  let T := fun w => A j ((A i).symm w)
  let g := fun w => G i j ((A i).symm w) 0 0
  obtain ⟨hT,hg',hn,hZ,he⟩ := overlap ha hg hz hj
  have h : ∀ᶠ w in 𝓝 z, V i w = g w • (V j ∘ T) w := by
    filter_upwards [he] with w hw
    simpa only [Function.comp_apply,T,g,(A i).right_inv hw.1] using
      ht i j _ ((A i).map_target hw.1) hw.2
  intro T' g' v
  have h₁ := (hv j _ hZ).1.differentiableAt (by simp)
  have h₂ := hT.differentiableAt (by simp)
  rw [transformed h₁ h₂ (hb j),hb]
  exact gauge (h₁.comp z h₂) (hv j _ hZ).2 (hg'.differentiableAt (by simp)) hn h _

lemma connection_data (A : Atlas n X) (V : X → E n → E d)
    (hv : ∀ i z, z ∈ (A i).target → ContDiffAt ℝ ∞ (V i) z ∧ V i z ≠ 0) :
    ∃ α : Form n 1 X, (∀ i z v, α i z v = ((star (V i z) ⬝ᵥ V i z)⁻¹ • star (V i z)) ⬝ᵥ
      fderiv ℝ (V i) z (v 0)) ∧ ∀ i z, z ∈ (A i).target → ContDiffAt ℝ ∞ (α i) z := by
  let W := fun i z => (star (V i z) ⬝ᵥ V i z)⁻¹ • star (V i z)
  choose α hα using fun i => connection (V i) (W i)
  refine ⟨α,hα,fun i z hz => ?_⟩
  exact conn_smooth (hα i) (hv i z hz).1 (smooth_dual (hv i z hz).1 (hv i z hz).2 fun w => rfl)

variable {A : Atlas n X} {G : Frames 1 X}

lemma grassmann (ha : ComplexAtlas A) (hg : BundleData A G)
    {P : X → Mat d} (hp : Projection A G P) :
    ∃ α : Form n 1 X, (∀ i z, z ∈ (A i).target → ContDiffAt ℝ ∞ (α i) z) ∧
    (∀ i j z, z ∈ (A i).target → (A i).symm z ∈ (A j).source →
      let T := fun w => A j ((A i).symm w)
      let g := fun w => G i j ((A i).symm w) 0 0
      ∀ v, α i z v = (α j (T z)).compContinuousLinearMap (fderiv ℝ T z) v +
        (g z)⁻¹ * fderiv ℝ g z (v 0)) ∧
    ∀ x (v : Fin 2 → E n), chernForm A P 1 x v =
      Complex.I / (2 * Real.pi : ℂ) * extDeriv (α x) (A x x) v := by
  obtain ⟨V,hv,ht⟩ := projected_frames ha hg hp
  have h (i : X) (z : E n) (hz : z ∈ (A i).target) :=
    And.intro (hv i z hz).1 (hv i z hz).2.1
  obtain ⟨α,hα,hs⟩ := connection_data A V h
  refine ⟨α,hs,fun _ _ _ hz hj => frame_change ha hg h ht hα hz hj,fun x v => ?_⟩
  have hz := (A x).map_source (ha.1 x)
  let W := fun z => (star (V x z) ⬝ᵥ V x z)⁻¹ • star (V x z)
  apply localChern (V := V x) (W := W) x (hα x) (h x _ hz).1
    (smooth_dual (h x _ hz).1 (h x _ hz).2 (fun _ => rfl)) (ha.1 x)
  · filter_upwards [(A x).open_target.mem_nhds hz] with w hw
    exact (hv x w hw).2.2
  filter_upwards [(A x).open_target.mem_nhds hz] with w hw
  exact dual_one (h x w hw).2

variable {A : Atlas n X} {G : Frames 1 X}

lemma projective (ha : ComplexAtlas A) (hg : Ample A G) :
    ∃ (m : ℕ) (β : Form n 1 X), 0 < m ∧
    (∀ i z, z ∈ (A i).target → ContDiffAt ℝ ∞ (β i) z) ∧
    (∀ i j z, z ∈ (A i).target → (A i).symm z ∈ (A j).source →
      let T := fun w => A j ((A i).symm w)
      let g := fun w => G i j ((A i).symm w) 0 0
      ∀ v, (β j (T z)).compContinuousLinearMap (fderiv ℝ T z) v =
        β i z v + (m:ℂ) * ((g z)⁻¹ * fderiv ℝ g z (v 0))) ∧
    let c := -(Complex.I / (2 * Real.pi : ℂ)) / (m : ℂ)
    ∀ x, ∀ v : Fin 2 → E n,
      (c * extDeriv (β x) (A x x) v).im = 0 ∧
      (∑ i, c * extDeriv (β x) (A x x) (Function.update v i (Complex.I • v i))) = 0 ∧
      (LinearIndependent ℂ (fun i : Fin 1 => v (evenSlot i)) →
        (∀ i : Fin 1, v (oddSlot i) = Complex.I • v (evenSlot i)) →
        0 < (c * extDeriv (β x) (A x x) v).re) := by
  obtain ⟨m,d,S,hm,hs,ht,hi⟩ := sections ha hg
  obtain ⟨β,hβ,hc⟩ := connection_data A S (fun i z hz => (hs i z hz).2)
  refine ⟨m,β,hm,hc,fun _ _ _ hz hj => section_change ha hg.1 hs ht hβ hz hj,?_⟩
  intro c x
  obtain ⟨hd,hC,hn⟩ := hs x _ ((A x).map_source (ha.1 x))
  let W := fun z => (star (S x z) ⬝ᵥ S x z)⁻¹ • star (S x z)
  obtain ⟨H,r,hH,hr,he⟩ := horizontal_form (V := S x) (W := W) (hβ x) hC hn
    (fun _ => rfl) hd (hi x) hm
  exact positive_test (g := c • extDeriv (β x) (A x x)) hH hr he

lemma glue_derivative (ha : ComplexAtlas A) (hg : BundleData A G)
    {β : Form n 1 X} (hb : ∀ i z, z ∈ (A i).target → ContDiffAt ℝ ∞ (β i) z)
    (ht : ∀ i j z, z ∈ (A i).target → (A i).symm z ∈ (A j).source →
      let T := fun w => A j ((A i).symm w)
      let g := fun w => G i j ((A i).symm w) 0 0
      ∀ v, (β j (T z)).compContinuousLinearMap (fderiv ℝ T z) v =
        β i z v + (m:ℂ) * ((g z)⁻¹ * fderiv ℝ g z (v 0))) (c : ℂ) :
    SmoothForm A (fun i => c • extDeriv (β i)) := by
  refine ⟨fun i z hz => ((d_smooth (hb i z hz)).const_smul c).contDiffWithinAt,?_⟩
  intro i j x hi hj
  let T := fun w => A j ((A i).symm w)
  let g := fun w => G i j ((A i).symm w) 0 0
  have hz := (A i).map_source hi
  obtain ⟨hT,hg',hn,hZ,he⟩ := overlap ha hg hz (j := j) (by rwa [(A i).left_inv hi])
  have hd := pull_closed (T := T) (g := g) hT hg' hn (hb i _ hz) (hb j _ hZ) (m:ℂ)
    (he.mono (fun w hw => ht i j w hw.1 hw.2))
  rw [show T (A i x) = A j x by simp only [T,(A i).left_inv hi]] at hd
  dsimp only
  rw [Pi.smul_apply,Pi.smul_apply,hd]
  rfl

variable {A : Atlas n X} {G : Frames 1 X}

theorem representative (ha : ComplexAtlas A) (hg : Ample A G)
    {P : X → Mat d} (hp : Projection A G P) :
    ∃ f : Form n 2 X, SmoothForm A f ∧
      Exact A 2 (fun x v => f x (A x x) v - chernForm A P 1 x v) ∧
      ∀ x, extDeriv (f x) (A x x) = 0 ∧
        ∀ v : Fin 2 → E n, (f x (A x x) v).im = 0 ∧
          (∑ i, f x (A x x) (Function.update v i (Complex.I • v i))) = 0 ∧
          (LinearIndependent ℂ (fun i : Fin 1 => v (evenSlot i)) →
            (∀ i : Fin 1, v (oddSlot i) = Complex.I • v (evenSlot i)) →
            0 < (f x (A x x) v).re) := by
  obtain ⟨α,hα,htα,he⟩ := grassmann ha hg.1 hp
  obtain ⟨m,β,hm,hβ,htβ,hpos⟩ := projective ha hg
  let k := Complex.I / (2 * Real.pi : ℂ)
  let c := -k / (m:ℂ)
  have hcm : c * (m:ℂ) = -k := div_mul_cancel₀ _ (by exact_mod_cast hm.ne')
  let f : Form n 2 X := fun i => c • extDeriv (β i)
  let b : Form n 1 X := fun i => c • β i + (-k) • α i
  have hb : SmoothForm A b := by
    refine ⟨fun i z hz => ?_,?_⟩
    · exact (((hβ i z hz).const_smul c).add
        ((hα i z hz).const_smul (-k))).contDiffWithinAt
    intro i j x hi hj
    have hz := (A i).map_source hi
    have hj' : (A i).symm (A i x) ∈ (A j).source := by rwa [(A i).left_inv hi]
    have h₁ := htα i j _ hz hj'
    have h₂ := htβ i j _ hz hj'
    simp only [(A i).left_inv hi] at h₁ h₂
    apply ContinuousAlternatingMap.ext
    intro v
    simp only [b,Pi.add_apply,Pi.smul_apply,ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.compContinuousLinearMap_apply,
      smul_eq_mul]
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply] at h₁ h₂
    rw [h₁,h₂,mul_add c _ ((m:ℂ)*_),← mul_assoc c (m:ℂ),hcm]
    ring
  refine ⟨f,glue_derivative ha hg.1 hβ htβ c,?_,fun x => ⟨?_,hpos x⟩⟩
  · refine ⟨b,hb,fun x v => ?_⟩
    have hz := (A x).map_source (ha.1 x)
    have h₁ : ContDiffAt ℝ ∞ (c • β x) (A x x) := (hβ x _ hz).const_smul c
    have h₂ : ContDiffAt ℝ ∞ ((-k) • α x) (A x x) := (hα x _ hz).const_smul (-k)
    unfold b f
    rw [extDeriv_add (h₁.differentiableAt (by simp)) (h₂.differentiableAt (by simp)),
      d_scale (hβ x _ hz),d_scale (hα x _ hz)]
    simp only [Pi.smul_apply,ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,
      smul_eq_mul,k,neg_mul,sub_eq_add_neg,he]
  have h := hβ x _ ((A x).map_source (ha.1 x))
  unfold f
  rw [d_scale (d_smooth h),extDeriv_extDeriv_apply h two_le,smul_zero]

theorem ample_line [T2Space X] [CompactSpace X] {A : Atlas n X} {G : Frames 1 X}
    (ha : ComplexAtlas A) (hg : Ample A G) : PositiveRepresentative A G 1 := by
  obtain ⟨d,P,hp⟩ := BundleProjection.exists_projection ha hg.1
  obtain ⟨f,hf,he,ht⟩ := representative ha hg hp
  exact ⟨d,P,f,hp,hf,he,ht⟩

end LinePositive
end

/-!
First Chern classes via determinant coordinates. Compute the derivative of det at one
and deduce Jacobi's formula. The trace of the connection matrix transforms by the
logarithmic derivative of the determinant. Thus holomorphic coordinates for a
projective immersion by a power of the determinant line suffice in every rank.
-/
open OMA.S_mo_245543
open Set Filter Topology Module LinePositive
open scoped ContDiff Matrix ComplexConjugate
noncomputable section
namespace FirstChern
variable {n r s d m : ℕ} {X : Type} [TopologicalSpace X]

lemma moved (σ : Equiv.Perm (Fin r)) (hσ : σ ≠ 1) (i : Fin r) :
    ∃ j ∈ Finset.univ.erase i, σ j ≠ j := by
  by_contra! h
  have he (j : Fin r) (hj : j ≠ i) : σ j = j :=
    h j (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)
  apply hσ
  apply Equiv.ext
  intro j
  change σ j = j
  by_cases hj : j = i
  · subst j
    by_contra hi
    exact hi (σ.injective (he _ hi))
  exact he _ hj

lemma det_diff {𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    {B : E n → Mat r} {z : E n}
    (h : ∀ i j, DifferentiableAt 𝕜 (fun w => B w i j) z) :
    DifferentiableAt 𝕜 (fun w => (B w).det) z := by
  simp only [Matrix.det_apply']
  apply DifferentiableAt.fun_sum
  intro σ _
  exact (differentiableAt_const ((Equiv.Perm.sign σ).val : ℂ)).mul
    (HasFDerivAt.finsetProd (fun i _ => (h (σ i) i).hasFDerivAt)).differentiableAt

lemma det_at_id {B : E n → Mat r} {z : E n}
    (h : ∀ i j, DifferentiableAt ℝ (fun w => B w i j) z) (he : B z = 1) (u : E n) :
    fderiv ℝ (fun w => (B w).det) z u =
      (Matrix.of fun i j => fderiv ℝ (fun w => B w i j) z u).trace := by
  let f := fun (σ : Equiv.Perm (Fin r)) (w : E n) => ∏ i, B w (σ i) i
  have hf (σ : Equiv.Perm (Fin r)) : DifferentiableAt ℝ (f σ) z :=
    (HasFDerivAt.finsetProd (fun i _ => (h (σ i) i).hasFDerivAt)).differentiableAt
  have hdet : (fun w => (B w).det) = fun w => ∑ σ, ((Equiv.Perm.sign σ).val : ℂ) • f σ w :=
    funext fun w => Matrix.det_apply' _
  rw [hdet,fderiv_fun_sum (A := fun σ w => ((Equiv.Perm.sign σ).val : ℂ) • f σ w)
    (fun σ _ => (hf σ).const_smul ((Equiv.Perm.sign σ).val : ℂ)),sum_apply,Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
  · simp only [map_one,Units.val_one,Int.cast_one,one_smul,f,Equiv.Perm.one_apply]
    rw [fderiv_finsetProd (fun i _ => h i i),sum_apply]
    simp [Matrix.trace,Matrix.diag_apply,he]
  intro σ _ hσ
  rw [fderiv_fun_const_smul (hf σ),smul_apply]
  unfold f
  rw [fderiv_finsetProd (fun i _ => h (σ i) i),sum_apply]
  apply smul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨j,hj,hm⟩ := moved σ hσ i
  rw [smul_apply,Finset.prod_eq_zero hj (by rw [he,Matrix.one_apply,if_neg hm]),zero_smul]

lemma dMul {L : E n → Matrix (Fin d) (Fin r) ℂ} {M : E n → Matrix (Fin r) (Fin s) ℂ}
    {z : E n} (hl : ∀ i j, DifferentiableAt ℝ (fun w => L w i j) z)
    (hm : ∀ i j, DifferentiableAt ℝ (fun w => M w i j) z) (u : E n) :
    (Matrix.of fun i j => fderiv ℝ (fun w => (L w * M w) i j) z u) =
      L z * (Matrix.of fun i j => fderiv ℝ (fun w => M w i j) z u) +
      (Matrix.of fun i j => fderiv ℝ (fun w => L w i j) z u) * M z := by
  ext i j
  simp only [Matrix.of_apply,Matrix.add_apply,Matrix.mul_apply]
  rw [fderiv_fun_sum (A := fun k w => L w i k * M w k j)
    (fun k _ => (hl i k).mul (hm k j)),sum_apply,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [fderiv_fun_mul (hl i k) (hm k j),add_apply,smul_apply,smul_apply,
    smul_eq_mul,smul_eq_mul,mul_comm (M z k j)]

lemma mulDiff {L : E n → Matrix (Fin d) (Fin r) ℂ} {M : E n → Matrix (Fin r) (Fin s) ℂ}
    {z : E n} (hl : ∀ i j, DifferentiableAt ℝ (fun w => L w i j) z)
    (hm : ∀ i j, DifferentiableAt ℝ (fun w => M w i j) z) (i : Fin d) (j : Fin s) :
    DifferentiableAt ℝ (fun w => (L w * M w) i j) z := by
  simp only [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun k _ => (hl i k).mul (hm k j)

lemma dLeft (L : Matrix (Fin d) (Fin r) ℂ) {M : E n → Matrix (Fin r) (Fin s) ℂ}
    {z : E n} (hm : ∀ i j, DifferentiableAt ℝ (fun w => M w i j) z) (u : E n) :
    (Matrix.of fun i j => fderiv ℝ (fun w => (L * M w) i j) z u) =
      L * (Matrix.of fun i j => fderiv ℝ (fun w => M w i j) z u) := by
  simpa [show (Matrix.of fun (_ : Fin d) (_ : Fin r) => (0:ℂ)) = 0 from rfl] using
    dMul (L := fun _ => L) (fun _ _ => differentiableAt_const _) hm u

lemma jacobi {M : E n → Mat r} {z : E n} (hm : ∀ i j, DifferentiableAt ℝ (fun w => M w i j) z)
    (B : Mat r) (hb : B * M z = 1) (u : E n) :
    (M z).det⁻¹ * fderiv ℝ (fun w => (M w).det) z u =
      (B * (Matrix.of fun i j => fderiv ℝ (fun w => M w i j) z u)).trace := by
  have h : B.det = (M z).det⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← Matrix.det_mul,hb,Matrix.det_one]
  have he := det_at_id (B := fun w => B * M w)
    (mulDiff (L := fun _ => B) (fun _ _ => differentiableAt_const _) hm) hb u
  have hd : (fun w => (B * M w).det) = fun w => B.det • (M w).det :=
    funext fun w => Matrix.det_mul _ _
  rw [hd,fderiv_fun_const_smul (det_diff hm),smul_apply,smul_eq_mul,h,dLeft B hm] at he
  exact he

open Matrix in
lemma trace_product {L U T : Matrix (Fin d) (Fin r) ℂ}
    {W R S : Matrix (Fin r) (Fin d) ℂ}
    (h : W * L = 1) (hu : W * U + R * L = 0) :
    let P := L * W
    let A := L * R + U * W
    let B := L * S + T * W
    (P * (A * B) * P).trace = (R * T).trace + (W * U * (W * T)).trace := by
  intro P A B
  have ha : W * A = R + W * U * W := by
    unfold A
    rw [Matrix.mul_add,← Matrix.mul_assoc,h,Matrix.one_mul,Matrix.mul_assoc W U W]
  have hae : W * A * L = 0 := by
    rw [ha,Matrix.add_mul,Matrix.mul_assoc _ W L,h,Matrix.mul_one,add_comm,hu]
  have hb : B * L = L * (S * L) + T := by
    unfold B
    rw [Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_assoc,h,Matrix.mul_one]
  have he : W * (A * B) * L = R * T + W * U * (W * T) := by
    rw [← Matrix.mul_assoc W A,Matrix.mul_assoc _ B,hb,Matrix.mul_add,
      ← Matrix.mul_assoc _ L,hae,Matrix.zero_mul,zero_add,ha,Matrix.add_mul,
      Matrix.mul_assoc _ W T]
  have hP : P * P = P := by
    unfold P
    rw [Matrix.mul_assoc,← Matrix.mul_assoc W,h,Matrix.one_mul]
  rw [Matrix.trace_mul_cycle,hP,show P = L * W from rfl,Matrix.mul_assoc L,
    Matrix.trace_mul_comm L,he,Matrix.trace_add]

open Matrix in
lemma trace_commutator {L U T : Matrix (Fin d) (Fin r) ℂ}
    {W R S : Matrix (Fin r) (Fin d) ℂ}
    (h : W * L = 1) (hu : W * U + R * L = 0) (ht : W * T + S * L = 0) :
    let P := L * W
    let A := L * R + U * W
    let B := L * S + T * W
    (P * (A * B - B * A) * P).trace = (R * T).trace - (S * U).trace := by
  dsimp only
  rw [Matrix.mul_sub,Matrix.sub_mul,trace_sub,trace_product (T := T) (S := S) h hu,
    trace_product (T := U) (S := R) h ht,trace_mul_comm (W * U) (W * T)]
  abel

lemma exterior_sum {f : Fin r → E n → E n [⋀^Fin 1]→L[ℝ] ℂ} {z : E n}
    (hf : ∀ i, ContDiffAt ℝ ∞ (f i) z) (t : Finset (Fin r)) :
    extDeriv (∑ i ∈ t, f i) z = ∑ i ∈ t,extDeriv (f i) z := by
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    change extDeriv (fun _ => (0 : E n [⋀^Fin 1]→L[ℝ] ℂ)) z = 0
    simp [extDeriv]
    apply ContinuousAlternatingMap.ext
    intro v
    rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    exact Finset.sum_eq_zero fun _ _ => smul_zero _
  | @insert j t hj ih =>
    have hd : DifferentiableAt ℝ (∑ i ∈ t,f i) z :=
      DifferentiableAt.sum (fun i _ => (hf i).differentiableAt (by simp))
    rw [Finset.sum_insert hj, Finset.sum_insert hj,extDeriv_add
      ((hf j).differentiableAt (by simp)) hd,ih]

lemma coordinate (V : E n → E d) {z : E n} (hv : DifferentiableAt ℝ V z) (u : E n)
    (k : Fin d) : fderiv ℝ (fun w => V w k) z u = fderiv ℝ V z u k := by
  rw [fderiv_apply hv]
  rfl

lemma traceForm (L : E n → Matrix (Fin d) (Fin r) ℂ) (W : E n → Matrix (Fin r) (Fin d) ℂ) :
    ∃ α : E n → E n [⋀^Fin 1]→L[ℝ] ℂ, ∀ z,
    (∀ i j, ContDiffAt ℝ ∞ (fun w => L w i j) z) →
    (∀ i j, ContDiffAt ℝ ∞ (fun w => W w i j) z) →
    let D := fun u : E n => Matrix.of fun i j => fderiv ℝ (fun w => L w i j) z u
    let B := fun u : E n => Matrix.of fun i j => fderiv ℝ (fun w => W w i j) z u
    ContDiffAt ℝ ∞ α z ∧
    (∀ v, α z v = (W z * D (v 0)).trace) ∧
    ∀ v, extDeriv α z v = (B (v 0) * D (v 1)).trace - (B (v 1) * D (v 0)).trace := by
  let F := fun (i : Fin r) (w : E n) (j : Fin d) => L w j i
  let G := fun (i : Fin r) (w : E n) (j : Fin d) => W w i j
  choose a ha using fun i => connection (F i) (G i)
  refine ⟨∑ i,a i,?_⟩
  intro z hl hw D B
  have hf (i : Fin r) : ContDiffAt ℝ ∞ (F i) z := contDiffAt_pi.mpr (fun j => hl j i)
  have hg (i : Fin r) : ContDiffAt ℝ ∞ (G i) z := contDiffAt_pi.mpr (fun j => hw i j)
  have hs (i : Fin r) := conn_smooth (ha i) (hf i) (hg i)
  have hd (u : E n) (i : Fin r) (j : Fin d) : D u j i = fderiv ℝ (F i) z u j :=
    coordinate _ ((hf i).differentiableAt (by simp)) _ _
  have hb (u : E n) (i : Fin r) (j : Fin d) : B u i j = fderiv ℝ (G i) z u j :=
    coordinate _ ((hg i).differentiableAt (by simp)) _ _
  refine ⟨?_,?_,?_⟩
  · rw [show (∑ i,a i) = fun z => ∑ i,a i z by funext z;rw [Finset.sum_apply]]
    exact ContDiffAt.sum (fun i _ => hs i)
  · intro v
    simp only [Finset.sum_apply,ContinuousAlternatingMap.sum_apply,ha,Matrix.trace,
      Matrix.diag_apply,Matrix.mul_apply,hd,dotProduct,G]
  · intro v
    rw [exterior_sum hs,ContinuousAlternatingMap.sum_apply,Matrix.trace,Matrix.trace,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [dConn (ha i) (hf i) (hg i)]
    simp only [Matrix.diag_apply,Matrix.mul_apply,hd,hb,dotProduct]

lemma dcongr {M N : E n → Matrix (Fin d) (Fin r) ℂ}
    {z : E n} (h : ∀ᶠ w in 𝓝 z, M w = N w) (u : E n) :
    (Matrix.of fun i j => fderiv ℝ (fun w => M w i j) z u) =
      (Matrix.of fun i j => fderiv ℝ (fun w => N w i j) z u) := by
  ext i j
  have he : (fun w => M w i j) =ᶠ[𝓝 z] fun w => N w i j :=
    h.mono fun w hw => congrArg (fun B => B i j) hw
  rw [Matrix.of_apply,Matrix.of_apply,he.fderiv_eq]

lemma commutator_formula {L : E n → Matrix (Fin d) (Fin r) ℂ}
    {W : E n → Matrix (Fin r) (Fin d) ℂ} {P : E n → Mat d}
    {z : E n} (hl : ∀ i j, DifferentiableAt ℝ (fun w => L w i j) z)
    (hw : ∀ i j, DifferentiableAt ℝ (fun w => W w i j) z)
    (hi : ∀ᶠ w in 𝓝 z, W w * L w = 1)
    (hp : ∀ᶠ w in 𝓝 z, P w = L w * W w) (u v : E n) :
    let D := fun t : E n => Matrix.of fun i j => fderiv ℝ (fun w => L w i j) z t
    let B := fun t : E n => Matrix.of fun i j => fderiv ℝ (fun w => W w i j) z t
    let C := fun t : E n => Matrix.of fun i j => fderiv ℝ (fun w => P w i j) z t
    (P z * (C u * C v - C v * C u) * P z).trace =
      (B u * D v).trace - (B v * D u).trace := by
  intro D B C
  have he (t : E n) : C t = L z * B t + D t * W z :=
    (dcongr (N := fun w => L w * W w) hp t).trans (dMul hl hw t)
  have hh (t : E n) : W z * D t + B t * L z = 0 := by
    have h' := dcongr (M := fun w => W w * L w) (N := fun _ => 1) hi t
    rw [dMul hw hl] at h'
    simpa [B,D,show (Matrix.of fun (_ _ : Fin r) => (0:ℂ)) = 0 from rfl] using h'
  rw [he,he,hp.self_of_nhds]
  exact trace_commutator hi.self_of_nhds (hh _) (hh _)

lemma local_trace {A : Atlas n X} {P : X → Mat d} (x : X)
    {L : E n → Matrix (Fin d) (Fin r) ℂ} {W : E n → Matrix (Fin r) (Fin d) ℂ}
    {α : E n → E n [⋀^Fin 1]→L[ℝ] ℂ} (hx : x ∈ (A x).source)
    (hl : ∀ i j, DifferentiableAt ℝ (fun w => L w i j) (A x x))
    (hw : ∀ i j, DifferentiableAt ℝ (fun w => W w i j) (A x x))
    (hi : ∀ᶠ w in 𝓝 (A x x), W w * L w = 1)
    (hp : ∀ᶠ w in 𝓝 (A x x), P ((A x).symm w) = L w * W w)
    (hα :
      let D := fun t : E n => Matrix.of fun i j => fderiv ℝ (fun w => L w i j) (A x x) t
      let B := fun t : E n => Matrix.of fun i j => fderiv ℝ (fun w => W w i j) (A x x) t
      ∀ v, extDeriv α (A x x) v = (B (v 0) * D (v 1)).trace - (B (v 1) * D (v 0)).trace)
    (v : Fin 2 → E n) :
    chernForm A P 1 x v = Complex.I / (2 * Real.pi : ℂ) * extDeriv α (A x x) v := by
  have he : curvature A P x (v 1) (v 0) = -curvature A P x (v 0) (v 1) := by
    unfold curvature
    dsimp only
    rw [← smul_neg,← Matrix.neg_mul,← Matrix.mul_neg,neg_sub]
  rw [chernForm_one,he,Matrix.trace_neg,sub_neg_eq_add,← two_mul,mul_div_cancel_left₀ _
    (by norm_num : (2:ℂ) ≠ 0)]
  have ht := commutator_formula (P := fun w => P ((A x).symm w)) hl hw hi hp (v 0) (v 1)
  simp only [(A x).left_inv hx] at ht
  unfold curvature
  dsimp only
  rw [Matrix.trace_smul,smul_eq_mul,ht,hα]

lemma gauge_trace {L M : E n → Matrix (Fin d) (Fin r) ℂ} {g : E n → Mat r} {z : E n}
    {W B : Matrix (Fin r) (Fin d) ℂ}
    (hl : ∀ᶠ w in 𝓝 z, L w = M w * g w)
    (hm : ∀ i j, DifferentiableAt ℝ (fun w => M w i j) z)
    (hg : ∀ i j, DifferentiableAt ℝ (fun w => g w i j) z)
    (hw : W * L z = 1) (hb : B * M z = 1) (hp : L z * W = M z * B) (u : E n) :
    (W * (Matrix.of fun i j => fderiv ℝ (fun w => L w i j) z u)).trace =
      (B * (Matrix.of fun i j => fderiv ℝ (fun w => M w i j) z u)).trace +
      (g z).det⁻¹ * fderiv ℝ (fun w => (g w).det) z u := by
  have h := hl.self_of_nhds
  have he : W * M z * g z = 1 := by rw [Matrix.mul_assoc,← h,hw]
  have h' : g z * W = B := by
    calc
      _ = B * L z * W := by rw [h,← Matrix.mul_assoc B,hb,Matrix.one_mul]
      _ = B := by rw [Matrix.mul_assoc,hp,← Matrix.mul_assoc,hb,Matrix.one_mul]
  rw [jacobi hg _ he u,dcongr (N := fun w => M w * g w) hl u,dMul hm hg u,
    Matrix.mul_add,Matrix.trace_add,← Matrix.mul_assoc W (M z),add_comm,
    ← Matrix.mul_assoc W _ (g z),Matrix.trace_mul_cycle W _ (g z),h']

open BundleProjection

lemma recover {P : Mat d} {M : Matrix (Fin d) (Fin r) ℂ}
    (h : P.IsHermitian) (hi : P * P = P) (hm : Function.Injective M.mulVec)
    (he : range M.mulVec = range P.mulVec) : P = M * (Mᴴ * M)⁻¹ * Mᴴ := by
  let Q := M * (Mᴴ * M)⁻¹ * Mᴴ
  have hmul {B C : Mat d} (hs : B * B = B) (hr : range B.mulVec = range C.mulVec) :
      B * C = C := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← Matrix.mulVec_mulVec]
    obtain ⟨v,hv⟩ := (show C.mulVec (Pi.single j 1) ∈ range B.mulVec from
      hr.symm ▸ mem_range_self _)
    rw [← hv,Matrix.mulVec_mulVec,hs]
  have hr : range P.mulVec = range Q.mulVec := he.symm.trans (sameRange M hm)
  have h₁ := hmul hi hr
  have h₂ := congrArg Matrix.conjTranspose (hmul (idem M hm) hr.symm)
  rw [Matrix.conjTranspose_mul,h.eq,(hermitian M).eq] at h₂
  exact h₂.symm.trans h₁

variable {A : Atlas n X} {G : Frames r X}

lemma frameData (ha : ComplexAtlas A) (hg : BundleData A G)
    {P : X → Mat d} (hp : Projection A G P) :
    ∃ (L : X → E n → Matrix (Fin d) (Fin r) ℂ)
      (W : X → E n → Matrix (Fin r) (Fin d) ℂ),
      (∀ i z, z ∈ (A i).target →
        (∀ a b, ContDiffAt ℝ ∞ (fun w => L i w a b) z) ∧
        (∀ a b, ContDiffAt ℝ ∞ (fun w => W i w a b) z) ∧
        W i z * L i z = 1 ∧ P ((A i).symm z) = L i z * W i z) ∧
      ∀ i j x, x ∈ (A i).source → x ∈ (A j).source →
        L j (A j x) * G i j x = L i (A i x) := by
  obtain ⟨L,hL,_,htr,hP⟩ := hp
  let W := fun i z => ((L i z)ᴴ * L i z)⁻¹ * (L i z)ᴴ
  have hinj (i x : X) (hi : x ∈ (A i).source) :
      Function.Injective (L i (A i x)).mulVec := by
    intro u v he
    have h : (G i x x).mulVec u = (G i x x).mulVec v := by
      apply (hP x).2.2.1
      rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,htr i x x hi (ha.1 x),he]
    have he' := congrArg (G x i x).mulVec h
    rwa [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hg.2.1 i x i x hi (ha.1 x) hi,
      hg.1 i x hi,Matrix.one_mulVec,Matrix.one_mulVec] at he'
  have hn (i : X) (z : E n) (hz : z ∈ (A i).target) : Function.Injective (L i z).mulVec := by
    simpa only [(A i).right_inv hz] using hinj i _ ((A i).map_target hz)
  refine ⟨L,W,?_,htr⟩
  intro i z hz
  have hh := (A i).open_target.mem_nhds hz
  refine ⟨fun a b => (hL i a b).contDiffAt hh,?_,?_,?_⟩
  · have hT : ∀ a b, ContDiffOn ℝ ∞ (fun w => (L i w)ᴴ a b) (A i).target := fun a b =>
      (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff.comp_contDiffOn (hL i b a)
    have hinv := invSmooth (B := fun w => (L i w)ᴴ * L i w)
      (mulSmooth hT (hL i)) (fun w hw => gram _ (hn i w hw))
    intro a b
    exact (mulSmooth (L := fun w => ((L i w)ᴴ * L i w)⁻¹) (B := fun w => (L i w)ᴴ)
      hinv hT a b).contDiffAt hh
  · unfold W
    rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (gram _ (hn i z hz))]
  let x := (A i).symm z
  have hi : x ∈ (A i).source := (A i).map_target hz
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hP x
  have he := invariant _ _ h₃ (hinj i x hi)
    (htr i x x hi (ha.1 x)) (htr x i x (ha.1 x) hi)
  rw [show A i x = z from (A i).right_inv hz] at he
  exact (recover h₁ h₂ h₃ h₄).trans (he.trans (Matrix.mul_assoc _ _ _))

variable {A : Atlas n X} {G : Frames r X}

lemma detBundle (hg : BundleData A G) {H : Frames 1 X}
    (he : ∀ i j x, H i j x 0 0 = (G i j x).det) : BundleData A H := by
  refine ⟨?_,?_,?_⟩
  · intro i x hi
    ext a b
    have ha : a = 0 := Subsingleton.elim _ _
    have hb : b = 0 := Subsingleton.elim _ _
    rw [ha,hb,he,hg.1 i _ hi,Matrix.det_one,Matrix.one_apply_eq]
  · intro i j k x hi hj hk
    ext a b
    have ha : a = 0 := Subsingleton.elim _ _
    have hb : b = 0 := Subsingleton.elim _ _
    rw [Matrix.mul_apply,Fin.sum_univ_one,ha,hb,he,he,he,
      ← Matrix.det_mul,hg.2.1 i j k x hi hj hk]
  intro i j x hi hj a b
  have ha : a = 0 := Subsingleton.elim _ _
  have hb : b = 0 := Subsingleton.elim _ _
  simp only [ha,hb,he]
  exact det_diff (B := fun w => G i j ((A i).symm w)) (hg.2.2 i j x hi hj)

lemma detConnection (ha : ComplexAtlas A) (hg : BundleData A G)
    {P : X → Mat d} (hp : Projection A G P) :
    ∃ α : Form n 1 X, (∀ i z, z ∈ (A i).target → ContDiffAt ℝ ∞ (α i) z) ∧
    (∀ i j z, z ∈ (A i).target → (A i).symm z ∈ (A j).source →
      let T := fun w => A j ((A i).symm w)
      let g := fun w => (G i j ((A i).symm w)).det
      ∀ v, α i z v = (α j (T z)).compContinuousLinearMap (fderiv ℝ T z) v +
        (g z)⁻¹ * fderiv ℝ g z (v 0)) ∧
    ∀ x (v : Fin 2 → E n), chernForm A P 1 x v =
      Complex.I / (2 * Real.pi : ℂ) * extDeriv (α x) (A x x) v := by
  obtain ⟨L,W,h,htr⟩ := frameData ha hg hp
  choose α hα using fun i => traceForm (L i) (W i)
  have he (i : X) (z : E n) (hz : z ∈ (A i).target) :=
    hα i z (h i z hz).1 (h i z hz).2.1
  refine ⟨α,fun i z hz => (he i z hz).1,?_,?_⟩
  · intro i j z hz hj T
    let x := (A i).symm z
    have hi := (A i).map_target hz
    have ht : DifferentiableAt ℝ T z := by
      simpa only [(A i).right_inv hz] using (ha.2 i j _ hi hj).restrictScalars ℝ
    have ht' : T z ∈ (A j).target := (A j).map_source hj
    let M := L j ∘ T
    let g := fun w => G i j ((A i).symm w)
    have ho : ∀ᶠ w in 𝓝 z, L i w = M w * g w := by
      filter_upwards [(A i).open_target.mem_nhds hz,((A i).continuousAt_symm hz).eventually
        ((A j).open_source.eventually_mem hj)] with w hw hw'
      simpa only [M,T,g,Function.comp_apply,(A i).right_inv hw] using
        (htr i j _ ((A i).map_target hw) hw').symm
    have hd (a b) := ((h j _ ht').1 a b).differentiableAt (by simp)
    have hm (a b) : DifferentiableAt ℝ (fun w => M w a b) z := (hd a b).comp z ht
    have hh (a b) : DifferentiableAt ℝ (fun w => g w a b) z := by
      simpa only [g,(A i).right_inv hz] using (hg.2.2 i j _ hi hj a b).restrictScalars ℝ
    have hP : L i z * W i z = M z * W j (T z) := by
      rw [← (h i z hz).2.2.2,show M z = L j (T z) from rfl,← (h j _ ht').2.2.2]
      simp only [T,(A j).left_inv hj]
    intro g' v
    rw [(he i _ hz).2.1,ContinuousAlternatingMap.compContinuousLinearMap_apply,(he j _ ht').2.1]
    have hT := gauge_trace (M := M) (g := g) ho hm hh
      (h i z hz).2.2.1 (h j _ ht').2.2.1 hP (v 0)
    have hD (a b) : fderiv ℝ (fun w => M w a b) z (v 0) =
        fderiv ℝ (fun w => L j w a b) (T z) (fderiv ℝ T z (v 0)) := by
      change fderiv ℝ ((fun w => L j w a b) ∘ T) z (v 0) = _
      rw [fderiv_comp z (hd a b) ht]
      rfl
    simp only [hD] at hT
    exact hT
  intro x v
  have hz := (A x).map_source (ha.1 x)
  apply local_trace (L := L x) (W := W x) x (ha.1 x)
    (fun a b => ((h x _ hz).1 a b).differentiableAt (by simp))
    (fun a b => ((h x _ hz).2.1 a b).differentiableAt (by simp)) _ _ (he x _ hz).2.2
  · filter_upwards [(A x).open_target.mem_nhds hz] with w hw using (h x w hw).2.2.1
  filter_upwards [(A x).open_target.mem_nhds hz] with w hw using (h x w hw).2.2.2

variable {A : Atlas n X}

lemma line_coordinates {G : Frames 1 X} (hg : BundleData A G)
    {S : X → E n → E d} (hm : 0 < m)
    (hs : ∀ i z, z ∈ (A i).target → DifferentiableAt ℂ (S i) z ∧ S i z ≠ 0)
    (ht : ∀ i j x, x ∈ (A i).source → x ∈ (A j).source →
      S j (A j x) = G i j x 0 0 ^ m • S i (A i x))
    (hi : ∀ x u (a : ℂ), fderiv ℂ (S x) (A x x) u = a • S x (A x x) → u = 0)
    (ha : ComplexAtlas A) :
    ∃ (m : ℕ) (β : Form n 1 X), 0 < m ∧
    (∀ i z, z ∈ (A i).target → ContDiffAt ℝ ∞ (β i) z) ∧
    (∀ i j z, z ∈ (A i).target → (A i).symm z ∈ (A j).source →
      let T := fun w => A j ((A i).symm w)
      let g := fun w => G i j ((A i).symm w) 0 0
      ∀ v, (β j (T z)).compContinuousLinearMap (fderiv ℝ T z) v =
        β i z v + (m:ℂ) * ((g z)⁻¹ * fderiv ℝ g z (v 0))) ∧
    let c := -(Complex.I / (2 * Real.pi : ℂ)) / (m : ℂ)
    ∀ x, ∀ v : Fin 2 → E n,
      (c * extDeriv (β x) (A x x) v).im = 0 ∧
      (∑ i, c * extDeriv (β x) (A x x) (Function.update v i (Complex.I • v i))) = 0 ∧
      (LinearIndependent ℂ (fun i : Fin 1 => v (evenSlot i)) →
        (∀ i : Fin 1, v (oddSlot i) = Complex.I • v (evenSlot i)) →
        0 < (c * extDeriv (β x) (A x x) v).re) := by
  have hs' (i : X) (z : E n) (hz : z ∈ (A i).target) : DifferentiableAt ℂ (S i) z ∧
      ContDiffAt ℝ ∞ (S i) z ∧ S i z ≠ 0 := by
    refine ⟨(hs i z hz).1,HolomorphicSmooth.vector ?_,(hs i z hz).2⟩
    filter_upwards [(A i).open_target.mem_nhds hz] with w hw using (hs i w hw).1
  obtain ⟨β,hβ,hc⟩ := connection_data A S (fun i z hz => (hs' i z hz).2)
  refine ⟨m,β,hm,hc,fun _ _ _ hz hj => section_change ha hg hs' ht hβ hz hj,?_⟩
  intro c x
  obtain ⟨hd,hC,hn⟩ := hs' x _ ((A x).map_source (ha.1 x))
  let W := fun z => (star (S x z) ⬝ᵥ S x z)⁻¹ • star (S x z)
  obtain ⟨H,r,hH,hr,he⟩ := horizontal_form (V := S x) (W := W) (hβ x) hC hn
    (fun _ => rfl) hd (hi x) hm
  exact positive_test (g := c • extDeriv (β x) (A x x)) hH hr he

theorem positive_of_det [CompactSpace X] [T2Space X] {G : Frames r X}
    (ha : ComplexAtlas A) (hg : BundleData A G)
    {S : X → E n → E d} (hm : 0 < m)
    (hs : ∀ i z, z ∈ (A i).target → DifferentiableAt ℂ (S i) z ∧ S i z ≠ 0)
    (ht : ∀ i j x, x ∈ (A i).source → x ∈ (A j).source →
      S j (A j x) = (G i j x).det ^ m • S i (A i x))
    (hi : ∀ x u (a : ℂ), fderiv ℂ (S x) (A x x) u = a • S x (A x x) → u = 0) :
    PositiveRepresentative A G 1 := by
  obtain ⟨N,P,hp⟩ := BundleProjection.exists_projection ha hg
  let H : Frames 1 X := fun i j x => Matrix.of fun _ _ => (G i j x).det
  have hh : BundleData A H := detBundle hg (fun _ _ _ => rfl)
  obtain ⟨α,hα,htα,he⟩ := detConnection ha hg hp
  obtain ⟨m,β,hm,hβ,htβ,hpos⟩ := line_coordinates hh hm hs ht hi ha
  let k := Complex.I / (2 * Real.pi : ℂ)
  let c := -k / (m:ℂ)
  have hcm : c * (m:ℂ) = -k := div_mul_cancel₀ _ (by exact_mod_cast hm.ne')
  let f : Form n 2 X := fun i => c • extDeriv (β i)
  let b : Form n 1 X := fun i => c • β i + (-k) • α i
  have hb : SmoothForm A b := by
    refine ⟨fun i z hz => ?_,?_⟩
    · exact (((hβ i z hz).const_smul c).add
        ((hα i z hz).const_smul (-k))).contDiffWithinAt
    intro i j x hi hj
    have hz := (A i).map_source hi
    have hj' : (A i).symm (A i x) ∈ (A j).source := by rwa [(A i).left_inv hi]
    have h₁ := htα i j _ hz hj'
    have h₂ := htβ i j _ hz hj'
    simp only [(A i).left_inv hi] at h₁
    simp only [H,Matrix.of_apply,(A i).left_inv hi] at h₂
    apply ContinuousAlternatingMap.ext
    intro v
    simp only [b,Pi.add_apply,Pi.smul_apply,ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.compContinuousLinearMap_apply,
      smul_eq_mul]
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply] at h₁ h₂
    rw [h₁,h₂,mul_add c _ ((m:ℂ)*_),← mul_assoc c (m:ℂ),hcm]
    ring
  refine ⟨N,P,f,hp,glue_derivative ha hh hβ htβ c,?_,fun x => ⟨?_,hpos x⟩⟩
  · refine ⟨b,hb,fun x v => ?_⟩
    have hz := (A x).map_source (ha.1 x)
    have h₁ : ContDiffAt ℝ ∞ (c • β x) (A x x) := (hβ x _ hz).const_smul c
    have h₂ : ContDiffAt ℝ ∞ ((-k) • α x) (A x x) := (hα x _ hz).const_smul (-k)
    unfold b f
    rw [extDeriv_add (h₁.differentiableAt (by simp)) (h₂.differentiableAt (by simp)),
      d_scale (hβ x _ hz),d_scale (hα x _ hz)]
    simp only [Pi.smul_apply,ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,
      smul_eq_mul,k,neg_mul,sub_eq_add_neg,he]
  have h := hβ x _ ((A x).map_source (ha.1 x))
  unfold f
  rw [d_scale (d_smooth h),extDeriv_extDeriv_apply h two_le,smul_zero]

end FirstChern
end

/-!
Maximal minors give the determinant coordinates. For the immersion test,
differentiate the determinant after multiplication by each left inverse.
The resulting trace constraints imply that every infinitesimal change
missed by the minors is a change of frame.
-/
open OMA.S_mo_245543
open Set Filter Topology Module LinePositive
open scoped ContDiff Matrix ComplexConjugate
noncomputable section
namespace FirstChern
variable {n r s d m : ℕ} {X : Type} [TopologicalSpace X]

lemma expand (B : Matrix (Fin r) (Fin d) ℂ) (L : Matrix (Fin d) (Fin r) ℂ) :
    (B * L).det =
      ∑ σ : Fin r → Fin d, (∏ i, B i (σ i)) * (L.submatrix σ id).det := by
  let f := (Matrix.detRowAlternating : (Fin r → ℂ) [⋀^Fin r]→ₗ[ℂ] ℂ).toMultilinearMap
  let T := fun (i : Fin r) (j : Fin d) => B i j • L j
  have he : (B * L).det = f (fun i => ∑ j,T i j) := by
    change (B * L).det = (Matrix.of fun i => ∑ j,T i j).det
    congr 1
    ext i k
    simp only [Matrix.of_apply,Finset.sum_apply,Matrix.mul_apply,T,Pi.smul_apply,smul_eq_mul]
  rw [he,f.map_sum T]
  apply Finset.sum_congr rfl
  intro σ _
  exact f.map_smul_univ (fun i => B i (σ i)) (fun i => L (σ i))

lemma left_inverse {L : Matrix (Fin d) (Fin r) ℂ} (hL : Function.Injective L.mulVec) :
    ∃ B : Matrix (Fin r) (Fin d) ℂ, B * L = 1 := by
  refine ⟨(Lᴴ * L)⁻¹ * Lᴴ,?_⟩
  rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (BundleProjection.gram L hL)]

lemma minor_ne {L : Matrix (Fin d) (Fin r) ℂ} (hL : Function.Injective L.mulVec)
    {N : ℕ} (e : Fin N ≃ (Fin r → Fin d)) :
    (fun a => (L.submatrix (e a) id).det) ≠ 0 := by
  intro h
  obtain ⟨B,hb⟩ := left_inverse hL
  have he : (B * L).det = 0 := by
    rw [expand]
    apply Finset.sum_eq_zero
    intro σ _
    have hz := congrFun h (e.symm σ)
    simp only [e.apply_symm_apply,Pi.zero_apply] at hz
    rw [hz,mul_zero]
  rw [hb,Matrix.det_one] at he
  exact one_ne_zero he

lemma trace_criterion {L D : Matrix (Fin d) (Fin r) ℂ} (hL : Function.Injective L.mulVec)
    (a : ℂ) (h : ∀ B : Matrix (Fin r) (Fin d) ℂ, B * L = 1 → (B * D).trace = a) :
    ∃ U : Mat r, D = L * U := by
  obtain ⟨B,hB⟩ := left_inverse hL
  let C := 1 - L * B
  have hc : C * L = 0 := by
    unfold C
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,hB,Matrix.mul_one,sub_self]
  have he (E : Matrix (Fin r) (Fin d) ℂ) : (E * (C * D)).trace = 0 := by
    have he' : (B + E * C) * L = 1 := by
      rw [Matrix.add_mul,hB,Matrix.mul_assoc,hc,Matrix.mul_zero,add_zero]
    have hh := h _ he'
    rw [Matrix.add_mul,Matrix.trace_add,h B hB,Matrix.mul_assoc] at hh
    exact add_left_cancel (hh.trans (add_zero a).symm)
  have hz : C * D = 0 := by
    ext i j
    simpa only [Matrix.trace_single_mul,one_smul,Matrix.zero_apply] using
      he (Matrix.single j i 1)
  refine ⟨B * D,?_⟩
  unfold C at hz
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc] at hz
  exact sub_eq_zero.mp hz

lemma expand_linear {N : ℕ} (e : Fin N ≃ (Fin r → Fin d))
    (B : Matrix (Fin r) (Fin d) ℂ) :
    ∃ T : E N →L[ℂ] ℂ, ∀ M : Matrix (Fin d) (Fin r) ℂ,
      (B * M).det = T (fun i => (M.submatrix (e i) id).det) := by
  let T : E N →L[ℂ] ℂ := ∑ i : Fin N, (∏ j, B j (e i j)) •
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i)
  refine ⟨T,fun M => ?_⟩
  rw [expand,← Equiv.sum_comp e]
  simp only [T,sum_apply,smul_apply,ContinuousLinearMap.proj_apply,smul_eq_mul]

lemma minor_diff {L : E n → Matrix (Fin d) (Fin r) ℂ} {z : E n}
    (h : ∀ i j, DifferentiableAt ℂ (fun w => L w i j) z)
    {N : ℕ} (e : Fin N ≃ (Fin r → Fin d)) :
    DifferentiableAt ℂ (fun w i => ((L w).submatrix (e i) id).det) z := by
  apply differentiableAt_pi.mpr
  intro i
  exact det_diff (B := fun w => (L w).submatrix (e i) id) (fun _ _ => h _ _)

lemma minor_deriv {L : E n → Matrix (Fin d) (Fin r) ℂ} {z : E n}
    (h : ∀ i j, DifferentiableAt ℂ (fun w => L w i j) z)
    (hl : Function.Injective (L z).mulVec)
    {N : ℕ} (e : Fin N ≃ (Fin r → Fin d)) (u : E n) (a : ℂ)
    (hv : fderiv ℂ (fun w i => ((L w).submatrix (e i) id).det) z u =
      a • (fun i => ((L z).submatrix (e i) id).det)) :
    ∃ U : Mat r, (Matrix.of fun i j => fderiv ℂ (fun w => L w i j) z u) = L z * U := by
  apply trace_criterion hl a
  intro B hb
  have h' (i j) := (h i j).restrictScalars ℝ
  have ht := det_at_id (B := fun w => B * L w)
    (mulDiff (L := fun _ => B) (fun _ _ => differentiableAt_const _) h') hb u
  rw [dLeft B h'] at ht
  have hd (i j) : fderiv ℝ (fun w => L w i j) z u = fderiv ℂ (fun w => L w i j) z u := by
    rw [(h i j).fderiv_restrictScalars ℝ]
    rfl
  simp only [hd] at ht
  rw [← ht]
  obtain ⟨T,hT⟩ := expand_linear e B
  let F := fun w i => ((L w).submatrix (e i) id).det
  have he : (fun w => (B * L w).det) = T ∘ F := funext fun w => hT _
  have hf : DifferentiableAt ℂ F z := minor_diff h e
  have he' : T (F z) = 1 := (hT (L z)).symm.trans (by rw [hb,Matrix.det_one])
  rw [he,(T.differentiableAt.comp z hf).fderiv_restrictScalars ℝ,
    fderiv_comp z T.differentiableAt hf,T.fderiv]
  change T (fderiv ℂ F z u) = _
  rw [show fderiv ℂ F z u = a • F z from hv,map_smul,he',smul_eq_mul,mul_one]

lemma from_matrix [CompactSpace X] [T2Space X] {A : Atlas n X} {G : Frames r X}
    (ha : ComplexAtlas A) (hg : BundleData A G)
    (L : X → E n → Matrix (Fin d) (Fin s) ℂ) (hm : 0 < m)
    (hl : ∀ i z, z ∈ (A i).target → (∀ a b, DifferentiableAt ℂ (fun w => L i w a b) z) ∧
      Function.Injective (L i z).mulVec)
    (ht : ∀ i j x, x ∈ (A i).source → x ∈ (A j).source →
      ∃ U : Mat s, L j (A j x) = L i (A i x) * U ∧ U.det = (G i j x).det ^ m)
    (hi : ∀ x (u : E n) (U : Mat s),
      (Matrix.of fun i j => fderiv ℂ (fun w => L x w i j) (A x x) u) = L x (A x x) * U → u = 0) :
    PositiveRepresentative A G 1 := by
  classical
  let e := (Fintype.equivFin (Fin s → Fin d)).symm
  let S := fun i z a => ((L i z).submatrix (e a) id).det
  apply positive_of_det ha hg (S := S) hm
  · exact fun i z hz => ⟨minor_diff (hl i z hz).1 e,minor_ne (hl i z hz).2 e⟩
  · intro i j x h₁ h₂
    obtain ⟨U,hU,hd⟩ := ht i j x h₁ h₂
    funext a
    have h : (L i (A i x) * U).submatrix (e a) id = (L i (A i x)).submatrix (e a) id * U := rfl
    simp only [S,hU,h,Matrix.det_mul,hd,Pi.smul_apply,smul_eq_mul,mul_comm]
  intro x u a hu
  obtain ⟨h,hL⟩ := hl x _ ((A x).map_source (ha.1 x))
  obtain ⟨U,hU⟩ := minor_deriv h hL e u a hu
  exact hi x u U hU

lemma linear_fiber {F : E n × E r → E d} {z : E n}
    (hf : DifferentiableAt ℂ F (z,0)) (ht : ∀ u t, F (z,(t:ℂ) • u) = t • F (z,u))
    (u : E r) : fderiv ℂ F (z,0) (0,u) = F (z,u) := by
  let l := fun t : ℂ => (z,t • u)
  have he : l 0 = (z,0) := by simp [l]
  have h : HasDerivAt l (0,u) 0 := by
    simpa only [one_smul] using
      (hasDerivAt_const (0:ℂ) z).prodMk ((hasDerivAt_id' (0:ℂ)).smul_const u)
  have hg : HasFDerivAt F (fderiv ℂ F (z,0)) (l 0) := he.symm ▸ hf.hasFDerivAt
  have hh := hg.comp_hasDerivAt 0 h
  rw [show F ∘ l = fun t : ℂ => t • F (z,u) from funext (ht u)] at hh
  exact hh.unique (by simpa only [one_smul] using (hasDerivAt_id' (0:ℂ)).smul_const (F (z,u)))

lemma linear_data {A : Atlas n X} (F : X → E n × E r → E d)
    (hf : ∀ i z, z ∈ (A i).target → ∀ u, DifferentiableAt ℂ (F i) (z,u) ∧
      ∀ t : ℂ, F i (z,t • u) = t • F i (z,u)) :
    ∃ L : X → E n → Matrix (Fin d) (Fin r) ℂ, ∀ i z, z ∈ (A i).target →
      (∀ a b, DifferentiableAt ℂ (fun w => L i w a b) z) ∧
      (∀ v, (L i z).mulVec v = F i (z,v)) ∧
      (∀ v w, fderiv ℂ (F i) (z,v) (0,w) = (L i z).mulVec w) ∧
      ∀ u, (Matrix.of fun a b => fderiv ℂ (fun w => L i w a b) z u) =
        (Matrix.of fun a b => fderiv ℂ (F i) (z,Pi.single b 1) (u,0) a) := by
  let L := fun i z => Matrix.of fun (a : Fin d) (b : Fin r) => F i (z,Pi.single b 1) a
  refine ⟨L,fun i z hz => ?_⟩
  let Q : E r →L[ℂ] E d := (fderiv ℂ (F i) (z,0)).comp (ContinuousLinearMap.inr ℂ (E n) (E r))
  have he (v : E r) : Q v = F i (z,v) :=
    linear_fiber (hf i z hz 0).1 (fun u => (hf i z hz u).2) v
  have he' : L i z = LinearMap.toMatrix' Q.toLinearMap := by
    ext a b
    rw [LinearMap.toMatrix'_apply]
    exact congrFun (he (Pi.single b 1)).symm a
  have hd (v : E r) : HasFDerivAt (fun w => F i (w,v))
      ((fderiv ℂ (F i) (z,v)).comp (ContinuousLinearMap.inl ℂ (E n) (E r))) z :=
    (hf i z hz v).1.hasFDerivAt.comp z (hasFDerivAt_prodMk_left z v)
  refine ⟨fun a b => differentiableAt_pi.mp (hd (Pi.single b 1)).differentiableAt a,?_,?_,?_⟩
  · intro v
    rw [he',LinearMap.toMatrix'_mulVec]
    exact he v
  · intro v w
    have h : HasFDerivAt (fun y => F i (z,y))
        ((fderiv ℂ (F i) (z,v)).comp (ContinuousLinearMap.inr ℂ (E n) (E r))) v :=
      (hf i z hz v).1.hasFDerivAt.comp v (hasFDerivAt_prodMk_right z v)
    have H := h.unique (show HasFDerivAt (fun y => F i (z,y)) Q v by
      rw [← funext he];exact Q.hasFDerivAt)
    rw [he',LinearMap.toMatrix'_mulVec]
    exact DFunLike.congr_fun H w
  intro u
  ext a b
  simp only [L,Matrix.of_apply]
  rw [fderiv_apply (hd (Pi.single b 1)).differentiableAt,(hd (Pi.single b 1)).fderiv]
  rfl

theorem degree_one [T2Space X] [CompactSpace X] {A : Atlas n X} {G : Frames r X}
    (ha : ComplexAtlas A) (hg : BundleData A G) (hr : 1 ≤ r)
    (F : X → E n × E r → E d)
    (hf : ∀ i z, z ∈ (A i).target → ∀ u, DifferentiableAt ℂ (F i) (z,u) ∧
      ∀ t : ℂ, F i (z,t • u) = t • F i (z,u))
    (ht : ∀ i j x, x ∈ (A i).source → x ∈ (A j).source → ∀ u,
      F j (A j x,u) = F i (A i x,Matrix.vecMul u (G i j x)))
    (hi : ∀ (x : X) (u : E r), u ≠ 0 → F x (A x x,u) ≠ 0 ∧
      ∀ (v : E n × E r) (a : ℂ), fderiv ℂ (F x) (A x x,u) v = a • F x (A x x,u) →
        v.1 = 0 ∧ ∃ b : ℂ, v.2 = b • u) :
    PositiveRepresentative A G 1 := by
  obtain ⟨L,hL⟩ := linear_data (A := A) F hf
  have he (i j x : X) (h₁ : x ∈ (A i).source) (h₂ : x ∈ (A j).source) :
      L j (A j x) = L i (A i x) * (G i j x)ᵀ := by
    apply Matrix.ext_of_mulVec_single
    intro a
    rw [← Matrix.mulVec_mulVec,(hL j _ ((A j).map_source h₂)).2.1,
      (hL i _ ((A i).map_source h₁)).2.1,Matrix.mulVec_transpose,ht i j x h₁ h₂]
  have hinj (x : X) : Function.Injective (L x (A x x)).mulVec := by
    intro v w h
    by_contra hn
    apply (hi x (v-w) (sub_ne_zero.mpr hn)).1
    rw [← (hL x _ ((A x).map_source (ha.1 x))).2.1,Matrix.mulVec_sub,h,sub_self]
  apply from_matrix ha hg L (show 0 < 1 by decide)
  · intro i z hz
    refine ⟨(hL i _ hz).1,?_⟩
    let x := (A i).symm z
    have hx := (A i).map_target hz
    have h' : L i z = L x (A x x) * (G x i x)ᵀ := by
      simpa only [x,(A i).right_inv hz] using he x i x (ha.1 x) hx
    rw [h']
    intro v w h
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec] at h
    have hh := congrArg (G i x x)ᵀ.mulVec (hinj x h)
    rwa [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,← Matrix.transpose_mul,
      hg.2.1 i x i x hx (ha.1 x) hx,hg.1 i x hx,Matrix.transpose_one,Matrix.one_mulVec,
      Matrix.one_mulVec] at hh
  · intro i j x hi hj
    exact ⟨_,he i j x hi hj,by rw [Matrix.det_transpose,pow_one]⟩
  intro x u U hu
  let a : Fin r := ⟨0,hr⟩
  let e : E r := Pi.single a 1
  have hn : e ≠ 0 := fun h => one_ne_zero (by simpa [e] using congrFun h a : (1:ℂ) = 0)
  obtain ⟨_,_,hd,hx⟩ := hL x _ ((A x).map_source (ha.1 x))
  rw [hx u] at hu
  have he' : fderiv ℂ (F x) (A x x,e) (u,0) = (L x (A x x)).mulVec (U.col a) := by
    rw [← Matrix.mulVec_single_one,Matrix.mulVec_mulVec,← hu,Matrix.mulVec_single_one]
    rfl
  have hv := (hi x e hn).2 ((u,0) - (0,U.col a)) 0 (by
    rw [map_sub,he',hd,sub_self,zero_smul])
  simpa only [Prod.fst_sub,sub_zero] using hv.1

end FirstChern
end

/- Holomorphic homogeneous functions are polynomials. On a fiber with injective differential, a local Jacobian minor clears the denominators. -/
open OMA.S_mo_245543
open Set Filter Topology Module MvPolynomial
open scoped ContDiff Matrix
noncomputable section
namespace Veronese
variable {n r s d m k : ℕ} {X : Type} [TopologicalSpace X]

lemma line2 {f : E r → ℂ} {z : E r} (hf : ContDiffAt ℝ ∞ f z) (u v : E r) :
    fderiv ℝ (fun w => fderiv ℝ f w v) z u = fderiv ℝ (fderiv ℝ f) z u v := by
  have h : ContDiffAt ℝ ∞ (fderiv ℝ f) z := hf.fderiv_right (by simp)
  rw [fderiv_clm_apply (h.differentiableAt (by simp)) (differentiableAt_const v)]
  simp

lemma partial_holo {f : E r → ℂ} (hf : Differentiable ℂ f) (v : E r) :
    Differentiable ℂ (fun z => fderiv ℂ f z v) := by
  have hr (z : E r) (u : E r) : fderiv ℝ f z u = fderiv ℂ f z u := by
    rw [(hf z).fderiv_restrictScalars ℝ];rfl
  simp_rw [← hr]
  intro z
  have hs : ContDiffAt ℝ ∞ f z := HolomorphicSmooth.scalar (Eventually.of_forall hf)
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) z := hs.fderiv_right (by simp)
  have he (t : E r) : DifferentiableAt ℝ (fun w => fderiv ℝ f w t) z :=
    (hd.clm_apply contDiffAt_const).differentiableAt (by simp)
  let L := fderiv ℝ (fun w => fderiv ℝ f w v) z
  have h (a : ℂ) (u : E r) : L (a • u) = a • L u := by
    have eq : (fun w => fderiv ℝ f w (a • u)) = fun w => a • fderiv ℝ f w u := by
      funext w
      rw [hr,hr,map_smul]
    unfold L
    rw [line2 hs,line2 hs,(hs.isSymmSndFDerivAt LinePositive.two_le).eq (a • u),
      (hs.isSymmSndFDerivAt LinePositive.two_le).eq u,← line2 hs,← line2 hs,eq,
      fderiv_fun_const_smul (he u),smul_apply]
  let M : E r →ₗ[ℂ] ℂ := { toFun := L, map_add' := map_add L, map_smul' := h }
  exact (differentiableAt_iff_restrictScalars ℝ (he v)).mpr ⟨M.toContinuousLinearMap,rfl⟩

lemma homogeneous_derivative {f : E r → ℂ} (hf : Differentiable ℂ f)
    (ht : ∀ u (t : ℂ), f (t • u) = t^(m+1) * f u) (v u : E r) (t : ℂ) :
    fderiv ℂ f (t • u) v = t^m * fderiv ℂ f u v := by
  have he : (fun a : ℂ => fderiv ℂ f (a • u) v) =
      fun a : ℂ => a^m * fderiv ℂ f u v := by
    apply Continuous.ext_on (dense_compl_singleton (0:ℂ))
    · exact (partial_holo hf v).continuous.comp (continuous_id.smul continuous_const)
    · fun_prop
    intro a ha
    have hn : a ≠ 0 := ha
    let L := a • ContinuousLinearMap.id ℂ (E r)
    have h : f ∘ L = fun x => a^(m+1) • f x := funext (fun x => ht x a)
    have h' := congrArg (fun g => fderiv ℂ g u v) h
    rw [fderiv_comp u (hf _) L.differentiableAt,L.fderiv,
      fderiv_fun_const_smul (hf u),smul_apply,smul_apply,smul_eq_mul] at h'
    change fderiv ℂ f (a • u) (a • v) = _ at h'
    rw [map_smul,smul_eq_mul,pow_succ',mul_assoc] at h'
    exact mul_left_cancel₀ hn h'
  exact congrFun he t

lemma euler_function {f : E r → ℂ} (hf : Differentiable ℂ f)
    (ht : ∀ u (t : ℂ), f (t • u) = t^m * f u) (u : E r) :
    fderiv ℂ f u u = (m:ℂ) * f u := by
  have hl : HasDerivAt (fun t : ℂ => t • u) u 1 := by
    simpa using (hasDerivAt_id' (1:ℂ)).smul_const u
  have h := (hf _).hasFDerivAt.comp_hasDerivAt (1:ℂ) hl
  rw [show f ∘ (fun t : ℂ => t • u) = (fun t => t^m * f u) from funext (ht u),one_smul] at h
  exact h.unique (by simpa using ((hasDerivAt_id' (1:ℂ)).pow m).mul_const (f u))

theorem polynomial {f : E r → ℂ} (hf : Differentiable ℂ f)
    (ht : ∀ u (t : ℂ), f (t • u) = t^m * f u) :
    ∃ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous m ∧ ∀ u, eval u P = f u := by
  induction m generalizing f with
  | zero =>
    refine ⟨C (f 0),isHomogeneous_C _ _,fun u => ?_⟩
    simpa using ht u 0
  | succ m ih =>
    let e := Pi.basisFun ℂ (Fin r)
    choose P hp he using fun i => ih (partial_holo hf (e i)) (homogeneous_derivative hf ht (e i))
    let B := ∑ i, P i * MvPolynomial.X i
    refine ⟨C (((m+1:ℕ):ℂ)⁻¹) * B,?_,fun u => ?_⟩
    · exact (IsHomogeneous.sum _ _ _ (fun i _ => (hp i).mul (isHomogeneous_X ℂ i))).C_mul _
    have hb : eval u B = fderiv ℂ f u u := by
      have hu : ∑ i, u i • e i = u := by
        simpa [e] using e.sum_repr u
      conv_rhs => arg 2;rw [← hu]
      simp only [B,map_sum,map_mul,he,eval_X,map_smul,smul_eq_mul,mul_comm]
    rw [map_mul,eval_C,hb,euler_function hf ht,inv_mul_cancel_left₀ (by norm_cast)]

lemma eval_diff (p : MvPolynomial (Fin r) ℂ) :
    Differentiable ℂ (fun x : E r => eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add];exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,eval_X]
    exact hp.mul (differentiable_apply i)

lemma subtract_value (p : MvPolynomial (Fin r) ℂ) (x : E r) :
    ∃ q : Fin r → MvPolynomial (Fin r) ℂ,
      ∑ i, q i * (MvPolynomial.X i - C (x i)) = p - C (eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0,by simp⟩
  | add p q hp hq =>
    obtain ⟨s,hs⟩ := hp
    obtain ⟨t,ht⟩ := hq
    exact ⟨fun i => s i + t i, by simp only [add_mul,Finset.sum_add_distrib,hs,ht,map_add];ring⟩
  | mul_X p j hp =>
    obtain ⟨s,hs⟩ := hp
    refine ⟨fun i => s i * MvPolynomial.X j + if i = j then C (eval x p) else 0,?_⟩
    simp only [add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',
      Finset.mem_univ,if_true,map_mul,eval_X]
    simp_rw [mul_right_comm (s _) (MvPolynomial.X j)]
    rw [← Finset.sum_mul,hs]
    ring

lemma subtract_deriv {p : MvPolynomial (Fin r) ℂ} {x : E r}
    {q : Fin r → MvPolynomial (Fin r) ℂ}
    (h : ∑ i, q i * (MvPolynomial.X i - C (x i)) = p - C (eval x p)) (v : E r) :
    fderiv ℂ (fun y : E r => eval y p) x v = ∑ i, eval x (q i) * v i := by
  have he : (fun y : E r => eval y p) =
      fun y => (∑ i, eval y (q i) * (y i - x i)) + eval x p := by
    funext y
    symm
    apply eq_sub_iff_add_eq.mp
    simpa using congrArg (eval y) h
  have h' (i : Fin r) : DifferentiableAt ℂ (fun y : E r => y i - x i) x :=
    (differentiableAt_apply _ _).sub_const _
  rw [he,fderiv_add_const,fderiv_fun_sum (A := fun i (y : E r) => eval y (q i) * (y i - x i)) (fun i _ => (eval_diff (q i) x).mul (h' i)),
    sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_fun_mul (eval_diff (q i) x) (h' i),sub_self,add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,zero_mul,add_zero,
    fderiv_sub_const]
  have hh : fderiv ℂ (fun y : E r => y i) x v = v i := by
    exact congrArg (fun l : E r →L[ℂ] ℂ => l v) (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r => ℂ) i).fderiv
  rw [hh]

lemma jacobian_witness (P : Fin d → MvPolynomial (Fin r) ℂ) (x : E r)
    (hinj : Function.Injective (fderiv ℂ (fun z : E r => fun i => eval z (P i)) x)) :
    ∃ D : MvPolynomial (Fin r) ℂ, eval x D = 1 ∧
      ∀ g : MvPolynomial (Fin r) ℂ, eval x g = 0 →
      D * g ∈ Ideal.span (range fun i => P i - C (eval x (P i))) := by
  choose H hH using fun i => subtract_value (P i) x
  let L := Matrix.of H
  have hl : Function.Injective (L.map (eval x)).mulVec := by
    suffices (L.map (eval x)).mulVec = ⇑(fderiv ℂ (fun z : E r => fun i => eval z (P i)) x) by
      rw [this]; exact hinj
    funext v i
    rw [fderiv_pi (fun i => eval_diff (P i) x)]
    exact (subtract_deriv (hH i) v).symm
  obtain ⟨B,hB⟩ := FirstChern.left_inverse hl
  let B' : Matrix (Fin r) (Fin d) (MvPolynomial (Fin r) ℂ) := B.map C
  let T : Matrix (Fin r) (Fin r) (MvPolynomial (Fin r) ℂ) := B' * L
  refine ⟨T.det,?_,?_⟩
  · unfold T;rw [(eval x).map_det,RingHom.mapMatrix_apply, Matrix.map_mul]
    have h : B'.map (eval x) = B := by ext;simp [B']
    rw [h,hB,Matrix.det_one]
  intro g hg
  let v := fun i => MvPolynomial.X i - C (x i)
  let w := fun i => P i - C (eval x (P i))
  have hw : L.mulVec v = w := funext hH
  let I := Ideal.span (range w)
  have hi (i : Fin r) : T.det * v i ∈ I := by
    have he : (T.adjugate * B').mulVec w = T.det • v := by
      rw [← hw,Matrix.mulVec_mulVec,Matrix.mul_assoc,show B' * L = T from rfl,
        Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec]
    change (T.det • v) i ∈ I
    rw [← he]
    simp only [Matrix.mulVec,dotProduct]
    exact Ideal.sum_mem _ (fun j _ => Ideal.mul_mem_left I _ (Ideal.subset_span (mem_range_self j)))
  obtain ⟨q,hq⟩ := subtract_value g x
  rw [hg,map_zero,sub_zero] at hq
  rw [← hq,Finset.mul_sum]
  refine Ideal.sum_mem _ (fun i _ => ?_)
  rw [mul_left_comm]
  exact I.mul_mem_left _ (hi i)

lemma fiber_ideal (P : Fin d → MvPolynomial (Fin r) ℂ) (y : E d)
    (hinj : ∀ x : E r, (∀ i, eval x (P i) = y i) →
      Function.Injective (fderiv ℂ (fun z : E r => fun i => eval z (P i)) x))
    (g : MvPolynomial (Fin r) ℂ)
    (hg : ∀ x : E r, (∀ i, eval x (P i) = y i) → eval x g = 0) :
    g ∈ Ideal.span (range fun i => P i - C (y i)) := by
  let w := fun i => P i - C (y i)
  let I := Ideal.span (range w)
  let J : Ideal (MvPolynomial (Fin r) ℂ) := Submodule.comap (LinearMap.mul _ _ g) I
  have h : (1 : MvPolynomial (Fin r) ℂ) ∈ J.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ),mem_vanishingIdeal_iff]
    intro x hx
    have h' (a) (ha : g * a ∈ I) : eval x a = 0 := by
      simpa only [aeval_eq_eval] using mem_zeroLocus_iff.mp hx a ha
    have hp (i : Fin d) : eval x (P i) = y i := by
      have hh := h' (w i) (I.mul_mem_left g (Ideal.subset_span (mem_range_self i)))
      simpa [w,sub_eq_zero] using hh
    obtain ⟨D,hD,hd⟩ := jacobian_witness P x (hinj x hp)
    have hd' := hd g (hg x hp)
    simp only [hp] at hd'
    exact (one_ne_zero (hD.symm.trans (h' D (by rw [mul_comm];exact hd')))).elim
  obtain ⟨k,hk⟩ := Ideal.mem_radical_iff.mp h
  rw [one_pow] at hk
  change g * 1 ∈ I at hk
  rwa [mul_one] at hk

end Veronese
end

/- Eventual surjectivity via degree projection and Nakayama on the Veronese submodule. -/
open OMA.S_mo_245543
open Set Filter Topology Module MvPolynomial
open scoped ContDiff Matrix
noncomputable section
namespace Veronese
variable {n r s d m k : ℕ} {X : Type} [TopologicalSpace X]

lemma select_degrees (m : ℕ) :
    ∃ sieve : MvPolynomial (Fin r) ℂ →ₗ[ℂ] MvPolynomial (Fin r) ℂ,
      ∀ k (p : MvPolynomial (Fin r) ℂ), p.IsHomogeneous k →
        sieve p = if m ∣ k then p else 0 := by
  classical
  let sieve : MvPolynomial (Fin r) ℂ →ₗ[ℂ] MvPolynomial (Fin r) ℂ :=
    (AddMonoidAlgebra.coeffLinearEquiv _).symm.toLinearMap ∘ₗ Submodule.subtype _ ∘ₗ
      Finsupp.restrictDom _ _ {d : Fin r →₀ ℕ | m ∣ d.degree} ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv _).toLinearMap
  refine ⟨sieve,?_⟩
  intro k p hp
  ext1 d
  have h : coeff d (sieve p) = if m ∣ d.degree then coeff d p else 0 := by
    simp [sieve,MvPolynomial,coeff,Finsupp.filter_apply]
  rw [h]
  by_cases hd : coeff d p = 0
  · split_ifs <;> simp [hd]
  have he : d.degree = k := by rw [Finsupp.degree_eq_weight_one]; exact hp hd
  rw [he]
  split <;> simp

lemma project_mul {sieve : MvPolynomial (Fin r) ℂ →ₗ[ℂ] MvPolynomial (Fin r) ℂ}
    (hsieve : ∀ k (p : MvPolynomial (Fin r) ℂ), p.IsHomogeneous k →
      sieve p = if m ∣ k then p else 0)
    {p : MvPolynomial (Fin r) ℂ} (hp : p.IsHomogeneous m) (q : MvPolynomial (Fin r) ℂ) :
    sieve (p * q) = p * sieve q := by
  rw [← sum_homogeneousComponent q]
  rw [Finset.mul_sum,map_sum,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hh := homogeneousComponent_isHomogeneous i q
  rw [hsieve _ _ (hp.mul hh),hsieve _ _ hh]
  simp only [Nat.dvd_add_self_left]
  split <;> simp

lemma eval_scale {p : MvPolynomial (Fin r) ℂ} (hp : p.IsHomogeneous m) (x : E r) (t : ℂ) :
    eval (t • x) p = t^m * eval x p := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ h k => rw [map_add,h,k,map_add,mul_add]
  | monomial d c hc =>
    have he : d.degree = m := by rw [Finsupp.degree_eq_weight_one];exact hc
    simp only [eval_monomial,Pi.smul_apply,smul_eq_mul,mul_pow,Finsupp.prod,
      Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,← he,Finsupp.degree_apply]
    ring

lemma high_inside (I : Ideal (MvPolynomial (Fin r) ℂ))
    (hi : ∀ x ∈ zeroLocus ℂ I, x = 0) :
    ∃ N, ∀ k ≥ N, ∀ p : MvPolynomial (Fin r) ℂ, p.IsHomogeneous k → p ∈ I := by
  let J := Ideal.span (range (MvPolynomial.X (σ := Fin r) (R := ℂ)))
  have h : J ≤ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact mem_vanishingIdeal_iff.mpr fun x hx => by simp [hi x hx]
  obtain ⟨N,hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h (IsNoetherian.noetherian J)
  refine ⟨N,fun k hk p hp => hN (Ideal.pow_le_pow_right hk ?_)⟩
  clear hk
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    change p ∈ homogeneousSubmodule (Fin r) ℂ (k+1) at hp
    rw [← homogeneousSubmodule_one_pow,pow_succ,homogeneousSubmodule_one_pow,
      homogeneousSubmodule_one_eq_span_X] at hp
    rw [pow_succ]
    refine Submodule.mul_induction_on hp (fun f hf g hg => Ideal.mul_mem_mul (ih f hf) ?_)
      (fun _ _ => Ideal.add_mem _)
    have hle : Submodule.span ℂ (range (MvPolynomial.X (σ := Fin r) (R := ℂ))) ≤
        J.restrictScalars ℂ := Submodule.span_le.mpr (fun _ h => Ideal.subset_span h)
    exact hle hg

lemma piece_mul {p : MvPolynomial (Fin r) ℂ} (hp : p.IsHomogeneous m) (k : ℕ)
    (q : MvPolynomial (Fin r) ℂ) :
    homogeneousComponent (k + m) (q * p) = homogeneousComponent k q * p := by
  rw [← sum_homogeneousComponent q,Finset.sum_mul,map_sum,map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hh := homogeneousComponent_isHomogeneous i q
  simp only [homogeneousComponent_of_mem (hh.mul hp),homogeneousComponent_of_mem hh,
    Nat.add_right_cancel_iff]
  split <;> simp

lemma degree_step {P : Fin d → MvPolynomial (Fin r) ℂ} (hp : ∀ i, (P i).IsHomogeneous m)
    {p : MvPolynomial (Fin r) ℂ} (h : p.IsHomogeneous (m * (k+1)))
    (hi : p ∈ Ideal.span (range P)) :
    ∃ q : Fin d → MvPolynomial (Fin r) ℂ,
      (∀ i, (q i).IsHomogeneous (m*k)) ∧ ∑ i, q i * P i = p := by
  obtain ⟨q,hq⟩ := Ideal.mem_span_range_iff_exists_fun.mp hi
  refine ⟨fun i => homogeneousComponent (m*k) (q i),fun i => homogeneousComponent_isHomogeneous _ _,?_⟩
  have e := congrArg (homogeneousComponent (m*(k+1))) hq
  rw [map_sum,homogeneousComponent_eq_self h,Nat.mul_succ] at e
  exact (Finset.sum_congr rfl (fun i _ => (piece_mul (hp i) (m*k) (q i)).symm)).trans e

lemma finite_span {P : Fin d → MvPolynomial (Fin r) ℂ} (hm : 0 < m)
    (hp : ∀ i, (P i).IsHomogeneous m)
    (hn : ∀ x : E r, (∀ i, eval x (P i) = 0) → x = 0)
    [Module (MvPolynomial (Fin d) ℂ) (MvPolynomial (Fin r) ℂ)]
    (hs : ∀ (a : MvPolynomial (Fin d) ℂ) (p : MvPolynomial (Fin r) ℂ),
      a • p = aeval P a * p) :
    (Submodule.span (MvPolynomial (Fin d) ℂ)
      {p : MvPolynomial (Fin r) ℂ | ∃ k : ℕ, p.IsHomogeneous (m*k)}).FG := by
  obtain ⟨N,hN⟩ := high_inside (Ideal.span (range P)) (fun x hx => hn x fun i => by
    simpa only [aeval_eq_eval] using mem_zeroLocus_iff.mp hx (P i) (Ideal.subset_span (mem_range_self i)))
  choose s hf he using fun i : Fin (N+1) =>
    Submodule.fg_def.mp (homogeneousSubmodule_fg (Fin r) ℂ (m*i.val))
  let T := ⋃ i, s i
  let W := Submodule.span (MvPolynomial (Fin d) ℂ) T
  have ht (i : Fin (N+1)) (p : MvPolynomial (Fin r) ℂ) (h : p.IsHomogeneous (m*i.val)) : p ∈ W := by
    have h' : p ∈ Submodule.span ℂ (s i) := (he i).symm ▸
      (show p ∈ homogeneousSubmodule (Fin r) ℂ _ from h)
    clear h
    induction h' using Submodule.span_induction with
    | mem p h => exact Submodule.subset_span (mem_iUnion.mpr ⟨i,h⟩)
    | zero => exact W.zero_mem
    | add _ _ _ _ a b => exact W.add_mem a b
    | smul a p _ ih =>
      have eq := W.smul_mem (C a) ih
      rw [hs,aeval_C] at eq
      rw [Algebra.smul_def]
      exact eq
  refine Submodule.fg_def.mpr ⟨T,finite_iUnion hf,le_antisymm (Submodule.span_mono ?_)
    (Submodule.span_le.mpr ?_)⟩
  · intro p h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact ⟨i.val,show p ∈ homogeneousSubmodule (Fin r) ℂ _ by
      rw [← he i]; exact Submodule.subset_span hi⟩
  rintro p ⟨k,hk⟩
  change p ∈ W
  induction k generalizing p with
  | zero => exact ht ⟨0,by omega⟩ p hk
  | succ k ih =>
    by_cases h : k+1 < N+1
    · exact ht ⟨k+1,h⟩ p hk
    have hle : N ≤ m*(k+1) := le_trans (by omega : N ≤ k+1) (Nat.le_mul_of_pos_left _ hm)
    obtain ⟨q,hq,heq⟩ := degree_step hp hk (hN _ hle p hk)
    rw [← heq]
    refine W.sum_mem fun i _ => ?_
    have he1 := W.smul_mem (MvPolynomial.X i) (ih (hq i))
    rwa [hs,aeval_X,mul_comm] at he1

lemma reduction_point {P : Fin d → MvPolynomial (Fin r) ℂ} (hp : ∀ i, (P i).IsHomogeneous m)
    (y : E d)
    (hinj : ∀ x : E r, (∀ i, eval x (P i) = y i) →
      Function.Injective (fderiv ℂ (fun z : E r => fun i => eval z (P i)) x))
    (hsep : ∀ x z : E r, (∀ i, eval x (P i) = y i) → (∀ i, eval z (P i) = y i) →
      ∃ t : ℂ, x = t • z ∧ t^m = 1)
    [Module (MvPolynomial (Fin d) ℂ) (MvPolynomial (Fin r) ℂ)]
    (hs : ∀ (a : MvPolynomial (Fin d) ℂ) (p : MvPolynomial (Fin r) ℂ),
      a • p = aeval P a * p) :
    let V := Submodule.span (MvPolynomial (Fin d) ℂ)
      {p : MvPolynomial (Fin r) ℂ | ∃ k : ℕ, p.IsHomogeneous (m*k)}
    let W := Submodule.span (MvPolynomial (Fin d) ℂ) {(1 : MvPolynomial (Fin r) ℂ)}
    V ≤ W ⊔ RingHom.ker (eval y) • V := by
  intro V W
  apply Submodule.span_le.mpr
  rintro g ⟨k,hg⟩
  obtain ⟨a,ha⟩ : ∃ a : ℂ, ∀ x : E r, (∀ i, eval x (P i) = y i) → eval x g = a := by
    by_cases h : ∃ x : E r, ∀ i, eval x (P i) = y i
    · obtain ⟨x,hx⟩ := h
      refine ⟨eval x g,fun z hz => ?_⟩
      obtain ⟨t,rfl,ht⟩ := hsep z x hz hx
      rw [eval_scale hg,pow_mul,ht,one_pow,one_mul]
    exact ⟨0,fun x hx => (h ⟨x,hx⟩).elim⟩
  obtain ⟨q,hq⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    (fiber_ideal P y hinj (g - C a) fun x hx => by rw [map_sub,eval_C,ha x hx,sub_self])
  obtain ⟨sieve,hsieve⟩ := select_degrees (r := r) m
  have he := congrArg sieve hq
  rw [map_sum,map_sub,hsieve _ _ hg,if_pos (dvd_mul_right m k),hsieve _ _ (isHomogeneous_C _ _),
    if_pos (dvd_zero m)] at he
  refine Submodule.mem_sup.mpr ⟨C a,Submodule.mem_span_singleton.mpr
    ⟨C a,by rw [hs,mul_one,aeval_C];rfl⟩,g - C a,?_,add_sub_cancel _ _⟩
  rw [← he]
  refine Submodule.sum_mem _ fun i _ => ?_
  have hv : sieve (q i) ∈ V := by
    rw [← sum_homogeneousComponent (q i),map_sum]
    refine V.sum_mem fun j _ => ?_
    have hh := homogeneousComponent_isHomogeneous j (q i)
    rw [hsieve _ _ hh]
    split
    · next h =>
      obtain ⟨b,hb⟩ := h
      exact Submodule.subset_span ⟨b,hb ▸ hh⟩
    exact V.zero_mem
  have hx : MvPolynomial.X i - C (y i) ∈ RingHom.ker (eval y) := by
    simp [RingHom.mem_ker]
  have h := Submodule.smul_mem_smul hx hv
  rw [hs,map_sub,aeval_X,aeval_C,sub_mul] at h
  rw [mul_comm,sub_mul,map_sub,project_mul hsieve (hp i),← smul_eq_C_mul,
    map_smul,Algebra.smul_def]
  exact h

lemma annihilator {P : Fin d → MvPolynomial (Fin r) ℂ} (hm : 0 < m)
    (hp : ∀ i, (P i).IsHomogeneous m)
    (hn : ∀ x : E r, (∀ i, eval x (P i) = 0) → x = 0)
    (hinj : ∀ y : E d, y ≠ 0 → ∀ x : E r, (∀ i, eval x (P i) = y i) →
      Function.Injective (fderiv ℂ (fun z : E r => fun i => eval z (P i)) x))
    (hsep : ∀ y : E d, y ≠ 0 → ∀ x z : E r,
      (∀ i, eval x (P i) = y i) → (∀ i, eval z (P i) = y i) → ∃ t : ℂ, x = t • z ∧ t^m = 1) :
    ∃ M, ∀ l ≥ M, ∀ a : MvPolynomial (Fin d) ℂ, a.IsHomogeneous l →
      ∀ k (p : MvPolynomial (Fin r) ℂ), p.IsHomogeneous (m*k) →
        ∃ b : MvPolynomial (Fin d) ℂ, aeval P b = aeval P a * p := by
  let _ : Algebra (MvPolynomial (Fin d) ℂ) (MvPolynomial (Fin r) ℂ) :=
    (aeval P).toRingHom.toAlgebra
  have hs (a : MvPolynomial (Fin d) ℂ) (p : MvPolynomial (Fin r) ℂ) :
      a • p = aeval P a * p := rfl
  let V := Submodule.span (MvPolynomial (Fin d) ℂ)
      {p : MvPolynomial (Fin r) ℂ | ∃ k : ℕ, p.IsHomogeneous (m*k)}
  let W := Submodule.span (MvPolynomial (Fin d) ℂ) {(1 : MvPolynomial (Fin r) ℂ)}
  let I := W.colon (V : Set (MvPolynomial (Fin r) ℂ))
  have h (y : E d) (hy : y ∈ zeroLocus ℂ I) : y = 0 := by
    by_contra hne
    obtain ⟨a,ha,h⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
      (finite_span hm hp hn hs) le_rfl (reduction_point hp y (hinj y hne) (hsep y hne) hs)
    have ha' : a ∈ I := Submodule.mem_colon.mpr fun g hg =>
      h (Submodule.smul_mem_pointwise_smul g a V hg)
    have he : eval y a = 0 := by simpa only [aeval_eq_eval] using mem_zeroLocus_iff.mp hy a ha'
    simp [RingHom.mem_ker,he] at ha
  obtain ⟨M,hM⟩ := high_inside I h
  refine ⟨M,fun l hl a ha k p hp' => ?_⟩
  obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp (Submodule.mem_colon.mp
    (hM l hl a ha) p (Submodule.subset_span ⟨k,hp'⟩))
  rw [hs,hs,mul_one] at hb
  exact ⟨b,hb⟩

lemma lift_homogeneous {P : Fin d → MvPolynomial (Fin r) ℂ} (hm : 0 < m)
    (hp : ∀ i, (P i).IsHomogeneous m) (b : MvPolynomial (Fin d) ℂ) (k : ℕ) :
    aeval P (homogeneousComponent k b) = homogeneousComponent (m*k) (aeval P b) := by
  rw [← sum_homogeneousComponent b,map_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hh := homogeneousComponent_isHomogeneous i b
  simp only [homogeneousComponent_of_mem (hh.aeval P hp),homogeneousComponent_of_mem hh,
    mul_right_inj' hm.ne']
  split <;> simp

theorem eventual_surjectivity {P : Fin d → MvPolynomial (Fin r) ℂ} (hm : 0 < m)
    (hp : ∀ i, (P i).IsHomogeneous m)
    (hn : ∀ x : E r, (∀ i, eval x (P i) = 0) → x = 0)
    (hinj : ∀ y : E d, y ≠ 0 → ∀ x : E r, (∀ i, eval x (P i) = y i) →
      Function.Injective (fderiv ℂ (fun z : E r => fun i => eval z (P i)) x))
    (hsep : ∀ y : E d, y ≠ 0 → ∀ x z : E r,
      (∀ i, eval x (P i) = y i) → (∀ i, eval z (P i) = y i) → ∃ t : ℂ, x = t • z ∧ t^m = 1) :
    ∃ N, ∀ k ≥ N, ∀ p : MvPolynomial (Fin r) ℂ, p.IsHomogeneous (m*k) →
      ∃ b : MvPolynomial (Fin d) ℂ, b.IsHomogeneous k ∧ aeval P b = p := by
  obtain ⟨N,hN⟩ := high_inside (Ideal.span (range P)) (fun x hx => hn x fun i => by
    simpa only [aeval_eq_eval] using mem_zeroLocus_iff.mp hx (P i) (Ideal.subset_span (mem_range_self i)))
  obtain ⟨M,hM⟩ := annihilator hm hp hn hinj hsep
  have h (k l : ℕ) (hk : N+M ≤ k+l) (p : MvPolynomial (Fin r) ℂ)
      (h : p.IsHomogeneous (m*k)) (a : MvPolynomial (Fin d) ℂ) (ha : a.IsHomogeneous l) :
      ∃ b : MvPolynomial (Fin d) ℂ, aeval P b = aeval P a * p := by
    induction k generalizing l p a with
    | zero => exact hM l (by omega) a ha 0 p h
    | succ k ih =>
      by_cases hle : M ≤ l
      · exact hM l hle a ha (k+1) p h
      have hle' : N ≤ m*(k+1) := le_trans (by omega : N ≤ k+1) (Nat.le_mul_of_pos_left _ hm)
      obtain ⟨q,hq,heq⟩ := degree_step hp h (hN _ hle' p h)
      choose b hb using fun i => ih (l+1) (by omega) (q i) (hq i) (a * MvPolynomial.X i)
        (ha.mul (isHomogeneous_X ℂ i))
      refine ⟨∑ i,b i,?_⟩
      rw [map_sum,← heq,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hb,map_mul,aeval_X];ring
  refine ⟨N+M,fun k hk p hp' => ?_⟩
  obtain ⟨b,hb⟩ := h k 0 hk p hp' 1 (isHomogeneous_one _ _)
  rw [map_one,one_mul] at hb
  exact ⟨_,homogeneousComponent_isHomogeneous k b,by
    rw [lift_homogeneous hm hp,hb,homogeneousComponent_eq_self hp']⟩

lemma eval_comp (P : Fin d → MvPolynomial (Fin r) ℂ) (p : MvPolynomial (Fin d) ℂ)
    (x : E r) : eval x (aeval P p) = eval (fun i => eval x (P i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C,eval_C];change eval x (C a) = a;rw [eval_C]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | mul_X p i hp => rw [map_mul,map_mul,hp,aeval_X,map_mul,eval_X]

lemma pullback {F : E r → E d} (hf : Differentiable ℂ F)
    (ht : ∀ u (t : ℂ), F (t • u) = t^m • F u) {p : MvPolynomial (Fin d) ℂ}
    (hp : p.IsHomogeneous k) :
    ∃ q : MvPolynomial (Fin r) ℂ, q.IsHomogeneous (m*k) ∧ ∀ u, eval u q = eval (F u) p := by
  apply polynomial ((eval_diff p).comp hf)
  intro u t
  simp only [Function.comp_apply,ht,eval_scale hp,pow_mul]

lemma injective_diff {F : E r → E d} (hm : 0 < m) (hf : Differentiable ℂ F)
    (ht : ∀ u (t : ℂ), F (t • u) = t^m • F u) (x : E r)
    (hn : F x ≠ 0)
    (h : ∀ v, fderiv ℂ F x v = 0 → ∃ b : ℂ, v = b • x) :
    Function.Injective (fderiv ℂ F x) := by
  have he : fderiv ℂ F x x = (m:ℂ) • F x := by
    ext i
    have h' := euler_function (m := m) (f := fun x => F x i)
      (fun y => differentiableAt_pi.mp (hf y) i) (fun u t => by rw [ht];rfl) x
    rw [fderiv_apply (hf x) i] at h'
    exact h'
  intro v w hv
  have hzero : fderiv ℂ F x (v-w) = 0 := by rw [map_sub,hv,sub_self]
  obtain ⟨b,hb⟩ := h _ hzero
  rw [hb,map_smul,he,smul_smul] at hzero
  have h' := (mul_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right hn)).resolve_right
    (show (m:ℂ) ≠ 0 from by exact_mod_cast hm.ne')
  exact sub_eq_zero.mp (by rw [hb,h',zero_smul])

set_option maxHeartbeats 320000 in
theorem fiber_surjectivity (hm : 0 < m) {F : E n × E r → E d} {z : E n}
    (hf : ∀ u, DifferentiableAt ℂ F (z,u) ∧ ∀ t : ℂ, F (z,t • u) = t^m • F (z,u))
    (hi : ∀ u, u ≠ 0 → F (z,u) ≠ 0 ∧ ∀ v (a : ℂ), fderiv ℂ F (z,u) v = a • F (z,u) →
      v.1 = 0 ∧ ∃ b : ℂ, v.2 = b • u)
    (hsep : ∀ x y, x ≠ 0 → y ≠ 0 → F (z,x) = F (z,y) → ∃ b : ℂ, x = b • y) :
    ∃ N, ∀ k ≥ N, ∀ p : MvPolynomial (Fin r) ℂ, p.IsHomogeneous (m*k) →
      ∃ q : MvPolynomial (Fin d) ℂ, q.IsHomogeneous k ∧ ∀ u, eval (F (z,u)) q = eval u p := by
  let f := fun u => F (z,u)
  have ht (u) (t : ℂ) : f (t • u) = t^m • f u := (hf u).2 t
  have hd (u) : HasFDerivAt f
      ((fderiv ℂ F (z,u)).comp (ContinuousLinearMap.inr ℂ (E n) (E r))) u :=
    (hf u).1.hasFDerivAt.comp u (hasFDerivAt_prodMk_right z u)
  have hh : Differentiable ℂ f := fun u => (hd u).differentiableAt
  have hz : f 0 = 0 := by simpa [zero_pow hm.ne'] using ht 0 0
  choose P hp he using fun i : Fin d => polynomial (m := m) (f := fun u => f u i)
    (fun u => differentiableAt_pi.mp (hh u) i) (fun u t => by rw [ht];rfl)
  have eq : (fun x : E r => fun i => eval x (P i)) = f := by funext x i;exact he i x
  have hn (x : E r) (h : ∀ i, eval x (P i) = 0) : x = 0 := by
    by_contra hx
    apply (hi x hx).1
    change f x = 0
    funext i
    exact (he i x).symm.trans (h i)
  have hne (y : E d) (hy : y ≠ 0) (x : E r) (h : ∀ i, eval x (P i) = y i) : x ≠ 0 ∧ f x = y := by
    have hf' : f x = y := by funext i;exact (he i x).symm.trans (h i)
    exact ⟨fun hx => hy (hf'.symm.trans ((congrArg f hx).trans hz)),hf'⟩
  have hi' (y : E d) (hy : y ≠ 0) (x : E r) (h : ∀ i, eval x (P i) = y i) :
      Function.Injective (fderiv ℂ (fun z : E r => fun i => eval z (P i)) x) := by
    obtain ⟨hx,he'⟩ := hne y hy x h
    rw [eq]
    apply injective_diff hm hh ht x (hi x hx).1
    intro v hv
    rw [(hd x).fderiv] at hv
    exact ((hi x hx).2 (0,v) 0 (by rw [zero_smul];exact hv)).2
  have hs (y : E d) (hy : y ≠ 0) (x w : E r) (hx : ∀ i, eval x (P i) = y i)
      (hw : ∀ i, eval w (P i) = y i) : ∃ t : ℂ, x = t • w ∧ t^m = 1 := by
    obtain ⟨hx',h₁⟩ := hne y hy x hx
    obtain ⟨hw',h₂⟩ := hne y hy w hw
    obtain ⟨t,rfl⟩ := hsep x w hx' hw' (h₁.trans h₂.symm)
    rw [ht,h₂] at h₁
    exact ⟨t,rfl,smul_left_injective ℂ hy (h₁.trans (one_smul ℂ y).symm)⟩
  obtain ⟨N,hN⟩ := eventual_surjectivity hm hp hn hi' hs
  refine ⟨N,fun k hk p hp' => ?_⟩
  obtain ⟨q,hq,rfl⟩ := hN k hk p hp'
  exact ⟨q,hq,fun u => by rw [eval_comp,show (fun i => eval u (P i)) = F (z,u) from congrFun eq u]⟩

end Veronese
end

/- Full rank persists locally, and multiples of a good degree are good. -/
open OMA.S_mo_245543
open Set Filter Topology Module MvPolynomial
open scoped ContDiff Matrix
noncomputable section
namespace Veronese
variable {n r s d m k : ℕ} {X : Type} [TopologicalSpace X]

lemma finite_testing {H Y : Type} [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
    (L : Y → Dual ℂ H) (h : ∀ x, (∀ y, L y x = 0) → x = 0) :
    ∃ (s : ℕ) (u : Fin s → Y), Function.Bijective (fun x : H => fun i => L (u i) x) := by
  classical
  obtain ⟨b,hb,he,hl⟩ := exists_linearIndependent ℂ (range L)
  let _ : Finite b := hl.finite
  let _ := Fintype.ofFinite b
  let e := Fintype.equivFin b
  choose v hv using fun i : b => hb i.property
  let u := fun j => v (e.symm j)
  let T := LinearMap.pi fun j => L (u j)
  have ht : Function.Injective T := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun x hx => h x fun y => ?_)
    have hy : L y ∈ Submodule.span ℂ b := he.symm ▸ Submodule.subset_span (mem_range_self y)
    have hs : Submodule.span ℂ b ≤ LinearMap.ker (Dual.eval ℂ H x) := by
      refine Submodule.span_le.mpr fun z hz => ?_
      let i : b := ⟨z,hz⟩
      have hz' : L (u (e i)) = z := by simpa [u] using hv i
      exact LinearMap.mem_ker.mpr (show z x = 0 by rw [← hz'];exact congrFun hx (e i))
    exact LinearMap.mem_ker.mp (hs hy)
  have hdim : finrank ℂ H = finrank ℂ (Fin (Fintype.card b) → ℂ) := by
    refine le_antisymm (LinearMap.finrank_le_finrank_of_injective ht) ?_
    rw [finrank_fin_fun,← Subspace.dual_finrank_eq]
    exact hl.fintype_card_le_finrank
  exact ⟨_,u,ht,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp ht⟩

lemma interpolation (r m : ℕ) :
    ∃ (s : ℕ) (u : Fin s → E r),
      (∀ p q : MvPolynomial (Fin r) ℂ, p.IsHomogeneous m → q.IsHomogeneous m →
        (∀ i, eval (u i) p = eval (u i) q) → p = q) ∧
      (∀ c : E s, ∃ p : MvPolynomial (Fin r) ℂ,
        p.IsHomogeneous m ∧ ∀ i, eval (u i) p = c i) := by
  let H := homogeneousSubmodule (Fin r) ℂ m
  let _ : FiniteDimensional ℂ H := Module.Finite.of_fg (homogeneousSubmodule_fg _ _ _)
  let L := fun x : E r => (aeval (R := ℂ) x).toLinearMap.comp H.subtype
  have he (x : E r) (p : H) : L x p = eval x p.val := by simp [L,aeval_eq_eval]
  obtain ⟨s,u,hi,hs⟩ := finite_testing L (fun p h => by
    apply Subtype.ext
    exact MvPolynomial.funext fun x => by rw [← he,h];simp)
  refine ⟨s,u,?_,?_⟩
  · intro p q hp hq h
    have hh : (⟨p,hp⟩ : H) = ⟨q,hq⟩ := hi (by funext i;simp only [he];exact h i)
    exact congrArg Subtype.val hh
  intro c
  obtain ⟨p,hp⟩ := hs c
  exact ⟨_,p.property,fun i => (he (u i) p).symm.trans (congrFun hp i)⟩

lemma homogeneous_mul (r k l : ℕ) :
    homogeneousSubmodule (Fin r) ℂ (k+l) =
      homogeneousSubmodule (Fin r) ℂ k * homogeneousSubmodule (Fin r) ℂ l := by
  rw [← homogeneousSubmodule_one_pow,pow_add,homogeneousSubmodule_one_pow,homogeneousSubmodule_one_pow]

lemma surj_mul {F : E r → E d}
    (h : ∀ p : MvPolynomial (Fin r) ℂ, p.IsHomogeneous (m*k) →
      ∃ q : MvPolynomial (Fin d) ℂ, q.IsHomogeneous k ∧ ∀ u, eval (F u) q = eval u p)
    {l : ℕ} (hl : 0 < l) :
    ∀ p : MvPolynomial (Fin r) ℂ, p.IsHomogeneous (m*(k*l)) →
      ∃ q : MvPolynomial (Fin d) ℂ, q.IsHomogeneous (k*l) ∧ ∀ u, eval (F u) q = eval u p := by
  induction l,hl using Nat.le_induction with
  | base => simpa using h
  | succ l hl ih =>
    intro p hp
    rw [Nat.mul_succ,mul_add] at hp
    rw [Nat.mul_succ]
    change p ∈ homogeneousSubmodule (Fin r) ℂ _ at hp
    rw [homogeneous_mul] at hp
    refine Submodule.mul_induction_on hp ?_ ?_
    · intro a ha b hb
      obtain ⟨f,hf,ef⟩ := ih a ha
      obtain ⟨g,hg,eg⟩ := h b hb
      exact ⟨f*g,hf.mul hg,fun u => by rw [map_mul,ef,eg,map_mul]⟩
    · intro a b ha hb
      obtain ⟨f,hf,ef⟩ := ha
      obtain ⟨g,hg,eg⟩ := hb
      exact ⟨f+g,hf.add hg,fun u => by rw [map_add,ef,eg,map_add]⟩

lemma surj_change {F T : E r → E d}
    (h : ∀ p : MvPolynomial (Fin r) ℂ, p.IsHomogeneous (m*k) →
      ∃ q : MvPolynomial (Fin d) ℂ, q.IsHomogeneous k ∧ ∀ u, eval (F u) q = eval u p)
    (B D : Mat r) (he : B * D = 1) (ht : ∀ u, T u = F (Matrix.vecMul u B)) :
    ∀ p : MvPolynomial (Fin r) ℂ, p.IsHomogeneous (m*k) →
      ∃ q : MvPolynomial (Fin d) ℂ, q.IsHomogeneous k ∧ ∀ u, eval (T u) q = eval u p := by
  let L := (Matrix.toLin' Dᵀ).toContinuousLinearMap
  intro p hp
  obtain ⟨g,hg,eg⟩ := pullback (m := 1) (F := L) L.differentiable
    (fun u t => by rw [map_smul,pow_one]) hp
  rw [one_mul] at hg
  obtain ⟨q,hq,eq⟩ := h g hg
  refine ⟨q,hq,fun u => ?_⟩
  have hd (v : E r) : L v = Matrix.vecMul v D := Matrix.mulVec_transpose D v
  rw [ht,eq,eg,hd,Matrix.vecMul_vecMul,he,Matrix.vecMul_one]

lemma surj_open {F : E n × E r → E d} {z : E n}
    (hf : ∀ᶠ w in 𝓝 z, ∀ u, DifferentiableAt ℂ F (w,u) ∧
      ∀ t : ℂ, F (w,t • u) = t^m • F (w,u))
    (h : ∀ p : MvPolynomial (Fin r) ℂ, p.IsHomogeneous (m*k) →
      ∃ q : MvPolynomial (Fin d) ℂ, q.IsHomogeneous k ∧ ∀ u, eval (F (z,u)) q = eval u p) :
    ∀ᶠ w in 𝓝 z, ∀ p : MvPolynomial (Fin r) ℂ, p.IsHomogeneous (m*k) →
      ∃ q : MvPolynomial (Fin d) ℂ, q.IsHomogeneous k ∧ ∀ u, eval (F (w,u)) q = eval u p := by
  obtain ⟨s,v,hi,hs⟩ := interpolation r (m*k)
  choose b hb eb using fun i : Fin s => hs ((1 : Mat s) i)
  choose q hq eq using fun i => h _ (hb i)
  let B : E n → Mat s := fun w => Matrix.of fun i j => eval (F (w,v j)) (q i)
  have hB : B z = 1 := by ext i j; exact (eq i (v j)).trans (eb i j)
  have hd : DifferentiableAt ℂ (fun w => (B w).det) z := by
    apply FirstChern.det_diff
    intro i j
    exact (eval_diff (q i) _).comp z ((hf.self_of_nhds (v j)).1.comp z
      (hasFDerivAt_prodMk_left z (v j)).differentiableAt)
  have hn : (B z).det ≠ 0 := by rw [hB,Matrix.det_one];exact one_ne_zero
  filter_upwards [hf,hd.continuousAt.eventually_ne hn] with w hw hw'
  intro p hp
  let a := fun j => eval (v j) p
  let c := Matrix.vecMul a (B w)⁻¹
  have he : Matrix.vecMul c (B w) = a := by
    unfold c
    exact (Matrix.vecMul_vecMul _ _ _).trans (by
      rw [Matrix.nonsing_inv_mul (B w) (isUnit_iff_ne_zero.mpr hw'),Matrix.vecMul_one])
  let g := ∑ i, C (c i) * q i
  have hg : g.IsHomogeneous k := IsHomogeneous.sum _ _ _ fun i _ => (hq i).C_mul _
  refine ⟨g,hg,?_⟩
  have hdiff : Differentiable ℂ (fun u => F (w,u)) :=
    fun u => (hw u).1.comp u (hasFDerivAt_prodMk_right w u).differentiableAt
  obtain ⟨t,ht,et⟩ := pullback hdiff (fun u => (hw u).2) hg
  have htp : t = p := by
    refine hi t p ht hp fun j => ?_
    rw [et]
    simp only [g,map_sum,map_mul,eval_C]
    exact congrFun he j
  exact fun u => (et u).symm.trans (congrArg (eval u) htp)

lemma compact_multiplier [CompactSpace X] (P : X → ℕ → Prop)
    (hm : ∀ x k l, P x k → 0 < l → P x (k*l))
    (h : ∀ x, ∃ k, 0 < k ∧ ∀ᶠ y in 𝓝 x, P y k) :
    ∃ k, 0 < k ∧ ∀ x, P x k := by
  classical
  choose k hk he using h
  obtain ⟨s,_,hs⟩ := isCompact_univ.elim_nhds_subcover (fun x => {y | P y (k x)}) (fun x _ => he x)
  have hpos : 0 < ∏ x ∈ s, k x := Finset.prod_pos fun x _ => hk x
  refine ⟨_,hpos,fun x => ?_⟩
  obtain ⟨y,hy,he'⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  obtain ⟨b,hb⟩ := Finset.dvd_prod_of_mem k hy
  rw [hb] at hpos ⊢
  exact hm x _ _ he' (Nat.pos_of_mul_pos_left hpos)

set_option maxHeartbeats 500000 in
theorem uniform_degree [CompactSpace X] {A : Atlas n X} {G : Frames r X}
    (ha : ComplexAtlas A) (hg : BundleData A G)
    (F : X → E n × E r → E d) (hm : 0 < m)
    (hf : ∀ i z, z ∈ (A i).target → ∀ u,
      DifferentiableAt ℂ (F i) (z,u) ∧ ∀ t : ℂ, F i (z,t • u) = t^m • F i (z,u))
    (ht : ∀ i j x, x ∈ (A i).source → x ∈ (A j).source → ∀ u,
      F j (A j x,u) = F i (A i x,Matrix.vecMul u (G i j x)))
    (hs : ∀ x y (u v : E r), u ≠ 0 → v ≠ 0 → ∀ t : ℂ, t ≠ 0 →
      F x (A x x,u) = t • F y (A y y,v) → x = y ∧ ∃ b : ℂ, u = b • v)
    (hi : ∀ (x : X) (u : E r), u ≠ 0 → F x (A x x,u) ≠ 0 ∧
      ∀ (v : E n × E r) (a : ℂ), fderiv ℂ (F x) (A x x,u) v = a • F x (A x x,u) →
        v.1 = 0 ∧ ∃ b : ℂ, v.2 = b • u) :
    ∃ k, 0 < k ∧ ∀ x, ∀ p : MvPolynomial (Fin r) ℂ, p.IsHomogeneous (m*k) →
      ∃ q : MvPolynomial (Fin d) ℂ, q.IsHomogeneous k ∧ ∀ u, eval (F x (A x x,u)) q = eval u p := by
  refine compact_multiplier _ (fun x k l h hl => surj_mul (F := fun u => F x (A x x,u)) h hl) ?_
  intro x
  have hx := ha.1 x
  have hz := (A x).map_source hx
  obtain ⟨N,hN⟩ := fiber_surjectivity hm (hf x _ hz) (hi x) (fun u v hu hv e =>
    (hs x x u v hu hv 1 one_ne_zero (by rw [one_smul];exact e)).2)
  have hh := surj_open (F := F x)
    (Filter.Eventually.mono ((A x).open_target.mem_nhds hz) (fun z h => hf x z h))
    (hN (N+1) (by omega))
  refine ⟨N+1,by omega,?_⟩
  filter_upwards [(A x).open_source.mem_nhds hx,((A x).continuousAt hx).eventually hh] with y hy h
  exact surj_change (F := fun u => F x (A x y,u)) h (G x y y) (G y x y)
    ((hg.2.1 y x y y (ha.1 y) hy (ha.1 y)).trans (hg.1 y y (ha.1 y)))
    (ht x y y hy (ha.1 y))

end Veronese
end

/-
Use products of enough coordinates that the induced linear system on
each fiber is complete. For a tangent vector, a local projective inverse
and the wedge equations detect the normal part of the derivative.
The determinant of the action on homogeneous forms satisfies the
character identity by diagonal conjugacy and transvections.
-/
open OMA.S_mo_245543
open Set Filter Topology Module MvPolynomial
open scoped ContDiff Matrix
noncomputable section
namespace Veronese
variable {n r s d m k : ℕ} {X : Type} [TopologicalSpace X]

lemma projective_inverse {F : E r → E d} (hm : 0 < m) (hk : 0 < k)
    (h : ∀ p : MvPolynomial (Fin r) ℂ, p.IsHomogeneous (m*k) →
      ∃ q : MvPolynomial (Fin d) ℂ, q.IsHomogeneous k ∧ ∀ u, eval (F u) q = eval u p)
    (v : E r) (hv : v ≠ 0) :
    ∃ Q : E d → E r, Differentiable ℂ Q ∧ (∀ y (t : ℂ), Q (t • y) = t^k • Q y) ∧
      Q (F v) = v ∧ ∀ w, ∃ t : ℂ, Q (F w) = t • w := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  let a := m*k-1
  let p := fun j => C ((v i)⁻¹ ^ a) * (MvPolynomial.X i ^ a * MvPolynomial.X j)
  have hp (j : Fin r) : (p j).IsHomogeneous (m*k) := by
    have hh := (isHomogeneous_X_pow (R := ℂ) i a).mul (isHomogeneous_X ℂ j)
    rw [show a + 1 = m*k by unfold a;have := Nat.mul_pos hm hk;omega] at hh
    exact hh.C_mul _
  choose q hq eq using fun j => h _ (hp j)
  let Q := fun y : E d => fun j => eval y (q j)
  have he (w : E r) : Q (F w) = ((v i)⁻¹ * w i)^a • w := by
    funext j
    simp only [Q,eq,p,map_mul,map_pow,eval_X,eval_C,Pi.smul_apply,smul_eq_mul,mul_pow,mul_assoc]
  refine ⟨Q,differentiable_pi.mpr (fun i => eval_diff (q i)),fun y t => ?_,?_,fun w => ⟨_,he w⟩⟩
  · exact funext fun j => eval_scale (hq j) y t
  rw [he,inv_mul_cancel₀ hi,one_pow,one_smul]

lemma relation_test {F : E n × E r → E d} {z : E n} {v : E r} (u : E n)
    (hf : DifferentiableAt ℂ F (z,v))
    (h : ∀ p : MvPolynomial (Fin d) ℂ, p.IsHomogeneous k →
      (∀ w, eval (F (z,w)) p = 0) → fderiv ℂ (fun w => eval (F (w,v)) p) z u = 0)
    (hn : F (z,v) ≠ 0) {l : ℕ} (hl : l ≤ k)
    (g : E d → ℂ) (hg : Differentiable ℂ g)
    (ht : ∀ y (t : ℂ), g (t • y) = t^l * g y) (he : ∀ w, g (F (z,w)) = 0) :
    fderiv ℂ (fun w => g (F (w,v))) z u = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  change F (z,v) i ≠ 0 at hi
  have hh : Differentiable ℂ (fun y : E d => y i ^ (k-l) * g y) :=
    ((differentiable_apply i).pow _).mul hg
  obtain ⟨p,hp,ep⟩ := polynomial (m := k) hh (fun y t => by
    simp only [Pi.smul_apply,smul_eq_mul,mul_pow,ht]
    rw [show t^k = t^(k-l)*t^l by rw [← pow_add,Nat.sub_add_cancel hl]]
    ring)
  have hh' := h p hp (fun w => by rw [ep,he,mul_zero])
  have hd : DifferentiableAt ℂ (fun w => F (w,v)) z :=
    hf.comp z (hasFDerivAt_prodMk_left z v).differentiableAt
  have hd' : DifferentiableAt ℂ (fun w => F (w,v) i ^ (k-l)) z :=
    (differentiableAt_pi.mp hd i).pow _
  simp only [ep] at hh'
  rw [fderiv_fun_mul hd' (show DifferentiableAt ℂ (fun w => g (F (w,v))) z from
    (hg _).comp z hd),add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,he,
    zero_mul,add_zero] at hh'
  exact (mul_eq_zero.mp hh').resolve_left (pow_ne_zero _ hi)

lemma derivative_wedge {A B : E n → E d} {z : E n} (u : E n)
    (ha : DifferentiableAt ℂ A z) (hb : DifferentiableAt ℂ B z)
    (he : B z = A z) (hn : A z ≠ 0)
    (h : ∀ i j, fderiv ℂ (fun w => A w i * B w j - A w j * B w i) z u = 0) :
    ∃ t : ℂ, fderiv ℂ A z u - fderiv ℂ B z u = t • A z := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  change A z j ≠ 0 at hj
  refine ⟨(fderiv ℂ A z u j - fderiv ℂ B z u j) / A z j,?_⟩
  funext i
  have ht := h i j
  have ha' := differentiableAt_pi.mp ha
  have hb' := differentiableAt_pi.mp hb
  have hm (a b : Fin d) : DifferentiableAt ℂ (fun w => A w a * B w b) z := (ha' a).mul (hb' b)
  rw [fderiv_fun_sub (hm i j) (hm j i),fderiv_fun_mul (ha' i) (hb' j),
    fderiv_fun_mul (ha' j) (hb' i),fderiv_apply ha i,fderiv_apply ha j,
    fderiv_apply hb i,fderiv_apply hb j,he] at ht
  simp only [sub_apply,add_apply,smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply,smul_eq_mul] at ht
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hj]
  linear_combination ht

lemma immersion_test {F : E n × E r → E d} {z : E n} {v : E r} (u : E n)
    (hm : 0 < m) (hk : 0 < k) (hv : v ≠ 0)
    (hf : ∀ w, DifferentiableAt ℂ F (z,w) ∧ ∀ t : ℂ, F (z,t • w) = t^m • F (z,w))
    (hi : F (z,v) ≠ 0 ∧ ∀ w (a : ℂ), fderiv ℂ F (z,v) w = a • F (z,v) →
      w.1 = 0 ∧ ∃ b : ℂ, w.2 = b • v)
    (hs : ∀ p : MvPolynomial (Fin r) ℂ, p.IsHomogeneous (m*k) →
      ∃ q : MvPolynomial (Fin d) ℂ, q.IsHomogeneous k ∧ ∀ u, eval (F (z,u)) q = eval u p)
    {l : ℕ} (hl : k*m+1 ≤ l)
    (h : ∀ p : MvPolynomial (Fin d) ℂ, p.IsHomogeneous l →
      (∀ w, eval (F (z,w)) p = 0) → fderiv ℂ (fun w => eval (F (w,v)) p) z u = 0) :
    u = 0 := by
  obtain ⟨Q,hQ,hq,he,hw⟩ := projective_inverse (F := fun y => F (z,y)) hm hk hs v hv
  let A := fun w => F (w,v)
  let B := fun y => F (z,Q y)
  have ha : HasFDerivAt A ((fderiv ℂ F (z,v)).comp (ContinuousLinearMap.inl ℂ (E n) (E r))) z :=
    (hf v).1.hasFDerivAt.comp z (hasFDerivAt_prodMk_left z v)
  have hb : Differentiable ℂ B := fun y => (hf _).1.comp y
    (differentiableAt_const z |>.prodMk (hQ y))
  have heq : (B ∘ A) z = A z := by change F (z,Q (F (z,v))) = _;rw [he]
  obtain ⟨t,ht⟩ := derivative_wedge u ha.differentiableAt ((hb _).comp z ha.differentiableAt) heq hi.1
    (fun i j => relation_test u (hf v).1 h hi.1 hl (fun y => y i * B y j - y j * B y i)
      (by fun_prop) (fun y t => by
        have hB : B (t • y) = (t^k)^m • B y := by unfold B;rw [hq,(hf _).2]
        simp only [Pi.smul_apply,smul_eq_mul,hB,pow_succ,pow_mul];ring)
      (fun w => by
        obtain ⟨a,ha⟩ := hw w
        have hB : B (F (z,w)) = a^m • F (z,w) := by unfold B;rw [ha,(hf _).2]
        simp only [hB,Pi.smul_apply,smul_eq_mul];ring))
  let D := Q ∘ A
  have hd : DifferentiableAt ℂ D z := (hQ _).comp z ha.differentiableAt
  have he' : D z = v := he
  have hh : HasFDerivAt (B ∘ A)
      ((fderiv ℂ F (z,v)).comp ((0 : E n →L[ℂ] E n).prod (fderiv ℂ D z))) z := by
    have hd' : HasFDerivAt (fun w => (z,D w))
        ((0 : E n →L[ℂ] E n).prod (fderiv ℂ D z)) z :=
      (hasFDerivAt_const z z).prodMk hd.hasFDerivAt
    have hf' := (hf (D z)).1.hasFDerivAt.comp z hd'
    change HasFDerivAt (B ∘ A) ((fderiv ℂ F (z,D z)).comp _) z at hf'
    rwa [he'] at hf'
  rw [ha.fderiv,hh.fderiv] at ht
  have H := (hi.2 ((u,0)-(0,fderiv ℂ D z u)) t (by rw [map_sub];exact ht)).1
  simpa only [Prod.fst_sub,sub_zero] using H

lemma generators (d k : ℕ) :
    ∃ (a : ℕ) (b : Fin a → MvPolynomial (Fin d) ℂ),
      (∀ i, (b i).IsHomogeneous k) ∧
      ∀ p : MvPolynomial (Fin d) ℂ, p.IsHomogeneous k →
        ∃ c : E a, ∀ y : E d, eval y p = ∑ i, c i * eval y (b i) := by
  obtain ⟨a,b,hb⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (homogeneousSubmodule_fg (Fin d) ℂ k)
  refine ⟨a,b,fun i => ?_,fun p hp => ?_⟩
  · change b i ∈ homogeneousSubmodule (Fin d) ℂ k
    rw [← hb]
    exact Submodule.subset_span (mem_range_self _)
  have h : p ∈ Submodule.span ℂ (range b) := by rw [hb];exact hp
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h
  exact ⟨c,fun y => by rw [← hc];simp only [map_sum,smul_eq_C_mul,map_mul,eval_C]⟩

lemma row_full {a : ℕ} {b : Fin a → MvPolynomial (Fin d) ℂ}
    (hb : ∀ p : MvPolynomial (Fin d) ℂ, p.IsHomogeneous k →
      ∃ c : E a, ∀ y : E d, eval y p = ∑ i, c i * eval y (b i))
    {v : Fin s → E r}
    (hv : ∀ c : E s, ∃ p : MvPolynomial (Fin r) ℂ,
      p.IsHomogeneous (m*k) ∧ ∀ i, eval (v i) p = c i)
    {F : E r → E d}
    (hs : ∀ p : MvPolynomial (Fin r) ℂ, p.IsHomogeneous (m*k) →
      ∃ q : MvPolynomial (Fin d) ℂ, q.IsHomogeneous k ∧ ∀ u, eval (F u) q = eval u p) :
    Function.Injective (Matrix.of fun i j => eval (F (v j)) (b i)).mulVec := by
  let L := Matrix.of fun i j => eval (F (v j)) (b i)
  intro x y h
  funext j
  obtain ⟨p,hp,ep⟩ := hv (Pi.single j 1)
  obtain ⟨q,hq,eq⟩ := hs p hp
  obtain ⟨c,hc⟩ := hb q hq
  have he : Matrix.vecMul c L = Pi.single j 1 := by
    funext i
    exact (hc (F (v i))).symm.trans ((eq _).trans (ep i))
  have h' : c ⬝ᵥ L.mulVec x = c ⬝ᵥ L.mulVec y := congrArg (fun w => c ⬝ᵥ w) h
  rwa [Matrix.dotProduct_mulVec,Matrix.dotProduct_mulVec,he,single_dotProduct,
    single_dotProduct,one_mul,one_mul] at h'

lemma row_test {a : ℕ} {b : Fin a → MvPolynomial (Fin d) ℂ}
    (hb : ∀ p : MvPolynomial (Fin d) ℂ, p.IsHomogeneous k →
      ∃ c : E a, ∀ y : E d, eval y p = ∑ i, c i * eval y (b i))
    (v : Fin s → E r) {F : E n × E r → E d} {z : E n}
    (hf : ∀ w, DifferentiableAt ℂ F (z,w))
    (u : E n) (U : Mat s)
    (hu : (Matrix.of fun i j => fderiv ℂ (fun w => eval (F (w,v j)) (b i)) z u) =
      (Matrix.of fun i j => eval (F (z,v j)) (b i)) * U) (j : Fin s)
    (p : MvPolynomial (Fin d) ℂ) (hp : p.IsHomogeneous k)
    (h : ∀ w, eval (F (z,w)) p = 0) :
    fderiv ℂ (fun w => eval (F (w,v j)) p) z u = 0 := by
  obtain ⟨c,hc⟩ := hb p hp
  let L := fun w => Matrix.of fun i j => eval (F (w,v j)) (b i)
  have he : Matrix.vecMul c (L z) = 0 := by
    funext i
    exact (hc (F (z,v i))).symm.trans (h (v i))
  have ht := congrArg (fun M => Matrix.vecMul c M j) hu
  change _ = Matrix.vecMul c (L z * U) j at ht
  rw [← Matrix.vecMul_vecMul,he,Matrix.zero_vecMul,Pi.zero_apply] at ht
  have hd (i : Fin a) : DifferentiableAt ℂ (fun w => eval (F (w,v j)) (b i)) z :=
    (eval_diff (b i) _).comp z ((hf _).comp z (hasFDerivAt_prodMk_left z _).differentiableAt)
  simp only [hc]
  rw [fderiv_fun_sum (A := fun i w => c i * eval (F (w,v j)) (b i))
    (fun i _ => (hd i).const_mul _),sum_apply,← ht]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_fun_mul (differentiableAt_const (c i)) (hd i),add_apply,smul_apply,smul_apply]
  rw [(show HasFDerivAt (fun _ : E n => c i) (0 : E n →L[ℂ] ℂ) z from hasFDerivAt_const (c i) z).fderiv,zero_apply,smul_zero,add_zero]
  rfl

lemma diagonal_character (hr : 0 < r) (χ : Mat r →* ℂ) (a : E r) :
    χ (Matrix.diagonal a) ^ r = χ ((∏ i, a i) • (1 : Mat r)) := by
  let _ : NeZero r := ⟨hr.ne'⟩
  let φ : E r →* ℂ := χ.comp (Matrix.diagonalRingHom (Fin r) ℂ).toMonoidHom
  have hp (σ : Equiv.Perm (Fin r)) : φ (a ∘ σ) = φ a := by
    let B := σ.permMatrix ℂ
    have he : B * Matrix.diagonal a = Matrix.diagonal (a ∘ σ) * B := by
      apply Matrix.ext_of_mulVec_single
      intro i
      funext j
      simp only [B,← Matrix.mulVec_mulVec,Matrix.permMatrix_mulVec,Function.comp_apply,
        Matrix.mulVec_diagonal]
    have hb : χ B ≠ 0 := by
      have hi : χ B * χ ((σ⁻¹).permMatrix ℂ) = 1 := by
        rw [← map_mul,show B = σ.permMatrix ℂ from rfl,← Matrix.permMatrix_mul,inv_mul_cancel,
          Matrix.permMatrix_one,map_one]
      exact left_ne_zero_of_mul_eq_one hi
    have ht := congrArg χ he
    rw [map_mul,map_mul,mul_comm (χ B)] at ht
    exact (mul_right_cancel₀ hb ht).symm
  have he : ∏ i : Fin r, (a ∘ Equiv.addLeft i) = (∏ i, a i) • (1 : E r) := by
    funext j
    rw [Finset.prod_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
    exact Equiv.prod_comp (Equiv.addRight j) a
  have h := congrArg φ he
  rw [map_prod] at h
  simp only [hp,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  change χ (Matrix.diagonal a)^r = χ (Matrix.diagonal ((∏ i, a i) • (1 : E r))) at h
  rwa [Matrix.diagonal_smul,show Matrix.diagonal (1 : E r) = 1 from Matrix.diagonal_one] at h

lemma nonzero_character (χ : Mat r →* ℂ) (B : Mat r) (h : B.det ≠ 0) : χ B ≠ 0 :=
  (IsUnit.map χ ((Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr h))).ne_zero

lemma transvection_character (χ : Mat r →* ℂ) (i j : Fin r) (hij : i ≠ j) (c : ℂ) :
    χ (Matrix.transvection i j c) = 1 := by
  let a := fun l => if i = l then (2 : ℂ) else 1
  let D := Matrix.diagonal a
  let T := Matrix.transvection i j c
  have hD : D.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun l _ => by unfold a;split <;> norm_num)
  have hT : T.det ≠ 0 := by rw [Matrix.det_transvection_of_ne _ _ hij];exact one_ne_zero
  have he : D * T = T * T * D := by
    unfold D T
    rw [Matrix.transvection_mul_transvection_same _ _ hij]
    ext x y
    simp only [Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.transvection,Matrix.add_apply,
      Matrix.single_apply,Matrix.one_apply]
    by_cases hx : i = x
    · subst x
      by_cases hy : j = y
      · subst y;simp [a,hij];ring
      by_cases hi : i = y
      · subst y;simp [hy]
      simp [hi,hy]
    by_cases heq : x = y
    · subst y;simp [hx]
    simp [hx,heq]
  have ht := congrArg χ he
  rw [map_mul,map_mul,map_mul,mul_comm (χ D)] at ht
  have h := mul_right_cancel₀ (nonzero_character χ D hD) ht
  exact mul_left_cancel₀ (nonzero_character χ T hT) (h.symm.trans (mul_one _).symm)

lemma character (hr : 0 < r) (χ : Mat r →* ℂ) (h : ∀ t : ℂ, χ (t • 1) = t ^ m) (A : Mat r) :
    χ A ^ r = A.det ^ m := by
  refine Matrix.diagonal_transvection_induction (fun A => χ A ^ r = A.det ^ m) A ?_ ?_ ?_
  · intro a _
    rw [diagonal_character hr,h,Matrix.det_diagonal]
  · rintro ⟨i,j,hij,c⟩
    change χ (Matrix.transvection i j c) ^ r = (Matrix.transvection i j c).det ^ m
    rw [transvection_character χ i j hij,Matrix.det_transvection_of_ne _ _ hij,one_pow,one_pow]
  intro A B ha hb
  rw [map_mul,mul_pow,ha,hb,Matrix.det_mul,mul_pow]

lemma action_matrix (hr : 0 < r) (v : Fin s → E r)
    (hi : ∀ p q : MvPolynomial (Fin r) ℂ, p.IsHomogeneous k → q.IsHomogeneous k →
      (∀ i, eval (v i) p = eval (v i) q) → p = q)
    (hs : ∀ c : E s, ∃ p : MvPolynomial (Fin r) ℂ,
      p.IsHomogeneous k ∧ ∀ i, eval (v i) p = c i) :
    ∃ T : Mat r → Mat s, (∀ (B : Mat r) (p : MvPolynomial (Fin r) ℂ),
      p.IsHomogeneous k → ∀ j,
        Matrix.vecMul (fun i => eval (v i) p) (T B) j = eval (Matrix.vecMul (v j) B) p) ∧
      ∀ B, (T B).det ^ r = B.det ^ (k*s) := by
  choose b hb eb using fun i : Fin s => hs (Pi.single i 1)
  let T : Mat r → Mat s := fun B => Matrix.of fun i j => eval (Matrix.vecMul (v j) B) (b i)
  have ht (B : Mat r) (p : MvPolynomial (Fin r) ℂ) (hp : p.IsHomogeneous k) (j : Fin s) :
      Matrix.vecMul (fun i => eval (v i) p) (T B) j = eval (Matrix.vecMul (v j) B) p := by
    let q := ∑ i, C (eval (v i) p) * b i
    have he (u : E r) : eval u q = ∑ i, eval (v i) p * eval u (b i) := by
      simp only [q,map_sum,map_mul,eval_C]
    have hq : q.IsHomogeneous k := IsHomogeneous.sum _ _ _ fun i _ => (hb i).C_mul _
    have heq : p = q := hi p q hp hq (fun i => by
      rw [he];simp [eb,Pi.single_apply])
    exact (he (Matrix.vecMul (v j) B)).symm.trans (congrArg (eval _) heq.symm)
  have hmul (A B : Mat r) : T (A * B) = T B * T A := by
    ext i j
    let F := (Matrix.toLin' Bᵀ).toContinuousLinearMap
    obtain ⟨q,hq,eq⟩ := pullback (m := 1) (F := F) F.differentiable
      (fun u t => by rw [map_smul,pow_one]) (hb i)
    rw [one_mul] at hq
    have eq' (u : E r) : eval u q = eval (Matrix.vecMul u B) (b i) := by
      rw [eq,show F u = Matrix.vecMul u B from Matrix.mulVec_transpose B u]
    have h := ht A _ hq j
    simp only [eq',Matrix.vecMul_vecMul] at h
    exact h.symm
  have hscale (t : ℂ) : T (t • 1) = t^k • (1 : Mat s) := by
    ext i j
    simp only [T,Matrix.of_apply,Matrix.vecMul_smul,Matrix.vecMul_one,eval_scale (hb i),eb,
      Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,Pi.single_apply]
    simp only [eq_comm (a := i) (b := j)]
  let χ : Mat r →* ℂ :=
    { toFun := fun B => (T B).det
      map_one' := by simpa using congrArg Matrix.det (hscale 1)
      map_mul' := fun x y => by rw [hmul,Matrix.det_mul,mul_comm] }
  refine ⟨T,ht,fun B => character hr χ ?_ B⟩
  intro t
  change (T (t • 1)).det = t^(k*s)
  rw [hscale,Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_fin,pow_mul]

open FirstChern

lemma positive_power [CompactSpace X] [T2Space X] {A : Atlas n X} {G : Frames r X}
    (ha : ComplexAtlas A) (hg : BundleData A G) (hr : 0 < r)
    {S : X → E n → E d} (hm : 0 < m)
    (hs : ∀ i z, z ∈ (A i).target → DifferentiableAt ℂ (S i) z ∧ S i z ≠ 0)
    (ht : ∀ i j x, x ∈ (A i).source → x ∈ (A j).source →
      ∃ t : ℂ, S j (A j x) = t • S i (A i x) ∧ t^r = (G i j x).det ^ m)
    (hi : ∀ x u (a : ℂ), fderiv ℂ (S x) (A x x) u = a • S x (A x x) → u = 0) :
    PositiveRepresentative A G 1 := by
  let e := (Fintype.equivFin (Fin d × Fin d)).symm
  let F := fun i z j => S i z (e j).1 ^ (r-1) * S i z (e j).2
  have hd (i : X) (z : E n) (hz : z ∈ (A i).target) : DifferentiableAt ℂ (F i) z := by
    have h := differentiableAt_pi.mp (hs i z hz).1
    exact differentiableAt_pi.mpr fun j => ((h (e j).1).pow _).mul (h (e j).2)
  apply positive_of_det ha hg (S := F) hm
  · intro i z hz
    refine ⟨hd i z hz,fun h => ?_⟩
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (hs i z hz).2
    change S i z j ≠ 0 at hj
    have he := congrFun h (e.symm (j,j))
    simp only [F,e.apply_symm_apply,Pi.zero_apply] at he
    exact mul_ne_zero (pow_ne_zero _ hj) hj he
  · intro i j x h₁ h₂
    obtain ⟨t,ht,he⟩ := ht i j x h₁ h₂
    funext a
    simp only [F,ht,Pi.smul_apply,smul_eq_mul,mul_pow,← he]
    conv_rhs => lhs;rw [← Nat.sub_add_cancel hr,pow_succ]
    ring
  intro x u a hu
  have hz := (A x).map_source (ha.1 x)
  have h := (hs x _ hz).1
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (hs x _ hz).2
  change S x (A x x) j ≠ 0 at hj
  let g := fun w => S x w j ^ (r-1)
  have hne : g (A x x) ≠ 0 := pow_ne_zero _ hj
  have hg' : DifferentiableAt ℂ g (A x x) := (differentiableAt_pi.mp h j).pow _
  apply hi x u (a - fderiv ℂ g (A x x) u / g (A x x))
  funext i
  have he := congrFun hu (e.symm (j,i))
  have hd' := congrArg (fun L : E n →L[ℂ] ℂ => L u) (fderiv_apply (hd x _ hz) (e.symm (j,i)))
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply] at hd'
  rw [← hd'] at he
  simp only [F,e.apply_symm_apply,Pi.smul_apply,smul_eq_mul] at he
  change fderiv ℂ (fun w => g w * S x w i) (A x x) u = a * (g (A x x) * S x (A x x) i) at he
  rw [fderiv_fun_mul hg' (differentiableAt_pi.mp h i),fderiv_apply h i,add_apply,
    smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply] at he
  rw [Pi.smul_apply,smul_eq_mul]
  field_simp
  linear_combination he
lemma from_power_matrix [CompactSpace X] [T2Space X] {A : Atlas n X} {G : Frames r X}
    (ha : ComplexAtlas A) (hg : BundleData A G) (hr : 0 < r)
    (L : X → E n → Matrix (Fin d) (Fin s) ℂ) (hm : 0 < m)
    (hl : ∀ i z, z ∈ (A i).target → (∀ a b, DifferentiableAt ℂ (fun w => L i w a b) z) ∧
      Function.Injective (L i z).mulVec)
    (ht : ∀ i j x, x ∈ (A i).source → x ∈ (A j).source →
      ∃ U : Mat s, L j (A j x) = L i (A i x) * U ∧ U.det ^ r = (G i j x).det ^ m)
    (hi : ∀ x (u : E n) (U : Mat s),
      (Matrix.of fun i j => fderiv ℂ (fun w => L x w i j) (A x x) u) = L x (A x x) * U → u = 0) :
    PositiveRepresentative A G 1 := by
  classical
  let e := (Fintype.equivFin (Fin s → Fin d)).symm
  let S := fun i z a => ((L i z).submatrix (e a) id).det
  apply positive_power ha hg hr (S := S) hm
  · exact fun i z hz => ⟨minor_diff (hl i z hz).1 e,minor_ne (hl i z hz).2 e⟩
  · intro i j x h₁ h₂
    obtain ⟨U,hU,hd⟩ := ht i j x h₁ h₂
    refine ⟨U.det,?_,hd⟩
    funext a
    have h : (L i (A i x) * U).submatrix (e a) id = (L i (A i x)).submatrix (e a) id * U := rfl
    simp only [S,hU,h,Matrix.det_mul,Pi.smul_apply,smul_eq_mul,mul_comm]
  intro x u a hu
  obtain ⟨h,hL⟩ := hl x _ ((A x).map_source (ha.1 x))
  obtain ⟨U,hU⟩ := minor_deriv h hL e u a hu
  exact hi x u U hU

lemma nonzero_sample (hr : 0 < r) (hk : 0 < k) (v : Fin s → E r)
    (hi : ∀ p q : MvPolynomial (Fin r) ℂ, p.IsHomogeneous k → q.IsHomogeneous k →
      (∀ i, eval (v i) p = eval (v i) q) → p = q) :
    ∃ j, v j ≠ 0 := by
  by_contra! he
  let a : Fin r := ⟨0,hr⟩
  have h := hi _ _ (isHomogeneous_X_pow a k) (isHomogeneous_zero _ _ _) (fun i => by
    simp [he i,zero_pow hk.ne'])
  have h' := congrArg (eval (fun _ : Fin r => (1:ℂ))) h
  simp at h'

set_option maxHeartbeats 600000 in
theorem first_chern [T2Space X] [CompactSpace X] {A : Atlas n X} {G : Frames r X}
    (ha : ComplexAtlas A) (hG : Ample A G) (hr : 0 < r) :
    PositiveRepresentative A G 1 := by
  obtain ⟨hg,m,d,F,hm,hf,ht,hs,hi⟩ := hG
  obtain ⟨k,hk,h⟩ := uniform_degree ha hg F hm hf ht hs hi
  let l := k*(k*m+1)
  have hl : 0 < l := Nat.mul_pos hk (Nat.succ_pos _)
  have hml := Nat.mul_pos hm hl
  obtain ⟨s,v,hv,he⟩ := interpolation r (m*l)
  obtain ⟨j,hj⟩ := nonzero_sample hr hml v hv
  have hs' : 0 < s := Nat.zero_lt_of_lt j.isLt
  obtain ⟨T,hT,hdet⟩ := action_matrix hr v hv he
  obtain ⟨a,b,hb,hb'⟩ := generators d l
  let L : X → E n → Matrix (Fin a) (Fin s) ℂ :=
    fun i z => Matrix.of fun t c => eval (F i (z,v c)) (b t)
  have hsx (x : X) := surj_mul (F := fun u => F x (A x x,u)) (h x) (Nat.succ_pos (k*m))
  apply from_power_matrix ha hg hr L (Nat.mul_pos hml hs')
  · intro i z hz
    constructor
    · intro t c
      exact (eval_diff (b t) _).comp z ((hf i z hz (v c)).1.comp z
        (hasFDerivAt_prodMk_left z _).differentiableAt)
    let x := (A i).symm z
    have hx := (A i).map_target hz
    have hsi := surj_change (F := fun u => F x (A x x,u)) (T := fun u => F i (A i x,u))
      (hsx x) (G x i x) (G i x x)
      ((hg.2.1 i x i x hx (ha.1 x) hx).trans (hg.1 i x hx)) (ht x i x (ha.1 x) hx)
    have hz' : A i x = z := (A i).right_inv hz
    rw [hz'] at hsi
    exact row_full hb' he (F := fun u => F i (z,u)) hsi
  · intro i t x h₁ h₂
    refine ⟨T (G i t x),?_,hdet _⟩
    ext c e
    have hd : Differentiable ℂ (fun u => F i (A i x,u)) :=
      fun u => (hf i _ ((A i).map_source h₁) u).1.comp u
        (hasFDerivAt_prodMk_right (A i x) u).differentiableAt
    obtain ⟨p,hp,ep⟩ := pullback hd (fun u => (hf i _ ((A i).map_source h₁) u).2) (hb c)
    have h' := hT (G i t x) p hp e
    simp only [ep] at h'
    simp only [L,Matrix.of_apply,ht i t x h₁ h₂]
    exact h'.symm
  intro x u U hu
  exact immersion_test u hm hk hj (hf x _ ((A x).map_source (ha.1 x))) (hi x _ hj) (h x)
    (show k*m+1 ≤ l from Nat.le_mul_of_pos_left _ hk)
    (row_test hb' v (fun w => (hf x _ ((A x).map_source (ha.1 x)) w).1) u U hu j)

end Veronese
end

/-
The determinant formula on matrices is alternating and holomorphic
homogeneous of the degree given by its number of slots. A vanishing
argument on coordinate hyperplanes gives multilinearity. Reflection
across a projection makes the derivative vanish on tangent vectors,
so the pullback to a smooth projection field is closed.
-/
open OMA.S_mo_245543
open Set Filter Topology Module
open scoped ContDiff Matrix ComplexConjugate
noncomputable section
namespace ChernClosed
variable {n N p k : ℕ} {X : Type} [TopologicalSpace X]
open scoped Matrix.Norms.Elementwise

lemma vanishes {m : ℕ} {s : Finset (Fin k)} {g : E k → ℂ} (hd : Differentiable ℂ g)
    (hh : ∀ v (t : ℂ), g (t • v) = t^m * g v)
    (hz : ∀ i ∈ s, ∀ v : E k, v i = 0 → g v = 0) (hs : m < s.card) (u : E k) : g u = 0 := by
  induction m generalizing s g with
  | zero =>
    obtain ⟨i,hi⟩ := Finset.card_pos.mp hs
    simpa [hz i hi 0 rfl] using (hh u 0).symm
  | succ m ih =>
    let e := Pi.basisFun ℂ (Fin k)
    have he (i : Fin k) : fderiv ℂ g u (e i) = 0 := by
      apply ih (s := s.erase i) (Veronese.partial_holo hd (e i))
        (Veronese.homogeneous_derivative hd hh (e i))
      · intro j hj v hv
        have hji := (Finset.mem_erase.mp hj).1
        let L := fun t : ℂ => v + t • e i
        have heq : g ∘ L = fun _ => 0 := by
          funext t
          apply hz j (Finset.mem_erase.mp hj).2
          simp [L,e,hji,hv]
        have hl : HasDerivAt L (e i) 0 := by
          simpa [L] using ((hasDerivAt_id' (0:ℂ)).smul_const (e i)).const_add v
        have h := (hd _).hasFDerivAt.comp_hasDerivAt 0 hl
        rw [heq,show L 0 = v by simp [L]] at h
        exact h.unique (hasDerivAt_const _ _)
      have : s.card - 1 ≤ (s.erase i).card := Finset.pred_card_le_card_erase
      omega
    have hu : ∑ i, u i • e i = u := by simpa [e] using e.sum_repr u
    have ha := (Veronese.euler_function hd hh u).symm
    conv_rhs at ha => arg 2;rw [← hu]
    rw [map_sum] at ha
    simp only [map_smul,he,smul_zero,Finset.sum_const_zero] at ha
    exact (mul_eq_zero.mp ha).resolve_left (by norm_cast)


variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]

lemma add_slot {g : (Fin k → H) → ℂ} (hd : Differentiable ℂ g)
    (hh : ∀ v (t : ℂ), g (t • v) = t^k * g v)
    (hz : ∀ i v, v i = 0 → g v = 0)
    (v : Fin k → H) (i : Fin k) (x y : H) :
    g (Function.update v i (x+y)) = g (Function.update v i x) + g (Function.update v i y) := by
  let W (x y : H) (t : E (k+1)) (j : Fin k) :=
    if j = i then t i.castSucc • x + t (Fin.last k) • y else t j.castSucc • v j
  have hW (x y : H) : Differentiable ℂ (W x y) := by
    apply differentiable_pi.mpr
    intro j
    by_cases h : j = i <;> simp only [W,h,if_true,if_false] <;> fun_prop
  have e (x y) (t : E (k+1)) (a : ℂ) : W x y (a • t) = a • W x y t := by
    funext j
    simp only [W,Pi.smul_apply,smul_eq_mul,mul_smul]
    split <;> simp only [smul_add]
  let f := fun t => g (W x y t) - g (W x 0 t) - g (W 0 y t)
  have hf : Differentiable ℂ f := ((hd.comp (hW _ _)).sub (hd.comp (hW _ _))).sub (hd.comp (hW _ _))
  have h (t : E (k+1)) (a : ℂ) : f (a • t) = a^k * f t := by simp only [f,e,hh,mul_sub]
  have h' (j : Fin (k+1)) (_ : j ∈ Finset.univ) (t : E (k+1)) (ht : t j = 0) : f t = 0 := by
    unfold f
    induction j using Fin.lastCases with
    | last =>
      have he : W x y t = W x 0 t := by funext l;simp [W,ht]
      rw [he,sub_self,hz i (W 0 y t) (by simp [W,ht]),sub_zero]
    | cast j =>
      by_cases hj : j = i
      · subst j
        have he : W x y t = W 0 y t := by funext l;simp [W,ht]
        rw [he,hz i (W x 0 t) (by simp [W,ht]),sub_zero,sub_self]
      have he (x y) : g (W x y t) = 0 := hz j _ (by simp [W,hj,ht])
      rw [he,he,he,sub_zero,sub_zero]
  have he (x y : H) : W x y 1 = Function.update v i (x+y) := by
    funext j;simp [W,Function.update_apply]
  have ht := vanishes hf h h' (by simp) 1
  simpa only [f,he,add_zero,zero_add,sub_eq_zero,sub_eq_iff_eq_add,add_comm] using ht

variable [NormedSpace ℝ H]
lemma alternating {g : (Fin k → H) → ℂ} (hd : Differentiable ℂ g)
    (hh : ∀ v (t : ℂ), g (t • v) = t^k * g v)
    (hz : ∀ i v, v i = 0 → g v = 0)
    (ha : ∀ v i j, v i = v j → i ≠ j → g v = 0) :
    ∃ A : H [⋀^Fin k]→L[ℝ] ℂ, ∀ v, A v = g v := by
  have hadd := add_slot hd hh hz
  have hs (v : Fin k → H) (i : Fin k) (c : ℝ) (x : H) :
      g (Function.update v i (c • x)) = c • g (Function.update v i x) := by
    let L := AddMonoidHom.mk' (fun x => g (Function.update v i x)) (hadd v i)
    have hc : Continuous L := hd.continuous.comp ((continuous_update (A := fun _ : Fin k => H) i).comp
      ((continuous_const (y := v)).prodMk continuous_id))
    exact map_smul (L.toRealLinearMap hc) c x
  let M : MultilinearMap ℝ (fun _ : Fin k => H) ℂ :=
    { toFun := g
      map_update_add' := @fun dec => by rw [Subsingleton.elim dec (instDecidableEqFin k)];exact hadd
      map_update_smul' := @fun dec => by rw [Subsingleton.elim dec (instDecidableEqFin k)];exact hs }
  exact ⟨⟨⟨M,hd.continuous⟩,ha⟩,fun _ => rfl⟩


lemma coeff_poly (B : Mat N) (p : ℕ) : chernPolynomial p B =
    (1 + (Polynomial.X : Polynomial ℂ) • B.map Polynomial.C).det.coeff p := by
  have hK : (1 + Matrix.of (fun i j => PowerSeries.C (B i j) * PowerSeries.X) :
      Matrix (Fin N) (Fin N) (PowerSeries ℂ)) =
      (Polynomial.coeToPowerSeries.ringHom (R := ℂ)).mapMatrix
        (1 + (Polynomial.X : Polynomial ℂ) • B.map Polynomial.C) := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.add_apply, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.smul_apply, smul_eq_mul, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_X, Polynomial.coe_C, Matrix.one_apply]
    split_ifs
    · rw [Polynomial.coe_one, mul_comm]
    · rw [Polynomial.coe_zero, mul_comm]
  show PowerSeries.coeff p
    (1 + Matrix.of (fun i j => PowerSeries.C (B i j) * PowerSeries.X) :
      Matrix (Fin N) (Fin N) (PowerSeries ℂ)).det = _
  rw [hK, ← RingHom.map_det, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe]

lemma principal (B : Mat N) (p : ℕ) :
    chernPolynomial p B = ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard p,
      (B.submatrix (Subtype.val : S → Fin N) Subtype.val).det := by
  rw [coeff_poly,Matrix.coeff_det_one_add_X_smul_eq_sum_minors]

lemma scale (B : Mat N) (p : ℕ) (a : ℂ) :
    chernPolynomial p (a • B) = a^p * chernPolynomial p B := by
  rw [principal,principal,Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Matrix.submatrix_smul,Pi.smul_apply,Pi.smul_apply,Matrix.det_smul,Fintype.card_coe,(Finset.mem_powersetCard.mp hS).2]

lemma conjugate (B : Mat N) (p : ℕ) : chernPolynomial p Bᴴ = conj (chernPolynomial p B) := by
  rw [principal,principal,map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Matrix.conjTranspose_submatrix,Matrix.det_conjTranspose]
  rfl

lemma cyclic (A B : Mat N) (p : ℕ) : chernPolynomial p (A*B) = chernPolynomial p (B*A) := by
  rw [coeff_poly,coeff_poly,Matrix.map_mul,Matrix.map_mul,← Matrix.smul_mul,
    Matrix.det_one_add_mul_comm,Matrix.mul_smul]

lemma holo_poly (p : ℕ) {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {B : H → Mat N} (hb : ∀ i j, Differentiable ℂ (fun w => B w i j)) :
    Differentiable ℂ (fun w => chernPolynomial p (B w)) := by
  simp only [principal,Matrix.det_apply',Matrix.submatrix_apply]
  fun_prop


lemma polar_zero {Y : Fin p → Mat N} (i : Fin p) (hi : Y i = 0) :
    (∑ S : Finset (Fin p), (-1 : ℂ) ^ (p - S.card) * chernPolynomial p (∑ j ∈ S, Y j)) = 0 := by
  let s := Finset.univ.erase i
  have he : (Finset.univ : Finset (Finset (Fin p))) = (insert i s).powerset := by
    rw [show insert i s = Finset.univ from Finset.insert_erase (Finset.mem_univ _),Finset.powerset_univ]
  rw [he,Finset.sum_powerset_insert (show i ∉ s from Finset.notMem_erase _ _),← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun S hS => ?_
  have hn : i ∉ S := fun h => (Finset.notMem_erase _ _) (Finset.mem_powerset.mp hS h)
  have hl : S.card < p := by
    have hle := Finset.card_le_univ (insert i S)
    rw [Finset.card_insert_of_notMem hn,Fintype.card_fin] at hle
    omega
  rw [Finset.sum_insert hn,hi,zero_add,Finset.card_insert_of_notMem hn,
    show p-S.card = p-(S.card+1)+1 by omega,pow_succ]
  ring

lemma alt_zero {H : Type} (g : (Fin k → H) → ℂ)
    (v : Fin k → H) (i j : Fin k) (hv : v i = v j) (hij : i ≠ j) :
    ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ).val : ℂ) * g (v ∘ σ) = 0 := by
  let τ := Equiv.swap i j
  have he : v ∘ τ = v := by
    funext l
    by_cases h : l = i
    · subst l;simp [τ,hv]
    by_cases h' : l = j
    · subst l;simp [τ,hv]
    rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne h h']
  have ht : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap hij
  have ht' : τ ≠ 1 := fun h => hij (by simpa [τ,hij] using
    (show i = τ i from (congrArg (fun t : Equiv.Perm (Fin k) => t i) h).symm))
  refine Finset.sum_involution (fun σ _ => τ * σ) ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
  · intro σ _
    have h : v ∘ (τ * σ) = v ∘ σ := by change (v ∘ τ) ∘ σ = _;rw [he]
    rw [h];simp [map_mul,ht]
  · exact fun σ _ _ h => ht' (mul_right_cancel (h.trans (one_mul σ).symm))
  intro σ _
  rw [← mul_assoc,show τ * τ = 1 from Equiv.swap_mul_self i j,one_mul]

lemma slot (i : Fin (2*p)) : ∃ j : Fin p, i = evenSlot j ∨ i = oddSlot j := by
  refine ⟨⟨i.val/2,by omega⟩,?_⟩
  simp only [Fin.ext_iff,evenSlot,oddSlot]
  omega


lemma diff_entry (i j : Fin N) : Differentiable ℂ (fun B : Mat N => B i j) :=
  ((contDiff_apply ℂ ℂ j).comp (contDiff_apply ℂ (E N) i) : ContDiff ℂ 1 (fun B : Mat N => B i j)).differentiable (by simp)

lemma smooth_entry (i j : Fin N) : ContDiff ℝ ∞ (fun B : Mat N => B i j) :=
  (contDiff_apply ℝ ℂ j).comp (contDiff_apply ℝ (E N) i)

lemma eval_smooth {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {f : H → H [⋀^Fin k]→L[ℝ] ℂ} {z : H}
    (hf : ∀ v, ContDiffAt ℝ ∞ (fun x => f x v) z) : ContDiffAt ℝ ∞ f z := by
  let b := Module.finBasis ℝ H
  let T : (H [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℝ] ((Fin k → Fin (finrank ℝ H)) → ℂ) :=
    { toFun := fun g v => g (b ∘ v)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective T := by
    intro g h he
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    exact b.ext_alternating (fun v _ => congrFun he v)
  obtain ⟨S,hS⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have ht : ContDiffAt ℝ ∞ (fun x => T (f x)) z :=
    contDiffAt_pi.mpr (fun v => hf (b ∘ v))
  apply (S.toContinuousLinearMap.contDiff.contDiffAt.comp z ht).congr_of_eventuallyEq
  exact Eventually.of_forall fun x => (LinearMap.congr_fun hS (f x)).symm


set_option maxHeartbeats 600000 in
lemma formula_holo (p : ℕ) (B : Mat N) :
    Differentiable ℂ (fun V : Fin (2*p) → Mat N =>
    (∑ σ : Equiv.Perm (Fin (2*p)), ((Equiv.Perm.sign σ).val : ℂ) *
      ∑ S : Finset (Fin p), (-1 : ℂ) ^ (p - S.card) *
        chernPolynomial p (∑ i ∈ S, (Complex.I / (2 * Real.pi : ℂ)) • (B *
          (V (σ (evenSlot i)) * V (σ (oddSlot i)) - V (σ (oddSlot i)) * V (σ (evenSlot i))) * B))) /
      (2 ^ p * (Nat.factorial p : ℂ))) := by
  have hd (i : Fin (2*p)) (j l : Fin N) :
      Differentiable ℂ (fun V : Fin (2*p) → Mat N => V i j l) :=
    (diff_entry j l).comp (differentiable_apply i)
  simp only [div_eq_mul_inv]
  apply Differentiable.mul_const
  apply Differentiable.fun_sum
  intro σ _
  apply Differentiable.const_mul
  apply Differentiable.fun_sum
  intro S _
  apply Differentiable.const_mul
  apply holo_poly
  intro i j
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.sub_apply]
  fun_prop

lemma smooth_poly (p : ℕ) {B : Mat N → Mat N}
    (hb : ∀ i j, ContDiff ℝ ∞ (fun w => B w i j)) :
    ContDiff ℝ ∞ (fun w => chernPolynomial p (B w)) := by
  simp only [principal,Matrix.det_apply',Matrix.submatrix_apply]
  fun_prop

set_option maxHeartbeats 600000 in
lemma formula_smooth (p : ℕ) (V : Fin (2*p) → Mat N) :
    ContDiff ℝ ∞ (fun B : Mat N =>
    (∑ σ : Equiv.Perm (Fin (2*p)), ((Equiv.Perm.sign σ).val : ℂ) *
      ∑ S : Finset (Fin p), (-1 : ℂ) ^ (p - S.card) *
        chernPolynomial p (∑ i ∈ S, (Complex.I / (2 * Real.pi : ℂ)) • (B *
          (V (σ (evenSlot i)) * V (σ (oddSlot i)) - V (σ (oddSlot i)) * V (σ (evenSlot i))) * B))) /
      (2 ^ p * (Nat.factorial p : ℂ))) := by
  have hd := @smooth_entry N
  apply ContDiff.div_const
  apply ContDiff.sum
  intro σ _
  apply contDiff_const.mul
  apply ContDiff.sum
  intro S _
  apply contDiff_const.mul
  apply smooth_poly
  intro i j
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.sub_apply]
  fun_prop


set_option maxHeartbeats 800000 in
lemma universal (N p : ℕ) :
    ∃ Ω : (Fin N → E N) → (Fin N → E N) [⋀^Fin (2*p)]→L[ℝ] ℂ,
      ContDiff ℝ ∞ Ω ∧ ∀ (B : Mat N) (V : Fin (2*p) → Mat N), Ω B V =
    (∑ σ : Equiv.Perm (Fin (2*p)), ((Equiv.Perm.sign σ).val : ℂ) *
      ∑ S : Finset (Fin p), (-1 : ℂ) ^ (p - S.card) *
        chernPolynomial p (∑ i ∈ S, (Complex.I / (2 * Real.pi : ℂ)) • (B *
          (V (σ (evenSlot i)) * V (σ (oddSlot i)) - V (σ (oddSlot i)) * V (σ (evenSlot i))) * B))) /
      (2 ^ p * (Nat.factorial p : ℂ)) := by
  let c := Complex.I / (2 * Real.pi : ℂ)
  let Y := fun (B : Mat N) (V : Fin (2*p) → Mat N) (i : Fin p) =>
    c • (B * (V (evenSlot i) * V (oddSlot i) - V (oddSlot i) * V (evenSlot i)) * B)
  let f := fun B V => ∑ S : Finset (Fin p), (-1 : ℂ) ^ (p-S.card) *
    chernPolynomial p (∑ i ∈ S,Y B V i)
  let g := fun B V => (∑ σ : Equiv.Perm (Fin (2*p)), ((Equiv.Perm.sign σ).val : ℂ) *
    f B (V ∘ σ)) / (2 ^ p * (Nat.factorial p : ℂ))
  have hh (B : Mat N) (V : Fin (2*p) → Mat N) (t : ℂ) : g B (t • V) = t^(2*p) * g B V := by
    have hY (W : Fin (2*p) → Mat N) (i : Fin p) : Y B (t • W) i = (t^2) • Y B W i := by
      simp only [Y,Pi.smul_apply,Matrix.smul_mul,Matrix.mul_smul,← smul_sub,smul_smul,pow_two]
      rw [mul_comm c]
    have hf (W : Fin (2*p) → Mat N) : f B (t • W) = t^(2*p) * f B W := by
      unfold f
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp only [hY,← Finset.smul_sum,scale,pow_mul]
      ring
    unfold g
    rw [← mul_div_assoc,Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [show (t • V) ∘ σ = t • (V ∘ σ) from rfl,hf,mul_left_comm]
  have hz (B : Mat N) (j : Fin (2*p)) (V : Fin (2*p) → Mat N) (hj : V j = 0) : g B V = 0 := by
    unfold g
    suffices ∀ σ : Equiv.Perm (Fin (2*p)), f B (V ∘ σ) = 0 by simp [this]
    intro σ
    obtain ⟨i,he⟩ := slot (σ.symm j)
    have he' : σ (evenSlot i) = j ∨ σ (oddSlot i) = j :=
      he.imp (fun h => (σ.symm_apply_eq.mp h).symm) (fun h => (σ.symm_apply_eq.mp h).symm)
    apply polar_zero (Y := Y B (V ∘ σ)) i
    rcases he' with h|h <;> simp [Y,h,hj]
  have ha (B : Mat N) (V : Fin (2*p) → Mat N) (i j : Fin (2*p))
      (he : V i = V j) (hne : i ≠ j) : g B V = 0 := by
    unfold g
    rw [alt_zero (f B) V i j he hne,zero_div]
  choose Ω hΩ using fun B => alternating (H := Fin N → E N) (g := g B) (formula_holo p B) (hh B) (hz B) (ha B)
  refine ⟨Ω,contDiff_iff_contDiffAt.mpr fun B => eval_smooth fun V => ?_,hΩ⟩
  change ContDiffAt ℝ ∞ (fun x : Mat N => Ω x V) B
  simp only [hΩ]
  exact (formula_smooth p V).contDiffAt


lemma reflection {P D : Mat N} (h : D * P + P * D = D) :
    (1 - (P+P)) * D = -(D * (1 - (P+P))) := by
  rw [Matrix.sub_mul,Matrix.add_mul,Matrix.mul_sub,Matrix.mul_add,Matrix.mul_one,Matrix.one_mul]
  have hh : P * D = D - D * P := eq_sub_of_add_eq' h
  rw [hh];abel

lemma reflect_coeff {Q A B : Mat N} (hQ : Q * Q = 1) (he : Q * A = B * Q) (p : ℕ) :
    chernPolynomial p A = chernPolynomial p B := by
  calc
    _ = chernPolynomial p (Q * (Q * A)) := by rw [← Matrix.mul_assoc,hQ,Matrix.one_mul]
    _ = chernPolynomial p B := by rw [cyclic,he,Matrix.mul_assoc,hQ,Matrix.mul_one]

lemma reflect_term {Q A B V W : Mat N} (h : Q * A = B * Q)
    (hv : Q * V = -(V * Q)) (hw : Q * W = -(W * Q)) (c : ℂ) :
    Q * (c • (A * (V*W-W*V) * A)) = (c • (B * (V*W-W*V) * B)) * Q := by
  have hc : Q * (V*W-W*V) = (V*W-W*V) * Q := by
    rw [Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc,← Matrix.mul_assoc Q,hv,hw,
      Matrix.neg_mul,Matrix.neg_mul,Matrix.mul_assoc V Q,Matrix.mul_assoc W Q,hv,hw,
      Matrix.mul_neg,Matrix.mul_neg,neg_neg,neg_neg,Matrix.mul_assoc,Matrix.mul_assoc]
  rw [Matrix.mul_smul,Matrix.smul_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,h,
    Matrix.mul_assoc B,hc,Matrix.mul_assoc B,Matrix.mul_assoc _ Q,h]
  simp only [Matrix.mul_assoc]


lemma reflect_base {P D : Mat N} (hp : P*P = P) (hd : D*P+P*D = D) (t : ℝ) :
    let Q := 1 - (P+P)
    Q * Q = 1 ∧ Q * (P + t • D) = (P + (-t) • D) * Q := by
  intro Q
  constructor
  · simp only [Q,Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,
      Matrix.one_mul,Matrix.mul_one,hp]
    abel
  have he : Q * P = P * Q := by simp [Q,Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add]
  have h : Q * D = -(D * Q) := reflection hd
  rw [Matrix.mul_add,Matrix.add_mul,he,Matrix.mul_smul,Matrix.smul_mul,h,neg_smul,smul_neg]

lemma reflect_form {Ω : (Fin N → E N) → (Fin N → E N) [⋀^Fin (2*p)]→L[ℝ] ℂ}
    (hΩ : ∀ (B : Mat N) (V : Fin (2*p) → Mat N), Ω B V =
    (∑ σ : Equiv.Perm (Fin (2*p)), ((Equiv.Perm.sign σ).val : ℂ) *
      ∑ S : Finset (Fin p), (-1 : ℂ) ^ (p - S.card) *
        chernPolynomial p (∑ i ∈ S, (Complex.I / (2 * Real.pi : ℂ)) • (B *
          (V (σ (evenSlot i)) * V (σ (oddSlot i)) - V (σ (oddSlot i)) * V (σ (evenSlot i))) * B))) /
      (2 ^ p * (Nat.factorial p : ℂ))) {A B Q : Mat N} (hq : Q * Q = 1) (h : Q * A = B * Q)
    (V : Fin (2*p) → Mat N) (hv : ∀ i, Q * V i = -(V i * Q)) : Ω A V = Ω B V := by
  rw [hΩ A V,hΩ B V]
  apply congrArg (fun z : ℂ => z / (2 ^ p * (Nat.factorial p : ℂ)))
  refine Finset.sum_congr rfl fun σ _ => ?_
  apply congrArg (fun z : ℂ => ((Equiv.Perm.sign σ).val : ℂ) * z)
  refine Finset.sum_congr rfl fun S _ => ?_
  apply congrArg (fun z : ℂ => (-1 : ℂ) ^ (p - S.card) * z)
  apply reflect_coeff hq
  rw [Matrix.mul_sum,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact reflect_term h (hv (σ (evenSlot i))) (hv (σ (oddSlot i))) (Complex.I / (2 * Real.pi : ℂ))

lemma reflected {Ω : (Fin N → E N) → (Fin N → E N) [⋀^Fin (2*p)]→L[ℝ] ℂ}
    (hΩ : ∀ (B : Mat N) (V : Fin (2*p) → Mat N), Ω B V =
    (∑ σ : Equiv.Perm (Fin (2*p)), ((Equiv.Perm.sign σ).val : ℂ) *
      ∑ S : Finset (Fin p), (-1 : ℂ) ^ (p - S.card) *
        chernPolynomial p (∑ i ∈ S, (Complex.I / (2 * Real.pi : ℂ)) • (B *
          (V (σ (evenSlot i)) * V (σ (oddSlot i)) - V (σ (oddSlot i)) * V (σ (evenSlot i))) * B))) /
      (2 ^ p * (Nat.factorial p : ℂ)))
    {P D : Mat N} (hp : P*P = P) (hd : D*P+P*D = D)
    (V : Fin (2*p) → Mat N) (hv : ∀ i, V i * P + P * V i = V i) (t : ℝ) :
    Ω (P + t • D) V = Ω (P + (-t) • D) V := by
  obtain ⟨hq,h⟩ := reflect_base hp hd t
  exact reflect_form hΩ hq h V (fun i => reflection (hv i))


lemma even_deriv {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {g : H → ℂ}
    {x : H} (hg : DifferentiableAt ℝ g x) (v : H)
    (h : ∀ t : ℝ, g (x + t • v) = g (x + (-t) • v)) :
    fderiv ℝ g x v = 0 := by
  have he : g ∘ (fun t : ℝ => x + t • v) = g ∘ (fun t : ℝ => x + t • (-v)) := by
    funext t
    simp only [Function.comp_apply,smul_neg,← neg_smul,h t]
  have hd (u : H) : HasDerivAt (g ∘ (fun t : ℝ => x + t • u)) (fderiv ℝ g x u) 0 := by
    have hl : HasDerivAt (fun t : ℝ => x + t • u) u 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x
    have hh : DifferentiableAt ℝ g (x + (0:ℝ) • u) := by simpa using hg
    simpa only [zero_smul,add_zero] using hh.hasFDerivAt.comp_hasDerivAt 0 hl
  have ht := hd v
  rw [he] at ht
  have ha := ht.unique (hd (-v))
  rw [map_neg] at ha
  linear_combination ha / 2

lemma closed {Ω : (Fin N → E N) → (Fin N → E N) [⋀^Fin (2*p)]→L[ℝ] ℂ}
    (hΩ : ∀ (B : Mat N) (V : Fin (2*p) → Mat N), Ω B V =
    (∑ σ : Equiv.Perm (Fin (2*p)), ((Equiv.Perm.sign σ).val : ℂ) *
      ∑ S : Finset (Fin p), (-1 : ℂ) ^ (p - S.card) *
        chernPolynomial p (∑ i ∈ S, (Complex.I / (2 * Real.pi : ℂ)) • (B *
          (V (σ (evenSlot i)) * V (σ (oddSlot i)) - V (σ (oddSlot i)) * V (σ (evenSlot i))) * B))) /
      (2 ^ p * (Nat.factorial p : ℂ))) (h : ContDiff ℝ ∞ Ω)
    {P : Mat N} (hp : P * P = P)
    (V : Fin (2*p+1) → Mat N) (hv : ∀ i, V i * P + P * V i = V i) :
    extDeriv Ω P V = 0 := by
  refine (extDeriv_apply (h.differentiable (by simp) P) V).trans ?_
  refine Finset.sum_eq_zero fun i _ => ?_
  have hd : DifferentiableAt ℝ (fun x => Ω x (i.removeNth V)) P :=
    (ContinuousAlternatingMap.apply ℝ (Fin N → E N) ℂ (i.removeNth V)).differentiableAt.comp P
      (h.differentiable (by simp) _)
  have he := even_deriv hd (V i) (reflected hΩ hp (hv i) (i.removeNth V) (fun j => hv (i.succAbove j)))
  exact (congrArg (fun z : ℂ => (-1 : ℤ)^i.val • z) he).trans (smul_zero _)


lemma hermitian_term {P V W : Mat N} (hp : P.IsHermitian) (hv : V.IsHermitian) (hw : W.IsHermitian) :
    ((Complex.I / (2 * Real.pi : ℂ)) • (P * (V*W - W*V) * P)).IsHermitian := by
  rw [Matrix.IsHermitian,Matrix.conjTranspose_smul]
  have he : star (Complex.I / (2 * Real.pi : ℂ)) = -(Complex.I / (2 * Real.pi : ℂ)) := by
    simp [neg_div]
  rw [he,neg_smul,← smul_neg]
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_sub,hp.eq,hv.eq,hw.eq,
    Matrix.mul_assoc,← Matrix.mul_neg]
  rw [Matrix.mul_neg,← Matrix.neg_mul,neg_sub]

lemma hermitian_diff {B : E n → Mat N} {z : E n}
    (hd : ∀ i j, DifferentiableAt ℝ (fun w => B w i j) z)
    (h : ∀ᶠ w in 𝓝 z, (B w).IsHermitian) (u : E n) :
    (Matrix.of fun i j => fderiv ℝ (fun w => B w i j) z u).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  have he : (fun w => B w i j) =ᶠ[𝓝 z] Complex.conjCLE ∘ (fun w => B w j i) :=
    h.mono fun w hw => (hw.apply i j).symm
  simp only [Matrix.of_apply]
  rw [he.fderiv_eq,fderiv_comp z Complex.conjCLE.differentiableAt (hd j i),
    Complex.conjCLE.fderiv]
  rfl

lemma real_chern {A : Atlas n X} {G : Frames k X} {P : X → Mat N}
    (ha : ComplexAtlas A) (hP : Projection A G P) (p : ℕ) (x : X) (v : Fin (2*p) → E n) :
    (chernForm A P p x v).im = 0 := by
  obtain ⟨L,_,hd,_,h⟩ := hP
  have hz := (A x).map_source (ha.1 x)
  have hD := hermitian_diff (B := fun z => P ((A x).symm z)) (z := A x x)
    (fun i j => ((hd x i j).contDiffAt ((A x).open_target.mem_nhds hz)).differentiableAt (by simp))
    (Eventually.of_forall fun _ => (h _).1)
  have hc (a b : E n) : (curvature A P x a b).IsHermitian :=
    hermitian_term (h x).1 (hD a) (hD b)
  apply Complex.conj_eq_iff_im.mp
  unfold chernForm
  simp only [map_div₀,map_mul,map_sum,map_pow,map_natCast,map_ofNat,map_intCast,map_neg,
    map_one,← conjugate,Matrix.conjTranspose_sum,(hc _ _).eq]


lemma smooth_pull {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {Ω : H → H [⋀^Fin k]→L[ℝ] ℂ} (hΩ : ContDiff ℝ ∞ Ω)
    {P : E n → H} {z : E n} (hp : ContDiffAt ℝ ∞ P z) :
    ContDiffAt ℝ ∞ (fun w => (Ω (P w)).compContinuousLinearMap (fderiv ℝ P w)) z := by
  apply FrameOrder.eval_smooth
  intro v
  let b := Module.finBasis ℝ H
  let U : (H [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℝ] ((Fin k → Fin (finrank ℝ H)) → ℂ) :=
    { toFun := fun g v => g (b ∘ v)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective U := by
    intro g h he
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    exact b.ext_alternating (fun v _ => congrFun he v)
  have : FiniteDimensional ℝ (H [⋀^Fin k]→L[ℝ] ℂ) := FiniteDimensional.of_injective U hi
  let T := ContinuousAlternatingMap.apply ℝ H ℂ (ι := Fin k)
  have ht : ContDiff ℝ ∞ T := by
    apply contDiff_clm_apply_iff.mpr
    intro f
    exact f.toContinuousMultilinearMap.contDiff
  have hD : ContDiffAt ℝ ∞ (fun w i => fderiv ℝ P w (v i)) z :=
    contDiffAt_pi.mpr (fun _ => (hp.fderiv_right (by simp)).clm_apply contDiffAt_const)
  exact (ht.contDiffAt.comp z hD).clm_apply (hΩ.contDiffAt.comp z hp)

lemma tangent_projection {B : E n → Mat N} {z : E n}
    (hd : ∀ i j, DifferentiableAt ℝ (fun w => B w i j) z)
    (h : ∀ w, B w * B w = B w) (u : E n) :
    let V := Matrix.of fun i j => fderiv ℝ (fun w => B w i j) z u
    V * B z + B z * V = V := by
  have he := FirstChern.dMul (L := B) (M := B) hd hd u
  simp only [h] at he
  rw [add_comm] at he
  exact he.symm

lemma jacobian {B : E n → Mat N} {z : E n}
    (hd : ∀ i j, DifferentiableAt ℝ (fun w => B w i j) z) (u : E n) :
    fderiv ℝ (fun w => (B w : Fin N → E N)) z u =
      (Matrix.of fun i j => fderiv ℝ (fun w => B w i j) z u : Mat N) := by
  have hi (i : Fin N) : DifferentiableAt ℝ (fun w j => B w i j) z := differentiableAt_pi.mpr (hd i)
  change fderiv ℝ (fun w i j => B w i j) z u = _
  rw [fderiv_pi hi]
  funext i j
  simp only [ContinuousLinearMap.pi_apply,fderiv_pi (hd i)]
  rfl


lemma chart_pull {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {Ω : H → H [⋀^Fin k]→L[ℝ] ℂ} (hΩ : ContDiff ℝ ∞ Ω)
    {A : Atlas n X} (ha : ComplexAtlas A) (P : X → H)
    (hp : ∀ i z, z ∈ (A i).target → ContDiffAt ℝ ∞ (fun w => P ((A i).symm w)) z) :
    SmoothForm A (fun i z => (Ω (P ((A i).symm z))).compContinuousLinearMap
      (fderiv ℝ (fun w => P ((A i).symm w)) z)) := by
  refine ⟨fun i z hz => (smooth_pull hΩ (hp i z hz)).contDiffWithinAt,?_⟩
  intro i j x hi hj
  let R := fun i w => P ((A i).symm w)
  let T := fun z => A j ((A i).symm z)
  have he : T (A i x) = A j x := by simp only [T,(A i).left_inv hi]
  have hc : R i =ᶠ[𝓝 (A i x)] R j ∘ T := by
    have h : ∀ᶠ z in 𝓝 (A i x), (A i).symm z ∈ (A j).source := by
      apply ((A i).continuousAt_symm ((A i).map_source hi)).eventually
      rw [(A i).left_inv hi]
      exact (A j).open_source.eventually_mem hj
    filter_upwards [h] with z hz
    simp only [T,R,Function.comp_apply,(A j).left_inv hz]
  have hd : DifferentiableAt ℝ (R j) (T (A i x)) := by
    rw [he]
    exact (hp j _ ((A j).map_source hj)).differentiableAt (by simp)
  change (Ω _).compContinuousLinearMap (fderiv ℝ (R i) (A i x)) =
    ((Ω _).compContinuousLinearMap (fderiv ℝ (R j) (A j x))).compContinuousLinearMap (fderiv ℝ T (A i x))
  rw [hc.fderiv_eq,fderiv_comp (A i x) hd ((ha.2 i j x hi hj).restrictScalars ℝ),he,
    (A i).left_inv hi,(A j).left_inv hj]
  rfl

set_option maxHeartbeats 700000 in
theorem smooth_closed_real {A : Atlas n X} {G : Frames k X} {P : X → Mat N}
    (ha : ComplexAtlas A) (hP : Projection A G P) (p : ℕ) :
    ∃ f : Form n (2*p) X, SmoothForm A f ∧
      (∀ x v, f x (A x x) v = chernForm A P p x v) ∧
      (∀ x, extDeriv (f x) (A x x) = 0) ∧ ∀ x v, (f x (A x x) v).im = 0 := by
  obtain ⟨Ω,hΩ,he⟩ := universal N p
  have hr := real_chern ha hP p
  obtain ⟨_,_,hd,_,h⟩ := hP
  let B : X → E n → Mat N := fun i w => P ((A i).symm w)
  let R : X → E n → Fin N → E N := fun i w a b => B i w a b
  let f : Form n (2*p) X := fun i w => (Ω (R i w)).compContinuousLinearMap (fderiv ℝ (R i) w)
  have hs (i : X) (z : E n) (hz : z ∈ (A i).target) : ContDiffAt ℝ ∞ (R i) z :=
    contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun b =>
      (hd i a b).contDiffAt ((A i).open_target.mem_nhds hz)
  have hd' (x : X) (a b : Fin N) : DifferentiableAt ℝ (fun w => B x w a b) (A x x) :=
    ((hd x a b).contDiffAt ((A x).open_target.mem_nhds ((A x).map_source (ha.1 x)))).differentiableAt
      (by simp)
  have hf (x : X) (v : Fin (2*p) → E n) : f x (A x x) v = chernForm A P p x v := by
    let D := fun u => Matrix.of fun i j => fderiv ℝ (fun z => B x z i j) (A x x) u
    have eq : fderiv ℝ (R x) (A x x) ∘ v = D ∘ v :=
      funext fun i => jacobian (B := B x) (hd' x) (v i)
    have hB : R x (A x x) = P x := by simp only [R,B,(A x).left_inv (ha.1 x)]
    unfold f
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,eq,hB]
    exact he (P x) (D ∘ v)
  refine ⟨f,chart_pull hΩ ha (fun x i j => P x i j) hs,hf,?_,fun x v => by rw [hf];exact hr x v⟩
  intro x
  unfold f
  rw [extDeriv_pullback (hΩ.differentiable (by simp) _) (hs x _ ((A x).map_source (ha.1 x)))
    LinePositive.two_le]
  ext v
  apply closed he hΩ (h ((A x).symm (A x x))).2.1
  intro i
  have hD := jacobian (B := B x) (hd' x) (v i)
  have hh : (fderiv ℝ (R x) (A x x) (v i) : Mat N) = Matrix.of fun a b =>
      fderiv ℝ (fun z => B x z a b) (A x x) (v i) := hD
  exact (congrArg (fun M : Mat N => M * B x (A x x) + B x (A x x) * M) hh).trans (by
    exact (tangent_projection (B := B x) (hd' x) (fun z => (h _).2.1) (v i)).trans hh.symm)


end ChernClosed
end

/- Infinitesimal circle invariance follows from evenness. -/
open OMA.S_mo_245543
open Set Filter Topology Module
open scoped ContDiff Matrix ComplexConjugate
noncomputable section
namespace ChernClosed
variable {n N p k : ℕ} {X : Type} [TopologicalSpace X]
open scoped Matrix.Norms.Elementwise

lemma even_type (f : E n [⋀^Fin k]→L[ℝ] ℂ) (v : Fin k → E n)
    (h : ∀ t : ℝ, f (v + t • Complex.I • v) = f (v + (-t) • Complex.I • v)) :
    (∑ i, f (Function.update v i (Complex.I • v i))) = 0 := by
  have he := even_deriv (f.toContinuousMultilinearMap.hasFDerivAt v).differentiableAt
    (Complex.I • v) h
  rw [(f.toContinuousMultilinearMap.hasFDerivAt v).fderiv,
    ContinuousMultilinearMap.linearDeriv_apply] at he
  exact he

lemma top_type (f : E n [⋀^Fin (2*n)]→L[ℝ] ℂ) (v : Fin (2*n) → E n) :
    (∑ i, f (Function.update v i (Complex.I • v i))) = 0 := by
  apply even_type
  intro t
  obtain ⟨b,_,_⟩ := FrameOrder.paired n
  let L := fun s : ℝ => (1 + s * Complex.I : ℂ) • (LinearMap.id : E n →ₗ[ℂ] E n)
  have he (s : ℝ) : v + s • Complex.I • v = (L s).restrictScalars ℝ ∘ v := by
    funext i
    change v i + s • Complex.I • v i = (1 + s * Complex.I : ℂ) • v i
    rw [add_smul,one_smul,mul_smul,Complex.coe_smul]
  have hdet : LinearMap.det ((L t).restrictScalars ℝ) = LinearMap.det ((L (-t)).restrictScalars ℝ) := by
    rw [LinearMap.det_restrictScalars,LinearMap.det_restrictScalars,Algebra.norm_complex_eq]
    change Complex.normSq (LinearMap.det (L t)) = Complex.normSq (LinearMap.det (L (-t)))
    simp only [L,LinearMap.det_smul,LinearMap.det_id,mul_one]
    have h : (1 + (-t:ℝ) * Complex.I : ℂ) = conj (1 + t * Complex.I : ℂ) := by simp
    rw [h,← map_pow,Complex.normSq_conj]
  have ha (a : ℂ →ₗ[ℝ] ℝ) : a (f (v + t • Complex.I • v)) =
      a (f (v + (-t) • Complex.I • v)) := by
    let g := a.compAlternatingMap f.toAlternatingMap
    change g _ = g _
    rw [he,he,AlternatingMap.eq_smul_basis_det b g,AlternatingMap.smul_apply,AlternatingMap.smul_apply,
      b.det_comp,b.det_comp,hdet]
  exact Complex.ext (ha Complex.reCLM.toLinearMap) (ha Complex.imCLM.toLinearMap)

lemma curvature_expand (A : Atlas n X) (P : X → Mat N) (x : X)
    (a b u v : E n) (t : ℝ) :
    curvature A P x (a + t • u) (b + t • v) =
      curvature A P x a b + t • (curvature A P x a v + curvature A P x u b) +
        t • t • curvature A P x u v := by
  let D := fun w : E n => Matrix.of fun i j =>
    fderiv ℝ (fun z => P ((A x).symm z) i j) (A x x) w
  let c := Complex.I / (2 * Real.pi : ℂ)
  have hd (a u : E n) : D (a+t • u) = D a + t • D u := by
    ext i j
    simp only [D,Matrix.of_apply,map_add,map_smul,Matrix.add_apply,Matrix.smul_apply]
  let F := fun a b => c • (P x * (D a * D b - D b * D a) * P x)
  change F (a+t • u) (b+t • v) = F a b + t • (F a v + F u b) + t • t • F u v
  have h (a b u) : F (a+t • u) b = F a b + t • F u b := by
    unfold F
    rw [hd,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
      add_sub_add_comm,← smul_sub,Matrix.mul_add,Matrix.mul_smul,Matrix.add_mul,
      Matrix.smul_mul,smul_add,smul_comm c t]
  have e (a b) : F a b = - F b a := by
    unfold F;rw [← smul_neg,← Matrix.neg_mul,← Matrix.mul_neg,neg_sub]
  have h' (a b v) : F a (b+t • v) = F a b + t • F a v := by
    rw [e,h,neg_add,← e a b,← smul_neg,← e a v]
  rw [h,h',h',smul_add,smul_add]
  abel

lemma pure_type {A : Atlas n X} {P : X → Mat N} {x : X}
    {f : E n [⋀^Fin (2*p)]→L[ℝ] ℂ} (hf : ∀ v, f v = chernForm A P p x v)
    (h : ∀ a b, curvature A P x (Complex.I • a) b + curvature A P x a (Complex.I • b) = 0)
    (v : Fin (2*p) → E n) :
    (∑ i, f (Function.update v i (Complex.I • v i))) = 0 := by
  apply even_type
  intro t
  have he (a b : E n) : curvature A P x (a + t • Complex.I • a) (b + t • Complex.I • b) =
      curvature A P x (a + (-t) • Complex.I • a) (b + (-t) • Complex.I • b) := by
    rw [curvature_expand,curvature_expand,add_comm (curvature A P x a (Complex.I • b)),h]
    simp
  rw [hf,hf]
  simp only [chernForm,Pi.add_apply,Pi.smul_apply,he]

end ChernClosed
end

open OMA.S_mo_245543

/-- A finite Grassmann realization with curvature of type (1,1). -/
def H1 : Prop :=
  ∀ (n r : ℕ), 3 ≤ n → 2 ≤ r →
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
      (A : Atlas n X), ComplexAtlas A → ∀ G : Frames r X, BundleData A G →
      ∃ (d : ℕ) (P : X → Mat d), Projection A G P ∧
        ∀ x a b, curvature A P x (Complex.I • a) b + curvature A P x a (Complex.I • b) = 0

/-- Strict numerical pairing with positive functionals annihilating exact variations. -/
def H2 : Prop :=
  ∀ (n r p : ℕ), 2 ≤ p → p ≤ min n r →
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
      (A : Atlas n X), ComplexAtlas A → (∃ H : Frames 1 X, Ample A H) →
      ∀ G : Frames r X, Ample A G → ∀ (d : ℕ) (P : X → Mat d), Projection A G P →
      (p = n ∨ ∀ x a b, curvature A P x (Complex.I • a) b +
        curvature A P x a (Complex.I • b) = 0) →
      ∀ f : Form n (2*p) X, SmoothForm A f → (∀ x v, f x (A x x) v = chernForm A P p x v) →
        ∀ L : Form n (2*p) X →ₗ[ℝ] ℝ,
          (∃ g, SmoothForm A g ∧ L g ≠ 0) →
          (∀ g, SmoothForm A g → (∀ x, ∀ v : Fin (2*p) → E n,
            LinearIndependent ℂ (fun i : Fin p => v (evenSlot i)) →
            (∀ i : Fin p, v (oddSlot i) = Complex.I • v (evenSlot i)) →
            0 ≤ (g x (A x x) v).re) → 0 ≤ L g) →
          (∀ g, SmoothForm A g →
            Exact A (2*p) (fun x v => g x (A x x) v) →
            (∀ x, extDeriv (g x) (A x x) = 0 ∧
              ∀ v, (g x (A x x) v).im = 0 ∧
                (∑ i, g x (A x x) (Function.update v i (Complex.I • v i))) = 0) →
            L g = 0) → 0 < L f

theorem main : H1 → H2 → type_of% @OMA.S_mo_245543.main := by
  intro h₁ h₂ n r p hp hpr X _ _ _ _ A ha hx G hG
  by_cases h : 2 ≤ p
  · obtain ⟨d,P,hP,hc⟩ : ∃ (d : ℕ) (P : X → Mat d), Projection A G P ∧
        (p = n ∨ ∀ x a b, curvature A P x (Complex.I • a) b +
          curvature A P x a (Complex.I • b) = 0) := by
      by_cases hn : p = n
      · obtain ⟨d,P,hP⟩ := BundleProjection.exists_projection ha hG.1
        exact ⟨d,P,hP,Or.inl hn⟩
      obtain ⟨d,P,hP,hc⟩ := h₁ n r (by omega) (by omega) X A ha G hG.1
      exact ⟨d,P,hP,Or.inr hc⟩
    obtain ⟨f,hf,he,hd,hr⟩ := ChernClosed.smooth_closed_real ha hP p
    have ht (x : X) (v : Fin (2*p) → E n) :
        (∑ i, f x (A x x) (Function.update v i (Complex.I • v i))) = 0 := by
      rcases hc with hn|hh
      · subst p;exact ChernClosed.top_type _ v
      exact ChernClosed.pure_type (he x) (hh x) v
    obtain ⟨w,hw,he',hw'⟩ := (FrameOrder.criterion ha hf
      (fun x => ⟨hd x,fun v => ⟨hr x v,ht x v⟩⟩)).mpr
      (h₂ n r p h hpr X A ha hx G hG d P hP hc f hf he)
    refine ⟨d,P,w,hP,hw,?_,hw'⟩
    simpa only [he] using he'
  have hp' : p = 1 := by omega
  subst p
  exact Veronese.first_chern ha hG (by omega)

end OMA.R_mo_245543_R2
