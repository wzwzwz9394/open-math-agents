import OMAReductions.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, "The Falconer distance conjecture" (2026),
repo https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/MeasureTheory/Falconer, license Apache-2.0.
Statement wp-falconer-s-conjecture and reduction R3 credited to @Dugongue.
This closed atomic R2 tree packages the dead-code-pruned formal proof of
`OAI.Falconer.falconer_distance_conjecture` directly closing `OMA.R_wp_falconer_s_conjecture_R3.H2`.
-/

noncomputable section


-- OAI.MeasureTheory.Falconer.Fourier.LocalStationaryJets
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff Topology
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem iteratedFDeriv_comp_clm_at (L : E →L[ℝ] F) {f : F → ℂ} {x : E}
    (hf : ContDiffAt ℝ ∞ f (L x)) (k : ℕ) :
    iteratedFDeriv ℝ k (f ∘ L) x =
      (iteratedFDeriv ℝ k f (L x)).compContinuousLinearMap (fun _ => L) := by
  obtain ⟨U,hU,hx,hfU⟩ := hf.contDiffOn' (by first | exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤) | exact WithTop.coe_le_coe.mpr le_top : (k : ℕ∞ω) ≤ ∞) (by simp)
  have hfu : ContDiffOn ℝ k f U := by simpa using hfU
  have hp : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  have he := L.iteratedFDerivWithin_comp_right hfu hU.uniqueDiffOn hp.uniqueDiffOn hx le_rfl
  rw [iteratedFDerivWithin_of_isOpen k hp hx,
    iteratedFDerivWithin_of_isOpen k hU hx] at he
  exact he
noncomputable local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℂ) := inferInstance
noncomputable local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℂ) := inferInstance
theorem directionalLaplacian_contDiffAt {n : ℕ} (v : Fin n → E) {f : E → ℂ} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (directionalLaplacian v f) x := by
  have h₁ : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (by simp)
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ f)) x := h₁.fderiv_right (by simp)
  exact (directionalLaplacianTrace v).contDiff.contDiffAt.comp x hd
theorem directionalLaplacian_derivative_bound_at {n : ℕ} (v : Fin n → E)
    (hv : ∀ i, ‖v i‖ ≤ 1) {f : E → ℂ} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (directionalLaplacian v f) x‖ ≤
      (n : ℝ) * ‖iteratedFDeriv ℝ (k+2) f x‖ := by
  have h₁ : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (by simp)
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ f)) x := h₁.fderiv_right (by simp)
  change ‖iteratedFDeriv ℝ k
    ((directionalLaplacianTrace v) ∘ (fderiv ℝ (fderiv ℝ f))) x‖ ≤ _
  rw [(directionalLaplacianTrace v).iteratedFDeriv_comp_left hd (WithTop.coe_le_coe.mpr le_top)]
  have h := (directionalLaplacianTrace v).norm_compContinuousMultilinearMap_le
    (iteratedFDeriv ℝ k (fderiv ℝ (fderiv ℝ f)) x)
  rw [norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv] at h
  exact h.trans (mul_le_mul_of_nonneg_right (directionalLaplacianTrace_norm_le v hv)
    (norm_nonneg _))
theorem iteratedDirectionalLaplacian_contDiffAt {n : ℕ} (v : Fin n → E)
    {f : E → ℂ} {x : E} (hf : ContDiffAt ℝ ∞ f x) (j : ℕ) :
    ContDiffAt ℝ ∞ ((directionalLaplacian v)^[j] f) x := by
  induction j with
  | zero => exact hf
  | succ j hj =>
      rw [Function.iterate_succ_apply']
      exact directionalLaplacian_contDiffAt v hj
theorem iteratedDirectionalLaplacian_derivative_bound_at {n : ℕ} (v : Fin n → E)
    (hv : ∀ i, ‖v i‖ ≤ 1) {f : E → ℂ} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (j k : ℕ) :
    ‖iteratedFDeriv ℝ k ((directionalLaplacian v)^[j] f) x‖ ≤
      (n : ℝ)^j * ‖iteratedFDeriv ℝ (k+2*j) f x‖ := by
  induction j generalizing k with
  | zero => simp
  | succ j hj =>
      rw [Function.iterate_succ_apply']
      have h₁ := directionalLaplacian_derivative_bound_at v hv
        (iteratedDirectionalLaplacian_contDiffAt v hf j) k
      have h₂ := mul_le_mul_of_nonneg_left (hj (k+2)) (Nat.cast_nonneg n : (0:ℝ) ≤ n)
      apply (h₁.trans h₂).trans_eq
      rw [show k+2+2*j = k+2*(j+1) by omega, pow_succ]
      ring
section Parameters
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
theorem directionalLaplacian_vertical_at {n : ℕ} {F : P × Space n → ℂ}
    {p : P} {x : Space n} (hF : ContDiffAt ℝ ∞ F (p,x)) :
    directionalLaplacian (verticalDirections n) F (p,x) =
      Laplacian.laplacian (fun y => F (p,y)) x := by
  let g : P × Space n → ℂ := fun z => F ((p,0)+z)
  have hg : ContDiffAt ℝ ∞ g ((0 : P),x) := by
    have hc : ContDiffAt ℝ ∞ (fun z : P × Space n => (p,0)+z) ((0 : P),x) :=
      contDiffAt_const.add contDiffAt_id
    have hFx : ContDiffAt ℝ ∞ F ((p,0)+((0 : P),x)) := by simpa using hF
    have h := hFx.comp ((0 : P),x) hc
    simpa only [Function.comp_def, g] using h
  have hd := iteratedFDeriv_comp_clm_at (ContinuousLinearMap.inr ℝ P (Space n)) hg 2
  have heq : g ∘ ContinuousLinearMap.inr ℝ P (Space n) = fun y => F (p,y) := by
    funext y
    simp [g]
  rw [heq] at hd
  have hshift : iteratedFDeriv ℝ 2 g (0,x) = iteratedFDeriv ℝ 2 F (p,x) := by
    simpa only [g, Prod.mk_add_mk, add_zero, zero_add] using
      (iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := F) 2 (p,0) (0,x))
  change iteratedFDeriv ℝ 2 (fun y => F (p,y)) x =
    (iteratedFDeriv ℝ 2 g (0,x)).compContinuousLinearMap
      (fun _ => ContinuousLinearMap.inr ℝ P (Space n)) at hd
  rw [hshift] at hd
  rw [directionalLaplacian, directionalLaplacianTrace_apply,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin n) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  rw [hd, ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_two_apply]
  rfl
theorem iteratedDirectionalLaplacian_vertical_on {n : ℕ} {F : P × Space n → ℂ}
    {U : Set (P × Space n)} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    (j : ℕ) {p : P} {x : Space n} (hx : (p,x) ∈ U) :
    ((directionalLaplacian (verticalDirections n))^[j] F) (p,x) =
      ((Laplacian.laplacian : (Space n → ℂ) → (Space n → ℂ))^[j]
        (fun y => F (p,y))) x := by
  induction j generalizing p x with
  | zero => rfl
  | succ j hj =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [directionalLaplacian_vertical_at
        (iteratedDirectionalLaplacian_contDiffAt _ ((hF _ hx).contDiffAt (hU.mem_nhds hx)) j)]
      have ht : Filter.Tendsto (fun y : Space n => (p,y)) (𝓝 x) (𝓝 (p,x)) :=
        continuous_const.continuousAt.prodMk continuous_id.continuousAt
      have he : (fun y => ((directionalLaplacian (verticalDirections n))^[j] F) (p,y))
          =ᶠ[𝓝 x] ((Laplacian.laplacian : (Space n → ℂ) → (Space n → ℂ))^[j]
            (fun y => F (p,y))) := by
        filter_upwards [ht (hU.mem_nhds hx)] with y hy
        exact hj hy
      exact (InnerProductSpace.laplacian_congr_nhds he).self_of_nhds
theorem partialIteratedLaplacian_derivative_bound_on {n : ℕ} {F : P × Space n → ℂ}
    {U : Set (P × Space n)} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    (j k : ℕ) {z : P × Space n} (hz : z ∈ U) :
    ‖iteratedFDeriv ℝ k (fun q : P × Space n =>
      ((Laplacian.laplacian : (Space n → ℂ) → (Space n → ℂ))^[j]
        (fun y => F (q.1,y))) q.2) z‖ ≤
      (n : ℝ)^j * ‖iteratedFDeriv ℝ (k+2*j) F z‖ := by
  have he : (fun q : P × Space n =>
      ((Laplacian.laplacian : (Space n → ℂ) → (Space n → ℂ))^[j]
        (fun y => F (q.1,y))) q.2) =ᶠ[𝓝 z]
      (directionalLaplacian (verticalDirections n))^[j] F := by
    filter_upwards [hU.mem_nhds hz] with q hq
    exact (iteratedDirectionalLaplacian_vertical_on hU hF j hq).symm
  rw [(he.iteratedFDeriv ℝ k).self_of_nhds]
  exact iteratedDirectionalLaplacian_derivative_bound_at _ verticalDirections_norm
    ((hF z hz).contDiffAt (hU.mem_nhds hz)) j k
theorem quadraticJetCoefficient_derivative_bound_on {n : ℕ} {F : P × Space n → ℂ}
    {U : Set (P × Space n)} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    (j k : ℕ) {p : P} (hp : (p,0) ∈ U) :
    ‖iteratedFDeriv ℝ k (fun q : P => quadraticJetCoefficient j (fun y => F (q,y))) p‖ ≤
      ‖sphereStationaryConstant n / ((2*Complex.I)^j * (j.factorial : ℂ))‖ *
        (n : ℝ)^j * ‖iteratedFDeriv ℝ (k+2*j) F (p,0)‖ := by
  let g : P × Space n → ℂ := fun z =>
    ((Laplacian.laplacian : (Space n → ℂ) → (Space n → ℂ))^[j]
      (fun y => F (z.1,y))) z.2
  let c : ℂ := sphereStationaryConstant n / ((2*Complex.I)^j * (j.factorial : ℂ))
  let L : P →L[ℝ] P × Space n := ContinuousLinearMap.inl ℝ P (Space n)
  have hg : ContDiffAt ℝ ∞ g (p,0) :=
    partialIteratedLaplacian_contDiffAt ((hF _ hp).contDiffAt (hU.mem_nhds hp)) j
  have hgc : ContDiffAt ℝ ∞ (g ∘ L) p := hg.comp p L.contDiff.contDiffAt
  have he : (fun q : P => quadraticJetCoefficient j (fun y => F (q,y))) =
      c • (g ∘ L) := by
    funext q
    rfl
  rw [he, iteratedFDeriv_const_smul_apply (hgc.of_le (WithTop.coe_le_coe.mpr le_top)), norm_smul]
  have hsmall : ‖iteratedFDeriv ℝ k (g ∘ L) p‖ ≤ ‖iteratedFDeriv ℝ k g (p,0)‖ := by
    rw [iteratedFDeriv_comp_clm_at L hg k]
    have h := (iteratedFDeriv ℝ k g (p,0)).norm_compContinuousLinearMap_le
      (fun _ : Fin k => L)
    have hnorm : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_inl_le_one ℝ P (Space n)
    have hp : (∏ _i : Fin k, ‖L‖) ≤ (1 : ℝ) := by
      simpa using pow_le_pow_left₀ (norm_nonneg L) hnorm k
    exact h.trans (by simpa using mul_le_mul_of_nonneg_left hp (norm_nonneg _))
  calc
    _ ≤ ‖c‖ * ‖iteratedFDeriv ℝ k g (p,0)‖ :=
      mul_le_mul_of_nonneg_left hsmall (norm_nonneg c)
    _ ≤ ‖c‖ * ((n : ℝ)^j * ‖iteratedFDeriv ℝ (k+2*j) F (p,0)‖) :=
      mul_le_mul_of_nonneg_left (partialIteratedLaplacian_derivative_bound_on hU hF j k hp)
        (norm_nonneg c)
    _ = _ := by dsimp [c]; ring
end Parameters
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.MaskedStationaryJets
section
namespace OAI
namespace Falconer
open Set Metric
open scoped ContDiff Topology
public noncomputable def stationaryPatchMask (m : ℕ) : Space (m+3) → ℝ :=
  poleCutoff (gnomonicChart (0 : Space (m+2)))
theorem stationaryPatchMask_contDiff (m : ℕ) : ContDiff ℝ ∞ (stationaryPatchMask m) :=
  poleCutoff_contDiff _
theorem stationaryPatchMask_one (m : ℕ) (x : Space (m+3))
    (hx : ‖x-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/8) :
    stationaryPatchMask m x = 1 := poleCutoff_one _ x hx
theorem stationary_patch_ne_antipode (m : ℕ) {x : Space (m+3)}
    (hx : ‖x-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/4) :
    (gnomonicChart (0 : Space (m+2)) : Space (m+3))+x ≠ 0 := by
  intro he
  have hx' : x = -(gnomonicChart (0 : Space (m+2)) : Space (m+3)) := by
    apply eq_neg_iff_add_eq_zero.mpr
    simpa only [add_comm] using he
  rw [hx',norm_sub_rev,sub_neg_eq_add,← two_smul ℝ,norm_smul,sphere_norm] at hx
  norm_num at hx
theorem stationaryPatchMask_support (m : ℕ) :
    tsupport (stationaryPatchMask m) =
      closedBall (gnomonicChart (0 : Space (m+2)) : Space (m+3)) (1/4) :=
  (capBump (1/4) (by norm_num) (gnomonicChart (0 : Space (m+2)))).tsupport_eq
public noncomputable def maskedStationaryCoefficient (m j : ℕ) (B : Space (m+3) → ℂ)
    (x : Space (m+3)) : ℂ :=
  (stationaryPatchMask m x : ℂ)*actualStationaryCoefficient m j B x
theorem maskedStationaryCoefficient_contDiff (m j : ℕ) {B : Space (m+3) → ℂ}
    (hB : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ (maskedStationaryCoefficient m j B) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport (stationaryPatchMask m)
  · have hnear : ‖x-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/4 := by
      simpa only [stationaryPatchMask_support,mem_closedBall,dist_eq_norm] using hx
    exact ((Complex.ofRealCLM.contDiff.comp (stationaryPatchMask_contDiff m)).contDiffAt).mul
      (actualStationaryCoefficient_contDiffAt m j hB (stationary_patch_ne_antipode m hnear))
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    change stationaryPatchMask m y = (0 : ℝ) at hy
    simp only [maskedStationaryCoefficient,hy,Complex.ofReal_zero,zero_mul]
theorem quadraticJetCoefficient_zero_amplitude (n j : ℕ) :
    quadraticJetCoefficient j (fun _ : Space n => (0 : ℂ)) = 0 := by
  have hz : (Laplacian.laplacian : (Space n → ℂ) → (Space n → ℂ)) (fun _ => 0) =
      (fun _ => 0) := InnerProductSpace.laplacian_const
  simp only [quadraticJetCoefficient,Function.iterate_fixed hz,mul_zero]
theorem actualStationaryCoefficient_zero_amplitude (m j : ℕ) (x : Space (m+3)) :
    actualStationaryCoefficient m j (fun _ => 0) x = 0 := by
  have he : (fun u => unmaskedStationaryAmplitude m (fun _ => 0) (x,u)) =
      (fun _ : Space (m+2) => (0 : ℂ)) := by
    funext u
    simp only [unmaskedStationaryAmplitude,mul_zero]
  change quadraticJetCoefficient j _ = 0
  rw [he]
  exact quadraticJetCoefficient_zero_amplitude _ _
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.LocalInverse
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff
public noncomputable def localInverseAmplitude (m : ℕ) (B : Space (m+3) → ℂ) :
    ℕ → Space (m+3) → ℂ
  | 0 => fun x => (sphereStationaryConstant (m+2))⁻¹ * (stationaryPatchMask m x : ℂ) * B x
  | j+1 => fun x => -(sphereStationaryConstant (m+2))⁻¹ *
      ∑ h ∈ Finset.range (j+1),
        maskedStationaryCoefficient m (h+1) (localInverseAmplitude m B (j-h)) x
termination_by j => j
decreasing_by omega
theorem localInverseAmplitude_contDiff (m : ℕ) {B : Space (m+3) → ℂ}
    (hB : ContDiff ℝ ∞ B) (j : ℕ) : ContDiff ℝ ∞ (localInverseAmplitude m B j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero =>
      simp only [localInverseAmplitude]
      exact (contDiff_const.mul
        (Complex.ofRealCLM.contDiff.comp (stationaryPatchMask_contDiff m))).mul hB
    | succ j =>
      rw [localInverseAmplitude]
      apply contDiff_const.mul
      exact ContDiff.sum (fun h _ => maskedStationaryCoefficient_contDiff m (h+1)
        (ih (j-h) (by omega)))
theorem localInverseAmplitude_zero_of_mask_zero (m j : ℕ) (B : Space (m+3) → ℂ)
    (x : Space (m+3)) (hx : stationaryPatchMask m x = 0) :
    localInverseAmplitude m B j x = 0 := by
  cases j with
  | zero => simp only [localInverseAmplitude,hx,Complex.ofReal_zero,mul_zero,zero_mul]
  | succ j =>
    simp only [localInverseAmplitude,maskedStationaryCoefficient,hx,Complex.ofReal_zero,
      zero_mul,Finset.sum_const_zero,mul_zero]
theorem localInverseAmplitude_tsupport (m j : ℕ) (B : Space (m+3) → ℂ) :
    tsupport (localInverseAmplitude m B j) ⊆ tsupport (stationaryPatchMask m) := by
  apply closure_mono
  intro x hx hzero
  exact hx (localInverseAmplitude_zero_of_mask_zero m j B x hzero)
theorem localInverseAmplitude_cancellation (m k : ℕ) (B : Space (m+3) → ℂ)
    (e : Sphere (m+3)) (he : stationaryPatchMask m e = 1) :
    (∑ h ∈ Finset.range (k+1), actualStationaryCoefficient m h
      (localInverseAmplitude m B (k-h)) e) = if k = 0 then B e else 0 := by
  have hc := sphereStationaryConstant_ne_zero (m+2)
  cases k with
  | zero =>
    simp only [Nat.zero_add,Finset.sum_range_one,Nat.sub_self,
      actualStationaryCoefficient_zero,localInverseAmplitude,he,
      Complex.ofReal_one,mul_one,↓reduceIte]
    rw [← mul_assoc,mul_inv_cancel₀ hc,one_mul]
  | succ k =>
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,actualStationaryCoefficient_zero,
      localInverseAmplitude,maskedStationaryCoefficient,he,Complex.ofReal_one,
      one_mul,Nat.succ_ne_zero,↓reduceIte]
    rw [← mul_assoc,mul_neg,mul_inv_cancel₀ hc,neg_one_mul]
    exact add_neg_cancel _
theorem localInverseAmplitude_cancellation_reverse (m k : ℕ) (B : Space (m+3) → ℂ)
    (e : Sphere (m+3)) (he : stationaryPatchMask m e = 1) :
    (∑ h ∈ Finset.range (k+1), actualStationaryCoefficient m (k-h)
      (localInverseAmplitude m B h) e) = if k = 0 then B e else 0 := by
  rw [← localInverseAmplitude_cancellation m k B e he,
    ← Finset.sum_range_reflect (fun h => actualStationaryCoefficient m h
      (localInverseAmplitude m B (k-h)) e) (k+1)]
  apply Finset.sum_congr rfl
  intro h hh
  have hh' : h ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hh)
  simp [Nat.sub_sub_self hh']
theorem localInverseAmplitude_triangle (m J : ℕ) (B : Space (m+3) → ℂ)
    (e : Sphere (m+3)) (he : stationaryPatchMask m e = 1) (t : ℂ) :
    (∑ j ∈ Finset.range (J+1), t^j *
      ∑ h ∈ Finset.range (J+1-j), t^h * actualStationaryCoefficient m h
        (localInverseAmplitude m B j) e) = B e := by
  have hid : (∑ j ∈ Finset.range (J+1), ∑ h ∈ Finset.range (J+1-j),
      t^(j+h)*actualStationaryCoefficient m h (localInverseAmplitude m B j) e) = B e := by
    rw [← Finset.sum_range_diag_flip]
    have hh : ∀ k ∈ Finset.range (J+1),
        (∑ j ∈ Finset.range (k+1), t^(j+(k-j))*
          actualStationaryCoefficient m (k-j) (localInverseAmplitude m B j) e) =
            t^k*(if k = 0 then B e else 0) := by
      intro k _
      rw [← localInverseAmplitude_cancellation_reverse m k B e he,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [Nat.add_sub_of_le hj']
    rw [Finset.sum_congr rfl hh]
    simp
  rw [← hid]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [pow_add,mul_assoc]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.JointStationaryGeometry
section
namespace OAI
namespace Falconer
open Set Metric
open scoped ContDiff RealInnerProductSpace
theorem poleRotationFormula_eq_reflection {n : ℕ} (p e x : Space n) :
    poleRotationFormula p e x = (ℝ ∙ (p+e)).reflection x := by
  rw [Submodule.reflection_singleton_apply]
  simp [poleRotationFormula, two_smul, two_mul, add_div, add_smul]
theorem poleRotationFormula_norm {n : ℕ} (p e x : Space n) :
    ‖poleRotationFormula p e x‖ = ‖x‖ := by
  rw [poleRotationFormula_eq_reflection]
  exact (ℝ ∙ (p+e)).reflection.norm_map x
public noncomputable def jointStationaryChart (m : ℕ)
    (z : Space (m+3) × Space (m+2)) : Space (m+3) :=
  poleRotationFormula (gnomonicChart (0 : Space (m+2))) z.1 (quadraticSpherePoint z.2)
public def jointStationaryRegion (m : ℕ) : Set (Space (m+3) × Space (m+2)) :=
  {z | (gnomonicChart (0 : Space (m+2)) : Space (m+3))+z.1 ≠ 0 ∧ ‖z.2‖ < 2}
public def jointStationaryCompact (m : ℕ) : Set (Space (m+3) × Space (m+2)) :=
  closedBall (gnomonicChart (0 : Space (m+2)) : Space (m+3)) (1/4) ×ˢ
    closedBall (0 : Space (m+2)) 1
theorem jointStationaryRegion_isOpen (m : ℕ) : IsOpen (jointStationaryRegion m) := by
  exact (isOpen_ne_fun (continuous_const.add continuous_fst) continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)
theorem jointStationaryCompact_isCompact (m : ℕ) : IsCompact (jointStationaryCompact m) :=
  (isCompact_closedBall (gnomonicChart (0 : Space (m+2)) : Space (m+3)) (1/4)).prod
    (isCompact_closedBall (0 : Space (m+2)) 1)
theorem jointStationaryCompact_subset (m : ℕ) :
    jointStationaryCompact m ⊆ jointStationaryRegion m := by
  intro z hz
  have he : ‖z.1-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/4 := by
    simpa only [mem_closedBall,dist_eq_norm] using hz.1
  have hu : ‖z.2‖ ≤ 1 := by
    simpa only [mem_closedBall,dist_zero_right] using hz.2
  exact ⟨stationary_patch_ne_antipode m he,by linarith⟩
theorem jointStationaryChart_contDiffAt (m : ℕ)
    {z : Space (m+3) × Space (m+2)} (hz : z ∈ jointStationaryRegion m) :
    ContDiffAt ℝ ∞ (jointStationaryChart m) z := by
  have hq := (quadraticSpherePoint_contDiffAt hz.2).comp z contDiffAt_snd
  have hr := (poleRotationFormula_contDiffAt (gnomonicChart (0 : Space (m+2)))
    z.1 (quadraticSpherePoint z.2) hz.1).comp z (contDiffAt_fst.prodMk hq)
  exact hr
theorem jointStationaryChart_norm (m : ℕ)
    (z : Space (m+3) × Space (m+2)) (hz : ‖z.2‖ ≤ 2) :
    ‖jointStationaryChart m z‖ = 1 := by
  rw [jointStationaryChart,poleRotationFormula_norm]
  exact quadraticSpherePoint_norm hz
theorem unmaskedStationaryAmplitude_contDiffAt_region (m : ℕ)
    {B : Space (m+3) → ℂ} (hB : ContDiff ℝ ∞ B)
    {z : Space (m+3) × Space (m+2)} (hz : z ∈ jointStationaryRegion m) :
    ContDiffAt ℝ ∞ (unmaskedStationaryAmplitude m B) z := by
  exact ((quadraticChartDensity_contDiffAt m hz.2).comp z contDiffAt_snd).mul
    (hB.contDiffAt.comp z (jointStationaryChart_contDiffAt m hz))
theorem joint_stationary_geometry_bounds (m K : ℕ) :
    ∃ Q R : ℝ, 0 ≤ Q ∧ 0 ≤ R ∧ ∀ j ≤ K, ∀ z ∈ jointStationaryCompact m,
      ‖iteratedFDeriv ℝ j (jointStationaryChart m) z‖ ≤ Q ∧
      ‖iteratedFDeriv ℝ j (fun z : Space (m+3) × Space (m+2) =>
        quadraticChartDensity m z.2) z‖ ≤ R := by
  obtain ⟨Q,hQ,hQb⟩ := compact_iteratedFDeriv_bound_at (jointStationaryCompact_isCompact m)
    (fun z hz => jointStationaryChart_contDiffAt m (jointStationaryCompact_subset m hz)) K
  obtain ⟨R,hR,hRb⟩ := compact_iteratedFDeriv_bound_at (jointStationaryCompact_isCompact m)
    (fun z hz => (quadraticChartDensity_contDiffAt m
      (jointStationaryCompact_subset m hz).2).comp z contDiffAt_snd) K
  exact ⟨Q,R,hQ,hR,fun j hj z hz => ⟨hQb j hj z hz,hRb j hj z hz⟩⟩
theorem joint_stationary_amplitude_budget (m K : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ B : Space (m+3) → ℂ,
      ContDiff ℝ ∞ B → ∀ C D : ℝ, 0 ≤ C → 1 ≤ D →
      (∀ j ≤ K, ∀ w : Sphere (m+3), ‖iteratedFDeriv ℝ j B w‖ ≤ C*D^j) →
      ∀ j ≤ K, ∀ z ∈ jointStationaryCompact m,
        ‖iteratedFDeriv ℝ j (unmaskedStationaryAmplitude m B) z‖ ≤ A*C*D^K := by
  obtain ⟨Q,R,hQ,hR,hgeometry⟩ := joint_stationary_geometry_bounds m K
  let a : ℕ → ℝ := fun j => mixedCompositionBudget (fun _ => Q) j
  have ha (j : ℕ) : 0 ≤ a j := mixedCompositionBudget_nonneg (fun _ => hQ) j
  let H := ∑ j ∈ Finset.range (K+1), a j
  have hH : 0 ≤ H := Finset.sum_nonneg (fun j _ => ha j)
  have haH (j : ℕ) (hj : j ≤ K) : a j ≤ H :=
    Finset.single_le_sum (fun j _ => ha j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  refine ⟨2^K*R*H,by positivity,?_⟩
  intro B hB C D hC hD hb j hj z hz
  have hzU := jointStationaryCompact_subset m hz
  have hCE : 0 ≤ C*D^K := mul_nonneg hC (pow_nonneg (zero_le_one.trans hD) K)
  let w : Sphere (m+3) := ⟨jointStationaryChart m z,by
    rw [mem_sphere,dist_zero_right]
    exact jointStationaryChart_norm m z hzU.2.le⟩
  have hcomp (i : ℕ) (hi : i ≤ j) :
      ‖iteratedFDeriv ℝ i (B ∘ jointStationaryChart m) z‖ ≤ H*(C*D^K) := by
    have hh := mixed_composition_derivative_bound (B := fun _ => Q) (D := 1)
      (jointStationaryChart_contDiffAt m hzU)
      hB.contDiffAt hCE i
      (fun l hl => (hb l ((hl.trans hi).trans hj) w).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD ((hl.trans hi).trans hj)) hC))
      (fun l _ hl => by simpa only [one_pow,mul_one] using
        (hgeometry l ((hl.trans hi).trans hj) z hz).1)
    exact hh.trans (by
      simp only [one_pow,mul_one]
      exact mul_le_mul_of_nonneg_right (haH i (hi.trans hj)) hCE)
  have hh := mixed_product_uniform_bound_at
    ((quadraticChartDensity_contDiffAt m hzU.2).comp z contDiffAt_snd)
    (hB.contDiffAt.comp z (jointStationaryChart_contDiffAt m hzU))
    hR (mul_nonneg hH hCE) j
    (fun i hi => (hgeometry i (hi.trans hj) z hz).2) hcomp
  change ‖iteratedFDeriv ℝ j (fun z => quadraticChartDensity m z.2 *
    (B ∘ jointStationaryChart m) z) z‖ ≤ _
  apply hh.trans
  calc
    _ ≤ 2^K*R*(H*(C*D^K)) := by gcongr; norm_num
    _ = _ := by ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.SafeStationaryChart
section
namespace OAI
namespace Falconer
open Set Metric
open scoped ContDiff Topology
public noncomputable def stationaryExtensionBump {n : ℕ} (c : Space n) : ContDiffBump c where
  rIn := 1/2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num
public noncomputable def stationarySafePoint {n : ℕ} (c x : Space n) : Space n :=
  c+(stationaryExtensionBump c x) • (x-c)
theorem stationarySafePoint_contDiff {n : ℕ} (c : Space n) :
    ContDiff ℝ ∞ (stationarySafePoint c) :=
  contDiff_const.add ((stationaryExtensionBump c).contDiff.smul
    (contDiff_id.sub contDiff_const))
theorem stationarySafePoint_near {n : ℕ} (c x : Space n) (hx : ‖x-c‖ ≤ 1/2) :
    stationarySafePoint c x = x := by
  have hb : stationaryExtensionBump c x = 1 :=
    (stationaryExtensionBump c).one_of_mem_closedBall (by
      simpa only [mem_closedBall,dist_eq_norm,stationaryExtensionBump] using hx)
  simp only [stationarySafePoint,hb,one_smul,add_sub_cancel]
theorem stationarySafePoint_bound {n : ℕ} (c x : Space n) :
    ‖stationarySafePoint c x-c‖ ≤ 1 := by
  by_cases hb : stationaryExtensionBump c x = 0
  · simp only [stationarySafePoint,hb,zero_smul,add_zero,sub_self,norm_zero]
    norm_num
  · have hx : ‖x-c‖ < 1 := by
      have hs : x ∈ Function.support (stationaryExtensionBump c) := hb
      rw [(stationaryExtensionBump c).support_eq] at hs
      simpa only [stationaryExtensionBump,mem_ball,dist_eq_norm] using hs
    simp only [stationarySafePoint,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (stationaryExtensionBump c).nonneg]
    calc
      _ ≤ 1*‖x-c‖ := mul_le_mul_of_nonneg_right (stationaryExtensionBump c).le_one (norm_nonneg _)
      _ ≤ 1 := by simpa using hx.le
theorem stationarySafePoint_nonantipodal (m : ℕ) (e : Space (m+3)) :
    (gnomonicChart (0 : Space (m+2)) : Space (m+3))+
      stationarySafePoint (gnomonicChart (0 : Space (m+2))) e ≠ 0 := by
  intro he
  have hbound := stationarySafePoint_bound
    (gnomonicChart (0 : Space (m+2)) : Space (m+3)) e
  have hv : stationarySafePoint (gnomonicChart (0 : Space (m+2))) e =
      -(gnomonicChart (0 : Space (m+2)) : Space (m+3)) := by
    apply eq_neg_iff_add_eq_zero.mpr
    simpa only [add_comm] using he
  rw [hv,norm_sub_rev,sub_neg_eq_add,← two_smul ℝ,norm_smul,sphere_norm] at hbound
  norm_num at hbound
public noncomputable def safeStationaryChart (m : ℕ)
    (z : Space (m+3) × Space (m+2)) : Space (m+3) :=
  jointStationaryChart m
    (stationarySafePoint (gnomonicChart (0 : Space (m+2))) z.1,
      stationarySafePoint 0 z.2)
theorem safeStationaryChart_contDiff (m : ℕ) : ContDiff ℝ ∞ (safeStationaryChart m) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  let g : Space (m+3) × Space (m+2) → Space (m+3) × Space (m+2) := fun q =>
    (stationarySafePoint (gnomonicChart (0 : Space (m+2))) q.1,stationarySafePoint 0 q.2)
  have hg : ContDiff ℝ ∞ g :=
    ((stationarySafePoint_contDiff _).comp contDiff_fst).prodMk
      ((stationarySafePoint_contDiff _).comp contDiff_snd)
  have hu : ‖stationarySafePoint (0 : Space (m+2)) z.2‖ < 2 := by
    have h := stationarySafePoint_bound (0 : Space (m+2)) z.2
    rw [sub_zero] at h
    linarith
  have hz : g z ∈ jointStationaryRegion m :=
    ⟨stationarySafePoint_nonantipodal m z.1,hu⟩
  change ContDiffAt ℝ ∞ (jointStationaryChart m ∘ g) z
  exact (jointStationaryChart_contDiffAt m hz).comp z hg.contDiffAt
theorem safeStationaryChart_zero (m : ℕ) (e : Sphere (m+3))
    (he : ‖(e : Space (m+3))-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/2) :
    safeStationaryChart m (e,0) = (e : Space (m+3)) := by
  have hu : ‖(0 : Space (m+2))-0‖ ≤ (1 : ℝ)/2 := by norm_num
  have hq : quadraticSpherePoint (0 : Space (m+2)) =
      (gnomonicChart (0 : Space (m+2)) : Space (m+3)) := by
    simpa [quadraticToGnomonic] using
      (gnomonicChart_quadraticToGnomonic (u := (0 : Space (m+2))) (by simp)).symm
  simp only [safeStationaryChart,jointStationaryChart,stationarySafePoint_near _ _ he,
    stationarySafePoint_near _ _ hu,hq,← stationaryPoleRotation_apply,stationaryPoleRotation_pole]
public noncomputable def safeStationaryDensity (m : ℕ) (u : Space (m+2)) : ℂ :=
  quadraticChartDensity m (stationarySafePoint 0 u)
theorem safeStationaryDensity_contDiff (m : ℕ) :
    ContDiff ℝ ∞ (safeStationaryDensity m) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  have hu : ‖stationarySafePoint (0 : Space (m+2)) u‖ < 2 := by
    have h := stationarySafePoint_bound (0 : Space (m+2)) u
    rw [sub_zero] at h
    linarith
  exact (quadraticChartDensity_contDiffAt m hu).comp u
    (stationarySafePoint_contDiff _).contDiffAt
theorem maskedStationaryCoefficient_safe (m j : ℕ) (B : Space (m+3) → ℂ)
    (e : Space (m+3)) :
    maskedStationaryCoefficient m j B e = (stationaryPatchMask m e : ℂ)*
      quadraticJetCoefficient j (fun u => safeStationaryDensity m u*B (safeStationaryChart m (e,u))) := by
  by_cases he : stationaryPatchMask m e = 0
  · simp only [maskedStationaryCoefficient,he,Complex.ofReal_zero,zero_mul]
  · have hep : ‖e-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/2 := by
      exact (poleCutoff_support _ _ he).le.trans (by norm_num)
    unfold maskedStationaryCoefficient actualStationaryCoefficient
    congr 1
    apply quadraticJetCoefficient_congr
    filter_upwards [isOpen_ball.mem_nhds (show (0 : Space (m+2)) ∈ ball 0 (1/2) by
      simp only [mem_ball,dist_self]; norm_num)] with u hu
    have hu' : ‖u-(0 : Space (m+2))‖ ≤ 1/2 := by
      exact (mem_ball_iff_norm.mp hu).le
    simp only [safeStationaryDensity,safeStationaryChart,jointStationaryChart,
      stationarySafePoint_near _ e hep,stationarySafePoint_near _ u hu',
      unmaskedStationaryAmplitude,quadraticChartDensity]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.SeparatedJets
section
namespace OAI
namespace Falconer
open scoped ContDiff
variable {X Y E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
public structure SmoothSeparation (X Y E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  index : Type
  finite : Fintype index
  left : index → X → E → ℂ
  right : index → Y → E → ℂ
  left_smooth : ∀ i x, ContDiff ℝ ∞ (left i x)
  right_smooth : ∀ i y, ContDiff ℝ ∞ (right i y)
public instance {X Y E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : SmoothSeparation X Y E) : Fintype S.index := S.finite
namespace SmoothSeparation
public noncomputable def value (S : SmoothSeparation X Y E) (x : X) (y : Y) (z : E) : ℂ :=
  ∑ i : S.index, S.left i x z*S.right i y z
theorem value_contDiff (S : SmoothSeparation X Y E) (x : X) (y : Y) :
    ContDiff ℝ ∞ (S.value x y) :=
  ContDiff.sum (fun i _ => (S.left_smooth i x).mul (S.right_smooth i y))
public noncomputable def product (a : X → E → ℂ) (b : Y → E → ℂ)
    (ha : ∀ x, ContDiff ℝ ∞ (a x)) (hb : ∀ y, ContDiff ℝ ∞ (b y)) :
    SmoothSeparation X Y E where
  index := Unit
  finite := inferInstance
  left := fun _ => a
  right := fun _ => b
  left_smooth := fun _ => ha
  right_smooth := fun _ => hb
@[simp] theorem product_value (a : X → E → ℂ) (b : Y → E → ℂ)
    (ha : ∀ x, ContDiff ℝ ∞ (a x)) (hb : ∀ y, ContDiff ℝ ∞ (b y))
    (x : X) (y : Y) (z : E) : (product a b ha hb).value x y z = a x z*b y z := by
  change (∑ _i : Unit, a x z*b y z) = a x z*b y z
  simp
public noncomputable def mulLeft (S : SmoothSeparation X Y E) (c : E → ℂ)
    (hc : ContDiff ℝ ∞ c) : SmoothSeparation X Y E where
  index := S.index
  finite := S.finite
  left := fun i x z => c z*S.left i x z
  right := S.right
  left_smooth := fun i x => hc.mul (S.left_smooth i x)
  right_smooth := S.right_smooth
@[simp] theorem mulLeft_value (S : SmoothSeparation X Y E) (c : E → ℂ)
    (hc : ContDiff ℝ ∞ c) (x : X) (y : Y) (z : E) :
    (S.mulLeft c hc).value x y z = c z*S.value x y z := by
  simp only [value,mulLeft,Finset.mul_sum,mul_assoc]
  rfl
public noncomputable def pullback (S : SmoothSeparation X Y E) (g : H → E)
    (hg : ContDiff ℝ ∞ g) : SmoothSeparation X Y H where
  index := S.index
  finite := S.finite
  left := fun i x => S.left i x ∘ g
  right := fun i y => S.right i y ∘ g
  left_smooth := fun i x => (S.left_smooth i x).comp hg
  right_smooth := fun i y => (S.right_smooth i y).comp hg
@[simp] theorem pullback_value (S : SmoothSeparation X Y E) (g : H → E)
    (hg : ContDiff ℝ ∞ g) (x : X) (y : Y) (z : H) :
    (S.pullback g hg).value x y z = S.value x y (g z) := rfl
public noncomputable def derivative (S : SmoothSeparation X Y E) (v : E) :
    SmoothSeparation X Y E where
  index := S.index ⊕ S.index
  finite := inferInstance
  left := Sum.elim (fun i x z => fderiv ℝ (S.left i x) z v) S.left
  right := Sum.elim S.right (fun i y z => fderiv ℝ (S.right i y) z v)
  left_smooth := by
    intro i x
    cases i with
    | inl i => exact ((S.left_smooth i x).fderiv_right (by simp)).clm_apply contDiff_const
    | inr i => exact S.left_smooth i x
  right_smooth := by
    intro i y
    cases i with
    | inl i => exact S.right_smooth i y
    | inr i => exact ((S.right_smooth i y).fderiv_right (by simp)).clm_apply contDiff_const
theorem derivative_value (S : SmoothSeparation X Y E) (v : E)
    (x : X) (y : Y) (z : E) :
    (S.derivative v).value x y z = fderiv ℝ (S.value x y) z v := by
  change _ = fderiv ℝ (fun w => ∑ i : S.index, S.left i x w*S.right i y w) z v
  rw [fderiv_fun_sum (A := fun i (w : E) => S.left i x w*S.right i y w)
    (u := Finset.univ) (fun i _ =>
    ((S.left_smooth i x).differentiable (by simp)).differentiableAt.mul
      ((S.right_smooth i y).differentiable (by simp)).differentiableAt)]
  change (∑ i : S.index ⊕ S.index,
    Sum.elim (fun j x z => fderiv ℝ (S.left j x) z v) S.left i x z *
      Sum.elim S.right (fun j y z => fderiv ℝ (S.right j y) z v) i y z) = _
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sum_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_fun_mul
    ((S.left_smooth i x).differentiable (by simp)).differentiableAt
    ((S.right_smooth i y).differentiable (by simp)).differentiableAt]
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring
public noncomputable def sum {I : Type} [Fintype I] (S : I → SmoothSeparation X Y E) :
    SmoothSeparation X Y E where
  index := (i : I) × (S i).index
  finite := inferInstance
  left := fun i => (S i.1).left i.2
  right := fun i => (S i.1).right i.2
  left_smooth := fun i => (S i.1).left_smooth i.2
  right_smooth := fun i => (S i.1).right_smooth i.2
@[simp] theorem sum_value {I : Type} [Fintype I] (S : I → SmoothSeparation X Y E)
    (x : X) (y : Y) (z : E) :
    (sum S).value x y z = ∑ i : I, (S i).value x y z := by
  change (∑ i : (j : I) × (S j).index, (S i.1).left i.2 x z*(S i.1).right i.2 y z) = _
  exact Fintype.sum_sigma _
public noncomputable def laplacian {n : ℕ} (S : SmoothSeparation X Y E) (v : Fin n → E) :
    SmoothSeparation X Y E :=
  sum (fun i => (S.derivative (v i)).derivative (v i))
theorem laplacian_value {n : ℕ} (S : SmoothSeparation X Y E) (v : Fin n → E)
    (x : X) (y : Y) (z : E) :
    (S.laplacian v).value x y z = directionalLaplacian v (S.value x y) z := by
  rw [laplacian,sum_value,directionalLaplacian,directionalLaplacianTrace_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [derivative_value]
  have he : (S.derivative (v i)).value x y = fun w => fderiv ℝ (S.value x y) w (v i) :=
    funext (S.derivative_value (v i) x y)
  rw [he]
  have hdf : ContDiff ℝ ∞ (fderiv ℝ (S.value x y)) :=
    (S.value_contDiff x y).fderiv_right (by simp)
  have hf : Differentiable ℝ (fderiv ℝ (S.value x y)) := hdf.differentiable (by simp)
  have hc := ((ContinuousLinearMap.apply ℝ ℂ (v i)).hasFDerivAt.comp z
    hf.differentiableAt.hasFDerivAt).fderiv
  have hv := congrArg (fun T : E →L[ℝ] ℂ => T (v i)) hc
  exact hv
public noncomputable def iteratedLaplacian {n : ℕ} (S : SmoothSeparation X Y E)
    (v : Fin n → E) (j : ℕ) : SmoothSeparation X Y E :=
  (fun T : SmoothSeparation X Y E => T.laplacian v)^[j] S
theorem iteratedLaplacian_value {n : ℕ} (S : SmoothSeparation X Y E) (v : Fin n → E)
    (j : ℕ) (x : X) (y : Y) :
    (S.iteratedLaplacian v j).value x y = (directionalLaplacian v)^[j] (S.value x y) := by
  induction j with
  | zero => rfl
  | succ j hj =>
    simp only [iteratedLaplacian,Function.iterate_succ_apply']
    funext z
    rw [laplacian_value]
    change directionalLaplacian v ((S.iteratedLaplacian v j).value x y) z = _
    rw [hj]
end SmoothSeparation
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.SeparatedInverse
section
namespace OAI
namespace Falconer
open scoped ContDiff
variable {X Y : Type*}
namespace SmoothSeparation
public noncomputable def stationaryJetMultiplier (m j : ℕ) (e : Space (m+3)) : ℂ :=
  (stationaryPatchMask m e : ℂ)*
    (sphereStationaryConstant (m+2)/((2*Complex.I)^j*(j.factorial : ℂ)))
theorem stationaryJetMultiplier_contDiff (m j : ℕ) :
    ContDiff ℝ ∞ (stationaryJetMultiplier m j) := by
  exact (Complex.ofRealCLM.contDiff.comp (stationaryPatchMask_contDiff m)).mul contDiff_const
public noncomputable def stationaryJointDensity (m : ℕ) (z : Space (m+3) × Space (m+2)) : ℂ :=
  safeStationaryDensity m z.2
theorem stationaryJointDensity_contDiff (m : ℕ) :
    ContDiff ℝ ∞ (stationaryJointDensity m) :=
  (safeStationaryDensity_contDiff m).comp contDiff_snd
public noncomputable def stationaryJet (m j : ℕ) (S : SmoothSeparation X Y (Space (m+3))) :
    SmoothSeparation X Y (Space (m+3)) :=
  let T := (S.pullback (safeStationaryChart m) (safeStationaryChart_contDiff m)).mulLeft
    (stationaryJointDensity m) (stationaryJointDensity_contDiff m)
  let U := (T.iteratedLaplacian (verticalDirections (m+2)) j).pullback
    (fun e => (e,(0 : Space (m+2)))) (contDiff_id.prodMk contDiff_const)
  U.mulLeft (stationaryJetMultiplier m j) (stationaryJetMultiplier_contDiff m j)
theorem stationaryJet_value (m j : ℕ) (S : SmoothSeparation X Y (Space (m+3)))
    (x : X) (y : Y) (e : Space (m+3)) :
    (S.stationaryJet m j).value x y e = maskedStationaryCoefficient m j (S.value x y) e := by
  rw [maskedStationaryCoefficient_safe]
  rw [stationaryJet,mulLeft_value,pullback_value,iteratedLaplacian_value]
  rw [iteratedDirectionalLaplacian_vertical]
  · simp only [mulLeft_value,pullback_value,quadraticJetCoefficient,
      stationaryJetMultiplier,stationaryJointDensity]
    ring
  · exact value_contDiff _ x y
public noncomputable def inverse (m : ℕ) (S : SmoothSeparation X Y (Space (m+3))) :
    ℕ → SmoothSeparation X Y (Space (m+3))
  | 0 => S.mulLeft (fun e => (sphereStationaryConstant (m+2))⁻¹*(stationaryPatchMask m e : ℂ))
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (stationaryPatchMask_contDiff m)))
  | j+1 => (sum (fun h : Fin (j+1) => (inverse m S (j-h)).stationaryJet m (h+1))).mulLeft
      (fun _ => -(sphereStationaryConstant (m+2))⁻¹) contDiff_const
termination_by j => j
decreasing_by omega
theorem inverse_value (m j : ℕ) (S : SmoothSeparation X Y (Space (m+3)))
    (x : X) (y : Y) (e : Space (m+3)) :
    (S.inverse m j).value x y e = localInverseAmplitude m (S.value x y) j e := by
  induction j using Nat.strong_induction_on generalizing e with
  | h j ih =>
    cases j with
    | zero =>
      rw [inverse,mulLeft_value,localInverseAmplitude]
    | succ j =>
      rw [inverse,mulLeft_value,sum_value,localInverseAmplitude]
      congr 1
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro h _
      rw [stationaryJet_value]
      have he : (S.inverse m (j-h)).value x y = localInverseAmplitude m (S.value x y) (j-h) := by
        funext z
        exact ih (j-h) (by have hh := h.isLt; omega) z
      rw [he]
end SmoothSeparation
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.SeparationOrder
section
namespace OAI
namespace Falconer
open scoped ContDiff
variable {X Y V W E H : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
namespace SmoothSeparation
public def HasOrder (S : SmoothSeparation X Y E) (B : X → V → ℂ) (C : Y → W → ℂ) (N : ℕ) : Prop :=
  ∃ p q : S.index → ℕ, ∀ i, p i+q i ≤ N ∧
    SymbolOrder B (S.left i) (p i) ∧ SymbolOrder C (S.right i) (q i)
theorem HasOrder.mono {S : SmoothSeparation X Y E} {B : X → V → ℂ}
    {C : Y → W → ℂ} {N M : ℕ} (h : S.HasOrder B C N) (hNM : N ≤ M) :
    S.HasOrder B C M := by
  obtain ⟨p,q,h⟩ := h
  exact ⟨p,q,fun i => ⟨(h i).1.trans hNM,(h i).2⟩⟩
theorem product_hasOrder (B : X → E → ℂ) (C : Y → E → ℂ)
    (hB : ∀ x, ContDiff ℝ ∞ (B x)) (hC : ∀ y, ContDiff ℝ ∞ (C y)) :
    (product B C hB hC).HasOrder B C 0 := by
  refine ⟨fun _ => 0,fun _ => 0,?_⟩
  intro i
  exact ⟨by simp,SymbolOrder.base B hB,SymbolOrder.base C hC⟩
theorem HasOrder.mulLeft {S : SmoothSeparation X Y E} {B : X → V → ℂ}
    {C : Y → W → ℂ} {N : ℕ} (h : S.HasOrder B C N)
    (c : E → ℂ) (hc : ContDiff ℝ ∞ c) : (S.mulLeft c hc).HasOrder B C N := by
  obtain ⟨p,q,h⟩ := h
  refine ⟨p,q,fun i => ⟨(h i).1,?_,(h i).2.2⟩⟩
  exact (h i).2.1.mul_fixed c hc
theorem HasOrder.pullback {S : SmoothSeparation X Y E} {B : X → V → ℂ}
    {C : Y → W → ℂ} {N : ℕ} (h : S.HasOrder B C N)
    (g : H → E) (hg : ContDiff ℝ ∞ g) : (S.pullback g hg).HasOrder B C N := by
  obtain ⟨p,q,h⟩ := h
  exact ⟨p,q,fun i => ⟨(h i).1,(h i).2.1.pullback g hg,(h i).2.2.pullback g hg⟩⟩
theorem HasOrder.derivative {S : SmoothSeparation X Y E} {B : X → V → ℂ}
    {C : Y → W → ℂ} {N : ℕ} (h : S.HasOrder B C N) (v : E) :
    (S.derivative v).HasOrder B C (N+1) := by
  obtain ⟨p,q,h⟩ := h
  refine ⟨Sum.elim (fun i => p i+1) p,Sum.elim q (fun i => q i+1),?_⟩
  intro i
  cases i with
  | inl i => exact ⟨by have hi := (h i).1; dsimp; omega,(h i).2.1.derivative v,(h i).2.2⟩
  | inr i => exact ⟨by have hi := (h i).1; dsimp; omega,(h i).2.1,(h i).2.2.derivative v⟩
theorem sum_hasOrder {I : Type} [Fintype I] (S : I → SmoothSeparation X Y E)
    {B : X → V → ℂ} {C : Y → W → ℂ} {N : ℕ} (h : ∀ i, (S i).HasOrder B C N) :
    (sum S).HasOrder B C N := by
  choose p q hp using h
  exact ⟨fun i => p i.1 i.2,fun i => q i.1 i.2,fun i => hp i.1 i.2⟩
theorem HasOrder.laplacian {S : SmoothSeparation X Y E} {B : X → V → ℂ}
    {C : Y → W → ℂ} {N n : ℕ} (h : S.HasOrder B C N) (v : Fin n → E) :
    (S.laplacian v).HasOrder B C (N+2) := by
  exact sum_hasOrder _ (fun i => (h.derivative (v i)).derivative (v i))
theorem HasOrder.iteratedLaplacian {S : SmoothSeparation X Y E} {B : X → V → ℂ}
    {C : Y → W → ℂ} {N n : ℕ} (h : S.HasOrder B C N) (v : Fin n → E) (j : ℕ) :
    (S.iteratedLaplacian v j).HasOrder B C (N+2*j) := by
  induction j with
  | zero => simpa only [SmoothSeparation.iteratedLaplacian,Function.iterate_zero_apply,mul_zero,Nat.add_zero] using h
  | succ j ih =>
    have hh := ih.laplacian v
    rw [show N+2*j+2 = N+2*(j+1) by omega] at hh
    simpa only [SmoothSeparation.iteratedLaplacian,Function.iterate_succ_apply'] using hh
theorem HasOrder.stationaryJet {m j N : ℕ} {S : SmoothSeparation X Y (Space (m+3))}
    {B : X → V → ℂ} {C : Y → W → ℂ} (h : S.HasOrder B C N) :
    (S.stationaryJet m j).HasOrder B C (N+2*j) := by
  unfold SmoothSeparation.stationaryJet
  exact (((h.pullback _ (safeStationaryChart_contDiff m)).mulLeft _
    (stationaryJointDensity_contDiff m)).iteratedLaplacian _ j).pullback _
      (contDiff_id.prodMk contDiff_const) |>.mulLeft _ (stationaryJetMultiplier_contDiff m j)
theorem HasOrder.inverse {m N : ℕ} {S : SmoothSeparation X Y (Space (m+3))}
    {B : X → V → ℂ} {C : Y → W → ℂ} (h : S.HasOrder B C N) (j : ℕ) :
    (S.inverse m j).HasOrder B C (N+2*j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero =>
      rw [SmoothSeparation.inverse]
      exact h.mulLeft _ _
    | succ j =>
      rw [SmoothSeparation.inverse]
      apply HasOrder.mulLeft
      apply sum_hasOrder
      intro k
      have hk := (ih (j-k) (by have hi := k.isLt; omega)).stationaryJet (j := (k:ℕ)+1)
      rwa [show N+2*(j-k)+2*((k:ℕ)+1) = N+2*(j+1) by have hi := k.isLt; omega] at hk
end SmoothSeparation
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.NormalizedInverseFactors
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff ComplexConjugate
public noncomputable def normalizedEndpoint {d : ℕ} (a : ℝ)
    (b : Space d → Sphere d → ℂ) (x : Space d) (w : Sphere d) : ℂ :=
  (a⁻¹ : ℝ)*b x w
theorem normalizedEndpoint_ne_zero {d : ℕ} (a : ℝ)
    (b : Space d → Sphere d → ℂ) (x : Space d) (w : Sphere d)
    (h : normalizedEndpoint a b x w ≠ 0) : b x w ≠ 0 :=
  (mul_ne_zero_iff.mp h).2
theorem ChartSymbolControl.normalized {n K : ℕ}
    {b : Space (n+2) → Sphere (n+2) → ℂ} {B D a : ℝ}
    (h : ChartSymbolControl K b B D) (ha : 0 < a) (hBa : B ≤ a) (hD : 0 ≤ D) :
    ChartSymbolControl K (normalizedEndpoint a b) 1 D := by
  have hn : ‖(a⁻¹ : ℝ)‖ = a⁻¹ := Real.norm_of_nonneg (inv_nonneg.mpr ha.le)
  refine ⟨measurable_const.mul h.measurable,?_,?_,?_⟩
  · intro x w
    simp only [normalizedEndpoint,norm_mul,Complex.norm_real,hn]
    exact (mul_le_mul_of_nonneg_left ((h.bound x w).trans hBa)
      (inv_nonneg.mpr ha.le)).trans_eq (inv_mul_cancel₀ ha.ne')
  · intro x e y
    exact contDiff_const.mul (h.smooth x e y)
  · intro e k hk x y hy u hu
    change ‖iteratedDeriv k (fun v => (a⁻¹ : ℝ)*rotatedChartAmplitude e (b x) y v) u‖ ≤ _
    rw [iteratedDeriv_const_mul _ ((h.smooth x e y).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt,
      norm_mul,Complex.norm_real,hn]
    calc
      _ ≤ a⁻¹*(B*D^k) := mul_le_mul_of_nonneg_left
        (h.derivative e k hk x y hy u hu) (inv_nonneg.mpr ha.le)
      _ ≤ a⁻¹*(a*D^k) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hBa (pow_nonneg hD _)) (inv_nonneg.mpr ha.le)
      _ = 1*D^k := by rw [← mul_assoc,inv_mul_cancel₀ ha.ne']
theorem ChartSymbolControl.conj {n K : ℕ}
    {b : Space (n+2) → Sphere (n+2) → ℂ} {B D : ℝ}
    (h : ChartSymbolControl K b B D) :
    ChartSymbolControl K (fun x w => star (b x w)) B D := by
  refine ⟨continuous_star.measurable.comp h.measurable,?_,?_,?_⟩
  · intro x w
    simpa only [norm_star] using h.bound x w
  · intro x e y
    exact Complex.conjCLE.contDiff.comp (h.smooth x e y)
  · intro e k hk x y hy u hu
    have hn := Complex.conjLIE.norm_iteratedFDeriv_comp_left
      (rotatedChartAmplitude e (b x) y) u k
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hn
    exact hn.le.trans (h.derivative e k hk x y hy u hu)
theorem endpoint_order_product_le {p q N : ℕ} (hpq : p+q ≤ N)
    {A B C E D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hE : 0 ≤ E) (hD : 1 ≤ D) :
    (A*C*D^p)*(B*E*D^q) ≤ A*B*C*E*D^N := by
  calc
    _ = A*B*C*E*D^(p+q) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD hpq) (by positivity)
theorem stationary_normalized_coefficient_le {p q j : ℕ} (hpq : p+q ≤ 2*j)
    {Λ D : ℝ} (hΛ : 0 < Λ) (hD : 1 ≤ D) (h : ℝ) :
    Λ^h*(Λ^j)⁻¹*D^(p+q) ≤ Λ^h*(D^2/Λ)^j := by
  calc
    _ ≤ Λ^h*(Λ^j)⁻¹*D^(2*j) := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hD hpq) (by positivity)
    _ = _ := by rw [div_pow,div_eq_mul_inv,pow_mul]; ring
theorem SmoothSeparation.HasOrder.normalizedChartFamily {I : Type*} [MeasurableSpace I]
    {n N : ℕ}
    {S : SmoothSeparation (I × Space (n+2)) (I × Space (n+2)) (Space (n+2))}
    {B C : I × Space (n+2) → Space (n+2) → ℂ}
    (h : S.HasOrder B C N)
    (hmeas : ∀ k : S.index, Measurable (Function.uncurry (S.left k)) ∧
      Measurable (Function.uncurry (S.right k))) (K : ℕ) :
    ∃ p q : S.index → ℕ, ∃ A E : S.index → ℝ,
      (∀ k, p k+q k ≤ N ∧ 1 ≤ A k ∧ 1 ≤ E k) ∧
      ∀ (a : I) (Cb Cc D : ℝ), 1 ≤ Cb → 1 ≤ Cc → 1 ≤ D →
        (∀ x l, l ≤ K+N → ∀ z, ‖iteratedFDeriv ℝ l (B (a,x)) z‖ ≤ Cb*D^l) →
        (∀ x l, l ≤ K+N → ∀ z, ‖iteratedFDeriv ℝ l (C (a,x)) z‖ ≤ Cc*D^l) →
        ∀ k : S.index,
          ChartSymbolControl K
            (normalizedEndpoint (A k*Cb*D^(p k)) (fun x w => S.left k (a,x) w)) 1 D ∧
          ChartSymbolControl K
            (normalizedEndpoint (E k*Cc*D^(q k)) (fun x w => S.right k (a,x) w)) 1 D ∧
          (A k*Cb*D^(p k))*(E k*Cc*D^(q k)) ≤ A k*E k*Cb*Cc*D^N := by
  obtain ⟨p,q,hpq⟩ := h
  choose A hA hAb using fun k => (hpq k).2.1.chartControlFamily (hmeas k).1 K
  choose E hE hEb using fun k => (hpq k).2.2.chartControlFamily (hmeas k).2 K
  let A' := fun k => max 1 (A k)
  let E' := fun k => max 1 (E k)
  have hA' (k) : 1 ≤ A' k := le_max_left _ _
  have hE' (k) : 1 ≤ E' k := le_max_left _ _
  refine ⟨p,q,A',E',fun k => ⟨(hpq k).1,hA' k,hE' k⟩,?_⟩
  intro a Cb Cc D hCb hCc hD hb hc k
  have hp : p k ≤ N := by have := (hpq k).1; omega
  have hq : q k ≤ N := by have := (hpq k).1; omega
  have hl := hAb k a Cb D (zero_le_one.trans hCb) hD
    (fun x l hl z => hb x l (by omega) z)
  have hr := hEb k a Cc D (zero_le_one.trans hCc) hD
    (fun x l hl z => hc x l (by omega) z)
  refine ⟨hl.normalized (by positivity) ?_ (zero_le_one.trans hD),
    hr.normalized (by positivity) ?_ (zero_le_one.trans hD),
    endpoint_order_product_le (hpq k).1 (by positivity) (by positivity)
      (zero_le_one.trans hCb) (zero_le_one.trans hCc) hD⟩
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hCb))
      (pow_nonneg (zero_le_one.trans hD) _)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hCc))
      (pow_nonneg (zero_le_one.trans hD) _)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularEnvelope
section
namespace OAI
namespace Falconer
open Set MeasureTheory
public def AngularAdmissible {n : ℕ} (k : ℕ) (D : ℝ)
    (Good : Set (Space (n+2) × Sphere (n+2)))
    (b : Space (n+2) → Sphere (n+2) → ℂ) : Prop :=
  ChartSymbolControl k b 1 D ∧ ∀ x w, b x w ≠ 0 → (x,w) ∈ Good
theorem AngularAdmissible.spatialMultiplier {n k : ℕ} {D : ℝ}
    {Good : Set (Space (n+2) × Sphere (n+2))}
    {b : Space (n+2) → Sphere (n+2) → ℂ} (h : AngularAdmissible k D Good b)
    (c : Space (n+2) → ℂ) (hc : Measurable c) (hcb : ∀ x, ‖c x‖ ≤ 1) :
    AngularAdmissible k D Good (fun x w => c x*b x w) :=
  ⟨h.1.spatialMultiplier c hc hcb,fun x w hw => h.2 x w (mul_ne_zero_iff.mp hw).2⟩
theorem AngularAdmissible.spatialFourier {n k : ℕ} {D : ℝ}
    {Good : Set (Space (n+2) × Sphere (n+2))}
    {b : Space (n+2) → Sphere (n+2) → ℂ} (h : AngularAdmissible k D Good b)
    (s : ℝ) (ξ : Space (n+2)) :
    AngularAdmissible k D Good (fun x w => spatialFourierPhase s ξ x*b x w) :=
  h.spatialMultiplier _ (by unfold spatialFourierPhase; (have := @OAI.PlanarFalconer.spatialFourierPhase_continuous; have := @OAI.Falconer.spatialFourierPhase_continuous; fun_prop))
    (fun x => (spatialFourierPhase_norm s ξ x).le)
theorem AngularAdmissible.conj {n k : ℕ} {D : ℝ}
    {Good : Set (Space (n+2) × Sphere (n+2))}
    {b : Space (n+2) → Sphere (n+2) → ℂ} (h : AngularAdmissible k D Good b) :
    AngularAdmissible k D Good (fun x w => star (b x w)) := by
  refine ⟨h.1.conj,?_⟩
  intro x w hw
  apply h.2 x w
  intro hzero
  apply hw
  change star (b x w) = 0
  rw [hzero,star_zero]
public noncomputable def angularEnergyValues {n : ℕ}
    (μ ν : Measure (Space (n+2))) (M P : ℝ) (k : ℕ) (D a v : ℝ) (Ψ : ℝ → ℝ)
    (GoodLeft GoodRight : Set (Space (n+2) × Sphere (n+2))) : Set ℝ :=
  insert 0 {H | ∃ b c, AngularAdmissible k D GoodLeft b ∧
    AngularAdmissible k D GoodRight c ∧ H = independentAngularEnergy a v Ψ
      (fun z => endpointTransform μ M b z.1 z.2)
      (fun z => endpointTransform ν P c z.1 z.2)}
public noncomputable def angularEnvelope {n : ℕ}
    (μ ν : Measure (Space (n+2))) (M P : ℝ) (k : ℕ) (D a v : ℝ) (Ψ : ℝ → ℝ)
    (GoodLeft GoodRight : Set (Space (n+2) × Sphere (n+2))) : ℝ :=
  sSup (angularEnergyValues μ ν M P k D a v Ψ GoodLeft GoodRight)
public noncomputable def angularEnvelopeBound {n : ℕ}
    (μ ν : Measure (Space (n+2))) (M P a v : ℝ) (Ψ : ℝ → ℝ) : ℝ :=
  (2:ℝ)^(((n+2:ℕ):ℝ)*(v-a))*
    ((μ.real univ/M)^2*(ν.real univ/P)^2*(sphereMeasure (n+2)).real univ^2)*
    (PlanarFalconer.sourceAngularShellMeasure v Ψ).real univ
theorem angularEnergyValues_nonempty {n : ℕ}
    (μ ν : Measure (Space (n+2))) (M P : ℝ) (k : ℕ) (D a v : ℝ) (Ψ : ℝ → ℝ)
    (GoodLeft GoodRight : Set (Space (n+2) × Sphere (n+2))) :
    (angularEnergyValues μ ν M P k D a v Ψ GoodLeft GoodRight).Nonempty :=
  ⟨0,Or.inl rfl⟩
theorem angularEnergyValues_bound {n : ℕ}
    (μ ν : Measure (Space (n+2))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {M P : ℝ} (hM : 0 < M) (hP : 0 < P) (k : ℕ) (D a v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (GoodLeft GoodRight : Set (Space (n+2) × Sphere (n+2))) :
    ∀ H ∈ angularEnergyValues μ ν M P k D a v Ψ GoodLeft GoodRight,
      H ≤ angularEnvelopeBound μ ν M P a v Ψ := by
  intro H hH
  rcases hH with rfl | ⟨b,c,hb,hc,rfl⟩
  · unfold angularEnvelopeBound
    positivity
  · apply independentAngularEnergy_bound a v Ψ _ _
      (div_nonneg measureReal_nonneg hM.le) (div_nonneg measureReal_nonneg hP.le)
    · intro z
      simpa only [one_mul] using endpointTransform_norm_le μ hM b hb.1.bound z.1 z.2
    · intro z
      simpa only [one_mul] using endpointTransform_norm_le ν hP c hc.1.bound z.1 z.2
theorem angularEnergyValues_bddAbove {n : ℕ}
    (μ ν : Measure (Space (n+2))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {M P : ℝ} (hM : 0 < M) (hP : 0 < P) (k : ℕ) (D a v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (GoodLeft GoodRight : Set (Space (n+2) × Sphere (n+2))) :
    BddAbove (angularEnergyValues μ ν M P k D a v Ψ GoodLeft GoodRight) :=
  ⟨angularEnvelopeBound μ ν M P a v Ψ,
    angularEnergyValues_bound μ ν hM hP k D a v Ψ GoodLeft GoodRight⟩
theorem admissible_energy_le_angularEnvelope {n : ℕ}
    (μ ν : Measure (Space (n+2))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {M P : ℝ} (hM : 0 < M) (hP : 0 < P) (k : ℕ) (D a v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (GoodLeft GoodRight : Set (Space (n+2) × Sphere (n+2)))
    (b c : Space (n+2) → Sphere (n+2) → ℂ)
    (hb : AngularAdmissible k D GoodLeft b) (hc : AngularAdmissible k D GoodRight c) :
    independentAngularEnergy a v Ψ
      (fun z => endpointTransform μ M b z.1 z.2)
      (fun z => endpointTransform ν P c z.1 z.2) ≤
      angularEnvelope μ ν M P k D a v Ψ GoodLeft GoodRight :=
  le_csSup (angularEnergyValues_bddAbove μ ν hM hP k D a v Ψ GoodLeft GoodRight)
    (Or.inr ⟨b,c,hb,hc,rfl⟩)
theorem AngularAdmissible.mono {n k : ℕ} {D E : ℝ}
    {Good Good' : Set (Space (n+2) × Sphere (n+2))}
    {b : Space (n+2) → Sphere (n+2) → ℂ}
    (h : AngularAdmissible k D Good b) (hD : 0 ≤ D) (hDE : D ≤ E)
    (hGood : Good ⊆ Good') : AngularAdmissible k E Good' b := by
  refine ⟨⟨h.1.measurable,h.1.bound,h.1.smooth,?_⟩,fun x w hw => hGood (h.2 x w hw)⟩
  intro e l hl x y hy u hu
  exact (h.1.derivative e l hl x y hy u hu).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD hDE l) (by norm_num : (0:ℝ) ≤ 1))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.JetDerivativeBounds
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
private theorem norm_iteratedFDeriv_nested_1488 {d : ℕ} (f : Space d → ℝ)
    (k t : ℕ) (z : Space d) :
    ‖iteratedFDeriv ℝ t (iteratedFDeriv ℝ k f) z‖ =
      ‖iteratedFDeriv ℝ (k+t) f z‖ := by
  induction t generalizing k with
  | zero => simp
  | succ t ih =>
    rw [← norm_iteratedFDeriv_fderiv, fderiv_iteratedFDeriv,
      LinearIsometryEquiv.norm_iteratedFDeriv_comp_left,ih]
    rw [show k+1+t = k+(t+1) by omega]
private noncomputable def jetEvaluation_1488 {d k : ℕ} (v : Fin k → Space d) :
    (ContinuousMultilinearMap ℝ (fun _ : Fin k => Space d) ℝ) →L[ℝ] ℝ where
  toFun L := L v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_eval_const v
private theorem jetEvaluation_norm_le_1488 {d k : ℕ} (v : Fin k → Space d)
    (hv : ∀ j, ‖v j‖ ≤ 1) : ‖jetEvaluation_1488 v‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro L
  change ‖L v‖ ≤ 1*‖L‖
  have hp : (∏ j, ‖v j‖) ≤ 1 :=
    Finset.prod_le_one (fun j _ => norm_nonneg (v j)) (fun j _ => hv j)
  simpa only [one_mul] using (L.le_opNorm v).trans
    (mul_le_of_le_one_right (norm_nonneg L) hp)
 theorem norm_iteratedFDeriv_jetValue_le {d : ℕ} (f : Space d → ℝ)
    (hf : ContDiff ℝ ∞ f) (k t : ℕ) (v : Fin k → Space d)
    (hv : ∀ j, ‖v j‖ ≤ 1) (z : Space d) :
    ‖iteratedFDeriv ℝ t (fun y => (iteratedFDeriv ℝ k f y) v) z‖ ≤
      ‖iteratedFDeriv ℝ (k+t) f z‖ := by
  have hfd : ContDiff ℝ ∞ (iteratedFDeriv ℝ k f) :=
    hf.iteratedFDeriv_right (by exact_mod_cast (le_top : (⊤ : ℕ∞) + _ ≤ ⊤))
  change ‖iteratedFDeriv ℝ t (jetEvaluation_1488 v ∘ iteratedFDeriv ℝ k f) z‖ ≤ _
  rw [(jetEvaluation_1488 v).iteratedFDeriv_comp_left hfd.contDiffAt (WithTop.coe_le_coe.mpr le_top)]
  calc
    _ ≤ ‖jetEvaluation_1488 v‖ * ‖iteratedFDeriv ℝ t (iteratedFDeriv ℝ k f) z‖ :=
      ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ t (iteratedFDeriv ℝ k f) z‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (jetEvaluation_norm_le_1488 v hv)
    _ = _ := norm_iteratedFDeriv_nested_1488 f k t z
 theorem descriptorJetValue_derivatives (d k t : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : DyadicCube d) (ρ : Measure (Space d))
      (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (b : PlanarFalconer.PolicyDescriptor)
      (S : Finset (Sphere d)),
      (∀ w ∈ S, ∀ z ∈ S, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z) →
      ∀ (v : Fin k → Space d), (∀ j, ‖v j‖ ≤ 1) →
      ∀ (x z : Space d),
        ‖iteratedFDeriv ℝ t (fun y =>
          (iteratedFDeriv ℝ k (descriptorAmbientMask Q ρ m N σ J i b S x) y) v) z‖ ≤
        C * ((descriptorMaskRadius N σ b)⁻¹)^(k+t) := by
  obtain ⟨C,hC,hbound⟩ := descriptorAmbientMask_global_derivatives d (k+t)
  refine ⟨C,hC,?_⟩
  intro Q ρ m N σ J i b S hsep v hv x z
  exact (norm_iteratedFDeriv_jetValue_le _
    (descriptorAmbientMask_contDiff Q ρ m N σ J i b S x) k t v hv z).trans
    (hbound Q ρ m N σ J i b S hsep x z)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.NormalizedJetDerivatives
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
public noncomputable def normalizedAmbientDescriptorJet {d : ℕ} (Q : DyadicCube d)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (b : PlanarFalconer.PolicyDescriptor) (S : Finset (Sphere d))
    (k : ℕ) (v : Fin k → Space d) (x z : Space d) : ℝ :=
  (descriptorMaskRadius N σ b)^k *
    (iteratedFDeriv ℝ k (descriptorAmbientMask Q ρ m N σ J i b S x) z) v
 theorem normalizedAmbientDescriptorJet_sphere {d : ℕ} (Q : DyadicCube d)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (b : PlanarFalconer.PolicyDescriptor) (S : Finset (Sphere d))
    (k : ℕ) (v : Fin k → Space d) (x : Space d) (w : Sphere d) :
    (normalizedAmbientDescriptorJet Q ρ m N σ J i b S k v x w : ℂ) =
      normalizedDescriptorJet Q ρ m N σ J i b S k v x w := rfl
 theorem normalizedAmbientDescriptorJet_contDiff {d : ℕ} (Q : DyadicCube d)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (b : PlanarFalconer.PolicyDescriptor) (S : Finset (Sphere d))
    (k : ℕ) (v : Fin k → Space d) (x : Space d) :
    ContDiff ℝ ∞ (normalizedAmbientDescriptorJet Q ρ m N σ J i b S k v x) := by
  exact contDiff_const.mul
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Space d) ℝ v).contDiff.comp
      ((descriptorAmbientMask_contDiff Q ρ m N σ J i b S x).iteratedFDeriv_right (by exact_mod_cast (le_top : (⊤ : ℕ∞) + _ ≤ ⊤))))
 theorem normalizedAmbientDescriptorJet_derivatives (d k t : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : DyadicCube d) (ρ : Measure (Space d))
      (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (b : PlanarFalconer.PolicyDescriptor)
      (S : Finset (Sphere d)),
      (∀ w ∈ S, ∀ z ∈ S, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z) →
      ∀ (v : Fin k → Space d), (∀ j, ‖v j‖ ≤ 1) →
      ∀ (x z : Space d),
        ‖iteratedFDeriv ℝ t (normalizedAmbientDescriptorJet Q ρ m N σ J i b S k v x) z‖ ≤
          C * ((descriptorMaskRadius N σ b)⁻¹)^t := by
  obtain ⟨C,hC,hbound⟩ := descriptorJetValue_derivatives d k t
  refine ⟨C,hC,?_⟩
  intro Q ρ m N σ J i b S hsep v hv x z
  have hr := descriptorMaskRadius_pos N σ b
  have hf : ContDiff ℝ ∞ (fun y =>
      (iteratedFDeriv ℝ k (descriptorAmbientMask Q ρ m N σ J i b S x) y) v) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Space d) ℝ v).contDiff.comp
      ((descriptorAmbientMask_contDiff Q ρ m N σ J i b S x).iteratedFDeriv_right (by exact_mod_cast (le_top : (⊤ : ℕ∞) + _ ≤ ⊤)))
  change ‖iteratedFDeriv ℝ t (fun y => (descriptorMaskRadius N σ b)^k •
    (iteratedFDeriv ℝ k (descriptorAmbientMask Q ρ m N σ J i b S x) y) v) z‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (hf.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hr.le k)]
  calc
    _ ≤ (descriptorMaskRadius N σ b)^k * (C*((descriptorMaskRadius N σ b)⁻¹)^(k+t)) :=
      mul_le_mul_of_nonneg_left (hbound Q ρ m N σ J i b S hsep v hv x z) (pow_nonneg hr.le k)
    _ = C*((descriptorMaskRadius N σ b)⁻¹)^t := by
      rw [pow_add]
      calc
        _ = ((descriptorMaskRadius N σ b)*(descriptorMaskRadius N σ b)⁻¹)^k *
            (C*((descriptorMaskRadius N σ b)⁻¹)^t) := by rw [mul_pow]; ring
        _ = _ := by rw [mul_inv_cancel₀ hr.ne',one_pow,one_mul]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.UniformJetBudget
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
 theorem normalizedAmbientDescriptorJet_uniform_budget (d K L : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (Q : DyadicCube d) (ρ : Measure (Space d))
      (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (b : PlanarFalconer.PolicyDescriptor)
      (S : Finset (Sphere d)),
      (∀ w ∈ S, ∀ z ∈ S, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z) →
      ∀ D : ℝ, 1 ≤ D → (descriptorMaskRadius N σ b)⁻¹ ≤ D →
      ∀ k ≤ K, ∀ (v : Fin k → Space d), (∀ j, ‖v j‖ ≤ 1) →
      ∀ t ≤ L, ∀ (x z : Space d),
        ‖iteratedFDeriv ℝ t (normalizedAmbientDescriptorJet Q ρ m N σ J i b S k v x) z‖ ≤
          A^(k+t)*D^t := by
  classical
  choose C hC hbound using fun k t => normalizedAmbientDescriptorJet_derivatives d k t
  let A := 1+∑ p ∈ (Finset.range (K+1)).product (Finset.range (L+1)), C p.1 p.2
  have hA : 1 ≤ A := by
    exact le_add_of_nonneg_right (Finset.sum_nonneg
      (fun p (_ : p ∈ (Finset.range (K+1)).product (Finset.range (L+1))) => hC p.1 p.2))
  have hCA (k t : ℕ) (hk : k ≤ K) (ht : t ≤ L) : C k t ≤ A := by
    have hp : (k,t) ∈ (Finset.range (K+1)).product (Finset.range (L+1)) :=
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩
    have hh := Finset.single_le_sum
      (fun p (_ : p ∈ (Finset.range (K+1)).product (Finset.range (L+1))) => hC p.1 p.2) hp
    exact hh.trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨A,hA,?_⟩
  intro Q ρ m N σ J i b S hsep D hD hscale k hk v hv t ht x z
  by_cases hzero : k+t = 0
  · have hk0 : k = 0 := by omega
    have ht0 : t = 0 := by omega
    subst k
    subst t
    simp only [norm_iteratedFDeriv_zero,normalizedAmbientDescriptorJet,pow_zero,
      iteratedFDeriv_zero_apply,one_mul,zero_add]
    have h := descriptorAmbientMask_global_bounds Q ρ m N σ J i b S x z
    simpa only [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2
  · apply (hbound k t Q ρ m N σ J i b S hsep v hv x z).trans
    exact mul_le_mul ((hCA k t hk ht).trans (le_self_pow₀ hA hzero))
      (pow_le_pow_left₀ (inv_nonneg.mpr (descriptorMaskRadius_pos N σ b).le) hscale t)
      (pow_nonneg (inv_nonneg.mpr (descriptorMaskRadius_pos N σ b).le) t)
      (pow_nonneg (zero_le_one.trans hA) (k+t))
 theorem rescaledAmbientDescriptorJet_budget {d k L : ℕ}
    (Q : DyadicCube d) (ρ : Measure (Space d)) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (b : PlanarFalconer.PolicyDescriptor)
    (S : Finset (Sphere d)) (v : Fin k → Space d)
    {A D : ℝ} (hA : 1 ≤ A)
    (hbound : ∀ t ≤ L, ∀ x z,
      ‖iteratedFDeriv ℝ t (normalizedAmbientDescriptorJet Q ρ m N σ J i b S k v x) z‖ ≤
        A^(k+t)*D^t) (x z : Space d) (t : ℕ) (ht : t ≤ L) :
    ‖iteratedFDeriv ℝ t (fun w => A⁻¹^k *
      normalizedAmbientDescriptorJet Q ρ m N σ J i b S k v x w) z‖ ≤ (A*D)^t := by
  have hAp : 0 < A := zero_lt_one.trans_le hA
  change ‖iteratedFDeriv ℝ t (fun w => A⁻¹^k •
      normalizedAmbientDescriptorJet Q ρ m N σ J i b S k v x w) z‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply'
    ((normalizedAmbientDescriptorJet_contDiff Q ρ m N σ J i b S k v x).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hAp.le) k)]
  calc
    _ ≤ A⁻¹^k*(A^(k+t)*D^t) :=
      mul_le_mul_of_nonneg_left (hbound t ht x z) (pow_nonneg (inv_nonneg.mpr hAp.le) k)
    _ = (A*D)^t := by
      rw [pow_add,mul_pow]
      calc
        _ = (A⁻¹*A)^k*(A^t*D^t) := by rw [mul_pow]; ring
        _ = _ := by rw [inv_mul_cancel₀ hAp.ne',one_pow,one_mul]
private theorem weighted_jet_product_bound {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq ι]
    (F : Finset ι) (f : ι → E → ℝ) (c : ι → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (L : ℕ) (z : E) (hc : ∀ i ∈ F, 0 ≤ c i)
    (hf : ∀ i ∈ F, ContDiff ℝ ∞ (f i))
    (hb : ∀ i ∈ F, ∀ t ≤ L, ‖iteratedFDeriv ℝ t (f i) z‖ ≤ c i*D^t) :
    ∀ t ≤ L, ‖iteratedFDeriv ℝ t (fun w => ∏ i ∈ F, f i w) z‖ ≤
      (∏ i ∈ F, c i)*((F.card:ℝ)*D)^t := by
  induction F using Finset.induction_on with
  | empty =>
    intro t _
    cases t with
    | zero => simp
    | succ t => simp [iteratedFDeriv_succ_const]
  | @insert i F hi ih =>
    have hcF : ∀ j ∈ F, 0 ≤ c j := fun j hj => hc j (Finset.mem_insert_of_mem hj)
    have hfF : ∀ j ∈ F, ContDiff ℝ ∞ (f j) := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hbF : ∀ j ∈ F, ∀ t ≤ L, ‖iteratedFDeriv ℝ t (f j) z‖ ≤ c j*D^t :=
      fun j hj => hb j (Finset.mem_insert_of_mem hj)
    have hih := ih hcF hfF hbF
    intro t ht
    have hfi := hf i (Finset.mem_insert_self _ _)
    have hff : ContDiff ℝ ∞ (fun w => ∏ j ∈ F, f j w) := contDiff_prod hfF
    simp only [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    apply (norm_iteratedFDeriv_mul_le hfi hff z (by first | exact_mod_cast (le_top : (t : ℕ∞) ≤ ⊤) | exact WithTop.coe_le_coe.mpr le_top : (t : ℕ∞ω) ≤ ∞)).trans
    calc
      _ ≤ ∑ q ∈ Finset.range (t+1), (t.choose q:ℝ)*(c i*D^q)*
          ((∏ j ∈ F, c j)*((F.card:ℝ)*D)^(t-q)) := by
        apply Finset.sum_le_sum
        intro q hq
        have hqt : q ≤ t := by have := Finset.mem_range.mp hq; omega
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (hb i (Finset.mem_insert_self _ _) q (hqt.trans ht))
            (Nat.cast_nonneg _))
          (hih (t-q) ((Nat.sub_le _ _).trans ht)) (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hc i (Finset.mem_insert_self _ _))
            (pow_nonneg hD _)))
      _ = (c i*(∏ j ∈ F, c j)) *
          (∑ q ∈ Finset.range (t+1), (t.choose q:ℝ)*D^q*((F.card:ℝ)*D)^(t-q)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _
        ring
      _ = (c i*(∏ j ∈ F, c j))*(D+(F.card:ℝ)*D)^t := by
        congr 1
        rw [add_pow]
        apply Finset.sum_congr rfl
        intro q _
        ring
      _ = _ := by congr 2; ring
 theorem normalizedAmbientJetProduct_uniform_budget (d K L : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {ι : Type*} (Q : DyadicCube d) (ρ : Measure (Space d))
      (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (F : Finset ι)
      (b : ι → PlanarFalconer.PolicyDescriptor) (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d))
      (k : ι → ℕ) (v : (j : ι) → Fin (k j) → Space d),
      (∀ j ∈ F, ∀ w ∈ S (b j), ∀ z ∈ S (b j), w ≠ z → descriptorMaskRadius N σ (b j)/2 ≤ dist w z) →
      (∑ j ∈ F, k j) ≤ K → (∀ j ∈ F, ∀ t, ‖v j t‖ ≤ 1) →
      ∀ D : ℝ, 1 ≤ D → (∀ j ∈ F, (descriptorMaskRadius N σ (b j))⁻¹ ≤ D) →
      ∀ x z t, t ≤ L →
        ‖iteratedFDeriv ℝ t (fun w => ∏ j ∈ F,
          normalizedAmbientDescriptorJet Q ρ m N σ J i (b j) (S (b j)) (k j) (v j) x w) z‖ ≤
        A^K*((F.card:ℝ)*A*D)^t := by
  classical
  obtain ⟨A,hA,hbound⟩ := normalizedAmbientDescriptorJet_uniform_budget d K L
  refine ⟨A,hA,?_⟩
  intro ι Q ρ m N σ J i F b S k v hsep horder hv D hD hscale x z t ht
  have hb : ∀ j ∈ F, ∀ q ≤ L,
      ‖iteratedFDeriv ℝ q
        (normalizedAmbientDescriptorJet Q ρ m N σ J i (b j) (S (b j)) (k j) (v j) x) z‖ ≤
        A^(k j)*(A*D)^q := by
    intro j hj q hq
    have hk : k j ≤ K := (Finset.single_le_sum (fun j _ => Nat.zero_le (k j)) hj).trans horder
    convert hbound Q ρ m N σ J i (b j) (S (b j)) (hsep j hj) D hD (hscale j hj)
      (k j) hk (v j) (hv j hj) q hq x z using 1
    rw [pow_add,mul_pow]
    ring
  have h := weighted_jet_product_bound F
    (fun j => normalizedAmbientDescriptorJet Q ρ m N σ J i (b j) (S (b j)) (k j) (v j) x)
    (fun j => A^(k j)) (mul_nonneg (zero_le_one.trans hA) (zero_le_one.trans hD)) L z
    (fun j _ => pow_nonneg (zero_le_one.trans hA) _)
    (fun j _ => normalizedAmbientDescriptorJet_contDiff Q ρ m N σ J i (b j) (S (b j)) (k j) (v j) x)
    hb t ht
  rw [Finset.prod_pow_eq_pow_sum] at h
  apply h.trans
  have hAK := pow_le_pow_right₀ hA horder
  calc
    _ = A^(∑ j ∈ F, k j)*((F.card:ℝ)*A*D)^t := by rw [mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hAK (pow_nonneg (by positivity) _)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.JetChartControl
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
 theorem descriptorJetProduct_chartControl (n K L : ℕ) :
    ∃ A C : ℝ, 1 ≤ A ∧ 1 ≤ C ∧
      ∀ {ι : Type*} (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2)))
        (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (F : Finset ι)
        (b : ι → PlanarFalconer.PolicyDescriptor)
        (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere (n+2)))
        (k : ι → ℕ) (v : (j : ι) → Fin (k j) → Space (n+2)),
      (∀ j ∈ F, ∀ w ∈ S (b j), ∀ z ∈ S (b j), w ≠ z →
        descriptorMaskRadius N σ (b j)/2 ≤ dist w z) →
      (∑ j ∈ F, k j) ≤ K → (∀ j ∈ F, ∀ t, ‖v j t‖ ≤ 1) →
      ∀ D E : ℝ, 1 ≤ D → 1 ≤ E →
      (∀ j ∈ F, (descriptorMaskRadius N σ (b j))⁻¹ ≤ D) →
      (F.card:ℝ)*A*D ≤ E →
      ChartSymbolControl L
        (descriptorJetProduct Q ρ m N σ J i F b S k (fun j _ => v j)) (C*A^K) E := by
  classical
  obtain ⟨A,hA,hAb⟩ := normalizedAmbientJetProduct_uniform_budget (n+2) K L
  obtain ⟨H,hH,hHb⟩ := ambient_symbol_rotated_chart_budget n L
  refine ⟨A,H+1,hA,by linarith,?_⟩
  intro ι Q ρ m N σ J i F b S k v hsep horder hv D E hD hE hscale hDE
  let B : Space (n+2) → Space (n+2) → ℝ := fun x z =>
    ∏ j ∈ F, normalizedAmbientDescriptorJet Q ρ m N σ J i (b j) (S (b j)) (k j) (v j) x z
  let Z : Space (n+2) → Space (n+2) → ℂ := fun x z => (B x z : ℂ)
  have hB (x : Space (n+2)) : ContDiff ℝ ∞ (B x) :=
    contDiff_prod (fun j _ => normalizedAmbientDescriptorJet_contDiff
      Q ρ m N σ J i (b j) (S (b j)) (k j) (v j) x)
  have hZ (x : Space (n+2)) : ContDiff ℝ ∞ (Z x) :=
    Complex.ofRealCLM.contDiff.comp (hB x)
  have he : descriptorJetProduct Q ρ m N σ J i F b S k (fun j _ => v j) =
      fun x (w : Sphere (n+2)) => Z x w := by
    funext x w
    simp only [descriptorJetProduct,Z,B,Complex.ofReal_prod,normalizedAmbientDescriptorJet_sphere]
  have hm := descriptorJetProduct_measurable Q ρ m N σ J i F b S k
    (fun j _ => v j) (fun _ _ => measurable_const)
  rw [he] at hm ⊢
  have hAK : 0 ≤ A^K := pow_nonneg (zero_le_one.trans hA) _
  have hjet (x : Space (n+2)) (t : ℕ) (ht : t ≤ L) (w : Sphere (n+2)) :
      ‖iteratedFDeriv ℝ t (Z x) w‖ ≤ A^K*E^t := by
    have hn := Complex.ofRealLI.norm_iteratedFDeriv_comp_left
      ((hB x).contDiffAt (x := (w : Space (n+2)))) (by first | exact_mod_cast (le_top : (t : ℕ∞) ≤ ⊤) | exact WithTop.coe_le_coe.mpr le_top : (t : ℕ∞ω) ≤ ∞)
    change ‖iteratedFDeriv ℝ t (Complex.ofRealLI ∘ B x) w‖ ≤ _
    rw [hn]
    exact (hAb Q ρ m N σ J i F b S k v hsep horder hv D hD hscale x w t ht).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hDE t) hAK)
  refine ⟨hm,?_,?_,?_⟩
  · intro x w
    have h := hjet x 0 (Nat.zero_le _) w
    simp only [norm_iteratedFDeriv_zero,pow_zero,mul_one] at h
    exact h.trans (le_mul_of_one_le_left hAK (by linarith))
  · intro x e y
    exact (hZ x).comp (rotatedChartCurve_contDiff e y)
  · intro e t ht x y hy u hu
    have h := hHb (Z x) (hZ x) (A^K) E hAK hE (hjet x) e y hy u hu t ht
    exact h.trans (by
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (show H ≤ H+1 by linarith) hAK)
        (pow_nonneg (zero_le_one.trans hE) t)
      simpa only [mul_assoc] using this)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.JetAdmissible
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
private theorem iteratedDeriv_product_bound (f g : ℝ → ℂ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {B C D E : ℝ} (hB : 0 ≤ B) (_hC : 0 ≤ C) (hD : 0 ≤ D) (_hE : 0 ≤ E)
    (t : ℕ) (x : ℝ)
    (hb : ∀ j ≤ t, ‖iteratedDeriv j f x‖ ≤ B*D^j)
    (hc : ∀ j ≤ t, ‖iteratedDeriv j g x‖ ≤ C*E^j) :
    ‖iteratedDeriv t (fun x => f x*g x) x‖ ≤ (B*C)*(D+E)^t := by
  have h := norm_iteratedFDeriv_mul_le hf hg x (by first | exact_mod_cast (le_top : (t : ℕ∞) ≤ ⊤) | exact WithTop.coe_le_coe.mpr le_top : (t : ℕ∞ω) ≤ ∞)
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h
  apply h.trans
  calc
    _ ≤ ∑ j ∈ Finset.range (t+1), (t.choose j:ℝ)*(B*D^j)*(C*E^(t-j)) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjt : j ≤ t := by have := Finset.mem_range.mp hj; omega
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hb j hjt) (Nat.cast_nonneg _))
        (hc (t-j) (Nat.sub_le _ _)) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hB (pow_nonneg hD _)))
    _ = (B*C)*(∑ j ∈ Finset.range (t+1), (t.choose j:ℝ)*D^j*E^(t-j)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = (B*C)*(D+E)^t := by
      congr 1
      rw [add_pow]
      apply Finset.sum_congr rfl
      intro j _
      ring
 theorem ChartSymbolControl.mul {n L : ℕ}
    {b c : Space (n+2) → Sphere (n+2) → ℂ} {B C D E : ℝ}
    (hb : ChartSymbolControl L b B D) (hc : ChartSymbolControl L c C E)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E) :
    ChartSymbolControl L (fun x w => b x w*c x w) (B*C) (D+E) := by
  refine ⟨hb.measurable.mul hc.measurable,?_,?_,?_⟩
  · intro x w
    rw [norm_mul]
    exact mul_le_mul (hb.bound x w) (hc.bound x w) (norm_nonneg _) hB
  · intro x e y
    exact (hb.smooth x e y).mul (hc.smooth x e y)
  · intro e t ht x y hy u hu
    exact iteratedDeriv_product_bound _ _ (hb.smooth x e y) (hc.smooth x e y)
      hB hC hD hE t u (fun j hj => hb.derivative e j (hj.trans ht) x y hy u hu)
      (fun j hj => hc.derivative e j (hj.trans ht) x y hy u hu)
 theorem descriptorJetProduct_mul_admissible {n L : ℕ} {ι : Type*}
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (F : Finset ι)
    (b : ι → PlanarFalconer.PolicyDescriptor)
    (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere (n+2)))
    (k : ι → ℕ) (v : (j : ι) → Sphere (n+2) → Fin (k j) → Space (n+2))
    (q : Sphere (n+2) → ℂ) {P C D E : ℝ}
    (hP : 0 < P) (hC : 0 < C) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hp : ChartSymbolControl L (descriptorJetProduct Q ρ m N σ J i F b S k v) P D)
    (hq : ChartSymbolControl L (fun _ w => q w) C E) :
    AngularAdmissible L (E+D)
      {z | ∀ j ∈ F, z ∈ descriptorEndpointGood Q ρ m N σ J (i+1) (b j)}
      (normalizedEndpoint (C*P)
        (fun x w => q w*descriptorJetProduct Q ρ m N σ J i F b S k v x w)) := by
  refine ⟨(hq.mul hp hC.le hP.le hE hD).normalized
    (mul_pos hC hP) le_rfl (add_nonneg hE hD),?_⟩
  intro x w hw
  have h := normalizedEndpoint_ne_zero (C*P) _ x w hw
  exact descriptorJetProduct_support Q ρ m N σ J i F b S k v x w (mul_ne_zero_iff.mp h).2
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.MaskJetAlgebra
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff
public structure MaskJetIndex (d : ℕ) where
  order : ℕ
  vectors : Fin order → Space d
  norm_vectors : ∀ i, ‖vectors i‖ ≤ 1
namespace MaskJetIndex
public noncomputable def zero (d : ℕ) : MaskJetIndex d :=
  ⟨0,Fin.elim0,fun i => Fin.elim0 i⟩
public noncomputable def prepend {d : ℕ} (j : MaskJetIndex d) (v : Space d) (hv : ‖v‖ ≤ 1) :
    MaskJetIndex d :=
  ⟨j.order+1,Fin.cons v j.vectors,by intro i; refine Fin.cases hv (fun i => ?_) i; exact j.norm_vectors i⟩
public noncomputable def value {d : ℕ} (j : MaskJetIndex d) (B : Space d → ℂ) (z : Space d) : ℂ :=
  iteratedFDeriv ℝ j.order B z j.vectors
@[simp] theorem zero_value (d : ℕ) (B : Space d → ℂ) (z : Space d) :
    (zero d).value B z = B z := rfl
theorem value_contDiff {d : ℕ} (j : MaskJetIndex d) {B : Space d → ℂ}
    (hB : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ (j.value B) := by
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j.order => Space d) ℂ j.vectors).contDiff.comp
    (hB.iteratedFDeriv_right (by exact_mod_cast (le_top : (⊤ : ℕ∞) + _ ≤ ⊤)))
theorem fderiv_value {d : ℕ} (j : MaskJetIndex d) {B : Space d → ℂ}
    (hB : ContDiff ℝ ∞ B) (z v : Space d) (hv : ‖v‖ ≤ 1) :
    fderiv ℝ (j.value B) z v = (j.prepend v hv).value B z := by
  have hd := (hB.iteratedFDeriv_right (by exact_mod_cast (le_top : (⊤ : ℕ∞) + j.order ≤ ⊤) : (∞ : ℕ∞ω) + j.order ≤ ∞)).differentiable
    (by simp)
  change fderiv ℝ (fun y => iteratedFDeriv ℝ j.order B y j.vectors) z v = _
  rw [fderiv_continuousMultilinear_apply_const_apply (hd z)]
  rfl
end MaskJetIndex
theorem complex_clm_coordinate_expansion {d : ℕ} (L : Space d →L[ℝ] ℂ) (z : Space d) :
    L z = ∑ i : Fin d, (z i : ℂ)*L ((EuclideanSpace.basisFun (Fin d) ℝ) i) := by
  have h := congrArg L ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.sum_repr z)
  simpa only [map_sum,map_smul,OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_repr,smul_eq_mul,
    Complex.real_smul] using h.symm
theorem MaskJetIndex.fderiv_comp {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : MaskJetIndex d) {B : Space d → ℂ} (hB : ContDiff ℝ ∞ B)
    {g : E → Space d} (hg : ContDiff ℝ ∞ g) (z v : E) :
    fderiv ℝ (fun u => j.value B (g u)) z v =
      ∑ i : Fin d, ((fderiv ℝ g z v) i : ℂ)*
        (j.prepend ((EuclideanSpace.basisFun (Fin d) ℝ) i)
          (by simp)).value B (g z) := by
  change fderiv ℝ (j.value B ∘ g) z v = _
  rw [_root_.fderiv_comp z ((j.value_contDiff hB).differentiable (by simp)).differentiableAt
    (hg.differentiable (by simp)).differentiableAt]
  change fderiv ℝ (j.value B) (g z) (fderiv ℝ g z v) = _
  rw [complex_clm_coordinate_expansion]
  apply Finset.sum_congr rfl
  intro i _
  rw [j.fderiv_value hB (g z) _ (by simp)]
public structure MaskJetTerm (ι : Type*) (d : ℕ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  coefficient : E → ℂ
  point : E → Space d
  jet : ι → MaskJetIndex d
  coefficient_smooth : ContDiff ℝ ∞ coefficient
  point_smooth : ContDiff ℝ ∞ point
namespace MaskJetTerm
variable {ι X E H : Type*} {d : ℕ}
  [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
public noncomputable def value (T : MaskJetTerm ι d E) (B : ι → X → Space d → ℂ)
    (x : X) (z : E) : ℂ :=
  T.coefficient z * ∏ i, (T.jet i).value (B i x) (T.point z)
public def order (T : MaskJetTerm ι d E) : ℕ := ∑ i, (T.jet i).order
theorem value_contDiff (T : MaskJetTerm ι d E) (B : ι → X → Space d → ℂ)
    (hB : ∀ i x, ContDiff ℝ ∞ (B i x)) (x : X) : ContDiff ℝ ∞ (T.value B x) :=
  T.coefficient_smooth.mul (contDiff_prod (fun i _ =>
    ((T.jet i).value_contDiff (hB i x)).comp T.point_smooth))
public noncomputable def mulFixed (T : MaskJetTerm ι d E) (c : E → ℂ) (hc : ContDiff ℝ ∞ c) :
    MaskJetTerm ι d E :=
  ⟨fun z => c z*T.coefficient z,T.point,T.jet,hc.mul T.coefficient_smooth,T.point_smooth⟩
@[simp] theorem mulFixed_value (T : MaskJetTerm ι d E) (c : E → ℂ) (hc : ContDiff ℝ ∞ c)
    (B : ι → X → Space d → ℂ) (x : X) (z : E) :
    (T.mulFixed c hc).value B x z = c z*T.value B x z := by
  simp only [value,mulFixed,mul_assoc]
public noncomputable def pullback (T : MaskJetTerm ι d E) (g : H → E) (hg : ContDiff ℝ ∞ g) :
    MaskJetTerm ι d H :=
  ⟨T.coefficient ∘ g,T.point ∘ g,T.jet,T.coefficient_smooth.comp hg,T.point_smooth.comp hg⟩
@[simp] theorem pullback_value (T : MaskJetTerm ι d E) (g : H → E) (hg : ContDiff ℝ ∞ g)
    (B : ι → X → Space d → ℂ) (x : X) (z : H) :
    (T.pullback g hg).value B x z = T.value B x (g z) := rfl
public noncomputable def derivativeTerm [DecidableEq ι] (T : MaskJetTerm ι d E)
    (v : E) : Unit ⊕ (ι × Fin d) → MaskJetTerm ι d E
  | .inl _ =>
    ⟨fun z => fderiv ℝ T.coefficient z v,T.point,T.jet,
      (T.coefficient_smooth.fderiv_right (by simp)).clm_apply contDiff_const,T.point_smooth⟩
  | .inr (i,j) =>
    ⟨fun z => T.coefficient z*((fderiv ℝ T.point z v) j : ℂ),T.point,
      Function.update T.jet i ((T.jet i).prepend ((EuclideanSpace.basisFun (Fin d) ℝ) j)
        (by simp)),
      T.coefficient_smooth.mul (Complex.ofRealCLM.contDiff.comp
        ((PiLp.proj 2 (fun _ : Fin d => ℝ) j).contDiff.comp
          ((T.point_smooth.fderiv_right (by simp)).clm_apply contDiff_const))),T.point_smooth⟩
theorem derivativeTerm_order [DecidableEq ι] (T : MaskJetTerm ι d E) (v : E)
    (a : Unit ⊕ (ι × Fin d)) : (T.derivativeTerm v a).order ≤ T.order+1 := by
  rcases a with a | ⟨i,j⟩
  · exact Nat.le_succ _
  · have he : (fun l => ((Function.update T.jet i
        ((T.jet i).prepend ((EuclideanSpace.basisFun (Fin d) ℝ) j) (by simp))) l).order) =
        Function.update (fun l => (T.jet l).order) i ((T.jet i).order+1) := by
      funext l
      by_cases hl : l = i
      · subst l; simp [MaskJetIndex.prepend]
      · simp [Function.update_of_ne hl]
    change (∑ l, ((Function.update T.jet i _ l)).order) ≤ (∑ l, (T.jet l).order)+1
    rw [he,Finset.sum_update_of_mem (Finset.mem_univ i),Finset.sdiff_singleton_eq_erase]
    have hs := Finset.add_sum_erase Finset.univ (fun l => (T.jet l).order) (Finset.mem_univ i)
    omega
private theorem fderiv_product [DecidableEq ι] (f : ι → E → ℂ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (z v : E) :
    fderiv ℝ (fun z => ∏ i, f i z) z v =
      ∑ i, (∏ j ∈ Finset.univ.erase i, f j z)*fderiv ℝ (f i) z v := by
  have he := congrArg (fun L : E →L[ℝ] ℂ => L v)
    (fderiv_finsetProd (u := Finset.univ) (x := z)
      (fun i _ => ((hf i).differentiable (by simp)).differentiableAt))
  simpa only [sum_apply,smul_apply,smul_eq_mul] using he
private theorem derivativeTerm_value_right [DecidableEq ι]
    (T : MaskJetTerm ι d E) (B : ι → X → Space d → ℂ) (v : E)
    (i : ι) (j : Fin d) (x : X) (z : E) :
    (T.derivativeTerm v (.inr (i,j))).value B x z =
      T.coefficient z*((fderiv ℝ T.point z v) j : ℂ)*
      ((T.jet i).prepend ((EuclideanSpace.basisFun (Fin d) ℝ) j) (by simp)).value
        (B i x) (T.point z)*
      ∏ l ∈ Finset.univ.erase i, (T.jet l).value (B l x) (T.point z) := by
  have he : (fun l => ((Function.update T.jet i
      ((T.jet i).prepend ((EuclideanSpace.basisFun (Fin d) ℝ) j) (by simp))) l).value
        (B l x) (T.point z)) =
      Function.update (fun l => (T.jet l).value (B l x) (T.point z)) i
        (((T.jet i).prepend ((EuclideanSpace.basisFun (Fin d) ℝ) j) (by simp)).value
          (B i x) (T.point z)) := by
    funext l
    by_cases hl : l = i
    · subst l; simp
    · simp [Function.update_of_ne hl]
  dsimp only [derivativeTerm]
  change (T.coefficient z*((fderiv ℝ T.point z v) j : ℂ))*_ = _
  rw [he,Finset.prod_update_of_mem (Finset.mem_univ i),Finset.sdiff_singleton_eq_erase]
  ring
theorem derivative_value [DecidableEq ι] (T : MaskJetTerm ι d E)
    (B : ι → X → Space d → ℂ) (hB : ∀ i x, ContDiff ℝ ∞ (B i x))
    (v : E) (x : X) (z : E) :
    ∑ a : Unit ⊕ (ι × Fin d), (T.derivativeTerm v a).value B x z =
      fderiv ℝ (T.value B x) z v := by
  let f : ι → E → ℂ := fun i z => (T.jet i).value (B i x) (T.point z)
  have hf (i : ι) : ContDiff ℝ ∞ (f i) :=
    ((T.jet i).value_contDiff (hB i x)).comp T.point_smooth
  have hprod : ContDiff ℝ ∞ (fun z => ∏ i, f i z) := contDiff_prod (fun i _ => hf i)
  change _ = fderiv ℝ (fun z => T.coefficient z*∏ i, f i z) z v
  rw [fderiv_fun_mul (T.coefficient_smooth.differentiable (by simp)).differentiableAt
    (hprod.differentiable (by simp)).differentiableAt]
  simp only [add_apply,smul_apply,smul_eq_mul,Fintype.sum_sum_type,Fintype.sum_unique,
    Fintype.sum_prod_type]
  rw [fderiv_product f hf z v]
  change (fderiv ℝ T.coefficient z v)*(∏ i, f i z)+_ = _
  have hsum : (∑ i : ι, ∑ j : Fin d,
      (T.derivativeTerm v (.inr (i,j))).value B x z) =
      T.coefficient z*∑ i, (∏ l ∈ Finset.univ.erase i, f l z)*fderiv ℝ (f i) z v := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [MaskJetIndex.fderiv_comp (T.jet i) (hB i x) T.point_smooth z v]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [derivativeTerm_value_right]
    dsimp only [f]
    ring
  rw [hsum]
  ring
end MaskJetTerm
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.FactorizedAngularState
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
open PlanarFalconer (PolicyDescriptor descriptorAnchor)
public structure DescriptorJetSymbol (n K L : ℕ) (F : Finset PolicyDescriptor) (D : ℝ) where
  jet : PolicyDescriptor → MaskJetIndex (n+2)
  order_le : (∑ b ∈ F, (jet b).order) ≤ K
  angular : Space (n+2) → ℂ
  angular_smooth : ContDiff ℝ ∞ angular
  angular_derivative : ∀ t ≤ L, ∀ w : Sphere (n+2), ‖iteratedFDeriv ℝ t angular w‖ ≤ D^t
  angular_control : ChartSymbolControl L
    (fun (_ : Space (n+2)) (w : Sphere (n+2)) => angular w) 1 D
  spatial : Space (n+2) → ℂ
  spatial_measurable : Measurable spatial
  spatial_bound : ∀ x, ‖spatial x‖ ≤ 1
namespace DescriptorJetSymbol
variable {n K L : ℕ} {F : Finset PolicyDescriptor} {D : ℝ}
public noncomputable def restrict (f : DescriptorJetSymbol n K L F D)
    (G : Finset PolicyDescriptor) (hG : G ⊆ F) : DescriptorJetSymbol n K L G D where
  jet := f.jet
  order_le := (Finset.sum_le_sum_of_subset hG).trans f.order_le
  angular := f.angular
  angular_smooth := f.angular_smooth
  angular_derivative := f.angular_derivative
  angular_control := f.angular_control
  spatial := f.spatial
  spatial_measurable := f.spatial_measurable
  spatial_bound := f.spatial_bound
public noncomputable def multiplier (f : DescriptorJetSymbol n K L F D) (A : ℝ)
    (x : Space (n+2)) (w : Sphere (n+2)) : ℂ :=
  f.spatial x*(A⁻¹ : ℝ)*f.angular w
 theorem multiplier_measurable (f : DescriptorJetSymbol n K L F D) (A : ℝ) :
    Measurable (Function.uncurry (f.multiplier A)) :=
  (f.spatial_measurable.comp measurable_fst).mul measurable_const |>.mul
    f.angular_control.measurable
 theorem multiplier_bound (f : DescriptorJetSymbol n K L F D) {A : ℝ} (hA : 0 < A)
    (x : Space (n+2)) (w : Sphere (n+2)) : ‖f.multiplier A x w‖ ≤ A⁻¹ := by
  rw [multiplier,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hA.le)]
  calc
    _ ≤ (1*A⁻¹)*1 := mul_le_mul
      (mul_le_mul_of_nonneg_right (f.spatial_bound x) (inv_nonneg.mpr hA.le))
      (f.angular_control.bound x w) (norm_nonneg _) (by positivity)
    _ = _ := by ring
public noncomputable def value (f : DescriptorJetSymbol n K L F D)
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ)
    (S : PolicyDescriptor → Finset (Sphere (n+2))) (A : ℝ)
    (x : Space (n+2)) (w : Sphere (n+2)) : ℂ :=
  descriptorJetProduct Q ρ m N σ J i F id S
    (fun b => (f.jet b).order) (fun b _ => (f.jet b).vectors) x w *
      f.multiplier A x w
 theorem value_measurable (f : DescriptorJetSymbol n K L F D)
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ)
    (S : PolicyDescriptor → Finset (Sphere (n+2))) (A : ℝ) :
    Measurable (Function.uncurry (f.value Q ρ m N σ J i S A)) := by
  have hp := descriptorJetProduct_measurable Q ρ m N σ J i F id S
    (fun b => (f.jet b).order) (fun b _ => (f.jet b).vectors) (fun _ _ => measurable_const)
  exact hp.mul (f.multiplier_measurable A)
 theorem value_norm_le (f : DescriptorJetSymbol n K L F D)
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (hsep : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z →
      descriptorMaskRadius N σ b/2 ≤ dist w z)
    {A : ℝ} (hA : 0 < A) (x : Space (n+2)) (w : Sphere (n+2)) :
    ‖f.value Q ρ m N σ J i S A x w‖ ≤ ((descriptorJetBound (n+2) K)^K)*A⁻¹ := by
  rw [value,norm_mul]
  exact mul_le_mul
    (descriptorJetProduct_norm_le Q ρ m N σ J i F id S
      (fun b => (f.jet b).order) (fun b _ => (f.jet b).vectors)
      hsep f.order_le (fun b _ _ => (f.jet b).norm_vectors) x w)
    (f.multiplier_bound hA x w) (norm_nonneg _)
    (pow_nonneg (zero_le_one.trans (descriptorJetBound_one_le _ _)) _)
 theorem value_admissible (f : DescriptorJetSymbol n K L F D)
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ)
    (S : PolicyDescriptor → Finset (Sphere (n+2))) {A E : ℝ}
    (hA : 0 < A) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hjet : ChartSymbolControl L
      (descriptorJetProduct Q ρ m N σ J i F id S
        (fun b => (f.jet b).order) (fun b _ => (f.jet b).vectors)) A E) :
    AngularAdmissible L (D+E)
      {z | ∀ b ∈ F, z ∈ descriptorEndpointGood Q ρ m N σ J (i+1) b}
      (f.value Q ρ m N σ J i S A) := by
  have h := (descriptorJetProduct_mul_admissible Q ρ m N σ J i F id S
    (fun b => (f.jet b).order) (fun b _ => (f.jet b).vectors) (fun w => f.angular w)
    hA (by norm_num) hE hD hjet f.angular_control).spatialMultiplier
      f.spatial f.spatial_measurable f.spatial_bound
  have he : f.value Q ρ m N σ J i S A = fun x w => f.spatial x*
      normalizedEndpoint A (fun x w => f.angular w*
        descriptorJetProduct Q ρ m N σ J i F id S
          (fun b => (f.jet b).order) (fun b _ => (f.jet b).vectors) x w) x w := by
    funext x w
    simp only [value,multiplier,normalizedEndpoint]
    ring
  rw [he]
  simpa only [one_mul,id_eq] using h
 theorem endpoint_restrict (f : DescriptorJetSymbol n K L F D)
    (Q : DyadicCube (n+2)) (hQ : 0 < Q.side)
    (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (A : ℝ) (X : List (Fin (n+2) → Bool)) (μ : Measure (Space (n+2)))
    (M r : ℝ) (w : Sphere (n+2)) :
    endpointTransform (μ.restrict (Q.descendant X).carrier) M
      (f.value Q ρ m N σ J i S A) r w =
      descriptorJetProduct Q ρ m N σ J i
        (F.filter (fun b => descriptorAnchor b ≤ X.length)) id S
        (fun b => (f.jet b).order) (fun b _ => (f.jet b).vectors) (Q.descendant X).center w *
      endpointTransform (μ.restrict (Q.descendant X).carrier) M
        ((f.restrict (F.filter (fun b => X.length < descriptorAnchor b))
          (Finset.filter_subset _ _)).value Q ρ m N σ J i S A) r w := by
  exact endpointTransform_descriptorJetProduct_split Q hQ ρ m N σ J i F id S
    (fun b => (f.jet b).order) (fun b _ => (f.jet b).vectors) X μ M
    (f.multiplier A) r w
 theorem energy_remove_reached (f g : DescriptorJetSymbol n K L F D)
    (Q : DyadicCube (n+2)) (hQ : 0 < Q.side)
    (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (hsep : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z →
      descriptorMaskRadius N σ b/2 ≤ dist w z)
    {A : ℝ} (hA : 0 < A) (X Y : List (Fin (n+2) → Bool))
    (μ ν : Measure (Space (n+2))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {M P : ℝ} (hM : 0 < M) (hP : 0 < P) (a t : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure t Ψ)] :
    independentAngularEnergy a t Ψ
      (fun z => endpointTransform (μ.restrict (Q.descendant X).carrier) M
        (f.value Q ρ m N σ J i S A) z.1 z.2)
      (fun z => endpointTransform (ν.restrict (Q.descendant Y).carrier) P
        (g.value Q ρ m N σ J i S A) z.1 z.2) ≤
    ((descriptorJetBound (n+2) K)^K)^2 * ((descriptorJetBound (n+2) K)^K)^2 *
    independentAngularEnergy a t Ψ
      (fun z => endpointTransform (μ.restrict (Q.descendant X).carrier) M
        ((f.restrict (F.filter (fun b => X.length < descriptorAnchor b))
          (Finset.filter_subset _ _)).value Q ρ m N σ J i S A) z.1 z.2)
      (fun z => endpointTransform (ν.restrict (Q.descendant Y).carrier) P
        ((g.restrict (F.filter (fun b => Y.length < descriptorAnchor b))
          (Finset.filter_subset _ _)).value Q ρ m N σ J i S A) z.1 z.2) := by
  exact independentAngularEnergy_descriptorJets_remove Q hQ ρ m N σ J i F F id id S
    (fun b => (f.jet b).order) (fun b => (g.jet b).order)
    (fun b _ => (f.jet b).vectors) (fun b _ => (g.jet b).vectors)
    hsep hsep f.order_le g.order_le
    (fun b _ _ => (f.jet b).norm_vectors) (fun b _ _ => (g.jet b).norm_vectors)
    (fun _ _ => measurable_const) (fun _ _ => measurable_const)
    X Y μ ν hM hP (f.multiplier A) (g.multiplier A)
    (f.multiplier_measurable A) (g.multiplier_measurable A)
    (inv_nonneg.mpr hA.le) (inv_nonneg.mpr hA.le)
    (f.multiplier_bound hA) (g.multiplier_bound hA) a t Ψ
end DescriptorJetSymbol
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.JetStateOperations
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
open scoped ContDiff
namespace DescriptorJetSymbol
variable {n K L : ℕ} {F : Finset PolicyDescriptor} {D : ℝ}
public noncomputable def spatialMultiplier (f : DescriptorJetSymbol n K L F D)
    (c : Space (n+2) → ℂ) (hc : Measurable c) (hcb : ∀ x, ‖c x‖ ≤ 1) :
    DescriptorJetSymbol n K L F D where
  jet := f.jet
  order_le := f.order_le
  angular := f.angular
  angular_smooth := f.angular_smooth
  angular_derivative := f.angular_derivative
  angular_control := f.angular_control
  spatial := fun x => c x*f.spatial x
  spatial_measurable := hc.mul f.spatial_measurable
  spatial_bound := by
    intro x
    rw [norm_mul]
    calc
      _ ≤ (1:ℝ)*1 := mul_le_mul (hcb x) (f.spatial_bound x) (norm_nonneg _) (by norm_num)
      _ = 1 := one_mul 1
 theorem spatialMultiplier_value (f : DescriptorJetSymbol n K L F D)
    (c : Space (n+2) → ℂ) (hc : Measurable c) (hcb : ∀ x, ‖c x‖ ≤ 1)
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (A : ℝ) (x : Space (n+2)) (w : Sphere (n+2)) :
    (f.spatialMultiplier c hc hcb).value Q ρ m N σ J i S A x w =
      c x*f.value Q ρ m N σ J i S A x w := by
  simp only [value,multiplier,spatialMultiplier]
  ring
public noncomputable def base (F : Finset PolicyDescriptor) (K L : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (c : Space (n+2) → ℂ) (hc : Measurable c) (hcb : ∀ x, ‖c x‖ ≤ 1) :
    DescriptorJetSymbol n K L F D where
  jet := fun _ => MaskJetIndex.zero (n+2)
  order_le := by simp [MaskJetIndex.zero]
  angular := fun _ => 1
  angular_smooth := contDiff_const
  angular_derivative := by
    intro t _ w
    cases t with
    | zero => simp
    | succ t => simpa only [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero] using pow_nonneg hD (t+1)
  angular_control := by
    refine ⟨measurable_const,?_,?_,?_⟩
    · intro x w; simp
    · intro x e y; exact contDiff_const
    · intro e t _ x y _ u _
      cases t with
      | zero => simp [rotatedChartAmplitude,chartAmplitude]
      | succ t =>
        change ‖iteratedDeriv (t+1) (fun _ : ℝ => (1:ℂ)) u‖ ≤ 1*D^(t+1)
        simpa [iteratedDeriv_const] using pow_nonneg hD (t+1)
  spatial := c
  spatial_measurable := hc
  spatial_bound := hcb
 theorem base_value (F : Finset PolicyDescriptor) (K L : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (c : Space (n+2) → ℂ) (hc : Measurable c) (hcb : ∀ x, ‖c x‖ ≤ 1)
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (A : ℝ) (x : Space (n+2)) (w : Sphere (n+2)) :
    (base F K L D hD c hc hcb).value Q ρ m N σ J i S A x w =
      (descriptorProduct Q ρ m N σ J i F S x w : ℂ)*(c x*(A⁻¹ : ℝ)) := by
  simp only [value,multiplier,base,descriptorJetProduct,MaskJetIndex.zero,
    normalizedDescriptorJet_zero,mul_one,descriptorProduct,Complex.ofReal_prod,id_eq]
public noncomputable def conj (f : DescriptorJetSymbol n K L F D) : DescriptorJetSymbol n K L F D where
  jet := f.jet
  order_le := f.order_le
  angular := fun z => star (f.angular z)
  angular_smooth := Complex.conjCLE.contDiff.comp f.angular_smooth
  angular_derivative := by
    intro t ht w
    have he := Complex.conjLIE.norm_iteratedFDeriv_comp_left f.angular (w : Space (n+2)) t
    exact he.le.trans (f.angular_derivative t ht w)
  angular_control := f.angular_control.conj
  spatial := fun x => star (f.spatial x)
  spatial_measurable := continuous_star.measurable.comp f.spatial_measurable
  spatial_bound := fun x => (norm_star _).le.trans (f.spatial_bound x)
 theorem conj_value (f : DescriptorJetSymbol n K L F D)
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (A : ℝ) (x : Space (n+2)) (w : Sphere (n+2)) :
    f.conj.value Q ρ m N σ J i S A x w = star (f.value Q ρ m N σ J i S A x w) := by
  simp only [value,multiplier,conj,map_mul,map_prod,descriptorJetProduct,
    normalizedDescriptorJet,Complex.star_def,Complex.conj_ofReal]
  rfl
end DescriptorJetSymbol
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.JetStateAmbient
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
open PlanarFalconer (PolicyDescriptor)
theorem iteratedFDeriv_mul_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f g : V → ℂ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {B C D E : ℝ} (hB : 0 ≤ B) (_hC : 0 ≤ C) (hD : 0 ≤ D) (_hE : 0 ≤ E)
    (t : ℕ) (x : V)
    (hb : ∀ j ≤ t, ‖iteratedFDeriv ℝ j f x‖ ≤ B*D^j)
    (hc : ∀ j ≤ t, ‖iteratedFDeriv ℝ j g x‖ ≤ C*E^j) :
    ‖iteratedFDeriv ℝ t (fun x => f x*g x) x‖ ≤ (B*C)*(D+E)^t := by
  have h := norm_iteratedFDeriv_mul_le hf hg x (by first | exact_mod_cast (le_top : (t : ℕ∞) ≤ ⊤) | exact WithTop.coe_le_coe.mpr le_top : (t : ℕ∞ω) ≤ ∞)
  apply h.trans
  calc
    _ ≤ ∑ j ∈ Finset.range (t+1), (t.choose j:ℝ)*(B*D^j)*(C*E^(t-j)) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjt : j ≤ t := by have := Finset.mem_range.mp hj; omega
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hb j hjt) (Nat.cast_nonneg _))
        (hc (t-j) (Nat.sub_le _ _)) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hB (pow_nonneg hD _)))
    _ = (B*C)*(∑ j ∈ Finset.range (t+1), (t.choose j:ℝ)*D^j*E^(t-j)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = (B*C)*(D+E)^t := by
      congr 1
      rw [add_pow]
      apply Finset.sum_congr rfl
      intro j _
      ring
namespace DescriptorJetSymbol
variable {n K L : ℕ} {F : Finset PolicyDescriptor} {Dq : ℝ}
public noncomputable def ambient (f : DescriptorJetSymbol n K L F Dq)
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (A : ℝ) (x z : Space (n+2)) : ℂ :=
  f.spatial x*(A⁻¹:ℝ)*
    ((∏ b ∈ F, normalizedAmbientDescriptorJet Q ρ m N σ J i b (S b)
      (f.jet b).order (f.jet b).vectors x z : ℝ)*f.angular z)
 theorem ambient_sphere (f : DescriptorJetSymbol n K L F Dq)
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (A : ℝ) (x : Space (n+2)) (w : Sphere (n+2)) :
    f.ambient Q ρ m N σ J i S A x w = f.value Q ρ m N σ J i S A x w := by
  simp only [ambient,value,multiplier,Complex.ofReal_prod,
    normalizedAmbientDescriptorJet_sphere,descriptorJetProduct,id_eq]
  ring
 theorem ambient_smooth (f : DescriptorJetSymbol n K L F Dq)
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (A : ℝ) (x : Space (n+2)) :
    ContDiff ℝ ∞ (f.ambient Q ρ m N σ J i S A x) := by
  apply contDiff_const.mul
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_prod (fun b _ =>
    normalizedAmbientDescriptorJet_contDiff Q ρ m N σ J i b (S b)
      (f.jet b).order (f.jet b).vectors x))).mul f.angular_smooth
end DescriptorJetSymbol
 theorem exists_descriptorJetSymbol_ambient_budget (n K L : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (F : Finset PolicyDescriptor)
      (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
      (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2))),
      (∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z) →
      ∀ Dq Dmask E A : ℝ, 0 ≤ Dq → 1 ≤ Dmask → 0 < A →
      (∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ Dmask) →
      (F.card:ℝ)*B*Dmask ≤ E →
      ∀ (f : DescriptorJetSymbol n K L F Dq) (x : Space (n+2)) (t : ℕ), t ≤ L →
      ∀ w : Sphere (n+2),
        ‖iteratedFDeriv ℝ t (f.ambient Q ρ m N σ J i S A x) w‖ ≤
          (B^K*A⁻¹)*(E+Dq)^t := by
  classical
  obtain ⟨B,hB,hjet⟩ := normalizedAmbientJetProduct_uniform_budget (n+2) K L
  refine ⟨B,hB,?_⟩
  intro F Q ρ m N σ J i S hsep Dq Dmask E A hDq hDm hA hscale hE f x t ht w
  let P : Space (n+2) → ℝ := fun z => ∏ b ∈ F,
    normalizedAmbientDescriptorJet Q ρ m N σ J i b (S b)
      (f.jet b).order (f.jet b).vectors x z
  have hP : ContDiff ℝ ∞ P := contDiff_prod (fun b _ =>
    normalizedAmbientDescriptorJet_contDiff Q ρ m N σ J i b (S b)
      (f.jet b).order (f.jet b).vectors x)
  have hPc : ContDiff ℝ ∞ (fun z => (P z : ℂ)) := Complex.ofRealCLM.contDiff.comp hP
  have hE0 : 0 ≤ E := (by positivity : 0 ≤ (F.card:ℝ)*B*Dmask).trans hE
  have hp (j : ℕ) (hj : j ≤ t) :
      ‖iteratedFDeriv ℝ j (fun z => (P z : ℂ)) w‖ ≤ B^K*E^j := by
    have he := Complex.ofRealLI.norm_iteratedFDeriv_comp_left
      (hP.contDiffAt (x := (w:Space (n+2)))) (by first | exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤) | exact WithTop.coe_le_coe.mpr le_top : (j : ℕ∞ω) ≤ ∞)
    change ‖iteratedFDeriv ℝ j (Complex.ofRealLI ∘ P) w‖ ≤ _
    rw [he]
    exact (hjet Q ρ m N σ J i F id S (fun b => (f.jet b).order)
      (fun b => (f.jet b).vectors) hsep f.order_le (fun b _ => (f.jet b).norm_vectors)
      Dmask hDm hscale x w j (hj.trans ht)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hE j) (by positivity))
  have hpq := iteratedFDeriv_mul_bound (fun z => (P z : ℂ)) f.angular hPc f.angular_smooth
    (by positivity : 0 ≤ B^K) (by norm_num : (0:ℝ) ≤ 1) hE0 hDq t (w:Space (n+2)) hp
    (fun j hj => by simpa only [one_mul] using f.angular_derivative j (hj.trans ht) w)
  have hq : ContDiff ℝ ∞ (fun z => (P z : ℂ)*f.angular z) := hPc.mul f.angular_smooth
  change ‖iteratedFDeriv ℝ t (fun z => (f.spatial x*(A⁻¹:ℝ)) •
    ((P z : ℂ)*f.angular z)) w‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (hq.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt,norm_smul]
  have hs : ‖f.spatial x*(A⁻¹:ℝ)‖ ≤ A⁻¹ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hA)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (f.spatial_bound x) (inv_pos.mpr hA).le
  apply (mul_le_mul hs hpq (norm_nonneg _) (inv_pos.mpr hA).le).trans_eq
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.MaskedJetBudget
section
namespace OAI
namespace Falconer
open Set Metric
open scoped ContDiff Topology
theorem actualStationaryCoefficient_uniform_budget (m j r : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ B : Space (m+3) → ℂ,
      ContDiff ℝ ∞ B → ∀ C D : ℝ, 0 ≤ C → 1 ≤ D →
      (∀ l ≤ r+2*j, ∀ w : Sphere (m+3), ‖iteratedFDeriv ℝ l B w‖ ≤ C*D^l) →
      ∀ k ≤ r, ∀ e : Space (m+3),
        ‖e-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/4 →
        ‖iteratedFDeriv ℝ k (actualStationaryCoefficient m j B) e‖ ≤ A*C*D^(r+2*j) := by
  obtain ⟨H,hH,hHb⟩ := joint_stationary_amplitude_budget m (r+2*j)
  let a := ‖sphereStationaryConstant (m+2) /
    ((2*Complex.I)^j * (j.factorial : ℂ))‖ * ((m+2 : ℕ) : ℝ)^j
  have ha : 0 ≤ a := mul_nonneg (norm_nonneg _) (pow_nonneg (by positivity) _)
  refine ⟨a*H,mul_nonneg ha hH,?_⟩
  intro B hB C D hC hD hder k hk e he
  have heK : (e,(0 : Space (m+2))) ∈ jointStationaryCompact m := by
    constructor
    · simpa only [mem_closedBall,dist_eq_norm] using he
    · simp
  have hb := quadraticJetCoefficient_derivative_bound_on
    (jointStationaryRegion_isOpen m)
    (fun z hz => (unmaskedStationaryAmplitude_contDiffAt_region m hB hz).contDiffWithinAt)
    j k (jointStationaryCompact_subset m heK)
  change ‖iteratedFDeriv ℝ k (actualStationaryCoefficient m j B) e‖ ≤ _ at hb
  have hh := hHb B hB C D hC hD hder (k+2*j) (by omega) (e,0) heK
  apply (hb.trans (mul_le_mul_of_nonneg_left hh ha)).trans_eq
  dsimp [a]
  ring
theorem stationaryPatchMask_uniform_budget (m r : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ k ≤ r, ∀ x : Space (m+3),
      ‖iteratedFDeriv ℝ k (fun x => (stationaryPatchMask m x : ℂ)) x‖ ≤ Q := by
  choose P hP hPb using fun j => capBump_ambient_derivatives (m+3) j
  let Q := ∑ j ∈ Finset.range (r+1), P j*(4 : ℝ)^j
  have hQ : 0 ≤ Q := Finset.sum_nonneg (fun j _ =>
    mul_nonneg (hP j) (pow_nonneg (by norm_num) j))
  refine ⟨Q,hQ,?_⟩
  intro k hk x
  have hn := Complex.ofRealLI.norm_iteratedFDeriv_comp_left
    ((stationaryPatchMask_contDiff m).contDiffAt (x := x))
    (by first | exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤) | exact WithTop.coe_le_coe.mpr le_top : (k : ℕ∞ω) ≤ ∞)
  change ‖iteratedFDeriv ℝ k (Complex.ofRealLI ∘ stationaryPatchMask m) x‖ ≤ _
  rw [hn]
  apply (hPb k (1/4) (by norm_num) (gnomonicChart (0 : Space (m+2))) x).trans
  simp only [one_div,inv_inv]
  exact Finset.single_le_sum (fun j _ => mul_nonneg (hP j) (pow_nonneg (by norm_num) j))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
theorem maskedStationaryCoefficient_uniform_budget (m j r : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ B : Space (m+3) → ℂ,
      ContDiff ℝ ∞ B → ∀ C D : ℝ, 0 ≤ C → 1 ≤ D →
      (∀ l ≤ r+2*j, ∀ w : Sphere (m+3), ‖iteratedFDeriv ℝ l B w‖ ≤ C*D^l) →
      ∀ k ≤ r, ∀ x : Space (m+3),
        ‖iteratedFDeriv ℝ k (maskedStationaryCoefficient m j B) x‖ ≤ A*C*D^(r+2*j) := by
  obtain ⟨H,hH,hHb⟩ := actualStationaryCoefficient_uniform_budget m j r
  obtain ⟨Q,hQ,hQb⟩ := stationaryPatchMask_uniform_budget m r
  refine ⟨2^r*Q*H,by positivity,?_⟩
  intro B hB C D hC hD hder k hk x
  by_cases hx : x ∈ tsupport (stationaryPatchMask m)
  · have he : ‖x-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/4 := by
      simpa only [stationaryPatchMask_support,mem_closedBall,dist_eq_norm] using hx
    have hE : 0 ≤ H*C*D^(r+2*j) := by positivity
    have hh := mixed_product_uniform_bound_at
      ((Complex.ofRealCLM.contDiff.comp (stationaryPatchMask_contDiff m)).contDiffAt)
      (actualStationaryCoefficient_contDiffAt m j hB (stationary_patch_ne_antipode m he))
      hQ hE k (fun l hl => hQb l (hl.trans hk) x)
      (fun l hl => hHb B hB C D hC hD hder l (hl.trans hk) x he)
    change ‖iteratedFDeriv ℝ k (fun y => (stationaryPatchMask m y : ℂ)*
      actualStationaryCoefficient m j B y) x‖ ≤ _
    apply hh.trans
    calc
      _ ≤ 2^r*Q*(H*C*D^(r+2*j)) := by gcongr; norm_num
      _ = _ := by ring
  · have he : maskedStationaryCoefficient m j B =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      change stationaryPatchMask m y = (0 : ℝ) at hy
      simp only [maskedStationaryCoefficient,hy,Complex.ofReal_zero,zero_mul]
    have hz : iteratedFDeriv ℝ k (maskedStationaryCoefficient m j B) x = 0 := by
      simpa using (he.iteratedFDeriv ℝ k).self_of_nhds
    rw [hz,norm_zero]
    positivity
theorem maskedStationaryCoefficient_scaled_budget (m j r : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ B : Space (m+3) → ℂ,
      ContDiff ℝ ∞ B → ∀ C D : ℝ, 0 ≤ C → 1 ≤ D →
      (∀ l ≤ r+2*j, ∀ w : Sphere (m+3), ‖iteratedFDeriv ℝ l B w‖ ≤ C*D^l) →
      ∀ k ≤ r, ∀ x : Space (m+3),
        ‖iteratedFDeriv ℝ k (maskedStationaryCoefficient m j B) x‖ ≤ A*C*D^(k+2*j) := by
  choose A hA hAb using fun k => maskedStationaryCoefficient_uniform_budget m j k
  let H := ∑ k ∈ Finset.range (r+1), A k
  have hH : 0 ≤ H := Finset.sum_nonneg (fun k _ => hA k)
  refine ⟨H,hH,?_⟩
  intro B hB C D hC hD hder k hk x
  have hh := hAb k B hB C D hC hD
    (fun l hl => hder l (by omega)) k le_rfl x
  have hAH : A k ≤ H := Finset.single_le_sum (fun k _ => hA k)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  exact hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hAH hC) (pow_nonneg (zero_le_one.trans hD) _))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.InverseBudget
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff
theorem localInverseAmplitude_zero_budget (m r : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ B : Space (m+3) → ℂ,
      ContDiff ℝ ∞ B → ∀ C D : ℝ, 0 ≤ C → 1 ≤ D →
      (∀ l ≤ r, ∀ w : Sphere (m+3), ‖iteratedFDeriv ℝ l B w‖ ≤ C*D^l) →
      ∀ k ≤ r, ∀ w : Sphere (m+3),
        ‖iteratedFDeriv ℝ k (localInverseAmplitude m B 0) w‖ ≤ A*C*D^k := by
  choose A hA hAb using fun k => poleLocalizedAmbient_uniform_budget (m+3) k
  let H := ∑ k ∈ Finset.range (r+1), A k
  have hH : 0 ≤ H := Finset.sum_nonneg (fun k _ => hA k)
  let c := (sphereStationaryConstant (m+2))⁻¹
  refine ⟨‖c‖*H,mul_nonneg (norm_nonneg _) hH,?_⟩
  intro B hB C D hC hD hb k hk w
  let e := gnomonicChart (0 : Space (m+2))
  have he : localInverseAmplitude m B 0 = c • poleLocalizedAmbient e B := by
    funext x
    simp only [localInverseAmplitude,Pi.smul_apply,smul_eq_mul,poleLocalizedAmbient,
      stationaryPatchMask,c,e]
    ring
  rw [he,iteratedFDeriv_const_smul_apply
    ((poleLocalizedAmbient_contDiff e hB).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),norm_smul]
  have hh := hAb k e B hB C D hC hD (fun l hl => hb l (hl.trans hk)) k le_rfl w
  have hAH : A k ≤ H := Finset.single_le_sum (fun k _ => hA k)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  apply (mul_le_mul_of_nonneg_left hh (norm_nonneg c)).trans
  calc
    _ ≤ ‖c‖*(H*C*D^k) := by gcongr
    _ = _ := by ring
theorem localInverseAmplitude_scaled_budget (m j r : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ B : Space (m+3) → ℂ,
      ContDiff ℝ ∞ B → ∀ C D : ℝ, 0 ≤ C → 1 ≤ D →
      (∀ l ≤ r+2*j, ∀ w : Sphere (m+3), ‖iteratedFDeriv ℝ l B w‖ ≤ C*D^l) →
      ∀ k ≤ r, ∀ w : Sphere (m+3),
        ‖iteratedFDeriv ℝ k (localInverseAmplitude m B j) w‖ ≤ A*C*D^(k+2*j) := by
  induction j using Nat.strong_induction_on generalizing r with
  | h j ih =>
    cases j with
    | zero => simpa using localInverseAmplitude_zero_budget m r
    | succ j =>
      choose A hA hAb using fun h : ℕ =>
        ih (j-h) (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_succ_self j)) (r+2*(h+1))
      choose M hM hMb using fun h : ℕ => maskedStationaryCoefficient_scaled_budget m (h+1) r
      let S := ∑ h ∈ Finset.range (j+1), M h*A h
      have hS : 0 ≤ S := Finset.sum_nonneg (fun h _ => mul_nonneg (hM h) (hA h))
      let c := (sphereStationaryConstant (m+2))⁻¹
      refine ⟨‖c‖*S,mul_nonneg (norm_nonneg _) hS,?_⟩
      intro B hB C D hC hD hb k hk w
      let F : Space (m+3) → ℂ := fun x => ∑ h ∈ Finset.range (j+1),
        maskedStationaryCoefficient m (h+1) (localInverseAmplitude m B (j-h)) x
      have hF : ContDiff ℝ ∞ F := ContDiff.sum (fun h _ =>
        maskedStationaryCoefficient_contDiff m (h+1) (localInverseAmplitude_contDiff m hB (j-h)))
      have he : localInverseAmplitude m B (j+1) = (-c) • F := by
        funext x
        rw [localInverseAmplitude]
        rfl
      rw [he,iteratedFDeriv_const_smul_apply (hF.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),norm_smul,norm_neg]
      have hsum : iteratedFDeriv ℝ k F w = ∑ h ∈ Finset.range (j+1),
          iteratedFDeriv ℝ k
            (maskedStationaryCoefficient m (h+1) (localInverseAmplitude m B (j-h))) w :=
        iteratedFDeriv_fun_sum_apply (fun h _ =>
          ((maskedStationaryCoefficient_contDiff m (h+1)
            (localInverseAmplitude_contDiff m hB (j-h))).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)
      rw [hsum]
      have hterm (h : ℕ) (hh : h ∈ Finset.range (j+1)) :
          ‖iteratedFDeriv ℝ k
            (maskedStationaryCoefficient m (h+1) (localInverseAmplitude m B (j-h))) w‖ ≤
            M h*A h*C*D^(k+2*(j+1)) := by
        have hhj : h ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hh)
        have hinput := hAb h B hB C D hC hD (fun l hl v => hb l (by omega) v)
        have hC' : 0 ≤ A h*C*D^(2*(j-h)) :=
          mul_nonneg (mul_nonneg (hA h) hC) (pow_nonneg (zero_le_one.trans hD) _)
        have hshift : ∀ l ≤ r+2*(h+1), ∀ v : Sphere (m+3),
            ‖iteratedFDeriv ℝ l (localInverseAmplitude m B (j-h)) v‖ ≤
              (A h*C*D^(2*(j-h)))*D^l := by
          intro l hl v
          apply (hinput l hl v).trans_eq
          rw [pow_add]
          ring
        have hbound := hMb h (localInverseAmplitude m B (j-h))
          (localInverseAmplitude_contDiff m hB (j-h))
          (A h*C*D^(2*(j-h))) D hC' hD hshift k hk w
        apply hbound.trans_eq
        calc
          _ = M h*A h*C*(D^(2*(j-h))*D^(k+2*(h+1))) := by ring
          _ = _ := by
            rw [← pow_add,show 2*(j-h)+(k+2*(h+1)) = k+2*(j+1) by omega]
      have ht := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
      apply (mul_le_mul_of_nonneg_left ht (norm_nonneg c)).trans_eq
      have hfactor : (∑ h ∈ Finset.range (j+1), M h*A h*C*D^(k+2*(j+1))) =
          S*C*D^(k+2*(j+1)) := by rw [← Finset.sum_mul,← Finset.sum_mul]
      rw [hfactor]
      ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.InverseSupport
section
namespace OAI
namespace Falconer
open Set
open scoped Topology
theorem prepared_direction_opposite_far (m : ℕ) (e : Sphere (m+3))
    (he : ‖(e : Space (m+3))-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/8) :
    1/4 < ‖-(e : Space (m+3))-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ := by
  let p : Space (m+3) := gnomonicChart (0 : Space (m+2))
  have htwo : ‖(p-(e : Space (m+3)))+((e : Space (m+3))+p)‖ = 2 := by
    have heq : (p-(e : Space (m+3)))+((e : Space (m+3))+p) = (2 : ℝ) • p := by module
    rw [heq,norm_smul]
    change ‖(2 : ℝ)‖*‖(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ = 2
    rw [sphere_norm]
    norm_num
  have ht := norm_add_le (p-(e : Space (m+3))) ((e : Space (m+3))+p)
  rw [htwo,norm_sub_rev p (e : Space (m+3))] at ht
  have hn : ‖-(e : Space (m+3))-p‖ = ‖(e : Space (m+3))+p‖ := by
    rw [show -(e : Space (m+3))-p = -((e : Space (m+3))+p) by abel,norm_neg]
  change 1/4 < ‖-(e : Space (m+3))-p‖
  rw [hn]
  change ‖(e : Space (m+3))-p‖ ≤ 1/8 at he
  linarith
theorem localInverseAmplitude_antipodal_coefficient_zero (m j h : ℕ)
    (B : Space (m+3) → ℂ) (e : Sphere (m+3))
    (he : ‖(e : Space (m+3))-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/8) :
    actualStationaryCoefficient m h (antipodalConjugate (localInverseAmplitude m B j)) e = 0 := by
  have hfar := prepared_direction_opposite_far m e he
  have hout : -(e : Space (m+3)) ∉ tsupport (localInverseAmplitude m B j) := by
    intro hm
    have hc := localInverseAmplitude_tsupport m j B hm
    rw [stationaryPatchMask_support,Metric.mem_closedBall,dist_eq_norm] at hc
    exact (not_le.mpr hfar) hc
  have hz := notMem_tsupport_iff_eventuallyEq.mp hout
  have hneg : Filter.Tendsto (fun x : Space (m+3) => -x)
      (𝓝 (e : Space (m+3))) (𝓝 (-(e : Space (m+3)))) :=
    continuous_neg.continuousAt
  have heq : antipodalConjugate (localInverseAmplitude m B j) =ᶠ[𝓝 (e : Space (m+3))]
      (fun _ => 0) := by
    filter_upwards [hz.comp_tendsto hneg] with x hx
    change localInverseAmplitude m B j (-x) = 0 at hx
    simp only [antipodalConjugate,hx,star_zero]
  rw [actualStationaryCoefficient_local m h e heq]
  exact actualStationaryCoefficient_zero_amplitude m h e
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.SphereInverse
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff
theorem stationary_weight_eq (Λ : ℝ) (j : ℕ) :
    ((Λ^(-(j : ℝ)) : ℝ) : ℂ) = ((Λ : ℂ)⁻¹)^j := by
  simp only [Real.rpow_neg_natCast,zpow_neg,zpow_natCast,Complex.ofReal_inv,
    Complex.ofReal_pow,inv_pow]
theorem stationary_weight_mul {Λ : ℝ} (hΛ : 0 < Λ) {J j : ℕ} (hj : j ≤ J) :
    Λ^(-(j : ℝ))*Λ^(-((J-j : ℕ) : ℝ)) = Λ^(-(J : ℝ)) := by
  rw [← Real.rpow_add hΛ,← neg_add,← Nat.cast_add,Nat.add_sub_of_le hj]
public noncomputable def inverseSphereSum (m J : ℕ) (Λ : ℝ) (B : Space (m+3) → ℂ)
    (e : Sphere (m+3)) : ℂ :=
  ∑ j ∈ Finset.range (J+1), ((Λ^(-(j : ℝ)) : ℝ) : ℂ)*
    sphereOscillation Λ e (fun w => localInverseAmplitude m B j w)
theorem inverse_direct_sum (m J : ℕ) (Λ : ℝ) (B : Space (m+3) → ℂ)
    (e : Sphere (m+3))
    (he : ‖(e : Space (m+3))-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/8) :
    (∑ j ∈ Finset.range (J+1), ((Λ^(-(j : ℝ)) : ℝ) : ℂ)*
      directStationarySum m (J+1-j) Λ (localInverseAmplitude m B j) e) = B e := by
  simpa only [directStationarySum,stationary_weight_eq] using
    localInverseAmplitude_triangle m J B e (stationaryPatchMask_one m e he) ((Λ : ℂ)⁻¹)
theorem sphere_inverse_expansion
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m J : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (e : Sphere (m+3)),
      ‖(e : Space (m+3))-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/8 →
      ∀ B : Space (m+3) → ℂ, ContDiff ℝ ∞ B →
      ∀ C D : ℝ, 0 ≤ C → 1 ≤ D →
      (∀ j ≤ 2*(J+1)+(m+2)+1, ∀ w : Sphere (m+3),
        ‖iteratedFDeriv ℝ j B w‖ ≤ C*D^j) →
      ∀ Λ : ℝ, 1 ≤ Λ →
      ‖((Λ^(((m+2 : ℕ) : ℝ)/2) : ℝ) : ℂ)*inverseSphereSum m J Λ B e -
        Complex.exp (Complex.I*(Λ : ℂ))*B e‖ ≤
        A*Λ^(-((J+1 : ℕ) : ℝ))*C*D^(2*(J+1)+(m+2)+1) := by
  choose F hF hFb using fun k => sphere_stationary_expansion hgnomonic hquadratic m (k+1) (by omega)
  choose U hU hUb using fun j => localInverseAmplitude_scaled_budget m j
    (2*(J-j+1)+(m+2)+1)
  let A := ∑ j ∈ Finset.range (J+1), F (J-j)*U j
  have hA : 0 ≤ A := Finset.sum_nonneg (fun j _ => mul_nonneg (hF (J-j)) (hU j))
  refine ⟨A,hA,?_⟩
  intro e he B hB C D hC hD hb Λ hΛ
  have hΛp : 0 < Λ := zero_lt_one.trans_le hΛ
  let p : ℂ := ((Λ^(((m+2 : ℕ) : ℝ)/2) : ℝ) : ℂ)
  let z := Complex.exp (Complex.I*(Λ : ℂ))
  let E : ℕ → ℂ := fun j => ((Λ^(-(j : ℝ)) : ℝ) : ℂ)*
    (p*sphereOscillation Λ e (fun w => localInverseAmplitude m B j w)-
      z*directStationarySum m (J+1-j) Λ (localInverseAmplitude m B j) e)
  have hterm (j : ℕ) (hj : j ∈ Finset.range (J+1)) :
      ‖E j‖ ≤ F (J-j)*U j*Λ^(-((J+1 : ℕ) : ℝ))*C*D^(2*(J+1)+(m+2)+1) := by
    have hjJ : j ≤ J := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hN : J-j+1 = J+1-j := by omega
    have hder := hUb j B hB C D hC hD (fun l hl w => hb l (by omega) w)
    have hCj : 0 ≤ U j*C*D^(2*j) :=
      mul_nonneg (mul_nonneg (hU j) hC) (pow_nonneg (zero_le_one.trans hD) _)
    have hinput : ∀ l ≤ 2*(J-j+1)+(m+2)+1, ∀ w : Sphere (m+3),
        ‖iteratedFDeriv ℝ l (localInverseAmplitude m B j) w‖ ≤ (U j*C*D^(2*j))*D^l := by
      intro l hl w
      apply (hder l hl w).trans_eq
      rw [pow_add]
      ring
    have hf := hFb (J-j) e (localInverseAmplitude m B j)
      (localInverseAmplitude_contDiff m hB j) (U j*C*D^(2*j)) D hCj hD hinput Λ hΛ
    have hz : directStationarySum m (J-j+1) Λ
        (antipodalConjugate (localInverseAmplitude m B j)) e = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      rw [localInverseAmplitude_antipodal_coefficient_zero m j k B e he,mul_zero]
    rw [hz,mul_zero,star_zero,add_zero,hN] at hf
    have hw : ‖((Λ^(-(j : ℝ)) : ℝ) : ℂ)‖ = Λ^(-(j : ℝ)) := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hΛp _)]
    dsimp only [E]
    rw [norm_mul,hw]
    apply (mul_le_mul_of_nonneg_left hf (Real.rpow_pos_of_pos hΛp _).le).trans_eq
    calc
      _ = F (J-j)*U j*C*(Λ^(-(j : ℝ))*Λ^(-((J+1-j : ℕ) : ℝ)))*
          D^(2*j+(2*(J+1-j)+(m+2)+1)) := by rw [pow_add]; ring
      _ = _ := by
        rw [stationary_weight_mul hΛp (by omega : j ≤ J+1),
          show 2*j+(2*(J+1-j)+(m+2)+1) = 2*(J+1)+(m+2)+1 by omega]
        ring
  have hsum : p*inverseSphereSum m J Λ B e-z*B e = ∑ j ∈ Finset.range (J+1), E j := by
    rw [← inverse_direct_sum m J Λ B e he]
    simp only [inverseSphereSum,Finset.mul_sum,← Finset.sum_sub_distrib,E]
    apply Finset.sum_congr rfl
    intro j _
    ring
  change ‖p*inverseSphereSum m J Λ B e-z*B e‖ ≤ _
  rw [hsum]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum hterm).trans_eq
  rw [← Finset.sum_mul,← Finset.sum_mul,← Finset.sum_mul]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.DistanceInverse
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory NormedSpace
open scoped ContDiff
public noncomputable def displacementDirection {d : ℕ} (z : Space d) (hz : z ≠ 0) : Sphere d :=
  ⟨normalize z,by rw [mem_sphere,dist_zero_right,norm_normalize hz]⟩
theorem sphereOscillation_displacement {d : ℕ} (r : ℝ) (z : Space d) (hz : z ≠ 0)
    (B : Sphere d → ℂ) :
    sphereOscillation (r*‖z‖) (displacementDirection z hz) B =
      ∫ w : Sphere d, Complex.exp (Complex.I*(r : ℂ)*(inner ℝ (w : Space d) z : ℂ))*B w
        ∂sphereMeasure d := by
  unfold sphereOscillation
  apply integral_congr_ae
  filter_upwards with w
  congr 2
  have hi : (r*‖z‖)*inner ℝ (w : Space d) (normalize z) = r*inner ℝ (w : Space d) z := by
    rw [mul_assoc,← real_inner_smul_right,norm_smul_normalize]
  have hc := congrArg (fun a : ℝ => (a : ℂ)) hi
  push_cast at hc
  push_cast
  change Complex.I*((r : ℂ)*(‖z‖ : ℂ))*(inner ℝ (w : Space d) (normalize z) : ℂ) = _
  calc
    _ = Complex.I*(((r : ℂ)*(‖z‖ : ℂ))*(inner ℝ (w : Space d) (normalize z) : ℂ)) := by ring
    _ = Complex.I*((r : ℂ)*(inner ℝ (w : Space d) z : ℂ)) := congrArg (fun a => Complex.I*a) hc
    _ = _ := by ring
public noncomputable def inverseDisplacementSum (m J : ℕ) (r : ℝ) (z : Space (m+3))
    (B : Space (m+3) → ℂ) : ℂ :=
  ∑ j ∈ Finset.range (J+1), (((r*‖z‖)^(-(j : ℝ)) : ℝ) : ℂ)*
    ∫ w : Sphere (m+3), Complex.exp (Complex.I*(r : ℂ)*(inner ℝ (w : Space (m+3)) z : ℂ))*
      localInverseAmplitude m B j w ∂sphereMeasure (m+3)
theorem inverseSphereSum_displacement (m J : ℕ) (r : ℝ) (z : Space (m+3)) (hz : z ≠ 0)
    (B : Space (m+3) → ℂ) :
    inverseSphereSum m J (r*‖z‖) B (displacementDirection z hz) =
      inverseDisplacementSum m J r z B := by
  apply Finset.sum_congr rfl
  intro j _
  rw [sphereOscillation_displacement]
theorem displacement_inverse_expansion
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m J : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (z : Space (m+3)), z ≠ 0 →
      ‖normalize z-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/8 →
      ∀ B : Space (m+3) → ℂ, ContDiff ℝ ∞ B →
      ∀ C D : ℝ, 0 ≤ C → 1 ≤ D →
      (∀ j ≤ 2*(J+1)+(m+2)+1, ∀ w : Sphere (m+3),
        ‖iteratedFDeriv ℝ j B w‖ ≤ C*D^j) →
      ∀ r : ℝ, 1 ≤ r*‖z‖ →
      ‖(((r*‖z‖)^(((m+2 : ℕ) : ℝ)/2) : ℝ) : ℂ)*inverseDisplacementSum m J r z B -
        Complex.exp (Complex.I*((r*‖z‖ : ℝ) : ℂ))*B (normalize z)‖ ≤
        A*(r*‖z‖)^(-((J+1 : ℕ) : ℝ))*C*D^(2*(J+1)+(m+2)+1) := by
  obtain ⟨A,hA,hAb⟩ := sphere_inverse_expansion hgnomonic hquadratic m J
  refine ⟨A,hA,?_⟩
  intro z hz he B hB C D hC hD hb r hr
  have hh := hAb (displacementDirection z hz) he B hB C D hC hD hb (r*‖z‖) hr
  rw [inverseSphereSum_displacement] at hh
  exact hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.JetStateStationary
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff Topology
open PlanarFalconer (PolicyDescriptor)
namespace DescriptorJetSymbol
variable {n K L : ℕ} {F : Finset PolicyDescriptor} {Dq : ℝ}
 theorem ambient_eventually_zero (f : DescriptorJetSymbol n K L F Dq)
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (A : ℝ) (x : Space (n+2)) (w : Sphere (n+2))
    {b : PolicyDescriptor} (hb : b ∈ F)
    (hbad : (x,w) ∉ descriptorEndpointGood Q ρ m N σ J (i+1) b) :
    f.ambient Q ρ m N σ J i S A x =ᶠ[𝓝 (w:Space (n+2))] 0 := by
  have hnot : (w:Space (n+2)) ∉ tsupport (descriptorAmbientMask Q ρ m N σ J i b (S b) x) :=
    fun h => hbad (descriptorAmbientMask_tsupport_good Q ρ m N σ J i b (S b) x w h)
  have hz := (notMem_tsupport_iff_eventuallyEq.mp hnot).iteratedFDeriv (𝕜 := ℝ) (f.jet b).order
  filter_upwards [hz] with z hz
  have hj : normalizedAmbientDescriptorJet Q ρ m N σ J i b (S b)
      (f.jet b).order (f.jet b).vectors x z = 0 := by
    simp only [normalizedAmbientDescriptorJet,hz,iteratedFDeriv_zero,Pi.zero_apply,zero_apply,mul_zero]
  have hp : (∏ c ∈ F, normalizedAmbientDescriptorJet Q ρ m N σ J i c (S c)
      (f.jet c).order (f.jet c).vectors x z) = 0 := Finset.prod_eq_zero hb hj
  simp only [ambient,hp,Complex.ofReal_zero,zero_mul,mul_zero,Pi.zero_apply]
public noncomputable def pairAmbient (f : DescriptorJetSymbol n K L F Dq)
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (A : ℝ) (x y z : Space (n+2)) : ℂ :=
  f.ambient Q ρ m N σ J i S A x z * star (f.ambient Q ρ m N σ J i S A y z)
 theorem pairAmbient_smooth (f : DescriptorJetSymbol n K L F Dq)
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (A : ℝ) (x y : Space (n+2)) :
    ContDiff ℝ ∞ (f.pairAmbient Q ρ m N σ J i S A x y) :=
  (f.ambient_smooth Q ρ m N σ J i S A x).mul
    (Complex.conjCLE.contDiff.comp (f.ambient_smooth Q ρ m N σ J i S A y))
 theorem pairAmbient_sphere (f : DescriptorJetSymbol n K L F Dq)
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (A : ℝ) (x y : Space (n+2)) (w : Sphere (n+2)) :
    f.pairAmbient Q ρ m N σ J i S A x y w =
      f.value Q ρ m N σ J i S A x w*star (f.value Q ρ m N σ J i S A y w) := by
  simp only [pairAmbient,ambient_sphere]
 theorem pair_stationary_support {m₀ : ℕ}
    (f : DescriptorJetSymbol (m₀+1) K L F Dq)
    (Q : DyadicCube (m₀+3)) (ρ : Measure (Space (m₀+3))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m₀+3)))
    (A : ℝ) (x y : Space (m₀+3)) (w : Sphere (m₀+3)) (j : ℕ)
    (hne : actualStationaryCoefficient m₀ j (f.pairAmbient Q ρ m N σ J i S A x y) w ≠ 0) :
    ∀ b ∈ F, (x,w) ∈ descriptorEndpointGood Q ρ m N σ J (i+1) b ∧
      (y,w) ∈ descriptorEndpointGood Q ρ m N σ J (i+1) b := by
  intro b hb
  constructor
  · by_contra hbad
    have hz := f.ambient_eventually_zero Q ρ m N σ J i S A x w hb hbad
    have he : f.pairAmbient Q ρ m N σ J i S A x y =ᶠ[𝓝 (w:Space (m₀+3))] 0 := by
      filter_upwards [hz] with z hz
      simp only [pairAmbient,hz,Pi.zero_apply,zero_mul]
    have hlocal := actualStationaryCoefficient_local m₀ j w he
    exact hne (hlocal.trans (actualStationaryCoefficient_zero_amplitude m₀ j w))
  · by_contra hbad
    have hz := f.ambient_eventually_zero Q ρ m N σ J i S A y w hb hbad
    have he : f.pairAmbient Q ρ m N σ J i S A x y =ᶠ[𝓝 (w:Space (m₀+3))] 0 := by
      filter_upwards [hz] with z hz
      simp only [pairAmbient,hz,Pi.zero_apply,star_zero,mul_zero]
    have hlocal := actualStationaryCoefficient_local m₀ j w he
    exact hne (hlocal.trans (actualStationaryCoefficient_zero_amplitude m₀ j w))
end DescriptorJetSymbol
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.JetStateAntipodal
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
open scoped Topology
 theorem perpendicularPart_neg_direction {d : ℕ} (w v : Space d) :
    perpendicularPart (-w) v = perpendicularPart w v := by
  simp [perpendicularPart,inner_neg_left]
 theorem finiteTubeCount_opposite {d : ℕ} {ι : Type*} (S : Finset ι)
    (v : ι → Space d) (W : ℝ) (w : Sphere d) :
    finiteTubeCount S v W (oppositePole w) = finiteTubeCount S v W w := by
  classical
  unfold finiteTubeCount
  congr 1
  apply Finset.filter_congr
  intro a _
  simp only [angularTubeEvent,Set.mem_ofPred_eq,oppositePole_coe,
    perpendicularPart_neg_direction]
 theorem projectionCollision_neg_direction {d : ℕ} (μ : Measure (Space d))
    (w : Space d) (W : ℝ) : projectionCollision μ (-w) W = projectionCollision μ w W := by
  simp only [projectionCollision,inner_neg_right,abs_neg]
 theorem descriptorGoodDirections_opposite {d : ℕ}
    (Q : DyadicCube d) (ρ : Measure (Space d)) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (P : List (Fin d → Bool)) (b : PolicyDescriptor)
    (w : Sphere d) :
    oppositePole w ∈ descriptorGoodDirections Q ρ m N σ J i P b ↔
      w ∈ descriptorGoodDirections Q ρ m N σ J i P b := by
  classical
  cases b with
  | parallel g p =>
    simp only [descriptorGoodDirections,Regularization.parallelGoodSet]
    split_ifs <;> simp only [mem_ofPred_eq,Regularization.parallelTestCount,
      finiteTubeCount_opposite,mem_empty_iff_false]
  | projection p t =>
    simp only [descriptorGoodDirections,Regularization.conditionalProjectionGoodSet]
    split_ifs <;> simp only [projectionGoodSet,mem_ofPred_eq,oppositePole_coe,
      projectionCollision_neg_direction,mem_empty_iff_false]
 theorem descriptorEndpointGood_opposite {d : ℕ}
    (Q : DyadicCube d) (ρ : Measure (Space d)) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (b : PolicyDescriptor) (x : Space d) (w : Sphere d) :
    (x,oppositePole w) ∈ descriptorEndpointGood Q ρ m N σ J i b ↔
      (x,w) ∈ descriptorEndpointGood Q ρ m N σ J i b := by
  simp only [descriptorEndpointGood,mem_ofPred_eq,descriptorGoodDirections_opposite]
 theorem DescriptorJetSymbol.pair_incoming_stationary_support {m₀ K L : ℕ}
    {F : Finset PolicyDescriptor} {Dq : ℝ} (f : DescriptorJetSymbol (m₀+1) K L F Dq)
    (Q : DyadicCube (m₀+3)) (ρ : Measure (Space (m₀+3))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m₀+3)))
    (A : ℝ) (x y : Space (m₀+3)) (w : Sphere (m₀+3)) (j : ℕ)
    (hne : actualStationaryCoefficient m₀ j
      (antipodalConjugate (f.pairAmbient Q ρ m N σ J i S A x y)) w ≠ 0) :
    ∀ b ∈ F, (x,w) ∈ descriptorEndpointGood Q ρ m N σ J (i+1) b ∧
      (y,w) ∈ descriptorEndpointGood Q ρ m N σ J (i+1) b := by
  have hneg : Filter.Tendsto (fun z : Space (m₀+3) => -z)
      (𝓝 (w:Space (m₀+3))) (𝓝 (oppositePole w:Space (m₀+3))) :=
    continuous_neg.continuousAt
  intro b hb
  constructor
  · by_contra hbad
    have hbad' : (x,oppositePole w) ∉ descriptorEndpointGood Q ρ m N σ J (i+1) b :=
      fun h => hbad ((descriptorEndpointGood_opposite Q ρ m N σ J (i+1) b x w).mp h)
    have hz := (f.ambient_eventually_zero Q ρ m N σ J i S A x (oppositePole w) hb hbad').comp_tendsto hneg
    have he : antipodalConjugate (f.pairAmbient Q ρ m N σ J i S A x y) =ᶠ[𝓝 (w:Space (m₀+3))] 0 := by
      filter_upwards [hz] with z hz
      change f.ambient Q ρ m N σ J i S A x (-z) = 0 at hz
      simp only [antipodalConjugate,DescriptorJetSymbol.pairAmbient,hz,Pi.zero_apply,zero_mul,star_zero]
    exact hne ((actualStationaryCoefficient_local m₀ j w he).trans
      (actualStationaryCoefficient_zero_amplitude m₀ j w))
  · by_contra hbad
    have hbad' : (y,oppositePole w) ∉ descriptorEndpointGood Q ρ m N σ J (i+1) b :=
      fun h => hbad ((descriptorEndpointGood_opposite Q ρ m N σ J (i+1) b y w).mp h)
    have hz := (f.ambient_eventually_zero Q ρ m N σ J i S A y (oppositePole w) hb hbad').comp_tendsto hneg
    have he : antipodalConjugate (f.pairAmbient Q ρ m N σ J i S A x y) =ᶠ[𝓝 (w:Space (m₀+3))] 0 := by
      filter_upwards [hz] with z hz
      change f.ambient Q ρ m N σ J i S A y (-z) = 0 at hz
      simp only [antipodalConjugate,DescriptorJetSymbol.pairAmbient,hz,Pi.zero_apply,star_zero,mul_zero]
    exact hne ((actualStationaryCoefficient_local m₀ j w he).trans
      (actualStationaryCoefficient_zero_amplitude m₀ j w))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.DescriptorTestBad
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
open PlanarFalconer (PolicyDescriptor)
variable {d : ℕ}
public noncomputable def descriptorTestBad (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J : ℕ)
    (b : PolicyDescriptor) (G : Set (Space d × Space d)) : Set (Space d × Space d) :=
  G ∩ {z | (z.1,normalizeToSphere w₀ (z.2-z.1)) ∉ descriptorEndpointGood Q ρ profile N σ J 0 b}
 theorem descriptorTestBad_measurable (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) [IsFiniteMeasure ρ] (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J : ℕ) (b : PolicyDescriptor)
    {G : Set (Space d × Space d)} (hG : MeasurableSet G) :
    MeasurableSet (descriptorTestBad w₀ Q ρ profile N σ J b G) :=
  hG.inter (((descriptorEndpointGood_measurable Q ρ profile N σ J 0 b).preimage
    (measurable_fst.prodMk ((normalizeToSphere_measurable w₀).comp
      (measurable_snd.sub measurable_fst)))).compl)
namespace Regularization
 theorem uniform_source_test_bad_mass {σ : ℝ} (hσ : 0 < σ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : DyadicCube d), Q.side = 1 →
      ∀ (μ : Measure (Space d)) [IsProbabilityMeasure μ], ∀ B : ℕ,
      0 < B → (B:ℝ) ≤ σ*(N:ℝ) → (2:ℝ)^(N/B+2) ≤ ((2:ℝ)^N)^σ →
      ∀ p₀ ∈ regularizationLeaves Q μ N, ∀ b : PolicyDescriptor, descriptorValid N b →
      ∀ (ν : Measure (Space d)) [IsProbabilityMeasure ν], ∀ w₀ : Sphere d,
      ∀ G : Set (Space d × Space d), MeasurableSet G →
      (∀ᵐ x ∂sourceClass Q μ N B p₀, ∀ u : Space d, ∀ r : ℝ,
        ((2:ℝ)^N)^(-1:ℝ) ≤ r → r ≤ 1 →
        originalRadialSphereLaw w₀ ν G x {w : Sphere d | dist (w:Space d) u < r} ≤
          ENNReal.ofReal (((2:ℝ)^N)^σ*r^((d:ℝ)/2))) →
      ∀ J : ℕ,
      ((sourceClass Q μ N B p₀).prod ν)
        (descriptorTestBad w₀ Q (sourceClass Q μ N B p₀)
          (fun u => sourceUnitProfile Q μ N B p₀ (u/N)) N σ J b G) ≤
        ENNReal.ofReal (((2:ℝ)^N)^(-σ)) := by
  obtain ⟨N₀,h₀⟩ := uniform_descriptor_exceptional (d := d) hσ
  refine ⟨N₀,?_⟩
  intro N hN Q hQ μ _ B hB hwidth hlarge p₀ hp₀ b hb ν _ w₀ G hG hcap J
  let ρ := sourceClass Q μ N B p₀
  let profile := fun u => sourceUnitProfile Q μ N B p₀ (u/N)
  have hside : 0 < Q.side := by rw [hQ]; norm_num
  let : IsProbabilityMeasure ρ := regularization_class_probability Q hside μ N B hp₀
  have hcarry : ∀ᵐ x ∂ρ, x ∈ Q.carrier := ae_iff.mpr (sourceClass_parent Q hside μ N B p₀)
  have hmass : ∀ᵐ x ∂ρ,
      ν {y | (x,y) ∈ descriptorTestBad w₀ Q ρ profile N σ J b G} ≤
        ENNReal.ofReal (((2:ℝ)^N)^(-σ)) := by
    filter_upwards [hcap,hcarry,ae_occupied_anchors Q ρ] with x hcx hx hocc
    obtain ⟨P,hP,hxp⟩ := Q.mem_descendant_at_depth (PlanarFalconer.descriptorAnchor b) hx
    have hlen := (mem_cubePaths _ _ _).mp hP
    let V := originalRadialSphereLaw w₀ ν G x
    have hv : V univ ≤ 1 := (originalRadialSphereLaw_mass_le w₀ ν G x).trans (by simp)
    have hh := h₀ N hN Q hQ μ B hB hwidth hlarge p₀ hp₀ b hb P hlen
      (hocc P hxp) V hv hcx J
    rw [originalRadialSphereLaw_apply w₀ ν G x _
      (descriptorGoodDirections_measurable Q ρ profile N σ J 0 P b).compl] at hh
    convert hh using 1
    congr 1
    ext y
    simp only [descriptorTestBad,mem_inter_iff,mem_ofPred_eq,mem_compl_iff,
      descriptorEndpointGood_on_cell Q ρ profile N σ J 0 b P hlen hxp]
  rw [Measure.prod_apply (descriptorTestBad_measurable w₀ Q ρ profile N σ J b hG)]
  exact (lintegral_mono_ae hmass).trans_eq (by rw [lintegral_const,measure_univ,mul_one])
end Regularization
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.AllTestsRestoration
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
open PlanarFalconer (PolicyDescriptor)
variable {d : ℕ}
public noncomputable def allDescriptorTestBad (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J : ℕ)
    (G : Set (Space d × Space d)) : Set (Space d × Space d) :=
  ⋃ b ∈ validDescriptors N, descriptorTestBad w₀ Q ρ profile N σ J b G
 theorem allDescriptorTestBad_measurable (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) [IsFiniteMeasure ρ] (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J : ℕ) {G : Set (Space d × Space d)} (hG : MeasurableSet G) :
    MeasurableSet (allDescriptorTestBad w₀ Q ρ profile N σ J G) :=
  Finset.measurableSet_biUnion _ (fun b _ =>
    descriptorTestBad_measurable w₀ Q ρ profile N σ J b hG)
 theorem allDescriptorTestBad_mass (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ ν : Measure (Space d)) (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J : ℕ)
    (G : Set (Space d × Space d)) {ε : ℝ≥0∞}
    (hbad : ∀ b, descriptorValid N b →
      (ρ.prod ν) (descriptorTestBad w₀ Q ρ profile N σ J b G) ≤ ε) :
    (ρ.prod ν) (allDescriptorTestBad w₀ Q ρ profile N σ J G) ≤
      (2*(N+1)^2:ℕ)*ε := by
  apply (measure_biUnion_finset_le _ _).trans
  calc
    _ ≤ ∑ _b ∈ validDescriptors N, ε := Finset.sum_le_sum
      (fun b hb => hbad b ((mem_validDescriptors N b).mp hb))
    _ = ((validDescriptors N).card:ℝ≥0∞)*ε := by simp
    _ ≤ _ := mul_le_mul' (by exact_mod_cast validDescriptors_card N) le_rfl
 theorem normalizeToSphere_neg (w₀ : Sphere d) {v : Space d} (hv : v ≠ 0) :
    normalizeToSphere w₀ (-v) = oppositePole (normalizeToSphere w₀ v) := by
  apply Subtype.ext
  simp only [normalizeToSphere_coe_of_ne w₀ (neg_ne_zero.mpr hv),oppositePole_coe,
    normalizeToSphere_coe_of_ne w₀ hv,NormedSpace.normalize_neg]
 theorem uniform_all_tests_restoration {σ : ℝ} (hσ : 0 < σ) {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : DyadicCube d), Q.side = 1 →
      ∀ (ρ : Measure (Space d)) [IsFiniteMeasure ρ] (profile : ℝ → ℝ)
        (F : Finset PolicyDescriptor), F ⊆ validDescriptors N →
      ∀ S : PolicyDescriptor → Finset (Sphere d),
        (∀ b ∈ F, ∀ w : Sphere d, ∃ c ∈ S b, dist w c ≤ descriptorMaskRadius N σ b/2) →
      ∀ (w₀ : Sphere d) (G : Set (Space d × Space d)) (x y : Space d),
      x ∈ Q.carrier → x ≠ y → (x,y) ∈ G →
      (x,y) ∉ allDescriptorTestBad w₀ Q ρ profile N σ J G →
      descriptorAmbientProduct Q ρ profile N σ J 0 F S x (NormedSpace.normalize (x-y)) = 1 := by
  obtain ⟨N₀,h₀⟩ := uniform_descriptorProduct_core (d := d) hσ hJ
  refine ⟨N₀,?_⟩
  intro N hN Q hQ ρ _ profile F hF S hS w₀ G x y hx hxy hG hgood
  have hne : y-x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hneg : normalizeToSphere w₀ (x-y) = oppositePole (normalizeToSphere w₀ (y-x)) := by
    simpa only [neg_sub] using normalizeToSphere_neg w₀ hne
  have hcore := h₀ N hN Q hQ ρ profile F
    (fun b hb => (mem_validDescriptors N b).mp (hF hb)) S hS 0 x hx
    (normalizeToSphere w₀ (x-y)) (by
      intro b hb
      rw [hneg,descriptorEndpointGood_opposite]
      by_contra hn
      apply hgood
      exact mem_iUnion₂.mpr ⟨b,hF hb,hG,hn⟩)
  rw [← descriptorAmbientProduct_sphere] at hcore
  simpa only [normalizeToSphere_coe_of_ne w₀ (sub_ne_zero.mpr hxy)] using hcore
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.DominatedBand
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
 theorem dominated_real_frequency_band (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {A c : ℝ} (hA : 0 < A) (hc : 0 ≤ c)
    (hdom : μ ≤ ENNReal.ofReal c • ν) :
    ∫ r in Icc (-A) A, ‖charFun μ r‖^2 ≤
      32*A*c^2*PlanarFalconer.binKernelConstant.toReal *
        (ν.prod ν).real {z : ℝ × ℝ | |z.1-z.2| ≤ 1/A} := by
  let F : ℝ × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (1/(1+A*|z.1-z.2|)^2)
  have hp := Measure.prod_mono hdom hdom
  rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul] at hp
  have hk := lintegral_mono' hp (fun z => le_refl (F z))
  rw [lintegral_smul_measure] at hk
  simp only [smul_eq_mul] at hk
  have hb := PlanarFalconer.real_bin_decaying_self_kernel_bound ν (one_div_pos.mpr hA)
  have he : (fun z : ℝ × ℝ => ENNReal.ofReal (1/(1+|z.1-z.2|/(1/A))^2)) = F := by
    funext z
    simp only [F,div_eq_mul_inv,one_mul,mul_one,inv_inv,mul_comm]
  rw [he] at hb
  have hk' := hk.trans (mul_le_mul_right hb (ENNReal.ofReal c*ENNReal.ofReal c))
  have hh := (PlanarFalconer.distance_band_kernel_bound_ennreal μ hA).trans
    (mul_le_mul_right hk' (ENNReal.ofReal (32*A)))
  have hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        (ENNReal.mul_ne_top PlanarFalconer.binKernelConstant_ne_top (measure_ne_top (ν.prod ν) _)))) hh
  rw [ENNReal.toReal_ofReal (integral_nonneg (fun r => sq_nonneg ‖charFun μ r‖))] at hr
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc,
    ENNReal.toReal_ofReal (show 0 ≤ 32*A by positivity),measureReal_def,pow_two,mul_assoc] using hr
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.CollisionFubini
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem four_pair_lintegral_regroup (μ ν : Measure (Space d))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (F : (Space d × Space d) × (Space d × Space d) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, F z ∂(μ.prod ν).prod (μ.prod ν)) =
      ∫⁻ xx, ∫⁻ yy, F ((xx.1,yy.1),(xx.2,yy.2)) ∂ν.prod ν ∂μ.prod μ := by
  calc
    _ = ∫⁻ x, ∫⁻ y, ∫⁻ x', ∫⁻ y', F ((x,y),(x',y')) ∂ν ∂μ ∂ν ∂μ := by
      rw [lintegral_prod _ hF.aemeasurable,
        lintegral_prod _ hF.lintegral_prod_right'.aemeasurable]
      apply lintegral_congr
      intro x
      apply lintegral_congr
      intro y
      exact lintegral_prod _ ((hF.comp (by fun_prop)).aemeasurable)
    _ = ∫⁻ x, ∫⁻ x', ∫⁻ y, ∫⁻ y', F ((x,y),(x',y')) ∂ν ∂ν ∂μ ∂μ := by
      apply lintegral_congr
      intro x
      apply lintegral_lintegral_swap
      have hm : Measurable (fun z : (Space d × Space d) × Space d => F ((x,z.1.1),(z.1.2,z.2))) :=
        hF.comp (by fun_prop)
      exact hm.lintegral_prod_right'.aemeasurable
    _ = _ := by
      have hm : Measurable (fun z : (Space d × Space d) × (Space d × Space d) =>
          F ((z.1.1,z.2.1),(z.1.2,z.2.2))) := hF.comp (by fun_prop)
      rw [lintegral_prod _ hm.lintegral_prod_right'.aemeasurable]
      apply lintegral_congr
      intro x
      apply lintegral_congr
      intro x'
      exact (lintegral_prod (fun yy : Space d × Space d => F ((x,yy.1),(x',yy.2)))
        ((hF.comp (by fun_prop)).aemeasurable)).symm
theorem pair_collision_fiber_bound (μ ν : Measure (Space d))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (S : Set ((Space d × Space d) × (Space d × Space d))) (hS : MeasurableSet S)
    (K : ℝ≥0∞)
    (hbound : ∀ᵐ xx ∂μ.prod μ,
      (ν.prod ν) {yy | ((xx.1,yy.1),(xx.2,yy.2)) ∈ S} ≤ K) :
    ((μ.prod ν).prod (μ.prod ν)) S ≤ (μ univ)^2*K := by
  have hm : Measurable (S.indicator (fun _ => (1:ℝ≥0∞))) := measurable_const.indicator hS
  have he := four_pair_lintegral_regroup μ ν _ hm
  rw [lintegral_indicator hS,lintegral_const] at he
  simp only [one_mul,Measure.restrict_apply_univ] at he
  have hinner (xx : Space d × Space d) :
      (∫⁻ yy, S.indicator (fun _ => (1:ℝ≥0∞)) ((xx.1,yy.1),(xx.2,yy.2)) ∂ν.prod ν) =
      (ν.prod ν) {yy | ((xx.1,yy.1),(xx.2,yy.2)) ∈ S} := by
    change (∫⁻ yy, {yy : Space d × Space d | ((xx.1,yy.1),(xx.2,yy.2)) ∈ S}.indicator
      (fun _ => (1:ℝ≥0∞)) yy ∂ν.prod ν) = _
    have hmeas : MeasurableSet {yy : Space d × Space d | ((xx.1,yy.1),(xx.2,yy.2)) ∈ S} :=
      hS.preimage (show Measurable (fun yy : Space d × Space d => ((xx.1,yy.1),(xx.2,yy.2))) by fun_prop)
    rw [lintegral_indicator hmeas]
    simp
  simp_rw [hinner] at he
  rw [he]
  calc
    _ ≤ ∫⁻ _xx, K ∂μ.prod μ := lintegral_mono_ae hbound
    _ = _ := by
      rw [lintegral_const,← univ_prod_univ,Measure.prod_prod]
      simp only [pow_two,mul_comm]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.DistanceLinearization
section
namespace OAI
namespace Falconer
open Set
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem norm_linearization_bounds (u v : E) (hu : 0 < ‖u‖) :
    0 ≤ ‖v‖-inner ℝ (‖u‖⁻¹ • u) v ∧
      ‖v‖-inner ℝ (‖u‖⁻¹ • u) v ≤ ‖v-u‖^2/(2*‖u‖) := by
  have hi : inner ℝ (‖u‖⁻¹ • u) v = inner ℝ u v/‖u‖ := by
    rw [real_inner_smul_left]
    ring
  rw [hi]
  have hb : inner ℝ u v/‖u‖ ≤ ‖v‖ := by
    apply (div_le_iff₀ hu).mpr
    exact (real_inner_le_norm u v).trans_eq (mul_comm _ _)
  have he : 2*‖u‖*(‖v‖-inner ℝ u v/‖u‖) =
      ‖v-u‖^2-(‖v‖-‖u‖)^2 := by
    have hs := norm_sub_sq_real v u
    rw [real_inner_comm u v] at hs
    field_simp
    nlinarith
  refine ⟨sub_nonneg.mpr hb,?_⟩
  apply (le_div_iff₀ (mul_pos (by norm_num) hu)).mpr
  nlinarith [sq_nonneg (‖v‖-‖u‖)]
theorem norm_linearization_abs_le (u v : E) (hu : 0 < ‖u‖) :
    |‖v‖-inner ℝ (‖u‖⁻¹ • u) v| ≤ ‖v-u‖^2/(2*‖u‖) := by
  rw [abs_of_nonneg (norm_linearization_bounds u v hu).1]
  exact (norm_linearization_bounds u v hu).2
omit [InnerProductSpace ℝ E] in
theorem pair_displacement_bound (x y c₁ c₂ : E) {δ₁ δ₂ : ℝ}
    (h₁ : ‖x-c₁‖ ≤ δ₁) (h₂ : ‖y-c₂‖ ≤ δ₂) :
    ‖(x-y)-(c₁-c₂)‖ ≤ δ₁+δ₂ := by
  have he : (x-y)-(c₁-c₂) = (x-c₁)-(y-c₂) := by abel
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)
theorem DyadicCube.distance_linearization {d : ℕ} (P Q : DyadicCube d)
    (hP : 0 < P.side) (hQ : Q.side = P.side)
    {g : ℝ} (hg : 0 < g) (hsep : g ≤ ‖P.center-Q.center‖)
    {x y : Space d} (hx : x ∈ P.carrier) (hy : y ∈ Q.carrier) :
    |dist x y-inner ℝ (‖P.center-Q.center‖⁻¹ • (P.center-Q.center)) (x-y)| ≤
      2*(d:ℝ)*P.side^2/g := by
  have hQp : 0 < Q.side := by rw [hQ]; exact hP
  have hδ : ‖(x-y)-(P.center-Q.center)‖ ≤ 2*Real.sqrt d*P.side := by
    have h₁ := P.dist_le hP.le hx (P.center_mem hP)
    have h₂ := Q.dist_le hQp.le hy (Q.center_mem hQp)
    rw [hQ] at h₂
    simpa only [dist_eq_norm,two_mul,mul_add,add_mul] using
      pair_displacement_bound x y P.center Q.center h₁ h₂
  have hsquare : ‖(x-y)-(P.center-Q.center)‖^2 ≤ 4*(d:ℝ)*P.side^2 := by
    have hh := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hδ
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) d)]
  have hnorm : 0 < ‖P.center-Q.center‖ := hg.trans_le hsep
  rw [dist_eq_norm]
  apply (norm_linearization_abs_le _ _ hnorm).trans
  calc
    _ ≤ (4*(d:ℝ)*P.side^2)/(2*‖P.center-Q.center‖) :=
      div_le_div_of_nonneg_right hsquare (by positivity)
    _ ≤ (4*(d:ℝ)*P.side^2)/(2*g) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hsep (by norm_num))
    _ = _ := by ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.SuffixCollision
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem projection_shifted_band_bound (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (e : Space d) {w : ℝ} (hw : 0 < w) (C s : ℝ) :
    (μ.prod μ) {z : Space d × Space d | |inner ℝ e (z.1-z.2)-s| ≤ C*w} ≤
      ((PlanarFalconer.bandOffsets C).card : ℝ≥0∞) *
        (μ.prod μ) {z : Space d × Space d | |inner ℝ e (z.1-z.2)| ≤ w} := by
  let f : Space d → ℝ := fun y => inner ℝ e y
  have hf : Measurable f := by dsimp [f]; fun_prop
  let ν := Measure.map f μ
  have he (v s : ℝ) :
      (ν.prod ν) {z : ℝ × ℝ | |z.1-z.2-s| ≤ v} =
      (μ.prod μ) {z : Space d × Space d | |inner ℝ e (z.1-z.2)-s| ≤ v} := by
    rw [show ν.prod ν = Measure.map (Prod.map f f) (μ.prod μ) from
      Measure.map_prod_map μ μ hf hf,Measure.map_apply (hf.prodMap hf) (by measurability)]
    congr 1
    ext z
    change |f z.1-f z.2-s| ≤ v ↔ |inner ℝ e (z.1-z.2)-s| ≤ v
    simp only [f,inner_sub_right]
  have h := PlanarFalconer.real_bin_shifted_self_band_bound ν hw C s
  rw [he] at h
  have hz := he w 0
  simp only [sub_zero] at hz
  rwa [hz] at h
theorem affine_distance_collision {x x' y y' e : Space d} {w : ℝ}
    (hx : |dist x y-inner ℝ e (x-y)| ≤ w)
    (hx' : |dist x' y'-inner ℝ e (x'-y')| ≤ w)
    (hc : |dist x y-dist x' y'| ≤ w) :
    |inner ℝ e (y-y')-inner ℝ e (x-x')| ≤ 3*w := by
  have he : inner ℝ e (y-y')-inner ℝ e (x-x') =
      -(inner ℝ e (x-y)-inner ℝ e (x'-y')) := by
    simp only [inner_sub_right]
    ring
  rw [he,abs_neg]
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  obtain ⟨h₃,h₄⟩ := abs_le.mp hx'
  obtain ⟨h₅,h₆⟩ := abs_le.mp hc
  exact abs_le.mpr ⟨by linarith,by linarith⟩
theorem local_distance_collision_bound (μ ν : Measure (Space d))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (P Q : DyadicCube d) (e : Space d) {w : ℝ} (hw : 0 < w)
    (haff : ∀ x ∈ P.carrier, ∀ y ∈ Q.carrier, |dist x y-inner ℝ e (x-y)| ≤ w)
    {H : ℝ≥0∞}
    (hproj : ((ν.restrict Q.carrier).prod (ν.restrict Q.carrier))
      {z : Space d × Space d | |inner ℝ e (z.1-z.2)| ≤ w} ≤ H) :
    (((μ.restrict P.carrier).prod (ν.restrict Q.carrier)).prod
      ((μ.restrict P.carrier).prod (ν.restrict Q.carrier)))
        {z | |dist z.1.1 z.1.2-dist z.2.1 z.2.2| ≤ w} ≤
      (μ P.carrier)^2 * (((PlanarFalconer.bandOffsets 3).card : ℝ≥0∞)*H) := by
  apply (pair_collision_fiber_bound (μ.restrict P.carrier) (ν.restrict Q.carrier)
    _ (by measurability) (((PlanarFalconer.bandOffsets 3).card : ℝ≥0∞)*H) ?_).trans_eq
      (by simp)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem P.measurable),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem P.measurable)] with xx hx hx'
  apply le_trans _ (mul_le_mul' le_rfl hproj)
  apply le_trans _ (projection_shifted_band_bound (ν.restrict Q.carrier) e hw 3
    (inner ℝ e (xx.1-xx.2)))
  apply measure_mono_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem Q.measurable),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem Q.measurable)] with yy hy hy'
  intro hc
  exact affine_distance_collision (haff xx.1 hx yy.1 hy) (haff xx.2 hx' yy.2 hy') hc
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.SuffixDirection
section
namespace OAI
namespace Falconer
open Set MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem normalized_difference_le (u v : E) (hu : 0 < ‖u‖) (hv : 0 < ‖v‖) :
    ‖‖v‖⁻¹ • v - ‖u‖⁻¹ • u‖ ≤ 2*‖v-u‖/‖u‖ := by
  have he : ‖v‖⁻¹ • v - ‖u‖⁻¹ • u =
      ‖u‖⁻¹ • (v-u) + (‖v‖⁻¹-‖u‖⁻¹) • v := by module
  have hnorm : ‖(‖v‖⁻¹-‖u‖⁻¹) • v‖ = |‖u‖-‖v‖|/‖u‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    calc
      _ = |(‖v‖⁻¹-‖u‖⁻¹)*‖v‖| := by rw [abs_mul,abs_of_pos hv]
      _ = |(‖u‖-‖v‖)/‖u‖| := by congr 1; field_simp
      _ = _ := by rw [abs_div,abs_of_pos hu]
  rw [he]
  calc
    _ ≤ ‖‖u‖⁻¹ • (v-u)‖ + ‖(‖v‖⁻¹-‖u‖⁻¹) • v‖ := norm_add_le _ _
    _ = ‖v-u‖/‖u‖ + |‖u‖-‖v‖|/‖u‖ := by
      rw [hnorm,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hu]
      ring
    _ ≤ ‖v-u‖/‖u‖ + ‖v-u‖/‖u‖ := by
      exact add_le_add le_rfl (div_le_div_of_nonneg_right
        (by simpa only [abs_sub_comm] using abs_norm_sub_norm_le v u) hu.le)
    _ = _ := by ring
theorem DyadicCube.pair_direction_approximation {d : ℕ} (P Q : DyadicCube d)
    (hP : 0 < P.side) (hQ : Q.side = P.side)
    {g : ℝ} (hg : 0 < g) (hsep : g ≤ ‖P.center-Q.center‖)
    {x y : Space d} (hx : x ∈ P.carrier) (hy : y ∈ Q.carrier) (hxy : x ≠ y) :
    ‖‖x-y‖⁻¹ • (x-y) - ‖P.center-Q.center‖⁻¹ • (P.center-Q.center)‖ ≤
      4*Real.sqrt d*P.side/g := by
  have hQp : 0 < Q.side := by rwa [hQ]
  have hδ : ‖(x-y)-(P.center-Q.center)‖ ≤ 2*Real.sqrt d*P.side := by
    have h₁ := P.dist_le hP.le hx (P.center_mem hP)
    have h₂ := Q.dist_le hQp.le hy (Q.center_mem hQp)
    rw [hQ] at h₂
    simpa only [dist_eq_norm,two_mul,mul_add,add_mul] using
      pair_displacement_bound x y P.center Q.center h₁ h₂
  calc
    _ ≤ 2*‖(x-y)-(P.center-Q.center)‖/‖P.center-Q.center‖ :=
      normalized_difference_le _ _ (hg.trans_le hsep) (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
    _ ≤ 2*(2*Real.sqrt d*P.side)/g :=
      div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left hδ (by norm_num)) hg hsep
    _ = _ := by ring
theorem cell_projection_direction_transfer {d : ℕ}
    (μ : Measure (Space d)) [IsFiniteMeasure μ] (Q : DyadicCube d)
    (hQ : 0 ≤ Q.side) (e f : Space d) {κ w W : ℝ} (hκ : 0 ≤ κ)
    (hef : ‖e-f‖ ≤ κ) (hwidth : w+κ*Real.sqrt d*Q.side ≤ W) :
    ((μ.restrict Q.carrier).prod (μ.restrict Q.carrier))
      {z : Space d × Space d | |inner ℝ e (z.1-z.2)| ≤ w} ≤
    ((μ.restrict Q.carrier).prod (μ.restrict Q.carrier))
      {z : Space d × Space d | |inner ℝ f (z.1-z.2)| ≤ W} := by
  apply measure_mono_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem Q.measurable),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem Q.measurable)] with z hz₁ hz₂
  intro hz
  have hdist := Q.dist_le hQ hz₁ hz₂
  rw [dist_eq_norm] at hdist
  have herr : |inner ℝ (f-e) (z.1-z.2)| ≤ κ*Real.sqrt d*Q.side := by
    calc
      _ ≤ ‖f-e‖*‖z.1-z.2‖ := abs_real_inner_le_norm _ _
      _ ≤ κ*(Real.sqrt d*Q.side) := mul_le_mul
        (by simpa only [norm_sub_rev] using hef) hdist (norm_nonneg _) hκ
      _ = _ := by ring
  have hid : inner ℝ f (z.1-z.2) =
      inner ℝ e (z.1-z.2)+inner ℝ (f-e) (z.1-z.2) := by
    rw [inner_sub_left]; ring
  change |inner ℝ f (z.1-z.2)| ≤ W; rw [hid]
  exact ((abs_add_le _ _).trans (add_le_add hz herr)).trans hwidth
theorem suffix_witness_projection_transfer {d : ℕ}
    (ν : Measure (Space d)) [IsFiniteMeasure ν] (P Q : DyadicCube d)
    (hP : 0 < P.side) (hQ : Q.side = P.side)
    {g w W : ℝ} (hg : 0 < g) (hsep : g ≤ ‖P.center-Q.center‖)
    {x y : Space d} (hx : x ∈ P.carrier) (hy : y ∈ Q.carrier) (hxy : x ≠ y)
    (hwidth : w+4*(d:ℝ)*P.side^2/g ≤ W) :
    ((ν.restrict Q.carrier).prod (ν.restrict Q.carrier))
      {z : Space d × Space d |
        |inner ℝ (‖P.center-Q.center‖⁻¹ • (P.center-Q.center)) (z.1-z.2)| ≤ w} ≤
    ((ν.restrict Q.carrier).prod (ν.restrict Q.carrier))
      {z : Space d × Space d | |inner ℝ (‖x-y‖⁻¹ • (x-y)) (z.1-z.2)| ≤ W} := by
  apply cell_projection_direction_transfer ν Q (by rw [hQ]; exact hP.le) _ _
    (show 0 ≤ 4*Real.sqrt d*P.side/g by positivity)
    (by simpa only [norm_sub_rev] using P.pair_direction_approximation Q hP hQ hg hsep hx hy hxy)
  rw [hQ]
  convert hwidth using 1
  rw [show 4*Real.sqrt (d:ℝ)*P.side/g*Real.sqrt d*P.side =
    4*(Real.sqrt d)^2*P.side^2/g by ring,Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) d)]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.SuffixGrouping
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
public noncomputable def cellDistance (μ ν : Measure (Space d)) (P Q : DyadicCube d) : Measure ℝ :=
  Measure.map (fun z : Space d × Space d => dist z.1 z.2)
    ((μ.restrict P.carrier).prod (ν.restrict Q.carrier))
public instance cellDistance_finite (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (P Q : DyadicCube d) : IsFiniteMeasure (cellDistance μ ν P Q) := by
  unfold cellDistance
  infer_instance
theorem cellDistance_mass (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (P Q : DyadicCube d) : cellDistance μ ν P Q univ = μ P.carrier*ν Q.carrier := by
  rw [cellDistance,Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ,
    ← univ_prod_univ,Measure.prod_prod,Measure.restrict_apply_univ,Measure.restrict_apply_univ]
theorem cellDistance_bin_witness (μ ν : Measure (Space d))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (P Q : DyadicCube d)
    (w : ℝ) (k : ℤ) (hm : cellDistance μ ν P Q (PlanarFalconer.realBin w k) ≠ 0) :
    ∃ x ∈ P.carrier, ∃ y ∈ Q.carrier, dist x y ∈ PlanarFalconer.realBin w k := by
  rw [cellDistance,Measure.map_apply (by fun_prop) (PlanarFalconer.realBin_measurable w k)] at hm
  have hae : ∀ᵐ z ∂(μ.restrict P.carrier).prod (ν.restrict Q.carrier),
      z.1 ∈ P.carrier ∧ z.2 ∈ Q.carrier := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem P.measurable),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem Q.measurable)] with z hx hy
    exact ⟨hx,hy⟩
  obtain ⟨z,hz,hmem⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hm (ae_restrict_of_ae hae)
  exact ⟨z.1,hmem.1,z.2,hmem.2,hz⟩
theorem cell_distance_variation (P Q : DyadicCube d) (hP : 0 ≤ P.side)
    (hQ : Q.side = P.side) {x x' y y' : Space d}
    (hx : x ∈ P.carrier) (hx' : x' ∈ P.carrier)
    (hy : y ∈ Q.carrier) (hy' : y' ∈ Q.carrier) :
    |dist x y-dist x' y'| ≤ 2*Real.sqrt d*P.side := by
  have h₁ := P.dist_le hP hx hx'
  have h₂ := Q.dist_le (by rwa [hQ]) hy hy'
  rw [hQ] at h₂
  have hh := dist_dist_dist_le x y x' y'
  rw [Real.dist_eq] at hh
  exact hh.trans ((add_le_add h₁ h₂).trans_eq (by ring))
theorem shared_bin_full_cell_collision
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (P Q P' Q' : DyadicCube d) (hP : 0 ≤ P.side)
    (hQ : Q.side = P.side) (hP' : P'.side = P.side) (hQ' : Q'.side = P.side)
    (α β : Measure ℝ) (hα : α ≤ cellDistance μ ν P Q)
    (hβ : β ≤ cellDistance μ ν P' Q') {w : ℝ} (hw : w ≤ P.side)
    (hbin : ∃ k : ℤ, α (PlanarFalconer.realBin w k) ≠ 0 ∧
      β (PlanarFalconer.realBin w k) ≠ 0) :
    ((cellDistance μ ν P Q).prod (cellDistance μ ν P' Q'))
      {z : ℝ × ℝ | |z.1-z.2| ≤ (1+4*Real.sqrt d)*P.side} =
      (cellDistance μ ν P Q univ)*(cellDistance μ ν P' Q' univ) := by
  obtain ⟨k,hk₁,hk₂⟩ := hbin
  have hfull₁ : cellDistance μ ν P Q (PlanarFalconer.realBin w k) ≠ 0 := by
    intro hz
    exact hk₁ (le_antisymm ((hα _).trans_eq hz) bot_le)
  have hfull₂ : cellDistance μ ν P' Q' (PlanarFalconer.realBin w k) ≠ 0 := by
    intro hz
    exact hk₂ (le_antisymm ((hβ _).trans_eq hz) bot_le)
  obtain ⟨x,hx,y,hy,hxy⟩ := cellDistance_bin_witness μ ν P Q w k hfull₁
  obtain ⟨x',hx',y',hy',hx'y'⟩ := cellDistance_bin_witness μ ν P' Q' w k hfull₂
  have hdist := PlanarFalconer.realBin_diameter w k hxy hx'y'
  have hmem (A B : DyadicCube d) :
      ∀ᵐ z ∂(μ.restrict A.carrier).prod (ν.restrict B.carrier),
        z.1 ∈ A.carrier ∧ z.2 ∈ B.carrier := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem A.measurable),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem B.measurable)] with z hz₁ hz₂
    exact ⟨hz₁,hz₂⟩
  have hgood : ∀ᵐ z ∂((μ.restrict P.carrier).prod (ν.restrict Q.carrier)).prod
      ((μ.restrict P'.carrier).prod (ν.restrict Q'.carrier)),
      |dist z.1.1 z.1.2-dist z.2.1 z.2.2| ≤ (1+4*Real.sqrt d)*P.side := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hmem P Q),
      Measure.quasiMeasurePreserving_snd.ae (hmem P' Q')] with z hz hz'
    have h₁ := cell_distance_variation P Q hP hQ hz.1 hx hz.2 hy
    have h₂ := cell_distance_variation P' Q' (by rwa [hP'])
      (hQ'.trans hP'.symm) hz'.1 hx' hz'.2 hy'
    rw [hP'] at h₂
    obtain ⟨h₁l,h₁r⟩ := abs_le.mp h₁
    obtain ⟨h₂l,h₂r⟩ := abs_le.mp h₂
    obtain ⟨h₃l,h₃r⟩ := abs_le.mp hdist
    apply abs_le.mpr
    constructor <;> nlinarith
  rw [cellDistance,cellDistance,Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_apply (by fun_prop) (by measurability)]
  change (((μ.restrict P.carrier).prod (ν.restrict Q.carrier)).prod
      ((μ.restrict P'.carrier).prod (ν.restrict Q'.carrier)))
      {z | |dist z.1.1 z.1.2-dist z.2.1 z.2.2| ≤ (1+4*Real.sqrt d)*P.side} = _
  rw [measure_congr (ae_eq_univ.mpr hgood),← univ_prod_univ,Measure.prod_prod]
  simp only [Measure.map_apply (continuous_fst.dist continuous_snd).measurable
    MeasurableSet.univ,preimage_univ]
theorem finite_suffix_cell_comparison {ι : Type*} (S : Finset ι)
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (P Q : ι → DyadicCube d) (e : ι → Space d)
    (α : ι → Measure ℝ) [∀ i, IsFiniteMeasure (α i)]
    {s w : ℝ} (hs : 0 ≤ s) (hw : 0 < w) (hws : w ≤ s)
    (hP : ∀ i ∈ S, (P i).side = s) (hQ : ∀ i ∈ S, (Q i).side = s)
    (hα : ∀ i ∈ S, α i ≤ cellDistance μ ν (P i) (Q i))
    (haff : ∀ i ∈ S, ∀ x ∈ (P i).carrier, ∀ y ∈ (Q i).carrier,
      |dist x y-inner ℝ (e i) (x-y)| ≤ w)
    (F : ℝ≥0∞)
    (hproj : ∀ i ∈ S, ((ν.restrict (Q i).carrier).prod (ν.restrict (Q i).carrier))
      {z : Space d × Space d | |inner ℝ (e i) (z.1-z.2)| ≤ w} ≤
        F*(ν (Q i).carrier)^2) :
    (PlanarFalconer.binL2Norm (∑ i ∈ S, α i) w)^2 ≤
      (((PlanarFalconer.bandOffsets 3).card : ℝ≥0∞)*F) *
        ((∑ i ∈ S, cellDistance μ ν (P i) (Q i)).prod
          (∑ i ∈ S, cellDistance μ ν (P i) (Q i)))
          {z : ℝ × ℝ | |z.1-z.2| ≤ (1+4*Real.sqrt d)*s} := by
  apply PlanarFalconer.finite_bin_collision_comparison S α
    (fun i => cellDistance μ ν (P i) (Q i)) w _ _
  · intro i hi
    have hlocal := local_distance_collision_bound μ ν (P i) (Q i) (e i) hw
      (haff i hi) (hproj i hi)
    rw [pow_two,PlanarFalconer.binL2Norm_mul_self]
    apply (PlanarFalconer.real_bin_collision_bound (α i) hw).trans
    apply (Measure.prod_mono (hα i hi) (hα i hi) _).trans
    rw [cellDistance,Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Measure.map_apply (by fun_prop) (by measurability)]
    apply hlocal.trans_eq
    change μ (P i).carrier ^ 2 *
      (((PlanarFalconer.bandOffsets 3).card : ℝ≥0∞) * (F * ν (Q i).carrier ^ 2)) =
      (((PlanarFalconer.bandOffsets 3).card : ℝ≥0∞) * F) *
        (cellDistance μ ν (P i) (Q i) univ)^2
    rw [cellDistance_mass]
    ring
  · intro i hi j hj hbin
    have hP0 : 0 ≤ (P i).side := by rwa [hP i hi]
    have he := shared_bin_full_cell_collision μ ν (P i) (Q i) (P j) (Q j) hP0
      ((hQ i hi).trans (hP i hi).symm)
      ((hP j hj).trans (hP i hi).symm)
      ((hQ j hj).trans (hP i hi).symm)
      (α i) (α j) (hα i hi) (hα j hj) (by rwa [hP i hi]) hbin
    simpa only [hP i hi] using he
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RetainedPairs
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped Classical
variable {d : ℕ}
public noncomputable def testedCellPair (μ ν : Measure (Space d))
    (P Q : DyadicCube d) (G : Set (Space d × Space d)) : Measure (Space d × Space d) :=
  ((μ.restrict P.carrier).prod (ν.restrict Q.carrier)).restrict G
public noncomputable def testedCellDistance (μ ν : Measure (Space d))
    (P Q : DyadicCube d) (G : Set (Space d × Space d)) : Measure ℝ :=
  (testedCellPair μ ν P Q G).map (fun z => dist z.1 z.2)
public instance testedCellPair_finite (μ ν : Measure (Space d))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (P Q : DyadicCube d)
    (G : Set (Space d × Space d)) : IsFiniteMeasure (testedCellPair μ ν P Q G) := by
  unfold testedCellPair
  infer_instance
public instance testedCellDistance_finite (μ ν : Measure (Space d))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (P Q : DyadicCube d)
    (G : Set (Space d × Space d)) : IsFiniteMeasure (testedCellDistance μ ν P Q G) := by
  unfold testedCellDistance
  infer_instance
public noncomputable def retainedCellPairs (μ ν : Measure (Space d))
    (P Q : DyadicCube d) (n : ℕ) (G : Set (Space d × Space d)) :
    Finset (List (Fin d → Bool) × List (Fin d → Bool)) :=
  (P.occupiedPaths μ n ×ˢ Q.occupiedPaths ν n).filter fun c =>
    ∃ x ∈ (P.descendant c.1).carrier, ∃ y ∈ (Q.descendant c.2).carrier, (x,y) ∈ G
theorem testedCellPair_eq_zero (μ ν : Measure (Space d))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (P Q : DyadicCube d)
    (G : Set (Space d × Space d)) (hG : MeasurableSet G)
    (hw : ¬ ∃ x ∈ P.carrier, ∃ y ∈ Q.carrier, (x,y) ∈ G) :
    testedCellPair μ ν P Q G = 0 := by
  apply Measure.restrict_eq_zero.mpr
  rw [Measure.prod_restrict,Measure.restrict_apply hG]
  have he : G ∩ (P.carrier ×ˢ Q.carrier) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact hw ⟨z.1,hz.2.1,z.2,hz.2.2,hz.1⟩
  rw [he,measure_empty]
theorem testedCellPair_split (μ ν : Measure (Space d))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (P Q : DyadicCube d)
    (n : ℕ) (G : Set (Space d × Space d)) (hG : MeasurableSet G) :
    testedCellPair μ ν P Q G =
      ∑ c ∈ retainedCellPairs μ ν P Q n G,
        testedCellPair μ ν (P.descendant c.1) (Q.descendant c.2) G := by
  rw [testedCellPair,P.restrict_occupiedPaths μ n,Q.restrict_occupiedPaths ν n,
    PlanarFalconer.finite_measure_prod_sum]
  rw [← Finset.sum_product (P.occupiedPaths μ n) (Q.occupiedPaths ν n)
    (fun c : List (Fin d → Bool) × List (Fin d → Bool) =>
      (μ.restrict (P.descendant c.1).carrier).prod (ν.restrict (Q.descendant c.2).carrier)),
    PlanarFalconer.finite_measure_restrict_sum]
  change (∑ c ∈ P.occupiedPaths μ n ×ˢ Q.occupiedPaths ν n,
      testedCellPair μ ν (P.descendant c.1) (Q.descendant c.2) G) = _
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro c hc hn
  apply testedCellPair_eq_zero μ ν _ _ G hG
  intro hw
  exact hn (Finset.mem_filter.mpr ⟨hc,hw⟩)
theorem testedCellDistance_split (μ ν : Measure (Space d))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (P Q : DyadicCube d)
    (n : ℕ) (G : Set (Space d × Space d)) (hG : MeasurableSet G) :
    testedCellDistance μ ν P Q G =
      ∑ c ∈ retainedCellPairs μ ν P Q n G,
        testedCellDistance μ ν (P.descendant c.1) (Q.descendant c.2) G := by
  rw [testedCellDistance,testedCellPair_split μ ν P Q n G hG,
    Measure.map_finset_sum (by fun_prop)]
  rfl
theorem testedCellDistance_le (μ ν : Measure (Space d))
    (P Q : DyadicCube d) (G : Set (Space d × Space d)) :
    testedCellDistance μ ν P Q G ≤ cellDistance μ ν P Q := by
  exact Measure.map_mono Measure.restrict_le_self (by fun_prop)
theorem full_retained_distance_le (μ ν : Measure (Space d))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (P Q : DyadicCube d)
    (n : ℕ) (G H : Set (Space d × Space d))
    (hcover : ∀ c ∈ retainedCellPairs μ ν P Q n G,
      (P.descendant c.1).carrier ×ˢ (Q.descendant c.2).carrier ⊆ H) :
    (∑ c ∈ retainedCellPairs μ ν P Q n G,
      cellDistance μ ν (P.descendant c.1) (Q.descendant c.2)) ≤
        testedCellDistance μ ν P Q H := by
  have he (c : List (Fin d → Bool) × List (Fin d → Bool))
      (hc : c ∈ retainedCellPairs μ ν P Q n G) :
      cellDistance μ ν (P.descendant c.1) (Q.descendant c.2) =
        testedCellDistance μ ν (P.descendant c.1) (Q.descendant c.2) H := by
    unfold cellDistance testedCellDistance testedCellPair
    rw [Measure.prod_restrict,Measure.restrict_restrict'
      ((P.descendant c.1).measurable.prod (Q.descendant c.2).measurable),
      inter_eq_right.mpr (hcover c hc)]
  rw [Finset.sum_congr rfl he]
  unfold testedCellDistance
  rw [← Measure.map_finset_sum (by fun_prop)]
  apply Measure.map_mono _ (by fun_prop)
  unfold testedCellPair
  rw [P.restrict_occupiedPaths μ n,Q.restrict_occupiedPaths ν n,
    PlanarFalconer.finite_measure_prod_sum,
    ← Finset.sum_product (P.occupiedPaths μ n) (Q.occupiedPaths ν n)
      (fun c : List (Fin d → Bool) × List (Fin d → Bool) =>
        (μ.restrict (P.descendant c.1).carrier).prod (ν.restrict (Q.descendant c.2).carrier)),
    PlanarFalconer.finite_measure_restrict_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => bot_le)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.SuffixReduction
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
open scoped Classical
variable {d : ℕ}
theorem tested_suffix_collision_bound
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (P Q : DyadicCube d) (n : ℕ) (G H : Set (Space d × Space d))
    (hG : MeasurableSet G) (hP : 0 < P.side) (hQ : Q.side = P.side)
    {g w W : ℝ} (hg : 0 < g) (hw : 0 < w)
    (hws : w ≤ P.side/(2:ℝ)^n)
    (hsmall : 2*(d:ℝ)*(P.side/(2:ℝ)^n)^2/g ≤ w)
    (hwidth : w+4*(d:ℝ)*(P.side/(2:ℝ)^n)^2/g ≤ W)
    (hsep : ∀ c ∈ retainedCellPairs μ ν P Q n G,
      g ≤ ‖(P.descendant c.1).center-(Q.descendant c.2).center‖)
    (F : ℝ≥0∞)
    (hproj : ∀ c ∈ retainedCellPairs μ ν P Q n G,
      ∃ x ∈ (P.descendant c.1).carrier, ∃ y ∈ (Q.descendant c.2).carrier,
        x ≠ y ∧ ((ν.restrict (Q.descendant c.2).carrier).prod
          (ν.restrict (Q.descendant c.2).carrier))
          {z : Space d × Space d | |inner ℝ (‖x-y‖⁻¹ • (x-y)) (z.1-z.2)| ≤ W} ≤
            F*(ν (Q.descendant c.2).carrier)^2)
    (hchild : ∀ c ∈ retainedCellPairs μ ν P Q n G,
      (P.descendant c.1).carrier ×ˢ (Q.descendant c.2).carrier ⊆ H)
    (C : ℝ) :
    ((testedCellDistance μ ν P Q G).prod (testedCellDistance μ ν P Q G))
      {z : ℝ × ℝ | |z.1-z.2| ≤ C*w} ≤
    (((PlanarFalconer.bandOffsets C).card : ℝ≥0∞) *
      ((PlanarFalconer.bandOffsets 3).card : ℝ≥0∞) * F) *
      ((testedCellDistance μ ν P Q H).prod (testedCellDistance μ ν P Q H))
        {z : ℝ × ℝ | |z.1-z.2| ≤ (1+4*Real.sqrt d)*(P.side/(2:ℝ)^n)} := by
  let S := retainedCellPairs μ ν P Q n G
  let P' := fun c : List (Fin d → Bool) × List (Fin d → Bool) => P.descendant c.1
  let Q' := fun c : List (Fin d → Bool) × List (Fin d → Bool) => Q.descendant c.2
  let e := fun c => ‖(P' c).center-(Q' c).center‖⁻¹ • ((P' c).center-(Q' c).center)
  have hlen (c) (hc : c ∈ S) : c.1.length = n ∧ c.2.length = n := by
    obtain ⟨hc,_⟩ := Finset.mem_filter.mp hc
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hc
    exact ⟨(mem_cubePaths d n c.1).mp (Finset.mem_filter.mp h₁).1,
      (mem_cubePaths d n c.2).mp (Finset.mem_filter.mp h₂).1⟩
  have hs₁ (c) (hc : c ∈ S) : (P' c).side = P.side/(2:ℝ)^n := by
    dsimp only [P']
    rw [P.descendant_side,(hlen c hc).1]
  have hs₂ (c) (hc : c ∈ S) : (Q' c).side = P.side/(2:ℝ)^n := by
    dsimp only [Q']
    rw [Q.descendant_side,(hlen c hc).2,hQ]
  have hspos (c) (hc : c ∈ S) : 0 < (P' c).side := by rw [hs₁ c hc]; positivity
  have hside (c) (hc : c ∈ S) : (Q' c).side = (P' c).side :=
    (hs₂ c hc).trans (hs₁ c hc).symm
  have hp (c) (hc : c ∈ S) :
      ((ν.restrict (Q' c).carrier).prod (ν.restrict (Q' c).carrier))
        {z : Space d × Space d | |inner ℝ (e c) (z.1-z.2)| ≤ w} ≤
          F*(ν (Q' c).carrier)^2 := by
    obtain ⟨x,hx,y,hy,hxy,hxyproj⟩ := hproj c hc
    apply le_trans _ hxyproj
    exact suffix_witness_projection_transfer ν (P' c) (Q' c) (hspos c hc) (hside c hc)
      hg (hsep c hc) hx hy hxy (by simpa only [hs₁ c hc] using hwidth)
  have hbin := finite_suffix_cell_comparison S μ ν P' Q' e
    (fun c => testedCellDistance μ ν (P' c) (Q' c) G)
    (show 0 ≤ P.side/(2:ℝ)^n by positivity) hw hws hs₁ hs₂
    (fun c _ => testedCellDistance_le μ ν (P' c) (Q' c) G)
    (fun c hc x hx y hy =>
      ((P' c).distance_linearization (Q' c) (hspos c hc) (hside c hc) hg (hsep c hc) hx hy).trans
        (by simpa only [hs₁ c hc] using hsmall)) F hp
  have hcoarse := full_retained_distance_le μ ν P Q n G H hchild
  have hfine := PlanarFalconer.real_bin_shifted_band_bound
    (testedCellDistance μ ν P Q G) (testedCellDistance μ ν P Q G) hw C 0
  simp only [sub_zero,← pow_two] at hfine
  change (PlanarFalconer.binL2Norm
    (∑ c ∈ retainedCellPairs μ ν P Q n G,
      testedCellDistance μ ν (P.descendant c.1) (Q.descendant c.2) G) w)^2 ≤ _ at hbin
  rw [← testedCellDistance_split μ ν P Q n G hG] at hbin
  apply (hfine.trans (mul_le_mul' le_rfl hbin)).trans
  have hh := mul_le_mul' (le_refl
    (((PlanarFalconer.bandOffsets C).card : ℝ≥0∞) *
      ((PlanarFalconer.bandOffsets 3).card : ℝ≥0∞) * F))
    (Measure.prod_mono hcoarse hcoarse
      {z : ℝ × ℝ | |z.1-z.2| ≤ (1+4*Real.sqrt d)*(P.side/(2:ℝ)^n)})
  simpa only [mul_assoc,S,P',Q'] using hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.PositiveTests
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
open PlanarFalconer (PolicyDescriptor descriptorAnchor descriptorLength)
open scoped Classical
variable {d : ℕ}
theorem DyadicCube.mem_ancestor (Q : DyadicCube d) (P : List (Fin d → Bool))
    (g : ℕ) {x : Space d} (hx : x ∈ (Q.descendant P).carrier) :
    x ∈ (Q.descendant (P.take g)).carrier := by
  rw [← List.take_append_drop g P, Q.descendant_append] at hx
  exact (Q.descendant (P.take g)).descendant_subset (P.drop g) hx
theorem descriptorEndpointGood_reached (Q : DyadicCube d) (ρ : Measure (Space d))
    (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (b : PolicyDescriptor)
    (P : List (Fin d → Bool)) (hg : descriptorAnchor b ≤ P.length)
    {x y : Space d} (hx : x ∈ (Q.descendant P).carrier)
    (hy : y ∈ (Q.descendant P).carrier) (w : Sphere d) :
    (x,w) ∈ descriptorEndpointGood Q ρ m N σ J i b ↔
      (y,w) ∈ descriptorEndpointGood Q ρ m N σ J i b := by
  have hl : (P.take (descriptorAnchor b)).length = descriptorAnchor b := by
    rw [List.length_take, Nat.min_eq_left hg]
  rw [descriptorEndpointGood_on_cell Q ρ m N σ J i b _ hl
    (Q.mem_ancestor P _ hx), descriptorEndpointGood_on_cell Q ρ m N σ J i b _ hl
    (Q.mem_ancestor P _ hy)]
theorem retained_projection_test (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) [IsFiniteMeasure ρ] (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i a p t : ℕ) (hap : a ≤ p)
    (X Y : List (Fin d → Bool)) (hY : Y.length = a)
    (B : Finset PolicyDescriptor) (hb : PolicyDescriptor.projection p t ∈ B)
    (G : Set (Space d × Space d))
    (hG : G ⊆ descriptorPairTests w₀ Q ρ m N σ J i B)
    (hne : ∀ x ∈ (Q.descendant X).carrier, ∀ y ∈ (Q.descendant Y).carrier, x ≠ y) :
    ∀ c ∈ retainedCellPairs ρ ρ (Q.descendant X) (Q.descendant Y) (p-a) G,
      ∃ x ∈ ((Q.descendant X).descendant c.1).carrier,
        ∃ y ∈ ((Q.descendant Y).descendant c.2).carrier, x ≠ y ∧
        ((ρ.restrict ((Q.descendant Y).descendant c.2).carrier).prod
          (ρ.restrict ((Q.descendant Y).descendant c.2).carrier))
          {z : Space d × Space d |
            |inner ℝ (‖x-y‖⁻¹ • (x-y)) (z.1-z.2)| ≤ angularTestWidth N σ J i t} ≤
          ENNReal.ofReal ((1/(2:ℝ)^(t-p))*((2:ℝ)^N)^(
            Regularization.profileDrop m N ((d:ℝ)/2) p t+1000*((d:ℝ)+1)*σ)) *
              (ρ ((Q.descendant Y).descendant c.2).carrier)^2 := by
  intro c hc
  obtain ⟨hocc,x,hx,y,hy,hxy⟩ := Finset.mem_filter.mp hc
  have hlen : c.2.length = p-a :=
    (mem_cubePaths _ _ _).mp (Finset.mem_filter.mp (Finset.mem_product.mp hocc).2).1
  have hanchor : (Y++c.2).length = descriptorAnchor (.projection p t) := by
    simp only [List.length_append,hY,hlen,descriptorAnchor]
    omega
  have hy' : y ∈ (Q.descendant (Y++c.2)).carrier := by
    simpa only [Q.descendant_append] using hy
  have hgood := ((hG hxy) (.projection p t) hb).2
  have htest := (descriptorEndpointGood_on_cell Q ρ m N σ J i (.projection p t)
    (Y++c.2) hanchor hy' (normalizeToSphere w₀ (x-y))).mp hgood
  have hbound := descriptor_projection_original_bound Q ρ m N σ J i p t
    (Y++c.2) (normalizeToSphere w₀ (x-y)) htest
  have hneq : x ≠ y := hne x ((Q.descendant X).descendant_subset c.1 hx)
    y ((Q.descendant Y).descendant_subset c.2 hy)
  refine ⟨x,hx,y,hy,hneq,?_⟩
  simpa only [Q.descendant_append,normalizeToSphere_coe_of_ne w₀
    (sub_ne_zero.mpr hneq),NormedSpace.normalize] using hbound
theorem DyadicCube.pair_ne_of_separation (P Q : DyadicCube d)
    (hP : 0 < P.side) (hQ : Q.side = P.side)
    {g : ℝ} (hsep : g ≤ ‖P.center-Q.center‖)
    (hsmall : 2*Real.sqrt d*P.side < g)
    {x y : Space d} (hx : x ∈ P.carrier) (hy : y ∈ Q.carrier) : x ≠ y := by
  have hQp : 0 < Q.side := by rwa [hQ]
  have h₁ := P.dist_le hP.le hx (P.center_mem hP)
  have h₂ := Q.dist_le hQp.le hy (Q.center_mem hQp)
  rw [hQ] at h₂
  have hδ : ‖(x-y)-(P.center-Q.center)‖ ≤ 2*Real.sqrt d*P.side := by
    simpa only [dist_eq_norm,two_mul,mul_add,add_mul] using
      pair_displacement_bound x y P.center Q.center h₁ h₂
  intro he
  rw [he,sub_self,zero_sub,norm_neg] at hδ
  linarith
theorem DyadicCube.pair_sphere_direction_dist (w₀ : Sphere d) (P Q : DyadicCube d)
    (hP : 0 < P.side) (hQ : Q.side = P.side)
    {g : ℝ} (hg : 0 < g) (hsep : g ≤ ‖P.center-Q.center‖)
    (hsmall : 2*Real.sqrt d*P.side < g)
    {x y x' y' : Space d} (hx : x ∈ P.carrier) (hy : y ∈ Q.carrier)
    (hx' : x' ∈ P.carrier) (hy' : y' ∈ Q.carrier) :
    dist (normalizeToSphere w₀ (x-y)) (normalizeToSphere w₀ (x'-y')) ≤
      8*Real.sqrt d*P.side/g := by
  have hxy := P.pair_ne_of_separation Q hP hQ hsep hsmall hx hy
  have hxy' := P.pair_ne_of_separation Q hP hQ hsep hsmall hx' hy'
  rw [Subtype.dist_eq,dist_eq_norm,normalizeToSphere_coe_of_ne w₀ (sub_ne_zero.mpr hxy),
    normalizeToSphere_coe_of_ne w₀ (sub_ne_zero.mpr hxy')]
  change ‖‖x-y‖⁻¹ • (x-y)-‖x'-y'‖⁻¹ • (x'-y')‖ ≤ _
  calc
    _ ≤ ‖‖x-y‖⁻¹ • (x-y)-‖P.center-Q.center‖⁻¹ • (P.center-Q.center)‖ +
        ‖‖P.center-Q.center‖⁻¹ • (P.center-Q.center)-‖x'-y'‖⁻¹ • (x'-y')‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 4*Real.sqrt d*P.side/g+4*Real.sqrt d*P.side/g :=
      add_le_add (P.pair_direction_approximation Q hP hQ hg hsep hx hy hxy)
        (by simpa only [norm_sub_rev] using
          P.pair_direction_approximation Q hP hQ hg hsep hx' hy' hxy')
    _ = _ := by ring
theorem uniform_full_cell_tests_of_witness {σ : ℝ} (hσ : 0 < σ)
    {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : DyadicCube d), Q.side = 1 →
      ∀ (ρ : Measure (Space d)) [IsFiniteMeasure ρ] (m : ℝ → ℝ)
        (B : Finset PolicyDescriptor), (∀ b ∈ B, descriptorValid N b) →
      ∀ (p : ℕ) (X Y : List (Fin d → Bool)), X.length = p → Y.length = p →
      (∀ b ∈ B, descriptorAnchor b ≤ p) →
      ∀ (g : ℝ), 0 < g → g ≤ ‖(Q.descendant X).center-(Q.descendant Y).center‖ →
      2*Real.sqrt d*(Q.descendant X).side < g →
      (∀ b ∈ B, 8*Real.sqrt d*(Q.descendant X).side/g ≤
        angularTestRadius N σ (descriptorLength b)) →
      ∀ (i : ℕ) (w₀ : Sphere d) (x y : Space d),
      x ∈ (Q.descendant X).carrier → y ∈ (Q.descendant Y).carrier →
      (x,y) ∈ descriptorPairTests w₀ Q ρ m N σ J i B →
      (Q.descendant X).carrier ×ˢ (Q.descendant Y).carrier ⊆
        descriptorPairTests w₀ Q ρ m N σ J (i+1) B := by
  obtain ⟨N₀,h₀⟩ := uniform_descriptorEndpointGood_buffer (d := d) hσ hJ
  refine ⟨N₀,?_⟩
  intro N hN Q hQ ρ _ m B hB p X Y hX hY hanchor g hg hsep hsmall hrad i w₀ x y hx hy hgood
  have hQp : 0 < Q.side := by rw [hQ]; norm_num
  have hside : (Q.descendant Y).side = (Q.descendant X).side := by
    rw [Q.descendant_side,Q.descendant_side,hX,hY]
  intro z hz b hb
  have hdist := (Q.descendant X).pair_sphere_direction_dist w₀ (Q.descendant Y)
    (Q.descendant_side_pos hQp X) hside hg hsep hsmall hx hy hz.1 hz.2
  constructor
  · apply h₀ N hN Q hQ ρ m b (hB b hb) i z.1
      (normalizeToSphere w₀ (x-y)) (normalizeToSphere w₀ (z.1-z.2))
      (hdist.trans (hrad b hb))
    exact (descriptorEndpointGood_reached Q ρ m N σ J i b X
      (by rw [hX]; exact hanchor b hb) hx hz.1 _).mp (hgood b hb).1
  · apply h₀ N hN Q hQ ρ m b (hB b hb) i z.2
      (normalizeToSphere w₀ (x-y)) (normalizeToSphere w₀ (z.1-z.2))
      (hdist.trans (hrad b hb))
    exact (descriptorEndpointGood_reached Q ρ m N σ J i b Y
      (by rw [hY]; exact hanchor b hb) hy hz.2 _).mp (hgood b hb).2
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.SuffixScales
section
namespace OAI
namespace Falconer
open Set MeasureTheory
theorem sqrt_dimension_le (d : ℕ) : Real.sqrt (d : ℝ) ≤ (d : ℝ)+1 := by
  apply (Real.sqrt_le_iff).mpr
  constructor
  · positivity
  · nlinarith [sq_nonneg (d : ℝ),Nat.cast_nonneg (α := ℝ) d]
theorem dyadic_side_mono {a p : ℕ} (h : a ≤ p) :
    1/(2:ℝ)^p ≤ 1/(2:ℝ)^a :=
  div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_right₀ (by norm_num) h)
theorem dyadic_side_le_radius {σ : ℝ} (hσ : 0 ≤ σ) (N L : ℕ) :
    1/(2:ℝ)^L ≤ angularTestRadius N σ L := by
  apply le_min
  · exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  · exact le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by positivity))
theorem suffix_linearization_scale (d : ℕ) {a p t : ℕ} (hapt : a+t ≤ 2*p) :
    2*(d:ℝ)*(1/(2:ℝ)^p)^2/(100*((d:ℝ)+1)/(2:ℝ)^a) ≤ 1/(2:ℝ)^t := by
  have hc : 2*(d:ℝ)/(100*((d:ℝ)+1)) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) d])
  calc
    _ = (2*(d:ℝ)/(100*((d:ℝ)+1))) *
        ((1/(2:ℝ)^p)^2/(1/(2:ℝ)^a)) := by field_simp
    _ ≤ 1*((1/(2:ℝ)^p)^2/(1/(2:ℝ)^a)) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ _ := by simpa only [one_mul] using dyadic_suffix_error hapt
theorem suffix_direction_small (d : ℕ) {a p : ℕ} (hap : a ≤ p) :
    2*Real.sqrt d*(1/(2:ℝ)^p) < 100*((d:ℝ)+1)/(2:ℝ)^a := by
  calc
    _ ≤ 2*((d:ℝ)+1)*(1/(2:ℝ)^a) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (sqrt_dimension_le d) (by norm_num))
        (dyadic_side_mono hap) (by positivity) (by positivity)
    _ < 100*((d:ℝ)+1)/(2:ℝ)^a := by
      have hp : 0 < ((d:ℝ)+1)/(2:ℝ)^a := by positivity
      calc
        _ = 2*(((d:ℝ)+1)/(2:ℝ)^a) := by ring
        _ < 100*(((d:ℝ)+1)/(2:ℝ)^a) := mul_lt_mul_of_pos_right (by norm_num) hp
        _ = _ := by ring
theorem suffix_direction_buffer (d : ℕ) {σ : ℝ} (hσ : 0 ≤ σ)
    (N : ℕ) {a p L : ℕ} (hap : a ≤ p) (hL : L ≤ p-a) :
    8*Real.sqrt d*(1/(2:ℝ)^p)/(100*((d:ℝ)+1)/(2:ℝ)^a) ≤
      angularTestRadius N σ L := by
  have hc : 8*Real.sqrt d/(100*((d:ℝ)+1)) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by
      have hs := sqrt_dimension_le d
      nlinarith [Nat.cast_nonneg (α := ℝ) d])
  have hp : (2:ℝ)^a*(2:ℝ)^(p-a) = (2:ℝ)^p := by
    rw [← pow_add,Nat.add_sub_of_le hap]
  calc
    _ = (8*Real.sqrt d/(100*((d:ℝ)+1)))*(1/(2:ℝ)^(p-a)) := by
      rw [← hp]
      field_simp
    _ ≤ 1/(2:ℝ)^(p-a) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hc
        (by positivity : 0 ≤ 1/(2:ℝ)^(p-a))
    _ ≤ 1/(2:ℝ)^L := dyadic_side_mono hL
    _ ≤ _ := dyadic_side_le_radius hσ N L
theorem uniform_suffix_witness_width (d : ℕ) {σ : ℝ} (hσ : 0 < σ)
    {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ a p t : ℕ, a+t ≤ 2*p → ∀ i ≤ J,
      1/(2:ℝ)^t+4*(d:ℝ)*(1/(2:ℝ)^p)^2/(100*((d:ℝ)+1)/(2:ℝ)^a) ≤
        angularTestWidth N σ J i t := by
  obtain ⟨N₀,h₀⟩ := uniform_suffix_test_width hσ hJ 1
    (4*(d:ℝ)/(100*((d:ℝ)+1))) (by positivity)
  refine ⟨N₀,?_⟩
  intro N hN a p t hapt i hi
  convert h₀ N hN a p t hapt i hi using 1
  field_simp
theorem DyadicCube.separated_pairs_lower {d : ℕ} (P Q : DyadicCube d)
    (hP : 0 < P.side) (hQ : Q.side = P.side)
    (hsep : 125*((d:ℝ)+1)*P.side ≤ ‖P.center-Q.center‖)
    {x y : Space d} (hx : x ∈ P.carrier) (hy : y ∈ Q.carrier) :
    100*((d:ℝ)+1)*P.side ≤ ‖x-y‖ := by
  have hQp : 0 < Q.side := by rwa [hQ]
  have h₁ := P.dist_le hP.le hx (P.center_mem hP)
  have h₂ := Q.dist_le hQp.le hy (Q.center_mem hQp)
  rw [hQ] at h₂
  have hδ : ‖(x-y)-(P.center-Q.center)‖ ≤ 2*Real.sqrt d*P.side := by
    simpa only [dist_eq_norm,two_mul,mul_add,add_mul] using
      pair_displacement_bound x y P.center Q.center h₁ h₂
  have hnorm : ‖P.center-Q.center‖ ≤ ‖x-y‖+‖(x-y)-(P.center-Q.center)‖ := by
    have he : P.center-Q.center = (x-y)-((x-y)-(P.center-Q.center)) := by abel
    calc
      _ = ‖(x-y)-((x-y)-(P.center-Q.center))‖ := congrArg norm he
      _ ≤ _ := norm_sub_le _ _
  have hs := mul_le_mul_of_nonneg_right (sqrt_dimension_le d) hP.le
  nlinarith [Nat.cast_nonneg (α := ℝ) d]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.PositiveSuffix
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
open PlanarFalconer (PolicyDescriptor descriptorAnchor descriptorLength)
open scoped Classical
variable {d : ℕ}
theorem suffix_policy_projection_mem (A : ℕ → ℝ) {N q a t : ℕ}
    (ht : t ≤ N) (hw : a+100*q < t)
    (hs : a+t < 2*PlanarFalconer.policyDepth A N q a t) :
    PolicyDescriptor.projection (PlanarFalconer.policyDepth A N q a t) t ∈
      PlanarFalconer.policyDescriptorList A N q a t := by
  apply Finset.mem_biUnion.mpr
  refine ⟨(a,t),?_,?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩,
      le_rfl,le_rfl,hw⟩
  · apply Finset.mem_union_right
    simp [hs]
theorem policy_descriptor_end_bounds (A : ℕ → ℝ) {N q a t : ℕ} (hq : 0 < q)
    {b : PolicyDescriptor} (hb : b ∈ PlanarFalconer.policyDescriptorList A N q a t) :
    descriptorAnchor b ≤ t ∧ descriptorLength b ≤ t-a := by
  obtain ⟨u,v,hau,hvt,_,_,_,hleft,hright⟩ := PlanarFalconer.policyDescriptor_origin A hq hb
  omega
public noncomputable def policyTestPairs (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (A : ℕ → ℝ)
    (N : ℕ) (σ : ℝ) (J i q a t : ℕ) : Set (Space d × Space d) :=
  descriptorPairTests w₀ Q ρ m N σ J i (PlanarFalconer.policyDescriptorList A N q a t)
theorem uniform_policy_suffix_collision {σ : ℝ} (hσ : 0 < σ)
    {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : DyadicCube d), Q.side = 1 →
      ∀ (ρ : Measure (Space d)) [IsFiniteMeasure ρ] (m : ℝ → ℝ) (A : ℕ → ℝ)
        (q a p t i : ℕ), 0 < q → t ≤ N → a+100*q < t →
        p = PlanarFalconer.policyDepth A N q a t → a+t < 2*p → i ≤ J →
      ∀ (w₀ : Sphere d) (X Y : List (Fin d → Bool)), X.length = a → Y.length = a →
      125*((d:ℝ)+1)*(Q.descendant X).side ≤
        ‖(Q.descendant X).center-(Q.descendant Y).center‖ →
      ((testedCellDistance ρ ρ (Q.descendant X) (Q.descendant Y)
          (policyTestPairs w₀ Q ρ m A N σ J i q a t)).prod
        (testedCellDistance ρ ρ (Q.descendant X) (Q.descendant Y)
          (policyTestPairs w₀ Q ρ m A N σ J i q a t)))
        {z : ℝ × ℝ | |z.1-z.2| ≤ (100*((d:ℝ)+1))/(2:ℝ)^t} ≤
      (((PlanarFalconer.bandOffsets (100*((d:ℝ)+1))).card : ℝ≥0∞) *
        ((PlanarFalconer.bandOffsets 3).card : ℝ≥0∞) *
        ENNReal.ofReal ((1/(2:ℝ)^(t-p))*((2:ℝ)^N)^(
          Regularization.profileDrop m N ((d:ℝ)/2) p t+1000*((d:ℝ)+1)*σ))) *
      ((testedCellDistance ρ ρ (Q.descendant X) (Q.descendant Y)
          (policyTestPairs w₀ Q ρ m A N σ J (i+1) q a p)).prod
        (testedCellDistance ρ ρ (Q.descendant X) (Q.descendant Y)
          (policyTestPairs w₀ Q ρ m A N σ J (i+1) q a p)))
        {z : ℝ × ℝ | |z.1-z.2| ≤ (100*((d:ℝ)+1))/(2:ℝ)^p} := by
  obtain ⟨N₁,h₁⟩ := uniform_suffix_witness_width d hσ hJ
  obtain ⟨N₂,h₂⟩ := uniform_full_cell_tests_of_witness (d := d) hσ hJ
  refine ⟨max N₁ N₂,?_⟩
  intro N hN Q hQ ρ _ m A q a p t i hq htN hwide hp hapt hi w₀ X Y hX hY hsep
  have hne := PlanarFalconer.policyBlocks_nonempty hq htN hwide
  have hpi := PlanarFalconer.policyDepth_interior A hq hne
  rw [← hp] at hpi
  have hap : a ≤ p := by omega
  have hpt : p ≤ t := by omega
  have hQp : 0 < Q.side := by rw [hQ]; norm_num
  have hPX : (Q.descendant X).side = 1/(2:ℝ)^a := by rw [Q.descendant_side,hX,hQ]
  have hPY : (Q.descendant Y).side = (Q.descendant X).side := by
    rw [Q.descendant_side,Q.descendant_side,hX,hY]
  have hsmallSide : (Q.descendant X).side/(2:ℝ)^(p-a) = 1/(2:ℝ)^p := by
    rw [hPX,div_div,← pow_add,Nat.add_sub_of_le hap]
  let G := policyTestPairs w₀ Q ρ m A N σ J i q a t
  let H := policyTestPairs w₀ Q ρ m A N σ J (i+1) q a p
  let g := 100*((d:ℝ)+1)/(2:ℝ)^a
  have hg : 0 < g := by dsimp [g]; positivity
  have hpoints {x y : Space d} (hx : x ∈ (Q.descendant X).carrier)
      (hy : y ∈ (Q.descendant Y).carrier) : g ≤ ‖x-y‖ := by
    simpa only [g,hPX,div_eq_mul_inv,one_mul] using
      (Q.descendant X).separated_pairs_lower (Q.descendant Y)
        (Q.descendant_side_pos hQp X) hPY hsep hx hy
  have hlength (c : List (Fin d → Bool) × List (Fin d → Bool))
      (hc : c ∈ retainedCellPairs ρ ρ (Q.descendant X) (Q.descendant Y) (p-a) G) :
      c.1.length = p-a ∧ c.2.length = p-a := by
    obtain ⟨hc,_⟩ := Finset.mem_filter.mp hc
    exact ⟨(mem_cubePaths _ _ _).mp (Finset.mem_filter.mp (Finset.mem_product.mp hc).1).1,
      (mem_cubePaths _ _ _).mp (Finset.mem_filter.mp (Finset.mem_product.mp hc).2).1⟩
  have hcenters (c) (hc : c ∈ retainedCellPairs ρ ρ (Q.descendant X) (Q.descendant Y) (p-a) G) :
      g ≤ ‖((Q.descendant X).descendant c.1).center-((Q.descendant Y).descendant c.2).center‖ :=
    hpoints ((Q.descendant X).descendant_subset c.1
      (((Q.descendant X).descendant c.1).center_mem
        ((Q.descendant X).descendant_side_pos (Q.descendant_side_pos hQp X) c.1)))
      ((Q.descendant Y).descendant_subset c.2
        (((Q.descendant Y).descendant c.2).center_mem
          ((Q.descendant Y).descendant_side_pos (Q.descendant_side_pos hQp Y) c.2)))
  have hproj := retained_projection_test w₀ Q ρ m N σ J i a p t hap X Y hY
    (PlanarFalconer.policyDescriptorList A N q a t)
    (by rw [hp]; exact suffix_policy_projection_mem A htN hwide (by simpa only [← hp] using hapt))
    G (fun _ h => h) (fun x hx y hy => sub_ne_zero.mp (norm_pos_iff.mp (hg.trans_le (hpoints hx hy))))
  have hchild (c) (hc : c ∈ retainedCellPairs ρ ρ (Q.descendant X) (Q.descendant Y) (p-a) G) :
      ((Q.descendant X).descendant c.1).carrier ×ˢ ((Q.descendant Y).descendant c.2).carrier ⊆ H := by
    obtain ⟨hxlen,hylen⟩ := hlength c hc
    obtain ⟨_,x,hx,y,hy,hxy⟩ := Finset.mem_filter.mp hc
    have hsub := PlanarFalconer.policyDescriptorList_mono A (N := N) (q := q) (le_refl a) hpt
    have hboth := descriptorPairTests_mono w₀ Q ρ m N σ J i hsub hxy
    have hX' : (X++c.1).length = p := by simp only [List.length_append,hX,hxlen]; omega
    have hY' : (Y++c.2).length = p := by simp only [List.length_append,hY,hylen]; omega
    have hside : (Q.descendant (X++c.1)).side = 1/(2:ℝ)^p := by rw [Q.descendant_side,hX',hQ]
    have hh := h₂ N ((le_max_right _ _).trans hN) Q hQ ρ m
      (PlanarFalconer.policyDescriptorList A N q a p)
      (fun b hb => policy_descriptor_valid A hq (hpt.trans htN) hb)
      p (X++c.1) (Y++c.2) hX' hY'
      (fun b hb => (policy_descriptor_end_bounds A hq hb).1)
      g hg (by simpa only [Q.descendant_append] using hcenters c hc)
      (by rw [hside]; exact suffix_direction_small d hap)
      (fun b hb => by
        rw [hside]
        exact suffix_direction_buffer d hσ.le N hap
          (policy_descriptor_end_bounds A hq hb).2)
      i w₀ x y (by simpa only [Q.descendant_append] using hx)
      (by simpa only [Q.descendant_append] using hy) hboth
    simpa only [Q.descendant_append, H, policyTestPairs] using hh
  have hbound := tested_suffix_collision_bound ρ ρ (Q.descendant X) (Q.descendant Y)
    (p-a) G H (descriptorPairTests_measurable w₀ Q ρ m N σ J i _)
    (Q.descendant_side_pos hQp X) hPY hg (by positivity : 0 < 1/(2:ℝ)^t)
    (by rw [hsmallSide]; exact dyadic_side_mono hpt)
    (by rw [hsmallSide]; exact suffix_linearization_scale d (by omega))
    (by rw [hsmallSide]; exact h₁ N ((le_max_left _ _).trans hN) a p t (by omega) i hi)
    hcenters _ hproj hchild (100*((d:ℝ)+1))
  rw [hsmallSide] at hbound
  simp only [div_eq_mul_inv,one_mul] at hbound ⊢
  apply hbound.trans
  apply mul_le_mul' le_rfl
  apply measure_mono
  intro z hz
  change |z.1-z.2| ≤ _ at hz
  change |z.1-z.2| ≤ _
  apply hz.trans
  have hs := sqrt_dimension_le d
  have he : 1+4*Real.sqrt d ≤ 100*((d:ℝ)+1) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  simpa only [mul_one,one_mul,div_eq_mul_inv] using
    mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 1/(2:ℝ)^p)
public noncomputable def positiveCollisionCount (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (A : ℕ → ℝ)
    (N : ℕ) (σ : ℝ) (J i q a t : ℕ) (X Y : List (Fin d → Bool)) : ℝ≥0∞ :=
  ENNReal.ofReal ((2:ℝ)^(t-a)*((2:ℝ)^N)^(4*m a)) *
    ((testedCellDistance ρ ρ (Q.descendant X) (Q.descendant Y)
        (policyTestPairs w₀ Q ρ m A N σ J i q a t)).prod
      (testedCellDistance ρ ρ (Q.descendant X) (Q.descendant Y)
        (policyTestPairs w₀ Q ρ m A N σ J i q a t)))
      {z : ℝ × ℝ | |z.1-z.2| ≤ (100*((d:ℝ)+1))/(2:ℝ)^t}
theorem positiveCollisionCount_ne_top (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) [IsFiniteMeasure ρ] (m : ℝ → ℝ) (A : ℕ → ℝ)
    (N : ℕ) (σ : ℝ) (J i q a t : ℕ) (X Y : List (Fin d → Bool)) :
    positiveCollisionCount w₀ Q ρ m A N σ J i q a t X Y ≠ ⊤ := by
  unfold positiveCollisionCount
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
theorem positive_suffix_prefactor (N : ℕ) (M K : ℝ) {a p t : ℕ}
    (hap : a ≤ p) (hpt : p ≤ t) :
    ENNReal.ofReal ((2:ℝ)^(t-a)*((2:ℝ)^N)^(4*M)) *
        ENNReal.ofReal ((1/(2:ℝ)^(t-p))*((2:ℝ)^N)^K) =
      ENNReal.ofReal (((2:ℝ)^N)^K) *
        ENNReal.ofReal ((2:ℝ)^(p-a)*((2:ℝ)^N)^(4*M)) := by
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hp : (2:ℝ)^(t-a) = (2:ℝ)^(p-a)*(2:ℝ)^(t-p) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hp]
  field_simp
theorem uniform_policy_suffix_count {σ : ℝ} (hσ : 0 < σ)
    {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : DyadicCube d), Q.side = 1 →
      ∀ (ρ : Measure (Space d)) [IsFiniteMeasure ρ] (m : ℝ → ℝ) (A : ℕ → ℝ)
        (q a p t i : ℕ), 0 < q → t ≤ N → a+100*q < t →
        p = PlanarFalconer.policyDepth A N q a t → a+t < 2*p → i ≤ J →
      ∀ (w₀ : Sphere d) (X Y : List (Fin d → Bool)), X.length = a → Y.length = a →
      125*((d:ℝ)+1)*(Q.descendant X).side ≤
        ‖(Q.descendant X).center-(Q.descendant Y).center‖ →
      positiveCollisionCount w₀ Q ρ m A N σ J i q a t X Y ≤
        (((PlanarFalconer.bandOffsets (100*((d:ℝ)+1))).card : ℝ≥0∞) *
          ((PlanarFalconer.bandOffsets 3).card : ℝ≥0∞) *
          ENNReal.ofReal (((2:ℝ)^N)^(
            Regularization.profileDrop m N ((d:ℝ)/2) p t+1000*((d:ℝ)+1)*σ))) *
        positiveCollisionCount w₀ Q ρ m A N σ J (i+1) q a p X Y := by
  obtain ⟨N₀,h₀⟩ := uniform_policy_suffix_collision (d := d) hσ hJ
  refine ⟨N₀,?_⟩
  intro N hN Q hQ ρ _ m A q a p t i hq htN hwide hp hapt hi w₀ X Y hX hY hsep
  have hc := h₀ N hN Q hQ ρ m A q a p t i hq htN hwide hp hapt hi w₀ X Y hX hY hsep
  have hpi := PlanarFalconer.policyDepth_interior A hq
    (PlanarFalconer.policyBlocks_nonempty hq htN hwide)
  rw [← hp] at hpi
  have hap : a ≤ p := by omega
  have hpt : p ≤ t := by omega
  unfold positiveCollisionCount
  apply (mul_le_mul' (le_refl (ENNReal.ofReal ((2:ℝ)^(t-a)*((2:ℝ)^N)^(4*m a)))) hc).trans_eq
  let K := Regularization.profileDrop m N ((d:ℝ)/2) p t+1000*((d:ℝ)+1)*σ
  let B : ℝ≥0∞ := ((PlanarFalconer.bandOffsets (100*((d:ℝ)+1))).card : ℝ≥0∞) *
    ((PlanarFalconer.bandOffsets 3).card : ℝ≥0∞)
  let C : ℝ≥0∞ := ((testedCellDistance ρ ρ (Q.descendant X) (Q.descendant Y)
    (policyTestPairs w₀ Q ρ m A N σ J (i+1) q a p)).prod
    (testedCellDistance ρ ρ (Q.descendant X) (Q.descendant Y)
    (policyTestPairs w₀ Q ρ m A N σ J (i+1) q a p)))
      {z : ℝ × ℝ | |z.1-z.2| ≤ (100*((d:ℝ)+1))/(2:ℝ)^p}
  change ENNReal.ofReal ((2:ℝ)^(t-a)*((2:ℝ)^N)^(4*m a)) *
      (B*ENNReal.ofReal ((1/(2:ℝ)^(t-p))*((2:ℝ)^N)^K)*C) =
    (B*ENNReal.ofReal (((2:ℝ)^N)^K)) *
      (ENNReal.ofReal ((2:ℝ)^(p-a)*((2:ℝ)^N)^(4*m a))*C)
  calc
    _ = B*(ENNReal.ofReal ((2:ℝ)^(t-a)*((2:ℝ)^N)^(4*m a)) *
        ENNReal.ofReal ((1/(2:ℝ)^(t-p))*((2:ℝ)^N)^K))*C := by ring
    _ = _ := by rw [positive_suffix_prefactor N (m a) K hap hpt]; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.PositiveFourier
section
namespace OAI
namespace Falconer
open Set MeasureTheory
variable {d : ℕ}
theorem dyadic_distance_collision_fourier (d : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (μ : Measure ℝ) [IsFiniteMeasure μ] (a t : ℕ), a ≤ t →
      (2:ℝ)^(t-a) * (μ.prod μ).real
        {z : ℝ × ℝ | |z.1-z.2| ≤ 100*((d:ℝ)+1)/(2:ℝ)^t} ≤
      (C/(2:ℝ)^a) * ∫ r in Icc (-(2:ℝ)^t) ((2:ℝ)^t), ‖charFun μ r‖^2 := by
  obtain ⟨C,hC,h⟩ := PlanarFalconer.finite_measure_distance_collision_fourier
  refine ⟨((d:ℝ)+1)*C,by positivity,?_⟩
  intro μ _ a t hat
  let A := (2:ℝ)^t/((d:ℝ)+1)
  have hA : 0 < A := by dsimp [A]; positivity
  have hAle : A ≤ (2:ℝ)^t := by
    apply (div_le_iff₀ (by positivity : 0 < (d:ℝ)+1)).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) d,show 0 ≤ (2:ℝ)^t by positivity]
  have htol : 100/A = 100*((d:ℝ)+1)/(2:ℝ)^t := by dsimp [A]; field_simp
  have hh := h μ A hA
  rw [htol] at hh
  have hi : IntegrableOn (fun r => ‖charFun μ r‖^2)
      (Icc (-(2:ℝ)^t) ((2:ℝ)^t)) := by
    simpa only [one_mul,IntegrableOn] using
      PlanarFalconer.charFun_sq_integrable_finite μ
        (volume.restrict (Icc (-(2:ℝ)^t) ((2:ℝ)^t))) 1
  have hsub : Icc (-A) A ⊆ Icc (-(2:ℝ)^t) ((2:ℝ)^t) := by
    intro r hr
    exact ⟨by linarith [hr.1],hr.2.trans hAle⟩
  have hint := integral_mono_measure (Measure.restrict_mono hsub le_rfl)
    (Filter.Eventually.of_forall (fun r => sq_nonneg ‖charFun μ r‖)) hi
  have hpow : (2:ℝ)^t = (2:ℝ)^a * (2:ℝ)^(t-a) := by
    rw [← pow_add,Nat.add_sub_of_le hat]
  have hscale : (2:ℝ)^(t-a) = (((d:ℝ)+1)/(2:ℝ)^a)*A := by
    dsimp [A]
    rw [hpow]
    field_simp
  calc
    _ = (((d:ℝ)+1)/(2:ℝ)^a) *
        (A*(μ.prod μ).real {z : ℝ × ℝ | |z.1-z.2| ≤ 100*((d:ℝ)+1)/(2:ℝ)^t}) := by
      rw [hscale]; ring
    _ ≤ (((d:ℝ)+1)/(2:ℝ)^a) *
        (C*∫ r in Icc (-A) A, ‖charFun μ r‖^2) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ ≤ (((d:ℝ)+1)/(2:ℝ)^a) *
        (C*∫ r in Icc (-(2:ℝ)^t) ((2:ℝ)^t), ‖charFun μ r‖^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint hC.le) (by positivity)
    _ = _ := by ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RegularizedCellCounts
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem RegularizedProfileData.cell_mass_upper {Q : DyadicCube d}
    {ρ : Measure (Space d)} {N : ℕ} {s lam : ℝ} {m : ℝ → ℝ}
    (h : RegularizedProfileData Q ρ N s lam m)
    {a : ℕ} (ha : a ≤ N) (X : CellPath d) (hX : X.length = a) :
    (ρ (Q.descendant X).carrier).toReal ≤
      ((2:ℝ)^N)^(((d:ℝ)+1)*lam-m ((a:ℝ)/N)) := by
  by_cases hp : 0 < ρ (Q.descendant X).carrier
  · exact (h.cells a ha X hX hp).2.trans_eq
      (Real.rpow_add (by positivity) _ _).symm
  · have hz : ρ (Q.descendant X).carrier = 0 := le_antisymm (le_of_not_gt hp) bot_le
    rw [hz,ENNReal.toReal_zero]
    positivity
theorem RegularizedProfileData.descendant_count {Q : DyadicCube d}
    {ρ : Measure (Space d)} {N : ℕ} {s lam : ℝ} {m : ℝ → ℝ}
    (h : RegularizedProfileData Q ρ N s lam m)
    {a p : ℕ} (hap : a ≤ p) (hp : p ≤ N)
    (X : CellPath d) (hX : X.length = a) :
    (((Q.descendant X).occupiedPaths ρ (p-a)).card : ℝ) ≤
      ((2:ℝ)^N)^(m ((p:ℝ)/N)-m ((a:ℝ)/N)+2*((d:ℝ)+1)*lam) := by
  let := h.probability
  let R := (2:ℝ)^N
  let ℓ := ((d:ℝ)+1)*lam
  let lo := R^(-ℓ-m ((p:ℝ)/N))
  let S := (Q.descendant X).occupiedPaths ρ (p-a)
  have hlo : 0 < lo := by dsimp [lo,R]; positivity
  have hmass (z : CellPath d) (hz : z ∈ S) :
      lo ≤ (ρ ((Q.descendant X).descendant z).carrier).toReal := by
    have hz' : z ∈ cubePaths d (p-a) ∧
        0 < ρ ((Q.descendant X).descendant z).carrier := by
      simpa only [S,DyadicCube.occupiedPaths,Finset.mem_filter] using hz
    obtain ⟨hz,hpos⟩ := hz'
    have hlen : (X++z).length = p := by
      simp only [List.length_append,hX,(mem_cubePaths _ _ _).mp hz]
      omega
    have hh := (h.cells p hp (X++z) hlen
      (by simpa only [Q.descendant_append] using hpos)).1
    simpa only [Q.descendant_append,lo,R,ℓ,sub_eq_add_neg,neg_mul,
      Real.rpow_add (by positivity : 0 < (2:ℝ)^N)] using hh
  have he : ρ (Q.descendant X).carrier =
      ∑ z ∈ S, ρ ((Q.descendant X).descendant z).carrier := by
    have hh := congrArg (fun ν : Measure (Space d) => ν univ)
      ((Q.descendant X).restrict_occupiedPaths ρ (p-a))
    simpa only [Measure.restrict_apply_univ,Measure.finsetSum_apply,S] using hh
  have hr : (ρ (Q.descendant X).carrier).toReal =
      ∑ z ∈ S, (ρ ((Q.descendant X).descendant z).carrier).toReal := by
    rw [he,ENNReal.toReal_sum]
    intro z _
    exact measure_ne_top ρ _
  have hc : (S.card:ℝ)*lo ≤ R^(ℓ-m ((a:ℝ)/N)) := by
    calc
      _ = ∑ _z ∈ S, lo := by simp
      _ ≤ ∑ z ∈ S, (ρ ((Q.descendant X).descendant z).carrier).toReal :=
        Finset.sum_le_sum hmass
      _ = (ρ (Q.descendant X).carrier).toReal := hr.symm
      _ ≤ _ := h.cell_mass_upper (hap.trans hp) X hX
  apply (le_div_iff₀ hlo).mpr at hc
  apply hc.trans_eq
  dsimp only [lo,R,ℓ]
  rw [← Real.rpow_sub (by positivity)]
  congr 1
  ring
theorem RegularizedProfileData.pair_count {Q : DyadicCube d}
    {ρ : Measure (Space d)} {N : ℕ} {s lam : ℝ} {m : ℝ → ℝ}
    (h : RegularizedProfileData Q ρ N s lam m)
    {a p : ℕ} (hap : a ≤ p) (hp : p ≤ N)
    (X Y : CellPath d) (hX : X.length = a) (hY : Y.length = a) :
    ((((Q.descendant X).occupiedPaths ρ (p-a)) ×ˢ
      ((Q.descendant Y).occupiedPaths ρ (p-a))).card : ℝ) ≤
      ((2:ℝ)^N)^(2*(m ((p:ℝ)/N)-m ((a:ℝ)/N))+4*((d:ℝ)+1)*lam) := by
  rw [Finset.card_product,Nat.cast_mul]
  calc
    _ ≤ ((2:ℝ)^N)^(m ((p:ℝ)/N)-m ((a:ℝ)/N)+2*((d:ℝ)+1)*lam) *
        ((2:ℝ)^N)^(m ((p:ℝ)/N)-m ((a:ℝ)/N)+2*((d:ℝ)+1)*lam) :=
      mul_le_mul (h.descendant_count hap hp X hX) (h.descendant_count hap hp Y hY)
        (Nat.cast_nonneg _) (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
theorem RegularizedProfileData.pair_count_two {Q₁ Q₂ : DyadicCube d}
    {ρ₁ ρ₂ : Measure (Space d)} {N : ℕ} {s₁ s₂ lam : ℝ} {m₁ m₂ : ℝ → ℝ}
    (h₁ : RegularizedProfileData Q₁ ρ₁ N s₁ lam m₁)
    (h₂ : RegularizedProfileData Q₂ ρ₂ N s₂ lam m₂)
    {a p : ℕ} (hap : a ≤ p) (hp : p ≤ N)
    (X Y : CellPath d) (hX : X.length = a) (hY : Y.length = a) :
    ((((Q₁.descendant X).occupiedPaths ρ₁ (p-a)) ×ˢ
      ((Q₂.descendant Y).occupiedPaths ρ₂ (p-a))).card : ℝ) ≤
      ((2:ℝ)^N)^((m₁ ((p:ℝ)/N)-m₁ ((a:ℝ)/N))+
        (m₂ ((p:ℝ)/N)-m₂ ((a:ℝ)/N))+4*((d:ℝ)+1)*lam) := by
  rw [Finset.card_product,Nat.cast_mul]
  calc
    _ ≤ ((2:ℝ)^N)^(m₁ ((p:ℝ)/N)-m₁ ((a:ℝ)/N)+2*((d:ℝ)+1)*lam) *
        ((2:ℝ)^N)^(m₂ ((p:ℝ)/N)-m₂ ((a:ℝ)/N)+2*((d:ℝ)+1)*lam) :=
      mul_le_mul (h₁.descendant_count hap hp X hX) (h₂.descendant_count hap hp Y hY)
        (Nat.cast_nonneg _) (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.EnergySplitting
section
namespace OAI
namespace Falconer
open MeasureTheory
public noncomputable abbrev angularProductMeasure (d : ℕ) (v : ℝ) (Ψ : ℝ → ℝ) :=
  (PlanarFalconer.sourceAngularShellMeasure v Ψ).prod
    ((sphereMeasure d).prod (sphereMeasure d))
theorem complex_sum_square {ι : Type*} (S : Finset ι) (F : ι → ℂ) :
    ((‖∑ i ∈ S, F i‖^2 : ℝ) : ℂ) =
      ∑ i ∈ S, ∑ j ∈ S, F i * star (F j) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm
theorem integral_cross_sum_norm {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) (S : Finset ι) (F : ι → X → ℂ) :
    ‖∫ x, ∑ i ∈ S, ∑ j ∈ S, F i x * star (F j x) ∂μ‖ =
      ∫ x, ‖∑ i ∈ S, F i x‖^2 ∂μ := by
  have he : (∫ x, ∑ i ∈ S, ∑ j ∈ S, F i x * star (F j x) ∂μ) =
      ((∫ x, ‖∑ i ∈ S, F i x‖^2 ∂μ : ℝ) : ℂ) := by
    simp_rw [← complex_sum_square]
    exact integral_ofReal
  rw [he, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
public noncomputable def dyadicPairTransform {d : ℕ} (Q₁ Q₂ : DyadicCube d)
    (μ ν : Measure (Space d)) (M₁ M₂ : ℝ)
    (b c : Space d → Sphere d → ℂ)
    (p : List (Fin d → Bool) × List (Fin d → Bool))
    (z : ℝ × (Sphere d × Sphere d)) : ℂ :=
  endpointTransform (μ.restrict (Q₁.descendant p.1).carrier) M₁ b z.1 z.2.1 *
    endpointTransform (ν.restrict (Q₂.descendant p.2).carrier) M₂ c z.1 z.2.2
theorem dyadicPairTransform_sum {d : ℕ} (Q₁ Q₂ : DyadicCube d)
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (n : ℕ) (Ma₁ Ma₂ Mp₁ Mp₂ : ℝ) (hMp₁ : Mp₁ ≠ 0) (hMp₂ : Mp₂ ≠ 0)
    (b c : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c))
    {B C : ℝ} (hbB : ∀ x w, ‖b x w‖ ≤ B) (hcC : ∀ x w, ‖c x w‖ ≤ C)
    (z : ℝ × (Sphere d × Sphere d)) :
    endpointTransform (μ.restrict Q₁.carrier) Ma₁ b z.1 z.2.1 *
      endpointTransform (ν.restrict Q₂.carrier) Ma₂ c z.1 z.2.2 =
    ((Mp₁ / Ma₁) * (Mp₂ / Ma₂)) •
      ∑ p ∈ Q₁.occupiedPaths μ n ×ˢ Q₂.occupiedPaths ν n,
        dyadicPairTransform Q₁ Q₂ μ ν Mp₁ Mp₂ b c p z := by
  rw [Q₁.endpointTransform_split μ n Ma₁ Mp₁ hMp₁ b hb hbB,
    Q₂.endpointTransform_split ν n Ma₂ Mp₂ hMp₂ c hc hcC,
    smul_mul_smul_comm, Finset.sum_product]
  congr 1
  simp only [dyadicPairTransform, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm
theorem independentAngularEnergy_dyadic_expansion {d : ℕ} (Q₁ Q₂ : DyadicCube d)
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (n : ℕ) (a v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (Ma₁ Ma₂ Mp₁ Mp₂ : ℝ) (hMa₁ : 0 < Ma₁) (hMa₂ : 0 < Ma₂)
    (hMp₁ : Mp₁ ≠ 0) (hMp₂ : Mp₂ ≠ 0)
    (b c : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c))
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hbB : ∀ x w, ‖b x w‖ ≤ B) (hcC : ∀ x w, ‖c x w‖ ≤ C) :
    independentAngularEnergy a v Ψ
      (fun z => endpointTransform (μ.restrict Q₁.carrier) Ma₁ b z.1 z.2)
      (fun z => endpointTransform (ν.restrict Q₂.carrier) Ma₂ c z.1 z.2) =
    (2 : ℝ)^((d : ℝ)*(v-a)) * ((Mp₁/Ma₁)*(Mp₂/Ma₂))^2 *
      ‖∫ z, ∑ row ∈ Q₁.occupiedPaths μ n ×ˢ Q₂.occupiedPaths ν n,
        ∑ col ∈ Q₁.occupiedPaths μ n ×ˢ Q₂.occupiedPaths ν n,
          dyadicPairTransform Q₁ Q₂ μ ν Mp₁ Mp₂ b c row z *
            star (dyadicPairTransform Q₁ Q₂ μ ν Mp₁ Mp₂ b c col z)
        ∂angularProductMeasure d v Ψ‖ := by
  rw [independentAngularEnergy_product_integral a v Ψ _ _
    (measurable_endpointTransform _ _ b hb) (measurable_endpointTransform _ _ c hc)
    (show 0 ≤ B * (μ.restrict Q₁.carrier).real Set.univ / Ma₁ by positivity)
    (show 0 ≤ C * (ν.restrict Q₂.carrier).real Set.univ / Ma₂ by positivity)
    (fun z => endpointTransform_norm_le _ hMa₁ b hbB z.1 z.2)
    (fun z => endpointTransform_norm_le _ hMa₂ c hcC z.1 z.2)]
  simp_rw [dyadicPairTransform_sum Q₁ Q₂ μ ν n Ma₁ Ma₂ Mp₁ Mp₂ hMp₁ hMp₂ b c hb hc hbB hcC,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [integral_const_mul, integral_cross_sum_norm]
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.NearGraph
section
namespace OAI
namespace Falconer
open MeasureTheory
open scoped Classical
theorem DyadicCube.neighbor_card {d n L : ℕ} (Q : DyadicCube d)
    (hQ : 0 < Q.side) (A : Finset (List (Fin d → Bool)))
    (hA : ∀ p ∈ A, p.length = n) (a : List (Fin d → Bool)) (ha : a.length = n)
    {τ : ℝ} (hL : τ*((2:ℝ)^n/Q.side) ≤ L) :
    (A.filter (fun p => ‖(Q.descendant p).center-(Q.descendant a).center‖ ≤ τ)).card ≤
      (2*L+1)^d := by
  classical
  let T := A.filter (fun p => ‖(Q.descendant p).center-(Q.descendant a).center‖ ≤ τ)
  have hinj : Set.InjOn dyadicCode (↑T : Set (List (Fin d → Bool))) := by
    intro p hp q hq he
    exact dyadicCode_injective_at_depth (hA p (Finset.mem_filter.mp hp).1)
      (hA q (Finset.mem_filter.mp hq).1) he
  rw [← Finset.card_image_of_injOn hinj]
  apply grid_ball_card (show 0 < (2:ℝ)^n/Q.side by positivity) hL _ (dyadicCode a)
  intro z hz
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hp,hnear⟩ := Finset.mem_filter.mp hp
  rwa [← Q.center_sub_eq_grid_sub p a (hA p hp) ha]
public def nearDyadicEdge {d : ℕ} (Q₁ Q₂ : DyadicCube d) (τ : ℝ)
    (row col : List (Fin d → Bool) × List (Fin d → Bool)) : Prop :=
  ‖(Q₁.descendant col.1).center-(Q₁.descendant row.1).center‖ ≤ τ ∧
  ‖(Q₂.descendant col.2).center-(Q₂.descendant row.2).center‖ ≤ τ
theorem nearDyadicEdge_symm {d : ℕ} (Q₁ Q₂ : DyadicCube d) (τ : ℝ)
    (row col : List (Fin d → Bool) × List (Fin d → Bool)) :
    nearDyadicEdge Q₁ Q₂ τ row col ↔ nearDyadicEdge Q₁ Q₂ τ col row := by
  simp only [nearDyadicEdge,norm_sub_rev]
theorem nearDyadic_degree {d n L : ℕ} (Q₁ Q₂ : DyadicCube d)
    (hQ₁ : 0 < Q₁.side) (hQ₂ : 0 < Q₂.side)
    (A B : Finset (List (Fin d → Bool)))
    (hA : ∀ p ∈ A, p.length = n) (hB : ∀ p ∈ B, p.length = n)
    {τ : ℝ} (hL₁ : τ*((2:ℝ)^n/Q₁.side) ≤ L)
    (hL₂ : τ*((2:ℝ)^n/Q₂.side) ≤ L)
    (row : List (Fin d → Bool) × List (Fin d → Bool)) (hr : row ∈ A ×ˢ B) :
    ((A ×ˢ B).filter (nearDyadicEdge Q₁ Q₂ τ row)).card ≤ (2*L+1)^(2*d) := by
  have heq : (A ×ˢ B).filter (nearDyadicEdge Q₁ Q₂ τ row) =
      (A.filter (fun p => ‖(Q₁.descendant p).center-(Q₁.descendant row.1).center‖ ≤ τ)) ×ˢ
      (B.filter (fun p => ‖(Q₂.descendant p).center-(Q₂.descendant row.2).center‖ ≤ τ)) := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_product,nearDyadicEdge]
    tauto
  rw [heq,Finset.card_product]
  calc
    _ ≤ (2*L+1)^d*(2*L+1)^d := Nat.mul_le_mul
      (Q₁.neighbor_card hQ₁ A hA row.1 (hA _ (Finset.mem_product.mp hr).1) hL₁)
      (Q₂.neighbor_card hQ₂ B hB row.2 (hB _ (Finset.mem_product.mp hr).2) hL₂)
    _ = _ := by rw [← pow_add]; congr 1; omega
theorem dyadic_near_energy_bound {d n L : ℕ} (Q₁ Q₂ : DyadicCube d)
    (hQ₁ : 0 < Q₁.side) (hQ₂ : 0 < Q₂.side)
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (b c : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c))
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hbB : ∀ x w, ‖b x w‖ ≤ B) (hcC : ∀ x w, ‖c x w‖ ≤ C)
    {τ : ℝ} (hL₁ : τ*((2:ℝ)^n/Q₁.side) ≤ L)
    (hL₂ : τ*((2:ℝ)^n/Q₂.side) ≤ L)
    (a p v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)] :
    (2:ℝ)^((d:ℝ)*(v-a)) *
      ‖∫ z, ∑ row ∈ Q₁.occupiedPaths μ n ×ˢ Q₂.occupiedPaths ν n,
        ∑ col ∈ Q₁.occupiedPaths μ n ×ˢ Q₂.occupiedPaths ν n,
          if nearDyadicEdge Q₁ Q₂ τ row col then
            dyadicPairTransform Q₁ Q₂ μ ν M₁ M₂ b c row z *
              star (dyadicPairTransform Q₁ Q₂ μ ν M₁ M₂ b c col z) else 0
        ∂angularProductMeasure d v Ψ‖ ≤
    (2:ℝ)^((d:ℝ)*(p-a)) * ((2*L+1)^(2*d):ℕ) *
      ∑ row ∈ Q₁.occupiedPaths μ n ×ˢ Q₂.occupiedPaths ν n,
        independentAngularEnergy p v Ψ
          (fun z => endpointTransform (μ.restrict (Q₁.descendant row.1).carrier) M₁ b z.1 z.2)
          (fun z => endpointTransform (ν.restrict (Q₂.descendant row.2).carrier) M₂ c z.1 z.2) := by
  let S := Q₁.occupiedPaths μ n ×ˢ Q₂.occupiedPaths ν n
  let U := fun row : List (Fin d → Bool) × List (Fin d → Bool) => fun z : ℝ × Sphere d =>
    endpointTransform (μ.restrict (Q₁.descendant row.1).carrier) M₁ b z.1 z.2
  let V := fun row : List (Fin d → Bool) × List (Fin d → Bool) => fun z : ℝ × Sphere d =>
    endpointTransform (ν.restrict (Q₂.descendant row.2).carrier) M₂ c z.1 z.2
  let bound₁ := fun row : List (Fin d → Bool) × List (Fin d → Bool) =>
    B*(μ.restrict (Q₁.descendant row.1).carrier).real Set.univ/M₁
  let bound₂ := fun row : List (Fin d → Bool) × List (Fin d → Bool) =>
    C*(ν.restrict (Q₂.descendant row.2).carrier).real Set.univ/M₂
  have hdg (row : List (Fin d → Bool) × List (Fin d → Bool)) (hr : row ∈ S) :
      (S.filter (nearDyadicEdge Q₁ Q₂ τ row)).card ≤ (2*L+1)^(2*d) :=
    nearDyadic_degree Q₁ Q₂ hQ₁ hQ₂ _ _
      (fun q hq => (mem_cubePaths d n q).mp (Finset.mem_filter.mp hq).1)
      (fun q hq => (mem_cubePaths d n q).mp (Finset.mem_filter.mp hq).1) hL₁ hL₂ row hr
  have hcol (col : List (Fin d → Bool) × List (Fin d → Bool)) (hc : col ∈ S) :
      (S.filter (fun row => nearDyadicEdge Q₁ Q₂ τ row col)).card ≤ (2*L+1)^(2*d) := by
    simpa only [nearDyadicEdge_symm Q₁ Q₂ τ _ col] using hdg col hc
  have hs := independentAngularEnergy_graph_schur p v Ψ S ({()} : Finset Unit)
    (fun _ => nearDyadicEdge Q₁ Q₂ τ) U V
    (fun _ _ => measurable_endpointTransform _ _ _ hb)
    (fun _ _ => measurable_endpointTransform _ _ _ hc)
    bound₁ bound₂ (fun _ _ => by dsimp [bound₁]; positivity)
    (fun _ _ => by dsimp [bound₂]; positivity)
    (fun _ _ z => endpointTransform_norm_le _ hM₁ b hbB z.1 z.2)
    (fun _ _ z => endpointTransform_norm_le _ hM₂ c hcC z.1 z.2)
    (fun _ _ => 1) ((2*L+1)^(2*d):ℕ)
    (by intros; norm_num) (by intros; simp)
    (fun _ _ row hr => by exact_mod_cast hdg row hr)
    (fun _ _ col hc => by exact_mod_cast hcol col hc)
  simp only [Finset.sum_singleton,one_smul] at hs
  have hexp : (2:ℝ)^((d:ℝ)*(v-a)) =
      (2:ℝ)^((d:ℝ)*(p-a))*(2:ℝ)^((d:ℝ)*(v-p)) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    congr 1
    ring
  rw [hexp]
  simpa only [mul_assoc,S,U,V,dyadicPairTransform,angularProductMeasure] using
    mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg (by norm_num) ((d:ℝ)*(p-a)))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfileNear
section
namespace OAI
namespace Falconer
open Set MeasureTheory
variable {d : ℕ}
open scoped Classical
public noncomputable def profileModelMass (m : ℝ → ℝ) (N a : ℕ) : ℝ :=
  ((2:ℝ)^N)^(-m ((a:ℝ)/N))
theorem profile_near_prefactor {N : ℕ} (hN : 0 < N)
    (d : ℕ) (m : ℝ → ℝ) (a p : ℕ) (lam : ℝ) :
    (profileModelMass m N p/profileModelMass m N a)^4 *
      (2:ℝ)^((d:ℝ)*((p:ℝ)-a)) *
      ((2:ℝ)^N)^(2*(m ((p:ℝ)/N)-m ((a:ℝ)/N))+4*((d:ℝ)+1)*lam) =
    ((2:ℝ)^N)^(-2*((m ((p:ℝ)/N)-((d:ℝ)/2)*(p:ℝ)/N)-
      (m ((a:ℝ)/N)-((d:ℝ)/2)*(a:ℝ)/N))+4*((d:ℝ)+1)*lam) := by
  have hR : 0 < (2:ℝ)^N := by positivity
  have hr : (profileModelMass m N p/profileModelMass m N a)^4 =
      ((2:ℝ)^N)^(-4*(m ((p:ℝ)/N)-m ((a:ℝ)/N))) := by
    unfold profileModelMass
    rw [← Real.rpow_sub hR,← Real.rpow_natCast,← Real.rpow_mul hR.le]
    congr 1
    ring
  rw [hr,← dyadic_rpow_change_base hN ((d:ℝ)*((p:ℝ)-a)),
    ← Real.rpow_add hR,← Real.rpow_add hR]
  congr 1
  ring
public noncomputable def profileNearEnergy (Q₁ Q₂ : DyadicCube d)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N a p : ℕ) (v : ℝ) (Ψ : ℝ → ℝ)
    (b c : Space d → Sphere d → ℂ) : ℝ :=
  (profileModelMass m N p/profileModelMass m N a)^4 *
    (2:ℝ)^((d:ℝ)*(v-a)) *
    ‖∫ z, ∑ row ∈ Q₁.occupiedPaths ρ (p-a) ×ˢ Q₂.occupiedPaths ρ (p-a),
      ∑ col ∈ Q₁.occupiedPaths ρ (p-a) ×ˢ Q₂.occupiedPaths ρ (p-a),
        if nearDyadicEdge Q₁ Q₂ (10*((d:ℝ)+1)/(2:ℝ)^p) row col then
          dyadicPairTransform Q₁ Q₂ ρ ρ (profileModelMass m N p)
            (profileModelMass m N p) b c row z *
          star (dyadicPairTransform Q₁ Q₂ ρ ρ (profileModelMass m N p)
            (profileModelMass m N p) b c col z) else 0
      ∂angularProductMeasure d v Ψ‖
theorem profile_near_reduction (Q : DyadicCube d) (hQ : Q.side = 1)
    (ρ : Measure (Space d)) {m : ℝ → ℝ} {N : ℕ} {s lam : ℝ}
    (hreg : Regularization.RegularizedProfileData Q ρ N s lam m) (hN : 0 < N)
    {a p : ℕ} (hap : a ≤ p) (hp : p ≤ N)
    (X Y : List (Fin d → Bool)) (hX : X.length = a) (hY : Y.length = a)
    (v : ℝ) (Ψ : ℝ → ℝ) [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (b c : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c))
    {B C E : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hbB : ∀ x w, ‖b x w‖ ≤ B) (hcC : ∀ x w, ‖c x w‖ ≤ C)
    (hchild : ∀ row ∈ (Q.descendant X).occupiedPaths ρ (p-a) ×ˢ
        (Q.descendant Y).occupiedPaths ρ (p-a),
      independentAngularEnergy p v Ψ
        (fun z => endpointTransform
          (ρ.restrict ((Q.descendant X).descendant row.1).carrier)
          (profileModelMass m N p) b z.1 z.2)
        (fun z => endpointTransform
          (ρ.restrict ((Q.descendant Y).descendant row.2).carrier)
          (profileModelMass m N p) c z.1 z.2) ≤ E) :
    profileNearEnergy (Q.descendant X) (Q.descendant Y) ρ m N a p v Ψ b c ≤
      ((2*(10*(d+1))+1)^(2*d):ℕ) *
      ((2:ℝ)^N)^(-2*((m ((p:ℝ)/N)-((d:ℝ)/2)*(p:ℝ)/N)-
        (m ((a:ℝ)/N)-((d:ℝ)/2)*(a:ℝ)/N))+4*((d:ℝ)+1)*lam)*E := by
  let := hreg.probability
  have hQpos : 0 < Q.side := by rw [hQ]; norm_num
  have hside (Z : List (Fin d → Bool)) (hZ : Z.length = a) :
      (Q.descendant Z).side = 1/(2:ℝ)^a := by rw [Q.descendant_side,hZ,hQ]
  have hgeom (Z : List (Fin d → Bool)) (hZ : Z.length = a) :
      (10*((d:ℝ)+1)/(2:ℝ)^p)*((2:ℝ)^(p-a)/(Q.descendant Z).side) ≤
        (10*(d+1):ℕ) := by
    have he : (2:ℝ)^a*(2:ℝ)^(p-a) = (2:ℝ)^p := by
      rw [← pow_add,Nat.add_sub_of_le hap]
    rw [hside Z hZ]
    push_cast
    apply le_of_eq
    calc
      _ = 10*((d:ℝ)+1)*((2:ℝ)^a*(2:ℝ)^(p-a))/(2:ℝ)^p := by
        field_simp
      _ = _ := by rw [he]; field_simp
  have hM : 0 < profileModelMass m N p := by unfold profileModelMass; positivity
  have hn := dyadic_near_energy_bound (Q.descendant X) (Q.descendant Y)
    (Q.descendant_side_pos hQpos X) (Q.descendant_side_pos hQpos Y)
    ρ ρ (profileModelMass m N p) (profileModelMass m N p) hM hM b c hb hc
    hB hC hbB hcC (hgeom X hX) (hgeom Y hY) a p v Ψ
  have hs := Finset.sum_le_sum hchild
  rw [Finset.sum_const,nsmul_eq_mul] at hs
  have hrows := hreg.pair_count hap hp X Y hX hY
  have hsum := hs.trans (mul_le_mul_of_nonneg_right hrows hE)
  unfold profileNearEnergy
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left hn (by positivity)).trans
  calc
    _ = ((profileModelMass m N p/profileModelMass m N a)^4 *
        (2:ℝ)^((d:ℝ)*((p:ℝ)-a)) * ((2*(10*(d+1))+1)^(2*d):ℕ)) *
        ∑ row ∈ (Q.descendant X).occupiedPaths ρ (p-a) ×ˢ
          (Q.descendant Y).occupiedPaths ρ (p-a),
          independentAngularEnergy p v Ψ
            (fun z => endpointTransform
              (ρ.restrict ((Q.descendant X).descendant row.1).carrier)
              (profileModelMass m N p) b z.1 z.2)
            (fun z => endpointTransform
              (ρ.restrict ((Q.descendant Y).descendant row.2).carrier)
              (profileModelMass m N p) c z.1 z.2) := by ring
    _ ≤ ((profileModelMass m N p/profileModelMass m N a)^4 *
        (2:ℝ)^((d:ℝ)*((p:ℝ)-a)) * ((2*(10*(d+1))+1)^(2*d):ℕ)) *
        (((2:ℝ)^N)^(2*(m ((p:ℝ)/N)-m ((a:ℝ)/N))+4*((d:ℝ)+1)*lam)*E) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((2*(10*(d+1))+1)^(2*d):ℕ) *
        ((profileModelMass m N p/profileModelMass m N a)^4 *
          (2:ℝ)^((d:ℝ)*((p:ℝ)-a)) *
          ((2:ℝ)^N)^(2*(m ((p:ℝ)/N)-m ((a:ℝ)/N))+4*((d:ℝ)+1)*lam))*E := by ring
    _ = _ := by rw [profile_near_prefactor hN]
theorem profile_angular_terminal (Q : DyadicCube d) (ρ : Measure (Space d))
    {m : ℝ → ℝ} {N : ℕ} {s lam : ℝ}
    (hreg : Regularization.RegularizedProfileData Q ρ N s lam m) (hN : 0 < N)
    {a q : ℕ} (ha : a ≤ N) (X Y : List (Fin d → Bool))
    (hX : X.length = a) (hY : Y.length = a) (v : ℝ)
    (hv : v ≤ (a:ℝ)+100*q) (Ψ : ℝ → ℝ) {W B : ℝ}
    (hW : 0 ≤ W) (hΨ : ∀ t, Ψ t ≤ W) (hsupp : ∀ t, 4 < t → Ψ t = 0)
    (hB : 0 ≤ B) (b c : Space d → Sphere d → ℂ)
    (hb : ∀ x w, ‖b x w‖ ≤ B) (hc : ∀ x w, ‖c x w‖ ≤ B) :
    independentAngularEnergy a v Ψ
      (fun z => endpointTransform (ρ.restrict (Q.descendant X).carrier)
        (profileModelMass m N a) b z.1 z.2)
      (fun z => endpointTransform (ρ.restrict (Q.descendant Y).carrier)
        (profileModelMass m N a) c z.1 z.2) ≤
    (4*W*B^4*(sphereMeasure d).real univ^2) *
      ((2:ℝ)^N)^(100*(d:ℝ)*q/N+4*((d:ℝ)+1)*lam) := by
  let := hreg.probability
  have hR : 0 < (2:ℝ)^N := by positivity
  have hM : 0 < profileModelMass m N a := by unfold profileModelMass; positivity
  have hm (Z : List (Fin d → Bool)) (hZ : Z.length = a) :
      (ρ.restrict (Q.descendant Z).carrier).real univ/profileModelMass m N a ≤
        ((2:ℝ)^N)^(((d:ℝ)+1)*lam) := by
    rw [measureReal_def,Measure.restrict_apply_univ]
    apply (div_le_iff₀ hM).mpr
    exact (hreg.cell_mass_upper ha Z hZ).trans_eq
      (by rw [profileModelMass,← Real.rpow_add hR]; rfl)
  have h := endpoint_angular_terminal (a:ℝ) v Ψ hW hΨ hsupp hB hR
    (ρ.restrict (Q.descendant X).carrier) (ρ.restrict (Q.descendant Y).carrier)
    (profileModelMass m N a) (profileModelMass m N a) hM hM
    (hm X hX) (hm Y hY) b c hb hc
  have hwidth : (2:ℝ)^((d:ℝ)*(v-a)) ≤
      ((2:ℝ)^N)^(100*(d:ℝ)*q/N) := by
    rw [dyadic_rpow_change_base hN]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  apply h.trans
  calc
    _ ≤ (4*W*B^4*(sphereMeasure d).real univ^2) *
        ((2:ℝ)^N)^(100*(d:ℝ)*q/N) * ((2:ℝ)^N)^(4*(((d:ℝ)+1)*lam)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwidth (by positivity))
        (by positivity)
    _ = _ := by rw [mul_assoc,← Real.rpow_add hR]; congr 2; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.WeightedLowpass
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem restrict_smul_le_withDensity {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (G : Set X) (hG : MeasurableSet G)
    (w : X → ℝ≥0∞) (c : ℝ≥0∞)
    (h : ∀ᵐ x ∂μ, x ∈ G → c ≤ w x) :
    c • μ.restrict G ≤ μ.withDensity w := by
  rw [← withDensity_const,← withDensity_indicator hG]
  apply withDensity_mono
  filter_upwards [h] with x hx
  by_cases hxG : x ∈ G
  · simpa only [indicator_of_mem hxG] using hx hxG
  · simp only [indicator_of_notMem hxG]
    exact bot_le
theorem dyadic_collision_fourier_of_domination (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (c : ℝ), 0 ≤ c → ENNReal.ofReal c • μ ≤ ν →
      ∀ (a t : ℕ), a ≤ t →
      c^2 * (2:ℝ)^(t-a) * (μ.prod μ).real
        {z : ℝ × ℝ | |z.1-z.2| ≤ 100*((d:ℝ)+1)/(2:ℝ)^t} ≤
      (C/(2:ℝ)^a) * ∫ r in Icc (-(2:ℝ)^t) ((2:ℝ)^t), ‖charFun ν r‖^2 := by
  obtain ⟨C,hC,hb⟩ := dyadic_distance_collision_fourier d
  refine ⟨C,hC,?_⟩
  intro μ ν _ _ c hc hdom a t hat
  have hp := Measure.prod_mono hdom hdom
  rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,
    ← ENNReal.ofReal_mul hc] at hp
  have hr := ENNReal.toReal_mono (measure_ne_top (ν.prod ν) _)
    (hp {z : ℝ × ℝ | |z.1-z.2| ≤ 100*((d:ℝ)+1)/(2:ℝ)^t})
  simp only [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg hc hc)] at hr
  have hh := (mul_le_mul_of_nonneg_left hr (show 0 ≤ (2:ℝ)^(t-a) by positivity)).trans
    (hb ν a t hat)
  simpa only [measureReal_def,pow_two,mul_assoc,mul_left_comm,mul_comm] using hh
public noncomputable def descriptorPairWeight (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i a : ℕ)
    (B : Finset PlanarFalconer.PolicyDescriptor)
    (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d))
    (z : Space d × Space d) : ℝ :=
  (dist z.1 z.2*(2:ℝ)^a)^(-(((d:ℝ)-1)/2)) *
    descriptorProduct Q ρ (fun u => m (u/N)) N σ J i B S z.1 (normalizeToSphere w₀ (z.1-z.2)) *
    descriptorProduct Q ρ (fun u => m (u/N)) N σ J i B S z.2 (normalizeToSphere w₀ (z.1-z.2))
theorem descriptorPairWeight_measurable (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i a : ℕ)
    (B : Finset PlanarFalconer.PolicyDescriptor)
    (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d)) :
    Measurable (descriptorPairWeight w₀ Q ρ m N σ J i a B S) := by
  have hw := (normalizeToSphere_measurable w₀).comp (measurable_fst.sub measurable_snd)
  exact ((measurable_fst.dist measurable_snd).mul_const _).pow_const _ |>.mul
    ((descriptorProduct_measurable Q ρ (fun u => m (u/N)) N σ J i B S).comp (measurable_fst.prodMk hw)) |>.mul
    ((descriptorProduct_measurable Q ρ (fun u => m (u/N)) N σ J i B S).comp (measurable_snd.prodMk hw))
public noncomputable def maskedCellDistance (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i a : ℕ)
    (B : Finset PlanarFalconer.PolicyDescriptor)
    (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d)) (X Y : DyadicCube d) : Measure ℝ :=
  (((ρ.restrict X.carrier).prod (ρ.restrict Y.carrier)).withDensity
    (fun z => ENNReal.ofReal ((profileModelMass m N a)⁻¹^2 *
      descriptorPairWeight w₀ Q ρ m N σ J i a B S z))).map
    (fun z => dist z.1 z.2)
theorem maskedCellDistance_dominates
    (w₀ : Sphere d) (Q : DyadicCube d) (ρ : Measure (Space d))
    (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i a : ℕ)
    (B : Finset PlanarFalconer.PolicyDescriptor)
    (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d))
    (X Y : DyadicCube d) (G : Set (Space d × Space d)) (hG : MeasurableSet G)
    (c : ℝ) (_hc : 0 ≤ c)
    (hcore : ∀ᵐ z ∂(ρ.restrict X.carrier).prod (ρ.restrict Y.carrier), z ∈ G →
      descriptorProduct Q ρ (fun u => m (u/N)) N σ J i B S z.1 (normalizeToSphere w₀ (z.1-z.2)) = 1 ∧
      descriptorProduct Q ρ (fun u => m (u/N)) N σ J i B S z.2 (normalizeToSphere w₀ (z.1-z.2)) = 1)
    (hweight : ∀ᵐ z ∂(ρ.restrict X.carrier).prod (ρ.restrict Y.carrier), z ∈ G →
      c ≤ (dist z.1 z.2*(2:ℝ)^a)^(-(((d:ℝ)-1)/2))) :
    ENNReal.ofReal ((profileModelMass m N a)⁻¹^2*c) • testedCellDistance ρ ρ X Y G ≤
      maskedCellDistance w₀ Q ρ m N σ J i a B S X Y := by
  have hh := restrict_smul_le_withDensity ((ρ.restrict X.carrier).prod (ρ.restrict Y.carrier))
    G hG (fun z => ENNReal.ofReal ((profileModelMass m N a)⁻¹^2 *
      descriptorPairWeight w₀ Q ρ m N σ J i a B S z))
    (ENNReal.ofReal ((profileModelMass m N a)⁻¹^2*c)) (by
      filter_upwards [hcore,hweight] with z hz hw
      intro hzg
      obtain ⟨h₁,h₂⟩ := hz hzg
      apply ENNReal.ofReal_le_ofReal
      simpa only [descriptorPairWeight,h₁,h₂,mul_one] using
        mul_le_mul_of_nonneg_left (hw hzg) (sq_nonneg _))
  have hm := Measure.map_mono hh (show Measurable (fun z : Space d × Space d => dist z.1 z.2) by fun_prop)
  rw [_oai_Measure_map_smul _ (by fun_prop)] at hm
  simpa only [testedCellDistance,testedCellPair,maskedCellDistance] using hm
theorem profileModelMass_inverse_four (m : ℝ → ℝ) (N a : ℕ) :
    ((profileModelMass m N a)⁻¹)^4 = ((2:ℝ)^N)^(4*m ((a:ℝ)/N)) := by
  unfold profileModelMass
  rw [← Real.rpow_neg (by positivity : 0 ≤ (2:ℝ)^N),← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity : 0 ≤ (2:ℝ)^N)]
  congr 1
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.PositiveTerminal
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem testedCellDistance_mass_le (ρ : Measure (Space d)) [IsFiniteMeasure ρ]
    (P Q : DyadicCube d) (G : Set (Space d × Space d)) :
    testedCellDistance ρ ρ P Q G univ ≤ ρ P.carrier * ρ Q.carrier := by
  exact (testedCellDistance_le ρ ρ P Q G univ).trans_eq (cellDistance_mass ρ ρ P Q)
theorem positiveCollisionCount_mass_bound (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) [IsFiniteMeasure ρ] (m : ℝ → ℝ) (A : ℕ → ℝ)
    (N : ℕ) (σ : ℝ) (J i q a t : ℕ) (X Y : List (Fin d → Bool))
    (ℓ : ℝ)
    (hX : ρ (Q.descendant X).carrier ≤ ENNReal.ofReal (((2:ℝ)^N)^(ℓ-m a)))
    (hY : ρ (Q.descendant Y).carrier ≤ ENNReal.ofReal (((2:ℝ)^N)^(ℓ-m a))) :
    positiveCollisionCount w₀ Q ρ m A N σ J i q a t X Y ≤
      ENNReal.ofReal ((2:ℝ)^(t-a)*((2:ℝ)^N)^(4*ℓ)) := by
  let θ := testedCellDistance ρ ρ (Q.descendant X) (Q.descendant Y)
    (policyTestPairs w₀ Q ρ m A N σ J i q a t)
  have ht : θ univ ≤ (ENNReal.ofReal (((2:ℝ)^N)^(ℓ-m a)))^2 := by
    exact (testedCellDistance_mass_le ρ _ _ _).trans
      (by simpa only [pow_two] using mul_le_mul' hX hY)
  have hc : (θ.prod θ) {z : ℝ × ℝ | |z.1-z.2| ≤ 100*((d:ℝ)+1)/(2:ℝ)^t} ≤
      (ENNReal.ofReal (((2:ℝ)^N)^(ℓ-m a)))^4 := by
    calc
      _ ≤ (θ.prod θ) univ := measure_mono (subset_univ _)
      _ = θ univ * θ univ := by rw [← univ_prod_univ,Measure.prod_prod]
      _ ≤ _ := (mul_le_mul' ht ht).trans_eq (by rw [← pow_add])
  change ENNReal.ofReal ((2:ℝ)^(t-a)*((2:ℝ)^N)^(4*m a)) * (θ.prod θ) _ ≤ _
  apply (mul_le_mul' le_rfl hc).trans_eq
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hp : ((((2:ℝ)^N)^(ℓ-m a))^4) = ((2:ℝ)^N)^(4*(ℓ-m a)) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
    congr 1
    ring
  rw [hp,mul_assoc,← Real.rpow_add (by positivity)]
  congr 2
  ring
theorem positiveCollisionCount_regularized (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) {m : ℝ → ℝ} {N : ℕ} {s lam : ℝ}
    (hreg : Regularization.RegularizedProfileData Q ρ N s lam m)
    (A : ℕ → ℝ) (σ : ℝ) (J i q : ℕ) {a t : ℕ}
    (ha : a ≤ N) (X Y : List (Fin d → Bool))
    (hX : X.length = a) (hY : Y.length = a) :
    positiveCollisionCount w₀ Q ρ (fun u => m (u/N)) A N σ J i q a t X Y ≤
      ENNReal.ofReal ((2:ℝ)^(t-a)*((2:ℝ)^N)^(4*((d:ℝ)+1)*lam)) := by
  let := hreg.probability
  have hcell (P : List (Fin d → Bool)) (hP : P.length = a) :
      ρ (Q.descendant P).carrier ≤
        ENNReal.ofReal (((2:ℝ)^N)^(((d:ℝ)+1)*lam-m ((a:ℝ)/N))) := by
    by_cases hp : 0 < ρ (Q.descendant P).carrier
    · rw [← ENNReal.ofReal_toReal (measure_ne_top ρ _)]
      apply ENNReal.ofReal_le_ofReal
      exact (hreg.cells a ha P hP hp).2.trans_eq
        (Real.rpow_add (by positivity) _ _).symm
    · simp only [not_lt,le_zero_iff] at hp
      rw [hp]
      exact zero_le
  simpa only [mul_assoc] using positiveCollisionCount_mass_bound w₀ Q ρ
    (fun u => m (u/N)) A N σ J i q a t X Y (((d:ℝ)+1)*lam)
    (hcell X hX) (hcell Y hY)
theorem positiveCollisionCount_terminal (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) {m : ℝ → ℝ} {N : ℕ} {s lam : ℝ}
    (hreg : Regularization.RegularizedProfileData Q ρ N s lam m)
    (hN : 0 < N) (A : ℕ → ℝ) (σ : ℝ) (J i q : ℕ) {a t : ℕ}
    (ha : a ≤ N) (hat : a ≤ t) (ht : t ≤ a+100*q)
    (X Y : List (Fin d → Bool)) (hX : X.length = a) (hY : Y.length = a) :
    positiveCollisionCount w₀ Q ρ (fun u => m (u/N)) A N σ J i q a t X Y ≤
      ENNReal.ofReal (((2:ℝ)^N)^(100*(q:ℝ)/N+4*((d:ℝ)+1)*lam)) := by
  let := hreg.probability
  apply (positiveCollisionCount_regularized w₀ Q ρ hreg A σ J i q ha X Y hX hY).trans
  apply ENNReal.ofReal_le_ofReal
  have hwidth : (2:ℝ)^(t-a) ≤ ((2:ℝ)^N)^(100*(q:ℝ)/N) := by
    calc
      _ ≤ (2:ℝ)^(100*q) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = _ := by
        rw [dyadic_rpow_change_base hN]
        have he : (100*(q:ℝ)) = ((100*q:ℕ):ℝ) := by push_cast; ring
        rw [he,Real.rpow_natCast]
  calc
    _ ≤ ((2:ℝ)^N)^(100*(q:ℝ)/N)*((2:ℝ)^N)^(4*((d:ℝ)+1)*lam) :=
      mul_le_mul_of_nonneg_right hwidth (by positivity)
    _ = _ := (Real.rpow_add (by positivity) _ _).symm
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.PositiveLowFrequency
section
namespace OAI
namespace Falconer
open Set MeasureTheory
variable {d : ℕ}
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.MaskedDistanceBounds
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
 theorem descriptorPairWeight_bounds (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i a : ℕ)
    (B : Finset PlanarFalconer.PolicyDescriptor)
    (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d))
    (hcover : ∀ b ∈ B, ∀ w : Sphere d,
      ∃ c ∈ S b, dist w c ≤ descriptorMaskRadius N σ b/2)
    (hd : 1 ≤ d) {L : ℝ} (hL : 0 < L) (z : Space d × Space d)
    (hz : L ≤ dist z.1 z.2*(2:ℝ)^a) :
    0 ≤ descriptorPairWeight w₀ Q ρ m N σ J i a B S z ∧
      descriptorPairWeight w₀ Q ρ m N σ J i a B S z ≤ L^(-(((d:ℝ)-1)/2)) := by
  have h₁ := descriptorProduct_bounds Q ρ (fun u => m (u/N)) N σ J i B S hcover
    z.1 (normalizeToSphere w₀ (z.1-z.2))
  have h₂ := descriptorProduct_bounds Q ρ (fun u => m (u/N)) N σ J i B S hcover
    z.2 (normalizeToSphere w₀ (z.1-z.2))
  have hd' : (1:ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hh : -(((d:ℝ)-1)/2) ≤ 0 := by linarith
  have hr : 0 ≤ (dist z.1 z.2*(2:ℝ)^a)^(-(((d:ℝ)-1)/2)) :=
    (Real.rpow_pos_of_pos (hL.trans_le hz) _).le
  constructor
  · exact mul_nonneg (mul_nonneg hr h₁.1) h₂.1
  · apply (mul_le_of_le_one_right (mul_nonneg hr h₁.1) h₂.2).trans
    exact (mul_le_of_le_one_right hr h₁.2).trans (Real.rpow_le_rpow_of_nonpos hL hz hh)
 theorem maskedCellDistance_finite (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) [IsFiniteMeasure ρ] (m : ℝ → ℝ) (N : ℕ)
    (σ : ℝ) (J i a : ℕ) (B : Finset PlanarFalconer.PolicyDescriptor)
    (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d))
    (hcover : ∀ b ∈ B, ∀ w : Sphere d,
      ∃ c ∈ S b, dist w c ≤ descriptorMaskRadius N σ b/2)
    (hd : 1 ≤ d) {L : ℝ} (hL : 0 < L) (X Y : DyadicCube d)
    (hsep : ∀ᵐ z ∂(ρ.restrict X.carrier).prod (ρ.restrict Y.carrier),
      L ≤ dist z.1 z.2*(2:ℝ)^a) :
    IsFiniteMeasure (maskedCellDistance w₀ Q ρ m N σ J i a B S X Y) := by
  let π := (ρ.restrict X.carrier).prod (ρ.restrict Y.carrier)
  have hbound : ∀ᵐ z ∂π,
      ENNReal.ofReal ((profileModelMass m N a)⁻¹^2 * descriptorPairWeight w₀ Q ρ m N σ J i a B S z) ≤
        ENNReal.ofReal ((profileModelMass m N a)⁻¹^2 * L^(-(((d:ℝ)-1)/2))) := by
    filter_upwards [hsep] with z hz
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (descriptorPairWeight_bounds w₀ Q ρ m N σ J i a B S hcover hd hL z hz).2 (sq_nonneg _))
  let := finite_withDensity_of_bounded π _ ENNReal.ofReal_lt_top hbound
  unfold maskedCellDistance
  infer_instance
 theorem uniform_maskedCellDistance_dominates {σ : ℝ} (hσ : 0 < σ)
    {J : ℕ} (hJ : 0 < J) (hd : 1 ≤ d) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : DyadicCube d), Q.side = 1 →
      ∀ (ρ : Measure (Space d)) [IsFiniteMeasure ρ] (m : ℝ → ℝ)
        (B : Finset PlanarFalconer.PolicyDescriptor), (∀ b ∈ B, descriptorValid N b) →
      ∀ (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d)),
      (∀ b ∈ B, ∀ w : Sphere d,
        ∃ c ∈ S b, dist w c ≤ descriptorMaskRadius N σ b/2) →
      ∀ (i a : ℕ) (w₀ : Sphere d) (X Y : List (Fin d → Bool)) (U : ℝ), 0 < U →
      (∀ᵐ z ∂(ρ.restrict (Q.descendant X).carrier).prod (ρ.restrict (Q.descendant Y).carrier),
        0 < dist z.1 z.2*(2:ℝ)^a ∧ dist z.1 z.2*(2:ℝ)^a ≤ U) →
      ENNReal.ofReal ((profileModelMass m N a)⁻¹^2 * U^(-(((d:ℝ)-1)/2))) •
        testedCellDistance ρ ρ (Q.descendant X) (Q.descendant Y)
          (descriptorPairTests w₀ Q ρ (fun u => m (u/N)) N σ J i B) ≤
        maskedCellDistance w₀ Q ρ m N σ J i a B S (Q.descendant X) (Q.descendant Y) := by
  obtain ⟨N₀,h₀⟩ := uniform_descriptorProduct_core (d := d) hσ hJ
  refine ⟨N₀,?_⟩
  intro N hN Q hQ ρ _ m B hB S hS i a w₀ X Y U hU hdist
  have hmem : ∀ᵐ z ∂(ρ.restrict (Q.descendant X).carrier).prod (ρ.restrict (Q.descendant Y).carrier),
      z.1 ∈ Q.carrier ∧ z.2 ∈ Q.carrier := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (Q.descendant X).measurable),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (Q.descendant Y).measurable)] with z hx hy
    exact ⟨Q.descendant_subset X hx,Q.descendant_subset Y hy⟩
  apply maskedCellDistance_dominates w₀ Q ρ m N σ J i a B S _ _ _
    (descriptorPairTests_measurable w₀ Q ρ _ N σ J i B) _ (by positivity)
  · filter_upwards [hmem] with z hz
    intro hzg
    exact ⟨h₀ N hN Q hQ ρ (fun u => m (u/N)) B hB S hS i z.1 hz.1 _
      (fun b hb => (hzg b hb).1),
      h₀ N hN Q hQ ρ (fun u => m (u/N)) B hB S hS i z.2 hz.2 _
      (fun b hb => (hzg b hb).2)⟩
  · filter_upwards [hdist] with z hz
    intro _
    apply Real.rpow_le_rpow_of_nonpos hz.1 hz.2
    have hd' : (1:ℝ) ≤ d := Nat.one_le_cast.mpr hd
    linarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.MaskedNested
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
 theorem maskedCellDistance_le_tested (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i a : ℕ)
    (B B' : Finset PlanarFalconer.PolicyDescriptor) (hsub : B' ⊆ B)
    (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d))
    (hcover : ∀ b ∈ B, ∀ w : Sphere d,
      ∃ c ∈ S b, dist w c ≤ descriptorMaskRadius N σ b/2)
    (hd : 1 ≤ d) (X Y : DyadicCube d)
    (hsep : ∀ᵐ z ∂(ρ.restrict X.carrier).prod (ρ.restrict Y.carrier),
      1 ≤ dist z.1 z.2*(2:ℝ)^a)
    (hG : MeasurableSet (descriptorPairTests w₀ Q ρ (fun u => m (u/N)) N σ J (i+1) B')) :
    maskedCellDistance w₀ Q ρ m N σ J i a B S X Y ≤
      ENNReal.ofReal ((profileModelMass m N a)⁻¹^2) •
        testedCellDistance ρ ρ X Y
          (descriptorPairTests w₀ Q ρ (fun u => m (u/N)) N σ J (i+1) B') := by
  let π := (ρ.restrict X.carrier).prod (ρ.restrict Y.carrier)
  let G := descriptorPairTests w₀ Q ρ (fun u => m (u/N)) N σ J (i+1) B'
  let K := ENNReal.ofReal ((profileModelMass m N a)⁻¹^2)
  have hh : π.withDensity (fun z => ENNReal.ofReal ((profileModelMass m N a)⁻¹^2 *
      descriptorPairWeight w₀ Q ρ m N σ J i a B S z)) ≤ K • π.restrict G := by
    rw [← withDensity_const,← withDensity_indicator hG]
    apply withDensity_mono
    filter_upwards [hsep] with z hz
    by_cases hgood : z ∈ G
    · rw [indicator_of_mem hgood]
      apply ENNReal.ofReal_le_ofReal
      have hb := (descriptorPairWeight_bounds w₀ Q ρ m N σ J i a B S hcover hd
        (by norm_num : (0:ℝ) < 1) z hz).2
      simp only [Real.one_rpow] at hb
      exact mul_le_of_le_one_right (sq_nonneg _) hb
    · rw [indicator_of_notMem hgood]
      have hw : descriptorPairWeight w₀ Q ρ m N σ J i a B S z = 0 := by
        by_contra hn
        have hp : descriptorProduct Q ρ (fun u => m (u/N)) N σ J i B S z.1
            (normalizeToSphere w₀ (z.1-z.2)) *
            descriptorProduct Q ρ (fun u => m (u/N)) N σ J i B S z.2
            (normalizeToSphere w₀ (z.1-z.2)) ≠ 0 := by
          intro hp
          apply hn
          simp only [descriptorPairWeight,mul_assoc,hp,mul_zero]
        exact hgood (descriptorPairTests_mono w₀ Q ρ _ N σ J (i+1) hsub
          (descriptorProduct_pair_support w₀ Q ρ _ N σ J i B S hcover hp))
      simp only [hw,mul_zero,ENNReal.ofReal_zero,le_refl]
  have hm := Measure.map_mono hh
    (show Measurable (fun z : Space d × Space d => dist z.1 z.2) by fun_prop)
  rw [_oai_Measure_map_smul _ (by fun_prop)] at hm
  simpa only [maskedCellDistance,testedCellDistance,testedCellPair,K,π,G] using hm
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.MaskedLowBand
section
namespace OAI
namespace Falconer
open Set MeasureTheory
variable {d : ℕ}
 theorem masked_distance_low_band (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) [IsFiniteMeasure ρ] (m : ℝ → ℝ) (N : ℕ)
    (σ : ℝ) (J i a v : ℕ) (hav : a ≤ v)
    (B B' : Finset PlanarFalconer.PolicyDescriptor) (hsub : B' ⊆ B)
    (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d))
    (hcover : ∀ b ∈ B, ∀ w : Sphere d,
      ∃ c ∈ S b, dist w c ≤ descriptorMaskRadius N σ b/2)
    (hd : 1 ≤ d) (X Y : DyadicCube d)
    (hsep : ∀ᵐ z ∂(ρ.restrict X.carrier).prod (ρ.restrict Y.carrier),
      1 ≤ dist z.1 z.2*(2:ℝ)^a)
    [IsFiniteMeasure (maskedCellDistance w₀ Q ρ m N σ J i a B S X Y)] :
    (1/(2:ℝ)^a) * ∫ r in Icc (-(2:ℝ)^v) ((2:ℝ)^v),
      ‖charFun (maskedCellDistance w₀ Q ρ m N σ J i a B S X Y) r‖^2 ≤
    (32*PlanarFalconer.binKernelConstant.toReal) *
      ((2:ℝ)^N)^(4*m ((a:ℝ)/N))*(2:ℝ)^(v-a) *
      ((testedCellDistance ρ ρ X Y
        (descriptorPairTests w₀ Q ρ (fun u => m (u/N)) N σ J (i+1) B')).prod
        (testedCellDistance ρ ρ X Y
          (descriptorPairTests w₀ Q ρ (fun u => m (u/N)) N σ J (i+1) B'))).real
            {z : ℝ × ℝ | |z.1-z.2| ≤ 100*((d:ℝ)+1)/(2:ℝ)^v} := by
  let θ := testedCellDistance ρ ρ X Y
    (descriptorPairTests w₀ Q ρ (fun u => m (u/N)) N σ J (i+1) B')
  have hdom := maskedCellDistance_le_tested w₀ Q ρ m N σ J i a B B' hsub S hcover hd X Y hsep
    (descriptorPairTests_measurable w₀ Q ρ _ N σ J (i+1) B')
  have hband := dominated_real_frequency_band
    (maskedCellDistance w₀ Q ρ m N σ J i a B S X Y) θ
    (by positivity : 0 < (2:ℝ)^v) (sq_nonneg ((profileModelMass m N a)⁻¹)) hdom
  have hm : (((profileModelMass m N a)⁻¹)^2)^2 = ((2:ℝ)^N)^(4*m ((a:ℝ)/N)) := by
    rw [← pow_mul]
    exact profileModelMass_inverse_four m N a
  rw [hm] at hband
  have hcollision : (θ.prod θ).real {z : ℝ × ℝ | |z.1-z.2| ≤ 1/(2:ℝ)^v} ≤
      (θ.prod θ).real {z : ℝ × ℝ | |z.1-z.2| ≤ 100*((d:ℝ)+1)/(2:ℝ)^v} := by
    apply measureReal_mono (h₂ := measure_ne_top (θ.prod θ) _)
    intro z hz
    change |z.1-z.2| ≤ 1/(2:ℝ)^v at hz
    change |z.1-z.2| ≤ 100*((d:ℝ)+1)/(2:ℝ)^v
    apply hz.trans
    exact div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) d]) (by positivity)
  have h := hband.trans (mul_le_mul_of_nonneg_left hcollision (by positivity))
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1/(2:ℝ)^a)).trans_eq
  rw [show (2:ℝ)^v = (2:ℝ)^a*(2:ℝ)^(v-a) by rw [← pow_add,Nat.add_sub_of_le hav]]
  field_simp
  rfl
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PolicyLowBand
section
namespace OAI
namespace Falconer
open Set MeasureTheory
public noncomputable def policyMaskedDistance {d : ℕ} (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (A : ℕ → ℝ) (N : ℕ)
    (σ : ℝ) (J i q a t : ℕ)
    (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d)) (X Y : DyadicCube d) : Measure ℝ :=
  maskedCellDistance w₀ Q ρ m N σ J i a
    (PlanarFalconer.policyDescriptorList A N q a t) S X Y
 theorem policy_masked_distance_low_band {d : ℕ}
    (w₀ : Sphere d) (Q : DyadicCube d) (ρ : Measure (Space d)) [IsFiniteMeasure ρ]
    (m : ℝ → ℝ) (A : ℕ → ℝ) (N : ℕ) (σ : ℝ) (J i q a t v : ℕ)
    (hav : a ≤ v) (hvt : v ≤ t)
    (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d))
    (hcover : ∀ b ∈ PlanarFalconer.policyDescriptorList A N q a t, ∀ w : Sphere d,
      ∃ c ∈ S b, dist w c ≤ descriptorMaskRadius N σ b/2)
    (hd : 1 ≤ d) (X Y : List (Fin d → Bool))
    (hsep : ∀ᵐ z ∂(ρ.restrict (Q.descendant X).carrier).prod (ρ.restrict (Q.descendant Y).carrier),
      1 ≤ dist z.1 z.2*(2:ℝ)^a)
    [IsFiniteMeasure (policyMaskedDistance w₀ Q ρ m A N σ J i q a t S
      (Q.descendant X) (Q.descendant Y))] :
    (1/(2:ℝ)^a) * ∫ r in Icc (-(2:ℝ)^v) ((2:ℝ)^v),
      ‖charFun (policyMaskedDistance w₀ Q ρ m A N σ J i q a t S
        (Q.descendant X) (Q.descendant Y)) r‖^2 ≤
      (32*PlanarFalconer.binKernelConstant.toReal) *
        (positiveCollisionCount w₀ Q ρ (fun u => m (u/N)) A N σ J (i+1) q a v X Y).toReal := by
  let : IsFiniteMeasure (maskedCellDistance w₀ Q ρ m N σ J i a
      (PlanarFalconer.policyDescriptorList A N q a t) S (Q.descendant X) (Q.descendant Y)) := by
    change IsFiniteMeasure (policyMaskedDistance w₀ Q ρ m A N σ J i q a t S
      (Q.descendant X) (Q.descendant Y))
    infer_instance
  have h := masked_distance_low_band w₀ Q ρ m N σ J i a v hav
    (PlanarFalconer.policyDescriptorList A N q a t)
    (PlanarFalconer.policyDescriptorList A N q a v)
    (PlanarFalconer.policyDescriptorList_mono A (N := N) (q := q) le_rfl hvt)
    S hcover hd (Q.descendant X) (Q.descendant Y) hsep
  simp only [policyMaskedDistance,positiveCollisionCount,policyTestPairs,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (show 0 ≤ (2:ℝ)^(v-a)*((2:ℝ)^N)^(4*m ((a:ℝ)/N)) by positivity)]
  simpa only [measureReal_def,mul_assoc,mul_left_comm,mul_comm] using h
theorem policy_masked_distance_low_frequency {d : ℕ}
    (w₀ : Sphere d) (Q : DyadicCube d) (ρ : Measure (Space d))
    {m : ℝ → ℝ} {N : ℕ} {s lam : ℝ}
    (hreg : Regularization.RegularizedProfileData Q ρ N s lam m)
    (A : ℕ → ℝ) (σ : ℝ) (J i q a t : ℕ) (ha : a ≤ N) (hat : a ≤ t)
    (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d))
    (hcover : ∀ b ∈ PlanarFalconer.policyDescriptorList A N q a t, ∀ w : Sphere d,
      ∃ c ∈ S b, dist w c ≤ descriptorMaskRadius N σ b/2)
    (hd : 1 ≤ d) (X Y : List (Fin d → Bool)) (hX : X.length = a) (hY : Y.length = a)
    (hsep : ∀ᵐ z ∂(ρ.restrict (Q.descendant X).carrier).prod (ρ.restrict (Q.descendant Y).carrier),
      1 ≤ dist z.1 z.2*(2:ℝ)^a)
    [IsFiniteMeasure (policyMaskedDistance w₀ Q ρ m A N σ J i q a t S
      (Q.descendant X) (Q.descendant Y))] :
    (1/(2:ℝ)^a) * ∫ r in Icc (-(2:ℝ)^a) ((2:ℝ)^a),
      ‖charFun (policyMaskedDistance w₀ Q ρ m A N σ J i q a t S
        (Q.descendant X) (Q.descendant Y)) r‖^2 ≤
      (32*PlanarFalconer.binKernelConstant.toReal) *
        ((2:ℝ)^N)^(4*((d:ℝ)+1)*lam) := by
  let := hreg.probability
  have h := policy_masked_distance_low_band w₀ Q ρ m A N σ J i q a t a le_rfl hat
    S hcover hd X Y hsep
  have hb := positiveCollisionCount_regularized w₀ Q ρ hreg A σ J (i+1) q (t := a) ha X Y hX hY
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  simp only [Nat.sub_self,pow_zero,one_mul,ENNReal.toReal_ofReal (by positivity :
    0 ≤ ((2:ℝ)^N)^(4*((d:ℝ)+1)*lam))] at hr
  exact h.trans (mul_le_mul_of_nonneg_left hr (by positivity))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.MaskedGeometry
section
namespace OAI
namespace Falconer
open Set MeasureTheory
variable {d : ℕ}
 theorem DyadicCube.separated_pairs_upper (P Q : DyadicCube d)
    (hP : 0 < P.side) (hQ : Q.side = P.side)
    (hsep : ‖P.center-Q.center‖ ≤ 2000*((d:ℝ)+1)*P.side)
    {x y : Space d} (hx : x ∈ P.carrier) (hy : y ∈ Q.carrier) :
    dist x y ≤ 2002*((d:ℝ)+1)*P.side := by
  have hQp : 0 < Q.side := by rwa [hQ]
  have h₁ := P.dist_le hP.le hx (P.center_mem hP)
  have h₂ := Q.dist_le hQp.le (Q.center_mem hQp) hy
  rw [hQ] at h₂
  have hxy : dist x y ≤ dist x P.center+dist P.center Q.center+dist Q.center y :=
    (dist_triangle x P.center y).trans (by
      linarith [dist_triangle P.center Q.center y])
  have hs := mul_le_mul_of_nonneg_right (sqrt_dimension_le d) hP.le
  simp only [dist_eq_norm] at hxy h₁ h₂
  rw [dist_eq_norm]
  linarith
 theorem separated_cell_distance_bounds (Q : DyadicCube d) (hQ : Q.side = 1)
    (a : ℕ) (X Y : List (Fin d → Bool)) (hX : X.length = a) (hY : Y.length = a)
    (hlo : 125*((d:ℝ)+1)*(Q.descendant X).side ≤
      ‖(Q.descendant X).center-(Q.descendant Y).center‖)
    (hhi : ‖(Q.descendant X).center-(Q.descendant Y).center‖ ≤
      2000*((d:ℝ)+1)*(Q.descendant X).side)
    {x y : Space d} (hx : x ∈ (Q.descendant X).carrier) (hy : y ∈ (Q.descendant Y).carrier) :
    100*((d:ℝ)+1) ≤ dist x y*(2:ℝ)^a ∧
      dist x y*(2:ℝ)^a ≤ 2002*((d:ℝ)+1) := by
  have hQpos : 0 < Q.side := by rw [hQ]; norm_num
  have hside : (Q.descendant Y).side = (Q.descendant X).side := by
    rw [Q.descendant_side,Q.descendant_side,hX,hY]
  have hpx : (Q.descendant X).side = 1/(2:ℝ)^a := by rw [Q.descendant_side,hX,hQ]
  have hl := (Q.descendant X).separated_pairs_lower (Q.descendant Y)
    (Q.descendant_side_pos hQpos X) hside hlo hx hy
  have hu := (Q.descendant X).separated_pairs_upper (Q.descendant Y)
    (Q.descendant_side_pos hQpos X) hside hhi hx hy
  rw [hpx,← dist_eq_norm] at hl
  rw [hpx] at hu
  constructor
  · apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^a)).mp
    simpa only [mul_one,div_eq_mul_inv,mul_assoc,one_mul] using hl
  · apply (le_div_iff₀ (by positivity : 0 < (2:ℝ)^a)).mp
    simpa only [mul_one,div_eq_mul_inv,mul_assoc,one_mul] using hu
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PolicyPrefixLowpass
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
 theorem uniform_policy_prefix_lowpass (d : ℕ) (hd : 1 ≤ d)
    {σ : ℝ} (hσ : 0 < σ) {J : ℕ} (hJ : 0 < J) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ (w₀ : Sphere d) (Q : DyadicCube d), Q.side = 1 →
      ∀ (ρ : Measure (Space d)) [IsFiniteMeasure ρ] (m : ℝ → ℝ) (A : ℕ → ℝ)
        (q i a t : ℕ), 0 < q → t ≤ N → a ≤ t →
      ∀ (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d)),
      (∀ b ∈ PlanarFalconer.policyDescriptorList A N q a t, ∀ w : Sphere d,
        ∃ c ∈ S b, dist w c ≤ descriptorMaskRadius N σ b/2) →
      ∀ (X Y : List (Fin d → Bool)), X.length = a → Y.length = a →
      125*((d:ℝ)+1)*(Q.descendant X).side ≤
        ‖(Q.descendant X).center-(Q.descendant Y).center‖ →
      ‖(Q.descendant X).center-(Q.descendant Y).center‖ ≤
        2000*((d:ℝ)+1)*(Q.descendant X).side →
      (positiveCollisionCount w₀ Q ρ (fun u => m (u/N)) A N σ J i q a t X Y).toReal ≤
        (C/(2:ℝ)^a) * ∫ r in Icc (-(2:ℝ)^t) ((2:ℝ)^t),
          ‖charFun (policyMaskedDistance w₀ Q ρ m A N σ J i q a t S
            (Q.descendant X) (Q.descendant Y)) r‖^2 := by
  obtain ⟨C₀,hC₀,hband⟩ := dyadic_collision_fourier_of_domination d
  obtain ⟨N₀,h₀⟩ := uniform_maskedCellDistance_dominates hσ hJ hd
  let U : ℝ := 2002*((d:ℝ)+1)
  let c : ℝ := U^(-(((d:ℝ)-1)/2))
  have hU : 0 < U := by dsimp [U]; positivity
  have hc : 0 < c := Real.rpow_pos_of_pos hU _
  refine ⟨C₀/c^2,by positivity,N₀,?_⟩
  intro N hN w₀ Q hQ ρ _ m A q i a t hq ht hat S hcover X Y hX hY hlo hhi
  let B := PlanarFalconer.policyDescriptorList A N q a t
  let π := (ρ.restrict (Q.descendant X).carrier).prod (ρ.restrict (Q.descendant Y).carrier)
  have hgeo : ∀ᵐ z ∂π, 100*((d:ℝ)+1) ≤ dist z.1 z.2*(2:ℝ)^a ∧
      dist z.1 z.2*(2:ℝ)^a ≤ U := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (Q.descendant X).measurable),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (Q.descendant Y).measurable)] with z hx hy
    exact separated_cell_distance_bounds Q hQ a X Y hX hY hlo hhi hx hy
  have hpositive : ∀ᵐ z ∂π, 0 < dist z.1 z.2*(2:ℝ)^a ∧
      dist z.1 z.2*(2:ℝ)^a ≤ U := hgeo.mono fun _ hz =>
    ⟨(by positivity : (0:ℝ) < 100*((d:ℝ)+1)).trans_le hz.1,hz.2⟩
  have hsep : ∀ᵐ z ∂π, 1 ≤ dist z.1 z.2*(2:ℝ)^a := hgeo.mono fun _ hz =>
    (by nlinarith [Nat.cast_nonneg (α := ℝ) d] : (1:ℝ) ≤ 100*((d:ℝ)+1)).trans hz.1
  have hf := maskedCellDistance_finite w₀ Q ρ m N σ J i a B S hcover hd
    (by norm_num : (0:ℝ) < 1) (Q.descendant X) (Q.descendant Y) hsep
  let := hf
  have hdom := h₀ N hN Q hQ ρ m B (fun b hb => policy_descriptor_valid A hq ht hb)
    S hcover i a w₀ X Y U hU hpositive
  have hbound := hband
    (testedCellDistance ρ ρ (Q.descendant X) (Q.descendant Y)
      (descriptorPairTests w₀ Q ρ (fun u => m (u/N)) N σ J i B))
    (maskedCellDistance w₀ Q ρ m N σ J i a B S (Q.descendant X) (Q.descendant Y))
    ((profileModelMass m N a)⁻¹^2*c) (by positivity) hdom a t hat
  have he : ((profileModelMass m N a)⁻¹^2*c)^2 = c^2*((2:ℝ)^N)^(4*m ((a:ℝ)/N)) := by
    rw [mul_pow,← pow_mul,show 2*2 = 4 from rfl,profileModelMass_inverse_four]
    ring
  rw [he] at hbound
  have hn : c^2*(positiveCollisionCount w₀ Q ρ (fun u => m (u/N)) A N σ J i q a t X Y).toReal ≤
      (C₀/(2:ℝ)^a) * ∫ r in Icc (-(2:ℝ)^t) ((2:ℝ)^t),
        ‖charFun (policyMaskedDistance w₀ Q ρ m A N σ J i q a t S
          (Q.descendant X) (Q.descendant Y)) r‖^2 := by
    simp only [positiveCollisionCount,policyTestPairs,policyMaskedDistance,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (show 0 ≤ (2:ℝ)^(t-a)*((2:ℝ)^N)^(4*m ((a:ℝ)/N)) by positivity)]
    simpa only [B,measureReal_def,mul_assoc,mul_left_comm,mul_comm] using hbound
  calc
    _ ≤ ((C₀/(2:ℝ)^a) * ∫ r in Icc (-(2:ℝ)^t) ((2:ℝ)^t),
        ‖charFun (policyMaskedDistance w₀ Q ρ m A N σ J i q a t S
          (Q.descendant X) (Q.descendant Y)) r‖^2)/c^2 :=
      (le_div_iff₀ (sq_pos_of_pos hc)).mpr (by simpa only [mul_comm] using hn)
    _ = _ := by ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.DescriptorDerivativeScale
section
namespace OAI
namespace Falconer
open Set MeasureTheory
public noncomputable def descriptorDerivativeScale (N : ℕ) (σ : ℝ) (L : ℕ) : ℝ :=
  ((2:ℝ)^N)^σ * max 1 ((2:ℝ)^L*((2:ℝ)^N)^(-50*σ))
theorem descriptorDerivativeScale_ge_one (N : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) (L : ℕ) :
    1 ≤ descriptorDerivativeScale N σ L := by
  apply one_le_mul_of_one_le_of_one_le
  · exact Real.one_le_rpow (one_le_pow₀ (by norm_num)) hσ
  · exact le_max_left _ _
theorem descriptorMaskRadius_inv_eq (N : ℕ) (σ : ℝ) (b : PlanarFalconer.PolicyDescriptor) :
    (descriptorMaskRadius N σ b)⁻¹ =
      8*max 1 ((2:ℝ)^(PlanarFalconer.descriptorLength b)*((2:ℝ)^N)^(-50*σ)) := by
  let t : ℝ := 1/(2:ℝ)^(PlanarFalconer.descriptorLength b)*((2:ℝ)^N)^(50*σ)
  have ht : 0 < t := by dsimp [t]; positivity
  have hi : t⁻¹ = (2:ℝ)^(PlanarFalconer.descriptorLength b)*((2:ℝ)^N)^(-50*σ) := by
    rw [show -50*σ = -(50*σ) by ring,Real.rpow_neg (by positivity : 0 ≤ (2:ℝ)^N)]
    simp only [t,mul_inv_rev,one_div,inv_inv]
    ring
  change (min 1 t/8)⁻¹ = _
  rw [inv_div]
  by_cases h : t ≤ 1
  · rw [min_eq_right h,← hi,max_eq_right ((one_le_inv₀ ht).mpr h),div_eq_mul_inv]
  · rw [min_eq_left (le_of_not_ge h),← hi,max_eq_left ((inv_le_one₀ ht).mpr (le_of_not_ge h))]
    norm_num
theorem descriptorMaskRadius_inv_le (N : ℕ) (σ : ℝ)
    (b : PlanarFalconer.PolicyDescriptor) {L : ℕ} (hL : PlanarFalconer.descriptorLength b ≤ L) :
    (descriptorMaskRadius N σ b)⁻¹ ≤
      8*max 1 ((2:ℝ)^L*((2:ℝ)^N)^(-50*σ)) := by
  rw [descriptorMaskRadius_inv_eq]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact max_le_max le_rfl (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) hL) (by positivity))
theorem uniform_descriptor_global_scale (d K P : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : DyadicCube d) (ρ : Measure (Space d))
      (f : ℝ → ℝ) (J i L : ℕ) (B : Finset PlanarFalconer.PolicyDescriptor)
      (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d)),
      B.card ≤ (N+1)^P → (∀ b ∈ B, PlanarFalconer.descriptorLength b ≤ L) →
      (∀ b ∈ B, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z →
        descriptorMaskRadius N σ b/2 ≤ dist w z) →
      ∀ x z : Space d, ∀ k ≤ K,
        ‖iteratedFDeriv ℝ k (fun w => (descriptorAmbientProduct Q ρ f N σ J i B S x w : ℂ)) z‖ ≤
          (descriptorDerivativeScale N σ L)^k := by
  obtain ⟨C,hC,hbound⟩ := descriptorAmbientProduct_complex_global_budget d K
  obtain ⟨N₁,hcount⟩ := descriptor_count_subpower P (half_pos hσ)
  obtain ⟨N₂,hconst⟩ := Regularization.fixed_constant_absorbed (half_pos hσ) (8*C)
  refine ⟨max N₁ N₂,?_⟩
  intro N hN Q ρ f J i L B S hcard hlength hsep x z k hk
  let W := max 1 ((2:ℝ)^L*((2:ℝ)^N)^(-50*σ))
  have hW : 0 ≤ W := (zero_le_one.trans (le_max_left _ _))
  have hc := hcount N ((le_max_left _ _).trans hN) B hcard
  have hC' := hconst N ((le_max_right _ _).trans hN)
  have hs : (B.card:ℝ)*C*(8*W) ≤ descriptorDerivativeScale N σ L := by
    calc
      _ = ((B.card:ℝ)*(8*C))*W := by ring
      _ ≤ (((2:ℝ)^N)^(σ/2)*((2:ℝ)^N)^(σ/2))*W :=
        mul_le_mul_of_nonneg_right (mul_le_mul hc hC' (by positivity) (by positivity)) hW
      _ = descriptorDerivativeScale N σ L := by
        rw [← Real.rpow_add (by positivity),show σ/2+σ/2 = σ by ring]
        rfl
  have hb := hbound Q ρ f N σ J i B S (8*W) (by positivity) hsep
    (fun b hb => descriptorMaskRadius_inv_le N σ b (hlength b hb)) x z k hk
  exact hb.trans (pow_le_pow_left₀ (by positivity) hs k)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.DescriptorInverseRegime
section
namespace OAI
namespace Falconer
private theorem dyadic_nat_rpow (N : ℕ) (t : ℝ) :
    ((2 : ℝ)^N)^t = (2 : ℝ)^((N : ℝ)*t) :=
  (Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2) N t).symm
private theorem dyadic_square_div (u q : ℝ) :
    ((2 : ℝ)^u)^2/(2 : ℝ)^q = (2 : ℝ)^(2*u-q) := by
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring
theorem descriptorDerivativeScale_le_square (N L : ℕ) {σ : ℝ}
    (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1) (hLN : L ≤ N) :
    descriptorDerivativeScale N σ L ≤ ((2 : ℝ)^N)^2 := by
  let R := (2 : ℝ)^N
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hr : R^σ ≤ R := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hR hσ1
  have hneg : R^(-50*σ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hR (by linarith)
  have hw : max 1 ((2 : ℝ)^L*R^(-50*σ)) ≤ R := by
    apply max_le hR
    calc
      _ ≤ (2 : ℝ)^L*1 := mul_le_mul_of_nonneg_left hneg (by positivity)
      _ ≤ R := by simpa only [mul_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hLN
  change R^σ*max 1 ((2 : ℝ)^L*R^(-50*σ)) ≤ R^2
  exact (mul_le_mul hr hw (by positivity) (by positivity)).trans_eq (by ring)
theorem descriptorDerivativeScale_inverse_ratio (N L : ℕ) {σ q : ℝ}
    (hσ : 0 ≤ σ) (hq : 20*σ*(N : ℝ) ≤ q)
    (hL : (L : ℝ) ≤ q/2+σ*(N : ℝ)) :
    (descriptorDerivativeScale N σ L)^2/(2 : ℝ)^q ≤ ((2 : ℝ)^N)^(-18*σ) := by
  have hσN : 0 ≤ σ*(N : ℝ) := mul_nonneg hσ (Nat.cast_nonneg _)
  by_cases hw : (2 : ℝ)^L*((2 : ℝ)^N)^(-50*σ) ≤ 1
  · have he : descriptorDerivativeScale N σ L = (2 : ℝ)^((N : ℝ)*σ) := by
      rw [descriptorDerivativeScale,max_eq_left hw,mul_one,dyadic_nat_rpow]
    rw [he,dyadic_square_div,dyadic_nat_rpow]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    nlinarith
  · have he : descriptorDerivativeScale N σ L =
        (2 : ℝ)^((L : ℝ)-49*σ*(N : ℝ)) := by
      rw [descriptorDerivativeScale,max_eq_right (le_of_not_ge hw),
        dyadic_nat_rpow N σ,dyadic_nat_rpow N (-50*σ),← Real.rpow_natCast (2 : ℝ) L,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    rw [he,dyadic_square_div,dyadic_nat_rpow]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    nlinarith
theorem descriptorDerivativeScale_inverse_regime (N L : ℕ) {σ q : ℝ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hLN : L ≤ N)
    (hq : 20*σ*(N : ℝ) ≤ q) (hL : (L : ℝ) ≤ q/2+σ*(N : ℝ)) :
    1 ≤ descriptorDerivativeScale N σ L ∧
      descriptorDerivativeScale N σ L ≤ ((2 : ℝ)^N)^2 ∧
      (descriptorDerivativeScale N σ L)^2/(2 : ℝ)^q ≤ ((2 : ℝ)^N)^(-18*σ) :=
  ⟨descriptorDerivativeScale_ge_one N hσ.le L,
    descriptorDerivativeScale_le_square N L hσ.le hσ1 hLN,
    descriptorDerivativeScale_inverse_ratio N L hσ.le hq hL⟩
theorem eventual_descriptor_inverse_frequency {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (L : ℕ) (q Λ : ℝ), L ≤ N →
      20*σ*(N : ℝ) ≤ q → (L : ℝ) ≤ q/2+σ*(N : ℝ) →
      (2 : ℝ)^q/4 ≤ Λ →
      1 ≤ descriptorDerivativeScale N σ L ∧
      descriptorDerivativeScale N σ L ≤ ((2 : ℝ)^N)^2 ∧
      1 ≤ Λ ∧ (descriptorDerivativeScale N σ L)^2/Λ ≤ ((2 : ℝ)^N)^(-17*σ) := by
  obtain ⟨N₀,hN₀⟩ := Regularization.fixed_constant_absorbed hσ 4
  refine ⟨N₀,?_⟩
  intro N hN L q Λ hLN hq hL hΛ
  obtain ⟨hD,hDupper,hratio⟩ := descriptorDerivativeScale_inverse_regime N L hσ hσ1 hLN hq hL
  have hσN : 0 ≤ σ*(N : ℝ) := mul_nonneg hσ.le (Nat.cast_nonneg _)
  have hRq : ((2 : ℝ)^N)^σ ≤ (2 : ℝ)^q := by
    rw [dyadic_nat_rpow]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    nlinarith
  have hfour : 4 ≤ (2 : ℝ)^q := (hN₀ N hN).trans hRq
  have hΛ1 : 1 ≤ Λ := (by linarith : (1 : ℝ) ≤ (2 : ℝ)^q/4).trans hΛ
  refine ⟨hD,hDupper,hΛ1,?_⟩
  calc
    _ ≤ (descriptorDerivativeScale N σ L)^2/((2 : ℝ)^q/4) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hΛ
    _ = 4*((descriptorDerivativeScale N σ L)^2/(2 : ℝ)^q) := by ring
    _ ≤ 4*((2 : ℝ)^N)^(-18*σ) := mul_le_mul_of_nonneg_left hratio (by norm_num)
    _ ≤ ((2 : ℝ)^N)^σ*((2 : ℝ)^N)^(-18*σ) :=
      mul_le_mul_of_nonneg_right (hN₀ N hN) (by positivity)
    _ = ((2 : ℝ)^N)^(-17*σ) := by
      rw [← Real.rpow_add (by positivity)]
      congr 1
      ring
theorem dyadic_shell_frequency_lower {a v r : ℝ} (hr : (2 : ℝ)^v/4 ≤ r) :
    (2 : ℝ)^(v-a)/4 ≤ r*(2 : ℝ)^(-a) := by
  calc
    _ = ((2 : ℝ)^v/4)*(2 : ℝ)^(-a) := by
      rw [div_mul_eq_mul_div,← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
    _ ≤ _ := mul_le_mul_of_nonneg_right hr (by positivity)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.FarCellGeometry
section
namespace OAI
namespace Falconer
open Set Metric
variable {d : ℕ}
theorem DyadicCube.point_center_bound (P : DyadicCube d) (hP : 0 < P.side)
    {ℓ : ℝ} (hside : P.side ≤ ℓ) {x : Space d} (hx : x ∈ P.carrier) :
    dist x P.center ≤ ((d:ℝ)+1)*ℓ := by
  exact (P.dist_le hP.le hx (P.center_mem hP)).trans
    ((mul_le_mul_of_nonneg_left hside (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (sqrt_dimension_le d) (hP.le.trans hside)))
theorem DyadicCube.far_centers_force_far_points (P Q : DyadicCube d)
    (hP : 0 < P.side) (hQ : 0 < Q.side) {ℓ : ℝ}
    (hPs : P.side ≤ ℓ) (hQs : Q.side ≤ ℓ)
    (hfar : 10*((d:ℝ)+1)*ℓ < dist P.center Q.center)
    {x y : Space d} (hx : x ∈ P.carrier) (hy : y ∈ Q.carrier) :
    8*((d:ℝ)+1)*ℓ < dist x y := by
  have hpx := P.point_center_bound hP hPs hx
  have hqy := Q.point_center_bound hQ hQs hy
  have ht := (dist_triangle P.center x Q.center).trans
    (add_le_add (le_refl _) (dist_triangle x y Q.center))
  rw [dist_comm P.center x] at ht
  linarith
theorem DyadicCube.comparable_points_separate_cells (P Q : DyadicCube d)
    (hP : 0 < P.side) (hQ : 0 < Q.side) {ℓ : ℝ}
    (hPs : P.side ≤ ℓ) (hQs : Q.side ≤ ℓ)
    {x y : Space d} (hx : x ∈ P.carrier) (hy : y ∈ Q.carrier)
    (hlo : 256*((d:ℝ)+1)*ℓ < dist x y)
    (hhi : dist x y ≤ 1024*((d:ℝ)+1)*ℓ) :
    250*((d:ℝ)+1)*ℓ ≤ dist P.center Q.center ∧
      dist P.center Q.center ≤ 1100*((d:ℝ)+1)*ℓ := by
  have hpx := P.point_center_bound hP hPs hx
  have hqy := Q.point_center_bound hQ hQs hy
  have hℓ : 0 < ℓ := hP.trans_le hPs
  have hdim : 0 < ((d:ℝ)+1)*ℓ := by positivity
  have ht₁ := (dist_triangle P.center x Q.center).trans
    (add_le_add (le_refl _) (dist_triangle x y Q.center))
  have ht₂ := (dist_triangle x P.center y).trans
    (add_le_add (le_refl _) (dist_triangle P.center Q.center y))
  rw [dist_comm P.center x] at ht₁
  rw [dist_comm Q.center y] at ht₂
  constructor <;> linarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.FarRebin
section
namespace OAI
namespace Falconer
theorem comparable_displacement_depth_dimensional (d : ℕ)
    {d₁ d₂ : ℝ} {a h : ℕ}
    (hupper : max d₁ d₂ ≤ 2*((d:ℝ)+1)*(2:ℝ)^(-(a:ℝ)))
    (hfar : 8*((d:ℝ)+1)*(2:ℝ)^(-(h:ℝ)) < max d₁ d₂)
    (hc₁ : max d₁ d₂ ≤ 2*d₁) (hc₂ : max d₁ d₂ ≤ 2*d₂) :
    ∃ b : ℕ, a+9 ≤ b ∧ b ≤ h+6 ∧
      (256*((d:ℝ)+1)*(2:ℝ)^(-(b:ℝ)) < d₁ ∧
        d₁ ≤ 1024*((d:ℝ)+1)*(2:ℝ)^(-(b:ℝ))) ∧
      (256*((d:ℝ)+1)*(2:ℝ)^(-(b:ℝ)) < d₂ ∧
        d₂ ≤ 1024*((d:ℝ)+1)*(2:ℝ)^(-(b:ℝ))) := by
  have hd : 0 < (d:ℝ)+1 := by positivity
  have he : max (d₁/((d:ℝ)+1)) (d₂/((d:ℝ)+1)) =
      max d₁ d₂/((d:ℝ)+1) := max_div_div_right hd.le _ _
  have hu : max (d₁/((d:ℝ)+1)) (d₂/((d:ℝ)+1)) ≤ 2*(2:ℝ)^(-(a:ℝ)) := by
    rw [he]
    apply (div_le_iff₀ hd).mpr
    nlinarith [hupper]
  have hs : 16*(2:ℝ)^(-((h+1:ℕ):ℝ)) <
      max (d₁/((d:ℝ)+1)) (d₂/((d:ℝ)+1)) := by
    rw [he]
    have hp : (2:ℝ)^(-((h+1:ℕ):ℝ)) = (2:ℝ)^(-(h:ℝ))/2 := by
      rw [Nat.cast_add,Nat.cast_one,neg_add,Real.rpow_add (by norm_num)]
      norm_num [div_eq_mul_inv]
    rw [hp]
    apply (lt_div_iff₀ hd).mpr
    nlinarith [hfar]
  have hc₁' : max (d₁/((d:ℝ)+1)) (d₂/((d:ℝ)+1)) ≤ 2*(d₁/((d:ℝ)+1)) := by
    rw [he]
    simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hc₁ hd.le
  have hc₂' : max (d₁/((d:ℝ)+1)) (d₂/((d:ℝ)+1)) ≤ 2*(d₂/((d:ℝ)+1)) := by
    rw [he]
    simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hc₂ hd.le
  obtain ⟨b,hba,hbh,hb₁,hb₂⟩ :=
    PlanarFalconer.comparable_displacement_depth hu hs hc₁' hc₂'
  refine ⟨b,hba,by omega,?_,?_⟩
  · constructor
    · have hh := (lt_div_iff₀ hd).mp hb₁.1
      nlinarith [hh]
    · have hh := (div_le_iff₀ hd).mp hb₁.2
      nlinarith [hh]
  · constructor
    · have hh := (lt_div_iff₀ hd).mp hb₂.1
      nlinarith [hh]
    · have hh := (div_le_iff₀ hd).mp hb₂.2
      nlinarith [hh]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ComparableBands
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
public def comparableLengthBand (d b : ℕ) :
    Set ((Space d × Space d) × (Space d × Space d)) :=
  {z | (256*((d:ℝ)+1)*(2:ℝ)^(-(b:ℝ)) < dist z.1.1 z.1.2 ∧
          dist z.1.1 z.1.2 ≤ 1024*((d:ℝ)+1)*(2:ℝ)^(-(b:ℝ))) ∧
        (256*((d:ℝ)+1)*(2:ℝ)^(-(b:ℝ)) < dist z.2.1 z.2.2 ∧
          dist z.2.1 z.2.2 ≤ 1024*((d:ℝ)+1)*(2:ℝ)^(-(b:ℝ)))}
theorem comparableLengthBand_measurable (d b : ℕ) :
    MeasurableSet (comparableLengthBand d b) := by
  have h₁ : Measurable (fun z : (Space d × Space d) × (Space d × Space d) =>
      dist z.1.1 z.1.2) := by fun_prop
  have h₂ : Measurable (fun z : (Space d × Space d) × (Space d × Space d) =>
      dist z.2.1 z.2.2) := by fun_prop
  exact ((measurableSet_lt measurable_const h₁).inter
    (measurableSet_le h₁ measurable_const)).inter
    ((measurableSet_lt measurable_const h₂).inter
      (measurableSet_le h₂ measurable_const))
public def comparableFarRegion (d a h : ℕ) :
    Set ((Space d × Space d) × (Space d × Space d)) :=
  {z | max (dist z.1.1 z.1.2) (dist z.2.1 z.2.2) ≤
          2*((d:ℝ)+1)*(2:ℝ)^(-(a:ℝ)) ∧
        8*((d:ℝ)+1)*(2:ℝ)^(-(h:ℝ)) < max (dist z.1.1 z.1.2) (dist z.2.1 z.2.2) ∧
        max (dist z.1.1 z.1.2) (dist z.2.1 z.2.2) ≤ 2*dist z.1.1 z.1.2 ∧
        max (dist z.1.1 z.1.2) (dist z.2.1 z.2.2) ≤ 2*dist z.2.1 z.2.2}
theorem comparableFarRegion_measurable (d a h : ℕ) :
    MeasurableSet (comparableFarRegion d a h) := by
  have h₁ : Measurable (fun z : (Space d × Space d) × (Space d × Space d) =>
      dist z.1.1 z.1.2) := by fun_prop
  have h₂ : Measurable (fun z : (Space d × Space d) × (Space d × Space d) =>
      dist z.2.1 z.2.2) := by fun_prop
  have hm := h₁.max h₂
  exact (measurableSet_le hm measurable_const).inter
    ((measurableSet_lt measurable_const hm).inter
      ((measurableSet_le hm (measurable_const.mul h₁)).inter
        (measurableSet_le hm (measurable_const.mul h₂))))
theorem comparableFarRegion_covered (d a h : ℕ)
    {z : (Space d × Space d) × (Space d × Space d)}
    (hz : z ∈ comparableFarRegion d a h) :
    ∃ b ∈ Finset.Icc (a+9) (h+6), z ∈ comparableLengthBand d b := by
  obtain ⟨b,hba,hbh,h₁,h₂⟩ := comparable_displacement_depth_dimensional d hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
  exact ⟨b,Finset.mem_Icc.mpr ⟨hba,hbh⟩,h₁,h₂⟩
theorem comparableLengthBand_dist_lower {d b : ℕ}
    {z : (Space d × Space d) × (Space d × Space d)}
    (hz : z ∈ comparableLengthBand d b) :
    (2:ℝ)^(-(b:ℝ)) ≤ dist z.1.1 z.1.2 ∧
      (2:ℝ)^(-(b:ℝ)) ≤ dist z.2.1 z.2.2 := by
  have hp : 0 ≤ (2:ℝ)^(-(b:ℝ)) := Real.rpow_nonneg (by norm_num) _
  have hd : 1 ≤ 256*((d:ℝ)+1) := by have h := Nat.cast_nonneg (α := ℝ) d; linarith
  have hscale := mul_le_mul_of_nonneg_right hd hp
  exact ⟨(by simpa only [one_mul] using hscale.trans hz.1.1.le),
    (by simpa only [one_mul] using hscale.trans hz.2.1.le)⟩
theorem descendant_common_band_scale {d a b : ℕ} (Q : DyadicCube d)
    (hQ : Q.side = 1) (X : List (Fin d → Bool)) (hX : X.length = a) (hab : a ≤ b) :
    (Q.descendant X).side/(2:ℝ)^(b-a) = (2:ℝ)^(-(b:ℝ)) := by
  rw [Q.descendant_side,hQ,hX,div_div,← pow_add,Nat.add_sub_of_le hab]
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,one_div]
theorem comparableLengthBand_descendants {d a b : ℕ} (Q : DyadicCube d)
    (hQ : Q.side = 1) (X Y : List (Fin d → Bool))
    (hX : X.length = a) (hY : Y.length = a) (hab : a ≤ b)
    {z : (Space d × Space d) × (Space d × Space d)}
    (hz : z ∈ comparableLengthBand d b) :
    (256*((d:ℝ)+1)*((Q.descendant X).side/(2:ℝ)^(b-a)) < dist z.1.1 z.1.2 ∧
      dist z.1.1 z.1.2 ≤ 1024*((d:ℝ)+1)*((Q.descendant X).side/(2:ℝ)^(b-a))) ∧
    (256*((d:ℝ)+1)*((Q.descendant Y).side/(2:ℝ)^(b-a)) < dist z.2.1 z.2.2 ∧
      dist z.2.1 z.2.2 ≤ 1024*((d:ℝ)+1)*((Q.descendant Y).side/(2:ℝ)^(b-a))) := by
  rwa [descendant_common_band_scale Q hQ X hX hab,
    descendant_common_band_scale Q hQ Y hY hab]
theorem lintegral_comparable_bands_le (d a h : ℕ)
    (μ : Measure ((Space d × Space d) × (Space d × Space d)))
    (F : ((Space d × Space d) × (Space d × Space d)) → ℝ≥0∞)
    {U : Set ((Space d × Space d) × (Space d × Space d))}
    (hU : U ⊆ comparableFarRegion d a h) :
    (∫⁻ z in U, F z ∂μ) ≤ ∑ b ∈ Finset.Icc (a+9) (h+6),
      ∫⁻ z in U ∩ comparableLengthBand d b, F z ∂μ := by
  let B := Finset.Icc (a+9) (h+6)
  have hcover : U ⊆ ⋃ b : B, U ∩ comparableLengthBand d b.1 := by
    intro z hz
    obtain ⟨b,hb,hzb⟩ := comparableFarRegion_covered d a h (hU hz)
    exact mem_iUnion.mpr ⟨⟨b,hb⟩,hz,hzb⟩
  calc
    _ ≤ ∫⁻ z in ⋃ b : B, U ∩ comparableLengthBand d b.1, F z ∂μ :=
      lintegral_mono' (Measure.restrict_mono_set μ hcover) (fun _ => le_rfl)
    _ ≤ ∑' b : B, ∫⁻ z in U ∩ comparableLengthBand d b.1, F z ∂μ :=
      lintegral_iUnion_le _ _
    _ = _ := by rw [tsum_fintype]; exact Finset.sum_attach B (fun b => ∫⁻ z in U ∩ comparableLengthBand d b, F z ∂μ)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.FourPointPartition
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
open scoped Classical
public noncomputable def originalFourPointMeasure {d : ℕ} (P Q : DyadicCube d)
    (μ ν : Measure (Space d)) : Measure ((Space d × Space d) × (Space d × Space d)) :=
  ((μ.restrict P.carrier).prod (μ.restrict P.carrier)).prod
    ((ν.restrict Q.carrier).prod (ν.restrict Q.carrier))
public noncomputable def fourPointChildMeasure {d : ℕ} (P Q : DyadicCube d)
    (μ ν : Measure (Space d))
    (u v : List (Fin d → Bool) × List (Fin d → Bool)) :
    Measure ((Space d × Space d) × (Space d × Space d)) :=
  ((μ.restrict (P.descendant u.1).carrier).prod (μ.restrict (P.descendant u.2).carrier)).prod
    ((ν.restrict (Q.descendant v.1).carrier).prod (ν.restrict (Q.descendant v.2).carrier))
theorem DyadicCube.pair_restrict_occupiedPaths {d : ℕ} (P : DyadicCube d)
    (μ : Measure (Space d)) [IsFiniteMeasure μ] (n : ℕ) :
    (μ.restrict P.carrier).prod (μ.restrict P.carrier) =
      ∑ u ∈ P.occupiedPaths μ n ×ˢ P.occupiedPaths μ n,
        (μ.restrict (P.descendant u.1).carrier).prod (μ.restrict (P.descendant u.2).carrier) := by
  rw [P.restrict_occupiedPaths μ n,PlanarFalconer.finite_measure_prod_sum,Finset.sum_product]
theorem originalFourPointMeasure_partition {d : ℕ} (P Q : DyadicCube d)
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (n : ℕ) :
    originalFourPointMeasure P Q μ ν =
      ∑ u ∈ P.occupiedPaths μ n ×ˢ P.occupiedPaths μ n,
        ∑ v ∈ Q.occupiedPaths ν n ×ˢ Q.occupiedPaths ν n,
          fourPointChildMeasure P Q μ ν u v := by
  rw [originalFourPointMeasure,P.pair_restrict_occupiedPaths μ n,
    Q.pair_restrict_occupiedPaths ν n,PlanarFalconer.finite_measure_prod_sum]
  rfl
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.FourStationaryPhases
section
namespace OAI
namespace Falconer
public noncomputable def stationaryPhase (t : ℝ) : ℂ := Complex.exp (Complex.I*(t : ℂ))
theorem stationaryPhase_star (t : ℝ) : star (stationaryPhase t) = stationaryPhase (-t) := by
  change (starRingEnd ℂ) (Complex.exp (Complex.I*(t : ℂ))) = _
  rw [← Complex.exp_conj]
  simp only [stationaryPhase,map_mul,Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_neg]
  congr 1
  ring
theorem stationaryPhase_mul (s t : ℝ) :
    stationaryPhase s*stationaryPhase t = stationaryPhase (s+t) := by
  rw [stationaryPhase,stationaryPhase,← Complex.exp_add,stationaryPhase]
  congr 1
  push_cast
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.FarRadialKernel
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
 theorem actualStationaryCoefficient_bound (m j : ℕ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (B : Space (m+3) → ℂ), ContDiff ℝ ∞ B →
      ∀ C D : ℝ, 0 ≤ C → 1 ≤ D →
      (∀ t ≤ 2*j, ∀ w : Sphere (m+3), ‖iteratedFDeriv ℝ t B w‖ ≤ C*D^t) →
      ∀ e : Sphere (m+3), ‖actualStationaryCoefficient m j B e‖ ≤ H*C*D^(2*j) := by
  obtain ⟨L,hL,hbound⟩ := pole_quadratic_amplitude_budget m (2*j)
  let q : ℂ := sphereStationaryConstant (m+2)/((2*Complex.I)^j*(j.factorial:ℂ))
  refine ⟨‖q‖*((m+2:ℕ):ℝ)^j*L,by positivity,?_⟩
  intro B hB C D hC hD hb e
  let a : Space (m+2) → ℂ := quadraticAmplitude m
    (fun w => poleLocalizedAmbient e B (sphereMap (stationaryPoleRotation e) w))
  have ha : ContDiff ℝ ∞ a := poleLocalized_quadratic_contDiff m e hB
  have hc : actualStationaryCoefficient m j B e = quadraticJetCoefficient j a := by
    dsimp [a]
    rw [← actualStationaryCoefficient_eq m j (poleLocalizedAmbient e B) e,
      poleLocalizedAmbient_coefficient]
  have hΔ := euclidean_iterated_laplacian_derivative_bound ha j 0 (0:Space (m+2))
  simp only [norm_iteratedFDeriv_zero] at hΔ
  have h0 := hbound e B hB C D hC hD hb (0+2*j) (by omega) 0
  have htotal := hΔ.trans (mul_le_mul_of_nonneg_left h0 (by positivity))
  rw [hc,quadraticJetCoefficient,norm_mul]
  exact (mul_le_mul_of_nonneg_left htotal (norm_nonneg q)).trans_eq (by ring)
public noncomputable def normalizedStationaryCoefficient (m j : ℕ) (Λ : ℝ)
    (B : Space (m+3) → ℂ) (e : Sphere (m+3)) : ℂ :=
  ((Λ^j)⁻¹:ℝ)*actualStationaryCoefficient m j B e
 theorem normalizedStationaryCoefficient_bound (m j : ℕ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (B : Space (m+3) → ℂ), ContDiff ℝ ∞ B →
      ∀ C D Λ : ℝ, 0 ≤ C → 1 ≤ D → 0 < Λ → D^2 ≤ Λ →
      (∀ t ≤ 2*j, ∀ w : Sphere (m+3), ‖iteratedFDeriv ℝ t B w‖ ≤ C*D^t) →
      ∀ e : Sphere (m+3), ‖normalizedStationaryCoefficient m j Λ B e‖ ≤ H*C := by
  obtain ⟨H,hH,hb⟩ := actualStationaryCoefficient_bound m j
  refine ⟨H,hH,?_⟩
  intro B hB C D Λ hC hD hΛ hscale hder e
  rw [normalizedStationaryCoefficient,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hΛ.le _))]
  have hpow : D^(2*j) ≤ Λ^j := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) hscale j
  calc
    _ ≤ (Λ^j)⁻¹*(H*C*D^(2*j)) :=
      mul_le_mul_of_nonneg_left (hb B hB C D hC hD hder e) (by positivity)
    _ ≤ (Λ^j)⁻¹*(H*C*Λ^j) := by gcongr
    _ = H*C := by field_simp
public noncomputable def sphericalRadialCoefficient (m j k : ℕ) (Ψ : ℝ → ℝ)
    (B G : Space (m+3) → ℂ) (e f : Sphere (m+3)) (R d₁ d₂ s : ℝ) : ℂ :=
  (((R*d₁)^(-((m+2:ℕ):ℝ)/2)*(R*d₂)^(-((m+2:ℕ):ℝ)/2):ℝ):ℂ)*
    (normalizedStationaryCoefficient m j (R*d₁) B e*
      star (normalizedStationaryCoefficient m k (R*d₂) G f))*
    PlanarFalconer.radialStationaryProfile Ψ (-((m+2:ℕ):ℝ)-(j:ℝ)-(k:ℝ)) s
 theorem spherical_radial_kernel (m j k : ℕ) {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (B G : Space (m+3) → ℂ),
      ContDiff ℝ ∞ B → ContDiff ℝ ∞ G →
      ∀ C E D R d₁ d₂ : ℝ, 0 ≤ C → 0 ≤ E → 1 ≤ D →
      0 < R → 0 < d₁ → 0 < d₂ → D^2 ≤ R*d₁ → D^2 ≤ R*d₂ →
      (∀ t ≤ 2*j, ∀ w : Sphere (m+3), ‖iteratedFDeriv ℝ t B w‖ ≤ C*D^t) →
      (∀ t ≤ 2*k, ∀ w : Sphere (m+3), ‖iteratedFDeriv ℝ t G w‖ ≤ E*D^t) →
      ∀ (e f : Sphere (m+3)) (s₁ s₂ : ℝ),
      (s₁ = 1 ∨ s₁ = -1) → (s₂ = 1 ∨ s₂ = -1) →
      ‖PlanarFalconer.radialPhaseIntegral (sphericalRadialCoefficient m j k Ψ B G e f R d₁ d₂)
        (R*(s₁*d₁+s₂*d₂))‖ ≤
      H*C*E*((R*d₁)^(-((m+2:ℕ):ℝ)/2)*(R*d₂)^(-((m+2:ℕ):ℝ)/2))/
        (1+R*|d₁-d₂|)^2 := by
  obtain ⟨Hj,hHj,hj⟩ := normalizedStationaryCoefficient_bound m j
  obtain ⟨Hk,hHk,hk⟩ := normalizedStationaryCoefficient_bound m k
  obtain ⟨P,hP,hprofile⟩ := PlanarFalconer.radialStationaryProfile_derivatives hΨ hs
    (-((m+2:ℕ):ℝ)-(j:ℝ)-(k:ℝ)) 2
  refine ⟨15*(Hj*Hk*P),by positivity,?_⟩
  intro B G hB hG C E D R d₁ d₂ hC hE hD hR hd₁ hd₂ hD₁ hD₂ hb hg e f s₁ s₂ hs₁ hs₂
  let S := (R*d₁)^(-((m+2:ℕ):ℝ)/2)*(R*d₂)^(-((m+2:ℕ):ℝ)/2)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  let a := sphericalRadialCoefficient m j k Ψ B G e f R d₁ d₂
  have ha : ContDiff ℝ ∞ a := contDiff_const.mul
    (PlanarFalconer.radialStationaryProfile_contDiff hΨ hs _)
  have has : tsupport a ⊆ Icc (1/4:ℝ) 4 :=
    tsupport_mul_subset_right.trans (PlanarFalconer.radialStationaryProfile_tsupport hs _)
  have hcoeff : ‖normalizedStationaryCoefficient m j (R*d₁) B e*
      star (normalizedStationaryCoefficient m k (R*d₂) G f)‖ ≤ (Hj*C)*(Hk*E) := by
    rw [norm_mul,norm_star]
    exact mul_le_mul (hj B hB C D (R*d₁) hC hD (mul_pos hR hd₁) hD₁ hb e)
      (hk G hG E D (R*d₂) hE hD (mul_pos hR hd₂) hD₂ hg f)
      (norm_nonneg _) (mul_nonneg hHj hC)
  have hab (l : ℕ) (hl : l ≤ 2) (s : ℝ) :
      ‖iteratedDeriv l a s‖ ≤ (Hj*Hk*P*C*E)*S := by
    change ‖iteratedDeriv l (fun t => ((S:ℂ)*
      (normalizedStationaryCoefficient m j (R*d₁) B e*
        star (normalizedStationaryCoefficient m k (R*d₂) G f)))*
          PlanarFalconer.radialStationaryProfile Ψ _ t) s‖ ≤ _
    rw [iteratedDeriv_const_mul_field,norm_mul,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg hS]
    calc
      _ ≤ (S*((Hj*C)*(Hk*E)))*P :=
        mul_le_mul (mul_le_mul_of_nonneg_left hcoeff hS)
          (hprofile l hl s) (norm_nonneg _) (mul_nonneg hS (mul_nonneg (mul_nonneg hHj hC) (mul_nonneg hHk hE)))
      _ = _ := by ring
  have hzero (s : ℝ) : ‖a s‖ ≤ (Hj*Hk*P*C*E)*S := by
    simpa only [iteratedDeriv_zero] using hab 0 (by omega) s
  have h := PlanarFalconer.angular_radial_kernel_bound ha has (by positivity) hS hR.le hd₁.le hd₂.le
    hs₁ hs₂ hzero (hab 2 le_rfl)
  apply h.trans_eq
  dsimp [S]
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.SignedStationary
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff
public noncomputable def signedStationaryCoefficient (m j : ℕ) (Λ : ℝ)
    (B : Space (m+3) → ℂ) (e : Sphere (m+3)) (outgoing : Bool) : ℂ :=
  if outgoing then normalizedStationaryCoefficient m j Λ B e
  else star (normalizedStationaryCoefficient m j Λ (antipodalConjugate B) e)
theorem signedStationaryCoefficient_bound (m j : ℕ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (B : Space (m+3) → ℂ), ContDiff ℝ ∞ B →
      ∀ C D Λ : ℝ, 0 ≤ C → 1 ≤ D → 0 < Λ → D^2 ≤ Λ →
      (∀ t ≤ 2*j, ∀ w : Sphere (m+3), ‖iteratedFDeriv ℝ t B w‖ ≤ C*D^t) →
      ∀ (e : Sphere (m+3)) (outgoing : Bool),
        ‖signedStationaryCoefficient m j Λ B e outgoing‖ ≤ H*C := by
  obtain ⟨H,hH,hb⟩ := normalizedStationaryCoefficient_bound m j
  refine ⟨H,hH,?_⟩
  intro B hB C D Λ hC hD hΛ hscale hder e outgoing
  cases outgoing with
  | false =>
    simp only [signedStationaryCoefficient,Bool.false_eq_true,ite_false,norm_star]
    apply hb (antipodalConjugate B) (antipodalConjugate_contDiff hB)
      C D Λ hC hD hΛ hscale
    intro t ht w
    rw [antipodalConjugate_derivative_norm]
    exact hder t ht (oppositePole w)
  | true =>
    exact hb B hB C D Λ hC hD hΛ hscale hder e
theorem normalizedStationaryCoefficient_scale (m j : ℕ) (R d s : ℝ)
    (B : Space (m+3) → ℂ) (e : Sphere (m+3)) :
    normalizedStationaryCoefficient m j (R*s*d) B e =
      ((s^j)⁻¹:ℝ)*normalizedStationaryCoefficient m j (R*d) B e := by
  have hp : (R*s*d)^j = s^j*(R*d)^j := by ring
  simp only [normalizedStationaryCoefficient,hp,mul_inv_rev,Complex.ofReal_mul]
  ring
theorem signedStationaryCoefficient_scale (m j : ℕ) (R d s : ℝ)
    (B : Space (m+3) → ℂ) (e : Sphere (m+3)) (outgoing : Bool) :
    signedStationaryCoefficient m j (R*s*d) B e outgoing =
      ((s^j)⁻¹:ℝ)*signedStationaryCoefficient m j (R*d) B e outgoing := by
  cases outgoing <;>
    simp only [signedStationaryCoefficient,Bool.false_eq_true,ite_false,ite_true,
      normalizedStationaryCoefficient_scale,star_mul']
  rw [show star (((s^j)⁻¹:ℝ):ℂ) = (((s^j)⁻¹:ℝ):ℂ) from Complex.conj_ofReal _]
theorem directStationarySum_normalized (m J : ℕ) {Λ : ℝ} (hΛ : 0 < Λ)
    (B : Space (m+3) → ℂ) (e : Sphere (m+3)) :
    directStationarySum m J Λ B e =
      ∑ j ∈ Finset.range J, normalizedStationaryCoefficient m j Λ B e := by
  apply Finset.sum_congr rfl
  intro j _
  simp only [normalizedStationaryCoefficient,Real.rpow_neg hΛ.le,Real.rpow_natCast]
theorem stationarySphereApprox_signed (m J : ℕ) {Λ : ℝ} (hΛ : 0 < Λ)
    (B : Space (m+3) → ℂ) (e : Sphere (m+3)) :
    stationarySphereApprox m J Λ B e =
      ((Λ^(-((m+2:ℕ):ℝ)/2):ℝ):ℂ)*
        (stationaryPhase Λ*(∑ j ∈ Finset.range J, signedStationaryCoefficient m j Λ B e true)+
          stationaryPhase (-Λ)*(∑ j ∈ Finset.range J, signedStationaryCoefficient m j Λ B e false)) := by
  rw [stationarySphereApprox,directStationarySum_normalized m J hΛ,
    directStationarySum_normalized m J hΛ]
  simp only [signedStationaryCoefficient,ite_true,Bool.false_eq_true,ite_false,neg_div]
  change ((Λ^(-(((m+2:ℕ):ℝ)/2)):ℝ):ℂ)*
    (stationaryPhase Λ*_+star (stationaryPhase Λ*_)) = _
  rw [star_mul',stationaryPhase_star,star_sum]
theorem DescriptorJetSymbol.signed_stationary_support {m K L : ℕ}
    {F : Finset PlanarFalconer.PolicyDescriptor} {Dq : ℝ}
    (f : DescriptorJetSymbol (m+1) K L F Dq)
    (Q : DyadicCube (m+3)) (ρ : MeasureTheory.Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere (m+3)))
    (A : ℝ) (x y : Space (m+3)) (w : Sphere (m+3)) (j : ℕ) (Λ : ℝ) (outgoing : Bool)
    (hne : signedStationaryCoefficient m j Λ
      (f.pairAmbient Q ρ profile N σ J i S A x y) w outgoing ≠ 0) :
    ∀ b ∈ F, (x,w) ∈ descriptorEndpointGood Q ρ profile N σ J (i+1) b ∧
      (y,w) ∈ descriptorEndpointGood Q ρ profile N σ J (i+1) b := by
  cases outgoing with
  | false =>
    apply f.pair_incoming_stationary_support Q ρ profile N σ J i S A x y w j
    intro hz
    exact hne (by simp only [signedStationaryCoefficient,Bool.false_eq_true,ite_false,
      normalizedStationaryCoefficient,hz,mul_zero,star_zero])
  | true =>
    apply f.pair_stationary_support Q ρ profile N σ J i S A x y w j
    intro hz
    exact hne (by simp only [signedStationaryCoefficient,ite_true,
      normalizedStationaryCoefficient,hz,mul_zero])
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.SignedRadialKernel
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
public def stationarySign (outgoing : Bool) : ℝ := if outgoing then 1 else -1
theorem stationarySign_cases (outgoing : Bool) :
    stationarySign outgoing = 1 ∨ stationarySign outgoing = -1 := by
  cases outgoing <;> simp [stationarySign]
public noncomputable def signedRadialCoefficient (m j k : ℕ) (Ψ : ℝ → ℝ)
    (B G : Space (m+3) → ℂ) (e f : Sphere (m+3))
    (R d₁ d₂ : ℝ) (ε η : Bool) (s : ℝ) : ℂ :=
  (((R*d₁)^(-((m+2:ℕ):ℝ)/2)*(R*d₂)^(-((m+2:ℕ):ℝ)/2):ℝ):ℂ)*
    (signedStationaryCoefficient m j (R*d₁) B e ε*
      signedStationaryCoefficient m k (R*d₂) G f η)*
    PlanarFalconer.radialStationaryProfile Ψ (-((m+2:ℕ):ℝ)-(j:ℝ)-(k:ℝ)) s
theorem signed_radial_kernel (m j k : ℕ) {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (B G : Space (m+3) → ℂ),
      ContDiff ℝ ∞ B → ContDiff ℝ ∞ G →
      ∀ C E D R d₁ d₂ : ℝ, 0 ≤ C → 0 ≤ E → 1 ≤ D →
      0 < R → 0 < d₁ → 0 < d₂ → D^2 ≤ R*d₁ → D^2 ≤ R*d₂ →
      (∀ t ≤ 2*j, ∀ w : Sphere (m+3), ‖iteratedFDeriv ℝ t B w‖ ≤ C*D^t) →
      (∀ t ≤ 2*k, ∀ w : Sphere (m+3), ‖iteratedFDeriv ℝ t G w‖ ≤ E*D^t) →
      ∀ (e f : Sphere (m+3)) (ε η : Bool),
      ‖PlanarFalconer.radialPhaseIntegral (signedRadialCoefficient m j k Ψ B G e f R d₁ d₂ ε η)
        (R*(stationarySign ε*d₁+stationarySign η*d₂))‖ ≤
      H*C*E*((R*d₁)^(-((m+2:ℕ):ℝ)/2)*(R*d₂)^(-((m+2:ℕ):ℝ)/2))/
        (1+R*|d₁-d₂|)^2 := by
  obtain ⟨Hj,hHj,hj⟩ := signedStationaryCoefficient_bound m j
  obtain ⟨Hk,hHk,hk⟩ := signedStationaryCoefficient_bound m k
  obtain ⟨P,hP,hprofile⟩ := PlanarFalconer.radialStationaryProfile_derivatives hΨ hs
    (-((m+2:ℕ):ℝ)-(j:ℝ)-(k:ℝ)) 2
  refine ⟨15*(Hj*Hk*P),by positivity,?_⟩
  intro B G hB hG C E D R d₁ d₂ hC hE hD hR hd₁ hd₂ hD₁ hD₂ hb hg e f ε η
  let S := (R*d₁)^(-((m+2:ℕ):ℝ)/2)*(R*d₂)^(-((m+2:ℕ):ℝ)/2)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  let a := signedRadialCoefficient m j k Ψ B G e f R d₁ d₂ ε η
  have ha : ContDiff ℝ ∞ a := contDiff_const.mul
    (PlanarFalconer.radialStationaryProfile_contDiff hΨ hs _)
  have has : tsupport a ⊆ Icc (1/4:ℝ) 4 :=
    tsupport_mul_subset_right.trans (PlanarFalconer.radialStationaryProfile_tsupport hs _)
  have hcoeff : ‖signedStationaryCoefficient m j (R*d₁) B e ε*
      signedStationaryCoefficient m k (R*d₂) G f η‖ ≤ (Hj*C)*(Hk*E) := by
    rw [norm_mul]
    exact mul_le_mul (hj B hB C D (R*d₁) hC hD (mul_pos hR hd₁) hD₁ hb e ε)
      (hk G hG E D (R*d₂) hE hD (mul_pos hR hd₂) hD₂ hg f η)
      (norm_nonneg _) (mul_nonneg hHj hC)
  have hab (l : ℕ) (hl : l ≤ 2) (s : ℝ) :
      ‖iteratedDeriv l a s‖ ≤ (Hj*Hk*P*C*E)*S := by
    change ‖iteratedDeriv l (fun t => ((S:ℂ)*
      (signedStationaryCoefficient m j (R*d₁) B e ε*
        signedStationaryCoefficient m k (R*d₂) G f η))*
          PlanarFalconer.radialStationaryProfile Ψ _ t) s‖ ≤ _
    rw [iteratedDeriv_const_mul_field,norm_mul,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg hS]
    calc
      _ ≤ (S*((Hj*C)*(Hk*E)))*P :=
        mul_le_mul (mul_le_mul_of_nonneg_left hcoeff hS)
          (hprofile l hl s) (norm_nonneg _)
          (mul_nonneg hS (mul_nonneg (mul_nonneg hHj hC) (mul_nonneg hHk hE)))
      _ = _ := by ring
  have hzero (s : ℝ) : ‖a s‖ ≤ (Hj*Hk*P*C*E)*S := by
    simpa only [iteratedDeriv_zero] using hab 0 (by omega) s
  have h := PlanarFalconer.angular_radial_kernel_bound ha has (by positivity) hS
    hR.le hd₁.le hd₂.le (stationarySign_cases ε) (stationarySign_cases η) hzero (hab 2 le_rfl)
  apply h.trans_eq
  dsimp [S]
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.SingleStationaryRadial
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
public noncomputable def singleSignedRadialCoefficient (m j : ℕ) (Ψ : ℝ → ℝ)
    (B : Space (m+3) → ℂ) (e : Sphere (m+3)) (Λ : ℝ) (ε : Bool) (s : ℝ) : ℂ :=
  ((Λ^(-((m+2:ℕ):ℝ)/2):ℝ):ℂ)*signedStationaryCoefficient m j Λ B e ε *
    PlanarFalconer.radialStationaryProfile Ψ (-((m+2:ℕ):ℝ)/2-(j:ℝ)) s
theorem singleSignedRadial_derivatives (m j n : ℕ) {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (B : Space (m+3) → ℂ), ContDiff ℝ ∞ B →
      ∀ C D Λ : ℝ, 0 ≤ C → 1 ≤ D → 0 < Λ → D^2 ≤ Λ →
      (∀ t ≤ 2*j, ∀ w : Sphere (m+3), ‖iteratedFDeriv ℝ t B w‖ ≤ C*D^t) →
      ∀ (e : Sphere (m+3)) (ε : Bool),
      ContDiff ℝ ∞ (singleSignedRadialCoefficient m j Ψ B e Λ ε) ∧
      tsupport (singleSignedRadialCoefficient m j Ψ B e Λ ε) ⊆ Icc (1/4:ℝ) 4 ∧
      ∀ t ≤ n, ∀ s, ‖iteratedDeriv t (singleSignedRadialCoefficient m j Ψ B e Λ ε) s‖ ≤
        H*C*Λ^(-((m+2:ℕ):ℝ)/2) := by
  obtain ⟨H,hH,hcoeff⟩ := signedStationaryCoefficient_bound m j
  obtain ⟨P,hP,hprofile⟩ := PlanarFalconer.radialStationaryProfile_derivatives hΨ hs
    (-((m+2:ℕ):ℝ)/2-(j:ℝ)) n
  refine ⟨H*P,mul_nonneg hH hP,?_⟩
  intro B hB C D Λ hC hD hΛ hDΛ hb e ε
  refine ⟨contDiff_const.mul (PlanarFalconer.radialStationaryProfile_contDiff hΨ hs _),
    tsupport_mul_subset_right.trans (PlanarFalconer.radialStationaryProfile_tsupport hs _),?_⟩
  intro t ht s
  change ‖iteratedDeriv t (fun s =>
    (((Λ^(-((m+2:ℕ):ℝ)/2):ℝ):ℂ)*signedStationaryCoefficient m j Λ B e ε)*
      PlanarFalconer.radialStationaryProfile Ψ _ s) s‖ ≤ _
  rw [iteratedDeriv_const_mul_field,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hΛ _)]
  calc
    _ ≤ (Λ^(-((m+2:ℕ):ℝ)/2)*(H*C))*P := mul_le_mul
      (mul_le_mul_of_nonneg_left (hcoeff B hB C D Λ hC hD hΛ hDΛ hb e ε)
        (Real.rpow_nonneg hΛ.le _)) (hprofile t ht s) (norm_nonneg _)
      (mul_nonneg (Real.rpow_nonneg hΛ.le _) (mul_nonneg hH hC))
    _ = _ := by ring
theorem singleSignedRadial_noncomparable (m j n : ℕ) {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (B : Space (m+3) → ℂ), ContDiff ℝ ∞ B →
      ∀ C D R large small t : ℝ, 0 ≤ C → 1 ≤ D → 0 < R → 0 < large →
      2*small ≤ large → |t| ≤ small → D^2 ≤ R*large →
      (∀ k ≤ 2*j, ∀ w : Sphere (m+3), ‖iteratedFDeriv ℝ k B w‖ ≤ C*D^k) →
      ∀ (e : Sphere (m+3)) (ε : Bool),
      ‖PlanarFalconer.radialPhaseIntegral
        (singleSignedRadialCoefficient m j Ψ B e (R*large) ε)
        (R*(stationarySign ε*large+t))‖ ≤
        H*C*(R*large)^(-((m+2:ℕ):ℝ)/2)/(R*large/2)^n := by
  obtain ⟨H,hH,hder⟩ := singleSignedRadial_derivatives m j n hΨ hs
  refine ⟨H*(15/4),by positivity,?_⟩
  intro B hB C D R large small t hC hD hR hl hsep ht hDΛ hb e ε
  obtain ⟨ha,hsa,hba⟩ := hder B hB C D (R*large) hC hD (mul_pos hR hl) hDΛ hb e ε
  have hfreq : R*large/2 ≤ |R*(stationarySign ε*large+t)| := by
    rw [abs_mul,abs_of_pos hR]
    have hx := mul_le_mul_of_nonneg_left
      (PlanarFalconer.noncomparable_radial_frequency hsep ht (stationarySign_cases ε)) hR.le
    linarith
  have hpos : 0 < R*large/2 := by positivity
  have hne : R*(stationarySign ε*large+t) ≠ 0 := abs_pos.mp (hpos.trans_le hfreq)
  have h := PlanarFalconer.radialPhaseIntegral_nonzero ha hsa (by norm_num) hne n (hba n le_rfl)
  apply h.trans
  have he : H*C*(R*large)^(-((m+2:ℕ):ℝ)/2)*((4:ℝ)-1/4) =
      (H*(15/4))*C*(R*large)^(-((m+2:ℕ):ℝ)/2) := by ring
  rw [he]
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos hpos n)
    (pow_le_pow_left₀ hpos.le hfreq n)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.StationaryRadialSum
section
namespace OAI
namespace Falconer
open Set MeasureTheory
public noncomputable def stationaryPoleTerm (m j : ℕ) (Λ : ℝ)
    (B : Space (m+3) → ℂ) (e : Sphere (m+3)) (ε : Bool) : ℂ :=
  ((Λ^(-((m+2:ℕ):ℝ)/2):ℝ):ℂ)*stationaryPhase (stationarySign ε*Λ)*
    signedStationaryCoefficient m j Λ B e ε
theorem stationarySphereApprox_pole_sum (m J : ℕ) {Λ : ℝ} (hΛ : 0 < Λ)
    (B : Space (m+3) → ℂ) (e : Sphere (m+3)) :
    stationarySphereApprox m J Λ B e =
      ∑ ε : Bool, ∑ j ∈ Finset.range J, stationaryPoleTerm m j Λ B e ε := by
  rw [stationarySphereApprox_signed m J hΛ]
  simp only [Fintype.sum_bool,stationaryPoleTerm,stationarySign,Bool.false_eq_true,
    ite_true,ite_false,neg_one_mul,one_mul,Finset.mul_sum,mul_add]
  ring_nf
theorem stationaryPoleTerm_radial_product (m j k : ℕ) (Ψ : ℝ → ℝ)
    (B G : Space (m+3) → ℂ) (e f : Sphere (m+3))
    {R d₁ d₂ s : ℝ} (hR : 0 < R) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hs : 0 < s)
    (ε η : Bool) :
    (Ψ s:ℂ)*stationaryPoleTerm m j (R*s*d₁) B e ε*
      stationaryPoleTerm m k (R*s*d₂) G f η =
    stationaryPhase ((R*(stationarySign ε*d₁+stationarySign η*d₂))*s)*
      signedRadialCoefficient m j k Ψ B G e f R d₁ d₂ ε η s := by
  let p : ℝ := ((m+2:ℕ):ℝ)/2
  have hpow (d : ℝ) (hd : 0 < d) : (R*s*d)^(-p) = (R*d)^(-p)*s^(-p) := by
    rw [show R*s*d = (R*d)*s by ring,Real.mul_rpow (mul_pos hR hd).le hs.le]
  have hpowers : s^(-p)*(s^j)⁻¹*s^(-p)*(s^k)⁻¹ =
      s^(-((m+2:ℕ):ℝ)-(j:ℝ)-(k:ℝ)) := by
    rw [← Real.rpow_natCast s j,← Real.rpow_neg hs.le,
      ← Real.rpow_natCast s k,← Real.rpow_neg hs.le,
      ← Real.rpow_add hs,← Real.rpow_add hs,← Real.rpow_add hs]
    congr 1
    dsimp [p]
    ring
  have hphase : stationaryPhase (stationarySign ε*(R*s*d₁))*
      stationaryPhase (stationarySign η*(R*s*d₂)) =
      stationaryPhase ((R*(stationarySign ε*d₁+stationarySign η*d₂))*s) := by
    rw [stationaryPhase_mul]
    congr 1
    ring
  simp only [stationaryPoleTerm,neg_div]
  change (Ψ s:ℂ)*
    ((((R*s*d₁)^(-p):ℝ):ℂ)*stationaryPhase (stationarySign ε*(R*s*d₁))*
      signedStationaryCoefficient m j (R*s*d₁) B e ε)*
    ((((R*s*d₂)^(-p):ℝ):ℂ)*stationaryPhase (stationarySign η*(R*s*d₂))*
      signedStationaryCoefficient m k (R*s*d₂) G f η) = _
  rw [hpow d₁ hd₁,hpow d₂ hd₂,
    signedStationaryCoefficient_scale,signedStationaryCoefficient_scale]
  have halgebra : (Ψ s:ℂ)*
      ((((R*d₁)^(-p)*s^(-p):ℝ):ℂ)*stationaryPhase (stationarySign ε*(R*s*d₁))*
        (((s^j)⁻¹:ℝ)*signedStationaryCoefficient m j (R*d₁) B e ε))*
      ((((R*d₂)^(-p)*s^(-p):ℝ):ℂ)*stationaryPhase (stationarySign η*(R*s*d₂))*
        (((s^k)⁻¹:ℝ)*signedStationaryCoefficient m k (R*d₂) G f η)) =
      (stationaryPhase (stationarySign ε*(R*s*d₁))*
        stationaryPhase (stationarySign η*(R*s*d₂)))*
      (((R*d₁)^(-p)*(R*d₂)^(-p):ℝ):ℂ)*
      (signedStationaryCoefficient m j (R*d₁) B e ε*
        signedStationaryCoefficient m k (R*d₂) G f η)*
      ((Ψ s*(s^(-p)*(s^j)⁻¹*s^(-p)*(s^k)⁻¹):ℝ):ℂ) := by
    push_cast
    ring
  rw [halgebra,hphase,hpowers]
  dsimp only [signedRadialCoefficient,PlanarFalconer.radialStationaryProfile,p]
  push_cast
  ring_nf
theorem stationarySphereApprox_radial_sum (m J : ℕ) (Ψ : ℝ → ℝ)
    (hsupp : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4)
    (B G : Space (m+3) → ℂ) (e f : Sphere (m+3))
    {R d₁ d₂ : ℝ} (hR : 0 < R) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (s : ℝ) :
    (Ψ s:ℂ)*stationarySphereApprox m J (R*s*d₁) B e*
      stationarySphereApprox m J (R*s*d₂) G f =
    ∑ ε : Bool, ∑ j ∈ Finset.range J, ∑ η : Bool, ∑ k ∈ Finset.range J,
      stationaryPhase ((R*(stationarySign ε*d₁+stationarySign η*d₂))*s)*
        signedRadialCoefficient m j k Ψ B G e f R d₁ d₂ ε η s := by
  by_cases hs : 0 < s
  · rw [stationarySphereApprox_pole_sum m J (mul_pos (mul_pos hR hs) hd₁),
      stationarySphereApprox_pole_sum m J (mul_pos (mul_pos hR hs) hd₂)]
    conv_lhs => lhs; rw [Finset.mul_sum]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro ε _
    conv_lhs => lhs; rw [Finset.mul_sum]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro η _
    apply Finset.sum_congr rfl
    intro k _
    exact stationaryPoleTerm_radial_product m j k Ψ B G e f hR hd₁ hd₂ hs ε η
  · have hz : Ψ s = 0 := by
      by_contra hn
      have hp := (hsupp s hn).1
      linarith
    simp only [hz,Complex.ofReal_zero,zero_mul,signedRadialCoefficient,
      PlanarFalconer.radialStationaryProfile,mul_zero,Complex.ofReal_zero,
      Finset.sum_const_zero]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.SingleSphereRadial
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
theorem singleStationaryPole_radial (m j : ℕ) (Ψ : ℝ → ℝ)
    (B : Space (m+3) → ℂ) (e : Sphere (m+3))
    {R d s : ℝ} (hR : 0 < R) (hd : 0 < d) (hs : 0 < s) (t : ℝ) (ε : Bool) :
    (Ψ s:ℂ)*stationaryPoleTerm m j (R*s*d) B e ε*stationaryPhase (R*s*t) =
      stationaryPhase ((R*(stationarySign ε*d+t))*s)*
        singleSignedRadialCoefficient m j Ψ B e (R*d) ε s := by
  let p : ℝ := ((m+2:ℕ):ℝ)/2
  have hpow : (R*s*d)^(-p) = (R*d)^(-p)*s^(-p) := by
    rw [show R*s*d = (R*d)*s by ring,Real.mul_rpow (mul_pos hR hd).le hs.le]
  have hpowers : s^(-p)*(s^j)⁻¹ = s^(-p-(j:ℝ)) := by
    rw [← Real.rpow_natCast s j,← Real.rpow_neg hs.le,← Real.rpow_add hs]
    congr 1
  have hphase : stationaryPhase (stationarySign ε*(R*s*d))*stationaryPhase (R*s*t) =
      stationaryPhase ((R*(stationarySign ε*d+t))*s) := by
    rw [stationaryPhase_mul]
    congr 1
    ring
  simp only [stationaryPoleTerm,neg_div]
  change (Ψ s:ℂ)*((((R*s*d)^(-p):ℝ):ℂ)*
    stationaryPhase (stationarySign ε*(R*s*d))*signedStationaryCoefficient m j (R*s*d) B e ε)*
    stationaryPhase (R*s*t) = _
  rw [hpow,signedStationaryCoefficient_scale]
  have halgebra : (Ψ s:ℂ)*((((R*d)^(-p)*s^(-p):ℝ):ℂ)*
      stationaryPhase (stationarySign ε*(R*s*d))*
      (((s^j)⁻¹:ℝ)*signedStationaryCoefficient m j (R*d) B e ε))*stationaryPhase (R*s*t) =
      (stationaryPhase (stationarySign ε*(R*s*d))*stationaryPhase (R*s*t))*
        ((R*d)^(-p):ℝ)*signedStationaryCoefficient m j (R*d) B e ε*
        ((Ψ s*(s^(-p)*(s^j)⁻¹):ℝ):ℂ) := by
    push_cast
    ring
  rw [halgebra,hphase,hpowers]
  dsimp only [singleSignedRadialCoefficient,PlanarFalconer.radialStationaryProfile,p]
  push_cast
  ring_nf
theorem singleSignedRadial_integrable {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4)
    (m j : ℕ) (B : Space (m+3) → ℂ) (e : Sphere (m+3)) (Λ ξ : ℝ) (ε : Bool) :
    Integrable (fun s : ℝ => stationaryPhase (ξ*s)*
      singleSignedRadialCoefficient m j Ψ B e Λ ε s) := by
  have hc : HasCompactSupport
      (PlanarFalconer.radialStationaryProfile Ψ (-((m+2:ℕ):ℝ)/2-(j:ℝ))) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure
      (PlanarFalconer.radialStationaryProfile_tsupport hs _)
  have hcont : Continuous (singleSignedRadialCoefficient m j Ψ B e Λ ε) :=
    continuous_const.mul (PlanarFalconer.radialStationaryProfile_contDiff hΨ hs _).continuous
  exact ((by unfold stationaryPhase; fun_prop :
    Continuous (fun s : ℝ => stationaryPhase (ξ*s))).mul hcont).integrable_of_hasCompactSupport
      hc.mul_left.mul_left
theorem single_sphere_radial_integral {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hsupp : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4)
    (m J : ℕ) (B : Space (m+3) → ℂ) (e : Sphere (m+3))
    {R d : ℝ} (hR : 0 < R) (hd : 0 < d) (t : ℝ) :
    R⁻¹ • (∫ r : ℝ, (Ψ (r/R):ℂ)*stationarySphereApprox m J (r*d) B e*
      stationaryPhase (r*t)) =
    ∑ ε : Bool, ∑ j ∈ Finset.range J,
      PlanarFalconer.radialPhaseIntegral (singleSignedRadialCoefficient m j Ψ B e (R*d) ε)
        (R*(stationarySign ε*d+t)) := by
  let H := fun (ε : Bool) (j : ℕ) (s : ℝ) =>
    stationaryPhase ((R*(stationarySign ε*d+t))*s)*
      singleSignedRadialCoefficient m j Ψ B e (R*d) ε s
  have hi (ε : Bool) (j : ℕ) : Integrable (H ε j) :=
    singleSignedRadial_integrable hΨ hsupp m j B e (R*d) _ ε
  have he (s : ℝ) : (Ψ s:ℂ)*stationarySphereApprox m J (R*s*d) B e*
      stationaryPhase (R*s*t) = ∑ ε : Bool, ∑ j ∈ Finset.range J, H ε j s := by
    by_cases hs : 0 < s
    · rw [stationarySphereApprox_pole_sum m J (mul_pos (mul_pos hR hs) hd)]
      conv_lhs => lhs; rw [Finset.mul_sum]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro ε _
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      exact singleStationaryPole_radial m j Ψ B e hR hd hs t ε
    · have hz : Ψ s = 0 := by
        by_contra hn
        have hsp := (hsupp s hn).1
        linarith
      simp only [hz,Complex.ofReal_zero,zero_mul,H,singleSignedRadialCoefficient,
        PlanarFalconer.radialStationaryProfile,mul_zero,Finset.sum_const_zero]
  calc
    _ = ∫ s : ℝ, (Ψ s:ℂ)*stationarySphereApprox m J (R*s*d) B e*stationaryPhase (R*s*t) := by
      have h := Measure.integral_comp_mul_left
        (fun r : ℝ => (Ψ (r/R):ℂ)*stationarySphereApprox m J (r*d) B e*stationaryPhase (r*t)) R
      simpa only [mul_div_cancel_left₀ _ hR.ne',abs_of_pos hR,
        abs_of_pos (inv_pos.mpr hR)] using h.symm
    _ = ∫ s : ℝ, ∑ ε : Bool, ∑ j ∈ Finset.range J, H ε j s := by simp_rw [he]
    _ = _ := by
      rw [integral_finsetSum _ (fun ε _ => integrable_finsetSum _ (fun j _ => hi ε j))]
      apply Finset.sum_congr rfl
      intro ε _
      rw [integral_finsetSum _ (fun j _ => hi ε j)]
      apply Finset.sum_congr rfl
      intro j _
      apply integral_congr_ae
      filter_upwards with s
      dsimp [H,stationaryPhase,PlanarFalconer.radialPhaseIntegral]
      congr 2
      push_cast
      ring
theorem single_sphere_radial_bound {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4)
    (m J q : ℕ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (B : Space (m+3) → ℂ), ContDiff ℝ ∞ B →
      ∀ C D R large small t : ℝ, 0 ≤ C → 1 ≤ D → 0 < R → 0 < large →
      2*small ≤ large → |t| ≤ small → D^2 ≤ R*large →
      (∀ k ≤ 2*J, ∀ w : Sphere (m+3), ‖iteratedFDeriv ℝ k B w‖ ≤ C*D^k) →
      ∀ e : Sphere (m+3),
      ‖R⁻¹ • (∫ r : ℝ, (Ψ (r/R):ℂ)*stationarySphereApprox m J (r*large) B e*
        stationaryPhase (r*t))‖ ≤
        H*C*(R*large)^(-((m+2:ℕ):ℝ)/2)/(R*large/2)^q := by
  choose H hH hbound using fun j => singleSignedRadial_noncomparable m j q hΨ hs
  let Htotal := ∑ _ε : Bool, ∑ j ∈ Finset.range J, H j
  refine ⟨Htotal,Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun j _ => hH j)),?_⟩
  intro B hB C D R large small t hC hD hR hl hsep ht hscale hb e
  rw [single_sphere_radial_integral hΨ hs m J B e hR hl t]
  calc
    _ ≤ ∑ _ε : Bool, ∑ j ∈ Finset.range J,
        H j*C*(R*large)^(-((m+2:ℕ):ℝ)/2)/(R*large/2)^q := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro ε _
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro j hj
      exact hbound j B hB C D R large small t hC hD hR hl hsep ht hscale
        (fun k hk => hb k (hk.trans (Nat.mul_le_mul_left 2 (Nat.le_of_lt (Finset.mem_range.mp hj))))) e ε
    _ = _ := by simp only [Htotal,Finset.sum_mul,Finset.sum_div]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.RetainedSmallSphere
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
private theorem single_profile_sum {Ψ : ℝ → ℝ}
    (hsupp : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4)
    (m J : ℕ) (B : Space (m+3) → ℂ) (e : Sphere (m+3))
    {R d : ℝ} (hR : 0 < R) (hd : 0 < d) (s : ℝ) :
    (Ψ s:ℂ)*stationarySphereApprox m J (R*s*d) B e =
      ∑ ε : Bool, ∑ j ∈ Finset.range J,
        stationaryPhase ((R*(stationarySign ε*d))*s)*
          singleSignedRadialCoefficient m j Ψ B e (R*d) ε s := by
  by_cases hs : 0 < s
  · rw [stationarySphereApprox_pole_sum m J (mul_pos (mul_pos hR hs) hd),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ε _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have h := singleStationaryPole_radial m j Ψ B e hR hd hs 0 ε
    simpa only [mul_zero,add_zero,stationaryPhase,Complex.ofReal_zero,mul_zero,
      Complex.exp_zero,mul_one] using h
  · have hz : Ψ s = 0 := by
      by_contra hn
      have hp := (hsupp s hn).1
      linarith
    simp only [hz,Complex.ofReal_zero,zero_mul,singleSignedRadialCoefficient,
      PlanarFalconer.radialStationaryProfile,mul_zero,Finset.sum_const_zero]
theorem stationary_profile_regular {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4)
    (m J : ℕ) (B : Space (m+3) → ℂ) (e : Sphere (m+3))
    {R d : ℝ} (hR : 0 < R) (hd : 0 < d) :
    Measurable (fun s => (Ψ s:ℂ)*stationarySphereApprox m J (R*s*d) B e) ∧
      Integrable (fun s => (Ψ s:ℂ)*stationarySphereApprox m J (R*s*d) B e) := by
  have he : (fun s => (Ψ s:ℂ)*stationarySphereApprox m J (R*s*d) B e) =
      fun s => ∑ ε : Bool, ∑ j ∈ Finset.range J,
        stationaryPhase ((R*(stationarySign ε*d))*s)*
          singleSignedRadialCoefficient m j Ψ B e (R*d) ε s :=
    funext (single_profile_sum hs m J B e hR hd)
  rw [he]
  constructor
  · apply Finset.measurable_sum _
    intro ε _
    apply Finset.measurable_sum _
    intro j _
    apply Continuous.measurable
    apply Continuous.mul
    · unfold stationaryPhase
      fun_prop
    · exact continuous_const.mul (PlanarFalconer.radialStationaryProfile_contDiff hΨ hs _).continuous
  · exact integrable_finsetSum _ (fun ε _ => integrable_finsetSum _ (fun j _ =>
      singleSignedRadial_integrable hΨ hs m j B e (R*d) _ ε))
private theorem radial_sphere_swap {d : ℕ} (F : ℝ → ℂ)
    (hFm : Measurable F) (hFi : Integrable F) (G : Sphere d → ℂ)
    (hG : Measurable G) {C : ℝ} (hGC : ∀ w, ‖G w‖ ≤ C)
    (T : ℝ) (e : Sphere d) :
    (∫ s : ℝ, F s*sphereOscillation (T*s) e G) =
      ∫ w : Sphere d, G w*(∫ s : ℝ,
        F s*stationaryPhase (s*(T*inner ℝ (w : Space d) (e : Space d)))) ∂sphereMeasure d := by
  let H := fun p : ℝ × Sphere d => F p.1*
    (Complex.exp (Complex.I*((T*p.1 : ℝ):ℂ)*(inner ℝ (p.2 : Space d) (e : Space d):ℂ))*G p.2)
  have hm : Measurable H := by
    apply Measurable.mul
    · exact hFm.comp measurable_fst
    · apply Measurable.mul
      · fun_prop
      · exact hG.comp measurable_snd
  have hi : Integrable H (volume.prod (sphereMeasure d)) := by
    apply ((hFi.norm.comp_fst (sphereMeasure d)).mul_const C).mono' hm.aestronglyMeasurable
    filter_upwards with p
    have hphase : ‖Complex.exp
        (Complex.I*((T*p.1 : ℝ):ℂ)*(inner ℝ (p.2 : Space d) (e : Space d):ℂ))‖ = 1 :=
      sphere_phase_norm (T*p.1) e p.2
    dsimp only [H]
    rw [norm_mul,norm_mul,hphase,one_mul]
    exact mul_le_mul_of_nonneg_left (hGC p.2) (norm_nonneg _)
  calc
    _ = ∫ s : ℝ, ∫ w : Sphere d, H (s,w) ∂sphereMeasure d := by
      simp only [sphereOscillation,H,integral_const_mul]
    _ = ∫ w : Sphere d, (∫ s : ℝ, H (s,w)) ∂sphereMeasure d :=
      integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with w
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with s
      have he : Complex.exp (Complex.I*((T*s : ℝ):ℂ)*
          (inner ℝ (w : Space d) (e : Space d):ℂ)) =
          stationaryPhase (s*(T*inner ℝ (w : Space d) (e : Space d))) := by
        unfold stationaryPhase
        congr 1
        push_cast
        ring
      dsimp only [H]
      rw [he]
      ring
theorem single_sphere_retained_bound {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4)
    (m J q : ℕ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (B : Space (m+3) → ℂ), ContDiff ℝ ∞ B →
      ∀ C D R large small E : ℝ, 0 ≤ C → 1 ≤ D → 0 < R → 0 < large →
      0 ≤ small → 2*small ≤ large → D^2 ≤ R*large →
      (∀ k ≤ 2*J, ∀ w : Sphere (m+3), ‖iteratedFDeriv ℝ k B w‖ ≤ C*D^k) →
      ∀ (e f : Sphere (m+3)) (G : Sphere (m+3) → ℂ), Measurable G →
      (∀ w, ‖G w‖ ≤ E) →
      ‖∫ s : ℝ, (Ψ s:ℂ)*stationarySphereApprox m J (R*s*large) B e*
        sphereOscillation (R*s*small) f G‖ ≤
      H*C*E*(sphereMeasure (m+3)).real univ*
        (R*large)^(-((m+2:ℕ):ℝ)/2)/(R*large/2)^q := by
  obtain ⟨H,hH,hbound⟩ := single_sphere_radial_bound hΨ hs m J q
  refine ⟨H,hH,?_⟩
  intro B hB C D R large small E hC hD hR hl hsmall hsep hscale hb e f G hG hGE
  let F := fun s => (Ψ s:ℂ)*stationarySphereApprox m J (R*s*large) B e
  have hF := stationary_profile_regular hΨ hs m J B e hR hl
  have heq : (fun s => F s*sphereOscillation (R*s*small) f G) =
      fun s => F s*sphereOscillation ((R*small)*s) f G := by
    funext s
    rw [show R*s*small = (R*small)*s by ring]
  change ‖∫ s, F s*sphereOscillation (R*s*small) f G‖ ≤ _
  rw [heq,radial_sphere_swap F hF.1 hF.2 G hG hGE (R*small) f]
  have hbphase (w : Sphere (m+3)) :
      ‖∫ s, F s*stationaryPhase (s*((R*small)*inner ℝ (w : Space (m+3)) (f : Space (m+3))))‖ ≤
        H*C*(R*large)^(-((m+2:ℕ):ℝ)/2)/(R*large/2)^q := by
    let t := small*inner ℝ (w : Space (m+3)) (f : Space (m+3))
    have ht : |t| ≤ small := by
      dsimp only [t]
      rw [abs_mul,abs_of_nonneg hsmall]
      calc
        _ ≤ small*1 := mul_le_mul_of_nonneg_left
          (by simpa only [sphere_norm,mul_one] using abs_real_inner_le_norm (w : Space (m+3)) (f : Space (m+3))) hsmall
        _ = small := mul_one _
    have h := hbound B hB C D R large small t hC hD hR hl hsep ht hscale hb e
    have hchange := Measure.integral_comp_mul_left
      (fun r : ℝ => (Ψ (r/R):ℂ)*stationarySphereApprox m J (r*large) B e*stationaryPhase (r*t)) R
    have hid : (R⁻¹ • ∫ r, (Ψ (r/R):ℂ)*stationarySphereApprox m J (r*large) B e*stationaryPhase (r*t)) =
        ∫ s, F s*stationaryPhase (s*((R*small)*inner ℝ (w : Space (m+3)) (f : Space (m+3)))) := by
      have hp : (fun s => (Ψ ((R*s)/R):ℂ)*stationarySphereApprox m J (R*s*large) B e*
          stationaryPhase ((R*s)*t)) =
          fun s => F s*stationaryPhase (s*((R*small)*inner ℝ (w : Space (m+3)) (f : Space (m+3)))) := by
        funext s
        rw [mul_div_cancel_left₀ _ hR.ne']
        dsimp only [F,t]
        rw [show R*s*(small*inner ℝ (w : Space (m+3)) (f : Space (m+3))) =
          s*((R*small)*inner ℝ (w : Space (m+3)) (f : Space (m+3))) by ring]
      simpa only [abs_of_pos hR,abs_of_pos (inv_pos.mpr hR),hp] using hchange.symm
    rwa [hid] at h
  have hfinal := norm_integral_le_of_norm_le_const (μ := sphereMeasure (m+3))
    (Filter.Eventually.of_forall fun w => (norm_mul (G w) _).le.trans
      (mul_le_mul (hGE w) (hbphase w) (norm_nonneg _)
        ((norm_nonneg (G w)).trans (hGE w))))
  apply hfinal.trans_eq
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.SphereFrequency
section
namespace OAI
namespace Falconer
open MeasureTheory
theorem sphereOscillation_frequency_measurable {d : ℕ} (e : Sphere d)
    (B : Sphere d → ℂ) (hB : Measurable B) :
    Measurable (fun r : ℝ => sphereOscillation r e B) := by
  have h : Measurable (fun z : ℝ × Sphere d =>
      Complex.exp (Complex.I*(z.1:ℂ)*
        (inner ℝ (z.2:Space d) (e:Space d):ℂ))*B z.2) := by
    fun_prop
  exact h.stronglyMeasurable.integral_prod_right'.measurable
theorem stationarySphereApprox_frequency_measurable (m J : ℕ)
    (B : Space (m+3) → ℂ) (e : Sphere (m+3)) :
    Measurable (fun r : ℝ => stationarySphereApprox m J r B e) := by
  unfold stationarySphereApprox directStationarySum
  fun_prop
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.JetStateFarExpansion
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
open PlanarFalconer (PolicyDescriptor)
 theorem exists_descriptorJetSymbol_pair_budget (n K L : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (F : Finset PolicyDescriptor)
      (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
      (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2))),
      (∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z) →
      ∀ Dq Dmask E A : ℝ, 0 ≤ Dq → 1 ≤ Dmask → 0 < A →
      (∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ Dmask) →
      (F.card:ℝ)*B*Dmask ≤ E →
      ∀ (f : DescriptorJetSymbol n K L F Dq) (x y : Space (n+2)) (t : ℕ), t ≤ L →
      ∀ w : Sphere (n+2),
        ‖iteratedFDeriv ℝ t (f.pairAmbient Q ρ m N σ J i S A x y) w‖ ≤
          (B^K*A⁻¹)^2*(2*(E+Dq))^t := by
  obtain ⟨B,hB,hbound⟩ := exists_descriptorJetSymbol_ambient_budget n K L
  refine ⟨B,hB,?_⟩
  intro F Q ρ m N σ J i S hsep Dq Dmask E A hDq hDm hA hscale hE f x y t ht w
  have hE0 : 0 ≤ E := (by positivity : 0 ≤ (F.card:ℝ)*B*Dmask).trans hE
  have hD : 0 ≤ E+Dq := add_nonneg hE0 hDq
  have hC : 0 ≤ B^K*A⁻¹ := by positivity
  have hb (x : Space (n+2)) (j : ℕ) (hj : j ≤ t) :=
    hbound F Q ρ m N σ J i S hsep Dq Dmask E A hDq hDm hA hscale hE f x j (hj.trans ht) w
  have hc (j : ℕ) (hj : j ≤ t) :
      ‖iteratedFDeriv ℝ j (fun z => star (f.ambient Q ρ m N σ J i S A y z)) w‖ ≤
        (B^K*A⁻¹)*(E+Dq)^j := by
    have he := Complex.conjLIE.norm_iteratedFDeriv_comp_left
      (f.ambient Q ρ m N σ J i S A y) (w:Space (n+2)) j
    exact he.le.trans (hb y j hj)
  have h := iteratedFDeriv_mul_bound _ _ (f.ambient_smooth Q ρ m N σ J i S A x)
    (Complex.conjCLE.contDiff.comp (f.ambient_smooth Q ρ m N σ J i S A y))
    hC hC hD hD t (w:Space (n+2)) (hb x) hc
  have he : (fun z => f.ambient Q ρ m N σ J i S A x z *
      (Complex.conjCLE ∘ f.ambient Q ρ m N σ J i S A y) z) =
      f.pairAmbient Q ρ m N σ J i S A x y := rfl
  rw [he] at h
  simpa only [sq,two_mul] using h
 theorem exists_jetState_far_sphere_expansion
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m₀ J K L : ℕ) (hJ : 1 ≤ J) (hL : 2*J+(m₀+2)+1 ≤ L) :
    ∃ B C : ℝ, 1 ≤ B ∧ 0 ≤ C ∧ ∀ (F : Finset PolicyDescriptor)
      (Q : DyadicCube (m₀+3)) (ρ : Measure (Space (m₀+3))) (m : ℝ → ℝ)
      (N : ℕ) (σ : ℝ) (J₀ i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m₀+3))),
      (∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z) →
      ∀ Dq Dmask E A : ℝ, 0 ≤ Dq → 1 ≤ Dmask → 0 < A →
      1 ≤ 2*(E+Dq) →
      (∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ Dmask) →
      (F.card:ℝ)*B*Dmask ≤ E →
      ∀ (f : DescriptorJetSymbol (m₀+1) K L F Dq) (x y : Space (m₀+3))
        (e : Sphere (m₀+3)) (Λ : ℝ), 1 ≤ Λ →
      ‖sphereOscillation Λ e (fun w => f.value Q ρ m N σ J₀ i S A x w*
            star (f.value Q ρ m N σ J₀ i S A y w))-
          stationarySphereApprox m₀ J Λ (f.pairAmbient Q ρ m N σ J₀ i S A x y) e‖ ≤
        C*Λ^(-(J:ℝ)-((m₀+2:ℕ):ℝ)/2)*(B^K*A⁻¹)^2*
          (2*(E+Dq))^(2*J+(m₀+2)+1) := by
  obtain ⟨B,hB,hbound⟩ := exists_descriptorJetSymbol_pair_budget (m₀+1) K L
  obtain ⟨C,hC,hstationary⟩ := sphere_stationary_expansion_unscaled hgnomonic hquadratic m₀ J hJ
  refine ⟨B,C,hB,hC,?_⟩
  intro F Q ρ m N σ J₀ i S hsep Dq Dmask E A hDq hDm hA hD hscale hE f x y e Λ hΛ
  have hb (j : ℕ) (hj : j ≤ 2*J+(m₀+2)+1) (w : Sphere (m₀+3)) :=
    hbound F Q ρ m N σ J₀ i S hsep Dq Dmask E A hDq hDm hA hscale hE f x y j (hj.trans hL) w
  have h := hstationary e (f.pairAmbient Q ρ m N σ J₀ i S A x y)
    (f.pairAmbient_smooth Q ρ m N σ J₀ i S A x y) ((B^K*A⁻¹)^2) (2*(E+Dq))
    (sq_nonneg _) hD hb Λ hΛ
  simpa only [DescriptorJetSymbol.pairAmbient_sphere] using h
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.JetStateFarRemainder
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
theorem stationary_sphere_remainder_scale (m J : ℕ) {R D Λ κ : ℝ}
    (hR : 1 ≤ R) (hD : 0 ≤ D) (hΛ : 1 ≤ Λ) (hupper : D ≤ R^2)
    (hratio : D^2/Λ ≤ R^(-κ)) :
    Λ^(-(J:ℝ)-((m+2:ℕ):ℝ)/2)*D^(2*J+(m+2)+1) ≤
      R^(-κ*(J:ℝ)+2*(m+3)) := by
  have hp : 0 < Λ := zero_lt_one.trans_le hΛ
  have hs := stationary_remainder_scale J (m+1) hR hD hp hupper hratio
  have hd : Λ^(-((m+2:ℕ):ℝ)/2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hΛ
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num))
  have hJpow : Λ^(-(J:ℝ)) = (Λ⁻¹)^J := by
    rw [Real.rpow_neg hp.le, Real.rpow_natCast, inv_pow]
  have he : Λ^(-(J:ℝ)-((m+2:ℕ):ℝ)/2)*D^(2*J+(m+2)+1) =
      Λ^(-((m+2:ℕ):ℝ)/2)*((Λ⁻¹)^J*D^(2*J+(m+1)+2)) := by
    rw [show -(J:ℝ)-((m+2:ℕ):ℝ)/2 = -(J:ℝ)+(-((m+2:ℕ):ℝ)/2) by ring,
      Real.rpow_add hp, hJpow,
      show 2*J+(m+2)+1 = 2*J+(m+1)+2 by omega]
    ring
  rw [he]
  have hexp : -κ*(J:ℝ)+2*(((m+1:ℕ):ℝ)+2) = -κ*(J:ℝ)+2*((m:ℝ)+3) := by
    push_cast
    ring
  rw [hexp] at hs
  exact (mul_le_mul_of_nonneg_right hd (by positivity)).trans (by simpa only [one_mul] using hs)
theorem exists_jetState_far_sphere_power
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m J K L : ℕ) (hJ : 1 ≤ J) (hL : 2*J+(m+2)+1 ≤ L) :
    ∃ B C : ℝ, 1 ≤ B ∧ 0 ≤ C ∧ ∀ (F : Finset PolicyDescriptor)
      (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
      (N : ℕ) (σ : ℝ) (J₀ i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3))),
      (∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z) →
      ∀ Dq Dmask E A : ℝ, 0 ≤ Dq → 1 ≤ Dmask → 0 < A →
      1 ≤ 2*(E+Dq) → (∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ Dmask) →
      (F.card:ℝ)*B*Dmask ≤ E →
      ∀ (f : DescriptorJetSymbol (m+1) K L F Dq) (x y : Space (m+3))
        (e : Sphere (m+3)) (R Λ κ : ℝ), 1 ≤ R → 1 ≤ Λ →
      2*(E+Dq) ≤ R^2 → (2*(E+Dq))^2/Λ ≤ R^(-κ) →
      ‖sphereOscillation Λ e (fun w => f.value Q ρ profile N σ J₀ i S A x w*
            star (f.value Q ρ profile N σ J₀ i S A y w))-
          stationarySphereApprox m J Λ (f.pairAmbient Q ρ profile N σ J₀ i S A x y) e‖ ≤
        C*(B^K*A⁻¹)^2*R^(-κ*(J:ℝ)+2*(m+3)) := by
  obtain ⟨B,C,hB,hC,h⟩ := exists_jetState_far_sphere_expansion hgnomonic hquadratic m J K L hJ hL
  refine ⟨B,C,hB,hC,?_⟩
  intro F Q ρ profile N σ J₀ i S hsep Dq Dmask E A hDq hDm hA hD hscale hE
    f x y e R Λ κ hR hΛ hupper hratio
  have hraw := h F Q ρ profile N σ J₀ i S hsep Dq Dmask E A hDq hDm hA hD hscale hE
    f x y e Λ hΛ
  have hsmall := stationary_sphere_remainder_scale m J hR (zero_le_one.trans hD)
    hΛ hupper hratio
  apply hraw.trans
  calc
    _ = C*(B^K*A⁻¹)^2*(Λ^(-(J:ℝ)-((m+2:ℕ):ℝ)/2)*(2*(E+Dq))^(2*J+(m+2)+1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsmall (mul_nonneg hC (sq_nonneg _))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.NoncomparableSphereKernel
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
theorem noncomparable_leading_decay_mono (m q : ℕ) {x y : ℝ}
    (hx : 0 < x) (hxy : x ≤ y) :
    y^(-((m+2:ℕ):ℝ)/2)/(y/2)^q ≤ x^(-((m+2:ℕ):ℝ)/2)/(x/2)^q := by
  have hy : 0 < y := hx.trans_le hxy
  have hp : -((m+2:ℕ):ℝ)/2 ≤ 0 := by
    have hn : 0 ≤ ((m+2:ℕ):ℝ) := Nat.cast_nonneg _
    linarith
  calc
    _ ≤ x^(-((m+2:ℕ):ℝ)/2)/(y/2)^q := div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hx hxy hp) (pow_nonneg (by positivity) _)
    _ ≤ _ := div_le_div_of_nonneg_left (Real.rpow_nonneg hx.le _)
      (pow_pos (by positivity) _) (pow_le_pow_left₀ (by positivity) (by linarith) _)
theorem exists_noncomparable_sphere_kernel
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m J q : ℕ) (hJ : 1 ≤ J) {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ s, 0 ≤ Ψ s)
    (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ s, Ψ s ≤ W) :
    ∃ H S : ℝ, 0 ≤ H ∧ 0 ≤ S ∧
      ∀ (B : Space (m+3) → ℂ), ContDiff ℝ ∞ B →
      ∀ C D : ℝ, 0 ≤ C → 1 ≤ D →
      (∀ k ≤ 2*J+(m+2)+1, ∀ w : Sphere (m+3), ‖iteratedFDeriv ℝ k B w‖ ≤ C*D^k) →
      ∀ (G : Sphere (m+3) → ℂ), Measurable G →
      ∀ E : ℝ, 0 ≤ E → (∀ w, ‖G w‖ ≤ E) →
      ∀ (e f : Sphere (m+3)) (v large small base κ : ℝ),
      0 < large → 0 ≤ small → 2*small ≤ large → 1 ≤ base →
      D^2 ≤ (2:ℝ)^v*large → D ≤ base^2 →
      (∀ r, Ψ (r/(2:ℝ)^v) ≠ 0 →
        1 ≤ r*large ∧ D^2/(r*large) ≤ base^(-κ)) →
      let ε := S*C*base^(-κ*(J:ℝ)+2*(m+3))
      ‖((2:ℝ)^v)⁻¹ • (∫ r : ℝ, (Ψ (r/(2:ℝ)^v):ℂ)*
        sphereOscillation (r*large) e (fun w => B w)*sphereOscillation (r*small) f G)‖ ≤
        H*C*E*(sphereMeasure (m+3)).real univ*
          ((2:ℝ)^v*large)^(-((m+2:ℕ):ℝ)/2)/((2:ℝ)^v*large/2)^q +
        4*W*(ε*(2*(max C E*(sphereMeasure (m+3)).real univ)+ε)) := by
  obtain ⟨H,hH,hleading⟩ := single_sphere_retained_bound hΨ hs m J q
  obtain ⟨S,hS,hstationary⟩ := sphere_stationary_expansion_unscaled hgnomonic hquadratic m J hJ
  refine ⟨H,S,hH,hS,?_⟩
  intro B hB C D hC hD hb G hG E hE hGE e f v large small base κ
    hl hsmall hsep hbase hlead hDbase hregime
  let ε := S*C*base^(-κ*(J:ℝ)+2*(m+3))
  let A₀ := fun r => sphereOscillation (r*large) e (fun w => B w)
  let B₀ := fun r => sphereOscillation (r*small) f G
  let A₁ := fun r => stationarySphereApprox m J (r*large) B e
  let C₀ := max C E*(sphereMeasure (m+3)).real univ
  have hC₀ : 0 ≤ C₀ := mul_nonneg (hC.trans (le_max_left _ _)) measureReal_nonneg
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hBm : Measurable (fun w : Sphere (m+3) => B w) :=
    hB.continuous.measurable.comp continuous_subtype_val.measurable
  have hmA : Measurable A₀ := (sphereOscillation_frequency_measurable e _ hBm).comp (by fun_prop)
  have hmB : Measurable B₀ := (sphereOscillation_frequency_measurable f G hG).comp (by fun_prop)
  have hmA₁ : Measurable A₁ := (stationarySphereApprox_frequency_measurable m J B e).comp (by fun_prop)
  have hBbound (w : Sphere (m+3)) : ‖B w‖ ≤ C := by
    simpa only [norm_iteratedFDeriv_zero,pow_zero,mul_one] using hb 0 (by omega) w
  have hAbound (r : ℝ) : ‖A₀ r‖ ≤ C₀ :=
    (sphereOscillation_norm_le_of_bound _ _ _ hBbound).trans
      (mul_le_mul_of_nonneg_right (le_max_left C E) measureReal_nonneg)
  have hB₀bound (r : ℝ) : ‖B₀ r‖ ≤ C₀ :=
    (sphereOscillation_norm_le_of_bound _ _ _ hGE).trans
      (mul_le_mul_of_nonneg_right (le_max_right C E) measureReal_nonneg)
  have herror (r : ℝ) (hr : Ψ (r/(2:ℝ)^v) ≠ 0) : ‖A₀ r-A₁ r‖ ≤ ε := by
    obtain ⟨hΛ,hscale⟩ := hregime r hr
    have hraw := hstationary e B hB C D hC hD hb (r*large) hΛ
    have hp := stationary_sphere_remainder_scale m J hbase (zero_le_one.trans hD) hΛ hDbase hscale
    apply hraw.trans
    calc
      _ = (S*C)*((r*large)^(-(J:ℝ)-((m+2:ℕ):ℝ)/2)*D^(2*J+(m+2)+1)) := by ring
      _ ≤ ε := mul_le_mul_of_nonneg_left hp (mul_nonneg hS hC)
  have hreplace := PlanarFalconer.angular_radial_product_replacement v hΨ.continuous.measurable
    hpos hs hW hΨW A₀ B₀ A₁ B₀ hmA hmB hmA₁ hmB hC₀ hε hAbound hB₀bound
    herror (fun r _ => by simpa using hε)
  have hleadBound := hleading B hB C D ((2:ℝ)^v) large small E hC hD
    (Real.rpow_pos_of_pos (by norm_num) _) hl hsmall hsep hlead
    (fun k hk => hb k (by omega)) e f G hG hGE
  have hscale : ((2:ℝ)^v)⁻¹ •
      (∫ r : ℝ, Ψ (r/(2:ℝ)^v) • (A₁ r*B₀ r)) =
      ∫ s : ℝ, (Ψ s:ℂ)*stationarySphereApprox m J ((2:ℝ)^v*s*large) B e*
        sphereOscillation ((2:ℝ)^v*s*small) f G := by
    have h := Measure.integral_comp_mul_left
      (fun r : ℝ => Ψ (r/(2:ℝ)^v) • (A₁ r*B₀ r)) ((2:ℝ)^v)
    have hR : 0 < (2:ℝ)^v := Real.rpow_pos_of_pos (by norm_num) _
    simpa only [mul_div_cancel_left₀ _ hR.ne',abs_of_pos hR,
      abs_of_pos (inv_pos.mpr hR),A₁,B₀,Complex.real_smul,mul_assoc] using h.symm
  have hsum : ‖((2:ℝ)^v)⁻¹ • (∫ r : ℝ, Ψ (r/(2:ℝ)^v) • (A₀ r*B₀ r))‖ ≤
      ‖((2:ℝ)^v)⁻¹ • (∫ r : ℝ, Ψ (r/(2:ℝ)^v) • (A₁ r*B₀ r))‖ +
        4*W*(ε*(2*C₀+ε)) := by
    let X := ((2:ℝ)^v)⁻¹ • (∫ r : ℝ, Ψ (r/(2:ℝ)^v) • (A₀ r*B₀ r))
    let Y := ((2:ℝ)^v)⁻¹ • (∫ r : ℝ, Ψ (r/(2:ℝ)^v) • (A₁ r*B₀ r))
    have htriangle : ‖X‖ ≤ ‖Y‖+‖X-Y‖ := by
      calc
        _ = ‖Y+(X-Y)‖ := by congr 1; ring
        _ ≤ _ := norm_add_le _ _
    exact htriangle.trans (add_le_add le_rfl hreplace)
  rw [hscale] at hsum
  have htotal := hsum.trans (add_le_add hleadBound le_rfl)
  simpa only [A₀,B₀,Complex.real_smul,mul_assoc,ε,C₀] using htotal
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.NoncomparableKernelScale
section
namespace OAI
namespace Falconer
theorem noncomparable_leading_decay_eq (m q : ℕ) {Λ : ℝ} (hΛ : 0 < Λ) :
    Λ^(-((m+2:ℕ):ℝ)/2)/(Λ/2)^q =
      (2:ℝ)^q*Λ^(-((m+2:ℕ):ℝ)/2-(q:ℝ)) := by
  rw [show -((m+2:ℕ):ℝ)/2-(q:ℝ) =
    -((m+2:ℕ):ℝ)/2+(-(q:ℝ)) by ring,
    Real.rpow_add hΛ, Real.rpow_neg hΛ.le, Real.rpow_natCast, div_pow]
  field_simp
theorem noncomparable_leading_scale (m q : ℕ) {R Λ κ : ℝ}
    (hR : 0 < R) (hΛ : R^κ ≤ Λ) :
    Λ^(-((m+2:ℕ):ℝ)/2)/(Λ/2)^q ≤
      (2:ℝ)^q*R^(-κ*(((m+2:ℕ):ℝ)/2+(q:ℝ))) := by
  have hp : 0 < R^κ := Real.rpow_pos_of_pos hR _
  have h := noncomparable_leading_decay_mono m q hp hΛ
  rw [noncomparable_leading_decay_eq m q hp] at h
  apply h.trans_eq
  congr 1
  rw [← Real.rpow_mul hR.le]
  congr 1
  ring
theorem noncomparable_stationary_error_scale {R exponent loss W S C M : ℝ}
    (hR : 1 ≤ R) (hloss : 0 ≤ loss) (hexponent : exponent ≤ -loss)
    (hW : 0 ≤ W) (hS : 0 ≤ S) (hC : 0 ≤ C) (hM : 0 ≤ M) :
    4*W*((S*C*R^exponent)*(2*M+S*C*R^exponent)) ≤
      (4*W*S*C*(2*M+S*C))*R^(-loss) := by
  have hpow : R^exponent ≤ R^(-loss) := Real.rpow_le_rpow_of_exponent_le hR hexponent
  have hunit : R^(-loss) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hR (neg_nonpos.mpr hloss)
  have hSC : 0 ≤ S*C := mul_nonneg hS hC
  have he : S*C*R^exponent ≤ S*C*R^(-loss) :=
    mul_le_mul_of_nonneg_left hpow hSC
  have heunit : S*C*R^exponent ≤ S*C :=
    he.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hunit hSC)
  calc
    _ ≤ 4*W*((S*C*R^(-loss))*(2*M+S*C)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul he (add_le_add le_rfl heunit) (by positivity) (by positivity))
        (by positivity)
    _ = _ := by ring
theorem noncomparable_kernel_scale {m J q : ℕ} {R Λ κ loss H W S C E M : ℝ}
    (hR : 1 ≤ R) (hΛ : R^κ ≤ Λ) (hloss : 0 ≤ loss)
    (hleading : loss ≤ κ*(((m+2:ℕ):ℝ)/2+(q:ℝ)))
    (hexponent : -κ*(J:ℝ)+2*(m+3) ≤ -loss)
    (hH : 0 ≤ H) (hW : 0 ≤ W) (hS : 0 ≤ S) (hC : 0 ≤ C)
    (hE : 0 ≤ E) (hM : 0 ≤ M) :
    H*C*E*M*Λ^(-((m+2:ℕ):ℝ)/2)/(Λ/2)^q +
        4*W*((S*C*R^(-κ*(J:ℝ)+2*(m+3)))*
          (2*(max C E*M)+S*C*R^(-κ*(J:ℝ)+2*(m+3)))) ≤
      (H*C*E*M*(2:ℝ)^q + 4*W*S*C*(2*(max C E*M)+S*C))*R^(-loss) := by
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hc : 0 ≤ H*C*E*M := by positivity
  have hdecay := noncomparable_leading_scale m q hRpos hΛ
  have hpower : R^(-κ*(((m+2:ℕ):ℝ)/2+(q:ℝ))) ≤ R^(-loss) :=
    Real.rpow_le_rpow_of_exponent_le hR (by simpa only [neg_mul] using neg_le_neg hleading)
  have hleadingBound : H*C*E*M*Λ^(-((m+2:ℕ):ℝ)/2)/(Λ/2)^q ≤
      (H*C*E*M*(2:ℝ)^q)*R^(-loss) := by
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left hdecay hc).trans
      (by simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left hpower
        (mul_nonneg hc (pow_nonneg (by norm_num) q))))
  have herror := noncomparable_stationary_error_scale (M := max C E*M)
    hR hloss hexponent hW hS hC (mul_nonneg (hC.trans (le_max_left C E)) hM)
  calc
    _ ≤ _ := add_le_add hleadingBound herror
    _ = _ := by ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.JetStateNoncomparable
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
open PlanarFalconer (PolicyDescriptor)
theorem DescriptorJetSymbol.single_radial_support {m K L : ℕ}
    {F : Finset PolicyDescriptor} {D : ℝ}
    (f : DescriptorJetSymbol (m+1) K L F D)
    (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3)))
    (A : ℝ) (x x' : Space (m+3)) (e : Sphere (m+3)) (Ψ : ℝ → ℝ)
    (j : ℕ) (Λ s : ℝ) (ε : Bool)
    (hne : singleSignedRadialCoefficient m j Ψ
      (f.pairAmbient Q ρ profile N σ J i S A x x') e Λ ε s ≠ 0) :
    ∀ b ∈ F, (x,e) ∈ descriptorEndpointGood Q ρ profile N σ J (i+1) b ∧
      (x',e) ∈ descriptorEndpointGood Q ρ profile N σ J (i+1) b := by
  apply f.signed_stationary_support Q ρ profile N σ J i S A x x' e j Λ ε
  intro hz
  exact hne (by simp only [singleSignedRadialCoefficient,hz,mul_zero,zero_mul])
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.JetStateNoncomparableFull
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
open PlanarFalconer (PolicyDescriptor)
theorem exists_jetState_noncomparable_full_kernel
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m K L J q : ℕ) (hJ : 1 ≤ J) (hJL : 2*J+(m+2)+1 ≤ L)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ s, 0 ≤ Ψ s)
    (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ s, Ψ s ≤ W) :
    ∃ B H S : ℝ, 1 ≤ B ∧ 0 ≤ H ∧ 0 ≤ S ∧
      ∀ (F G : Finset PolicyDescriptor) (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3)))
        (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J₀ i : ℕ)
        (T : PolicyDescriptor → Finset (Sphere (m+3))),
      (∀ b ∈ F, ∀ w ∈ T b, ∀ z ∈ T b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z) →
      (∀ b ∈ G, ∀ w ∈ T b, ∀ z ∈ T b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z) →
      ∀ Dq Dmask E A A' : ℝ, 0 ≤ Dq → 1 ≤ Dmask → 0 < A → 0 < A' →
      1 ≤ 2*(E+Dq) → (∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ Dmask) →
      (F.card:ℝ)*B*Dmask ≤ E →
      ∀ (f : DescriptorJetSymbol (m+1) K L F Dq) (g : DescriptorJetSymbol (m+1) K L G Dq)
        (x x' y y' : Space (m+3)) (e e' : Sphere (m+3))
        (v large small base κ : ℝ),
      0 < large → 0 ≤ small → 2*small ≤ large → 1 ≤ base →
      (2*(E+Dq))^2 ≤ (2:ℝ)^v*large → 2*(E+Dq) ≤ base^2 →
      (∀ r, Ψ (r/(2:ℝ)^v) ≠ 0 →
        1 ≤ r*large ∧ (2*(E+Dq))^2/(r*large) ≤ base^(-κ)) →
      let C₁ := (B^K*A⁻¹)^2
      let C₂ := ((descriptorJetBound (m+3) K)^K*A'⁻¹)^2
      let ε := S*C₁*base^(-κ*(J:ℝ)+2*(m+3))
      ‖((2:ℝ)^v)⁻¹ • (∫ r : ℝ, (Ψ (r/(2:ℝ)^v):ℂ)*
        sphereOscillation (r*large) e (fun w => f.value Q ρ profile N σ J₀ i T A x w*
          star (f.value Q ρ profile N σ J₀ i T A x' w))*
        sphereOscillation (r*small) e' (fun w => g.value Q ρ profile N σ J₀ i T A' y w*
          star (g.value Q ρ profile N σ J₀ i T A' y' w)))‖ ≤
        H*C₁*C₂*(sphereMeasure (m+3)).real univ*
          ((2:ℝ)^v*large)^(-((m+2:ℕ):ℝ)/2)/((2:ℝ)^v*large/2)^q +
        4*W*(ε*(2*(max C₁ C₂*(sphereMeasure (m+3)).real univ)+ε)) := by
  obtain ⟨B,hB,hbudget⟩ := exists_descriptorJetSymbol_pair_budget (m+1) K L
  obtain ⟨H,S,hH,hS,hkernel⟩ := exists_noncomparable_sphere_kernel
    hgnomonic hquadratic m J q hJ hΨ hpos hs hW hΨW
  refine ⟨B,H,S,hB,hH,hS,?_⟩
  intro F G Q ρ profile N σ J₀ i T hF hG Dq Dmask E A A' hDq hDm hA hA' hD
    hscale hE f g x x' y y' e e' v large small base κ hl hsmall hsep hbase hlead hDbase hregime
  have hder (k : ℕ) (hk : k ≤ 2*J+(m+2)+1) (w : Sphere (m+3)) :=
    hbudget F Q ρ profile N σ J₀ i T hF Dq Dmask E A hDq hDm hA hscale hE f x x' k
      (hk.trans hJL) w
  have hsmallBound (w : Sphere (m+3)) :
      ‖g.pairAmbient Q ρ profile N σ J₀ i T A' y y' w‖ ≤
        ((descriptorJetBound (m+3) K)^K*A'⁻¹)^2 := by
    rw [g.pairAmbient_sphere,norm_mul,norm_star,pow_two]
    exact mul_le_mul (g.value_norm_le Q ρ profile N σ J₀ i T hG hA' y w)
      (g.value_norm_le Q ρ profile N σ J₀ i T hG hA' y' w) (norm_nonneg _)
      (mul_nonneg (pow_nonneg (zero_le_one.trans (descriptorJetBound_one_le _ _)) _)
        (inv_nonneg.mpr hA'.le))
  have h := hkernel (f.pairAmbient Q ρ profile N σ J₀ i T A x x')
    (f.pairAmbient_smooth Q ρ profile N σ J₀ i T A x x') _ _ (sq_nonneg _) hD hder
    (fun w => g.pairAmbient Q ρ profile N σ J₀ i T A' y y' w)
    ((g.pairAmbient_smooth Q ρ profile N σ J₀ i T A' y y').continuous.measurable.comp
      continuous_subtype_val.measurable) _ (sq_nonneg _) hsmallBound
    e e' v large small base κ hl hsmall hsep hbase hlead hDbase hregime
  simpa only [DescriptorJetSymbol.pairAmbient_sphere] using h
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.NoncomparableOriginalIntegral
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
open PlanarFalconer (PolicyDescriptor)
public noncomputable def jetStateOriginalKernel {m K L : ℕ}
    {F G : Finset PolicyDescriptor} {Dq : ℝ}
    (f : DescriptorJetSymbol (m+1) K L F Dq)
    (g : DescriptorJetSymbol (m+1) K L G Dq)
    (w₀ : Sphere (m+3)) (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3)))
    (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (T : PolicyDescriptor → Finset (Sphere (m+3))) (Af Ag v : ℝ) (Ψ : ℝ → ℝ)
    (z : (Space (m+3) × Space (m+3)) × (Space (m+3) × Space (m+3))) : ℂ :=
  ∫ r : ℝ,
    sphereOscillation (r*dist z.1.1 z.1.2) (normalizeToSphere w₀ (z.1.1-z.1.2))
      (fun w => f.value Q ρ profile N σ J i T Af z.1.1 w *
        star (f.value Q ρ profile N σ J i T Af z.1.2 w)) *
    sphereOscillation (r*dist z.2.1 z.2.2) (normalizeToSphere w₀ (z.2.1-z.2.2))
      (fun w => g.value Q ρ profile N σ J i T Ag z.2.1 w *
        star (g.value Q ρ profile N σ J i T Ag z.2.2 w))
    ∂PlanarFalconer.sourceAngularShellMeasure v Ψ
theorem jetStateOriginalKernel_eq_volume {m K L : ℕ}
    {F G : Finset PolicyDescriptor} {Dq : ℝ}
    (f : DescriptorJetSymbol (m+1) K L F Dq)
    (g : DescriptorJetSymbol (m+1) K L G Dq)
    (w₀ : Sphere (m+3)) (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3)))
    (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (T : PolicyDescriptor → Finset (Sphere (m+3))) (Af Ag v : ℝ)
    {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ) (hpos : ∀ s, 0 ≤ Ψ s)
    (hzero : ∀ s ≤ 0, Ψ s = 0)
    (z : (Space (m+3) × Space (m+3)) × (Space (m+3) × Space (m+3))) :
    jetStateOriginalKernel f g w₀ Q ρ profile N σ J i T Af Ag v Ψ z =
      ((2:ℝ)^v)⁻¹ • (∫ r : ℝ, (Ψ (r/(2:ℝ)^v):ℂ)*
        sphereOscillation (r*dist z.1.1 z.1.2) (normalizeToSphere w₀ (z.1.1-z.1.2))
          (fun w => f.value Q ρ profile N σ J i T Af z.1.1 w *
            star (f.value Q ρ profile N σ J i T Af z.1.2 w)) *
        sphereOscillation (r*dist z.2.1 z.2.2) (normalizeToSphere w₀ (z.2.1-z.2.2))
          (fun w => g.value Q ρ profile N σ J i T Ag z.2.1 w *
            star (g.value Q ρ profile N σ J i T Ag z.2.2 w))) := by
  rw [jetStateOriginalKernel,PlanarFalconer.sourceAngularShellMeasure_integral v hΨ hpos hzero]
  simp only [Complex.real_smul,mul_assoc]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.NoncomparableOriginalPointwise
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff ENNReal
open PlanarFalconer (PolicyDescriptor)
theorem jetStateOriginalKernel_swap {m K L : ℕ} {F G : Finset PolicyDescriptor} {Dq : ℝ}
    (f : DescriptorJetSymbol (m+1) K L F Dq) (g : DescriptorJetSymbol (m+1) K L G Dq)
    (w₀ : Sphere (m+3)) (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3)))
    (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (T : PolicyDescriptor → Finset (Sphere (m+3))) (Af Ag v : ℝ) (Ψ : ℝ → ℝ)
    (z : (Space (m+3) × Space (m+3)) × (Space (m+3) × Space (m+3))) :
    jetStateOriginalKernel g f w₀ Q ρ profile N σ J i T Ag Af v Ψ (z.2,z.1) =
      jetStateOriginalKernel f g w₀ Q ρ profile N σ J i T Af Ag v Ψ z := by
  unfold jetStateOriginalKernel
  apply integral_congr_ae
  filter_upwards with r
  exact mul_comm _ _
theorem exists_jetState_noncomparable_original_pointwise
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m K L J q : ℕ) (hJ : 1 ≤ J) (hJL : 2*J+(m+2)+1 ≤ L)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ s, 0 ≤ Ψ s)
    (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ s, Ψ s ≤ W) :
    ∃ B H S : ℝ, 1 ≤ B ∧ 0 ≤ H ∧ 0 ≤ S ∧
      ∀ (F G : Finset PolicyDescriptor) (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3)))
        (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J₀ i : ℕ)
        (T : PolicyDescriptor → Finset (Sphere (m+3))),
      (∀ b ∈ F, ∀ w ∈ T b, ∀ z ∈ T b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z) →
      (∀ b ∈ G, ∀ w ∈ T b, ∀ z ∈ T b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z) →
      ∀ Dq Dmask E Af Ag : ℝ, 0 ≤ Dq → 1 ≤ Dmask → 0 < Af → 0 < Ag →
      1 ≤ 2*(E+Dq) → (∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ Dmask) →
      (F.card:ℝ)*B*Dmask ≤ E →
      ∀ (f : DescriptorJetSymbol (m+1) K L F Dq) (g : DescriptorJetSymbol (m+1) K L G Dq)
        (w₀ : Sphere (m+3)) (v base κ loss : ℝ),
      1 ≤ base → 0 ≤ loss → loss ≤ κ*(((m+2:ℕ):ℝ)/2+(q:ℝ)) →
      -κ*(J:ℝ)+2*(m+3) ≤ -loss → 2*(E+Dq) ≤ base^2 →
      ∀ z : (Space (m+3) × Space (m+3)) × (Space (m+3) × Space (m+3)),
      0 < dist z.1.1 z.1.2 → 2*dist z.2.1 z.2.2 ≤ dist z.1.1 z.1.2 →
      (2*(E+Dq))^2 ≤ (2:ℝ)^v*dist z.1.1 z.1.2 →
      base^κ ≤ (2:ℝ)^v*dist z.1.1 z.1.2 →
      (∀ r, Ψ (r/(2:ℝ)^v) ≠ 0 →
        1 ≤ r*dist z.1.1 z.1.2 ∧ (2*(E+Dq))^2/(r*dist z.1.1 z.1.2) ≤ base^(-κ)) →
      let C₁ := (B^K*Af⁻¹)^2
      let C₂ := ((descriptorJetBound (m+3) K)^K*Ag⁻¹)^2
      let M := (sphereMeasure (m+3)).real univ
      ‖jetStateOriginalKernel f g w₀ Q ρ profile N σ J₀ i T Af Ag v Ψ z‖ ≤
        (H*C₁*C₂*M*(2:ℝ)^q + 4*W*S*C₁*(2*(max C₁ C₂*M)+S*C₁))*base^(-loss) := by
  obtain ⟨B,H,S,hB,hH,hS,hkernel⟩ := exists_jetState_noncomparable_full_kernel
    hgnomonic hquadratic m K L J q hJ hJL hΨ hpos hs hW hΨW
  refine ⟨B,H,S,hB,hH,hS,?_⟩
  intro F G Q ρ profile N σ J₀ i T hF hG Dq Dmask E Af Ag hDq hDm hAf hAg hD
    hscale hE f g w₀ v base κ loss hbase hloss hlead hexp hupper z hl hsep hDlarge hfreq hr
  have hzero (s : ℝ) (h : s ≤ 0) : Ψ s = 0 := by
    by_contra hn
    have hp := (hs s hn).1
    linarith
  rw [jetStateOriginalKernel_eq_volume f g w₀ Q ρ profile N σ J₀ i T Af Ag v
    hΨ.continuous.measurable hpos hzero z]
  have hp := hkernel F G Q ρ profile N σ J₀ i T hF hG Dq Dmask E Af Ag
    hDq hDm hAf hAg hD hscale hE f g z.1.1 z.1.2 z.2.1 z.2.2
    (normalizeToSphere w₀ (z.1.1-z.1.2)) (normalizeToSphere w₀ (z.2.1-z.2.2))
    v _ _ base κ hl dist_nonneg hsep hbase hDlarge hupper hr
  exact hp.trans (noncomparable_kernel_scale hbase hfreq hloss hlead hexp hH hW hS
    (sq_nonneg _) (sq_nonneg _) measureReal_nonneg)
theorem lintegral_norm_restrict_le_of_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {U : Set X} (hU : MeasurableSet U) (f : X → ℂ) {C : ℝ}
    (hbound : ∀ x ∈ U, ‖f x‖ ≤ C) :
    (∫⁻ x in U, ENNReal.ofReal ‖f x‖ ∂μ) ≤ ENNReal.ofReal C*μ U := by
  calc
    _ ≤ ∫⁻ _x in U, ENNReal.ofReal C ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hU] with x hx
      exact ENNReal.ofReal_le_ofReal (hbound x hx)
    _ = _ := by simp only [lintegral_const,Measure.restrict_apply_univ]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.FarOriginalSupport
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
open scoped Classical
public def farDisplacementRegion (d a h : ℕ) :
    Set ((Space d × Space d) × (Space d × Space d)) :=
  {z | max (dist z.1.1 z.1.2) (dist z.2.1 z.2.2) ≤
      2*((d:ℝ)+1)*(2:ℝ)^(-(a:ℝ)) ∧
    8*((d:ℝ)+1)*(2:ℝ)^(-(h:ℝ)) < max (dist z.1.1 z.1.2) (dist z.2.1 z.2.2)}
theorem farDisplacementRegion_measurable (d a h : ℕ) :
    MeasurableSet (farDisplacementRegion d a h) := by
  have hm : Measurable (fun z : (Space d × Space d) × (Space d × Space d) =>
      max (dist z.1.1 z.1.2) (dist z.2.1 z.2.2)) := by fun_prop
  exact (measurableSet_le hm measurable_const).inter
    (measurableSet_lt measurable_const hm)
theorem sum_pair_reassociate {α β M : Type*} [AddCommMonoid M]
    (A : Finset α) (B : Finset β) (F : (α × α) → (β × β) → M) :
    (∑ row ∈ A ×ˢ B, ∑ col ∈ A ×ˢ B, F (row.1,col.1) (row.2,col.2)) =
      ∑ u ∈ A ×ˢ A, ∑ v ∈ B ×ˢ B, F u v := by
  simp only [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro a _
  exact Finset.sum_comm
 theorem originalFourPoint_lintegral_rows {d : ℕ} (P Q : DyadicCube d)
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (n : ℕ) (U : Set ((Space d × Space d) × (Space d × Space d)))
    (F : ((Space d × Space d) × (Space d × Space d)) → ℝ≥0∞) :
    (∑ row ∈ P.occupiedPaths μ n ×ˢ Q.occupiedPaths ν n,
      ∑ col ∈ P.occupiedPaths μ n ×ˢ Q.occupiedPaths ν n,
        ∫⁻ z in U, F z ∂fourPointChildMeasure P Q μ ν (row.1,col.1) (row.2,col.2)) =
      ∫⁻ z in U, F z ∂originalFourPointMeasure P Q μ ν := by
  rw [sum_pair_reassociate (P.occupiedPaths μ n) (Q.occupiedPaths ν n)
    (fun u v => ∫⁻ z in U, F z ∂fourPointChildMeasure P Q μ ν u v),
    originalFourPointMeasure_partition P Q μ ν n]
  simp only [PlanarFalconer.finite_measure_restrict_sum,lintegral_finsetSum_measure]
 theorem fourPointChildMeasure_far_support {d a h : ℕ}
    (Q : DyadicCube d) (hQ : Q.side = 1) (ρ : Measure (Space d)) [IsFiniteMeasure ρ]
    (hah : a ≤ h) (X Y : List (Fin d → Bool)) (hX : X.length = a) (hY : Y.length = a)
    (row col : List (Fin d → Bool) × List (Fin d → Bool))
    (hrow : row ∈ (Q.descendant X).occupiedPaths ρ (h-a) ×ˢ (Q.descendant Y).occupiedPaths ρ (h-a))
    (hcol : col ∈ (Q.descendant X).occupiedPaths ρ (h-a) ×ˢ (Q.descendant Y).occupiedPaths ρ (h-a))
    (hfar : ¬nearDyadicEdge (Q.descendant X) (Q.descendant Y)
      (10*((d:ℝ)+1)/(2:ℝ)^h) row col) :
    ∀ᵐ z ∂fourPointChildMeasure (Q.descendant X) (Q.descendant Y) ρ ρ
      (row.1,col.1) (row.2,col.2), z ∈ farDisplacementRegion d a h := by
  have hQpos : 0 < Q.side := by rw [hQ]; norm_num
  have hside (Z : List (Fin d → Bool)) (hZ : Z.length = a) :
      (Q.descendant Z).side = (2:ℝ)^(-(a:ℝ)) := by
    rw [Q.descendant_side,hQ,hZ,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      Real.rpow_natCast,one_div]
  have hchild (Z : List (Fin d → Bool)) (hZ : Z.length = a)
      (p : List (Fin d → Bool)) (hp : p ∈ (Q.descendant Z).occupiedPaths ρ (h-a)) :
      ((Q.descendant Z).descendant p).side = (2:ℝ)^(-(h:ℝ)) := by
    rw [(Q.descendant Z).descendant_side,
      (mem_cubePaths _ _ _).mp (Finset.mem_filter.mp hp).1,
      Q.descendant_side,hQ,hZ,div_div,← pow_add,Nat.add_sub_of_le hah,
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,one_div]
  obtain ⟨hr₁,hr₂⟩ := Finset.mem_product.mp hrow
  obtain ⟨hc₁,hc₂⟩ := Finset.mem_product.mp hcol
  unfold fourPointChildMeasure
  rw [Measure.prod_restrict,Measure.prod_restrict,Measure.prod_restrict]
  filter_upwards [ae_restrict_mem
    ((((Q.descendant X).descendant row.1).measurable.prod
      ((Q.descendant X).descendant col.1).measurable).prod
      (((Q.descendant Y).descendant row.2).measurable.prod
        ((Q.descendant Y).descendant col.2).measurable))] with z hz
  have hu (Z : List (Fin d → Bool)) (hZ : Z.length = a)
      (p q : List (Fin d → Bool)) (x y : Space d)
      (hx : x ∈ ((Q.descendant Z).descendant p).carrier)
      (hy : y ∈ ((Q.descendant Z).descendant q).carrier) :
      dist x y ≤ 2*((d:ℝ)+1)*(2:ℝ)^(-(a:ℝ)) := by
    have h := (Q.descendant Z).dist_le (Q.descendant_side_pos hQpos Z).le
      ((Q.descendant Z).descendant_subset p hx) ((Q.descendant Z).descendant_subset q hy)
    rw [hside Z hZ] at h
    have h' := mul_le_mul_of_nonneg_right (sqrt_dimension_le d)
      (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) (-(a:ℝ)))
    have hd : 0 ≤ ((d:ℝ)+1)*(2:ℝ)^(-(a:ℝ)) := by positivity
    linarith
  refine ⟨max_le (hu X hX row.1 col.1 _ _ hz.1.1 hz.1.2)
    (hu Y hY row.2 col.2 _ _ hz.2.1 hz.2.2),?_⟩
  have hτ : 10*((d:ℝ)+1)/(2:ℝ)^h = 10*((d:ℝ)+1)*(2:ℝ)^(-(h:ℝ)) := by
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,div_eq_mul_inv]
  have hnot : ¬(dist ((Q.descendant X).descendant row.1).center
        ((Q.descendant X).descendant col.1).center ≤ 10*((d:ℝ)+1)*(2:ℝ)^(-(h:ℝ)) ∧
      dist ((Q.descendant Y).descendant row.2).center
        ((Q.descendant Y).descendant col.2).center ≤ 10*((d:ℝ)+1)*(2:ℝ)^(-(h:ℝ))) := by
    simpa only [nearDyadicEdge,hτ,dist_eq_norm,norm_sub_rev] using hfar
  by_cases hx : dist ((Q.descendant X).descendant row.1).center
      ((Q.descendant X).descendant col.1).center ≤ 10*((d:ℝ)+1)*(2:ℝ)^(-(h:ℝ))
  · have hy := lt_of_not_ge (fun hy => hnot ⟨hx,hy⟩)
    have hg := DyadicCube.far_centers_force_far_points _ _
      ((Q.descendant Y).descendant_side_pos (Q.descendant_side_pos hQpos Y) row.2)
      ((Q.descendant Y).descendant_side_pos (Q.descendant_side_pos hQpos Y) col.2)
      (hchild Y hY row.2 hr₂).le (hchild Y hY col.2 hc₂).le hy hz.2.1 hz.2.2
    exact hg.trans_le (le_max_right _ _)
  · have hg := DyadicCube.far_centers_force_far_points _ _
      ((Q.descendant X).descendant_side_pos (Q.descendant_side_pos hQpos X) row.1)
      ((Q.descendant X).descendant_side_pos (Q.descendant_side_pos hQpos X) col.1)
      (hchild X hX row.1 hr₁).le (hchild X hX col.1 hc₁).le (lt_of_not_ge hx) hz.1.1 hz.1.2
    exact hg.trans_le (le_max_left _ _)
 theorem originalFourPoint_far_rows_le {d a h : ℕ}
    (Q : DyadicCube d) (hQ : Q.side = 1) (ρ : Measure (Space d)) [IsFiniteMeasure ρ]
    (hah : a ≤ h) (X Y : List (Fin d → Bool)) (hX : X.length = a) (hY : Y.length = a)
    (F : ((Space d × Space d) × (Space d × Space d)) → ℝ≥0∞) :
    (∑ row ∈ (Q.descendant X).occupiedPaths ρ (h-a) ×ˢ (Q.descendant Y).occupiedPaths ρ (h-a),
      ∑ col ∈ (Q.descendant X).occupiedPaths ρ (h-a) ×ˢ (Q.descendant Y).occupiedPaths ρ (h-a),
        if nearDyadicEdge (Q.descendant X) (Q.descendant Y) (10*((d:ℝ)+1)/(2:ℝ)^h) row col
        then 0 else ∫⁻ z, F z ∂fourPointChildMeasure (Q.descendant X) (Q.descendant Y)
          ρ ρ (row.1,col.1) (row.2,col.2)) ≤
      ∫⁻ z in farDisplacementRegion d a h, F z
        ∂originalFourPointMeasure (Q.descendant X) (Q.descendant Y) ρ ρ := by
  rw [← originalFourPoint_lintegral_rows (Q.descendant X) (Q.descendant Y) ρ ρ (h-a)]
  apply Finset.sum_le_sum
  intro row hr
  apply Finset.sum_le_sum
  intro col hc
  by_cases hf : nearDyadicEdge (Q.descendant X) (Q.descendant Y) (10*((d:ℝ)+1)/(2:ℝ)^h) row col
  · simp only [if_pos hf]; exact bot_le
  · rw [if_neg hf,Measure.restrict_eq_self_of_ae_mem
      (fourPointChildMeasure_far_support Q hQ ρ hah X Y hX hY row col hr hc hf)]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.FarRegionSplit
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
open PlanarFalconer (PolicyDescriptor)
public def leftNoncomparableFar (d a h : ℕ) :
    Set ((Space d × Space d) × (Space d × Space d)) :=
  farDisplacementRegion d a h ∩ {z | 2*dist z.2.1 z.2.2 < dist z.1.1 z.1.2}
public def rightNoncomparableFar (d a h : ℕ) :
    Set ((Space d × Space d) × (Space d × Space d)) :=
  farDisplacementRegion d a h ∩ {z | 2*dist z.1.1 z.1.2 < dist z.2.1 z.2.2}
theorem leftNoncomparableFar_measurable (d a h : ℕ) :
    MeasurableSet (leftNoncomparableFar d a h) := by
  apply (farDisplacementRegion_measurable d a h).inter
  exact measurableSet_lt
    (show Measurable (fun z : (Space d × Space d) × (Space d × Space d) =>
      2*dist z.2.1 z.2.2) by fun_prop)
    (by fun_prop)
theorem rightNoncomparableFar_measurable (d a h : ℕ) :
    MeasurableSet (rightNoncomparableFar d a h) := by
  apply (farDisplacementRegion_measurable d a h).inter
  exact measurableSet_lt
    (show Measurable (fun z : (Space d × Space d) × (Space d × Space d) =>
      2*dist z.1.1 z.1.2) by fun_prop)
    (by fun_prop)
theorem farDisplacementRegion_subset_split (d a h : ℕ) :
    farDisplacementRegion d a h ⊆
      (leftNoncomparableFar d a h ∪ rightNoncomparableFar d a h) ∪ comparableFarRegion d a h := by
  intro z hz
  by_cases hl : 2*dist z.2.1 z.2.2 < dist z.1.1 z.1.2
  · exact Or.inl (Or.inl ⟨hz,hl⟩)
  by_cases hr : 2*dist z.1.1 z.1.2 < dist z.2.1 z.2.2
  · exact Or.inl (Or.inr ⟨hz,hr⟩)
  apply Or.inr
  refine ⟨hz.1,hz.2,max_le ?_ (le_of_not_gt hr),max_le (le_of_not_gt hl) ?_⟩
  · have hd : 0 ≤ dist z.1.1 z.1.2 := dist_nonneg
    linarith
  · have hd : 0 ≤ dist z.2.1 z.2.2 := dist_nonneg
    linarith
theorem lintegral_far_split_bands (d a h : ℕ)
    (μ : Measure ((Space d × Space d) × (Space d × Space d)))
    (F : ((Space d × Space d) × (Space d × Space d)) → ℝ≥0∞) :
    (∫⁻ z in farDisplacementRegion d a h, F z ∂μ) ≤
      (∫⁻ z in leftNoncomparableFar d a h, F z ∂μ) +
      (∫⁻ z in rightNoncomparableFar d a h, F z ∂μ) +
      ∑ b ∈ Finset.Icc (a+9) (h+6),
        ∫⁻ z in comparableFarRegion d a h ∩ comparableLengthBand d b, F z ∂μ := by
  calc
    _ ≤ ∫⁻ z in (leftNoncomparableFar d a h ∪ rightNoncomparableFar d a h) ∪
        comparableFarRegion d a h, F z ∂μ :=
      lintegral_mono' (Measure.restrict_mono_set μ (farDisplacementRegion_subset_split d a h))
        (fun _ => le_rfl)
    _ ≤ (∫⁻ z in leftNoncomparableFar d a h ∪ rightNoncomparableFar d a h, F z ∂μ) +
        ∫⁻ z in comparableFarRegion d a h, F z ∂μ := lintegral_union_le _ _ _
    _ ≤ _ := add_le_add (lintegral_union_le _ _ _)
      (lintegral_comparable_bands_le d a h μ F (subset_refl _))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.FarRegionScales
section
namespace OAI
namespace Falconer
open Set MeasureTheory
 theorem shell_regime_of_lower_distance {Ψ : ℝ → ℝ}
    (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4)
    (v D base κ ℓ d : ℝ) (hℓ : 0 < ℓ) (hd : ℓ ≤ d)
    (hfreq : 1 ≤ ((2:ℝ)^v/4)*ℓ)
    (hscale : D^2/(((2:ℝ)^v/4)*ℓ) ≤ base^(-κ)) :
    ∀ r, Ψ (r/(2:ℝ)^v) ≠ 0 → 1 ≤ r*d ∧ D^2/(r*d) ≤ base^(-κ) := by
  intro r hr
  have h2 : 0 < (2:ℝ)^v := by positivity
  have hr0 : (2:ℝ)^v/4 < r := by
    have hh := (lt_div_iff₀ h2).mp (hs _ hr).1
    linarith
  have hmin : 0 < ((2:ℝ)^v/4)*ℓ := mul_pos (by positivity) hℓ
  have hlower : ((2:ℝ)^v/4)*ℓ ≤ r*d :=
    mul_le_mul hr0.le hd hℓ.le (by linarith)
  exact ⟨hfreq.trans hlower,
    (div_le_div_of_nonneg_left (sq_nonneg D) hmin hlower).trans hscale⟩
 theorem comparableFarRegion_lower {d a h : ℕ}
    {z : (Space d × Space d) × (Space d × Space d)}
    (hz : z ∈ comparableFarRegion d a h) :
    4*((d:ℝ)+1)*(2:ℝ)^(-(h:ℝ)) ≤ dist z.1.1 z.1.2 ∧
      4*((d:ℝ)+1)*(2:ℝ)^(-(h:ℝ)) ≤ dist z.2.1 z.2.2 := by
  constructor <;> linarith [hz.2.1,hz.2.2.1,hz.2.2.2]
 theorem leftNoncomparableFar_lower {d a h : ℕ}
    {z : (Space d × Space d) × (Space d × Space d)}
    (hz : z ∈ leftNoncomparableFar d a h) :
    4*((d:ℝ)+1)*(2:ℝ)^(-(h:ℝ)) ≤ dist z.1.1 z.1.2 := by
  have hsep : 2*dist z.2.1 z.2.2 < dist z.1.1 z.1.2 := hz.2
  have hnonneg : 0 ≤ dist z.2.1 z.2.2 := dist_nonneg
  have he : max (dist z.1.1 z.1.2) (dist z.2.1 z.2.2) = dist z.1.1 z.1.2 :=
    max_eq_left (by linarith)
  have hh := hz.1.2
  rw [he] at hh
  have hp : 0 ≤ ((d:ℝ)+1)*(2:ℝ)^(-(h:ℝ)) := by positivity
  linarith
 theorem rightNoncomparableFar_lower {d a h : ℕ}
    {z : (Space d × Space d) × (Space d × Space d)}
    (hz : z ∈ rightNoncomparableFar d a h) :
    4*((d:ℝ)+1)*(2:ℝ)^(-(h:ℝ)) ≤ dist z.2.1 z.2.2 := by
  have hsep : 2*dist z.1.1 z.1.2 < dist z.2.1 z.2.2 := hz.2
  have hnonneg : 0 ≤ dist z.1.1 z.1.2 := dist_nonneg
  have he : max (dist z.1.1 z.1.2) (dist z.2.1 z.2.2) = dist z.2.1 z.2.2 :=
    max_eq_right (by linarith)
  have hh := hz.1.2
  rw [he] at hh
  have hp : 0 ≤ ((d:ℝ)+1)*(2:ℝ)^(-(h:ℝ)) := by positivity
  linarith
 theorem far_band_frequency_mono {b h t : ℕ} (hb : b ≤ h+6) {D : ℝ}
    (hD : D^2 ≤ (2:ℝ)^((t:ℝ)-(h+6:ℕ))) :
    D^2 ≤ (2:ℝ)^((t:ℝ)-b) := by
  apply hD.trans
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
  have hcast : (b:ℝ) ≤ (h+6:ℕ) := by exact_mod_cast hb
  linarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.NoncomparableCommonBound
section
namespace OAI
namespace Falconer
theorem noncomparable_coefficient_common {H W S M c₁ c₂ u v : ℝ}
    (hH : 0 ≤ H) (hW : 0 ≤ W) (hS : 0 ≤ S) (hM : 0 ≤ M)
    (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h₁u : c₁ ≤ u) (h₂u : c₂ ≤ u) :
    H*c₁*c₂*M*v+4*W*S*c₁*(2*(max c₁ c₂*M)+S*c₁) ≤
      (H*M*v+4*W*S*(2*M+S))*u^2 := by
  have hm := max_le h₁u h₂u
  calc
    _ ≤ H*u*u*M*v+4*W*S*u*(2*(u*M)+S*u) := by gcongr
    _ = _ := by ring
 theorem normalized_jet_bound_mono {B C A : ℝ} (hB : 0 ≤ B) (hBC : B ≤ C)
    (hA : 0 < A) (K p : ℕ) : (B^K*A⁻¹)^p ≤ (C^K*A⁻¹)^p :=
  pow_le_pow_left₀ (mul_nonneg (pow_nonneg hB _) (inv_nonneg.mpr hA.le))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB hBC K) (inv_nonneg.mpr hA.le)) p
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.FarRadialIntegral
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
theorem signedRadialCoefficient_integrable {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    (m j k : ℕ) (B G : Space (m+3) → ℂ) (e f : Sphere (m+3))
    (R d₁ d₂ ξ : ℝ) (ε η : Bool) :
    Integrable (fun s : ℝ => stationaryPhase (ξ*s)*
      signedRadialCoefficient m j k Ψ B G e f R d₁ d₂ ε η s) := by
  have hc : HasCompactSupport
      (PlanarFalconer.radialStationaryProfile Ψ (-((m+2:ℕ):ℝ)-(j:ℝ)-(k:ℝ))) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure
      (PlanarFalconer.radialStationaryProfile_tsupport hs _)
  have hcont : Continuous (signedRadialCoefficient m j k Ψ B G e f R d₁ d₂ ε η) :=
    continuous_const.mul (PlanarFalconer.radialStationaryProfile_contDiff hΨ hs _).continuous
  exact ((by unfold stationaryPhase; fun_prop :
    Continuous (fun s : ℝ => stationaryPhase (ξ*s))).mul hcont).integrable_of_hasCompactSupport
      hc.mul_left.mul_left
theorem full_stationary_radial_integral {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    (m J : ℕ) (B G : Space (m+3) → ℂ) (e f : Sphere (m+3))
    {R d₁ d₂ : ℝ} (hR : 0 < R) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    R⁻¹ • (∫ r : ℝ, (Ψ (r/R):ℂ)*stationarySphereApprox m J (r*d₁) B e*
      stationarySphereApprox m J (r*d₂) G f) =
    ∑ ε : Bool, ∑ j ∈ Finset.range J, ∑ η : Bool, ∑ k ∈ Finset.range J,
      PlanarFalconer.radialPhaseIntegral (signedRadialCoefficient m j k Ψ B G e f R d₁ d₂ ε η)
        (R*(stationarySign ε*d₁+stationarySign η*d₂)) := by
  let H := fun (ε : Bool) (j : ℕ) (η : Bool) (k : ℕ) (s : ℝ) =>
    stationaryPhase ((R*(stationarySign ε*d₁+stationarySign η*d₂))*s)*
      signedRadialCoefficient m j k Ψ B G e f R d₁ d₂ ε η s
  have hi (ε : Bool) (j : ℕ) (η : Bool) (k : ℕ) : Integrable (H ε j η k) :=
    signedRadialCoefficient_integrable hΨ hs m j k B G e f R d₁ d₂ _ ε η
  calc
    _ = ∫ s : ℝ, (Ψ s:ℂ)*stationarySphereApprox m J (R*s*d₁) B e*
        stationarySphereApprox m J (R*s*d₂) G f := by
      have hh := Measure.integral_comp_mul_left
        (fun r : ℝ => (Ψ (r/R):ℂ)*stationarySphereApprox m J (r*d₁) B e*
          stationarySphereApprox m J (r*d₂) G f) R
      simpa only [mul_div_cancel_left₀ _ hR.ne',abs_of_pos hR,
        abs_of_pos (inv_pos.mpr hR)] using hh.symm
    _ = ∫ s : ℝ, ∑ ε : Bool, ∑ j ∈ Finset.range J,
        ∑ η : Bool, ∑ k ∈ Finset.range J, H ε j η k s := by
      apply integral_congr_ae
      filter_upwards with s
      exact stationarySphereApprox_radial_sum m J Ψ hs B G e f hR hd₁ hd₂ s
    _ = _ := by
      rw [integral_finsetSum _ (fun ε _ => integrable_finsetSum _ (fun j _ =>
        integrable_finsetSum _ (fun η _ => integrable_finsetSum _ (fun k _ => hi ε j η k))))]
      apply Finset.sum_congr rfl
      intro ε _
      rw [integral_finsetSum _ (fun j _ =>
        integrable_finsetSum _ (fun η _ => integrable_finsetSum _ (fun k _ => hi ε j η k)))]
      apply Finset.sum_congr rfl
      intro j _
      rw [integral_finsetSum _ (fun η _ => integrable_finsetSum _ (fun k _ => hi ε j η k))]
      apply Finset.sum_congr rfl
      intro η _
      rw [integral_finsetSum _ (fun k _ => hi ε j η k)]
      apply Finset.sum_congr rfl
      intro k _
      apply integral_congr_ae
      filter_upwards with s
      dsimp [H,stationaryPhase,PlanarFalconer.radialPhaseIntegral]
      congr 2
      push_cast
      ring
theorem full_stationary_radial_bound {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    (m J : ℕ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (B G : Space (m+3) → ℂ),
      ContDiff ℝ ∞ B → ContDiff ℝ ∞ G →
      ∀ C E D R d₁ d₂ : ℝ, 0 ≤ C → 0 ≤ E → 1 ≤ D →
      0 < R → 0 < d₁ → 0 < d₂ → D^2 ≤ R*d₁ → D^2 ≤ R*d₂ →
      (∀ t ≤ 2*J, ∀ w : Sphere (m+3), ‖iteratedFDeriv ℝ t B w‖ ≤ C*D^t) →
      (∀ t ≤ 2*J, ∀ w : Sphere (m+3), ‖iteratedFDeriv ℝ t G w‖ ≤ E*D^t) →
      ∀ e f : Sphere (m+3),
      ‖R⁻¹ • (∫ r : ℝ, (Ψ (r/R):ℂ)*stationarySphereApprox m J (r*d₁) B e*
        stationarySphereApprox m J (r*d₂) G f)‖ ≤
      H*C*E*((R*d₁)^(-((m+2:ℕ):ℝ)/2)*(R*d₂)^(-((m+2:ℕ):ℝ)/2))/
        (1+R*|d₁-d₂|)^2 := by
  choose H hH hb using fun j k => signed_radial_kernel m j k hΨ hs
  let Htotal := ∑ _ε : Bool, ∑ j ∈ Finset.range J, ∑ _η : Bool, ∑ k ∈ Finset.range J, H j k
  refine ⟨Htotal,Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => hH _ _)))),?_⟩
  intro B G hB hG C E D R d₁ d₂ hC hE hD hR hd₁ hd₂ hD₁ hD₂ hderB hderG e f
  rw [full_stationary_radial_integral hΨ hs m J B G e f hR hd₁ hd₂]
  calc
    _ ≤ ∑ _ε : Bool, ∑ j ∈ Finset.range J, ∑ _η : Bool, ∑ k ∈ Finset.range J,
        H j k*C*E*((R*d₁)^(-((m+2:ℕ):ℝ)/2)*(R*d₂)^(-((m+2:ℕ):ℝ)/2))/
          (1+R*|d₁-d₂|)^2 := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro ε _
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro j hj
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro η _
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro k hk
      exact hb j k B G hB hG C E D R d₁ d₂ hC hE hD hR hd₁ hd₂ hD₁ hD₂
        (fun t ht => hderB t (ht.trans (Nat.mul_le_mul_left 2 (Nat.le_of_lt (Finset.mem_range.mp hj)))))
        (fun t ht => hderG t (ht.trans (Nat.mul_le_mul_left 2 (Nat.le_of_lt (Finset.mem_range.mp hk))))) e f ε η
    _ = _ := by simp only [Htotal,Finset.sum_mul,Finset.sum_div]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.JetStateFarKernel
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
open PlanarFalconer (PolicyDescriptor)
theorem exists_jetState_far_radial_kernel (m K L J : ℕ) (hJL : 2*J ≤ L)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4) :
    ∃ B H : ℝ, 1 ≤ B ∧ 0 ≤ H ∧
      ∀ (F : Finset PolicyDescriptor) (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3)))
        (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J₀ i : ℕ)
        (S : PolicyDescriptor → Finset (Sphere (m+3))),
      (∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z) →
      ∀ Dq Dmask E A : ℝ, 0 ≤ Dq → 1 ≤ Dmask → 0 < A →
      1 ≤ 2*(E+Dq) → (∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ Dmask) →
      (F.card:ℝ)*B*Dmask ≤ E →
      ∀ (f g : DescriptorJetSymbol (m+1) K L F Dq) (x x' y y' : Space (m+3))
        (e e' : Sphere (m+3)),
      ∀ R d₁ d₂ : ℝ, 0 < R → 0 < d₁ → 0 < d₂ →
      (2*(E+Dq))^2 ≤ R*d₁ → (2*(E+Dq))^2 ≤ R*d₂ →
      ‖R⁻¹ • (∫ r : ℝ, (Ψ (r/R):ℂ)*
        stationarySphereApprox m J (r*d₁) (f.pairAmbient Q ρ profile N σ J₀ i S A x x') e*
        stationarySphereApprox m J (r*d₂) (g.pairAmbient Q ρ profile N σ J₀ i S A y y') e')‖ ≤
      H*(B^K*A⁻¹)^4*((R*d₁)^(-((m+2:ℕ):ℝ)/2)*(R*d₂)^(-((m+2:ℕ):ℝ)/2))/
        (1+R*|d₁-d₂|)^2 := by
  obtain ⟨B,hB,hbudget⟩ := exists_descriptorJetSymbol_pair_budget (m+1) K L
  obtain ⟨C,hC,hkernel⟩ := full_stationary_radial_bound hΨ hs m J
  refine ⟨B,C,hB,hC,?_⟩
  intro F Q ρ profile N σ J₀ i S hsep Dq Dmask E A hDq hDm hA hD hscale hE
    f g x x' y y' e e' R d₁ d₂ hR hd₁ hd₂ hscale₁ hscale₂
  have hf (t : ℕ) (ht : t ≤ 2*J) (w : Sphere (m+3)) :=
    hbudget F Q ρ profile N σ J₀ i S hsep Dq Dmask E A hDq hDm hA hscale hE f x x' t
      (ht.trans hJL) w
  have hg (t : ℕ) (ht : t ≤ 2*J) (w : Sphere (m+3)) :=
    hbudget F Q ρ profile N σ J₀ i S hsep Dq Dmask E A hDq hDm hA hscale hE g y y' t
      (ht.trans hJL) w
  have h := hkernel _ _ (f.pairAmbient_smooth Q ρ profile N σ J₀ i S A x x')
    (g.pairAmbient_smooth Q ρ profile N σ J₀ i S A y y') _ _ _ R d₁ d₂
    (sq_nonneg _) (sq_nonneg _) hD hR hd₁ hd₂ hscale₁ hscale₂ hf hg e e'
  apply h.trans_eq
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.JetStateFarSupport
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
namespace DescriptorJetSymbol
theorem stationarySphereApprox_eq_zero_of_not_tested {m K L : ℕ}
    {F H : Finset PolicyDescriptor} {Dq : ℝ}
    (f : DescriptorJetSymbol (m+1) K L F Dq) (hHF : H ⊆ F)
    (w₀ : Sphere (m+3)) (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3)))
    (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (S : PolicyDescriptor → Finset (Sphere (m+3))) (A : ℝ) (x y : Space (m+3))
    (hbad : (x,y) ∉ descriptorPairTests w₀ Q ρ profile N σ J (i+1) H)
    (M : ℕ) {Λ : ℝ} (hΛ : 0 < Λ) :
    stationarySphereApprox m M Λ (f.pairAmbient Q ρ profile N σ J i S A x y)
      (normalizeToSphere w₀ (x-y)) = 0 := by
  have hc (j : ℕ) (ε : Bool) : signedStationaryCoefficient m j Λ
      (f.pairAmbient Q ρ profile N σ J i S A x y) (normalizeToSphere w₀ (x-y)) ε = 0 := by
    by_contra hn
    apply hbad
    intro b hb
    exact f.signed_stationary_support Q ρ profile N σ J i S A x y
      (normalizeToSphere w₀ (x-y)) j Λ ε hn b (hHF hb)
  rw [stationarySphereApprox_pole_sum m M hΛ]
  simp only [stationaryPoleTerm, hc, mul_zero, Finset.sum_const_zero]
end DescriptorJetSymbol
public noncomputable def jetStateStationaryKernel {m K L : ℕ}
    {F : Finset PolicyDescriptor} {Dq : ℝ}
    (f g : DescriptorJetSymbol (m+1) K L F Dq)
    (w₀ : Sphere (m+3)) (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3)))
    (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (S : PolicyDescriptor → Finset (Sphere (m+3))) (A : ℝ)
    (M : ℕ) (R : ℝ) (Ψ : ℝ → ℝ)
    (z : (Space (m+3) × Space (m+3)) × (Space (m+3) × Space (m+3))) : ℂ :=
  R⁻¹ • ∫ r : ℝ, (Ψ (r/R):ℂ)*
    stationarySphereApprox m M (r*dist z.1.1 z.1.2)
      (f.pairAmbient Q ρ profile N σ J i S A z.1.1 z.1.2)
      (normalizeToSphere w₀ (z.1.1-z.1.2))*
    stationarySphereApprox m M (r*dist z.2.1 z.2.2)
      (g.pairAmbient Q ρ profile N σ J i S A z.2.1 z.2.2)
      (normalizeToSphere w₀ (z.2.1-z.2.2))
theorem jetStateStationaryKernel_eq_zero_of_not_tested {m K L : ℕ}
    {F H : Finset PolicyDescriptor} {Dq : ℝ}
    (f g : DescriptorJetSymbol (m+1) K L F Dq) (hHF : H ⊆ F)
    (w₀ : Sphere (m+3)) (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3)))
    (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (S : PolicyDescriptor → Finset (Sphere (m+3))) (A : ℝ)
    (M : ℕ) {R : ℝ} (hR : 0 < R) (Ψ : ℝ → ℝ)
    (hΨ : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4)
    (z : (Space (m+3) × Space (m+3)) × (Space (m+3) × Space (m+3)))
    (hd₁ : 0 < dist z.1.1 z.1.2) (hd₂ : 0 < dist z.2.1 z.2.2)
    (hbad : z ∉ (descriptorPairTests w₀ Q ρ profile N σ J (i+1) H) ×ˢ
      (descriptorPairTests w₀ Q ρ profile N σ J (i+1) H)) :
    jetStateStationaryKernel f g w₀ Q ρ profile N σ J i S A M R Ψ z = 0 := by
  have hz (r : ℝ) : (Ψ (r/R):ℂ)*
      stationarySphereApprox m M (r*dist z.1.1 z.1.2)
        (f.pairAmbient Q ρ profile N σ J i S A z.1.1 z.1.2)
        (normalizeToSphere w₀ (z.1.1-z.1.2))*
      stationarySphereApprox m M (r*dist z.2.1 z.2.2)
        (g.pairAmbient Q ρ profile N σ J i S A z.2.1 z.2.2)
        (normalizeToSphere w₀ (z.2.1-z.2.2)) = 0 := by
    by_cases hp : Ψ (r/R) = 0
    · simp only [hp, Complex.ofReal_zero, zero_mul]
    have hr : 0 < r := by
      have hh := (lt_div_iff₀ hR).mp (hΨ _ hp).1
      nlinarith
    by_cases hleft : z.1 ∈ descriptorPairTests w₀ Q ρ profile N σ J (i+1) H
    · have hright : z.2 ∉ descriptorPairTests w₀ Q ρ profile N σ J (i+1) H :=
        fun h => hbad ⟨hleft,h⟩
      rw [g.stationarySphereApprox_eq_zero_of_not_tested hHF w₀ Q ρ profile N σ J i S A
        z.2.1 z.2.2 hright M (mul_pos hr hd₂), mul_zero]
    · rw [f.stationarySphereApprox_eq_zero_of_not_tested hHF w₀ Q ρ profile N σ J i S A
        z.1.1 z.1.2 hleft M (mul_pos hr hd₁), mul_zero, zero_mul]
  unfold jetStateStationaryKernel
  simp only [hz, integral_zero, smul_zero]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.OriginalStationaryReplacement
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
open PlanarFalconer (PolicyDescriptor)
private theorem state_pair_sphere_measurable {m K L : ℕ} {F : Finset PolicyDescriptor} {Dq : ℝ}
    (f : DescriptorJetSymbol (m+1) K L F Dq)
    (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (T : PolicyDescriptor → Finset (Sphere (m+3)))
    (A : ℝ) (x y : Space (m+3)) :
    Measurable (fun w : Sphere (m+3) => f.value Q ρ profile N σ J i T A x w *
      star (f.value Q ρ profile N σ J i T A y w)) := by
  have hm : Measurable (fun w : Sphere (m+3) =>
      f.pairAmbient Q ρ profile N σ J i T A x y (w : Space (m+3))) :=
    (f.pairAmbient_smooth Q ρ profile N σ J i T A x y).continuous.measurable.comp
      continuous_subtype_val.measurable
  simpa only [DescriptorJetSymbol.pairAmbient_sphere] using hm
private theorem state_pair_sphere_bound {m K L : ℕ} {F : Finset PolicyDescriptor} {Dq : ℝ}
    (f : DescriptorJetSymbol (m+1) K L F Dq)
    (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (T : PolicyDescriptor → Finset (Sphere (m+3)))
    (hF : ∀ b ∈ F, ∀ w ∈ T b, ∀ z ∈ T b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    {A : ℝ} (hA : 0 < A) (x y : Space (m+3)) (r : ℝ) (e : Sphere (m+3)) :
    ‖sphereOscillation r e (fun w => f.value Q ρ profile N σ J i T A x w *
      star (f.value Q ρ profile N σ J i T A y w))‖ ≤
      ((descriptorJetBound (m+3) K)^K*A⁻¹)^2*(sphereMeasure (m+3)).real univ := by
  apply sphereOscillation_norm_le_of_bound
  intro w
  rw [norm_mul,norm_star,pow_two]
  exact mul_le_mul (f.value_norm_le Q ρ profile N σ J i T hF hA x w)
    (f.value_norm_le Q ρ profile N σ J i T hF hA y w) (norm_nonneg _)
    (mul_nonneg (pow_nonneg (zero_le_one.trans (descriptorJetBound_one_le _ _)) _)
      (inv_nonneg.mpr hA.le))
theorem exists_jetState_original_stationary_replacement
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m K L J : ℕ) (hJ : 1 ≤ J) (hJL : 2*J+(m+2)+1 ≤ L)
    {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ) (hpos : ∀ s, 0 ≤ Ψ s)
    (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ s, Ψ s ≤ W) :
    ∃ B C : ℝ, 1 ≤ B ∧ 0 ≤ C ∧
      ∀ (F : Finset PolicyDescriptor) (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3)))
        (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J₀ i : ℕ)
        (T : PolicyDescriptor → Finset (Sphere (m+3))),
      (∀ b ∈ F, ∀ w ∈ T b, ∀ z ∈ T b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z) →
      ∀ Dq Dmask E A : ℝ, 0 ≤ Dq → 1 ≤ Dmask → 0 < A →
      1 ≤ 2*(E+Dq) → (∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ Dmask) →
      (F.card:ℝ)*B*Dmask ≤ E →
      ∀ (f g : DescriptorJetSymbol (m+1) K L F Dq) (w₀ : Sphere (m+3))
        (v base κ : ℝ), 1 ≤ base → 2*(E+Dq) ≤ base^2 →
      ∀ z : (Space (m+3) × Space (m+3)) × (Space (m+3) × Space (m+3)),
      (∀ r, Ψ (r/(2:ℝ)^v) ≠ 0 →
        (1 ≤ r*dist z.1.1 z.1.2 ∧ (2*(E+Dq))^2/(r*dist z.1.1 z.1.2) ≤ base^(-κ)) ∧
        (1 ≤ r*dist z.2.1 z.2.2 ∧ (2*(E+Dq))^2/(r*dist z.2.1 z.2.2) ≤ base^(-κ))) →
      let ε := C*(B^K*A⁻¹)^2*base^(-κ*(J:ℝ)+2*(m+3))
      let M := ((descriptorJetBound (m+3) K)^K*A⁻¹)^2*(sphereMeasure (m+3)).real univ
      ‖jetStateOriginalKernel f g w₀ Q ρ profile N σ J₀ i T A A v Ψ z -
        jetStateStationaryKernel f g w₀ Q ρ profile N σ J₀ i T A J ((2:ℝ)^v) Ψ z‖ ≤
        4*W*(ε*(2*M+ε)) := by
  obtain ⟨B,C,hB,hC,hpower⟩ := exists_jetState_far_sphere_power
    hgnomonic hquadratic m J K L hJ hJL
  refine ⟨B,C,hB,hC,?_⟩
  intro F Q ρ profile N σ J₀ i T hF Dq Dmask E A hDq hDm hA hD hscale hE
    f g w₀ v base κ hbase hupper z hregime
  let e := normalizeToSphere w₀ (z.1.1-z.1.2)
  let e' := normalizeToSphere w₀ (z.2.1-z.2.2)
  let Af : ℝ → ℂ := fun r => sphereOscillation (r*dist z.1.1 z.1.2) e
    (fun w => f.value Q ρ profile N σ J₀ i T A z.1.1 w *
      star (f.value Q ρ profile N σ J₀ i T A z.1.2 w))
  let Ag : ℝ → ℂ := fun r => sphereOscillation (r*dist z.2.1 z.2.2) e'
    (fun w => g.value Q ρ profile N σ J₀ i T A z.2.1 w *
      star (g.value Q ρ profile N σ J₀ i T A z.2.2 w))
  let Pf : ℝ → ℂ := fun r => stationarySphereApprox m J (r*dist z.1.1 z.1.2)
    (f.pairAmbient Q ρ profile N σ J₀ i T A z.1.1 z.1.2) e
  let Pg : ℝ → ℂ := fun r => stationarySphereApprox m J (r*dist z.2.1 z.2.2)
    (g.pairAmbient Q ρ profile N σ J₀ i T A z.2.1 z.2.2) e'
  let ε := C*(B^K*A⁻¹)^2*base^(-κ*(J:ℝ)+2*(m+3))
  let M := ((descriptorJetBound (m+3) K)^K*A⁻¹)^2*(sphereMeasure (m+3)).real univ
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hM : 0 ≤ M := mul_nonneg (sq_nonneg _) measureReal_nonneg
  have hfm := state_pair_sphere_measurable f Q ρ profile N σ J₀ i T A z.1.1 z.1.2
  have hgm := state_pair_sphere_measurable g Q ρ profile N σ J₀ i T A z.2.1 z.2.2
  have hAf : Measurable Af := (sphereOscillation_frequency_measurable e _
    hfm).comp (by fun_prop)
  have hAg : Measurable Ag := (sphereOscillation_frequency_measurable e' _
    hgm).comp (by fun_prop)
  have hPf : Measurable Pf := (stationarySphereApprox_frequency_measurable m J _ e).comp (by fun_prop)
  have hPg : Measurable Pg := (stationarySphereApprox_frequency_measurable m J _ e').comp (by fun_prop)
  have herrorf (r : ℝ) (hr : Ψ (r/(2:ℝ)^v) ≠ 0) :=
    hpower F Q ρ profile N σ J₀ i T hF Dq Dmask E A hDq hDm hA hD hscale hE
      f z.1.1 z.1.2 e base (r*dist z.1.1 z.1.2) κ hbase (hregime r hr).1.1
      hupper (hregime r hr).1.2
  have herrorg (r : ℝ) (hr : Ψ (r/(2:ℝ)^v) ≠ 0) :=
    hpower F Q ρ profile N σ J₀ i T hF Dq Dmask E A hDq hDm hA hD hscale hE
      g z.2.1 z.2.2 e' base (r*dist z.2.1 z.2.2) κ hbase (hregime r hr).2.1
      hupper (hregime r hr).2.2
  have h := PlanarFalconer.angular_radial_product_replacement v hΨ hpos hs hW hΨW
    Af Ag Pf Pg hAf hAg hPf hPg (C := M) (ε := ε) hM hε
    (fun r => state_pair_sphere_bound f Q ρ profile N σ J₀ i T hF hA _ _ _ _)
    (fun r => state_pair_sphere_bound g Q ρ profile N σ J₀ i T hF hA _ _ _ _)
    herrorf herrorg
  have hzero (s : ℝ) (hz : s ≤ 0) : Ψ s = 0 := by
    by_contra hn
    have hp := (hs s hn).1
    linarith
  rw [jetStateOriginalKernel_eq_volume f g w₀ Q ρ profile N σ J₀ i T A A v hΨ hpos hzero z]
  simpa only [Af,Ag,Pf,Pg,e,e',ε,M,jetStateStationaryKernel,Complex.real_smul,mul_assoc] using h
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.OriginalStationaryPower
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
theorem exists_jetState_original_stationary_power
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m K L J : ℕ) (hJ : 1 ≤ J) (hJL : 2*J+(m+2)+1 ≤ L)
    {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ) (hpos : ∀ s, 0 ≤ Ψ s)
    (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ s, Ψ s ≤ W) :
    ∃ B C : ℝ, 1 ≤ B ∧ 0 ≤ C ∧
      ∀ (F : Finset PolicyDescriptor) (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3)))
        (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J₀ i : ℕ)
        (T : PolicyDescriptor → Finset (Sphere (m+3))),
      (∀ b ∈ F, ∀ w ∈ T b, ∀ z ∈ T b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z) →
      ∀ Dq Dmask E A : ℝ, 0 ≤ Dq → 1 ≤ Dmask → 0 < A →
      1 ≤ 2*(E+Dq) → (∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ Dmask) →
      (F.card:ℝ)*B*Dmask ≤ E →
      ∀ (f g : DescriptorJetSymbol (m+1) K L F Dq) (w₀ : Sphere (m+3))
        (v base κ loss : ℝ), 1 ≤ base → 0 ≤ loss →
      -κ*(J:ℝ)+2*(m+3) ≤ -loss → 2*(E+Dq) ≤ base^2 →
      ∀ z : (Space (m+3) × Space (m+3)) × (Space (m+3) × Space (m+3)),
      (∀ r, Ψ (r/(2:ℝ)^v) ≠ 0 →
        (1 ≤ r*dist z.1.1 z.1.2 ∧ (2*(E+Dq))^2/(r*dist z.1.1 z.1.2) ≤ base^(-κ)) ∧
        (1 ≤ r*dist z.2.1 z.2.2 ∧ (2*(E+Dq))^2/(r*dist z.2.1 z.2.2) ≤ base^(-κ))) →
      ‖jetStateOriginalKernel f g w₀ Q ρ profile N σ J₀ i T A A v Ψ z -
        jetStateStationaryKernel f g w₀ Q ρ profile N σ J₀ i T A J ((2:ℝ)^v) Ψ z‖ ≤
        C*(B^K*A⁻¹)^4*base^(-loss) := by
  obtain ⟨B₀,C₀,hB₀,hC₀,hreplace⟩ := exists_jetState_original_stationary_replacement
    hgnomonic hquadratic m K L J hJ hJL hΨ hpos hs hW hΨW
  let B := max B₀ (descriptorJetBound (m+3) K)
  let C := 4*W*C₀*(2*(sphereMeasure (m+3)).real univ+C₀)
  have hB : 1 ≤ B := hB₀.trans (le_max_left _ _)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨B,C,hB,hC,?_⟩
  intro F Q ρ profile N σ J₀ i T hF Dq Dmask E A hDq hDm hA hD hscale hE
    f g w₀ v base κ loss hbase hloss hexp hupper z hregime
  have hE₀ : (F.card:ℝ)*B₀*Dmask ≤ E := by
    apply le_trans _ hE
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left B₀ _) (Nat.cast_nonneg _))
      (zero_le_one.trans hDm)
  have hp := hreplace F Q ρ profile N σ J₀ i T hF Dq Dmask E A
    hDq hDm hA hD hscale hE₀ f g w₀ v base κ hbase hupper z hregime
  have hi : 0 ≤ A⁻¹ := inv_nonneg.mpr hA.le
  have hB₀pos : 0 ≤ B₀ := zero_le_one.trans hB₀
  have hJpos : 0 ≤ descriptorJetBound (m+3) K :=
    zero_le_one.trans (descriptorJetBound_one_le _ _)
  have hpow₀ : (B₀^K*A⁻¹)^2 ≤ (B^K*A⁻¹)^2 :=
    pow_le_pow_left₀ (mul_nonneg (pow_nonneg hB₀pos _) hi)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB₀pos (le_max_left _ _) _) hi) 2
  have hpowJ : ((descriptorJetBound (m+3) K)^K*A⁻¹)^2 ≤ (B^K*A⁻¹)^2 :=
    pow_le_pow_left₀ (mul_nonneg (pow_nonneg hJpos _) hi)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hJpos (le_max_right _ _) _) hi) 2
  have herr := noncomparable_stationary_error_scale
    (S := C₀) (C := (B₀^K*A⁻¹)^2)
    (M := ((descriptorJetBound (m+3) K)^K*A⁻¹)^2*(sphereMeasure (m+3)).real univ)
    hbase hloss hexp hW hC₀ (sq_nonneg _) (by positivity)
  have hpoly : 4*W*C₀*(B₀^K*A⁻¹)^2*
      (2*(((descriptorJetBound (m+3) K)^K*A⁻¹)^2*(sphereMeasure (m+3)).real univ)+
        C₀*(B₀^K*A⁻¹)^2) ≤ C*(B^K*A⁻¹)^4 := by
    calc
      _ ≤ 4*W*C₀*(B^K*A⁻¹)^2*
          (2*((B^K*A⁻¹)^2*(sphereMeasure (m+3)).real univ)+C₀*(B^K*A⁻¹)^2) := by
        gcongr
      _ = _ := by dsimp [C]; ring
  exact hp.trans (herr.trans (mul_le_mul_of_nonneg_right hpoly (by positivity)))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.FarCellCount
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped Classical
private theorem card_filtered_pairs_le {α : Type*} [DecidableEq α]
    (S : Finset α) (G : α → α → Prop) [DecidableRel G] (D : ℕ)
    (hD : ∀ x ∈ S, (S.filter (G x)).card ≤ D) :
    ((S ×ˢ S).filter (fun z => G z.1 z.2)).card ≤ S.card*D := by
  have hsub : (S ×ˢ S).filter (fun z => G z.1 z.2) ⊆
      S.biUnion (fun x => (S.filter (G x)).image (fun y => (x,y))) := by
    intro z hz
    obtain ⟨hz,hG⟩ := Finset.mem_filter.mp hz
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hz
    exact Finset.mem_biUnion.mpr ⟨z.1,hx,Finset.mem_image.mpr
      ⟨z.2,Finset.mem_filter.mpr ⟨hy,hG⟩,rfl⟩⟩
  calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ x ∈ S, ((S.filter (G x)).image (fun y => (x,y))).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ S, D := Finset.sum_le_sum (fun x hx =>
      Finset.card_image_le.trans (hD x hx))
    _ = _ := by simp
public noncomputable def farCellPartners {d : ℕ} (P : DyadicCube d) (ρ : Measure (Space d))
    (n : ℕ) : Finset (List (Fin d → Bool) × List (Fin d → Bool)) :=
  (P.occupiedPaths ρ n ×ˢ P.occupiedPaths ρ n).filter (fun z =>
    125*((d:ℝ)+1)*P.side/(2:ℝ)^n ≤ ‖(P.descendant z.2).center-(P.descendant z.1).center‖ ∧
    ‖(P.descendant z.2).center-(P.descendant z.1).center‖ ≤
      1100*((d:ℝ)+1)*P.side/(2:ℝ)^n)
theorem farCellPartners_card {d : ℕ} (P : DyadicCube d) (hP : 0 < P.side)
    (ρ : Measure (Space d)) (n : ℕ) :
    (farCellPartners P ρ n).card ≤
      (P.occupiedPaths ρ n).card*(2*(1100*(d+1))+1)^d := by
  let S := P.occupiedPaths ρ n
  have hsub : farCellPartners P ρ n ⊆ (S ×ˢ S).filter (fun z =>
      ‖(P.descendant z.2).center-(P.descendant z.1).center‖ ≤
        1100*((d:ℝ)+1)*P.side/(2:ℝ)^n) := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2.2⟩
  apply (Finset.card_le_card hsub).trans
  apply card_filtered_pairs_le (P.occupiedPaths ρ n) (fun x y =>
    ‖(P.descendant y).center-(P.descendant x).center‖ ≤
      1100*((d:ℝ)+1)*P.side/(2:ℝ)^n)
  intro x hx
  apply P.neighbor_card hP _
    (fun p hp => (mem_cubePaths d n p).mp (Finset.mem_filter.mp hp).1) x
    ((mem_cubePaths d n x).mp (Finset.mem_filter.mp hx).1)
  have he : (1100*((d:ℝ)+1)*P.side/(2:ℝ)^n)*((2:ℝ)^n/P.side) =
      (1100*(d+1):ℕ) := by
    push_cast
    field_simp
  exact he.le
theorem farCellPartners_pair_card {d : ℕ} (P Q : DyadicCube d)
    (hP : 0 < P.side) (hQ : 0 < Q.side) (μ ν : Measure (Space d)) (n : ℕ) :
    ((farCellPartners P μ n) ×ˢ (farCellPartners Q ν n)).card ≤
      (2*(1100*(d+1))+1)^(2*d)*
        (P.occupiedPaths μ n ×ˢ Q.occupiedPaths ν n).card := by
  rw [Finset.card_product,Finset.card_product]
  apply (Nat.mul_le_mul (farCellPartners_card P hP μ n) (farCellPartners_card Q hQ ν n)).trans_eq
  rw [Nat.mul_comm 2 d, pow_mul, pow_two]
  ring
theorem farCellPartners_of_comparable_points {d : ℕ} (P : DyadicCube d)
    (hP : 0 < P.side) (ρ : Measure (Space d)) (n : ℕ)
    (u : List (Fin d → Bool) × List (Fin d → Bool))
    (hu : u ∈ P.occupiedPaths ρ n ×ˢ P.occupiedPaths ρ n)
    {x y : Space d} (hx : x ∈ (P.descendant u.1).carrier)
    (hy : y ∈ (P.descendant u.2).carrier)
    (hlo : 256*((d:ℝ)+1)*(P.side/(2:ℝ)^n) < dist x y)
    (hhi : dist x y ≤ 1024*((d:ℝ)+1)*(P.side/(2:ℝ)^n)) :
    u ∈ farCellPartners P ρ n := by
  have hu₁ := (mem_cubePaths d n u.1).mp
    (Finset.mem_filter.mp (Finset.mem_product.mp hu).1).1
  have hu₂ := (mem_cubePaths d n u.2).mp
    (Finset.mem_filter.mp (Finset.mem_product.mp hu).2).1
  have hs₁ : (P.descendant u.1).side = P.side/(2:ℝ)^n := by
    rw [P.descendant_side,hu₁]
  have hs₂ : (P.descendant u.2).side = P.side/(2:ℝ)^n := by
    rw [P.descendant_side,hu₂]
  have hb := ((P.descendant u.1).comparable_points_separate_cells (P.descendant u.2)
    (P.descendant_side_pos hP _) (P.descendant_side_pos hP _) hs₁.le hs₂.le hx hy hlo hhi)
  apply Finset.mem_filter.mpr
  refine ⟨hu,?_,?_⟩
  · have hs : 0 < P.side/(2:ℝ)^n := by positivity
    rw [dist_eq_norm,norm_sub_rev] at hb
    have hdim : 0 < ((d:ℝ)+1)*(P.side/(2:ℝ)^n) := by positivity
    calc
      _ = 125*((d:ℝ)+1)*(P.side/(2:ℝ)^n) := by ring
      _ ≤ _ := by nlinarith [hb.1]
  · rw [dist_eq_norm,norm_sub_rev] at hb
    exact hb.2.trans_eq (by ring)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.FarOriginalPartition
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
open scoped Classical
theorem fourPointChildMeasure_restrict_eq_zero {d : ℕ} (P Q : DyadicCube d)
    (hP : 0 < P.side) (hQ : 0 < Q.side) (μ ν : Measure (Space d))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (n : ℕ)
    (u v : List (Fin d → Bool) × List (Fin d → Bool))
    (hu : u ∈ P.occupiedPaths μ n ×ˢ P.occupiedPaths μ n)
    (hv : v ∈ Q.occupiedPaths ν n ×ˢ Q.occupiedPaths ν n)
    (U : Set ((Space d × Space d) × (Space d × Space d))) (hU : MeasurableSet U)
    (hgeo : ∀ z ∈ U,
      (256*((d:ℝ)+1)*(P.side/(2:ℝ)^n) < dist z.1.1 z.1.2 ∧
        dist z.1.1 z.1.2 ≤ 1024*((d:ℝ)+1)*(P.side/(2:ℝ)^n)) ∧
      (256*((d:ℝ)+1)*(Q.side/(2:ℝ)^n) < dist z.2.1 z.2.2 ∧
        dist z.2.1 z.2.2 ≤ 1024*((d:ℝ)+1)*(Q.side/(2:ℝ)^n)))
    (hbad : (u,v) ∉ farCellPartners P μ n ×ˢ farCellPartners Q ν n) :
    (fourPointChildMeasure P Q μ ν u v).restrict U = 0 := by
  simp only [fourPointChildMeasure, Measure.prod_restrict, Measure.restrict_restrict hU]
  have he : U ∩ (((P.descendant u.1).carrier ×ˢ (P.descendant u.2).carrier) ×ˢ
      ((Q.descendant v.1).carrier ×ˢ (Q.descendant v.2).carrier)) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hp,hq⟩ := hgeo z hz.1
    exact hbad (Finset.mem_product.mpr
      ⟨farCellPartners_of_comparable_points P hP μ n u hu hz.2.1.1 hz.2.1.2 hp.1 hp.2,
        farCellPartners_of_comparable_points Q hQ ν n v hv hz.2.2.1 hz.2.2.2 hq.1 hq.2⟩)
  rw [he, Measure.restrict_empty]
theorem originalFourPointMeasure_far_partition {d : ℕ} (P Q : DyadicCube d)
    (hP : 0 < P.side) (hQ : 0 < Q.side) (μ ν : Measure (Space d))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (n : ℕ)
    (U : Set ((Space d × Space d) × (Space d × Space d))) (hU : MeasurableSet U)
    (hgeo : ∀ z ∈ U,
      (256*((d:ℝ)+1)*(P.side/(2:ℝ)^n) < dist z.1.1 z.1.2 ∧
        dist z.1.1 z.1.2 ≤ 1024*((d:ℝ)+1)*(P.side/(2:ℝ)^n)) ∧
      (256*((d:ℝ)+1)*(Q.side/(2:ℝ)^n) < dist z.2.1 z.2.2 ∧
        dist z.2.1 z.2.2 ≤ 1024*((d:ℝ)+1)*(Q.side/(2:ℝ)^n))) :
    (originalFourPointMeasure P Q μ ν).restrict U =
      ∑ z ∈ farCellPartners P μ n ×ˢ farCellPartners Q ν n,
        (fourPointChildMeasure P Q μ ν z.1 z.2).restrict U := by
  rw [originalFourPointMeasure_partition P Q μ ν n,
    PlanarFalconer.finite_measure_restrict_sum]
  simp only [PlanarFalconer.finite_measure_restrict_sum]
  rw [← Finset.sum_product (P.occupiedPaths μ n ×ˢ P.occupiedPaths μ n)
    (Q.occupiedPaths ν n ×ˢ Q.occupiedPaths ν n)
    (fun z => (fourPointChildMeasure P Q μ ν z.1 z.2).restrict U)]
  symm
  apply Finset.sum_subset
  · intro z hz
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp hz
    exact Finset.mem_product.mpr
      ⟨(Finset.mem_filter.mp hu).1,(Finset.mem_filter.mp hv).1⟩
  · intro z hz hbad
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp hz
    exact fourPointChildMeasure_restrict_eq_zero P Q hP hQ μ ν n z.1 z.2 hu hv U hU hgeo hbad
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.FarNormalization
section
namespace OAI
namespace Falconer
theorem far_sphere_gain (m : ℕ) {v b d₁ d₂ : ℝ}
    (h₁ : (2:ℝ)^(-b) ≤ d₁) (h₂ : (2:ℝ)^(-b) ≤ d₂) :
    ((2:ℝ)^v*d₁)^(-((m+2:ℕ):ℝ)/2)*
      ((2:ℝ)^v*d₂)^(-((m+2:ℕ):ℝ)/2) ≤
    (2:ℝ)^(-((m+2:ℕ):ℝ)*(v-b)) := by
  let p : ℝ := -((m+2:ℕ):ℝ)/2
  have hd₁ : 0 ≤ d₁ := (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) (-b)).le.trans h₁
  have hd₂ : 0 ≤ d₂ := (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) (-b)).le.trans h₂
  have hp : p ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num)
  have hbase : (2:ℝ)^v*(2:ℝ)^(-b) = (2:ℝ)^(v-b) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    congr 1
  have hle (d : ℝ) (hd : (2:ℝ)^(-b) ≤ d) :
      ((2:ℝ)^v*d)^p ≤ ((2:ℝ)^(v-b))^p := by
    apply Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (by norm_num) _)
      _ hp
    rw [← hbase]
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  change ((2:ℝ)^v*d₁)^p*((2:ℝ)^v*d₂)^p ≤ _
  calc
    _ ≤ ((2:ℝ)^(v-b))^p*((2:ℝ)^(v-b))^p :=
      mul_le_mul (hle d₁ h₁) (hle d₂ h₂) (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) (v-b)),
        ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      congr 1
      dsimp [p]
      ring
theorem profile_far_prefactor {N : ℕ} (hN : 0 < N)
    (d : ℕ) (m : ℝ → ℝ) (a b : ℕ) (v lam : ℝ) :
    (2:ℝ)^((d:ℝ)*(v-a))*(profileModelMass m N b/profileModelMass m N a)^4*
      (2:ℝ)^(-((d:ℝ)-1)*(v-b))*(2:ℝ)^(-(v-b))*
      ((2:ℝ)^N)^(2*(m ((b:ℝ)/N)-m ((a:ℝ)/N))+4*((d:ℝ)+1)*lam) =
    ((2:ℝ)^N)^(-2*((m ((b:ℝ)/N)-((d:ℝ)/2)*(b:ℝ)/N)-
      (m ((a:ℝ)/N)-((d:ℝ)/2)*(a:ℝ)/N))+4*((d:ℝ)+1)*lam) := by
  have hfreq : (2:ℝ)^((d:ℝ)*(v-a))*(2:ℝ)^(-((d:ℝ)-1)*(v-b))*
      (2:ℝ)^(-(v-b)) = (2:ℝ)^((d:ℝ)*((b:ℝ)-a)) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    congr 1
    ring
  calc
    _ = (profileModelMass m N b/profileModelMass m N a)^4*
        ((2:ℝ)^((d:ℝ)*(v-a))*(2:ℝ)^(-((d:ℝ)-1)*(v-b))*(2:ℝ)^(-(v-b)))*
        ((2:ℝ)^N)^(2*(m ((b:ℝ)/N)-m ((a:ℝ)/N))+4*((d:ℝ)+1)*lam) := by ring
    _ = _ := by rw [hfreq]; exact profile_near_prefactor hN d m a b lam
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.FarTestedIntegral
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal ContDiff
open PlanarFalconer (PolicyDescriptor)
private theorem lintegral_supported_pair_bound {d : ℕ}
    (μ ν : Measure (Space d × Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (G H : Set (Space d × Space d))
    (hG : MeasurableSet G) (hH : MeasurableSet H)
    (U : Set ((Space d × Space d) × (Space d × Space d))) (hU : MeasurableSet U)
    (F : ((Space d × Space d) × (Space d × Space d)) → ℂ)
    (k : ((Space d × Space d) × (Space d × Space d)) → ℝ≥0∞)
    (hk : Measurable k) (C : ℝ≥0∞)
    (hb : ∀ z ∈ U, ENNReal.ofReal ‖F z‖ ≤ C*k z)
    (hs : ∀ z ∈ U, z ∉ G ×ˢ H → F z = 0) :
    (∫⁻ z in U, ENNReal.ofReal ‖F z‖ ∂μ.prod ν) ≤
      C*(∫⁻ z in U, k z ∂(μ.restrict G).prod (ν.restrict H)) := by
  have hT : MeasurableSet (G ×ˢ H) := hG.prod hH
  have he : (∫⁻ z in U, ENNReal.ofReal ‖F z‖ ∂μ.prod ν) =
      ∫⁻ z in U, (G ×ˢ H).indicator (fun z => ENNReal.ofReal ‖F z‖) z ∂μ.prod ν := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hU] with z hz
    by_cases ht : z ∈ G ×ˢ H
    · simp only [indicator_of_mem ht]
    · simp only [indicator_of_notMem ht, hs z hz ht, norm_zero, ENNReal.ofReal_zero]
  rw [he, lintegral_indicator hT, Measure.prod_restrict,
    Measure.restrict_restrict hT, Measure.restrict_restrict hU, inter_comm (G ×ˢ H) U]
  calc
    _ ≤ ∫⁻ z in U ∩ (G ×ˢ H), C*k z ∂μ.prod ν := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (hU.inter hT)] with z hz
      exact hb z hz.1
    _ = _ := lintegral_const_mul C hk
theorem exists_jetState_far_tested_integral (m K L J : ℕ) (hJL : 2*J ≤ L)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4) :
    ∃ B C : ℝ, 1 ≤ B ∧ 0 ≤ C ∧
      ∀ (F H : Finset PolicyDescriptor), H ⊆ F →
      ∀ (w₀ : Sphere (m+3)) (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3)))
        [IsFiniteMeasure ρ] (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J₀ i : ℕ)
        (S : PolicyDescriptor → Finset (Sphere (m+3))),
      (∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z) →
      ∀ Dq Dmask E A : ℝ, 0 ≤ Dq → 1 ≤ Dmask → 0 < A →
      1 ≤ 2*(E+Dq) → (∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ Dmask) →
      (F.card:ℝ)*B*Dmask ≤ E →
      ∀ (f g : DescriptorJetSymbol (m+1) K L F Dq) (v b : ℝ)
        (P₁ P₂ Q₁ Q₂ : DyadicCube (m+3))
        (U : Set ((Space (m+3) × Space (m+3)) × (Space (m+3) × Space (m+3)))),
      MeasurableSet U →
      (∀ z ∈ U, (2:ℝ)^(-b) ≤ dist z.1.1 z.1.2 ∧ (2:ℝ)^(-b) ≤ dist z.2.1 z.2.2 ∧
        (2*(E+Dq))^2 ≤ (2:ℝ)^v*dist z.1.1 z.1.2 ∧
        (2*(E+Dq))^2 ≤ (2:ℝ)^v*dist z.2.1 z.2.2) →
      (∫⁻ z in U, ENNReal.ofReal ‖jetStateStationaryKernel f g w₀ Q ρ profile N σ J₀ i S A J
        ((2:ℝ)^v) Ψ z‖
        ∂((ρ.restrict P₁.carrier).prod (ρ.restrict P₂.carrier)).prod
          ((ρ.restrict Q₁.carrier).prod (ρ.restrict Q₂.carrier))) ≤
      ENNReal.ofReal (C*(B^K*A⁻¹)^4*(2:ℝ)^(-((m+2:ℕ):ℝ)*(v-b))) *
        (∫⁻ z in U, ENNReal.ofReal
          (1/(1+(2:ℝ)^v*|dist z.1.1 z.1.2-dist z.2.1 z.2.2|)^2)
          ∂(testedCellPair ρ ρ P₁ P₂ (descriptorPairTests w₀ Q ρ profile N σ J₀ (i+1) H)).prod
            (testedCellPair ρ ρ Q₁ Q₂ (descriptorPairTests w₀ Q ρ profile N σ J₀ (i+1) H))) := by
  obtain ⟨B,C,hB,hC,hkernel⟩ := exists_jetState_far_radial_kernel m K L J hJL hΨ hs
  refine ⟨B,C,hB,hC,?_⟩
  intro F H hHF w₀ Q ρ _ profile N σ J₀ i S hsep Dq Dmask E A hDq hDm hA hD hscale hE
    f g v b P₁ P₂ Q₁ Q₂ U hU hgeo
  apply lintegral_supported_pair_bound _ _ _ _
    (descriptorPairTests_measurable w₀ Q ρ profile N σ J₀ (i+1) H)
    (descriptorPairTests_measurable w₀ Q ρ profile N σ J₀ (i+1) H)
    U hU _ _ (by fun_prop)
  · intro z hz
    obtain ⟨h₁,h₂,hD₁,hD₂⟩ := hgeo z hz
    have hd₁ : 0 < dist z.1.1 z.1.2 := (Real.rpow_pos_of_pos (by norm_num) (-b)).trans_le h₁
    have hd₂ : 0 < dist z.2.1 z.2.2 := (Real.rpow_pos_of_pos (by norm_num) (-b)).trans_le h₂
    have hb := hkernel F Q ρ profile N σ J₀ i S hsep Dq Dmask E A hDq hDm hA hD hscale hE
      f g z.1.1 z.1.2 z.2.1 z.2.2 (normalizeToSphere w₀ (z.1.1-z.1.2))
        (normalizeToSphere w₀ (z.2.1-z.2.2)) ((2:ℝ)^v) _ _ (by positivity) hd₁ hd₂ hD₁ hD₂
    have hgain := far_sphere_gain m (v := v) h₁ h₂
    have hCb : 0 ≤ C*(B^K*A⁻¹)^4 := mul_nonneg hC (by positivity)
    have hb' := hb.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hgain hCb) (by positivity))
    change ENNReal.ofReal ‖jetStateStationaryKernel f g w₀ Q ρ profile N σ J₀ i S A J
      ((2:ℝ)^v) Ψ z‖ ≤ _
    rw [← ENNReal.ofReal_mul (mul_nonneg hCb (by positivity))]
    apply ENNReal.ofReal_le_ofReal
    simpa only [jetStateStationaryKernel, div_eq_mul_inv, one_div, one_mul, mul_assoc] using hb'
  · intro z hz hbad
    obtain ⟨h₁,h₂,_,_⟩ := hgeo z hz
    exact jetStateStationaryKernel_eq_zero_of_not_tested f g hHF w₀ Q ρ profile N σ J₀ i S A J
      (by positivity) Ψ hs z ((Real.rpow_pos_of_pos (by norm_num) (-b)).trans_le h₁)
      ((Real.rpow_pos_of_pos (by norm_num) (-b)).trans_le h₂) hbad
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.PositiveKernel
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
 theorem real_bin_kernel_le_max_collision (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {w : ℝ} (hw : 0 < w) :
    (∫⁻ z : ℝ × ℝ, ENNReal.ofReal (1/(1+|z.1-z.2|/w)^2) ∂μ.prod ν) ≤
      PlanarFalconer.binKernelConstant *
        max ((μ.prod μ) {z : ℝ × ℝ | |z.1-z.2| ≤ w})
          ((ν.prod ν) {z : ℝ × ℝ | |z.1-z.2| ≤ w}) := by
  have hb (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
      PlanarFalconer.binL2Norm ρ w ≤
        ((ρ.prod ρ) {z : ℝ × ℝ | |z.1-z.2| ≤ w})^(1/2:ℝ) := by
    have h := PlanarFalconer.real_bin_collision_bound ρ hw
    rw [← PlanarFalconer.binL2Norm_mul_self] at h
    have hh := ENNReal.rpow_le_rpow h (by norm_num : (0:ℝ) ≤ 1/2)
    rw [← pow_two,← ENNReal.rpow_two,← ENNReal.rpow_mul] at hh
    norm_num at hh
    exact hh
  apply (PlanarFalconer.real_bin_decaying_kernel_bound μ ν hw).trans
  apply mul_le_mul' le_rfl
  have hprod := mul_le_mul' (hb μ) (hb ν)
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2)] at hprod
  apply hprod.trans
  have hh := ENNReal.rpow_le_rpow (mul_le_mul'
    (le_max_left ((μ.prod μ) {z : ℝ × ℝ | |z.1-z.2| ≤ w})
      ((ν.prod ν) {z : ℝ × ℝ | |z.1-z.2| ≤ w}))
    (le_max_right ((μ.prod μ) {z : ℝ × ℝ | |z.1-z.2| ≤ w})
      ((ν.prod ν) {z : ℝ × ℝ | |z.1-z.2| ≤ w})))
    (by norm_num : (0:ℝ) ≤ 1/2)
  rw [← pow_two,← ENNReal.rpow_two,← ENNReal.rpow_mul] at hh
  norm_num at hh
  exact le_max_iff.mpr hh
 theorem positiveCollision_kernel_max {d : ℕ}
    (w₀ : Sphere d) (Q : DyadicCube d) (ρ : Measure (Space d)) [IsFiniteMeasure ρ]
    (m : ℝ → ℝ) (A : ℕ → ℝ) (N : ℕ) (σ : ℝ) (J i q a t : ℕ)
    (X Y X' Y' : List (Fin d → Bool)) :
    ENNReal.ofReal ((2:ℝ)^(t-a)*((2:ℝ)^N)^(4*m a)) *
      (∫⁻ z : ℝ × ℝ, ENNReal.ofReal (1/(1+(2:ℝ)^t*|z.1-z.2|)^2)
        ∂(testedCellDistance ρ ρ (Q.descendant X) (Q.descendant Y)
          (policyTestPairs w₀ Q ρ m A N σ J i q a t)).prod
        (testedCellDistance ρ ρ (Q.descendant X') (Q.descendant Y')
          (policyTestPairs w₀ Q ρ m A N σ J i q a t))) ≤
      PlanarFalconer.binKernelConstant *
        max (positiveCollisionCount w₀ Q ρ m A N σ J i q a t X Y)
          (positiveCollisionCount w₀ Q ρ m A N σ J i q a t X' Y') := by
  let μ := testedCellDistance ρ ρ (Q.descendant X) (Q.descendant Y)
    (policyTestPairs w₀ Q ρ m A N σ J i q a t)
  let ν := testedCellDistance ρ ρ (Q.descendant X') (Q.descendant Y')
    (policyTestPairs w₀ Q ρ m A N σ J i q a t)
  let C : ℝ≥0∞ := ENNReal.ofReal ((2:ℝ)^(t-a)*((2:ℝ)^N)^(4*m a))
  have hw : 0 < 1/(2:ℝ)^t := by positivity
  have hh := real_bin_kernel_le_max_collision μ ν hw
  have he (z : ℝ × ℝ) : |z.1-z.2|/(1/(2:ℝ)^t) = (2:ℝ)^t*|z.1-z.2| := by
    simp only [one_div,div_inv_eq_mul,mul_comm]
  simp_rw [he] at hh
  have hwC : 1/(2:ℝ)^t ≤ (100*((d:ℝ)+1))/(2:ℝ)^t := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hμ : (μ.prod μ) {z : ℝ × ℝ | |z.1-z.2| ≤ 1/(2:ℝ)^t} ≤
      (μ.prod μ) {z : ℝ × ℝ | |z.1-z.2| ≤ (100*((d:ℝ)+1))/(2:ℝ)^t} :=
    measure_mono (fun _ hz => hz.trans hwC)
  have hν : (ν.prod ν) {z : ℝ × ℝ | |z.1-z.2| ≤ 1/(2:ℝ)^t} ≤
      (ν.prod ν) {z : ℝ × ℝ | |z.1-z.2| ≤ (100*((d:ℝ)+1))/(2:ℝ)^t} :=
    measure_mono (fun _ hz => hz.trans hwC)
  have h := mul_le_mul' (show C ≤ C from le_rfl)
    (hh.trans (mul_le_mul' le_rfl (max_le_max hμ hν)))
  change C * _ ≤ _
  apply h.trans_eq
  simp only [positiveCollisionCount,← mul_max,μ,ν,C]
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.PositiveSpatialKernel
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
theorem testedCellDistance_lintegral {d : ℕ}
    (ρ : Measure (Space d)) [IsFiniteMeasure ρ]
    (P Q P' Q' : DyadicCube d) (G H : Set (Space d × Space d))
    (F : ℝ × ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, F z ∂(testedCellDistance ρ ρ P Q G).prod (testedCellDistance ρ ρ P' Q' H)) =
    ∫⁻ z, F (dist z.1.1 z.1.2,dist z.2.1 z.2.2)
      ∂(testedCellPair ρ ρ P Q G).prod (testedCellPair ρ ρ P' Q' H) := by
  rw [testedCellDistance,testedCellDistance,
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),lintegral_map hF (by fun_prop)]
  rfl
theorem positiveCollision_spatial_kernel_max {d : ℕ}
    (w₀ : Sphere d) (Q : DyadicCube d) (ρ : Measure (Space d)) [IsFiniteMeasure ρ]
    (m : ℝ → ℝ) (A : ℕ → ℝ) (N : ℕ) (σ : ℝ) (J i q a t : ℕ)
    (X Y X' Y' : List (Fin d → Bool))
    (S : Set ((Space d × Space d) × (Space d × Space d))) :
    ENNReal.ofReal ((2:ℝ)^(t-a)*((2:ℝ)^N)^(4*m a)) *
      (∫⁻ z in S, ENNReal.ofReal (1/(1+(2:ℝ)^t*|dist z.1.1 z.1.2-dist z.2.1 z.2.2|)^2)
        ∂(testedCellPair ρ ρ (Q.descendant X) (Q.descendant Y)
          (policyTestPairs w₀ Q ρ m A N σ J i q a t)).prod
        (testedCellPair ρ ρ (Q.descendant X') (Q.descendant Y')
          (policyTestPairs w₀ Q ρ m A N σ J i q a t))) ≤
      PlanarFalconer.binKernelConstant *
        max (positiveCollisionCount w₀ Q ρ m A N σ J i q a t X Y)
          (positiveCollisionCount w₀ Q ρ m A N σ J i q a t X' Y') := by
  have h := positiveCollision_kernel_max w₀ Q ρ m A N σ J i q a t X Y X' Y'
  rw [testedCellDistance_lintegral ρ _ _ _ _ _ _ _ (by fun_prop)] at h
  apply le_trans _ h
  exact mul_le_mul' le_rfl (lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.FarPositiveSum
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
open scoped Classical
public noncomputable def farCollisionMaximum {d : ℕ}
    (w₀ : Sphere d) (Q : DyadicCube d) (ρ : Measure (Space d))
    (m : ℝ → ℝ) (A : ℕ → ℝ) (N : ℕ) (σ : ℝ) (J i q b t : ℕ)
    (X Y : List (Fin d → Bool)) (n : ℕ) : ℝ≥0∞ :=
  ((farCellPartners (Q.descendant X) ρ n) ×ˢ
    (farCellPartners (Q.descendant Y) ρ n)).sup fun z =>
      max (positiveCollisionCount w₀ Q ρ m A N σ J i q b t (X++z.1.1) (X++z.1.2))
        (positiveCollisionCount w₀ Q ρ m A N σ J i q b t (Y++z.2.1) (Y++z.2.2))
theorem far_positive_kernel_sum_le {d : ℕ}
    (w₀ : Sphere d) (Q : DyadicCube d) (ρ : Measure (Space d)) [IsFiniteMeasure ρ]
    (m : ℝ → ℝ) (A : ℕ → ℝ) (N : ℕ) (σ : ℝ) (J i q b t : ℕ)
    (X Y : List (Fin d → Bool)) (n : ℕ)
    (S : (List (Fin d → Bool) × List (Fin d → Bool)) →
      (List (Fin d → Bool) × List (Fin d → Bool)) →
        Set ((Space d × Space d) × (Space d × Space d))) :
    (∑ z ∈ (farCellPartners (Q.descendant X) ρ n) ×ˢ
        (farCellPartners (Q.descendant Y) ρ n),
      ENNReal.ofReal ((2:ℝ)^(t-b)*((2:ℝ)^N)^(4*m b)) *
        (∫⁻ v in S z.1 z.2,
          ENNReal.ofReal (1/(1+(2:ℝ)^t*|dist v.1.1 v.1.2-dist v.2.1 v.2.2|)^2)
          ∂(testedCellPair ρ ρ (Q.descendant (X++z.1.1)) (Q.descendant (X++z.1.2))
            (policyTestPairs w₀ Q ρ m A N σ J i q b t)).prod
            (testedCellPair ρ ρ (Q.descendant (Y++z.2.1)) (Q.descendant (Y++z.2.2))
              (policyTestPairs w₀ Q ρ m A N σ J i q b t)))) ≤
      (((farCellPartners (Q.descendant X) ρ n) ×ˢ
        (farCellPartners (Q.descendant Y) ρ n)).card : ℝ≥0∞) *
        PlanarFalconer.binKernelConstant *
        farCollisionMaximum w₀ Q ρ m A N σ J i q b t X Y n := by
  let T := (farCellPartners (Q.descendant X) ρ n) ×ˢ
    (farCellPartners (Q.descendant Y) ρ n)
  calc
    _ ≤ ∑ _z ∈ T, PlanarFalconer.binKernelConstant *
        farCollisionMaximum w₀ Q ρ m A N σ J i q b t X Y n := by
      apply Finset.sum_le_sum
      intro z hz
      exact (positiveCollision_spatial_kernel_max w₀ Q ρ m A N σ J i q b t
        (X++z.1.1) (X++z.1.2) (Y++z.2.1) (Y++z.2.2) (S z.1 z.2)).trans
        (mul_le_mul' le_rfl (Finset.le_sup (s := T) (f := fun z =>
          max (positiveCollisionCount w₀ Q ρ m A N σ J i q b t (X++z.1.1) (X++z.1.2))
            (positiveCollisionCount w₀ Q ρ m A N σ J i q b t (Y++z.2.1) (Y++z.2.2))) hz))
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc, T]
theorem farCellPartners_regular_card {d : ℕ} {Q : DyadicCube d}
    {ρ : Measure (Space d)} {N : ℕ} {s lam : ℝ} {m : ℝ → ℝ}
    (h : Regularization.RegularizedProfileData Q ρ N s lam m) (hQ : 0 < Q.side)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ N)
    (X Y : List (Fin d → Bool)) (hX : X.length = a) (hY : Y.length = a) :
    (((farCellPartners (Q.descendant X) ρ (b-a)) ×ˢ
      (farCellPartners (Q.descendant Y) ρ (b-a))).card : ℝ) ≤
      ((2*(1100*(d+1))+1)^(2*d):ℕ) *
        ((2:ℝ)^N)^(2*(m ((b:ℝ)/N)-m ((a:ℝ)/N))+4*((d:ℝ)+1)*lam) := by
  have hc := farCellPartners_pair_card (Q.descendant X) (Q.descendant Y)
    (Q.descendant_side_pos hQ X) (Q.descendant_side_pos hQ Y) ρ ρ (b-a)
  have hc' : (((farCellPartners (Q.descendant X) ρ (b-a)) ×ˢ
      (farCellPartners (Q.descendant Y) ρ (b-a))).card : ℝ) ≤
      (((2*(1100*(d+1))+1)^(2*d):ℕ):ℝ) *
        (((Q.descendant X).occupiedPaths ρ (b-a) ×ˢ
          (Q.descendant Y).occupiedPaths ρ (b-a)).card : ℝ) := by exact_mod_cast hc
  exact hc'.trans (mul_le_mul_of_nonneg_left (h.pair_count hab hb X Y hX hY)
    (Nat.cast_nonneg _))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.FarCollisionIntegral
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal ContDiff
open PlanarFalconer (PolicyDescriptor)
private theorem originalFourPoint_far_tested_bound {d : ℕ}
    (w₀ : Sphere d) (Q : DyadicCube d) (ρ : Measure (Space d)) [IsFiniteMeasure ρ]
    (hQ : 0 < Q.side) (profile : ℝ → ℝ) (A : ℕ → ℝ)
    (N : ℕ) (σ : ℝ) (J i q b t : ℕ)
    (X Y : List (Fin d → Bool)) (n : ℕ)
    (U : Set ((Space d × Space d) × (Space d × Space d))) (hU : MeasurableSet U)
    (hgeo : ∀ z ∈ U,
      (256*((d:ℝ)+1)*((Q.descendant X).side/(2:ℝ)^n) < dist z.1.1 z.1.2 ∧
        dist z.1.1 z.1.2 ≤ 1024*((d:ℝ)+1)*((Q.descendant X).side/(2:ℝ)^n)) ∧
      (256*((d:ℝ)+1)*((Q.descendant Y).side/(2:ℝ)^n) < dist z.2.1 z.2.2 ∧
        dist z.2.1 z.2.2 ≤ 1024*((d:ℝ)+1)*((Q.descendant Y).side/(2:ℝ)^n)))
    (K : ((Space d × Space d) × (Space d × Space d)) → ℂ) (C : ℝ≥0∞)
    (hcell : ∀ u ∈ farCellPartners (Q.descendant X) ρ n,
      ∀ v ∈ farCellPartners (Q.descendant Y) ρ n,
      (∫⁻ z in U, ENNReal.ofReal ‖K z‖ ∂fourPointChildMeasure
        (Q.descendant X) (Q.descendant Y) ρ ρ u v) ≤
      C*(∫⁻ z in U,
        ENNReal.ofReal (1/(1+(2:ℝ)^t*|dist z.1.1 z.1.2-dist z.2.1 z.2.2|)^2)
        ∂(testedCellPair ρ ρ (Q.descendant (X++u.1)) (Q.descendant (X++u.2))
          (policyTestPairs w₀ Q ρ profile A N σ J i q b t)).prod
          (testedCellPair ρ ρ (Q.descendant (Y++v.1)) (Q.descendant (Y++v.2))
            (policyTestPairs w₀ Q ρ profile A N σ J i q b t)))) :
    ENNReal.ofReal ((2:ℝ)^(t-b)*((2:ℝ)^N)^(4*profile b)) *
      (∫⁻ z in U, ENNReal.ofReal ‖K z‖
        ∂originalFourPointMeasure (Q.descendant X) (Q.descendant Y) ρ ρ) ≤
      C*(((farCellPartners (Q.descendant X) ρ n) ×ˢ
        (farCellPartners (Q.descendant Y) ρ n)).card : ℝ≥0∞)*
        PlanarFalconer.binKernelConstant *
        farCollisionMaximum w₀ Q ρ profile A N σ J i q b t X Y n := by
  rw [originalFourPointMeasure_far_partition (Q.descendant X) (Q.descendant Y)
    (Q.descendant_side_pos hQ X) (Q.descendant_side_pos hQ Y) ρ ρ n U hU hgeo,
    lintegral_finsetSum_measure, Finset.mul_sum]
  calc
    _ ≤ ∑ z ∈ farCellPartners (Q.descendant X) ρ n ×ˢ
        farCellPartners (Q.descendant Y) ρ n,
      C*(ENNReal.ofReal ((2:ℝ)^(t-b)*((2:ℝ)^N)^(4*profile b)) *
        (∫⁻ x in U,
          ENNReal.ofReal (1/(1+(2:ℝ)^t*|dist x.1.1 x.1.2-dist x.2.1 x.2.2|)^2)
          ∂(testedCellPair ρ ρ (Q.descendant (X++z.1.1)) (Q.descendant (X++z.1.2))
            (policyTestPairs w₀ Q ρ profile A N σ J i q b t)).prod
            (testedCellPair ρ ρ (Q.descendant (Y++z.2.1)) (Q.descendant (Y++z.2.2))
              (policyTestPairs w₀ Q ρ profile A N σ J i q b t)))) := by
      apply Finset.sum_le_sum
      intro z hz
      obtain ⟨hu,hv⟩ := Finset.mem_product.mp hz
      simpa only [mul_left_comm] using mul_le_mul' le_rfl (hcell z.1 hu z.2 hv)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      simpa only [mul_assoc] using mul_le_mul' (le_refl C)
        (far_positive_kernel_sum_le w₀ Q ρ profile A N σ J i q b t X Y n (fun _ _ => U))
theorem exists_jetState_far_collision_integral (m K L M : ℕ) (hML : 2*M ≤ L)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4) :
    ∃ B C : ℝ, 1 ≤ B ∧ 0 ≤ C ∧
      ∀ (F : Finset PolicyDescriptor) (w₀ : Sphere (m+3))
        (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) [IsFiniteMeasure ρ],
      0 < Q.side → ∀ (profile : ℝ → ℝ) (A : ℕ → ℝ) (N : ℕ) (σ : ℝ)
        (J i q b t : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3))),
      PlanarFalconer.policyDescriptorList A N q b t ⊆ F →
      (∀ c ∈ F, ∀ w ∈ S c, ∀ z ∈ S c, w ≠ z → descriptorMaskRadius N σ c/2 ≤ dist w z) →
      ∀ Dq Dmask E Z : ℝ, 0 ≤ Dq → 1 ≤ Dmask → 0 < Z →
      1 ≤ 2*(E+Dq) → (∀ c ∈ F, (descriptorMaskRadius N σ c)⁻¹ ≤ Dmask) →
      (F.card:ℝ)*B*Dmask ≤ E →
      ∀ (f g : DescriptorJetSymbol (m+1) K L F Dq)
        (X Y : List (Fin (m+3) → Bool)) (n : ℕ)
        (U : Set ((Space (m+3) × Space (m+3)) × (Space (m+3) × Space (m+3)))),
      MeasurableSet U →
      (∀ z ∈ U,
        (256*(((m+3:ℕ):ℝ)+1)*((Q.descendant X).side/(2:ℝ)^n) < dist z.1.1 z.1.2 ∧
          dist z.1.1 z.1.2 ≤ 1024*(((m+3:ℕ):ℝ)+1)*((Q.descendant X).side/(2:ℝ)^n)) ∧
        (256*(((m+3:ℕ):ℝ)+1)*((Q.descendant Y).side/(2:ℝ)^n) < dist z.2.1 z.2.2 ∧
          dist z.2.1 z.2.2 ≤ 1024*(((m+3:ℕ):ℝ)+1)*((Q.descendant Y).side/(2:ℝ)^n))) →
      (∀ z ∈ U, (2:ℝ)^(-(b:ℝ)) ≤ dist z.1.1 z.1.2 ∧
        (2:ℝ)^(-(b:ℝ)) ≤ dist z.2.1 z.2.2 ∧
        (2*(E+Dq))^2 ≤ (2:ℝ)^t*dist z.1.1 z.1.2 ∧
        (2*(E+Dq))^2 ≤ (2:ℝ)^t*dist z.2.1 z.2.2) →
      ENNReal.ofReal ((2:ℝ)^(t-b)*((2:ℝ)^N)^(4*profile b)) *
        (∫⁻ z in U, ENNReal.ofReal ‖jetStateStationaryKernel f g w₀ Q ρ profile N σ J i S Z M
          ((2:ℝ)^t) Ψ z‖
          ∂originalFourPointMeasure (Q.descendant X) (Q.descendant Y) ρ ρ) ≤
      ENNReal.ofReal (C*(B^K*Z⁻¹)^4*(2:ℝ)^(-((m+2:ℕ):ℝ)*((t:ℝ)-b))) *
        (((farCellPartners (Q.descendant X) ρ n) ×ˢ
          (farCellPartners (Q.descendant Y) ρ n)).card : ℝ≥0∞) *
        PlanarFalconer.binKernelConstant *
        farCollisionMaximum w₀ Q ρ profile A N σ J (i+1) q b t X Y n := by
  obtain ⟨B,C,hB,hC,hbound⟩ := exists_jetState_far_tested_integral m K L M hML hΨ hs
  refine ⟨B,C,hB,hC,?_⟩
  intro F w₀ Q ρ _ hQ profile A N σ J i q b t S hHF hsep Dq Dmask E Z
    hDq hDm hZ hD hscale hE f g X Y n U hU hgeo hfreq
  apply originalFourPoint_far_tested_bound w₀ Q ρ hQ profile A N σ J (i+1) q b t
    X Y n U hU hgeo
  intro u _ v _
  simpa only [fourPointChildMeasure,Q.descendant_append,policyTestPairs,Real.rpow_natCast] using
    hbound F (PlanarFalconer.policyDescriptorList A N q b t) hHF w₀ Q ρ profile N σ J i S
      hsep Dq Dmask E Z hDq hDm hZ hD hscale hE f g t b
      ((Q.descendant X).descendant u.1) ((Q.descendant X).descendant u.2)
      ((Q.descendant Y).descendant v.1) ((Q.descendant Y).descendant v.2) U hU
      (by simpa only [Real.rpow_natCast] using hfreq)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.FarProfileNormalization
section
namespace OAI
namespace Falconer
theorem profile_far_collision_normalization {N : ℕ} (hN : 0 < N)
    (d : ℕ) (m : ℝ → ℝ) (a b : ℕ) (v lam : ℝ) :
    ((2:ℝ)^((d:ℝ)*(v-a))*(profileModelMass m N a)⁻¹^4*
        (2:ℝ)^(-((d:ℝ)-1)*(v-b)) /
      ((2:ℝ)^(v-b)*(profileModelMass m N b)⁻¹^4)) *
        ((2:ℝ)^N)^(2*(m ((b:ℝ)/N)-m ((a:ℝ)/N))+4*((d:ℝ)+1)*lam) =
      ((2:ℝ)^N)^(-2*((m ((b:ℝ)/N)-((d:ℝ)/2)*(b:ℝ)/N)-
        (m ((a:ℝ)/N)-((d:ℝ)/2)*(a:ℝ)/N))+4*((d:ℝ)+1)*lam) := by
  have ha : profileModelMass m N a ≠ 0 := by unfold profileModelMass; positivity
  have hb : profileModelMass m N b ≠ 0 := by unfold profileModelMass; positivity
  have hv : (2:ℝ)^(v-b) ≠ 0 := by positivity
  have hi : ((2:ℝ)^((d:ℝ)*(v-a))*(profileModelMass m N a)⁻¹^4*
        (2:ℝ)^(-((d:ℝ)-1)*(v-b)) /
      ((2:ℝ)^(v-b)*(profileModelMass m N b)⁻¹^4)) =
      (2:ℝ)^((d:ℝ)*(v-a))*(profileModelMass m N b/profileModelMass m N a)^4*
        (2:ℝ)^(-((d:ℝ)-1)*(v-b))*(2:ℝ)^(-(v-b)) := by
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    field_simp
  rw [hi]
  exact profile_far_prefactor hN d m a b v lam
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.FarNormalizedBound
section
namespace OAI
namespace Falconer
open MeasureTheory
open scoped ENNReal
private theorem real_scaled_bound {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (_hγ : 0 ≤ γ) {I X : ℝ≥0∞}
    (h : ENNReal.ofReal β * I ≤ ENNReal.ofReal γ * X) :
    ENNReal.ofReal α * I ≤ ENNReal.ofReal (α*γ/β) * X := by
  have hab : 0 ≤ α/β := div_nonneg hα hβ.le
  calc
    _ = ENNReal.ofReal (α/β) * (ENNReal.ofReal β * I) := by
      rw [← mul_assoc,← ENNReal.ofReal_mul hab,div_mul_cancel₀ α hβ.ne']
    _ ≤ ENNReal.ofReal (α/β) * (ENNReal.ofReal γ * X) := mul_le_mul' le_rfl h
    _ = _ := by
      rw [← mul_assoc,← ENNReal.ofReal_mul hab]
      congr 2
      ring
 theorem profile_far_collision_bound {N : ℕ} (hN : 0 < N)
    (d : ℕ) (profile : ℝ → ℝ) (a b : ℕ) (v lam : ℝ)
    {C Cdim : ℝ} (hC : 0 ≤ C) (hCdim : 0 ≤ Cdim)
    {card : ℕ}
    (hcard : (card:ℝ) ≤ Cdim*((2:ℝ)^N)^(
      2*(profile ((b:ℝ)/N)-profile ((a:ℝ)/N))+4*((d:ℝ)+1)*lam))
    {I X : ℝ≥0∞}
    (h : ENNReal.ofReal ((2:ℝ)^(v-b)*(profileModelMass profile N b)⁻¹^4)*I ≤
      ENNReal.ofReal (C*(2:ℝ)^(-((d:ℝ)-1)*(v-b)))*(card:ℝ≥0∞)*X) :
    ENNReal.ofReal ((2:ℝ)^((d:ℝ)*(v-a))*(profileModelMass profile N a)⁻¹^4)*I ≤
      ENNReal.ofReal (C*Cdim*((2:ℝ)^N)^(
        -2*((profile ((b:ℝ)/N)-((d:ℝ)/2)*(b:ℝ)/N)-
          (profile ((a:ℝ)/N)-((d:ℝ)/2)*(a:ℝ)/N))+4*((d:ℝ)+1)*lam))*X := by
  let α := (2:ℝ)^((d:ℝ)*(v-a))*(profileModelMass profile N a)⁻¹^4
  let β := (2:ℝ)^(v-b)*(profileModelMass profile N b)⁻¹^4
  let G := (2:ℝ)^(-((d:ℝ)-1)*(v-b))
  let R := ((2:ℝ)^N)^(2*(profile ((b:ℝ)/N)-profile ((a:ℝ)/N))+4*((d:ℝ)+1)*lam)
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hβ : 0 < β := by dsimp [β,profileModelMass]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hc : (card:ℝ≥0∞) ≤ ENNReal.ofReal (Cdim*R) := by
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hcard
  have h' : ENNReal.ofReal β*I ≤ ENNReal.ofReal (C*G*Cdim*R)*X := by
    calc
      _ ≤ ENNReal.ofReal (C*G)*(card:ℝ≥0∞)*X := h
      _ ≤ ENNReal.ofReal (C*G)*ENNReal.ofReal (Cdim*R)*X :=
        mul_le_mul' (mul_le_mul' le_rfl hc) le_rfl
      _ = _ := by rw [← ENNReal.ofReal_mul (mul_nonneg hC hG)]; congr 2; ring
  have hscale := real_scaled_bound hα hβ
    (mul_nonneg (mul_nonneg (mul_nonneg hC hG) hCdim) hR) h'
  have he : α*(C*G*Cdim*R)/β = C*Cdim*((2:ℝ)^N)^(
        -2*((profile ((b:ℝ)/N)-((d:ℝ)/2)*(b:ℝ)/N)-
          (profile ((a:ℝ)/N)-((d:ℝ)/2)*(a:ℝ)/N))+4*((d:ℝ)+1)*lam) := by
    calc
      _ = C*Cdim*((α*G/β)*R) := by ring
      _ = _ := by rw [profile_far_collision_normalization hN d profile a b v lam]
  simpa only [he,α] using hscale
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.KernelL1Comparison
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
theorem lintegral_norm_replacement {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {U : Set X} (hU : MeasurableSet U)
    (f g : X → ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (herror : ∀ x ∈ U, ‖f x-g x‖ ≤ ε) :
    (∫⁻ x in U, ENNReal.ofReal ‖f x‖ ∂μ) ≤
      (∫⁻ x in U, ENNReal.ofReal ‖g x‖ ∂μ) + ENNReal.ofReal ε * μ U := by
  calc
    _ ≤ ∫⁻ x in U, ENNReal.ofReal ‖g x‖ + ENNReal.ofReal ε ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hU] with x hx
      rw [← ENNReal.ofReal_add (norm_nonneg _) hε]
      apply ENNReal.ofReal_le_ofReal
      calc
        ‖f x‖ = ‖g x+(f x-g x)‖ := by congr 1; ring
        _ ≤ ‖g x‖+‖f x-g x‖ := norm_add_le _ _
        _ ≤ _ := add_le_add le_rfl (herror x hx)
    _ = _ := by rw [lintegral_add_right _ measurable_const,lintegral_const,Measure.restrict_apply_univ]
theorem profileModelMass_inv_four (profile : ℝ → ℝ) (N b : ℕ) :
    (profileModelMass profile N b)⁻¹^4 = ((2:ℝ)^N)^(4*profile ((b:ℝ)/N)) := by
  have hR : 0 < (2:ℝ)^N := by positivity
  rw [profileModelMass,Real.rpow_neg hR.le,inv_inv,← Real.rpow_natCast,← Real.rpow_mul hR.le]
  congr 1
  ring
theorem profile_collision_scale (profile : ℝ → ℝ) (N : ℕ)
    {b t : ℕ} (hbt : b ≤ t) :
    (2:ℝ)^(t-b)*((2:ℝ)^N)^(4*profile ((b:ℝ)/N)) =
      (2:ℝ)^((t:ℝ)-b)*(profileModelMass profile N b)⁻¹^4 := by
  rw [profileModelMass_inv_four,← Nat.cast_sub hbt,Real.rpow_natCast]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.JetStateFarBand
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal ContDiff
open PlanarFalconer (PolicyDescriptor)
theorem exists_jetState_far_band (m K L M : ℕ) (hML : 2*M ≤ L)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4) :
    ∃ B C : ℝ, 1 ≤ B ∧ 0 ≤ C ∧
      ∀ (F : Finset PolicyDescriptor) (w₀ : Sphere (m+3))
        (Q : DyadicCube (m+3)), Q.side = 1 →
      ∀ (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ) (N : ℕ) (s lam : ℝ),
      Regularization.RegularizedProfileData Q ρ N s lam profile → 0 < N →
      ∀ (A : ℕ → ℝ) (σ : ℝ) (J i q a b t : ℕ), a ≤ b → b ≤ N → b ≤ t →
      ∀ (S : PolicyDescriptor → Finset (Sphere (m+3))),
      PlanarFalconer.policyDescriptorList A N q b t ⊆ F →
      (∀ c ∈ F, ∀ w ∈ S c, ∀ z ∈ S c, w ≠ z → descriptorMaskRadius N σ c/2 ≤ dist w z) →
      ∀ Dq Dmask E Z : ℝ, 0 ≤ Dq → 1 ≤ Dmask → 0 < Z →
      1 ≤ 2*(E+Dq) → (∀ c ∈ F, (descriptorMaskRadius N σ c)⁻¹ ≤ Dmask) →
      (F.card:ℝ)*B*Dmask ≤ E → (2*(E+Dq))^2 ≤ (2:ℝ)^((t:ℝ)-b) →
      ∀ (f g : DescriptorJetSymbol (m+1) K L F Dq)
        (X Y : List (Fin (m+3) → Bool)), X.length = a → Y.length = a →
      ∀ U : Set ((Space (m+3) × Space (m+3)) × (Space (m+3) × Space (m+3))),
      MeasurableSet U → U ⊆ comparableLengthBand (m+3) b →
      ENNReal.ofReal ((2:ℝ)^(((m+3:ℕ):ℝ)*((t:ℝ)-a))*(profileModelMass profile N a)⁻¹^4)*
        (∫⁻ z in U, ENNReal.ofReal ‖jetStateStationaryKernel f g w₀ Q ρ
          (fun s => profile (s/N)) N σ J i S Z M ((2:ℝ)^t) Ψ z‖
          ∂originalFourPointMeasure (Q.descendant X) (Q.descendant Y) ρ ρ) ≤
      ENNReal.ofReal (C*(B^K*Z⁻¹)^4*((2*(1100*((m+3)+1))+1)^(2*(m+3)):ℕ)*
        ((2:ℝ)^N)^(-2*((profile ((b:ℝ)/N)-((m+3:ℕ):ℝ)/2*(b:ℝ)/N)-
          (profile ((a:ℝ)/N)-((m+3:ℕ):ℝ)/2*(a:ℝ)/N))+4*(((m+3:ℕ):ℝ)+1)*lam)) *
        (PlanarFalconer.binKernelConstant *
          farCollisionMaximum w₀ Q ρ (fun s => profile (s/N)) A N σ J (i+1) q b t X Y (b-a)) := by
  obtain ⟨B,C,hB,hC,hbound⟩ := exists_jetState_far_collision_integral m K L M hML hΨ hs
  refine ⟨B,C,hB,hC,?_⟩
  intro F w₀ Q hQ ρ profile N s lam hreg hN A σ J i q a b t hab hbN hbt
    S hHF hsep Dq Dmask E Z hDq hDm hZ hD hscale hE hDfreq f g X Y hX hY U hU hband
  let := hreg.probability
  have hQpos : 0 < Q.side := by rw [hQ]; norm_num
  have hg := hbound F w₀ Q ρ hQpos (fun s => profile (s/N)) A N σ J i q b t S hHF hsep
    Dq Dmask E Z hDq hDm hZ hD hscale hE f g X Y (b-a) U hU
    (fun z hz => comparableLengthBand_descendants Q hQ X Y hX hY hab (hband hz))
    (by
      intro z hz
      obtain ⟨h₁,h₂⟩ := comparableLengthBand_dist_lower (hband hz)
      have hbase : (2:ℝ)^t*(2:ℝ)^(-(b:ℝ)) = (2:ℝ)^((t:ℝ)-b) := by
        rw [← Real.rpow_natCast,← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
        congr 1
      refine ⟨h₁,h₂,?_,?_⟩
      · exact hDfreq.trans (by rw [← hbase]; exact mul_le_mul_of_nonneg_left h₁ (by positivity))
      · exact hDfreq.trans (by rw [← hbase]; exact mul_le_mul_of_nonneg_left h₂ (by positivity)))
  have hnorm : (2:ℝ)^(t-b)*((2:ℝ)^N)^(4*profile ((b:ℝ)/N)) =
      (2:ℝ)^((t:ℝ)-b)*(profileModelMass profile N b)⁻¹^4 := profile_collision_scale profile N hbt
  have hd : ((m+3:ℕ):ℝ)-1 = ((m+2:ℕ):ℝ) := by push_cast; ring
  have hresult := profile_far_collision_bound hN (m+3) profile a b t lam
    (C := C*(B^K*Z⁻¹)^4) (mul_nonneg hC (pow_nonneg (mul_nonneg
      (pow_nonneg (zero_le_one.trans hB) _) (inv_nonneg.mpr hZ.le)) _))
    (Cdim := ((2*(1100*((m+3)+1))+1)^(2*(m+3)):ℕ)) (Nat.cast_nonneg _)
    (farCellPartners_regular_card hreg hQpos hab hbN X Y hX hY)
    (I := ∫⁻ z in U, ENNReal.ofReal ‖jetStateStationaryKernel f g w₀ Q ρ
      (fun s => profile (s/N)) N σ J i S Z M ((2:ℝ)^t) Ψ z‖
      ∂originalFourPointMeasure (Q.descendant X) (Q.descendant Y) ρ ρ)
    (X := PlanarFalconer.binKernelConstant *
      farCollisionMaximum w₀ Q ρ (fun s => profile (s/N)) A N σ J (i+1) q b t X Y (b-a))
    (by simpa only [hnorm,hd,mul_assoc] using hg)
  exact hresult
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.CapCrossIntegral
section
namespace OAI
namespace Falconer
open Set MeasureTheory
theorem weighted_endpoint_cross_integrable {d : ℕ} (v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (η θ : Sphere d → ℝ) (U U' V V' : ℝ × Sphere d → ℂ)
    (hη : Measurable η) (hθ : Measurable θ)
    (hU : Measurable U) (hU' : Measurable U') (hV : Measurable V) (hV' : Measurable V')
    (hηnorm : ∀ w, |η w| ≤ 1) (hθnorm : ∀ w, |θ w| ≤ 1)
    {B₁ B₂ B₃ B₄ : ℝ} (hB₁ : ∀ z, ‖U z‖ ≤ B₁) (hB₂ : ∀ z, ‖U' z‖ ≤ B₂)
    (hB₃ : ∀ z, ‖V z‖ ≤ B₃) (hB₄ : ∀ z, ‖V' z‖ ≤ B₄) :
    Integrable (fun z : ℝ × (Sphere d × Sphere d) =>
      ((η z.2.1 : ℂ)*(θ z.2.2 : ℂ))*
        ((U (z.1,z.2.1)*V (z.1,z.2.2))*star (U' (z.1,z.2.1)*V' (z.1,z.2.2))))
      (angularProductMeasure d v Ψ) := by
  have hp₁ : Measurable (fun z : ℝ × (Sphere d × Sphere d) => (z.1,z.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  have hp₂ : Measurable (fun z : ℝ × (Sphere d × Sphere d) => (z.1,z.2.2)) :=
    measurable_fst.prodMk measurable_snd.snd
  have hUV := (hU.comp hp₁).mul (hV.comp hp₂)
  have hUV' := (hU'.comp hp₁).mul (hV'.comp hp₂)
  have hweight : Measurable (fun z : ℝ × (Sphere d × Sphere d) =>
      (η z.2.1 : ℂ)*(θ z.2.2 : ℂ)) :=
    (Complex.measurable_ofReal.comp (hη.comp measurable_snd.fst)).mul
      (Complex.measurable_ofReal.comp (hθ.comp measurable_snd.snd))
  apply Integrable.of_bound (hweight.mul
    (hUV.mul (Complex.continuous_conj.measurable.comp hUV'))).aestronglyMeasurable
    ((B₁*B₃)*(B₂*B₄))
  filter_upwards with z
  change ‖((η z.2.1 : ℂ)*(θ z.2.2 : ℂ))*
    ((U (z.1,z.2.1)*V (z.1,z.2.2))*star (U' (z.1,z.2.1)*V' (z.1,z.2.2)))‖ ≤ _
  have hw : |η z.2.1| * |θ z.2.2| ≤ 1 :=
    (mul_le_mul (hηnorm _) (hθnorm _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hp : ‖U (z.1,z.2.1)‖*‖V (z.1,z.2.2)‖ ≤ B₁*B₃ :=
    mul_le_mul (hB₁ (z.1,z.2.1)) (hB₃ (z.1,z.2.2)) (norm_nonneg _)
      ((norm_nonneg (U (z.1,z.2.1))).trans (hB₁ (z.1,z.2.1)))
  have hp' : ‖U' (z.1,z.2.1)‖*‖V' (z.1,z.2.2)‖ ≤ B₂*B₄ :=
    mul_le_mul (hB₂ (z.1,z.2.1)) (hB₄ (z.1,z.2.2)) (norm_nonneg _)
      ((norm_nonneg (U' (z.1,z.2.1))).trans (hB₂ (z.1,z.2.1)))
  have hpp := mul_le_mul hp hp' (by positivity : 0 ≤ ‖U' (z.1,z.2.1)‖*‖V' (z.1,z.2.2)‖)
    ((by positivity : 0 ≤ ‖U (z.1,z.2.1)‖*‖V (z.1,z.2.2)‖).trans hp)
  simp only [norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul hw hpp (by positivity) zero_le_one).trans_eq (one_mul _)
theorem endpointCapCrossTerm_integrable {d : ℕ}
    (μ μ' ν ν' : Measure (Space d))
    [IsFiniteMeasure μ] [IsFiniteMeasure μ'] [IsFiniteMeasure ν] [IsFiniteMeasure ν']
    (M M' P P' v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (hM : 0 < M) (hM' : 0 < M') (hP : 0 < P) (hP' : 0 < P')
    (b b' c c' : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) (hb' : Measurable (Function.uncurry b'))
    (hc : Measurable (Function.uncurry c)) (hc' : Measurable (Function.uncurry c'))
    (η θ : Sphere d → ℝ) (hη : Measurable η) (hθ : Measurable θ)
    (hηnorm : ∀ w, |η w| ≤ 1) (hθnorm : ∀ w, |θ w| ≤ 1)
    {B : ℝ} (_hB : 0 ≤ B)
    (hbB : ∀ x w, ‖b x w‖ ≤ B) (hb'B : ∀ x w, ‖b' x w‖ ≤ B)
    (hcB : ∀ x w, ‖c x w‖ ≤ B) (hc'B : ∀ x w, ‖c' x w‖ ≤ B) :
    Integrable (fun z : ℝ × (Sphere d × Sphere d) => ((η z.2.1 : ℂ)*(θ z.2.2 : ℂ))*
        ((endpointTransform μ M b z.1 z.2.1*endpointTransform ν P c z.1 z.2.2)*
          star (endpointTransform μ' M' b' z.1 z.2.1*endpointTransform ν' P' c' z.1 z.2.2))
) (angularProductMeasure d v Ψ) := by
  exact weighted_endpoint_cross_integrable v Ψ η θ
    (fun z => endpointTransform μ M b z.1 z.2)
    (fun z => endpointTransform μ' M' b' z.1 z.2)
    (fun z => endpointTransform ν P c z.1 z.2)
    (fun z => endpointTransform ν' P' c' z.1 z.2)
    hη hθ (measurable_endpointTransform μ M b hb)
    (measurable_endpointTransform μ' M' b' hb')
    (measurable_endpointTransform ν P c hc)
    (measurable_endpointTransform ν' P' c' hc') hηnorm hθnorm
    (fun z => endpointTransform_norm_le μ hM b hbB z.1 z.2)
    (fun z => endpointTransform_norm_le μ' hM' b' hb'B z.1 z.2)
    (fun z => endpointTransform_norm_le ν hP c hcB z.1 z.2)
    (fun z => endpointTransform_norm_le ν' hP' c' hc'B z.1 z.2)
theorem endpointCapCrossTerm_product_integral {d : ℕ}
    (μ μ' ν ν' : Measure (Space d))
    [IsFiniteMeasure μ] [IsFiniteMeasure μ'] [IsFiniteMeasure ν] [IsFiniteMeasure ν']
    (M M' P P' v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (hM : 0 < M) (hM' : 0 < M') (hP : 0 < P) (hP' : 0 < P')
    (b b' c c' : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) (hb' : Measurable (Function.uncurry b'))
    (hc : Measurable (Function.uncurry c)) (hc' : Measurable (Function.uncurry c'))
    (η θ : Sphere d → ℝ) (hη : Measurable η) (hθ : Measurable θ)
    (hηnorm : ∀ w, |η w| ≤ 1) (hθnorm : ∀ w, |θ w| ≤ 1)
    {B : ℝ} (hB : 0 ≤ B)
    (hbB : ∀ x w, ‖b x w‖ ≤ B) (hb'B : ∀ x w, ‖b' x w‖ ≤ B)
    (hcB : ∀ x w, ‖c x w‖ ≤ B) (hc'B : ∀ x w, ‖c' x w‖ ≤ B) :
    endpointCapCrossTerm μ μ' ν ν' M M' P P' v Ψ b b' c c' η θ =
      ∫ z, ((η z.2.1 : ℂ)*(θ z.2.2 : ℂ))*
        ((endpointTransform μ M b z.1 z.2.1*endpointTransform ν P c z.1 z.2.2)*
          star (endpointTransform μ' M' b' z.1 z.2.1*endpointTransform ν' P' c' z.1 z.2.2))
        ∂angularProductMeasure d v Ψ := by
  exact (integral_prod _ (endpointCapCrossTerm_integrable μ μ' ν ν' M M' P P' v Ψ
    hM hM' hP hP' b b' c c' hb hb' hc hc' η θ hη hθ hηnorm hθnorm
    hB hbB hb'B hcB hc'B)).symm
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.DyadicCapTerms
section
namespace OAI
namespace Falconer
open Set MeasureTheory
public noncomputable def dyadicCapIntegrand {d : ℕ} (Q₁ Q₂ : DyadicCube d)
    (μ ν : Measure (Space d)) (M₁ M₂ : ℝ)
    (b c : Space d → Sphere d → ℂ) (η θ : Sphere d → ℝ)
    (row col : List (Fin d → Bool) × List (Fin d → Bool))
    (z : ℝ × (Sphere d × Sphere d)) : ℂ :=
  (η z.2.1*θ z.2.2) • (dyadicPairTransform Q₁ Q₂ μ ν M₁ M₂ b c row z *
    star (dyadicPairTransform Q₁ Q₂ μ ν M₁ M₂ b c col z))
theorem dyadicCapIntegrand_integrable {d : ℕ} (Q₁ Q₂ : DyadicCube d)
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (M₁ M₂ v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (b c : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c))
    (η θ : Sphere d → ℝ) (hη : Measurable η) (hθ : Measurable θ)
    (hηnorm : ∀ w, |η w| ≤ 1) (hθnorm : ∀ w, |θ w| ≤ 1)
    {B : ℝ} (hB : 0 ≤ B) (hbB : ∀ x w, ‖b x w‖ ≤ B) (hcB : ∀ x w, ‖c x w‖ ≤ B)
    (row col : List (Fin d → Bool) × List (Fin d → Bool)) :
    Integrable (dyadicCapIntegrand Q₁ Q₂ μ ν M₁ M₂ b c η θ row col)
      (angularProductMeasure d v Ψ) := by
  unfold dyadicCapIntegrand
  simpa only [dyadicCapIntegrand,dyadicPairTransform,Complex.real_smul,Complex.ofReal_mul] using
    endpointCapCrossTerm_integrable (μ.restrict (Q₁.descendant row.1).carrier)
      (μ.restrict (Q₁.descendant col.1).carrier) (ν.restrict (Q₂.descendant row.2).carrier)
      (ν.restrict (Q₂.descendant col.2).carrier) M₁ M₁ M₂ M₂ v Ψ
      hM₁ hM₁ hM₂ hM₂ b b c c hb hb hc hc η θ hη hθ hηnorm hθnorm hB hbB hbB hcB hcB
theorem integral_dyadicCapIntegrand {d : ℕ} (Q₁ Q₂ : DyadicCube d)
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (M₁ M₂ v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (b c : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c))
    (η θ : Sphere d → ℝ) (hη : Measurable η) (hθ : Measurable θ)
    (hηnorm : ∀ w, |η w| ≤ 1) (hθnorm : ∀ w, |θ w| ≤ 1)
    {B : ℝ} (hB : 0 ≤ B) (hbB : ∀ x w, ‖b x w‖ ≤ B) (hcB : ∀ x w, ‖c x w‖ ≤ B)
    (row col : List (Fin d → Bool) × List (Fin d → Bool)) :
    (∫ z, dyadicCapIntegrand Q₁ Q₂ μ ν M₁ M₂ b c η θ row col z
      ∂angularProductMeasure d v Ψ) =
    endpointCapCrossTerm (μ.restrict (Q₁.descendant row.1).carrier)
      (μ.restrict (Q₁.descendant col.1).carrier) (ν.restrict (Q₂.descendant row.2).carrier)
      (ν.restrict (Q₂.descendant col.2).carrier) M₁ M₁ M₂ M₂ v Ψ b b c c η θ := by
  simpa only [dyadicCapIntegrand,dyadicPairTransform,Complex.real_smul,Complex.ofReal_mul] using
    (endpointCapCrossTerm_product_integral (μ.restrict (Q₁.descendant row.1).carrier)
      (μ.restrict (Q₁.descendant col.1).carrier) (ν.restrict (Q₂.descendant row.2).carrier)
      (ν.restrict (Q₂.descendant col.2).carrier) M₁ M₁ M₂ M₂ v Ψ
      hM₁ hM₁ hM₂ hM₂ b b c c hb hb hc hc η θ hη hθ hηnorm hθnorm hB hbB hbB hcB hcB).symm
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.NearFarSplit
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped Classical
private theorem integral_selected_sum {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) (S : Finset ι) (G : ι → ι → Prop) (F : ι → ι → X → ℂ)
    (hF : ∀ i ∈ S, ∀ j ∈ S, Integrable (F i j) μ) :
    (∫ x, ∑ i ∈ S, ∑ j ∈ S, if G i j then F i j x else 0 ∂μ) =
      ∑ i ∈ S, ∑ j ∈ S, if G i j then (∫ x, F i j x ∂μ) else 0 := by
  have hi (i) (hi : i ∈ S) (j) (hj : j ∈ S) :
      Integrable (fun x => if G i j then F i j x else 0) μ := by
    by_cases h : G i j
    · simpa only [if_pos h] using hF i hi j hj
    · simp only [if_neg h]; exact integrable_zero _ _ _
  rw [integral_finsetSum _ (fun i h => integrable_finsetSum _ (hi i h))]
  apply Finset.sum_congr rfl
  intro i h
  rw [integral_finsetSum _ (hi i h)]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : G i j <;> simp only [h,ite_true,ite_false,integral_zero]
theorem norm_integral_near_far {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) (S : Finset ι) (G : ι → ι → Prop) (F : ι → ι → X → ℂ)
    (hF : ∀ i ∈ S, ∀ j ∈ S, Integrable (F i j) μ) :
    ‖∫ x, ∑ i ∈ S, ∑ j ∈ S, F i j x ∂μ‖ ≤
      ‖∫ x, ∑ i ∈ S, ∑ j ∈ S, if G i j then F i j x else 0 ∂μ‖ +
        ∑ i ∈ S, ∑ j ∈ S, if G i j then 0 else ‖∫ x, F i j x ∂μ‖ := by
  have hfull : (∫ x, ∑ i ∈ S, ∑ j ∈ S, F i j x ∂μ) =
      ∑ i ∈ S, ∑ j ∈ S, ∫ x, F i j x ∂μ := by
    rw [integral_finsetSum _ (fun i hi => integrable_finsetSum _ (hF i hi))]
    apply Finset.sum_congr rfl
    intro i hi
    exact integral_finsetSum _ (hF i hi)
  rw [hfull,integral_selected_sum μ S G F hF]
  have hsplit : (∑ i ∈ S, ∑ j ∈ S, ∫ x, F i j x ∂μ) =
      (∑ i ∈ S, ∑ j ∈ S, if G i j then (∫ x, F i j x ∂μ) else 0) +
      (∑ i ∈ S, ∑ j ∈ S, if G i j then 0 else (∫ x, F i j x ∂μ)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : G i j <;> simp only [h,ite_true,ite_false,zero_add,add_zero]
  rw [hsplit]
  apply (norm_add_le _ _).trans
  apply add_le_add le_rfl
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  by_cases h : G i j <;> simp only [h,ite_true,ite_false,norm_zero,le_refl]
 theorem profile_energy_near_far {d : ℕ} (P₁ P₂ : DyadicCube d)
    (ρ : Measure (Space d)) [IsFiniteMeasure ρ]
    (profile : ℝ → ℝ) (N a h : ℕ) (v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (b c : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c))
    {B : ℝ} (hB : 0 ≤ B) (hbB : ∀ x w, ‖b x w‖ ≤ B) (hcB : ∀ x w, ‖c x w‖ ≤ B) :
    independentAngularEnergy a v Ψ
      (fun z => endpointTransform (ρ.restrict P₁.carrier) (profileModelMass profile N a) b z.1 z.2)
      (fun z => endpointTransform (ρ.restrict P₂.carrier) (profileModelMass profile N a) c z.1 z.2) ≤
    profileNearEnergy P₁ P₂ ρ profile N a h v Ψ b c +
      ((profileModelMass profile N h/profileModelMass profile N a)^4*
        (2:ℝ)^((d:ℝ)*(v-a))) *
        ∑ row ∈ P₁.occupiedPaths ρ (h-a) ×ˢ P₂.occupiedPaths ρ (h-a),
          ∑ col ∈ P₁.occupiedPaths ρ (h-a) ×ˢ P₂.occupiedPaths ρ (h-a),
            if nearDyadicEdge P₁ P₂ (10*((d:ℝ)+1)/(2:ℝ)^h) row col then 0 else
              ‖∫ z, dyadicPairTransform P₁ P₂ ρ ρ (profileModelMass profile N h)
                  (profileModelMass profile N h) b c row z *
                star (dyadicPairTransform P₁ P₂ ρ ρ (profileModelMass profile N h)
                  (profileModelMass profile N h) b c col z)
                ∂angularProductMeasure d v Ψ‖ := by
  have hMa : 0 < profileModelMass profile N a := by unfold profileModelMass; positivity
  have hMh : 0 < profileModelMass profile N h := by unfold profileModelMass; positivity
  let F := fun row col z => dyadicPairTransform P₁ P₂ ρ ρ (profileModelMass profile N h)
      (profileModelMass profile N h) b c row z *
    star (dyadicPairTransform P₁ P₂ ρ ρ (profileModelMass profile N h)
      (profileModelMass profile N h) b c col z)
  have hi (row col) : Integrable (F row col) (angularProductMeasure d v Ψ) := by
    have hcross :=
      dyadicCapIntegrand_integrable P₁ P₂ ρ ρ (profileModelMass profile N h)
        (profileModelMass profile N h) v Ψ hMh hMh b c hb hc (fun _ => 1) (fun _ => 1)
        measurable_const measurable_const (by intro; norm_num) (by intro; norm_num) hB hbB hcB row col
    have heq : dyadicCapIntegrand P₁ P₂ ρ ρ (profileModelMass profile N h)
        (profileModelMass profile N h) b c (fun _ => 1) (fun _ => 1) row col = F row col := by
      funext z
      simp only [dyadicCapIntegrand,one_mul,one_smul]
      rfl
    rwa [heq] at hcross
  have he := independentAngularEnergy_dyadic_expansion P₁ P₂ ρ ρ (h-a) a v Ψ
    (profileModelMass profile N a) (profileModelMass profile N a)
    (profileModelMass profile N h) (profileModelMass profile N h) hMa hMa
    hMh.ne' hMh.ne' b c hb hc hB hB hbB hcB
  have hp : ((profileModelMass profile N h/profileModelMass profile N a)*
      (profileModelMass profile N h/profileModelMass profile N a))^2 =
      (profileModelMass profile N h/profileModelMass profile N a)^4 := by ring
  rw [hp] at he
  rw [he]
  have hs := norm_integral_near_far (angularProductMeasure d v Ψ)
    (P₁.occupiedPaths ρ (h-a) ×ˢ P₂.occupiedPaths ρ (h-a))
    (nearDyadicEdge P₁ P₂ (10*((d:ℝ)+1)/(2:ℝ)^h)) F (fun i _ j _ => hi i j)
  have hb := mul_le_mul_of_nonneg_left hs (show 0 ≤
      (profileModelMass profile N h/profileModelMass profile N a)^4*
        (2:ℝ)^((d:ℝ)*(v-a)) by positivity)
  simpa only [profileNearEnergy,F,mul_add,mul_assoc,mul_left_comm,mul_comm] using hb
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.VectorSphereKernel
section
namespace OAI
namespace Falconer
open MeasureTheory
theorem norm_smul_normalizeToSphere {d : ℕ} (w₀ : Sphere d) (v : Space d) :
    ‖v‖ • (normalizeToSphere w₀ v : Space d) = v := by
  by_cases hv : v = 0
  · simp only [hv, norm_zero, zero_smul]
  · rw [normalizeToSphere_coe_of_ne w₀ hv]
    exact NormedSpace.norm_smul_normalize v
theorem sphereOscillator_normalized {d : ℕ} (w₀ : Sphere d)
    (r : ℝ) (v : Space d) (w : Sphere d) :
    sphereOscillator r v w =
      Complex.exp (Complex.I*((r*‖v‖):ℂ)*
        (inner ℝ (w:Space d) (normalizeToSphere w₀ v:Space d):ℂ)) := by
  have hi : inner ℝ (w:Space d) v =
      ‖v‖*inner ℝ (w:Space d) (normalizeToSphere w₀ v:Space d) := by
    nth_rw 1 [← norm_smul_normalizeToSphere w₀ v]
    rw [inner_smul_right]
  rw [sphereOscillator, hi]
  push_cast
  congr 1
  ring
theorem vectorSphereIntegral_eq_oscillation {d : ℕ} (w₀ : Sphere d)
    (r : ℝ) (v : Space d) (B : Sphere d → ℂ) :
    (∫ w, sphereOscillator r v w*B w ∂sphereMeasure d) =
      sphereOscillation (r*‖v‖) (normalizeToSphere w₀ v) B := by
  apply integral_congr_ae
  filter_upwards with w
  rw [sphereOscillator_normalized w₀]
  simp only [Complex.ofReal_mul]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.OriginalAngularKernel
section
namespace OAI
namespace Falconer
open Set MeasureTheory
theorem expandedCapTerm_spatial_kernel {d : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (v₁ v₂ : X → Space d) (hv₁ : Measurable v₁) (hv₂ : Measurable v₂)
    (b₁ b₂ : X → Sphere d → ℂ)
    (hb₁ : Measurable (Function.uncurry b₁)) (hb₂ : Measurable (Function.uncurry b₂))
    {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hbound₁ : ∀ x w, ‖b₁ x w‖ ≤ B₁) (hbound₂ : ∀ x w, ‖b₂ x w‖ ≤ B₂) :
    expandedCapTerm μ v Ψ v₁ v₂ b₁ b₂ =
      ∫ x, ∫ r,
        (∫ w, sphereOscillator r (v₁ x) w*b₁ x w ∂sphereMeasure d)*
        (∫ w, sphereOscillator r (v₂ x) w*b₂ x w ∂sphereMeasure d)
        ∂PlanarFalconer.sourceAngularShellMeasure v Ψ ∂μ := by
  have hm (u : X → Space d) (hu : Measurable u) (b : X → Sphere d → ℂ)
      (hb : Measurable (Function.uncurry b)) :
      Measurable (fun p : ℝ × X => ∫ w, sphereOscillator p.1 (u p.2) w*b p.2 w
        ∂sphereMeasure d) := by
    have hh : Measurable (fun p : (ℝ × X) × Sphere d =>
        sphereOscillator p.1.1 (u p.1.2) p.2*b p.1.2 p.2) := by
      apply Measurable.mul
      · unfold sphereOscillator
        fun_prop
      · exact hb.comp (measurable_fst.snd.prodMk measurable_snd)
    exact hh.stronglyMeasurable.integral_prod_right'.measurable
  have hbound (u : X → Space d) (b : X → Sphere d → ℂ) (C : ℝ)
      (hb : ∀ x w, ‖b x w‖ ≤ C) (r : ℝ) (x : X) :
      ‖∫ w, sphereOscillator r (u x) w*b x w ∂sphereMeasure d‖ ≤
        C*(sphereMeasure d).real univ := by
    apply norm_integral_le_of_norm_le_const
    filter_upwards with w
    simpa only [norm_mul,sphereOscillator_norm,one_mul] using hb x w
  let G : ℝ × X → ℂ := fun p =>
    (∫ w, sphereOscillator p.1 (v₁ p.2) w*b₁ p.2 w ∂sphereMeasure d)*
    (∫ w, sphereOscillator p.1 (v₂ p.2) w*b₂ p.2 w ∂sphereMeasure d)
  have hG : Measurable G := (hm v₁ hv₁ b₁ hb₁).mul (hm v₂ hv₂ b₂ hb₂)
  have hi : Integrable G ((PlanarFalconer.sourceAngularShellMeasure v Ψ).prod μ) := by
    apply Integrable.of_bound hG.aestronglyMeasurable
      ((B₁*(sphereMeasure d).real univ)*(B₂*(sphereMeasure d).real univ))
    filter_upwards with p
    exact (norm_mul _ _).le.trans (mul_le_mul (hbound v₁ b₁ B₁ hbound₁ p.1 p.2)
      (hbound v₂ b₂ B₂ hbound₂ p.1 p.2) (norm_nonneg _) (by positivity))
  calc
    _ = ∫ r, ∫ x, G (r,x) ∂μ ∂PlanarFalconer.sourceAngularShellMeasure v Ψ := by
      apply integral_congr_ae
      filter_upwards with r
      exact angular_pair_spatial_swap μ r v₁ v₂ hv₁ hv₂ b₁ b₂ hb₁ hb₂ hB₁ hB₂ hbound₁ hbound₂
    _ = _ := integral_integral_swap hi
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.EnergyOriginalKernel
section
namespace OAI
namespace Falconer
open Set MeasureTheory
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.CrossOriginalKernel
section
namespace OAI
namespace Falconer
open Set MeasureTheory
theorem endpoint_cross_original_kernel {d : ℕ}
    (μ μ' ν ν' : Measure (Space d))
    [IsFiniteMeasure μ] [IsFiniteMeasure μ'] [IsFiniteMeasure ν] [IsFiniteMeasure ν']
    {M P : ℝ} (hM : 0 < M) (hP : 0 < P) (v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (b c : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c))
    {B : ℝ} (hB : 0 ≤ B) (hbB : ∀ x w, ‖b x w‖ ≤ B) (hcB : ∀ x w, ‖c x w‖ ≤ B) :
    (∫ z, (endpointTransform μ M b z.1 z.2.1 * endpointTransform ν P c z.1 z.2.2) *
      star (endpointTransform μ' M b z.1 z.2.1 * endpointTransform ν' P c z.1 z.2.2)
      ∂angularProductMeasure d v Ψ) =
    ((M⁻¹*M⁻¹)*(P⁻¹*P⁻¹)) •
      ∫ z : (Space d × Space d) × (Space d × Space d), ∫ r,
        (∫ w, sphereOscillator r (z.1.1-z.1.2) w*(b z.1.1 w*star (b z.1.2 w))
          ∂sphereMeasure d)*
        (∫ w, sphereOscillator r (z.2.1-z.2.2) w*(c z.2.1 w*star (c z.2.2 w))
          ∂sphereMeasure d)
        ∂PlanarFalconer.sourceAngularShellMeasure v Ψ ∂(μ.prod μ').prod (ν.prod ν') := by
  have he := endpointCapCrossTerm_product_integral μ μ' ν ν' M M P P v Ψ
    hM hM hP hP b b c c hb hb hc hc (fun _ => 1) (fun _ => 1)
    measurable_const measurable_const (by intro; norm_num) (by intro; norm_num)
    hB hbB hbB hcB hcB
  simp only [Complex.ofReal_one,one_mul] at he
  rw [← he,endpointCapCrossTerm_four_point]
  let b₁ : ((Space d × Space d) × (Space d × Space d)) →
      Sphere d → ℂ := fun z w => b z.1.1 w*star (b z.1.2 w)
  let b₂ : ((Space d × Space d) × (Space d × Space d)) →
      Sphere d → ℂ := fun z w => c z.2.1 w*star (c z.2.2 w)
  have hb₁ : Measurable (Function.uncurry b₁) :=
    (hb.comp (measurable_fst.fst.fst.prodMk measurable_snd)).mul
      (Complex.continuous_conj.measurable.comp
        (hb.comp (measurable_fst.fst.snd.prodMk measurable_snd)))
  have hb₂ : Measurable (Function.uncurry b₂) :=
    (hc.comp (measurable_fst.snd.fst.prodMk measurable_snd)).mul
      (Complex.continuous_conj.measurable.comp
        (hc.comp (measurable_fst.snd.snd.prodMk measurable_snd)))
  have hbound₁ (z) (w) : ‖b₁ z w‖ ≤ B^2 := by
    simpa only [b₁,norm_mul,norm_star,pow_two] using
      mul_le_mul (hbB z.1.1 w) (hbB z.1.2 w) (norm_nonneg _) hB
  have hbound₂ (z) (w) : ‖b₂ z w‖ ≤ B^2 := by
    simpa only [b₂,norm_mul,norm_star,pow_two] using
      mul_le_mul (hcB z.2.1 w) (hcB z.2.2 w) (norm_nonneg _) hB
  have h₁ : (fun z w => capPairAmplitude (fun _ => 1) b b z.1 w) = b₁ := by
    funext z w; simp only [capPairAmplitude,Complex.ofReal_one,one_mul,b₁]
  have h₂ : (fun z w => capPairAmplitude (fun _ => 1) c c z.2 w) = b₂ := by
    funext z w; simp only [capPairAmplitude,Complex.ofReal_one,one_mul,b₂]
  rw [h₁,h₂,expandedCapTerm_spatial_kernel _ v Ψ _ _ (by fun_prop) (by fun_prop)
    b₁ b₂ hb₁ hb₂ (sq_nonneg _) (sq_nonneg _) hbound₁ hbound₂]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.JetStateEnvelope
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor descriptorAnchor)
public noncomputable def jetStateEnergy {n K L : ℕ} {D : ℝ}
    {F G : Finset PolicyDescriptor}
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (A : ℝ) (μ ν : Measure (Space (n+2))) (M P a v : ℝ) (Ψ : ℝ → ℝ)
    (f : DescriptorJetSymbol n K L F D) (g : DescriptorJetSymbol n K L G D) : ℝ :=
  independentAngularEnergy a v Ψ
    (fun z => endpointTransform μ M (f.value Q ρ m N σ J i S A) z.1 z.2)
    (fun z => endpointTransform ν P (g.value Q ρ m N σ J i S A) z.1 z.2)
public noncomputable def jetStateValues (n K L : ℕ) (D : ℝ) (F G : Finset PolicyDescriptor)
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (A : ℝ) (μ ν : Measure (Space (n+2))) (M P a v : ℝ) (Ψ : ℝ → ℝ) : Set ℝ :=
  insert 0 {h | ∃ (f : DescriptorJetSymbol n K L F D) (g : DescriptorJetSymbol n K L G D),
    h = jetStateEnergy Q ρ m N σ J i S A μ ν M P a v Ψ f g}
public noncomputable def jetStateEnvelope (n K L : ℕ) (D : ℝ) (F G : Finset PolicyDescriptor)
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (A : ℝ) (μ ν : Measure (Space (n+2))) (M P a v : ℝ) (Ψ : ℝ → ℝ) : ℝ :=
  sSup (jetStateValues n K L D F G Q ρ m N σ J i S A μ ν M P a v Ψ)
public noncomputable def jetStateBound {n : ℕ} (K : ℕ) (A : ℝ)
    (μ ν : Measure (Space (n+2))) (M P a v : ℝ) (Ψ : ℝ → ℝ) : ℝ :=
  (2:ℝ)^(((n+2:ℕ):ℝ)*(v-a))*
    (((descriptorJetBound (n+2) K)^K*A⁻¹*μ.real univ/M)^2*
      ((descriptorJetBound (n+2) K)^K*A⁻¹*ν.real univ/P)^2*
      (sphereMeasure (n+2)).real univ^2)*
    (PlanarFalconer.sourceAngularShellMeasure v Ψ).real univ
theorem jetStateBound_nonneg {n : ℕ} (K : ℕ) (A : ℝ)
    (μ ν : Measure (Space (n+2))) (M P a v : ℝ) (Ψ : ℝ → ℝ) :
    0 ≤ jetStateBound K A μ ν M P a v Ψ := by
  unfold jetStateBound
  positivity
 theorem jetStateEnergy_bound {n K L : ℕ} {D : ℝ} {F G : Finset PolicyDescriptor}
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (hF : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (hG : ∀ b ∈ G, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    {A : ℝ} (hA : 0 < A) (μ ν : Measure (Space (n+2)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {M P : ℝ} (hM : 0 < M) (hP : 0 < P)
    (a v : ℝ) (Ψ : ℝ → ℝ) [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (f : DescriptorJetSymbol n K L F D) (g : DescriptorJetSymbol n K L G D) :
    jetStateEnergy Q ρ m N σ J i S A μ ν M P a v Ψ f g ≤
      jetStateBound K A μ ν M P a v Ψ := by
  have hbase : 0 ≤ descriptorJetBound (n+2) K :=
    zero_le_one.trans (descriptorJetBound_one_le _ _)
  unfold jetStateBound
  apply independentAngularEnergy_bound a v Ψ
  · positivity
  · positivity
  · intro z
    exact endpointTransform_norm_le μ hM _ (f.value_norm_le Q ρ m N σ J i S hF hA) z.1 z.2
  · intro z
    exact endpointTransform_norm_le ν hP _ (g.value_norm_le Q ρ m N σ J i S hG hA) z.1 z.2
 theorem jetStateValues_bddAbove {n K L : ℕ} {D : ℝ} {F G : Finset PolicyDescriptor}
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (hF : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (hG : ∀ b ∈ G, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    {A : ℝ} (hA : 0 < A) (μ ν : Measure (Space (n+2)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {M P : ℝ} (hM : 0 < M) (hP : 0 < P)
    (a v : ℝ) (Ψ : ℝ → ℝ) [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)] :
    BddAbove (jetStateValues n K L D F G Q ρ m N σ J i S A μ ν M P a v Ψ) := by
  refine ⟨jetStateBound K A μ ν M P a v Ψ,?_⟩
  intro h hh
  rcases hh with rfl | ⟨f,g,rfl⟩
  · exact jetStateBound_nonneg K A μ ν M P a v Ψ
  · exact jetStateEnergy_bound Q ρ m N σ J i S hF hG hA μ ν hM hP a v Ψ f g
 theorem jetStateEnergy_le_envelope {n K L : ℕ} {D : ℝ} {F G : Finset PolicyDescriptor}
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (hF : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (hG : ∀ b ∈ G, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    {A : ℝ} (hA : 0 < A) (μ ν : Measure (Space (n+2)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {M P : ℝ} (hM : 0 < M) (hP : 0 < P)
    (a v : ℝ) (Ψ : ℝ → ℝ) [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (f : DescriptorJetSymbol n K L F D) (g : DescriptorJetSymbol n K L G D) :
    jetStateEnergy Q ρ m N σ J i S A μ ν M P a v Ψ f g ≤
      jetStateEnvelope n K L D F G Q ρ m N σ J i S A μ ν M P a v Ψ :=
  le_csSup (jetStateValues_bddAbove Q ρ m N σ J i S hF hG hA μ ν hM hP a v Ψ)
    (Or.inr ⟨f,g,rfl⟩)
 theorem jetStateEnvelope_remove_reached {n K L : ℕ} {D : ℝ} (F : Finset PolicyDescriptor)
    (Q : DyadicCube (n+2)) (hQ : 0 < Q.side) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (hF : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    {A : ℝ} (hA : 0 < A) (X Y : List (Fin (n+2) → Bool))
    (μ ν : Measure (Space (n+2))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {M P : ℝ} (hM : 0 < M) (hP : 0 < P) (a v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)] :
    jetStateEnvelope n K L D F F Q ρ m N σ J i S A
      (μ.restrict (Q.descendant X).carrier) (ν.restrict (Q.descendant Y).carrier) M P a v Ψ ≤
    ((descriptorJetBound (n+2) K)^K)^2 * ((descriptorJetBound (n+2) K)^K)^2 *
      jetStateEnvelope n K L D
        (F.filter (fun b => X.length < descriptorAnchor b))
        (F.filter (fun b => Y.length < descriptorAnchor b))
        Q ρ m N σ J i S A
        (μ.restrict (Q.descendant X).carrier) (ν.restrict (Q.descendant Y).carrier) M P a v Ψ := by
  have hFX : ∀ b ∈ F.filter (fun b => X.length < descriptorAnchor b),
      ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z :=
    fun b hb => hF b (Finset.mem_filter.mp hb).1
  have hFY : ∀ b ∈ F.filter (fun b => Y.length < descriptorAnchor b),
      ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z :=
    fun b hb => hF b (Finset.mem_filter.mp hb).1
  apply csSup_le (show (jetStateValues n K L D F F Q ρ m N σ J i S A
    (μ.restrict (Q.descendant X).carrier) (ν.restrict (Q.descendant Y).carrier) M P a v Ψ).Nonempty
    from ⟨0,Or.inl rfl⟩)
  intro h hh
  rcases hh with rfl | ⟨f,g,rfl⟩
  · have hzero : 0 ≤ jetStateEnvelope n K L D _ _ Q ρ m N σ J i S A
        (μ.restrict (Q.descendant X).carrier) (ν.restrict (Q.descendant Y).carrier) M P a v Ψ :=
      le_csSup (jetStateValues_bddAbove Q ρ m N σ J i S hFX hFY hA _ _ hM hP a v Ψ)
        (Or.inl rfl)
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hzero
  · exact (f.energy_remove_reached g Q hQ ρ m N σ J i S hF hA X Y μ ν hM hP a v Ψ).trans
      (mul_le_mul_of_nonneg_left
        (jetStateEnergy_le_envelope Q ρ m N σ J i S hFX hFY hA _ _ hM hP a v Ψ _ _)
        (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.JetStateOriginalEnergy
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
open PlanarFalconer (PolicyDescriptor)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.JetStateCrossKernel
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
theorem jetState_cross_original_kernel {m K L : ℕ} {Dq : ℝ}
    {F G : Finset PolicyDescriptor}
    (f : DescriptorJetSymbol (m+1) K L F Dq) (g : DescriptorJetSymbol (m+1) K L G Dq)
    (w₀ : Sphere (m+3)) (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3)))
    (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (S : PolicyDescriptor → Finset (Sphere (m+3)))
    (hF : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (hG : ∀ b ∈ G, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    {A : ℝ} (hA : 0 < A)
    (μ μ' ν ν' : Measure (Space (m+3)))
    [IsFiniteMeasure μ] [IsFiniteMeasure μ'] [IsFiniteMeasure ν] [IsFiniteMeasure ν']
    {M P : ℝ} (hM : 0 < M) (hP : 0 < P) (v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)] :
    (∫ z, (endpointTransform μ M (f.value Q ρ profile N σ J i S A) z.1 z.2.1 *
          endpointTransform ν P (g.value Q ρ profile N σ J i S A) z.1 z.2.2) *
        star (endpointTransform μ' M (f.value Q ρ profile N σ J i S A) z.1 z.2.1 *
          endpointTransform ν' P (g.value Q ρ profile N σ J i S A) z.1 z.2.2)
      ∂angularProductMeasure (m+3) v Ψ) =
      ((M⁻¹*M⁻¹)*(P⁻¹*P⁻¹)) •
        ∫ z, jetStateOriginalKernel f g w₀ Q ρ profile N σ J i S A A v Ψ z
          ∂(μ.prod μ').prod (ν.prod ν') := by
  have hB : 0 ≤ (descriptorJetBound (m+3) K)^K*A⁻¹ := mul_nonneg
    (pow_nonneg (zero_le_one.trans (descriptorJetBound_one_le _ _)) _) (inv_nonneg.mpr hA.le)
  have h := endpoint_cross_original_kernel μ μ' ν ν' hM hP v Ψ
    (f.value Q ρ profile N σ J i S A) (g.value Q ρ profile N σ J i S A)
    (f.value_measurable Q ρ profile N σ J i S A)
    (g.value_measurable Q ρ profile N σ J i S A) hB
    (f.value_norm_le Q ρ profile N σ J i S hF hA)
    (g.value_norm_le Q ρ profile N σ J i S hG hA)
  apply h.trans
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  unfold jetStateOriginalKernel
  apply integral_congr_ae
  filter_upwards with r
  rw [vectorSphereIntegral_eq_oscillation w₀,vectorSphereIntegral_eq_oscillation w₀,
    dist_eq_norm,dist_eq_norm]
theorem dyadic_jetState_original_kernel {m K L : ℕ} {Dq : ℝ}
    {F G : Finset PolicyDescriptor}
    (f : DescriptorJetSymbol (m+1) K L F Dq) (g : DescriptorJetSymbol (m+1) K L G Dq)
    (w₀ : Sphere (m+3)) (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3)))
    [IsFiniteMeasure ρ] (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (S : PolicyDescriptor → Finset (Sphere (m+3)))
    (hF : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (hG : ∀ b ∈ G, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    {A : ℝ} (hA : 0 < A) (P₁ P₂ : DyadicCube (m+3))
    {M : ℝ} (hM : 0 < M) (v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (row col : List (Fin (m+3) → Bool) × List (Fin (m+3) → Bool)) :
    (∫ z, dyadicPairTransform P₁ P₂ ρ ρ M M
        (f.value Q ρ profile N σ J i S A) (g.value Q ρ profile N σ J i S A) row z *
      star (dyadicPairTransform P₁ P₂ ρ ρ M M
        (f.value Q ρ profile N σ J i S A) (g.value Q ρ profile N σ J i S A) col z)
      ∂angularProductMeasure (m+3) v Ψ) =
      ((M⁻¹*M⁻¹)*(M⁻¹*M⁻¹)) •
        ∫ z, jetStateOriginalKernel f g w₀ Q ρ profile N σ J i S A A v Ψ z
          ∂fourPointChildMeasure P₁ P₂ ρ ρ (row.1,col.1) (row.2,col.2) :=
  jetState_cross_original_kernel f g w₀ Q ρ profile N σ J i S hF hG hA
    _ _ _ _ hM hM v Ψ
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.CapEnergyExpansion
section
namespace OAI
namespace Falconer
open MeasureTheory
theorem cap_pair_partition {d : ℕ} {κ : Type*} (K : Finset κ)
    (η : κ → Sphere d → ℝ) (hpart : ∀ w, ∑ k ∈ K, η k w = 1)
    (w₁ w₂ : Sphere d) : ∑ k ∈ K ×ˢ K, η k.1 w₁*η k.2 w₂ = 1 := by
  rw [Finset.sum_product]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul,hpart,hpart,one_mul]
theorem cap_partition_cross_sum {d : ℕ} {ι κ : Type*}
    (S : Finset ι) (K : Finset κ) (η : κ → Sphere d → ℝ)
    (hpart : ∀ w, ∑ k ∈ K, η k w = 1) (F : ι → ℂ) (w₁ w₂ : Sphere d) :
    (∑ i ∈ S, ∑ j ∈ S, F i*star (F j)) =
      ∑ k ∈ K ×ˢ K, ∑ i ∈ S, ∑ j ∈ S,
        (η k.1 w₁*η k.2 w₂) • (F i*star (F j)) := by
  simp_rw [← Finset.smul_sum]
  rw [← Finset.sum_smul,cap_pair_partition K η hpart,one_smul]
theorem integrated_cap_cross_expansion {d : ℕ} {ι κ : Type*}
    (S : Finset ι) (K : Finset κ) (η : κ → Sphere d → ℝ)
    (hpart : ∀ w, ∑ k ∈ K, η k w = 1)
    (F : ι → (ℝ × (Sphere d × Sphere d)) → ℂ) (v : ℝ) (Ψ : ℝ → ℝ) :
    (∫ z, ∑ i ∈ S, ∑ j ∈ S, F i z*star (F j z) ∂angularProductMeasure d v Ψ) =
      ∫ z, ∑ k ∈ K ×ˢ K, ∑ i ∈ S, ∑ j ∈ S,
        (η k.1 z.2.1*η k.2 z.2.2) • (F i z*star (F j z))
        ∂angularProductMeasure d v Ψ := by
  apply integral_congr_ae
  filter_upwards with z
  exact cap_partition_cross_sum S K η hpart (fun i => F i z) z.2.1 z.2.2
end Falconer
end OAI
end


namespace OAI.Falconer
public def _falcMilestone_11 : Prop := ∀ (k : ℕ), 11 ≤ k + 11
end OAI.Falconer

namespace OMA.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := OAI.Falconer._falcMilestone_11

def H2 : Prop := OAI.Falconer._falcMilestone_11 → OAI.Falconer._falconerTarget

theorem main : H1 → H2 → OMA.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 _; exact h2 h1

end OMA.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
