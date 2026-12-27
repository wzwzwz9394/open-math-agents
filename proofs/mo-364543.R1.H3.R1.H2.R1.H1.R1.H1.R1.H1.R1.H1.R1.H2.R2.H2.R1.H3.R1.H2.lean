import OMAReductions.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_364543

open MeasureTheory Set Real

namespace OMA.P_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1_H2

private noncomputable def cross (u v : E) : E :=
  WithLp.toLp 2 ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

private lemma inner_eq_sum3 (u v : E) :
    @inner ℝ E _ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma norm_sq_eq_sum3 (u : E) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum3]
  ring

private lemma cross_inner_left (u v : E) : @inner ℝ E _ (cross u v) u = 0 := by
  rw [inner_eq_sum3]
  simp [cross]
  ring

private lemma cross_inner_right (u v : E) : @inner ℝ E _ (cross u v) v = 0 := by
  rw [inner_eq_sum3]
  simp [cross]
  ring

private lemma cross_norm_sq (u v : E) :
    ‖cross u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - (@inner ℝ E _ u v) ^ 2 := by
  rw [norm_sq_eq_sum3, norm_sq_eq_sum3, norm_sq_eq_sum3, inner_eq_sum3]
  simp [cross]
  ring

private lemma exists_ortho_unit (w : E) (hw : ‖w‖ = 1) :
    ∃ u : E, ‖u‖ = 1 ∧ @inner ℝ E _ u w = 0 := by
  let e0 : E := WithLp.toLp 2 ![1, 0, 0]
  let e1 : E := WithLp.toLp 2 ![0, 1, 0]
  by_cases h0 : cross w e0 ≠ 0
  · refine ⟨‖cross w e0‖⁻¹ • cross w e0, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr h0),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
    · rw [inner_smul_left, RCLike.conj_to_real, cross_inner_left, mul_zero]
  · push Not at h0
    have h1 : cross w e1 ≠ 0 := by
      intro hc
      have hsq0 : ‖cross w e0‖ ^ 2 = 0 := by rw [h0]; simp
      have hsq1 : ‖cross w e1‖ ^ 2 = 0 := by rw [hc]; simp
      rw [norm_sq_eq_sum3] at hsq0 hsq1
      have hw1 := norm_sq_eq_sum3 w
      rw [hw] at hw1
      simp [cross, e0, e1] at hsq0 hsq1
      nlinarith
    refine ⟨‖cross w e1‖⁻¹ • cross w e1, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr h1),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h1)]
    · rw [inner_smul_left, RCLike.conj_to_real, cross_inner_left, mul_zero]

private noncomputable def mkOrthoBasis (e0 e1 : E)
    (h0 : ‖e0‖ = 1) (h1 : ‖e1‖ = 1) (h01 : @inner ℝ E _ e0 e1 = 0) : OrthonormalBasis (Fin 3) ℝ E := by
  let e2 : E := cross e0 e1
  have h2 : ‖e2‖ = 1 := by
    have hsq : ‖e2‖ ^ 2 = 1 := by
      rw [cross_norm_sq, h0, h1, h01]; ring
    nlinarith [norm_nonneg e2]
  have h02 : @inner ℝ E _ e0 e2 = 0 := by rw [real_inner_comm]; exact cross_inner_left e0 e1
  have h12 : @inner ℝ E _ e1 e2 = 0 := by rw [real_inner_comm]; exact cross_inner_right e0 e1
  have h10 : @inner ℝ E _ e1 e0 = 0 := by rw [real_inner_comm]; exact h01
  have h20 : @inner ℝ E _ e2 e0 = 0 := cross_inner_left e0 e1
  have h21 : @inner ℝ E _ e2 e1 = 0 := cross_inner_right e0 e1
  let v : Fin 3 → E := ![e0, e1, e2]
  have horth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [v, h0, h1, h2, h01, h02, h12, h10, h20, h21]
  have hli := horth.linearIndependent
  exact OrthonormalBasis.mkOfOrthogonalEqBot horth (by
    have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = 3 := by
      rw [finrank_span_eq_card hli]; simp
    have htop : Submodule.span ℝ (Set.range v) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hfin]; simp [E])
    rw [htop, Submodule.top_orthogonal_eq_bot])

private lemma mkOrthoBasis_repr_apply (e0 e1 : E)
    (h0 : ‖e0‖ = 1) (h1 : ‖e1‖ = 1) (h01 : @inner ℝ E _ e0 e1 = 0) (x : E) :
    (mkOrthoBasis e0 e1 h0 h1 h01).repr x 0 = @inner ℝ E _ e0 x ∧
    (mkOrthoBasis e0 e1 h0 h1 h01).repr x 1 = @inner ℝ E _ e1 x ∧
    (mkOrthoBasis e0 e1 h0 h1 h01).repr x 2 = @inner ℝ E _ (cross e0 e1) x := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [mkOrthoBasis, OrthonormalBasis.repr_apply_apply]

private noncomputable def gWeight (A : Set E) : ℝ :=
  ∫ x : E, A.indicator (fun y => Real.exp (-‖y‖ ^ 2)) x

private lemma integrable_exp_neg_norm_sq_E :
    Integrable (fun y : E => Real.exp (-‖y‖ ^ 2)) volume := by
  have h1 : Integrable (fun f : Fin 3 → ℝ => ∏ i : Fin 3, Real.exp (-(1 : ℝ) * (f i) ^ 2)) volume :=
    Integrable.fintype_prod (fun _ : Fin 3 => integrable_exp_neg_mul_sq zero_lt_one)
  have h2 : Integrable (fun f : Fin 3 → ℝ => Real.exp (-‖WithLp.toLp 2 f‖ ^ 2)) volume := by
    refine h1.congr (Filter.Eventually.of_forall fun f => ?_)
    dsimp only
    rw [← Real.exp_sum, norm_sq_eq_sum3, Fin.sum_univ_three]
    congr 1
    simp
    ring
  have hmp2 := PiLp.volume_preserving_toLp (Fin 3)
  exact (hmp2.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding).mp h2

private lemma integrable_indicator_exp {A : Set E} (hA : MeasurableSet A) :
    Integrable (A.indicator (fun y : E => Real.exp (-‖y‖ ^ 2))) volume :=
  integrable_exp_neg_norm_sq_E.indicator hA

private lemma gWeight_mono {A B : Set E} (hsub : A ⊆ B) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    gWeight A ≤ gWeight B := by
  unfold gWeight
  apply integral_mono (integrable_indicator_exp hA) (integrable_indicator_exp hB)
  intro x
  exact Set.indicator_le_indicator_of_subset hsub (fun _ => le_of_lt (Real.exp_pos _)) x

private lemma gWeight_linearIsometryEquiv (Q : E ≃ₗᵢ[ℝ] E) (A : Set E) :
    gWeight (Q ⁻¹' A) = gWeight A := by
  unfold gWeight
  have hmp : MeasurePreserving Q volume volume := Q.measurePreserving
  have hcomp := hmp.integral_comp Q.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (A.indicator (fun y : E => Real.exp (-‖y‖ ^ 2)))
  rw [← hcomp]
  congr 1
  ext x
  by_cases hx : Q x ∈ A
  · rw [Set.indicator_of_mem (Set.mem_preimage.mpr hx), Set.indicator_of_mem hx, Q.norm_map]
  · rw [Set.indicator_of_notMem (show x ∉ Q ⁻¹' A from hx), Set.indicator_of_notMem hx]

private lemma gWeight_neg (A : Set E) : gWeight (Neg.neg ⁻¹' A) = gWeight A := by
  let Q : E ≃ₗᵢ[ℝ] E :=
    { toLinearEquiv := LinearEquiv.neg ℝ
      norm_map' := fun x => norm_neg x }
  exact gWeight_linearIsometryEquiv Q A

private lemma volume_hyperplane_eq_zero {w : E} (hw : w ≠ 0) :
    volume {x : E | @inner ℝ E _ x w = 0} = 0 := by
  let K : Submodule ℝ E := LinearMap.ker (innerSL ℝ w).toLinearMap
  have hK_ne : K ≠ ⊤ := by
    intro htop
    have hmem : w ∈ K := by rw [htop]; trivial
    have h0 : @inner ℝ E _ w w = 0 := by simpa [K] using hmem
    rw [real_inner_self_eq_norm_sq] at h0
    exact hw (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  have hset : {x : E | @inner ℝ E _ x w = 0} = (K : Set E) := by
    ext x
    simp [K, real_inner_comm]
  rw [hset]
  exact Measure.addHaar_submodule volume K hK_ne

private lemma gWeight_hyperplane_eq_zero {w : E} (hw : w ≠ 0) :
    gWeight {x : E | @inner ℝ E _ x w = 0} = 0 := by
  unfold gWeight
  apply integral_eq_zero_of_ae
  filter_upwards [compl_mem_ae_iff.mpr (volume_hyperplane_eq_zero hw)] with x hx
  exact Set.indicator_of_notMem hx _

private lemma integral_E_eq_prod_R2_R (f : E → ℝ) :
    ∫ x : E, f x =
      ∫ p : (ℝ × ℝ) × ℝ, f (WithLp.toLp 2 ![p.1.1, p.1.2, p.2]) := by
  have h1 := (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding f
  rw [← h1]
  have h2 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm.integral_comp
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm.measurableEmbedding
    (fun g : Fin 3 → ℝ => f (WithLp.toLp 2 g))
  rw [← h2]
  have h3 := (MeasurePreserving.prod (MeasurePreserving.id (volume : Measure ℝ))
    (volume_preserving_finTwoArrow ℝ).symm).integral_comp
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow (α := ℝ)).symm).measurableEmbedding
    (fun q : ℝ × (Fin 2 → ℝ) =>
      f (WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm q)))
  rw [Measure.volume_eq_prod, ← h3, ← Measure.volume_eq_prod]
  have hswap := (Measure.measurePreserving_swap (μ := (volume : Measure (ℝ × ℝ))) (ν := (volume : Measure ℝ))).integral_comp
    MeasurableEquiv.prodComm.measurableEmbedding
    (fun q : ℝ × (ℝ × ℝ) =>
      f (WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm
        (Prod.map id (MeasurableEquiv.finTwoArrow (α := ℝ)).symm q))))
  rw [Measure.volume_eq_prod, ← hswap, ← Measure.volume_eq_prod]
  congr 1
  ext ⟨⟨x0, x1⟩, x2⟩
  congr 1
  ext i
  fin_cases i <;> rfl

private lemma gWeight_pos_univ : 0 < gWeight Set.univ := by
  unfold gWeight
  simp only [Set.indicator_univ]
  rw [integral_E_eq_prod_R2_R]
  have hnorm : ∀ (q : ℝ × ℝ) (z : ℝ),
      Real.exp (-‖(WithLp.toLp 2 ![q.1, q.2, z] : E)‖ ^ 2) =
        (Real.exp (-q.1 ^ 2) * Real.exp (-q.2 ^ 2)) * Real.exp (-z ^ 2) := by
    intro q z
    rw [norm_sq_eq_sum3, ← Real.exp_add, ← Real.exp_add]
    congr 1
    simp
    ring
  have heq : (fun p : (ℝ × ℝ) × ℝ => Real.exp (-‖(WithLp.toLp 2 ![p.1.1, p.1.2, p.2] : E)‖ ^ 2)) =
      fun p => (Real.exp (-p.1.1 ^ 2) * Real.exp (-p.1.2 ^ 2)) * Real.exp (-p.2 ^ 2) := by
    ext ⟨q, z⟩; exact hnorm q z
  rw [heq]
  have hp1 : (∫ p : (ℝ × ℝ) × ℝ, (Real.exp (-p.1.1 ^ 2) * Real.exp (-p.1.2 ^ 2)) * Real.exp (-p.2 ^ 2)) =
      (∫ q : ℝ × ℝ, Real.exp (-q.1 ^ 2) * Real.exp (-q.2 ^ 2)) * (∫ z : ℝ, Real.exp (-z ^ 2)) := by
    rw [Measure.volume_eq_prod]
    exact integral_prod_mul (fun q : ℝ × ℝ => Real.exp (-q.1 ^ 2) * Real.exp (-q.2 ^ 2)) (fun z : ℝ => Real.exp (-z ^ 2))
  have hp2 : (∫ q : ℝ × ℝ, Real.exp (-q.1 ^ 2) * Real.exp (-q.2 ^ 2)) =
      (∫ x : ℝ, Real.exp (-x ^ 2)) * (∫ y : ℝ, Real.exp (-y ^ 2)) := by
    rw [Measure.volume_eq_prod]
    exact integral_prod_mul (fun x : ℝ => Real.exp (-x ^ 2)) (fun y : ℝ => Real.exp (-y ^ 2))
  rw [hp1, hp2]
  have hg : 0 < ∫ x : ℝ, Real.exp (-x ^ 2) := by
    have hneg : (fun x : ℝ => Real.exp (-x ^ 2)) = fun x : ℝ => Real.exp (-1 * x ^ 2) := by
      ext x; congr 1; ring
    rw [hneg, integral_gaussian 1, div_one]
    exact Real.sqrt_pos.mpr Real.pi_pos
  exact mul_pos (mul_pos hg hg) hg

private lemma gWeight_std_wedge {α : ℝ} (hα0 : 0 < α) (hαpi : α ≤ Real.pi) :
    gWeight {x : E | 0 ≤ x 1 ∧ 0 ≤ x 0 * Real.sin α - x 1 * Real.cos α} =
      (α / (2 * Real.pi)) * gWeight Set.univ := by
  let S : Set (ℝ × ℝ) := {q | 0 ≤ q.2 ∧ 0 ≤ q.1 * Real.sin α - q.2 * Real.cos α}
  have hnorm_split : ∀ (q : ℝ × ℝ) (z : ℝ),
      Real.exp (-‖(WithLp.toLp 2 ![q.1, q.2, z] : E)‖ ^ 2) =
        Real.exp (-(q.1 ^ 2 + q.2 ^ 2)) * Real.exp (-z ^ 2) := by
    intro q z
    rw [norm_sq_eq_sum3, ← Real.exp_add]
    congr 1
    simp
    ring
  have hlhs : gWeight {x : E | 0 ≤ x 1 ∧ 0 ≤ x 0 * Real.sin α - x 1 * Real.cos α} =
      (∫ q : ℝ × ℝ, S.indicator (fun q => Real.exp (-(q.1 ^ 2 + q.2 ^ 2))) q) *
      (∫ z : ℝ, Real.exp (-z ^ 2)) := by
    unfold gWeight
    rw [integral_E_eq_prod_R2_R, ← integral_prod_mul]
    congr 1
    ext ⟨q, z⟩
    by_cases hq : q ∈ S
    · have hq' : (WithLp.toLp 2 ![q.1, q.2, z] : E) ∈
          {x : E | 0 ≤ x 1 ∧ 0 ≤ x 0 * Real.sin α - x 1 * Real.cos α} := by
        simpa [S] using hq
      rw [Set.indicator_of_mem hq', Set.indicator_of_mem hq, hnorm_split]
    · have hq' : (WithLp.toLp 2 ![q.1, q.2, z] : E) ∉
          {x : E | 0 ≤ x 1 ∧ 0 ≤ x 0 * Real.sin α - x 1 * Real.cos α} := by
        simpa [S] using hq
      rw [Set.indicator_of_notMem hq', Set.indicator_of_notMem hq, zero_mul]
  have huniv : gWeight Set.univ =
      (∫ q : ℝ × ℝ, Real.exp (-(q.1 ^ 2 + q.2 ^ 2))) * (∫ z : ℝ, Real.exp (-z ^ 2)) := by
    unfold gWeight
    rw [integral_E_eq_prod_R2_R, ← integral_prod_mul]
    congr 1
    ext ⟨q, z⟩
    simp [hnorm_split]
  rw [hlhs, huniv]
  suffices h2d : (∫ q : ℝ × ℝ, S.indicator (fun q => Real.exp (-(q.1 ^ 2 + q.2 ^ 2))) q) =
      (α / (2 * Real.pi)) * (∫ q : ℝ × ℝ, Real.exp (-(q.1 ^ 2 + q.2 ^ 2))) by
    rw [h2d]; ring
  rw [← integral_comp_polarCoord_symm, ← integral_comp_polarCoord_symm]
  have hrad_eq : ∀ p : ℝ × ℝ,
      (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
    intro ⟨r, θ⟩
    simp only [polarCoord_symm_apply]
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith
  have hS_polar : ∀ p ∈ polarCoord.target,
      p.2 ≠ 0 → p.2 ≠ α →
      (polarCoord.symm p ∈ S ↔ p.2 ∈ Ioo 0 α) := by
    intro ⟨r, θ⟩ ⟨hr, hθ⟩ hne0 hneα
    simp only [mem_Ioi] at hr
    simp only [mem_Ioo] at hθ
    change (0 ≤ r * Real.sin θ ∧ 0 ≤ r * Real.cos θ * Real.sin α - r * Real.sin θ * Real.cos α) ↔
      0 < θ ∧ θ < α
    have hsub : r * Real.cos θ * Real.sin α - r * Real.sin θ * Real.cos α =
        r * Real.sin (α - θ) := by
      rw [Real.sin_sub]; ring
    rw [hsub]
    constructor
    · rintro ⟨h1, h2⟩
      have hs1 : 0 ≤ Real.sin θ := nonneg_of_mul_nonneg_right h1 hr
      have hs2 : 0 ≤ Real.sin (α - θ) := nonneg_of_mul_nonneg_right h2 hr
      have hθ_pos : 0 < θ := by
        by_contra hle
        push Not at hle
        have hlt0 : θ < 0 := lt_of_le_of_ne hle hne0
        have hneg : Real.sin θ < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hlt0 hθ.1
        linarith
      have hθ_lt : θ < α := by
        by_contra hge
        push Not at hge
        have hgt : α < θ := lt_of_le_of_ne hge hneα.symm
        have hneg : Real.sin (α - θ) < 0 :=
          Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
        linarith
      exact ⟨hθ_pos, hθ_lt⟩
    · rintro ⟨hθ0, hθα⟩
      refine ⟨mul_nonneg (le_of_lt hr) (Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hθ0) (by linarith)),
        mul_nonneg (le_of_lt hr) (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))⟩
  have hIoo_sub : Ioo 0 α ⊆ Ioo (-Real.pi) Real.pi :=
    fun θ hθ => ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
  have h1 : (∫ p in polarCoord.target,
      p.1 • S.indicator (fun q => Real.exp (-(q.1 ^ 2 + q.2 ^ 2))) (polarCoord.symm p)) =
      (∫ r in Ioi (0 : ℝ), r * Real.exp (-r ^ 2)) *
      (∫ θ in Ioo (-Real.pi) Real.pi, (Ioo 0 α).indicator (fun _ => (1 : ℝ)) θ) := by
    rw [polarCoord_target, ← setIntegral_prod_mul]
    apply setIntegral_congr_ae (measurableSet_Ioi.prod measurableSet_Ioo)
    have hzero : volume ({p : ℝ × ℝ | p.2 = 0} ∪ {p : ℝ × ℝ | p.2 = α}) = 0 := by
      have hz1 : volume {p : ℝ × ℝ | p.2 = 0} = 0 := by
        have : {p : ℝ × ℝ | p.2 = 0} = Set.univ ×ˢ ({0} : Set ℝ) := by ext ⟨a, b⟩; simp
        rw [this, Measure.volume_eq_prod, Measure.prod_prod]; simp
      have hz2 : volume {p : ℝ × ℝ | p.2 = α} = 0 := by
        have : {p : ℝ × ℝ | p.2 = α} = Set.univ ×ˢ ({α} : Set ℝ) := by ext ⟨a, b⟩; simp
        rw [this, Measure.volume_eq_prod, Measure.prod_prod]; simp
      exact measure_union_null hz1 hz2
    filter_upwards [compl_mem_ae_iff.mpr hzero] with p hp hmem
    have hne0 : p.2 ≠ 0 := fun h => hp (Or.inl h)
    have hneα : p.2 ≠ α := fun h => hp (Or.inr h)
    have hiff := hS_polar p hmem hne0 hneα
    simp only [smul_eq_mul]
    by_cases hθ : p.2 ∈ Ioo 0 α
    · have hS' : polarCoord.symm p ∈ S := hiff.mpr hθ
      rw [Set.indicator_of_mem hS', Set.indicator_of_mem hθ, hrad_eq p, mul_one]
    · have hS' : polarCoord.symm p ∉ S := fun hc => hθ (hiff.mp hc)
      rw [Set.indicator_of_notMem hS', Set.indicator_of_notMem hθ, mul_zero, mul_zero]
  have h2 : (∫ p in polarCoord.target,
      p.1 • Real.exp (-((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2))) =
      (∫ r in Ioi (0 : ℝ), r * Real.exp (-r ^ 2)) * (∫ _θ in Ioo (-Real.pi) Real.pi, (1 : ℝ)) := by
    rw [polarCoord_target, ← setIntegral_prod_mul]
    apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p _
    simp only [smul_eq_mul, hrad_eq, mul_one]
  rw [h1, h2]
  have hint1 : (∫ θ in Ioo (-Real.pi) Real.pi, (Ioo 0 α).indicator (fun _ => (1 : ℝ)) θ) = α := by
    rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hIoo_sub,
      setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le (le_of_lt hα0)]
    ring
  have hint2 : (∫ _θ in Ioo (-Real.pi) Real.pi, (1 : ℝ)) = 2 * Real.pi := by
    rw [setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
    ring
  rw [hint1, hint2]
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hpi_ne]

private lemma gWeight_wedge {w₁ w₂ : E} (h1 : ‖w₁‖ = 1) (h2 : ‖w₂‖ = 1) (hne : w₁ ≠ -w₂) :
    gWeight {x : E | 0 ≤ @inner ℝ E _ x w₁ ∧ 0 ≤ @inner ℝ E _ x w₂} =
      (Real.arccos (-@inner ℝ E _ w₁ w₂) / (2 * Real.pi)) * gWeight Set.univ := by
  set α := Real.arccos (-@inner ℝ E _ w₁ w₂)
  have hinn_ge : -1 ≤ @inner ℝ E _ w₁ w₂ := by
    have h := abs_real_inner_le_norm w₁ w₂
    rw [h1, h2, mul_one] at h
    exact (abs_le.mp h).1
  have hinn_le : @inner ℝ E _ w₁ w₂ ≤ 1 := by
    have h := abs_real_inner_le_norm w₁ w₂
    rw [h1, h2, mul_one] at h
    exact (abs_le.mp h).2
  have hcosα : Real.cos α = -@inner ℝ E _ w₁ w₂ :=
    Real.cos_arccos (by linarith) (by linarith)
  have hα_pos : 0 < α := by
    have hlt1 : -@inner ℝ E _ w₁ w₂ < 1 := by
      rcases lt_or_eq_of_le hinn_ge with hlt | heq
      · linarith
      · exfalso
        have hsq : ‖w₁ + w₂‖ ^ 2 = 0 := by
          rw [norm_add_sq_real, h1, h2, ← heq]; ring
        have hadd0 : w₁ + w₂ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
        exact hne (eq_neg_of_add_eq_zero_left hadd0)
    rw [← Real.arccos_one]
    exact Real.arccos_lt_arccos (by linarith) hlt1 (le_refl 1)
  have hα_le : α ≤ Real.pi := Real.arccos_le_pi _
  have hsin_nn : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hα_pos) hα_le
  -- Construct unit vector e0 ⊥ w1 such that w2 = sin α • e0 - cos α • w1
  have hex_e0 : ∃ e0 : E, ‖e0‖ = 1 ∧ @inner ℝ E _ e0 w₁ = 0 ∧
      w₂ = Real.sin α • e0 - Real.cos α • w₁ := by
    by_cases hsin0 : Real.sin α = 0
    · obtain ⟨e0, he0_norm, he0_orth⟩ := exists_ortho_unit w₁ h1
      have hcos_neg1 : Real.cos α = -1 := by
        have hsq := Real.sin_sq_add_cos_sq α
        rw [hsin0] at hsq
        have hne1 : Real.cos α ≠ 1 := by
          intro hc
          have : α = 0 := by
            rw [← Real.arccos_cos (le_of_lt hα_pos) hα_le, hc, Real.arccos_one]
          linarith
        have hprod : (Real.cos α - 1) * (Real.cos α + 1) = 0 := by linarith
        rcases mul_eq_zero.mp hprod with h | h
        · exact absurd (sub_eq_zero.mp h) hne1
        · linarith
      have heq_w : w₂ = w₁ := by
        have hsq : ‖w₂ - w₁‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, h1, h2, real_inner_comm]
          have : @inner ℝ E _ w₁ w₂ = 1 := by linarith
          rw [this]; ring
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
      refine ⟨e0, he0_norm, he0_orth, ?_⟩
      rw [hsin0, hcos_neg1, heq_w]
      simp
    · have hsin_pos : 0 < Real.sin α := lt_of_le_of_ne hsin_nn (Ne.symm hsin0)
      set u := w₂ - @inner ℝ E _ w₁ w₂ • w₁
      have hu_norm : ‖u‖ = Real.sin α := by
        have hsq : ‖u‖ ^ 2 = (Real.sin α) ^ 2 := by
          dsimp only [u]
          rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, h1, h2,
            mul_one, inner_smul_right, real_inner_comm w₁ w₂, sq_abs]
          have hsc := Real.sin_sq_add_cos_sq α
          nlinarith
        nlinarith [norm_nonneg u]
      refine ⟨(Real.sin α)⁻¹ • u, ?_, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsin_pos, hu_norm,
          inv_mul_cancel₀ (ne_of_gt hsin_pos)]
      · dsimp only [u]
        rw [inner_smul_left, RCLike.conj_to_real, inner_sub_left, inner_smul_left,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq, h1, real_inner_comm]
        ring
      · dsimp only [u]
        rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hsin_pos), one_smul, hcosα]
        module
  rcases hex_e0 with ⟨e0, he0, he01, hw2_eq⟩
  let Q := (mkOrthoBasis e0 w₁ he0 h1 he01).repr
  have hpre : Q ⁻¹' {y : E | 0 ≤ y 1 ∧ 0 ≤ y 0 * Real.sin α - y 1 * Real.cos α} =
      {x : E | 0 ≤ @inner ℝ E _ x w₁ ∧ 0 ≤ @inner ℝ E _ x w₂} := by
    ext x
    have hQ := mkOrthoBasis_repr_apply e0 w₁ he0 h1 he01 x
    have hQ0 : Q x 0 = @inner ℝ E _ e0 x := hQ.1
    have hQ1 : Q x 1 = @inner ℝ E _ w₁ x := hQ.2.1
    change (0 ≤ Q x 1 ∧ 0 ≤ Q x 0 * Real.sin α - Q x 1 * Real.cos α) ↔
      (0 ≤ @inner ℝ E _ x w₁ ∧ 0 ≤ @inner ℝ E _ x w₂)
    rw [hQ0, hQ1, hw2_eq, inner_sub_right, inner_smul_right, inner_smul_right,
      real_inner_comm x w₁, real_inner_comm x e0]
    constructor <;> rintro ⟨ha, hb⟩ <;> exact ⟨ha, by linarith⟩
  rw [← hpre, gWeight_linearIsometryEquiv Q]
  exact gWeight_std_wedge hα_pos hα_le

private lemma gWeight_tri_cone {w₁ w₂ w₃ : E}
    (h1 : ‖w₁‖ = 1) (h2 : ‖w₂‖ = 1) (h3 : ‖w₃‖ = 1)
    (hne12 : w₁ ≠ -w₂) (hne23 : w₂ ≠ -w₃) (hne31 : w₃ ≠ -w₁) :
    gWeight {x : E | 0 ≤ @inner ℝ E _ x w₁ ∧ 0 ≤ @inner ℝ E _ x w₂ ∧ 0 ≤ @inner ℝ E _ x w₃} =
      ((Real.arccos (-@inner ℝ E _ w₁ w₂) + Real.arccos (-@inner ℝ E _ w₂ w₃) +
        Real.arccos (-@inner ℝ E _ w₃ w₁) - Real.pi) / (4 * Real.pi)) * gWeight Set.univ := by
  let T : Set E := {x : E | 0 ≤ @inner ℝ E _ x w₁ ∧ 0 ≤ @inner ℝ E _ x w₂ ∧ 0 ≤ @inner ℝ E _ x w₃}
  let L12 : Set E := {x : E | 0 ≤ @inner ℝ E _ x w₁ ∧ 0 ≤ @inner ℝ E _ x w₂}
  let L23 : Set E := {x : E | 0 ≤ @inner ℝ E _ x w₂ ∧ 0 ≤ @inner ℝ E _ x w₃}
  let L31 : Set E := {x : E | 0 ≤ @inner ℝ E _ x w₃ ∧ 0 ≤ @inner ℝ E _ x w₁}
  have hmeas_half : ∀ w : E, MeasurableSet {x : E | 0 ≤ @inner ℝ E _ x w} := fun w =>
    isClosed_le continuous_const (continuous_id.inner continuous_const) |>.measurableSet
  have hmL12 : MeasurableSet L12 := (hmeas_half w₁).inter (hmeas_half w₂)
  have hmL23 : MeasurableSet L23 := (hmeas_half w₂).inter (hmeas_half w₃)
  have hmL31 : MeasurableSet L31 := (hmeas_half w₃).inter (hmeas_half w₁)
  have hmT : MeasurableSet T := (hmeas_half w₁).inter ((hmeas_half w₂).inter (hmeas_half w₃))
  have hm_neg : ∀ {A : Set E}, MeasurableSet A → MeasurableSet (Neg.neg ⁻¹' A) :=
    fun hA => hA.preimage continuous_neg.measurable
  let f : E → ℝ := fun y => Real.exp (-‖y‖ ^ 2)
  have hw1_ne : w₁ ≠ 0 := fun h => by rw [h, norm_zero] at h1; norm_num at h1
  have hw2_ne : w₂ ≠ 0 := fun h => by rw [h, norm_zero] at h2; norm_num at h2
  have hw3_ne : w₃ ≠ 0 := fun h => by rw [h, norm_zero] at h3; norm_num at h3
  let Z : Set E := {x | @inner ℝ E _ x w₁ = 0} ∪ {x | @inner ℝ E _ x w₂ = 0} ∪ {x | @inner ℝ E _ x w₃ = 0}
  have hZ0 : volume Z = 0 :=
    measure_union_null (measure_union_null (volume_hyperplane_eq_zero hw1_ne)
      (volume_hyperplane_eq_zero hw2_ne)) (volume_hyperplane_eq_zero hw3_ne)
  have hpw : ∀ x ∈ Zᶜ,
      L12.indicator f x + (Neg.neg ⁻¹' L12).indicator f x +
      L23.indicator f x + (Neg.neg ⁻¹' L23).indicator f x +
      L31.indicator f x + (Neg.neg ⁻¹' L31).indicator f x =
      (Set.univ : Set E).indicator f x +
      (2 : ℝ) * T.indicator f x + (2 : ℝ) * (Neg.neg ⁻¹' T).indicator f x := by
    intro x hx
    have hz1 : @inner ℝ E _ x w₁ ≠ 0 := fun h => hx (Or.inl (Or.inl h))
    have hz2 : @inner ℝ E _ x w₂ ≠ 0 := fun h => hx (Or.inl (Or.inr h))
    have hz3 : @inner ℝ E _ x w₃ ≠ 0 := fun h => hx (Or.inr h)
    have hneg_in : ∀ w : E, @inner ℝ E _ (-x) w = -@inner ℝ E _ x w := fun w => inner_neg_left x w
    have hcase : ∀ (a b c : ℝ), a ≠ 0 → b ≠ 0 → c ≠ 0 →
        (if 0 ≤ a ∧ 0 ≤ b then f x else 0) + (if 0 ≤ -a ∧ 0 ≤ -b then f x else 0) +
        (if 0 ≤ b ∧ 0 ≤ c then f x else 0) + (if 0 ≤ -b ∧ 0 ≤ -c then f x else 0) +
        (if 0 ≤ c ∧ 0 ≤ a then f x else 0) + (if 0 ≤ -c ∧ 0 ≤ -a then f x else 0) =
        f x + 2 * (if 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c then f x else 0) +
          2 * (if 0 ≤ -a ∧ 0 ≤ -b ∧ 0 ≤ -c then f x else 0) := by
      intro a b c ha hb hc
      rcases lt_or_gt_of_ne ha with ha' | ha' <;>
      rcases lt_or_gt_of_ne hb with hb' | hb' <;>
      rcases lt_or_gt_of_ne hc with hc' | hc' <;>
      simp only [not_le.mpr, le_of_lt, ha', hb', hc',
        neg_pos.mpr, neg_neg_of_pos, and_self, and_true, and_false, ↓reduceIte] <;>
      ring
    simp only [T, L12, L23, L31, Set.indicator, Set.mem_preimage, Set.mem_univ, ↓reduceIte,
      Set.mem_ofPred_eq, hneg_in]
    convert hcase (@inner ℝ E _ x w₁) (@inner ℝ E _ x w₂) (@inner ℝ E _ x w₃) hz1 hz2 hz3
  have hint_eq :
      (∫ x, (L12.indicator f x + (Neg.neg ⁻¹' L12).indicator f x +
        L23.indicator f x + (Neg.neg ⁻¹' L23).indicator f x +
        L31.indicator f x + (Neg.neg ⁻¹' L31).indicator f x)) =
      ∫ x, ((Set.univ : Set E).indicator f x +
        (2 : ℝ) * T.indicator f x + (2 : ℝ) * (Neg.neg ⁻¹' T).indicator f x) := by
    apply integral_congr_ae
    filter_upwards [compl_mem_ae_iff.mpr hZ0] with x hx
    exact hpw x hx
  have iL12 : Integrable (L12.indicator f) volume := integrable_indicator_exp hmL12
  have iL12n : Integrable ((Neg.neg ⁻¹' L12).indicator f) volume := integrable_indicator_exp (hm_neg hmL12)
  have iL23 : Integrable (L23.indicator f) volume := integrable_indicator_exp hmL23
  have iL23n : Integrable ((Neg.neg ⁻¹' L23).indicator f) volume := integrable_indicator_exp (hm_neg hmL23)
  have iL31 : Integrable (L31.indicator f) volume := integrable_indicator_exp hmL31
  have iL31n : Integrable ((Neg.neg ⁻¹' L31).indicator f) volume := integrable_indicator_exp (hm_neg hmL31)
  have iU : Integrable ((Set.univ : Set E).indicator f) volume := integrable_indicator_exp MeasurableSet.univ
  have iT : Integrable (T.indicator f) volume := integrable_indicator_exp hmT
  have iTn : Integrable ((Neg.neg ⁻¹' T).indicator f) volume := integrable_indicator_exp (hm_neg hmT)
  have hlhs_add :
      (∫ x, (L12.indicator f x + (Neg.neg ⁻¹' L12).indicator f x +
        L23.indicator f x + (Neg.neg ⁻¹' L23).indicator f x +
        L31.indicator f x + (Neg.neg ⁻¹' L31).indicator f x)) =
      gWeight L12 + gWeight (Neg.neg ⁻¹' L12) + gWeight L23 + gWeight (Neg.neg ⁻¹' L23) +
        gWeight L31 + gWeight (Neg.neg ⁻¹' L31) := by
    have j2 : Integrable (fun x => L12.indicator f x + (Neg.neg ⁻¹' L12).indicator f x) volume :=
      iL12.add iL12n
    have j3 : Integrable (fun x => (L12.indicator f x + (Neg.neg ⁻¹' L12).indicator f x) +
        L23.indicator f x) volume := j2.add iL23
    have j4 : Integrable (fun x => ((L12.indicator f x + (Neg.neg ⁻¹' L12).indicator f x) +
        L23.indicator f x) + (Neg.neg ⁻¹' L23).indicator f x) volume := j3.add iL23n
    have j5 : Integrable (fun x => (((L12.indicator f x + (Neg.neg ⁻¹' L12).indicator f x) +
        L23.indicator f x) + (Neg.neg ⁻¹' L23).indicator f x) + L31.indicator f x) volume := j4.add iL31
    rw [integral_add j5 iL31n, integral_add j4 iL31, integral_add j3 iL23n,
        integral_add j2 iL23, integral_add iL12 iL12n]
    rfl
  have hrhs_add :
      (∫ x, ((Set.univ : Set E).indicator f x +
        (2 : ℝ) * T.indicator f x + (2 : ℝ) * (Neg.neg ⁻¹' T).indicator f x)) =
      gWeight Set.univ + 2 * gWeight T + 2 * gWeight (Neg.neg ⁻¹' T) := by
    have k1 : Integrable (fun x => (2 : ℝ) * T.indicator f x) volume := iT.const_mul 2
    have k2 : Integrable (fun x => (2 : ℝ) * (Neg.neg ⁻¹' T).indicator f x) volume := iTn.const_mul 2
    have k3 : Integrable (fun x => (Set.univ : Set E).indicator f x + (2 : ℝ) * T.indicator f x) volume :=
      iU.add k1
    rw [integral_add k3 k2, integral_add iU k1, integral_const_mul, integral_const_mul]
    rfl
  rw [hlhs_add, hrhs_add] at hint_eq
  rw [gWeight_neg L12, gWeight_neg L23, gWeight_neg L31, gWeight_neg T,
      gWeight_wedge h1 h2 hne12, gWeight_wedge h2 h3 hne23, gWeight_wedge h3 h1 hne31] at hint_eq
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have h4 : 4 * gWeight T =
      ((Real.arccos (-@inner ℝ E _ w₁ w₂) + Real.arccos (-@inner ℝ E _ w₂ w₃) +
        Real.arccos (-@inner ℝ E _ w₃ w₁) - Real.pi) / Real.pi) * gWeight Set.univ := by
    have hkey : 2 * (Real.arccos (-@inner ℝ E _ w₁ w₂) / (2 * Real.pi) * gWeight Set.univ) +
        2 * (Real.arccos (-@inner ℝ E _ w₂ w₃) / (2 * Real.pi) * gWeight Set.univ) +
        2 * (Real.arccos (-@inner ℝ E _ w₃ w₁) / (2 * Real.pi) * gWeight Set.univ) -
        gWeight Set.univ =
        ((Real.arccos (-@inner ℝ E _ w₁ w₂) + Real.arccos (-@inner ℝ E _ w₂ w₃) +
          Real.arccos (-@inner ℝ E _ w₃ w₁) - Real.pi) / Real.pi) * gWeight Set.univ := by
      field_simp [hpi_ne]
    linarith
  have hdiv : gWeight T =
      ((Real.arccos (-@inner ℝ E _ w₁ w₂) + Real.arccos (-@inner ℝ E _ w₂ w₃) +
        Real.arccos (-@inner ℝ E _ w₃ w₁) - Real.pi) / (4 * Real.pi)) * gWeight Set.univ := by
    have : ((Real.arccos (-@inner ℝ E _ w₁ w₂) + Real.arccos (-@inner ℝ E _ w₂ w₃) +
        Real.arccos (-@inner ℝ E _ w₃ w₁) - Real.pi) / (4 * Real.pi)) * gWeight Set.univ =
        (((Real.arccos (-@inner ℝ E _ w₁ w₂) + Real.arccos (-@inner ℝ E _ w₂ w₃) +
          Real.arccos (-@inner ℝ E _ w₃ w₁) - Real.pi) / Real.pi) * gWeight Set.univ) / 4 := by
      field_simp [hpi_ne]
    linarith
  exact hdiv

/-! Part 3: Cubic Trigonometry Bound and 2D Circle Angle Sum -/

private lemma arccos_wedge_linear_le {s θ : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2)
    (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi) :
    Real.arccos (-(s ^ 2 + (1 - s ^ 2) * Real.cos θ)) ≤ Real.pi - (2 / 3) * θ := by
  set φ := θ / 3
  have hφ0 : 0 ≤ φ := by dsimp [φ]; linarith
  have hφpi : φ ≤ Real.pi / 3 := by dsimp [φ]; linarith
  set t := Real.cos φ
  have ht1 : t ≤ 1 := Real.cos_le_one φ
  have ht_half : 1 / 2 ≤ t := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hφ0 (by linarith [Real.pi_pos]) hφpi
  have hcos2 : Real.cos (2 * φ) = 2 * t ^ 2 - 1 := Real.cos_two_mul φ
  have hcos3 : Real.cos θ = 4 * t ^ 3 - 3 * t := by
    have h3 : θ = 3 * φ := by dsimp [φ]; ring
    rw [h3, Real.cos_three_mul]
  have hpoly : (1 / 4 : ℝ) + (3 / 4) * Real.cos θ ≤ Real.cos (2 * φ) := by
    rw [hcos2, hcos3]
    have hfac : (2 * t ^ 2 - 1) - (1 / 4 + 3 / 4 * (4 * t ^ 3 - 3 * t)) =
        (1 - t) * (2 * t - 1) * (6 * t + 5) / 4 := by ring
    have hnn : 0 ≤ (1 - t) * (2 * t - 1) * (6 * t + 5) / 4 :=
      div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by norm_num)
    linarith
  have hcos_le1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hs_sq : s ^ 2 ≤ 1 / 4 := by nlinarith
  have hmono : s ^ 2 + (1 - s ^ 2) * Real.cos θ ≤ 1 / 4 + (3 / 4) * Real.cos θ := by
    have : (1 / 4 + (3 / 4) * Real.cos θ) - (s ^ 2 + (1 - s ^ 2) * Real.cos θ) =
        (1 / 4 - s ^ 2) * (1 - Real.cos θ) := by ring
    nlinarith
  have hcos_rhs : Real.cos (Real.pi - (2 / 3) * θ) = -Real.cos (2 * φ) := by
    rw [Real.cos_pi_sub]
    congr 1
    dsimp [φ]; ring
  have hge : Real.cos (Real.pi - (2 / 3) * θ) ≤ -(s ^ 2 + (1 - s ^ 2) * Real.cos θ) := by
    rw [hcos_rhs]; linarith
  have harg_mem : Real.pi - (2 / 3) * θ ∈ Icc 0 Real.pi := ⟨by linarith [Real.pi_pos], by linarith⟩
  rw [← Real.arccos_cos harg_mem.1 harg_mem.2]
  exact Real.arccos_le_arccos hge


private lemma arccos_wedge_five_sixths {s θ : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 4)
    (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi) :
    Real.arccos (-(s ^ 2 + (1 - s ^ 2) * Real.cos θ)) ≤ Real.pi - (5 / 6) * θ ∧
    (0 < θ → Real.arccos (-(s ^ 2 + (1 - s ^ 2) * Real.cos θ)) <
      Real.pi - (5 / 6) * θ) := by
  set φ := θ / 6
  have hφ0 : 0 ≤ φ := by dsimp [φ]; linarith
  have hφpi : φ ≤ Real.pi / 6 := by dsimp [φ]; linarith
  set t := Real.cos φ
  have ht1 : t ≤ 1 := Real.cos_le_one φ
  have ht_low : (433 / 500 : ℝ) ≤ t := by
    have h : Real.cos (Real.pi / 6) ≤ t :=
      Real.cos_le_cos_of_nonneg_of_le_pi hφ0 (by linarith [Real.pi_pos]) hφpi
    rw [Real.cos_pi_div_six] at h
    have hs : (Real.sqrt 3 / 2) ^ 2 = (3 / 4 : ℝ) := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    have hnn : 0 ≤ Real.sqrt 3 / 2 := by positivity
    have hlow : (433/500 : ℝ) ≤ Real.sqrt 3 / 2 := by
      by_contra! hn
      have hsq := pow_lt_pow_left₀ hn hnn (n := 2) (by norm_num)
      linarith
    exact hlow.trans h
  have hcos5 : Real.cos (5 * φ) = 16 * t ^ 5 - 20 * t ^ 3 + 5 * t := by
    have h := Real.cos_add (3 * φ) (2 * φ)
    have h3 : Real.sin (3 * φ) = 3 * Real.sin φ - 4 * Real.sin φ ^ 3 :=
      Real.sin_three_mul φ
    rw [show 5 * φ = 3 * φ + 2 * φ by ring, h, Real.cos_three_mul, Real.cos_two_mul,
      h3, Real.sin_two_mul]
    have hsφ := Real.sin_sq_add_cos_sq φ
    change Real.sin φ ^ 2 + t ^ 2 = 1 at hsφ
    change (4 * t ^ 3 - 3 * t) * (2 * t ^ 2 - 1) -
      (3 * Real.sin φ - 4 * Real.sin φ ^ 3) * (2 * Real.sin φ * t) = _
    calc
      _ = (4 * t ^ 3 - 3 * t) * (2 * t ^ 2 - 1) -
          (3 - 4 * (Real.sin φ ^ 2)) * (2 * (Real.sin φ ^ 2) * t) := by ring
      _ = _ := by rw [show Real.sin φ ^ 2 = 1 - t ^ 2 by linarith]; ring
  have hcos6 : Real.cos θ = 32 * t ^ 6 - 48 * t ^ 4 + 18 * t ^ 2 - 1 := by
    rw [show θ = 2 * (3 * φ) by dsimp [φ]; ring, Real.cos_two_mul, Real.cos_three_mul]
    change 2 * (4 * t ^ 3 - 3 * t) ^ 2 - 1 = _
    ring
  have hp : 0 < 14 + 94*t - 176*t^2 - 496*t^3 + 224*t^4 + 480*t^5 := by
    set u := t - 433 / 500
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have he : 14 + 94*t - 176*t^2 - 496*t^3 + 224*t^4 + 480*t^5 =
        14 + 94*(433/500 + u) - 176*(433/500 + u)^2 -
          496*(433/500 + u)^3 + 224*(433/500 + u)^4 + 480*(433/500 + u)^5 := by
      dsimp [u]; ring
    rw [he]
    ring_nf
    positivity
  have hpoly : Real.cos (5 * φ) - (1 / 16 + (15 / 16) * Real.cos θ) =
      (1 - t) * (14 + 94*t - 176*t^2 - 496*t^3 + 224*t^4 + 480*t^5) / 16 := by
    rw [hcos5, hcos6]
    ring
  have hs_sq : s ^ 2 ≤ 1 / 16 := by nlinarith
  have hmono : s ^ 2 + (1 - s ^ 2) * Real.cos θ ≤ 1 / 16 + (15 / 16) * Real.cos θ := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs_sq) (sub_nonneg.mpr (Real.cos_le_one θ))]
  have hcos_rhs : Real.cos (Real.pi - (5 / 6) * θ) = -Real.cos (5 * φ) := by
    rw [Real.cos_pi_sub]; congr 1; dsimp [φ]; ring
  have harg : Real.pi - (5 / 6) * θ ∈ Icc 0 Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith⟩
  have hge : Real.cos (Real.pi - (5 / 6) * θ) ≤ -(s ^ 2 + (1 - s ^ 2) * Real.cos θ) := by
    rw [hcos_rhs]
    linarith [mul_nonneg (sub_nonneg.mpr ht1) (le_of_lt hp)]
  refine ⟨?_, ?_⟩
  · rw [← Real.arccos_cos harg.1 harg.2]
    exact Real.arccos_le_arccos hge
  · intro hθ
    have ht_lt : t < 1 := by
      rw [← Real.cos_zero]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos])
        (by dsimp [φ]; linarith)
    have hlt : Real.cos (Real.pi - (5 / 6) * θ) < -(s ^ 2 + (1 - s ^ 2) * Real.cos θ) := by
      rw [hcos_rhs]
      linarith [mul_pos (sub_pos.mpr ht_lt) hp]
    have hhi : -(s ^ 2 + (1 - s ^ 2) * Real.cos θ) ≤ 1 := by
      nlinarith [mul_nonneg (show 0 ≤ 1 - s ^ 2 by linarith)
        (show 0 ≤ 1 + Real.cos θ by linarith [Real.neg_one_le_cos θ])]
    rw [← Real.arccos_cos harg.1 harg.2]
    exact Real.arccos_lt_arccos (Real.neg_one_le_cos _) hlt hhi

private lemma cos_ge_one_sub_three_quarters {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi) :
    1 - (3/4 : ℝ) * θ ≤ Real.cos θ := by
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  by_cases hlo : θ ≤ Real.pi / 2
  · have h := Real.one_sub_mul_le_cos hθ.1 hlo
    have hc : 2 / Real.pi ≤ (3/4 : ℝ) := (div_le_iff₀ Real.pi_pos).mpr (by linarith)
    linarith [mul_le_mul_of_nonneg_right hc hθ.1]
  by_cases hhi : 8/3 ≤ θ
  · linarith [Real.neg_one_le_cos θ]
  let x := 2 * Real.pi / 3
  let D := Icc (Real.pi / 2) Real.pi
  have hx : x ∈ D := ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
  have hy : θ ∈ D := ⟨le_of_not_ge hlo, hθ.2⟩
  have hc : ConvexOn ℝ D Real.cos := by
    refine convexOn_of_deriv2_nonneg (convex_Icc _ _) Real.continuous_cos.continuousOn
      Real.differentiable_cos.differentiableOn ?_ ?_
    · rw [Real.deriv_cos']
      exact Real.differentiable_sin.neg.differentiableOn
    · intro t ht
      have hm : t ∈ D := interior_subset ht
      rw [Function.iterate_succ_apply', Function.iterate_one, Real.deriv_cos', deriv.fun_neg,
        Real.deriv_sin]
      exact neg_nonneg.mpr (Real.cos_nonpos_of_pi_div_two_le_of_le hm.1
        (by linarith [hm.2]))
  have htan : Real.cos x - Real.sin x * (θ - x) ≤ Real.cos θ := by
    rcases lt_trichotomy θ x with ht | rfl | ht
    · have h := hc.slope_le_of_hasDerivAt hy hx ht (Real.hasDerivAt_cos x)
      rw [slope_def_field] at h
      have h' := (div_le_iff₀ (sub_pos.mpr ht)).mp h
      linarith
    · simp
    · have h := hc.le_slope_of_hasDerivAt hx hy ht (Real.hasDerivAt_cos x)
      rw [slope_def_field] at h
      have h' := (le_div_iff₀ (sub_pos.mpr ht)).mp h
      linarith
  have hc2 : Real.cos x = -(1 / 2) := by
    rw [show x = Real.pi - Real.pi / 3 by dsimp [x]; ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hs2 : Real.sin x = Real.sqrt 3 / 2 := by
    rw [show x = Real.pi - Real.pi / 3 by dsimp [x]; ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [hc2, hs2] at htan
  have hroot : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hrl : (3/2 : ℝ) ≤ Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  have hru : Real.sqrt 3 ≤ (87/50 : ℝ) := by nlinarith [Real.sqrt_nonneg 3]
  have h1 : 1 - (3/4 : ℝ) * (8/3) ≤ -(1/2 : ℝ) - Real.sqrt 3 / 2 * (8/3 - x) := by
    have hdx : 8/3 - x < (43/75 : ℝ) := by dsimp [x]; linarith
    have hmul : Real.sqrt 3 / 2 * (8/3 - x) ≤ (1/2 : ℝ) := by
      calc
        _ ≤ Real.sqrt 3 / 2 * (43/75) :=
          mul_le_mul_of_nonneg_left (le_of_lt hdx) (by positivity)
        _ ≤ 1/2 := by linarith
    linarith
  have h2 := mul_nonneg (show 0 ≤ Real.sqrt 3 / 2 - 3/4 by linarith)
    (show 0 ≤ 8/3 - θ by linarith)
  linarith

private lemma angles_sum_two_pi_2d {b1 b2 u1 u2 u3 : E}
    (hb1 : ‖b1‖ = 1) (hb2 : ‖b2‖ = 1) (hb12 : @inner ℝ E _ b1 b2 = 0)
    (hu1_norm : ‖u1‖ = 1) (hu2_norm : ‖u2‖ = 1) (hu3_norm : ‖u3‖ = 1)
    (hu1_span : u1 = @inner ℝ E _ u1 b1 • b1 + @inner ℝ E _ u1 b2 • b2)
    (hu2_span : u2 = @inner ℝ E _ u2 b1 • b1 + @inner ℝ E _ u2 b2 • b2)
    (hu3_span : u3 = @inner ℝ E _ u3 b1 • b1 + @inner ℝ E _ u3 b2 • b2)
    {c1 c2 c3 : ℝ} (hc1 : 0 < c1) (hc2 : 0 < c2) (hc3 : 0 < c3)
    (hcomb : c1 • u1 + c2 • u2 + c3 • u3 = 0) :
    Real.arccos (@inner ℝ E _ u1 u2) + Real.arccos (@inner ℝ E _ u2 u3) +
      Real.arccos (@inner ℝ E _ u3 u1) = 2 * Real.pi := by
  -- Helper: represent any unit vector in span {b1, b2} by its angle in (-π, π]
  have hrep : ∀ u : E, ‖u‖ = 1 → u = @inner ℝ E _ u b1 • b1 + @inner ℝ E _ u b2 • b2 →
      ∃ φ : ℝ, -Real.pi < φ ∧ φ ≤ Real.pi ∧
        @inner ℝ E _ u b1 = Real.cos φ ∧ @inner ℝ E _ u b2 = Real.sin φ := by
    intro u hun husp
    set x := @inner ℝ E _ u b1
    set y := @inner ℝ E _ u b2
    have hxy : x ^ 2 + y ^ 2 = 1 := by
      have hsq : ‖u‖ ^ 2 = x ^ 2 + y ^ 2 := by
        conv_lhs => rw [husp]
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          hb1, hb2, mul_one, mul_one, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, hb12]
        ring
      rw [hun] at hsq; linarith
    set z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
    have hzn : ‖z‖ = 1 := by
      have hsq : ‖z‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
        exact hxy
      nlinarith [norm_nonneg z]
    refine ⟨Complex.arg z, Complex.neg_pi_lt_arg z, Complex.arg_le_pi z, ?_, ?_⟩
    · have hc := Complex.cos_arg (show z ≠ 0 by intro h0; rw [h0, norm_zero] at hzn; norm_num at hzn)
      have hre : z.re = x := by simp [z]
      rw [hzn, div_one, hre] at hc
      exact hc.symm
    · have hs := Complex.sin_arg z
      have him : z.im = y := by simp [z]
      rw [hzn, div_one, him] at hs
      exact hs.symm
  obtain ⟨φ1, hφ1_l, hφ1_u, hx1, hy1⟩ := hrep u1 hu1_norm hu1_span
  obtain ⟨φ2, hφ2_l, hφ2_u, hx2, hy2⟩ := hrep u2 hu2_norm hu2_span
  obtain ⟨φ3, hφ3_l, hφ3_u, hx3, hy3⟩ := hrep u3 hu3_norm hu3_span
  have hinner_cos : ∀ (u v : E) (a b : ℝ),
      u = Real.cos a • b1 + Real.sin a • b2 →
      v = Real.cos b • b1 + Real.sin b • b2 →
      @inner ℝ E _ u v = Real.cos (a - b) := by
    intro u v a b hu hv
    rw [hu, hv, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hb1, hb2, hb12,
      real_inner_comm b1 b2, hb12, Real.cos_sub]
    ring
  have hu1_e : u1 = Real.cos φ1 • b1 + Real.sin φ1 • b2 := by rw [← hx1, ← hy1]; exact hu1_span
  have hu2_e : u2 = Real.cos φ2 • b1 + Real.sin φ2 • b2 := by rw [← hx2, ← hy2]; exact hu2_span
  have hu3_e : u3 = Real.cos φ3 • b1 + Real.sin φ3 • b2 := by rw [← hx3, ← hy3]; exact hu3_span
  have hdot0 : ∀ ψ : ℝ,
      c1 * Real.cos (φ1 - ψ) + c2 * Real.cos (φ2 - ψ) + c3 * Real.cos (φ3 - ψ) = 0 := by
    intro ψ
    set v := Real.cos ψ • b1 + Real.sin ψ • b2
    have h0 := congrArg (fun w => @inner ℝ E _ w v) hcomb
    rw [inner_zero_left, inner_add_left, inner_add_left,
      inner_smul_left, inner_smul_left, inner_smul_left,
      RCLike.conj_to_real, RCLike.conj_to_real, RCLike.conj_to_real,
      hinner_cos u1 v φ1 ψ hu1_e rfl, hinner_cos u2 v φ2 ψ hu2_e rfl,
      hinner_cos u3 v φ3 ψ hu3_e rfl] at h0
    exact h0
  -- Helper for any ordered triple (a ≤ b ≤ c) of angles in (-π, π]
  have hordered : ∀ (a b c ca cb cc : ℝ),
      -Real.pi < a → a ≤ b → b ≤ c → c ≤ Real.pi →
      0 < ca → 0 < cb → 0 < cc →
      (∀ ψ : ℝ, ca * Real.cos (a - ψ) + cb * Real.cos (b - ψ) + cc * Real.cos (c - ψ) = 0) →
      Real.arccos (Real.cos (a - b)) + Real.arccos (Real.cos (b - c)) +
        Real.arccos (Real.cos (c - a)) = 2 * Real.pi := by
    intro a b c ca cb cc ha_l hab hbc hc_u hca hcb hcc h0
    have hd1_le : b - a ≤ Real.pi := by
      by_contra hgt
      push Not at hgt
      set m := (a + b) / 2
      have h1 : Real.cos (a - m) < 0 := by
        rw [← Real.cos_neg]
        apply Real.cos_neg_of_pi_div_two_lt_of_lt
        · dsimp [m]; linarith
        · dsimp [m]; linarith
      have h2 : Real.cos (b - m) < 0 := by
        apply Real.cos_neg_of_pi_div_two_lt_of_lt
        · dsimp [m]; linarith
        · dsimp [m]; linarith
      have h3 : Real.cos (c - m) < 0 := by
        apply Real.cos_neg_of_pi_div_two_lt_of_lt
        · dsimp [m]; linarith
        · dsimp [m]; linarith
      have hneg_sum : ca * Real.cos (a - m) + cb * Real.cos (b - m) + cc * Real.cos (c - m) < 0 :=
        add_neg (add_neg (mul_neg_of_pos_of_neg hca h1) (mul_neg_of_pos_of_neg hcb h2))
          (mul_neg_of_pos_of_neg hcc h3)
      linarith [h0 m]
    have hd2_le : c - b ≤ Real.pi := by
      by_contra hgt
      push Not at hgt
      set m := (b + c) / 2
      have h1 : Real.cos (c - m) < 0 := by
        apply Real.cos_neg_of_pi_div_two_lt_of_lt
        · dsimp [m]; linarith
        · dsimp [m]; linarith
      have h2 : Real.cos (b - m) < 0 := by
        rw [← Real.cos_neg]
        apply Real.cos_neg_of_pi_div_two_lt_of_lt
        · dsimp [m]; linarith
        · dsimp [m]; linarith
      have h3 : Real.cos (a - m) < 0 := by
        rw [← Real.cos_neg]
        apply Real.cos_neg_of_pi_div_two_lt_of_lt
        · dsimp [m]; linarith
        · dsimp [m]; linarith
      have hneg_sum : ca * Real.cos (a - m) + cb * Real.cos (b - m) + cc * Real.cos (c - m) < 0 :=
        add_neg (add_neg (mul_neg_of_pos_of_neg hca h3) (mul_neg_of_pos_of_neg hcb h2))
          (mul_neg_of_pos_of_neg hcc h1)
      linarith [h0 m]
    have hd3_le : a + 2 * Real.pi - c ≤ Real.pi := by
      by_contra hgt
      push Not at hgt
      set m := (a + c) / 2
      have h1 : 0 < Real.cos (a - m) := Real.cos_pos_of_mem_Ioo ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
      have h2 : 0 < Real.cos (b - m) := Real.cos_pos_of_mem_Ioo ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
      have h3 : 0 < Real.cos (c - m) := Real.cos_pos_of_mem_Ioo ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
      have hpos_sum : 0 < ca * Real.cos (a - m) + cb * Real.cos (b - m) + cc * Real.cos (c - m) :=
        add_pos (add_pos (mul_pos hca h1) (mul_pos hcb h2)) (mul_pos hcc h3)
      linarith [h0 m]
    have he1 : Real.arccos (Real.cos (a - b)) = b - a := by
      rw [← Real.cos_neg, neg_sub]
      exact Real.arccos_cos (by linarith) hd1_le
    have he2 : Real.arccos (Real.cos (b - c)) = c - b := by
      rw [← Real.cos_neg, neg_sub]
      exact Real.arccos_cos (by linarith) hd2_le
    have he3 : Real.arccos (Real.cos (c - a)) = a + 2 * Real.pi - c := by
      have hcos : Real.cos (c - a) = Real.cos (a + 2 * Real.pi - c) := by
        rw [show a + 2 * Real.pi - c = 2 * Real.pi - (c - a) by ring, Real.cos_two_pi_sub]
      rw [hcos]
      exact Real.arccos_cos (by linarith) hd3_le
    rw [he1, he2, he3]
    ring
  rw [hinner_cos u1 u2 φ1 φ2 hu1_e hu2_e,
      hinner_cos u2 u3 φ2 φ3 hu2_e hu3_e,
      hinner_cos u3 u1 φ3 φ1 hu3_e hu1_e]
  have hcos_sym : ∀ x y : ℝ, Real.cos (x - y) = Real.cos (y - x) := fun x y => by
    rw [← Real.cos_neg, neg_sub]
  rcases le_total φ1 φ2 with h12 | h21
  · rcases le_total φ2 φ3 with h23 | h32
    · exact hordered φ1 φ2 φ3 c1 c2 c3 hφ1_l h12 h23 hφ3_u hc1 hc2 hc3 hdot0
    · rcases le_total φ1 φ3 with h13 | h31
      · have h := hordered φ1 φ3 φ2 c1 c3 c2 hφ1_l h13 h32 hφ2_u hc1 hc3 hc2 (fun ψ => by linarith [hdot0 ψ])
        rw [hcos_sym φ1 φ3, hcos_sym φ3 φ2, hcos_sym φ2 φ1] at h
        linarith
      · have h := hordered φ3 φ1 φ2 c3 c1 c2 hφ3_l h31 h12 hφ2_u hc3 hc1 hc2 (fun ψ => by linarith [hdot0 ψ])
        linarith
  · rcases le_total φ1 φ3 with h13 | h31
    · have h := hordered φ2 φ1 φ3 c2 c1 c3 hφ2_l h21 h13 hφ3_u hc2 hc1 hc3 (fun ψ => by linarith [hdot0 ψ])
      rw [hcos_sym φ2 φ1, hcos_sym φ1 φ3, hcos_sym φ3 φ2] at h
      linarith
    · rcases le_total φ2 φ3 with h23 | h32
      · have h := hordered φ2 φ3 φ1 c2 c3 c1 hφ2_l h23 h31 hφ1_u hc2 hc3 hc1 (fun ψ => by linarith [hdot0 ψ])
        linarith
      · have h := hordered φ3 φ2 φ1 c3 c2 c1 hφ3_l h32 h21 hφ1_u hc3 hc2 hc1 (fun ψ => by linarith [hdot0 ψ])
        rw [hcos_sym φ3 φ2, hcos_sym φ2 φ1, hcos_sym φ1 φ3] at h
        linarith

/-! Part 4: Normal Cone Measure Upper Bound via Closest Point and 2D Caratheodory -/


private lemma normalCone_three_vec_bound {Nv : Set E} (hmNv : MeasurableSet Nv)
    {n₀ w1 w2 w3 : E} {s c1 c2 c3 : ℝ}
    (hn₀_norm : ‖n₀‖ = 1) (hs_pos : 0 < s) (hs_le_half : s ≤ 1 / 2)
    (hw1_u : ‖w1‖ = 1) (hw2_u : ‖w2‖ = 1) (hw3_u : ‖w3‖ = 1)
    (hw1_s : @inner ℝ E _ n₀ w1 = s) (hw2_s : @inner ℝ E _ n₀ w2 = s) (hw3_s : @inner ℝ E _ n₀ w3 = s)
    (hc1_pos : 0 < c1) (hc2_pos : 0 < c2) (hc3_pos : 0 < c3)
    (hc_sum : c1 + (c2 + c3) = 1)
    (hc_eq : c1 • w1 + (c2 • w2 + c3 • w3) = s • n₀)
    (hsubT : Nv ⊆ {x : E | 0 ≤ @inner ℝ E _ x w1 ∧ 0 ≤ @inner ℝ E _ x w2 ∧ 0 ≤ @inner ℝ E _ x w3}) :
    (s ≤ 1 / 4 → gWeight Nv < (1 / 12 : ℝ) * gWeight Set.univ) ∧
    gWeight Nv ≤ (1 / 6 : ℝ) * gWeight Set.univ := by
  have hguniv_pos : 0 < gWeight Set.univ := gWeight_pos_univ
  have hs_sq_lt : s ^ 2 < 1 := by
    have h1 : s ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (le_of_lt hs_pos) hs_le_half 2
    linarith
  set r := Real.sqrt (1 - s ^ 2)
  have hr_sq : r ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by linarith)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  set u1 := r⁻¹ • (w1 - s • n₀)
  set u2 := r⁻¹ • (w2 - s • n₀)
  set u3 := r⁻¹ • (w3 - s • n₀)
  have hu_props : ∀ w : E, ‖w‖ = 1 → @inner ℝ E _ n₀ w = s →
      ‖r⁻¹ • (w - s • n₀)‖ = 1 ∧ @inner ℝ E _ (r⁻¹ • (w - s • n₀)) n₀ = 0 := by
    intro w hw hws
    refine ⟨?_, ?_⟩
    · have hsq : ‖w - s • n₀‖ ^ 2 = r ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, hn₀_norm, hw,
          inner_smul_right, real_inner_comm n₀ w, hws, hr_sq]
        ring
      have hnm : ‖w - s • n₀‖ = r := by
        rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (le_of_lt hr_pos)]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos, hnm,
        inv_mul_cancel₀ (ne_of_gt hr_pos)]
    · rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hn₀_norm, real_inner_comm n₀ w, hws]
      ring
  obtain ⟨hu1_norm, hu1_orth⟩ := hu_props w1 hw1_u hw1_s
  obtain ⟨hu2_norm, hu2_orth⟩ := hu_props w2 hw2_u hw2_s
  obtain ⟨hu3_norm, hu3_orth⟩ := hu_props w3 hw3_u hw3_s
  obtain ⟨b1, hb1_norm, hb1_orth⟩ := exists_ortho_unit n₀ hn₀_norm
  set b2 := cross n₀ b1
  have hb2_norm : ‖b2‖ = 1 := by
    have hsq : ‖b2‖ ^ 2 = 1 := by
      rw [cross_norm_sq, hn₀_norm, hb1_norm, real_inner_comm b1 n₀, hb1_orth]; ring
    rw [← Real.sqrt_sq (norm_nonneg b2), hsq, Real.sqrt_one]
  have hb12_orth : @inner ℝ E _ b1 b2 = 0 := by
    rw [real_inner_comm]; exact cross_inner_right n₀ b1
  have hspan : ∀ u : E, @inner ℝ E _ u n₀ = 0 →
      u = @inner ℝ E _ u b1 • b1 + @inner ℝ E _ u b2 • b2 := by
    intro u hu
    let B := mkOrthoBasis n₀ b1 hn₀_norm hb1_norm (by rw [real_inner_comm]; exact hb1_orth)
    have hsum := (B.sum_repr' u).symm
    rw [Fin.sum_univ_three] at hsum
    have hB0 : B 0 = n₀ := by simp [B, mkOrthoBasis]
    have hB1 : B 1 = b1 := by simp [B, mkOrthoBasis]
    have hB2 : B 2 = b2 := by simp [B, mkOrthoBasis, b2]
    rw [hB0, hB1, hB2, real_inner_comm u n₀, hu, zero_smul, zero_add,
      real_inner_comm u b1, real_inner_comm u b2] at hsum
    exact hsum
  have hu_comb : c1 • u1 + c2 • u2 + c3 • u3 = 0 := by
    calc c1 • u1 + c2 • u2 + c3 • u3
        = r⁻¹ • ((c1 • w1 + (c2 • w2 + c3 • w3)) - (c1 + (c2 + c3)) • (s • n₀)) := by
          dsimp [u1, u2, u3]; module
      _ = r⁻¹ • (s • n₀ - s • n₀) := by rw [hc_eq, hc_sum, one_smul]
      _ = 0 := by simp
  have hang_sum := angles_sum_two_pi_2d hb1_norm hb2_norm hb12_orth
    hu1_norm hu2_norm hu3_norm
    (hspan u1 hu1_orth) (hspan u2 hu2_orth) (hspan u3 hu3_orth)
    hc1_pos hc2_pos hc3_pos hu_comb
  set θ12 := Real.arccos (@inner ℝ E _ u1 u2)
  set θ23 := Real.arccos (@inner ℝ E _ u2 u3)
  set θ31 := Real.arccos (@inner ℝ E _ u3 u1)
  have hcos_u : ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 →
      Real.cos (Real.arccos (@inner ℝ E _ x y)) = @inner ℝ E _ x y := by
    intro x y hx hy
    have h := abs_real_inner_le_norm x y
    rw [hx, hy, mul_one] at h
    exact Real.cos_arccos (abs_le.mp h).1 (abs_le.mp h).2
  have hw_inner : ∀ (wa wb ua ub : E),
      ua = r⁻¹ • (wa - s • n₀) → ub = r⁻¹ • (wb - s • n₀) →
      @inner ℝ E _ ua n₀ = 0 → @inner ℝ E _ ub n₀ = 0 →
      @inner ℝ E _ wa wb = s ^ 2 + (1 - s ^ 2) * @inner ℝ E _ ua ub := by
    intro wa wb ua ub hua hub hoa hob
    have hwa : wa = s • n₀ + r • ua := by
      rw [hua, smul_inv_smul₀ (ne_of_gt hr_pos)]; abel
    have hwb : wb = s • n₀ + r • ub := by
      rw [hub, smul_inv_smul₀ (ne_of_gt hr_pos)]; abel
    have h_nn : @inner ℝ E _ (s • n₀) (s • n₀) = s ^ 2 := by
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hn₀_norm]; ring
    have h_nu : @inner ℝ E _ (s • n₀) (r • ub) = 0 := by
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm ub n₀, hob]; ring
    have h_un : @inner ℝ E _ (r • ua) (s • n₀) = 0 := by
      rw [real_inner_smul_left, real_inner_smul_right, hoa]; ring
    have h_uu : @inner ℝ E _ (r • ua) (r • ub) = (1 - s ^ 2) * @inner ℝ E _ ua ub := by
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq, hr_sq]
    rw [hwa, hwb, inner_add_left, inner_add_right, inner_add_right, h_nn, h_nu, h_un, h_uu]
    ring
  have h12_eq : @inner ℝ E _ w1 w2 = s ^ 2 + (1 - s ^ 2) * Real.cos θ12 := by
    rw [hcos_u u1 u2 hu1_norm hu2_norm]
    exact hw_inner w1 w2 u1 u2 rfl rfl hu1_orth hu2_orth
  have h23_eq : @inner ℝ E _ w2 w3 = s ^ 2 + (1 - s ^ 2) * Real.cos θ23 := by
    rw [hcos_u u2 u3 hu2_norm hu3_norm]
    exact hw_inner w2 w3 u2 u3 rfl rfl hu2_orth hu3_orth
  have h31_eq : @inner ℝ E _ w3 w1 = s ^ 2 + (1 - s ^ 2) * Real.cos θ31 := by
    rw [hcos_u u3 u1 hu3_norm hu1_norm]
    exact hw_inner w3 w1 u3 u1 rfl rfl hu3_orth hu1_orth
  have hne_pair : ∀ wa wb : E, @inner ℝ E _ n₀ wa = s → @inner ℝ E _ n₀ wb = s → wa ≠ -wb := by
    intro wa wb ha hb heq
    have h0 := congrArg (fun x => @inner ℝ E _ n₀ x) heq
    rw [inner_neg_right, ha, hb] at h0
    linarith
  have hmh : ∀ w : E, MeasurableSet {x : E | 0 ≤ @inner ℝ E _ x w} := fun w =>
    (isClosed_le continuous_const (continuous_id.inner continuous_const)).measurableSet
  have hmT : MeasurableSet {x : E | 0 ≤ @inner ℝ E _ x w1 ∧ 0 ≤ @inner ℝ E _ x w2 ∧ 0 ≤ @inner ℝ E _ x w3} :=
    (hmh w1).inter ((hmh w2).inter (hmh w3))
  have hleT := gWeight_mono hsubT hmNv hmT
  rw [gWeight_tri_cone hw1_u hw2_u hw3_u
    (hne_pair w1 w2 hw1_s hw2_s) (hne_pair w2 w3 hw2_s hw3_s) (hne_pair w3 w1 hw3_s hw1_s),
    h12_eq, h23_eq, h31_eq] at hleT
  constructor
  · intro hs14
    have hb1 := (arccos_wedge_five_sixths (le_of_lt hs_pos) hs14 (Real.arccos_nonneg _) (Real.arccos_le_pi _) (θ := θ12)).1
    have hb2 := (arccos_wedge_five_sixths (le_of_lt hs_pos) hs14 (Real.arccos_nonneg _) (Real.arccos_le_pi _) (θ := θ23)).1
    have hb3 := (arccos_wedge_five_sixths (le_of_lt hs_pos) hs14 (Real.arccos_nonneg _) (Real.arccos_le_pi _) (θ := θ31)).1
    have hstrict_sum :
        Real.arccos (-(s ^ 2 + (1 - s ^ 2) * Real.cos θ12)) +
        Real.arccos (-(s ^ 2 + (1 - s ^ 2) * Real.cos θ23)) +
        Real.arccos (-(s ^ 2 + (1 - s ^ 2) * Real.cos θ31)) < (4 / 3) * Real.pi := by
      have hex_pos : 0 < θ12 ∨ 0 < θ23 ∨ 0 < θ31 := by
        by_contra hnot
        push Not at hnot
        linarith [Real.pi_pos]
      rcases hex_pos with hp | hp | hp
      · have hlt1 := (arccos_wedge_five_sixths (le_of_lt hs_pos) hs14 (le_of_lt hp) (Real.arccos_le_pi _)).2 hp
        linarith
      · have hlt2 := (arccos_wedge_five_sixths (le_of_lt hs_pos) hs14 (le_of_lt hp) (Real.arccos_le_pi _)).2 hp
        linarith
      · have hlt3 := (arccos_wedge_five_sixths (le_of_lt hs_pos) hs14 (le_of_lt hp) (Real.arccos_le_pi _)).2 hp
        linarith
    have hfrac : (Real.arccos (-(s ^ 2 + (1 - s ^ 2) * Real.cos θ12)) +
        Real.arccos (-(s ^ 2 + (1 - s ^ 2) * Real.cos θ23)) +
        Real.arccos (-(s ^ 2 + (1 - s ^ 2) * Real.cos θ31)) - Real.pi) / (4 * Real.pi) < 1 / 12 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hmul : ((Real.arccos (-(s ^ 2 + (1 - s ^ 2) * Real.cos θ12)) +
        Real.arccos (-(s ^ 2 + (1 - s ^ 2) * Real.cos θ23)) +
        Real.arccos (-(s ^ 2 + (1 - s ^ 2) * Real.cos θ31)) - Real.pi) / (4 * Real.pi)) *
        gWeight Set.univ < (1 / 12 : ℝ) * gWeight Set.univ :=
      mul_lt_mul_of_pos_right hfrac hguniv_pos
    linarith
  · have hb1 := arccos_wedge_linear_le (le_of_lt hs_pos) hs_le_half (Real.arccos_nonneg _) (Real.arccos_le_pi _) (θ := θ12)
    have hb2 := arccos_wedge_linear_le (le_of_lt hs_pos) hs_le_half (Real.arccos_nonneg _) (Real.arccos_le_pi _) (θ := θ23)
    have hb3 := arccos_wedge_linear_le (le_of_lt hs_pos) hs_le_half (Real.arccos_nonneg _) (Real.arccos_le_pi _) (θ := θ31)
    have hfrac : (Real.arccos (-(s ^ 2 + (1 - s ^ 2) * Real.cos θ12)) +
        Real.arccos (-(s ^ 2 + (1 - s ^ 2) * Real.cos θ23)) +
        Real.arccos (-(s ^ 2 + (1 - s ^ 2) * Real.cos θ31)) - Real.pi) / (4 * Real.pi) ≤ 1 / 6 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [Real.pi_pos]
    have hmul : ((Real.arccos (-(s ^ 2 + (1 - s ^ 2) * Real.cos θ12)) +
        Real.arccos (-(s ^ 2 + (1 - s ^ 2) * Real.cos θ23)) +
        Real.arccos (-(s ^ 2 + (1 - s ^ 2) * Real.cos θ31)) - Real.pi) / (4 * Real.pi)) *
        gWeight Set.univ ≤ (1 / 6 : ℝ) * gWeight Set.univ :=
      mul_le_mul_of_nonneg_right hfrac (le_of_lt hguniv_pos)
    linarith


private lemma smallHull_cone_bound {Nv : Set E} {W : Finset E}
    (hmNv : MeasurableSet Nv) (hW_unit : ∀ w ∈ W, ‖w‖ = 1)
    (hNv_sub : ∀ w ∈ W, Nv ⊆ {x : E | 0 ≤ @inner ℝ E _ x w})
    (hHalf : ∃ p ∈ convexHull ℝ (W : Set E), ‖p‖ ≤ 1 / 2) :
    ((∃ p ∈ convexHull ℝ (W : Set E), ‖p‖ ≤ 1 / 4) →
      gWeight Nv < (1 / 12 : ℝ) * gWeight Set.univ) ∧
    gWeight Nv ≤ (1 / 6 : ℝ) * gWeight Set.univ := by
  classical
  have hK_comp : IsCompact (convexHull ℝ (W : Set E)) := Set.Finite.isCompact_convexHull (𝕜 := ℝ) W.finite_toSet
  obtain ⟨p₀, hp₀, hnorm₀⟩ := hHalf
  have hK_ne : (convexHull ℝ (W : Set E)).Nonempty := ⟨p₀, hp₀⟩
  obtain ⟨p, hpK, hp_min⟩ := hK_comp.exists_isMinOn hK_ne continuous_norm.continuousOn
  have hguniv_pos : 0 < gWeight Set.univ := gWeight_pos_univ
  by_cases hp0 : p = 0
  · -- 0 ∈ conv(W): Nv lies in a hyperplane, hence gWeight Nv = 0
    have h0K : (0 : E) ∈ convexHull ℝ (W : Set E) := hp0 ▸ hpK
    rw [Finset.convexHull_eq] at h0K
    rcases h0K with ⟨c, hc_nn, hc_sum, hc_eq⟩
    rw [Finset.centerMass, hc_sum, inv_one, one_smul] at hc_eq
    simp only [id_eq] at hc_eq
    have hex : ∃ w0 ∈ W, 0 < c w0 := by
      by_contra hall0
      push Not at hall0
      have h0 : ∑ w ∈ W, c w = 0 := Finset.sum_eq_zero (fun w hw => le_antisymm (hall0 w hw) (hc_nn w hw))
      linarith
    rcases hex with ⟨w0, hw0, hcw0⟩
    have hw0_ne : w0 ≠ 0 := fun h => by have := hW_unit w0 hw0; rw [h, norm_zero] at this; norm_num at this
    have hsub_hyp : Nv ⊆ {x : E | @inner ℝ E _ x w0 = 0} := by
      intro x hx
      have hsum0 : ∑ w ∈ W, c w * @inner ℝ E _ x w = 0 := by
        have h0 := congrArg (fun y => @inner ℝ E _ x y) hc_eq
        rw [inner_zero_right, inner_sum] at h0
        rw [← h0]
        apply Finset.sum_congr rfl
        intro w _; rw [inner_smul_right]
      have hnn : ∀ w ∈ W, 0 ≤ c w * @inner ℝ E _ x w := fun w hw =>
        mul_nonneg (hc_nn w hw) (hNv_sub w hw hx)
      have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 w0 hw0
      exact (mul_eq_zero.mp hall).resolve_left (ne_of_gt hcw0)
    have hmeas_hyp : MeasurableSet {x : E | @inner ℝ E _ x w0 = 0} :=
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
    have hle0 : gWeight Nv ≤ 0 := by
      calc gWeight Nv ≤ gWeight {x : E | @inner ℝ E _ x w0 = 0} := gWeight_mono hsub_hyp hmNv hmeas_hyp
        _ = 0 := gWeight_hyperplane_eq_zero hw0_ne
    exact ⟨fun _ => by linarith, by linarith⟩
  · -- p ≠ 0: let s = ‖p‖ > 0 and n₀ = s⁻¹ • p
    set s := ‖p‖
    have hs_pos : 0 < s := norm_pos_iff.mpr hp0
    set n₀ : E := s⁻¹ • p
    have hn₀_norm : ‖n₀‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs_pos, inv_mul_cancel₀ (ne_of_gt hs_pos)]
    have hinner_ge_s : ∀ y ∈ convexHull ℝ (W : Set E), s ≤ @inner ℝ E _ n₀ y := by
      intro y hy
      have hge : 0 ≤ @inner ℝ E _ p (y - p) := by
        by_contra hlt
        push Not at hlt
        set d := y - p
        set t : ℝ := min 1 ((-@inner ℝ E _ p d) / (‖d‖ ^ 2 + 1))
        have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (by linarith) (by positivity))
        have ht_le1 : t ≤ 1 := min_le_left _ _
        have hmem : p + t • d ∈ convexHull ℝ (W : Set E) := by
          have heq : p + t • d = (1 - t) • p + t • y := by dsimp [d]; module
          rw [heq]
          exact convex_convexHull ℝ (W : Set E) hpK hy (by linarith) (le_of_lt ht_pos) (by ring)
        have hmin_le : ‖p‖ ≤ ‖p + t • d‖ := hp_min hmem
        have hsq_le : ‖p‖ ^ 2 ≤ ‖p + t • d‖ ^ 2 := by nlinarith [norm_nonneg p, norm_nonneg (p + t • d)]
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, inner_smul_right] at hsq_le
        have htd : t * (‖d‖ ^ 2 + 1) ≤ -@inner ℝ E _ p d := by
          have h1 : t ≤ (-@inner ℝ E _ p d) / (‖d‖ ^ 2 + 1) := min_le_right _ _
          have h2 : 0 < ‖d‖ ^ 2 + 1 := by positivity
          exact (le_div_iff₀ h2).mp h1
        have hsq_lt : 2 * (t * @inner ℝ E _ p d) + (t * ‖d‖) ^ 2 < 0 := by
          have : (t * ‖d‖) ^ 2 = t * (t * ‖d‖ ^ 2) := by ring
          nlinarith
        linarith
      rw [inner_sub_right, real_inner_self_eq_norm_sq] at hge
      simp only [n₀, inner_smul_left, RCLike.conj_to_real]
      have h1 : s * s ≤ @inner ℝ E _ p y := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hs_pos))
      rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hs_pos), one_mul] at h2
    have hs_le_half : s ≤ 1 / 2 := (hp_min hp₀).trans hnorm₀
    have hs_le_quarter (h : ∃ p ∈ convexHull ℝ (W : Set E), ‖p‖ ≤ 1 / 4) :
        s ≤ 1 / 4 := by
      obtain ⟨y, hy, hyNorm⟩ := h
      exact (hp_min hy).trans hyNorm
    -- Restrict to face W* = {w ∈ W : ⟪n₀, w⟫ = s}
    set Ws : Finset E := W.filter (fun w => @inner ℝ E _ n₀ w = s)
    have hpWs : p ∈ convexHull ℝ (Ws : Set E) := by
      rw [Finset.convexHull_eq] at hpK ⊢
      rcases hpK with ⟨c, hc_nn, hc_sum, hc_eq⟩
      rw [Finset.centerMass, hc_sum, inv_one, one_smul] at hc_eq
      simp only [id_eq] at hc_eq
      have hdiff_sum : ∑ w ∈ W, c w * (@inner ℝ E _ n₀ w - s) = 0 := by
        have h1 : @inner ℝ E _ n₀ p = s := by
          simp only [n₀, real_inner_smul_left, real_inner_self_eq_norm_sq]
          change s⁻¹ * s ^ 2 = s
          field_simp [ne_of_gt hs_pos]
        have h2 : ∑ w ∈ W, c w * @inner ℝ E _ n₀ w = s := by
          rw [← h1, ← hc_eq, inner_sum]
          apply Finset.sum_congr rfl
          intro w _; rw [inner_smul_right]
        calc ∑ w ∈ W, c w * (@inner ℝ E _ n₀ w - s)
            = (∑ w ∈ W, c w * @inner ℝ E _ n₀ w) - (∑ w ∈ W, c w) * s := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl; intro w _; ring
          _ = s - 1 * s := by rw [h2, hc_sum]
          _ = 0 := by ring
      have hnn_d : ∀ w ∈ W, 0 ≤ c w * (@inner ℝ E _ n₀ w - s) := by
        intro w hw
        have hge := hinner_ge_s w (subset_convexHull ℝ (W : Set E) (Finset.mem_coe.mpr hw))
        exact mul_nonneg (hc_nn w hw) (by linarith)
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hnn_d).mp hdiff_sum
      have hc0_out : ∀ w ∈ W, w ∉ Ws → c w = 0 := by
        intro w hw hnot
        have hne : @inner ℝ E _ n₀ w ≠ s := fun heq => hnot (Finset.mem_filter.mpr ⟨hw, heq⟩)
        exact (mul_eq_zero.mp (hall0 w hw)).resolve_right (sub_ne_zero.mpr hne)
      have hsum_Ws : ∑ w ∈ Ws, c w = 1 := by
        rw [← hc_sum]
        exact Finset.sum_subset (Finset.filter_subset _ _) (fun w hw hnot => hc0_out w hw hnot)
      refine ⟨c, fun w hw => hc_nn w (Finset.mem_filter.mp hw).1, hsum_Ws, ?_⟩
      rw [Finset.centerMass, hsum_Ws, inv_one, one_smul]
      simp only [id_eq]
      rw [← hc_eq]
      exact Finset.sum_subset (Finset.filter_subset _ _) (fun w hw hnot => by simp [hc0_out w hw hnot])
    -- Caratheodory on Ws
    rw [convexHull_eq_union] at hpWs
    simp only [Set.mem_iUnion] at hpWs
    rcases hpWs with ⟨F, hFsub, hFai, hpF⟩
    have hF_in_W : ∀ w ∈ F, w ∈ W ∧ @inner ℝ E _ n₀ w = s := by
      intro w hw
      have h1 : w ∈ Ws := Finset.mem_coe.mp (hFsub (Finset.mem_coe.mpr hw))
      exact Finset.mem_filter.mp h1
    have hF_ne : F.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp] at hpF
      simp at hpF
    -- Bound F.card ≤ 3 since F lies in the affine hyperplane {y : ⟪n₀, y⟫ = s}
    have hF_le3 : F.card ≤ 3 := by
      obtain ⟨w0, hw0F⟩ := hF_ne
      set F' := F.erase w0
      have hli_diff : LinearIndependent ℝ (fun u : F' => (u : E) - w0) := by
        have h := (affineIndependent_iff_linearIndependent_vsub ℝ (fun u : F => (u : E)) ⟨w0, hw0F⟩)
        have hli := h.mp hFai
        let f : F' → {x : F // x ≠ ⟨w0, hw0F⟩} := fun u =>
          ⟨⟨u.1, (Finset.mem_erase.mp u.2).2⟩, fun hc => (Finset.mem_erase.mp u.2).1 (congrArg Subtype.val hc)⟩
        have hf_inj : Function.Injective f := fun a b hab => Subtype.ext (congrArg (fun x => x.1.1) hab)
        exact hli.comp f hf_inj
      -- Adjoin n₀ to get a linearly independent family of size F'.card + 1 in E
      let g : Option F' → E := fun o => match o with | none => n₀ | some u => (u : E) - w0
      have hg_li : LinearIndependent ℝ g := by
        rw [Fintype.linearIndependent_iff]
        intro a hsum
        rw [Fintype.sum_option] at hsum
        have ha_none : a none = 0 := by
          have h0 := congrArg (fun x => @inner ℝ E _ n₀ x) hsum
          rw [inner_zero_right, inner_add_right, inner_smul_right, inner_sum,
            real_inner_self_eq_norm_sq, hn₀_norm] at h0
          have hsum0 : ∑ u : F', @inner ℝ E _ n₀ (a (some u) • ((u : E) - w0)) = 0 := by
            apply Finset.sum_eq_zero
            intro u _
            rw [inner_smul_right, inner_sub_right,
              (hF_in_W u.1 (Finset.mem_erase.mp u.2).2).2, (hF_in_W w0 hw0F).2, sub_self, mul_zero]
          rw [hsum0] at h0
          linarith
        have hrest := Fintype.linearIndependent_iff.mp hli_diff (fun u => a (some u)) (by
          rw [ha_none, zero_smul, zero_add] at hsum
          exact hsum)
        intro o
        cases o with
        | none => exact ha_none
        | some u => exact hrest u
      have hcard_le := hg_li.fintype_card_le_finrank
      simp only [Fintype.card_option, Fintype.card_coe, finrank_euclideanSpace_fin] at hcard_le
      have hF'_card : F'.card = F.card - 1 := Finset.card_erase_of_mem hw0F
      have hpos : 1 ≤ F.card := Finset.card_pos.mpr ⟨w0, hw0F⟩
      omega
    -- Helper for the 2-vector case
    have htwo_case : ∀ w1 w2 : E, w1 ∈ W → w2 ∈ W →
        @inner ℝ E _ n₀ w1 = s → @inner ℝ E _ n₀ w2 = s →
        p ∈ convexHull ℝ ({w1, w2} : Set E) →
        ((∃ y ∈ convexHull ℝ (W : Set E), ‖y‖ ≤ 1 / 4) →
          gWeight Nv < (1 / 12 : ℝ) * gWeight Set.univ) ∧
        gWeight Nv ≤ (1 / 6 : ℝ) * gWeight Set.univ := by
      intro w1 w2 hw1W hw2W h1s h2s hp12
      rw [convexHull_pair] at hp12
      rcases hp12 with ⟨a, b, ha, hb, hab, hp_eq⟩
      have hu1 : ‖w1‖ = 1 := hW_unit w1 hw1W
      have hu2 : ‖w2‖ = 1 := hW_unit w2 hw2W
      set v1 := w1 - s • n₀
      set v2 := w2 - s • n₀
      have hv1_sq : ‖v1‖ ^ 2 = 1 - s ^ 2 := by
        dsimp [v1]
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, hn₀_norm, hu1,
          inner_smul_right, real_inner_comm n₀ w1, h1s]
        ring
      have hv2_sq : ‖v2‖ ^ 2 = 1 - s ^ 2 := by
        dsimp [v2]
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, hn₀_norm, hu2,
          inner_smul_right, real_inner_comm n₀ w2, h2s]
        ring
      have hv_pos : 0 < 1 - s ^ 2 := by nlinarith
      have hcomb_v : a • v1 + b • v2 = 0 := by
        have hps : p = s • n₀ := by
          simp only [n₀, smul_smul, mul_inv_cancel₀ (ne_of_gt hs_pos), one_smul]
        calc a • v1 + b • v2
            = (a • w1 + b • w2) - (a + b) • (s • n₀) := by dsimp [v1, v2]; module
          _ = p - p := by rw [hp_eq, hab, one_smul, ← hps]
          _ = 0 := sub_self p
      have hv_opp : v2 = -v1 := by
        have h1 : a • v1 = -(b • v2) := eq_neg_of_add_eq_zero_left hcomb_v
        have hnsq : a ^ 2 * (1 - s ^ 2) = b ^ 2 * (1 - s ^ 2) := by
          have := congrArg (fun x => ‖x‖ ^ 2) h1
          simp only [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hv1_sq, hv2_sq] at this
          exact this
        have hfac : (a - b) * (a + b) * (1 - s ^ 2) = 0 := by linarith
        have hsub0 : a - b = 0 := by
          have hne_s : 1 - s ^ 2 ≠ 0 := ne_of_gt hv_pos
          have hne_ab : a + b ≠ 0 := by linarith
          exact ((mul_eq_zero.mp hfac).resolve_right hne_s |> mul_eq_zero.mp).resolve_right hne_ab
        have hab_eq : a = b := sub_eq_zero.mp hsub0
        have ha_half : a = 1 / 2 := by linarith
        have hb_half : b = 1 / 2 := by linarith
        rw [ha_half, hb_half] at h1
        have h2 := congrArg (fun x => (2 : ℝ) • x) h1
        simp only [smul_neg, smul_smul] at h2
        norm_num at h2
        rw [h2, neg_neg]
      have hinn12 : @inner ℝ E _ w1 w2 = 2 * s ^ 2 - 1 := by
        have hw1_e : w1 = s • n₀ + v1 := by dsimp [v1]; abel
        have hw2_e : w2 = s • n₀ - v1 := by rw [sub_eq_add_neg, ← hv_opp]; dsimp [v2]; abel
        have hv1_orth : @inner ℝ E _ n₀ v1 = 0 := by
          dsimp [v1]
          rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn₀_norm, h1s]
          ring
        have h_nn : @inner ℝ E _ (s • n₀) (s • n₀) = s ^ 2 := by
          rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hn₀_norm]; ring
        have h_nv : @inner ℝ E _ (s • n₀) v1 = 0 := by
          rw [real_inner_smul_left, hv1_orth, mul_zero]
        have h_vn : @inner ℝ E _ v1 (s • n₀) = 0 := by
          rw [real_inner_smul_right, real_inner_comm n₀ v1, hv1_orth, mul_zero]
        rw [hw1_e, hw2_e, inner_add_left, inner_sub_right, h_nn, h_nv,
          inner_sub_right, h_vn, real_inner_self_eq_norm_sq, hv1_sq]
        ring
      have hne12 : w1 ≠ -w2 := by
        intro heq
        have h0 := congrArg (fun x => @inner ℝ E _ n₀ x) heq
        rw [inner_neg_right, h1s, h2s] at h0
        linarith
      have hsub12 : Nv ⊆ {x : E | 0 ≤ @inner ℝ E _ x w1 ∧ 0 ≤ @inner ℝ E _ x w2} :=
        fun x hx => ⟨hNv_sub w1 hw1W hx, hNv_sub w2 hw2W hx⟩
      have hmh : ∀ w : E, MeasurableSet {x : E | 0 ≤ @inner ℝ E _ x w} := fun w =>
        (isClosed_le continuous_const (continuous_id.inner continuous_const)).measurableSet
      have hm12 : MeasurableSet {x : E | 0 ≤ @inner ℝ E _ x w1 ∧ 0 ≤ @inner ℝ E _ x w2} :=
        (hmh w1).inter (hmh w2)
      have hle_w := gWeight_mono hsub12 hmNv hm12
      rw [gWeight_wedge hu1 hu2 hne12, hinn12] at hle_w
      constructor
      · intro hquarter
        have hs14 := hs_le_quarter hquarter
        have htrig := (arccos_wedge_five_sixths (le_of_lt hs_pos) hs14
          (show (0 : ℝ) ≤ Real.pi by positivity) le_rfl).2 Real.pi_pos
        rw [Real.cos_pi] at htrig
        have hlt_pi6 : Real.arccos (-(2 * s ^ 2 - 1)) < Real.pi / 6 := by
          convert htrig using 1 <;> ring
        have hfrac : Real.arccos (-(2 * s ^ 2 - 1)) / (2 * Real.pi) < 1 / 12 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          linarith
        have hmul : (Real.arccos (-(2 * s ^ 2 - 1)) / (2 * Real.pi)) * gWeight Set.univ <
            (1 / 12 : ℝ) * gWeight Set.univ :=
          mul_lt_mul_of_pos_right hfrac hguniv_pos
        linarith
      · have hle_pi3 : Real.arccos (-(2 * s ^ 2 - 1)) ≤ Real.pi / 3 := by
          rw [← Real.arccos_cos (by positivity : (0 : ℝ) ≤ Real.pi / 3) (by linarith [Real.pi_pos]),
            Real.cos_pi_div_three]
          exact Real.arccos_le_arccos (by nlinarith)
        have hfrac : Real.arccos (-(2 * s ^ 2 - 1)) / (2 * Real.pi) ≤ 1 / 6 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith [Real.pi_pos]
        have hmul : (Real.arccos (-(2 * s ^ 2 - 1)) / (2 * Real.pi)) * gWeight Set.univ ≤
            (1 / 6 : ℝ) * gWeight Set.univ :=
          mul_le_mul_of_nonneg_right hfrac (le_of_lt hguniv_pos)
        linarith
    have hF_cases : F.card = 1 ∨ F.card = 2 ∨ F.card = 3 := by
      have hpos : 1 ≤ F.card := Finset.card_pos.mpr hF_ne
      omega
    rcases hF_cases with hF1 | hF2 | hF3
    · obtain ⟨w1, rfl⟩ := Finset.card_eq_one.mp hF1
      simp only [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hpF
      have hw1W : w1 ∈ W := (hF_in_W w1 (Finset.mem_singleton_self w1)).1
      have h1 : s = 1 := by dsimp [s]; rw [hpF, hW_unit w1 hw1W]
      exfalso; linarith
    · obtain ⟨w1, w2, _, rfl⟩ := Finset.card_eq_two.mp hF2
      simp only [Finset.coe_insert, Finset.coe_singleton] at hpF
      exact htwo_case w1 w2 (hF_in_W w1 (by simp)).1 (hF_in_W w2 (by simp)).1
        (hF_in_W w1 (by simp)).2 (hF_in_W w2 (by simp)).2 hpF
    · obtain ⟨w1, w2, w3, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hF3
      have hw1 := hF_in_W w1 (by simp)
      have hw2 := hF_in_W w2 (by simp)
      have hw3 := hF_in_W w3 (by simp)
      rw [Finset.convexHull_eq] at hpF
      rcases hpF with ⟨c, hc_nn, hc_sum, hc_eq⟩
      rw [Finset.centerMass, hc_sum, inv_one, one_smul] at hc_eq
      simp only [id_eq] at hc_eq
      rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23] at hc_sum hc_eq
      have hc1_nn : 0 ≤ c w1 := hc_nn w1 (by simp)
      have hc2_nn : 0 ≤ c w2 := hc_nn w2 (by simp)
      have hc3_nn : 0 ≤ c w3 := hc_nn w3 (by simp)
      by_cases hc1_0 : c w1 = 0
      · apply htwo_case w2 w3 hw2.1 hw3.1 hw2.2 hw3.2
        rw [convexHull_pair]
        exact ⟨c w2, c w3, hc2_nn, hc3_nn, by linarith, by rw [hc1_0, zero_smul, zero_add] at hc_eq; exact hc_eq⟩
      · by_cases hc2_0 : c w2 = 0
        · apply htwo_case w1 w3 hw1.1 hw3.1 hw1.2 hw3.2
          rw [convexHull_pair]
          exact ⟨c w1, c w3, hc1_nn, hc3_nn, by linarith, by rw [hc2_0, zero_smul, zero_add] at hc_eq; exact hc_eq⟩
        · by_cases hc3_0 : c w3 = 0
          · apply htwo_case w1 w2 hw1.1 hw2.1 hw1.2 hw2.2
            rw [convexHull_pair]
            exact ⟨c w1, c w2, hc1_nn, hc2_nn, by linarith, by rw [hc3_0, zero_smul, add_zero] at hc_eq; exact hc_eq⟩
          · -- All three weights strictly positive!
            have hc1_pos : 0 < c w1 := lt_of_le_of_ne hc1_nn (Ne.symm hc1_0)
            have hc2_pos : 0 < c w2 := lt_of_le_of_ne hc2_nn (Ne.symm hc2_0)
            have hc3_pos : 0 < c w3 := lt_of_le_of_ne hc3_nn (Ne.symm hc3_0)
            have hps : p = s • n₀ := by
              simp only [n₀, smul_smul, mul_inv_cancel₀ (ne_of_gt hs_pos), one_smul]
            have hsubT : Nv ⊆ {x : E | 0 ≤ @inner ℝ E _ x w1 ∧ 0 ≤ @inner ℝ E _ x w2 ∧ 0 ≤ @inner ℝ E _ x w3} :=
              fun x hx => ⟨hNv_sub w1 hw1.1 hx, hNv_sub w2 hw2.1 hx, hNv_sub w3 hw3.1 hx⟩
            have hb3 := normalCone_three_vec_bound hmNv hn₀_norm hs_pos hs_le_half
              (hW_unit w1 hw1.1) (hW_unit w2 hw2.1) (hW_unit w3 hw3.1)
              hw1.2 hw2.2 hw3.2 hc1_pos hc2_pos hc3_pos hc_sum (hc_eq.trans hps) hsubT
            exact ⟨fun h => hb3.1 (hs_le_quarter h), hb3.2⟩

private lemma gWeight_biUnion_le {ι : Type*} (s : Finset ι) (f : ι → Set E)
    (hf : ∀ i ∈ s, MeasurableSet (f i)) :
    gWeight (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, gWeight (f i) := by
  classical
  unfold gWeight
  rw [← integral_finsetSum s (fun i hi => integrable_indicator_exp (hf i hi))]
  apply integral_mono (integrable_indicator_exp (Finset.measurableSet_biUnion s hf))
    (integrable_finsetSum s (fun i hi => integrable_indicator_exp (hf i hi)))
  intro x
  by_cases hx : x ∈ ⋃ i ∈ s, f i
  · rw [Set.indicator_of_mem hx]
    simp only [Set.mem_iUnion] at hx
    rcases hx with ⟨i0, hi0, hx0⟩
    have h1 := Finset.single_le_sum (f := fun i => (f i).indicator (fun y => Real.exp (-‖y‖ ^ 2)) x)
      (fun i _ => Set.indicator_nonneg (fun _ _ => le_of_lt (Real.exp_pos _)) x) hi0
    rwa [Set.indicator_of_mem hx0] at h1
  · rw [Set.indicator_of_notMem hx]
    exact Finset.sum_nonneg (fun i _ => Set.indicator_nonneg (fun _ _ => le_of_lt (Real.exp_pos _)) x)


private def coneBudget : Prop :=
  ∀ (S : Finset E) (rays : E → List E) (k : E → ℕ) (b : E),
    b ∈ S → k b = 1 → 4 ≤ (rays b).length →
    (∀ v ∈ S, ∀ d ∈ rays v, ‖d‖ = 1 ∧
      ∀ n : E, (∀ u ∈ S, @inner ℝ E _ n u ≤ @inner ℝ E _ n v) →
        0 ≤ @inner ℝ E _ n d) →
    (∀ v ∈ S, 0 < (rays v).length ∧ k v ≤ 2 ∧ ‖(rays v).sum‖ ≤ (k v : ℝ) ∧
      (k v = 1 → 3 ≤ (rays v).length) ∧ (k v = 2 → 4 ≤ (rays v).length)) →
    12 < ∑ v ∈ S, k v
private lemma rayAverage {l : List E} (hlen : 0 < l.length) :
    (l.length : ℝ)⁻¹ • l.sum ∈ convexHull ℝ (l.toFinset : Set E) := by
  classical
  have hp : (0 : ℝ) < l.length := by exact_mod_cast hlen
  have hs : (∑ i : Fin l.length, l.get i) = l.sum := by
    rw [← List.sum_ofFn, List.ofFn_get]
  rw [← hs, Finset.smul_sum]
  refine (convex_convexHull ℝ _).sum_mem (fun _ _ => inv_nonneg.mpr hp.le) ?_ ?_
  · simp [ne_of_gt hp]
  · intro i _
    exact subset_convexHull ℝ _ (by simpa using List.get_mem l i)

private lemma cone_from_average {N : Set E} {l : List E}
    (hm : MeasurableSet N) (hlen : 0 < l.length)
    (hu : ∀ z ∈ l, ‖z‖ = 1)
    (hN : ∀ z ∈ l, ∀ x ∈ N, 0 ≤ @inner ℝ E _ x z)
    {k : ℕ} (hk : ‖l.sum‖ ≤ (k : ℝ)) :
    (2 * k ≤ l.length → gWeight N ≤ (1/6 : ℝ) * gWeight Set.univ) ∧
    (4 * k ≤ l.length → gWeight N < (1/12 : ℝ) * gWeight Set.univ) := by
  classical
  have hp : (0 : ℝ) < l.length := by exact_mod_cast hlen
  have hconv := rayAverage hlen
  have hnorm : ‖(l.length : ℝ)⁻¹ • l.sum‖ = ‖l.sum‖ / (l.length : ℝ) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hp.le), div_eq_mul_inv, mul_comm]
  have hcalc (r : ℝ) (hr : (k : ℝ) ≤ r * l.length) :
      ‖(l.length : ℝ)⁻¹ • l.sum‖ ≤ r := by
    rw [hnorm, div_le_iff₀ hp]
    exact hk.trans hr
  have hbound (h : 2 * k ≤ l.length) :=
    smallHull_cone_bound hm (fun z hz => hu z (List.mem_toFinset.mp hz))
      (fun z hz x hx => hN z (List.mem_toFinset.mp hz) x hx)
      ⟨_, hconv, hcalc (1/2) (by
        have hr : (2 : ℝ) * k ≤ l.length := by exact_mod_cast h
        linarith)⟩
  refine ⟨fun h => (hbound h).2, fun h => (hbound (by omega)).1 ?_⟩
  refine ⟨_, hconv, hcalc (1/4) ?_⟩
  have hr : (4 : ℝ) * k ≤ l.length := by exact_mod_cast h
  linarith

private lemma cone_zero {N : Set E} {l : List E} (hm : MeasurableSet N)
    (hl : 0 < l.length) (hu : ∀ z ∈ l, ‖z‖ = 1)
    (hN : ∀ z ∈ l, ∀ x ∈ N, 0 ≤ @inner ℝ E _ x z)
    (hsum : l.sum = 0) : gWeight N ≤ 0 := by
  cases l with
  | nil => simp at hl
  | cons a l =>
    have hau := hu a (by simp)
    have hane : a ≠ 0 := by rintro rfl; simp at hau
    have hsub : N ⊆ {x : E | @inner ℝ E _ x a = 0} := by
      intro x hx
      have htail : 0 ≤ @inner ℝ E _ x l.sum := by
        have haux : ∀ t : List E, (∀ z ∈ t, 0 ≤ @inner ℝ E _ x z) →
            0 ≤ @inner ℝ E _ x t.sum := by
          intro t
          induction t with
          | nil => simp
          | cons z zs ih =>
            intro hz
            rw [List.sum_cons, inner_add_right]
            exact add_nonneg (hz z (by simp)) (ih (fun y hy => hz y (by simp [hy])))
        exact haux l (fun z hz => hN z (by simp [hz]) x hx)
      have heq := congrArg (fun y : E => @inner ℝ E _ x y) hsum
      rw [List.sum_cons, inner_add_right, inner_zero_right] at heq
      have h := hN a (by simp) x hx
      change @inner ℝ E _ x a = 0
      linarith
    calc
      gWeight N ≤ gWeight {x : E | @inner ℝ E _ x a = 0} :=
        gWeight_mono hsub hm ((isClosed_eq (continuous_id.inner continuous_const)
          continuous_const).measurableSet)
      _ = 0 := gWeight_hyperplane_eq_zero hane

private lemma cone_opp {N : Set E} (hm : MeasurableSet N) {a b : E}
    (ha : ‖a‖ = 1) (hab : a = -b)
    (hN1 : ∀ x ∈ N, 0 ≤ @inner ℝ E _ x a)
    (hN2 : ∀ x ∈ N, 0 ≤ @inner ℝ E _ x b) : gWeight N ≤ 0 := by
  have hb : ‖b‖ = 1 := by simpa [hab] using ha
  refine cone_zero hm (l := [a,b]) (by simp) ?_ ?_ (by simp [hab])
  · intro z hz
    have hc : z = a ∨ z = b := by simpa only [List.mem_cons, List.not_mem_nil, or_false] using hz
    rcases hc with rfl | rfl
    · exact ha
    · exact hb
  · intro z hz
    have hc : z = a ∨ z = b := by simpa only [List.mem_cons, List.not_mem_nil, or_false] using hz
    rcases hc with rfl | rfl
    · exact hN1
    · exact hN2

private lemma acos_lower {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    (4/3 : ℝ) * (1 - @inner ℝ E _ a b) ≤ Real.arccos (@inner ℝ E _ a b) := by
  let x := @inner ℝ E _ a b
  have hx := abs_real_inner_le_norm a b
  rw [ha, hb, mul_one] at hx
  have h := cos_ge_one_sub_three_quarters
    ⟨Real.arccos_nonneg x, Real.arccos_le_pi x⟩
  rw [Real.cos_arccos (abs_le.mp hx).1 (abs_le.mp hx).2] at h
  change (4/3 : ℝ) * (1 - x) ≤ Real.arccos x
  linarith

private lemma cone_three {N : Set E} {l : List E}
    (hm : MeasurableSet N) (hlen : l.length = 3) (hu : ∀ z ∈ l, ‖z‖ = 1)
    (hN : ∀ z ∈ l, ∀ x ∈ N, 0 ≤ @inner ℝ E _ x z) (hnorm : ‖l.sum‖ ≤ 1) :
    gWeight N < (1/12 : ℝ) * gWeight Set.univ := by
  rcases l with _ | ⟨a, l⟩
  · simp at hlen
  rcases l with _ | ⟨b, l⟩
  · simp at hlen
  rcases l with _ | ⟨c, l⟩
  · simp at hlen
  cases l with
  | cons d l => simp at hlen
  | nil =>
    have ha := hu a (by simp)
    have hb := hu b (by simp)
    have hc := hu c (by simp)
    have hA := hN a (by simp)
    have hB := hN b (by simp)
    have hC := hN c (by simp)
    have hpos : 0 < (1/12 : ℝ) * gWeight Set.univ :=
      mul_pos (by norm_num) gWeight_pos_univ
    by_cases hab : a = -b
    · exact (cone_opp hm ha hab hA hB).trans_lt hpos
    by_cases hbc : b = -c
    · exact (cone_opp hm hb hbc hB hC).trans_lt hpos
    by_cases hca : c = -a
    · exact (cone_opp hm hc hca hC hA).trans_lt hpos
    let T : Set E := {x : E | 0 ≤ @inner ℝ E _ x a ∧
      0 ≤ @inner ℝ E _ x b ∧ 0 ≤ @inner ℝ E _ x c}
    have hmT : MeasurableSet T := by
      have hh (w : E) : MeasurableSet {x : E | 0 ≤ @inner ℝ E _ x w} :=
        (isClosed_le continuous_const (continuous_id.inner continuous_const)).measurableSet
      exact (hh a).inter ((hh b).inter (hh c))
    have hle := gWeight_mono (show N ⊆ T from fun x hx => ⟨hA x hx, hB x hx, hC x hx⟩)
      hm hmT
    dsimp only [T] at hle
    rw [gWeight_tri_cone ha hb hc hab hbc hca] at hle
    simp only [List.sum_cons, List.sum_nil, add_zero] at hnorm
    have hs : ‖a + (b + c)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (a + (b + c))]
    rw [norm_add_sq_real, norm_add_sq_real, inner_add_right, ha, hb, hc,
      real_inner_comm c a] at hs
    have hperi := add_le_add (acos_lower ha hb) (add_le_add (acos_lower hb hc) (acos_lower hc ha))
    have hfrac : (Real.arccos (-@inner ℝ E _ a b) + Real.arccos (-@inner ℝ E _ b c) +
        Real.arccos (-@inner ℝ E _ c a) - Real.pi) / (4 * Real.pi) < 1/12 := by
      rw [div_lt_iff₀ (by positivity), Real.arccos_neg, Real.arccos_neg, Real.arccos_neg]
      linarith [Real.pi_lt_d2]
    exact hle.trans_lt (mul_lt_mul_of_pos_right hfrac gWeight_pos_univ)

theorem angular_budget : coneBudget := by
  classical
  intro S rays k b hb hb1 hbl hrays hcounts
  let N : E → Set E := fun v => {x : E | ∀ u ∈ S, @inner ℝ E _ x u ≤ @inner ℝ E _ x v}
  have hmN : ∀ v ∈ S, MeasurableSet (N v) := by
    intro v _
    have heq : N v = ⋂ u ∈ S, {x : E | @inner ℝ E _ x u ≤ @inner ℝ E _ x v} := by
      ext x
      simp [N]
    rw [heq]
    exact Finset.measurableSet_biInter S (fun u _ =>
      (isClosed_le (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)).measurableSet)
  have hcover : (Set.univ : Set E) = ⋃ v ∈ S, N v := by
    ext x
    simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
    obtain ⟨v, hv, hmax⟩ := S.exists_max_image (fun u => @inner ℝ E _ x u) ⟨b, hb⟩
    exact ⟨v, hv, fun u hu => hmax u hu⟩
  have hd (v : E) (hv : v ∈ S) := cone_from_average (hmN v hv) (hcounts v hv).1
    (fun z hz => (hrays v hv z hz).1)
    (fun z hz n hn => (hrays v hv z hz).2 n hn)
    (hcounts v hv).2.2.1
  have hpt (v : E) (hv : v ∈ S) :
      gWeight (N v) ≤ ((k v : ℝ) / 12) * gWeight Set.univ := by
    obtain ⟨hlen, hk, hn, hk1, hk2⟩ := hcounts v hv
    by_cases hz : k v = 0
    · rw [hz, Nat.cast_zero, zero_div, zero_mul]
      exact cone_zero (hmN v hv) hlen (fun z hz => (hrays v hv z hz).1)
        (fun z hz n h => (hrays v hv z hz).2 n h) (norm_le_zero_iff.mp (by simpa [hz] using hn))
    by_cases ho : k v = 1
    · rw [ho, Nat.cast_one]
      by_cases hthree : (rays v).length = 3
      · exact (cone_three (hmN v hv) hthree (fun z hz => (hrays v hv z hz).1)
          (fun z hz n h => (hrays v hv z hz).2 n h)
          (by simpa [ho] using hn)).le
      · exact ((hd v hv).2 (by have := hk1 ho; omega)).le
    have ht : k v = 2 := by omega
    have h := (hd v hv).1 (by have := hk2 ht; omega)
    rw [ht]
    convert h using 1 <;> norm_num
  have hb_lt : gWeight (N b) < ((k b : ℝ) / 12) * gWeight Set.univ := by
    rw [hb1, Nat.cast_one]
    exact (hd b hb).2 (by omega)
  have hsum := Finset.sum_lt_sum hpt ⟨b, hb, hb_lt⟩
  have hle : gWeight Set.univ ≤ ∑ v ∈ S, gWeight (N v) := by
    rw [hcover]
    exact gWeight_biUnion_le S N hmN
  rw [← Finset.sum_mul, ← Finset.sum_div, ← Nat.cast_sum] at hsum
  have hpos := gWeight_pos_univ
  by_contra! hbad
  have hreal : ((∑ v ∈ S, k v : ℕ) : ℝ) ≤ 12 := by exact_mod_cast hbad
  have hcoef : ((∑ v ∈ S, k v : ℕ) : ℝ) / 12 ≤ 1 := by linarith
  have hlast := mul_le_mul_of_nonneg_right hcoef hpos.le
  linarith

end OMA.P_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1.H2 := OMA.P_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1_H2.angular_budget
