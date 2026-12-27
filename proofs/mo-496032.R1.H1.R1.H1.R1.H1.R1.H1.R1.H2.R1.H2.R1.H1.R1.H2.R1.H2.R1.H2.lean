import OMAReductions.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open scoped Manifold ContDiff Topology Matrix
open OMA.S_mo_496032 Set Filter Function

namespace OMA.P_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2

variable {S : Type*} [TopologicalSpace S] [ChartedSpace E2 S]

private noncomputable def cross (a b : E3) : E3 :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp a) (WithLp.ofLp b))

private theorem cross_smooth :
    ContDiff ℝ ∞ (fun p : E3 × E3 => cross p.1 p.2) := by
  apply (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp
  apply contDiff_pi.mpr
  intro i
  have h₁ (j : Fin 3) : ContDiff ℝ ∞ (fun p : E3 × E3 => p.1 j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_fst
  have h₂ (j : Fin 3) : ContDiff ℝ ∞ (fun p : E3 × E3 => p.2 j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_snd
  fin_cases i
  · exact ((h₁ 1).mul (h₂ 2)).sub ((h₁ 2).mul (h₂ 1))
  · exact ((h₁ 2).mul (h₂ 0)).sub ((h₁ 0).mul (h₂ 2))
  · exact ((h₁ 0).mul (h₂ 1)).sub ((h₁ 1).mul (h₂ 0))

private theorem cross_normal
    (A : E2 →L[ℝ] E3) (hA : Injective A) (n : E3) (hn : ‖n‖ = 1)
    (horth : ∀ v, inner ℝ n (A v) = 0) :
    ∃ k : ℝ, k ≠ 0 ∧ cross (A (EuclideanSpace.basisFun (Fin 2) ℝ 0))
      (A (EuclideanSpace.basisFun (Fin 2) ℝ 1)) = k • n := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let D := (EuclideanSpace.equiv (Fin 3) ℝ).toLinearMap.comp A.toLinearMap
  let c := cross (A (b 0)) (A (b 1))
  have hD : Injective D := (EuclideanSpace.equiv (Fin 3) ℝ).injective.comp hA
  have hind : LinearIndependent ℝ ![WithLp.ofLp (A (b 0)), WithLp.ofLp (A (b 1))] := by
    have hEq : ![WithLp.ofLp (A (b 0)), WithLp.ofLp (A (b 1))] = D ∘ b := by
      ext i j
      fin_cases i <;> rfl
    rw [hEq]
    exact b.linearIndependent.map' D (LinearMap.ker_eq_bot.mpr hD)
  have hc : c ≠ 0 := by
    intro hz
    exact (crossProduct_ne_zero_iff_linearIndependent.mpr hind)
      (by simpa only [c, cross, WithLp.ofLp_toLp, WithLp.ofLp_zero] using congrArg WithLp.ofLp hz)
  let V := A.toLinearMap.range
  have hV : Module.finrank ℝ V = 2 := by
    rw [LinearMap.finrank_range_of_inj hA, finrank_euclideanSpace_fin]
  have hd := V.finrank_add_finrank_orthogonal
  rw [hV, finrank_euclideanSpace_fin] at hd
  have hd' : Module.finrank ℝ Vᗮ = 1 := by omega
  have hnv : n ∈ Vᗮ := (V.mem_orthogonal' _).mpr (by
    rintro _ ⟨v, rfl⟩
    exact horth v)
  have hcb (i : Fin 2) : inner ℝ c (A (b i)) = 0 := by
    fin_cases i
    · simpa [c, cross, EuclideanSpace.inner_eq_star_dotProduct] using
        dot_self_cross (WithLp.ofLp (A (b 0))) (WithLp.ofLp (A (b 1)))
    · simpa [c, cross, EuclideanSpace.inner_eq_star_dotProduct] using
        dot_cross_self (WithLp.ofLp (A (b 0))) (WithLp.ofLp (A (b 1)))
  have hcv : c ∈ Vᗮ := (V.mem_orthogonal' _).mpr (by
    rintro _ ⟨v, rfl⟩
    change inner ℝ c (A v) = 0
    rw [← b.sum_repr v]
    simp only [map_sum, map_smul, inner_sum, inner_smul_right, hcb, mul_zero, Finset.sum_const_zero])
  have hn0 : (⟨n, hnv⟩ : Vᗮ) ≠ 0 := by
    intro h
    have hz : n = 0 := congrArg Subtype.val h
    simpa [hz] using hn
  obtain ⟨k, hk⟩ := (finrank_eq_one_iff_of_nonzero' (K := ℝ) ⟨n, hnv⟩ hn0).mp hd'
    ⟨c, hcv⟩
  have hk' : k • n = c := congrArg Subtype.val hk
  exact ⟨k, fun hz => hc (by simpa [hz] using hk'.symm), hk'.symm⟩

private theorem normal_smooth_at
    (ν : ℝ × S → E3) (p : ℝ × S) (K : Set (ℝ × S)) (hp : p ∈ K)
    (A : ℝ × S → E2 →L[ℝ] E3)
    (hA : ContMDiffWithinAt ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, E2))) (𝓘(ℝ, E2 →L[ℝ] E3)) ∞ A K p)
    (hν : ContinuousWithinAt ν K p) (hframe : ∀ᶠ q in 𝓝[K] p,
      Injective (A q) ∧ ‖ν q‖ = 1 ∧ ∀ v, inner ℝ (ν q) (A q v) = 0) :
    ContMDiffWithinAt ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, E2))) (𝓘(ℝ, E3)) ∞ ν K p := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let C := fun q => cross (A q (b 0)) (A q (b 1))
  have hv (v : E2) : ContMDiffWithinAt ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, E2))) (𝓘(ℝ, E3)) ∞
      (fun q => A q v) K p := hA.clm_apply contMDiffWithinAt_const
  have hc' := (contMDiffWithinAt_prod_module_iff
    (fun q => (A q (b 0), A q (b 1)))).mpr ⟨hv (b 0), hv (b 1)⟩
  have hc : ContMDiffWithinAt ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, E2))) (𝓘(ℝ, E3)) ∞ C K p :=
    cross_smooth.comp_contMDiffWithinAt hc'
  have hAt : ∀ q, Injective (A q) → ‖ν q‖ = 1 → (∀ v, inner ℝ (ν q) (A q v) = 0) →
      ∃ k : ℝ, k ≠ 0 ∧ C q = k • ν q ∧ inner ℝ (ν q) (C q) = k ∧ ‖C q‖ = |k| := by
    intro q ha hn ho
    obtain ⟨k, hk, hk'⟩ := cross_normal (A q) ha (ν q) hn ho
    change C q = k • ν q at hk'
    refine ⟨k, hk, hk', ?_, ?_⟩
    · rw [hk', real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
    · rw [hk', norm_smul, hn, mul_one, Real.norm_eq_abs]
  have hp' := hframe.self_of_nhdsWithin hp
  obtain ⟨k, hk, _, hinner, hnorm⟩ := hAt p hp'.1 hp'.2.1 hp'.2.2
  let σ : ℝ := if 0 < k then 1 else -1
  have hsigma : σ = 1 ∨ σ = -1 := by
    by_cases h : 0 < k <;> simp [σ, h]
  have hpos : 0 < σ * inner ℝ (ν p) (C p) := by
    rw [hinner]
    by_cases h : 0 < k
    · simpa [σ, h] using h
    · simpa [σ, h] using lt_of_le_of_ne (le_of_not_gt h) hk
  have hpos_ev : ∀ᶠ q in 𝓝[K] p, 0 < σ * inner ℝ (ν q) (C q) :=
    (continuousWithinAt_const.mul (hν.inner hc.continuousWithinAt)).tendsto.eventually
      (eventually_gt_nhds hpos)
  have hc0 : C p ≠ 0 := fun h => (abs_ne_zero.mpr hk) (by simpa [h] using hnorm.symm)
  have hn_smooth := (contDiffAt_norm ℝ hc0).comp_contMDiffWithinAt hc
  let N := fun q => (σ * ‖C q‖⁻¹) • C q
  have hN : ContMDiffWithinAt ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, E2))) (𝓘(ℝ, E3)) ∞ N K p :=
    (contMDiffWithinAt_const.mul (hn_smooth.inv₀ (norm_ne_zero_iff.mpr hc0))).smul hc
  apply hN.congr_of_eventuallyEq_of_mem _ hp
  filter_upwards [hframe, hpos_ev] with q hq hsign
  obtain ⟨l, hl, hC, hint, hnorm'⟩ := hAt q hq.1 hq.2.1 hq.2.2
  rw [hint] at hsign
  have heq : (σ * |l|⁻¹) * l = 1 := by
    rcases hsigma with hσ | hσ
    · rw [hσ, one_mul] at hsign
      rw [hσ, one_mul, abs_of_pos hsign, inv_mul_cancel₀ hl]
    · rw [hσ, neg_one_mul, neg_pos] at hsign
      rw [hσ, abs_of_neg hsign, inv_neg, neg_one_mul, neg_neg, inv_mul_cancel₀ hl]
  rw [show N q = (σ * ‖C q‖⁻¹) • C q from rfl, hnorm', hC, smul_smul, heq, one_smul]

end OMA.P_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro S _ _ ν p K hp A hA hν hframe
  exact OMA.P_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2.normal_smooth_at ν p K hp A hA hν hframe
