import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2

open OMA.S_mo_379489 OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1 Set Metric

private abbrev E := Space 3
private abbrev TubeParam := Direction 3 × E

private def tube (r : ℝ) (p : TubeParam) : Set E :=
  {x | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : E)) ≤ r}

private def prism (U : E ≃ₗᵢ[ℝ] E) (x₀ : E) (a b c : ℝ) : Set E :=
  (fun z => U z + x₀) '' {z | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c}

private theorem single_prism (p : TubeParam) (δ : ℝ) :
    ∃ (U : E ≃ₗᵢ[ℝ] E) (x₀ : E),
      tube δ p ⊆ prism U x₀ (1 + 2 * δ) (2 * δ) (2 * δ) := by
  have hv : ‖(p.1 : E)‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using p.1.2
  have horth : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict (fun _ => (p.1 : E))) := by
    refine ⟨fun _ => hv, ?_⟩
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hne
    exact (hne (Subtype.ext (hi.trans hj.symm))).elim
  have hdim : Module.finrank ℝ E = Fintype.card (Fin 3) := by simp [E, Space]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hdim
  have hb₀ : b 0 = (p.1 : E) := hb 0 (Set.mem_singleton 0)
  let U : E ≃ₗᵢ[ℝ] E := b.repr.symm
  let w : E := (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun _ => δ)
  let x₀ : E := p.2 - U w
  refine ⟨U, x₀, ?_⟩
  rintro x ⟨t, ht, hx⟩
  refine ⟨U.symm (x - x₀), ?_, by simp⟩
  let v := x - (p.2 + t • (p.1 : E))
  have hvδ : ‖v‖ ≤ δ := by simpa only [v, ← dist_eq_norm] using hx
  have hrepr : U.symm (x - x₀) = b.repr (v + t • b 0) + w := by
    have hsub : x - x₀ = (v + t • b 0) + U w := by
      dsimp [x₀, v]
      rw [hb₀]
      abel
    rw [hsub, map_add, LinearIsometryEquiv.symm_apply_apply]
    rfl
  have hcoord (i : Fin 3) :
      (U.symm (x - x₀)) i = inner ℝ (b i) v + t * inner ℝ (b i) (b 0) + δ := by
    rw [hrepr]
    change b.repr (v + t • b 0) i + δ = _
    rw [b.repr_apply_apply, inner_add_right, inner_smul_right]
  have hbound (i : Fin 3) : |inner ℝ (b i) v| ≤ δ := by
    calc
      _ ≤ ‖b i‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ = ‖v‖ := by rw [b.orthonormal.1 i, one_mul]
      _ ≤ δ := hvδ
  have ha : (U.symm (x - x₀)) 0 ∈ Icc 0 (1 + 2 * δ) := by
    rw [hcoord, real_inner_self_eq_norm_sq, b.orthonormal.1 0, one_pow, mul_one]
    obtain ⟨hl, hu⟩ := abs_le.mp (hbound 0)
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have htrans (i : Fin 3) (hi : i ≠ 0) : (U.symm (x - x₀)) i ∈ Icc 0 (2 * δ) := by
    rw [hcoord, b.orthonormal.2 hi, mul_zero, add_zero]
    obtain ⟨hl, hu⟩ := abs_le.mp (hbound i)
    exact ⟨by linarith, by linarith⟩
  exact ⟨ha, htrans 1 (by decide +kernel), htrans 2 (by decide +kernel)⟩

private theorem card_lower : H2 := by
  classical
  intro δ η hδ hhalf T V hnorm
  obtain ⟨p, hp⟩ := hnorm.2.1
  obtain ⟨U, x₀, hprism⟩ := single_prism p δ
  have htwo : 0 < 2 * δ := by positivity
  have hone : 0 < 1 + 2 * δ := by positivity
  have hw := hnorm.2.2.2.2.2.1 U x₀ (1 + 2 * δ) (2 * δ) (2 * δ)
    hone htwo htwo {p} (Finset.singleton_subset_iff.mpr hp)
    (fun q hq => (Finset.mem_singleton.mp hq).symm ▸ hprism)
  rw [Finset.card_singleton, Nat.cast_one] at hw
  have hmul := mul_le_mul_of_nonneg_left hw (Real.rpow_nonneg hδ.le η)
  rw [mul_one, ← mul_assoc (δ ^ η), ← mul_assoc (δ ^ η),
    ← Real.rpow_add hδ, add_neg_cancel, Real.rpow_zero, one_mul] at hmul
  refine hmul.trans ?_
  calc
    _ = (1 + 2 * δ) * (4 * δ ^ 2 * (T.card : ℝ)) := by ring
    _ ≤ 2 * (4 * δ ^ 2 * (T.card : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 8 * δ ^ 2 * (T.card : ℝ) := by ring

end OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 :=
  OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2.card_lower
