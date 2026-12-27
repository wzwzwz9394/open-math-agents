import OMAReductions.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open MatrixGroups MeasureTheory Set OMA.S_mo_496227 OMA.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

namespace OMA.P_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

private noncomputable def density {k : ℕ} (f : LevelOneCuspForm k) (t : ℝ) : ℝ :=
  t ^ ((k : ℝ) / 2 - 1) * (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re

private theorem density_inv {k : ℕ} (hk : 0 < (k : ℤ)) (hk4 : k % 4 = 0)
    (f : LevelOneCuspForm k) {t : ℝ} (ht : 0 < t) :
    density f t⁻¹ = t ^ 2 * density f t := by
  let P := ModularForm.weakFEPair (Γ := 𝒮ℒ) hk f
  have hS : (ModularGroup.S : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨ModularGroup.S, rfl⟩
  have hgf : P.g t = P.f t := by
    change SlashInvariantForm.translate f ModularGroup.S
      (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ))) = _
    rw [SlashInvariantForm.coe_translate, SlashInvariantForm.slash_action_eqn f _ hS]
    rfl
  have hε : P.ε = 1 := by
    change Complex.I ^ (k : ℤ) = _
    rw [zpow_natCast, Complex.I_pow_eq_pow_mod, hk4, pow_zero]
  have h := P.h_feq t ht
  rw [one_div, hε, hgf, one_mul] at h
  have hr := congrArg Complex.re h
  change (f (UpperHalfPlane.ofComplex (Complex.I * (↑t⁻¹ : ℂ)))).re =
      ((↑(t ^ (((k : ℤ) : ℝ))) : ℂ) *
        f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re at hr
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Int.cast_natCast] at hr
  unfold density
  rw [hr, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, ← mul_assoc, ← Real.rpow_add ht,
    ← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add ht]
  congr 2
  ring

theorem prove_fold : OMA.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k hk hk4 f K hK hi
  let G := fun t ↦ density f t * K t
  change IntegrableOn G (Ioi 0) at hi
  have image_inv : (fun t : ℝ ↦ t⁻¹) '' Ioi 1 = Ioo 0 1 := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      have h : 1 < t := ht
      exact ⟨by positivity, inv_lt_one_of_one_lt₀ h⟩
    · intro hx
      exact ⟨x⁻¹, (one_lt_inv₀ hx.1).2 hx.2, inv_inv x⟩
  have hjac (t : ℝ) (ht : t ∈ Ioi (1 : ℝ)) :
      HasDerivWithinAt (fun x : ℝ ↦ x⁻¹) (-(t ^ 2)⁻¹) (Ioi 1) t :=
    (hasDerivAt_inv (by linarith [mem_Ioi.mp ht] : t ≠ 0)).hasDerivWithinAt
  have hanti : AntitoneOn (fun x : ℝ ↦ x⁻¹) (Ioi 1) := by
    intro a ha b hb hab
    exact inv_anti₀ (by linarith [mem_Ioi.mp ha]) hab
  have hfold : ∫ t in Ioo (0 : ℝ) 1, G t = ∫ t in Ioi (1 : ℝ), G t := by
    rw [← image_inv, integral_image_eq_integral_deriv_smul_of_antitoneOn
      measurableSet_Ioi hjac hanti]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have hpos : 0 < t := by linarith [mem_Ioi.mp ht]
    simp only [G, neg_neg, smul_eq_mul, density_inv hk hk4 f hpos, hK t hpos]
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hpos.ne'), one_mul]
  have hunion : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
    ext x
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (h | h)
      · exact h.1
      · linarith
    · intro h
      exact (le_or_gt x 1).imp_left fun hx ↦ ⟨h, hx⟩
  have hd : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) := by
    exact disjoint_left.mpr fun _ ha hb ↦ (not_lt_of_ge (mem_Ioc.mp ha).2) (mem_Ioi.mp hb)
  change (∫ t in Ioi (0 : ℝ), G t) = 2 * ∫ t in Ioi (1 : ℝ), G t
  rw [← hunion, setIntegral_union hd measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi (by norm_num))),
    integral_Ioc_eq_integral_Ioo, hfold]
  ring

end OMA.P_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.P_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.prove_fold
