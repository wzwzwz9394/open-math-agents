import OMAStatements.S_mo_258189
import Mathlib

namespace PSL2RGeom

open OMA.S_mo_258189 UpperHalfPlane Matrix

noncomputable def toPSL : Matrix.SpecialLinearGroup (Fin 2) ℝ →* PSL2R :=
  (MulAction.toPermHom (Matrix.SpecialLinearGroup (Fin 2) ℝ) UpperHalfPlane).rangeRestrict

lemma toPSL_surjective : Function.Surjective toPSL :=
  MonoidHom.rangeRestrict_surjective _

lemma toPSL_apply (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (z : UpperHalfPlane) :
    (toPSL A).1 z = A • z := rfl

lemma mat2_ext {M N : Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) : M = N := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · exact h11

lemma sl2_ext {A B : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (h00 : A.1 0 0 = B.1 0 0) (h01 : A.1 0 1 = B.1 0 1)
    (h10 : A.1 1 0 = B.1 1 0) (h11 : A.1 1 1 = B.1 1 1) : A = B :=
  Subtype.ext (mat2_ext h00 h01 h10 h11)

def sl2_mk (a b c d : ℝ) (h : a * d - b * c = 1) :
    Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![a, b; c, d], by rw [Matrix.det_fin_two]; exact h⟩

lemma sl2_mk_00 (a b c d : ℝ) (h : a * d - b * c = 1) : (sl2_mk a b c d h).1 0 0 = a := rfl
lemma sl2_mk_01 (a b c d : ℝ) (h : a * d - b * c = 1) : (sl2_mk a b c d h).1 0 1 = b := rfl
lemma sl2_mk_10 (a b c d : ℝ) (h : a * d - b * c = 1) : (sl2_mk a b c d h).1 1 0 = c := rfl
lemma sl2_mk_11 (a b c d : ℝ) (h : a * d - b * c = 1) : (sl2_mk a b c d h).1 1 1 = d := rfl

lemma sl2_det (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
  have h := A.2; rw [Matrix.det_fin_two] at h; exact h

lemma sl2_mul_00 (A B : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    (A * B).1 0 0 = A.1 0 0 * B.1 0 0 + A.1 0 1 * B.1 1 0 := by
  change (A.1 * B.1) 0 0 = _; simp [Matrix.mul_apply, Fin.sum_univ_two]
lemma sl2_mul_01 (A B : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    (A * B).1 0 1 = A.1 0 0 * B.1 0 1 + A.1 0 1 * B.1 1 1 := by
  change (A.1 * B.1) 0 1 = _; simp [Matrix.mul_apply, Fin.sum_univ_two]
lemma sl2_mul_10 (A B : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    (A * B).1 1 0 = A.1 1 0 * B.1 0 0 + A.1 1 1 * B.1 1 0 := by
  change (A.1 * B.1) 1 0 = _; simp [Matrix.mul_apply, Fin.sum_univ_two]
lemma sl2_mul_11 (A B : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    (A * B).1 1 1 = A.1 1 0 * B.1 0 1 + A.1 1 1 * B.1 1 1 := by
  change (A.1 * B.1) 1 1 = _; simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma sl2_inv_00 (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) : (A⁻¹).1 0 0 = A.1 1 1 := by
  rw [Matrix.SpecialLinearGroup.coe_inv]; simp [Matrix.adjugate_fin_two]
lemma sl2_inv_01 (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) : (A⁻¹).1 0 1 = -A.1 0 1 := by
  rw [Matrix.SpecialLinearGroup.coe_inv]; simp [Matrix.adjugate_fin_two]
lemma sl2_inv_10 (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) : (A⁻¹).1 1 0 = -A.1 1 0 := by
  rw [Matrix.SpecialLinearGroup.coe_inv]; simp [Matrix.adjugate_fin_two]
lemma sl2_inv_11 (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) : (A⁻¹).1 1 1 = A.1 0 0 := by
  rw [Matrix.SpecialLinearGroup.coe_inv]; simp [Matrix.adjugate_fin_two]

lemma sl2_denom_ne_zero (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (z : UpperHalfPlane) :
    ((A.1 1 0 : ℝ) : ℂ) * (z : ℂ) + ((A.1 1 1 : ℝ) : ℂ) ≠ 0 := by
  intro h
  have him : (((A.1 1 0 : ℝ) : ℂ) * (z : ℂ) + ((A.1 1 1 : ℝ) : ℂ)).im = 0 := by rw [h]; simp
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero] at him
  have hc : A.1 1 0 = 0 := (mul_eq_zero.mp him).resolve_right (ne_of_gt z.im_pos)
  have hre : (((A.1 1 0 : ℝ) : ℂ) * (z : ℂ) + ((A.1 1 1 : ℝ) : ℂ)).re = 0 := by rw [h]; simp
  simp [hc] at hre
  have hd := sl2_det A; rw [hc, hre] at hd; norm_num at hd

lemma sl2_smul_coe (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (z : UpperHalfPlane) :
    ((A • z : UpperHalfPlane) : ℂ) =
      (((A.1 0 0 : ℝ) : ℂ) * (z : ℂ) + ((A.1 0 1 : ℝ) : ℂ)) /
      (((A.1 1 0 : ℝ) : ℂ) * (z : ℂ) + ((A.1 1 1 : ℝ) : ℂ)) := by
  rw [UpperHalfPlane.specialLinearGroup_apply]; simp

lemma sl2_smul_im (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (z : UpperHalfPlane) :
    (A • z : UpperHalfPlane).im =
      z.im / Complex.normSq (((A.1 1 0 : ℝ) : ℂ) * (z : ℂ) + ((A.1 1 1 : ℝ) : ℂ)) := by
  have hcoe := sl2_smul_coe A z
  change ((A • z : UpperHalfPlane) : ℂ).im = _
  rw [hcoe, Complex.div_im]
  have hdet := sl2_det A
  have hnum :
      ((((A.1 0 0 : ℝ) : ℂ) * (z : ℂ) + ((A.1 0 1 : ℝ) : ℂ)).im *
        (((A.1 1 0 : ℝ) : ℂ) * (z : ℂ) + ((A.1 1 1 : ℝ) : ℂ)).re -
       (((A.1 0 0 : ℝ) : ℂ) * (z : ℂ) + ((A.1 0 1 : ℝ) : ℂ)).re *
        (((A.1 1 0 : ℝ) : ℂ) * (z : ℂ) + ((A.1 1 1 : ℝ) : ℂ)).im) = (z : ℂ).im := by
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    linear_combination (z : ℂ).im * hdet
  rw [← sub_div, hnum]; rfl

lemma continuous_psl (g : PSL2R) : Continuous (g.1 : UpperHalfPlane → UpperHalfPlane) := by
  obtain ⟨A, rfl⟩ := toPSL_surjective g
  rw [continuous_induced_rng]
  have heq : (fun z : UpperHalfPlane => ((A • z : UpperHalfPlane) : ℂ)) =
      fun z : UpperHalfPlane =>
        (((A.1 0 0 : ℝ) : ℂ) * (z : ℂ) + ((A.1 0 1 : ℝ) : ℂ)) /
        (((A.1 1 0 : ℝ) : ℂ) * (z : ℂ) + ((A.1 1 1 : ℝ) : ℂ)) := by
    ext z; exact sl2_smul_coe A z
  change Continuous (fun z : UpperHalfPlane => ((A • z : UpperHalfPlane) : ℂ))
  rw [heq]
  exact ((continuous_const.mul continuous_induced_dom).add continuous_const).div
    ((continuous_const.mul continuous_induced_dom).add continuous_const)
    (fun z => sl2_denom_ne_zero A z)

noncomputable def homeoPSL (g : PSL2R) : UpperHalfPlane ≃ₜ UpperHalfPlane where
  toEquiv := g.1
  continuous_toFun := continuous_psl g
  continuous_invFun := continuous_psl g⁻¹

lemma toPSL_neg (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) : toPSL (-A) = toPSL A := by
  apply Subtype.ext; ext z
  change ((-A • z : UpperHalfPlane) : ℂ) = ((A • z : UpperHalfPlane) : ℂ)
  rw [sl2_smul_coe, sl2_smul_coe]
  simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Complex.ofReal_neg]
  have h1 : -((A.1 0 0 : ℝ) : ℂ) * (z : ℂ) + -((A.1 0 1 : ℝ) : ℂ) =
      -(((A.1 0 0 : ℝ) : ℂ) * (z : ℂ) + ((A.1 0 1 : ℝ) : ℂ)) := by ring
  have h2 : -((A.1 1 0 : ℝ) : ℂ) * (z : ℂ) + -((A.1 1 1 : ℝ) : ℂ) =
      -(((A.1 1 0 : ℝ) : ℂ) * (z : ℂ) + ((A.1 1 1 : ℝ) : ℂ)) := by ring
  rw [h1, h2, neg_div_neg_eq]

lemma toPSL_eq_one_iff (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    toPSL A = 1 ↔ A = 1 ∨ A = -1 := by
  constructor
  · intro h
    have hfix : ∀ z : UpperHalfPlane, ((A • z : UpperHalfPlane) : ℂ) = (z : ℂ) := by
      intro z; have hz : (toPSL A).1 z = z := by rw [h]; rfl
      exact congrArg (fun w : UpperHalfPlane => (w : ℂ)) hz
    have hquad : ∀ z : UpperHalfPlane,
        ((A.1 1 0 : ℝ) : ℂ) * (z : ℂ) ^ 2 + ((A.1 1 1 - A.1 0 0 : ℝ) : ℂ) * (z : ℂ) -
          ((A.1 0 1 : ℝ) : ℂ) = 0 := by
      intro z; have hz := hfix z
      rw [sl2_smul_coe, div_eq_iff (sl2_denom_ne_zero A z)] at hz
      push_cast; linear_combination -hz
    have hI := hquad ⟨Complex.I, by simp⟩
    have h2I := hquad ⟨2 * Complex.I, by simp⟩
    have hI_re : -A.1 1 0 - A.1 0 1 = 0 := by
      have := congrArg Complex.re hI; simp [sq] at this; linarith
    have hI_im : A.1 1 1 - A.1 0 0 = 0 := by
      have := congrArg Complex.im hI; simp [sq] at this; linarith
    have h2I_re : -4 * A.1 1 0 - A.1 0 1 = 0 := by
      have := congrArg Complex.re h2I; simp [sq] at this; linarith
    have hc : A.1 1 0 = 0 := by linarith
    have hb : A.1 0 1 = 0 := by linarith
    have had : A.1 0 0 = A.1 1 1 := by linarith
    have hdet := sl2_det A; rw [hc, hb, ← had] at hdet
    have ha_sq : A.1 0 0 ^ 2 = 1 := by nlinarith
    rcases sq_eq_one_iff.mp ha_sq with ha1 | ha1
    · left; exact sl2_ext (by simp [ha1]) (by simp [hb]) (by simp [hc]) (by simp [← had, ha1])
    · right; exact sl2_ext (by simp [ha1]) (by simp [hb]) (by simp [hc]) (by simp [← had, ha1])
  · rintro (rfl | rfl)
    · exact map_one toPSL
    · rw [toPSL_neg, map_one]

lemma elliptic_has_fixed_point (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (htr : |A.1 0 0 + A.1 1 1| < 2) : ∃ z : UpperHalfPlane, A • z = z := by
  set a := A.1 0 0; set b := A.1 0 1; set c := A.1 1 0; set d := A.1 1 1
  have hdet : a * d - b * c = 1 := sl2_det A
  have hsq : (a + d) ^ 2 < 4 := by nlinarith [(abs_lt.mp htr).1, (abs_lt.mp htr).2]
  have hdisc : 0 < 4 - (a + d) ^ 2 := by linarith
  have hc_ne : c ≠ 0 := by
    intro hc0
    have had : a * d = 1 := by rw [hc0, mul_zero, sub_zero] at hdet; exact hdet
    nlinarith [sq_nonneg (a - d), hsq, had]
  set y : ℝ := Real.sqrt (4 - (a + d) ^ 2) / (2 * |c|)
  have hy_pos : 0 < y := div_pos (Real.sqrt_pos.mpr hdisc) (mul_pos two_pos (abs_pos.mpr hc_ne))
  set x : ℝ := (a - d) / (2 * c)
  refine ⟨⟨(x : ℂ) + (y : ℂ) * Complex.I, by simpa using hy_pos⟩, ?_⟩
  apply UpperHalfPlane.ext
  rw [sl2_smul_coe, div_eq_iff (sl2_denom_ne_zero A _)]
  have hy_sq : y ^ 2 = (4 - (a + d) ^ 2) / (4 * c ^ 2) := by
    dsimp [y]; rw [div_pow, Real.sq_sqrt (le_of_lt hdisc), mul_pow, sq_abs]; ring
  change ((a : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) + (b : ℂ)) =
    ((x : ℂ) + (y : ℂ) * Complex.I) * ((c : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) + (d : ℂ))
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, zero_mul, add_zero, zero_add]
    have h1 : c * (x ^ 2 - y ^ 2) + (d - a) * x - b = 0 := by
      dsimp [x]; rw [hy_sq]; field_simp [hc_ne]; nlinarith [hdet]
    linarith
  · simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, zero_mul, add_zero, zero_add]
    have h1 : 2 * c * x * y + (d - a) * y = 0 := by
      dsimp [x]; field_simp [hc_ne]; ring
    linarith

lemma no_fixed_point_of_fuchsian {Γ : Subgroup PSL2R} (hΓ : IsFuchsianFree Γ)
    {γ : Γ} (hγ : γ ≠ 1) (z : UpperHalfPlane) : γ.1.1 z ≠ z := by
  obtain ⟨U, _, hzU, hdisj⟩ := hΓ.1 z
  intro hfix
  exact Set.disjoint_iff.mp (hdisj γ hγ) ⟨⟨z, hzU, hfix⟩, hzU⟩

lemma psl_sq_eq_one_has_fixed {g : PSL2R} (hg : g ≠ 1) (hsq : g ^ 2 = 1) :
    ∃ z : UpperHalfPlane, g.1 z = z := by
  obtain ⟨A, rfl⟩ := toPSL_surjective g
  have hA2 : toPSL (A ^ 2) = 1 := by rw [map_pow]; exact hsq
  rcases (toPSL_eq_one_iff (A ^ 2)).mp hA2 with h1 | hm1
  · exfalso
    have hA2_eq : A * A = 1 := by rwa [sq] at h1
    have h00 := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) ℝ => M.1 0 0) hA2_eq
    have h01 := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) ℝ => M.1 0 1) hA2_eq
    have h10 := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) ℝ => M.1 1 0) hA2_eq
    have h11 := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) ℝ => M.1 1 1) hA2_eq
    rw [sl2_mul_00] at h00; rw [sl2_mul_01] at h01; rw [sl2_mul_10] at h10; rw [sl2_mul_11] at h11
    change A.1 0 0 * A.1 0 0 + A.1 0 1 * A.1 1 0 = 1 at h00
    change A.1 0 0 * A.1 0 1 + A.1 0 1 * A.1 1 1 = 0 at h01
    change A.1 1 0 * A.1 0 0 + A.1 1 1 * A.1 1 0 = 0 at h10
    change A.1 1 0 * A.1 0 1 + A.1 1 1 * A.1 1 1 = 1 at h11
    have hdet := sl2_det A
    have htr_ne : A.1 0 0 + A.1 1 1 ≠ 0 := by
      intro htr0; nlinarith [h00, h11, hdet, htr0]
    have hb : A.1 0 1 = 0 :=
      (mul_eq_zero.mp (by linarith : (A.1 0 0 + A.1 1 1) * A.1 0 1 = 0)).resolve_left htr_ne
    have hc : A.1 1 0 = 0 :=
      (mul_eq_zero.mp (by linarith : (A.1 0 0 + A.1 1 1) * A.1 1 0 = 0)).resolve_left htr_ne
    have had : A.1 0 0 = A.1 1 1 := by
      have : (A.1 0 0 + A.1 1 1) * (A.1 0 0 - A.1 1 1) = 0 := by nlinarith [h00, h11, hb, hc]
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left htr_ne)
    rw [hb, hc, ← had] at hdet
    have ha2 : A.1 0 0 ^ 2 = 1 := by nlinarith
    apply hg; rw [toPSL_eq_one_iff]
    rcases sq_eq_one_iff.mp ha2 with ha | ha
    · left; exact sl2_ext (by simp [ha]) (by simp [hb]) (by simp [hc]) (by simp [← had, ha])
    · right; exact sl2_ext (by simp [ha]) (by simp [hb]) (by simp [hc]) (by simp [← had, ha])
  · have hA2_eq : A * A = -1 := by rwa [sq] at hm1
    have h00 := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) ℝ => M.1 0 0) hA2_eq
    have h11 := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) ℝ => M.1 1 1) hA2_eq
    rw [sl2_mul_00] at h00; rw [sl2_mul_11] at h11
    change A.1 0 0 * A.1 0 0 + A.1 0 1 * A.1 1 0 = -1 at h00
    change A.1 1 0 * A.1 0 1 + A.1 1 1 * A.1 1 1 = -1 at h11
    have hdet := sl2_det A
    have htr0 : A.1 0 0 + A.1 1 1 = 0 := by nlinarith [hdet, h00, h11]
    exact elliptic_has_fixed_point A (by rw [htr0]; norm_num)

noncomputable def transPSL : PSL2R := toPSL (sl2_mk 1 1 0 1 (by norm_num))

lemma transPSL_apply (z : UpperHalfPlane) :
    ((transPSL.1 z : UpperHalfPlane) : ℂ) = (z : ℂ) + 1 := by
  change ((sl2_mk 1 1 0 1 _ • z : UpperHalfPlane) : ℂ) = _
  rw [sl2_smul_coe, sl2_mk_00, sl2_mk_01, sl2_mk_10, sl2_mk_11]; simp

noncomputable def dilPSL (lam : ℝ) (hlam : lam ≠ 0) : PSL2R :=
  toPSL (sl2_mk lam 0 0 lam⁻¹ (by rw [mul_inv_cancel₀ hlam]; ring))

lemma dilPSL_apply (lam : ℝ) (hlam : lam ≠ 0) (z : UpperHalfPlane) :
    (((dilPSL lam hlam).1 z : UpperHalfPlane) : ℂ) = ((lam ^ 2 : ℝ) : ℂ) * (z : ℂ) := by
  change ((sl2_mk lam 0 0 lam⁻¹ _ • z : UpperHalfPlane) : ℂ) = _
  rw [sl2_smul_coe, sl2_mk_00, sl2_mk_01, sl2_mk_10, sl2_mk_11]
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  simp only [Complex.ofReal_zero, zero_mul, add_zero, zero_add, Complex.ofReal_inv]
  push_cast; field_simp [hlamC]

def L0 : Set UpperHalfPlane := {z | (z : ℂ).re = 0}
def H0Pos : Set UpperHalfPlane := {z | 0 < (z : ℂ).re}
def H0Neg : Set UpperHalfPlane := {z | (z : ℂ).re < 0}

lemma psl_preserves_L0_structure (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hL0 : ∀ z ∈ L0, (A • z : UpperHalfPlane) ∈ L0) :
    (A.1 0 1 = 0 ∧ A.1 1 0 = 0) ∨ (A.1 0 0 = 0 ∧ A.1 1 1 = 0) := by
  set a := A.1 0 0; set b := A.1 0 1; set c := A.1 1 0; set d := A.1 1 1
  have hdet : a * d - b * c = 1 := sl2_det A
  have hre : ∀ y : ℝ, 0 < y → a * c * y ^ 2 + b * d = 0 := by
    intro y hy
    let zy : UpperHalfPlane := ⟨(y : ℂ) * Complex.I, by simpa using hy⟩
    have hz : zy ∈ L0 := by show ((y : ℂ) * Complex.I).re = 0; simp
    have hmem : ((A • zy : UpperHalfPlane) : ℂ).re = 0 := hL0 zy hz
    rw [sl2_smul_coe, Complex.div_re] at hmem
    have hns : Complex.normSq (((c : ℂ) * (zy : ℂ) + (d : ℂ))) ≠ 0 :=
      ne_of_gt (Complex.normSq_pos.mpr (sl2_denom_ne_zero A zy))
    have hnum :
        (((a : ℂ) * (zy : ℂ) + (b : ℂ)).re * ((c : ℂ) * (zy : ℂ) + (d : ℂ)).re +
         ((a : ℂ) * (zy : ℂ) + (b : ℂ)).im * ((c : ℂ) * (zy : ℂ) + (d : ℂ)).im) = 0 := by
      have h' : (((a : ℂ) * (zy : ℂ) + (b : ℂ)).re * ((c : ℂ) * (zy : ℂ) + (d : ℂ)).re +
          ((a : ℂ) * (zy : ℂ) + (b : ℂ)).im * ((c : ℂ) * (zy : ℂ) + (d : ℂ)).im) /
          Complex.normSq ((c : ℂ) * (zy : ℂ) + (d : ℂ)) = 0 := by
        rw [add_div]; exact hmem
      exact (div_eq_zero_iff.mp h').resolve_right hns
    simp only [zy, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at hnum
    nlinarith
  have h1 := hre 1 one_pos
  have h2 := hre 2 two_pos
  have hac : a * c = 0 := by linarith
  have hbd : b * d = 0 := by linarith
  rcases mul_eq_zero.mp hac with ha | hc
  · right; refine ⟨ha, ?_⟩
    have hb : b ≠ 0 := by intro hb0; rw [ha, hb0] at hdet; norm_num at hdet
    exact (mul_eq_zero.mp hbd).resolve_left hb
  · left; refine ⟨?_, hc⟩
    have hd : d ≠ 0 := by intro hd0; rw [hc, hd0] at hdet; norm_num at hdet
    exact (mul_eq_zero.mp hbd).resolve_right hd

lemma psl_swap_sides_L0_has_fixed (g : PSL2R)
    (hL0 : g.1 '' L0 = L0) (hswap : ∃ z ∈ H0Pos, g.1 z ∈ H0Neg) :
    ∃ z : UpperHalfPlane, g.1 z = z := by
  obtain ⟨A, rfl⟩ := toPSL_surjective g
  have hpres : ∀ z ∈ L0, (A • z : UpperHalfPlane) ∈ L0 := by
    intro z hz; rw [← hL0]; exact ⟨z, hz, rfl⟩
  rcases psl_preserves_L0_structure A hpres with ⟨hb, hc⟩ | ⟨ha, hd⟩
  · exfalso
    obtain ⟨z, hzP, hzN⟩ := hswap
    have hdet := sl2_det A; rw [hb, hc] at hdet
    have had : A.1 0 0 * A.1 1 1 = 1 := by linarith
    have hd_ne : A.1 1 1 ≠ 0 := by intro h; rw [h] at had; norm_num at had
    have hre : ((A • z : UpperHalfPlane) : ℂ).re = A.1 0 0 * (z : ℂ).re / A.1 1 1 := by
      rw [sl2_smul_coe]; simp [hb, hc]
    have hpos : 0 < A.1 0 0 / A.1 1 1 := by
      have : A.1 0 0 / A.1 1 1 = A.1 0 0 ^ 2 := by
        rw [div_eq_iff hd_ne]; linear_combination -A.1 0 0 * had
      rw [this]
      exact sq_pos_of_ne_zero (by intro h; rw [h] at had; norm_num at had)
    have hre_pos : 0 < ((A • z : UpperHalfPlane) : ℂ).re := by
      rw [hre, mul_div_right_comm]; exact mul_pos hpos hzP
    linarith [show ((A • z : UpperHalfPlane) : ℂ).re < 0 from hzN]
  · exact elliptic_has_fixed_point A (by rw [ha, hd]; norm_num)

lemma psl_sq_preserves_L0_implies_preserves_L0 {g : PSL2R}
    (hfree : ∀ z : UpperHalfPlane, g.1 z ≠ z)
    (hfree2 : g ^ 2 ≠ 1 → ∀ z : UpperHalfPlane, (g ^ 2).1 z ≠ z)
    (hL0 : (g ^ 2).1 '' L0 = L0) :
    g.1 '' L0 = L0 := by
  by_cases hsq : g ^ 2 = 1
  · exfalso
    by_cases hg1 : g = 1
    · exact hfree ⟨Complex.I, by simp⟩ (by rw [hg1]; rfl)
    · obtain ⟨z, hz⟩ := psl_sq_eq_one_has_fixed hg1 hsq; exact hfree z hz
  · obtain ⟨A, rfl⟩ := toPSL_surjective g
    have hpres2 : ∀ z ∈ L0, (A ^ 2 • z : UpperHalfPlane) ∈ L0 := by
      intro z hz
      have hmem : (toPSL A ^ 2).1 z ∈ L0 := by rw [← hL0]; exact ⟨z, hz, rfl⟩
      simpa [← map_pow, toPSL_apply] using hmem
    rcases psl_preserves_L0_structure (A ^ 2) hpres2 with ⟨hb2, hc2⟩ | ⟨ha2, hd2⟩
    · have hA2_ne : (A ^ 2).1 0 0 ≠ (A ^ 2).1 1 1 := by
        intro heq
        have hdet2 := sl2_det (A ^ 2); rw [hb2, hc2, ← heq] at hdet2
        have hsq1 : (A ^ 2).1 0 0 ^ 2 = 1 := by nlinarith
        apply hsq; rw [← map_pow, toPSL_eq_one_iff]
        rcases sq_eq_one_iff.mp hsq1 with h1 | h1
        · left; exact sl2_ext (by simp [h1]) (by simp [hb2]) (by simp [hc2]) (by simp [← heq, h1])
        · right; exact sl2_ext (by simp [h1]) (by simp [hb2]) (by simp [hc2]) (by simp [← heq, h1])
      have hcomm : A * A ^ 2 = A ^ 2 * A := by group
      have h01 := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) ℝ => M.1 0 1) hcomm
      have h10 := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) ℝ => M.1 1 0) hcomm
      rw [sl2_mul_01, sl2_mul_01, hb2] at h01
      rw [sl2_mul_10, sl2_mul_10, hc2] at h10
      have hb : A.1 0 1 = 0 := by
        have : A.1 0 1 * ((A ^ 2).1 1 1 - (A ^ 2).1 0 0) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hA2_ne.symm)
      have hc : A.1 1 0 = 0 := by
        have : A.1 1 0 * ((A ^ 2).1 0 0 - (A ^ 2).1 1 1) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hA2_ne)
      ext z; constructor
      · rintro ⟨w, hw, rfl⟩
        show ((A • w : UpperHalfPlane) : ℂ).re = 0
        rw [sl2_smul_coe]; simp [hb, hc]; exact Or.inl (Or.inr hw)
      · intro hz
        refine ⟨(A⁻¹ • z : UpperHalfPlane), ?_, ?_⟩
        · show ((A⁻¹ • z : UpperHalfPlane) : ℂ).re = 0
          rw [sl2_smul_coe, sl2_inv_00, sl2_inv_01, sl2_inv_10, sl2_inv_11]
          simp [hb, hc]; exact Or.inl (Or.inr hz)
        · show A • (A⁻¹ • z) = z; simp
    · exfalso
      obtain ⟨z, hz⟩ := elliptic_has_fixed_point (A ^ 2) (by rw [ha2, hd2]; norm_num)
      exact hfree2 hsq z (by simpa [← map_pow, toPSL_apply] using hz)

lemma parabolic_conj_trans {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (htr : |A.1 0 0 + A.1 1 1| = 2) (hne : toPSL A ≠ 1) :
    ∃ h : PSL2R, h⁻¹ * toPSL A * h = transPSL ∨ h⁻¹ * (toPSL A)⁻¹ * h = transPSL := by
  suffices hpos : ∀ B : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      B.1 0 0 + B.1 1 1 = 2 → toPSL B ≠ 1 →
      ∃ h : PSL2R, h⁻¹ * toPSL B * h = transPSL ∨ h⁻¹ * (toPSL B)⁻¹ * h = transPSL by
    rcases eq_or_eq_neg_of_abs_eq htr with h2 | hm2
    · exact hpos A h2 hne
    · have h2 : (-A).1 0 0 + (-A).1 1 1 = 2 := by simp; linarith
      have hne' : toPSL (-A) ≠ 1 := by rwa [toPSL_neg]
      simpa [toPSL_neg] using hpos (-A) h2 hne'
  intro B htr2 hBne
  suffices htri : ∀ C : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      C.1 0 0 + C.1 1 1 = 2 → C.1 1 0 = 0 → toPSL C ≠ 1 →
      ∃ h : PSL2R, h⁻¹ * toPSL C * h = transPSL ∨ h⁻¹ * (toPSL C)⁻¹ * h = transPSL by
    by_cases hc : B.1 1 0 = 0
    · exact htri B htr2 hc hBne
    · set x0 := (B.1 0 0 - B.1 1 1) / (2 * B.1 1 0)
      let P := sl2_mk 0 (-1) 1 (-x0) (by ring)
      let C := P * B * P⁻¹
      have hCtr : C.1 0 0 + C.1 1 1 = 2 := by
        simp only [C, sl2_mul_00, sl2_mul_01, sl2_mul_10, sl2_mul_11,
          sl2_inv_00, sl2_inv_01, sl2_inv_10, sl2_inv_11,
          P, sl2_mk_00, sl2_mk_01, sl2_mk_10, sl2_mk_11]
        linarith
      have hC10 : C.1 1 0 = 0 := by
        simp only [C, sl2_mul_10, sl2_mul_11, sl2_inv_00, sl2_inv_10, P, sl2_mk_10, sl2_mk_11]
        have hdet := sl2_det B
        dsimp [x0]; field_simp [hc]; nlinarith [htr2, hdet]
      have hCne : toPSL C ≠ 1 := by
        intro h1; apply hBne
        have hCeq : toPSL P * toPSL B * (toPSL P)⁻¹ = 1 := by simpa [C, map_mul, map_inv] using h1
        have h2 : toPSL P * toPSL B = toPSL P := by
          calc toPSL P * toPSL B = (toPSL P * toPSL B * (toPSL P)⁻¹) * toPSL P := by group
            _ = 1 * toPSL P := by rw [hCeq]
            _ = toPSL P := one_mul _
        exact mul_left_cancel (h2.trans (mul_one _).symm)
      obtain ⟨h, hh⟩ := htri C hCtr hC10 hCne
      refine ⟨(toPSL P)⁻¹ * h, ?_⟩
      have hCeq : toPSL C = toPSL P * toPSL B * (toPSL P)⁻¹ := by simp [C, map_mul, map_inv]
      rcases hh with hL | hR
      · left; rw [hCeq] at hL; convert hL using 1; group
      · right; rw [hCeq] at hR; convert hR using 1; group
  intro C htr2 hc hCne
  have hdet := sl2_det C; rw [hc] at hdet
  have ha : C.1 0 0 = 1 := by nlinarith [sq_nonneg (C.1 0 0 - 1)]
  have hd : C.1 1 1 = 1 := by linarith
  have hb_ne : C.1 0 1 ≠ 0 := by
    intro hb0; apply hCne; rw [toPSL_eq_one_iff]; left; exact sl2_ext ha hb0 hc hd
  rcases lt_or_gt_of_ne hb_ne with hb_neg | hb_pos
  · set s := Real.sqrt (-C.1 0 1)
    have hs : 0 < s := Real.sqrt_pos.mpr (neg_pos.mpr hb_neg)
    have hs_ne : s ≠ 0 := ne_of_gt hs
    let Q := sl2_mk s 0 0 s⁻¹ (by rw [mul_inv_cancel₀ hs_ne]; ring)
    refine ⟨toPSL Q, Or.inr ?_⟩
    rw [← map_inv, ← map_inv, ← map_mul, ← map_mul]
    congr 1
    apply sl2_ext <;>
      simp only [sl2_mul_00, sl2_mul_01, sl2_mul_10, sl2_mul_11,
        sl2_inv_00, sl2_inv_01, sl2_inv_10, sl2_inv_11,
        Q, sl2_mk_00, sl2_mk_01, sl2_mk_10, sl2_mk_11, ha, hd, hc]
    · field_simp [hs_ne]; ring
    · have hs2 : s ^ 2 = -C.1 0 1 := Real.sq_sqrt (le_of_lt (neg_pos.mpr hb_neg))
      field_simp [hs_ne]; linarith
    · ring
    · field_simp [hs_ne]; ring
  · set s := Real.sqrt (C.1 0 1)
    have hs : 0 < s := Real.sqrt_pos.mpr hb_pos
    have hs_ne : s ≠ 0 := ne_of_gt hs
    let Q := sl2_mk s 0 0 s⁻¹ (by rw [mul_inv_cancel₀ hs_ne]; ring)
    refine ⟨toPSL Q, Or.inl ?_⟩
    rw [← map_inv, ← map_mul, ← map_mul]
    congr 1
    apply sl2_ext <;>
      simp only [sl2_mul_00, sl2_mul_01, sl2_mul_10, sl2_mul_11,
        sl2_inv_00, sl2_inv_01, sl2_inv_10, sl2_inv_11,
        Q, sl2_mk_00, sl2_mk_01, sl2_mk_10, sl2_mk_11, ha, hd, hc]
    · field_simp [hs_ne]; ring
    · have hs2 : s ^ 2 = C.1 0 1 := Real.sq_sqrt (le_of_lt hb_pos)
      field_simp [hs_ne]; linarith
    · ring
    · field_simp [hs_ne]; ring

lemma hyperbolic_conj_dil {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (htr : 2 < |A.1 0 0 + A.1 1 1|) :
    ∃ (h : PSL2R) (lam : ℝ) (hlam : 1 < lam),
      h⁻¹ * toPSL A * h = dilPSL lam (by linarith) := by
  suffices hpos : ∀ B : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      2 < B.1 0 0 + B.1 1 1 →
      ∃ (h : PSL2R) (lam : ℝ) (hlam : 1 < lam),
        h⁻¹ * toPSL B * h = dilPSL lam (by linarith) by
    rcases lt_or_gt_of_ne (show A.1 0 0 + A.1 1 1 ≠ 0 by
        intro h; rw [h] at htr; norm_num at htr) with hn | hp
    · have h2 : 2 < (-A).1 0 0 + (-A).1 1 1 := by
        rw [abs_of_neg hn] at htr; simp; linarith
      simpa [toPSL_neg] using hpos (-A) h2
    · rw [abs_of_pos hp] at htr; exact hpos A htr
  intro B htr2
  set a := B.1 0 0; set b := B.1 0 1; set c := B.1 1 0; set d := B.1 1 1
  have hdet : a * d - b * c = 1 := sl2_det B
  by_cases hc : c = 0
  · have had : a * d = 1 := by rw [hc, mul_zero, sub_zero] at hdet; exact hdet
    have ha_pos : 0 < a := by nlinarith
    have ha_ne : a ≠ 0 := ne_of_gt ha_pos
    have ha_ne1 : a ≠ 1 := by intro h; rw [h] at had; nlinarith
    have hda : d - a ≠ 0 := by intro h; nlinarith
    have hd_eq : d = a⁻¹ := eq_inv_of_mul_eq_one_right had
    let U := sl2_mk 1 (b / (d - a)) 0 1 (by ring)
    have hdiag : U⁻¹ * B * U = sl2_mk a 0 0 a⁻¹ (by rw [mul_inv_cancel₀ ha_ne]; ring) := by
      apply sl2_ext <;>
        simp only [sl2_mul_00, sl2_mul_01, sl2_mul_10, sl2_mul_11,
          sl2_inv_00, sl2_inv_01, sl2_inv_10, sl2_inv_11,
          U, sl2_mk_00, sl2_mk_01, sl2_mk_10, sl2_mk_11]
      · change (1 * a + -(b / (d - a)) * c) * 1 + (1 * b + -(b / (d - a)) * d) * 0 = a
        rw [hc]; ring
      · change (1 * a + -(b / (d - a)) * c) * (b / (d - a)) + (1 * b + -(b / (d - a)) * d) * 1 = 0
        rw [hc]; field_simp [hda]; ring
      · change (-0 * a + 1 * c) * 1 + (-0 * b + 1 * d) * 0 = 0
        rw [hc]; ring
      · change (-0 * a + 1 * c) * (b / (d - a)) + (-0 * b + 1 * d) * 1 = a⁻¹
        rw [hc, hd_eq]; ring
    rcases lt_or_gt_of_ne ha_ne1 with ha_lt | ha_gt
    · have hlam : 1 < a⁻¹ := one_lt_inv_iff₀.mpr ⟨ha_pos, ha_lt⟩
      let S := sl2_mk 0 (-1) 1 0 (by norm_num)
      refine ⟨toPSL (U * S), a⁻¹, hlam, ?_⟩
      rw [← map_inv, ← map_mul, ← map_mul]; congr 1
      have hgrp : (U * S)⁻¹ * B * (U * S) = S⁻¹ * (U⁻¹ * B * U) * S := by group
      rw [hgrp, hdiag]
      apply sl2_ext <;>
        simp only [sl2_mul_00, sl2_mul_01, sl2_mul_10, sl2_mul_11,
          sl2_inv_00, sl2_inv_01, sl2_inv_10, sl2_inv_11,
          S, sl2_mk_00, sl2_mk_01, sl2_mk_10, sl2_mk_11, inv_inv] <;> ring
    · refine ⟨toPSL U, a, ha_gt, ?_⟩
      rw [← map_inv, ← map_mul, ← map_mul, hdiag]; rfl
  · set disc := (a + d) ^ 2 - 4
    have hdisc : 0 < disc := by dsimp [disc]; nlinarith
    set s := Real.sqrt disc
    have hs : 0 < s := Real.sqrt_pos.mpr hdisc
    have hs2 : s ^ 2 = (a + d) ^ 2 - 4 := Real.sq_sqrt (le_of_lt hdisc)
    set lam := (a + d + s) / 2
    have hlam : 1 < lam := by dsimp [lam]; linarith
    have hlam_ne : lam ≠ 0 := by linarith
    have hlam_inv : lam⁻¹ = (a + d - s) / 2 :=
      (eq_inv_of_mul_eq_one_right (by dsimp [lam]; nlinarith [hs2])).symm
    have hlam_quad : lam ^ 2 - (a + d) * lam + 1 = 0 := by dsimp [lam]; nlinarith [hs2]
    have hlam_inv_quad : lam⁻¹ ^ 2 - (a + d) * lam⁻¹ + 1 = 0 := by
      dsimp [lam]; rw [hlam_inv]; nlinarith [hs2]
    have hcs_pos : 0 < |c| * s := mul_pos (abs_pos.mpr hc) hs
    set r := Real.sqrt (|c| * s)
    have hr : 0 < r := Real.sqrt_pos.mpr hcs_pos
    have hr_ne : r ≠ 0 := ne_of_gt hr
    have hr2 : r ^ 2 = |c| * s := Real.sq_sqrt (le_of_lt hcs_pos)
    set sgn : ℝ := if 0 < c then 1 else -1
    have hsgn_mul : sgn * c = |c| := by
      dsimp [sgn]; split_ifs with hcp
      · rw [one_mul, abs_of_pos hcp]
      · push Not at hcp; rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne hcp hc)]
    let P := sl2_mk ((lam - d) / r) (sgn * (lam⁻¹ - d) / r) (c / r) (sgn * c / r) (by
      have h1 : (lam - d) * (sgn * c) - (sgn * (lam⁻¹ - d)) * c = sgn * c * (lam - lam⁻¹) := by ring
      rw [div_mul_div_comm, div_mul_div_comm, ← sub_div, h1, hsgn_mul]
      have hlsub : lam - lam⁻¹ = s := by dsimp [lam]; rw [hlam_inv]; ring
      rw [hlsub, ← sq, hr2, div_self (ne_of_gt hcs_pos)])
    refine ⟨toPSL P, lam, hlam, ?_⟩
    rw [← map_inv, ← map_mul, ← map_mul]; congr 1
    suffices hBP : B * P = P * sl2_mk lam 0 0 lam⁻¹ (by rw [mul_inv_cancel₀ hlam_ne]; ring) by
      calc P⁻¹ * B * P = P⁻¹ * (B * P) := by group
        _ = P⁻¹ * (P * sl2_mk lam 0 0 lam⁻¹ _) := by rw [hBP]
        _ = sl2_mk lam 0 0 lam⁻¹ _ := by group
    apply sl2_ext <;>
      simp only [sl2_mul_00, sl2_mul_01, sl2_mul_10, sl2_mul_11,
        P, sl2_mk_00, sl2_mk_01, sl2_mk_10, sl2_mk_11]
    · change a * ((lam - d) / r) + b * (c / r) = (lam - d) / r * lam + sgn * (lam⁻¹ - d) / r * 0
      field_simp [hr_ne]; nlinarith [hdet, hlam_quad]
    · change a * (sgn * (lam⁻¹ - d) / r) + b * (sgn * c / r) =
        (lam - d) / r * 0 + sgn * (lam⁻¹ - d) / r * lam⁻¹
      have h0 : a * (lam⁻¹ - d) + b * c = (lam⁻¹ - d) * lam⁻¹ := by nlinarith [hdet, hlam_inv_quad]
      linear_combination (sgn / r) * h0
    · change c * ((lam - d) / r) + d * (c / r) = c / r * lam + sgn * c / r * 0
      field_simp [hr_ne]; ring
    · change c * (sgn * (lam⁻¹ - d) / r) + d * (sgn * c / r) =
        c / r * 0 + sgn * c / r * lam⁻¹
      field_simp [hr_ne]; ring

private def transMat (m : ℤ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  sl2_mk 1 (m : ℝ) 0 1 (by ring)

private lemma toPSL_transMat (m : ℤ) : toPSL (transMat m) = transPSL ^ m := by
  have hhom : ∀ k : ℤ, transMat k = (sl2_mk 1 1 0 1 (by norm_num)) ^ k := by
    have hadd : ∀ p q : ℤ, transMat (p + q) = transMat p * transMat q := by
      intro p q; apply sl2_ext <;>
        simp only [sl2_mul_00, sl2_mul_01, sl2_mul_10, sl2_mul_11,
          transMat, sl2_mk_00, sl2_mk_01, sl2_mk_10, sl2_mk_11] <;>
        (push_cast; ring)
    have h1 : transMat 1 = sl2_mk 1 1 0 1 (by norm_num) := by
      apply sl2_ext <;> simp [transMat, sl2_mk_00, sl2_mk_01, sl2_mk_10, sl2_mk_11]
    have h0 : transMat 0 = 1 := by
      apply sl2_ext <;> simp [transMat, sl2_mk_00, sl2_mk_01, sl2_mk_10, sl2_mk_11]
    intro k
    induction k using Int.induction_on with
    | zero => rw [zpow_zero, h0]
    | succ n ih => rw [hadd, ih, h1, _root_.zpow_add_one]
    | pred n ih =>
      have hneg : transMat (-1) = (sl2_mk 1 1 0 1 (by norm_num))⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [← h1, ← hadd, neg_add_cancel, h0]
      rw [show -(n : ℤ) - 1 = -(n : ℤ) + (-1) from by ring, hadd, ih, hneg, ← _root_.zpow_sub_one]
      ring_nf
  rw [hhom m, map_zpow]; rfl

lemma shimizu_im_le {Γ : Subgroup PSL2R} (hΓ : IsFuchsianFree Γ) (hT : transPSL ∈ Γ)
    (γ : Γ) (z : UpperHalfPlane) :
    (γ.1.1 z).im ≤ max z.im (1 / z.im) := by
  obtain ⟨A, hA⟩ := toPSL_surjective γ.1
  have hA_mem : toPSL A ∈ Γ := hA ▸ γ.2
  have hval : (γ.1.1 z).im = (A • z : UpperHalfPlane).im := by rw [← hA]; rfl
  rw [hval]
  let zI : UpperHalfPlane := ⟨Complex.I, by simp⟩
  obtain ⟨U, hUopen, hzIU, hUdisj⟩ := hΓ.1 zI
  rw [isOpen_induced_iff] at hUopen
  obtain ⟨V, hVopen, rfl⟩ := hUopen
  rw [Metric.isOpen_iff] at hVopen
  obtain ⟨ε, hε_pos, hε⟩ := hVopen Complex.I hzIU
  have hfar : ∀ B : Matrix.SpecialLinearGroup (Fin 2) ℝ, toPSL B ∈ Γ → toPSL B ≠ 1 →
      ε ≤ ‖((B • zI : UpperHalfPlane) : ℂ) - Complex.I‖ := by
    intro B hBmem hBne
    by_contra hlt; push Not at hlt
    have hmem : (B • zI : UpperHalfPlane) ∈ (fun w : UpperHalfPlane => (w : ℂ)) ⁻¹' V := by
      apply hε; rw [Metric.mem_ball, dist_eq_norm]; exact hlt
    have hdisj := hUdisj ⟨toPSL B, hBmem⟩ (by intro h; apply hBne; exact congrArg Subtype.val h)
    exact Set.disjoint_iff.mp hdisj ⟨⟨zI, hzIU, rfl⟩, hmem⟩
  by_cases hc : A.1 1 0 = 0
  · have hdet := sl2_det A; rw [hc, mul_zero, sub_zero] at hdet
    have ha_abs : |A.1 0 0| = 1 := by
      by_contra hne1
      obtain ⟨M, hMmem, hMc, hMa_lt⟩ : ∃ M : Matrix.SpecialLinearGroup (Fin 2) ℝ,
          toPSL M ∈ Γ ∧ M.1 1 0 = 0 ∧ |M.1 0 0| < 1 := by
        rcases lt_or_gt_of_ne hne1 with hlt | hgt
        · exact ⟨A, hA_mem, hc, hlt⟩
        · refine ⟨A⁻¹, by rw [map_inv]; exact Γ.inv_mem hA_mem,
            by rw [sl2_inv_10, hc, neg_zero], ?_⟩
          rw [sl2_inv_00, eq_inv_of_mul_eq_one_right hdet, abs_inv]
          exact inv_lt_one_of_one_lt₀ hgt
      have hMdet := sl2_det M; rw [hMc, mul_zero, sub_zero] at hMdet
      have hMa_ne : M.1 0 0 ≠ 0 := by intro h; rw [h, zero_mul] at hMdet; norm_num at hMdet
      have hpow : ∀ n : ℕ, (M ^ n).1 0 0 = (M.1 0 0) ^ n ∧ (M ^ n).1 1 0 = 0 := by
        intro n; induction n with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, sl2_mul_00, sl2_mul_10, ih.1, ih.2, hMc]
          exact ⟨by ring, by ring⟩
      have ha2_lt : M.1 0 0 ^ 2 < 1 := by nlinarith [sq_abs (M.1 0 0), hMa_lt, abs_nonneg (M.1 0 0)]
      have ha2_pos : 0 < M.1 0 0 ^ 2 := sq_pos_of_ne_zero hMa_ne
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε_pos ha2_lt
      let B := (M ^ n) * sl2_mk 1 1 0 1 (by norm_num) * (M ^ n)⁻¹
      have hBmem : toPSL B ∈ Γ := by
        simp only [B, map_mul, map_inv, map_pow]
        exact Γ.mul_mem (Γ.mul_mem (Γ.pow_mem hMmem n) hT) (Γ.inv_mem (Γ.pow_mem hMmem n))
      have hMn_det := sl2_det (M ^ n); rw [(hpow n).2, mul_zero, sub_zero] at hMn_det
      have hB00 : B.1 0 0 = 1 := by
        simp only [B, sl2_mul_00, sl2_mul_01, sl2_inv_00, sl2_inv_10, (hpow n).2,
          sl2_mk_00, sl2_mk_01, sl2_mk_10, sl2_mk_11]
        linarith [hMn_det]
      have hB01 : B.1 0 1 = (M.1 0 0 ^ 2) ^ n := by
        simp only [B, sl2_mul_00, sl2_mul_01, sl2_inv_01, sl2_inv_11, (hpow n).1,
          sl2_mk_00, sl2_mk_01, sl2_mk_10, sl2_mk_11]
        ring
      have hB10 : B.1 1 0 = 0 := by
        simp only [B, sl2_mul_10, sl2_mul_11, sl2_inv_00, sl2_inv_10, (hpow n).2,
          sl2_mk_00, sl2_mk_01, sl2_mk_10, sl2_mk_11]
        ring
      have hB11 : B.1 1 1 = 1 := by
        simp only [B, sl2_mul_10, sl2_mul_11, sl2_inv_01, sl2_inv_11, (hpow n).2,
          sl2_mk_00, sl2_mk_01, sl2_mk_10, sl2_mk_11]
        linarith [hMn_det]
      have hBne : toPSL B ≠ 1 := by
        intro h1
        rcases (toPSL_eq_one_iff B).mp h1 with h | h
        · have h01 : B.1 0 1 = 0 := by rw [h]; simp
          rw [hB01] at h01; exact ne_of_gt (pow_pos ha2_pos n) h01
        · have h01 : B.1 0 1 = 0 := by rw [h]; simp
          rw [hB01] at h01; exact ne_of_gt (pow_pos ha2_pos n) h01
      have hdist : ‖((B • zI : UpperHalfPlane) : ℂ) - Complex.I‖ < ε := by
        rw [sl2_smul_coe, hB00, hB01, hB10, hB11]
        simp only [zI, Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, zero_add,
          div_one, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (pow_pos ha2_pos n)]
        exact hn
      linarith [hfar B hBmem hBne]
    rw [sl2_smul_im, hc]
    have hd2 : A.1 1 1 ^ 2 = 1 := by
      have ha2 : A.1 0 0 ^ 2 = 1 := by rw [← sq_abs, ha_abs]; norm_num
      nlinarith [hdet, ha2]
    have hns : Complex.normSq (((0 : ℝ) : ℂ) * (z : ℂ) + ((A.1 1 1 : ℝ) : ℂ)) = 1 := by
      simp [Complex.normSq_ofReal, ← sq, hd2]
    rw [hns, div_one]; exact le_max_left _ _
  · have hc_ge : 1 ≤ |A.1 1 0| := by
      by_contra hlt; push Not at hlt
      let step : Matrix.SpecialLinearGroup (Fin 2) ℝ → Matrix.SpecialLinearGroup (Fin 2) ℝ :=
        fun M =>
          let m : ℤ := -⌊M.1 0 0 / M.1 1 0⌋
          let M' := transMat m * M
          M' * sl2_mk 1 1 0 1 (by norm_num) * M'⁻¹
      let seq : ℕ → Matrix.SpecialLinearGroup (Fin 2) ℝ := fun k => Nat.rec A (fun _ M => step M) k
      have hseq_prop : ∀ k : ℕ,
          toPSL (seq k) ∈ Γ ∧ (seq k).1 1 0 ≠ 0 ∧ |(seq k).1 1 0| ≤ |A.1 1 0| ^ (k + 1) ∧
          (k ≥ 1 → |(seq k).1 0 0 - 1| ≤ |A.1 1 0| ^ k ∧
            |(seq k).1 0 1| ≤ |A.1 1 0| ^ k ∧ |(seq k).1 1 1 - 1| ≤ |A.1 1 0| ^ k) := by
        intro k; induction k with
        | zero => refine ⟨hA_mem, hc, by show |A.1 1 0| ≤ |A.1 1 0| ^ 1; simp, by omega⟩
        | succ n ih =>
          obtain ⟨hmem, hcn, hcle, _⟩ := ih
          set M := seq n
          set m : ℤ := -⌊M.1 0 0 / M.1 1 0⌋
          set M' := transMat m * M
          have hM'_mem : toPSL M' ∈ Γ := by
            rw [map_mul, toPSL_transMat]; exact Γ.mul_mem (Γ.zpow_mem hT m) hmem
          have hM'10 : M'.1 1 0 = M.1 1 0 := by
            simp [M', sl2_mul_10, transMat, sl2_mk_10, sl2_mk_11]
          have hM'00 : M'.1 0 0 = M.1 0 0 + (m : ℝ) * M.1 1 0 := by
            simp [M', sl2_mul_00, transMat, sl2_mk_00, sl2_mk_01]
          have hM'00_bound : |M'.1 0 0| ≤ |M.1 1 0| := by
            have hfrac : M'.1 0 0 = M.1 1 0 * Int.fract (M.1 0 0 / M.1 1 0) := by
              rw [hM'00]; dsimp [m]; push_cast
              have h1 : M.1 1 0 * (M.1 0 0 / M.1 1 0) = M.1 0 0 := mul_div_cancel₀ _ hcn
              have h2 : Int.fract (M.1 0 0 / M.1 1 0) =
                  M.1 0 0 / M.1 1 0 - (⌊M.1 0 0 / M.1 1 0⌋ : ℝ) := rfl
              rw [h2]; linarith
            rw [hfrac, abs_mul, abs_of_nonneg (Int.fract_nonneg (M.1 0 0 / M.1 1 0))]
            exact mul_le_of_le_one_right (abs_nonneg _) (le_of_lt (Int.fract_lt_one _))
          have hM'det := sl2_det M'
          have hN00 : (seq (n + 1)).1 0 0 = 1 - M'.1 0 0 * M'.1 1 0 := by
            change (M' * sl2_mk 1 1 0 1 _ * M'⁻¹).1 0 0 = _
            simp only [sl2_mul_00, sl2_mul_01, sl2_inv_00, sl2_inv_10,
              sl2_mk_00, sl2_mk_01, sl2_mk_10, sl2_mk_11]
            linarith [hM'det]
          have hN01 : (seq (n + 1)).1 0 1 = M'.1 0 0 ^ 2 := by
            change (M' * sl2_mk 1 1 0 1 _ * M'⁻¹).1 0 1 = _
            simp only [sl2_mul_00, sl2_mul_01, sl2_inv_01, sl2_inv_11,
              sl2_mk_00, sl2_mk_01, sl2_mk_10, sl2_mk_11]; ring
          have hN10 : (seq (n + 1)).1 1 0 = -(M'.1 1 0 ^ 2) := by
            change (M' * sl2_mk 1 1 0 1 _ * M'⁻¹).1 1 0 = _
            simp only [sl2_mul_10, sl2_mul_11, sl2_inv_00, sl2_inv_10,
              sl2_mk_00, sl2_mk_01, sl2_mk_10, sl2_mk_11]; ring
          have hN11 : (seq (n + 1)).1 1 1 = 1 + M'.1 0 0 * M'.1 1 0 := by
            change (M' * sl2_mk 1 1 0 1 _ * M'⁻¹).1 1 1 = _
            simp only [sl2_mul_10, sl2_mul_11, sl2_inv_01, sl2_inv_11,
              sl2_mk_00, sl2_mk_01, sl2_mk_10, sl2_mk_11]
            linarith [hM'det]
          have hc_abs_nn : 0 ≤ |A.1 1 0| := abs_nonneg _
          have hsq_le : |M.1 1 0| ^ 2 ≤ |A.1 1 0| ^ (n + 2) := by
            have h1 : |M.1 1 0| ^ 2 ≤ (|A.1 1 0| ^ (n + 1)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hcle 2
            have h2 : (|A.1 1 0| ^ (n + 1)) ^ 2 ≤ |A.1 1 0| ^ (n + 2) := by
              rw [← pow_mul]; exact pow_le_pow_of_le_one hc_abs_nn (le_of_lt hlt) (by omega)
            exact le_trans h1 h2
          have hsq_le' : |M.1 1 0| ^ 2 ≤ |A.1 1 0| ^ (n + 1) :=
            le_trans hsq_le (pow_le_pow_of_le_one hc_abs_nn (le_of_lt hlt) (by omega))
          refine ⟨?_, ?_, ?_, ?_⟩
          · change toPSL (M' * sl2_mk 1 1 0 1 _ * M'⁻¹) ∈ Γ
            simp only [map_mul, map_inv]
            exact Γ.mul_mem (Γ.mul_mem hM'_mem hT) (Γ.inv_mem hM'_mem)
          · rw [hN10, hM'10]; exact neg_ne_zero.mpr (pow_ne_zero 2 hcn)
          · rw [hN10, hM'10, abs_neg, abs_pow]; exact hsq_le
          · intro _
            rw [hN00, hN01, hN11, hM'10]
            have hmul : |M'.1 0 0| * |M.1 1 0| ≤ |M.1 1 0| ^ 2 := by
              rw [sq]; exact mul_le_mul_of_nonneg_right hM'00_bound (abs_nonneg _)
            have ha2 : |M'.1 0 0| ^ 2 ≤ |M.1 1 0| ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hM'00_bound 2
            refine ⟨?_, ?_, ?_⟩
            · rw [show 1 - M'.1 0 0 * M.1 1 0 - 1 = -(M'.1 0 0 * M.1 1 0) from by ring,
                abs_neg, abs_mul]
              exact le_trans hmul hsq_le'
            · rw [abs_pow]; exact le_trans ha2 hsq_le'
            · rw [show 1 + M'.1 0 0 * M.1 1 0 - 1 = M'.1 0 0 * M.1 1 0 from by ring, abs_mul]
              exact le_trans hmul hsq_le'
      set η := min (1 / 4 : ℝ) (ε / 10)
      have hη_pos : 0 < η := lt_min (by norm_num) (by linarith)
      obtain ⟨k0, hk0⟩ := exists_pow_lt_of_lt_one hη_pos hlt
      set k := k0 + 1
      have hk_pow : |A.1 1 0| ^ k < η :=
        lt_of_le_of_lt (pow_le_pow_of_le_one (abs_nonneg _) (le_of_lt hlt) (by omega)) hk0
      obtain ⟨hmem, hck_ne, hck_le, hrest⟩ := hseq_prop k
      obtain ⟨ha_b, hb_b, hd_b⟩ := hrest (by omega)
      have hc_b : |(seq k).1 1 0| < η :=
        lt_of_le_of_lt (le_trans hck_le
          (pow_le_pow_of_le_one (abs_nonneg _) (le_of_lt hlt) (by omega))) hk_pow
      have hBk_ne : toPSL (seq k) ≠ 1 := by
        intro h1
        rcases (toPSL_eq_one_iff (seq k)).mp h1 with h | h
        · exact hck_ne (by rw [h]; simp)
        · exact hck_ne (by rw [h]; simp)
      set a := (seq k).1 0 0; set b := (seq k).1 0 1
      set c := (seq k).1 1 0; set d := (seq k).1 1 1
      have hnum_lt : ‖((a - d : ℝ) : ℂ) * Complex.I + ((b + c : ℝ) : ℂ)‖ < 4 * η := by
        have h1 : ‖((a - d : ℝ) : ℂ) * Complex.I‖ = |a - d| := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        have h2 : ‖((b + c : ℝ) : ℂ)‖ = |b + c| := by
          rw [Complex.norm_real, Real.norm_eq_abs]
        have h3 : |a - d| ≤ |a - 1| + |d - 1| := by
          have : a - d = (a - 1) - (d - 1) := by ring
          rw [this]; exact abs_sub _ _
        have h4 : |b + c| ≤ |b| + |c| := abs_add_le b c
        have htri := norm_add_le (((a - d : ℝ) : ℂ) * Complex.I) ((b + c : ℝ) : ℂ)
        linarith [ha_b, hb_b, hd_b, hk_pow, hc_b]
      have hden_ge : (1 / 2 : ℝ) ≤ ‖((c : ℝ) : ℂ) * Complex.I + ((d : ℝ) : ℂ)‖ := by
        have hre : (((c : ℝ) : ℂ) * Complex.I + ((d : ℝ) : ℂ)).re = d := by simp
        have hle := Complex.abs_re_le_norm (((c : ℝ) : ℂ) * Complex.I + ((d : ℝ) : ℂ))
        rw [hre] at hle
        have hd_lo : 1 - η ≤ d := by linarith [(abs_le.mp hd_b).1, hk_pow]
        have hd_ge : (1 / 2 : ℝ) ≤ d := by linarith [min_le_left (1 / 4 : ℝ) (ε / 10)]
        exact le_trans hd_ge (le_trans (le_abs_self d) hle)
      have hdiff_eq : ((seq k • zI : UpperHalfPlane) : ℂ) - Complex.I =
          (((a - d : ℝ) : ℂ) * Complex.I + ((b + c : ℝ) : ℂ)) /
          (((c : ℝ) : ℂ) * Complex.I + ((d : ℝ) : ℂ)) := by
        rw [sl2_smul_coe]
        have hden : (c : ℂ) * Complex.I + (d : ℂ) ≠ 0 := sl2_denom_ne_zero (seq k) zI
        change (((a : ℂ) * Complex.I + (b : ℂ)) / ((c : ℂ) * Complex.I + (d : ℂ))) - Complex.I = _
        rw [div_sub' hden]; congr 1; apply Complex.ext <;> simp
      have hnorm_lt : ‖((seq k • zI : UpperHalfPlane) : ℂ) - Complex.I‖ < ε := by
        rw [hdiff_eq, norm_div]
        have hdiv : ‖((a - d : ℝ) : ℂ) * Complex.I + ((b + c : ℝ) : ℂ)‖ /
            ‖((c : ℝ) : ℂ) * Complex.I + ((d : ℝ) : ℂ)‖ < (4 * η) / (1 / 2) :=
          div_lt_div₀ hnum_lt hden_ge (by positivity) (by norm_num)
        linarith [min_le_right (1 / 4 : ℝ) (ε / 10)]
      linarith [hfar (seq k) hmem hBk_ne]
    rw [sl2_smul_im]
    have hns_ge : z.im ^ 2 ≤
        Complex.normSq (((A.1 1 0 : ℝ) : ℂ) * (z : ℂ) + ((A.1 1 1 : ℝ) : ℂ)) := by
      rw [Complex.normSq_apply]
      have him : (((A.1 1 0 : ℝ) : ℂ) * (z : ℂ) + ((A.1 1 1 : ℝ) : ℂ)).im =
          A.1 1 0 * (z : ℂ).im := by
        simp
      rw [him]
      have hc2 : 1 ≤ A.1 1 0 ^ 2 := by nlinarith [sq_abs (A.1 1 0), hc_ge]
      change (z : ℂ).im ^ 2 ≤ _
      nlinarith [sq_nonneg (((A.1 1 0 : ℝ) : ℂ) * (z : ℂ) + ((A.1 1 1 : ℝ) : ℂ)).re,
        sq_nonneg (z : ℂ).im]
    have him_le : z.im / Complex.normSq (((A.1 1 0 : ℝ) : ℂ) * (z : ℂ) + ((A.1 1 1 : ℝ) : ℂ)) ≤
        1 / z.im := by
      have hzpos : 0 < z.im := z.im_pos
      have h1 : z.im / Complex.normSq (((A.1 1 0 : ℝ) : ℂ) * (z : ℂ) + ((A.1 1 1 : ℝ) : ℂ)) ≤
          z.im / (z.im ^ 2) :=
        div_le_div_of_nonneg_left (le_of_lt hzpos) (sq_pos_of_pos hzpos) hns_ge
      have h2 : z.im / (z.im ^ 2) = 1 / z.im := by field_simp [ne_of_gt hzpos]
      linarith
    exact le_trans him_le (le_max_right _ _)

end PSL2RGeom


namespace DiskCrossing

private noncomputable def darg (z w : ℂ) : ℝ := Complex.arg (w / z)

private lemma re_div_pos_of_norm_sub_lt {z w : ℂ} (hz : z ≠ 0) (h : ‖w - z‖ < ‖z‖) :
    0 < (w / z).re := by
  have h1 : ‖w / z - 1‖ < 1 := by
    have hsub : w / z - 1 = (w - z) / z := by field_simp [hz]
    rw [hsub, norm_div, div_lt_one (norm_pos_iff.mpr hz)]
    exact h
  have hre : |(w / z - 1).re| ≤ ‖w / z - 1‖ := Complex.abs_re_le_norm _
  have hre' : |(w / z).re - 1| < 1 := by simpa using lt_of_le_of_lt hre h1
  linarith [(abs_lt.mp hre').1]

private lemma arg_mem_Ioo_half_pi {u : ℂ} (hu : 0 < u.re) :
    u.arg ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have hne : u ≠ 0 := by intro h; simp [h] at hu
  have hpos : 0 < Real.cos u.arg := by
    have h := Complex.cos_arg hne
    rw [h]
    exact div_pos hu (norm_pos_iff.mpr hne)
  have hle := Complex.neg_pi_lt_arg u
  have hge := Complex.arg_le_pi u
  constructor
  · by_contra h
    push Not at h
    have hcos : Real.cos u.arg ≤ 0 := by
      have : Real.cos u.arg = Real.cos (-u.arg) := (Real.cos_neg _).symm
      rw [this]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [hle, Real.pi_pos])
    linarith
  · by_contra h
    push Not at h
    have hcos : Real.cos u.arg ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith [hge, Real.pi_pos])
    linarith

private lemma angle_eq_of_mem_Ioo {x y : ℝ}
    (hx : x ∈ Set.Ioo (-Real.pi) Real.pi) (hy : y ∈ Set.Ioo (-Real.pi) Real.pi)
    (h : (x : Real.Angle) = (y : Real.Angle)) : x = y := by
  have hx' : x ∈ Set.Ioc (-Real.pi) Real.pi := ⟨hx.1, le_of_lt hx.2⟩
  have hy' : y ∈ Set.Ioc (-Real.pi) Real.pi := ⟨hy.1, le_of_lt hy.2⟩
  have h1 := (Real.Angle.toReal_coe_eq_self_iff.mpr hx')
  have h2 := (Real.Angle.toReal_coe_eq_self_iff.mpr hy')
  rw [← h1, ← h2, h]

private lemma darg_symm {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (h : 0 < (w / z).re) :
    darg z w + darg w z = 0 := by
  unfold darg
  have h1 : (w / z).arg ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := arg_mem_Ioo_half_pi h
  have hne : w / z ≠ 0 := div_ne_zero hw hz
  have hinv : z / w = (w / z)⁻¹ := by field_simp [hz, hw]
  rw [hinv, Complex.arg_inv]
  have hne_pi : (w / z).arg ≠ Real.pi := by linarith [h1.2, Real.pi_pos]
  simp [hne_pi]

private lemma darg_triangle {z₁ z₂ z₃ : ℂ} (h1 : z₁ ≠ 0) (h2 : z₂ ≠ 0) (h3 : z₃ ≠ 0)
    (h12 : 0 < (z₂ / z₁).re) (h23 : 0 < (z₃ / z₂).re) (h13 : 0 < (z₃ / z₁).re) :
    darg z₁ z₂ + darg z₂ z₃ = darg z₁ z₃ := by
  unfold darg
  have a12 := arg_mem_Ioo_half_pi h12
  have a23 := arg_mem_Ioo_half_pi h23
  have a13 := arg_mem_Ioo_half_pi h13
  apply angle_eq_of_mem_Ioo
  · exact ⟨by linarith [a12.1, a23.1], by linarith [a12.2, a23.2]⟩
  · exact ⟨by linarith [a13.1, Real.pi_pos], by linarith [a13.2, Real.pi_pos]⟩
  · rw [Real.Angle.coe_add, ← Complex.arg_mul_coe_angle (div_ne_zero h2 h1) (div_ne_zero h3 h2)]
    congr 1
    field_simp [h1, h2]

private lemma darg_eq_sub_arg_div {z w c : ℂ} (hc : c ≠ 0)
    (hz : 0 < (z / c).re) (hw : 0 < (w / c).re) (hzw : 0 < (w / z).re) :
    darg z w = (w / c).arg - (z / c).arg := by
  unfold darg
  have az := arg_mem_Ioo_half_pi hz
  have aw := arg_mem_Ioo_half_pi hw
  have azw := arg_mem_Ioo_half_pi hzw
  have hzc : z / c ≠ 0 := by intro h; simp [h] at hz
  have hwc : w / c ≠ 0 := by intro h; simp [h] at hw
  apply angle_eq_of_mem_Ioo
  · exact ⟨by linarith [azw.1, Real.pi_pos], by linarith [azw.2, Real.pi_pos]⟩
  · exact ⟨by linarith [az.2, aw.1], by linarith [az.1, aw.2]⟩
  · rw [Real.Angle.coe_sub, ← Complex.arg_div_coe_angle hwc hzc]
    congr 1
    have hzne : z ≠ 0 := by intro h; simp [h] at hz
    field_simp [hc, hzne]

private lemma sum_darg_halfplane {N : ℕ} (f : ℕ → ℂ) (c : ℂ) (hc : c ≠ 0)
    (hre : ∀ k ≤ N, 0 < (f k / c).re)
    (hstep : ∀ k < N, 0 < (f (k + 1) / f k).re) :
    ∑ k ∈ Finset.range N, darg (f k) (f (k + 1)) = (f N / c).arg - (f 0 / c).arg := by
  have hcongr : ∀ k ∈ Finset.range N,
      darg (f k) (f (k + 1)) = (f (k + 1) / c).arg - (f k / c).arg := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    exact darg_eq_sub_arg_div hc (hre k (le_of_lt hk')) (hre (k + 1) hk') (hstep k hk')
  rw [Finset.sum_congr rfl hcongr, Finset.sum_range_sub (fun k => (f k / c).arg)]

theorem disk_crossing (a b : C(unitInterval, ℂ))
    (ha_norm : ∀ t, ‖a t‖ ≤ 1) (hb_norm : ∀ t, ‖b t‖ ≤ 1)
    (ha0 : a 0 = -1) (ha1 : a 1 = 1) (hb0 : b 0 = -Complex.I) (hb1 : b 1 = Complex.I) :
    ∃ s t : unitInterval, a s = b t := by
  by_contra hno
  push Not at hno
  let F : C(unitInterval × unitInterval, ℂ) :=
    ⟨fun p => a p.1 - b p.2,
      (a.continuous.comp continuous_fst).sub (b.continuous.comp continuous_snd)⟩
  have hF_ne : ∀ p, F p ≠ 0 := fun p => sub_ne_zero.mpr (hno p.1 p.2)
  have hF_pos : ∀ p, 0 < ‖F p‖ := fun p => norm_pos_iff.mpr (hF_ne p)
  obtain ⟨pmin, _, hpmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (continuous_norm.comp F.continuous).continuousOn
  set δ : ℝ := ‖F pmin‖ with hδ_def
  have hδ_pos : 0 < δ := hF_pos pmin
  have hδ_le : ∀ p, δ ≤ ‖F p‖ := fun p => hpmin (Set.mem_univ p)
  have hunif : UniformContinuous F := CompactSpace.uniformContinuous_of_continuous F.continuous
  rw [Metric.uniformContinuous_iff] at hunif
  obtain ⟨ε, hε_pos, hε⟩ := hunif (δ / 2) (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    subst hN0
    have : (0 : ℝ) < 1 / ε := div_pos one_pos hε_pos
    linarith
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hinv_lt : (1 : ℝ) / (N : ℝ) < ε := by
    rw [div_lt_iff₀ hN_real]
    have h1 : 1 / ε * ε < (N : ℝ) * ε := mul_lt_mul_of_pos_right hN hε_pos
    rw [div_mul_cancel₀ _ (ne_of_gt hε_pos)] at h1
    linarith
  let pt : ℕ → unitInterval := fun k =>
    ⟨min 1 (max 0 ((k : ℝ) / (N : ℝ))), ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩
  have hpt_eq : ∀ k ≤ N, ((pt k : unitInterval) : ℝ) = (k : ℝ) / (N : ℝ) := by
    intro k hk
    show min 1 (max 0 ((k : ℝ) / (N : ℝ))) = (k : ℝ) / (N : ℝ)
    have h0 : (0 : ℝ) ≤ (k : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg k) (le_of_lt hN_real)
    have h1 : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_real).mpr (Nat.cast_le.mpr hk)
    rw [max_eq_right h0, min_eq_right h1]
  have hpt0 : pt 0 = 0 := by
    apply Subtype.ext
    simpa using hpt_eq 0 (Nat.zero_le N)
  have hptN : pt N = 1 := by
    apply Subtype.ext
    rw [hpt_eq N (le_refl N), div_self (ne_of_gt hN_real)]
    rfl
  let G : ℕ → ℕ → ℂ := fun i j => F (pt i, pt j)
  have hG_ne : ∀ i j, G i j ≠ 0 := fun i j => hF_ne (pt i, pt j)
  have hG_step : ∀ i₁ j₁ i₂ j₂, i₁ ≤ N → j₁ ≤ N → i₂ ≤ N → j₂ ≤ N →
      (i₁ ≤ i₂ + 1 ∧ i₂ ≤ i₁ + 1) → (j₁ ≤ j₂ + 1 ∧ j₂ ≤ j₁ + 1) →
      0 < (G i₂ j₂ / G i₁ j₁).re := by
    intro i₁ j₁ i₂ j₂ hi₁ hj₁ hi₂ hj₂ hi hj
    apply re_div_pos_of_norm_sub_lt (hG_ne i₁ j₁)
    have hdist : dist (pt i₂, pt j₂) (pt i₁, pt j₁) < ε := by
      rw [Prod.dist_eq, max_lt_iff]
      constructor
      · rw [Subtype.dist_eq, Real.dist_eq, hpt_eq i₂ hi₂, hpt_eq i₁ hi₁]
        have habs : |(i₂ : ℝ) / (N : ℝ) - (i₁ : ℝ) / (N : ℝ)| ≤ 1 / (N : ℝ) := by
          rw [← sub_div, abs_div, abs_of_pos hN_real]
          apply div_le_div_of_nonneg_right _ (le_of_lt hN_real)
          have h1 : (i₁ : ℝ) ≤ (i₂ : ℝ) + 1 := by exact_mod_cast hi.1
          have h2 : (i₂ : ℝ) ≤ (i₁ : ℝ) + 1 := by exact_mod_cast hi.2
          rw [abs_le]; constructor <;> linarith
        exact lt_of_le_of_lt habs hinv_lt
      · rw [Subtype.dist_eq, Real.dist_eq, hpt_eq j₂ hj₂, hpt_eq j₁ hj₁]
        have habs : |(j₂ : ℝ) / (N : ℝ) - (j₁ : ℝ) / (N : ℝ)| ≤ 1 / (N : ℝ) := by
          rw [← sub_div, abs_div, abs_of_pos hN_real]
          apply div_le_div_of_nonneg_right _ (le_of_lt hN_real)
          have h1 : (j₁ : ℝ) ≤ (j₂ : ℝ) + 1 := by exact_mod_cast hj.1
          have h2 : (j₂ : ℝ) ≤ (j₁ : ℝ) + 1 := by exact_mod_cast hj.2
          rw [abs_le]; constructor <;> linarith
        exact lt_of_le_of_lt habs hinv_lt
    have hlt := hε hdist
    rw [dist_eq_norm] at hlt
    exact lt_of_lt_of_le hlt (by linarith [hδ_le (pt i₁, pt j₁)])
  -- Each cell sum is 0
  have hcell : ∀ i < N, ∀ j < N,
      darg (G i j) (G (i + 1) j) + darg (G (i + 1) j) (G (i + 1) (j + 1)) +
      darg (G (i + 1) (j + 1)) (G i (j + 1)) + darg (G i (j + 1)) (G i j) = 0 := by
    intro i hi j hj
    have hi1 : i + 1 ≤ N := hi
    have hj1 : j + 1 ≤ N := hj
    have hi0 : i ≤ N := le_of_lt hi
    have hj0 : j ≤ N := le_of_lt hj
    have ht1 : darg (G i j) (G (i + 1) j) + darg (G (i + 1) j) (G (i + 1) (j + 1)) =
        darg (G i j) (G (i + 1) (j + 1)) :=
      darg_triangle (hG_ne _ _) (hG_ne _ _) (hG_ne _ _)
        (hG_step i j (i + 1) j hi0 hj0 hi1 hj0 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)
        (hG_step (i + 1) j (i + 1) (j + 1) hi1 hj0 hi1 hj1
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)
        (hG_step i j (i + 1) (j + 1) hi0 hj0 hi1 hj1 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)
    have ht2 : darg (G (i + 1) (j + 1)) (G i (j + 1)) + darg (G i (j + 1)) (G i j) =
        darg (G (i + 1) (j + 1)) (G i j) :=
      darg_triangle (hG_ne _ _) (hG_ne _ _) (hG_ne _ _)
        (hG_step (i + 1) (j + 1) i (j + 1) hi1 hj1 hi0 hj1
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)
        (hG_step i (j + 1) i j hi0 hj1 hi0 hj0 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)
        (hG_step (i + 1) (j + 1) i j hi1 hj1 hi0 hj0 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)
    have hsym := darg_symm (hG_ne i j) (hG_ne (i + 1) (j + 1))
      (hG_step i j (i + 1) (j + 1) hi0 hj0 hi1 hj1 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)
    linarith
  -- Sum over all cells = 0 and telescopes to boundary
  have hsum_zero :
      (∑ i ∈ Finset.range N, darg (G i 0) (G (i + 1) 0)) +
      (∑ j ∈ Finset.range N, darg (G N j) (G N (j + 1))) +
      (∑ i ∈ Finset.range N, darg (G (i + 1) N) (G i N)) +
      (∑ j ∈ Finset.range N, darg (G 0 (j + 1)) (G 0 j)) = 0 := by
    have h0 : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        (darg (G i j) (G (i + 1) j) + darg (G (i + 1) j) (G (i + 1) (j + 1)) +
         darg (G (i + 1) (j + 1)) (G i (j + 1)) + darg (G i (j + 1)) (G i j)) = 0 := by
      apply Finset.sum_eq_zero; intro i hi
      apply Finset.sum_eq_zero; intro j hj
      exact hcell i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
    have hhoriz : ∀ i < N, ∀ j ≤ N, darg (G (i + 1) j) (G i j) = -darg (G i j) (G (i + 1) j) := by
      intro i hi j hj
      linarith [darg_symm (hG_ne i j) (hG_ne (i + 1) j)
        (hG_step i j (i + 1) j (le_of_lt hi) hj hi hj ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)]
    have hvert : ∀ i ≤ N, ∀ j < N, darg (G i (j + 1)) (G i j) = -darg (G i j) (G i (j + 1)) := by
      intro i hi j hj
      linarith [darg_symm (hG_ne i j) (hG_ne i (j + 1))
        (hG_step i j i (j + 1) hi (le_of_lt hj) hi hj ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)]
    -- Split h0 into horizontal and vertical telescoping sums
    have hsplit : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        ((darg (G i j) (G (i + 1) j) - darg (G i (j + 1)) (G (i + 1) (j + 1))) +
         (darg (G (i + 1) j) (G (i + 1) (j + 1)) - darg (G i j) (G i (j + 1)))) = 0 := by
      rw [← h0]
      apply Finset.sum_congr rfl; intro i hi
      apply Finset.sum_congr rfl; intro j hj
      have hi' := Finset.mem_range.mp hi
      have hj' := Finset.mem_range.mp hj
      rw [hhoriz i hi' (j + 1) hj', hvert i (le_of_lt hi') j hj']
      ring
    simp_rw [Finset.sum_add_distrib] at hsplit
    have hH : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        (darg (G i j) (G (i + 1) j) - darg (G i (j + 1)) (G (i + 1) (j + 1))) =
        (∑ i ∈ Finset.range N, darg (G i 0) (G (i + 1) 0)) +
        (∑ i ∈ Finset.range N, darg (G (i + 1) N) (G i N)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i hi
      have htel : ∑ j ∈ Finset.range N,
          (darg (G i j) (G (i + 1) j) - darg (G i (j + 1)) (G (i + 1) (j + 1))) =
          darg (G i 0) (G (i + 1) 0) - darg (G i N) (G (i + 1) N) := by
        have := Finset.sum_range_sub' (fun j => darg (G i j) (G (i + 1) j)) N
        exact this
      rw [htel, hhoriz i (Finset.mem_range.mp hi) N (le_refl N)]
      ring
    have hV : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        (darg (G (i + 1) j) (G (i + 1) (j + 1)) - darg (G i j) (G i (j + 1))) =
        (∑ j ∈ Finset.range N, darg (G N j) (G N (j + 1))) +
        (∑ j ∈ Finset.range N, darg (G 0 (j + 1)) (G 0 j)) := by
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j hj
      have htel : ∑ i ∈ Finset.range N,
          (darg (G (i + 1) j) (G (i + 1) (j + 1)) - darg (G i j) (G i (j + 1))) =
          darg (G N j) (G N (j + 1)) - darg (G 0 j) (G 0 (j + 1)) :=
        Finset.sum_range_sub (fun i => darg (G i j) (G i (j + 1))) N
      rw [htel, hvert 0 (Nat.zero_le N) j (Finset.mem_range.mp hj)]
      ring
    linarith
  -- Now evaluate the 4 boundary sums!
  have hG00 : G 0 0 = -1 + Complex.I := by
    show a (pt 0) - b (pt 0) = _; rw [hpt0, ha0, hb0]; ring
  have hGN0 : G N 0 = 1 + Complex.I := by
    show a (pt N) - b (pt 0) = _; rw [hptN, hpt0, ha1, hb0]; ring
  have hGNN : G N N = 1 - Complex.I := by
    show a (pt N) - b (pt N) = _; rw [hptN, ha1, hb1]
  have hG0N : G 0 N = -1 - Complex.I := by
    show a (pt 0) - b (pt N) = _; rw [hpt0, hptN, ha0, hb1]
  -- Bottom: c = I
  have hbot : ∑ i ∈ Finset.range N, darg (G i 0) (G (i + 1) 0) =
      (G N 0 / Complex.I).arg - (G 0 0 / Complex.I).arg := by
    apply sum_darg_halfplane (fun i => G i 0) Complex.I Complex.I_ne_zero
    · intro k _
      show 0 < ((a (pt k) - b (pt 0)) / Complex.I).re
      rw [hpt0, hb0, sub_neg_eq_add]
      have hre : ((a (pt k) + Complex.I) / Complex.I).re = (a (pt k)).im + 1 := by
        rw [Complex.div_I]; simp
      rw [hre]
      have hne : a (pt k) ≠ -Complex.I := by rw [← hb0]; exact hno (pt k) 0
      have hle : |(a (pt k)).im| ≤ 1 := le_trans (Complex.abs_im_le_norm _) (ha_norm (pt k))
      have hge : -1 ≤ (a (pt k)).im := (abs_le.mp hle).1
      rcases eq_or_lt_of_le hge with heq | hlt
      · exfalso; apply hne; apply Complex.ext
        · have hsq : (a (pt k)).re ^ 2 + (a (pt k)).im ^ 2 ≤ 1 := by
            have := ha_norm (pt k)
            rw [Complex.norm_def] at this
            have := Real.sqrt_le_iff.mp this
            simpa [Complex.normSq_apply, sq] using this.2
          rw [← heq] at hsq
          have : (a (pt k)).re ^ 2 ≤ 0 := by nlinarith
          have h0 : (a (pt k)).re = 0 := by nlinarith
          simp [h0]
        · simp [← heq]
      · linarith
    · intro k hk
      exact hG_step k 0 (k + 1) 0 (le_of_lt hk) (Nat.zero_le N) hk (Nat.zero_le N)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  -- Right: c = 1
  have hright : ∑ j ∈ Finset.range N, darg (G N j) (G N (j + 1)) =
      (G N N / 1).arg - (G N 0 / 1).arg := by
    apply sum_darg_halfplane (fun j => G N j) 1 one_ne_zero
    · intro k _
      show 0 < ((a (pt N) - b (pt k)) / 1).re
      rw [hptN, ha1, div_one, Complex.sub_re, Complex.one_re]
      have hne : b (pt k) ≠ 1 := by rw [← ha1]; exact (hno 1 (pt k)).symm
      have hle : (b (pt k)).re ≤ 1 :=
        (abs_le.mp (le_trans (Complex.abs_re_le_norm _) (hb_norm _))).2
      rcases eq_or_lt_of_le hle with heq | hlt
      · exfalso; apply hne; apply Complex.ext
        · simp [heq]
        · have hsq : (b (pt k)).re ^ 2 + (b (pt k)).im ^ 2 ≤ 1 := by
            have := hb_norm (pt k)
            rw [Complex.norm_def] at this
            simpa [Complex.normSq_apply, sq] using (Real.sqrt_le_iff.mp this).2
          rw [heq] at hsq
          have : (b (pt k)).im = 0 := by nlinarith
          simp [this]
      · linarith
    · intro k hk
      exact hG_step N k N (k + 1) (le_refl N) (le_of_lt hk) (le_refl N) hk
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  -- Top: reversed sum! Use sum_darg_halfplane on fun i => G i N with c = -I and negate!
  have htop_fwd : ∑ i ∈ Finset.range N, darg (G i N) (G (i + 1) N) =
      (G N N / (-Complex.I)).arg - (G 0 N / (-Complex.I)).arg := by
    apply sum_darg_halfplane (fun i => G i N) (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero)
    · intro k _
      show 0 < ((a (pt k) - b (pt N)) / (-Complex.I)).re
      rw [hptN, hb1]
      have hre : ((a (pt k) - Complex.I) / (-Complex.I)).re = 1 - (a (pt k)).im := by
        rw [div_neg, Complex.div_I]; simp
      rw [hre]
      have hne : a (pt k) ≠ Complex.I := by rw [← hb1]; exact hno (pt k) 1
      have hle : (a (pt k)).im ≤ 1 :=
        (abs_le.mp (le_trans (Complex.abs_im_le_norm _) (ha_norm _))).2
      rcases eq_or_lt_of_le hle with heq | hlt
      · exfalso; apply hne; apply Complex.ext
        · have hsq : (a (pt k)).re ^ 2 + (a (pt k)).im ^ 2 ≤ 1 := by
            have := ha_norm (pt k)
            rw [Complex.norm_def] at this
            simpa [Complex.normSq_apply, sq] using (Real.sqrt_le_iff.mp this).2
          rw [heq] at hsq
          have : (a (pt k)).re = 0 := by nlinarith
          simp [this]
        · simp [heq]
      · linarith
    · intro k hk
      exact hG_step k N (k + 1) N (le_of_lt hk) (le_refl N) hk (le_refl N)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have htop : ∑ i ∈ Finset.range N, darg (G (i + 1) N) (G i N) =
      (G 0 N / (-Complex.I)).arg - (G N N / (-Complex.I)).arg := by
    have hneg : ∑ i ∈ Finset.range N, darg (G (i + 1) N) (G i N) =
        -(∑ i ∈ Finset.range N, darg (G i N) (G (i + 1) N)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro i hi
      have hi' := Finset.mem_range.mp hi
      linarith [darg_symm (hG_ne i N) (hG_ne (i + 1) N)
        (hG_step i N (i + 1) N (le_of_lt hi') (le_refl N) hi' (le_refl N)
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)]
    linarith [htop_fwd]
  -- Left: reversed sum with c = -1
  have hleft_fwd : ∑ j ∈ Finset.range N, darg (G 0 j) (G 0 (j + 1)) =
      (G 0 N / (-1)).arg - (G 0 0 / (-1)).arg := by
    apply sum_darg_halfplane (fun j => G 0 j) (-1) (by norm_num)
    · intro k _
      show 0 < ((a (pt 0) - b (pt k)) / (-1)).re
      rw [hpt0, ha0, div_neg, div_one]
      have hre : (-(-1 - b (pt k))).re = 1 + (b (pt k)).re := by simp [add_comm]
      rw [hre]
      have hne : b (pt k) ≠ -1 := by rw [← ha0]; exact (hno 0 (pt k)).symm
      have hge : -1 ≤ (b (pt k)).re :=
        (abs_le.mp (le_trans (Complex.abs_re_le_norm _) (hb_norm _))).1
      rcases eq_or_lt_of_le hge with heq | hlt
      · exfalso; apply hne; apply Complex.ext
        · simp [← heq]
        · have hsq : (b (pt k)).re ^ 2 + (b (pt k)).im ^ 2 ≤ 1 := by
            have := hb_norm (pt k)
            rw [Complex.norm_def] at this
            simpa [Complex.normSq_apply, sq] using (Real.sqrt_le_iff.mp this).2
          rw [← heq] at hsq
          have : (b (pt k)).im = 0 := by nlinarith
          simp [this]
      · linarith
    · intro k hk
      exact hG_step 0 k 0 (k + 1) (Nat.zero_le N) (le_of_lt hk) (Nat.zero_le N) hk
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hleft : ∑ j ∈ Finset.range N, darg (G 0 (j + 1)) (G 0 j) =
      (G 0 0 / (-1)).arg - (G 0 N / (-1)).arg := by
    have hneg : ∑ j ∈ Finset.range N, darg (G 0 (j + 1)) (G 0 j) =
        -(∑ j ∈ Finset.range N, darg (G 0 j) (G 0 (j + 1))) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro j hj
      have hj' := Finset.mem_range.mp hj
      linarith [darg_symm (hG_ne 0 j) (hG_ne 0 (j + 1))
        (hG_step 0 j 0 (j + 1) (Nat.zero_le N) (le_of_lt hj') (Nat.zero_le N) hj'
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)]
    linarith [hleft_fwd]
  -- Evaluate the 8 corner args: every one is (1 + I).arg or (1 - I).arg!
  have h_inv_arg : (1 - Complex.I).arg = -(1 + Complex.I).arg := by
    have hconj : starRingEnd ℂ (1 + Complex.I) = 1 - Complex.I := by simp [sub_eq_add_neg]
    rw [← hconj, Complex.arg_conj]
    have hne : (1 + Complex.I).arg ≠ Real.pi := by
      have := arg_mem_Ioo_half_pi (u := 1 + Complex.I) (by simp)
      linarith [this.2, Real.pi_pos]
    simp [hne]
  have h_pos_arg : 0 < (1 + Complex.I).arg := by
    have hmem := arg_mem_Ioo_half_pi (u := 1 + Complex.I) (by simp)
    have hsin : 0 < Real.sin (1 + Complex.I).arg := by
      rw [Complex.sin_arg]
      have hne : (1 + Complex.I : ℂ) ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
      have him : (1 + Complex.I).im = 1 := by simp
      rw [him]
      exact div_pos one_pos (norm_pos_iff.mpr hne)
    by_contra hle
    push Not at hle
    have hsin_le : Real.sin (1 + Complex.I).arg ≤ 0 := by
      have : Real.sin (-(1 + Complex.I).arg) ≥ 0 :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hmem.1, Real.pi_pos])
      rw [Real.sin_neg] at this
      linarith
    linarith
  have hc1 : G N 0 / Complex.I = 1 - Complex.I := by
    rw [hGN0, Complex.div_I]; apply Complex.ext <;> simp
  have hc2 : G 0 0 / Complex.I = 1 + Complex.I := by
    rw [hG00, Complex.div_I]; apply Complex.ext <;> simp
  have hc3 : G N N / 1 = 1 - Complex.I := by rw [hGNN, div_one]
  have hc4 : G N 0 / 1 = 1 + Complex.I := by rw [hGN0, div_one]
  have hc5 : G 0 N / (-Complex.I) = 1 - Complex.I := by
    rw [hG0N, div_neg, Complex.div_I]; apply Complex.ext <;> simp
  have hc6 : G N N / (-Complex.I) = 1 + Complex.I := by
    rw [hGNN, div_neg, Complex.div_I]; apply Complex.ext <;> simp
  have hc7 : G 0 0 / (-1) = 1 - Complex.I := by rw [hG00, div_neg, div_one]; ring
  have hc8 : G 0 N / (-1) = 1 + Complex.I := by rw [hG0N, div_neg, div_one]; ring
  rw [hbot, hright, htop, hleft, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, h_inv_arg] at hsum_zero
  linarith

end DiskCrossing

namespace CoverLift

open OMA.S_mo_258189 UpperHalfPlane

variable {Γ : Subgroup PSL2R}

noncomputable def proj (Γ : Subgroup PSL2R) : UpperHalfPlane → HyperbolicSurface Γ :=
  Quotient.mk (MulAction.orbitRel Γ UpperHalfPlane)

lemma continuous_proj (Γ : Subgroup PSL2R) : Continuous (proj Γ) :=
  continuous_quot_mk

lemma proj_eq_iff {z₁ z₂ : UpperHalfPlane} :
    proj Γ z₁ = proj Γ z₂ ↔ ∃ γ : Γ, γ.1.1 z₂ = z₁ := by
  change Quotient.mk (MulAction.orbitRel Γ UpperHalfPlane) z₁ =
      Quotient.mk (MulAction.orbitRel Γ UpperHalfPlane) z₂ ↔ _
  rw [Quotient.eq]
  exact Iff.rfl

lemma proj_smul (γ : Γ) (z : UpperHalfPlane) : proj Γ (γ.1.1 z) = proj Γ z := by
  rw [proj_eq_iff]; exact ⟨γ, rfl⟩

lemma continuous_psl_act (g : PSL2R) : Continuous (g.1 : UpperHalfPlane → UpperHalfPlane) := by
  obtain ⟨A, hA⟩ := g.2
  have heq : (g.1 : UpperHalfPlane → UpperHalfPlane) = fun z => A • z := by
    ext z
    have hz : ((MulAction.toPermHom (Matrix.SpecialLinearGroup (Fin 2) ℝ) UpperHalfPlane) A) z =
        g.1 z := congrFun (congrArg DFunLike.coe hA) z
    exact congrArg (fun w : UpperHalfPlane => (w : ℂ)) hz.symm
  rw [heq, continuous_induced_rng]
  have hden : ∀ z : UpperHalfPlane,
      ((A.1 1 0 : ℝ) : ℂ) * (z : ℂ) + ((A.1 1 1 : ℝ) : ℂ) ≠ 0 := by
    intro z h
    have him : (((A.1 1 0 : ℝ) : ℂ) * (z : ℂ) + ((A.1 1 1 : ℝ) : ℂ)).im = 0 := by rw [h]; simp
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero] at him
    have hc : A.1 1 0 = 0 := (mul_eq_zero.mp him).resolve_right (ne_of_gt z.im_pos)
    have hre : (((A.1 1 0 : ℝ) : ℂ) * (z : ℂ) + ((A.1 1 1 : ℝ) : ℂ)).re = 0 := by rw [h]; simp
    simp [hc] at hre
    have hd := A.2; rw [Matrix.det_fin_two, hc, hre] at hd; norm_num at hd
  have hcoe : (fun z : UpperHalfPlane => ((A • z : UpperHalfPlane) : ℂ)) =
      fun z : UpperHalfPlane =>
        (((A.1 0 0 : ℝ) : ℂ) * (z : ℂ) + ((A.1 0 1 : ℝ) : ℂ)) /
        (((A.1 1 0 : ℝ) : ℂ) * (z : ℂ) + ((A.1 1 1 : ℝ) : ℂ)) := by
    ext z; rw [UpperHalfPlane.specialLinearGroup_apply]; simp
  change Continuous (fun z : UpperHalfPlane => ((A • z : UpperHalfPlane) : ℂ))
  rw [hcoe]
  exact ((continuous_const.mul continuous_induced_dom).add continuous_const).div
    ((continuous_const.mul continuous_induced_dom).add continuous_const) hden

lemma isOpenMap_proj (Γ : Subgroup PSL2R) : IsOpenMap (proj Γ) := by
  intro U hU
  rw [isOpen_coinduced]
  change IsOpen (proj Γ ⁻¹' (proj Γ '' U))
  have hpre : proj Γ ⁻¹' (proj Γ '' U) = ⋃ γ : Γ, γ.1.1 '' U := by
    ext z; simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨w, hw, hpw⟩
      obtain ⟨γ, hγ⟩ := proj_eq_iff.mp hpw
      exact ⟨γ⁻¹, w, hw, by
        have : γ⁻¹.1.1 (γ.1.1 z) = z := by change (γ⁻¹ * γ).1.1 z = z; simp
        rw [← hγ]; exact this⟩
    · rintro ⟨γ, w, hw, rfl⟩
      exact ⟨w, hw, (proj_smul γ w).symm⟩
  rw [hpre]
  apply isOpen_iUnion; intro γ
  have himg : γ.1.1 '' U = (γ⁻¹.1.1 : UpperHalfPlane → UpperHalfPlane) ⁻¹' U := by
    ext z; simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have : γ⁻¹.1.1 (γ.1.1 w) = w := by change (γ⁻¹ * γ).1.1 w = w; simp
      rwa [this]
    · intro hz
      exact ⟨γ⁻¹.1.1 z, hz, by change (γ * γ⁻¹).1.1 z = z; simp⟩
  rw [himg]
  exact hU.preimage (continuous_psl_act γ⁻¹.1)

lemma lift_unique_of_connected {Y : Type*} [TopologicalSpace Y] [ConnectedSpace Y]
    (hΓ : IsFuchsianFree Γ) (f₁ f₂ : C(Y, UpperHalfPlane))
    (hproj : ∀ y, proj Γ (f₁ y) = proj Γ (f₂ y))
    {y₀ : Y} (hy₀ : f₁ y₀ = f₂ y₀) : f₁ = f₂ := by
  ext y
  let S : Set Y := {t | f₁ t = f₂ t}
  have hS_closed : IsClosed S := isClosed_eq f₁.continuous f₂.continuous
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨U, hUopen, hftU, hUdisj⟩ := hΓ.1 (f₁ t)
    have hVopen : IsOpen (f₁ ⁻¹' U ∩ f₂ ⁻¹' U) :=
      (hUopen.preimage f₁.continuous).inter (hUopen.preimage f₂.continuous)
    have ht2 : f₂ t ∈ U := by rw [← show f₁ t = f₂ t from ht]; exact hftU
    have htV : t ∈ f₁ ⁻¹' U ∩ f₂ ⁻¹' U := ⟨hftU, ht2⟩
    apply Filter.mem_of_superset (hVopen.mem_nhds htV)
    intro s ⟨hs1, hs2⟩
    obtain ⟨γ, hγ⟩ := proj_eq_iff.mp (hproj s)
    by_cases hγ1 : γ = 1
    · subst hγ1; exact hγ.symm
    · exfalso; exact Set.disjoint_iff.mp (hUdisj γ hγ1) ⟨⟨f₂ s, hs2, hγ⟩, hs1⟩
  have hS_univ : S = Set.univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨y₀, hy₀⟩
  have hyS : y ∈ S := by rw [hS_univ]; trivial
  exact congrArg (fun w : UpperHalfPlane => (w : ℂ)) hyS

lemma local_lift {Y : Type*} [TopologicalSpace Y]
    (U : Set UpperHalfPlane) (hUopen : IsOpen U)
    (hUdisj : ∀ γ : Γ, γ ≠ 1 → Disjoint (γ.1.1 '' U) U)
    (f : C(Y, HyperbolicSurface Γ)) (hf : ∀ y, f y ∈ proj Γ '' U)
    (y₀ : Y) (z₀ : UpperHalfPlane) (hz₀ : proj Γ z₀ = f y₀) :
    ∃ g : C(Y, UpperHalfPlane), (∀ y, proj Γ (g y) = f y) ∧ g y₀ = z₀ := by
  obtain ⟨u₀, hu₀U, hpu₀⟩ := hf y₀
  obtain ⟨γ, hγ⟩ := proj_eq_iff.mp (hz₀.trans hpu₀.symm)
  let V : Set UpperHalfPlane := γ.1.1 '' U
  have hVopen : IsOpen V := by
    have himg : V = (γ⁻¹.1.1 : UpperHalfPlane → UpperHalfPlane) ⁻¹' U := by
      ext z; simp only [V, Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨w, hw, rfl⟩
        have : γ⁻¹.1.1 (γ.1.1 w) = w := by change (γ⁻¹ * γ).1.1 w = w; simp
        rwa [this]
      · intro hz; exact ⟨γ⁻¹.1.1 z, hz, by change (γ * γ⁻¹).1.1 z = z; simp⟩
    rw [himg]; exact hUopen.preimage (continuous_psl_act γ⁻¹.1)
  have hVinj : Set.InjOn (proj Γ) V := by
    rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ hp
    rw [proj_smul, proj_smul] at hp
    obtain ⟨δ, hδ⟩ := proj_eq_iff.mp hp
    by_cases hδ1 : δ = 1
    · subst hδ1; rw [show u₂ = u₁ from hδ]
    · exfalso; exact Set.disjoint_iff.mp (hUdisj δ hδ1) ⟨⟨u₂, hu₂, hδ⟩, hu₁⟩
  have hVsurj : ∀ y, ∃ v ∈ V, proj Γ v = f y := by
    intro y; obtain ⟨u, huU, hpu⟩ := hf y
    exact ⟨γ.1.1 u, ⟨u, huU, rfl⟩, (proj_smul γ u).trans hpu⟩
  let gfun : Y → UpperHalfPlane := fun y => Classical.choose (hVsurj y)
  have hg_mem : ∀ y, gfun y ∈ V := fun y => (Classical.choose_spec (hVsurj y)).1
  have hg_proj : ∀ y, proj Γ (gfun y) = f y := fun y => (Classical.choose_spec (hVsurj y)).2
  have hg_cont : Continuous gfun := by
    rw [continuous_def]; intro O hO
    have hpre : gfun ⁻¹' O = f ⁻¹' (proj Γ '' (O ∩ V)) := by
      ext y; simp only [Set.mem_preimage, Set.mem_image, Set.mem_inter_iff]
      constructor
      · intro hy; exact ⟨gfun y, ⟨hy, hg_mem y⟩, hg_proj y⟩
      · rintro ⟨v, ⟨hvO, hvV⟩, hpv⟩
        have heq : gfun y = v := hVinj (hg_mem y) hvV ((hg_proj y).trans hpv.symm)
        rwa [heq]
    rw [hpre]; exact (isOpenMap_proj Γ _ (hO.inter hVopen)).preimage f.continuous
  refine ⟨⟨gfun, hg_cont⟩, hg_proj, ?_⟩
  exact hVinj (hg_mem y₀) ⟨u₀, hu₀U, hγ⟩ ((hg_proj y₀).trans hz₀.symm)

lemma path_lift (hΓ : IsFuchsianFree Γ) (f : C(unitInterval, HyperbolicSurface Γ))
    (z₀ : UpperHalfPlane) (hz₀ : proj Γ z₀ = f 0) :
    ∃ g : C(unitInterval, UpperHalfPlane), (∀ t, proj Γ (g t) = f t) ∧ g 0 = z₀ := by
  have hcov : ∀ t : unitInterval, ∃ U : Set UpperHalfPlane,
      IsOpen U ∧ (∀ γ : Γ, γ ≠ 1 → Disjoint (γ.1.1 '' U) U) ∧ f t ∈ proj Γ '' U := by
    intro t; obtain ⟨z, hz⟩ := Quotient.exists_rep (f t)
    obtain ⟨U, hUopen, hzU, hUdisj⟩ := hΓ.1 z
    exact ⟨U, hUopen, hUdisj, ⟨z, hzU, hz⟩⟩
  let Ut : unitInterval → Set UpperHalfPlane := fun t => Classical.choose (hcov t)
  have hUt_open : ∀ t, IsOpen (Ut t) := fun t => (Classical.choose_spec (hcov t)).1
  have hUt_disj : ∀ t (γ : Γ), γ ≠ 1 → Disjoint (γ.1.1 '' Ut t) (Ut t) :=
    fun t => (Classical.choose_spec (hcov t)).2.1
  have hUt_mem : ∀ t, f t ∈ proj Γ '' Ut t := fun t => (Classical.choose_spec (hcov t)).2.2
  have hopen_cov : ∀ t : unitInterval, IsOpen (f ⁻¹' (proj Γ '' Ut t)) :=
    fun t => (isOpenMap_proj Γ _ (hUt_open t)).preimage f.continuous
  have hsub : (Set.univ : Set unitInterval) ⊆ ⋃ t : unitInterval, f ⁻¹' (proj Γ '' Ut t) :=
    fun t _ => Set.mem_iUnion.mpr ⟨t, hUt_mem t⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := lebesgue_number_lemma_of_metric isCompact_univ hopen_cov hsub
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN_pos : 0 < N := by
    by_contra h0; have : N = 0 := Nat.eq_zero_of_not_pos h0; subst this
    linarith [div_pos one_pos hδ_pos]
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hinv_lt : (1 : ℝ) / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hN_real]
    have h1 : 1 / δ * δ < (N : ℝ) * δ := mul_lt_mul_of_pos_right hN hδ_pos
    rw [div_mul_cancel₀ _ (ne_of_gt hδ_pos)] at h1; linarith
  have hind : ∀ k : ℕ, k ≤ N →
      ∃ g : {t : unitInterval // (t : ℝ) ≤ (k : ℝ) / (N : ℝ)} → UpperHalfPlane,
        Continuous g ∧ (∀ t, proj Γ (g t) = f t.1) ∧
        g ⟨0, div_nonneg (Nat.cast_nonneg k) (le_of_lt hN_real)⟩ = z₀ := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨fun _ => z₀, continuous_const, ?_, rfl⟩
      intro ⟨t, ht⟩
      have ht0 : t = 0 := Subtype.ext (le_antisymm (by simpa using ht) t.2.1)
      show proj Γ z₀ = f t; rw [ht0, hz₀]
    | succ m ih =>
      intro hm
      obtain ⟨g_prev, hg_prev_cont, hg_prev_proj, hg_prev_0⟩ := ih (Nat.le_of_succ_le hm)
      let tm : unitInterval :=
        ⟨(m : ℝ) / (N : ℝ), div_nonneg (Nat.cast_nonneg m) (le_of_lt hN_real),
          (div_le_one hN_real).mpr (Nat.cast_le.mpr (Nat.le_of_succ_le hm))⟩
      obtain ⟨t_cov, ht_cov⟩ := hδ tm (Set.mem_univ tm)
      let J := {t : unitInterval //
        (m : ℝ) / (N : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (N : ℝ)}
      have hJ_sub : ∀ s : J, f s.1 ∈ proj Γ '' Ut t_cov := by
        intro s; apply ht_cov; rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        have h1 : (0 : ℝ) ≤ (s.1 : ℝ) - (tm : ℝ) := sub_nonneg.mpr s.2.1
        have h2 : (s.1 : ℝ) - (tm : ℝ) ≤ 1 / (N : ℝ) := by
          have : ((m + 1 : ℕ) : ℝ) / (N : ℝ) - (m : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by push_cast; ring
          linarith [s.2.2]
        rw [abs_of_nonneg h1]; exact lt_of_le_of_lt h2 hinv_lt
      let z_m : UpperHalfPlane := g_prev ⟨tm, le_refl _⟩
      have hzm_proj : proj Γ z_m = f tm := hg_prev_proj ⟨tm, le_refl _⟩
      let tmJ : J := ⟨tm, le_refl _,
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ m) (le_of_lt hN_real)⟩
      obtain ⟨g_J, hg_J_proj, hg_J_tm⟩ :=
        local_lift (Ut t_cov) (hUt_open t_cov) (hUt_disj t_cov)
          ⟨fun s : J => f s.1, f.continuous.comp continuous_subtype_val⟩ hJ_sub tmJ z_m hzm_proj
      let K := {t : unitInterval // (t : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (N : ℝ)}
      let g_next : K → UpperHalfPlane := fun s =>
        if h : (s.1 : ℝ) ≤ (m : ℝ) / (N : ℝ) then g_prev ⟨s.1, h⟩
        else g_J ⟨s.1, le_of_not_ge h, s.2⟩
      have hg_next_cont : Continuous g_next := by
        let A : Set K := {s | (s.1 : ℝ) ≤ (m : ℝ) / (N : ℝ)}
        let B : Set K := {s | (m : ℝ) / (N : ℝ) ≤ (s.1 : ℝ)}
        have hA_cl : IsClosed A :=
          isClosed_le (continuous_subtype_val.comp continuous_subtype_val) continuous_const
        have hB_cl : IsClosed B :=
          isClosed_le continuous_const (continuous_subtype_val.comp continuous_subtype_val)
        have hAB : A ∪ B = Set.univ := by ext s; simp [A, B, le_total]
        rw [← continuousOn_univ, ← hAB]
        apply ContinuousOn.union_of_isClosed _ _ hA_cl hB_cl
        · have hcongr : Set.EqOn g_next (fun s : K =>
              g_prev ⟨⟨min (s.1 : ℝ) ((m : ℝ) / (N : ℝ)),
                le_min s.1.2.1 (div_nonneg (Nat.cast_nonneg m) (le_of_lt hN_real)),
                le_trans (min_le_left _ _) s.1.2.2⟩, min_le_right _ _⟩) A := by
            intro s hs; dsimp [g_next]
            have hs' : (s.1 : ℝ) ≤ (m : ℝ) / (N : ℝ) := hs
            rw [dif_pos hs']
            congr 1; apply Subtype.ext; apply Subtype.ext; exact (min_eq_left hs').symm
          exact (hg_prev_cont.comp (Continuous.subtype_mk
            (Continuous.subtype_mk
              ((continuous_subtype_val.comp continuous_subtype_val).min continuous_const)
              _) _)).continuousOn.congr hcongr
        · let toJ : K → J := fun s =>
            ⟨⟨max (s.1 : ℝ) ((m : ℝ) / (N : ℝ)),
              le_trans s.1.2.1 (le_max_left _ _),
              max_le s.1.2.2 ((div_le_one hN_real).mpr (Nat.cast_le.mpr (Nat.le_of_succ_le hm)))⟩,
              le_max_right _ _, max_le s.2 (div_le_div_of_nonneg_right
                (by exact_mod_cast Nat.le_succ m) (le_of_lt hN_real))⟩
          have hcongr : Set.EqOn g_next (fun s : K => g_J (toJ s)) B := by
            intro s hs; dsimp [g_next]
            by_cases hle : (s.1 : ℝ) ≤ (m : ℝ) / (N : ℝ)
            · rw [dif_pos hle]
              have hseq : s.1 = tm := Subtype.ext (le_antisymm hle hs)
              have h1 : (⟨s.1, hle⟩ : {t : unitInterval // (t : ℝ) ≤ (m : ℝ) / (N : ℝ)}) =
                  ⟨tm, le_refl _⟩ :=
                Subtype.ext hseq
              rw [h1]
              have h2 : toJ s = tmJ := by
                apply Subtype.ext; apply Subtype.ext; exact max_eq_right hle
              rw [h2, hg_J_tm]
            · rw [dif_neg hle]
              congr 1; apply Subtype.ext; apply Subtype.ext; exact (max_eq_left hs).symm
          exact (g_J.continuous.comp (Continuous.subtype_mk
            (Continuous.subtype_mk
              ((continuous_subtype_val.comp continuous_subtype_val).max continuous_const)
              _) _)).continuousOn.congr hcongr
      refine ⟨g_next, hg_next_cont, ?_, ?_⟩
      · intro s; dsimp [g_next]; split_ifs with h
        · exact hg_prev_proj ⟨s.1, h⟩
        · exact hg_J_proj ⟨s.1, le_of_not_ge h, s.2⟩
      · dsimp [g_next]
        rw [dif_pos (div_nonneg (Nat.cast_nonneg m) (le_of_lt hN_real))]
        exact hg_prev_0
  obtain ⟨gN, hgN_cont, hgN_proj, hgN_0⟩ := hind N (le_refl N)
  have hdiv : (N : ℝ) / (N : ℝ) = 1 := div_self (ne_of_gt hN_real)
  let g : C(unitInterval, UpperHalfPlane) :=
    ⟨fun t => gN ⟨t, by rw [hdiv]; exact t.2.2⟩,
      hgN_cont.comp (Continuous.subtype_mk continuous_id (fun t => by rw [hdiv]; exact t.2.2))⟩
  exact ⟨g, fun t => hgN_proj ⟨t, by rw [hdiv]; exact t.2.2⟩, hgN_0⟩

-- Unified homotopy deck-invariance lemma:
-- If H : I × I → X satisfies H (s, 1) = H (s, 0) for all s ∈ I,
-- and g₀ lifts t ↦ H (0, t) with g₀ 1 = c • g₀ 0,
-- then there is a lift g₁ of t ↦ H (1, t) with g₁ 1 = c • g₁ 0!
lemma homotopy_deck_invariant (hΓ : IsFuchsianFree Γ)
    (H : C(unitInterval × unitInterval, HyperbolicSurface Γ))
    (hloop : ∀ s : unitInterval, H (s, 1) = H (s, 0))
    (z₀ : UpperHalfPlane) (hz₀ : proj Γ z₀ = H (0, 0)) :
    ∃ (base : C(unitInterval, UpperHalfPlane)) (c : Γ),
      (∀ s, proj Γ (base s) = H (s, 0)) ∧ base 0 = z₀ ∧
      ∀ s : unitInterval, ∀ g : C(unitInterval, UpperHalfPlane),
        (∀ t, proj Γ (g t) = H (s, t)) → g 0 = base s → g 1 = c.1.1 (base s) := by
  obtain ⟨base, hbase_p, hbase_0⟩ :=
    path_lift hΓ
      ⟨fun s => H (s, 0), H.continuous.comp (continuous_id.prodMk continuous_const)⟩ z₀ hz₀
  have hlift_s : ∀ s : unitInterval, ∃ g : C(unitInterval, UpperHalfPlane),
      (∀ t, proj Γ (g t) = H (s, t)) ∧ g 0 = base s := fun s =>
    path_lift hΓ ⟨fun t => H (s, t), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
      (base s) (hbase_p s)
  let gs : unitInterval → C(unitInterval, UpperHalfPlane) := fun s => Classical.choose (hlift_s s)
  have hgs_p : ∀ s t, proj Γ (gs s t) = H (s, t) := fun s => (Classical.choose_spec (hlift_s s)).1
  have hgs_0 : ∀ s, gs s 0 = base s := fun s => (Classical.choose_spec (hlift_s s)).2
  have hcs_ex : ∀ s : unitInterval, ∃ c : Γ, c.1.1 (base s) = gs s 1 := fun s =>
    proj_eq_iff.mp ((hgs_p s 1).trans ((hloop s).trans (hbase_p s).symm))
  let cs : unitInterval → Γ := fun s => Classical.choose (hcs_ex s)
  have hcs_eq : ∀ s, (cs s).1.1 (base s) = gs s 1 := fun s => Classical.choose_spec (hcs_ex s)
  -- Show s ↦ cs s is locally constant on connected unitInterval
  have hloc : ∀ s₀ : unitInterval, ∀ᶠ s in nhds s₀, cs s = cs s₀ := by
    intro s₀
    have hcov : ∀ t : unitInterval, ∃ U : Set UpperHalfPlane,
        IsOpen U ∧ gs s₀ t ∈ U ∧ ∀ γ : Γ, γ ≠ 1 → Disjoint (γ.1.1 '' U) U :=
      fun t => hΓ.1 (gs s₀ t)
    let Ut : unitInterval → Set UpperHalfPlane := fun t => Classical.choose (hcov t)
    have hUt_open : ∀ t, IsOpen (Ut t) := fun t => (Classical.choose_spec (hcov t)).1
    have hUt_mem : ∀ t, gs s₀ t ∈ Ut t := fun t => (Classical.choose_spec (hcov t)).2.1
    have hUt_disj : ∀ t (γ : Γ), γ ≠ 1 → Disjoint (γ.1.1 '' Ut t) (Ut t) :=
      fun t => (Classical.choose_spec (hcov t)).2.2
    have hball : ∀ t : unitInterval, ∃ r : ℝ, 0 < r ∧
        ∀ s t', dist s s₀ < r → dist t' t < r → H (s, t') ∈ proj Γ '' Ut t := by
      intro t
      have hopen : IsOpen (H ⁻¹' (proj Γ '' Ut t)) :=
        (isOpenMap_proj Γ _ (hUt_open t)).preimage H.continuous
      have hmem : (s₀, t) ∈ H ⁻¹' (proj Γ '' Ut t) := ⟨gs s₀ t, hUt_mem t, hgs_p s₀ t⟩
      rw [Metric.isOpen_iff] at hopen
      obtain ⟨r, hr_pos, hr⟩ := hopen (s₀, t) hmem
      refine ⟨r, hr_pos, fun s t' hs ht' => ?_⟩
      apply hr; rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨hs, ht'⟩
    let rt : unitInterval → ℝ := fun t => Classical.choose (hball t)
    have hrt_pos : ∀ t, 0 < rt t := fun t => (Classical.choose_spec (hball t)).1
    have hrt_map : ∀ t s t', dist s s₀ < rt t → dist t' t < rt t → H (s, t') ∈ proj Γ '' Ut t :=
      fun t => (Classical.choose_spec (hball t)).2
    have hsub : (Set.univ : Set unitInterval) ⊆ ⋃ t : unitInterval, Metric.ball t (rt t / 2) :=
      fun t _ => Set.mem_iUnion.mpr ⟨t, Metric.mem_ball_self (half_pos (hrt_pos t))⟩
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun t => Metric.ball t (rt t / 2))
      (fun _ => Metric.isOpen_ball) hsub
    have hFne : F.Nonempty := by
      rcases F.eq_empty_or_nonempty with rfl | hne
      · exfalso; have := hF (Set.mem_univ (0 : unitInterval)); simp at this
      · exact hne
    let R : ℝ := F.inf' hFne (fun t => rt t / 2)
    have hR_pos : 0 < R := (Finset.lt_inf'_iff hFne).mpr (fun t _ => half_pos (hrt_pos t))
    filter_upwards [Metric.ball_mem_nhds s₀ hR_pos] with s hs
    rw [Metric.mem_ball] at hs
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / R)
    have hN_pos : 0 < N := by
      by_contra h0; have : N = 0 := Nat.eq_zero_of_not_pos h0; subst this
      linarith [div_pos one_pos hR_pos]
    have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hinv_lt : (1 : ℝ) / (N : ℝ) < R := by
      rw [div_lt_iff₀ hN_real]
      have h1 : 1 / R * R < (N : ℝ) * R := mul_lt_mul_of_pos_right hN hR_pos
      rw [div_mul_cancel₀ _ (ne_of_gt hR_pos)] at h1; linarith
    let pt : ℕ → unitInterval := fun k =>
      ⟨min 1 (max 0 ((k : ℝ) / (N : ℝ))), ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩
    have hpt_eq : ∀ k ≤ N, ((pt k : unitInterval) : ℝ) = (k : ℝ) / (N : ℝ) := by
      intro k hk
      show min 1 (max 0 ((k : ℝ) / (N : ℝ))) = (k : ℝ) / (N : ℝ)
      rw [max_eq_right (div_nonneg (Nat.cast_nonneg k) (le_of_lt hN_real)),
        min_eq_right ((div_le_one hN_real).mpr (Nat.cast_le.mpr hk))]
    let seg : unitInterval → unitInterval := fun u =>
      ⟨(1 - (u : ℝ)) * (s₀ : ℝ) + (u : ℝ) * (s : ℝ),
        by nlinarith [u.2.1, u.2.2, s₀.2.1, s₀.2.2, s.2.1, s.2.2],
        by nlinarith [u.2.1, u.2.2, s₀.2.1, s₀.2.2, s.2.1, s.2.2]⟩
    have hseg_cont : Continuous seg :=
      Continuous.subtype_mk
        (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const)) _
    have hs0_eq : seg 0 = s₀ := Subtype.ext (by show (1 - 0) * (s₀ : ℝ) + 0 * (s : ℝ) = _; ring)
    have hs1_eq : seg 1 = s := Subtype.ext (by show (1 - 1) * (s₀ : ℝ) + 1 * (s : ℝ) = _; ring)
    have hseg_dist : ∀ u : unitInterval, dist (seg u) s₀ < R := by
      intro u; rw [Subtype.dist_eq, Real.dist_eq]
      have heq : (seg u : ℝ) - (s₀ : ℝ) = (u : ℝ) * ((s : ℝ) - (s₀ : ℝ)) := by
        show (1 - (u : ℝ)) * (s₀ : ℝ) + (u : ℝ) * (s : ℝ) - (s₀ : ℝ) = _; ring
      rw [heq, abs_mul, abs_of_nonneg u.2.1]
      have hss : |(s : ℝ) - (s₀ : ℝ)| < R := by rwa [Subtype.dist_eq, Real.dist_eq] at hs
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) u.2.2) hss
    have hind : ∀ k ≤ N, ∃ c : C(unitInterval, UpperHalfPlane),
        (∀ u, proj Γ (c u) = H (seg u, pt k)) ∧ c 0 = gs s₀ (pt k) ∧ c 1 = gs s (pt k) := by
      intro k; induction k with
      | zero =>
        intro _
        have hpt0 : pt 0 = 0 := Subtype.ext (by simpa using hpt_eq 0 (Nat.zero_le N))
        refine ⟨⟨fun u => base (seg u), base.continuous.comp hseg_cont⟩, ?_, ?_, ?_⟩
        · intro u; show proj Γ (base (seg u)) = _
          have hbp : proj Γ (base (seg u)) = H (seg u, 0) := hbase_p (seg u)
          rw [hpt0, hbp]
        · show base (seg 0) = gs s₀ (pt 0); rw [hs0_eq, hpt0, hgs_0]
        · show base (seg 1) = gs s (pt 0); rw [hs1_eq, hpt0, hgs_0]
      | succ m ih =>
        intro hm
        obtain ⟨c_m, hcm_p, hcm_0, hcm_1⟩ := ih (Nat.le_of_succ_le hm)
        have hmemF := hF (Set.mem_univ (pt m))
        simp only [Set.mem_iUnion, exists_prop] at hmemF
        obtain ⟨tc, htcF, htc_ball⟩ := hmemF
        rw [Metric.mem_ball] at htc_ball
        have hR_le : R ≤ rt tc / 2 := Finset.inf'_le _ htcF
        let interp : unitInterval → unitInterval := fun v =>
          ⟨(1 - (v : ℝ)) * (pt m : ℝ) + (v : ℝ) * (pt (m + 1) : ℝ),
            by nlinarith [v.2.1, v.2.2, (pt m).2.1, (pt m).2.2, (pt (m + 1)).2.1, (pt (m + 1)).2.2],
            by nlinarith [v.2.1, v.2.2, (pt m).2.1, (pt m).2.2, (pt (m + 1)).2.1, (pt (m + 1)).2.2]⟩
        have hinterp_cont : Continuous interp :=
          Continuous.subtype_mk
            (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
              (continuous_subtype_val.mul continuous_const)) _
        have hi0 : interp 0 = pt m := Subtype.ext (by show (1 - 0) * (pt m : ℝ) + 0 * _ = _; ring)
        have hi1 : interp 1 = pt (m + 1) :=
          Subtype.ext (by show (1 - 1) * _ + 1 * (pt (m + 1) : ℝ) = _; ring)
        have hbox : ∀ p : unitInterval × unitInterval,
            H (seg p.1, interp p.2) ∈ proj Γ '' Ut tc := by
          intro p; apply hrt_map tc (seg p.1) (interp p.2)
          · exact lt_of_lt_of_le (hseg_dist p.1) (by linarith [hrt_pos tc])
          · have hd1 : dist (interp p.2) (pt m) < rt tc / 2 := by
              rw [Subtype.dist_eq, Real.dist_eq]
              have heq : (interp p.2 : ℝ) - (pt m : ℝ) =
                  (p.2 : ℝ) * ((pt (m + 1) : ℝ) - (pt m : ℝ)) := by
                show (1 - (p.2 : ℝ)) * (pt m : ℝ) + (p.2 : ℝ) * (pt (m + 1) : ℝ) - (pt m : ℝ) = _
                ring
              rw [heq, abs_mul, abs_of_nonneg p.2.2.1,
                hpt_eq (m + 1) hm, hpt_eq m (Nat.le_of_succ_le hm)]
              have hsub : ((m + 1 : ℕ) : ℝ) / (N : ℝ) - (m : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
                push_cast; ring
              rw [hsub, abs_of_pos (div_pos one_pos hN_real)]
              exact lt_of_le_of_lt
                (mul_le_of_le_one_left (le_of_lt (div_pos one_pos hN_real)) p.2.2.2)
                (lt_of_lt_of_le hinv_lt hR_le)
            exact lt_of_le_of_lt (dist_triangle _ (pt m) tc) (by linarith)
        let Hbox : C(unitInterval × unitInterval, HyperbolicSurface Γ) :=
          ⟨fun p => H (seg p.1, interp p.2),
            H.continuous.comp
              ((hseg_cont.comp continuous_fst).prodMk (hinterp_cont.comp continuous_snd))⟩
        have hbox00 : proj Γ (gs s₀ (pt m)) = Hbox (0, 0) := by
          show proj Γ (gs s₀ (pt m)) = H (seg 0, interp 0); rw [hs0_eq, hi0, hgs_p]
        obtain ⟨L, hL_p, hL_00⟩ :=
          local_lift (Ut tc) (hUt_open tc) (hUt_disj tc) Hbox hbox (0, 0) (gs s₀ (pt m)) hbox00
        have hL_bot : (⟨fun u => L (u, 0),
            L.continuous.comp (continuous_id.prodMk continuous_const)⟩ :
            C(unitInterval, UpperHalfPlane)) = c_m := by
          apply lift_unique_of_connected hΓ _ _ _ (by show L (0, 0) = c_m 0; rw [hL_00, hcm_0])
          intro u
          show proj Γ (L (u, 0)) = proj Γ (c_m u)
          have hp : proj Γ (L (u, 0)) = H (seg u, interp 0) := hL_p (u, 0)
          rw [hp, hi0, hcm_p u]
        have hL_left : (⟨fun v => L (0, v),
            L.continuous.comp (continuous_const.prodMk continuous_id)⟩ :
            C(unitInterval, UpperHalfPlane)) =
            ⟨fun v => gs s₀ (interp v), (gs s₀).continuous.comp hinterp_cont⟩ := by
          apply lift_unique_of_connected hΓ _ _ _
            (by show L (0, 0) = gs s₀ (interp 0); rw [hL_00, hi0])
          intro v
          show proj Γ (L (0, v)) = proj Γ (gs s₀ (interp v))
          have hp : proj Γ (L (0, v)) = H (seg 0, interp v) := hL_p (0, v)
          rw [hp, hs0_eq, hgs_p]
        have hL_right : (⟨fun v => L (1, v),
            L.continuous.comp (continuous_const.prodMk continuous_id)⟩ :
            C(unitInterval, UpperHalfPlane)) =
            ⟨fun v => gs s (interp v), (gs s).continuous.comp hinterp_cont⟩ := by
          apply lift_unique_of_connected hΓ _ _ _ (by
            show L (1, 0) = gs s (interp 0)
            have h10 : L (1, 0) = c_m 1 := congrFun (congrArg DFunLike.coe hL_bot) 1
            rw [h10, hcm_1, hi0])
          intro v
          show proj Γ (L (1, v)) = proj Γ (gs s (interp v))
          have hp : proj Γ (L (1, v)) = H (seg 1, interp v) := hL_p (1, v)
          rw [hp, hs1_eq, hgs_p]
        refine ⟨⟨fun u => L (u, 1),
            L.continuous.comp (continuous_id.prodMk continuous_const)⟩, ?_, ?_, ?_⟩
        · intro u; show proj Γ (L (u, 1)) = _
          have hp : proj Γ (L (u, 1)) = H (seg u, interp 1) := hL_p (u, 1)
          rw [hp, hi1]
        · show L (0, 1) = gs s₀ (pt (m + 1))
          have := congrFun (congrArg DFunLike.coe hL_left) 1; simpa [hi1] using this
        · show L (1, 1) = gs s (pt (m + 1))
          have := congrFun (congrArg DFunLike.coe hL_right) 1; simpa [hi1] using this
    obtain ⟨cN, hcN_p, hcN_0, hcN_1⟩ := hind N (le_refl N)
    have hptN : pt N = 1 :=
      Subtype.ext (by rw [hpt_eq N (le_refl N), div_self (ne_of_gt hN_real)]; rfl)
    -- Compare cN with u ↦ (cs s₀) • base (seg u)!
    let cN' : C(unitInterval, UpperHalfPlane) :=
      ⟨fun u => (cs s₀).1.1 (base (seg u)),
        (continuous_psl_act (cs s₀).1).comp (base.continuous.comp hseg_cont)⟩
    have hcN_eq : cN = cN' := by
      apply lift_unique_of_connected hΓ cN cN'
      · intro u; show proj Γ (cN u) = proj Γ ((cs s₀).1.1 (base (seg u)))
        have hbp : proj Γ (base (seg u)) = H (seg u, 0) := hbase_p (seg u)
        rw [hcN_p u, hptN, hloop (seg u), proj_smul, hbp]
      · show cN 0 = (cs s₀).1.1 (base (seg 0))
        rw [hcN_0, hptN, hs0_eq, hcs_eq s₀]
    have h1eq : cN 1 = cN' 1 := congrFun (congrArg DFunLike.coe hcN_eq) 1
    change cN 1 = (cs s₀).1.1 (base (seg 1)) at h1eq
    rw [hcN_1, hptN, hs1_eq, ← hcs_eq s] at h1eq
    -- (cs s) • base s = (cs s₀) • base s → cs s = cs s₀ by free action!
    by_contra hne
    have hmul : ((cs s₀)⁻¹ * cs s).1.1 (base s) = base s := by
      change (cs s₀)⁻¹.1.1 ((cs s).1.1 (base s)) = base s
      rw [h1eq]; change ((cs s₀)⁻¹ * cs s₀).1.1 (base s) = base s; simp
    obtain ⟨U, _, hmemU, hdisj⟩ := hΓ.1 (base s)
    have hne1 : (cs s₀)⁻¹ * cs s ≠ 1 := by
      intro h1; apply hne
      calc cs s = cs s₀ * ((cs s₀)⁻¹ * cs s) := by group
        _ = cs s₀ * 1 := by rw [h1]
        _ = cs s₀ := mul_one _
    exact Set.disjoint_iff.mp (hdisj _ hne1) ⟨⟨base s, hmemU, hmul⟩, hmemU⟩
  -- Connectedness of unitInterval: cs s = cs 0 for all s
  have hconst : ∀ s : unitInterval, cs s = cs 0 := by
    let S : Set unitInterval := {s | cs s = cs 0}
    have hS_open : IsOpen S := by
      rw [isOpen_iff_mem_nhds]; intro s₀ hs₀
      filter_upwards [hloc s₀] with s hs; exact hs.trans hs₀
    have hS_cl : IsClosed S := by
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro s₀ hs₀
      filter_upwards [hloc s₀] with s hs; intro hm; exact hs₀ (hs.symm.trans hm)
    have hS_univ : S = Set.univ := IsClopen.eq_univ ⟨hS_cl, hS_open⟩ ⟨0, rfl⟩
    intro s
    have hs : s ∈ S := by rw [hS_univ]; trivial
    exact hs
  refine ⟨base, cs 0, hbase_p, hbase_0, ?_⟩
  intro s g hgp hg0
  have hgeq : g = gs s := lift_unique_of_connected hΓ g (gs s)
    (fun t => (hgp t).trans (hgs_p s t).symm) (hg0.trans (hgs_0 s).symm)
  rw [hgeq, ← hcs_eq s, hconst s]

-- Periodic lift of a continuous closed curve γ : C(S1, X)
lemma periodic_lift (hΓ : IsFuchsianFree Γ) (γ : C(S1, HyperbolicSurface Γ))
    (z₀ : UpperHalfPlane) (hz₀ : proj Γ z₀ = γ 0) :
    ∃ (g : C(ℝ, UpperHalfPlane)) (c : Γ),
      (∀ t : ℝ, proj Γ (g t) = γ (t : S1)) ∧
      (∀ t : ℝ, g (t + 1) = c.1.1 (g t)) ∧
      g 0 = z₀ := by
  let f : C(unitInterval, HyperbolicSurface Γ) :=
    ⟨fun t => γ ((t : ℝ) : S1),
      γ.continuous.comp ((QuotientAddGroup.continuous_mk).comp continuous_subtype_val)⟩
  obtain ⟨g₀, hg₀p, hg₀0⟩ := path_lift hΓ f z₀ (by simpa [f] using hz₀)
  have h1proj : proj Γ (g₀ 1) = proj Γ z₀ := by
    rw [hg₀p 1, hz₀]
    change γ ((1 : ℝ) : S1) = γ ((0 : ℝ) : S1)
    congr 1
    rw [QuotientAddGroup.eq]
    refine ⟨-1, by norm_num⟩
  obtain ⟨c, hc⟩ := proj_eq_iff.mp h1proj
  let gfun : ℝ → UpperHalfPlane := fun t =>
    (c ^ ⌊t⌋).1.1 (g₀ ⟨Int.fract t, Int.fract_nonneg t, le_of_lt (Int.fract_lt_one t)⟩)
  have hperiod : ∀ t : ℝ, gfun (t + 1) = c.1.1 (gfun t) := by
    intro t; dsimp [gfun]
    have hfl : ⌊t + 1⌋ = ⌊t⌋ + 1 := Int.floor_add_one t
    have hsub : (⟨Int.fract (t + 1), Int.fract_nonneg (t + 1),
        le_of_lt (Int.fract_lt_one (t + 1))⟩ : unitInterval) =
        ⟨Int.fract t, Int.fract_nonneg t, le_of_lt (Int.fract_lt_one t)⟩ :=
      Subtype.ext (Int.fract_add_one t)
    rw [hsub, hfl]
    change (c ^ (⌊t⌋ + 1)).1.1 _ = (c * c ^ ⌊t⌋).1.1 _
    rw [zpow_add_one, Commute.zpow_left (Commute.refl c) ⌊t⌋]
  have hproj : ∀ t : ℝ, proj Γ (gfun t) = γ (t : S1) := by
    intro t
    change proj Γ ((c ^ ⌊t⌋).1.1 (g₀ ⟨Int.fract t, Int.fract_nonneg t,
        le_of_lt (Int.fract_lt_one t)⟩)) = γ (t : S1)
    rw [proj_smul, hg₀p]
    change γ ((Int.fract t : ℝ) : S1) = γ (t : S1)
    congr 1
    rw [QuotientAddGroup.eq, Int.fract]
    refine ⟨⌊t⌋, ?_⟩
    simp [sub_eq_add_neg]
  have hgfun_0 : gfun 0 = z₀ := by
    dsimp [gfun]
    have h0 : (⟨Int.fract (0 : ℝ), Int.fract_nonneg 0,
        le_of_lt (Int.fract_lt_one 0)⟩ : unitInterval) = 0 :=
      Subtype.ext Int.fract_zero
    rw [h0, Int.floor_zero, zpow_zero]
    exact hg₀0
  have hgfun_cont : Continuous gfun := by
    rw [continuous_iff_continuousAt]
    intro t₀
    set m := ⌊t₀⌋
    let piece : ℤ → C(ℝ, UpperHalfPlane) := fun k =>
      ⟨fun t => (c ^ k).1.1 (g₀ ⟨min 1 (max 0 (t - (k : ℝ))),
        ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩),
        (continuous_psl_act (c ^ k).1).comp (g₀.continuous.comp
          (Continuous.subtype_mk (continuous_const.min (continuous_const.max
            (continuous_id.sub continuous_const))) _))⟩
    have hpiece_eq : ∀ k : ℤ, Set.EqOn gfun (piece k) (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := by
      intro k t ⟨ht1, ht2⟩
      rcases lt_or_eq_of_le ht2 with hlt | heq
      · have hfl : ⌊t⌋ = k := Int.floor_eq_iff.mpr ⟨ht1, hlt⟩
        dsimp [gfun, piece]
        have hsub : (⟨Int.fract t, Int.fract_nonneg t,
            le_of_lt (Int.fract_lt_one t)⟩ : unitInterval) =
            ⟨min 1 (max 0 (t - (k : ℝ))),
              ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩ := by
          apply Subtype.ext
          show Int.fract t = min 1 (max 0 (t - (k : ℝ)))
          rw [Int.fract, hfl, max_eq_right (by linarith), min_eq_right (by linarith)]
        rw [hsub, hfl]
      · subst heq
        dsimp [gfun, piece]
        have hfl : ⌊(k : ℝ) + 1⌋ = k + 1 := by
          rw [show (k : ℝ) + 1 = ((k + 1 : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast]
        have hsub0 : (⟨Int.fract ((k : ℝ) + 1), Int.fract_nonneg _,
            le_of_lt (Int.fract_lt_one _)⟩ : unitInterval) = 0 := by
          apply Subtype.ext
          show Int.fract ((k : ℝ) + 1) = 0
          rw [show (k : ℝ) + 1 = ((k + 1 : ℤ) : ℝ) by push_cast; ring, Int.fract_intCast]
        have hsub1 : (⟨min 1 (max 0 ((k : ℝ) + 1 - (k : ℝ))),
            ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩ : unitInterval) = 1 :=
          Subtype.ext (by norm_num)
        rw [hsub0, hsub1, hfl, hg₀0, ← hc]
        change (c ^ (k + 1)).1.1 z₀ = (c ^ k * c).1.1 z₀
        rw [zpow_add_one]
    have hcontOn : ContinuousOn gfun
        (Set.Icc ((m : ℝ) - 1) (m : ℝ) ∪ Set.Icc (m : ℝ) ((m : ℝ) + 1)) := by
      apply ContinuousOn.union_of_isClosed _ _ isClosed_Icc isClosed_Icc
      · refine (piece (m - 1)).continuous.continuousOn.congr ?_
        intro t ht
        have ht' : t ∈ Set.Icc (((m - 1 : ℤ) : ℝ)) (((m - 1 : ℤ) : ℝ) + 1) := by
          push_cast; exact ⟨ht.1, by linarith [ht.2]⟩
        exact hpiece_eq (m - 1) ht'
      · exact (piece m).continuous.continuousOn.congr (hpiece_eq m)
    have hnhds : Set.Icc ((m : ℝ) - 1) (m : ℝ) ∪ Set.Icc (m : ℝ) ((m : ℝ) + 1) ∈ nhds t₀ := by
      have hm_le : (m : ℝ) ≤ t₀ := Int.floor_le t₀
      have hm_lt : t₀ < (m : ℝ) + 1 := Int.lt_floor_add_one t₀
      apply Filter.mem_of_superset (Ioo_mem_nhds (a := (m : ℝ) - 1) (b := (m : ℝ) + 1)
        (by linarith) hm_lt)
      intro t ⟨h1, h2⟩
      rcases le_total t (m : ℝ) with hle | hge
      · left; exact ⟨le_of_lt h1, hle⟩
      · right; exact ⟨hge, le_of_lt h2⟩
    exact hcontOn.continuousAt hnhds
  exact ⟨⟨gfun, hgfun_cont⟩, c, hproj, hperiod, hgfun_0⟩

-- Deck transformation anti-homomorphism from FundamentalGroup to Γ!
lemma deck_exists (hΓ : IsFuchsianFree Γ) (p₀ : UpperHalfPlane)
    (α : FundamentalGroup (HyperbolicSurface Γ) (proj Γ p₀)) :
    ∃! c : Γ, ∀ l : Path (proj Γ p₀) (proj Γ p₀),
      (Quotient.mk'' l : FundamentalGroup (HyperbolicSurface Γ) (proj Γ p₀)) = α →
      ∀ g : C(unitInterval, UpperHalfPlane),
        (∀ t, proj Γ (g t) = l t) → g 0 = p₀ → g 1 = c.1.1 p₀ := by
  obtain ⟨l₀, hl₀⟩ := Quotient.exists_rep α
  obtain ⟨g₀, hg₀p, hg₀0⟩ := path_lift hΓ ⟨l₀, l₀.continuous⟩ p₀ (l₀.source.symm)
  have h1p : proj Γ (g₀ 1) = proj Γ p₀ := (hg₀p 1).trans l₀.target
  obtain ⟨c, hc⟩ := proj_eq_iff.mp h1p
  refine ⟨c, ?_, ?_⟩
  · intro l hl g hgp hg0
    have hhom : Path.Homotopic l₀ l := Quotient.exact (hl₀.trans hl.symm)
    obtain ⟨H⟩ := hhom
    let Hmap : C(unitInterval × unitInterval, HyperbolicSurface Γ) := ⟨H, H.continuous⟩
    obtain ⟨base, c', hbase_p, hbase_0, hc'⟩ :=
      homotopy_deck_invariant hΓ Hmap (fun s => (H.prop' s 1 (Or.inr rfl)).trans
        ((l₀.target.trans l₀.source.symm).trans (H.prop' s 0 (Or.inl rfl)).symm)) p₀
        (l₀.source.symm.trans (H.prop' 0 0 (Or.inl rfl)).symm)
    have hbase_const : base = ⟨fun _ => p₀, continuous_const⟩ := by
      apply lift_unique_of_connected hΓ base ⟨fun _ => p₀, continuous_const⟩
      · intro s; exact (hbase_p s).trans ((H.prop' s 0 (Or.inl rfl)).trans l₀.source)
      · exact hbase_0
    have hbase_val : ∀ s, base s = p₀ := fun s => congrFun (congrArg DFunLike.coe hbase_const) s
    have h0eq : g₀ 1 = c'.1.1 p₀ := by
      have := hc' 0 g₀ (fun t => (hg₀p t).trans (H.map_zero_left t).symm)
        (hg₀0.trans (hbase_val 0).symm)
      rwa [hbase_val 0] at this
    have h1eq : g 1 = c'.1.1 p₀ := by
      have := hc' 1 g (fun t => (hgp t).trans (H.map_one_left t).symm)
        (hg0.trans (hbase_val 1).symm)
      rwa [hbase_val 1] at this
    rw [h1eq, ← h0eq, hc]
  · intro c' hc'
    have h1 := hc' l₀ hl₀ g₀ hg₀p hg₀0
    rw [← hc] at h1
    by_contra hne
    have hmul : (c⁻¹ * c').1.1 p₀ = p₀ := by
      change c⁻¹.1.1 (c'.1.1 p₀) = p₀; rw [← h1]; change (c⁻¹ * c).1.1 p₀ = p₀; simp
    obtain ⟨U, _, hpU, hdisj⟩ := hΓ.1 p₀
    have hne1 : c⁻¹ * c' ≠ 1 := by
      intro h0; apply hne
      calc c' = c * (c⁻¹ * c') := by group
        _ = c * 1 := by rw [h0]
        _ = c := mul_one _
    exact Set.disjoint_iff.mp (hdisj _ hne1) ⟨⟨p₀, hpU, hmul⟩, hpU⟩

noncomputable def deck (hΓ : IsFuchsianFree Γ) (p₀ : UpperHalfPlane)
    (α : FundamentalGroup (HyperbolicSurface Γ) (proj Γ p₀)) : Γ :=
  Classical.choose (deck_exists hΓ p₀ α)

lemma deck_spec (hΓ : IsFuchsianFree Γ) (p₀ : UpperHalfPlane)
    (α : FundamentalGroup (HyperbolicSurface Γ) (proj Γ p₀))
    (l : Path (proj Γ p₀) (proj Γ p₀))
    (hl : (Quotient.mk'' l : FundamentalGroup (HyperbolicSurface Γ) (proj Γ p₀)) = α)
    (g : C(unitInterval, UpperHalfPlane)) (hgp : ∀ t, proj Γ (g t) = l t) (hg0 : g 0 = p₀) :
    g 1 = (deck hΓ p₀ α).1.1 p₀ :=
  (Classical.choose_spec (deck_exists hΓ p₀ α)).1 l hl g hgp hg0

lemma deck_mul (hΓ : IsFuchsianFree Γ) (p₀ : UpperHalfPlane)
    (α β : FundamentalGroup (HyperbolicSurface Γ) (proj Γ p₀)) :
    deck hΓ p₀ (α * β) = deck hΓ p₀ β * deck hΓ p₀ α := by
  obtain ⟨l₁, hl₁⟩ := Quotient.exists_rep α
  obtain ⟨l₂, hl₂⟩ := Quotient.exists_rep β
  have hmul : (Quotient.mk'' (l₂.trans l₁) : FundamentalGroup (HyperbolicSurface Γ) (proj Γ p₀)) =
      α * β := by rw [← hl₁, ← hl₂]; rfl
  obtain ⟨g₁, hg₁p, hg₁0⟩ := path_lift hΓ ⟨l₁, l₁.continuous⟩ p₀ l₁.source.symm
  obtain ⟨g₂, hg₂p, hg₂0⟩ := path_lift hΓ ⟨l₂, l₂.continuous⟩ p₀ l₂.source.symm
  have hg₁1 : g₁ 1 = (deck hΓ p₀ α).1.1 p₀ := deck_spec hΓ p₀ α l₁ hl₁ g₁ hg₁p hg₁0
  have hg₂1 : g₂ 1 = (deck hΓ p₀ β).1.1 p₀ := deck_spec hΓ p₀ β l₂ hl₂ g₂ hg₂p hg₂0
  -- Glue g₂ on [0, 1/2] with (deck β) • g₁ on [1/2, 1]
  let p1 : C(unitInterval, UpperHalfPlane) :=
    ⟨fun t => g₂ ⟨min 1 (max 0 (2 * (t : ℝ))),
        ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩,
      g₂.continuous.comp (Continuous.subtype_mk (continuous_const.min (continuous_const.max
        (continuous_const.mul continuous_subtype_val))) _)⟩
  let p2 : C(unitInterval, UpperHalfPlane) :=
    ⟨fun t => (deck hΓ p₀ β).1.1 (g₁ ⟨min 1 (max 0 (2 * (t : ℝ) - 1)),
        ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩),
      (continuous_psl_act (deck hΓ p₀ β).1).comp (g₁.continuous.comp
        (Continuous.subtype_mk (continuous_const.min (continuous_const.max
          ((continuous_const.mul continuous_subtype_val).sub continuous_const))) _))⟩
  let gfun : unitInterval → UpperHalfPlane := fun t => if (t : ℝ) ≤ 1 / 2 then p1 t else p2 t
  have hg_cont : Continuous gfun := by
    let A : Set unitInterval := {t | (t : ℝ) ≤ 1 / 2}
    let B : Set unitInterval := {t | 1 / 2 ≤ (t : ℝ)}
    have hA : IsClosed A := isClosed_le continuous_subtype_val continuous_const
    have hB : IsClosed B := isClosed_le continuous_const continuous_subtype_val
    have hAB : A ∪ B = Set.univ := by ext t; simp [A, B, le_total]
    rw [← continuousOn_univ, ← hAB]
    apply ContinuousOn.union_of_isClosed _ _ hA hB
    · exact p1.continuous.continuousOn.congr (fun t ht => by
        dsimp [gfun]; have ht' : (t : ℝ) ≤ 1 / 2 := ht; rw [if_pos ht'])
    · refine p2.continuous.continuousOn.congr ?_
      intro t ht; dsimp [gfun]
      by_cases hle : (t : ℝ) ≤ 1 / 2
      · rw [if_pos hle]
        have hhalf : (t : ℝ) = 1 / 2 := le_antisymm hle ht
        dsimp [p1, p2]
        have h1 : (⟨min 1 (max 0 (2 * (t : ℝ))),
            ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩ : unitInterval) = 1 :=
          Subtype.ext (by show min 1 (max 0 (2 * (t : ℝ))) = 1; rw [hhalf]; norm_num)
        have h0 : (⟨min 1 (max 0 (2 * (t : ℝ) - 1)),
            ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩ : unitInterval) = 0 :=
          Subtype.ext (by show min 1 (max 0 (2 * (t : ℝ) - 1)) = 0; rw [hhalf]; norm_num)
        rw [h1, h0, hg₂1, hg₁0]
      · rw [if_neg hle]
  let g : C(unitInterval, UpperHalfPlane) := ⟨gfun, hg_cont⟩
  have hgp : ∀ t, proj Γ (g t) = (l₂.trans l₁) t := by
    intro t; dsimp [g, gfun]; rw [Path.trans_apply]
    split_ifs with h
    · dsimp [p1]
      have harg : (⟨min 1 (max 0 (2 * (t : ℝ))),
          ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩ : unitInterval) =
          ⟨2 * (t : ℝ), ⟨by linarith [t.2.1], by linarith⟩⟩ :=
        Subtype.ext (by
          show min 1 (max 0 (2 * (t : ℝ))) = 2 * (t : ℝ)
          rw [max_eq_right (by linarith [t.2.1]), min_eq_right (by linarith)])
      rw [harg]; exact hg₂p _
    · dsimp [p2]; rw [proj_smul]
      have harg : (⟨min 1 (max 0 (2 * (t : ℝ) - 1)),
          ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩ : unitInterval) =
          ⟨2 * (t : ℝ) - 1, ⟨by linarith, by linarith [t.2.2]⟩⟩ :=
        Subtype.ext (by
          show min 1 (max 0 (2 * (t : ℝ) - 1)) = 2 * (t : ℝ) - 1
          rw [max_eq_right (by linarith), min_eq_right (by linarith [t.2.2])])
      rw [harg]; exact hg₁p _
  have hg0 : g 0 = p₀ := by
    dsimp [g, gfun]; rw [if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    dsimp [p1]
    have h0 : (⟨min 1 (max 0 (2 * (0 : ℝ))),
        ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩ : unitInterval) = 0 :=
      Subtype.ext (by norm_num)
    rw [h0, hg₂0]
  have hg1_a : g 1 = (deck hΓ p₀ (α * β)).1.1 p₀ :=
    deck_spec hΓ p₀ (α * β) (l₂.trans l₁) hmul g hgp hg0
  have hg1_b : g 1 = (deck hΓ p₀ β * deck hΓ p₀ α).1.1 p₀ := by
    dsimp [g, gfun]; rw [if_neg (by norm_num : ¬(1 : ℝ) ≤ 1 / 2)]
    dsimp [p2]
    have h1 : (⟨min 1 (max 0 (2 * (1 : ℝ) - 1)),
        ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩ : unitInterval) = 1 :=
      Subtype.ext (by norm_num)
    rw [h1, hg₁1]
  rw [hg1_b] at hg1_a
  by_contra hne
  have hmul' : ((deck hΓ p₀ (α * β))⁻¹ * (deck hΓ p₀ β * deck hΓ p₀ α)).1.1 p₀ = p₀ := by
    change (deck hΓ p₀ (α * β))⁻¹.1.1 ((deck hΓ p₀ β * deck hΓ p₀ α).1.1 p₀) = p₀
    rw [hg1_a]; change ((deck hΓ p₀ (α * β))⁻¹ * deck hΓ p₀ (α * β)).1.1 p₀ = p₀; simp
  obtain ⟨U, _, hpU, hdisj⟩ := hΓ.1 p₀
  have hne1 : (deck hΓ p₀ (α * β))⁻¹ * (deck hΓ p₀ β * deck hΓ p₀ α) ≠ 1 := by
    intro h0; apply hne
    calc deck hΓ p₀ (α * β) = deck hΓ p₀ (α * β) * 1 := (mul_one _).symm
      _ = deck hΓ p₀ (α * β) *
            ((deck hΓ p₀ (α * β))⁻¹ * (deck hΓ p₀ β * deck hΓ p₀ α)) := by rw [h0]
      _ = deck hΓ p₀ β * deck hΓ p₀ α := by group
  exact Set.disjoint_iff.mp (hdisj _ hne1) ⟨⟨p₀, hpU, hmul'⟩, hpU⟩

lemma deck_one (hΓ : IsFuchsianFree Γ) (p₀ : UpperHalfPlane) :
    deck hΓ p₀ 1 = 1 := by
  have h := deck_mul hΓ p₀ 1 1
  rw [mul_one] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

lemma deck_pow (hΓ : IsFuchsianFree Γ) (p₀ : UpperHalfPlane)
    (α : FundamentalGroup (HyperbolicSurface Γ) (proj Γ p₀)) (n : ℕ) :
    deck hΓ p₀ (α ^ n) = (deck hΓ p₀ α) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, deck_one]
  | succ k ih =>
    rw [pow_succ, deck_mul, ih, pow_succ']

-- Free homotopy preserves periodic-lift deck element!
lemma free_homotopy_periodic_lift (hΓ : IsFuchsianFree Γ)
    {γ₁ γ₂ : C(S1, HyperbolicSurface Γ)} (hfh : FreelyHomotopic γ₁ γ₂)
    (g₁ : C(ℝ, UpperHalfPlane)) (c : Γ)
    (hg₁p : ∀ t : ℝ, proj Γ (g₁ t) = γ₁ (t : S1))
    (hg₁eq : ∀ t : ℝ, g₁ (t + 1) = c.1.1 (g₁ t)) :
    ∃ g₂ : C(ℝ, UpperHalfPlane),
      (∀ t : ℝ, proj Γ (g₂ t) = γ₂ (t : S1)) ∧ (∀ t : ℝ, g₂ (t + 1) = c.1.1 (g₂ t)) := by
  obtain ⟨H, hH0, hH1⟩ := hfh
  let Hsq : C(unitInterval × unitInterval, HyperbolicSurface Γ) :=
    ⟨fun p => H (p.1, ((p.2 : ℝ) : S1)),
      H.continuous.comp (continuous_fst.prodMk
        (QuotientAddGroup.continuous_mk.comp (continuous_subtype_val.comp continuous_snd)))⟩
  have hloop : ∀ s : unitInterval, Hsq (s, 1) = Hsq (s, 0) := by
    intro s; change H (s, ((1 : ℝ) : S1)) = H (s, ((0 : ℝ) : S1))
    congr 2; rw [QuotientAddGroup.eq]; exact ⟨-1, by norm_num⟩
  have hz0 : proj Γ (g₁ 0) = Hsq (0, 0) := (hg₁p 0).trans (hH0 _).symm
  obtain ⟨base, c', hbase_p, hbase_0, hc'⟩ := homotopy_deck_invariant hΓ Hsq hloop (g₁ 0) hz0
  -- Identify c' = c using g₁ on [0, 1]
  have hc_eq : c' = c := by
    have h1 := hc' 0 ⟨fun t => g₁ (t : ℝ), g₁.continuous.comp continuous_subtype_val⟩
      (fun t => (hg₁p (t : ℝ)).trans (hH0 _).symm) hbase_0.symm
    change g₁ 1 = c'.1.1 (base 0) at h1
    rw [hbase_0] at h1
    have h2 : g₁ 1 = c.1.1 (g₁ 0) := by simpa using hg₁eq 0
    rw [h2] at h1
    by_contra hne
    have hmul : (c⁻¹ * c').1.1 (g₁ 0) = g₁ 0 := by
      change c⁻¹.1.1 (c'.1.1 (g₁ 0)) = g₁ 0; rw [← h1]
      change (c⁻¹ * c).1.1 (g₁ 0) = g₁ 0; simp
    obtain ⟨U, _, hzU, hdisj⟩ := hΓ.1 (g₁ 0)
    have hne1 : c⁻¹ * c' ≠ 1 := by
      intro h0; apply hne
      calc c' = c * (c⁻¹ * c') := by group
        _ = c * 1 := by rw [h0]
        _ = c := mul_one _
    exact Set.disjoint_iff.mp (hdisj _ hne1) ⟨⟨g₁ 0, hzU, hmul⟩, hzU⟩
  -- Build periodic lift of γ₂ starting at base 1!
  have hb1 : proj Γ (base 1) = γ₂ 0 := (hbase_p 1).trans (hH1 0)
  obtain ⟨g₂, c₂, hg₂p, hg₂eq, hg₂0⟩ := periodic_lift hΓ γ₂ (base 1) hb1
  have hc2_eq : c₂ = c := by
    have h1 := hc' 1 ⟨fun t => g₂ (t : ℝ), g₂.continuous.comp continuous_subtype_val⟩
      (fun t => (hg₂p (t : ℝ)).trans (hH1 _).symm) hg₂0
    change g₂ 1 = c'.1.1 (base 1) at h1
    have h2 : g₂ 1 = c₂.1.1 (base 1) := by simpa [hg₂0] using hg₂eq 0
    rw [h2, hc_eq] at h1
    by_contra hne
    have hmul : (c⁻¹ * c₂).1.1 (base 1) = base 1 := by
      change c⁻¹.1.1 (c₂.1.1 (base 1)) = base 1; rw [h1]
      change (c⁻¹ * c).1.1 (base 1) = base 1; simp
    obtain ⟨U, _, hzU, hdisj⟩ := hΓ.1 (base 1)
    have hne1 : c⁻¹ * c₂ ≠ 1 := by
      intro h0; apply hne
      calc c₂ = c * (c⁻¹ * c₂) := by group
        _ = c * 1 := by rw [h0]
        _ = c := mul_one _
    exact Set.disjoint_iff.mp (hdisj _ hne1) ⟨⟨base 1, hzU, hmul⟩, hzU⟩
  exact ⟨g₂, hg₂p, by rwa [hc2_eq] at hg₂eq⟩

-- RepresentsLoop α γ implies γ has a periodic lift with deck element = deck α!
lemma representsLoop_periodic_lift (hΓ : IsFuchsianFree Γ) (p₀ : UpperHalfPlane)
    (α : FundamentalGroup (HyperbolicSurface Γ) (proj Γ p₀))
    (γ : C(S1, HyperbolicSurface Γ)) (hrep : RepresentsLoop α γ) :
    ∃ g : C(ℝ, UpperHalfPlane),
      (∀ t : ℝ, proj Γ (g t) = γ (t : S1)) ∧
      (∀ t : ℝ, g (t + 1) = (deck hΓ p₀ α).1.1 (g t)) := by
  obtain ⟨l, γ₀, hl, hγ₀, hfh⟩ := hrep
  have hz0 : proj Γ p₀ = γ₀ 0 := by
    have h0 := hγ₀ 0
    change γ₀ ((0 : ℝ) : S1) = l 0 at h0
    rw [QuotientAddGroup.mk_zero, l.source] at h0
    exact h0.symm
  obtain ⟨g₀, c₀, hg₀p, hg₀eq, hg₀0⟩ := periodic_lift hΓ γ₀ p₀ hz0
  have hc0 : c₀ = deck hΓ p₀ α := by
    have h1 := deck_spec hΓ p₀ α l hl
      ⟨fun t => g₀ (t : ℝ), g₀.continuous.comp continuous_subtype_val⟩
      (fun t => (hg₀p (t : ℝ)).trans (hγ₀ t)) hg₀0
    change g₀ 1 = (deck hΓ p₀ α).1.1 p₀ at h1
    have h2 : g₀ 1 = c₀.1.1 p₀ := by simpa [hg₀0] using hg₀eq 0
    rw [h2] at h1
    by_contra hne
    have hmul : ((deck hΓ p₀ α)⁻¹ * c₀).1.1 p₀ = p₀ := by
      change (deck hΓ p₀ α)⁻¹.1.1 (c₀.1.1 p₀) = p₀; rw [h1]
      change ((deck hΓ p₀ α)⁻¹ * deck hΓ p₀ α).1.1 p₀ = p₀; simp
    obtain ⟨U, _, hzU, hdisj⟩ := hΓ.1 p₀
    have hne1 : (deck hΓ p₀ α)⁻¹ * c₀ ≠ 1 := by
      intro h0; apply hne
      calc c₀ = deck hΓ p₀ α * ((deck hΓ p₀ α)⁻¹ * c₀) := by group
        _ = deck hΓ p₀ α * 1 := by rw [h0]
        _ = deck hΓ p₀ α := mul_one _
    exact Set.disjoint_iff.mp (hdisj _ hne1) ⟨⟨p₀, hzU, hmul⟩, hzU⟩
  rw [hc0] at hg₀eq
  exact free_homotopy_periodic_lift hΓ hfh g₀ (deck hΓ p₀ α) hg₀p hg₀eq

end CoverLift

namespace CrossingMod

open OMA.S_mo_258189 UpperHalfPlane Matrix PSL2RGeom

-- Cayley transform on ℂ \ {-I} and on UpperHalfPlane
noncomputable def cayleyC (z : ℂ) : ℂ := (z - Complex.I) / (z + Complex.I)

noncomputable def cayley (z : UpperHalfPlane) : ℂ := cayleyC (z : ℂ)

lemma add_I_ne_zero_of_im_nonneg {z : ℂ} (hz : 0 ≤ z.im) : z + Complex.I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

lemma cayley_norm_lt_one (z : UpperHalfPlane) : ‖cayley z‖ < 1 := by
  unfold cayley cayleyC
  have hden : (z : ℂ) + Complex.I ≠ 0 := add_I_ne_zero_of_im_nonneg (le_of_lt z.im_pos)
  rw [norm_div, div_lt_one (norm_pos_iff.mpr hden)]
  have hsq : ‖(z : ℂ) - Complex.I‖ ^ 2 < ‖(z : ℂ) + Complex.I‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.I_re, Complex.I_im, sub_zero, add_zero]
    have hy : 0 < (z : ℂ).im := z.im_pos
    nlinarith
  nlinarith [norm_nonneg ((z : ℂ) - Complex.I), norm_nonneg ((z : ℂ) + Complex.I)]

lemma cayley_injective : Function.Injective cayley := by
  intro z w h
  apply UpperHalfPlane.ext
  unfold cayley cayleyC at h
  have hz : (z : ℂ) + Complex.I ≠ 0 := add_I_ne_zero_of_im_nonneg (le_of_lt z.im_pos)
  have hw : (w : ℂ) + Complex.I ≠ 0 := add_I_ne_zero_of_im_nonneg (le_of_lt w.im_pos)
  rw [div_eq_div_iff hz hw] at h
  have hdiff : 2 * Complex.I * ((w : ℂ) - (z : ℂ)) = 0 := by linear_combination -h
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left h2I)).symm

lemma continuous_cayley : Continuous cayley :=
  (continuous_induced_dom.sub continuous_const).div
    (continuous_induced_dom.add continuous_const)
    (fun z => add_I_ne_zero_of_im_nonneg (le_of_lt z.im_pos))

lemma cayleyC_real_norm (r : ℝ) : ‖cayleyC (r : ℂ)‖ = 1 := by
  unfold cayleyC
  have hden : (r : ℂ) + Complex.I ≠ 0 := add_I_ne_zero_of_im_nonneg (by simp)
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hden)]
  have hsq : ‖(r : ℂ) - Complex.I‖ ^ 2 = ‖(r : ℂ) + Complex.I‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp
  nlinarith [norm_nonneg ((r : ℂ) - Complex.I), norm_nonneg ((r : ℂ) + Complex.I)]

lemma cayleyC_real_im (r : ℝ) : (cayleyC (r : ℂ)).im = -2 * r / (r ^ 2 + 1) := by
  unfold cayleyC
  rw [Complex.div_im]
  have hns : Complex.normSq ((r : ℂ) + Complex.I) = r ^ 2 + 1 := by
    rw [Complex.normSq_apply]; simp [sq]
  rw [hns]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

-- Asymptotics of a dilPSL-equivariant curve u : C(ℝ, UpperHalfPlane)
lemma dil_equivariant_zpow (lam : ℝ) (hlam : 1 < lam) (u : C(ℝ, UpperHalfPlane))
    (hu : ∀ t : ℝ, u (t + 1) = (dilPSL lam (by linarith)).1 (u t)) :
    ∀ (k : ℤ) (t : ℝ), (u (t + (k : ℝ)) : ℂ) = (((lam ^ 2) ^ k : ℝ) : ℂ) * (u t : ℂ) := by
  have hlam_ne : lam ≠ 0 := by linarith
  have hstep : ∀ t : ℝ, (u (t + 1) : ℂ) = ((lam ^ 2 : ℝ) : ℂ) * (u t : ℂ) := by
    intro t; rw [hu t, dilPSL_apply]
  have hstep_neg : ∀ t : ℝ, (u (t - 1) : ℂ) = (((lam ^ 2)⁻¹ : ℝ) : ℂ) * (u t : ℂ) := by
    intro t
    have h1 := hstep (t - 1)
    rw [sub_add_cancel] at h1
    have hl2 : ((lam ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hlam_ne)
    rw [h1, Complex.ofReal_inv, ← mul_assoc, inv_mul_cancel₀ hl2, one_mul]
  intro k
  induction k using Int.induction_on with
  | zero => intro t; simp
  | succ n ih =>
    intro t
    have hsum : t + (((n : ℤ) + 1 : ℤ) : ℝ) = (t + ((n : ℤ) : ℝ)) + 1 := by push_cast; ring
    rw [hsum, hstep, ih t]
    rw [zpow_add_one₀ (pow_ne_zero 2 hlam_ne)]; push_cast; ring
  | pred n ih =>
    intro t
    rw [show t + ((-(n : ℤ) - 1 : ℤ) : ℝ) = (t + ((-(n : ℤ) : ℤ) : ℝ)) - 1 by push_cast; ring,
      hstep_neg, ih t]
    have hzp : (lam ^ 2) ^ (-(n : ℤ) - 1) = (lam ^ 2) ^ (-(n : ℤ)) * (lam ^ 2)⁻¹ :=
      zpow_sub_one₀ (pow_ne_zero 2 hlam_ne) (-(n : ℤ))
    rw [hzp]; push_cast; ring

lemma dil_equivariant_norm_bounds (lam : ℝ) (hlam : 1 < lam) (u : C(ℝ, UpperHalfPlane))
    (hu : ∀ t : ℝ, u (t + 1) = (dilPSL lam (by linarith)).1 (u t)) :
    ∃ c_lo c_hi : ℝ, 0 < c_lo ∧ ∀ t : ℝ,
      c_lo * (lam ^ 2) ^ ⌊t⌋ ≤ ‖(u t : ℂ)‖ ∧ ‖(u t : ℂ)‖ ≤ c_hi * (lam ^ 2) ^ ⌊t⌋ := by
  have hcont : Continuous (fun t : ℝ => ‖(u t : ℂ)‖) :=
    continuous_norm.comp (continuous_induced_dom.comp u.continuous)
  obtain ⟨t_min, _, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr zero_le_one) hcont.continuousOn
  obtain ⟨t_max, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr zero_le_one) hcont.continuousOn
  have hlo_pos : 0 < ‖(u t_min : ℂ)‖ := by
    rw [norm_pos_iff]; intro h0; have := congrArg Complex.im h0
    simp at this; linarith [(u t_min).im_pos]
  refine ⟨‖(u t_min : ℂ)‖, ‖(u t_max : ℂ)‖, hlo_pos, ?_⟩
  intro t
  have hdec : (u t : ℂ) = (((lam ^ 2) ^ ⌊t⌋ : ℝ) : ℂ) * (u (Int.fract t) : ℂ) := by
    have h1 := dil_equivariant_zpow lam hlam u hu ⌊t⌋ (Int.fract t)
    have hsum : Int.fract t + (⌊t⌋ : ℝ) = t := Int.fract_add_floor t
    rwa [hsum] at h1
  have hfr_mem : Int.fract t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg t, le_of_lt (Int.fract_lt_one t)⟩
  have hpow_pos : 0 < (lam ^ 2) ^ ⌊t⌋ := zpow_pos (sq_pos_of_pos (by linarith)) ⌊t⌋
  rw [hdec, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpow_pos]
  refine ⟨?_, ?_⟩
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hmin hfr_mem) (le_of_lt hpow_pos)
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hmax hfr_mem) (le_of_lt hpow_pos)

lemma dil_equivariant_tendsto_top (lam : ℝ) (hlam : 1 < lam) (u : C(ℝ, UpperHalfPlane))
    (hu : ∀ t : ℝ, u (t + 1) = (dilPSL lam (by linarith)).1 (u t)) :
    Filter.Tendsto (fun t : ℝ => ‖(u t : ℂ)‖) Filter.atTop Filter.atTop := by
  obtain ⟨c_lo, _, hc_lo, hbounds⟩ := dil_equivariant_norm_bounds lam hlam u hu
  rw [Filter.tendsto_atTop_atTop]
  intro M
  have hl2 : 1 < lam ^ 2 := by nlinarith
  have hgt : Filter.Tendsto (fun n : ℕ => (lam ^ 2) ^ n) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hl2
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp hgt) (max 1 (M / c_lo))
  refine ⟨(N : ℝ), fun t ht => ?_⟩
  have hfl : (N : ℤ) ≤ ⌊t⌋ := Int.le_floor.mpr ht
  have hpow_le : (lam ^ 2) ^ (N : ℤ) ≤ (lam ^ 2) ^ ⌊t⌋ :=
    zpow_le_zpow_right₀ (le_of_lt hl2) hfl
  have h1 : M / c_lo ≤ (lam ^ 2) ^ N := le_trans (le_max_right _ _) (hN N (le_refl N))
  have h2 : M ≤ c_lo * (lam ^ 2) ^ ⌊t⌋ := by
    have h3 : (lam ^ 2) ^ N ≤ (lam ^ 2) ^ ⌊t⌋ := by simpa using hpow_le
    have := mul_le_mul_of_nonneg_left (le_trans h1 h3) (le_of_lt hc_lo)
    rwa [mul_div_cancel₀ _ (ne_of_gt hc_lo)] at this
  exact le_trans h2 (hbounds t).1

lemma dil_equivariant_tendsto_bot (lam : ℝ) (hlam : 1 < lam) (u : C(ℝ, UpperHalfPlane))
    (hu : ∀ t : ℝ, u (t + 1) = (dilPSL lam (by linarith)).1 (u t)) :
    Filter.Tendsto (fun t : ℝ => (u t : ℂ)) Filter.atBot (nhds 0) := by
  obtain ⟨_, c_hi, _, hbounds⟩ := dil_equivariant_norm_bounds lam hlam u hu
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.eventually_atBot]
  have hl2 : 1 < lam ^ 2 := by nlinarith
  have hinv_lt : (lam ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hl2
  have hc_hi_pos : 0 < max 1 c_hi := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hc_hi_pos) hinv_lt
  refine ⟨-(N : ℝ), fun t ht => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hfl : ⌊t⌋ ≤ -(N : ℤ) := by
    have h1 : (⌊t⌋ : ℝ) ≤ -(N : ℝ) := le_trans (Int.floor_le t) ht
    exact_mod_cast h1
  have hpow_le : (lam ^ 2) ^ ⌊t⌋ ≤ (lam ^ 2) ^ (-(N : ℤ)) :=
    zpow_le_zpow_right₀ (le_of_lt hl2) hfl
  have hpow_eq : (lam ^ 2) ^ (-(N : ℤ)) = ((lam ^ 2)⁻¹) ^ N := by
    rw [_root_.zpow_neg, zpow_natCast, inv_pow]
  have hlt1 : c_hi * (lam ^ 2) ^ ⌊t⌋ < ε := by
    calc c_hi * (lam ^ 2) ^ ⌊t⌋
        ≤ (max 1 c_hi) * ((lam ^ 2)⁻¹) ^ N := by
          rw [← hpow_eq]
          exact mul_le_mul (le_max_right _ _) hpow_le
            (zpow_nonneg (by positivity) _) (le_of_lt hc_hi_pos)
      _ < (max 1 c_hi) * (ε / max 1 c_hi) := mul_lt_mul_of_pos_left hN hc_hi_pos
      _ = ε := mul_div_cancel₀ _ (ne_of_gt hc_hi_pos)
  exact lt_of_le_of_lt (hbounds t).2 hlt1

lemma cayley_tendsto_one_of_norm_atTop {f : ℝ → UpperHalfPlane}
    (hf : Filter.Tendsto (fun t => ‖(f t : ℂ)‖) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun t => cayley (f t)) Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT⟩ := (Filter.tendsto_atTop_atTop.mp hf) (max 2 (2 / ε + 2))
  refine ⟨T, fun t ht => ?_⟩
  have hnorm : max 2 (2 / ε + 2) ≤ ‖(f t : ℂ)‖ := hT t ht
  have hden : (f t : ℂ) + Complex.I ≠ 0 := add_I_ne_zero_of_im_nonneg (le_of_lt (f t).im_pos)
  have hsub : cayley (f t) - 1 = (-2 * Complex.I) / ((f t : ℂ) + Complex.I) := by
    unfold cayley cayleyC; rw [div_sub_one hden]; ring
  rw [dist_eq_norm, hsub, norm_div]
  have hnum : ‖(-2 : ℂ) * Complex.I‖ = 2 := by simp
  rw [hnum]
  have hden_ge : ‖(f t : ℂ)‖ - 1 ≤ ‖(f t : ℂ) + Complex.I‖ := by
    have htri := norm_add_le ((f t : ℂ) + Complex.I) (-Complex.I)
    simp only [add_neg_cancel_right, norm_neg, Complex.norm_I] at htri
    linarith
  have hgt : 2 / ε < ‖(f t : ℂ)‖ - 1 := by
    have h2 : 2 / ε + 2 ≤ ‖(f t : ℂ)‖ := le_trans (le_max_right _ _) hnorm
    linarith
  have hden_pos : 0 < 2 / ε := div_pos two_pos hε
  have hden_gt : 2 / ε < ‖(f t : ℂ) + Complex.I‖ := lt_of_lt_of_le hgt hden_ge
  rw [div_lt_iff₀ (lt_trans hden_pos hden_gt)]
  have hmul := mul_lt_mul_of_pos_left hden_gt hε
  rw [mul_div_cancel₀ _ (ne_of_gt hε)] at hmul
  exact hmul

lemma cayley_tendsto_neg_one_of_zero {f : ℝ → UpperHalfPlane}
    (hf : Filter.Tendsto (fun t => (f t : ℂ)) Filter.atBot (nhds 0)) :
    Filter.Tendsto (fun t => cayley (f t)) Filter.atBot (nhds (-1)) := by
  have hcont : ContinuousAt cayleyC 0 := by
    unfold cayleyC
    exact (continuousAt_id.sub continuousAt_const).div (continuousAt_id.add continuousAt_const)
      (by simp [Complex.I_ne_zero])
  have hval : cayleyC 0 = -1 := by
    unfold cayleyC; simp
  rw [← hval]
  exact hcont.tendsto.comp hf

lemma sl2_smul_tendsto_top (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hc : A.1 1 0 ≠ 0)
    {f : ℝ → UpperHalfPlane}
    (hf : Filter.Tendsto (fun t => ‖(f t : ℂ)‖) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun t => ((A • f t : UpperHalfPlane) : ℂ)) Filter.atTop
      (nhds (((A.1 0 0 / A.1 1 0 : ℝ) : ℂ))) := by
  have hinv_zero : Filter.Tendsto (fun t => ((f t : ℂ))⁻¹) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have : (fun t => ‖((f t : ℂ))⁻¹‖) = (fun t => (‖(f t : ℂ)‖)⁻¹) := by ext t; exact norm_inv _
    rw [this]
    exact tendsto_inv_atTop_zero.comp hf
  have hnum : Filter.Tendsto (fun t => ((A.1 0 0 : ℝ) : ℂ) + ((A.1 0 1 : ℝ) : ℂ) * ((f t : ℂ))⁻¹)
      Filter.atTop (nhds ((A.1 0 0 : ℝ) : ℂ)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv_zero)
  have hden : Filter.Tendsto (fun t => ((A.1 1 0 : ℝ) : ℂ) + ((A.1 1 1 : ℝ) : ℂ) * ((f t : ℂ))⁻¹)
      Filter.atTop (nhds ((A.1 1 0 : ℝ) : ℂ)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv_zero)
  have hdiv : Filter.Tendsto (fun t =>
      (((A.1 0 0 : ℝ) : ℂ) + ((A.1 0 1 : ℝ) : ℂ) * ((f t : ℂ))⁻¹) /
      (((A.1 1 0 : ℝ) : ℂ) + ((A.1 1 1 : ℝ) : ℂ) * ((f t : ℂ))⁻¹))
      Filter.atTop (nhds (((A.1 0 0 : ℝ) : ℂ) / ((A.1 1 0 : ℝ) : ℂ))) :=
    hnum.div hden (Complex.ofReal_ne_zero.mpr hc)
  have heq : (fun t => ((A • f t : UpperHalfPlane) : ℂ)) =
      fun t => (((A.1 0 0 : ℝ) : ℂ) + ((A.1 0 1 : ℝ) : ℂ) * ((f t : ℂ))⁻¹) /
               (((A.1 1 0 : ℝ) : ℂ) + ((A.1 1 1 : ℝ) : ℂ) * ((f t : ℂ))⁻¹) := by
    ext t; rw [sl2_smul_coe]
    have hft : (f t : ℂ) ≠ 0 := by
      intro h0; have := congrArg Complex.im h0; simp at this; linarith [(f t).im_pos]
    field_simp [hft]
  rw [heq, Complex.ofReal_div]
  exact hdiv

lemma sl2_smul_tendsto_bot (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hd : A.1 1 1 ≠ 0)
    {f : ℝ → UpperHalfPlane} (hf : Filter.Tendsto (fun t => (f t : ℂ)) Filter.atBot (nhds 0)) :
    Filter.Tendsto (fun t => ((A • f t : UpperHalfPlane) : ℂ)) Filter.atBot
      (nhds (((A.1 0 1 / A.1 1 1 : ℝ) : ℂ))) := by
  have hnum : Filter.Tendsto (fun t => ((A.1 0 0 : ℝ) : ℂ) * (f t : ℂ) + ((A.1 0 1 : ℝ) : ℂ))
      Filter.atBot (nhds ((A.1 0 1 : ℝ) : ℂ)) := by
    simpa using (tendsto_const_nhds.mul hf).add tendsto_const_nhds
  have hden : Filter.Tendsto (fun t => ((A.1 1 0 : ℝ) : ℂ) * (f t : ℂ) + ((A.1 1 1 : ℝ) : ℂ))
      Filter.atBot (nhds ((A.1 1 1 : ℝ) : ℂ)) := by
    simpa using (tendsto_const_nhds.mul hf).add tendsto_const_nhds
  have hdiv : Filter.Tendsto (fun t =>
      (((A.1 0 0 : ℝ) : ℂ) * (f t : ℂ) + ((A.1 0 1 : ℝ) : ℂ)) /
      (((A.1 1 0 : ℝ) : ℂ) * (f t : ℂ) + ((A.1 1 1 : ℝ) : ℂ)))
      Filter.atBot (nhds (((A.1 0 1 : ℝ) : ℂ) / ((A.1 1 1 : ℝ) : ℂ))) :=
    hnum.div hden (Complex.ofReal_ne_zero.mpr hd)
  have heq : (fun t => ((A • f t : UpperHalfPlane) : ℂ)) =
      fun t => (((A.1 0 0 : ℝ) : ℂ) * (f t : ℂ) + ((A.1 0 1 : ℝ) : ℂ)) /
               (((A.1 1 0 : ℝ) : ℂ) * (f t : ℂ) + ((A.1 1 1 : ℝ) : ℂ)) := by
    ext t; exact sl2_smul_coe A (f t)
  rw [heq, Complex.ofReal_div]
  exact hdiv

-- Compactify a continuous curve g : ℝ → ℂ with limits w0 at -∞ and w1 at +∞ onto unitInterval!
private noncomputable def reparam (s : ℝ) : ℝ := (2 * s - 1) / (s * (1 - s))

private lemma reparam_tendsto_atBot :
    Filter.Tendsto reparam (nhdsWithin 0 (Set.Ioo 0 1)) Filter.atBot := by
  rw [Filter.tendsto_atBot]
  intro M
  have hopen : IsOpen (Set.Ioo (-1 : ℝ) (min (1 / 4) (1 / (2 * max 1 (-M))))) := isOpen_Ioo
  have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) (min (1 / 4) (1 / (2 * max 1 (-M)))) := by
    refine ⟨by norm_num, lt_min (by norm_num) ?_⟩
    have : 0 < max 1 (-M) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds h0), self_mem_nhdsWithin] with s hs hsIoo
  dsimp [reparam]
  have hs0 : 0 < s := hsIoo.1
  have hs14 : s < 1 / 4 := lt_of_lt_of_le hs.2 (min_le_left _ _)
  have hsM : s < 1 / (2 * max 1 (-M)) := lt_of_lt_of_le hs.2 (min_le_right _ _)
  have hden_pos : 0 < s * (1 - s) := mul_pos hs0 (by linarith)
  have hnum_le : 2 * s - 1 ≤ -(1 / 2) := by linarith
  have hden_le : s * (1 - s) ≤ s := by nlinarith
  rw [div_le_iff₀ hden_pos]
  have hMpos : 0 < max 1 (-M) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h1 : -(1 / 2 : ℝ) < -(max 1 (-M)) * s := by
    have := mul_lt_mul_of_pos_left hsM (mul_pos two_pos hMpos)
    rw [mul_one_div_cancel (ne_of_gt (mul_pos two_pos hMpos))] at this
    linarith
  have h2 : -(max 1 (-M)) * s ≤ M * (s * (1 - s)) := by
    have hMle : -(max 1 (-M)) ≤ M := by linarith [le_max_right (1 : ℝ) (-M)]
    have h3 : -(max 1 (-M)) * s ≤ -(max 1 (-M)) * (s * (1 - s)) := by nlinarith
    have h4 : -(max 1 (-M)) * (s * (1 - s)) ≤ M * (s * (1 - s)) :=
      mul_le_mul_of_nonneg_right hMle (le_of_lt hden_pos)
    exact le_trans h3 h4
  linarith

private lemma reparam_tendsto_atTop :
    Filter.Tendsto reparam (nhdsWithin 1 (Set.Ioo 0 1)) Filter.atTop := by
  have hsymm : ∀ s : ℝ, reparam (1 - s) = -reparam s := by
    intro s; unfold reparam; ring
  have hmaps : Filter.Tendsto (fun s : ℝ => 1 - s) (nhdsWithin 1 (Set.Ioo 0 1))
      (nhdsWithin 0 (Set.Ioo 0 1)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have : Filter.Tendsto (fun s : ℝ => 1 - s) (nhds 1) (nhds (1 - 1)) :=
        tendsto_const_nhds.sub Filter.tendsto_id
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hcomp := Filter.tendsto_neg_atBot_atTop.comp (reparam_tendsto_atBot.comp hmaps)
  have heq : (Neg.neg ∘ reparam ∘ fun s : ℝ => 1 - s) = reparam := by
    ext s; simp only [Function.comp_apply, hsymm, neg_neg]
  rwa [heq] at hcomp

lemma compactify_curve (f : C(ℝ, ℂ)) (w₀ w₁ : ℂ)
    (hbot : Filter.Tendsto f Filter.atBot (nhds w₀))
    (htop : Filter.Tendsto f Filter.atTop (nhds w₁)) :
    ∃ g : C(unitInterval, ℂ), g 0 = w₀ ∧ g 1 = w₁ ∧
      ∀ s : unitInterval, 0 < (s : ℝ) → (s : ℝ) < 1 → g s = f (reparam (s : ℝ)) := by
  let gfun : unitInterval → ℂ := fun s =>
    if (s : ℝ) = 0 then w₀ else if (s : ℝ) = 1 then w₁ else f (reparam (s : ℝ))
  have hg_cont : Continuous gfun := by
    rw [continuous_iff_continuousAt]
    intro s
    by_cases h0 : (s : ℝ) = 0
    · have hs0 : s = 0 := Subtype.ext h0
      subst hs0
      rw [ContinuousAt, show gfun 0 = w₀ by simp [gfun]]
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hlim := hbot.comp reparam_tendsto_atBot
      rw [Metric.tendsto_nhds] at hlim
      have hev := hlim ε hε
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ_pos, hδ⟩ := hev
      rw [Metric.eventually_nhds_iff]
      refine ⟨min δ (1 / 2), lt_min hδ_pos (by norm_num), fun t ht => ?_⟩
      by_cases ht0 : (t : ℝ) = 0
      · dsimp [gfun]; rw [if_pos ht0, dist_self]; exact hε
      · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
        have ht_lt : (t : ℝ) < 1 / 2 := by
          have : |(t : ℝ) - 0| < min δ (1 / 2) := by simpa [Subtype.dist_eq, Real.dist_eq] using ht
          rw [sub_zero, abs_of_pos ht_pos] at this
          exact lt_of_lt_of_le this (min_le_right _ _)
        have ht_ne1 : (t : ℝ) ≠ 1 := by linarith
        dsimp [gfun]; rw [if_neg ht0, if_neg ht_ne1]
        apply hδ
        · rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
          have : |(t : ℝ) - 0| < min δ (1 / 2) := by simpa [Subtype.dist_eq, Real.dist_eq] using ht
          rw [sub_zero, abs_of_pos ht_pos] at this
          exact lt_of_lt_of_le this (min_le_left _ _)
        · exact ⟨ht_pos, by linarith⟩
    · by_cases h1 : (s : ℝ) = 1
      · have hs1 : s = 1 := Subtype.ext h1
        subst hs1
        rw [ContinuousAt, show gfun 1 = w₁ by norm_num [gfun]]
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hlim := htop.comp reparam_tendsto_atTop
        rw [Metric.tendsto_nhds] at hlim
        have hev := hlim ε hε
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
        obtain ⟨δ, hδ_pos, hδ⟩ := hev
        rw [Metric.eventually_nhds_iff]
        refine ⟨min δ (1 / 2), lt_min hδ_pos (by norm_num), fun t ht => ?_⟩
        by_cases ht1 : (t : ℝ) = 1
        · dsimp [gfun]; rw [if_neg (by linarith), if_pos ht1, dist_self]; exact hε
        · have ht_lt1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 ht1
          have ht_gt : 1 / 2 < (t : ℝ) := by
            have : |(t : ℝ) - 1| < min δ (1 / 2) := by
              simpa [Subtype.dist_eq, Real.dist_eq] using ht
            rw [abs_of_neg (by linarith)] at this
            linarith [lt_of_lt_of_le this (min_le_right _ _)]
          have ht_ne0 : (t : ℝ) ≠ 0 := by linarith
          dsimp [gfun]; rw [if_neg ht_ne0, if_neg ht1]
          apply hδ
          · have : |(t : ℝ) - 1| < min δ (1 / 2) := by
              simpa [Subtype.dist_eq, Real.dist_eq] using ht
            rw [Real.dist_eq]
            exact lt_of_lt_of_le this (min_le_left _ _)
          · exact ⟨by linarith, ht_lt1⟩
      · have hs_pos : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (Ne.symm h0)
        have hs_lt1 : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 h1
        have hopen : IsOpen {t : unitInterval | 0 < (t : ℝ) ∧ (t : ℝ) < 1} :=
          (isOpen_lt continuous_const continuous_subtype_val).inter
            (isOpen_lt continuous_subtype_val continuous_const)
        have hcont_at : ContinuousAt (fun t : unitInterval => f (reparam (t : ℝ))) s := by
          have hrep : ContinuousAt (fun t : unitInterval => reparam (t : ℝ)) s := by
            unfold reparam
            exact ((continuousAt_const.mul
              continuous_subtype_val.continuousAt).sub continuousAt_const).div
              (continuous_subtype_val.continuousAt.mul
                (continuousAt_const.sub continuous_subtype_val.continuousAt))
              (mul_ne_zero (ne_of_gt hs_pos) (by linarith))
          exact f.continuous.continuousAt.comp hrep
        refine hcont_at.congr ?_
        filter_upwards [hopen.mem_nhds ⟨hs_pos, hs_lt1⟩] with t ht
        dsimp [gfun]; rw [if_neg (ne_of_gt ht.1), if_neg (ne_of_lt ht.2)]
  refine ⟨⟨gfun, hg_cont⟩, by simp [gfun], by norm_num [gfun], ?_⟩
  intro s hs0 hs1
  dsimp [gfun]; rw [if_neg (ne_of_gt hs0), if_neg (ne_of_lt hs1)]

private lemma exp_I_arg_eq_of_norm_one {w : ℂ} (hw : ‖w‖ = 1) :
    Complex.exp ((w.arg : ℂ) * Complex.I) = w := by
  have h := Complex.norm_mul_exp_arg_mul_I w
  rw [hw] at h; simpa using h

private lemma arg_mem_Ioo_neg_pi_zero {w : ℂ} (him : w.im < 0) :
    w.arg ∈ Set.Ioo (-Real.pi) 0 := by
  have hne : w ≠ 0 := by intro h; simp [h] at him
  have hsin : Real.sin w.arg < 0 := by
    rw [Complex.sin_arg]; exact div_neg_of_neg_of_pos him (norm_pos_iff.mpr hne)
  refine ⟨Complex.neg_pi_lt_arg w, ?_⟩
  by_contra hge; push Not at hge
  have : 0 ≤ Real.sin w.arg := Real.sin_nonneg_of_nonneg_of_le_pi hge (Complex.arg_le_pi w)
  linarith

private lemma arg_mem_Ioo_zero_pi {w : ℂ} (him : 0 < w.im) :
    w.arg ∈ Set.Ioo 0 Real.pi := by
  have hne : w ≠ 0 := by intro h; simp [h] at him
  have hsin : 0 < Real.sin w.arg := by
    rw [Complex.sin_arg]; exact div_pos him (norm_pos_iff.mpr hne)
  have hle := Complex.arg_le_pi w
  constructor
  · by_contra hle0; push Not at hle0
    have : 0 ≤ Real.sin (-w.arg) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Complex.neg_pi_lt_arg w])
    rw [Real.sin_neg] at this; linarith
  · rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · rw [heq, Real.sin_pi] at hsin; linarith

lemma hyperbolic_lifts_intersect
    (hdisk : ∀ a b : C(unitInterval, ℂ), (∀ t, ‖a t‖ ≤ 1) → (∀ t, ‖b t‖ ≤ 1) →
      a 0 = -1 → a 1 = 1 → b 0 = -Complex.I → b 1 = Complex.I → ∃ s t : unitInterval, a s = b t)
    (h₁ h₂ : PSL2R) (lam₁ lam₂ : ℝ) (hlam₁ : 1 < lam₁) (hlam₂ : 1 < lam₂)
    (hdiff : h₁.1 '' L0 ≠ h₂.1 '' L0)
    (hinter : (h₁.1 '' L0 ∩ h₂.1 '' L0).Nonempty)
    (g₁ g₂ : C(ℝ, UpperHalfPlane))
    (hg₁ : ∀ t : ℝ, g₁ (t + 1) = (h₁ * dilPSL lam₁ (by linarith) * h₁⁻¹).1 (g₁ t))
    (hg₂ : ∀ t : ℝ, g₂ (t + 1) = (h₂ * dilPSL lam₂ (by linarith) * h₂⁻¹).1 (g₂ t)) :
    ∃ s t : ℝ, g₁ s = g₂ t := by
  -- Conjugate by h₁⁻¹
  have hmul : ∀ (g₁ g₂ : PSL2R) (z : UpperHalfPlane),
      (g₁ * g₂).1 z = g₁.1 (g₂.1 z) := fun _ _ _ => rfl
  let u₁ : C(ℝ, UpperHalfPlane) :=
    ⟨fun t => h₁⁻¹.1 (g₁ t), (continuous_psl h₁⁻¹).comp g₁.continuous⟩
  let u₂ : C(ℝ, UpperHalfPlane) :=
    ⟨fun t => h₂⁻¹.1 (g₂ t), (continuous_psl h₂⁻¹).comp g₂.continuous⟩
  let h : PSL2R := h₁⁻¹ * h₂
  have hlam₁0 : lam₁ ≠ 0 := by linarith
  have hlam₂0 : lam₂ ≠ 0 := by linarith
  have hu₁ : ∀ t : ℝ, u₁ (t + 1) = (dilPSL lam₁ hlam₁0).1 (u₁ t) := by
    intro t
    show h₁⁻¹.1 (g₁ (t + 1)) = (dilPSL lam₁ hlam₁0).1 (h₁⁻¹.1 (g₁ t))
    rw [hg₁ t, ← hmul, ← hmul]
    have heq : h₁⁻¹ * (h₁ * dilPSL lam₁ hlam₁0 * h₁⁻¹) = dilPSL lam₁ hlam₁0 * h₁⁻¹ := by group
    rw [heq]
  have hu₂ : ∀ t : ℝ, u₂ (t + 1) = (dilPSL lam₂ hlam₂0).1 (u₂ t) := by
    intro t
    show h₂⁻¹.1 (g₂ (t + 1)) = (dilPSL lam₂ hlam₂0).1 (h₂⁻¹.1 (g₂ t))
    rw [hg₂ t, ← hmul, ← hmul]
    have heq : h₂⁻¹ * (h₂ * dilPSL lam₂ hlam₂0 * h₂⁻¹) = dilPSL lam₂ hlam₂0 * h₂⁻¹ := by group
    rw [heq]
  have hh_diff : h.1 '' L0 ≠ L0 := by
    intro heq; apply hdiff
    have hcomp : h₂.1 '' L0 = h₁.1 '' (h.1 '' L0) := by
      rw [← Set.image_comp]; congr 1; funext z
      change h₂.1 z = h₁.1 (h.1 z)
      rw [← hmul]
      have h12 : h₁ * h = h₂ := by dsimp [h]; group
      rw [h12]
    rw [hcomp, heq]
  have hh_inter : (h.1 '' L0 ∩ L0).Nonempty := by
    obtain ⟨z, hz1, hz2⟩ := hinter
    obtain ⟨w₁, hw₁, rfl⟩ := hz1
    obtain ⟨w₂, hw₂, hw2eq⟩ := hz2
    refine ⟨w₁, ?_, hw₁⟩
    refine ⟨w₂, hw₂, ?_⟩
    change h₁⁻¹.1 (h₂.1 w₂) = w₁
    rw [hw2eq]; change (h₁⁻¹ * h₁).1 w₁ = w₁; simp
  obtain ⟨A, hA⟩ := MonoidHom.rangeRestrict_surjective _ h
  set a := A.1 0 0; set b := A.1 0 1; set c := A.1 1 0; set d := A.1 1 1
  have hdet : a * d - b * c = 1 := by have := A.2; rw [Matrix.det_fin_two] at this; exact this
  -- Extract y₀ > 0 with A • (i y₀) ∈ L0, giving a * c * y₀² + b * d = 0
  obtain ⟨z₁, ⟨z₂, hz₂L0, hz2eq⟩, hz1L0⟩ := hh_inter
  have hz2_re : (z₂ : ℂ).re = 0 := hz₂L0
  have hz1_re : (z₁ : ℂ).re = 0 := hz1L0
  set y₀ : ℝ := (z₂ : ℂ).im
  have hy₀ : 0 < y₀ := z₂.im_pos
  have hz2_coe : (z₂ : ℂ) = (y₀ : ℂ) * Complex.I := by
    apply Complex.ext
    · simpa using hz2_re
    · simp [y₀]
  have hA_eq : toPSL A = h := hA
  have hA_z2 : (A • z₂ : UpperHalfPlane) = z₁ := by
    have : (toPSL A).1 z₂ = z₁ := by rw [hA_eq]; exact hz2eq
    exact this
  have hre0 : a * c * y₀ ^ 2 + b * d = 0 := by
    have hm : ((A • z₂ : UpperHalfPlane) : ℂ).re = 0 := by rw [hA_z2]; exact hz1_re
    rw [sl2_smul_coe, hz2_coe, Complex.div_re] at hm
    have hns : Complex.normSq (((c : ℂ) * ((y₀ : ℂ) * Complex.I) + (d : ℂ))) ≠ 0 :=
      ne_of_gt (Complex.normSq_pos.mpr (by rw [← hz2_coe]; exact sl2_denom_ne_zero A z₂))
    have hnum :
        (((a : ℂ) * ((y₀ : ℂ) * Complex.I) + (b : ℂ)).re *
          ((c : ℂ) * ((y₀ : ℂ) * Complex.I) + (d : ℂ)).re +
         ((a : ℂ) * ((y₀ : ℂ) * Complex.I) + (b : ℂ)).im *
          ((c : ℂ) * ((y₀ : ℂ) * Complex.I) + (d : ℂ)).im) = 0 :=
      (div_eq_zero_iff.mp (by rw [add_div]; exact hm)).resolve_right hns
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at hnum
    nlinarith
  have hnot_diag : ¬ (b = 0 ∧ c = 0) := by
    rintro ⟨hb0, hc0⟩; apply hh_diff; rw [← hA_eq]
    have hb0' : A.1 0 1 = 0 := hb0
    have hc0' : A.1 1 0 = 0 := hc0
    ext z; simp only [Set.mem_image, L0]; constructor
    · rintro ⟨w, hw, rfl⟩
      change ((A • w : UpperHalfPlane) : ℂ).re = 0
      have hw' : w.re = 0 := hw
      rw [sl2_smul_coe, hb0', hc0']
      simp [Complex.div_re, hw']
    · intro hz
      have hz' : z.re = 0 := hz
      refine ⟨(A⁻¹ • z : UpperHalfPlane), ?_, by change A • (A⁻¹ • z) = z; simp⟩
      change ((A⁻¹ • z : UpperHalfPlane) : ℂ).re = 0
      have hinv01 : (A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ).1 0 1 = 0 := by
        rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]; simp [hb0']
      have hinv10 : (A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ).1 1 0 = 0 := by
        rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]; simp [hc0']
      rw [sl2_smul_coe, hinv01, hinv10]
      simp [Complex.div_re, hz']
  have hnot_anti : ¬ (a = 0 ∧ d = 0) := by
    rintro ⟨ha0, hd0⟩; apply hh_diff; rw [← hA_eq]
    have ha0' : A.1 0 0 = 0 := ha0
    have hd0' : A.1 1 1 = 0 := hd0
    ext z; simp only [Set.mem_image, L0]; constructor
    · rintro ⟨w, hw, rfl⟩
      change ((A • w : UpperHalfPlane) : ℂ).re = 0
      have hw' : w.re = 0 := hw
      rw [sl2_smul_coe, ha0', hd0']
      simp [Complex.div_re, hw']
    · intro hz
      have hz' : z.re = 0 := hz
      refine ⟨(A⁻¹ • z : UpperHalfPlane), ?_, by change A • (A⁻¹ • z) = z; simp⟩
      change ((A⁻¹ • z : UpperHalfPlane) : ℂ).re = 0
      have hinv00 : (A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ).1 0 0 = 0 := by
        rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]; simp [hd0']
      have hinv11 : (A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ).1 1 1 = 0 := by
        rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]; simp [ha0']
      rw [sl2_smul_coe, hinv00, hinv11]
      simp [Complex.div_re, hz']
  have hc_ne : c ≠ 0 := by
    intro hc0; apply hnot_diag
    have hd_ne : d ≠ 0 := by intro hd0; rw [hc0, hd0] at hdet; norm_num at hdet
    have hb0 : b = 0 := by
      rw [hc0, mul_zero, zero_mul, zero_add] at hre0
      exact (mul_eq_zero.mp hre0).resolve_right hd_ne
    exact ⟨hb0, hc0⟩
  have hd_ne : d ≠ 0 := by
    intro hd0; apply hnot_anti
    have ha0 : a = 0 := by
      rw [hd0, mul_zero, add_zero] at hre0
      exact (mul_eq_zero.mp
        ((mul_eq_zero.mp hre0).resolve_right (ne_of_gt (sq_pos_of_pos hy₀)))).resolve_right hc_ne
    exact ⟨ha0, hd0⟩
  have ha_ne : a ≠ 0 := by
    intro ha0; rw [ha0, zero_mul, zero_mul, zero_add] at hre0
    have hb0 : b = 0 := (mul_eq_zero.mp hre0).resolve_right hd_ne
    rw [ha0, hb0] at hdet; norm_num at hdet
  have hb_ne : b ≠ 0 := by
    intro hb0; rw [hb0, zero_mul, add_zero] at hre0
    have := mul_ne_zero (mul_ne_zero ha_ne hc_ne) (ne_of_gt (sq_pos_of_pos hy₀))
    exact this hre0
  have hprod_neg : (a / c) * (b / d) < 0 := by
    have heq : (a / c) * (b / d) = -((a * c * y₀) ^ 2) / ((c * d) ^ 2) := by
      have hcd : c * d ≠ 0 := mul_ne_zero hc_ne hd_ne
      rw [div_mul_div_comm, div_eq_div_iff hcd (pow_ne_zero 2 hcd)]
      linear_combination (a * c * c * d) * hre0
    rw [heq]
    exact div_neg_of_neg_of_pos
      (neg_lt_zero.mpr (sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero ha_ne hc_ne) (ne_of_gt hy₀))))
      (sq_pos_of_ne_zero (mul_ne_zero hc_ne hd_ne))
  -- Build arcA from -1 to 1 via cayley ∘ u₁
  obtain ⟨arcA, harcA0, harcA1, harcA_mid⟩ := compactify_curve
    ⟨fun t => cayley (u₁ t), continuous_cayley.comp u₁.continuous⟩ (-1) 1
    (cayley_tendsto_neg_one_of_zero (dil_equivariant_tendsto_bot lam₁ hlam₁ u₁ hu₁))
    (cayley_tendsto_one_of_norm_atTop (dil_equivariant_tendsto_top lam₁ hlam₁ u₁ hu₁))
  have harcA_lt : ∀ s : unitInterval, 0 < (s : ℝ) → (s : ℝ) < 1 → ‖arcA s‖ < 1 := by
    intro s hs0 hs1; rw [harcA_mid s hs0 hs1]; exact cayley_norm_lt_one _
  have harcA_le : ∀ s : unitInterval, ‖arcA s‖ ≤ 1 := by
    intro s
    rcases eq_or_lt_of_le s.2.1 with h0 | hs0
    · have : s = 0 := Subtype.ext h0.symm; rw [this, harcA0]; norm_num
    · rcases eq_or_lt_of_le s.2.2 with h1 | hs1
      · have : s = 1 := Subtype.ext h1; rw [this, harcA1]; norm_num
      · exact le_of_lt (harcA_lt s hs0 hs1)
  -- Build oriented curve v with cayley (A • v t) going from w_lo (im < 0) to w_hi (im > 0)
  have htop_A : Filter.Tendsto (fun t => cayley (A • u₂ t)) Filter.atTop
      (nhds (cayleyC ((a / c : ℝ) : ℂ))) := by
    have hcont : ContinuousAt cayleyC ((a / c : ℝ) : ℂ) := by
      unfold cayleyC
      exact (continuousAt_id.sub continuousAt_const).div (continuousAt_id.add continuousAt_const)
        (add_I_ne_zero_of_im_nonneg (by simp))
    exact hcont.tendsto.comp
      (sl2_smul_tendsto_top A hc_ne (dil_equivariant_tendsto_top lam₂ hlam₂ u₂ hu₂))
  have hbot_A : Filter.Tendsto (fun t => cayley (A • u₂ t)) Filter.atBot
      (nhds (cayleyC ((b / d : ℝ) : ℂ))) := by
    have hcont : ContinuousAt cayleyC ((b / d : ℝ) : ℂ) := by
      unfold cayleyC
      exact (continuousAt_id.sub continuousAt_const).div (continuousAt_id.add continuousAt_const)
        (add_I_ne_zero_of_im_nonneg (by simp))
    exact hcont.tendsto.comp
      (sl2_smul_tendsto_bot A hd_ne (dil_equivariant_tendsto_bot lam₂ hlam₂ u₂ hu₂))
  have hv_ex : ∃ (v : C(ℝ, UpperHalfPlane)) (w_lo w_hi : ℂ),
      (∀ t, ∃ t', v t = u₂ t') ∧
      ‖w_lo‖ = 1 ∧ w_lo.im < 0 ∧ ‖w_hi‖ = 1 ∧ 0 < w_hi.im ∧
      Filter.Tendsto (fun t => cayley (A • v t)) Filter.atBot (nhds w_lo) ∧
      Filter.Tendsto (fun t => cayley (A • v t)) Filter.atTop (nhds w_hi) := by
    rcases lt_or_gt_of_ne (div_ne_zero hb_ne hd_ne) with hbd_neg | hbd_pos
    · have hac_pos : 0 < a / c := by nlinarith
      refine ⟨⟨fun t => u₂ (-t), u₂.continuous.comp continuous_neg⟩,
        cayleyC ((a / c : ℝ) : ℂ), cayleyC ((b / d : ℝ) : ℂ),
        fun t => ⟨-t, rfl⟩, cayleyC_real_norm _, ?_, cayleyC_real_norm _, ?_,
        htop_A.comp Filter.tendsto_neg_atBot_atTop,
        hbot_A.comp Filter.tendsto_neg_atTop_atBot⟩
      · rw [cayleyC_real_im]; exact div_neg_of_neg_of_pos (by linarith) (by positivity)
      · rw [cayleyC_real_im]; exact div_pos (by linarith) (by positivity)
    · have hac_neg : a / c < 0 := by nlinarith
      refine ⟨u₂, cayleyC ((b / d : ℝ) : ℂ), cayleyC ((a / c : ℝ) : ℂ),
        fun t => ⟨t, rfl⟩, cayleyC_real_norm _, ?_, cayleyC_real_norm _, ?_, hbot_A, htop_A⟩
      · rw [cayleyC_real_im]; exact div_neg_of_neg_of_pos (by linarith) (by positivity)
      · rw [cayleyC_real_im]; exact div_pos (by linarith) (by positivity)
  obtain ⟨v, w_lo, w_hi, hv_img, hw_lo_norm, hw_lo_im, hw_hi_norm, hw_hi_im,
      hv_bot, hv_top⟩ := hv_ex
  have hAcont : Continuous (fun z : UpperHalfPlane => (A • z : UpperHalfPlane)) :=
    continuous_psl (toPSL A)
  obtain ⟨midB, hmidB0, hmidB1, hmidB_mid⟩ := compactify_curve
    ⟨fun t => cayley (A • v t), continuous_cayley.comp (hAcont.comp v.continuous)⟩
    w_lo w_hi hv_bot hv_top
  -- Glue boundary arcs from -I to w_lo (lower semicircle) and w_hi to I (upper semicircle)
  let θ_lo := w_lo.arg
  let θ_hi := w_hi.arg
  have hθ_lo : θ_lo ∈ Set.Ioo (-Real.pi) 0 := arg_mem_Ioo_neg_pi_zero hw_lo_im
  have hθ_hi : θ_hi ∈ Set.Ioo 0 Real.pi := arg_mem_Ioo_zero_pi hw_hi_im
  let arc1 : C(unitInterval, ℂ) :=
    ⟨fun t => Complex.exp
        ((((1 - 3 * (t : ℝ)) * (-(Real.pi / 2)) + 3 * (t : ℝ) * θ_lo : ℝ) : ℂ) * Complex.I),
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (((continuous_const.sub (continuous_const.mul continuous_subtype_val)).mul
            continuous_const).add
          ((continuous_const.mul continuous_subtype_val).mul continuous_const))).mul
        continuous_const)⟩
  let arc2 : C(unitInterval, ℂ) :=
    ⟨fun t => midB ⟨min 1 (max 0 (3 * (t : ℝ) - 1)),
        ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩,
      midB.continuous.comp (Continuous.subtype_mk (continuous_const.min (continuous_const.max
        ((continuous_const.mul continuous_subtype_val).sub continuous_const))) _)⟩
  let arc3 : C(unitInterval, ℂ) :=
    ⟨fun t => Complex.exp
        ((((1 - (3 * (t : ℝ) - 2)) * θ_hi + (3 * (t : ℝ) - 2) * (Real.pi / 2) : ℝ) : ℂ) *
          Complex.I),
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (((continuous_const.sub
            ((continuous_const.mul continuous_subtype_val).sub continuous_const)).mul
            continuous_const).add
          (((continuous_const.mul continuous_subtype_val).sub continuous_const).mul
            continuous_const))).mul continuous_const)⟩
  let bfun : unitInterval → ℂ := fun t =>
    if (t : ℝ) ≤ 1 / 3 then arc1 t else if (t : ℝ) ≤ 2 / 3 then arc2 t else arc3 t
  have hb_cont : Continuous bfun := by
    let S1 : Set unitInterval := {t | (t : ℝ) ≤ 1 / 3}
    let S2 : Set unitInterval := {t | 1 / 3 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 2 / 3}
    let S3 : Set unitInterval := {t | 2 / 3 ≤ (t : ℝ)}
    have hS1 : IsClosed S1 := isClosed_le continuous_subtype_val continuous_const
    have hS2 : IsClosed S2 := (isClosed_le continuous_const continuous_subtype_val).inter
      (isClosed_le continuous_subtype_val continuous_const)
    have hS3 : IsClosed S3 := isClosed_le continuous_const continuous_subtype_val
    have huniv : S1 ∪ (S2 ∪ S3) = Set.univ := by
      ext t; simp only [S1, S2, S3, Set.mem_union, Set.mem_univ, iff_true]
      by_cases h1 : (t : ℝ) ≤ 1 / 3
      · left; exact h1
      · right; by_cases h2 : (t : ℝ) ≤ 2 / 3
        · left; exact ⟨le_of_not_ge h1, h2⟩
        · right; exact le_of_not_ge h2
    rw [← continuousOn_univ, ← huniv]
    apply ContinuousOn.union_of_isClosed _ _ hS1 (hS2.union hS3)
    · exact arc1.continuous.continuousOn.congr (fun t ht => by
        dsimp [bfun]; have ht' : (t : ℝ) ≤ 1 / 3 := ht; rw [if_pos ht'])
    · apply ContinuousOn.union_of_isClosed _ _ hS2 hS3
      · refine arc2.continuous.continuousOn.congr ?_
        intro t ht; dsimp [bfun]
        by_cases h1 : (t : ℝ) ≤ 1 / 3
        · rw [if_pos h1]
          have ht13 : (t : ℝ) = 1 / 3 := le_antisymm h1 ht.1
          dsimp [arc1, arc2]
          have h0 : (⟨min 1 (max 0 (3 * (t : ℝ) - 1)),
              ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩ : unitInterval) = 0 :=
            Subtype.ext (by show min 1 (max 0 (3 * (t : ℝ) - 1)) = 0; rw [ht13]; norm_num)
          rw [h0, hmidB0, ht13]
          have harg : (1 - 3 * (1 / 3 : ℝ)) * -(Real.pi / 2) + 3 * (1 / 3 : ℝ) * θ_lo = θ_lo := by
            ring
          rw [harg]; exact exp_I_arg_eq_of_norm_one hw_lo_norm
        · rw [if_neg h1, if_pos ht.2]
      · refine arc3.continuous.continuousOn.congr ?_
        intro t ht; dsimp [bfun]
        have ht_gt : ¬ (t : ℝ) ≤ 1 / 3 := by linarith [show 2 / 3 ≤ (t : ℝ) from ht]
        rw [if_neg ht_gt]
        by_cases h2 : (t : ℝ) ≤ 2 / 3
        · rw [if_pos h2]
          have ht23 : (t : ℝ) = 2 / 3 := le_antisymm h2 ht
          dsimp [arc2, arc3]
          have h1 : (⟨min 1 (max 0 (3 * (t : ℝ) - 1)),
              ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩ : unitInterval) = 1 :=
            Subtype.ext (by show min 1 (max 0 (3 * (t : ℝ) - 1)) = 1; rw [ht23]; norm_num)
          rw [h1, hmidB1, ht23]
          have harg : (1 - (3 * (2 / 3 : ℝ) - 2)) * θ_hi +
              (3 * (2 / 3 : ℝ) - 2) * (Real.pi / 2) = θ_hi := by ring
          rw [harg]; exact (exp_I_arg_eq_of_norm_one hw_hi_norm).symm
        · rw [if_neg h2]
  let arcB : C(unitInterval, ℂ) := ⟨bfun, hb_cont⟩
  have harcB_lo : ∀ t : unitInterval, (t : ℝ) ≤ 1 / 3 → ‖arcB t‖ = 1 ∧ (arcB t).im < 0 := by
    intro t ht; dsimp [arcB, bfun]; rw [if_pos ht]; dsimp [arc1]
    set θ : ℝ := (1 - 3 * (t : ℝ)) * -(Real.pi / 2) + 3 * (t : ℝ) * θ_lo
    refine ⟨Complex.norm_exp_ofReal_mul_I θ, ?_⟩
    rw [Complex.exp_ofReal_mul_I_im]
    have hθ_gt : -Real.pi < θ := by
      rcases eq_or_lt_of_le t.2.1 with ht0 | htpos
      · dsimp [θ]; rw [← ht0]; linarith [Real.pi_pos]
      · have h1 : 0 ≤ (1 - 3 * (t : ℝ)) * (Real.pi / 2) := by nlinarith [Real.pi_pos]
        have h2 : 0 < 3 * (t : ℝ) * (θ_lo + Real.pi) := by nlinarith [hθ_lo.1]
        dsimp [θ]; linarith
    have hθ_lt : θ < 0 := by
      rcases eq_or_lt_of_le t.2.1 with ht0 | htpos
      · dsimp [θ]; rw [← ht0]; linarith [Real.pi_pos]
      · have h1 : (1 - 3 * (t : ℝ)) * -(Real.pi / 2) ≤ 0 := by nlinarith [Real.pi_pos]
        have h2 : 3 * (t : ℝ) * θ_lo < 0 := by nlinarith [hθ_lo.2]
        dsimp [θ]; linarith
    have := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -θ) (by linarith : -θ < Real.pi)
    rw [Real.sin_neg] at this; linarith
  have harcB_hi : ∀ t : unitInterval, 2 / 3 ≤ (t : ℝ) → ‖arcB t‖ = 1 ∧ 0 < (arcB t).im := by
    intro t ht; dsimp [arcB, bfun]
    have h1 : ¬ (t : ℝ) ≤ 1 / 3 := by linarith
    rw [if_neg h1]
    by_cases h2 : (t : ℝ) ≤ 2 / 3
    · rw [if_pos h2]
      have ht23 : (t : ℝ) = 2 / 3 := le_antisymm h2 ht
      dsimp [arc2]
      have h1' : (⟨min 1 (max 0 (3 * (t : ℝ) - 1)),
          ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩ : unitInterval) = 1 :=
        Subtype.ext (by show min 1 (max 0 (3 * (t : ℝ) - 1)) = 1; rw [ht23]; norm_num)
      rw [h1', hmidB1]; exact ⟨hw_hi_norm, hw_hi_im⟩
    · rw [if_neg h2]; dsimp [arc3]
      set θ : ℝ := (1 - (3 * (t : ℝ) - 2)) * θ_hi + (3 * (t : ℝ) - 2) * (Real.pi / 2)
      refine ⟨Complex.norm_exp_ofReal_mul_I θ, ?_⟩
      rw [Complex.exp_ofReal_mul_I_im]
      have hpos1 : 0 < 3 * (t : ℝ) - 2 := by linarith [lt_of_not_ge h2]
      have hnn2 : 0 ≤ 1 - (3 * (t : ℝ) - 2) := by linarith [t.2.2]
      have hθ_gt : 0 < θ := by
        have ha : 0 ≤ (1 - (3 * (t : ℝ) - 2)) * θ_hi := by nlinarith [hθ_hi.1]
        have hb : 0 < (3 * (t : ℝ) - 2) * (Real.pi / 2) := by nlinarith [Real.pi_pos]
        dsimp [θ]; linarith
      have hθ_lt : θ < Real.pi := by
        have ha : (1 - (3 * (t : ℝ) - 2)) * (θ_hi - Real.pi) ≤ 0 := by nlinarith [hθ_hi.2]
        have hb : (3 * (t : ℝ) - 2) * (-(Real.pi / 2)) < 0 := by nlinarith [Real.pi_pos]
        dsimp [θ]; linarith
      exact Real.sin_pos_of_pos_of_lt_pi hθ_gt hθ_lt
  have harcB_mid : ∀ t : unitInterval, 1 / 3 < (t : ℝ) → (t : ℝ) < 2 / 3 →
      arcB t = cayley (A • v (reparam (3 * (t : ℝ) - 1))) := by
    intro t ht1 ht2; dsimp [arcB, bfun]
    rw [if_neg (not_le.mpr ht1), if_pos (le_of_lt ht2)]; dsimp [arc2]
    have hval : ((⟨min 1 (max 0 (3 * (t : ℝ) - 1)),
        ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩ : unitInterval) : ℝ) =
        3 * (t : ℝ) - 1 := by
      show min 1 (max 0 (3 * (t : ℝ) - 1)) = 3 * (t : ℝ) - 1
      rw [max_eq_right (by linarith), min_eq_right (by linarith)]
    rw [hmidB_mid _ (by rw [hval]; linarith) (by rw [hval]; linarith), hval]
    rfl
  have harcB_le : ∀ t : unitInterval, ‖arcB t‖ ≤ 1 := by
    intro t
    by_cases h1 : (t : ℝ) ≤ 1 / 3
    · exact le_of_eq (harcB_lo t h1).1
    · by_cases h2 : 2 / 3 ≤ (t : ℝ)
      · exact le_of_eq (harcB_hi t h2).1
      · rw [harcB_mid t (lt_of_not_ge h1) (lt_of_not_ge h2)]
        exact le_of_lt (cayley_norm_lt_one _)
  have harcB0 : arcB 0 = -Complex.I := by
    dsimp [arcB, bfun]; rw [if_pos (by norm_num : (0 : ℝ) ≤ 1 / 3)]; dsimp [arc1]
    have harg : ((1 - 3 * (0 : ℝ)) * -(Real.pi / 2) + 3 * (0 : ℝ) * θ_lo : ℝ) =
        -(Real.pi / 2) := by ring
    rw [harg]
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re]; simp
    · rw [Complex.exp_ofReal_mul_I_im]; simp
  have harcB1 : arcB 1 = Complex.I := by
    dsimp [arcB, bfun]
    rw [if_neg (by norm_num : ¬(1 : ℝ) ≤ 1 / 3), if_neg (by norm_num : ¬(1 : ℝ) ≤ 2 / 3)]
    dsimp [arc3]
    have harg : ((1 - (3 * (1 : ℝ) - 2)) * θ_hi + (3 * (1 : ℝ) - 2) * (Real.pi / 2) : ℝ) =
        Real.pi / 2 := by ring
    rw [harg]
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re]; simp
    · rw [Complex.exp_ofReal_mul_I_im]; simp
  -- Apply 2D Disk-Crossing Lemma!
  obtain ⟨s, t, hst⟩ := hdisk arcA arcB harcA_le harcB_le harcA0 harcA1 harcB0 harcB1
  have hs0 : 0 < (s : ℝ) := by
    rcases eq_or_lt_of_le s.2.1 with h0 | hpos
    · exfalso
      have hs0' : s = 0 := Subtype.ext h0.symm
      have hs_eq : arcA s = -1 := by rw [hs0', harcA0]
      rw [hs_eq] at hst
      by_cases ht1 : (t : ℝ) ≤ 1 / 3
      · linarith [(harcB_lo t ht1).2, show (arcB t).im = 0 by rw [← hst]; simp]
      · by_cases ht2 : 2 / 3 ≤ (t : ℝ)
        · linarith [(harcB_hi t ht2).2, show (arcB t).im = 0 by rw [← hst]; simp]
        · have hlt : ‖arcB t‖ < 1 := by
            rw [harcB_mid t (lt_of_not_ge ht1) (lt_of_not_ge ht2)]; exact cayley_norm_lt_one _
          rw [← hst] at hlt; norm_num at hlt
    · exact hpos
  have hs1 : (s : ℝ) < 1 := by
    rcases eq_or_lt_of_le s.2.2 with h1 | hlt1
    · exfalso
      have hs1' : s = 1 := Subtype.ext h1
      have hs_eq : arcA s = 1 := by rw [hs1', harcA1]
      rw [hs_eq] at hst
      by_cases ht1 : (t : ℝ) ≤ 1 / 3
      · linarith [(harcB_lo t ht1).2, show (arcB t).im = 0 by rw [← hst]; simp]
      · by_cases ht2 : 2 / 3 ≤ (t : ℝ)
        · linarith [(harcB_hi t ht2).2, show (arcB t).im = 0 by rw [← hst]; simp]
        · have hlt : ‖arcB t‖ < 1 := by
            rw [harcB_mid t (lt_of_not_ge ht1) (lt_of_not_ge ht2)]; exact cayley_norm_lt_one _
          rw [← hst] at hlt; norm_num at hlt
    · exact hlt1
  have ht1 : 1 / 3 < (t : ℝ) := by
    by_contra hle; push Not at hle
    have hnorm1 := (harcB_lo t hle).1
    rw [← hst] at hnorm1
    linarith [harcA_lt s hs0 hs1]
  have ht2 : (t : ℝ) < 2 / 3 := by
    by_contra hge; push Not at hge
    have hnorm1 := (harcB_hi t hge).1
    rw [← hst] at hnorm1
    linarith [harcA_lt s hs0 hs1]
  rw [harcA_mid s hs0 hs1, harcB_mid t ht1 ht2] at hst
  have heq_H : u₁ (reparam (s : ℝ)) = A • v (reparam (3 * (t : ℝ) - 1)) := cayley_injective hst
  obtain ⟨t', ht'⟩ := hv_img (reparam (3 * (t : ℝ) - 1))
  rw [ht'] at heq_H
  refine ⟨reparam (s : ℝ), t', ?_⟩
  have h1 : h₁⁻¹.1 (g₁ (reparam (s : ℝ))) = h.1 (h₂⁻¹.1 (g₂ t')) := by
    rw [← hA_eq]; exact heq_H
  have h2 := congrArg h₁.1 h1
  have hL : h₁.1 (h₁⁻¹.1 (g₁ (reparam (s : ℝ)))) = g₁ (reparam (s : ℝ)) := by
    change (h₁ * h₁⁻¹).1 _ = _; simp
  have hR : h₁.1 (h.1 (h₂⁻¹.1 (g₂ t'))) = g₂ t' := by
    change (h₁ * (h₁⁻¹ * h₂) * h₂⁻¹).1 _ = _
    have : h₁ * (h₁⁻¹ * h₂) * h₂⁻¹ = 1 := by group
    rw [this]; rfl
  rw [hL, hR] at h2
  exact h2

end CrossingMod

namespace SepMod

open OMA.S_mo_258189 UpperHalfPlane PSL2RGeom

lemma psl_mul_apply (g₁ g₂ : PSL2R) (z : UpperHalfPlane) :
    (g₁ * g₂).1 z = g₁.1 (g₂.1 z) := rfl

lemma psl_one_apply (z : UpperHalfPlane) : (1 : PSL2R).1 z = z := rfl

lemma psl_inv_mul_apply (g : PSL2R) (z : UpperHalfPlane) : g⁻¹.1 (g.1 z) = z := by
  rw [← psl_mul_apply, inv_mul_cancel, psl_one_apply]

lemma psl_mul_inv_apply (g : PSL2R) (z : UpperHalfPlane) : g.1 (g⁻¹.1 z) = z := by
  rw [← psl_mul_apply, mul_inv_cancel, psl_one_apply]

lemma psl_image_mul (g₁ g₂ : PSL2R) (S : Set UpperHalfPlane) :
    (g₁ * g₂).1 '' S = g₁.1 '' (g₂.1 '' S) := by
  ext z; simp only [Set.mem_image]; constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨g₂.1 w, ⟨w, hw, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, rfl⟩

lemma psl_image_one (S : Set UpperHalfPlane) : (1 : PSL2R).1 '' S = S := by
  ext z; simp

lemma psl_inv_image_image (g : PSL2R) (S : Set UpperHalfPlane) :
    g⁻¹.1 '' (g.1 '' S) = S := by
  rw [← psl_image_mul, inv_mul_cancel, psl_image_one]

lemma psl_image_inv_image (g : PSL2R) (S : Set UpperHalfPlane) :
    g.1 '' (g⁻¹.1 '' S) = S := by
  rw [← psl_image_mul, mul_inv_cancel, psl_image_one]

lemma dilPSL_smul_coe (lam : ℝ) (hlam : lam ≠ 0) (z : UpperHalfPlane) :
    ((dilPSL lam hlam).1 z : ℂ) = ((lam ^ 2 : ℝ) : ℂ) * (z : ℂ) := by
  change ((sl2_mk lam 0 0 lam⁻¹ _ • z : UpperHalfPlane) : ℂ) = _
  rw [sl2_smul_coe]
  simp only [sl2_mk, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.ofReal_zero, zero_mul, add_zero, zero_add]
  have hC : ((lam : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  push_cast
  rw [div_eq_iff (inv_ne_zero hC)]
  field_simp [hC]

lemma dilPSL_mul (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    dilPSL a ha * dilPSL b hb = dilPSL (a * b) (mul_ne_zero ha hb) := by
  apply Subtype.ext; ext z
  rw [psl_mul_apply, dilPSL_smul_coe, dilPSL_smul_coe, dilPSL_smul_coe]
  push_cast; ring

lemma dilPSL_one : dilPSL 1 one_ne_zero = 1 := by
  apply Subtype.ext; ext z
  rw [dilPSL_smul_coe, psl_one_apply]; simp

lemma dilPSL_inv (a : ℝ) (ha : a ≠ 0) :
    (dilPSL a ha)⁻¹ = dilPSL a⁻¹ (inv_ne_zero ha) := by
  apply inv_eq_of_mul_eq_one_left
  apply Subtype.ext; ext z
  rw [psl_mul_apply, dilPSL_smul_coe, dilPSL_smul_coe, psl_one_apply]
  have hC : ((a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  push_cast; field_simp [hC]

lemma dilPSL_zpow (lam : ℝ) (hlam : lam ≠ 0) (m : ℤ) :
    (dilPSL lam hlam) ^ m = dilPSL (lam ^ m) (zpow_ne_zero m hlam) := by
  induction m using Int.induction_on with
  | zero => simp [dilPSL_one]
  | succ k ih =>
    rw [_root_.zpow_add_one, ih, dilPSL_mul]
    congr 1
  | pred k ih =>
    rw [_root_.zpow_sub_one, ih, dilPSL_inv, dilPSL_mul]
    congr 1; exact (_root_.zpow_sub_one₀ hlam (-(k : ℤ))).symm

lemma dilPSL_zpow_smul_coe (lam : ℝ) (hlam : lam ≠ 0) (m : ℤ) (z : UpperHalfPlane) :
    (((dilPSL lam hlam) ^ m).1 z : ℂ) = (((lam ^ 2) ^ m : ℝ) : ℂ) * (z : ℂ) := by
  rw [dilPSL_zpow, dilPSL_smul_coe]
  congr 1; norm_cast
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]

def iPt (y : ℝ) (hy : 0 < y) : UpperHalfPlane :=
  ⟨(y : ℂ) * Complex.I, by simp [hy]⟩

lemma iPt_mem_L0 (y : ℝ) (hy : 0 < y) : iPt y hy ∈ L0 := by
  show ((y : ℂ) * Complex.I).re = 0; simp

lemma iPt_coe (y : ℝ) (hy : 0 < y) : (iPt y hy : ℂ) = (y : ℂ) * Complex.I := rfl

lemma iPt_inj {y₁ y₂ : ℝ} {h₁ : 0 < y₁} {h₂ : 0 < y₂} (heq : iPt y₁ h₁ = iPt y₂ h₂) :
    y₁ = y₂ := by
  have h := congrArg (fun z : UpperHalfPlane => (z : ℂ).im) heq
  simpa [iPt] using h

lemma mem_L0_eq_iPt {z : UpperHalfPlane} (hz : z ∈ L0) :
    z = iPt (z : ℂ).im z.im_pos := by
  apply UpperHalfPlane.ext; apply Complex.ext
  · have hz' : z.re = 0 := hz; simpa [iPt] using hz'
  · simp [iPt]

lemma dilPSL_zpow_iPt (lam : ℝ) (hlam : lam ≠ 0) (m : ℤ) (y : ℝ) (hy : 0 < y) :
    ((dilPSL lam hlam) ^ m).1 (iPt y hy) =
      iPt ((lam ^ 2) ^ m * y) (mul_pos (zpow_pos (sq_pos_of_ne_zero hlam) m) hy) := by
  apply UpperHalfPlane.ext
  rw [dilPSL_zpow_smul_coe, iPt_coe, iPt_coe]
  push_cast; ring

lemma not_mem_pos_and_neg (h : PSL2R) {z : UpperHalfPlane}
    (hP : z ∈ h.1 '' H0Pos) (hN : z ∈ h.1 '' H0Neg) : False := by
  obtain ⟨a, ha, rfl⟩ := hP
  obtain ⟨b, hb, hab⟩ := hN
  have hba : b = a := h.1.injective hab
  rw [hba] at hb
  linarith [show 0 < (a : ℂ).re from ha, show (a : ℂ).re < 0 from hb]

lemma not_mem_posL0_and_neg (h : PSL2R) {z : UpperHalfPlane}
    (hP : z ∈ h.1 '' (H0Pos ∪ L0)) (hN : z ∈ h.1 '' H0Neg) : False := by
  obtain ⟨a, ha, rfl⟩ := hP
  obtain ⟨b, hb, hab⟩ := hN
  have hba : b = a := h.1.injective hab
  rw [hba] at hb
  rcases ha with ha | ha
  · linarith [show 0 < (a : ℂ).re from ha, show (a : ℂ).re < 0 from hb]
  · linarith [show (a : ℂ).re = 0 from ha, show (a : ℂ).re < 0 from hb]

lemma not_mem_negL0_and_pos (h : PSL2R) {z : UpperHalfPlane}
    (hN : z ∈ h.1 '' (H0Neg ∪ L0)) (hP : z ∈ h.1 '' H0Pos) : False := by
  obtain ⟨a, ha, rfl⟩ := hN
  obtain ⟨b, hb, hab⟩ := hP
  have hba : b = a := h.1.injective hab
  rw [hba] at hb
  rcases ha with ha | ha
  · linarith [show (a : ℂ).re < 0 from ha, show 0 < (a : ℂ).re from hb]
  · linarith [show (a : ℂ).re = 0 from ha, show 0 < (a : ℂ).re from hb]

-- Half-planes of L0 under any g preserving L0
lemma psl_preserves_L0_halfplanes (g : PSL2R) (hL0 : g.1 '' L0 = L0) :
    (g.1 '' H0Pos = H0Pos ∧ g.1 '' H0Neg = H0Neg) ∨
    (g.1 '' H0Pos = H0Neg ∧ g.1 '' H0Neg = H0Pos) := by
  obtain ⟨A, rfl⟩ := MonoidHom.rangeRestrict_surjective _ g
  have hpres : ∀ z ∈ L0, (A • z : UpperHalfPlane) ∈ L0 := by
    intro z hz; rw [← hL0]; exact ⟨z, hz, rfl⟩
  rcases psl_preserves_L0_structure A hpres with ⟨hb, hc⟩ | ⟨ha, hd⟩
  · left
    have hdet := sl2_det A; rw [hb, hc, mul_zero, sub_zero] at hdet
    have hre : ∀ z : UpperHalfPlane,
        ((A • z : UpperHalfPlane) : ℂ).re = A.1 0 0 ^ 2 * (z : ℂ).re := by
      intro z; rw [sl2_smul_coe]
      simp only [hb, hc, Complex.ofReal_zero, zero_mul, add_zero, zero_add]
      have hd_ne : A.1 1 1 ≠ 0 := by intro h; rw [h, mul_zero] at hdet; norm_num at hdet
      have hdiv : ((A.1 0 0 : ℝ) : ℂ) * (z : ℂ) / ((A.1 1 1 : ℝ) : ℂ) =
          ((A.1 0 0 ^ 2 : ℝ) : ℂ) * (z : ℂ) := by
        have hdC : ((A.1 1 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_ne
        rw [div_eq_iff hdC]; push_cast
        have : A.1 0 0 = A.1 0 0 ^ 2 * A.1 1 1 := by linear_combination -A.1 0 0 * hdet
        have hC : ((A.1 0 0 : ℝ) : ℂ) = ((A.1 0 0 : ℝ) : ℂ) ^ 2 * ((A.1 1 1 : ℝ) : ℂ) := by
          exact_mod_cast this
        linear_combination (z : ℂ) * hC
      rw [hdiv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hpos : 0 < A.1 0 0 ^ 2 :=
      sq_pos_of_ne_zero (by intro h; rw [h, zero_mul] at hdet; norm_num at hdet)
    have hre_iff_pos : ∀ z : UpperHalfPlane, (A • z : UpperHalfPlane) ∈ H0Pos ↔ z ∈ H0Pos := by
      intro z; show 0 < ((A • z : UpperHalfPlane) : ℂ).re ↔ 0 < (z : ℂ).re
      rw [hre z]; exact mul_pos_iff_of_pos_left hpos
    have hre_iff_neg : ∀ z : UpperHalfPlane, (A • z : UpperHalfPlane) ∈ H0Neg ↔ z ∈ H0Neg := by
      intro z; show ((A • z : UpperHalfPlane) : ℂ).re < 0 ↔ (z : ℂ).re < 0
      rw [hre z]; exact mul_neg_iff.trans (by simp [hpos, not_lt.mpr (le_of_lt hpos)])
    constructor <;> (ext w; constructor)
    · rintro ⟨z, hz, rfl⟩; exact (hre_iff_pos z).mpr hz
    · intro hw; refine ⟨(toPSL A)⁻¹.1 w, (hre_iff_pos _).mp ?_, psl_mul_inv_apply (toPSL A) w⟩
      have h' : (toPSL A).1 ((toPSL A)⁻¹.1 w) = w := psl_mul_inv_apply (toPSL A) w
      change (toPSL A).1 ((toPSL A)⁻¹.1 w) ∈ H0Pos; rwa [h']
    · rintro ⟨z, hz, rfl⟩; exact (hre_iff_neg z).mpr hz
    · intro hw; refine ⟨(toPSL A)⁻¹.1 w, (hre_iff_neg _).mp ?_, psl_mul_inv_apply (toPSL A) w⟩
      have h' : (toPSL A).1 ((toPSL A)⁻¹.1 w) = w := psl_mul_inv_apply (toPSL A) w
      change (toPSL A).1 ((toPSL A)⁻¹.1 w) ∈ H0Neg; rwa [h']
  · right
    have hdet := sl2_det A; rw [ha, hd, zero_mul, zero_sub] at hdet
    have hbc : A.1 0 1 * A.1 1 0 = -1 := by linarith
    have hc_ne : A.1 1 0 ≠ 0 := by intro h; rw [h, mul_zero] at hbc; norm_num at hbc
    have hre : ∀ z : UpperHalfPlane,
        ((A • z : UpperHalfPlane) : ℂ).re =
          -(z : ℂ).re / (A.1 1 0 ^ 2 * Complex.normSq (z : ℂ)) := by
      intro z; rw [sl2_smul_coe]
      simp only [ha, hd, Complex.ofReal_zero, zero_mul, add_zero, zero_add]
      rw [Complex.div_re, Complex.normSq_mul, Complex.normSq_ofReal]
      simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
        zero_mul, add_zero, sub_zero, zero_div]
      have hb_eq : A.1 0 1 = -(A.1 1 0)⁻¹ := by
        have := eq_inv_of_mul_eq_one_left (show (-A.1 0 1) * A.1 1 0 = 1 by linarith)
        linarith
      rw [hb_eq]; field_simp [hc_ne]
    have hden_pos : ∀ z : UpperHalfPlane, 0 < A.1 1 0 ^ 2 * Complex.normSq (z : ℂ) := fun z =>
      mul_pos (sq_pos_of_ne_zero hc_ne) (Complex.normSq_pos.mpr (by
        intro h0; have := congrArg Complex.im h0; simp at this; linarith [z.im_pos]))
    have h1 : ∀ z : UpperHalfPlane, (A • z : UpperHalfPlane) ∈ H0Neg ↔ z ∈ H0Pos := by
      intro z; show ((A • z : UpperHalfPlane) : ℂ).re < 0 ↔ 0 < (z : ℂ).re
      rw [hre z, div_neg_iff]
      have hp := hden_pos z
      constructor
      · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> linarith
      · intro h; right; exact ⟨by linarith, hp⟩
    have h2 : ∀ z : UpperHalfPlane, (A • z : UpperHalfPlane) ∈ H0Pos ↔ z ∈ H0Neg := by
      intro z; show 0 < ((A • z : UpperHalfPlane) : ℂ).re ↔ (z : ℂ).re < 0
      rw [hre z, div_pos_iff]
      have hp := hden_pos z
      constructor
      · rintro (⟨h, _⟩ | ⟨_, h⟩) <;> linarith
      · intro h; left; exact ⟨by linarith, hp⟩
    constructor <;> (ext w; constructor)
    · rintro ⟨z, hz, rfl⟩; exact (h1 z).mpr hz
    · intro hw; refine ⟨(toPSL A)⁻¹.1 w, (h1 _).mp ?_, psl_mul_inv_apply (toPSL A) w⟩
      have h' : (toPSL A).1 ((toPSL A)⁻¹.1 w) = w := psl_mul_inv_apply (toPSL A) w
      change (toPSL A).1 ((toPSL A)⁻¹.1 w) ∈ H0Neg; rwa [h']
    · rintro ⟨z, hz, rfl⟩; exact (h2 z).mpr hz
    · intro hw; refine ⟨(toPSL A)⁻¹.1 w, (h2 _).mp ?_, psl_mul_inv_apply (toPSL A) w⟩
      have h' : (toPSL A).1 ((toPSL A)⁻¹.1 w) = w := psl_mul_inv_apply (toPSL A) w
      change (toPSL A).1 ((toPSL A)⁻¹.1 w) ∈ H0Pos; rwa [h']

-- Standard involution S : z ↦ -1/z fixing L0 and swapping H0Pos/H0Neg
noncomputable def swapS : PSL2R := toPSL (sl2_mk 0 (-1) 1 0 (by norm_num))

lemma swapS_smul_coe (z : UpperHalfPlane) : (swapS.1 z : ℂ) = -(z : ℂ)⁻¹ := by
  change ((sl2_mk 0 (-1) 1 0 (by norm_num) • z : UpperHalfPlane) : ℂ) = _
  rw [sl2_smul_coe]
  simp only [sl2_mk, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg,
    zero_mul, add_zero, zero_add, one_mul, neg_div, one_div]

lemma swapS_sq : swapS * swapS = 1 := by
  apply Subtype.ext; ext z
  rw [psl_mul_apply, psl_one_apply, swapS_smul_coe, swapS_smul_coe]
  simp

lemma swapS_L0 : swapS.1 '' L0 = L0 := by
  ext z; simp only [Set.mem_image]; constructor
  · rintro ⟨w, hw, rfl⟩
    show (swapS.1 w : ℂ).re = 0
    rw [swapS_smul_coe, Complex.neg_re, Complex.inv_re]
    have hw' : w.re = 0 := hw
    simp [hw']
  · intro hz
    refine ⟨swapS.1 z, ?_, by rw [← psl_mul_apply, swapS_sq, psl_one_apply]⟩
    show (swapS.1 z : ℂ).re = 0
    rw [swapS_smul_coe, Complex.neg_re, Complex.inv_re]
    have hz' : z.re = 0 := hz
    simp [hz']

lemma swapS_halfplanes : swapS.1 '' H0Pos = H0Neg ∧ swapS.1 '' H0Neg = H0Pos := by
  rcases psl_preserves_L0_halfplanes swapS swapS_L0 with ⟨hP, _⟩ | hswap
  · exfalso
    let z0 : UpperHalfPlane := ⟨1 + Complex.I, by simp⟩
    have hmem : swapS.1 z0 ∈ H0Pos := by
      rw [← hP]; exact ⟨z0, by show 0 < (1 + Complex.I).re; simp, rfl⟩
    have hre : (swapS.1 z0 : ℂ).re < 0 := by
      rw [swapS_smul_coe, Complex.neg_re, Complex.inv_re]
      simp [z0, Complex.normSq_apply]
    linarith [show 0 < (swapS.1 z0 : ℂ).re from hmem]
  · exact hswap

-- Separation by a hyperbolic geodesic
def Separates (L : Set UpperHalfPlane) (p q : UpperHalfPlane) : Prop :=
  ∃ h : PSL2R, h.1 '' L0 = L ∧
    ((p ∈ h.1 '' H0Pos ∧ q ∈ h.1 '' H0Neg) ∨ (p ∈ h.1 '' H0Neg ∧ q ∈ h.1 '' H0Pos))

lemma separates_iff_of_eq {L : Set UpperHalfPlane} (h : PSL2R) (hL : h.1 '' L0 = L)
    {p q : UpperHalfPlane} :
    Separates L p q ↔
      (p ∈ h.1 '' H0Pos ∧ q ∈ h.1 '' H0Neg) ∨ (p ∈ h.1 '' H0Neg ∧ q ∈ h.1 '' H0Pos) := by
  constructor
  · rintro ⟨h', hL', hsep⟩
    have hpres : (h⁻¹ * h').1 '' L0 = L0 := by
      rw [psl_image_mul, hL', ← hL, psl_inv_image_image]
    have hmap : ∀ S : Set UpperHalfPlane, h'.1 '' S = h.1 '' ((h⁻¹ * h').1 '' S) := by
      intro S; rw [← psl_image_mul, mul_inv_cancel_left]
    rcases psl_preserves_L0_halfplanes (h⁻¹ * h') hpres with ⟨hP, hN⟩ | ⟨hP, hN⟩
    · rw [hmap H0Pos, hmap H0Neg, hP, hN] at hsep; exact hsep
    · rw [hmap H0Pos, hmap H0Neg, hP, hN] at hsep; exact hsep.symm
  · intro hsep; exact ⟨h, hL, hsep⟩

lemma separates_symm {L : Set UpperHalfPlane} {p q : UpperHalfPlane} :
    Separates L p q ↔ Separates L q p := by
  constructor <;>
    (rintro ⟨h, hL, h1 | h2⟩; exact ⟨h, hL, Or.inr ⟨h1.2, h1.1⟩⟩;
      exact ⟨h, hL, Or.inl ⟨h2.2, h2.1⟩⟩)

lemma separates_smul (g : PSL2R) {L : Set UpperHalfPlane} {p q : UpperHalfPlane} :
    Separates (g.1 '' L) (g.1 p) (g.1 q) ↔ Separates L p q := by
  constructor
  · rintro ⟨h, hL, hsep⟩
    have hL' : (g⁻¹ * h).1 '' L0 = L := by
      rw [psl_image_mul, hL, psl_inv_image_image]
    rw [separates_iff_of_eq (g⁻¹ * h) hL']
    have hmem : ∀ (S : Set UpperHalfPlane) (z : UpperHalfPlane),
        z ∈ (g⁻¹ * h).1 '' S ↔ g.1 z ∈ h.1 '' S := by
      intro S z; rw [psl_image_mul]
      constructor
      · rintro ⟨w, hw, rfl⟩; rwa [psl_mul_inv_apply]
      · intro hz; exact ⟨g.1 z, hz, psl_inv_mul_apply g z⟩
    rw [hmem, hmem, hmem, hmem]; exact hsep
  · rintro ⟨h, hL, hsep⟩
    refine ⟨g * h, ?_, ?_⟩
    · rw [psl_image_mul, hL]
    · have hmem : ∀ (S : Set UpperHalfPlane) (z : UpperHalfPlane),
          z ∈ h.1 '' S → g.1 z ∈ (g * h).1 '' S := by
        rintro S z ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
      rcases hsep with ⟨hp, hq⟩ | ⟨hp, hq⟩
      · exact Or.inl ⟨hmem _ _ hp, hmem _ _ hq⟩
      · exact Or.inr ⟨hmem _ _ hp, hmem _ _ hq⟩

lemma not_separates_left {L : Set UpperHalfPlane} {p q : UpperHalfPlane} (hp : p ∈ L) :
    ¬ Separates L p q := by
  rintro ⟨h, hL, hsep⟩
  rw [← hL] at hp
  obtain ⟨z, hz, rfl⟩ := hp
  have hmem : ∀ S : Set UpperHalfPlane, h.1 z ∈ h.1 '' S ↔ z ∈ S := fun S =>
    h.1.injective.mem_set_image
  rw [hmem, hmem] at hsep
  rcases hsep with ⟨hp', _⟩ | ⟨hp', _⟩
  · linarith [show (z : ℂ).re = 0 from hz, show 0 < (z : ℂ).re from hp']
  · linarith [show (z : ℂ).re = 0 from hz, show (z : ℂ).re < 0 from hp']

lemma not_separates_right {L : Set UpperHalfPlane} {p q : UpperHalfPlane} (hq : q ∈ L) :
    ¬ Separates L p q := fun h => not_separates_left hq (separates_symm.mp h)

-- Openness and connectedness of half-planes and geodesics
lemma isOpen_H0Pos : IsOpen H0Pos :=
  isOpen_lt continuous_const (Complex.continuous_re.comp continuous_induced_dom)

lemma isOpen_H0Neg : IsOpen H0Neg :=
  isOpen_lt (Complex.continuous_re.comp continuous_induced_dom) continuous_const

lemma isOpen_psl_image (h : PSL2R) {S : Set UpperHalfPlane} (hS : IsOpen S) :
    IsOpen (h.1 '' S) := by
  have himg : h.1 '' S = (h⁻¹.1 : UpperHalfPlane → UpperHalfPlane) ⁻¹' S := by
    ext z; simp only [Set.mem_image, Set.mem_preimage]; constructor
    · rintro ⟨w, hw, rfl⟩; rwa [psl_inv_mul_apply]
    · intro hz; exact ⟨h⁻¹.1 z, hz, psl_mul_inv_apply h z⟩
  rw [himg]; exact hS.preimage (continuous_psl h⁻¹)

lemma isPreconnected_L0 : IsPreconnected L0 := by
  let f : ℝ → UpperHalfPlane := fun y =>
    ⟨(Real.exp y : ℂ) * Complex.I, by
      show 0 < ((Real.exp y : ℂ) * Complex.I).im
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, zero_mul, add_zero]
      exact Real.exp_pos y⟩
  have hf_cont : Continuous f := by
    rw [continuous_induced_rng]
    exact (Complex.continuous_ofReal.comp Real.continuous_exp).mul continuous_const
  have hrange : f '' Set.univ = L0 := by
    rw [Set.image_univ]; ext z; simp only [Set.mem_range]; constructor
    · rintro ⟨y, rfl⟩; show ((Real.exp y : ℂ) * Complex.I).re = 0; simp
    · intro hz
      refine ⟨Real.log (z : ℂ).im, ?_⟩
      apply UpperHalfPlane.ext; apply Complex.ext
      · have hz' : z.re = 0 := hz; simp [f, hz']
      · dsimp [f]
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_one, zero_mul, add_zero]
        exact Real.exp_log z.im_pos
  rw [← hrange]
  exact isPreconnected_univ.image f hf_cont.continuousOn

lemma isPreconnected_H0Pos : IsPreconnected H0Pos := by
  have hconv : Convex ℝ {z : ℂ | 0 < z.re ∧ 0 < z.im} := by
    intro x hx y hy a b ha hb hab
    refine ⟨?_, ?_⟩
    · simp only [Complex.real_smul, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        rw [hb1]; simp [hy.1]
      · nlinarith [hx.1, hy.1]
    · simp only [Complex.real_smul, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        rw [hb1]; simp [hy.2]
      · nlinarith [hx.2, hy.2]
  have hconn := hconv.isPreconnected
  let lift : {z : ℂ | 0 < z.re ∧ 0 < z.im} → UpperHalfPlane := fun z => ⟨z.1, z.2.2⟩
  have hlift_cont : Continuous lift := by
    rw [continuous_induced_rng]; exact continuous_subtype_val
  have hrange : lift '' Set.univ = H0Pos := by
    rw [Set.image_univ]; ext w; simp only [Set.mem_range]; constructor
    · rintro ⟨⟨z, hz1, hz2⟩, rfl⟩; exact hz1
    · intro hw; exact ⟨⟨(w : ℂ), hw, w.im_pos⟩, UpperHalfPlane.ext rfl⟩
  rw [← hrange]
  have : PreconnectedSpace {z : ℂ | 0 < z.re ∧ 0 < z.im} :=
    isPreconnected_iff_preconnectedSpace.mp hconn
  exact isPreconnected_univ.image lift hlift_cont.continuousOn

lemma isPreconnected_H0Neg : IsPreconnected H0Neg := by
  rw [← swapS_halfplanes.1]
  exact isPreconnected_H0Pos.image swapS.1 (continuous_psl swapS).continuousOn

lemma isPreconnected_H0Pos_union_L0 : IsPreconnected (H0Pos ∪ L0) := by
  have hconv : Convex ℝ {z : ℂ | 0 ≤ z.re ∧ 0 < z.im} := by
    intro x hx y hy a b ha hb hab
    refine ⟨?_, ?_⟩
    · simp only [Complex.real_smul, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      nlinarith [hx.1, hy.1]
    · simp only [Complex.real_smul, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        rw [hb1]; simp [hy.2]
      · nlinarith [hx.2, hy.2]
  have hconn := hconv.isPreconnected
  let lift : {z : ℂ | 0 ≤ z.re ∧ 0 < z.im} → UpperHalfPlane := fun z => ⟨z.1, z.2.2⟩
  have hlift_cont : Continuous lift := by
    rw [continuous_induced_rng]; exact continuous_subtype_val
  have hrange : lift '' Set.univ = H0Pos ∪ L0 := by
    rw [Set.image_univ]; ext w; simp only [Set.mem_range, Set.mem_union]; constructor
    · rintro ⟨⟨z, hz1, hz2⟩, rfl⟩
      exact (lt_or_eq_of_le hz1).imp id Eq.symm
    · rintro (h | h)
      · exact ⟨⟨(w : ℂ), le_of_lt h, w.im_pos⟩, UpperHalfPlane.ext rfl⟩
      · exact ⟨⟨(w : ℂ), le_of_eq (show (w : ℂ).re = 0 from h).symm, w.im_pos⟩,
          UpperHalfPlane.ext rfl⟩
  rw [← hrange]
  have : PreconnectedSpace {z : ℂ | 0 ≤ z.re ∧ 0 < z.im} :=
    isPreconnected_iff_preconnectedSpace.mp hconn
  exact isPreconnected_univ.image lift hlift_cont.continuousOn

lemma isPreconnected_H0Neg_union_L0 : IsPreconnected (H0Neg ∪ L0) := by
  have hunion : swapS.1 '' (H0Pos ∪ L0) = H0Neg ∪ L0 := by
    rw [Set.image_union, swapS_halfplanes.1, swapS_L0]
  rw [← hunion]
  exact isPreconnected_H0Pos_union_L0.image swapS.1 (continuous_psl swapS).continuousOn

lemma preconnected_subset_halfplane {S : Set UpperHalfPlane} (hS : IsPreconnected S)
    {h : PSL2R} (hdisj : Disjoint S (h.1 '' L0)) :
    S ⊆ h.1 '' H0Pos ∨ S ⊆ h.1 '' H0Neg := by
  have hcov : S ⊆ h.1 '' H0Pos ∪ h.1 '' H0Neg := by
    intro z hz
    have hnot : z ∉ h.1 '' L0 := Set.disjoint_left.mp hdisj hz
    have hne : (h⁻¹.1 z : ℂ).re ≠ 0 := by
      intro hre; apply hnot
      exact ⟨h⁻¹.1 z, hre, psl_mul_inv_apply h z⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · right; exact ⟨h⁻¹.1 z, hlt, psl_mul_inv_apply h z⟩
    · left; exact ⟨h⁻¹.1 z, hgt, psl_mul_inv_apply h z⟩
  have hdisjPN : Disjoint (h.1 '' H0Pos) (h.1 '' H0Neg) :=
    Set.disjoint_left.mpr fun _ hP hN => not_mem_pos_and_neg h hP hN
  by_cases hP : (S ∩ h.1 '' H0Pos).Nonempty
  · left
    exact hS.subset_left_of_subset_union (isOpen_psl_image h isOpen_H0Pos)
      (isOpen_psl_image h isOpen_H0Neg) hdisjPN hcov hP
  · right
    intro z hz
    rcases hcov hz with h1 | h2
    · exact absurd ⟨z, hz, h1⟩ hP
    · exact h2

lemma sep_finite {Z : Set (Set UpperHalfPlane)}
    (hZ_geod : ∀ L ∈ Z, ∃ h : PSL2R, h.1 '' L0 = L)
    (hZ_locfin : ∀ K : Set UpperHalfPlane, IsCompact K → {L ∈ Z | (L ∩ K).Nonempty}.Finite)
    (p q : UpperHalfPlane) :
    {L ∈ Z | Separates L p q}.Finite := by
  let seg : C(unitInterval, UpperHalfPlane) :=
    ⟨fun t => ⟨((1 - (t : ℝ) : ℝ) : ℂ) * (p : ℂ) + ((t : ℝ) : ℂ) * (q : ℂ), by
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero]
        rcases eq_or_lt_of_le t.2.1 with ht0 | htpos
        · rw [← ht0]; simp [p.im_pos]
        · have hp : 0 < (p : ℂ).im := p.im_pos
          have hq : 0 < (q : ℂ).im := q.im_pos
          nlinarith [t.2.2]⟩, by
      rw [continuous_induced_rng]
      exact ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)).mul
        continuous_const).add
        ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)⟩
  let K : Set UpperHalfPlane := Set.range seg
  have hK_comp : IsCompact K := isCompact_range seg.continuous
  have hK_conn : IsPreconnected K := by
    dsimp only [K]; rw [← Set.image_univ]
    exact isPreconnected_univ.image seg seg.continuous.continuousOn
  have hpK : p ∈ K := ⟨0, UpperHalfPlane.ext (by
    show ((1 - (0 : ℝ) : ℝ) : ℂ) * (p : ℂ) + ((0 : ℝ) : ℂ) * (q : ℂ) = (p : ℂ); simp)⟩
  have hqK : q ∈ K := ⟨1, UpperHalfPlane.ext (by
    show ((1 - (1 : ℝ) : ℝ) : ℂ) * (p : ℂ) + ((1 : ℝ) : ℂ) * (q : ℂ) = (q : ℂ); simp)⟩
  refine (hZ_locfin K hK_comp).subset ?_
  rintro L ⟨hLZ, hsep⟩
  refine ⟨hLZ, ?_⟩
  obtain ⟨h, hL⟩ := hZ_geod L hLZ
  rw [separates_iff_of_eq h hL] at hsep
  by_contra hempty
  have hdisj : Disjoint K (h.1 '' L0) := by
    rw [hL, Set.disjoint_iff_inter_eq_empty, Set.inter_comm]
    exact Set.not_nonempty_iff_eq_empty.mp hempty
  rcases preconnected_subset_halfplane hK_conn hdisj with hsub | hsub
  · rcases hsep with ⟨_, hqN⟩ | ⟨hpN, _⟩
    · exact not_mem_pos_and_neg h (hsub hqK) hqN
    · exact not_mem_pos_and_neg h (hsub hpK) hpN
  · rcases hsep with ⟨hpP, _⟩ | ⟨_, hqP⟩
    · exact not_mem_pos_and_neg h hpP (hsub hpK)
    · exact not_mem_pos_and_neg h hqP (hsub hqK)

-- Strict total order on Sep w u
def SepLt (w : UpperHalfPlane) (L₁ L₂ : Set UpperHalfPlane) : Prop :=
  ∀ z ∈ L₂, Separates L₁ w z

lemma sepLt_irrefl (w : UpperHalfPlane) (L : Set UpperHalfPlane) (hL : L.Nonempty) :
    ¬ SepLt w L L := by
  intro h; obtain ⟨z, hz⟩ := hL; exact not_separates_right hz (h z hz)

lemma sepLt_smul (g : PSL2R) {w : UpperHalfPlane} {L₁ L₂ : Set UpperHalfPlane} :
    SepLt (g.1 w) (g.1 '' L₁) (g.1 '' L₂) ↔ SepLt w L₁ L₂ := by
  constructor
  · intro h z hz
    exact (separates_smul g).mp (h (g.1 z) ⟨z, hz, rfl⟩)
  · rintro h _ ⟨z, hz, rfl⟩
    exact (separates_smul g).mpr (h z hz)

lemma sepLt_trichotomy {w u : UpperHalfPlane} {L₁ L₂ : Set UpperHalfPlane}
    (h1 : Separates L₁ w u) (h2 : Separates L₂ w u) (hdisj : Disjoint L₁ L₂) :
    SepLt w L₁ L₂ ∨ SepLt w L₂ L₁ := by
  obtain ⟨h₁, hL₁, hsep₁⟩ := h1
  obtain ⟨h₂, hL₂, hsep₂⟩ := h2
  have hL2_conn : IsPreconnected L₂ := by
    rw [← hL₂]; exact isPreconnected_L0.image h₂.1 (continuous_psl h₂).continuousOn
  have hdisj21 : Disjoint L₂ (h₁.1 '' L0) := by rw [hL₁]; exact hdisj.symm
  rcases hsep₁ with ⟨hwP, huN⟩ | ⟨hwN, huP⟩
  · rcases preconnected_subset_halfplane hL2_conn hdisj21 with hsubP | hsubN
    · right
      have hconn : IsPreconnected (h₁.1 '' (H0Neg ∪ L0)) :=
        isPreconnected_H0Neg_union_L0.image h₁.1 (continuous_psl h₁).continuousOn
      have hdisjU : Disjoint (h₁.1 '' (H0Neg ∪ L0)) (h₂.1 '' L0) := by
        rw [hL₂, Set.disjoint_left]
        exact fun z hz hz2 => not_mem_negL0_and_pos h₁ hz (hsubP hz2)
      have hu_mem : u ∈ h₁.1 '' (H0Neg ∪ L0) := by
        obtain ⟨a, ha, rfl⟩ := huN; exact ⟨a, Or.inl ha, rfl⟩
      have hL1_sub : L₁ ⊆ h₁.1 '' (H0Neg ∪ L0) := by
        rw [← hL₁]; exact Set.image_mono Set.subset_union_right
      intro z hz
      rw [separates_iff_of_eq h₂ hL₂]
      rcases preconnected_subset_halfplane hconn hdisjU with hU | hU
      · rcases hsep₂ with ⟨_, hu2N⟩ | ⟨hw2N, _⟩
        · exact absurd hu2N (fun h => not_mem_pos_and_neg h₂ (hU hu_mem) h)
        · exact Or.inr ⟨hw2N, hU (hL1_sub hz)⟩
      · rcases hsep₂ with ⟨hw2P, _⟩ | ⟨_, hu2P⟩
        · exact Or.inl ⟨hw2P, hU (hL1_sub hz)⟩
        · exact absurd hu2P (fun h => not_mem_pos_and_neg h₂ h (hU hu_mem))
    · left
      intro z hz; rw [separates_iff_of_eq h₁ hL₁]; exact Or.inl ⟨hwP, hsubN hz⟩
  · rcases preconnected_subset_halfplane hL2_conn hdisj21 with hsubP | hsubN
    · left
      intro z hz; rw [separates_iff_of_eq h₁ hL₁]; exact Or.inr ⟨hwN, hsubP hz⟩
    · right
      have hconn : IsPreconnected (h₁.1 '' (H0Pos ∪ L0)) :=
        isPreconnected_H0Pos_union_L0.image h₁.1 (continuous_psl h₁).continuousOn
      have hdisjU : Disjoint (h₁.1 '' (H0Pos ∪ L0)) (h₂.1 '' L0) := by
        rw [hL₂, Set.disjoint_left]
        exact fun z hz hz2 => not_mem_posL0_and_neg h₁ hz (hsubN hz2)
      have hu_mem : u ∈ h₁.1 '' (H0Pos ∪ L0) := by
        obtain ⟨a, ha, rfl⟩ := huP; exact ⟨a, Or.inl ha, rfl⟩
      have hL1_sub : L₁ ⊆ h₁.1 '' (H0Pos ∪ L0) := by
        rw [← hL₁]; exact Set.image_mono Set.subset_union_right
      intro z hz
      rw [separates_iff_of_eq h₂ hL₂]
      rcases preconnected_subset_halfplane hconn hdisjU with hU | hU
      · rcases hsep₂ with ⟨_, hu2N⟩ | ⟨hw2N, _⟩
        · exact absurd hu2N (fun h => not_mem_pos_and_neg h₂ (hU hu_mem) h)
        · exact Or.inr ⟨hw2N, hU (hL1_sub hz)⟩
      · rcases hsep₂ with ⟨hw2P, _⟩ | ⟨_, hu2P⟩
        · exact Or.inl ⟨hw2P, hU (hL1_sub hz)⟩
        · exact absurd hu2P (fun h => not_mem_pos_and_neg h₂ h (hU hu_mem))

lemma sepLt_trans {w : UpperHalfPlane} {L₁ L₂ L₃ : Set UpperHalfPlane}
    (h1g : ∃ h : PSL2R, h.1 '' L0 = L₁) (h2g : ∃ h : PSL2R, h.1 '' L0 = L₂)
    (h12 : SepLt w L₁ L₂) (h23 : SepLt w L₂ L₃) :
    SepLt w L₁ L₃ := by
  obtain ⟨h₁, hL₁⟩ := h1g
  obtain ⟨h₂, hL₂⟩ := h2g
  have h2ne : L₂.Nonempty :=
    ⟨h₂.1 (iPt 1 one_pos), hL₂ ▸ ⟨iPt 1 one_pos, iPt_mem_L0 1 one_pos, rfl⟩⟩
  obtain ⟨z₂, hz₂⟩ := h2ne
  have hsep12 := (separates_iff_of_eq h₁ hL₁).mp (h12 z₂ hz₂)
  intro z₃ hz₃
  have hsep23 := (separates_iff_of_eq h₂ hL₂).mp (h23 z₃ hz₃)
  rw [separates_iff_of_eq h₁ hL₁]
  rcases hsep12 with ⟨hwP, _⟩ | ⟨hwN, _⟩
  · have hdisjW : Disjoint (h₁.1 '' (H0Pos ∪ L0)) (h₂.1 '' L0) := by
      rw [hL₂, Set.disjoint_left]
      intro z hz hzL2
      rcases (separates_iff_of_eq h₁ hL₁).mp (h12 z hzL2) with ⟨_, hzN⟩ | ⟨hwN', _⟩
      · exact not_mem_posL0_and_neg h₁ hz hzN
      · exact not_mem_pos_and_neg h₁ hwP hwN'
    have hconnW : IsPreconnected (h₁.1 '' (H0Pos ∪ L0)) :=
      isPreconnected_H0Pos_union_L0.image h₁.1 (continuous_psl h₁).continuousOn
    have hw_mem : w ∈ h₁.1 '' (H0Pos ∪ L0) := by
      obtain ⟨a, ha, rfl⟩ := hwP; exact ⟨a, Or.inl ha, rfl⟩
    have hz3_notin : z₃ ∉ h₁.1 '' (H0Pos ∪ L0) := by
      intro hz3W
      rcases preconnected_subset_halfplane hconnW hdisjW with hsub | hsub
      · rcases hsep23 with ⟨_, hz3N⟩ | ⟨hw2N, _⟩
        · exact not_mem_pos_and_neg h₂ (hsub hz3W) hz3N
        · exact not_mem_pos_and_neg h₂ (hsub hw_mem) hw2N
      · rcases hsep23 with ⟨hw2P, _⟩ | ⟨_, hz3P⟩
        · exact not_mem_pos_and_neg h₂ hw2P (hsub hw_mem)
        · exact not_mem_pos_and_neg h₂ hz3P (hsub hz3W)
    have hz3N : z₃ ∈ h₁.1 '' H0Neg := by
      refine ⟨h₁⁻¹.1 z₃, ?_, psl_mul_inv_apply h₁ z₃⟩
      show (h₁⁻¹.1 z₃ : ℂ).re < 0
      by_contra hge; push Not at hge
      apply hz3_notin
      refine ⟨h₁⁻¹.1 z₃, ?_, psl_mul_inv_apply h₁ z₃⟩
      exact (lt_or_eq_of_le hge).imp id Eq.symm
    exact Or.inl ⟨hwP, hz3N⟩
  · have hdisjW : Disjoint (h₁.1 '' (H0Neg ∪ L0)) (h₂.1 '' L0) := by
      rw [hL₂, Set.disjoint_left]
      intro z hz hzL2
      rcases (separates_iff_of_eq h₁ hL₁).mp (h12 z hzL2) with ⟨hwP', _⟩ | ⟨_, hzP⟩
      · exact not_mem_pos_and_neg h₁ hwP' hwN
      · exact not_mem_negL0_and_pos h₁ hz hzP
    have hconnW : IsPreconnected (h₁.1 '' (H0Neg ∪ L0)) :=
      isPreconnected_H0Neg_union_L0.image h₁.1 (continuous_psl h₁).continuousOn
    have hw_mem : w ∈ h₁.1 '' (H0Neg ∪ L0) := by
      obtain ⟨a, ha, rfl⟩ := hwN; exact ⟨a, Or.inl ha, rfl⟩
    have hz3_notin : z₃ ∉ h₁.1 '' (H0Neg ∪ L0) := by
      intro hz3W
      rcases preconnected_subset_halfplane hconnW hdisjW with hsub | hsub
      · rcases hsep23 with ⟨_, hz3N⟩ | ⟨hw2N, _⟩
        · exact not_mem_pos_and_neg h₂ (hsub hz3W) hz3N
        · exact not_mem_pos_and_neg h₂ (hsub hw_mem) hw2N
      · rcases hsep23 with ⟨hw2P, _⟩ | ⟨_, hz3P⟩
        · exact not_mem_pos_and_neg h₂ hw2P (hsub hw_mem)
        · exact not_mem_pos_and_neg h₂ hz3P (hsub hz3W)
    have hz3P : z₃ ∈ h₁.1 '' H0Pos := by
      refine ⟨h₁⁻¹.1 z₃, ?_, psl_mul_inv_apply h₁ z₃⟩
      show 0 < (h₁⁻¹.1 z₃ : ℂ).re
      by_contra hle; push Not at hle
      apply hz3_notin
      refine ⟨h₁⁻¹.1 z₃, ?_, psl_mul_inv_apply h₁ z₃⟩
      exact lt_or_eq_of_le hle
    exact Or.inr ⟨hwN, hz3P⟩

-- Abstract Rank Lemma on a Finset with a strict total order
lemma rank_eq_imp_eq {α : Type*} [DecidableEq α] (S : Finset α) (lt : α → α → Prop)
    [DecidableRel lt]
    (hirr : ∀ a ∈ S, ¬ lt a a)
    (htrans : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, lt a b → lt b c → lt a c)
    (htrich : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → lt a b ∨ lt b a)
    {x y : α} (hx : x ∈ S) (hy : y ∈ S)
    (hcard : (S.filter (fun z => lt z x)).card = (S.filter (fun z => lt z y)).card) :
    x = y := by
  by_contra hne
  rcases htrich x hx y hy hne with hxy | hyx
  · have hss : S.filter (fun z => lt z x) ⊂ S.filter (fun z => lt z y) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun z hz => ?_, fun heq => ?_⟩
      · rw [Finset.mem_filter] at hz ⊢
        exact ⟨hz.1, htrans z hz.1 x hx y hy hz.2 hxy⟩
      · have : x ∈ S.filter (fun z => lt z y) := Finset.mem_filter.mpr ⟨hx, hxy⟩
        rw [← heq, Finset.mem_filter] at this
        exact hirr x hx this.2
    exact (Finset.card_lt_card hss).ne hcard
  · have hss : S.filter (fun z => lt z y) ⊂ S.filter (fun z => lt z x) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun z hz => ?_, fun heq => ?_⟩
      · rw [Finset.mem_filter] at hz ⊢
        exact ⟨hz.1, htrans z hz.1 y hy x hx hz.2 hyx⟩
      · have : y ∈ S.filter (fun z => lt z x) := Finset.mem_filter.mpr ⟨hy, hyx⟩
        rw [← heq, Finset.mem_filter] at this
        exact hirr y hy this.2
    exact (Finset.card_lt_card hss).ne hcard.symm

-- =========================================================================
-- Section C: Transverse geodesics crossing L0, heightL, PosSide / NegSide
-- =========================================================================

lemma geod_crossing_L0_oriented {L : Set UpperHalfPlane}
    (hgeod : ∃ h : PSL2R, h.1 '' L0 = L) (hne : L ≠ L0) (hint : (L ∩ L0).Nonempty) :
    ∃ (yL : ℝ) (hyL : 0 < yL) (h' : PSL2R),
      h'.1 '' L0 = L ∧
      iPt yL hyL ∈ L ∧
      (∀ (y : ℝ) (hy : 0 < y), iPt y hy ∈ L ↔ y = yL) ∧
      (∀ (y : ℝ) (hy : 0 < y), yL < y → iPt y hy ∈ h'.1 '' H0Pos) ∧
      (∀ (y : ℝ) (hy : 0 < y), y < yL → iPt y hy ∈ h'.1 '' H0Neg) := by
  obtain ⟨h, hL⟩ := hgeod
  obtain ⟨A, hA⟩ := MonoidHom.rangeRestrict_surjective _ h
  have hA_eq : toPSL A = h := hA
  set a := A.1 0 0; set b := A.1 0 1; set c := A.1 1 0; set d := A.1 1 1
  have hdet : a * d - b * c = 1 := sl2_det A
  obtain ⟨z0, hz0L, hz0L0⟩ := hint
  set yL : ℝ := (z0 : ℂ).im
  have hyL : 0 < yL := z0.im_pos
  have hz0_eq : z0 = iPt yL hyL := mem_L0_eq_iPt hz0L0
  have hyL_mem : iPt yL hyL ∈ L := hz0_eq ▸ hz0L
  -- Compute Re(A⁻¹ • iPt y hy)
  have hinv_re : ∀ (y : ℝ) (hy : 0 < y),
      ((A⁻¹ • iPt y hy : UpperHalfPlane) : ℂ).re =
        (-c * d * y ^ 2 - a * b) /
          Complex.normSq (((-c : ℝ) : ℂ) * ((y : ℂ) * Complex.I) + (a : ℂ)) := by
    intro y hy
    have h00 : (A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ).1 0 0 = d := by
      rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]; rfl
    have h01 : (A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ).1 0 1 = -b := by
      rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]; rfl
    have h10 : (A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ).1 1 0 = -c := by
      rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]; rfl
    have h11 : (A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ).1 1 1 = a := by
      rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]; rfl
    rw [sl2_smul_coe, h00, h01, h10, h11, iPt_coe, Complex.div_re, ← add_div]
    congr 1
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_neg, Complex.neg_re, Complex.neg_im]
    ring
  have hden_pos : ∀ (y : ℝ) (hy : 0 < y),
      0 < Complex.normSq (((-c : ℝ) : ℂ) * ((y : ℂ) * Complex.I) + (a : ℂ)) := by
    intro y hy
    refine Complex.normSq_pos.mpr ?_
    have h10 : (A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ).1 1 0 = -c := by
      rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]; rfl
    have h11 : (A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ).1 1 1 = a := by
      rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]; rfl
    simpa [h10, h11, iPt_coe] using sl2_denom_ne_zero A⁻¹ (iPt y hy)
  -- At yL, A⁻¹ • iPt yL hyL ∈ L0, so -c*d*yL^2 - a*b = 0
  have hrel : -c * d * yL ^ 2 - a * b = 0 := by
    have hmem0 : (A⁻¹ • iPt yL hyL : UpperHalfPlane) ∈ L0 := by
      rw [← hL, ← hA_eq] at hyL_mem
      obtain ⟨w, hw, hweq⟩ := hyL_mem
      have h1 : (toPSL A)⁻¹.1 (iPt yL hyL) = w := by
        rw [← hweq, psl_inv_mul_apply]
      have h2 : (A⁻¹ • iPt yL hyL : UpperHalfPlane) = (toPSL A)⁻¹.1 (iPt yL hyL) := by
        rw [← map_inv]; rfl
      rwa [h2, h1]
    have hre0 : ((A⁻¹ • iPt yL hyL : UpperHalfPlane) : ℂ).re = 0 := hmem0
    rw [hinv_re yL hyL, div_eq_zero_iff] at hre0
    exact hre0.resolve_right (ne_of_gt (hden_pos yL hyL))
  -- Show c * d ≠ 0 (otherwise A preserves L0, contradicting L ≠ L0)
  have hcd_ne : c * d ≠ 0 := by
    intro hcd0
    have hab0 : a * b = 0 := by
      have h1 : -c * d * yL ^ 2 = -(c * d) * yL ^ 2 := by ring
      rw [h1, hcd0] at hrel; linarith
    have hpres : h.1 '' L0 = L0 := by
      rw [← hA_eq]
      rcases mul_eq_zero.mp hcd0 with hc0 | hd0
      · have hd_ne : d ≠ 0 := by intro hd0; rw [hc0, hd0] at hdet; norm_num at hdet
        have ha_ne : a ≠ 0 := by intro ha0; rw [ha0, hc0] at hdet; norm_num at hdet
        have hb0 : b = 0 := (mul_eq_zero.mp hab0).resolve_left ha_ne
        have hb0' : A.1 0 1 = 0 := hb0; have hc0' : A.1 1 0 = 0 := hc0
        ext z; simp only [Set.mem_image]; constructor
        · rintro ⟨w, hw, rfl⟩
          show ((A • w : UpperHalfPlane) : ℂ).re = 0
          have hw' : w.re = 0 := hw
          rw [sl2_smul_coe, hb0', hc0']; simp [Complex.div_re, hw']
        · intro hz
          have hz' : z.re = 0 := hz
          refine ⟨(A⁻¹ • z : UpperHalfPlane), ?_, by change A • (A⁻¹ • z) = z; simp⟩
          show ((A⁻¹ • z : UpperHalfPlane) : ℂ).re = 0
          have h01 : (A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ).1 0 1 = 0 := by
            rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]; simp [hb0']
          have h10 : (A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ).1 1 0 = 0 := by
            rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]; simp [hc0']
          rw [sl2_smul_coe, h01, h10]; simp [Complex.div_re, hz']
      · have hc_ne : c ≠ 0 := by intro hc0; rw [hc0, hd0] at hdet; norm_num at hdet
        have hb_ne : b ≠ 0 := by intro hb0; rw [hb0, hd0] at hdet; norm_num at hdet
        have ha0 : a = 0 := (mul_eq_zero.mp hab0).resolve_right hb_ne
        have ha0' : A.1 0 0 = 0 := ha0; have hd0' : A.1 1 1 = 0 := hd0
        ext z; simp only [Set.mem_image]; constructor
        · rintro ⟨w, hw, rfl⟩
          show ((A • w : UpperHalfPlane) : ℂ).re = 0
          have hw' : w.re = 0 := hw
          rw [sl2_smul_coe, ha0', hd0']; simp [Complex.div_re, hw']
        · intro hz
          have hz' : z.re = 0 := hz
          refine ⟨(A⁻¹ • z : UpperHalfPlane), ?_, by change A • (A⁻¹ • z) = z; simp⟩
          show ((A⁻¹ • z : UpperHalfPlane) : ℂ).re = 0
          have h00 : (A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ).1 0 0 = 0 := by
            rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]; simp [hd0']
          have h11 : (A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ).1 1 1 = 0 := by
            rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]; simp [ha0']
          rw [sl2_smul_coe, h00, h11]; simp [Complex.div_re, hz']
    exact hne (hL.symm.trans hpres)
  -- Numerator identity: -c*d*y^2 - a*b = (-c*d)*(y - yL)*(y + yL)
  have hnum_eq : ∀ y : ℝ, -c * d * y ^ 2 - a * b = (-c * d) * (y - yL) * (y + yL) := by
    intro y; linear_combination hrel
  have huniq : ∀ (y : ℝ) (hy : 0 < y), iPt y hy ∈ L ↔ y = yL := by
    intro y hy; constructor
    · intro hmem
      have hmem0 : (A⁻¹ • iPt y hy : UpperHalfPlane) ∈ L0 := by
        rw [← hL, ← hA_eq] at hmem
        obtain ⟨w, hw, hweq⟩ := hmem
        have h1 : (toPSL A)⁻¹.1 (iPt y hy) = w := by rw [← hweq, psl_inv_mul_apply]
        have h2 : (A⁻¹ • iPt y hy : UpperHalfPlane) = (toPSL A)⁻¹.1 (iPt y hy) := by
          rw [← map_inv]; rfl
        rwa [h2, h1]
      have hre0 : ((A⁻¹ • iPt y hy : UpperHalfPlane) : ℂ).re = 0 := hmem0
      rw [hinv_re y hy, hnum_eq y, div_eq_zero_iff] at hre0
      have hz := hre0.resolve_right (ne_of_gt (hden_pos y hy))
      have h1 := (mul_eq_zero.mp hz).resolve_right (by linarith : y + yL ≠ 0)
      have h2 := (mul_eq_zero.mp h1).resolve_left (by intro h0; apply hcd_ne; linarith)
      linarith
    · rintro rfl; exact hyL_mem
  have hAinv_mem : ∀ (S : Set UpperHalfPlane) (z : UpperHalfPlane),
      (A⁻¹ • z : UpperHalfPlane) ∈ S → z ∈ h.1 '' S := by
    intro S z hz
    refine ⟨(A⁻¹ • z : UpperHalfPlane), hz, ?_⟩
    rw [← hA_eq]; change A • (A⁻¹ • z) = z; simp
  rcases lt_or_gt_of_ne (show -c * d ≠ 0 from by intro h0; apply hcd_ne; linarith) with hneg | hpos
  · -- Take h' = h * swapS
    refine ⟨yL, hyL, h * swapS, ?_, hyL_mem, huniq, ?_, ?_⟩
    · rw [psl_image_mul, swapS_L0, hL]
    · intro y hy hgt
      rw [psl_image_mul, swapS_halfplanes.1]
      apply hAinv_mem H0Neg
      show ((A⁻¹ • iPt y hy : UpperHalfPlane) : ℂ).re < 0
      rw [hinv_re y hy, hnum_eq y]
      exact div_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg (by linarith)) (by linarith))
        (hden_pos y hy)
    · intro y hy hlt
      rw [psl_image_mul, swapS_halfplanes.2]
      apply hAinv_mem H0Pos
      show 0 < ((A⁻¹ • iPt y hy : UpperHalfPlane) : ℂ).re
      rw [hinv_re y hy, hnum_eq y]
      exact div_pos
        (mul_pos (mul_pos_of_neg_of_neg hneg (by linarith)) (by linarith))
        (hden_pos y hy)
  · -- Take h' = h
    refine ⟨yL, hyL, h, hL, hyL_mem, huniq, ?_, ?_⟩
    · intro y hy hgt
      apply hAinv_mem H0Pos
      show 0 < ((A⁻¹ • iPt y hy : UpperHalfPlane) : ℂ).re
      rw [hinv_re y hy, hnum_eq y]
      exact div_pos
        (mul_pos (mul_pos hpos (by linarith)) (by linarith))
        (hden_pos y hy)
    · intro y hy hlt
      apply hAinv_mem H0Neg
      show ((A⁻¹ • iPt y hy : UpperHalfPlane) : ℂ).re < 0
      rw [hinv_re y hy, hnum_eq y]
      exact div_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hpos (by linarith)) (by linarith))
        (hden_pos y hy)

def HasHeight (L : Set UpperHalfPlane) (y : ℝ) : Prop :=
  ∃ hy : 0 < y, iPt y hy ∈ L

noncomputable def heightL (L : Set UpperHalfPlane) : ℝ :=
  Classical.epsilon (HasHeight L)

def PosSide (L : Set UpperHalfPlane) : Set UpperHalfPlane :=
  {z | ∃ (h : PSL2R) (hy : 0 < heightL L + 1),
    h.1 '' L0 = L ∧ iPt (heightL L + 1) hy ∈ h.1 '' H0Pos ∧ z ∈ h.1 '' H0Pos}

def NegSide (L : Set UpperHalfPlane) : Set UpperHalfPlane :=
  {z | ∃ (h : PSL2R) (hy : 0 < heightL L + 1),
    h.1 '' L0 = L ∧ iPt (heightL L + 1) hy ∈ h.1 '' H0Pos ∧ z ∈ h.1 '' H0Neg}

lemma heightL_pos_and_mem {L : Set UpperHalfPlane}
    (hgeod : ∃ h : PSL2R, h.1 '' L0 = L) (hne : L ≠ L0) (hint : (L ∩ L0).Nonempty) :
    0 < heightL L ∧ ∃ hy : 0 < heightL L, iPt (heightL L) hy ∈ L := by
  obtain ⟨yL, hyL, _, _, hyL_mem, _, _, _⟩ := geod_crossing_L0_oriented hgeod hne hint
  have hex : ∃ y, HasHeight L y := ⟨yL, hyL, hyL_mem⟩
  have hspec := Classical.epsilon_spec hex
  exact ⟨hspec.1, hspec⟩

lemma heightL_eq_of_mem {L : Set UpperHalfPlane}
    (hgeod : ∃ h : PSL2R, h.1 '' L0 = L) (hne : L ≠ L0) (hint : (L ∩ L0).Nonempty)
    {y : ℝ} (hy : 0 < y) (hmem : iPt y hy ∈ L) :
    heightL L = y := by
  obtain ⟨yL, hyL, _, _, hyL_mem, huniq, _, _⟩ := geod_crossing_L0_oriented hgeod hne hint
  have h1 : y = yL := (huniq y hy).mp hmem
  obtain ⟨hy0, hmem0⟩ := (heightL_pos_and_mem hgeod hne hint).2
  have h2 : heightL L = yL := (huniq (heightL L) hy0).mp hmem0
  exact h2.trans h1.symm

lemma posSide_negSide_eq_frame {L : Set UpperHalfPlane}
    (hgeod : ∃ h : PSL2R, h.1 '' L0 = L) (hne : L ≠ L0) (hint : (L ∩ L0).Nonempty) :
    ∃ h' : PSL2R, h'.1 '' L0 = L ∧ PosSide L = h'.1 '' H0Pos ∧ NegSide L = h'.1 '' H0Neg ∧
      (∀ (y : ℝ) (hy : 0 < y), heightL L < y → iPt y hy ∈ PosSide L) ∧
      (∀ (y : ℝ) (hy : 0 < y), y < heightL L → iPt y hy ∈ NegSide L) := by
  obtain ⟨yL, hyL, h', h'L, hyL_mem, _, hpos, hneg⟩ := geod_crossing_L0_oriented hgeod hne hint
  have hEq : heightL L = yL := heightL_eq_of_mem hgeod hne hint hyL hyL_mem
  have hp1 : 0 < heightL L + 1 := by linarith
  have hi1 : iPt (heightL L + 1) hp1 ∈ h'.1 '' H0Pos := hpos _ hp1 (by linarith)
  have hframe_eq : ∀ h : PSL2R, h.1 '' L0 = L →
      iPt (heightL L + 1) hp1 ∈ h.1 '' H0Pos →
      h.1 '' H0Pos = h'.1 '' H0Pos ∧ h.1 '' H0Neg = h'.1 '' H0Neg := by
    intro h hL hi
    have hpres : (h'⁻¹ * h).1 '' L0 = L0 := by
      rw [psl_image_mul, hL, ← h'L, psl_inv_image_image]
    have hmap : ∀ S, h.1 '' S = h'.1 '' ((h'⁻¹ * h).1 '' S) := by
      intro S; rw [← psl_image_mul, mul_inv_cancel_left]
    rcases psl_preserves_L0_halfplanes (h'⁻¹ * h) hpres with ⟨hP, hN⟩ | ⟨hP, _⟩
    · exact ⟨by rw [hmap, hP], by rw [hmap, hN]⟩
    · exfalso
      rw [hmap H0Pos, hP] at hi
      exact not_mem_pos_and_neg h' hi1 hi
  have hPos : PosSide L = h'.1 '' H0Pos := by
    ext z; constructor
    · rintro ⟨h, _, hL, hi, hz⟩
      exact (hframe_eq h hL hi).1 ▸ hz
    · intro hz; exact ⟨h', hp1, h'L, hi1, hz⟩
  have hNeg : NegSide L = h'.1 '' H0Neg := by
    ext z; constructor
    · rintro ⟨h, _, hL, hi, hz⟩
      exact (hframe_eq h hL hi).2 ▸ hz
    · intro hz; exact ⟨h', hp1, h'L, hi1, hz⟩
  refine ⟨h', h'L, hPos, hNeg, ?_, ?_⟩
  · intro y hy hgt; rw [hPos]; exact hpos y hy (by linarith)
  · intro y hy hlt; rw [hNeg]; exact hneg y hy (by linarith)

lemma separates_iff_posSide_negSide {L : Set UpperHalfPlane}
    (hgeod : ∃ h : PSL2R, h.1 '' L0 = L) (hne : L ≠ L0) (hint : (L ∩ L0).Nonempty)
    {p q : UpperHalfPlane} :
    Separates L p q ↔ (p ∈ PosSide L ∧ q ∈ NegSide L) ∨ (p ∈ NegSide L ∧ q ∈ PosSide L) := by
  obtain ⟨h', h'L, hP, hN, _, _⟩ := posSide_negSide_eq_frame hgeod hne hint
  rw [separates_iff_of_eq h' h'L, hP, hN]

lemma mem_posSide_or_negSide {L : Set UpperHalfPlane}
    (hgeod : ∃ h : PSL2R, h.1 '' L0 = L) (hne : L ≠ L0) (hint : (L ∩ L0).Nonempty)
    {p : UpperHalfPlane} (hp : p ∉ L) :
    p ∈ PosSide L ∨ p ∈ NegSide L := by
  obtain ⟨h', h'L, hP, hN, _, _⟩ := posSide_negSide_eq_frame hgeod hne hint
  rw [hP, hN]
  have hne0 : (h'⁻¹.1 p : ℂ).re ≠ 0 := by
    intro h0; apply hp; rw [← h'L]; exact ⟨h'⁻¹.1 p, h0, psl_mul_inv_apply h' p⟩
  rcases lt_or_gt_of_ne hne0 with hlt | hgt
  · right; exact ⟨h'⁻¹.1 p, hlt, psl_mul_inv_apply h' p⟩
  · left; exact ⟨h'⁻¹.1 p, hgt, psl_mul_inv_apply h' p⟩

lemma disjoint_posSide_negSide {L : Set UpperHalfPlane}
    (hgeod : ∃ h : PSL2R, h.1 '' L0 = L) (hne : L ≠ L0) (hint : (L ∩ L0).Nonempty) :
    Disjoint (PosSide L) (NegSide L) := by
  obtain ⟨h', _, hP, hN, _, _⟩ := posSide_negSide_eq_frame hgeod hne hint
  rw [hP, hN, Set.disjoint_left]
  exact fun _ hp hn => not_mem_pos_and_neg h' hp hn

lemma dilPSL_zpow_preserves_L0 (lam : ℝ) (hlam : lam ≠ 0) (m : ℤ) :
    ((dilPSL lam hlam) ^ m).1 '' L0 = L0 := by
  ext z; simp only [Set.mem_image]; constructor
  · rintro ⟨w, hw, rfl⟩
    show (((dilPSL lam hlam) ^ m).1 w : ℂ).re = 0
    rw [dilPSL_zpow_smul_coe, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    have hw' : (w : ℂ).re = 0 := hw; rw [hw', mul_zero]
  · intro hz
    refine ⟨((dilPSL lam hlam) ^ (-m)).1 z, ?_, ?_⟩
    · show (((dilPSL lam hlam) ^ (-m)).1 z : ℂ).re = 0
      rw [dilPSL_zpow_smul_coe, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
      have hz' : (z : ℂ).re = 0 := hz; rw [hz', mul_zero]
    · rw [← psl_mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, psl_one_apply]

lemma dilPSL_zpow_heightL {L : Set UpperHalfPlane}
    (hgeod : ∃ h : PSL2R, h.1 '' L0 = L) (hne : L ≠ L0) (hint : (L ∩ L0).Nonempty)
    (lam : ℝ) (hlam : lam ≠ 0) (m : ℤ) :
    let g := (dilPSL lam hlam) ^ m
    (∃ h : PSL2R, h.1 '' L0 = g.1 '' L) ∧ g.1 '' L ≠ L0 ∧ (g.1 '' L ∩ L0).Nonempty ∧
    heightL (g.1 '' L) = (lam ^ 2) ^ m * heightL L ∧
    g.1 '' PosSide L = PosSide (g.1 '' L) ∧
    g.1 '' NegSide L = NegSide (g.1 '' L) := by
  intro g
  have hgeod' : ∃ h : PSL2R, h.1 '' L0 = g.1 '' L := by
    obtain ⟨h, hL⟩ := hgeod; exact ⟨g * h, by rw [psl_image_mul, hL]⟩
  have hne' : g.1 '' L ≠ L0 := by
    intro heq; apply hne
    have h1 := congrArg (fun S => g⁻¹.1 '' S) heq
    change g⁻¹.1 '' (g.1 '' L) = g⁻¹.1 '' L0 at h1
    rw [psl_inv_image_image] at h1
    have hinvL0 : g⁻¹.1 '' L0 = L0 := by
      have : g⁻¹ = (dilPSL lam hlam) ^ (-m) := by simp [g]
      rw [this]; exact dilPSL_zpow_preserves_L0 lam hlam (-m)
    exact h1.trans hinvL0
  obtain ⟨hyL, hmemL⟩ := (heightL_pos_and_mem hgeod hne hint).2
  have hy' : 0 < (lam ^ 2) ^ m * heightL L :=
    mul_pos (zpow_pos (sq_pos_of_ne_zero hlam) m) hyL
  have hmem' : iPt ((lam ^ 2) ^ m * heightL L) hy' ∈ g.1 '' L := by
    refine ⟨iPt (heightL L) hyL, hmemL, ?_⟩
    exact dilPSL_zpow_iPt lam hlam m (heightL L) hyL
  have hint' : (g.1 '' L ∩ L0).Nonempty := ⟨_, hmem', iPt_mem_L0 _ hy'⟩
  have hht : heightL (g.1 '' L) = (lam ^ 2) ^ m * heightL L :=
    heightL_eq_of_mem hgeod' hne' hint' hy' hmem'
  obtain ⟨h₁, h₁L, h₁P, h₁N, h₁pos, _⟩ := posSide_negSide_eq_frame hgeod hne hint
  obtain ⟨h₂, h₂L, h₂P, h₂N, h₂pos, _⟩ := posSide_negSide_eq_frame hgeod' hne' hint'
  have hpres : (h₂⁻¹ * (g * h₁)).1 '' L0 = L0 := by
    rw [psl_image_mul, psl_image_mul, h₁L, ← h₂L, psl_inv_image_image]
  have hmap : ∀ S, (g * h₁).1 '' S = h₂.1 '' ((h₂⁻¹ * (g * h₁)).1 '' S) := by
    intro S; rw [← psl_image_mul, mul_inv_cancel_left]
  have hPN : g.1 '' PosSide L = PosSide (g.1 '' L) ∧ g.1 '' NegSide L = NegSide (g.1 '' L) := by
    rw [h₁P, h₁N, h₂P, h₂N, ← psl_image_mul, ← psl_image_mul]
    rcases psl_preserves_L0_halfplanes (h₂⁻¹ * (g * h₁)) hpres with ⟨hP, hN⟩ | ⟨hP, _⟩
    · exact ⟨by rw [hmap, hP], by rw [hmap, hN]⟩
    · exfalso
      have hwP : iPt (heightL L + 1) (by linarith) ∈ PosSide L :=
        h₁pos _ (by linarith) (by linarith)
      have hgw_in_Neg : g.1 (iPt (heightL L + 1) (by linarith)) ∈ h₂.1 '' H0Neg := by
        rw [h₁P] at hwP
        have : g.1 (iPt (heightL L + 1) (by linarith)) ∈ (g * h₁).1 '' H0Pos := by
          rw [psl_image_mul]; exact ⟨_, hwP, rfl⟩
        rwa [hmap H0Pos, hP] at this
      have hgw_eq : g.1 (iPt (heightL L + 1) (by linarith)) =
          iPt ((lam ^ 2) ^ m * (heightL L + 1))
            (mul_pos (zpow_pos (sq_pos_of_ne_zero hlam) m) (by linarith)) :=
        dilPSL_zpow_iPt lam hlam m (heightL L + 1) (by linarith)
      have hgw_in_Pos : g.1 (iPt (heightL L + 1) (by linarith)) ∈ h₂.1 '' H0Pos := by
        rw [hgw_eq, ← h₂P]
        apply h₂pos
        rw [hht]
        have hpos_pow : 0 < (lam ^ 2) ^ m := zpow_pos (sq_pos_of_ne_zero hlam) m
        nlinarith
      exact not_mem_pos_and_neg h₂ hgw_in_Pos hgw_in_Neg
  exact ⟨hgeod', hne', hint', hht, hPN.1, hPN.2⟩

lemma heightL_lt_nesting {L₁ L₂ : Set UpperHalfPlane}
    (hg1 : ∃ h : PSL2R, h.1 '' L0 = L₁) (hne1 : L₁ ≠ L0) (hi1 : (L₁ ∩ L0).Nonempty)
    (hg2 : ∃ h : PSL2R, h.1 '' L0 = L₂) (hne2 : L₂ ≠ L0) (hi2 : (L₂ ∩ L0).Nonempty)
    (hdisj : Disjoint L₁ L₂) (hlt : heightL L₁ < heightL L₂) :
    L₂ ⊆ PosSide L₁ ∧ L₁ ⊆ NegSide L₂ ∧ PosSide L₂ ⊆ PosSide L₁ ∧ NegSide L₁ ⊆ NegSide L₂ := by
  obtain ⟨h₁, h₁L, h₁P, h₁N, h₁pos, h₁neg⟩ := posSide_negSide_eq_frame hg1 hne1 hi1
  obtain ⟨h₂, h₂L, h₂P, h₂N, h₂pos, h₂neg⟩ := posSide_negSide_eq_frame hg2 hne2 hi2
  obtain ⟨hy1, hmem1⟩ := (heightL_pos_and_mem hg1 hne1 hi1).2
  obtain ⟨hy2, hmem2⟩ := (heightL_pos_and_mem hg2 hne2 hi2).2
  have hL2_sub : L₂ ⊆ PosSide L₁ := by
    have hconn : IsPreconnected L₂ := by
      rw [← h₂L]; exact isPreconnected_L0.image h₂.1 (continuous_psl h₂).continuousOn
    rcases preconnected_subset_halfplane hconn (h₁L.symm ▸ hdisj.symm) with hP | hN
    · rwa [h₁P]
    · exfalso; exact not_mem_pos_and_neg h₁ (h₁P ▸ h₁pos _ hy2 hlt) (hN hmem2)
  have hL1_sub : L₁ ⊆ NegSide L₂ := by
    have hconn : IsPreconnected L₁ := by
      rw [← h₁L]; exact isPreconnected_L0.image h₁.1 (continuous_psl h₁).continuousOn
    rcases preconnected_subset_halfplane hconn (h₂L.symm ▸ hdisj) with hP | hN
    · exfalso; exact not_mem_pos_and_neg h₂ (hP hmem1) (h₂N ▸ h₂neg _ hy1 hlt)
    · rwa [h₂N]
  have hPos_sub : PosSide L₂ ⊆ PosSide L₁ := by
    have hconn : IsPreconnected (PosSide L₂) := by
      rw [h₂P]; exact isPreconnected_H0Pos.image h₂.1 (continuous_psl h₂).continuousOn
    have hdisjP : Disjoint (PosSide L₂) (h₁.1 '' L0) := by
      rw [h₁L, Set.disjoint_left]
      intro z hzP hz1
      exact Set.disjoint_left.mp (disjoint_posSide_negSide hg2 hne2 hi2) hzP (hL1_sub hz1)
    rcases preconnected_subset_halfplane hconn hdisjP with hP | hN
    · rwa [h₁P]
    · exfalso
      have hw2 : iPt (heightL L₂ + 1) (by linarith) ∈ PosSide L₂ :=
        h₂pos _ (by linarith) (by linarith)
      have hw1 : iPt (heightL L₂ + 1) (by linarith) ∈ PosSide L₁ :=
        h₁pos _ (by linarith) (by linarith)
      exact not_mem_pos_and_neg h₁ (h₁P ▸ hw1) (hN hw2)
  have hNeg_sub : NegSide L₁ ⊆ NegSide L₂ := by
    have hconn : IsPreconnected (NegSide L₁) := by
      rw [h₁N]; exact isPreconnected_H0Neg.image h₁.1 (continuous_psl h₁).continuousOn
    have hdisjN : Disjoint (NegSide L₁) (h₂.1 '' L0) := by
      rw [h₂L, Set.disjoint_left]
      intro z hzN hz2
      exact Set.disjoint_left.mp (disjoint_posSide_negSide hg1 hne1 hi1) (hL2_sub hz2) hzN
    rcases preconnected_subset_halfplane hconn hdisjN with hP | hN
    · exfalso
      have hw1 : iPt (heightL L₁ / 2) (by linarith) ∈ NegSide L₁ :=
        h₁neg _ (by linarith) (by linarith)
      have hw2 : iPt (heightL L₁ / 2) (by linarith) ∈ NegSide L₂ :=
        h₂neg _ (by linarith) (by linarith)
      exact not_mem_pos_and_neg h₂ (hP hw1) (h₂N ▸ hw2)
    · rwa [h₂N]
  exact ⟨hL2_sub, hL1_sub, hPos_sub, hNeg_sub⟩

-- =========================================================================
-- Section D: Indexing Z_g, Threshold I_g, Sep Partition & Parity Contradiction
-- =========================================================================

theorem combinatorial_contradiction_L0
    (hswap_fixed : ∀ g : PSL2R, g.1 '' L0 = L0 → g.1 '' H0Pos = H0Neg →
      ∃ z : UpperHalfPlane, g.1 z = z)
    (hsq_pres : ∀ g : PSL2R, (g * g).1 '' L0 = L0 → g.1 '' L0 ≠ L0 →
      (∃ z : UpperHalfPlane, g.1 z = z) ∨ (g * g ≠ 1 ∧ ∃ z : UpperHalfPlane, (g * g).1 z = z))
    {Γ : Subgroup PSL2R}
    (hΓ_free : ∀ g ∈ Γ, g ≠ 1 → ∀ z : UpperHalfPlane, g.1 z ≠ z)
    {Z : Set (Set UpperHalfPlane)}
    (hZ_geod : ∀ L ∈ Z, ∃ h : PSL2R, h.1 '' L0 = L)
    (hZ_disj : ∀ L₁ ∈ Z, ∀ L₂ ∈ Z, L₁ ≠ L₂ → Disjoint L₁ L₂)
    (hZ_locfin : ∀ K : Set UpperHalfPlane, IsCompact K → {L ∈ Z | (L ∩ K).Nonempty}.Finite)
    (hZ_inv : ∀ g ∈ Γ, ∀ L ∈ Z, g.1 '' L ∈ Z)
    {lam : ℝ} (hlam : 1 < lam) (hlam0 : lam ≠ 0)
    (hg_mem : dilPSL lam hlam0 ∈ Γ)
    (hZg_ne : {L ∈ Z | (L ∩ L0).Nonempty ∧ L ≠ L0}.Nonempty)
    {u : PSL2R} (hu_mem : u ∈ Γ)
    {n : ℕ} (hn : 1 ≤ n)
    {w : UpperHalfPlane} (hw_not : ∀ L ∈ Z, w ∉ L)
    (hno_sep : ∀ L ∈ Z,
      ¬ Separates L w ((dilPSL lam hlam0 ^ n * (u⁻¹ * dilPSL lam hlam0 * u)).1 w)) :
    False := by
  classical
  let g : PSL2R := dilPSL lam hlam0
  let v : PSL2R := u⁻¹ * g * u
  let Zg : Set (Set UpperHalfPlane) := {L ∈ Z | (L ∩ L0).Nonempty ∧ L ≠ L0}
  have hlam2_gt : 1 < lam ^ 2 := by nlinarith
  have hlam2_pos : 0 < lam ^ 2 := by positivity
  have hgpow_mem : ∀ m : ℤ, g ^ m ∈ Γ := fun m => Γ.zpow_mem hg_mem m
  -- Step 1: Fundamental interval [y₀, lam² * y₀) in Zg
  obtain ⟨L_base, hL_base⟩ := hZg_ne
  set y₀ : ℝ := heightL L_base
  have hy₀_pos : 0 < y₀ :=
    (heightL_pos_and_mem (hZ_geod _ hL_base.1) hL_base.2.2 hL_base.2.1).1
  let F0_set : Set (Set UpperHalfPlane) :=
    {L ∈ Zg | y₀ ≤ heightL L ∧ heightL L < lam ^ 2 * y₀}
  have hF0_fin : F0_set.Finite := by
    let seg_f : C(unitInterval, UpperHalfPlane) :=
      ⟨fun t => iPt ((1 - (t : ℝ)) * y₀ + (t : ℝ) * (lam ^ 2 * y₀))
        (by
          rcases eq_or_lt_of_le t.2.1 with ht0 | htpos
          · rw [← ht0]; linarith
          · have h2 : 0 < lam ^ 2 * y₀ := mul_pos hlam2_pos hy₀_pos
            nlinarith [t.2.2, hy₀_pos, h2]), by
        rw [continuous_induced_rng]
        refine (Complex.continuous_ofReal.comp ?_).mul continuous_const
        exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const)⟩
    refine (hZ_locfin (Set.range seg_f) (isCompact_range seg_f.continuous)).subset ?_
    rintro L ⟨hLZg, hy_lo, hy_hi⟩
    refine ⟨hLZg.1, ?_⟩
    obtain ⟨hyL, hmemL⟩ := (heightL_pos_and_mem (hZ_geod _ hLZg.1) hLZg.2.2 hLZg.2.1).2
    let t_val : ℝ := (heightL L - y₀) / (lam ^ 2 * y₀ - y₀)
    have hden : 0 < lam ^ 2 * y₀ - y₀ := by nlinarith
    have ht0 : 0 ≤ t_val := div_nonneg (by linarith) (le_of_lt hden)
    have ht1 : t_val ≤ 1 := (div_le_one hden).mpr (by linarith)
    refine ⟨iPt (heightL L) hyL, hmemL, ⟨⟨t_val, ht0, ht1⟩, ?_⟩⟩
    apply UpperHalfPlane.ext; simp only [seg_f, ContinuousMap.coe_mk, iPt_coe]
    congr 1; norm_cast
    have hlin : (1 - t_val) * y₀ + t_val * (lam ^ 2 * y₀) =
        y₀ + t_val * (lam ^ 2 * y₀ - y₀) := by ring
    rw [hlin, show t_val * (lam ^ 2 * y₀ - y₀) = heightL L - y₀ from
      div_mul_cancel₀ _ (ne_of_gt hden)]
    ring
  let F0 : Finset (Set UpperHalfPlane) := hF0_fin.toFinset
  have hL_base_F0 : L_base ∈ F0 := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨hL_base, le_refl y₀, by nlinarith⟩
  -- heightL is injective on Zg
  have hht_inj : ∀ L₁ ∈ Zg, ∀ L₂ ∈ Zg, heightL L₁ = heightL L₂ → L₁ = L₂ := by
    intro L₁ h1 L₂ h2 heq
    by_contra hne
    obtain ⟨hy1, hm1⟩ := (heightL_pos_and_mem (hZ_geod _ h1.1) h1.2.2 h1.2.1).2
    obtain ⟨hy2, hm2⟩ := (heightL_pos_and_mem (hZ_geod _ h2.1) h2.2.2 h2.2.1).2
    have hpt : iPt (heightL L₁) hy1 = iPt (heightL L₂) hy2 := by
      apply UpperHalfPlane.ext; simp [iPt_coe, heq]
    exact Set.disjoint_left.mp (hZ_disj L₁ h1.1 L₂ h2.1 hne) hm1 (hpt ▸ hm2)
  let Y0 : Finset ℝ := F0.image heightL
  let k : ℕ := Y0.card
  have hk_pos : 0 < k := Finset.card_pos.mpr ⟨y₀, Finset.mem_image.mpr ⟨L_base, hL_base_F0, rfl⟩⟩
  have hk_int_pos : (0 : ℤ) < (k : ℤ) := Nat.cast_pos.mpr hk_pos
  let yEmb : Fin k ↪o ℝ := Y0.orderEmbOfFin rfl
  have hM_ex : ∀ r : Fin k, ∃ L ∈ F0, heightL L = yEmb r := by
    intro r
    have hmem : yEmb r ∈ Y0 := Finset.orderEmbOfFin_mem Y0 rfl r
    exact Finset.mem_image.mp hmem
  let M : Fin k → Set UpperHalfPlane := fun r => Classical.choose (hM_ex r)
  have hM_mem : ∀ r : Fin k, M r ∈ F0 := fun r => (Classical.choose_spec (hM_ex r)).1
  have hM_ht : ∀ r : Fin k, heightL (M r) = yEmb r := fun r => (Classical.choose_spec (hM_ex r)).2
  have hM_Zg : ∀ r : Fin k, M r ∈ Zg := fun r =>
    (Set.Finite.mem_toFinset hF0_fin |>.mp (hM_mem r)).1
  have hM_bounds : ∀ r : Fin k, y₀ ≤ heightL (M r) ∧ heightL (M r) < lam ^ 2 * y₀ :=
    fun r => (Set.Finite.mem_toFinset hF0_fin |>.mp (hM_mem r)).2
  -- Define L_idx : ℤ → Set UpperHalfPlane
  let L_idx : ℤ → Set UpperHalfPlane := fun i =>
    (g ^ (i / (k : ℤ))).1 '' M ⟨(i % (k : ℤ)).toNat, by
      have h1 := Int.emod_nonneg i (ne_of_gt hk_int_pos)
      have h2 := Int.emod_lt_of_pos i hk_int_pos
      omega⟩
  have hL_idx_Zg : ∀ i : ℤ, L_idx i ∈ Zg := by
    intro i
    let r : Fin k := ⟨(i % (k : ℤ)).toNat, by
      have h1 := Int.emod_nonneg i (ne_of_gt hk_int_pos)
      have h2 := Int.emod_lt_of_pos i hk_int_pos
      omega⟩
    have hMr := hM_Zg r
    have hprop := dilPSL_zpow_heightL (hZ_geod _ hMr.1) hMr.2.2 hMr.2.1 lam hlam0 (i / (k : ℤ))
    exact ⟨hZ_inv _ (hgpow_mem _) _ hMr.1, hprop.2.2.1, hprop.2.1⟩
  have hL_idx_ht : ∀ i : ℤ,
      heightL (L_idx i) = (lam ^ 2) ^ (i / (k : ℤ)) *
        heightL (M ⟨(i % (k : ℤ)).toNat, by
          have h1 := Int.emod_nonneg i (ne_of_gt hk_int_pos)
          have h2 := Int.emod_lt_of_pos i hk_int_pos
          omega⟩) := by
    intro i
    let r : Fin k := ⟨(i % (k : ℤ)).toNat, by
      have h1 := Int.emod_nonneg i (ne_of_gt hk_int_pos)
      have h2 := Int.emod_lt_of_pos i hk_int_pos
      omega⟩
    have hMr := hM_Zg r
    exact (dilPSL_zpow_heightL (hZ_geod _ hMr.1) hMr.2.2 hMr.2.1 lam hlam0 (i / (k : ℤ))).2.2.2.1
  have hL_idx_shift : ∀ (m : ℤ) (i : ℤ), (g ^ m).1 '' L_idx i = L_idx (i + m * (k : ℤ)) := by
    intro m i
    dsimp only [L_idx]
    rw [← psl_image_mul, ← zpow_add]
    have hdiv : (i + m * (k : ℤ)) / (k : ℤ) = m + i / (k : ℤ) := by
      rw [Int.add_mul_ediv_right _ _ (ne_of_gt hk_int_pos)]; ring
    have hmod : (i + m * (k : ℤ)) % (k : ℤ) = i % (k : ℤ) := Int.add_mul_emod_self_right i m k
    simp only [hdiv, hmod]
  have hL_idx_pos_shift : ∀ (m : ℤ) (i : ℤ),
      (g ^ m).1 '' PosSide (L_idx i) = PosSide (L_idx (i + m * (k : ℤ))) := by
    intro m i
    have hLi := hL_idx_Zg i
    rw [← hL_idx_shift m i]
    exact (dilPSL_zpow_heightL (hZ_geod _ hLi.1) hLi.2.2 hLi.2.1 lam hlam0 m).2.2.2.2.1
  have hL_idx_neg_shift : ∀ (m : ℤ) (i : ℤ),
      (g ^ m).1 '' NegSide (L_idx i) = NegSide (L_idx (i + m * (k : ℤ))) := by
    intro m i
    have hLi := hL_idx_Zg i
    rw [← hL_idx_shift m i]
    exact (dilPSL_zpow_heightL (hZ_geod _ hLi.1) hLi.2.2 hLi.2.1 lam hlam0 m).2.2.2.2.2
  have hL_idx_strictMono : StrictMono (fun i : ℤ => heightL (L_idx i)) := by
    intro i j hij
    dsimp only
    rw [hL_idx_ht i, hL_idx_ht j]
    set qi := i / (k : ℤ); set qj := j / (k : ℤ)
    have hri_nn := Int.emod_nonneg i (ne_of_gt hk_int_pos)
    have hri_lt := Int.emod_lt_of_pos i hk_int_pos
    have hrj_nn := Int.emod_nonneg j (ne_of_gt hk_int_pos)
    have hrj_lt := Int.emod_lt_of_pos j hk_int_pos
    have hi_eq := Int.mul_ediv_add_emod i (k : ℤ)
    have hj_eq := Int.mul_ediv_add_emod j (k : ℤ)
    have hq_le : qi ≤ qj := by nlinarith
    rcases eq_or_lt_of_le hq_le with hq_eq | hq_lt
    · rw [hq_eq]
      refine mul_lt_mul_of_pos_left ?_ (zpow_pos hlam2_pos qj)
      rw [hM_ht, hM_ht]
      exact yEmb.strictMono (by
        show (i % (k : ℤ)).toNat < (j % (k : ℤ)).toNat
        have hrem_lt : i % (k : ℤ) < j % (k : ℤ) := by nlinarith
        omega)
    · let ri : Fin k := ⟨(i % (k : ℤ)).toNat, by omega⟩
      let rj : Fin k := ⟨(j % (k : ℤ)).toNat, by omega⟩
      have h1 : (lam ^ 2) ^ qi * heightL (M ri) < (lam ^ 2) ^ qi * (lam ^ 2 * y₀) :=
        mul_lt_mul_of_pos_left (hM_bounds ri).2 (zpow_pos hlam2_pos qi)
      have h2 : (lam ^ 2) ^ qi * (lam ^ 2 * y₀) = (lam ^ 2) ^ (qi + 1) * y₀ := by
        rw [_root_.zpow_add_one₀ (ne_of_gt hlam2_pos)]; ring
      have h3 : (lam ^ 2) ^ (qi + 1) * y₀ ≤ (lam ^ 2) ^ qj * y₀ :=
        mul_le_mul_of_nonneg_right
          (zpow_le_zpow_right₀ (le_of_lt hlam2_gt) (by omega)) (le_of_lt hy₀_pos)
      have h4 : (lam ^ 2) ^ qj * y₀ ≤ (lam ^ 2) ^ qj * heightL (M rj) :=
        mul_le_mul_of_nonneg_left (hM_bounds rj).1 (le_of_lt (zpow_pos hlam2_pos qj))
      exact lt_of_lt_of_le (lt_of_lt_of_eq h1 h2) (le_trans h3 h4)
  have hL_idx_inj : Function.Injective L_idx := by
    intro i j heq
    exact hL_idx_strictMono.injective (congrArg heightL heq)
  have hL_idx_surj : ∀ L ∈ Zg, ∃ i : ℤ, L_idx i = L := by
    intro L hL
    have hyL_pos : 0 < heightL L := (heightL_pos_and_mem (hZ_geod _ hL.1) hL.2.2 hL.2.1).1
    have hlog_pos : 0 < Real.log (lam ^ 2) := Real.log_pos hlam2_gt
    set q : ℤ := ⌊Real.log (heightL L / y₀) / Real.log (lam ^ 2)⌋
    have hq_le : (q : ℝ) ≤ Real.log (heightL L / y₀) / Real.log (lam ^ 2) := Int.floor_le _
    have hq_lt : Real.log (heightL L / y₀) / Real.log (lam ^ 2) < (q : ℝ) + 1 :=
      Int.lt_floor_add_one _
    have hpow_le : (lam ^ 2) ^ q ≤ heightL L / y₀ := by
      have h1 : (q : ℝ) * Real.log (lam ^ 2) ≤ Real.log (heightL L / y₀) :=
        (le_div_iff₀ hlog_pos).mp hq_le
      have h2 := Real.exp_le_exp.mpr h1
      rw [Real.exp_log (div_pos hyL_pos hy₀_pos)] at h2
      have h3 : Real.exp ((q : ℝ) * Real.log (lam ^ 2)) = (lam ^ 2) ^ q := by
        rw [mul_comm, ← Real.rpow_def_of_pos hlam2_pos, Real.rpow_intCast]
      rwa [h3] at h2
    have hpow_lt : heightL L / y₀ < (lam ^ 2) ^ (q + 1) := by
      have h1 : Real.log (heightL L / y₀) < ((q : ℝ) + 1) * Real.log (lam ^ 2) :=
        (div_lt_iff₀ hlog_pos).mp hq_lt
      have h2 := Real.exp_lt_exp.mpr h1
      rw [Real.exp_log (div_pos hyL_pos hy₀_pos)] at h2
      have h3 : Real.exp (((q : ℝ) + 1) * Real.log (lam ^ 2)) = (lam ^ 2) ^ (q + 1) := by
        have : ((q : ℝ) + 1) = ((q + 1 : ℤ) : ℝ) := by push_cast; ring
        rw [this, mul_comm, ← Real.rpow_def_of_pos hlam2_pos, Real.rpow_intCast]
      rwa [h3] at h2
    let L' := (g ^ (-q)).1 '' L
    have hprop := dilPSL_zpow_heightL (hZ_geod _ hL.1) hL.2.2 hL.2.1 lam hlam0 (-q)
    have hL'_Zg : L' ∈ Zg := ⟨hZ_inv _ (hgpow_mem (-q)) _ hL.1, hprop.2.2.1, hprop.2.1⟩
    have hL'_ht : heightL L' = (lam ^ 2) ^ (-q) * heightL L := hprop.2.2.2.1
    have hL'_F0 : L' ∈ F0 := by
      rw [Set.Finite.mem_toFinset]
      refine ⟨hL'_Zg, ?_, ?_⟩
      · rw [hL'_ht, _root_.zpow_neg]
        have hpos_q : 0 < (lam ^ 2) ^ q := zpow_pos hlam2_pos q
        have := (le_div_iff₀ hy₀_pos).mp hpow_le
        rw [inv_mul_eq_div, le_div_iff₀ hpos_q]; linarith
      · rw [hL'_ht, _root_.zpow_neg]
        have hpos_q : 0 < (lam ^ 2) ^ q := zpow_pos hlam2_pos q
        have hlt' : heightL L < (lam ^ 2) ^ (q + 1) * y₀ := (div_lt_iff₀ hy₀_pos).mp hpow_lt
        rw [_root_.zpow_add_one₀ (ne_of_gt hlam2_pos)] at hlt'
        rw [inv_mul_eq_div, div_lt_iff₀ hpos_q]; linarith
    have hht_in_Y0 : heightL L' ∈ Y0 := Finset.mem_image.mpr ⟨L', hL'_F0, rfl⟩
    have hrange : Set.range yEmb = (Y0 : Set ℝ) := Finset.range_orderEmbOfFin Y0 rfl
    have hmem_range : heightL L' ∈ Set.range yEmb := by rw [hrange]; exact hht_in_Y0
    obtain ⟨r, hr⟩ := hmem_range
    have hL'_eq : M r = L' := hht_inj (M r) (hM_Zg r) L' hL'_Zg ((hM_ht r).trans hr)
    refine ⟨q * (k : ℤ) + (r.1 : ℤ), ?_⟩
    dsimp only [L_idx]
    have hdiv : (q * (k : ℤ) + (r.1 : ℤ)) / (k : ℤ) = q := by
      rw [add_comm, Int.add_mul_ediv_right _ _ (ne_of_gt hk_int_pos),
        Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr r.2), zero_add]
    have hmod : (q * (k : ℤ) + (r.1 : ℤ)) % (k : ℤ) = (r.1 : ℤ) := by
      rw [add_comm, Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr r.2)]
    have hfin : (⟨((q * (k : ℤ) + (r.1 : ℤ)) % (k : ℤ)).toNat, by
        have h1 := Int.emod_nonneg (q * (k : ℤ) + (r.1 : ℤ)) (ne_of_gt hk_int_pos)
        have h2 := Int.emod_lt_of_pos (q * (k : ℤ) + (r.1 : ℤ)) hk_int_pos
        omega⟩ : Fin k) = r := by
      apply Fin.ext; simp [hmod]
    rw [hdiv, hfin, hL'_eq]
    dsimp only [L']
    rw [← psl_image_mul, ← zpow_add, add_neg_cancel, zpow_zero, psl_image_one]
  -- Step 2: Threshold I_g p for every p ∉ ⋃ Z
  have hI_ex : ∀ p : UpperHalfPlane, (∀ L ∈ Z, p ∉ L) →
      ∃ I : ℤ, (∀ i : ℤ, p ∈ PosSide (L_idx i) ↔ i < I) ∧
        (∀ i : ℤ, p ∈ NegSide (L_idx i) ↔ I ≤ i) := by
    intro p hp
    have hFp_fin : {L ∈ Z | Separates L p (iPt 1 one_pos)}.Finite :=
      sep_finite hZ_geod hZ_locfin p (iPt 1 one_pos)
    -- Show heightL (L_idx (m * k)) grows unboundedly as m → +∞ and → 0 as m → -∞
    have hex_hi : ∃ i_hi : ℤ, p ∈ NegSide (L_idx i_hi) := by
      -- Pick M_nat large enough so (lam^2)^M_nat * y₀ > 1 and L_idx (m * k) ∉ Fp for some m ≥ M_nat
      obtain ⟨N0, hN0⟩ := exists_pow_lt_of_lt_one hy₀_pos (inv_lt_one_of_one_lt₀ hlam2_gt)
      have hgt1 : ∀ m : ℕ, N0 ≤ m → 1 < heightL (L_idx ((m : ℤ) * (k : ℤ))) := by
        intro m hm
        rw [hL_idx_ht]
        have hdiv : ((m : ℤ) * (k : ℤ)) / (k : ℤ) = (m : ℤ) :=
          Int.mul_ediv_cancel (m : ℤ) (ne_of_gt hk_int_pos)
        rw [hdiv, zpow_natCast]
        have hpow : (lam ^ 2)⁻¹ ^ m ≤ (lam ^ 2)⁻¹ ^ N0 :=
          pow_le_pow_of_le_one (inv_nonneg.mpr (le_of_lt hlam2_pos))
            (le_of_lt (inv_lt_one_of_one_lt₀ hlam2_gt)) hm
        have hlt1 : (lam ^ 2)⁻¹ ^ m < y₀ := lt_of_le_of_lt hpow hN0
        rw [inv_pow] at hlt1
        have hlt2 : 1 < (lam ^ 2) ^ m * y₀ := by
          have hmul := (mul_lt_mul_iff_of_pos_left (pow_pos hlam2_pos m)).mpr hlt1
          rw [mul_inv_cancel₀ (ne_of_gt (pow_pos hlam2_pos m))] at hmul
          exact hmul
        have hle := hM_bounds ⟨(((m : ℤ) * (k : ℤ)) % (k : ℤ)).toNat, by
          have h1 := Int.emod_nonneg ((m : ℤ) * (k : ℤ)) (ne_of_gt hk_int_pos)
          have h2 := Int.emod_lt_of_pos ((m : ℤ) * (k : ℤ)) hk_int_pos
          omega⟩
        have := mul_le_mul_of_nonneg_left hle.1 (le_of_lt (pow_pos hlam2_pos m))
        linarith
      -- Since Fp is finite, ∃ m ≥ N0 with L_idx (m * k) ∉ Fp
      have hinf : (Set.range (fun m : ℕ => L_idx (((m + N0 : ℕ) : ℤ) * (k : ℤ)))).Infinite := by
        refine Set.infinite_range_of_injective ?_
        intro m₁ m₂ heq
        have := hL_idx_inj heq
        have h1 : ((m₁ + N0 : ℕ) : ℤ) = ((m₂ + N0 : ℕ) : ℤ) :=
          mul_right_cancel₀ (ne_of_gt hk_int_pos) this
        omega
      obtain ⟨L, ⟨m, rfl⟩, hLnot⟩ := hinf.exists_notMem_finset hFp_fin.toFinset
      refine ⟨((m + N0 : ℕ) : ℤ) * (k : ℤ), ?_⟩
      set i := ((m + N0 : ℕ) : ℤ) * (k : ℤ)
      have hLi := hL_idx_Zg i
      have h1_lt : 1 < heightL (L_idx i) := hgt1 (m + N0) (Nat.le_add_left N0 m)
      have hI_neg : iPt 1 one_pos ∈ NegSide (L_idx i) :=
        (posSide_negSide_eq_frame (hZ_geod _ hLi.1) hLi.2.2 hLi.2.1).choose_spec.2.2.2.2
          1 one_pos h1_lt
      have hnsep : ¬ Separates (L_idx i) p (iPt 1 one_pos) := by
        intro hs; apply hLnot; rw [Set.Finite.mem_toFinset]; exact ⟨hLi.1, hs⟩
      rcases mem_posSide_or_negSide (hZ_geod _ hLi.1) hLi.2.2 hLi.2.1 (hp _ hLi.1) with hpP | hpN
      · exfalso; apply hnsep
        rw [separates_iff_posSide_negSide (hZ_geod _ hLi.1) hLi.2.2 hLi.2.1]
        exact Or.inl ⟨hpP, hI_neg⟩
      · exact hpN
    have hex_lo : ∃ i_lo : ℤ, p ∈ PosSide (L_idx i_lo) := by
      obtain ⟨N0, hN0⟩ := exists_pow_lt_of_lt_one (div_pos one_pos (mul_pos hlam2_pos hy₀_pos))
        (inv_lt_one_of_one_lt₀ hlam2_gt)
      have hlt1 : ∀ m : ℕ, N0 ≤ m → heightL (L_idx (-((m : ℤ) * (k : ℤ)))) < 1 := by
        intro m hm
        rw [hL_idx_ht]
        have hdiv : (-((m : ℤ) * (k : ℤ))) / (k : ℤ) = -(m : ℤ) := by
          have : -((m : ℤ) * (k : ℤ)) = (-(m : ℤ)) * (k : ℤ) := by ring
          rw [this, Int.mul_ediv_cancel (-(m : ℤ)) (ne_of_gt hk_int_pos)]
        rw [hdiv, _root_.zpow_neg, zpow_natCast]
        have hpow : (lam ^ 2)⁻¹ ^ m ≤ (lam ^ 2)⁻¹ ^ N0 :=
          pow_le_pow_of_le_one (inv_nonneg.mpr (le_of_lt hlam2_pos))
            (le_of_lt (inv_lt_one_of_one_lt₀ hlam2_gt)) hm
        have hlt_inv : (lam ^ 2)⁻¹ ^ m < 1 / (lam ^ 2 * y₀) := lt_of_le_of_lt hpow hN0
        rw [inv_pow] at hlt_inv
        have hlt2 : ((lam ^ 2) ^ m)⁻¹ * (lam ^ 2 * y₀) < 1 := by
          have hden_pos : 0 < lam ^ 2 * y₀ := mul_pos hlam2_pos hy₀_pos
          have := (mul_lt_mul_iff_of_pos_right hden_pos).mpr hlt_inv
          rwa [one_div, inv_mul_cancel₀ (ne_of_gt hden_pos)] at this
        have hle := (hM_bounds ⟨((-((m : ℤ) * (k : ℤ))) % (k : ℤ)).toNat, by
          have h1 := Int.emod_nonneg (-((m : ℤ) * (k : ℤ))) (ne_of_gt hk_int_pos)
          have h2 := Int.emod_lt_of_pos (-((m : ℤ) * (k : ℤ))) hk_int_pos
          omega⟩).2
        have := mul_lt_mul_of_pos_left hle (inv_pos.mpr (pow_pos hlam2_pos m))
        linarith
      have hinf : (Set.range (fun m : ℕ => L_idx (-(((m + N0 : ℕ) : ℤ) * (k : ℤ))))).Infinite := by
        refine Set.infinite_range_of_injective ?_
        intro m₁ m₂ heq
        have := hL_idx_inj heq
        have h1 : ((m₁ + N0 : ℕ) : ℤ) = ((m₂ + N0 : ℕ) : ℤ) :=
          mul_right_cancel₀ (ne_of_gt hk_int_pos) (neg_inj.mp this)
        omega
      obtain ⟨L, ⟨m, rfl⟩, hLnot⟩ := hinf.exists_notMem_finset hFp_fin.toFinset
      refine ⟨-(((m + N0 : ℕ) : ℤ) * (k : ℤ)), ?_⟩
      set i := -(((m + N0 : ℕ) : ℤ) * (k : ℤ))
      have hLi := hL_idx_Zg i
      have h1_gt : heightL (L_idx i) < 1 := hlt1 (m + N0) (Nat.le_add_left N0 m)
      have hI_pos : iPt 1 one_pos ∈ PosSide (L_idx i) :=
        (posSide_negSide_eq_frame (hZ_geod _ hLi.1) hLi.2.2 hLi.2.1).choose_spec.2.2.2.1
          1 one_pos h1_gt
      have hnsep : ¬ Separates (L_idx i) p (iPt 1 one_pos) := by
        intro hs; apply hLnot; rw [Set.Finite.mem_toFinset]; exact ⟨hLi.1, hs⟩
      rcases mem_posSide_or_negSide (hZ_geod _ hLi.1) hLi.2.2 hLi.2.1 (hp _ hLi.1) with hpP | hpN
      · exact hpP
      · exfalso; apply hnsep
        rw [separates_iff_posSide_negSide (hZ_geod _ hLi.1) hLi.2.2 hLi.2.1]
        exact Or.inr ⟨hpN, hI_pos⟩
    obtain ⟨i_hi, hi_hi⟩ := hex_hi
    obtain ⟨i_lo, hi_lo⟩ := hex_lo
    -- Downward closure of PosSide and upward closure of NegSide
    have hdown : ∀ i j : ℤ, i < j → p ∈ PosSide (L_idx j) → p ∈ PosSide (L_idx i) := by
      intro i j hij hpj
      have hi := hL_idx_Zg i; have hj := hL_idx_Zg j
      have hnest := heightL_lt_nesting (hZ_geod _ hi.1) hi.2.2 hi.2.1 (hZ_geod _ hj.1) hj.2.2 hj.2.1
        (hZ_disj _ hi.1 _ hj.1 (fun h => (ne_of_lt hij) (hL_idx_inj h))) (hL_idx_strictMono hij)
      exact hnest.2.2.1 hpj
    have hlo_lt_hi : i_lo < i_hi := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hlt
      · have hL := hL_idx_Zg i_hi
        exact Set.disjoint_left.mp
          (disjoint_posSide_negSide (hZ_geod _ hL.1) hL.2.2 hL.2.1) hi_lo hi_hi
      · have hL := hL_idx_Zg i_hi
        exact Set.disjoint_left.mp (disjoint_posSide_negSide (hZ_geod _ hL.1) hL.2.2 hL.2.1)
          (hdown i_hi i_lo hlt hi_lo) hi_hi
    -- Least d : ℕ such that p ∈ NegSide (L_idx (i_lo + d))
    have hex_nat : ∃ d : ℕ, p ∈ NegSide (L_idx (i_lo + (d : ℤ))) :=
      ⟨(i_hi - i_lo).toNat, by
        have : i_lo + ((i_hi - i_lo).toNat : ℤ) = i_hi := by omega
        rw [this]; exact hi_hi⟩
    let d0 : ℕ := Nat.find hex_nat
    have hd0_neg : p ∈ NegSide (L_idx (i_lo + (d0 : ℤ))) := Nat.find_spec hex_nat
    have hd0_pos : 0 < d0 := by
      by_contra h0
      have hd00 : d0 = 0 := by omega
      rw [hd00, Nat.cast_zero, add_zero] at hd0_neg
      have hL := hL_idx_Zg i_lo
      exact Set.disjoint_left.mp (disjoint_posSide_negSide (hZ_geod _ hL.1) hL.2.2 hL.2.1)
        hi_lo hd0_neg
    have hpred_pos : p ∈ PosSide (L_idx (i_lo + (d0 : ℤ) - 1)) := by
      have hnot : p ∉ NegSide (L_idx (i_lo + ((d0 - 1 : ℕ) : ℤ))) :=
        Nat.find_min hex_nat (by omega)
      have heq : i_lo + ((d0 - 1 : ℕ) : ℤ) = i_lo + (d0 : ℤ) - 1 := by omega
      rw [heq] at hnot
      have hL := hL_idx_Zg (i_lo + (d0 : ℤ) - 1)
      exact (mem_posSide_or_negSide (hZ_geod _ hL.1) hL.2.2 hL.2.1 (hp _ hL.1)).resolve_right hnot
    refine ⟨i_lo + (d0 : ℤ), ?_, ?_⟩
    · intro i; constructor
      · intro hpi
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hlt
        · have hL := hL_idx_Zg (i_lo + (d0 : ℤ))
          exact Set.disjoint_left.mp (disjoint_posSide_negSide (hZ_geod _ hL.1) hL.2.2 hL.2.1)
            hpi hd0_neg
        · have hL := hL_idx_Zg (i_lo + (d0 : ℤ))
          exact Set.disjoint_left.mp (disjoint_posSide_negSide (hZ_geod _ hL.1) hL.2.2 hL.2.1)
            (hdown _ _ hlt hpi) hd0_neg
      · intro hlt
        rcases eq_or_lt_of_le (show i ≤ i_lo + (d0 : ℤ) - 1 by omega) with rfl | hlt'
        · exact hpred_pos
        · exact hdown _ _ hlt' hpred_pos
    · intro i; constructor
      · intro hni
        by_contra hlt; push Not at hlt
        have hpi : p ∈ PosSide (L_idx i) := by
          rcases eq_or_lt_of_le (show i ≤ i_lo + (d0 : ℤ) - 1 by omega) with rfl | hlt'
          · exact hpred_pos
          · exact hdown _ _ hlt' hpred_pos
        have hL := hL_idx_Zg i
        exact Set.disjoint_left.mp (disjoint_posSide_negSide (hZ_geod _ hL.1) hL.2.2 hL.2.1) hpi hni
      · intro hge
        rcases eq_or_lt_of_le hge with rfl | hlt
        · exact hd0_neg
        · have h1 := hL_idx_Zg (i_lo + (d0 : ℤ)); have h2 := hL_idx_Zg i
          exact (heightL_lt_nesting (hZ_geod _ h1.1) h1.2.2 h1.2.1 (hZ_geod _ h2.1) h2.2.2 h2.2.1
            (hZ_disj _ h1.1 _ h2.1 (fun h => (ne_of_lt hlt) (hL_idx_inj h)))
            (hL_idx_strictMono hlt)).2.2.2 hd0_neg
  -- Step 3: General Sep partition lemma for (p, (g ^ m).1 p) with m ≠ 0
  have hL0_no_sep : ∀ (p : UpperHalfPlane) (m : ℤ), ¬ Separates L0 p ((g ^ m).1 p) := by
    intro p m hsep
    rw [separates_iff_of_eq 1 (psl_image_one L0), psl_image_one, psl_image_one] at hsep
    have hre : (((g ^ m).1 p : UpperHalfPlane) : ℂ).re = (lam ^ 2) ^ m * (p : ℂ).re := by
      rw [dilPSL_zpow_smul_coe, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    have hpos_m : 0 < (lam ^ 2) ^ m := zpow_pos hlam2_pos m
    rcases hsep with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · have h1 : 0 < (p : ℂ).re := hp
      have h2 : (((g ^ m).1 p : UpperHalfPlane) : ℂ).re < 0 := hq
      rw [hre] at h2; nlinarith
    · have h1 : (p : ℂ).re < 0 := hp
      have h2 : 0 < (((g ^ m).1 p : UpperHalfPlane) : ℂ).re := hq
      rw [hre] at h2; nlinarith
  have hpart_neg : ∀ (p : UpperHalfPlane) (hp : ∀ L ∈ Z, p ∉ L) (m : ℕ) (hm : 1 ≤ m),
      let q := (g ^ (-(m : ℤ))).1 p
      let S := (sep_finite hZ_geod hZ_locfin p q).toFinset
      ∃ (I0 : ℤ) (tail : ℕ),
        (∀ i : ℤ, p ∈ PosSide (L_idx i) ↔ i < I0) ∧
        (∀ i : ℤ, p ∈ NegSide (L_idx i) ↔ I0 ≤ i) ∧
        S.card = 2 * tail + m * k ∧
        ∀ s : ℕ, s < m * k →
          L_idx (I0 - 1 - (s : ℤ)) ∈ S ∧
          (S.filter (fun L => SepLt p L (L_idx (I0 - 1 - (s : ℤ))))).card = tail + s := by
    intro p hp m hm q S
    obtain ⟨I0, hI0_pos, hI0_neg⟩ := hI_ex p hp
    have hq_not : ∀ L ∈ Z, q ∉ L := by
      intro L hL hqL
      have : p ∈ (g ^ (m : ℤ)).1 '' L := ⟨q, hqL, by
        dsimp only [q]; rw [← psl_mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, psl_one_apply]⟩
      exact hp _ (hZ_inv _ (hgpow_mem m) _ hL) this
    have hq_pos : ∀ i : ℤ, q ∈ PosSide (L_idx i) ↔ i < I0 - (m : ℤ) * (k : ℤ) := by
      intro i
      have hshift : q ∈ PosSide (L_idx i) ↔ p ∈ PosSide (L_idx (i + (m : ℤ) * (k : ℤ))) := by
        rw [← hL_idx_pos_shift m i]
        constructor
        · intro h; exact ⟨q, h, by
            dsimp only [q]
            rw [← psl_mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, psl_one_apply]⟩
        · rintro ⟨z, hz, hzeq⟩
          have : z = q := by
            have := congrArg (g ^ (-(m : ℤ))).1 hzeq
            dsimp only [q]
            rwa [← psl_mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, psl_one_apply] at this
          rwa [← this]
      rw [hshift, hI0_pos]; omega
    have hq_neg : ∀ i : ℤ, q ∈ NegSide (L_idx i) ↔ I0 - (m : ℤ) * (k : ℤ) ≤ i := by
      intro i
      have hLi := hL_idx_Zg i
      constructor
      · intro hni
        by_contra hlt; push Not at hlt
        exact Set.disjoint_left.mp (disjoint_posSide_negSide (hZ_geod _ hLi.1) hLi.2.2 hLi.2.1)
          ((hq_pos i).mpr hlt) hni
      · intro hge
        have hnotP : q ∉ PosSide (L_idx i) := fun h => by have := (hq_pos i).mp h; omega
        exact (mem_posSide_or_negSide (hZ_geod _ hLi.1) hLi.2.2 hLi.2.1
          (hq_not _ hLi.1)).resolve_left hnotP
    -- Define Tp, Tq (geodesics in Z disjoint from L0 separating p / q from L0)
    have hTp_fin : {L ∈ Z | Disjoint L L0 ∧ ∀ z ∈ L0, Separates L p z}.Finite :=
      (sep_finite hZ_geod hZ_locfin p (iPt 1 one_pos)).subset
        (fun L h => ⟨h.1, h.2.2 _ (iPt_mem_L0 1 one_pos)⟩)
    have hTq_fin : {L ∈ Z | Disjoint L L0 ∧ ∀ z ∈ L0, Separates L q z}.Finite :=
      (sep_finite hZ_geod hZ_locfin q (iPt 1 one_pos)).subset
        (fun L h => ⟨h.1, h.2.2 _ (iPt_mem_L0 1 one_pos)⟩)
    let Tp : Finset (Set UpperHalfPlane) := hTp_fin.toFinset
    let Tq : Finset (Set UpperHalfPlane) := hTq_fin.toFinset
    have hTp_card_eq_Tq : Tp.card = Tq.card := by
      refine Finset.card_bij (fun L _ => (g ^ (-(m : ℤ))).1 '' L) ?_ ?_ ?_
      · intro L hL
        rw [Set.Finite.mem_toFinset] at hL ⊢
        refine ⟨hZ_inv _ (hgpow_mem (-m)) _ hL.1, ?_, ?_⟩
        · rw [Set.disjoint_left]
          rintro _ ⟨a, ha, rfl⟩ hmem
          have : a ∈ L0 := by
            have := dilPSL_zpow_preserves_L0 lam hlam0 m
            rw [← this]; exact ⟨_, hmem, by
              rw [← psl_mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, psl_one_apply]⟩
          exact Set.disjoint_left.mp hL.2.1 ha this
        · intro z hz
          have hz' : (g ^ (m : ℤ)).1 z ∈ L0 := by
            rw [← dilPSL_zpow_preserves_L0 lam hlam0 m]; exact ⟨z, hz, rfl⟩
          have := (separates_smul (g ^ (-(m : ℤ)))).mpr (hL.2.2 _ hz')
          rwa [← psl_mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, psl_one_apply] at this
      · intro L₁ _ L₂ _ heq
        have h1 := congrArg (fun A => (g ^ (m : ℤ)).1 '' A) heq
        change (g ^ (m : ℤ)).1 '' ((g ^ (-(m : ℤ))).1 '' L₁) =
          (g ^ (m : ℤ)).1 '' ((g ^ (-(m : ℤ))).1 '' L₂) at h1
        rwa [← psl_image_mul, ← psl_image_mul, ← zpow_add, add_neg_cancel, zpow_zero,
          psl_image_one, psl_image_one] at h1
      · intro L hL
        rw [Set.Finite.mem_toFinset] at hL
        refine ⟨(g ^ (m : ℤ)).1 '' L, ?_, ?_⟩
        · rw [Set.Finite.mem_toFinset]
          refine ⟨hZ_inv _ (hgpow_mem m) _ hL.1, ?_, ?_⟩
          · rw [Set.disjoint_left]
            rintro _ ⟨a, ha, rfl⟩ hmem
            have : a ∈ L0 := by
              rw [← dilPSL_zpow_preserves_L0 lam hlam0 (-m)]
              exact ⟨_, hmem, by
                rw [← psl_mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, psl_one_apply]⟩
            exact Set.disjoint_left.mp hL.2.1 ha this
          · intro z hz
            have hz' : (g ^ (-(m : ℤ))).1 z ∈ L0 := by
              rw [← dilPSL_zpow_preserves_L0 lam hlam0 (-m)]; exact ⟨z, hz, rfl⟩
            have := (separates_smul (g ^ (m : ℤ))).mpr (hL.2.2 _ hz')
            dsimp only [q] at this
            rwa [← psl_mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, psl_one_apply,
              ← psl_mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, psl_one_apply] at this
        · rw [← psl_image_mul, ← zpow_add, neg_add_cancel, zpow_zero, psl_image_one]
    let S1 : Finset (Set UpperHalfPlane) := Tp \ Tq
    let S2 : Finset (Set UpperHalfPlane) := Tq \ Tp
    let Mid : Finset (Set UpperHalfPlane) :=
      (Finset.range (m * k)).image (fun s : ℕ => L_idx (I0 - 1 - (s : ℤ)))
    have hS1_eq_S2 : S1.card = S2.card := by
      have h1 := Finset.card_sdiff_add_card_inter Tp Tq
      have h2 := Finset.card_sdiff_add_card_inter Tq Tp
      rw [Finset.inter_comm] at h2
      dsimp only [S1, S2]; omega
    have hMid_card : Mid.card = m * k := by
      dsimp only [Mid]
      rw [Finset.card_image_of_injective _ (fun a b h => by
        have := hL_idx_inj h; omega), Finset.card_range]
    -- Show S = S1 ∪ Mid ∪ S2 and pairwise disjoint!
    have hMid_mem : ∀ s : ℕ, s < m * k → L_idx (I0 - 1 - (s : ℤ)) ∈ S := by
      intro s hs
      rw [Set.Finite.mem_toFinset]
      have hLi := hL_idx_Zg (I0 - 1 - (s : ℤ))
      refine ⟨hLi.1, ?_⟩
      rw [separates_iff_posSide_negSide (hZ_geod _ hLi.1) hLi.2.2 hLi.2.1]
      exact Or.inl ⟨(hI0_pos _).mpr (by omega), (hq_neg _).mpr (by omega)⟩
    have hS1_sub : S1 ⊆ S := by
      intro L hL
      rw [Finset.mem_sdiff, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hL
      rw [Set.Finite.mem_toFinset]
      refine ⟨hL.1.1, ?_⟩
      obtain ⟨h, hL_eq⟩ := hZ_geod L hL.1.1
      have hL0_sub := preconnected_subset_halfplane isPreconnected_L0 (hL_eq.symm ▸ hL.1.2.1.symm)
      have hsep_p :=
        (separates_iff_of_eq h hL_eq).mp (hL.1.2.2 (iPt 1 one_pos) (iPt_mem_L0 1 one_pos))
      have hnot_q : ¬ Separates L q (iPt 1 one_pos) := by
        intro hs; apply hL.2; refine ⟨hL.1.1, hL.1.2.1, ?_⟩
        intro z hz
        rw [separates_iff_of_eq h hL_eq] at hs ⊢
        rcases hL0_sub with hP | hN
        · rcases hs with ⟨_, h1N⟩ | ⟨hqN, _⟩
          · exact absurd (hP (iPt_mem_L0 1 one_pos)) (fun h1P => not_mem_pos_and_neg h h1P h1N)
          · exact Or.inr ⟨hqN, hP hz⟩
        · rcases hs with ⟨hqP, _⟩ | ⟨_, h1P⟩
          · exact Or.inl ⟨hqP, hN hz⟩
          · exact absurd (hN (iPt_mem_L0 1 one_pos)) (fun h1N => not_mem_pos_and_neg h h1P h1N)
      rw [separates_iff_of_eq h hL_eq] at hnot_q ⊢
      have hq_side : q ∈ h.1 '' H0Pos ∨ q ∈ h.1 '' H0Neg := by
        have hne0 : (h⁻¹.1 q : ℂ).re ≠ 0 := by
          intro h0; apply hq_not L hL.1.1; rw [← hL_eq]; exact ⟨h⁻¹.1 q, h0, psl_mul_inv_apply h q⟩
        rcases lt_or_gt_of_ne hne0 with hlt | hgt
        · right; exact ⟨h⁻¹.1 q, hlt, psl_mul_inv_apply h q⟩
        · left; exact ⟨h⁻¹.1 q, hgt, psl_mul_inv_apply h q⟩
      rcases hsep_p with ⟨hpP, h1N⟩ | ⟨hpN, h1P⟩
      · rcases hq_side with hqP | hqN
        · exact absurd (Or.inl ⟨hqP, h1N⟩) hnot_q
        · exact Or.inl ⟨hpP, hqN⟩
      · rcases hq_side with hqP | hqN
        · exact Or.inr ⟨hpN, hqP⟩
        · exact absurd (Or.inr ⟨hqN, h1P⟩) hnot_q
    have hS2_sub : S2 ⊆ S := by
      intro L hL
      rw [Finset.mem_sdiff, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hL
      rw [Set.Finite.mem_toFinset]
      refine ⟨hL.1.1, ?_⟩
      obtain ⟨h, hL_eq⟩ := hZ_geod L hL.1.1
      have hL0_sub := preconnected_subset_halfplane isPreconnected_L0 (hL_eq.symm ▸ hL.1.2.1.symm)
      have hsep_q :=
        (separates_iff_of_eq h hL_eq).mp (hL.1.2.2 (iPt 1 one_pos) (iPt_mem_L0 1 one_pos))
      have hnot_p : ¬ Separates L p (iPt 1 one_pos) := by
        intro hs; apply hL.2; refine ⟨hL.1.1, hL.1.2.1, ?_⟩
        intro z hz
        rw [separates_iff_of_eq h hL_eq] at hs ⊢
        rcases hL0_sub with hP | hN
        · rcases hs with ⟨_, h1N⟩ | ⟨hpN, _⟩
          · exact absurd (hP (iPt_mem_L0 1 one_pos)) (fun h1P => not_mem_pos_and_neg h h1P h1N)
          · exact Or.inr ⟨hpN, hP hz⟩
        · rcases hs with ⟨hpP, _⟩ | ⟨_, h1P⟩
          · exact Or.inl ⟨hpP, hN hz⟩
          · exact absurd (hN (iPt_mem_L0 1 one_pos)) (fun h1N => not_mem_pos_and_neg h h1P h1N)
      rw [separates_iff_of_eq h hL_eq] at hnot_p ⊢
      have hp_side : p ∈ h.1 '' H0Pos ∨ p ∈ h.1 '' H0Neg := by
        have hne0 : (h⁻¹.1 p : ℂ).re ≠ 0 := by
          intro h0; apply hp L hL.1.1; rw [← hL_eq]; exact ⟨h⁻¹.1 p, h0, psl_mul_inv_apply h p⟩
        rcases lt_or_gt_of_ne hne0 with hlt | hgt
        · right; exact ⟨h⁻¹.1 p, hlt, psl_mul_inv_apply h p⟩
        · left; exact ⟨h⁻¹.1 p, hgt, psl_mul_inv_apply h p⟩
      rcases hsep_q with ⟨hqP, h1N⟩ | ⟨hqN, h1P⟩
      · rcases hp_side with hpP | hpN
        · exact absurd (Or.inl ⟨hpP, h1N⟩) hnot_p
        · exact Or.inr ⟨hpN, hqP⟩
      · rcases hp_side with hpP | hpN
        · exact Or.inl ⟨hpP, hqN⟩
        · exact absurd (Or.inr ⟨hpN, h1P⟩) hnot_p
    have hS_eq : S = S1 ∪ Mid ∪ S2 := by
      ext L; simp only [Finset.mem_union]; constructor
      · intro hLS
        have hLS' := (Set.Finite.mem_toFinset _).mp hLS
        by_cases hLZg : L ∈ Zg
        · left; right
          obtain ⟨i, rfl⟩ := hL_idx_surj L hLZg
          have hsep :=
            (separates_iff_posSide_negSide (hZ_geod _ hLZg.1) hLZg.2.2 hLZg.2.1).mp hLS'.2
          have hi_bounds : I0 - (m : ℤ) * (k : ℤ) ≤ i ∧ i < I0 := by
            rcases hsep with ⟨hpP, hqN⟩ | ⟨hpN, hqP⟩
            · exact ⟨(hq_neg i).mp hqN, (hI0_pos i).mp hpP⟩
            · have := (hI0_neg i).mp hpN; have := (hq_pos i).mp hqP; omega
          dsimp only [Mid]; rw [Finset.mem_image]
          refine ⟨(I0 - 1 - i).toNat, Finset.mem_range.mpr (by omega), ?_⟩
          congr 1; omega
        · have hdisj0 : Disjoint L L0 := by
            by_cases hEq : L = L0
            · exact absurd (hEq ▸ hLS'.2) (hL0_no_sep p (-m))
            · rw [Set.disjoint_iff_inter_eq_empty]
              by_contra hne
              exact hLZg ⟨hLS'.1, Set.nonempty_iff_ne_empty.mpr hne, hEq⟩
          obtain ⟨h, hL_eq⟩ := hZ_geod L hLS'.1
          have hL0_sub := preconnected_subset_halfplane isPreconnected_L0 (hL_eq.symm ▸ hdisj0.symm)
          have hsep := (separates_iff_of_eq h hL_eq).mp hLS'.2
          rcases hL0_sub with hP | hN
          · rcases hsep with ⟨hpP, hqN⟩ | ⟨hpN, hqP⟩
            · right; rw [Finset.mem_sdiff, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
              refine ⟨⟨hLS'.1, hdisj0,
                fun z hz => (separates_iff_of_eq h hL_eq).mpr (Or.inr ⟨hqN, hP hz⟩)⟩, ?_⟩
              rintro ⟨_, _, hbad⟩
              rcases (separates_iff_of_eq h hL_eq).mp
                (hbad _ (iPt_mem_L0 1 one_pos)) with ⟨_, h1N⟩ | ⟨hpN', _⟩
              · exact not_mem_pos_and_neg h (hP (iPt_mem_L0 1 one_pos)) h1N
              · exact not_mem_pos_and_neg h hpP hpN'
            · left; left; rw [Finset.mem_sdiff, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
              refine ⟨⟨hLS'.1, hdisj0,
                fun z hz => (separates_iff_of_eq h hL_eq).mpr (Or.inr ⟨hpN, hP hz⟩)⟩, ?_⟩
              rintro ⟨_, _, hbad⟩
              rcases (separates_iff_of_eq h hL_eq).mp
                (hbad _ (iPt_mem_L0 1 one_pos)) with ⟨_, h1N⟩ | ⟨hqN', _⟩
              · exact not_mem_pos_and_neg h (hP (iPt_mem_L0 1 one_pos)) h1N
              · exact not_mem_pos_and_neg h hqP hqN'
          · rcases hsep with ⟨hpP, hqN⟩ | ⟨hpN, hqP⟩
            · left; left; rw [Finset.mem_sdiff, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
              refine ⟨⟨hLS'.1, hdisj0,
                fun z hz => (separates_iff_of_eq h hL_eq).mpr (Or.inl ⟨hpP, hN hz⟩)⟩, ?_⟩
              rintro ⟨_, _, hbad⟩
              rcases (separates_iff_of_eq h hL_eq).mp
                (hbad _ (iPt_mem_L0 1 one_pos)) with ⟨hqP', _⟩ | ⟨_, h1P⟩
              · exact not_mem_pos_and_neg h hqP' hqN
              · exact not_mem_pos_and_neg h h1P (hN (iPt_mem_L0 1 one_pos))
            · right; rw [Finset.mem_sdiff, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
              refine ⟨⟨hLS'.1, hdisj0,
                fun z hz => (separates_iff_of_eq h hL_eq).mpr (Or.inl ⟨hqP, hN hz⟩)⟩, ?_⟩
              rintro ⟨_, _, hbad⟩
              rcases (separates_iff_of_eq h hL_eq).mp
                (hbad _ (iPt_mem_L0 1 one_pos)) with ⟨hpP', _⟩ | ⟨_, h1P⟩
              · exact not_mem_pos_and_neg h hpP' hpN
              · exact not_mem_pos_and_neg h h1P (hN (iPt_mem_L0 1 one_pos))
      · rintro ((h1 | hM) | h2)
        · exact hS1_sub h1
        · dsimp only [Mid] at hM
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hM
          exact hMid_mem s (Finset.mem_range.mp hs)
        · exact hS2_sub h2
    have hdisj_S1_Mid : Disjoint S1 Mid := by
      rw [Finset.disjoint_left]
      intro L h1 hM
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hM
      have hdisj0 := ((Set.Finite.mem_toFinset _).mp (Finset.mem_sdiff.mp h1).1).2.1
      obtain ⟨z, hz1, hz2⟩ := (hL_idx_Zg _).2.1
      exact Set.disjoint_left.mp hdisj0 hz1 hz2
    have hdisj_S2_Mid : Disjoint S2 Mid := by
      rw [Finset.disjoint_left]
      intro L h2 hM
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hM
      have hdisj0 := ((Set.Finite.mem_toFinset _).mp (Finset.mem_sdiff.mp h2).1).2.1
      obtain ⟨z, hz1, hz2⟩ := (hL_idx_Zg _).2.1
      exact Set.disjoint_left.mp hdisj0 hz1 hz2
    have hdisj_S1_S2 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro L h1 h2
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    -- Ordering facts: S1 < Mid < S2 and Mid is in decreasing index order
    have hS1_lt_Mid : ∀ L ∈ S1, ∀ s < m * k, SepLt p L (L_idx (I0 - 1 - (s : ℤ))) := by
      intro L hL s _
      have hL1 := (Set.Finite.mem_toFinset _).mp (Finset.mem_sdiff.mp hL).1
      obtain ⟨h, hL_eq⟩ := hZ_geod L hL1.1
      have hLi := hL_idx_Zg (I0 - 1 - (s : ℤ))
      obtain ⟨hi_h, hi_L⟩ := hZ_geod _ hLi.1
      have hL_ne : L ≠ L_idx (I0 - 1 - (s : ℤ)) := by
        intro heq; subst heq
        obtain ⟨z, hz1, hz2⟩ := hLi.2.1
        exact Set.disjoint_left.mp hL1.2.1 hz1 hz2
      have hconn : IsPreconnected (L_idx (I0 - 1 - (s : ℤ))) := by
        rw [← hi_L]; exact isPreconnected_L0.image hi_h.1 (continuous_psl hi_h).continuousOn
      obtain ⟨z0, hz0_Li, hz0_L0⟩ := hLi.2.1
      have hsep0 := (separates_iff_of_eq h hL_eq).mp (hL1.2.2 z0 hz0_L0)
      rcases preconnected_subset_halfplane hconn
        (hL_eq.symm ▸ (hZ_disj _ hL1.1 _ hLi.1 hL_ne).symm) with hP | hN
      · rcases hsep0 with ⟨hpP, hz0N⟩ | ⟨hpN, _⟩
        · exact absurd (hP hz0_Li) (fun h0 => not_mem_pos_and_neg h h0 hz0N)
        · intro z hz; rw [separates_iff_of_eq h hL_eq]; exact Or.inr ⟨hpN, hP hz⟩
      · rcases hsep0 with ⟨hpP, _⟩ | ⟨_, hz0P⟩
        · intro z hz; rw [separates_iff_of_eq h hL_eq]; exact Or.inl ⟨hpP, hN hz⟩
        · exact absurd (hN hz0_Li) (fun h0 => not_mem_pos_and_neg h hz0P h0)
    have hMid_lt_S2 : ∀ L ∈ S2, ∀ s < m * k, ¬ SepLt p L (L_idx (I0 - 1 - (s : ℤ))) := by
      intro L hL s _ hbad
      have hL2 := Finset.mem_sdiff.mp hL
      have hL2_1 := (Set.Finite.mem_toFinset _).mp hL2.1
      obtain ⟨h, hL_eq⟩ := hZ_geod L hL2_1.1
      have hLi := hL_idx_Zg (I0 - 1 - (s : ℤ))
      obtain ⟨z0, hz0_Li, hz0_L0⟩ := hLi.2.1
      have hsep0 := (separates_iff_of_eq h hL_eq).mp (hbad z0 hz0_Li)
      have hL0_sub := preconnected_subset_halfplane isPreconnected_L0 (hL_eq.symm ▸ hL2_1.2.1.symm)
      apply hL2.2; rw [Set.Finite.mem_toFinset]
      refine ⟨hL2_1.1, hL2_1.2.1, fun z hz => ?_⟩
      rw [separates_iff_of_eq h hL_eq]
      rcases hL0_sub with hP | hN
      · rcases hsep0 with ⟨_, hz0N⟩ | ⟨hpN, _⟩
        · exact absurd (hP hz0_L0) (fun h0 => not_mem_pos_and_neg h h0 hz0N)
        · exact Or.inr ⟨hpN, hP hz⟩
      · rcases hsep0 with ⟨hpP, _⟩ | ⟨_, hz0P⟩
        · exact Or.inl ⟨hpP, hN hz⟩
        · exact absurd (hN hz0_L0) (fun h0 => not_mem_pos_and_neg h hz0P h0)
    have hMid_ord : ∀ s₁ s₂ : ℕ, s₁ < m * k → s₂ < m * k →
        (SepLt p (L_idx (I0 - 1 - (s₁ : ℤ))) (L_idx (I0 - 1 - (s₂ : ℤ))) ↔ s₁ < s₂) := by
      intro s₁ s₂ hs₁ hs₂
      have hL1 := hL_idx_Zg (I0 - 1 - (s₁ : ℤ))
      have hL2 := hL_idx_Zg (I0 - 1 - (s₂ : ℤ))
      constructor
      · intro hlt
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hgt
        · obtain ⟨z, hz, _⟩ := hL1.2.1
          exact sepLt_irrefl p _ ⟨z, hz⟩ hlt
        · have hnest := heightL_lt_nesting (hZ_geod _ hL1.1) hL1.2.2 hL1.2.1
            (hZ_geod _ hL2.1) hL2.2.2 hL2.2.1
            (hZ_disj _ hL1.1 _ hL2.1 (fun heq => by have := hL_idx_inj heq; omega))
            (hL_idx_strictMono (by omega))
          obtain ⟨z, hz, _⟩ := hL2.2.1
          have hsep :=
            (separates_iff_posSide_negSide (hZ_geod _ hL1.1) hL1.2.2 hL1.2.1).mp (hlt z hz)
          have hpP : p ∈ PosSide (L_idx (I0 - 1 - (s₁ : ℤ))) := (hI0_pos _).mpr (by omega)
          rcases hsep with ⟨_, hzN⟩ | ⟨hpN, _⟩
          · exact Set.disjoint_left.mp (disjoint_posSide_negSide (hZ_geod _ hL1.1) hL1.2.2 hL1.2.1)
              (hnest.1 hz) hzN
          · exact Set.disjoint_left.mp (disjoint_posSide_negSide (hZ_geod _ hL1.1) hL1.2.2 hL1.2.1)
              hpP hpN
      · intro hlt z hz
        have hnest := heightL_lt_nesting (hZ_geod _ hL2.1) hL2.2.2 hL2.2.1
          (hZ_geod _ hL1.1) hL1.2.2 hL1.2.1
          (hZ_disj _ hL2.1 _ hL1.1 (fun heq => by have := hL_idx_inj heq; omega))
          (hL_idx_strictMono (by omega))
        rw [separates_iff_posSide_negSide (hZ_geod _ hL1.1) hL1.2.2 hL1.2.1]
        exact Or.inl ⟨(hI0_pos _).mpr (by omega), hnest.2.1 hz⟩
    refine ⟨I0, S1.card, hI0_pos, hI0_neg, ?_, ?_⟩
    · rw [hS_eq, Finset.card_union_of_disjoint
        (Finset.disjoint_union_left.mpr ⟨hdisj_S1_S2, hdisj_S2_Mid.symm⟩),
        Finset.card_union_of_disjoint hdisj_S1_Mid, hMid_card, ← hS1_eq_S2]
      ring
    · intro s hs
      refine ⟨hMid_mem s hs, ?_⟩
      have hfilt : S.filter (fun L => SepLt p L (L_idx (I0 - 1 - (s : ℤ)))) =
          S1 ∪ (Finset.range s).image (fun r : ℕ => L_idx (I0 - 1 - (r : ℤ))) := by
        ext L; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨hLS, hlt⟩
          rw [hS_eq] at hLS
          simp only [Finset.mem_union] at hLS
          rcases hLS with (h1 | hM) | h2
          · exact Or.inl h1
          · right
            dsimp only [Mid] at hM
            obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hM
            exact ⟨r, Finset.mem_range.mpr ((hMid_ord r s (Finset.mem_range.mp hr) hs).mp hlt), rfl⟩
          · exact absurd hlt (hMid_lt_S2 L h2 s hs)
        · rintro (h1 | ⟨r, hr, rfl⟩)
          · exact ⟨hS1_sub h1, hS1_lt_Mid L h1 s hs⟩
          · have hr' : r < s := Finset.mem_range.mp hr
            exact ⟨hMid_mem r (lt_trans hr' hs), (hMid_ord r s (lt_trans hr' hs) hs).mpr hr'⟩
      rw [hfilt, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (fun a b h => by
          have := hL_idx_inj h; omega), Finset.card_range]
      refine Finset.disjoint_of_subset_right ?_ hdisj_S1_Mid
      intro L hL
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hL
      exact Finset.mem_image.mpr
        ⟨r, Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hr) hs), rfl⟩
  -- Positive step partition for (p, g.1 p)
  have hpart_pos1 : ∀ (p : UpperHalfPlane) (hp : ∀ L ∈ Z, p ∉ L),
      let q := g.1 p
      let S := (sep_finite hZ_geod hZ_locfin p q).toFinset
      ∃ (j0 : ℤ) (tail : ℕ),
        (∀ i : ℤ, p ∈ PosSide (L_idx i) ↔ i < j0) ∧
        (∀ i : ℤ, p ∈ NegSide (L_idx i) ↔ j0 ≤ i) ∧
        S.card = 2 * tail + k ∧
        ∀ r : ℕ, r < k →
          L_idx (j0 + (r : ℤ)) ∈ S ∧
          (S.filter (fun L => SepLt p L (L_idx (j0 + (r : ℤ))))).card = tail + r := by
    intro p hp q S
    obtain ⟨j0, hj0_pos, hj0_neg⟩ := hI_ex p hp
    have hq_eq : q = (g ^ (1 : ℤ)).1 p := by simp [q]
    have hq_not : ∀ L ∈ Z, q ∉ L := by
      intro L hL hqL
      have : p ∈ (g ^ (-1 : ℤ)).1 '' L := ⟨q, hqL, by
        rw [hq_eq, ← psl_mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, psl_one_apply]⟩
      exact hp _ (hZ_inv _ (hgpow_mem (-1)) _ hL) this
    have hq_pos : ∀ i : ℤ, q ∈ PosSide (L_idx i) ↔ i < j0 + (k : ℤ) := by
      intro i
      have hshift : q ∈ PosSide (L_idx i) ↔ p ∈ PosSide (L_idx (i - (k : ℤ))) := by
        have h1 := hL_idx_pos_shift (-1) i
        have h2 : i + (-1 : ℤ) * (k : ℤ) = i - (k : ℤ) := by ring
        rw [h2] at h1; rw [← h1]
        constructor
        · intro h; exact ⟨q, h, by
            rw [hq_eq, ← psl_mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, psl_one_apply]⟩
        · rintro ⟨z, hz, hzeq⟩
          have : z = q := by
            have := congrArg (g ^ (1 : ℤ)).1 hzeq
            rw [hq_eq]
            rwa [← psl_mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, psl_one_apply] at this
          rwa [← this]
      rw [hshift, hj0_pos]; omega
    have hq_neg : ∀ i : ℤ, q ∈ NegSide (L_idx i) ↔ j0 + (k : ℤ) ≤ i := by
      intro i
      have hLi := hL_idx_Zg i
      constructor
      · intro hni
        by_contra hlt; push Not at hlt
        exact Set.disjoint_left.mp (disjoint_posSide_negSide (hZ_geod _ hLi.1) hLi.2.2 hLi.2.1)
          ((hq_pos i).mpr hlt) hni
      · intro hge
        have hnotP : q ∉ PosSide (L_idx i) := fun h => by have := (hq_pos i).mp h; omega
        exact (mem_posSide_or_negSide (hZ_geod _ hLi.1) hLi.2.2 hLi.2.1
          (hq_not _ hLi.1)).resolve_left hnotP
    have hTp_fin : {L ∈ Z | Disjoint L L0 ∧ ∀ z ∈ L0, Separates L p z}.Finite :=
      (sep_finite hZ_geod hZ_locfin p (iPt 1 one_pos)).subset
        (fun L h => ⟨h.1, h.2.2 _ (iPt_mem_L0 1 one_pos)⟩)
    have hTq_fin : {L ∈ Z | Disjoint L L0 ∧ ∀ z ∈ L0, Separates L q z}.Finite :=
      (sep_finite hZ_geod hZ_locfin q (iPt 1 one_pos)).subset
        (fun L h => ⟨h.1, h.2.2 _ (iPt_mem_L0 1 one_pos)⟩)
    let Tp : Finset (Set UpperHalfPlane) := hTp_fin.toFinset
    let Tq : Finset (Set UpperHalfPlane) := hTq_fin.toFinset
    have hTp_card_eq_Tq : Tp.card = Tq.card := by
      refine Finset.card_bij (fun L _ => g.1 '' L) ?_ ?_ ?_
      · intro L hL
        rw [Set.Finite.mem_toFinset] at hL ⊢
        refine ⟨hZ_inv _ hg_mem _ hL.1, ?_, ?_⟩
        · rw [Set.disjoint_left]
          rintro _ ⟨a, ha, rfl⟩ hmem
          have : a ∈ L0 := by
            have := dilPSL_zpow_preserves_L0 lam hlam0 (-1)
            rw [← this]; exact ⟨_, hmem, by
              rw [show g ^ (-1 : ℤ) = g⁻¹ from zpow_neg_one g, psl_inv_mul_apply]⟩
          exact Set.disjoint_left.mp hL.2.1 ha this
        · intro z hz
          have hz' : g⁻¹.1 z ∈ L0 := by
            rw [← dilPSL_zpow_preserves_L0 lam hlam0 (-1), zpow_neg_one]; exact ⟨z, hz, rfl⟩
          have := (separates_smul g).mpr (hL.2.2 _ hz')
          rwa [psl_mul_inv_apply] at this
      · intro L₁ _ L₂ _ heq
        have h1 := congrArg (fun A => g⁻¹.1 '' A) heq
        change g⁻¹.1 '' (g.1 '' L₁) = g⁻¹.1 '' (g.1 '' L₂) at h1
        rwa [psl_inv_image_image, psl_inv_image_image] at h1
      · intro L hL
        rw [Set.Finite.mem_toFinset] at hL
        refine ⟨g⁻¹.1 '' L, ?_, psl_image_inv_image g L⟩
        rw [Set.Finite.mem_toFinset]
        refine ⟨hZ_inv _ (Γ.inv_mem hg_mem) _ hL.1, ?_, ?_⟩
        · rw [Set.disjoint_left]
          rintro _ ⟨a, ha, rfl⟩ hmem
          have : a ∈ L0 := by
            rw [← dilPSL_zpow_preserves_L0 lam hlam0 1, zpow_one]
            exact ⟨_, hmem, psl_mul_inv_apply g a⟩
          exact Set.disjoint_left.mp hL.2.1 ha this
        · intro z hz
          have hz' : g.1 z ∈ L0 := by
            rw [← dilPSL_zpow_preserves_L0 lam hlam0 1, zpow_one]; exact ⟨z, hz, rfl⟩
          have := (separates_smul g⁻¹).mpr (hL.2.2 _ hz')
          dsimp only [q] at this; rwa [psl_inv_mul_apply, psl_inv_mul_apply] at this
    let S1 : Finset (Set UpperHalfPlane) := Tp \ Tq
    let S2 : Finset (Set UpperHalfPlane) := Tq \ Tp
    let Mid : Finset (Set UpperHalfPlane) :=
      (Finset.range k).image (fun r : ℕ => L_idx (j0 + (r : ℤ)))
    have hS1_eq_S2 : S1.card = S2.card := by
      have h1 := Finset.card_sdiff_add_card_inter Tp Tq
      have h2 := Finset.card_sdiff_add_card_inter Tq Tp
      rw [Finset.inter_comm] at h2; dsimp only [S1, S2]; omega
    have hMid_card : Mid.card = k := by
      dsimp only [Mid]
      rw [Finset.card_image_of_injective _ (fun a b h => by have := hL_idx_inj h; omega),
        Finset.card_range]
    have hMid_mem : ∀ r : ℕ, r < k → L_idx (j0 + (r : ℤ)) ∈ S := by
      intro r hr
      rw [Set.Finite.mem_toFinset]
      have hLi := hL_idx_Zg (j0 + (r : ℤ))
      refine ⟨hLi.1, ?_⟩
      rw [separates_iff_posSide_negSide (hZ_geod _ hLi.1) hLi.2.2 hLi.2.1]
      exact Or.inr ⟨(hj0_neg _).mpr (by omega), (hq_pos _).mpr (by omega)⟩
    have hS1_sub : S1 ⊆ S := by
      intro L hL
      rw [Finset.mem_sdiff, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hL
      rw [Set.Finite.mem_toFinset]
      refine ⟨hL.1.1, ?_⟩
      obtain ⟨h, hL_eq⟩ := hZ_geod L hL.1.1
      have hL0_sub := preconnected_subset_halfplane isPreconnected_L0 (hL_eq.symm ▸ hL.1.2.1.symm)
      have hsep_p :=
        (separates_iff_of_eq h hL_eq).mp (hL.1.2.2 (iPt 1 one_pos) (iPt_mem_L0 1 one_pos))
      have hnot_q : ¬ Separates L q (iPt 1 one_pos) := by
        intro hs; apply hL.2; refine ⟨hL.1.1, hL.1.2.1, fun z hz => ?_⟩
        rw [separates_iff_of_eq h hL_eq] at hs ⊢
        rcases hL0_sub with hP | hN
        · rcases hs with ⟨_, h1N⟩ | ⟨hqN, _⟩
          · exact absurd (hP (iPt_mem_L0 1 one_pos)) (fun h1P => not_mem_pos_and_neg h h1P h1N)
          · exact Or.inr ⟨hqN, hP hz⟩
        · rcases hs with ⟨hqP, _⟩ | ⟨_, h1P⟩
          · exact Or.inl ⟨hqP, hN hz⟩
          · exact absurd (hN (iPt_mem_L0 1 one_pos)) (fun h1N => not_mem_pos_and_neg h h1P h1N)
      rw [separates_iff_of_eq h hL_eq] at hnot_q ⊢
      have hq_side : q ∈ h.1 '' H0Pos ∨ q ∈ h.1 '' H0Neg := by
        have hne0 : (h⁻¹.1 q : ℂ).re ≠ 0 := by
          intro h0; apply hq_not L hL.1.1; rw [← hL_eq]; exact ⟨h⁻¹.1 q, h0, psl_mul_inv_apply h q⟩
        rcases lt_or_gt_of_ne hne0 with hlt | hgt
        · right; exact ⟨h⁻¹.1 q, hlt, psl_mul_inv_apply h q⟩
        · left; exact ⟨h⁻¹.1 q, hgt, psl_mul_inv_apply h q⟩
      rcases hsep_p with ⟨hpP, h1N⟩ | ⟨hpN, h1P⟩
      · rcases hq_side with hqP | hqN
        · exact absurd (Or.inl ⟨hqP, h1N⟩) hnot_q
        · exact Or.inl ⟨hpP, hqN⟩
      · rcases hq_side with hqP | hqN
        · exact Or.inr ⟨hpN, hqP⟩
        · exact absurd (Or.inr ⟨hqN, h1P⟩) hnot_q
    have hS2_sub : S2 ⊆ S := by
      intro L hL
      rw [Finset.mem_sdiff, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hL
      rw [Set.Finite.mem_toFinset]
      refine ⟨hL.1.1, ?_⟩
      obtain ⟨h, hL_eq⟩ := hZ_geod L hL.1.1
      have hL0_sub := preconnected_subset_halfplane isPreconnected_L0 (hL_eq.symm ▸ hL.1.2.1.symm)
      have hsep_q :=
        (separates_iff_of_eq h hL_eq).mp (hL.1.2.2 (iPt 1 one_pos) (iPt_mem_L0 1 one_pos))
      have hnot_p : ¬ Separates L p (iPt 1 one_pos) := by
        intro hs; apply hL.2; refine ⟨hL.1.1, hL.1.2.1, fun z hz => ?_⟩
        rw [separates_iff_of_eq h hL_eq] at hs ⊢
        rcases hL0_sub with hP | hN
        · rcases hs with ⟨_, h1N⟩ | ⟨hpN, _⟩
          · exact absurd (hP (iPt_mem_L0 1 one_pos)) (fun h1P => not_mem_pos_and_neg h h1P h1N)
          · exact Or.inr ⟨hpN, hP hz⟩
        · rcases hs with ⟨hpP, _⟩ | ⟨_, h1P⟩
          · exact Or.inl ⟨hpP, hN hz⟩
          · exact absurd (hN (iPt_mem_L0 1 one_pos)) (fun h1N => not_mem_pos_and_neg h h1P h1N)
      rw [separates_iff_of_eq h hL_eq] at hnot_p ⊢
      have hp_side : p ∈ h.1 '' H0Pos ∨ p ∈ h.1 '' H0Neg := by
        have hne0 : (h⁻¹.1 p : ℂ).re ≠ 0 := by
          intro h0; apply hp L hL.1.1; rw [← hL_eq]; exact ⟨h⁻¹.1 p, h0, psl_mul_inv_apply h p⟩
        rcases lt_or_gt_of_ne hne0 with hlt | hgt
        · right; exact ⟨h⁻¹.1 p, hlt, psl_mul_inv_apply h p⟩
        · left; exact ⟨h⁻¹.1 p, hgt, psl_mul_inv_apply h p⟩
      rcases hsep_q with ⟨hqP, h1N⟩ | ⟨hqN, h1P⟩
      · rcases hp_side with hpP | hpN
        · exact absurd (Or.inl ⟨hpP, h1N⟩) hnot_p
        · exact Or.inr ⟨hpN, hqP⟩
      · rcases hp_side with hpP | hpN
        · exact Or.inl ⟨hpP, hqN⟩
        · exact absurd (Or.inr ⟨hpN, h1P⟩) hnot_p
    have hS_eq : S = S1 ∪ Mid ∪ S2 := by
      ext L; simp only [Finset.mem_union]; constructor
      · intro hLS
        have hLS' := (Set.Finite.mem_toFinset _).mp hLS
        by_cases hLZg : L ∈ Zg
        · left; right
          obtain ⟨i, rfl⟩ := hL_idx_surj L hLZg
          have hsep :=
            (separates_iff_posSide_negSide (hZ_geod _ hLZg.1) hLZg.2.2 hLZg.2.1).mp hLS'.2
          have hi_bounds : j0 ≤ i ∧ i < j0 + (k : ℤ) := by
            rcases hsep with ⟨hpP, hqN⟩ | ⟨hpN, hqP⟩
            · have := (hj0_pos i).mp hpP; have := (hq_neg i).mp hqN; omega
            · exact ⟨(hj0_neg i).mp hpN, (hq_pos i).mp hqP⟩
          dsimp only [Mid]; rw [Finset.mem_image]
          refine ⟨(i - j0).toNat, Finset.mem_range.mpr (by omega), ?_⟩
          congr 1; omega
        · have hdisj0 : Disjoint L L0 := by
            by_cases hEq : L = L0
            · exact absurd (by simpa [hq_eq] using hEq ▸ hLS'.2) (hL0_no_sep p 1)
            · rw [Set.disjoint_iff_inter_eq_empty]
              by_contra hne
              exact hLZg ⟨hLS'.1, Set.nonempty_iff_ne_empty.mpr hne, hEq⟩
          obtain ⟨h, hL_eq⟩ := hZ_geod L hLS'.1
          have hL0_sub := preconnected_subset_halfplane isPreconnected_L0 (hL_eq.symm ▸ hdisj0.symm)
          have hsep := (separates_iff_of_eq h hL_eq).mp hLS'.2
          rcases hL0_sub with hP | hN
          · rcases hsep with ⟨hpP, hqN⟩ | ⟨hpN, hqP⟩
            · right; rw [Finset.mem_sdiff, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
              refine ⟨⟨hLS'.1, hdisj0,
                fun z hz => (separates_iff_of_eq h hL_eq).mpr (Or.inr ⟨hqN, hP hz⟩)⟩, ?_⟩
              rintro ⟨_, _, hbad⟩
              rcases (separates_iff_of_eq h hL_eq).mp
                (hbad _ (iPt_mem_L0 1 one_pos)) with ⟨_, h1N⟩ | ⟨hpN', _⟩
              · exact not_mem_pos_and_neg h (hP (iPt_mem_L0 1 one_pos)) h1N
              · exact not_mem_pos_and_neg h hpP hpN'
            · left; left; rw [Finset.mem_sdiff, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
              refine ⟨⟨hLS'.1, hdisj0,
                fun z hz => (separates_iff_of_eq h hL_eq).mpr (Or.inr ⟨hpN, hP hz⟩)⟩, ?_⟩
              rintro ⟨_, _, hbad⟩
              rcases (separates_iff_of_eq h hL_eq).mp
                (hbad _ (iPt_mem_L0 1 one_pos)) with ⟨_, h1N⟩ | ⟨hqN', _⟩
              · exact not_mem_pos_and_neg h (hP (iPt_mem_L0 1 one_pos)) h1N
              · exact not_mem_pos_and_neg h hqP hqN'
          · rcases hsep with ⟨hpP, hqN⟩ | ⟨hpN, hqP⟩
            · left; left; rw [Finset.mem_sdiff, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
              refine ⟨⟨hLS'.1, hdisj0,
                fun z hz => (separates_iff_of_eq h hL_eq).mpr (Or.inl ⟨hpP, hN hz⟩)⟩, ?_⟩
              rintro ⟨_, _, hbad⟩
              rcases (separates_iff_of_eq h hL_eq).mp
                (hbad _ (iPt_mem_L0 1 one_pos)) with ⟨hqP', _⟩ | ⟨_, h1P⟩
              · exact not_mem_pos_and_neg h hqP' hqN
              · exact not_mem_pos_and_neg h h1P (hN (iPt_mem_L0 1 one_pos))
            · right; rw [Finset.mem_sdiff, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
              refine ⟨⟨hLS'.1, hdisj0,
                fun z hz => (separates_iff_of_eq h hL_eq).mpr (Or.inl ⟨hqP, hN hz⟩)⟩, ?_⟩
              rintro ⟨_, _, hbad⟩
              rcases (separates_iff_of_eq h hL_eq).mp
                (hbad _ (iPt_mem_L0 1 one_pos)) with ⟨hpP', _⟩ | ⟨_, h1P⟩
              · exact not_mem_pos_and_neg h hpP' hpN
              · exact not_mem_pos_and_neg h h1P (hN (iPt_mem_L0 1 one_pos))
      · rintro ((h1 | hM) | h2)
        · exact hS1_sub h1
        · dsimp only [Mid] at hM
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hM
          exact hMid_mem r (Finset.mem_range.mp hr)
        · exact hS2_sub h2
    have hdisj_S1_Mid : Disjoint S1 Mid := by
      rw [Finset.disjoint_left]
      intro L h1 hM
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hM
      have hdisj0 := ((Set.Finite.mem_toFinset _).mp (Finset.mem_sdiff.mp h1).1).2.1
      obtain ⟨z, hz1, hz2⟩ := (hL_idx_Zg _).2.1
      exact Set.disjoint_left.mp hdisj0 hz1 hz2
    have hdisj_S2_Mid : Disjoint S2 Mid := by
      rw [Finset.disjoint_left]
      intro L h2 hM
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hM
      have hdisj0 := ((Set.Finite.mem_toFinset _).mp (Finset.mem_sdiff.mp h2).1).2.1
      obtain ⟨z, hz1, hz2⟩ := (hL_idx_Zg _).2.1
      exact Set.disjoint_left.mp hdisj0 hz1 hz2
    have hdisj_S1_S2 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro L h1 h2
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    have hS1_lt_Mid : ∀ L ∈ S1, ∀ r < k, SepLt p L (L_idx (j0 + (r : ℤ))) := by
      intro L hL r _
      have hL1 := (Set.Finite.mem_toFinset _).mp (Finset.mem_sdiff.mp hL).1
      obtain ⟨h, hL_eq⟩ := hZ_geod L hL1.1
      have hLi := hL_idx_Zg (j0 + (r : ℤ))
      obtain ⟨hi_h, hi_L⟩ := hZ_geod _ hLi.1
      have hL_ne : L ≠ L_idx (j0 + (r : ℤ)) := by
        intro heq; subst heq
        obtain ⟨z, hz1, hz2⟩ := hLi.2.1
        exact Set.disjoint_left.mp hL1.2.1 hz1 hz2
      have hconn : IsPreconnected (L_idx (j0 + (r : ℤ))) := by
        rw [← hi_L]; exact isPreconnected_L0.image hi_h.1 (continuous_psl hi_h).continuousOn
      obtain ⟨z0, hz0_Li, hz0_L0⟩ := hLi.2.1
      have hsep0 := (separates_iff_of_eq h hL_eq).mp (hL1.2.2 z0 hz0_L0)
      rcases preconnected_subset_halfplane hconn
        (hL_eq.symm ▸ (hZ_disj _ hL1.1 _ hLi.1 hL_ne).symm) with hP | hN
      · rcases hsep0 with ⟨hpP, hz0N⟩ | ⟨hpN, _⟩
        · exact absurd (hP hz0_Li) (fun h0 => not_mem_pos_and_neg h h0 hz0N)
        · intro z hz; rw [separates_iff_of_eq h hL_eq]; exact Or.inr ⟨hpN, hP hz⟩
      · rcases hsep0 with ⟨hpP, _⟩ | ⟨_, hz0P⟩
        · intro z hz; rw [separates_iff_of_eq h hL_eq]; exact Or.inl ⟨hpP, hN hz⟩
        · exact absurd (hN hz0_Li) (fun h0 => not_mem_pos_and_neg h hz0P h0)
    have hMid_lt_S2 : ∀ L ∈ S2, ∀ r < k, ¬ SepLt p L (L_idx (j0 + (r : ℤ))) := by
      intro L hL r _ hbad
      have hL2 := Finset.mem_sdiff.mp hL
      have hL2_1 := (Set.Finite.mem_toFinset _).mp hL2.1
      obtain ⟨h, hL_eq⟩ := hZ_geod L hL2_1.1
      have hLi := hL_idx_Zg (j0 + (r : ℤ))
      obtain ⟨z0, hz0_Li, hz0_L0⟩ := hLi.2.1
      have hsep0 := (separates_iff_of_eq h hL_eq).mp (hbad z0 hz0_Li)
      have hL0_sub := preconnected_subset_halfplane isPreconnected_L0 (hL_eq.symm ▸ hL2_1.2.1.symm)
      apply hL2.2; rw [Set.Finite.mem_toFinset]
      refine ⟨hL2_1.1, hL2_1.2.1, fun z hz => ?_⟩
      rw [separates_iff_of_eq h hL_eq]
      rcases hL0_sub with hP | hN
      · rcases hsep0 with ⟨_, hz0N⟩ | ⟨hpN, _⟩
        · exact absurd (hP hz0_L0) (fun h0 => not_mem_pos_and_neg h h0 hz0N)
        · exact Or.inr ⟨hpN, hP hz⟩
      · rcases hsep0 with ⟨hpP, _⟩ | ⟨_, hz0P⟩
        · exact Or.inl ⟨hpP, hN hz⟩
        · exact absurd (hN hz0_L0) (fun h0 => not_mem_pos_and_neg h hz0P h0)
    have hMid_ord : ∀ r₁ r₂ : ℕ, r₁ < k → r₂ < k →
        (SepLt p (L_idx (j0 + (r₁ : ℤ))) (L_idx (j0 + (r₂ : ℤ))) ↔ r₁ < r₂) := by
      intro r₁ r₂ hr₁ hr₂
      have hL1 := hL_idx_Zg (j0 + (r₁ : ℤ))
      have hL2 := hL_idx_Zg (j0 + (r₂ : ℤ))
      constructor
      · intro hlt
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hgt
        · obtain ⟨z, hz, _⟩ := hL1.2.1
          exact sepLt_irrefl p _ ⟨z, hz⟩ hlt
        · have hnest := heightL_lt_nesting (hZ_geod _ hL2.1) hL2.2.2 hL2.2.1
            (hZ_geod _ hL1.1) hL1.2.2 hL1.2.1
            (hZ_disj _ hL2.1 _ hL1.1 (fun heq => by have := hL_idx_inj heq; omega))
            (hL_idx_strictMono (by omega))
          obtain ⟨z, hz, _⟩ := hL2.2.1
          have hsep :=
            (separates_iff_posSide_negSide (hZ_geod _ hL1.1) hL1.2.2 hL1.2.1).mp (hlt z hz)
          have hpN : p ∈ NegSide (L_idx (j0 + (r₁ : ℤ))) := (hj0_neg _).mpr (by omega)
          rcases hsep with ⟨hpP, _⟩ | ⟨_, hzP⟩
          · exact Set.disjoint_left.mp (disjoint_posSide_negSide (hZ_geod _ hL1.1) hL1.2.2 hL1.2.1)
              hpP hpN
          · exact Set.disjoint_left.mp (disjoint_posSide_negSide (hZ_geod _ hL1.1) hL1.2.2 hL1.2.1)
              hzP (hnest.2.1 hz)
      · intro hlt z hz
        have hnest := heightL_lt_nesting (hZ_geod _ hL1.1) hL1.2.2 hL1.2.1
          (hZ_geod _ hL2.1) hL2.2.2 hL2.2.1
          (hZ_disj _ hL1.1 _ hL2.1 (fun heq => by have := hL_idx_inj heq; omega))
          (hL_idx_strictMono (by omega))
        rw [separates_iff_posSide_negSide (hZ_geod _ hL1.1) hL1.2.2 hL1.2.1]
        exact Or.inr ⟨(hj0_neg _).mpr (by omega), hnest.1 hz⟩
    refine ⟨j0, S1.card, hj0_pos, hj0_neg, ?_, ?_⟩
    · rw [hS_eq, Finset.card_union_of_disjoint
        (Finset.disjoint_union_left.mpr ⟨hdisj_S1_S2, hdisj_S2_Mid.symm⟩),
        Finset.card_union_of_disjoint hdisj_S1_Mid, hMid_card, ← hS1_eq_S2]
      ring
    · intro r hr
      refine ⟨hMid_mem r hr, ?_⟩
      have hfilt : S.filter (fun L => SepLt p L (L_idx (j0 + (r : ℤ)))) =
          S1 ∪ (Finset.range r).image (fun r' : ℕ => L_idx (j0 + (r' : ℤ))) := by
        ext L; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨hLS, hlt⟩
          rw [hS_eq] at hLS
          simp only [Finset.mem_union] at hLS
          rcases hLS with (h1 | hM) | h2
          · exact Or.inl h1
          · right
            dsimp only [Mid] at hM
            obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hM
            exact ⟨r', Finset.mem_range.mpr
              ((hMid_ord r' r (Finset.mem_range.mp hr') hr).mp hlt), rfl⟩
          · exact absurd hlt (hMid_lt_S2 L h2 r hr)
        · rintro (h1 | ⟨r', hr', rfl⟩)
          · exact ⟨hS1_sub h1, hS1_lt_Mid L h1 r hr⟩
          · have hr'' : r' < r := Finset.mem_range.mp hr'
            exact ⟨hMid_mem r' (lt_trans hr'' hr), (hMid_ord r' r (lt_trans hr'' hr) hr).mpr hr''⟩
      rw [hfilt, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (fun a b h => by
          have := hL_idx_inj h; omega), Finset.card_range]
      refine Finset.disjoint_of_subset_right ?_ hdisj_S1_Mid
      intro L hL
      obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hL
      exact Finset.mem_image.mpr
        ⟨r', Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hr') hr), rfl⟩
  -- Step 4: Compare S = Sep w (g^{-n} w) = Sep w (v w) via Rank Lemma!
  let w_g := (g ^ (-(n : ℤ))).1 w
  let S_g := (sep_finite hZ_geod hZ_locfin w w_g).toFinset
  let w_u := u.1 w
  have hwu_not : ∀ L ∈ Z, w_u ∉ L := by
    intro L hL hmem
    exact hw_not _ (hZ_inv _ (Γ.inv_mem hu_mem) _ hL) ⟨w_u, hmem, psl_inv_mul_apply u w⟩
  let S_u := (sep_finite hZ_geod hZ_locfin w_u (g.1 w_u)).toFinset
  -- Show Separates L w (v.1 w) ↔ Separates L w w_g for all L ∈ Z
  have hsep_eq : ∀ L ∈ Z, Separates L w (v.1 w) ↔ Separates L w w_g := by
    intro L hL
    have hnsep_vg : ¬ Separates L w_g (v.1 w) := by
      have hgnL : (g ^ n).1 '' L ∈ Z := hZ_inv _ (Γ.pow_mem hg_mem n) _ hL
      have h0 := hno_sep _ hgnL
      intro hs
      apply h0
      have hs' := (separates_smul (g ^ n)).mpr hs
      have h1 : (g ^ n).1 w_g = w := by
        dsimp only [w_g]
        rw [← zpow_natCast, ← psl_mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, psl_one_apply]
      rw [h1, ← psl_mul_apply] at hs'
      exact hs'
    obtain ⟨h, hL_eq⟩ := hZ_geod L hL
    have hv_not : v.1 w ∉ L := by
      intro hmem
      have hv_mem : v ∈ Γ := Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hu_mem) hg_mem) hu_mem
      exact hw_not _ (hZ_inv _ (Γ.inv_mem hv_mem) _ hL) ⟨v.1 w, hmem, psl_inv_mul_apply v w⟩
    have hwg_not : w_g ∉ L := by
      intro hmem
      exact hw_not _ (hZ_inv _ (hgpow_mem n) _ hL) ⟨w_g, hmem, by
        dsimp only [w_g]
        rw [← psl_mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, psl_one_apply]⟩
    have hside : ∀ p : UpperHalfPlane, p ∉ L → p ∈ h.1 '' H0Pos ∨ p ∈ h.1 '' H0Neg := by
      intro p hp
      have hne0 : (h⁻¹.1 p : ℂ).re ≠ 0 := by
        intro h0; apply hp; rw [← hL_eq]; exact ⟨h⁻¹.1 p, h0, psl_mul_inv_apply h p⟩
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · right; exact ⟨h⁻¹.1 p, hlt, psl_mul_inv_apply h p⟩
      · left; exact ⟨h⁻¹.1 p, hgt, psl_mul_inv_apply h p⟩
    rw [separates_iff_of_eq h hL_eq, separates_iff_of_eq h hL_eq]
    rw [separates_iff_of_eq h hL_eq] at hnsep_vg
    rcases hside w (hw_not L hL) with hwP | hwN <;>
    rcases hside (v.1 w) hv_not with hvP | hvN <;>
    rcases hside w_g hwg_not with hwgP | hwgN
    · constructor <;> rintro (⟨_, h2⟩ | ⟨h1, _⟩)
      · exact absurd h2 (not_mem_pos_and_neg h hvP)
      · exact absurd h1 (not_mem_pos_and_neg h hwP)
      · exact absurd h2 (not_mem_pos_and_neg h hwgP)
      · exact absurd h1 (not_mem_pos_and_neg h hwP)
    · exact absurd (Or.inr ⟨hwgN, hvP⟩) hnsep_vg
    · exact absurd (Or.inl ⟨hwgP, hvN⟩) hnsep_vg
    · exact ⟨fun _ => Or.inl ⟨hwP, hwgN⟩, fun _ => Or.inl ⟨hwP, hvN⟩⟩
    · exact ⟨fun _ => Or.inr ⟨hwN, hwgP⟩, fun _ => Or.inr ⟨hwN, hvP⟩⟩
    · exact absurd (Or.inr ⟨hwgN, hvP⟩) hnsep_vg
    · exact absurd (Or.inl ⟨hwgP, hvN⟩) hnsep_vg
    · constructor <;> rintro (⟨h1, _⟩ | ⟨_, h2⟩)
      · exact absurd hwN (not_mem_pos_and_neg h h1)
      · exact absurd hvN (not_mem_pos_and_neg h h2)
      · exact absurd hwN (not_mem_pos_and_neg h h1)
      · exact absurd hwgN (not_mem_pos_and_neg h h2)
  -- Bijection u⁻¹ '' _ : S_u ≃ S_g preserving SepLt
  have hSu_to_Sg : S_g = S_u.image (fun L => u⁻¹.1 '' L) := by
    ext L; dsimp only [S_g, S_u]
    simp only [Finset.mem_image, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨hLZ, hsep⟩
      refine ⟨u.1 '' L, ⟨hZ_inv _ hu_mem _ hLZ, ?_⟩, psl_inv_image_image u L⟩
      have hs := (separates_smul u).mpr ((hsep_eq L hLZ).mpr hsep)
      have hgv : u.1 (v.1 w) = g.1 w_u := by
        dsimp only [v, w_u]; rw [← psl_mul_apply, ← psl_mul_apply]
        have : u * (u⁻¹ * g * u) = g * u := by group
        rw [this]
      rwa [hgv] at hs
    · rintro ⟨M, ⟨hMZ, hsep⟩, rfl⟩
      have hLZ : u⁻¹.1 '' M ∈ Z := hZ_inv _ (Γ.inv_mem hu_mem) _ hMZ
      refine ⟨hLZ, (hsep_eq _ hLZ).mp ?_⟩
      have hs := (separates_smul u⁻¹).mpr hsep
      have h1 : u⁻¹.1 w_u = w := psl_inv_mul_apply u w
      have h2 : u⁻¹.1 (g.1 w_u) = v.1 w := by
        dsimp only [v, w_u]; rw [← psl_mul_apply, ← psl_mul_apply]
      rwa [h1, h2] at hs
  obtain ⟨I0, m_g, hI0_pos, hI0_neg, hSg_card, hSg_rank⟩ := hpart_neg w hw_not n hn
  obtain ⟨j0, m_v, hj0_pos, hj0_neg, hSu_card, hSu_rank⟩ := hpart_pos1 w_u hwu_not
  have hcard_eq : S_g.card = S_u.card := by
    rw [hSu_to_Sg, Finset.card_image_of_injective]
    intro A B heq
    have h1 := congrArg (fun X => u.1 '' X) heq
    change u.1 '' (u⁻¹.1 '' A) = u.1 '' (u⁻¹.1 '' B) at h1
    rwa [psl_image_inv_image, psl_image_inv_image] at h1
  have h2eq : 2 * m_g + n * k = 2 * m_v + k := by
    rw [← hSg_card, ← hSu_card, hcard_eq]
  have hmg_le_mv : m_g ≤ m_v := by
    have : 1 * k ≤ n * k := Nat.mul_le_mul_right k hn
    omega
  set d : ℕ := m_v - m_g
  have hd_eq : 2 * d = (n - 1) * k := by
    have hnk : (n - 1) * k + k = n * k := by
      have : n - 1 + 1 = n := by omega
      calc (n - 1) * k + k = (n - 1 + 1) * k := by ring
      _ = n * k := by rw [this]
    omega
  have hd_add_le : d + k ≤ n * k := by
    have : (n + 1) * k ≤ 2 * (n * k) := by nlinarith
    have h2 : 2 * (d + k) = (n + 1) * k := by
      have hnk : (n - 1) * k + 2 * k = (n + 1) * k := by
        have : n - 1 + 2 = n + 1 := by omega
        calc (n - 1) * k + 2 * k = (n - 1 + 2) * k := by ring
        _ = (n + 1) * k := by rw [this]
      omega
    omega
  -- Rank identification for all 0 ≤ r < k: u⁻¹ '' L_idx (j0 + r) = L_idx (I0 - 1 - d - r)
  have hident : ∀ r : ℕ, r < k →
      u⁻¹.1 '' L_idx (j0 + (r : ℤ)) = L_idx (I0 - 1 - (d : ℤ) - (r : ℤ)) ∧
      u⁻¹.1 '' PosSide (L_idx (j0 + (r : ℤ))) = NegSide (L_idx (I0 - 1 - (d : ℤ) - (r : ℤ))) := by
    intro r hr
    have hdr_lt : d + r < n * k := by omega
    have hr_Su := hSu_rank r hr
    have hs_Sg := hSg_rank (d + r) hdr_lt
    have hmem_u : u⁻¹.1 '' L_idx (j0 + (r : ℤ)) ∈ S_g := by
      rw [hSu_to_Sg]; exact Finset.mem_image.mpr ⟨_, hr_Su.1, rfl⟩
    have hrank_u :
        (S_g.filter (fun L => SepLt w L (u⁻¹.1 '' L_idx (j0 + (r : ℤ))))).card = m_v + r := by
      rw [← hr_Su.2]
      refine Finset.card_bij (fun L _ => u.1 '' L) ?_ ?_ ?_
      · intro L hL
        rw [Finset.mem_filter] at hL ⊢
        rw [hSu_to_Sg, Finset.mem_image] at hL
        obtain ⟨⟨M, hM, rfl⟩, hlt⟩ := hL
        rw [psl_image_inv_image]
        refine ⟨hM, ?_⟩
        have hlt' := (sepLt_smul u).mpr hlt
        rwa [psl_image_inv_image, psl_image_inv_image] at hlt'
      · intro L₁ _ L₂ _ heq
        have h1 := congrArg (fun X => u⁻¹.1 '' X) heq
        change u⁻¹.1 '' (u.1 '' L₁) = u⁻¹.1 '' (u.1 '' L₂) at h1
        rwa [psl_inv_image_image, psl_inv_image_image] at h1
      · intro M hM
        rw [Finset.mem_filter] at hM
        refine ⟨u⁻¹.1 '' M, ?_, psl_image_inv_image u M⟩
        rw [Finset.mem_filter]
        refine ⟨by rw [hSu_to_Sg]; exact Finset.mem_image.mpr ⟨M, hM.1, rfl⟩, ?_⟩
        have hlt' := (sepLt_smul u⁻¹).mpr hM.2
        rwa [psl_inv_mul_apply] at hlt'
    have hEq_L : u⁻¹.1 '' L_idx (j0 + (r : ℤ)) = L_idx (I0 - 1 - ((d + r : ℕ) : ℤ)) := by
      refine rank_eq_imp_eq S_g (SepLt w) ?_ ?_ ?_ hmem_u hs_Sg.1 ?_
      · intro L hL
        have hLZ := ((Set.Finite.mem_toFinset _).mp hL).1
        obtain ⟨h, hEq⟩ := hZ_geod L hLZ
        exact sepLt_irrefl w L ⟨h.1 (iPt 1 one_pos), hEq ▸ ⟨_, iPt_mem_L0 1 one_pos, rfl⟩⟩
      · intro a ha b hb c _ hab hbc
        exact sepLt_trans (hZ_geod a ((Set.Finite.mem_toFinset _).mp ha).1)
          (hZ_geod b ((Set.Finite.mem_toFinset _).mp hb).1) hab hbc
      · intro a ha b hb hne
        have ha' := (Set.Finite.mem_toFinset _).mp ha
        have hb' := (Set.Finite.mem_toFinset _).mp hb
        exact sepLt_trichotomy ha'.2 hb'.2 (hZ_disj a ha'.1 b hb'.1 hne)
      · rw [hrank_u, hs_Sg.2]; omega
    have hidx_eq : I0 - 1 - ((d + r : ℕ) : ℤ) = I0 - 1 - (d : ℤ) - (r : ℤ) := by push_cast; ring
    rw [hidx_eq] at hEq_L
    refine ⟨hEq_L, ?_⟩
    -- Check half-plane orientation using w!
    have hL1 := hL_idx_Zg (j0 + (r : ℤ))
    have hL2 := hL_idx_Zg (I0 - 1 - (d : ℤ) - (r : ℤ))
    obtain ⟨h₁, h₁L, h₁P, h₁N, _, _⟩ := posSide_negSide_eq_frame (hZ_geod _ hL1.1) hL1.2.2 hL1.2.1
    obtain ⟨h₂, h₂L, h₂P, h₂N, _, _⟩ := posSide_negSide_eq_frame (hZ_geod _ hL2.1) hL2.2.2 hL2.2.1
    have hpres : (h₂⁻¹ * (u⁻¹ * h₁)).1 '' L0 = L0 := by
      rw [psl_image_mul, psl_image_mul, h₁L, hEq_L, ← h₂L, psl_inv_image_image]
    have hmap : ∀ X, (u⁻¹ * h₁).1 '' X = h₂.1 '' ((h₂⁻¹ * (u⁻¹ * h₁)).1 '' X) := by
      intro X; rw [← psl_image_mul, mul_inv_cancel_left]
    rw [h₁P, h₂N, ← psl_image_mul]
    rcases psl_preserves_L0_halfplanes (h₂⁻¹ * (u⁻¹ * h₁)) hpres with ⟨_, hN⟩ | ⟨hP, _⟩
    · exfalso
      have hwu_N : w_u ∈ NegSide (L_idx (j0 + (r : ℤ))) := (hj0_neg _).mpr (by omega)
      have hw_in_N2 : w ∈ h₂.1 '' H0Neg := by
        rw [h₁N] at hwu_N
        have h1 : u⁻¹.1 w_u ∈ (u⁻¹ * h₁).1 '' H0Neg := by
          rw [psl_image_mul]; exact ⟨w_u, hwu_N, rfl⟩
        rw [psl_inv_mul_apply, hmap H0Neg, hN] at h1
        exact h1
      have hw_in_P2 : w ∈ h₂.1 '' H0Pos := h₂P ▸ (hI0_pos _).mpr (by omega)
      exact not_mem_pos_and_neg h₂ hw_in_P2 hw_in_N2
    · rw [hmap H0Pos, hP]
  -- Step 5: Shift by q_shift so C' ∈ [0, k) and derive the Parity Contradiction!
  set I1 : ℤ := I0 - 1 - (d : ℤ)
  set q_shift : ℤ := -((I1 - j0) / (k : ℤ))
  set C' : ℤ := (I1 - j0) % (k : ℤ)
  have hC'_nn : 0 ≤ C' := Int.emod_nonneg (I1 - j0) (ne_of_gt hk_int_pos)
  have hC'_lt : C' < (k : ℤ) := Int.emod_lt_of_pos (I1 - j0) hk_int_pos
  have hC'_eq : I1 + q_shift * (k : ℤ) = j0 + C' := by
    have hdiv := Int.mul_ediv_add_emod (I1 - j0) (k : ℤ)
    dsimp only [q_shift, C']; linarith
  let τ : PSL2R := g ^ q_shift * u⁻¹
  have hτ_mem : τ ∈ Γ := Γ.mul_mem (hgpow_mem q_shift) (Γ.inv_mem hu_mem)
  have hτ_L : ∀ r : ℕ, r < k →
      τ.1 '' L_idx (j0 + (r : ℤ)) = L_idx (j0 + C' - (r : ℤ)) ∧
      τ.1 '' PosSide (L_idx (j0 + (r : ℤ))) = NegSide (L_idx (j0 + C' - (r : ℤ))) := by
    intro r hr
    obtain ⟨h1, h2⟩ := hident r hr
    constructor
    · dsimp only [τ]; rw [psl_image_mul, h1, hL_idx_shift]; congr 1; linarith
    · dsimp only [τ]; rw [psl_image_mul, h2, hL_idx_neg_shift]; congr 2; linarith
  by_cases heven : C' % 2 = 0
  · -- Even case: C' = 2 * j, τ preserves L_idx (j0 + j) and swaps its half-planes!
    let j : ℕ := (C' / 2).toNat
    have hj_lt : j < k := by omega
    have hj_eq : j0 + C' - (j : ℤ) = j0 + (j : ℤ) := by omega
    obtain ⟨hτL, hτP⟩ := hτ_L j hj_lt
    rw [hj_eq] at hτL hτP
    have hLj := hL_idx_Zg (j0 + (j : ℤ))
    obtain ⟨hj_h, hj_L, hj_P, hj_N, _, _⟩ :=
      posSide_negSide_eq_frame (hZ_geod _ hLj.1) hLj.2.2 hLj.2.1
    have hconj_L0 : (hj_h⁻¹ * τ * hj_h).1 '' L0 = L0 := by
      rw [psl_image_mul, psl_image_mul, hj_L, hτL, ← hj_L, psl_inv_image_image]
    have hconj_swap : (hj_h⁻¹ * τ * hj_h).1 '' H0Pos = H0Neg := by
      rw [psl_image_mul, psl_image_mul, ← hj_P, hτP, hj_N, psl_inv_image_image]
    obtain ⟨z, hz⟩ := hswap_fixed (hj_h⁻¹ * τ * hj_h) hconj_L0 hconj_swap
    have hτ_ne1 : τ ≠ 1 := by
      intro h1; rw [h1, psl_image_one] at hτP
      have hpt : iPt (heightL (L_idx (j0 + (j : ℤ))) + 1)
          (by linarith [(heightL_pos_and_mem (hZ_geod _ hLj.1) hLj.2.2 hLj.2.1).1]) ∈
          PosSide (L_idx (j0 + (j : ℤ))) :=
        (posSide_negSide_eq_frame (hZ_geod _ hLj.1) hLj.2.2 hLj.2.1).choose_spec.2.2.2.1 _
          (by linarith [(heightL_pos_and_mem (hZ_geod _ hLj.1) hLj.2.2 hLj.2.1).1]) (by linarith)
      exact Set.disjoint_left.mp (disjoint_posSide_negSide (hZ_geod _ hLj.1) hLj.2.2 hLj.2.1)
        hpt (hτP ▸ hpt)
    have hfix : τ.1 (hj_h.1 z) = hj_h.1 z := by
      have h1 := congrArg hj_h.1 hz
      rw [psl_mul_apply, psl_mul_apply, psl_mul_inv_apply] at h1
      exact h1
    exact hΓ_free τ hτ_mem hτ_ne1 (hj_h.1 z) hfix
  · -- Odd case: C' = 2 * j + 1, τ swaps L_idx (j0 + j) and L_idx (j0 + j + 1)!
    let j : ℕ := (C' / 2).toNat
    have hj_lt : j < k := by omega
    have hj1_lt : j + 1 < k := by omega
    have h1_eq : j0 + C' - (j : ℤ) = j0 + ((j + 1 : ℕ) : ℤ) := by omega
    have h2_eq : j0 + C' - ((j + 1 : ℕ) : ℤ) = j0 + (j : ℤ) := by omega
    have hτ1 := (hτ_L j hj_lt).1; rw [h1_eq] at hτ1
    have hτ2 := (hτ_L (j + 1) hj1_lt).1; rw [h2_eq] at hτ2
    have hLj := hL_idx_Zg (j0 + (j : ℤ))
    obtain ⟨hj_h, hj_L⟩ := hZ_geod _ hLj.1
    have hconj_sq : ((hj_h⁻¹ * τ * hj_h) * (hj_h⁻¹ * τ * hj_h)).1 '' L0 = L0 := by
      have heq : (hj_h⁻¹ * τ * hj_h) * (hj_h⁻¹ * τ * hj_h) = hj_h⁻¹ * (τ * τ) * hj_h := by group
      rw [heq, psl_image_mul, psl_image_mul, hj_L, psl_image_mul, hτ1, hτ2, ← hj_L,
        psl_inv_image_image]
    have hconj_ne : (hj_h⁻¹ * τ * hj_h).1 '' L0 ≠ L0 := by
      intro hpres
      have h1 : τ.1 '' L_idx (j0 + (j : ℤ)) = L_idx (j0 + (j : ℤ)) := by
        have h2 := congrArg (fun X => hj_h.1 '' X) hpres
        change hj_h.1 '' ((hj_h⁻¹ * τ * hj_h).1 '' L0) = hj_h.1 '' L0 at h2
        rw [← psl_image_mul, show hj_h * (hj_h⁻¹ * τ * hj_h) = τ * hj_h by group,
          psl_image_mul, hj_L] at h2
        exact h2
      rw [hτ1] at h1
      have := hL_idx_inj h1
      omega
    have hτ_ne1 : τ ≠ 1 := by
      intro h1; apply hconj_ne; rw [h1]; simp
    rcases hsq_pres (hj_h⁻¹ * τ * hj_h) hconj_sq hconj_ne with ⟨z, hz⟩ | ⟨hsq_ne, z, hz⟩
    · have hfix : τ.1 (hj_h.1 z) = hj_h.1 z := by
        have h1 := congrArg hj_h.1 hz
        rw [psl_mul_apply, psl_mul_apply, psl_mul_inv_apply] at h1
        exact h1
      exact hΓ_free τ hτ_mem hτ_ne1 (hj_h.1 z) hfix
    · have hτ2_ne1 : τ * τ ≠ 1 := by
        intro h1; apply hsq_ne
        have heq : (hj_h⁻¹ * τ * hj_h) * (hj_h⁻¹ * τ * hj_h) = hj_h⁻¹ * (τ * τ) * hj_h := by group
        rw [heq, h1]; group
      have hfix : (τ * τ).1 (hj_h.1 z) = hj_h.1 z := by
        have heq : (hj_h⁻¹ * τ * hj_h) * (hj_h⁻¹ * τ * hj_h) = hj_h⁻¹ * (τ * τ) * hj_h := by group
        rw [heq] at hz
        have h1 := congrArg hj_h.1 hz
        rw [psl_mul_apply, psl_mul_apply, psl_mul_inv_apply] at h1
        exact h1
      exact hΓ_free (τ * τ) (Γ.mul_mem hτ_mem hτ_mem) hτ2_ne1 (hj_h.1 z) hfix

-- Conjugated wrapper for arbitrary hyperbolic g = h_g * dilPSL lam * h_g⁻¹
theorem combinatorial_contradiction
    (hswap_fixed : ∀ g : PSL2R, g.1 '' L0 = L0 → g.1 '' H0Pos = H0Neg →
      ∃ z : UpperHalfPlane, g.1 z = z)
    (hsq_pres : ∀ g : PSL2R, (g * g).1 '' L0 = L0 → g.1 '' L0 ≠ L0 →
      (∃ z : UpperHalfPlane, g.1 z = z) ∨ (g * g ≠ 1 ∧ ∃ z : UpperHalfPlane, (g * g).1 z = z))
    {Γ : Subgroup PSL2R}
    (hΓ_free : ∀ g ∈ Γ, g ≠ 1 → ∀ z : UpperHalfPlane, g.1 z ≠ z)
    {Z : Set (Set UpperHalfPlane)}
    (hZ_geod : ∀ L ∈ Z, ∃ h : PSL2R, h.1 '' L0 = L)
    (hZ_disj : ∀ L₁ ∈ Z, ∀ L₂ ∈ Z, L₁ ≠ L₂ → Disjoint L₁ L₂)
    (hZ_locfin : ∀ K : Set UpperHalfPlane, IsCompact K → {L ∈ Z | (L ∩ K).Nonempty}.Finite)
    (hZ_inv : ∀ g ∈ Γ, ∀ L ∈ Z, g.1 '' L ∈ Z)
    {h_g : PSL2R} {lam : ℝ} (hlam : 1 < lam) (hlam0 : lam ≠ 0)
    (hg_mem : h_g * dilPSL lam hlam0 * h_g⁻¹ ∈ Γ)
    (hZg_ne : {L ∈ Z | (L ∩ h_g.1 '' L0).Nonempty ∧ L ≠ h_g.1 '' L0}.Nonempty)
    {u : PSL2R} (hu_mem : u ∈ Γ)
    {n : ℕ} (hn : 1 ≤ n)
    {w : UpperHalfPlane} (hw_not : ∀ L ∈ Z, w ∉ L)
    (hno_sep : ∀ L ∈ Z,
      ¬ Separates L w (((h_g * dilPSL lam hlam0 * h_g⁻¹) ^ n *
        (u⁻¹ * (h_g * dilPSL lam hlam0 * h_g⁻¹) * u)).1 w)) :
    False := by
  let Γ' : Subgroup PSL2R := Γ.map (MulAut.conj h_g⁻¹).toMonoidHom
  let Z' : Set (Set UpperHalfPlane) := (fun L => h_g⁻¹.1 '' L) '' Z
  refine combinatorial_contradiction_L0 hswap_fixed hsq_pres (Γ := Γ') ?_ (Z := Z') ?_ ?_ ?_ ?_
    hlam hlam0 ?_ ?_ (u := h_g⁻¹ * u * h_g) ?_ hn (w := h_g⁻¹.1 w) ?_ ?_
  · rintro _ ⟨g, hg, rfl⟩ hne z hz
    have hg1 : g ≠ 1 := by intro rfl; apply hne; simp
    have hfix : g.1 (h_g.1 z) = h_g.1 z := by
      have h1 := congrArg h_g.1 hz
      change h_g.1 ((h_g⁻¹ * g * h_g).1 z) = h_g.1 z at h1
      rw [psl_mul_apply, psl_mul_apply, psl_mul_inv_apply] at h1
      exact h1
    exact hΓ_free g hg hg1 (h_g.1 z) hfix
  · rintro _ ⟨L, hL, rfl⟩
    obtain ⟨h, rfl⟩ := hZ_geod L hL
    exact ⟨h_g⁻¹ * h, psl_image_mul _ _ _⟩
  · rintro _ ⟨L₁, hL₁, rfl⟩ _ ⟨L₂, hL₂, rfl⟩ hne
    have hne' : L₁ ≠ L₂ := fun h => hne (h ▸ rfl)
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have hba : b = a := h_g⁻¹.1.injective hab
    exact Set.disjoint_left.mp (hZ_disj L₁ hL₁ L₂ hL₂ hne') ha (hba ▸ hb)
  · intro K hK
    have hK' : IsCompact (h_g.1 '' K) := hK.image (continuous_psl h_g)
    refine ((hZ_locfin (h_g.1 '' K) hK').image (fun L => h_g⁻¹.1 '' L)).subset ?_
    rintro _ ⟨⟨L, hL, rfl⟩, ⟨z, ⟨a, ha, rfl⟩, hzK⟩⟩
    refine ⟨L, ⟨hL, ⟨a, ha, ?_⟩⟩, rfl⟩
    exact ⟨h_g⁻¹.1 a, hzK, psl_mul_inv_apply h_g a⟩
  · rintro _ ⟨g, hg, rfl⟩ _ ⟨L, hL, rfl⟩
    refine ⟨g.1 '' L, hZ_inv g hg L hL, ?_⟩
    change h_g⁻¹.1 '' (g.1 '' L) = (h_g⁻¹ * g * h_g).1 '' (h_g⁻¹.1 '' L)
    rw [psl_image_mul, psl_image_mul, psl_image_inv_image]
  · refine ⟨h_g * dilPSL lam hlam0 * h_g⁻¹, hg_mem, ?_⟩
    change h_g⁻¹ * (h_g * dilPSL lam hlam0 * h_g⁻¹) * h_g = dilPSL lam hlam0; group
  · obtain ⟨L, hL, ⟨z, hzL, hzax⟩, hne⟩ := hZg_ne
    refine ⟨h_g⁻¹.1 '' L, ⟨L, hL, rfl⟩, ?_, ?_⟩
    · obtain ⟨w0, hw0, rfl⟩ := hzax
      exact ⟨w0, ⟨h_g.1 w0, hzL, psl_inv_mul_apply h_g w0⟩, hw0⟩
    · intro heq; apply hne
      have h1 := congrArg (fun X => h_g.1 '' X) heq
      change h_g.1 '' (h_g⁻¹.1 '' L) = h_g.1 '' L0 at h1
      rwa [psl_image_inv_image] at h1
  · exact ⟨u, hu_mem, by change h_g⁻¹ * u * h_g = h_g⁻¹ * u * h_g; rfl⟩
  · rintro _ ⟨L, hL, rfl⟩ ⟨a, ha, heq⟩
    have h1 : a = w := h_g⁻¹.1.injective heq
    exact hw_not L hL (h1 ▸ ha)
  · rintro _ ⟨L, hL, rfl⟩ hsep
    apply hno_sep L hL
    have h1 := (separates_smul h_g).mpr hsep
    rw [psl_image_inv_image, psl_mul_inv_apply] at h1
    have hconj : h_g * (dilPSL lam hlam0 ^ n *
        ((h_g⁻¹ * u * h_g)⁻¹ * dilPSL lam hlam0 * (h_g⁻¹ * u * h_g))) * h_g⁻¹ =
        (h_g * dilPSL lam hlam0 * h_g⁻¹) ^ n *
          (u⁻¹ * (h_g * dilPSL lam hlam0 * h_g⁻¹) * u) := by
      have hpow : ∀ m : ℕ, (h_g * dilPSL lam hlam0 * h_g⁻¹) ^ m =
          h_g * dilPSL lam hlam0 ^ m * h_g⁻¹ := by
        intro m; induction m with
        | zero => simp
        | succ k ih => rw [pow_succ, pow_succ, ih]; group
      rw [hpow n]; group
    have hpt : h_g.1 ((dilPSL lam hlam0 ^ n *
        ((h_g⁻¹ * u * h_g)⁻¹ * dilPSL lam hlam0 * (h_g⁻¹ * u * h_g))).1 (h_g⁻¹.1 w)) =
        ((h_g * dilPSL lam hlam0 * h_g⁻¹) ^ n *
          (u⁻¹ * (h_g * dilPSL lam hlam0 * h_g⁻¹) * u)).1 w := by
      rw [← psl_mul_apply, ← psl_mul_apply, hconj]
    rwa [hpt] at h1

end SepMod

-- =========================================================================
-- Module 6: Final Glue (Equivariant Loops, Classification, Case Split & QED)
-- =========================================================================
namespace Mo258189

open OMA.S_mo_258189 UpperHalfPlane PSL2RGeom DiskCrossing CoverLift CrossingMod SepMod

lemma geomIntersection_eq_zero_iff {X : Type*} [TopologicalSpace X] {p : X}
    (z : C(S1, X)) (α : FundamentalGroup X p) :
    geomIntersection z α = 0 ↔
      ∃ (ζ : C(S1, X)), FreelyHomotopic z ζ ∧
      ∃ (γ : C(S1, X)), RepresentsLoop α γ ∧
      ∀ s t : S1, ζ s ≠ γ t := by
  constructor
  · intro h0
    by_contra h
    push Not at h
    have h1 : (1 : ℕ∞) ≤ geomIntersection z α := by
      unfold geomIntersection
      refine le_iInf fun ζ => le_iInf fun hζ => le_iInf fun γ => le_iInf fun hγ => ?_
      obtain ⟨s, t, hst⟩ := h ζ hζ γ hγ
      have : Nonempty {q : S1 × S1 // ζ q.1 = γ q.2} := ⟨⟨(s, t), hst⟩⟩
      exact Order.one_le_iff_pos.mpr ENat.card_pos
    rw [h0] at h1
    exact absurd h1 (by decide)
  · rintro ⟨ζ, hζ, γ, hγ, hdisj⟩
    apply le_antisymm _ zero_le
    unfold geomIntersection
    refine iInf_le_of_le ζ (iInf_le_of_le hζ (iInf_le_of_le γ (iInf_le_of_le hγ ?_)))
    have : IsEmpty {q : S1 × S1 // ζ q.1 = γ q.2} := ⟨fun ⟨⟨s, t⟩, hst⟩ => hdisj s t hst⟩
    unfold ENat.card; rw [Cardinal.mk_eq_zero]; simp

lemma isOpenMap_mk_S1 : IsOpenMap (QuotientAddGroup.mk : ℝ → S1) := by
  intro U hU
  rw [isOpen_coinduced]
  have hpre : (QuotientAddGroup.mk : ℝ → S1) ⁻¹' (QuotientAddGroup.mk '' U) =
      ⋃ n : ℤ, (fun t : ℝ => t - (n : ℝ)) ⁻¹' U := by
    ext t; simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨u, hu, heq⟩
      have hsub := QuotientAddGroup.eq.mp heq
      rw [AddSubgroup.mem_zmultiples_iff] at hsub
      obtain ⟨n, hn⟩ := hsub
      refine ⟨n, ?_⟩
      have htu : t - (n : ℝ) = u := by
        simp only [zsmul_eq_mul, mul_one] at hn; linarith
      rwa [htu]
    · rintro ⟨n, hn⟩
      refine ⟨t - (n : ℝ), hn, ?_⟩
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
      refine ⟨n, ?_⟩
      simp only [zsmul_eq_mul, mul_one]; ring
  change IsOpen ((QuotientAddGroup.mk : ℝ → S1) ⁻¹' (QuotientAddGroup.mk '' U))
  rw [hpre]
  exact isOpen_iUnion fun n => hU.preimage (continuous_id.sub continuous_const)

lemma isQuotientMap_prod_S1 :
    Topology.IsQuotientMap (fun p : unitInterval × ℝ => (p.1, (p.2 : S1))) :=
  (IsOpenMap.id.prodMap isOpenMap_mk_S1).isQuotientMap
    (continuous_fst.prodMk (QuotientAddGroup.continuous_mk.comp continuous_snd))
    (Function.surjective_id.prodMap QuotientAddGroup.mk_surjective)

lemma transPSL_inv_apply (z : UpperHalfPlane) :
    ((transPSL⁻¹).1 z : ℂ) = (z : ℂ) - 1 := by
  have h1 : (transPSL * toPSL (sl2_mk 1 (-1) 0 1 (by norm_num))) = 1 := by
    apply Subtype.ext; ext w
    rw [psl_mul_apply, psl_one_apply, transPSL_apply]
    change ((sl2_mk 1 (-1) 0 1 (by norm_num) • w : UpperHalfPlane) : ℂ) + 1 = (w : ℂ)
    rw [sl2_smul_coe]; simp [sl2_mk]
  have hinv : transPSL⁻¹ = toPSL (sl2_mk 1 (-1) 0 1 (by norm_num)) :=
    inv_eq_of_mul_eq_one_right h1
  rw [hinv]
  change ((sl2_mk 1 (-1) 0 1 (by norm_num) • z : UpperHalfPlane) : ℂ) = (z : ℂ) - 1
  rw [sl2_smul_coe]; simp [sl2_mk]; ring

lemma transPSL_zpow_apply (m : ℤ) (z : UpperHalfPlane) :
    ((transPSL ^ m).1 z : ℂ) = (z : ℂ) + (m : ℂ) := by
  induction m using Int.induction_on generalizing z with
  | zero => simp
  | succ k ih =>
    rw [_root_.zpow_add_one, psl_mul_apply, ih (transPSL.1 z), transPSL_apply]
    push_cast; ring
  | pred k ih =>
    rw [_root_.zpow_sub_one, psl_mul_apply, ih (transPSL⁻¹.1 z), transPSL_inv_apply]
    push_cast; ring

lemma psl_classify {Γ : Subgroup PSL2R} (hΓ : IsFuchsianFree Γ) (a : Γ) :
    a = 1 ∨
    (∃ (h : PSL2R) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧ a.1 = h * transPSL ^ ε * h⁻¹) ∨
    (∃ (h : PSL2R) (lam : ℝ) (hlam : 1 < lam), a.1 = h * dilPSL lam (by linarith) * h⁻¹) := by
  by_cases ha1 : a = 1
  · exact Or.inl ha1
  · have ha1' : a.1 ≠ 1 := fun h => ha1 (Subtype.ext h)
    obtain ⟨A, hA⟩ := toPSL_surjective a.1
    rcases lt_trichotomy |A.1 0 0 + A.1 1 1| 2 with hlt | heq | hgt
    · exfalso
      obtain ⟨z, hz⟩ := elliptic_has_fixed_point A hlt
      exact no_fixed_point_of_fuchsian hΓ ha1 z (by rw [← hA]; exact hz)
    · right; left
      obtain ⟨h, hpos | hneg⟩ := parabolic_conj_trans heq (hA.symm ▸ ha1')
      · refine ⟨h, 1, Or.inl rfl, ?_⟩
        rw [zpow_one, ← hpos, hA]; group
      · refine ⟨h, -1, Or.inr rfl, ?_⟩
        rw [zpow_neg_one, ← hneg, hA]; group
    · right; right
      obtain ⟨h, lam, hlam, hdil⟩ := hyperbolic_conj_dil hgt
      refine ⟨h, lam, hlam, ?_⟩
      rw [← hdil, hA]; group

lemma psl_affine_conj {Γ : Subgroup PSL2R} (hΓ : IsFuchsianFree Γ) (a : Γ) :
    ∃ (h : PSL2R) (α β : ℝ), 0 < α ∧
      ∀ w : UpperHalfPlane,
        ((h⁻¹ * a.1 * h).1 w : ℂ) = ((α : ℝ) : ℂ) * (w : ℂ) + ((β : ℝ) : ℂ) := by
  rcases psl_classify hΓ a with rfl | ⟨h, ε, _, hpar⟩ | ⟨h, lam, hlam, hhyp⟩
  · refine ⟨1, 1, 0, one_pos, fun w => ?_⟩
    simp
  · refine ⟨h, 1, (ε : ℝ), one_pos, fun w => ?_⟩
    have hconj : h⁻¹ * a.1 * h = transPSL ^ ε := by rw [hpar]; group
    rw [hconj, transPSL_zpow_apply]; simp
  · refine ⟨h, lam ^ 2, 0, by positivity, fun w => ?_⟩
    have hconj : h⁻¹ * a.1 * h = dilPSL lam (by linarith) := by rw [hhyp]; group
    rw [hconj, dilPSL_smul_coe]; simp

lemma equivariant_zpow {Γ : Subgroup PSL2R} (f : C(ℝ, UpperHalfPlane)) (a : Γ)
    (hf : ∀ t : ℝ, f (t + 1) = a.1.1 (f t)) (m : ℤ) (t : ℝ) :
    f (t + (m : ℝ)) = (a ^ m).1.1 (f t) := by
  induction m using Int.induction_on generalizing t with
  | zero => simp
  | succ k ih =>
    have h1 : t + (((k : ℤ) + 1 : ℤ) : ℝ) = (t + ((k : ℤ) : ℝ)) + 1 := by push_cast; ring
    rw [h1, hf, ih t]
    change a.1.1 ((a ^ (k : ℤ)).1.1 (f t)) = (a ^ ((k : ℤ) + 1)).1.1 (f t)
    rw [show a ^ ((k : ℤ) + 1) = a * a ^ (k : ℤ) from by
      rw [show (k : ℤ) + 1 = 1 + (k : ℤ) by ring, zpow_add, zpow_one]]
    rfl
  | pred k ih =>
    have h1 : (t + ((-(k : ℤ) - 1 : ℤ) : ℝ)) + 1 = t + ((-(k : ℤ) : ℤ) : ℝ) := by push_cast; ring
    have h2 : a.1.1 (f (t + ((-(k : ℤ) - 1 : ℤ) : ℝ))) = (a ^ (-(k : ℤ))).1.1 (f t) := by
      rw [← hf, h1, ih t]
    have h3 := congrArg (a⁻¹).1.1 h2
    change (a⁻¹ * a).1.1 (f (t + ((-(k : ℤ) - 1 : ℤ) : ℝ))) = (a⁻¹ * a ^ (-(k : ℤ))).1.1 (f t) at h3
    rw [inv_mul_cancel] at h3
    have h4 : a⁻¹ * a ^ (-(k : ℤ)) = a ^ (-(k : ℤ) - 1) := by
      rw [show -(k : ℤ) - 1 = -1 + -(k : ℤ) by ring, zpow_add, zpow_neg_one]
    rw [h4] at h3
    exact h3

noncomputable def descendLoop (Γ : Subgroup PSL2R) (f : C(ℝ, UpperHalfPlane)) (a : Γ)
    (hf : ∀ t : ℝ, f (t + 1) = a.1.1 (f t)) : C(S1, HyperbolicSurface Γ) :=
  ⟨Quotient.lift (fun t : ℝ => proj Γ (f t)) (by
      intro t₁ t₂ hrel
      have hsub := QuotientAddGroup.eq.mp (Quotient.sound hrel)
      rw [AddSubgroup.mem_zmultiples_iff] at hsub
      obtain ⟨n, hn⟩ := hsub
      simp only [zsmul_eq_mul, mul_one] at hn
      have ht2 : t₂ = t₁ + (n : ℝ) := by linarith
      rw [ht2, equivariant_zpow f a hf n t₁, proj_smul]),
    Continuous.quotient_lift ((continuous_proj Γ).comp f.continuous) _⟩

lemma descendLoop_apply (Γ : Subgroup PSL2R) (f : C(ℝ, UpperHalfPlane)) (a : Γ)
    (hf : ∀ t : ℝ, f (t + 1) = a.1.1 (f t)) (t : ℝ) :
    descendLoop Γ f a hf (t : S1) = proj Γ (f t) := rfl

lemma freelyHomotopic_of_equivariant {Γ : Subgroup PSL2R} (hΓ : IsFuchsianFree Γ)
    (f₁ f₂ : C(ℝ, UpperHalfPlane)) (a : Γ)
    (hf₁ : ∀ t : ℝ, f₁ (t + 1) = a.1.1 (f₁ t))
    (hf₂ : ∀ t : ℝ, f₂ (t + 1) = a.1.1 (f₂ t)) :
    FreelyHomotopic (descendLoop Γ f₁ a hf₁) (descendLoop Γ f₂ a hf₂) := by
  obtain ⟨h, α, β, hα, haff⟩ := psl_affine_conj hΓ a
  have hpos_up : ∀ (u : unitInterval) (t : ℝ),
      0 < (((1 - (u : ℝ) : ℝ) : ℂ) * (h⁻¹.1 (f₁ t) : ℂ) +
        ((u : ℝ) : ℂ) * (h⁻¹.1 (f₂ t) : ℂ)).im := by
    intro u t
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    have hi1 : 0 < (h⁻¹.1 (f₁ t) : ℂ).im := (h⁻¹.1 (f₁ t)).im_pos
    have hi2 : 0 < (h⁻¹.1 (f₂ t) : ℂ).im := (h⁻¹.1 (f₂ t)).im_pos
    rcases eq_or_lt_of_le u.2.1 with h0 | hpos
    · rw [← h0]; linarith
    · nlinarith [u.2.2]
  let H_up : C(unitInterval × ℝ, UpperHalfPlane) :=
    ⟨fun p => h.1 ⟨((1 - (p.1 : ℝ) : ℝ) : ℂ) * (h⁻¹.1 (f₁ p.2) : ℂ) +
        ((p.1 : ℝ) : ℂ) * (h⁻¹.1 (f₂ p.2) : ℂ), hpos_up p.1 p.2⟩,
      (continuous_psl h).comp (by
        rw [continuous_induced_rng]
        have hc1 : Continuous (fun p : unitInterval × ℝ => (h⁻¹.1 (f₁ p.2) : ℂ)) :=
          continuous_induced_dom.comp
            ((continuous_psl h⁻¹).comp (f₁.continuous.comp continuous_snd))
        have hc2 : Continuous (fun p : unitInterval × ℝ => (h⁻¹.1 (f₂ p.2) : ℂ)) :=
          continuous_induced_dom.comp
            ((continuous_psl h⁻¹).comp (f₂.continuous.comp continuous_snd))
        have hcu : Continuous (fun p : unitInterval × ℝ => ((p.1 : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
        exact ((Complex.continuous_ofReal.comp
          (continuous_const.sub (continuous_subtype_val.comp continuous_fst))).mul hc1).add
          (hcu.mul hc2))⟩
  have hH_eq : ∀ (u : unitInterval) (t : ℝ), H_up (u, t + 1) = a.1.1 (H_up (u, t)) := by
    intro u t
    have hconj : h⁻¹.1 (a.1.1 (H_up (u, t))) = h⁻¹.1 (H_up (u, t + 1)) := by
      apply UpperHalfPlane.ext
      have hL : h⁻¹.1 (a.1.1 (H_up (u, t))) = (h⁻¹ * a.1 * h).1
          ⟨((1 - (u : ℝ) : ℝ) : ℂ) * (h⁻¹.1 (f₁ t) : ℂ) +
            ((u : ℝ) : ℂ) * (h⁻¹.1 (f₂ t) : ℂ), hpos_up u t⟩ := by
        dsimp only [H_up, ContinuousMap.coe_mk]
        rw [psl_mul_apply, psl_mul_apply]
      rw [hL, haff]
      have hR : h⁻¹.1 (H_up (u, t + 1)) =
          ⟨((1 - (u : ℝ) : ℝ) : ℂ) * (h⁻¹.1 (f₁ (t + 1)) : ℂ) +
            ((u : ℝ) : ℂ) * (h⁻¹.1 (f₂ (t + 1)) : ℂ), hpos_up u (t + 1)⟩ := by
        dsimp only [H_up, ContinuousMap.coe_mk]; rw [psl_inv_mul_apply]
      rw [hR]
      have h1 : (h⁻¹.1 (f₁ (t + 1)) : ℂ) = ((α : ℝ) : ℂ) * (h⁻¹.1 (f₁ t) : ℂ) + ((β : ℝ) : ℂ) := by
        rw [hf₁ t]
        have : h⁻¹.1 (a.1.1 (f₁ t)) = (h⁻¹ * a.1 * h).1 (h⁻¹.1 (f₁ t)) := by
          rw [psl_mul_apply, psl_mul_apply, psl_mul_inv_apply]
        rw [this, haff]
      have h2 : (h⁻¹.1 (f₂ (t + 1)) : ℂ) = ((α : ℝ) : ℂ) * (h⁻¹.1 (f₂ t) : ℂ) + ((β : ℝ) : ℂ) := by
        rw [hf₂ t]
        have : h⁻¹.1 (a.1.1 (f₂ t)) = (h⁻¹ * a.1 * h).1 (h⁻¹.1 (f₂ t)) := by
          rw [psl_mul_apply, psl_mul_apply, psl_mul_inv_apply]
        rw [this, haff]
      change ((α : ℝ) : ℂ) * (((1 - (u : ℝ) : ℝ) : ℂ) * (h⁻¹.1 (f₁ t) : ℂ) +
          ((u : ℝ) : ℂ) * (h⁻¹.1 (f₂ t) : ℂ)) + ((β : ℝ) : ℂ) =
        ((1 - (u : ℝ) : ℝ) : ℂ) * (h⁻¹.1 (f₁ (t + 1)) : ℂ) +
          ((u : ℝ) : ℂ) * (h⁻¹.1 (f₂ (t + 1)) : ℂ)
      rw [h1, h2]; push_cast; ring
    have := congrArg h.1 hconj
    rw [psl_mul_inv_apply, psl_mul_inv_apply] at this
    exact this.symm
  have hH_zpow : ∀ (u : unitInterval) (m : ℤ) (t : ℝ),
      H_up (u, t + (m : ℝ)) = (a ^ m).1.1 (H_up (u, t)) := by
    intro u m t
    exact equivariant_zpow
      ⟨fun r => H_up (u, r), H_up.continuous.comp (continuous_const.prodMk continuous_id)⟩
      a (hH_eq u) m t
  let Hfun : unitInterval × S1 → HyperbolicSurface Γ := fun p =>
    Quotient.liftOn p.2 (fun t : ℝ => proj Γ (H_up (p.1, t))) (by
      intro t₁ t₂ hrel
      have hsub := QuotientAddGroup.eq.mp (Quotient.sound hrel)
      rw [AddSubgroup.mem_zmultiples_iff] at hsub
      obtain ⟨m, hm⟩ := hsub
      simp only [zsmul_eq_mul, mul_one] at hm
      have ht2 : t₂ = t₁ + (m : ℝ) := by linarith
      rw [ht2, hH_zpow p.1 m t₁, proj_smul])
  have hH_cont : Continuous Hfun := by
    rw [isQuotientMap_prod_S1.continuous_iff]
    exact (continuous_proj Γ).comp H_up.continuous
  refine ⟨⟨Hfun, hH_cont⟩, ?_, ?_⟩
  · intro s
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective s
    change proj Γ (H_up (0, t)) = proj Γ (f₁ t)
    congr 1
    dsimp only [H_up, ContinuousMap.coe_mk]
    have : (⟨((1 - ((0 : unitInterval) : ℝ) : ℝ) : ℂ) * (h⁻¹.1 (f₁ t) : ℂ) +
        (((0 : unitInterval) : ℝ) : ℂ) * (h⁻¹.1 (f₂ t) : ℂ), hpos_up 0 t⟩ :
        UpperHalfPlane) = h⁻¹.1 (f₁ t) := by
      apply UpperHalfPlane.ext; simp
    rw [this, psl_mul_inv_apply]
  · intro s
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective s
    change proj Γ (H_up (1, t)) = proj Γ (f₂ t)
    congr 1
    dsimp only [H_up, ContinuousMap.coe_mk]
    have : (⟨((1 - ((1 : unitInterval) : ℝ) : ℝ) : ℂ) * (h⁻¹.1 (f₁ t) : ℂ) +
        (((1 : unitInterval) : ℝ) : ℂ) * (h⁻¹.1 (f₂ t) : ℂ), hpos_up 1 t⟩ :
        UpperHalfPlane) = h⁻¹.1 (f₂ t) := by
      apply UpperHalfPlane.ext; simp
    rw [this, psl_mul_inv_apply]

lemma path_to_S1_loop {X : Type*} [TopologicalSpace X] {p : X} (l : Path p p) :
    ∃ γ₀ : C(S1, X), ∀ t : unitInterval, γ₀ ((t : ℝ) : S1) = l t := by
  let g_per : ℝ → X := fun t => l ⟨Int.fract t, Int.fract_nonneg t, le_of_lt (Int.fract_lt_one t)⟩
  have hg_cont : Continuous g_per := by
    rw [continuous_iff_continuousAt]
    intro t₀
    let m : ℤ := ⌊t₀⌋
    have hm_le : (m : ℝ) ≤ t₀ := Int.floor_le t₀
    have hm_lt : t₀ < (m : ℝ) + 1 := Int.lt_floor_add_one t₀
    rcases eq_or_lt_of_le hm_le with hm_eq | hm_gt
    · -- t₀ = m is an integer: glue [m-1, m] and [m, m+1]
      let S1_set : Set ℝ := Set.Icc ((m : ℝ) - 1) (m : ℝ)
      let S2_set : Set ℝ := Set.Icc (m : ℝ) ((m : ℝ) + 1)
      have h1 : ContinuousOn g_per S1_set := by
        let φ₁ : ℝ → unitInterval := fun t =>
          ⟨min 1 (max 0 (t - ((m : ℝ) - 1))),
            ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩
        have hφ₁ : Continuous (fun t => l (φ₁ t)) :=
          l.continuous.comp (Continuous.subtype_mk
            (continuous_const.min (continuous_const.max (continuous_id.sub continuous_const))) _)
        refine hφ₁.continuousOn.congr fun t ht => ?_
        rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
        · have hfr : Int.fract (m : ℝ) = 0 := Int.fract_intCast m
          have h0 : (⟨Int.fract (m : ℝ), Int.fract_nonneg _, le_of_lt (Int.fract_lt_one _)⟩ :
              unitInterval) = 0 := Subtype.ext hfr
          have h1' : φ₁ (m : ℝ) = 1 := Subtype.ext (by
            show min 1 (max 0 ((m : ℝ) - ((m : ℝ) - 1))) = 1; norm_num)
          dsimp only [g_per]; rw [h0, h1', l.source, l.target]
        · have hfl : ⌊t⌋ = m - 1 :=
            Int.floor_eq_iff.mpr ⟨by push_cast; linarith [ht.1], by push_cast; linarith⟩
          have hfr : Int.fract t = t - ((m : ℝ) - 1) := by
            rw [Int.fract, hfl]; push_cast; ring
          have hφeq : φ₁ t = ⟨Int.fract t, Int.fract_nonneg t, le_of_lt (Int.fract_lt_one t)⟩ := by
            apply Subtype.ext; show min 1 (max 0 (t - ((m : ℝ) - 1))) = Int.fract t
            rw [hfr, max_eq_right (by linarith [ht.1]), min_eq_right (by linarith)]
          dsimp only [g_per]; rw [hφeq]
      have h2 : ContinuousOn g_per S2_set := by
        let φ₂ : ℝ → unitInterval := fun t =>
          ⟨min 1 (max 0 (t - (m : ℝ))),
            ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩
        have hφ₂ : Continuous (fun t => l (φ₂ t)) :=
          l.continuous.comp (Continuous.subtype_mk
            (continuous_const.min (continuous_const.max (continuous_id.sub continuous_const))) _)
        refine hφ₂.continuousOn.congr fun t ht => ?_
        rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
        · have hfr : Int.fract ((m : ℝ) + 1) = 0 := by
            rw [show (m : ℝ) + 1 = ((m + 1 : ℤ) : ℝ) by push_cast; ring, Int.fract_intCast]
          have h0 : (⟨Int.fract ((m : ℝ) + 1), Int.fract_nonneg _, le_of_lt (Int.fract_lt_one _)⟩ :
              unitInterval) = 0 := Subtype.ext hfr
          have h1' : φ₂ ((m : ℝ) + 1) = 1 := Subtype.ext (by
            show min 1 (max 0 ((m : ℝ) + 1 - (m : ℝ))) = 1; norm_num)
          dsimp only [g_per]; rw [h0, h1', l.source, l.target]
        · have hfl : ⌊t⌋ = m := Int.floor_eq_iff.mpr ⟨ht.1, ht_lt⟩
          have hfr : Int.fract t = t - (m : ℝ) := by rw [Int.fract, hfl]
          have hφeq : φ₂ t = ⟨Int.fract t, Int.fract_nonneg t, le_of_lt (Int.fract_lt_one t)⟩ := by
            apply Subtype.ext; show min 1 (max 0 (t - (m : ℝ))) = Int.fract t
            rw [hfr, max_eq_right (by linarith [ht.1]), min_eq_right (by linarith)]
          dsimp only [g_per]; rw [hφeq]
      have hunion := h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
      have hnhds : S1_set ∪ S2_set ∈ nhds t₀ := by
        rw [← hm_eq]
        refine Filter.mem_of_superset
          ((isOpen_Ioo (a := (m : ℝ) - 1) (b := (m : ℝ) + 1)).mem_nhds
            ⟨by linarith, by linarith⟩) ?_
        intro t ht
        by_cases hle : t ≤ (m : ℝ)
        · exact Or.inl ⟨le_of_lt ht.1, hle⟩
        · exact Or.inr ⟨le_of_not_ge hle, le_of_lt ht.2⟩
      exact hunion.continuousAt hnhds
    · -- t₀ ∈ (m, m + 1)
      let φ : ℝ → unitInterval := fun t =>
        ⟨min 1 (max 0 (t - (m : ℝ))),
          ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩
      have hφ : Continuous (fun t => l (φ t)) :=
        l.continuous.comp (Continuous.subtype_mk
          (continuous_const.min (continuous_const.max (continuous_id.sub continuous_const))) _)
      refine hφ.continuousAt.congr ?_
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hm_gt, hm_lt⟩] with t ht
      have hfl : ⌊t⌋ = m := Int.floor_eq_iff.mpr ⟨le_of_lt ht.1, ht.2⟩
      have hfr : Int.fract t = t - (m : ℝ) := by rw [Int.fract, hfl]
      dsimp only [g_per]; congr 1; apply Subtype.ext
      show min 1 (max 0 (t - (m : ℝ))) = Int.fract t
      rw [hfr, max_eq_right (by linarith [ht.1]), min_eq_right (by linarith [ht.2])]
  let γ₀ : C(S1, X) :=
    ⟨Quotient.lift g_per (by
        intro t₁ t₂ hrel
        have hsub := QuotientAddGroup.eq.mp (Quotient.sound hrel)
        rw [AddSubgroup.mem_zmultiples_iff] at hsub
        obtain ⟨n, hn⟩ := hsub
        simp only [zsmul_eq_mul, mul_one] at hn
        have ht2 : t₂ = t₁ + (n : ℝ) := by linarith
        dsimp only [g_per]; congr 1; apply Subtype.ext
        show Int.fract t₁ = Int.fract t₂
        rw [ht2, Int.fract_add_intCast]),
      Continuous.quotient_lift hg_cont _⟩
  refine ⟨γ₀, fun t => ?_⟩
  change g_per (t : ℝ) = l t
  rcases eq_or_lt_of_le t.2.2 with ht1 | ht_lt1
  · have ht_eq : t = 1 := Subtype.ext ht1
    rw [ht_eq]
    have h0 : (⟨Int.fract (1 : ℝ), Int.fract_nonneg _,
        le_of_lt (Int.fract_lt_one _)⟩ : unitInterval) = 0 :=
      Subtype.ext Int.fract_one
    dsimp only [g_per]; rw [show ((1 : unitInterval) : ℝ) = 1 from rfl, h0, l.source, l.target]
  · dsimp only [g_per]; congr 1; apply Subtype.ext
    show Int.fract (t : ℝ) = (t : ℝ)
    exact Int.fract_eq_self.mpr ⟨t.2.1, ht_lt1⟩

lemma representsLoop_of_equivariant {Γ : Subgroup PSL2R} (hΓ : IsFuchsianFree Γ)
    (p₀ : UpperHalfPlane)
    (α : FundamentalGroup (HyperbolicSurface Γ) (proj Γ p₀))
    (r : Γ) (f : C(ℝ, UpperHalfPlane))
    (hf : ∀ t : ℝ, f (t + 1) = (r * deck hΓ p₀ α * r⁻¹).1.1 (f t)) :
    RepresentsLoop α (descendLoop Γ f (r * deck hΓ p₀ α * r⁻¹) hf) := by
  obtain ⟨l, hl⟩ := Quotient.exists_rep α
  obtain ⟨γ₀, hγ₀⟩ := path_to_S1_loop l
  have hz0 : proj Γ p₀ = γ₀ 0 := by
    have h0 := hγ₀ 0
    change γ₀ ((0 : ℝ) : S1) = l 0 at h0
    rw [QuotientAddGroup.mk_zero, l.source] at h0
    exact h0.symm
  obtain ⟨f₀, c₀, hf₀p, hf₀eq, hf₀0⟩ := periodic_lift hΓ γ₀ p₀ hz0
  have hc0 : c₀ = deck hΓ p₀ α := by
    have h1 := deck_spec hΓ p₀ α l hl
      ⟨fun t => f₀ (t : ℝ), f₀.continuous.comp continuous_subtype_val⟩
      (fun t => (hf₀p (t : ℝ)).trans (hγ₀ t)) hf₀0
    change f₀ 1 = (deck hΓ p₀ α).1.1 p₀ at h1
    have h2 : f₀ 1 = c₀.1.1 p₀ := by simpa [hf₀0] using hf₀eq 0
    rw [h2] at h1
    by_contra hne
    have hne1 : (deck hΓ p₀ α)⁻¹ * c₀ ≠ 1 := by
      intro h0; apply hne
      calc c₀ = deck hΓ p₀ α * ((deck hΓ p₀ α)⁻¹ * c₀) := by group
        _ = deck hΓ p₀ α * 1 := by rw [h0]
        _ = deck hΓ p₀ α := mul_one _
    exact no_fixed_point_of_fuchsian hΓ hne1 p₀ (by
      change (deck hΓ p₀ α)⁻¹.1.1 (c₀.1.1 p₀) = p₀; rw [h1]
      change ((deck hΓ p₀ α)⁻¹ * deck hΓ p₀ α).1.1 p₀ = p₀; simp)
  rw [hc0] at hf₀eq
  have hγ₀_eq : descendLoop Γ f₀ (deck hΓ p₀ α) hf₀eq = γ₀ := by
    ext s; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective s
    exact hf₀p t
  let f₁ : C(ℝ, UpperHalfPlane) :=
    ⟨fun t => r⁻¹.1.1 (f t), (continuous_psl r⁻¹.1).comp f.continuous⟩
  have hf₁ : ∀ t : ℝ, f₁ (t + 1) = (deck hΓ p₀ α).1.1 (f₁ t) := by
    intro t
    change r⁻¹.1.1 (f (t + 1)) = (deck hΓ p₀ α).1.1 (r⁻¹.1.1 (f t))
    rw [hf t]
    change (r⁻¹ * (r * deck hΓ p₀ α * r⁻¹)).1.1 (f t) = (deck hΓ p₀ α * r⁻¹).1.1 (f t)
    have : r⁻¹ * (r * deck hΓ p₀ α * r⁻¹) = deck hΓ p₀ α * r⁻¹ := by group
    rw [this]
  have hdesc_eq : descendLoop Γ f₁ (deck hΓ p₀ α) hf₁ =
      descendLoop Γ f (r * deck hΓ p₀ α * r⁻¹) hf := by
    ext s; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective s
    exact proj_smul r⁻¹ (f t)
  refine ⟨l, γ₀, hl, hγ₀, ?_⟩
  rw [← hγ₀_eq, ← hdesc_eq]
  exact freelyHomotopic_of_equivariant hΓ f₀ f₁ (deck hΓ p₀ α) hf₀eq hf₁

lemma representsLoop_of_conj_deck {Γ : Subgroup PSL2R} (hΓ : IsFuchsianFree Γ)
    (p₀ : UpperHalfPlane)
    (α β : FundamentalGroup (HyperbolicSurface Γ) (proj Γ p₀))
    (r : Γ) (hconj : deck hΓ p₀ α = r * deck hΓ p₀ β * r⁻¹)
    (γ : C(S1, HyperbolicSurface Γ)) (hrep : RepresentsLoop α γ) :
    RepresentsLoop β γ := by
  obtain ⟨f, hfp, hfeq⟩ := representsLoop_periodic_lift hΓ p₀ α γ hrep
  rw [hconj] at hfeq
  have hdesc : descendLoop Γ f (r * deck hΓ p₀ β * r⁻¹) hfeq = γ := by
    ext s; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective s
    exact hfp t
  rw [← hdesc]
  exact representsLoop_of_equivariant hΓ p₀ β r f hfeq

-- Finite intersection of a geodesic with the horizontal line Im = 1
lemma geod_inter_horiz_finite (h : PSL2R) :
    {x : ℝ | (⟨(x : ℂ) + Complex.I, by simp⟩ : UpperHalfPlane) ∈ h.1 '' L0}.Finite := by
  obtain ⟨A, hA⟩ := toPSL_surjective h
  set a := A.1 0 0; set b := A.1 0 1; set c := A.1 1 0; set d := A.1 1 1
  have hdet : a * d - b * c = 1 := sl2_det A
  have hquad : ∀ x : ℝ,
      (⟨(x : ℂ) + Complex.I, by simp⟩ : UpperHalfPlane) ∈ h.1 '' L0 →
      (-c * d) * x ^ 2 + (a * d + b * c) * x - (a * b + c * d) = 0 := by
    intro x hx
    let zx : UpperHalfPlane := ⟨(x : ℂ) + Complex.I, by simp⟩
    have hx' : zx ∈ h.1 '' L0 := hx
    have hmem : (A⁻¹ • zx : UpperHalfPlane) ∈ L0 := by
      rw [← hA] at hx'
      obtain ⟨w, hw, hweq⟩ := hx'
      have h1 : (toPSL A)⁻¹.1 zx = w := by rw [← hweq, psl_inv_mul_apply]
      have h2 : (A⁻¹ • zx : UpperHalfPlane) = (toPSL A)⁻¹.1 zx := by rw [← map_inv]; rfl
      rwa [h2, h1]
    have hre : ((A⁻¹ • zx : UpperHalfPlane) : ℂ).re = 0 := hmem
    have h00 : (A⁻¹).1 0 0 = d := sl2_inv_00 A
    have h01 : (A⁻¹).1 0 1 = -b := sl2_inv_01 A
    have h10 : (A⁻¹).1 1 0 = -c := sl2_inv_10 A
    have h11 : (A⁻¹).1 1 1 = a := sl2_inv_11 A
    rw [sl2_smul_coe, h00, h01, h10, h11, Complex.div_re, ← add_div, div_eq_zero_iff] at hre
    have hden : Complex.normSq (((-c : ℝ) : ℂ) * (zx : ℂ) + (a : ℂ)) ≠ 0 :=
      ne_of_gt (Complex.normSq_pos.mpr (by simpa [h10, h11] using sl2_denom_ne_zero A⁻¹ zx))
    have hnum := hre.resolve_right hden
    simp only [zx, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_neg, Complex.neg_re, Complex.neg_im] at hnum
    linarith
  by_contra hinf
  have hinf' : Set.Infinite
      {x : ℝ | (⟨(x : ℂ) + Complex.I, by simp⟩ : UpperHalfPlane) ∈ h.1 '' L0} := hinf
  obtain ⟨x₁, hx₁⟩ := hinf'.nonempty
  obtain ⟨x₂, hx₂, hx2_ne⟩ := (hinf'.sdiff (Set.finite_singleton x₁)).nonempty
  obtain ⟨x₃, hx₃, hx3_ne⟩ := (hinf'.sdiff ((Set.finite_singleton x₂).insert x₁)).nonempty
  have h12 : x₂ ≠ x₁ := by simpa using hx2_ne
  have h13 : x₃ ≠ x₁ := fun h => hx3_ne (Or.inl h)
  have h23 : x₃ ≠ x₂ := fun h => hx3_ne (Or.inr h)
  have q1 := hquad x₁ hx₁; have q2 := hquad x₂ hx₂; have q3 := hquad x₃ hx₃
  have hdiff12 : (-c * d) * (x₂ + x₁) + (a * d + b * c) = 0 := by
    have : (x₂ - x₁) * ((-c * d) * (x₂ + x₁) + (a * d + b * c)) = 0 := by linear_combination q2 - q1
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h12)
  have hdiff13 : (-c * d) * (x₃ + x₁) + (a * d + b * c) = 0 := by
    have : (x₃ - x₁) * ((-c * d) * (x₃ + x₁) + (a * d + b * c)) = 0 := by linear_combination q3 - q1
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h13)
  have hcd0 : c * d = 0 := by
    have : (x₃ - x₂) * (-c * d) = 0 := by linear_combination hdiff13 - hdiff12
    have h0 := (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h23)
    linarith
  have hlin0 : a * d + b * c = 0 := by
    rw [show (-c * d) * (x₂ + x₁) = -(c * d) * (x₂ + x₁) by ring, hcd0] at hdiff12
    linarith
  rcases mul_eq_zero.mp hcd0 with hc0 | hd0
  · rw [hc0, mul_zero, add_zero] at hlin0; rw [hc0, mul_zero, sub_zero] at hdet; linarith
  · rw [hd0, mul_zero, zero_add] at hlin0; rw [hd0, mul_zero, zero_sub] at hdet; linarith

lemma exists_not_mem_locally_finite_geods {Z : Set (Set UpperHalfPlane)}
    (hZ_geod : ∀ L ∈ Z, ∃ h : PSL2R, h.1 '' L0 = L)
    (hZ_locfin : ∀ K : Set UpperHalfPlane, IsCompact K → {L ∈ Z | (L ∩ K).Nonempty}.Finite) :
    ∃ w : UpperHalfPlane, ∀ L ∈ Z, w ∉ L := by
  let horiz : C(unitInterval, UpperHalfPlane) :=
    ⟨fun t => ⟨((t : ℝ) : ℂ) + Complex.I, by simp⟩, by
      rw [continuous_induced_rng]
      exact (Complex.continuous_ofReal.comp continuous_subtype_val).add continuous_const⟩
  let K : Set UpperHalfPlane := Set.range horiz
  have hK_fin : {L ∈ Z | (L ∩ K).Nonempty}.Finite :=
    hZ_locfin K (isCompact_range horiz.continuous)
  have hbad_fin : {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧
      ∃ L ∈ Z, (⟨(x : ℂ) + Complex.I, by simp⟩ : UpperHalfPlane) ∈ L}.Finite := by
    refine (hK_fin.biUnion (t := fun L =>
        {x : ℝ | (⟨(x : ℂ) + Complex.I, by simp⟩ : UpperHalfPlane) ∈ L}) fun L hL => ?_).subset ?_
    · obtain ⟨h, rfl⟩ := hZ_geod L hL.1
      exact geod_inter_horiz_finite h
    · rintro x ⟨hx01, L, hLZ, hxL⟩
      refine Set.mem_iUnion₂.mpr ⟨L, ⟨hLZ, ⟨_, hxL, ⟨⟨x, hx01⟩, rfl⟩⟩⟩, hxL⟩
  obtain ⟨x, hx01, hxnot⟩ := ((Set.Icc_infinite zero_lt_one).sdiff hbad_fin).nonempty
  refine ⟨⟨(x : ℂ) + Complex.I, by simp⟩, fun L hLZ hxL => hxnot ⟨hx01, L, hLZ, hxL⟩⟩

lemma exists_not_mem_orbit {Γ : Subgroup PSL2R} (hΓ : IsFuchsianFree Γ) (p₀ : UpperHalfPlane) :
    ∃ w : UpperHalfPlane, ∀ r : Γ, r.1.1 p₀ ≠ w := by
  let horiz : C(unitInterval, UpperHalfPlane) :=
    ⟨fun t => ⟨((t : ℝ) : ℂ) + Complex.I, by simp⟩, by
      rw [continuous_induced_rng]
      exact (Complex.continuous_ofReal.comp continuous_subtype_val).add continuous_const⟩
  let K : Set UpperHalfPlane := Set.range horiz ∪ {p₀}
  have hK_comp : IsCompact K := (isCompact_range horiz.continuous).union isCompact_singleton
  have hF_fin : {r : Γ | (r.1.1 '' K ∩ K).Nonempty}.Finite := hΓ.2 K hK_comp
  have hbad_fin : {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧
      ∃ r : Γ, r.1.1 p₀ = ⟨(x : ℂ) + Complex.I, by simp⟩}.Finite := by
    refine (hF_fin.image (fun r : Γ => (r.1.1 p₀ : ℂ).re)).subset ?_
    rintro x ⟨hx01, r, hr⟩
    refine ⟨r, ⟨r.1.1 p₀, ⟨p₀, Or.inr rfl, rfl⟩, Or.inl ⟨⟨x, hx01⟩, hr.symm⟩⟩, ?_⟩
    dsimp only; rw [hr]; simp
  obtain ⟨x, hx01, hxnot⟩ := ((Set.Icc_infinite zero_lt_one).sdiff hbad_fin).nonempty
  exact ⟨⟨(x : ℂ) + Complex.I, by simp⟩, fun r hr => hxnot ⟨hx01, r, hr⟩⟩

lemma shimizu_curve_im_bound {Γ : Subgroup PSL2R} (hΓ : IsFuchsianFree Γ) (hT : transPSL ∈ Γ)
    (f : C(ℝ, UpperHalfPlane)) (a : Γ) (hf : ∀ t : ℝ, f (t + 1) = a.1.1 (f t)) :
    ∃ M : ℝ, 0 < M ∧ ∀ (r : Γ) (t : ℝ), (r.1.1 (f t)).im ≤ M := by
  let g_im : C(unitInterval, ℝ) :=
    ⟨fun t => (f (t : ℝ)).im,
      Complex.continuous_im.comp
        (continuous_induced_dom.comp (f.continuous.comp continuous_subtype_val))⟩
  obtain ⟨t_min, _, ht_min⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty g_im.continuous.continuousOn
  obtain ⟨t_max, _, ht_max⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty g_im.continuous.continuousOn
  set m := (f (t_min : ℝ)).im
  set M0 := (f (t_max : ℝ)).im
  have hm_pos : 0 < m := (f (t_min : ℝ)).im_pos
  refine ⟨max M0 (1 / m) + 1, by positivity, fun r t => ?_⟩
  let u : unitInterval := ⟨Int.fract t, Int.fract_nonneg t, le_of_lt (Int.fract_lt_one t)⟩
  have ht_eq : t = (u : ℝ) + (⌊t⌋ : ℝ) := by
    show t = Int.fract t + (⌊t⌋ : ℝ); rw [Int.fract]; ring
  have hft : f t = (a ^ ⌊t⌋).1.1 (f (u : ℝ)) := by
    conv_lhs => rw [ht_eq]
    exact equivariant_zpow f a hf ⌊t⌋ (u : ℝ)
  have hcomb : r.1.1 (f t) = (r * a ^ ⌊t⌋).1.1 (f (u : ℝ)) := by
    rw [hft]; rfl
  rw [hcomb]
  have hsh := shimizu_im_le hΓ hT (r * a ^ ⌊t⌋) (f (u : ℝ))
  have hle1 : (f (u : ℝ)).im ≤ M0 := ht_max (Set.mem_univ u)
  have hge1 : m ≤ (f (u : ℝ)).im := ht_min (Set.mem_univ u)
  have hle2 : 1 / (f (u : ℝ)).im ≤ 1 / m := one_div_le_one_div_of_le hm_pos hge1
  have hmax : max (f (u : ℝ)).im (1 / (f (u : ℝ)).im) ≤ max M0 (1 / m) := max_le_max hle1 hle2
  linarith

lemma thin_wedge_equivariant {Z : Set (Set UpperHalfPlane)}
    (hZ_geod : ∀ L ∈ Z, ∃ h : PSL2R, h.1 '' L0 = L)
    (hZ_disj : ∀ L₁ ∈ Z, ∀ L₂ ∈ Z, L₁ ≠ L₂ → Disjoint L₁ L₂)
    (hZ_locfin : ∀ K : Set UpperHalfPlane, IsCompact K → {L ∈ Z | (L ∩ K).Nonempty}.Finite)
    (hL0_mem : L0 ∈ Z)
    {lam : ℝ} (hlam : 1 < lam) (hlam0 : lam ≠ 0)
    (hZ_g : ∀ (m : ℤ) (L : Set UpperHalfPlane), L ∈ Z → ((dilPSL lam hlam0) ^ m).1 '' L ∈ Z) :
    ∃ (f : C(ℝ, UpperHalfPlane)),
      (∀ t : ℝ, f (t + 1) = (dilPSL lam hlam0).1 (f t)) ∧
      (∀ L ∈ Z, ∀ t : ℝ, f t ∉ L) ∧
      (∀ L ∈ Z, ¬ Separates L (f 0) ((dilPSL lam hlam0).1 (f 0))) := by
  classical
  have hlam2_gt : 1 < lam ^ 2 := by nlinarith
  have hlam2_pos : 0 < lam ^ 2 := by positivity
  let rectMap : C(unitInterval × unitInterval, UpperHalfPlane) :=
    ⟨fun p => ⟨((p.1 : ℝ) : ℂ) + ((1 + (p.2 : ℝ) * (lam ^ 2 - 1) : ℝ) : ℂ) * Complex.I, by
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, zero_add]
        have : 0 ≤ (p.2 : ℝ) * (lam ^ 2 - 1) := mul_nonneg p.2.2.1 (by linarith)
        linarith⟩, by
      rw [continuous_induced_rng]
      exact (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).add
        ((Complex.continuous_ofReal.comp (continuous_const.add
          ((continuous_subtype_val.comp continuous_snd).mul continuous_const))).mul
          continuous_const)⟩
  let K_rect : Set UpperHalfPlane := Set.range rectMap
  have hK_comp : IsCompact K_rect := isCompact_range rectMap.continuous
  have hK_mem : ∀ z : UpperHalfPlane, 0 ≤ (z : ℂ).re → (z : ℂ).re ≤ 1 →
      1 ≤ (z : ℂ).im → (z : ℂ).im ≤ lam ^ 2 → z ∈ K_rect := by
    intro z hre0 hre1 him1 him2
    have hden : 0 < lam ^ 2 - 1 := by linarith
    let v : ℝ := ((z : ℂ).im - 1) / (lam ^ 2 - 1)
    have hv0 : 0 ≤ v := div_nonneg (by linarith) (le_of_lt hden)
    have hv1 : v ≤ 1 := (div_le_one hden).mpr (by linarith)
    refine ⟨(⟨(z : ℂ).re, hre0, hre1⟩, ⟨v, hv0, hv1⟩), ?_⟩
    apply UpperHalfPlane.ext; apply Complex.ext
    · dsimp only [rectMap, ContinuousMap.coe_mk]
      rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    · simp only [rectMap, ContinuousMap.coe_mk, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, zero_mul, add_zero, zero_add]
      dsimp only [v]; rw [div_mul_cancel₀ _ (ne_of_gt hden)]; ring
  have hF_fin : {L ∈ Z | L ≠ L0 ∧ (L ∩ K_rect).Nonempty}.Finite :=
    (hZ_locfin K_rect hK_comp).subset fun L h => ⟨h.1, h.2.2⟩
  let F : Finset (Set UpperHalfPlane) := hF_fin.toFinset
  have hL_closed : ∀ L ∈ Z, IsClosed L := by
    intro L hL
    obtain ⟨h, rfl⟩ := hZ_geod L hL
    have himg : h.1 '' L0 = (h⁻¹.1 : UpperHalfPlane → UpperHalfPlane) ⁻¹' L0 := by
      ext z; simp only [Set.mem_image, Set.mem_preimage]; constructor
      · rintro ⟨w, hw, rfl⟩; rwa [psl_inv_mul_apply]
      · intro hz; exact ⟨h⁻¹.1 z, hz, psl_mul_inv_apply h z⟩
    rw [himg]
    exact (isClosed_eq (Complex.continuous_re.comp continuous_induced_dom)
      continuous_const).preimage (continuous_psl h⁻¹)
  have hδ_step : ∀ (G : Finset (Set UpperHalfPlane)),
      (∀ L ∈ G, IsClosed L ∧ Disjoint L L0) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ L ∈ G, ∀ z ∈ K_rect, (z : ℂ).re < δ → z ∉ L := by
    intro G
    induction G using Finset.induction_on with
    | empty =>
      intro _; exact ⟨1, one_pos, fun L hL => absurd hL (Finset.notMem_empty L)⟩
    | @insert L0' G' hnot ih =>
      intro hG
      obtain ⟨δ₁, hδ₁, h1⟩ := ih (fun L hL => hG L (Finset.mem_insert_of_mem hL))
      obtain ⟨hL0'_cl, hL0'_disj⟩ := hG L0' (Finset.mem_insert_self L0' G')
      by_cases hne : (L0' ∩ K_rect).Nonempty
      · have hcomp : IsCompact (L0' ∩ K_rect) := hK_comp.inter_left hL0'_cl
        obtain ⟨z_min, hz_min, hmin⟩ := hcomp.exists_isMinOn hne
          (Complex.continuous_re.comp continuous_induced_dom).continuousOn
        have hre_pos : 0 < (z_min : ℂ).re := by
          obtain ⟨⟨p1, p2⟩, hp⟩ := hz_min.2
          have hge0 : 0 ≤ (z_min : ℂ).re := by
            rw [← hp]; dsimp only [rectMap, ContinuousMap.coe_mk]
            rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
            exact p1.2.1
          have hne0 : (z_min : ℂ).re ≠ 0 := fun h0 =>
            Set.disjoint_left.mp hL0'_disj hz_min.1 h0
          exact lt_of_le_of_ne hge0 hne0.symm
        refine ⟨min δ₁ (z_min : ℂ).re, lt_min hδ₁ hre_pos, fun L hL z hz hlt hzL => ?_⟩
        rcases Finset.mem_insert.mp hL with rfl | hLG
        · have hle : (z_min : ℂ).re ≤ (z : ℂ).re := hmin ⟨hzL, hz⟩
          linarith [min_le_right δ₁ (z_min : ℂ).re]
        · exact h1 L hLG z hz (lt_of_lt_of_le hlt (min_le_left _ _)) hzL
      · refine ⟨δ₁, hδ₁, fun L hL z hz hlt hzL => ?_⟩
        rcases Finset.mem_insert.mp hL with rfl | hLG
        · exact hne ⟨z, hzL, hz⟩
        · exact h1 L hLG z hz hlt hzL
  obtain ⟨δ, hδ_pos, hδ⟩ := hδ_step F (fun L hL => by
    have hL' := (Set.Finite.mem_toFinset _).mp hL
    exact ⟨hL_closed L hL'.1, hZ_disj L hL'.1 L0 hL0_mem hL'.2.1⟩)
  set ε : ℝ := min (1 / (2 * lam ^ 2)) (δ / (2 * lam ^ 2))
  have hε_pos : 0 < ε := lt_min (div_pos one_pos (by positivity)) (div_pos hδ_pos (by positivity))
  have hlam_pos : 0 < lam := by linarith
  let f : C(ℝ, UpperHalfPlane) :=
    ⟨fun t => ⟨((lam ^ (2 * t) : ℝ) : ℂ) * ((ε : ℂ) + Complex.I), by
        simp only [Complex.mul_im, Complex.add_re, Complex.add_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          zero_add, add_zero, mul_one, zero_mul]
        exact Real.rpow_pos_of_pos hlam_pos (2 * t)⟩, by
      rw [continuous_induced_rng]
      exact (Complex.continuous_ofReal.comp
        ((Real.continuous_const_rpow (ne_of_gt hlam_pos)).comp
          (continuous_const.mul continuous_id))).mul continuous_const⟩
  have hf_eq : ∀ t : ℝ, f (t + 1) = (dilPSL lam hlam0).1 (f t) := by
    intro t; apply UpperHalfPlane.ext
    rw [dilPSL_smul_coe]
    dsimp only [f, ContinuousMap.coe_mk]
    have hpow : lam ^ (2 * (t + 1)) = lam ^ 2 * lam ^ (2 * t) := by
      rw [show 2 * (t + 1) = 2 + 2 * t by ring, Real.rpow_add hlam_pos, Real.rpow_two]
    rw [hpow]; push_cast; ring
  have hf_zpow : ∀ (m : ℤ) (t : ℝ), f (t + (m : ℝ)) = ((dilPSL lam hlam0) ^ m).1 (f t) := by
    intro m t
    induction m using Int.induction_on generalizing t with
    | zero => simp
    | succ k ih =>
      have h1 : t + (((k : ℤ) + 1 : ℤ) : ℝ) = (t + ((k : ℤ) : ℝ)) + 1 := by push_cast; ring
      rw [h1, hf_eq, ih t, ← psl_mul_apply,
        show dilPSL lam hlam0 * (dilPSL lam hlam0) ^ (k : ℤ) =
          (dilPSL lam hlam0) ^ ((k : ℤ) + 1) from by
          rw [show (k : ℤ) + 1 = 1 + (k : ℤ) by ring, zpow_add, zpow_one]]
    | pred k ih =>
      have h1 : (t + ((-(k : ℤ) - 1 : ℤ) : ℝ)) + 1 = t + ((-(k : ℤ) : ℤ) : ℝ) := by push_cast; ring
      have h2 : (dilPSL lam hlam0).1 (f (t + ((-(k : ℤ) - 1 : ℤ) : ℝ))) =
          ((dilPSL lam hlam0) ^ (-(k : ℤ))).1 (f t) := by rw [← hf_eq, h1, ih t]
      have h3 := congrArg (dilPSL lam hlam0)⁻¹.1 h2
      rw [psl_inv_mul_apply, ← psl_mul_apply,
        show (dilPSL lam hlam0)⁻¹ * (dilPSL lam hlam0) ^ (-(k : ℤ)) =
          (dilPSL lam hlam0) ^ (-(k : ℤ) - 1) from by
          rw [show -(k : ℤ) - 1 = -1 + -(k : ℤ) by ring, zpow_add, zpow_neg_one]] at h3
      exact h3
  have hf_unit : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ L ∈ Z, f t ∉ L := by
    intro t ht0 ht1 L hLZ hftL
    have hpow_lo : 1 ≤ lam ^ (2 * t) := Real.one_le_rpow (le_of_lt hlam) (by linarith)
    have hpow_hi : lam ^ (2 * t) ≤ lam ^ 2 := by
      rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le (le_of_lt hlam) (by linarith)
    have hre_eq : (f t : ℂ).re = lam ^ (2 * t) * ε := by
      dsimp only [f, ContinuousMap.coe_mk]
      simp [Complex.mul_re, Complex.add_re, Complex.add_im]
    have him_eq : (f t : ℂ).im = lam ^ (2 * t) := by
      dsimp only [f, ContinuousMap.coe_mk]
      simp [Complex.mul_im, Complex.add_re, Complex.add_im]
    have hre_pos : 0 < (f t : ℂ).re := by rw [hre_eq]; positivity
    have hre_lt1 : (f t : ℂ).re ≤ 1 := by
      rw [hre_eq]
      have h1 : lam ^ (2 * t) * ε ≤ lam ^ 2 * (1 / (2 * lam ^ 2)) :=
        mul_le_mul hpow_hi (min_le_left _ _) (le_of_lt hε_pos) (le_of_lt hlam2_pos)
      have h2 : lam ^ 2 * (1 / (2 * lam ^ 2)) = 1 / 2 := by field_simp [ne_of_gt hlam2_pos]
      linarith
    have hre_ltδ : (f t : ℂ).re < δ := by
      rw [hre_eq]
      have h1 : lam ^ (2 * t) * ε ≤ lam ^ 2 * (δ / (2 * lam ^ 2)) :=
        mul_le_mul hpow_hi (min_le_right _ _) (le_of_lt hε_pos) (le_of_lt hlam2_pos)
      have h2 : lam ^ 2 * (δ / (2 * lam ^ 2)) = δ / 2 := by field_simp [ne_of_gt hlam2_pos]
      linarith
    have hft_K : f t ∈ K_rect :=
      hK_mem (f t) (le_of_lt hre_pos) hre_lt1
        (by rw [him_eq]; exact hpow_lo) (by rw [him_eq]; exact hpow_hi)
    by_cases hEq : L = L0
    · rw [hEq] at hftL; linarith [show (f t : ℂ).re = 0 from hftL]
    · have hLF : L ∈ F := (Set.Finite.mem_toFinset _).mpr ⟨hLZ, hEq, ⟨f t, hftL, hft_K⟩⟩
      exact hδ L hLF (f t) hft_K hre_ltδ hftL
  have hf_all : ∀ L ∈ Z, ∀ t : ℝ, f t ∉ L := by
    intro L hLZ t hftL
    have ht_eq : t = Int.fract t + (⌊t⌋ : ℝ) := by rw [Int.fract]; ring
    rw [ht_eq, hf_zpow] at hftL
    have hmem : f (Int.fract t) ∈ ((dilPSL lam hlam0) ^ (-⌊t⌋)).1 '' L := by
      refine ⟨((dilPSL lam hlam0) ^ ⌊t⌋).1 (f (Int.fract t)), hftL, ?_⟩
      rw [← psl_mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, psl_one_apply]
    exact hf_unit (Int.fract t) (Int.fract_nonneg t) (le_of_lt (Int.fract_lt_one t)) _
      (hZ_g (-⌊t⌋) L hLZ) hmem
  refine ⟨f, hf_eq, hf_all, fun L hLZ hsep => ?_⟩
  obtain ⟨h, hL⟩ := hZ_geod L hLZ
  have hconn : IsPreconnected ((fun t : unitInterval => f (t : ℝ)) '' Set.univ) :=
    isPreconnected_univ.image _ (f.continuous.comp continuous_subtype_val).continuousOn
  have hdisj : Disjoint ((fun t : unitInterval => f (t : ℝ)) '' Set.univ) (h.1 '' L0) := by
    rw [hL, Set.disjoint_left]
    rintro _ ⟨t, _, rfl⟩ hmem
    exact hf_all L hLZ (t : ℝ) hmem
  have h0_mem : f 0 ∈ (fun t : unitInterval => f (t : ℝ)) '' Set.univ := ⟨0, Set.mem_univ _, rfl⟩
  have h1_mem : (dilPSL lam hlam0).1 (f 0) ∈ (fun t : unitInterval => f (t : ℝ)) '' Set.univ :=
    ⟨1, Set.mem_univ _, by simpa using hf_eq 0⟩
  rw [separates_iff_of_eq h hL] at hsep
  rcases preconnected_subset_halfplane hconn hdisj with hP | hN
  · rcases hsep with ⟨_, hqN⟩ | ⟨hpN, _⟩
    · exact not_mem_pos_and_neg h (hP h1_mem) hqN
    · exact not_mem_pos_and_neg h (hP h0_mem) hpN
  · rcases hsep with ⟨hpP, _⟩ | ⟨_, hqP⟩
    · exact not_mem_pos_and_neg h hpP (hN h0_mem)
    · exact not_mem_pos_and_neg h hqP (hN h1_mem)

-- Conjugate IsFuchsianFree under MulAut.conj h
lemma isFuchsianFree_conj {Γ : Subgroup PSL2R} (hΓ : IsFuchsianFree Γ) (h : PSL2R) :
    IsFuchsianFree (Γ.map (MulAut.conj h).toMonoidHom) := by
  constructor
  · intro z
    obtain ⟨U, hUopen, hzU, hUdisj⟩ := hΓ.1 (h⁻¹.1 z)
    refine ⟨h.1 '' U, isOpen_psl_image h hUopen, ⟨h⁻¹.1 z, hzU, psl_mul_inv_apply h z⟩, ?_⟩
    rintro ⟨_, ⟨γ, hγ, rfl⟩⟩ hne
    have hγne : (⟨γ, hγ⟩ : Γ) ≠ 1 := by
      intro h1
      have hγ1 : γ = 1 := congrArg Subtype.val h1
      subst hγ1; apply hne; apply Subtype.ext; simp
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩ ⟨b, hb, hab⟩
    change h.1 b = (h * γ * h⁻¹).1 (h.1 a) at hab
    rw [psl_mul_apply, psl_mul_apply, psl_inv_mul_apply] at hab
    have hγa : γ.1 a = b := (h.1.injective hab).symm
    exact Set.disjoint_left.mp (hUdisj ⟨γ, hγ⟩ hγne) ⟨a, ha, hγa⟩ hb
  · intro K hK
    have hK' : IsCompact (h⁻¹.1 '' K) := hK.image (continuous_psl h⁻¹)
    let F := {γ : Γ | (γ.1.1 '' (h⁻¹.1 '' K) ∩ (h⁻¹.1 '' K)).Nonempty}
    have hF_fin : F.Finite := hΓ.2 (h⁻¹.1 '' K) hK'
    let mapG : Γ → (Γ.map (MulAut.conj h).toMonoidHom) :=
      fun γ => ⟨(MulAut.conj h) γ.1, ⟨γ.1, γ.2, rfl⟩⟩
    refine (hF_fin.image mapG).subset ?_
    rintro ⟨_, ⟨γ, hγ, rfl⟩⟩ ⟨z, ⟨a, haK, hza⟩, hzK⟩
    refine ⟨⟨γ, hγ⟩, ?_, rfl⟩
    refine ⟨h⁻¹.1 z, ⟨h⁻¹.1 a, ⟨a, haK, rfl⟩, ?_⟩, ⟨z, hzK, rfl⟩⟩
    change (h * γ * h⁻¹).1 a = z at hza
    rw [← hza, psl_mul_apply, psl_mul_apply, psl_inv_mul_apply]

-- Build a canonical equivariant curve for ANY element a ∈ Γ
lemma canonical_equivariant_curve {Γ : Subgroup PSL2R} (hΓ : IsFuchsianFree Γ) (a : Γ) :
    ∃ f : C(ℝ, UpperHalfPlane), ∀ t : ℝ, f (t + 1) = a.1.1 (f t) := by
  rcases psl_classify hΓ a with rfl | ⟨h, ε, _, hpar⟩ | ⟨h, lam, hlam, hhyp⟩
  · exact ⟨ContinuousMap.const ℝ (iPt 1 one_pos), fun _ => rfl⟩
  · let f : C(ℝ, UpperHalfPlane) :=
      ⟨fun t => h.1 ⟨(((ε : ℝ) * t : ℝ) : ℂ) + Complex.I, by simp⟩,
        (continuous_psl h).comp (by
          rw [continuous_induced_rng]
          exact (Complex.continuous_ofReal.comp
            (continuous_const.mul continuous_id)).add continuous_const)⟩
    refine ⟨f, fun t => ?_⟩
    dsimp only [f, ContinuousMap.coe_mk]
    rw [hpar, psl_mul_apply, psl_mul_apply, psl_inv_mul_apply]
    congr 1; apply UpperHalfPlane.ext
    rw [transPSL_zpow_apply]; push_cast; ring
  · have hlam_pos : 0 < lam := by linarith
    let f : C(ℝ, UpperHalfPlane) :=
      ⟨fun t => h.1 (iPt (lam ^ (2 * t)) (Real.rpow_pos_of_pos hlam_pos (2 * t))),
        (continuous_psl h).comp (by
          rw [continuous_induced_rng]
          exact (Complex.continuous_ofReal.comp
            ((Real.continuous_const_rpow (ne_of_gt hlam_pos)).comp
              (continuous_const.mul continuous_id))).mul continuous_const)⟩
    refine ⟨f, fun t => ?_⟩
    dsimp only [f, ContinuousMap.coe_mk]
    rw [hhyp, psl_mul_apply, psl_mul_apply, psl_inv_mul_apply]
    congr 1; apply UpperHalfPlane.ext
    rw [dilPSL_smul_coe, iPt_coe, iPt_coe]
    have hpow : lam ^ (2 * (t + 1)) = lam ^ 2 * lam ^ (2 * t) := by
      rw [show 2 * (t + 1) = 2 + 2 * t by ring, Real.rpow_add hlam_pos, Real.rpow_two]
    rw [hpow]; push_cast; ring

-- Local finiteness of Γ-orbit of a hyperbolic axis
lemma axis_orbit_locally_finite {Γ : Subgroup PSL2R} (hΓ : IsFuchsianFree Γ)
    {c : Γ} {h_c : PSL2R} {lam_c : ℝ} (hlam_c : 1 < lam_c)
    (hc_eq : c.1 = h_c * dilPSL lam_c (by linarith) * h_c⁻¹)
    (K : Set UpperHalfPlane) (hK : IsCompact K) :
    {L ∈ {L | ∃ r : Γ, L = (r.1 * h_c).1 '' L0} | (L ∩ K).Nonempty}.Finite := by
  have hlam2_gt : 1 < lam_c ^ 2 := by nlinarith
  have hlam2_pos : 0 < lam_c ^ 2 := by positivity
  let J_map : C(unitInterval, UpperHalfPlane) :=
    ⟨fun t => h_c.1 (iPt (1 + (t : ℝ) * (lam_c ^ 2 - 1)) (by
        have : 0 ≤ (t : ℝ) * (lam_c ^ 2 - 1) := mul_nonneg t.2.1 (by linarith)
        linarith)),
      (continuous_psl h_c).comp (by
        rw [continuous_induced_rng]
        exact (Complex.continuous_ofReal.comp (continuous_const.add
          (continuous_subtype_val.mul continuous_const))).mul continuous_const)⟩
  let J : Set UpperHalfPlane := Set.range J_map
  have hJ_comp : IsCompact J := isCompact_range J_map.continuous
  have hF_fin : {γ : Γ | (γ.1.1 '' (K ∪ J) ∩ (K ∪ J)).Nonempty}.Finite :=
    hΓ.2 (K ∪ J) (hK.union hJ_comp)
  have hc_pres : ∀ m : ℤ, ((c ^ m).1 * h_c).1 '' L0 = h_c.1 '' L0 := by
    intro m
    have hpow : (c ^ m).1 = h_c * (dilPSL lam_c (by linarith)) ^ m * h_c⁻¹ := by
      have : (c ^ m).1 = c.1 ^ m := rfl
      rw [this, hc_eq, conj_zpow]
    rw [hpow, show h_c * dilPSL lam_c (by linarith) ^ m * h_c⁻¹ * h_c =
        h_c * dilPSL lam_c (by linarith) ^ m by group,
      psl_image_mul, dilPSL_zpow_preserves_L0]
  refine (hF_fin.image (fun γ : Γ => (γ.1 * h_c).1 '' L0)).subset ?_
  rintro L ⟨⟨r, rfl⟩, ⟨z, hzL, hzK⟩⟩
  obtain ⟨w, hwL0, rfl⟩ := hzL
  set y : ℝ := (w : ℂ).im
  have hy_pos : 0 < y := w.im_pos
  have hw_eq : w = iPt y hy_pos := mem_L0_eq_iPt hwL0
  have hlog_pos : 0 < Real.log (lam_c ^ 2) := Real.log_pos hlam2_gt
  set m : ℤ := ⌊Real.log y / Real.log (lam_c ^ 2)⌋
  have hm_le : (m : ℝ) ≤ Real.log y / Real.log (lam_c ^ 2) := Int.floor_le _
  have hm_lt : Real.log y / Real.log (lam_c ^ 2) < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have hpow_le : (lam_c ^ 2) ^ m ≤ y := by
    have h1 := Real.exp_le_exp.mpr ((le_div_iff₀ hlog_pos).mp hm_le)
    rw [Real.exp_log hy_pos, mul_comm, ← Real.rpow_def_of_pos hlam2_pos, Real.rpow_intCast] at h1
    exact h1
  have hpow_lt : y < (lam_c ^ 2) ^ (m + 1) := by
    have h1 := Real.exp_lt_exp.mpr ((div_lt_iff₀ hlog_pos).mp hm_lt)
    rw [Real.exp_log hy_pos, show (m : ℝ) + 1 = ((m + 1 : ℤ) : ℝ) by push_cast; ring,
      mul_comm, ← Real.rpow_def_of_pos hlam2_pos, Real.rpow_intCast] at h1
    exact h1
  set y' : ℝ := (lam_c ^ 2) ^ (-m) * y
  have hy'_lo : 1 ≤ y' := by
    dsimp only [y']; rw [_root_.zpow_neg, inv_mul_eq_div, one_le_div (zpow_pos hlam2_pos m)]
    exact hpow_le
  have hy'_hi : y' ≤ lam_c ^ 2 := by
    dsimp only [y']; rw [_root_.zpow_neg, inv_mul_eq_div, div_le_iff₀ (zpow_pos hlam2_pos m)]
    rw [_root_.zpow_add_one₀ (ne_of_gt hlam2_pos)] at hpow_lt
    linarith
  have hden : 0 < lam_c ^ 2 - 1 := by linarith
  let t0 : unitInterval :=
    ⟨(y' - 1) / (lam_c ^ 2 - 1), div_nonneg (by linarith) (le_of_lt hden),
      (div_le_one hden).mpr (by linarith)⟩
  have hJ_mem : h_c.1 (iPt y' (by linarith)) ∈ J := by
    refine ⟨t0, ?_⟩
    dsimp only [J_map, ContinuousMap.coe_mk]
    congr 1; apply UpperHalfPlane.ext
    rw [iPt_coe, iPt_coe]; congr 1; norm_cast
    show 1 + (y' - 1) / (lam_c ^ 2 - 1) * (lam_c ^ 2 - 1) = y'
    rw [div_mul_cancel₀ _ (ne_of_gt hden)]; ring
  have hcm_eq : (r * c ^ m).1.1 (h_c.1 (iPt y' (by linarith))) = (r.1 * h_c).1 w := by
    have hpow : (c ^ m).1 = h_c * (dilPSL lam_c (by linarith)) ^ m * h_c⁻¹ := by
      have : (c ^ m).1 = c.1 ^ m := rfl
      rw [this, hc_eq, conj_zpow]
    change r.1.1 ((c ^ m).1.1 (h_c.1 (iPt y' (by linarith)))) = r.1.1 (h_c.1 w)
    rw [hpow, psl_mul_apply, psl_mul_apply, psl_inv_mul_apply, dilPSL_zpow_iPt, hw_eq]
    congr 2; apply UpperHalfPlane.ext; rw [iPt_coe, iPt_coe]; congr 1; norm_cast
    dsimp only [y']
    rw [← mul_assoc, ← zpow_add₀ (ne_of_gt hlam2_pos), add_neg_cancel, zpow_zero, one_mul]
  refine ⟨r * c ^ m, ?_, ?_⟩
  · refine ⟨(r.1 * h_c).1 w, ⟨h_c.1 (iPt y' (by linarith)), Or.inr hJ_mem, hcm_eq⟩, Or.inl hzK⟩
  · change ((r.1 * (c ^ m).1) * h_c).1 '' L0 = (r.1 * h_c).1 '' L0
    rw [mul_assoc, psl_image_mul, hc_pres m, ← psl_image_mul]

-- Main theorem proof
theorem main_proof :
    ∀ (Γ : Subgroup PSL2R), IsFuchsianFree Γ →
    ∀ (p : HyperbolicSurface Γ) (x y : FundamentalGroup (HyperbolicSurface Γ) p)
      (z : C(S1, HyperbolicSurface Γ)),
      Function.Injective z →
      geomIntersection z (x * y) ≠ 0 →
      ∀ n : ℕ, geomIntersection z ((x * y) ^ n * (y * x)) ≠ 0 := by
  intro Γ hF p x y z hz_inj hxy_ne n
  obtain ⟨p₀, rfl⟩ := Quotient.exists_rep p
  set x' : Γ := deck hF p₀ x
  set y' : Γ := deck hF p₀ y
  set g : Γ := deck hF p₀ (x * y)
  have hg_eq : g = y' * x' := deck_mul hF p₀ x y
  have hyx_eq : deck hF p₀ (y * x) = x' * g * x'⁻¹ := by
    have h1 : deck hF p₀ (y * x) = x' * y' := deck_mul hF p₀ y x
    rw [h1, hg_eq]; group
  -- Case n = 0: deck (y * x) is conjugate to deck (x * y), so RepresentsLoop coincides!
  cases n with
  | zero =>
    rw [pow_zero, one_mul]
    intro h0
    apply hxy_ne
    rw [geomIntersection_eq_zero_iff] at h0 ⊢
    obtain ⟨ζ, hζ, γ, hγ, hdisj⟩ := h0
    refine ⟨ζ, hζ, γ, ?_, hdisj⟩
    exact representsLoop_of_conj_deck hF p₀ (y * x) (x * y) x' hyx_eq γ hγ
  | succ m =>
    set n1 : ℕ := m + 1
    have hn1 : 1 ≤ n1 := Nat.succ_pos m
    -- Step A: Lift z to a periodic lift f_z with deck element c, and prove c is hyperbolic!
    obtain ⟨z₀, hz₀⟩ := Quotient.exists_rep (z 0)
    obtain ⟨f_z, c, hf_zp, hf_zeq, _⟩ := periodic_lift hF z z₀ hz₀
    have hz_desc : descendLoop Γ f_z c hf_zeq = z := by
      ext s; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective s; exact hf_zp t
    have hc_hyp : ∃ (h_c : PSL2R) (lam_c : ℝ) (hlam_c : 1 < lam_c),
        c.1 = h_c * dilPSL lam_c (by linarith) * h_c⁻¹ := by
      rcases psl_classify hF c with hc1 | ⟨h, ε, hε, hpar⟩ | hhyp
      · -- Rule out c = 1 by replacing z with a constant loop avoiding a canonical curve for x*y
        exfalso; apply hxy_ne; rw [geomIntersection_eq_zero_iff]
        rcases psl_classify hF g with hg1 | ⟨h_g, ε_g, hε_g, hpar_g⟩ | ⟨h_g, lam_g, hlam_g, hhyp_g⟩
        · obtain ⟨w, hw⟩ := exists_not_mem_orbit hF p₀
          let f_w : C(ℝ, UpperHalfPlane) := ContinuousMap.const ℝ w
          have hfw : ∀ t : ℝ, f_w (t + 1) = c.1.1 (f_w t) := fun _ => by rw [hc1]; rfl
          let f_p : C(ℝ, UpperHalfPlane) := ContinuousMap.const ℝ p₀
          have hfp : ∀ t : ℝ, f_p (t + 1) = (1 * g * 1⁻¹).1.1 (f_p t) :=
            fun _ => by rw [hg1]; simp; rfl
          refine ⟨descendLoop Γ f_w c hfw, ?_, descendLoop Γ f_p _ hfp,
            representsLoop_of_equivariant hF p₀ (x * y) 1 f_p hfp, ?_⟩
          · rw [← hz_desc]; exact freelyHomotopic_of_equivariant hF f_z f_w c hf_zeq hfw
          · intro s t heq
            obtain ⟨s', rfl⟩ := QuotientAddGroup.mk_surjective s
            obtain ⟨t', rfl⟩ := QuotientAddGroup.mk_surjective t
            change proj Γ w = proj Γ p₀ at heq
            obtain ⟨r, hr⟩ := proj_eq_iff.mp heq
            exact hw r hr
        · let Γ' := Γ.map (MulAut.conj h_g⁻¹).toMonoidHom
          have hF' : IsFuchsianFree Γ' := isFuchsianFree_conj hF h_g⁻¹
          have hT' : transPSL ∈ Γ' := by
            have hT_pow : transPSL ^ ε_g ∈ Γ' :=
              ⟨g.1, g.2, by change h_g⁻¹ * g.1 * h_g = transPSL ^ ε_g; rw [hpar_g]; group⟩
            rcases hε_g with rfl | rfl
            · simpa using hT_pow
            · simpa using Γ'.inv_mem hT_pow
          let horo : C(ℝ, UpperHalfPlane) :=
            ⟨fun t => h_g.1 ⟨(((ε_g : ℝ) * t : ℝ) : ℂ) + Complex.I, by simp⟩,
              (continuous_psl h_g).comp (by
                rw [continuous_induced_rng]
                exact (Complex.continuous_ofReal.comp
            (continuous_const.mul continuous_id)).add continuous_const)⟩
          have hhoro : ∀ t : ℝ, horo (t + 1) = (1 * g * 1⁻¹).1.1 (horo t) := by
            intro t; dsimp only [horo, ContinuousMap.coe_mk]
            rw [one_mul, inv_one, mul_one, hpar_g, psl_mul_apply, psl_mul_apply, psl_inv_mul_apply]
            congr 1; apply UpperHalfPlane.ext; rw [transPSL_zpow_apply]; push_cast; ring
          let u_horo : C(ℝ, UpperHalfPlane) :=
            ⟨fun t => h_g⁻¹.1 (horo t), (continuous_psl h_g⁻¹).comp horo.continuous⟩
          have hu_horo : ∀ t : ℝ, u_horo (t + 1) = (⟨transPSL ^ ε_g, by
              exact ⟨g.1, g.2, by
                change h_g⁻¹ * g.1 * h_g = transPSL ^ ε_g; rw [hpar_g]; group⟩⟩ : Γ').1.1
              (u_horo t) := by
            intro t; dsimp only [u_horo, ContinuousMap.coe_mk, horo]
            rw [psl_inv_mul_apply, psl_inv_mul_apply]
            apply UpperHalfPlane.ext; rw [transPSL_zpow_apply]; push_cast; ring
          obtain ⟨M, hM_pos, hM⟩ := shimizu_curve_im_bound hF' hT' u_horo _ hu_horo
          let w : UpperHalfPlane := h_g.1 (iPt (M + 1) (by linarith))
          let f_w : C(ℝ, UpperHalfPlane) := ContinuousMap.const ℝ w
          have hfw : ∀ t : ℝ, f_w (t + 1) = c.1.1 (f_w t) := fun _ => by rw [hc1]; rfl
          refine ⟨descendLoop Γ f_w c hfw, ?_, descendLoop Γ horo _ hhoro,
            representsLoop_of_equivariant hF p₀ (x * y) 1 horo hhoro, ?_⟩
          · rw [← hz_desc]; exact freelyHomotopic_of_equivariant hF f_z f_w c hf_zeq hfw
          · intro s t heq
            obtain ⟨s', rfl⟩ := QuotientAddGroup.mk_surjective s
            obtain ⟨t', rfl⟩ := QuotientAddGroup.mk_surjective t
            change proj Γ w = proj Γ (horo t') at heq
            obtain ⟨r, hr⟩ := proj_eq_iff.mp heq
            let r' : Γ' := ⟨h_g⁻¹ * r.1 * h_g, ⟨r.1, r.2, rfl⟩⟩
            have h1 : r'.1.1 (u_horo t') = iPt (M + 1) (by linarith) := by
              dsimp only [r', u_horo, ContinuousMap.coe_mk]
              rw [psl_mul_apply, psl_mul_apply, psl_mul_inv_apply, hr]
              dsimp only [w]; rw [psl_inv_mul_apply]
            have h2 := hM r' t'
            rw [h1] at h2
            have him : (iPt (M + 1) (by linarith)).im = M + 1 := by simp [iPt]
            linarith
        · let Zg_orb : Set (Set UpperHalfPlane) := {L | ∃ r : Γ, L = (r.1 * h_g).1 '' L0}
          obtain ⟨w, hw⟩ := exists_not_mem_locally_finite_geods (Z := Zg_orb)
            (fun L ⟨r, hr⟩ => ⟨r.1 * h_g, hr.symm⟩)
            (axis_orbit_locally_finite hF hlam_g hhyp_g)
          let f_w : C(ℝ, UpperHalfPlane) := ContinuousMap.const ℝ w
          have hfw : ∀ t : ℝ, f_w (t + 1) = c.1.1 (f_w t) := fun _ => by rw [hc1]; rfl
          have hlam_pos : 0 < lam_g := by linarith
          let f_g : C(ℝ, UpperHalfPlane) :=
            ⟨fun t => h_g.1 (iPt (lam_g ^ (2 * t)) (Real.rpow_pos_of_pos hlam_pos (2 * t))),
              (continuous_psl h_g).comp (by
                rw [continuous_induced_rng]
                exact (Complex.continuous_ofReal.comp
                  ((Real.continuous_const_rpow (ne_of_gt hlam_pos)).comp
                    (continuous_const.mul continuous_id))).mul continuous_const)⟩
          have hfg : ∀ t : ℝ, f_g (t + 1) = (1 * g * 1⁻¹).1.1 (f_g t) := by
            intro t; dsimp only [f_g, ContinuousMap.coe_mk]
            rw [one_mul, inv_one, mul_one, hhyp_g, psl_mul_apply, psl_mul_apply, psl_inv_mul_apply]
            congr 1; apply UpperHalfPlane.ext
            rw [dilPSL_smul_coe, iPt_coe, iPt_coe]
            have hpow : lam_g ^ (2 * (t + 1)) = lam_g ^ 2 * lam_g ^ (2 * t) := by
              rw [show 2 * (t + 1) = 2 + 2 * t by ring, Real.rpow_add hlam_pos, Real.rpow_two]
            rw [hpow]; push_cast; ring
          refine ⟨descendLoop Γ f_w c hfw, ?_, descendLoop Γ f_g _ hfg,
            representsLoop_of_equivariant hF p₀ (x * y) 1 f_g hfg, ?_⟩
          · rw [← hz_desc]; exact freelyHomotopic_of_equivariant hF f_z f_w c hf_zeq hfw
          · intro s t heq
            obtain ⟨s', rfl⟩ := QuotientAddGroup.mk_surjective s
            obtain ⟨t', rfl⟩ := QuotientAddGroup.mk_surjective t
            change proj Γ w = proj Γ (f_g t') at heq
            obtain ⟨r, hr⟩ := proj_eq_iff.mp heq
            exact hw ((r.1 * h_g).1 '' L0) ⟨r, rfl⟩
              ⟨iPt (lam_g ^ (2 * t')) (Real.rpow_pos_of_pos hlam_pos (2 * t')),
                iPt_mem_L0 _ _, by rw [psl_mul_apply]; exact hr⟩
      · -- Rule out c parabolic using shimizu_im_le!
        exfalso; apply hxy_ne; rw [geomIntersection_eq_zero_iff]
        obtain ⟨f_g, hfg⟩ := canonical_equivariant_curve hF g
        let Γ' := Γ.map (MulAut.conj h⁻¹).toMonoidHom
        have hF' : IsFuchsianFree Γ' := isFuchsianFree_conj hF h⁻¹
        have hT' : transPSL ∈ Γ' := by
          have hT_pow : transPSL ^ ε ∈ Γ' :=
            ⟨c.1, c.2, by change h⁻¹ * c.1 * h = transPSL ^ ε; rw [hpar]; group⟩
          rcases hε with rfl | rfl
          · simpa using hT_pow
          · simpa using Γ'.inv_mem hT_pow
        let u_g : C(ℝ, UpperHalfPlane) :=
          ⟨fun t => h⁻¹.1 (f_g t), (continuous_psl h⁻¹).comp f_g.continuous⟩
        let g' : Γ' := ⟨h⁻¹ * g.1 * h, ⟨g.1, g.2, rfl⟩⟩
        have hu_g : ∀ t : ℝ, u_g (t + 1) = g'.1.1 (u_g t) := by
          intro t; dsimp only [u_g, g', ContinuousMap.coe_mk]
          rw [hfg t, psl_mul_apply, psl_mul_apply, psl_mul_inv_apply]
        obtain ⟨M, hM_pos, hM⟩ := shimizu_curve_im_bound hF' hT' u_g g' hu_g
        let horo : C(ℝ, UpperHalfPlane) :=
          ⟨fun t => h.1 ⟨(((ε : ℝ) * t : ℝ) : ℂ) + ((M + 1 : ℝ) : ℂ) * Complex.I, by
              simp [show 0 < M + 1 by linarith]⟩,
            (continuous_psl h).comp (by
              rw [continuous_induced_rng]
              exact (Complex.continuous_ofReal.comp
            (continuous_const.mul continuous_id)).add continuous_const)⟩
        have hhoro : ∀ t : ℝ, horo (t + 1) = c.1.1 (horo t) := by
          intro t; dsimp only [horo, ContinuousMap.coe_mk]
          rw [hpar, psl_mul_apply, psl_mul_apply, psl_inv_mul_apply]
          congr 1; apply UpperHalfPlane.ext; rw [transPSL_zpow_apply]; push_cast; ring
        have hfg1 : ∀ t : ℝ, f_g (t + 1) = (1 * g * 1⁻¹).1.1 (f_g t) := fun t => by
          rw [one_mul, inv_one, mul_one]; exact hfg t
        refine ⟨descendLoop Γ horo c hhoro, ?_, descendLoop Γ f_g _ hfg1,
          representsLoop_of_equivariant hF p₀ (x * y) 1 f_g hfg1, ?_⟩
        · rw [← hz_desc]; exact freelyHomotopic_of_equivariant hF f_z horo c hf_zeq hhoro
        · intro s t heq
          obtain ⟨s', rfl⟩ := QuotientAddGroup.mk_surjective s
          obtain ⟨t', rfl⟩ := QuotientAddGroup.mk_surjective t
          change proj Γ (horo s') = proj Γ (f_g t') at heq
          obtain ⟨r, hr⟩ := proj_eq_iff.mp heq
          let r' : Γ' := ⟨h⁻¹ * r.1 * h, ⟨r.1, r.2, rfl⟩⟩
          have h1 : r'.1.1 (u_g t') = ⟨(((ε : ℝ) * s' : ℝ) : ℂ) + ((M + 1 : ℝ) : ℂ) * Complex.I, by
              simp [show 0 < M + 1 by linarith]⟩ := by
            dsimp only [r', u_g, ContinuousMap.coe_mk]
            rw [psl_mul_apply, psl_mul_apply, psl_mul_inv_apply, hr]
            dsimp only [horo, ContinuousMap.coe_mk]; rw [psl_inv_mul_apply]
          have h2 := hM r' t'
          rw [h1] at h2
          have him : (⟨(((ε : ℝ) * s' : ℝ) : ℂ) + ((M + 1 : ℝ) : ℂ) * Complex.I, by
              simp [show 0 < M + 1 by linarith]⟩ : UpperHalfPlane).im = M + 1 := by simp
          linarith
      · exact hhyp
    obtain ⟨h_c, lam_c, hlam_c, hc_eq⟩ := hc_hyp
    have hlam_c_pos : 0 < lam_c := by linarith
    -- Step B: Define the pairwise disjoint, locally finite, Γ-invariant geodesic family Z
    let Z : Set (Set UpperHalfPlane) := {L | ∃ r : Γ, L = (r.1 * h_c).1 '' L0}
    have hZ_geod : ∀ L ∈ Z, ∃ h : PSL2R, h.1 '' L0 = L := fun L ⟨r, hr⟩ => ⟨r.1 * h_c, hr.symm⟩
    have hZ_inv : ∀ a ∈ Γ, ∀ L ∈ Z, a.1 '' L ∈ Z := by
      rintro a ha _ ⟨r, rfl⟩
      refine ⟨⟨a, ha⟩ * r, ?_⟩
      change a.1 '' ((r.1 * h_c).1 '' L0) = ((a * r.1) * h_c).1 '' L0
      rw [mul_assoc, ← psl_image_mul]
    have hZ_locfin : ∀ K : Set UpperHalfPlane, IsCompact K → {L ∈ Z | (L ∩ K).Nonempty}.Finite :=
      axis_orbit_locally_finite hF hlam_c hc_eq
    have hZ_disj : ∀ L₁ ∈ Z, ∀ L₂ ∈ Z, L₁ ≠ L₂ → Disjoint L₁ L₂ := by
      rintro _ ⟨r₁, rfl⟩ _ ⟨r₂, rfl⟩ hne
      rw [Set.disjoint_iff_inter_eq_empty]
      by_contra hinter
      have hne_int : ((r₁.1 * h_c).1 '' L0 ∩ (r₂.1 * h_c).1 '' L0).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr hinter
      let g₁ : C(ℝ, UpperHalfPlane) :=
        ⟨fun t => r₁.1.1 (f_z t), (continuous_psl r₁.1).comp f_z.continuous⟩
      let g₂ : C(ℝ, UpperHalfPlane) :=
        ⟨fun t => r₂.1.1 (f_z t), (continuous_psl r₂.1).comp f_z.continuous⟩
      have hg₁ : ∀ t : ℝ, g₁ (t + 1) =
          ((r₁.1 * h_c) * dilPSL lam_c (by linarith) * (r₁.1 * h_c)⁻¹).1 (g₁ t) := by
        intro t; dsimp only [g₁, ContinuousMap.coe_mk]
        rw [hf_zeq t, ← psl_mul_apply, ← psl_mul_apply]
        have : r₁.1 * c.1 = (r₁.1 * h_c) * dilPSL lam_c (by linarith) * (r₁.1 * h_c)⁻¹ * r₁.1 := by
          rw [hc_eq]; group
        rw [this]
      have hg₂ : ∀ t : ℝ, g₂ (t + 1) =
          ((r₂.1 * h_c) * dilPSL lam_c (by linarith) * (r₂.1 * h_c)⁻¹).1 (g₂ t) := by
        intro t; dsimp only [g₂, ContinuousMap.coe_mk]
        rw [hf_zeq t, ← psl_mul_apply, ← psl_mul_apply]
        have : r₂.1 * c.1 = (r₂.1 * h_c) * dilPSL lam_c (by linarith) * (r₂.1 * h_c)⁻¹ * r₂.1 := by
          rw [hc_eq]; group
        rw [this]
      obtain ⟨s, t, hst⟩ := hyperbolic_lifts_intersect disk_crossing
        (r₁.1 * h_c) (r₂.1 * h_c) lam_c lam_c hlam_c hlam_c hne hne_int g₁ g₂ hg₁ hg₂
      have hzst : z (s : S1) = z (t : S1) := by
        rw [← hf_zp s, ← hf_zp t, ← proj_smul r₁ (f_z s), ← proj_smul r₂ (f_z t)]
        exact congrArg (proj Γ) hst
      have hS1_eq : (s : S1) = (t : S1) := hz_inj hzst
      have hsub := QuotientAddGroup.eq.mp hS1_eq
      rw [AddSubgroup.mem_zmultiples_iff] at hsub
      obtain ⟨k_int, hk_int⟩ := hsub
      simp only [zsmul_eq_mul, mul_one] at hk_int
      have hs_eq : s = t + ((-k_int : ℤ) : ℝ) := by push_cast; linarith
      have hfz_s : f_z s = (c ^ (-k_int)).1.1 (f_z t) := by
        rw [hs_eq]; exact equivariant_zpow f_z c hf_zeq (-k_int) t
      have hfix : (r₂⁻¹ * r₁ * c ^ (-k_int)).1.1 (f_z t) = f_z t := by
        change r₂⁻¹.1.1 (r₁.1.1 ((c ^ (-k_int)).1.1 (f_z t))) = f_z t
        rw [← hfz_s]
        change r₂⁻¹.1.1 (g₁ s) = f_z t
        rw [hst]; dsimp only [g₂, ContinuousMap.coe_mk]
        change r₂.1⁻¹.1 (r₂.1.1 (f_z t)) = f_z t; rw [psl_inv_mul_apply]
      have h1 : r₂⁻¹ * r₁ * c ^ (-k_int) = 1 := by
        by_contra hne1; exact no_fixed_point_of_fuchsian hF hne1 (f_z t) hfix
      have hr1_eq : r₁ = r₂ * c ^ k_int := by
        calc r₁ = r₂ * (r₂⁻¹ * r₁ * c ^ (-k_int)) * c ^ k_int := by group
          _ = r₂ * 1 * c ^ k_int := by rw [h1]
          _ = r₂ * c ^ k_int := by group
      apply hne
      rw [hr1_eq]
      have hpow : (c ^ k_int).1 = h_c * (dilPSL lam_c (by linarith)) ^ k_int * h_c⁻¹ := by
        have : (c ^ k_int).1 = c.1 ^ k_int := rfl
        rw [this, hc_eq, conj_zpow]
      change ((r₂.1 * (c ^ k_int).1) * h_c).1 '' L0 = (r₂.1 * h_c).1 '' L0
      rw [hpow, show r₂.1 * (h_c * dilPSL lam_c (by linarith) ^ k_int * h_c⁻¹) * h_c =
          (r₂.1 * h_c) * dilPSL lam_c (by linarith) ^ k_int by group,
        psl_image_mul, dilPSL_zpow_preserves_L0]
    -- Geodesic representative f_c for z
    let f_c : C(ℝ, UpperHalfPlane) :=
      ⟨fun t => h_c.1 (iPt (lam_c ^ (2 * t)) (Real.rpow_pos_of_pos hlam_c_pos (2 * t))),
        (continuous_psl h_c).comp (by
          rw [continuous_induced_rng]
          exact (Complex.continuous_ofReal.comp
            ((Real.continuous_const_rpow (ne_of_gt hlam_c_pos)).comp
              (continuous_const.mul continuous_id))).mul continuous_const)⟩
    have hfc : ∀ t : ℝ, f_c (t + 1) = c.1.1 (f_c t) := by
      intro t; dsimp only [f_c, ContinuousMap.coe_mk]
      rw [hc_eq, psl_mul_apply, psl_mul_apply, psl_inv_mul_apply]
      congr 1; apply UpperHalfPlane.ext
      rw [dilPSL_smul_coe, iPt_coe, iPt_coe]
      have hpow : lam_c ^ (2 * (t + 1)) = lam_c ^ 2 * lam_c ^ (2 * t) := by
        rw [show 2 * (t + 1) = 2 + 2 * t by ring, Real.rpow_add hlam_c_pos, Real.rpow_two]
      rw [hpow]; push_cast; ring
    have hfc_hom : FreelyHomotopic z (descendLoop Γ f_c c hfc) := by
      rw [← hz_desc]; exact freelyHomotopic_of_equivariant hF f_z f_c c hf_zeq hfc
    -- Step C: Show g = deck (x * y) is hyperbolic AND Z_g is nonempty!
    have hg_hyp_and_Zg : ∃ (h_g : PSL2R) (lam_g : ℝ) (hlam_g : 1 < lam_g),
        g.1 = h_g * dilPSL lam_g (by linarith) * h_g⁻¹ ∧
        {L ∈ Z | (L ∩ h_g.1 '' L0).Nonempty ∧ L ≠ h_g.1 '' L0}.Nonempty := by
      rcases psl_classify hF g with hg1 | ⟨h_g, ε_g, hε_g, hpar_g⟩ | ⟨h_g, lam_g, hlam_g, hhyp_g⟩
      · -- Rule out g = 1
        exfalso; apply hxy_ne; rw [geomIntersection_eq_zero_iff]
        obtain ⟨w, hw⟩ := exists_not_mem_locally_finite_geods hZ_geod hZ_locfin
        let f_w : C(ℝ, UpperHalfPlane) := ContinuousMap.const ℝ w
        have hfw : ∀ t : ℝ, f_w (t + 1) = (1 * g * 1⁻¹).1.1 (f_w t) :=
          fun _ => by rw [hg1]; simp; rfl
        refine ⟨descendLoop Γ f_c c hfc, hfc_hom, descendLoop Γ f_w _ hfw,
          representsLoop_of_equivariant hF p₀ (x * y) 1 f_w hfw, ?_⟩
        intro s t heq
        obtain ⟨s', rfl⟩ := QuotientAddGroup.mk_surjective s
        obtain ⟨t', rfl⟩ := QuotientAddGroup.mk_surjective t
        change proj Γ (f_c s') = proj Γ w at heq
        obtain ⟨r, hr⟩ := proj_eq_iff.mp heq.symm
        exact hw ((r.1 * h_c).1 '' L0) ⟨r, rfl⟩
          ⟨iPt (lam_c ^ (2 * s')) (Real.rpow_pos_of_pos hlam_c_pos (2 * s')),
            iPt_mem_L0 _ _, by rw [psl_mul_apply]; exact hr⟩
      · -- Rule out g parabolic via shimizu_im_le on f_c
        exfalso; apply hxy_ne; rw [geomIntersection_eq_zero_iff]
        let Γ' := Γ.map (MulAut.conj h_g⁻¹).toMonoidHom
        have hF' : IsFuchsianFree Γ' := isFuchsianFree_conj hF h_g⁻¹
        have hT' : transPSL ∈ Γ' := by
          have hT_pow : transPSL ^ ε_g ∈ Γ' :=
            ⟨g.1, g.2, by change h_g⁻¹ * g.1 * h_g = transPSL ^ ε_g; rw [hpar_g]; group⟩
          rcases hε_g with rfl | rfl
          · simpa using hT_pow
          · simpa using Γ'.inv_mem hT_pow
        let u_c : C(ℝ, UpperHalfPlane) :=
          ⟨fun t => h_g⁻¹.1 (f_c t), (continuous_psl h_g⁻¹).comp f_c.continuous⟩
        let c' : Γ' := ⟨h_g⁻¹ * c.1 * h_g, ⟨c.1, c.2, rfl⟩⟩
        have hu_c : ∀ t : ℝ, u_c (t + 1) = c'.1.1 (u_c t) := by
          intro t; dsimp only [u_c, c', ContinuousMap.coe_mk]
          rw [hfc t, psl_mul_apply, psl_mul_apply, psl_mul_inv_apply]
        obtain ⟨M, hM_pos, hM⟩ := shimizu_curve_im_bound hF' hT' u_c c' hu_c
        let horo : C(ℝ, UpperHalfPlane) :=
          ⟨fun t => h_g.1 ⟨(((ε_g : ℝ) * t : ℝ) : ℂ) + ((M + 1 : ℝ) : ℂ) * Complex.I, by
              simp [show 0 < M + 1 by linarith]⟩,
            (continuous_psl h_g).comp (by
              rw [continuous_induced_rng]
              exact (Complex.continuous_ofReal.comp
            (continuous_const.mul continuous_id)).add continuous_const)⟩
        have hhoro : ∀ t : ℝ, horo (t + 1) = (1 * g * 1⁻¹).1.1 (horo t) := by
          intro t; dsimp only [horo, ContinuousMap.coe_mk]
          rw [one_mul, inv_one, mul_one, hpar_g, psl_mul_apply, psl_mul_apply, psl_inv_mul_apply]
          congr 1; apply UpperHalfPlane.ext; rw [transPSL_zpow_apply]; push_cast; ring
        refine ⟨descendLoop Γ f_c c hfc, hfc_hom, descendLoop Γ horo _ hhoro,
          representsLoop_of_equivariant hF p₀ (x * y) 1 horo hhoro, ?_⟩
        intro s t heq
        obtain ⟨s', rfl⟩ := QuotientAddGroup.mk_surjective s
        obtain ⟨t', rfl⟩ := QuotientAddGroup.mk_surjective t
        change proj Γ (f_c s') = proj Γ (horo t') at heq
        obtain ⟨r, hr⟩ := proj_eq_iff.mp heq.symm
        let r' : Γ' := ⟨h_g⁻¹ * r.1 * h_g, ⟨r.1, r.2, rfl⟩⟩
        have h1 : r'.1.1 (u_c s') = ⟨(((ε_g : ℝ) * t' : ℝ) : ℂ) + ((M + 1 : ℝ) : ℂ) * Complex.I, by
            simp [show 0 < M + 1 by linarith]⟩ := by
          dsimp only [r', u_c, ContinuousMap.coe_mk]
          rw [psl_mul_apply, psl_mul_apply, psl_mul_inv_apply, hr]
          dsimp only [horo, ContinuousMap.coe_mk]; rw [psl_inv_mul_apply]
        have h2 := hM r' s'
        rw [h1] at h2
        have him : (⟨(((ε_g : ℝ) * t' : ℝ) : ℂ) + ((M + 1 : ℝ) : ℂ) * Complex.I, by
            simp [show 0 < M + 1 by linarith]⟩ : UpperHalfPlane).im = M + 1 := by simp
        linarith
      · refine ⟨h_g, lam_g, hlam_g, hhyp_g, ?_⟩
        by_contra hZg_empty
        have hno_cross : ∀ L ∈ Z, (L ∩ h_g.1 '' L0).Nonempty → L = h_g.1 '' L0 := by
          intro L hL hint; by_contra hne; exact hZg_empty ⟨L, hL, hint, hne⟩
        apply hxy_ne; rw [geomIntersection_eq_zero_iff]
        by_cases hax_mem : h_g.1 '' L0 ∈ Z
        · -- Subcase: axis_g ∈ Z -> thin wedge curve avoids ⋃ Z!
          let Z' : Set (Set UpperHalfPlane) := (fun L => h_g⁻¹.1 '' L) '' Z
          have hL0_Z' : L0 ∈ Z' := ⟨h_g.1 '' L0, hax_mem, psl_inv_image_image h_g L0⟩
          have hZ'_geod : ∀ L ∈ Z', ∃ h : PSL2R, h.1 '' L0 = L := by
            rintro _ ⟨L, hL, rfl⟩
            obtain ⟨h, rfl⟩ := hZ_geod L hL; exact ⟨h_g⁻¹ * h, psl_image_mul _ _ _⟩
          have hZ'_disj : ∀ L₁ ∈ Z', ∀ L₂ ∈ Z', L₁ ≠ L₂ → Disjoint L₁ L₂ := by
            rintro _ ⟨L₁, hL₁, rfl⟩ _ ⟨L₂, hL₂, rfl⟩ hne
            rw [Set.disjoint_left]; rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
            exact Set.disjoint_left.mp (hZ_disj L₁ hL₁ L₂ hL₂ fun h => hne (h ▸ rfl)) ha
              (h_g⁻¹.1.injective hab ▸ hb)
          have hZ'_locfin : ∀ K : Set UpperHalfPlane, IsCompact K →
              {L ∈ Z' | (L ∩ K).Nonempty}.Finite := by
            intro K hK
            refine ((hZ_locfin (h_g.1 '' K) (hK.image (continuous_psl h_g))).image
              (fun L => h_g⁻¹.1 '' L)).subset ?_
            rintro _ ⟨⟨L, hL, rfl⟩, ⟨z, ⟨a, ha, rfl⟩, hzK⟩⟩
            exact ⟨L, ⟨hL, ⟨a, ha, ⟨h_g⁻¹.1 a, hzK, psl_mul_inv_apply h_g a⟩⟩⟩, rfl⟩
          have hZ'_g : ∀ (m : ℤ) (L : Set UpperHalfPlane), L ∈ Z' →
              ((dilPSL lam_g (by linarith)) ^ m).1 '' L ∈ Z' := by
            rintro m _ ⟨L, hL, rfl⟩
            refine ⟨(g ^ m).1.1 '' L, hZ_inv (g ^ m).1 (g ^ m).2 L hL, ?_⟩
            have hpow : (g ^ m).1 = h_g * (dilPSL lam_g (by linarith)) ^ m * h_g⁻¹ := by
              have : (g ^ m).1 = g.1 ^ m := rfl; rw [this, hhyp_g, conj_zpow]
            dsimp only; rw [hpow, psl_image_mul, psl_image_mul, psl_inv_image_image]
          obtain ⟨f_w', hfw'_eq, hfw'_not, _⟩ :=
            thin_wedge_equivariant hZ'_geod hZ'_disj hZ'_locfin hL0_Z' hlam_g (by linarith) hZ'_g
          let f_g : C(ℝ, UpperHalfPlane) :=
            ⟨fun t => h_g.1 (f_w' t), (continuous_psl h_g).comp f_w'.continuous⟩
          have hfg : ∀ t : ℝ, f_g (t + 1) = (1 * g * 1⁻¹).1.1 (f_g t) := by
            intro t; dsimp only [f_g, ContinuousMap.coe_mk]
            rw [one_mul, inv_one, mul_one, hfw'_eq t, hhyp_g,
              psl_mul_apply, psl_mul_apply, psl_inv_mul_apply]
          refine ⟨descendLoop Γ f_c c hfc, hfc_hom, descendLoop Γ f_g _ hfg,
            representsLoop_of_equivariant hF p₀ (x * y) 1 f_g hfg, ?_⟩
          intro s t heq
          obtain ⟨s', rfl⟩ := QuotientAddGroup.mk_surjective s
          obtain ⟨t', rfl⟩ := QuotientAddGroup.mk_surjective t
          change proj Γ (f_c s') = proj Γ (f_g t') at heq
          obtain ⟨r, hr⟩ := proj_eq_iff.mp heq.symm
          have hmemZ : f_g t' ∈ (r.1 * h_c).1 '' L0 :=
            ⟨iPt (lam_c ^ (2 * s')) (Real.rpow_pos_of_pos hlam_c_pos (2 * s')),
              iPt_mem_L0 _ _, by rw [psl_mul_apply]; exact hr⟩
          exact hfw'_not (h_g⁻¹.1 '' ((r.1 * h_c).1 '' L0)) ⟨_, ⟨r, rfl⟩, rfl⟩ t'
            ⟨f_g t', hmemZ, psl_inv_mul_apply h_g (f_w' t')⟩
        · -- Subcase: axis_g ∉ Z -> axis_g itself avoids ⋃ Z!
          have hlam_pos : 0 < lam_g := by linarith
          let f_g : C(ℝ, UpperHalfPlane) :=
            ⟨fun t => h_g.1 (iPt (lam_g ^ (2 * t)) (Real.rpow_pos_of_pos hlam_pos (2 * t))),
              (continuous_psl h_g).comp (by
                rw [continuous_induced_rng]
                exact (Complex.continuous_ofReal.comp
                  ((Real.continuous_const_rpow (ne_of_gt hlam_pos)).comp
                    (continuous_const.mul continuous_id))).mul continuous_const)⟩
          have hfg : ∀ t : ℝ, f_g (t + 1) = (1 * g * 1⁻¹).1.1 (f_g t) := by
            intro t; dsimp only [f_g, ContinuousMap.coe_mk]
            rw [one_mul, inv_one, mul_one, hhyp_g, psl_mul_apply, psl_mul_apply, psl_inv_mul_apply]
            congr 1; apply UpperHalfPlane.ext
            rw [dilPSL_smul_coe, iPt_coe, iPt_coe]
            have hpow : lam_g ^ (2 * (t + 1)) = lam_g ^ 2 * lam_g ^ (2 * t) := by
              rw [show 2 * (t + 1) = 2 + 2 * t by ring, Real.rpow_add hlam_pos, Real.rpow_two]
            rw [hpow]; push_cast; ring
          refine ⟨descendLoop Γ f_c c hfc, hfc_hom, descendLoop Γ f_g _ hfg,
            representsLoop_of_equivariant hF p₀ (x * y) 1 f_g hfg, ?_⟩
          intro s t heq
          obtain ⟨s', rfl⟩ := QuotientAddGroup.mk_surjective s
          obtain ⟨t', rfl⟩ := QuotientAddGroup.mk_surjective t
          change proj Γ (f_c s') = proj Γ (f_g t') at heq
          obtain ⟨r, hr⟩ := proj_eq_iff.mp heq.symm
          have hmem1 : f_g t' ∈ (r.1 * h_c).1 '' L0 :=
            ⟨iPt (lam_c ^ (2 * s')) (Real.rpow_pos_of_pos hlam_c_pos (2 * s')),
              iPt_mem_L0 _ _, by rw [psl_mul_apply]; exact hr⟩
          have hmem2 : f_g t' ∈ h_g.1 '' L0 := ⟨_, iPt_mem_L0 _ _, rfl⟩
          exact hax_mem (hno_cross _ ⟨r, rfl⟩ ⟨f_g t', hmem1, hmem2⟩ ▸ ⟨r, rfl⟩)
    obtain ⟨h_g, lam_g, hlam_g, hhyp_g, hZg_ne⟩ := hg_hyp_and_Zg
    -- Step D: Assume for contradiction geomIntersection z ((x * y)^n1 * (y * x)) = 0
    intro h0
    rw [geomIntersection_eq_zero_iff] at h0
    obtain ⟨ζ, hζ, γ, hγ, hdisj_ζγ⟩ := h0
    obtain ⟨f_ζ, hf_ζp, hf_ζeq⟩ := free_homotopy_periodic_lift hF hζ f_z c hf_zp hf_zeq
    obtain ⟨f_γ0, hf_γ0p, hf_γ0eq⟩ :=
      representsLoop_periodic_lift hF p₀ ((x * y) ^ n1 * (y * x)) γ hγ
    -- Conjugate deck ((x*y)^n1 * (y*x)) by g^n1 to h_elem := g^n1 * (u⁻¹ * g * u)
    let u : Γ := x'⁻¹
    let h_elem : Γ := g ^ n1 * (u⁻¹ * g * u)
    have hdeck_eq : deck hF p₀ ((x * y) ^ n1 * (y * x)) = (g ^ n1)⁻¹ * h_elem * g ^ n1 := by
      have h1 : deck hF p₀ ((x * y) ^ n1 * (y * x)) =
          deck hF p₀ (y * x) * deck hF p₀ ((x * y) ^ n1) :=
        deck_mul hF p₀ ((x * y) ^ n1) (y * x)
      have h2 : deck hF p₀ ((x * y) ^ n1) = g ^ n1 := deck_pow hF p₀ (x * y) n1
      rw [h1, h2, hyx_eq]
      dsimp only [h_elem, u]; group
    let f_γ : C(ℝ, UpperHalfPlane) :=
      ⟨fun t => (g ^ n1).1.1 (f_γ0 t), (continuous_psl (g ^ n1).1).comp f_γ0.continuous⟩
    have hf_γp : ∀ t : ℝ, proj Γ (f_γ t) = γ (t : S1) := fun t =>
      (proj_smul (g ^ n1) (f_γ0 t)).trans (hf_γ0p t)
    have hf_γeq : ∀ t : ℝ, f_γ (t + 1) = h_elem.1.1 (f_γ t) := by
      intro t; dsimp only [f_γ, ContinuousMap.coe_mk]
      rw [hf_γ0eq t, hdeck_eq]
      change (g ^ n1 * ((g ^ n1)⁻¹ * h_elem * g ^ n1)).1.1 (f_γ0 t) = (h_elem * g ^ n1).1.1 (f_γ0 t)
      have : g ^ n1 * ((g ^ n1)⁻¹ * h_elem * g ^ n1) = h_elem * g ^ n1 := by group
      rw [this]
    have hdisj_lifts : ∀ (r : Γ) (s t : ℝ), r.1.1 (f_ζ s) ≠ f_γ t := by
      intro r s t heq
      apply hdisj_ζγ (s : S1) (t : S1)
      rw [← hf_ζp s, ← hf_γp t, ← proj_smul r (f_ζ s)]
      exact congrArg (proj Γ) heq
    -- Produce w ∉ ⋃ Z with ∀ L ∈ Z, ¬ Separates L w (h_elem • w)
    have hw_ex : ∃ w : UpperHalfPlane, (∀ L ∈ Z, w ∉ L) ∧
        (∀ L ∈ Z, ¬ Separates L w (h_elem.1.1 w)) := by
      rcases psl_classify hF h_elem with
        hh1 | ⟨h_h, ε_h, hε_h, hpar_h⟩ | ⟨h_h, lam_h, hlam_h, hhyp_h⟩
      · obtain ⟨w, hw⟩ := exists_not_mem_locally_finite_geods hZ_geod hZ_locfin
        refine ⟨w, hw, fun L _ hsep => ?_⟩
        rw [hh1] at hsep
        obtain ⟨h, _, ⟨hP, hN⟩ | ⟨hN, hP⟩⟩ := hsep
        · exact not_mem_pos_and_neg h hP hN
        · exact not_mem_pos_and_neg h hP hN
      · -- h_elem parabolic: shimizu_im_le bounds Im of all geodesics in h_h⁻¹ '' Z!
        let Γ' := Γ.map (MulAut.conj h_h⁻¹).toMonoidHom
        have hF' : IsFuchsianFree Γ' := isFuchsianFree_conj hF h_h⁻¹
        have hT' : transPSL ∈ Γ' := by
          have hT_pow : transPSL ^ ε_h ∈ Γ' :=
            ⟨h_elem.1, h_elem.2, by
              change h_h⁻¹ * h_elem.1 * h_h = transPSL ^ ε_h; rw [hpar_h]; group⟩
          rcases hε_h with rfl | rfl
          · simpa using hT_pow
          · simpa using Γ'.inv_mem hT_pow
        let u_c : C(ℝ, UpperHalfPlane) :=
          ⟨fun t => h_h⁻¹.1 (f_c t), (continuous_psl h_h⁻¹).comp f_c.continuous⟩
        let c' : Γ' := ⟨h_h⁻¹ * c.1 * h_h, ⟨c.1, c.2, rfl⟩⟩
        have hu_c : ∀ t : ℝ, u_c (t + 1) = c'.1.1 (u_c t) := by
          intro t; dsimp only [u_c, c', ContinuousMap.coe_mk]
          rw [hfc t, psl_mul_apply, psl_mul_apply, psl_mul_inv_apply]
        obtain ⟨M, hM_pos, hM⟩ := shimizu_curve_im_bound hF' hT' u_c c' hu_c
        -- Every point of h_h⁻¹ '' L (L ∈ Z) has Im ≤ M!
        have hZ_im_le : ∀ L ∈ Z, ∀ z ∈ L, (h_h⁻¹.1 z).im ≤ M := by
          rintro _ ⟨r, rfl⟩ _ ⟨w0, hw0, rfl⟩
          let t0 : ℝ := Real.log w0.im / (2 * Real.log lam_c)
          have hlog_c : 0 < Real.log lam_c := Real.log_pos hlam_c
          have hfc_t0 : f_c t0 = h_c.1 w0 := by
            dsimp only [f_c, ContinuousMap.coe_mk]; congr 1
            apply UpperHalfPlane.ext; apply Complex.ext
            · have hw0' : w0.re = 0 := hw0; simp [iPt, hw0']
            · dsimp only [iPt]
              rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
                mul_one, zero_mul, add_zero, Real.rpow_def_of_pos hlam_c_pos]
              have : Real.log lam_c * (2 * t0) = Real.log w0.im := by
                dsimp only [t0]; field_simp [ne_of_gt hlog_c]
              rw [this, Real.exp_log w0.im_pos]; rfl
          let r' : Γ' := ⟨h_h⁻¹ * r.1 * h_h, ⟨r.1, r.2, rfl⟩⟩
          have hpt : h_h⁻¹.1 ((r.1 * h_c).1 w0) = r'.1.1 (u_c t0) := by
            dsimp only [r', u_c, ContinuousMap.coe_mk]
            rw [hfc_t0, psl_mul_apply, psl_mul_apply, psl_mul_apply, psl_mul_inv_apply]
          rw [hpt]; exact hM r' t0
        let w : UpperHalfPlane := h_h.1 (iPt (M + 1) (by linarith))
        refine ⟨w, ?_, ?_⟩
        · intro L hLZ hwL
          have hle := hZ_im_le L hLZ w hwL
          dsimp only [w] at hle; rw [psl_inv_mul_apply] at hle
          have him : (iPt (M + 1) (by linarith)).im = M + 1 := by simp [iPt]
          linarith
        · intro L hLZ hsep
          obtain ⟨h, hL⟩ := hZ_geod L hLZ
          let seg_h : C(unitInterval, UpperHalfPlane) :=
            ⟨fun t => h_h.1 ⟨(((t : ℝ) * (ε_h : ℝ) : ℝ) : ℂ) + ((M + 1 : ℝ) : ℂ) * Complex.I, by
                simp [show 0 < M + 1 by linarith]⟩,
              (continuous_psl h_h).comp (by
                rw [continuous_induced_rng]
                exact (Complex.continuous_ofReal.comp
                  (continuous_subtype_val.mul continuous_const)).add continuous_const)⟩
          have hconn : IsPreconnected (seg_h '' Set.univ) :=
            isPreconnected_univ.image seg_h seg_h.continuous.continuousOn
          have hdisj : Disjoint (seg_h '' Set.univ) (h.1 '' L0) := by
            rw [hL, Set.disjoint_left]
            rintro _ ⟨t, _, rfl⟩ hmem
            have hle := hZ_im_le L hLZ (seg_h t) hmem
            dsimp only [seg_h, ContinuousMap.coe_mk] at hle; rw [psl_inv_mul_apply] at hle
            have him : (⟨(((t : ℝ) * (ε_h : ℝ) : ℝ) : ℂ) + ((M + 1 : ℝ) : ℂ) * Complex.I, by
                simp [show 0 < M + 1 by linarith]⟩ : UpperHalfPlane).im = M + 1 := by simp
            linarith
          have h0_mem : w ∈ seg_h '' Set.univ := by
            refine ⟨0, Set.mem_univ _, ?_⟩
            dsimp only [seg_h, w, ContinuousMap.coe_mk]; congr 1; apply UpperHalfPlane.ext
            simp [iPt_coe]
          have h1_mem : h_elem.1.1 w ∈ seg_h '' Set.univ := by
            refine ⟨1, Set.mem_univ _, ?_⟩
            dsimp only [seg_h, w, ContinuousMap.coe_mk]
            rw [hpar_h, psl_mul_apply, psl_mul_apply, psl_inv_mul_apply]
            congr 1; apply UpperHalfPlane.ext; rw [transPSL_zpow_apply, iPt_coe]; simp; ring
          rw [separates_iff_of_eq h hL] at hsep
          rcases preconnected_subset_halfplane hconn hdisj with hP | hN
          · rcases hsep with ⟨_, hqN⟩ | ⟨hpN, _⟩
            · exact not_mem_pos_and_neg h (hP h1_mem) hqN
            · exact not_mem_pos_and_neg h (hP h0_mem) hpN
          · rcases hsep with ⟨hpP, _⟩ | ⟨_, hqP⟩
            · exact not_mem_pos_and_neg h hpP (hN h0_mem)
            · exact not_mem_pos_and_neg h hqP (hN h1_mem)
      · -- h_elem hyperbolic: no L ∈ Z crosses axis_h transversely (hyperbolic_lifts_intersect)!
        have hno_cross : ∀ L ∈ Z, (L ∩ h_h.1 '' L0).Nonempty → L = h_h.1 '' L0 := by
          rintro _ ⟨r, rfl⟩ hint
          by_contra hne
          let g₁ : C(ℝ, UpperHalfPlane) :=
            ⟨fun t => r.1.1 (f_ζ t), (continuous_psl r.1).comp f_ζ.continuous⟩
          have hg₁ : ∀ t : ℝ, g₁ (t + 1) =
              ((r.1 * h_c) * dilPSL lam_c (by linarith) * (r.1 * h_c)⁻¹).1 (g₁ t) := by
            intro t; dsimp only [g₁, ContinuousMap.coe_mk]
            rw [hf_ζeq t, ← psl_mul_apply, ← psl_mul_apply]
            have : r.1 * c.1 = (r.1 * h_c) * dilPSL lam_c (by linarith) * (r.1 * h_c)⁻¹ * r.1 := by
              rw [hc_eq]; group
            rw [this]
          have hg₂ : ∀ t : ℝ, f_γ (t + 1) =
              (h_h * dilPSL lam_h (by linarith) * h_h⁻¹).1 (f_γ t) := fun t => by
            rw [hf_γeq t, hhyp_h]
          obtain ⟨s, t, hst⟩ := hyperbolic_lifts_intersect disk_crossing
            (r.1 * h_c) h_h lam_c lam_h hlam_c hlam_h hne hint g₁ f_γ hg₁ hg₂
          exact hdisj_lifts r s t hst
        by_cases hax_mem : h_h.1 '' L0 ∈ Z
        · -- Subcase: axis_h ∈ Z -> thin wedge!
          let Z' : Set (Set UpperHalfPlane) := (fun L => h_h⁻¹.1 '' L) '' Z
          have hL0_Z' : L0 ∈ Z' := ⟨h_h.1 '' L0, hax_mem, psl_inv_image_image h_h L0⟩
          have hZ'_geod : ∀ L ∈ Z', ∃ h : PSL2R, h.1 '' L0 = L := by
            rintro _ ⟨L, hL, rfl⟩
            obtain ⟨h, rfl⟩ := hZ_geod L hL; exact ⟨h_h⁻¹ * h, psl_image_mul _ _ _⟩
          have hZ'_disj : ∀ L₁ ∈ Z', ∀ L₂ ∈ Z', L₁ ≠ L₂ → Disjoint L₁ L₂ := by
            rintro _ ⟨L₁, hL₁, rfl⟩ _ ⟨L₂, hL₂, rfl⟩ hne
            rw [Set.disjoint_left]; rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
            exact Set.disjoint_left.mp (hZ_disj L₁ hL₁ L₂ hL₂ fun h => hne (h ▸ rfl)) ha
              (h_h⁻¹.1.injective hab ▸ hb)
          have hZ'_locfin : ∀ K : Set UpperHalfPlane, IsCompact K →
              {L ∈ Z' | (L ∩ K).Nonempty}.Finite := by
            intro K hK
            refine ((hZ_locfin (h_h.1 '' K) (hK.image (continuous_psl h_h))).image
              (fun L => h_h⁻¹.1 '' L)).subset ?_
            rintro _ ⟨⟨L, hL, rfl⟩, ⟨z, ⟨a, ha, rfl⟩, hzK⟩⟩
            exact ⟨L, ⟨hL, ⟨a, ha, ⟨h_h⁻¹.1 a, hzK, psl_mul_inv_apply h_h a⟩⟩⟩, rfl⟩
          have hZ'_h : ∀ (m : ℤ) (L : Set UpperHalfPlane), L ∈ Z' →
              ((dilPSL lam_h (by linarith)) ^ m).1 '' L ∈ Z' := by
            rintro m _ ⟨L, hL, rfl⟩
            refine ⟨(h_elem ^ m).1.1 '' L, hZ_inv (h_elem ^ m).1 (h_elem ^ m).2 L hL, ?_⟩
            have hpow : (h_elem ^ m).1 = h_h * (dilPSL lam_h (by linarith)) ^ m * h_h⁻¹ := by
              have : (h_elem ^ m).1 = h_elem.1 ^ m := rfl; rw [this, hhyp_h, conj_zpow]
            dsimp only; rw [hpow, psl_image_mul, psl_image_mul, psl_inv_image_image]
          obtain ⟨f_w', _, hfw'_not, hfw'_nsep⟩ :=
            thin_wedge_equivariant hZ'_geod hZ'_disj hZ'_locfin hL0_Z' hlam_h (by linarith) hZ'_h
          refine ⟨h_h.1 (f_w' 0), ?_, ?_⟩
          · intro L hLZ hmem
            exact hfw'_not (h_h⁻¹.1 '' L) ⟨L, hLZ, rfl⟩ 0
              ⟨h_h.1 (f_w' 0), hmem, psl_inv_mul_apply h_h _⟩
          · intro L hLZ hsep
            apply hfw'_nsep (h_h⁻¹.1 '' L) ⟨L, hLZ, rfl⟩
            have h1 := (separates_smul h_h⁻¹).mpr hsep
            rw [psl_inv_mul_apply] at h1
            have h2 : h_h⁻¹.1 (h_elem.1.1 (h_h.1 (f_w' 0))) =
                (dilPSL lam_h (by linarith)).1 (f_w' 0) := by
              rw [hhyp_h, psl_mul_apply, psl_mul_apply, psl_inv_mul_apply, psl_inv_mul_apply]
            rwa [h2] at h1
        · -- Subcase: axis_h ∉ Z -> w = h_h • I ∈ axis_h avoids ⋃ Z and connects w to h_elem • w!
          refine ⟨h_h.1 (iPt 1 one_pos), ?_, ?_⟩
          · intro L hLZ hmem
            exact hax_mem (hno_cross L hLZ
              ⟨_, hmem, ⟨iPt 1 one_pos, iPt_mem_L0 1 one_pos, rfl⟩⟩ ▸ hLZ)
          · intro L hLZ hsep
            obtain ⟨h, hL⟩ := hZ_geod L hLZ
            have hconn : IsPreconnected (h_h.1 '' L0) :=
              isPreconnected_L0.image h_h.1 (continuous_psl h_h).continuousOn
            have hdisj : Disjoint (h_h.1 '' L0) (h.1 '' L0) := by
              rw [hL, Set.disjoint_iff_inter_eq_empty, Set.inter_comm]
              by_contra hne
              exact hax_mem (hno_cross L hLZ (Set.nonempty_iff_ne_empty.mpr hne) ▸ hLZ)
            have h0_mem : h_h.1 (iPt 1 one_pos) ∈ h_h.1 '' L0 := ⟨_, iPt_mem_L0 1 one_pos, rfl⟩
            have h1_mem : h_elem.1.1 (h_h.1 (iPt 1 one_pos)) ∈ h_h.1 '' L0 := by
              rw [hhyp_h, psl_mul_apply, psl_mul_apply, psl_inv_mul_apply]
              refine ⟨(dilPSL lam_h (by linarith)).1 (iPt 1 one_pos), ?_, rfl⟩
              have := dilPSL_zpow_preserves_L0 lam_h (by linarith) 1
              rw [zpow_one] at this; rw [← this]; exact ⟨_, iPt_mem_L0 1 one_pos, rfl⟩
            rw [separates_iff_of_eq h hL] at hsep
            rcases preconnected_subset_halfplane hconn hdisj with hP | hN
            · rcases hsep with ⟨_, hqN⟩ | ⟨hpN, _⟩
              · exact not_mem_pos_and_neg h (hP h1_mem) hqN
              · exact not_mem_pos_and_neg h (hP h0_mem) hpN
            · rcases hsep with ⟨hpP, _⟩ | ⟨_, hqP⟩
              · exact not_mem_pos_and_neg h hpP (hN h0_mem)
              · exact not_mem_pos_and_neg h hqP (hN h1_mem)
    -- Step E: Apply the combinatorial Rank Lemma & Parity Contradiction!
    obtain ⟨w, hw_not, hw_nsep⟩ := hw_ex
    refine combinatorial_contradiction
      (fun g hL0 hswap => psl_swap_sides_L0_has_fixed g hL0
        ⟨⟨1 + Complex.I, by simp⟩, by show 0 < (1 + Complex.I).re; simp,
          by rw [← hswap]; exact ⟨⟨1 + Complex.I, by simp⟩,
            by show 0 < (1 + Complex.I).re; simp, rfl⟩⟩)
      (fun g hsq hne => by
        by_contra hnofix
        push Not at hnofix
        exact hne (psl_sq_preserves_L0_implies_preserves_L0
          (fun z hz => hnofix.1 z hz)
          (fun hsq1 z hz => hnofix.2 (by simpa [sq] using hsq1) z (by simpa [sq] using hz))
          (by simpa [sq] using hsq)))
      (fun a ha hne z hz => no_fixed_point_of_fuchsian hF (γ := ⟨a, ha⟩)
        (fun h => hne (by simpa using congrArg Subtype.val h)) z hz)
      hZ_geod hZ_disj hZ_locfin hZ_inv hlam_g (by linarith) (hhyp_g ▸ g.2) hZg_ne
      u.2 hn1 hw_not (by
        intro L hLZ hsep
        apply hw_nsep L hLZ
        have heq : h_elem.1 = (h_g * dilPSL lam_g (by linarith) * h_g⁻¹) ^ n1 *
            (u.1⁻¹ * (h_g * dilPSL lam_g (by linarith) * h_g⁻¹) * u.1) := by
          dsimp only [h_elem]
          change g.1 ^ n1 * (u.1⁻¹ * g.1 * u.1) = _
          rw [hhyp_g]
        rwa [heq])

end Mo258189

theorem OMA.solution : type_of% @OMA.S_mo_258189.main := Mo258189.main_proof
