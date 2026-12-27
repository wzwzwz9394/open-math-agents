import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1

open UpperHalfPlane

section Helpers

private lemma im_neg_div_mul (c : ℝ) (hc : 0 < c) (z : ℍ) :
    0 < (-(c : ℂ) / (z : ℂ)).im := by
  rw [div_eq_mul_inv, Complex.mul_im, Complex.neg_re, Complex.ofReal_re,
    Complex.neg_im, Complex.ofReal_im, neg_zero, zero_mul, add_zero, Complex.inv_im]
  have hz : 0 < (z : ℂ).im := z.im_pos
  have hns : 0 < Complex.normSq (z : ℂ) := Complex.normSq_pos.mpr z.ne_zero
  have h1 : 0 < c * ((z : ℂ).im / Complex.normSq (z : ℂ)) := mul_pos hc (div_pos hz hns)
  linarith [show (-c) * (-(z : ℂ).im / Complex.normSq (z : ℂ)) =
    c * ((z : ℂ).im / Complex.normSq (z : ℂ)) by ring]

private lemma ofComplex_coe (z : ℍ) : ofComplex (z : ℂ) = z :=
  UpperHalfPlane.ofComplex_apply z

private lemma coe_ofComplex_of_pos {w : ℂ} (hw : 0 < w.im) :
    (ofComplex w : ℂ) = w :=
  congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply ⟨w, hw⟩)

private lemma W_involution (N : ℕ) (hN : 0 < N) (f : ℍ → ℂ) :
    let W := fun (g : ℍ → ℂ) (z : ℍ) =>
      g (ofComplex (-1 / ((N : ℂ) * (z : ℂ)))) * N / (N * (z : ℂ)) ^ 2
    W (W f) = f := by
  intro W
  funext z
  dsimp only [W]
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hz0 : (z : ℂ) ≠ 0 := z.ne_zero
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hu_eq : (-1 : ℂ) / ((N : ℂ) * (z : ℂ)) = -(((1 / (N : ℝ)) : ℝ) : ℂ) / (z : ℂ) := by
    push_cast
    field_simp [hN0, hz0]
  have hu_im : 0 < ((-1 : ℂ) / ((N : ℂ) * (z : ℂ))).im := by
    rw [hu_eq]
    exact im_neg_div_mul (1 / (N : ℝ)) (one_div_pos.mpr hNr) z
  rw [coe_ofComplex_of_pos hu_im]
  have harg : (-1 : ℂ) / ((N : ℂ) * ((-1 : ℂ) / ((N : ℂ) * (z : ℂ)))) = (z : ℂ) := by
    field_simp [hN0, hz0]
  rw [harg, ofComplex_coe]
  field_simp [hN0, hz0]

private lemma T_eq_zero_of_UW (N p : ℕ) (hN : 0 < N) (hp : p.Prime) (hNp : p ^ 2 ∣ N)
    (g : ℍ → ℂ)
    (hUW : ∀ w : ℍ,
      (p : ℂ)⁻¹ * ∑ j ∈ Finset.range p,
        (g (ofComplex (-1 / ((N : ℂ) * (ofComplex (((w : ℂ) + j) / p) : ℂ)))) *
          N / (N * (ofComplex (((w : ℂ) + j) / p) : ℂ)) ^ 2) = 0) :
    (fun z : ℍ => ∑ j ∈ Finset.range p,
      let d := 1 - (j : ℂ) * ((N / p : ℕ) : ℂ) * (z : ℂ)
      g (ofComplex ((z : ℂ) / d)) / d ^ 2) = 0 := by
  funext z
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hz0 : (z : ℂ) ≠ 0 := z.ne_zero
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hpr : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_dvd_N : p ∣ N := dvd_trans ⟨p, by ring⟩ hNp
  have hNp_cast : ((N / p : ℕ) : ℂ) * (p : ℂ) = (N : ℂ) := by
    exact_mod_cast Nat.div_mul_cancel hp_dvd_N
  have hw_eq : (-(p : ℂ)) / ((N : ℂ) * (z : ℂ)) = -((((p : ℝ) / (N : ℝ)) : ℝ) : ℂ) / (z : ℂ) := by
    push_cast
    field_simp [hN0, hz0]
  have hw_im : 0 < ((-(p : ℂ)) / ((N : ℂ) * (z : ℂ))).im := by
    rw [hw_eq]
    exact im_neg_div_mul ((p : ℝ) / (N : ℝ)) (div_pos hpr hNr) z
  let w : ℍ := ⟨(-(p : ℂ)) / ((N : ℂ) * (z : ℂ)), hw_im⟩
  have hsum := hUW w
  have hsum0 : ∑ j ∈ Finset.range p,
      g (ofComplex (-1 / ((N : ℂ) * (ofComplex (((w : ℂ) + j) / p) : ℂ)))) *
        N / (N * (ofComplex (((w : ℂ) + j) / p) : ℂ)) ^ 2 = 0 :=
    (mul_eq_zero.mp hsum).resolve_left (inv_ne_zero hp0)
  have hterm : ∀ j ∈ Finset.range p,
      g (ofComplex (-1 / ((N : ℂ) * (ofComplex (((w : ℂ) + j) / p) : ℂ)))) *
        N / (N * (ofComplex (((w : ℂ) + j) / p) : ℂ)) ^ 2 =
      ((N : ℂ) * (z : ℂ) ^ 2) *
        (g (ofComplex ((z : ℂ) / (1 - (j : ℂ) * ((N / p : ℕ) : ℂ) * (z : ℂ)))) /
          (1 - (j : ℂ) * ((N / p : ℕ) : ℂ) * (z : ℂ)) ^ 2) := by
    intro j _
    have hc_im : 0 < (((w : ℂ) + (j : ℂ)) / (p : ℂ)).im := by
      have : (((w : ℂ) + (j : ℂ)) / (p : ℂ)).im = (w : ℂ).im / (p : ℝ) := by
        rw [← Complex.ofReal_natCast p, Complex.div_ofReal_im, Complex.add_im,
          Complex.natCast_im, add_zero]
      rw [this]
      exact div_pos w.im_pos hpr
    rw [coe_ofComplex_of_pos hc_im]
    set d : ℂ := 1 - (j : ℂ) * ((N / p : ℕ) : ℂ) * (z : ℂ)
    have hd0 : d ≠ 0 := by
      intro hd
      by_cases hj : j = 0
      · simp [d, hj] at hd
      · have hNp_pos : (0 : ℝ) < ((N / p : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.div_pos (Nat.le_of_dvd hN hp_dvd_N) hp.pos)
        have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)
        have him := congrArg Complex.im hd
        have him' : d.im = -((j : ℝ) * ((N / p : ℕ) : ℝ) * (z : ℂ).im) := by
          simp [d, Complex.mul_im, mul_assoc]
        rw [him', Complex.zero_im] at him
        have hpos : 0 < (j : ℝ) * ((N / p : ℕ) : ℝ) * (z : ℂ).im :=
          mul_pos (mul_pos hj_pos hNp_pos) z.im_pos
        linarith
    have hNc : (N : ℂ) * (((w : ℂ) + (j : ℂ)) / (p : ℂ)) = -d / (z : ℂ) := by
      change (N : ℂ) * (((-(p : ℂ)) / ((N : ℂ) * (z : ℂ)) + (j : ℂ)) / (p : ℂ)) = -d / (z : ℂ)
      dsimp only [d]
      field_simp [hN0, hp0, hz0]
      rw [← hNp_cast]
      ring
    rw [hNc]
    have harg : (-1 : ℂ) / (-d / (z : ℂ)) = (z : ℂ) / d := by
      field_simp [hd0, hz0]
    rw [harg]
    field_simp [hd0, hz0]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at hsum0
  have hNz0 : (N : ℂ) * (z : ℂ) ^ 2 ≠ 0 := mul_ne_zero hN0 (pow_ne_zero 2 hz0)
  exact (mul_eq_zero.mp hsum0).resolve_left hNz0

end Helpers

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro N p hN hp hNp f W U T hUf hUWf
  constructor
  · exact T_eq_zero_of_UW N p hN hp hNp f hUWf
  · apply T_eq_zero_of_UW N p hN hp hNp
    intro w
    have hinv := W_involution N hN f
    dsimp only at hinv
    have hpt : ∀ u : ℍ, W (W f) u = f u := fun u => congrFun hinv u
    simpa only [W, U, hpt] using hUf w
