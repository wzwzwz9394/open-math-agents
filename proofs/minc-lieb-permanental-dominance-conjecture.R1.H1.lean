import OMAReductions.R_minc_lieb_permanental_dominance_conjecture_R1

/-!
# Proof of minc-lieb-permanental-dominance-conjecture.R1.H1 (n = 4)

Original Lean 4 formalization following the mathematical proof in S. Zeng (arXiv:2608.21749):
1. Correlation reduction to 4x4 Hermitian PSD matrices with unit diagonal.
2. Elementary scalar, moment (trace of A, A^2, A^3), and 2+2 block contraction inequalities,
   covering 35 of the 37 irreducible-character cases across the 11 conjugacy classes of
   subgroups of S_4.
3. Gram-cone normalization and exact rational LDL^T / SOS certificates for the two non-real
   A_4 characters.
4. Direct isotypic-projection reduction from arbitrary finite-dimensional complex representations
   to the concrete character tables of the 11 canonical subgroups.
-/

namespace OMA_minc_lieb_H1

open OMA.S_minc_lieb_permanental_dominance_conjecture
open OMA.R_minc_lieb_permanental_dominance_conjecture_R1
open scoped ComplexOrder BigOperators

-- ============================================================
-- Section 0: Primitive cube root ω and small complex helpers
-- ============================================================

noncomputable def ω : ℂ := ⟨-1 / 2, -Real.sqrt 3 / 2⟩

lemma ω_re : ω.re = -1 / 2 := rfl
lemma ω_im : ω.im = -Real.sqrt 3 / 2 := rfl

lemma sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma ω_sq_eq : ω ^ 2 = -1 - ω := by
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> (simp [ω, pow_two]; nlinarith)

lemma ω_sq_re : (ω ^ 2).re = -1 / 2 := by rw [ω_sq_eq]; simp [ω_re]; ring
lemma ω_sq_im : (ω ^ 2).im = Real.sqrt 3 / 2 := by rw [ω_sq_eq]; simp [ω_im]; ring

lemma ω_conj : star ω = ω ^ 2 := by
  rw [ω_sq_eq]; apply Complex.ext <;> (simp [ω]; try ring)

lemma ω_cube : ω ^ 3 = 1 := by
  calc ω ^ 3 = ω * ω ^ 2 := by ring
    _ = ω * (-1 - ω) := by rw [ω_sq_eq]
    _ = -ω - ω ^ 2 := by ring
    _ = -ω - (-1 - ω) := by rw [ω_sq_eq]
    _ = 1 := by ring

lemma complex_normSq_eq (z : ℂ) : Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by
  simp [Complex.normSq_apply, sq]

lemma re_star_mul (u v : ℂ) : (star u * v).re = u.re * v.re + u.im * v.im := by
  simp [Complex.mul_re]

lemma normSq_nonneg' (z : ℂ) : 0 ≤ Complex.normSq z := Complex.normSq_nonneg z

-- ============================================================
-- Section 1: The A_4 geometric polynomial (arXiv:2608.21749)
-- ============================================================

noncomputable def P_geom (a b c : ℝ) (g p q : ℂ) : ℝ :=
  let E := a * b + Complex.normSq g + a * c + Complex.normSq p + b * c + Complex.normSq q
  let x1 := (a : ℂ) * q + p * star g
  let x2 := g * q + (b : ℂ) * p
  let x3 := (c : ℂ) * g + p * star q
  let S := E + 2 * (x1 + x2 + x3).re
  let Sw := E + 2 * (ω ^ 2 * x1 + ω * x2 + ω ^ 2 * x3).re
  let tau := p * star g * star q
  let Gam := c * Complex.normSq g + b * Complex.normSq p + a * Complex.normSq q +
    3 * tau.re + Real.sqrt 3 * tau.im
  24 + 6 * (a + b + c + 2 * (g + p + q).re) + 2 * S - Sw + Gam

noncomputable def R0_geom (x y z : ℂ) : ℝ :=
  4 + Complex.normSq (x + y + z) + Complex.normSq (x * y + x * z + y * z) -
    (Complex.normSq (x * y) + Complex.normSq (x * z) + Complex.normSq (y * z)) +
    Complex.normSq (x * y * z)

noncomputable def Phi_geom (x y z : ℂ) : ℂ :=
  x * y + ω * x * z + ω ^ 2 * y * z

lemma R0_nonneg (x y z : ℂ) : 0 ≤ R0_geom x y z := by
  let K0 : ℝ := Complex.normSq (1 + star x * y)
  let L0 : ℂ := star (x + y) + star (x * y) * (x + y)
  let C0 : ℝ := 4 + Complex.normSq (x + y)
  have hquad : R0_geom x y z = K0 * Complex.normSq z + 2 * (L0 * z).re + C0 := by
    simp only [R0_geom, K0, L0, C0, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  have hdisc : C0 * K0 - Complex.normSq L0 = 4 * (1 + (star x * y).re) ^ 2 := by
    simp only [C0, K0, L0, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  have hdisc0 : 0 ≤ C0 * K0 - Complex.normSq L0 := by rw [hdisc]; positivity
  rw [hquad]
  have hK0 : 0 ≤ K0 := Complex.normSq_nonneg _
  have hC0 : 0 < C0 := by dsimp [C0]; linarith [Complex.normSq_nonneg (x + y)]
  by_cases hK : K0 = 0
  · have hL : Complex.normSq L0 = 0 := by nlinarith [Complex.normSq_nonneg L0]
    have hLr : L0.re = 0 := by
      have := Complex.normSq_apply L0; nlinarith
    have hLi : L0.im = 0 := by
      have := Complex.normSq_apply L0; nlinarith
    simp [hK, Complex.mul_re, hLr, hLi]; linarith
  · have hKp : 0 < K0 := lt_of_le_of_ne hK0 (Ne.symm hK)
    have hcomp : K0 * (K0 * Complex.normSq z + 2 * (L0 * z).re + C0) =
        Complex.normSq ((K0 : ℂ) * z + star L0) + (C0 * K0 - Complex.normSq L0) := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      ring
    nlinarith [Complex.normSq_nonneg ((K0 : ℂ) * z + star L0)]

lemma rank_one_sos (x y z : ℂ) :
    P_geom (Complex.normSq x) (Complex.normSq y) (Complex.normSq z)
      (star x * y) (star x * z) (star y * z) =
    2 * (3 * R0_geom x y z + Complex.normSq (Phi_geom x y z)) := by
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs2 : Real.sqrt 3 ^ 2 = 3 := sqrt3_sq
  simp only [P_geom, R0_geom, Phi_geom, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im, ω_sq_re, ω_sq_im, ω_re, ω_im]
  ring_nf
  simp only [hs2]
  ring

lemma sigma_ldlt_pos (X Y : ℝ) :
    let ν := X ^ 2 + Y ^ 2 / 3
    let B2 := 432 + 624 * X - 240 * Y + 492 * X ^ 2 + 108 * Y ^ 2 - 168 * X * Y +
      (156 * X - 84 * Y) * ν + 38 * ν ^ 2
    let B3 := 168 + 72 * X - 168 * Y + 54 * X ^ 2 + 46 * Y ^ 2 - 84 * X * Y +
      (20 * X - 24 * Y) * ν + 6 * ν ^ 2
    let B4 := 60 + 24 * X - 24 * Y + 14 * ν
    0 < 4 * B2 * B4 + 252 * B3 := by
  intro ν B2 B3 B4
  have hν : 0 ≤ ν := by positivity
  have hQ_eq :
      8739057600 * 1 + 2 * (-4231634400) * Y + 2519799114 * Y ^ 2 +
      2 * 478800000 * Y ^ 2 + 2 * (-385003080) * Y ^ 3 + 79782560 * Y ^ 4 +
      2 * 6265576800 * X + 2 * (-2526627600) * X * Y + 2 * 281630160 * X * Y ^ 2 +
      10931106942 * X ^ 2 +
      2 * (-1795500000) * X * Y + 2 * 807975000 * X * Y ^ 2 + 2 * (-81252000) * X * Y ^ 3 +
      2 * (-2359670040) * X ^ 2 * Y + 685371360 * X ^ 2 * Y ^ 2 +
      2 * 47880000 * X ^ 2 + 2 * 239400000 * X ^ 2 * Y + 2 * (-35910000) * X ^ 2 * Y ^ 2 +
      2 * 2303554680 * X ^ 3 + 2 * (-243756000) * X ^ 3 * Y + 1122611040 * X ^ 4 =
  ((53200 : ℝ) / 507) * (9126 - 4419 * Y + 500 * Y ^ 2 + 6543 * X - 1875 * X * Y + 50 * X ^ 2) ^ 2 +
  ((798 : ℝ) / 16848601523) * (99695867 * Y - 32435740 * Y ^ 2 + 107434800 * X - 13012500 * X * Y + 55610000 * X ^ 2) ^ 2 +
  ((5 : ℝ) / 259995180818145667107) * (13908710622512 * Y ^ 2 + 386554179222477 * X - 10728704586900 * X * Y + 175331786181125 * X ^ 2) ^ 2 +
  ((63 : ℝ) / 100299643056484807471014016001) * (2192229913808106817 * X - 672773442101882740 * X * Y + 495915200689391455 * X ^ 2) ^ 2 +
  ((240 : ℝ) / 1216932291059557676396991720005819318681) * (10547120712337618624667 * X * Y + 22159801298530914084895 * X ^ 2) ^ 2 +
  ((1406694633431943161674826341030 : ℝ) / 10547120712337618624667) * (X ^ 2) ^ 2 := by ring
  have hQ_pos :
      0 <   ((53200 : ℝ) / 507) * (9126 - 4419 * Y + 500 * Y ^ 2 + 6543 * X - 1875 * X * Y + 50 * X ^ 2) ^ 2 +
  ((798 : ℝ) / 16848601523) * (99695867 * Y - 32435740 * Y ^ 2 + 107434800 * X - 13012500 * X * Y + 55610000 * X ^ 2) ^ 2 +
  ((5 : ℝ) / 259995180818145667107) * (13908710622512 * Y ^ 2 + 386554179222477 * X - 10728704586900 * X * Y + 175331786181125 * X ^ 2) ^ 2 +
  ((63 : ℝ) / 100299643056484807471014016001) * (2192229913808106817 * X - 672773442101882740 * X * Y + 495915200689391455 * X ^ 2) ^ 2 +
  ((240 : ℝ) / 1216932291059557676396991720005819318681) * (10547120712337618624667 * X * Y + 22159801298530914084895 * X ^ 2) ^ 2 +
  ((1406694633431943161674826341030 : ℝ) / 10547120712337618624667) * (X ^ 2) ^ 2 := by
    have ht0 : 0 ≤ ((53200 : ℝ) / 507) * (9126 - 4419 * Y + 500 * Y ^ 2 + 6543 * X - 1875 * X * Y + 50 * X ^ 2) ^ 2 := by positivity
    have ht1 : 0 ≤ ((798 : ℝ) / 16848601523) * (99695867 * Y - 32435740 * Y ^ 2 + 107434800 * X - 13012500 * X * Y + 55610000 * X ^ 2) ^ 2 := by positivity
    have ht2 : 0 ≤ ((5 : ℝ) / 259995180818145667107) * (13908710622512 * Y ^ 2 + 386554179222477 * X - 10728704586900 * X * Y + 175331786181125 * X ^ 2) ^ 2 := by positivity
    have ht3 : 0 ≤ ((63 : ℝ) / 100299643056484807471014016001) * (2192229913808106817 * X - 672773442101882740 * X * Y + 495915200689391455 * X ^ 2) ^ 2 := by positivity
    have ht4 : 0 ≤ ((240 : ℝ) / 1216932291059557676396991720005819318681) * (10547120712337618624667 * X * Y + 22159801298530914084895 * X ^ 2) ^ 2 := by positivity
    have ht5 : 0 ≤ ((1406694633431943161674826341030 : ℝ) / 10547120712337618624667) * (X ^ 2) ^ 2 := by positivity
    by_cases hX : X = 0
    · by_cases hY : Y = 0
      · have : 0 < ((53200 : ℝ) / 507) * (9126 - 4419 * Y + 500 * Y ^ 2 + 6543 * X - 1875 * X * Y + 50 * X ^ 2) ^ 2 := by
          rw [hX, hY]; norm_num
        linarith
      · have hY2 : 0 < Y ^ 2 := sq_pos_of_ne_zero hY
        have : 0 < ((5 : ℝ) / 259995180818145667107) * (13908710622512 * Y ^ 2 + 386554179222477 * X - 10728704586900 * X * Y + 175331786181125 * X ^ 2) ^ 2 := by
          rw [hX]; simp only [mul_zero, zero_mul, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
        linarith
    · have hX2 : 0 < X ^ 2 := sq_pos_of_ne_zero hX
      have : 0 < ((1406694633431943161674826341030 : ℝ) / 10547120712337618624667) * (X ^ 2) ^ 2 := by positivity
      linarith
  have hsig_eq : 4 * B2 * B4 + 252 * B3 =
      2128 * ν * (ν + (387 : ℝ) / 133 * X - (261 : ℝ) / 133 * Y + (77 : ℝ) / 20) ^ 2 +
      (1 : ℝ) / 59850 *
        (8739057600 * 1 + 2 * (-4231634400) * Y + 2519799114 * Y ^ 2 +
         2 * 478800000 * Y ^ 2 + 2 * (-385003080) * Y ^ 3 + 79782560 * Y ^ 4 +
         2 * 6265576800 * X + 2 * (-2526627600) * X * Y + 2 * 281630160 * X * Y ^ 2 +
         10931106942 * X ^ 2 +
         2 * (-1795500000) * X * Y + 2 * 807975000 * X * Y ^ 2 + 2 * (-81252000) * X * Y ^ 3 +
         2 * (-2359670040) * X ^ 2 * Y + 685371360 * X ^ 2 * Y ^ 2 +
         2 * 47880000 * X ^ 2 + 2 * 239400000 * X ^ 2 * Y + 2 * (-35910000) * X ^ 2 * Y ^ 2 +
         2 * 2303554680 * X ^ 3 + 2 * (-243756000) * X ^ 3 * Y + 1122611040 * X ^ 4) := by
    simp only [B2, B3, B4, ν]; ring
  rw [hsig_eq, hQ_eq]
  have hfirst : 0 ≤ 2128 * ν * (ν + (387 : ℝ) / 133 * X - (261 : ℝ) / 133 * Y + (77 : ℝ) / 20) ^ 2 := by positivity
  linarith

lemma N1_pos (a r s : ℝ) (ha : 0 < a) :
    let X := r
    let Y := Real.sqrt 3 * s
    let ν := X ^ 2 + Y ^ 2 / 3
    let B1 := ν * (240 + 168 * X - 72 * Y + 54 * ν)
    let B2 := 432 + 624 * X - 240 * Y + 492 * X ^ 2 + 108 * Y ^ 2 - 168 * X * Y +
      (156 * X - 84 * Y) * ν + 38 * ν ^ 2
    let B3 := 168 + 72 * X - 168 * Y + 54 * X ^ 2 + 46 * Y ^ 2 - 84 * X * Y +
      (20 * X - 24 * Y) * ν + 6 * ν ^ 2
    let B4 := 60 + 24 * X - 24 * Y + 14 * ν
    0 < 36 * ν ^ 2 + a * B1 + a ^ 2 * B2 + a ^ 3 * B3 + a ^ 4 * B4 + 6 * a ^ 5 := by
  intro X Y ν B1 B2 B3 B4
  have hν : 0 ≤ ν := by positivity
  have hB1 : (112 : ℝ) / 3 * ν ≤ B1 := by
    have hq : 0 ≤ 240 + 168 * X - 72 * Y + 54 * ν - (112 : ℝ) / 3 := by
      have hid : 240 + 168 * X - 72 * Y + 54 * ν - (112 : ℝ) / 3 =
          54 * (X + (14 : ℝ) / 9) ^ 2 + 18 * (Y - 2) ^ 2 := by simp only [ν]; ring
      rw [hid]; positivity
    have := mul_nonneg hν hq
    simp only [B1] at *; linarith
  have hB1_nn : 0 ≤ B1 := by linarith
  have hB2_pos : 0 < B2 := by
    have hid : B2 =
        38 * (ν + (39 : ℝ) / 19 * X - (21 : ℝ) / 19 * Y + (3 : ℝ) / 2) ^ 2 +
        (448 : ℝ) / 19 * (Y + (3 : ℝ) / 32 * X - (1083 : ℝ) / 448) ^ 2 +
        (3483 : ℝ) / 16 * (X + (2137 : ℝ) / 2322) ^ 2 + (131797 : ℝ) / 5418 := by
      simp only [B2, ν]; ring
    rw [hid]; positivity
  have hB3_lb : 0 < B3 + 252 := by
    have hid : B3 + 252 =
        6 * (ν + (5 : ℝ) / 3 * X - 2 * Y - (1 : ℝ) / 2) ^ 2 +
        24 * (Y - (11 : ℝ) / 12 * X - (15 : ℝ) / 4) ^ 2 +
        (139 : ℝ) / 6 * (X - (249 : ℝ) / 139) ^ 2 + (1851 : ℝ) / 278 := by
      simp only [B3, ν]; ring
    rw [hid]; positivity
  have hB4_pos : 0 < B4 := by
    have hid : B4 = 14 * (X + (6 : ℝ) / 7) ^ 2 + (14 : ℝ) / 3 * (Y - (18 : ℝ) / 7) ^ 2 + (132 : ℝ) / 7 := by
      simp only [B4, ν]; ring
    rw [hid]; positivity
  have hquad_pos : 0 < B2 + a * B3 + a ^ 2 * B4 := by
    by_cases h3 : 0 ≤ B3
    · positivity
    · have hsig : 0 < 4 * B2 * B4 + 252 * B3 := sigma_ldlt_pos X Y
      have hdisc : 0 < 4 * B2 * B4 - B3 ^ 2 := by
        have : 4 * B2 * B4 - B3 ^ 2 = (4 * B2 * B4 + 252 * B3) + (-B3) * (B3 + 252) := by ring
        rw [this]; exact add_pos hsig (mul_pos (by linarith) hB3_lb)
      have hc : 4 * B4 * (B2 + a * B3 + a ^ 2 * B4) = (2 * B4 * a + B3) ^ 2 + (4 * B2 * B4 - B3 ^ 2) := by ring
      have h4B4 : 0 < 4 * B4 := by positivity
      have hrhs : 0 < (2 * B4 * a + B3) ^ 2 + (4 * B2 * B4 - B3 ^ 2) := add_pos_of_nonneg_of_pos (sq_nonneg _) hdisc
      rw [← hc] at hrhs; exact pos_of_mul_pos_right hrhs (le_of_lt h4B4)
  have h0_nn : 0 ≤ 36 * ν ^ 2 := by positivity
  have h1_nn : 0 ≤ a * B1 := mul_nonneg (le_of_lt ha) hB1_nn
  have h2_pos : 0 < a ^ 2 * (B2 + a * B3 + a ^ 2 * B4) := mul_pos (pow_pos ha 2) hquad_pos
  have h5_pos : 0 < 6 * a ^ 5 := by positivity
  have heq : 36 * ν ^ 2 + a * B1 + a ^ 2 * B2 + a ^ 3 * B3 + a ^ 4 * B4 + 6 * a ^ 5 =
      36 * ν ^ 2 + a * B1 + a ^ 2 * (B2 + a * B3 + a ^ 2 * B4) + 6 * a ^ 5 := by ring
  rw [heq]; linarith

lemma two_var_pos (Q Lr Ls C r s : ℝ) (hQ : 0 < Q) (hD : 0 < 4 * Q * C - Lr ^ 2 - Ls ^ 2) :
    0 < Q * (r ^ 2 + s ^ 2) + Lr * r + Ls * s + C := by
  have h : 4 * Q * (Q * (r ^ 2 + s ^ 2) + Lr * r + Ls * s + C) =
      (2 * Q * r + Lr) ^ 2 + (2 * Q * s + Ls) ^ 2 + (4 * Q * C - Lr ^ 2 - Ls ^ 2) := by ring
  nlinarith [sq_nonneg (2 * Q * r + Lr), sq_nonneg (2 * Q * s + Ls)]

lemma linear_5r_s3s (r s : ℝ) :
    (5 * r - Real.sqrt 3 * s) ^ 2 ≤ 28 * (r ^ 2 + s ^ 2) := by
  have hs2 : Real.sqrt 3 ^ 2 = 3 := sqrt3_sq
  nlinarith [sq_nonneg (Real.sqrt 3 * r + 5 * s)]

lemma H0_pos_of_lam0 (a r s : ℝ) (ha : 0 < a) :
    let ρ2 := r ^ 2 + s ^ 2
    let lam0 := 6 + a + ρ2 / a + ρ2 + 5 * r - Real.sqrt 3 * s
    0 < lam0 ∧ 0 < 2 * lam0 - 6 + 4 * ρ2 := by
  intro ρ2 lam0
  have hρ2 : 0 ≤ ρ2 := by positivity
  let ρ := Real.sqrt ρ2
  have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ_sq : ρ ^ 2 = ρ2 := Real.sq_sqrt hρ2
  have ham : 2 * ρ ≤ a + ρ2 / a := by
    have : 0 ≤ a * (a + ρ2 / a - 2 * ρ) := by
      have : a * (a + ρ2 / a - 2 * ρ) = (a - ρ) ^ 2 := by field_simp; nlinarith [hρ_sq]
      rw [this]; positivity
    nlinarith
  have hlin : (5 * r - Real.sqrt 3 * s) ^ 2 ≤ 28 * ρ2 := linear_5r_s3s r s
  have hlam : 0 < lam0 := by
    have hlb : 6 + ρ2 + 2 * ρ + (5 * r - Real.sqrt 3 * s) ≤ lam0 := by
      simp only [lam0]; linarith
    have hbase : 0 < 6 + ρ2 + 2 * ρ := by positivity
    have hsq : 28 * ρ2 < (6 + ρ2 + 2 * ρ) ^ 2 := by
      have hid : (6 + ρ2 + 2 * ρ) ^ 2 - 28 * ρ2 =
          (ρ ^ 2 - 3) ^ 2 + 4 * ρ * (ρ - 1) ^ 2 + 2 * ρ ^ 2 + 20 * ρ + 27 := by
        rw [← hρ_sq]; ring
      nlinarith [sq_nonneg (ρ ^ 2 - 3), mul_nonneg hρ_nn (sq_nonneg (ρ - 1)), sq_nonneg ρ]
    nlinarith
  have hH0 : 0 < 2 * lam0 - 6 + 4 * ρ2 := by
    have hlb : 6 + 6 * ρ2 + 4 * ρ + 2 * (5 * r - Real.sqrt 3 * s) ≤ 2 * lam0 - 6 + 4 * ρ2 := by
      simp only [lam0]; linarith
    have hbase : 0 < 6 + 6 * ρ2 + 4 * ρ := by positivity
    have hsq : (2 * (5 * r - Real.sqrt 3 * s)) ^ 2 < (6 + 6 * ρ2 + 4 * ρ) ^ 2 := by
      have h1 : (2 * (5 * r - Real.sqrt 3 * s)) ^ 2 ≤ 112 * ρ2 := by nlinarith
      have hid : (6 + 6 * ρ2 + 4 * ρ) ^ 2 - 112 * ρ2 =
          36 * (ρ2 - 1 / 3) ^ 2 + 48 * ρ * ρ2 + 48 * ρ + 32 := by nlinarith [hρ_sq]
      nlinarith [sq_nonneg (ρ2 - 1 / 3), mul_nonneg hρ_nn hρ2]
    nlinarith
  exact ⟨hlam, hH0⟩

private lemma cert_hc123 (a r s s3 : ℝ) (hs3 : s3 ^ 2 = 3) :
    let ρ2 := r ^ 2 + s ^ 2
    let p_lam0 : ℝ := 6 * a + a ^ 2 + ρ2 + a * ρ2 + 5 * a * r - s3 * a * s
    let p_P00 : ℝ := 24 * a + 6 * a ^ 2 + 6 * ρ2 + 12 * a * r + 2 * a * ρ2
    let P01 := 6 + a
    let M01 : ℂ := ⟨(5 : ℝ) / 2 + (3 : ℝ) / 2 * r + (1 : ℝ) / 2 * s * s3, (1 : ℝ) / 2 * s3 - (3 : ℝ) / 2 * s + (1 : ℝ) / 2 * r * s3⟩
    let p_ell0 : ℂ := ⟨6 * a + (5 : ℝ) / 2 * s ^ 2 + (5 : ℝ) / 2 * r ^ 2 + (5 : ℝ) / 2 * a * r + (1 : ℝ) / 2 * a * s * s3, -(5 : ℝ) / 2 * a * s - (1 : ℝ) / 2 * s ^ 2 * s3 - (1 : ℝ) / 2 * r ^ 2 * s3 + (1 : ℝ) / 2 * a * r * s3⟩
    let ell1 : ℂ := ⟨6 + (5 : ℝ) / 2 * r + (5 : ℝ) / 2 * a + (1 : ℝ) / 2 * s * s3, (5 : ℝ) / 2 * s - (1 : ℝ) / 2 * r * s3 + (1 : ℝ) / 2 * a * s3⟩
    let e01 : ℂ := ⟨(5 : ℝ) / 2, -(1 : ℝ) / 2 * s3⟩
    let g : ℂ := ⟨r, -s⟩
    let p_t00 : ℂ := (p_lam0 : ℂ) + ((a + ρ2 : ℝ) : ℂ) * (a : ℂ) + (a : ℂ) * M01 * star g
    let t00_1 : ℂ := ((1 + a : ℝ) : ℂ)
    let p_t01 : ℂ := ((a + ρ2 : ℝ) : ℂ) * g + M01 * (ρ2 : ℂ)
    let t01_1 : ℂ := g + M01
    let t10 : ℂ := star M01 * (a : ℂ) + ((1 + a : ℝ) : ℂ) * star g
    let p_t11 : ℂ := (p_lam0 : ℂ) + (a : ℂ) * star M01 * g + ((1 + a : ℝ) : ℂ) * (ρ2 : ℂ)
    let t11_1 : ℂ := ((2 + a : ℝ) : ℂ)
    let p2_det0 : ℂ := p_t00 * p_t11 - p_t01 * ((a : ℂ) * t10)
    let p_det1 : ℂ := p_t00 * t11_1 + t00_1 * p_t11 - t01_1 * ((a : ℂ) * t10)
    let det2 : ℂ := t00_1 * t11_1
    let p2_w0_0 : ℂ := (a : ℂ) * (p_t11 * p_ell0 - p_t01 * ((a : ℂ) * ell1)) + (a : ℂ) * g * (-t10 * p_ell0 + p_t00 * ell1)
    let p_w0_1 : ℂ := (a : ℂ) * (p_t11 * e01 + t11_1 * p_ell0 - t01_1 * ((a : ℂ) * ell1)) + (a : ℂ) * g * (-t10 * e01 + t00_1 * ell1)
    let w0_2 : ℂ := (a : ℂ) * (t11_1 * e01)
    let p_w1_1 : ℂ := star g * (p_t11 * e01 + t11_1 * p_ell0 - t01_1 * ((a : ℂ) * ell1)) + (ρ2 : ℂ) * (-t10 * e01 + t00_1 * ell1) + (-t10 * p_ell0 + p_t00 * ell1)
    let p_w1_2 : ℂ := star g * (t11_1 * e01) + (-t10 * e01 + t00_1 * ell1)
    let p2_adj1 : ℂ := star p_ell0 * p_w0_1 + star e01 * p2_w0_0 + star ell1 * ((a : ℂ) * p_w1_1)
    let p_adj2 : ℂ := star p_ell0 * w0_2 + star e01 * p_w0_1 + star ell1 * ((a : ℂ) * p_w1_2)
    let adj3 : ℂ := star e01 * w0_2
    let X := r; let Y := s3 * s; let ν := X ^ 2 + Y ^ 2 / 3
    let B1 := ν * (240 + 168 * X - 72 * Y + 54 * ν)
    let B2 := 432 + 624 * X - 240 * Y + 492 * X ^ 2 + 108 * Y ^ 2 - 168 * X * Y + (156 * X - 84 * Y) * ν + 38 * ν ^ 2
    let B3 := 168 + 72 * X - 168 * Y + 54 * X ^ 2 + 46 * Y ^ 2 - 84 * X * Y + (20 * X - 24 * Y) * ν + 6 * ν ^ 2
    let B4 := 60 + 24 * X - 24 * Y + 14 * ν
    let N1 := 36 * ν ^ 2 + a * B1 + a ^ 2 * B2 + a ^ 3 * B3 + a ^ 4 * B4 + 6 * a ^ 5
    let N2 := (36 + 36 * a + 16 * a ^ 2 + 2 * a ^ 3) * (r ^ 2 + s ^ 2) + (84 * a + 24 * a ^ 2) * r + (-s3 * (36 * a + 24 * a ^ 2)) * s + (120 * a + 60 * a ^ 2 + 16 * a ^ 3 + 2 * a ^ 4)
    let N3 := (a + 2) * (a ^ 2 + 6)
    ((p_P00 : ℂ) * p_det1 + (P01 : ℂ) * p2_det0 - p2_adj1).re = N1 ∧
    ((p_P00 : ℂ) * det2 + (P01 : ℂ) * p_det1 - p_adj2).re = N2 ∧
    ((P01 : ℂ) * det2 - adj3).re = N3 := by
  intro ρ2 p_lam0 p_P00 P01 M01 p_ell0 ell1 e01 g p_t00 t00_1 p_t01 t01_1 t10 p_t11 t11_1
    p2_det0 p_det1 det2 p2_w0_0 p_w0_1 w0_2 p_w1_1 p_w1_2 p2_adj1 p_adj2 adj3
    X Y ν B1 B2 B3 B4 N1 N2 N3
  have h_p_t00 : p_t00 = ⟨6 * a + s ^ 2 + r ^ 2 + (15 : ℝ) / 2 * a * r + 2 * a ^ 2 - (3 : ℝ) / 2 * a * s * s3 + (7 : ℝ) / 2 * a * s ^ 2 + (7 : ℝ) / 2 * a * r ^ 2, (5 : ℝ) / 2 * a * s + (1 : ℝ) / 2 * a * r * s3 + (1 : ℝ) / 2 * a * s ^ 2 * s3 + (1 : ℝ) / 2 * a * r ^ 2 * s3⟩ := by
    apply Complex.ext
    · simp only [p_t00, p_lam0, ρ2, M01, g, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    · simp only [p_t00, p_lam0, ρ2, M01, g, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
  have h_p_t01 : p_t01 = ⟨(5 : ℝ) / 2 * s ^ 2 + (5 : ℝ) / 2 * r ^ 2 + a * r + (5 : ℝ) / 2 * r * s ^ 2 + (5 : ℝ) / 2 * r ^ 3 + (1 : ℝ) / 2 * s ^ 3 * s3 + (1 : ℝ) / 2 * r ^ 2 * s * s3, -a * s + (1 : ℝ) / 2 * s ^ 2 * s3 - (5 : ℝ) / 2 * s ^ 3 + (1 : ℝ) / 2 * r ^ 2 * s3 - (5 : ℝ) / 2 * r ^ 2 * s + (1 : ℝ) / 2 * r * s ^ 2 * s3 + (1 : ℝ) / 2 * r ^ 3 * s3⟩ := by
    apply Complex.ext
    · simp only [p_t01, ρ2, M01, g, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    · simp only [p_t01, ρ2, M01, g, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
  have h_t10 : t10 = ⟨r + (5 : ℝ) / 2 * a + (5 : ℝ) / 2 * a * r + (1 : ℝ) / 2 * a * s * s3, s - (1 : ℝ) / 2 * a * s3 + (5 : ℝ) / 2 * a * s - (1 : ℝ) / 2 * a * r * s3⟩ := by
    apply Complex.ext
    · simp only [t10, M01, g, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    · simp only [t10, M01, g, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
  have h_p_t11 : p_t11 = ⟨6 * a + 2 * s ^ 2 + 2 * r ^ 2 + (15 : ℝ) / 2 * a * r + a ^ 2 - (3 : ℝ) / 2 * a * s * s3 + (7 : ℝ) / 2 * a * s ^ 2 + (7 : ℝ) / 2 * a * r ^ 2, -(5 : ℝ) / 2 * a * s - (1 : ℝ) / 2 * a * r * s3 - (1 : ℝ) / 2 * a * s ^ 2 * s3 - (1 : ℝ) / 2 * a * r ^ 2 * s3⟩ := by
    apply Complex.ext
    · simp only [p_t11, p_lam0, ρ2, M01, g, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    · simp only [p_t11, p_lam0, ρ2, M01, g, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
  have h_t01_1 : t01_1 = ⟨(5 : ℝ) / 2 + (5 : ℝ) / 2 * r + (1 : ℝ) / 2 * s * s3, (1 : ℝ) / 2 * s3 - (5 : ℝ) / 2 * s + (1 : ℝ) / 2 * r * s3⟩ := by
    apply Complex.ext
    · simp only [t01_1, M01, g, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    · simp only [t01_1, M01, g, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
  have h_p2_det0 : p2_det0 = ⟨36 * a ^ 2 + 18 * a * s ^ 2 + 18 * a * r ^ 2 + 90 * a ^ 2 * r + 18 * a ^ 3 + 2 * s ^ 4 + 4 * r ^ 2 * s ^ 2 + 2 * r ^ 4 + 20 * a * r * s ^ 2 + 20 * a * r ^ 3 - 18 * a ^ 2 * s * s3 + 52 * a ^ 2 * s ^ 2 + 96 * a ^ 2 * r ^ 2 + 20 * a ^ 3 * r + 2 * a ^ 4 - 4 * a * s ^ 3 * s3 + 8 * a * s ^ 4 - 4 * a * r ^ 2 * s * s3 + 16 * a * r ^ 2 * s ^ 2 + 8 * a * r ^ 4 - 20 * a ^ 2 * r * s * s3 + 40 * a ^ 2 * r * s ^ 2 + 40 * a ^ 2 * r ^ 3 - 4 * a ^ 3 * s * s3 + 8 * a ^ 3 * s ^ 2 + 8 * a ^ 3 * r ^ 2 - 8 * a ^ 2 * s ^ 3 * s3 + 6 * a ^ 2 * s ^ 4 - 8 * a ^ 2 * r ^ 2 * s * s3 + 12 * a ^ 2 * r ^ 2 * s ^ 2 + 6 * a ^ 2 * r ^ 4, 0⟩ := by
    apply Complex.ext
    · simp only [p2_det0, h_p_t00, h_p_t11, h_p_t01, h_t10, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      linear_combination (2 * a ^ 2 * s ^ 2) * hs3
    · simp only [p2_det0, h_p_t00, h_p_t11, h_p_t01, h_t10, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
  have h_p_det1 : p_det1 = ⟨18 * a + 4 * s ^ 2 + 4 * r ^ 2 + 20 * a * r + 10 * a ^ 2 - 4 * a * s * s3 + 11 * a * s ^ 2 + 11 * a * r ^ 2 + a ^ 2 * r + 3 * a ^ 3 - 3 * a ^ 2 * s * s3, 0⟩ := by
    apply Complex.ext
    · simp only [p_det1, h_p_t00, t11_1, t00_1, h_p_t11, h_t01_1, h_t10, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      linear_combination (-(1 : ℝ) / 4 * a ^ 2 - (1 : ℝ) / 2 * a ^ 2 * r - (1 : ℝ) / 4 * a ^ 2 * s ^ 2 - (1 : ℝ) / 4 * a ^ 2 * r ^ 2) * hs3
    · simp only [p_det1, h_p_t00, t11_1, t00_1, h_p_t11, h_t01_1, h_t10, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
  have h_w0_2 : w0_2 = ⟨5 * a + (5 : ℝ) / 2 * a ^ 2, -a * s3 - (1 : ℝ) / 2 * a ^ 2 * s3⟩ := by
    apply Complex.ext
    · simp only [w0_2, t11_1, e01, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    · simp only [w0_2, t11_1, e01, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
  have h_p_w0_1 : p_w0_1 = ⟨6 * a * r + 12 * a ^ 2 + 10 * a * s ^ 2 + 10 * a * r ^ 2 + 4 * a ^ 2 * r + 3 * a ^ 3 - 4 * a ^ 2 * s * s3 + (1 : ℝ) / 2 * a ^ 2 * s ^ 2 + (1 : ℝ) / 2 * a ^ 2 * r ^ 2 - (1 : ℝ) / 2 * a ^ 3 * r - (3 : ℝ) / 2 * a ^ 3 * s * s3, -6 * a * s - 6 * a ^ 2 * s3 - 4 * a ^ 2 * s - 2 * a * s ^ 2 * s3 - 2 * a * r ^ 2 * s3 - 4 * a ^ 2 * r * s3 - 3 * a ^ 3 * s3 + (1 : ℝ) / 2 * a ^ 3 * s - (3 : ℝ) / 2 * a ^ 2 * s ^ 2 * s3 - (3 : ℝ) / 2 * a ^ 2 * r ^ 2 * s3 - (3 : ℝ) / 2 * a ^ 3 * r * s3⟩ := by
    apply Complex.ext
    · simp only [p_w0_1, h_p_t11, e01, t11_1, p_ell0, h_t01_1, ell1, g, h_t10, t00_1, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      linear_combination (-(1 : ℝ) / 4 * a ^ 2 * r + (1 : ℝ) / 4 * a ^ 3 - (1 : ℝ) / 4 * a ^ 2 * s ^ 2 - (1 : ℝ) / 4 * a ^ 2 * r ^ 2 + (1 : ℝ) / 4 * a ^ 3 * r) * hs3
    · simp only [p_w0_1, h_p_t11, e01, t11_1, p_ell0, h_t01_1, ell1, g, h_t10, t00_1, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      linear_combination ((1 : ℝ) / 4 * a ^ 2 * s - (1 : ℝ) / 4 * a ^ 3 * s) * hs3
  have h_p2_w0_0 : p2_w0_0 = ⟨36 * a ^ 2 * r + 36 * a ^ 3 + 6 * a * r * s ^ 2 + 6 * a * r ^ 3 + 36 * a ^ 2 * s ^ 2 + 66 * a ^ 2 * r ^ 2 + 66 * a ^ 3 * r + 6 * a ^ 4 + 5 * a * s ^ 4 + 10 * a * r ^ 2 * s ^ 2 + 5 * a * r ^ 4 - 6 * a ^ 2 * r * s * s3 + 36 * a ^ 2 * r * s ^ 2 + 36 * a ^ 2 * r ^ 3 + 8 * a ^ 3 * s ^ 2 + 36 * a ^ 3 * r ^ 2 + 5 * a ^ 4 * r - 4 * a ^ 2 * s ^ 3 * s3 + 5 * a ^ 2 * s ^ 4 - 4 * a ^ 2 * r ^ 2 * s * s3 + 10 * a ^ 2 * r ^ 2 * s ^ 2 + 5 * a ^ 2 * r ^ 4 + 5 * a ^ 3 * r * s ^ 2 + 5 * a ^ 3 * r ^ 3 + a ^ 4 * s * s3 + a ^ 3 * s ^ 3 * s3 + a ^ 3 * r ^ 2 * s * s3, -36 * a ^ 2 * s - 6 * a * s ^ 3 - 6 * a * r ^ 2 * s - 30 * a ^ 2 * r * s - 36 * a ^ 3 * s - 8 * a ^ 2 * s ^ 3 - 6 * a ^ 2 * r ^ 2 * s3 - 8 * a ^ 2 * r ^ 2 * s + 6 * a ^ 3 * r * s3 - 28 * a ^ 3 * r * s - 5 * a ^ 4 * s - a * s ^ 4 * s3 - 2 * a * r ^ 2 * s ^ 2 * s3 - a * r ^ 4 * s3 - 4 * a ^ 2 * r * s ^ 2 * s3 - 4 * a ^ 2 * r ^ 3 * s3 + 4 * a ^ 3 * s ^ 2 * s3 - 5 * a ^ 3 * s ^ 3 + 4 * a ^ 3 * r ^ 2 * s3 - 5 * a ^ 3 * r ^ 2 * s + a ^ 4 * r * s3 - a ^ 2 * s ^ 4 * s3 - 2 * a ^ 2 * r ^ 2 * s ^ 2 * s3 - a ^ 2 * r ^ 4 * s3 + a ^ 3 * r * s ^ 2 * s3 + a ^ 3 * r ^ 3 * s3⟩ := by
    apply Complex.ext
    · simp only [p2_w0_0, h_p_t11, p_ell0, h_p_t01, ell1, g, h_t10, h_p_t00, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      linear_combination (-a ^ 3 * s ^ 2) * hs3
    · simp only [p2_w0_0, h_p_t11, p_ell0, h_p_t01, ell1, g, h_t10, h_p_t00, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      linear_combination (a ^ 2 * s ^ 3 + a ^ 2 * r ^ 2 * s - a ^ 3 * r * s) * hs3
  have h_p_w1_2 : p_w1_2 = ⟨6 + 5 * r + 3 * a + s * s3 - (1 : ℝ) / 2 * a * r + (5 : ℝ) / 2 * a ^ 2 - (3 : ℝ) / 2 * a * s * s3, 5 * s - r * s3 + 3 * a * s3 - (1 : ℝ) / 2 * a * s + (3 : ℝ) / 2 * a * r * s3 + (1 : ℝ) / 2 * a ^ 2 * s3⟩ := by
    apply Complex.ext
    · simp only [p_w1_2, g, t11_1, e01, h_t10, t00_1, ell1, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      linear_combination ((1 : ℝ) / 4 * a + (1 : ℝ) / 4 * a * r) * hs3
    · simp only [p_w1_2, g, t11_1, e01, h_t10, t00_1, ell1, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      linear_combination ((1 : ℝ) / 4 * a * s) * hs3
  have h_p_w1_1 : p_w1_1 = ⟨36 * a + 12 * s ^ 2 + 12 * r ^ 2 + 66 * a * r + 12 * a ^ 2 + 10 * r * s ^ 2 + 10 * r ^ 3 + 11 * a * s ^ 2 + 39 * a * r ^ 2 + 4 * a ^ 2 * r + 5 * a ^ 3 + 2 * s ^ 3 * s3 + 2 * r ^ 2 * s * s3 + (9 : ℝ) / 2 * a * r * s ^ 2 + (9 : ℝ) / 2 * a * r ^ 3 - 4 * a ^ 2 * s * s3 + (1 : ℝ) / 2 * a ^ 2 * s ^ 2 + (1 : ℝ) / 2 * a ^ 2 * r ^ 2 - (1 : ℝ) / 2 * a * s ^ 3 * s3 - (1 : ℝ) / 2 * a * r ^ 2 * s * s3, 36 * a * s + 10 * s ^ 3 + 10 * r ^ 2 * s - 6 * a * r * s3 + 28 * a * r * s + 6 * a ^ 2 * s3 + 4 * a ^ 2 * s - 2 * r * s ^ 2 * s3 - 2 * r ^ 3 * s3 - a * s ^ 2 * s3 + (9 : ℝ) / 2 * a * s ^ 3 - a * r ^ 2 * s3 + (9 : ℝ) / 2 * a * r ^ 2 * s + 4 * a ^ 2 * r * s3 + a ^ 3 * s3 + (1 : ℝ) / 2 * a * r * s ^ 2 * s3 + (1 : ℝ) / 2 * a * r ^ 3 * s3 + (3 : ℝ) / 2 * a ^ 2 * s ^ 2 * s3 + (3 : ℝ) / 2 * a ^ 2 * r ^ 2 * s3⟩ := by
    apply Complex.ext
    · simp only [p_w1_1, g, ρ2, h_p_t11, e01, t11_1, p_ell0, h_t01_1, ell1, h_t10, t00_1, h_p_t00, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      linear_combination (-(3 : ℝ) / 4 * a * s ^ 2 + (1 : ℝ) / 4 * a * r ^ 2 - (1 : ℝ) / 4 * a ^ 2 * r + (1 : ℝ) / 4 * a * r * s ^ 2 + (1 : ℝ) / 4 * a * r ^ 3 - (1 : ℝ) / 4 * a ^ 2 * s ^ 2 - (1 : ℝ) / 4 * a ^ 2 * r ^ 2) * hs3
    · simp only [p_w1_1, g, ρ2, h_p_t11, e01, t11_1, p_ell0, h_t01_1, ell1, h_t10, t00_1, h_p_t00, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      linear_combination (a * r * s - (1 : ℝ) / 4 * a ^ 2 * s + (1 : ℝ) / 4 * a * s ^ 3 + (1 : ℝ) / 4 * a * r ^ 2 * s) * hs3
  refine ⟨?_, ?_, ?_⟩
  · simp only [p_P00, P01, ρ2, h_p_det1, h_p2_det0, p2_adj1, p_ell0, h_p_w0_1, e01, h_p2_w0_0, ell1, h_p_w1_1, N1, B1, B2, B3, B4, ν, X, Y, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    linear_combination (-80 * a * s ^ 2 - 12 * s ^ 4 - 24 * r ^ 2 * s ^ 2 - 56 * a * r * s ^ 2 - 111 * a ^ 2 * s ^ 2 - 9 * a ^ 2 * r ^ 2 + 12 * a ^ 3 * r - 3 * a ^ 4 + 24 * a * s ^ 3 * s3 - (41 : ℝ) / 2 * a * s ^ 4 - 41 * a * r ^ 2 * s ^ 2 - (5 : ℝ) / 2 * a * r ^ 4 - (109 : ℝ) / 2 * a ^ 2 * r * s ^ 2 - (5 : ℝ) / 2 * a ^ 2 * r ^ 3 - 41 * a ^ 3 * s ^ 2 + 5 * a ^ 3 * r ^ 2 + (1 : ℝ) / 2 * a ^ 4 * r - (1 : ℝ) / 2 * a ^ 5 - 4 * s ^ 4 * s3 ^ 2 + 28 * a ^ 2 * s ^ 3 * s3 - (41 : ℝ) / 3 * a ^ 2 * s ^ 4 - (82 : ℝ) / 3 * a ^ 2 * r ^ 2 * s ^ 2 - a ^ 2 * r ^ 4 - (17 : ℝ) / 3 * a ^ 3 * r * s ^ 2 + a ^ 3 * r ^ 3 - (14 : ℝ) / 3 * a ^ 4 * s ^ 2 - 6 * a * s ^ 4 * s3 ^ 2 + 8 * a ^ 3 * s ^ 3 * s3 - 2 * a ^ 3 * s ^ 4 - 4 * a ^ 3 * r ^ 2 * s ^ 2 - (38 : ℝ) / 9 * a ^ 2 * s ^ 4 * s3 ^ 2 - (2 : ℝ) / 3 * a ^ 3 * s ^ 4 * s3 ^ 2) * hs3
  · simp only [p_P00, P01, ρ2, det2, t00_1, t11_1, h_p_det1, p_adj2, p_ell0, h_w0_2, e01, h_p_w0_1, ell1, h_p_w1_2, N2, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    linear_combination (-3 * a ^ 2 - 2 * a * s ^ 2 - 2 * a * r ^ 2 + (1 : ℝ) / 2 * a ^ 2 * r - 3 * a ^ 3 - (1 : ℝ) / 4 * a ^ 2 * s ^ 2 - (1 : ℝ) / 4 * a ^ 2 * r ^ 2 - a ^ 3 * r - (1 : ℝ) / 4 * a ^ 4) * hs3
  · simp only [P01, det2, t00_1, t11_1, adj3, e01, h_w0_2, N3, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    linear_combination (-(1 : ℝ) / 2 * a - (1 : ℝ) / 4 * a ^ 2) * hs3

private lemma h2x2_P_eq (a b lam M00 M11 P0 : ℝ) (g M01 ell0 ell1 ζ0 ζ1 : ℂ) :
    let p := (a : ℂ) * ζ0 + g * ζ1
    let q := star g * ζ0 + (b : ℂ) * ζ1
    let u00 := a * lam + a ^ 2 * M00 + Complex.normSq g * M11 + 2 * a * (star g * M01).re
    let u11 := b * lam + Complex.normSq g * M00 + b ^ 2 * M11 + 2 * b * (star g * M01).re
    let u01 := (lam : ℂ) * g + (a : ℂ) * (M00 : ℂ) * g + (b : ℂ) * (M11 : ℂ) * g +
      (a * b : ℂ) * M01 + g * g * star M01
    let v0 := (a : ℂ) * ell0 + g * ell1
    let v1 := star g * ell0 + (b : ℂ) * ell1
    P0 + 2 * (star ell0 * p + star ell1 * q).re +
      (M00 * Complex.normSq p + M11 * Complex.normSq q + 2 * (star p * M01 * q).re) =
    P0 + 2 * (star v0 * ζ0 + star v1 * ζ1).re +
      (u00 * Complex.normSq ζ0 + u11 * Complex.normSq ζ1 + 2 * (star ζ0 * u01 * ζ1).re) +
      lam * (-(a * Complex.normSq ζ0 + b * Complex.normSq ζ1 + 2 * (star ζ0 * g * ζ1).re)) := by
  intro p q u00 u11 u01 v0 v1
  simp only [p, q, u00, u11, u01, v0, v1, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma h2x2_GTh_facts (a b lam M00 M11 : ℝ) (g M01 ell0 ell1 : ℂ)
    (hδ : a * b - Complex.normSq g ≠ 0) :
    let t00 := (lam : ℂ) + (M00 : ℂ) * (a : ℂ) + M01 * star g
    let t01 := (M00 : ℂ) * g + M01 * (b : ℂ)
    let t10 := star M01 * (a : ℂ) + (M11 : ℂ) * star g
    let t11 := (lam : ℂ) + star M01 * g + (M11 : ℂ) * (b : ℂ)
    let u00 := a * lam + a ^ 2 * M00 + Complex.normSq g * M11 + 2 * a * (star g * M01).re
    let u11 := b * lam + Complex.normSq g * M00 + b ^ 2 * M11 + 2 * b * (star g * M01).re
    let u01 := (lam : ℂ) * g + (a : ℂ) * (M00 : ℂ) * g + (b : ℂ) * (M11 : ℂ) * g +
      (a * b : ℂ) * M01 + g * g * star M01
    let v0 := (a : ℂ) * ell0 + g * ell1
    let v1 := star g * ell0 + (b : ℂ) * ell1
    let δ := a * b - Complex.normSq g
    (t00 * t11 - t01 * t10).im = 0 ∧
    u00 * u11 - Complex.normSq u01 = δ * (t00 * t11 - t01 * t10).re ∧
    u11 * Complex.normSq v0 + u00 * Complex.normSq v1 - 2 * (star v0 * u01 * v1).re =
      δ * (star ell0 * ((a : ℂ) * (t11 * ell0 - t01 * ell1) + g * (-t10 * ell0 + t00 * ell1)) +
           star ell1 * (star g * (t11 * ell0 - t01 * ell1) + (b : ℂ) * (-t10 * ell0 + t00 * ell1))).re := by
  intro t00 t01 t10 t11 u00 u11 u01 v0 v1 δ
  have hu00 : (u00 : ℂ) = (a : ℂ) * t00 + g * t10 := by
    apply Complex.ext <;>
      (simp only [u00, t00, t10, Complex.normSq_apply, Complex.add_re, Complex.add_im,
         Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
         Complex.star_def, Complex.conj_re, Complex.conj_im]; ring)
  have hu01 : u01 = (a : ℂ) * t01 + g * t11 := by
    apply Complex.ext <;>
      (simp only [u01, t01, t11, Complex.add_re, Complex.add_im,
         Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
         Complex.star_def, Complex.conj_re, Complex.conj_im]; ring)
  have hu10 : star u01 = star g * t00 + (b : ℂ) * t10 := by
    apply Complex.ext <;>
      (simp only [u01, t00, t10, Complex.add_re, Complex.add_im,
         Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
         Complex.star_def, Complex.conj_re, Complex.conj_im]; ring)
  have hu11 : (u11 : ℂ) = star g * t01 + (b : ℂ) * t11 := by
    apply Complex.ext <;>
      (simp only [u11, t01, t11, Complex.normSq_apply, Complex.add_re, Complex.add_im,
         Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
         Complex.star_def, Complex.conj_re, Complex.conj_im]; ring)
  have hdet_eq : ((u00 * u11 - Complex.normSq u01 : ℝ) : ℂ) = (δ : ℂ) * (t00 * t11 - t01 * t10) := by
    have hl : ((u00 * u11 - Complex.normSq u01 : ℝ) : ℂ) = (u00 : ℂ) * (u11 : ℂ) - u01 * star u01 := by
      rw [Complex.star_def, Complex.mul_conj]; push_cast; ring
    have hgδ : (δ : ℂ) = (a : ℂ) * (b : ℂ) - g * star g := by
      rw [Complex.star_def, Complex.mul_conj]; simp only [δ]; push_cast; ring
    rw [hl, hu00, hu11, hu10, hu01, hgδ]; ring
  have him : (t00 * t11 - t01 * t10).im = 0 := by
    have h := congrArg Complex.im hdet_eq
    simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_mul, add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hδ
  have hre : u00 * u11 - Complex.normSq u01 = δ * (t00 * t11 - t01 * t10).re := by
    have h := congrArg Complex.re hdet_eq
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] at h
    exact h
  have hadj : u11 * Complex.normSq v0 + u00 * Complex.normSq v1 - 2 * (star v0 * u01 * v1).re =
      δ * (star ell0 * ((a : ℂ) * (t11 * ell0 - t01 * ell1) + g * (-t10 * ell0 + t00 * ell1)) +
           star ell1 * (star g * (t11 * ell0 - t01 * ell1) + (b : ℂ) * (-t10 * ell0 + t00 * ell1))).re := by
    have hlC : ((u11 * Complex.normSq v0 + u00 * Complex.normSq v1 : ℝ) : ℂ) -
        star v0 * u01 * v1 - star v1 * star u01 * v0 =
        (δ : ℂ) * (star ell0 * ((a : ℂ) * (t11 * ell0 - t01 * ell1) + g * (-t10 * ell0 + t00 * ell1)) +
                   star ell1 * (star g * (t11 * ell0 - t01 * ell1) + (b : ℂ) * (-t10 * ell0 + t00 * ell1))) := by
      have hnv0 : (Complex.normSq v0 : ℂ) = star v0 * v0 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj]
      have hnv1 : (Complex.normSq v1 : ℂ) = star v1 * v1 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj]
      have hgδ : (δ : ℂ) = (a : ℂ) * (b : ℂ) - g * star g := by
        rw [Complex.star_def, Complex.mul_conj]; simp only [δ]; push_cast; ring
      have hsv0 : star v0 = (a : ℂ) * star ell0 + star g * star ell1 := by
        simp only [v0, star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
      have hsv1 : star v1 = g * star ell0 + (b : ℂ) * star ell1 := by
        simp only [v1, star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
      push_cast; rw [hnv0, hnv1, hu11, hu00, hu10, hu01, hgδ, hsv0, hsv1]
      simp only [v0, v1]; ring
    have hreC := congrArg Complex.re hlC
    have hconj : (star v1 * star u01 * v0).re = (star v0 * u01 * v1).re := by
      have : star v1 * star u01 * v0 = star (star v0 * u01 * v1) := by simp [star_mul', mul_comm, mul_left_comm]
      rw [this, Complex.star_def, Complex.conj_re]
    have hmulre : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) * z).re = r * z.re := fun r z => by simp [Complex.mul_re]
    simp only [Complex.sub_re, Complex.ofReal_re, hconj, hmulre] at hreC
    linarith
  exact ⟨him, hre, hadj⟩

private lemma h2x2_comp_sq (u00 u11 P0 : ℝ) (u01 v0 v1 ζ0 ζ1 : ℂ) :
    let detGTh := u00 * u11 - Complex.normSq u01
    let w1 := (u00 : ℂ) * v1 - star u01 * v0
    u00 * (P0 + 2 * (star v0 * ζ0 + star v1 * ζ1).re +
      (u00 * Complex.normSq ζ0 + u11 * Complex.normSq ζ1 + 2 * (star ζ0 * u01 * ζ1).re)) =
    Complex.normSq ((u00 : ℂ) * ζ0 + u01 * ζ1 + v0) +
      detGTh * Complex.normSq ζ1 + 2 * (star w1 * ζ1).re + (u00 * P0 - Complex.normSq v0) ∧
    detGTh * (u00 * P0 - Complex.normSq v0) - Complex.normSq w1 =
      u00 * (P0 * detGTh - (u11 * Complex.normSq v0 + u00 * Complex.normSq v1 - 2 * (star v0 * u01 * v1).re)) ∧
    detGTh * (detGTh * Complex.normSq ζ1 + 2 * (star w1 * ζ1).re + (u00 * P0 - Complex.normSq v0)) =
      Complex.normSq ((detGTh : ℂ) * ζ1 + w1) + (detGTh * (u00 * P0 - Complex.normSq v0) - Complex.normSq w1) := by
  intro detGTh w1
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp only [detGTh, w1, Complex.normSq_apply, Complex.add_re, Complex.add_im,
       Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
       Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring)

set_option maxHeartbeats 600000 in
lemma P_geom_pos_of_pd (a b c : ℝ) (g p q : ℂ)
    (ha : 0 < a) (hδ : 0 < a * b - Complex.normSq g)
    (hschur : ∀ z0 z1 : ℂ,
      0 ≤ a * Complex.normSq z0 + b * Complex.normSq z1 + c +
        2 * (star z0 * g * z1).re + 2 * (star z0 * p).re + 2 * (star z1 * q).re) :
    0 < P_geom a b c g p q := by
  let r := g.re
  let s := -g.im
  have hg_re : g.re = r := rfl
  have hg_im : g.im = -s := by simp [s]
  let ρ2 := r ^ 2 + s ^ 2
  have hgn : Complex.normSq g = ρ2 := by simp [Complex.normSq_apply, r, s, ρ2]; ring
  let δ := a * b - ρ2
  have hδp : 0 < δ := by simpa [δ, hgn] using hδ
  have hb_eq : b = (ρ2 + δ) / a := by
    have : a * b = ρ2 + δ := by simp [δ]
    field_simp; linarith
  have hs3 : Real.sqrt 3 ^ 2 = 3 := sqrt3_sq
  have hs3m : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  let lam : ℝ := 6 + a + b + ρ2 + 5 * r - Real.sqrt 3 * s
  let P0 : ℝ := 24 + 6 * (a + b + 2 * r) + a * b + ρ2
  let ell0 : ℂ := 6 + (2 - ω) * g + (2 - ω ^ 2) * (b : ℂ)
  let ell1 : ℂ := 6 + (2 - ω) * (a : ℂ) + (2 - ω ^ 2) * star g
  let M00 : ℝ := 1 + b
  let M11 : ℝ := 1 + a
  let M01 : ℂ := 2 - ω + (1 - ω) * g
  -- Solve G * zeta = h, i.e., zeta = (1/δ) * [[b, -g], [-star g, a]] * (p, q)
  let ζ0 : ℂ := ((b : ℂ) * p - g * q) / (δ : ℂ)
  let ζ1 : ℂ := (-star g * p + (a : ℂ) * q) / (δ : ℂ)
  have hGz0 : (a : ℂ) * ζ0 + g * ζ1 = p := by
    have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hδp)
    have hdet : (a : ℂ) * (b : ℂ) - g * star g = (δ : ℂ) := by
      apply Complex.ext <;> (simp [Complex.mul_re, Complex.mul_im, δ, ρ2, r, s, pow_two]; try ring)
    simp only [ζ0, ζ1]; field_simp; linear_combination p * hdet
  have hGz1 : star g * ζ0 + (b : ℂ) * ζ1 = q := by
    have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hδp)
    have hdet : (a : ℂ) * (b : ℂ) - g * star g = (δ : ℂ) := by
      apply Complex.ext <;> (simp [Complex.mul_re, Complex.mul_im, δ, ρ2, r, s, pow_two]; try ring)
    simp only [ζ0, ζ1]; field_simp; linear_combination q * hdet
  have hslack : 0 ≤ c - (a * Complex.normSq ζ0 + b * Complex.normSq ζ1 + 2 * (star ζ0 * g * ζ1).re) := by
    have ht := hschur (-ζ0) (-ζ1)
    have h1 : (a : ℂ) * (-ζ0) + g * (-ζ1) = -p := by linear_combination -hGz0
    have h2 : star g * (-ζ0) + (b : ℂ) * (-ζ1) = -q := by linear_combination -hGz1
    have heq : a * Complex.normSq (-ζ0) + b * Complex.normSq (-ζ1) + c +
        2 * (star (-ζ0) * g * (-ζ1)).re + 2 * (star (-ζ0) * p).re + 2 * (star (-ζ1) * q).re =
        c - (a * Complex.normSq ζ0 + b * Complex.normSq ζ1 + 2 * (star ζ0 * g * ζ1).re) := by
      rw [← hGz0, ← hGz1]
      simp only [Complex.normSq_apply, Complex.neg_re, Complex.neg_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    linarith
  have hlam_pos : 0 < lam := by
    have hb_ge : ρ2 / a ≤ b := by
      rw [hb_eq]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (le_of_lt hδp)) (le_of_lt ha)
    have h0 := (H0_pos_of_lam0 a r s ha).1
    simp only [lam]; linarith
  -- G * Θ = λ G + G M G is Hermitian: entries u00, u11 (real), u01 (complex)
  let u00 : ℝ := a * lam + a ^ 2 * M00 + ρ2 * M11 + 2 * a * (star g * M01).re
  let u11 : ℝ := b * lam + ρ2 * M00 + b ^ 2 * M11 + 2 * b * (star g * M01).re
  let u01 : ℂ := (lam : ℂ) * g + (a : ℂ) * (M00 : ℂ) * g + (b : ℂ) * (M11 : ℂ) * g +
    (a * b : ℂ) * M01 + g * g * star M01
  let v0 : ℂ := (a : ℂ) * ell0 + g * ell1
  let v1 : ℂ := star g * ell0 + (b : ℂ) * ell1
  -- Exact identity P_geom = Q(ζ) + λ * (c - ζ^* G ζ)
  let Qζ : ℝ := P0 + 2 * (star v0 * ζ0 + star v1 * ζ1).re +
    (u00 * Complex.normSq ζ0 + u11 * Complex.normSq ζ1 + 2 * (star ζ0 * u01 * ζ1).re)
  have hP_eq : P_geom a b c g p q =
      Qζ + lam * (c - (a * Complex.normSq ζ0 + b * Complex.normSq ζ1 + 2 * (star ζ0 * g * ζ1).re)) := by
    have hPq : P_geom a b c g p q =
        P0 + 2 * (star ell0 * p + star ell1 * q).re + lam * c +
        (M00 * Complex.normSq p + M11 * Complex.normSq q + 2 * (star p * M01 * q).re) := by
      simp only [P_geom, P0, ell0, ell1, lam, M00, M11, M01, Complex.normSq_apply,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
        Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
        ω_sq_re, ω_sq_im, ω_re, ω_im, r, s, ρ2]
      ring_nf; try (simp only [hs3]; ring)
    rw [hPq, ← hGz0, ← hGz1]
    have h2 := h2x2_P_eq a b lam M00 M11 P0 g M01 ell0 ell1 ζ0 ζ1
    dsimp only at h2
    simp only [hgn] at h2
    linarith
  -- Check Θ = λ I + M G, det Θ (real part) and N
  let t00 : ℂ := (lam : ℂ) + (M00 : ℂ) * (a : ℂ) + M01 * star g
  let t01 : ℂ := (M00 : ℂ) * g + M01 * (b : ℂ)
  let t10 : ℂ := star M01 * (a : ℂ) + (M11 : ℂ) * star g
  let t11 : ℂ := (lam : ℂ) + star M01 * g + (M11 : ℂ) * (b : ℂ)
  let detTh : ℝ := (t00 * t11 - t01 * t10).re
  let N_val : ℝ := (P0 * (t00 * t11 - t01 * t10) -
    (star ell0 * ((a : ℂ) * (t11 * ell0 - t01 * ell1) + g * (-t10 * ell0 + t00 * ell1)) +
     star ell1 * (star g * (t11 * ell0 - t01 * ell1) + (b : ℂ) * (-t10 * ell0 + t00 * ell1)))).re
  have hGTh_all := h2x2_GTh_facts a b lam M00 M11 g M01 ell0 ell1 (by rw [hgn]; exact ne_of_gt hδp)
  dsimp only at hGTh_all
  simp only [hgn] at hGTh_all
  have hdetTh_im : (t00 * t11 - t01 * t10).im = 0 := hGTh_all.1
  have hdetGTh : u00 * u11 - Complex.normSq u01 = δ * detTh := hGTh_all.2.1
  -- Leading entry u00 = a * H0 + δ * (a + 1) > 0
  let lam0 : ℝ := 6 + a + ρ2 / a + ρ2 + 5 * r - Real.sqrt 3 * s
  let H0 : ℝ := 2 * lam0 - 6 + 4 * ρ2
  have ⟨hlam0_pos, hH0_pos⟩ := H0_pos_of_lam0 a r s ha
  have hu00_eq : u00 = a * H0 + δ * (a + 1) := by
    have ha_ne : a ≠ 0 := ne_of_gt ha
    simp only [u00, H0, lam0, lam, M00, M11, M01, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.re_ofNat,
      Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im, ω_re, ω_im, hb_eq, r, s, ρ2]
    field_simp; ring_nf; try (simp only [hs3]; ring)
  have hu00_pos : 0 < u00 := by rw [hu00_eq]; positivity
  -- detTh > 0 via D0 + δ D1 + δ^2 D2
  have hdetTh_pos : 0 < detTh := by
    let D0 := a ^ 3 * lam0 * H0
    let D1 := a * ((4 + 11 * a) * (r ^ 2 + s ^ 2) + a * (20 + a) * r -
      Real.sqrt 3 * a * (4 + 3 * a) * s + a * (18 + 10 * a + 3 * a ^ 2))
    let D2 := a * (a + 1) * (a + 2)
    have hD_exp : a ^ 3 * detTh = D0 + δ * D1 + δ ^ 2 * D2 := by
      have ha_ne : a ≠ 0 := ne_of_gt ha
      simp only [detTh, t00, t01, t10, t11, M00, M11, M01, lam, D0, D1, D2, lam0, H0,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
        Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
        ω_re, ω_im, hb_eq, r, s, ρ2]
      field_simp; ring_nf; simp only [hs3]; ring
    have hD0 : 0 < D0 := by simp only [D0]; positivity
    have hD1 : 0 < D1 := by
      have hdisc : 0 < 4 * (4 + 11 * a) * (a * (18 + 10 * a + 3 * a ^ 2)) -
          (a * (20 + a)) ^ 2 - (-Real.sqrt 3 * a * (4 + 3 * a)) ^ 2 := by
        have heq : 4 * (4 + 11 * a) * (a * (18 + 10 * a + 3 * a ^ 2)) -
            (a * (20 + a)) ^ 2 - (-Real.sqrt 3 * a * (4 + 3 * a)) ^ 2 =
            4 * a * (72 + 126 * a + 94 * a ^ 2 + 26 * a ^ 3) := by
          ring_nf; simp only [hs3]; ring
        rw [heq]; positivity
      have hi := two_var_pos (4 + 11 * a) (a * (20 + a)) (-Real.sqrt 3 * a * (4 + 3 * a))
        (a * (18 + 10 * a + 3 * a ^ 2)) r s (by positivity) hdisc
      have hi' : 0 < (4 + 11 * a) * (r ^ 2 + s ^ 2) + a * (20 + a) * r - Real.sqrt 3 * a * (4 + 3 * a) * s + a * (18 + 10 * a + 3 * a ^ 2) := by linarith
      exact mul_pos ha hi'
    have hD2 : 0 < D2 := by simp only [D2]; positivity
    have : 0 < a ^ 3 * detTh := by rw [hD_exp]; exact add_pos (add_pos hD0 (mul_pos hδp hD1)) (mul_pos (pow_pos hδp 2) hD2)
    exact pos_of_mul_pos_right this (le_of_lt (pow_pos ha 3))
  -- N_val > 0 via N0 + δ N1 + δ^2 N2 + δ^3 N3
  have hN_pos : 0 < N_val := by
    let b0 := ρ2 / a
    let P00 : ℝ := 24 + 6 * (a + b0 + 2 * r) + a * b0 + ρ2
    let ell0_0 : ℂ := 6 + (2 - ω) * g + (2 - ω ^ 2) * (b0 : ℂ)
    let ell1_0 : ℂ := 6 + (2 - ω) * (a : ℂ) + (2 - ω ^ 2) * star g
    let x0 : ℂ := (Real.sqrt a : ℂ)
    let y0 : ℂ := g / (Real.sqrt a : ℂ)
    let L0p : ℂ := x0 * ell0_0 + y0 * ell1_0
    let N0 : ℝ := a ^ 3 * lam0 * (P00 * H0 - Complex.normSq L0p)
    let X := r
    let Y := Real.sqrt 3 * s
    let ν := X ^ 2 + Y ^ 2 / 3
    let B1 := ν * (240 + 168 * X - 72 * Y + 54 * ν)
    let B2 := 432 + 624 * X - 240 * Y + 492 * X ^ 2 + 108 * Y ^ 2 - 168 * X * Y +
      (156 * X - 84 * Y) * ν + 38 * ν ^ 2
    let B3 := 168 + 72 * X - 168 * Y + 54 * X ^ 2 + 46 * Y ^ 2 - 84 * X * Y +
      (20 * X - 24 * Y) * ν + 6 * ν ^ 2
    let B4 := 60 + 24 * X - 24 * Y + 14 * ν
    let N1 : ℝ := 36 * ν ^ 2 + a * B1 + a ^ 2 * B2 + a ^ 3 * B3 + a ^ 4 * B4 + 6 * a ^ 5
    let Q2 := 36 + 36 * a + 16 * a ^ 2 + 2 * a ^ 3
    let L2r := 84 * a + 24 * a ^ 2
    let L2s := -Real.sqrt 3 * (36 * a + 24 * a ^ 2)
    let C2 := 120 * a + 60 * a ^ 2 + 16 * a ^ 3 + 2 * a ^ 4
    let N2 : ℝ := Q2 * (r ^ 2 + s ^ 2) + L2r * r + L2s * s + C2
    let N3 : ℝ := (a + 2) * (a ^ 2 + 6)
    have hN0_nn : 0 ≤ N0 := by
      -- Prove P00 * H0 - |L0p|^2 >= 0 from rank_one_sos at z = -L0p / H0!
      have hx0 : Complex.normSq x0 = a := by simp [x0, Complex.normSq_apply, Real.mul_self_sqrt (le_of_lt ha)]
      have hy0 : Complex.normSq y0 = b0 := by
        simp only [y0, b0, Complex.normSq_div, Complex.normSq_ofReal, hgn,
          Real.mul_self_sqrt (le_of_lt ha)]
      have hxy0 : star x0 * y0 = g := by
        have hsqa : (Real.sqrt a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr ha)
        simp only [x0, y0, Complex.star_def, Complex.conj_ofReal]; field_simp
      have hbridge : ∀ z : ℂ,
          P_geom a b0 (Complex.normSq z) g (star x0 * z) (star y0 * z) =
          P00 + 2 * (star L0p * z).re + H0 * Complex.normSq z := by
        intro z
        have hsqa : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt (le_of_lt ha)
        have hsqa_ne : Real.sqrt a ≠ 0 := Real.sqrt_ne_zero'.mpr ha
        have ha_ne : a ≠ 0 := ne_of_gt ha
        have hsx : (star x0 * z) = (Real.sqrt a : ℂ) * z := by simp [x0]
        have hsy : (star y0 * z) = star g / (Real.sqrt a : ℂ) * z := by simp [y0]
        rw [hsx, hsy]
        simp only [P_geom, P00, H0, lam0, L0p, x0, y0, ell0_0, ell1_0, b0,
          Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im, Complex.div_ofReal_re, Complex.div_ofReal_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
          Complex.star_def, Complex.conj_re, Complex.conj_im, ω_sq_re, ω_sq_im, ω_re, ω_im,
          hg_re, hg_im, ρ2]
        have hsqa2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt (le_of_lt ha)
        have hsqa3 : Real.sqrt a ^ 3 = a * Real.sqrt a := by rw [pow_succ, hsqa2]
        have hsqa4 : Real.sqrt a ^ 4 = a ^ 2 := by rw [show Real.sqrt a ^ 4 = (Real.sqrt a ^ 2) ^ 2 by ring, hsqa2]
        field_simp; ring_nf; simp only [hs3, hsqa4, hsqa3, hsqa2, hsqa]; try ring
      have hmin := hbridge (-L0p / (H0 : ℂ))
      rw [← hx0, ← hy0, ← hxy0] at hmin
      have hge0 : 0 ≤ P_geom (Complex.normSq x0) (Complex.normSq y0)
          (Complex.normSq (-L0p / (H0 : ℂ))) (star x0 * y0)
          (star x0 * (-L0p / (H0 : ℂ))) (star y0 * (-L0p / (H0 : ℂ))) := by
        rw [rank_one_sos]
        linarith [R0_nonneg x0 y0 (-L0p / (H0 : ℂ)), Complex.normSq_nonneg (Phi_geom x0 y0 (-L0p / (H0 : ℂ)))]
      rw [hmin] at hge0
      have heval : H0 * (P00 + 2 * (star L0p * (-L0p / (H0 : ℂ))).re + H0 * Complex.normSq (-L0p / (H0 : ℂ))) =
          P00 * H0 - Complex.normSq L0p := by
        have hHne : H0 ≠ 0 := ne_of_gt hH0_pos
        simp only [Complex.normSq_div, Complex.normSq_neg, Complex.normSq_ofReal,
          Complex.mul_re, Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.neg_re,
          Complex.neg_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
        field_simp; ring
      have : 0 ≤ P00 * H0 - Complex.normSq L0p := by rw [← heval]; exact mul_nonneg (le_of_lt hH0_pos) hge0
      simp only [N0]; positivity
    have hN1_p : 0 < N1 := N1_pos a r s ha
    have hN2_p : 0 < N2 := by
      have hdisc : 0 < 4 * Q2 * C2 - L2r ^ 2 - L2s ^ 2 := by
        have heq : 4 * Q2 * C2 - L2r ^ 2 - L2s ^ 2 =
            16 * a * (a ^ 6 + 16 * a ^ 5 + 112 * a ^ 4 + 318 * a ^ 3 + 588 * a ^ 2 + 936 * a + 1080) := by
          simp only [Q2, C2, L2r, L2s]; ring_nf; simp only [hs3]; ring
        rw [heq]; positivity
      exact two_var_pos Q2 L2r L2s C2 r s (by simp only [Q2]; positivity) hdisc
    have hN3_p : 0 < N3 := by simp only [N3]; positivity
    have hN_exp : a ^ 3 * N_val = N0 + δ * N1 + δ ^ 2 * N2 + δ ^ 3 * N3 := by
      have ha_ne : a ≠ 0 := ne_of_gt ha
      have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt (le_of_lt ha)
      have hsqa_ne : Real.sqrt a ≠ 0 := Real.sqrt_ne_zero'.mpr ha
      let u : ℝ := δ / a
      have hbu : b = b0 + u := by simp only [hb_eq, b0, u]; ring
      let t00_0 : ℂ := (lam0 : ℂ) + (1 + b0 : ℂ) * (a : ℂ) + M01 * star g
      let t00_1 : ℂ := ((1 + a : ℝ) : ℂ)
      let t01_0 : ℂ := (1 + b0 : ℂ) * g + M01 * (b0 : ℂ)
      let t01_1 : ℂ := g + M01
      let t11_0 : ℂ := (lam0 : ℂ) + star M01 * g + ((1 + a : ℝ) : ℂ) * (b0 : ℂ)
      let t11_1 : ℂ := ((2 + a : ℝ) : ℂ)
      let P01 : ℝ := 6 + a
      let e01 : ℂ := 2 - ω ^ 2
      have hlam_u : lam = lam0 + u := by simp only [lam, lam0, hbu]; ring
      have hP0_u : P0 = P00 + P01 * u := by simp only [P0, P00, P01, hbu]; ring
      have hell0_u : ell0 = ell0_0 + e01 * (u : ℂ) := by
        simp only [ell0, ell0_0, e01, hbu]; push_cast; ring
      have ht00_u : t00 = t00_0 + t00_1 * (u : ℂ) := by
        simp only [t00, t00_0, t00_1, M00, hlam_u, hbu]; push_cast; ring
      have ht01_u : t01 = t01_0 + t01_1 * (u : ℂ) := by
        simp only [t01, t01_0, t01_1, M00, hbu]; push_cast; ring
      have ht11_u : t11 = t11_0 + t11_1 * (u : ℂ) := by
        simp only [t11, t11_0, t11_1, M11, hlam_u, hbu]; push_cast; ring
      let det0 : ℂ := t00_0 * t11_0 - t01_0 * t10
      let det1 : ℂ := t00_0 * t11_1 + t00_1 * t11_0 - t01_1 * t10
      let det2 : ℂ := t00_1 * t11_1
      have hdet_u : t00 * t11 - t01 * t10 = det0 + det1 * (u : ℂ) + det2 * (u : ℂ) ^ 2 := by
        rw [ht00_u, ht01_u, ht11_u]; simp only [det0, det1, det2]; ring
      let w0_0 : ℂ := (a : ℂ) * (t11_0 * ell0_0 - t01_0 * ell1_0) + g * (-t10 * ell0_0 + t00_0 * ell1_0)
      let w0_1 : ℂ := (a : ℂ) * (t11_0 * e01 + t11_1 * ell0_0 - t01_1 * ell1_0) + g * (-t10 * e01 + t00_1 * ell1_0)
      let w0_2 : ℂ := (a : ℂ) * (t11_1 * e01)
      let w1_0 : ℂ := star g * (t11_0 * ell0_0 - t01_0 * ell1_0) + (b0 : ℂ) * (-t10 * ell0_0 + t00_0 * ell1_0)
      let w1_1 : ℂ := star g * (t11_0 * e01 + t11_1 * ell0_0 - t01_1 * ell1_0) + (b0 : ℂ) * (-t10 * e01 + t00_1 * ell1_0) + (-t10 * ell0_0 + t00_0 * ell1_0)
      let w1_2 : ℂ := star g * (t11_1 * e01) + (-t10 * e01 + t00_1 * ell1_0)
      let adj0 : ℂ := star ell0_0 * w0_0 + star ell1_0 * w1_0
      let adj1 : ℂ := star ell0_0 * w0_1 + star e01 * w0_0 + star ell1_0 * w1_1
      let adj2 : ℂ := star ell0_0 * w0_2 + star e01 * w0_1 + star ell1_0 * w1_2
      let adj3 : ℂ := star e01 * w0_2
      have hN_u : N_val = (P00 * det0 - adj0).re + u * (P00 * det1 + (P01 : ℂ) * det0 - adj1).re +
          u ^ 2 * (P00 * det2 + (P01 : ℂ) * det1 - adj2).re + u ^ 3 * ((P01 : ℂ) * det2 - adj3).re := by
        have hv : P0 * (t00 * t11 - t01 * t10) -
            (star ell0 * ((a : ℂ) * (t11 * ell0 - t01 * ell1) + g * (-t10 * ell0 + t00 * ell1)) +
             star ell1 * (star g * (t11 * ell0 - t01 * ell1) + (b : ℂ) * (-t10 * ell0 + t00 * ell1))) =
            (P00 * det0 - adj0) + (u : ℂ) * (P00 * det1 + (P01 : ℂ) * det0 - adj1) +
            (u : ℂ) ^ 2 * (P00 * det2 + (P01 : ℂ) * det1 - adj2) + (u : ℂ) ^ 3 * ((P01 : ℂ) * det2 - adj3) := by
          have : ell1 = ell1_0 := rfl
          rw [hP0_u, hdet_u, hell0_u, this, ht00_u, ht01_u, ht11_u, hbu]
          simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal,
            adj0, adj1, adj2, adj3, w0_0, w0_1, w0_2, w1_0, w1_1, w1_2]
          push_cast; ring
        simp only [N_val]; rw [hv]
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          sq, pow_three, Complex.mul_im]
        ring
      -- Define scaled polynomial versions (zero fractions!)
      let p_lam0 : ℝ := a * lam0
      let p_P00 : ℝ := a * P00
      let p_ell0 : ℂ := (a : ℂ) * ell0_0
      let p_t00 : ℂ := (a : ℂ) * t00_0
      let p_t01 : ℂ := (a : ℂ) * t01_0
      let p_t11 : ℂ := (a : ℂ) * t11_0
      have hplam0 : p_lam0 = 6 * a + a ^ 2 + ρ2 + a * ρ2 + 5 * a * r - Real.sqrt 3 * a * s := by
        simp only [p_lam0, lam0]; field_simp; try ring
      have hpP00 : p_P00 = 24 * a + 6 * a ^ 2 + 6 * ρ2 + 12 * a * r + a * ρ2 + a * ρ2 := by
        simp only [p_P00, P00, b0]; field_simp; try ring
      have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_ne
      have hpell0 : p_ell0 = 6 * (a : ℂ) + (2 - ω) * (a : ℂ) * g + (2 - ω ^ 2) * (ρ2 : ℂ) := by
        simp only [p_ell0, ell0_0, b0]; push_cast; field_simp [ha_c]; try ring
      have hpt00 : p_t00 = (p_lam0 : ℂ) + ((a : ℂ) + (ρ2 : ℂ)) * (a : ℂ) + (a : ℂ) * M01 * star g := by
        simp only [p_t00, t00_0, p_lam0, b0]; push_cast; field_simp [ha_c]; try ring
      have hpt01 : p_t01 = ((a : ℂ) + (ρ2 : ℂ)) * g + M01 * (ρ2 : ℂ) := by
        simp only [p_t01, t01_0, b0]; push_cast; field_simp [ha_c]; try ring
      have hpt11 : p_t11 = (p_lam0 : ℂ) + (a : ℂ) * star M01 * g + ((1 + a : ℝ) : ℂ) * (ρ2 : ℂ) := by
        simp only [p_t11, t11_0, p_lam0, b0]; push_cast; field_simp [ha_c]; try ring
      have hN0_simp : P00 * H0 - Complex.normSq L0p =
          P00 * H0 - (a * Complex.normSq ell0_0 + b0 * Complex.normSq ell1_0 + 2 * (g * star ell0_0 * ell1_0).re) := by
        have hx0' : Complex.normSq x0 = a := by simp [x0, Complex.normSq_apply, Real.mul_self_sqrt (le_of_lt ha)]
        have hy0' : Complex.normSq y0 = b0 := by simp only [y0, b0, Complex.normSq_div, Complex.normSq_ofReal, hgn, Real.mul_self_sqrt (le_of_lt ha)]
        have hxy0' : star x0 * y0 = g := by have : (Real.sqrt a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqa_ne; simp only [x0, y0, Complex.star_def, Complex.conj_ofReal]; field_simp
        have hL_eq : Complex.normSq L0p = Complex.normSq x0 * Complex.normSq ell0_0 + Complex.normSq y0 * Complex.normSq ell1_0 + 2 * ((star x0 * y0) * star ell0_0 * ell1_0).re := by
          simp only [L0p, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
        rw [hL_eq, hx0', hy0', hxy0']
      have hRe_scale : ∀ (k : ℕ) (z : ℂ), a ^ k * z.re = ((a : ℂ) ^ k * z).re := by
        intro k z; simp [← Complex.ofReal_pow, Complex.mul_re]
      have hpow_s3_3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hs3]
      have hpow_s3_4 : Real.sqrt 3 ^ 4 = 9 := by rw [show Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 by ring, hs3]; norm_num
      have hcert := cert_hc123 a r s (Real.sqrt 3) hs3
      dsimp only at hcert
      have hM01_c : M01 = ⟨(5 : ℝ) / 2 + (3 : ℝ) / 2 * r + (1 : ℝ) / 2 * s * Real.sqrt 3, (1 : ℝ) / 2 * Real.sqrt 3 - (3 : ℝ) / 2 * s + (1 : ℝ) / 2 * r * Real.sqrt 3⟩ := by
        apply Complex.ext <;> (simp only [M01, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, ω_re, ω_im, hg_re, hg_im]; ring)
      have hpell0_c : p_ell0 = ⟨6 * a + (5 : ℝ) / 2 * s ^ 2 + (5 : ℝ) / 2 * r ^ 2 + (5 : ℝ) / 2 * a * r + (1 : ℝ) / 2 * a * s * Real.sqrt 3, -(5 : ℝ) / 2 * a * s - (1 : ℝ) / 2 * s ^ 2 * Real.sqrt 3 - (1 : ℝ) / 2 * r ^ 2 * Real.sqrt 3 + (1 : ℝ) / 2 * a * r * Real.sqrt 3⟩ := by
        rw [hpell0]
        apply Complex.ext <;> (simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, ω_re, ω_im, ω_sq_re, ω_sq_im, hg_re, hg_im, ρ2]; ring)
      have hell1_c : ell1_0 = ⟨6 + (5 : ℝ) / 2 * r + (5 : ℝ) / 2 * a + (1 : ℝ) / 2 * s * Real.sqrt 3, (5 : ℝ) / 2 * s - (1 : ℝ) / 2 * r * Real.sqrt 3 + (1 : ℝ) / 2 * a * Real.sqrt 3⟩ := by
        apply Complex.ext <;> (simp only [ell1_0, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.star_def, Complex.conj_re, Complex.conj_im, ω_re, ω_im, ω_sq_re, ω_sq_im, hg_re, hg_im]; ring)
      have he01_c : e01 = ⟨(5 : ℝ) / 2, -(1 : ℝ) / 2 * Real.sqrt 3⟩ := by
        apply Complex.ext <;> (simp only [e01, Complex.sub_re, Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat, ω_sq_re, ω_sq_im]; ring)
      have hg_c : g = ⟨r, -s⟩ := Complex.ext hg_re hg_im
      have hplam0' : p_lam0 = 6 * a + a ^ 2 + (r ^ 2 + s ^ 2) + a * (r ^ 2 + s ^ 2) + 5 * a * r - Real.sqrt 3 * a * s := by
        rw [hplam0]
      have hpP00' : p_P00 = 24 * a + 6 * a ^ 2 + 6 * (r ^ 2 + s ^ 2) + 12 * a * r + 2 * a * (r ^ 2 + s ^ 2) := by
        rw [hpP00]; simp only [ρ2]; ring
      have hc3 : ((P01 : ℂ) * det2 - adj3).re = N3 := by
        have h := hcert.2.2
        rw [← he01_c] at h
        simpa only [P01, det2, adj3, w0_2, t00_1, t11_1, N3] using h
      have hc2 : a * (P00 * det2 + (P01 : ℂ) * det1 - adj2).re = N2 := by
        rw [show a = a ^ 1 by ring, hRe_scale 1]; simp only [pow_one]
        have hsc : (a : ℂ) * ((P00 : ℂ) * det2 + (P01 : ℂ) * det1 - adj2) =
            (p_P00 : ℂ) * det2 + (P01 : ℂ) * (p_t00 * t11_1 + t00_1 * p_t11 - t01_1 * ((a : ℂ) * t10)) -
            (star p_ell0 * w0_2 + star e01 * ((a : ℂ) * (p_t11 * e01 + t11_1 * p_ell0 - t01_1 * ((a : ℂ) * ell1_0)) + (a : ℂ) * g * (-t10 * e01 + t00_1 * ell1_0)) +
             star ell1_0 * ((a : ℂ) * (star g * (t11_1 * e01) + (-t10 * e01 + t00_1 * ell1_0)))) := by
          have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_ne
          simp only [det1, adj2, w0_1, w1_2, p_P00, p_t00, p_t01, p_t11, p_ell0, b0,
            star_mul', Complex.star_def, Complex.conj_ofReal]
          push_cast; field_simp [ha_c]; try ring
        rw [hsc]
        have h := hcert.2.1
        rw [← hpP00', ← hplam0', ← hM01_c, ← hpell0_c, ← hell1_c, ← he01_c, ← hg_c] at h
        change _ at h; simp only [show r ^ 2 + s ^ 2 = ρ2 from rfl] at h
        have : p_t00 = (p_lam0 : ℂ) + ((a + ρ2 : ℝ) : ℂ) * (a : ℂ) + (a : ℂ) * M01 * star g := by rw [hpt00]; push_cast; ring
        have hpt01' : p_t01 = ((a + ρ2 : ℝ) : ℂ) * g + M01 * (ρ2 : ℂ) := by rw [hpt01]; push_cast; ring
        have hpt11' : p_t11 = (p_lam0 : ℂ) + (a : ℂ) * star M01 * g + ((1 + a : ℝ) : ℂ) * (ρ2 : ℂ) := by rw [hpt11]
        rw [← this, ← hpt11'] at h
        simpa only [P01, det2, t00_1, t01_1, t11_1, t10, M11, w0_2, ρ2, N2, Q2, L2r, L2s, C2] using h
      have hc0 : a ^ 3 * (P00 * det0 - adj0).re = N0 := by
        dsimp only [N0]; rw [hN0_simp]
        have hG0_det : (a : ℂ) * (b0 : ℂ) - g * star g = 0 := by
          have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_ne
          have hgg : g * star g = (ρ2 : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj, hgn]
          simp only [b0]; push_cast; field_simp; linear_combination -hgg
        have htr_eq : (1 + b0 : ℂ) * (a : ℂ) + M01 * star g + star M01 * g + ((1 + a : ℝ) : ℂ) * (b0 : ℂ) =
            ((lam0 - 6 + 4 * ρ2 : ℝ) : ℂ) := by
          apply Complex.ext
          · simp only [M01, lam0, b0, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
              Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
              ω_re, ω_im, hg_re, hg_im, ρ2]
            field_simp; ring
          · simp only [M01, Complex.add_im, Complex.sub_im, Complex.mul_re, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
              Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
              ω_re, ω_im, hg_re, hg_im]
            ring
        have hdet0_eq : det0 = (lam0 : ℂ) * (H0 : ℂ) := by
          have hf : det0 = (lam0 : ℂ) * ((lam0 : ℂ) + ((1 + b0 : ℂ) * (a : ℂ) + M01 * star g + star M01 * g + ((1 + a : ℝ) : ℂ) * (b0 : ℂ))) := by
            simp only [det0, t00_0, t01_0, t10, t11_0, M11]
            linear_combination ((1 + b0 : ℂ) * ((1 + a : ℝ) : ℂ) - M01 * star M01) * hG0_det
          rw [hf, htr_eq]; simp only [H0]; push_cast; ring
        have hw0_eq : w0_0 = (lam0 : ℂ) * ((a : ℂ) * ell0_0 + g * ell1_0) := by
          simp only [w0_0, t00_0, t01_0, t10, t11_0, M11]
          linear_combination (((1 + a : ℝ) : ℂ) * ell0_0 - M01 * ell1_0) * hG0_det
        have hw1_eq : w1_0 = (lam0 : ℂ) * (star g * ell0_0 + (b0 : ℂ) * ell1_0) := by
          simp only [w1_0, t00_0, t01_0, t10, t11_0, M11]
          linear_combination (-star M01 * ell0_0 + (1 + b0 : ℂ) * ell1_0) * hG0_det
        have hadj0_eq : adj0.re = lam0 * (a * Complex.normSq ell0_0 + b0 * Complex.normSq ell1_0 + 2 * (g * star ell0_0 * ell1_0).re) := by
          simp only [adj0]; rw [hw0_eq, hw1_eq]
          simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
          ring
        rw [hdet0_eq, Complex.sub_re, show ((P00 : ℂ) * ((lam0 : ℂ) * (H0 : ℂ))).re = P00 * (lam0 * H0) by
          have : ((P00 : ℂ) * ((lam0 : ℂ) * (H0 : ℂ))) = ((P00 * (lam0 * H0) : ℝ) : ℂ) := by push_cast; ring
          rw [this, Complex.ofReal_re], hadj0_eq]; ring
      have hc1 : a ^ 2 * (P00 * det1 + (P01 : ℂ) * det0 - adj1).re = N1 := by
        rw [hRe_scale 2]
        have hsc : (a : ℂ) ^ 2 * ((P00 : ℂ) * det1 + (P01 : ℂ) * det0 - adj1) =
            (p_P00 : ℂ) * (p_t00 * t11_1 + t00_1 * p_t11 - t01_1 * ((a : ℂ) * t10)) +
            (P01 : ℂ) * (p_t00 * p_t11 - p_t01 * ((a : ℂ) * t10)) -
            (star p_ell0 * ((a : ℂ) * (p_t11 * e01 + t11_1 * p_ell0 - t01_1 * ((a : ℂ) * ell1_0)) + (a : ℂ) * g * (-t10 * e01 + t00_1 * ell1_0)) +
             star e01 * ((a : ℂ) * (p_t11 * p_ell0 - p_t01 * ((a : ℂ) * ell1_0)) + (a : ℂ) * g * (-t10 * p_ell0 + p_t00 * ell1_0)) +
             star ell1_0 * ((a : ℂ) * (star g * (p_t11 * e01 + t11_1 * p_ell0 - t01_1 * ((a : ℂ) * ell1_0)) + (ρ2 : ℂ) * (-t10 * e01 + t00_1 * ell1_0) + (-t10 * p_ell0 + p_t00 * ell1_0)))) := by
          have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_ne
          simp only [det0, det1, adj1, w0_0, w0_1, w1_1, p_P00, p_t00, p_t01, p_t11, p_ell0, b0,
            star_mul', Complex.star_def, Complex.conj_ofReal]
          push_cast; field_simp [ha_c]; try ring
        rw [hsc]
        have h := hcert.1
        rw [← hpP00', ← hplam0', ← hM01_c, ← hpell0_c, ← hell1_c, ← he01_c, ← hg_c] at h
        simp only [show r ^ 2 + s ^ 2 = ρ2 from rfl] at h
        have hpt00' : p_t00 = (p_lam0 : ℂ) + ((a + ρ2 : ℝ) : ℂ) * (a : ℂ) + (a : ℂ) * M01 * star g := by rw [hpt00]; push_cast; ring
        have hpt01' : p_t01 = ((a + ρ2 : ℝ) : ℂ) * g + M01 * (ρ2 : ℂ) := by rw [hpt01]; push_cast; ring
        have hpt11' : p_t11 = (p_lam0 : ℂ) + (a : ℂ) * star M01 * g + ((1 + a : ℝ) : ℂ) * (ρ2 : ℂ) := by rw [hpt11]
        rw [← hpt00', ← hpt01', ← hpt11'] at h
        simpa only [P01, t00_1, t01_1, t11_1, t10, M11, ρ2, N1, B1, B2, B3, B4, ν, X, Y] using h
      rw [hN_u]
      have hu1 : a ^ 3 * (u * (P00 * det1 + (P01 : ℂ) * det0 - adj1).re) = δ * (a ^ 2 * (P00 * det1 + (P01 : ℂ) * det0 - adj1).re) := by
        simp only [u]; field_simp
      have hu2 : a ^ 3 * (u ^ 2 * (P00 * det2 + (P01 : ℂ) * det1 - adj2).re) = δ ^ 2 * (a * (P00 * det2 + (P01 : ℂ) * det1 - adj2).re) := by
        simp only [u]; field_simp
      have hu3 : a ^ 3 * (u ^ 3 * ((P01 : ℂ) * det2 - adj3).re) = δ ^ 3 * ((P01 : ℂ) * det2 - adj3).re := by
        simp only [u]; field_simp
      linear_combination hc0 + hu1 + δ * hc1 + hu2 + δ ^ 2 * hc2 + hu3 + δ ^ 3 * hc3
    have : 0 < a ^ 3 * N_val := by rw [hN_exp]; positivity
    exact pos_of_mul_pos_right this (le_of_lt (pow_pos ha 3))
  -- Complete the Hermitian square on Qζ!
  let detGTh : ℝ := u00 * u11 - Complex.normSq u01
  have hdetGTh_pos : 0 < detGTh := by dsimp only [detGTh]; rw [hdetGTh]; positivity
  let w1 : ℂ := (u00 : ℂ) * v1 - star u01 * v0
  have hcsq := h2x2_comp_sq u00 u11 P0 u01 v0 v1 ζ0 ζ1
  dsimp only at hcsq
  have hcomp1 : u00 * Qζ =
      Complex.normSq ((u00 : ℂ) * ζ0 + u01 * ζ1 + v0) +
      detGTh * Complex.normSq ζ1 + 2 * (star w1 * ζ1).re +
      (u00 * P0 - Complex.normSq v0) := hcsq.1
  have hadj_eq : u11 * Complex.normSq v0 + u00 * Complex.normSq v1 - 2 * (star v0 * u01 * v1).re =
      δ * (star ell0 * ((a : ℂ) * (t11 * ell0 - t01 * ell1) + g * (-t10 * ell0 + t00 * ell1)) +
           star ell1 * (star g * (t11 * ell0 - t01 * ell1) + (b : ℂ) * (-t10 * ell0 + t00 * ell1))).re := hGTh_all.2.2
  have hcomp2 : detGTh * (detGTh * Complex.normSq ζ1 + 2 * (star w1 * ζ1).re + (u00 * P0 - Complex.normSq v0)) =
      Complex.normSq ((detGTh : ℂ) * ζ1 + w1) + u00 * δ * N_val := by
    have h2 : P0 * detGTh - (u11 * Complex.normSq v0 + u00 * Complex.normSq v1 - 2 * (star v0 * u01 * v1).re) =
        δ * N_val := by
      dsimp only [detGTh]; rw [hdetGTh, hadj_eq]
      have hre_mul : ((P0 : ℂ) * (t00 * t11 - t01 * t10)).re = P0 * detTh := by
        simp only [detTh, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      simp only [N_val, Complex.sub_re, hre_mul]; ring
    rw [hcsq.2.2, hcsq.2.1, h2]; ring
  have hQζ_pos : 0 < Qζ := by
    have hpos1 : 0 < detGTh * (detGTh * Complex.normSq ζ1 + 2 * (star w1 * ζ1).re + (u00 * P0 - Complex.normSq v0)) := by
      rw [hcomp2]
      have : 0 < u00 * δ * N_val := by positivity
      linarith [Complex.normSq_nonneg ((detGTh : ℂ) * ζ1 + w1)]
    have hpos2 : 0 < detGTh * Complex.normSq ζ1 + 2 * (star w1 * ζ1).re + (u00 * P0 - Complex.normSq v0) :=
      pos_of_mul_pos_right hpos1 (le_of_lt hdetGTh_pos)
    have hpos3 : 0 < u00 * Qζ := by
      rw [hcomp1]
      linarith [Complex.normSq_nonneg ((u00 : ℂ) * ζ0 + u01 * ζ1 + v0)]
    exact pos_of_mul_pos_right hpos3 (le_of_lt hu00_pos)
  rw [hP_eq]
  linarith [mul_nonneg (le_of_lt hlam_pos) hslack]

noncomputable def c0_a4 (u v w : ℂ) : ℝ :=
  Complex.normSq u + Complex.normSq v + Complex.normSq w + 2 * ((1 - ω) * u * w * star v).re

noncomputable def qKq_a4 (u v w q1 q2 q3 : ℂ) : ℝ :=
  let K12 := (1 - ω ^ 2) * u + v * star w
  let K13 := u * w + (1 - ω) * v
  let K23 := (1 - ω ^ 2) * w + v * star u
  Complex.normSq q1 + Complex.normSq q2 + Complex.normSq q3 +
    2 * (star q1 * K12 * q2 + star q1 * K13 * q3 + star q2 * K23 * q3).re

lemma normalization_id (u v w q1 q2 q3 : ℂ) (h1 : q1 ≠ 0) (h2 : q2 ≠ 0) (h3 : q3 ≠ 0) :
    let n1 := (1 - Complex.normSq q1) / Complex.normSq q1
    let n2 := (1 - Complex.normSq q2) / Complex.normSq q2
    let n3 := (1 - Complex.normSq q3) / Complex.normSq q3
    let h12 := u / (q1 * star q2) - 1
    let h13 := v / (q1 * star q3) - 1
    let h23 := w / (q2 * star q3) - 1
    c0_a4 u v w + qKq_a4 u v w q1 q2 q3 =
      Complex.normSq q1 * Complex.normSq q2 * Complex.normSq q3 * P_geom n1 n2 n3 h12 h13 h23 := by
  intro n1 n2 n3 h12 h13 h23
  have hs3 : Real.sqrt 3 ^ 2 = 3 := sqrt3_sq
  have hQ1 : Complex.normSq q1 ≠ 0 := ne_of_gt (Complex.normSq_pos.mpr h1)
  have hQ2 : Complex.normSq q2 ≠ 0 := ne_of_gt (Complex.normSq_pos.mpr h2)
  have hQ3 : Complex.normSq q3 ≠ 0 := ne_of_gt (Complex.normSq_pos.mpr h3)
  have h1s : star q2 ≠ 0 := star_ne_zero.mpr h2
  have h2s : star q3 ≠ 0 := star_ne_zero.mpr h3
  have hu : u = q1 * star q2 * (1 + h12) := by
    have hne : q1 * star q2 ≠ 0 := mul_ne_zero h1 h1s
    simp only [h12]; rw [show 1 + (u / (q1 * star q2) - 1) = u / (q1 * star q2) by ring, mul_div_cancel₀ _ hne]
  have hv : v = q1 * star q3 * (1 + h13) := by
    have hne : q1 * star q3 ≠ 0 := mul_ne_zero h1 h2s
    simp only [h13]; rw [show 1 + (v / (q1 * star q3) - 1) = v / (q1 * star q3) by ring, mul_div_cancel₀ _ hne]
  have hw : w = q2 * star q3 * (1 + h23) := by
    have hne : q2 * star q3 ≠ 0 := mul_ne_zero h2 h2s
    simp only [h23]; rw [show 1 + (w / (q2 * star q3) - 1) = w / (q2 * star q3) by ring, mul_div_cancel₀ _ hne]
  have hn1 : Complex.normSq q1 * (1 + n1) = 1 := by simp only [n1]; field_simp; ring
  have hn2 : Complex.normSq q2 * (1 + n2) = 1 := by simp only [n2]; field_simp; ring
  have hn3 : Complex.normSq q3 * (1 + n3) = 1 := by simp only [n3]; field_simp; ring
  have hqst : ∀ z : ℂ, z * star z = (Complex.normSq z : ℂ) := fun z => Complex.mul_conj z
  let Q1 := Complex.normSq q1; let Q2 := Complex.normSq q2; let Q3 := Complex.normSq q3
  have hc0 : c0_a4 u v w = Q1 * Q2 * Q3 *
      ((1 + n3) * Complex.normSq (1 + h12) + (1 + n2) * Complex.normSq (1 + h13) +
       (1 + n1) * Complex.normSq (1 + h23) +
       2 * ((1 - ω) * (1 + h12) * (1 + h23) * star (1 + h13)).re) := by
    rw [hu, hv, hw]
    simp only [c0_a4, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj]
    have ht : (1 - ω) * (q1 * star q2 * (1 + h12)) * (q2 * star q3 * (1 + h23)) *
        star (q1 * star q3 * (1 + h13)) =
        ((Q1 * Q2 * Q3 : ℝ) : ℂ) * ((1 - ω) * (1 + h12) * (1 + h23) * star (1 + h13)) := by
      simp only [star_mul', star_star, Q1, Q2, Q3, Complex.ofReal_mul]
      linear_combination
        (q2 * star q2 * (q3 * star q3) * ((1 - ω) * (1 + h12) * (1 + h23) * star (1 + h13))) * hqst q1 +
        ((Complex.normSq q1 : ℂ) * (q3 * star q3) * ((1 - ω) * (1 + h12) * (1 + h23) * star (1 + h13))) * hqst q2 +
        ((Complex.normSq q1 : ℂ) * (Complex.normSq q2 : ℂ) * ((1 - ω) * (1 + h12) * (1 + h23) * star (1 + h13))) * hqst q3
    simp only [← Complex.star_def] at *; rw [ht]; simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    linear_combination
      Q1 * Q2 * (Complex.normSq (1 + h12)) * (-hn3) +
      Q1 * Q3 * (Complex.normSq (1 + h13)) * (-hn2) +
      Q2 * Q3 * (Complex.normSq (1 + h23)) * (-hn1)
  have hKq : qKq_a4 u v w q1 q2 q3 = Q1 * Q2 * Q3 *
      ((1 + n2) * (1 + n3) + (1 + n1) * (1 + n3) + (1 + n1) * (1 + n2) +
       2 * ((1 - ω ^ 2) * (1 + n3) * (1 + h12) + (1 + h13) * star (1 + h23) +
            (1 + h12) * (1 + h23) + (1 - ω) * (1 + n2) * (1 + h13) +
            (1 - ω ^ 2) * (1 + n1) * (1 + h23) + (1 + h13) * star (1 + h12)).re) := by
    rw [hu, hv, hw]
    simp only [qKq_a4]
    have ht1 : star q1 * ((1 - ω ^ 2) * (q1 * star q2 * (1 + h12)) +
        q1 * star q3 * (1 + h13) * star (q2 * star q3 * (1 + h23))) * q2 =
        ((Q1 * Q2 * Q3 : ℝ) : ℂ) * ((1 - ω ^ 2) * (1 + n3) * (1 + h12) + (1 + h13) * star (1 + h23)) := by
      simp only [star_mul', star_star, Q1, Q2, Q3, Complex.ofReal_mul]
      have : (Complex.normSq q3 : ℂ) * (1 + (n3 : ℂ)) = 1 := by exact_mod_cast hn3
      linear_combination
        (q2 * star q2 * (1 - ω ^ 2) * (1 + h12) + q2 * star q2 * (q3 * star q3) * (1 + h13) * star (1 + h23)) * hqst q1 +
        ((Complex.normSq q1 : ℂ) * (1 - ω ^ 2) * (1 + h12) + (Complex.normSq q1 : ℂ) * (q3 * star q3) * (1 + h13) * star (1 + h23)) * hqst q2 +
        ((Complex.normSq q1 : ℂ) * (Complex.normSq q2 : ℂ) * (1 + h13) * star (1 + h23)) * hqst q3 +
        ((Complex.normSq q1 : ℂ) * (Complex.normSq q2 : ℂ) * (1 - ω ^ 2) * (1 + h12)) * (-this)
    have ht2 : star q1 * (q1 * star q2 * (1 + h12) * (q2 * star q3 * (1 + h23)) +
        (1 - ω) * (q1 * star q3 * (1 + h13))) * q3 =
        ((Q1 * Q2 * Q3 : ℝ) : ℂ) * ((1 + h12) * (1 + h23) + (1 - ω) * (1 + n2) * (1 + h13)) := by
      simp only [star_mul', star_star, Q1, Q2, Q3, Complex.ofReal_mul]
      have : (Complex.normSq q2 : ℂ) * (1 + (n2 : ℂ)) = 1 := by exact_mod_cast hn2
      linear_combination
        (q2 * star q2 * (q3 * star q3) * (1 + h12) * (1 + h23) + q3 * star q3 * (1 - ω) * (1 + h13)) * hqst q1 +
        ((Complex.normSq q1 : ℂ) * (q3 * star q3) * (1 + h12) * (1 + h23)) * hqst q2 +
        ((Complex.normSq q1 : ℂ) * (Complex.normSq q2 : ℂ) * (1 + h12) * (1 + h23) + (Complex.normSq q1 : ℂ) * (1 - ω) * (1 + h13)) * hqst q3 +
        ((Complex.normSq q1 : ℂ) * (Complex.normSq q3 : ℂ) * (1 - ω) * (1 + h13)) * (-this)
    have ht3 : star q2 * ((1 - ω ^ 2) * (q2 * star q3 * (1 + h23)) +
        q1 * star q3 * (1 + h13) * star (q1 * star q2 * (1 + h12))) * q3 =
        ((Q1 * Q2 * Q3 : ℝ) : ℂ) * ((1 - ω ^ 2) * (1 + n1) * (1 + h23) + (1 + h13) * star (1 + h12)) := by
      simp only [star_mul', star_star, Q1, Q2, Q3, Complex.ofReal_mul]
      have : (Complex.normSq q1 : ℂ) * (1 + (n1 : ℂ)) = 1 := by exact_mod_cast hn1
      linear_combination
        (q2 * star q2 * (q3 * star q3) * (1 + h13) * star (1 + h12)) * hqst q1 +
        (q3 * star q3 * (1 - ω ^ 2) * (1 + h23) + (Complex.normSq q1 : ℂ) * (q3 * star q3) * (1 + h13) * star (1 + h12)) * hqst q2 +
        ((Complex.normSq q2 : ℂ) * (1 - ω ^ 2) * (1 + h23) + (Complex.normSq q1 : ℂ) * (Complex.normSq q2 : ℂ) * (1 + h13) * star (1 + h12)) * hqst q3 +
        ((Complex.normSq q2 : ℂ) * (Complex.normSq q3 : ℂ) * (1 - ω ^ 2) * (1 + h23)) * (-this)
    rw [show star q1 * ((1 - ω ^ 2) * (q1 * star q2 * (1 + h12)) + q1 * star q3 * (1 + h13) * star (q2 * star q3 * (1 + h23))) * q2 +
        star q1 * (q1 * star q2 * (1 + h12) * (q2 * star q3 * (1 + h23)) + (1 - ω) * (q1 * star q3 * (1 + h13))) * q3 +
        star q2 * ((1 - ω ^ 2) * (q2 * star q3 * (1 + h23)) + q1 * star q3 * (1 + h13) * star (q1 * star q2 * (1 + h12))) * q3 =
        ((Q1 * Q2 * Q3 : ℝ) : ℂ) * ((1 - ω ^ 2) * (1 + n3) * (1 + h12) + (1 + h13) * star (1 + h23) +
          (1 + h12) * (1 + h23) + (1 - ω) * (1 + n2) * (1 + h13) +
          (1 - ω ^ 2) * (1 + n1) * (1 + h23) + (1 + h13) * star (1 + h12)) by
      linear_combination ht1 + ht2 + ht3]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hdiag : Complex.normSq q1 + Complex.normSq q2 + Complex.normSq q3 =
        Q1 * Q2 * Q3 * ((1 + n2) * (1 + n3) + (1 + n1) * (1 + n3) + (1 + n1) * (1 + n2)) := by
      have : Q1 * Q2 * Q3 * ((1 + n2) * (1 + n3) + (1 + n1) * (1 + n3) + (1 + n1) * (1 + n2)) =
          Q1 * (Q2 * (1 + n2)) * (Q3 * (1 + n3)) + Q2 * (Q1 * (1 + n1)) * (Q3 * (1 + n3)) +
          Q3 * (Q1 * (1 + n1)) * (Q2 * (1 + n2)) := by ring
      rw [this, hn1, hn2, hn3]; dsimp only [Q1, Q2, Q3]; ring
    rw [hdiag]; ring
  rw [hc0, hKq, ← mul_add]; congr 1
  simp only [P_geom, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    ω_sq_re, ω_sq_im, ω_re, ω_im]
  ring_nf; try (simp only [hs3]; ring)

lemma four_vector_pd (u v w q1 q2 q3 : ℂ) (ε : ℝ) (hε : 0 < ε)
    (h1 : q1 ≠ 0) (h2 : q2 ≠ 0) (h3 : q3 ≠ 0)
    (hpd : ∀ x0 x1 x2 x3 : ℂ,
      ε * (Complex.normSq x0 + Complex.normSq x1 + Complex.normSq x2 + Complex.normSq x3) ≤
        Complex.normSq x0 + Complex.normSq x1 + Complex.normSq x2 + Complex.normSq x3 +
        2 * (star x0 * u * x1 + star x0 * v * x2 + star x0 * q1 * x3 +
             star x1 * w * x2 + star x1 * q2 * x3 + star x2 * q3 * x3).re) :
    0 < c0_a4 u v w + qKq_a4 u v w q1 q2 q3 := by
  let n1 := (1 - Complex.normSq q1) / Complex.normSq q1
  let n2 := (1 - Complex.normSq q2) / Complex.normSq q2
  let n3 := (1 - Complex.normSq q3) / Complex.normSq q3
  let h12 := u / (q1 * star q2) - 1
  let h13 := v / (q1 * star q3) - 1
  let h23 := w / (q2 * star q3) - 1
  have hQ1 : 0 < Complex.normSq q1 := Complex.normSq_pos.mpr h1
  have hQ2 : 0 < Complex.normSq q2 := Complex.normSq_pos.mpr h2
  have hQ3 : 0 < Complex.normSq q3 := Complex.normSq_pos.mpr h3
  have hschurR : ∀ y0 y1 y2 : ℂ, (y0, y1, y2) ≠ (0, 0, 0) →
      0 < n1 * Complex.normSq y0 + n2 * Complex.normSq y1 + n3 * Complex.normSq y2 +
        2 * (star y0 * h12 * y1 + star y0 * h13 * y2 + star y1 * h23 * y2).re := by
    intro y0 y1 y2 hne
    let z0 := y0 / star q1
    let z1 := y1 / star q2
    let z2 := y2 / star q3
    let z3 := -(star q1 * z0 + star q2 * z1 + star q3 * z2)
    have ht := hpd z0 z1 z2 z3
    have hpos_lhs : 0 < ε * (Complex.normSq z0 + Complex.normSq z1 + Complex.normSq z2 + Complex.normSq z3) := by
      have : 0 < Complex.normSq z0 + Complex.normSq z1 + Complex.normSq z2 := by
        by_contra h
        push Not at h
        have hz0 : z0 = 0 := Complex.normSq_eq_zero.mp (by nlinarith [Complex.normSq_nonneg z0, Complex.normSq_nonneg z1, Complex.normSq_nonneg z2])
        have hz1 : z1 = 0 := Complex.normSq_eq_zero.mp (by nlinarith [Complex.normSq_nonneg z0, Complex.normSq_nonneg z1, Complex.normSq_nonneg z2])
        have hz2 : z2 = 0 := Complex.normSq_eq_zero.mp (by nlinarith [Complex.normSq_nonneg z0, Complex.normSq_nonneg z1, Complex.normSq_nonneg z2])
        apply hne
        simp only [Prod.mk.injEq]
        exact ⟨by simpa [z0, h1, star_ne_zero.mpr h1] using hz0, by simpa [z1, h2, star_ne_zero.mpr h2] using hz1, by simpa [z2, h3, star_ne_zero.mpr h3] using hz2⟩
      nlinarith [Complex.normSq_nonneg z3]
    have heq : Complex.normSq z0 + Complex.normSq z1 + Complex.normSq z2 + Complex.normSq z3 +
        2 * (star z0 * u * z1 + star z0 * v * z2 + star z0 * q1 * z3 +
             star z1 * w * z2 + star z1 * q2 * z3 + star z2 * q3 * z3).re =
        n1 * Complex.normSq y0 + n2 * Complex.normSq y1 + n3 * Complex.normSq y2 +
        2 * (star y0 * h12 * y1 + star y0 * h13 * y2 + star y1 * h23 * y2).re := by
      have h1s : star q1 ≠ 0 := star_ne_zero.mpr h1
      have h2s : star q2 ≠ 0 := star_ne_zero.mpr h2
      have h3s : star q3 ≠ 0 := star_ne_zero.mpr h3
      have hy0 : y0 = star q1 * z0 := by simp only [z0, mul_div_cancel₀ _ h1s]
      have hy1 : y1 = star q2 * z1 := by simp only [z1, mul_div_cancel₀ _ h2s]
      have hy2 : y2 = star q3 * z2 := by simp only [z2, mul_div_cancel₀ _ h3s]
      have hu' : u = q1 * star q2 * (1 + h12) := by
        simp only [h12]; rw [show 1 + (u / (q1 * star q2) - 1) = u / (q1 * star q2) by ring,
          mul_div_cancel₀ _ (mul_ne_zero h1 h2s)]
      have hv' : v = q1 * star q3 * (1 + h13) := by
        simp only [h13]; rw [show 1 + (v / (q1 * star q3) - 1) = v / (q1 * star q3) by ring,
          mul_div_cancel₀ _ (mul_ne_zero h1 h3s)]
      have hw' : w = q2 * star q3 * (1 + h23) := by
        simp only [h23]; rw [show 1 + (w / (q2 * star q3) - 1) = w / (q2 * star q3) by ring,
          mul_div_cancel₀ _ (mul_ne_zero h2 h3s)]
      have hQ1n : Complex.normSq q1 * n1 = 1 - Complex.normSq q1 := mul_div_cancel₀ _ (ne_of_gt hQ1)
      have hQ2n : Complex.normSq q2 * n2 = 1 - Complex.normSq q2 := mul_div_cancel₀ _ (ne_of_gt hQ2)
      have hQ3n : Complex.normSq q3 * n3 = 1 - Complex.normSq q3 := mul_div_cancel₀ _ (ne_of_gt hQ3)
      rw [hy0, hy1, hy2, hu', hv', hw']
      simp only [z3, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj]
      rw [show n1 * (Complex.normSq q1 * Complex.normSq z0) = (1 - Complex.normSq q1) * Complex.normSq z0 by linear_combination Complex.normSq z0 * hQ1n,
          show n2 * (Complex.normSq q2 * Complex.normSq z1) = (1 - Complex.normSq q2) * Complex.normSq z1 by linear_combination Complex.normSq z1 * hQ2n,
          show n3 * (Complex.normSq q3 * Complex.normSq z2) = (1 - Complex.normSq q3) * Complex.normSq z2 by linear_combination Complex.normSq z2 * hQ3n]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
        Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      ring
    linarith
  have hn1_pos : 0 < n1 := by simpa using hschurR 1 0 0 (by simp)
  have hδ_pos : 0 < n1 * n2 - Complex.normSq h12 := by
    have ht := hschurR h12 (-(n1 : ℂ)) 0 (by
      intro h; simp only [Prod.mk.injEq, neg_eq_zero, Complex.ofReal_eq_zero] at h; linarith)
    have heq : n1 * Complex.normSq h12 + n2 * Complex.normSq (-(n1 : ℂ)) + n3 * Complex.normSq 0 +
        2 * (star h12 * h12 * (-(n1 : ℂ)) + star h12 * h13 * 0 + star (-(n1 : ℂ)) * h23 * 0).re =
        n1 * (n1 * n2 - Complex.normSq h12) := by
      simp only [Complex.normSq_apply, Complex.neg_re, Complex.neg_im, Complex.zero_re,
        Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.mul_re,
        Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    rw [heq] at ht; nlinarith
  have hP_pos := P_geom_pos_of_pd n1 n2 n3 h12 h13 h23 hn1_pos hδ_pos (fun z0 z1 => by
    have := le_of_lt (hschurR z0 z1 1 (by simp))
    simp only [Complex.normSq_one, mul_one, Complex.add_re] at this; linarith)
  rw [normalization_id u v w q1 q2 q3 h1 h2 h3]
  positivity

lemma four_vector_ineq (u v w q1 q2 q3 : ℂ)
    (hpsd : ∀ x0 x1 x2 x3 : ℂ,
      0 ≤ Complex.normSq x0 + Complex.normSq x1 + Complex.normSq x2 + Complex.normSq x3 +
        2 * (star x0 * u * x1 + star x0 * v * x2 + star x0 * q1 * x3 +
             star x1 * w * x2 + star x1 * q2 * x3 + star x2 * q3 * x3).re) :
    0 ≤ c0_a4 u v w + qKq_a4 u v w q1 q2 q3 := by
  by_contra hneg
  push Not at hneg
  let F : ℂ → ℂ → ℂ → ℂ → ℂ → ℂ → ℝ := fun u' v' w' q1' q2' q3' => c0_a4 u' v' w' + qKq_a4 u' v' w' q1' q2' q3'
  have hcont : Continuous (fun p : ℝ × ℝ =>
      F ((1 - p.1 : ℂ) * u) ((1 - p.1 : ℂ) * v) ((1 - p.1 : ℂ) * w)
        ((1 - p.1 : ℂ) * q1 + (p.2 : ℂ)) ((1 - p.1 : ℂ) * q2 + (p.2 : ℂ)) ((1 - p.1 : ℂ) * q3 + (p.2 : ℂ))) := by
    simp only [F, c0_a4, qKq_a4, Complex.normSq_apply]
    fun_prop
  -- Choose ε ∈ (0, 1) small, then δ ∈ (0, ε/8) avoiding -((1-ε)q_i).re so F < 0 yet PD!
  have hnhd : ∃ η > 0, ∀ ε δ : ℝ, |ε| < η → |δ| < η →
      F ((1 - ε : ℂ) * u) ((1 - ε : ℂ) * v) ((1 - ε : ℂ) * w)
        ((1 - ε : ℂ) * q1 + (δ : ℂ)) ((1 - ε : ℂ) * q2 + (δ : ℂ)) ((1 - ε : ℂ) * q3 + (δ : ℂ)) < 0 := by
    have h0 : F ((1 - (0 : ℝ) : ℂ) * u) ((1 - (0 : ℝ) : ℂ) * v) ((1 - (0 : ℝ) : ℂ) * w)
        ((1 - (0 : ℝ) : ℂ) * q1 + ((0 : ℝ) : ℂ)) ((1 - (0 : ℝ) : ℂ) * q2 + ((0 : ℝ) : ℂ))
        ((1 - (0 : ℝ) : ℂ) * q3 + ((0 : ℝ) : ℂ)) < 0 := by simpa [F] using hneg
    let g : ℝ × ℝ → ℝ := fun p => F ((1 - p.1 : ℂ) * u) ((1 - p.1 : ℂ) * v) ((1 - p.1 : ℂ) * w)
      ((1 - p.1 : ℂ) * q1 + (p.2 : ℂ)) ((1 - p.1 : ℂ) * q2 + (p.2 : ℂ)) ((1 - p.1 : ℂ) * q3 + (p.2 : ℂ))
    obtain ⟨η, hη, hηm⟩ := Metric.continuousAt_iff.mp hcont.continuousAt (-g (0, 0)) (by linarith [h0])
    refine ⟨η, hη, fun ε δ hε hδ => ?_⟩
    have hdist : dist ((ε, δ) : ℝ × ℝ) (0, 0) < η := by
      rw [Prod.dist_eq, max_lt_iff]
      simpa only [Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero] using ⟨hε, hδ⟩
    have hlt' := hηm hdist
    rw [Real.dist_eq] at hlt'; linarith [(abs_lt.mp hlt').2]
  obtain ⟨η, hη, hlt⟩ := hnhd
  let ε : ℝ := min (1 / 2) (η / 2)
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hεη : |ε| < η := by rw [abs_of_pos hε0]; linarith [min_le_right (1 / 2) (η / 2)]
  -- Pick δ ∈ (0, min (ε/8) (η/2)) not equal to -((1-ε)*q_i).re
  let bound : ℝ := min (ε / 8) (η / 2)
  have hb0 : 0 < bound := by positivity
  let r1 := -((1 - ε) * q1.re)
  let r2 := -((1 - ε) * q2.re)
  let r3 := -((1 - ε) * q3.re)
  have hexδ : ∃ δ : ℝ, 0 < δ ∧ δ < bound ∧ δ ≠ r1 ∧ δ ≠ r2 ∧ δ ≠ r3 := by
    have hfin : ({r1, r2, r3} : Set ℝ).Finite := by simp
    have hinf : (Set.Ioo (0 : ℝ) bound).Infinite := Set.Ioo_infinite hb0
    obtain ⟨δ, hδin, hδnot⟩ := (hinf.sdiff hfin).nonempty
    exact ⟨δ, hδin.1, hδin.2, fun h => hδnot (by simp [h]), fun h => hδnot (by simp [h]), fun h => hδnot (by simp [h])⟩
  obtain ⟨δ, hδ0, hδb, hδ1, hδ2, hδ3⟩ := hexδ
  have hδ8 : δ < ε / 8 := lt_of_lt_of_le hδb (min_le_left _ _)
  have hδη : |δ| < η := by rw [abs_of_pos hδ0]; linarith [min_le_right (ε / 8) (η / 2)]
  have hq1 : (1 - ε : ℂ) * q1 + (δ : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re] at this
    exact hδ1 (by simp only [r1]; linarith)
  have hq2 : (1 - ε : ℂ) * q2 + (δ : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re] at this
    exact hδ2 (by simp only [r2]; linarith)
  have hq3 : (1 - ε : ℂ) * q3 + (δ : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re] at this
    exact hδ3 (by simp only [r3]; linarith)
  have hpos := four_vector_pd ((1 - ε : ℂ) * u) ((1 - ε : ℂ) * v) ((1 - ε : ℂ) * w)
    ((1 - ε : ℂ) * q1 + (δ : ℂ)) ((1 - ε : ℂ) * q2 + (δ : ℂ)) ((1 - ε : ℂ) * q3 + (δ : ℂ))
    (ε / 2) (by linarith) hq1 hq2 hq3 (fun x0 x1 x2 x3 => by
      have hbase := hpsd x0 x1 x2 x3
      have hpert : 2 * (star x0 * (δ : ℂ) * x3 + star x1 * (δ : ℂ) * x3 + star x2 * (δ : ℂ) * x3).re ≥
          -δ * (Complex.normSq x0 + Complex.normSq x1 + Complex.normSq x2 + 3 * Complex.normSq x3) := by
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
        nlinarith [sq_nonneg (x0.re + x3.re), sq_nonneg (x0.im + x3.im),
          sq_nonneg (x1.re + x3.re), sq_nonneg (x1.im + x3.im),
          sq_nonneg (x2.re + x3.re), sq_nonneg (x2.im + x3.im)]
      have hsplit : Complex.normSq x0 + Complex.normSq x1 + Complex.normSq x2 + Complex.normSq x3 +
          2 * (star x0 * ((1 - ε : ℂ) * u) * x1 + star x0 * ((1 - ε : ℂ) * v) * x2 +
               star x0 * ((1 - ε : ℂ) * q1 + (δ : ℂ)) * x3 + star x1 * ((1 - ε : ℂ) * w) * x2 +
               star x1 * ((1 - ε : ℂ) * q2 + (δ : ℂ)) * x3 + star x2 * ((1 - ε : ℂ) * q3 + (δ : ℂ)) * x3).re =
          ε * (Complex.normSq x0 + Complex.normSq x1 + Complex.normSq x2 + Complex.normSq x3) +
          (1 - ε) * (Complex.normSq x0 + Complex.normSq x1 + Complex.normSq x2 + Complex.normSq x3 +
            2 * (star x0 * u * x1 + star x0 * v * x2 + star x0 * q1 * x3 +
                 star x1 * w * x2 + star x1 * q2 * x3 + star x2 * q3 * x3).re) +
          2 * (star x0 * (δ : ℂ) * x3 + star x1 * (δ : ℂ) * x3 + star x2 * (δ : ℂ) * x3).re := by
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
          Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
        ring
      rw [hsplit]
      nlinarith [Complex.normSq_nonneg x0, Complex.normSq_nonneg x1,
        Complex.normSq_nonneg x2, Complex.normSq_nonneg x3])
  have hneg' := hlt ε δ hεη hδη
  simp only [F] at hneg'
  linarith

-- ============================================================
-- Section 2: Correlation matrix tools & 35 elementary bounds
-- ============================================================

def mkP (a b c d : Fin 4) : Equiv.Perm (Fin 4) :=
  if h : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then
    ⟨fun i => match i.val with | 0 => a | 1 => b | 2 => c | _ => d,
     fun x => if x = a then 0 else if x = b then 1 else if x = c then 2 else 3,
     by intro i; fin_cases i <;> simp_all [Ne.symm],
     by
       intro x
       by_cases hx0 : x = a; · simp [hx0]
       by_cases hx1 : x = b; · simp [hx0, hx1, h.1.symm]
       by_cases hx2 : x = c; · simp [hx0, hx1, hx2, h.2.1.symm, h.2.2.2.1.symm]
       have hx3 : x = d := by
         have ha := a.isLt; have hb := b.isLt; have hc := c.isLt; have hd := d.isLt; have hx := x.isLt
         have h1 : a.val ≠ b.val := fun e => h.1 (Fin.ext e)
         have h2 : a.val ≠ c.val := fun e => h.2.1 (Fin.ext e)
         have h3 : a.val ≠ d.val := fun e => h.2.2.1 (Fin.ext e)
         have h4 : b.val ≠ c.val := fun e => h.2.2.2.1 (Fin.ext e)
         have h5 : b.val ≠ d.val := fun e => h.2.2.2.2.1 (Fin.ext e)
         have h6 : c.val ≠ d.val := fun e => h.2.2.2.2.2 (Fin.ext e)
         have h7 : x.val ≠ a.val := fun e => hx0 (Fin.ext e)
         have h8 : x.val ≠ b.val := fun e => hx1 (Fin.ext e)
         have h9 : x.val ≠ c.val := fun e => hx2 (Fin.ext e)
         exact Fin.ext (by omega)
       simp [hx0, hx1, hx2, hx3, h.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.symm]⟩
  else 1

lemma mkP_0 (a b c d : Fin 4) (h : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by decide) :
    mkP a b c d 0 = a := by simp [mkP, h]
lemma mkP_1 (a b c d : Fin 4) (h : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by decide) :
    mkP a b c d 1 = b := by simp [mkP, h]
lemma mkP_2 (a b c d : Fin 4) (h : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by decide) :
    mkP a b c d 2 = c := by simp [mkP, h]
lemma mkP_3 (a b c d : Fin 4) (h : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by decide) :
    mkP a b c d 3 = d := by simp [mkP, h]

def pcode (g : Equiv.Perm (Fin 4)) : ℕ :=
  (g 0).val * 64 + (g 1).val * 16 + (g 2).val * 4 + (g 3).val
lemma perm_eq_of_pcode_eq {g1 g2 : Equiv.Perm (Fin 4)} (h : pcode g1 = pcode g2) : g1 = g2 := by
  ext i
  have h0 := (g1 0).isLt; have h1 := (g1 1).isLt; have h2 := (g1 2).isLt; have h3 := (g1 3).isLt
  have h0' := (g2 0).isLt; have h1' := (g2 1).isLt; have h2' := (g2 2).isLt; have h3' := (g2 3).isLt
  simp only [pcode] at h
  have e0 : (g1 0).val = (g2 0).val := by omega
  have e1 : (g1 1).val = (g2 1).val := by omega
  have e2 : (g1 2).val = (g2 2).val := by omega
  have e3 : (g1 3).val = (g2 3).val := by omega
  fin_cases i
  · exact e0
  · exact e1
  · exact e2
  · exact e3

def Corr4 (A : Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  IsHermitianPSD A ∧ ∀ i : Fin 4, A i i = 1

lemma corr_entries (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : Corr4 A) :
    A 0 0 = 1 ∧ A 1 1 = 1 ∧ A 2 2 = 1 ∧ A 3 3 = 1 ∧
    A 1 0 = star (A 0 1) ∧ A 2 0 = star (A 0 2) ∧ A 3 0 = star (A 0 3) ∧
    A 2 1 = star (A 1 2) ∧ A 3 1 = star (A 1 3) ∧ A 3 2 = star (A 2 3) := by
  have hH := hA.1.1
  have hd := hA.2
  refine ⟨hd 0, hd 1, hd 2, hd 3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH _) _).symm

lemma corr_quad (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : Corr4 A) (x0 x1 x2 x3 : ℂ) :
    0 ≤ Complex.normSq x0 + Complex.normSq x1 + Complex.normSq x2 + Complex.normSq x3 +
      2 * (star x0 * A 0 1 * x1 + star x0 * A 0 2 * x2 + star x0 * A 0 3 * x3 +
           star x1 * A 1 2 * x2 + star x1 * A 1 3 * x3 + star x2 * A 2 3 * x3).re := by
  obtain ⟨h00, h11, h22, h33, h10, h20, h30, h21, h31, h32⟩ := corr_entries A hA
  let x : Fin 4 → ℂ := ![x0, x1, x2, x3]
  have ht := hA.1.2 x
  have heq : (star x ⬝ᵥ A.mulVec x).re =
      Complex.normSq x0 + Complex.normSq x1 + Complex.normSq x2 + Complex.normSq x3 +
      2 * (star x0 * A 0 1 * x1 + star x0 * A 0 2 * x2 + star x0 * A 0 3 * x3 +
           star x1 * A 1 2 * x2 + star x1 * A 1 3 * x3 + star x2 * A 2 3 * x3).re := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, Pi.star_apply, x,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
      h00, h11, h22, h33, h10, h20, h30, h21, h31, h32,
      Fin.isValue, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  linarith

lemma corr_off_le_one (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : Corr4 A) (i j : Fin 4) (hij : i ≠ j) :
    Complex.normSq (A i j) ≤ 1 := by
  have hH := hA.1.1
  have hji : A j i = star (A i j) := by simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH j) i).symm
  let x : Fin 4 → ℂ := fun k => if k = i then A i j else if k = j then -1 else 0
  have ht := hA.1.2 x
  have heq : (star x ⬝ᵥ A.mulVec x).re = 1 - Complex.normSq (A i j) := by
    have hx_sum : ∀ f : Fin 4 → ℂ, (∀ k, k ≠ i → k ≠ j → f k = 0) → ∑ k, f k = f i + f j :=
      fun f hf => Finset.sum_eq_add i j hij (fun k _ hk => hf k hk.1 hk.2)
        (fun h => absurd (Finset.mem_univ i) h) (fun h => absurd (Finset.mem_univ j) h)
    simp only [dotProduct, Matrix.mulVec, x, Pi.star_apply]
    rw [hx_sum _ (fun k hk1 hk2 => by simp [hk1, hk2]),
        hx_sum _ (fun k hk1 hk2 => by simp [hk1, hk2]),
        hx_sum _ (fun k hk1 hk2 => by simp [hk1, hk2])]
    simp [hij, Ne.symm hij, hA.2, hji, Complex.normSq_apply, Complex.mul_re, Complex.star_def]
    ring
  linarith

-- Explicit formula for perC on a 4x4 correlation matrix A(a,b,c,d,e,f)
lemma perC_corr (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : Corr4 A) :
    let a := A 0 1; let b := A 0 2; let c := A 0 3
    let d := A 1 2; let e := A 1 3; let f := A 2 3
    let T := Complex.normSq a + Complex.normSq b + Complex.normSq c +
             Complex.normSq d + Complex.normSq e + Complex.normSq f
    let D := Complex.normSq a * Complex.normSq f + Complex.normSq b * Complex.normSq e +
             Complex.normSq c * Complex.normSq d
    let C := 2 * (a * d * star b + a * e * star c + b * f * star c + d * f * star e).re
    let F := 2 * (a * d * f * star c + a * e * star f * star b + b * star d * e * star c).re
    (perC A).re = 1 + T + D + C + F ∧ (perC A).im = 0 := by
  intro a b c d e f T D C F
  obtain ⟨h00, h11, h22, h33, h10, h20, h30, h21, h31, h32⟩ := corr_entries A hA
  have hsum : perC A = ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 4))), ∏ i : Fin 4, A i (σ i) := rfl
  have hexp : perC A =
      A 0 0 * A 1 1 * A 2 2 * A 3 3 + A 0 0 * A 1 1 * A 2 3 * A 3 2 +
      A 0 0 * A 1 2 * A 2 1 * A 3 3 + A 0 0 * A 1 2 * A 2 3 * A 3 1 +
      A 0 0 * A 1 3 * A 2 1 * A 3 2 + A 0 0 * A 1 3 * A 2 2 * A 3 1 +
      A 0 1 * A 1 0 * A 2 2 * A 3 3 + A 0 1 * A 1 0 * A 2 3 * A 3 2 +
      A 0 1 * A 1 2 * A 2 0 * A 3 3 + A 0 1 * A 1 2 * A 2 3 * A 3 0 +
      A 0 1 * A 1 3 * A 2 0 * A 3 2 + A 0 1 * A 1 3 * A 2 2 * A 3 0 +
      A 0 2 * A 1 0 * A 2 1 * A 3 3 + A 0 2 * A 1 0 * A 2 3 * A 3 1 +
      A 0 2 * A 1 1 * A 2 0 * A 3 3 + A 0 2 * A 1 1 * A 2 3 * A 3 0 +
      A 0 2 * A 1 3 * A 2 0 * A 3 1 + A 0 2 * A 1 3 * A 2 1 * A 3 0 +
      A 0 3 * A 1 0 * A 2 1 * A 3 2 + A 0 3 * A 1 0 * A 2 2 * A 3 1 +
      A 0 3 * A 1 1 * A 2 0 * A 3 2 + A 0 3 * A 1 1 * A 2 2 * A 3 0 +
      A 0 3 * A 1 2 * A 2 0 * A 3 1 + A 0 3 * A 1 2 * A 2 1 * A 3 0 := by
    rw [hsum]
    have hcard : (Finset.univ : Finset (Equiv.Perm (Fin 4))) =
        ({mkP 0 1 2 3, mkP 0 1 3 2, mkP 0 2 1 3, mkP 0 2 3 1, mkP 0 3 1 2, mkP 0 3 2 1, mkP 1 0 2 3, mkP 1 0 3 2, mkP 1 2 0 3, mkP 1 2 3 0, mkP 1 3 0 2, mkP 1 3 2 0, mkP 2 0 1 3, mkP 2 0 3 1, mkP 2 1 0 3, mkP 2 1 3 0, mkP 2 3 0 1, mkP 2 3 1 0, mkP 3 0 1 2, mkP 3 0 2 1, mkP 3 1 0 2, mkP 3 1 2 0, mkP 3 2 0 1, mkP 3 2 1 0} : Finset _) := by
      ext g; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have h01 : g 0 ≠ g 1 := g.injective.ne (by decide)
      have h02 : g 0 ≠ g 2 := g.injective.ne (by decide)
      have h03 : g 0 ≠ g 3 := g.injective.ne (by decide)
      have h12 : g 1 ≠ g 2 := g.injective.ne (by decide)
      have h13 : g 1 ≠ g 3 := g.injective.ne (by decide)
      have h23 : g 2 ≠ g 3 := g.injective.ne (by decide)
      have hm : ∀ a b c d : Fin 4, g 0 = a → g 1 = b → g 2 = c → g 3 = d →
          g = mkP a b c d := fun a b c d e0 e1 e2 e3 => by
        subst e0; subst e1; subst e2; subst e3
        ext i; fin_cases i <;> simp [mkP, h01, h02, h03, h12, h13, h23]
      have hcase : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
          mkP a b c d ∈ ([mkP 0 1 2 3, mkP 0 1 3 2, mkP 0 2 1 3, mkP 0 2 3 1, mkP 0 3 1 2, mkP 0 3 2 1, mkP 1 0 2 3, mkP 1 0 3 2, mkP 1 2 0 3, mkP 1 2 3 0, mkP 1 3 0 2, mkP 1 3 2 0, mkP 2 0 1 3, mkP 2 0 3 1, mkP 2 1 0 3, mkP 2 1 3 0, mkP 2 3 0 1, mkP 2 3 1 0, mkP 3 0 1 2, mkP 3 0 2 1, mkP 3 1 0 2, mkP 3 1 2 0, mkP 3 2 0 1, mkP 3 2 1 0] : List (Equiv.Perm (Fin 4))) := by
        intro a b c d ab ac ad bc bd cd
        have : pcode (mkP a b c d) ∈ [27, 30, 39, 45, 54, 57, 75, 78, 99, 108, 114, 120, 135, 141, 147, 156, 177, 180, 198, 201, 210, 216, 225, 228] := by
          revert a b c d ab ac ad bc bd cd; decide
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
        rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
        · left; exact perm_eq_of_pcode_eq h
        · right; left; exact perm_eq_of_pcode_eq h
        · right; right; left; exact perm_eq_of_pcode_eq h
        · right; right; right; left; exact perm_eq_of_pcode_eq h
        · right; right; right; right; left; exact perm_eq_of_pcode_eq h
        · right; right; right; right; right; left; exact perm_eq_of_pcode_eq h
        · right; right; right; right; right; right; left; exact perm_eq_of_pcode_eq h
        · right; right; right; right; right; right; right; left; exact perm_eq_of_pcode_eq h
        · right; right; right; right; right; right; right; right; left; exact perm_eq_of_pcode_eq h
        · right; right; right; right; right; right; right; right; right; left; exact perm_eq_of_pcode_eq h
        · right; right; right; right; right; right; right; right; right; right; left; exact perm_eq_of_pcode_eq h
        · right; right; right; right; right; right; right; right; right; right; right; left; exact perm_eq_of_pcode_eq h
        · right; right; right; right; right; right; right; right; right; right; right; right; left; exact perm_eq_of_pcode_eq h
        · right; right; right; right; right; right; right; right; right; right; right; right; right; left; exact perm_eq_of_pcode_eq h
        · right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; exact perm_eq_of_pcode_eq h
        · right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; exact perm_eq_of_pcode_eq h
        · right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; exact perm_eq_of_pcode_eq h
        · right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; exact perm_eq_of_pcode_eq h
        · right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; exact perm_eq_of_pcode_eq h
        · right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; exact perm_eq_of_pcode_eq h
        · right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; exact perm_eq_of_pcode_eq h
        · right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; exact perm_eq_of_pcode_eq h
        · right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; exact perm_eq_of_pcode_eq h
        · right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; exact perm_eq_of_pcode_eq h
      have := hcase (g 0) (g 1) (g 2) (g 3) h01 h02 h03 h12 h13 h23
      rw [← hm _ _ _ _ rfl rfl rfl rfl] at this
      simpa only [List.mem_cons, List.not_mem_nil, or_false] using this
    have hls : [mkP 0 1 2 3, mkP 0 1 3 2, mkP 0 2 1 3, mkP 0 2 3 1, mkP 0 3 1 2, mkP 0 3 2 1, mkP 1 0 2 3, mkP 1 0 3 2, mkP 1 2 0 3, mkP 1 2 3 0, mkP 1 3 0 2, mkP 1 3 2 0, mkP 2 0 1 3, mkP 2 0 3 1, mkP 2 1 0 3, mkP 2 1 3 0, mkP 2 3 0 1, mkP 2 3 1 0, mkP 3 0 1 2, mkP 3 0 2 1, mkP 3 1 0 2, mkP 3 1 2 0, mkP 3 2 0 1, mkP 3 2 1 0].Nodup :=
      List.Nodup.of_map pcode (by decide)
    have htfs : ([mkP 0 1 2 3, mkP 0 1 3 2, mkP 0 2 1 3, mkP 0 2 3 1, mkP 0 3 1 2, mkP 0 3 2 1, mkP 1 0 2 3, mkP 1 0 3 2, mkP 1 2 0 3, mkP 1 2 3 0, mkP 1 3 0 2, mkP 1 3 2 0, mkP 2 0 1 3, mkP 2 0 3 1, mkP 2 1 0 3, mkP 2 1 3 0, mkP 2 3 0 1, mkP 2 3 1 0, mkP 3 0 1 2, mkP 3 0 2 1, mkP 3 1 0 2, mkP 3 1 2 0, mkP 3 2 0 1, mkP 3 2 1 0] : List (Equiv.Perm (Fin 4))).toFinset =
        ({mkP 0 1 2 3, mkP 0 1 3 2, mkP 0 2 1 3, mkP 0 2 3 1, mkP 0 3 1 2, mkP 0 3 2 1, mkP 1 0 2 3, mkP 1 0 3 2, mkP 1 2 0 3, mkP 1 2 3 0, mkP 1 3 0 2, mkP 1 3 2 0, mkP 2 0 1 3, mkP 2 0 3 1, mkP 2 1 0 3, mkP 2 1 3 0, mkP 2 3 0 1, mkP 2 3 1 0, mkP 3 0 1 2, mkP 3 0 2 1, mkP 3 1 0 2, mkP 3 1 2 0, mkP 3 2 0 1, mkP 3 2 1 0} : Finset _) := by
      ext x; simp
    rw [hcard, ← htfs, List.sum_toFinset _ hls]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Fin.prod_univ_four, mkP, Equiv.coe_fn_mk, Fin.isValue, Fin.reduceEq,
      Fin.val_zero, Fin.val_one, Fin.val_two, (show (3 : Fin 4).val = 3 from rfl),
      ne_eq, not_false_eq_true, and_self, ↓reduceDIte, ↓reduceIte]
    ring
  rw [hexp, h00, h11, h22, h33, h10, h20, h30, h21, h31, h32]
  constructor
  · simp only [T, D, C, F, a, b, c, d, e, f, Complex.normSq_apply, Complex.add_re, Complex.mul_re,
      Complex.mul_im, Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  · simp only [Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring

-- Moment inequality: T^2 / 2 ≤ T + 3/2 * C via Hermitian eigenvalues!
lemma moment_bound (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : Corr4 A) :
    let T := Complex.normSq (A 0 1) + Complex.normSq (A 0 2) + Complex.normSq (A 0 3) +
             Complex.normSq (A 1 2) + Complex.normSq (A 1 3) + Complex.normSq (A 2 3)
    let C := 2 * (A 0 1 * A 1 2 * star (A 0 2) + A 0 1 * A 1 3 * star (A 0 3) +
                  A 0 2 * A 2 3 * star (A 0 3) + A 1 2 * A 2 3 * star (A 1 3)).re
    T ^ 2 / 2 ≤ T + 3 / 2 * C := by
  intro T C
  have hH := hA.1.1
  let lam := hH.eigenvalues
  have hlam_nn : ∀ i : Fin 4, 0 ≤ lam i := by
    intro i
    have hv := hA.1.2 (hH.eigenvectorBasis i)
    have hmul : A.mulVec (hH.eigenvectorBasis i) = (lam i : ℂ) • (hH.eigenvectorBasis i) :=
      hH.mulVec_eigenvectorBasis i
    rw [hmul, dotProduct_smul, smul_eq_mul] at hv
    have hunit : (star (hH.eigenvectorBasis i) ⬝ᵥ hH.eigenvectorBasis i) = 1 := by
      have hn : ‖hH.eigenvectorBasis i‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
      have hsq : ∑ j : Fin 4, Complex.normSq ((hH.eigenvectorBasis i).ofLp j) = 1 := by
        have := congrArg (fun x => x ^ 2) hn
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), one_pow] at this
        simpa [Complex.normSq_eq_norm_sq] using this
      calc (star (hH.eigenvectorBasis i) ⬝ᵥ hH.eigenvectorBasis i)
          = ∑ j : Fin 4, (Complex.normSq ((hH.eigenvectorBasis i).ofLp j) : ℂ) := by
              simp only [dotProduct, Pi.star_apply]; apply Finset.sum_congr rfl; intro j _
              rw [mul_comm, Complex.star_def, Complex.mul_conj]
        _ = 1 := by exact_mod_cast hsq
    simpa [hunit] using hv
  have hcs : (∑ i : Fin 4, lam i ^ 2) ^ 2 ≤ (∑ i : Fin 4, lam i) * (∑ i : Fin 4, lam i ^ 3) := by
    have : (∑ i : Fin 4, lam i) * (∑ i : Fin 4, lam i ^ 3) - (∑ i : Fin 4, lam i ^ 2) ^ 2 =
        ∑ i : Fin 4, ∑ j : Fin 4, (lam i * lam j * (lam i - lam j) ^ 2) / 2 := by
      simp only [Fin.sum_univ_four]; ring
    have hnn : 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, (lam i * lam j * (lam i - lam j) ^ 2) / 2 := by
      apply Finset.sum_nonneg; intro i _
      apply Finset.sum_nonneg; intro j _
      have hi := hlam_nn i; have hj := hlam_nn j
      positivity
    linarith
  have htr : ∀ k : ℕ, (Matrix.trace (A ^ k)).re = ∑ i : Fin 4, lam i ^ k := by
    intro k
    have hsp := hH.spectral_theorem
    have hpow : A ^ k = (hH.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℂ) *
        Matrix.diagonal (fun i => (lam i : ℂ) ^ k) *
        star (hH.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℂ) := by
      induction k with
      | zero =>
        simp only [pow_zero, Matrix.diagonal_one, Matrix.mul_one]
        exact (Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property).symm
      | succ k ih =>
        rw [pow_succ, ih]; conv_lhs => arg 2; rw [hsp]
        have hU : star (hH.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℂ) *
            (hH.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℂ) = 1 :=
          Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property
        rw [Unitary.conjStarAlgAut_apply]
        have h1 : (hH.eigenvectorUnitary : Matrix _ _ _) * Matrix.diagonal (fun i => (lam i : ℂ) ^ k) *
            star (hH.eigenvectorUnitary : Matrix _ _ _) *
            ((hH.eigenvectorUnitary : Matrix _ _ _) * Matrix.diagonal (RCLike.ofReal ∘ lam) *
              star (hH.eigenvectorUnitary : Matrix _ _ _)) =
            (hH.eigenvectorUnitary : Matrix _ _ _) * Matrix.diagonal (fun i => (lam i : ℂ) ^ k) *
            (star (hH.eigenvectorUnitary : Matrix _ _ _) * (hH.eigenvectorUnitary : Matrix _ _ _)) *
            Matrix.diagonal (RCLike.ofReal ∘ lam) * star (hH.eigenvectorUnitary : Matrix _ _ _) := by
          simp only [Matrix.mul_assoc]
        rw [h1, hU, Matrix.mul_one, Matrix.mul_assoc _ _ (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
        congr 2; try (ext i; simp [pow_succ, Function.comp_apply])
    rw [hpow, Matrix.trace_mul_cycle, Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property,
      Matrix.one_mul, Matrix.trace_diagonal]
    simp [← Complex.ofReal_pow]
  obtain ⟨h00, h11, h22, h33, h10, h20, h30, h21, h31, h32⟩ := corr_entries A hA
  have htr1 : ∑ i : Fin 4, lam i = 4 := by
    have h1 := htr 1; simp only [pow_one] at h1
    rw [← h1, Matrix.trace]
    simp [Matrix.diag, Fin.sum_univ_four, h00, h11, h22, h33]; norm_num
  have htr2 : ∑ i : Fin 4, lam i ^ 2 = 4 + 2 * T := by
    rw [← htr 2, pow_two, Matrix.trace]
    simp only [Matrix.diag]
    simp only [Matrix.mul_apply, Fin.sum_univ_four, h00, h11, h22, h33, h10, h20, h30, h21, h31, h32,
      T, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have htr3 : ∑ i : Fin 4, lam i ^ 3 = 4 + 6 * T + 3 * C := by
    rw [← htr 3, show A ^ 3 = A * A * A by simp [pow_succ, pow_two, Matrix.mul_assoc], Matrix.trace]
    simp only [Matrix.diag]
    simp only [Matrix.mul_apply, Fin.sum_univ_four, h00, h11, h22, h33, h10, h20, h30, h21, h31, h32,
      T, C, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [htr1, htr2, htr3] at hcs
  linarith

-- Scalar toolbox & block contractions
lemma scalar_bounds (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : Corr4 A) :
    let a := A 0 1; let b := A 0 2; let c := A 0 3
    let d := A 1 2; let e := A 1 3; let f := A 2 3
    let T := Complex.normSq a + Complex.normSq b + Complex.normSq c +
             Complex.normSq d + Complex.normSq e + Complex.normSq f
    let D := Complex.normSq a * Complex.normSq f + Complex.normSq b * Complex.normSq e +
             Complex.normSq c * Complex.normSq d
    let C := 2 * (a * d * star b + a * e * star c + b * f * star c + d * f * star e).re
    let F := 2 * (a * d * f * star c + a * e * star f * star b + b * star d * e * star c).re
    0 ≤ T ∧ 0 ≤ D ∧ D ≤ T ^ 2 / 4 ∧ -2 * D ≤ F ∧ F ≤ 2 * D ∧ 2 * D ≤ T ∧
    T ^ 2 / 2 ≤ T + 3 / 2 * C ∧ 1 + D ≤ (perC A).re ∧ 1 ≤ (perC A).re := by
  intro a b c d e f T D C F
  have ha1 : Complex.normSq a ≤ 1 := corr_off_le_one A hA 0 1 (by decide)
  have hb1 : Complex.normSq b ≤ 1 := corr_off_le_one A hA 0 2 (by decide)
  have hc1 : Complex.normSq c ≤ 1 := corr_off_le_one A hA 0 3 (by decide)
  have hd1 : Complex.normSq d ≤ 1 := corr_off_le_one A hA 1 2 (by decide)
  have he1 : Complex.normSq e ≤ 1 := corr_off_le_one A hA 1 3 (by decide)
  have hf1 : Complex.normSq f ≤ 1 := corr_off_le_one A hA 2 3 (by decide)
  have ha0 : 0 ≤ Complex.normSq a := Complex.normSq_nonneg _
  have hb0 : 0 ≤ Complex.normSq b := Complex.normSq_nonneg _
  have hc0 : 0 ≤ Complex.normSq c := Complex.normSq_nonneg _
  have hd0 : 0 ≤ Complex.normSq d := Complex.normSq_nonneg _
  have he0 : 0 ≤ Complex.normSq e := Complex.normSq_nonneg _
  have hf0 : 0 ≤ Complex.normSq f := Complex.normSq_nonneg _
  have hT0 : 0 ≤ T := by positivity
  have hD0 : 0 ≤ D := by positivity
  have hDT2 : D ≤ T ^ 2 / 4 := by
    have : 0 ≤ T ^ 2 - 4 * D := by
      have hid : T ^ 2 - 4 * D =
          (Complex.normSq a - Complex.normSq f) ^ 2 +
          (Complex.normSq b - Complex.normSq e) ^ 2 +
          (Complex.normSq c - Complex.normSq d) ^ 2 +
          2 * (Complex.normSq a + Complex.normSq f) * (Complex.normSq b + Complex.normSq e) +
          2 * (Complex.normSq a + Complex.normSq f) * (Complex.normSq c + Complex.normSq d) +
          2 * (Complex.normSq b + Complex.normSq e) * (Complex.normSq c + Complex.normSq d) := by
        simp only [T, D]; ring
      rw [hid]; positivity
    linarith
  have h2DT : 2 * D ≤ T := by
    simp only [T, D]
    nlinarith [mul_le_mul_of_nonneg_left hf1 ha0, mul_le_mul_of_nonneg_left ha1 hf0,
      mul_le_mul_of_nonneg_left he1 hb0, mul_le_mul_of_nonneg_left hb1 he0,
      mul_le_mul_of_nonneg_left hd1 hc0, mul_le_mul_of_nonneg_left hc1 hd0]
  have hFpair : ∀ u v : ℂ, -Complex.normSq u - Complex.normSq v ≤ 2 * (u * v).re ∧
      2 * (u * v).re ≤ Complex.normSq u + Complex.normSq v := fun u v => by
    simp only [Complex.normSq_apply, Complex.mul_re]
    constructor <;> nlinarith [sq_nonneg (u.re + v.re), sq_nonneg (u.im - v.im),
      sq_nonneg (u.re - v.re), sq_nonneg (u.im + v.im)]
  have hF1 := hFpair (a * f) (d * star c)
  have hF2 := hFpair (a * star f) (e * star b)
  have hF3 := hFpair (b * e) (star d * star c)
  have hF_eq : F = 2 * ((a * f) * (d * star c)).re + 2 * ((a * star f) * (e * star b)).re +
      2 * ((b * e) * (star d * star c)).re := by
    simp only [F, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]; ring
  have hns : ∀ u v : ℂ, Complex.normSq (u * v) = Complex.normSq u * Complex.normSq v := Complex.normSq_mul
  simp only [hns, Complex.star_def, Complex.normSq_conj] at hF1 hF2 hF3
  have hF_lb : -2 * D ≤ F := by
    have h1 := hF1.1; have h2 := hF2.1; have h3 := hF3.1
    rw [hF_eq]; simp only [D, Complex.star_def] at h1 h2 h3 ⊢
    rw [mul_comm (Complex.normSq d) (Complex.normSq c)] at h1 h3
    linarith
  have hF_ub : F ≤ 2 * D := by
    have h1 := hF1.2; have h2 := hF2.2; have h3 := hF3.2
    rw [hF_eq]; simp only [D, Complex.star_def] at h1 h2 h3 ⊢
    rw [mul_comm (Complex.normSq d) (Complex.normSq c)] at h1 h3
    linarith
  have hmom := moment_bound A hA
  have hper := (perC_corr A hA).1
  have h1D : 1 + D ≤ (perC A).re := by
    rw [hper]
    by_cases hT2 : T ≤ 2
    · nlinarith
    · nlinarith [sq_nonneg (T - 2)]
  exact ⟨hT0, hD0, hDT2, hF_lb, hF_ub, h2DT, hmom, h1D, by linarith⟩

lemma triangle_bounds (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : Corr4 A) :
    let a := A 0 1; let b := A 0 2; let d := A 1 2
    let U := Complex.normSq a + Complex.normSq b + Complex.normSq d
    let z := a * d * star b
    0 ≤ U + 3 * z.re - Real.sqrt 3 * z.im ∧ 0 ≤ U + 3 * z.re + Real.sqrt 3 * z.im := by
  intro a b d U z
  have hu : Complex.normSq a ≤ 1 := corr_off_le_one A hA 0 1 (by decide)
  have hv : Complex.normSq b ≤ 1 := corr_off_le_one A hA 0 2 (by decide)
  have hw : Complex.normSq d ≤ 1 := corr_off_le_one A hA 1 2 (by decide)
  have hu0 : 0 ≤ Complex.normSq a := Complex.normSq_nonneg _
  have hv0 : 0 ≤ Complex.normSq b := Complex.normSq_nonneg _
  have hw0 : 0 ≤ Complex.normSq d := Complex.normSq_nonneg _
  have hdet : 0 ≤ 1 - U + 2 * z.re := by
    -- Principal 3x3 determinant >= 0
    have hq := corr_quad A hA
    by_cases hab : Complex.normSq a = 1
    · have hbad0 : Complex.normSq (b - a * d) = 0 := by
        by_contra hne
        have hpos : 0 < Complex.normSq (b - a * d) := lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm hne)
        let t : ℝ := 1 / Complex.normSq (b - a * d)
        have ht := hq (-(t : ℂ) * (b - a * d)) ((t : ℂ) * star a * (b - a * d)) 1 0
        have heq : Complex.normSq (-(t : ℂ) * (b - a * d)) +
            Complex.normSq ((t : ℂ) * star a * (b - a * d)) + Complex.normSq 1 + Complex.normSq 0 +
            2 * (star (-(t : ℂ) * (b - a * d)) * a * ((t : ℂ) * star a * (b - a * d)) +
                 star (-(t : ℂ) * (b - a * d)) * b * 1 +
                 star (-(t : ℂ) * (b - a * d)) * A 0 3 * 0 +
                 star ((t : ℂ) * star a * (b - a * d)) * d * 1 +
                 star ((t : ℂ) * star a * (b - a * d)) * A 1 3 * 0 +
                 star 1 * A 2 3 * 0).re = 1 - 2 * t * Complex.normSq (b - a * d) := by
          simp only [a, b, d, Complex.normSq_apply] at hab ⊢
          simp only [Complex.add_re, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
            Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
            Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
          linear_combination (-(t ^ 2 * ((b.re - (a.re * d.re - a.im * d.im)) ^ 2 + (b.im - (a.re * d.im + a.im * d.re)) ^ 2))) * hab
        rw [heq] at ht
        have hmul : t * Complex.normSq (b - a * d) = 1 := div_mul_cancel₀ 1 (ne_of_gt hpos)
        linarith
      have : 1 - U + 2 * z.re = -Complex.normSq (b - a * d) := by
        simp only [U, z, Complex.normSq_apply] at hab ⊢
        simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.star_def, Complex.conj_re, Complex.conj_im]
        linear_combination (1 - (d.re * d.re + d.im * d.im)) * (-hab)
      linarith
    · have hap : 0 < 1 - Complex.normSq a := lt_of_le_of_ne (by linarith) (by intro h; apply hab; linarith)
      have ht := hq ((a * d - b) / ((1 - Complex.normSq a : ℝ) : ℂ))
        ((star a * b - d) / ((1 - Complex.normSq a : ℝ) : ℂ)) 1 0
      have heq : (1 - Complex.normSq a) *
          (Complex.normSq ((a * d - b) / ((1 - Complex.normSq a : ℝ) : ℂ)) +
           Complex.normSq ((star a * b - d) / ((1 - Complex.normSq a : ℝ) : ℂ)) +
           Complex.normSq 1 + Complex.normSq 0 +
           2 * (star ((a * d - b) / ((1 - Complex.normSq a : ℝ) : ℂ)) * a *
                  ((star a * b - d) / ((1 - Complex.normSq a : ℝ) : ℂ)) +
                star ((a * d - b) / ((1 - Complex.normSq a : ℝ) : ℂ)) * b * 1 +
                star ((a * d - b) / ((1 - Complex.normSq a : ℝ) : ℂ)) * A 0 3 * 0 +
                star ((star a * b - d) / ((1 - Complex.normSq a : ℝ) : ℂ)) * d * 1 +
                star ((star a * b - d) / ((1 - Complex.normSq a : ℝ) : ℂ)) * A 1 3 * 0 +
                star 1 * A 2 3 * 0).re) = 1 - U + 2 * z.re := by
        have hne : 1 - Complex.normSq a ≠ 0 := ne_of_gt hap
        have hnc : ((1 - Complex.normSq a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
        let r : ℝ := 1 - Complex.normSq a
        have hr_ne : r ≠ 0 := hne
        have hst : ∀ w : ℂ, star (w / (r : ℂ)) = star w / (r : ℂ) := by
          intro w; simp [star_div₀, Complex.star_def]
        have hdiv2 : ∀ x y : ℂ, (x / (r : ℂ) * a * (y / (r : ℂ))).re = (x * a * y).re / r ^ 2 := by
          intro x y
          rw [show x / (r : ℂ) * a * (y / (r : ℂ)) = (x * a * y) / ((r ^ 2 : ℝ) : ℂ) by
            push_cast; field_simp [Complex.ofReal_ne_zero.mpr hr_ne]]
          exact Complex.div_ofReal_re _ _
        have hdiv1 : ∀ x y : ℂ, (x / (r : ℂ) * y).re = (x * y).re / r := by
          intro x y
          rw [show x / (r : ℂ) * y = (x * y) / (r : ℂ) by ring]
          exact Complex.div_ofReal_re _ _
        have hnsr : ∀ w : ℂ, Complex.normSq (w / (r : ℂ)) = Complex.normSq w / r ^ 2 := by
          intro w; rw [Complex.normSq_div, Complex.normSq_ofReal, sq]
        simp only [mul_zero, add_zero, mul_one, Complex.normSq_one, Complex.normSq_zero]
        change r * (Complex.normSq ((a * d - b) / (r : ℂ)) +
          Complex.normSq ((star a * b - d) / (r : ℂ)) + 1 +
          2 * (star ((a * d - b) / (r : ℂ)) * a * ((star a * b - d) / (r : ℂ)) +
               star ((a * d - b) / (r : ℂ)) * b +
               star ((star a * b - d) / (r : ℂ)) * d).re) = 1 - U + 2 * z.re
        rw [hnsr, hnsr, hst, hst,
          Complex.add_re, Complex.add_re, hdiv2, hdiv1, hdiv1]
        field_simp [hr_ne]
        simp only [r, U, z, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
        ring
      nlinarith
  have hz_sq : z.re ^ 2 + z.im ^ 2 = Complex.normSq a * Complex.normSq b * Complex.normSq d := by
    have : Complex.normSq z = Complex.normSq a * Complex.normSq b * Complex.normSq d := by
      simp [z, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj]; ring
    rw [complex_normSq_eq] at this; exact this
  have hs3 : Real.sqrt 3 ^ 2 = 3 := sqrt3_sq
  by_cases hU : U ≤ 9 / 4
  · have ham := amgm3 (Complex.normSq a) (Complex.normSq b) (Complex.normSq d) hu0 hv0 hw0
    have hcs : ∀ sg : ℝ, sg ^ 2 = 1 → (3 * z.re + sg * Real.sqrt 3 * z.im) ^ 2 ≤ U ^ 2 := by
      intro sg hsg
      have h1 : (3 * z.re + sg * Real.sqrt 3 * z.im) ^ 2 ≤ 12 * (z.re ^ 2 + z.im ^ 2) := by
        have hss : (sg * Real.sqrt 3) ^ 2 = 3 := by rw [mul_pow, hsg, hs3, one_mul]
        nlinarith [sq_nonneg (sg * Real.sqrt 3 * z.re - 3 * z.im)]
      have h2 : 12 * (z.re ^ 2 + z.im ^ 2) ≤ (4 : ℝ) / 9 * U ^ 3 := by linarith
      have h3 : (4 : ℝ) / 9 * U ^ 3 ≤ U ^ 2 := by nlinarith [sq_nonneg U]
      linarith
    have hU0 : 0 ≤ U := by positivity
    constructor
    · have := hcs (-1) (by norm_num); nlinarith
    · have := hcs 1 (by norm_num); nlinarith
  · push Not at hU
    have hy2 : z.im ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg z.re, mul_le_mul_of_nonneg_left hv hu0, mul_le_mul_of_nonneg_left hw (mul_nonneg hu0 hv0)]
    have hy : -1 ≤ z.im ∧ z.im ≤ 1 := by constructor <;> nlinarith
    have hs3lt : Real.sqrt 3 < 2 := by nlinarith [Real.sqrt_nonneg 3]
    constructor <;> nlinarith [Real.sqrt_nonneg 3]

-- Principal 3x3 permanent <= perC A (using the 4th row Schur/Gram contraction!)
lemma principal3_le_per (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : Corr4 A) :
    let a := A 0 1; let b := A 0 2; let d := A 1 2
    1 + Complex.normSq a + Complex.normSq b + Complex.normSq d + 2 * (a * d * star b).re ≤ (perC A).re := by
  intro a b d
  -- Apply symmetric-tensor Gram vector v = c* y1 + e* y2 + f* y3 directly via spectral theorem!
  have hH := hA.1.1
  let U := (hH.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℂ)
  let lam := hH.eigenvalues
  have hlam_nn : ∀ i : Fin 4, 0 ≤ lam i := by
    intro i
    have hv := hA.1.2 (hH.eigenvectorBasis i)
    rw [hH.mulVec_eigenvectorBasis i, dotProduct_smul, Complex.real_smul] at hv
    have hunit : (star (hH.eigenvectorBasis i) ⬝ᵥ hH.eigenvectorBasis i) = 1 := by
      have hn : ‖hH.eigenvectorBasis i‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
      have hsq : ∑ j : Fin 4, Complex.normSq ((hH.eigenvectorBasis i).ofLp j) = 1 := by
        have := congrArg (fun x => x ^ 2) hn
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), one_pow] at this
        simpa [Complex.normSq_eq_norm_sq] using this
      calc (star (hH.eigenvectorBasis i) ⬝ᵥ hH.eigenvectorBasis i)
          = ∑ j : Fin 4, (Complex.normSq ((hH.eigenvectorBasis i).ofLp j) : ℂ) := by
              simp only [dotProduct, Pi.star_apply]; apply Finset.sum_congr rfl; intro j _
              rw [mul_comm, Complex.star_def, Complex.mul_conj]
        _ = 1 := by exact_mod_cast hsq
    simpa [hunit] using hv
  let x : Fin 4 → Fin 4 → ℂ := fun i k => (Real.sqrt (lam k) : ℂ) * U i k
  have hgram : ∀ i j : Fin 4, ∑ k : Fin 4, x i k * star (x j k) = A i j := by
    intro i j
    have hsp := congrFun (congrFun hH.spectral_theorem i) j
    simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.conjTranspose_apply,
      Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq] at hsp
    rw [hsp]
    apply Finset.sum_congr rfl; intro k _
    have hs : (Real.sqrt (lam k) : ℂ) * (Real.sqrt (lam k) : ℂ) = (lam k : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (hlam_nn k)
    simp only [x, star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [show (Real.sqrt (lam k) : ℂ) * U i k * ((Real.sqrt (lam k) : ℂ) * (starRingEnd ℂ) (U j k)) =
      U i k * ((Real.sqrt (lam k) : ℂ) * (Real.sqrt (lam k) : ℂ)) * (starRingEnd ℂ) (U j k) by ring, hs]; rfl
  -- v(k, l) = star c * (x 1 k * x 2 l + x 2 k * x 1 l) + star e * (x 0 k * x 2 l + x 2 k * x 0 l) + star f * (x 0 k * x 1 l + x 1 k * x 0 l)
  let c := A 0 3; let e := A 1 3; let f := A 2 3
  let v : Fin 4 × Fin 4 → ℂ := fun p =>
    c * (x 1 p.1 * x 2 p.2 + x 2 p.1 * x 1 p.2) +
    e * (x 0 p.1 * x 2 p.2 + x 2 p.1 * x 0 p.2) +
    f * (x 0 p.1 * x 1 p.2 + x 1 p.1 * x 0 p.2)
  have hv_nn : 0 ≤ ∑ p : Fin 4 × Fin 4, Complex.normSq (v p) :=
    Finset.sum_nonneg fun p _ => Complex.normSq_nonneg _
  have hinner : ∀ p q r s : Fin 4,
      ∑ kl : Fin 4 × Fin 4, (x p kl.1 * x q kl.2 + x q kl.1 * x p kl.2) *
        star (x r kl.1 * x s kl.2 + x s kl.1 * x r kl.2) =
      2 * (A p r * A q s + A p s * A q r) := by
    intro p q r s
    have h1 : ∀ p' q' r' s' : Fin 4,
        ∑ kl : Fin 4 × Fin 4, (x p' kl.1 * x q' kl.2) * star (x r' kl.1 * x s' kl.2) =
        A p' r' * A q' s' := by
      intro p' q' r' s'
      rw [← hgram p' r', ← hgram q' s', Fintype.sum_prod_type, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl; intro k _
      apply Finset.sum_congr rfl; intro l _
      simp only [star_mul']; ring
    have heq : (fun kl : Fin 4 × Fin 4 => (x p kl.1 * x q kl.2 + x q kl.1 * x p kl.2) *
        star (x r kl.1 * x s kl.2 + x s kl.1 * x r kl.2)) =
        (fun kl => (x p kl.1 * x q kl.2) * star (x r kl.1 * x s kl.2) +
                   (x p kl.1 * x q kl.2) * star (x s kl.1 * x r kl.2) +
                   (x q kl.1 * x p kl.2) * star (x r kl.1 * x s kl.2) +
                   (x q kl.1 * x p kl.2) * star (x s kl.1 * x r kl.2)) := by
      ext kl; simp only [star_add]; ring
    rw [heq, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      h1 p q r s, h1 p q s r, h1 q p r s, h1 q p s r]
    ring
  have hv_eq : ∑ p : Fin 4 × Fin 4, Complex.normSq (v p) =
      2 * ((perC A).re - (1 + Complex.normSq a + Complex.normSq b + Complex.normSq d + 2 * (a * d * star b).re)) := by
    have hsumC : (∑ p : Fin 4 × Fin 4, v p * star (v p)) =
        2 * (c * star c * (A 1 1 * A 2 2 + A 1 2 * A 2 1) +
             e * star e * (A 0 0 * A 2 2 + A 0 2 * A 2 0) +
             f * star f * (A 0 0 * A 1 1 + A 0 1 * A 1 0) +
             c * star e * (A 1 0 * A 2 2 + A 1 2 * A 2 0) +
             e * star c * (A 0 1 * A 2 2 + A 0 2 * A 2 1) +
             c * star f * (A 1 0 * A 2 1 + A 1 1 * A 2 0) +
             f * star c * (A 0 1 * A 1 2 + A 0 2 * A 1 1) +
             e * star f * (A 0 0 * A 2 1 + A 0 1 * A 2 0) +
             f * star e * (A 0 0 * A 1 2 + A 0 2 * A 1 0)) := by
      let y1 : Fin 4 × Fin 4 → ℂ := fun p => x 1 p.1 * x 2 p.2 + x 2 p.1 * x 1 p.2
      let y2 : Fin 4 × Fin 4 → ℂ := fun p => x 0 p.1 * x 2 p.2 + x 2 p.1 * x 0 p.2
      let y3 : Fin 4 × Fin 4 → ℂ := fun p => x 0 p.1 * x 1 p.2 + x 1 p.1 * x 0 p.2
      have hsub : ∀ p, v p * star (v p) =
          c * star c * (y1 p * star (y1 p)) + e * star e * (y2 p * star (y2 p)) +
          f * star f * (y3 p * star (y3 p)) + c * star e * (y1 p * star (y2 p)) +
          e * star c * (y2 p * star (y1 p)) + c * star f * (y1 p * star (y3 p)) +
          f * star c * (y3 p * star (y1 p)) + e * star f * (y2 p * star (y3 p)) +
          f * star e * (y3 p * star (y2 p)) := by
        intro p; simp only [v, y1, y2, y3, star_add, star_mul', star_star]; ring
      simp_rw [hsub, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hinner 1 2 1 2, hinner 0 2 0 2, hinner 0 1 0 1,
          hinner 1 2 0 2, hinner 0 2 1 2, hinner 1 2 0 1,
          hinner 0 1 1 2, hinner 0 2 0 1, hinner 0 1 0 2]
      ring
    have hre := congrArg Complex.re hsumC
    have hlhs : (∑ p : Fin 4 × Fin 4, v p * star (v p)).re = ∑ p : Fin 4 × Fin 4, Complex.normSq (v p) := by
      rw [Complex.re_sum]
      apply Finset.sum_congr rfl; intro p _
      simp [Complex.normSq_apply, Complex.mul_re]
    rw [hlhs] at hre
    rw [hre, (perC_corr A hA).1]
    obtain ⟨h00, h11, h22, h33, h10, h20, h30, h21, h31, h32⟩ := corr_entries A hA
    rw [h00, h11, h22, h10, h20, h21]
    simp only [a, b, c, d, e, f, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  linarith

-- Block contractions: R_+ <= perC A, (1+|a|^2)(1+|f|^2) <= perC A, R_wedge <= perC A, 1+|af|^2+|cd|^2 <= perC A
lemma Rplus_le_per (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : Corr4 A) :
    let a := A 0 1; let b := A 0 2; let c := A 0 3
    let d := A 1 2; let e := A 1 3; let f := A 2 3
    (1 + Complex.normSq b) * (1 + Complex.normSq e) + Complex.normSq (a * f + c * star d) ≤ (perC A).re := by
  intro a b c d e f
  have hb1 : Complex.normSq b ≤ 1 := corr_off_le_one A hA 0 2 (by decide)
  have he1 : Complex.normSq e ≤ 1 := corr_off_le_one A hA 1 3 (by decide)
  let r := Real.sqrt (1 - Complex.normSq b)
  have hr2 : r ^ 2 = 1 - Complex.normSq b := Real.sq_sqrt (by linarith)
  let y0 : ℂ := a + star d * b
  let y1 : ℂ := star d * (r : ℂ)
  let g0 : ℂ := c + f * b
  let g1 : ℂ := f * (r : ℂ)
  let Y := Complex.normSq y0 + Complex.normSq y1
  let Z := Complex.normSq g0 + Complex.normSq g1
  let h : ℂ := star y0 * g0 + star y1 * g1
  have hgap : (perC A).re - ((1 + Complex.normSq b) * (1 + Complex.normSq e) + Complex.normSq (a * f + c * star d)) =
      Y + Z + 2 * (star e * h).re := by
    rw [(perC_corr A hA).1]
    simp only [Y, Z, h, y0, y1, g0, g1, a, b, c, d, e, f, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring_nf; simp only [hr2, b, Complex.normSq_apply]; ring
  have hcs : ((star e * h).re) ^ 2 ≤ Y * Z := by
    have h1 : ((star e * h).re) ^ 2 ≤ Complex.normSq (star e * h) := by
      rw [complex_normSq_eq]; nlinarith [sq_nonneg (star e * h).im]
    have h2 : Complex.normSq (star e * h) = Complex.normSq e * Complex.normSq h := by
      simp [Complex.normSq_mul, Complex.normSq_conj]
    have h3 : Complex.normSq h ≤ Y * Z := by
      have hlag : Y * Z - Complex.normSq h = Complex.normSq (y0 * g1 - y1 * g0) := by
        simp only [Y, Z, h, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
          Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
        ring
      linarith [Complex.normSq_nonneg (y0 * g1 - y1 * g0)]
    nlinarith [Complex.normSq_nonneg h]
  have hY0 : 0 ≤ Y := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have hZ0 : 0 ≤ Z := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have hge0 : 0 ≤ Y + Z + 2 * (star e * h).re := by
    have : (2 * (star e * h).re) ^ 2 ≤ (Y + Z) ^ 2 := by nlinarith [sq_nonneg (Y - Z)]
    nlinarith
  linarith

-- Helper: conjugate a correlation matrix by a permutation τ ∈ S_4!
noncomputable def permMat (τ : Equiv.Perm (Fin 4)) (A : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j => A (τ i) (τ j)

lemma permMat_corr (τ : Equiv.Perm (Fin 4)) (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : Corr4 A) :
    Corr4 (permMat τ A) := by
  refine ⟨⟨?_, ?_⟩, fun i => hA.2 (τ i)⟩
  · ext i j; simp [permMat, Matrix.conjTranspose_apply]
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA.1.1 (τ i)) (τ j)
  · intro x
    let y : Fin 4 → ℂ := fun k => x (τ.symm k)
    have ht := hA.1.2 y
    have heq : (star x ⬝ᵥ (permMat τ A).mulVec x) = star y ⬝ᵥ A.mulVec y := by
      simp only [dotProduct, Matrix.mulVec, permMat, Pi.star_apply, y]
      rw [← Equiv.sum_comp τ.symm]
      apply Finset.sum_congr rfl; intro i _
      simp only [Equiv.apply_symm_apply]
      congr 1
      rw [← Equiv.sum_comp τ.symm]
      apply Finset.sum_congr rfl; intro j _
      simp only [Equiv.apply_symm_apply]
    rw [heq]; exact ht

lemma perC_permMat (τ : Equiv.Perm (Fin 4)) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    perC (permMat τ A) = perC A := by
  simp only [perC, permMat]
  let e : Equiv.Perm (Fin 4) ≃ Equiv.Perm (Fin 4) :=
    ⟨fun σ => τ⁻¹ * σ * τ, fun σ => τ * σ * τ⁻¹,
     fun σ => by group, fun σ => by group⟩
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl; intro σ _
  rw [← Equiv.prod_comp τ.symm]
  apply Finset.prod_congr rfl; intro i _
  simp [e, Equiv.Perm.mul_apply]

lemma matching_bounds (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : Corr4 A) :
    let a := A 0 1; let b := A 0 2; let c := A 0 3
    let d := A 1 2; let e := A 1 3; let f := A 2 3
    (1 + Complex.normSq a) * (1 + Complex.normSq f) ≤ (perC A).re ∧
    (1 + Complex.normSq c) * (1 + Complex.normSq d) ≤ (perC A).re ∧
    1 + Complex.normSq a * Complex.normSq f + Complex.normSq c * Complex.normSq d ≤ (perC A).re ∧
    (1 - Complex.normSq b) * (1 - Complex.normSq e) + Complex.normSq (a * f - c * star d) ≤ (perC A).re := by
  intro a b c d e f
  have h1 : (1 + Complex.normSq a) * (1 + Complex.normSq f) ≤ (perC A).re := by
    have hR := Rplus_le_per (permMat (Equiv.swap 1 2) A) (permMat_corr _ A hA)
    rw [perC_permMat] at hR
    have ha' : permMat (Equiv.swap 1 2) A 0 2 = a := by simp [permMat, a, Equiv.swap_apply_of_ne_of_ne]
    have hf' : permMat (Equiv.swap 1 2) A 1 3 = f := by simp [permMat, f, Equiv.swap_apply_of_ne_of_ne]
    rw [ha', hf'] at hR
    linarith [Complex.normSq_nonneg (permMat (Equiv.swap 1 2) A 0 1 * permMat (Equiv.swap 1 2) A 2 3 +
      permMat (Equiv.swap 1 2) A 0 3 * star (permMat (Equiv.swap 1 2) A 1 2))]
  have h2 : (1 + Complex.normSq c) * (1 + Complex.normSq d) ≤ (perC A).re := by
    have hR := Rplus_le_per (permMat (Equiv.swap 2 3) A) (permMat_corr _ A hA)
    rw [perC_permMat] at hR
    have hc' : permMat (Equiv.swap 2 3) A 0 2 = c := by simp [permMat, c, Equiv.swap_apply_of_ne_of_ne]
    have hd' : permMat (Equiv.swap 2 3) A 1 3 = d := by simp [permMat, d, Equiv.swap_apply_of_ne_of_ne]
    rw [hc', hd'] at hR
    linarith [Complex.normSq_nonneg (permMat (Equiv.swap 2 3) A 0 1 * permMat (Equiv.swap 2 3) A 2 3 +
      permMat (Equiv.swap 2 3) A 0 3 * star (permMat (Equiv.swap 2 3) A 1 2))]
  have ha1 : Complex.normSq a ≤ 1 := corr_off_le_one A hA 0 1 (by decide)
  have hb1 : Complex.normSq b ≤ 1 := corr_off_le_one A hA 0 2 (by decide)
  have hc1 : Complex.normSq c ≤ 1 := corr_off_le_one A hA 0 3 (by decide)
  have hd1 : Complex.normSq d ≤ 1 := corr_off_le_one A hA 1 2 (by decide)
  have he1 : Complex.normSq e ≤ 1 := corr_off_le_one A hA 1 3 (by decide)
  have hf1 : Complex.normSq f ≤ 1 := corr_off_le_one A hA 2 3 (by decide)
  have h3 : 1 + Complex.normSq a * Complex.normSq f + Complex.normSq c * Complex.normSq d ≤ (perC A).re := by
    by_cases hxy : Complex.normSq a * Complex.normSq f ≤ Complex.normSq c * Complex.normSq d
    · nlinarith only [h2, hxy, hc1, Complex.normSq_nonneg c, Complex.normSq_nonneg d]
    · nlinarith only [h1, hxy, ha1, Complex.normSq_nonneg a, Complex.normSq_nonneg f]
  have h4 : (1 - Complex.normSq b) * (1 - Complex.normSq e) + Complex.normSq (a * f - c * star d) ≤ (perC A).re := by
    -- Exterior Cauchy-Schwarz: |a*f - c*star d|^2 <= (1-|b|^2)(1-|e|^2) via 2x2 Schur of (x1∧x3, x2∧x4)!
    have hext : Complex.normSq (a * f - c * star d) ≤ (1 - Complex.normSq b) * (1 - Complex.normSq e) := by
      have hH := hA.1.1
      let U := (hH.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℂ)
      let lam := hH.eigenvalues
      have hlam_nn : ∀ i : Fin 4, 0 ≤ lam i := by
        intro i
        have hv := hA.1.2 (hH.eigenvectorBasis i)
        rw [hH.mulVec_eigenvectorBasis i, dotProduct_smul, Complex.real_smul] at hv
        have hunit : (star (hH.eigenvectorBasis i) ⬝ᵥ hH.eigenvectorBasis i) = 1 := by
          have hn : ‖hH.eigenvectorBasis i‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
          have hsq : ∑ j : Fin 4, Complex.normSq ((hH.eigenvectorBasis i).ofLp j) = 1 := by
            have := congrArg (fun x => x ^ 2) hn
            rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), one_pow] at this
            simpa [Complex.normSq_eq_norm_sq] using this
          calc (star (hH.eigenvectorBasis i) ⬝ᵥ hH.eigenvectorBasis i)
              = ∑ j : Fin 4, (Complex.normSq ((hH.eigenvectorBasis i).ofLp j) : ℂ) := by
                  simp only [dotProduct, Pi.star_apply]; apply Finset.sum_congr rfl; intro j _
                  rw [mul_comm, Complex.star_def, Complex.mul_conj]
            _ = 1 := by exact_mod_cast hsq
        simpa [hunit] using hv
      let x : Fin 4 → Fin 4 → ℂ := fun i k => (Real.sqrt (lam k) : ℂ) * U i k
      have hgram : ∀ i j : Fin 4, ∑ k : Fin 4, x i k * star (x j k) = A i j := by
        intro i j
        have hsp := congrFun (congrFun hH.spectral_theorem i) j
        simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
          Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.conjTranspose_apply,
          Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq] at hsp
        rw [hsp]; apply Finset.sum_congr rfl; intro k _
        have hs : (Real.sqrt (lam k) : ℂ) * (Real.sqrt (lam k) : ℂ) = (lam k : ℂ) := by
          exact_mod_cast Real.mul_self_sqrt (hlam_nn k)
        simp only [x, star_mul', Complex.star_def, Complex.conj_ofReal]
        rw [show (Real.sqrt (lam k) : ℂ) * U i k * ((Real.sqrt (lam k) : ℂ) * (starRingEnd ℂ) (U j k)) =
          U i k * ((Real.sqrt (lam k) : ℂ) * (Real.sqrt (lam k) : ℂ)) * (starRingEnd ℂ) (U j k) by ring, hs]; rfl
      let u : Fin 4 × Fin 4 → ℂ := fun p => x 0 p.1 * x 2 p.2 - x 2 p.1 * x 0 p.2
      let v : Fin 4 × Fin 4 → ℂ := fun p => x 1 p.1 * x 3 p.2 - x 3 p.1 * x 1 p.2
      have hpair : ∀ p q r s : Fin 4,
          ∑ kl : Fin 4 × Fin 4, (x p kl.1 * x q kl.2 - x q kl.1 * x p kl.2) *
            star (x r kl.1 * x s kl.2 - x s kl.1 * x r kl.2) =
          2 * (A p r * A q s - A p s * A q r) := by
        intro p q r s
        have h1 : ∀ p' q' r' s' : Fin 4,
            ∑ kl : Fin 4 × Fin 4, (x p' kl.1 * x q' kl.2) * star (x r' kl.1 * x s' kl.2) =
            A p' r' * A q' s' := by
          intro p' q' r' s'
          rw [← hgram p' r', ← hgram q' s', Fintype.sum_prod_type, Finset.sum_mul_sum]
          apply Finset.sum_congr rfl; intro k _
          apply Finset.sum_congr rfl; intro l _
          simp only [star_mul']; ring
        have heq : (fun kl : Fin 4 × Fin 4 => (x p kl.1 * x q kl.2 - x q kl.1 * x p kl.2) *
            star (x r kl.1 * x s kl.2 - x s kl.1 * x r kl.2)) =
            (fun kl => (x p kl.1 * x q kl.2) * star (x r kl.1 * x s kl.2) -
                       (x p kl.1 * x q kl.2) * star (x s kl.1 * x r kl.2) -
                       (x q kl.1 * x p kl.2) * star (x r kl.1 * x s kl.2) +
                       (x q kl.1 * x p kl.2) * star (x s kl.1 * x r kl.2)) := by
          ext kl; simp only [star_sub]; ring
        rw [heq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          h1 p q r s, h1 p q s r, h1 q p r s, h1 q p s r]; ring
      have hnu : ∑ kl, Complex.normSq (u kl) = 2 * (1 - Complex.normSq b) := by
        have ht := congrArg Complex.re (hpair 0 2 0 2)
        have h0 : (∑ kl, u kl * star (u kl)).re = ∑ kl, Complex.normSq (u kl) := by
          rw [Complex.re_sum]; apply Finset.sum_congr rfl; intro kl _; simp [Complex.normSq_apply, Complex.mul_re]
        rw [h0] at ht; rw [ht]
        obtain ⟨h00, _, h22, _, _, h20, _, _, _, _⟩ := corr_entries A hA
        rw [h00, h22, h20]; simp [b, Complex.normSq_apply, Complex.mul_re]
      have hnv : ∑ kl, Complex.normSq (v kl) = 2 * (1 - Complex.normSq e) := by
        have ht := congrArg Complex.re (hpair 1 3 1 3)
        have h0 : (∑ kl, v kl * star (v kl)).re = ∑ kl, Complex.normSq (v kl) := by
          rw [Complex.re_sum]; apply Finset.sum_congr rfl; intro kl _; simp [Complex.normSq_apply, Complex.mul_re]
        rw [h0] at ht; rw [ht]
        obtain ⟨_, h11, _, h33, _, _, _, _, h31, _⟩ := corr_entries A hA
        rw [h11, h33, h31]; simp [e, Complex.normSq_apply, Complex.mul_re]
      have huv : ∑ kl, u kl * star (v kl) = 2 * (a * f - c * star d) := by
        have ht := hpair 0 2 1 3
        obtain ⟨_, _, _, _, _, _, _, h21, _, _⟩ := corr_entries A hA
        rw [h21] at ht; simpa [u, v, a, c, d, f] using ht
      have hcs : Complex.normSq (∑ kl, u kl * star (v kl)) ≤
          (∑ kl, Complex.normSq (u kl)) * (∑ kl, Complex.normSq (v kl)) := by
        -- Standard finite Cauchy-Schwarz for complex sums
        have hnn : ∀ t : ℂ, 0 ≤ ∑ kl, Complex.normSq (u kl + t * v kl) :=
          fun t => Finset.sum_nonneg fun kl _ => Complex.normSq_nonneg _
        let su := ∑ kl, Complex.normSq (u kl)
        let sv := ∑ kl, Complex.normSq (v kl)
        let suv := ∑ kl, u kl * star (v kl)
        have hexp : ∀ t : ℂ, ∑ kl, Complex.normSq (u kl + t * v kl) =
            su + 2 * (star t * suv).re + Complex.normSq t * sv := by
          intro t
          have h1 : ∀ kl, Complex.normSq (u kl + t * v kl) =
              Complex.normSq (u kl) + 2 * (star t * (u kl * star (v kl))).re +
              Complex.normSq t * Complex.normSq (v kl) := by
            intro kl; simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
              Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
          simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum, ← Finset.mul_sum]; rfl
        by_cases hsv : sv = 0
        · have hv0 : ∀ kl, v kl = 0 := fun kl =>
            Complex.normSq_eq_zero.mp (le_antisymm
              (by have := Finset.single_le_sum (fun x _ => Complex.normSq_nonneg (v x)) (Finset.mem_univ kl); linarith)
              (Complex.normSq_nonneg _))
          simp [suv, hv0, hsv]
        · have hsvp : 0 < sv := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Ne.symm hsv)
          have hmin := hnn (-suv / (sv : ℂ))
          rw [hexp] at hmin
          have hsimp : sv * (su + 2 * (star (-suv / (sv : ℂ)) * suv).re + Complex.normSq (-suv / (sv : ℂ)) * sv) =
              su * sv - Complex.normSq suv := by
            have hne : sv ≠ 0 := ne_of_gt hsvp
            simp only [Complex.normSq_div, Complex.normSq_neg, Complex.normSq_ofReal,
              Complex.mul_re, Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.neg_re,
              Complex.neg_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
            field_simp; ring
          nlinarith
      rw [huv, hnu, hnv, Complex.normSq_mul] at hcs
      have : Complex.normSq (2 : ℂ) = 4 := by norm_num [Complex.normSq_apply]
      rw [this] at hcs; linarith
    let s := Real.sqrt (Complex.normSq (a * f - c * star d))
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hs2 : s ^ 2 = Complex.normSq (a * f - c * star d) := Real.sq_sqrt (Complex.normSq_nonneg _)
    have htri : s ≤ Real.sqrt (Complex.normSq a * Complex.normSq f) +
        Real.sqrt (Complex.normSq c * Complex.normSq d) := by
      have : Complex.normSq (a * f - c * star d) ≤
          (Real.sqrt (Complex.normSq a * Complex.normSq f) + Real.sqrt (Complex.normSq c * Complex.normSq d)) ^ 2 := by
        have hx2 := Real.sq_sqrt (mul_nonneg (Complex.normSq_nonneg a) (Complex.normSq_nonneg f))
        have hy2 := Real.sq_sqrt (mul_nonneg (Complex.normSq_nonneg c) (Complex.normSq_nonneg d))
        have hcross : -2 * (a * f * star (c * star d)).re ≤
            2 * Real.sqrt (Complex.normSq a * Complex.normSq f) * Real.sqrt (Complex.normSq c * Complex.normSq d) := by
          have : ((a * f * star (c * star d)).re) ^ 2 ≤
              (Complex.normSq a * Complex.normSq f) * (Complex.normSq c * Complex.normSq d) := by
            have h := Complex.normSq_apply (a * f * star (c * star d))
            have hm : Complex.normSq (a * f * star (c * star d)) =
                (Complex.normSq a * Complex.normSq f) * (Complex.normSq c * Complex.normSq d) := by
              simp [Complex.normSq_mul, Complex.normSq_conj]
            nlinarith [sq_nonneg (a * f * star (c * star d)).im]
          have hprod : (Real.sqrt (Complex.normSq a * Complex.normSq f) * Real.sqrt (Complex.normSq c * Complex.normSq d)) ^ 2 =
              (Complex.normSq a * Complex.normSq f) * (Complex.normSq c * Complex.normSq d) := by
            rw [mul_pow, hx2, hy2]
          nlinarith [Real.sqrt_nonneg (Complex.normSq a * Complex.normSq f),
            Real.sqrt_nonneg (Complex.normSq c * Complex.normSq d),
            mul_nonneg (Real.sqrt_nonneg (Complex.normSq a * Complex.normSq f)) (Real.sqrt_nonneg (Complex.normSq c * Complex.normSq d))]
        have hexp : Complex.normSq (a * f - c * star d) =
            Complex.normSq a * Complex.normSq f + Complex.normSq c * Complex.normSq d -
            2 * (a * f * star (c * star d)).re := by
          simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
            Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
        nlinarith
      nlinarith [Real.sqrt_nonneg (Complex.normSq a * Complex.normSq f),
        Real.sqrt_nonneg (Complex.normSq c * Complex.normSq d)]
    have hs1 : s ≤ 1 := by
      have hb0 := Complex.normSq_nonneg b; have he0 := Complex.normSq_nonneg e
      have hbe : (1 - Complex.normSq b) * (1 - Complex.normSq e) ≤ 1 := by
        nlinarith only [hb0, he0, hb1, he1]
      nlinarith only [hext, hs2, hs0, hbe]
    have hP0 : 0 ≤ (perC A).re := (scalar_bounds A hA).2.2.2.2.2.2.2.2.trans' zero_le_one
    have hxP : (1 + Real.sqrt (Complex.normSq a * Complex.normSq f)) ^ 2 ≤ (perC A).re := by
      have hsq := Real.sq_sqrt (mul_nonneg (Complex.normSq_nonneg a) (Complex.normSq_nonneg f))
      have ham : 2 * Real.sqrt (Complex.normSq a * Complex.normSq f) ≤ Complex.normSq a + Complex.normSq f := by
        rw [Real.sqrt_mul (Complex.normSq_nonneg a) (Complex.normSq f)]
        nlinarith only [sq_nonneg (Real.sqrt (Complex.normSq a) - Real.sqrt (Complex.normSq f)),
          Real.sq_sqrt (Complex.normSq_nonneg a), Real.sq_sqrt (Complex.normSq_nonneg f)]
      linarith only [h1, hsq, ham]
    have hyP : (1 + Real.sqrt (Complex.normSq c * Complex.normSq d)) ^ 2 ≤ (perC A).re := by
      have hsq := Real.sq_sqrt (mul_nonneg (Complex.normSq_nonneg c) (Complex.normSq_nonneg d))
      have ham : 2 * Real.sqrt (Complex.normSq c * Complex.normSq d) ≤ Complex.normSq c + Complex.normSq d := by
        rw [Real.sqrt_mul (Complex.normSq_nonneg c) (Complex.normSq d)]
        nlinarith only [sq_nonneg (Real.sqrt (Complex.normSq c) - Real.sqrt (Complex.normSq d)),
          Real.sq_sqrt (Complex.normSq_nonneg c), Real.sq_sqrt (Complex.normSq_nonneg d)]
      linarith only [h2, hsq, ham]
    have hsP : (1 + s / 2) ^ 2 ≤ (perC A).re := by
      have hsqP : 0 ≤ Real.sqrt (perC A).re := Real.sqrt_nonneg _
      have hPsq : Real.sqrt (perC A).re ^ 2 = (perC A).re := Real.sq_sqrt hP0
      have hx' : 1 + Real.sqrt (Complex.normSq a * Complex.normSq f) ≤ Real.sqrt (perC A).re := by
        nlinarith only [hxP, hPsq, hsqP, Real.sqrt_nonneg (Complex.normSq a * Complex.normSq f)]
      have hy' : 1 + Real.sqrt (Complex.normSq c * Complex.normSq d) ≤ Real.sqrt (perC A).re := by
        nlinarith only [hyP, hPsq, hsqP, Real.sqrt_nonneg (Complex.normSq c * Complex.normSq d)]
      have hmid : 1 + s / 2 ≤ Real.sqrt (perC A).re := by linarith only [hx', hy', htri]
      nlinarith only [hmid, hPsq, hs0]
    have hfinal : (1 - Complex.normSq b) * (1 - Complex.normSq e) + s ^ 2 ≤ (1 + s / 2) ^ 2 := by
      have hb0 := Complex.normSq_nonneg b; have he0 := Complex.normSq_nonneg e
      have hf1' : (1 - Complex.normSq b) * (1 - Complex.normSq e) ≤ 1 := by
        nlinarith only [hb0, he0, hb1, he1]
      have hf2' : s ^ 2 ≤ s + s ^ 2 / 4 := by nlinarith only [hs0, hs1]
      linarith only [hf1', hf2']
    linarith only [hext, hs2, hfinal, hsP]
  exact ⟨h1, h2, h3, h4⟩

-- ============================================================
-- Section 3: Perm encoding, ℤ[i], ℤ[ω], and generic P_k theorem
-- ============================================================





-- Gaussian & Eisenstein integer pairs for 1-line `decide` character-table verification
def gAdd (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 + b.1, a.2 + b.2)
def gMul (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
def gConj (a : ℤ × ℤ) : ℤ × ℤ := (a.1, -a.2)
noncomputable def gCast (a : ℤ × ℤ) : ℂ := (a.1 : ℂ) + (a.2 : ℂ) * Complex.I

lemma gCast_zero : gCast (0, 0) = 0 := by simp [gCast]
lemma gCast_nat_zero (k : ℕ) : gCast ((k : ℤ), 0) = (k : ℂ) := by simp [gCast]
lemma gCast_add (a b : ℤ × ℤ) : gCast (gAdd a b) = gCast a + gCast b := by
  simp only [gCast, gAdd, Int.cast_add]; ring
lemma gCast_mul (a b : ℤ × ℤ) : gCast (gMul a b) = gCast a * gCast b := by
  simp only [gCast, gMul, Int.cast_sub, Int.cast_add, Int.cast_mul]; ring_nf; simp [Complex.I_sq]; ring
lemma gCast_conj (a : ℤ × ℤ) : gCast (gConj a) = star (gCast a) := by
  simp only [gCast, gConj, Int.cast_neg, star_add, star_mul', Complex.star_def,
    map_intCast, Complex.conj_I]; ring
lemma gCast_fold_gAdd (l : List (ℤ × ℤ)) (acc : ℤ × ℤ) :
    gCast (l.foldl gAdd acc) = gCast acc + (l.map gCast).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, gCast_add]; ring

def eMul (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1 - a.2 * b.2)
def eConj (a : ℤ × ℤ) : ℤ × ℤ := (a.1 - a.2, -a.2)
noncomputable def eCast (a : ℤ × ℤ) : ℂ := (a.1 : ℂ) + (a.2 : ℂ) * ω

lemma eCast_zero : eCast (0, 0) = 0 := by simp [eCast]
lemma eCast_nat_zero (k : ℕ) : eCast ((k : ℤ), 0) = (k : ℂ) := by simp [eCast]
lemma eCast_add (a b : ℤ × ℤ) : eCast (gAdd a b) = eCast a + eCast b := by
  simp only [eCast, gAdd, Int.cast_add]; ring
lemma eCast_mul (a b : ℤ × ℤ) : eCast (eMul a b) = eCast a * eCast b := by
  simp only [eCast, eMul, Int.cast_sub, Int.cast_add, Int.cast_mul]; ring_nf; rw [ω_sq_eq]; ring
lemma eCast_conj (a : ℤ × ℤ) : eCast (eConj a) = star (eCast a) := by
  simp only [eCast, eConj, Int.cast_sub, Int.cast_neg, star_add, star_mul']
  rw [show star (a.1 : ℂ) = (a.1 : ℂ) from by simp [Complex.star_def],
      show star (a.2 : ℂ) = (a.2 : ℂ) from by simp [Complex.star_def],
      ω_conj, ω_sq_eq]
  ring
lemma eCast_fold_gAdd (l : List (ℤ × ℤ)) (acc : ℤ × ℤ) :
    eCast (l.foldl gAdd acc) = eCast acc + (l.map eCast).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, eCast_add]; ring

lemma sum_finRange_eq {n : ℕ} (f : Fin n → ℂ) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  exact (Fin.sum_univ_def f).symm

lemma filter_len_eq_sum {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    (((List.finRange n).filter (fun x => decide (p x))).length : ℂ) =
    ∑ x : Fin n, if p x then (1 : ℂ) else 0 := by
  have : ((List.finRange n).filter (fun x => decide (p x))).length =
      (Finset.univ.filter p).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
    congr 1; ext x; simp
  rw [this, Finset.card_filter]; simp

-- Generic isotypic-projection reduction: arbitrary rep ρ -> finite char table χ_k!
lemma bound_of_char_table_fin
    (H : Subgroup (Equiv.Perm (Fin 4))) [Fintype ↥H]
    {n r : ℕ} (e : Fin n ≃ H)
    (mul : Fin n → Fin n → Fin n) (inv : Fin n → Fin n)
    (e_mul : ∀ i j, e (mul i j) = e i * e j)
    (e_inv : ∀ i, e (inv i) = (e i)⁻¹)
    (d : Fin r → ℕ) (hd : ∀ k, 0 < d k)
    (χ : Fin r → Fin n → ℂ)
    (hrow : ∀ k g, ∑ h : Fin n, χ k h * χ k (mul (inv h) g) =
      (Fintype.card (Fin n) : ℂ) / (d k : ℂ) * χ k g)
    (hcol : ∀ g h, ∑ k : Fin r, star (χ k h) * χ k g =
      ∑ x : Fin n, if mul (mul x g) (inv x) = h then (1 : ℂ) else 0)
    (h1 : ∀ k, χ k (e.symm 1) = (d k : ℂ))
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ H V) (A : Matrix (Fin 4) (Fin 4) ℂ)
    (hirrep : ∀ k : Fin r,
      (∑ i : Fin n, χ k i * ∏ j : Fin 4, A j ((e i).val j)).re ≤ (d k : ℝ) * (perC A).re) :
    (generalizedMatrixFunction H (reprChar V ρ) A).re ≤
      (LinearMap.trace ℂ V (ρ (1 : H)) * perC A).re := by
  have hn_pos : 0 < n := by
    have : 0 < Fintype.card H := Fintype.card_pos_iff.mpr ⟨1⟩
    rwa [← Fintype.card_congr e, Fintype.card_fin] at this
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn_pos)
  let P : Fin r → (V →ₗ[ℂ] V) := fun k =>
    ((d k : ℂ) / (n : ℂ)) • ∑ h : Fin n, star (χ k h) • ρ (e h)
  have hP_idem : ∀ k : Fin r, IsIdempotentElem (P k) := by
    intro k
    have hdc : (d k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hd k))
    change P k * P k = P k
    simp only [P, smul_mul_smul_comm, Finset.sum_mul, Finset.mul_sum, ← map_mul]
    have hreidx : ∑ h1 : Fin n, ∑ h2 : Fin n, (star (χ k h1) * star (χ k h2)) • ρ (e h1 * e h2) =
        ∑ g : Fin n, (∑ h1 : Fin n, star (χ k h1) * star (χ k (mul (inv h1) g))) • ρ (e g) := by
      have step : ∀ h1 : Fin n,
          ∑ h2 : Fin n, (star (χ k h1) * star (χ k h2)) • ρ (e h1 * e h2) =
          ∑ g : Fin n, (star (χ k h1) * star (χ k (mul (inv h1) g))) • ρ (e g) := by
        intro h1
        let σ : Fin n ≃ Fin n :=
          ⟨mul h1, mul (inv h1),
           fun x => e.injective (by rw [e_mul, e_mul, e_inv, inv_mul_cancel_left]),
           fun x => e.injective (by rw [e_mul, e_mul, e_inv, mul_inv_cancel_left])⟩
        symm; rw [← Equiv.sum_comp σ]; symm
        apply Finset.sum_congr rfl; intro h2 _
        have h1' : mul (inv h1) (mul h1 h2) = h2 :=
          e.injective (by rw [e_mul, e_mul, e_inv, inv_mul_cancel_left])
        have h2' : e (mul h1 h2) = e h1 * e h2 := e_mul h1 h2
        simp only [σ, Equiv.coe_fn_mk, h1', h2']
      simp_rw [step]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro g _
      rw [Finset.sum_smul]
    rw [Finset.sum_comm]; rw [hreidx]
    have hterm : ∀ g : Fin n, ∑ h1 : Fin n, star (χ k h1) * star (χ k (mul (inv h1) g)) =
        (n : ℂ) / (d k : ℂ) * star (χ k g) := by
      intro g
      have hr := congrArg star (hrow k g)
      simp only [Fintype.card_fin, star_sum, star_mul', star_div₀, star_natCast] at hr
      rw [← hr]
    simp_rw [hterm, mul_smul, ← Finset.smul_sum, smul_smul]
    congr 1; field_simp
  have hmult : ∀ k : Fin r, ∃ m : ℕ, LinearMap.trace ℂ V (P k) = (m : ℂ) :=
    fun k => trace_idem_nat (P k) (hP_idem k)
  choose m hm using hmult
  have hdecomp : ∀ g : Fin n, reprChar V ρ (e g) =
      ∑ k : Fin r, ((m k : ℂ) / (d k : ℂ)) * χ k g := by
    intro g
    have htrP : ∀ k : Fin r, (m k : ℂ) =
        ((d k : ℂ) / (n : ℂ)) * ∑ h : Fin n, star (χ k h) * reprChar V ρ (e h) := by
      intro k; rw [← hm k]
      simp only [P, map_smul, map_sum, smul_eq_mul, reprChar]
    symm
    calc ∑ k : Fin r, ((m k : ℂ) / (d k : ℂ)) * χ k g
        = ∑ k : Fin r, (1 / (n : ℂ)) * ∑ h : Fin n, reprChar V ρ (e h) * (star (χ k h) * χ k g) := by
            apply Finset.sum_congr rfl; intro k _
            have hdc : (d k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hd k))
            rw [htrP k]
            have hfact : ((d k : ℂ) / (n : ℂ) * ∑ h : Fin n, star (χ k h) * reprChar V ρ (e h)) / (d k : ℂ) * χ k g =
                (1 / (n : ℂ)) * ((∑ h : Fin n, star (χ k h) * reprChar V ρ (e h)) * χ k g) := by field_simp
            rw [hfact, Finset.sum_mul]; rw [Finset.mul_sum]; rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro h _; ring
      _ = (1 / (n : ℂ)) * ∑ h : Fin n, reprChar V ρ (e h) * ∑ k : Fin r, star (χ k h) * χ k g := by
            rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro h _; rw [← Finset.mul_sum]
      _ = (1 / (n : ℂ)) * ∑ h : Fin n, reprChar V ρ (e h) *
            ∑ x : Fin n, if mul (mul x g) (inv x) = h then (1 : ℂ) else 0 := by
            simp_rw [hcol]
      _ = (1 / (n : ℂ)) * ∑ x : Fin n, reprChar V ρ (e (mul (mul x g) (inv x))) := by
            congr 1
            simp_rw [Finset.mul_sum, mul_ite, mul_one, mul_zero]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro x _
            simp
      _ = (1 / (n : ℂ)) * ∑ _x : Fin n, reprChar V ρ (e g) := by
            congr 1; apply Finset.sum_congr rfl; intro x _
            rw [e_mul, e_mul, e_inv]
            exact trace_conj ρ (e x) (e g)
      _ = reprChar V ρ (e g) := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp
  have hgmf : generalizedMatrixFunction H (reprChar V ρ) A =
      ∑ k : Fin r, ((m k : ℂ) / (d k : ℂ)) * ∑ i : Fin n, χ k i * ∏ j : Fin 4, A j ((e i).val j) := by
    simp only [generalizedMatrixFunction]
    rw [← Equiv.sum_comp e]
    simp_rw [hdecomp, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; ring
  have hdim : LinearMap.trace ℂ V (ρ (1 : H)) = ∑ k : Fin r, ((m k : ℂ) / (d k : ℂ)) * (d k : ℂ) := by
    have he1 : e (e.symm 1) = 1 := e.apply_symm_apply 1
    have htr1 : LinearMap.trace ℂ V (ρ (1 : H)) = reprChar V ρ (e (e.symm 1)) := by
      simp [reprChar, he1]
    rw [htr1, hdecomp]
    apply Finset.sum_congr rfl; intro k _
    rw [h1 k]
  rw [hgmf, hdim, Finset.sum_mul, Complex.re_sum, Complex.re_sum]
  apply Finset.sum_le_sum; intro k _
  have hc_re : (((m k : ℂ) / (d k : ℂ))).re = (m k : ℝ) / (d k : ℝ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
  have hc_im : (((m k : ℂ) / (d k : ℂ))).im = 0 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_im]
  have h1' : (((m k : ℂ) / (d k : ℂ)) * ∑ i : Fin n, χ k i * ∏ j : Fin 4, A j ((e i).val j)).re =
      ((m k : ℝ) / (d k : ℝ)) * (∑ i : Fin n, χ k i * ∏ j : Fin 4, A j ((e i).val j)).re := by
    simp [Complex.mul_re, hc_re, hc_im]
  have h2' : (((m k : ℂ) / (d k : ℂ)) * (d k : ℂ) * perC A).re =
      ((m k : ℝ) / (d k : ℝ)) * ((d k : ℝ) * (perC A).re) := by
    have : ((m k : ℂ) / (d k : ℂ)) * (d k : ℂ) * perC A = ((m k : ℂ) / (d k : ℂ)) * ((d k : ℂ) * perC A) := by ring
    rw [this]; simp [Complex.mul_re, hc_re, hc_im]
  rw [h1', h2']
  exact mul_le_mul_of_nonneg_left (hirrep k) (by positivity)

-- ============================================================
-- Section 4: The 11 canonical subgroups & 37 irrep bounds
-- ============================================================


-- ===== Subgroup 1 (|1| = 1, 1 irreps) =====
def codes_1 : List ℕ := [27]
def mem_1 (g : Equiv.Perm (Fin 4)) : Bool := pcode g ∈ codes_1
def mul_1 (i j : Fin 1) : Fin 1 := ⟨match i.val with
  | 0 => match j.val with | 0 => 0 | _ => 0
  | _ => 0, by revert i j; decide⟩
def inv_1 (i : Fin 1) : Fin 1 := ⟨match i.val with | 0 => 0 | _ => 0, by revert i; decide⟩
def d_1 (k : Fin 1) : ℕ := match k.val with | 0 => 1 | _ => 1
def perm_1 (i : Fin 1) : Equiv.Perm (Fin 4) := match i.val with
  | 0 => mkP 0 1 2 3
  | _ => 1
def codeIdx_1 (c : ℕ) : Option (Fin 1) := match c with
  | 27 => some ⟨0, by decide⟩
  | _ => none

lemma mem_1_iff (g : Equiv.Perm (Fin 4)) :
    mem_1 g = true ↔ ∃ i : Fin 1, perm_1 i = g := by
  constructor
  · intro hg
    have hmem : pcode g ∈ codes_1 := by simpa [mem_1] using hg
    simp only [codes_1, List.mem_cons, List.not_mem_nil, or_false] at hmem
    exact ⟨⟨0, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_1 ⟨0, by decide⟩) = pcode g; rw [hmem]; decide)⟩
  · rintro ⟨i, rfl⟩; simp only [mem_1, decide_eq_true_eq]; fin_cases i <;> decide

def sub_1 : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {g | mem_1 g = true}
  one_mem' := by rw [Set.mem_ofPred_eq, mem_1_iff]; exact ⟨⟨0, by decide⟩, by ext x; fin_cases x <;> decide⟩
  mul_mem' := by
    intro a b ha hb
    rw [Set.mem_ofPred_eq, mem_1_iff] at ha hb ⊢
    obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
    exact ⟨mul_1 i j, by
      have : pcode (perm_1 i * perm_1 j) = pcode (perm_1 (mul_1 i j)) := by
        revert i j; decide
      exact perm_eq_of_pcode_eq this.symm⟩
  inv_mem' := by
    intro a ha
    rw [Set.mem_ofPred_eq, mem_1_iff] at ha ⊢
    obtain ⟨i, rfl⟩ := ha
    exact ⟨inv_1 i, by
      have : pcode (perm_1 i)⁻¹ = pcode (perm_1 (inv_1 i)) := by
        revert i; decide
      exact perm_eq_of_pcode_eq this.symm⟩

lemma codeIdx_perm_1 (i : Fin 1) : codeIdx_1 (pcode (perm_1 i)) = some i := by
  fin_cases i <;> decide

noncomputable def equiv_1 : Fin 1 ≃ sub_1 :=
  Equiv.ofBijective (fun i => ⟨perm_1 i, (mem_1_iff _).mpr ⟨i, rfl⟩⟩) ⟨
    by
      intro i j h
      have hp := congrArg (fun x => codeIdx_1 (pcode x.val)) h
      simp only [codeIdx_perm_1] at hp
      exact Option.some.inj hp,
    by
      intro ⟨g, hg⟩
      obtain ⟨i, hi⟩ := (mem_1_iff g).mp hg
      exact ⟨i, Subtype.ext hi⟩⟩

lemma e_mul_1 (i j : Fin 1) :
    equiv_1 (mul_1 i j) = equiv_1 i * equiv_1 j := by
  apply Subtype.ext
  apply perm_eq_of_pcode_eq
  show pcode (perm_1 (mul_1 i j)) = pcode (perm_1 i * perm_1 j)
  revert i j; decide

lemma e_inv_1 (i : Fin 1) :
    equiv_1 (inv_1 i) = (equiv_1 i)⁻¹ := by
  apply Subtype.ext
  apply perm_eq_of_pcode_eq
  show pcode (perm_1 (inv_1 i)) = pcode (perm_1 i)⁻¹
  revert i; decide

noncomputable instance : Fintype ↥sub_1 := Fintype.ofEquiv (Fin 1) equiv_1
noncomputable def idx_1 (g : sub_1) : Fin 1 := equiv_1.symm g
def chiZ_1 (k : Fin 1) (j : Fin 1) : ℤ := match k.val with
  | 0 => match j.val with | 0 => (1 : ℤ) | _ => 0
  | _ => 0
noncomputable def chi_1 (k : Fin 1) (g : sub_1) : ℂ := (chiZ_1 k (idx_1 g) : ℂ)


-- ===== Subgroup C2t (|C2t| = 2, 2 irreps) =====
def codes_C2t : List ℕ := [27, 75]
def mem_C2t (g : Equiv.Perm (Fin 4)) : Bool := pcode g ∈ codes_C2t
def mul_C2t (i j : Fin 2) : Fin 2 := ⟨match i.val with
  | 0 => match j.val with | 0 => 0 | 1 => 1 | _ => 0
  | 1 => match j.val with | 0 => 1 | 1 => 0 | _ => 0
  | _ => 0, by revert i j; decide⟩
def inv_C2t (i : Fin 2) : Fin 2 := ⟨match i.val with | 0 => 0 | 1 => 1 | _ => 0, by revert i; decide⟩
def d_C2t (k : Fin 2) : ℕ := match k.val with | 0 => 1 | 1 => 1 | _ => 1
def perm_C2t (i : Fin 2) : Equiv.Perm (Fin 4) := match i.val with
  | 0 => mkP 0 1 2 3 | 1 => mkP 1 0 2 3
  | _ => 1
def codeIdx_C2t (c : ℕ) : Option (Fin 2) := match c with
  | 27 => some ⟨0, by decide⟩ | 75 => some ⟨1, by decide⟩
  | _ => none

lemma mem_C2t_iff (g : Equiv.Perm (Fin 4)) :
    mem_C2t g = true ↔ ∃ i : Fin 2, perm_C2t i = g := by
  constructor
  · intro hg
    have hmem : pcode g ∈ codes_C2t := by simpa [mem_C2t] using hg
    simp only [codes_C2t, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h
    · exact ⟨⟨0, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_C2t ⟨0, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨1, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_C2t ⟨1, by decide⟩) = pcode g; rw [h]; decide)⟩
  · rintro ⟨i, rfl⟩; simp only [mem_C2t, decide_eq_true_eq]; fin_cases i <;> decide

def sub_C2t : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {g | mem_C2t g = true}
  one_mem' := by rw [Set.mem_ofPred_eq, mem_C2t_iff]; exact ⟨⟨0, by decide⟩, by ext x; fin_cases x <;> decide⟩
  mul_mem' := by
    intro a b ha hb
    rw [Set.mem_ofPred_eq, mem_C2t_iff] at ha hb ⊢
    obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
    exact ⟨mul_C2t i j, by
      have : pcode (perm_C2t i * perm_C2t j) = pcode (perm_C2t (mul_C2t i j)) := by
        revert i j; decide
      exact perm_eq_of_pcode_eq this.symm⟩
  inv_mem' := by
    intro a ha
    rw [Set.mem_ofPred_eq, mem_C2t_iff] at ha ⊢
    obtain ⟨i, rfl⟩ := ha
    exact ⟨inv_C2t i, by
      have : pcode (perm_C2t i)⁻¹ = pcode (perm_C2t (inv_C2t i)) := by
        revert i; decide
      exact perm_eq_of_pcode_eq this.symm⟩

lemma codeIdx_perm_C2t (i : Fin 2) : codeIdx_C2t (pcode (perm_C2t i)) = some i := by
  fin_cases i <;> decide

noncomputable def equiv_C2t : Fin 2 ≃ sub_C2t :=
  Equiv.ofBijective (fun i => ⟨perm_C2t i, (mem_C2t_iff _).mpr ⟨i, rfl⟩⟩) ⟨
    by
      intro i j h
      have hp := congrArg (fun x => codeIdx_C2t (pcode x.val)) h
      simp only [codeIdx_perm_C2t] at hp
      exact Option.some.inj hp,
    by
      intro ⟨g, hg⟩
      obtain ⟨i, hi⟩ := (mem_C2t_iff g).mp hg
      exact ⟨i, Subtype.ext hi⟩⟩

lemma e_mul_C2t (i j : Fin 2) :
    equiv_C2t (mul_C2t i j) = equiv_C2t i * equiv_C2t j := by
  apply Subtype.ext
  apply perm_eq_of_pcode_eq
  show pcode (perm_C2t (mul_C2t i j)) = pcode (perm_C2t i * perm_C2t j)
  revert i j; decide

lemma e_inv_C2t (i : Fin 2) :
    equiv_C2t (inv_C2t i) = (equiv_C2t i)⁻¹ := by
  apply Subtype.ext
  apply perm_eq_of_pcode_eq
  show pcode (perm_C2t (inv_C2t i)) = pcode (perm_C2t i)⁻¹
  revert i; decide

noncomputable instance : Fintype ↥sub_C2t := Fintype.ofEquiv (Fin 2) equiv_C2t
noncomputable def idx_C2t (g : sub_C2t) : Fin 2 := equiv_C2t.symm g
def chiZ_C2t (k : Fin 2) (j : Fin 2) : ℤ := match k.val with
  | 0 => match j.val with | 0 => (1 : ℤ) | 1 => (1 : ℤ) | _ => 0
  | 1 => match j.val with | 0 => (1 : ℤ) | 1 => (-1 : ℤ) | _ => 0
  | _ => 0
noncomputable def chi_C2t (k : Fin 2) (g : sub_C2t) : ℂ := (chiZ_C2t k (idx_C2t g) : ℂ)


-- ===== Subgroup C2d (|C2d| = 2, 2 irreps) =====
def codes_C2d : List ℕ := [27, 78]
def mem_C2d (g : Equiv.Perm (Fin 4)) : Bool := pcode g ∈ codes_C2d
def mul_C2d (i j : Fin 2) : Fin 2 := ⟨match i.val with
  | 0 => match j.val with | 0 => 0 | 1 => 1 | _ => 0
  | 1 => match j.val with | 0 => 1 | 1 => 0 | _ => 0
  | _ => 0, by revert i j; decide⟩
def inv_C2d (i : Fin 2) : Fin 2 := ⟨match i.val with | 0 => 0 | 1 => 1 | _ => 0, by revert i; decide⟩
def d_C2d (k : Fin 2) : ℕ := match k.val with | 0 => 1 | 1 => 1 | _ => 1
def perm_C2d (i : Fin 2) : Equiv.Perm (Fin 4) := match i.val with
  | 0 => mkP 0 1 2 3 | 1 => mkP 1 0 3 2
  | _ => 1
def codeIdx_C2d (c : ℕ) : Option (Fin 2) := match c with
  | 27 => some ⟨0, by decide⟩ | 78 => some ⟨1, by decide⟩
  | _ => none

lemma mem_C2d_iff (g : Equiv.Perm (Fin 4)) :
    mem_C2d g = true ↔ ∃ i : Fin 2, perm_C2d i = g := by
  constructor
  · intro hg
    have hmem : pcode g ∈ codes_C2d := by simpa [mem_C2d] using hg
    simp only [codes_C2d, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h
    · exact ⟨⟨0, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_C2d ⟨0, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨1, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_C2d ⟨1, by decide⟩) = pcode g; rw [h]; decide)⟩
  · rintro ⟨i, rfl⟩; simp only [mem_C2d, decide_eq_true_eq]; fin_cases i <;> decide

def sub_C2d : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {g | mem_C2d g = true}
  one_mem' := by rw [Set.mem_ofPred_eq, mem_C2d_iff]; exact ⟨⟨0, by decide⟩, by ext x; fin_cases x <;> decide⟩
  mul_mem' := by
    intro a b ha hb
    rw [Set.mem_ofPred_eq, mem_C2d_iff] at ha hb ⊢
    obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
    exact ⟨mul_C2d i j, by
      have : pcode (perm_C2d i * perm_C2d j) = pcode (perm_C2d (mul_C2d i j)) := by
        revert i j; decide
      exact perm_eq_of_pcode_eq this.symm⟩
  inv_mem' := by
    intro a ha
    rw [Set.mem_ofPred_eq, mem_C2d_iff] at ha ⊢
    obtain ⟨i, rfl⟩ := ha
    exact ⟨inv_C2d i, by
      have : pcode (perm_C2d i)⁻¹ = pcode (perm_C2d (inv_C2d i)) := by
        revert i; decide
      exact perm_eq_of_pcode_eq this.symm⟩

lemma codeIdx_perm_C2d (i : Fin 2) : codeIdx_C2d (pcode (perm_C2d i)) = some i := by
  fin_cases i <;> decide

noncomputable def equiv_C2d : Fin 2 ≃ sub_C2d :=
  Equiv.ofBijective (fun i => ⟨perm_C2d i, (mem_C2d_iff _).mpr ⟨i, rfl⟩⟩) ⟨
    by
      intro i j h
      have hp := congrArg (fun x => codeIdx_C2d (pcode x.val)) h
      simp only [codeIdx_perm_C2d] at hp
      exact Option.some.inj hp,
    by
      intro ⟨g, hg⟩
      obtain ⟨i, hi⟩ := (mem_C2d_iff g).mp hg
      exact ⟨i, Subtype.ext hi⟩⟩

lemma e_mul_C2d (i j : Fin 2) :
    equiv_C2d (mul_C2d i j) = equiv_C2d i * equiv_C2d j := by
  apply Subtype.ext
  apply perm_eq_of_pcode_eq
  show pcode (perm_C2d (mul_C2d i j)) = pcode (perm_C2d i * perm_C2d j)
  revert i j; decide

lemma e_inv_C2d (i : Fin 2) :
    equiv_C2d (inv_C2d i) = (equiv_C2d i)⁻¹ := by
  apply Subtype.ext
  apply perm_eq_of_pcode_eq
  show pcode (perm_C2d (inv_C2d i)) = pcode (perm_C2d i)⁻¹
  revert i; decide

noncomputable instance : Fintype ↥sub_C2d := Fintype.ofEquiv (Fin 2) equiv_C2d
noncomputable def idx_C2d (g : sub_C2d) : Fin 2 := equiv_C2d.symm g
def chiZ_C2d (k : Fin 2) (j : Fin 2) : ℤ := match k.val with
  | 0 => match j.val with | 0 => (1 : ℤ) | 1 => (1 : ℤ) | _ => 0
  | 1 => match j.val with | 0 => (1 : ℤ) | 1 => (-1 : ℤ) | _ => 0
  | _ => 0
noncomputable def chi_C2d (k : Fin 2) (g : sub_C2d) : ℂ := (chiZ_C2d k (idx_C2d g) : ℂ)


-- ===== Subgroup C3 (|C3| = 3, 3 irreps) =====
def codes_C3 : List ℕ := [27, 99, 135]
def mem_C3 (g : Equiv.Perm (Fin 4)) : Bool := pcode g ∈ codes_C3
def mul_C3 (i j : Fin 3) : Fin 3 := ⟨match i.val with
  | 0 => match j.val with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 0
  | 1 => match j.val with | 0 => 1 | 1 => 2 | 2 => 0 | _ => 0
  | 2 => match j.val with | 0 => 2 | 1 => 0 | 2 => 1 | _ => 0
  | _ => 0, by revert i j; decide⟩
def inv_C3 (i : Fin 3) : Fin 3 := ⟨match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | _ => 0, by revert i; decide⟩
def d_C3 (k : Fin 3) : ℕ := match k.val with | 0 => 1 | 1 => 1 | 2 => 1 | _ => 1
def perm_C3 (i : Fin 3) : Equiv.Perm (Fin 4) := match i.val with
  | 0 => mkP 0 1 2 3 | 1 => mkP 1 2 0 3 | 2 => mkP 2 0 1 3
  | _ => 1
def codeIdx_C3 (c : ℕ) : Option (Fin 3) := match c with
  | 27 => some ⟨0, by decide⟩ | 99 => some ⟨1, by decide⟩ | 135 => some ⟨2, by decide⟩
  | _ => none

lemma mem_C3_iff (g : Equiv.Perm (Fin 4)) :
    mem_C3 g = true ↔ ∃ i : Fin 3, perm_C3 i = g := by
  constructor
  · intro hg
    have hmem : pcode g ∈ codes_C3 := by simpa [mem_C3] using hg
    simp only [codes_C3, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h
    · exact ⟨⟨0, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_C3 ⟨0, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨1, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_C3 ⟨1, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨2, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_C3 ⟨2, by decide⟩) = pcode g; rw [h]; decide)⟩
  · rintro ⟨i, rfl⟩; simp only [mem_C3, decide_eq_true_eq]; fin_cases i <;> decide

def sub_C3 : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {g | mem_C3 g = true}
  one_mem' := by rw [Set.mem_ofPred_eq, mem_C3_iff]; exact ⟨⟨0, by decide⟩, by ext x; fin_cases x <;> decide⟩
  mul_mem' := by
    intro a b ha hb
    rw [Set.mem_ofPred_eq, mem_C3_iff] at ha hb ⊢
    obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
    exact ⟨mul_C3 i j, by
      have : pcode (perm_C3 i * perm_C3 j) = pcode (perm_C3 (mul_C3 i j)) := by
        revert i j; decide
      exact perm_eq_of_pcode_eq this.symm⟩
  inv_mem' := by
    intro a ha
    rw [Set.mem_ofPred_eq, mem_C3_iff] at ha ⊢
    obtain ⟨i, rfl⟩ := ha
    exact ⟨inv_C3 i, by
      have : pcode (perm_C3 i)⁻¹ = pcode (perm_C3 (inv_C3 i)) := by
        revert i; decide
      exact perm_eq_of_pcode_eq this.symm⟩

lemma codeIdx_perm_C3 (i : Fin 3) : codeIdx_C3 (pcode (perm_C3 i)) = some i := by
  fin_cases i <;> decide

noncomputable def equiv_C3 : Fin 3 ≃ sub_C3 :=
  Equiv.ofBijective (fun i => ⟨perm_C3 i, (mem_C3_iff _).mpr ⟨i, rfl⟩⟩) ⟨
    by
      intro i j h
      have hp := congrArg (fun x => codeIdx_C3 (pcode x.val)) h
      simp only [codeIdx_perm_C3] at hp
      exact Option.some.inj hp,
    by
      intro ⟨g, hg⟩
      obtain ⟨i, hi⟩ := (mem_C3_iff g).mp hg
      exact ⟨i, Subtype.ext hi⟩⟩

lemma e_mul_C3 (i j : Fin 3) :
    equiv_C3 (mul_C3 i j) = equiv_C3 i * equiv_C3 j := by
  apply Subtype.ext
  apply perm_eq_of_pcode_eq
  show pcode (perm_C3 (mul_C3 i j)) = pcode (perm_C3 i * perm_C3 j)
  revert i j; decide

lemma e_inv_C3 (i : Fin 3) :
    equiv_C3 (inv_C3 i) = (equiv_C3 i)⁻¹ := by
  apply Subtype.ext
  apply perm_eq_of_pcode_eq
  show pcode (perm_C3 (inv_C3 i)) = pcode (perm_C3 i)⁻¹
  revert i; decide

noncomputable instance : Fintype ↥sub_C3 := Fintype.ofEquiv (Fin 3) equiv_C3
noncomputable def idx_C3 (g : sub_C3) : Fin 3 := equiv_C3.symm g
def chiE_C3 (k : Fin 3) (j : Fin 3) : ℤ × ℤ := match k.val with
  | 0 => match j.val with | 0 => (1, 0) | 1 => (1, 0) | 2 => (1, 0) | _ => (0, 0)
  | 1 => match j.val with | 0 => (1, 0) | 1 => (0, 1) | 2 => (-1, -1) | _ => (0, 0)
  | 2 => match j.val with | 0 => (1, 0) | 1 => (-1, -1) | 2 => (0, 1) | _ => (0, 0)
  | _ => (0, 0)
noncomputable def chi_C3 (k : Fin 3) (g : sub_C3) : ℂ := eCast (chiE_C3 k (idx_C3 g))


-- ===== Subgroup C4 (|C4| = 4, 4 irreps) =====
def codes_C4 : List ℕ := [27, 108, 177, 198]
def mem_C4 (g : Equiv.Perm (Fin 4)) : Bool := pcode g ∈ codes_C4
def mul_C4 (i j : Fin 4) : Fin 4 := ⟨match i.val with
  | 0 => match j.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | _ => 0
  | 1 => match j.val with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0 | _ => 0
  | 2 => match j.val with | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1 | _ => 0
  | 3 => match j.val with | 0 => 3 | 1 => 0 | 2 => 1 | 3 => 2 | _ => 0
  | _ => 0, by revert i j; decide⟩
def inv_C4 (i : Fin 4) : Fin 4 := ⟨match i.val with | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 1 | _ => 0, by revert i; decide⟩
def d_C4 (k : Fin 4) : ℕ := match k.val with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | _ => 1
def perm_C4 (i : Fin 4) : Equiv.Perm (Fin 4) := match i.val with
  | 0 => mkP 0 1 2 3 | 1 => mkP 1 2 3 0 | 2 => mkP 2 3 0 1 | 3 => mkP 3 0 1 2
  | _ => 1
def codeIdx_C4 (c : ℕ) : Option (Fin 4) := match c with
  | 27 => some ⟨0, by decide⟩ | 108 => some ⟨1, by decide⟩ | 177 => some ⟨2, by decide⟩ | 198 => some ⟨3, by decide⟩
  | _ => none

lemma mem_C4_iff (g : Equiv.Perm (Fin 4)) :
    mem_C4 g = true ↔ ∃ i : Fin 4, perm_C4 i = g := by
  constructor
  · intro hg
    have hmem : pcode g ∈ codes_C4 := by simpa [mem_C4] using hg
    simp only [codes_C4, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h
    · exact ⟨⟨0, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_C4 ⟨0, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨1, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_C4 ⟨1, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨2, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_C4 ⟨2, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨3, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_C4 ⟨3, by decide⟩) = pcode g; rw [h]; decide)⟩
  · rintro ⟨i, rfl⟩; simp only [mem_C4, decide_eq_true_eq]; fin_cases i <;> decide

def sub_C4 : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {g | mem_C4 g = true}
  one_mem' := by rw [Set.mem_ofPred_eq, mem_C4_iff]; exact ⟨⟨0, by decide⟩, by ext x; fin_cases x <;> decide⟩
  mul_mem' := by
    intro a b ha hb
    rw [Set.mem_ofPred_eq, mem_C4_iff] at ha hb ⊢
    obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
    exact ⟨mul_C4 i j, by
      have : pcode (perm_C4 i * perm_C4 j) = pcode (perm_C4 (mul_C4 i j)) := by
        revert i j; decide
      exact perm_eq_of_pcode_eq this.symm⟩
  inv_mem' := by
    intro a ha
    rw [Set.mem_ofPred_eq, mem_C4_iff] at ha ⊢
    obtain ⟨i, rfl⟩ := ha
    exact ⟨inv_C4 i, by
      have : pcode (perm_C4 i)⁻¹ = pcode (perm_C4 (inv_C4 i)) := by
        revert i; decide
      exact perm_eq_of_pcode_eq this.symm⟩

lemma codeIdx_perm_C4 (i : Fin 4) : codeIdx_C4 (pcode (perm_C4 i)) = some i := by
  fin_cases i <;> decide

noncomputable def equiv_C4 : Fin 4 ≃ sub_C4 :=
  Equiv.ofBijective (fun i => ⟨perm_C4 i, (mem_C4_iff _).mpr ⟨i, rfl⟩⟩) ⟨
    by
      intro i j h
      have hp := congrArg (fun x => codeIdx_C4 (pcode x.val)) h
      simp only [codeIdx_perm_C4] at hp
      exact Option.some.inj hp,
    by
      intro ⟨g, hg⟩
      obtain ⟨i, hi⟩ := (mem_C4_iff g).mp hg
      exact ⟨i, Subtype.ext hi⟩⟩

lemma e_mul_C4 (i j : Fin 4) :
    equiv_C4 (mul_C4 i j) = equiv_C4 i * equiv_C4 j := by
  apply Subtype.ext
  apply perm_eq_of_pcode_eq
  show pcode (perm_C4 (mul_C4 i j)) = pcode (perm_C4 i * perm_C4 j)
  revert i j; decide

lemma e_inv_C4 (i : Fin 4) :
    equiv_C4 (inv_C4 i) = (equiv_C4 i)⁻¹ := by
  apply Subtype.ext
  apply perm_eq_of_pcode_eq
  show pcode (perm_C4 (inv_C4 i)) = pcode (perm_C4 i)⁻¹
  revert i; decide

noncomputable instance : Fintype ↥sub_C4 := Fintype.ofEquiv (Fin 4) equiv_C4
noncomputable def idx_C4 (g : sub_C4) : Fin 4 := equiv_C4.symm g
def chiG_C4 (k : Fin 4) (j : Fin 4) : ℤ × ℤ := match k.val with
  | 0 => match j.val with | 0 => (1, 0) | 1 => (1, 0) | 2 => (1, 0) | 3 => (1, 0) | _ => (0, 0)
  | 1 => match j.val with | 0 => (1, 0) | 1 => (-1, 0) | 2 => (1, 0) | 3 => (-1, 0) | _ => (0, 0)
  | 2 => match j.val with | 0 => (1, 0) | 1 => (0, 1) | 2 => (-1, 0) | 3 => (0, -1) | _ => (0, 0)
  | 3 => match j.val with | 0 => (1, 0) | 1 => (0, -1) | 2 => (-1, 0) | 3 => (0, 1) | _ => (0, 0)
  | _ => (0, 0)
noncomputable def chi_C4 (k : Fin 4) (g : sub_C4) : ℂ := gCast (chiG_C4 k (idx_C4 g))


-- ===== Subgroup V4n (|V4n| = 4, 4 irreps) =====
def codes_V4n : List ℕ := [27, 78, 177, 228]
def mem_V4n (g : Equiv.Perm (Fin 4)) : Bool := pcode g ∈ codes_V4n
def mul_V4n (i j : Fin 4) : Fin 4 := ⟨match i.val with
  | 0 => match j.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | _ => 0
  | 1 => match j.val with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | _ => 0
  | 2 => match j.val with | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1 | _ => 0
  | 3 => match j.val with | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0 | _ => 0
  | _ => 0, by revert i j; decide⟩
def inv_V4n (i : Fin 4) : Fin 4 := ⟨match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | _ => 0, by revert i; decide⟩
def d_V4n (k : Fin 4) : ℕ := match k.val with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | _ => 1
def perm_V4n (i : Fin 4) : Equiv.Perm (Fin 4) := match i.val with
  | 0 => mkP 0 1 2 3 | 1 => mkP 1 0 3 2 | 2 => mkP 2 3 0 1 | 3 => mkP 3 2 1 0
  | _ => 1
def codeIdx_V4n (c : ℕ) : Option (Fin 4) := match c with
  | 27 => some ⟨0, by decide⟩ | 78 => some ⟨1, by decide⟩ | 177 => some ⟨2, by decide⟩ | 228 => some ⟨3, by decide⟩
  | _ => none

lemma mem_V4n_iff (g : Equiv.Perm (Fin 4)) :
    mem_V4n g = true ↔ ∃ i : Fin 4, perm_V4n i = g := by
  constructor
  · intro hg
    have hmem : pcode g ∈ codes_V4n := by simpa [mem_V4n] using hg
    simp only [codes_V4n, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h
    · exact ⟨⟨0, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_V4n ⟨0, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨1, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_V4n ⟨1, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨2, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_V4n ⟨2, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨3, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_V4n ⟨3, by decide⟩) = pcode g; rw [h]; decide)⟩
  · rintro ⟨i, rfl⟩; simp only [mem_V4n, decide_eq_true_eq]; fin_cases i <;> decide

def sub_V4n : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {g | mem_V4n g = true}
  one_mem' := by rw [Set.mem_ofPred_eq, mem_V4n_iff]; exact ⟨⟨0, by decide⟩, by ext x; fin_cases x <;> decide⟩
  mul_mem' := by
    intro a b ha hb
    rw [Set.mem_ofPred_eq, mem_V4n_iff] at ha hb ⊢
    obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
    exact ⟨mul_V4n i j, by
      have : pcode (perm_V4n i * perm_V4n j) = pcode (perm_V4n (mul_V4n i j)) := by
        revert i j; decide
      exact perm_eq_of_pcode_eq this.symm⟩
  inv_mem' := by
    intro a ha
    rw [Set.mem_ofPred_eq, mem_V4n_iff] at ha ⊢
    obtain ⟨i, rfl⟩ := ha
    exact ⟨inv_V4n i, by
      have : pcode (perm_V4n i)⁻¹ = pcode (perm_V4n (inv_V4n i)) := by
        revert i; decide
      exact perm_eq_of_pcode_eq this.symm⟩

lemma codeIdx_perm_V4n (i : Fin 4) : codeIdx_V4n (pcode (perm_V4n i)) = some i := by
  fin_cases i <;> decide

noncomputable def equiv_V4n : Fin 4 ≃ sub_V4n :=
  Equiv.ofBijective (fun i => ⟨perm_V4n i, (mem_V4n_iff _).mpr ⟨i, rfl⟩⟩) ⟨
    by
      intro i j h
      have hp := congrArg (fun x => codeIdx_V4n (pcode x.val)) h
      simp only [codeIdx_perm_V4n] at hp
      exact Option.some.inj hp,
    by
      intro ⟨g, hg⟩
      obtain ⟨i, hi⟩ := (mem_V4n_iff g).mp hg
      exact ⟨i, Subtype.ext hi⟩⟩

lemma e_mul_V4n (i j : Fin 4) :
    equiv_V4n (mul_V4n i j) = equiv_V4n i * equiv_V4n j := by
  apply Subtype.ext
  apply perm_eq_of_pcode_eq
  show pcode (perm_V4n (mul_V4n i j)) = pcode (perm_V4n i * perm_V4n j)
  revert i j; decide

lemma e_inv_V4n (i : Fin 4) :
    equiv_V4n (inv_V4n i) = (equiv_V4n i)⁻¹ := by
  apply Subtype.ext
  apply perm_eq_of_pcode_eq
  show pcode (perm_V4n (inv_V4n i)) = pcode (perm_V4n i)⁻¹
  revert i; decide

noncomputable instance : Fintype ↥sub_V4n := Fintype.ofEquiv (Fin 4) equiv_V4n
noncomputable def idx_V4n (g : sub_V4n) : Fin 4 := equiv_V4n.symm g
def chiZ_V4n (k : Fin 4) (j : Fin 4) : ℤ := match k.val with
  | 0 => match j.val with | 0 => (1 : ℤ) | 1 => (1 : ℤ) | 2 => (1 : ℤ) | 3 => (1 : ℤ) | _ => 0
  | 1 => match j.val with | 0 => (1 : ℤ) | 1 => (1 : ℤ) | 2 => (-1 : ℤ) | 3 => (-1 : ℤ) | _ => 0
  | 2 => match j.val with | 0 => (1 : ℤ) | 1 => (-1 : ℤ) | 2 => (1 : ℤ) | 3 => (-1 : ℤ) | _ => 0
  | 3 => match j.val with | 0 => (1 : ℤ) | 1 => (-1 : ℤ) | 2 => (-1 : ℤ) | 3 => (1 : ℤ) | _ => 0
  | _ => 0
noncomputable def chi_V4n (k : Fin 4) (g : sub_V4n) : ℂ := (chiZ_V4n k (idx_V4n g) : ℂ)


-- ===== Subgroup V4d (|V4d| = 4, 4 irreps) =====
def codes_V4d : List ℕ := [27, 30, 75, 78]
def mem_V4d (g : Equiv.Perm (Fin 4)) : Bool := pcode g ∈ codes_V4d
def mul_V4d (i j : Fin 4) : Fin 4 := ⟨match i.val with
  | 0 => match j.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | _ => 0
  | 1 => match j.val with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | _ => 0
  | 2 => match j.val with | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1 | _ => 0
  | 3 => match j.val with | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0 | _ => 0
  | _ => 0, by revert i j; decide⟩
def inv_V4d (i : Fin 4) : Fin 4 := ⟨match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | _ => 0, by revert i; decide⟩
def d_V4d (k : Fin 4) : ℕ := match k.val with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | _ => 1
def perm_V4d (i : Fin 4) : Equiv.Perm (Fin 4) := match i.val with
  | 0 => mkP 0 1 2 3 | 1 => mkP 0 1 3 2 | 2 => mkP 1 0 2 3 | 3 => mkP 1 0 3 2
  | _ => 1
def codeIdx_V4d (c : ℕ) : Option (Fin 4) := match c with
  | 27 => some ⟨0, by decide⟩ | 30 => some ⟨1, by decide⟩ | 75 => some ⟨2, by decide⟩ | 78 => some ⟨3, by decide⟩
  | _ => none

lemma mem_V4d_iff (g : Equiv.Perm (Fin 4)) :
    mem_V4d g = true ↔ ∃ i : Fin 4, perm_V4d i = g := by
  constructor
  · intro hg
    have hmem : pcode g ∈ codes_V4d := by simpa [mem_V4d] using hg
    simp only [codes_V4d, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h
    · exact ⟨⟨0, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_V4d ⟨0, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨1, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_V4d ⟨1, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨2, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_V4d ⟨2, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨3, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_V4d ⟨3, by decide⟩) = pcode g; rw [h]; decide)⟩
  · rintro ⟨i, rfl⟩; simp only [mem_V4d, decide_eq_true_eq]; fin_cases i <;> decide

def sub_V4d : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {g | mem_V4d g = true}
  one_mem' := by rw [Set.mem_ofPred_eq, mem_V4d_iff]; exact ⟨⟨0, by decide⟩, by ext x; fin_cases x <;> decide⟩
  mul_mem' := by
    intro a b ha hb
    rw [Set.mem_ofPred_eq, mem_V4d_iff] at ha hb ⊢
    obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
    exact ⟨mul_V4d i j, by
      have : pcode (perm_V4d i * perm_V4d j) = pcode (perm_V4d (mul_V4d i j)) := by
        revert i j; decide
      exact perm_eq_of_pcode_eq this.symm⟩
  inv_mem' := by
    intro a ha
    rw [Set.mem_ofPred_eq, mem_V4d_iff] at ha ⊢
    obtain ⟨i, rfl⟩ := ha
    exact ⟨inv_V4d i, by
      have : pcode (perm_V4d i)⁻¹ = pcode (perm_V4d (inv_V4d i)) := by
        revert i; decide
      exact perm_eq_of_pcode_eq this.symm⟩

lemma codeIdx_perm_V4d (i : Fin 4) : codeIdx_V4d (pcode (perm_V4d i)) = some i := by
  fin_cases i <;> decide

noncomputable def equiv_V4d : Fin 4 ≃ sub_V4d :=
  Equiv.ofBijective (fun i => ⟨perm_V4d i, (mem_V4d_iff _).mpr ⟨i, rfl⟩⟩) ⟨
    by
      intro i j h
      have hp := congrArg (fun x => codeIdx_V4d (pcode x.val)) h
      simp only [codeIdx_perm_V4d] at hp
      exact Option.some.inj hp,
    by
      intro ⟨g, hg⟩
      obtain ⟨i, hi⟩ := (mem_V4d_iff g).mp hg
      exact ⟨i, Subtype.ext hi⟩⟩

lemma e_mul_V4d (i j : Fin 4) :
    equiv_V4d (mul_V4d i j) = equiv_V4d i * equiv_V4d j := by
  apply Subtype.ext
  apply perm_eq_of_pcode_eq
  show pcode (perm_V4d (mul_V4d i j)) = pcode (perm_V4d i * perm_V4d j)
  revert i j; decide

lemma e_inv_V4d (i : Fin 4) :
    equiv_V4d (inv_V4d i) = (equiv_V4d i)⁻¹ := by
  apply Subtype.ext
  apply perm_eq_of_pcode_eq
  show pcode (perm_V4d (inv_V4d i)) = pcode (perm_V4d i)⁻¹
  revert i; decide

noncomputable instance : Fintype ↥sub_V4d := Fintype.ofEquiv (Fin 4) equiv_V4d
noncomputable def idx_V4d (g : sub_V4d) : Fin 4 := equiv_V4d.symm g
def chiZ_V4d (k : Fin 4) (j : Fin 4) : ℤ := match k.val with
  | 0 => match j.val with | 0 => (1 : ℤ) | 1 => (1 : ℤ) | 2 => (1 : ℤ) | 3 => (1 : ℤ) | _ => 0
  | 1 => match j.val with | 0 => (1 : ℤ) | 1 => (-1 : ℤ) | 2 => (1 : ℤ) | 3 => (-1 : ℤ) | _ => 0
  | 2 => match j.val with | 0 => (1 : ℤ) | 1 => (1 : ℤ) | 2 => (-1 : ℤ) | 3 => (-1 : ℤ) | _ => 0
  | 3 => match j.val with | 0 => (1 : ℤ) | 1 => (-1 : ℤ) | 2 => (-1 : ℤ) | 3 => (1 : ℤ) | _ => 0
  | _ => 0
noncomputable def chi_V4d (k : Fin 4) (g : sub_V4d) : ℂ := (chiZ_V4d k (idx_V4d g) : ℂ)


-- ===== Subgroup S3 (|S3| = 6, 3 irreps) =====
def codes_S3 : List ℕ := [27, 39, 75, 99, 135, 147]
def mem_S3 (g : Equiv.Perm (Fin 4)) : Bool := pcode g ∈ codes_S3
def mul_S3 (i j : Fin 6) : Fin 6 := ⟨match i.val with
  | 0 => match j.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | _ => 0
  | 1 => match j.val with | 0 => 1 | 1 => 0 | 2 => 4 | 3 => 5 | 4 => 2 | 5 => 3 | _ => 0
  | 2 => match j.val with | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1 | 4 => 5 | 5 => 4 | _ => 0
  | 3 => match j.val with | 0 => 3 | 1 => 2 | 2 => 5 | 3 => 4 | 4 => 0 | 5 => 1 | _ => 0
  | 4 => match j.val with | 0 => 4 | 1 => 5 | 2 => 1 | 3 => 0 | 4 => 3 | 5 => 2 | _ => 0
  | 5 => match j.val with | 0 => 5 | 1 => 4 | 2 => 3 | 3 => 2 | 4 => 1 | 5 => 0 | _ => 0
  | _ => 0, by revert i j; decide⟩
def inv_S3 (i : Fin 6) : Fin 6 := ⟨match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 3 | 5 => 5 | _ => 0, by revert i; decide⟩
def d_S3 (k : Fin 3) : ℕ := match k.val with | 0 => 1 | 1 => 1 | 2 => 2 | _ => 1
def perm_S3 (i : Fin 6) : Equiv.Perm (Fin 4) := match i.val with
  | 0 => mkP 0 1 2 3 | 1 => mkP 0 2 1 3 | 2 => mkP 1 0 2 3 | 3 => mkP 1 2 0 3 | 4 => mkP 2 0 1 3 | 5 => mkP 2 1 0 3
  | _ => 1
def codeIdx_S3 (c : ℕ) : Option (Fin 6) := match c with
  | 27 => some ⟨0, by decide⟩ | 39 => some ⟨1, by decide⟩ | 75 => some ⟨2, by decide⟩ | 99 => some ⟨3, by decide⟩ | 135 => some ⟨4, by decide⟩ | 147 => some ⟨5, by decide⟩
  | _ => none

lemma mem_S3_iff (g : Equiv.Perm (Fin 4)) :
    mem_S3 g = true ↔ ∃ i : Fin 6, perm_S3 i = g := by
  constructor
  · intro hg
    have hmem : pcode g ∈ codes_S3 := by simpa [mem_S3] using hg
    simp only [codes_S3, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h | h
    · exact ⟨⟨0, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_S3 ⟨0, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨1, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_S3 ⟨1, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨2, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_S3 ⟨2, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨3, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_S3 ⟨3, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨4, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_S3 ⟨4, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨5, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_S3 ⟨5, by decide⟩) = pcode g; rw [h]; decide)⟩
  · rintro ⟨i, rfl⟩; simp only [mem_S3, decide_eq_true_eq]; fin_cases i <;> decide

def sub_S3 : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {g | mem_S3 g = true}
  one_mem' := by rw [Set.mem_ofPred_eq, mem_S3_iff]; exact ⟨⟨0, by decide⟩, by ext x; fin_cases x <;> decide⟩
  mul_mem' := by
    intro a b ha hb
    rw [Set.mem_ofPred_eq, mem_S3_iff] at ha hb ⊢
    obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
    exact ⟨mul_S3 i j, by
      have : pcode (perm_S3 i * perm_S3 j) = pcode (perm_S3 (mul_S3 i j)) := by
        revert i j; decide
      exact perm_eq_of_pcode_eq this.symm⟩
  inv_mem' := by
    intro a ha
    rw [Set.mem_ofPred_eq, mem_S3_iff] at ha ⊢
    obtain ⟨i, rfl⟩ := ha
    exact ⟨inv_S3 i, by
      have : pcode (perm_S3 i)⁻¹ = pcode (perm_S3 (inv_S3 i)) := by
        revert i; decide
      exact perm_eq_of_pcode_eq this.symm⟩

lemma codeIdx_perm_S3 (i : Fin 6) : codeIdx_S3 (pcode (perm_S3 i)) = some i := by
  fin_cases i <;> decide

noncomputable def equiv_S3 : Fin 6 ≃ sub_S3 :=
  Equiv.ofBijective (fun i => ⟨perm_S3 i, (mem_S3_iff _).mpr ⟨i, rfl⟩⟩) ⟨
    by
      intro i j h
      have hp := congrArg (fun x => codeIdx_S3 (pcode x.val)) h
      simp only [codeIdx_perm_S3] at hp
      exact Option.some.inj hp,
    by
      intro ⟨g, hg⟩
      obtain ⟨i, hi⟩ := (mem_S3_iff g).mp hg
      exact ⟨i, Subtype.ext hi⟩⟩

lemma e_mul_S3 (i j : Fin 6) :
    equiv_S3 (mul_S3 i j) = equiv_S3 i * equiv_S3 j := by
  apply Subtype.ext
  apply perm_eq_of_pcode_eq
  show pcode (perm_S3 (mul_S3 i j)) = pcode (perm_S3 i * perm_S3 j)
  revert i j; decide

lemma e_inv_S3 (i : Fin 6) :
    equiv_S3 (inv_S3 i) = (equiv_S3 i)⁻¹ := by
  apply Subtype.ext
  apply perm_eq_of_pcode_eq
  show pcode (perm_S3 (inv_S3 i)) = pcode (perm_S3 i)⁻¹
  revert i; decide

noncomputable instance : Fintype ↥sub_S3 := Fintype.ofEquiv (Fin 6) equiv_S3
noncomputable def idx_S3 (g : sub_S3) : Fin 6 := equiv_S3.symm g
def chiZ_S3 (k : Fin 3) (j : Fin 6) : ℤ := match k.val with
  | 0 => match j.val with | 0 => (1 : ℤ) | 1 => (1 : ℤ) | 2 => (1 : ℤ) | 3 => (1 : ℤ) | 4 => (1 : ℤ) | 5 => (1 : ℤ) | _ => 0
  | 1 => match j.val with | 0 => (1 : ℤ) | 1 => (-1 : ℤ) | 2 => (-1 : ℤ) | 3 => (1 : ℤ) | 4 => (1 : ℤ) | 5 => (-1 : ℤ) | _ => 0
  | 2 => match j.val with | 0 => (2 : ℤ) | 1 => (0 : ℤ) | 2 => (0 : ℤ) | 3 => (-1 : ℤ) | 4 => (-1 : ℤ) | 5 => (0 : ℤ) | _ => 0
  | _ => 0
noncomputable def chi_S3 (k : Fin 3) (g : sub_S3) : ℂ := (chiZ_S3 k (idx_S3 g) : ℂ)


-- ===== Subgroup D8 (|D8| = 8, 5 irreps) =====
def codes_D8 : List ℕ := [27, 57, 78, 108, 147, 177, 198, 228]
def mem_D8 (g : Equiv.Perm (Fin 4)) : Bool := pcode g ∈ codes_D8
def mul_D8 (i j : Fin 8) : Fin 8 := ⟨match i.val with
  | 0 => match j.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 7 | _ => 0
  | 1 => match j.val with | 0 => 1 | 1 => 0 | 2 => 6 | 3 => 7 | 4 => 5 | 5 => 4 | 6 => 2 | 7 => 3 | _ => 0
  | 2 => match j.val with | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1 | 4 => 6 | 5 => 7 | 6 => 4 | 7 => 5 | _ => 0
  | 3 => match j.val with | 0 => 3 | 1 => 2 | 2 => 4 | 3 => 5 | 4 => 7 | 5 => 6 | 6 => 0 | 7 => 1 | _ => 0
  | 4 => match j.val with | 0 => 4 | 1 => 5 | 2 => 3 | 3 => 2 | 4 => 0 | 5 => 1 | 6 => 7 | 7 => 6 | _ => 0
  | 5 => match j.val with | 0 => 5 | 1 => 4 | 2 => 7 | 3 => 6 | 4 => 1 | 5 => 0 | 6 => 3 | 7 => 2 | _ => 0
  | 6 => match j.val with | 0 => 6 | 1 => 7 | 2 => 1 | 3 => 0 | 4 => 2 | 5 => 3 | 6 => 5 | 7 => 4 | _ => 0
  | 7 => match j.val with | 0 => 7 | 1 => 6 | 2 => 5 | 3 => 4 | 4 => 3 | 5 => 2 | 6 => 1 | 7 => 0 | _ => 0
  | _ => 0, by revert i j; decide⟩
def inv_D8 (i : Fin 8) : Fin 8 := ⟨match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 6 | 4 => 4 | 5 => 5 | 6 => 3 | 7 => 7 | _ => 0, by revert i; decide⟩
def d_D8 (k : Fin 5) : ℕ := match k.val with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 2 | _ => 1
def perm_D8 (i : Fin 8) : Equiv.Perm (Fin 4) := match i.val with
  | 0 => mkP 0 1 2 3 | 1 => mkP 0 3 2 1 | 2 => mkP 1 0 3 2 | 3 => mkP 1 2 3 0 | 4 => mkP 2 1 0 3 | 5 => mkP 2 3 0 1 | 6 => mkP 3 0 1 2 | 7 => mkP 3 2 1 0
  | _ => 1
def codeIdx_D8 (c : ℕ) : Option (Fin 8) := match c with
  | 27 => some ⟨0, by decide⟩ | 57 => some ⟨1, by decide⟩ | 78 => some ⟨2, by decide⟩ | 108 => some ⟨3, by decide⟩ | 147 => some ⟨4, by decide⟩ | 177 => some ⟨5, by decide⟩ | 198 => some ⟨6, by decide⟩ | 228 => some ⟨7, by decide⟩
  | _ => none

lemma mem_D8_iff (g : Equiv.Perm (Fin 4)) :
    mem_D8 g = true ↔ ∃ i : Fin 8, perm_D8 i = g := by
  constructor
  · intro hg
    have hmem : pcode g ∈ codes_D8 := by simpa [mem_D8] using hg
    simp only [codes_D8, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h | h | h | h
    · exact ⟨⟨0, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_D8 ⟨0, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨1, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_D8 ⟨1, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨2, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_D8 ⟨2, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨3, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_D8 ⟨3, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨4, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_D8 ⟨4, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨5, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_D8 ⟨5, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨6, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_D8 ⟨6, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨7, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_D8 ⟨7, by decide⟩) = pcode g; rw [h]; decide)⟩
  · rintro ⟨i, rfl⟩; simp only [mem_D8, decide_eq_true_eq]; fin_cases i <;> decide

def sub_D8 : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {g | mem_D8 g = true}
  one_mem' := by rw [Set.mem_ofPred_eq, mem_D8_iff]; exact ⟨⟨0, by decide⟩, by ext x; fin_cases x <;> decide⟩
  mul_mem' := by
    intro a b ha hb
    rw [Set.mem_ofPred_eq, mem_D8_iff] at ha hb ⊢
    obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
    exact ⟨mul_D8 i j, by
      have : pcode (perm_D8 i * perm_D8 j) = pcode (perm_D8 (mul_D8 i j)) := by
        revert i j; decide
      exact perm_eq_of_pcode_eq this.symm⟩
  inv_mem' := by
    intro a ha
    rw [Set.mem_ofPred_eq, mem_D8_iff] at ha ⊢
    obtain ⟨i, rfl⟩ := ha
    exact ⟨inv_D8 i, by
      have : pcode (perm_D8 i)⁻¹ = pcode (perm_D8 (inv_D8 i)) := by
        revert i; decide
      exact perm_eq_of_pcode_eq this.symm⟩

lemma codeIdx_perm_D8 (i : Fin 8) : codeIdx_D8 (pcode (perm_D8 i)) = some i := by
  fin_cases i <;> decide

noncomputable def equiv_D8 : Fin 8 ≃ sub_D8 :=
  Equiv.ofBijective (fun i => ⟨perm_D8 i, (mem_D8_iff _).mpr ⟨i, rfl⟩⟩) ⟨
    by
      intro i j h
      have hp := congrArg (fun x => codeIdx_D8 (pcode x.val)) h
      simp only [codeIdx_perm_D8] at hp
      exact Option.some.inj hp,
    by
      intro ⟨g, hg⟩
      obtain ⟨i, hi⟩ := (mem_D8_iff g).mp hg
      exact ⟨i, Subtype.ext hi⟩⟩

lemma e_mul_D8 (i j : Fin 8) :
    equiv_D8 (mul_D8 i j) = equiv_D8 i * equiv_D8 j := by
  apply Subtype.ext
  apply perm_eq_of_pcode_eq
  show pcode (perm_D8 (mul_D8 i j)) = pcode (perm_D8 i * perm_D8 j)
  revert i j; decide

lemma e_inv_D8 (i : Fin 8) :
    equiv_D8 (inv_D8 i) = (equiv_D8 i)⁻¹ := by
  apply Subtype.ext
  apply perm_eq_of_pcode_eq
  show pcode (perm_D8 (inv_D8 i)) = pcode (perm_D8 i)⁻¹
  revert i; decide

noncomputable instance : Fintype ↥sub_D8 := Fintype.ofEquiv (Fin 8) equiv_D8
noncomputable def idx_D8 (g : sub_D8) : Fin 8 := equiv_D8.symm g
def chiZ_D8 (k : Fin 5) (j : Fin 8) : ℤ := match k.val with
  | 0 => match j.val with | 0 => (1 : ℤ) | 1 => (1 : ℤ) | 2 => (1 : ℤ) | 3 => (1 : ℤ) | 4 => (1 : ℤ) | 5 => (1 : ℤ) | 6 => (1 : ℤ) | 7 => (1 : ℤ) | _ => 0
  | 1 => match j.val with | 0 => (1 : ℤ) | 1 => (-1 : ℤ) | 2 => (-1 : ℤ) | 3 => (1 : ℤ) | 4 => (-1 : ℤ) | 5 => (1 : ℤ) | 6 => (1 : ℤ) | 7 => (-1 : ℤ) | _ => 0
  | 2 => match j.val with | 0 => (1 : ℤ) | 1 => (1 : ℤ) | 2 => (-1 : ℤ) | 3 => (-1 : ℤ) | 4 => (1 : ℤ) | 5 => (1 : ℤ) | 6 => (-1 : ℤ) | 7 => (-1 : ℤ) | _ => 0
  | 3 => match j.val with | 0 => (1 : ℤ) | 1 => (-1 : ℤ) | 2 => (1 : ℤ) | 3 => (-1 : ℤ) | 4 => (-1 : ℤ) | 5 => (1 : ℤ) | 6 => (-1 : ℤ) | 7 => (1 : ℤ) | _ => 0
  | 4 => match j.val with | 0 => (2 : ℤ) | 1 => (0 : ℤ) | 2 => (0 : ℤ) | 3 => (0 : ℤ) | 4 => (0 : ℤ) | 5 => (-2 : ℤ) | 6 => (0 : ℤ) | 7 => (0 : ℤ) | _ => 0
  | _ => 0
noncomputable def chi_D8 (k : Fin 5) (g : sub_D8) : ℂ := (chiZ_D8 k (idx_D8 g) : ℂ)


-- ===== Subgroup A4 (|A4| = 12, 4 irreps) =====
def codes_A4 : List ℕ := [27, 45, 54, 78, 99, 120, 135, 156, 177, 201, 210, 228]
def mem_A4 (g : Equiv.Perm (Fin 4)) : Bool := pcode g ∈ codes_A4
def mul_A4 (i j : Fin 12) : Fin 12 := ⟨match i.val with
  | 0 => match j.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 7 | 8 => 8 | 9 => 9 | 10 => 10 | 11 => 11 | _ => 0
  | 1 => match j.val with | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 6 | 4 => 8 | 5 => 7 | 6 => 9 | 7 => 11 | 8 => 10 | 9 => 3 | 10 => 4 | 11 => 5 | _ => 0
  | 2 => match j.val with | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 9 | 4 => 10 | 5 => 11 | 6 => 3 | 7 => 5 | 8 => 4 | 9 => 6 | 10 => 8 | 11 => 7 | _ => 0
  | 3 => match j.val with | 0 => 3 | 1 => 5 | 2 => 4 | 3 => 0 | 4 => 2 | 5 => 1 | 6 => 10 | 7 => 9 | 8 => 11 | 9 => 7 | 10 => 6 | 11 => 8 | _ => 0
  | 4 => match j.val with | 0 => 4 | 1 => 3 | 2 => 5 | 3 => 7 | 4 => 6 | 5 => 8 | 6 => 0 | 7 => 1 | 8 => 2 | 9 => 10 | 10 => 11 | 11 => 9 | _ => 0
  | 5 => match j.val with | 0 => 5 | 1 => 4 | 2 => 3 | 3 => 10 | 4 => 11 | 5 => 9 | 6 => 7 | 7 => 8 | 8 => 6 | 9 => 0 | 10 => 2 | 11 => 1 | _ => 0
  | 6 => match j.val with | 0 => 6 | 1 => 7 | 2 => 8 | 3 => 1 | 4 => 0 | 5 => 2 | 6 => 4 | 7 => 3 | 8 => 5 | 9 => 11 | 10 => 9 | 11 => 10 | _ => 0
  | 7 => match j.val with | 0 => 7 | 1 => 8 | 2 => 6 | 3 => 4 | 4 => 5 | 5 => 3 | 6 => 11 | 7 => 10 | 8 => 9 | 9 => 1 | 10 => 0 | 11 => 2 | _ => 0
  | 8 => match j.val with | 0 => 8 | 1 => 6 | 2 => 7 | 3 => 11 | 4 => 9 | 5 => 10 | 6 => 1 | 7 => 2 | 8 => 0 | 9 => 4 | 10 => 5 | 11 => 3 | _ => 0
  | 9 => match j.val with | 0 => 9 | 1 => 11 | 2 => 10 | 3 => 2 | 4 => 1 | 5 => 0 | 6 => 8 | 7 => 6 | 8 => 7 | 9 => 5 | 10 => 3 | 11 => 4 | _ => 0
  | 10 => match j.val with | 0 => 10 | 1 => 9 | 2 => 11 | 3 => 5 | 4 => 3 | 5 => 4 | 6 => 2 | 7 => 0 | 8 => 1 | 9 => 8 | 10 => 7 | 11 => 6 | _ => 0
  | 11 => match j.val with | 0 => 11 | 1 => 10 | 2 => 9 | 3 => 8 | 4 => 7 | 5 => 6 | 6 => 5 | 7 => 4 | 8 => 3 | 9 => 2 | 10 => 1 | 11 => 0 | _ => 0
  | _ => 0, by revert i j; decide⟩
def inv_A4 (i : Fin 12) : Fin 12 := ⟨match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 6 | 5 => 9 | 6 => 4 | 7 => 10 | 8 => 8 | 9 => 5 | 10 => 7 | 11 => 11 | _ => 0, by revert i; decide⟩
def d_A4 (k : Fin 4) : ℕ := match k.val with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 3 | _ => 1
def perm_A4 (i : Fin 12) : Equiv.Perm (Fin 4) := match i.val with
  | 0 => mkP 0 1 2 3 | 1 => mkP 0 2 3 1 | 2 => mkP 0 3 1 2 | 3 => mkP 1 0 3 2 | 4 => mkP 1 2 0 3 | 5 => mkP 1 3 2 0 | 6 => mkP 2 0 1 3 | 7 => mkP 2 1 3 0 | 8 => mkP 2 3 0 1 | 9 => mkP 3 0 2 1 | 10 => mkP 3 1 0 2 | 11 => mkP 3 2 1 0
  | _ => 1
def codeIdx_A4 (c : ℕ) : Option (Fin 12) := match c with
  | 27 => some ⟨0, by decide⟩ | 45 => some ⟨1, by decide⟩ | 54 => some ⟨2, by decide⟩ | 78 => some ⟨3, by decide⟩ | 99 => some ⟨4, by decide⟩ | 120 => some ⟨5, by decide⟩ | 135 => some ⟨6, by decide⟩ | 156 => some ⟨7, by decide⟩ | 177 => some ⟨8, by decide⟩ | 201 => some ⟨9, by decide⟩ | 210 => some ⟨10, by decide⟩ | 228 => some ⟨11, by decide⟩
  | _ => none

lemma mem_A4_iff (g : Equiv.Perm (Fin 4)) :
    mem_A4 g = true ↔ ∃ i : Fin 12, perm_A4 i = g := by
  constructor
  · intro hg
    have hmem : pcode g ∈ codes_A4 := by simpa [mem_A4] using hg
    simp only [codes_A4, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h
    · exact ⟨⟨0, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_A4 ⟨0, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨1, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_A4 ⟨1, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨2, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_A4 ⟨2, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨3, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_A4 ⟨3, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨4, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_A4 ⟨4, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨5, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_A4 ⟨5, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨6, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_A4 ⟨6, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨7, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_A4 ⟨7, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨8, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_A4 ⟨8, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨9, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_A4 ⟨9, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨10, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_A4 ⟨10, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨11, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_A4 ⟨11, by decide⟩) = pcode g; rw [h]; decide)⟩
  · rintro ⟨i, rfl⟩; simp only [mem_A4, decide_eq_true_eq]; fin_cases i <;> decide

def sub_A4 : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {g | mem_A4 g = true}
  one_mem' := by rw [Set.mem_ofPred_eq, mem_A4_iff]; exact ⟨⟨0, by decide⟩, by ext x; fin_cases x <;> decide⟩
  mul_mem' := by
    intro a b ha hb
    rw [Set.mem_ofPred_eq, mem_A4_iff] at ha hb ⊢
    obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
    exact ⟨mul_A4 i j, by
      have : pcode (perm_A4 i * perm_A4 j) = pcode (perm_A4 (mul_A4 i j)) := by
        revert i j; decide
      exact perm_eq_of_pcode_eq this.symm⟩
  inv_mem' := by
    intro a ha
    rw [Set.mem_ofPred_eq, mem_A4_iff] at ha ⊢
    obtain ⟨i, rfl⟩ := ha
    exact ⟨inv_A4 i, by
      have : pcode (perm_A4 i)⁻¹ = pcode (perm_A4 (inv_A4 i)) := by
        revert i; decide
      exact perm_eq_of_pcode_eq this.symm⟩

lemma codeIdx_perm_A4 (i : Fin 12) : codeIdx_A4 (pcode (perm_A4 i)) = some i := by
  fin_cases i <;> decide

noncomputable def equiv_A4 : Fin 12 ≃ sub_A4 :=
  Equiv.ofBijective (fun i => ⟨perm_A4 i, (mem_A4_iff _).mpr ⟨i, rfl⟩⟩) ⟨
    by
      intro i j h
      have hp := congrArg (fun x => codeIdx_A4 (pcode x.val)) h
      simp only [codeIdx_perm_A4] at hp
      exact Option.some.inj hp,
    by
      intro ⟨g, hg⟩
      obtain ⟨i, hi⟩ := (mem_A4_iff g).mp hg
      exact ⟨i, Subtype.ext hi⟩⟩

lemma e_mul_A4 (i j : Fin 12) :
    equiv_A4 (mul_A4 i j) = equiv_A4 i * equiv_A4 j := by
  apply Subtype.ext
  apply perm_eq_of_pcode_eq
  show pcode (perm_A4 (mul_A4 i j)) = pcode (perm_A4 i * perm_A4 j)
  revert i j; decide

lemma e_inv_A4 (i : Fin 12) :
    equiv_A4 (inv_A4 i) = (equiv_A4 i)⁻¹ := by
  apply Subtype.ext
  apply perm_eq_of_pcode_eq
  show pcode (perm_A4 (inv_A4 i)) = pcode (perm_A4 i)⁻¹
  revert i; decide

noncomputable instance : Fintype ↥sub_A4 := Fintype.ofEquiv (Fin 12) equiv_A4
noncomputable def idx_A4 (g : sub_A4) : Fin 12 := equiv_A4.symm g
def chiE_A4 (k : Fin 4) (j : Fin 12) : ℤ × ℤ := match k.val with
  | 0 => match j.val with | 0 => (1, 0) | 1 => (1, 0) | 2 => (1, 0) | 3 => (1, 0) | 4 => (1, 0) | 5 => (1, 0) | 6 => (1, 0) | 7 => (1, 0) | 8 => (1, 0) | 9 => (1, 0) | 10 => (1, 0) | 11 => (1, 0) | _ => (0, 0)
  | 1 => match j.val with | 0 => (1, 0) | 1 => (-1, -1) | 2 => (0, 1) | 3 => (1, 0) | 4 => (0, 1) | 5 => (-1, -1) | 6 => (-1, -1) | 7 => (0, 1) | 8 => (1, 0) | 9 => (0, 1) | 10 => (-1, -1) | 11 => (1, 0) | _ => (0, 0)
  | 2 => match j.val with | 0 => (1, 0) | 1 => (0, 1) | 2 => (-1, -1) | 3 => (1, 0) | 4 => (-1, -1) | 5 => (0, 1) | 6 => (0, 1) | 7 => (-1, -1) | 8 => (1, 0) | 9 => (-1, -1) | 10 => (0, 1) | 11 => (1, 0) | _ => (0, 0)
  | 3 => match j.val with | 0 => (3, 0) | 1 => (0, 0) | 2 => (0, 0) | 3 => (-1, 0) | 4 => (0, 0) | 5 => (0, 0) | 6 => (0, 0) | 7 => (0, 0) | 8 => (-1, 0) | 9 => (0, 0) | 10 => (0, 0) | 11 => (-1, 0) | _ => (0, 0)
  | _ => (0, 0)
noncomputable def chi_A4 (k : Fin 4) (g : sub_A4) : ℂ := eCast (chiE_A4 k (idx_A4 g))


-- ===== Subgroup S4 (|S4| = 24, 5 irreps) =====
def codes_S4 : List ℕ := [27, 30, 39, 45, 54, 57, 75, 78, 99, 108, 114, 120, 135, 141, 147, 156, 177, 180, 198, 201, 210, 216, 225, 228]
def mem_S4 (g : Equiv.Perm (Fin 4)) : Bool := pcode g ∈ codes_S4
def mul_S4 (i j : Fin 24) : Fin 24 := ⟨match i.val with
  | 0 => match j.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 7 | 8 => 8 | 9 => 9 | 10 => 10 | 11 => 11 | 12 => 12 | 13 => 13 | 14 => 14 | 15 => 15 | 16 => 16 | 17 => 17 | 18 => 18 | 19 => 19 | 20 => 20 | 21 => 21 | 22 => 22 | 23 => 23 | _ => 0
  | 1 => match j.val with | 0 => 1 | 1 => 0 | 2 => 4 | 3 => 5 | 4 => 2 | 5 => 3 | 6 => 7 | 7 => 6 | 8 => 10 | 9 => 11 | 10 => 8 | 11 => 9 | 12 => 18 | 13 => 19 | 14 => 20 | 15 => 21 | 16 => 22 | 17 => 23 | 18 => 12 | 19 => 13 | 20 => 14 | 21 => 15 | 22 => 16 | 23 => 17 | _ => 0
  | 2 => match j.val with | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1 | 4 => 5 | 5 => 4 | 6 => 12 | 7 => 13 | 8 => 14 | 9 => 15 | 10 => 16 | 11 => 17 | 12 => 6 | 13 => 7 | 14 => 8 | 15 => 9 | 16 => 10 | 17 => 11 | 18 => 19 | 19 => 18 | 20 => 22 | 21 => 23 | 22 => 20 | 23 => 21 | _ => 0
  | 3 => match j.val with | 0 => 3 | 1 => 2 | 2 => 5 | 3 => 4 | 4 => 0 | 5 => 1 | 6 => 13 | 7 => 12 | 8 => 16 | 9 => 17 | 10 => 14 | 11 => 15 | 12 => 19 | 13 => 18 | 14 => 22 | 15 => 23 | 16 => 20 | 17 => 21 | 18 => 6 | 19 => 7 | 20 => 8 | 21 => 9 | 22 => 10 | 23 => 11 | _ => 0
  | 4 => match j.val with | 0 => 4 | 1 => 5 | 2 => 1 | 3 => 0 | 4 => 3 | 5 => 2 | 6 => 18 | 7 => 19 | 8 => 20 | 9 => 21 | 10 => 22 | 11 => 23 | 12 => 7 | 13 => 6 | 14 => 10 | 15 => 11 | 16 => 8 | 17 => 9 | 18 => 13 | 19 => 12 | 20 => 16 | 21 => 17 | 22 => 14 | 23 => 15 | _ => 0
  | 5 => match j.val with | 0 => 5 | 1 => 4 | 2 => 3 | 3 => 2 | 4 => 1 | 5 => 0 | 6 => 19 | 7 => 18 | 8 => 22 | 9 => 23 | 10 => 20 | 11 => 21 | 12 => 13 | 13 => 12 | 14 => 16 | 15 => 17 | 16 => 14 | 17 => 15 | 18 => 7 | 19 => 6 | 20 => 10 | 21 => 11 | 22 => 8 | 23 => 9 | _ => 0
  | 6 => match j.val with | 0 => 6 | 1 => 7 | 2 => 8 | 3 => 9 | 4 => 10 | 5 => 11 | 6 => 0 | 7 => 1 | 8 => 2 | 9 => 3 | 10 => 4 | 11 => 5 | 12 => 14 | 13 => 15 | 14 => 12 | 15 => 13 | 16 => 17 | 17 => 16 | 18 => 20 | 19 => 21 | 20 => 18 | 21 => 19 | 22 => 23 | 23 => 22 | _ => 0
  | 7 => match j.val with | 0 => 7 | 1 => 6 | 2 => 10 | 3 => 11 | 4 => 8 | 5 => 9 | 6 => 1 | 7 => 0 | 8 => 4 | 9 => 5 | 10 => 2 | 11 => 3 | 12 => 20 | 13 => 21 | 14 => 18 | 15 => 19 | 16 => 23 | 17 => 22 | 18 => 14 | 19 => 15 | 20 => 12 | 21 => 13 | 22 => 17 | 23 => 16 | _ => 0
  | 8 => match j.val with | 0 => 8 | 1 => 9 | 2 => 6 | 3 => 7 | 4 => 11 | 5 => 10 | 6 => 14 | 7 => 15 | 8 => 12 | 9 => 13 | 10 => 17 | 11 => 16 | 12 => 0 | 13 => 1 | 14 => 2 | 15 => 3 | 16 => 4 | 17 => 5 | 18 => 21 | 19 => 20 | 20 => 23 | 21 => 22 | 22 => 18 | 23 => 19 | _ => 0
  | 9 => match j.val with | 0 => 9 | 1 => 8 | 2 => 11 | 3 => 10 | 4 => 6 | 5 => 7 | 6 => 15 | 7 => 14 | 8 => 17 | 9 => 16 | 10 => 12 | 11 => 13 | 12 => 21 | 13 => 20 | 14 => 23 | 15 => 22 | 16 => 18 | 17 => 19 | 18 => 0 | 19 => 1 | 20 => 2 | 21 => 3 | 22 => 4 | 23 => 5 | _ => 0
  | 10 => match j.val with | 0 => 10 | 1 => 11 | 2 => 7 | 3 => 6 | 4 => 9 | 5 => 8 | 6 => 20 | 7 => 21 | 8 => 18 | 9 => 19 | 10 => 23 | 11 => 22 | 12 => 1 | 13 => 0 | 14 => 4 | 15 => 5 | 16 => 2 | 17 => 3 | 18 => 15 | 19 => 14 | 20 => 17 | 21 => 16 | 22 => 12 | 23 => 13 | _ => 0
  | 11 => match j.val with | 0 => 11 | 1 => 10 | 2 => 9 | 3 => 8 | 4 => 7 | 5 => 6 | 6 => 21 | 7 => 20 | 8 => 23 | 9 => 22 | 10 => 18 | 11 => 19 | 12 => 15 | 13 => 14 | 14 => 17 | 15 => 16 | 16 => 12 | 17 => 13 | 18 => 1 | 19 => 0 | 20 => 4 | 21 => 5 | 22 => 2 | 23 => 3 | _ => 0
  | 12 => match j.val with | 0 => 12 | 1 => 13 | 2 => 14 | 3 => 15 | 4 => 16 | 5 => 17 | 6 => 2 | 7 => 3 | 8 => 0 | 9 => 1 | 10 => 5 | 11 => 4 | 12 => 8 | 13 => 9 | 14 => 6 | 15 => 7 | 16 => 11 | 17 => 10 | 18 => 22 | 19 => 23 | 20 => 19 | 21 => 18 | 22 => 21 | 23 => 20 | _ => 0
  | 13 => match j.val with | 0 => 13 | 1 => 12 | 2 => 16 | 3 => 17 | 4 => 14 | 5 => 15 | 6 => 3 | 7 => 2 | 8 => 5 | 9 => 4 | 10 => 0 | 11 => 1 | 12 => 22 | 13 => 23 | 14 => 19 | 15 => 18 | 16 => 21 | 17 => 20 | 18 => 8 | 19 => 9 | 20 => 6 | 21 => 7 | 22 => 11 | 23 => 10 | _ => 0
  | 14 => match j.val with | 0 => 14 | 1 => 15 | 2 => 12 | 3 => 13 | 4 => 17 | 5 => 16 | 6 => 8 | 7 => 9 | 8 => 6 | 9 => 7 | 10 => 11 | 11 => 10 | 12 => 2 | 13 => 3 | 14 => 0 | 15 => 1 | 16 => 5 | 17 => 4 | 18 => 23 | 19 => 22 | 20 => 21 | 21 => 20 | 22 => 19 | 23 => 18 | _ => 0
  | 15 => match j.val with | 0 => 15 | 1 => 14 | 2 => 17 | 3 => 16 | 4 => 12 | 5 => 13 | 6 => 9 | 7 => 8 | 8 => 11 | 9 => 10 | 10 => 6 | 11 => 7 | 12 => 23 | 13 => 22 | 14 => 21 | 15 => 20 | 16 => 19 | 17 => 18 | 18 => 2 | 19 => 3 | 20 => 0 | 21 => 1 | 22 => 5 | 23 => 4 | _ => 0
  | 16 => match j.val with | 0 => 16 | 1 => 17 | 2 => 13 | 3 => 12 | 4 => 15 | 5 => 14 | 6 => 22 | 7 => 23 | 8 => 19 | 9 => 18 | 10 => 21 | 11 => 20 | 12 => 3 | 13 => 2 | 14 => 5 | 15 => 4 | 16 => 0 | 17 => 1 | 18 => 9 | 19 => 8 | 20 => 11 | 21 => 10 | 22 => 6 | 23 => 7 | _ => 0
  | 17 => match j.val with | 0 => 17 | 1 => 16 | 2 => 15 | 3 => 14 | 4 => 13 | 5 => 12 | 6 => 23 | 7 => 22 | 8 => 21 | 9 => 20 | 10 => 19 | 11 => 18 | 12 => 9 | 13 => 8 | 14 => 11 | 15 => 10 | 16 => 6 | 17 => 7 | 18 => 3 | 19 => 2 | 20 => 5 | 21 => 4 | 22 => 0 | 23 => 1 | _ => 0
  | 18 => match j.val with | 0 => 18 | 1 => 19 | 2 => 20 | 3 => 21 | 4 => 22 | 5 => 23 | 6 => 4 | 7 => 5 | 8 => 1 | 9 => 0 | 10 => 3 | 11 => 2 | 12 => 10 | 13 => 11 | 14 => 7 | 15 => 6 | 16 => 9 | 17 => 8 | 18 => 16 | 19 => 17 | 20 => 13 | 21 => 12 | 22 => 15 | 23 => 14 | _ => 0
  | 19 => match j.val with | 0 => 19 | 1 => 18 | 2 => 22 | 3 => 23 | 4 => 20 | 5 => 21 | 6 => 5 | 7 => 4 | 8 => 3 | 9 => 2 | 10 => 1 | 11 => 0 | 12 => 16 | 13 => 17 | 14 => 13 | 15 => 12 | 16 => 15 | 17 => 14 | 18 => 10 | 19 => 11 | 20 => 7 | 21 => 6 | 22 => 9 | 23 => 8 | _ => 0
  | 20 => match j.val with | 0 => 20 | 1 => 21 | 2 => 18 | 3 => 19 | 4 => 23 | 5 => 22 | 6 => 10 | 7 => 11 | 8 => 7 | 9 => 6 | 10 => 9 | 11 => 8 | 12 => 4 | 13 => 5 | 14 => 1 | 15 => 0 | 16 => 3 | 17 => 2 | 18 => 17 | 19 => 16 | 20 => 15 | 21 => 14 | 22 => 13 | 23 => 12 | _ => 0
  | 21 => match j.val with | 0 => 21 | 1 => 20 | 2 => 23 | 3 => 22 | 4 => 18 | 5 => 19 | 6 => 11 | 7 => 10 | 8 => 9 | 9 => 8 | 10 => 7 | 11 => 6 | 12 => 17 | 13 => 16 | 14 => 15 | 15 => 14 | 16 => 13 | 17 => 12 | 18 => 4 | 19 => 5 | 20 => 1 | 21 => 0 | 22 => 3 | 23 => 2 | _ => 0
  | 22 => match j.val with | 0 => 22 | 1 => 23 | 2 => 19 | 3 => 18 | 4 => 21 | 5 => 20 | 6 => 16 | 7 => 17 | 8 => 13 | 9 => 12 | 10 => 15 | 11 => 14 | 12 => 5 | 13 => 4 | 14 => 3 | 15 => 2 | 16 => 1 | 17 => 0 | 18 => 11 | 19 => 10 | 20 => 9 | 21 => 8 | 22 => 7 | 23 => 6 | _ => 0
  | 23 => match j.val with | 0 => 23 | 1 => 22 | 2 => 21 | 3 => 20 | 4 => 19 | 5 => 18 | 6 => 17 | 7 => 16 | 8 => 15 | 9 => 14 | 10 => 13 | 11 => 12 | 12 => 11 | 13 => 10 | 14 => 9 | 15 => 8 | 16 => 7 | 17 => 6 | 18 => 5 | 19 => 4 | 20 => 3 | 21 => 2 | 22 => 1 | 23 => 0 | _ => 0
  | _ => 0, by revert i j; decide⟩
def inv_S4 (i : Fin 24) : Fin 24 := ⟨match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 3 | 5 => 5 | 6 => 6 | 7 => 7 | 8 => 12 | 9 => 18 | 10 => 13 | 11 => 19 | 12 => 8 | 13 => 10 | 14 => 14 | 15 => 20 | 16 => 16 | 17 => 22 | 18 => 9 | 19 => 11 | 20 => 15 | 21 => 21 | 22 => 17 | 23 => 23 | _ => 0, by revert i; decide⟩
def d_S4 (k : Fin 5) : ℕ := match k.val with | 0 => 1 | 1 => 1 | 2 => 3 | 3 => 3 | 4 => 2 | _ => 1
def perm_S4 (i : Fin 24) : Equiv.Perm (Fin 4) := match i.val with
  | 0 => mkP 0 1 2 3 | 1 => mkP 0 1 3 2 | 2 => mkP 0 2 1 3 | 3 => mkP 0 2 3 1 | 4 => mkP 0 3 1 2 | 5 => mkP 0 3 2 1 | 6 => mkP 1 0 2 3 | 7 => mkP 1 0 3 2 | 8 => mkP 1 2 0 3 | 9 => mkP 1 2 3 0 | 10 => mkP 1 3 0 2 | 11 => mkP 1 3 2 0 | 12 => mkP 2 0 1 3 | 13 => mkP 2 0 3 1 | 14 => mkP 2 1 0 3 | 15 => mkP 2 1 3 0 | 16 => mkP 2 3 0 1 | 17 => mkP 2 3 1 0 | 18 => mkP 3 0 1 2 | 19 => mkP 3 0 2 1 | 20 => mkP 3 1 0 2 | 21 => mkP 3 1 2 0 | 22 => mkP 3 2 0 1 | 23 => mkP 3 2 1 0
  | _ => 1
def codeIdx_S4 (c : ℕ) : Option (Fin 24) := match c with
  | 27 => some ⟨0, by decide⟩ | 30 => some ⟨1, by decide⟩ | 39 => some ⟨2, by decide⟩ | 45 => some ⟨3, by decide⟩ | 54 => some ⟨4, by decide⟩ | 57 => some ⟨5, by decide⟩ | 75 => some ⟨6, by decide⟩ | 78 => some ⟨7, by decide⟩ | 99 => some ⟨8, by decide⟩ | 108 => some ⟨9, by decide⟩ | 114 => some ⟨10, by decide⟩ | 120 => some ⟨11, by decide⟩ | 135 => some ⟨12, by decide⟩ | 141 => some ⟨13, by decide⟩ | 147 => some ⟨14, by decide⟩ | 156 => some ⟨15, by decide⟩ | 177 => some ⟨16, by decide⟩ | 180 => some ⟨17, by decide⟩ | 198 => some ⟨18, by decide⟩ | 201 => some ⟨19, by decide⟩ | 210 => some ⟨20, by decide⟩ | 216 => some ⟨21, by decide⟩ | 225 => some ⟨22, by decide⟩ | 228 => some ⟨23, by decide⟩
  | _ => none

lemma mem_S4_iff (g : Equiv.Perm (Fin 4)) :
    mem_S4 g = true ↔ ∃ i : Fin 24, perm_S4 i = g := by
  constructor
  · intro hg
    have hmem : pcode g ∈ codes_S4 := by simpa [mem_S4] using hg
    simp only [codes_S4, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact ⟨⟨0, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_S4 ⟨0, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨1, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_S4 ⟨1, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨2, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_S4 ⟨2, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨3, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_S4 ⟨3, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨4, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_S4 ⟨4, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨5, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_S4 ⟨5, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨6, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_S4 ⟨6, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨7, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_S4 ⟨7, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨8, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_S4 ⟨8, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨9, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_S4 ⟨9, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨10, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_S4 ⟨10, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨11, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_S4 ⟨11, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨12, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_S4 ⟨12, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨13, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_S4 ⟨13, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨14, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_S4 ⟨14, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨15, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_S4 ⟨15, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨16, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_S4 ⟨16, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨17, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_S4 ⟨17, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨18, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_S4 ⟨18, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨19, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_S4 ⟨19, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨20, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_S4 ⟨20, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨21, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_S4 ⟨21, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨22, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_S4 ⟨22, by decide⟩) = pcode g; rw [h]; decide)⟩
    · exact ⟨⟨23, by decide⟩, perm_eq_of_pcode_eq (by show pcode (perm_S4 ⟨23, by decide⟩) = pcode g; rw [h]; decide)⟩
  · rintro ⟨i, rfl⟩; simp only [mem_S4, decide_eq_true_eq]; fin_cases i <;> decide

def sub_S4 : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {g | mem_S4 g = true}
  one_mem' := by rw [Set.mem_ofPred_eq, mem_S4_iff]; exact ⟨⟨0, by decide⟩, by ext x; fin_cases x <;> decide⟩
  mul_mem' := by
    intro a b ha hb
    rw [Set.mem_ofPred_eq, mem_S4_iff] at ha hb ⊢
    obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
    exact ⟨mul_S4 i j, by
      have : pcode (perm_S4 i * perm_S4 j) = pcode (perm_S4 (mul_S4 i j)) := by
        revert i j; decide
      exact perm_eq_of_pcode_eq this.symm⟩
  inv_mem' := by
    intro a ha
    rw [Set.mem_ofPred_eq, mem_S4_iff] at ha ⊢
    obtain ⟨i, rfl⟩ := ha
    exact ⟨inv_S4 i, by
      have : pcode (perm_S4 i)⁻¹ = pcode (perm_S4 (inv_S4 i)) := by
        revert i; decide
      exact perm_eq_of_pcode_eq this.symm⟩

lemma codeIdx_perm_S4 (i : Fin 24) : codeIdx_S4 (pcode (perm_S4 i)) = some i := by
  fin_cases i <;> decide

noncomputable def equiv_S4 : Fin 24 ≃ sub_S4 :=
  Equiv.ofBijective (fun i => ⟨perm_S4 i, (mem_S4_iff _).mpr ⟨i, rfl⟩⟩) ⟨
    by
      intro i j h
      have hp := congrArg (fun x => codeIdx_S4 (pcode x.val)) h
      simp only [codeIdx_perm_S4] at hp
      exact Option.some.inj hp,
    by
      intro ⟨g, hg⟩
      obtain ⟨i, hi⟩ := (mem_S4_iff g).mp hg
      exact ⟨i, Subtype.ext hi⟩⟩

lemma e_mul_S4 (i j : Fin 24) :
    equiv_S4 (mul_S4 i j) = equiv_S4 i * equiv_S4 j := by
  apply Subtype.ext
  apply perm_eq_of_pcode_eq
  show pcode (perm_S4 (mul_S4 i j)) = pcode (perm_S4 i * perm_S4 j)
  revert i j; decide

lemma e_inv_S4 (i : Fin 24) :
    equiv_S4 (inv_S4 i) = (equiv_S4 i)⁻¹ := by
  apply Subtype.ext
  apply perm_eq_of_pcode_eq
  show pcode (perm_S4 (inv_S4 i)) = pcode (perm_S4 i)⁻¹
  revert i; decide

noncomputable instance : Fintype ↥sub_S4 := Fintype.ofEquiv (Fin 24) equiv_S4
noncomputable def idx_S4 (g : sub_S4) : Fin 24 := equiv_S4.symm g
def chiZ_S4 (k : Fin 5) (j : Fin 24) : ℤ := match k.val with
  | 0 => match j.val with | 0 => (1 : ℤ) | 1 => (1 : ℤ) | 2 => (1 : ℤ) | 3 => (1 : ℤ) | 4 => (1 : ℤ) | 5 => (1 : ℤ) | 6 => (1 : ℤ) | 7 => (1 : ℤ) | 8 => (1 : ℤ) | 9 => (1 : ℤ) | 10 => (1 : ℤ) | 11 => (1 : ℤ) | 12 => (1 : ℤ) | 13 => (1 : ℤ) | 14 => (1 : ℤ) | 15 => (1 : ℤ) | 16 => (1 : ℤ) | 17 => (1 : ℤ) | 18 => (1 : ℤ) | 19 => (1 : ℤ) | 20 => (1 : ℤ) | 21 => (1 : ℤ) | 22 => (1 : ℤ) | 23 => (1 : ℤ) | _ => 0
  | 1 => match j.val with | 0 => (1 : ℤ) | 1 => (-1 : ℤ) | 2 => (-1 : ℤ) | 3 => (1 : ℤ) | 4 => (1 : ℤ) | 5 => (-1 : ℤ) | 6 => (-1 : ℤ) | 7 => (1 : ℤ) | 8 => (1 : ℤ) | 9 => (-1 : ℤ) | 10 => (-1 : ℤ) | 11 => (1 : ℤ) | 12 => (1 : ℤ) | 13 => (-1 : ℤ) | 14 => (-1 : ℤ) | 15 => (1 : ℤ) | 16 => (1 : ℤ) | 17 => (-1 : ℤ) | 18 => (-1 : ℤ) | 19 => (1 : ℤ) | 20 => (1 : ℤ) | 21 => (-1 : ℤ) | 22 => (-1 : ℤ) | 23 => (1 : ℤ) | _ => 0
  | 2 => match j.val with | 0 => (3 : ℤ) | 1 => (1 : ℤ) | 2 => (1 : ℤ) | 3 => (0 : ℤ) | 4 => (0 : ℤ) | 5 => (1 : ℤ) | 6 => (1 : ℤ) | 7 => (-1 : ℤ) | 8 => (0 : ℤ) | 9 => (-1 : ℤ) | 10 => (-1 : ℤ) | 11 => (0 : ℤ) | 12 => (0 : ℤ) | 13 => (-1 : ℤ) | 14 => (1 : ℤ) | 15 => (0 : ℤ) | 16 => (-1 : ℤ) | 17 => (-1 : ℤ) | 18 => (-1 : ℤ) | 19 => (0 : ℤ) | 20 => (0 : ℤ) | 21 => (1 : ℤ) | 22 => (-1 : ℤ) | 23 => (-1 : ℤ) | _ => 0
  | 3 => match j.val with | 0 => (3 : ℤ) | 1 => (-1 : ℤ) | 2 => (-1 : ℤ) | 3 => (0 : ℤ) | 4 => (0 : ℤ) | 5 => (-1 : ℤ) | 6 => (-1 : ℤ) | 7 => (-1 : ℤ) | 8 => (0 : ℤ) | 9 => (1 : ℤ) | 10 => (1 : ℤ) | 11 => (0 : ℤ) | 12 => (0 : ℤ) | 13 => (1 : ℤ) | 14 => (-1 : ℤ) | 15 => (0 : ℤ) | 16 => (-1 : ℤ) | 17 => (1 : ℤ) | 18 => (1 : ℤ) | 19 => (0 : ℤ) | 20 => (0 : ℤ) | 21 => (-1 : ℤ) | 22 => (1 : ℤ) | 23 => (-1 : ℤ) | _ => 0
  | 4 => match j.val with | 0 => (2 : ℤ) | 1 => (0 : ℤ) | 2 => (0 : ℤ) | 3 => (-1 : ℤ) | 4 => (-1 : ℤ) | 5 => (0 : ℤ) | 6 => (0 : ℤ) | 7 => (2 : ℤ) | 8 => (-1 : ℤ) | 9 => (0 : ℤ) | 10 => (0 : ℤ) | 11 => (-1 : ℤ) | 12 => (-1 : ℤ) | 13 => (0 : ℤ) | 14 => (0 : ℤ) | 15 => (-1 : ℤ) | 16 => (2 : ℤ) | 17 => (0 : ℤ) | 18 => (0 : ℤ) | 19 => (-1 : ℤ) | 20 => (-1 : ℤ) | 21 => (0 : ℤ) | 22 => (0 : ℤ) | 23 => (2 : ℤ) | _ => 0
  | _ => 0
noncomputable def chi_S4 (k : Fin 5) (g : sub_S4) : ℂ := (chiZ_S4 k (idx_S4 g) : ℂ)



lemma bound_1 (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ sub_1 V) (A : Matrix (Fin 4) (Fin 4) ℂ)
    (hirrep : ∀ k : Fin 1,
      (∑ i : Fin 1, (chiZ_1 k i : ℂ) * ∏ j : Fin 4, A j ((equiv_1 i).val j)).re ≤
        (d_1 k : ℝ) * (perC A).re) :
    (generalizedMatrixFunction sub_1 (reprChar V ρ) A).re ≤
      (LinearMap.trace ℂ V (ρ (1 : sub_1)) * perC A).re := by
  have hrowZ : ∀ (k : Fin 1) (g : Fin 1),
      ∑ h : Fin 1, chiZ_1 k h * chiZ_1 k (mul_1 (inv_1 h) g) =
        ((1 / d_1 k : ℕ) : ℤ) * chiZ_1 k g := by decide
  have hcolZ : ∀ (g h : Fin 1),
      ∑ k : Fin 1, chiZ_1 k h * chiZ_1 k g =
        ∑ x : Fin 1, if mul_1 (mul_1 x g) (inv_1 x) = h then (1 : ℤ) else 0 := by decide
  have he0 : equiv_1.symm 1 = ⟨0, by decide⟩ := by
    apply equiv_1.injective; rw [Equiv.apply_symm_apply]
    apply Subtype.ext; apply perm_eq_of_pcode_eq; decide
  refine bound_of_char_table_fin sub_1 equiv_1 mul_1 inv_1
    (e_mul_1) (e_inv_1) d_1 (by intro k; fin_cases k <;> decide)
    (fun k j => (chiZ_1 k j : ℂ)) ?_ ?_ ?_ V ρ A hirrep
  · intro k g
    have := congrArg (Int.cast (R := ℂ)) (hrowZ k g)
    have hdiv : (Fintype.card (Fin 1) : ℂ) / (d_1 k : ℂ) = ((1 / d_1 k : ℕ) : ℂ) := by
      simp only [Fintype.card_fin]; fin_cases k <;> norm_num [d_1]
    rw [hdiv]
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using this
  · intro g h
    have := congrArg (Int.cast (R := ℂ)) (hcolZ g h)
    simpa [Int.cast_sum, Int.cast_mul, apply_ite (Int.cast (R := ℂ))] using this
  · intro k; rw [he0]; fin_cases k <;> norm_num [chiZ_1, d_1]


lemma bound_C2t (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ sub_C2t V) (A : Matrix (Fin 4) (Fin 4) ℂ)
    (hirrep : ∀ k : Fin 2,
      (∑ i : Fin 2, (chiZ_C2t k i : ℂ) * ∏ j : Fin 4, A j ((equiv_C2t i).val j)).re ≤
        (d_C2t k : ℝ) * (perC A).re) :
    (generalizedMatrixFunction sub_C2t (reprChar V ρ) A).re ≤
      (LinearMap.trace ℂ V (ρ (1 : sub_C2t)) * perC A).re := by
  have hrowZ : ∀ (k : Fin 2) (g : Fin 2),
      ∑ h : Fin 2, chiZ_C2t k h * chiZ_C2t k (mul_C2t (inv_C2t h) g) =
        ((2 / d_C2t k : ℕ) : ℤ) * chiZ_C2t k g := by decide
  have hcolZ : ∀ (g h : Fin 2),
      ∑ k : Fin 2, chiZ_C2t k h * chiZ_C2t k g =
        ∑ x : Fin 2, if mul_C2t (mul_C2t x g) (inv_C2t x) = h then (1 : ℤ) else 0 := by decide
  have he0 : equiv_C2t.symm 1 = ⟨0, by decide⟩ := by
    apply equiv_C2t.injective; rw [Equiv.apply_symm_apply]
    apply Subtype.ext; apply perm_eq_of_pcode_eq; decide
  refine bound_of_char_table_fin sub_C2t equiv_C2t mul_C2t inv_C2t
    (e_mul_C2t) (e_inv_C2t) d_C2t (by intro k; fin_cases k <;> decide)
    (fun k j => (chiZ_C2t k j : ℂ)) ?_ ?_ ?_ V ρ A hirrep
  · intro k g
    have := congrArg (Int.cast (R := ℂ)) (hrowZ k g)
    have hdiv : (Fintype.card (Fin 2) : ℂ) / (d_C2t k : ℂ) = ((2 / d_C2t k : ℕ) : ℂ) := by
      simp only [Fintype.card_fin]; fin_cases k <;> norm_num [d_C2t]
    rw [hdiv]
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using this
  · intro g h
    have := congrArg (Int.cast (R := ℂ)) (hcolZ g h)
    simpa [Int.cast_sum, Int.cast_mul, apply_ite (Int.cast (R := ℂ))] using this
  · intro k; rw [he0]; fin_cases k <;> norm_num [chiZ_C2t, d_C2t]


lemma bound_C2d (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ sub_C2d V) (A : Matrix (Fin 4) (Fin 4) ℂ)
    (hirrep : ∀ k : Fin 2,
      (∑ i : Fin 2, (chiZ_C2d k i : ℂ) * ∏ j : Fin 4, A j ((equiv_C2d i).val j)).re ≤
        (d_C2d k : ℝ) * (perC A).re) :
    (generalizedMatrixFunction sub_C2d (reprChar V ρ) A).re ≤
      (LinearMap.trace ℂ V (ρ (1 : sub_C2d)) * perC A).re := by
  have hrowZ : ∀ (k : Fin 2) (g : Fin 2),
      ∑ h : Fin 2, chiZ_C2d k h * chiZ_C2d k (mul_C2d (inv_C2d h) g) =
        ((2 / d_C2d k : ℕ) : ℤ) * chiZ_C2d k g := by decide
  have hcolZ : ∀ (g h : Fin 2),
      ∑ k : Fin 2, chiZ_C2d k h * chiZ_C2d k g =
        ∑ x : Fin 2, if mul_C2d (mul_C2d x g) (inv_C2d x) = h then (1 : ℤ) else 0 := by decide
  have he0 : equiv_C2d.symm 1 = ⟨0, by decide⟩ := by
    apply equiv_C2d.injective; rw [Equiv.apply_symm_apply]
    apply Subtype.ext; apply perm_eq_of_pcode_eq; decide
  refine bound_of_char_table_fin sub_C2d equiv_C2d mul_C2d inv_C2d
    (e_mul_C2d) (e_inv_C2d) d_C2d (by intro k; fin_cases k <;> decide)
    (fun k j => (chiZ_C2d k j : ℂ)) ?_ ?_ ?_ V ρ A hirrep
  · intro k g
    have := congrArg (Int.cast (R := ℂ)) (hrowZ k g)
    have hdiv : (Fintype.card (Fin 2) : ℂ) / (d_C2d k : ℂ) = ((2 / d_C2d k : ℕ) : ℂ) := by
      simp only [Fintype.card_fin]; fin_cases k <;> norm_num [d_C2d]
    rw [hdiv]
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using this
  · intro g h
    have := congrArg (Int.cast (R := ℂ)) (hcolZ g h)
    simpa [Int.cast_sum, Int.cast_mul, apply_ite (Int.cast (R := ℂ))] using this
  · intro k; rw [he0]; fin_cases k <;> norm_num [chiZ_C2d, d_C2d]


lemma bound_C3 (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ sub_C3 V) (A : Matrix (Fin 4) (Fin 4) ℂ)
    (hirrep : ∀ k : Fin 3,
      (∑ i : Fin 3, eCast (chiE_C3 k i) * ∏ j : Fin 4, A j ((equiv_C3 i).val j)).re ≤
        (d_C3 k : ℝ) * (perC A).re) :
    (generalizedMatrixFunction sub_C3 (reprChar V ρ) A).re ≤
      (LinearMap.trace ℂ V (ρ (1 : sub_C3)) * perC A).re := by
  have hrowE : ∀ (k : Fin 3) (g : Fin 3),
      ((List.finRange 3).map (fun h => eMul (chiE_C3 k h) (chiE_C3 k (mul_C3 (inv_C3 h) g)))).foldl gAdd (0, 0) =
        eMul ((3 / d_C3 k : ℕ), 0) (chiE_C3 k g) := by decide
  have hcolE : ∀ (g h : Fin 3),
      ((List.finRange 3).map (fun k => eMul (eConj (chiE_C3 k h)) (chiE_C3 k g))).foldl gAdd (0, 0) =
        ((((List.finRange 3).filter (fun x => decide (mul_C3 (mul_C3 x g) (inv_C3 x) = h))).length : ℤ), (0 : ℤ)) := by decide
  have he0 : equiv_C3.symm 1 = ⟨0, by decide⟩ := by
    apply equiv_C3.injective; rw [Equiv.apply_symm_apply]
    apply Subtype.ext; apply perm_eq_of_pcode_eq; decide
  refine bound_of_char_table_fin sub_C3 equiv_C3 mul_C3 inv_C3
    (e_mul_C3) (e_inv_C3) d_C3 (by intro k; fin_cases k <;> decide)
    (fun k j => eCast (chiE_C3 k j)) ?_ ?_ ?_ V ρ A hirrep
  · intro k g
    have := congrArg eCast (hrowE k g)
    have hdiv : (Fintype.card (Fin 3) : ℂ) / (d_C3 k : ℂ) = ((3 / d_C3 k : ℕ) : ℂ) := by
      simp only [Fintype.card_fin]; fin_cases k <;> norm_num [d_C3]
    rw [hdiv]
    rw [eCast_fold_gAdd, eCast_zero, zero_add, eCast_mul, eCast_nat_zero, List.map_map] at this
    simpa [Function.comp_def, eCast_mul, sum_finRange_eq] using this
  · intro g h
    have := congrArg eCast (hcolE g h)
    rw [eCast_fold_gAdd, eCast_zero, zero_add, eCast_nat_zero, List.map_map] at this
    simpa [Function.comp_def, eCast_mul, eCast_conj, sum_finRange_eq, filter_len_eq_sum] using this
  · intro k; rw [he0]; fin_cases k <;> simp [chiE_C3, eCast, d_C3]


lemma bound_C4 (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ sub_C4 V) (A : Matrix (Fin 4) (Fin 4) ℂ)
    (hirrep : ∀ k : Fin 4,
      (∑ i : Fin 4, gCast (chiG_C4 k i) * ∏ j : Fin 4, A j ((equiv_C4 i).val j)).re ≤
        (d_C4 k : ℝ) * (perC A).re) :
    (generalizedMatrixFunction sub_C4 (reprChar V ρ) A).re ≤
      (LinearMap.trace ℂ V (ρ (1 : sub_C4)) * perC A).re := by
  have hrowG : ∀ (k : Fin 4) (g : Fin 4),
      ((List.finRange 4).map (fun h => gMul (chiG_C4 k h) (chiG_C4 k (mul_C4 (inv_C4 h) g)))).foldl gAdd (0, 0) =
        gMul ((4 / d_C4 k : ℕ), 0) (chiG_C4 k g) := by decide
  have hcolG : ∀ (g h : Fin 4),
      ((List.finRange 4).map (fun k => gMul (gConj (chiG_C4 k h)) (chiG_C4 k g))).foldl gAdd (0, 0) =
        ((((List.finRange 4).filter (fun x => decide (mul_C4 (mul_C4 x g) (inv_C4 x) = h))).length : ℤ), (0 : ℤ)) := by decide
  have he0 : equiv_C4.symm 1 = ⟨0, by decide⟩ := by
    apply equiv_C4.injective; rw [Equiv.apply_symm_apply]
    apply Subtype.ext; apply perm_eq_of_pcode_eq; decide
  refine bound_of_char_table_fin sub_C4 equiv_C4 mul_C4 inv_C4
    (e_mul_C4) (e_inv_C4) d_C4 (by intro k; fin_cases k <;> decide)
    (fun k j => gCast (chiG_C4 k j)) ?_ ?_ ?_ V ρ A hirrep
  · intro k g
    have := congrArg gCast (hrowG k g)
    have hdiv : (Fintype.card (Fin 4) : ℂ) / (d_C4 k : ℂ) = ((4 / d_C4 k : ℕ) : ℂ) := by
      simp only [Fintype.card_fin]; fin_cases k <;> norm_num [d_C4]
    rw [hdiv]
    rw [gCast_fold_gAdd, gCast_zero, zero_add, gCast_mul, gCast_nat_zero, List.map_map] at this
    simpa [Function.comp_def, gCast_mul, sum_finRange_eq] using this
  · intro g h
    have := congrArg gCast (hcolG g h)
    rw [gCast_fold_gAdd, gCast_zero, zero_add, gCast_nat_zero, List.map_map] at this
    simpa [Function.comp_def, gCast_mul, gCast_conj, sum_finRange_eq, filter_len_eq_sum] using this
  · intro k; rw [he0]; fin_cases k <;> simp [chiG_C4, gCast, d_C4]


lemma bound_V4n (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ sub_V4n V) (A : Matrix (Fin 4) (Fin 4) ℂ)
    (hirrep : ∀ k : Fin 4,
      (∑ i : Fin 4, (chiZ_V4n k i : ℂ) * ∏ j : Fin 4, A j ((equiv_V4n i).val j)).re ≤
        (d_V4n k : ℝ) * (perC A).re) :
    (generalizedMatrixFunction sub_V4n (reprChar V ρ) A).re ≤
      (LinearMap.trace ℂ V (ρ (1 : sub_V4n)) * perC A).re := by
  have hrowZ : ∀ (k : Fin 4) (g : Fin 4),
      ∑ h : Fin 4, chiZ_V4n k h * chiZ_V4n k (mul_V4n (inv_V4n h) g) =
        ((4 / d_V4n k : ℕ) : ℤ) * chiZ_V4n k g := by decide
  have hcolZ : ∀ (g h : Fin 4),
      ∑ k : Fin 4, chiZ_V4n k h * chiZ_V4n k g =
        ∑ x : Fin 4, if mul_V4n (mul_V4n x g) (inv_V4n x) = h then (1 : ℤ) else 0 := by decide
  have he0 : equiv_V4n.symm 1 = ⟨0, by decide⟩ := by
    apply equiv_V4n.injective; rw [Equiv.apply_symm_apply]
    apply Subtype.ext; apply perm_eq_of_pcode_eq; decide
  refine bound_of_char_table_fin sub_V4n equiv_V4n mul_V4n inv_V4n
    (e_mul_V4n) (e_inv_V4n) d_V4n (by intro k; fin_cases k <;> decide)
    (fun k j => (chiZ_V4n k j : ℂ)) ?_ ?_ ?_ V ρ A hirrep
  · intro k g
    have := congrArg (Int.cast (R := ℂ)) (hrowZ k g)
    have hdiv : (Fintype.card (Fin 4) : ℂ) / (d_V4n k : ℂ) = ((4 / d_V4n k : ℕ) : ℂ) := by
      simp only [Fintype.card_fin]; fin_cases k <;> norm_num [d_V4n]
    rw [hdiv]
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using this
  · intro g h
    have := congrArg (Int.cast (R := ℂ)) (hcolZ g h)
    simpa [Int.cast_sum, Int.cast_mul, apply_ite (Int.cast (R := ℂ))] using this
  · intro k; rw [he0]; fin_cases k <;> norm_num [chiZ_V4n, d_V4n]


lemma bound_V4d (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ sub_V4d V) (A : Matrix (Fin 4) (Fin 4) ℂ)
    (hirrep : ∀ k : Fin 4,
      (∑ i : Fin 4, (chiZ_V4d k i : ℂ) * ∏ j : Fin 4, A j ((equiv_V4d i).val j)).re ≤
        (d_V4d k : ℝ) * (perC A).re) :
    (generalizedMatrixFunction sub_V4d (reprChar V ρ) A).re ≤
      (LinearMap.trace ℂ V (ρ (1 : sub_V4d)) * perC A).re := by
  have hrowZ : ∀ (k : Fin 4) (g : Fin 4),
      ∑ h : Fin 4, chiZ_V4d k h * chiZ_V4d k (mul_V4d (inv_V4d h) g) =
        ((4 / d_V4d k : ℕ) : ℤ) * chiZ_V4d k g := by decide
  have hcolZ : ∀ (g h : Fin 4),
      ∑ k : Fin 4, chiZ_V4d k h * chiZ_V4d k g =
        ∑ x : Fin 4, if mul_V4d (mul_V4d x g) (inv_V4d x) = h then (1 : ℤ) else 0 := by decide
  have he0 : equiv_V4d.symm 1 = ⟨0, by decide⟩ := by
    apply equiv_V4d.injective; rw [Equiv.apply_symm_apply]
    apply Subtype.ext; apply perm_eq_of_pcode_eq; decide
  refine bound_of_char_table_fin sub_V4d equiv_V4d mul_V4d inv_V4d
    (e_mul_V4d) (e_inv_V4d) d_V4d (by intro k; fin_cases k <;> decide)
    (fun k j => (chiZ_V4d k j : ℂ)) ?_ ?_ ?_ V ρ A hirrep
  · intro k g
    have := congrArg (Int.cast (R := ℂ)) (hrowZ k g)
    have hdiv : (Fintype.card (Fin 4) : ℂ) / (d_V4d k : ℂ) = ((4 / d_V4d k : ℕ) : ℂ) := by
      simp only [Fintype.card_fin]; fin_cases k <;> norm_num [d_V4d]
    rw [hdiv]
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using this
  · intro g h
    have := congrArg (Int.cast (R := ℂ)) (hcolZ g h)
    simpa [Int.cast_sum, Int.cast_mul, apply_ite (Int.cast (R := ℂ))] using this
  · intro k; rw [he0]; fin_cases k <;> norm_num [chiZ_V4d, d_V4d]


lemma bound_S3 (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ sub_S3 V) (A : Matrix (Fin 4) (Fin 4) ℂ)
    (hirrep : ∀ k : Fin 3,
      (∑ i : Fin 6, (chiZ_S3 k i : ℂ) * ∏ j : Fin 4, A j ((equiv_S3 i).val j)).re ≤
        (d_S3 k : ℝ) * (perC A).re) :
    (generalizedMatrixFunction sub_S3 (reprChar V ρ) A).re ≤
      (LinearMap.trace ℂ V (ρ (1 : sub_S3)) * perC A).re := by
  have hrowZ : ∀ (k : Fin 3) (g : Fin 6),
      ∑ h : Fin 6, chiZ_S3 k h * chiZ_S3 k (mul_S3 (inv_S3 h) g) =
        ((6 / d_S3 k : ℕ) : ℤ) * chiZ_S3 k g := by decide
  have hcolZ : ∀ (g h : Fin 6),
      ∑ k : Fin 3, chiZ_S3 k h * chiZ_S3 k g =
        ∑ x : Fin 6, if mul_S3 (mul_S3 x g) (inv_S3 x) = h then (1 : ℤ) else 0 := by decide
  have he0 : equiv_S3.symm 1 = ⟨0, by decide⟩ := by
    apply equiv_S3.injective; rw [Equiv.apply_symm_apply]
    apply Subtype.ext; apply perm_eq_of_pcode_eq; decide
  refine bound_of_char_table_fin sub_S3 equiv_S3 mul_S3 inv_S3
    (e_mul_S3) (e_inv_S3) d_S3 (by intro k; fin_cases k <;> decide)
    (fun k j => (chiZ_S3 k j : ℂ)) ?_ ?_ ?_ V ρ A hirrep
  · intro k g
    have := congrArg (Int.cast (R := ℂ)) (hrowZ k g)
    have hdiv : (Fintype.card (Fin 6) : ℂ) / (d_S3 k : ℂ) = ((6 / d_S3 k : ℕ) : ℂ) := by
      simp only [Fintype.card_fin]; fin_cases k <;> norm_num [d_S3]
    rw [hdiv]
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using this
  · intro g h
    have := congrArg (Int.cast (R := ℂ)) (hcolZ g h)
    simpa [Int.cast_sum, Int.cast_mul, apply_ite (Int.cast (R := ℂ))] using this
  · intro k; rw [he0]; fin_cases k <;> norm_num [chiZ_S3, d_S3]


lemma bound_D8 (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ sub_D8 V) (A : Matrix (Fin 4) (Fin 4) ℂ)
    (hirrep : ∀ k : Fin 5,
      (∑ i : Fin 8, (chiZ_D8 k i : ℂ) * ∏ j : Fin 4, A j ((equiv_D8 i).val j)).re ≤
        (d_D8 k : ℝ) * (perC A).re) :
    (generalizedMatrixFunction sub_D8 (reprChar V ρ) A).re ≤
      (LinearMap.trace ℂ V (ρ (1 : sub_D8)) * perC A).re := by
  have hrowZ : ∀ (k : Fin 5) (g : Fin 8),
      ∑ h : Fin 8, chiZ_D8 k h * chiZ_D8 k (mul_D8 (inv_D8 h) g) =
        ((8 / d_D8 k : ℕ) : ℤ) * chiZ_D8 k g := by decide
  have hcolZ : ∀ (g h : Fin 8),
      ∑ k : Fin 5, chiZ_D8 k h * chiZ_D8 k g =
        ∑ x : Fin 8, if mul_D8 (mul_D8 x g) (inv_D8 x) = h then (1 : ℤ) else 0 := by decide
  have he0 : equiv_D8.symm 1 = ⟨0, by decide⟩ := by
    apply equiv_D8.injective; rw [Equiv.apply_symm_apply]
    apply Subtype.ext; apply perm_eq_of_pcode_eq; decide
  refine bound_of_char_table_fin sub_D8 equiv_D8 mul_D8 inv_D8
    (e_mul_D8) (e_inv_D8) d_D8 (by intro k; fin_cases k <;> decide)
    (fun k j => (chiZ_D8 k j : ℂ)) ?_ ?_ ?_ V ρ A hirrep
  · intro k g
    have := congrArg (Int.cast (R := ℂ)) (hrowZ k g)
    have hdiv : (Fintype.card (Fin 8) : ℂ) / (d_D8 k : ℂ) = ((8 / d_D8 k : ℕ) : ℂ) := by
      simp only [Fintype.card_fin]; fin_cases k <;> norm_num [d_D8]
    rw [hdiv]
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using this
  · intro g h
    have := congrArg (Int.cast (R := ℂ)) (hcolZ g h)
    simpa [Int.cast_sum, Int.cast_mul, apply_ite (Int.cast (R := ℂ))] using this
  · intro k; rw [he0]; fin_cases k <;> norm_num [chiZ_D8, d_D8]


lemma bound_A4 (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ sub_A4 V) (A : Matrix (Fin 4) (Fin 4) ℂ)
    (hirrep : ∀ k : Fin 4,
      (∑ i : Fin 12, eCast (chiE_A4 k i) * ∏ j : Fin 4, A j ((equiv_A4 i).val j)).re ≤
        (d_A4 k : ℝ) * (perC A).re) :
    (generalizedMatrixFunction sub_A4 (reprChar V ρ) A).re ≤
      (LinearMap.trace ℂ V (ρ (1 : sub_A4)) * perC A).re := by
  have hrowE : ∀ (k : Fin 4) (g : Fin 12),
      ((List.finRange 12).map (fun h => eMul (chiE_A4 k h) (chiE_A4 k (mul_A4 (inv_A4 h) g)))).foldl gAdd (0, 0) =
        eMul ((12 / d_A4 k : ℕ), 0) (chiE_A4 k g) := by decide
  have hcolE : ∀ (g h : Fin 12),
      ((List.finRange 4).map (fun k => eMul (eConj (chiE_A4 k h)) (chiE_A4 k g))).foldl gAdd (0, 0) =
        ((((List.finRange 12).filter (fun x => decide (mul_A4 (mul_A4 x g) (inv_A4 x) = h))).length : ℤ), (0 : ℤ)) := by decide
  have he0 : equiv_A4.symm 1 = ⟨0, by decide⟩ := by
    apply equiv_A4.injective; rw [Equiv.apply_symm_apply]
    apply Subtype.ext; apply perm_eq_of_pcode_eq; decide
  refine bound_of_char_table_fin sub_A4 equiv_A4 mul_A4 inv_A4
    (e_mul_A4) (e_inv_A4) d_A4 (by intro k; fin_cases k <;> decide)
    (fun k j => eCast (chiE_A4 k j)) ?_ ?_ ?_ V ρ A hirrep
  · intro k g
    have := congrArg eCast (hrowE k g)
    have hdiv : (Fintype.card (Fin 12) : ℂ) / (d_A4 k : ℂ) = ((12 / d_A4 k : ℕ) : ℂ) := by
      simp only [Fintype.card_fin]; fin_cases k <;> norm_num [d_A4]
    rw [hdiv]
    rw [eCast_fold_gAdd, eCast_zero, zero_add, eCast_mul, eCast_nat_zero, List.map_map] at this
    simpa [Function.comp_def, eCast_mul, sum_finRange_eq] using this
  · intro g h
    have := congrArg eCast (hcolE g h)
    rw [eCast_fold_gAdd, eCast_zero, zero_add, eCast_nat_zero, List.map_map] at this
    simpa [Function.comp_def, eCast_mul, eCast_conj, sum_finRange_eq, filter_len_eq_sum] using this
  · intro k; rw [he0]; fin_cases k <;> simp [chiE_A4, eCast, d_A4]


lemma bound_S4 (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ sub_S4 V) (A : Matrix (Fin 4) (Fin 4) ℂ)
    (hirrep : ∀ k : Fin 5,
      (∑ i : Fin 24, (chiZ_S4 k i : ℂ) * ∏ j : Fin 4, A j ((equiv_S4 i).val j)).re ≤
        (d_S4 k : ℝ) * (perC A).re) :
    (generalizedMatrixFunction sub_S4 (reprChar V ρ) A).re ≤
      (LinearMap.trace ℂ V (ρ (1 : sub_S4)) * perC A).re := by
  have hrowZ : ∀ (k : Fin 5) (g : Fin 24),
      ∑ h : Fin 24, chiZ_S4 k h * chiZ_S4 k (mul_S4 (inv_S4 h) g) =
        ((24 / d_S4 k : ℕ) : ℤ) * chiZ_S4 k g := by decide
  have hcolZ : ∀ (g h : Fin 24),
      ∑ k : Fin 5, chiZ_S4 k h * chiZ_S4 k g =
        ∑ x : Fin 24, if mul_S4 (mul_S4 x g) (inv_S4 x) = h then (1 : ℤ) else 0 := by decide
  have he0 : equiv_S4.symm 1 = ⟨0, by decide⟩ := by
    apply equiv_S4.injective; rw [Equiv.apply_symm_apply]
    apply Subtype.ext; apply perm_eq_of_pcode_eq; decide
  refine bound_of_char_table_fin sub_S4 equiv_S4 mul_S4 inv_S4
    (e_mul_S4) (e_inv_S4) d_S4 (by intro k; fin_cases k <;> decide)
    (fun k j => (chiZ_S4 k j : ℂ)) ?_ ?_ ?_ V ρ A hirrep
  · intro k g
    have := congrArg (Int.cast (R := ℂ)) (hrowZ k g)
    have hdiv : (Fintype.card (Fin 24) : ℂ) / (d_S4 k : ℂ) = ((24 / d_S4 k : ℕ) : ℂ) := by
      simp only [Fintype.card_fin]; fin_cases k <;> norm_num [d_S4]
    rw [hdiv]
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using this
  · intro g h
    have := congrArg (Int.cast (R := ℂ)) (hcolZ g h)
    simpa [Int.cast_sum, Int.cast_mul, apply_ite (Int.cast (R := ℂ))] using this
  · intro k; rw [he0]; fin_cases k <;> norm_num [chiZ_S4, d_S4]


-- Explicit irrep inequalities on Corr4 matrices!
lemma irrep_1 (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : Corr4 A) (k : Fin 1) :
    (∑ i : Fin 1, (chiZ_1 k i : ℂ) * ∏ j : Fin 4, A j ((equiv_1 i).val j)).re ≤
      (d_1 k : ℝ) * (perC A).re := by
  have h1 := (scalar_bounds A hA).2.2.2.2.2.2.2.2
  fin_cases k
  simp [Fin.prod_univ_four, chiZ_1, d_1, equiv_1, perm_1, mkP_0, mkP_1, mkP_2, mkP_3, hA.2]; linarith

lemma irrep_C2t (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : Corr4 A) (k : Fin 2) :
    (∑ i : Fin 2, (chiZ_C2t k i : ℂ) * ∏ j : Fin 4, A j ((equiv_C2t i).val j)).re ≤
      (d_C2t k : ℝ) * (perC A).re := by
  obtain ⟨h00, h11, h22, h33, h10, _, _, _, _, _⟩ := corr_entries A hA
  have hP3 := principal3_le_per A hA
  have h1 := (scalar_bounds A hA).2.2.2.2.2.2.2.2
  have hmb := (matching_bounds A hA).1
  have hre : (A 0 1 * A 1 0).re = Complex.normSq (A 0 1) := by
    rw [h10]; simp [Complex.normSq_apply, Complex.mul_re]
  fin_cases k
  · simp [Fin.sum_univ_two, Fin.prod_univ_four, chiZ_C2t, d_C2t, equiv_C2t, perm_C2t, mkP_0, mkP_1, mkP_2, mkP_3,
      h00, h11, h22, h33, h10, Complex.mul_re]
    simp only [Complex.normSq_apply] at hmb
    nlinarith [sq_nonneg (A 0 1).re, sq_nonneg (A 0 1).im, sq_nonneg (A 2 3).re, sq_nonneg (A 2 3).im]
  · simp [Fin.sum_univ_two, Fin.prod_univ_four, chiZ_C2t, d_C2t, equiv_C2t, perm_C2t, mkP_0, mkP_1, mkP_2, mkP_3,
      h00, h11, h22, h33, h10, Complex.mul_re]
    nlinarith [sq_nonneg (A 0 1).re, sq_nonneg (A 0 1).im]

lemma irrep_C2d (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : Corr4 A) (k : Fin 2) :
    (∑ i : Fin 2, (chiZ_C2d k i : ℂ) * ∏ j : Fin 4, A j ((equiv_C2d i).val j)).re ≤
      (d_C2d k : ℝ) * (perC A).re := by
  obtain ⟨h00, h11, h22, h33, h10, _, _, _, _, h32⟩ := corr_entries A hA
  have h1 := (scalar_bounds A hA).2.2.2.2.2.2.2.2
  have hmb := (matching_bounds A hA).2.2.1
  fin_cases k <;>
    simp [Fin.sum_univ_two, Fin.prod_univ_four, chiZ_C2d, d_C2d, equiv_C2d, perm_C2d, mkP_0, mkP_1, mkP_2, mkP_3,
      h00, h11, h22, h33, h10, h32, Complex.mul_re, Complex.mul_im]
  · simp only [Complex.normSq_apply] at hmb
    nlinarith [sq_nonneg (A 0 3).re, sq_nonneg (A 0 3).im, sq_nonneg (A 1 2).re, sq_nonneg (A 1 2).im]
  · nlinarith [sq_nonneg ((A 0 1).re * (A 2 3).re), sq_nonneg ((A 0 1).im * (A 2 3).re),
      sq_nonneg ((A 0 1).re * (A 2 3).im), sq_nonneg ((A 0 1).im * (A 2 3).im)]

lemma irrep_C3 (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : Corr4 A) (k : Fin 3) :
    (∑ i : Fin 3, eCast (chiE_C3 k i) * ∏ j : Fin 4, A j ((equiv_C3 i).val j)).re ≤
      (d_C3 k : ℝ) * (perC A).re := by
  obtain ⟨h00, h11, h22, h33, h10, h20, _, h21, _, _⟩ := corr_entries A hA
  have hP3 := principal3_le_per A hA
  have ⟨ht1, ht2⟩ := triangle_bounds A hA
  have hU : 0 ≤ Complex.normSq (A 0 1) + Complex.normSq (A 0 2) + Complex.normSq (A 1 2) := add_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)
  fin_cases k <;>
    simp [Fin.sum_univ_three, Fin.prod_univ_four, chiE_C3, eCast, ω, d_C3, equiv_C3, perm_C3, mkP_0, mkP_1, mkP_2, mkP_3,
      h00, h11, h22, h33, h10, h20, h21, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im] <;>
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im] at hP3 ht1 ht2 hU <;>
    linarith

lemma irrep_C4 (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : Corr4 A) (k : Fin 4) :
    (∑ i : Fin 4, gCast (chiG_C4 k i) * ∏ j : Fin 4, A j ((equiv_C4 i).val j)).re ≤
      (d_C4 k : ℝ) * (perC A).re := by
  obtain ⟨h00, h11, h22, h33, h10, h20, h30, h21, h31, h32⟩ := corr_entries A hA
  have h1D := (scalar_bounds A hA).2.2.2.2.2.2.2.1
  have hmb := (matching_bounds A hA).2.2.1
  let z : ℂ := A 0 1 * A 1 2 * A 2 3 * star (A 0 3)
  have hpair : 2 * |z.re| ≤ Complex.normSq (A 0 1) * Complex.normSq (A 2 3) +
      Complex.normSq (A 0 3) * Complex.normSq (A 1 2) ∧
      2 * |z.im| ≤ Complex.normSq (A 0 1) * Complex.normSq (A 2 3) +
      Complex.normSq (A 0 3) * Complex.normSq (A 1 2) := by
    have hz : z.re ^ 2 + z.im ^ 2 = (Complex.normSq (A 0 1) * Complex.normSq (A 2 3)) *
        (Complex.normSq (A 0 3) * Complex.normSq (A 1 2)) := by
      have : Complex.normSq z = (Complex.normSq (A 0 1) * Complex.normSq (A 2 3)) *
          (Complex.normSq (A 0 3) * Complex.normSq (A 1 2)) := by
        simp [z, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj]; ring
      rw [complex_normSq_eq] at this; exact this
    have hxy : 0 ≤ Complex.normSq (A 0 1) * Complex.normSq (A 2 3) +
        Complex.normSq (A 0 3) * Complex.normSq (A 1 2) := add_nonneg (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
    have hre2 : (2 * z.re) ^ 2 ≤ (Complex.normSq (A 0 1) * Complex.normSq (A 2 3) + Complex.normSq (A 0 3) * Complex.normSq (A 1 2)) ^ 2 := by
      nlinarith [sq_nonneg (Complex.normSq (A 0 1) * Complex.normSq (A 2 3) - Complex.normSq (A 0 3) * Complex.normSq (A 1 2)), sq_nonneg z.im]
    have him2 : (2 * z.im) ^ 2 ≤ (Complex.normSq (A 0 1) * Complex.normSq (A 2 3) + Complex.normSq (A 0 3) * Complex.normSq (A 1 2)) ^ 2 := by
      nlinarith [sq_nonneg (Complex.normSq (A 0 1) * Complex.normSq (A 2 3) - Complex.normSq (A 0 3) * Complex.normSq (A 1 2)), sq_nonneg z.re]
    constructor
    · rw [← abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), ← abs_mul, abs_le]; constructor <;> nlinarith
    · rw [← abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), ← abs_mul, abs_le]; constructor <;> nlinarith
  have hr : 0 ≤ Complex.normSq (A 0 2) * Complex.normSq (A 1 3) := mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have ⟨hre_l, hre_u⟩ := abs_le.mp (show |z.re| ≤ (Complex.normSq (A 0 1) * Complex.normSq (A 2 3) + Complex.normSq (A 0 3) * Complex.normSq (A 1 2)) / 2 by linarith [hpair.1])
  have ⟨him_l, him_u⟩ := abs_le.mp (show |z.im| ≤ (Complex.normSq (A 0 1) * Complex.normSq (A 2 3) + Complex.normSq (A 0 3) * Complex.normSq (A 1 2)) / 2 by linarith [hpair.2])
  fin_cases k <;>
    simp [Fin.sum_univ_four, Fin.prod_univ_four, chiG_C4, gCast, d_C4, equiv_C4, perm_C4, mkP_0, mkP_1, mkP_2, mkP_3,
      h00, h11, h22, h33, h10, h20, h30, h21, h31, h32, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.star_def, Complex.conj_re, Complex.conj_im] <;>
    simp only [z, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im] at h1D hmb hr hre_l hre_u him_l him_u <;>
    linarith

lemma irrep_V4n (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : Corr4 A) (k : Fin 4) :
    (∑ i : Fin 4, (chiZ_V4n k i : ℂ) * ∏ j : Fin 4, A j ((equiv_V4n i).val j)).re ≤
      (d_V4n k : ℝ) * (perC A).re := by
  obtain ⟨h00, h11, h22, h33, h10, h20, h30, h21, h31, h32⟩ := corr_entries A hA
  have h1D := (scalar_bounds A hA).2.2.2.2.2.2.2.1
  fin_cases k <;>
    simp [Fin.sum_univ_four, Fin.prod_univ_four, chiZ_V4n, d_V4n, equiv_V4n, perm_V4n, mkP_0, mkP_1, mkP_2, mkP_3,
      h00, h11, h22, h33, h10, h20, h30, h21, h31, h32, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im] <;>
    simp only [Complex.normSq_apply] at h1D <;>
    nlinarith [sq_nonneg (A 0 1).re, sq_nonneg (A 0 1).im, sq_nonneg (A 0 2).re, sq_nonneg (A 0 2).im,
      sq_nonneg (A 0 3).re, sq_nonneg (A 0 3).im, sq_nonneg (A 1 2).re, sq_nonneg (A 1 2).im,
      sq_nonneg (A 1 3).re, sq_nonneg (A 1 3).im, sq_nonneg (A 2 3).re, sq_nonneg (A 2 3).im]

lemma irrep_V4d (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : Corr4 A) (k : Fin 4) :
    (∑ i : Fin 4, (chiZ_V4d k i : ℂ) * ∏ j : Fin 4, A j ((equiv_V4d i).val j)).re ≤
      (d_V4d k : ℝ) * (perC A).re := by
  obtain ⟨h00, h11, h22, h33, h10, _, _, _, _, h32⟩ := corr_entries A hA
  have hmb := (matching_bounds A hA).1
  have ha0 : 0 ≤ Complex.normSq (A 0 1) := Complex.normSq_nonneg _
  have hf0 : 0 ≤ Complex.normSq (A 2 3) := Complex.normSq_nonneg _
  fin_cases k <;>
    simp [Fin.sum_univ_four, Fin.prod_univ_four, chiZ_V4d, d_V4d, equiv_V4d, perm_V4d, mkP_0, mkP_1, mkP_2, mkP_3,
      h00, h11, h22, h33, h10, h32, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im] <;>
    simp only [Complex.normSq_apply] at hmb ha0 hf0 <;>
    nlinarith

lemma irrep_S3 (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : Corr4 A) (k : Fin 3) :
    (∑ i : Fin 6, (chiZ_S3 k i : ℂ) * ∏ j : Fin 4, A j ((equiv_S3 i).val j)).re ≤
      (d_S3 k : ℝ) * (perC A).re := by
  obtain ⟨h00, h11, h22, h33, h10, h20, _, h21, _, _⟩ := corr_entries A hA
  have hP3 := principal3_le_per A hA
  have ⟨ht1, ht2⟩ := triangle_bounds A hA
  have hU : 0 ≤ Complex.normSq (A 0 1) + Complex.normSq (A 0 2) + Complex.normSq (A 1 2) := add_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)
  fin_cases k <;>
    simp [Fin.sum_univ_six, Fin.prod_univ_four, chiZ_S3, d_S3, equiv_S3, perm_S3, mkP_0, mkP_1, mkP_2, mkP_3,
      h00, h11, h22, h33, h10, h20, h21, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im] <;>
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im] at hP3 ht1 ht2 hU <;>
    linarith

lemma equiv_D8_val (i : Fin 8) : (equiv_D8 i).val = perm_D8 i := rfl
lemma equiv_A4_val (i : Fin 12) : (equiv_A4 i).val = perm_A4 i := rfl
lemma equiv_S4_val (i : Fin 24) : (equiv_S4 i).val = perm_S4 i := rfl

lemma sum_fin8 (f : Fin 8 → ℂ) : ∑ i : Fin 8, f i = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ + f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩ := by
  have hu : (Finset.univ : Finset (Fin 8)) = ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩] : List (Fin 8)).toFinset := by
    ext x; simp only [Finset.mem_univ, List.mem_toFinset, true_iff]; fin_cases x <;> decide
  rw [hu, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc]

lemma irrep_D8 (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : Corr4 A) (k : Fin 5) :
    (∑ i : Fin 8, (chiZ_D8 k i : ℂ) * ∏ j : Fin 4, A j ((equiv_D8 i).val j)).re ≤
      (d_D8 k : ℝ) * (perC A).re := by
  obtain ⟨h00, h11, h22, h33, h10, h20, h30, h21, h31, h32⟩ := corr_entries A hA
  have hRp := Rplus_le_per A hA
  have hRw := (matching_bounds A hA).2.2.2
  dsimp only at hRp hRw
  have h1 := (scalar_bounds A hA).2.2.2.2.2.2.2.2
  have hp0 : 0 ≤ Complex.normSq (A 0 2) := Complex.normSq_nonneg _
  have hq0 : 0 ≤ Complex.normSq (A 1 3) := Complex.normSq_nonneg _
  have hns1 : 0 ≤ Complex.normSq (A 0 1 * A 2 3 + A 0 3 * star (A 1 2)) := Complex.normSq_nonneg _
  have hns2 : 0 ≤ Complex.normSq (A 0 1 * A 2 3 - A 0 3 * star (A 1 2)) := Complex.normSq_nonneg _
  simp only [Complex.star_def] at hRp hRw hns1 hns2
  fin_cases k
  · have hlhs : (∑ i : Fin 8, (chiZ_D8 0 i : ℂ) * ∏ j : Fin 4, A j ((equiv_D8 i).val j)).re =
        (1 + Complex.normSq (A 0 2)) * (1 + Complex.normSq (A 1 3)) +
        Complex.normSq (A 0 1 * A 2 3 + A 0 3 * star (A 1 2)) := by
      rw [sum_fin8]
      simp only [equiv_D8_val, Fin.prod_univ_four, chiZ_D8, (show (3 : Fin 5).val = 3 from rfl), (show (4 : Fin 5).val = 4 from rfl), perm_D8, mkP, Equiv.coe_fn_mk, Fin.isValue, Fin.reduceEq, Fin.val_zero, Fin.val_one, Fin.val_two, (show (3 : Fin 4).val = 3 from rfl), ne_eq, not_false_eq_true, and_self, ↓reduceDIte, ↓reduceIte,
        h00, h11, h22, h33, h10, h20, h30, h21, h31, h32,
        Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
        zero_mul, one_mul, neg_one_mul, mul_one, mul_zero, zero_add, add_zero]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.re_ofNat, Complex.im_ofNat,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    change (∑ i : Fin 8, (chiZ_D8 0 i : ℂ) * ∏ j : Fin 4, A j ((equiv_D8 i).val j)).re ≤ (d_D8 0 : ℝ) * (perC A).re
    rw [hlhs]; simp only [d_D8, Complex.star_def]; norm_num; linarith
  · have hlhs : (∑ i : Fin 8, (chiZ_D8 1 i : ℂ) * ∏ j : Fin 4, A j ((equiv_D8 i).val j)).re =
        (1 - Complex.normSq (A 0 2)) * (1 - Complex.normSq (A 1 3)) -
        Complex.normSq (A 0 1 * A 2 3 - A 0 3 * star (A 1 2)) := by
      rw [sum_fin8]
      simp only [equiv_D8_val, Fin.prod_univ_four, chiZ_D8, (show (3 : Fin 5).val = 3 from rfl), (show (4 : Fin 5).val = 4 from rfl), perm_D8, mkP, Equiv.coe_fn_mk, Fin.isValue, Fin.reduceEq, Fin.val_zero, Fin.val_one, Fin.val_two, (show (3 : Fin 4).val = 3 from rfl), ne_eq, not_false_eq_true, and_self, ↓reduceDIte, ↓reduceIte,
        h00, h11, h22, h33, h10, h20, h30, h21, h31, h32,
        Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
        zero_mul, one_mul, neg_one_mul, mul_one, mul_zero, zero_add, add_zero]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.re_ofNat, Complex.im_ofNat,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    change (∑ i : Fin 8, (chiZ_D8 1 i : ℂ) * ∏ j : Fin 4, A j ((equiv_D8 i).val j)).re ≤ (d_D8 1 : ℝ) * (perC A).re
    rw [hlhs]; simp only [d_D8, Complex.star_def]; norm_num; linarith
  · have hlhs : (∑ i : Fin 8, (chiZ_D8 2 i : ℂ) * ∏ j : Fin 4, A j ((equiv_D8 i).val j)).re =
        (1 + Complex.normSq (A 0 2)) * (1 + Complex.normSq (A 1 3)) -
        Complex.normSq (A 0 1 * A 2 3 + A 0 3 * star (A 1 2)) := by
      rw [sum_fin8]
      simp only [equiv_D8_val, Fin.prod_univ_four, chiZ_D8, (show (3 : Fin 5).val = 3 from rfl), (show (4 : Fin 5).val = 4 from rfl), perm_D8, mkP, Equiv.coe_fn_mk, Fin.isValue, Fin.reduceEq, Fin.val_zero, Fin.val_one, Fin.val_two, (show (3 : Fin 4).val = 3 from rfl), ne_eq, not_false_eq_true, and_self, ↓reduceDIte, ↓reduceIte,
        h00, h11, h22, h33, h10, h20, h30, h21, h31, h32,
        Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
        zero_mul, one_mul, neg_one_mul, mul_one, mul_zero, zero_add, add_zero]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.re_ofNat, Complex.im_ofNat,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    change (∑ i : Fin 8, (chiZ_D8 2 i : ℂ) * ∏ j : Fin 4, A j ((equiv_D8 i).val j)).re ≤ (d_D8 2 : ℝ) * (perC A).re
    rw [hlhs]; simp only [d_D8, Complex.star_def]; norm_num; linarith
  · have hlhs : (∑ i : Fin 8, (chiZ_D8 3 i : ℂ) * ∏ j : Fin 4, A j ((equiv_D8 i).val j)).re =
        (1 - Complex.normSq (A 0 2)) * (1 - Complex.normSq (A 1 3)) +
        Complex.normSq (A 0 1 * A 2 3 - A 0 3 * star (A 1 2)) := by
      rw [sum_fin8]
      simp only [equiv_D8_val, Fin.prod_univ_four, chiZ_D8, (show (3 : Fin 5).val = 3 from rfl), (show (4 : Fin 5).val = 4 from rfl), perm_D8, mkP, Equiv.coe_fn_mk, Fin.isValue, Fin.reduceEq, Fin.val_zero, Fin.val_one, Fin.val_two, (show (3 : Fin 4).val = 3 from rfl), ne_eq, not_false_eq_true, and_self, ↓reduceDIte, ↓reduceIte,
        h00, h11, h22, h33, h10, h20, h30, h21, h31, h32,
        Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
        zero_mul, one_mul, neg_one_mul, mul_one, mul_zero, zero_add, add_zero]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.re_ofNat, Complex.im_ofNat,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    change (∑ i : Fin 8, (chiZ_D8 3 i : ℂ) * ∏ j : Fin 4, A j ((equiv_D8 i).val j)).re ≤ (d_D8 3 : ℝ) * (perC A).re
    rw [hlhs]; simp only [d_D8, (show (3 : Fin 5).val = 3 from rfl), Complex.star_def]; norm_num; linarith
  · have hlhs : (∑ i : Fin 8, (chiZ_D8 4 i : ℂ) * ∏ j : Fin 4, A j ((equiv_D8 i).val j)).re =
        2 - 2 * (Complex.normSq (A 0 2) * Complex.normSq (A 1 3)) := by
      rw [sum_fin8]
      simp only [equiv_D8_val, Fin.prod_univ_four, chiZ_D8, (show (3 : Fin 5).val = 3 from rfl), (show (4 : Fin 5).val = 4 from rfl), perm_D8, mkP, Equiv.coe_fn_mk, Fin.isValue, Fin.reduceEq, Fin.val_zero, Fin.val_one, Fin.val_two, (show (3 : Fin 4).val = 3 from rfl), ne_eq, not_false_eq_true, and_self, ↓reduceDIte, ↓reduceIte,
        h00, h11, h22, h33, h10, h20, h30, h21, h31, h32,
        Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
        zero_mul, one_mul, neg_one_mul, mul_one, mul_zero, zero_add, add_zero]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
        Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    change (∑ i : Fin 8, (chiZ_D8 4 i : ℂ) * ∏ j : Fin 4, A j ((equiv_D8 i).val j)).re ≤ (d_D8 4 : ℝ) * (perC A).re
    rw [hlhs]; simp only [d_D8, (show (4 : Fin 5).val = 4 from rfl)]; norm_num; nlinarith only [h1, mul_nonneg hp0 hq0]


lemma sum_fin12 (f : Fin 12 → ℂ) : ∑ i : Fin 12, f i = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ + f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩ + f ⟨8, by decide⟩ + f ⟨9, by decide⟩ + f ⟨10, by decide⟩ + f ⟨11, by decide⟩ := by
  have hu : (Finset.univ : Finset (Fin 12)) = ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩] : List (Fin 12)).toFinset := by
    ext x; simp only [Finset.mem_univ, List.mem_toFinset, true_iff]; fin_cases x <;> decide
  rw [hu, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc]

lemma sum_fin24 (f : Fin 24 → ℂ) : ∑ i : Fin 24, f i = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ + f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩ + f ⟨8, by decide⟩ + f ⟨9, by decide⟩ + f ⟨10, by decide⟩ + f ⟨11, by decide⟩ + f ⟨12, by decide⟩ + f ⟨13, by decide⟩ + f ⟨14, by decide⟩ + f ⟨15, by decide⟩ + f ⟨16, by decide⟩ + f ⟨17, by decide⟩ + f ⟨18, by decide⟩ + f ⟨19, by decide⟩ + f ⟨20, by decide⟩ + f ⟨21, by decide⟩ + f ⟨22, by decide⟩ + f ⟨23, by decide⟩ := by
  have hu : (Finset.univ : Finset (Fin 24)) = ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩, ⟨16, by decide⟩, ⟨17, by decide⟩, ⟨18, by decide⟩, ⟨19, by decide⟩, ⟨20, by decide⟩, ⟨21, by decide⟩, ⟨22, by decide⟩, ⟨23, by decide⟩] : List (Fin 24)).toFinset := by
    ext x; simp only [Finset.mem_univ, List.mem_toFinset, true_iff]; fin_cases x <;> decide
  rw [hu, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc]

lemma chiZ_S4_zero (i : Fin 24) : chiZ_S4 0 i = 1 := by revert i; decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma irrep_S4 (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : Corr4 A) (k : Fin 5) :
    (∑ i : Fin 24, (chiZ_S4 k i : ℂ) * ∏ j : Fin 4, A j ((equiv_S4 i).val j)).re ≤
      (d_S4 k : ℝ) * (perC A).re := by
  obtain ⟨h00, h11, h22, h33, h10, h20, h30, h21, h31, h32⟩ := corr_entries A hA
  obtain ⟨hT0, hD0, hDT2, hFl, hFu, h2DT, hmom, h1D, h1⟩ := scalar_bounds A hA
  have hper := (perC_corr A hA).1
  fin_cases k
  · change (∑ i : Fin 24, (chiZ_S4 0 i : ℂ) * ∏ j : Fin 4, A j ((equiv_S4 i).val j)).re ≤ (d_S4 0 : ℝ) * (perC A).re
    have heq : (∑ i : Fin 24, (chiZ_S4 0 i : ℂ) * ∏ j : Fin 4, A j ((equiv_S4 i).val j)) = perC A := by
      simp_rw [chiZ_S4_zero, Int.cast_one, one_mul]; simp only [perC]
      have hbij : Function.Bijective perm_S4 := (Fintype.bijective_iff_injective_and_card perm_S4).mpr ⟨fun i j h => equiv_S4.injective (Subtype.ext h), by simp [Fintype.card_perm, Fintype.card_fin, Nat.factorial]⟩
      simpa [equiv_S4_val] using Equiv.sum_comp (Equiv.ofBijective perm_S4 hbij) (fun σ => ∏ j : Fin 4, A j (σ j))
    rw [heq]; simp [d_S4]
  · change (∑ i : Fin 24, (chiZ_S4 1 i : ℂ) * ∏ j : Fin 4, A j ((equiv_S4 i).val j)).re ≤ (d_S4 1 : ℝ) * (perC A).re
    have hlhs : (∑ i : Fin 24, (chiZ_S4 1 i : ℂ) * ∏ j : Fin 4, A j ((equiv_S4 i).val j)).re =
        1 - (Complex.normSq (A 0 1) + Complex.normSq (A 0 2) + Complex.normSq (A 0 3) +
             Complex.normSq (A 1 2) + Complex.normSq (A 1 3) + Complex.normSq (A 2 3)) +
        (Complex.normSq (A 0 1) * Complex.normSq (A 2 3) + Complex.normSq (A 0 2) * Complex.normSq (A 1 3) +
         Complex.normSq (A 0 3) * Complex.normSq (A 1 2)) +
        2 * (A 0 1 * A 1 2 * star (A 0 2) + A 0 1 * A 1 3 * star (A 0 3) +
             A 0 2 * A 2 3 * star (A 0 3) + A 1 2 * A 2 3 * star (A 1 3)).re -
        2 * (A 0 1 * A 1 2 * A 2 3 * star (A 0 3) + A 0 1 * A 1 3 * star (A 2 3) * star (A 0 2) +
             A 0 2 * star (A 1 2) * A 1 3 * star (A 0 3)).re := by
      rw [sum_fin24]
      simp only [Fin.prod_univ_four, chiZ_S4, (show (3 : Fin 5).val = 3 from rfl), (show (4 : Fin 5).val = 4 from rfl), equiv_S4_val, perm_S4, mkP, Equiv.coe_fn_mk, Fin.isValue, Fin.reduceEq, Fin.val_zero, Fin.val_one, Fin.val_two, (show (3 : Fin 4).val = 3 from rfl), ne_eq, not_false_eq_true, and_self, ↓reduceDIte, ↓reduceIte,
        h00, h11, h22, h33, h10, h20, h30, h21, h31, h32,
        Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
        zero_mul, one_mul, neg_one_mul, mul_one, mul_zero, zero_add, add_zero]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    have hd : (d_S4 1 : ℝ) = 1 := by exact_mod_cast (by decide : d_S4 1 = 1)
    rw [hlhs, hper, hd]
    linarith [hFl, h2DT]
  · change (∑ i : Fin 24, (chiZ_S4 2 i : ℂ) * ∏ j : Fin 4, A j ((equiv_S4 i).val j)).re ≤ (d_S4 2 : ℝ) * (perC A).re
    have hlhs : (∑ i : Fin 24, (chiZ_S4 2 i : ℂ) * ∏ j : Fin 4, A j ((equiv_S4 i).val j)).re =
        3 + (Complex.normSq (A 0 1) + Complex.normSq (A 0 2) + Complex.normSq (A 0 3) +
             Complex.normSq (A 1 2) + Complex.normSq (A 1 3) + Complex.normSq (A 2 3)) -
        (Complex.normSq (A 0 1) * Complex.normSq (A 2 3) + Complex.normSq (A 0 2) * Complex.normSq (A 1 3) +
         Complex.normSq (A 0 3) * Complex.normSq (A 1 2)) -
        2 * (A 0 1 * A 1 2 * A 2 3 * star (A 0 3) + A 0 1 * A 1 3 * star (A 2 3) * star (A 0 2) +
             A 0 2 * star (A 1 2) * A 1 3 * star (A 0 3)).re := by
      rw [sum_fin24]
      simp only [Fin.prod_univ_four, chiZ_S4, (show (3 : Fin 5).val = 3 from rfl), (show (4 : Fin 5).val = 4 from rfl), equiv_S4_val, perm_S4, mkP, Equiv.coe_fn_mk, Fin.isValue, Fin.reduceEq, Fin.val_zero, Fin.val_one, Fin.val_two, (show (3 : Fin 4).val = 3 from rfl), ne_eq, not_false_eq_true, and_self, ↓reduceDIte, ↓reduceIte,
        h00, h11, h22, h33, h10, h20, h30, h21, h31, h32,
        Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
        zero_mul, one_mul, neg_one_mul, mul_one, mul_zero, zero_add, add_zero]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    have hd : (d_S4 2 : ℝ) = 3 := by exact_mod_cast (by decide : d_S4 2 = 3)
    rw [hlhs, hper, hd]
    linarith [hmom, hFl, hDT2]
  · change (∑ i : Fin 24, (chiZ_S4 3 i : ℂ) * ∏ j : Fin 4, A j ((equiv_S4 i).val j)).re ≤ (d_S4 3 : ℝ) * (perC A).re
    have hlhs : (∑ i : Fin 24, (chiZ_S4 3 i : ℂ) * ∏ j : Fin 4, A j ((equiv_S4 i).val j)).re =
        3 - (Complex.normSq (A 0 1) + Complex.normSq (A 0 2) + Complex.normSq (A 0 3) +
             Complex.normSq (A 1 2) + Complex.normSq (A 1 3) + Complex.normSq (A 2 3)) -
        (Complex.normSq (A 0 1) * Complex.normSq (A 2 3) + Complex.normSq (A 0 2) * Complex.normSq (A 1 3) +
         Complex.normSq (A 0 3) * Complex.normSq (A 1 2)) +
        2 * (A 0 1 * A 1 2 * A 2 3 * star (A 0 3) + A 0 1 * A 1 3 * star (A 2 3) * star (A 0 2) +
             A 0 2 * star (A 1 2) * A 1 3 * star (A 0 3)).re := by
      rw [sum_fin24]
      simp only [Fin.prod_univ_four, chiZ_S4, (show (3 : Fin 5).val = 3 from rfl), (show (4 : Fin 5).val = 4 from rfl), equiv_S4_val, perm_S4, mkP, Equiv.coe_fn_mk, Fin.isValue, Fin.reduceEq, Fin.val_zero, Fin.val_one, Fin.val_two, (show (3 : Fin 4).val = 3 from rfl), ne_eq, not_false_eq_true, and_self, ↓reduceDIte, ↓reduceIte,
        h00, h11, h22, h33, h10, h20, h30, h21, h31, h32,
        Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
        zero_mul, one_mul, neg_one_mul, mul_one, mul_zero, zero_add, add_zero]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    have hd : (d_S4 3 : ℝ) = 3 := by exact_mod_cast (by decide : d_S4 3 = 3)
    rw [hlhs, hper, hd]
    have hsq : 0 ≤ (Complex.normSq (A 0 1) + Complex.normSq (A 0 2) + Complex.normSq (A 0 3) + Complex.normSq (A 1 2) + Complex.normSq (A 1 3) + Complex.normSq (A 2 3)) ^ 2 := sq_nonneg _
    linarith [hmom, hFl, hT0, hsq]
  · -- [22]: 2 + 2 D - C <= 2 * perC A
    change (∑ i : Fin 24, (chiZ_S4 4 i : ℂ) * ∏ j : Fin 4, A j ((equiv_S4 i).val j)).re ≤ (d_S4 4 : ℝ) * (perC A).re
    have hlhs : (∑ i : Fin 24, (chiZ_S4 4 i : ℂ) * ∏ j : Fin 4, A j ((equiv_S4 i).val j)).re =
        2 + 2 * (Complex.normSq (A 0 1) * Complex.normSq (A 2 3) + Complex.normSq (A 0 2) * Complex.normSq (A 1 3) +
                 Complex.normSq (A 0 3) * Complex.normSq (A 1 2)) -
        2 * (A 0 1 * A 1 2 * star (A 0 2) + A 0 1 * A 1 3 * star (A 0 3) +
             A 0 2 * A 2 3 * star (A 0 3) + A 1 2 * A 2 3 * star (A 1 3)).re := by
      rw [sum_fin24]
      simp only [Fin.prod_univ_four, chiZ_S4, (show (3 : Fin 5).val = 3 from rfl), (show (4 : Fin 5).val = 4 from rfl), equiv_S4_val, perm_S4, mkP, Equiv.coe_fn_mk, Fin.isValue, Fin.reduceEq, Fin.val_zero, Fin.val_one, Fin.val_two, (show (3 : Fin 4).val = 3 from rfl), ne_eq, not_false_eq_true, and_self, ↓reduceDIte, ↓reduceIte,
        h00, h11, h22, h33, h10, h20, h30, h21, h31, h32,
        Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
        zero_mul, one_mul, neg_one_mul, mul_one, mul_zero, zero_add, add_zero]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    have hd : (d_S4 4 : ℝ) = 2 := by exact_mod_cast (by decide : d_S4 4 = 2)
    rw [hlhs, hper, hd]
    linarith [hmom, hFl, hDT2]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma irrep_A4 (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : Corr4 A) (k : Fin 4) :
    (∑ i : Fin 12, eCast (chiE_A4 k i) * ∏ j : Fin 4, A j ((equiv_A4 i).val j)).re ≤
      (d_A4 k : ℝ) * (perC A).re := by
  obtain ⟨h00, h11, h22, h33, h10, h20, h30, h21, h31, h32⟩ := corr_entries A hA
  obtain ⟨hT0, hD0, hDT2, hFl, hFu, h2DT, hmom, h1D, h1⟩ := scalar_bounds A hA
  have hper := (perC_corr A hA).1
  fin_cases k <;> dsimp only
  · change (∑ i : Fin 12, eCast (chiE_A4 0 i) * ∏ j : Fin 4, A j ((equiv_A4 i).val j)).re ≤ (d_A4 0 : ℝ) * (perC A).re
    have hlhs : (∑ i : Fin 12, eCast (chiE_A4 0 i) * ∏ j : Fin 4, A j ((equiv_A4 i).val j)).re =
        1 + (Complex.normSq (A 0 1) * Complex.normSq (A 2 3) + Complex.normSq (A 0 2) * Complex.normSq (A 1 3) +
             Complex.normSq (A 0 3) * Complex.normSq (A 1 2)) +
        2 * (A 0 1 * A 1 2 * star (A 0 2) + A 0 1 * A 1 3 * star (A 0 3) +
             A 0 2 * A 2 3 * star (A 0 3) + A 1 2 * A 2 3 * star (A 1 3)).re := by
      rw [sum_fin12]
      simp only [Fin.prod_univ_four, chiE_A4, (show (3 : Fin 4).val = 3 from rfl), eCast, equiv_A4_val, perm_A4, mkP, Equiv.coe_fn_mk, Fin.isValue, Fin.reduceEq, Fin.val_zero, Fin.val_one, Fin.val_two, (show (3 : Fin 4).val = 3 from rfl), ne_eq, not_false_eq_true, and_self, ↓reduceDIte, ↓reduceIte,
        h00, h11, h22, h33, h10, h20, h30, h21, h31, h32,
        Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
        zero_mul, one_mul, neg_one_mul, mul_one, mul_zero, zero_add, add_zero]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    have hd : (d_A4 0 : ℝ) = 1 := by exact_mod_cast (by decide : d_A4 0 = 1)
    rw [hlhs, hper, hd]
    linarith [hFl, h2DT]
  · change (∑ i : Fin 12, eCast (chiE_A4 1 i) * ∏ j : Fin 4, A j ((equiv_A4 i).val j)).re ≤ (d_A4 1 : ℝ) * (perC A).re
    have hgap : (perC A).re -
        (∑ i : Fin 12, eCast (chiE_A4 1 i) * ∏ j : Fin 4, A j ((equiv_A4 i).val j)).re =
        c0_a4 (A 0 1) (A 0 2) (A 1 2) + qKq_a4 (A 0 1) (A 0 2) (A 1 2) (A 0 3) (A 1 3) (A 2 3) := by
      rw [hper]
      rw [sum_fin12]
      simp only [Fin.prod_univ_four, chiE_A4, (show (3 : Fin 4).val = 3 from rfl), eCast, equiv_A4_val, perm_A4, mkP, Equiv.coe_fn_mk, Fin.isValue, Fin.reduceEq, Fin.val_zero, Fin.val_one, Fin.val_two, (show (3 : Fin 4).val = 3 from rfl), ne_eq, not_false_eq_true, and_self, ↓reduceDIte, ↓reduceIte,
        h00, h11, h22, h33, h10, h20, h30, h21, h31, h32,
        Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul, one_mul, neg_one_mul, mul_one, mul_zero, zero_add, add_zero]
      simp only [c0_a4, qKq_a4, ω_sq_re, ω_sq_im, ω_re, ω_im, Complex.normSq_apply,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
        Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    have hfv := four_vector_ineq (A 0 1) (A 0 2) (A 1 2) (A 0 3) (A 1 3) (A 2 3) (corr_quad A hA)
    have hd : (d_A4 1 : ℝ) = 1 := by exact_mod_cast (by decide : d_A4 1 = 1)
    rw [hd]; linarith
  · change (∑ i : Fin 12, eCast (chiE_A4 2 i) * ∏ j : Fin 4, A j ((equiv_A4 i).val j)).re ≤ (d_A4 2 : ℝ) * (perC A).re
    let A' := permMat (Equiv.swap 0 1) A
    have hA' : Corr4 A' := permMat_corr _ A hA
    have hfv := four_vector_ineq (A' 0 1) (A' 0 2) (A' 1 2) (A' 0 3) (A' 1 3) (A' 2 3) (corr_quad A' hA')
    have hgap : (perC A).re -
        (∑ i : Fin 12, eCast (chiE_A4 2 i) * ∏ j : Fin 4, A j ((equiv_A4 i).val j)).re =
        c0_a4 (A' 0 1) (A' 0 2) (A' 1 2) + qKq_a4 (A' 0 1) (A' 0 2) (A' 1 2) (A' 0 3) (A' 1 3) (A' 2 3) := by
      rw [← perC_permMat (Equiv.swap 0 1) A, (perC_corr A' hA').1]
      rw [sum_fin12]
      simp only [A', permMat, Fin.prod_univ_four, chiE_A4, (show (3 : Fin 4).val = 3 from rfl), eCast, equiv_A4_val, perm_A4, mkP, Equiv.coe_fn_mk, Fin.isValue, Fin.reduceEq, Fin.val_zero, Fin.val_one, Fin.val_two, (show (3 : Fin 4).val = 3 from rfl), ne_eq, not_false_eq_true, and_self, ↓reduceDIte, ↓reduceIte,
        Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne, Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true,
        h00, h11, h22, h33, h10, h20, h30, h21, h31, h32,
        Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul, one_mul, neg_one_mul, mul_one, mul_zero, zero_add, add_zero]
      simp only [c0_a4, qKq_a4, ω_sq_re, ω_sq_im, ω_re, ω_im, Complex.normSq_apply,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
        Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    have hd : (d_A4 2 : ℝ) = 1 := by exact_mod_cast (by decide : d_A4 2 = 1)
    rw [hd]; linarith
  · change (∑ i : Fin 12, eCast (chiE_A4 3 i) * ∏ j : Fin 4, A j ((equiv_A4 i).val j)).re ≤ (d_A4 3 : ℝ) * (perC A).re
    have hlhs : (∑ i : Fin 12, eCast (chiE_A4 3 i) * ∏ j : Fin 4, A j ((equiv_A4 i).val j)).re =
        3 - (Complex.normSq (A 0 1) * Complex.normSq (A 2 3) + Complex.normSq (A 0 2) * Complex.normSq (A 1 3) +
             Complex.normSq (A 0 3) * Complex.normSq (A 1 2)) := by
      rw [sum_fin12]
      simp only [Fin.prod_univ_four, chiE_A4, (show (3 : Fin 4).val = 3 from rfl), eCast, equiv_A4_val, perm_A4, mkP, Equiv.coe_fn_mk, Fin.isValue, Fin.reduceEq, Fin.val_zero, Fin.val_one, Fin.val_two, (show (3 : Fin 4).val = 3 from rfl), ne_eq, not_false_eq_true, and_self, ↓reduceDIte, ↓reduceIte,
        h00, h11, h22, h33, h10, h20, h30, h21, h31, h32,
        Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
        zero_mul, one_mul, neg_one_mul, mul_one, mul_zero, zero_add, add_zero]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    rw [hlhs]; simp only [d_A4, Fin.val_zero, Fin.val_one, Fin.val_two, (show (3 : Fin 4).val = 3 from rfl)]; norm_num; linarith

-- ============================================================
-- Section 5: Transport, correlation reduction, classification
-- ============================================================

def conjSub (τ : Equiv.Perm (Fin 4)) (H : Subgroup (Equiv.Perm (Fin 4))) :
    Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {g | τ⁻¹ * g * τ ∈ H}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change τ⁻¹ * (a * b) * τ ∈ H
    have : τ⁻¹ * (a * b) * τ = (τ⁻¹ * a * τ) * (τ⁻¹ * b * τ) := by group
    rw [this]; exact H.mul_mem ha hb
  inv_mem' := by
    intro a ha
    change τ⁻¹ * a⁻¹ * τ ∈ H
    have : τ⁻¹ * a⁻¹ * τ = (τ⁻¹ * a * τ)⁻¹ := by group
    rw [this]; exact H.inv_mem ha

lemma bound_conj_transport (τ : Equiv.Perm (Fin 4))
    (H G : Subgroup (Equiv.Perm (Fin 4))) [Fintype ↥H] [Fintype ↥G]
    (hGH : G = conjSub τ H)
    (hH : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ H V) (A : Matrix (Fin 4) (Fin 4) ℂ),
      Corr4 A →
      (generalizedMatrixFunction H (reprChar V ρ) A).re ≤
        (LinearMap.trace ℂ V (ρ (1 : H)) * perC A).re)
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : Corr4 A) :
    (generalizedMatrixFunction G (reprChar V ρ) A).re ≤
      (LinearMap.trace ℂ V (ρ (1 : G)) * perC A).re := by
  let φ : H →* G :=
    { toFun := fun h => ⟨τ * h.val * τ⁻¹, by rw [hGH]; change τ⁻¹ * (τ * h.val * τ⁻¹) * τ ∈ H; simpa [mul_assoc] using h.property⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := fun a b => by apply Subtype.ext; simp [mul_assoc] }
  let ρ' : Representation ℂ H V := ρ.comp φ
  have hspec := hH V ρ' (permMat τ A) (permMat_corr τ A hA)
  rw [perC_permMat] at hspec
  have hdim : ρ' (1 : H) = ρ (1 : G) := by show ρ (φ 1) = ρ 1; rw [map_one]
  rw [hdim] at hspec
  let hbij : H ≃ G :=
    ⟨φ, fun g => ⟨τ⁻¹ * g.val * τ, by have hg : g.val ∈ conjSub τ H := hGH ▸ g.property; exact hg⟩,
     fun h => Subtype.ext (by simp [φ, mul_assoc]),
     fun g => Subtype.ext (by simp [φ, mul_assoc])⟩
  have hgmf : generalizedMatrixFunction H (reprChar V ρ') (permMat τ A) =
      generalizedMatrixFunction G (reprChar V ρ) A := by
    simp only [generalizedMatrixFunction, reprChar, ρ']
    rw [← Equiv.sum_comp hbij]
    apply Finset.sum_congr rfl; intro h _
    simp only [hbij, Equiv.coe_fn_mk, MonoidHom.comp_apply, permMat, φ]
    congr 1
    rw [← Equiv.prod_comp τ.symm]
    apply Finset.prod_congr rfl; intro i _
    simp [Equiv.Perm.mul_apply]
  rw [hgmf] at hspec; exact hspec

lemma bound_of_corr (G : Subgroup (Equiv.Perm (Fin 4))) [Fintype ↥G]
    (hcorr : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V) (A : Matrix (Fin 4) (Fin 4) ℂ),
      Corr4 A →
      (generalizedMatrixFunction G (reprChar V ρ) A).re ≤
        (LinearMap.trace ℂ V (ρ (1 : G)) * perC A).re)
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : IsHermitianPSD A) :
    (LinearMap.trace ℂ V (ρ (1 : G)) * perC A).re ≥
      (generalizedMatrixFunction G (reprChar V ρ) A).re := by
  -- Check if any diagonal entry is 0
  by_cases hpos : ∀ i : Fin 4, 0 < (A i i).re
  · let s : Fin 4 → ℝ := fun i => Real.sqrt (A i i).re
    have hs_pos : ∀ i, 0 < s i := fun i => Real.sqrt_pos.mpr (hpos i)
    have hs_sq : ∀ i, s i * s i = (A i i).re := fun i => Real.mul_self_sqrt (le_of_lt (hpos i))
    have hdiag_real : ∀ i, A i i = ((A i i).re : ℂ) := by
      intro i
      have hi : (A i i).im = 0 := by
        have := congrArg Complex.im (congrFun (congrFun hA.1 i) i)
        simp [Matrix.conjTranspose_apply] at this; linarith
      apply Complex.ext <;> simp [hi]
    let C : Matrix (Fin 4) (Fin 4) ℂ := fun i j => A i j / ((s i : ℂ) * (s j : ℂ))
    have hC_corr : Corr4 C := by
      refine ⟨⟨?_, ?_⟩, fun i => ?_⟩
      · ext i j
        have hji : star (A j i) = A i j := by
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA.1 i) j
        change star (A j i / ((s j : ℂ) * (s i : ℂ))) = A i j / ((s i : ℂ) * (s j : ℂ))
        simp only [star_div₀, star_mul', Complex.star_def, Complex.conj_ofReal, hji, mul_comm (s i : ℂ)]
      · intro x
        let y : Fin 4 → ℂ := fun i => x i / (s i : ℂ)
        have ht := hA.2 y
        have heq : star x ⬝ᵥ C.mulVec x = star y ⬝ᵥ A.mulVec y := by
          simp only [dotProduct, Matrix.mulVec, C, y, Pi.star_apply]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _
          simp only [star_div₀, Complex.star_def, Complex.conj_ofReal]
          ring
        rw [heq]; exact ht
      · change A i i / ((s i : ℂ) * (s i : ℂ)) = 1; rw [hdiag_real i]
        have hsc : (s i : ℂ) * (s i : ℂ) = ((A i i).re : ℂ) := by exact_mod_cast hs_sq i
        rw [hsc]; exact div_self (Complex.ofReal_ne_zero.mpr (ne_of_gt (hpos i)))
    let P : ℝ := ∏ i : Fin 4, s i ^ 2
    have hP0 : 0 ≤ P := Finset.prod_nonneg fun i _ => sq_nonneg _
    have hprod_scale : ∀ σ : Equiv.Perm (Fin 4),
        ∏ i : Fin 4, A i (σ i) = (P : ℂ) * ∏ i : Fin 4, C i (σ i) := by
      intro σ
      have h1 : ∀ i : Fin 4, A i (σ i) = ((s i : ℂ) * (s (σ i) : ℂ)) * C i (σ i) := by
        intro i; simp only [C]
        have hne : (s i : ℂ) * (s (σ i) : ℂ) ≠ 0 :=
          mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (hs_pos i)))
            (Complex.ofReal_ne_zero.mpr (ne_of_gt (hs_pos (σ i))))
        have h1' : (s i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hs_pos i))
        have h2' : (s (σ i) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hs_pos (σ i)))
        field_simp [h1', h2']
      simp_rw [h1, Finset.prod_mul_distrib]
      congr 1
      rw [Equiv.prod_comp σ (fun i => (s i : ℂ)), ← Finset.prod_mul_distrib]
      simp only [P, Complex.ofReal_prod, Complex.ofReal_mul, sq]
    have hper : perC A = (P : ℂ) * perC C := by
      simp only [perC, hprod_scale, ← Finset.mul_sum]
    have hgmf : generalizedMatrixFunction G (reprChar V ρ) A =
        (P : ℂ) * generalizedMatrixFunction G (reprChar V ρ) C := by
      simp only [generalizedMatrixFunction, hprod_scale, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro σ _; ring
    have hc := hcorr V ρ C hC_corr
    rw [hper, hgmf]
    have hmul1 : ((P : ℂ) * generalizedMatrixFunction G (reprChar V ρ) C).re =
        P * (generalizedMatrixFunction G (reprChar V ρ) C).re := by simp [Complex.mul_re]
    have hmul2 : (LinearMap.trace ℂ V (ρ (1 : G)) * ((P : ℂ) * perC C)).re =
        P * (LinearMap.trace ℂ V (ρ (1 : G)) * perC C).re := by
      rw [show LinearMap.trace ℂ V (ρ (1 : G)) * ((P : ℂ) * perC C) =
        (P : ℂ) * (LinearMap.trace ℂ V (ρ (1 : G)) * perC C) by ring]
      simp [Complex.mul_re]
    rw [hmul1, hmul2]; exact mul_le_mul_of_nonneg_left hc hP0
  · push Not at hpos
    obtain ⟨i0, hi0⟩ := hpos
    have hrow0 : ∀ j : Fin 4, A i0 j = 0 := by
      intro j
      have hdiag0 : A i0 i0 = 0 := by
        have him : (A i0 i0).im = 0 := by
          have := congrArg Complex.im (congrFun (congrFun hA.1 i0) i0)
          simp [Matrix.conjTranspose_apply] at this; linarith
        have hre_nn : 0 ≤ (A i0 i0).re := by
          let x : Fin 4 → ℂ := fun k => if k = i0 then 1 else 0
          have := hA.2 x; simpa [dotProduct, Matrix.mulVec, x] using this
        apply Complex.ext <;> simp [him] <;> linarith
      by_cases hji : j = i0
      · subst hji; exact hdiag0
      · by_contra hne
        have hpos_j : 0 ≤ (A j j).re := by
          let x : Fin 4 → ℂ := fun k => if k = j then 1 else 0
          have := hA.2 x; simpa [dotProduct, Matrix.mulVec, x] using this
        have hj_real : A j j = ((A j j).re : ℂ) := by
          have him : (A j j).im = 0 := by
            have := congrArg Complex.im (congrFun (congrFun hA.1 j) j)
            simp [Matrix.conjTranspose_apply] at this; linarith
          apply Complex.ext <;> simp [him]
        have hconj : A j i0 = star (A i0 j) := by
          simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hA.1 j) i0).symm
        let t : ℝ := ((A j j).re + 1) / Complex.normSq (A i0 j)
        let x : Fin 4 → ℂ := fun k => if k = i0 then -(t : ℂ) * A i0 j else if k = j then 1 else 0
        have ht := hA.2 x
        have heq : (star x ⬝ᵥ A.mulVec x).re = (A j j).re - 2 * t * Complex.normSq (A i0 j) := by
          have hx_sum : ∀ f : Fin 4 → ℂ, (∀ k, k ≠ i0 → k ≠ j → f k = 0) → ∑ k, f k = f i0 + f j :=
            fun f hf => Finset.sum_eq_add i0 j (Ne.symm hji) (fun k _ hk => hf k hk.1 hk.2) (by intro h; exact absurd (Finset.mem_univ i0) h) (by intro h; exact absurd (Finset.mem_univ j) h)
          simp only [dotProduct, Matrix.mulVec, x, Pi.star_apply]
          rw [hx_sum _ (fun k hk1 hk2 => by simp [hk1, hk2]),
              hx_sum _ (fun k hk1 hk2 => by simp [hk1, hk2]),
              hx_sum _ (fun k hk1 hk2 => by simp [hk1, hk2])]
          rw [hdiag0, hconj, hj_real]
          simp only [hji, Ne.symm hji, ↓reduceIte, Complex.normSq_apply,
            Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
          ring
        rw [heq] at ht
        have hns : 0 < Complex.normSq (A i0 j) := Complex.normSq_pos.mpr hne
        have hmul : t * Complex.normSq (A i0 j) = (A j j).re + 1 := div_mul_cancel₀ _ (ne_of_gt hns)
        have hj0 : 0 ≤ (A j j).re := by
          have h := hA.2 (fun k => if k = j then 1 else 0)
          have he : star (fun k => if k = j then (1 : ℂ) else 0) ⬝ᵥ A.mulVec (fun k => if k = j then 1 else 0) = A j j := by simp [dotProduct, Matrix.mulVec]
          rw [he, hj_real] at h; simpa using h
        linarith
    have hper0 : perC A = 0 := by
      apply Finset.sum_eq_zero; intro σ _
      exact Finset.prod_eq_zero (Finset.mem_univ i0) (hrow0 (σ i0))
    have hgmf0 : generalizedMatrixFunction G (reprChar V ρ) A = 0 := by
      apply Finset.sum_eq_zero; intro σ _
      rw [Finset.prod_eq_zero (Finset.mem_univ i0) (hrow0 (σ.val i0)), mul_zero]
    simp [hper0, hgmf0]

-- Classify every subgroup G of S_4 as conjugate to one of the 11 canonical subgroups!
-- Using pure finite enumeration of ALL 30 subgroups (verified by `decide` in < 1s? Wait: do structural proof!).
lemma card_dvd_24 (G : Subgroup (Equiv.Perm (Fin 4))) [Fintype ↥G] : Fintype.card ↥G ∣ 24 := by
  have := Subgroup.card_subgroup_dvd_card G
  simpa [Fintype.card_perm, Fintype.card_fin, Nat.factorial] using this

lemma perm_S4_mul_code : ∀ a b : Fin 24, pcode (perm_S4 (mul_S4 a b)) = pcode (perm_S4 a * perm_S4 b) := by decide
lemma perm_S4_inv_code : ∀ a : Fin 24, pcode (perm_S4 (inv_S4 a)) = pcode (perm_S4 a)⁻¹ := by decide
lemma perm_S4_mul_eq (a b : Fin 24) : perm_S4 (mul_S4 a b) = perm_S4 a * perm_S4 b := perm_eq_of_pcode_eq (perm_S4_mul_code a b)
lemma perm_S4_inv_eq (a : Fin 24) : perm_S4 (inv_S4 a) = (perm_S4 a)⁻¹ := perm_eq_of_pcode_eq (perm_S4_inv_code a)
lemma perm_S4_zero_eq : perm_S4 ⟨0, by decide⟩ = 1 := perm_eq_of_pcode_eq (by decide)
def conj_S4 (j k : Fin 24) : Fin 24 := mul_S4 (mul_S4 (inv_S4 j) k) j
lemma perm_S4_conj (j k : Fin 24) : perm_S4 (conj_S4 j k) = (perm_S4 j)⁻¹ * perm_S4 k * perm_S4 j := by
  simp only [conj_S4, perm_S4_mul_eq, perm_S4_inv_eq]

lemma perm_S4_pow2_eq (a : Fin 24) (h : mul_S4 a a = ⟨0, by decide⟩) : perm_S4 a ^ 2 = 1 := by
  rw [sq, ← perm_S4_mul_eq, h, perm_S4_zero_eq]
lemma perm_S4_pow3_eq (a : Fin 24) (h : mul_S4 (mul_S4 a a) a = ⟨0, by decide⟩) : perm_S4 a ^ 3 = 1 := by
  rw [show perm_S4 a ^ 3 = perm_S4 a * perm_S4 a * perm_S4 a by rw [pow_succ, pow_two],
      ← perm_S4_mul_eq, ← perm_S4_mul_eq, h, perm_S4_zero_eq]
lemma perm_S4_pow4_eq (a : Fin 24) (h : mul_S4 (mul_S4 (mul_S4 a a) a) a = ⟨0, by decide⟩) : perm_S4 a ^ 4 = 1 := by
  rw [show perm_S4 a ^ 4 = perm_S4 a * perm_S4 a * perm_S4 a * perm_S4 a by rw [pow_succ, pow_succ, pow_two],
      ← perm_S4_mul_eq, ← perm_S4_mul_eq, ← perm_S4_mul_eq, h, perm_S4_zero_eq]

lemma perm_S4_inj : Function.Injective perm_S4 := fun i j h => equiv_S4.injective (Subtype.ext h)

lemma surj_perm_S4 (x : Equiv.Perm (Fin 4)) : ∃ k : Fin 24, perm_S4 k = x :=
  ((Fintype.bijective_iff_injective_and_card perm_S4).mpr
    ⟨fun i j h => equiv_S4.injective (Subtype.ext h),
     by simp [Fintype.card_perm, Fintype.card_fin, Nat.factorial]⟩).2 x

lemma hS4_all_codes : ∀ k : Fin 24, pcode (perm_S4 k) ∈ codes_S4 := by decide
def in_C2t (k : Fin 24) : Bool := match k.val with | 0 => true | 6 => true | _ => false
lemma pcode_in_C2t_iff : ∀ k : Fin 24, pcode (perm_S4 k) ∈ codes_C2t ↔ in_C2t k = true := by decide

def in_C2d (k : Fin 24) : Bool := match k.val with | 0 => true | 7 => true | _ => false
lemma pcode_in_C2d_iff : ∀ k : Fin 24, pcode (perm_S4 k) ∈ codes_C2d ↔ in_C2d k = true := by decide

def in_C3 (k : Fin 24) : Bool := match k.val with | 0 => true | 8 => true | 12 => true | _ => false
lemma pcode_in_C3_iff : ∀ k : Fin 24, pcode (perm_S4 k) ∈ codes_C3 ↔ in_C3 k = true := by decide

def in_C4 (k : Fin 24) : Bool := match k.val with | 0 => true | 9 => true | 16 => true | 18 => true | _ => false
lemma pcode_in_C4_iff : ∀ k : Fin 24, pcode (perm_S4 k) ∈ codes_C4 ↔ in_C4 k = true := by decide

def in_V4n (k : Fin 24) : Bool := match k.val with | 0 => true | 7 => true | 16 => true | 23 => true | _ => false
lemma pcode_in_V4n_iff : ∀ k : Fin 24, pcode (perm_S4 k) ∈ codes_V4n ↔ in_V4n k = true := by decide

def in_V4d (k : Fin 24) : Bool := match k.val with | 0 => true | 1 => true | 6 => true | 7 => true | _ => false
lemma pcode_in_V4d_iff : ∀ k : Fin 24, pcode (perm_S4 k) ∈ codes_V4d ↔ in_V4d k = true := by decide

def in_S3 (k : Fin 24) : Bool := match k.val with | 0 => true | 2 => true | 6 => true | 8 => true | 12 => true | 14 => true | _ => false
lemma pcode_in_S3_iff : ∀ k : Fin 24, pcode (perm_S4 k) ∈ codes_S3 ↔ in_S3 k = true := by decide

def in_D8 (k : Fin 24) : Bool := match k.val with | 0 => true | 5 => true | 7 => true | 9 => true | 14 => true | 16 => true | 18 => true | 23 => true | _ => false
lemma pcode_in_D8_iff : ∀ k : Fin 24, pcode (perm_S4 k) ∈ codes_D8 ↔ in_D8 k = true := by decide

def in_A4 (k : Fin 24) : Bool := match k.val with | 0 => true | 3 => true | 4 => true | 7 => true | 8 => true | 11 => true | 12 => true | 15 => true | 16 => true | 19 => true | 20 => true | 23 => true | _ => false
lemma pcode_in_A4_iff : ∀ k : Fin 24, pcode (perm_S4 k) ∈ codes_A4 ↔ in_A4 k = true := by decide

def witC2t (a : Fin 24) : Fin 24 := match a.val with | 1 => ⟨16, by decide⟩ | 2 => ⟨8, by decide⟩ | 5 => ⟨10, by decide⟩ | 6 => ⟨0, by decide⟩ | 14 => ⟨2, by decide⟩ | 21 => ⟨4, by decide⟩ | _ => ⟨0, by decide⟩
def witC2d (a : Fin 24) : Fin 24 := match a.val with | 7 => ⟨0, by decide⟩ | 16 => ⟨2, by decide⟩ | 23 => ⟨4, by decide⟩ | _ => ⟨0, by decide⟩
def witC3 (a : Fin 24) : Fin 24 := match a.val with | 3 => ⟨9, by decide⟩ | 4 => ⟨9, by decide⟩ | 8 => ⟨0, by decide⟩ | 11 => ⟨1, by decide⟩ | 12 => ⟨0, by decide⟩ | 15 => ⟨3, by decide⟩ | 19 => ⟨1, by decide⟩ | 20 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
def witC4 (a : Fin 24) : Fin 24 := match a.val with | 9 => ⟨0, by decide⟩ | 10 => ⟨1, by decide⟩ | 13 => ⟨1, by decide⟩ | 17 => ⟨2, by decide⟩ | 18 => ⟨0, by decide⟩ | 22 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩
def witV4d (a b : Fin 24) : Fin 24 := match a.val, b.val with | 1, 6 => ⟨0, by decide⟩ | 1, 7 => ⟨0, by decide⟩ | 2, 21 => ⟨4, by decide⟩ | 2, 23 => ⟨4, by decide⟩ | 5, 14 => ⟨2, by decide⟩ | 5, 16 => ⟨2, by decide⟩ | 6, 1 => ⟨0, by decide⟩ | 6, 7 => ⟨0, by decide⟩ | 7, 1 => ⟨0, by decide⟩ | 7, 6 => ⟨0, by decide⟩ | 14, 5 => ⟨2, by decide⟩ | 14, 16 => ⟨2, by decide⟩ | 16, 5 => ⟨2, by decide⟩ | 16, 14 => ⟨2, by decide⟩ | 21, 2 => ⟨4, by decide⟩ | 21, 23 => ⟨4, by decide⟩ | 23, 2 => ⟨4, by decide⟩ | 23, 21 => ⟨4, by decide⟩ | _, _ => ⟨0, by decide⟩
def witS3 (a b : Fin 24) : Fin 24 := match a.val, b.val with | 3, 1 => ⟨9, by decide⟩ | 3, 2 => ⟨9, by decide⟩ | 3, 5 => ⟨9, by decide⟩ | 4, 1 => ⟨9, by decide⟩ | 4, 2 => ⟨9, by decide⟩ | 4, 5 => ⟨9, by decide⟩ | 8, 2 => ⟨0, by decide⟩ | 8, 6 => ⟨0, by decide⟩ | 8, 14 => ⟨0, by decide⟩ | 11, 5 => ⟨1, by decide⟩ | 11, 6 => ⟨1, by decide⟩ | 11, 21 => ⟨1, by decide⟩ | 12, 2 => ⟨0, by decide⟩ | 12, 6 => ⟨0, by decide⟩ | 12, 14 => ⟨0, by decide⟩ | 15, 1 => ⟨3, by decide⟩ | 15, 14 => ⟨3, by decide⟩ | 15, 21 => ⟨3, by decide⟩ | 19, 5 => ⟨1, by decide⟩ | 19, 6 => ⟨1, by decide⟩ | 19, 21 => ⟨1, by decide⟩ | 20, 1 => ⟨3, by decide⟩ | 20, 14 => ⟨3, by decide⟩ | 20, 21 => ⟨3, by decide⟩ | _, _ => ⟨0, by decide⟩
def witD8 (a b : Fin 24) : Fin 24 := match a.val, b.val with | 9, 5 => ⟨0, by decide⟩ | 9, 7 => ⟨0, by decide⟩ | 9, 14 => ⟨0, by decide⟩ | 9, 23 => ⟨0, by decide⟩ | 10, 2 => ⟨1, by decide⟩ | 10, 7 => ⟨1, by decide⟩ | 10, 16 => ⟨1, by decide⟩ | 10, 21 => ⟨1, by decide⟩ | 13, 2 => ⟨1, by decide⟩ | 13, 7 => ⟨1, by decide⟩ | 13, 16 => ⟨1, by decide⟩ | 13, 21 => ⟨1, by decide⟩ | 17, 1 => ⟨2, by decide⟩ | 17, 6 => ⟨2, by decide⟩ | 17, 16 => ⟨2, by decide⟩ | 17, 23 => ⟨2, by decide⟩ | 18, 5 => ⟨0, by decide⟩ | 18, 7 => ⟨0, by decide⟩ | 18, 14 => ⟨0, by decide⟩ | 18, 23 => ⟨0, by decide⟩ | 22, 1 => ⟨2, by decide⟩ | 22, 6 => ⟨2, by decide⟩ | 22, 16 => ⟨2, by decide⟩ | 22, 23 => ⟨2, by decide⟩ | _, _ => ⟨0, by decide⟩
def witA4x (a : Fin 24) : Fin 24 := match a.val with | 0 => ⟨0, by decide⟩ | 3 => ⟨0, by decide⟩ | 4 => ⟨0, by decide⟩ | 7 => ⟨0, by decide⟩ | 8 => ⟨0, by decide⟩ | 11 => ⟨0, by decide⟩ | 12 => ⟨0, by decide⟩ | 15 => ⟨0, by decide⟩ | 16 => ⟨0, by decide⟩ | 19 => ⟨0, by decide⟩ | 20 => ⟨0, by decide⟩ | 23 => ⟨0, by decide⟩ | _ => ⟨0, by decide⟩
def witA4y (a : Fin 24) : Fin 24 := match a.val with | 0 => ⟨0, by decide⟩ | 3 => ⟨4, by decide⟩ | 4 => ⟨3, by decide⟩ | 7 => ⟨17, by decide⟩ | 8 => ⟨12, by decide⟩ | 11 => ⟨19, by decide⟩ | 12 => ⟨8, by decide⟩ | 15 => ⟨20, by decide⟩ | 16 => ⟨9, by decide⟩ | 19 => ⟨11, by decide⟩ | 20 => ⟨15, by decide⟩ | 23 => ⟨10, by decide⟩ | _ => ⟨0, by decide⟩
def O2_list : List (Fin 24) := [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩]
lemma mem_O2_list : ∀ x : Fin 24, x ≠ ⟨0, by decide⟩ → mul_S4 x x = ⟨0, by decide⟩ → x ∈ O2_list := by decide

lemma hdec2_bool_eq : ∀ a : Fin 24, a ≠ ⟨0, by decide⟩ → mul_S4 a a = ⟨0, by decide⟩ →
    (∀ k : Fin 24, (k = ⟨0, by decide⟩ ∨ k = a) ↔ in_C2t (conj_S4 (witC2t a) k) = true) ∨
    (∀ k : Fin 24, (k = ⟨0, by decide⟩ ∨ k = a) ↔ in_C2d (conj_S4 (witC2d a) k) = true) := by decide
lemma hdec2_S4 (a : Fin 24) (ha0 : a ≠ ⟨0, by decide⟩) (ha2 : mul_S4 a a = ⟨0, by decide⟩) :
    (∃ j : Fin 24, ∀ k : Fin 24, (k = ⟨0, by decide⟩ ∨ k = a) ↔ pcode (perm_S4 (conj_S4 j k)) ∈ codes_C2t) ∨
    (∃ j : Fin 24, ∀ k : Fin 24, (k = ⟨0, by decide⟩ ∨ k = a) ↔ pcode (perm_S4 (conj_S4 j k)) ∈ codes_C2d) := by
  rcases hdec2_bool_eq a ha0 ha2 with h | h
  · left; exact ⟨witC2t a, fun k => (h k).trans (pcode_in_C2t_iff _).symm⟩
  · right; exact ⟨witC2d a, fun k => (h k).trans (pcode_in_C2d_iff _).symm⟩
lemma hsq_ne_of_cube_eq_self : ∀ x : Fin 24, mul_S4 (mul_S4 x x) x = x → mul_S4 x x = ⟨0, by decide⟩ := by decide
lemma hord3_of_not_124 : ∀ a : Fin 24, a ≠ ⟨0, by decide⟩ → mul_S4 a a ≠ ⟨0, by decide⟩ →
    mul_S4 (mul_S4 (mul_S4 a a) a) a ≠ ⟨0, by decide⟩ → mul_S4 (mul_S4 a a) a = ⟨0, by decide⟩ := by decide
lemma hcard3_S4 : ∀ a : Fin 24, a ≠ ⟨0, by decide⟩ → mul_S4 (mul_S4 a a) a = ⟨0, by decide⟩ →
    (({⟨0, by decide⟩, a, mul_S4 a a} : Finset (Fin 24)).card = 3) := by
  have hne : ∀ a : Fin 24, a ≠ ⟨0, by decide⟩ → mul_S4 (mul_S4 a a) a = ⟨0, by decide⟩ →
      ⟨0, by decide⟩ ≠ a ∧ ⟨0, by decide⟩ ≠ mul_S4 a a ∧ a ≠ mul_S4 a a := by decide
  intro a h1 h2; obtain ⟨p1, p2, p3⟩ := hne a h1 h2
  rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨p1, p2⟩), Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact p3), Finset.card_singleton]
lemma hdecC3_bool_eq : ∀ a : Fin 24, a ≠ ⟨0, by decide⟩ → mul_S4 (mul_S4 a a) a = ⟨0, by decide⟩ →
    ∀ k : Fin 24, (k = ⟨0, by decide⟩ ∨ k = a ∨ k = mul_S4 a a) ↔ in_C3 (conj_S4 (witC3 a) k) = true := by decide
lemma hdecC3_S4 (a : Fin 24) (ha0 : a ≠ ⟨0, by decide⟩) (ha3 : mul_S4 (mul_S4 a a) a = ⟨0, by decide⟩) :
    ∃ j : Fin 24, ∀ k : Fin 24, (k = ⟨0, by decide⟩ ∨ k = a ∨ k = mul_S4 a a) ↔
      pcode (perm_S4 (conj_S4 j k)) ∈ codes_C3 :=
  ⟨witC3 a, fun k => (hdecC3_bool_eq a ha0 ha3 k).trans (pcode_in_C3_iff _).symm⟩
lemma hcard4_S4 : ∀ a : Fin 24, mul_S4 a a ≠ ⟨0, by decide⟩ → mul_S4 (mul_S4 a a) a ≠ ⟨0, by decide⟩ →
    (({⟨0, by decide⟩, a, mul_S4 a a, mul_S4 (mul_S4 a a) a} : Finset (Fin 24)).card = 4) := by
  have hne : ∀ a : Fin 24, mul_S4 a a ≠ ⟨0, by decide⟩ → mul_S4 (mul_S4 a a) a ≠ ⟨0, by decide⟩ →
      ⟨0, by decide⟩ ≠ a ∧ ⟨0, by decide⟩ ≠ mul_S4 a a ∧ ⟨0, by decide⟩ ≠ mul_S4 (mul_S4 a a) a ∧
      a ≠ mul_S4 a a ∧ a ≠ mul_S4 (mul_S4 a a) a ∧ mul_S4 a a ≠ mul_S4 (mul_S4 a a) a := by decide
  intro a h1 h2; obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hne a h1 h2
  rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨p1, p2, p3⟩),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨p4, p5⟩),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact p6), Finset.card_singleton]
lemma hdecC4_bool_eq : ∀ a : Fin 24, mul_S4 a a ≠ ⟨0, by decide⟩ → mul_S4 (mul_S4 a a) a ≠ ⟨0, by decide⟩ →
    ∀ k : Fin 24, (k = ⟨0, by decide⟩ ∨ k = a ∨ k = mul_S4 a a ∨ k = mul_S4 (mul_S4 a a) a) ↔
      in_C4 (conj_S4 (witC4 a) k) = true := by decide
lemma hdecC4_S4 (a : Fin 24) (ha2 : mul_S4 a a ≠ ⟨0, by decide⟩) (ha3 : mul_S4 (mul_S4 a a) a ≠ ⟨0, by decide⟩) :
    ∃ j : Fin 24, ∀ k : Fin 24, (k = ⟨0, by decide⟩ ∨ k = a ∨ k = mul_S4 a a ∨ k = mul_S4 (mul_S4 a a) a) ↔
      pcode (perm_S4 (conj_S4 j k)) ∈ codes_C4 :=
  ⟨witC4 a, fun k => (hdecC4_bool_eq a ha2 ha3 k).trans (pcode_in_C4_iff _).symm⟩
lemma hcardV_S4 : ∀ a b : Fin 24, a ≠ ⟨0, by decide⟩ → b ≠ ⟨0, by decide⟩ → b ≠ a →
    mul_S4 a a = ⟨0, by decide⟩ → mul_S4 b b = ⟨0, by decide⟩ →
    (({⟨0, by decide⟩, a, b, mul_S4 a b} : Finset (Fin 24)).card = 4) := by
  have hne : ∀ a b : Fin 24, a ≠ ⟨0, by decide⟩ → b ≠ ⟨0, by decide⟩ → b ≠ a →
      mul_S4 a a = ⟨0, by decide⟩ → mul_S4 b b = ⟨0, by decide⟩ →
      ⟨0, by decide⟩ ≠ a ∧ ⟨0, by decide⟩ ≠ b ∧ ⟨0, by decide⟩ ≠ mul_S4 a b ∧
      a ≠ b ∧ a ≠ mul_S4 a b ∧ b ≠ mul_S4 a b := by decide
  intro a b h1 h2 h3 h4 h5; obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hne a b h1 h2 h3 h4 h5
  rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨p1, p2, p3⟩),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨p4, p5⟩),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact p6), Finset.card_singleton]
def hdecV_bool : Bool := (List.finRange 24).all fun a => (List.finRange 24).all fun b =>
  if a.val ≠ 0 ∧ b.val ≠ 0 ∧ b ≠ a ∧ (mul_S4 a a).val = 0 ∧ (mul_S4 b b).val = 0 ∧ (mul_S4 (mul_S4 a b) (mul_S4 a b)).val = 0 then
    ((List.finRange 24).all fun k => decide ((k.val = 0 ∨ k = a ∨ k = b ∨ k = mul_S4 a b) ↔ in_V4n k = true)) ||
    ((List.finRange 24).all fun k => decide ((k.val = 0 ∨ k = a ∨ k = b ∨ k = mul_S4 a b) ↔ in_V4d (conj_S4 (witV4d a b) k) = true))
  else true
lemma hdecV_bool_eq : hdecV_bool = true := by decide
lemma hdecV_S4 (a b : Fin 24) (ha0 : a ≠ ⟨0, by decide⟩) (hb0 : b ≠ ⟨0, by decide⟩) (hba : b ≠ a)
    (ha2 : mul_S4 a a = ⟨0, by decide⟩) (hb2 : mul_S4 b b = ⟨0, by decide⟩) (hab2 : mul_S4 (mul_S4 a b) (mul_S4 a b) = ⟨0, by decide⟩) :
    (∀ k : Fin 24, (k = ⟨0, by decide⟩ ∨ k = a ∨ k = b ∨ k = mul_S4 a b) ↔ pcode (perm_S4 k) ∈ codes_V4n) ∨
    (∃ j : Fin 24, ∀ k : Fin 24, (k = ⟨0, by decide⟩ ∨ k = a ∨ k = b ∨ k = mul_S4 a b) ↔ pcode (perm_S4 (conj_S4 j k)) ∈ codes_V4d) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp hdecV_bool_eq a (List.mem_finRange a)) b (List.mem_finRange b)
  have hcond : a.val ≠ 0 ∧ b.val ≠ 0 ∧ b ≠ a ∧ (mul_S4 a a).val = 0 ∧ (mul_S4 b b).val = 0 ∧ (mul_S4 (mul_S4 a b) (mul_S4 a b)).val = 0 :=
    ⟨fun e => ha0 (Fin.ext e), fun e => hb0 (Fin.ext e), hba, congrArg Fin.val ha2, congrArg Fin.val hb2, congrArg Fin.val hab2⟩
  rw [if_pos hcond, Bool.or_eq_true] at h
  rcases h with hn | hd
  · left; intro k
    have hk := of_decide_eq_true (List.all_eq_true.mp hn k (List.mem_finRange k))
    exact Iff.trans (by simpa only [Fin.ext_iff, Fin.val_zero] using hk) (pcode_in_V4n_iff k).symm
  · right; refine ⟨witV4d a b, fun k => ?_⟩
    have hk := of_decide_eq_true (List.all_eq_true.mp hd k (List.mem_finRange k))
    exact Iff.trans (by simpa only [Fin.ext_iff, Fin.val_zero] using hk) (pcode_in_V4d_iff _).symm
lemma h4p_S4 : ∀ a : Fin 24, mul_S4 (mul_S4 a a) a ≠ ⟨0, by decide⟩ → mul_S4 a a ≠ ⟨0, by decide⟩ →
    mul_S4 (mul_S4 (mul_S4 a a) a) a = ⟨0, by decide⟩ := by decide
def hbad_inv_bool : Bool := O2_list.all fun a => O2_list.all fun b => O2_list.all fun c =>
  if b ≠ a ∧ c ≠ a ∧ c ≠ b ∧ c ≠ mul_S4 a b then
    decide ((mul_S4 (mul_S4 a b) (mul_S4 a b)).val ≠ 0 ∨
            (mul_S4 (mul_S4 a c) (mul_S4 a c)).val ≠ 0 ∨
            (mul_S4 (mul_S4 b c) (mul_S4 b c)).val ≠ 0 ∨
            (mul_S4 (mul_S4 (mul_S4 a b) c) (mul_S4 (mul_S4 a b) c)).val ≠ 0)
  else true
lemma hbad_inv_bool_eq : hbad_inv_bool = true := by decide
lemma hbad_inv_S4 :
    ∀ a ∈ O2_list, ∀ b ∈ O2_list, ∀ c ∈ O2_list,
      b ≠ a → c ≠ a → c ≠ b → c ≠ mul_S4 a b →
      mul_S4 (mul_S4 a b) (mul_S4 a b) ≠ ⟨0, by decide⟩ ∨
      mul_S4 (mul_S4 a c) (mul_S4 a c) ≠ ⟨0, by decide⟩ ∨
      mul_S4 (mul_S4 b c) (mul_S4 b c) ≠ ⟨0, by decide⟩ ∨
      mul_S4 (mul_S4 (mul_S4 a b) c) (mul_S4 (mul_S4 a b) c) ≠ ⟨0, by decide⟩ := by
  intro a ha b hb c hc hba hca hcb hcab
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hbad_inv_bool_eq a ha) b hb) c hc
  rw [if_pos ⟨hba, hca, hcb, hcab⟩, decide_eq_true_eq] at h
  rcases h with h1 | h2 | h3 | h4
  · left; exact fun e => h1 (congrArg Fin.val e)
  · right; left; exact fun e => h2 (congrArg Fin.val e)
  · right; right; left; exact fun e => h3 (congrArg Fin.val e)
  · right; right; right; exact fun e => h4 (congrArg Fin.val e)
def s3list (a b : Fin 24) : List (Fin 24) := [⟨0, by decide⟩, a, mul_S4 a a, b, mul_S4 b a, mul_S4 b (mul_S4 a a)]
def gen12list (a b : Fin 24) : List (Fin 24) := [⟨0, by decide⟩, a, mul_S4 a a, b, mul_S4 a b, mul_S4 b a,
  mul_S4 (mul_S4 a a) b, mul_S4 b (mul_S4 a a), mul_S4 (mul_S4 a b) a, mul_S4 (mul_S4 b a) b,
  mul_S4 (mul_S4 a b) (mul_S4 a a), mul_S4 (mul_S4 a b) (mul_S4 a b)]
def hdecS3_bool : Bool := (List.finRange 24).all fun a => (List.finRange 24).all fun b =>
  if a.val ≠ 0 ∧ (mul_S4 (mul_S4 a a) a).val = 0 ∧ b.val ≠ 0 ∧ b ≠ a ∧ b ≠ mul_S4 a a ∧
     ((mul_S4 (mul_S4 b b) b).val = 0 ∨ (mul_S4 b b).val = 0) then
    ((List.finRange 24).all fun k => !(in_S3 (conj_S4 (witS3 a b) k)) || decide (k ∈ s3list a b)) ||
    decide (7 ≤ (gen12list a b).dedup.length)
  else true
lemma hdecS3_bool_eq : hdecS3_bool = true := by decide
private lemma list_toFinset_card_eq_dedup_len (l : List (Fin 24)) :
    l.toFinset.card = l.dedup.length := by
  have hset : l.toFinset = l.dedup.toFinset := by
    ext x; simp only [List.mem_toFinset, List.mem_dedup]
  rw [hset, List.toFinset_card_of_nodup (List.nodup_dedup l)]
lemma hdecS3_S4 (a b : Fin 24) (ha0 : a ≠ ⟨0, by decide⟩) (ha3 : mul_S4 (mul_S4 a a) a = ⟨0, by decide⟩)
    (hb0 : b ≠ ⟨0, by decide⟩) (hba : b ≠ a) (hba2 : b ≠ mul_S4 a a)
    (hno4b : mul_S4 (mul_S4 b b) b = ⟨0, by decide⟩ ∨ mul_S4 b b = ⟨0, by decide⟩) :
    (∃ j : Fin 24, ∀ k : Fin 24, pcode (perm_S4 (conj_S4 j k)) ∈ codes_S3 →
      k ∈ ({⟨0, by decide⟩, a, mul_S4 a a, b, mul_S4 b a, mul_S4 b (mul_S4 a a)} : Finset (Fin 24))) ∨
    (7 ≤ ({⟨0, by decide⟩, a, mul_S4 a a, b, mul_S4 a b, mul_S4 b a,
          mul_S4 (mul_S4 a a) b, mul_S4 b (mul_S4 a a),
          mul_S4 (mul_S4 a b) a, mul_S4 (mul_S4 b a) b,
          mul_S4 (mul_S4 a b) (mul_S4 a a), mul_S4 (mul_S4 a b) (mul_S4 a b)} : Finset (Fin 24)).card) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp hdecS3_bool_eq a (List.mem_finRange a)) b (List.mem_finRange b)
  have hcond : a.val ≠ 0 ∧ (mul_S4 (mul_S4 a a) a).val = 0 ∧ b.val ≠ 0 ∧ b ≠ a ∧ b ≠ mul_S4 a a ∧
      ((mul_S4 (mul_S4 b b) b).val = 0 ∨ (mul_S4 b b).val = 0) :=
    ⟨fun e => ha0 (Fin.ext e), congrArg Fin.val ha3, fun e => hb0 (Fin.ext e), hba, hba2,
     hno4b.imp (congrArg Fin.val) (congrArg Fin.val)⟩
  rw [if_pos hcond, Bool.or_eq_true] at h
  rcases h with hs3 | h7
  · left; refine ⟨witS3 a b, fun k hk => ?_⟩
    have hm := List.all_eq_true.mp hs3 k (List.mem_finRange k)
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hm
    have hin : in_S3 (conj_S4 (witS3 a b) k) = true := (pcode_in_S3_iff _).mp hk
    have hmem := hm.resolve_left (by simp [hin])
    simpa [s3list] using hmem
  · right
    have hle : 7 ≤ (gen12list a b).dedup.length := of_decide_eq_true h7
    have hcard : (gen12list a b).toFinset.card = (gen12list a b).dedup.length := list_toFinset_card_eq_dedup_len (gen12list a b)
    have heq : (gen12list a b).toFinset = ({⟨0, by decide⟩, a, mul_S4 a a, b, mul_S4 a b, mul_S4 b a,
          mul_S4 (mul_S4 a a) b, mul_S4 b (mul_S4 a a),
          mul_S4 (mul_S4 a b) a, mul_S4 (mul_S4 b a) b,
          mul_S4 (mul_S4 a b) (mul_S4 a a), mul_S4 (mul_S4 a b) (mul_S4 a b)} : Finset (Fin 24)) := by
      ext x; simp only [gen12list, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
    rw [← heq, hcard]; exact hle
def d8list (a b : Fin 24) : List (Fin 24) := [⟨0, by decide⟩, a, mul_S4 a a, mul_S4 (mul_S4 a a) a,
  b, mul_S4 a b, mul_S4 (mul_S4 a a) b, mul_S4 (mul_S4 (mul_S4 a a) a) b]
def hdecD8_bool : Bool := (List.finRange 24).all fun a => (List.finRange 24).all fun b =>
  if (mul_S4 a a).val ≠ 0 ∧ (mul_S4 (mul_S4 a a) a).val ≠ 0 ∧ b.val ≠ 0 ∧ b ≠ a ∧ b ≠ mul_S4 a a ∧ b ≠ mul_S4 (mul_S4 a a) a ∧
     (mul_S4 (mul_S4 b b) b).val ≠ 0 then
    ((List.finRange 24).all fun k => !(in_D8 (conj_S4 (witD8 a b) k)) || decide (k ∈ d8list a b)) ||
    decide ((mul_S4 (mul_S4 (mul_S4 a b) (mul_S4 a b)) (mul_S4 a b)).val = 0 ∧ (mul_S4 a b).val ≠ 0) ||
    decide ((mul_S4 (mul_S4 (mul_S4 (mul_S4 a a) b) (mul_S4 (mul_S4 a a) b)) (mul_S4 (mul_S4 a a) b)).val = 0 ∧ (mul_S4 (mul_S4 a a) b).val ≠ 0) ||
    decide ((mul_S4 (mul_S4 (mul_S4 (mul_S4 a b) a) (mul_S4 (mul_S4 a b) a)) (mul_S4 (mul_S4 a b) a)).val = 0 ∧ (mul_S4 (mul_S4 a b) a).val ≠ 0)
  else true
lemma hdecD8_bool_eq : hdecD8_bool = true := by decide
lemma hdecD8_S4 (a b : Fin 24) (ha2 : mul_S4 a a ≠ ⟨0, by decide⟩) (ha3 : mul_S4 (mul_S4 a a) a ≠ ⟨0, by decide⟩)
    (hb0 : b ≠ ⟨0, by decide⟩) (hba : b ≠ a) (hba2 : b ≠ mul_S4 a a) (hba3 : b ≠ mul_S4 (mul_S4 a a) a)
    (hb3 : mul_S4 (mul_S4 b b) b ≠ ⟨0, by decide⟩) :
    (∃ j : Fin 24, ∀ k : Fin 24, pcode (perm_S4 (conj_S4 j k)) ∈ codes_D8 →
      k ∈ ({⟨0, by decide⟩, a, mul_S4 a a, mul_S4 (mul_S4 a a) a,
            b, mul_S4 a b, mul_S4 (mul_S4 a a) b, mul_S4 (mul_S4 (mul_S4 a a) a) b} : Finset (Fin 24))) ∨
    (mul_S4 (mul_S4 (mul_S4 a b) (mul_S4 a b)) (mul_S4 a b) = ⟨0, by decide⟩ ∧ mul_S4 a b ≠ ⟨0, by decide⟩) ∨
    (mul_S4 (mul_S4 (mul_S4 (mul_S4 a a) b) (mul_S4 (mul_S4 a a) b)) (mul_S4 (mul_S4 a a) b) = ⟨0, by decide⟩ ∧ mul_S4 (mul_S4 a a) b ≠ ⟨0, by decide⟩) ∨
    (mul_S4 (mul_S4 (mul_S4 (mul_S4 a b) a) (mul_S4 (mul_S4 a b) a)) (mul_S4 (mul_S4 a b) a) = ⟨0, by decide⟩ ∧ mul_S4 (mul_S4 a b) a ≠ ⟨0, by decide⟩) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp hdecD8_bool_eq a (List.mem_finRange a)) b (List.mem_finRange b)
  have hcond : (mul_S4 a a).val ≠ 0 ∧ (mul_S4 (mul_S4 a a) a).val ≠ 0 ∧ b.val ≠ 0 ∧ b ≠ a ∧ b ≠ mul_S4 a a ∧ b ≠ mul_S4 (mul_S4 a a) a ∧ (mul_S4 (mul_S4 b b) b).val ≠ 0 :=
    ⟨fun e => ha2 (Fin.ext e), fun e => ha3 (Fin.ext e), fun e => hb0 (Fin.ext e), hba, hba2, hba3, fun e => hb3 (Fin.ext e)⟩
  rw [if_pos hcond] at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ((hd8 | h1) | h2) | h3
  · left; refine ⟨witD8 a b, fun k hk => ?_⟩
    have hm := List.all_eq_true.mp hd8 k (List.mem_finRange k)
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hm
    have hin : in_D8 (conj_S4 (witD8 a b) k) = true := (pcode_in_D8_iff _).mp hk
    simpa [d8list] using hm.resolve_left (by simp [hin])
  · right; left; exact ⟨Fin.ext h1.1, fun e => h1.2 (congrArg Fin.val e)⟩
  · right; right; left; exact ⟨Fin.ext h2.1, fun e => h2.2 (congrArg Fin.val e)⟩
  · right; right; right; exact ⟨Fin.ext h3.1, fun e => h3.2 (congrArg Fin.val e)⟩
lemma hA4_gen_bool : ∀ k : Fin 24, in_A4 k = true →
    k = mul_S4 (mul_S4 (witA4x k) (witA4x k)) (mul_S4 (witA4y k) (witA4y k)) := by decide
lemma hA4_gen_S4 (k : Fin 24) (hk : pcode (perm_S4 k) ∈ codes_A4) :
    ∃ x y : Fin 24, k = mul_S4 (mul_S4 x x) (mul_S4 y y) :=
  ⟨witA4x k, witA4y k, hA4_gen_bool k ((pcode_in_A4_iff k).mp hk)⟩

lemma card4_le {α : Type*} [DecidableEq α] (a b c d : α) : ({a, b, c, d} : Finset α).card ≤ 4 :=
  calc ({a, b, c, d} : Finset α).card ≤ ({b, c, d} : Finset α).card + 1 := Finset.card_insert_le _ _
    _ ≤ ({c, d} : Finset α).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
    _ ≤ ({d} : Finset α).card + 1 + 1 + 1 := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
    _ = 4 := by simp
lemma card3_le {α : Type*} [DecidableEq α] (a b c : α) : ({a, b, c} : Finset α).card ≤ 3 :=
  calc ({a, b, c} : Finset α).card ≤ ({b, c} : Finset α).card + 1 := Finset.card_insert_le _ _
    _ ≤ ({c} : Finset α).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
    _ = 3 := by simp

lemma classify_s4 (G : Subgroup (Equiv.Perm (Fin 4))) [Fintype ↥G] :
    (G = conjSub 1 sub_1) ∨
    (∃ τ, G = conjSub τ sub_C2t) ∨
    (∃ τ, G = conjSub τ sub_C2d) ∨
    (∃ τ, G = conjSub τ sub_C3) ∨
    (∃ τ, G = conjSub τ sub_C4) ∨
    (G = conjSub 1 sub_V4n) ∨
    (∃ τ, G = conjSub τ sub_V4d) ∨
    (∃ τ, G = conjSub τ sub_S3) ∨
    (∃ τ, G = conjSub τ sub_D8) ∨
    (G = conjSub 1 sub_A4) ∨
    (G = conjSub 1 sub_S4) := by
  classical
  let S : Finset (Fin 24) := Finset.univ.filter (fun k => perm_S4 k ∈ G)
  have hmem_S : ∀ k : Fin 24, k ∈ S ↔ perm_S4 k ∈ G := fun k => by simp [S]
  have h1S : (⟨0, by decide⟩ : Fin 24) ∈ S := by rw [hmem_S, perm_S4_zero_eq]; exact G.one_mem
  have hmulS : ∀ a b : Fin 24, a ∈ S → b ∈ S → mul_S4 a b ∈ S := by
    intro a b ha hb; rw [hmem_S] at ha hb ⊢; rw [perm_S4_mul_eq]; exact G.mul_mem ha hb
  have hcard_eq : S.card = Fintype.card ↥G := by
    rw [← Fintype.card_coe]
    refine Fintype.card_of_bijective (f := fun x : ↥S => (⟨perm_S4 x.val, (hmem_S x.val).mp x.property⟩ : ↥G)) ⟨?_, ?_⟩
    · intro a b h; apply Subtype.ext; apply equiv_S4.injective; apply Subtype.ext; change perm_S4 a.val = perm_S4 b.val; exact congrArg Subtype.val h
    · intro ⟨g, hg⟩; obtain ⟨k, rfl⟩ := surj_perm_S4 g; exact ⟨⟨k, (hmem_S k).mpr hg⟩, rfl⟩
  have hG_eq : ∀ (H : Subgroup (Equiv.Perm (Fin 4))) (τ : Equiv.Perm (Fin 4)),
      (∀ k : Fin 24, k ∈ S ↔ τ⁻¹ * perm_S4 k * τ ∈ H) → G = conjSub τ H := by
    intro H τ hiff; ext g; obtain ⟨k, rfl⟩ := surj_perm_S4 g
    exact (hmem_S k).symm.trans (hiff k)
  have hsub_eq : ∀ (H : Subgroup (Equiv.Perm (Fin 4))) (τ : Equiv.Perm (Fin 4)) [Fintype ↥H],
      (∀ k : Fin 24, τ⁻¹ * perm_S4 k * τ ∈ H → k ∈ S) → Fintype.card ↥H = S.card →
      G = conjSub τ H := by
    intro H τ _ hsub hcs
    let T : Finset (Fin 24) := Finset.univ.filter (fun k => τ⁻¹ * perm_S4 k * τ ∈ H)
    have hTS : T ⊆ S := fun k hk => hsub k (by simpa [T] using hk)
    have hTcard : T.card = Fintype.card ↥H := by
      rw [← Fintype.card_coe]
      refine Fintype.card_of_bijective (f := fun x : ↥T => (⟨τ⁻¹ * perm_S4 x.val * τ, (Finset.mem_filter.mp x.property).2⟩ : ↥H)) ⟨?_, ?_⟩
      · intro a b h; apply Subtype.ext
        exact perm_S4_inj (mul_left_cancel (mul_right_cancel (congrArg Subtype.val h)))
      · intro ⟨h, hh⟩; obtain ⟨k, hk⟩ := surj_perm_S4 (τ * h * τ⁻¹)
        exact ⟨⟨k, by simp [T, hk, mul_assoc, hh]⟩, Subtype.ext (by simp [hk, mul_assoc])⟩
    have hTeq : T = S := Finset.eq_of_subset_of_card_le hTS (by omega)
    exact hG_eq H τ fun k => by rw [← hTeq]; simp [T]
  have not_ord_coprime : ∀ (a : Fin 24) (haS : a ∈ S) (m k : ℕ), Nat.gcd m k = 1 →
      S.card = k → (⟨perm_S4 a, (hmem_S a).mp haS⟩ : G) ^ m = 1 → a = ⟨0, by decide⟩ := by
    intro a haS m k hcop hSk hpow
    have hd : orderOf (⟨perm_S4 a, (hmem_S a).mp haS⟩ : G) ∣ k := by
      rw [← hSk, hcard_eq]; exact orderOf_dvd_card
    have h1d : orderOf (⟨perm_S4 a, (hmem_S a).mp haS⟩ : G) ∣ m := orderOf_dvd_of_pow_eq_one hpow
    have h1 : orderOf (⟨perm_S4 a, (hmem_S a).mp haS⟩ : G) = 1 :=
      Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd h1d hd)
    have hval : perm_S4 a = 1 := congrArg Subtype.val (orderOf_eq_one_iff.mp h1)
    exact perm_S4_inj (by rw [hval, perm_S4_zero_eq])
  have hdvd : S.card ∣ 24 := by rw [hcard_eq]; exact card_dvd_24 G
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨⟨0, by decide⟩, h1S⟩
  have hcases : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 ∨
      S.card = 6 ∨ S.card = 8 ∨ S.card = 12 ∨ S.card = 24 := by
    have := Nat.le_of_dvd (by norm_num) hdvd; interval_cases S.card <;> omega
  rcases hcases with hc1 | hc2 | hc3 | hc4 | hc6 | hc8 | hc12 | hc24
  · left; refine hsub_eq sub_1 1 (fun k hk => ?_) (by rw [hc1, Fintype.card_congr equiv_1.symm, Fintype.card_fin])
    have hmk : mem_1 (perm_S4 k) = true := by simpa [mul_assoc, sub_1] using hk
    obtain ⟨i, hi⟩ := (mem_1_iff (perm_S4 k)).mp hmk
    fin_cases i
    have hk1 : perm_S4 k = 1 := hi.symm.trans (perm_eq_of_pcode_eq (by decide))
    have hk0 : k = ⟨0, by decide⟩ := perm_S4_inj (by rw [hk1, perm_S4_zero_eq])
    rw [hk0]; exact h1S
  · have hex : ∃ a ∈ S, a ≠ ⟨0, by decide⟩ := by
      by_contra h; push Not at h
      have := Finset.card_le_card (show S ⊆ {⟨0, by decide⟩} from fun x hx => by simp [h x hx]); simp [hc2] at this
    obtain ⟨a, haS, ha0⟩ := hex
    have hS_eq : S = {⟨0, by decide⟩, a} := by
      symm; refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair (Ne.symm ha0), hc2])
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have ha2 : mul_S4 a a = ⟨0, by decide⟩ := by
      have hmem : mul_S4 a a ∈ S := hmulS a a haS haS
      rw [hS_eq] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h0 | hsame
      · exact h0
      · exfalso; apply ha0
        have h1 : perm_S4 a * perm_S4 a = perm_S4 a := by rw [← perm_S4_mul_eq, hsame]
        have h2 : perm_S4 a = 1 := mul_left_cancel (by rw [mul_one]; exact h1)
        exact perm_S4_inj (by rw [h2, perm_S4_zero_eq])
    rcases hdec2_S4 a ha0 ha2 with ⟨j, hj⟩ | ⟨j, hj⟩
    · right; left; refine ⟨perm_S4 j, hG_eq sub_C2t (perm_S4 j) fun k => ?_⟩
      rw [hS_eq]; simp only [Finset.mem_insert, Finset.mem_singleton]
      rw [← perm_S4_conj]; exact (hj k).trans (by simp [sub_C2t, mem_C2t])
    · right; right; left; refine ⟨perm_S4 j, hG_eq sub_C2d (perm_S4 j) fun k => ?_⟩
      rw [hS_eq]; simp only [Finset.mem_insert, Finset.mem_singleton]
      rw [← perm_S4_conj]; exact (hj k).trans (by simp [sub_C2d, mem_C2d])
  · have hex : ∃ a ∈ S, a ≠ ⟨0, by decide⟩ := by
      by_contra h; push Not at h
      have := Finset.card_le_card (show S ⊆ {⟨0, by decide⟩} from fun x hx => by simp [h x hx]); simp [hc3] at this
    obtain ⟨a, haS, ha0⟩ := hex
    have hord3 : mul_S4 (mul_S4 a a) a = ⟨0, by decide⟩ := by
      have hne2 : mul_S4 a a ≠ ⟨0, by decide⟩ := fun h2 => ha0
        (not_ord_coprime a haS 2 3 (by decide) hc3 (Subtype.ext (perm_S4_pow2_eq a h2)))
      exact hord3_of_not_124 a ha0 hne2 fun h4 => ha0
        (not_ord_coprime a haS 4 3 (by decide) hc3 (Subtype.ext (perm_S4_pow4_eq a h4)))
    have hS_eq : S = {⟨0, by decide⟩, a, mul_S4 a a} := by
      symm; refine Finset.eq_of_subset_of_card_le ?_ (by rw [hc3]; exact le_of_eq (hcard3_S4 a ha0 hord3).symm)
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact h1S
      · exact haS
      · exact hmulS a a haS haS
    obtain ⟨j, hj⟩ := hdecC3_S4 a ha0 hord3
    right; right; right; left; refine ⟨perm_S4 j, hG_eq sub_C3 (perm_S4 j) fun k => ?_⟩
    rw [hS_eq]; simp only [Finset.mem_insert, Finset.mem_singleton]
    rw [← perm_S4_conj]; exact (hj k).trans (by simp [sub_C3, mem_C3])
  · have hno3 : ∀ a ∈ S, a ≠ ⟨0, by decide⟩ → mul_S4 (mul_S4 a a) a ≠ ⟨0, by decide⟩ :=
      fun a haS ha0 h3 => ha0 (not_ord_coprime a haS 3 4 (by decide) hc4 (Subtype.ext (perm_S4_pow3_eq a h3)))
    by_cases h4 : ∃ a ∈ S, mul_S4 a a ≠ ⟨0, by decide⟩
    · obtain ⟨a, haS, ha2⟩ := h4
      have ha0 : a ≠ ⟨0, by decide⟩ := by intro h; subst h; exact ha2 (by decide)
      have hS_eq : S = {⟨0, by decide⟩, a, mul_S4 a a, mul_S4 (mul_S4 a a) a} := by
        symm; refine Finset.eq_of_subset_of_card_le ?_ (by rw [hc4]; exact le_of_eq (hcard4_S4 a ha2 (hno3 a haS ha0)).symm)
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact h1S
        · exact haS
        · exact hmulS a a haS haS
        · exact hmulS _ a (hmulS a a haS haS) haS
      obtain ⟨j, hj⟩ := hdecC4_S4 a ha2 (hno3 a haS ha0)
      right; right; right; right; left; refine ⟨perm_S4 j, hG_eq sub_C4 (perm_S4 j) fun k => ?_⟩
      rw [hS_eq]; simp only [Finset.mem_insert, Finset.mem_singleton]
      rw [← perm_S4_conj]; exact (hj k).trans (by simp [sub_C4, mem_C4])
    · push Not at h4
      have hex_a : ∃ a ∈ S, a ≠ ⟨0, by decide⟩ := by
        by_contra h; push Not at h
        have := Finset.card_le_card (show S ⊆ {⟨0, by decide⟩} from fun x hx => by simp [h x hx]); simp [hc4] at this
      obtain ⟨a, haS, ha0⟩ := hex_a
      have hex_b : ∃ b ∈ S, b ≠ ⟨0, by decide⟩ ∧ b ≠ a := by
        by_contra h; push Not at h
        have hsub : S ⊆ {⟨0, by decide⟩, a} := fun x hx => by
          by_cases h0 : x = ⟨0, by decide⟩
          · simp [h0]
          · simp [h x hx h0]
        have := Finset.card_le_card hsub; have := Finset.card_insert_le (⟨0, by decide⟩ : Fin 24) {a}; simp [hc4] at *; omega
      obtain ⟨b, hbS, hb0, hba⟩ := hex_b
      have hS_eq : S = {⟨0, by decide⟩, a, b, mul_S4 a b} := by
        symm; refine Finset.eq_of_subset_of_card_le ?_ (by rw [hc4]; exact le_of_eq (hcardV_S4 a b ha0 hb0 hba (h4 a haS) (h4 b hbS)).symm)
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact h1S
        · exact haS
        · exact hbS
        · exact hmulS a b haS hbS
      rcases hdecV_S4 a b ha0 hb0 hba (h4 a haS) (h4 b hbS) (h4 _ (hmulS a b haS hbS)) with hv4n | ⟨j, hj⟩
      · right; right; right; right; right; left; refine hG_eq sub_V4n 1 fun k => ?_
        rw [hS_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, inv_one, one_mul, mul_one]
        exact (hv4n k).trans (by simp [sub_V4n, mem_V4n])
      · right; right; right; right; right; right; left; refine ⟨perm_S4 j, hG_eq sub_V4d (perm_S4 j) fun k => ?_⟩
        rw [hS_eq]; simp only [Finset.mem_insert, Finset.mem_singleton]
        rw [← perm_S4_conj]; exact (hj k).trans (by simp [sub_V4d, mem_V4d])
  · have hno4 : ∀ a ∈ S, mul_S4 (mul_S4 a a) a = ⟨0, by decide⟩ ∨ mul_S4 a a = ⟨0, by decide⟩ := by
      intro a haS; by_contra h; push Not at h
      have h4p := h4p_S4 a h.1 h.2
      have hord : orderOf (⟨perm_S4 a, (hmem_S a).mp haS⟩ : G) ∣ 4 := orderOf_dvd_of_pow_eq_one (Subtype.ext (perm_S4_pow4_eq a h4p))
      have hd : orderOf (⟨perm_S4 a, (hmem_S a).mp haS⟩ : G) ∣ 6 := by rw [← hc6, hcard_eq]; exact orderOf_dvd_card
      have h2d : orderOf (⟨perm_S4 a, (hmem_S a).mp haS⟩ : G) ∣ 2 := (show Nat.gcd 4 6 = 2 by decide) ▸ Nat.dvd_gcd hord hd
      have hsq : (⟨perm_S4 a, (hmem_S a).mp haS⟩ : G) ^ 2 = 1 := by
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp h2d with ho1 | ho2
        · rw [orderOf_eq_one_iff.mp ho1, one_pow]
        · rw [← ho2]; exact pow_orderOf_eq_one _
      have hv : perm_S4 a * perm_S4 a = 1 := by simpa [sq] using congrArg Subtype.val hsq
      exact h.2 (perm_S4_inj (by rw [perm_S4_mul_eq, hv, perm_S4_zero_eq]))
    have hex3 : ∃ a ∈ S, a ≠ ⟨0, by decide⟩ ∧ mul_S4 (mul_S4 a a) a = ⟨0, by decide⟩ := by
      by_contra h; push Not at h
      have hall2 : ∀ a ∈ S, mul_S4 a a = ⟨0, by decide⟩ := fun a ha => by
        by_cases h0 : a = ⟨0, by decide⟩
        · subst h0; decide
        · exact (hno4 a ha).resolve_left (fun h3 => h a ha h0 h3)
      have hex_a : ∃ a ∈ S, a ≠ ⟨0, by decide⟩ := by
        by_contra h'; push Not at h'
        have := Finset.card_le_card (show S ⊆ {⟨0, by decide⟩} from fun x hx => by simp [h' x hx]); simp [hc6] at this
      obtain ⟨a, haS, ha0⟩ := hex_a
      have hex_b : ∃ b ∈ S, b ≠ ⟨0, by decide⟩ ∧ b ≠ a := by
        by_contra h'; push Not at h'
        have hsub : S ⊆ {⟨0, by decide⟩, a} := fun x hx => by
          by_cases hx0 : x = ⟨0, by decide⟩
          · simp [hx0]
          · simp [h' x hx hx0]
        have := Finset.card_le_card hsub; have := Finset.card_insert_le (⟨0, by decide⟩ : Fin 24) {a}; simp [hc6] at *; omega
      obtain ⟨b, hbS, hb0, hba⟩ := hex_b
      have hex_c : ∃ c ∈ S, c ≠ ⟨0, by decide⟩ ∧ c ≠ a ∧ c ≠ b ∧ c ≠ mul_S4 a b := by
        by_contra h'; push Not at h'
        have hsub : S ⊆ {⟨0, by decide⟩, a, b, mul_S4 a b} := fun x hx => by
          by_cases hx0 : x = ⟨0, by decide⟩; · simp [hx0]
          by_cases hxa : x = a; · simp [hxa]
          by_cases hxb : x = b; · simp [hxb]
          simp [h' x hx hx0 hxa hxb]
        have := Finset.card_le_card hsub; have := card4_le (⟨0, by decide⟩ : Fin 24) a b (mul_S4 a b); omega
      obtain ⟨c, hcS, hc0, hca, hcb, hcab⟩ := hex_c
      rcases hbad_inv_S4 a (mem_O2_list a ha0 (hall2 a haS)) b (mem_O2_list b hb0 (hall2 b hbS)) c (mem_O2_list c hc0 (hall2 c hcS)) hba hca hcb hcab with h1 | h2 | h3 | h4
      · exact h1 (hall2 _ (hmulS a b haS hbS))
      · exact h2 (hall2 _ (hmulS a c haS hcS))
      · exact h3 (hall2 _ (hmulS b c hbS hcS))
      · exact h4 (hall2 _ (hmulS _ c (hmulS a b haS hbS) hcS))
    obtain ⟨a, haS, ha0, ha3⟩ := hex3
    have hex_b : ∃ b ∈ S, b ≠ ⟨0, by decide⟩ ∧ b ≠ a ∧ b ≠ mul_S4 a a := by
      by_contra h'; push Not at h'
      have hsub : S ⊆ {⟨0, by decide⟩, a, mul_S4 a a} := fun x hx => by
        by_cases h0 : x = ⟨0, by decide⟩; · simp [h0]
        by_cases h1 : x = a; · simp [h1]
        simp [h' x hx h0 h1]
      have := Finset.card_le_card hsub; have := card3_le (⟨0, by decide⟩ : Fin 24) a (mul_S4 a a); omega
    obtain ⟨b, hbS, hb0, hba, hba2⟩ := hex_b
    have h12_sub : ({⟨0, by decide⟩, a, mul_S4 a a, b, mul_S4 a b, mul_S4 b a,
        mul_S4 (mul_S4 a a) b, mul_S4 b (mul_S4 a a),
        mul_S4 (mul_S4 a b) a, mul_S4 (mul_S4 b a) b,
        mul_S4 (mul_S4 a b) (mul_S4 a a), mul_S4 (mul_S4 a b) (mul_S4 a b)} : Finset (Fin 24)) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      have ha2S := hmulS a a haS haS
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h1S
      · exact haS
      · exact ha2S
      · exact hbS
      · exact hmulS a b haS hbS
      · exact hmulS b a hbS haS
      · exact hmulS _ b ha2S hbS
      · exact hmulS b _ hbS ha2S
      · exact hmulS _ a (hmulS a b haS hbS) haS
      · exact hmulS _ b (hmulS b a hbS haS) hbS
      · exact hmulS _ _ (hmulS a b haS hbS) ha2S
      · exact hmulS _ _ (hmulS a b haS hbS) (hmulS a b haS hbS)
    rcases hdecS3_S4 a b ha0 ha3 hb0 hba hba2 (hno4 b hbS) with ⟨j, hj⟩ | hge7
    · right; right; right; right; right; right; right; left
      refine ⟨perm_S4 j, hsub_eq sub_S3 (perm_S4 j) (fun k hk => ?_) (by rw [hc6, Fintype.card_congr equiv_S3.symm, Fintype.card_fin])⟩
      rw [← perm_S4_conj] at hk
      have hmem6 := hj k (by simpa [sub_S3, mem_S3] using hk)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem6
      rcases hmem6 with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h1S
      · exact haS
      · exact hmulS a a haS haS
      · exact hbS
      · exact hmulS b a hbS haS
      · exact hmulS b _ hbS (hmulS a a haS haS)
    · have := Finset.card_le_card h12_sub; omega
  · have hno3 : ∀ a ∈ S, a ≠ ⟨0, by decide⟩ → mul_S4 (mul_S4 a a) a ≠ ⟨0, by decide⟩ :=
      fun a haS ha0 h3 => ha0 (not_ord_coprime a haS 3 8 (by decide) hc8 (Subtype.ext (perm_S4_pow3_eq a h3)))
    have hex4 : ∃ a ∈ S, mul_S4 a a ≠ ⟨0, by decide⟩ := by
      by_contra h; push Not at h
      have hex_a : ∃ a ∈ S, a ≠ ⟨0, by decide⟩ := by
        by_contra h'; push Not at h'
        have := Finset.card_le_card (show S ⊆ {⟨0, by decide⟩} from fun x hx => by simp [h' x hx]); simp [hc8] at this
      obtain ⟨a, haS, ha0⟩ := hex_a
      have hex_b : ∃ b ∈ S, b ≠ ⟨0, by decide⟩ ∧ b ≠ a := by
        by_contra h'; push Not at h'
        have hsub : S ⊆ {⟨0, by decide⟩, a} := fun x hx => by
          by_cases hx0 : x = ⟨0, by decide⟩
          · simp [hx0]
          · simp [h' x hx hx0]
        have := Finset.card_le_card hsub; have := Finset.card_insert_le (⟨0, by decide⟩ : Fin 24) {a}; simp [hc8] at *; omega
      obtain ⟨b, hbS, hb0, hba⟩ := hex_b
      have hex_c : ∃ c ∈ S, c ≠ ⟨0, by decide⟩ ∧ c ≠ a ∧ c ≠ b ∧ c ≠ mul_S4 a b := by
        by_contra h'; push Not at h'
        have hsub : S ⊆ {⟨0, by decide⟩, a, b, mul_S4 a b} := fun x hx => by
          by_cases hx0 : x = ⟨0, by decide⟩; · simp [hx0]
          by_cases hxa : x = a; · simp [hxa]
          by_cases hxb : x = b; · simp [hxb]
          simp [h' x hx hx0 hxa hxb]
        have := Finset.card_le_card hsub; have := card4_le (⟨0, by decide⟩ : Fin 24) a b (mul_S4 a b); omega
      obtain ⟨c, hcS, hc0, hca, hcb, hcab⟩ := hex_c
      rcases hbad_inv_S4 a (mem_O2_list a ha0 (h a haS)) b (mem_O2_list b hb0 (h b hbS)) c (mem_O2_list c hc0 (h c hcS)) hba hca hcb hcab with h1 | h2 | h3 | h4
      · exact h1 (h _ (hmulS a b haS hbS))
      · exact h2 (h _ (hmulS a c haS hcS))
      · exact h3 (h _ (hmulS b c hbS hcS))
      · exact h4 (h _ (hmulS _ c (hmulS a b haS hbS) hcS))
    obtain ⟨a, haS, ha2⟩ := hex4
    have ha0 : a ≠ ⟨0, by decide⟩ := by intro h0; subst h0; exact ha2 (by decide)
    have hex_b : ∃ b ∈ S, b ≠ ⟨0, by decide⟩ ∧ b ≠ a ∧ b ≠ mul_S4 a a ∧ b ≠ mul_S4 (mul_S4 a a) a := by
      by_contra h'; push Not at h'
      have hsub : S ⊆ {⟨0, by decide⟩, a, mul_S4 a a, mul_S4 (mul_S4 a a) a} := fun x hx => by
        by_cases h0 : x = ⟨0, by decide⟩; · simp [h0]
        by_cases h1 : x = a; · simp [h1]
        by_cases h2 : x = mul_S4 a a; · simp [h2]
        simp [h' x hx h0 h1 h2]
      have := Finset.card_le_card hsub; have := card4_le (⟨0, by decide⟩ : Fin 24) a (mul_S4 a a) (mul_S4 (mul_S4 a a) a); omega
    obtain ⟨b, hbS, hb0, hba, hba2, hba3⟩ := hex_b
    rcases hdecD8_S4 a b ha2 (hno3 a haS ha0) hb0 hba hba2 hba3 (hno3 b hbS hb0) with ⟨j, hj⟩ | ⟨h3, hne⟩ | ⟨h3, hne⟩ | ⟨h3, hne⟩
    · right; right; right; right; right; right; right; right; left
      refine ⟨perm_S4 j, hsub_eq sub_D8 (perm_S4 j) (fun k hk => ?_) (by rw [hc8, Fintype.card_congr equiv_D8.symm, Fintype.card_fin])⟩
      rw [← perm_S4_conj] at hk
      have hmem8 := hj k (by simpa [sub_D8, mem_D8] using hk)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem8
      have ha2S := hmulS a a haS haS
      have ha3S := hmulS _ a ha2S haS
      rcases hmem8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h1S
      · exact haS
      · exact ha2S
      · exact ha3S
      · exact hbS
      · exact hmulS a b haS hbS
      · exact hmulS _ b ha2S hbS
      · exact hmulS _ b ha3S hbS
    · exact absurd h3 (hno3 _ (hmulS a b haS hbS) hne)
    · exact absurd h3 (hno3 _ (hmulS _ b (hmulS a a haS haS) hbS) hne)
    · exact absurd h3 (hno3 _ (hmulS _ a (hmulS a b haS hbS) haS) hne)
  · have hsq_mem : ∀ x : Fin 24, mul_S4 x x ∈ S := by
      intro x
      have hidx : G.index = 2 := by
        have h := Subgroup.card_mul_index G
        rw [Nat.card_eq_fintype_card, ← hcard_eq, hc12, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at h
        norm_num [Nat.factorial] at h; omega
      have : G.Normal := Subgroup.normal_of_index_eq_two hidx
      let q : Equiv.Perm (Fin 4) ⧸ G := QuotientGroup.mk (perm_S4 x)
      have hq2 : q ^ 2 = 1 := by
        have := pow_card_eq_one (x := q)
        have hc : Fintype.card (Equiv.Perm (Fin 4) ⧸ G) = 2 := by
          rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]; exact hidx
        simpa [hc] using this
      rw [hmem_S, show perm_S4 (mul_S4 x x) = perm_S4 x ^ 2 by rw [sq, perm_S4_mul_eq]]
      have hmk1 : (QuotientGroup.mk (1 : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 4) ⧸ G) = QuotientGroup.mk (perm_S4 x ^ 2) := by
        have : (QuotientGroup.mk (perm_S4 x ^ 2) : Equiv.Perm (Fin 4) ⧸ G) = 1 := by simpa [q, QuotientGroup.mk_pow] using hq2
        exact this.symm
      simpa using QuotientGroup.eq.mp hmk1
    have hA4_sub : ∀ k : Fin 24, pcode (perm_S4 k) ∈ codes_A4 → k ∈ S := by
      intro k hk; obtain ⟨x, y, rfl⟩ := hA4_gen_S4 k hk
      exact hmulS _ _ (hsq_mem x) (hsq_mem y)
    right; right; right; right; right; right; right; right; right; left
    refine hsub_eq sub_A4 1 (fun k hk => hA4_sub k (by simpa [sub_A4, mem_A4] using hk)) (by rw [hc12, Fintype.card_congr equiv_A4.symm, Fintype.card_fin])
  · right; right; right; right; right; right; right; right; right; right
    have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hc24)
    refine hG_eq sub_S4 1 fun k => ?_
    rw [hS_univ]; simp only [Finset.mem_univ, inv_one, one_mul, mul_one, true_iff]
    exact (by simp [sub_S4, mem_S4, hS4_all_codes k] : perm_S4 k ∈ sub_S4)

-- Helper for pow_eq_one_of_dvd_orderOf_eq
lemma h1_main : H1 := by
  intro G _ V _ _ _ _ ρ A hA
  refine (bound_of_corr G (fun V' _ _ _ ρ' A' hA' => ?_) V ρ A hA)
  rcases classify_s4 G with h | ⟨τ, h⟩ | ⟨τ, h⟩ | ⟨τ, h⟩ | ⟨τ, h⟩ | h | ⟨τ, h⟩ | ⟨τ, h⟩ | ⟨τ, h⟩ | h | h
  · exact bound_conj_transport 1 sub_1 G h (fun V'' _ _ _ ρ'' A'' hA'' => bound_1 V'' ρ'' A'' (irrep_1 A'' hA'')) V' ρ' A' hA'
  · exact bound_conj_transport τ sub_C2t G h (fun V'' _ _ _ ρ'' A'' hA'' => bound_C2t V'' ρ'' A'' (irrep_C2t A'' hA'')) V' ρ' A' hA'
  · exact bound_conj_transport τ sub_C2d G h (fun V'' _ _ _ ρ'' A'' hA'' => bound_C2d V'' ρ'' A'' (irrep_C2d A'' hA'')) V' ρ' A' hA'
  · exact bound_conj_transport τ sub_C3 G h (fun V'' _ _ _ ρ'' A'' hA'' => bound_C3 V'' ρ'' A'' (irrep_C3 A'' hA'')) V' ρ' A' hA'
  · exact bound_conj_transport τ sub_C4 G h (fun V'' _ _ _ ρ'' A'' hA'' => bound_C4 V'' ρ'' A'' (irrep_C4 A'' hA'')) V' ρ' A' hA'
  · exact bound_conj_transport 1 sub_V4n G h (fun V'' _ _ _ ρ'' A'' hA'' => bound_V4n V'' ρ'' A'' (irrep_V4n A'' hA'')) V' ρ' A' hA'
  · exact bound_conj_transport τ sub_V4d G h (fun V'' _ _ _ ρ'' A'' hA'' => bound_V4d V'' ρ'' A'' (irrep_V4d A'' hA'')) V' ρ' A' hA'
  · exact bound_conj_transport τ sub_S3 G h (fun V'' _ _ _ ρ'' A'' hA'' => bound_S3 V'' ρ'' A'' (irrep_S3 A'' hA'')) V' ρ' A' hA'
  · exact bound_conj_transport τ sub_D8 G h (fun V'' _ _ _ ρ'' A'' hA'' => bound_D8 V'' ρ'' A'' (irrep_D8 A'' hA'')) V' ρ' A' hA'
  · exact bound_conj_transport 1 sub_A4 G h (fun V'' _ _ _ ρ'' A'' hA'' => bound_A4 V'' ρ'' A'' (irrep_A4 A'' hA'')) V' ρ' A' hA'
  · exact bound_conj_transport 1 sub_S4 G h (fun V'' _ _ _ ρ'' A'' hA'' => bound_S4 V'' ρ'' A'' (irrep_S4 A'' hA'')) V' ρ' A' hA'

end OMA_minc_lieb_H1

theorem OMA.solution : OMA.R_minc_lieb_permanental_dominance_conjecture_R1.H1 :=
  OMA_minc_lieb_H1.h1_main
