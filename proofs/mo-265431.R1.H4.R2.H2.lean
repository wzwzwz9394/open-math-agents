import OMAReductions.R_mo_265431_R1_H4_R2
import Mathlib

/-
# Local First-Order Approximation for Centroid-Centered Random Intersections

Proves `OMA.R_mo_265431_R1_H4_R2.H2` using the radial volume chart
  `F K x = (1 - (rho K (centroid K) x) ^ 3) / 3`
where `rho K c x` is the radial distance of `K` from `c` in direction `exp (x * I)`.
-/

namespace MO265431H2

open OMA.S_mo_265431 MeasureTheory Filter Topology Set Metric
open scoped ENNReal

/-- Unit complex direction `exp (x * I)`. -/
noncomputable def dir (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

/-- Radial distance of `K` from center `c` along ray `dir x`. -/
noncomputable def rho (K : Set ℂ) (c : ℂ) (x : ℝ) : ℝ :=
  sSup {t : ℝ | 0 ≤ t ∧ c + (t : ℂ) * dir x ∈ K}

/-- The cubic radial chart around the centroid of `K`. -/
noncomputable def chart (K : Set ℂ) (x : ℝ) : ℝ :=
  (1 - (rho K (centroid K) x) ^ 3) / 3

/- ### Section 1: Elementary properties of `dir` and `rho` -/

lemma norm_dir (x : ℝ) : ‖dir x‖ = 1 := by
  rw [dir, Complex.norm_exp_ofReal_mul_I]

lemma dir_periodic : Function.Periodic dir (2 * Real.pi) := by
  intro x
  unfold dir
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

lemma dir_add (x y : ℝ) : dir (x + y) = dir x * dir y := by
  unfold dir
  push_cast
  rw [add_mul, Complex.exp_add]

lemma dir_sub (x y : ℝ) : dir (x - y) = dir x * star (dir y) := by
  unfold dir
  have hstar : star (Complex.exp ((y : ℂ) * Complex.I)) = Complex.exp (-(y : ℂ) * Complex.I) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp [Complex.conj_ofReal]
  rw [hstar, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma dir_mul_star (x : ℝ) : dir x * star (dir x) = 1 := by
  rw [← dir_sub, sub_self]
  simp [dir]

lemma rotateAbout_ray (c : ℂ) (θ x t : ℝ) :
    rotateAbout c (-θ) (c + (t : ℂ) * dir x) = c + (t : ℂ) * dir (x - θ) := by
  unfold rotateAbout dir
  simp only [add_sub_cancel_left]
  rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

lemma rho_periodic (K : Set ℂ) (c : ℂ) : Function.Periodic (rho K c) (2 * Real.pi) := by
  intro x
  unfold rho
  rw [dir_periodic x]

lemma rho_bounds {K : Set ℂ} {c : ℂ} {a b : ℝ} (ha : 0 ≤ a)
    (hlo : closedBall c a ⊆ K) (hhi : K ⊆ closedBall c b) (x : ℝ) :
    a ≤ rho K c x ∧ rho K c x ≤ b := by
  let A : Set ℝ := {t : ℝ | 0 ≤ t ∧ c + (t : ℂ) * dir x ∈ K}
  have ha_mem : a ∈ A := by
    refine ⟨ha, hlo ?_⟩
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ha, norm_dir, mul_one]
  have hbdd : BddAbove A := by
    refine ⟨b, fun t ht => ?_⟩
    have hmem := hhi ht.2
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht.1, norm_dir, mul_one] at hmem
    exact hmem
  exact ⟨le_csSup hbdd ha_mem, csSup_le ⟨a, ha_mem⟩ fun t ht => by
    have hmem := hhi ht.2
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht.1, norm_dir, mul_one] at hmem
    exact hmem⟩

lemma rho_mem {K : Set ℂ} {c : ℂ} {a b : ℝ} (hKc : IsCompact K) (ha : 0 ≤ a)
    (hlo : closedBall c a ⊆ K) (hhi : K ⊆ closedBall c b) (x : ℝ) :
    c + (rho K c x : ℂ) * dir x ∈ K := by
  let A : Set ℝ := {t : ℝ | 0 ≤ t ∧ c + (t : ℂ) * dir x ∈ K}
  have hcl : IsClosed A :=
    isClosed_Ici.inter (hKc.isClosed.preimage (by fun_prop))
  have ha_mem : a ∈ A := by
    refine ⟨ha, hlo ?_⟩
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ha, norm_dir, mul_one]
  have hbdd : BddAbove A := by
    refine ⟨b, fun t ht => ?_⟩
    have hmem := hhi ht.2
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht.1, norm_dir, mul_one] at hmem
    exact hmem
  exact (hcl.csSup_mem ⟨a, ha_mem⟩ hbdd).2

lemma mem_ray_iff_le_rho {K : Set ℂ} {c : ℂ} {a b : ℝ}
    (hKc : IsCompact K) (hKv : Convex ℝ K) (ha : 0 < a)
    (hlo : closedBall c a ⊆ K) (hhi : K ⊆ closedBall c b) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    c + (t : ℂ) * dir x ∈ K ↔ t ≤ rho K c x := by
  have hbd := rho_bounds ha.le hlo hhi x
  have hRpos : 0 < rho K c x := lt_of_lt_of_le ha hbd.1
  constructor
  · intro hmem
    refine le_csSup ⟨b, fun s hs => ?_⟩ ⟨ht, hmem⟩
    have hm := hhi hs.2
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hs.1, norm_dir, mul_one] at hm
    exact hm
  · intro hle
    have hc_mem : c ∈ K := hlo (mem_closedBall_self ha.le)
    have hR_mem : c + (rho K c x : ℂ) * dir x ∈ K := rho_mem hKc ha.le hlo hhi x
    let lam : ℝ := t / rho K c x
    have hlam0 : 0 ≤ lam := div_nonneg ht hRpos.le
    have hlam1 : 0 ≤ 1 - lam := sub_nonneg.mpr ((div_le_one hRpos).mpr hle)
    have hcomb := hKv hc_mem hR_mem hlam1 hlam0 (sub_add_cancel 1 lam)
    have heq : (1 - lam) • c + lam • (c + (rho K c x : ℂ) * dir x) = c + (t : ℂ) * dir x := by
      simp only [Complex.real_smul]
      have hne : (rho K c x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRpos.ne'
      have hmul : (lam : ℂ) * (rho K c x : ℂ) = (t : ℂ) := by
        dsimp [lam]
        push_cast
        exact div_mul_cancel₀ _ hne
      calc ((1 - lam : ℝ) : ℂ) * c + (lam : ℂ) * (c + (rho K c x : ℂ) * dir x)
          = (((1 - lam : ℝ) : ℂ) + (lam : ℂ)) * c + ((lam : ℂ) * (rho K c x : ℂ)) * dir x := by ring
        _ = c + (t : ℂ) * dir x := by rw [hmul]; push_cast; ring
    rwa [heq] at hcomb

/-- 5-line convex-combination O(sqrt r)-Lipschitz bound for `rho`. -/
lemma rho_sub_le_of_cos_nonneg {K : Set ℂ} {c : ℂ} {r : ℝ}
    (hKc : IsCompact K) (hKv : Convex ℝ K) (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2)
    (hlo : closedBall c (1 - r) ⊆ K) (hhi : K ⊆ closedBall c (1 + r))
    {x y : ℝ} (hcos : 0 ≤ Real.cos (x - y)) :
    |rho K c x - rho K c y| ≤
      (1 + r) * (1 - Real.cos (x - y)) +
        (2 * (1 + r) * Real.sqrt r / (1 - r)) * |Real.sin (x - y)| := by
  have ha_pos : 0 < 1 - r := by linarith
  have hb_pos : 0 < 1 + r := by linarith
  by_cases hr_zero : r = 0
  · subst hr_zero
    have hx := rho_bounds (by norm_num) hlo hhi x
    have hy := rho_bounds (by norm_num) hlo hhi y
    have hxeq : rho K c x = 1 := by linarith
    have hyeq : rho K c y = 1 := by linarith
    rw [hxeq, hyeq, sub_self, abs_zero]
    have hcos_le : Real.cos (x - y) ≤ 1 := Real.cos_le_one _
    positivity
  have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
  have hstep : ∀ u v : ℝ, 0 ≤ Real.cos (u - v) →
      rho K c u - rho K c v ≤
        (1 + r) * (1 - Real.cos (u - v)) +
          (2 * (1 + r) * Real.sqrt r / (1 - r)) * |Real.sin (u - v)| := by
    intro u v hcv
    set α : ℝ := u - v
    set a : ℝ := 1 - r
    set b : ℝ := 1 + r
    set q : ℝ := a / b
    set s : ℝ := 2 * Real.sqrt r / b
    have hs_pos : 0 < s := by positivity
    have hqs : q ^ 2 + s ^ 2 = 1 := by
      dsimp [q, s, a, b]
      have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr0
      field_simp [hb_pos.ne']
      nlinarith
    let sg : ℝ := if 0 ≤ Real.sin α then 1 else -1
    have hsg_sq : sg ^ 2 = 1 := by dsimp [sg]; split_ifs <;> norm_num
    have hsg_mul : sg * Real.sin α = |Real.sin α| := by
      dsimp [sg]
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
    let e_perp : ℂ := (sg : ℂ) * (Complex.I * dir v)
    have hdu : dir u = (Real.cos α : ℂ) * dir v + ((|Real.sin α| : ℝ) : ℂ) * e_perp := by
      have h1 : dir u = dir v * dir α := by
        rw [← dir_add]; congr 1; dsimp [α]; ring
      rw [h1]
      have h2 : dir α = (Real.cos α : ℂ) + (Real.sin α : ℂ) * Complex.I := by
        rw [dir, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
      rw [h2]
      dsimp [e_perp]
      have h3 : ((|Real.sin α| : ℝ) : ℂ) * (sg : ℂ) = (Real.sin α : ℂ) := by
        have hreal : |Real.sin α| * sg = Real.sin α := by
          rw [← hsg_mul]
          linear_combination Real.sin α * hsg_sq
        exact_mod_cast hreal
      linear_combination (Complex.I * dir v) * h3.symm
    let p : ℂ := c + (a : ℂ) * ((q : ℂ) * dir v - (s : ℂ) * e_perp)
    have hp_mem : p ∈ K := by
      apply hlo
      rw [mem_closedBall, dist_eq_norm]
      have hsub : p - c = (a : ℂ) * dir v * ((q : ℂ) - ((s * sg : ℝ) : ℂ) * Complex.I) := by
        dsimp [p, e_perp]; push_cast; ring
      rw [hsub, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha_pos.le,
        norm_dir, mul_one]
      have hnorm_qs : ‖(q : ℂ) - ((s * sg : ℝ) : ℂ) * Complex.I‖ = 1 := by
        rw [Complex.norm_def]
        have hnsq : Complex.normSq ((q : ℂ) - ((s * sg : ℝ) : ℂ) * Complex.I) = 1 := by
          simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
            Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.sub_im, Complex.mul_im]
          nlinarith [hqs, hsg_sq]
        rw [hnsq, Real.sqrt_one]
      rw [hnorm_qs, mul_one]
    have hz_mem : c + (rho K c u : ℂ) * dir u ∈ K := rho_mem hKc ha_pos.le hlo hhi u
    have hru_bd := rho_bounds ha_pos.le hlo hhi u
    have hru_pos : 0 < rho K c u := lt_of_lt_of_le ha_pos hru_bd.1
    let den : ℝ := rho K c u * |Real.sin α| + a * s
    have hden_pos : 0 < den := by
      dsimp [den]
      have : 0 ≤ rho K c u * |Real.sin α| := mul_nonneg hru_pos.le (abs_nonneg _)
      have : 0 < a * s := mul_pos ha_pos hs_pos
      linarith
    let lam : ℝ := rho K c u * |Real.sin α| / den
    have hlam0 : 0 ≤ lam := div_nonneg (mul_nonneg hru_pos.le (abs_nonneg _)) hden_pos.le
    have hlam1 : 0 ≤ 1 - lam := by
      dsimp [lam, den]
      rw [sub_nonneg, div_le_one hden_pos]
      linarith [mul_pos ha_pos hs_pos]
    let t : ℝ := (1 - lam) * rho K c u * Real.cos α + lam * (a * q)
    have ht0 : 0 ≤ t := by
      have : 0 ≤ a * q := by dsimp [q]; positivity
      have : 0 ≤ (1 - lam) * rho K c u * Real.cos α := by positivity
      have : 0 ≤ lam * (a * q) := by positivity
      linarith
    have hcomb_eq : (1 - lam) • (c + (rho K c u : ℂ) * dir u) + lam • p = c + (t : ℂ) * dir v := by
      simp only [Complex.real_smul]
      rw [hdu]
      dsimp [p, t]
      have hcancel : (1 - lam) * rho K c u * |Real.sin α| - lam * (a * s) = 0 := by
        dsimp [lam, den]
        field_simp [hden_pos.ne']
        ring
      have hcancelC : (((1 - lam : ℝ) : ℂ) * (rho K c u : ℂ) * ((|Real.sin α| : ℝ) : ℂ) -
          (lam : ℂ) * ((a : ℂ) * (s : ℂ))) = 0 := by
        exact_mod_cast hcancel
      push_cast at hcancelC ⊢
      linear_combination e_perp * hcancelC
    have ht_mem : c + (t : ℂ) * dir v ∈ K := by
      rw [← hcomb_eq]
      exact hKv hz_mem hp_mem hlam1 hlam0 (sub_add_cancel 1 lam)
    have ht_le : t ≤ rho K c v := (mem_ray_iff_le_rho hKc hKv ha_pos hlo hhi v ht0).mp ht_mem
    have hdiff : rho K c u - t =
        rho K c u * (1 - Real.cos α) + lam * (rho K c u * Real.cos α - a * q) := by
      dsimp [t]; ring
    have hterm1 : rho K c u * (1 - Real.cos α) ≤ b * (1 - Real.cos α) :=
      mul_le_mul_of_nonneg_right hru_bd.2 (sub_nonneg.mpr (Real.cos_le_one α))
    have hdiff_aq : rho K c u * Real.cos α - a * q ≤ 4 * r / b := by
      have h1 : rho K c u * Real.cos α ≤ b :=
        (mul_le_of_le_one_right hru_pos.le (Real.cos_le_one α)).trans hru_bd.2
      have h2 : b - a * q = 4 * r / b := by
        dsimp [q, a, b]
        field_simp [hb_pos.ne']
        ring
      linarith
    have hlam_le : lam ≤ b * |Real.sin α| / (a * s) := by
      dsimp [lam, den]
      have h1 : rho K c u * |Real.sin α| ≤ b * |Real.sin α| :=
        mul_le_mul_of_nonneg_right hru_bd.2 (abs_nonneg _)
      have h2 : a * s ≤ rho K c u * |Real.sin α| + a * s := by
        linarith [mul_nonneg hru_pos.le (abs_nonneg (Real.sin α))]
      calc rho K c u * |Real.sin α| / (rho K c u * |Real.sin α| + a * s)
          ≤ b * |Real.sin α| / (rho K c u * |Real.sin α| + a * s) :=
            div_le_div_of_nonneg_right h1 hden_pos.le
        _ ≤ b * |Real.sin α| / (a * s) :=
            div_le_div_of_nonneg_left (by positivity) (mul_pos ha_pos hs_pos) h2
    have hterm2 : lam * (rho K c u * Real.cos α - a * q) ≤
        (2 * b * Real.sqrt r / a) * |Real.sin α| := by
      have h4r_nn : 0 ≤ 4 * r / b := by positivity
      calc lam * (rho K c u * Real.cos α - a * q)
          ≤ lam * (4 * r / b) := mul_le_mul_of_nonneg_left hdiff_aq hlam0
        _ ≤ (b * |Real.sin α| / (a * s)) * (4 * r / b) :=
            mul_le_mul_of_nonneg_right hlam_le h4r_nn
        _ = (2 * b * Real.sqrt r / a) * |Real.sin α| := by
            dsimp [s]
            have hsr : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
            have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr0
            field_simp [ha_pos.ne', hb_pos.ne', hsr]
            rw [hsq]
            ring
    linarith
  rw [abs_le]
  constructor
  · have h2 := hstep y x (by rw [← Real.cos_neg]; simpa [neg_sub] using hcos)
    have hcos_eq : Real.cos (y - x) = Real.cos (x - y) := by
      rw [← Real.cos_neg]; congr 1; ring
    have hsin_eq : |Real.sin (y - x)| = |Real.sin (x - y)| := by
      rw [show y - x = -(x - y) by ring, Real.sin_neg, abs_neg]
    rw [hcos_eq, hsin_eq] at h2
    linarith
  · exact hstep x y hcos

lemma continuous_rho {K : Set ℂ} {c : ℂ} {r : ℝ}
    (hKc : IsCompact K) (hKv : Convex ℝ K) (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2)
    (hlo : closedBall c (1 - r) ⊆ K) (hhi : K ⊆ closedBall c (1 + r)) :
    Continuous (rho K c) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  let L : ℝ := (1 + r) + 2 * (1 + r) * Real.sqrt r / (1 - r) + 1
  have hL : 0 < L := by
    have : 0 < 1 - r := by linarith
    have : 0 ≤ 2 * (1 + r) * Real.sqrt r / (1 - r) := by positivity
    dsimp [L]; linarith
  refine ⟨min 1 (ε / L), lt_min zero_lt_one (div_pos hε hL), fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have hy1 : |y - x| < 1 := lt_of_lt_of_le hy (min_le_left _ _)
  have hy2 : |y - x| < ε / L := lt_of_lt_of_le hy (min_le_right _ _)
  have h1sub : 1 - Real.cos (y - x) ≤ (y - x) ^ 2 / 2 := by
    have h := Real.one_sub_sq_div_two_le_cos (x := y - x)
    linarith
  have hcos : 0 ≤ Real.cos (y - x) := by
    have hsq : (y - x) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (y - x)]
    linarith
  have hbd := rho_sub_le_of_cos_nonneg hKc hKv hr0 hr1 hlo hhi hcos
  have hsin : |Real.sin (y - x)| ≤ |y - x| := Real.abs_sin_le_abs
  have hsq_le : (y - x) ^ 2 / 2 ≤ |y - x| := by
    rw [← sq_abs]; nlinarith [abs_nonneg (y - x)]
  have h1 : (1 + r) * (1 - Real.cos (y - x)) ≤ (1 + r) * |y - x| :=
    mul_le_mul_of_nonneg_left (h1sub.trans hsq_le) (by linarith)
  have h2 : (2 * (1 + r) * Real.sqrt r / (1 - r)) * |Real.sin (y - x)| ≤
      (2 * (1 + r) * Real.sqrt r / (1 - r)) * |y - x| :=
    mul_le_mul_of_nonneg_left hsin (by
      have : 0 < 1 - r := by linarith
      positivity)
  have h3 : |rho K c y - rho K c x| ≤ L * |y - x| := by
    dsimp [L]; nlinarith [abs_nonneg (y - x)]
  have h4 : L * |y - x| < ε := (lt_div_iff₀' hL).mp hy2
  linarith

/- ### Section 2: Polar-coordinate formulas for volume and first moment -/

lemma integral_angleLaw_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ → E) :
    (2 * Real.pi) • (∫ x, h x ∂angleLaw) = ∫ x in Ico (0 : ℝ) (2 * Real.pi), h x := by
  unfold angleLaw
  rw [MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_smul]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [mul_inv_cancel₀ h2pi, one_smul]

lemma integral_Ioo_neg_pi_pi_eq_angleLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ → E} (hper : Function.Periodic h (2 * Real.pi)) :
    ∫ x in Ioo (-Real.pi) Real.pi, h x = (2 * Real.pi) • (∫ x, h x ∂angleLaw) := by
  rw [integral_angleLaw_eq, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    MeasureTheory.integral_Ico_eq_integral_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have h1 := hper.intervalIntegral_add_eq (-Real.pi) 0
  have heq : -Real.pi + 2 * Real.pi = Real.pi := by ring
  simpa only [heq, zero_add] using h1

lemma integral_dir_angleLaw : ∫ x, dir x ∂angleLaw = 0 := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hsmul : (2 * Real.pi) • (∫ x, dir x ∂angleLaw) = 0 := by
    rw [integral_angleLaw_eq, MeasureTheory.integral_Ico_eq_integral_Ioo,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ => -Complex.I * dir t) (dir x) x := by
      intro x _
      have hd1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).mul_const Complex.I
      have hd2 : HasDerivAt dir (dir x * Complex.I) x := hd1.cexp
      have hd3 := hd2.const_mul (-Complex.I)
      have heq : -Complex.I * (dir x * Complex.I) = dir x := by
        calc -Complex.I * (dir x * Complex.I) = -((Complex.I * Complex.I) * dir x) := by ring
          _ = dir x := by rw [Complex.I_mul_I]; ring
      rwa [heq] at hd3
    have hcont_dir : Continuous dir := by unfold dir; fun_prop
    have hint : IntervalIntegrable dir volume 0 (2 * Real.pi) :=
      hcont_dir.intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [dir, Complex.exp_two_pi_mul_I]
  exact (smul_eq_zero.mp hsmul).resolve_left h2pi

lemma polar_integral_general {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set ℂ} {c : ℂ} {a b : ℝ}
    (hKc : IsCompact K) (hKv : Convex ℝ K) (ha : 0 < a)
    (hlo : closedBall c a ⊆ K) (hhi : K ⊆ closedBall c b)
    (hcont_rho : Continuous (rho K c))
    {φ : ℂ → E} (hφ : Continuous φ) :
    ∫ z in K, φ (z - c) ∂volume =
      ∫ x in Ioo (-Real.pi) Real.pi,
        ∫ t in Ioc (0 : ℝ) (rho K c x), t • φ ((t : ℂ) * dir x) := by
  have hshift : ∫ z in K, φ (z - c) ∂volume =
      ∫ w : ℂ, (K.indicator (fun z => φ (z - c))) (w + c) ∂volume := by
    rw [← MeasureTheory.integral_indicator hKc.measurableSet,
      MeasureTheory.integral_add_right_eq_self]
  rw [hshift, ← Complex.integral_comp_polarCoord_symm]
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  rw [htarget]
  have hpol_eq : ∀ p : ℝ × ℝ, Complex.polarCoord.symm p = (p.1 : ℂ) * dir p.2 := by
    intro p
    rw [Complex.polarCoord_symm_apply, dir, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hind : ∀ p : ℝ × ℝ, p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi →
      p.1 • K.indicator (fun z => φ (z - c)) (Complex.polarCoord.symm p + c) =
        if p.1 ≤ rho K c p.2 then p.1 • φ ((p.1 : ℂ) * dir p.2) else 0 := by
    intro p hp
    rw [hpol_eq, Set.indicator]
    have hmem_iff : (p.1 : ℂ) * dir p.2 + c ∈ K ↔ p.1 ≤ rho K c p.2 := by
      rw [add_comm]
      exact mem_ray_iff_le_rho hKc hKv ha hlo hhi p.2 (le_of_lt hp.1)
    by_cases h : p.1 ≤ rho K c p.2
    · rw [if_pos (hmem_iff.mpr h), if_pos h, add_sub_cancel_right]
    · rw [if_neg (mt hmem_iff.mp h), if_neg h, smul_zero]
  rw [MeasureTheory.setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hind]
  -- Swap variables via `integral_prod_symm` after establishing `IntegrableOn`
  let G : ℝ × ℝ → E := fun p =>
    if p.1 ≤ rho K c p.2 then p.1 • φ ((p.1 : ℂ) * dir p.2) else 0
  have hbox_meas : MeasurableSet (Ioc (0 : ℝ) b ×ˢ Ioo (-Real.pi) Real.pi) :=
    measurableSet_Ioc.prod measurableSet_Ioo
  have hG_meas : AEStronglyMeasurable G
      (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi)) := by
    have hc1 : Continuous (fun p : ℝ × ℝ => p.1 • φ ((p.1 : ℂ) * dir p.2)) := by
      have : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) * dir p.2) := by
        unfold dir; fun_prop
      exact continuous_fst.smul (hφ.comp this)
    have hset : MeasurableSet {p : ℝ × ℝ | p.1 ≤ rho K c p.2} :=
      isClosed_le continuous_fst (hcont_rho.comp continuous_snd) |>.measurableSet
    exact (hc1.aestronglyMeasurable.indicator hset).congr
      (Filter.Eventually.of_forall fun p => by
        simp [G, Set.indicator])
  have hG_int : IntegrableOn G (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) volume := by
    have hcomp : IsCompact (closedBall (0 : ℂ) b) := isCompact_closedBall 0 b
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hφ.continuousOn
    have hM0 : 0 ≤ max M 0 := le_max_right M 0
    have hb0 : 0 ≤ b := le_trans ha.le (rho_bounds ha.le hlo hhi 0).1 |>.trans
      (rho_bounds ha.le hlo hhi 0).2
    have hdom_int : IntegrableOn (fun p : ℝ × ℝ =>
        (Ioc (0 : ℝ) b ×ˢ Ioo (-Real.pi) Real.pi).indicator (fun _ => b * max M 0) p)
        (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) volume := by
      refine IntegrableOn.mono_set (t := univ) ?_ (subset_univ _)
      rw [integrableOn_univ]
      refine (integrableOn_const (hs := ?_)).integrable_indicator hbox_meas
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact (ENNReal.mul_lt_top
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)).ne
    refine hdom_int.mono' hG_meas
      (ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_)
    dsimp [G]
    split_ifs with hle
    · have hrb := (rho_bounds ha.le hlo hhi p.2).2
      have hp_box : p ∈ Ioc (0 : ℝ) b ×ˢ Ioo (-Real.pi) Real.pi :=
        ⟨⟨hp.1, hle.trans hrb⟩, hp.2⟩
      rw [Set.indicator_of_mem hp_box, norm_smul, Real.norm_of_nonneg hp.1.le]
      have hmem_ball : (p.1 : ℂ) * dir p.2 ∈ closedBall (0 : ℂ) b := by
        rw [mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hp.1.le, norm_dir, mul_one]
        exact hle.trans hrb
      have hφb : ‖φ ((p.1 : ℂ) * dir p.2)‖ ≤ max M 0 :=
        (hM _ hmem_ball).trans (le_max_left M 0)
      exact mul_le_mul (hle.trans hrb) hφb (norm_nonneg _) hb0
    · rw [norm_zero]
      exact Set.indicator_nonneg (fun _ _ => by positivity) p
  have hG_int_prod : Integrable G
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hG_int
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    MeasureTheory.integral_prod_symm G hG_int_prod]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
  have hslice : ∀ t : ℝ, t ∈ Ioi (0 : ℝ) →
      G (t, x) = (Ioc (0 : ℝ) (rho K c x)).indicator (fun s => s • φ ((s : ℂ) * dir x)) t := by
    intro t ht
    dsimp [G]
    by_cases hle : t ≤ rho K c x
    · rw [if_pos hle, Set.indicator_of_mem (show t ∈ Ioc (0 : ℝ) (rho K c x) from ⟨ht, hle⟩)]
    · rw [if_neg hle, Set.indicator_of_notMem (fun h => hle h.2)]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hslice,
    MeasureTheory.integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self]

lemma volume_eq_polar {K : Set ℂ} {c : ℂ} {a b : ℝ}
    (hKc : IsCompact K) (hKv : Convex ℝ K) (ha : 0 < a)
    (hlo : closedBall c a ⊆ K) (hhi : K ⊆ closedBall c b)
    (hcont_rho : Continuous (rho K c)) :
    (volume K).toReal = Real.pi * ∫ x, (rho K c x) ^ 2 ∂angleLaw := by
  have h1 := polar_integral_general hKc hKv ha hlo hhi hcont_rho (φ := fun _ : ℂ => (1 : ℝ)) continuous_const
  have hvol : ∫ _z in K, (1 : ℝ) ∂volume = (volume K).toReal := by
    simp [Measure.real_def]
  rw [hvol] at h1
  rw [h1]
  have hinner : ∀ x : ℝ, ∫ t in Ioc (0 : ℝ) (rho K c x), t • (1 : ℝ) = (rho K c x) ^ 2 / 2 := by
    intro x
    have hR0 : 0 ≤ rho K c x := le_trans ha.le (rho_bounds ha.le hlo hhi x).1
    simp only [smul_eq_mul, mul_one]
    rw [← intervalIntegral.integral_of_le hR0]
    simp
  simp_rw [hinner]
  rw [integral_Ioo_neg_pi_pi_eq_angleLaw (by
    intro x; simp [rho_periodic K c x])]
  simp only [smul_eq_mul]
  rw [MeasureTheory.integral_div]
  ring

lemma firstMoment_eq_polar {K : Set ℂ} {c : ℂ} {a b : ℝ}
    (hKc : IsCompact K) (hKv : Convex ℝ K) (ha : 0 < a)
    (hlo : closedBall c a ⊆ K) (hhi : K ⊆ closedBall c b)
    (hcont_rho : Continuous (rho K c)) :
    ∫ z in K, (z - c) ∂volume =
      ((2 * Real.pi / 3 : ℝ) : ℂ) * ∫ x, ((rho K c x) ^ 3 : ℝ) • dir x ∂angleLaw := by
  have h1 := polar_integral_general hKc hKv ha hlo hhi hcont_rho (φ := id) continuous_id
  dsimp only [id_eq] at h1
  rw [h1]
  have hinner : ∀ x : ℝ, ∫ t in Ioc (0 : ℝ) (rho K c x), t • ((t : ℂ) * dir x) =
      (((rho K c x) ^ 3 / 3 : ℝ) : ℂ) * dir x := by
    intro x
    have hR0 : 0 ≤ rho K c x := le_trans ha.le (rho_bounds ha.le hlo hhi x).1
    have hpt : ∀ t : ℝ, t • ((t : ℂ) * dir x) = ((t ^ 2 : ℝ) : ℂ) * dir x := by
      intro t; simp only [Complex.real_smul]; push_cast; ring
    simp_rw [hpt]
    rw [MeasureTheory.integral_mul_const]
    have hof : ∫ t in Ioc (0 : ℝ) (rho K c x), ((t ^ 2 : ℝ) : ℂ) =
        ((∫ t in Ioc (0 : ℝ) (rho K c x), t ^ 2 : ℝ) : ℂ) := integral_ofReal
    rw [hof, ← intervalIntegral.integral_of_le hR0]
    have hp := integral_pow (a := (0 : ℝ)) (b := rho K c x) (n := 2)
    rw [hp]
    norm_num
  simp_rw [hinner]
  rw [integral_Ioo_neg_pi_pi_eq_angleLaw (by
    intro x; simp [rho_periodic K c x, dir_periodic x])]
  have hpt2 : (fun x : ℝ => (((rho K c x) ^ 3 / 3 : ℝ) : ℂ) * dir x) =
      fun x : ℝ => (1 / 3 : ℝ) • (((rho K c x) ^ 3 : ℝ) • dir x) := by
    funext x; simp only [Complex.real_smul]; push_cast; ring
  rw [hpt2, MeasureTheory.integral_smul, smul_smul]
  simp only [Complex.real_smul]
  push_cast
  ring

lemma integral_sub_centroid {K : Set ℂ} (hKc : IsCompact K)
    (hpos : 0 < (volume K).toReal) :
    ∫ z in K, (z - centroid K) ∂volume = 0 := by
  have hint : IntegrableOn (fun z : ℂ => z) K volume :=
    continuous_id.continuousOn.integrableOn_compact hKc
  have hconst : IntegrableOn (fun _ : ℂ => centroid K) K volume :=
    integrableOn_const (hs := hKc.measure_lt_top.ne)
  rw [MeasureTheory.integral_sub hint hconst, MeasureTheory.setIntegral_const, Measure.real_def]
  unfold centroid
  rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, sub_self]

lemma integral_chart_mul_dir_eq_zero {S : Set ℂ} {r : ℝ}
    (hSc : IsCompact S) (hSv : Convex ℝ S) (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2)
    (hlo : closedBall (centroid S) (1 - r) ⊆ S)
    (hhi : S ⊆ closedBall (centroid S) (1 + r)) :
    ∫ x, chart S x • dir x ∂angleLaw = 0 := by
  have ha : 0 < 1 - r := by linarith
  have hcont := continuous_rho hSc hSv hr0 hr1 hlo hhi
  have hvol_eq := volume_eq_polar hSc hSv ha hlo hhi hcont
  have hvol_pos : 0 < (volume S).toReal := by
    rw [hvol_eq]
    have hsq : ∀ x : ℝ, (1 - r) ^ 2 ≤ (rho S (centroid S) x) ^ 2 := fun x =>
      pow_le_pow_left₀ ha.le (rho_bounds ha.le hlo hhi x).1 2
    have hle : ∫ _x, (1 - r) ^ 2 ∂angleLaw ≤ ∫ x, (rho S (centroid S) x) ^ 2 ∂angleLaw := by
      refine MeasureTheory.integral_mono (integrable_const _) ?_ hsq
      refine Integrable.of_bound (hcont.pow 2).aestronglyMeasurable ((1 + r) ^ 2)
        (Filter.Eventually.of_forall fun x => ?_)
      have hbd := rho_bounds ha.le hlo hhi x
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (le_trans ha.le hbd.1) hbd.2 2
    have hconst : ∫ _x, (1 - r) ^ 2 ∂angleLaw = (1 - r) ^ 2 := by
      simp [MeasureTheory.integral_const]
    rw [hconst] at hle
    have : 0 < Real.pi * (1 - r) ^ 2 := by positivity
    linarith [mul_le_mul_of_nonneg_left hle Real.pi_pos.le]
  have hmom := firstMoment_eq_polar hSc hSv ha hlo hhi hcont
  rw [integral_sub_centroid hSc hvol_pos] at hmom
  have hcoef : ((2 * Real.pi / 3 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hrho3 : ∫ x, ((rho S (centroid S) x) ^ 3 : ℝ) • dir x ∂angleLaw = 0 :=
    (mul_eq_zero.mp hmom.symm).resolve_left hcoef
  have hsplit : (fun x : ℝ => chart S x • dir x) =
      fun x : ℝ => (1 / 3 : ℝ) • (dir x - ((rho S (centroid S) x) ^ 3 : ℝ) • dir x) := by
    funext x
    unfold chart
    simp only [Complex.real_smul]
    push_cast
    ring
  rw [hsplit, MeasureTheory.integral_smul]
  have hInt1 : Integrable dir angleLaw := by
    have hbd : ∀ x, ‖dir x‖ ≤ 1 := fun x => (norm_dir x).le
    exact Integrable.of_bound (by unfold dir; fun_prop) 1 (Filter.Eventually.of_forall hbd)
  have hInt2 : Integrable (fun x => ((rho S (centroid S) x) ^ 3 : ℝ) • dir x) angleLaw := by
    have hbd : ∀ x, ‖((rho S (centroid S) x) ^ 3 : ℝ) • dir x‖ ≤ (1 + r) ^ 3 := by
      intro x
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (le_trans ha.le (rho_bounds ha.le hlo hhi x).1) 3),
        norm_dir, mul_one]
      exact pow_le_pow_left₀ (le_trans ha.le (rho_bounds ha.le hlo hhi x).1)
        (rho_bounds ha.le hlo hhi x).2 3
    exact Integrable.of_bound ((hcont.pow 3).aestronglyMeasurable.smul
      (by unfold dir; fun_prop)) ((1 + r) ^ 3) (Filter.Eventually.of_forall hbd)
  rw [MeasureTheory.integral_sub hInt1 hInt2, integral_dir_angleLaw, hrho3, sub_self, smul_zero]

/- ### Section 3: One-step intersection `J` and ray-shift estimate -/

lemma rho_inter_rotate {S : Set ℂ} {r : ℝ} (θ : ℝ)
    (hSc : IsCompact S) (hSv : Convex ℝ S) (hr1 : r ≤ 1 / 2)
    (hlo : closedBall (centroid S) (1 - r) ⊆ S)
    (hhi : S ⊆ closedBall (centroid S) (1 + r)) (x : ℝ) :
    rho (S ∩ rotateAbout (centroid S) θ '' S) (centroid S) x =
      min (rho S (centroid S) x) (rho S (centroid S) (x - θ)) := by
  let c := centroid S
  let J := S ∩ rotateAbout c θ '' S
  have ha : 0 < 1 - r := by linarith
  have hrot_inv : ∀ z : ℂ, z ∈ rotateAbout c θ '' S ↔ rotateAbout c (-θ) z ∈ S := by
    intro z
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa [rotateAbout, Complex.exp_neg] using hw
    · intro hz
      refine ⟨rotateAbout c (-θ) z, hz, ?_⟩
      simp [rotateAbout, Complex.exp_neg]
  have hJc : IsCompact J :=
    hSc.inter (hSc.image (by unfold rotateAbout; fun_prop))
  have hJv : Convex ℝ J := by
    refine hSv.inter ?_
    let f : ℂ →ᵃ[ℝ] ℂ :=
      { toFun := rotateAbout c θ
        linear := (ContinuousLinearMap.mulLeftRight ℝ ℂ (Complex.exp ((θ : ℂ) * Complex.I)) 1).toLinearMap
        map_vadd' := by
          intro p v
          simp only [vadd_eq_add, ContinuousLinearMap.coe_coe,
            ContinuousLinearMap.mulLeftRight_apply, mul_one, rotateAbout]
          ring }
    have hf : rotateAbout c θ '' S = f '' S := rfl
    rw [hf]
    exact hSv.affine_image f
  have hJlo : closedBall c (1 - r) ⊆ J := by
    intro z hz
    refine ⟨hlo hz, (hrot_inv z).mpr (hlo ?_)⟩
    rw [mem_closedBall, dist_eq_norm] at hz ⊢
    unfold rotateAbout
    rw [add_sub_cancel_left, norm_mul,
      show ‖Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)‖ = 1 by
        simpa using Complex.norm_exp_ofReal_mul_I (-θ), one_mul]
    exact hz
  have hJhi : J ⊆ closedBall c (1 + r) := Set.inter_subset_left.trans hhi
  apply le_antisymm
  · have hmem : c + (rho J c x : ℂ) * dir x ∈ J := rho_mem hJc ha.le hJlo hJhi x
    have hR0 : 0 ≤ rho J c x := le_trans ha.le (rho_bounds ha.le hJlo hJhi x).1
    refine le_min ?_ ?_
    · exact (mem_ray_iff_le_rho hSc hSv ha hlo hhi x hR0).mp hmem.1
    · have h2 := (hrot_inv _).mp hmem.2
      rw [rotateAbout_ray] at h2
      exact (mem_ray_iff_le_rho hSc hSv ha hlo hhi (x - θ) hR0).mp h2
  · set m := min (rho S c x) (rho S c (x - θ))
    have hm0 : 0 ≤ m := le_min (le_trans ha.le (rho_bounds ha.le hlo hhi x).1)
      (le_trans ha.le (rho_bounds ha.le hlo hhi (x - θ)).1)
    have h1 : c + (m : ℂ) * dir x ∈ S :=
      (mem_ray_iff_le_rho hSc hSv ha hlo hhi x hm0).mpr (min_le_left _ _)
    have h2 : c + (m : ℂ) * dir (x - θ) ∈ S :=
      (mem_ray_iff_le_rho hSc hSv ha hlo hhi (x - θ) hm0).mpr (min_le_right _ _)
    have hmem : c + (m : ℂ) * dir x ∈ J :=
      ⟨h1, (hrot_inv _).mpr (by rw [rotateAbout_ray]; exact h2)⟩
    exact (mem_ray_iff_le_rho hJc hJv ha hJlo hJhi x hm0).mp hmem

/-- Ray-shift boundary equality: if `c' + R * dir x = c + T * dir y` with `R = rho J c' x`,
then `T = rho J c y`. -/
lemma ray_shift_eq_rho {J : Set ℂ} {c c' : ℂ} {a b a' b' x y T : ℝ}
    (hJc : IsCompact J) (hJv : Convex ℝ J) (ha : 0 < a) (ha' : 0 < a')
    (hlo : closedBall c a ⊆ J) (hhi : J ⊆ closedBall c b)
    (hlo' : closedBall c' a' ⊆ J) (hhi' : J ⊆ closedBall c' b')
    (hT : 0 < T)
    (heq : c' + (rho J c' x : ℂ) * dir x = c + (T : ℂ) * dir y) :
    T = rho J c y := by
  have hR_mem : c' + (rho J c' x : ℂ) * dir x ∈ J := rho_mem hJc ha'.le hlo' hhi' x
  have hT_le : T ≤ rho J c y :=
    (mem_ray_iff_le_rho hJc hJv ha hlo hhi y hT.le).mp (heq ▸ hR_mem)
  apply le_antisymm hT_le
  by_contra hlt
  push Not at hlt
  set T' := rho J c y
  have hT'pos : 0 < T' := lt_trans hT hlt
  have hT'_mem : c + (T' : ℂ) * dir y ∈ J := rho_mem hJc ha.le hlo hhi y
  let lam : ℝ := T / T'
  have hlam0 : 0 ≤ lam := div_nonneg hT.le hT'pos.le
  have hlam1 : 0 < 1 - lam := sub_pos.mpr ((div_lt_one hT'pos).mpr hlt)
  let ε : ℝ := (1 - lam) * a
  have hε_pos : 0 < ε := mul_pos hlam1 ha
  have hw_mem : c + (a : ℂ) * dir x ∈ J := by
    apply hlo
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ha.le, norm_dir, mul_one]
  have hcomb := hJv hw_mem hT'_mem hlam1.le hlam0 (sub_add_cancel 1 lam)
  have hcomb_eq : (1 - lam) • (c + (a : ℂ) * dir x) + lam • (c + (T' : ℂ) * dir y) =
      c' + ((rho J c' x + ε : ℝ) : ℂ) * dir x := by
    have hmul : (lam : ℂ) * (T' : ℂ) = (T : ℂ) := by
      dsimp [lam]; push_cast; exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hT'pos.ne')
    calc (1 - lam) • (c + (a : ℂ) * dir x) + lam • (c + (T' : ℂ) * dir y)
        = (((1 - lam : ℝ) : ℂ) + (lam : ℂ)) * c + ((lam : ℂ) * (T' : ℂ)) * dir y +
            (((1 - lam) * a : ℝ) : ℂ) * dir x := by
          simp only [Complex.real_smul]; push_cast; ring
      _ = (c + (T : ℂ) * dir y) + (ε : ℂ) * dir x := by
          rw [hmul]; dsimp [ε]; push_cast; ring
      _ = (c' + (rho J c' x : ℂ) * dir x) + (ε : ℂ) * dir x := by rw [← heq]
      _ = c' + ((rho J c' x + ε : ℝ) : ℂ) * dir x := by push_cast; ring
  rw [hcomb_eq] at hcomb
  have hRpos : 0 ≤ rho J c' x + ε := by
    have := (rho_bounds ha'.le hlo' hhi' x).1
    linarith
  have hle := (mem_ray_iff_le_rho hJc hJv ha' hlo' hhi' x hRpos).mp hcomb
  linarith

lemma cubic_quot_err {r u v : ℝ} (hr0 : 0 ≤ r) (hr100 : r ≤ 1 / 100)
    (hu1 : 1 - r ≤ u) (hu2 : u ≤ 1 + r) (hv1 : 1 - 13 * r ≤ v) (hv2 : v ≤ 1 + 13 * r) :
    |(u ^ 2 + u * v + v ^ 2) / 3 - 1| ≤ 28 * r := by
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg r]

/-- Pointwise cubic-chart error bound when shifting center from `c` to `centroid J`. -/
lemma pointwise_chart_error {J : Set ℂ} {c a : ℂ} {r d : ℝ} {g : ℝ → ℝ}
    (hJc : IsCompact J) (hJv : Convex ℝ J) (hr0 : 0 ≤ r) (hr100 : r ≤ 1 / 100)
    (hJlo : closedBall c (1 - r) ⊆ J) (hJhi : J ⊆ closedBall c (1 + r))
    (hd_nn : 0 ≤ d) (hd_le : d ≤ 4 * r)
    (hδ_norm : ‖centroid J - c‖ ≤ 3 * d)
    (hδa_norm : ‖(centroid J - c) + a‖ ≤ 8 * r * d)
    (hg_eq : ∀ x, g x = (1 - (rho J c x) ^ 3) / 3) (x : ℝ) :
    |chart J x - (g x - (a * star (dir x)).re)| ≤ 20000 * Real.sqrt r * d := by
  have hr12 : r ≤ 1 / 2 := hr100.trans (by norm_num)
  have ha : 0 < 1 - r := by linarith
  let c' := centroid J
  let δ : ℂ := c' - c
  have hδ_r : ‖δ‖ ≤ 12 * r := by
    have : ‖δ‖ ≤ 3 * d := hδ_norm
    linarith
  have ha' : 0 < 1 - 13 * r := by linarith
  have hJlo' : closedBall c' (1 - 13 * r) ⊆ J := by
    intro z hz
    apply hJlo
    rw [mem_closedBall] at hz ⊢
    calc dist z c ≤ dist z c' + dist c' c := dist_triangle z c' c
      _ ≤ (1 - 13 * r) + 12 * r := add_le_add hz (by rw [dist_eq_norm]; exact hδ_r)
      _ = 1 - r := by ring
  have hJhi' : J ⊆ closedBall c' (1 + 13 * r) := by
    intro z hz
    rw [mem_closedBall]
    calc dist z c' ≤ dist z c + dist c c' := dist_triangle z c c'
      _ ≤ (1 + r) + 12 * r := add_le_add (hJhi hz) (by rw [dist_comm, dist_eq_norm]; exact hδ_r)
      _ = 1 + 13 * r := by ring
  set R : ℝ := rho J c' x
  have hR_bd : 1 - 13 * r ≤ R ∧ R ≤ 1 + 13 * r := rho_bounds ha'.le hJlo' hJhi' x
  have hrho_bd : 1 - r ≤ rho J c x ∧ rho J c x ≤ 1 + r := rho_bounds ha.le hJlo hJhi x
  let w : ℂ := δ * star (dir x)
  have hw_norm : ‖w‖ = ‖δ‖ := by
    dsimp [w]; rw [norm_mul, Complex.norm_conj, norm_dir, mul_one]
  have hRw_re : 0 < ((R : ℂ) + w).re := by
    have hwre : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
    have := (abs_le.mp hwre).1
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith
  have hRw_ne : (R : ℂ) + w ≠ 0 := by
    intro h0; rw [h0] at hRw_re; simp at hRw_re
  set T : ℝ := ‖(R : ℂ) + w‖
  have hT_pos : 0 < T := norm_pos_iff.mpr hRw_ne
  set φ : ℝ := Complex.arg ((R : ℂ) + w)
  set y : ℝ := x + φ
  have hpol : (R : ℂ) + w = (T : ℂ) * dir φ := by
    dsimp [T, φ, dir]
    exact (Complex.norm_mul_exp_arg_mul_I ((R : ℂ) + w)).symm
  have hray_eq : c' + (R : ℂ) * dir x = c + (T : ℂ) * dir y := by
    have hmul := congrArg (fun z : ℂ => z * dir x) hpol
    have hconj_mul : (starRingEnd ℂ) (dir x) * dir x = 1 := by
      rw [mul_comm, ← Complex.star_def, dir_mul_star]
    have hlhs : ((R : ℂ) + w) * dir x = δ + (R : ℂ) * dir x := by
      dsimp [w]
      rw [add_mul, mul_assoc, hconj_mul, mul_one, add_comm]
    have hrhs : (T : ℂ) * dir φ * dir x = (T : ℂ) * dir y := by
      dsimp [y]; rw [dir_add]; ring
    rw [hlhs, hrhs] at hmul
    calc c' + (R : ℂ) * dir x = c + (δ + (R : ℂ) * dir x) := by dsimp [δ, c']; ring
      _ = c + (T : ℂ) * dir y := by rw [hmul]
  have hT_eq : T = rho J c y :=
    ray_shift_eq_rho hJc hJv ha ha' hJlo hJhi hJlo' hJhi' hT_pos hray_eq
  have hT_bd : 1 - r ≤ T ∧ T ≤ 1 + r := by
    rw [hT_eq]; exact rho_bounds ha.le hJlo hJhi y
  have hTcos : T * Real.cos φ = R + w.re := by
    have hre := congrArg Complex.re hpol
    simp only [Complex.add_re, Complex.ofReal_re, dir, Complex.exp_mul_I, Complex.mul_re,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.sin_ofReal_im, mul_one] at hre
    linarith
  have hTsin : T * Real.sin φ = w.im := by
    have him := congrArg Complex.im hpol
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, dir, Complex.exp_mul_I, Complex.mul_im,
      Complex.cos_ofReal_im, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, mul_zero, add_zero, Complex.sin_ofReal_re, mul_one, zero_mul] at him
    linarith
  have hcos_nn : 0 ≤ Real.cos φ := by
    have : 0 < T * Real.cos φ := by rw [hTcos]; simpa using hRw_re
    exact (mul_pos_iff_of_pos_left hT_pos).mp this |>.le
  have hsin_le : |Real.sin φ| ≤ 6 * d := by
    have h1 : T * |Real.sin φ| = |w.im| := by
      rw [← abs_of_pos hT_pos, ← abs_mul, hTsin]
    have h2 : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
    rw [hw_norm] at h2
    have hT_half : (1 / 2 : ℝ) ≤ T := by linarith [hT_bd.1]
    have h3 : (1 / 2 : ℝ) * |Real.sin φ| ≤ T * |Real.sin φ| :=
      mul_le_mul_of_nonneg_right hT_half (abs_nonneg _)
    linarith
  have h1mcos : 1 - Real.cos φ ≤ 144 * r * d := by
    have h1 : 1 - Real.cos φ ≤ (Real.sin φ) ^ 2 := by
      have hsc : (Real.sin φ) ^ 2 = (1 - Real.cos φ) * (1 + Real.cos φ) := by
        nlinarith [Real.sin_sq_add_cos_sq φ]
      have h2 : 1 - Real.cos φ ≤ (1 - Real.cos φ) * (1 + Real.cos φ) :=
        le_mul_of_one_le_right (sub_nonneg.mpr (Real.cos_le_one φ)) (by linarith)
      linarith
    have h2 : (Real.sin φ) ^ 2 ≤ (6 * d) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
    have h3 : (6 * d) ^ 2 ≤ 144 * r * d := by
      have : 36 * d ≤ 144 * r := by linarith
      calc (6 * d) ^ 2 = (36 * d) * d := by ring
        _ ≤ (144 * r) * d := mul_le_mul_of_nonneg_right this hd_nn
        _ = 144 * r * d := by ring
    linarith
  have hT_approx : |T - (R + w.re)| ≤ 288 * r * d := by
    have heq : T - (R + w.re) = T * (1 - Real.cos φ) := by linarith
    rw [heq, abs_of_nonneg (mul_nonneg hT_pos.le (sub_nonneg.mpr (Real.cos_le_one φ)))]
    calc T * (1 - Real.cos φ) ≤ 2 * (144 * r * d) :=
          mul_le_mul (by linarith [hT_bd.2]) h1mcos (sub_nonneg.mpr (Real.cos_le_one φ)) (by norm_num)
      _ = 288 * r * d := by ring
  have hsr_ge : r ≤ Real.sqrt r := by
    have hsq : r ^ 2 ≤ r := by
      calc r ^ 2 = r * r := sq r
        _ ≤ r * 1 := mul_le_mul_of_nonneg_left (by linarith) hr0
        _ = r := mul_one r
    calc r = Real.sqrt (r ^ 2) := (Real.sqrt_sq hr0).symm
      _ ≤ Real.sqrt r := Real.sqrt_le_sqrt hsq
  have hrd_le_srd : r * d ≤ Real.sqrt r * d :=
    mul_le_mul_of_nonneg_right hsr_ge hd_nn
  have hlip : |T - rho J c x| ≤ 306 * Real.sqrt r * d := by
    rw [hT_eq]
    have hyx : y - x = φ := by dsimp [y]; ring
    have hbd := rho_sub_le_of_cos_nonneg hJc hJv hr0 hr12 hJlo hJhi (by rw [hyx]; exact hcos_nn)
    rw [hyx] at hbd
    have hfrac : 2 * (1 + r) / (1 - r) ≤ 3 := by
      rw [div_le_iff₀ ha]; linarith
    have h1 : (1 + r) * (1 - Real.cos φ) ≤ 288 * r * d := by
      calc (1 + r) * (1 - Real.cos φ) ≤ 2 * (144 * r * d) :=
            mul_le_mul (by linarith) h1mcos (sub_nonneg.mpr (Real.cos_le_one φ)) (by norm_num)
        _ = 288 * r * d := by ring
    have h2 : (2 * (1 + r) * Real.sqrt r / (1 - r)) * |Real.sin φ| ≤ 18 * Real.sqrt r * d := by
      have heq : 2 * (1 + r) * Real.sqrt r / (1 - r) = (2 * (1 + r) / (1 - r)) * Real.sqrt r := by ring
      rw [heq]
      have h2a : (2 * (1 + r) / (1 - r)) * Real.sqrt r ≤ 3 * Real.sqrt r :=
        mul_le_mul_of_nonneg_right hfrac (Real.sqrt_nonneg r)
      calc (2 * (1 + r) / (1 - r)) * Real.sqrt r * |Real.sin φ|
          ≤ (3 * Real.sqrt r) * (6 * d) :=
            mul_le_mul h2a hsin_le (abs_nonneg _) (by positivity)
        _ = 18 * Real.sqrt r * d := by ring
    linarith
  have hR_err : |rho J c x - R - w.re| ≤ 594 * Real.sqrt r * d := by
    calc |rho J c x - R - w.re|
        = |(rho J c x - T) + (T - (R + w.re))| := by ring_nf
      _ ≤ |rho J c x - T| + |T - (R + w.re)| := abs_add_le _ _
      _ = |T - rho J c x| + |T - (R + w.re)| := by rw [abs_sub_comm]
      _ ≤ 306 * Real.sqrt r * d + 288 * r * d := add_le_add hlip hT_approx
      _ ≤ 594 * Real.sqrt r * d := by linarith
  have hR_diff_bd : |rho J c x - R| ≤ 597 * d := by
    have hwre : |w.re| ≤ 3 * d := (Complex.abs_re_le_norm w).trans (by rw [hw_norm]; exact hδ_norm)
    have hsr1 : Real.sqrt r ≤ 1 := by
      rw [Real.sqrt_le_one]; linarith
    have hsrd_le : Real.sqrt r * d ≤ d := by
      calc Real.sqrt r * d ≤ 1 * d := mul_le_mul_of_nonneg_right hsr1 hd_nn
        _ = d := one_mul d
    calc |rho J c x - R|
        = |(rho J c x - R - w.re) + w.re| := by ring_nf
      _ ≤ |rho J c x - R - w.re| + |w.re| := abs_add_le _ _
      _ ≤ 594 * Real.sqrt r * d + 3 * d := add_le_add hR_err hwre
      _ ≤ 597 * d := by linarith
  let Q : ℝ := ((rho J c x) ^ 2 + rho J c x * R + R ^ 2) / 3
  have hQ_err : |Q - 1| ≤ 28 * r :=
    cubic_quot_err hr0 hr100 hrho_bd.1 hrho_bd.2 hR_bd.1 hR_bd.2
  have hδa_re : |((δ + a) * star (dir x)).re| ≤ 8 * r * d := by
    calc |((δ + a) * star (dir x)).re|
        ≤ ‖(δ + a) * star (dir x)‖ := Complex.abs_re_le_norm _
      _ = ‖δ + a‖ := by
          rw [norm_mul, Complex.star_def, Complex.norm_conj, norm_dir, mul_one]
      _ ≤ 8 * r * d := hδa_norm
  have hchart_decomp :
      chart J x - (g x - (a * star (dir x)).re) =
        (rho J c x - R) * (Q - 1) + (rho J c x - R - w.re) + ((δ + a) * star (dir x)).re := by
    rw [hg_eq x]
    unfold chart
    dsimp [Q, R, c', w]
    rw [add_mul, Complex.add_re]
    ring
  rw [hchart_decomp]
  have htri1 := abs_add_le ((rho J c x - R) * (Q - 1) + (rho J c x - R - w.re))
    (((δ + a) * star (dir x)).re)
  have htri2 := abs_add_le ((rho J c x - R) * (Q - 1)) (rho J c x - R - w.re)
  have hm1 : |(rho J c x - R) * (Q - 1)| ≤ 16716 * r * d := by
    rw [abs_mul]
    calc |rho J c x - R| * |Q - 1|
        ≤ (597 * d) * (28 * r) := mul_le_mul hR_diff_bd hQ_err (abs_nonneg _) (by positivity)
      _ = 16716 * r * d := by ring
  have hsrd_nn : 0 ≤ Real.sqrt r * d := mul_nonneg (Real.sqrt_nonneg r) hd_nn
  linarith

/-- One-step intersection approximation for a fixed rotation angle `θ`. -/
lemma step_intersection_approx {S : Set ℂ} {r : ℝ}
    (hSc : IsCompact S) (hSv : Convex ℝ S) (hr0 : 0 ≤ r) (hr100 : r ≤ 1 / 100)
    (hSlo : closedBall (centroid S) (1 - r) ⊆ S)
    (hShi : S ⊆ closedBall (centroid S) (1 + r))
    (hcont_f : Continuous (chart S))
    (hharm_f : ∫ x, chart S x • dir x ∂angleLaw = 0)
    (hf_bd : ∀ x, |chart S x| ≤ 2 * r) (θ : ℝ) :
    let c := centroid S
    let J := S ∩ rotateAbout c θ '' S
    let g : ℝ → ℝ := fun x => max (chart S x) (chart S (x - θ))
    let d : ℝ := ∫ x, g x - chart S x ∂angleLaw
    let a : ℂ := (2 : ℝ) • ∫ x, g x • dir x ∂angleLaw
    dist (centroid J) c ≤ 3 * d ∧
      ∀ x, |chart J x - (g x - (a * star (dir x)).re)| ≤ 20000 * Real.sqrt r * d := by
  have hr12 : r ≤ 1 / 2 := hr100.trans (by norm_num)
  have ha : 0 < 1 - r := by linarith
  let c := centroid S
  let J := S ∩ rotateAbout c θ '' S
  let f := chart S
  let g : ℝ → ℝ := fun x => max (f x) (f (x - θ))
  let d : ℝ := ∫ x, g x - f x ∂angleLaw
  let a : ℂ := (2 : ℝ) • ∫ x, g x • dir x ∂angleLaw
  have hrot_inv : ∀ z : ℂ, z ∈ rotateAbout c θ '' S ↔ rotateAbout c (-θ) z ∈ S := by
    intro z
    constructor
    · rintro ⟨w, hw, rfl⟩; simpa [rotateAbout, Complex.exp_neg] using hw
    · intro hz; refine ⟨rotateAbout c (-θ) z, hz, by simp [rotateAbout, Complex.exp_neg]⟩
  have hJc : IsCompact J :=
    hSc.inter (hSc.image (by unfold rotateAbout; fun_prop))
  have hJv : Convex ℝ J := by
    refine hSv.inter ?_
    let aff : ℂ →ᵃ[ℝ] ℂ :=
      { toFun := rotateAbout c θ
        linear := (ContinuousLinearMap.mulLeftRight ℝ ℂ (Complex.exp ((θ : ℂ) * Complex.I)) 1).toLinearMap
        map_vadd' := by
          intro p v
          simp only [vadd_eq_add, ContinuousLinearMap.coe_coe,
            ContinuousLinearMap.mulLeftRight_apply, mul_one, rotateAbout]
          ring }
    exact hSv.affine_image aff
  have hJlo : closedBall c (1 - r) ⊆ J := by
    intro z hz
    refine ⟨hSlo hz, (hrot_inv z).mpr (hSlo ?_)⟩
    rw [mem_closedBall, dist_eq_norm] at hz ⊢
    unfold rotateAbout
    rw [add_sub_cancel_left, norm_mul,
      show ‖Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)‖ = 1 by
        simpa using Complex.norm_exp_ofReal_mul_I (-θ), one_mul]
    exact hz
  have hJhi : J ⊆ closedBall c (1 + r) := Set.inter_subset_left.trans hShi
  have hcont_rhoJ : Continuous (rho J c) := continuous_rho hJc hJv hr0 hr12 hJlo hJhi
  have hrhoJ_eq : ∀ x, rho J c x = min (rho S c x) (rho S c (x - θ)) :=
    fun x => rho_inter_rotate θ hSc hSv hr12 hSlo hShi x
  have hg_eq : ∀ x, g x = (1 - (rho J c x) ^ 3) / 3 := by
    intro x
    rw [hrhoJ_eq x]
    dsimp [g, f, chart]
    rcases le_total (rho S c x) (rho S c (x - θ)) with hle | hle
    · rw [min_eq_left hle]
      have h3 : (rho S c x) ^ 3 ≤ (rho S c (x - θ)) ^ 3 :=
        pow_le_pow_left₀ (le_trans ha.le (rho_bounds ha.le hSlo hShi x).1) hle 3
      rw [max_eq_left (by linarith)]
    · rw [min_eq_right hle]
      have h3 : (rho S c (x - θ)) ^ 3 ≤ (rho S c x) ^ 3 :=
        pow_le_pow_left₀ (le_trans ha.le (rho_bounds ha.le hSlo hShi (x - θ)).1) hle 3
      rw [max_eq_right (by linarith)]
  have hcont_g : Continuous g := by
    have : g = fun x => (1 - (rho J c x) ^ 3) / 3 := funext hg_eq
    rw [this]; fun_prop
  have hg_bd : ∀ x, |g x| ≤ 2 * r := by
    intro x
    dsimp [g]
    rcases max_choice (f x) (f (x - θ)) with h | h <;> rw [h]
    · exact hf_bd x
    · exact hf_bd (x - θ)
  have hgf_nn : ∀ x, 0 ≤ g x - f x := fun x => sub_nonneg.mpr (le_max_left _ _)
  have hgf_le : ∀ x, g x - f x ≤ 4 * r := fun x => by
    have h1 := (abs_le.mp (hg_bd x)).2
    have h2 := (abs_le.mp (hf_bd x)).1
    linarith
  have hd_nn : 0 ≤ d := MeasureTheory.integral_nonneg hgf_nn
  have hd_le : d ≤ 4 * r := by
    have hint_gf : Integrable (fun x => g x - f x) angleLaw :=
      Integrable.of_bound (hcont_g.sub hcont_f).aestronglyMeasurable (4 * r)
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (hgf_nn x)]; exact hgf_le x)
    calc d ≤ ∫ _x, (4 * r) ∂angleLaw :=
          MeasureTheory.integral_mono hint_gf (integrable_const _) hgf_le
      _ = 4 * r := by simp [MeasureTheory.integral_const]
  have ha_eq_diff : a = (2 : ℝ) • ∫ x, (g x - f x) • dir x ∂angleLaw := by
    change (2 : ℝ) • ∫ x, g x • dir x ∂angleLaw = (2 : ℝ) • ∫ x, (g x - f x) • dir x ∂angleLaw
    congr 1
    have hIntG : Integrable (fun x => g x • dir x) angleLaw :=
      Integrable.of_bound (hcont_g.aestronglyMeasurable.smul (by unfold dir; fun_prop)) (2 * r)
        (Filter.Eventually.of_forall fun x => by
          rw [norm_smul, Real.norm_eq_abs, norm_dir, mul_one]; exact hg_bd x)
    have hIntF : Integrable (fun x => f x • dir x) angleLaw :=
      Integrable.of_bound (hcont_f.aestronglyMeasurable.smul (by unfold dir; fun_prop)) (2 * r)
        (Filter.Eventually.of_forall fun x => by
          rw [norm_smul, Real.norm_eq_abs, norm_dir, mul_one]; exact hf_bd x)
    have hsub : (fun x => (g x - f x) • dir x) = fun x => g x • dir x - f x • dir x := by
      funext x; rw [sub_smul]
    rw [hsub, MeasureTheory.integral_sub hIntG hIntF, hharm_f, sub_zero]
  have ha_norm : ‖a‖ ≤ 2 * d := by
    rw [ha_eq_diff, norm_smul, Real.norm_of_nonneg (by norm_num)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc ‖∫ x, (g x - f x) • dir x ∂angleLaw‖
        ≤ ∫ x, ‖(g x - f x) • dir x‖ ∂angleLaw := MeasureTheory.norm_integral_le_integral_norm _
      _ = d := by
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          dsimp only
          rw [norm_smul, Real.norm_of_nonneg (hgf_nn x), norm_dir, mul_one]
  have hvolJ_eq : (volume J).toReal = Real.pi * ∫ x, (rho J c x) ^ 2 ∂angleLaw :=
    volume_eq_polar hJc hJv ha hJlo hJhi hcont_rhoJ
  have hIntRho2 : Integrable (fun x => (rho J c x) ^ 2) angleLaw :=
    Integrable.of_bound (hcont_rhoJ.pow 2).aestronglyMeasurable ((1 + r) ^ 2)
      (Filter.Eventually.of_forall fun x => by
        have hbd := rho_bounds ha.le hJlo hJhi x
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (le_trans ha.le hbd.1) hbd.2 2)
  have hvolJ_lo : Real.pi * (1 - r) ^ 2 ≤ (volume J).toReal := by
    rw [hvolJ_eq]
    refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
    calc (1 - r) ^ 2 = ∫ _x, (1 - r) ^ 2 ∂angleLaw := by simp [MeasureTheory.integral_const]
      _ ≤ ∫ x, (rho J c x) ^ 2 ∂angleLaw :=
          MeasureTheory.integral_mono (integrable_const _) hIntRho2 fun x =>
            pow_le_pow_left₀ ha.le (rho_bounds ha.le hJlo hJhi x).1 2
  have hvolJ_hi : (volume J).toReal ≤ Real.pi * (1 + r) ^ 2 := by
    rw [hvolJ_eq]
    refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
    calc ∫ x, (rho J c x) ^ 2 ∂angleLaw ≤ ∫ _x, (1 + r) ^ 2 ∂angleLaw :=
          MeasureTheory.integral_mono hIntRho2 (integrable_const _) fun x =>
            pow_le_pow_left₀ (le_trans ha.le (rho_bounds ha.le hJlo hJhi x).1)
              (rho_bounds ha.le hJlo hJhi x).2 2
      _ = (1 + r) ^ 2 := by simp [MeasureTheory.integral_const]
  have hvolJ_pos : 0 < (volume J).toReal := lt_of_lt_of_le (by positivity) hvolJ_lo
  let δ : ℂ := centroid J - c
  have hmomJ : ∫ z in J, (z - c) ∂volume = (-Real.pi) • a := by
    rw [firstMoment_eq_polar hJc hJv ha hJlo hJhi hcont_rhoJ]
    have hsplit : (fun x : ℝ => ((rho J c x) ^ 3 : ℝ) • dir x) =
        fun x : ℝ => dir x - (3 : ℝ) • (g x • dir x) := by
      funext x; rw [hg_eq x]; simp only [Complex.real_smul]; push_cast; ring
    have hIntU : Integrable dir angleLaw :=
      Integrable.of_bound (by unfold dir; fun_prop) 1
        (Filter.Eventually.of_forall fun x => (norm_dir x).le)
    have hInt3G : Integrable (fun x => (3 : ℝ) • (g x • dir x)) angleLaw :=
      Integrable.of_bound
        ((hcont_g.aestronglyMeasurable.smul (by unfold dir; fun_prop)).const_smul (3 : ℝ))
        (6 * r)
        (Filter.Eventually.of_forall fun x => by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_smul, Real.norm_eq_abs,
            norm_dir, mul_one]
          linarith [hg_bd x])
    rw [hsplit, MeasureTheory.integral_sub hIntU hInt3G, integral_dir_angleLaw, zero_sub,
      MeasureTheory.integral_smul, ← Complex.real_smul, smul_neg, smul_smul]
    dsimp [a]
    push_cast
    ring
  have hδ_eq : δ = (-(Real.pi / (volume J).toReal)) • a := by
    have hcent : ∫ z in J, (z - c) ∂volume = (volume J).toReal • δ := by
      have hint1 : IntegrableOn (fun z : ℂ => z) J volume :=
        continuous_id.continuousOn.integrableOn_compact hJc
      have hint2 : IntegrableOn (fun _ : ℂ => c) J volume :=
        integrableOn_const (hs := hJc.measure_lt_top.ne)
      rw [MeasureTheory.integral_sub hint1 hint2, MeasureTheory.setIntegral_const, Measure.real_def]
      dsimp [δ, centroid]
      have hne : ((volume J).toReal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hvolJ_pos.ne'
      push_cast
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    rw [hcent] at hmomJ
    have h1 := congrArg (fun z : ℂ => ((volume J).toReal)⁻¹ • z) hmomJ
    simp only [smul_smul, inv_mul_cancel₀ hvolJ_pos.ne', one_smul] at h1
    rw [h1]
    congr 1
    ring
  have hδ_norm : ‖δ‖ ≤ 3 * d := by
    rw [hδ_eq, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (div_pos Real.pi_pos hvolJ_pos)]
    have hfrac : Real.pi / (volume J).toReal ≤ 3 / 2 := by
      rw [div_le_iff₀ hvolJ_pos]
      have : (1 - r) ^ 2 ≥ 2 / 3 := by nlinarith
      nlinarith [Real.pi_pos]
    calc Real.pi / (volume J).toReal * ‖a‖
        ≤ (3 / 2) * (2 * d) := mul_le_mul hfrac ha_norm (norm_nonneg _) (by norm_num)
      _ = 3 * d := by ring
  have hδa_norm : ‖δ + a‖ ≤ 8 * r * d := by
    have heq : δ + a = (1 - Real.pi / (volume J).toReal) • a := by
      rw [hδ_eq]; module
    rw [heq, norm_smul, Real.norm_eq_abs]
    have hcoef : |1 - Real.pi / (volume J).toReal| ≤ 4 * r := by
      have heq2 : 1 - Real.pi / (volume J).toReal = ((volume J).toReal - Real.pi) / (volume J).toReal := by
        field_simp [hvolJ_pos.ne']
      rw [heq2, abs_div, abs_of_pos hvolJ_pos, div_le_iff₀ hvolJ_pos, abs_le]
      have h1 : Real.pi * (1 - 2 * r) ≤ (volume J).toReal := by
        nlinarith [hvolJ_lo, Real.pi_pos, sq_nonneg r]
      have h2 : (volume J).toReal ≤ Real.pi * (1 + 3 * r) := by
        nlinarith [hvolJ_hi, Real.pi_pos, hr0, hr100]
      have h3 : 3 * r * Real.pi ≤ 4 * r * (volume J).toReal := by
        have hvol34 : (3 / 4 : ℝ) * Real.pi ≤ (volume J).toReal := by
          nlinarith [h1, Real.pi_pos, hr100]
        nlinarith [hr0]
      constructor <;> linarith
    calc |1 - Real.pi / (volume J).toReal| * ‖a‖
        ≤ (4 * r) * (2 * d) := mul_le_mul hcoef ha_norm (norm_nonneg _) (by positivity)
      _ = 8 * r * d := by ring
  refine ⟨by rw [dist_eq_norm]; exact hδ_norm, fun x =>
    pointwise_chart_error hJc hJv hr0 hr100 hJlo hJhi hd_nn hd_le hδ_norm hδa_norm hg_eq x⟩

end MO265431H2

open MO265431H2 OMA.S_mo_265431 MeasureTheory Filter Topology Set Metric

theorem OMA.solution : OMA.R_mo_265431_R1_H4_R2.H2 := by
  intro τ hτ
  let η : ℝ := min (1 / 100) ((τ / 20000) ^ 2)
  have hη_pos : 0 < η := lt_min (by norm_num) (sq_pos_of_pos (by positivity))
  have hη_le100 : η ≤ 1 / 100 := min_le_left _ _
  have hη_le : η ≤ 1 / 2 := hη_le100.trans (by norm_num)
  refine ⟨η, chart, hη_pos, hη_le, ?_⟩
  intro S r hSc hSv hr0 hrη hSlo hShi
  have hr100 : r ≤ 1 / 100 := hrη.trans hη_le100
  have hr12 : r ≤ 1 / 2 := hr100.trans (by norm_num)
  have ha : 0 < 1 - r := by linarith
  have hcont_rhoS : Continuous (rho S (centroid S)) :=
    continuous_rho hSc hSv hr0 hr12 hSlo hShi
  have hcont_f : Continuous (chart S) := by
    unfold chart; fun_prop
  have hper_f : Function.Periodic (chart S) (2 * Real.pi) := by
    intro x; unfold chart; rw [rho_periodic S (centroid S) x]
  have hharm_f : ∫ x, chart S x • Complex.exp ((x : ℂ) * Complex.I) ∂angleLaw = 0 :=
    integral_chart_mul_dir_eq_zero hSc hSv hr0 hr12 hSlo hShi
  have hf_bd : ∀ x, |chart S x| ≤ 2 * r := by
    intro x
    have hbd := rho_bounds ha.le hSlo hShi x
    have h1 : (1 - r) ^ 3 ≤ (rho S (centroid S) x) ^ 3 :=
      pow_le_pow_left₀ ha.le hbd.1 3
    have h2 : (rho S (centroid S) x) ^ 3 ≤ (1 + r) ^ 3 :=
      pow_le_pow_left₀ (le_trans ha.le hbd.1) hbd.2 3
    unfold chart
    rw [abs_le]
    constructor <;> nlinarith [h1, h2, sq_nonneg r, hr0, hr100]
  refine ⟨hcont_f, hper_f, hharm_f, hf_bd, ?_⟩
  intro θ
  have hstep := step_intersection_approx hSc hSv hr0 hr100 hSlo hShi hcont_f hharm_f hf_bd θ
  refine ⟨hstep.1, fun x => ?_⟩
  have hsqrt_le : Real.sqrt r ≤ τ / 20000 := by
    have h1 : r ≤ (τ / 20000) ^ 2 := hrη.trans (min_le_right _ _)
    calc Real.sqrt r ≤ Real.sqrt ((τ / 20000) ^ 2) := Real.sqrt_le_sqrt h1
      _ = τ / 20000 := Real.sqrt_sq (by positivity)
  have hd_nn : 0 ≤ ∫ y, max (chart S y) (chart S (y - θ)) - chart S y ∂angleLaw :=
    MeasureTheory.integral_nonneg fun y => sub_nonneg.mpr (le_max_left _ _)
  calc |chart (S ∩ rotateAbout (centroid S) θ '' S) x -
        (max (chart S x) (chart S (x - θ)) -
          (((2 : ℝ) • ∫ y, max (chart S y) (chart S (y - θ)) • dir y ∂angleLaw) *
            star (dir x)).re)|
      ≤ 20000 * Real.sqrt r *
          ∫ y, max (chart S y) (chart S (y - θ)) - chart S y ∂angleLaw := hstep.2 x
    _ ≤ 20000 * (τ / 20000) *
          ∫ y, max (chart S y) (chart S (y - θ)) - chart S y ∂angleLaw := by nlinarith
    _ = τ * ∫ y, max (chart S y) (chart S (y - θ)) - chart S y ∂angleLaw := by ring
