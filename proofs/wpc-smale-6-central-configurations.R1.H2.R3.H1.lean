import OMAReductions.R_wpc_smale_6_central_configurations_R1_H2_R3
import Mathlib

/-!
# Proof of `wpc-smale-6-central-configurations.R1.H2.R3.H1`

Proves angular uniqueness (up to a common rotation) for cocircular central configurations
in a fixed cyclic order (Cors–Hall–Roberts, Theorem 3.2):
1. On `(0, 2π)`, `‖exp (i t) - 1‖ = 2 sin (t / 2)`, so
   `K t = sin t / ‖exp (i t) - 1‖ ^ 3 = cos (t / 2) / (4 sin (t / 2) ^ 2)`.
2. Its derivative on `(0, π)` is `-(1 + cos u ^ 2) / (4 sin u ^ 3) < 0`, so `K` is strictly
   decreasing on `(0, 2π)` and, by oddness `K (-t) = -K t`, also strictly decreasing on `(-2π, 0)`.
3. Choosing `i₀ ∈ S` maximizing `δ i = x i - y i`, every `j ∈ S.erase i₀` satisfies
   `x j - x i₀ ≤ y j - y i₀` inside the same open interval `(0, 2π)` or `(-2π, 0)`, hence
   `m j * K (y j - y i₀) ≤ m j * K (x j - x i₀)` with strict inequality if `δ j < δ i₀`.
   Since both sums over `S.erase i₀` vanish, `δ j = δ i₀` for all `j ∈ S`.
-/

namespace SmaleAngularUniqueness

open Finset Real

private noncomputable def K (t : ℝ) : ℝ :=
  Real.sin t / ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 3

private lemma norm_exp_sub_one_eq (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ = √(4 * Real.sin (t / 2) ^ 2) := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  congr 1
  have hre : (Complex.exp ((t : ℂ) * Complex.I) - 1).re = Real.cos t - 1 := by
    simp [Complex.exp_ofReal_mul_I_re]
  have him : (Complex.exp ((t : ℂ) * Complex.I) - 1).im = Real.sin t := by
    simp [Complex.exp_ofReal_mul_I_im]
  rw [hre, him]
  have hsc : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
  have hsc2 : Real.sin (t / 2) ^ 2 + Real.cos (t / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (t / 2)
  have hcos : Real.cos t = 2 * Real.cos (t / 2) ^ 2 - 1 := by
    have h := Real.cos_two_mul (t / 2)
    have ht : 2 * (t / 2) = t := by ring
    rwa [ht] at h
  have hexp : (Real.cos t - 1) ^ 2 + Real.sin t ^ 2 =
      (Real.sin t ^ 2 + Real.cos t ^ 2) - 2 * Real.cos t + 1 := by ring
  linarith

private lemma K_neg (t : ℝ) : K (-t) = -K t := by
  unfold K
  rw [norm_exp_sub_one_eq (-t), norm_exp_sub_one_eq t]
  have hneg : (-t : ℝ) / 2 = -(t / 2) := by ring
  rw [hneg, Real.sin_neg, Real.sin_neg, neg_sq, neg_div]

private lemma K_eq_on_Ioo {t : ℝ} (ht0 : 0 < t) (ht2 : t < 2 * Real.pi) :
    K t = Real.cos (t / 2) / (4 * Real.sin (t / 2) ^ 2) := by
  unfold K
  have hsin_pos : 0 < Real.sin (t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin_ne : Real.sin (t / 2) ≠ 0 := hsin_pos.ne'
  have hnorm : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ = 2 * Real.sin (t / 2) := by
    rw [norm_exp_sub_one_eq]
    have h4 : 4 * Real.sin (t / 2) ^ 2 = (2 * Real.sin (t / 2)) ^ 2 := by ring
    rw [h4, Real.sqrt_sq (by linarith)]
  have hsin : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
    have h := Real.sin_two_mul (t / 2)
    have ht : 2 * (t / 2) = t := by ring
    rwa [ht] at h
  rw [hnorm, hsin]
  field_simp [hsin_ne]
  ring

private lemma strictAntiOn_half :
    StrictAntiOn (fun u : ℝ => Real.cos u / (4 * Real.sin u ^ 2)) (Set.Ioo 0 Real.pi) := by
  have hderiv : ∀ u ∈ Set.Ioo 0 Real.pi,
      HasDerivAt (fun u : ℝ => Real.cos u / (4 * Real.sin u ^ 2))
        (((-Real.sin u) * (4 * Real.sin u ^ 2) -
          Real.cos u * (4 * (((2 : ℕ) : ℝ) * Real.sin u ^ (2 - 1) * Real.cos u))) /
          (4 * Real.sin u ^ 2) ^ 2) u := by
    intro u hu
    have hsin_pos : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2
    have hden_ne : 4 * Real.sin u ^ 2 ≠ 0 := by positivity
    exact (Real.hasDerivAt_cos u).fun_div
      (((Real.hasDerivAt_sin u).fun_pow 2).const_mul 4) hden_ne
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 Real.pi) ?_ ?_
  · intro u hu
    exact (hderiv u hu).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ioo] at hu
    rw [(hderiv u hu).deriv]
    have hsin_pos : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2
    have hnum :
        ((-Real.sin u) * (4 * Real.sin u ^ 2) -
          Real.cos u * (4 * (((2 : ℕ) : ℝ) * Real.sin u ^ (2 - 1) * Real.cos u))) < 0 := by
      have hsq : Real.sin u ^ 2 + Real.cos u ^ 2 = 1 := Real.sin_sq_add_cos_sq u
      have heq :
          ((-Real.sin u) * (4 * Real.sin u ^ 2) -
            Real.cos u * (4 * (((2 : ℕ) : ℝ) * Real.sin u ^ (2 - 1) * Real.cos u))) =
          -4 * Real.sin u * (1 + Real.cos u ^ 2) := by
        norm_num
        nlinarith
      rw [heq]
      have hc : 0 < 1 + Real.cos u ^ 2 := by positivity
      nlinarith
    have hden : 0 < (4 * Real.sin u ^ 2) ^ 2 := by positivity
    exact div_neg_of_neg_of_pos hnum hden

private lemma K_strictAntiOn_pos : StrictAntiOn K (Set.Ioo 0 (2 * Real.pi)) := by
  intro s hs t ht hst
  rw [K_eq_on_Ioo hs.1 hs.2, K_eq_on_Ioo ht.1 ht.2]
  exact strictAntiOn_half ⟨by linarith [hs.1], by linarith [hs.2]⟩
    ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by linarith)

private lemma K_strictAntiOn_neg : StrictAntiOn K (Set.Ioo (-2 * Real.pi) 0) := by
  intro s hs t ht hst
  have hlt : K (-s) < K (-t) := K_strictAntiOn_pos
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
    (by linarith)
  rw [K_neg t, K_neg s] at hlt
  linarith

end SmaleAngularUniqueness

theorem OMA.solution : OMA.R_wpc_smale_6_central_configurations_R1_H2_R3.H1 := by
  intro n m S x y hm hx_bal hy_bal hx_rng hy_rng hx_inj hord
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨0, fun _ h => (Finset.notMem_empty _ h).elim⟩
  let δ : Fin n → ℝ := fun i => x i - y i
  obtain ⟨i₀, hi₀S, hi₀_max⟩ := Finset.exists_max_image S δ hS
  refine ⟨δ i₀, fun j hjS => ?_⟩
  by_contra hne
  have hle_j : δ j ≤ δ i₀ := hi₀_max j hjS
  have hlt_j : δ j < δ i₀ := lt_of_le_of_ne hle_j (fun h => hne (by dsimp [δ] at h; linarith))
  have hj_ne : j ≠ i₀ := fun h => by subst h; exact lt_irrefl _ hlt_j
  have hj_er : j ∈ S.erase i₀ := Finset.mem_erase.mpr ⟨hj_ne, hjS⟩
  have hterm_le : ∀ k ∈ S.erase i₀,
      m k * SmaleAngularUniqueness.K (y k - y i₀) ≤
        m k * SmaleAngularUniqueness.K (x k - x i₀) := by
    intro k hk
    obtain ⟨hk_ne, hkS⟩ := Finset.mem_erase.mp hk
    have hdk : δ k ≤ δ i₀ := hi₀_max k hkS
    have hdiff : x k - x i₀ ≤ y k - y i₀ := by dsimp [δ] at hdk; linarith
    have hxne : x k ≠ x i₀ := fun h => hk_ne (hx_inj k hkS i₀ hi₀S h)
    have hK_le : SmaleAngularUniqueness.K (y k - y i₀) ≤ SmaleAngularUniqueness.K (x k - x i₀) := by
      rcases lt_or_gt_of_ne hxne with hlt | hgt
      · have hylt : y k < y i₀ := (hord k hkS i₀ hi₀S).mp hlt
        rcases eq_or_lt_of_le hdiff with heq | hstr
        · rw [heq]
        · exact (SmaleAngularUniqueness.K_strictAntiOn_neg
            ⟨by linarith [(hx_rng k hkS).1, (hx_rng i₀ hi₀S).2], by linarith⟩
            ⟨by linarith [(hy_rng k hkS).1, (hy_rng i₀ hi₀S).2], by linarith⟩ hstr).le
      · have hygt : y i₀ < y k := (hord i₀ hi₀S k hkS).mp hgt
        rcases eq_or_lt_of_le hdiff with heq | hstr
        · rw [heq]
        · exact (SmaleAngularUniqueness.K_strictAntiOn_pos
            ⟨by linarith, by linarith [(hx_rng k hkS).2, (hx_rng i₀ hi₀S).1]⟩
            ⟨by linarith, by linarith [(hy_rng k hkS).2, (hy_rng i₀ hi₀S).1]⟩ hstr).le
    exact mul_le_mul_of_nonneg_left hK_le (hm k).le
  have hterm_lt :
      m j * SmaleAngularUniqueness.K (y j - y i₀) <
        m j * SmaleAngularUniqueness.K (x j - x i₀) := by
    have hdiff : x j - x i₀ < y j - y i₀ := by dsimp [δ] at hlt_j; linarith
    have hxne : x j ≠ x i₀ := fun h => hj_ne (hx_inj j hjS i₀ hi₀S h)
    have hK_lt : SmaleAngularUniqueness.K (y j - y i₀) < SmaleAngularUniqueness.K (x j - x i₀) := by
      rcases lt_or_gt_of_ne hxne with hlt | hgt
      · have hylt : y j < y i₀ := (hord j hjS i₀ hi₀S).mp hlt
        exact SmaleAngularUniqueness.K_strictAntiOn_neg
          ⟨by linarith [(hx_rng j hjS).1, (hx_rng i₀ hi₀S).2], by linarith⟩
          ⟨by linarith [(hy_rng j hjS).1, (hy_rng i₀ hi₀S).2], by linarith⟩ hdiff
      · have hygt : y i₀ < y j := (hord i₀ hi₀S j hjS).mp hgt
        exact SmaleAngularUniqueness.K_strictAntiOn_pos
          ⟨by linarith, by linarith [(hx_rng j hjS).2, (hx_rng i₀ hi₀S).1]⟩
          ⟨by linarith, by linarith [(hy_rng j hjS).2, (hy_rng i₀ hi₀S).1]⟩ hdiff
    exact mul_lt_mul_of_pos_left hK_lt (hm j)
  have hsum_lt :
      (∑ k ∈ S.erase i₀, m k * SmaleAngularUniqueness.K (y k - y i₀)) <
        ∑ k ∈ S.erase i₀, m k * SmaleAngularUniqueness.K (x k - x i₀) :=
    Finset.sum_lt_sum hterm_le ⟨j, hj_er, hterm_lt⟩
  have hx0 : (∑ k ∈ S.erase i₀, m k * SmaleAngularUniqueness.K (x k - x i₀)) = 0 := hx_bal i₀ hi₀S
  have hy0 : (∑ k ∈ S.erase i₀, m k * SmaleAngularUniqueness.K (y k - y i₀)) = 0 := hy_bal i₀ hi₀S
  linarith
