import OMAStatements.S_arxiv_2101_00763
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
/- Adapted from V34.lean by Adem Limani and Karl-Mikael Perfekt,
https://github.com/karl-mikaelperfekt/bidisc-carlesonmeasures-nehari-lean
Carleson embeddings, weak factorisation and Hankel forms in the bidisc
(Limani, Perfekt and Rydhe, arXiv:2612.24626). Only the analytic
counterexample and its Hankel consequence are needed here. -/
namespace Bidisc
open Finset

private theorem step (t x y z : ℝ) (ht : 0 ≤ t) (hz : 0 ≤ z)
    (h : (t + 1) * z ≤ t * y + x) :
    z^2 + 2 * (t+1) * z^2 ≤ 4 * x^2 + 2*t*y^2 := by
  nlinarith only [mul_le_mul_of_nonneg_right h hz, sq_nonneg (2*x-z),
    mul_nonneg ht (sq_nonneg (y-z))]

/-- Hardy's inequality in a form that also handles damped partial sums. -/
theorem weighted (b d : ℕ → ℝ) (hb : b 0 = 0) (hn : ∀ k, 0 ≤ b k)
    (hd : ∀ k, b (k+1) ≤ b k + d k) (m : ℕ) :
    ∑ k ∈ range m, (b (k+1) / ((k:ℝ)+1))^2 ≤
      4 * ∑ k ∈ range m, (d k)^2 := by
  let y (k : ℕ) := b k / (k:ℝ)
  have hy (k : ℕ) : (k:ℝ) * y k = b k := by
    by_cases h : k = 0
    · simp [h, hb]
    · exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h)
  have claim (j : ℕ) :
      ∑ k ∈ range j, (y (k+1))^2 + 2*(j:ℝ)*(y j)^2 ≤
        4 * ∑ k ∈ range j, (d k)^2 := by
    induction j with
    | zero => simp
    | succ k ih =>
      have hz : 0 ≤ y (k+1) := div_nonneg (hn _) (by positivity)
      have hs : ((k:ℝ)+1) * y (k+1) ≤ (k:ℝ) * y k + d k := by
        rw [← Nat.cast_succ, hy, hy]
        exact hd k
      have hh := step k (d k) (y k) (y (k+1)) (Nat.cast_nonneg _) hz hs
      rw [sum_range_succ, sum_range_succ, Nat.cast_succ]
      linarith
  have H := le_trans (le_add_of_nonneg_right (by positivity :
      0 ≤ 2*(m:ℝ)*(y m)^2)) (claim m)
  simpa only [y, Nat.cast_succ] using H

end Bidisc

/-! The last factor in Section 4. We work in a complex inner product space.
For application to the disc take U to be multiplication by β(z^M), e a = z^a.
The hypothesis on the low coefficients follows from β(z^M) - r ∈ z^M H^∞.
The argument below needs no Fourier or integration API. -/
namespace Bidisc
open Finset
open scoped InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type*} (U : E →ₗᵢ[ℂ] E) (e : ι → E) (r : ℝ)

/-- The s-th power of the multiplier applied to a basis vector. -/
def orbit (s : ℕ) (a : ι) : E := U^[s] (e a)

theorem orbit_succ (s : ℕ) (a : ι) :
    orbit U e (s+1) a = U (orbit U e s a) :=
  Function.iterate_succ_apply' _ _ _

def difference (s : ℕ) (a : ι) : E :=
  orbit U e (s+1) a - (r:ℂ) • orbit U e s a

theorem difference_succ (s : ℕ) (a : ι) :
    difference U e r (s+1) a = U (difference U e r s a) := by
  simp only [difference, map_sub, map_smul]
  rw [orbit_succ U e (s+1), orbit_succ U e s]

variable (low : ∀ a x, ⟪e a, U x⟫_ℂ = (r:ℂ) * ⟪e a,x⟫_ℂ)
include low

private theorem perp (a b : ι) (s : ℕ) :
    ⟪e a, difference U e r s b⟫_ℂ = 0 := by
  rw [difference, orbit_succ, inner_sub_right, inner_smul_right, low, sub_self]

private theorem earlier (a b : ι) (s t : ℕ) (h : s < t) :
    ⟪difference U e r s a, difference U e r t b⟫_ℂ = 0 := by
  induction s generalizing t with
  | zero =>
    cases t with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ t =>
      rw [difference, orbit_succ, inner_sub_left, inner_smul_left]
      change ⟪U (e a), difference U e r (t+1) b⟫_ℂ -
        _ * ⟪e a, difference U e r (t+1) b⟫_ℂ = 0
      rw [perp U e r low, difference_succ, U.inner_map_map, perp U e r low, mul_zero, sub_zero]
  | succ s ih =>
    cases t with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ t =>
      rw [difference_succ, difference_succ U e r t, U.inner_map_map]
      exact ih t (Nat.lt_of_succ_lt_succ h)

private theorem same (a b : ι) (s : ℕ) :
    ⟪difference U e r s a, difference U e r s b⟫_ℂ =
      (1 - (r:ℂ)^2) * ⟪e a,e b⟫_ℂ := by
  induction s with
  | zero =>
    rw [difference, inner_sub_left, inner_smul_left]
    change ⟪U (e a), difference U e r 0 b⟫_ℂ -
      _ * ⟪e a, difference U e r 0 b⟫_ℂ = _
    rw [perp U e r low, mul_zero, sub_zero]
    change ⟪U (e a), U (e b) - (r:ℂ) • e b⟫_ℂ = _
    rw [inner_sub_right, U.inner_map_map, inner_smul_right,
        ← inner_conj_symm (U (e a)) (e b), low, map_mul, Complex.conj_ofReal, inner_conj_symm]
    ring
  | succ s ih =>
    simp only [difference_succ, U.inner_map_map, ih]

theorem differences_orthonormal (he : Orthonormal ℂ e) (hr : 0 < 1-r^2) :
    Orthonormal ℂ (fun p : ι × ℕ =>
      ((Real.sqrt (1-r^2) : ℂ)⁻¹) • difference U e r p.2 p.1) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨a,s⟩ ⟨b,t⟩
  simp only [inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal,
    Prod.mk.injEq]
  rcases lt_trichotomy s t with h|h|h
  · rw [earlier U e r low a b s t h]
    simp [h.ne]
  · subst t
    rw [same U e r low, orthonormal_iff_ite.mp he]
    by_cases hab : a = b
    · have hq : (Real.sqrt (1-r^2) : ℂ)^2 = 1 - (r:ℂ)^2 := by
        exact_mod_cast Real.sq_sqrt hr.le
      have hne : (Real.sqrt (1-r^2) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr hr).ne'
      simp only [hab, and_self, if_true, mul_one, ← hq]
      field_simp
    · simp [hab]
  · rw [inner_eq_zero_symm.mp (earlier U e r low b a t s h)]
    simp [h.ne']

end Bidisc

namespace Bidisc
open Finset
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type*} (U : E →ₗᵢ[ℂ] E) (e : ι → E) (r : ℝ) (h : E)

private theorem one_column (a : ι) (m : ℕ) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hh : ⟪e a,h⟫_ℂ = 0) :
    ∑ k ∈ range m, (‖⟪orbit U e (k+1) a,h⟫_ℂ‖ / ((k:ℝ)+1))^2 ≤
      4 * ∑ k ∈ range m, ‖⟪difference U e r k a,h⟫_ℂ‖^2 := by
  apply weighted (fun k => ‖⟪orbit U e k a,h⟫_ℂ‖)
  · change ‖⟪e a,h⟫_ℂ‖ = 0
    rw [hh, norm_zero]
  · intro k; exact norm_nonneg _
  · intro k
    rw [difference, inner_sub_left, inner_smul_left, Complex.conj_ofReal]
    have ht := norm_sub_norm_le ⟪orbit U e (k+1) a,h⟫_ℂ
      ((r:ℂ) * ⟪orbit U e k a,h⟫_ℂ)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr] at ht
    linarith [mul_le_mul_of_nonneg_right hr' (norm_nonneg ⟪orbit U e k a,h⟫_ℂ)]

/-- Squared projection norm in orthonormal coordinates. -/
noncomputable def energy [Fintype ι] (s : ℕ) : ℝ :=
  ∑ a, ‖⟪orbit U e s a,h⟫_ℂ‖^2

variable [Fintype ι]

theorem last_factor (he : Orthonormal ℂ e)
    (low : ∀ a x, ⟪e a, U x⟫_ℂ = (r:ℂ) * ⟪e a,x⟫_ℂ)
    (hh : ∀ a, ⟪e a,h⟫_ℂ = 0) (hr : 0 ≤ r) (hr' : r < 1) (m : ℕ) :
    ∑ k ∈ range m, energy U e h (k+1) / ((k:ℝ)+1)^2 ≤
      4 * (1-r^2) * ‖h‖^2 := by
  classical
  have hp : 0 < 1-r^2 := by nlinarith
  have ho := differences_orthonormal U e r low he hp
  have H := ho.sum_inner_products_le (s := univ ×ˢ range m) h
  rw [sum_product] at H
  simp only [inner_smul_left, map_inv₀, Complex.conj_ofReal, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, inv_pow, Real.sq_sqrt hp.le, ← mul_sum] at H
  have HB := (inv_mul_le_iff₀ hp).mp H
  simp only [energy, sum_div]
  rw [sum_comm]
  calc
    _ ≤ ∑ a, 4 * ∑ k ∈ range m, ‖⟪difference U e r k a,h⟫_ℂ‖^2 := by
      apply sum_le_sum
      intro a _
      simpa only [div_pow] using one_column U e r h a m hr hr'.le (hh a)
    _ ≤ _ := by
      rw [← mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left HB (by norm_num)

/-- The precise constant in Section 4, for r = exp(-1/n).
The number m of summands is arbitrary and can be set to n-1. -/
theorem square_eight (n m : ℕ) (hn : 0 < n) (he : Orthonormal ℂ e)
    (low : ∀ a x, ⟪e a, U x⟫_ℂ = (Real.exp (-1 / (n:ℝ)):ℂ) * ⟪e a,x⟫_ℂ)
    (hh : ∀ a, ⟪e a,h⟫_ℂ = 0) :
    ∑ k ∈ range m, (n:ℝ) / ((k:ℝ)+1)^2 * energy U e h (k+1) ≤ 8 * ‖h‖^2 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let t : ℝ := -1 / (n:ℝ)
  have ht : t < 0 := div_neg_of_neg_of_pos (by norm_num) hn'
  have hr := Real.exp_lt_one_iff.mpr ht
  have H := last_factor U e (Real.exp t) h he low hh (Real.exp_pos _).le hr m
  have hs : (n:ℝ) * (1 - Real.exp t ^ 2) ≤ 2 := by
    have H₁ := Real.add_one_le_exp (t+t)
    rw [Real.exp_add] at H₁
    have H₂ : (n:ℝ)*t = -1 := mul_div_cancel₀ _ hn'.ne'
    nlinarith only [H₂, mul_le_mul_of_nonneg_left H₁ hn'.le]
  calc
    _ = (n:ℝ) * ∑ k ∈ range m, energy U e h (k+1) / ((k:ℝ)+1)^2 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      ring
    _ ≤ _ := by
      apply le_trans (mul_le_mul_of_nonneg_left H hn'.le)
      nlinarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg ‖h‖)]

end Bidisc

/-! The operator β(V), β(z)=(r+z)/(1+rz), for any isometric shift V.
No spectral theorem is required. -/
namespace Bidisc
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Existence and isometry of the Blaschke transform from its defining identity. -/
theorem transform (V : E →ₗᵢ[ℂ] E) (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) :
    ∃ U : E →ₗᵢ[ℂ] E, ∀ x, U x - (r:ℂ) • x = V (x - (r:ℂ) • U x) := by
  let S := V.toContinuousLinearMap
  have hn : ‖-((r:ℂ) • S)‖ < 1 := by
    rw [norm_neg]
    apply lt_of_le_of_lt (norm_smul_le (r:ℂ) S)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
    exact lt_of_le_of_lt (mul_le_of_le_one_right hr V.norm_toContinuousLinearMap_le) hr'
  obtain ⟨D,hD⟩ := isUnit_one_sub_of_norm_lt_one hn
  let T : E →L[ℂ] E := (↑(D⁻¹) : E →L[ℂ] E) * ((r:ℂ) • 1 + S)
  have heq : (1 + (r:ℂ) • S) * T = (r:ℂ) • 1 + S := by
    rw [sub_neg_eq_add] at hD
    unfold T
    rw [← hD, ← mul_assoc, D.mul_inv, one_mul]
  have hid (x : E) : T x - (r:ℂ) • x = V (x - (r:ℂ) • T x) := by
    have H := congrArg (fun A : E →L[ℂ] E => A x) heq
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.one_apply, ContinuousLinearMap.smul_apply] at H
    rw [map_sub, map_smul]
    change T x - (r:ℂ) • x = S x - (r:ℂ) • S (T x)
    exact sub_eq_sub_iff_add_eq_add.mpr (H.trans (add_comm _ _))
  have hi (x y : E) : ⟪T x,T y⟫_ℂ = ⟪x,y⟫_ℂ := by
    have H : ⟪T x - (r:ℂ) • x, T y - (r:ℂ) • y⟫_ℂ =
        ⟪x - (r:ℂ) • T x, y - (r:ℂ) • T y⟫_ℂ := by
      rw [hid, hid, V.inner_map_map]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal] at H
    have hn' : 1 - (r:ℂ)^2 ≠ 0 := by
      exact_mod_cast (show (0:ℝ) < 1 - r^2 by nlinarith).ne'
    apply mul_left_cancel₀ hn'
    calc
      _ = ⟪T x,T y⟫_ℂ - (r:ℂ) * ⟪x,T y⟫_ℂ - (r:ℂ) * (⟪T x,y⟫_ℂ - (r:ℂ) * ⟪x,y⟫_ℂ)
           + (r:ℂ) * ⟪T x,y⟫_ℂ + (r:ℂ) * ⟪x,T y⟫_ℂ -
           (r:ℂ)^2 * (⟪x,y⟫_ℂ + ⟪T x,T y⟫_ℂ) := by ring
      _ = _ := by rw [H]; ring
  exact ⟨T.toLinearMap.isometryOfInner hi, hid⟩

/-- Last-factor estimate, now with just the shift and its wandering vectors as input. -/
theorem shift_square {ι : Type*} [Fintype ι] (V : E →ₗᵢ[ℂ] E)
    (e : ι → E) (he : Orthonormal ℂ e) (zero : ∀ a x, ⟪e a,V x⟫_ℂ = 0)
    (n : ℕ) (hn : 0 < n) :
    let r := Real.exp (-1 / (n:ℝ))
    ∃ U : E →ₗᵢ[ℂ] E, (∀ x, U x - (r:ℂ) • x = V (x - (r:ℂ) • U x)) ∧
      ∀ (h : E), (∀ a, ⟪e a,h⟫_ℂ = 0) → ∀ m : ℕ,
      ∑ k ∈ Finset.range m, (n:ℝ) / ((k:ℝ)+1)^2 * energy U e h (k+1) ≤ 8 * ‖h‖^2 := by
  intro r
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  obtain ⟨U,hU⟩ := transform V r (Real.exp_pos _).le hr
  refine ⟨U,hU,?_⟩
  intro h hh m
  apply square_eight U e h n m hn he _ hh
  intro a x
  have H := congrArg (fun y => ⟪e a,y⟫_ℂ) (hU x)
  rw [inner_sub_right, inner_smul_right, zero] at H
  exact sub_eq_zero.mp H

end Bidisc

/-! Quantitative approximation step for equation (11). The hypothesis says
that the subspace generated by Bᵢ^s times the short polynomials lies within
relative distance 1/n of the one generated by γ^s times the longer polynomials.
This is the input obtained by Taylor approximation in the manuscript. -/
namespace Bidisc
open Finset
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι κ : Type*} [Fintype ι] [Fintype κ]

noncomputable def proj (v : ι → E) (x : E) := ∑ a, ⟪v a,x⟫_ℂ • v a

theorem proj_pair {v : ι → E} (hv : Orthonormal ℂ v) (x : E)
    {y : E} (hy : y ∈ Submodule.span ℂ (Set.range v)) :
    ⟪y,x⟫_ℂ = ⟪y,proj v x⟫_ℂ := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    exact (hv.inner_right_fintype (fun a => ⟪v a,x⟫_ℂ) i).symm
  | zero => simp
  | add y z _ _ h1 h2 => rw [inner_add_left, h1, h2, inner_add_left]
  | smul a y _ ih => rw [inner_smul_left, ih, inner_smul_left]

theorem proj_mem (v : ι → E) (x : E) :
    proj v x ∈ Submodule.span ℂ (Set.range v) :=
  Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self i)))

theorem proj_energy {v : ι → E} (hv : Orthonormal ℂ v) (x : E) :
    ‖proj v x‖^2 = ∑ a, ‖⟪v a,x⟫_ℂ‖^2 := by
  apply Complex.ofReal_injective
  erw [Complex.ofReal_pow, ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (proj v x), proj, hv.inner_sum,
      Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem proj_bound {v : ι → E} {w : κ → E}
    (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) (x : E)
    {δ : ℝ} (hd' : δ ≤ 1)
    (approx : ∀ y ∈ Submodule.span ℂ (Set.range w),
      ∃ z ∈ Submodule.span ℂ (Set.range v), ‖y-z‖ ≤ δ * ‖y‖) :
    ‖proj w x‖^2 ≤ 8 * ‖proj v x‖^2 + 2 * (δ * ‖x‖)^2 := by
  let y := proj w x
  obtain ⟨z,hz,hclose⟩ := approx y (proj_mem w x)
  have hz' : ‖z‖ ≤ 2 * ‖y‖ := by
    have H := norm_sub_norm_le z y
    rw [norm_sub_rev] at H
    linarith [mul_le_of_le_one_left (norm_nonneg y) hd']
  have heq : ⟪y,x⟫_ℂ = ⟪y-z,x⟫_ℂ + ⟪z,proj v x⟫_ℂ := by
    rw [← proj_pair hv x hz, inner_sub_left, sub_add_cancel]
  have H : ‖y‖^2 ≤ ‖y‖ * (δ * ‖x‖ + 2 * ‖proj v x‖) := by
    calc
      _ = ‖⟪y,x⟫_ℂ‖ := by
        rw [proj_pair hw x (proj_mem w x), inner_self_eq_norm_sq_to_K,
          norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
      _ ≤ ‖y-z‖ * ‖x‖ + ‖z‖ * ‖proj v x‖ := by
        rw [heq]
        exact (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
      _ ≤ δ * ‖y‖ * ‖x‖ + 2 * ‖y‖ * ‖proj v x‖ :=
        add_le_add (mul_le_mul_of_nonneg_right hclose (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hz' (norm_nonneg _))
      _ = _ := by ring
  change ‖y‖^2 ≤ _
  nlinarith only [H, sq_nonneg (‖y‖ - (δ * ‖x‖ + 2 * ‖proj v x‖)),
    sq_nonneg (δ * ‖x‖ - 2 * ‖proj v x‖)]

omit [Fintype ι] in
theorem orbit_ortho (U : E →ₗᵢ[ℂ] E) (e : ι → E) (he : Orthonormal ℂ e) (s : ℕ) :
    Orthonormal ℂ (orbit U e s) := by
  classical
  rw [orthonormal_iff_ite]
  intro a b
  induction s with
  | zero => exact orthonormal_iff_ite.mp he a b
  | succ s ih => rw [orbit_succ, orbit_succ, U.inner_map_map, ih]

/-- Equation (11) in terms of subspaces. Set w s j = Bᵢ^s z^j and
e a = z^a. Only the displayed approximation and coefficient assumptions
are used. In particular there is no constant depending on either dimension. -/
theorem eq11 (U : E →ₗᵢ[ℂ] E) (e : ι → E) (w : ℕ → κ → E) (h : E)
    (n : ℕ) (hn : 0 < n) (he : Orthonormal ℂ e)
    (low : ∀ a x, ⟪e a, U x⟫_ℂ = (Real.exp (-1 / (n:ℝ)):ℂ) * ⟪e a,x⟫_ℂ)
    (hh : ∀ a, ⟪e a,h⟫_ℂ = 0)
    (hw : ∀ s, Orthonormal ℂ (w s))
    (approx : ∀ s : ℕ, 1 ≤ s → s < n →
      ∀ y ∈ Submodule.span ℂ (Set.range (w s)),
        ∃ z ∈ Submodule.span ℂ (Set.range (orbit U e s)), ‖y-z‖ ≤ (1/(n:ℝ))*‖y‖) :
    ∑ k ∈ range (n-1), (n:ℝ) / ((k:ℝ)+1)^2 * (∑ j, ‖⟪w (k+1) j,h⟫_ℂ‖^2)
      ≤ 66 * ‖h‖^2 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h1 : 1/(n:ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn) hn'.le
  let a (k : ℕ) := (n:ℝ) / ((k:ℝ)+1)^2
  have h8 : ∑ k ∈ range (n-1), a k * energy U e h (k+1) ≤ 8 * ‖h‖^2 :=
    square_eight U e h n (n-1) hn he low hh
  let err := 2 * ‖h‖^2 / (n:ℝ)
  have he' : (↑(n-1 : ℕ) : ℝ) * err ≤ 2 * ‖h‖^2 := by
    calc
      _ ≤ (n:ℝ) * err := mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.sub_le n 1)) (by unfold err; positivity)
      _ = _ := mul_div_cancel₀ _ hn'.ne'
  calc
    _ ≤ ∑ k ∈ range (n-1), (8 * (a k * energy U e h (k+1)) + err) := by
      apply sum_le_sum
      intro k hk
      have hk' := mem_range.mp hk
      have ho := orbit_ortho U e he (k+1)
      have hp := proj_bound ho (hw (k+1)) h h1 (approx (k+1) (by omega) (by omega))
      rw [proj_energy ho, proj_energy (hw (k+1))] at hp
      have ha : a k ≤ n := div_le_self hn'.le (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
      have herr : a k * (2 * (1/(n:ℝ) * ‖h‖)^2) ≤ err := by
        apply le_trans (mul_le_mul_of_nonneg_right ha (by positivity))
        unfold err
        apply le_of_eq
        field_simp
      apply le_trans (mul_le_mul_of_nonneg_left hp (by positivity))
      change a k * (8 * energy U e h (k+1) + _) ≤ _
      linarith
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
      linarith

end Bidisc

/-! The row and column summation for opposite orders. The diagonal
distance d runs over distinct nonnegative integers. The coefficient below
uses the majorant 1/n for the Fejér coefficient c_s. -/
namespace Bidisc
open Finset

private theorem geometric (q : ℝ) (hq : 0 ≤ q) (hl : q ≤ 1) (m : ℕ) :
    (1-q)^2 * (∑ d ∈ range m, ((d:ℝ)+1)*q^d) ≤ 1 := by
  let u (d : ℕ) := (1 + (d:ℝ)*(1-q))*q^d
  calc
    _ = ∑ d ∈ range m, (u d - u (d+1)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro d _
      unfold u
      rw [Nat.cast_succ, pow_succ]
      ring
    _ = u 0 - u m := sum_range_sub' u m
    _ ≤ _ := by
      have h : 0 ≤ 1-q := sub_nonneg.mpr hl
      have hu : 0 ≤ u m := by unfold u; positivity
      have hu0 : u 0 = 1 := by simp [u]
      linarith

theorem exp_gap (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t / 2 ≤ 1 - Real.exp (-t) := by
  have H := mul_le_mul_of_nonneg_right (Real.add_one_le_exp t) (Real.exp_pos (-t)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at H
  have h := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  nlinarith only [H, mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr h)]

theorem row_majorant (n s m : ℕ) (hs : 0 < s) (hs' : s ≤ n) :
    (∑ d ∈ range m, ((d:ℝ)+1) * Real.exp (-(s:ℝ)/n)^d) / n ≤
      4 * ((n:ℝ) / (s:ℝ)^2) := by
  have hn : 0 < n := lt_of_lt_of_le hs hs'
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let q := Real.exp (-(s:ℝ)/n)
  have hg : (s:ℝ)/n/2 ≤ 1-q := by
    unfold q
    rw [neg_div]
    exact exp_gap _ (by positivity) ((div_le_iff₀ hn').mpr (by simpa using
      (show (s:ℝ) ≤ n by exact_mod_cast hs')))
  have hq : q ≤ 1 := sub_nonneg.mp (le_trans (by positivity) hg)
  let A := ∑ d ∈ range m, ((d:ℝ)+1) * q^d
  have qpos : 0 < q := Real.exp_pos _
  have hA : 0 ≤ A := by unfold A; positivity
  have h : ((s:ℝ)/n/2)^2 * A ≤ 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hg 2) hA).trans
      (geometric q qpos.le hq m)
  change A / n ≤ _
  field_simp at h ⊢
  nlinarith only [h]

noncomputable def coeff (n s i j : ℕ) : ℝ :=
  if i+j ≤ n+1 then
    let d := n+1-(i+j)
    ((d:ℝ)+1) * Real.exp (-(s:ℝ)/n)^d / n
  else 0

theorem row (n s i : ℕ) (J : Finset ℕ) (hs : 0 < s) (hs' : s ≤ n) :
    ∑ j ∈ J, coeff n s i j ≤ 4 * ((n:ℝ) / (s:ℝ)^2) := by
  let D := fun j => n+1-(i+j)
  let t := J.filter (fun j => i+j ≤ n+1)
  let f (d : ℕ) := ((d:ℝ)+1) * Real.exp (-(s:ℝ)/n)^d
  have inj : ∀ a ∈ t, ∀ b ∈ t, D a = D b → a = b := by
    intro a ha b hb
    have := (mem_filter.mp ha).2
    have := (mem_filter.mp hb).2
    unfold D
    omega
  have sub : t.image D ⊆ range (n+2) := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    rw [mem_range]
    unfold D
    omega
  calc
    _ = (∑ d ∈ t.image D, f d) / n := by
      rw [sum_image inj, sum_div]
      unfold t
      rw [sum_filter]
      rfl
    _ ≤ (∑ d ∈ range (n+2), f d) / n :=
      div_le_div_of_nonneg_right
        (sum_le_sum_of_subset_of_nonneg sub (fun d _ _ => by unfold f; positivity))
        (by positivity)
    _ ≤ _ := row_majorant n s _ hs hs'

theorem column (n s j : ℕ) (I : Finset ℕ) (hs : 0 < s) (hs' : s ≤ n) :
    ∑ i ∈ I, coeff n s i j ≤ 4 * ((n:ℝ) / (s:ℝ)^2) := by
  have symm (i : ℕ) : coeff n s i j = coeff n s j i := by
    unfold coeff
    rw [Nat.add_comm i j]
  simp_rw [symm]
  exact row n s j I hs hs'

/-- For one mode the projected pairings have absolute values at most
(X i + Y j)/2, where X and Y are squared projection norms. -/
theorem crossing (n s : ℕ) (I J : Finset ℕ) (hs : 0 < s) (hs' : s ≤ n)
    (X Y : ℕ → ℝ) (hx : ∀ i, 0 ≤ X i) (hy : ∀ j, 0 ≤ Y j)
    (P : ℕ → ℕ → ℂ) (hP : ∀ i ∈ I, ∀ j ∈ J, 2 * ‖P i j‖ ≤ X i + Y j) :
    ∑ i ∈ I, ∑ j ∈ J, coeff n s i j * (2 * ‖P i j‖) ≤
      4 * ((n:ℝ)/(s:ℝ)^2) * ((∑ i ∈ I, X i) + ∑ j ∈ J, Y j) := by
  calc
    _ ≤ ∑ i ∈ I, ∑ j ∈ J, (coeff n s i j * X i + coeff n s i j * Y j) := by
      refine sum_le_sum (fun i hi => sum_le_sum (fun j hj => ?_))
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left (hP i hi j hj)
      unfold coeff
      split <;> positivity
    _ ≤ _ := by
      simp only [sum_add_distrib]
      rw [mul_add]
      apply add_le_add
      · rw [mul_sum]
        apply sum_le_sum
        intro i _
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (row n s i J hs hs') (hx i)
      · rw [sum_comm, mul_sum]
        apply sum_le_sum
        intro j _
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (column n s j I hs hs') (hy j)

end Bidisc

/-! The logarithmic estimate in Section 3. The integral hypotheses are
separated from the geometric estimate and the disjoint-set summation. -/
namespace Bidisc
open MeasureTheory Set

theorem circle_identity (z : ℂ) (hz : ‖z‖ = 1) (r : ℝ) :
    ‖1 - (r:ℂ)^2 * z‖^2 = (1-r^2)^2 + r^2 * ‖1-z‖^2 := by
  have H : Complex.normSq z = 1 := by rw [← Complex.sq_norm, hz, one_pow]
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_mul,
      ← Complex.ofReal_pow, Complex.normSq_ofReal, Complex.sq_norm, Complex.normSq_sub, H]
  simp [← Complex.ofReal_pow]
  ring

noncomputable def L (z : ℂ) := Real.log (2 / ‖1-z‖)

theorem log_step (z : ℂ) (hz : ‖z‖ = 1) (h : z ≠ 1) (r : ℝ) (hr : 0 < r) :
    L ((r:ℂ)^2 * z) ≤ L z - Real.log r := by
  have ha : 0 < ‖1-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h.symm)
  have hb : r * ‖1-z‖ ≤ ‖1 - (r:ℂ)^2 * z‖ := by
    have H := circle_identity z hz r
    nlinarith only [H, sq_nonneg (1-r^2), norm_nonneg (1 - (r:ℂ)^2 * z),
      mul_pos hr ha, sq_nonneg (r*‖1-z‖ - ‖1 - (r:ℂ)^2 * z‖)]
  have hp := lt_of_lt_of_le (mul_pos hr ha) hb
  unfold L
  rw [Real.log_div (by norm_num) hp.ne', Real.log_div (by norm_num) ha.ne']
  have hi := Real.log_le_log (mul_pos hr ha) hb
  rw [Real.log_mul hr.ne' ha.ne'] at hi
  linarith

variable {X : Type*} [MeasurableSpace X]

/-- A k is the set remaining after k strips. On the part removed at the
next step the kth function is at least b. The next integral over the
surviving set can increase by at most d. -/
theorem first_entry (μ : Measure X) [IsFiniteMeasure μ] (A : ℕ → Set X)
    (F : ℕ → X → ℝ) (b d : ℝ) (n : ℕ) (start : A 0 = univ)
    (sets : ∀ k, MeasurableSet (A k)) (dec : ∀ k < n, A (k+1) ⊆ A k)
    (integr : ∀ k < n, Integrable (F k) μ)
    (high : ∀ k < n, ∀ x ∈ A k \ A (k+1), b ≤ F k x)
    (step : ∀ k < n, (∫ x in A (k+1), F (k+1) x ∂μ) ≤
      (∫ x in A (k+1), F k x ∂μ) + d)
    (last : 0 ≤ ∫ x in A n, F n x ∂μ) :
    b * μ.real (A n)ᶜ ≤ (∫ x, F 0 x ∂μ) + n*d := by
  have claim (k : ℕ) (hk : k ≤ n) :
      b * μ.real (A k)ᶜ + (∫ x in A k, F k x ∂μ) ≤ (∫ x, F 0 x ∂μ) + k*d := by
    induction k with
    | zero => simp [start]
    | succ k ih =>
      have lt : k < n := hk
      have split : (A k \ A (k+1)) ∪ A (k+1) = A k := by
        have := dec k lt
        exact Set.Subset.antisymm (union_subset (fun _ hx => hx.1) this)
          (fun x hx => by by_cases h : x ∈ A (k+1)
                          · exact Or.inr h
                          · exact Or.inl ⟨hx,h⟩)
      have hd : Disjoint (A k \ A (k+1)) (A (k+1)) := disjoint_sdiff_left
      have hi := setIntegral_union hd (sets (k+1)) (integr k lt).integrableOn
          (integr k lt).integrableOn
      have hm := measureReal_union (μ := μ) hd (sets (k+1))
      rw [split] at hi hm
      have h₁ := setIntegral_ge_of_const_le ((sets k).diff (sets (k+1)))
        (measure_ne_top μ _) (high k lt) (integr k lt).integrableOn
      have h₂ := ih lt.le
      rw [measureReal_compl (sets k)] at h₂
      rw [measureReal_compl (sets (k+1)), Nat.cast_succ]
      rw [smul_eq_mul] at h₁
      linarith only [h₁,h₂,hi,congrArg (fun t => b*t) hm,step k lt]
  exact le_trans (le_add_of_nonneg_right last) (claim n le_rfl)

/-- Logarithmic union bound after passing to product Haar measure. Z k
is the ratio on strip k (indices start at 0). Exact hits Z k = 1 can be
removed on a null set. The final function F n can be set to zero.
The integral comparison "poisson" is an input, not a proved Poisson formula. -/
theorem overlap (μ : Measure X) [IsProbabilityMeasure μ] (A : ℕ → Set X)
    (F : ℕ → X → ℝ) (Z : ℕ → X → ℂ) (δ : ℝ) (hd : 0 < δ) (hd' : δ < 1)
    (n : ℕ) (hn : 0 < n) (start : A 0 = univ) (sets : ∀ k, MeasurableSet (A k))
    (strip : ∀ k < n, A (k+1) = {x ∈ A k | δ ≤ ‖1-Z k x‖})
    (circle : ∀ k < n, ∀ x, ‖Z k x‖ = 1 ∧ Z k x ≠ 1)
    (values : ∀ k < n, ∀ x, F k x = L (Z k x))
    (integr : ∀ k < n, Integrable (F k) μ)
    (initial : (∫ x, F 0 x ∂μ) = Real.log 2)
    (last : 0 ≤ ∫ x in A n, F n x ∂μ)
    (poisson : ∀ k < n, (∫ x in A (k+1), F (k+1) x ∂μ) ≤
      ∫ x in A (k+1), L ((Real.exp (-1 / (n:ℝ)):ℂ)^2 * Z k x) ∂μ)
    (radial : ∀ k < n, Integrable
      (fun x => L ((Real.exp (-1 / (n:ℝ)):ℂ)^2 * Z k x)) μ) :
    μ.real (A n)ᶜ ≤ (Real.log 2 + 1) / Real.log (2/δ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hb : 0 < Real.log (2/δ) := Real.log_pos ((one_lt_div hd).mpr (by linarith))
  rw [le_div_iff₀ hb, mul_comm, ← initial, ← mul_div_cancel₀ (1:ℝ) hn'.ne']
  refine first_entry μ A F _ _ n start sets ?_ integr ?_ ?_ last
  · intro k hk
    rw [strip k hk]
    exact fun _ hx => hx.1
  · intro k hk x hx
    have H : ‖1-Z k x‖ < δ := by
      by_contra! h
      exact hx.2 (by rw [strip k hk]; exact ⟨hx.1,h⟩)
    rw [values k hk]
    exact Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_left (by norm_num)
        (norm_pos_iff.mpr (sub_ne_zero.mpr (circle k hk x).2.symm)) H.le)
  · intro k hk
    apply (poisson k hk).trans
    have hcomp : ∀ x ∈ A (k+1), L ((Real.exp (-1 / (n:ℝ)):ℂ)^2 * Z k x) ≤
        F k x + 1/(n:ℝ) := by
      intro x _
      rw [values k hk]
      have h := log_step (Z k x) (circle k hk x).1 (circle k hk x).2
        (Real.exp (-1 / (n:ℝ))) (Real.exp_pos _)
      rw [Real.log_exp, neg_div, sub_neg_eq_add] at h
      simpa only [neg_div] using h
    apply (setIntegral_mono_on (radial k hk).integrableOn
      ((integr k hk).add (integrable_const (1/(n:ℝ)))).integrableOn
      (sets (k+1)) hcomp).trans
    simp only [Pi.add_apply]
    rw [integral_add (integr k hk).integrableOn (integrable_const _),
      setIntegral_const, smul_eq_mul]
    exact add_le_add le_rfl (mul_le_of_le_one_left (by positivity) measureReal_le_one)

end Bidisc

/-! The measure-theoretic implication in Corollary 2, including infinite series.
The space H is represented by complex-valued functions through the map ev.
For the bidisc take H = H² and ev f x = f(x). -/
namespace Bidisc
open MeasureTheory Filter Finset
open scoped ENNReal Topology

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]

def WeakProduct (ev : H → X → ℂ) (F : X → ℂ) : Prop :=
  ∃ g h : ℕ → H, Summable (fun k => ‖g k‖ * ‖h k‖) ∧
    ∀ x, Tendsto (fun n => ∑ k ∈ range n, ev (g k) x * ev (h k) x) atTop (𝓝 (F x))

theorem weak_integrable (ν : Measure X) (ev : H → X → ℂ) (C : ℝ)
    (meas : ∀ f, AEStronglyMeasurable (ev f) ν)
    (embed : ∀ f, eLpNorm (ev f) 2 ν ≤ ENNReal.ofReal (C * ‖f‖))
    {F : X → ℂ} (hw : WeakProduct ev F) : Integrable F ν := by
  obtain ⟨g,h,hs,hlim⟩ := hw
  let u (k : ℕ) := ev (g k) * ev (h k)
  let S (n : ℕ) := ∑ k ∈ range n, u k
  have hm (k : ℕ) : AEStronglyMeasurable (u k) ν := (meas _).mul (meas _)
  have hS (n : ℕ) : AEStronglyMeasurable (S n) ν := by
    exact (range n).aestronglyMeasurable_sum (fun k _ => hm k)
  have hl : ∀ᵐ x ∂ν, Tendsto (fun n => S n x) atTop (𝓝 (F x)) := by
    apply ae_of_all
    intro x
    simpa only [S, Finset.sum_apply, u, Pi.mul_apply] using hlim x
  rw [← memLp_one_iff_integrable]
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop hS hl, ?_⟩
  let B (k : ℕ) := C^2 * (‖g k‖ * ‖h k‖)
  have hB : Summable B := hs.mul_left (C^2)
  have hnon (k : ℕ) : 0 ≤ B k := by unfold B; positivity
  have hterm (k : ℕ) : eLpNorm (u k) 1 ν ≤ ENNReal.ofReal (B k) := by
    calc
      _ ≤ eLpNorm (ev (g k)) 2 ν * eLpNorm (ev (h k)) 2 ν :=
        eLpNorm_smul_le_mul_eLpNorm (meas (h k)) (meas (g k))
      _ ≤ ENNReal.ofReal (C * ‖g k‖) * ENNReal.ofReal (C * ‖h k‖) :=
        mul_le_mul' (embed _) (embed _)
      _ ≤ _ := by
        by_cases hc : 0 ≤ C
        · rw [← ENNReal.ofReal_mul (mul_nonneg hc (norm_nonneg _))]
          apply le_of_eq
          congr 1
          unfold B
          ring
        · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
              (le_of_not_ge hc) (norm_nonneg (g k))), zero_mul]
          exact bot_le
  apply lt_of_le_of_lt (Lp.eLpNorm_lim_le_liminf_eLpNorm hS F hl)
  apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := ∑' k, B k))
  rw [ENNReal.ofReal_tsum_of_nonneg hnon hB]
  refine liminf_le_of_le (h := ?_)
  intro b hb
  obtain ⟨n,hn⟩ := hb.exists
  exact hn.trans ((eLpNorm_sum_le (s := range n) (fun i _ => hm i) le_rfl).trans
    ((sum_le_sum (fun i _ => hterm i)).trans (ENNReal.sum_le_tsum _)))

theorem no_weak_product (ν : Measure X) (ev : H → X → ℂ) (C : ℝ)
    (meas : ∀ f, AEStronglyMeasurable (ev f) ν)
    (embed : ∀ f, eLpNorm (ev f) 2 ν ≤ ENNReal.ofReal (C * ‖f‖))
    {F : X → ℂ} (hF : ¬ Integrable F ν) : ¬ WeakProduct ev F :=
  fun hw => hF (weak_integrable ν ev C meas embed hw)

end Bidisc

/-! A direct route from finite tests to failure of weak factorization.
Only the exponent 1 is needed. Fatou and Baire replace the simultaneous
construction for all exponents in Section 5. -/
namespace Bidisc
open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {X A H : Type*} [MeasurableSpace X] [NormedAddCommGroup A]
    [NormedSpace ℝ A] [CompleteSpace A] [NormedAddCommGroup H]

/-- Point evaluations on A are continuous. Small functions with arbitrarily
large L¹ norm force the existence of a single nonintegrable function. -/
theorem escape (ν : Measure X) (v : X → A →L[ℝ] ℂ)
    (meas : ∀ f, Measurable (fun x => v x f))
    (large : ∀ δ : ℝ, 0 < δ → ∀ B : ℝ≥0∞, B < ⊤ →
      ∃ f : A, ‖f‖ < δ ∧ B < eLpNorm (fun x => v x f) 1 ν) :
    ∃ f : A, ¬ Integrable (fun x => v x f) ν := by
  let V (f : A) (x : X) := v x f
  have hm (f : A) : AEStronglyMeasurable (V f) ν := (meas f).aestronglyMeasurable
  let K (j : ℕ) := {f : A | eLpNorm (V f) 1 ν ≤ (j:ℝ≥0∞)}
  have closed (j : ℕ) : IsClosed (K j) := by
    refine isSeqClosed_iff_isClosed.mp ?_
    intro u f hu hf
    have H := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 1) (fun n => hm (u n)) (V f)
      (ae_of_all ν (fun x => ((v x).continuous.tendsto f).comp hf))
    refine H.trans (liminf_le_of_le (h := ?_))
    intro b hb
    obtain ⟨i,hi⟩ := hb.exists
    exact hi.trans (hu i)
  by_contra! h
  have cover : ⋃ j, K j = univ := by
    refine eq_univ_of_forall (fun f => ?_)
    obtain ⟨j,hj⟩ := ENNReal.exists_nat_gt (memLp_one_iff_integrable.mpr (h f)).2.ne
    exact mem_iUnion.mpr ⟨j,hj.le⟩
  obtain ⟨j,f,hf⟩ := nonempty_interior_of_iUnion_of_closed closed cover
  obtain ⟨δ,hδ,ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hf)
  obtain ⟨g,hg,hbig⟩ := large δ hδ (j+j) (by simp)
  have hg' : f+g ∈ K j := ball (by simpa [Metric.mem_ball, dist_eq_norm] using hg)
  have hdiff : V (f+g) - V f = V g := by ext x; simp [V]
  have H := eLpNorm_sub_le (hm (f+g)) (hm f) (p := 1) le_rfl
  rw [hdiff] at H
  exact not_lt_of_ge (H.trans (add_le_add hg' (interior_subset hf : f ∈ K j))) hbig

noncomputable def w (k : ℕ) : ℝ := 1 / 2 / 2^k
theorem wpos (k : ℕ) : 0 < w k := by unfold w; positivity
theorem wsum : ∑' k, ENNReal.ofReal (w k) = 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => (wpos k).le) (summable_geometric_two' 1)]
  unfold w
  rw [tsum_geometric_two', ENNReal.ofReal_one]

noncomputable def mix (μ : ℕ → Measure X) : Measure X :=
  Measure.sum (fun k => ENNReal.ofReal (w k) • μ k)

theorem mix_probability (μ : ℕ → Measure X) (hμ : ∀ k, IsProbabilityMeasure (μ k)) :
    IsProbabilityMeasure (mix μ) := by
  constructor
  rw [mix, Measure.sum_apply _ MeasurableSet.univ]
  simpa only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one] using wsum

theorem mix_bound (μ : ℕ → Measure X) (f : X → ℂ) (B : ℝ≥0∞)
    (hb : ∀ k, eLpNorm f 2 (μ k) ≤ B) :
    eLpNorm f 2 (mix μ) ≤ B := by
  have sq (ν : Measure X) : eLpNorm f 2 ν ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ (2:ℝ) ∂ν := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp), ENNReal.toReal_ofNat,
        one_div, ← ENNReal.rpow_two, ENNReal.rpow_inv_rpow (by norm_num : (2:ℝ) ≠ 0)]
  suffices hh : eLpNorm f 2 (mix μ) ^ 2 ≤ B ^ 2 by
    exact le_of_not_gt (fun h => not_lt_of_ge hh (ENNReal.pow_lt_pow_left (by norm_num) h))
  rw [sq, mix, lintegral_sum_measure]
  calc
    _ ≤ ∑' k, ENNReal.ofReal (w k) * B^2 := by
      apply ENNReal.tsum_le_tsum
      intro k
      rw [lintegral_smul_measure, smul_eq_mul, ← sq]
      exact mul_le_mul' le_rfl (pow_le_pow_left' (hb k) 2)
    _ = _ := by rw [ENNReal.tsum_mul_right, wsum, one_mul]

/-- A level set with height and mass at least c gives L¹ norm at least c². -/
theorem level_bound (μ : Measure X) (F : X → ℂ) (c : ℝ) (hc : 0 < c)
    (s : Set X) (hs : MeasurableSet s) (mass : ENNReal.ofReal c ≤ μ s)
    (height : ∀ x ∈ s, c ≤ ‖F x‖) : ENNReal.ofReal (c^2) ≤ eLpNorm F 1 μ := by
  rw [eLpNorm_one_eq_lintegral_enorm, sq, ENNReal.ofReal_mul hc.le]
  apply le_trans (mul_le_mul' le_rfl mass)
  rw [← lintegral_indicator_const hs]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx]
    exact (ENNReal.ofReal_le_ofReal (height x hx)).trans_eq (ofReal_norm _)
  · rw [indicator_of_notMem hx]
    exact bot_le

/-- Finite-test reduction for the weak factorization problem.
A represents H¹, H represents H². All analytic input is explicit. -/
theorem separation (P : Measure X → Prop) (v : X → A →L[ℝ] ℂ) (ev : H → X → ℂ)
    (mA : ∀ f, Measurable (fun x => v x f)) (mH : ∀ f, Measurable (ev f))
    (C c : ℝ) (hc : 0 < c)
    (tests : ∀ ε : ℝ, 0 < ε → ∃ (μ : Measure X) (f : A) (s : Set X),
      IsProbabilityMeasure μ ∧
      (∀ g, eLpNorm (ev g) 2 μ ≤ ENNReal.ofReal (C * ‖g‖)) ∧
      ‖f‖ < ε ∧ MeasurableSet s ∧ ENNReal.ofReal c ≤ μ s ∧
      (∀ x ∈ s, c ≤ ‖v x f‖) ∧ P μ) :
    ∃ (ν : Measure X) (f : A), IsProbabilityMeasure ν ∧
      (∀ g, eLpNorm (ev g) 2 ν ≤ ENNReal.ofReal (C * ‖g‖)) ∧
      ¬ Integrable (fun x => v x f) ν ∧ ¬ WeakProduct ev (fun x => v x f) ∧
      ∃ μ : ℕ → Measure X, ν = mix μ ∧ ∀ k, P (μ k) ∧
        ∀ g, eLpNorm (ev g) 2 (μ k) ≤ ENNReal.ofReal (C * ‖g‖) := by
  let t (k : ℕ) := ((k:ℝ)+1) / (w k * c^2)
  have ht (k : ℕ) : 0 < t k := by
    have := wpos k
    unfold t
    positivity
  have Htest (k : ℕ) := tests ((1/((k:ℝ)+1)) / t k)
    (div_pos (by positivity) (ht k))
  choose μ f s h using Htest
  have emb (g : H) : eLpNorm (ev g) 2 (mix μ) ≤ ENNReal.ofReal (C * ‖g‖) :=
    mix_bound μ (ev g) _ (fun k => (h k).2.1 g)
  suffices Hbad : ∃ f : A, ¬ Integrable (fun x => v x f) (mix μ) by
    obtain ⟨F,hF⟩ := Hbad
    exact ⟨mix μ, F, mix_probability μ (fun k => (h k).1), emb, hF,
      no_weak_product (mix μ) ev C (fun g => (mH g).aestronglyMeasurable) emb hF,
      μ,rfl,fun k => ⟨(h k).2.2.2.2.2.2,(h k).2.1⟩⟩
  apply escape (mix μ) v mA
  intro δ hδ B hB
  have small := tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)
  have big := ENNReal.tendsto_nat_nhds_top.eventually (lt_mem_nhds hB)
  obtain ⟨k,hk,hk'⟩ := (small.and big).exists
  obtain ⟨_,_,hf,hs,mass,height,_⟩ := h k
  refine ⟨t k • f k, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ht k), mul_comm]
    exact lt_trans ((lt_div_iff₀ (ht k)).mp hf) hk
  · let F := fun x => v x (f k)
    have hlev := level_bound (μ k) F c hc (s k) hs mass height
    have hdom : ENNReal.ofReal (w k) * ENNReal.ofReal (c^2) ≤ eLpNorm F 1 (mix μ) := by
      apply le_trans (mul_le_mul' le_rfl hlev)
      rw [← eLpNorm_one_smul_measure]
      exact eLpNorm_mono_measure _ (Measure.le_sum (fun j => ENNReal.ofReal (w j) • μ j) k)
    have heq : (fun x => v x (t k • f k)) = t k • F := by
      funext x
      exact map_smul (v x) _ _
    rw [heq, eLpNorm_const_smul, Real.enorm_of_nonneg (ht k).le]
    apply lt_of_lt_of_le _ (mul_le_mul' le_rfl hdom)
    rw [← ENNReal.ofReal_mul (wpos k).le, ← ENNReal.ofReal_mul (ht k).le,
        show t k * (w k * c^2) = (k:ℝ) + 1 from
          div_mul_cancel₀ _ (mul_pos (wpos k) (pow_pos hc 2)).ne']
    apply lt_of_lt_of_le hk'
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)

end Bidisc

/-! Finite propagation for the successive Blaschke factors. Work in a
complex Hilbert space with an isometry S and a unit wandering vector u.
Multiplication by z on H² is the motivating example. -/
namespace Bidisc
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
abbrev Iso (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  E →ₗᵢ[ℂ] E
variable (S : Iso E) (u : E)

theorem power_eval (T : Iso E) (n : ℕ) (x : E) : (T^n) x = T^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Function.iterate_succ_apply', ← ih]; rfl

def mon (m : ℕ) (j : Fin m) : E := (S^j.val) u
def pol (m : ℕ) : Submodule ℂ E := Submodule.span ℂ (Set.range (mon S u m))

theorem below (hu : ∀ x, ⟪u,S x⟫_ℂ = 0) {j m : ℕ} (hj : j < m) (x : E) :
    ⟪(S^j) u,(S^m) x⟫_ℂ = 0 := by
  obtain ⟨k,hk⟩ : ∃ k, m = j + (1+k) := ⟨m-j-1, by omega⟩
  rw [hk, pow_add, pow_add, pow_one]
  change ⟪(S^j) u,(S^j) (S ((S^k) x))⟫_ℂ = 0
  rw [LinearIsometry.inner_map_map, hu]

theorem mon_ortho (unit : ‖u‖ = 1) (hu : ∀ x, ⟪u,S x⟫_ℂ = 0) (m : ℕ) :
    Orthonormal ℂ (mon S u m) := by
  constructor
  · intro j
    rw [mon, LinearIsometry.norm_map, unit]
  · intro i j h
    rcases lt_or_gt_of_ne h with h|h
    · exact below S u hu h u
    · exact inner_eq_zero_symm.mp (below S u hu h u)

theorem pol_mono {m l : ℕ} (hm : m ≤ l) : pol S u m ≤ pol S u l := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Submodule.subset_span (Set.mem_range.mpr ⟨⟨i.val, lt_of_lt_of_le i.isLt hm⟩,rfl⟩)

theorem shift_pol {m : ℕ} (d : ℕ) {x : E} (hx : x ∈ pol S u m) :
    (S^d) x ∈ pol S u (m+d) := by
  unfold pol at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    apply Submodule.subset_span
    refine ⟨⟨d+i.val, by omega⟩,?_⟩
    simp only [mon, pow_add]
    rfl
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
  | smul a y _ ih => rw [map_smul]; exact Submodule.smul_mem _ _ ih

/-- An isometry can be approximated with b extra coefficients, to relative
error ε. The approximant can always be taken of norm at most the input norm. -/
def Band (T : Iso E) (b : ℕ) (ε : ℝ) : Prop :=
  ∀ (m : ℕ) (x : E), x ∈ pol S u m →
    ∃ y ∈ pol S u (m+b), ‖y‖ ≤ ‖x‖ ∧ ‖T x-y‖ ≤ ε*‖x‖

theorem band_mul {T R : Iso E} {a b : ℕ} {ε δ : ℝ}
    (ht : Band S u T a ε) (hr : Band S u R b δ) (hp : 0 ≤ ε) :
    Band S u (T*R) (b+a) (δ+ε) := by
  intro m x hx
  obtain ⟨y,hy,hy',ey⟩ := hr m x hx
  obtain ⟨z,hz,hz',ez⟩ := ht (m+b) y hy
  rw [← Nat.add_assoc]
  refine ⟨z,hz,hz'.trans hy',?_⟩
  change ‖T (R x)-z‖ ≤ _
  calc
    _ ≤ ‖T (R x)-T y‖ + ‖T y-z‖ := by simpa only [dist_eq_norm] using dist_triangle (T (R x)) (T y) z
    _ ≤ _ := by
      rw [← map_sub, LinearIsometry.norm_map, add_mul]
      exact add_le_add ey (ez.trans (mul_le_mul_of_nonneg_left hy' hp))

theorem band_pow {T : Iso E} {a : ℕ} {ε : ℝ} (ht : Band S u T a ε)
    (hp : 0 ≤ ε) (s : ℕ) : Band S u (T^s) (s*a) (s*ε) := by
  induction s with
  | zero =>
    simp only [pow_zero, zero_mul, Nat.cast_zero]
    intro m x hx
    refine ⟨x,hx,le_rfl,?_⟩
    change ‖x-x‖ ≤ _
    simp
  | succ s ih =>
    rw [pow_succ', Nat.succ_mul, Nat.cast_succ, add_mul, one_mul]
    exact band_mul S u ht ih hp

/-- The recursion for T = β(S^d) is itself a polynomial approximation
algorithm. Starting at zero, each step multiplies the error by r. -/
theorem truncate_factor {T : Iso E} {r : ℝ} (hr : 0 ≤ r) {d : ℕ}
    (eq : ∀ x, T x - (r:ℂ) • x = (S^d) (x - (r:ℂ) • T x))
    (L m : ℕ) (x : E) (hx : x ∈ pol S u m) :
    ∃ y ∈ pol S u (m+L*d), ‖T x-y‖ ≤ r^L*‖x‖ := by
  induction L with
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | succ L ih =>
    obtain ⟨y,hy,he⟩ := ih
    rw [Nat.succ_mul, ← Nat.add_assoc]
    have hx' := pol_mono S u (Nat.le_add_right m (L*d)) hx
    refine ⟨(r:ℂ) • x + (S^d) (x - (r:ℂ) • y),
      Submodule.add_mem _ (Submodule.smul_mem _ _ (pol_mono S u (by omega) hx))
        (shift_pol S u d (Submodule.sub_mem _ hx' (Submodule.smul_mem _ _ hy))),?_⟩
    rw [← sub_sub, eq, ← map_sub, sub_sub_sub_cancel_left, ← smul_sub,
        LinearIsometry.norm_map, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr,
        norm_sub_rev y, pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left he hr

theorem band_factor (unit : ‖u‖ = 1) (hu : ∀ x, ⟪u,S x⟫_ℂ = 0)
    {T : Iso E} {r : ℝ} (hr : 0 ≤ r) {d : ℕ}
    (eq : ∀ x, T x - (r:ℂ) • x = (S^d) (x - (r:ℂ) • T x))
    (L b : ℕ) (hb : d ≤ b) : Band S u T (L*b) (r^L) := by
  intro m x hx
  obtain ⟨y,hy,he⟩ := truncate_factor S u hr eq L m x hx
  let v := mon S u (m+L*d)
  have ho : Orthonormal ℂ v := mon_ortho S u unit hu _
  let z := proj v (T x)
  have hz : z ∈ pol S u (m+L*d) := proj_mem v (T x)
  have best (t : E) (ht : t ∈ pol S u (m+L*d)) :
      ‖T x-t‖^2 = ‖z-t‖^2 + ‖T x-z‖^2 := by
    have H := proj_pair ho (T x) (Submodule.sub_mem _ hz ht)
    have hperp : ⟪z-t,T x-z⟫_ℂ = 0 := by rw [inner_sub_right]; exact sub_eq_zero.mpr H
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hperp
    rw [show z-t+(T x-z) = T x-t by abel] at h
    simpa only [sq] using h
  refine ⟨z,pol_mono S u (Nat.add_le_add_left (Nat.mul_le_mul_left L hb) m) hz,?_,?_⟩
  · have H := best 0 (Submodule.zero_mem _)
    rw [sub_zero, sub_zero, LinearIsometry.norm_map] at H
    nlinarith [norm_nonneg x, sq_nonneg ‖T x-z‖]
  · apply le_trans _ he
    nlinarith [best y hy, sq_nonneg ‖z-y‖, norm_nonneg (T x-y)]

end Bidisc

/-! A lacunary product of Blaschke factors constructed from the shift.
Indexing starts with B₁=S. The factor at step k+1 uses the power N^(k+1). -/
namespace Bidisc
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem transform_commutes {S T R : Iso E} {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (eq : ∀ x, T x - (r:ℂ) • x = S (x - (r:ℂ) • T x)) (h : Commute S R) :
    Commute T R := by
  apply LinearIsometry.ext
  intro x
  change T (R x) = R (T x)
  have he : R (T x) - (r:ℂ) • R x = S (R x - (r:ℂ) • R (T x)) := by
    rw [← map_smul R, ← map_smul R, ← map_sub, eq, ← map_sub]
    exact DFunLike.congr_fun h.eq.symm _
  have sub := congrArg₂ (· - ·) (eq (R x)) he
  rw [sub_sub_sub_cancel_right, ← map_sub, sub_sub_sub_cancel_left, ← smul_sub] at sub
  have H := congrArg norm sub
  rw [LinearIsometry.norm_map, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hr, norm_sub_rev (R (T x))] at H
  by_contra hn
  exact (ne_of_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) hr')) H.symm

variable [CompleteSpace E]

noncomputable def radius (n : ℕ) := Real.exp (-1/(n:ℝ))
theorem radius_pos (n : ℕ) : 0 < radius n := Real.exp_pos _
theorem radius_lt {n : ℕ} (hn : 0 < n) : radius n < 1 :=
  Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by positivity))

variable (S : Iso E) {n : ℕ} (hn : 0 < n) (N : ℕ)

noncomputable def factor (d : ℕ) : Iso E :=
  Classical.choose (transform (S^d) (radius n) (radius_pos n).le (radius_lt hn))

theorem factor_formula (d : ℕ) (x : E) :
    factor S hn d x - (radius n:ℂ) • x =
      (S^d) (x - (radius n:ℂ) • factor S hn d x) :=
  Classical.choose_spec (transform (S^d) (radius n) (radius_pos n).le (radius_lt hn)) x

noncomputable def product : ℕ → Iso E
  | 0 => S
  | k+1 => factor S hn (N^(k+1)) * product k

theorem product_commutes (k : ℕ) : Commute S (product S hn N k) := by
  induction k with
  | zero => exact Commute.refl _
  | succ k ih =>
    rw [product]
    exact Commute.mul_right (transform_commutes (radius_pos n).le (radius_lt hn)
      (factor_formula S hn _) ((Commute.refl S).pow_left _)).symm ih

theorem split_power (k s : ℕ) : (product S hn N (k+1))^s =
    (factor S hn (N^(k+1)))^s * (product S hn N k)^s := by
  rw [product]
  exact (transform_commutes (radius_pos n).le (radius_lt hn)
    (factor_formula S hn _) ((product_commutes S hn N k).pow_left _)).mul_pow _

variable (u : E)
theorem product_band (unit : ‖u‖ = 1) (hu : ∀ x, ⟪u,S x⟫_ℂ = 0)
    (hN : 0 < N) (L k b : ℕ) (hb : N^k ≤ b) :
    Band S u (product S hn N k) (1+k*(L*b)) (k*(radius n)^L) := by
  induction k with
  | zero =>
    simp only [product, zero_mul, Nat.cast_zero, add_zero]
    intro m x hx
    refine ⟨S x,?_,(S.norm_map x).le,by simp⟩
    simpa using shift_pol S u 1 hx
  | succ k ih =>
    have h₁ := band_factor S u unit hu (radius_pos n).le
      (factor_formula S hn (N^(k+1))) L b hb
    have h₂ := ih ((Nat.pow_le_pow_right hN (Nat.le_succ k)).trans hb)
    rw [product, Nat.succ_mul, ← Nat.add_assoc, Nat.cast_succ, add_mul, one_mul]
    exact band_mul S u h₁ h₂ (pow_nonneg (radius_pos _).le _)

end Bidisc

/-! The quantitative cutoff for (11) is uniform over the rows and all the
Fourier modes. In the indexing of the manuscript i = k+2. -/
namespace Bidisc
open Filter Finset
open scoped InnerProductSpace Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (S : Iso E) (u : E)

theorem orbit_span (T : Iso E) (s m : ℕ) :
    Submodule.span ℂ (Set.range (orbit T (mon S u m) s)) =
      Submodule.map (T^s).toLinearMap (pol S u m) := by
  have H : orbit T (mon S u m) s = (T^s) ∘ (mon S u m) := by
    funext j
    rw [Function.comp_apply, power_eval]
    rfl
  rw [H, Set.range_comp]
  unfold pol
  rw [Submodule.map_span]
  rfl

theorem width {n L N : ℕ} (hN : 1 + n*(1+n*L) ≤ N)
    (k s : ℕ) (hk : k ≤ n) (hs : s ≤ n) :
    N^k + s*(1+k*(L*N^k)) ≤ N^(k+1) := by
  have h : 0 < N := by omega
  calc
    _ ≤ N^k + n*(N^k + n*(L*N^k)) :=
      Nat.add_le_add_left (Nat.mul_le_mul hs
        (Nat.add_le_add (Nat.one_le_pow _ _ h) (Nat.mul_le_mul_right _ hk))) _
    _ = (1+n*(1+n*L))*N^k := by ring
    _ ≤ _ := by rw [pow_succ']; exact Nat.mul_le_mul_right _ hN

theorem choose_length (n : ℕ) (hn : 0 < n) :
    ∃ L : ℕ, (n:ℝ)*(n*(radius n)^L) ≤ 1/n := by
  have H := ((tendsto_pow_atTop_nhds_zero_of_lt_one (radius_pos n).le
    (radius_lt hn)).const_mul (n:ℝ)).const_mul (n:ℝ)
  rw [mul_zero,mul_zero] at H
  obtain ⟨L,hL⟩ := (H.eventually (gt_mem_nhds (show (0:ℝ) < 1 / (n:ℝ) by positivity))).exists
  exact ⟨L,hL.le⟩

variable [CompleteSpace E] {n : ℕ} (hn : 0 < n)

theorem factor_low {m : ℕ} (hu : ∀ x, ⟪u,S x⟫_ℂ = 0)
    (j : Fin m) (x : E) :
    ⟪mon S u m j, factor S hn m x⟫_ℂ = (radius n:ℂ) * ⟪mon S u m j,x⟫_ℂ := by
  have H := below S u hu j.isLt (x - (radius n:ℂ) • factor S hn m x)
  rw [← factor_formula, inner_sub_right, inner_smul_right] at H
  exact sub_eq_zero.mp H

theorem approximation (unit : ‖u‖ = 1) (hu : ∀ x, ⟪u,S x⟫_ℂ = 0)
    {L N : ℕ} (hL : (n:ℝ)*(n*(radius n)^L) ≤ 1/n)
    (hN : 1 + n*(1+n*L) ≤ N) (k s : ℕ) (hk : k ≤ n) (hs : s ≤ n)
    (y : E) (hy : y ∈ Submodule.span ℂ (Set.range
      (orbit (product S hn N (k+1)) (mon S u (N^k)) s))) :
    ∃ z ∈ Submodule.span ℂ (Set.range
      (orbit (factor S hn (N^(k+1))) (mon S u (N^(k+1))) s)),
      ‖y-z‖ ≤ (1/(n:ℝ))*‖y‖ := by
  rw [orbit_span, Submodule.mem_map] at hy
  obtain ⟨x,hx,rfl⟩ := hy
  have hp := (radius_pos n).le
  have H := product_band S hn N u unit hu (by omega) L k (N^k) le_rfl
  obtain ⟨p,hp',_,he⟩ := band_pow S u H (by positivity) s _ x hx
  let T := factor S hn (N^(k+1))
  refine ⟨(T^s) p,?_,?_⟩
  · rw [orbit_span]
    exact Submodule.mem_map.mpr ⟨p,pol_mono S u (width hN k s hk hs) hp',rfl⟩
  · have hb : (s:ℝ)*(k*(radius n)^L) ≤ 1/n := by
      exact le_trans (mul_le_mul (Nat.cast_le.mpr hs)
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity))
        (by positivity) (by positivity)) hL
    change ‖((product S hn N (k+1))^s) x - (T^s) p‖ ≤
      (1/(n:ℝ))*‖((product S hn N (k+1))^s) x‖
    rw [LinearIsometry.norm_map, split_power]
    change ‖(T^s) (((product S hn N k)^s) x) - (T^s) p‖ ≤ _
    rw [← map_sub, LinearIsometry.norm_map]
    exact he.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

/-- The shift version of (11) for the actual recursively defined product.
There is no approximation or multiplier hypothesis in this theorem. -/
theorem lacunary_square (unit : ‖u‖ = 1) (hu : ∀ x, ⟪u,S x⟫_ℂ = 0) :
    ∀ᶠ N : ℕ in atTop, ∀ k ≤ n, ∀ h : E,
      (∀ a, ⟪mon S u (N^(k+1)) a,h⟫_ℂ = 0) →
      ∑ t ∈ range (n-1), (n:ℝ) / ((t:ℝ)+1)^2 *
        energy (product S hn N (k+1)) (mon S u (N^k)) h (t+1) ≤ 66 * ‖h‖^2 := by
  obtain ⟨L,hL⟩ := choose_length n hn
  filter_upwards [eventually_ge_atTop (1+n*(1+n*L))] with N hN
  intro k hk h hh
  exact eq11 (factor S hn (N^(k+1))) (mon S u (N^(k+1)))
    (orbit (product S hn N (k+1)) (mon S u (N^k))) h n hn
    (mon_ortho S u unit hu _) (factor_low S u hn hu) hh
    (orbit_ortho _ _ (mon_ortho S u unit hu _))
    (fun s _ hs => approximation S u hn unit hu hL hN k s hk hs.le)

end Bidisc

/-! Slicing a bidisc polynomial by one Fourier index. The block with
index i has frequencies [N^(i-1), N^i). Only i ≥ 3 is needed here. -/
namespace Bidisc
open Finset Filter
open scoped InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (S : Iso E) (u : E)
def block (N i : ℕ) := Ico (N^(i-1)) (N^i)
def rows (n : ℕ) := Ico 3 (n+1)
def slice (N i : ℕ) (f : ℕ → ℕ → ℂ) (b : ℕ) :=
  ∑ a ∈ block N i, f a b • (S^a) u
noncomputable def mass (m : ℕ) (f : ℕ → ℕ → ℂ) :=
  ∑ a ∈ range m, ∑ b ∈ range m, ‖f a b‖^2

theorem powers_ortho (unit : ‖u‖ = 1) (hu : ∀ x, ⟪u,S x⟫_ℂ = 0) :
    Orthonormal ℂ (fun a : ℕ => (S^a) u) := by
  constructor
  · intro j
    rw [LinearIsometry.norm_map, unit]
  · intro i j h
    rcases lt_or_gt_of_ne h with h|h
    · exact below S u hu h u
    · exact inner_eq_zero_symm.mp (below S u hu h u)

theorem slice_norm (unit : ‖u‖ = 1) (hu : ∀ x, ⟪u,S x⟫_ℂ = 0)
    (N i : ℕ) (f : ℕ → ℕ → ℂ) (b : ℕ) :
    ‖slice S u N i f b‖^2 = ∑ a ∈ block N i, ‖f a b‖^2 := by
  apply Complex.ofReal_injective
  erw [Complex.ofReal_pow, ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (slice S u N i f b),
       slice, (powers_ortho S u unit hu).inner_sum (fun a => f a b) (fun a => f a b),
       Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem slice_high (hu : ∀ x, ⟪u,S x⟫_ℂ = 0)
    (N i : ℕ) (f : ℕ → ℕ → ℂ) (b : ℕ) (a : Fin (N^(i-1))) :
    ⟪mon S u _ a,slice S u N i f b⟫_ℂ = 0 := by
  rw [slice, inner_sum]
  apply sum_eq_zero
  intro j hj
  rw [inner_smul_right, mon, below S u hu (lt_of_lt_of_le a.isLt (mem_Ico.mp hj).1), mul_zero]

theorem slices_total (unit : ‖u‖ = 1) (hu : ∀ x, ⟪u,S x⟫_ℂ = 0)
    (N n : ℕ) (hN : 0 < N) (f : ℕ → ℕ → ℂ) :
    ∑ i ∈ rows n, ∑ b ∈ range (N^n), ‖slice S u N i f b‖^2 ≤ mass (N^n) f := by
  let G (j : ℕ) := ∑ a ∈ range (N^j), ∑ b ∈ range (N^n), ‖f a b‖^2
  have H (i : ℕ) : (∑ b ∈ range (N^n), ‖slice S u N (i+1) f b‖^2) = G (i+1) - G i := by
    simp_rw [slice_norm S u unit hu]
    rw [sum_comm]
    unfold block
    rw [sum_Ico_eq_sub _ (Nat.pow_le_pow_right hN (Nat.sub_le _ _))]
    rfl
  calc
    _ ≤ ∑ i ∈ Ico 1 (n+1), ∑ b ∈ range (N^n), ‖slice S u N i f b‖^2 := by
      exact sum_le_sum_of_subset_of_nonneg
        (fun i hi => mem_Ico.mpr ⟨le_trans (by decide : 1 ≤ 3) (mem_Ico.mp hi).1,
          (mem_Ico.mp hi).2⟩) (by intros; positivity)
    _ = G n - G 0 := by
      rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      simpa only [Nat.add_comm 1, H] using
        (show (∑ i ∈ range n, ∑ b ∈ range (N^n), ‖slice S u N (i+1) f b‖^2)
          = G n - G 0 by simp_rw [H]; exact sum_range_sub G n)
    _ ≤ _ := sub_le_self _ (by unfold G; positivity)

variable [CompleteSpace E] {n : ℕ} (hn : 0 < n)

noncomputable def entry (N i s : ℕ) (f : ℕ → ℕ → ℂ) (a b : ℕ) :=
  ⟪(product S hn N (i-1))^[s] ((S^a) u), slice S u N i f b⟫_ℂ

noncomputable def sliceEnergy (N s : ℕ) (f : ℕ → ℕ → ℂ) (i : ℕ) :=
  ∑ b ∈ range (N^n), ∑ a ∈ range (N^(i-2)), ‖entry S u hn N i s f a b‖^2

theorem slice_square (unit : ‖u‖ = 1) (hu : ∀ x, ⟪u,S x⟫_ℂ = 0) :
    ∀ᶠ N : ℕ in atTop, ∀ f : ℕ → ℕ → ℂ,
      ∑ t ∈ range (n-1), (n:ℝ) / ((t:ℝ)+1)^2 *
        (∑ i ∈ rows n, sliceEnergy S u hn N (t+1) f i) ≤ 66 * mass (N^n) f := by
  filter_upwards [lacunary_square S u hn unit hu, eventually_gt_atTop 0] with N H hN
  intro f
  apply le_trans _ (mul_le_mul_of_nonneg_left (slices_total S u unit hu N n hN f)
    (by norm_num : (0:ℝ) ≤ 66))
  simp only [sliceEnergy, mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro i hi
  rw [sum_comm]
  apply sum_le_sum
  intro b _
  obtain ⟨hi₁,hi₂⟩ := mem_Ico.mp hi
  have hh := H (i-2) (by omega) (slice S u N i f b)
  rw [show i-2+1 = i-1 by omega] at hh
  have hp := hh (slice_high S u hu N i f b)
  apply le_trans _ hp
  apply sum_le_sum
  intro t _
  rw [← mul_sum, ← Fin.sum_univ_eq_sum_range]
  exact le_rfl

end Bidisc

/-! Opposite-order pairings for arbitrary Fourier coefficient arrays.
The factor 2 accounts for interchanging the two blocks. -/
namespace Bidisc
open Finset Filter
open scoped InnerProductSpace ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (S W : Iso E) (u : E) {n : ℕ} (hn : 0 < n)

def transpose (f : ℕ → ℕ → ℂ) (i j : ℕ) := f j i

noncomputable def pairing (N s : ℕ) (f : ℕ → ℕ → ℂ) (i j : ℕ) :=
  ∑ b ∈ range (N^(j-2)), ∑ a ∈ range (N^(i-2)),
    entry S u hn N i s f a b * conj (entry W u hn N j s (transpose f) b a)

theorem pairing_bound (N s : ℕ) (hN : 0 < N) (f : ℕ → ℕ → ℂ)
    (i : ℕ) (hi : i ∈ rows n) (j : ℕ) (hj : j ∈ rows n) :
    2 * ‖pairing S W u hn N s f i j‖ ≤ sliceEnergy S u hn N s f i +
      sliceEnergy W u hn N s (transpose f) j := by
  let X := entry S u hn N i s f
  let Y := entry W u hn N j s (transpose f)
  have hi' := (mem_Ico.mp hi).2
  have hj' := (mem_Ico.mp hj).2
  unfold pairing
  calc
    _ ≤ 2 * ∑ b ∈ range (N^(j-2)), ‖∑ a ∈ range (N^(i-2)), X a b * conj (Y b a)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
    _ ≤ ∑ b ∈ range (N^(j-2)), ∑ a ∈ range (N^(i-2)), (‖X a b‖^2 + ‖Y b a‖^2) := by
      rw [mul_sum]
      apply sum_le_sum
      intro b _
      apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
      rw [mul_sum]
      apply sum_le_sum
      intro a _
      rw [norm_mul, Complex.norm_conj]
      nlinarith [sq_nonneg (‖X a b‖ - ‖Y b a‖)]
    _ ≤ _ := by
      simp only [sum_add_distrib]
      apply add_le_add
      · exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.pow_le_pow_right hN
          (by omega : j-2 ≤ n))) (by intros; positivity)
      · rw [sum_comm]
        exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.pow_le_pow_right hN
          (by omega : i-2 ≤ n))) (by intros; positivity)

/-- The absolute sum with c_s replaced by its upper bound 1/n. -/
noncomputable def opposite (N : ℕ) (f : ℕ → ℕ → ℂ) :=
  ∑ t ∈ range (n-1), ∑ i ∈ rows n, ∑ j ∈ rows n,
    coeff n (t+1) i j * (2 * ‖pairing S W u hn N (t+1) f i j‖)

theorem opposite_bound (unit : ‖u‖ = 1) (hu : ∀ x, ⟪u,S x⟫_ℂ = 0) (hv : ∀ x, ⟪u,W x⟫_ℂ = 0) :
    ∀ᶠ N : ℕ in atTop, ∀ f : ℕ → ℕ → ℂ,
      opposite S W u hn N f ≤ 528 * mass (N^n) f := by
  filter_upwards [slice_square S u hn unit hu, slice_square W u hn unit hv, eventually_gt_atTop 0] with N H H₂ hN
  intro f
  let B (T : Iso E) (g : ℕ → ℕ → ℂ) (t : ℕ) :=
    (n:ℝ) / ((t:ℝ)+1)^2 * (∑ i ∈ rows n, sliceEnergy T u hn N (t+1) g i)
  have h₁ : ∑ t ∈ range (n-1), B S f t ≤ 66 * mass (N^n) f := H f
  have h₂ : ∑ t ∈ range (n-1), B W (transpose f) t ≤ 66 * mass (N^n) f := by
    have H' := H₂ (transpose f)
    rw [show mass (N^n) (transpose f) = mass (N^n) f from sum_comm] at H'
    exact H'
  calc
    _ ≤ ∑ t ∈ range (n-1), 4 * (B S f t + B W (transpose f) t) := by
      apply sum_le_sum
      intro t ht
      have h := mem_range.mp ht
      have hc := crossing n (t+1) (rows n) (rows n) (by omega) (by omega)
        (sliceEnergy S u hn N (t+1) f) (sliceEnergy W u hn N (t+1) (transpose f))
        (fun i => by unfold sliceEnergy; positivity) (fun j => by unfold sliceEnergy; positivity)
        (pairing S W u hn N (t+1) f) (pairing_bound S W u hn N (t+1) hN f)
      rw [Nat.cast_succ, mul_assoc, mul_add ((n:ℝ) / ((t:ℝ)+1)^2)] at hc
      exact hc
    _ ≤ _ := by rw [← mul_sum, sum_add_distrib]; linarith

end Bidisc
/-! Compression of high Blaschke factors and separation of the two shifts.
In the bidisc, Low S m means that the degree in the S coordinate is < m.
The other coordinate preserves this subspace. -/
namespace Bidisc
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (S W : Iso E) {n : ℕ} (hn : 0 < n) (N : ℕ)

def Low (m : ℕ) (x : E) := ∀ y, ⟪x,(S^m) y⟫_ℂ = 0

def Separate := ∀ (m : ℕ) (x : E), Low S m x → Low S m (W x)

omit [CompleteSpace E] in
theorem low_mono {l m : ℕ} (h : l ≤ m) {x : E} (hx : Low S l x) : Low S m x := by
  intro y
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  exact hx ((S^k) y)

theorem factor_compress {d m : ℕ} (hm : m ≤ d) {x : E} (hx : Low S m x) (y : E) :
    ⟪x,factor S hn d y⟫_ℂ = (radius n:ℂ)*⟪x,y⟫_ℂ := by
  have H := low_mono S hm hx (y - (radius n:ℂ) • factor S hn d y)
  rw [← factor_formula, inner_sub_right, inner_smul_right] at H
  exact sub_eq_zero.mp H

theorem prod_compress (hN : 0 < N) (i a : ℕ) (hi : i ≤ a)
    {x : E} (hx : Low S (N^(i+1)) x) (s : ℕ) (y : E) :
    ⟪x,(product S hn N a ^ s) y⟫_ℂ =
      (radius n:ℂ)^((a-i)*s)*⟪x,(product S hn N i ^ s) y⟫_ℂ := by
  induction a,hi using Nat.le_induction with
  | base => simp
  | succ a h ih =>
    have step (k : ℕ) (z : E) : ⟪x,((factor S hn (N^(a+1)))^k) z⟫_ℂ =
        (radius n:ℂ)^k * ⟪x,z⟫_ℂ := by
      induction k with
      | zero => rw [pow_zero, pow_zero, one_mul]; rfl
      | succ k ihk =>
        rw [pow_succ' _ k, pow_succ' (radius n:ℂ) k, mul_assoc]
        exact (factor_compress S hn (Nat.pow_le_pow_right hN (Nat.succ_le_succ h)) hx _).trans
          (congrArg ((radius n:ℂ) * ·) ihk)
    rw [split_power, show a+1-i=1+(a-i) by omega, add_mul, one_mul, pow_add (radius n:ℂ), mul_assoc]
    exact (step s ((product S hn N a ^ s) y)).trans (congrArg ((radius n:ℂ)^s * ·) ih)

theorem prod_commute_right (h : Commute S W) (a : ℕ) :
    Commute (product S hn N a) W := by
  induction a with
  | zero => exact h
  | succ a ih =>
    rw [product]
    exact Commute.mul_left (transform_commutes (radius_pos n).le (radius_lt hn)
      (factor_formula S hn _) (h.pow_left _)) ih

theorem prod_commute (h : Commute S W) (a b : ℕ) :
    Commute (product S hn N a) (product W hn N b) :=
  prod_commute_right S _ hn N (prod_commute_right W S hn N h.symm b).symm a

omit [CompleteSpace E] in
theorem low_power (sep : Separate S W) (m k : ℕ) {x : E} (hx : Low S m x) :
    Low S m ((W^k) x) := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [pow_succ']; exact sep m _ ih

theorem low_factor (sep : Separate S W) (d : ℕ) : Separate S (factor W hn d) := by
  intro m x hx
  let T := factor W hn d
  let r := radius n
  have hr : 0 < r := radius_pos _
  have aux (k : ℕ) : ∃ z, Low S m z ∧ ‖T x - z‖ ≤ r^k * ‖x‖ := by
    induction k with
    | zero => exact ⟨0,fun _ => inner_zero_left _,by simp⟩
    | succ k ih =>
      obtain ⟨z,hz,he⟩ := ih
      refine ⟨(r:ℂ) • x + (W^d) (x - (r:ℂ) • z),?_,?_⟩
      · have hv : Low S m (x - (r:ℂ) • z) := by
          intro y
          rw [inner_sub_left, inner_smul_left, hx, hz, mul_zero, sub_zero]
        intro y
        rw [inner_add_left, inner_smul_left, hx, low_power S W sep m d hv, mul_zero, add_zero]
      · have hT : T x - (r:ℂ) • x = (W^d) (x - (r:ℂ) • T x) := factor_formula W hn d x
        rw [← sub_sub, hT, ← map_sub, sub_sub_sub_cancel_left, ← smul_sub,
          LinearIsometry.norm_map, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hr.le, norm_sub_rev z, pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left he hr.le
  intro y
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  have lim := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le (radius_lt hn)).mul_const
    ‖x‖).mul_const ‖(S^m) y‖
  rw [zero_mul,zero_mul] at lim
  apply ge_of_tendsto lim
  apply Filter.Eventually.of_forall
  intro k
  obtain ⟨z,hz,he⟩ := aux k
  have H := norm_inner_le_norm (𝕜 := ℂ) (T x-z) ((S^m) y)
  rw [inner_sub_left,hz,sub_zero] at H
  exact H.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))

theorem low_product (sep : Separate S W) (a : ℕ) : Separate S (product W hn N a) := by
  induction a with
  | zero => exact sep
  | succ a ih =>
    rw [product]
    exact fun m x hx => low_factor S W hn sep _ m _ (ih m x hx)

end Bidisc

/-! The operator K(A,B) is the normalized divided difference for two
commuting isometries. Its Gram matrix compresses to geometric factors. -/
namespace Bidisc
open Finset
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def atom (A B : Iso E) (n k : ℕ) : Iso E := A^k * B^(n-1-k)

noncomputable def kernel (A B : Iso E) (n : ℕ) : E →ₗ[ℂ] E :=
  ((n:ℂ)⁻¹) • (∑ k ∈ range n, (atom A B n k).toLinearMap)

theorem gram_entry {A B : Iso E} (h : Commute A B) {k l n : ℕ} (hk : k < n)
    (hl : l ≤ k) (x y : E) :
    ⟪atom A B n k x,atom A B n l y⟫_ℂ = ⟪(A^(k-l)) x,(B^(k-l)) y⟫_ℂ := by
  let T := A^l * B^(n-1-k)
  have he : atom A B n k = T * A^(k-l) := by
    unfold atom T
    rw [mul_assoc, (h.pow_pow (k-l) (n-1-k)).eq.symm, ← mul_assoc, ← pow_add,
      Nat.add_sub_of_le hl]
  have hf : atom A B n l = T * B^(k-l) := by
    unfold atom T
    rw [mul_assoc, ← pow_add, show n-1-k+(k-l) = n-1-l by omega]
  rw [he,hf]
  exact T.inner_map_map _ _

theorem kernel_norm (A B : Iso E) (n : ℕ) (hn : 0 < n) (x : E) :
    (n:ℝ)^2 * ‖kernel A B n x‖^2 =
    ‖∑ k ∈ range n, ∑ l ∈ range n, ⟪atom A B n k x,atom A B n l x⟫_ℂ‖ := by
  let w := ∑ k ∈ range n, atom A B n k x
  have H : (∑ k ∈ range n, ∑ l ∈ range n, ⟪atom A B n k x,atom A B n l x⟫_ℂ)
      = ⟪w,w⟫_ℂ := by
    unfold w
    simp only [sum_inner, inner_sum]
    exact sum_comm
  rw [H, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _), kernel, LinearMap.smul_apply, LinearMap.sum_apply,
    norm_smul, norm_inv, Complex.norm_natCast]
  change (n:ℝ)^2 * (((n:ℝ)⁻¹)*‖w‖)^2 = ‖w‖^2
  field_simp

variable [CompleteSpace E] (S W : Iso E) {n : ℕ} (hn : 0 < n) (N : ℕ)

noncomputable def rectangle (i j : ℕ) :=
  kernel (product S hn N i) (product W hn N j) n

noncomputable def term (i j k : ℕ) :=
  atom (product S hn N i) (product W hn N j) n k

theorem compress_entry (hN : 0 < N) (hc : Commute S W) (hz : Separate S W)
    (hw : Separate W S) {i j a b : ℕ} (hi : i ≤ a) (hj : j ≤ b)
    {x y : E} (hx : Low W (N^(j+1)) x) (hy : Low S (N^(i+1)) y)
    {k l : ℕ} (hk : k < n) (hl : l ≤ k) :
    ⟪term S W hn N a b k x,term S W hn N a b l y⟫_ℂ =
    ((radius n:ℂ)^((a-i+(b-j))*(k-l))) *
    ⟪term S W hn N i j k x,term S W hn N i j l y⟫_ℂ := by
  unfold term
  rw [gram_entry (prod_commute S W hn N hc a b) hk hl,
      gram_entry (prod_commute S W hn N hc i j) hk hl]
  have h₁ := low_power W _ (low_product W S hn N hw a) _ (k-l) hx
  have h₂ := low_power S _ (low_product S W hn N hz j) _ (k-l) hy
  rw [prod_compress W hn N hN j b hj h₁, ← inner_conj_symm
    ((product S hn N a ^ (k-l)) x) ((product W hn N j ^ (k-l)) y),
    prod_compress S hn N hN i a hi h₂, map_mul, map_pow, Complex.conj_ofReal, inner_conj_symm,
    add_mul, pow_add]
  ring

theorem compress_gram (hN : 0 < N) (hc : Commute S W) (hz : Separate S W)
    (hw : Separate W S) {i j a b : ℕ} (hi : i ≤ a) (hj : j ≤ b)
    {x : E} (hx : Low W (N^(j+1)) x) (hy : Low S (N^(i+1)) x)
    {k l : ℕ} (hk : k < n) (hl : l < n) :
    ⟪term S W hn N a b k x,term S W hn N a b l x⟫_ℂ =
    ((radius n:ℂ)^(a-i+(b-j)))^(k-l+(l-k)) *
    ⟪term S W hn N i j k x,term S W hn N i j l x⟫_ℂ := by
  rcases le_total l k with h|h
  · rw [Nat.sub_eq_zero_of_le h,add_zero,← pow_mul]
    exact compress_entry S W hn N hN hc hz hw hi hj hx hy hk h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,← pow_mul,← inner_conj_symm,
        compress_entry S W hn N hN hc hz hw hi hj hx hy hl h,
        map_mul,map_pow,Complex.conj_ofReal,inner_conj_symm]

end Bidisc

/-! Common-index estimate. On the kth nested subspace the remaining
quadratic forms agree, and their sum has norm at most 8. This suffices
for an embedding with constant 81. The proof uses a single trial vector
at each step and does not invoke a one-variable Carleson theorem. -/
namespace Bidisc
open Finset
open scoped InnerProductSpace

private theorem descent (m t a b d : ℝ) (hm : 1 ≤ m) (ht : t * (9*m) = 1)
    (ht0 : 0 ≤ t) (hd : m*b^2 ≤ 8*d^2) :
    (a+b)^2 + 81 * (((1-t)*d)^2 + (m-1)*(a+t*b)^2) ≤
      81 * (d^2 + m*a^2) := by
  have ht1 : t ≤ 1 := by nlinarith
  have hgain := mul_le_mul_of_nonneg_left hd
    (show 0 ≤ 2*t-t^2 by nlinarith)
  have hy : (a+t*b)^2 ≤ (1+8*t)*a^2 + (t^2+t/8)*b^2 := by
    nlinarith only [mul_nonneg ht0 (sq_nonneg (8*a-b))]
  have hl := mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hm)
  have h1 : (m-1)*(1+8*t) = m-1/9-8*t := by linarith
  have h2 : (2*t-t^2)*m/8 - (m-1)*(t^2+t/8) = 1/72+t^2 := by
    nlinarith only [ht, congrArg (fun x => x*t) ht]
  nlinarith only [hgain, hl, congrArg (fun x => x*a^2) h1, congrArg (fun x => x*b^2) h2,
    sq_nonneg (8*a-b), mul_nonneg ht0 (sq_nonneg a), sq_nonneg (t*b)]

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem nested_step (T : E →ₗ[ℂ] F) (R : Submodule ℂ E) (g x y : E)
    (hx : x ∈ R) (hy : y ∈ R) (hp : ∀ v ∈ R, ⟪g-x,v⟫_ℂ = 0)
    (m : ℝ) (hm : 1 ≤ m) (bound : ∀ v ∈ R, m * ‖T v‖^2 ≤ 8 * ‖v‖^2) :
    ∃ z ∈ R, ‖T x‖^2 + 81 * (‖g-z‖^2 + (m-1)*‖T z‖^2) ≤
      81 * (‖g-y‖^2 + m*‖T y‖^2) := by
  let t := 1/(9*m)
  have ht : t * (9*m) = 1 := div_mul_cancel₀ _ (by linarith)
  have ht0 : 0 ≤ t := div_nonneg zero_le_one (by linarith)
  have ht1 : t ≤ 1 := by nlinarith
  let z := y + (t:ℂ) • (x-y)
  have hv := R.sub_mem hx hy
  have hz : z ∈ R := R.add_mem hy (R.smul_mem _ hv)
  refine ⟨z,hz,?_⟩
  have pyth (w : E) (hw : w ∈ R) : ‖g-w‖^2 = ‖g-x‖^2 + ‖x-w‖^2 := by
    have H := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (hp (x-w) (R.sub_mem hx hw))
    rw [sub_add_sub_cancel] at H
    simpa only [sq] using H
  have hz' : ‖x-z‖ = (1-t)*‖x-y‖ := by
    have H : x-z = ((1-t:ℝ):ℂ) • (x-y) := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
      unfold z
      abel
    rw [H,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  have htx : ‖T x‖ ≤ ‖T y‖ + ‖T (x-y)‖ := by
    simpa only [← map_add, add_sub_cancel] using norm_add_le (T y) (T (x-y))
  have htz : ‖T z‖ ≤ ‖T y‖ + t*‖T (x-y)‖ := by
    unfold z
    rw [map_add, map_smul]
    apply (norm_add_le _ _).trans
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
  have H := descent m t ‖T y‖ ‖T (x-y)‖ ‖x-y‖ hm ht ht0 (bound _ hv)
  rw [pyth z hz, pyth y hy, hz']
  linarith only [H, pow_le_pow_left₀ (norm_nonneg _) htx 2,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) htz 2) (sub_nonneg.mpr hm)]

/-- The diagonal tail hypothesis is precisely what the replacement of
densities gives on one nested family of rectangles. -/
theorem nested_embedding (n : ℕ) (T : ℕ → E →ₗ[ℂ] F) (R : ℕ → Submodule ℂ E)
    (nest : Monotone R) (g : E) (x : ℕ → E) (hx : ∀ i < n, x i ∈ R i)
    (projx : ∀ i < n, ∀ v ∈ R i, ⟪g-x i,v⟫_ℂ = 0)
    (same : ∀ i < n, ∀ j ∈ Ico i n, ∀ v ∈ R i, ‖T j v‖^2 = ‖T i v‖^2)
    (test : ∀ i < n, ∀ v ∈ R i, ∑ j ∈ Ico i n, ‖T j v‖^2 ≤ 8*‖v‖^2) :
    ∑ i ∈ range n, ‖T i (x i)‖^2 ≤ 81 * ‖g‖^2 := by
  have tail (i : ℕ) (hi : i < n) (v : E) (hv : v ∈ R i) :
      ∑ j ∈ Ico i n, ‖T j v‖^2 = (↑(n-i):ℝ)*‖T i v‖^2 := by
    rw [sum_congr rfl (fun j hj => same i hi j hj v hv),
      sum_const, Nat.card_Ico, nsmul_eq_mul]
  have claim (i : ℕ) (hi : i ≤ n) : ∃ y ∈ R i,
      (∑ j ∈ range i, ‖T j (x j)‖^2) +
        81 * (‖g-y‖^2 + ∑ j ∈ Ico i n, ‖T j y‖^2) ≤ 81 * ‖g‖^2 := by
    induction i with
    | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
    | succ i ih =>
      have lt : i < n := hi
      obtain ⟨y,hy,H⟩ := ih lt.le
      obtain ⟨z,hz,hstep⟩ := nested_step (T i) (R i) g (x i) y (hx i lt) hy
        (projx i lt) (↑(n-i):ℝ) (by exact_mod_cast (show 1 ≤ n-i by omega))
        (fun v hv => (tail i lt v hv).symm.trans_le (test i lt v hv))
      refine ⟨z,nest (Nat.le_succ i) hz,?_⟩
      have tl : ∑ j ∈ Ico (i+1) n, ‖T j z‖^2 = (↑(n-i)-1:ℝ)*‖T i z‖^2 := by
        rw [sum_congr rfl (fun j hj => same i lt j (mem_Ico.mpr
          ⟨by have := (mem_Ico.mp hj).1; omega, (mem_Ico.mp hj).2⟩) z hz),
          sum_const, Nat.card_Ico, nsmul_eq_mul, ← Nat.sub_sub,
          Nat.cast_sub (by omega : 1 ≤ n-i), Nat.cast_one]
      rw [sum_range_succ, tl]
      rw [tail i lt y hy] at H
      linarith only [H,hstep]
  obtain ⟨y,_,H⟩ := claim n le_rfl
  simp only [Ico_self, sum_empty, add_zero] at H
  linarith [sq_nonneg ‖g-y‖]

end Bidisc

namespace Bidisc
open Finset
open scoped InnerProductSpace

theorem geometric_row (q : ℝ) (hq : 0 ≤ q) (hl : q ≤ 1) {n k : ℕ} (hk : k < n) :
    (1-q) * (∑ l ∈ range n, q^(k-l+(l-k))) ≤ 2 := by
  let f (l : ℕ) := q^(k-l+(l-k))
  have L : (∑ l ∈ range (k+1), f l) = ∑ l ∈ range (k+1), q^l := by
    rw [← sum_range_reflect (fun l => q^l) (k+1)]
    apply sum_congr rfl
    intro l h
    have := mem_range.mp h
    unfold f
    congr 1
    omega
  have R : (∑ l ∈ Ico k n, f l) = ∑ l ∈ range (n-k), q^l := by
    rw [sum_Ico_eq_sum_range]
    apply sum_congr rfl
    intro l _
    unfold f
    congr 1
    omega
  have H := sum_le_sum_of_subset_of_nonneg
      (show range k ⊆ range (k+1) from range_mono (Nat.le_succ k))
      (f := f) (by intros; unfold f; positivity)
  change (1-q)*(∑ l ∈ range n, f l) ≤ 2
  rw [← sum_range_add_sum_Ico f hk.le]
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add H le_rfl) (sub_nonneg.mpr hl))
  rw [L, R, mul_add, mul_neg_geom_sum, mul_neg_geom_sum]
  linarith [pow_nonneg hq (k+1), pow_nonneg hq (n-k)]

theorem decay_row {n k d : ℕ} (hn : 0 < n) (hk : k < n) (hd : d ≤ n) :
    ((d:ℝ)+1) * (∑ l ∈ range n, (radius n ^ d)^(k-l+(l-k))) ≤ 8*n := by
  by_cases hd0 : d = 0
  · subst d
    simp
    linarith [Nat.cast_nonneg (α := ℝ) n]
  let q := radius n ^ d
  let M := ∑ l ∈ range n, q^(k-l+(l-k))
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hq : 0 ≤ q := pow_nonneg (radius_pos n).le _
  have hM : 0 ≤ M := by unfold M; positivity
  have he : q = Real.exp (-((d:ℝ)/n)) := by
    unfold q radius
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have gap : (d:ℝ)/n/2 ≤ 1-q := by
    rw [he]
    exact exp_gap _ (by positivity) (div_le_one_of_le₀ (by exact_mod_cast hd) hn'.le)
  have h : (d:ℝ)/n/2 * M ≤ 2 :=
    (mul_le_mul_of_nonneg_right gap hM).trans (geometric_row q hq
      (sub_nonneg.mp (le_trans (by positivity) gap)) hk)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by norm_num),
    div_le_iff₀ hn'] at h
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  change ((d:ℝ)+1)*M ≤ _
  nlinarith only [h, mul_le_mul_of_nonneg_right hd' hM]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (S W : Iso E) {n : ℕ} (hn : 0 < n) (N : ℕ)

/-- Every pair with the same sum of indices has the same low-frequency
quadratic form. -/
theorem equal_forms (hN : 0 < N) (hc : Commute S W) (hz : Separate S W)
    (hw : Separate W S) {i j a b a' b' : ℕ} (hi : i ≤ a) (hj : j ≤ b)
    (hi' : i ≤ a') (hj' : j ≤ b') (diag : a+b = a'+b')
    {x : E} (hx : Low W (N^(j+1)) x) (hy : Low S (N^(i+1)) x) :
    ‖rectangle S W hn N a b x‖^2 = ‖rectangle S W hn N a' b' x‖^2 := by
  apply mul_left_cancel₀ (show (n:ℝ)^2 ≠ 0 by positivity)
  unfold rectangle
  rw [kernel_norm _ _ _ hn, kernel_norm _ _ _ hn]
  congr 1
  apply sum_congr rfl
  intro k hk
  apply sum_congr rfl
  intro l hl
  have H := compress_gram S W hn N hN hc hz hw hi hj hx hy (mem_range.mp hk) (mem_range.mp hl)
  rw [show a-i+(b-j)=a'-i+(b'-j) by omega] at H
  exact H.trans (compress_gram S W hn N hN hc hz hw hi' hj' hx hy
    (mem_range.mp hk) (mem_range.mp hl)).symm

theorem tail_bound (hN : 0 < N) (hc : Commute S W) (hz : Separate S W)
    (hw : Separate W S) {i j a b d : ℕ} (hi : i ≤ a) (hj : j ≤ b)
    (gap : a-i+(b-j)=d) (hd : d ≤ n)
    {x : E} (hx : Low W (N^(j+1)) x) (hy : Low S (N^(i+1)) x) :
    ((d:ℝ)+1) * ‖rectangle S W hn N a b x‖^2 ≤ 8*‖x‖^2 := by
  let Q (k l : ℕ) := ⟪term S W hn N a b k x,term S W hn N a b l x⟫_ℂ
  have hr := (radius_pos n).le
  have H (k : ℕ) (hk : k ∈ range n) :
      ((d:ℝ)+1)*‖∑ l ∈ range n, Q k l‖ ≤ 8*n*‖x‖^2 := by
    calc
      _ ≤ ((d:ℝ)+1)*∑ l ∈ range n, ‖Q k l‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ ((d:ℝ)+1)*∑ l ∈ range n, ((radius n^d)^(k-l+(l-k))*‖x‖^2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply sum_le_sum
        intro l hl
        unfold Q
        rw [compress_gram S W hn N hN hc hz hw hi hj hx hy (mem_range.mp hk) (mem_range.mp hl),
          gap, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply (norm_inner_le_norm _ _).trans
        rw [LinearIsometry.norm_map,LinearIsometry.norm_map,sq]
      _ ≤ _ := by
        rw [← sum_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (decay_row hn (mem_range.mp hk) hd) (sq_nonneg _)
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)^2 by positivity)
  unfold rectangle
  rw [mul_left_comm, kernel_norm _ _ _ hn]
  change ((d:ℝ)+1)*‖∑ k ∈ range n, ∑ l ∈ range n, Q k l‖ ≤ _
  apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity))
  rw [mul_sum]
  apply le_trans (sum_le_sum H)
  rw [sum_const,card_range,nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- For fixed i, j runs from 0 to n-i-1. The input to each kernel
is the orthogonal projection of g onto the indicated low-frequency
subspace. The subspaces can be smaller than the full rectangles. -/
theorem common_index (hN : 0 < N) (hc : Commute S W) (hz : Separate S W)
    (hw : Separate W S) (i : ℕ) (g : E) (R : ℕ → Submodule ℂ E) (nest : Monotone R)
    (low : ∀ j < n-i, ∀ v ∈ R j, Low S (N^(i+1)) v ∧ Low W (N^(j+1)) v)
    (x : ℕ → E) (hx : ∀ j < n-i, x j ∈ R j)
    (hp : ∀ j < n-i, ∀ v ∈ R j, ⟪g-x j,v⟫_ℂ = 0) :
    ∑ j ∈ range (n-i), ‖rectangle S W hn N (n-1-j) j (x j)‖^2 ≤ 81*‖g‖^2 := by
  let T (j : ℕ) := rectangle S W hn N (n-1-j) j
  have same (j : ℕ) (hj : j < n-i) (k : ℕ) (hk : k ∈ Ico j (n-i)) (v : E) (hv : v ∈ R j) :
      ‖T k v‖^2 = ‖T j v‖^2 := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp hk
    obtain ⟨h₁,h₂⟩ := low j hj v hv
    exact equal_forms S W hn N hN hc hz hw (by omega : i ≤ n-1-k) hl
      (by omega : i ≤ n-1-j) le_rfl (by omega) h₂ h₁
  apply nested_embedding (n-i) T R nest g x hx hp same
  intro j hj v hv
  obtain ⟨h₁,h₂⟩ := low j hj v hv
  rw [sum_congr rfl (fun k hk => same j hj k hk v hv),sum_const,Nat.card_Ico,nsmul_eq_mul,
    show n-i-j = n-i-j-1+1 by omega, Nat.cast_succ]
  exact tail_bound S W hn N hN hc hz hw (by omega : i ≤ n-1-j) (le_refl j)
    (by omega : n-1-j-i+(j-j)=n-i-j-1) (by omega) h₂ h₁

end Bidisc

/-! Expansion by mixed finite differences. Indices start at zero. -/
namespace Bidisc
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def stripX (X : ℕ → ℕ → E) (i j : ℕ) := ∑ b ∈ range j, X i b
def stripY (X : ℕ → ℕ → E) (i j : ℕ) := ∑ a ∈ range i, X a j
def box (X : ℕ → ℕ → E) (i j : ℕ) := ∑ a ∈ range i, stripX X a j

theorem grid_cell (p x y z : E) (hz : ⟪p,z⟫_ℂ = 0) :
    ‖p+x+y+z‖^2 - ‖p+y‖^2 - (‖p+x‖^2 - ‖p‖^2) =
    (‖x+z‖^2-‖x‖^2) + (‖y+z‖^2-‖y‖^2) +
      (2 * (⟪x,y⟫_ℂ).re - ‖z‖^2) := by
  simp only [norm_add_sq (𝕜 := ℂ), inner_add_left, hz, map_add, map_zero,
    RCLike.re_to_complex, Complex.add_re, Complex.zero_re]
  ring

theorem mixed_sum (A : ℕ → ℕ → ℝ) (h0 : ∀ i, A i 0 = 0) (h1 : ∀ j, A 0 j = 0)
    (a b : ℕ) :
    (∑ i ∈ range a, ∑ j ∈ range b,
      (A (i+1) (j+1) - A i (j+1) - (A (i+1) j - A i j))) = A a b := by
  have H (i : ℕ) := sum_range_sub (fun j => A (i+1) j - A i j) b
  simp only [h0, sub_zero] at H
  simp_rw [H]
  rw [sum_range_sub (fun i => A i b), h1, sub_zero]

theorem grid_bound (T : E →ₗ[ℂ] E) (X : ℕ → ℕ → E) (a b : ℕ)
    (orth : ∀ i < a, ∀ j < b, ⟪T (box X i j), T (X i j)⟫_ℂ = 0) :
    ‖T (box X a b)‖^2 ≤
      (∑ i ∈ range a, ‖T (stripX X i b)‖^2) +
      (∑ j ∈ range b, ‖T (stripY X a j)‖^2) +
      ∑ i ∈ range a, ∑ j ∈ range b, 2 * ‖⟪T (stripX X i j),T (stripY X i j)⟫_ℂ‖ := by
  let A (i j : ℕ) := ‖T (box X i j)‖^2
  let B (i j : ℕ) := ‖T (stripX X i j)‖^2
  let C (i j : ℕ) := ‖T (stripY X i j)‖^2
  let D (i j : ℕ) := 2 * ‖⟪T (stripX X i j),T (stripY X i j)⟫_ℂ‖
  have bx (i j : ℕ) : box X (i+1) j = box X i j + stripX X i j := sum_range_succ _ _
  have by' (i j : ℕ) : box X i (j+1) = box X i j + stripY X i j := by
    simp only [box,stripX,stripY,sum_range_succ,sum_add_distrib]
  have h (i : ℕ) (hi : i ∈ range a) (j : ℕ) (hj : j ∈ range b) :
      A (i+1) (j+1) - A i (j+1) - (A (i+1) j - A i j) ≤
      (B i (j+1) - B i j) + (C (i+1) j - C i j) + D i j := by
    have H := grid_cell _ (T (stripX X i j)) (T (stripY X i j)) _ (orth i (mem_range.mp hi) j (mem_range.mp hj))
    unfold A B C D
    rw [by', bx, by', show stripY X (i+1) j = stripY X i j + X i j from sum_range_succ _ _,
       show stripX X i (j+1) = stripX X i j + X i j from sum_range_succ _ _]
    simp only [map_add, ← add_assoc]
    rw [H]
    linarith only [Complex.re_le_norm ⟪T (stripX X i j),T (stripY X i j)⟫_ℂ,
      sq_nonneg ‖T (X i j)‖]
  have H := sum_le_sum (s := range a) (fun i hi => sum_le_sum (h i hi))
  rw [mixed_sum A (by simp [A,box,stripX]) (by simp [A,box]) a b] at H
  simp only [sum_add_distrib] at H
  have hb (i : ℕ) := sum_range_sub (B i) b
  have hc (j : ℕ) := sum_range_sub (fun i => C i j) a
  have b0 (i : ℕ) : B i 0 = 0 := by simp [B,stripX]
  have c0 (j : ℕ) : C 0 j = 0 := by simp [C,stripY]
  rw [sum_comm (f := fun i j => C (i+1) j - C i j)] at H
  simp only [hb,hc,b0,c0,sub_zero] at H
  exact H

end Bidisc
namespace Bidisc
open Finset

theorem clip (m n : ℕ) (hm : m ≤ n) (f : ℕ → ℝ) :
    ∑ i ∈ range m, f i = ∑ i ∈ range n, if i < m then f i else 0 := by
  rw [← sum_filter]
  congr 1
  ext i
  simp only [mem_range,mem_filter]
  omega

theorem alongX (n : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ a ∈ range n, ∑ i ∈ range (a+1), f i (n-1-a) =
      ∑ i ∈ range n, ∑ b ∈ range (n-i), f i b := by
  trans ∑ a ∈ range n, ∑ i ∈ range n, if i < a+1 then f i (n-1-a) else 0
  · apply sum_congr rfl
    intro a ha
    exact clip _ _ (mem_range.mp ha) _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_range_reflect _ n, clip _ n (Nat.sub_le n i)]
  apply sum_congr rfl
  intro a ha
  have hh := mem_range.mp ha
  rw [show n-1-(n-1-a)=a by omega]
  split_ifs <;> first | rfl | omega

theorem alongY (n : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ a ∈ range n, ∑ j ∈ range (n-a), f j a =
      ∑ j ∈ range n, ∑ a ∈ range (n-j), f j a := by
  trans ∑ a ∈ range n, ∑ j ∈ range n, if j < n-a then f j a else 0
  · apply sum_congr rfl
    intro a _
    exact clip _ _ (Nat.sub_le n a) _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [clip _ n (Nat.sub_le n j)]
  apply sum_congr rfl
  intro a _
  split_ifs <;> first | rfl | omega

theorem alongBoth (n : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    ∑ a ∈ range n, ∑ i ∈ range (a+1), ∑ j ∈ range (n-a), f a i j =
      ∑ i ∈ range n, ∑ j ∈ range n, ∑ a ∈ Ico i (n-j), f a i j := by
  let G (a i j : ℕ) := if i ≤ a ∧ a < n-j then f a i j else 0
  trans ∑ a ∈ range n, ∑ i ∈ range n, ∑ j ∈ range n, G a i j
  · apply sum_congr rfl
    intro a ha
    rw [clip (a+1) n (mem_range.mp ha)]
    apply sum_congr rfl
    intro i _
    by_cases h : i < a+1
    · rw [if_pos h, clip (n-a) n (Nat.sub_le _ _)]
      apply sum_congr rfl
      intro j _
      unfold G
      split_ifs <;> first | rfl | omega
    · simp [G,h,show ¬i ≤ a by omega]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  unfold G
  rw [← sum_filter]
  congr 1
  ext a
  simp only [mem_filter,mem_range,mem_Ico]
  omega

end Bidisc
namespace Bidisc
open Finset
open scoped InnerProductSpace

/-- Each positive difference k-l occurs at most n times. -/
theorem count_modes (n : ℕ) (g : ℕ → ℝ) (hg : ∀ t, 0 ≤ g t) (f : ℕ → ℕ → ℝ)
    (diag : ∀ k < n, ∀ l < n, k ≤ l → f k l = 0)
    (upper : ∀ k < n, ∀ l < k, f k l = g (k-l-1)) :
    ∑ k ∈ range n, ∑ l ∈ range n, f k l ≤ n * ∑ t ∈ range (n-1), g t := by
  calc
    _ ≤ ∑ _k ∈ range n, ∑ t ∈ range (n-1), g t := by
      apply sum_le_sum
      intro k hk
      have h := mem_range.mp hk
      rw [← sum_range_add_sum_Ico (f k) h.le, sum_eq_zero
        (s := Ico k n) (fun l hl => diag k h l (mem_Ico.mp hl).2 (mem_Ico.mp hl).1),add_zero]
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg
        (range_mono (by omega : k ≤ n-1)) (fun t _ _ => hg t))
      rw [← sum_range_reflect g k]
      apply sum_le_sum
      intro l hl
      rw [upper k h l (mem_range.mp hl),show k-l-1=k-1-l by omega]
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem kernel_pair (A B : Iso E) (n : ℕ) (hn : 0 < n) (x y : E) :
    (n:ℝ)^2 * ‖⟪kernel A B n x,kernel A B n y⟫_ℂ‖ ≤
    ∑ k ∈ range n, ∑ l ∈ range n, ‖⟪atom A B n k x,atom A B n l y⟫_ℂ‖ := by
  unfold kernel
  rw [LinearMap.smul_apply,LinearMap.smul_apply,inner_smul_left,inner_smul_right,
      norm_mul,norm_mul,Complex.norm_conj,norm_inv,Complex.norm_natCast,
      LinearMap.sum_apply,LinearMap.sum_apply,← mul_assoc,← mul_assoc]
  have h : (n:ℝ)^2 * (n:ℝ)⁻¹ * (n:ℝ)⁻¹ = 1 := by field_simp
  rw [h,one_mul,sum_inner]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  rw [inner_sum]
  exact norm_sum_le _ _

variable [CompleteSpace E] (S W : Iso E) {n : ℕ} (hn : 0 < n) (N : ℕ)

noncomputable def moment (i j s : ℕ) (x y : E) :=
  ⟪(product S hn N i ^ s) x,(product W hn N j ^ s) y⟫_ℂ

theorem upper_modes (hN : 0 < N) (hc : Commute S W) (hz : Separate S W)
    (hw : Separate W S) {i j a b : ℕ} (hi : i ≤ a) (hj : j ≤ b)
    {x y : E} (hx : Low W (N^(j+1)) x) (hy : Low S (N^(i+1)) y)
    (h₀ : ∀ s, moment S W hn N a b s y x = 0) :
    ‖⟪rectangle S W hn N a b x,rectangle S W hn N a b y⟫_ℂ‖ ≤
    (∑ t ∈ range (n-1), Real.exp (-((t:ℝ)+1)/n)^(a-i+(b-j)) *
      ‖moment S W hn N i j (t+1) x y‖) / n := by
  let f (k l : ℕ) := ‖⟪term S W hn N a b k x,term S W hn N a b l y⟫_ℂ‖
  let g (t : ℕ) := Real.exp (-((t:ℝ)+1)/n)^(a-i+(b-j)) * ‖moment S W hn N i j (t+1) x y‖
  have H (k : ℕ) (_ : k < n) (l : ℕ) (hl : l < n) (hkl : k ≤ l) : f k l = 0 := by
    unfold f term
    rw [norm_inner_symm, gram_entry (prod_commute S W hn N hc a b) hl hkl,
       show ⟪(product S hn N a ^ (l-k)) y,(product W hn N b ^ (l-k)) x⟫_ℂ = 0 from h₀ _, norm_zero]
  have Hu (k : ℕ) (hk : k < n) (l : ℕ) (hl : l < k) : f k l = g (k-l-1) := by
    unfold f g
    rw [compress_entry S W hn N hN hc hz hw hi hj hx hy hk hl.le, norm_mul,
      norm_pow, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (radius_pos n).le,
      Nat.cast_sub (by omega : 1 ≤ k-l),Nat.cast_one,sub_add_cancel, Nat.sub_add_cancel (by omega : 1 ≤ k-l)]
    unfold term
    have Hexp : (radius n)^((a-i+(b-j))*(k-l)) =
        Real.exp (-(↑(k-l):ℝ)/n)^(a-i+(b-j)) := by
      rw [Nat.mul_comm, pow_mul]
      unfold radius
      rw [← Real.exp_nat_mul]
      congr 2
      ring
    rw [Hexp,gram_entry (prod_commute S W hn N hc i j) hk hl.le]
    rfl
  have HB := (kernel_pair (product S hn N a) (product W hn N b) n hn x y).trans
    (count_modes n g (fun t => by unfold g; positivity) f H Hu)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (n:ℝ)^2 by positivity)
  apply HB.trans
  exact le_of_eq (by unfold g; field_simp)

theorem diagonal_modes (hN : 0 < N) (hc : Commute S W) (hz : Separate S W)
    (hw : Separate W S) {i j : ℕ} {x y : E} (hx : Low W (N^(j+1)) x) (hy : Low S (N^(i+1)) y)
    (h₀ : ∀ a b s, moment S W hn N a b s y x = 0) :
    ∑ a ∈ Ico i (n-j), 2 * ‖⟪rectangle S W hn N a (n-1-a) y,
      rectangle S W hn N a (n-1-a) x⟫_ℂ‖ ≤
    ∑ t ∈ range (n-1), coeff n (t+1) (i+1) (j+1) *
      (2 * ‖moment S W hn N i j (t+1) x y‖) := by
  by_cases h : i+j < n
  · let d := n-1-i-j
    let g (t : ℕ) := Real.exp (-((t:ℝ)+1)/n)^d * ‖moment S W hn N i j (t+1) x y‖
    calc
      _ ≤ ∑ _a ∈ Ico i (n-j), 2 * ((∑ t ∈ range (n-1), g t) / n) := by
        apply sum_le_sum
        intro a ha
        obtain ⟨hl,hu⟩ := mem_Ico.mp ha
        rw [norm_inner_symm]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        have H := upper_modes S W hn N hN hc hz hw hl (by omega : j ≤ n-1-a) hx hy
          (h₀ a (n-1-a))
        rw [show a-i+(n-1-a-j) = d by unfold d; omega] at H
        exact H
      _ = _ := by
        rw [sum_const,Nat.card_Ico,nsmul_eq_mul,show n-j-i=d+1 by unfold d; omega,
          Nat.cast_succ,sum_div,mul_sum,mul_sum]
        apply sum_congr rfl
        intro t _
        unfold coeff g
        rw [if_pos (by omega : i+1+(j+1) ≤ n+1)]
        dsimp only
        rw [show n+1-(i+1+(j+1))=d by unfold d; omega, Nat.cast_succ]
        ring
  · have H : Ico i (n-j) = ∅ := Ico_eq_empty_of_le (by omega)
    simp [H, coeff, show ¬i+1+(j+1) ≤ n+1 by omega]

end Bidisc

/-! Reassembling the square before the Fourier-coordinate identifications. -/
namespace Bidisc
open Finset Filter
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (S W : Iso E) {n : ℕ} (hn : 0 < n) (N : ℕ)

theorem rectangle_swap (hc : Commute S W) (a b : ℕ) :
    rectangle S W hn N a b = rectangle W S hn N b a := by
  unfold rectangle kernel
  congr 1
  rw [← sum_range_reflect _ n]
  apply sum_congr rfl
  intro k hk
  have H := mem_range.mp hk
  unfold atom
  rw [show n-1-(n-1-k)=k by omega, ((prod_commute S W hn N hc a b).pow_pow (n-1-k) k).eq]

/-- Hypotheses for one row of a grid. The estimates on the truncated
kernels are consequences, not fields of this structure. -/
structure RowData (i : ℕ) (g : E) (x : ℕ → E) where
  space : ℕ → Submodule ℂ E
  nested : Monotone space
  low : ∀ j < n-i, ∀ v ∈ space j, Low S (N^(i+1)) v ∧ Low W (N^(j+1)) v
  mem : ∀ j < n-i, x j ∈ space j
  orth : ∀ j < n-i, ∀ v ∈ space j, ⟪g-x j,v⟫_ℂ = 0

noncomputable def gridSquare (X : ℕ → ℕ → E) :=
  ∑ a ∈ range n, ‖rectangle S W hn N a (n-1-a) (box X (a+1) (n-a))‖^2

theorem grid_sum (hN : 0 < N) (hc : Commute S W) (hz : Separate S W) (hw : Separate W S)
    (X : ℕ → ℕ → E) (G H : ℕ → E)
    (rx : ∀ i < n, RowData S W (n := n) N i (G i) (fun b => stripX X i (b+1)))
    (ry : ∀ j < n, RowData W S (n := n) N j (H j) (fun i => stripY X (i+1) j))
    (orth : ∀ a < n, ∀ i ≤ a, ∀ j < n-a,
      ⟪rectangle S W hn N a (n-1-a) (box X i j),rectangle S W hn N a (n-1-a) (X i j)⟫_ℂ = 0)
    (van : ∀ i < n, ∀ j < n, ∀ a b s, moment S W hn N a b s (stripX X i j) (stripY X i j) = 0)
    (lo : ∀ i < n, ∀ j < n,
      Low W (N^(j+1)) (stripY X i j) ∧ Low S (N^(i+1)) (stripX X i j)) :
    gridSquare S W hn N X ≤
      81 * (∑ i ∈ range n, ‖G i‖^2) + 81 * (∑ j ∈ range n, ‖H j‖^2) +
      ∑ i ∈ range n, ∑ j ∈ range n, ∑ t ∈ range (n-1),
        coeff n (t+1) (i+1) (j+1) *
        (2 * ‖moment S W hn N i j (t+1) (stripY X i j) (stripX X i j)‖) := by
  let T (a : ℕ) := rectangle S W hn N a (n-1-a)
  let A (i b : ℕ) := ‖rectangle S W hn N (n-1-b) b (stripX X i (b+1))‖^2
  let B (j a : ℕ) := ‖T a (stripY X (a+1) j)‖^2
  let D (a i j : ℕ) := 2 * ‖⟪T a (stripX X i j),T a (stripY X i j)⟫_ℂ‖
  calc
    _ ≤ ∑ a ∈ range n, ((∑ i ∈ range (a+1), A i (n-1-a)) +
        (∑ j ∈ range (n-a), B j a) + ∑ i ∈ range (a+1), ∑ j ∈ range (n-a), D a i j) := by
      apply sum_le_sum
      intro a ha
      have ha' := mem_range.mp ha
      unfold A
      rw [show n-1-(n-1-a)=a by omega,show n-1-a+1=n-a by omega]
      exact grid_bound (T a) X (a+1) (n-a) (fun i hi => orth a ha' i (Nat.le_of_lt_succ hi))
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, alongX n A, alongY n B, alongBoth]
      apply add_le_add
      · apply add_le_add
        · rw [mul_sum]
          apply sum_le_sum
          intro i hi
          let r := rx i (mem_range.mp hi)
          have h := common_index S W hn N hN hc hz hw i (G i) r.space r.nested r.low
            (fun b => stripX X i (b+1)) r.mem r.orth
          exact h
        · rw [mul_sum]
          apply sum_le_sum
          intro j hj
          let r := ry j (mem_range.mp hj)
          have h := common_index W S hn N hN hc.symm hw hz j (H j) r.space r.nested r.low
            (fun i => stripY X (i+1) j) r.mem r.orth
          simp only [B,T,rectangle_swap S W hn N hc]
          exact h
      · apply sum_le_sum
        intro i hi
        apply sum_le_sum
        intro j hj
        have h := lo i (mem_range.mp hi) j (mem_range.mp hj)
        exact diagonal_modes S W hn N hN hc hz hw h.1 h.2
          (van i (mem_range.mp hi) j (mem_range.mp hj))

end Bidisc

/-! Identification of the mixed products by a coefficient calculation.
No tensor-product completion is needed. -/
namespace Bidisc
open Finset Filter
open scoped InnerProductSpace ComplexConjugate Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (S W : Iso E) (u : E)
def cyclic := (Submodule.span ℂ (Set.range (fun j : ℕ => (S^j) u))).topologicalClosure

theorem cyclic_invariant (T : Iso E) (h : ∀ j : ℕ, T ((S^j) u) ∈ cyclic S u) :
    ∀ x ∈ cyclic S u, T x ∈ cyclic S u := by
  let V := (cyclic S u).comap T.toLinearMap
  have H : cyclic S u ≤ V := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact h j
    · exact (Submodule.isClosed_topologicalClosure _).preimage T.continuous
  exact fun _ hx => H hx

theorem basis_cyclic (j : ℕ) : (S^j) u ∈ cyclic S u :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self j))

variable [CompleteSpace E] {n : ℕ} (hn : 0 < n) (N : ℕ)

theorem cyclic_factor (d : ℕ) : ∀ x ∈ cyclic S u, factor S hn d x ∈ cyclic S u := by
  apply cyclic_invariant
  intro j
  let x := (S^j) u
  have hx : x ∈ pol S u (j+1) :=
    Submodule.subset_span (Set.mem_range.mpr ⟨⟨j,by omega⟩,rfl⟩)
  choose y hy he using (fun L => truncate_factor S u (radius_pos n).le
    (factor_formula S hn d) L (j+1) x hx)
  have lim : Tendsto y atTop (𝓝 (factor S hn d x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have H := (tendsto_pow_atTop_nhds_zero_of_lt_one (radius_pos n).le
      (radius_lt hn)).mul_const ‖x‖
    rw [zero_mul] at H
    exact squeeze_zero (fun _ => norm_nonneg _) (fun i => (norm_sub_rev _ _).trans_le (he i)) H
  apply IsClosed.mem_of_tendsto (Submodule.isClosed_topologicalClosure _) lim
  apply Eventually.of_forall
  intro i
  have h : pol S u (j+1+i*d) ≤ cyclic S u := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact basis_cyclic S u a.val
  exact h (hy i)

theorem cyclic_prod (i : ℕ) : ∀ x ∈ cyclic S u, product S hn N i x ∈ cyclic S u := by
  induction i with
  | zero =>
    apply cyclic_invariant
    intro j
    have H := basis_cyclic S u (j+1)
    rw [pow_succ'] at H
    exact H
  | succ i ih =>
    rw [product]
    exact fun x hx => cyclic_factor S u hn _ _ (ih x hx)

omit [CompleteSpace E] in
theorem coordinate (hc : Commute S W) (hw : ∀ x, ⟪u,W x⟫_ℂ = 0)
    (hz : Separate W S) (unit : ‖u‖ = 1) (b c : ℕ) (x y : E)
    (hx : Low W 1 x) (hy : y ∈ cyclic W u) :
    ⟪(W^b) x,(S^c) y⟫_ℂ = ⟪x,(S^c) u⟫_ℂ * ⟪(W^b) u,y⟫_ℂ := by
  let V : Set E := {v | ⟪(W^b) x,(S^c) v⟫_ℂ = ⟪x,(S^c) u⟫_ℂ * ⟪(W^b) u,v⟫_ℂ}
  have closed : IsClosed V := isClosed_eq (continuous_const.inner (S^c).continuous)
    (continuous_const.mul (continuous_const.inner continuous_id))
  apply (closure_minimal _ closed : closure (↑(Submodule.span ℂ
    (Set.range (fun j : ℕ => (W^j) u))) : Set E) ⊆ V) hy
  intro z h
  change ⟪(W^b) x,(S^c) z⟫_ℂ = ⟪x,(S^c) u⟫_ℂ * ⟪(W^b) u,z⟫_ℂ
  induction h using Submodule.span_induction with
  | zero => simp
  | add v w _ _ hv hw' => rw [map_add,inner_add_right,hv,hw',inner_add_right,mul_add]
  | smul a v _ hv => rw [map_smul,inner_smul_right,hv,inner_smul_right]; ring
  | mem z h =>
    obtain ⟨j,rfl⟩ := h
    change ⟪(W^b) x,(S^c) ((W^j) u)⟫_ℂ = _
    rw [show (S^c) ((W^j) u) = (W^j) ((S^c) u) from DFunLike.congr_fun (hc.pow_pow c j).eq u]
    have hu : Low W 1 u := by unfold Low; rw [pow_one]; exact hw
    have hsc := low_power W S hz 1 c hu
    have H (v w : E) (hv : Low W 1 v) {a d : ℕ} (had : a < d) :
        ⟪(W^a) v,(W^d) w⟫_ℂ = 0 := by
      apply below W v _ had
      rw [show W = W^1 from (pow_one W).symm]
      exact hv
    rcases lt_trichotomy b j with h|h|h
    · rw [H _ _ hx h,H _ _ hu h,mul_zero]
    · subst j
      rw [LinearIsometry.inner_map_map,LinearIsometry.inner_map_map,
        inner_self_eq_norm_sq_to_K,unit]
      simp
    · rw [inner_eq_zero_symm.mp (H _ x hsc h),inner_eq_zero_symm.mp (H u u hu h),mul_zero]

end Bidisc

namespace Bidisc
open Finset
open scoped InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (S W : Iso E) (u : E)
structure Axes : Prop where
  commute : Commute S W
  left : Separate S W
  right : Separate W S
  unit : ‖u‖ = 1
  wu : ∀ x, ⟪u,S x⟫_ℂ = 0
  wv : ∀ x, ⟪u,W x⟫_ℂ = 0

def cutoff (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => N^(i+1)

def band (N i : ℕ) := Ico (cutoff N i) (cutoff N (i+1))
def plane (a b : ℕ) := (S^a) ((W^b) u)
def poly (I J : Finset ℕ) (f : ℕ → ℕ → ℂ) :=
  ∑ a ∈ I, ∑ b ∈ J, f a b • plane S W u a b
def tile (N : ℕ) (f : ℕ → ℕ → ℂ) (i j : ℕ) := poly S W u (band N i) (band N j) f

theorem swap_axes (h : Axes S W u) : Axes W S u :=
  ⟨h.commute.symm,h.right,h.left,h.unit,h.wv,h.wu⟩

theorem cut_mono {N : ℕ} (hN : 0 < N) : Monotone (cutoff N) := by
  apply monotone_nat_of_le_succ
  rintro (_|k)
  · exact Nat.zero_le _
  · exact Nat.pow_le_pow_right hN (Nat.le_succ (k+1))

theorem band_sum {N : ℕ} (hN : 0 < N) (i : ℕ) {G : Type*} [AddCommGroup G] (f : ℕ → G) :
    ∑ j ∈ range i, ∑ a ∈ band N j, f a = ∑ a ∈ range (cutoff N i), f a := by
  have H (j : ℕ) := sum_Ico_eq_sub f (cut_mono hN (Nat.le_succ j))
  unfold band
  simp_rw [H]
  rw [sum_range_sub (fun k => ∑ a ∈ range (cutoff N k), f a)]
  simp [cutoff]

theorem plane_swap (h : Axes S W u) (a b : ℕ) : plane S W u a b = plane W S u b a :=
  DFunLike.congr_fun (h.commute.pow_pow a b).eq u

theorem poly_swap (h : Axes S W u) (I J : Finset ℕ) (f : ℕ → ℕ → ℂ) :
    poly S W u I J f = poly W S u J I (transpose f) := by
  unfold poly transpose
  simp_rw [plane_swap S W u h]
  exact sum_comm

theorem stripX_eq (N : ℕ) (hN : 0 < N) (f : ℕ → ℕ → ℂ) (i j : ℕ) :
    stripX (tile S W u N f) i j = poly S W u (band N i) (range (cutoff N j)) f := by
  unfold stripX tile poly
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  exact band_sum hN j _

theorem stripY_eq (N : ℕ) (hN : 0 < N) (f : ℕ → ℕ → ℂ) (i j : ℕ) :
    stripY (tile S W u N f) i j = poly S W u (range (cutoff N i)) (band N j) f :=
  band_sum hN i (fun a => ∑ b ∈ band N j, f a b • plane S W u a b)

theorem box_eq (N : ℕ) (hN : 0 < N) (f : ℕ → ℕ → ℂ) (i j : ℕ) :
    box (tile S W u N f) i j =
      poly S W u (range (cutoff N i)) (range (cutoff N j)) f := by
  unfold box
  simp_rw [stripX_eq S W u N hN]
  exact band_sum hN i (fun a => ∑ b ∈ range (cutoff N j), f a b • plane S W u a b)

theorem plane_low (h : Axes S W u) (a b m : ℕ) (ha : a < m) :
    Low S m (plane S W u a b) := by
  rw [plane_swap S W u h]
  exact low_power S W h.left m b (below S u h.wu ha)

theorem plane_ortho (h : Axes S W u) :
    Orthonormal ℂ (fun p : ℕ × ℕ => plane S W u p.1 p.2) := by
  constructor
  · intro p
    simp [plane,h.unit]
  · rintro ⟨a,b⟩ ⟨c,d⟩ hne
    change ⟪plane S W u a b,plane S W u c d⟫_ℂ = 0
    rcases lt_trichotomy a c with h'|h'|h'
    · exact plane_low S W u h a b c h' ((W^d) u)
    · subst c
      unfold plane
      rw [LinearIsometry.inner_map_map]
      exact (powers_ortho W u h.unit h.wv).inner_eq_zero (show b ≠ d by intro e; exact hne (by rw [e]))
    · exact inner_eq_zero_symm.mp (plane_low S W u h c d a h' ((W^b) u))

theorem poly_norm (h : Axes S W u) (I J : Finset ℕ) (f : ℕ → ℕ → ℂ) :
    ‖poly S W u I J f‖^2 = ∑ a ∈ I, ∑ b ∈ J, ‖f a b‖^2 := by
  let c (p : ℕ × ℕ) := f p.1 p.2
  have H := (plane_ortho S W u h).inner_sum c c (I ×ˢ J)
  apply Complex.ofReal_injective
  erw [Complex.ofReal_pow, ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (poly S W u I J f)]
  simp only [sum_product] at H
  refine H.trans ?_
  simp only [Complex.ofReal_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

end Bidisc
namespace Bidisc
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (S W : Iso E) (u : E)
def rectSpace (I J : Finset ℕ) := Submodule.span ℂ
  ((fun p : ℕ × ℕ => plane S W u p.1 p.2) '' (↑(I ×ˢ J) : Set (ℕ × ℕ)))

theorem poly_mem (I J : Finset ℕ) (f : ℕ → ℕ → ℂ) :
    poly S W u I J f ∈ rectSpace S W u I J := by
  apply Submodule.sum_mem
  intro i hi
  apply Submodule.sum_mem
  intro j hj
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩

theorem poly_coeff (h : Axes S W u) {I J : Finset ℕ} (f : ℕ → ℕ → ℂ)
    {a b : ℕ} (ha : a ∈ I) (hb : b ∈ J) :
    ⟪plane S W u a b,poly S W u I J f⟫_ℂ = f a b := by
  unfold poly
  rw [inner_sum, sum_eq_single_of_mem a ha]
  · rw [inner_sum, sum_eq_single_of_mem b hb]
    · rw [inner_smul_right, inner_self_eq_norm_sq_to_K,
        (plane_ortho S W u h).norm_eq_one (a,b)]
      simp
    · intro j _ hj
      rw [inner_smul_right, (plane_ortho S W u h).inner_eq_zero
        (show (a,b) ≠ (a,j) by simp [Ne.symm hj]),mul_zero]
  · intro i _ hi
    rw [inner_sum]
    apply sum_eq_zero
    intro j _
    rw [inner_smul_right, (plane_ortho S W u h).inner_eq_zero
      (show (a,b) ≠ (i,j) by simp [Ne.symm hi]),mul_zero]

theorem rect_low (h : Axes S W u) {I J : Finset ℕ} {a b : ℕ}
    (hi : ∀ i ∈ I, i < a) (hj : ∀ j ∈ J, j < b)
    {v : E} (hv : v ∈ rectSpace S W u I J) : Low S a v ∧ Low W b v := by
  unfold rectSpace at hv
  induction hv using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := hz
    obtain ⟨hi',hj'⟩ := mem_product.mp hij
    exact ⟨plane_low S W u h i j a (hi _ hi'), by
      change Low W b (plane S W u i j)
      rw [plane_swap S W u h]
      exact plane_low W S u (swap_axes S W u h) j i b (hj _ hj')⟩
  | zero => exact ⟨fun _ => inner_zero_left _,fun _ => inner_zero_left _⟩
  | add v w _ _ hv hw =>
    constructor <;> intro t
    · rw [inner_add_left,hv.1,hw.1,add_zero]
    · rw [inner_add_left,hv.2,hw.2,add_zero]
  | smul c v _ hv =>
    constructor <;> intro t
    · rw [inner_smul_left,hv.1,mul_zero]
    · rw [inner_smul_left,hv.2,mul_zero]

def fullRow (N n : ℕ) (f : ℕ → ℕ → ℂ) (i : ℕ) :=
  poly S W u (band N i) (range (N^n)) f

theorem fullRow_mass (h : Axes S W u) {N n : ℕ} (hN : 0 < N) (hn : 0 < n)
    (f : ℕ → ℕ → ℂ) :
    ∑ i ∈ range n, ‖fullRow S W u N n f i‖^2 = mass (N^n) f := by
  simp only [fullRow,poly_norm S W u h]
  rw [band_sum hN n (fun a => ∑ b ∈ range (N^n), ‖f a b‖^2)]
  have he : cutoff N n = N^n := by cases n with
    | zero => omega
    | succ k => rfl
  rw [he]; rfl

noncomputable def polyRow (h : Axes S W u) {N n : ℕ} (hN : 0 < N)
    (f : ℕ → ℕ → ℂ) (i : ℕ) : RowData S W (n := n) N i (fullRow S W u N n f i)
      (fun j => poly S W u (band N i) (range (N^(j+1))) f) where
  space j := rectSpace S W u (band N i) (range (N^(j+1)))
  nested := by
    intro j k hj
    apply Submodule.span_mono
    apply Set.image_mono
    intro p hp
    have H := mem_product.mp hp
    exact mem_product.mpr ⟨H.1,range_mono (Nat.pow_le_pow_right hN (Nat.succ_le_succ hj)) H.2⟩
  low := fun _ _ _ hv => rect_low S W u h (fun _ ha => (mem_Ico.mp ha).2)
    (fun _ hb => mem_range.mp hb) hv
  mem := fun _ _ => poly_mem S W u _ _ f
  orth := by
    intro j hj v hv
    unfold rectSpace at hv
    induction hv using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨⟨a,b⟩,hab,rfl⟩ := hz
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      apply inner_eq_zero_symm.mp
      unfold fullRow
      change ⟪plane S W u a b,_⟫_ℂ = 0
      rw [inner_sub_right,poly_coeff S W u h f ha
        (range_mono (Nat.pow_le_pow_right hN (by omega : j+1 ≤ n)) hb),
        poly_coeff S W u h f ha hb,sub_self]
    | zero => simp
    | add z w _ _ hz hw => rw [inner_add_right,hz,hw,add_zero]
    | smul c z _ hz => rw [inner_smul_right,hz,mul_zero]

end Bidisc
namespace Bidisc
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (S W : Iso E) (u : E)
theorem poly_high (m : ℕ) {I : Finset ℕ} (hi : ∀ a ∈ I, m ≤ a)
    (J : Finset ℕ) (f : ℕ → ℕ → ℂ) : ∃ v, poly S W u I J f = (S^m) v := by
  refine ⟨∑ a ∈ I, ∑ b ∈ J, f a b • (S^(a-m)) ((W^b) u),?_⟩
  rw [map_sum]
  apply sum_congr rfl
  intro a ha
  rw [map_sum]
  apply sum_congr rfl
  intro b _
  rw [map_smul]
  have H := Nat.add_sub_of_le (hi a ha)
  have he : (S^m) ((S^(a-m)) ((W^b) u)) = plane S W u a b := by
    change (S^m * S^(a-m)) ((W^b) u) = _
    rw [← pow_add,H]
    rfl
  rw [he]

variable [CompleteSpace E] {n : ℕ} (hn : 0 < n) (N : ℕ)
theorem zero_moment (h : Axes S W u) {m : ℕ} (a b s : ℕ)
    {x y : E} (hx : ∃ v, x = (S^m) v) (hy : Low S m y) :
    moment S W hn N a b s x y = 0 := by
  obtain ⟨v,rfl⟩ := hx
  have H := low_power S _ (low_product S W hn N h.left b) m s hy
  unfold moment
  apply inner_eq_zero_symm.mp
  rw [show (product S hn N a ^ s) ((S^m) v) = (S^m) ((product S hn N a ^ s) v)
    from DFunLike.congr_fun ((product_commutes S hn N a).symm.pow_pow s m).eq v]
  exact H _

theorem zero_kernel (h : Axes S W u) (a b m l : ℕ)
    {x y : E} (hx : ∃ v, x = (S^m) v) (hy : Low S m y)
    (hx' : ∃ v, x = (W^l) v) (hy' : Low W l y) :
    ⟪rectangle S W hn N a b y,rectangle S W hn N a b x⟫_ℂ = 0 := by
  unfold rectangle kernel
  rw [LinearMap.smul_apply,LinearMap.smul_apply,inner_smul_left,inner_smul_right,
    LinearMap.sum_apply, LinearMap.sum_apply, sum_inner]
  suffices H : (∑ k ∈ range n, ⟪term S W hn N a b k y,
      ∑ j ∈ range n, term S W hn N a b j x⟫_ℂ) = 0 by
    change _ * (_ * (∑ k ∈ range n, ⟪term S W hn N a b k y,
      ∑ j ∈ range n, term S W hn N a b j x⟫_ℂ)) = 0
    rw [H,mul_zero,mul_zero]
  apply sum_eq_zero
  intro k hk
  rw [inner_sum]
  apply sum_eq_zero
  intro j hj
  unfold term
  rcases le_total k j with hkj|hkj
  · apply inner_eq_zero_symm.mp
    rw [gram_entry (prod_commute S W hn N h.commute a b) (mem_range.mp hj) hkj]
    exact zero_moment S W u hn N h a b (j-k) hx hy
  · rw [gram_entry (prod_commute S W hn N h.commute a b) (mem_range.mp hk) hkj]
    exact inner_eq_zero_symm.mp (zero_moment W S u hn N (swap_axes S W u h) b a (k-j) hx' hy')

theorem tiled_grid (h : Axes S W u) (hN : 0 < N) (f : ℕ → ℕ → ℂ) :
    gridSquare S W hn N (tile S W u N f) ≤ 162 * mass (N^n) f +
      ∑ i ∈ range n, ∑ j ∈ range n, ∑ t ∈ range (n-1),
        coeff n (t+1) (i+1) (j+1) *
        (2 * ‖moment S W hn N i j (t+1) (stripY (tile S W u N f) i j)
          (stripX (tile S W u N f) i j)‖) := by
  have hs := swap_axes S W u h
  have H := grid_sum S W hn N hN h.commute h.left h.right (tile S W u N f)
    (fullRow S W u N n f) (fullRow W S u N n (transpose f))
  have rx (i : ℕ) (_ : i < n) : RowData S W (n := n) N i (fullRow S W u N n f i)
      (fun j => stripX (tile S W u N f) i (j+1)) := by
    simp only [stripX_eq S W u N hN,cutoff]
    exact polyRow S W u h hN f i
  have ry (j : ℕ) (_ : j < n) : RowData W S (n := n) N j (fullRow W S u N n (transpose f) j)
      (fun i => stripY (tile S W u N f) (i+1) j) := by
    simp only [stripY_eq S W u N hN,poly_swap S W u h,cutoff]
    exact polyRow W S u hs hN (transpose f) j
  specialize H rx ry
  rw [fullRow_mass S W u h hN hn,fullRow_mass W S u hs hN hn,
    show mass (N^n) (transpose f) = mass (N^n) f from sum_comm,← add_mul,
    show (81:ℝ)+81=162 by norm_num] at H
  apply H
  · intro a _ i _ j _
    rw [box_eq S W u N hN]
    have hl := rect_low S W u h (fun i hi => mem_range.mp hi) (fun j hj => mem_range.mp hj)
      (poly_mem S W u (range (cutoff N i)) (range (cutoff N j)) f)
    unfold tile
    apply zero_kernel S W u hn N h a (n-1-a) _ _ _ hl.1 _ hl.2
    · exact poly_high S W u _ (fun _ ha => (mem_Ico.mp ha).1) _ _
    · rw [poly_swap S W u h]
      exact poly_high W S u _ (fun _ ha => (mem_Ico.mp ha).1) _ _
  · intro i _ j _ a b s
    rw [stripX_eq S W u N hN,stripY_eq S W u N hN]
    apply zero_moment S W u hn N h a b s (m := cutoff N i)
    · exact poly_high S W u _ (fun _ ha => (mem_Ico.mp ha).1) _ _
    · exact (rect_low S W u h (fun _ hi => mem_range.mp hi)
        (fun _ hj => (mem_Ico.mp hj).2) (poly_mem S W u _ _ _)).1
  · intro i _ j _
    rw [stripX_eq S W u N hN,stripY_eq S W u N hN]
    exact ⟨(rect_low S W u h (fun _ hi => mem_range.mp hi) (fun _ hj => (mem_Ico.mp hj).2)
      (poly_mem S W u _ _ _)).2, (rect_low S W u h (fun _ hi => (mem_Ico.mp hi).2)
      (fun _ hj => mem_range.mp hj) (poly_mem S W u _ _ _)).1⟩

end Bidisc
namespace Bidisc
open Finset
open scoped InnerProductSpace ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (S W : Iso E) (u : E)
    [CompleteSpace E] {n : ℕ} (hn : 0 < n) (N : ℕ)

theorem slice_cyclic (i s b : ℕ) (f : ℕ → ℕ → ℂ) :
    (product S hn N (i-1) ^ s) (slice S u N i f b) ∈ cyclic S u := by
  induction s with
  | zero =>
    rw [pow_zero]
    change slice S u N i f b ∈ cyclic S u
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (basis_cyclic S u j))
  | succ s ih =>
    rw [pow_succ']
    exact cyclic_prod S u hn N _ _ ih

theorem slice_side (h : Axes S W u) (i s b : ℕ) (f : ℕ → ℕ → ℂ) :
    Low W 1 ((product S hn N (i-1) ^ s) (slice S u N i f b)) := by
  apply low_power W _ (low_product W S hn N h.right _) _ _
  intro y
  rw [slice, sum_inner]
  apply sum_eq_zero
  intro j _
  have H : Low W 1 u := by unfold Low; rw [pow_one]; exact h.wv
  rw [inner_smul_left, low_power W S h.right 1 j H, mul_zero]

omit [CompleteSpace E] in
theorem slice_poly (i : ℕ) (J : Finset ℕ) (f : ℕ → ℕ → ℂ) :
    poly S W u J (block N i) f = ∑ a ∈ J, (S^a) (slice W u N i (transpose f) a) := by
  unfold poly slice plane transpose
  simp only [map_sum,map_smul]

theorem mixed_identity (h : Axes S W u) (f : ℕ → ℕ → ℂ) (i j s : ℕ) :
    moment S W hn N (i-1) (j-1) s
      (poly S W u (range (N^(i-2))) (block N j) f)
      (poly S W u (block N i) (range (N^(j-2))) f)
    = pairing S W u hn N s f i j := by
  rw [poly_swap S W u h (block N i)]
  unfold moment pairing poly
  rw [map_sum,map_sum,inner_sum]
  apply sum_congr rfl
  intro b _
  rw [sum_inner]
  apply sum_congr rfl
  intro a _
  let A := product S hn N (i-1)
  let B := product W hn N (j-1)
  unfold entry slice transpose
  simp only [map_sum,map_smul,inner_sum,sum_inner,inner_smul_left,inner_smul_right,
    map_mul, inner_conj_symm, mul_sum, sum_mul]
  change (∑ c ∈ block N i, ∑ d ∈ block N j, _) = _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro d _
  have hx : Low W 1 ((A^s) ((S^a) u)) := by
    have H : Low W 1 u := by unfold Low; rw [pow_one]; exact h.wv
    exact low_power W A (low_product W S hn N h.right _) 1 s (low_power W S h.right 1 a H)
  have hy : (B^s) ((W^b) u) ∈ cyclic W u := by
    clear hx
    induction s with
    | zero => exact basis_cyclic W u b
    | succ k ih => rw [pow_succ']; exact cyclic_prod W u hn N _ _ ih
  have eq1 : (A^s) (plane S W u a d) = (W^d) ((A^s) ((S^a) u)) := by
    rw [plane_swap S W u h]
    exact DFunLike.congr_fun ((prod_commute_right S W hn N h.commute (i-1)).pow_pow s d).eq _
  have eq2 : (B^s) (plane W S u b c) = (S^c) ((B^s) ((W^b) u)) := by
    rw [plane_swap W S u (swap_axes S W u h)]
    exact DFunLike.congr_fun ((prod_commute_right W S hn N h.commute.symm (j-1)).pow_pow s c).eq _
  rw [eq1,eq2,coordinate S W u h.commute h.wv h.right h.unit d c _ _ hx hy,
    power_eval A s, power_eval B s]
  unfold A B
  ring

end Bidisc
namespace Bidisc
open Finset
open scoped Classical
abbrev Colour := Fin 2 × Fin 2
noncomputable def indexOfBand (N a : ℕ) :=
  if h : ∃ i, a ∈ band N i then Classical.choose h else 0
noncomputable def colour (N a b : ℕ) : Colour :=
  (⟨indexOfBand N a % 2, Nat.mod_lt _ (by decide)⟩,
   ⟨indexOfBand N b % 2, Nat.mod_lt _ (by decide)⟩)
noncomputable def mask (N : ℕ) (p : Colour) (f : ℕ → ℕ → ℂ) (a b : ℕ) :=
  if colour N a b = p then f a b else 0

theorem band_index {N a i : ℕ} (hN : 0 < N) (ha : a ∈ band N i) : indexOfBand N a = i := by
  have H : ∃ j, a ∈ band N j := ⟨i,ha⟩
  rw [indexOfBand,dif_pos H]
  have h := mem_Ico.mp (Classical.choose_spec H)
  have g := mem_Ico.mp ha
  rcases lt_trichotomy (Classical.choose H) i with hi|hi|hi
  · exact False.elim ((not_lt_of_ge ((cut_mono hN hi).trans g.1)) h.2)
  · exact hi
  · exact False.elim ((not_lt_of_ge ((cut_mono hN hi).trans h.1)) g.2)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (S W : Iso E) (u : E)
    {N : ℕ}
theorem tile_zero (hN : 0 < N) (p : Colour) (f : ℕ → ℕ → ℂ) (i j : ℕ)
    (bad : i % 2 ≠ p.1.val ∨ j % 2 ≠ p.2.val) :
    tile S W u N (mask N p f) i j = 0 := by
  unfold tile poly
  apply sum_eq_zero
  intro a ha
  apply sum_eq_zero
  intro b hb
  have ne : colour N a b ≠ p := by
    intro e
    have e₁ := congrArg (fun q : Colour => q.1.val) e
    have e₂ := congrArg (fun q : Colour => q.2.val) e
    simp only [colour,band_index hN ha,band_index hN hb] at e₁ e₂
    exact bad.elim (fun h => h e₁) (fun h => h e₂)
  simp [mask,ne]

theorem cut_pos (N : ℕ) {i : ℕ} (hi : 0 < i) : cutoff N i = N^i := by
  cases i with
  | zero => omega
  | succ i => rfl

variable [CompleteSpace E] {n : ℕ} (hn : 0 < n)
theorem parity_moment (h : Axes S W u) (hN : 0 < N) (p : Colour) (f : ℕ → ℕ → ℂ)
    (i j s : ℕ) :
    let X := tile S W u N (mask N p f)
    2 * ‖moment S W hn N i j s (stripY X i j) (stripX X i j)‖ ≤
    if 2 ≤ i ∧ 2 ≤ j then 2 * ‖pairing S W u hn N s (mask N p f) (i+1) (j+1)‖ else 0 := by
  intro X
  have Z := tile_zero S W u hN p f
  by_cases hi : i % 2 = p.1.val
  case neg =>
    have e : stripX X i j = 0 := sum_eq_zero fun b _ => Z i b (Or.inl hi)
    simp only [e,moment,map_zero,inner_zero_right,norm_zero,mul_zero]
    split <;> positivity
  by_cases hj : j % 2 = p.2.val
  case neg =>
    have e : stripY X i j = 0 := sum_eq_zero fun a _ => Z a j (Or.inr hj)
    simp only [e,moment,map_zero,inner_zero_left,norm_zero,mul_zero]
    split <;> positivity
  have ex : stripX X i j = stripX X i (j-1) := by
    cases j with
    | zero => rfl
    | succ k =>
      rw [stripX,sum_range_succ,show X i k = 0 from Z i k (Or.inr (by omega)),add_zero]
      rfl
  have ey : stripY X i j = stripY X (i-1) j := by
    cases i with
    | zero => rfl
    | succ k =>
      rw [stripY,sum_range_succ,show X k j = 0 from Z k j (Or.inl (by omega)),add_zero]
      rfl
  rw [ex,ey]
  split
  next good =>
    have e := mixed_identity S W u hn N h (mask N p f) (i+1) (j+1) s
    simp only [Nat.add_sub_cancel,show i+1-2=i-1 by omega,show j+1-2=j-1 by omega] at e
    unfold X
    rw [stripY_eq S W u N hN,stripX_eq S W u N hN,cut_pos N (i := i-1) (by omega),
      cut_pos N (i := j-1) (by omega), ← e]
    simp only [band,cut_pos N (i := i) (by omega),cut_pos N (i := j) (by omega),
      cut_pos N (i := i+1) (by omega),cut_pos N (i := j+1) (by omega),block,Nat.add_sub_cancel,le_refl]
  next bad =>
    rcases show i-1 = 0 ∨ j-1 = 0 by omega with hi'|hj'
    · simp [hi',stripY,moment]
    · simp [hj',stripX,moment]
end Bidisc
namespace Bidisc
open Finset Filter

theorem shift_rows (n : ℕ) (g : ℕ → ℝ) :
    (∑ i ∈ rows n, g i) = ∑ i ∈ range n, if 2 ≤ i then g (i+1) else 0 := by
  rw [← sum_filter]
  refine sum_bij' (fun i _ => i-1) (fun i _ => i+1) ?_ ?_ ?_ ?_ ?_
  all_goals simp only [mem_filter,mem_range,rows,mem_Ico]; intros
  all_goals first | omega | congr 1; omega

theorem sum_rows (n : ℕ) (G : ℕ → ℕ → ℕ → ℝ) :
    (∑ t ∈ range (n-1), ∑ i ∈ rows n, ∑ j ∈ rows n, G i j t) =
    ∑ i ∈ range n, ∑ j ∈ range n, ∑ t ∈ range (n-1),
      if 2 ≤ i ∧ 2 ≤ j then G (i+1) (j+1) t else 0 := by
  rw [sum_comm,shift_rows]
  apply sum_congr rfl
  intro i _
  conv_rhs => rw [sum_comm]
  by_cases hi : 2 ≤ i
  · simp only [hi,if_true,true_and]
    apply sum_congr rfl
    intro t _
    rw [shift_rows]
  · simp [hi]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (S W : Iso E) (u : E)
    [CompleteSpace E] {n : ℕ} (hn : 0 < n)

theorem one_colour (h : Axes S W u) :
    ∀ᶠ N : ℕ in atTop, ∀ (p : Colour) (f : ℕ → ℕ → ℂ),
    gridSquare S W hn N (tile S W u N (mask N p f)) ≤ 690 * mass (N^n) (mask N p f) := by
  filter_upwards [opposite_bound S W u hn h.unit h.wu h.wv, eventually_gt_atTop 0] with N H hN
  intro p f
  let g := mask N p f
  apply (tiled_grid S W u hn N h hN g).trans
  refine le_trans (b := 162 * mass (N^n) g + opposite S W u hn N g) (add_le_add le_rfl ?_) ?_
  · unfold opposite
    rw [sum_rows n (fun i j t => coeff n (t+1) i j * (2 * ‖pairing S W u hn N (t+1) g i j‖))]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    apply sum_le_sum
    intro t _
    have hc : 0 ≤ coeff n (t+1) (i+1) (j+1) := by
      unfold coeff
      split
      · dsimp; positivity
      · exact le_rfl
    have B := mul_le_mul_of_nonneg_left (parity_moment S W u hn h hN p f i j (t+1)) hc
    rw [mul_ite,mul_zero] at B
    exact B
  · change _ ≤ 690 * mass (N^n) g
    linarith only [H g]

end Bidisc
namespace Bidisc
open Finset Filter

theorem mask_mass (N m : ℕ) (f : ℕ → ℕ → ℂ) :
    ∑ p : Colour, mass m (mask N p f) = mass m f := by
  unfold mass
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_eq_single (colour N a b)]
  · simp [mask]
  · intro p _ hp
    simp [mask,Ne.symm hp]
  · simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (S W : Iso E) (u : E)
theorem mask_poly (N : ℕ) (I J : Finset ℕ) (f : ℕ → ℕ → ℂ) :
    ∑ p : Colour, poly S W u I J (mask N p f) = poly S W u I J f := by
  unfold poly
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_eq_single (colour N a b)]
  · simp [mask]
  · intro p _ hp
    simp [mask,Ne.symm hp]
  · simp

omit [InnerProductSpace ℂ E] in
theorem four_terms (v : Colour → E) :
    ‖∑ p, v p‖^2 ≤ 4 * ∑ p, ‖v p‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  have H := sum_mul_sq_le_sq_mul_sq univ (fun _ : Colour => (1:ℝ)) (fun p => ‖v p‖)
  simpa [Colour,show (2:ℝ)*2 = 4 by norm_num] using H

variable [CompleteSpace E] {n : ℕ} (hn : 0 < n)
theorem projected_square (h : Axes S W u) :
    ∀ᶠ N : ℕ in atTop, ∀ f : ℕ → ℕ → ℂ,
    (∑ a ∈ range n, ‖rectangle S W hn N a (n-1-a)
      (poly S W u (range (N^(a+1))) (range (N^(n-a))) f)‖^2) ≤ 2760 * mass (N^n) f := by
  filter_upwards [one_colour S W u hn h,eventually_gt_atTop 0] with N H hN
  intro f
  calc
    _ ≤ 4 * ∑ p : Colour, gridSquare S W hn N (tile S W u N (mask N p f)) := by
      unfold gridSquare
      rw [sum_comm (s := (univ : Finset Colour)),mul_sum]
      apply sum_le_sum
      intro a ha
      have ha' := mem_range.mp ha
      simp only [box_eq S W u N hN,cut_pos N (i := n-a) (by omega),
        cut_pos N (i := a+1) (by omega)]
      conv_lhs => rw [← mask_poly S W u N _ _ f,map_sum]
      exact four_terms _
    _ ≤ 4 * ∑ p : Colour, 690 * mass (N^n) (mask N p f) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => H p f) (by norm_num)
    _ = _ := by rw [← mul_sum,mask_mass,← mul_assoc]; norm_num
end Bidisc
namespace Bidisc
open Finset
noncomputable def decay (N i u : ℕ) := Real.exp (-((u:ℝ)/(N:ℝ)^i))
noncomputable def cutMultiplier (N i u : ℕ) : ℝ := if u < N^i then 1 else 0

theorem decay_unit (N i u : ℕ) : decay N i u ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩
theorem step_unit (N i u : ℕ) : cutMultiplier N i u ∈ Set.Icc (0:ℝ) 1 := by
  unfold cutMultiplier
  split <;> simp

theorem error_step {N : ℕ} (hN : 0 < N) (u i : ℕ) :
    |decay N (i+1) u - cutMultiplier N (i+1) u| ≤
      (N:ℝ)⁻¹ + (cutMultiplier N (i+2) u - cutMultiplier N i u) := by
  have H := decay_unit N (i+1) u
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hi : N^i ≤ N^(i+1) := Nat.pow_le_pow_right hN (by omega)
  have hj : N^(i+1) ≤ N^(i+2) := Nat.pow_le_pow_right hN (by omega)
  by_cases hu : u < N^i
  · rw [cutMultiplier,if_pos (hu.trans_le hi),cutMultiplier,if_pos (hu.trans_le (hi.trans hj)),cutMultiplier,
        if_pos hu,sub_self,add_zero,abs_of_nonpos (sub_nonpos.mpr H.2)]
    have hu' : (u:ℝ) ≤ (N:ℝ)^i := by exact_mod_cast hu.le
    have hr : (u:ℝ)/(N:ℝ)^(i+1) ≤ (N:ℝ)⁻¹ := by
      rw [div_le_iff₀ (by positivity),pow_succ,mul_comm ((N:ℝ)^i),← mul_assoc,
        inv_mul_cancel₀ hn.ne',one_mul]
      exact hu'
    unfold decay
    linarith only [hr,Real.add_one_le_exp (-((u:ℝ)/(N:ℝ)^(i+1)))]
  by_cases hv : u < N^(i+2)
  · rw [show cutMultiplier N (i+2) u = 1 from if_pos hv,show cutMultiplier N i u = 0 from if_neg hu]
    have J := step_unit N (i+1) u
    exact abs_le.mpr ⟨by linarith [H.1,J.2,inv_nonneg.mpr hn.le],
      by linarith [H.2,J.1,inv_nonneg.mpr hn.le]⟩
  · rw [cutMultiplier,if_neg (by omega),cutMultiplier,if_neg hv,cutMultiplier,if_neg hu,sub_zero,sub_zero,
        add_zero,abs_of_nonneg H.1,decay,Real.exp_neg]
    apply (inv_le_inv₀ (Real.exp_pos _) hn).mpr
    have hu' : (N:ℝ)^(i+2) ≤ (u:ℝ) := by exact_mod_cast le_of_not_gt hv
    have hr : (N:ℝ) ≤ (u:ℝ)/(N:ℝ)^(i+1) := by
      rw [le_div_iff₀ (by positivity),mul_comm,← pow_succ]
      exact hu'
    linarith only [hr,Real.add_one_le_exp ((u:ℝ)/(N:ℝ)^(i+1))]

theorem error_sum {n N : ℕ} (hN : 0 < N) (hl : n ≤ N) (u : ℕ) :
    ∑ i ∈ range n, |decay N (i+1) u - cutMultiplier N (i+1) u| ≤ 3 := by
  apply (sum_le_sum (s := range n) fun i _ => error_step hN u i).trans
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← div_eq_mul_inv]
  let g (i : ℕ) := cutMultiplier N i u + cutMultiplier N (i+1) u
  have eq (i : ℕ) : cutMultiplier N (i+2) u - cutMultiplier N i u = g (i+1) - g i := by unfold g; ring
  simp_rw [eq]
  rw [sum_range_sub]
  unfold g
  have H : (n:ℝ)/N ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hl) (by positivity)
  linarith only [H,(step_unit N n u).2,(step_unit N (n+1) u).2,
    (step_unit N 0 u).1,(step_unit N 1 u).1]
theorem product_error {a b c d : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hc : c ∈ Set.Icc (0:ℝ) 1) (hd : d ∈ Set.Icc (0:ℝ) 1) :
    |a*b-c*d|^2 ≤ |a-c| + |b-d| := by
  have H : |a*b-c*d| ≤ 1 := abs_le.mpr
    ⟨by linarith [mul_nonneg ha.1 hb.1,mul_le_one₀ hc.2 hd.1 hd.2],
      by linarith [mul_nonneg hc.1 hd.1,mul_le_one₀ ha.2 hb.1 hb.2]⟩
  apply (show |a*b-c*d|^2 ≤ |a*b-c*d| by nlinarith [abs_nonneg (a*b-c*d)]).trans
  rw [show a*b-c*d=(a-c)*b+c*(b-d) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hb.1,abs_of_nonneg hc.1]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hb.2)
    (mul_le_of_le_one_left (abs_nonneg _) hc.2)

theorem error_pair {n N : ℕ} (hN : 0 < N) (hl : n ≤ N) (u v : ℕ) :
    ∑ i ∈ range n, |decay N (i+1) u * decay N (n-i) v -
      cutMultiplier N (i+1) u * cutMultiplier N (n-i) v|^2 ≤ 6 := by
  apply (sum_le_sum (s := range n) fun i _ => product_error (decay_unit N (i+1) u)
    (decay_unit N (n-i) v) (step_unit N (i+1) u) (step_unit N (n-i) v)).trans
  rw [sum_add_distrib]
  have H := error_sum hN hl v
  rw [← sum_range_reflect] at H
  have E : ∑ i ∈ range n, |decay N (n-i) v - cutMultiplier N (n-i) v| ≤ 3 := by
    refine le_trans (le_of_eq (sum_congr rfl ?_)) H
    intro i hi
    have := mem_range.mp hi
    rw [show n-i = n-1-i+1 by omega]
  linarith only [E,error_sum hN hl u]
end Bidisc
namespace Bidisc
open Finset Filter

noncomputable def dilate (N i j : ℕ) (f : ℕ → ℕ → ℂ) (a b : ℕ) : ℂ :=
  ((decay N i a * decay N j b : ℝ) : ℂ) * f a b
noncomputable def truncate (N i j : ℕ) (f : ℕ → ℕ → ℂ) (a b : ℕ) : ℂ :=
  ((cutMultiplier N i a * cutMultiplier N j b : ℝ) : ℂ) * f a b

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (S W : Iso E) (u : E)
theorem kernel_le (A B : Iso E) {n : ℕ} (hn : 0 < n) (x : E) :
    ‖kernel A B n x‖ ≤ ‖x‖ := by
  rw [kernel,LinearMap.smul_apply,LinearMap.sum_apply,norm_smul,norm_inv,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans
  change (n:ℝ)⁻¹ * ∑ k ∈ range n, ‖atom A B n k x‖ ≤ ‖x‖
  simp only [LinearIsometry.norm_map,sum_const,card_range,nsmul_eq_mul,← mul_assoc]
  rw [inv_mul_cancel₀ (by positivity),one_mul]

theorem trunc_poly {N i j m : ℕ} (hi : N^i ≤ m) (hj : N^j ≤ m) (f : ℕ → ℕ → ℂ) :
    poly S W u (range m) (range m) (truncate N i j f) =
    poly S W u (range (N^i)) (range (N^j)) f := by
  unfold poly
  rw [← sum_subset (range_mono hi) (f := fun a => ∑ b ∈ range m, truncate N i j f a b • plane S W u a b)
    (by intro a _ ha; simp [truncate,cutMultiplier,mt mem_range.mpr ha])]
  apply sum_congr rfl
  intro a ha
  rw [← sum_subset (range_mono hj) (f := fun b => truncate N i j f a b • plane S W u a b)
    (by intro b _ hb; simp [truncate,cutMultiplier,mt mem_range.mpr hb])]
  apply sum_congr rfl
  intro b hb
  simp [truncate,cutMultiplier,mem_range.mp ha,mem_range.mp hb]

theorem poly_error (h : Axes S W u) {n N : ℕ} (hN : 0 < N) (hl : n ≤ N)
    (m : ℕ) (f : ℕ → ℕ → ℂ) :
    (∑ i ∈ range n, ‖poly S W u (range m) (range m) (dilate N (i+1) (n-i) f) -
      poly S W u (range m) (range m) (truncate N (i+1) (n-i) f)‖^2) ≤ 6 * mass m f := by
  have sub (g k : ℕ → ℕ → ℂ) :
      poly S W u (range m) (range m) g - poly S W u (range m) (range m) k =
      poly S W u (range m) (range m) (fun a b => g a b - k a b) := by
    simp only [poly,sub_smul,sum_sub_distrib]
  simp only [sub,poly_norm S W u h]
  rw [sum_comm]
  unfold mass
  rw [mul_sum]
  apply sum_le_sum
  intro a _
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro b _
  simp only [dilate,truncate,← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,← sum_mul]
  exact mul_le_mul_of_nonneg_right (error_pair hN hl a b) (sq_nonneg _)

theorem triangle_square (A B : Iso E) {n : ℕ} (hn : 0 < n) (x y : E) :
    ‖kernel A B n x‖^2 ≤ 2*‖kernel A B n y‖^2 + 2*‖x-y‖^2 := by
  have H := norm_sub_le (kernel A B n y) (kernel A B n (y-x))
  rw [map_sub,sub_sub_cancel] at H
  have H' := kernel_le A B hn (y-x)
  rw [norm_sub_rev,map_sub] at H'
  have h : ‖kernel A B n x‖ ≤ ‖kernel A B n y‖ + ‖x-y‖ := H.trans (by gcongr)
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2,sq_nonneg (‖kernel A B n y‖-‖x-y‖)]

theorem mass_mono {l m : ℕ} (hl : l ≤ m) (f : ℕ → ℕ → ℂ) : mass l f ≤ mass m f := by
  unfold mass
  refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono hl) (by intros; positivity)) ?_
  apply sum_le_sum
  intro i _
  exact sum_le_sum_of_subset_of_nonneg (range_mono hl) (by intros; positivity)

variable [CompleteSpace E] {n : ℕ} (hn : 0 < n)
/-- The polynomial square estimate with the radii of the manuscript.
The square of side m can be any square containing the projection ranges. -/
theorem dilated_square (h : Axes S W u) :
    ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, N^n ≤ m → ∀ f : ℕ → ℕ → ℂ,
    (∑ a ∈ range n, ‖rectangle S W hn N a (n-1-a)
      (poly S W u (range m) (range m) (dilate N (a+1) (n-a) f))‖^2) ≤ 5532 * mass m f := by
  filter_upwards [projected_square S W u hn h,eventually_ge_atTop n] with N H hl
  intro m hm f
  have hN := hn.trans_le hl
  let x (i : ℕ) := poly S W u (range m) (range m) (dilate N (i+1) (n-i) f)
  let y (i : ℕ) := poly S W u (range m) (range m) (truncate N (i+1) (n-i) f)
  have he : ∑ i ∈ range n, ‖x i - y i‖^2 ≤ 6 * mass m f := poly_error S W u h hN hl m f
  have hp : ∑ i ∈ range n, ‖rectangle S W hn N i (n-1-i) (y i)‖^2 ≤ 2760 * mass m f := by
    refine le_trans (le_of_eq (sum_congr rfl ?_)) ((H f).trans
      (mul_le_mul_of_nonneg_left (mass_mono hm f) (by norm_num)))
    intro i hi
    have := mem_range.mp hi
    unfold y
    rw [trunc_poly S W u ((Nat.pow_le_pow_right hN (show i+1 ≤ n by omega)).trans hm)
      ((Nat.pow_le_pow_right hN (show n-i ≤ n by omega)).trans hm)]
  have HH (i : ℕ) : ‖rectangle S W hn N i (n-1-i) (x i)‖^2 ≤
      2 * ‖rectangle S W hn N i (n-1-i) (y i)‖^2 + 2 * ‖x i-y i‖^2 :=
    triangle_square _ _ hn _ _
  apply (sum_le_sum (s := range n) fun i _ => HH i).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith only [hp,he]
end Bidisc
noncomputable section
namespace Bidisc.Angles
open MeasureTheory UnitAddTorus AddCircle Filter Topology Finset
scoped instance circleSpace : MeasureSpace UnitAddCircle := ⟨haarAddCircle⟩
scoped instance circleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure haarAddCircle)
scoped instance circleProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure haarAddCircle)

abbrev Pair := UnitAddTorus Bool
abbrev ArrayT (n : ℕ) := UnitAddTorus (Bool × Fin n)
def powers (n N : ℕ) (x : Pair) : ArrayT n := fun i => (N^i.2.val) • x i.1

theorem powers_cont (n N : ℕ) : Continuous (powers n N) := by
  unfold powers
  fun_prop

theorem digits {n N : ℕ} (a : Fin n → ℤ) (hN : 0 < N)
    (bound : ∀ i, (a i).natAbs < N)
    (zero : ∑ i, a i * (N:ℤ)^i.val = 0) : ∀ i, a i = 0 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    rw [Fin.sum_univ_succ] at zero
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ,← mul_assoc,← sum_mul] at zero
    have d : (N:ℤ) ∣ a 0 := by
      exact ⟨-(∑ i : Fin n, a i.succ * (N:ℤ)^i.val), by linear_combination zero⟩
    have e := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d (by simpa using bound 0)
    rw [e,zero_add] at zero
    have H := ih (fun i => a i.succ) (fun i => bound i.succ)
      ((mul_eq_zero.mp zero).resolve_right (by positivity))
    exact Fin.cases e H

theorem mean_char {d : Type} [Fintype d] (a : d → ℤ) :
    (∫ x, mFourier a x) = if a = 0 then 1 else 0 := by
  classical
  have H := orthonormal_iff_ite.mp (orthonormal_mFourier (d := d)) 0 a
  simpa only [mFourierLp,ContinuousMap.inner_toLp,mFourier_zero,ContinuousMap.one_apply,
    map_one,mul_one,eq_comm (a := (0 : d → ℤ))] using H

def collapse {n : ℕ} (N : ℕ) (a : Bool × Fin n → ℤ) (b : Bool) :=
  ∑ i : Fin n, a (b,i) * (N:ℤ)^i.val

theorem pull_char {n : ℕ} (N : ℕ) (a : Bool × Fin n → ℤ) (x : Pair) :
    mFourier a (powers n N x) = mFourier (collapse N a) x := by
  simp only [mFourier, ContinuousMap.coe_mk,Fintype.prod_prod_type]
  apply prod_congr rfl
  intro b _
  have aux (I : Finset (Fin n)) :
      ∏ i ∈ I, fourier (a (b,i)) (powers n N x (b,i)) =
        fourier (∑ i ∈ I, a (b,i)*(N:ℤ)^i.val) (x b) := by
    induction I using Finset.induction_on with
    | empty => simp [fourier_zero]
    | @insert i I hi ih =>
      rw [prod_insert hi,sum_insert hi,fourier_add,ih]
      congr 1
      rw [fourier_apply,fourier_apply,powers,← natCast_zsmul,Int.natCast_pow,mul_smul]
  exact aux univ

theorem int_cont {X E : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → E} (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem eventual_char {n : ℕ} (a : Bool × Fin n → ℤ) :
    ∀ᶠ N : ℕ in atTop, (∫ x, mFourier a (powers n N x)) = ∫ y, mFourier a y := by
  classical
  filter_upwards [eventually_gt_atTop (∑ i, (a i).natAbs)] with N hN
  have H : collapse N a = 0 ↔ a = 0 := by
    constructor
    · intro he
      funext ⟨b,i⟩
      exact digits (fun j => a (b,j)) (by omega : 0 < N)
        (fun j => lt_of_le_of_lt (single_le_sum (f := fun t => (a t).natAbs)
          (fun t _ => Nat.zero_le _) (mem_univ (b,j))) hN) (congrFun he b) i
    · rintro rfl
      funext b
      simp [collapse]
  simp only [pull_char,mean_char,H]

theorem eventual_poly {n : ℕ} (f : C(ArrayT n,ℂ))
    (hf : f ∈ Submodule.span ℂ (Set.range mFourier)) :
    ∀ᶠ N : ℕ in atTop, (∫ x, f (powers n N x)) = ∫ y, f y := by
  induction hf using Submodule.span_induction with
  | mem f h => obtain ⟨a,rfl⟩ := h; exact eventual_char a
  | zero => simp
  | add a b _ _ ha hb =>
    filter_upwards [ha,hb] with N h₁ h₂
    simp only [ContinuousMap.add_apply]
    erw [integral_add (int_cont (a.continuous.comp (powers_cont n N)))
      (int_cont (b.continuous.comp (powers_cont n N))),integral_add (int_cont a.continuous)
      (int_cont b.continuous),h₁,h₂]
  | smul c a _ ha =>
    filter_upwards [ha] with N h
    simp only [ContinuousMap.smul_apply,smul_eq_mul,integral_const_mul,h]

theorem haar_limit {n : ℕ} (f : ArrayT n → ℂ) (hf : Continuous f) :
    Tendsto (fun N => ∫ x, f (powers n N x)) atTop (𝓝 (∫ y, f y)) := by
  let F : C(ArrayT n, ℂ) := ⟨f,hf⟩
  have H : F ∈ closure (↑(Submodule.span ℂ (Set.range (mFourier (d := Bool × Fin n)))) : Set C(ArrayT n,ℂ)) := by
    change F ∈ (Submodule.span ℂ (Set.range (mFourier (d := Bool × Fin n)))).topologicalClosure
    rw [span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨g,hg,h⟩ := Metric.mem_closure_iff.mp H (ε/2) (by positivity)
  rw [dist_eq_norm] at h
  filter_upwards [eventual_poly g hg] with N e
  have H₁ : ‖∫ x, f (powers n N x) - g (powers n N x)‖ ≤ ‖F-g‖ := by
    simpa only [probReal_univ,mul_one] using
      (norm_integral_le_of_norm_le_const (μ := volume) (f := fun x => f (powers n N x) - g (powers n N x))
        (ae_of_all _ (fun x => (F-g).norm_coe_le_norm (powers n N x))))
  have H₂ : ‖∫ y, f y - g y‖ ≤ ‖F-g‖ := by
    simpa only [probReal_univ,mul_one] using
      (norm_integral_le_of_norm_le_const (μ := volume) (f := fun y => f y - g y)
        (ae_of_all _ (fun y => (F-g).norm_coe_le_norm y)))
  erw [integral_sub (int_cont (hf.comp (powers_cont n N)))
    (int_cont (g.continuous.comp (powers_cont n N))),e,← dist_eq_norm] at H₁
  erw [integral_sub (int_cont hf) (int_cont g.continuous),← dist_eq_norm,dist_comm] at H₂
  exact lt_of_le_of_lt (dist_triangle _ (∫ y, g y) _) (lt_of_le_of_lt (add_le_add H₁ H₂) (by linarith))

end Bidisc.Angles
end
noncomputable section
namespace Bidisc.Angles
open MeasureTheory AddCircle Filter Topology
open scoped ComplexConjugate

def phase (x : UnitAddCircle) : ℂ := x.toCircle
theorem phase_cont : Continuous phase :=
  continuous_subtype_val.comp continuous_toCircle
@[simp] theorem phase_norm (x : UnitAddCircle) : ‖phase x‖ = 1 := Circle.norm_coe _
theorem phase_add (x y : UnitAddCircle) : phase (x+y) = phase x * phase y := by
  simp [phase,toCircle_add]
@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]
theorem phase_real (t : ℝ) : phase t = circleMap 0 1 (2 * Real.pi * t) := by
  simp [phase,toCircle_apply_mk,circleMap_zero,Circle.coe_exp]
theorem phase_onto (z : ℂ) (hz : ‖z‖ = 1) : ∃ t, phase t = z := by
  refine ⟨((z.arg/(2*Real.pi) : ℝ) : UnitAddCircle),?_⟩
  rw [phase_real,mul_div_cancel₀ _ (by positivity),circleMap_zero,Complex.ofReal_one,one_mul]
  simpa [hz] using Complex.norm_mul_exp_arg_mul_I z

theorem mean_value (f : ℂ → ℂ) (h : DifferentiableOn ℂ f (Metric.closedBall 0 1)) :
    (∫ t, f (phase t)) = f 0 := by
  have H := h.circleIntegral_sub_inv_smul (w := 0) (by simp)
  have aux (θ : ℝ) : deriv (circleMap 0 1) θ •
      ((circleMap 0 1 θ - 0)⁻¹ • f (circleMap 0 1 θ)) =
      Complex.I * f (circleMap 0 1 θ) := by
    have ne : circleMap 0 1 θ ≠ 0 := by simp [circleMap_zero,Complex.exp_ne_zero]
    rw [deriv_circleMap,sub_zero,smul_eq_mul,smul_eq_mul,mul_comm _ Complex.I,mul_assoc]
    field_simp
  unfold circleIntegral at H
  simp_rw [aux] at H
  rw [intervalIntegral.integral_const_mul,smul_eq_mul,mul_comm _ Complex.I,mul_assoc] at H
  have H' := mul_left_cancel₀ Complex.I_ne_zero H
  have J := fourierCoeff_eq_intervalIntegral (fun x => f (phase x)) 0 0
  simp only [fourierCoeff,neg_zero,fourier_zero,one_smul,div_one,zero_add,phase_real] at J
  rw [intervalIntegral.integral_comp_mul_left (fun t => f (circleMap 0 1 t))
      (Real.two_pi_pos.ne'),mul_zero,mul_one,H'] at J
  change (∫ t, f (phase t) ∂haarAddCircle) = f 0
  rw [J,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_ofNat,
    ← mul_assoc,inv_mul_cancel₀ (by exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')),one_mul]

theorem haar_real {n : ℕ} (f : ArrayT n → ℝ) (hf : Continuous f) :
    Tendsto (fun N => ∫ x, f (powers n N x)) atTop (𝓝 (∫ y, f y)) := by
  have H := haar_limit (fun x => (f x : ℂ)) (Complex.continuous_ofReal.comp hf)
  simp only [integral_complex_ofReal] at H
  exact Complex.continuous_re.continuousAt.tendsto.comp H

theorem scalar_mean (f : ℂ → ℂ) (h : DifferentiableOn ℂ f (Metric.closedBall 0 1)) :
    (∫ t, (f (phase t)).re) = (f 0).re := by
  have hf : Continuous (fun t => f (phase t)) := h.continuousOn.comp_continuous
    phase_cont (by intro t; simp [Metric.mem_closedBall])
  have H := integral_re (int_cont (μ := volume) hf)
  rw [mean_value f h] at H
  exact H

end Bidisc.Angles
end
noncomputable section
namespace Bidisc.Angles
open MeasureTheory AddCircle Filter Topology
open scoped ComplexConjugate

def mob (r : ℝ) (z : ℂ) := (r+z)/(1+r*z)
theorem den_ne {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1+(r:ℂ)*z ≠ 0 := by
  intro h
  have E := congrArg norm (eq_neg_of_add_eq_zero_left h)
  rw [norm_one,norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr] at E
  linarith [mul_le_of_le_one_right hr hz]

theorem mob_defect (r : ℝ) (z : ℂ) :
    ‖1+(r:ℂ)*z‖^2 - ‖(r:ℂ)+z‖^2 = (1-r^2)*(1-‖z‖^2) := by
  simp only [Complex.sq_norm,Complex.normSq_add,Complex.normSq_mul,Complex.normSq_one,
    Complex.normSq_ofReal,one_mul,map_mul,Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.conj_re]
  ring

theorem mob_le {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖mob r z‖ ≤ 1 := by
  rw [mob,norm_div,div_le_one (norm_pos_iff.mpr (den_ne hr hr' hz))]
  have h := mul_nonneg (show 0 ≤ 1-r^2 by nlinarith)
    (show 0 ≤ 1-‖z‖^2 by nlinarith [norm_nonneg z])
  nlinarith [mob_defect r z,norm_nonneg (1+(r:ℂ)*z)]

theorem mob_norm {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖mob r z‖ = 1 := by
  rw [mob,norm_div,div_eq_iff (norm_ne_zero_iff.mpr (den_ne hr hr' hz.le)),one_mul]
  have h := mob_defect r z
  rw [hz] at h
  nlinarith [norm_nonneg ((r:ℂ)+z),norm_nonneg (1+(r:ℂ)*z)]

def potential (q : ℝ) (z : ℂ) := Real.log 2 - Real.log ‖1-(q:ℂ)*z‖

theorem scaled_lt {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(q:ℂ)*z‖ < 1 := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hq]
  exact (mul_le_of_le_one_right hq hz).trans_lt hq'

theorem one_sub_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < ‖1-z‖ := by
  exact norm_pos_iff.mpr (sub_ne_zero.mpr (by rintro rfl; simp at hz))

theorem pot_nonneg {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 ≤ potential q z := by
  have H := scaled_lt hq hq' hz
  exact sub_nonneg.mpr (Real.log_le_log (one_sub_pos H)
    ((norm_sub_le _ _).trans (by rw [norm_one]; linarith)))

theorem pot_cont {X : Type*} [TopologicalSpace X] {f : X → ℂ}
    {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (hf : Continuous f) (hn : ∀ x, ‖f x‖ ≤ 1) :
    Continuous (fun x => potential q (f x)) :=
  continuous_const.sub ((continuous_const.sub (continuous_const.mul hf)).norm.log
    fun x => (one_sub_pos (scaled_lt hq hq' (hn x))).ne')

theorem pot_step {z : ℂ} (hz : ‖z‖ ≤ 1) {r q : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hq : 0 ≤ q) (hq' : q < 1) :
    potential q ((r:ℂ)^2*z) ≤ potential q z - Real.log r := by
  let v := (q:ℂ)*z
  have hv : ‖v‖ < 1 := scaled_lt hq hq' hz
  have D := mob_defect r (-((r:ℂ)*v))
  rw [norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr.le,
    show (r:ℂ) + -(↑r*v) = r*(1-v) by ring,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hr.le, show 1+(r:ℂ)* -(↑r*v)=1-(r:ℂ)^2*v by ring] at D
  have hn := mul_nonneg (show 0 ≤ 1-r^2 by nlinarith)
    (show 0 ≤ 1-(r*‖v‖)^2 by
      have := mul_le_of_le_one_right hr.le hv.le
      nlinarith [mul_nonneg hr.le (norm_nonneg v)])
  have h : r * ‖1-v‖ ≤ ‖1-(r:ℂ)^2*v‖ := by nlinarith [norm_nonneg (1-(r:ℂ)^2*v)]
  have l := Real.log_le_log (mul_pos hr (one_sub_pos hv)) h
  rw [Real.log_mul hr.ne' (one_sub_pos hv).ne'] at l
  unfold potential
  rw [mul_left_comm (q:ℂ)]
  unfold v at l
  linarith

end Bidisc.Angles
end
noncomputable section
namespace Bidisc.Angles
open MeasureTheory AddCircle Filter Topology
open scoped ComplexConjugate

abbrev disc := Metric.closedBall (0:ℂ) 1
theorem disc_norm {z : ℂ} (hz : z ∈ disc) : ‖z‖ ≤ 1 := by
  simpa [disc,Metric.mem_closedBall] using hz

theorem pot_mean {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f disc) (hb : ∀ z ∈ disc, ‖f z‖ ≤ 1) :
    (∫ t, potential q (f (phase t))) = potential q (f 0) := by
  have H : DifferentiableOn ℂ (fun z => Complex.log (1-(q:ℂ)*f z)) disc := by
    apply (differentiableOn_const _ |>.sub (differentiableOn_const _ |>.mul hf)).clog
    intro z hz
    refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
    change 0 < (1-(q:ℂ)*f z).re
    rw [Complex.sub_re,Complex.one_re]
    exact sub_pos.mpr ((Complex.re_le_norm _).trans_lt (scaled_lt hq hq' (hb z hz)))
  have h := scalar_mean _ H
  have C : Continuous (fun t => Complex.log (1-(q:ℂ)*f (phase t))) :=
    H.continuousOn.comp_continuous phase_cont (by intro t; simp [disc,Metric.mem_closedBall])
  have hi := int_cont (μ := volume) (Complex.continuous_re.comp C)
  simp only [Function.comp_def,Complex.log_re] at h hi
  unfold potential
  rw [integral_sub (integrable_const _) hi,h,integral_const,probReal_univ,one_smul]

theorem mob_deriv {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) {a : ℂ} (ha : ‖a‖ = 1) :
    DifferentiableOn ℂ (fun z => mob r (z*a)) disc := by
  apply DifferentiableOn.div
  · fun_prop
  · fun_prop
  · intro z hz
    exact den_ne hr hr' (by rw [norm_mul,ha,mul_one]; exact disc_norm hz)

theorem poisson_pair {q r : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (hr : 0 ≤ r) (hr' : r < 1)
    {z a b : ℂ} (hz : ‖z‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    (∫ t, potential q (z * (mob r (phase t * a) * mob r (phase t * b)))) =
      potential q ((r:ℂ)^2 * z) := by
  have h := pot_mean hq hq' (fun w => z * (mob r (w*a) * mob r (w*b)))
    ((differentiableOn_const _).mul ((mob_deriv hr hr' ha).mul (mob_deriv hr hr' hb)))
    (by
      intro w hw
      rw [norm_mul,hz,one_mul,norm_mul]
      exact mul_le_one₀ (mob_le hr hr' (by rw [norm_mul,ha,mul_one]; exact disc_norm hw))
        (norm_nonneg _) (mob_le hr hr' (by rw [norm_mul,hb,mul_one]; exact disc_norm hw)))
  rw [h]
  simp only [zero_mul,show mob r 0 = (r:ℂ) by simp [mob],sq,mul_comm z]

theorem initial_mean {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    (∫ t, potential q (phase t)) = Real.log 2 := by
  have h := pot_mean hq hq' id differentiableOn_id (fun _ hz => disc_norm hz)
  simpa [potential] using h

end Bidisc.Angles
end
noncomputable section
namespace Bidisc.Angles
open MeasureTheory AddCircle Filter Topology
open scoped ComplexConjugate
variable {n : ℕ}
abbrev Space (n : ℕ) := ArrayT (n+1)
def slot (n j : ℕ) : Fin (n+1) := ⟨min j n, by omega⟩
def coord (b : Bool) (j : ℕ) (x : Space n) : ℂ := phase (x (b,slot n j))
theorem coord_cont (b : Bool) (j : ℕ) :
    Continuous (coord (n := n) b j) := phase_cont.comp (continuous_apply _)
@[simp] theorem coord_norm (b : Bool) (j : ℕ) (x : Space n) : ‖coord b j x‖ = 1 :=
  phase_norm _

def turn (k : ℕ) (t : UnitAddCircle) : Space n :=
  fun i => if (i.1 = true ∧ i.2.val = k+1) ∨ (i.1 = false ∧ i.2.val = n-1-k) then t else 0
def base (t : UnitAddCircle) : Space n :=
  fun i => if i.1 = true ∧ i.2.val = 0 then t else 0

theorem turn_cont (k : ℕ) : Continuous (turn (n := n) k) := by
  apply continuous_pi
  intro i
  unfold turn
  split <;> fun_prop
theorem base_cont : Continuous (base (n := n)) := by
  apply continuous_pi
  intro i
  unfold base
  split <;> fun_prop

def inc (k : ℕ) (x : Space n) :=
  mob (radius n) (coord true (k+1) x) * mob (radius n) (coord false (n-1-k) x)
def walk (x : Space n) : ℕ → ℂ
  | 0 => coord true 0 x
  | k+1 => walk x k * inc k x

theorem walk_norm (hn : 0 < n) (x : Space n) (k : ℕ) : ‖walk x k‖ = 1 := by
  induction k with
  | zero => exact coord_norm _ _ _
  | succ k ih =>
    rw [walk,inc,norm_mul,ih,one_mul,norm_mul,
      mob_norm (radius_pos n).le (radius_lt hn) (coord_norm _ _ _),
      mob_norm (radius_pos n).le (radius_lt hn) (coord_norm _ _ _),one_mul]

theorem mob_cont {X : Type*} [TopologicalSpace X] {f : X → ℂ} (hn : 0 < n)
    (hf : Continuous f) (h : ∀ x, ‖f x‖ = 1) : Continuous (fun x => mob (radius n) (f x)) :=
  (continuous_const.add hf).div (continuous_const.add (continuous_const.mul hf))
    fun x => den_ne (radius_pos n).le (radius_lt hn) (h x).le

theorem walk_cont (hn : 0 < n) (k : ℕ) : Continuous (fun x : Space n => walk x k) := by
  induction k with
  | zero => exact coord_cont _ _
  | succ k ih => exact ih.mul ((mob_cont hn (coord_cont true (k+1)) (coord_norm _ _)).mul
      (mob_cont hn (coord_cont false (n-1-k)) (coord_norm _ _)))

theorem past {k : ℕ} (hk : k < n) (x : Space n) (t : UnitAddCircle) {j : ℕ}
    (hj : j ≤ k) : walk (turn k t + x) j = walk x j := by
  induction j with
  | zero => simp [walk,coord,turn,slot]
  | succ j ih =>
    rw [walk,walk,ih (by omega)]
    have a : min (j+1) n ≠ k+1 := by omega
    have b : min (n-1-j) n ≠ n-1-k := by omega
    simp [inc,coord,turn,slot,a,b]

theorem next_turn {k : ℕ} (hk : k < n) (x : Space n) (t : UnitAddCircle) :
    walk (turn k t + x) (k+1) = walk x k *
      (mob (radius n) (phase t * coord true (k+1) x) *
       mob (radius n) (phase t * coord false (n-1-k) x)) := by
  rw [walk,past hk x t le_rfl]
  simp [inc,coord,turn,slot,show min (k+1) n = k+1 by omega,
    show min (n-1-k) n = n-1-k by omega,phase_add]

end Bidisc.Angles
end
noncomputable section
namespace Bidisc.Angles
open MeasureTheory AddCircle Filter Topology
open scoped ComplexConjugate

variable {n : ℕ}

theorem average_on (A : Set (Space n)) (hA : MeasurableSet A)
    (v : UnitAddCircle → Space n) (hv : Continuous v)
    (pres : ∀ t x, v t + x ∈ A ↔ x ∈ A)
    (f : Space n → ℝ) (hf : Continuous f) :
    (∫ x in A, f x) = ∫ x in A, ∫ t, f (v t + x) := by
  have H (t : UnitAddCircle) :
      (∫ x in A, f (v t + x)) = ∫ x in A, f x := by
    rw [← integral_indicator hA,← integral_indicator hA,
        ← integral_add_left_eq_self (A.indicator f) (v t)]
    apply integral_congr_ae
    filter_upwards with x
    by_cases h : x ∈ A
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem ((pres t x).mpr h)]
    · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem (mt (pres t x).mp h)]
  have C : Continuous (Function.uncurry (fun x : Space n => fun t => f (v t + x))) := by
    unfold Function.uncurry
    fun_prop
  rw [integral_integral_swap (int_cont C)]
  simp_rw [H]
  simp

theorem average_all (v : UnitAddCircle → Space n) (hv : Continuous v)
    (f : Space n → ℝ) (hf : Continuous f) :
    (∫ x, f x) = ∫ x, ∫ t, f (v t + x) := by
  simpa only [Measure.restrict_univ] using
    average_on Set.univ MeasurableSet.univ v hv (fun _ _ => by simp) f hf

def avoid (n : ℕ) (δ : ℝ) (k : ℕ) : Set (Space n) :=
  {x | ∀ j < k, δ ≤ ‖1-walk x j‖}

theorem avoid_meas (hn : 0 < n) (δ : ℝ) (k : ℕ) : MeasurableSet (avoid n δ k) := by
  simp only [avoid,Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_le measurable_const (continuous_const.sub (walk_cont hn j)).norm.measurable

theorem walk_pot_cont (hn : 0 < n) {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (k : ℕ) :
    Continuous (fun x : Space n => potential q (walk x k)) :=
  pot_cont hq hq' (walk_cont hn k) fun x => (walk_norm hn x k).le

theorem walk_mean (hn : 0 < n) {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    (∫ x : Space n, potential q (walk x 0)) = Real.log 2 := by
  rw [average_all base base_cont _ (walk_pot_cont hn hq hq' 0)]
  have H (x : Space n) : (∫ t, potential q (walk (base t + x) 0)) = Real.log 2 := by
    simp only [walk,coord,Pi.add_apply,base,slot,Nat.zero_min,and_self,if_true]
    exact (integral_add_right_eq_self (μ := volume) (fun t => potential q (phase t)) _).trans
      (initial_mean hq hq')
  simp_rw [H]
  simp

theorem walk_average {k : ℕ} (hk : k < n) (δ : ℝ) {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    (∫ x in avoid n δ (k+1), potential q (walk x (k+1))) =
      ∫ x in avoid n δ (k+1), potential q ((radius n:ℂ)^2 * walk x k) := by
  have hn : 0 < n := by omega
  have inv (t : UnitAddCircle) (x : Space n) :
      turn k t + x ∈ avoid n δ (k+1) ↔ x ∈ avoid n δ (k+1) := by
    apply forall_congr'
    intro j
    apply forall_congr'
    intro hj
    rw [past hk x t (by omega : j ≤ k)]
  rw [average_on _ (avoid_meas hn _ _) (turn k) (turn_cont k) inv _ (walk_pot_cont hn hq hq' _)]
  apply integral_congr_ae
  filter_upwards with x
  simp_rw [next_turn hk]
  exact poisson_pair hq hq' (radius_pos n).le (radius_lt hn) (walk_norm hn _ _)
    (coord_norm _ _ _) (coord_norm _ _ _)

end Bidisc.Angles
end
noncomputable section
namespace Bidisc.Angles
open MeasureTheory AddCircle Filter Topology
open scoped ComplexConjugate

variable {n : ℕ}

theorem walk_drift {k : ℕ} (hk : k < n) (δ : ℝ) {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    (∫ x in avoid n δ (k+1), potential q (walk x (k+1))) ≤
      (∫ x in avoid n δ (k+1), potential q (walk x k)) + 1/(n:ℝ) := by
  have hn : 0 < n := by omega
  rw [walk_average hk δ hq hq']
  have hc := walk_pot_cont hn hq hq' k
  have hd : Continuous (fun x : Space n => potential q ((radius n:ℂ)^2 * walk x k)) := by
    refine pot_cont hq hq' (continuous_const.mul (walk_cont hn k)) ?_
    intro x
    rw [norm_mul,walk_norm hn,mul_one,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (radius_pos n)]
    exact pow_le_one₀ (radius_pos n).le (radius_lt hn).le
  have comp (x : Space n) : potential q ((radius n:ℂ)^2 * walk x k) ≤
      potential q (walk x k) + 1/(n:ℝ) := by
    have H := pot_step (walk_norm hn x k).le (radius_pos n) (radius_lt hn) hq hq'
    simpa only [radius,Real.log_exp,neg_div,sub_neg_eq_add] using H
  apply (integral_mono (int_cont hd) (int_cont (hc.add continuous_const)) comp).trans
  simp only [Pi.add_apply]
  rw [integral_add (int_cont hc) (integrable_const _),setIntegral_const,smul_eq_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_left (by positivity) measureReal_le_one)

theorem walk_bound (hn : 0 < n) {δ e : ℝ} (hd : 0 < δ) (hg : δ < e) (he : e < 1) :
    Real.log (2/e) * volume.real (avoid n δ n)ᶜ ≤ Real.log 2 + 1 := by
  let q := 1-(e-δ)
  have hq : 0 ≤ q := by unfold q; linarith
  have hq' : q < 1 := by unfold q; linarith
  have start : avoid n δ 0 = Set.univ := by ext; simp [avoid]
  have dec (k : ℕ) (_ : k < n) : avoid n δ (k+1) ⊆ avoid n δ k :=
    fun _ hx j hj => hx j (by omega)
  have high (k : ℕ) (_ : k < n) (x : Space n) (hx : x ∈ avoid n δ k \ avoid n δ (k+1)) :
      Real.log (2/e) ≤ potential q (walk x k) := by
    have ht : ‖1-walk x k‖ < δ := by
      by_contra! h
      apply hx.2
      intro j hj
      by_cases hj' : j = k
      · exact hj'.symm ▸ h
      exact hx.1 j (by omega)
    have H : ‖1-(q:ℂ)*walk x k‖ ≤ e := by
      rw [show 1-(q:ℂ)*walk x k = 1-walk x k+((1-q:ℝ):ℂ)*walk x k by push_cast; ring]
      apply (norm_add_le _ _).trans
      rw [norm_mul,walk_norm hn,mul_one,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (by linarith : 0 ≤ 1-q)]
      unfold q
      linarith
    rw [Real.log_div (by norm_num) (hd.trans hg).ne']
    exact sub_le_sub_left (Real.log_le_log (one_sub_pos (scaled_lt hq hq' (walk_norm hn x k).le)) H) _
  have B := first_entry volume (avoid n δ) (fun k x => potential q (walk x k))
    (Real.log (2/e)) (1/(n:ℝ)) n start (avoid_meas hn δ) dec
    (fun k _ => int_cont (walk_pot_cont hn hq hq' k)) high (fun _ hk => walk_drift hk δ hq hq')
    (integral_nonneg (fun x => pot_nonneg hq hq' (walk_norm hn x n).le))
  rw [walk_mean hn hq hq',mul_one_div_cancel (by positivity : (n:ℝ) ≠ 0)] at B
  exact B

end Bidisc.Angles
end
noncomputable section
namespace Bidisc.Angles
open MeasureTheory AddCircle Filter Topology
open scoped ComplexConjugate

variable {n : ℕ}
def blade (x : Space n) (b : Bool) : ℕ → ℂ
  | 0 => coord b 0 x
  | k+1 => blade x b k * mob (radius n) (coord b (k+1) x)
def ratio (x : Space n) (k : ℕ) :=
  blade x true k * conj (blade x false (n-1-k))

theorem blade_cont (hn : 0 < n) (b : Bool) (k : ℕ) :
    Continuous (fun x : Space n => blade x b k) := by
  induction k with
  | zero => exact coord_cont _ _
  | succ k ih => exact ih.mul (mob_cont hn (coord_cont _ _) (coord_norm _ _))

theorem blade_norm (hn : 0 < n) (x : Space n) (b : Bool) (k : ℕ) : ‖blade x b k‖ = 1 := by
  induction k with
  | zero => exact coord_norm _ _ _
  | succ k ih =>
    rw [blade,norm_mul,ih,one_mul,mob_norm (radius_pos n).le (radius_lt hn) (coord_norm _ _ _)]

theorem ratio_cont (hn : 0 < n) (k : ℕ) : Continuous (fun x : Space n => ratio x k) :=
  (blade_cont hn _ _).mul (continuous_star.comp (blade_cont hn _ _))

theorem ratio_turn (hn : 0 < n) (x : Space n) {k : ℕ} (hk : k+1 < n) :
    ratio x (k+1) = ratio x k * inc k x := by
  let c := mob (radius n) (coord false (n-1-k) x)
  have hc : ‖c‖ = 1 := mob_norm (radius_pos n).le (radius_lt hn) (coord_norm _ _ _)
  have hc' : conj c * c = 1 := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hc,one_pow,Complex.ofReal_one]
  have hw : blade x false (n-1-k) = blade x false (n-1-(k+1)) * c := by
    rw [show n-1-k = n-1-(k+1)+1 by omega,blade]
    unfold c
    rw [show n-1-(k+1)+1 = n-1-k by omega]
  rw [ratio,ratio,hw,map_mul,blade]
  unfold inc
  change _ = _ * (_ * c)
  calc
    _ = blade x true k * mob (radius n) (coord true (k+1) x) *
        conj (blade x false (n-1-(k+1))) * (conj c * c) := by rw [hc',mul_one]
    _ = _ := by ac_rfl

theorem ratio_walk (hn : 0 < n) (x : Space n) {k : ℕ} (hk : k < n) :
    ratio x k = conj (blade x false (n-1)) * walk x k := by
  induction k with
  | zero => rw [ratio,Nat.sub_zero,blade,walk,mul_comm]
  | succ k ih => rw [ratio_turn hn x hk,ih (by omega),walk,mul_assoc]

theorem base_walk (hn : 0 < n) (x : Space n) (s : UnitAddCircle) (k : ℕ) :
    walk (base s + x) k = phase s * walk x k := by
  induction k with
  | zero => simp [walk,base,coord,slot,phase_add]
  | succ k ih =>
    have H : min (k+1) n ≠ 0 := by omega
    rw [walk,ih,walk,mul_assoc]
    simp [inc,base,coord,slot,H]

theorem shifted_walk (hn : 0 < n) (x : Space n) :
    ∃ a : UnitAddCircle, ∀ t k, k < n →
      ratio (base t + x) k = walk (base (a+t) + x) k := by
  have H (j : ℕ) (t : UnitAddCircle) : blade (base t + x) false j = blade x false j := by
    induction j with
    | zero => simp [blade,base,coord]
    | succ j ih => rw [blade,ih,blade]; simp [base,coord]
  obtain ⟨a,ha⟩ := phase_onto (conj (blade x false (n-1))) (by simp [blade_norm hn])
  refine ⟨a,fun t k hk => ?_⟩
  rw [ratio_walk hn _ hk,H,base_walk hn,base_walk hn,phase_add,ha,mul_assoc]

end Bidisc.Angles
end
noncomputable section
namespace Bidisc.Angles
open MeasureTheory AddCircle Filter Topology
open scoped ComplexConjugate

def cover (δ d : ℝ) (Z : ℕ → ℂ) : ℕ → ℝ
  | 0 => 0
  | k+1 => max (cover δ d Z k) (min 1 ((d-‖1-Z k‖)/(d-δ)))

theorem cover_unit (δ d : ℝ) (Z : ℕ → ℂ) (k : ℕ) :
    0 ≤ cover δ d Z k ∧ cover δ d Z k ≤ 1 := by
  induction k with
  | zero => simp [cover]
  | succ k ih => exact ⟨le_max_of_le_left ih.1,max_le ih.2 (min_le_left _ _)⟩

theorem cover_low {δ d : ℝ} (hd : δ < d) {Z : ℕ → ℂ} {k : ℕ}
    (h : ∀ i < k, d ≤ ‖1-Z i‖) : cover δ d Z k ≤ 0 := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    exact max_le (ih fun i hi => h i (by omega)) (min_le_of_right_le
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h k (by omega))) (sub_nonneg.mpr hd.le)))

theorem cover_high {δ d : ℝ} (hd : δ < d) {Z : ℕ → ℂ} {k i : ℕ} (hi : i < k)
    (h : ‖1-Z i‖ ≤ δ) : 1 ≤ cover δ d Z k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases H : i = k
    · subst i
      exact le_max_of_le_right (le_min le_rfl
        ((one_le_div (sub_pos.mpr hd)).mpr (by linarith)))
    · exact le_max_of_le_left (ih (by omega))

theorem cover_cont {X : Type*} [TopologicalSpace X] (δ d : ℝ)
    (Z : X → ℕ → ℂ) (hc : ∀ k, Continuous (fun x => Z x k)) (k : ℕ) :
    Continuous (fun x => cover δ d (Z x) k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    exact ih.max (continuous_const.min ((continuous_const.sub
      (continuous_const.sub (hc k)).norm).div_const _))

theorem cover_congr {f g : ℕ → ℂ} (δ d : ℝ) {k : ℕ} (h : ∀ i < k, f i = g i) :
    cover δ d f k = cover δ d g k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [cover,cover,ih (fun i hi => h i (by omega)),h k (by omega)]

variable {n : ℕ}
theorem rotate_cover (hn : 0 < n) (δ d : ℝ) :
    (∫ x : Space n, cover δ d (ratio x) n) =
    ∫ x : Space n, cover δ d (walk x) n := by
  rw [average_all base base_cont _ (cover_cont δ d ratio (ratio_cont hn) n),
    average_all base base_cont _ (cover_cont δ d walk (walk_cont hn) n)]
  apply integral_congr_ae
  filter_upwards with x
  obtain ⟨a,ha⟩ := shifted_walk hn x
  exact (integral_congr_ae (ae_of_all _ (fun t => cover_congr δ d (ha t)))).trans
    (integral_add_left_eq_self (μ := volume) (fun t => cover δ d (walk (base t+x)) n) a)

theorem cover_integral (hn : 0 < n) {δ d : ℝ} (hd : δ < d) :
    (∫ x : Space n, cover δ d (ratio x) n) ≤ volume.real (avoid n d n)ᶜ := by
  rw [rotate_cover hn]
  have hm := (avoid_meas hn d n).compl
  have H (x : Space n) : cover δ d (walk x) n ≤ (avoid n d n)ᶜ.indicator (fun _ => (1:ℝ)) x := by
    by_cases h : x ∈ (avoid n d n)ᶜ
    · rw [Set.indicator_of_mem h]; exact (cover_unit _ _ _ _).2
    · rw [Set.indicator_of_notMem h]
      exact cover_low hd (by simpa [avoid] using h)
  apply (integral_mono (int_cont (cover_cont δ d walk (walk_cont hn) n))
    ((integrable_const _).indicator hm) H).trans
  rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one]

end Bidisc.Angles
end
noncomputable section
namespace Bidisc.Angles
open MeasureTheory AddCircle Filter Topology
open scoped ComplexConjugate

def B (n N : ℕ) (z : ℂ) : ℕ → ℂ
  | 0 => z
  | k+1 => B n N z k * mob (radius n) (z^(N^(k+1)))
def strips (n N : ℕ) (δ : ℝ) : Set Pair := {x | ∃ k < n,
    ‖B n N (phase (x true)) k - B n N (phase (x false)) (n-1-k)‖ < δ}

variable {n : ℕ}
theorem phase_multiple (x : UnitAddCircle) (m : ℕ) : phase (m • x) = phase x ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [succ_nsmul,phase_add,ih,pow_succ]

theorem blade_powers (N : ℕ) (x : Pair) (b : Bool) {k : ℕ} (hk : k ≤ n) :
    blade (powers (n+1) N x) b k = B n N (phase (x b)) k := by
  induction k with
  | zero => simp [blade,coord,slot,powers,B]
  | succ k ih =>
    rw [blade,B,ih (by omega)]
    simp only [coord,powers,slot,min_eq_left hk,phase_multiple]

theorem chord (z w : ℂ) (hw : ‖w‖ = 1) : ‖1-z*conj w‖ = ‖z-w‖ := by
  have E : (1-z*conj w)*w = w-z := by
    rw [sub_mul,one_mul,mul_assoc,mul_comm (conj w),Complex.mul_conj,
      Complex.normSq_eq_norm_sq,hw,one_pow,Complex.ofReal_one,mul_one]
  rw [norm_sub_rev z w,← E,norm_mul,hw,mul_one]

theorem strips_iff (hn : 0 < n) (N : ℕ) (δ : ℝ) (x : Pair) :
    x ∈ strips n N δ ↔ ∃ k < n, ‖1-ratio (powers (n+1) N x) k‖ < δ := by
  apply exists_congr
  intro k
  apply and_congr_right
  intro hk
  rw [ratio,chord _ _ (blade_norm hn _ _ _),blade_powers N x true (by omega : k ≤ n),
    blade_powers N x false (by omega : n-1-k ≤ n)]

theorem strips_open (hn : 0 < n) (N : ℕ) (δ : ℝ) : IsOpen (strips n N δ) := by
  have e : strips n N δ = ⋃ k, ⋃ (_ : k < n),
      {x | ‖1-ratio (powers (n+1) N x) k‖ < δ} := by
    ext x; simp [strips_iff hn]
  rw [e]
  apply isOpen_iUnion
  intro k
  apply isOpen_iUnion
  intro _
  exact isOpen_lt (continuous_const.sub ((ratio_cont hn k).comp (powers_cont _ _))).norm
    continuous_const

theorem strips_le (hn : 0 < n) (N : ℕ) {δ d : ℝ} (hd : δ < d) :
    volume.real (strips n N δ) ≤ ∫ x, cover δ d (ratio (powers (n+1) N x)) n := by
  have hm := (strips_open hn N δ).measurableSet
  have H (x : Pair) : (strips n N δ).indicator (fun _ => (1:ℝ)) x ≤
      cover δ d (ratio (powers (n+1) N x)) n := by
    by_cases h : x ∈ strips n N δ
    · rw [Set.indicator_of_mem h]
      obtain ⟨k,hk,hz⟩ := (strips_iff hn N δ x).mp h
      exact cover_high hd hk hz.le
    · rw [Set.indicator_of_notMem h]
      exact (cover_unit _ _ _ _).1
  have I := integral_mono (μ := volume) ((integrable_const _).indicator hm)
    (int_cont ((cover_cont δ d ratio (ratio_cont hn) n).comp (powers_cont _ _))) H
  rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one] at I
  exact I

theorem strip_area (hn : 0 < n) {δ A : ℝ} (hd : 0 < δ) (hd' : δ < 1)
    (hA : (Real.log 2 + 1) / Real.log (2/δ) < A) :
    ∀ᶠ N : ℕ in atTop, volume.real (strips n N δ) < A := by
  have hl : 0 < Real.log (2/δ) := Real.log_pos ((one_lt_div hd).mpr (by linarith))
  have C : ContinuousAt (fun e : ℝ => (Real.log 2+1)/Real.log (2/e)) δ :=
    continuousAt_const.div ((continuousAt_const.div continuousAt_id hd.ne').log
      (by change 2/δ ≠ 0; positivity)) hl.ne'
  have hevent : ∀ᶠ e in 𝓝[>] δ, δ < e ∧ e < 1 ∧ (Real.log 2+1)/Real.log (2/e) < A := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd'),
      mem_nhdsWithin_of_mem_nhds (C (gt_mem_nhds hA))] with e h1 h2 h3
    exact ⟨h1,h2,h3⟩
  obtain ⟨e,he,hg,ha⟩ := hevent.exists
  obtain ⟨d,h₁,h₂⟩ := exists_between (show δ < e from he)
  have he' : 0 < e := by linarith
  have ht := haar_real _ (cover_cont δ d ratio (ratio_cont hn) n)
  have hb : (∫ x : Space n, cover δ d (ratio x) n) < A := by
    apply lt_of_le_of_lt (cover_integral hn h₁)
    apply lt_of_le_of_lt _ ha
    rw [le_div_iff₀ (Real.log_pos ((one_lt_div he').mpr (by linarith : e < 2))),mul_comm]
    exact walk_bound hn (hd.trans h₁) h₂ hg
  filter_upwards [ht.eventually (gt_mem_nhds hb)] with N hN
  exact lt_of_le_of_lt (strips_le hn N h₁) hN

end Bidisc.Angles
end
noncomputable section
namespace Bidisc.Angles
open MeasureTheory AddCircle Filter Topology
open scoped ComplexConjugate
open Finset
def K (n : ℕ) (z w : ℂ) : ℂ := (n:ℂ)⁻¹ * ∑ i ∈ range n, z^i * w^(n-1-i)
theorem K_cont {X : Type*} [TopologicalSpace X] (n : ℕ) {z w : X → ℂ}
    (hz : Continuous z) (hw : Continuous w) : Continuous (fun x => K n (z x) (w x)) := by
  unfold K; fun_prop

variable {n : ℕ}
theorem K_le (hn : 0 < n) {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖K n z w‖ ≤ 1 := by
  rw [K,norm_mul,norm_inv,Complex.norm_natCast]
  rw [inv_mul_le_iff₀ (by positivity : 0 < (n:ℝ)),mul_one]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i ∈ range n, (1:ℝ) := by
      apply sum_le_sum
      intro i _
      rw [norm_mul,norm_pow,norm_pow]
      exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hz)
        (by positivity) (pow_le_one₀ (norm_nonneg _) hw)
    _ = _ := by simp

theorem K_far (hn : 0 < n) {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    {δ : ℝ} (hd : 0 < δ) (far : δ ≤ ‖z-w‖) : ‖K n z w‖ ≤ 2/(n*δ) := by
  rw [le_div_iff₀ (by positivity),K,norm_mul,norm_inv,Complex.norm_natCast]
  have H := norm_sub_le (z^n) (w^n)
  rw [norm_pow,norm_pow,← geom_sum₂_mul,norm_mul] at H
  rw [mul_mul_mul_comm,inv_mul_cancel₀ (by positivity : (n:ℝ) ≠ 0),one_mul]
  apply (mul_le_mul_of_nonneg_left far (norm_nonneg _)).trans
  linarith [pow_le_one₀ (norm_nonneg _) hz (n := n),pow_le_one₀ (norm_nonneg _) hw (n := n)]

def density (x : Space n) (i : ℕ) := K n (blade x true i) (blade x false (n-1-i))
def summand (x : Space n) (i : ℕ) :=
  coord true (i+1) x * coord false (n-i) x * density x i ^ 2
def boundary (x : Space n) := ∑ i ∈ range n, summand x i

theorem density_cont (hn : 0 < n) (i : ℕ) : Continuous (fun x : Space n => density x i) :=
  K_cont n (blade_cont hn _ _) (blade_cont hn _ _)
theorem summand_cont (hn : 0 < n) (i : ℕ) : Continuous (fun x : Space n => summand x i) :=
  ((coord_cont _ _).mul (coord_cont _ _)).mul ((density_cont hn i).pow 2)
theorem boundary_cont (hn : 0 < n) : Continuous (boundary (n := n)) :=
  continuous_finsetSum _ (fun i _ => summand_cont hn i)
theorem summand_norm (x : Space n) (i : ℕ) : ‖summand x i‖ = ‖density x i‖^2 := by
  simp [summand,norm_mul,norm_pow]

theorem density_le (hn : 0 < n) (x : Space n) (i : ℕ) : ‖density x i‖ ≤ 1 :=
  K_le hn (blade_norm hn _ _ _).le (blade_norm hn _ _ _).le

theorem boundary_far (hn : 0 < n) (N : ℕ) {δ : ℝ} (hd : 0 < δ) {x : Pair}
    (h : x ∉ strips n N δ) : ‖boundary (powers (n+1) N x)‖ ≤ 4/(n*δ^2) := by
  unfold boundary
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i ∈ range n, (2/((n:ℝ)*δ))^2 := by
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      rw [summand_norm]
      apply pow_le_pow_left₀ (norm_nonneg _)
      apply K_far hn (blade_norm hn _ _ _).le (blade_norm hn _ _ _).le hd
      rw [blade_powers N x true hi'.le,blade_powers N x false (by omega : n-1-i ≤ n)]
      exact le_of_not_gt (fun e => h ⟨i,hi',e⟩)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; field_simp; ring

end Bidisc.Angles
end
noncomputable section
namespace Bidisc.Angles
open MeasureTheory AddCircle Filter Topology
open scoped ComplexConjugate
open Finset
theorem phase_mean (k : ℕ) (h : k ≠ 0) : (∫ t, phase t ^ k) = 0 := by
  simpa only [zero_pow h] using mean_value (fun z => z^k)
    (differentiableOn_id.pow _)

theorem cross_phase (i j : ℕ) (h : j < i) :
    (∫ t, phase t ^ i * conj (phase t ^ j)) = 0 := by
  have E (t : UnitAddCircle) : phase t ^ i * conj (phase t ^ j) = phase t^(i-j) := by
    conv_lhs => lhs; rw [← Nat.sub_add_cancel h.le,pow_add]
    rw [mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,phase_norm,one_pow,
      one_pow,Complex.ofReal_one,mul_one]
  simp_rw [E]
  exact phase_mean _ (by omega)

variable {X : Type*} [TopologicalSpace X] [MeasureSpace X] [OpensMeasurableSpace X]
    [CompactSpace X] [IsProbabilityMeasure (volume : Measure X)]
theorem energy_sum (n : ℕ) (f : ℕ → X → ℂ) (hc : ∀ i, Continuous (f i))
    (orth : ∀ i < n, ∀ j < i, (∫ x, f i x * conj (f j x)) = 0) :
    (∫ x, ‖∑ i ∈ range n, f i x‖^2) = ∑ i ∈ range n, ∫ x, ‖f i x‖^2 := by
  have H (i j : ℕ) : Integrable (fun x => f i x * conj (f j x)) :=
    int_cont ((hc i).mul (continuous_star.comp (hc j)))
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_sum]
  simp only [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sum,sum_mul]
  simp only [mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => H i j))]
  apply sum_congr rfl
  intro i hi
  rw [integral_finsetSum _ (fun j _ => H i j),sum_eq_single i]
  · rw [← integral_complex_ofReal]
    simp only [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  · intro j hj ne
    rcases lt_or_gt_of_ne ne with h|h
    · exact orth i (mem_range.mp hi) j h
    · have h' := congrArg (starRingEnd ℂ) (orth j (mem_range.mp hj) i h)
      rw [← integral_conj,map_zero] at h'
      simpa only [map_mul,starRingEnd_self_apply,mul_comm] using h'
  · exact fun h => (h hi).elim

theorem poly_energy (n : ℕ) (c : ℕ → ℂ) :
    (∫ t, ‖∑ i ∈ range n, c i * phase t ^ i‖^2) = ∑ i ∈ range n, ‖c i‖^2 := by
  rw [energy_sum n (fun i t => c i * phase t ^ i) (fun _ => by exact continuous_const.mul (phase_cont.pow _))]
  · simp [norm_mul,norm_pow]
  · intro i _ j h
    simp only [map_mul,mul_mul_mul_comm (c i) _ (conj (c j))]
    rw [integral_const_mul,cross_phase i j h,mul_zero]

theorem K_energy {n : ℕ} (hn : 0 < n) {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    (∫ t, ‖K n (phase t * z) w‖^2) = (n:ℝ)⁻¹ := by
  let c (i : ℕ) := (n:ℂ)⁻¹ * (z^i*w^(n-1-i))
  have E (t : UnitAddCircle) :
      K n (phase t * z) w = ∑ i ∈ range n, c i * phase t ^ i := by
    rw [K,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_pow]
    unfold c
    ring
  simp_rw [E]
  rw [poly_energy]
  simp only [c,norm_mul,norm_inv,Complex.norm_natCast,norm_pow,hz,hw,one_pow,one_mul,mul_one,
    sum_const,card_range,nsmul_eq_mul]
  field_simp

end Bidisc.Angles
end
noncomputable section
namespace Bidisc.Angles
open MeasureTheory AddCircle Filter Topology
open scoped ComplexConjugate
open Finset
variable {n : ℕ}

theorem blade_base (hn : 0 < n) (x : Space n) (b : Bool) (t : UnitAddCircle) (i : ℕ) :
    blade (base t + x) b i = (if b = true then phase t else 1) * blade x b i := by
  induction i with
  | zero => cases b <;> simp [blade,coord,base,slot,phase_add]
  | succ i ih =>
    rw [blade,ih,blade,mul_assoc]
    have h : min (i+1) n ≠ 0 := by omega
    simp [coord,base,slot,h]

theorem density_energy (hn : 0 < n) (i : ℕ) :
    (∫ x : Space n, ‖density x i‖^2) = (n:ℝ)⁻¹ := by
  rw [average_all base base_cont (fun x => ‖density x i‖^2) ((density_cont hn i).norm.pow 2)]
  have H (x : Space n) : (∫ t, ‖density (base t+x) i‖^2) = (n:ℝ)⁻¹ := by
    simp only [density,blade_base hn,if_true,Bool.false_eq_true,if_false,one_mul]
    exact K_energy hn (blade_norm hn _ _ _) (blade_norm hn _ _ _)
  simp_rw [H]
  simp

def rotateAt (i : ℕ) (t : UnitAddCircle) : Space n :=
  fun p => if p.1 = true ∧ p.2.val = i+1 then t else 0

theorem blade_rotate {i k : ℕ} (_hi : i < n) (x : Space n) (t : UnitAddCircle)
    (b : Bool) (hk : b = false ∨ k ≤ i) :
    blade (rotateAt i t + x) b k = blade x b k := by
  induction k with
  | zero => simp [blade,coord,rotateAt,slot]
  | succ k ih =>
    rw [blade,ih (hk.imp_right (by omega)),blade]
    rcases hk with rfl|hk
    · simp [coord,rotateAt]
    · have h : min (k+1) n ≠ i+1 := by omega
      simp [coord,rotateAt,slot,h]

theorem summand_rotate {i j : ℕ} (hi : i < n) (x : Space n) (t : UnitAddCircle)
    (hj : j ≤ i) : summand (rotateAt i t + x) j =
      (if j = i then phase t else 1) * summand x j := by
  unfold summand density
  rw [blade_rotate hi x t true (Or.inr hj),blade_rotate hi x t false (Or.inl rfl)]
  have h : min (j+1) n = j+1 := by omega
  by_cases e : j = i
  · simp [coord,rotateAt,slot,h,phase_add,e,show min (i+1) n = i+1 by omega,mul_assoc]
  · simp [coord,rotateAt,slot,h,e]

theorem orthogonal_terms {i j : ℕ} (hi : i < n) (hj : j < i) :
    (∫ x : Space n, summand x i * conj (summand x j)) = 0 := by
  obtain ⟨t,ht⟩ := phase_onto (-1) (by simp)
  have H := integral_add_left_eq_self (μ := volume)
    (fun x : Space n => summand x i * conj (summand x j)) (rotateAt i t)
  simp only [summand_rotate hi _ t le_rfl,summand_rotate hi _ t hj.le,if_true,
    if_neg hj.ne,ht,neg_one_mul,one_mul,neg_mul,integral_neg] at H
  linear_combination -H/2

theorem boundary_energy (hn : 0 < n) : (∫ x : Space n, ‖boundary x‖^2) ≤ 1 := by
  unfold boundary
  rw [energy_sum n (fun i (x : Space n) => summand x i) (summand_cont hn)
    (fun _ hi _ hj => orthogonal_terms hi hj)]
  calc
    _ ≤ ∑ _i ∈ range n, (n:ℝ)⁻¹ := by
      apply sum_le_sum
      intro i _
      rw [← density_energy hn i]
      apply integral_mono (int_cont ((summand_cont hn i).norm.pow 2))
        (int_cont ((density_cont hn i).norm.pow 2))
      intro x
      simp only [summand_norm]
      exact pow_le_of_le_one (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (density_le hn _ _)) (by decide)
    _ = _ := by
      rw [sum_const,card_range,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]

end Bidisc.Angles
end
noncomputable section
namespace Bidisc.Angles
open MeasureTheory AddCircle Filter Topology
open scoped ComplexConjugate
open Finset
def F (n N : ℕ) (z w : ℂ) :=
  ∑ i ∈ range n, z^(N^(i+1)) * w^(N^(n-i)) *
    K n (B n N z i) (B n N w (n-1-i)) ^ 2
def traceF (n N : ℕ) (x : Pair) := F n N (phase (x true)) (phase (x false))

variable {n : ℕ}
theorem boundary_eq (n N : ℕ) (x : Pair) : boundary (powers (n+1) N x) = traceF n N x := by
  unfold boundary traceF F
  apply sum_congr rfl
  intro i hi
  have H := mem_range.mp hi
  rw [summand,density,blade_powers N x true H.le,
    blade_powers N x false (by omega : n-1-i ≤ n)]
  simp only [coord,powers,slot,min_eq_left (show i+1 ≤ n by omega),
    min_eq_left (show n-i ≤ n by omega),phase_multiple]

theorem trace_cont (hn : 0 < n) (N : ℕ) : Continuous (traceF n N) := by
  simp_rw [show traceF n N = boundary ∘ powers (n+1) N from funext (fun x => (boundary_eq n N x).symm)]
  exact (boundary_cont hn).comp (powers_cont _ _)

theorem trace_square (hn : 0 < n) :
    ∀ᶠ N : ℕ in atTop, (∫ x, ‖traceF n N x‖^2) < 2 := by
  have H := haar_real _ ((boundary_cont hn).norm.pow 2)
  have ht := H.eventually (gt_mem_nhds ((boundary_energy hn).trans_lt (by norm_num : (1:ℝ) < 2)))
  simpa only [Pi.pow_apply,boundary_eq,Set.mem_Iio] using ht

theorem trace_bound (hn : 0 < n) (N : ℕ) {δ t : ℝ} (hd : 0 < δ) (ht : 0 < t) :
    (∫ x, ‖traceF n N x‖) ≤ t*(∫ x, ‖traceF n N x‖^2) +
      volume.real (strips n N δ) * t⁻¹ + 4/(n*δ^2) := by
  have hm := (strips_open hn N δ).measurableSet
  have hc := (trace_cont hn N).norm
  have H (x : Pair) : ‖traceF n N x‖ ≤ t*‖traceF n N x‖^2 +
      (strips n N δ).indicator (fun _ => t⁻¹) x + 4/(n*δ^2) := by
    by_cases h : x ∈ strips n N δ
    · rw [Set.indicator_of_mem h]
      apply le_add_of_le_of_nonneg _ (by positivity)
      apply le_of_mul_le_mul_left _ ht
      rw [mul_add,mul_inv_cancel₀ ht.ne']
      nlinarith only [sq_nonneg (t*‖traceF n N x‖-1),sq_nonneg (t*‖traceF n N x‖)]
    · rw [Set.indicator_of_notMem h,add_zero,← boundary_eq]
      exact le_add_of_nonneg_of_le (by positivity) (boundary_far hn N hd h)
  have H₁ : Integrable (fun x => t*‖traceF n N x‖^2) := (int_cont (hc.pow 2)).const_mul _
  have H₂ := (integrable_const (μ := (volume : Measure Pair)) t⁻¹).indicator hm
  have J := integral_mono (int_cont hc) ((H₁.add H₂).add (integrable_const _)) H
  erw [integral_add (H₁.add H₂) (integrable_const _)] at J
  simp only [Pi.add_apply] at J
  erw [integral_add H₁ H₂,integral_indicator hm,integral_const_mul,setIntegral_const,integral_const,
    smul_eq_mul,smul_eq_mul,probReal_univ,one_mul] at J
  exact J

theorem small_tests {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      volume.real (strips n N δ) < ε ∧ (∫ x, ‖traceF n N x‖) < ε ∧
        (∫ x, ‖traceF n N x‖^2) < 2 := by
  let t := ε/4
  have ht : 0 < t := by unfold t; positivity
  let A := min ε (t^2)
  have ha : 0 < A := by unfold A; positivity
  let δ := Real.exp (-((Real.log 2+1)/A))
  have L : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd : 0 < δ := Real.exp_pos _
  have hd' : δ < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have eq : Real.log (2/δ) = Real.log 2 + (Real.log 2+1)/A := by
    rw [Real.log_div (by norm_num) hd.ne']; unfold δ; rw [Real.log_exp,sub_neg_eq_add]
  have hA : (Real.log 2+1)/Real.log (2/δ) < A := by
    rw [eq,div_lt_iff₀ (by positivity),mul_add,mul_div_cancel₀ _ ha.ne']
    linarith [mul_pos ha L]
  refine ⟨δ,hd,hd',?_⟩
  filter_upwards [eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (4/(t*δ^2)))] with n hn hn'
  filter_upwards [strip_area hn hd hd' hA,trace_square hn] with N hN h₂
  refine ⟨hN.trans_le (min_le_left _ _),?_,h₂⟩
  have h₃ : volume.real (strips n N δ)*t⁻¹ < t := by
    rw [← div_eq_mul_inv,div_lt_iff₀ ht,← sq]
    exact hN.trans_le (min_le_right _ _)
  have h₄ : 4/((n:ℝ)*δ^2) < t := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hn'
    linarith only [hn']
  apply lt_of_le_of_lt (trace_bound hn N hd ht)
  linarith only [mul_lt_mul_of_pos_left h₂ ht,h₃,h₄,show ε=4*t by unfold t;ring]

end Bidisc.Angles
end
noncomputable section
namespace Bidisc.Angles
open MeasureTheory AddCircle Filter Topology
open scoped ComplexConjugate
open Finset
def D (n : ℕ) (z : ℂ) : ℂ := (n:ℂ)⁻¹ * ∑ i ∈ range n, z^i
theorem D_cont (n : ℕ) : Continuous (D n) := by unfold D; fun_prop

theorem K_norm_ratio (n : ℕ) (z w : ℂ) (hw : ‖w‖ = 1) : ‖K n z w‖ = ‖D n (z*conj w)‖ := by
  have E : K n z w = D n (z*conj w) * w^(n-1) := by
    rw [K,D,mul_assoc,sum_mul]
    congr 1
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [mul_pow,mul_assoc]
    conv_rhs => rhs; rhs; rw [← Nat.add_sub_of_le (by omega : i ≤ n-1),pow_add]
    rw [← mul_assoc (conj w ^ i),← mul_pow (conj w),mul_comm (conj w),Complex.mul_conj,Complex.normSq_eq_norm_sq,
      hw,one_pow,Complex.ofReal_one,one_pow,one_mul]
  rw [E,norm_mul,norm_pow,hw,one_pow,mul_one]

variable {X : Type*} [TopologicalSpace X] [MeasureSpace X] [OpensMeasurableSpace X]
    [CompactSpace X] [IsProbabilityMeasure (volume : Measure X)]
structure Uniform (Z : X → ℂ) : Prop where
  cont : Continuous Z
  unit : ∀ x, ‖Z x‖ = 1
  moment : ∀ k : ℕ, k ≠ 0 → (∫ x, Z x ^ k) = 0

variable {Z : X → ℂ} (h : Uniform Z)
include h
omit [OpensMeasurableSpace X] [CompactSpace X] [IsProbabilityMeasure (volume : Measure X)] in
theorem orth_moment {i j : ℕ} (hj : j < i) :
    (∫ x, Z x ^ i * conj (Z x ^ j)) = 0 := by
  have E (x : X) : Z x ^ i * conj (Z x ^ j) = Z x^(i-j) := by
    conv_lhs => lhs; rw [← Nat.sub_add_cancel hj.le,pow_add]
    rw [mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,h.unit,one_pow,
      one_pow,Complex.ofReal_one,mul_one]
  simp_rw [E]
  exact h.moment _ (by omega)

theorem D_energy {n : ℕ} (hn : 0 < n) :
    (∫ x, ‖D n (Z x)‖^2) = (n:ℝ)⁻¹ := by
  simp only [D,norm_mul,mul_pow,integral_const_mul,norm_inv,Complex.norm_natCast]
  rw [energy_sum n (fun i x => Z x^i) (fun i => h.cont.pow i) (fun _ _ _ hij => orth_moment h hij)]
  simp [norm_pow,h.unit]
  field_simp

theorem reproduces {i m : ℕ} (hi : i < m) :
    (∫ x, Z x ^ i * conj (D m (Z x))) = (m:ℂ)⁻¹ := by
  simp only [D,map_mul,map_inv₀,map_natCast,map_sum,mul_left_comm (Z _^i) (m:ℂ)⁻¹,
    integral_const_mul]
  simp only [mul_sum]
  have C (j : ℕ) : Integrable (fun x => Z x^i * conj (Z x^j)) :=
    int_cont ((h.cont.pow i).mul (continuous_star.comp (h.cont.pow j)))
  rw [integral_finsetSum _ (fun j _ => C j),sum_eq_single i]
  · simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,h.unit,one_pow]
    simp
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with H|H
    · exact orth_moment h H
    · have h' := congrArg (starRingEnd ℂ) (orth_moment h H)
      rw [← integral_conj,map_zero] at h'
      simpa only [map_mul,starRingEnd_self_apply,mul_comm] using h'
  · exact fun H => (H (mem_range.mpr hi)).elim

theorem reproduce_square {n : ℕ} (hn : 0 < n) :
    (∫ x, D n (Z x)^2 * conj (D (2*n) (Z x))) = ((2*n:ℕ):ℂ)⁻¹ := by
  let G (i j : ℕ) (x : X) := Z x^(i+j) * conj (D (2*n) (Z x))
  have C (i j : ℕ) : Integrable (G i j) :=
    int_cont ((h.cont.pow _).mul (continuous_star.comp ((D_cont _).comp h.cont)))
  have E (x : X) : D n (Z x)^2 * conj (D (2*n) (Z x)) =
      (n:ℂ)⁻¹ ^ 2 * ∑ i ∈ range n, ∑ j ∈ range n, G i j x := by
    conv_lhs => lhs; rw [D,mul_pow,sq (∑ i ∈ range n, Z x ^ i)]
    rw [mul_assoc,sum_mul,sum_mul]
    simp only [G,mul_sum,sum_mul,pow_add]
  simp_rw [E]
  rw [integral_const_mul,integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ (fun j _ => C i j))]
  have H (i : ℕ) (hi : i ∈ range n) :
      (∫ x, ∑ j ∈ range n, G i j x) = ∑ _j ∈ range n, ((2*n:ℕ):ℂ)⁻¹ := by
    rw [integral_finsetSum _ (fun j _ => C i j)]
    apply sum_congr rfl
    intro j hj
    exact reproduces h (i := i+j) (by have := mem_range.mp hi; have := mem_range.mp hj; omega)
  rw [sum_congr rfl H]
  simp only [sum_const,card_range,nsmul_eq_mul]
  rw [← mul_assoc (n:ℂ) (n:ℂ), ← sq, inv_pow, ← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hn.ne')),one_mul]
end Bidisc.Angles
end
noncomputable section
namespace Bidisc.Angles
open MeasureTheory AddCircle Filter Topology
open scoped ComplexConjugate

variable {X : Type*} [TopologicalSpace X] [MeasureSpace X] [OpensMeasurableSpace X]
    [CompactSpace X] [IsProbabilityMeasure (volume : Measure X)]
theorem fourth {Z : X → ℂ} (h : Uniform Z) {n : ℕ} (hn : 0 < n) :
    (2*(n:ℝ))⁻¹ ≤ ∫ x, ‖D n (Z x)‖^4 := by
  let f (x : X) := D n (Z x)
  let g (x : X) := D (2*n) (Z x)
  have hc : Continuous f := (D_cont _).comp h.cont
  have hd : Continuous g := (D_cont _).comp h.cont
  have H := norm_integral_le_integral_norm (μ := volume) (fun x => f x ^ 2 * conj (g x))
  have C : Integrable (fun x => ‖f x ^ 2 * conj (g x)‖) :=
    int_cont (((hc.pow 2).mul (continuous_star.comp hd)).norm)
  have P (x : X) : ‖f x ^ 2 * conj (g x)‖ ≤ (‖f x‖^4+‖g x‖^2)/2 := by
    rw [norm_mul,norm_pow,RCLike.norm_conj]
    nlinarith only [sq_nonneg (‖f x‖^2-‖g x‖)]
  have I := H.trans (integral_mono C (int_cont
    (((hc.norm.pow 4).add (hd.norm.pow 2)).div_const (2:ℝ))) P)
  rw [integral_div] at I
  simp only [Pi.add_apply,Pi.pow_apply] at I
  erw [integral_add (int_cont (hc.norm.pow 4)) (int_cont (hd.norm.pow 2))] at I
  simp only [Pi.pow_apply] at I
  unfold f g at I
  rw [reproduce_square h hn,D_energy h (by omega : 0 < 2*n),norm_inv,Complex.norm_natCast,
    Nat.cast_mul,Nat.cast_ofNat] at I
  linarith only [I]

variable {n : ℕ}
theorem B_unit (hn : 0 < n) (N : ℕ) {z : ℂ} (hz : ‖z‖ = 1) (k : ℕ) :
    ‖B n N z k‖ = 1 := by
  induction k with
  | zero => exact hz
  | succ k ih =>
    rw [B,norm_mul,ih,one_mul,mob_norm (radius_pos n).le (radius_lt hn) (by simp [norm_pow,hz])]

theorem B_le (hn : 0 < n) (N : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) (k : ℕ) :
    ‖B n N z k‖ ≤ 1 := by
  induction k with
  | zero => exact hz
  | succ k ih =>
    rw [B,norm_mul]
    exact mul_le_one₀ ih (norm_nonneg _)
      (mob_le (radius_pos n).le (radius_lt hn) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz))

theorem B_diff (hn : 0 < n) (N k : ℕ) :
    DifferentiableOn ℂ (fun z => B n N z k) disc := by
  induction k with
  | zero => exact differentiableOn_id
  | succ k ih =>
    simp only [B]
    apply ih.mul
    apply DifferentiableOn.div
    · fun_prop
    · fun_prop
    · intro z hz
      exact den_ne (radius_pos n).le (radius_lt hn)
        (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (disc_norm hz))
theorem B_zero (n N k : ℕ) : B n N 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [B,ih,zero_mul]
theorem B_cont (hn : 0 < n) (N k : ℕ) {Y : Type*} [TopologicalSpace Y] {z : Y → ℂ}
    (hc : Continuous z) (hu : ∀ y, ‖z y‖ ≤ 1) : Continuous (fun y => B n N (z y) k) :=
  (B_diff hn N k).continuousOn.comp_continuous hc (fun y => by
    simpa [disc,Metric.mem_closedBall] using hu y)

end Bidisc.Angles
end
noncomputable section
namespace Bidisc.Angles
open MeasureTheory AddCircle Filter Topology
open scoped ComplexConjugate

variable {n : ℕ}

def angle (n N i : ℕ) (x : Pair) :=
  B n N (phase (x true)) i * conj (B n N (phase (x false)) (n-1-i))
def weight (n N i : ℕ) (x : Pair) :=
  ‖K n (B n N (phase (x true)) i) (B n N (phase (x false)) (n-1-i))‖^2

theorem uniform_angle (hn : 0 < n) (N i : ℕ) : Uniform (angle n N i) := by
  have H (b : Bool) (k : ℕ) : Continuous (fun x : Pair => B n N (phase (x b)) k) :=
    B_cont hn N k (phase_cont.comp (continuous_apply b)) (fun x => (phase_norm _).le)
  have hc : Continuous (angle n N i) := (H true i).mul (continuous_star.comp (H false _))
  refine ⟨hc,fun x => ?_,fun k hk => ?_⟩
  · simp [angle,norm_mul,B_unit hn N (phase_norm _)]
  let v (t : UnitAddCircle) : Pair := fun b => if b then t else 0
  have hv : Continuous v := by
    apply continuous_pi
    intro b
    cases b <;> simp [v,continuous_const,continuous_id']
  let g (t : UnitAddCircle) (x : Pair) := angle n N i (v t+x) ^ k
  have key (x : Pair) : (∫ t, g t x) = 0 := by
    let a := phase (x true)
    let w := conj (B n N (phase (x false)) (n-1-i))
    have hu : ‖a‖ = 1 := phase_norm _
    have hd : DifferentiableOn ℂ (fun z => B n N (z*a) i) disc :=
      (B_diff hn N i).comp (differentiableOn_id.mul_const a) (by
        intro z hz
        simpa [disc,Metric.mem_closedBall,norm_mul,hu] using disc_norm hz)
    have E := mean_value (fun z => (B n N (z*a) i*w)^k) ((hd.mul_const w).pow k)
    simpa [g,v,angle,phase_add,a,w,B_zero,zero_pow hk] using E
  have C : Continuous (Function.uncurry g) :=
    (hc.comp ((hv.comp continuous_fst).add continuous_snd)).pow k
  have E := integral_integral_swap (μ := volume) (ν := volume) (f := g) (int_cont C)
  have R (t : UnitAddCircle) : (∫ x, g t x) = ∫ x, angle n N i x ^ k :=
    integral_add_left_eq_self (μ := volume) (fun x => angle n N i x ^ k) (v t)
  simpa only [R,key,integral_const,probReal_univ,one_smul] using E

theorem weight_eq (hn : 0 < n) (N i : ℕ) (x : Pair) :
    weight n N i x = ‖D n (angle n N i x)‖^2 := by
  rw [weight,K_norm_ratio _ _ _ (B_unit hn _ (phase_norm _) _),angle]

theorem weight_cont (hn : 0 < n) (N i : ℕ) : Continuous (weight n N i) := by
  have E : weight n N i = fun x => ‖D n (angle n N i x)‖^2 := funext (weight_eq hn N i)
  rw [E]
  exact ((D_cont _).comp (uniform_angle hn N i).cont).norm.pow 2

theorem torus_mass (hn : 0 < n) (N i : ℕ) :
    (∫ x, weight n N i x) = (n:ℝ)⁻¹ := by
  simp_rw [weight_eq hn]
  exact D_energy (uniform_angle hn N i) hn

theorem torus_lower (hn : 0 < n) (N i : ℕ) :
    (2*(n:ℝ))⁻¹ ≤ ∫ x, (weight n N i x)^2 := by
  simp_rw [weight_eq hn,← pow_mul]
  exact fourth (uniform_angle hn N i) hn

end Bidisc.Angles
end
noncomputable section
namespace Bidisc.Angles
open MeasureTheory AddCircle Filter Topology
open scoped ComplexConjugate

variable {n : ℕ}
def rho (N a : ℕ) := Real.exp (-1/(N:ℝ)^a)
def shrink (t : ℝ) (a : ℕ) : ℂ := (Real.exp (-(|t|^a)) : ℂ)
def radialB (b : Bool) (a : ℕ) (t : ℝ) (x : Space n) : ℕ → ℂ
  | 0 => shrink t a * coord b 0 x
  | j+1 => radialB b a t x j * mob (radius n)
      (shrink t (a-(j+1)) * coord b (j+1) x)
def radialWeight (i : ℕ) (t : ℝ) (x : Space n) :=
  ‖K n (radialB true (i+1) t x i) (radialB false (n-i) t x (n-1-i))‖^2

theorem shrink_cont (a : ℕ) : Continuous (fun t => shrink t a) := by
  unfold shrink; fun_prop
theorem shrink_le (t : ℝ) (a : ℕ) : ‖shrink t a‖ ≤ 1 := by
  rw [shrink,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (by simp)

theorem radial_cont (hn : 0 < n) (b : Bool) (a k : ℕ) :
    Continuous (fun p : ℝ × Space n => radialB b a p.1 p.2 k) := by
  induction k with
  | zero => exact ((shrink_cont _).comp continuous_fst).mul ((coord_cont _ _).comp continuous_snd)
  | succ k ih =>
    simp only [radialB,mob]
    have hq : Continuous (fun p : ℝ × Space n => shrink p.1 (a-(k+1)) * coord b (k+1) p.2) :=
      ((shrink_cont _).comp continuous_fst).mul ((coord_cont _ _).comp continuous_snd)
    refine ih.mul (Continuous.div (continuous_const.add hq) (continuous_const.add (continuous_const.mul hq)) ?_)
    intro p
    exact den_ne (radius_pos n).le (radius_lt hn)
      (by rw [norm_mul,coord_norm,mul_one]; exact shrink_le _ _)

theorem radial_zero (b : Bool) (x : Space n) {k a : ℕ} (h : k < a) :
    radialB b a 0 x k = blade x b k := by
  induction k with
  | zero => simp [radialB,blade,shrink,zero_pow (show a ≠ 0 by omega)]
  | succ k ih =>
    rw [radialB,blade,ih (by omega)]
    simp [shrink,zero_pow (show a-(k+1) ≠ 0 by omega)]

theorem rho_match {N a k : ℕ} (hN : 0 < N) (hk : k ≤ a) :
    (rho N a:ℂ)^(N^k) = shrink (N:ℝ)⁻¹ (a-k) := by
  rw [rho,← Complex.ofReal_pow,← Real.exp_nat_mul,shrink,abs_of_nonneg (by positivity),
    Nat.cast_pow,inv_pow]
  congr 2
  conv_lhs => rhs; rhs; rw [← Nat.add_sub_of_le hk,pow_add]
  field_simp

theorem radial_actual (b : Bool) (x : Pair) {k a N : ℕ} (hN : 0 < N)
    (hk : k < a) (ha : a ≤ n) :
    radialB b a (N:ℝ)⁻¹ (powers (n+1) N x) k = B n N (rho N a * phase (x b)) k := by
  induction k with
  | zero =>
    have H := rho_match hN (Nat.zero_le a)
    simp only [pow_zero,pow_one,Nat.sub_zero] at H
    rw [radialB,B,← H]
    simp [coord,powers,slot]
  | succ k ih =>
    rw [radialB,B,ih (by omega),mul_pow,rho_match hN hk.le]
    simp only [coord,powers,slot,min_eq_left (by omega : k+1 ≤ n),phase_multiple]

theorem radial_uniform (hn : 0 < n) {i : ℕ} (hi : i < n) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ x : Pair, weight n N i x - ε ≤
      ‖K n (B n N (rho N (i+1) * phase (x true)) i)
        (B n N (rho N (n-i) * phase (x false)) (n-1-i))‖^2 := by
  let G : C(ℝ × Space n,ℝ) :=
    ⟨fun p => radialWeight i p.1 p.2, (K_cont n (radial_cont hn _ _ _)
      (radial_cont hn _ _ _)).norm.pow 2⟩
  have C : Tendsto (fun N : ℕ => G.curry (N:ℝ)⁻¹) atTop (𝓝 (G.curry 0)) :=
    G.curry.continuous.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  filter_upwards [Metric.tendsto_nhds.mp C ε he,eventually_gt_atTop 0] with N h hN
  intro x
  have H := lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist
    (powers (n+1) N x)) h
  change dist (radialWeight i (N:ℝ)⁻¹ (powers (n+1) N x))
    (radialWeight i 0 (powers (n+1) N x)) < ε at H
  unfold radialWeight at H
  rw [radial_actual _ _ hN (Nat.lt_succ_self i) hi,
      radial_actual _ _ hN (by omega : n-1-i < n-i) (by omega),
      radial_zero _ _ (Nat.lt_succ_self i),radial_zero _ _ (by omega : n-1-i < n-i),
      blade_powers N _ true hi.le,blade_powers N _ false (by omega : n-1-i ≤ n),
      Real.dist_eq,abs_lt] at H
  unfold weight
  linarith only [H.1]
end Bidisc.Angles
end
noncomputable section
namespace Bidisc.Angles
open MeasureTheory AddCircle Filter Topology
open scoped ComplexConjugate
open Finset
def point (n N i : ℕ) (x : Pair) : ℂ × ℂ :=
  (rho N (i+1) * phase (x true), rho N (n-i) * phase (x false))

def termF (n N : ℕ) (p : ℂ × ℂ) (j : ℕ) :=
  p.1 ^ (N^(j+1)) * p.2 ^ (N^(n-j)) *
    K n (B n N p.1 j) (B n N p.2 (n-1-j)) ^ 2

theorem rho_norm (N a : ℕ) (z : UnitAddCircle) :
    ‖(rho N a:ℂ) * phase z‖ = rho N a := by
  rw [norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,rho,abs_of_pos (Real.exp_pos _)]
theorem rho_le (N a : ℕ) : rho N a ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
theorem rho_hit {N : ℕ} (hN : 0 < N) (a : ℕ) : (rho N a)^(N^a) = Real.exp (-1) := by
  rw [rho,← Real.exp_nat_mul,Nat.cast_pow,mul_div_cancel₀ _ (by positivity)]
theorem rho_miss {N a b : ℕ} (hN : 0 < N) (h : a < b) :
    (rho N a)^(N^b) ≤ (N:ℝ)⁻¹ := by
  have H := pow_le_pow_of_le_one (show 0 ≤ rho N a from (Real.exp_pos _).le) (rho_le N a)
    (Nat.pow_le_pow_right hN (show a+1 ≤ b from h))
  apply H.trans
  rw [pow_succ,pow_mul,rho_hit hN,← Real.exp_nat_mul,mul_neg_one,Real.exp_neg]
  exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr (by linarith [Real.add_one_le_exp (N:ℝ)])

variable {n N i : ℕ}
theorem small_term (hn : 0 < n) (hN : 0 < N) (hi : i < n) {j : ℕ} (hj : j < n)
    (hne : j ≠ i) (x : Pair) : ‖termF n N (point n N i x) j‖ ≤ (N:ℝ)⁻¹ := by
  have hx : ‖(point n N i x).1‖ ≤ 1 := (rho_norm _ _ _).trans_le (rho_le _ _)
  have hy : ‖(point n N i x).2‖ ≤ 1 := (rho_norm _ _ _).trans_le (rho_le _ _)
  rw [termF,norm_mul,norm_mul,norm_pow,norm_pow,norm_pow]
  apply le_trans (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (norm_nonneg _) (K_le hn (B_le hn _ hx _) (B_le hn _ hy _))))
  rcases lt_or_gt_of_ne hne with h|h
  · apply (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) hx)).trans
    simp only [point,rho_norm]
    exact rho_miss hN (by omega)
  · apply (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hy)).trans
    simp only [point,rho_norm]
    exact rho_miss hN (by omega)

theorem tail_small (hn : 0 < n) (hN : 0 < N) (hi : i < n) (x : Pair) :
    ‖∑ j ∈ (range n).erase i, termF n N (point n N i x) j‖ ≤ (n:ℝ) * (N:ℝ)⁻¹ := by
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun j hj => small_term hn hN hi (mem_range.mp (mem_erase.mp hj).2)
    (mem_erase.mp hj).1 x)).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast
    ((card_le_card (erase_subset i (range n))).trans_eq (card_range n))) (by positivity)

def height := Real.exp (-2) / 16
theorem height_pos : 0 < height := by unfold height; positivity

theorem interior (hn : 0 < n) (hi : i < n) :
    ∀ᶠ N : ℕ in atTop, ∀ x : Pair, 1/4 ≤ weight n N i x →
    height ≤ ‖F n N (point n N i x).1 (point n N i x).2‖ := by
  have T : Tendsto (fun N : ℕ => (n:ℝ) * (N:ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (n:ℝ))
  filter_upwards [radial_uniform hn hi (by norm_num : (0:ℝ) < 1/8),
    T.eventually (gt_mem_nhds height_pos),eventually_gt_atTop 0] with N h ht hN
  intro x hx
  let p := point n N i x
  have H : 2*height ≤ ‖termF n N p i‖ := by
    rw [termF,norm_mul,norm_mul,norm_pow,norm_pow,norm_pow]
    unfold p
    simp only [point,rho_norm,rho_hit hN,← Real.exp_add,show (-1:ℝ)+ -1 = -2 by norm_num]
    unfold height
    have hh := h x
    linarith only [mul_le_mul_of_nonneg_left ((show (1:ℝ)/8 ≤ weight n N i x - 1/8 by linarith).trans hh)
      (Real.exp_pos (-2)).le]
  change height ≤ ‖∑ j ∈ range n, termF n N p j‖
  rw [← add_sum_erase _ _ (mem_range.mpr hi)]
  have e := (tail_small hn hN hi x).trans_lt ht
  change ‖∑ j ∈ (range n).erase i, termF n N p j‖ < height at e
  have l := norm_sub_le (termF n N p i + ∑ j ∈ (range n).erase i, termF n N p j)
    (∑ j ∈ (range n).erase i, termF n N p j)
  rw [add_sub_cancel_right] at l
  linarith only [e,H,l]
end Bidisc.Angles
end
noncomputable section
namespace Bidisc.Angles
open MeasureTheory AddCircle Filter Topology
open scoped ComplexConjugate
open Finset
open scoped ENNReal
abbrev Bidisk := ↥({p : ℂ × ℂ | ‖p.1‖ < 1 ∧ ‖p.2‖ < 1} : Set (ℂ × ℂ))

variable {n N : ℕ}

theorem rho_lt (hN : 0 < N) (a : ℕ) : rho N a < 1 :=
  Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by positivity))

def atRadius (n : ℕ) (hN : 0 < N) (i : ℕ) (x : Pair) : Bidisk :=
  ⟨point n N i x,by simp only [Set.mem_ofPred_eq,point,rho_norm]; exact ⟨rho_lt hN _,rho_lt hN _⟩⟩
theorem atRadius_cont (n : ℕ) (hN : 0 < N) (i : ℕ) : Continuous (atRadius n hN i) := by
  apply Continuous.subtype_mk
  unfold point
  have ht : Continuous (fun x : Pair => phase (x true)) := phase_cont.comp (continuous_apply true)
  have hf : Continuous (fun x : Pair => phase (x false)) := phase_cont.comp (continuous_apply false)
  exact (continuous_const.mul ht).prodMk (continuous_const.mul hf)

def testFun (n N : ℕ) (p : Bidisk) := F n N p.val.1 p.val.2

theorem test_cont (hn : 0 < n) (N : ℕ) : Continuous (testFun n N) := by
  have C₁ : Continuous (fun p : Bidisk => p.val.1) :=
    continuous_fst.comp continuous_subtype_val
  have C₂ : Continuous (fun p : Bidisk => p.val.2) :=
    continuous_snd.comp continuous_subtype_val
  unfold testFun F
  apply continuous_finsetSum
  intro i _
  exact ((C₁.pow _).mul (C₂.pow _)).mul ((K_cont n
    (B_cont hn N i C₁ (fun p => p.property.1.le))
    (B_cont hn N _ C₂ (fun p => p.property.2.le))).pow 2)

def modelMeasure (n : ℕ) (hN : 0 < N) : Measure Bidisk :=
  ∑ i ∈ range n, (volume.withDensity (fun x => ENNReal.ofReal (weight n N i x))).map
    (atRadius n hN i)

theorem weight_nn (n N i : ℕ) (x : Pair) : 0 ≤ weight n N i x := sq_nonneg _
theorem weight_le (hn : 0 < n) (N i : ℕ) (x : Pair) : weight n N i x ≤ 1 :=
  pow_le_one₀ (norm_nonneg _) (K_le hn (B_unit hn _ (phase_norm _) _).le
    (B_unit hn _ (phase_norm _) _).le)

theorem model_apply (hn : 0 < n) (hN : 0 < N) {s : Set Bidisk} (hs : MeasurableSet s) :
    modelMeasure n hN s = ENNReal.ofReal
      (∑ i ∈ range n, ∫ x in (atRadius n hN i) ⁻¹' s, weight n N i x) := by
  rw [modelMeasure,Measure.finsetSum_apply,ENNReal.ofReal_sum_of_nonneg
    (fun i _ => integral_nonneg (weight_nn n N i))]
  apply sum_congr rfl
  intro i _
  have M := (atRadius_cont n hN i).measurable
  rw [Measure.map_apply M hs,withDensity_apply _ (M hs),
    ofReal_integral_eq_lintegral_ofReal (int_cont (weight_cont hn N i))
    (ae_of_all _ (weight_nn n N i))]

theorem model_prob (hn : 0 < n) (hN : 0 < N) : IsProbabilityMeasure (modelMeasure n hN) := by
  constructor
  rw [model_apply hn hN MeasurableSet.univ]
  simp only [Set.preimage_univ,Measure.restrict_univ,torus_mass hn,sum_const,card_range,
    nsmul_eq_mul,mul_inv_cancel₀ (by positivity : (n:ℝ) ≠ 0),ENNReal.ofReal_one]

theorem level_mass (hn : 0 < n) (i : ℕ) {s : Set Pair} (hs : MeasurableSet s)
    (H : ∀ x : Pair, 1/4 ≤ weight n N i x → x ∈ s) :
    1/(4*n:ℝ) ≤ ∫ x in s, weight n N i x := by
  have C := weight_cont hn N i
  have I : Integrable (weight n N i) := int_cont C
  have h (x : Pair) : (weight n N i x)^2 ≤
      (1/4:ℝ) * weight n N i x + s.indicator (weight n N i) x := by
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]
      nlinarith [weight_le hn N i x,weight_nn n N i x]
    · rw [Set.indicator_of_notMem hx]
      have := lt_of_not_ge (mt (H x) hx)
      nlinarith [weight_nn n N i x]
  have h' := (torus_lower hn N i).trans (integral_mono (int_cont (C.pow 2))
    ((I.const_mul _).add (I.indicator hs)) h)
  erw [integral_add (I.const_mul _) (I.indicator hs),integral_const_mul,
    integral_indicator hs,torus_mass hn] at h'
  rw [show (1:ℝ)/(4*n) = (2*(n:ℝ))⁻¹ - 1/4*(n:ℝ)⁻¹ by field_simp; ring]
  linarith only [h']

end Bidisc.Angles
end
noncomputable section
namespace Bidisc.Angles
open MeasureTheory AddCircle Filter Topology
open scoped ComplexConjugate
open Finset
open scoped ENNReal
def largeSet (n N : ℕ) := {p : Bidisk | height ≤ ‖testFun n N p‖}

theorem large_meas {n : ℕ} (hn : 0 < n) (N : ℕ) : MeasurableSet (largeSet n N) :=
  measurableSet_le measurable_const (test_cont hn N).norm.measurable

theorem large_test {n : ℕ} (hn : 0 < n) :
    ∀ᶠ N : ℕ in atTop, ∀ hN : 0 < N,
      ENNReal.ofReal (1/4) ≤ modelMeasure n hN (largeSet n N) := by
  have H : ∀ᶠ N : ℕ in atTop, ∀ i ∈ range n, ∀ x : Pair, 1/4 ≤ weight n N i x →
      height ≤ ‖F n N (point n N i x).1 (point n N i x).2‖ :=
    (eventually_all_finset _).mpr (fun i hi => interior hn (mem_range.mp hi))
  filter_upwards [H] with N h
  intro hN
  rw [model_apply hn hN (large_meas hn N)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = ∑ _i ∈ range n, 1/(4*n:ℝ) := by
      rw [sum_const,card_range,nsmul_eq_mul]; field_simp
    _ ≤ _ := sum_le_sum fun i hi => level_mass hn i
      ((atRadius_cont n hN i).measurable (large_meas hn N)) (h i hi)

theorem finite_tests {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∃ hN : 0 < N,
      IsProbabilityMeasure (modelMeasure n hN) ∧ (∫ x, ‖traceF n N x‖) < ε ∧
      (∫ x, ‖traceF n N x‖^2) < 2 ∧
      ENNReal.ofReal (1/4) ≤ modelMeasure n hN {p | height ≤ ‖testFun n N p‖} := by
  obtain ⟨_,_,_,H⟩ := small_tests he
  filter_upwards [H,eventually_gt_atTop 0] with n ht hn
  filter_upwards [ht,large_test hn,eventually_gt_atTop 0] with N h h₁ hN
  exact ⟨hN,model_prob hn hN,h.2.1,h.2.2,h₁ hN⟩

theorem model_square {n N : ℕ} (hn : 0 < n) (hN : 0 < N) (f : Bidisk → ℂ) (hf : Continuous f) :
    eLpNorm f 2 (modelMeasure n hN) ^ 2 = ENNReal.ofReal
    (∑ i ∈ range n, ∫ x, weight n N i x * ‖f (atRadius n hN i x)‖^2) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp), ENNReal.toReal_ofNat,
    one_div,← ENNReal.rpow_two,ENNReal.rpow_inv_rpow (by norm_num : (2:ℝ) ≠ 0),
    modelMeasure,lintegral_finsetSum_measure,ENNReal.ofReal_sum_of_nonneg (by
      intro i _
      exact integral_nonneg (fun x => mul_nonneg (weight_nn n N i x) (sq_nonneg _)))]
  apply sum_congr rfl
  intro i _
  have M := (atRadius_cont n hN i).measurable
  have C := weight_cont hn N i
  have I := int_cont (μ := volume) (C.mul ((hf.comp (atRadius_cont n hN i)).norm.pow 2))
  have J : Measurable (fun x => ‖f x‖ₑ ^ (2:ℝ)) := by fun_prop
  erw [lintegral_map J M,lintegral_withDensity_eq_lintegral_mul _ C.measurable.ennreal_ofReal (J.comp M)]
  erw [ofReal_integral_eq_lintegral_ofReal I
    (ae_of_all _ (fun x => mul_nonneg (weight_nn n N i x) (sq_nonneg _)))]
  apply lintegral_congr
  intro x
  simp only [Pi.pow_apply,Pi.mul_apply,Function.comp_apply,ENNReal.ofReal_mul (weight_nn n N i x),
    ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,ENNReal.rpow_two]

end Bidisc.Angles
end
noncomputable section
namespace Bidisc.Analytic
open Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate

abbrev Lsq := Lp ℂ 2 (volume : Measure Pair)
def mon (i j : ℕ) : Lsq := mFourierLp 2 (fun b : Bool => if b then i else j)
def spanP := Submodule.span ℂ (Set.range (fun p : ℕ × ℕ => mon p.1 p.2))
def H2sub : Submodule ℂ Lsq := spanP.topologicalClosure
abbrev H2 := ↥H2sub
instance fullH2 : CompleteSpace H2 :=
  (Submodule.isClosed_topologicalClosure spanP).completeSpace_coe
def basis (i j : ℕ) : H2 := ⟨mon i j,Submodule.le_topologicalClosure _
  (Submodule.subset_span (Set.mem_range.mpr ⟨(i,j),rfl⟩) : mon i j ∈ spanP)⟩

theorem mon_ae (i j : ℕ) : ∀ᵐ x, mon i j x = phase (x true)^i * phase (x false)^j := by
  filter_upwards [coeFn_mFourierLp 2 (fun b : Bool => if b then (i:ℤ) else j)] with x hx
  unfold mon
  rw [hx,mFourier,ContinuousMap.coe_mk,Fintype.prod_bool]
  simp only [Bool.false_eq_true,if_false,if_true,fourier_apply,natCast_zsmul]
  exact congrArg₂ (· * ·) (phase_multiple _ i) (phase_multiple _ j)

theorem basis_orth {i j k l : ℕ} (h : i ≠ k ∨ j ≠ l) :
    ⟪basis i j,basis k l⟫_ℂ = 0 := by
  change ⟪mon i j,mon k l⟫_ℂ = 0
  apply orthonormal_mFourier.2
  intro e
  have E := congrFun e true
  have G := congrFun e false
  simp at E G
  exact h.elim (fun h => h E) (fun h => h G)

def rot (b : Bool) (x : Pair) := phase (x b)
theorem rot_cont (b : Bool) : Continuous (rot b) :=
  phase_cont.comp (continuous_apply b)
theorem rot_mem (b : Bool) (f : Lsq) : MemLp (fun x => rot b x * f x) 2 := by
  apply (Lp.memLp f).of_le ((rot_cont b).aestronglyMeasurable.mul (Lp.memLp f).1)
  exact ae_of_all _ (by intro x; simp [rot,norm_mul])
def twist (b : Bool) (f : Lsq) := (rot_mem b f).toLp _
theorem twist_ae (b : Bool) (f : Lsq) : ∀ᵐ x, twist b f x = rot b x * f x :=
  (rot_mem b f).coeFn_toLp
def twistIso (b : Bool) : Iso Lsq where
  toFun := twist b
  map_add' f g := by
    apply Lp.ext
    filter_upwards [twist_ae b (f+g),Lp.coeFn_add f g, Lp.coeFn_add (twist b f) (twist b g),
      twist_ae b f,twist_ae b g] with x h hf he ha hb
    simp only [h,hf,he,Pi.add_apply,ha,hb,mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [twist_ae b (c • f),Lp.coeFn_smul c f,Lp.coeFn_smul c (twist b f),
      twist_ae b f] with x h hf he ha
    simp only [h,hf,he,Pi.smul_apply,ha,smul_eq_mul,RingHom.id_apply,mul_left_comm]
  norm_map' f := by
    have H : ∀ᵐ x, ‖twist b f x‖ = ‖f x‖ := by
      filter_upwards [twist_ae b f] with x h
      rw [h,norm_mul,rot,phase_norm,one_mul]
    exact le_antisymm (Lp.norm_le_norm_of_ae_le (H.mono fun _ h => h.le))
      (Lp.norm_le_norm_of_ae_le (H.mono fun _ h => h.ge))

theorem twist_mon (b : Bool) (i j : ℕ) :
    twistIso b (mon i j) = if b then mon (i+1) j else mon i (j+1) := by
  change twist b _ = _
  cases b
  · apply Lp.ext
    filter_upwards [twist_ae false (mon i j),mon_ae i j,mon_ae i (j+1)] with x h h' e
    simp only [Bool.false_eq_true,if_false,h,h',e,rot,pow_succ]
    ring
  · apply Lp.ext
    filter_upwards [twist_ae true (mon i j),mon_ae i j,mon_ae (i+1) j] with x h h' e
    simp only [if_true,h,h',e,rot,pow_succ]
    ring

theorem twist_mem (b : Bool) (f : H2) : twistIso b f.val ∈ H2sub := by
  let V := H2sub.comap (twistIso b).toLinearMap
  have H : H2sub ≤ V := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨i,j⟩,rfl⟩
      change twistIso b (mon i j) ∈ H2sub
      rw [twist_mon]
      split
      · exact (basis (i+1) j).property
      · exact (basis i (j+1)).property
    · exact (Submodule.isClosed_topologicalClosure _).preimage (twistIso b).continuous
  exact H f.property

def axis (b : Bool) : Iso H2 where
  toFun f := ⟨twistIso b f.val,twist_mem b f⟩
  map_add' x y := Subtype.ext (map_add (twistIso b) x.val y.val)
  map_smul' c x := Subtype.ext (map_smul (twistIso b) c x.val)
  norm_map' f := (twistIso b).norm_map f.val

theorem axis_z (i j : ℕ) : axis true (basis i j) = basis (i+1) j := Subtype.ext (twist_mon true i j)
theorem axis_w (i j : ℕ) : axis false (basis i j) = basis i (j+1) := Subtype.ext (twist_mon false i j)

end Bidisc.Analytic
end
noncomputable section
namespace Bidisc.Analytic
open Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate

theorem by_density (p : H2 → Prop) (closed : IsClosed {x | p x})
    (base : ∀ i j, p (basis i j)) (zero : p 0) (add : ∀ x y, p x → p y → p (x+y))
    (mul : ∀ c : ℂ, ∀ x, p x → p (c • x)) (x : H2) : p x := by
  let V := (fun z : H2 => z.val) '' {z | p z}
  have cl : IsClosed V := (Submodule.isClosed_topologicalClosure spanP).isClosedMap_subtype_val
    _ closed
  have E : (spanP : Set Lsq) ⊆ V := by
    intro y hy
    change y ∈ Submodule.span ℂ _ at hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨i,j⟩,rfl⟩ := hy
      exact ⟨basis i j,base i j,rfl⟩
    | zero => exact ⟨0,zero,rfl⟩
    | add a b _ _ ha hb =>
      obtain ⟨a,ha,rfl⟩ := ha
      obtain ⟨b,hb,rfl⟩ := hb
      exact ⟨a+b,add a b ha hb,rfl⟩
    | smul c a _ ha =>
      obtain ⟨a,ha,rfl⟩ := ha
      exact ⟨c • a,mul _ _ ha,rfl⟩
  obtain ⟨y,hy,h⟩ := closure_minimal E cl (show x.val ∈ closure (spanP : Set Lsq) from x.property)
  exact (show y = x from Subtype.ext h) ▸ (show p y from hy)

theorem agree (A B : Iso H2) (h : ∀ i j, A (basis i j) = B (basis i j)) :
    A = B := by
  ext x : 1
  exact by_density (fun y => A y = B y) (isClosed_eq A.continuous B.continuous) h
    (by simp) (by intro a b ha hb; rw [map_add,map_add,ha,hb])
    (by intro c a ha; rw [map_smul,map_smul,ha]) x

theorem commute : Commute (axis true) (axis false) := by
  apply agree
  intro i j
  change axis true (axis false (basis i j)) = axis false (axis true (basis i j))
  rw [axis_w,axis_z,axis_z,axis_w]

theorem vanish (x : H2) (T : Iso H2)
    (h : ∀ i j, ⟪x,T (basis i j)⟫_ℂ = 0) (y : H2) : ⟪x,T y⟫_ℂ = 0 := by
  exact by_density (fun z => ⟪x,T z⟫_ℂ = 0)
    (isClosed_eq (continuous_const.inner T.continuous) continuous_const) h (by simp)
    (by intro a b ha hb; rw [map_add,inner_add_right,ha,hb,add_zero])
    (by intro c a ha; rw [map_smul]; exact (inner_smul_right x (T a) c).trans (by rw [ha,mul_zero])) y

theorem first_z (j : ℕ) (y : H2) : ⟪basis 0 j,axis true y⟫_ℂ = 0 :=
  vanish _ _ (by intro i k; rw [axis_z]; exact basis_orth (Or.inl (by omega))) y
theorem first_w (i : ℕ) (y : H2) : ⟪basis i 0,axis false y⟫_ℂ = 0 :=
  vanish _ _ (by intro j k; rw [axis_w]; exact basis_orth (Or.inr (by omega))) y

theorem mon_z (m i j : ℕ) : (axis true ^ m) (basis i j) = basis (i+m) j := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ']
    change axis true ((axis true ^ m) (basis i j)) = _
    rw [ih,axis_z,Nat.add_assoc]
theorem mon_w (m i j : ℕ) : (axis false ^ m) (basis i j) = basis i (j+m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ']
    change axis false ((axis false ^ m) (basis i j)) = _
    rw [ih,axis_w,Nat.add_assoc]

theorem separate_z : Separate (axis true) (axis false) := by
  intro m x hx
  apply vanish
  intro i j
  rw [mon_z]
  cases j with
  | zero => exact inner_eq_zero_symm.mp (first_w _ _)
  | succ j =>
    rw [← axis_w,(axis false).inner_map_map,← mon_z]
    exact hx _

theorem separate_w : Separate (axis false) (axis true) := by
  intro m x hx
  apply vanish
  intro i j
  rw [mon_w]
  cases i with
  | zero => exact inner_eq_zero_symm.mp (first_z _ _)
  | succ i =>
    rw [← axis_z,(axis true).inner_map_map,← mon_w]
    exact hx _

theorem actual_axes : Axes (axis true) (axis false) (basis 0 0) := by
  refine ⟨commute,separate_z,separate_w,?_,first_z 0,first_w 0⟩
  change ‖mon 0 0‖ = 1
  exact orthonormal_mFourier.1 _

end Bidisc.Analytic
end
noncomputable section
namespace Bidisc.Analytic
open Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate

structure Reads {X : Type} (L : Filter X) (z : Bool → X → ℂ) (e : H2 → X → ℂ) : Prop where
  bound : ∀ b x, ‖z b x‖ ≤ 1
  unit : ∀ᶠ x in L, e (basis 0 0) x = 1
  zero : ∀ᶠ x in L, e 0 x = 0
  add : ∀ f g, ∀ᶠ x in L, e (f+g) x = e f x + e g x
  sub : ∀ f g, ∀ᶠ x in L, e (f-g) x = e f x - e g x
  scale : ∀ (c : ℂ) f, ∀ᶠ x in L, e (c • f) x = c * e f x
  shift : ∀ b f, ∀ᶠ x in L, e (axis b f) x = z b x * e f x

def onT (f : H2) (x : Pair) : ℂ := f.val x
theorem torus_reads : Reads (ae volume) rot onT where
  bound _ _ := (phase_norm _).le
  unit := (mon_ae 0 0).mono (by intro x h; simpa using! h)
  zero := Lp.coeFn_zero _ _ _
  add f g := Lp.coeFn_add f.val g.val
  sub f g := Lp.coeFn_sub f.val g.val
  scale c f := Lp.coeFn_smul c f.val
  shift b f := twist_ae b f.val

variable {X : Type} {L : Filter X} {z : Bool → X → ℂ} {e : H2 → X → ℂ}
    (h : Reads L z e)
include h
theorem Reads.sum {ι : Type} (I : Finset ι) (f : ι → H2) :
    ∀ᶠ x in L, e (∑ i ∈ I, f i) x = ∑ i ∈ I, e (f i) x := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [sum_empty] using h.zero
  | @insert i I hi ih =>
    filter_upwards [ih,h.add (f i) (∑ j ∈ I, f j)] with x he ha
    rw [sum_insert hi,sum_insert hi,ha,he]

omit h in
theorem Reads.power (A : Iso H2) (a : X → ℂ)
    (ha : ∀ f, ∀ᶠ x in L, e (A f) x = a x * e f x) (m : ℕ) (f : H2) :
    ∀ᶠ x in L, e ((A^m) f) x = a x ^ m * e f x := by
  induction m with
  | zero => simp
  | succ m ih =>
    filter_upwards [ih,ha ((A^m) f)] with x hi he
    rw [pow_succ',pow_succ']
    change e (A ((A^m) f)) x = _
    rw [he,hi,mul_assoc]

theorem Reads.mono (i j : ℕ) :
    ∀ᶠ x in L, e (basis i j) x = z true x ^ i * z false x ^ j := by
  filter_upwards [Reads.power _ _ (h.shift true) i (basis 0 j),
    Reads.power _ _ (h.shift false) j (basis 0 0),h.unit] with x hi hj he
  rw [mon_z,zero_add] at hi
  rw [mon_w,zero_add,he,mul_one] at hj
  rw [hi,hj]

variable {n : ℕ} (hn : 0 < n)
theorem Reads.factor_value (b : Bool) (d : ℕ) (f : H2) :
    ∀ᶠ x in L, e (factor (axis b) hn d f) x = mob (radius n) (z b x ^ d) * e f x := by
  let g := factor (axis b) hn d f
  let r : ℂ := radius n
  filter_upwards [h.sub g (r • f),h.sub f (r • g),h.scale r f,h.scale r g,
    Reads.power _ _ (h.shift b) d (f-r • g)] with x h₁ h₂ h₃ h₄ h₅
  have E : e (g - r • f) x = e ((axis b ^ d) (f-r • g)) x :=
    congrArg (fun y => e y x) (factor_formula (axis b) hn d f)
  rw [h₁,h₅,h₂,h₃,h₄] at E
  have ne := den_ne (radius_pos n).le (radius_lt hn)
    (show ‖z b x ^ d‖ ≤ 1 by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (h.bound b x))
  change e g x = ((r+z b x ^ d)/(1+r*z b x ^ d))*e f x
  rw [div_mul_eq_mul_div,eq_div_iff ne]
  linear_combination E

theorem Reads.product_value (b : Bool) (N k : ℕ) (f : H2) :
    ∀ᶠ x in L, e (product (axis b) hn N k f) x = B n N (z b x) k * e f x := by
  induction k with
  | zero => exact h.shift b f
  | succ k ih =>
    filter_upwards [ih,h.factor_value hn b (N^(k+1)) (product (axis b) hn N k f)]
      with x hi hf
    rw [product,B]
    change e (factor _ _ _ (product (axis b) hn N k f)) x = _
    rw [hf,hi,mul_left_comm,mul_assoc]

end Bidisc.Analytic
end
noncomputable section
namespace Bidisc.Analytic
open Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {n : ℕ} (hn : 0 < n)
abbrev rect := rectangle (axis true) (axis false) hn
def testVector (N : ℕ) : H2 :=
  ∑ i ∈ range n, (axis true ^ (N^(i+1))) ((axis false ^ (N^(n-i)))
    (rect hn N i (n-1-i) (rect hn N i (n-1-i) (basis 0 0))))
def polynomial (m : ℕ) (c : ℕ → ℕ → ℂ) : H2 :=
  poly (axis true) (axis false) (basis 0 0) (range m) (range m) c
def series (m : ℕ) (c : ℕ → ℕ → ℂ) (z w : ℂ) :=
  ∑ i ∈ range m, ∑ j ∈ range m, c i j * (z^i*w^j)
theorem polynomial_eq (m : ℕ) (c : ℕ → ℕ → ℂ) :
    polynomial m c = ∑ i ∈ range m, ∑ j ∈ range m, c i j • basis i j := by
  simp only [polynomial,poly,plane,mon_w,mon_z,zero_add]

variable {X : Type} {L : Filter X} {z : Bool → X → ℂ} {e : H2 → X → ℂ}
    (h : Reads L z e)
include h
theorem Reads.rect (N i j : ℕ) (f : H2) :
    ∀ᶠ x in L, e (Analytic.rect hn N i j f) x =
      K n (B n N (z true x) i) (B n N (z false x) j) * e f x := by
  let A := product (axis true) hn N i
  let D := product (axis false) hn N j
  have E (k : ℕ) : ∀ᶠ x in L, e (atom A D n k f) x =
      (B n N (z true x) i)^k * (B n N (z false x) j)^(n-1-k) * e f x := by
    filter_upwards [Reads.power _ _ (h.product_value hn true N i) k ((D^(n-1-k)) f),
      Reads.power _ _ (h.product_value hn false N j) (n-1-k) f] with x h₁ h₂
    change e ((A^k) ((D^(n-1-k)) f)) x = _
    rw [h₁,h₂,mul_assoc]
  filter_upwards [h.scale (n:ℂ)⁻¹ (∑ k ∈ range n, atom A D n k f),
    h.sum (range n) (fun k => atom A D n k f),
    (eventually_all_finset (range n)).mpr (fun k _ => E k)] with x hs hu ha
  rw [Analytic.rect,rectangle,kernel,LinearMap.smul_apply,LinearMap.sum_apply]
  change e ((n:ℂ)⁻¹ • ∑ k ∈ range n, atom A D n k f) x = _
  rw [hs,hu,K,mul_assoc,sum_mul,sum_congr rfl ha]

theorem Reads.test (N : ℕ) :
    ∀ᶠ x in L, e (testVector hn N) x = F n N (z true x) (z false x) := by
  let V (i : ℕ) := Analytic.rect hn N i (n-1-i)
  let Y (i : ℕ) := V i (V i (basis 0 0))
  let G (i : ℕ) := (axis true ^ (N^(i+1))) ((axis false ^ (N^(n-i))) (Y i))
  have E (i : ℕ) : ∀ᶠ x in L, e (G i) x =
      (z true x)^(N^(i+1)) * (z false x)^(N^(n-i)) *
        K n (B n N (z true x) i) (B n N (z false x) (n-1-i)) ^ 2 := by
    filter_upwards [Reads.power _ _ (h.shift true) (N^(i+1)) ((axis false ^ (N^(n-i))) (Y i)),
      Reads.power _ _ (h.shift false) (N^(n-i)) (Y i),h.rect hn N i (n-1-i) (V i (basis 0 0)),
      h.rect hn N i (n-1-i) (basis 0 0),h.unit] with x h₁ h₂ h₃ h₄ h₅
    unfold G
    rw [h₁,h₂]
    unfold Y V
    rw [h₃,h₄,h₅,mul_one,sq,mul_assoc]
  filter_upwards [h.sum (range n) G,(eventually_all_finset (range n)).mpr
    (fun i _ => E i)] with x he ha
  exact he.trans (sum_congr rfl ha)

theorem Reads.poly (m : ℕ) (c : ℕ → ℕ → ℂ) :
    ∀ᶠ x in L, e (polynomial m c) x = series m c (z true x) (z false x) := by
  have E (i : ℕ) : ∀ᶠ x in L, e (∑ j ∈ range m, c i j • basis i j) x =
      ∑ j ∈ range m, c i j * (z true x^i*z false x^j) := by
    filter_upwards [h.sum (range m) (fun j => c i j • basis i j),
      (eventually_all_finset (range m)).mpr (fun j _ =>
        (h.scale (c i j) (basis i j)).and (h.mono i j))] with x he ha
    rw [he]
    exact sum_congr rfl (fun j hj => by rw [(ha j hj).1,(ha j hj).2])
  filter_upwards [h.sum (range m) (fun i => ∑ j ∈ range m, c i j • basis i j),
    (eventually_all_finset (range m)).mpr (fun i _ => E i)] with x he ha
  rw [polynomial_eq]
  exact he.trans (sum_congr rfl ha)
end Bidisc.Analytic
end
noncomputable section
namespace Bidisc.Analytic
open Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate

abbrev Lone := Lp ℂ 1 (volume : Measure Pair)
def forget (f : H2) : Lone :=
  ((Lp.memLp f.val).mono_exponent (by norm_num : (1:ℝ≥0∞) ≤ 2)).toLp _
theorem forget_ae (f : H2) : ∀ᵐ x, forget f x = onT f x :=
  MemLp.coeFn_toLp _
def forgetL : H2 →ₗ[ℂ] Lone where
  toFun := forget
  map_add' f g := by
    apply Lp.ext
    filter_upwards [forget_ae (f+g),forget_ae f,forget_ae g,torus_reads.add f g,
      Lp.coeFn_add (forget f) (forget g)] with x he hf hg ha hl
    simp only [he,hl,ha,Pi.add_apply,hf,hg]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [forget_ae (c • f),forget_ae f,torus_reads.scale c f,
      Lp.coeFn_smul c (forget f)] with x he hf hs hl
    simp only [he,hl,hs,Pi.smul_apply,hf,smul_eq_mul,RingHom.id_apply]

def incl : H2 →L[ℂ] Lone := forgetL.mkContinuous 1 (by
  intro f
  rw [one_mul]
  change ‖forget f‖ ≤ ‖f.val‖
  rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (forget_ae f)]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_le_eLpNorm_of_exponent_le
    (by norm_num : (1:ℝ≥0∞) ≤ 2) (Lp.memLp f.val).1))

def H1sub : Submodule ℂ Lone := (LinearMap.range forgetL).topologicalClosure
abbrev H1 := ↥H1sub
instance fullH1 : CompleteSpace H1 :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe
def inject (f : H2) : H1 := ⟨forget f,Submodule.le_topologicalClosure _ (LinearMap.mem_range_self forgetL f)⟩

theorem norm_test {n : ℕ} (hn : 0 < n) (N : ℕ) :
    ‖inject (testVector hn N)‖ = ∫ x, ‖traceF n N x‖ := by
  change ‖forget (testVector hn N)‖ = _
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [forget_ae (testVector hn N),torus_reads.test hn N] with x he ht
  rw [he,ht]
  rfl

def pairingL (g : C(Pair,ℂ)) : Lone →ₗ[ℂ] ℂ where
  toFun f := ∫ x, g x * f x
  map_add' f h := by
    have I (u : Lone) : Integrable (fun x => g x * u x) :=
      (L1.integrable_coeFn u).bdd_mul g.continuous.aestronglyMeasurable (ae_of_all _ g.norm_coe_le_norm)
    rw [← integral_add (I f) (I h)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add f h] with x e
    rw [e,Pi.add_apply,mul_add]
  map_smul' c f := by
    simp only [RingHom.id_apply,smul_eq_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c f] with x e
    rw [e,Pi.smul_apply,smul_eq_mul,mul_left_comm]

theorem pairing_bound (g : C(Pair,ℂ)) (f : Lone) : ‖pairingL g f‖ ≤ ‖g‖ * ‖f‖ := by
  have I : Integrable (fun x => g x * f x) :=
    (L1.integrable_coeFn f).bdd_mul g.continuous.aestronglyMeasurable (ae_of_all _ g.norm_coe_le_norm)
  apply (norm_integral_le_integral_norm (fun x => g x * f x)).trans
  rw [L1.norm_eq_integral_norm,← integral_const_mul]
  apply integral_mono I.norm ((L1.integrable_coeFn f).norm.const_mul _)
  intro x
  simp only [norm_mul]
  exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm x) (norm_nonneg _)

def pairingC (g : C(Pair,ℂ)) : Lone →L[ℂ] ℂ :=
  (pairingL g).mkContinuous ‖g‖ (pairing_bound g)

theorem pairing_cont (f : Lone) : Continuous (fun g : C(Pair,ℂ) => pairingC g f) := by
  have H (g h : C(Pair,ℂ)) : pairingC g f - pairingC h f = pairingL (g-h) f := by
    have I (u : C(Pair,ℂ)) : Integrable (fun x => u x * f x) :=
      (L1.integrable_coeFn f).bdd_mul u.continuous.aestronglyMeasurable (ae_of_all _ u.norm_coe_le_norm)
    change (∫ x, g x * f x) - (∫ x, h x * f x) = ∫ x, (g-h) x * f x
    rw [← integral_sub (I g) (I h)]
    simp only [ContinuousMap.sub_apply,sub_mul]
  apply LipschitzWith.continuous (K := ‖f‖₊)
  apply LipschitzWith.of_dist_le_mul
  intro g h
  rw [dist_eq_norm,H,dist_eq_norm,mul_comm]
  exact pairing_bound _ _

end Bidisc.Analytic
end
noncomputable section
namespace Bidisc.Analytic
open Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate

def pointCoord (b : Bool) (p : Bidisk) : ℂ := if b then p.val.1 else p.val.2
theorem point_lt (b : Bool) (p : Bidisk) : ‖pointCoord b p‖ < 1 := by
  cases b
  · exact p.property.2
  · exact p.property.1

def cauchy (a : ℂ) (t : UnitAddCircle) := (1-a*conj (phase t))⁻¹
theorem cauchy_ne {a : ℂ} (ha : ‖a‖ < 1) (t : UnitAddCircle) :
    1-a*conj (phase t) ≠ 0 :=
  norm_pos_iff.mp (one_sub_pos (by simpa [norm_mul] using ha))

theorem cauchy_cont {a : ℂ} (ha : ‖a‖ < 1) : Continuous (cauchy a) :=
  (continuous_const.sub (continuous_const.mul (continuous_star.comp phase_cont))).inv₀ (cauchy_ne ha)

theorem cauchy_mass {a : ℂ} (ha : ‖a‖ < 1) : (∫ t, cauchy a t) = 1 := by
  have H := mean_value (fun z => (1-conj a*z)⁻¹) (by
    apply DifferentiableOn.inv (by fun_prop)
    intro z hz
    refine norm_pos_iff.mp (one_sub_pos ?_)
    rw [norm_mul,RCLike.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) (disc_norm hz)).trans_lt ha)
  have E := congrArg (starRingEnd ℂ) H
  rw [← integral_conj] at E
  simpa [cauchy] using E

theorem cauchy_power {a : ℂ} (ha : ‖a‖ < 1) (m : ℕ) :
    (∫ t, cauchy a t * phase t^m) = a^m := by
  induction m with
  | zero => simp [cauchy_mass ha]
  | succ m ih =>
    have H (t : UnitAddCircle) : cauchy a t * phase t^(m+1) =
        phase t^(m+1) + a * (cauchy a t * phase t^m) := by
      have E : conj (phase t) * phase t = 1 := by
        rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,phase_norm,one_pow,Complex.ofReal_one]
      have J : cauchy a t * (1-a*conj (phase t)) = 1 := inv_mul_cancel₀ (cauchy_ne ha t)
      rw [pow_succ]
      linear_combination phase t^m * phase t * J + a * cauchy a t * phase t^m * E
    simp_rw [H]
    erw [integral_add (int_cont (phase_cont.pow (m+1)))
      (int_cont (continuous_const.mul ((cauchy_cont ha).mul (phase_cont.pow m)))),
      integral_const_mul,ih,phase_mean _ (by omega),zero_add,pow_succ']

def kernels : C(Bidisk × Pair,ℂ) where
  toFun p := cauchy p.1.val.1 (p.2 true) * cauchy p.1.val.2 (p.2 false)
  continuous_toFun := by
    apply Continuous.mul
    · apply Continuous.inv₀ (by apply Continuous.sub continuous_const; apply Continuous.mul (by fun_prop); exact continuous_star.comp (phase_cont.comp ((continuous_apply _).comp continuous_snd)))
      exact fun p => cauchy_ne p.1.property.1 _
    · apply Continuous.inv₀ (by apply Continuous.sub continuous_const; apply Continuous.mul (by fun_prop); exact continuous_star.comp (phase_cont.comp ((continuous_apply _).comp continuous_snd)))
      exact fun p => cauchy_ne p.1.property.2 _

def evalOne (p : Bidisk) : H1 →L[ℝ] ℂ :=
  ((pairingC (kernels.curry p)).comp H1sub.subtypeL).restrictScalars ℝ
def functional (p : Bidisk) : H2 →L[ℂ] ℂ := (pairingC (kernels.curry p)).comp incl
def evalTwo (f : H2) (p : Bidisk) := functional p f

theorem continuous_one (f : H1) : Continuous (fun p => evalOne p f) :=
  (pairing_cont f.val).comp kernels.curry.continuous
theorem continuous_two (f : H2) : Continuous (evalTwo f) :=
  (pairing_cont (forget f)).comp kernels.curry.continuous

theorem eval_basis (i j : ℕ) (p : Bidisk) : evalTwo (basis i j) p = p.val.1^i * p.val.2^j := by
  let g (b : Bool) (t : UnitAddCircle) :=
    cauchy (pointCoord b p) t * phase t ^ (if b then i else j)
  have H := integral_fintype_prod_volume_eq_prod (E := fun _ => UnitAddCircle) g
  have G (b : Bool) : (∫ t, g b t) = pointCoord b p ^ (if b then i else j) :=
    cauchy_power (point_lt b p) _
  simp only [G,Fintype.prod_bool,Bool.false_eq_true,if_false,if_true] at H
  refine Eq.trans ?_ H
  change (∫ x, kernels (p,x) * forget (basis i j) x) = _
  apply integral_congr_ae
  filter_upwards [forget_ae (basis i j),torus_reads.mono i j] with x he hm
  rw [he,hm]
  simp only [kernels,ContinuousMap.coe_mk,g,pointCoord,rot,Bool.false_eq_true,if_false,if_true]
  ring

end Bidisc.Analytic
end
noncomputable section
namespace Bidisc.Analytic
open Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate

theorem eval_shift (b : Bool) (x : H2) (p : Bidisk) :
    evalTwo (axis b x) p = pointCoord b p * evalTwo x p := by
  change functional p (axis b x) = pointCoord b p * functional p x
  apply by_density (fun y => functional p (axis b y) = pointCoord b p * functional p y)
    (isClosed_eq ((functional p).continuous.comp (axis b).continuous)
      (continuous_const.mul (functional p).continuous)) _ _ _ _ x
  · intro i j
    change evalTwo (axis b (basis i j)) p = pointCoord b p * evalTwo (basis i j) p
    cases b
    · rw [axis_w,eval_basis,eval_basis,pow_succ]; simp [pointCoord]; ring
    · rw [axis_z,eval_basis,eval_basis,pow_succ]; simp [pointCoord]; ring
  · simp
  · intro a b ha hb
    rw [map_add,map_add,map_add,ha,hb,mul_add]
  · intro c a ha
    rw [map_smul,map_smul,map_smul,ha,smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem disk_reads : Reads ⊤ pointCoord evalTwo where
  bound b p := (point_lt b p).le
  unit := Eventually.of_forall (fun p => by simp [eval_basis])
  zero := Eventually.of_forall (fun p => map_zero (functional p))
  add f g := Eventually.of_forall (fun p => map_add (functional p) f g)
  sub f g := Eventually.of_forall (fun p => map_sub (functional p) f g)
  scale c f := Eventually.of_forall (fun p => map_smul (functional p) c f)
  shift b f := Eventually.of_forall (eval_shift b f)

theorem true_test {n : ℕ} (hn : 0 < n) (N : ℕ) (p : Bidisk) :
    evalOne p (inject (testVector hn N)) = testFun n N p :=
  eventually_top.mp (disk_reads.test hn N) p

theorem norm_sq_T (x : H2) : ‖x‖^2 = ∫ t, ‖onT x t‖^2 := by
  apply Complex.ofReal_injective
  change ((‖x.val‖^2:ℝ):ℂ) = _
  erw [Complex.ofReal_pow,← inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x.val,L2.inner_def,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with t
  rw [Complex.ofReal_pow]
  exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (onT x t)

theorem decay_eq (N i a : ℕ) : decay N i a = rho N i ^ a := by
  rw [decay,rho,← Real.exp_nat_mul]
  congr 1
  ring

theorem boundary_poly {n N : ℕ} (hN : 0 < N) (i m : ℕ) (c : ℕ → ℕ → ℂ) :
    ∀ᵐ x, onT (polynomial m (dilate N (i+1) (n-i) c)) x =
      evalTwo (polynomial m c) (atRadius n hN i x) := by
  filter_upwards [torus_reads.poly m (dilate N (i+1) (n-i) c)] with x he
  rw [he,eventually_top.mp (disk_reads.poly m c)]
  unfold series
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  simp only [pointCoord,atRadius,point,rot,dilate,decay_eq,if_true,Bool.false_eq_true,if_false,
    mul_pow,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

theorem kernel_integral {n N : ℕ} (hn : 0 < n) (hN : 0 < N) (i m : ℕ) (c : ℕ → ℕ → ℂ) :
    (∫ x, weight n N i x * ‖evalTwo (polynomial m c) (atRadius n hN i x)‖^2) =
    ‖rect hn N i (n-1-i) (polynomial m (dilate N (i+1) (n-i) c))‖^2 := by
  rw [norm_sq_T]
  apply integral_congr_ae
  filter_upwards [torus_reads.rect hn N i (n-1-i) (polynomial m (dilate N (i+1) (n-i) c)),
    boundary_poly (n := n) hN i m c] with x he hp
  rw [he,hp,norm_mul,mul_pow]
  rfl

end Bidisc.Analytic
end
noncomputable section
namespace Bidisc.Analytic
open Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate

def finitePoly : Submodule ℂ H2 where
  carrier := {x | ∀ᶠ m : ℕ in atTop, ∃ c, x = polynomial m c}
  zero_mem' := by
    exact Eventually.of_forall fun m => ⟨fun _ _ => 0,by simp [polynomial_eq]⟩
  add_mem' := by
    intro x y hx hy
    filter_upwards [hx,hy] with m h₁ h₂
    obtain ⟨a,rfl⟩ := h₁
    obtain ⟨b,rfl⟩ := h₂
    exact ⟨fun i j => a i j + b i j,by simp [polynomial_eq,add_smul,sum_add_distrib]⟩
  smul_mem' := by
    intro c x hx
    filter_upwards [hx] with m h
    obtain ⟨a,rfl⟩ := h
    exact ⟨fun i j => c * a i j,by simp [polynomial_eq,mul_smul,smul_sum]⟩

theorem finite_basis (i j : ℕ) : basis i j ∈ finitePoly := by
  change ∀ᶠ m : ℕ in atTop, ∃ c, basis i j = polynomial m c
  filter_upwards [eventually_gt_atTop i,eventually_gt_atTop j] with m hi hj
  refine ⟨fun k l => if i = k then (if j = l then 1 else 0) else 0,?_⟩
  rw [polynomial_eq,sum_eq_single_of_mem i (mem_range.mpr hi)]
  · rw [sum_eq_single_of_mem j (mem_range.mpr hj)]
    · simp
    · intro l _ hl; simp [Ne.symm hl]
  · intro k _ hk; simp [Ne.symm hk]

theorem finite_dense (x : H2) : x ∈ closure (finitePoly : Set H2) := by
  let V := finitePoly.topologicalClosure
  exact by_density (fun y => y ∈ V) (Submodule.isClosed_topologicalClosure _)
    (fun i j => Submodule.le_topologicalClosure _ (finite_basis i j))
    V.zero_mem (fun _ _ => V.add_mem) (fun c _ => V.smul_mem c) x

theorem extend_square (μ : Measure Bidisk) (C : ℝ)
    (h : ∀ f ∈ finitePoly, eLpNorm (evalTwo f) 2 μ ≤ ENNReal.ofReal (C * ‖f‖)) (x : H2) :
    eLpNorm (evalTwo x) 2 μ ≤ ENNReal.ofReal (C * ‖x‖) := by
  obtain ⟨u,hu,lim⟩ := mem_closure_iff_seq_limit.mp (finite_dense x)
  have he := Lp.eLpNorm_lim_le_liminf_eLpNorm (μ := μ) (p := 2)
    (fun k => (continuous_two (u k)).aestronglyMeasurable) (evalTwo x)
    (ae_of_all μ (fun p => ((functional p).continuous.tendsto x).comp lim))
  have ht : Tendsto (fun k => ENNReal.ofReal (C * ‖u k‖)) atTop
      (𝓝 (ENNReal.ofReal (C * ‖x‖))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (lim.norm.const_mul C)
  exact he.trans ((liminf_le_liminf (Eventually.of_forall (fun k => h _ (hu k)))).trans_eq ht.liminf_eq)

theorem embedding {n : ℕ} (hn : 0 < n) :
    ∀ᶠ N : ℕ in atTop, ∀ hN : 0 < N, ∀ f : H2,
      eLpNorm (evalTwo f) 2 (modelMeasure n hN) ≤ ENNReal.ofReal (Real.sqrt 5532 * ‖f‖) := by
  filter_upwards [dilated_square (axis true) (axis false) (basis 0 0) hn actual_axes] with N H
  intro hN
  apply extend_square
  intro f hf
  change ∀ᶠ m : ℕ in atTop, ∃ c, f = polynomial m c at hf
  obtain ⟨m,⟨c,rfl⟩,hm⟩ := (hf.and (eventually_ge_atTop (N^n))).exists
  have E : ‖polynomial m c‖^2 = mass m c := poly_norm _ _ _ actual_axes _ _ _
  suffices hh : eLpNorm (evalTwo (polynomial m c)) 2 (modelMeasure n hN) ^ 2 ≤
      ENNReal.ofReal (Real.sqrt 5532 * ‖polynomial m c‖) ^ 2 from
    le_of_not_gt fun h => not_lt_of_ge hh (ENNReal.pow_lt_pow_left (by norm_num) h)
  rw [model_square hn hN _ (continuous_two _),← ENNReal.ofReal_pow (by positivity),
    mul_pow,Real.sq_sqrt (by norm_num),E]
  apply ENNReal.ofReal_le_ofReal
  simp_rw [kernel_integral hn hN]
  exact H m hm c

end Bidisc.Analytic
end

/-! The Hardy spaces are the norm closures of analytic polynomials on the
distinguished boundary with normalized Haar measure. Interior values are
the two-variable Cauchy integrals. The final statements have no hypotheses. -/
noncomputable section
namespace Bidisc.Analytic
open Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate

def Model (μ : Measure Bidisk) : Prop :=
  ∃ (n N : ℕ) (hN : 0 < N), 0 < n ∧ μ = modelMeasure n hN

def Mixture (ν : Measure Bidisk) : Prop :=
  ∃ μ : ℕ → Measure Bidisk, ν = mix μ ∧ ∀ k, Model (μ k) ∧
    ∀ g : H2, eLpNorm (evalTwo g) 2 (μ k) ≤ ENNReal.ofReal (Real.sqrt 5532 * ‖g‖)

theorem constructed :
    ∃ (ν : Measure Bidisk) (f : H1), IsProbabilityMeasure ν ∧
      (∀ g : H2, eLpNorm (evalTwo g) 2 ν ≤ ENNReal.ofReal (Real.sqrt 5532 * ‖g‖)) ∧
      ¬ Integrable (fun p => evalOne p f) ν ∧
      ¬ WeakProduct evalTwo (fun p => evalOne p f) ∧ Mixture ν := by
  apply separation Model evalOne evalTwo (fun f => (continuous_one f).measurable)
    (fun g => (continuous_two g).measurable) _ (min height (1/4))
    (lt_min height_pos (by norm_num))
  intro ε he
  obtain ⟨n,h,hn⟩ := ((finite_tests he).and (eventually_gt_atTop 0)).exists
  obtain ⟨N,⟨hN,hp,hs,_,hm⟩,hb⟩ := (h.and (embedding hn)).exists
  refine ⟨modelMeasure n hN,inject (testVector hn N),largeSet n N,hp,hb hN,?_,
    large_meas hn N,?_,?_,n,N,hN,hn,rfl⟩
  · rwa [norm_test]
  · exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans hm
  · intro p h₁
    rw [true_test]
    exact (min_le_left _ _).trans h₁

/-- A single probability measure separates the H² and H¹ embeddings. -/
theorem counterexample :
    ∃ (ν : Measure Bidisk) (f : H1), IsProbabilityMeasure ν ∧
      (∀ g : H2, eLpNorm (evalTwo g) 2 ν ≤ ENNReal.ofReal (Real.sqrt 5532 * ‖g‖)) ∧
      ¬ Integrable (fun p => evalOne p f) ν ∧
      ¬ WeakProduct evalTwo (fun p => evalOne p f) := by
  obtain ⟨ν,f,hp,hb,hf,hw,_⟩ := constructed
  exact ⟨ν,f,hp,hb,hf,hw⟩

end Bidisc.Analytic
end
noncomputable section
namespace Bidisc.Radial
open Bidisc.Analytic Bidisc.Angles MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate

theorem approx (f : H1) :
    ∃ v : ℕ → H2, (∀ n, v n ∈ finitePoly) ∧ Tendsto (fun n => inject (v n)) atTop (𝓝 f) := by
  let V := finitePoly.map forgetL
  have H : H1sub ≤ V.topologicalClosure := by
    apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_topologicalClosure _)
    rintro _ ⟨x,rfl⟩
    obtain ⟨u,hu,lim⟩ := mem_closure_iff_seq_limit.mp (finite_dense x)
    exact (Submodule.isClosed_topologicalClosure V).mem_of_tendsto
      ((incl.continuous.tendsto x).comp lim)
      (Eventually.of_forall (fun n => Submodule.le_topologicalClosure V (Submodule.mem_map.mpr ⟨u n,hu n,rfl⟩)))
  obtain ⟨u,hu,lim⟩ := mem_closure_iff_seq_limit.mp
    (show f.val ∈ closure (V : Set Lone) from H f.property)
  choose v hv he using fun n => Submodule.mem_map.mp (show u n ∈ V from hu n)
  refine ⟨v,hv,tendsto_subtype_rng.mpr ?_⟩
  change Tendsto (fun n => forgetL (v n)) _ _
  simp_rw [he]
  exact lim

def SquareBound (ν : Measure Bidisk) :=
  ∀ v : H2, eLpNorm (evalTwo v) 2 ν ≤ ENNReal.ofReal (Real.sqrt 5532 * ‖v‖)
end Bidisc.Radial
end
/-! ## Multiply -/

noncomputable section
namespace Bidisc.Merged
open Bidisc.Analytic Bidisc.Angles Bidisc.Radial MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate

def times (m : ℕ) (c : ℕ → ℕ → ℂ) (g : H2) : H2 :=
  ∑ i ∈ range m, ∑ j ∈ range m, c i j • ((axis true^i) ((axis false^j) g))

theorem times_eq {X : Type} {L : Filter X} {z : Bool → X → ℂ} {e : H2 → X → ℂ}
    (h : Reads L z e) (m : ℕ) (c : ℕ → ℕ → ℂ) (g : H2) :
    ∀ᶠ x in L, e (times m c g) x = e (polynomial m c) x * e g x := by
  let v (i j : ℕ) := (axis true^i) ((axis false^j) g)
  have E (i : ℕ) : ∀ᶠ x in L, e (∑ j ∈ range m, c i j • v i j) x =
      ∑ j ∈ range m, c i j * (z true x^i*z false x^j) * e g x := by
    filter_upwards [h.sum (range m) (fun j => c i j • v i j),
      (eventually_all_finset (range m)).mpr (fun j _ =>
        (h.scale (c i j) (v i j)).and ((Reads.power _ _ (h.shift true) i ((axis false^j) g)).and
          (Reads.power _ _ (h.shift false) j g)))] with x he ha
    rw [he]
    apply sum_congr rfl
    intro j hj
    rw [(ha j hj).1]
    unfold v
    rw [(ha j hj).2.1,(ha j hj).2.2]
    ring
  filter_upwards [h.sum (range m) (fun i => ∑ j ∈ range m, c i j • v i j),
    (eventually_all_finset (range m)).mpr (fun i _ => E i),h.poly m c] with x he ha hp
  rw [hp,series,sum_mul]
  exact he.trans (sum_congr rfl (fun i hi => by rw [ha i hi,sum_mul]))

theorem product_lift (f : H2) (hf : f ∈ finitePoly) (g : H2) :
    ∃ v : H2, (∀ᵐ t, onT v t = onT f t * onT g t) ∧
      ∀ p, evalTwo v p = evalTwo f p * evalTwo g p := by
  change ∀ᶠ m : ℕ in atTop, ∃ c, f = polynomial m c at hf
  obtain ⟨m,c,rfl⟩ := hf.exists
  exact ⟨times m c g,times_eq torus_reads m c g,eventually_top.mp (times_eq disk_reads m c g)⟩

theorem inner_formula (b f : H2) :
    ⟪b,f⟫_ℂ = ∫ t, onT f t * conj (onT b t) := by
  change ⟪b.val,f.val⟫_ℂ = _
  rw [L2.inner_def]
  exact integral_congr_ae (ae_of_all _ (fun _ => RCLike.inner_apply _ _))

def HankelBound (b : H2) : Prop :=
  ∃ C : ℝ, ∀ f ∈ finitePoly, ∀ g : H2,
    ‖∫ t, onT f t * onT g t * conj (onT b t)‖ ≤ C * ‖f‖ * ‖g‖

end Bidisc.Merged
end
/-! ## Pairing -/

noncomputable section
namespace Bidisc.Merged
open Bidisc.Analytic Bidisc.Angles Bidisc.Radial MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {ν : Measure Bidisk} [IsProbabilityMeasure ν] (h : SquareBound ν)

include h in
theorem restr_mem (f : H2) : MemLp (evalTwo f) 1 ν :=
  ⟨(continuous_two f).aestronglyMeasurable,lt_of_le_of_lt
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1:ℝ≥0∞) ≤ 2)
      (continuous_two f).aestronglyMeasurable) ((h f).trans_lt ENNReal.ofReal_lt_top)⟩

def restrL : H2 →ₗ[ℂ] Lp ℂ 1 ν where
  toFun f := (restr_mem h f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(restr_mem h (f+g)).coeFn_toLp,(restr_mem h f).coeFn_toLp,
      (restr_mem h g).coeFn_toLp,Lp.coeFn_add ((restr_mem h f).toLp _) ((restr_mem h g).toLp _)]
      with z a b c e
    rw [a,e,Pi.add_apply,b,c]
    exact map_add (functional z) f g
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(restr_mem h (c • f)).coeFn_toLp,(restr_mem h f).coeFn_toLp,
      Lp.coeFn_smul c ((restr_mem h f).toLp _)] with z a b e
    simp only [RingHom.id_apply,a,e,Pi.smul_apply,b]
    exact map_smul (functional z) c f

theorem restr_norm (f : H2) : ENNReal.ofReal ‖restrL h f‖ = eLpNorm (evalTwo f) 1 ν := by
  rw [Lp.norm_def,ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  exact eLpNorm_congr_ae (restr_mem h f).coeFn_toLp

def restr : H2 →L[ℂ] Lp ℂ 1 ν :=
  (restrL h).mkContinuous (Real.sqrt 5532) (by
    intro f
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [restr_norm]
    exact (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1:ℝ≥0∞) ≤ 2)
      (continuous_two f).aestronglyMeasurable).trans (h f))

open NormedSpace
theorem ub {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (x : ℕ → E)
    (h : ∀ L : E →L[ℂ] ℂ, ∃ B, ∀ n : ℕ, ‖L (x n)‖ ≤ B) :
    ∃ B, ∀ n, ‖x n‖ ≤ B := by
  let T : ℕ → StrongDual ℂ (StrongDual ℂ E) := fun n => inclusionInDoubleDual ℂ E (x n)
  have he (n : ℕ) : ‖T n‖ = ‖x n‖ := (inclusionInDoubleDualLi ℂ (E := E)).norm_map (x n)
  obtain ⟨B,hB⟩ := banach_steinhaus (g := T) (fun f => h f)
  exact ⟨B,fun n => (he n).symm.le.trans (hB n)⟩
theorem fatou {F : H1} {v : ℕ → H2}
    (lim : Tendsto (fun n => inject (v n)) atTop (𝓝 F)) {B : ℝ}
    (hB : ∀ n, ‖restr h (v n)‖ ≤ B) :
    Integrable (fun z => evalOne z F) ν := by
  rw [← memLp_one_iff_integrable]
  refine ⟨(continuous_one F).aestronglyMeasurable,?_⟩
  have e (z : Bidisk) : Tendsto (fun n => evalTwo (v n) z) atTop (𝓝 (evalOne z F)) :=
    (((evalOne z).continuous.tendsto F).comp lim).congr' (Eventually.of_forall (fun n => rfl))
  have H := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 1) (μ := ν)
    (fun n => (continuous_two (v n)).aestronglyMeasurable) (fun z => evalOne z F) (ae_of_all ν e)
  refine lt_of_le_of_lt (H.trans (liminf_le_of_le (h := ?_))) (ENNReal.ofReal_lt_top (r := B))
  intro a ha
  obtain ⟨n,hn⟩ := ha.exists
  exact hn.trans ((restr_norm h (v n)).symm.le.trans (ENNReal.ofReal_le_ofReal (hB n)))

theorem unbounded_pairing {F : H1} (bad : ¬ Integrable (fun z => evalOne z F) ν)
    (h : SquareBound ν) :
    ∃ L : Lp ℂ 1 ν →L[ℂ] ℂ, ¬ ∃ C : ℝ, ∀ f : H2, f ∈ finitePoly → ‖L (restr h f)‖ ≤ C * ‖inject f‖ := by
  obtain ⟨v,hv,lim⟩ := Radial.approx F
  by_contra hn
  have E : ∀ L : Lp ℂ 1 ν →L[ℂ] ℂ, ∃ B, ∀ n, ‖L (restr h (v n))‖ ≤ B := by
    intro L
    obtain ⟨C,hC⟩ := not_not.mp (fun h => hn ⟨L,h⟩)
    obtain ⟨B,hB⟩ := (lim.norm.const_mul C).bddAbove_range
    exact ⟨B,fun n => (hC _ (hv n)).trans (hB (Set.mem_range_self n))⟩
  obtain ⟨B,hB⟩ := ub (fun n => restr h (v n)) E
  exact bad (fatou h lim hB)

end Bidisc.Merged
end

/-! ## Nehari -/

noncomputable section
namespace Bidisc.Merged
open Bidisc.Analytic Bidisc.Angles Bidisc.Radial MeasureTheory Filter Topology Finset UnitAddTorus AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {ν : Measure Bidisk} [IsProbabilityMeasure ν]

theorem product_bound {f g v : H2} (he : ∀ z, evalTwo v z=evalTwo f z * evalTwo g z)
    (h : SquareBound ν) :
    ‖restr h v‖ ≤ (Real.sqrt 5532)^2 * ‖f‖ * ‖g‖ := by
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  change ENNReal.ofReal ‖restrL h v‖ ≤ _
  rw [restr_norm, show evalTwo v = evalTwo f • evalTwo g from funext he]
  apply (eLpNorm_smul_le_mul_eLpNorm (p:=2) (q:=2) (continuous_two g).aestronglyMeasurable
    (continuous_two f).aestronglyMeasurable).trans
  apply (mul_le_mul' (h f) (h g)).trans
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact le_of_eq (by congr 1;ring)

theorem nehari_strong :
    ∃ b : H2, HankelBound b ∧ ¬ ∃ C : ℝ, ∀ f ∈ finitePoly, ‖⟪b,f⟫_ℂ‖ ≤ C * ‖inject f‖ := by
  obtain ⟨ν,F,hν,h,hbad,_⟩ := Analytic.counterexample
  letI : IsProbabilityMeasure ν := hν
  obtain ⟨L,hL⟩ := unbounded_pairing hbad h
  let b := (InnerProductSpace.toDual ℂ H2).symm (L.comp (restr h))
  have rep (v : H2) : ⟪b,v⟫_ℂ = L (restr h v) := InnerProductSpace.toDual_symm_apply
  refine ⟨b,⟨‖L‖ * (Real.sqrt 5532)^2,?_⟩,?_⟩
  · intro f hf g
    obtain ⟨v,hv,he⟩ := product_lift f hf g
    have e : (∫ t, onT f t * onT g t * conj (onT b t)) = L (restr h v) := by
      rw [←rep,inner_formula]
      apply integral_congr_ae
      filter_upwards [hv] with t ht
      rw [ht]
    rw [e]
    refine (L.le_opNorm _).trans ?_
    rw [mul_assoc ‖L‖,mul_assoc ‖L‖]
    exact mul_le_mul_of_nonneg_left (product_bound he h) (norm_nonneg _)
  · intro hφ
    obtain ⟨M,hM⟩ := hφ
    exact hL ⟨M,fun f hf => by rw [← rep]; exact hM f hf⟩

end Bidisc.Merged
end


/- 将解析反例转为上游的有限支撑测试。内积对第二个变量线性，
故取 a(i) = ⟪b, eᵢ⟫。将角坐标取负后，单项式正好等于题中的
Fourier 核。若 a 来自有界符号，则配对在多项式上有 L¹ 界。 -/
noncomputable section
namespace NehariTransfer
open Bidisc.Analytic Bidisc.Angles Bidisc.Merged MeasureTheory Filter Finset
open OMA.S_arxiv_2101_00763
open scoped ENNReal InnerProductSpace ComplexConjugate

def monomial (p : FourierIndex) := basis p.1 p.2
def char (p : FourierIndex) (t : Pair) := rot true t ^ p.1 * rot false t ^ p.2
def synth (a : FourierIndex →₀ ℂ) : H2 := ∑ i ∈ a.support, a i • monomial i

theorem synth_norm (a : FourierIndex →₀ ℂ) : ‖synth a‖ = coefficientNorm a := by
  have ho : Orthonormal ℂ monomial := by
    simpa only [Bidisc.plane, mon_w, mon_z, zero_add, monomial] using!
      (Bidisc.plane_ortho _ _ _ actual_axes)
  have h : ‖synth a‖^2 = ∑ i ∈ a.support, ‖a i‖^2 := by
    apply Complex.ofReal_injective
    erw [Complex.ofReal_pow, ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (synth a),
      synth, ho.inner_sum, Complex.ofReal_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  unfold coefficientNorm Finsupp.sum
  rw [← h,Real.sqrt_sq (norm_nonneg _)]

theorem eval_sum (s : Finset FourierIndex) (c : FourierIndex → ℂ)
    (v : FourierIndex → FourierIndex) :
    ∀ᵐ t, onT (∑ i ∈ s, c i • monomial (v i)) t = ∑ i ∈ s, c i * char (v i) t := by
  filter_upwards [torus_reads.sum s (fun i => c i • monomial (v i)),
    (eventually_all_finset s).mpr (fun i _ =>
      (torus_reads.scale (c i) (monomial (v i))).and
        (torus_reads.mono (v i).1 (v i).2))] with t ht he
  rw [ht]
  exact sum_congr rfl fun i hi => ((he i hi).1.trans (congrArg (c i * ·) (he i hi).2))

theorem smul_inner_right (b v : H2) (c : ℂ) :
    ⟪b,c • v⟫_ℂ = c * ⟪b,v⟫_ℂ := inner_smul_right b v c

def coeff (b : H2) (i : FourierIndex) := ⟪b,monomial i⟫_ℂ

theorem finite_bound (b : H2) (hb : HankelBound b) :
    ∃ M : ℝ, 0 ≤ M ∧ HasFormBound (fun i j => coeff b (i+j)) M := by
  obtain ⟨C,hC⟩ := hb
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro a d
  have ha : synth a ∈ finitePoly :=
    finitePoly.sum_mem fun i _ => finitePoly.smul_mem _ (finite_basis _ _)
  let v (i : FourierIndex) : H2 := ∑ j ∈ d.support, (a i * d j) • monomial (i+j)
  have e : bilinearForm (fun i j => coeff b (i+j)) a d =
      ⟪b, ∑ i ∈ a.support, v i⟫_ℂ := by
    simp only [bilinearForm,Finsupp.sum,v,inner_sum,smul_inner_right,coeff]
  rw [e, inner_formula, ← synth_norm, ← synth_norm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _)) (norm_nonneg _))
  refine le_trans ?_ (hC (synth a) ha (synth d))
  apply le_of_eq
  apply congrArg norm
  apply integral_congr_ae
  filter_upwards [torus_reads.sum a.support v, eval_sum a.support a id, eval_sum d.support d id,
    (eventually_all_finset a.support).mpr (fun i _ =>
      eval_sum d.support (fun j => a i * d j) (fun j => i+j))] with t hs ha' hd' h
  change onT (∑ i ∈ a.support, v i) t * _ = onT (synth a) t * onT (synth d) t * _
  unfold synth
  simp only [id] at ha' hd'
  rw [hs, ha', hd']
  congr 1
  rw [sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum]
  refine (h i hi).trans (sum_congr rfl ?_)
  intro j _
  simp only [char,Prod.fst_add,Prod.snd_add,pow_add]
  ring

def wrap (x : Plane) : Pair := fun b => if b then (x.1 : UnitAddCircle) else (x.2 : UnitAddCircle)
def angles (x : Plane) : Pair := -wrap x

theorem angles_mp : MeasurePreserving angles torusMeasure volume := by
  have h : MeasurePreserving wrap torusMeasure volume := by
    have hm : Measurable wrap := by
      apply measurable_pi_lambda
      intro b
      cases b <;> simp [wrap] <;> fun_prop
    refine ⟨hm, Eq.symm ?_⟩
    change Measure.pi (fun _ : Bool => (volume : Measure UnitAddCircle)) = _
    apply Measure.pi_eq
    intro s hs
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), Fintype.prod_bool]
    have e : wrap ⁻¹' (Set.univ.pi s) =
        (((↑) : ℝ → UnitAddCircle) ⁻¹' s true) ×ˢ (((↑) : ℝ → UnitAddCircle) ⁻¹' s false) := by
      ext x
      simp [wrap,and_comm]
    have mp : MeasurePreserving ((↑) : ℝ → UnitAddCircle)
        (volume.restrict (Set.Ico (0:ℝ) 1)) volume := by
      rw [restrict_Ico_eq_restrict_Ioc]
      simpa [volume,AddCircle.haarAddCircle] using!
        (AddCircle.measurePreserving_mk 1 0)
    rw [e,torusMeasure,show (volume : Measure Plane) = volume.prod volume from rfl,
      ← Measure.prod_restrict,Measure.prod_prod,mp.measure_preimage (hs true).nullMeasurableSet,
      mp.measure_preimage (hs false).nullMeasurableSet]
  have hn : MeasurePreserving (fun x : Pair => fun i => -x i) volume volume :=
    measurePreserving_pi _ _ (fun _ => Measure.measurePreserving_neg (volume : Measure UnitAddCircle))
  exact hn.comp h

theorem char_angles (i : FourierIndex) (x : Plane) : char i (angles x) =
    Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * ((i.1 : ℂ) * x.1 + (i.2 : ℂ) * x.2))) := by
  change phase (- (x.1 : UnitAddCircle)) ^ i.1 * phase (- (x.2 : UnitAddCircle)) ^ i.2 = _
  rw [← AddCircle.coe_neg, ← AddCircle.coe_neg,phase_real,phase_real,circleMap_zero,circleMap_zero]
  simp only [Complex.ofReal_one,one_mul,← Complex.exp_nat_mul,← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem symbol_estimate (b : H2) (φ : Plane → ℂ) (hp : MemLp φ ⊤ torusMeasure)
    (hc : ∀ k, nonnegativeFourierCoeff φ k = coeff b k) :
    ∃ C : ℝ, ∀ f ∈ finitePoly, ‖⟪b,f⟫_ℂ‖ ≤ C * ‖inject f‖ := by
  have ht := hp.2
  rw [eLpNorm_exponent_top] at ht
  obtain ⟨C,hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp ht
  have bound : ∀ᵐ x ∂torusMeasure, ‖φ x‖ ≤ (C : ℝ) := hC
  have hm (f : H2) : MemLp (onT f) 1 volume :=
    (Lp.memLp f.val).mono_exponent (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hi (f : H2) : Integrable (fun x => onT f (angles x)) torusMeasure :=
    memLp_one_iff_integrable.mp ((hm f).comp_measurePreserving angles_mp)
  have hi' (f : H2) : Integrable (fun x => φ x * onT f (angles x)) torusMeasure :=
    (hi f).bdd_mul hp.1 bound
  let L : H2 →ₗ[ℂ] ℂ := {
    toFun f := ∫ x, φ x * onT f (angles x) ∂torusMeasure
    map_add' f g := by
      rw [← integral_add (hi' f) (hi' g)]
      apply integral_congr_ae
      filter_upwards [angles_mp.quasiMeasurePreserving.ae (torus_reads.add f g)] with x hx
      rw [hx,mul_add]
    map_smul' c f := by
      simp only [RingHom.id_apply,smul_eq_mul,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [angles_mp.quasiMeasurePreserving.ae (torus_reads.scale c f)] with x hx
      rw [hx,mul_left_comm] }
  have hb (i j : ℕ) : L (basis i j) = ⟪b,basis i j⟫_ℂ := by
    refine Eq.trans ?_ (hc (i,j))
    change (∫ x, φ x * onT (basis i j) (angles x) ∂torusMeasure) = _
    apply integral_congr_ae
    filter_upwards [angles_mp.quasiMeasurePreserving.ae (torus_reads.mono i j)] with x hx
    rw [hx]
    exact congrArg (φ x * ·) (char_angles (i,j) x)
  refine ⟨C,?_⟩
  intro f hf
  have eq : L f = ⟪b,f⟫_ℂ := by
    change ∀ᶠ m : ℕ in atTop, ∃ c, f = polynomial m c at hf
    obtain ⟨m,c,rfl⟩ := hf.exists
    simp only [polynomial_eq,map_sum,map_smul,smul_eq_mul,hb,inner_sum,smul_inner_right]
  have ev : ‖inject f‖ = ∫ x, ‖onT f (angles x)‖ ∂torusMeasure := by
    change ‖forget f‖ = _
    rw [L1.norm_eq_integral_norm]
    refine Eq.trans (b := ∫ t, ‖onT f t‖) ?_ ?_
    · exact integral_congr_ae ((forget_ae f).mono fun _ h => congrArg norm h)
    · have h : AEStronglyMeasurable (fun t => ‖onT f t‖) (torusMeasure.map angles) := by
        rw [angles_mp.map_eq]
        exact (hm f).1.norm
      exact (congrArg (fun μ => ∫ t, ‖onT f t‖ ∂μ) angles_mp.map_eq.symm).trans
        (integral_map angles_mp.aemeasurable h)
  rw [← eq,ev,← integral_const_mul]
  change ‖∫ x, φ x * onT f (angles x) ∂torusMeasure‖ ≤ _
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (hi' f).norm ((hi f).norm.const_mul _) ?_)
  filter_upwards [bound] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

theorem failure : ¬ BidiscNehari := by
  intro H
  obtain ⟨b,hb,bad⟩ := nehari_strong
  obtain ⟨φ,hφ,hc⟩ := (H (coeff b)).mp (finite_bound b hb)
  exact bad (symbol_estimate b φ hφ hc)

end NehariTransfer
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2101_00763.main) :=
  fun h => NehariTransfer.failure h.1
