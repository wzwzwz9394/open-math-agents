import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @damred
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H1.R1.H2.R2.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.lean (via LTS Wiki)
-- Credit: @bigdegenenergy for the sextic slice inequalities and interval verifier (PR #337396).
-- The three angular windows, height bands and checked row aggregation below are new.


-- ===== EHP.RealSlices =====


section

noncomputable section

open Polynomial
open MeasureTheory

namespace EHP

/-- Taking imaginary parts coefficient by coefficient is real linear,
not a ring homomorphism. -/
def imaginaryPart (p : ℂ[X]) : ℝ[X] :=
  Polynomial.ofFinsupp ⟨p.toFinsupp.coeff.mapRange Complex.im (by simp)⟩

@[simp] theorem imaginaryPart_coeff (p : ℂ[X]) (j : ℕ) :
    (imaginaryPart p).coeff j = (p.coeff j).im := rfl

theorem imaginaryPart_natDegree_le (p : ℂ[X]) :
    (imaginaryPart p).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp [coeff_eq_zero_of_natDegree_lt hj]

theorem imaginaryPart_eval (p : ℂ[X]) (x : ℝ) :
    (imaginaryPart p).eval x = (p.eval (x : ℂ)).im := by
  rw [eval_eq_sum_range' ((imaginaryPart_natDegree_le p).trans_lt (Nat.lt_succ_self _)),
    eval_eq_sum_range]
  simp only [imaginaryPart_coeff, Complex.im_sum, ← Complex.ofReal_pow,
    Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]

/-- Restriction to the source line `u * (ℝ + i h)`. Taking its
imaginary part detects the inverse image of the target real axis. -/
def realSlice (p : ℂ[X]) (u : ℂ) (h : ℝ) : ℝ[X] :=
  imaginaryPart (p.comp (C u * X + C (u * (h : ℂ) * Complex.I)))

theorem realSlice_eval (p : ℂ[X]) (u : ℂ) (h x : ℝ) :
    (realSlice p u h).eval x = (p.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I))).im := by
  rw [realSlice, imaginaryPart_eval, eval_comp]
  congr 2
  simp only [eval_add, eval_mul, eval_C, eval_X]
  ring

theorem realSlice_natDegree_le (p : ℂ[X]) (u : ℂ) (h : ℝ) :
    (realSlice p u h).natDegree ≤ p.natDegree := by
  refine (imaginaryPart_natDegree_le _).trans (natDegree_comp_le.trans ?_)
  have hl : (C u * X + C (u * (h : ℂ) * Complex.I)).natDegree ≤ 1 :=
    natDegree_linear_le
  simpa using Nat.mul_le_mul_left p.natDegree hl

theorem realSlice_top_coeff (p : ℂ[X]) (hp : p.Monic) {u : ℂ}
    (hu : u ≠ 0) (h : ℝ) :
    (realSlice p u h).coeff p.natDegree = (u ^ p.natDegree).im := by
  rw [realSlice, imaginaryPart_coeff]
  have hl := natDegree_linear (b := u * (h : ℂ) * Complex.I) hu
  have hc := p.coeff_comp_degree_mul_degree (q := C u * X + C (u * (h : ℂ) * Complex.I))
    (by rw [hl]; decide)
  rw [hl, mul_one, hp.leadingCoeff, leadingCoeff_linear hu, one_mul] at hc
  exact congrArg Complex.im hc

theorem realSlice_ne_zero (p : ℂ[X]) (hp : p.Monic) {u : ℂ}
    (hu : u ≠ 0) (h : ℝ) (hd : (u ^ p.natDegree).im ≠ 0) :
    realSlice p u h ≠ 0 := by
  intro hz
  have := realSlice_top_coeff p hp hu h
  simp [hz] at this
  exact hd this.symm

/-- Distinct intersection parameters, with tangencies counted only once. -/
def sliceIntersectionParameters (p : ℂ[X]) (u : ℂ) (h : ℝ) : Set ℝ :=
  {x | (p.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}

theorem sliceIntersectionParameters_eq_roots (p : ℂ[X]) (u : ℂ) (h : ℝ)
    (hs : realSlice p u h ≠ 0) :
    sliceIntersectionParameters p u h = ((realSlice p u h).roots.toFinset : Set ℝ) := by
  ext x
  simp [sliceIntersectionParameters, Multiset.mem_toFinset, Polynomial.mem_roots hs,
    Polynomial.IsRoot, realSlice_eval]

theorem sliceIntersection_count_le (p : ℂ[X]) (u : ℂ) (h : ℝ) :
    (realSlice p u h).roots.toFinset.card ≤ p.natDegree := by
  exact (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (realSlice_natDegree_le p u h))

/-- This statement counts the actual zero set, and therefore explicitly
excludes the identically zero slice. -/
theorem sliceIntersectionParameters_finite_and_ncard (p : ℂ[X]) (u : ℂ) (h : ℝ)
    (hs : realSlice p u h ≠ 0) :
    (sliceIntersectionParameters p u h).Finite ∧
      (sliceIntersectionParameters p u h).ncard ≤ p.natDegree := by
  rw [sliceIntersectionParameters_eq_roots p u h hs]
  exact ⟨Finset.finite_toSet _, by
    rw [Set.ncard_coe_finset]
    exact sliceIntersection_count_le p u h⟩

theorem realSlice_ncard_le_of_direction (p : ℂ[X]) (hp : p.Monic) {u : ℂ}
    (hu : u ≠ 0) (hd : (u ^ p.natDegree).im ≠ 0) (h : ℝ) :
    (sliceIntersectionParameters p u h).Finite ∧
      (sliceIntersectionParameters p u h).ncard ≤ p.natDegree :=
  sliceIntersectionParameters_finite_and_ncard p u h (realSlice_ne_zero p hp hu h hd)

theorem countable_zero_slice_directions (n : ℕ) (hn : 0 < n) :
    {θ : ℝ | Real.sin ((n : ℝ) * θ) = 0}.Countable := by
  have hnz : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  apply (Set.countable_range (fun k : ℤ => (k : ℝ) * Real.pi / (n : ℝ))).mono
  intro θ hθ
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hθ
  exact ⟨k, (div_eq_iff hnz).mpr (by simpa [mul_comm] using hk)⟩

/-- The exceptional directions are countable. Outside them every offset has
a nonzero slice and at most `natDegree p` distinct intersection parameters. -/
theorem ae_realSlice_intersection_bound (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) :
    ∀ᵐ θ : ℝ ∂(volume : Measure ℝ), ∀ h : ℝ,
      (sliceIntersectionParameters p (Complex.exp ((θ : ℂ) * Complex.I)) h).Finite ∧
      (sliceIntersectionParameters p (Complex.exp ((θ : ℂ) * Complex.I)) h).ncard ≤
        p.natDegree := by
  have hae : ∀ᵐ θ : ℝ ∂(volume : Measure ℝ), Real.sin ((p.natDegree : ℝ) * θ) ≠ 0 := by
    rw [ae_iff]
    simpa using (countable_zero_slice_directions p.natDegree hn).measure_zero volume
  filter_upwards [hae] with θ hθ
  have he : (Complex.exp ((θ : ℂ) * Complex.I) ^ p.natDegree).im =
      Real.sin ((p.natDegree : ℝ) * θ) := by
    rw [← Complex.exp_nat_mul]
    simpa [Complex.ofReal_mul, mul_assoc] using
      Complex.exp_ofReal_mul_I_im ((p.natDegree : ℝ) * θ)
  exact fun h => realSlice_ncard_le_of_direction p hp (Complex.exp_ne_zero _)
    (by rwa [he]) h

end EHP
end
end


namespace EHP
noncomputable section
open Polynomial Complex MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology
def normalProjection (θ : ℝ) (z : ℂ) : ℝ :=
  (Complex.exp (-(θ : ℂ) * Complex.I) * z).im

def curveIntersectionCount (S : Set ℂ) (θ h : ℝ) : ℝ≥0∞ :=
  ({z : ℂ | z ∈ S ∧ normalProjection θ z = h}.encard : ℝ≥0∞)

def IsCentered (p : ℂ[X]) : Prop := p.coeff (p.natDegree - 1) = 0
end
end EHP
-- ===== EHP.IntersectionBounds =====


section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

theorem normalProjection_rotated_line (θ h x : ℝ) :
    normalProjection θ
      (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) = h := by
  unfold normalProjection
  rw [← mul_assoc, ← Complex.exp_add]
  simp

theorem exists_rotated_line_parameter (θ h : ℝ) (z : ℂ)
    (hz : normalProjection θ z = h) :
    ∃ x : ℝ, Complex.exp ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I) = z := by
  let w := Complex.exp (-(θ : ℂ) * Complex.I) * z
  have him : w.im = h := hz
  refine ⟨w.re, ?_⟩
  rw [← him, Complex.re_add_im]
  dsimp [w]
  rw [← mul_assoc, ← Complex.exp_add]
  simp

/-- The geometric intersection set is exactly the injective image of
the real zeros of the corresponding real slice. -/
theorem polynomial_intersection_count_eq (p : ℂ[X]) (θ h : ℝ) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h =
      ((sliceIntersectionParameters p (Complex.exp ((θ : ℂ) * Complex.I)) h).encard :
        ℝ≥0∞) := by
  let g : ℝ → ℂ := fun x => Complex.exp ((θ : ℂ) * Complex.I) *
    ((x : ℂ) + (h : ℂ) * Complex.I)
  have hinj : Function.Injective g := by
    intro x y hxy
    exact Complex.ofReal_injective (add_right_cancel
      (mul_left_cancel₀ (Complex.exp_ne_zero _) hxy))
  have heq : {z : ℂ | (p.eval z).im = 0 ∧ normalProjection θ z = h} =
      g '' sliceIntersectionParameters p (Complex.exp ((θ : ℂ) * Complex.I)) h := by
    ext z
    constructor
    · rintro ⟨hpz, hproj⟩
      obtain ⟨x, hx⟩ := exists_rotated_line_parameter θ h z hproj
      exact ⟨x, by simpa only [sliceIntersectionParameters, Set.mem_ofPred_eq, hx] using hpz, hx⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, normalProjection_rotated_line θ h x⟩
  unfold curveIntersectionCount
  change (({z : ℂ | (p.eval z).im = 0 ∧ normalProjection θ z = h}).encard : ℝ≥0∞) = _
  rw [heq, hinj.encard_image]

theorem ae_polynomial_intersection_bound (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) :
    ∀ᵐ θ : ℝ, ∀ h : ℝ,
      curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h ≤ p.natDegree := by
  filter_upwards [ae_realSlice_intersection_bound p hp hn] with θ hθ
  intro h
  obtain ⟨hfinite, hcard⟩ := hθ h
  rw [polynomial_intersection_count_eq, ← hfinite.cast_ncard_eq]
  exact_mod_cast hcard

theorem curveIntersectionCount_mono {S T : Set ℂ} (hST : S ⊆ T) (θ h : ℝ) :
    curveIntersectionCount S θ h ≤ curveIntersectionCount T θ h := by
  apply ENat.toENNReal_mono
  exact Set.encard_mono (fun z hz => ⟨hST hz.1, hz.2⟩)

theorem ae_polynomial_subset_intersection_bound (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (S : Set ℂ)
    (hS : S ⊆ {z : ℂ | (p.eval z).im = 0}) :
    ∀ᵐ θ : ℝ, ∀ h : ℝ, curveIntersectionCount S θ h ≤ p.natDegree := by
  filter_upwards [ae_polynomial_intersection_bound p hp hn] with θ hθ
  exact fun h => (curveIntersectionCount_mono hS θ h).trans (hθ h)

end EHP
end
end

-- ===== EHP.SliceRolle =====


section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

/-- Iterated Rolle's theorem counts distinct real roots, so it remains
valid in the presence of tangencies and repeated critical points. -/
theorem real_root_count_le_iterated_derivative (S : ℝ[X]) (k : ℕ) :
    S.roots.toFinset.card ≤ (derivative^[k] S).roots.toFinset.card + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := (derivative^[k] S).card_roots_toFinset_le_derivative
    rw [Function.iterate_succ_apply']
    omega

/-- Two distinct real zeros of a cubic force a nonnegative discriminant.
The statement also allows a vanishing cubic coefficient. -/
theorem cubic_discr_nonneg_of_two_roots (P : Cubic ℝ) (x y : ℝ) (hxy : x ≠ y)
    (hx : P.toPoly.eval x = 0) (hy : P.toPoly.eval y = 0) : 0 ≤ P.discr := by
  have hx' : P.a * x ^ 3 + P.b * x ^ 2 + P.c * x + P.d = 0 := by
    simpa only [Cubic.toPoly, eval_add, eval_mul, eval_pow, eval_C, eval_X] using hx
  have hy' : P.a * y ^ 3 + P.b * y ^ 2 + P.c * y + P.d = 0 := by
    simpa only [Cubic.toPoly, eval_add, eval_mul, eval_pow, eval_C, eval_X] using hy
  have hmul : (x - y) * (P.a * (x ^ 2 + x * y + y ^ 2) + P.b * (x + y) + P.c) = 0 := by
    nlinarith [hx', hy']
  have hc : P.c = -P.a * (x ^ 2 + x * y + y ^ 2) - P.b * (x + y) := by
    have hh := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hxy)
    linarith
  have hd : P.d = P.a * x * y * (x + y) + P.b * x * y := by
    rw [hc] at hx'
    nlinarith [hx']
  have hdis : P.discr = ((x - y) * (P.a * (2 * x + y) + P.b) *
      (P.a * (x + 2 * y) + P.b)) ^ 2 := by
    dsimp only [Cubic.discr]
    rw [hc, hd]
    ring
  rw [hdis]
  exact sq_nonneg _

theorem cubic_real_root_count_le_one_of_discr_neg (P : Cubic ℝ) (hd : P.discr < 0) :
    P.toPoly.roots.toFinset.card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro x hx y hy
  by_contra hxy
  have hh := cubic_discr_nonneg_of_two_roots P x y hxy
    (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx))
    (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hy))
  linarith

theorem real_root_count_le_of_cubic_derivative (S : ℝ[X]) (k : ℕ) (P : Cubic ℝ)
    (hderiv : derivative^[k] S = P.toPoly) (hd : P.discr < 0) :
    S.roots.toFinset.card ≤ k + 1 := by
  have hR := real_root_count_le_iterated_derivative S k
  rw [hderiv] at hR
  have hC := cubic_real_root_count_le_one_of_discr_neg P hd
  omega

theorem polynomial_intersection_count_eq_root_card (p : ℂ[X]) (θ h : ℝ)
    (hs : realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h ≠ 0) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h =
      ((realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h).roots.toFinset.card : ℝ≥0∞) := by
  rw [polynomial_intersection_count_eq, sliceIntersectionParameters_eq_roots _ _ _ hs]
  simp

/-- The cubic test forces two missing geometric intersections when
the number of differentiations is `natDegree p - 3`. -/
theorem intersection_count_le_of_cubic_derivative (p : ℂ[X]) (θ h : ℝ) (k : ℕ)
    (P : Cubic ℝ) (hs : realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h ≠ 0)
    (hderiv : derivative^[k] (realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h) = P.toPoly)
    (hd : P.discr < 0) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h ≤ (k + 1 : ℕ) := by
  rw [polynomial_intersection_count_eq_root_card p θ h hs]
  exact_mod_cast real_root_count_le_of_cubic_derivative _ k P hderiv hd

end EHP
end
end

-- ===== EHP.SliceCubic =====


section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

theorem imaginaryPart_derivative (p : ℂ[X]) :
    (imaginaryPart p).derivative = imaginaryPart p.derivative := by
  ext j
  simp [coeff_derivative, Complex.mul_im]

theorem imaginaryPart_iterated_derivative (p : ℂ[X]) (k : ℕ) :
    derivative^[k] (imaginaryPart p) = imaginaryPart (derivative^[k] p) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, imaginaryPart_derivative]

theorem iterated_derivative_comp_linear (p : ℂ[X]) (u v : ℂ) (k : ℕ) :
    derivative^[k] (p.comp (C u * X + C v)) =
      C (u ^ k) * (derivative^[k] p).comp (C u * X + C v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, derivative_comp,
      derivative_add, derivative_mul, derivative_C, zero_mul, derivative_X, mul_one,
      zero_add, add_zero, pow_succ, C_mul]
    ring

theorem realSlice_iterated_derivative (p : ℂ[X]) (u : ℂ) (h : ℝ) (k : ℕ) :
    derivative^[k] (realSlice p u h) =
      imaginaryPart (C (u ^ k) * (derivative^[k] p).comp
        (C u * X + C (u * (h : ℂ) * Complex.I))) := by
  rw [realSlice, imaginaryPart_iterated_derivative, iterated_derivative_comp_linear]

/-- The actual cubic left by differentiating a real slice `n-3` times.
No numerical surrogate for its coefficients is used. -/
def sliceCubic (p : ℂ[X]) (u : ℂ) (h : ℝ) : Cubic ℝ :=
  let S := derivative^[p.natDegree - 3] (realSlice p u h)
  ⟨S.coeff 3, S.coeff 2, S.coeff 1, S.coeff 0⟩

theorem sliceCubic_toPoly (p : ℂ[X]) (u : ℂ) (h : ℝ) (hn : 3 ≤ p.natDegree) :
    (sliceCubic p u h).toPoly = derivative^[p.natDegree - 3] (realSlice p u h) := by
  have hdeg : (derivative^[p.natDegree - 3] (realSlice p u h)).natDegree ≤ 3 := by
    have hi := natDegree_iterate_derivative (realSlice p u h) (p.natDegree - 3)
    have hs := realSlice_natDegree_le p u h
    omega
  ext j
  by_cases hj : j ≤ 3
  · interval_cases j <;> simp [sliceCubic]
  · rw [Cubic.coeff_eq_zero (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

theorem sliceCubic_discr_neg_intersection_bound (p : ℂ[X]) (θ h : ℝ)
    (hn : 3 ≤ p.natDegree)
    (hs : realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h ≠ 0)
    (hd : (sliceCubic p (Complex.exp ((θ : ℂ) * Complex.I)) h).discr < 0) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h ≤ (p.natDegree - 2 : ℕ) := by
  have hh := intersection_count_le_of_cubic_derivative p θ h (p.natDegree - 3)
    (sliceCubic p (Complex.exp ((θ : ℂ) * Complex.I)) h) hs
    (sliceCubic_toPoly p _ h hn).symm hd
  have heq : p.natDegree - 3 + 1 = p.natDegree - 2 := by omega
  simpa only [heq] using hh

/-- The manuscript's expanded discriminant identity is an exact real
polynomial identity, including degenerate coefficient configurations. -/
theorem cubic_slice_discriminant_identity (X₀ Y j₀ j₁ c h : ℝ)
    (hunit : X₀ ^ 2 + Y ^ 2 = 1) :
    (Cubic.mk Y (3 * h * X₀) (j₁ - 3 * h ^ 2 * Y)
      (c + h * j₀ - h ^ 3 * X₀)).discr =
    -27 * ((h * (Y * j₀ - X₀ * j₁) + Y * c) ^ 2 +
      (4 / 27 : ℝ) * Y * j₁ ^ 3 + h ^ 2 *
        (4 * h * X₀ * c - (4 / 3 : ℝ) * j₁ ^ 2 +
          4 * h ^ 2 * (X₀ * j₀ + Y * j₁ - h ^ 2))) := by
  dsimp only [Cubic.discr]
  linear_combination 108 * h ^ 6 * (X₀ ^ 2 + Y ^ 2 + 1) * hunit -
    108 * h ^ 4 * (X₀ * j₀ + Y * j₁) * hunit -
    108 * h ^ 3 * X₀ * c * hunit + 36 * h ^ 2 * j₁ ^ 2 * hunit

end EHP
end
end


namespace EHP
noncomputable section
open Polynomial Complex MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology
def targetAngleCount (f : ℝ → ℂ) (φ : ℝ) : ℝ≥0∞ :=
  ({x : ℝ | (Complex.exp (-(φ : ℂ) * Complex.I) * f x).im = 0}.encard : ℝ≥0∞)

def polynomialAngularCount (P : ℂ[X]) (φ θ h : ℝ) : ℝ≥0∞ :=
  targetAngleCount (fun x : ℝ => P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
    ((x : ℂ) + (h : ℂ) * Complex.I))) φ

theorem angle_count_zero_eq (P : ℂ[X]) (θ h : ℝ) :
    polynomialAngularCount P 0 θ h = curveIntersectionCount {z : ℂ | (P.eval z).im = 0} θ h := by
  rw [polynomial_intersection_count_eq]
  simp only [polynomialAngularCount,targetAngleCount,sliceIntersectionParameters,
    Complex.ofReal_zero,neg_zero,zero_mul,Complex.exp_zero,one_mul]

end
end EHP
open EHP Polynomial MeasureTheory Set Filter
open scoped ENNReal

/-! Draft verifier for the outward-rounded midpoint screen. Not kernel checked. -/


namespace EHP.Certificates

/-- Closed real interval with integer endpoints. Products are exact at
the four vertices, so no rounding convention is needed. -/
structure IntSpan where
  lo : ℤ
  hi : ℤ
  deriving Inhabited

namespace IntSpan

def Contains (I : IntSpan) (x : ℝ) : Prop := (I.lo:ℝ)  ≤  x ∧ x  ≤  (I.hi:ℝ)
def point (a : ℤ) : IntSpan := ⟨a,a⟩
def add (I J : IntSpan) : IntSpan := ⟨I.lo+J.lo,I.hi+J.hi⟩
def sub (I J : IntSpan) : IntSpan := ⟨I.lo-J.hi,I.hi-J.lo⟩
def neg (I : IntSpan) : IntSpan := ⟨-I.hi,-I.lo⟩
def scale (n : ℕ) (I : IntSpan) : IntSpan := ⟨(n:ℤ)*I.lo,(n:ℤ)*I.hi⟩
def mul (I J : IntSpan) : IntSpan :=
  let a := I.lo*J.lo
  let b := I.lo*J.hi
  let c := I.hi*J.lo
  let d := I.hi*J.hi
  ⟨min (min a b) (min c d),max (max a b) (max c d)⟩
def absLo (I : IntSpan) : ℤ := max 0 (max I.lo (-I.hi))
def absHi (I : IntSpan) : ℤ := max (-I.lo) I.hi
def square (I : IntSpan) : IntSpan := ⟨I.absLo^2,I.absHi^2⟩

theorem point_mem (a : ℤ) : (point a).Contains (a:ℝ) := ⟨le_rfl,le_rfl⟩

theorem add_mem {I J : IntSpan} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.add J).Contains (x+y) := by
  simpa only [Contains,add,Int.cast_add] using ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩

theorem sub_mem {I J : IntSpan} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.sub J).Contains (x-y) := by
  simpa only [Contains,sub,Int.cast_sub] using ⟨sub_le_sub hx.1 hy.2,sub_le_sub hx.2 hy.1⟩

theorem neg_mem {I : IntSpan} {x : ℝ} (hx : I.Contains x) :
    I.neg.Contains (-x) := by
  simpa only [Contains,neg,Int.cast_neg] using ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩

theorem scale_mem (n : ℕ) {I : IntSpan} {x : ℝ} (hx : I.Contains x) :
    (scale n I).Contains ((n:ℝ)*x) := by
  simpa only [Contains,scale,Int.cast_mul,Int.cast_natCast] using
    ⟨mul_le_mul_of_nonneg_left hx.1 (Nat.cast_nonneg n : (0:ℝ) ≤ n),
     mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg n : (0:ℝ) ≤ n)⟩

private theorem between_mul {u v t L U : ℝ} (k : ℝ) (hu : u ≤ t) (hv : t ≤ v)
    (hl : L ≤ u*k ∧ L ≤ v*k) (hh : u*k ≤ U ∧ v*k ≤ U) : L ≤ t*k ∧ t*k ≤ U := by
  by_cases h : 0 ≤ k
  · exact ⟨hl.1.trans (mul_le_mul_of_nonneg_right hu h),
      (mul_le_mul_of_nonneg_right hv h).trans hh.2⟩
  · exact ⟨hl.2.trans (mul_le_mul_of_nonpos_right hv (le_of_not_ge h)),
      (mul_le_mul_of_nonpos_right hu (le_of_not_ge h)).trans hh.1⟩

theorem mul_mem {I J : IntSpan} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.mul J).Contains (x*y) := by
  let L := ((I.mul J).lo:ℝ)
  let U := ((I.mul J).hi:ℝ)
  have hcorn : (L ≤ (I.lo:ℝ)*J.lo ∧ L ≤ (I.lo:ℝ)*J.hi) ∧
      (L ≤ (I.hi:ℝ)*J.lo ∧ L ≤ (I.hi:ℝ)*J.hi) ∧
      ((I.lo:ℝ)*J.lo ≤ U ∧ (I.lo:ℝ)*J.hi ≤ U) ∧
      ((I.hi:ℝ)*J.lo ≤ U ∧ (I.hi:ℝ)*J.hi ≤ U) := by
    dsimp [L,U,mul]
    push_cast
    simp [min_le_iff,le_max_iff]
  have l := between_mul (I.lo:ℝ) hy.1 hy.2 (by simpa only [mul_comm] using hcorn.1)
    (by simpa only [mul_comm] using hcorn.2.2.1)
  have r := between_mul (I.hi:ℝ) hy.1 hy.2 (by simpa only [mul_comm] using hcorn.2.1)
    (by simpa only [mul_comm] using hcorn.2.2.2)
  rw [mul_comm y] at l r
  exact between_mul y hx.1 hx.2 ⟨l.1,r.1⟩ ⟨l.2,r.2⟩

theorem square_mem {I : IntSpan} {x : ℝ} (hx : I.Contains x) :
    I.square.Contains (x^2) := by
  have hl : (I.absLo:ℝ) ≤ |x| := by
    simp only [absLo,Int.cast_max,Int.cast_zero,Int.cast_neg,max_le_iff]
    exact ⟨abs_nonneg _,hx.1.trans (le_abs_self _),(neg_le_neg hx.2).trans (neg_le_abs _)⟩
  have hu : |x| ≤ (I.absHi:ℝ) := by
    simp only [absHi,Int.cast_max,Int.cast_neg]
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left (-(I.lo:ℝ)) (I.hi:ℝ))).trans
      (by simpa using hx.1),hx.2.trans (le_max_right _ _)⟩
  have h₀ : (0:ℝ) ≤ (I.absLo:ℝ) := by exact_mod_cast (le_max_left 0 (max I.lo (-I.hi)))
  constructor
  · simpa only [square,Int.cast_pow,sq_abs] using (pow_le_pow_left₀ h₀ hl 2)
  · simpa only [square,Int.cast_pow,sq_abs] using (pow_le_pow_left₀ (abs_nonneg x) hu 2)

end IntSpan

/-- Both coordinates have the same implicit scale, supplied by the caller. -/
structure IntRectangle where
  re : IntSpan
  im : IntSpan
  deriving Inhabited

namespace IntRectangle

def Contains (I : IntRectangle) (z : ℂ) : Prop := I.re.Contains z.re ∧ I.im.Contains z.im
def realPoint (a : ℤ) : IntRectangle := ⟨.point a,.point 0⟩
def add (I J : IntRectangle) : IntRectangle := ⟨I.re.add J.re,I.im.add J.im⟩
def sub (I J : IntRectangle) : IntRectangle := ⟨I.re.sub J.re,I.im.sub J.im⟩
def neg (I : IntRectangle) : IntRectangle := ⟨I.re.neg,I.im.neg⟩
def scale (n : ℕ) (I : IntRectangle) : IntRectangle := ⟨.scale n I.re,.scale n I.im⟩
def mul (I J : IntRectangle) : IntRectangle :=
  ⟨(I.re.mul J.re).sub (I.im.mul J.im),(I.re.mul J.im).add (I.im.mul J.re)⟩
def square (I : IntRectangle) : IntRectangle :=
  ⟨I.re.square.sub I.im.square,.scale 2 (I.re.mul I.im)⟩
def normSq (I : IntRectangle) : IntSpan := I.re.square.add I.im.square
def det (I J : IntRectangle) : IntSpan := (I.re.mul J.im).sub (I.im.mul J.re)

theorem realPoint_mem (a : ℤ) : (realPoint a).Contains (a:ℂ) := by
  simpa only [Contains,realPoint,Complex.intCast_re,Complex.intCast_im,Int.cast_zero] using
    And.intro (IntSpan.point_mem a) (IntSpan.point_mem 0)

theorem add_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.add J).Contains (z+w) := ⟨IntSpan.add_mem hz.1 hw.1,IntSpan.add_mem hz.2 hw.2⟩

theorem sub_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.sub J).Contains (z-w) := ⟨IntSpan.sub_mem hz.1 hw.1,IntSpan.sub_mem hz.2 hw.2⟩

theorem neg_mem {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    I.neg.Contains (-z) := ⟨IntSpan.neg_mem hz.1,IntSpan.neg_mem hz.2⟩

theorem scale_mem (n : ℕ) {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    (scale n I).Contains ((n:ℂ)*z) := by
  simpa only [Contains,scale,Complex.mul_re,Complex.mul_im,Complex.natCast_re,
    Complex.natCast_im,zero_mul,sub_zero,zero_add,add_zero] using
    And.intro (IntSpan.scale_mem n hz.1) (IntSpan.scale_mem n hz.2)

theorem mul_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.mul J).Contains (z*w) := by
  simp only [Contains,mul,Complex.mul_re,Complex.mul_im]
  exact ⟨IntSpan.sub_mem (IntSpan.mul_mem hz.1 hw.1) (IntSpan.mul_mem hz.2 hw.2),
    IntSpan.add_mem (IntSpan.mul_mem hz.1 hw.2) (IntSpan.mul_mem hz.2 hw.1)⟩

theorem square_mem {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    I.square.Contains (z^2) := by
  have hr := IntSpan.sub_mem (IntSpan.square_mem hz.1) (IntSpan.square_mem hz.2)
  have hi := IntSpan.scale_mem 2 (IntSpan.mul_mem hz.1 hz.2)
  simp only [Contains,square,pow_two,Complex.mul_re,Complex.mul_im]
  constructor
  · simpa only [sq] using hr
  · rw [show z.re*z.im+z.im*z.re=2*(z.re*z.im) by ring]
    exact hi

theorem normSq_mem {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    I.normSq.Contains (‖z‖^2) := by
  rw [Complex.sq_norm,Complex.normSq_apply,←sq,←sq]
  exact IntSpan.add_mem (IntSpan.square_mem hz.1) (IntSpan.square_mem hz.2)

theorem det_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.det J).Contains (z.re*w.im-z.im*w.re) :=
  IntSpan.sub_mem (IntSpan.mul_mem hz.1 hw.2) (IntSpan.mul_mem hz.2 hw.1)

end IntRectangle
end EHP.Certificates


noncomputable section

open scoped BigOperators

namespace EHP

/-- Integer derivatives at zero, in the order `(sin, cos)`. -/
def trigZeroCoeff : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | n + 1 => ((trigZeroCoeff n).2, -(trigZeroCoeff n).1)

theorem trigZeroCoeff_spec (n : ℕ) :
    iteratedDeriv n Real.sin 0 = ((trigZeroCoeff n).1 : ℝ) ∧
    iteratedDeriv n Real.cos 0 = ((trigZeroCoeff n).2 : ℝ) := by
  induction n with
  | zero => simp [trigZeroCoeff]
  | succ n ih =>
    simp only [Real.iteratedDeriv_add_one_sin, Real.iteratedDeriv_add_one_cos,
      Pi.neg_apply, trigZeroCoeff, Int.cast_neg]
    exact ⟨ih.2, congrArg Neg.neg ih.1⟩

def sinTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ((trigZeroCoeff k).1 : ℝ) * x ^ k / (k.factorial : ℝ)

def cosTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ((trigZeroCoeff k).2 : ℝ) * x ^ k / (k.factorial : ℝ)

/-- A Taylor bound with the factorial of the first omitted degree. -/
theorem taylor_at_zero_bound (f : ℝ → ℝ) (n : ℕ) (x : ℝ)
    (hf : ContDiff ℝ ⊤ f) (hb : ∀ y, |iteratedDeriv (n + 1) f y|  ≤  1) :
    |f x - ∑ k ∈ Finset.range (n + 1),
      iteratedDeriv k f 0 * x ^ k / (k.factorial : ℝ)|  ≤ 
        |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  by_cases hx : x = 0
  · subst x
    have hz : (∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f 0 * (0 : ℝ) ^ k / (k.factorial : ℝ)) = f 0 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k hk hk0
        simp [zero_pow hk0]
      · simp
    rw [hz]
    simp
  have hneq : (0 : ℝ)  ≠  x := Ne.symm hx
  have hT := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hneq
    ((hf.of_le (by simp)).contDiffOn)
  obtain ⟨y, _, hy⟩ := hT
  have hpoly : taylorWithinEval f n (Set.uIcc 0 x) 0 x =
      ∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f 0 * x ^ k / (k.factorial : ℝ) := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k hk
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hneq)
      ((hf.of_le (by simp)).contDiffAt) (Set.left_mem_uIcc)]
    simp only [sub_zero, smul_eq_mul]
    ring
  rw [hpoly, sub_zero] at hy
  rw [hy, abs_div, abs_mul, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (n + 1).factorial : (0 : ℝ)  ≤  _)]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) (hb y))
    (Nat.cast_nonneg _)

theorem sinTaylor_error (n : ℕ) (x : ℝ) :
    |Real.sin x - sinTaylor n x|  ≤  |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  simpa only [sinTaylor, (trigZeroCoeff_spec _).1] using
    taylor_at_zero_bound Real.sin n x Real.contDiff_sin
      (Real.abs_iteratedDeriv_sin_le_one (n + 1))

theorem cosTaylor_error (n : ℕ) (x : ℝ) :
    |Real.cos x - cosTaylor n x|  ≤  |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  simpa only [cosTaylor, (trigZeroCoeff_spec _).2] using
    taylor_at_zero_bound Real.cos n x Real.contDiff_cos
      (Real.abs_iteratedDeriv_cos_le_one (n + 1))

/-- Rational data enclose a sine value once the polynomial and remainder
bounds have been checked. -/
theorem sin_mem_of_taylor (n : ℕ) (x a b e : ℝ)
    (ha : a + e  ≤  sinTaylor n x) (hb : sinTaylor n x  ≤  b - e)
    (he : |x| ^ (n + 1) / ((n + 1).factorial : ℝ)  ≤  e) :
    Real.sin x ∈ Set.Icc a b := by
  have H := abs_le.mp ((sinTaylor_error n x).trans he)
  constructor <;> linarith

theorem cos_mem_of_taylor (n : ℕ) (x a b e : ℝ)
    (ha : a + e  ≤  cosTaylor n x) (hb : cosTaylor n x  ≤  b - e)
    (he : |x| ^ (n + 1) / ((n + 1).factorial : ℝ)  ≤  e) :
    Real.cos x ∈ Set.Icc a b := by
  have H := abs_le.mp ((cosTaylor_error n x).trans he)
  constructor <;> linarith

/-- Evaluation at a rational center also encloses a nearby irrational
argument. The displacement is controlled by the exact Lipschitz constant. -/
theorem sin_mem_of_taylor_center (n : ℕ) (x y a b e δ : ℝ)
    (ha : a + e + δ  ≤  sinTaylor n y) (hb : sinTaylor n y  ≤  b - e - δ)
    (he : |y| ^ (n + 1) / ((n + 1).factorial : ℝ)  ≤  e)
    (hδ : |x - y|  ≤  δ) : Real.sin x ∈ Set.Icc a b := by
  have happrox := abs_le.mp ((sinTaylor_error n y).trans he)
  have hnear := abs_le.mp ((Real.abs_sin_sub_sin_le x y).trans hδ)
  constructor <;> linarith

theorem cos_mem_of_taylor_center (n : ℕ) (x y a b e δ : ℝ)
    (ha : a + e + δ  ≤  cosTaylor n y) (hb : cosTaylor n y  ≤  b - e - δ)
    (he : |y| ^ (n + 1) / ((n + 1).factorial : ℝ)  ≤  e)
    (hδ : |x - y|  ≤  δ) : Real.cos x ∈ Set.Icc a b := by
  have happrox := abs_le.mp ((cosTaylor_error n y).trans he)
  have hnear := abs_le.mp ((Real.abs_cos_sub_cos_le x y).trans hδ)
  constructor <;> linarith

end EHP


namespace EHP.Certificates.QuinticSineGrid

noncomputable def angle (k : ℕ) : ℝ := k*Real.pi/512

/-- Numerator of the degree-eleven Taylor polynomial of sine at 355k/57856,
with common denominator 11! · 57856¹¹. -/
def numerator (k : ℕ) : ℤ :=
  let x : ℤ := 355*k
  let d : ℤ := 57856
  x*(39916800*d^10 - 6652800*x^2*d^8 + 332640*x^4*d^6 -
      7920*x^6*d^4 + 110*x^8*d^2 - x^10)

def denominator : ℤ := 39916800*57856^11

def quarterCheck (a : ℕ → ℤ) (k : ℕ) : Bool :=
  decide (|denominator * a k - 65536*numerator k|  ≤  denominator)

private theorem taylor_numerator (k : ℕ) :
    (denominator:ℝ) * EHP.sinTaylor 12 (355*(k:ℝ)/57856) = (numerator k:ℝ) := by
  simp only [numerator,denominator,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_pow]
  norm_num [EHP.sinTaylor, Finset.sum_range_succ,EHP.trigZeroCoeff,Nat.factorial]
  ring

private theorem quarter_correct (a : ℕ → ℤ) (k : ℕ) (hk : k ≤ 256) (hc : quarterCheck a k=true) :
    |65536 * Real.sin (angle k) - (a k:ℝ)|  ≤  2 := by
  let x := 355*(k:ℝ)/57856
  have hk₀ : (0:ℝ)  ≤  k := Nat.cast_nonneg k
  have hk₁ : (k:ℝ)  ≤  256 := by exact_mod_cast hk
  have hdist : |angle k - x|  ≤  1/1000000 := by
    have hπ : |Real.pi-355/113|  ≤  1/1000000 := by
      rw [abs_le]; constructor <;> linarith only [Real.pi_gt_d6,Real.pi_lt_d6]
    have hform : angle k - x = ((k:ℝ)/512) * (Real.pi-355/113) := by dsimp [angle,x]; ring
    rw [hform,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)/512)]
    calc
      _  ≤  (k:ℝ)/512*(1/1000000) := mul_le_mul_of_nonneg_left hπ (by positivity)
      _  ≤  _ := by linarith only [hk₁]
  have hnear := (Real.abs_sin_sub_sin_le (angle k) x).trans hdist
  have hx : |x|  ≤  2 := by
    rw [abs_of_nonneg (by dsimp [x]; positivity)]
    dsimp [x]; linarith only [hk₁]
  have hT := EHP.sinTaylor_error 12 x
  have htail : |Real.sin x-EHP.sinTaylor 12 x|  ≤  (1/100000:ℝ) := by
    refine hT.trans ?_
    have hb := pow_le_pow_left₀ (abs_nonneg x) hx 13
    norm_num [Nat.factorial] at hb ⊢
    linarith only [hb]
  have hnum : |denominator*a k - 65536*numerator k|  ≤  denominator := of_decide_eq_true hc
  have hr : |(denominator:ℝ)*(a k:ℝ)-65536*(numerator k:ℝ)|  ≤  (denominator:ℝ) := by
    exact_mod_cast hnum
  rw [←taylor_numerator k] at hr
  change |(denominator:ℝ)*(a k:ℝ)-65536*((denominator:ℝ)*EHP.sinTaylor 12 x)|  ≤  _ at hr
  have hpos : 0 < (denominator:ℝ) := by norm_num [denominator]
  have hfactor : (denominator:ℝ)*(a k:ℝ)-65536*((denominator:ℝ)*EHP.sinTaylor 12 x) =
      (denominator:ℝ)*((a k:ℝ)-65536*EHP.sinTaylor 12 x) := by ring
  rw [hfactor,abs_mul,abs_of_pos hpos] at hr
  have herr : |(a k:ℝ)-65536*EHP.sinTaylor 12 x|  ≤  1 :=
    le_of_mul_le_mul_left (by simpa only [mul_one] using hr :
      (denominator:ℝ) * |(a k:ℝ)-65536*EHP.sinTaylor 12 x|  ≤  (denominator:ℝ)*1) hpos
  rcases abs_le.mp hnear with ⟨ha,hb⟩
  rcases abs_le.mp htail with ⟨hc,hd⟩
  rcases abs_le.mp herr with ⟨he,hf⟩
  rw [abs_le]
  constructor <;> linarith only [ha,hb,hc,hd,he,hf]

def sample (a : ℕ → ℤ) (k : ℕ) : ℤ :=
  let r := k % 1024
  if r ≤ 256 then a r else if r ≤ 512 then a (512-r)
  else if r ≤ 768 then -a (r-512) else -a (1024-r)

private theorem sin_mod_angle (k : ℕ) :
    Real.sin (angle k)=Real.sin (angle (k%1024)) := by
  have hk : (k : ℝ)=(k%1024 : ℕ)+1024*(k/1024 : ℕ) := by
    exact_mod_cast (Nat.mod_add_div k 1024).symm
  have he : angle k=angle (k%1024)+((k/1024:ℕ):ℝ)*(2*Real.pi) := by
    unfold angle
    conv_lhs => rw [hk]
    ring
  rw [he,Real.sin_add_nat_mul_two_pi]

theorem sample_correct (a : ℕ → ℤ) (hv : (List.range 257).all (quarterCheck a)=true) (k : ℕ) :
    |65536*Real.sin (angle k)-(sample a k:ℝ)|  ≤  2 := by
  have hQ (j : ℕ) (hj : j ≤ 256) := quarter_correct a j hj
    (List.all_eq_true.mp hv j (List.mem_range.mpr (by omega)))
  let r := k%1024
  have hr : r<1024 := Nat.mod_lt k (by decide)
  rw [sin_mod_angle]
  change |65536*Real.sin (angle r)-((if r ≤ 256 then a r else if r ≤ 512 then a (512-r)
    else if r ≤ 768 then -a (r-512) else -a (1024-r):ℤ):ℝ)| ≤ 2
  split_ifs with h₁ h₂ h₃
  · exact hQ r h₁
  · have H := hQ (512-r) (by omega)
    have he : angle (512-r)=Real.pi-angle r := by
      unfold angle; rw [Nat.cast_sub h₂]; norm_num; ring
    simpa only [he,Real.sin_pi_sub] using H
  · have hn : 512 ≤ r := by omega
    have H := hQ (r-512) (by omega)
    have he : angle r=angle (r-512)+Real.pi := by
      unfold angle; rw [Nat.cast_sub hn]; norm_num; ring
    rw [he,Real.sin_add_pi,Int.cast_neg,show
      65536*(-Real.sin (angle (r-512)))- -(a (r-512):ℝ) =
      -(65536*Real.sin (angle (r-512))-(a (r-512):ℝ)) by ring,abs_neg]
    exact H
  · have hn : r ≤ 1024 := hr.le
    have H := hQ (1024-r) (by omega)
    have he : angle r=2*Real.pi-angle (1024-r) := by
      unfold angle; rw [Nat.cast_sub hn]; norm_num; ring
    rw [he,Real.sin_two_pi_sub,Int.cast_neg,show
      65536*(-Real.sin (angle (1024-r)))- -(a (1024-r):ℝ) =
      -(65536*Real.sin (angle (1024-r))-(a (1024-r):ℝ)) by ring,abs_neg]
    exact H

def span (a : ℕ → ℤ) (k : ℕ) : IntSpan := ⟨sample a k - 2,sample a k + 2⟩

theorem sin_mem (a : ℕ → ℤ) (hv : (List.range 257).all (quarterCheck a)=true) (k : ℕ) :
    (span a k).Contains (65536*Real.sin (angle k)) := by
  have hh := abs_le.mp (sample_correct a hv k)
  simp only [IntSpan.Contains,span,Int.cast_add,Int.cast_sub,Int.cast_ofNat]
  constructor <;> linarith only [hh.1,hh.2]

theorem cos_mem (a : ℕ → ℤ) (hv : (List.range 257).all (quarterCheck a)=true) (k : ℕ) :
    (span a (k+256)).Contains (65536*Real.cos (angle k)) := by
  have h := sin_mem a hv (k+256)
  rw [show angle (k+256)=angle k+Real.pi/2 by unfold angle; push_cast; ring,Real.sin_add_pi_div_two] at h
  exact h

end EHP.Certificates.QuinticSineGrid

namespace EHP.Certificates.QuinticPaired

def packedQuarter : ℕ → ℕ
  | 0 => 0xbc3857d828cc12d508a203ec81c420c8f057f025b00fb40648025b00c9003240000
  | 1 => 0x18330bb6c5aa02bc4151b8a2a84e3a25901201089cc41ca1f560ee3870dc354e1917
  | 2 => 0x246711d348b9444472161904f87f723e331e568ec98733e38171b470d41466f631f1
  | 3 => 0x304197c38bb305c222d55164c4af70563e2a6194d1ca394504d27679354097a04a50
  | 4 => 0x3ba51d794e900731938d89c124ddbe6d7436041aa6cd25a67bd332699370c6d461f7
  | 5 => 0x467522e69149088f543d0a192d09e8839c41212039cff167e2e3e681edc0f41e78ad
  | 6 => 0x5097a7fd93d789d7f4e2126c093384987f4b9e257d929609368490f2434d1f0e8e39
  | 7 => 0x59f3acb216350b08557b0ab8ed5a28abeb55602a65150cca7365302a9349473aa267
  | 8 => 0x6271b0f8985bcc1d860682ff1d7d78bdae5e502ee3d74f8b9685c292dce96c40b504
  | 9 => 0x69fd34c61a466d14d683233de99d1acd9f665732eed958ec9d1646c31f798dc4c5e4
  | 10 => 0x708338119bf06debe6efb374b5b8c2db946d62367c9b23cd8486bb835a55ab72d4db
  | 11 => 0x75f43ad2dd556ea0974b2ba2fdd02ce76b735f3983dcabce4aa71fa38cf1c504e1c5
  | 12 => 0x7a423d02de722f314794a3c84de31ef10978403bfd5ded0eed877233b6c9da38ec83
  | 13 => 0x7d62be9cdf43cf9c77cb73e449f168f8537bf8bde2dee48f6ba7b26bd779eadaf4fa
  | 14 => 0x7f4dbf9c1fc86fe137ef03f6adfae8fd3a7e7f3f2fdf8fcfc3b7dfabeeb1f6c2fb14
  | 15 => 0x7fff3ffedffe8ffec7ff0bff4dff86ffb17fce3fe11fed4ff4e7f97bfc39fdd4fec4
  | 16 => 0xffff
  | _ => 0

def quarter (k : ℕ) : ℤ :=
  (((packedQuarter (k/16)) >>> (17*(k%16))) % 131072 : ℕ)

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem quarter_valid : (List.range 257).all (QuinticSineGrid.quarterCheck quarter) = true := by
  decide +kernel

end EHP.Certificates.QuinticPaired



noncomputable section

open Polynomial

namespace EHP

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem centered_cubic_derivative_coefficients (p : ℂ[X]) (hp : p.Monic)
    (hn : 3  ≤  p.natDegree) (hc : IsCentered p) :
    derivative^[p.natDegree - 3] p =
      (Cubic.mk (p.natDegree.descFactorial (p.natDegree - 3) : ℂ) 0
        (((p.natDegree - 2).descFactorial (p.natDegree - 3) : ℂ) * p.coeff (p.natDegree - 2))
        (((p.natDegree - 3).descFactorial (p.natDegree - 3) : ℂ) * p.coeff (p.natDegree - 3))).toPoly := by
  change p.coeff (p.natDegree - 1) = 0 at hc
  have hdeg : (derivative^[p.natDegree - 3] p).natDegree  ≤  3 := by
    have hh := natDegree_iterate_derivative p (p.natDegree - 3)
    omega
  have h3 : 3 + (p.natDegree - 3) = p.natDegree := by omega
  have h2 : 2 + (p.natDegree - 3) = p.natDegree - 1 := by omega
  have h1 : 1 + (p.natDegree - 3) = p.natDegree - 2 := by omega
  ext j
  by_cases hj : j  ≤  3
  · interval_cases j
    · simp [coeff_iterate_derivative, nsmul_eq_mul]
    · simp [coeff_iterate_derivative, h1, nsmul_eq_mul]
    · simp [coeff_iterate_derivative, h2, hc]
    · simp [coeff_iterate_derivative, h3, hp.coeff_natDegree, nsmul_eq_mul]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), Cubic.coeff_eq_zero (by omega)]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem imaginaryPart_C_ofReal_mul (L : ℝ) (p : ℂ[X]) :
    imaginaryPart (C (L : ℂ) * p) = C L * imaginaryPart p := by
  ext j
  simp [coeff_C_mul, Complex.mul_im]

/- Expanding a translated complex cubic and taking imaginary parts
produces the real cubic used by the discriminant certificate. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem imaginaryPart_translated_cubic (E J K : ℂ) (h : ℝ) :
    imaginaryPart (C E * (X + C ((h : ℂ) * Complex.I)) ^ 3 +
      C J * (X + C ((h : ℂ) * Complex.I)) + C K) =
    (Cubic.mk E.im (3 * h * E.re) (J.im - 3 * h ^ 2 * E.im)
      (K.im + h * J.re - h ^ 3 * E.re)).toPoly := by
  apply Polynomial.funext
  intro x
  rw [imaginaryPart_eval]
  simp only [Cubic.toPoly, eval_add, eval_mul, eval_C, eval_X, eval_one,
    pow_succ, pow_zero, mul_one, Complex.add_im, Complex.add_re, Complex.mul_im,
    Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, Complex.I_re, Complex.I_im,
    Complex.one_re, Complex.one_im]
  ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem realSlice_normalized_cubic_derivative (p : ℂ[X]) (u : ℂ) (h : ℝ) (k : ℕ)
    (L : ℝ) (A B : ℂ)
    (hder : derivative^[k] p = C (L : ℂ) * (X ^ 3 + C A * X + C B)) :
    derivative^[k] (realSlice p u h) =
      C L * (Cubic.mk (u ^ k * u ^ 3).im (3 * h * (u ^ k * u ^ 3).re)
        ((u ^ k * A * u).im - 3 * h ^ 2 * (u ^ k * u ^ 3).im)
        ((u ^ k * B).im + h * (u ^ k * A * u).re -
          h ^ 3 * (u ^ k * u ^ 3).re)).toPoly := by
  rw [realSlice_iterated_derivative, hder]
  have heq : C (u ^ k) * (C (L : ℂ) * (X ^ 3 + C A * X + C B)).comp
      (C u * X + C (u * (h : ℂ) * Complex.I)) =
      C (L : ℂ) * (C (u ^ k * u ^ 3) * (X + C ((h : ℂ) * Complex.I)) ^ 3 +
        C (u ^ k * A * u) * (X + C ((h : ℂ) * Complex.I)) + C (u ^ k * B)) := by
    simp only [mul_comp, add_comp, pow_comp, C_comp, X_comp, C_mul, C_pow]
    ring
  rw [heq, imaginaryPart_C_ofReal_mul, imaginaryPart_translated_cubic]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem exists_normalized_cubic_derivative (p : ℂ[X]) (hp : p.Monic)
    (hn : 3  ≤  p.natDegree) (hc : IsCentered p) :
    ∃ (L : ℝ) (A B : ℂ), 0  <  L ∧
      derivative^[p.natDegree - 3] p = C (L : ℂ) * (X ^ 3 + C A * X + C B) := by
  let l := p.natDegree.descFactorial (p.natDegree - 3)
  have hl : 0  <  l := Nat.descFactorial_pos.mpr (by omega)
  have hlC : (l : ℂ)  ≠  0 := Nat.cast_ne_zero.mpr hl.ne'
  let A₀ := ((p.natDegree - 2).descFactorial (p.natDegree - 3) : ℂ) * p.coeff (p.natDegree - 2)
  let B₀ := ((p.natDegree - 3).descFactorial (p.natDegree - 3) : ℂ) * p.coeff (p.natDegree - 3)
  refine ⟨(l : ℝ), A₀ / (l : ℂ), B₀ / (l : ℂ), by exact_mod_cast hl, ?_⟩
  have hA : (l : ℂ) * (A₀ / (l : ℂ)) = A₀ := by field_simp
  have hB : (l : ℂ) * (B₀ / (l : ℂ)) = B₀ := by field_simp
  rw [centered_cubic_derivative_coefficients p hp hn hc]
  simp only [Complex.ofReal_natCast, Cubic.toPoly, C_0, zero_mul, add_zero]
  change C (l : ℂ) * X ^ 3 + C A₀ * X + C B₀ = _
  rw [mul_add, mul_add, ← mul_assoc (C (l : ℂ)), ← C_mul, ← C_mul, hA, hB]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem cubic_discr_real_scale (P : Cubic ℝ) (L : ℝ) :
    (Cubic.mk (L * P.a) (L * P.b) (L * P.c) (L * P.d)).discr = L ^ 4 * P.discr := by
  dsimp only [Cubic.discr]
  ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem cubic_toPoly_real_scale (P : Cubic ℝ) (L : ℝ) :
    (Cubic.mk (L * P.a) (L * P.b) (L * P.c) (L * P.d)).toPoly = C L * P.toPoly := by
  simp only [Cubic.toPoly, C_mul]
  ring

end EHP

namespace EHP
noncomputable section
open Polynomial Complex Set MeasureTheory Filter Finset
open scoped Topology ENNReal NNReal
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def cubicSliceTest (E J : ℂ) (c h : ℝ) : ℝ :=
  (h * (E * star J).im + E.im * c) ^ 2 + (4 / 27 : ℝ) * E.im * J.im ^ 3 +
    h ^ 2 * (4 * h * E.re * c - (4 / 3 : ℝ) * J.im ^ 2 +
      4 * h ^ 2 * ((E * star J).re - h ^ 2))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem cubicSliceTest_discriminant (E J : ℂ) (c h : ℝ) (hE : ‖E‖ = 1) :
    (Cubic.mk E.im (3 * h * E.re) (J.im - 3 * h ^ 2 * E.im)
      (c + h * J.re - h ^ 3 * E.re)).discr = -27 * cubicSliceTest E J c h := by
  have hu : E.re ^ 2 + E.im ^ 2 = 1 := by
    have hh := Complex.sq_norm E
    rw [hE, Complex.normSq_apply] at hh
    nlinarith
  rw [cubic_slice_discriminant_identity E.re E.im J.re J.im c h hu]
  simp only [cubicSliceTest, Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    mul_neg, sub_neg_eq_add]
  ring

/- Positivity of the explicit test gives two missing intersections for
the original slice, without replacing it by an assumed root count. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem intersection_bound_of_cubicSliceTest (p : ℂ[X]) (θ h : ℝ)
    (hn : 3  ≤  p.natDegree) (L : ℝ) (A B : ℂ) (hL : L  ≠  0)
    (hder : derivative^[p.natDegree - 3] p = C (L : ℂ) * (X ^ 3 + C A * X + C B))
    (hs : realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h  ≠  0)
    (hpos : 0  <  cubicSliceTest
      (Complex.exp ((θ : ℂ) * Complex.I) ^ (p.natDegree - 3) *
        Complex.exp ((θ : ℂ) * Complex.I) ^ 3)
      (Complex.exp ((θ : ℂ) * Complex.I) ^ (p.natDegree - 3) * A *
        Complex.exp ((θ : ℂ) * Complex.I))
      (Complex.exp ((θ : ℂ) * Complex.I) ^ (p.natDegree - 3) * B).im h) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h  ≤  (p.natDegree - 2 : ℕ) := by
  let u := Complex.exp ((θ : ℂ) * Complex.I)
  let E := u ^ (p.natDegree - 3) * u ^ 3
  let J := u ^ (p.natDegree - 3) * A * u
  let c := (u ^ (p.natDegree - 3) * B).im
  let P : Cubic ℝ := ⟨E.im, 3 * h * E.re, J.im - 3 * h ^ 2 * E.im,
    c + h * J.re - h ^ 3 * E.re⟩
  have hE : ‖E‖ = 1 := by
    simp [E, u, norm_pow, Complex.norm_exp_ofReal_mul_I]
  have hd : P.discr  <  0 := by
    rw [show P.discr = -27 * cubicSliceTest E J c h from cubicSliceTest_discriminant E J c h hE]
    exact mul_neg_of_neg_of_pos (by norm_num) hpos
  have hR := real_root_count_le_iterated_derivative (realSlice p u h) (p.natDegree - 3)
  have hpoly : derivative^[p.natDegree - 3] (realSlice p u h) = C L * P.toPoly :=
    realSlice_normalized_cubic_derivative p u h (p.natDegree - 3) L A B hder
  rw [hpoly, roots_C_mul _ hL] at hR
  have hC := cubic_real_root_count_le_one_of_discr_neg P hd
  have hcard : (realSlice p u h).roots.toFinset.card  ≤  p.natDegree - 2 := by omega
  rw [polynomial_intersection_count_eq_root_card p θ h hs]
  exact_mod_cast hcard


end
end EHP

namespace EHP
noncomputable section
open Polynomial Complex Set MeasureTheory Filter Finset
open scoped Topology ENNReal NNReal
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem cubic_derivative_factorials (n : ℕ) (hn : 3  ≤  n) :
    3 * n.descFactorial (n - 3) = n.choose 2 * (n - 2).descFactorial (n - 3) ∧
    n.descFactorial (n - 3) = n.choose 3 * (n - 3).descFactorial (n - 3) := by
  have hL := Nat.factorial_mul_descFactorial (show n - 3  ≤  n by omega)
  have hd₂ := Nat.factorial_mul_descFactorial (show n - 3  ≤  n - 2 by omega)
  have hk : n - (n - 3) = 3 := by omega
  have hk₂ : n - 2 - (n - 3) = 1 := by omega
  rw [hk] at hL
  rw [hk₂] at hd₂
  norm_num at hL hd₂
  have hchoose₂ := Nat.choose_mul_factorial_mul_factorial (show 2  ≤  n by omega)
  have hchoose₃ := Nat.choose_mul_factorial_mul_factorial hn
  rw [← hd₂] at hchoose₂
  norm_num at hchoose₂ hchoose₃
  constructor
  · nlinarith
  · rw [Nat.descFactorial_self]
    nlinarith

/- The actual coefficients of the cubic derivative, with precisely the
binomial normalizations used in the manuscript. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem centered_cubic_derivative_choose (p : ℂ[X]) (hp : p.Monic)
    (hn : 3  ≤  p.natDegree) (hc : IsCentered p) :
    derivative^[p.natDegree - 3] p =
      C (p.natDegree.descFactorial (p.natDegree - 3) : ℂ) *
        (X ^ 3 + C (3 * p.coeff (p.natDegree - 2) / (p.natDegree.choose 2 : ℂ)) * X +
          C (p.coeff (p.natDegree - 3) / (p.natDegree.choose 3 : ℂ))) := by
  have H := cubic_derivative_factorials p.natDegree hn
  have htwo : (p.natDegree.choose 2 : ℂ)  ≠  0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hthree : (p.natDegree.choose 3 : ℂ)  ≠  0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hn).ne'
  have hA : (p.natDegree.descFactorial (p.natDegree - 3) : ℂ) *
      (3 * p.coeff (p.natDegree - 2) / (p.natDegree.choose 2 : ℂ)) =
      ((p.natDegree - 2).descFactorial (p.natDegree - 3) : ℂ) * p.coeff (p.natDegree - 2) := by
    have hrel : (3 : ℂ) * p.natDegree.descFactorial (p.natDegree - 3) =
        (p.natDegree.choose 2 : ℂ) * (p.natDegree - 2).descFactorial (p.natDegree - 3) := by
      exact_mod_cast H.1
    calc
      ((p.natDegree.descFactorial (p.natDegree - 3) : ℂ) *
        (3 * p.coeff (p.natDegree - 2) / (p.natDegree.choose 2 : ℂ))) =
        ((3 : ℂ) * p.natDegree.descFactorial (p.natDegree - 3) * p.coeff (p.natDegree - 2)) /
          (p.natDegree.choose 2 : ℂ) := by ring
      _ = _ := by rw [hrel]; field_simp
  have hB : (p.natDegree.descFactorial (p.natDegree - 3) : ℂ) *
      (p.coeff (p.natDegree - 3) / (p.natDegree.choose 3 : ℂ)) =
      ((p.natDegree - 3).descFactorial (p.natDegree - 3) : ℂ) * p.coeff (p.natDegree - 3) := by
    have hrel : (p.natDegree.descFactorial (p.natDegree - 3) : ℂ) =
        (p.natDegree.choose 3 : ℂ) * (p.natDegree - 3).descFactorial (p.natDegree - 3) := by
      exact_mod_cast H.2
    rw [hrel]
    field_simp
  rw [centered_cubic_derivative_coefficients p hp hn hc]
  simp only [Cubic.toPoly, C_0, zero_mul, add_zero]
  rw [mul_add, mul_add, ← mul_assoc (C (p.natDegree.descFactorial (p.natDegree - 3) : ℂ)),
    ← C_mul, ← C_mul, hA, hB]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def cubicLineTest (p : ℂ[X]) (u : ℂ) (θ h : ℝ) : ℝ :=
  let v := Complex.exp ((θ : ℂ) * Complex.I)
  let A := 3 * p.coeff (p.natDegree - 2) / (p.natDegree.choose 2 : ℂ)
  let B := p.coeff (p.natDegree - 3) / (p.natDegree.choose 3 : ℂ)
  cubicSliceTest (u⁻¹ * v ^ p.natDegree) (u⁻¹ * A * v ^ (p.natDegree - 2))
    (u⁻¹ * B * v ^ (p.natDegree - 3)).im h


end
end EHP

namespace EHP
noncomputable section
open Polynomial Complex Set MeasureTheory Filter Finset
open scoped Topology ENNReal NNReal
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def missingSlicePair (p : ℂ[X]) (θ h : ℝ) : ℝ≥0∞ := if polynomialAngularCount p 0 θ h  ≤  (p.natDegree-2:ℕ) then 1 else 0
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem missingSlicePair_of_cubicLineTest (p : ℂ[X]) (hp : p.Monic)
    (hn : 3 ≤ p.natDegree) (hc : IsCentered p) (θ h : ℝ)
    (test : 0 < cubicLineTest p 1 θ h) : missingSlicePair p θ h=1 := by
  let v := exp ((θ:ℂ)*I)
  let d := p.natDegree-3
  let A := 3*p.coeff (p.natDegree-2)/(p.natDegree.choose 2:ℂ)
  let B := p.coeff d/(p.natDegree.choose 3:ℂ)
  let L : ℝ := p.natDegree.descFactorial d
  have hL : L ≠ 0 := Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by dsimp [d]; omega)).ne'
  have der : derivative^[d] p = C (L:ℂ)*(X^3+C A*X+C B) := by
    simpa only [L,d,A,B,ofReal_natCast] using centered_cubic_derivative_choose p hp hn hc
  let E := v^d*v^3
  let J := v^d*A*v
  let c := (v^d*B).im
  have e : E=v^p.natDegree := by
    dsimp only [E]
    rw [←pow_add, show d+3=p.natDegree by dsimp [d]; omega]
  have j : J=A*v^(p.natDegree-2) := by
    rw [show p.natDegree-2=d+1 by dsimp [d]; omega,pow_succ]
    dsimp only [J]
    ring
  have pos : 0 < cubicSliceTest E J c h := by
    rw [e,j]
    simpa only [cubicLineTest,inv_one,one_mul,v,A,B,d,c,mul_comm (v^d) B] using test
  let Q : Cubic ℝ := ⟨E.im, 3*h*E.re, J.im-3*h^2*E.im, c+h*J.re-h^3*E.re⟩
  have normE : ‖E‖=1 := by rw [e]; simp [v,norm_pow,norm_exp_ofReal_mul_I]
  have disc : Q.discr  <  0 := by
    rw [show Q.discr = -27*cubicSliceTest E J c h from
      cubicSliceTest_discriminant E J c h normE]
    exact mul_neg_of_neg_of_pos (by norm_num) pos
  have nonzero : realSlice p v h  ≠  0 := by
    intro hz
    have deriv : derivative^[d] (realSlice p v h)=C L*Q.toPoly :=
      realSlice_normalized_cubic_derivative p v h d L A B der
    rw [hz,iterate_map_zero] at deriv
    have hzQ : Q=0 := (Cubic.toPoly_eq_zero_iff Q).mp
      ((mul_eq_zero.mp deriv.symm).resolve_left (fun h => hL (C_eq_zero.mp h)))
    rw [hzQ] at disc
    change (Cubic.mk (0:ℝ) 0 0 0).discr  <  0 at disc
    norm_num [Cubic.discr] at disc
  apply if_pos
  rw [angle_count_zero_eq]
  exact intersection_bound_of_cubicSliceTest p θ h hn L A B hL der nonzero pos


end
end EHP

namespace EHP
noncomputable section
open Polynomial Complex Set MeasureTheory Filter Finset
open scoped Topology ENNReal NNReal
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem cubicSliceTest_projected_identity (E J : ℂ) (r h : ℝ) (hE : ‖E‖ = 1) :
    E.im^2 * cubicSliceTest E J r h =
      (E.im^2*r + h*E.im*(E*star J).im + 2*h^3*E.re)^2 -
      4*(h^2-E.im*J.im/3)^3 := by
  have unit : E.re^2 + E.im^2 = 1 := by
    have sq := Complex.sq_norm E
    rw [hE, Complex.normSq_apply] at sq
    nlinarith only [sq]
  simp only [cubicSliceTest, Complex.star_def, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  linear_combination (4*h^4*(E.im*J.im-h^2))*unit

/- If the line does not lose a pair of intersections, the same projected
constant must lie inside the interval dictated by this height. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem projected_bound_of_no_missing_pair (p : ℂ[X]) (hp : p.Monic)
    (hn : 3  ≤  p.natDegree) (hc : IsCentered p) (θ h : ℝ) (E J : ℂ) (r : ℝ)
    (hE : ‖E‖ = 1) (coord : cubicLineTest p 1 θ h = cubicSliceTest E J r h)
    (keep : missingSlicePair p θ h  ≠  1) :
    (E.im^2*r + h*E.im*(E*star J).im + 2*h^3*E.re)^2  ≤  4*(h^2-E.im*J.im/3)^3 := by
  have nonpos : cubicSliceTest E J r h  ≤  0 := by
    apply le_of_not_gt
    intro pos
    exact keep (missingSlicePair_of_cubicLineTest p hp hn hc θ h (coord ▸ pos))
  have scaled := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg E.im) nonpos
  rwa [cubicSliceTest_projected_identity E J r h hE, sub_nonpos] at scaled

/- Closed bounds for the center and radius give one interval containing
every compatible projected constant. A negative upper bound for the cube
argument already forces the loss of a pair. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem projected_interval_conditions (T c u a lo hi ρ : ℝ)
    (necessary : (T+c)^2  ≤  4*u^3) (ha : u  ≤  a)
    (hlo : lo  ≤  c) (hhi : c  ≤  hi) (hr : 0  ≤  ρ) (hρ : 4*a^3  ≤  ρ^2) :
    0  ≤  a ∧ T ∈ Icc (-hi-ρ) (-lo+ρ) := by
  have hu : 0  ≤  u := by
    by_contra! h
    have cu := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero h.ne) h
    nlinarith only [necessary, sq_nonneg (T+c), cu]
  have powBound := pow_le_pow_left₀ hu ha 3
  have limit : (T+c)^2  ≤  ρ^2 := necessary.trans ((mul_le_mul_of_nonneg_left powBound (by norm_num)).trans hρ)
  have bound : |T+c|  ≤  ρ := by
    simpa only [abs_of_nonneg hr] using sq_le_sq.mp limit
  have both := abs_le.mp bound
  exact ⟨hu.trans ha, by constructor <;> linarith only [both.1,both.2,hlo,hhi]⟩


end
end EHP

namespace EHP
noncomputable section
open Polynomial Complex Set MeasureTheory Filter Finset
open scoped Topology ENNReal NNReal
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem source_rotation_pow (θ : ℝ) (n : ℕ) :
    exp ((θ:ℂ)*I)^n = exp (((n:ℝ)*θ:ℝ)*I) := by
  rw [←exp_nat_mul]
  congr 1
  push_cast
  ring


end
end EHP

noncomputable section
open Complex Polynomial

namespace EHP

/- Coordinates of the cubic Hasse derivative of a monic centered sextic,
with the two coefficient phases referred to the original source direction. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem sextic_slice_in_phase_coordinates (p : ℂ[X]) (hd : p.natDegree = 6)
    (φ θ h : ℝ) (top : p.coeff 4 = (‖p.coeff 4‖ : ℂ) * exp ((φ:ℂ)*I)) :
    cubicLineTest p 1 θ h = cubicSliceTest
      (exp (((6*θ:ℝ):ℂ)*I))
      (((‖p.coeff 4‖/5:ℝ):ℂ) * exp (((4*θ+φ:ℝ):ℂ)*I))
      ((p.coeff 3 * exp (((3*θ:ℝ):ℂ)*I)).im/20) h := by
  let v := exp ((θ:ℂ)*I)
  let t (j : ℕ) := exp ((((j:ℝ)*θ:ℝ):ℂ)*I)
  have hpow (j : ℕ) : v^j=t j := source_rotation_pow θ j
  have hphase : exp ((φ:ℂ)*I) * t 4 = exp (((4*θ+φ:ℝ):ℂ)*I) := by
    dsimp only [t]
    rw [← exp_add]
    congr 1
    push_cast <;> ring
  have eqJ : 3 * p.coeff 4 / 15 * v^4 =
      ((‖p.coeff 4‖/5:ℝ):ℂ) * exp (((4*θ+φ:ℝ):ℂ)*I) := by
    rw [hpow, ←hphase, Complex.ofReal_div, Complex.ofReal_ofNat]
    conv_lhs => rw [top]
    ring
  have eqR : (p.coeff 3 / 20 * v^3).im =
      (p.coeff 3 * exp (((3*θ:ℝ):ℂ)*I)).im/20 := by
    rw [hpow]
    change (p.coeff 3 / 20 * t 3).im = (p.coeff 3 * t 3).im /20
    rw [show p.coeff 3 / 20 * t 3 = (p.coeff 3 * t 3) * ((1/20:ℝ):ℂ) by push_cast; ring,
      Complex.im_mul_ofReal]
    ring
  simp only [cubicLineTest,hd,show (6-2:ℕ)=4 by decide,show (6-3:ℕ)=3 by decide,
    show Nat.choose 6 2=15 by decide,show Nat.choose 6 3=20 by decide,inv_one,one_mul,
    Nat.cast_ofNat]
  change cubicSliceTest (v^6) (3*p.coeff 4/15*v^4) ((p.coeff 3/20*v^3).im) h = _
  rw [hpow,eqJ,eqR] <;> rfl

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem polar_cubic_height_coordinates (f θ φ : ℝ) :
    let E := exp (((6*θ:ℝ):ℂ)*I)
    let J := (f:ℂ)*exp (((4*θ+φ:ℝ):ℂ)*I)
    E.im = Real.sin (6*θ) ∧ E.re = Real.cos (6*θ) ∧
      J.im = f * Real.sin (4*θ+φ) ∧
      (E*star J).im = f * Real.sin (2*θ-φ) ∧
      (E*star J).re = f * Real.cos (2*θ-φ) := by
  dsimp only
  have hd : 2*θ-φ = 6*θ-(4*θ+φ) := by ring
  rw [hd,Real.sin_sub,Real.cos_sub]
  simp only [Complex.star_def,Complex.mul_im,Complex.mul_re,Complex.conj_im,Complex.conj_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,
    zero_mul,add_zero,sub_zero,true_and]
  constructor <;> ring

end EHP

namespace EHP.Certificates
namespace FineStrip

/- Index of the sine sample nearest the midpoint. Soundness only uses
the distances to that sample at the two ends of the angular interval. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def center (N l w : ℕ) := ((2*l+w)*512+N)/(2*N)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def gap (a b : ℕ) := (a-b)+(b-a)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def reach (N l w k : ℕ) := max (gap (512*l) (N*k)) (gap (512*(l+w)) (N*k))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def padding (N e : ℕ) := 3 + 2816*e/(7*N)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def sinBox (N l w : ℕ) : IntSpan :=
  let k := center N l w
  let p : ℤ := padding N (reach N l w k)
  let v := QuinticSineGrid.sample QuinticPaired.quarter k
  ⟨max (-65536) (v-p), min 65536 (v+p)⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem cast_gap (a b : ℕ) : |(a:ℝ)-(b:ℝ)|=(gap a b:ℝ) := by
  rcases le_total b a with h|h
  · simp [gap,Nat.sub_eq_zero_of_le h,Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (show (b:ℝ) ≤ a by exact_mod_cast h))]
  · rw [abs_sub_comm]
    simp [gap,Nat.sub_eq_zero_of_le h,Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (show (a:ℝ) ≤ b by exact_mod_cast h))]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem endpoint_distance (N j k : ℕ) (hN : 0 < N) :
    |(j:ℝ)*(Real.pi/N)-QuinticSineGrid.angle k| =
      (gap (512*j) (N*k):ℝ)*(Real.pi/(512*(N:ℝ))) := by
  rw [←cast_gap,←abs_of_nonneg (by positivity : 0 ≤ Real.pi/(512*(N:ℝ))),←abs_mul]
  congr 1
  unfold QuinticSineGrid.angle
  push_cast
  field_simp

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem pad_ge (N e : ℕ) (hN : 0 < N) :
    2+65536*((e:ℝ)*(Real.pi/(512*(N:ℝ))))  ≤  (padding N e:ℝ) := by
  have hd : 0 < 7*N := by omega
  have hmod := Nat.mod_lt (2816*e) hd
  have heq := Nat.mod_add_div (2816*e) (7*N)
  have hint : 2816*e ≤ (7*N)*(2816*e/(7*N)+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hrat : (2816:ℝ)*e  ≤  (7*(N:ℝ))*((2816*e/(7*N):ℕ)+1) := by exact_mod_cast hint
  have hπ : Real.pi  ≤  22/7 := by linarith only [Real.pi_lt_d4]
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hh := mul_le_mul_of_nonneg_left hπ (Nat.cast_nonneg e : 0 ≤ (e:ℝ))
  simp only [padding,Nat.cast_add,Nat.cast_ofNat]
  field_simp [hN'.ne']
  nlinarith only [hrat,hh]

/- A rational enclosure for sine on the entire closed cell in units of π/N. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem sinBox_mem (N l w : ℕ) (hN : 0 < N) (t : ℝ)
    (hl : (l:ℝ)*(Real.pi/N) ≤ t) (hu : t ≤ ((l+w:ℕ):ℝ)*(Real.pi/N)) :
    (sinBox N l w).Contains (65536*Real.sin t) := by
  let k := center N l w
  let e := reach N l w k
  let d := (e:ℝ)*(Real.pi/(512*(N:ℝ)))
  have dist (j : ℕ) (le : gap (512*j) (N*k) ≤ e) :
      |(j:ℝ)*(Real.pi/N)-QuinticSineGrid.angle k| ≤ d := by
    rw [endpoint_distance N j k hN]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) (by positivity)
  have L := (abs_le.mp (dist l (le_max_left ..))).1
  have U := (abs_le.mp (dist (l+w) (le_max_right ..))).2
  have hd : |t-QuinticSineGrid.angle k| ≤ d := abs_le.mpr ⟨by linarith only [hl,L],by linarith only [hu,U]⟩
  have hsin := (Real.abs_sin_sub_sin_le t (QuinticSineGrid.angle k)).trans hd
  have old := QuinticSineGrid.sample_correct _ QuinticPaired.quarter_valid k
  have near := abs_le.mp hsin
  have sample := abs_le.mp old
  have pad : 2+65536*d ≤ (padding N e:ℝ) := pad_ge N e hN
  have lower := Real.neg_one_le_sin t
  have upper := Real.sin_le_one t
  change ((max (-65536) (QuinticSineGrid.sample QuinticPaired.quarter k-(padding N e:ℤ)):ℤ):ℝ) ≤ _ ∧
    _ ≤ ((min 65536 (QuinticSineGrid.sample QuinticPaired.quarter k+(padding N e:ℤ)):ℤ):ℝ)
  push_cast
  constructor
  · apply max_le <;> linarith only [near.1,sample.1,pad,lower]
  · apply le_min <;> linarith only [near.2,sample.2,pad,upper]

end FineStrip
end EHP.Certificates



namespace EHP.Certificates.FineStrip

/- A point of maximum or minimum sine has angle sπ/2 + 2kπ.
Use the last such point at or before the right endpoint. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def hasPeak (N l w : ℕ) (s : ℤ) : Bool :=
  let m := 4*(N:ℤ)
  let off := s*N
  decide (2*(l:ℤ)  ≤  m*((2*((l+w:ℕ):ℤ)-off)/m)+off)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def sineRange (N l w : ℕ) : IntSpan :=
  let a := sinBox N l 0
  let b := sinBox N (l+w) 0
  ⟨if hasPeak N l w (-1) then -65536 else min a.lo b.lo,
   if hasPeak N l w 1 then 65536 else max a.hi b.hi⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem hasPeak_of_mem (N l w : ℕ) (hN : 0 < N) (s k : ℤ)
    (ht : (s:ℝ)*Real.pi/2 + (k:ℝ)*(2*Real.pi) ∈
      Set.Icc ((l:ℝ)*(Real.pi/N)) (((l+w:ℕ):ℝ)*(Real.pi/N))) : hasPeak N l w s=true := by
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hN
  have step : 0 < Real.pi/(N:ℝ) := div_pos Real.pi_pos hNr
  have coord : (s:ℝ)*Real.pi/2 + (k:ℝ)*(2*Real.pi) =
      ((4*(N:ℝ)*k+s*N)/2)*(Real.pi/N) := by field_simp; ring
  rw [coord] at ht
  have a := (mul_le_mul_iff_left₀ step).mp ht.1
  have b := (mul_le_mul_iff_left₀ step).mp ht.2
  have low : 2*(l:ℤ) ≤ 4*(N:ℤ)*k+s*N := by
    exact_mod_cast (show 2*(l:ℝ) ≤ 4*(N:ℝ)*k+s*N by linarith only [a])
  have high : 4*(N:ℤ)*k+s*N ≤ 2*((l+w:ℕ):ℤ) := by
    exact_mod_cast (show 4*(N:ℝ)*k+s*N ≤ 2*((l+w:ℕ):ℝ) by linarith only [b])
  have mpos : 0 < 4*(N:ℤ) := by exact_mod_cast (show 0 < 4*N by omega)
  have divBound : k  ≤  (2*((l+w:ℕ):ℤ)-s*N)/(4*N) := by
    apply (Int.le_ediv_iff_mul_le mpos).mpr
    rw [mul_comm k]
    omega
  apply decide_eq_true
  exact low.trans (add_le_add_left (mul_le_mul_of_nonneg_left divBound mpos.le) _)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem sine_lower (a b t : ℝ) (ht : t∈Set.Icc a b)
    (avoids : ∀ z∈Set.Icc a b, Real.sin z ≠  -1) :
    min (Real.sin a) (Real.sin b)  ≤  Real.sin t := by
  obtain ⟨z,hz,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨t,ht⟩ Real.continuous_sin.continuousOn
  apply le_trans _ (hmin ht)
  rcases eq_or_lt_of_le hz.1 with h|ha
  · rw [←h]; exact min_le_left .. 
  rcases eq_or_lt_of_le hz.2 with h|hb
  · rw [h]; exact min_le_right ..
  have zero := (hmin.isLocalMin (Icc_mem_nhds ha hb)).hasDerivAt_eq_zero (Real.hasDerivAt_sin z)
  rcases Real.cos_eq_zero_iff_sin_eq.mp zero with one|neg
  · rw [one]; exact (min_le_left ..).trans (Real.sin_le_one a)
  · exact (avoids z hz neg).elim

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem sine_upper (a b t : ℝ) (ht : t∈Set.Icc a b)
    (avoids : ∀ z∈Set.Icc a b, Real.sin z ≠ 1) :
    Real.sin t  ≤  max (Real.sin a) (Real.sin b) := by
  obtain ⟨z,hz,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t,ht⟩ Real.continuous_sin.continuousOn
  apply le_trans (hmax ht)
  rcases eq_or_lt_of_le hz.1 with h|ha
  · rw [←h]; exact le_max_left ..
  rcases eq_or_lt_of_le hz.2 with h|hb
  · rw [h]; exact le_max_right ..
  have zero := (hmax.isLocalMax (Icc_mem_nhds ha hb)).hasDerivAt_eq_zero (Real.hasDerivAt_sin z)
  rcases Real.cos_eq_zero_iff_sin_eq.mp zero with one|neg
  · exact (avoids z hz one).elim
  · rw [neg]; exact (Real.neg_one_le_sin a).trans (le_max_left ..)

/- Except where an actual extremum lies in the interval, the two endpoint
enclosures suffice, independently of the width of the angle box. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem sineRange_mem (N l w : ℕ) (hN : 0 < N) (t : ℝ)
    (hl : (l:ℝ)*(Real.pi/N) ≤ t) (hu : t ≤ ((l+w:ℕ):ℝ)*(Real.pi/N)) :
    (sineRange N l w).Contains (65536*Real.sin t) := by
  let a := (l:ℝ)*(Real.pi/N)
  let b := ((l+w:ℕ):ℝ)*(Real.pi/N)
  have left := sinBox_mem N l 0 hN a le_rfl (by simp [a])
  have right := sinBox_mem N (l+w) 0 hN b le_rfl (by simp [b])
  constructor
  · change ((if hasPeak N l w (-1) then (-65536:ℤ) else min _ _ : ℤ):ℝ)  ≤  _
    split_ifs with peak
    · push_cast; linarith only [Real.neg_one_le_sin t]
    · push_cast
      have h := sine_lower a b t ⟨hl,hu⟩ (by
        intro z hz eq
        obtain ⟨k,hk⟩ := Real.sin_eq_neg_one_iff.mp eq
        apply peak
        apply hasPeak_of_mem N l w hN (-1) k
        simpa only [Int.cast_neg,Int.cast_one,neg_one_mul,neg_div,hk] using hz)
      have lower := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 65536)
      rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 65536)] at lower
      exact (min_le_min left.1 right.1).trans lower
  · change _  ≤  ((if hasPeak N l w 1 then (65536:ℤ) else max _ _ : ℤ):ℝ)
    split_ifs with peak
    · push_cast; linarith only [Real.sin_le_one t]
    · push_cast
      have h := sine_upper a b t ⟨hl,hu⟩ (by
        intro z hz eq
        obtain ⟨k,hk⟩ := Real.sin_eq_one_iff.mp eq
        apply peak
        apply hasPeak_of_mem N l w hN 1 k
        simpa only [Int.cast_one,one_mul,hk] using hz)
      exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 65536)).trans (by
        rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 65536)]
        exact max_le_max left.2 right.2)

end EHP.Certificates.FineStrip

namespace EHP.Certificates
noncomputable section
open Polynomial Complex Set MeasureTheory Filter Finset
open scoped Topology ENNReal NNReal
structure CubicHeightColumn where
  den : ℕ
  y : IntSpan
  x : IntSpan
  j : IntSpan
  s : IntSpan
  k : IntSpan
  r : IntSpan


end
end EHP.Certificates

namespace EHP
noncomputable section
open Polynomial Complex Set MeasureTheory Filter Finset
open scoped Topology ENNReal NNReal
open EHP.Certificates
structure CubicHeightEnclosure (c : CubicHeightColumn) (E J : ℂ) (r : ℝ) : Prop where
  y : c.y.Contains (c.den*E.im)
  x : c.x.Contains (c.den*E.re)
  j : c.j.Contains (c.den*J.im)
  s : c.s.Contains (c.den*(E*star J).im)
  k : c.k.Contains (c.den*(E*star J).re)
  rmag : c.r.Contains (c.den * |r|)


end
end EHP

namespace EHP.Certificates.SexticCubic
noncomputable section
open Polynomial Complex Set MeasureTheory Filter Finset
open scoped Topology ENNReal NNReal
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def angleCell (N start width : ℕ) : Set ℝ :=
  Icc ((start:ℝ)*(Real.pi/N)) (((start+width:ℕ):ℝ)*(Real.pi/N))


end
end EHP.Certificates.SexticCubic


namespace EHP.Certificates.IntervalOverlap

/- Merge two lists of endpoints. The structural recursion bound allows
the Lean kernel to evaluate this operation on numerical certificates. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def mergeEndpoints : ℕ → List ℤ → List ℤ → List ℤ
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, x::xs, [] => x::xs
  | k+1, x::xs, y::ys =>
    if x  ≤  y then x :: mergeEndpoints k xs (y::ys)
    else y :: mergeEndpoints k (x::xs) ys

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem mergeEndpoints_count (f : ℤ → Bool) (fuel : ℕ) (xs ys : List ℤ) :
    (mergeEndpoints fuel xs ys).countP f = xs.countP f + ys.countP f := by
  induction fuel generalizing xs ys with
  | zero => simp [mergeEndpoints]
  | succ k ih =>
    cases xs with
    | nil => simp [mergeEndpoints]
    | cons x xs =>
      cases ys with
      | nil => simp [mergeEndpoints]
      | cons y ys =>
        simp only [mergeEndpoints]
        split <;> simp only [List.countP_cons, ih] <;> omega

/- The overlap argument only requires preservation of the endpoints.
The sort uses one binary subdivision per recursion level. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def sortEndpointLevels : ℕ → List ℤ → List ℤ
  | 0, xs => xs
  | _+1, [] => []
  | _+1, [x] => [x]
  | k+1, x::y::tail =>
    let xs := x::y::tail
    let m := xs.length / 2
    mergeEndpoints xs.length (sortEndpointLevels k (xs.take m))
      (sortEndpointLevels k (xs.drop m))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem sortEndpointLevels_count (f : ℤ → Bool) (depth : ℕ) (xs : List ℤ) :
    (sortEndpointLevels depth xs).countP f = xs.countP f := by
  induction depth generalizing xs with
  | zero => rfl
  | succ k ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases xs with
      | nil => rfl
      | cons y tail =>
        simp only [sortEndpointLevels, mergeEndpoints_count, ih, ←List.countP_append,
          List.take_append_drop]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def sortedEndpoints (xs : List ℤ) : List ℤ := sortEndpointLevels (xs.length.log2+1) xs

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem sortedEndpoints_count (f : ℤ → Bool) (xs : List ℤ) :
    (sortedEndpoints xs).countP f = xs.countP f := sortEndpointLevels_count f _ xs

end EHP.Certificates.IntervalOverlap


namespace EHP.Certificates.IntervalOverlap

/- An ending strictly before a starting point makes the two events
disjoint even when closed intervals share other endpoints. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def earlier : List ℤ → List ℤ → Bool
  | [], _ => true
  | _::_, [] => false
  | a::as, b::bs => decide (b < a) && earlier as bs

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def check (k : ℕ) (xs : List IntSpan) : Bool :=
  if xs.length  ≤  k then true else
    let starts := sortedEndpoints (xs.map IntSpan.lo)
    let ends := sortedEndpoints (xs.map IntSpan.hi)
    xs.all (fun s => decide (s.lo ≤ s.hi)) && earlier (starts.drop k) ends

noncomputable def active (t : ℝ) (s : IntSpan) : Bool :=
  decide ((s.lo:ℝ) ≤ t) && decide (t ≤ (s.hi:ℝ))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem active_iff (t : ℝ) (s : IntSpan) : active t s = true ↔ s.Contains t := by
  simp [active, IntSpan.Contains]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem earlier_count (t : ℝ) (starts ends : List ℤ)
    (ok : earlier starts ends = true) :
    starts.countP (fun a : ℤ => decide ((a:ℝ) ≤ t))  ≤ 
      ends.countP (fun b : ℤ => decide ((b:ℝ) < t)) := by
  induction starts generalizing ends with
  | nil => simp
  | cons a starts ih =>
    cases ends with
    | nil => simp [earlier] at ok
    | cons b ends =>
      obtain ⟨lt,tail⟩ := Bool.and_eq_true_iff.mp ok
      have lt' : (b:ℝ) < (a:ℝ) := by exact_mod_cast of_decide_eq_true lt
      have rest := ih ends tail
      simp only [List.countP_cons]
      by_cases ha : (a:ℝ) ≤ t
      · simpa only [ha, lt'.trans_le ha, decide_true, if_true, Nat.add_le_add_iff_right] using rest
      · by_cases hb : (b:ℝ) < t <;>
          simp only [ha, hb, decide_true, decide_false, Bool.false_eq_true,
            if_true, if_false, Nat.add_zero] <;> omega

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem one_balance (t : ℝ) (s : IntSpan) (hs : s.lo  ≤  s.hi) :
    (if active t s then 1 else 0 : ℕ) + (if decide ((s.hi:ℝ) < t) then 1 else 0) =
      (if decide ((s.lo:ℝ) ≤ t) then 1 else 0) := by
  have order : (s.lo:ℝ)  ≤  (s.hi:ℝ) := by exact_mod_cast hs
  by_cases started : (s.lo:ℝ)  ≤  t
  · by_cases ended : (s.hi:ℝ)  <  t
    · simp [active, started, ended, not_le.mpr ended]
    · simp [active, started, ended, le_of_not_gt ended]
  · have survives : ¬ (s.hi:ℝ)  <  t := fun h => started (order.trans h.le)
    simp [active, started, survives]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem balance (t : ℝ) (xs : List IntSpan)
    (ok : xs.all (fun s => decide (s.lo ≤ s.hi)) = true) :
    xs.countP (active t) + (xs.map IntSpan.hi).countP (fun b : ℤ => decide ((b:ℝ) < t)) =
      (xs.map IntSpan.lo).countP (fun a : ℤ => decide ((a:ℝ) ≤ t)) := by
  induction xs with
  | nil => simp
  | cons s xs ih =>
    have both := Bool.and_eq_true_iff.mp ok
    have rest := ih both.2
    have step := one_balance t s (of_decide_eq_true both.1)
    simp only [List.map_cons, List.countP_cons]
    omega

/- No real parameter belongs to more than k of these closed intervals.
Sorting supplies a matching of all but k starting points to earlier ends.
Only the permutation property of the two sorted lists is used. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem count_le (k : ℕ) (xs : List IntSpan) (ok : check k xs = true) (t : ℝ) :
    xs.countP (active t)  ≤  k := by
  by_cases short : xs.length  ≤  k
  · exact List.countP_le_length.trans short
  rw [check, if_neg short] at ok
  let a := sortedEndpoints (xs.map IntSpan.lo)
  let b := sortedEndpoints (xs.map IntSpan.hi)
  let start (u : ℤ) := decide ((u:ℝ) ≤ t)
  let stop (u : ℤ) := decide ((u:ℝ) < t)
  obtain ⟨valid,hmatch⟩ := Bool.and_eq_true_iff.mp ok
  have counted := balance t xs valid
  have sa : a.countP start = (xs.map IntSpan.lo).countP start :=
    sortedEndpoints_count start _
  have sb : b.countP stop = (xs.map IntSpan.hi).countP stop :=
    sortedEndpoints_count stop _
  have tail : (a.drop k).countP start  ≤  b.countP stop := earlier_count t _ _ hmatch
  have head : (a.take k).countP start  ≤  k := List.countP_le_length.trans (List.length_take_le k a)
  have parts : (a.take k).countP start + (a.drop k).countP start = a.countP start := by
    rw [← List.countP_append, List.take_append_drop]
  change xs.countP (active t) + (xs.map IntSpan.hi).countP stop =
    (xs.map IntSpan.lo).countP start at counted
  omega

end EHP.Certificates.IntervalOverlap

noncomputable section

open Polynomial Finset Set
open scoped ENNReal
open EHP.Certificates

namespace EHP.Certificates.IntervalOverlap

/- The possible values of a common parameter at the two signs of each
height. An empty window rules out that sign throughout the height cell. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def signedWindows (pos neg : ℕ → Option IntSpan) : ℕ → List IntSpan
  | 0 => []
  | j+1 => (pos j).toList ++ ((neg j).toList ++ signedWindows pos neg j)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def excluded (T : ℝ) (o : Option IntSpan) : ℕ :=
  if o.any (active T) then 0 else 1

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem excluded_count (T : ℝ) (o : Option IntSpan) :
    excluded T o + o.toList.countP (active T) = 1 := by
  cases o with
  | none => rfl
  | some s =>
    cases hit : active T s <;> simp [excluded, List.countP_cons, hit]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem signed_excluded_count (T : ℝ) (pos neg : ℕ → Option IntSpan) (H : ℕ) :
    (∑ j ∈ range H, (excluded T (pos j) + excluded T (neg j))) +
      (signedWindows pos neg H).countP (active T) = 2*H := by
  induction H with
  | zero => simp [signedWindows]
  | succ j ih =>
    rw [sum_range_succ, signedWindows, List.countP_append, List.countP_append]
    have hpos := excluded_count T (pos j)
    have hneg := excluded_count T (neg j)
    omega

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem excluded_le (T : ℝ) (o : Option IntSpan) (v : ℝ≥0∞)
    (necessary : v  ≠  1 → o.any (active T) = true) :
    (excluded T o : ℝ≥0∞)  ≤  v := by
  by_cases h : o.any (active T) = true
  · simp [excluded, h]
  · have equal : v = 1 := by
      by_contra ne
      exact h (necessary ne)
    simp [excluded, h, equal]


end EHP.Certificates.IntervalOverlap


open Set Complex Polynomial
open EHP.Certificates.IntervalOverlap

namespace EHP.Certificates.CubicHeightColumn

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def cubeUpper (c : CubicHeightColumn) (H : ℕ) (t : IntSpan) : ℤ :=
  3*(c.den:ℤ)^2*t.square.hi - (H:ℤ)^2*(c.y.mul c.j).lo

/- The projected constant is measured in units of 1/(D² H³), where D
is the coordinate denominator. In these units the center uses no division. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def centerSpan (c : CubicHeightColumn) (H : ℕ) (t : IntSpan) : IntSpan :=
  (IntSpan.scale (H^2) (t.mul (c.y.mul c.s))).add
    (IntSpan.scale (2*c.den) ((t.mul t.square).mul c.x))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def cubeRadius (D : ℕ) (a : ℤ) : ℕ :=
  Nat.sqrt (4*a.toNat^3/(27*D^2))+1

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def parameterWindow (c : CubicHeightColumn) (H : ℕ) (t : IntSpan) : Option IntSpan :=
  let a := c.cubeUpper H t
  let s := c.centerSpan H t
  let R : ℤ := cubeRadius c.den a
  if a  <  0 then none else some ⟨-s.hi-R, -s.lo+R⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem cubeRadius_bound (D : ℕ) (hd : 0 < D) (a : ℤ) (ha : 0 ≤ a) :
    4*(a:ℝ)^3  ≤  (27*(D:ℝ)^2)*(cubeRadius D a:ℝ)^2 := by
  have den : 0 < 27*D^2 := by positivity
  have bound : 4*a.toNat^3  <  (cubeRadius D a)^2*(27*D^2) :=
    (Nat.div_lt_iff_lt_mul den).mp (Nat.lt_succ_sqrt' _)
  have realbound : (4:ℝ)*(a.toNat:ℝ)^3  ≤  (cubeRadius D a:ℝ)^2*(27*(D:ℝ)^2) := by
    exact_mod_cast bound.le
  have cast : (a.toNat:ℝ)=(a:ℝ) := by exact_mod_cast Int.toNat_of_nonneg ha
  simpa only [cast,mul_comm ((cubeRadius D a:ℝ)^2)] using realbound

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem column_bounds (c : CubicHeightColumn) (H : ℕ) (t : IntSpan)
    (E J : ℂ) (r h : ℝ) (enc : CubicHeightEnclosure c E J r)
    (height : t.Contains ((H:ℝ)*h)) :
    3*(c.den:ℝ)^2*H^2*(h^2-E.im*J.im/3)  ≤  (c.cubeUpper H t:ℝ) ∧
    (c.centerSpan H t).Contains
      ((c.den:ℝ)^2*H^3*(h*E.im*(E*star J).im+2*h^3*E.re)) := by
  have t₂ := IntSpan.square_mem height
  have prod := IntSpan.mul_mem enc.y enc.j
  constructor
  · have a := mul_le_mul_of_nonneg_left t₂.2 (show 0 ≤ 3*(c.den:ℝ)^2 by positivity)
    have b := mul_le_mul_of_nonneg_left prod.1 (show 0 ≤ (H:ℝ)^2 by positivity)
    unfold cubeUpper
    push_cast
    linarith only [a,b]
  · have main := IntSpan.add_mem
      (IntSpan.scale_mem (H^2) (IntSpan.mul_mem height (IntSpan.mul_mem enc.y enc.s)))
      (IntSpan.scale_mem (2*c.den) (IntSpan.mul_mem (IntSpan.mul_mem height t₂) enc.x))
    unfold centerSpan
    convert main using 1 <;> push_cast <;> ring

/- A height at which the slice could still contain the full number of real
intersections gives a closed interval containing the same scalar T as every
other such height at that direction. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem parameterWindow_necessary (c : CubicHeightColumn) (hD : 0 < c.den)
    (H : ℕ) (t : IntSpan) (p : ℂ[X]) (hp : p.Monic)
    (hn : 3  ≤  p.natDegree) (hc : IsCentered p) (θ h : ℝ) (E J : ℂ) (r : ℝ)
    (hE : ‖E‖=1) (coord : cubicLineTest p 1 θ h = cubicSliceTest E J r h)
    (enc : CubicHeightEnclosure c E J r) (height : t.Contains ((H:ℝ)*h))
    (keep : missingSlicePair p θ h  ≠  1) :
    (c.parameterWindow H t).any (active ((c.den:ℝ)^2*H^3*(E.im^2*r))) = true := by
  let T := (c.den:ℝ)^2*H^3*(E.im^2*r)
  let C := (c.den:ℝ)^2*H^3*(h*E.im*(E*star J).im+2*h^3*E.re)
  let U := 3*(c.den:ℝ)^2*H^2*(h^2-E.im*J.im/3)
  let A := c.cubeUpper H t
  let S := c.centerSpan H t
  let R := cubeRadius c.den A
  obtain ⟨upper,center⟩ := column_bounds c H t E J r h enc height
  have hfactor : 0  <  27*(c.den:ℝ)^2 := by positivity
  have raw := projected_bound_of_no_missing_pair p hp hn hc θ h E J r hE coord keep
  have inequality : 27*(c.den:ℝ)^2*(T+C)^2  ≤  4*U^3 := by
    have hmul := mul_le_mul_of_nonneg_left raw (show 0 ≤ 27*(c.den:ℝ)^6*H^6 by positivity)
    dsimp only [T,C,U]
    nlinarith only [hmul]
  have hU : 0  ≤  U := by
    by_contra! neg
    have neg₃ := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero neg.ne) neg
    nlinarith only [neg₃, inequality, mul_nonneg hfactor.le (sq_nonneg (T+C))]
  have hA : 0 ≤ A := by exact_mod_cast (hU.trans upper : 0 ≤ (A:ℝ))
  have cube := pow_le_pow_left₀ hU upper 3
  have hsq : (T+C)^2  ≤  (R:ℝ)^2 := by
    apply (mul_le_mul_iff_right₀ hfactor).mp
    exact inequality.trans ((mul_le_mul_of_nonneg_left cube (by norm_num)).trans
      (cubeRadius_bound c.den hD A hA))
  have radius : |T+C|  ≤  (R:ℝ) :=
    (sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (Nat.cast_nonneg R))
  have shiftLo : (S.lo:ℝ)  ≤  C := center.1
  have shiftHi : C  ≤  (S.hi:ℝ) := center.2
  change (if A  <  0 then none else some (⟨-S.hi-(R:ℤ),-S.lo+(R:ℤ)⟩:IntSpan)).any (active T) = true
  rw [if_neg (not_lt.mpr hA)]
  apply (active_iff ..).mpr
  unfold IntSpan.Contains
  push_cast
  obtain ⟨l,u⟩ := abs_le.mp radius
  constructor <;> linarith only [l,u,shiftLo,shiftHi]

/- The height index is nonnegative. Its reflection supplies the corresponding
interval on the other side of the source line through the origin. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def gridHeight (j : ℕ) : IntSpan := ⟨j,(j:ℤ)+1⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def windowRow (c : CubicHeightColumn) (H cap : ℕ) : List IntSpan :=
  signedWindows (fun j => c.parameterWindow H (gridHeight j))
    (fun j => c.parameterWindow H (gridHeight j).neg) cap


end EHP.Certificates.CubicHeightColumn

noncomputable section
open Complex Polynomial Set
open EHP.Certificates EHP.Certificates.FineStrip EHP.Certificates.SexticCubic

namespace EHP.Certificates.SexticWindows

/- The last interval bounds the modulus of the projected coefficient at
order three. The signed-window test only reads the first five coordinates. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def column (N i a w : ℕ) (fourth : IntSpan) (rbound : ℕ) : CubicHeightColumn :=
  let f (l v : ℕ) := IntSpan.scale 4 (fourth.mul (sineRange N l v))
  let diff := 2*i+2*N-a-w
  ⟨20000*65536, IntSpan.scale 20000 (sineRange N (6*i) 6),
    IntSpan.scale 20000 (sineRange N (6*i+N/2) 6),
    f (4*i+a) (4+w), f diff (2+w), f (diff+N/2) (2+w), ⟨0,(20000*65536:ℤ)*rbound⟩⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem halfShift (N l w : ℕ) (hn : 0 < N) (heven : 2*(N/2)=N) (t : ℝ)
    (ht : t ∈ angleCell N l w) :
    (sineRange N (l+N/2) w).Contains (65536*Real.cos t) := by
  let s := Real.pi/N
  have period : (N:ℝ)*s = Real.pi := by dsimp [s]; field_simp
  have half : ((N/2:ℕ):ℝ)*s = Real.pi/2 := by
    have h : 2*((N/2:ℕ):ℝ)=(N:ℝ) := by exact_mod_cast heven
    nlinarith only [congrArg (fun x:ℝ => x*s) h, period]
  have shifted : t+Real.pi/2 ∈ angleCell N (l+N/2) w := by
    change (l:ℝ)*s  ≤  t ∧ t  ≤  ((l+w:ℕ):ℝ)*s at ht
    change ((l+N/2:ℕ):ℝ)*s  ≤  _ ∧ _  ≤  ((l+N/2+w:ℕ):ℝ)*s
    push_cast at ht ⊢
    constructor <;> linarith only [ht.1,ht.2,half]
  simpa only [Real.sin_add_pi_div_two] using
    sineRange_mem N (l+N/2) w hn _ shifted.1 shifted.2

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem column_encloses (N i a w : ℕ) (hN : 0 < N) (heven : 2*(N/2)=N)
    (endphase : a+w ≤ 2*N) (fourth : IntSpan) (rbound : ℕ) (f r θ φ : ℝ)
    (hf : fourth.Contains (1000*f)) (hr : |r| ≤ rbound)
    (t : θ ∈ angleCell N i 1) (phase : φ ∈ angleCell N a w) :
    CubicHeightEnclosure (column N i a w fourth rbound)
      (exp (((6*θ:ℝ):ℂ)*I)) (((f/5:ℝ):ℂ)*exp (((4*θ+φ:ℝ):ℂ)*I)) r := by
  let s := Real.pi/N
  have period : (N:ℝ)*s=Real.pi := by dsimp [s]; field_simp
  have left : a  ≤  2*i+2*N := by omega
  have right : w  ≤  2*i+2*N-a := by omega
  have cut : ((2*i+2*N-a-w:ℕ):ℝ)=2*(i:ℝ)+2*N-a-w := by
    push_cast [Nat.cast_sub right, Nat.cast_sub left]
    ring
  change (i:ℝ)*s  ≤  θ ∧ θ  ≤  ((i+1:ℕ):ℝ)*s at t
  change (a:ℝ)*s  ≤  φ ∧ φ  ≤  ((a+w:ℕ):ℝ)*s at phase
  push_cast at t phase
  have lead : 6*θ ∈ angleCell N (6*i) 6 := by
    change ((6*i:ℕ):ℝ)*s  ≤  _ ∧ _  ≤  ((6*i+6:ℕ):ℝ)*s
    push_cast
    constructor <;> linarith only [t.1,t.2]
  have mid : 4*θ+φ ∈ angleCell N (4*i+a) (4+w) := by
    change ((4*i+a:ℕ):ℝ)*s  ≤  _ ∧ _  ≤  ((4*i+a+(4+w):ℕ):ℝ)*s
    push_cast
    constructor <;> linarith only [t.1,t.2,phase.1,phase.2]
  have last : 2*θ-φ+2*Real.pi ∈ angleCell N (2*i+2*N-a-w) (2+w) := by
    change ((2*i+2*N-a-w:ℕ):ℝ)*s  ≤  _ ∧ _  ≤  ((2*i+2*N-a-w+(2+w):ℕ):ℝ)*s
    rw [Nat.cast_add,cut]
    push_cast
    constructor <;> linarith only [t.1,t.2,phase.1,phase.2,period]
  have sy := sineRange_mem _ _ _ hN _ lead.1 lead.2
  have sx := halfShift _ _ _ hN heven _ lead
  have sj := sineRange_mem _ _ _ hN _ mid.1 mid.2
  have ss := sineRange_mem _ _ _ hN _ last.1 last.2
  have sk := halfShift _ _ _ hN heven _ last
  simp only [Real.sin_add_two_pi,Real.cos_add_two_pi] at ss sk
  obtain ⟨y,x,j,b,k⟩ := EHP.polar_cubic_height_coordinates (f/5) θ φ
  constructor
  · rw [y]; convert IntSpan.scale_mem 20000 sy using 1 <;> norm_num [column] <;> ring
  · rw [x]; convert IntSpan.scale_mem 20000 sx using 1 <;> norm_num [column] <;> ring
  · rw [j]; convert IntSpan.scale_mem 4 (IntSpan.mul_mem hf sj) using 1 <;> norm_num [column] <;> ring
  · rw [b]; convert IntSpan.scale_mem 4 (IntSpan.mul_mem hf ss) using 1 <;> norm_num [column] <;> ring
  · rw [k]; convert IntSpan.scale_mem 4 (IntSpan.mul_mem hf sk) using 1 <;> norm_num [column] <;> ring
  · simp only [column, IntSpan.Contains, Int.cast_zero, Int.cast_mul, Int.cast_natCast,
      Int.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat]
    exact ⟨by positivity, mul_le_mul_of_nonneg_left hr (by norm_num)⟩

/- Every source direction has the required enclosure, without any upper
bound on the modulus of the third coefficient. Its magnitude is absorbed
by rbound and is absent from the overlap checks. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem polynomial_column (N i a w : ℕ) (hN : 0 < N) (heven : 2*(N/2)=N)
    (endphase : a+w ≤ 2*N) (fourth : IntSpan) (p : ℂ[X]) (hd : p.natDegree=6)
    (φ θ : ℝ) (top : p.coeff 4=(‖p.coeff 4‖:ℂ)*exp ((φ:ℂ)*I))
    (hf : fourth.Contains (1000*‖p.coeff 4‖)) (t : θ ∈ angleCell N i 1)
    (phase : φ ∈ angleCell N a w) :
    ∃ E J : ℂ, ∃ r : ℝ, ‖E‖=1 ∧
      CubicHeightEnclosure (column N i a w fourth ⌈‖p.coeff 3‖⌉₊) E J r ∧
      ∀ h : ℝ, cubicLineTest p 1 θ h = cubicSliceTest E J r h := by
  let unit := exp (((3*θ:ℝ):ℂ)*I)
  let r := (p.coeff 3 * unit).im/20
  have norm_unit : ‖unit‖=1 := norm_exp_ofReal_mul_I _
  have hr : |r|  ≤  (⌈‖p.coeff 3‖⌉₊:ℝ) := by
    have bound := abs_im_le_norm (p.coeff 3 * unit)
    rw [norm_mul, norm_unit, mul_one] at bound
    rw [show |r|=|(p.coeff 3*unit).im|/20 by simp [r,abs_div]]
    linarith only [bound, norm_nonneg (p.coeff 3), Nat.le_ceil ‖p.coeff 3‖]
  exact ⟨_,_,r, norm_exp_ofReal_mul_I _,
    column_encloses N i a w hN heven endphase fourth _ _ r θ φ hf hr t phase,
    fun h => sextic_slice_in_phase_coordinates p hd φ θ h top⟩

end EHP.Certificates.SexticWindows


namespace EHP.Certificates.QuinticPaired

structure Band where
  lo : ℕ
  hi : ℕ
  deriving Inhabited

structure Column where
  slopeEnd : ℕ
  bands : List Band
  deriving Inhabited

structure Cubic where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Cubic.eval (p : Cubic) (t : ℤ) : ℤ := p.a+t*(p.b+t*(p.c+t*p.d))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Cubic.deriv (p : Cubic) (t : ℤ) : ℤ := p.b+t*(2*p.c+3*p.d*t)

/- The four Bernstein coefficients multiplied by three. The polynomial's
argument is the square of the height in grid units. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Cubic.positive (p : Cubic) (w : Band) : Bool :=
  let l : ℤ := (w.lo:ℤ)^2
  let r : ℤ := (w.hi:ℤ)^2
  let v := 3*p.eval l
  let u := 3*p.eval r
  decide (0 < v ∧ 0 < v+(r-l)*p.deriv l ∧ 0 < u-(r-l)*p.deriv r ∧ 0 < u)

structure Vertex where
  poly : Cubic
  slopeLo : ℤ

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def scale : ℤ := 27*65536^4*60000

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def vertex (samples : ℕ→ℤ) (i k : ℕ) : Vertex :=
  let y := QuinticSineGrid.span samples (5*k+2*i)
  let j := QuinticSineGrid.span samples (3*k+2*i)
  let z := QuinticSineGrid.span samples (2*k)
  let c := QuinticSineGrid.span samples (2*k+256)
  let j₂ := j.square
  let a₀ := 4*60000*(y.mul (j.mul j₂)).lo-12*27*65536^4
  let a₁ := 9*65536^2*60000*(3*z.square.lo-4*j₂.hi)-30*27*65536^4
  let a₂ := 4*27*65536^3*60000*c.lo-5*27*65536^4
  ⟨⟨a₀*512^6,a₁*512^4,a₂*512^2,-4*scale⟩,(y.mul j).lo⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def vertices (samples : ℕ→ℤ) (i k : ℕ) : List Vertex :=
  [vertex samples i k,vertex samples (i+1) k,vertex samples i (k+1),vertex samples (i+1) (k+1)]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Vertex.slopeCheck (v : Vertex) (m : ℕ) : Bool :=
  decide (7500*65536^2*(m:ℤ)^2  <  512^2*(2500*v.slopeLo-65536^2))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def bandsCheck (vs : List Vertex) (prev : ℕ) : List Band → Bool
  | [] => true
  | w :: ws =>
    decide (prev ≤ w.lo ∧ w.lo < w.hi) && vs.all (fun v=>v.poly.positive w) && bandsCheck vs w.hi ws

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def columnCheck (samples : ℕ→ℤ) (i k : ℕ) (c : Column) : Bool :=
  let vs := vertices samples i k
  (c.slopeEnd==0 || vs.all (fun v=>v.slopeCheck c.slopeEnd)) && bandsCheck vs 0 c.bands

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def blockCheck (samples : ℕ→ℤ) (i k : ℕ) : List Column → Bool
  | [] => true
  | c :: cs => columnCheck samples i k c && blockCheck samples i (k+1) cs

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def bandUnits (ws : List Band) := (ws.map (fun w=>w.hi-w.lo)).sum
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def columnUnits (c : Column) := c.slopeEnd + bandUnits c.bands
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def blockUnits (cs : List Column) := (cs.map columnUnits).sum

/- Each leaf checks adjacent angular columns; joins concatenate contiguous
segments and add their independently certified amounts of area. -/
inductive Segment (samples : ℕ→ℤ) (i : ℕ) : ℕ→ℕ→ℕ→Prop where
  | checked (k n u : ℕ) (cs : List Column) (ok : blockCheck samples i k cs=true)
      (endpoint : k+cs.length=n) (width : blockUnits cs=u) : Segment samples i k n u
  | join {k m n u v : ℕ} : Segment samples i k m u → Segment samples i m n v →
      Segment samples i k n (u+v)

end EHP.Certificates.QuinticPaired

noncomputable section
open Set
namespace EHP.Certificates.QuinticPaired

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Cubic.value (p : Cubic) (t : ℝ) : ℝ := p.a+t*(p.b+t*(p.c+t*p.d))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Cubic.slope (p : Cubic) (t : ℝ) : ℝ := p.b+t*(2*p.c+3*p.d*t)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem cast_eval (p : Cubic) (l : ℤ) : ((p.eval l:ℤ):ℝ)=p.value l := by
  simp [Cubic.eval,Cubic.value]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem cast_deriv (p : Cubic) (l : ℤ) : ((p.deriv l:ℤ):ℝ)=p.slope l := by
  simp [Cubic.deriv,Cubic.slope]

/- A positive Bernstein expansion certifies the whole interval, including
both endpoints. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem Cubic.positive_sound (p : Cubic) (w : Band) (hw : w.lo < w.hi)
    (hp : p.positive w=true) {x : ℝ} (hx : x∈Icc ((w.lo:ℝ)^2) ((w.hi:ℝ)^2)) :
    0 < p.value x := by
  let l : ℤ := (w.lo:ℤ)^2
  let r : ℤ := (w.hi:ℤ)^2
  have hv : 0 < 3*p.eval l ∧ 0 < 3*p.eval l+(r-l)*p.deriv l ∧
      0 < 3*p.eval r-(r-l)*p.deriv r ∧ 0 < 3*p.eval r := of_decide_eq_true hp
  have H : 0 < 3*p.value (l:ℝ) ∧ 0 < 3*p.value (l:ℝ)+((r:ℝ)-l)*p.slope (l:ℝ) ∧
      0 < 3*p.value (r:ℝ)-((r:ℝ)-l)*p.slope (r:ℝ) ∧ 0 < 3*p.value (r:ℝ) := by
    simp only [←cast_eval,←cast_deriv]
    exact_mod_cast hv
  have hx' : x∈Icc (l:ℝ) (r:ℝ) := by simpa only [l,r,Int.cast_pow,Int.cast_natCast] using hx
  have hrl : (l:ℝ) < r := by
    simp only [l,r,Int.cast_pow,Int.cast_natCast]
    exact pow_lt_pow_left₀ (by exact_mod_cast hw) (by positivity) (by decide)
  rcases H with ⟨v₀,v₁,v₂,v₃⟩
  rcases hx'.2.lt_or_eq with hr | rfl
  · have hu := sub_pos.mpr hr
    have ht := sub_nonneg.mpr hx'.1
    have V : 0  <  3*p.value (l:ℝ)*((r:ℝ)-x)^3 +
        3*(3*p.value (l:ℝ)+((r:ℝ)-l)*p.slope (l:ℝ))*((r:ℝ)-x)^2*(x-l) +
        3*(3*p.value (r:ℝ)-((r:ℝ)-l)*p.slope (r:ℝ))*((r:ℝ)-x)*(x-l)^2 +
        3*p.value (r:ℝ)*(x-l)^3 := by positivity
    have he : 3*((r:ℝ)-l)^3*p.value x =
        3*p.value (l:ℝ)*((r:ℝ)-x)^3 +
        3*(3*p.value (l:ℝ)+((r:ℝ)-l)*p.slope (l:ℝ))*((r:ℝ)-x)^2*(x-l) +
        3*(3*p.value (r:ℝ)-((r:ℝ)-l)*p.slope (r:ℝ))*((r:ℝ)-x)*(x-l)^2 +
        3*p.value (r:ℝ)*(x-l)^3 := by
      simp only [Cubic.slope,Cubic.value]; ring
    rw [←he] at V
    by_contra! hn
    exact V.not_ge (mul_nonpos_of_nonneg_of_nonpos (by have := sub_pos.mpr hrl; positivity) hn)
  · linarith only [v₃]

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates
noncomputable section
open Set QuinticPaired
open scoped ENNReal
namespace CubicHeightColumn

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def evenNumerator (D y j s k t : ℝ) : ℝ :=
  4*D^2*y*j^3 + D^2*(27*s^2-36*j^2)*t^2 + 108*D*k*t^4 - 108*t^6

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def oddNumerator (D x y s t : ℝ) : ℝ := 2*D*t*y*s + 4*t^3*x

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def evenPoly (c : CubicHeightColumn) : Cubic :=
  let D : ℤ := c.den
  let j3 := c.j.mul c.j.square
  ⟨4*D^2*(c.y.mul j3).lo, D^2*(27*c.s.square.lo-36*c.j.square.hi),
    108*D*c.k.lo, -108⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def oddSpan (c : CubicHeightColumn) (band : Band) : IntSpan :=
  let t : IntSpan := ⟨band.lo,band.hi⟩
  t.mul ((IntSpan.scale (2*c.den) (c.y.mul c.s)).add
    (IntSpan.scale 4 (c.x.mul t.square)))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem evenPoly_le (c : CubicHeightColumn) {y j s k : ℝ} (hy : c.y.Contains y)
    (hj : c.j.Contains j) (hs : c.s.Contains s) (hk : c.k.Contains k) (t : ℝ) :
    c.evenPoly.value (t^2)  ≤  evenNumerator c.den y j s k t := by
  have hj₃ := IntSpan.mul_mem hj (IntSpan.square_mem hj)
  have product := (IntSpan.mul_mem hy hj₃).1
  have const : 4*(c.den:ℝ)^2*(c.y.mul (c.j.mul c.j.square)).lo  ≤ 
      4*(c.den:ℝ)^2*(y*(j*j^2)) := by gcongr
  have quad : (c.den:ℝ)^2*(27*(c.s.square.lo:ℝ)-36*c.j.square.hi)*t^2  ≤ 
      (c.den:ℝ)^2*(27*s^2-36*j^2)*t^2 := by
    have sLo := (IntSpan.square_mem hs).1
    have jHi := (IntSpan.square_mem hj).2
    gcongr
  have quart : 108*(c.den:ℝ)*c.k.lo*t^4  ≤  108*(c.den:ℝ)*k*t^4 := by
    have := hk.1
    gcongr
  dsimp only [evenPoly,Cubic.value,evenNumerator]
  push_cast
  linarith only [const,quad,quart]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem oddSpan_mem (c : CubicHeightColumn) (band : Band) {x y s t : ℝ}
    (hx : c.x.Contains x) (hy : c.y.Contains y) (hs : c.s.Contains s)
    (ht : t ∈ Icc (band.lo:ℝ) (band.hi:ℝ)) :
    (c.oddSpan band).Contains (oddNumerator c.den x y s t) := by
  let it : IntSpan := ⟨band.lo,band.hi⟩
  have hit : it.Contains t := by simpa [it,IntSpan.Contains] using ht
  have H := IntSpan.mul_mem hit (IntSpan.add_mem
    (IntSpan.scale_mem (2*c.den) (IntSpan.mul_mem hy hs))
    (IntSpan.scale_mem 4 (IntSpan.mul_mem hx (IntSpan.square_mem hit))))
  convert H using 1 <;> first | rfl | (unfold oddNumerator; push_cast; ring)

/- After the common rescaling, the signed numerator is 27 D^6 times
the corresponding discriminant test in the physical coordinates. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem physical_scale (D y x j s k r h : ℝ) :
    evenNumerator D (D*y) (D*j) (D*s) (D*k) (D*h) +
        27*(D*(D*r)*(D*y))^2 + 27*D*(D*r)*oddNumerator D (D*x) (D*y) (D*s) (D*h) =
      27*D^6*(4/27*y*j^3 + h^2*(s^2-4/3*j^2) + 4*k*h^4 - 4*h^6 +
        (r*y)^2 + r*(2*h*y*s+4*h^3*x)) := by
  unfold evenNumerator oddNumerator
  ring

end CubicHeightColumn


end
end EHP.Certificates

noncomputable section
open Polynomial Complex Set
open scoped ENNReal

namespace EHP

/- Lower bounds for the number of opposite heights that lose intersections.
The first flag certifies both signs and the second certifies at least one sign. -/
structure HeightPairCertificate (p : ℂ[X]) (θ h : ℝ) (both one : Bool) : Prop where
  two : both = true → missingSlicePair p θ h = 1 ∧ missingSlicePair p θ (-h) = 1
  someSign : one = true → missingSlicePair p θ h = 1 ∨ missingSlicePair p θ (-h) = 1

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem HeightPairCertificate.combine {p : ℂ[X]} {θ h : ℝ} {b₁ o₁ b₂ o₂ : Bool}
    (c₁ : HeightPairCertificate p θ h b₁ o₁) (c₂ : HeightPairCertificate p θ h b₂ o₂) :
    HeightPairCertificate p θ h (b₁ || b₂) (o₁ || o₂) := by
  constructor
  · intro he
    exact (Bool.or_eq_true_iff.mp he).elim c₁.two c₂.two
  · intro he
    exact (Bool.or_eq_true_iff.mp he).elim c₁.someSign c₂.someSign

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem HeightPairCertificate.count_le {p : ℂ[X]} {θ h : ℝ} {b o : Bool}
    (c : HeightPairCertificate p θ h b o) :
    ((b.toNat + o.toNat : ℕ) : ℝ≥0∞)  ≤  missingSlicePair p θ h + missingSlicePair p θ (-h) := by
  cases b <;> cases o
  · simp
  · rcases c.someSign rfl with h₁ | h₂
    · simpa [h₁] using (le_self_add : (1:ℝ≥0∞)  ≤  1 + missingSlicePair p θ (-h))
    · simpa [h₂] using (le_add_self : (1:ℝ≥0∞)  ≤  missingSlicePair p θ h + 1)
  · obtain ⟨h₁,h₂⟩ := c.two rfl
    norm_num [h₁,h₂]
  · obtain ⟨h₁,h₂⟩ := c.two rfl
    norm_num [h₁,h₂]

/- A nonsplit derivative at a height is a certificate for the original slice.
Each sign and each derivative may be certified by a different test. -/
/- Bounds for the even and odd parts of the cubic discriminant.
The free parameter `anchor` selects a supporting line for a quadratic on [l,u].
The conclusion applies to both signs of any r in the stated magnitude range. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem paired_quadratic_bounds (e y r w E Y l u v V anchor : ℝ)
    (hE : E  ≤  e) (hY : 0  ≤  Y) (hy : Y  ≤  |y|)
    (hl : 0  ≤  l) (hr : l  ≤  |r|) (hu : |r|  ≤  u)
    (hv : 0  ≤  v) (hw : v  ≤  |w|) (hV : |w|  ≤  V) :
    E + min ((2*Y^2*anchor-V)*l) ((2*Y^2*anchor-V)*u) - (Y*anchor)^2  ≤ 
        e + (r*y)^2 - |r*w| ∧
    E + (l*Y)^2 + l*v  ≤  e + (r*y)^2 + |r*w| := by
  have hy₂ : (|r| * Y)^2  ≤  (r*y)^2 := by
    rw [←sq_abs (r*y),abs_mul]
    gcongr
  have hl₂ : (l*Y)^2  ≤  (r*y)^2 := by
    refine le_trans ?_ hy₂
    gcongr
  have hmin : min ((2*Y^2*anchor-V)*l) ((2*Y^2*anchor-V)*u)  ≤ 
      (2*Y^2*anchor-V) * |r| := by
    by_cases hc : 0  ≤  2*Y^2*anchor-V
    · exact (min_le_left ..).trans (mul_le_mul_of_nonneg_left hr hc)
    · exact (min_le_right ..).trans (mul_le_mul_of_nonpos_left hu (le_of_not_ge hc))
  have upper : |r*w|  ≤  |r| * V := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hV (abs_nonneg _)
  have lower : l*v  ≤  |r*w| := by rw [abs_mul]; exact mul_le_mul hr hw hv (abs_nonneg _)
  constructor
  · nlinarith only [hE,hmin,hy₂,upper,sq_nonneg (Y*(|r| - anchor))]
  · linarith only [hE,hl₂,lower]

/- Two evaluations with opposite heights have the same even part and opposite
odd parts. In particular the magnitude of the projected cubic coefficient suffices. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem heightPairCertificate_of_cubic {p : ℂ[X]} (hp : p.Monic) (hn : 3  ≤  p.natDegree)
    (hc : IsCentered p) (θ h e w y r : ℝ) (b o : Bool)
    (plus : cubicLineTest p 1 θ h = e + (r*y)^2 + r*w)
    (minus : cubicLineTest p 1 θ (-h) = e + (r*y)^2 - r*w)
    (both : b = true → 0  <  e + (r*y)^2 - |r*w|)
    (one : o = true → 0  <  e + (r*y)^2 + |r*w|) :
    HeightPairCertificate p θ h b o := by
  have hit := missingSlicePair_of_cubicLineTest p hp hn hc θ
  constructor
  · intro yes
    constructor
    · apply hit
      rw [plus]
      linarith only [both yes,neg_abs_le (r*w)]
    · apply hit
      rw [minus]
      linarith only [both yes,le_abs_self (r*w)]
  · intro yes
    rcases le_total 0 (r*w) with hw | hw
    · left
      apply hit
      rw [plus]
      simpa only [abs_of_nonneg hw] using one yes
    · right
      apply hit
      rw [minus]
      simpa only [abs_of_nonpos hw,sub_eq_add_neg] using one yes

end EHP

noncomputable section
namespace EHP.Certificates
open Set QuinticPaired

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem abs_span_bounds {I : IntSpan} {x : ℝ} (h : I.Contains x) :
    0  ≤  (I.absLo:ℝ) ∧ (I.absLo:ℝ)  ≤  |x| ∧ |x|  ≤  (I.absHi:ℝ) := by
  constructor
  · simp only [IntSpan.absLo,Int.cast_max,Int.cast_zero]
    exact le_max_left .. 
  constructor
  · simp only [IntSpan.absLo,Int.cast_max,Int.cast_zero,Int.cast_neg,max_le_iff]
    exact ⟨abs_nonneg _,h.1.trans (le_abs_self _),(neg_le_neg h.2).trans (neg_le_abs _)⟩
  · simp only [IntSpan.absHi,Int.cast_max,Int.cast_neg]
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left (-(I.lo:ℝ)) (I.hi:ℝ))).trans
      (by simpa using h.1),h.2.trans (le_max_right _ _)⟩

namespace CubicHeightColumn

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def bothTerm (c : CubicHeightColumn) (band : Band) (anchor : ℤ) : ℤ :=
  let Y : ℤ := c.den*c.y.absLo
  let V : ℤ := c.den*(c.oddSpan band).absHi
  let slope := 2*Y^2*anchor - V
  min (slope*c.r.absLo) (slope*c.r.absHi) - (Y*anchor)^2

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def oneTerm (c : CubicHeightColumn) (band : Band) : ℤ :=
  (c.r.absLo*((c.den:ℤ)*c.y.absLo))^2 +
    c.r.absLo*((c.den:ℤ)*(c.oddSpan band).absLo)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def adjusted (p : Cubic) (adjustment : ℤ) : Cubic := {p with a := p.a+27*adjustment}

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem adjusted_value (p : Cubic) (a : ℤ) (t : ℝ) :
    (adjusted p a).value t = p.value t + 27*a := by
  push_cast [adjusted,Cubic.value]
  ring

/- Combine bounds for the projected constant coefficient with the even and
odd parts. The two bounds apply to the smaller and larger discriminants. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem terms_le (c : CubicHeightColumn) (band : Band) (anchor : ℤ)
    {x y s r t : ℝ} (hx : c.x.Contains x) (hy : c.y.Contains y)
    (hs : c.s.Contains s) (hr : c.r.Contains |r|) (ht : t ∈ Icc (band.lo:ℝ) (band.hi:ℝ)) :
    let D := (c.den:ℝ)
    let W := oddNumerator D x y s t
    ((c.bothTerm band anchor : ℤ):ℝ)  ≤  (r*(D*y))^2 - |r*(D*W)| ∧
    ((c.oneTerm band : ℤ):ℝ)  ≤  (r*(D*y))^2 + |r*(D*W)| := by
  dsimp only
  let D : ℝ := c.den
  let W := oddNumerator D x y s t
  have hD : 0 ≤ D := Nat.cast_nonneg _
  obtain ⟨hyl,ylo,yhi⟩ := abs_span_bounds hy
  obtain ⟨hrl,rlo,rhi⟩ := abs_span_bounds hr
  simp only [abs_abs] at rlo rhi
  obtain ⟨hol,olo,ohi⟩ := abs_span_bounds (c.oddSpan_mem band hx hy hs ht)
  have hyl' : D*c.y.absLo  ≤  |D*y| := by
    rw [abs_mul,abs_of_nonneg hD]
    exact mul_le_mul_of_nonneg_left ylo hD
  have wol : D*(c.oddSpan band).absLo  ≤  |D*W| := by
    rw [abs_mul,abs_of_nonneg hD]
    exact mul_le_mul_of_nonneg_left olo hD
  have woh : |D*W|  ≤  D*(c.oddSpan band).absHi := by
    rw [abs_mul,abs_of_nonneg hD]
    exact mul_le_mul_of_nonneg_left ohi hD
  have H := EHP.paired_quadratic_bounds 0 (D*y) r (D*W) 0 (D*c.y.absLo)
    c.r.absLo c.r.absHi (D*(c.oddSpan band).absLo) (D*(c.oddSpan band).absHi)
    anchor le_rfl (mul_nonneg hD hyl) hyl' hrl rlo rhi (mul_nonneg hD hol) wol woh
  simpa only [bothTerm,oneTerm,Int.cast_sub,Int.cast_min,Int.cast_mul,Int.cast_pow,
    Int.cast_natCast,Int.cast_ofNat,Int.cast_add,zero_add,D,W] using H

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def bothPass (c : CubicHeightColumn) (band : Band) (anchor : ℤ) : Bool :=
  (adjusted c.evenPoly (c.bothTerm band anchor)).positive band

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def onePass (c : CubicHeightColumn) (band : Band) : Bool :=
  (adjusted c.evenPoly (c.oneTerm band)).positive band

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem band_sound (c : CubicHeightColumn) (band : Band) (anchor : ℤ)
    (hw : band.lo  <  band.hi) {x y j s k r t : ℝ} (hx : c.x.Contains x) (hy : c.y.Contains y)
    (hj : c.j.Contains j) (hs : c.s.Contains s) (hk : c.k.Contains k)
    (hr : c.r.Contains |r|) (ht : t ∈ Icc (band.lo:ℝ) (band.hi:ℝ)) :
    let D := (c.den:ℝ)
    let E := evenNumerator D y j s k t
    let W := oddNumerator D x y s t
    (c.bothPass band anchor = true → 0  <  E + 27*((r*(D*y))^2 - |r*(D*W)|)) ∧
    (c.onePass band = true → 0  <  E + 27*((r*(D*y))^2 + |r*(D*W)|)) := by
  dsimp only
  have t2 : t^2 ∈ Icc ((band.lo:ℝ)^2) ((band.hi:ℝ)^2) :=
    ⟨pow_le_pow_left₀ (Nat.cast_nonneg _) ht.1 _,pow_le_pow_left₀ ((Nat.cast_nonneg _).trans ht.1) ht.2 _⟩
  have even := c.evenPoly_le hy hj hs hk t
  obtain ⟨ll,gg⟩ := c.terms_le band anchor hx hy hs hr ht
  constructor
  · intro h
    have hpos := Cubic.positive_sound (adjusted c.evenPoly (c.bothTerm band anchor)) band hw h t2
    rw [adjusted_value] at hpos
    linarith only [hpos,even,ll]
  · intro h
    have hpos := Cubic.positive_sound (adjusted c.evenPoly (c.oneTerm band)) band hw h t2
    rw [adjusted_value] at hpos
    linarith only [hpos,even,gg]

end CubicHeightColumn
end EHP.Certificates

namespace EHP
noncomputable section
open Polynomial Complex Set MeasureTheory Filter Finset
open scoped ENNReal
open EHP.Certificates EHP.Certificates.QuinticPaired
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem cubic_height_band_for_polynomial (p : ℂ[X]) (hp : p.Monic)
    (hn : 3 ≤ p.natDegree) (hc : IsCentered p) (θ h : ℝ) (E J : ℂ) (r : ℝ)
    (coord : ∀ t, cubicLineTest p 1 θ t = cubicSliceTest E J r t)
    (c : CubicHeightColumn) (hD : 0 < c.den) (enc : CubicHeightEnclosure c E J r)
    (band : Band) (hw : band.lo < band.hi) (anchor : ℤ)
    (height : (c.den:ℝ)*h ∈ Icc (band.lo:ℝ) (band.hi:ℝ)) :
    HeightPairCertificate p θ h (c.bothPass band anchor) (c.onePass band) := by
  let D : ℝ := c.den
  let y := E.im
  let x := E.re
  let j := J.im
  let s := (E*star J).im
  let k := (E*star J).re
  let e := 4/27*y*j^3 + h^2*(s^2-4/3*j^2) + 4*k*h^4 - 4*h^6
  let w := 2*h*y*s+4*h^3*x
  have denpos : 0  <  D := by
    dsimp only [D]
    exact_mod_cast hD
  have pos : 0 < 27*D^6 := by positivity
  have rmag : c.r.Contains |D*r| := by
    rw [abs_mul,abs_of_pos denpos]
    exact enc.rmag
  have test := c.band_sound band anchor hw enc.x enc.y enc.j enc.s enc.k rmag height
  have escale : CubicHeightColumn.evenNumerator D (D*y) (D*j) (D*s) (D*k) (D*h) =
      27*D^6*e := by unfold CubicHeightColumn.evenNumerator; dsimp only [e]; ring
  have wscale : CubicHeightColumn.oddNumerator D (D*x) (D*y) (D*s) (D*h) = D^4*w := by
    unfold CubicHeightColumn.oddNumerator; dsimp only [w]; ring
  have sqscale : (D*r*(D*(D*y)))^2 = D^6*(r*y)^2 := by ring
  have ascale : |D*r*(D*(D^4*w))| = D^6 * |r*w| := by
    rw [show D*r*(D*(D^4*w))=D^6*(r*w) by ring,abs_mul,abs_of_nonneg (by positivity : 0 ≤ D^6)]
  change (_ → 0  <  CubicHeightColumn.evenNumerator D (D*y) (D*j) (D*s) (D*k) (D*h) +
    27*((D*r*(D*(D*y)))^2 - |D*r*(D*CubicHeightColumn.oddNumerator D (D*x) (D*y) (D*s) (D*h))|)) ∧
    (_ → 0  <  CubicHeightColumn.evenNumerator D (D*y) (D*j) (D*s) (D*k) (D*h) +
    27*((D*r*(D*(D*y)))^2 + |D*r*(D*CubicHeightColumn.oddNumerator D (D*x) (D*y) (D*s) (D*h))|)) at test
  rw [escale,wscale,sqscale,ascale] at test
  apply heightPairCertificate_of_cubic hp hn hc θ h e w y r
  · rw [coord]
    dsimp [cubicSliceTest,e,w,x,y,s,j,k]
    ring
  · rw [coord]
    dsimp [cubicSliceTest,e,w,x,y,s,j,k]
    ring
  · intro yes
    apply (mul_pos_iff_of_pos_left pos).mp
    linarith only [test.1 yes]
  · intro yes
    apply (mul_pos_iff_of_pos_left pos).mp
    linarith only [test.2 yes]


end
end EHP

noncomputable section
open Polynomial MeasureTheory Set Finset
open scoped ENNReal
open EHP.Certificates.QuinticPaired

namespace EHP.HeightBands

/- Different tests may certify either sign of a height. Within each list
the intervals are disjoint. The two lists may overlap. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def ordered (cap previous : ℕ) : List Band → Bool
  | [] => true
  | w::ws => decide (previous ≤ w.lo ∧ w.lo < w.hi ∧ w.hi ≤ cap) && ordered cap w.hi ws

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def cells : List Band → Finset ℕ
  | [] => ∅
  | w::ws => Finset.Ico w.lo w.hi ∪ cells ws

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem mem_cells {j : ℕ} {ws : List Band} (hj : j∈cells ws) :
    ∃ w∈ws, w.lo ≤ j ∧ j < w.hi := by
  induction ws with
  | nil => simp [cells] at hj
  | cons w ws ih =>
    rcases Finset.mem_union.mp hj with head|tail
    · exact ⟨w,List.mem_cons_self,Finset.mem_Ico.mp head⟩
    · obtain ⟨u,hu,hit⟩ := ih tail
      exact ⟨u,List.mem_cons_of_mem w hu,hit⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem bounds (cap : ℕ) (ws : List Band) (previous : ℕ)
    (ok : ordered cap previous ws=true) :
    (cells ws ⊆ Finset.Ico previous cap) ∧ (cells ws).card=bandUnits ws := by
  induction ws generalizing previous with
  | nil => simp [cells,bandUnits]
  | cons w ws ih =>
    obtain ⟨⟨lo,hw,hi⟩,rest⟩ : (previous ≤ w.lo ∧ w.lo < w.hi ∧ w.hi ≤ cap) ∧ ordered cap w.hi ws=true := by
      simpa only [ordered,Bool.and_eq_true,decide_eq_true_eq] using ok
    obtain ⟨sub,card⟩ := ih w.hi rest
    have disj : Disjoint (Finset.Ico w.lo w.hi) (cells ws) := by
      apply Finset.disjoint_left.mpr
      intro j a b
      exact (not_lt_of_ge (Finset.mem_Ico.mp (sub b)).1) (Finset.mem_Ico.mp a).2
    constructor
    · intro j hj
      rcases Finset.mem_union.mp hj with h|h
      · obtain ⟨l,r⟩ := Finset.mem_Ico.mp h
        exact Finset.mem_Ico.mpr ⟨lo.trans l,r.trans_le hi⟩
      · obtain ⟨l,r⟩ := Finset.mem_Ico.mp (sub h)
        exact Finset.mem_Ico.mpr ⟨lo.trans (hw.le.trans l),r⟩
    · simp only [cells,Finset.card_union_of_disjoint disj,Nat.card_Ico,card,
        bandUnits,List.map_cons,List.sum_cons]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem sum_hits (cap : ℕ) (ws : List Band) (ok : ordered cap 0 ws=true) :
    ∑ j ∈ range cap, (if j∈cells ws then 1 else 0 : ℕ) = bandUnits ws := by
  obtain ⟨sub,card⟩ := bounds cap ws 0 ok
  have s : cells ws ⊆ range cap := fun j hj => mem_range.mpr (Finset.mem_Ico.mp (sub hj)).2
  rw [Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr s]
  exact card

end EHP.HeightBands

noncomputable section
open Polynomial Complex

namespace EHP.Certificates.CubicHeightColumn

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def magnitude (s : IntSpan) : IntSpan := ⟨s.absLo,s.absHi⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem magnitude_mem {s : IntSpan} {x : ℝ} (h : s.Contains x) :
    (magnitude s).Contains |x| := by
  constructor
  · simp only [magnitude,IntSpan.absLo,Int.cast_max,Int.cast_zero,Int.cast_neg,max_le_iff]
    exact ⟨abs_nonneg _,h.1.trans (le_abs_self _),(neg_le_neg h.2).trans (neg_le_abs _)⟩
  · simp only [magnitude,IntSpan.absHi,Int.cast_max,Int.cast_neg]
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left (-(s.lo:ℝ)) (s.hi:ℝ))).trans
      (by simpa using h.1),h.2.trans (le_max_right _ _)⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def projectedMagnitude (c : CubicHeightColumn) (H : ℕ) : IntSpan :=
  IntSpan.scale (H^3) (c.y.square.mul c.r)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def centerMagnitude (c : CubicHeightColumn) (H : ℕ) (t : IntSpan) : IntSpan :=
  IntSpan.scale c.den (magnitude (c.centerSpan H t))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def squareGap (c : CubicHeightColumn) (H : ℕ) (t : IntSpan) : ℤ :=
  ((c.projectedMagnitude H).sub (c.centerMagnitude H t)).absLo

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def squareSum (c : CubicHeightColumn) (H : ℕ) (t : IntSpan) : ℤ :=
  max 0 ((c.projectedMagnitude H).lo+(c.centerMagnitude H t).lo)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def squareBothPass (c : CubicHeightColumn) (H : ℕ) (t : IntSpan) : Bool :=
  decide (4*(c.cubeUpper H t)^3  <  27*(c.squareGap H t)^2)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def squareOnePass (c : CubicHeightColumn) (H : ℕ) (t : IntSpan) : Bool :=
  decide (4*(c.cubeUpper H t)^3  <  27*(c.squareSum H t)^2)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem opposite_squares (x y : ℝ) :
    (|x|-|y|)^2  ≤  (x+y)^2 ∧ (|x|-|y|)^2  ≤  (x-y)^2 ∧
    ((|x|+|y|)^2=(x+y)^2 ∨ (|x|+|y|)^2=(x-y)^2) := by
  constructor
  · apply sq_le_sq.mpr
    simpa only [Real.dist_eq,sub_zero,abs_neg,sub_neg_eq_add] using abs_dist_sub_le x (-y) 0
  constructor
  · apply sq_le_sq.mpr
    simpa only [Real.dist_eq,sub_zero] using abs_dist_sub_le x y 0
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · left; rw [abs_of_nonneg hx,abs_of_nonneg hy]
  · right; rw [abs_of_nonneg hx,abs_of_nonpos hy]; ring
  · right; rw [abs_of_nonpos hx,abs_of_nonneg hy]; ring
  · left; rw [abs_of_nonpos hx,abs_of_nonpos hy]; ring

/- Squaring the two necessary inequalities at opposite heights gives
integer tests without square roots. The constant projected at a direction
may be enclosed independently of the height band. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem square_height_certificate (c : CubicHeightColumn) (H : ℕ) (t : IntSpan)
    (p : ℂ[X]) (hp : p.Monic) (hn : 3 ≤ p.natDegree) (hc : IsCentered p)
    (θ h : ℝ) (E J : ℂ) (r : ℝ) (hE : ‖E‖=1)
    (coord : ∀ z, cubicLineTest p 1 θ z = cubicSliceTest E J r z)
    (enc : CubicHeightEnclosure c E J r) (height : t.Contains ((H:ℝ)*h)) :
    HeightPairCertificate p θ h (c.squareBothPass H t) (c.squareOnePass H t) := by
  let D : ℝ := c.den
  let P := D^3*(H:ℝ)^3*(E.im^2*r)
  let K := D^3*(H:ℝ)^3*(h*E.im*(E*star J).im+2*h^3*E.re)
  let A : ℝ := c.cubeUpper H t
  obtain ⟨upper,center⟩ := column_bounds c H t E J r h enc height
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hP : (c.projectedMagnitude H).Contains |P| := by
    have mem := IntSpan.scale_mem (H^3) (IntSpan.mul_mem (IntSpan.square_mem enc.y) enc.rmag)
    have repr : |P|=(H:ℝ)^3*((D*E.im)^2*(D*|r|)) := by
      dsimp only [P]
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ D^3*(H:ℝ)^3),
        abs_mul, abs_of_nonneg (sq_nonneg _)]
      ring
    rw [repr]
    simpa only [projectedMagnitude,Nat.cast_pow,D] using mem
  have hK : (c.centerMagnitude H t).Contains |K| := by
    let k := D^2*(H:ℝ)^3*(h*E.im*(E*star J).im+2*h^3*E.re)
    have repr : K=D*k := by dsimp only [K,k]; ring
    rw [repr,abs_mul,abs_of_nonneg hD]
    exact IntSpan.scale_mem c.den (magnitude_mem center)
  have gapBounds := (magnitude_mem (IntSpan.sub_mem hP hK)).1
  change (c.squareGap H t:ℝ)  ≤  abs (|P|-|K|) at gapBounds
  have gap₀ : (0:ℝ)  ≤  (c.squareGap H t:ℝ) := by
    simp only [squareGap,IntSpan.absLo,Int.cast_max,Int.cast_zero]
    exact le_max_left .. 
  have sum₀ : (0:ℝ)  ≤  (c.squareSum H t:ℝ) := by
    simp only [squareSum,Int.cast_max,Int.cast_zero]
    exact le_max_left ..
  have sumBounds : (c.squareSum H t:ℝ)  ≤  |P|+|K| := by
    simp only [squareSum,Int.cast_max,Int.cast_zero,Int.cast_add,max_le_iff]
    exact ⟨add_nonneg (abs_nonneg _) (abs_nonneg _),add_le_add hP.1 hK.1⟩
  have necessary (z : ℝ) (same : z^2=h^2) (keep : missingSlicePair p θ z ≠ 1) :
      27*(D^3*(H:ℝ)^3*(E.im^2*r + z*E.im*(E*star J).im+2*z^3*E.re))^2  ≤  4*A^3 := by
    have raw := projected_bound_of_no_missing_pair p hp hn hc θ z E J r hE (coord z) keep
    have scaled := mul_le_mul_of_nonneg_left raw
      (show 0 ≤ 27*D^6*(H:ℝ)^6 by positivity)
    have bound : 3*D^2*(H:ℝ)^2*(z^2-E.im*J.im/3)  ≤  A := by simpa only [same] using upper
    have cubed := (show Odd (3:ℕ) from ⟨1,rfl⟩).pow_le_pow.mpr bound
    calc _  ≤  4*(3*D^2*(H:ℝ)^2*(z^2-E.im*J.im/3))^3 := by
                nlinarith only [scaled]
         _  ≤  4*A^3 := mul_le_mul_of_nonneg_left cubed (by norm_num)
  have plus (keep : missingSlicePair p θ h ≠ 1) : 27*(P+K)^2  ≤  4*A^3 := by
    convert necessary h rfl keep using 1 <;> dsimp only [P,K] <;> ring
  have minus (keep : missingSlicePair p θ (-h) ≠ 1) : 27*(P-K)^2  ≤  4*A^3 := by
    convert necessary (-h) (by ring) keep using 1 <;> dsimp only [P,K] <;> ring
  obtain ⟨sgPlus,sgMinus,lg⟩ := opposite_squares P K
  have sg : (c.squareGap H t:ℝ)^2  ≤  (|P|-|K|)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ gap₀ gapBounds 2
  constructor
  · intro yes
    have strict : 4*A^3  <  27*(c.squareGap H t:ℝ)^2 := by
      dsimp only [A]
      exact_mod_cast (of_decide_eq_true yes : 4*(c.cubeUpper H t)^3  <  27*(c.squareGap H t)^2)
    constructor
    · by_contra keep
      linarith only [strict, sg, sgPlus, plus keep]
    · by_contra keep
      linarith only [strict, sg, sgMinus, minus keep]
  · intro yes
    have strict : 4*A^3  <  27*(c.squareSum H t:ℝ)^2 := by
      dsimp only [A]
      exact_mod_cast (of_decide_eq_true yes : 4*(c.cubeUpper H t)^3  <  27*(c.squareSum H t)^2)
    by_contra! none
    have l := pow_le_pow_left₀ sum₀ sumBounds 2
    rcases lg with eqn|eqn
    · rw [eqn] at l
      linarith only [strict,l,plus none.1]
    · rw [eqn] at l
      linarith only [strict,l,minus none.2]

end EHP.Certificates.CubicHeightColumn

namespace EHP.Certificates.SexticCubic
noncomputable section
open Polynomial Complex Set MeasureTheory Filter Finset
open scoped ENNReal
open EHP.Certificates.QuinticPaired
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def scaled (scale : ℕ) (w : Band) : Band := ⟨w.lo*scale,w.hi*scale⟩
end
end EHP.Certificates.SexticCubic

noncomputable section
open Set Polynomial
open EHP.Certificates.QuinticPaired

namespace EHP.Certificates.SexticBands

/- A height interval together with the choice of discriminant test and,
for the Cartesian test at both signs, the tangent point of the quadratic. -/
structure Mark where
  band : Band
  squared : Bool
  anchor : ℤ

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def heightSpan (w : Band) : IntSpan := ⟨w.lo,w.hi⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Mark.twoPass (c : CubicHeightColumn) (H scale : ℕ) (m : Mark) : Bool :=
  if m.squared then c.squareBothPass H (heightSpan m.band)
  else c.bothPass (SexticCubic.scaled scale m.band) m.anchor

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Mark.onePass (c : CubicHeightColumn) (H scale : ℕ) (m : Mark) : Bool :=
  if m.squared then c.squareOnePass H (heightSpan m.band)
  else c.onePass (SexticCubic.scaled scale m.band)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem grid_height (H : ℕ) (pos : 0  <  H) (w : Band) (h : ℝ)
    (inside : h ∈ Ioo ((w.lo : ℝ)*(1/H)) ((w.hi : ℝ)*(1/H))) :
    (H:ℝ)*h ∈ Ioo (w.lo:ℝ) (w.hi:ℝ) := by
  have hH : (0:ℝ) < H := by exact_mod_cast pos
  have endpoint (i : ℕ) : (H:ℝ)*((i:ℝ)*(1/H))=i := by field_simp
  exact ⟨endpoint w.lo ▸ mul_lt_mul_of_pos_left inside.1 hH,
    endpoint w.hi ▸ mul_lt_mul_of_pos_left inside.2 hH⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem Mark.sound (c : CubicHeightColumn) (H scale : ℕ) (hH : 0 < H)
    (hD : 0 < c.den) (prod : H*scale=c.den) (m : Mark)
    (p : ℂ[X]) (hp : p.Monic) (hn : 3 ≤ p.natDegree) (hc : IsCentered p)
    (θ h : ℝ) (E J : ℂ) (r : ℝ) (hE : ‖E‖=1)
    (coord : ∀ t, cubicLineTest p 1 θ t = cubicSliceTest E J r t)
    (enc : CubicHeightEnclosure c E J r)
    (inside : h∈Ioo ((m.band.lo:ℝ)*(1/H)) ((m.band.hi:ℝ)*(1/H))) :
    HeightPairCertificate p θ h (m.twoPass c H scale) (m.onePass c H scale) := by
  have ht := grid_height H hH m.band h inside
  cases test : m.squared with
  | true =>
    have height : (heightSpan m.band).Contains ((H:ℝ)*h) :=
      ⟨by exact_mod_cast ht.1.le,by exact_mod_cast ht.2.le⟩
    simpa only [Mark.twoPass,Mark.onePass,test,ite_true] using
      c.square_height_certificate H _ p hp hn hc θ h E J r hE coord enc height
  | false =>
    have hs : 0 < scale := by
      by_contra! hz
      have := Nat.eq_zero_of_le_zero hz
      simp [this] at prod
      omega
    have repr : ((c.den:ℝ)*h)=((H:ℝ)*h)*scale := by rw [←prod,Nat.cast_mul]; ring
    have width : m.band.lo  <  m.band.hi := by exact_mod_cast ht.1.trans ht.2
    have lower := mul_le_mul_of_nonneg_right ht.1.le (Nat.cast_nonneg scale : (0:ℝ) ≤ scale)
    have upper := mul_le_mul_of_nonneg_right ht.2.le (Nat.cast_nonneg scale : (0:ℝ) ≤ scale)
    have height : (c.den:ℝ)*h ∈ Icc
        ((SexticCubic.scaled scale m.band).lo:ℝ) ((SexticCubic.scaled scale m.band).hi:ℝ) := by
      simpa only [repr,SexticCubic.scaled,Nat.cast_mul,Set.mem_Icc] using And.intro lower upper
    have wide : (SexticCubic.scaled scale m.band).lo  <  (SexticCubic.scaled scale m.band).hi :=
      Nat.mul_lt_mul_of_pos_right width hs
    simpa only [Mark.twoPass,Mark.onePass,test,Bool.false_eq_true,ite_false] using
      cubic_height_band_for_polynomial p hp hn hc θ h E J r coord c hD enc _ wide m.anchor height

/- A partition in the magnitude of the projected third coefficient.
The left endpoint of each piece is the right endpoint of the preceding one. -/
structure Piece where
  stop : ℤ
  both : List Mark
  one : List Mark

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def withMagnitude (c : CubicHeightColumn) (l u : ℤ) : CubicHeightColumn :=
  {c with r:=⟨l,u⟩}

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Piece.check (c : CubicHeightColumn) (H scale cap mass : ℕ) (start : ℤ)
    (s : Piece) : Bool :=
  let b := s.both.map Mark.band
  let a := s.one.map Mark.band
  let col := withMagnitude c start s.stop
  ((HeightBands.ordered cap 0 b && HeightBands.ordered cap 0 a) &&
    decide (mass  ≤  bandUnits b+bandUnits a)) &&
  (s.both.all (Mark.twoPass col H scale) && s.one.all (Mark.onePass col H scale))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def piecesPass (c : CubicHeightColumn) (H scale cap mass : ℕ) (top : ℤ) :
    ℤ → List Piece → Bool
  | _, [] => false
  | l, s :: ss =>
    s.check c H scale cap mass l &&
      (decide (top ≤ s.stop) || piecesPass c H scale cap mass top s.stop ss)

/- Only the single value of the projection at the chosen direction is used
to select the height bands; its value is then fixed throughout the integration. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem locate_piece (c : CubicHeightColumn) (H scale cap mass : ℕ) (l u : ℤ)
    (parts : List Piece) (x : ℝ) (hl : (l:ℝ) ≤ x) (hu : x ≤ (u:ℝ))
    (ok : piecesPass c H scale cap mass u l parts = true) :
    ∃ a : ℤ, ∃ s : Piece, (⟨a,s.stop⟩:IntSpan).Contains x ∧
      s.check c H scale cap mass a = true := by
  induction parts generalizing l with
  | nil => simp [piecesPass] at ok
  | cons s ss ih =>
    obtain ⟨valid,rest⟩ := Bool.and_eq_true_iff.mp ok
    by_cases hit : x ≤ (s.stop:ℝ)
    · exact ⟨l,s,⟨hl,hit⟩,valid⟩
    · have cut : ¬ u ≤ s.stop := fun v => hit (hu.trans (by exact_mod_cast v))
      have tail : piecesPass c H scale cap mass u s.stop ss=true := by
        simpa only [cut,decide_false,Bool.false_or] using rest
      exact ih s.stop (le_of_lt (lt_of_not_ge hit)) tail

/- The two lists witness a lower bound for the height integral in this
direction. Their overlap contributes once for each missing sign. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def HeightWitness (p : ℂ[X]) (θ : ℝ) (H cap mass : ℕ) : Prop :=
  ∃ two one : List Band,
    HeightBands.ordered cap 0 two = true ∧ HeightBands.ordered cap 0 one = true ∧
    mass  ≤  bandUnits two+bandUnits one ∧
    (∀ w∈two, ∀ h∈Ioo ((w.lo:ℝ)*(1/H)) ((w.hi:ℝ)*(1/H)),
      missingSlicePair p θ h=1 ∧ missingSlicePair p θ (-h)=1) ∧
    (∀ w∈one, ∀ h∈Ioo ((w.lo:ℝ)*(1/H)) ((w.hi:ℝ)*(1/H)),
      missingSlicePair p θ h=1 ∨ missingSlicePair p θ (-h)=1)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem Piece.witness (base : CubicHeightColumn) (H scale cap mass : ℕ)
    (hH : 0 < H) (hD : 0 < base.den) (prod : H*scale=base.den) (l : ℤ) (s : Piece)
    (p : ℂ[X]) (hp : p.Monic) (hn : 3 ≤ p.natDegree) (hc : IsCentered p)
    (θ : ℝ) (E J : ℂ) (r : ℝ) (hE : ‖E‖=1)
    (coord : ∀ t, cubicLineTest p 1 θ t = cubicSliceTest E J r t)
    (enc : CubicHeightEnclosure (withMagnitude base l s.stop) E J r)
    (ok : s.check base H scale cap mass l=true) : HeightWitness p θ H cap mass := by
  obtain ⟨bounds,tests⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨orders,width⟩ := Bool.and_eq_true_iff.mp bounds
  obtain ⟨orderedBoth,orderedOne⟩ := Bool.and_eq_true_iff.mp orders
  obtain ⟨both,one⟩ := Bool.and_eq_true_iff.mp tests
  refine ⟨s.both.map Mark.band,s.one.map Mark.band,orderedBoth,orderedOne,
    of_decide_eq_true width,?_,?_⟩
  · intro w hw h hh
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hw
    exact (m.sound (withMagnitude base l s.stop) H scale hH hD prod
      p hp hn hc θ h E J r hE coord enc hh).two
      (List.all_eq_true.mp both m hm)
  · intro w hw h hh
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hw
    exact (m.sound (withMagnitude base l s.stop) H scale hH hD prod
      p hp hn hc θ h E J r hE coord enc hh).someSign
      (List.all_eq_true.mp one m hm)

end EHP.Certificates.SexticBands

noncomputable section
open Set Polynomial Complex Finset
open EHP.Certificates.SexticCubic

namespace EHP.Certificates.SexticBands

structure Grid where
  N : ℕ
  H : ℕ
  scale : ℕ
  cap : ℕ
  fourth : IntSpan
  third : ℕ

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Grid.col (g : Grid) (a w i : ℕ) : CubicHeightColumn :=
  SexticWindows.column g.N i a w g.fourth 0

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def RowBound (g : Grid) (a w i mass : ℕ) : Prop :=
  ∃ parts : List Piece, piecesPass (g.col a w i) g.H g.scale g.cap mass
    ((g.third:ℤ)*65536) 0 parts=true

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def allRows (P : ℕ→ℕ→Prop) : ℕ → List ℕ → Prop
  | _, [] => True
  | j, m::ms => P j m ∧ allRows P (j+1) ms

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Block (g : Grid) (a w start stop mass : ℕ) : Prop :=
  ∃ ms : List ℕ, start+ms.length=stop ∧ ms.sum=mass ∧ allRows (RowBound g a w) start ms

/- The geometric column is computed once per angular cell. Its equality
to the supplied integer column and all the tests on it are kernel-checked. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem single (g : Grid) (a w i mass : ℕ) (c : CubicHeightColumn)
    (eqCol : g.col a w i=c) (parts : List Piece)
    (ok : piecesPass c g.H g.scale g.cap mass ((g.third:ℤ)*65536) 0 parts=true) :
    Block g a w i (i+1) mass := by
  refine ⟨[mass],rfl,by simp,⟨⟨parts,?_⟩,trivial⟩⟩
  rwa [eqCol]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem append_rows (P : ℕ→ℕ→Prop) (xs ys : List ℕ) (i : ℕ)
    (hx : allRows P i xs) (hy : allRows P (i+xs.length) ys) :
    allRows P i (xs++ys) := by
  induction xs generalizing i with
  | nil => simpa using hy
  | cons x xs ih =>
    refine ⟨hx.1, ih (i+1) hx.2 ?_⟩
    rwa [show i+1+xs.length=i+(x::xs).length by simp; omega]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem join {g : Grid} {a w i j k u v : ℕ} (left : Block g a w i j u)
    (right : Block g a w j k v) : Block g a w i k (u+v) := by
  obtain ⟨xs,l,s,hx⟩ := left
  obtain ⟨ys,r,t,hy⟩ := right
  exact ⟨xs++ys,by rw [List.length_append]; omega,by simp [s,t],
    append_rows _ _ _ _ hx (l.symm ▸ hy)⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem rows_at (P : ℕ→ℕ→Prop) (ms : List ℕ) (j i : ℕ)
    (hi : i < ms.length) (proof : allRows P j ms) : P (j+i) (ms[i]?.getD 0) := by
  induction ms generalizing j i with
  | nil => simp at hi
  | cons m ms ih =>
    cases i with
    | zero => simpa using proof.1
    | succ i =>
      have tail := ih (j+1) i (by simpa using hi) proof.2
      rwa [show j+1+i=j+(i+1) by omega] at tail

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem mass_sum (ms : List ℕ) : (∑ i∈range ms.length, ms[i]?.getD 0)=ms.sum := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    rw [List.length_cons,sum_range_succ']
    simpa [add_comm] using congrArg (fun t:ℕ => t+m) ih

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem RowBound.witness {g : Grid} {a w i mass : ℕ}
    (hN : 0 < g.N) (hH : 0 < g.H) (prod : g.H*g.scale=20000*65536)
    (heven : 2*(g.N/2)=g.N) (hend : a+w ≤ 2*g.N) (row : RowBound g a w i mass)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6) (hc : IsCentered p)
    (φ θ : ℝ) (top : p.coeff 4=(‖p.coeff 4‖:ℂ)*exp ((φ:ℂ)*I))
    (hf : g.fourth.Contains (1000*‖p.coeff 4‖)) (hg : 1000*‖p.coeff 3‖ ≤ g.third)
    (ang : θ∈angleCell g.N i 1) (phase : φ∈angleCell g.N a w) :
    HeightWitness p θ g.H g.cap mass := by
  let v := exp (((3*θ:ℝ):ℂ)*I)
  let r := (p.coeff 3*v).im/20
  have unit : ‖v‖=1 := norm_exp_ofReal_mul_I _
  have proj := abs_im_le_norm (p.coeff 3*v)
  rw [norm_mul,unit,mul_one] at proj
  have scaled : 20000*|r|  ≤  (g.third:ℝ) := by
    rw [show |r|=|(p.coeff 3*v).im|/20 by simp [r,abs_div]]
    linarith only [proj,hg]
  have limited : |r| ≤ (g.third:ℝ) := by linarith only [scaled,abs_nonneg r]
  obtain ⟨parts,ok⟩ := row
  let c := g.col a w i
  have denom : c.den=20000*65536 := rfl
  have hD : 0 < c.den := by rw [denom]; decide
  have upper : (c.den:ℝ)*|r| ≤ (((g.third:ℤ)*65536:ℤ):ℝ) := by
    rw [denom]
    push_cast
    linarith only [scaled]
  obtain ⟨l,s,rangeR,passed⟩ := locate_piece c g.H g.scale g.cap mass 0
    ((g.third:ℤ)*65536) parts ((c.den:ℝ)*|r|) (by simp only [Int.cast_zero]; positivity) upper ok
  have enc := SexticWindows.column_encloses g.N i a w hN heven hend g.fourth
    g.third ‖p.coeff 4‖ r θ φ hf limited ang phase
  refine s.witness c g.H g.scale g.cap mass hH hD (prod.trans denom.symm) l
    p hp (by omega) hc θ (exp (((6*θ:ℝ):ℂ)*I))
    (((‖p.coeff 4‖/5:ℝ):ℂ)*exp (((4*θ+φ:ℝ):ℂ)*I)) r
    (norm_exp_ofReal_mul_I _) (fun h => ?_) ?_ passed
  · exact sextic_slice_in_phase_coordinates p hd φ θ h top
  · exact ⟨enc.y,enc.x,enc.j,enc.s,enc.k,rangeR⟩


end EHP.Certificates.SexticBands


namespace EHP.Certificates.SexticBands
open EHP.Certificates.QuinticPaired Polynomial Set Finset
open scoped ENNReal
noncomputable section
theorem witness_counts {p : ℂ[X]} {θ : ℝ} {H cap mass : ℕ}
    (hH : 0 < H) (witness : HeightWitness p θ H cap mass) :
    ∃ c : ℕ → ℕ, mass ≤ ∑ j ∈ range cap, c j ∧
      ∀ (j : ℕ), j < cap → ∀ h ∈ Ioo ((j:ℝ)*(1/H)) (((j+1:ℕ):ℝ)*(1/H)),
      (c j:ℝ≥0∞) ≤ missingSlicePair p θ h + missingSlicePair p θ (-h) := by
  obtain ⟨two,one,ord₂,ord₁,units,both,either⟩ := witness
  let c (j : ℕ) := (if j ∈ HeightBands.cells two then 1 else 0 : ℕ) +
    (if j ∈ HeightBands.cells one then 1 else 0 : ℕ)
  refine ⟨c,?_,?_⟩
  · simpa only [c,sum_add_distrib,HeightBands.sum_hits cap two ord₂,HeightBands.sum_hits cap one ord₁] using units
  · intro j hj h hh
    have bpos : 0 ≤ (1/(H:ℝ)) := by positivity
    have inside (w : Band) (l : w.lo ≤ j) (r : j < w.hi) :
        h ∈ Ioo ((w.lo:ℝ)*(1/H)) ((w.hi:ℝ)*(1/H)) :=
      ⟨(mul_le_mul_of_nonneg_right (by exact_mod_cast l) bpos).trans_lt hh.1,
       hh.2.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt r) bpos)⟩
    have cert : HeightPairCertificate p θ h (decide (j ∈ HeightBands.cells two))
        (decide (j ∈ HeightBands.cells one)) := by
      constructor
      · intro yes
        obtain ⟨w,hw,l,r⟩ := HeightBands.mem_cells (of_decide_eq_true yes)
        exact both w hw h (inside w l r)
      · intro yes
        obtain ⟨w,hw,l,r⟩ := HeightBands.mem_cells (of_decide_eq_true yes)
        exact either w hw h (inside w l r)
    have counted := cert.count_le
    by_cases b₂ : j ∈ HeightBands.cells two <;> by_cases b₁ : j ∈ HeightBands.cells one <;>
      simpa [c,b₂,b₁] using counted
end
end EHP.Certificates.SexticBands

namespace EHP.Certificates.SexticBands.ThreeQuarters
open Polynomial Complex Set Finset EHP.Certificates
open scoped ENNReal
def grid : Grid := ⟨512,256,5120000,128,⟨750,750⟩,1073⟩

open EHP.Certificates.QuinticPaired

/- Each mark uses 42 bits: 7 for the lower height, 7 for the upper
height minus one, 1 for the choice of test, 27 for the tangent point.
All decoding is followed by the same kernel-checked inequalities. -/
def takeMarks : ℕ → ℕ → List Mark
  | 0, _ => []
  | n+1, d =>
    ⟨⟨d%128, ((d >>> 7)%128)+1⟩, decide ((d >>> 14)%2 = 1),
      ((d >>> 15)%134217728 : ℕ)⟩ :: takeMarks n (d >>> 42)

def segment (stop b o data : ℕ) : Piece :=
  ⟨stop, takeMarks b data, takeMarks o (data >>> (42*b))⟩

def goodRows (a : ℕ) : ℕ → List (ℕ × List Piece) → Bool
  | _, [] => true
  | i, (n, ps) :: tail =>
    piecesPass (grid.col a 10 i) grid.H grid.scale grid.cap n
      ((grid.third:ℤ)*65536) 0 ps && goodRows a (i+1) tail

theorem intervalBlock (a i : ℕ) (rows : List (ℕ × List Piece))
    (h : goodRows a i rows = true) :
    Block grid a 10 i (i + rows.length) (rows.map Prod.fst).sum := by
  refine ⟨rows.map Prod.fst, by rw [List.length_map], rfl, ?_⟩
  induction rows generalizing i with
  | nil => exact trivial
  | cons p tail ih =>
    rcases p with ⟨n, ps⟩
    simp only [goodRows, Bool.and_eq_true] at h
    exact ⟨⟨ps, h.1⟩, ih (i+1) h.2⟩

def b0_000 : List (ℕ × List Piece) := [
  (105,[segment 26606610 12 1 0x308532bf8248508cafe0920c132bf8248100cafe091fbf32bf8247cf8cafe091ebd32bf82478f0cafe091dbb32bf82474e8cafe091cb932bf82470e0cafe091bb7, segment 27432861 0 2 0xd9880000003084, segment 70320128 0 2 0xd9880000003084]),
  (109,[segment 25335782 10 2 0xc21c00000040003052fcc8d18c14bf322c53052fcc8910c14bf321413052fcc80fcc14bf31f3d3052fcc78ecc14bf31d393052fcc70dcc14bf31b35, segment 27245733 0 3 0x36620000000c2400000000780, segment 70320128 0 3 0x36620000000c2440000000800]),
  (116,[segment 25284818 15 2 0x308800000010400c0e86922c5303a1a48910c0e86921c3303a1a48508c0e86920c0303a1a47ef8c0e8691ebc303a1a476e8c0e8691cb8303a1a46ed8c0e8691ab5303a1a468d0c0e86919b3303a1a464c80000004100, segment 70320128 1 3 0xd98c000000311a000000032000000004300]),
  (118,[segment 24947743 15 2 0x308a00000010800be560fa3462f9583e8b14be560fa2442f9583e870cbe560fa1422f9583e8300be560f9fbe2f9583e7af0be560f9dba2f9583e72e0be560f9bb62f9583e6ad4be560f9a342f9583e66cc0000004200, segment 26768355 1 3 0xd98c0000003121000000040000000004400, segment 70320128 1 3 0xd98c0000003124000000046000000004480]),
  (121,[segment 25146630 16 5 0x308b00000011428000000448800000010e1800000042802ff6a0c8910bfda8321c32ff6a0c8508bfda8320c12ff6a0c8100bfda831fbf2ff6a0c7cf8bfda831ebc2ff6a0c76e8bfda831cb92ff6a0c70e0bfda831bb72ff6a0c6cd8bfda831ab52ff6a0c68d00000004280, segment 26489818 1 3 0xd98c000000312700000004c000000004580, segment 70320128 1 3 0xd98c0000003129000000050000000004580]),
  (122,[segment 25019322 17 4 0x308d0000001182c000000450800000010e00bee1dd22442fb8774870cbee1dd21422fb87748304bee1dd20402fb87747efcbee1dd1f3e2fb87747af4bee1dd1e3c2fb877476ecbee1dd1d3a2fb877472e4bee1dd1c382fb87746edcbee1dd1b362fb87746ad40000004380, segment 70320128 1 3 0xd78c000000312b000000054000000004680]),
  (123,[segment 24615162 16 3 0x308e00000011a2800000044802ef31f48910bbcc7d21c32ef31f48508bbcc7d20c12ef31f48100bbcc7d1fbf2ef31f47cf8bbcc7d1ebd2ef31f478f0bbcc7d1dbb2ef31f474e8bbcc7d1cb92ef31f470e0bbcc7d1bb72ef31f46cd80000004480, segment 25843889 1 3 0xd78c000000312e00000005a000000004700, segment 70320128 1 3 0xd78c000000313000000005e000000004780]),
  (125,[segment 24142065 15 3 0xc040000000478b00000011400b83078a2c52e0c1e28910b83078a1c32e0c1e28508b83078a0c12e0c1e28100b830789fbe2e0c1e27af0b830789dba2e0c1e272e4b830789c382e0c1e26edcb830789b362e0c1e26ad40000004500, segment 25496060 1 3 0xd78c000000312f00000005c000000004800, segment 70320128 1 3 0xd78c0000003132000000062000000004800])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_000 : Block grid 0 10 0 8 939 :=
  intervalBlock 0 0 b0_000 (by decide +kernel)

def b0_008 : List (ℕ × List Piece) := [
  (126,[segment 23815859 14 3 0x30130000001243400000046002d6cd668b14b5b359a2442d6cd66870cb5b359a1422d6cd668304b5b359a03f2d6cd667cf4b5b3599e3b2d6cd6674e8b5b3599cb92d6cd6670e0b5b3599bb72d6cd666cd80000004600, segment 70320128 1 3 0xd58c0000003131000000060000000004900]),
  (127,[segment 23473916 14 3 0x301600000012a3c00000047002cc5df88b14b3177e22442cc5df8870cb3177e21422cc5df88304b3177e20402cc5df87efcb3177e1f3d2cc5df878ecb3177e1d3a2cc5df872e4b3177e1c382cc5df86edc0000004700, segment 24736338 1 3 0xd58c0000003133000000064000000004980, segment 70320128 1 3 0xd58c0000003135000000068000000004a00]),
  (129,[segment 23024913 15 3 0xbe600000004b9000000011e00afaa88a2c52beaa228910afaa88a1c32beaa228508afaa88a0c12beaa2280fcafaa889f3d2beaa2278ecafaa889d3a2beaa2272e4afaa889c382beaa226edcafaa889b362beaa226ad40000004780, segment 70320128 1 3 0xd58c0000003134000000066000000004a80]),
  (129,[segment 22494364 12 2 0xbe4800000048802ae79388b14ab9e4e22442ae7938870cab9e4e21422ae79388300ab9e4e1fbe2ae79387af0ab9e4e1dba2ae793872e4ab9e4e1c382ae79386edc0000004880, segment 23923952 1 3 0xd38800000030b4000000066000000004b00, segment 70320128 1 3 0xd58c000000313700000006c000000004b80]),
  (130,[segment 22339651 15 2 0x2f9400000012600aa7021a2c52a9c0868910aa7021a1c32a9c0868508aa7021a0c12a9c0868100aa70219fbf2a9c0867cf8aa70219ebd2a9c08678f0aa70219dbb2a9c08674e8aa70219cb92a9c08670e00000004980, segment 23488928 1 3 0xd38800000030b5000000068000000004b80, segment 70320128 1 3 0xd38c000000313800000006e000000004c00]),
  (131,[segment 21656331 12 2 0xbc540000004a00294e6168b14a53985a244294e616870ca53985a142294e6168300a539859fbe294e6167af0a539859dba294e61672e4a539859c38294e6166edc0000004a00, segment 23030835 1 3 0xd18800000030b5000000068000000004c80, segment 70320128 1 3 0xd38800000030b800000006e000000004c80]),
  (132,[segment 21489235 15 2 0x2f1700000012c00a3f329a2c528fcca68910a3f329a1c328fcca68508a3f329a0c128fcca68100a3f3299fbf28fcca67cf8a3f3299ebd28fcca678f0a3f3299dbb28fcca674e8a3f3299cb928fcca670e00000004b00, segment 22549851 1 3 0xd18800000030b600000006a000000004d00, segment 70320128 1 3 0xd18800000030b800000006e000000004d00]),
  (132,[segment 21022772 15 2 0x2e9800000012e00a0641a22c528190688910a0641a21c328190688508a0641a20c128190688100a0641a1fbf28190687cf8a0641a1ebd281906878f0a0641a1dbb281906874e8a0641a1cb9281906870e00000004b80, segment 70320128 1 3 0xcf84000000303600000006a000000004d80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_008 : Block grid 0 10 8 16 1036 :=
  intervalBlock 0 8 b0_008 (by decide +kernel)

def b0_016 : List (ℕ × List Piece) := [
  (133,[segment 20666566 14 2 0xba680000004c80276b18c89109dac6321c3276b18c85089dac6320c1276b18c81009dac631fbf276b18c7cf89dac631ebd276b18c78f09dac631dbb276b18c74e89dac631cb9276b18c70e00000004c80, segment 70320128 1 3 0xcf84000000303700000006c000000004e00]),
  (133,[segment 20028350 14 2 0xb86c0000004d00263377c8b1498cddf2244263377c870c98cddf2142263377c830498cddf2040263377c7efc98cddf1f3e263377c7af498cddf1e3c263377c76ec98cddf1d3a263377c72e40000004d00, segment 20997300 1 3 0xcd800000002fb600000006a000000004e80, segment 70320128 1 3 0xcd840000003039000000070000000004e80]),
  (133,[segment 19637063 12 2 0xb8740000004e00257468e891095d1a3a1c3257468e850895d1a3a0c1257468e810095d1a39fbf257468e7cf895d1a39ebd257468e78f095d1a39dbb257468e74e80000004e00, segment 70320128 1 3 0xcb800000002fb700000006c000000004f00]),
  (132,[segment 19018730 11 2 0x2d9e00000013a009119f522c524467d489109119f521c324467d485089119f520c124467d481009119f51fbf24467d47cf89119f51ebd24467d478f00000004e80, segment 19862273 1 3 0xc97c0000002f3600000006a000000004f00, segment 70320128 1 3 0xcb800000002fb800000006e000000004f80]),
  (133,[segment 18772017 10 2 0xb6800000004f8023ce062870c8f3818a14223ce06283048f3818a04023ce0627efc8f38189f3e23ce0627af48f38189e3c23ce06276ec0000004f80, segment 70320128 1 3 0xc97c0000002f3700000006c000000004f80]),
  (133,[segment 18617866 10 2 0xb48400000050002382c1481008e0b051fbf2382c147cf80000005ab5000000168d000000059b3000000164c800000058b1000000160c00000005000, segment 70320128 1 3 0xc7780000002eb800000006e000000005000]),
  (134,[segment 18614152 10 2 0xb488000000508000000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc0000005080, segment 70320128 1 3 0xc7780000002eb9000000070000000005080]),
  (135,[segment 18832055 10 2 0xb290000000518000000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc0000005180, segment 70320128 1 3 0xc5780000002eba000000072000000005180])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_016 : Block grid 0 10 16 24 1066 :=
  intervalBlock 0 16 b0_016 (by decide +kernel)

def b0_024 : List (ℕ × List Piece) := [
  (135,[segment 18851750 10 2 0xb0940000005200000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c00000005200, segment 70320128 1 3 0xc3740000002e3b000000074000000005200]),
  (136,[segment 18914333 11 2 0x2ba600000014a000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc0000005280, segment 70320128 1 3 0xc3740000002e3c000000076000000005280]),
  (136,[segment 19094577 10 2 0xae9c0000005300000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c00000005300, segment 70320128 1 3 0xc1740000002e3d000000078000000005300]),
  (133,[segment 18964123 6 2 0xaca40000005400000000172e40000005c3800000016edc0000005b3600000016ad40000005400, segment 19527211 1 2 0x2dbe00000007a000000005400, segment 70320128 1 2 0x2dbf00000007c000000005400]),
  (138,[segment 18997712 11 2 0x2aaa000000152000000005cb9000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c00000005480, segment 70320128 1 3 0xbf700000002dbf00000007c000000005480]),
  (138,[segment 18900527 11 2 0x2a2b000000154000000005cb9000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c00000005500, segment 70320128 1 3 0xbd6c0000002d4000000007e000000005500]),
  (138,[segment 18769375 11 2 0x29ac000000156000000005cb9000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c00000005580, segment 70320128 1 3 0xbb6c0000002d4000000007e000000005580]),
  (139,[segment 18875466 11 2 0x29ad000000158000000005cb9000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c00000005600, segment 70320128 1 3 0xbb680000002cc1000000080000000005600])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_024 : Block grid 0 10 24 32 1093 :=
  intervalBlock 0 24 b0_024 (by decide +kernel)

def b0_032 : List (ℕ × List Piece) := [
  (139,[segment 18708940 11 2 0x292e00000015a000000005cb9000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c00000005680, segment 70320128 1 3 0xb9680000002cc2000000082000000005680]),
  (139,[segment 18510658 11 2 0x28af00000015c000000005cb9000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c00000005700, segment 70320128 1 3 0xb7640000002c42000000182000000005700]),
  (136,[segment 18274783 6 2 0xa0c00000005780000000174e80000005cb9000000170e00000005ab4000000166c80000005780, segment 19058978 1 2 0x2bc3000000184000000005780, segment 70320128 1 2 0x2c44000000086000000005780]),
  (136,[segment 17986026 5 2 0x27b1000000060000000005c3700000016cd40000005a33000000164c40000005780, segment 18908717 1 3 0xb35c0000002b44000000186000000005780, segment 70320128 1 2 0x2bc4000000186000000005780]),
  (136,[segment 18002439 6 2 0x9cc80000001880000000174e80000005cb900000016ed80000005ab4000000166c80000005800, segment 70320128 1 2 0x2b44000000186000000005800]),
  (136,[segment 17462512 5 2 0x26b3000000064000000005dbb000000170dc0000005b35000000168c80000005880, segment 70320128 1 2 0x2ac5000000188000000005880]),
  (135,[segment 17571274 5 3 0x19b340000002634000000066000000005d3a00000016ed80000005ab4000000166c80000005880, segment 70320128 1 2 0x2a45000000188000000005880]),
  (135,[segment 16520470 3 3 0x1992c0000002535000000068000000005cb700000016ccc0000005900, segment 18131880 1 2 0x29c5000000188000000005900, segment 70320128 1 2 0x2a4600000018a000000005900])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_032 : Block grid 0 10 32 40 1092 :=
  intervalBlock 0 32 b0_032 (by decide +kernel)

def b0_040 : List (ℕ × List Piece) := [
  (136,[segment 15684559 3 3 0x1972800000024b600000006a000000005db9000000170d00000005980, segment 17898916 1 3 0x1a94c0000002945000000188000000005980, segment 70320128 1 2 0x29c700000018c000000005980]),
  (134,[segment 15862161 3 3 0x19524000000243700000006c000000005d39000000170d00000005980, segment 17650277 1 2 0x68c600000018a000000005980, segment 70320128 1 2 0x694700000018c000000005980]),
  (135,[segment 14881050 3 3 0x1952000000023b700000006c000000005dba000000172d40000005a00, segment 17370427 1 3 0x1a5440000006845000000188000000005a00, segment 70320128 1 2 0x68c700000018c000000005a00]),
  (134,[segment 14290713 3 3 0x1931c000000633800000006e000000005dba000000172d40000005a00, segment 16979880 1 3 0x1a34400000067c5000000188000000005a00, segment 70320128 1 2 0x684700000018c000000005a00]),
  (133,[segment 13642618 3 3 0x1911800000062b9000000070000000005dba000000172d40000005a00, segment 16556803 1 3 0x19f3c0000006745000000188000000005a00, segment 70320128 1 2 0x67c700000018c000000005a00]),
  (132,[segment 13666991 3 3 0x18f140000006239000000070000000005dba000000172d40000005a00, segment 16139093 1 3 0x19d3800000066c5000000188000000005a00, segment 70320128 1 2 0x674700000018c000000005a00]),
  (132,[segment 12205143 3 3 0x18d14000000623a000000072000000005e3b000000174d80000005a80, segment 15684978 1 3 0x19b3000000065c4000000186000000005a80, segment 70320128 1 2 0x66c700000018c000000005a80]),
  (130,[segment 12235158 3 3 0x18b1000000061ba000000072000000005dba000000172d80000005a80, segment 15228707 1 2 0x65c4000000186000000005a80, segment 70320128 1 2 0x664600000018a000000005a80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_040 : Block grid 0 10 40 48 1066 :=
  intervalBlock 0 40 b0_040 (by decide +kernel)

def b0_048 : List (ℕ × List Piece) := [
  (128,[segment 11432795 3 2 0x61bb000000074000000005dba000000172d80000005a80, segment 14487422 1 2 0x64c4000000186000000005a80, segment 70320128 1 2 0x65c600000018a000000005a80]),
  (127,[segment 11442826 2 4 0x1891000000061c3000000184ec0000001d00000000172d80000005a80, segment 14262060 1 2 0x6443000000184000000005a80, segment 70320128 1 2 0x6545000000188000000005a80]),
  (126,[segment 10569246 2 4 0x1870c0000006142000000182ec0000001d00000000172d80000005a80, segment 13740079 1 2 0x63c3000000184000000005a80, segment 70320128 1 2 0x6445000000188000000005a80]),
  (125,[segment 9611539 2 4 0x1850800000060c1000000180e80000001c80000000172d80000005a80, segment 12723893 1 2 0x6342000000182000000005a80, segment 70320128 1 2 0x63c4000000186000000005a80]),
  (121,[segment 9597144 2 2 0x17ee40000001c00000000170d40000005a00, segment 12578736 1 2 0x6241000000180000000005a00, segment 12935467 1 2 0x6343000000184000000005a00, segment 70320128 1 1 0x186000000005a00]),
  (120,[segment 8527306 2 2 0x17cdc0000001b00000000170d40000005a00, segment 12380760 1 2 0x61c000000017e000000005a00, segment 70320128 1 1 0x184000000005a00]),
  (118,[segment 7328762 2 2 0x178d80000001a80000000170d40000005a00, segment 11168480 1 2 0x60bf00000017c000000005a00, segment 70320128 1 1 0x180000000005a00]),
  (118,[segment 7265799 2 3 0x5ebc000000176d40000005a0000000016ed40000005a00, segment 11043415 1 2 0x603e00000017a000000005a00, segment 70320128 1 1 0x180000000005a00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_048 : Block grid 0 10 48 56 983 :=
  intervalBlock 0 48 b0_048 (by decide +kernel)

def b0_056 : List (ℕ × List Piece) := [
  (116,[segment 7181770 2 3 0x5e3b000000174d0000000598000000016cd00000005980, segment 10883462 1 2 0x5fbd000000178000000005980, segment 70320128 1 1 0x17e000000005980]),
  (115,[segment 7077008 2 3 0x5dba000000172d0000000598000000016cd00000005980, segment 10092920 1 2 0x5f3d000000178000000005980, segment 70320128 1 1 0x17c000000005980]),
  (113,[segment 6950624 2 3 0x5d39000000170cc000000590000000016acc0000005900, segment 9940379 1 2 0x5ebc000000176000000005900, segment 70320128 1 1 0x17a000000005900]),
  (111,[segment 5429129 2 3 0x5cb900000016ecc000000590000000016acc0000005900, segment 8001760 1 2 0x5dba000000172000000005900, segment 9008396 1 1 0x176000000005900, segment 70320128 1 1 0x178000000005900]),
  (109,[segment 5217187 2 3 0x5bb700000016cc80000005880000000168c80000005880, segment 8856356 1 2 0x5d39000000170000000005880, segment 70320128 1 1 0x176000000005880]),
  (106,[segment 4968273 2 2 0x16ac40000005800000000166c40000005800, segment 7678951 1 2 0x5c3800000016e000000005800, segment 8687227 1 1 0x172000000005800, segment 70320128 1 1 0x172000000005800]),
  (104,[segment 6191518 2 3 0x5ab5000000168c00000005780000000162c00000005780, segment 70320128 1 1 0x16e000000005780]),
  (102,[segment 4302496 2 2 0x166c00000005780000000162c00000005780, segment 5895728 1 2 0x5ab5000000168000000005780, segment 7253252 1 1 0x16a000000005780, segment 70320128 1 1 0x16c000000005780])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_056 : Block grid 0 10 56 64 876 :=
  intervalBlock 0 56 b0_056 (by decide +kernel)

def b0_064 : List (ℕ × List Piece) := [
  (99,[segment 3854308 2 2 0x162bc0000005700000000160bc0000005700, segment 6985885 1 1 0x166000000005700, segment 70320128 1 1 0x16a000000005700]),
  (97,[segment 3321588 2 2 0x160b8000000568000000015eb80000005680, segment 5132432 1 2 0x5932000000162000000005680, segment 6678018 1 1 0x166000000005680, segment 70320128 1 1 0x168000000005680]),
  (95,[segment 4633338 2 3 0x583000000015eb4000000560000000015cb80000005600, segment 6310803 1 1 0x162000000005600, segment 70320128 1 1 0x164000000005600]),
  (91,[segment 4021881 2 2 0x15aac0000005500000000158ac0000005500, segment 7341746 1 1 0x15e000000005500, segment 70320128 1 1 0x162000000005500]),
  (89,[segment 3256918 2 2 0x158a80000005480000000156a80000005480, segment 5296100 1 2 0x572e00000015a000000005480, segment 6975831 1 1 0x15e000000005480, segment 70320128 1 1 0x160000000005480]),
  (85,[segment 2284046 1 2 0x55a9000000150000000005400, segment 4564924 1 1 0x156000000005400, segment 6482771 1 1 0x15a000000005400, segment 70320128 1 1 0x15c000000005400]),
  (83,[segment 3601609 1 3 0x154a800000054a800000014e000000005380, segment 5804159 1 1 0x154000000005380, segment 70320128 1 1 0x158000000005380]),
  (79,[segment 2314679 1 2 0x542600000014a000000005280, segment 4860185 1 1 0x150000000005280, segment 6958997 1 1 0x154000000005280, segment 70320128 1 1 0x156000000005280])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_064 : Block grid 0 10 64 72 718 :=
  intervalBlock 0 64 b0_064 (by decide +kernel)

def b0_072 : List (ℕ × List Piece) := [
  (78,[segment 6051398 2 3 0x53a700000014c94000000520000000014a940000005200, segment 70320128 1 1 0x150000000005200]),
  (74,[segment 4675931 2 3 0x52a50000001488c0000005100000000148900000005100, segment 7162611 1 1 0x14c000000005100, segment 70320128 1 1 0x14e000000005100]),
  (69,[segment 2628187 1 2 0x51a1000000140000000005000, segment 5726473 1 1 0x146000000005000, segment 8181564 1 1 0x14a000000005000, segment 70320128 1 1 0x14c000000005000]),
  (66,[segment 3422599 1 2 0x50a000000013e000000004f80, segment 6655753 1 1 0x142000000004f80, segment 70320128 1 1 0x146000000004f80]),
  (63,[segment 3967566 2 2 0x13e780000004e8000000013e7c0000004e80, segment 7419824 1 1 0x140000000004e80, segment 70320128 1 1 0x142000000004e80]),
  (58,[segment 4116000 1 2 0x4e9c000000136000000004d80, segment 7925032 1 1 0x13a000000004d80, segment 70320128 1 1 0x13e000000004d80]),
  (55,[segment 7980802 2 2 0x136680000004c80000000134680000004c80, segment 70320128 1 1 0x138000000004c80]),
  (49,[segment 7170084 1 3 0x132640000004c1700000012c000000004b00, segment 11176839 1 1 0x132000000004b00, segment 70320128 1 1 0x134000000004b00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_072 : Block grid 0 10 72 80 512 :=
  intervalBlock 0 72 b0_072 (by decide +kernel)

def b0_080 : List (ℕ × List Piece) := [
  (44,[segment 4520736 1 2 0x4b15000000128000000004a00, segment 9956563 1 1 0x12c000000004a00, segment 70320128 1 1 0x12e000000004a00]),
  (38,[segment 5552445 1 2 0x4992000000122000000004880, segment 11490355 1 1 0x126000000004880, segment 70320128 1 1 0x128000000004880]),
  (32,[segment 10352167 1 3 0x12040000000478f00000011c000000004700, segment 70320128 1 1 0x120000000004700]),
  (23,[segment 8923892 1 2 0x458b000000114000000004500, segment 70320128 1 1 0x116000000004500]),
  (11,[segment 70320128 1 2 0x4285000000108000000004200]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_080 : Block grid 0 10 80 88 148 :=
  intervalBlock 0 80 b0_080 (by decide +kernel)

def b0_088 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (11,[segment 279368 2 1 0x1aad008869064c80221a418b1, segment 70320128 0 1 0x1b2c]),
  (19,[segment 761265 1 1 0x70a405ced899b1, segment 894859 0 1 0x1ca7, segment 70320128 0 1 0x1ca6]),
  (25,[segment 1297059 2 1 0x1d27027954668cc09e5519930, segment 1501561 0 1 0x1da3, segment 70320128 0 1 0x1da3]),
  (31,[segment 1813343 2 1 0x1e2403756be68c80dd5af98af, segment 2087312 0 2 0x7ef80000001ea0, segment 70320128 0 1 0x1e9f]),
  (37,[segment 2311024 3 1 0x7a8811a1b81a3104686e060b811a1b816ac, segment 2674292 0 2 0x82fc0000001f1d, segment 70320128 0 2 0x82fc0000001f1c]),
  (38,[segment 2788010 2 1 0x1f20055155466c015455517ad, segment 3246507 0 2 0x85000000001f9b, segment 3255521 0 1 0x1f9a, segment 70320128 0 1 0x1f9a])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_088 : Block grid 0 10 88 96 161 :=
  intervalBlock 0 88 b0_088 (by decide +kernel)

def b0_096 : List (ℕ × List Piece) := [
  (46,[segment 3293973 4 1 0x1f9e064862a6cd019218a99b0064862a5eb419218a962b, segment 3816940 1 2 0x2241000000080601d1ef61830, segment 70320128 0 2 0x89040000002017]),
  (48,[segment 3832732 5 1 0x80741d3dce1b36074f7386ad01d3dce19b0074f7385eb41d3dce162b, segment 4389515 0 2 0x8b080000002096, segment 70320128 0 2 0x8d080000002095]),
  (51,[segment 4363076 4 1 0x209b08526886acc2149a2192f08526885cb02149a215aa, segment 4946565 0 2 0x8d0c0000002114, segment 70320128 0 2 0x8f0c0000002113]),
  (54,[segment 4885674 5 1 0x84642546551b36095195468c825465518af09519545cb025465515aa, segment 5491427 0 2 0x8f0c0000002112, segment 70320128 0 2 0x910c0000002111]),
  (57,[segment 5160914 4 1 0x211809d7fa46ed4275fe91a3109d7fa460b4275fe9162a, segment 6034829 0 2 0x91100000002190, segment 70320128 0 2 0x9310000000218f]),
  (60,[segment 5691541 5 1 0x865c2b6c4a9b350adb12a68c42b6c4a982d0adb12a58a82b6c4a94a8, segment 6583968 0 2 0x9314000000220e, segment 70320128 0 2 0x9314000000220d]),
  (63,[segment 6151879 5 1 0x86542eef639b340bbbd8e66c02eef6397ac0bbbd8e56a42eef639427, segment 7114871 0 3 0x254a00000009314000000220c, segment 70320128 0 2 0x9514000000220b]),
  (65,[segment 6637012 5 1 0x885032a2ea1b340ca8ba866c032a2ea17ac0ca8ba856a432a2ea1427, segment 7638408 0 3 0x25cb00000009518000000228b, segment 70320128 0 2 0x9718000000228a])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_096 : Block grid 0 10 96 104 444 :=
  intervalBlock 0 96 b0_096 (by decide +kernel)

def b0_104 : List (ℕ × List Piece) := [
  (67,[segment 6985080 5 1 0x884c354abc1b340d52af066bc354abc172b0d52af054a0354abc13a6, segment 8155596 0 2 0x97180000002289, segment 70320128 0 2 0x97180000002288]),
  (69,[segment 7575046 5 1 0x8a4439cb031ab30e72c0c64bc39cb03172b0e72c0c54a039cb0313a6, segment 8671644 0 2 0x97180000002287, segment 70320128 0 2 0x99180000002286]),
  (71,[segment 8029807 6 1 0x22900f50cde6edc3d43379ab30f50cde64bc3d4337972b0f50cde54a03d433793a6, segment 9183931 0 2 0x991c0000002306, segment 70320128 0 2 0x9b1c0000002305]),
  (74,[segment 8409396 6 1 0x228f100a2686ed840289a1ab2100a26862b840289a16aa100a268529c40289a1325, segment 9689739 0 3 0x26cd0000000991c0000002304, segment 70320128 0 2 0x9b1c0000002303]),
  (75,[segment 8907470 6 1 0x230e10fd59c6cd443f5671a3110fd59c60b443f567162a10fd59c529c43f5671325, segment 10183091 0 2 0x9b1c0000002303, segment 70320128 0 2 0x9b1c0000002302]),
  (76,[segment 9230582 6 1 0x230d119b1ec6ed8466c7b1ab3119b1ec64bc466c7b172b119b1ec54a0466c7b13a6, segment 10665677 0 2 0x9b1c0000002302, segment 70320128 0 2 0x9d1c0000002300]),
  (78,[segment 9749174 7 1 0x8c304a615b1bb7129856c6cd44a615b1a32129856c62b84a615b16aa129856c529c4a615b1325, segment 11154448 0 2 0x9b200000002380, segment 70320128 0 2 0x9d200000002380]),
  (79,[segment 10003911 6 1 0x230b1314b8e6cd44c52e39a311314b8e60b44c52e396291314b8e50984c52e392a4, segment 11637830 0 2 0x9d200000002380, segment 70320128 0 2 0x9d200000002380])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_104 : Block grid 0 10 104 112 589 :=
  intervalBlock 0 104 b0_104 (by decide +kernel)

def b0_112 : List (ℕ × List Piece) := [
  (79,[segment 10230972 5 1 0x8c284e0e5e1bb613839786ac84e0e5e18ad138397858a44e0e5e1426, segment 12089522 0 2 0x9d200000002380, segment 70320128 0 2 0x9f200000002380]),
  (83,[segment 10941481 7 1 0x8e24537a149bb714de8526cd4537a149a3114de85260b4537a14962914de8525098537a1492a4, segment 12578474 1 2 0x274800000008e000000004180, segment 70320128 1 2 0x27c800000008e000000004200]),
  (84,[segment 11318498 7 1 0x8e20565a711b3515969c468c8565a7118ae15969c45aa8565a7114a715969c44c94565a711223, segment 13036311 1 2 0x274800000008e000000004200, segment 70320128 1 2 0x27c800000008e000000004280]),
  (86,[segment 11385806 6 1 0x238815b779c6ed456dde71a3015b779c5eac56dde7152715b779c4c9056dde711a2, segment 13484298 1 3 0x9f3c000000274800000008e000000004280, segment 70320128 1 2 0x27c9000000090000000004380]),
  (87,[segment 11847231 6 1 0x23871698c7e6ed45a631f9a301698c7e5eac5a631f95271698c7e4c905a631f91a2, segment 13931046 1 3 0x9f3c000000274800000008e000000004300, segment 70320128 1 2 0x27c9000000090000000004400]),
  (87,[segment 12378061 7 1 0x8e185e6fe69b35179bf9a68c45e6fe6982d179bf9a58a45e6fe69426179bf9a4a905e6fe691a2, segment 14368276 1 2 0x274800000008e000000004380, segment 70320128 1 2 0x27c9000000090000000004480]),
  (88,[segment 12764776 7 1 0x8e146163341b351858cd068c4616334182d1858cd058a4616334142600000014a9000000051a2, segment 14799189 1 2 0x274800000008e000000004400, segment 70320128 1 2 0x27c9000000090000000004500]),
  (90,[segment 12768698 7 1 0x8c14616add1b34185ab7466bc616add172a185ab745298616add12a300000014484000000501f, segment 15223918 1 3 0x9f3c000000274800000008e000000004480, segment 70320128 1 2 0x27c9000000090000000004600])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_112 : Block grid 0 10 112 120 684 :=
  intervalBlock 0 112 b0_112 (by decide +kernel)

def b0_120 : List (ℕ × List Piece) := [
  (90,[segment 13299414 7 1 0x8c1065776b1b34195ddac66c065776b17ab195ddac549c00000053240000001468800000050a0, segment 15642277 1 2 0x274800000008e000000004500, segment 70320128 1 2 0x27c9000000090000000004680]),
  (92,[segment 13575154 7 1 0x8c0c6791f91b3519e47e468c06791f917ab19e47e4549c000000532400000014684000000501f, segment 16055299 1 3 0x9f3c000000274800000008e000000004580, segment 70320128 1 2 0x27c800000008e000000004700]),
  (93,[segment 13832467 7 1 0x8c0c6988899b351a6222668c069888997ab1a62226549c000000532400000014684000000501e, segment 16462433 2 2 0x9d2000000023801f664c25ab40000004600, segment 70320128 1 2 0x27c800000008e000000004780]),
  (94,[segment 14287227 7 1 0x8c086d00bd9b351b402f668c46d00bd982c1b402f656a000000053a400000014684000000501e, segment 16945423 2 2 0x9d200000002380205221e56ac0000004680, segment 70320128 1 2 0x27c800000008e000000004800]),
  (93,[segment 14410699 6 1 0x22821b7c7966ac46df1e5982c000000156a000000053a4000000146800000004f9d, segment 17493454 1 2 0x26c800000008e000000004700, segment 70320128 1 2 0x27c800000008e000000004880]),
  (95,[segment 14912377 7 1 0x8a0471c5bc9b351c716f268c471c5bc982c000000156a000000053a4000000146800000004f9d, segment 18006571 1 3 0x9d3800000026c700000008c000000004780, segment 70320128 1 2 0x274800000008e000000004900]),
  (96,[segment 14969157 6 1 0x22811c8d28a6ac47234a2982c000000156a000000053a3000000144780000004e9b, segment 18501209 2 2 0x9b1c0000002300000000152a40000004800, segment 70320128 1 2 0x274800000008e000000004980]),
  (92,[segment 14485467 4 1 0x22011ba0fb66abc6e83ed97290000001508c000000511d, segment 18805700 1 2 0x264700000008c000000004800, segment 19067123 1 1 0x8c000000004a00, segment 19082360 1 1 0x8c000000004a00, segment 70320128 1 1 0x8c000000004a80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_120 : Block grid 0 10 120 128 745 :=
  intervalBlock 0 120 b0_120 (by decide +kernel)

def b0_128 : List (ℕ × List Piece) := [
  (96,[segment 14878949 5 1 0x88047184729a2f1c611ca5ca40000005423000000144740000004e19, segment 19366728 2 2 0x99180000002280000000152a40000004880, segment 70320128 1 2 0x26c700000008c000000004a80]),
  (98,[segment 17100263 8 1 0x2180000000160bc000000572c000000156a000000053a4000000146800000004f9d0000001386c0000004380, segment 19820428 2 2 0x99180000002280000000150a00000004980, segment 70320128 1 2 0x26c700000008c000000004b00]),
  (97,[segment 17872706 7 1 0x860000000056ac000000156a4000000542600000014a88000000509f00000013c740000004580, segment 20156720 1 2 0x25c600000008a000000004a00, segment 70320128 1 2 0x264600000008a000000004b80]),
  (98,[segment 18596699 8 1 0x210000000015ebc000000562b000000154a4000000542600000014a8c000000512000000013e780000004700, segment 20517661 1 2 0x25c5000000088000000004a80, segment 70320128 1 2 0x264600000008a000000004b80]),
  (98,[segment 19285865 8 1 0x210000000015ab400000055aa000000152a000000053a600000014a8c00000051210000001407c0000004800, segment 20844710 1 2 0x2545000000088000000004b00, segment 70320128 1 2 0x25c5000000088000000004c00]),
  (99,[segment 19607369 9 1 0x820000000056ad000000158b000000055290000001509c00000053250000001488c00000051210000001407c0000004900, segment 21093518 1 2 0x2544000000086000000004b80, segment 70320128 1 2 0x2545000000088000000004c00]),
  (98,[segment 20251443 9 1 0x8000000000562c000000156ac000000552a000000152a4000000542700000014c940000005223000000144840000004a00, segment 21413177 1 2 0x24c4000000086000000004b80, segment 70320128 1 2 0x24c4000000086000000004c80]),
  (98,[segment 20552296 8 1 0x1f80000000156ac000000552a000000152a4000000542700000014c940000005223000000144840000004b00, segment 21679233 1 2 0x2443000000084000000004c00, segment 70320128 1 2 0x24c3000000084000000004c80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_128 : Block grid 0 10 128 136 782 :=
  intervalBlock 0 128 b0_128 (by decide +kernel)

def b0_136 : List (ℕ × List Piece) := [
  (98,[segment 21144032 10 1 0x1f80000000154a800000054a9000000150a000000053a700000014c9800000052a50000001488c0000005122000000142840000004b80, segment 21960998 1 2 0x2443000000084000000004c00, segment 70320128 1 2 0x2443000000084000000004c80]),
  (97,[segment 21423748 10 1 0x1f00000000152a4000000542800000014e9c000000532600000014a9400000052240000001468c0000005122000000142840000004c00, segment 22208773 1 2 0x23c2000000082000000004c00, segment 70320128 1 2 0x23c2000000082000000004c80]),
  (98,[segment 21953937 10 1 0x1e80000000150a000000053a700000014c9800000052a50000001489000000051a30000001448800000050a1000000140800000004d00, segment 70320128 1 2 0x2341000000080000000004d00]),
  (98,[segment 22140229 10 1 0x1e00000000150a000000053a700000014c9800000052a50000001489000000051a30000001448800000050a1000000140800000004d80, segment 70320128 1 2 0x22c000000007e000000004d80]),
  (98,[segment 22240732 10 1 0x1d80000000150a000000053a700000014c9800000052a50000001489000000051a30000001448800000050a1000000140800000004e00, segment 70320128 1 2 0x224000000007e000000004e00]),
  (97,[segment 22608564 9 2 0x5dbb0000000740000000053a700000014c9800000052a50000001489000000051a30000001448800000050a1000000140800000004e00, segment 70320128 1 2 0x21bf00000007c000000004e00]),
  (97,[segment 22675235 9 2 0x5d3a0000000720000000053a700000014c9800000052a50000001489000000051a30000001448800000050a1000000140800000004e80, segment 70320128 1 2 0x213e00000007a000000004e80]),
  (96,[segment 22794722 8 2 0x172e40000001c0000000014c9800000052a50000001489000000051a30000001448800000050a1000000140800000004f00, segment 70320128 1 2 0x603d000000078000000004f00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_136 : Block grid 0 10 136 144 779 :=
  intervalBlock 0 136 b0_136 (by decide +kernel)

def b0_144 : List (ℕ × List Piece) := [
  (95,[segment 22955987 8 2 0x170e00000001b8000000014c9800000052a50000001489000000051a30000001448800000050a1000000140800000004f00, segment 70320128 1 2 0x5fbc000000076000000004f00]),
  (91,[segment 22605014 3 1 0x6c0000000051a2000000142800000004f80, segment 23730364 1 1 0x74000000004f80, segment 70320128 1 1 0x74000000004f80]),
  (94,[segment 22956018 8 2 0x16cd80000001a8000000014c9800000052a50000001489000000051a30000001448800000050a1000000140800000004f80, segment 70320128 1 2 0x1eba000000072000000004f80]),
  (93,[segment 22229667 5 2 0x5ab50000000680000000053a700000014c980000005223000000144840000005000, segment 70320128 1 2 0x5db800000006e000000005000]),
  (92,[segment 21899574 4 3 0x5a34000000166cc000000190000000014e9c00000052a4000000146840000005000, segment 24028292 1 2 0x1d3700000006c000000005000, segment 70320128 1 2 0x5d3800000006e000000005000]),
  (90,[segment 22238495 4 3 0x59b3000000164c8000000188000000014c980000005223000000144840000005000, segment 70320128 1 2 0x5c3600000006a000000005000]),
  (88,[segment 20811544 3 2 0x58b10000000600000000052a4000000146840000005000, segment 24144487 1 2 0x5b34000000066000000005000, segment 70320128 1 2 0x5bb5000000068000000005000]),
  (87,[segment 21092767 4 2 0x160bc000000170000000014c9800000052a5000000146840000005000, segment 70320128 1 2 0x5ab3000000064000000005000])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_144 : Block grid 0 10 144 152 730 :=
  intervalBlock 0 144 b0_144 (by decide +kernel)

def b0_152 : List (ℕ × List Piece) := [
  (86,[segment 20191923 3 2 0x57ae00000005a0000000052a4000000146840000005000, segment 24044057 1 3 0x168d000000059b1000000160000000005000, segment 70320128 1 2 0x5a32000000162000000005000]),
  (83,[segment 21545419 4 3 0x572e00000015ab000000015800000001489000000051a3000000142800000004f80, segment 70320128 1 2 0x593000000015e000000004f80]),
  (80,[segment 19021640 2 2 0x158ac0000001500000000144800000004f80, segment 23958886 1 2 0x582e00000015a000000004f80, segment 70320128 1 1 0x15e000000004f80]),
  (78,[segment 18975404 2 2 0x154a40000001400000000144800000004f80, segment 23595633 1 2 0x572d000000158000000004f80, segment 70320128 1 1 0x15a000000004f80]),
  (76,[segment 18812778 2 2 0x152a000000013800000001427c0000004f00, segment 23670137 1 2 0x56ab000000154000000004f00, segment 70320128 1 1 0x158000000004f00]),
  (73,[segment 18497348 2 2 0x14e9800000012800000001407c0000004f00, segment 22945086 1 1 0x152000000004f00, segment 70320128 1 1 0x154000000004f00]),
  (70,[segment 17973261 2 2 0x14a90000000118000000013e780000004e80, segment 22890161 1 1 0x14e000000004e80, segment 70320128 1 1 0x152000000004e80]),
  (69,[segment 17143769 3 2 0x522300000004400000000502000000013c740000004e00, segment 22726539 1 2 0x53a600000014a000000004e00, segment 70320128 1 1 0x14e000000004e00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_152 : Block grid 0 10 152 160 615 :=
  intervalBlock 0 152 b0_152 (by decide +kernel)

def b0_160 : List (ℕ × List Piece) := [
  (65,[segment 18534926 2 2 0x14484000000100000000013a700000004d80, segment 22405334 1 1 0x148000000004d80, segment 70320128 1 1 0x14a000000004d80]),
  (62,[segment 17096547 2 2 0x1407c0000000f000000001386c0000004d00, segment 21816934 1 1 0x144000000004d00, segment 70320128 1 1 0x146000000004d00]),
  (59,[segment 18085799 2 3 0x4f9f00000013c740000000e000000001366c0000004c80, segment 70320128 1 1 0x140000000004c80]),
  (55,[segment 15199354 2 2 0x1386c0000000d00000000132600000004b80, segment 21425449 1 2 0x4f1e00000013a000000004b80, segment 70320128 1 1 0x13c000000004b80]),
  (50,[segment 18891935 2 3 0x4d1a000000132600000000b8000000012e5c0000004a80, segment 70320128 1 1 0x136000000004a80]),
  (46,[segment 18162294 1 3 0x130600000004b9600000002a000000004a00, segment 70320128 1 1 0x130000000004a00]),
  (41,[segment 20028995 2 3 0x4a950000001284c0000000900000000124480000004880, segment 70320128 1 1 0x12c000000004880]),
  (34,[segment 15239821 1 2 0x489000000011e000000004780, segment 70320128 1 1 0x122000000004780])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_160 : Block grid 0 10 160 168 412 :=
  intervalBlock 0 160 b0_160 (by decide +kernel)

def b0_168 : List (ℕ × List Piece) := [
  (26,[segment 15756606 1 2 0x468d000000018000000004580, segment 70320128 1 1 0x11a000000004580]),
  (17,[segment 70320128 1 2 0x440800000010e000000004380]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_168 : Block grid 0 10 168 176 43 :=
  intervalBlock 0 168 b0_168 (by decide +kernel)

def b0_176 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_176 : Block grid 0 10 176 184 0 :=
  intervalBlock 0 176 b0_176 (by decide +kernel)

def b0_184 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_184 : Block grid 0 10 184 192 0 :=
  intervalBlock 0 184 b0_184 (by decide +kernel)

def b0_192 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_192 : Block grid 0 10 192 200 0 :=
  intervalBlock 0 192 b0_192 (by decide +kernel)

def b0_200 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_200 : Block grid 0 10 200 208 0 :=
  intervalBlock 0 200 b0_200 (by decide +kernel)

def b0_208 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_208 : Block grid 0 10 208 216 0 :=
  intervalBlock 0 208 b0_208 (by decide +kernel)

def b0_216 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_216 : Block grid 0 10 216 224 0 :=
  intervalBlock 0 216 b0_216 (by decide +kernel)

def b0_224 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_224 : Block grid 0 10 224 232 0 :=
  intervalBlock 0 224 b0_224 (by decide +kernel)

def b0_232 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_232 : Block grid 0 10 232 240 0 :=
  intervalBlock 0 232 b0_232 (by decide +kernel)

def b0_240 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_240 : Block grid 0 10 240 248 0 :=
  intervalBlock 0 240 b0_240 (by decide +kernel)

def b0_248 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_248 : Block grid 0 10 248 256 0 :=
  intervalBlock 0 248 b0_248 (by decide +kernel)

def b0_256 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_256 : Block grid 0 10 256 264 0 :=
  intervalBlock 0 256 b0_256 (by decide +kernel)

def b0_264 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_264 : Block grid 0 10 264 272 0 :=
  intervalBlock 0 264 b0_264 (by decide +kernel)

def b0_272 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_272 : Block grid 0 10 272 280 0 :=
  intervalBlock 0 272 b0_272 (by decide +kernel)

def b0_280 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_280 : Block grid 0 10 280 288 0 :=
  intervalBlock 0 280 b0_280 (by decide +kernel)

def b0_288 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_288 : Block grid 0 10 288 296 0 :=
  intervalBlock 0 288 b0_288 (by decide +kernel)

def b0_296 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_296 : Block grid 0 10 296 304 0 :=
  intervalBlock 0 296 b0_296 (by decide +kernel)

def b0_304 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_304 : Block grid 0 10 304 312 0 :=
  intervalBlock 0 304 b0_304 (by decide +kernel)

def b0_312 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_312 : Block grid 0 10 312 320 0 :=
  intervalBlock 0 312 b0_312 (by decide +kernel)

def b0_320 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_320 : Block grid 0 10 320 328 0 :=
  intervalBlock 0 320 b0_320 (by decide +kernel)

def b0_328 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_328 : Block grid 0 10 328 336 0 :=
  intervalBlock 0 328 b0_328 (by decide +kernel)

def b0_336 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (17,[segment 70320128 1 2 0x440800000010e000000004380]),
  (26,[segment 70320128 1 2 0x468c000000116000000004580])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_336 : Block grid 0 10 336 344 43 :=
  intervalBlock 0 336 b0_336 (by decide +kernel)

def b0_344 : List (ℕ × List Piece) := [
  (33,[segment 17758990 1 2 0x489000000001e000000004700, segment 70320128 1 1 0x122000000004700]),
  (40,[segment 17607531 2 2 0x1284c0000000900000000124480000004880, segment 70320128 1 1 0x12a000000004880]),
  (44,[segment 15407570 1 3 0x12e5c0000004b15000000028000000004980, segment 19263800 1 1 0x12e000000004980, segment 70320128 1 1 0x130000000004980]),
  (50,[segment 19570093 2 3 0x4d1a000000132600000000b8000000012c580000004a80, segment 70320128 1 1 0x136000000004a80]),
  (53,[segment 19198785 2 3 0x4e1c000000136680000000c80000000130600000004b00, segment 70320128 1 1 0x13a000000004b00]),
  (57,[segment 15443909 2 2 0x13a700000000d80000000134640000004c00, segment 20723709 1 1 0x13e000000004c00, segment 70320128 1 1 0x140000000004c00]),
  (60,[segment 17330710 2 2 0x13e780000000e80000000136680000004c80, segment 21521012 1 1 0x142000000004c80, segment 70320128 1 1 0x144000000004c80]),
  (63,[segment 18470716 2 2 0x142800000000f800000001386c0000004d00, segment 70320128 1 1 0x146000000004d00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_344 : Block grid 0 10 344 352 400 :=
  intervalBlock 0 344 b0_344 (by decide +kernel)

def b0_352 : List (ℕ × List Piece) := [
  (66,[segment 19159659 2 2 0x14688000000108000000013a700000004d80, segment 70320128 1 1 0x14a000000004d80]),
  (70,[segment 17688090 3 2 0x52a400000004600000000502000000013c740000004e00, segment 70320128 1 2 0x542700000014c000000004e00]),
  (70,[segment 19764224 2 2 0x14c94000000120000000013c740000004e00, segment 70320128 1 1 0x150000000004e00]),
  (74,[segment 18267957 2 2 0x1509c0000001300000000140780000004e80, segment 22861511 1 2 0x562a000000152000000004e80, segment 70320128 1 1 0x156000000004e80]),
  (77,[segment 19799076 3 2 0x55290000000500000000050a000000013e780000004e80, segment 23161698 1 2 0x572c000000156000000004e80, segment 70320128 1 2 0x572d000000158000000004e80]),
  (78,[segment 18297537 2 2 0x156a800000014800000001427c0000004f00, segment 23058545 1 2 0x57ad000000158000000004f00, segment 70320128 1 1 0x15c000000004f00]),
  (81,[segment 20646231 4 3 0x56ad000000158b000000015800000001468c00000051220000001407c0000004f00, segment 70320128 1 2 0x58af00000015c000000004f00]),
  (82,[segment 20386171 3 2 0x572d0000000580000000052240000001427c0000004f00, segment 23238277 1 2 0x593000000015e000000004f00, segment 70320128 1 2 0x59b1000000160000000004f00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_352 : Block grid 0 10 352 360 598 :=
  intervalBlock 0 352 b0_352 (by decide +kernel)

def b0_360 : List (ℕ × List Piece) := [
  (84,[segment 21014056 4 2 0x15eb800000016800000001489000000051210000001407c0000004f00, segment 70320128 1 2 0x5a32000000062000000004f00]),
  (85,[segment 20678582 3 2 0x583000000005e0000000051a20000001427c0000004f00, segment 23116725 1 2 0x5ab3000000064000000004f00, segment 70320128 1 2 0x5b34000000066000000004f00]),
  (87,[segment 21096843 5 2 0x58b10000000600000000052a50000001489000000051210000001407c0000004f00, segment 70320128 1 2 0x5bb5000000068000000004f00]),
  (85,[segment 21385651 3 1 0x620000000051210000001407c0000004f00, segment 22933673 1 1 0x6a000000004f00, segment 70320128 1 1 0x6a000000004f00]),
  (89,[segment 22032954 7 2 0x5a340000000660000000052240000001468c000000512200000014284000000502000000013e7c0000004e80, segment 70320128 1 2 0x5d3700000006c000000004e80]),
  (90,[segment 22062225 7 2 0x5ab50000000680000000052240000001468c000000512200000014284000000502000000013e7c0000004e80, segment 70320128 1 2 0x5db800000006e000000004e80]),
  (91,[segment 22033245 8 2 0x16cd80000001a800000001489000000051a30000001448800000050a1000000140800000004f9f00000013c780000004e00, segment 70320128 1 2 0x1eb9000000070000000004e00]),
  (92,[segment 21675242 9 1 0x6c0000000052a50000001489000000051a30000001448800000050a1000000140800000004f9f00000013c780000004e00, segment 70320128 1 2 0x1f3a000000072000000004e00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_360 : Block grid 0 10 360 368 703 :=
  intervalBlock 0 360 b0_360 (by decide +kernel)

def b0_368 : List (ℕ × List Piece) := [
  (92,[segment 21604394 9 1 0x6e0000000052a50000001489000000051a30000001448800000050a1000000140800000004f9f00000013c780000004d80, segment 70320128 1 2 0x1fbb000000074000000004d80]),
  (87,[segment 21216610 4 1 0x1c0000000014c9800000052a5000000148900000004d00, segment 21878078 1 1 0x76000000004d00, segment 70320128 1 1 0x76000000004d00]),
  (87,[segment 21110351 4 1 0x1c8000000014c9800000052a5000000148900000004c80, segment 21651467 1 1 0x78000000004c80, segment 70320128 1 1 0x78000000004c80]),
  (87,[segment 20695792 4 1 0x1d0000000014e9c000000532600000014a940000004c00, segment 21392829 1 1 0x7a000000004c00, segment 70320128 1 1 0x7a000000004c00]),
  (87,[segment 20556925 4 1 0x1d8000000014e9c000000532600000014a940000004b80, segment 21146215 1 1 0x7c000000004b80, segment 70320128 1 1 0x7c000000004b80]),
  (92,[segment 20115857 9 1 0x7800000000542800000014e9c000000532600000014a9400000052240000001468c0000005122000000142840000004b00, segment 20863843 1 2 0x223f00000007c000000004b00, segment 70320128 1 2 0x224000000007e000000004b80]),
  (93,[segment 19668812 8 1 0x1e00000000150a000000053a700000014c9800000052a40000001468800000050a000000013e7c0000004a80, segment 20601168 1 2 0x22c000000007e000000004b00, segment 70320128 1 2 0x22c000000007e000000004b80]),
  (93,[segment 19150823 8 1 0x1e80000000154a800000054a9000000150a000000053250000001488c00000051210000001407c0000004980, segment 20299365 1 2 0x22c1000000080000000004b00, segment 70320128 1 2 0x2341000000080000000004b80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_368 : Block grid 0 10 368 376 718 :=
  intervalBlock 0 368 b0_368 (by decide +kernel)

def b0_376 : List (ℕ × List Piece) := [
  (93,[segment 18697772 8 1 0x1f00000000154a800000054a900000014e9800000052a40000001468800000050a000000013e780000004880, segment 20002143 1 2 0x2341000000080000000004a80, segment 70320128 1 2 0x23c1000000080000000004b80]),
  (93,[segment 18084699 7 1 0x7e0000000054a800000014e9800000052a400000014684000000501f00000013c740000004780, segment 19662151 1 2 0x23c2000000082000000004a00, segment 70320128 1 2 0x23c2000000082000000004b00]),
  (93,[segment 17283862 7 1 0x7e0000000055aa0000001529c000000532400000014684000000501e00000013a700000004600, segment 19332618 1 2 0x23c2000000082000000004a00, segment 70320128 1 2 0x2443000000084000000004b00]),
  (93,[segment 16923587 9 1 0x8000000000572e00000015ab400000055aa0000001529c000000532400000014684000000501e00000013a700000004480, segment 18982965 1 2 0x2443000000084000000004980, segment 70320128 1 2 0x24c3000000084000000004a80]),
  (91,[segment 15664688 7 1 0x8000778318182f000000158a800000054a600000014a88000000509e00000013a6c0000004280, segment 18620672 1 2 0x2443000000084000000004880, segment 70320128 1 2 0x24c4000000086000000004a00]),
  (89,[segment 13966342 5 1 0x82046a8e03192d000000158a000000053a2000000142700000004d98, segment 18133904 1 2 0x2443000000084000000004780, segment 18321527 1 1 0x86000000004a00, segment 70320128 1 1 0x86000000004a00]),
  (93,[segment 14077057 6 1 0x20811ad990268c86b664098ac0000001569c0000005322000000142740000004e19, segment 17801694 4 2 0x93100000002180000000150a000000053a700000014c980000004780, segment 70320128 1 2 0x2544000000086000000004980]),
  (90,[segment 14138225 5 1 0x84046bddb89a321af76e262b06bddb895a700000014c88000000509d, segment 17466952 1 2 0x24c4000000086000000004780, segment 17575519 1 2 0x25c5000000088000000004900, segment 70320128 1 2 0x25c5000000088000000004900])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_376 : Block grid 0 10 376 384 735 :=
  intervalBlock 0 376 b0_376 (by decide +kernel)

def b0_384 : List (ℕ × List Piece) := [
  (90,[segment 14119924 6 1 0x21011aee7e864bc6bb9fa172a0000001529800000052a2000000142780000004e9b, segment 17055900 1 2 0x2544000000086000000004700, segment 70320128 1 2 0x25c5000000088000000004880]),
  (91,[segment 13974535 7 1 0x86086a9e0399b11aa780e60b06a9e0395a800000014e9000000051a000000013e740000004e1b, segment 16624551 1 3 0x972c0000002545000000088000000004700, segment 70320128 1 2 0x2645000000088000000004800]),
  (91,[segment 13770353 8 1 0x21821a43ce268cc690f38992f1a43ce25cac690f38952700000014c9000000051a1000000140780000004e9c, segment 16141911 2 2 0x971400000022001ec9cae54a80000004680, segment 70320128 1 2 0x2645000000088000000004780]),
  (89,[segment 12976770 6 1 0x218318c050468c4630141182c18c0504569c0000005323000000144800000004f9d, segment 15640142 2 2 0x971400000022001dd4c9c56ac0000004580, segment 70320128 1 2 0x264600000008a000000004700]),
  (87,[segment 12702276 6 1 0x2184183a48868c860e92218ad183a48858a060e92213a400000014684000000501e, segment 15183030 1 2 0x25c5000000088000000004500, segment 70320128 1 2 0x264600000008a000000004680]),
  (87,[segment 12408246 7 1 0x86105eaadb1ab417aab6c66c05eaadb17ab17aab6c549c000000532400000014684000000501f, segment 14781743 1 2 0x25c5000000088000000004500, segment 70320128 1 2 0x264600000008a000000004600]),
  (85,[segment 12096429 6 1 0x2205171275a68cc5c49d6992e171275a5aa45c49d69425171275a488800000050a0, segment 14315909 1 2 0x25c5000000088000000004400, segment 70320128 1 2 0x264600000008a000000004580]),
  (84,[segment 11646656 6 1 0x22061636d806ad058db6019af1636d805ca858db6014a61636d804a8c0000005121, segment 13847618 1 2 0x25c5000000088000000004380, segment 70320128 1 2 0x264600000008a000000004500])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_384 : Block grid 0 10 384 392 704 :=
  intervalBlock 0 384 b0_384 (by decide +kernel)

def b0_392 : List (ℕ × List Piece) := [
  (83,[segment 11428897 6 1 0x220615cc84268cc573210992f15cc8425ca857321094a615cc8424a8c5732109121, segment 13416405 1 2 0x25c5000000088000000004300, segment 70320128 1 2 0x264600000008a000000004400]),
  (82,[segment 11045650 6 1 0x2207151162468cc544589192f15116245ca854458914a615116244a8c5445891121, segment 12944787 1 2 0x25c5000000088000000004280, segment 70320128 1 2 0x264600000008a000000004380]),
  (82,[segment 10557649 6 1 0x220814231a26ad0508c6899af14231a25ca8508c6894a614231a24a8c508c689121, segment 12466909 1 3 0x993000000025c5000000088000000004200, segment 70320128 1 2 0x264600000008a000000004300]),
  (80,[segment 10329280 7 1 0x88244ece601ab513b398068cc4ece60192f13b39805cac4ece60152713b39804c904ece6011a2, segment 12011622 1 2 0x25c5000000088000000004180, segment 70320128 1 2 0x2645000000088000000004200]),
  (77,[segment 9840901 5 1 0x88284b14829a3112c520a60b04b148295a812c520a4e944b14829223, segment 11510201 1 2 0x25c5000000088000000004080, segment 70320128 0 2 0x99140000002200]),
  (76,[segment 9164133 5 1 0x862c45eab29b34117aaca66bc45eab2972a117aaca529845eab292a3, segment 11002444 0 3 0x25cb000000095140000002200, segment 11048551 0 2 0x97140000002200, segment 70320128 0 2 0x97140000002200]),
  (76,[segment 9072231 6 1 0x218c114dcce6ad045373399b0114dcce5eac4537339527114dcce4c9045373391a2, segment 10545953 0 3 0x25cb000000095140000002200, segment 70320128 0 2 0x97140000002200]),
  (73,[segment 8544006 5 1 0x8634412f831ab4104be0c66c0412f8317ab104be0c549c412f831324, segment 10042818 0 2 0x95140000002202, segment 70320128 0 2 0x97140000002200])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_392 : Block grid 0 10 392 400 629 :=
  intervalBlock 0 392 b0_392 (by decide +kernel)

def b0_400 : List (ℕ × List Piece) := [
  (71,[segment 8008522 4 1 0x218e0f4669468c03d19a517ab0f46694549c3d19a51324, segment 9531843 0 2 0x93100000002183, segment 70320128 0 2 0x95100000002181]),
  (71,[segment 7831959 6 1 0x218f0ef032e6ad03bc0cb99b10ef032e60b43bc0cb96290ef032e50983bc0cb92a4, segment 9053659 0 3 0x254a000000093100000002184, segment 70320128 0 2 0x95100000002183]),
  (69,[segment 7167305 5 1 0x844036aea49a310daba9260b036aea495a80daba924e9436aea49223, segment 8507283 1 2 0x24c40000000861840e7c996ad, segment 70320128 0 2 0x95100000002184]),
  (67,[segment 6924174 5 1 0x844434d3c71a310d34f1c60b434d3c716290d34f1c509834d3c712a4, segment 8023116 0 3 0x24c9000000091100000002187, segment 70320128 0 2 0x93100000002186]),
  (64,[segment 6508808 5 1 0x824831a8841a320c6a21062b831a88416aa0c6a210529c31a8841325, segment 7515459 0 2 0x910c0000002109, segment 70320128 0 2 0x910c0000002108]),
  (62,[segment 5984127 4 1 0x20930b69efe6acc2da7bf992e0b69efe5aa82da7bf94a7, segment 6966973 0 3 0x244800000008f0c000000210b, segment 70320128 0 2 0x910c0000002109]),
  (59,[segment 5501644 4 1 0x20150a7e5986acc29f966192e0a7e5985aa829f96614a7, segment 6458749 0 2 0x8d08000000208c, segment 70320128 0 2 0x8f08000000208b]),
  (57,[segment 5197272 5 1 0x805827a6ec1a3409e9bb066c027a6ec17ac09e9bb056a427a6ec1427, segment 5921760 0 2 0x8d08000000208e, segment 70320128 0 2 0x8d08000000208d])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_400 : Block grid 0 10 400 408 520 :=
  intervalBlock 0 400 b0_400 (by decide +kernel)

def b0_408 : List (ℕ × List Piece) := [
  (54,[segment 4618241 5 1 0x7e60233c009a3408cf00266c0233c0097ac08cf00256a4233c009427, segment 5382512 0 2 0x8b040000002010, segment 70320128 0 2 0x8b04000000200f]),
  (51,[segment 4237181 4 1 0x1f990814efa66c42053be982d0814efa58a82053be94a8, segment 4843971 0 2 0x89040000002012, segment 70320128 0 2 0x89040000002011]),
  (48,[segment 3718275 4 1 0x1f1b071790666c41c5e41982d071790658a81c5e4194a8, segment 4298404 0 2 0x87000000001f94, segment 70320128 0 2 0x87000000001f93]),
  (46,[segment 3199832 4 1 0x1e9c061a6b066c41869ac182d061a6b058a81869ac14a8, segment 3743021 1 2 0x213f00000007c581c8e96972e, segment 70320128 0 2 0x84fc0000001f15]),
  (41,[segment 2838772 4 1 0x1e1e056a1e866c815a87a18af056a1e85cb015a87a15aa, segment 70320128 0 2 0x80f80000001e98]),
  (37,[segment 2292006 3 1 0x7680117c93192f045f24c5cb0117c9315aa, segment 2622898 0 2 0x7ef40000001e1b, segment 70320128 0 2 0x7ef40000001e1a]),
  (32,[segment 1738881 2 1 0x1ca2035110264b80d444096ab, segment 2059416 0 2 0x7af00000001d9e, segment 70320128 0 2 0x7cf00000001d9d]),
  (26,[segment 1309124 2 1 0x1c24027f38864c409fce2182e, segment 1489244 0 1 0x1ca0, segment 70320128 0 1 0x1ca0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_408 : Block grid 0 10 408 416 335 :=
  intervalBlock 0 408 b0_408 (by decide +kernel)

def b0_416 : List (ℕ × List Piece) := [
  (20,[segment 797194 2 1 0x1b27018541462bc061505172d, segment 911796 0 1 0x1ba4, segment 70320128 0 1 0x1ba4]),
  (12,[segment 261511 1 1 0x66ac01fec3982e, segment 327055 0 1 0x1a29, segment 70320128 0 1 0x1a29]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_416 : Block grid 0 10 416 424 32 :=
  intervalBlock 0 416 b0_416 (by decide +kernel)

def b0_424 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (11,[segment 70320128 1 2 0x4285000000108000000004200]),
  (24,[segment 11160938 1 3 0x11830000000458b000000114000000004500, segment 70320128 1 1 0x118000000004500]),
  (32,[segment 13003371 1 2 0x480f00000011c000000004700, segment 70320128 1 1 0x120000000004700]),
  (40,[segment 70320128 1 3 0x128500000004993000000124000000004900]),
  (46,[segment 12683265 2 3 0x4b9700000012c540000004a0000000012a540000004a00, segment 70320128 1 1 0x130000000004a00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_424 : Block grid 0 10 424 432 153 :=
  intervalBlock 0 424 b0_424 (by decide +kernel)

def b0_432 : List (ℕ × List Piece) := [
  (51,[segment 10070527 2 2 0x132600000004b80000000130600000004b80, segment 70320128 1 1 0x134000000004b80]),
  (56,[segment 10703421 2 3 0x4e1c000000136680000004c80000000134680000004c80, segment 70320128 1 1 0x13a000000004c80]),
  (60,[segment 7023330 2 3 0x4f1e00000013a700000004d8000000013a740000004d80, segment 10544206 1 1 0x13e000000004d80, segment 70320128 1 1 0x140000000004d80]),
  (64,[segment 6794855 2 3 0x502000000013e780000004e8000000013e7c0000004e80, segment 9992748 1 1 0x142000000004e80, segment 70320128 1 1 0x144000000004e80]),
  (68,[segment 6200099 2 3 0x5122000000142800000004f80000000142840000004f80, segment 9216433 1 1 0x146000000004f80, segment 70320128 1 1 0x148000000004f80]),
  (72,[segment 5376821 2 3 0x52240000001468800000050800000001468c0000005080, segment 8292415 1 1 0x14a000000005080, segment 70320128 1 1 0x14c000000005080]),
  (75,[segment 7252349 2 3 0x532600000014a8c0000005100000000148900000005100, segment 9532010 1 1 0x14e000000005100, segment 70320128 1 1 0x150000000005100]),
  (79,[segment 6123400 2 3 0x542800000014e94000000520000000014c980000005200, segment 8482495 1 1 0x152000000005200, segment 70320128 1 1 0x154000000005200])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_432 : Block grid 0 10 432 440 525 :=
  intervalBlock 0 432 b0_432 (by decide +kernel)

def b0_440 : List (ℕ × List Piece) := [
  (81,[segment 4913626 2 2 0x15098000000528000000014e980000005280, segment 7331518 1 1 0x154000000005280, segment 9258585 1 1 0x156000000005280, segment 70320128 1 1 0x158000000005280]),
  (85,[segment 6101787 2 3 0x55ab000000154a00000005380000000152a40000005380, segment 8180061 1 1 0x158000000005380, segment 70320128 1 1 0x15a000000005380]),
  (87,[segment 4806717 2 2 0x156a40000005400000000154a40000005400, segment 8782457 1 1 0x15a000000005400, segment 70320128 1 1 0x15e000000005400]),
  (90,[segment 5709935 2 2 0x15aa80000005480000000156a80000005480, segment 9212999 1 1 0x15e000000005480, segment 70320128 1 1 0x162000000005480]),
  (93,[segment 4366035 2 2 0x15cb0000000558000000015ab00000005580, segment 8172702 1 1 0x160000000005580, segment 70320128 1 1 0x164000000005580]),
  (96,[segment 5102312 2 2 0x160b4000000560000000015cb40000005600, segment 6986471 1 2 0x5932000000162000000005600, segment 8584678 1 1 0x166000000005600, segment 70320128 1 1 0x168000000005600]),
  (98,[segment 5704355 2 2 0x162b8000000568000000015eb80000005680, segment 8924642 1 1 0x166000000005680, segment 70320128 1 1 0x16a000000005680]),
  (101,[segment 4308811 2 2 0x164bc0000005700000000162bc0000005700, segment 7812108 1 2 0x5ab4000000166000000005700, segment 9197561 1 1 0x16c000000005700, segment 70320128 1 1 0x16c000000005700])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_440 : Block grid 0 10 440 448 731 :=
  intervalBlock 0 440 b0_440 (by decide +kernel)

def b0_448 : List (ℕ × List Piece) := [
  (103,[segment 6557232 2 2 0x168c00000005780000000162c00000005780, segment 9430262 1 1 0x16c000000005780, segment 70320128 1 1 0x170000000005780]),
  (104,[segment 6878423 2 2 0x168c00000005780000000164c00000005780, segment 10637208 1 1 0x16e000000005780, segment 70320128 1 1 0x174000000005780]),
  (108,[segment 7147148 2 3 0x5bb700000016cc40000005800000000166c40000005800, segment 10811446 1 2 0x5d39000000170000000005800, segment 70320128 1 1 0x176000000005800]),
  (110,[segment 7374554 2 3 0x5cb900000016ec80000005880000000168c80000005880, segment 10967265 1 2 0x5dba000000172000000005880, segment 70320128 1 1 0x178000000005880]),
  (110,[segment 8919151 2 3 0x5d3a000000170cc0000001900000000166c80000005880, segment 11871424 1 1 0x176000000005880, segment 70320128 1 1 0x17a000000005880]),
  (114,[segment 7723018 2 3 0x5dba000000172d0000000198000000016acc0000005900, segment 11223585 1 2 0x5f3c000000176000000005900, segment 12031839 1 1 0x17c000000005900, segment 70320128 1 1 0x17c000000005900]),
  (115,[segment 9156874 2 3 0x5e3b000000174d40000001a0000000016acc0000005900, segment 12782052 1 2 0x603e00000017a000000005900, segment 70320128 1 1 0x17e000000005900]),
  (117,[segment 7953253 2 2 0x178d80000001a8000000016ed00000005980, segment 12268985 1 2 0x603e00000017a000000005980, segment 12954491 1 1 0x180000000005980, segment 70320128 1 1 0x180000000005980])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_448 : Block grid 0 10 448 456 881 :=
  intervalBlock 0 448 b0_448 (by decide +kernel)

def b0_456 : List (ℕ × List Piece) := [
  (118,[segment 9304942 2 2 0x17adc0000001b0000000016ed00000005980, segment 13628028 1 2 0x613f00000017c000000005980, segment 70320128 1 1 0x182000000005980]),
  (119,[segment 10495030 2 2 0x17ce40000001c0000000016ed00000005980, segment 13795406 1 2 0x6241000000180000000005980, segment 14203994 1 1 0x184000000005980, segment 70320128 1 1 0x184000000005980]),
  (123,[segment 10517147 2 4 0x18304000000604000000017ee80000001c80000000170d40000005a00, segment 13918832 1 2 0x62c1000000180000000005a00, segment 70320128 1 2 0x6343000000184000000005a00]),
  (124,[segment 11560616 2 4 0x1850800000060c1000000180ec0000001d00000000170d40000005a00, segment 14993170 1 2 0x6342000000182000000005a00, segment 70320128 1 2 0x63c4000000186000000005a00]),
  (125,[segment 11552336 3 2 0x60bd000000078000000005d39000000170d40000005a00, segment 15177011 1 2 0x63c3000000184000000005a00, segment 15513398 1 2 0x64c5000000188000000005a00, segment 70320128 1 2 0x64c5000000188000000005a00]),
  (126,[segment 12485310 3 2 0x613c000000076000000005d39000000170d40000005a00, segment 15997657 1 2 0x6443000000184000000005a00, segment 70320128 1 2 0x654600000018a000000005a00]),
  (128,[segment 13334352 3 3 0x18b1400000061bc000000076000000005d39000000170d40000005a00, segment 16457097 1 2 0x6544000000186000000005a00, segment 70320128 1 2 0x65c600000018a000000005a00]),
  (129,[segment 14110420 3 3 0x18d18000000623c000000076000000005d39000000170d40000005a00, segment 16897302 1 2 0x65c5000000188000000005a00, segment 70320128 1 2 0x664700000018c000000005a00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_456 : Block grid 0 10 456 464 992 :=
  intervalBlock 0 456 b0_456 (by decide +kernel)

def b0_464 : List (ℕ × List Piece) := [
  (131,[segment 14075892 3 3 0x18d14000000623b000000074000000005dba000000172d40000005a00, segment 17183326 1 3 0x19b340000006645000000188000000005a00, segment 70320128 1 2 0x674800000008e000000005a00]),
  (133,[segment 14792791 3 4 0x644800000018f1800000062bb000000074000000005dba000000172d40000005a00, segment 17735309 1 3 0x19f3800000066c5000000188000000005a00, segment 70320128 1 2 0x67c9000000090000000005a00]),
  (134,[segment 14735676 4 3 0x644600000018ae80000001c8000000017af40000005dba000000172d40000005a00, segment 18136607 1 3 0x1a13c0000006745000000188000000005a00, segment 70320128 1 2 0x6849000000090000000005a00]),
  (133,[segment 16075627 3 3 0x1931c0000006339000000070000000005d39000000170d00000005980, segment 18526772 1 2 0x684600000018a000000005980, segment 70320128 1 2 0x68ca000000092000000005980]),
  (134,[segment 16652393 3 3 0x1952000000063b9000000070000000005d39000000170d00000005980, segment 18905663 1 2 0x68c700000008c000000005980, segment 70320128 1 2 0x694a000000092000000005980]),
  (134,[segment 17695889 3 3 0x19724000000243800000006e000000005cb700000016ccc0000005900, segment 70320128 1 2 0x694800000008e000000005900]),
  (135,[segment 18027052 4 3 0x65ca000000092dc0000001b00000000174e40000005c3700000016ccc0000005900, segment 70320128 1 2 0x69c800000008e000000005900]),
  (135,[segment 18308263 4 3 0x664c000000096d80000001a80000000176ec0000005c3600000016ac80000005880, segment 70320128 1 2 0x2a4800000008e000000005880])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_464 : Block grid 0 10 464 472 1069 :=
  intervalBlock 0 464 b0_464 (by decide +kernel)

def b0_472 : List (ℕ × List Piece) := [
  (136,[segment 18562113 4 3 0x66cd000000098d40000001a00000000172e00000005bb5000000168c80000005880, segment 70320128 1 2 0x2ac800000008e000000005880]),
  (136,[segment 19153938 5 3 0x19d3800000026b4000000066000000005c3700000016cd40000005a33000000164c40000005800, segment 20048277 1 2 0x2b49000000090000000005800, segment 70320128 1 2 0x2bcb000000094000000005800]),
  (137,[segment 18993908 5 2 0x2733000000064000000005dbb000000170dc0000005b34000000166c40000005800, segment 20203451 1 2 0x2bc800000008e000000005800, segment 70320128 1 2 0x2bcb000000094000000005800]),
  (137,[segment 19505144 7 2 0x27b2000000062000000005d3a000000172e40000005c3800000016cd40000005a33000000164c40000005780, segment 70320128 1 2 0x2c49000000090000000005780]),
  (136,[segment 19646528 6 2 0xa0c40000001800000000174e80000005cb900000016cd40000005a33000000164c40000005700, segment 70320128 1 2 0x2c49000000090000000005700]),
  (136,[segment 19763498 7 2 0x28b000000005e000000005d3a000000172e40000005c3800000016edc0000005ab4000000166c80000005680, segment 70320128 1 2 0x2cc9000000090000000005680]),
  (136,[segment 19881632 7 2 0x292f00000005c000000005cb9000000170e00000005bb700000016cd80000005ab4000000166c80000005600, segment 20655350 1 2 0x2d4800000008e000000005600, segment 70320128 1 2 0x2d4a000000092000000005600]),
  (135,[segment 20033736 8 2 0xa6b80000001680000000172e40000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005580, segment 20723066 1 2 0x2d4800000008e000000005580, segment 70320128 1 2 0x2dca000000092000000005580])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_472 : Block grid 0 10 472 480 1089 :=
  intervalBlock 0 472 b0_472 (by decide +kernel)

def b0_480 : List (ℕ × List Piece) := [
  (135,[segment 20154653 8 2 0xa8b00000001580000000172e40000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005500, segment 20768767 1 2 0x2dc800000008e000000005500, segment 70320128 1 2 0x2dc9000000090000000005500]),
  (135,[segment 20223848 9 2 0x2a2b000000054000000005cb9000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c80000005480, segment 70320128 1 2 0x2e4700000008c000000005480]),
  (134,[segment 20205870 8 2 0xaaa80000001480000000172e40000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005400, segment 70320128 1 2 0x2e4700000008c000000005400]),
  (134,[segment 20158897 8 2 0xaca00000005380000000172e40000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005380, segment 70320128 1 2 0x2ec600000008a000000005380]),
  (137,[segment 20152427 11 2 0x2ba700000014c000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc0000005300, segment 70320128 1 3 0xc3780000002ec600000008a000000005300]),
  (137,[segment 20141495 12 2 0xae980000005280000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb80000005280, segment 70320128 1 3 0xc57c0000002f45000000088000000005280]),
  (135,[segment 20020728 11 2 0x2c24000000146000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc0000005180, segment 70320128 1 3 0xc57c0000002f44000000086000000005180]),
  (130,[segment 19836806 6 2 0xb28c000000510000000016edc0000005b3600000016ad40000005a34000000166cc0000005100, segment 20362514 1 2 0x2f43000000084000000005100, segment 70320128 1 2 0x2f44000000086000000005100])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_480 : Block grid 0 10 480 488 1077 :=
  intervalBlock 0 480 b0_480 (by decide +kernel)

def b0_488 : List (ℕ × List Piece) := [
  (134,[segment 19779342 10 2 0xb488000000508000000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc0000005080, segment 70320128 1 3 0xc7800000002fc2000000082000000005080]),
  (134,[segment 19500513 11 2 0x2d21000000140000000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb80000005000, segment 70320128 1 3 0xc9800000002fc1000000080000000005000]),
  (133,[segment 19596608 11 2 0x2d9f00000013c009582a020c12560a8081009582a01fbf2560a807cf89582a01ebd2560a8078f000000059b3000000164c800000058b1000000160c00000004f00, segment 70320128 1 3 0xc9800000002fc000000007e000000004f80]),
  (133,[segment 19656787 12 2 0xb6780000004e80257e0a6891095f829a1c3257e0a6850895f829a0c1257e0a6810095f8299fbf257e0a67cf895f8299ebd257e0a678f095f8299dbb257e0a674e80000004e80, segment 70320128 1 3 0xcb84000000304000000007e000000004f00]),
  (127,[segment 19904763 7 2 0x2e1c0000001360097dc7da2c525f71f6891097dc7da1c325f71f6850897dc7da0c125f71f681000000004d80, segment 20864635 1 2 0x304000000007e000000004e80, segment 70320128 1 2 0x30c2000000082000000004f00]),
  (127,[segment 20391229 8 2 0xb86c0000004d0026e4a7a8b149b929ea24426e4a7a870c9b929ea14226e4a7a83049b929ea04026e4a7a7efc0000004d00, segment 21374096 1 2 0x30c1000000080000000004e00, segment 70320128 1 2 0x30c3000000084000000004e80]),
  (132,[segment 20855102 14 2 0xba640000004c0027c727c8b149f1c9f224427c727c870c9f1c9f214227c727c83049f1c9f204027c727c7efc9f1c9f1f3e27c727c7af49f1c9f1e3c27c727c76ec9f1c9f1d3a27c727c72e40000004c00, segment 21887223 1 3 0xcf8800000030c1000000080000000004d80, segment 70320128 1 3 0xcf8c0000003144000000086000000004e00]),
  (126,[segment 21300385 9 2 0x2e9800000012e00a28250a2c528a09428910a28250a1c328a09428508a28250a0c128a09428100a282509fbf28a09427cf80000004b80, segment 22371337 1 2 0x3142000000082000000004d00, segment 70320128 1 2 0x3145000000088000000004d80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_488 : Block grid 0 10 488 496 1046 :=
  intervalBlock 0 488 b0_488 (by decide +kernel)

def b0_496 : List (ℕ × List Piece) := [
  (131,[segment 21694848 13 2 0x2f1600000012a00a584c022c529613008910a584c021c329613008508a584c020c1296130080fca584c01f3d296130078f0a584c01dbb296130074e8a584c01cb9296130070e00000004a80, segment 22822644 1 3 0xd18c0000003142000000082000000004c80, segment 70320128 1 3 0xd39000000031c5000000088000000004d00]),
  (131,[segment 22126962 15 2 0x2f1500000012800a8d0b922c52a342e48910a8d0b921c32a342e48508a8d0b920c12a342e48100a8d0b91fbf2a342e47cf4a8d0b91e3c2a342e476eca8d0b91d3a2a342e472e4a8d0b91c382a342e46edc0000004a00, segment 23277693 1 3 0xd39000000031c3000000084000000004c00, segment 70320128 1 3 0xd39000000031c600000008a000000004c80]),
  (130,[segment 22484368 14 2 0xbe4c00000049002ae2b208b14ab8ac822442ae2b20870cab8ac821422ae2b208304ab8ac820402ae2b207ef8ab8ac81ebc2ae2b2076ecab8ac81d3a2ae2b2072e4ab8ac81c382ae2b206edc0000004900, segment 23698569 1 3 0xd39000000031c3000000084000000004b80, segment 70320128 1 3 0xd594000000324700000008c000000004c00]),
  (129,[segment 22704895 13 2 0x2f9100000012000ad397fa2c52b4e5fe8910ad397fa1c32b4e5fe8508ad397fa0c02b4e5fe7ef8ad397f9ebc2b4e5fe76e8ad397f9cb92b4e5fe70e0ad397f9bb72b4e5fe6cd80000004800, segment 24100199 1 3 0xd39000000031c3000000084000000004b00, segment 70320128 1 3 0xd594000000324700000008c000000004b00]),
  (129,[segment 23187855 15 2 0x2f9000000011e00b0e8c7a2c52c3a31e8910b0e8c7a1c32c3a31e8508b0e8c7a0c12c3a31e80fcb0e8c79f3d2c3a31e78ecb0e8c79d3a2c3a31e72e4b0e8c79c382c3a31e6edcb0e8c79b362c3a31e6ad40000004780, segment 70320128 1 3 0xd5940000003244000000086000000004a80]),
  (127,[segment 23364028 12 2 0xc03800000046802c903788b14b240de22442c90378870cb240de21412c9037880fcb240de1f3d2c9037878ecb240de1d392c9037870e0b240de1bb72c903786cd80000004680, segment 24834246 1 3 0xd5940000003243000000084000000004980, segment 70320128 1 3 0xd79800000032c800000008e000000004a00]),
  (127,[segment 23859426 15 2 0x300d00000011800b6087122c52d821c48910b6087121c32d821c48508b6087120c12d821c48100b608711fbe2d821c47af0b608711dba2d821c472e4b608711c382d821c46edcb608711b362d821c46ad40000004600, segment 70320128 1 3 0xd7940000003244000000086000000004900]),
  (125,[segment 23933739 13 2 0x300b00000011400b69995a2c52da66568910b69995a1c32da66568508b69995a0c02da66567ef8b699959ebc2da665676e8b699959cb82da66566edcb699959b362da66566ad40000004500, segment 25516288 1 3 0xd79800000032c3000000084000000004800, segment 70320128 1 3 0xd99800000032c700000008c000000004880])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_496 : Block grid 0 10 496 504 1029 :=
  intervalBlock 0 496 b0_496 (by decide +kernel)

def b0_504 : List (ℕ × List Piece) := [
  (125,[segment 24329690 15 3 0xc03c000000470900000011000b99eed22c52e67bb48910b99eed21c32e67bb48508b99eed20c02e67bb47ef8b99eed1ebc2e67bb476e8b99eed1cb82e67bb46edcb99eed1b362e67bb46ad4b99eed1a342e67bb466cc0000004400, segment 25828804 1 3 0xd99800000032c3000000084000000004780, segment 70320128 1 3 0xd99c000000334700000008c000000004780]),
  (123,[segment 24700091 15 3 0xc230000000458700000010c00bc725da2442f1c976870cbc725da1422f1c9768304bc725da03f2f1c9767cf4bc725d9e3b2f1c97674e4bc725d9c382f1c9766edcbc725d9b362f1c9766ad4bc725d9a342f1c97666cc0000004300, segment 70320128 1 3 0xd99800000032c2000000082000000004680]),
  (121,[segment 24930985 14 3 0x308a0000001121800000042802f8d5528b14be3554a2442f8d552870cbe3554a1422f8d5528304be3554a0402f8d5527ef8be35549ebc2f8d55276e8be35549cb82f8d5526edcbe35549b362f8d5526ad40000004280, segment 26389004 1 3 0xd99800000032c1000000080000000004580, segment 70320128 1 3 0xdb9c0000003344000000086000000004600]),
  (119,[segment 25160523 14 3 0x308700000010c1000000041802ffd6968b14bff5a5a2442ffd696870cbff5a5a1422ffd6968304bff5a5a0402ffd6967ef8bff5a59ebc2ffd69676e8bff5a59cb82ffd6966edcbff5a59b362ffd6966ad40000004180, segment 26654116 1 3 0xd99800000032be00000007a000000004480, segment 70320128 1 3 0xdb9800000032c2000000082000000004500]),
  (117,[segment 25666274 18 5 0x308600000010a14000000420400000010608000000408030f45c48910c3d17121c330f45c48508c3d17120c130f45c48100c3d1711fbf30f45c47cf8c3d1711ebd30f45c478f0c3d1711dbb30f45c474e8c3d1711cb930f45c470e0c3d1711bb730f45c46cd8c3d1711ab530f45c468d00000004080, segment 70320128 1 3 0xd994000000323b000000074000000004380]),
  (115,[segment 25142786 15 1 0xc214bfd30123462ff4c048b14bfd30122442ff4c04870cbfd30121412ff4c0480fcbfd3011f3d2ff4c0478ecbfd3011d392ff4c0470dcbfd3011b352ff4c0468d0bfd30119b32ff4c0464c8bfd30118b1, segment 70320128 1 3 0xd99000000031b3000000064000000004280]),
  (109,[segment 25764220 10 1 0x308431242f88b14c490be224431242f8870cc490be214231242f88304c490be203f31242f87cf4c490be1e3b31242f874e4c490be1c37, segment 27372187 0 3 0x36630000000c4980000001280, segment 70320128 0 3 0x36e40000000c6a00000001380]),
  (107,[segment 26567968 13 1 0xc210cab290214232aca408304cab290204032aca407efccab2901f3e32aca407af4cab2901e3c32aca4076eccab2901d3a32aca4072e4cab2901c3832aca406edccab2901b36, segment 27458780 0 3 0x36620000000c2300000000582, segment 70320128 0 3 0x36620000000c2300000000582])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb0_504 : Block grid 0 10 504 512 936 :=
  intervalBlock 0 504 b0_504 (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem band0 : Block grid 0 10 0 512 30458 :=
  (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb0_000 cb0_008) (EHP.Certificates.SexticBands.join cb0_016 cb0_024)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb0_032 cb0_040) (EHP.Certificates.SexticBands.join cb0_048 cb0_056))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb0_064 cb0_072) (EHP.Certificates.SexticBands.join cb0_080 cb0_088)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb0_096 cb0_104) (EHP.Certificates.SexticBands.join cb0_112 cb0_120)))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb0_128 cb0_136) (EHP.Certificates.SexticBands.join cb0_144 cb0_152)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb0_160 cb0_168) (EHP.Certificates.SexticBands.join cb0_176 cb0_184))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb0_192 cb0_200) (EHP.Certificates.SexticBands.join cb0_208 cb0_216)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb0_224 cb0_232) (EHP.Certificates.SexticBands.join cb0_240 cb0_248))))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb0_256 cb0_264) (EHP.Certificates.SexticBands.join cb0_272 cb0_280)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb0_288 cb0_296) (EHP.Certificates.SexticBands.join cb0_304 cb0_312))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb0_320 cb0_328) (EHP.Certificates.SexticBands.join cb0_336 cb0_344)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb0_352 cb0_360) (EHP.Certificates.SexticBands.join cb0_368 cb0_376)))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb0_384 cb0_392) (EHP.Certificates.SexticBands.join cb0_400 cb0_408)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb0_416 cb0_424) (EHP.Certificates.SexticBands.join cb0_432 cb0_440))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb0_448 cb0_456) (EHP.Certificates.SexticBands.join cb0_464 cb0_472)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb0_480 cb0_488) (EHP.Certificates.SexticBands.join cb0_496 cb0_504))))))

def b10_000 : List (ℕ × List Piece) := [
  (105,[segment 25772378 16 1 0x308931282b48508c4a0ad20c131282b48100c4a0ad1fbf31282b47cf8c4a0ad1ebd31282b478f0c4a0ad1dbb31282b474e8c4a0ad1cb931282b470e0c4a0ad1bb731282b46cd8c4a0ad1ab531282b468d0c4a0ad19b3, segment 70320128 0 3 0x376d0000000d9880000003086]),
  (112,[segment 24756338 13 2 0x308a00000010400bce03922c52f380e48910bce03921c32f380e48508bce03920c02f380e47ef8bce0391ebc2f380e476e8bce0391cb82f380e46ed8bce0391ab52f380e468d00000004100, segment 26498072 1 3 0xd788000000308a000000012000000004180, segment 70320128 1 3 0xd988000000308b000000014000000004180]),
  (116,[segment 24430419 14 2 0xc23000000042002e98ea68d18ba63a9a2c52e98ea68910ba63a9a1c32e98ea68504ba63a9a03f2e98ea67cf4ba63a99e3b2e98ea674e4ba63a99c372e98ea66cd4ba63a99a342e98ea666cc0000004200, segment 26283358 1 3 0xd7880000003092000000022000000004380, segment 70320128 1 3 0xd9880000003093000000024000000004380]),
  (118,[segment 23887163 14 2 0xc23400000042802d8fa768f1cb63e9da3462d8fa768b14b63e9da2442d8fa768708b63e9da0c02d8fa767ef8b63e9d9ebc2d8fa7676e8b63e9d9cb82d8fa766ed8b63e9d9ab42d8fa7666cc0000004280, segment 26042020 1 3 0xd788000000309700000002c000000004480, segment 70320128 1 3 0xd7880000003099000000030000000004500]),
  (121,[segment 23834856 15 2 0x308e00000010e00b5d87423462d761d08b14b5d87422442d761d0870cb5d87421412d761d080fcb5d8741f3d2d761d078ecb5d8741d392d761d070dcb5d8741b352d761d068d0b5d87419b32d761d064c80000004380, segment 25811638 1 3 0xd788000000309c000000036000000004600, segment 70320128 1 3 0xd788000000309e00000003a000000004600]),
  (123,[segment 24325037 17 7 0xc03c000000470e00000011a34000000460c0000001162c000000450a00000011200b995d6a2442e6575a870cb995d6a1422e6575a8304b995d6a0402e6575a7efcb995d69f3e2e6575a7af4b995d69e3c2e6575a76ecb995d69d3a2e6575a72e4b995d69c382e6575a6edcb995d69b362e6575a6ad40000004480, segment 25532339 1 3 0xd78800000030a1000000040000000004700, segment 70320128 1 3 0xd78800000030a2000000042000000004700]),
  (124,[segment 23940868 14 4 0xc044000000480f00000011c3000000045802da9e088910b6a78221c32da9e088508b6a78220c12da9e088100b6a7821fbf2da9e087cf4b6a7821e3b2da9e0874e8b6a7821cb92da9e0870e0b6a7821bb72da9e086cd80000004580, segment 25230348 1 3 0xd58800000030a4000000046000000004800, segment 70320128 1 3 0xd78800000030a600000004a000000004800]),
  (125,[segment 23584616 13 4 0x301400000012644000000480d00000011800b3efb422c52cfbed08910b3efb421c32cfbed08508b3efb420c12cfbed08100b3efb41fbe2cfbed07af0b3efb41dba2cfbed072e4b3efb41c382cfbed06edc0000004600, segment 24907203 1 3 0xd58800000030a600000004a000000004880, segment 70320128 1 3 0xd58800000030a800000004e000000004900])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_000 : Block grid 10 10 0 8 944 :=
  intervalBlock 10 0 b10_000 (by decide +kernel)

def b10_008 : List (ℕ × List Piece) := [
  (127,[segment 23304386 15 3 0xc050000000498f00000011c00b1cc6122442c73184870cb1cc6121422c731848304b1cc6120402c731847efcb1cc611f3d2c7318478f0b1cc611dbb2c7318474e8b1cc611cb92c7318470e0b1cc611bb72c731846cd80000004700, segment 24515221 1 3 0xd58800000030a800000004e000000004980, segment 70320128 1 3 0xd58800000030aa000000052000000004980]),
  (130,[segment 22856657 16 3 0x2f9700000012c4400000048002b987a28b14ae61e8a2442b987a2870cae61e8a1422b987a28304ae61e8a0402b987a27ef8ae61e89ebc2b987a276ecae61e89d3a2b987a272e4ae61e89c382b987a26edcae61e89b362b987a26ad40000004800, segment 70320128 1 4 0x35ea0000000d38800000030aa000000052000000004a80]),
  (129,[segment 22218914 12 3 0x2f990000001304800000048802a611448b14a9845122442a61144870ca9845121422a611448300a984511fbe2a611447af0a984511dba2a6114472e4a984511c382a611446edc0000004880, segment 23642583 1 3 0xd384000000302b000000054000000004b00, segment 70320128 1 3 0xd38800000030ad000000058000000004b80]),
  (130,[segment 22030805 15 3 0xbe700000004d9400000012600a814eaa2c52a053aa8910a814eaa1c32a053aa8508a814eaa0c12a053aa8100a814ea9fbf2a053aa7cf8a814ea9ebd2a053aa78f0a814ea9dbb2a053aa74e8a814ea9cb92a053aa70e00000004980, segment 70320128 1 3 0xd184000000302c000000056000000004c00]),
  (131,[segment 21588058 15 3 0xbc7c0000004f1600000012a00a4b42d22c5292d0b48910a4b42d21c3292d0b48508a4b42d20c1292d0b48100a4b42d1fbf292d0b47cf8a4b42d1ebd292d0b478f0a4b42d1dbb292d0b474e8a4b42d1cb9292d0b470e00000004a80, segment 70320128 1 3 0xd184000000302d000000058000000004c80]),
  (131,[segment 21126443 14 3 0x2f210000001405c0000004b00284ba568b14a12e95a244284ba56870ca12e95a142284ba568304a12e95a040284ba567efca12e959f3e284ba567af4a12e959e3c284ba5676eca12e959d3a284ba5672e40000004b00, segment 22171107 1 3 0xcf800000002fae00000005a000000004d00, segment 70320128 1 3 0xd184000000303000000005e000000004d00]),
  (132,[segment 20590438 14 2 0xba640000004c002745ecc8b149d17b322442745ecc870c9d17b321422745ecc83049d17b320402745ecc7efc9d17b31f3e2745ecc7af49d17b31e3c2745ecc76ec9d17b31d3a2745ecc72e40000004c00, segment 21641292 1 3 0xcf800000002faf00000005c000000004d80, segment 70320128 1 3 0xcf800000002fb1000000060000000004e00]),
  (132,[segment 20146283 13 2 0x2e9a0000001320099b435a2c5266d0d6891099b435a1c3266d0d6850899b435a0c1266d0d6810099b4359fbf266d0d67cf899b4359ebd266d0d678f099b4359dbb266d0d674e80000004c80, segment 21094536 1 3 0xcd800000002faf00000005c000000004e00, segment 70320128 1 3 0xcd800000002fb1000000060000000004e80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_008 : Block grid 10 10 8 16 1042 :=
  intervalBlock 10 8 b10_008 (by decide +kernel)

def b10_016 : List (ℕ × List Piece) := [
  (132,[segment 19518498 12 2 0xb8700000004d80253a8448b1494ea112244253a844870c94ea112142253a844830494ea112040253a8447efc94ea111f3e253a8447af494ea111e3c253a84476ec0000004d80, segment 20514330 1 3 0xcb7c0000002f3000000005e000000004e80, segment 70320128 1 3 0xcd800000002fb1000000060000000004f00]),
  (133,[segment 19088364 12 2 0xb8740000004e0024687d88b1491a1f6224424687d8870c91a1f6214224687d8830491a1f6204024687d87efc91a1f61f3e24687d87af491a1f61e3c24687d876ec0000004e00, segment 19935047 1 3 0xcb7c0000002f3000000005e000000004f00, segment 70320128 1 3 0xcb7c0000002f32000000062000000004f80]),
  (133,[segment 18644191 11 2 0x2d9f00000013c008e3e6fa244238f9be870c8e3e6fa142238f9be83048e3e6fa040238f9be7efc8e3e6f9f3e238f9be7af48e3e6f9e3c238f9be76ec0000004f00, segment 70320128 1 3 0xc9780000002eb1000000060000000004f80]),
  (133,[segment 18167629 10 2 0xb6800000004f8022a6e9a89108a9ba6a1c322a6e9a85088a9ba6a0c122a6e9a81008a9ba69fbf22a6e9a7cf88a9ba69ebd22a6e9a78f00000004f80, segment 70320128 1 3 0xc7780000002eb1000000060000000005000]),
  (132,[segment 17496866 9 2 0x2d2100000014000857d912244215f644870c857d912142215f6448304857d912040215f6447efc857d911f3e215f6447af40000005000, segment 18073725 1 3 0xc5740000002e32000000162000000005000, segment 70320128 1 3 0xc7740000002e32000000162000000005080]),
  (134,[segment 17417380 10 2 0xb28c0000005100213894881000000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc0000005100, segment 70320128 1 3 0xc5740000002e33000000164000000005100]),
  (134,[segment 17526348 9 2 0x2ca4000000146000000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c00000005180, segment 70320128 1 3 0xc3740000002e35000000168000000005180]),
  (135,[segment 17575243 10 2 0xb094000000520000000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc0000005200, segment 70320128 1 3 0xc3700000002db600000016a000000005200])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_016 : Block grid 10 10 16 24 1066 :=
  intervalBlock 10 16 b10_016 (by decide +kernel)

def b10_024 : List (ℕ × List Piece) := [
  (136,[segment 17671985 10 2 0xae9c0000005300000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c00000005300, segment 70320128 1 3 0xc1700000002db800000016e000000005300]),
  (137,[segment 17737122 10 2 0xaea00000005380000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c00000005380, segment 70320128 1 3 0xc1700000002db9000000170000000005380]),
  (137,[segment 17678382 10 2 0xaca40000005400000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c00000005400, segment 70320128 1 3 0xbf6c0000002d3b000000174000000005400]),
  (137,[segment 17648403 10 2 0xaaa80000005480000000172e40000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c40000005480, segment 70320128 1 3 0xbd6c0000002d3c000000176000000005480]),
  (137,[segment 17635137 10 2 0xa8ac0000005500000000172e40000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c40000005500, segment 70320128 1 3 0xbb680000002cbd000000178000000005500]),
  (138,[segment 17363868 11 2 0x29ac000000156000000005d3a000000172e40000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c40000005580, segment 18040739 1 3 0xbb680000002cbe00000017a000000005580, segment 70320128 1 3 0xbb680000002cbf00000017c000000005580]),
  (138,[segment 17289910 11 2 0x292d000000158000000005d3a000000172e40000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c40000005600, segment 17950773 1 3 0xb9640000002c3f00000017c000000005600, segment 70320128 1 3 0xb9640000002c4000000017e000000005600]),
  (135,[segment 17157901 8 2 0xa2b80000005680000000174e80000005cb9000000170e00000005bb700000016cd80000005ab5000000168d00000005680, segment 17836069 1 2 0x2c4000000017e000000005680, segment 70320128 1 2 0x2c41000000180000000005680])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_024 : Block grid 10 10 24 32 1095 :=
  intervalBlock 10 24 b10_024 (by decide +kernel)

def b10_032 : List (ℕ × List Piece) := [
  (135,[segment 16912264 6 2 0xa0bc0000005700000000174e80000005cb9000000170e00000005b35000000168cc0000005700, segment 17698582 1 2 0x2bc1000000180000000005700, segment 70320128 1 2 0x2bc2000000182000000005700]),
  (135,[segment 16619280 5 2 0x27b000000015e000000005dbb00000016ed80000005ab4000000166c80000005780, segment 17539764 1 2 0x2b42000000182000000005780, segment 70320128 1 2 0x2bc2000000182000000005780]),
  (136,[segment 16435079 6 2 0x9cc40000005800000000176ec0000005d3a00000016ed80000005ab4000000166c80000005800, segment 17360683 1 2 0x2b43000000184000000005800, segment 70320128 1 2 0x2b43000000184000000005800]),
  (136,[segment 15865542 4 2 0x9ac80000005880000000172e00000005bb5000000168c80000005880, segment 17161356 1 2 0x2ac3000000184000000005880, segment 70320128 1 2 0x2ac4000000186000000005880]),
  (135,[segment 15992224 5 2 0x2632000000162000000005cb800000016ed80000005ab4000000166c80000005880, segment 16948690 1 2 0x2a44000000186000000005880, segment 70320128 1 2 0x2a44000000186000000005880]),
  (135,[segment 15348587 4 2 0x96cc0000005900000000174e40000005c3600000016acc0000005900, segment 16722458 1 2 0x29c4000000186000000005900, segment 70320128 1 2 0x2a45000000188000000005900]),
  (135,[segment 15050769 3 4 0x664c0000001972c0000002534000000166000000005cb800000016ed00000005980, segment 16479594 1 2 0x2945000000188000000005980, segment 70320128 1 2 0x29c5000000188000000005980]),
  (134,[segment 14726174 3 4 0x65cb0000001952800000024b5000000068000000005cb800000016ed00000005980, segment 16220832 1 2 0x28c5000000188000000005980, segment 70320128 1 2 0x294600000018a000000005980])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_032 : Block grid 10 10 32 40 1081 :=
  intervalBlock 10 32 b10_032 (by decide +kernel)

def b10_040 : List (ℕ × List Piece) := [
  (135,[segment 13858393 3 3 0x1952000000023b600000006a000000005dba000000172d40000005a00, segment 15948824 1 3 0x1a5440000006845000000188000000005a00, segment 70320128 1 2 0x68c600000018a000000005a00]),
  (134,[segment 13448375 3 3 0x1931c000000633600000006a000000005dba000000172d40000005a00, segment 15661536 1 3 0x1a34000000067c5000000188000000005a00, segment 70320128 1 2 0x684600000018a000000005a00]),
  (133,[segment 13562778 3 3 0x1911c000000633700000006c000000005dba000000172d40000005a00, segment 15343534 1 2 0x67c5000000188000000005a00, segment 70320128 1 2 0x684600000018a000000005a00]),
  (134,[segment 12363802 3 4 0x644800000018f1800000062b800000006e000000005e3b000000174d80000005a80, segment 14920835 1 3 0x19f3800000066c5000000188000000005a80, segment 70320128 1 2 0x67c600000018a000000005a80]),
  (131,[segment 11689789 2 3 0x63c5000000188e00000001b80000000174d80000005a80, segment 14388404 1 2 0x6644000000186000000005a80, segment 70320128 1 2 0x674600000018a000000005a80]),
  (130,[segment 10971292 2 3 0x6345000000188e40000001c00000000174d80000005a80, segment 13917072 1 2 0x65c4000000186000000005a80, segment 70320128 1 2 0x664600000018a000000005a80]),
  (130,[segment 10973766 3 3 0x18b1000000061b9000000070000000005dba000000172d80000005a80, segment 13559300 1 3 0x1972c0000006544000000186000000005a80, segment 70320128 1 2 0x65c600000018a000000005a80]),
  (128,[segment 10207149 2 3 0x6243000000184e80000001c80000000174d80000005a80, segment 13087339 1 2 0x64c3000000184000000005a80, segment 70320128 1 2 0x6545000000188000000005a80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_040 : Block grid 10 10 40 48 1055 :=
  intervalBlock 10 40 b10_040 (by decide +kernel)

def b10_048 : List (ℕ × List Piece) := [
  (127,[segment 9379281 2 3 0x61c2000000182e80000001c80000000174d80000005a80, segment 12394408 1 3 0x1912000000063c3000000184000000005a80, segment 70320128 1 2 0x64c5000000188000000005a80]),
  (125,[segment 8480442 2 2 0x182e80000001c80000000174d80000005a80, segment 11836336 1 2 0x6342000000182000000005a80, segment 12106470 1 2 0x6444000000186000000005a80, segment 70320128 1 2 0x6444000000186000000005a80]),
  (124,[segment 8469197 2 3 0x60c000000017ee00000001b80000000172d80000005a80, segment 11584960 1 2 0x62c1000000180000000005a80, segment 70320128 1 2 0x63c4000000186000000005a80]),
  (121,[segment 7484695 2 2 0x17cdc0000001b00000000172d80000005a80, segment 10598965 1 2 0x61c000000017e000000005a80, segment 70320128 1 1 0x184000000005a80]),
  (122,[segment 7451820 3 3 0x17ef80000005eb600000016a000000005d3a000000170d80000005a80, segment 10423000 1 2 0x61c000000017e000000005a80, segment 70320128 1 2 0x6242000000182000000005a80]),
  (120,[segment 6353159 2 3 0x5f3d000000178d80000005a80000000170d80000005a80, segment 9116269 1 2 0x60bf00000017c000000005a80, segment 70320128 1 2 0x6141000000180000000005a80]),
  (118,[segment 6293182 2 3 0x5ebc000000176d40000005a0000000016ed40000005a00, segment 8998849 1 2 0x603e00000017a000000005a00, segment 70320128 1 2 0x60c000000017e000000005a00]),
  (117,[segment 6215977 2 3 0x5e3b000000174d40000005a0000000016ed40000005a00, segment 8853673 1 2 0x5fbd000000178000000005a00, segment 70320128 1 1 0x17e000000005a00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_048 : Block grid 10 10 48 56 974 :=
  intervalBlock 10 48 b10_048 (by decide +kernel)

def b10_056 : List (ℕ × List Piece) := [
  (115,[segment 6122225 2 3 0x5dba000000172d0000000598000000016cd00000005980, segment 8666248 1 2 0x5f3d000000178000000005980, segment 70320128 1 1 0x17c000000005980]),
  (113,[segment 4818532 2 3 0x5d3a000000170d0000000598000000016cd00000005980, segment 7040522 1 2 0x5e3b000000174000000005980, segment 7879023 1 1 0x178000000005980, segment 70320128 1 1 0x178000000005980]),
  (110,[segment 5882830 2 3 0x5cb900000016ecc0000005900000000168cc0000005900, segment 7710317 1 1 0x174000000005900, segment 70320128 1 1 0x178000000005900]),
  (109,[segment 3107402 2 2 0x16ccc000000590000000016acc0000005900, segment 5737302 1 2 0x5cb800000016e000000005900, segment 6765489 1 1 0x172000000005900, segment 70320128 1 1 0x174000000005900]),
  (106,[segment 4311329 2 2 0x16ac80000005880000000166c80000005880, segment 6601668 1 1 0x16e000000005880, segment 70320128 1 1 0x172000000005880]),
  (104,[segment 4060674 2 2 0x168c40000005800000000164c40000005800, segment 6415697 1 1 0x16c000000005800, segment 70320128 1 1 0x170000000005800]),
  (102,[segment 3778569 2 2 0x166c00000005780000000162c00000005780, segment 5135685 1 1 0x16a000000005780, segment 6222162 1 1 0x16c000000005780, segment 70320128 1 1 0x16e000000005780]),
  (99,[segment 3453786 2 2 0x162bc0000005700000000160bc0000005700, segment 6018844 1 1 0x166000000005700, segment 70320128 1 1 0x16a000000005700])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_056 : Block grid 10 10 56 64 858 :=
  intervalBlock 10 56 b10_056 (by decide +kernel)

def b10_064 : List (ℕ × List Piece) := [
  (97,[segment 3075576 2 2 0x160b8000000568000000015eb80000005680, segment 4596489 1 1 0x164000000005680, segment 5805761 1 1 0x166000000005680, segment 70320128 1 1 0x168000000005680]),
  (95,[segment 2628161 2 2 0x15eb4000000560000000015cb40000005600, segment 4262571 1 2 0x58b1000000160000000005600, segment 5575630 1 1 0x164000000005600, segment 70320128 1 1 0x166000000005600]),
  (93,[segment 3860174 2 3 0x57af00000015cb0000000558000000015ab40000005580, segment 5308324 1 1 0x160000000005580, segment 70320128 1 1 0x162000000005580]),
  (90,[segment 3364508 2 3 0x56ad000000158ac0000005500000000158b00000005500, segment 4979122 1 1 0x15c000000005500, segment 70320128 1 1 0x160000000005500]),
  (87,[segment 2737514 1 3 0x158b000000055aa000000152000000005480, segment 4552662 1 1 0x158000000005480, segment 70320128 1 1 0x15c000000005480]),
  (84,[segment 1930314 1 2 0x5529000000150000000005400, segment 3985053 1 1 0x154000000005400, segment 70320128 1 1 0x158000000005400]),
  (82,[segment 3213668 2 3 0x54a90000001509c0000005300000000150a00000005300, segment 5138567 1 1 0x154000000005300, segment 70320128 1 1 0x156000000005300]),
  (78,[segment 2157108 1 2 0x53a600000014a000000005280, segment 4432088 1 1 0x14e000000005280, segment 70320128 1 1 0x152000000005280])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_064 : Block grid 10 10 64 72 706 :=
  intervalBlock 10 64 b10_064 (by decide +kernel)

def b10_072 : List (ℕ × List Piece) := [
  (76,[segment 3382093 2 3 0x532600000014a90000000518000000014a940000005180, segment 5567993 1 1 0x14e000000005180, segment 70320128 1 1 0x150000000005180]),
  (72,[segment 1842622 1 2 0x5223000000144000000005100, segment 4536360 1 1 0x148000000005100, segment 70320128 1 1 0x14c000000005100]),
  (69,[segment 2891940 2 2 0x144840000005000000000144880000005000, segment 5613058 1 1 0x146000000005000, segment 70320128 1 1 0x148000000005000]),
  (66,[segment 6594157 2 3 0x50a10000001407c0000004f0000000013e7c0000004f00, segment 70320128 1 1 0x144000000004f00]),
  (61,[segment 4542885 1 3 0x13e7c0000004f1d000000138000000004e00, segment 7455670 1 1 0x13e000000004e00, segment 70320128 1 1 0x142000000004e00]),
  (58,[segment 8154961 2 3 0x4e9d0000001386c0000004d000000001366c0000004d00, segment 70320128 1 1 0x13c000000004d00]),
  (54,[segment 8574576 2 3 0x4d9b000000134640000004c00000000132640000004c00, segment 70320128 1 1 0x138000000004c00]),
  (48,[segment 3910911 1 2 0x4c1700000012c000000004b00, segment 8392654 1 1 0x130000000004b00, segment 70320128 1 1 0x132000000004b00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_072 : Block grid 10 10 72 80 504 :=
  intervalBlock 10 72 b10_072 (by decide +kernel)

def b10_080 : List (ℕ × List Piece) := [
  (44,[segment 6836311 1 3 0x12c580000004a95000000128000000004a00, segment 70320128 1 1 0x12c000000004a00]),
  (38,[segment 8479583 1 3 0x1264c0000004912000000122000000004880, segment 70320128 1 1 0x126000000004880]),
  (31,[segment 7284287 1 2 0x478f00000011c000000004700, segment 70320128 1 1 0x11e000000004700]),
  (24,[segment 6309100 2 2 0x1162c00000045000000001162c0000004500, segment 70320128 0 2 0x6aa00000004580]),
  (11,[segment 70320128 1 2 0x4285000000108000000004200]),
  (0,[segment 70320128 0 0 0x0]),
  (8,[segment 167444 2 1 0x1b310051c2868d001470a19b3, segment 70320128 0 1 0x1bb0]),
  (18,[segment 719112 2 1 0x1d2d015f2106ad0057c8419b2, segment 70320128 0 1 0x1daa])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_080 : Block grid 10 10 80 88 174 :=
  intervalBlock 10 80 b10_080 (by decide +kernel)

def b10_088 : List (ℕ × List Piece) := [
  (24,[segment 1294707 2 1 0x1e2a02782e66acc09e0b99931, segment 70320128 0 1 0x1ea6]),
  (31,[segment 1726680 3 1 0x7a9c0d2c6c1bb5034b1b068c40d2c6c182f, segment 2048592 0 2 0x82fc0000001f23, segment 2061153 0 2 0x82fc0000001f23, segment 70320128 0 2 0x82fc0000001f22]),
  (36,[segment 2374708 5 1 0x7e94121e1a1bb704878686cd4121e1a1a32048786862c0121e1a17af, segment 2666217 0 2 0x87040000002020, segment 70320128 0 2 0x87040000002020]),
  (40,[segment 2892800 5 1 0x808c1612001bb705848006cd016120019b1058480060bc161200172e, segment 70320128 0 2 0x8908000000209d]),
  (45,[segment 3339565 4 1 0x20a1065ea5a70d8197a969ab2065ea5a62bc197a96972d, segment 3843163 1 2 0x23430000000846c1d522d99b3, segment 70320128 0 2 0x8d0c000000211a]),
  (47,[segment 3893694 4 1 0x211f076d37c6ed41db4df1a32076d37c62bc1db4df172d, segment 4434566 0 2 0x8f100000002199, segment 70320128 0 2 0x91100000002198]),
  (51,[segment 4480599 6 1 0x219d088bcae6edc222f2b9b35088bcae68c8222f2b98af088bcae5cb4222f2b962c, segment 70320128 0 2 0x91140000002216]),
  (54,[segment 4741466 4 1 0x221c090b2b46ed0242cad19b0090b2b45eb4242cad162b, segment 5552493 0 3 0x254a000000093140000002215, segment 5571721 0 2 0x95140000002214, segment 70320128 0 2 0x95140000002213])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_088 : Block grid 10 10 88 96 328 :=
  intervalBlock 10 88 b10_088 (by decide +kernel)

def b10_096 : List (ℕ × List Piece) := [
  (56,[segment 5259112 4 1 0x221a0a07ed070dc281fb41b330a07ed064bc281fb4172c, segment 6115627 0 2 0x95180000002293, segment 70320128 0 2 0x97180000002291]),
  (60,[segment 5758876 5 1 0x8a642befce1c370afbf386ccc2befce192f0afbf385cb02befce15aa, segment 6658493 0 3 0x264c0000000971c0000002311, segment 70320128 0 2 0x991c000000230f]),
  (63,[segment 6492747 8 1 0x23170c6249670e03189259bb70c624966cd43189259a320c6249662bc318925972d0c6249658ac318925952a, segment 70320128 0 2 0x991c000000230e]),
  (65,[segment 6763607 5 1 0x8c58339a2b9c360ce68ae6ac8339a2b98ae0ce68ae5aac339a2b9529, segment 7746840 0 3 0x26cd00000009920000000238d, segment 70320128 0 2 0x9b20000000238c]),
  (67,[segment 7239241 5 1 0x8e54373b249c360dcec926ac8373b2498ae0dcec925aac373b249529, segment 8269237 0 2 0x9b20000000238b, segment 70320128 0 2 0x9d20000000238a]),
  (69,[segment 7660817 5 1 0x8e4c3a72889bb50e9ca2268c43a7288982d0e9ca2258a83a728894a8, segment 8783059 0 2 0x9d24000000240a, segment 70320128 0 2 0x9d240000002408]),
  (71,[segment 8164103 6 1 0x23920f9260e70dc3e49839b340f9260e66c03e498397ad0f9260e58a83e498394a8, segment 9304493 0 2 0x9d240000002408, segment 70320128 0 2 0x9f240000002407]),
  (74,[segment 8543761 6 1 0x2411104bc2270d8412f089ab2104bc2262b8412f0896ab104bc2254a4412f089427, segment 9811972 0 2 0x9f240000002406, segment 70320128 0 2 0x9f240000002405])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_096 : Block grid 10 10 96 104 525 :=
  intervalBlock 10 96 b10_096 (by decide +kernel)

def b10_104 : List (ℕ × List Piece) := [
  (75,[segment 8845246 5 1 0x9040437bdf1cb710def7c6ccc437bdf192f10def7c5cac437bdf1528, segment 10292201 0 2 0x9f280000002485, segment 70320128 0 2 0xa1280000002483]),
  (76,[segment 9184534 5 1 0x903c46128b1cb81184a2c6ed046128b19af1184a2c5cac46128b1528, segment 10757560 0 2 0x9f280000002484, segment 70320128 0 2 0xa1280000002482]),
  (80,[segment 9649565 6 1 0x248e1267b3a70d4499ece9a301267b3a5eb0499ece95a91267b3a509c499ece9325, segment 11271614 0 3 0x28d10000000a1280000002482, segment 70320128 0 2 0xa3280000002480]),
  (80,[segment 10164118 6 1 0x248d1362f2c70dc4d8bcb1b331362f2c64bc4d8bcb172b1362f2c54a04d8bcb13a6, segment 11741940 0 2 0xa1280000002481, segment 70320128 0 2 0xa3280000002480]),
  (81,[segment 10400284 5 1 0x92304f590e1cb713d64386ccc4f590e192e13d64385aa84f590e14a7, segment 12203848 0 2 0xa1280000002480, segment 70320128 0 2 0xa32c0000002500]),
  (83,[segment 10894992 6 1 0x248b14c7d2070d8531f481ab214c7d2062b8531f4816aa14c7d20529c531f481325, segment 12687862 1 2 0x28cb000000094000000004080, segment 70320128 0 2 0xa52c0000002500]),
  (86,[segment 11151198 6 1 0x248a1544ebc72dc5513af1b321544ebc62b45513af16291544ebc50985513af12a4, segment 13127685 1 3 0xa54800000028cb000000094000000004100, segment 70320128 1 2 0x294b000000094000000004200]),
  (87,[segment 11566667 6 1 0x2489160fc9672dc583f259b32160fc9662b4583f259629160fc965098583f2592a4, segment 13579065 1 3 0xa54800000028cb000000094000000004180, segment 70320128 1 2 0x294b000000094000000004280])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_104 : Block grid 10 10 104 112 648 :=
  intervalBlock 10 104 b10_104 (by decide +kernel)

def b10_112 : List (ℕ × List Piece) := [
  (88,[segment 12026741 7 1 0x92205bc1ba9cb816f06ea6ed45bc1ba9a3116f06ea60b45bc1ba962916f06ea50985bc1ba92a4, segment 14016735 1 3 0xa54800000028cb000000094000000004200, segment 70320128 1 2 0x294b000000094000000004300]),
  (89,[segment 12171762 6 1 0x248717373e470d85cdcf91ab117373e460b05cdcf915a817373e44e945cdcf91223, segment 14393809 1 3 0xa54800000028cb000000094000000004280, segment 14463945 1 2 0x294b000000094000000004400, segment 70320128 1 2 0x294b000000094000000004400]),
  (91,[segment 12499645 6 1 0x248617d757a72d85f5d5e9ab117d757a60b05f5d5e95a817d757a4e945f5d5e9223, segment 14855473 1 3 0xa54800000028cb000000094000000004380, segment 70320128 1 2 0x294b000000094000000004480]),
  (92,[segment 12800733 7 1 0x921861a96e9cb7186a5ba6cc861a96e98ad186a5ba58a461a96e942600000014a9061a96e91a2, segment 15273331 1 3 0xa54800000028cb000000094000000004400, segment 70320128 1 2 0x294b000000094000000004500]),
  (92,[segment 13526340 8 1 0x248519cca8872e46732a21c3619cca886ac86732a218ae19cca885aa86732a214a700000014c946732a21223, segment 15694077 1 2 0x28cb000000094000000004480, segment 70320128 1 2 0x294b000000094000000004580]),
  (93,[segment 13837256 8 1 0x24841a6479070e06991e41bb51a6479068c46991e4182d1a6479058a46991e4142600000014a9000000051a2, segment 16101801 1 2 0x28cb000000094000000004500, segment 70320128 1 2 0x294b000000094000000004600]),
  (94,[segment 14113479 8 1 0x24841aeb58e6ed46bad639a311aeb58e60b46bad6396291aeb58e509800000052a40000001468800000050a0, segment 16502109 1 2 0x28cb000000094000000004580, segment 70320128 1 2 0x294b000000094000000004680]),
  (96,[segment 14367033 8 1 0x24831b672726ed46d9c9c9a311b6727260b46d9c9c96290000001509800000052a300000014484000000501f, segment 16852670 1 3 0xa54800000028cb000000094000000004600, segment 70320128 1 2 0x294b000000094000000004780])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_112 : Block grid 10 10 112 120 735 :=
  intervalBlock 10 112 b10_112 (by decide +kernel)

def b10_120 : List (ℕ × List Piece) := [
  (97,[segment 14863137 8 1 0x24821c5964270dc7165909b331c5964264bc716590972b000000154a000000053a50000001488800000050a0, segment 17242759 1 3 0xa54800000028cb000000094000000004680, segment 70320128 1 2 0x294b000000094000000004800]),
  (98,[segment 14819626 7 1 0x90087110951c361c442546ac4711095182c000000156a000000053a400000014684000000501e, segment 17701214 2 2 0xa32c0000002500000000156ac0000004700, segment 70320128 1 2 0x294b000000094000000004880]),
  (98,[segment 15526831 8 1 0x24011d9d75e6cd07675d799b01d9d75e5eb000000055a90000001509400000052220000001427c0000004f1d, segment 18264914 1 3 0xa344000000284a000000092000000004780, segment 70320128 1 2 0x294b000000094000000004900]),
  (98,[segment 15618415 7 1 0x90047728b79bb51dca2de68c47728b7982d000000158a4000000542500000014884000000501e, segment 18786473 1 2 0x284a000000092000000004800, segment 70320128 1 2 0x28cb000000094000000004980]),
  (99,[segment 15659546 6 1 0x24011dde4346cc877790d18ad000000158a000000053a30000001447c0000004f1c, segment 19229947 1 2 0x284a000000092000000004880, segment 70320128 1 2 0x28ca000000092000000004a00]),
  (103,[segment 15251469 6 1 0x23811d1701a72d4745c069a2f00000015ca800000054a4000000146780000004e9a, segment 19632925 6 2 0x9f240000002400000000156ac000000552a000000152a4000000542800000014e9c0000004880, segment 19824616 1 2 0x28ca000000092000000004a80, segment 70320128 1 2 0x28ca000000092000000004a80]),
  (100,[segment 17350472 8 1 0x23802117e9066c800000058b000000015eb40000005629000000150940000005221000000140780000004280, segment 20245783 1 2 0x27c9000000090000000004980, segment 70320128 1 2 0x284a000000092000000004b00]),
  (101,[segment 17859684 7 1 0x8c0000000058b000000015eb40000005629000000150940000005221000000140780000004480, segment 20704735 1 2 0x27c9000000090000000004a00, segment 70320128 1 2 0x2849000000090000000004b80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_120 : Block grid 10 10 120 128 794 :=
  intervalBlock 10 120 b10_120 (by decide +kernel)

def b10_128 : List (ℕ × List Piece) := [
  (103,[segment 19041735 9 1 0x8c0000000058b1000000160c0000000572d000000158a800000054a700000014c9000000051a10000001407c0000004680, segment 21141397 1 2 0x27c9000000090000000004b00, segment 70320128 1 2 0x27c9000000090000000004c00]),
  (103,[segment 19542927 8 1 0x2280000000162c4000000572d000000158a800000054a700000014c9000000051a10000001407c0000004780, segment 21485095 1 2 0x274800000008e000000004b80, segment 70320128 1 2 0x27c800000008e000000004c80]),
  (104,[segment 20071515 10 1 0x2200000000160c000000057af00000015cb800000056ac000000156a800000054a700000014c9000000051a2000000142800000004880, segment 21799020 1 2 0x274800000008e000000004c00, segment 70320128 1 2 0x274800000008e000000004c80]),
  (103,[segment 20668307 9 1 0x880000000057af00000015cb8000000562b000000154a4000000542700000014c940000005223000000144840000004980, segment 22094550 1 2 0x26c700000008c000000004c00, segment 70320128 1 2 0x274700000008c000000004d00]),
  (103,[segment 21041254 9 1 0x8600000000572e00000015ab4000000562c000000154a4000000542700000014c940000005223000000144840000004a80, segment 22382062 1 2 0x264700000008c000000004c80, segment 70320128 1 2 0x26c700000008c000000004d00]),
  (103,[segment 21337422 8 1 0x210000000015ab4000000562c000000154a4000000542700000014c940000005223000000144840000004b80, segment 22670567 1 2 0x264600000008a000000004c80, segment 70320128 1 2 0x264600000008a000000004d00]),
  (103,[segment 21828399 8 1 0x210000000015ab4000000562c000000156ac00000054a800000014e9800000052a4000000146880000004c00, segment 22897824 1 2 0x25c5000000088000000004d00, segment 70320128 1 2 0x25c600000008a000000004d80]),
  (102,[segment 22223085 8 1 0x2080000000158b000000055ab000000154a800000054a90000001509c00000053250000001488c0000004c80, segment 23192690 1 2 0x2545000000088000000004d00, segment 70320128 1 2 0x2545000000088000000004d80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_128 : Block grid 10 10 128 136 824 :=
  intervalBlock 10 128 b10_128 (by decide +kernel)

def b10_136 : List (ℕ × List Piece) := [
  (102,[segment 22701865 10 1 0x2000000000156ac000000552a000000152a4000000542800000014e9c000000532600000014a9400000052240000001468c0000004d80, segment 23425675 1 2 0x24c4000000086000000004d80, segment 70320128 1 2 0x24c4000000086000000004d80]),
  (102,[segment 22988013 10 1 0x1f80000000154a800000054a9000000150a000000053a700000014c9800000052a50000001489000000051a3000000144880000004e00, segment 70320128 1 2 0x2443000000084000000004e00]),
  (102,[segment 23207926 9 2 0x5fbf00000007c0000000054a9000000150a000000053a700000014c9800000052a50000001489000000051a3000000144880000004e80, segment 70320128 1 2 0x63c3000000084000000004e80]),
  (102,[segment 23412332 9 2 0x5f3e00000007a0000000054a9000000150a000000053a700000014c9800000052a50000001489000000051a3000000144880000004f00, segment 70320128 1 2 0x6342000000082000000004f00]),
  (101,[segment 23574121 9 2 0x5ebd0000000780000000054a9000000150a000000053a700000014c9800000052a50000001489000000051a3000000144880000004f00, segment 70320128 1 2 0x62c1000000080000000004f00]),
  (101,[segment 23595591 9 2 0x5e3c0000000760000000054a9000000150a000000053a700000014c9800000052a50000001489000000051a3000000144880000004f80, segment 70320128 1 2 0x224000000007e000000004f80]),
  (101,[segment 23575415 8 2 0x176ec0000001d00000000152a4000000542800000014e9c000000532600000014a940000005223000000144880000005000, segment 24451442 1 2 0x21bf00000007c000000005000, segment 70320128 1 2 0x61bf00000007c000000005000]),
  (100,[segment 23904014 9 2 0x5d3a00000007200000000542800000014e9c000000532600000014a9400000052240000001468c0000005122000000142840000005000, segment 70320128 1 2 0x213e00000007a000000005000])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_136 : Block grid 10 10 136 144 811 :=
  intervalBlock 10 136 b10_136 (by decide +kernel)

def b10_144 : List (ℕ × List Piece) := [
  (99,[segment 23381253 6 2 0x172e40000001c00000000152a4000000542800000014e9c00000052a4000000146880000005080, segment 70320128 1 2 0x603d000000078000000005080]),
  (98,[segment 23185928 5 2 0x5c3800000006e0000000054a900000014e9800000052a4000000146880000005080, segment 70320128 1 2 0x5fbc000000076000000005080]),
  (97,[segment 22907571 5 2 0x5bb700000006c0000000054a9000000150a00000005325000000148880000005080, segment 24843205 1 2 0x1f3b000000074000000005080, segment 70320128 1 2 0x5f3b000000074000000005080]),
  (95,[segment 23237947 5 2 0x5b3600000006a00000000542800000014e9c00000052a4000000146880000005080, segment 70320128 1 2 0x5e39000000070000000005080]),
  (94,[segment 22017261 3 2 0x5ab40000000660000000053a600000014a8c0000005100, segment 24937141 1 2 0x5d3800000006e000000005100, segment 70320128 1 2 0x5db9000000070000000005100]),
  (93,[segment 22317507 4 3 0x5a34000000166cc0000001900000000150a000000053a700000014a8c0000005100, segment 70320128 1 2 0x5cb700000006c000000005100]),
  (91,[segment 20474431 3 2 0x59320000000620000000053a600000014a8c0000005100, segment 24860089 1 2 0x5bb5000000068000000005100, segment 70320128 1 2 0x5c3600000016a000000005100]),
  (89,[segment 21841392 4 2 0x162c0000000178000000014e9c0000005326000000148880000005080, segment 70320128 1 2 0x5b34000000066000000005080])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_144 : Block grid 10 10 144 152 756 :=
  intervalBlock 10 144 b10_144 (by decide +kernel)

def b10_152 : List (ℕ × List Piece) := [
  (88,[segment 20836868 3 2 0x582f00000005c000000005325000000148880000005080, segment 24807378 1 3 0x16ad40000005a32000000162000000005080, segment 70320128 1 2 0x5ab3000000164000000005080]),
  (86,[segment 20943564 3 3 0x15ebc000000572d0000000580000000052a4000000146880000005080, segment 24572430 1 2 0x59b1000000160000000005080, segment 70320128 1 2 0x5a32000000162000000005080]),
  (83,[segment 20985648 3 2 0x56ac000000056000000005223000000144840000005000, segment 70320128 1 2 0x58b000000015e000000005000]),
  (81,[segment 19315391 2 3 0x562c000000156a80000001480000000146840000005000, segment 24222018 1 2 0x57ae00000015a000000005000, segment 70320128 1 1 0x15e000000005000]),
  (78,[segment 19044455 2 3 0x552a000000152a00000001380000000144800000004f80, segment 24250697 1 2 0x56ac000000156000000004f80, segment 70320128 1 1 0x15a000000004f80]),
  (75,[segment 18595951 2 2 0x1509c0000001300000000142800000004f80, segment 23405545 1 1 0x154000000004f80, segment 70320128 1 1 0x156000000004f80]),
  (72,[segment 17905190 2 2 0x14c9400000012000000001407c0000004f00, segment 23276315 1 1 0x150000000004f00, segment 70320128 1 1 0x154000000004f00]),
  (69,[segment 16855753 2 2 0x1488c000000110000000013e780000004e80, segment 23014624 1 1 0x14c000000004e80, segment 70320128 1 1 0x150000000004e80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_152 : Block grid 10 10 152 160 632 :=
  intervalBlock 10 152 b10_152 (by decide +kernel)

def b10_160 : List (ℕ × List Piece) := [
  (67,[segment 15278084 2 2 0x14684000000100000000013c740000004e00, segment 22550768 1 2 0x5326000000148000000004e00, segment 70320128 1 1 0x14c000000004e00]),
  (64,[segment 16406249 2 2 0x1427c0000000f0000000013a700000004d80, segment 70320128 1 2 0x5224000000144000000004d80]),
  (60,[segment 17258980 2 2 0x13e740000000e00000000136680000004c80, segment 22588481 1 2 0x50a1000000140000000004c80, segment 70320128 1 1 0x142000000004c80]),
  (56,[segment 17709304 2 3 0x4e9d0000001386c0000000d00000000134680000004c00, segment 70320128 1 1 0x13c000000004c00]),
  (51,[segment 17534633 1 3 0x1366c0000004d19000000030000000004b00, segment 21078712 1 1 0x136000000004b00, segment 70320128 1 1 0x138000000004b00]),
  (46,[segment 16189913 1 2 0x4c1700000002c000000004a00, segment 20453610 1 1 0x130000000004a00, segment 70320128 1 1 0x132000000004a00]),
  (42,[segment 18103273 2 2 0x12a5000000009800000001264c0000004900, segment 70320128 1 1 0x12c000000004900]),
  (35,[segment 17693171 1 3 0x124480000004891000000020000000004780, segment 70320128 1 1 0x124000000004780])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_160 : Block grid 10 10 160 168 421 :=
  intervalBlock 10 160 b10_160 (by decide +kernel)

def b10_168 : List (ℕ × List Piece) := [
  (28,[segment 70320128 1 3 0x11c38000000468d000000118000000004600]),
  (17,[segment 70320128 1 2 0x440800000010e000000004380]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_168 : Block grid 10 10 168 176 45 :=
  intervalBlock 10 168 b10_168 (by decide +kernel)

def b10_176 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_176 : Block grid 10 10 176 184 0 :=
  intervalBlock 10 176 b10_176 (by decide +kernel)

def b10_184 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_184 : Block grid 10 10 184 192 0 :=
  intervalBlock 10 184 b10_184 (by decide +kernel)

def b10_192 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_192 : Block grid 10 10 192 200 0 :=
  intervalBlock 10 192 b10_192 (by decide +kernel)

def b10_200 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_200 : Block grid 10 10 200 208 0 :=
  intervalBlock 10 200 b10_200 (by decide +kernel)

def b10_208 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_208 : Block grid 10 10 208 216 0 :=
  intervalBlock 10 208 b10_208 (by decide +kernel)

def b10_216 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_216 : Block grid 10 10 216 224 0 :=
  intervalBlock 10 216 b10_216 (by decide +kernel)

def b10_224 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_224 : Block grid 10 10 224 232 0 :=
  intervalBlock 10 224 b10_224 (by decide +kernel)

def b10_232 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_232 : Block grid 10 10 232 240 0 :=
  intervalBlock 10 232 b10_232 (by decide +kernel)

def b10_240 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_240 : Block grid 10 10 240 248 0 :=
  intervalBlock 10 240 b10_240 (by decide +kernel)

def b10_248 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (1,[segment 70320128 0 1 0x102]),
  (0,[segment 70320128 0 0 0x0]),
  (3,[segment 70320128 1 2 0x4081000000100000000004000]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_248 : Block grid 10 10 248 256 4 :=
  intervalBlock 10 248 b10_248 (by decide +kernel)

def b10_256 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_256 : Block grid 10 10 256 264 0 :=
  intervalBlock 10 256 b10_256 (by decide +kernel)

def b10_264 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_264 : Block grid 10 10 264 272 0 :=
  intervalBlock 10 264 b10_264 (by decide +kernel)

def b10_272 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_272 : Block grid 10 10 272 280 0 :=
  intervalBlock 10 272 b10_272 (by decide +kernel)

def b10_280 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_280 : Block grid 10 10 280 288 0 :=
  intervalBlock 10 280 b10_280 (by decide +kernel)

def b10_288 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_288 : Block grid 10 10 288 296 0 :=
  intervalBlock 10 288 b10_288 (by decide +kernel)

def b10_296 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_296 : Block grid 10 10 296 304 0 :=
  intervalBlock 10 296 b10_296 (by decide +kernel)

def b10_304 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_304 : Block grid 10 10 304 312 0 :=
  intervalBlock 10 304 b10_304 (by decide +kernel)

def b10_312 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_312 : Block grid 10 10 312 320 0 :=
  intervalBlock 10 312 b10_312 (by decide +kernel)

def b10_320 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_320 : Block grid 10 10 320 328 0 :=
  intervalBlock 10 320 b10_320 (by decide +kernel)

def b10_328 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_328 : Block grid 10 10 328 336 0 :=
  intervalBlock 10 328 b10_328 (by decide +kernel)

def b10_336 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (15,[segment 70320128 1 2 0x438700000010c000000004300]),
  (26,[segment 70320128 1 3 0x11a34000000460c000000116000000004580])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_336 : Block grid 10 10 336 344 41 :=
  intervalBlock 10 336 b10_336 (by decide +kernel)

def b10_344 : List (ℕ × List Piece) := [
  (33,[segment 70320128 1 3 0x12244000000480f00000011c000000004700]),
  (39,[segment 18586734 2 3 0x4a14000000126480000000880000000122440000004800, segment 70320128 1 1 0x12a000000004800]),
  (44,[segment 19589420 2 3 0x4b9700000012c540000000a000000001264c0000004900, segment 70320128 1 1 0x130000000004900]),
  (48,[segment 16892738 2 3 0x4c990000001305c0000000b0000000012c580000004a00, segment 70320128 1 1 0x134000000004a00]),
  (52,[segment 16492836 2 3 0x4d9b000000134640000000c00000000130600000004b00, segment 70320128 1 1 0x138000000004b00]),
  (56,[segment 15648137 2 2 0x13a6c0000000d00000000132600000004b80, segment 20323580 1 2 0x4f9f00000013c000000004b80, segment 70320128 1 1 0x13e000000004b80]),
  (60,[segment 17160876 3 2 0x4f9d000000038000000004d9b000000134640000004c00, segment 70320128 1 2 0x5121000000140000000004c00]),
  (61,[segment 18051694 2 2 0x1407c0000000f00000000136680000004c80, segment 70320128 1 1 0x144000000004c80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_344 : Block grid 10 10 344 352 393 :=
  intervalBlock 10 344 b10_344 (by decide +kernel)

def b10_352 : List (ℕ × List Piece) := [
  (64,[segment 18566707 2 2 0x1448400000010000000001386c0000004d00, segment 70320128 1 1 0x148000000004d00]),
  (68,[segment 17082554 3 2 0x5223000000044000000004f9f00000013a700000004d80, segment 70320128 1 2 0x53a600000014a000000004d80]),
  (68,[segment 18939602 2 2 0x14a90000000118000000013a700000004d80, segment 70320128 1 1 0x14e000000004d80]),
  (72,[segment 17434483 2 2 0x14e98000000128000000013e740000004e00, segment 21832642 1 2 0x55a9000000150000000004e00, segment 70320128 1 1 0x154000000004e00]),
  (72,[segment 18816876 2 2 0x152a4000000138000000013c740000004e00, segment 22110278 1 1 0x154000000004e00, segment 70320128 1 1 0x156000000004e00]),
  (76,[segment 19771395 4 2 0x154a4000000140000000014284000000502000000013c740000004e00, segment 70320128 1 2 0x572c000000156000000004e00]),
  (75,[segment 19502394 2 1 0x150000000013e740000004e00, segment 22189448 1 1 0x5a000000004e00, segment 70320128 1 1 0x15a000000004e00]),
  (77,[segment 20102228 3 1 0x5600000000501f00000013c740000004e00, segment 22106713 1 2 0x58af00000005c000000004e00, segment 70320128 1 1 0x5e000000004e00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_352 : Block grid 10 10 352 360 572 :=
  intervalBlock 10 352 b10_352 (by decide +kernel)

def b10_360 : List (ℕ × List Piece) := [
  (81,[segment 20505761 4 2 0x15cb4000000160000000014488000000501f00000013c740000004e00, segment 70320128 1 2 0x59b1000000060000000004e00]),
  (82,[segment 20763486 5 2 0x57af00000005c00000000512200000014284000000502000000013c740000004e00, segment 70320128 1 2 0x5a32000000062000000004e00]),
  (84,[segment 20379094 5 2 0x583000000005e0000000051a300000014488000000501f00000013c740000004e00, segment 21774950 1 2 0x5b33000000064000000004e00, segment 70320128 1 2 0x5b34000000066000000004e00]),
  (85,[segment 20522034 5 2 0x58b10000000600000000051a300000014488000000501f00000013c740000004e00, segment 70320128 1 2 0x5bb5000000068000000004e00]),
  (86,[segment 20946831 8 2 0x164c800000018800000001448800000050a1000000140800000004f9f00000013c780000004e9d000000138700000004d80, segment 70320128 1 2 0x1cb600000006a000000004d80]),
  (87,[segment 20761422 8 2 0x166cc00000019000000001448800000050a1000000140800000004f9f00000013c780000004e9d000000138700000004d80, segment 70320128 1 2 0x1d3700000006c000000004d80]),
  (87,[segment 20504323 8 1 0x1a000000001468c000000512200000014284000000502000000013e7c0000004f1e00000013a740000004d00, segment 21022496 1 2 0x5db800000006e000000004d00, segment 70320128 1 2 0x5db800000006e000000004d00]),
  (87,[segment 20257782 8 1 0x1a800000001468c000000512200000014284000000502000000013e7c0000004f1e00000013a740000004c80, segment 20799992 1 2 0x5e39000000070000000004c80, segment 70320128 1 2 0x5e39000000070000000004c80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_360 : Block grid 10 10 360 368 679 :=
  intervalBlock 10 360 b10_360 (by decide +kernel)

def b10_368 : List (ℕ × List Piece) := [
  (87,[segment 19989646 8 1 0x1b000000001489000000051a30000001448800000050a1000000140800000004f9f00000013c780000004c00, segment 70320128 1 2 0x5eba000000072000000004c00]),
  (87,[segment 19843151 8 2 0x16edc0000001b000000001489000000051a30000001448800000050a1000000140800000004f9f00000013c780000004b80, segment 70320128 1 2 0x5f3b000000074000000004b80]),
  (87,[segment 19382320 9 1 0x6e0000000052a50000001489000000051a30000001448800000050a1000000140800000004f9f00000013c780000004b00, segment 20021458 1 2 0x1fbb000000074000000004b00, segment 70320128 1 2 0x1fbb000000074000000004b00]),
  (87,[segment 19062212 9 1 0x700000000052a50000001489000000051a30000001448800000050a1000000140800000004f9f00000013c780000004a80, segment 19739712 1 2 0x203c000000076000000004a80, segment 70320128 1 2 0x203c000000076000000004a80]),
  (87,[segment 18463859 7 1 0x720000000053a700000014c9800000052a50000001468800000050a000000013e780000004980, segment 19423324 1 2 0x20bd000000078000000004a00, segment 70320128 1 2 0x20bd000000078000000004a80]),
  (88,[segment 18094972 8 1 0x1d0000000014e9c000000532600000014a9400000052240000001468800000050a000000013e780000004900, segment 19124251 1 2 0x213d000000078000000004a00, segment 70320128 1 2 0x213e00000007a000000004a80]),
  (89,[segment 17779851 10 1 0x1d80000000150a000000053a700000014c9800000052a50000001489000000051a2000000142800000004f9e00000013a740000004800, segment 18807380 1 2 0x21be00000007a000000004a00, segment 70320128 1 2 0x21be00000007a000000004a80]),
  (88,[segment 17050297 8 1 0x1d80000000152a400000053a600000014a9000000051a2000000142800000004f9e00000013a700000004700, segment 18453863 1 2 0x21be00000007a000000004980, segment 70320128 1 2 0x223f00000007c000000004a00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_368 : Block grid 10 10 368 376 700 :=
  intervalBlock 10 368 b10_368 (by decide +kernel)

def b10_376 : List (ℕ × List Piece) := [
  (88,[segment 16321526 8 1 0x1e00000000154a800000054a900000014e9800000052a3000000144800000004f9d0000001386c0000004580, segment 18093771 1 2 0x223f00000007c000000004900, segment 70320128 1 2 0x223f00000007c000000004a00]),
  (88,[segment 15160770 7 1 0x7a0000000055aa000000152a000000053a500000014884000000501d000000138680000004380, segment 17647404 2 2 0x88fc0000001f0000000014a940000004880, segment 17774659 1 2 0x22c000000007e000000004980, segment 70320128 1 2 0x22c000000007e000000004980]),
  (89,[segment 13127485 6 1 0x1e811909e7a60b464279e962800000014e8c000000511d000000138600000004b95, segment 17198501 6 2 0x89000000001f8000000014c9800000052a50000001489000000051a3000000144880000004700, segment 70320128 1 2 0x234000000007e000000004980]),
  (85,[segment 13328428 5 1 0x7c0465b016172a0000001529800000052a1000000140700000004d98, segment 16861510 1 2 0x22c000000007e000000004700, segment 70320128 1 2 0x2341000000080000000004900]),
  (86,[segment 13077541 5 1 0x7c0463c61297ab18f184a549800000052a1000000140700000004d98, segment 16537610 1 3 0x8d1800000022c1000000080000000004700, segment 16645743 1 2 0x23c1000000080000000004880, segment 70320128 1 2 0x23c1000000080000000004880]),
  (88,[segment 13102513 6 1 0x1f8118fdb6262b863f6d896a900000015094000000522000000013e700000004d99, segment 16120998 4 2 0x8d04000000200000000014c9800000052a5000000148900000004680, segment 70320128 1 2 0x23c2000000082000000004880]),
  (87,[segment 12699536 6 1 0x1f821838f2062bc60e3c8172a1838f205294000000522000000013e700000004d99, segment 15784775 2 3 0x23c700000008d04000000200000000014a940000004680, segment 70320128 1 2 0x2442000000082000000004800]),
  (86,[segment 12582145 6 1 0x1f8217ffa0262b85ffe8096a9000000150940000005221000000140740000004e1a, segment 15360021 2 2 0x8f04000000200000000014c980000004600, segment 15445332 1 2 0x2442000000082000000004780, segment 70320128 1 2 0x2442000000082000000004780])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_376 : Block grid 10 10 376 384 697 :=
  intervalBlock 10 376 b10_376 (by decide +kernel)

def b10_384 : List (ℕ × List Piece) := [
  (86,[segment 12402803 6 1 0x200317a80e664c05ea03997ab17a80e6549800000052a2000000142780000004e9b, segment 14885540 3 2 0x23c200000008200000000532600000014a940000004580, segment 70320128 1 2 0x2442000000082000000004700]),
  (84,[segment 12180912 6 1 0x2003173bb6062b85ceed816a9173bb60509400000052220000001427c0000004f1c, segment 14428195 1 3 0x912000000023c2000000082000000004500, segment 70320128 1 2 0x2442000000082000000004680]),
  (82,[segment 11791635 6 1 0x2004167da2662b859f68996a9167da26509400000052220000001427c0000004f1d, segment 14000837 1 2 0x23c2000000082000000004480, segment 70320128 1 2 0x24c2000000082000000004600]),
  (82,[segment 11229570 6 1 0x2005156b30464c455acc1182b156b304549855acc112a20000001427c0000004f1d, segment 13588350 1 3 0x912000000023c2000000082000000004400, segment 70320128 1 2 0x24c3000000084000000004580]),
  (82,[segment 10936148 6 1 0x200514dbea866c4536faa182c14dbea8569c536faa1323000000144800000004f9e, segment 13144232 2 2 0x91080000002080191215054a80000004380, segment 13219765 1 2 0x24c3000000084000000004500, segment 70320128 1 2 0x24c3000000084000000004500]),
  (80,[segment 10703200 6 1 0x2086146a2c062b851a8b016a9146a2c0509451a8b01222000000142800000004f9e, segment 12734625 1 2 0x2442000000082000000004300, segment 70320128 1 2 0x24c3000000084000000004400]),
  (80,[segment 10348620 6 1 0x208713bd09866c84ef42618ad13bd09858a04ef42613a413bd0984684000000501f, segment 12312340 2 2 0x91080000002080177be2854a80000004280, segment 70320128 1 2 0x24c3000000084000000004380]),
  (78,[segment 9885721 5 1 0x82204b6c0c99b012db0325ea84b6c0c94a512db03248884b6c0c90a0, segment 11879613 1 2 0x2442000000082000000004200, segment 70320128 1 2 0x24c3000000084000000004300])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_384 : Block grid 10 10 384 392 654 :=
  intervalBlock 10 384 b10_384 (by decide +kernel)

def b10_392 : List (ℕ × List Piece) := [
  (77,[segment 9648986 5 1 0x8220499dad19b212676b462b4499dad162812676b44e90499dad11a1, segment 11395953 1 2 0x2442000000082000000004180, segment 70320128 1 2 0x24c2000000082000000004280]),
  (76,[segment 9436280 7 1 0x822447fe3c193211ff8f062b847fe3c16aa11ff8f0529847fe3c12a311ff8f0448447fe3c1020, segment 10928538 1 2 0x2442000000082000000004100, segment 70320128 1 2 0x2442000000082000000004180]),
  (73,[segment 8854152 5 1 0x8028438d4419b210e351062b8438d4416a910e35105094438d441222, segment 10422016 0 3 0x244800000008f080000002080, segment 70320128 0 2 0x91080000002080]),
  (73,[segment 8377566 5 1 0x802c3fea6f192e0ffa9bc5aa43fea6f14250ffa9bc48883fea6f10a0, segment 9916189 0 3 0x244800000008f080000002080, segment 70320128 0 2 0x91080000002080]),
  (71,[segment 8014907 5 1 0x80303d261d992f0f498765ca83d261d94a60f498764a8c3d261d9121, segment 9403277 0 2 0x8f080000002081, segment 70320128 0 2 0x91080000002080]),
  (68,[segment 7581483 4 1 0x200d0e75e5664bc39d795972a0e75e56529839d79592a3, segment 8888395 0 2 0x8d040000002003, segment 70320128 0 2 0x8f040000002001]),
  (68,[segment 7241943 5 1 0x803837406b99300dd01ae5eac37406b95270dd01ae4c9037406b91a2, segment 8396613 0 3 0x23c700000008d040000002004, segment 70320128 0 2 0x8f040000002003]),
  (64,[segment 6688164 4 1 0x1f8f0cc1b4864c03306d217ab0cc1b48549c3306d21324, segment 7872066 0 2 0x8b040000002006, segment 70320128 0 2 0x8d040000002004])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_392 : Block grid 10 10 392 400 570 :=
  intervalBlock 10 392 b10_392 (by decide +kernel)

def b10_400 : List (ℕ × List Piece) := [
  (63,[segment 6229401 4 1 0x1f910be1b3266c02f86cc97ab0be1b32549c2f86cc9324, segment 7356846 0 2 0x8b040000002007, segment 70320128 0 2 0x8d040000002006]),
  (60,[segment 5790225 4 1 0x1f120b0b42262b42c2d0896280b0b4224e942c2d089223, segment 6836912 0 2 0x89000000001f89, segment 70320128 0 2 0x8b000000001f88]),
  (59,[segment 5432853 5 1 0x7c4c29730a99310a5cc2a60b429730a96290a5cc2a509829730a92a4, segment 6289000 1 2 0x224000000007e2c2ffb34162c, segment 70320128 0 2 0x89000000001f89]),
  (56,[segment 5054876 5 1 0x7a502690ce193209a433862b82690ce16aa09a4338529c2690ce1325, segment 5782748 0 2 0x86fc0000001f0c, segment 70320128 0 2 0x88fc0000001f0b]),
  (54,[segment 4483056 4 1 0x1e96088cfe064c02233f817ab088cfe0549c2233f81325, segment 5236732 0 3 0x21c3000000084fc0000001f0e, segment 70320128 0 2 0x86fc0000001f0d]),
  (51,[segment 4057880 4 1 0x1e1707bd63062b81ef58c16aa07bd630529c1ef58c1325, segment 4703809 0 3 0x2142000000082f80000001e90, segment 70320128 0 2 0x84f80000001e8f]),
  (47,[segment 3506460 3 1 0x76641ac08e192f06b02385ca81ac08e14a7, segment 4165739 0 2 0x80f40000001e12, segment 70320128 0 2 0x82f80000001e91]),
  (45,[segment 3089769 4 1 0x1d1a05e4ad262c01792b497ab05e4ad254a01792b493a6, segment 3622763 0 3 0x204000000007ef40000001e14, segment 70320128 0 2 0x80f40000001e13])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_400 : Block grid 10 10 400 408 435 :=
  intervalBlock 10 400 b10_400 (by decide +kernel)

def b10_408 : List (ℕ × List Piece) := [
  (41,[segment 2655771 4 1 0x1c9c0510c3662c014430d97ac0510c3656a414430d9427, segment 3075453 0 2 0x7cf00000001d96, segment 70320128 0 2 0x7cf00000001d96]),
  (35,[segment 2159468 2 1 0x1c1e041e6d862b81079b616aa, segment 2523687 0 2 0x78ec0000001d19, segment 70320128 0 1 0x1d18]),
  (33,[segment 1736544 4 1 0x1ba0034fec060b80d3fb016ab034fec054a40d3fb01428, segment 70320128 0 2 0x76e40000001c1b]),
  (27,[segment 1207201 2 1 0x1aa2024d74260b40935d0962a, segment 1407041 0 2 0x72e00000001b9f, segment 70320128 0 2 0x72e00000001b9e]),
  (20,[segment 747358 2 1 0x19a5016cebc5eb405b3af162b, segment 70320128 0 1 0x1aa2]),
  (11,[segment 225666 1 1 0x60a401b8c1172c, segment 70320128 0 1 0x18a7]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_408 : Block grid 10 10 408 416 167 :=
  intervalBlock 10 408 b10_408 (by decide +kernel)

def b10_416 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_416 : Block grid 10 10 416 424 0 :=
  intervalBlock 10 416 b10_416 (by decide +kernel)

def b10_424 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (11,[segment 70320128 1 2 0x4285000000108000000004200]),
  (25,[segment 70320128 1 2 0x460c000000116000000004580]),
  (33,[segment 8762905 1 2 0x481000000011e000000004780, segment 70320128 1 1 0x120000000004780]),
  (40,[segment 11485468 1 2 0x4a13000000124000000004900, segment 70320128 1 1 0x128000000004900]),
  (47,[segment 10492001 2 2 0x12e580000004a8000000012c580000004a80, segment 70320128 1 1 0x130000000004a80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_424 : Block grid 10 10 424 432 156 :=
  intervalBlock 10 424 b10_424 (by decide +kernel)

def b10_432 : List (ℕ × List Piece) := [
  (52,[segment 12621033 2 3 0x4d1a000000132600000004b80000000130600000004b80, segment 70320128 1 1 0x136000000004b80]),
  (56,[segment 9322983 2 2 0x138680000004c800000001366c0000004c80, segment 13087047 1 1 0x13a000000004c80, segment 70320128 1 1 0x13c000000004c80]),
  (61,[segment 9614209 2 3 0x4f9f00000013c700000004d8000000013a740000004d80, segment 12836008 1 1 0x140000000004d80, segment 70320128 1 1 0x142000000004d80]),
  (65,[segment 9321782 2 3 0x50a1000000140780000004e8000000013e7c0000004e80, segment 12263312 1 1 0x144000000004e80, segment 70320128 1 1 0x146000000004e80]),
  (69,[segment 8692706 2 3 0x51a3000000144800000004f80000000142840000004f80, segment 11502240 1 1 0x148000000004f80, segment 70320128 1 1 0x14a000000004f80]),
  (73,[segment 7849042 2 3 0x52a50000001488800000050800000001468c0000005080, segment 10598046 1 1 0x14c000000005080, segment 70320128 1 1 0x14e000000005080]),
  (75,[segment 3627877 1 2 0x5324000000146000000005180, segment 6853531 1 1 0x14c000000005180, segment 9577628 1 1 0x14e000000005180, segment 70320128 1 1 0x152000000005180]),
  (79,[segment 5746618 2 2 0x14e94000000520000000014c940000005200, segment 10683714 1 1 0x152000000005200, segment 70320128 1 1 0x156000000005200])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_432 : Block grid 10 10 432 440 530 :=
  intervalBlock 10 432 b10_432 (by decide +kernel)

def b10_440 : List (ℕ × List Piece) := [
  (83,[segment 7267499 2 3 0x552a0000001529c0000005300000000150a00000005300, segment 70320128 1 1 0x156000000005300]),
  (87,[segment 8374115 3 3 0x158b000000055a800000014e0000000054a9000000150a00000005380, segment 70320128 1 1 0x15c000000005380]),
  (88,[segment 7099301 2 2 0x158a40000005400000000154a40000005400, segment 10890781 1 1 0x15c000000005400, segment 70320128 1 1 0x160000000005400]),
  (92,[segment 7945857 2 3 0x57af00000015cac0000005500000000158b00000005500, segment 70320128 1 1 0x160000000005500]),
  (94,[segment 6609657 2 2 0x15eb0000000558000000015ab00000005580, segment 10290730 1 1 0x162000000005580, segment 70320128 1 1 0x166000000005580]),
  (97,[segment 7265378 2 3 0x5932000000160b4000000560000000015cb40000005600, segment 10655698 1 1 0x166000000005600, segment 70320128 1 1 0x16a000000005600]),
  (99,[segment 7795785 2 2 0x164b8000000568000000015eb80000005680, segment 10956293 1 1 0x168000000005680, segment 70320128 1 1 0x16c000000005680]),
  (102,[segment 6390796 2 2 0x166bc0000005700000000162bc0000005700, segment 11208573 1 2 0x5bb700000016a000000005700, segment 70320128 1 1 0x16e000000005700])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_440 : Block grid 10 10 440 448 742 :=
  intervalBlock 10 440 b10_440 (by decide +kernel)

def b10_448 : List (ℕ × List Piece) := [
  (103,[segment 8584957 2 2 0x168c00000001780000000162bc0000005700, segment 12447824 1 1 0x16e000000005700, segment 70320128 1 1 0x172000000005700]),
  (107,[segment 8882940 2 3 0x5bb600000016ac40000001800000000164c00000005780, segment 12625685 1 2 0x5d39000000170000000005780, segment 70320128 1 1 0x174000000005780]),
  (109,[segment 7529972 2 3 0x5c3800000016ec80000001880000000166c40000005800, segment 11773707 1 2 0x5db9000000170000000005800, segment 12781007 1 1 0x176000000005800, segment 70320128 1 1 0x178000000005800]),
  (109,[segment 10711195 2 3 0x5d3a000000170cc0000001900000000164c40000005800, segment 13669241 1 1 0x176000000005800, segment 70320128 1 1 0x17a000000005800]),
  (113,[segment 9500702 2 4 0x176ec0000005d3a000000172d40000001a00000000168c80000005880, segment 13034366 1 2 0x5f3c000000176000000005880, segment 70320128 1 1 0x17c000000005880]),
  (115,[segment 9636142 2 3 0x5e3b000000174d80000001a8000000016acc0000005900, segment 13961153 1 2 0x5fbd000000178000000005900, segment 70320128 1 1 0x17e000000005900]),
  (116,[segment 9741726 2 2 0x178dc0000001b0000000016ccc0000005900, segment 14064451 1 2 0x603e00000017a000000005900, segment 70320128 1 1 0x180000000005900]),
  (117,[segment 11104381 2 2 0x17ae00000001b8000000016ccc0000005900, segment 15368888 1 2 0x614000000017e000000005900, segment 70320128 1 1 0x182000000005900])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_448 : Block grid 10 10 448 456 889 :=
  intervalBlock 10 448 b10_448 (by decide +kernel)

def b10_456 : List (ℕ × List Piece) := [
  (119,[segment 9872094 2 2 0x17ce40000001c00000000170d00000005980, segment 14954402 1 2 0x61bf00000017c000000005980, segment 15542015 1 1 0x184000000005980, segment 70320128 1 1 0x184000000005980]),
  (122,[segment 11162663 3 2 0x5fbb000000074000000005cb800000016ed00000005980, segment 15663428 1 3 0x18b140000006241000000180000000005980, segment 70320128 1 2 0x6343000000184000000005980]),
  (121,[segment 13342789 2 2 0x180f00000001d8000000016ed00000005980, segment 16671959 1 2 0x6342000000182000000005980, segment 70320128 1 1 0x188000000005980]),
  (124,[segment 13326704 3 2 0x60bd000000078000000005cb800000016ed00000005980, segment 16860527 1 2 0x63c3000000184000000005980, segment 70320128 1 2 0x64c5000000188000000005980]),
  (126,[segment 14242807 3 3 0x18910000000613e00000007a000000005cb800000016ed00000005980, segment 17603445 1 2 0x64c4000000186000000005980, segment 70320128 1 2 0x654600000018a000000005980]),
  (127,[segment 15069074 3 3 0x18b1400000061be00000007a000000005cb800000016ed00000005980, segment 18027013 1 2 0x6545000000188000000005980, segment 70320128 1 2 0x65c600000018a000000005980]),
  (128,[segment 15025707 3 2 0x623e00000007a000000005d39000000170d00000005980, segment 18310328 1 2 0x65c600000008a000000005980, segment 70320128 1 2 0x664700000018c000000005980]),
  (130,[segment 15778813 3 3 0x18d14000000623d000000078000000005d39000000170d00000005980, segment 18830627 1 2 0x66c700000008c000000005980, segment 70320128 1 2 0x674800000008e000000005980])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_456 : Block grid 10 10 456 464 997 :=
  intervalBlock 10 456 b10_456 (by decide +kernel)

def b10_464 : List (ℕ × List Piece) := [
  (131,[segment 16469260 3 4 0x644800000018f1800000062bd000000078000000005cb800000016ed00000005980, segment 19213823 1 2 0x674800000008e000000005980, segment 70320128 1 2 0x67c9000000090000000005980]),
  (132,[segment 16402921 3 3 0x1911c000000633c000000076000000005d39000000170d00000005980, segment 19585711 1 2 0x67c9000000090000000005980, segment 70320128 1 2 0x684b000000094000000005980]),
  (132,[segment 17695268 3 3 0x1931c000000633c000000076000000005cb800000016ecc0000005900, segment 70320128 1 2 0x684b000000094000000005900]),
  (134,[segment 17633323 3 3 0x1952000000063bb000000074000000005d3800000016ecc0000005900, segment 20297603 1 3 0x1a74c00000068cc000000096000000005900, segment 70320128 1 2 0x69cd000000098000000005900]),
  (135,[segment 18183387 3 3 0x19724000000243a000000072000000005d3800000016ecc0000005900, segment 20637289 1 2 0x69cd000000098000000005900, segment 70320128 1 2 0x6a4e00000009a000000005900]),
  (135,[segment 19209519 4 3 0x65ca000000092e40000001c00000000174e40000005c3600000016ac80000005880, segment 20948220 1 2 0x6a4e00000009a000000005880, segment 70320128 1 2 0x6acf00000009c000000005880]),
  (136,[segment 19503738 4 4 0x19b34000000664c000000096e00000001b80000000176ec0000005c3600000016ac80000005880, segment 21134853 1 2 0x6acf00000009c000000005880, segment 70320128 1 2 0x6acf00000009c000000005880]),
  (136,[segment 20162840 5 3 0x19b34000000263800000006e000000005d3a000000170dc0000005b34000000166c40000005800, segment 70320128 1 2 0x6b5000000009e000000005800])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_464 : Block grid 10 10 464 472 1071 :=
  intervalBlock 10 464 b10_464 (by decide +kernel)

def b10_472 : List (ℕ × List Piece) := [
  (137,[segment 20357938 6 3 0x674e00000009adc0000001b00000000174e80000005cb900000016ed80000005ab3000000164c40000005800, segment 70320128 1 2 0x2bd10000000a0000000005800]),
  (137,[segment 20848520 7 3 0x19f3c000000273600000006a000000005cb9000000170e00000005bb700000016cd40000005a33000000164c40000005780, segment 70320128 1 2 0x2c520000000a2000000005780]),
  (137,[segment 20744435 7 2 0x27b4000000066000000005cb9000000170e00000005bb600000016ad000000059b2000000162c00000005700, segment 70320128 1 2 0x2cd10000000a0000000005700]),
  (137,[segment 20949671 8 2 0xa0cc0000001900000000172e40000005c3800000016edc0000005b35000000168cc0000005931000000160c00000005680, segment 70320128 1 2 0x2d520000000a2000000005680]),
  (137,[segment 21113642 10 2 0xa2c80000001880000000172e40000005c3800000016edc0000005b3600000016ad40000005a34000000166c800000058b1000000160c00000005600, segment 70320128 1 2 0x2dd20000000a2000000005600]),
  (137,[segment 21245043 10 2 0xa4c40000001800000000172e40000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c40000005600, segment 70320128 1 2 0x2dd20000000a2000000005600]),
  (137,[segment 21290606 10 2 0xa6c00000001780000000172e40000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c40000005580, segment 70320128 1 2 0x2e520000000a2000000005580]),
  (137,[segment 21171319 11 2 0x29af00000005c000000005cb9000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c00000005500, segment 21944672 1 2 0x2ed20000000a2000000005500, segment 70320128 1 2 0x2ed40000000a6000000005500])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_472 : Block grid 10 10 472 480 1096 :=
  intervalBlock 10 472 b10_472 (by decide +kernel)

def b10_480 : List (ℕ × List Piece) := [
  (136,[segment 21243569 10 2 0xa8b40000001600000000172e40000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c40000005480, segment 21939370 1 2 0x2ed20000000a2000000005480, segment 70320128 1 2 0x2f540000000a6000000005480]),
  (136,[segment 21287423 10 2 0xaab00000001580000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c00000005400, segment 70320128 1 2 0x2f520000000a2000000005400]),
  (135,[segment 21302024 10 2 0xaca80000001480000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c00000005300, segment 70320128 1 2 0x2fd20000000a2000000005300]),
  (134,[segment 21288527 9 2 0x2ba9000000050000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c40000005280, segment 70320128 1 2 0x2fd20000000a2000000005280]),
  (133,[segment 21043521 9 2 0x2ba700000004c000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c40000005200, segment 21689421 1 2 0x2fd10000000a0000000005200, segment 70320128 1 2 0x30530000000a4000000005200]),
  (136,[segment 21035407 12 2 0xb0980000001280000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb80000005180, segment 70320128 1 3 0xc78400000030510000000a0000000005180]),
  (135,[segment 20892974 11 2 0x2ca4000000046000000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb80000005100, segment 70320128 1 3 0xc78400000030510000000a0000000005100]),
  (131,[segment 20597395 9 2 0x2ca3000000044000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c40000005000, segment 21198909 1 2 0x30d000000009e000000005000, segment 70320128 1 2 0x30d20000000a2000000005080])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_480 : Block grid 10 10 480 488 1076 :=
  intervalBlock 10 480 b10_480 (by decide +kernel)

def b10_488 : List (ℕ × List Piece) := [
  (130,[segment 20427487 8 2 0xb484000000100000000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c40000004f80, segment 20963964 1 2 0x30d000000009e000000004f80, segment 70320128 1 2 0x30d10000000a0000000005000]),
  (133,[segment 20345830 11 2 0x2da000000003e000000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc000000572e00000015ab40000004f00, segment 70320128 1 3 0xcb8c000000315000000009e000000004f00]),
  (129,[segment 20310772 9 2 0x2d9e00000003a009af57a214226bd5e883049af57a204026bd5e87efc9af57a1f3e26bd5e87af49af57a1e3c26bd5e876ec0000004e00, segment 20712054 1 2 0x315000000009e000000004e80, segment 70320128 1 2 0x31510000000a0000000004f00]),
  (129,[segment 20418144 9 2 0x2e1c000000136009bc730224426f1cc0870c9bc730214226f1cc083049bc730204026f1cc07efc9bc7301f3e26f1cc07af40000004d80, segment 21206825 1 2 0x31d10000000a0000000004e00, segment 70320128 1 2 0x31d40000000a6000000004e80]),
  (129,[segment 20655777 10 2 0xb86c0000000d002765d4289109d9750a1c32765d4285089d9750a0c12765d4281009d97509fbe2765d427af49d97509e3c2765d4276ec0000004c80, segment 21694801 1 2 0x31d20000000a2000000004e00, segment 70320128 1 2 0x32560000000aa000000004e00]),
  (132,[segment 21305141 14 2 0xba640000004c0028a2e6a8910a28b9aa1c328a2e6a8508a28b9aa0c128a2e6a8100a28b9a9fbf28a2e6a7cf8a28b9a9ebd28a2e6a78f0a28b9a9dbb28a2e6a74e8a28b9a9cb928a2e6a70e00000004c00, segment 70320128 1 3 0xcf9400000032550000000a8000000004d80]),
  (129,[segment 21469730 11 2 0x2e9700000012c00a3cd11224428f3444870ca3cd11214228f34448304a3cd11204028f34447ef8a3cd111ebc28f344476eca3cd111d3a28f344472e40000004b00, segment 22606852 1 2 0x32d70000000ac000000004d00, segment 70320128 1 2 0x335b0000000b4000000004d00]),
  (129,[segment 21830064 11 2 0x2f1600000012a00a68cd822c529a33608910a68cd821c329a33608508a68cd820c129a33608100a68cd81fbe29a33607af0a68cd81dbb29a336074e80000004a80, segment 23017713 1 2 0x335a0000000b2000000004c80, segment 23028972 1 2 0x33df0000000bc000000004c80, segment 70320128 1 2 0x33df0000000bc000000004d00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_488 : Block grid 10 10 488 496 1040 :=
  intervalBlock 10 488 b10_488 (by decide +kernel)

def b10_496 : List (ℕ × List Piece) := [
  (129,[segment 22204039 12 2 0xbc5000000049802a59d0e8910a96743a1c32a59d0e8508a96743a0c12a59d0e80fca967439f3d2a59d0e78eca967439d3a2a59d0e72e4a967439c382a59d0e6edc0000004980, segment 70320128 1 2 0x33dd0000000b8000000004c00]),
  (129,[segment 22394237 12 2 0xbc4800000048802ab6afa8b14aadabea2442ab6afa870caadabea1412ab6afa80fcaadabe9f3d2ab6afa78ecaadabe9d392ab6afa70e0aadabe9bb72ab6afa6cd80000004880, segment 23810267 1 2 0x34600000000be000000004b80, segment 70320128 1 2 0x34600000000be000000004b80]),
  (128,[segment 22879723 13 2 0x2f9100000012000ae8ef5a2c52ba3bd68910ae8ef5a1c32ba3bd68508ae8ef5a0c12ba3bd68100ae8ef59fbe2ba3bd67af0ae8ef59dba2ba3bd672e4ae8ef59c382ba3bd66edc0000004800, segment 70320128 1 2 0x34600000000be000000004b00]),
  (127,[segment 23000051 12 2 0xbe3c00000047002bde7e68b14af79f9a2442bde7e6870caf79f9a1422bde7e68300af79f99fbe2bde7e67af0af79f99dba2bde7e672e0af79f99bb72bde7e66cd80000004700, segment 24501686 1 2 0x34e00000000be000000004a00, segment 70320128 1 2 0x34e00000000be000000004a80]),
  (126,[segment 23164564 12 2 0xbe3400000046002c2ed288d18b0bb4a22c52c2ed288910b0bb4a21c32c2ed288504b0bb4a203f2c2ed287cf4b0bb4a1e3b2c2ed2874e4b0bb4a1c372c2ed286cd80000004600, segment 24839196 1 2 0x34e10000000c0000000004980, segment 70320128 1 2 0x35610000000c0000000004a00]),
  (126,[segment 23756610 14 2 0xc03000000045802d4fe848b14b53fa122442d4fe84870cb53fa121422d4fe848304b53fa1203f2d4fe847cf4b53fa11e3b2d4fe8474e4b53fa11c382d4fe846edcb53fa11b362d4fe846ad40000004580, segment 25141114 1 2 0x35610000000c0000000004900, segment 70320128 1 2 0x35610000000c0000000004900]),
  (124,[segment 23885847 13 2 0x300a00000011200b63c0ba2c52d8f02e8910b63c0ba1c32d8f02e8508b63c0ba0c02d8f02e7ef8b63c0b9ebc2d8f02e76e8b63c0b9cb82d8f02e6edcb63c0b9b362d8f02e6ad40000004480, segment 25425683 1 2 0x35610000000c0000000004800, segment 70320128 1 2 0x35610000000c0000000004880]),
  (123,[segment 23940138 12 2 0xc02000000043802da98548b14b6a61522442da98548708b6a61520c02da98547ef8b6a6151ebc2da985476e8b6a6151cb82da98546ed8b6a6151ab52da985468d00000004380, segment 25695589 1 2 0x35610000000c0000000004780, segment 70320128 1 2 0x35e10000000c0000000004780])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_496 : Block grid 10 10 496 504 1012 :=
  intervalBlock 10 496 b10_496 (by decide +kernel)

def b10_504 : List (ℕ × List Piece) := [
  (121,[segment 24154073 12 2 0xc01c00000003002e11fb28d18b847eca2c52e11fb28910b847eca1c22e11fb28300b847ec9fbe2e11fb27af0b847ec9dba2e11fb272e0b847ec9bb62e11fb26ad40000004280, segment 25936962 1 2 0x35610000000c0000000004680, segment 70320128 1 2 0x35e10000000c0000000004700]),
  (121,[segment 24575869 15 1 0xc200bb7fbea2c52edfefa8910bb7fbea1c32edfefa8508bb7fbea0c12edfefa80fcbb7fbe9f3d2edfefa78ecbb7fbe9d392edfefa70dcbb7fbe9b362edfefa6ad4bb7fbe9a342edfefa66cc0000004180, segment 70320128 1 2 0x35e20000000c2000000004600]),
  (119,[segment 24193207 14 1 0x30812e2516e8f1cb8945ba3462e2516e8b14b8945ba2442e2516e8708b8945ba0c02e2516e7ef8b8945b9ebc2e2516e76e8b8945b9cb82e2516e6ed8b8945b9ab42e2516e66ccb8945b9932, segment 26403458 1 2 0x35e20000000c2000000004500, segment 70320128 1 2 0x36620000000c2000000004500]),
  (117,[segment 24537356 13 1 0xc208bb348623462ecd2188b14bb348622442ecd2188708bb348620c02ecd2187ef8bb34861ebc2ecd21876e8bb34861cb82ecd2186ed8bb34861ab42ecd21866ccbb34861932, segment 26608682 1 2 0x35e20000000c2000000004400, segment 70320128 1 2 0x36620000000c2000000004400]),
  (115,[segment 25042635 13 1 0xc208bf0f65a2c52fc3d968910bf0f65a1c32fc3d968508bf0f65a0c02fc3d967ef8bf0f659ebc2fc3d9676e8bf0f659cb82fc3d966ed8bf0f659ab52fc3d9668d0bf0f6599b3, segment 26759053 1 2 0x35e20000000c2000000004300, segment 70320128 1 2 0x36620000000c2000000004300]),
  (112,[segment 25071602 12 1 0x30842fd1fe48b14bf47f922442fd1fe4870cbf47f921422fd1fe48300bf47f91fbe2fd1fe47af0bf47f91dba2fd1fe472e0bf47f91bb62fd1fe46ad4bf47f91a34, segment 26769261 1 2 0x35e20000000c2000000004180, segment 70320128 1 2 0x36620000000c2000000004200]),
  (108,[segment 25357390 13 1 0xc218c176272244305d89c870cc176272142305d89c8304c176272040305d89c7efcc176271f3d305d89c78ecc176271d39305d89c70e0c176271bb7305d89c6cd8c176271ab5, segment 26769442 0 3 0x35e20000000c25c0000000b00, segment 70320128 0 3 0x36620000000c2600000000b80]),
  (106,[segment 25719056 15 1 0xc21cc4388821c3310e2208508c4388820c1310e2208100c438881fbf310e2207cf8c438881ebd310e22078f0c438881dbb310e22074e8c438881cb9310e22070e0c438881bb7310e2206cd8c438881ab5, segment 70320128 0 3 0x36620000000c21c0000000303])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb10_504 : Block grid 10 10 504 512 919 :=
  intervalBlock 10 504 b10_504 (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem band10 : Block grid 10 10 0 512 30458 :=
  (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb10_000 cb10_008) (EHP.Certificates.SexticBands.join cb10_016 cb10_024)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb10_032 cb10_040) (EHP.Certificates.SexticBands.join cb10_048 cb10_056))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb10_064 cb10_072) (EHP.Certificates.SexticBands.join cb10_080 cb10_088)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb10_096 cb10_104) (EHP.Certificates.SexticBands.join cb10_112 cb10_120)))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb10_128 cb10_136) (EHP.Certificates.SexticBands.join cb10_144 cb10_152)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb10_160 cb10_168) (EHP.Certificates.SexticBands.join cb10_176 cb10_184))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb10_192 cb10_200) (EHP.Certificates.SexticBands.join cb10_208 cb10_216)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb10_224 cb10_232) (EHP.Certificates.SexticBands.join cb10_240 cb10_248))))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb10_256 cb10_264) (EHP.Certificates.SexticBands.join cb10_272 cb10_280)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb10_288 cb10_296) (EHP.Certificates.SexticBands.join cb10_304 cb10_312))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb10_320 cb10_328) (EHP.Certificates.SexticBands.join cb10_336 cb10_344)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb10_352 cb10_360) (EHP.Certificates.SexticBands.join cb10_368 cb10_376)))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb10_384 cb10_392) (EHP.Certificates.SexticBands.join cb10_400 cb10_408)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb10_416 cb10_424) (EHP.Certificates.SexticBands.join cb10_432 cb10_440))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb10_448 cb10_456) (EHP.Certificates.SexticBands.join cb10_464 cb10_472)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb10_480 cb10_488) (EHP.Certificates.SexticBands.join cb10_496 cb10_504))))))

def b20_000 : List (ℕ × List Piece) := [
  (103,[segment 24694132 17 1 0xc02cbc66ba21c32f19ae88508bc66ba20c12f19ae88100bc66ba1fbf2f19ae87cf8bc66ba1ebd2f19ae878f0bc66ba1dbb2f19ae874e8bc66ba1cb92f19ae870e0bc66ba1bb72f19ae86cd8bc66ba1ab52f19ae868d0bc66ba19b3, segment 70320128 0 4 0xdbb000000035e10000000c02c0000000507]),
  (109,[segment 23957674 13 2 0x300d00000010600b6c85522442db2154870cb6c85521422db21548304b6c855203f2db21547cf4b6c8551e3b2db215474e4b6c8551c372db21546cd8b6c8551ab52db215468d00000004180, segment 25473328 1 3 0xd584000000300900000010c000000004180, segment 70320128 1 3 0xd784000000300900000010c000000004180]),
  (116,[segment 23012877 14 2 0xc03800000042802be4c1a8f1caf9306a3462be4c1a8b14af9306a2442be4c1a8708af9306a0c02be4c1a7ef8af93069ebc2be4c1a76e8af93069cb82be4c1a6ed8af93069ab42be4c1a66cc0000004280, segment 25206387 1 4 0x366b0000000d584000000300e00000001a000000004300, segment 70320128 1 3 0xd784000000300f00000001c000000004380]),
  (118,[segment 22778985 14 2 0xc04000000043802b728d28f1cadca34a3462b728d28b14adca34a2442b728d28708adca34a0c02b728d27ef8adca349ebc2b728d276e8adca349cb82b728d26ed8adca349ab42b728d266cc0000004380, segment 24913131 1 3 0xd5840000003013000000024000000004500, segment 70320128 1 3 0xd5840000003014000000026000000004500]),
  (119,[segment 22547546 12 2 0xc04400000044802b018b48d18ac062d22c52b018b4890cac062d21412b018b480fcac062d1f3d2b018b478ecac062d1d392b018b470dcac062d1b352b018b468d00000004480, segment 24628127 1 3 0xd384000000301700000002c000000004600, segment 70320128 1 3 0xd584000000301800000002e000000004600]),
  (123,[segment 22757015 14 6 0xbe4c000000491200000012244000000481000000011e3c00000045802b67d2e8b14ad9f4ba2442b67d2e870cad9f4ba1422b67d2e8300ad9f4b9fbe2b67d2e7af0ad9f4b9dba2b67d2e72e0ad9f4b9bb72b67d2e6cd8ad9f4b9ab52b67d2e68d00000004580, segment 24316126 1 4 0x35ea0000000d384000000301a000000032000000004700, segment 70320128 1 3 0xd584000000301c000000036000000004780]),
  (125,[segment 22885669 17 9 0xbe50000000499300000012448000000489100000012040000000478f00000011c38000000468d00000011800ae9a92a2442ba6a4a870cae9a92a1422ba6a4a8304ae9a92a0402ba6a4a7efcae9a929f3e2ba6a4a7af4ae9a929e3c2ba6a4a76ecae9a929d3a2ba6a4a72e4ae9a929c382ba6a4a6edcae9a929b362ba6a4a6ad40000004600, segment 70320128 1 4 0x35ea0000000d384000000301e00000003a000000004800]),
  (125,[segment 22458692 14 5 0x2f950000001284c00000049110000001203c00000047002ad62888910ab58a221c32ad62888508ab58a220c12ad62888100ab58a21fbf2ad62887cf8ab58a21ebc2ad628876ecab58a21d3a2ad628872e4ab58a21c382ad62886edc0000004700, segment 23655378 1 3 0xd384000000302000000003e000000004900, segment 70320128 1 3 0xd3840000003022000000042000000004980])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_000 : Block grid 20 10 0 8 938 :=
  intervalBlock 20 0 b20_000 (by decide +kernel)

def b20_008 : List (ℕ × List Piece) := [
  (126,[segment 22270095 14 4 0xbe600000004b950000001284400000048002a7a11e8910a9e847a1c32a7a11e8508a9e847a0c12a7a11e8100a9e8479fbf2a7a11e7cf8a9e8479ebd2a7a11e78f0a9e8479dbb2a7a11e74e8a9e8479cb92a7a11e70e00000004800, segment 23300314 1 3 0xd1800000002fa2000000042000000004a00, segment 70320128 1 3 0xd3840000003024000000046000000004a00]),
  (128,[segment 21719000 14 3 0x2f1700000012c480000004880296cfb08b14a5b3ec2244296cfb0870ca5b3ec2142296cfb08304a5b3ec2040296cfb07ef8a5b3ec1ebc296cfb076eca5b3ec1d3a296cfb072e4a5b3ec1c38296cfb06edc0000004880, segment 22928220 1 3 0xd1800000002fa4000000046000000004b00, segment 70320128 1 3 0xd1800000002fa600000004a000000004b00]),
  (129,[segment 21365521 14 3 0x2f1a00000013250000000498028c06228b14a30188a24428c0622870ca30188a14228c06228304a30188a04028c06227efca301889f3d28c062278f0a301889dbb28c062274e8a301889cb928c062270e00000004980, segment 22526457 1 3 0xd1800000002fa600000004a000000004b80, segment 70320128 1 3 0xd1800000002fa700000004c000000004c00]),
  (130,[segment 21022331 14 3 0x2f1d000000138580000004a802818cf68910a0633da1c32818cf68508a0633da0c12818cf68100a0633d9fbf2818cf67cf8a0633d9ebd2818cf678f0a0633d9dbb2818cf674e8a0633d9cb92818cf670e00000004a80, segment 22100186 1 3 0xcf800000002fa700000004c000000004c80, segment 70320128 1 3 0xd1800000002fa9000000050000000004c80]),
  (133,[segment 20588855 17 3 0xba7c0000004f1700000012c009d149ba2c5274526e89109d149ba1c3274526e85089d149ba0c1274526e81009d149b9fbf274526e7cf89d149b9ebd274526e78f09d149b9dbb274526e74e89d149b9cb9274526e70e09d149b9bb7274526e6cd80000004b00, segment 70320128 1 4 0x34e80000000cf800000002fa800000004e000000004d00]),
  (133,[segment 20077739 15 3 0xba88000000509900000013000992e55a2c5264b9568910992e55a1c3264b9568508992e55a0c1264b9568100992e559fbf264b9567cf8992e559ebd264b95678f0992e559dbb264b95674e8992e559cb9264b95670e00000004c00, segment 21111137 1 4 0x34670000000cd7c0000002f29000000050000000004d80, segment 70320128 1 3 0xcf7c0000002f2b000000054000000004e00]),
  (132,[segment 19392839 12 3 0x2e24000000146680000004c8024fd28e8b1493f4a3a24424fd28e870c93f4a3a14224fd28e830493f4a3a03f24fd28e7cf493f4a39e3c24fd28e76ec93f4a39d3a24fd28e72e40000004c80, segment 20543342 1 3 0xcd7c0000002f2a000000052000000004e00, segment 70320128 1 3 0xcd7c0000002f2c000000056000000004e80]),
  (133,[segment 19068032 13 3 0xb898000000529c00000013600917a4022c5245e9008910917a4021c3245e9008508917a4020c1245e9008100917a401fbf245e9007cf8917a401ebd245e90078f0917a401dbb245e90074e80000004d80, segment 70320128 1 3 0xcb780000002eab000000154000000004f00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_008 : Block grid 20 10 8 16 1044 :=
  intervalBlock 20 8 b20_008 (by decide +kernel)

def b20_016 : List (ℕ × List Piece) := [
  (134,[segment 18509597 14 2 0xb6740000004e00234de3a8b148d378ea244234de3a870c8d378ea142234de3a83048d378ea040234de3a7efc8d378e9f3e234de3a7af48d378e9e3c234de3a76ec8d378e9d3a234de3a72e40000004e00, segment 19355108 1 4 0x33650000000c9780000002eac000000156000000004f00, segment 70320128 1 3 0xcb780000002ead000000158000000004f80]),
  (133,[segment 18029916 11 2 0x2d9f00000013c00898eae22442263ab8870c898eae21422263ab88304898eae20402263ab87efc898eae1f3e2263ab87af4898eae1e3c2263ab876ec0000004f00, segment 18730782 1 3 0xc9780000002eae00000015a000000004f80, segment 70320128 1 3 0xc9780000002eae00000015a000000005000]),
  (133,[segment 17283940 11 2 0x2d2000000013e0083ddb222c520f76c8891083ddb221c320f76c8850883ddb220c120f76c8810083ddb21fbf20f76c87cf883ddb21ebd20f76c878f00000004f80, segment 18068460 1 3 0xc7740000002e2f00000015c000000005000, segment 70320128 1 3 0xc7740000002e3000000015e000000005080]),
  (133,[segment 16951282 9 2 0x2d22000000142008153f922442054fe4870c8153f921422054fe483048153f920402054fe47efc8153f91f3e2054fe47af40000005080, segment 17422711 1 3 0xc5740000002e31000000160000000005080, segment 70320128 1 3 0xc5740000002e31000000160000000005080]),
  (133,[segment 16286414 9 2 0x2ca3000000144007c416722441f1059c870c7c416721421f1059c83047c416720401f1059c7efc7c41671f3e1f1059c7af40000005100, segment 16746594 1 3 0xc3700000002db2000000162000000005100, segment 70320128 1 3 0xc3700000002db2000000162000000005100]),
  (134,[segment 16064279 10 2 0xb090000000518000000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc0000005180, segment 70320128 1 3 0xc3700000002db4000000166000000005180]),
  (135,[segment 16247789 9 2 0x2c2600000014a000000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c00000005280, segment 70320128 1 3 0xc16c0000002d35000000168000000005280]),
  (135,[segment 16210925 9 2 0x2ba700000014c000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c40000005300, segment 16653943 1 3 0xbf6c0000002d3700000016c000000005300, segment 70320128 1 3 0xc16c0000002d3700000016c000000005300])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_016 : Block grid 20 10 16 24 1070 :=
  intervalBlock 20 16 b20_016 (by decide +kernel)

def b20_024 : List (ℕ × List Piece) := [
  (136,[segment 16273745 10 2 0xaca00000005380000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c00000005380, segment 70320128 1 3 0xbf6c0000002d3800000016e000000005380]),
  (136,[segment 16189809 10 2 0xaaa40000005400000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c00000005400, segment 70320128 1 3 0xbd680000002cba000000172000000005400]),
  (136,[segment 16279730 9 2 0x2aaa000000152000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c40000005480, segment 70320128 1 3 0xbb680000002cbb000000174000000005480]),
  (138,[segment 16142796 10 2 0xa8b00000005580000000172e40000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c40000005580, segment 16600380 1 3 0xbb640000002c3c000000176000000005580, segment 70320128 1 3 0xbb640000002c3c000000176000000005580]),
  (138,[segment 15971624 10 2 0xa6b40000005600000000172e40000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c40000005600, segment 16513747 1 3 0xb9640000002c3d000000178000000005600, segment 70320128 1 3 0xb9640000002c3e00000017a000000005600]),
  (138,[segment 15775593 10 2 0xa4b80000005680000000174e80000005cb9000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c80000005680, segment 70320128 1 3 0xb7600000002bbe00000017a000000005680]),
  (138,[segment 15658205 10 2 0xa2bc0000005700000000174e80000005cb9000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c80000005700, segment 70320128 1 3 0xb5600000002bbf00000017c000000005700]),
  (137,[segment 15513821 10 2 0xa0bc0000005700000000174e80000005cb9000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c80000005700, segment 70320128 1 3 0xb35c0000002b4000000017e000000005700])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_024 : Block grid 20 10 24 32 1097 :=
  intervalBlock 20 24 b20_024 (by decide +kernel)

def b20_032 : List (ℕ × List Piece) := [
  (137,[segment 15265010 10 2 0x9ec00000005780000000174e80000005cb9000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c80000005780, segment 70320128 1 3 0xb1580000002ac1000000180000000005780]),
  (137,[segment 14929737 8 2 0x9cc40000005800000000174e80000005cb9000000170e00000005bb700000016cd40000005a33000000164c80000005800, segment 70320128 1 3 0xaf580000002ac2000000182000000005800]),
  (135,[segment 14644531 5 2 0x26b2000000162000000005dbb00000016ed80000005ab4000000166c80000005880, segment 15498276 1 2 0x2a42000000182000000005880, segment 70320128 1 2 0x2a43000000184000000005880]),
  (135,[segment 14040911 4 2 0x98cc0000005900000000172e00000005bb600000016acc0000005900, segment 15261681 1 2 0x29c3000000184000000005900, segment 70320128 1 2 0x2a44000000186000000005900]),
  (135,[segment 13756751 4 2 0x96cc0000005900000000174e40000005c3600000016acc0000005900, segment 15007873 1 3 0xa94c0000002943000000184000000005900, segment 70320128 1 2 0x29c4000000186000000005900]),
  (134,[segment 13448892 3 4 0x65cb0000001952800000024b4000000166000000005cb700000016cd00000005980, segment 14738410 1 2 0x28c4000000186000000005980, segment 70320128 1 2 0x2945000000188000000005980]),
  (133,[segment 13114716 3 3 0x195240000002434000000166000000005cb800000016ed00000005980, segment 14452200 1 2 0x2844000000186000000005980, segment 70320128 1 2 0x28c5000000188000000005980]),
  (134,[segment 12264589 3 3 0x1932000000023b5000000168000000005dba000000172d40000005a00, segment 14150136 1 3 0x1a34000000027c4000000186000000005a00, segment 70320128 1 2 0x2845000000188000000005a00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_032 : Block grid 20 10 32 40 1080 :=
  intervalBlock 20 32 b20_032 (by decide +kernel)

def b20_040 : List (ℕ × List Piece) := [
  (132,[segment 12367696 3 3 0x1911800000062b600000006a000000005d39000000170d40000005a00, segment 13833697 1 2 0x6744000000186000000005a00, segment 70320128 1 2 0x67c5000000188000000005a00]),
  (134,[segment 11406071 3 3 0x1911800000062b600000016a000000005e3b000000174d80000005a80, segment 13502131 1 3 0x19f3800000066c4000000186000000005a80, segment 70320128 1 2 0x67c600000018a000000005a80]),
  (133,[segment 10904658 3 3 0x18f1800000062b700000006c000000005e3b000000174d80000005a80, segment 13137800 1 3 0x19d3800000066c4000000186000000005a80, segment 70320128 1 2 0x674600000018a000000005a80]),
  (132,[segment 10259644 3 3 0x18d14000000623700000006c000000005e3b000000174d80000005a80, segment 12676956 1 4 0x66cd0000001993000000065c4000000186000000005a80, segment 70320128 1 2 0x66c5000000188000000005a80]),
  (131,[segment 8808244 2 3 0x62c4000000186e00000001b80000000178dc0000005b00, segment 12017215 1 3 0x1972c0000006543000000184000000005b00, segment 12198469 1 2 0x6645000000188000000005b00, segment 70320128 1 2 0x6645000000188000000005b00]),
  (129,[segment 9538083 2 4 0x18b140000006243000000184e00000001b80000000174dc0000005b00, segment 11710152 1 2 0x64c3000000184000000005b00, segment 70320128 1 2 0x6545000000188000000005b00]),
  (128,[segment 8799454 2 4 0x1891000000061c3000000184e40000001c00000000174dc0000005b00, segment 11208262 1 2 0x6443000000184000000005b00, segment 70320128 1 2 0x64c5000000188000000005b00]),
  (127,[segment 8008158 2 4 0x1870c0000006142000000182e00000001b80000000174dc0000005b00, segment 10396051 1 2 0x63c2000000182000000005b00, segment 70320128 1 2 0x6444000000186000000005b00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_040 : Block grid 20 10 40 48 1046 :=
  intervalBlock 20 40 b20_040 (by decide +kernel)

def b20_048 : List (ℕ × List Piece) := [
  (125,[segment 7154815 2 3 0x6142000000180dc0000005b00000000174dc0000005b00, segment 9801420 1 2 0x62c1000000180000000005b00, segment 10153821 1 2 0x63c3000000184000000005b00, segment 70320128 1 2 0x63c4000000186000000005b00]),
  (124,[segment 7126993 2 4 0x18304000000604000000017edc0000005b00000000172dc0000005b00, segment 9588391 1 2 0x6241000000180000000005b00, segment 70320128 1 2 0x6343000000184000000005b00]),
  (123,[segment 6202573 2 4 0x181000000005fbf00000017cdc0000005b00000000172dc0000005b00, segment 8486462 1 2 0x61c000000017e000000005b00, segment 70320128 1 2 0x6242000000182000000005b00]),
  (122,[segment 6159708 2 4 0x17efc0000005f3e00000017adc0000005b00000000172dc0000005b00, segment 8334589 1 2 0x613f00000017c000000005b00, segment 70320128 1 2 0x61c1000000180000000005b00]),
  (119,[segment 6098933 2 3 0x5f3e000000178d80000005a80000000170d80000005a80, segment 8132932 1 2 0x60bf00000017c000000005a80, segment 70320128 1 1 0x180000000005a80]),
  (118,[segment 5079951 2 3 0x5ebd000000176d80000005a80000000170d80000005a80, segment 7459409 1 2 0x5fbe00000017a000000005a80, segment 70320128 1 1 0x17e000000005a80]),
  (116,[segment 3937168 2 2 0x174d80000005a80000000170d80000005a80, segment 6693761 1 2 0x5ebc000000176000000005a80, segment 70320128 1 1 0x17c000000005a80]),
  (114,[segment 3847925 2 2 0x172d40000005a0000000016ed40000005a00, segment 6537177 1 2 0x5e3b000000174000000005a00, segment 70320128 1 1 0x17a000000005a00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_048 : Block grid 20 10 48 56 961 :=
  intervalBlock 20 48 b20_048 (by decide +kernel)

def b20_056 : List (ℕ × List Piece) := [
  (112,[segment 3742515 2 2 0x170d40000005a0000000016cd40000005a00, segment 5688163 1 1 0x174000000005a00, segment 70320128 1 1 0x178000000005a00]),
  (110,[segment 3620050 2 2 0x16ed0000000598000000016ad00000005980, segment 5539925 1 1 0x172000000005980, segment 70320128 1 1 0x176000000005980]),
  (108,[segment 3460272 2 2 0x16ccc0000005900000000168cc0000005900, segment 5361278 1 1 0x170000000005900, segment 70320128 1 1 0x174000000005900]),
  (107,[segment 3280267 2 3 0x5b3600000016acc0000005900000000168d00000005900, segment 70320128 1 1 0x16e000000005900]),
  (105,[segment 3083274 2 3 0x5ab5000000168c80000005880000000166cc0000005880, segment 4188784 1 1 0x16c000000005880, segment 70320128 1 1 0x16e000000005880]),
  (103,[segment 1495510 2 2 0x166c40000005800000000164c40000005800, segment 2867602 2 2 0x168d00000005980000000164c80000005800, segment 4006129 1 1 0x16a000000005800, segment 70320128 1 1 0x16c000000005800]),
  (99,[segment 1192263 1 2 0x593000000015e000000005780, segment 2629041 1 1 0x164000000005780, segment 3814270 1 1 0x166000000005780, segment 70320128 1 1 0x16a000000005780]),
  (98,[segment 2357913 2 3 0x58b1000000160bc0000005700000000160c00000005700, segment 3608015 1 1 0x164000000005700, segment 70320128 1 1 0x166000000005700])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_056 : Block grid 20 10 56 64 842 :=
  intervalBlock 20 56 b20_056 (by decide +kernel)

def b20_064 : List (ℕ × List Piece) := [
  (96,[segment 2045744 2 3 0x583000000015eb8000000568000000015ebc0000005680, segment 3382708 1 1 0x162000000005680, segment 70320128 1 1 0x164000000005680]),
  (93,[segment 1677548 2 2 0x15cb4000000560000000015cb80000005600, segment 3126490 1 1 0x15e000000005600, segment 70320128 1 1 0x160000000005600]),
  (90,[segment 1229135 1 2 0x56ac000000156000000005580, segment 2817513 1 1 0x15a000000005580, segment 70320128 1 1 0x15e000000005580]),
  (89,[segment 2432393 2 3 0x562c000000156ac0000005500000000156ac0000005500, segment 70320128 1 1 0x15a000000005500]),
  (86,[segment 1935250 2 2 0x154a80000005480000000154a80000005480, segment 70320128 1 1 0x156000000005480]),
  (82,[segment 1279725 1 2 0x54a800000014e000000005380, segment 3102202 1 1 0x152000000005380, segment 70320128 1 1 0x156000000005380]),
  (81,[segment 2517181 2 3 0x542800000014e9c000000530000000014e9c0000005300, segment 70320128 1 1 0x152000000005300]),
  (77,[segment 1673814 2 2 0x14c94000000520000000014c980000005200, segment 3665507 1 1 0x14e000000005200, segment 70320128 1 1 0x150000000005200])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_064 : Block grid 20 10 64 72 694 :=
  intervalBlock 20 64 b20_064 (by decide +kernel)

def b20_072 : List (ℕ × List Piece) := [
  (75,[segment 2884265 2 3 0x52a5000000148900000005180000000148900000005180, segment 70320128 1 1 0x14c000000005180]),
  (70,[segment 1649390 1 2 0x51a2000000142000000005080, segment 4019671 1 1 0x146000000005080, segment 70320128 1 1 0x14a000000005080]),
  (68,[segment 2753491 2 2 0x142840000005000000000142840000005000, segment 70320128 1 1 0x144000000005000]),
  (65,[segment 3756796 2 3 0x502000000013e7c0000004f0000000013e7c0000004f00, segment 70320128 1 1 0x142000000004f00]),
  (61,[segment 4624197 2 3 0x4f1e00000013a740000004e0000000013a740000004e00, segment 70320128 1 1 0x13e000000004e00]),
  (57,[segment 5283943 2 2 0x1386c0000004d000000001366c0000004d00, segment 70320128 1 1 0x13a000000004d00]),
  (53,[segment 5585038 2 3 0x4d1a000000132640000004c00000000132640000004c00, segment 70320128 1 1 0x136000000004c00]),
  (48,[segment 5192307 1 3 0x130600000004b9700000012c000000004b00, segment 70320128 1 1 0x130000000004b00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_072 : Block grid 20 10 72 80 497 :=
  intervalBlock 20 72 b20_072 (by decide +kernel)

def b20_080 : List (ℕ × List Piece) := [
  (44,[segment 3325163 3 2 0x4a94000000126000000004a95000000128500000004980, segment 70320128 1 2 0x1bb100000012a000000004980]),
  (37,[segment 5047800 1 2 0x4912000000122000000004880, segment 70320128 1 1 0x124000000004880]),
  (32,[segment 3807212 3 2 0x478e00000011a00000000478f00000011c380000004680, segment 70320128 0 2 0x78a80000004700]),
  (36,[segment 505897 2 3 0x1db10000001162c000000450000f70526cd40000004500, segment 3328445 1 2 0x1e2f000000114000000004500, segment 70320128 1 2 0x1f29000000114000000004500]),
  (33,[segment 1091882 3 2 0x1ead000000108000854951c35021525468cc0000004200, segment 1307491 1 3 0x80fc0000001f2a000000108000000004200, segment 70320128 1 3 0x80fc0000001f2a000000108000000004200]),
  (29,[segment 1720420 3 1 0x7ea80d20321cb803480c86ed40d20321a33, segment 1974654 0 3 0x21c3000000085040000002027, segment 70320128 0 2 0x87040000002026]),
  (33,[segment 2250398 3 1 0x80a0112b4f1c36044ad3c6acc112b4f1931, segment 2609080 0 2 0x890800000020a4, segment 70320128 0 2 0x8b0800000020a3]),
  (38,[segment 2928716 6 1 0x2126059609872e41658261c3805960986ed81658261ab4059609866c816582618b1, segment 70320128 0 2 0x8d0c0000002121])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_080 : Block grid 20 10 80 88 282 :=
  intervalBlock 20 80 b20_080 (by decide +kernel)

def b20_088 : List (ℕ × List Piece) := [
  (42,[segment 3337188 4 1 0x21a4065d7c872e01975f21bb5065d7c868c81975f218b0, segment 3834122 0 3 0x244800000008f10000000219f, segment 70320128 0 2 0x9114000000221e]),
  (46,[segment 3909765 5 1 0x88881dd4429d3a077510a72e01dd4429bb5077510a68c81dd44298b0, segment 4429779 0 2 0x9314000000221c, segment 70320128 0 2 0x9314000000221b]),
  (49,[segment 4469739 5 1 0x8a802219f59d3a08867d670dc2219f59b3408867d666c42219f5982f, segment 5030311 0 2 0x9518000000229a, segment 70320128 0 2 0x95180000002299]),
  (53,[segment 5009430 7 1 0x8a7826380b1d3a098e02c72e426380b1c37098e02c6cd026380b19b1098e02c60bc26380b172e, segment 70320128 0 2 0x971c0000002317]),
  (56,[segment 5354440 5 1 0x8c7428d9e41d390a3679070d828d9e41ab20a3679062bc28d9e4172d, segment 6184318 0 2 0x99200000002395, segment 70320128 0 2 0x99200000002395]),
  (60,[segment 5835598 5 1 0x8e6c2c85a71d390b2169c70d42c85a71a310b2169c60b82c85a716ac, segment 6736946 0 3 0x274e00000009b200000002393, segment 6745723 0 2 0x9b200000002392, segment 70320128 0 2 0x9b200000002392]),
  (62,[segment 6394655 6 1 0x241a0c3263e74e830c98f9cb70c3263e6cd030c98f99b10c3263e60b830c98f96ac, segment 7296496 0 2 0x9d240000002411, segment 70320128 0 2 0x9d240000002410]),
  (65,[segment 6838833 6 1 0x24180d0b46274e4342d189c360d0b4626ac8342d1898af0d0b4625cb4342d18962b, segment 7837416 0 3 0x27cf00000009d28000000248f, segment 70320128 0 2 0x9f28000000248e])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_088 : Block grid 20 10 88 96 433 :=
  intervalBlock 20 88 b20_088 (by decide +kernel)

def b20_096 : List (ℕ × List Piece) := [
  (66,[segment 7384105 6 1 0x24970e1585272e03856149bb50e1585268c838561498af0e158525cb4385614962b, segment 8367798 0 2 0x9f28000000248e, segment 70320128 0 2 0xa128000000248d]),
  (69,[segment 7798317 6 1 0x24950edfc5a76ec3b7f169cb70edfc5a6ccc3b7f1699300edfc5a5eb43b7f16962b, segment 8895270 0 2 0xa12c000000250c, segment 70320128 0 2 0xa12c000000250b]),
  (71,[segment 8322994 6 1 0x25140fdff6472dc3f7fd91b340fdff6466c43f7fd9182e0fdff645ab03f7fd915aa, segment 9421094 0 2 0xa12c000000250a, segment 70320128 0 2 0xa32c0000002509]),
  (74,[segment 8659192 6 1 0x251310841f074e042107c1bb410841f066c042107c17ad10841f058ac42107c1529, segment 9906763 0 3 0x29520000000a32c0000002509, segment 70320128 0 2 0xa32c0000002507]),
  (77,[segment 8972056 7 1 0x944844738c1dba111ce3072dc44738c1b33111ce3064bc44738c172c111ce3056a844738c14a8, segment 10414924 1 3 0xa54800000028cc0000000961c4f75a61932, segment 70320128 0 2 0xa5300000002586]),
  (78,[segment 9604005 7 1 0x96404945d29dbb125174a72e04945d29bb4125174a66c04945d297ad125174a58ac4945d29529, segment 10915852 0 2 0xa5300000002585, segment 70320128 0 2 0xa7300000002584]),
  (79,[segment 10048403 7 1 0x963c4ca9c99d3a132a72672e04ca9c99bb5132a72668c44ca9c9982e132a7265aac4ca9c99529, segment 11411832 0 2 0xa5300000002584, segment 70320128 0 2 0xa7300000002583]),
  (82,[segment 10320192 7 1 0x96384ebca01dbb13af28074e44ebca01c3513af28068c44ebca0182d13af28058a84ebca014a8, segment 11882336 0 2 0xa7340000002602, segment 70320128 0 2 0xa7340000002601])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_096 : Block grid 20 10 96 104 596 :=
  intervalBlock 20 96 b20_096 (by decide +kernel)

def b20_104 : List (ℕ × List Piece) := [
  (83,[segment 10830220 8 1 0x258d14a831876ec52a0c61d3a14a831872e052a0c61bb414a831866c052a0c617ad14a831858a852a0c614a8, segment 12352787 0 2 0xa7340000002601, segment 70320128 0 2 0xa9340000002600]),
  (85,[segment 11067695 6 1 0x260c151c25e74e05470979bb4151c25e66c054709797ac151c25e56a45470979427, segment 12779404 0 3 0x2a540000000a7340000002600, segment 70320128 0 2 0xa9340000002600]),
  (85,[segment 11555049 6 1 0x260b160a1d272dc5828749b33160a1d264bc582874972c160a1d256a45828749427, segment 13250381 0 3 0x2ad40000000a7340000002600, segment 70320128 0 2 0xa9340000002600]),
  (88,[segment 12011386 8 1 0x260a16e8ef476ec5ba3bd1d3916e8ef470d85ba3bd1ab216e8ef462b85ba3bd16ab16e8ef454a45ba3bd1427, segment 13697697 1 2 0x2a4d000000098000000004100, segment 70320128 1 2 0x2a4d000000098000000004180]),
  (89,[segment 12374121 8 1 0x2609179a0d276ec5e68349d3a179a0d272dc5e68349b33179a0d264bc5e6834972c179a0d256a45e68349427, segment 14135211 1 2 0x2a4d000000098000000004180, segment 70320128 1 2 0x2ace00000009a000000004200]),
  (90,[segment 12667767 7 1 0x982060a5bb9d3918296ee70d460a5bb9a3118296ee60b460a5bb962a18296ee52a060a5bb93a6, segment 14546511 1 2 0x2a4e00000009a000000004200, segment 70320128 1 2 0x2ace00000009a000000004300]),
  (91,[segment 12813298 7 1 0x982061c1f91d3818707e46ed061c1f919b018707e45eb061c1f915a918707e4509c61c1f91325, segment 14958432 1 2 0x2a4e00000009a000000004280, segment 70320128 1 2 0x2ace00000009a000000004380]),
  (92,[segment 13236318 7 1 0x981c64fc2f1d38193f0bc6ed064fc2f19b0193f0bc5eb064fc2f15a9193f0bc509c64fc2f1325, segment 15370824 1 2 0x2a4e00000009a000000004300, segment 70320128 1 2 0x2ace00000009a000000004400])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_104 : Block grid 20 10 104 112 703 :=
  intervalBlock 20 104 b20_104 (by decide +kernel)

def b20_112 : List (ℕ × List Piece) := [
  (95,[segment 13333455 7 1 0x981865b9e79db9196e79e70d065b9e799af196e79e5cac65b9e79528196e79e4e9865b9e792a4, segment 15753709 2 3 0x2ad50000000a93800000026801e0c3da62c40000004380, segment 15796124 1 2 0x2ace00000009a000000004480, segment 70320128 1 2 0x2ace00000009a000000004480]),
  (96,[segment 13833937 8 1 0x26051a62da276e8698b689cb71a62da26ccc698b68992f1a62da25cac698b6895281a62da24e98698b6892a4, segment 16171262 1 3 0xab540000002a4e00000009a000000004480, segment 70320128 1 2 0x2ace00000009a000000004580]),
  (96,[segment 14201332 9 1 0x98146c58fa1dbb1b163e874e46c58fa1c351b163e868c46c58fa182d1b163e858a86c58fa14a71b163e84c940000005224, segment 16556858 1 2 0x2a4e00000009a000000004500, segment 70320128 1 2 0x2ace00000009a000000004600]),
  (97,[segment 14569699 9 1 0x98106f28719dbb1bca1c674e86f28719cb71bca1c66ccc6f2871992f1bca1c65cac6f2871952800000014e9800000052a4, segment 16927485 1 2 0x2a4e00000009a000000004580, segment 70320128 1 2 0x2ace00000009a000000004680]),
  (98,[segment 15089902 9 1 0x980c7320771d3a1cc81dc72dc7320771b331cc81dc64bc732077172c1cc81dc56a4000000542700000014c940000005223, segment 17288221 1 2 0x2a4e00000009a000000004600, segment 70320128 1 2 0x2ace00000009a000000004700]),
  (99,[segment 15338881 9 1 0x980c7506c09cb81d41b026ed07506c099b01d41b025eb07506c095a90000001509c00000053250000001488c0000005121, segment 17641278 1 2 0x2a4d000000098000000004680, segment 70320128 1 2 0x2ace00000009a000000004780]),
  (101,[segment 15538916 9 1 0x9608768d721d391da35c870d4768d721a311da35c860b4000000562a0000001529c00000053240000001468800000050a0, segment 17984537 1 3 0xab540000002a4d000000098000000004700, segment 70320128 1 2 0x2ace00000009a000000004800]),
  (102,[segment 15691774 9 1 0x960877b7ff1cb71dedffc6ccc77b7ff192f1dedffc5cac000000552800000014e940000005222000000142800000004f9e, segment 18391040 2 3 0x2a540000000a7340000002600000000156ac0000004780, segment 70320128 1 2 0x2a4d000000098000000004880])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_112 : Block grid 20 10 112 120 784 :=
  intervalBlock 20 112 b20_112 (by decide +kernel)

def b20_120 : List (ℕ × List Piece) := [
  (103,[segment 16184437 9 1 0x96047b7a3a9cb81ede8ea6ed07b7a3a99b01ede8ea5eb000000055a90000001509800000052a3000000144800000004f9e, segment 18957476 2 3 0x2a540000000a7340000002600000000156ac0000004800, segment 70320128 1 2 0x2a4d000000098000000004900]),
  (105,[segment 16265944 9 1 0x96047c196c1d391f065b070d87c196c1ab21f065b062b800000056aa0000001529800000052a20000001427c0000004f1d, segment 19436374 3 3 0xa95000000029cd0000000980000000055ab000000154a80000004880, segment 70320128 1 2 0x2a4d000000098000000004a00]),
  (107,[segment 15846650 8 1 0x25011e399f474e078e67d1bb31e399f464b800000056a900000015090000000519f00000013c700000004d9a, segment 19864551 6 3 0x29d30000000a5300000002580000000158b000000055ab000000154a800000054a9000000150a00000004880, segment 70320128 1 2 0x2a4d000000098000000004a80]),
  (107,[segment 16267780 8 1 0x25011f0740874e07c1d021bb31f0740864b800000056a900000015090000000519f00000013c700000004d9a, segment 20371252 5 3 0xa74c000000294c00000009600000000562c000000156ac000000552a000000152a40000004900, segment 70320128 1 2 0x2a4d000000098000000004b00]),
  (106,[segment 18004457 9 1 0x9200895cf49ab4000000166c800000058af00000015cac000000552700000014c8c000000512000000013e780000004380, segment 20900209 2 3 0x29d30000000a5300000002580000000156ac0000004a00, segment 70320128 1 2 0x29cc000000096000000004b80]),
  (106,[segment 18828754 8 1 0x2480000000164c4000000582f00000015cb000000055a800000014e9000000051a10000001407c0000004580, segment 21296263 2 2 0xa52c0000002500000000156ac0000004a80, segment 21396911 1 2 0x29cc000000096000000004c00, segment 70320128 1 2 0x29cc000000096000000004c00]),
  (106,[segment 19633850 8 1 0x2400000000162c000000057ae00000015aac000000552800000014e940000005222000000142800000004700, segment 21820085 1 2 0x28cb000000094000000004b80, segment 70320128 1 2 0x294b000000094000000004c80]),
  (107,[segment 20417965 9 1 0x90000000005932000000162c400000057ae00000015ab000000055a90000001509800000052a3000000144840000004800, segment 22275823 1 2 0x28cb000000094000000004c00, segment 70320128 1 2 0x294b000000094000000004d00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_120 : Block grid 20 10 120 128 847 :=
  intervalBlock 20 120 b20_120 (by decide +kernel)

def b20_128 : List (ℕ × List Piece) := [
  (108,[segment 20830513 9 1 0x8e000000005932000000162c4000000572d000000158ac000000552800000014e940000005223000000144840000004980, segment 22615704 1 2 0x28ca000000092000000004c80, segment 70320128 1 2 0x28cb000000094000000004d80]),
  (108,[segment 21370760 10 1 0x2300000000162c4000000583000000015ebc000000572d000000158ac00000055290000001509800000052a4000000146880000004a00, segment 22919809 1 2 0x284a000000092000000004d00, segment 70320128 1 2 0x28ca000000092000000004d80]),
  (107,[segment 21883218 9 1 0x8c00000000583000000015ebc000000572e000000158ac00000055290000001509c00000053250000001488c0000004b00, segment 23186795 1 2 0x27c9000000090000000004d00, segment 70320128 1 2 0x284a000000092000000004e00]),
  (108,[segment 22289980 10 1 0x228000000015ebc000000572e00000015ab4000000562c000000156a800000054a800000014e9800000052a40000001468c0000004c00, segment 23440781 1 2 0x27c9000000090000000004d80, segment 70320128 1 2 0x27c9000000090000000004e00]),
  (107,[segment 22493675 8 1 0x220000000015ebc000000572e000000158ac00000055290000001509c00000053250000001488c0000004c80, segment 23679725 1 2 0x274800000008e000000004d80, segment 70320128 1 2 0x274800000008e000000004e00]),
  (106,[segment 22948552 8 1 0x220000000015cb800000056ad000000158b000000055ab000000152a000000053a600000014a900000004d00, segment 23935803 1 2 0x26c800000008e000000004d80, segment 70320128 1 2 0x274800000008e000000004e00]),
  (106,[segment 23346492 9 1 0x860000000056ad000000158b000000055ab000000154a800000054a9000000150a000000053a600000014a940000004e00, segment 24156476 1 2 0x264700000008c000000004e00, segment 70320128 1 2 0x26c700000008c000000004e80]),
  (106,[segment 23576380 9 1 0x8400000000562c000000156ac000000552a000000152a4000000542800000014e9800000052a5000000148900000004e80, segment 24367651 1 2 0x25c600000008a000000004e80, segment 70320128 1 2 0x264600000008a000000004e80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_128 : Block grid 20 10 128 136 856 :=
  intervalBlock 20 128 b20_128 (by decide +kernel)

def b20_136 : List (ℕ × List Piece) := [
  (107,[segment 23868697 11 1 0x8200000000562c000000156ac000000552a000000152a4000000542800000014e9c000000532600000014a9400000052240000001468c0000004f00, segment 70320128 1 2 0x25c600000008a000000004f00]),
  (107,[segment 24233178 10 2 0x183040000002000000000156ac000000552a000000152a4000000542800000014e9c000000532600000014a9400000052240000001468c0000004f80, segment 70320128 1 2 0x2545000000088000000004f80]),
  (106,[segment 24306928 10 2 0x181000000001f80000000156ac000000552a000000152a4000000542800000014e9c000000532600000014a9400000052240000001468c0000004f80, segment 70320128 1 2 0x24c4000000086000000004f80]),
  (106,[segment 24350078 10 2 0x17efc0000001f00000000154a800000054a9000000150a000000053a700000014c9800000052a50000001489000000051a3000000144880000005000, segment 70320128 1 2 0x2443000000084000000005000]),
  (105,[segment 24502286 9 2 0x5f3e00000007a00000000552a000000152a4000000542800000014e9c000000532600000014a9400000052240000001468c0000005080, segment 70320128 1 2 0x6342000000082000000005080]),
  (104,[segment 24601498 9 2 0x5ebd00000007800000000552a000000152a4000000542800000014e9c000000532600000014a9400000052240000001468c0000005080, segment 70320128 1 2 0x62c1000000080000000005080]),
  (104,[segment 24161753 6 2 0x178f00000001d80000000156ac000000552a0000001509c00000053250000001488c0000005100, segment 70320128 1 2 0x224000000007e000000005100]),
  (103,[segment 23984075 6 2 0x176ec0000001d00000000156ac000000552a0000001509c00000053250000001488c0000005100, segment 25495451 1 2 0x21bf00000007c000000005100, segment 70320128 1 2 0x61bf00000007c000000005100])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_136 : Block grid 20 10 136 144 842 :=
  intervalBlock 20 136 b20_136 (by decide +kernel)

def b20_144 : List (ℕ × List Piece) := [
  (102,[segment 23735494 5 2 0x5d3a0000000720000000055ab000000152a000000053a600000014a900000005180, segment 70320128 1 2 0x60be00000007a000000005180]),
  (101,[segment 23402791 5 2 0x5cb90000000700000000055ab000000154a8000000542700000014c900000005180, segment 70320128 1 2 0x603d000000078000000005180]),
  (99,[segment 22966873 4 2 0x170e00000001b80000000156ac000000542700000014c900000005180, segment 25620462 1 2 0x5f3b000000074000000005180, segment 70320128 1 2 0x5fbc000000076000000005180]),
  (98,[segment 23269067 4 2 0x16ed80000001a80000000154a8000000542700000014c900000005180, segment 70320128 1 2 0x5eba000000072000000005180]),
  (96,[segment 22688057 3 3 0x16cd80000005ab500000006800000000542700000014c900000005180, segment 25618162 1 2 0x5db9000000070000000005180, segment 70320128 1 2 0x5e3a000000072000000005180]),
  (95,[segment 22940385 4 3 0x5ab5000000168d00000001980000000152a4000000542800000014c900000005180, segment 70320128 1 2 0x5d3800000006e000000005180]),
  (93,[segment 20958587 3 2 0x59b200000006200000000542700000014c900000005180, segment 25487129 1 2 0x5c3600000006a000000005180, segment 70320128 1 2 0x5cb700000016c000000005180]),
  (92,[segment 21102411 3 2 0x593100000006000000000542700000014c900000005180, segment 25303990 1 2 0x5bb4000000166000000005180, segment 70320128 1 2 0x5c3600000016a000000005180])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_144 : Block grid 20 10 144 152 776 :=
  intervalBlock 20 144 b20_144 (by decide +kernel)

def b20_152 : List (ℕ × List Piece) := [
  (89,[segment 21197809 3 2 0x582f00000005c0000000053a600000014a8c0000005100, segment 25333578 1 2 0x5ab3000000164000000005100, segment 70320128 1 2 0x5b35000000168000000005100]),
  (88,[segment 19703202 3 2 0x57ae00000005a0000000053a600000014a8c0000005100, segment 25070961 1 3 0x168d000000059b1000000160000000005100, segment 70320128 1 2 0x5a33000000164000000005100]),
  (85,[segment 19575221 2 3 0x572e00000015ab0000000158000000014a8c0000005100, segment 24569740 1 2 0x593000000015e000000005100, segment 70320128 1 1 0x162000000005100]),
  (82,[segment 19331745 2 2 0x158ac0000001500000000148880000005080, segment 24606981 1 2 0x582f00000015c000000005080, segment 70320128 1 1 0x15e000000005080]),
  (81,[segment 20834904 4 3 0x55ab000000154a400000014000000001489000000051a3000000144840000005000, segment 70320128 1 2 0x57ae00000015a000000005000]),
  (78,[segment 18334965 3 3 0x152a4000000542700000004c000000005224000000144840000005000, segment 70320128 1 2 0x562b000000154000000005000]),
  (75,[segment 17448488 3 2 0x53a600000004a0000000051a3000000142800000004f80, segment 23363943 1 2 0x5529000000150000000004f80, segment 70320128 1 1 0x154000000004f80]),
  (71,[segment 18867159 2 2 0x14a9000000011800000001407c0000004f00, segment 70320128 1 1 0x14e000000004f00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_152 : Block grid 20 10 152 160 649 :=
  intervalBlock 20 152 b20_152 (by decide +kernel)

def b20_160 : List (ℕ × List Piece) := [
  (68,[segment 20136648 2 3 0x522400000014688000000108000000013c740000004e00, segment 70320128 1 1 0x14c000000004e00]),
  (64,[segment 18512484 2 2 0x142800000000f8000000013a700000004d80, segment 23269689 1 1 0x146000000004d80, segment 70320128 1 1 0x148000000004d80]),
  (61,[segment 19340599 2 3 0x502000000013e780000000e80000000138700000004d00, segment 70320128 1 1 0x142000000004d00]),
  (57,[segment 16035746 2 2 0x13a700000000d80000000134640000004c00, segment 22629930 1 2 0x4f9f00000013c000000004c00, segment 70320128 1 1 0x13e000000004c00]),
  (52,[segment 19675693 2 2 0x136680000000c80000000130600000004b00, segment 70320128 1 1 0x138000000004b00]),
  (47,[segment 18470149 2 2 0x1305c0000000b0000000012c580000004a00, segment 70320128 1 1 0x132000000004a00]),
  (41,[segment 14863481 1 2 0x4a94000000026000000004900, segment 20200024 1 1 0x12a000000004900, segment 70320128 1 1 0x12c000000004900]),
  (35,[segment 19689262 1 2 0x4911000000020000000004780, segment 70320128 1 1 0x124000000004780])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_160 : Block grid 20 10 160 168 425 :=
  intervalBlock 20 160 b20_160 (by decide +kernel)

def b20_168 : List (ℕ × List Piece) := [
  (28,[segment 70320128 1 2 0x470e00000001a000000004600]),
  (17,[segment 70320128 1 2 0x440800000010e000000004380]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_168 : Block grid 20 10 168 176 45 :=
  intervalBlock 20 168 b20_168 (by decide +kernel)

def b20_176 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_176 : Block grid 20 10 176 184 0 :=
  intervalBlock 20 176 b20_176 (by decide +kernel)

def b20_184 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_184 : Block grid 20 10 184 192 0 :=
  intervalBlock 20 184 b20_184 (by decide +kernel)

def b20_192 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_192 : Block grid 20 10 192 200 0 :=
  intervalBlock 20 192 b20_192 (by decide +kernel)

def b20_200 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_200 : Block grid 20 10 200 208 0 :=
  intervalBlock 20 200 b20_200 (by decide +kernel)

def b20_208 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_208 : Block grid 20 10 208 216 0 :=
  intervalBlock 20 208 b20_208 (by decide +kernel)

def b20_216 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_216 : Block grid 20 10 216 224 0 :=
  intervalBlock 20 216 b20_216 (by decide +kernel)

def b20_224 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_224 : Block grid 20 10 224 232 0 :=
  intervalBlock 20 224 b20_224 (by decide +kernel)

def b20_232 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_232 : Block grid 20 10 232 240 0 :=
  intervalBlock 20 232 b20_232 (by decide +kernel)

def b20_240 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (4,[segment 70320128 0 1 0x384])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_240 : Block grid 20 10 240 248 4 :=
  intervalBlock 20 240 b20_240 (by decide +kernel)

def b20_248 : List (ℕ × List Piece) := [
  (7,[segment 460644 1 1 0x100c0383b20306, segment 70320128 0 1 0x402]),
  (8,[segment 653190 1 1 0x100804fbc30306, segment 70320128 0 1 0x401]),
  (8,[segment 835667 1 2 0x383000000104040000004204, segment 70320128 0 1 0x380]),
  (7,[segment 1129105 1 2 0x430600000000a040000004204, segment 1137690 0 1 0x300, segment 70320128 0 1 0x300]),
  (7,[segment 1270737 1 2 0x4285000000006000000004080, segment 70320128 1 1 0x108000000004080]),
  (8,[segment 70320128 1 3 0x108100000004183000000104000000004100]),
  (5,[segment 70320128 1 2 0x4102000000102000000004080]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_248 : Block grid 20 10 248 256 50 :=
  intervalBlock 20 248 b20_248 (by decide +kernel)

def b20_256 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_256 : Block grid 20 10 256 264 0 :=
  intervalBlock 20 256 b20_256 (by decide +kernel)

def b20_264 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_264 : Block grid 20 10 264 272 0 :=
  intervalBlock 20 264 b20_264 (by decide +kernel)

def b20_272 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_272 : Block grid 20 10 272 280 0 :=
  intervalBlock 20 272 b20_272 (by decide +kernel)

def b20_280 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_280 : Block grid 20 10 280 288 0 :=
  intervalBlock 20 280 b20_280 (by decide +kernel)

def b20_288 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_288 : Block grid 20 10 288 296 0 :=
  intervalBlock 20 288 b20_288 (by decide +kernel)

def b20_296 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_296 : Block grid 20 10 296 304 0 :=
  intervalBlock 20 296 b20_296 (by decide +kernel)

def b20_304 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_304 : Block grid 20 10 304 312 0 :=
  intervalBlock 20 304 b20_304 (by decide +kernel)

def b20_312 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_312 : Block grid 20 10 312 320 0 :=
  intervalBlock 20 312 b20_312 (by decide +kernel)

def b20_320 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_320 : Block grid 20 10 320 328 0 :=
  intervalBlock 20 320 b20_320 (by decide +kernel)

def b20_328 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_328 : Block grid 20 10 328 336 0 :=
  intervalBlock 20 328 b20_328 (by decide +kernel)

def b20_336 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (15,[segment 70320128 1 2 0x438700000010c000000004300]),
  (24,[segment 13575878 1 2 0x460b000000114000000004500, segment 70320128 1 1 0x118000000004500])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_336 : Block grid 20 10 336 344 39 :=
  intervalBlock 20 336 b20_336 (by decide +kernel)

def b20_344 : List (ℕ × List Piece) := [
  (32,[segment 16408660 2 2 0x1203c000000070000000011c380000004680, segment 70320128 1 1 0x122000000004680]),
  (38,[segment 15837025 2 3 0x4993000000124440000004800000000122440000004800, segment 70320128 1 1 0x128000000004800]),
  (43,[segment 16977354 2 3 0x4b1600000012a5000000009800000001264c0000004900, segment 70320128 1 1 0x12e000000004900]),
  (46,[segment 16996888 2 2 0x130580000000a8000000012a540000004980, segment 70320128 1 1 0x132000000004980]),
  (51,[segment 13336980 2 2 0x134600000000b8000000012e580000004a80, segment 18740309 1 2 0x4e1c000000136000000004a80, segment 70320128 1 1 0x138000000004a80]),
  (54,[segment 17830288 2 3 0x4e9d000000138680000000c80000000130600000004b00, segment 70320128 1 1 0x13c000000004b00]),
  (58,[segment 16633729 3 2 0x4f1c000000036000000004d1a000000132600000004b80, segment 70320128 1 2 0x50a000000013e000000004b80]),
  (59,[segment 15222421 2 2 0x13e780000000e80000000134640000004c00, segment 20212455 1 1 0x142000000004c00, segment 70320128 1 1 0x144000000004c00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_344 : Block grid 20 10 344 352 381 :=
  intervalBlock 20 344 b20_344 (by decide +kernel)

def b20_352 : List (ℕ × List Piece) := [
  (64,[segment 17683790 3 3 0x1448800000050a000000003e000000004e1c000000136680000004c80, segment 70320128 1 2 0x52a4000000146000000004c80]),
  (66,[segment 17843716 4 2 0x14688000000108000000013a740000004e1c000000136680000004c80, segment 70320128 1 2 0x53a600000014a000000004c80]),
  (68,[segment 17855220 3 2 0x52a4000000046000000004f1e0000001386c0000004d00, segment 70320128 1 2 0x542700000014c000000004d00]),
  (70,[segment 17762739 4 2 0x14c94000000120000000013e7c0000004f1e0000001386c0000004d00, segment 21007130 1 2 0x552800000014e000000004d00, segment 70320128 1 2 0x5529000000150000000004d00]),
  (69,[segment 18727162 2 2 0x150a000000013000000001386c0000004d00, segment 21057508 1 1 0x152000000004d00, segment 70320128 1 1 0x154000000004d00]),
  (73,[segment 19361933 4 2 0x152a0000000138000000013e7c0000004f1e0000001386c0000004d00, segment 70320128 1 2 0x56ab000000154000000004d00]),
  (75,[segment 18129244 3 2 0x552a0000000520000000050a100000013c700000004d80, segment 20905886 1 2 0x572c000000056000000004d80, segment 70320128 1 2 0x57ad000000158000000004d80]),
  (76,[segment 19405125 4 2 0x156ac0000001500000000140800000004f1d0000001386c0000004d00, segment 70320128 1 2 0x582e00000005a000000004d00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_352 : Block grid 20 10 352 360 561 :=
  intervalBlock 20 352 b20_352 (by decide +kernel)

def b20_360 : List (ℕ × List Piece) := [
  (78,[segment 19015051 5 2 0x562c0000000560000000050a1000000140800000004f1d0000001386c0000004d00, segment 20670554 1 2 0x192f00000005c000000004d00, segment 70320128 1 2 0x593000000005e000000004d00]),
  (79,[segment 19733571 6 2 0x15cb80000001680000000140800000004f9f00000013c780000004e9d000000138700000004d00, segment 70320128 1 2 0x59b1000000060000000004d00]),
  (81,[segment 19749946 7 2 0x57af00000005c00000000502000000013e7c0000004f1e00000013a740000004e1c0000001366c0000004d00, segment 70320128 1 2 0x1ab2000000062000000004d00]),
  (81,[segment 19698992 7 2 0x583000000005e00000000502000000013e7c0000004f1e00000013a740000004e1c0000001366c0000004c80, segment 70320128 1 2 0x1b33000000064000000004c80]),
  (82,[segment 19338925 7 2 0x58b100000006000000000502000000013e7c0000004f1e00000013a740000004e1c0000001366c0000004c80, segment 19886473 1 2 0x5bb4000000066000000004c80, segment 70320128 1 2 0x5bb4000000066000000004c80]),
  (82,[segment 19068792 8 1 0x188000000014284000000502000000013e7c0000004f1e00000013a740000004e1c0000001366c0000004c00, segment 19651227 1 2 0x5c35000000068000000004c00, segment 70320128 1 2 0x5c35000000068000000004c00]),
  (82,[segment 18780039 8 1 0x190000000014284000000502000000013e7c0000004f1e00000013a740000004e1c0000001366c0000004b80, segment 19396957 1 2 0x5cb600000006a000000004b80, segment 70320128 1 2 0x5cb600000006a000000004b80]),
  (82,[segment 18634172 8 1 0x19800000001448800000050a1000000140800000004f9f00000013c780000004e9d000000138700000004b00, segment 70320128 1 2 0x5d3700000006c000000004b00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_360 : Block grid 20 10 360 368 647 :=
  intervalBlock 20 360 b20_360 (by decide +kernel)

def b20_368 : List (ℕ × List Piece) := [
  (82,[segment 18413479 8 1 0x1a000000001448800000050a1000000140800000004f9f00000013c780000004e9d000000138700000004a80, segment 70320128 1 2 0x5db800000006e000000004a80]),
  (82,[segment 18003634 8 1 0x1a800000001468c000000512200000014284000000502000000013e7c0000004f1e00000013a740000004a00, segment 18536036 1 2 0x1e39000000070000000004a00, segment 70320128 1 2 0x1eb9000000070000000004a00]),
  (82,[segment 17527303 9 1 0x6c0000000052240000001468c000000512200000014284000000502000000013e7c0000004f1e00000013a740000004900, segment 18221821 1 2 0x1eb9000000070000000004980, segment 70320128 1 2 0x1eb9000000070000000004980]),
  (82,[segment 16802812 8 1 0x1b0000000014a9400000052240000001468c0000005122000000142800000004f9e00000013a700000004800, segment 17890729 1 2 0x1f3a000000072000000004900, segment 70320128 1 2 0x1f3a000000072000000004980]),
  (83,[segment 16430742 9 1 0x6e00000000532600000014a9400000052240000001468800000050a000000013e780000004e9c0000001366c0000004700, segment 17542717 1 2 0x1fbb000000074000000004900, segment 70320128 1 2 0x1fbb000000074000000004980]),
  (82,[segment 15939140 8 1 0x1c0000000014e9c00000053260000001488c00000051210000001407c0000004f1d0000001386c0000004600, segment 17211002 1 2 0x1fbb000000074000000004880, segment 70320128 1 2 0x203b000000074000000004980]),
  (83,[segment 14952925 7 1 0x720000000053a600000014a9000000051a1000000140780000004e9b000000134640000004480, segment 16806555 2 2 0x80f00000001d80000000142840000004800, segment 70320128 1 2 0x20bc000000076000000004900]),
  (84,[segment 13789004 8 1 0x1c80000000152a000000053a600000014a8c000000511f00000013c6c0000004d1800000012e580000004280, segment 16352915 4 2 0x80f00000001d800000001468c0000005122000000142840000004780, segment 70320128 1 2 0x20bc000000076000000004900])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_368 : Block grid 20 10 368 376 660 :=
  intervalBlock 20 368 b20_368 (by decide +kernel)

def b20_376 : List (ℕ × List Piece) := [
  (79,[segment 12415105 5 1 0x74045eb84095a800000014e90000000519f00000013c680000004c96, segment 16002260 1 2 0x203c000000076000000004680, segment 70320128 1 1 0x78000000004880]),
  (84,[segment 12013629 6 1 0x1d0116ea07a5aa45ba81e94240000001467c0000004f1a000000132580000004a94, segment 15532983 5 2 0x20bd0000000780000000052240000001468c0000005122000000142840000004680, segment 70320128 1 2 0x213d000000078000000004800]),
  (83,[segment 12433575 7 1 0x76045edc5396ab17b714e549c00000053230000001447c0000004f1b000000134600000004b96, segment 15250367 3 2 0x213d0000000780000000051a3000000144880000004680, segment 70320128 1 2 0x21be00000007a000000004800]),
  (84,[segment 12044322 7 1 0x76045be411172b16f9044549c00000053230000001447c0000004f1b000000134600000004b96, segment 14785562 5 2 0x213e00000007a0000000052240000001468c0000005122000000142840000004600, segment 70320128 1 2 0x21be00000007a000000004780]),
  (82,[segment 11989382 7 1 0x78085b78c3172d16de30c58a45b78c3142500000014884000000501d000000138680000004c98, segment 14446849 2 2 0x86f80000001e800000001468c0000004600, segment 70320128 1 2 0x223e00000007a000000004700]),
  (82,[segment 11563317 7 1 0x780858389a972d160e26a58a458389a942500000014884000000501d000000138680000004c98, segment 13989512 3 2 0x21be00000007a0000000052240000001468c0000004580, segment 70320128 1 2 0x223f00000007c000000004680]),
  (80,[segment 11392210 7 1 0x780c56ea69172c15ba9a456a056ea6913a400000014684000000501e00000013a6c0000004d19, segment 13575880 1 3 0x891000000021be00000007a000000004500, segment 70320128 1 2 0x223f00000007c000000004600]),
  (80,[segment 10930789 7 1 0x781053653297ae14d94ca5aa4536532942400000014684000000501e00000013a6c0000004d19, segment 13152943 2 3 0x2244000000086f80000001e80000000148900000004480, segment 70320128 1 2 0x22bf00000007c000000004580])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_376 : Block grid 20 10 376 384 654 :=
  intervalBlock 20 376 b20_376 (by decide +kernel)

def b20_384 : List (ℕ × List Piece) := [
  (78,[segment 10938423 7 1 0x7a1053741b972d14dd06e58a453741b942500000014888000000509f00000013c740000004e1b, segment 12670906 1 2 0x223f00000007c000000004400, segment 70320128 1 2 0x22bf00000007c000000004500]),
  (78,[segment 10493469 7 1 0x7a14500f0e97ad1403c3a58a4500f0e942500000014888000000509f00000013c740000004e1b, segment 12200945 2 2 0x88fc0000001f0017457e24e9c0000004380, segment 70320128 1 2 0x22bf00000007c000000004480]),
  (77,[segment 9911563 6 1 0x1e8612e7a165eac4b9e85952612e7a164a884b9e85909f00000013c740000004e1b, segment 11742253 2 2 0x88fc0000001f00166585a4e9c0000004300, segment 11803298 1 2 0x22bf00000007c000000004400, segment 70320128 1 2 0x22bf00000007c000000004400]),
  (76,[segment 9612581 6 1 0x1e861255a4a60b449569296281255a4a4e9049569291a10000001407c0000004f1d, segment 11318336 2 2 0x88fc0000001f00159688050a00000004280, segment 70320128 1 2 0x22bf00000007c000000004380]),
  (75,[segment 9015983 5 1 0x7a1c44c957982c113255e569844c95792a2113255e427c0000004f1d, segment 10853779 3 2 0x223f00000007c0052cec9942814b3b264e9c0000004180, segment 70320128 1 2 0x22bf00000007c000000004300]),
  (73,[segment 8706884 5 1 0x7a20426da217ab109b6885498426da212a2109b688427c426da20f1d, segment 10455876 2 2 0x88fc0000001f0013f168850a00000004100, segment 70320128 1 2 0x22bf00000007c000000004200]),
  (71,[segment 8507970 5 1 0x7a2440e92117ac103a484569c40e9211323103a484448040e9210f9e, segment 10013941 1 2 0x223f00000007c000000004080, segment 70320128 1 2 0x22bf00000007c000000004180]),
  (69,[segment 8017310 4 1 0x1e8a0f4ab3c60b03d2acf15a70f4ab3c4c8c3d2acf1120, segment 9562332 0 2 0x88fc0000001f00, segment 70320128 0 2 0x8afc0000001f00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_384 : Block grid 20 10 384 392 597 :=
  intervalBlock 20 384 b20_384 (by decide +kernel)

def b20_392 : List (ℕ × List Piece) := [
  (69,[segment 7778853 5 1 0x7a2c3b5912982d0ed644a58a03b591293a40ed644a46843b5912901f, segment 9102953 0 3 0x2244000000086f80000001e80, segment 70320128 0 2 0x88fc0000001f00]),
  (68,[segment 7270624 5 1 0x7a30377870182d0dde1c058a037787013a40dde1c04684377870101f, segment 8617172 1 3 0x891000000021be00000007a0841be6a1428, segment 70320128 0 2 0x88f80000001e80]),
  (66,[segment 6998296 5 1 0x7a3435648c182e0d592305aa435648c14250d59230488835648c10a0, segment 8136304 1 2 0x21be00000007a0c3e133814a9, segment 70320128 0 2 0x88f80000001e81]),
  (64,[segment 6474568 5 1 0x78383165a4182f0c596905ca83165a414a50c5969048883165a410a0, segment 7661299 1 3 0x870c000000213e00000007a143a737994a9, segment 70320128 0 2 0x86f80000001e83]),
  (62,[segment 6171604 5 1 0x783c2f15ea182f0bc57a85ca82f15ea14a60bc57a84a8c2f15ea1121, segment 7178238 0 3 0x21c3000000084f80000001e86, segment 70320128 0 2 0x86f80000001e85]),
  (60,[segment 5765246 5 1 0x78402bfc3f182f0aff0fc5cac2bfc3f15270aff0fc4c902bfc3f11a2, segment 6659049 0 2 0x84f80000001e87, segment 70320128 0 2 0x84f80000001e86]),
  (57,[segment 5255758 5 1 0x764828192718300a0649c5eb028192715a70a0649c4c9028192711a2, segment 6133774 0 2 0x82f40000001e09, segment 70320128 0 2 0x84f40000001e08]),
  (55,[segment 4805661 4 1 0x1d93092a83a5eb024aa0e95a7092a83a4c9024aa0e91a2, segment 5600389 0 3 0x20c1000000080f40000001e0b, segment 70320128 0 2 0x82f40000001e0a])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_392 : Block grid 20 10 392 400 501 :=
  intervalBlock 20 392 b20_392 (by decide +kernel)

def b20_400 : List (ℕ × List Piece) := [
  (53,[segment 4316121 4 1 0x1d14083b7b260b820edec96a9083b7b2509420edec9223, segment 5061337 1 3 0x81000000001fbc00000007634269d6c94a9, segment 70320128 0 2 0x80f00000001d8c]),
  (50,[segment 3820721 4 1 0x1c96074996260b81d265896a9074996250941d26589223, segment 4523773 1 2 0x1fbc0000000763c22837e952a, segment 70320128 0 2 0x7ef00000001d8e]),
  (47,[segment 3504805 5 1 0x725c1abd5297af06af54a5cac1abd52952706af54a4c941abd529224, segment 3993356 0 2 0x7cec0000001d10, segment 70320128 0 2 0x7cec0000001d10]),
  (42,[segment 3008074 3 1 0x706416f325172b05bcc94549c16f3251325, segment 3450691 0 2 0x78e80000001c93, segment 70320128 0 2 0x7ae80000001c92]),
  (40,[segment 2501284 3 1 0x6e68131552172b04c5548549c1315521325, segment 2901262 1 2 0x1db900000007054162287152a, segment 70320128 0 2 0x78e40000001c14]),
  (36,[segment 2055992 3 1 0x6c700faf9c172c03ebe7056a00faf9c13a6, segment 2362797 0 2 0x74e00000001b97, segment 70320128 0 2 0x74e00000001b97]),
  (32,[segment 1479814 3 1 0x68780b4a43172d02d290c58a00b4a4313a6, segment 1807612 1 2 0x1c3700000006c680dca7e15ab, segment 70320128 0 2 0x70dc0000001b19]),
  (26,[segment 1116424 3 1 0x668408848416aa022121052a008848413a7, segment 70320128 0 2 0x6cd40000001a1d])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_400 : Block grid 20 10 400 408 326 :=
  intervalBlock 20 400 b20_400 (by decide +kernel)

def b20_408 : List (ℕ × List Piece) := [
  (18,[segment 621043 2 1 0x18a4012f3e658b004bcf995a9, segment 70320128 0 1 0x1921]),
  (8,[segment 146023 2 1 0x16a800474ce56ac011d33952a, segment 70320128 0 1 0x1727]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_408 : Block grid 20 10 408 416 26 :=
  intervalBlock 20 408 b20_408 (by decide +kernel)

def b20_416 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_416 : Block grid 20 10 416 424 0 :=
  intervalBlock 20 416 b20_416 (by decide +kernel)

def b20_424 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (12,[segment 70320128 1 1 0x10a000000004280]),
  (25,[segment 70320128 1 2 0x460c000000116000000004580]),
  (34,[segment 70320128 1 3 0x12244000000481000000011e000000004780]),
  (41,[segment 13885803 2 2 0x1284c00000049000000001264c0000004900, segment 70320128 1 1 0x12a000000004900]),
  (47,[segment 12930687 2 2 0x12e580000004a8000000012c580000004a80, segment 70320128 1 1 0x130000000004a80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_424 : Block grid 20 10 424 432 159 :=
  intervalBlock 20 424 b20_424 (by decide +kernel)

def b20_432 : List (ℕ × List Piece) := [
  (52,[segment 10437975 2 3 0x4d1a000000132600000004b80000000132640000004b80, segment 14829630 1 1 0x136000000004b80, segment 70320128 1 1 0x138000000004b80]),
  (58,[segment 11692553 2 3 0x4e9d0000001386c0000004d000000001366c0000004d00, segment 70320128 1 1 0x13c000000004d00]),
  (61,[segment 7883360 1 3 0x13e7c0000004f1d000000138000000004e00, segment 11898698 1 1 0x13e000000004e00, segment 70320128 1 1 0x142000000004e00]),
  (66,[segment 7940884 2 2 0x1427c0000004f00000000140800000004f00, segment 11559582 1 1 0x144000000004f00, segment 70320128 1 1 0x146000000004f00]),
  (69,[segment 7531723 2 2 0x144800000004f80000000142800000004f80, segment 10905638 1 1 0x148000000004f80, segment 13518047 1 1 0x14a000000004f80, segment 70320128 1 1 0x14c000000004f80]),
  (73,[segment 6828604 2 2 0x148880000005080000000146880000005080, segment 10050360 1 1 0x14c000000005080, segment 12654137 1 1 0x14e000000005080, segment 70320128 1 1 0x150000000005080]),
  (77,[segment 5922675 2 2 0x14c90000000518000000014a900000005180, segment 9048754 1 2 0x542800000014e000000005180, segment 11658619 1 1 0x152000000005180, segment 70320128 1 1 0x154000000005180]),
  (80,[segment 7937809 2 2 0x15098000000128000000014c940000005200, segment 12664949 1 1 0x154000000005200, segment 70320128 1 1 0x158000000005200])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_432 : Block grid 20 10 432 440 536 :=
  intervalBlock 20 432 b20_432 (by decide +kernel)

def b20_440 : List (ℕ × List Piece) := [
  (84,[segment 9376380 2 3 0x55ab000000154a00000001380000000150a00000005300, segment 70320128 1 1 0x158000000005300]),
  (86,[segment 8113920 2 2 0x156a40000001400000000152a00000005380, segment 12313996 1 1 0x15a000000005380, segment 70320128 1 1 0x15e000000005380]),
  (90,[segment 9131076 2 3 0x572e00000015aac0000001500000000154a40000005400, segment 12807098 1 1 0x160000000005400, segment 70320128 1 1 0x162000000005400]),
  (92,[segment 7749617 2 2 0x15cb00000001580000000158a80000005480, segment 11734253 1 2 0x58b1000000160000000005480, segment 13164719 1 1 0x164000000005480, segment 70320128 1 1 0x166000000005480]),
  (95,[segment 8534196 2 2 0x160b4000000160000000015ab00000005580, segment 12169391 1 1 0x164000000005580, segment 70320128 1 1 0x168000000005580]),
  (98,[segment 7085647 2 2 0x162b8000000168000000015eb40000005600, segment 10976574 1 2 0x5a34000000166000000005600, segment 12516143 1 1 0x16a000000005600, segment 70320128 1 1 0x16a000000005600]),
  (99,[segment 9660098 2 3 0x5a34000000164bc000000170000000015cb40000005600, segment 13911159 1 1 0x16a000000005600, segment 70320128 1 1 0x16e000000005600]),
  (102,[segment 10067531 2 3 0x5ab5000000168c0000000178000000015eb80000005680, segment 14110006 1 1 0x16e000000005680, segment 70320128 1 1 0x172000000005680])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_440 : Block grid 20 10 440 448 746 :=
  intervalBlock 20 440 b20_440 (by decide +kernel)

def b20_448 : List (ℕ × List Piece) := [
  (105,[segment 8669864 2 3 0x5b3600000016ac40000001800000000162bc0000005700, segment 13235578 1 2 0x5cb800000016e000000005700, segment 70320128 1 1 0x174000000005700]),
  (106,[segment 10674796 2 3 0x5c3800000016cc80000001880000000162c00000005780, segment 14440599 1 1 0x172000000005780, segment 70320128 1 1 0x176000000005780]),
  (109,[segment 10897452 2 3 0x5cb9000000170d00000001980000000164c00000005780, segment 15333796 1 2 0x5e3b000000174000000005780, segment 70320128 1 1 0x17a000000005780]),
  (111,[segment 9536283 2 2 0x172d40000001a00000000168c40000005800, segment 14686045 1 2 0x5ebb000000174000000005800, segment 15490892 1 1 0x17a000000005800, segment 70320128 1 1 0x17c000000005800]),
  (114,[segment 11222602 2 4 0x178f00000005dbb000000174d80000001a80000000168c80000005880, segment 15612555 1 2 0x5fbd000000178000000005880, segment 70320128 1 1 0x17e000000005880]),
  (115,[segment 11332887 2 3 0x5ebd000000176dc0000001b0000000016ac80000005880, segment 15707448 1 2 0x603e00000017a000000005880, segment 16365839 1 1 0x180000000005880, segment 70320128 1 1 0x180000000005880]),
  (117,[segment 12716599 2 3 0x5f3d000000178e00000001b8000000016ac80000005880, segment 16977467 1 2 0x613f00000017c000000005880, segment 70320128 1 2 0x6242000000182000000005880]),
  (118,[segment 12753741 2 2 0x17ce80000001c8000000016ccc0000005900, segment 17148831 1 2 0x61c000000017e000000005900, segment 70320128 1 1 0x184000000005900])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_448 : Block grid 20 10 448 456 895 :=
  intervalBlock 20 448 b20_448 (by decide +kernel)

def b20_456 : List (ℕ × List Piece) := [
  (121,[segment 12767051 3 2 0x5fbb000000074000000005c3700000016ccc0000005900, segment 17262121 1 3 0x18b140000006241000000180000000005900, segment 70320128 1 2 0x6343000000184000000005900]),
  (122,[segment 13910603 3 2 0x603c000000076000000005c3700000016ccc0000005900, segment 18217195 1 2 0x6342000000182000000005900, segment 70320128 1 2 0x63c4000000186000000005900]),
  (124,[segment 13878697 3 2 0x60be00000007a000000005cb800000016ecc0000005900, segment 18404577 1 3 0x1912000000063c2000000182000000005900, segment 70320128 1 2 0x64c5000000188000000005900]),
  (125,[segment 14877255 3 2 0x613f00000007c000000005cb800000016ecc0000005900, segment 19077311 1 3 0x195280000006443000000184000000005900, segment 70320128 1 2 0x654600000018a000000005900]),
  (126,[segment 15772816 3 2 0x61c000000007e000000005cb800000016ecc0000005900, segment 19467883 1 2 0x6545000000088000000005900, segment 70320128 1 2 0x65c600000018a000000005900]),
  (127,[segment 15697000 3 2 0x624000000007e000000005cb800000016ecc0000005900, segment 19759866 1 2 0x65c600000008a000000005900, segment 70320128 1 2 0x664700000018c000000005900]),
  (128,[segment 16500705 3 2 0x62c000000007e000000005cb800000016ecc0000005900, segment 20155282 1 2 0x664700000008c000000005900, segment 70320128 1 2 0x674800000008e000000005900]),
  (130,[segment 17230057 3 3 0x18f1c000000634000000007e000000005cb800000016ecc0000005900, segment 20563724 1 2 0x674800000008e000000005900, segment 70320128 1 2 0x67c9000000090000000005900])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_456 : Block grid 20 10 456 464 1003 :=
  intervalBlock 20 456 b20_456 (by decide +kernel)

def b20_464 : List (ℕ × List Piece) := [
  (131,[segment 17897038 3 3 0x1911c000000633f00000007c000000005cb800000016ecc0000005900, segment 20906589 1 2 0x67ca000000092000000005900, segment 70320128 1 2 0x684b000000094000000005900]),
  (132,[segment 18508398 3 3 0x1932000000063be00000007a000000005cb800000016ecc0000005900, segment 21237696 1 2 0x684b000000094000000005900, segment 70320128 1 2 0x68cc000000096000000005900]),
  (133,[segment 19071572 3 3 0x1952000000063be00000007a000000005cb700000016cc80000005880, segment 21558148 1 3 0x1a74c00000068cc000000096000000005880, segment 70320128 1 2 0x694d000000098000000005880]),
  (134,[segment 19592185 3 4 0x65cb00000019524000000643d000000078000000005cb700000016cc80000005880, segment 21873203 1 2 0x69cd000000098000000005880, segment 70320128 1 2 0x6a4e00000009a000000005880]),
  (135,[segment 20074705 3 4 0x664c0000001972800000024bd000000078000000005cb700000016cc80000005880, segment 22176032 1 2 0x6a4e00000009a000000005880, segment 70320128 1 2 0x6acf00000009c000000005880]),
  (135,[segment 20983332 4 4 0x19b34000000664b000000094f00000001d80000000174e80000005bb5000000168c40000005800, segment 22446503 1 2 0x6acf00000009c000000005800, segment 70320128 1 2 0x6b4f00000009c000000005800]),
  (135,[segment 21213577 5 3 0x19b34000000263b000000074000000005d3a00000016ed80000005ab3000000164c00000005780, segment 22584838 1 2 0x6b5000000009e000000005780, segment 70320128 1 2 0x2bd000000009e000000005780]),
  (136,[segment 21767787 6 3 0x674e00000009ae80000001c80000000172e40000005bb600000016ad000000059b2000000162c00000005780, segment 70320128 1 2 0x6bd10000000a0000000005780])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_464 : Block grid 20 10 464 472 1071 :=
  intervalBlock 20 464 b20_464 (by decide +kernel)

def b20_472 : List (ℕ × List Piece) := [
  (136,[segment 21995651 7 3 0x19f3c0000002739000000070000000005c3800000016edc0000005b3600000016ad000000059b2000000162c00000005700, segment 70320128 1 2 0x2c520000000a2000000005700]),
  (136,[segment 22020189 8 2 0x9ee00000001b80000000172e40000005c3800000016edc0000005b3600000016ad000000059b2000000162c00000005680, segment 70320128 1 2 0x2cd30000000a4000000005680]),
  (137,[segment 22112746 8 2 0xa0dc0000001b00000000172e40000005c3800000016edc0000005b3600000016ad000000059b2000000162c00000005680, segment 70320128 1 2 0x2d530000000a4000000005680]),
  (137,[segment 22180829 9 2 0x28b600000006a000000005cb9000000170e00000005bb700000016cd80000005ab5000000168cc0000005931000000160c00000005600, segment 70320128 1 2 0x2dd40000000a6000000005600]),
  (137,[segment 22209845 10 2 0xa2d40000001a00000000172e40000005c3800000016edc0000005b3600000016ad40000005a33000000164c4000000583000000015ebc0000005580, segment 70320128 1 2 0x2e550000000a8000000005580]),
  (137,[segment 22249933 12 2 0xa4d00000001980000000172e40000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc0000005500, segment 70320128 1 2 0x2ed60000000aa000000005500]),
  (136,[segment 22246757 11 2 0x29b3000000064000000005cb9000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c00000005480, segment 22990293 1 2 0x2ed60000000aa000000005480, segment 70320128 1 2 0x2ed60000000aa000000005480]),
  (136,[segment 22219774 11 2 0x2a31000000060000000005cb9000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c00000005400, segment 22960357 1 2 0x2f570000000ac000000005400, segment 70320128 1 2 0x2f570000000ac000000005400])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_472 : Block grid 20 10 472 480 1092 :=
  intervalBlock 20 472 b20_472 (by decide +kernel)

def b20_480 : List (ℕ × List Piece) := [
  (136,[segment 22369679 11 2 0x2ab000000005e000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc0000005380, segment 70320128 1 2 0x2fd80000000ae000000005380]),
  (135,[segment 22313529 10 2 0xacbc0000001700000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c00000005300, segment 70320128 1 2 0x2fd80000000ae000000005300]),
  (135,[segment 22092148 11 2 0x2b2e00000005a000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc0000005280, segment 70320128 1 2 0x30590000000b0000000005280]),
  (134,[segment 22030480 11 2 0x2bac000000056000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc0000005180, segment 22608238 1 2 0x30d90000000b0000000005180, segment 70320128 1 2 0x30d90000000b0000000005180]),
  (133,[segment 21939181 10 2 0xb0ac000000150000000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc0000005100, segment 70320128 1 2 0x30da0000000b2000000005100]),
  (133,[segment 21680234 11 2 0x2c2a000000052000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc0000005080, segment 70320128 1 2 0x315a0000000b2000000005080]),
  (132,[segment 21484333 11 2 0x2ca800000004e000000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb80000004f80, segment 70320128 1 2 0x315b0000000b4000000005000]),
  (132,[segment 21309852 11 2 0x2d2700000004c000000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb80000004f00, segment 70320128 1 2 0x31dc0000000b6000000004f80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_480 : Block grid 20 10 480 488 1070 :=
  intervalBlock 20 480 b20_480 (by decide +kernel)

def b20_488 : List (ℕ × List Piece) := [
  (131,[segment 21015804 11 2 0x2d2600000004a000000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb80000004e80, segment 70320128 1 2 0x31dc0000000b6000000004f00]),
  (131,[segment 20961555 12 2 0xb694000000120027fb2267efc9fec899f3e27fb2267af49fec899e3c00000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc0000004d80, segment 70320128 1 2 0x325c0000000b6000000004e80]),
  (130,[segment 20818063 12 2 0xb68c000000110027b511e85089ed447a0c127b511e81009ed4479fbf27b511e7cf89ed4479ebd27b511e78f09ed4479dbb27b511e74e89ed4479cb927b511e70e00000004d00, segment 21492990 1 2 0x325d0000000b8000000004e00, segment 70320128 1 2 0x32dd0000000b8000000004e00]),
  (130,[segment 20976752 13 2 0x2e2300000004400a00a38224428028e0870ca00a38214228028e08304a00a38204028028e07efca00a381f3e28028e07af4a00a381e3c28028e076eca00a381d3a28028e072e40000004c00, segment 21935029 1 2 0x32dd0000000b8000000004d80, segment 70320128 1 2 0x32dd0000000b8000000004e00]),
  (130,[segment 21280010 13 2 0x2e2200000004200a25a8522442896a14870ca25a8521422896a148304a25a8520402896a147efca25a851f3d2896a1478f0a25a851dbb2896a1474e8a25a851cb92896a1470e00000004b80, segment 22344823 1 2 0x335e0000000ba000000004d00, segment 70320128 1 2 0x335e0000000ba000000004d80]),
  (129,[segment 21484726 10 2 0xba88000000108028fa96c8910a3ea5b21c328fa96c8508a3ea5b20c028fa96c7ef8a3ea5b1ebc28fa96c76e8a3ea5b1cb928fa96c70e00000004a80, segment 22750019 1 2 0x335e0000000ba000000004c80, segment 70320128 1 2 0x335e0000000ba000000004d00]),
  (129,[segment 21953202 12 2 0xba8c000000110029df5648910a77d5921c329df5648508a77d5920c129df56480fca77d591f3d29df56478eca77d591d3a29df56472e4a77d591c3829df5646edc0000004a00, segment 23133243 1 2 0x33df0000000bc000000004c00, segment 70320128 1 2 0x33df0000000bc000000004c80]),
  (128,[segment 22141066 11 2 0x2f2700000004c00a8ec4522c52a3b1148910a8ec4521c32a3b1148508a8ec4520c12a3b11480fca8ec451f3d2a3b11478eca8ec451d392a3b11470e00000004900, segment 23483077 1 2 0x33df0000000bc000000004b80, segment 70320128 1 2 0x345f0000000bc000000004c00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_488 : Block grid 20 10 488 496 1038 :=
  intervalBlock 20 488 b20_488 (by decide +kernel)

def b20_496 : List (ℕ × List Piece) := [
  (128,[segment 22454010 13 2 0x2f3d00000007800ab4f7d22c52ad3df48910ab4f7d21c32ad3df48508ab4f7d20c12ad3df480fcab4f7d1f3d2ad3df478ecab4f7d1d392ad3df470e0ab4f7d1bb72ad3df46cd80000004800, segment 23832279 1 2 0x345f0000000bc000000004b00, segment 70320128 1 2 0x345f0000000bc000000004b80]),
  (127,[segment 22657888 12 1 0x2f002b376c08b14acddb022442b376c0870cacddb021422b376c08300acddb01fbe2b376c07af0acddb01dba2b376c072e0acddb01bb72b376c06cd80000004780, segment 24138815 1 2 0x34600000000be000000004a80, segment 70320128 1 2 0x34e00000000be000000004b00]),
  (126,[segment 23020488 13 1 0xbe00afa1e422c52be87908910afa1e421c32be87908508afa1e420c12be879080fcafa1e41f3d2be879078ecafa1e41d392be879070e0afa1e41bb72be87906cd80000004680, segment 24445917 1 2 0x34600000000be000000004a00, segment 70320128 1 2 0x34e00000000be000000004a80]),
  (126,[segment 23112120 13 1 0xbe00b054dc22c52c153708910b054dc21c32c153708504b054dc203f2c153707cf4b054dc1e3b2c1537074e4b054dc1c372c153706cd8b054dc1ab52c1537068d00000004580, segment 24722864 1 2 0x34e00000000be000000004980, segment 70320128 1 2 0x34e00000000be000000004980]),
  (124,[segment 23182115 12 1 0x2f802c376468d18b0dd91a2c52c376468910b0dd91a1c22c376468300b0dd919fbe2c376467af0b0dd919dba2c3764672e0b0dd919bb62c376466ad40000004480, segment 24978272 1 2 0x34e00000000be000000004880, segment 70320128 1 2 0x34e00000000be000000004900]),
  (123,[segment 23400804 12 1 0x30002ca22c88d18b288b222c52ca22c88910b288b221c22ca22c88300b288b21fbe2ca22c87af0b288b21dba2ca22c872e0b288b21bb62ca22c86ad40000004380, segment 25216401 1 2 0x34e10000000c0000000004800, segment 70320128 1 2 0x35610000000c0000000004880]),
  (123,[segment 23601246 14 1 0x30002d040bc8d18b4102f22c52d040bc8910b4102f21c32d040bc8504b4102f203f2d040bc7cf4b4102f1e3b2d040bc74e4b4102f1c372d040bc6cd4b4102f1a342d040bc66cc0000004280, segment 25449268 1 2 0x35610000000c0000000004780, segment 70320128 1 2 0x35610000000c0000000004780]),
  (121,[segment 23425390 13 1 0xc000b2b8b723462cae2dc8b14b2b8b722432cae2dc8504b2b8b7203f2cae2dc7cf4b2b8b71e3b2cae2dc74e4b2b8b71c372cae2dc6cd4b2b8b71a332cae2dc64c80000004100, segment 25645036 1 2 0x35610000000c0000000004680, segment 70320128 1 2 0x35610000000c0000000004700])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_496 : Block grid 20 10 496 504 998 :=
  intervalBlock 20 496 b20_496 (by decide +kernel)

def b20_504 : List (ℕ × List Piece) := [
  (119,[segment 23193022 11 1 0xc004b0f2df24482c3cb7c8f1cb0f2df23452c3cb7c890cb0f2df21412c3cb7c80f8b0f2df1ebb2c3cb7c74e0b0f2df1bb62c3cb7c6ad0b0f2df19b2, segment 25824913 1 2 0x35610000000c0000000004580, segment 70320128 1 2 0x35e10000000c0000000004600]),
  (118,[segment 23742935 13 1 0xc004b524eba3c72d493ae8d18b524eba2c52d493ae890cb524eba1412d493ae80fcb524eb9f3d2d493ae78ecb524eb9d392d493ae70dcb524eb9b352d493ae68ccb524eb9932, segment 26020980 1 2 0x35610000000c0000000004500, segment 70320128 1 2 0x35e10000000c0000000004500]),
  (116,[segment 23774001 12 1 0x30022d586628f1cb56198a3462d586628b14b56198a2432d586628504b56198a03f2d586627cf4b561989e3b2d5866274e4b561989c372d586626cd4b561989a33, segment 26053916 1 2 0x35610000000c0000000004400, segment 70320128 1 2 0x35e10000000c0000000004480]),
  (114,[segment 24004430 12 1 0x30032dc8e9c8d18b723a722c52dc8e9c8910b723a721c22dc8e9c8300b723a71fbe2dc8e9c7af0b723a71dba2dc8e9c72e0b723a71bb62dc8e9c6ad0b723a719b3, segment 26035785 1 2 0x35610000000c0000000004300, segment 70320128 1 2 0x35e10000000c0000000004380]),
  (112,[segment 24086352 13 1 0xc014b7c3a823462df0ea08b14b7c3a822442df0ea0870cb7c3a821412df0ea080fcb7c3a81f3d2df0ea078ecb7c3a81d392df0ea070dcb7c3a81b352df0ea068d0b7c3a819b3, segment 26005742 1 2 0x35610000000c0000000004200, segment 70320128 1 2 0x35e10000000c0000000004200]),
  (109,[segment 24247114 12 1 0x30062e3f6948b14b8fda522442e3f694870cb8fda521422e3f6948300b8fda51fbe2e3f6947af0b8fda51dba2e3f69472e0b8fda51bb62e3f6946ad4b8fda51a34, segment 25961383 0 3 0x36670000000cd2c0000002500, segment 70320128 0 3 0x36e80000000cf400000002780]),
  (106,[segment 24192905 11 1 0xc020b893c4a2c52e24f128910b893c4a1c32e24f128508b893c4a0c02e24f127ef8b893c49ebc2e24f1276e8b893c49cb82e24f126ed8b893c49ab5, segment 25904453 0 3 0x35610000000c0340000000600, segment 70320128 0 3 0x35e10000000c0380000000680]),
  (103,[segment 24536933 14 1 0x300a2ecceca8910bb33b2a1c32ecceca8508bb33b2a0c12ecceca8100bb33b29fbf2ecceca7cf8bb33b29ebc2ecceca76e8bb33b29cb92ecceca70e0bb33b29bb72ecceca6cd8bb33b29ab5, segment 70320128 0 3 0x35e10000000c0400000000785])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb20_504 : Block grid 20 10 504 512 897 :=
  intervalBlock 20 504 b20_504 (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem band20 : Block grid 20 10 0 512 30458 :=
  (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb20_000 cb20_008) (EHP.Certificates.SexticBands.join cb20_016 cb20_024)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb20_032 cb20_040) (EHP.Certificates.SexticBands.join cb20_048 cb20_056))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb20_064 cb20_072) (EHP.Certificates.SexticBands.join cb20_080 cb20_088)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb20_096 cb20_104) (EHP.Certificates.SexticBands.join cb20_112 cb20_120)))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb20_128 cb20_136) (EHP.Certificates.SexticBands.join cb20_144 cb20_152)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb20_160 cb20_168) (EHP.Certificates.SexticBands.join cb20_176 cb20_184))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb20_192 cb20_200) (EHP.Certificates.SexticBands.join cb20_208 cb20_216)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb20_224 cb20_232) (EHP.Certificates.SexticBands.join cb20_240 cb20_248))))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb20_256 cb20_264) (EHP.Certificates.SexticBands.join cb20_272 cb20_280)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb20_288 cb20_296) (EHP.Certificates.SexticBands.join cb20_304 cb20_312))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb20_320 cb20_328) (EHP.Certificates.SexticBands.join cb20_336 cb20_344)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb20_352 cb20_360) (EHP.Certificates.SexticBands.join cb20_368 cb20_376)))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb20_384 cb20_392) (EHP.Certificates.SexticBands.join cb20_400 cb20_408)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb20_416 cb20_424) (EHP.Certificates.SexticBands.join cb20_432 cb20_440))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb20_448 cb20_456) (EHP.Certificates.SexticBands.join cb20_464 cb20_472)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb20_480 cb20_488) (EHP.Certificates.SexticBands.join cb20_496 cb20_504))))))


theorem summed (a total : ℕ) (h : 30457 ≤ total)
    (bl : Block grid a 10 0 512 total) :
    ∃ mass : ℕ → ℕ, 30457 ≤ ∑ i ∈ Finset.range 512, mass i ∧
      ∀ i : ℕ, i < 512 → RowBound grid a 10 i (mass i) := by
  obtain ⟨ms, hlen, hsum, hrows⟩ := bl
  have hn : ms.length = 512 := by omega
  refine ⟨fun i => ms[i]?.getD 0, ?_, ?_⟩
  · rw [← hn, mass_sum, hsum]
    exact h
  · intro i hi
    have r := rows_at (RowBound grid a 10) ms 0 i (by omega) hrows
    simpa only [zero_add] using r

end EHP.Certificates.SexticBands.ThreeQuarters

open EHP EHP.Certificates EHP.Certificates.SexticBands EHP.Certificates.SexticBands.ThreeQuarters Polynomial Complex Set Finset
open scoped ENNReal
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro F hF hd hc c4 c3 φ hφ phase
  obtain ⟨a, he, ph, mass, htotal, rows⟩ : ∃ a : ℕ, a+10 ≤ 2*grid.N ∧
      φ ∈ SexticCubic.angleCell 512 a 10 ∧ ∃ mass : ℕ → ℕ,
      30457 ≤ ∑ i ∈ Finset.range 512, mass i ∧
      ∀ i : ℕ, i < 512 → RowBound grid a 10 i (mass i) := by
    by_cases cut : φ ≤ (10:ℝ)*(Real.pi/512)
    · refine ⟨0, by decide, ?_, summed 0 30458 (by decide) band0⟩
      norm_num [SexticCubic.angleCell] at hφ cut ⊢
      exact ⟨hφ.1, cut⟩
    · have h₁₀ := (lt_of_not_ge cut).le
      by_cases last : φ ≤ (20:ℝ)*(Real.pi/512)
      · refine ⟨10, by decide, ?_, summed 10 30458 (by decide) band10⟩
        norm_num [SexticCubic.angleCell] at h₁₀ last ⊢
        exact ⟨h₁₀, last⟩
      · refine ⟨20, by decide, ?_, summed 20 30458 (by decide) band20⟩
        have lower := (lt_of_not_ge last).le
        have upper : φ ≤ (30:ℝ)*(Real.pi/512) := by linarith [hφ.2, Real.pi_pos]
        norm_num [SexticCubic.angleCell] at lower upper ⊢
        exact ⟨lower, upper⟩
  refine ⟨mass, htotal, ?_⟩
  intro i _ hi θ hθ
  have row := rows i hi
  have hcent : EHP.IsCentered F := by simpa [EHP.IsCentered,hd] using hc
  have hf : grid.fourth.Contains (1000*‖F.coeff 4‖) := by norm_num [grid,IntSpan.Contains,c4]
  have hg : 1000*‖F.coeff 3‖ ≤ (grid.third:ℝ) := by norm_num [grid]; linarith
  have th : θ ∈ SexticCubic.angleCell 512 i 1 := ⟨hθ.1.le,hθ.2.le⟩
  have w := row.witness (by decide) (by decide) (by decide) (by decide) he
    F hF hd hcent φ θ phase hf hg th ph
  have ww := witness_counts (by decide) w
  simpa only [grid,missingSlicePair,angle_count_zero_eq,curveIntersectionCount,normalProjection,Set.mem_setOf_eq,hd,Nat.reduceSub,Nat.cast_ofNat] using ww
