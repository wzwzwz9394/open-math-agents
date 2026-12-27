import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
-- Source: proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.lean
import Mathlib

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

noncomputable section
open Complex Polynomial Set
open EHP.Certificates.SexticBands EHP.Certificates.SexticCubic

namespace EHP.Certificates.SexticPhase

/- At a fixed interval for the phase of the quartic coefficient, the table
depends on the direction and the magnitude bin of the projected cubic coefficient. -/
structure Table where
  bins : ℕ
  stride : ℕ
  score : ℕ → ℕ → ℕ

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Table.edge (t : Table) (k : ℕ) : ℤ := (k:ℤ)*t.stride

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Table.meets (t : Table) (s : IntSpan) (k : ℕ) : Prop :=
  s.lo  ≤  t.edge (k+1) ∧ t.edge k  ≤  s.hi

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
instance (t : Table) (s : IntSpan) (k : ℕ) : Decidable (t.meets s k) := by
  unfold Table.meets
  infer_instance

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Table.lower (t : Table) (i : ℕ) (s : IntSpan) (cap : ℕ) : ℕ → ℕ
  | 0 => cap
  | k+1 => let prev := t.lower i s cap k
           if t.meets s k then min prev (t.score i k) else prev

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem Table.lower_le (t : Table) (i : ℕ) (s : IntSpan) (cap k n : ℕ)
    (lt : k < n) (touch : t.meets s k) : t.lower i s cap n  ≤  t.score i k := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases atEnd : k=n
    · subst k
      simpa only [Table.lower,if_pos touch] using min_le_right (t.lower i s cap n) (t.score i n)
    · have prev := ih (by omega)
      by_cases here : t.meets s n
      · exact (show t.lower i s cap (n+1)  ≤  t.lower i s cap n by
          simpa only [Table.lower,if_pos here] using min_le_left (t.lower i s cap n) (t.score i n)).trans prev
      · simpa only [Table.lower,if_neg here] using prev

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem exists_uniform_cell (m : ℕ) (hm : 0 < m) (x d : ℝ) (nonneg : 0 ≤ x)
    (upper : x  ≤  (m:ℝ)*d) :
    ∃ k : Fin m, (k.val:ℝ)*d  ≤  x ∧ x  ≤  ((k.val+1:ℕ):ℝ)*d := by
  induction m with
  | zero => omega
  | succ n ih =>
    by_cases last : (n:ℝ)*d ≤ x
    · exact ⟨⟨n,Nat.lt_succ_self n⟩,last,upper⟩
    · have hn : 0 < n := by
        by_contra! h
        have hn : n=0 := by omega
        simp only [hn,Nat.cast_zero,zero_mul] at last
        exact last nonneg
      obtain ⟨k,lo,hi⟩ := ih hn (le_of_lt (lt_of_not_ge last))
      exact ⟨⟨k.val,k.isLt.trans (Nat.lt_succ_self n)⟩,lo,hi⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def projectionRange (g : Grid) (i c h : ℕ) : IntSpan :=
  let s := FineStrip.sineRange g.N (3*i+c) (3+h)
  ⟨(g.third:ℤ)*s.absLo, (g.third:ℤ)*s.absHi⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem mem_projectionRange (g : Grid) (hN : 0 < g.N) (i c h : ℕ)
    (θ β : ℝ) (theta : θ∈angleCell g.N i 1) (beta : β∈angleCell g.N c h) :
    (projectionRange g i c h).Contains ((g.third:ℝ)*|65536*Real.sin (3*θ+β)|) := by
  have angles : 3*θ+β ∈ angleCell g.N (3*i+c) (3+h) := by
    constructor
    · have l := add_le_add (mul_le_mul_of_nonneg_left theta.1 (by norm_num : (0:ℝ) ≤ 3)) beta.1
      convert l using 1 <;> push_cast <;> ring
    · have u := add_le_add (mul_le_mul_of_nonneg_left theta.2 (by norm_num : (0:ℝ) ≤ 3)) beta.2
      convert u using 1 <;> push_cast <;> ring
  let s := FineStrip.sineRange g.N (3*i+c) (3+h)
  have inside : s.Contains (65536*Real.sin (3*θ+β)) :=
    FineStrip.sineRange_mem _ _ _ hN _ angles.1 angles.2
  have lo : (s.absLo:ℝ)  ≤  |65536*Real.sin (3*θ+β)| := by
    simp only [IntSpan.absLo,Int.cast_max,Int.cast_zero,Int.cast_neg,max_le_iff]
    exact ⟨abs_nonneg _,inside.1.trans (le_abs_self _),(neg_le_neg inside.2).trans (neg_le_abs _)⟩
  have hi : |65536*Real.sin (3*θ+β)|  ≤  (s.absHi:ℝ) := by
    simp only [IntSpan.absHi,Int.cast_max,Int.cast_neg]
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left (-(s.lo:ℝ)) (s.hi:ℝ))).trans
      (by simpa using inside.1),inside.2.trans (le_max_right _ _)⟩
  constructor
  · simpa [projectionRange,s] using mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg g.third : (0:ℝ) ≤ g.third)
  · simpa [projectionRange,s] using mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg g.third : (0:ℝ) ≤ g.third)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def GoodRow (g : Grid) (t : Table) (a w i : ℕ) : Prop :=
  ∀ k : Fin t.bins, ∃ s : Piece, s.stop=t.edge (k.val+1) ∧
    s.check (g.col a w i) g.H g.scale g.cap (t.score i k.val) (t.edge k.val)=true

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem checked_row (g : Grid) (t : Table) (a w i : ℕ) (col : CubicHeightColumn)
    (columnEq : g.col a w i = col) (ps : Array Piece)
    (ok : ∀ k : Fin t.bins, let s := ps[k.val]?.getD ⟨0,[],[]⟩
      s.stop=t.edge (k.val+1) ∧ s.check col g.H g.scale g.cap (t.score i k.val) (t.edge k.val)=true) :
    GoodRow g t a w i := by
  intro k
  exact ⟨_,(ok k).1,columnEq ▸ (ok k).2⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Rows (g : Grid) (t : Table) (a w l u : ℕ) : Prop :=
  ∀ i : ℕ, l  ≤  i → i  <  u → GoodRow g t a w i

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem rows_single {g : Grid} {t : Table} {a w i : ℕ} (ok : GoodRow g t a w i) :
    Rows g t a w i (i+1) := by
  intro j lo hi
  have e : j=i := by omega
  exact e ▸ ok

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem rows_join {g : Grid} {t : Table} {a w l m u : ℕ}
    (left : Rows g t a w l m) (right : Rows g t a w m u) : Rows g t a w l u := by
  intro i lo hi
  rcases lt_or_ge i m with h|h
  · exact left i lo h
  · exact right i h hi

/- The table entry selected by the phase of the cubic coefficient gives
a bound for the integral in height at every direction in the source cell. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem GoodRow.witness {g : Grid} {t : Table} {a w i c h : ℕ}
    (hN : 0 < g.N) (hH : 0 < g.H) (prod : g.H*g.scale=20000*65536)
    (heven : 2*(g.N/2)=g.N) (hend : a+w ≤ 2*g.N) (bins : 0 < t.bins)
    (extent : t.bins*t.stride=g.third*65536) (row : GoodRow g t a w i)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6) (hc : IsCentered p)
    (φ β θ : ℝ) (top : p.coeff 4=(‖p.coeff 4‖:ℂ)*exp ((φ:ℂ)*I))
    (low : ∀ v : ℝ, |(p.coeff 3*exp ((v:ℂ)*I)).im|=‖p.coeff 3‖*|Real.sin (v+β)|)
    (hf : g.fourth.Contains (1000*‖p.coeff 4‖)) (hg : 1000*‖p.coeff 3‖=g.third)
    (ang : θ∈angleCell g.N i 1) (ph : φ∈angleCell g.N a w) (lb : β∈angleCell g.N c h) :
    HeightWitness p θ g.H g.cap (t.lower i (projectionRange g i c h) (2*g.cap) t.bins) := by
  let r := (p.coeff 3*exp (((3*θ:ℝ):ℂ)*I)).im/20
  have exactR : |r|=‖p.coeff 3‖*|Real.sin (3*θ+β)|/20 := by
    dsimp only [r]
    rw [abs_div, low (3*θ), abs_of_pos (by norm_num : (0:ℝ) < 20)]
  let proj := (20000*65536:ℝ)*|r|
  have value : proj=(g.third:ℝ)*|65536*Real.sin (3*θ+β)| := by
    rw [←hg,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 65536)]
    dsimp only [proj]
    rw [exactR]
    ring
  have inside : (projectionRange g i c h).Contains proj := value ▸ mem_projectionRange g hN i c h θ β ang lb
  have e : (t.bins:ℝ)*t.stride=(g.third:ℝ)*65536 := by exact_mod_cast extent
  have factor : |65536*Real.sin (3*θ+β)|  ≤  65536 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 65536)]
    linarith only [abs_le.mpr (And.intro (Real.neg_one_le_sin (3*θ+β)) (Real.sin_le_one (3*θ+β)))]
  have upper : proj  ≤  (t.bins:ℝ)*t.stride := by rw [e,value]; gcongr
  obtain ⟨k,lo,hi⟩ := exists_uniform_cell t.bins bins proj t.stride
    (by dsimp only [proj]; positivity) upper
  have lo' : (t.edge k.val : ℝ)  ≤  proj := by simpa [Table.edge] using lo
  have hi' : proj  ≤  (t.edge (k.val+1) : ℝ) := by simpa [Table.edge] using hi
  have touch : t.meets (projectionRange g i c h) k.val := by
    constructor
    · exact_mod_cast inside.1.trans hi'
    · exact_mod_cast lo'.trans inside.2
  obtain ⟨piece,stop,passed⟩ := row k
  have limited : |r|  ≤  (g.third:ℝ) := by
    have hp' : proj  ≤  (g.third:ℝ)*65536 := upper.trans_eq e
    dsimp only [proj] at hp'
    linarith only [hp',abs_nonneg r]
  have enc := SexticWindows.column_encloses g.N i a w hN heven hend g.fourth
    g.third ‖p.coeff 4‖ r θ φ hf limited ang ph
  have denom : (g.col a w i).den = 20000*65536 := rfl
  have exactBand : (⟨t.edge k.val,piece.stop⟩:IntSpan).Contains
      (((g.col a w i).den:ℝ)*|r|) := by
    have scaleReal : ((20000*65536:ℕ):ℝ) = (20000*65536:ℝ) := by norm_num
    rw [denom,stop,scaleReal]
    exact ⟨lo',hi'⟩
  have certified := piece.witness (g.col a w i) g.H g.scale g.cap (t.score i k.val)
    hH (by rw [denom]; decide) (prod.trans denom.symm) (t.edge k.val) p hp (by omega) hc θ
    (exp (((6*θ:ℝ):ℂ)*I)) (((‖p.coeff 4‖/5:ℝ):ℂ)*exp (((4*θ+φ:ℝ):ℂ)*I)) r
    (norm_exp_ofReal_mul_I _) (fun h => sextic_slice_in_phase_coordinates p hd φ θ h top)
    ⟨enc.y,enc.x,enc.j,enc.s,enc.k,exactBand⟩ passed
  obtain ⟨two,one,h₂,h₁,mass,both,either⟩ := certified
  exact ⟨two,one,h₂,h₁,(t.lower_le _ _ _ _ _ k.isLt touch).trans mass,both,either⟩

end EHP.Certificates.SexticPhase

namespace EHP.Certificates.SexticPhase.Local
open Polynomial Complex Set Finset EHP.Certificates EHP.Certificates.SexticBands
open scoped ENNReal
def T (a b : ℕ) : Mark := ⟨⟨a,b⟩,true,0⟩
def F (a b : ℕ) : Mark := ⟨⟨a,b⟩,false,0⟩
def grid : SexticBands.Grid := ⟨256,128,10240000,64,⟨200,350⟩,600⟩
def scores : Array ℕ := #[0x2725242322211e1c1b19150e,0x2e2d2b2a292724211d1a150d,0x302f2e2c2b292825221e170c,0x3231302e2c2b2827241f180b,0x3433302f2e2c2a2724211808,0x353332312f2d2b2825221a08,0x363534322f2e2b292522190a,0x38353432312e2c292622190c,0x38373534312f2c292622160f,0x3a383534322f2d2a26211913,0x3a38373532302d2a27201b16,0x3b38373533302d2a27221d18,0x3b3a383533312e2b26221d19,0x3b3a383633312e2b28231f1a,0x3c3b383634312f2c29241f1b,0x3c3b39373532302d2925201c,0x3d3c3a383633302d2a25201c,0x3d3b3a383533312d2a26211d,0x3e3c3a383634322e2a25211d,0x3e3d3b393734312f2a26221e,0x3f3d3b393734322e2b26221e,0x3f3d3c393735312e2a26211e,0x3f3d3b393734322e2a25211d,0x3f3d3b393734322e2b25201d,0x403e3c393735312e2a24201c,0x3e3c3a383634312e2a24201c,0x3d3b39373634312d2a241f1b,0x3b3937363432302d28231f1b,0x3a38363533312e2c28221f1a,0x38373532312f2d2b26201e1a,0x373533312f2d2b29251f1d18,0x3633322f2d2b2927231e1c18,0x36332f2d2b292725211c1a16,0x35332f2b282625231e1b1916,0x34312f2a262321201b191714,0x33312e2b22201f1d18171512,0x32302e2a1e1d1c1816141310,0x312f2d28201a17151312110e,0x302c29261f141211100f0e0c,0x2b2926211c150e0e0d0d0c0a,0x2523201d19160b0b0a0a0908,0x201e1d1a17140f0605050504,0x1d1b191715110d0500000000,0x1f1e1c191714100900000000,0x2625231d1a17120c00000000,0x28262523211e161006000000,0x2928262422201d150a000000,0x2b29282523211e1b10000000,0x2c2b292725221f1c18060000,0x2e2c2b292623211d180e0000,0x2f2e2c292724221e1a140000,0x312f2d2a2825231f1b160000,0x32302e2b292624201c170b00,0x33312f2d2b2725211d180f00,0x3332302e2c2826221e191200,0x3533312f2d2927231f1a1400,0x363432302c2a2724201a1400,0x363432302d2b2725211b1508,0x373533312e2c2825211c160b,0x383634312e2c2925221c170c,0x383633312f2c2a26221d170e,0x39363432302c2926221d180f,0x383634322f2d2a26231e170f,0x38363533302d2a27221d180f,0x39373532302d2a26231e180f,0x383634322f2c2a26221d1713,0x383633312f2c2926221d1714,0x373533312f2c2925211c1715,0x363533302e2b2825201c1815,0x3634322f2d2a2724201b1815,0x3534322f2d2a26221f1a1816,0x3533302e2b2926221d191715,0x34322f2d2a2724211d191816,0x32302e2c2a27241f1c191715,0x2f2e2c2b2825221f1a181615,0x2d2c2a292623201d18171614,0x2a29282624211e1b18161513,0x27262523211f1c1917151413,0x242322211e1c191715131211,0x20201e1d1a19161413121110,0x1c1c1a181715121211100f0e,0x17161514131111100f0f0e0d,0x12100f0f0e0e0e0d0d0c0b0b,0x130b0b0b0a0a0a0a09090908,0x120d05050504040404040404,0x110d08000000000000000000,0x13100b000000000000000000,0x1c190f070000000000000000,0x1d1b17140000000000000000,0x1f1c1a161102000000000000,0x201e1b18130d000000000000,0x211f1c191510080000000000,0x23211e1a17120c0000000000,0x24221f1c18140e0300000000,0x2523201d1a16100800000000,0x2624211e1b16120900000000,0x2725221f1c17120b00000000,0x282623201c19130d00000000,0x292624211d19140e00000000,0x2a2725211e1a150f00000000,0x2a2826221f1b161004000000,0x2b2926231f1c161107000000,0x2c292624201c181109000000,0x2c292724211d191209000000,0x2c2a2824211d19130b000000,0x2d2b2825221e1a140c000000,0x2e2a2825221f19140d000000,0x2d2b2825221e1a150d000000,0x2d2a2825221e1a150e000000,0x2d2a2825221e1a150e000000,0x2d2b2724221e19150e020000,0x2d2b2725211e1a150e050000,0x2c2a2725211e1a150f060000,0x2c2a2824211d1a150f070000,0x2b282624211d19140f070000,0x29282624201d19140f080000,0x28272422201d19140f080000,0x282623211e1c19140e080000,0x272523201d1c17130e080000,0x2624221f1c1a17130e090000,0x2523211e1b1816110e090000,0x2522201d1b1714110d080200,0x23211e1c1916120f0c080200,0x23201e1c1815100d0b070200,0x211f1c1a18130e0b09070200,0x1f1e1c1916130a0907050200,0x1e1b1916130f050404020000,0x151312100c0a050000000000,0x171614110f0c080000000000,0x1c1a18151310080200000000,0x1f1c1a1815110c0603000000,0x1f1e1c1916120e0905000000,0x211f1c1a17140f0b06000000,0x23201e1b1915100c08000000,0x23221f1c1916120e09000000,0x2422201e1a17130e0a000000,0x2623201e1b1814100a000000,0x2724211f1c1914110a000000,0x2725221f1c1916110a000000,0x282623201d1a17120a000000,0x292624211e1b17120a000000,0x2a2725221f1c18120a000000,0x2a282622201c181109000000,0x2a282624201c171109000000,0x2c2a2724201c171109000000,0x2c2a2624201c171109000000,0x2c2a2723201c171208000000,0x2c292723201c181208000000,0x2c292724201c181108000000,0x2c2a2724201c171107000000,0x2b292723201c171106000000,0x2c292624201c161006000000,0x2b2925231f1b161004000000,0x2a2826221f1b150f03000000,0x2a2725221e1a150f00000000,0x2a2824211d19140d00000000,0x292723201d19140d00000000,0x2826231f1c18130c00000000,0x2725221e1b17110b00000000,0x2624211e1a16110900000000,0x2523201d19150f0800000000,0x24221f1c17130d0500000000,0x22201d1a17110c0000000000,0x211e1c19150f0a0000000000,0x201d1b17130e060000000000,0x1f1c1916110a000000000000,0x1d1b17130e05000000000000,0x1c1816110400000000000000,0x1a170c000000000000000000,0x120d08000000000000000000,0xf0b05000000000000000000,0xf0904030303030303030302,0x100a0a090909090808080707,0x11100f0e0d0d0c0c0b0b0a09,0x1715151412110f0f0e0d0c0b,0x1c1a1918161413100f0e0d0c,0x1f1e1e1b1a18151412110f0e,0x2322211f1d1b19161312100f,0x26252422201e1b181512110f,0x2928262522201d1a16131210,0x2b2a292724221f1c17141210,0x2e2c2b292623201d19151210,0x302e2d2a2825221e1a151310,0x32302d2c2925221f1a161210,0x33312e2c2927241f1c18120f,0x3432302d2a2724201d18120e,0x3432302d2b2825221e19130c,0x3432302e2b2926211e19130b,0x3532302e2b2825221e1a130a,0x3533312e2c2926221e19130a,0x3534312f2c2926231e191309,0x3533312f2c2926221e191307,0x3634312f2d2a26231e191304,0x3533312e2c2926221e191200,0x3533312f2c2926221d181100,0x3432302e2b2925221d181000,0x3432302e2b2825211d170f00,0x33312f2d2b2725211c160d00,0x33312f2c2a2724201c150a00,0x32302e2c2927231f1b140400,0x312f2d2b2826221e19130000,0x312f2c2a2825211d18120000,0x302e2c292724201d180f0000,0x2f2d2b2826231f1c160a0000,0x2e2c2a2725221e1a15000000,0x2c2b292624211e1913000000,0x2b29272523201c170d000000,0x29282623211e1b1600000000,0x28262522201d1a0f00000000,0x272524211e1c130600000000,0x252422201c140c0000000000,0x231f1b1815100a0000000000,0x1c1a1816120e070000000000,0x1a1815130f0b000000000000,0x1f1d1916130c070707060606,0x221e1c18130b0b0b0a0a0909,0x2724201a1010100f0f0e0d0c,0x2c29241c161313121211100e,0x2f2b251c1b18161514131210,0x302d26201f1d1a1817161412,0x302e252322211e1b19181714,0x312e28272524211e1a191815,0x322e2c29272725211d1b1917,0x322f2e2b2b2927231f1c1a17,0x3332302f2d2b2925201e1c19,0x363331312f2d2a27221f1c1a,0x37353433312f2c28231f1d1a,0x39373634322f2c2924201d1b,0x3b39383633302e2925201e1b,0x3c3a383734312e2a26211f1d,0x3d3b393734322f2b2722201d,0x3d3b393634312f2b2722201d,0x3d3b393735322f2b2822201d,0x3d3b393735322f2c2823211e,0x3e3c3a373533302c2923211e,0x3d3b3a383632302d2824201d,0x3d3b39373533302c2924201d,0x3d3b393734322f2c2823211d,0x3d3b393735312f2c2823201c,0x3c3a383634322e2c2723201c,0x3c3a383533312d2b27221f1b,0x3b39373533302e2a26221d19,0x3b39373532302d2b26211d19,0x3b39363432302d2a26211c17,0x3a383634322f2d2a26211b16,0x3938363331302c2a27221c13,0x38373533312f2d2926221c11,0x38363432302f2c2a26221c13,0x373533322f2d2c2925221d15,0x353432312f2d2a2825211d14,0x3533322f2e2c292725211c0f,0x3331302f2c2b292623201d10,0x31302e2d2b29272523201c12,0x2f2d2c2b2a282624221f1b13,0x2d2c2a2827262422201e1712,0x292826252422201f1d1a1610]
def table : Table := ⟨12,3276800,fun i k => ((scores[i]?.getD 0) >>> (8*k))%256⟩
def mass : Fin 32 → ℕ → ℕ := fun k i => (((#[0xe0e151b1c1e21222323242525272727272727272524242322211e1c1b19150e,0xd0d151a1d212427292a2b2d2d2e2e2e2e2e2e2e2d2d2b2a292927211d1a150d,0xc0c171e222528292b2c2e2e2f303030303030302f2f2e2e2c2b292825221e0c,0xb0b0b181f27282b2c2e2e303131323232323232323131302e2c2b2827241f18,0x80808182124272a2c2e2f303333343434343434343333302f2f2e2c2a272118,0x1a0808082225282b2d2f313232333335353535353535333232312f2d2b282522,0x190a0a0a192225292e2f2f3234353536363636363636353534322f2e2b292522,0x190c0c0c192226292c2e3132343435383838383838383535343232312e2c2926,0x22160f0f0f1626292c2f3134343537373838383838383837353534312f2c2926,0x21191313131921262a2d2f32343538383a3a3a3a3a3a3a3838353432322f2a26,0x27201616161b20272a2d3032353737383a3a3a3a3a3a3a383837373532302d2a,0x27221d1818181d222a2d303335353738383b3b3b3b3b3b3b3838373533302d2a,0x2b221d1919191d22262b2e313335383a3a3b3b3b3b3b3b3b3a3a38353533312e,0x2b28231f1a1a1a23282b2e31333638383a3a3b3b3b3b3b3b3b3a38383633312e,0x2c29241f1b1b1b1f24292c31343436383b3b3c3c3c3c3c3c3c3b3b383634312f,0x302d29201c1c1c2025292d3032353739393b3c3c3c3c3c3c3c3b3b3937373532,0x302d2a25201c1c1c202a2d30333638383a3c3c3d3d3d3d3d3d3d3c3a3a383633,0x332d2a26211d1d1d21262a2d313335383a3b3b3d3d3d3d3d3d3d3b3b3a383535,0x34322e2a251d1d1d21252a2e323436383a3a3c3e3e3e3e3e3e3e3c3c3a3a3836,0x34312f2a26221e1e1e22262f31343739393b3d3d3e3e3e3e3e3e3e3d3d3b3937,0x3734322e26221e1e1e22262b2e323437393b3d3d3f3f3f3f3f3f3f3d3d3b3939,0x3735312e2a26211e1e1e262a2e313537393c3c3d3d3f3f3f3f3f3f3f3d3c3c39,0x3734322e2a25211d1d1d21252a2e343737393b3d3d3f3f3f3f3f3f3f3d3d3b39,0x393734322e2b201d1d1d20252b2e323437393b3b3d3f3f3f3f3f3f3f3d3d3b39,0x393735312e2a24201c1c1c202a2e31353739393c3e3e404040404040403e3c3c,0x383636342e2a24201c1c1c20242a2e313436383a3c3c3e3e3e3e3e3e3e3c3c3a,0x39373634312d2a241b1b1b1f242a2d3134363739393b3d3d3d3d3d3d3d3b3b39,0x37363432302d28231f1b1b1b1f232d30323436363739393b3b3b3b3b3b3b3939,0x36353533312e2c221f1a1a1a1f22282c2e3133353638383a3a3a3a3a3a3a3838,0x353532312f2d2b26201e1a1a1a20262b2d2f3132353537373838383838383837,0x3533312f2d2b29251f1d1818181d1f25292d2f2f313335353737373737373735,0x33322f2f2d2b2927231c1818181c1e2327292b2d2f3232333636363636363633,0x332f2f2d2b292725211c1a1616161a212527292b2d2d2f333336363636363636,0x33332f2b282826231e1b19161616191b1e232526282b2f333335353535353535,0x31312f2f2a262321201b1914141417191b202123262a2f2f3134343434343434,0x3331312e2b22201f1d18171512121215171d1f20222b2b2e3131333333333333,0x3230302e2a2a1e1d1c181413101010131416181c1d1e2a2e3030323232323232,0x31312f2d2d28201a17151312110e0e0e121315171a20282d2d2f2f3131313131,0x30302c2c29261f141211100f0e0c0c0c0e0f1011141f1f26292c2c3030303030,0x2b2b29292621211c150e0e0d0c0a0a0a0c0d0d0e0e151c212626292b2b2b2b2b,0x2525252320201d19160b0b0a0a09080808090a0b0b16191d1d20232325252525,0x2020201e1e1d1a17171406050505040404050505060f14171a1d1e1e20202020,0x1d1d1d1b1b19191715110d050000000000000000050d11151719191b1d1d1d1d,0x1f1f1f1f1e1e1c191714100900000000000000000910141719191c1e1e1f1f1f,0x262626262525231d1d1a17120c00000000000000000c12171a1d232525262626,0x282828282826252523211e1610060000000000000610161e2123252526262828,0x29292929292828262422201d150a000000000000000a15202222242628282929,0x2b2b2b2b2b292928252523211e1b10000000000000101b1e2123252828292b2b,0x2c2c2c2c2c2c2b29292725221f1c18060000000000181c1f22252727292b2b2c,0x2e2e2e2e2e2e2c2c2b292626231d180e00000000000e181d212326292b2c2c2e,0x2f2f2f2f2f2f2e2e2c2c292724221e1a1400000000141a1e222427292c2c2e2f,0x313131313131312f2f2d2a2825231f1b160000000000161f2325282a2a2d2f2f,0x3232323232323230302e2b2b29262420170b0000000b171c202426292b2e3030,0x3133333333333333312f2f2d2b2725211d180f000000181d2125272b2d2f2f31,0x32333333333333333232302e2c2826221e191200000012191e22282c2c2e3032,0x33353535353535353333312f2f2d2927231f14000000141a1f2327292d2f3131,0x343436363636363636343232302c2a2724201a14000000142024272a2c303032,0x343436363636363636343432302d2d2b25211b15080808151b2125272b2d3032,0x33353737373737373735353333312e2c2825211c0b0b0b161c2125282c2e3133,0x34363638383838383838363634312e2c2925221c170c0c0c171c25292c2e3131,0x3336363838383838383836363331312f2c2a261d170e0e0e171d22262a2c2f31,0x343436363939393939393936343432302c2926221d180f0f0f1d2226292c3032,0x3234363638383838383838363634322f2d2a26231e170f0f0f171e23262d2f2f,0x33353536383838383838383636353333302d2a2722180f0f0f181d22272a2d30,0x32323537373939393939393937353532302d2a26231e180f0f0f1823262a2d30,0x2f3234363638383838383838363634322f2f2c26221d17131313171d22262a2c,0x2f313333363838383838383836363333312f2c2926221d141414171d2226292c,0x2f313133353537373737373737353533312f2c2925211c17151515171c25292c,0x2b2e303335353636363636363635353330302e2b28251c18151515181c202528,0x2a2d2f32323434363636363636363432322f2d2a2724201b181515151b202427,0x2a2d2d2f323434353535353535353434322f2d2a26221f1a18161616181a1f22,0x26292b2e303033353535353535353333302e2e2b2926221d1715151517191d22,0x24272a2d2d2f323234343434343434322f2f2d2a2724211d1918161616181d21,0x1f24272a2c2e30303232323232323230302e2c2a2a271f1c191715151517191c,0x1f2225282b2c2c2e2f2f2f2f2f2f2f2e2e2c2c2b2825221f1a1815151516181a,0x1d20232629292a2c2c2d2d2d2d2d2d2d2c2c2a292623201d1817161414141617,0x181b1e2124262829292a2a2a2a2a2a2a292928262624211e1b16151313131516,0x17191c1f2123252526262727272727272726252523211f1c1917151413131315,0x1315171c1e1e2122232324242424242424232322211e1c191715131211111112,0x12131416191a1d1e1e202020202020202020201e1d1d1a191614131110101011,0xf111212151718181a1c1c1c1c1c1c1c1c1c1c1a1a181715121211100f0e0e0e,0xe0f0f10111113141516161717171717171716161514131311100f0f0e0d0d0d,0xb0c0d0d0e0e0e0f0f0f101212121212121210100f0f0f0e0e0e0d0d0c0b0b0b,0x809090a0a0a0a0b0b0b0b0b131313131313130b0b0b0b0a0a0a0a0909090808,0x40404040404040505050d0d121212121212120d0d0505050504040404040404,0x8080d0d111111111111110d0808000000000000000000,0xb10101313131313131310100b000000000000000000,0x70f0f191c1c1c1c1c1c1c19190f070700000000000000,0x1414171b1b1d1d1d1d1d1d1d1b17171400000000000000,0x211161a1c1c1f1f1f1f1f1f1f1c1c1a1611110200000000,0xd13181b1b1e202020202020201e1e1b1b18130d00000000,0x8101519191c1f1f212121212121211f1f1c19151008000000,0xc12171a1e21212323232323232321211e1a1a17120c0000,0x30e14181c1f1f222224242424242424221f1f1c18140e0300,0x8161a1a1d202323252525252525252323201d1a16100800,0x912161b1e212124262626262626262424211e1e1b161209,0xb12171c1f1f222525272727272727272522221f1c17120b,0xd13191c2023262628282828282828262623201c1c190d,0xe00000000000000000e14191d212424262929292929292926262424211d1914,0xf00000000000000000f151a1e21212527272a2a2a2a2a2a2a272725211e1a15,0x1610000000000000000410161b1f222628282a2a2a2a2a2a2a28282622221f1b,0x1611070000000000000711161c1f23262629292b2b2b2b2b2b2b292626231f1c,0x1811090000000000000009111c2020242629292c2c2c2c2c2c2c29292624201c,0x1d1912090000000000000912191d21242727292c2c2c2c2c2c2c292927242421,0x1d19130b0000000000000b13191d212424282a2a2c2c2c2c2c2c2c2a28282421,0x221e140c000000000000000c141a1e2225282b2b2d2d2d2d2d2d2d2b2b282522,0x221f19140d0000000000000d14191f222528282a2e2e2e2e2e2e2e2a2a282825,0x221e1a150d00000000000000151a1e222525282b2b2d2d2d2d2d2d2d2b2b2825,0x25221e1a15000000000000000e151a1e2225282a2a2d2d2d2d2d2d2d2a2a2825,0x25221e1a150e0000000000000e151a1e222528282a2a2d2d2d2d2d2d2d2a2828,0x24221e19150e020000000000020e151e222224272b2b2d2d2d2d2d2d2d2b2b27,0x2525211e1a150e0000000000050e151a1e212527272b2d2d2d2d2d2d2d2b2b27,0x2725211e1a150f0600000000000f151a1e212525272a2a2c2c2c2c2c2c2c2a27,0x282421211d150f070000000000070f151a1d2124282a2a2c2c2c2c2c2c2c2a2a,0x262624211d19140f0700000000070f14191d21242626282b2b2b2b2b2b2b2828,0x282624201d19140f0800000000000814191d2024242628282929292929292928,0x27242222201d1914080000000000080f14191d20222427272828282828282827,0x262323211e1c19140e0800000000080e14191c1e212323262628282828282828,0x252523201d1c17130e080000000000080e131c1d1d2023252527272727272727,0x2424221f1f1c1a17130e0000000000090e13171a1c1f22222426262626262626,0x252321211e1b1816110e0900000000000e1116181b1e1e212323252525252525,0x252222201d1b1b17110d080200000002080d1114171b1d202222252525252525,0x2321211e1e1c1916120f0c0800000002080c0f1216191c1e1e21232323232323,0x232320201e1c1815100d0b070200000002070d1015181c1c1e20202323232323,0x21211f1f1c1a1a18130e0b07020000000207090b0e13181a1c1f1f2121212121,0x1f1f1f1e1c1c1916130a090705020000000507090a1316191c1c1e1e1f1f1f1f,0x1e1e1e1b1b1916130f0504040200000000000204040f131316191b1b1e1e1e1e,0x15151513131210100c0a0500000000000000000000050a0c1012121315151515,0x17171717161414110f0c0800000000000000000000080c0f1111141616171717,0x1c1c1c1c1a1a1815131310020000000000000000000208101315181a1a1c1c1c,0x1f1f1f1f1c1c1a1a1815110c060300000000000003060c1115181a1a1c1f1f1f,0x1f1f1f1f1f1e1e1c1916120e090500000000000000090e121619191c1e1e1f1f,0x21212121211f1f1c1a1a17140f0b00000000000000060b0f14171a1c1f1f2121,0x232323232323201e1e1b1915100c08000000000000080c1015191b1e1e202023,0x23232323232322221f1c1916120e0900000000000000090e1619191c1f222223,0x2424242424242222201e1e1a17130e0a0000000000000a0e13171a1e20202224,0x262626262626262320201e1b1814100a0000000000000a1014181b1e1e202323,0x272727272727272424211f1c1c19110a000000000000000a1114191c1f212424,0x27272727272727252522221f1c1916110a0000000000000a1116191c1f222225,0x2628282828282828262623201d1a17120a0000000000000012171a1d20202326,0x262929292929292926262421211e1b1712000000000000000a12171b1e212426,0x27272a2a2a2a2a2a2a272525221f1c18120a0000000000000a12181c1f222525,0x28282a2a2a2a2a2a2a28282622201c1811090000000000000009111c20202226,0x26282a2a2a2a2a2a2a2828262424201c1711090000000000000911171c202426,0x272a2a2c2c2c2c2c2c2c2a272724201c1711090000000000000911171c202424,0x262a2a2c2c2c2c2c2c2c2a2a262420201c1109000000000000000911171c2024,0x27272a2c2c2c2c2c2c2c2a2a272723201c1712080000000000000812171c2023,0x232729292c2c2c2c2c2c2c29292723201c1812080000000000000012181c2023,0x242729292c2c2c2c2c2c2c2929272424201c1811000000000000000811181c20,0x2427272a2a2c2c2c2c2c2c2c2a272724201c1711070000000000000711171c20,0x20232729292b2b2b2b2b2b2b29292723201c1711060000000000000006111c20,0x20242626292c2c2c2c2c2c2c2929262424201c1610060000000000000610161c,0x1f23232529292b2b2b2b2b2b2b292525231f1b1610040000000000000410161b,0x1b1f222628282a2a2a2a2a2a2a282826221f1f1b0f0300000000000000030f15,0x1a1e222525272a2a2a2a2a2a2a27272525221e1a150f00000000000000000f15,0x191d21212428282a2a2a2a2a2a2a282824211d19140d00000000000000000d14,0x14191d202327272929292929292927272320201d19140d00000000000000000d,0x13181c1f23232626282828282828282623231f1c18130c00000000000000000c,0xb171b1b1e222525272727272727272525221e1b17110b000000000000000000,0x911161a1e212124262626262626262424211e1e1a1611090000000000000000,0x80f15191d1d202323252525252525252320201d19150f080000000000000000,0x50d13171c1f22222424242424242422221f1c171713050000000000000000,0xc11171a1d1d202222222222222220201d1d1a17110c0000000000000000,0xa0f1519191c1e1e212121212121211e1e1c19150f0a0000000000000000,0x60e13171b1d1d202020202020201d1d1b1717130e0600000000000000,0xa111619191c1c1f1f1f1f1f1f1f1c191916110a0000000000000000,0x50e0e13171b1b1d1d1d1d1d1d1d1b1b17130e050000000000000000,0x4111616181c1c1c1c1c1c1c1818161111040000000000000000,0xc17171a1a1a1a1a1a1a170c0c00000000000000000000,0x80d0d121212121212120d0d0800000000000000000000,0x5050b0f0f0f0f0f0f0f0b0b0505000000000000000000,0x20203030303030303030409090f0f0f0f0f0f0f090904030303030303030302,0x70707080808090909090a0a0a101010101010100a0a0a090909090908080707,0x909090b0b0c0c0d0d0e0f0f101011111111111111100f0f0e0d0d0c0c0b0b0a,0xb0b0b0c0d0e0f11121214151515171717171717171515151412110f0f0e0d0c,0xc0c0c0d0e0f101314161819191a1c1c1c1c1c1c1c1a1a191818161413100f0d,0xf0e0e0e0f121415181a1b1b1e1e1e1f1f1f1f1f1f1f1e1e1e1b1a1815141211,0x100f0f0f10121316191b1d1f212222232323232323232222211f1d1d1b161312,0x120f0f0f111215181b1e2022242425262626262626262525242422201e1b1815,0x131210101012131a1d20222525262828292929292929292828262522201d1a16,0x14121010101214171c1f222427292a2a2b2b2b2b2b2b2b2a2a29272724221f1c,0x19151210101015191d202326292b2b2c2c2e2e2e2e2e2e2e2c2b2b292623201d,0x1a151310101013151a1e2528282a2d2e2e303030303030302e2e2d2a2825221e,0x1f1a1210101012161a1f2225292c2d2d303232323232323230302d2c2c292522,0x1f1c18120f0f0f121c1f2427292c2c2e313133333333333333312e2e2c292724,0x201d18120e0e0e12181d2024272a2d303232343434343434343232302d2a2a27,0x25221e190c0c0c13191e2225282b2d30303234343434343434323230302d2b28,0x26211e19130b0b0b13192126292b2e2e303232343434343434343232302e2b29,0x2825221a130a0a0a131a1e2225282b2e303232353535353535353232302e2e2b,0x2926221e19130a0a0a191e2226292c2e31313333353535353535353331312e2c,0x2926231e191309090913191e23292c2c2f313434353535353535353434312f2c,0x2c2926221e1307070713191e2226292c2f313133353535353535353333312f2f,0x2d2a26231e1913040404131e23262a2d2f2f313434363636363636363431312f,0x2c2c29221e191200000012191e2226292c2e313333353535353535353333312e,0x2f2c2926221d1800000011181d2226292c2f3131333535353535353533333131,0x2e2b2925221d181000000010182225292b2e2e30323234343434343434323230,0x2e2e2b282521170f0000000f171d2125282b2e30323234343434343434323230,0x2f2d2b2725211c160d000000161c2125272b2d2f2f313133333333333333312f,0x2f2c2a2724201c150a0000000a151c20272a2a2c2f3131333333333333333131,0x2e2c2c2927231f1b0400000004141b1f2327292c2e2e30323232323232323030,0x2d2d2b2826221e19130000000000191e2226282b2b2d2f2f313131313131312f,0x2f2c2a2828251d1812000000000012181d2125282a2c2f2f313131313131312f,0x2e2c2c292724201d180f000000000f181d202427292c2c2e303030303030302e,0x2d2d2b2826231f1c160a00000000000a1c1f232628282b2d2d2f2f2f2f2f2f2f,0x2c2c2a272725221e1a00000000000000151a1e2225272a2c2c2e2e2e2e2e2e2e,0x2c2b29292624211e191300000000000013191e21242629292b2b2c2c2c2c2c2c,0x2b2929272523201c170d000000000000000d17202323252729292b2b2b2b2b2b,0x292828262323211e1b160000000000000000161b1e2123262628292929292929,0x282826252522201d1a0f00000000000000000f1a1d2022222526262828282828,0x2727252524211e1e1c0600000000000000000006131c1e212425252727272727,0x252524242222201c140c000000000000000000000c141c202222242525252525,0x2323231f1f1b1815100a000000000000000000000a101518181b1f1f23232323,0x1c1c1c1a1a181616120e0700000000000000000000070e1216181a1a1c1c1c1c,0x1a1a1a1a181515130f0b0000000000000000000000000b0f13151518181a1a1a,0x1f1f1f1f1d1d1916130c0707070606060606060607070c131316191d1d1f1f1f,0x222222221e1e1c1818130b0b0b0a09090909090a0a0b0b0b13181c1c1e222222,0x27272727272420201a1010100f0f0e0d0c0c0c0d0f0f1010101a1a2024242727,0x2c2c2c2c2c2929241c161613121211100e0e0e101112121313161c2429292c2c,0x2f2f2f2f2f2b2b25251c1b18161514131010101213141516181b1c25252b2f2f,0x3030303030302d2d26201f1d1a181716141212121416181a1d1f2020262d2d30,0x3030303030302e2e25232322211e1b18171414141718191b1e212223252e2e30,0x313131313131312e2828272524211e1a1918151515191a1e2124252728282e2e,0x323232323232322e2e2c29272725211d1b19171717191b1d21272727292c2e2e,0x323232323232322f2f2e2b2b2b2927231f1a1717171a1c1f2327292b2b2e2e2f,0x32333333333333333230302f2d2b2925201e1c1919191c2025292b2d2f2f3032,0x3336363636363636333331312f2f2d27221f1c1a1a1a1c1f22272a2d2f313133,0x35373737373737373535343433312f2c28231f1a1a1a1d1f23282c2f31333434,0x37373939393939393937373634322f2c2924201d1b1b1b1d20292c2f32343436,0x39393b3b3b3b3b3b3b393938363633302e29201e1b1b1b1e2025292e30333638,0x383a3a3c3c3c3c3c3c3c3a38383734312e2a26211f1d1d1d21262a2e31343738,0x393b3b3d3d3d3d3d3d3d3b3b393734322f2b2722201d1d1d2022272b32343437,0x39393b3d3d3d3d3d3d3d3b3b39363634312f2b27201d1d1d2022272b2f313436,0x37393b3b3d3d3d3d3d3d3d3b39393735322f2b2822201d1d1d20282b2f323537,0x37393b3b3d3d3d3d3d3d3d3b3b39373535322c2823211e1e1e2123282c2f3235,0x373a3a3c3e3e3e3e3e3e3e3c3c3a3a373533302c29231e1e1e2123292c303335,0x38383a3b3b3d3d3d3d3d3d3d3b3b3a383632302d2824201d1d1d20242d303236,0x3537393b3b3d3d3d3d3d3d3d3b3b3937373533302c24201d1d1d2024292c3033,0x343739393b3b3d3d3d3d3d3d3d3b39393734322f2c2823211d1d1d23282c2f32,0x353537393b3b3d3d3d3d3d3d3d3b3b393735312f2c2823201c1c1c2023282c31,0x32343638383a3c3c3c3c3c3c3c3a3a38363634322e2c27201c1c1c2023272c2e,0x31333535383a3a3c3c3c3c3c3c3c3a38383533312d2b27221f1b1b1b1f272b2d,0x2e3033353739393b3b3b3b3b3b3b393937353333302a26221d1919191d22262a,0x2d3032353737393b3b3b3b3b3b3b393937373532302d2b26211919191d21262b,0x2d303234343639393b3b3b3b3b3b3b3939363432302d2a26211c1717171c212a,0x2a2d2f32343638383a3a3a3a3a3a3a3838363434322f2d2a211b1616161b2126,0x2a2c30313336363838393939393939393836363331302c2a27221c1313132227,0x26292f3131333537373838383838383837373533312f2d2926221c1111111c22,0x262a2c2f3032343436383838383838383636343232302f2c2a261c1313131c22,0x25292c2d2f323233353537373737373737353333322f2d2c2925221d1515151d,0x2125282a2d2f3132343435353535353535343432312f2f2d2825211d1414141d,0x212527292c2e2f32323335353535353535333332322f2e2c292725210f0f0f1c,0x1d2026292b2c2f2f303131333333333333333131302f2c2b292623201d101010,0x1c20232527292b2d2e30303131313131313130302e2d2d2b292725201c121212,0x131f222426282a2b2c2c2d2d2f2f2f2f2f2f2f2d2c2c2b2a282624221f1b1313,0x12171e2022262727282a2c2c2d2d2d2d2d2d2d2c2c2a2827262422201e171212,0x10161a1d1f202224252626282929292929292928282625252422201f1d161010] : Array ℕ)[i]?.getD 0) >>> (8*k.val))%256

def p0 : Array SexticBands.Piece := #[⟨3276800,[],[F 9 23]⟩,⟨6553600,[],[F 6 23,F 23 26,F 26 27]⟩,⟨9830400,[],[F 5 7,F 7 23,F 23 28,F 28 29,F 29 30]⟩,⟨13107200,[],[F 5 13,F 13 25,F 25 29,F 29 31,F 31 32]⟩,⟨16384000,[],[F 5 16,F 16 27,F 27 31,F 31 33]⟩,⟨19660800,[],[F 5 19,F 19 28,F 28 32,F 32 34,F 34 35]⟩,⟨22937600,[],[F 4 5,F 5 22,F 22 30,F 30 34,F 34 36,F 36 37]⟩,⟨26214400,[],[F 4 7,F 7 24,F 24 32,F 32 36,F 36 37,F 37 38]⟩,⟨29491200,[],[F 4 8,F 8 24,F 24 32,F 32 36,F 36 38,F 38 39]⟩,⟨32768000,[],[F 4 9,F 9 25,F 25 33,F 33 37,F 37 39,F 39 40]⟩,⟨36044800,[],[F 4 10,F 10 26,F 26 34,F 34 38,F 38 40,F 40 41]⟩,⟨39321600,[],[F 4 10,F 10 26,F 26 35,F 35 39,F 39 41,F 41 42,F 42 43]⟩]
def p1 : Array SexticBands.Piece := #[⟨3276800,[],[F 10 23]⟩,⟨6553600,[],[T 0 2,F 8 23,F 23 26,F 26 27]⟩,⟨9830400,[T 0 1],[T 0 3,F 7 23,F 23 27,F 27 29]⟩,⟨13107200,[T 0 1],[T 0 3,F 6 15,F 15 25,F 25 29,F 29 31]⟩,⟨16384000,[T 0 2],[T 0 3,F 5 6,F 6 20,F 20 28,F 28 31,F 31 33]⟩,⟨19660800,[T 0 2],[T 0 4,F 5 10,F 10 24,F 24 30,F 30 33,F 33 34,F 34 35]⟩,⟨22937600,[T 0 3],[F 0 7,F 7 23,F 23 31,F 31 34,F 34 36]⟩,⟨26214400,[T 0 3],[F 0 10,F 10 25,F 25 32,F 32 35,F 35 37,F 37 38]⟩,⟨29491200,[T 0 3],[F 0 11,F 11 25,F 25 33,F 33 37,F 37 38,F 38 39]⟩,⟨32768000,[T 0 3],[F 0 13,F 13 27,F 27 34,F 34 38,F 38 39,F 39 40]⟩,⟨36044800,[T 0 4],[F 0 14,F 14 28,F 28 35,F 35 39,F 39 41]⟩,⟨39321600,[T 0 4],[F 0 15,F 15 28,F 28 36,F 36 40,F 40 42]⟩]
def p2 : Array SexticBands.Piece := #[⟨3276800,[T 0 1],[T 0 1,F 12 22]⟩,⟨6553600,[T 0 2],[T 0 4,F 9 22,F 22 25,F 25 26]⟩,⟨9830400,[T 0 3],[T 0 5,F 7 10,F 10 23,F 23 27,F 27 28,F 28 29]⟩,⟨13107200,[T 0 4],[T 0 5,F 6 9,F 9 23,F 23 28,F 28 30,F 30 31]⟩,⟨16384000,[T 0 4],[F 0 9,F 9 23,F 23 29,F 29 32,F 32 33]⟩,⟨19660800,[T 0 5],[F 0 12,F 12 25,F 25 31,F 31 33,F 33 34,F 34 35]⟩,⟨22937600,[T 0 5],[F 0 15,F 15 27,F 27 32,F 32 35,F 35 36]⟩,⟨26214400,[T 0 5],[F 0 17,F 17 28,F 28 33,F 33 36,F 36 37,F 37 38]⟩,⟨29491200,[T 0 5],[F 0 20,F 20 30,F 30 35,F 35 37,F 37 38,F 38 39]⟩,⟨32768000,[T 0 6],[F 0 22,F 22 32,F 32 37,F 37 39,F 39 40]⟩,⟨36044800,[T 0 6],[F 0 23,F 23 33,F 33 38,F 38 40,F 40 41]⟩,⟨39321600,[T 0 6],[F 0 24,F 24 33,F 33 38,F 38 40,F 40 41,F 41 42]⟩]
def p3 : Array SexticBands.Piece := #[⟨3276800,[T 0 2],[T 0 2,F 14 21]⟩,⟨6553600,[T 0 3],[T 0 5,F 10 22,F 22 25,F 25 26]⟩,⟨9830400,[T 0 4],[T 0 6,F 8 15,F 15 24,F 24 27,F 27 28,F 28 29]⟩,⟨13107200,[T 0 5],[T 0 7,F 7 16,F 16 25,F 25 29,F 29 30,F 30 31]⟩,⟨16384000,[T 0 6],[F 0 13,F 13 24,F 24 29,F 29 31,F 31 32,F 32 33]⟩,⟨19660800,[T 0 6],[F 0 17,F 17 27,F 27 31,F 31 33,F 33 34]⟩,⟨22937600,[T 0 7],[F 0 20,F 20 29,F 29 33,F 33 35,F 35 36]⟩,⟨26214400,[T 0 7],[F 0 23,F 23 31,F 31 35,F 35 37]⟩,⟨29491200,[T 0 7],[F 0 23,F 23 31,F 31 35,F 35 37,F 37 38,F 38 39]⟩,⟨32768000,[T 0 8],[F 0 24,F 24 32,F 32 36,F 36 38,F 38 39,F 39 40]⟩,⟨36044800,[T 0 8],[F 0 24,F 24 33,F 33 37,F 37 39,F 39 40,F 40 41]⟩,⟨39321600,[T 0 8],[F 0 24,F 24 33,F 33 38,F 38 40,F 40 41,F 41 42]⟩]
def p4 : Array SexticBands.Piece := #[⟨3276800,[T 0 3],[T 0 3,F 17 19]⟩,⟨6553600,[T 0 4],[T 0 6,F 11 21,F 21 24,F 24 25]⟩,⟨9830400,[T 0 5],[T 0 8,T 8 9,F 9 20,F 20 25,F 25 27,F 27 28]⟩,⟨13107200,[T 0 6],[F 0 11,F 11 22,F 22 27,F 27 29,F 29 30]⟩,⟨16384000,[T 0 7],[F 0 16,F 16 25,F 25 30,F 30 32]⟩,⟨19660800,[T 0 8],[F 0 20,F 20 28,F 28 32,F 32 33,F 33 34]⟩,⟨22937600,[T 0 8],[F 0 22,F 22 30,F 30 33,F 33 35,F 35 36]⟩,⟨26214400,[T 0 9],[F 0 23,F 23 31,F 31 35,F 35 36,F 36 37]⟩,⟨29491200,[T 0 9],[F 0 24,F 24 32,F 32 36,F 36 38]⟩,⟨32768000,[T 0 9],[F 0 24,F 24 32,F 32 36,F 36 38,F 38 39]⟩,⟨36044800,[T 0 10],[F 0 25,F 25 33,F 33 37,F 37 39,F 39 40,F 40 41]⟩,⟨39321600,[T 0 10],[F 0 25,F 25 34,F 34 38,F 38 40,F 40 41,F 41 42]⟩]
def p5 : Array SexticBands.Piece := #[⟨3276800,[T 0 4],[T 0 4]⟩,⟨6553600,[T 0 5],[T 0 8,T 8 9,F 12 19,F 19 22,F 22 24]⟩,⟨9830400,[T 0 6],[T 0 9,F 9 14,F 14 22,F 22 26,F 26 27,F 27 28]⟩,⟨13107200,[T 0 7],[F 0 14,F 14 23,F 23 27,F 27 29,F 29 30]⟩,⟨16384000,[T 0 8],[F 0 18,F 18 26,F 26 30,F 30 31,F 31 32]⟩,⟨19660800,[T 0 9],[F 0 22,F 22 29,F 29 32,F 32 33,F 33 34]⟩,⟨22937600,[T 0 10],[F 0 23,F 23 30,F 30 33,F 33 35]⟩,⟨26214400,[T 0 10],[F 0 23,F 23 31,F 31 34,F 34 36,F 36 37]⟩,⟨29491200,[T 0 11],[F 0 24,F 24 32,F 32 36,F 36 37,F 37 38]⟩,⟨32768000,[T 0 11],[F 0 25,F 25 33,F 33 37,F 37 38,F 38 39]⟩,⟨36044800,[T 0 11],[F 0 25,F 25 33,F 33 37,F 37 39,F 39 40]⟩,⟨39321600,[T 0 12],[F 0 26,F 26 34,F 34 38,F 38 40,F 40 41]⟩]
def p6 : Array SexticBands.Piece := #[⟨3276800,[T 0 5],[T 0 5]⟩,⟨6553600,[T 0 5],[T 0 9,T 9 10,T 10 11,F 14 17,F 17 20,F 20 22,F 22 23]⟩,⟨9830400,[T 0 7],[T 0 11,F 11 19,F 19 24,F 24 26,F 26 27]⟩,⟨13107200,[T 0 8],[F 0 15,F 15 23,F 23 27,F 27 29]⟩,⟨16384000,[T 0 9],[F 0 20,F 20 27,F 27 30,F 30 31,F 31 32]⟩,⟨19660800,[T 0 10],[F 0 22,F 22 29,F 29 32,F 32 33]⟩,⟨22937600,[T 0 11],[F 0 23,F 23 30,F 30 33,F 33 34,F 34 35]⟩,⟨26214400,[T 0 11],[F 0 24,F 24 31,F 31 34,F 34 36]⟩,⟨29491200,[T 0 12],[F 0 25,F 25 32,F 32 35,F 35 37,F 37 38]⟩,⟨32768000,[T 0 13],[F 0 25,F 25 33,F 33 36,F 36 38,F 38 39]⟩,⟨36044800,[T 0 13],[F 0 26,F 26 34,F 34 37,F 37 39,F 39 40]⟩,⟨39321600,[T 0 13],[F 0 27,F 27 35,F 35 39,F 39 40,F 40 41]⟩]
def p7 : Array SexticBands.Piece := #[⟨3276800,[T 0 6],[T 0 6]⟩,⟨6553600,[T 0 6],[T 0 10,T 10 12,T 12 13,T 13 14,F 16 17,F 17 18,F 18 19,F 19 20,F 20 21]⟩,⟨9830400,[T 0 8],[T 0 12,F 12 17,F 17 22,F 22 24,F 24 25,F 25 26]⟩,⟨13107200,[T 0 9],[F 0 15,F 15 22,F 22 26,F 26 28,F 28 29]⟩,⟨16384000,[T 0 10],[F 0 20,F 20 26,F 26 29,F 29 30,F 30 31]⟩,⟨19660800,[T 0 11],[F 0 22,F 22 28,F 28 31,F 31 32,F 32 33]⟩,⟨22937600,[T 0 12],[F 0 23,F 23 30,F 30 33,F 33 34]⟩,⟨26214400,[T 0 13],[F 0 24,F 24 31,F 31 34,F 34 35,F 35 36]⟩,⟨29491200,[T 0 13],[F 0 25,F 25 32,F 32 35,F 35 36,F 36 37]⟩,⟨32768000,[T 0 14],[F 0 26,F 26 33,F 33 36,F 36 38]⟩,⟨36044800,[T 0 14],[F 0 27,F 27 34,F 34 37,F 37 39]⟩,⟨39321600,[T 0 15],[F 0 27,F 27 35,F 35 38,F 38 40,F 40 41]⟩]
def p8 : Array SexticBands.Piece := #[⟨3276800,[T 0 6],[T 0 6,T 6 7,T 7 8,T 8 9]⟩,⟨6553600,[T 0 6],[T 0 11,T 11 13,T 13 14,T 14 15,T 15 16]⟩,⟨9830400,[T 0 9],[T 0 13,F 13 17,F 17 21,F 21 23,F 23 24,F 24 25]⟩,⟨13107200,[T 0 10],[T 0 15,F 15 22,F 22 26,F 26 27,F 27 28]⟩,⟨16384000,[T 0 11],[F 0 19,F 19 25,F 25 28,F 28 30]⟩,⟨19660800,[T 0 12],[F 0 22,F 22 28,F 28 31,F 31 32]⟩,⟨22937600,[T 0 13],[F 0 23,F 23 29,F 29 32,F 32 33,F 33 34]⟩,⟨26214400,[T 0 14],[F 0 24,F 24 31,F 31 34,F 34 35]⟩,⟨29491200,[T 0 15],[F 0 25,F 25 32,F 32 35,F 35 36,F 36 37]⟩,⟨32768000,[T 0 15],[F 0 26,F 26 33,F 33 36,F 36 37,F 37 38]⟩,⟨36044800,[T 0 16],[F 0 27,F 27 34,F 34 37,F 37 38,F 38 39]⟩,⟨39321600,[T 0 16],[F 0 28,F 28 35,F 35 38,F 38 39,F 39 40]⟩]
def p9 : Array SexticBands.Piece := #[⟨3276800,[T 0 7],[T 0 7,T 7 9,T 9 10,T 10 11,T 11 12]⟩,⟨6553600,[T 0 7],[T 0 12,T 12 14,T 14 16,T 16 17,T 17 18]⟩,⟨9830400,[T 0 9],[T 0 14,T 14 17,F 17 20,F 20 22,F 22 23,F 23 24]⟩,⟨13107200,[T 0 11],[T 0 16,F 16 22,F 22 25,F 25 27]⟩,⟨16384000,[T 0 12],[F 0 19,F 19 25,F 25 28,F 28 29,F 29 30]⟩,⟨19660800,[T 0 13],[F 0 22,F 22 28,F 28 30,F 30 31,F 31 32]⟩,⟨22937600,[T 0 14],[F 0 23,F 23 29,F 29 32,F 32 33]⟩,⟨26214400,[T 0 15],[F 0 25,F 25 31,F 31 33,F 33 34,F 34 35]⟩,⟨29491200,[T 0 16],[F 0 26,F 26 32,F 32 35,F 35 36]⟩,⟨32768000,[T 0 16],[F 0 27,F 27 33,F 33 36,F 36 37]⟩,⟨36044800,[T 0 17],[F 0 28,F 28 34,F 34 37,F 37 38,F 38 39]⟩,⟨39321600,[T 0 18],[F 0 28,F 28 35,F 35 38,F 38 39,F 39 40]⟩]
def p10 : Array SexticBands.Piece := #[⟨3276800,[T 0 8],[T 0 8,T 8 10,T 10 11,T 11 12,T 12 13,T 13 14]⟩,⟨6553600,[T 0 8],[T 0 13,T 13 16,T 16 17,T 17 18,T 18 19]⟩,⟨9830400,[T 0 10],[T 0 15,T 15 18,T 18 20,T 20 21,T 21 22]⟩,⟨13107200,[T 0 12],[T 0 17,F 17 22,F 22 25,F 25 26,F 26 27]⟩,⟨16384000,[T 0 13],[F 0 19,F 19 25,F 25 28,F 28 29]⟩,⟨19660800,[T 0 14],[F 0 22,F 22 27,F 27 30,F 30 31]⟩,⟨22937600,[T 0 15],[F 0 24,F 24 29,F 29 31,F 31 32,F 32 33]⟩,⟨26214400,[T 0 16],[F 0 25,F 25 31,F 31 33,F 33 34]⟩,⟨29491200,[T 0 17],[F 0 26,F 26 32,F 32 34,F 34 35,F 35 36]⟩,⟨32768000,[T 0 18],[F 0 27,F 27 33,F 33 36,F 36 37]⟩,⟨36044800,[T 0 18],[F 0 28,F 28 34,F 34 37,F 37 38]⟩,⟨39321600,[T 0 19],[F 0 29,F 29 35,F 35 38,F 38 39]⟩]
def p11 : Array SexticBands.Piece := #[⟨3276800,[T 0 9],[T 0 9,T 9 11,T 11 13,T 13 14,T 14 15]⟩,⟨6553600,[T 0 9],[T 0 14,T 14 17,T 17 18,T 18 19,T 19 20]⟩,⟨9830400,[T 0 11],[T 0 16,T 16 19,T 19 21,T 21 22,T 22 23]⟩,⟨13107200,[T 0 13],[T 0 18,F 18 22,F 22 24,T 24 25,F 25 26]⟩,⟨16384000,[T 0 14],[T 0 19,F 19 24,F 24 27,F 27 28]⟩,⟨19660800,[T 0 15],[F 0 22,F 22 27,F 27 29,F 29 30]⟩,⟨22937600,[T 0 16],[F 0 24,F 24 29,F 29 31,F 31 32]⟩,⟨26214400,[T 0 17],[F 0 25,F 25 30,F 30 32,F 32 33,F 33 34]⟩,⟨29491200,[T 0 18],[F 0 26,F 26 32,F 32 34,F 34 35]⟩,⟨32768000,[T 0 19],[F 0 28,F 28 33,F 33 35,F 35 36]⟩,⟨36044800,[T 0 19],[F 0 29,F 29 34,F 34 36,F 36 37]⟩,⟨39321600,[T 0 20],[F 0 29,F 29 35,F 35 37,F 37 38,F 38 39]⟩]
def p12 : Array SexticBands.Piece := #[⟨3276800,[T 0 9],[T 0 9,T 9 12,T 12 14,T 14 15,T 15 16]⟩,⟨6553600,[T 0 9],[T 0 15,T 15 18,T 18 19,T 19 20]⟩,⟨9830400,[T 0 11],[T 0 17,T 17 20,T 20 22,T 22 23]⟩,⟨13107200,[T 0 13],[T 0 19,T 19 22,T 22 24,T 24 25]⟩,⟨16384000,[T 0 15],[T 0 20,T 20 24,T 24 26,T 26 27,F 27 28]⟩,⟨19660800,[T 0 16],[T 0 22,F 22 27,F 27 29,F 29 30]⟩,⟨22937600,[T 0 17],[F 0 24,F 24 29,F 29 31,F 31 32]⟩,⟨26214400,[T 0 18],[F 0 25,F 25 30,F 30 32,F 32 33]⟩,⟨29491200,[T 0 19],[F 0 27,F 27 32,F 32 34]⟩,⟨32768000,[T 0 20],[F 0 28,F 28 33,F 33 35,F 35 36]⟩,⟨36044800,[T 0 21],[F 0 29,F 29 34,F 34 36,F 36 37]⟩,⟨39321600,[T 0 21],[F 0 30,F 30 35,F 35 37,F 37 38]⟩]
def p13 : Array SexticBands.Piece := #[⟨3276800,[T 0 10],[T 0 10,T 10 13,T 13 15,T 15 16]⟩,⟨6553600,[T 0 10],[T 0 15,T 15 18,T 18 20,T 20 21]⟩,⟨9830400,[T 0 12],[T 0 18,T 18 21,T 21 22,T 22 23]⟩,⟨13107200,[T 0 14],[T 0 20,T 20 23,T 23 25,T 25 26]⟩,⟨16384000,[T 0 16],[T 0 21,T 21 25,T 25 26,T 26 27]⟩,⟨19660800,[T 0 17],[T 0 23,F 23 27,T 27 28,T 28 29]⟩,⟨22937600,[T 0 18],[T 0 24,F 24 29,T 29 30,F 30 31]⟩,⟨26214400,[T 0 19],[F 0 26,F 26 30,F 30 32]⟩,⟨29491200,[T 0 20],[F 0 27,F 27 32,T 32 33,F 33 34]⟩,⟨32768000,[T 0 21],[F 0 28,F 28 33,F 33 35]⟩,⟨36044800,[T 0 22],[F 0 29,F 29 34,F 34 36]⟩,⟨39321600,[T 0 22],[F 0 30,F 30 35,F 35 37]⟩]
def p14 : Array SexticBands.Piece := #[⟨3276800,[T 0 10],[T 0 10,T 10 14,T 14 15,T 15 16,T 16 17]⟩,⟨6553600,[T 0 10],[T 0 16,T 16 19,T 19 20,T 20 21]⟩,⟨9830400,[T 0 12],[T 0 19,T 19 22,T 22 23,T 23 24]⟩,⟨13107200,[T 0 15],[T 0 21,T 21 24,T 24 25,T 25 26]⟩,⟨16384000,[T 0 16],[T 0 22,T 22 25,T 25 27,T 27 28]⟩,⟨19660800,[T 0 18],[T 0 23,T 23 27,T 27 28,T 28 29]⟩,⟨22937600,[T 0 19],[T 0 25,F 25 29,T 29 30]⟩,⟨26214400,[T 0 20],[T 0 26,T 26 30,T 30 31,T 31 32]⟩,⟨29491200,[T 0 21],[T 0 27,T 27 31,F 31 33]⟩,⟨32768000,[T 0 22],[T 0 28,F 28 33,T 33 34]⟩,⟨36044800,[T 0 23],[F 0 29,F 29 34,T 34 35,F 35 36]⟩,⟨39321600,[T 0 23],[F 0 30,F 30 35,T 35 36,F 36 37]⟩]
def p15 : Array SexticBands.Piece := #[⟨3276800,[T 0 11],[T 0 11,T 11 14,T 14 16,T 16 17]⟩,⟨6553600,[T 0 11],[T 0 17,T 17 20,T 20 21]⟩,⟨9830400,[T 0 13],[T 0 19,T 19 22,T 22 23,T 23 24]⟩,⟨13107200,[T 0 15],[T 0 21,T 21 24,T 24 25,T 25 26]⟩,⟨16384000,[T 0 17],[T 0 23,T 23 26,T 26 27,T 27 28]⟩,⟨19660800,[T 0 19],[T 0 24,T 24 27,T 27 28,T 28 29]⟩,⟨22937600,[T 0 20],[T 0 25,T 25 29,T 29 30]⟩,⟨26214400,[T 0 21],[T 0 27,T 27 30,T 30 31,T 31 32]⟩,⟨29491200,[T 0 22],[T 0 28,T 28 31,T 31 32,T 32 33]⟩,⟨32768000,[T 0 23],[F 0 29,F 29 33,T 33 34]⟩,⟨36044800,[T 0 24],[F 0 30,F 30 34,T 34 35]⟩,⟨39321600,[T 0 24],[F 0 31,F 31 35,T 35 36]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowsG0 : ∀ j : Fin 16, GoodRow grid table 0 21 (0 + j.val)
  | ⟨0, _⟩ => checked_row grid table 0 21 0 ⟨1310720000,⟨-60000,96480000⟩,⟨1307100000,1310720000⟩,⟨-4200,27713000⟩,⟨-23387000,2255400⟩,⟨50694400,91750400⟩,⟨0,0⟩⟩ rfl p0 (by decide +kernel)
  | ⟨1, _⟩ => checked_row grid table 0 21 1 ⟨1310720000,⟨96360000,192380000⟩,⟨1296460000,1307220000⟩,⟨2569600,31970400⟩,⟨-21203000,4505200⟩,⟨51007200,91750400⟩,⟨0,0⟩⟩ rfl p1 (by decide +kernel)
  | ⟨2, _⟩ => checked_row grid table 0 21 2 ⟨1310720000,⟨192260000,287240000⟩,⟨1278800000,1296580000⟩,⟨5136000,36152200⟩,⟨-19006400,6753600⟩,⟨51289600,91750400⟩,⟨0,0⟩⟩ rfl p2 (by decide +kernel)
  | ⟨3, _⟩ => checked_row grid table 0 21 3 ⟨1310720000,⟨287120000,380540000⟩,⟨1254220000,1278920000⟩,⟨7690400,40247200⟩,⟨-16797200,8996400⟩,⟨51540000,91750400⟩,⟨0,0⟩⟩ rfl p3 (by decide +kernel)
  | ⟨4, _⟩ => checked_row grid table 0 21 4 ⟨1310720000,⟨380420000,471780000⟩,⟨1222820000,1254340000⟩,⟨10225600,44244200⟩,⟨-14578200,11235000⟩,⟨51760000,91750400⟩,⟨0,0⟩⟩ rfl p4 (by decide +kernel)
  | ⟨5, _⟩ => checked_row grid table 0 21 5 ⟨1310720000,⟨471660000,560460000⟩,⟨1184800000,1222940000⟩,⟨12736000,48134800⟩,⟨-12350800,13466600⟩,⟨51858400,91750400⟩,⟨0,0⟩⟩ rfl p5 (by decide +kernel)
  | ⟨6, _⟩ => checked_row grid table 0 21 6 ⟨1310720000,⟨560340000,646100000⟩,⟨1140380000,1184920000⟩,⟨15216800,51909200⟩,⟨-10116400,15689800⟩,⟨51654400,91750400⟩,⟨0,0⟩⟩ rfl p6 (by decide +kernel)
  | ⟨7, _⟩ => checked_row grid table 0 21 7 ⟨1310720000,⟨645980000,728240000⟩,⟨1089760000,1140500000⟩,⟨17660000,55559000⟩,⟨-7875000,17903200⟩,⟨51418400,91750400⟩,⟨0,0⟩⟩ rfl p7 (by decide +kernel)
  | ⟨8, _⟩ => checked_row grid table 0 21 8 ⟨1310720000,⟨728120000,806440000⟩,⟨1033240000,1089880000⟩,⟨20060800,59075800⟩,⟨-5629400,20106800⟩,⟨51152000,91750400⟩,⟨0,0⟩⟩ rfl p8 (by decide +kernel)
  | ⟨9, _⟩ => checked_row grid table 0 21 9 ⟨1310720000,⟨806320000,880280000⟩,⟨971100000,1033360000⟩,⟨22413600,62448400⟩,⟨-3381000,22296400⟩,⟨50854400,91750400⟩,⟨0,0⟩⟩ rfl p9 (by decide +kernel)
  | ⟨10, _⟩ => checked_row grid table 0 21 10 ⟨1310720000,⟨880160000,949340000⟩,⟨903720000,971220000⟩,⟨24712000,65672600⟩,⟨-1129800,24474800⟩,⟨50527200,91750400⟩,⟨0,0⟩⟩ rfl p10 (by decide +kernel)
  | ⟨11, _⟩ => checked_row grid table 0 21 11 ⟨1310720000,⟨949220000,1013260000⟩,⟨831440000,903840000⟩,⟨26951200,68737200⟩,⟨640800,26637800⟩,⟨50168800,91747600⟩,⟨0,0⟩⟩ rfl p11 (by decide +kernel)
  | ⟨12, _⟩ => checked_row grid table 0 21 12 ⟨1310720000,⟨1013140000,1071680000⟩,⟨754660000,831560000⟩,⟨29124800,71636600⟩,⟨1927200,28784000⟩,⟨49780000,91691600⟩,⟨0,0⟩⟩ rfl p12 (by decide +kernel)
  | ⟨13, _⟩ => checked_row grid table 0 21 13 ⟨1310720000,⟨1071560000,1124300000⟩,⟨673780000,754780000⟩,⟨31228800,74363800⟩,⟨3212000,30913400⟩,⟨49361600,91581000⟩,⟨0,0⟩⟩ rfl p13 (by decide +kernel)
  | ⟨14, _⟩ => checked_row grid table 0 21 14 ⟨1310720000,⟨1124180000,1170820000⟩,⟨589240000,673900000⟩,⟨33257600,76910400⟩,⟨4495200,33024600⟩,⟨48912800,91415800⟩,⟨0,0⟩⟩ rfl p14 (by decide +kernel)
  | ⟨15, _⟩ => checked_row grid table 0 21 15 ⟨1310720000,⟨1170700000,1211000000⟩,⟨501520000,589360000⟩,⟨35206400,79273600⟩,⟨5776000,35114800⟩,⟨48435200,91194600⟩,⟨0,0⟩⟩ rfl p15 (by decide +kernel)
  | ⟨_ + 16, h⟩ => absurd h (by omega)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
theorem boundsG0 : ∀ j : Fin 16, ∀ k : Fin 32, mass k (0 + j.val) ≤ table.lower (0 + j.val) (projectionRange grid (0 + j.val) (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def p16 : Array SexticBands.Piece := #[⟨3276800,[T 0 11],[T 0 11,T 11 15,T 15 16,T 16 17]⟩,⟨6553600,[T 0 11],[T 0 17,T 17 20,T 20 21]⟩,⟨9830400,[T 0 13],[T 0 20,T 20 23,T 23 24]⟩,⟨13107200,[T 0 16],[T 0 22,T 22 25,T 25 26]⟩,⟨16384000,[T 0 18],[T 0 23,T 23 26,T 26 27]⟩,⟨19660800,[T 0 19],[T 0 25,T 25 28,T 28 29]⟩,⟨22937600,[T 0 21],[T 0 26,T 26 29,T 29 30]⟩,⟨26214400,[T 0 22],[T 0 27,T 27 30,T 30 31,T 31 32]⟩,⟨29491200,[T 0 23],[T 0 28,T 28 31,T 31 32,T 32 33]⟩,⟨32768000,[T 0 24],[T 0 29,T 29 32,T 32 33,T 33 34]⟩,⟨36044800,[T 0 25],[T 0 30,T 30 33,T 33 34,T 34 35]⟩,⟨39321600,[T 0 25],[T 0 31,T 31 34,T 34 35,T 35 36]⟩]
def p17 : Array SexticBands.Piece := #[⟨3276800,[T 0 12],[T 0 12,T 12 15,T 15 16,T 16 17]⟩,⟨6553600,[T 0 12],[T 0 18,T 18 20,T 20 21]⟩,⟨9830400,[T 0 14],[T 0 20,T 20 23,T 23 24]⟩,⟨13107200,[T 0 16],[T 0 22,T 22 25,T 25 26]⟩,⟨16384000,[T 0 18],[T 0 24,T 24 27]⟩,⟨19660800,[T 0 20],[T 0 25,T 25 28,T 28 29]⟩,⟨22937600,[T 0 21],[T 0 27,T 27 29,T 29 30]⟩,⟨26214400,[T 0 22],[T 0 28,T 28 31]⟩,⟨29491200,[T 0 24],[T 0 29,T 29 32]⟩,⟨32768000,[T 0 25],[T 0 30,T 30 33]⟩,⟨36044800,[T 0 25],[T 0 31,T 31 34]⟩,⟨39321600,[T 0 26],[T 0 32,T 32 35]⟩]
def p18 : Array SexticBands.Piece := #[⟨3276800,[T 0 12],[T 0 12,T 12 16,T 16 17]⟩,⟨6553600,[T 0 12],[T 0 18,T 18 20,T 20 21]⟩,⟨9830400,[T 0 14],[T 0 21,T 21 23]⟩,⟨13107200,[T 0 17],[T 0 23,T 23 25]⟩,⟨16384000,[T 0 19],[T 0 24,T 24 27]⟩,⟨19660800,[T 0 21],[T 0 26,T 26 28,T 28 29]⟩,⟨22937600,[T 0 22],[T 0 27,T 27 29,T 29 30]⟩,⟨26214400,[T 0 23],[T 0 28,T 28 31]⟩,⟨29491200,[T 0 24],[T 0 29,T 29 32]⟩,⟨32768000,[T 0 25],[T 0 30,T 30 33]⟩,⟨36044800,[T 0 26],[T 0 31,T 31 34]⟩,⟨39321600,[T 0 27],[T 0 32,T 32 35]⟩]
def p19 : Array SexticBands.Piece := #[⟨3276800,[T 0 13],[T 0 13,T 13 16,T 16 17]⟩,⟨6553600,[T 0 13],[T 0 18,T 18 20,T 20 21]⟩,⟨9830400,[T 0 15],[T 0 21,T 21 23]⟩,⟨13107200,[T 0 17],[T 0 23,T 23 25]⟩,⟨16384000,[T 0 20],[T 0 25,T 25 27]⟩,⟨19660800,[T 0 21],[T 0 26,T 26 28]⟩,⟨22937600,[T 0 23],[T 0 28,T 28 29]⟩,⟨26214400,[T 0 24],[T 0 29,T 29 31]⟩,⟨29491200,[T 0 25],[T 0 30,T 30 32]⟩,⟨32768000,[T 0 26],[T 0 31,T 31 33]⟩,⟨36044800,[T 0 27],[T 0 32,T 32 33,T 33 34]⟩,⟨39321600,[T 0 28],[T 0 33,T 33 34]⟩]
def p20 : Array SexticBands.Piece := #[⟨3276800,[T 0 13],[T 0 13,T 13 16,T 16 17]⟩,⟨6553600,[T 0 13],[T 0 19,T 19 20,T 20 21]⟩,⟨9830400,[T 0 15],[T 0 21,T 21 23]⟩,⟨13107200,[T 0 18],[T 0 23,T 23 25]⟩,⟨16384000,[T 0 20],[T 0 25,T 25 26]⟩,⟨19660800,[T 0 22],[T 0 27,T 27 28]⟩,⟨22937600,[T 0 23],[T 0 28,T 28 29]⟩,⟨26214400,[T 0 25],[T 0 29,T 29 30]⟩,⟨29491200,[T 0 26],[T 0 30,T 30 31]⟩,⟨32768000,[T 0 27],[T 0 31,T 31 32]⟩,⟨36044800,[T 0 28],[T 0 32,T 32 33]⟩,⟨39321600,[T 0 29],[T 0 33,T 33 34]⟩]
def p21 : Array SexticBands.Piece := #[⟨3276800,[T 0 13],[T 0 13,T 13 16,T 16 17]⟩,⟨6553600,[T 0 13],[T 0 19,T 19 20]⟩,⟨9830400,[T 0 15],[T 0 22,T 22 23]⟩,⟨13107200,[T 0 18],[T 0 24]⟩,⟨16384000,[T 0 20],[T 0 25,T 25 26]⟩,⟨19660800,[T 0 22],[T 0 27]⟩,⟨22937600,[T 0 24],[T 0 28,T 28 29]⟩,⟨26214400,[T 0 25],[T 0 29,T 29 30]⟩,⟨29491200,[T 0 26],[T 0 30,T 30 31]⟩,⟨32768000,[T 0 28],[T 0 31,T 31 32]⟩,⟨36044800,[T 0 29],[T 0 32]⟩,⟨39321600,[T 0 30],[T 0 33]⟩]
def p22 : Array SexticBands.Piece := #[⟨3276800,[T 0 13],[T 0 13,T 13 16]⟩,⟨6553600,[T 0 13],[T 0 19,T 19 20]⟩,⟨9830400,[T 0 15],[T 0 22]⟩,⟨13107200,[T 0 18],[T 0 24]⟩,⟨16384000,[T 0 20,T 20 21],[T 0 25]⟩,⟨19660800,[T 0 22,T 22 23],[T 0 27]⟩,⟨22937600,[T 0 24],[T 0 28]⟩,⟨26214400,[T 0 25,T 25 26],[T 0 29]⟩,⟨29491200,[T 0 26,T 26 27],[T 0 30]⟩,⟨32768000,[T 0 28],[T 0 31]⟩,⟨36044800,[T 0 29],[T 0 32]⟩,⟨39321600,[T 0 30],[T 0 33]⟩]
def p23 : Array SexticBands.Piece := #[⟨3276800,[T 0 13],[T 0 13,T 13 15,T 15 16]⟩,⟨6553600,[T 0 13],[T 0 19]⟩,⟨9830400,[T 0 15],[T 0 22]⟩,⟨13107200,[T 0 18,T 18 19],[T 0 24]⟩,⟨16384000,[T 0 20,T 20 21],[T 0 25]⟩,⟨19660800,[T 0 22,T 22 23],[T 0 27]⟩,⟨22937600,[T 0 24],[T 0 28]⟩,⟨26214400,[T 0 25,T 25 26],[T 0 29]⟩,⟨29491200,[T 0 26,T 26 27],[T 0 30]⟩,⟨32768000,[T 0 27,T 27 28],[T 0 31]⟩,⟨36044800,[T 0 28,T 28 29],[T 0 32]⟩,⟨39321600,[T 0 29,T 29 30],[T 0 33]⟩]
def p24 : Array SexticBands.Piece := #[⟨3276800,[T 0 13],[T 0 13,T 13 15]⟩,⟨6553600,[T 0 13],[T 0 19]⟩,⟨9830400,[T 0 14,T 14 15],[T 0 21]⟩,⟨13107200,[T 0 18,T 18 19],[T 0 23]⟩,⟨16384000,[T 0 20,T 20 21],[T 0 25]⟩,⟨19660800,[T 0 22,T 22 23],[T 0 26]⟩,⟨22937600,[T 0 23,T 23 24,T 24 25],[T 0 28]⟩,⟨26214400,[T 0 25,T 25 26],[T 0 29]⟩,⟨29491200,[T 0 26,T 26 27],[T 0 30]⟩,⟨32768000,[T 0 27,T 27 28,T 28 29],[T 0 31]⟩,⟨36044800,[T 0 28,T 28 30],[T 0 32]⟩,⟨39321600,[T 0 29,T 29 31],[T 0 33]⟩]
def p25 : Array SexticBands.Piece := #[⟨3276800,[T 0 13],[T 0 13,T 13 15]⟩,⟨6553600,[T 0 13],[T 0 19]⟩,⟨9830400,[T 0 14,T 14 15],[T 0 21]⟩,⟨13107200,[T 0 17,T 17 18,T 18 19],[T 0 23]⟩,⟨16384000,[T 0 19,T 19 21],[T 0 25]⟩,⟨19660800,[T 0 21,T 21 23],[T 0 26]⟩,⟨22937600,[T 0 23,T 23 24,T 24 25],[T 0 27]⟩,⟨26214400,[T 0 24,T 24 26],[T 0 28]⟩,⟨29491200,[T 0 25,T 25 27],[T 0 29]⟩,⟨32768000,[T 0 26,T 26 28],[T 0 30]⟩,⟨36044800,[T 0 27,T 27 29],[T 0 31]⟩,⟨39321600,[T 0 28,T 28 30],[T 0 32]⟩]
def p26 : Array SexticBands.Piece := #[⟨3276800,[T 0 13],[T 0 13,T 13 14]⟩,⟨6553600,[T 0 13],[T 0 18]⟩,⟨9830400,[T 0 13,T 13 14,T 14 15],[T 0 21]⟩,⟨13107200,[T 0 16,T 16 18,T 18 19],[T 0 23]⟩,⟨16384000,[T 0 19,T 19 21],[T 0 24]⟩,⟨19660800,[T 0 21,T 21 23],[T 0 26]⟩,⟨22937600,[T 0 22,T 22 24,T 24 25],[T 0 27]⟩,⟨26214400,[T 0 23,T 23 26],[T 0 28]⟩,⟨29491200,[T 0 25,T 25 26],[T 0 29]⟩,⟨32768000,[T 0 26,T 26 27],[T 0 30]⟩,⟨36044800,[T 0 27,T 27 28],[T 0 31]⟩,⟨39321600,[T 0 28,T 28 29],[T 0 32]⟩]
def p27 : Array SexticBands.Piece := #[⟨3276800,[T 0 13],[T 0 13,T 13 14]⟩,⟨6553600,[T 0 13],[T 0 18]⟩,⟨9830400,[T 0 13,T 13 14],[T 0 21]⟩,⟨13107200,[T 0 16,T 16 18],[T 0 22]⟩,⟨16384000,[T 0 18,T 18 20,T 20 21],[T 0 24]⟩,⟨19660800,[T 0 20,T 20 22,T 22 23],[T 0 25]⟩,⟨22937600,[T 0 21,T 21 24],[T 0 26]⟩,⟨26214400,[T 0 23,T 23 25],[T 0 27]⟩,⟨29491200,[T 0 24,T 24 25,T 25 26],[T 0 28]⟩,⟨32768000,[T 0 25,T 25 26],[T 0 29]⟩,⟨36044800,[T 0 26,T 26 27],[T 0 30]⟩,⟨39321600,[T 0 27,T 27 28],[T 0 31]⟩]
def p28 : Array SexticBands.Piece := #[⟨3276800,[T 0 13],[T 0 13]⟩,⟨6553600,[T 0 13],[T 0 18]⟩,⟨9830400,[T 0 13,T 13 14],[T 0 20]⟩,⟨13107200,[T 0 15,T 15 17,T 17 18],[T 0 22]⟩,⟨16384000,[T 0 17,T 17 19,T 19 20,T 20 21],[T 0 23]⟩,⟨19660800,[T 0 19,T 19 22],[T 0 24]⟩,⟨22937600,[T 0 21,T 21 23],[T 0 26]⟩,⟨26214400,[T 0 22,T 22 24],[T 0 27]⟩,⟨29491200,[T 0 23,T 23 24,T 24 25],[T 0 28]⟩,⟨32768000,[T 0 24,T 24 25],[T 0 28,T 28 29]⟩,⟨36044800,[T 0 25,T 25 26],[T 0 29,T 29 30]⟩,⟨39321600,[T 0 26,T 26 27],[T 0 30,T 30 31]⟩]
def p29 : Array SexticBands.Piece := #[⟨3276800,[T 0 13],[T 0 13]⟩,⟨6553600,[T 0 13],[T 0 17]⟩,⟨9830400,[T 0 13],[T 0 19]⟩,⟨13107200,[T 0 14,T 14 16,T 16 17],[T 0 21]⟩,⟨16384000,[T 0 16,T 16 19,T 19 20],[T 0 23]⟩,⟨19660800,[T 0 18,T 18 21],[T 0 24]⟩,⟨22937600,[T 0 20,T 20 22],[T 0 25]⟩,⟨26214400,[T 0 21,T 21 23],[T 0 26]⟩,⟨29491200,[T 0 22,T 22 23],[T 0 27]⟩,⟨32768000,[T 0 23,T 23 24],[T 0 28,T 28 29]⟩,⟨36044800,[T 0 24,T 24 25],[T 0 28,T 28 29,T 29 30]⟩,⟨39321600,[T 0 24,T 24 25],[T 0 29,T 29 30,T 30 31]⟩]
def p30 : Array SexticBands.Piece := #[⟨3276800,[T 0 12],[T 0 12]⟩,⟨6553600,[T 0 12],[T 0 17]⟩,⟨9830400,[T 0 12],[T 0 19]⟩,⟨13107200,[T 0 13,T 13 15,T 15 16,T 16 17],[T 0 20]⟩,⟨16384000,[T 0 16,T 16 18,T 18 19],[T 0 22]⟩,⟨19660800,[T 0 17,T 17 20],[T 0 23]⟩,⟨22937600,[T 0 19,T 19 21],[T 0 24]⟩,⟨26214400,[T 0 20,T 20 22],[T 0 25]⟩,⟨29491200,[T 0 21,T 21 22],[T 0 26,T 26 27]⟩,⟨32768000,[T 0 22,T 22 23],[T 0 27,T 27 28]⟩,⟨36044800,[T 0 23,T 23 24],[T 0 27,T 27 28,T 28 29]⟩,⟨39321600,[T 0 23,T 23 24],[T 0 28,T 28 30,T 30 31]⟩]
def p31 : Array SexticBands.Piece := #[⟨3276800,[T 0 12],[T 0 12]⟩,⟨6553600,[T 0 12],[T 0 16]⟩,⟨9830400,[T 0 12],[T 0 18]⟩,⟨13107200,[T 0 12,T 12 14,T 14 15,T 15 16],[T 0 19]⟩,⟨16384000,[T 0 14,T 14 17,T 17 18],[T 0 21]⟩,⟨19660800,[T 0 16,T 16 19],[T 0 22]⟩,⟨22937600,[T 0 18,T 18 20],[T 0 23]⟩,⟨26214400,[T 0 19,T 19 20],[T 0 24,T 24 25]⟩,⟨29491200,[T 0 20,T 20 21],[T 0 25,T 25 26]⟩,⟨32768000,[T 0 21,T 21 22],[T 0 25,T 25 26,T 26 27,T 27 28]⟩,⟨36044800,[T 0 21,T 21 22],[T 0 26,F 26 28,T 28 29]⟩,⟨39321600,[T 0 22,T 22 23],[T 0 27,T 27 29,T 29 30,F 30 31]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowsG1 : ∀ j : Fin 16, GoodRow grid table 0 21 (16 + j.val)
  | ⟨0, _⟩ => checked_row grid table 0 21 16 ⟨1310720000,⟨1210880000,1244620000⟩,⟨411080000,501640000⟩,⟨37069600,81445000⟩,⟨7052800,37184000⟩,⟨47928000,90918800⟩,⟨0,0⟩⟩ rfl p16 (by decide +kernel)
  | ⟨1, _⟩ => checked_row grid table 0 21 17 ⟨1310720000,⟨1244500000,1271480000⟩,⟨318400000,411200000⟩,⟨38844000,83420400⟩,⟨8325600,39232200⟩,⟨47392000,90588400⟩,⟨0,0⟩⟩ rfl p17 (by decide +kernel)
  | ⟨2, _⟩ => checked_row grid table 0 21 18 ⟨1310720000,⟨1271360000,1291480000⟩,⟨224020000,318520000⟩,⟨40525600,85194200⟩,⟨9593600,41255200⟩,⟨46828000,90203400⟩,⟨0,0⟩⟩ rfl p18 (by decide +kernel)
  | ⟨3, _⟩ => checked_row grid table 0 21 19 ⟨1310720000,⟨1291360000,1304460000⟩,⟨128400000,224140000⟩,⟨42108800,86763600⟩,⟨10856000,43254400⟩,⟨46235200,89765200⟩,⟨0,0⟩⟩ rfl p19 (by decide +kernel)
  | ⟨4, _⟩ => checked_row grid table 0 21 20 ⟨1310720000,⟨1304340000,1310380000⟩,⟨32100000,128520000⟩,⟨43590400,88123000⟩,⟨12111200,45227000⟩,⟨45615200,89271000⟩,⟨0,0⟩⟩ rfl p20 (by decide +kernel)
  | ⟨5, _⟩ => checked_row grid table 0 21 21 ⟨1310720000,⟨1309080000,1310720000⟩,⟨-64360000,32220000⟩,⟨44967200,89271000⟩,⟨13359200,47173000⟩,⟨44967200,88723600⟩,⟨0,0⟩⟩ rfl p21 (by decide +kernel)
  | ⟨6, _⟩ => checked_row grid table 0 21 22 ⟨1310720000,⟨1300800000,1309200000⟩,⟨-160500000,-64240000⟩,⟨46235200,90203400⟩,⟨14600000,49089600⟩,⟨44292000,88123000⟩,⟨0,0⟩⟩ rfl p22 (by decide +kernel)
  | ⟨7, _⟩ => checked_row grid table 0 21 23 ⟨1310720000,⟨1285460000,1300920000⟩,⟨-255760000,-160380000⟩,⟨47392000,90918800⟩,⟨15831200,50976800⟩,⟨43590400,87469200⟩,⟨0,0⟩⟩ rfl p23 (by decide +kernel)
  | ⟨8, _⟩ => checked_row grid table 0 21 24 ⟨1310720000,⟨1263180000,1285580000⟩,⟨-349640000,-255640000⟩,⟨48435200,91415800⟩,⟨17052800,52834600⟩,⟨42862400,86763600⟩,⟨0,0⟩⟩ rfl p24 (by decide +kernel)
  | ⟨9, _⟩ => checked_row grid table 0 21 25 ⟨1310720000,⟨1234040000,1263300000⟩,⟨-441620000,-349520000⟩,⟨49361600,91691600⟩,⟨18264000,54658800⟩,⟨42108800,86004800⟩,⟨0,0⟩⟩ rfl p25 (by decide +kernel)
  | ⟨10, _⟩ => checked_row grid table 0 21 26 ⟨1310720000,⟨1198200000,1234160000⟩,⟨-531200000,-441500000⟩,⟨50168800,91750400⟩,⟨19464800,56450800⟩,⟨41329600,85194200⟩,⟨0,0⟩⟩ rfl p26 (by decide +kernel)
  | ⟨11, _⟩ => checked_row grid table 0 21 27 ⟨1310720000,⟨1155880000,1198320000⟩,⟨-617920000,-531080000⟩,⟨50854400,91750400⟩,⟨20653600,58209200⟩,⟨40525600,84333200⟩,⟨0,0⟩⟩ rfl p27 (by decide +kernel)
  | ⟨12, _⟩ => checked_row grid table 0 21 28 ⟨1310720000,⟨1107300000,1156000000⟩,⟨-701280000,-617800000⟩,⟨51418400,91750400⟩,⟨21830400,59932600⟩,⟨39696800,83420400⟩,⟨0,0⟩⟩ rfl p28 (by decide +kernel)
  | ⟨13, _⟩ => checked_row grid table 0 21 29 ⟨1310720000,⟨1052720000,1107420000⟩,⟨-780840000,-701160000⟩,⟨51760000,91750400⟩,⟨22993600,61619600⟩,⟨38844000,82457200⟩,⟨0,0⟩⟩ rfl p29 (by decide +kernel)
  | ⟨14, _⟩ => checked_row grid table 0 21 30 ⟨1310720000,⟨992420000,1052840000⟩,⟨-856180000,-780720000⟩,⟨51289600,91750400⟩,⟨24142400,63268800⟩,⟨37968800,81445000⟩,⟨0,0⟩⟩ rfl p30 (by decide +kernel)
  | ⟨15, _⟩ => checked_row grid table 0 21 31 ⟨1310720000,⟨926740000,992540000⟩,⟨-926860000,-856060000⟩,⟨50694400,91750400⟩,⟨25277600,64880200⟩,⟨37069600,80383800⟩,⟨0,0⟩⟩ rfl p31 (by decide +kernel)
  | ⟨_ + 16, h⟩ => absurd h (by omega)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
theorem boundsG1 : ∀ j : Fin 16, ∀ k : Fin 32, mass k (16 + j.val) ≤ table.lower (16 + j.val) (projectionRange grid (16 + j.val) (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def p32 : Array SexticBands.Piece := #[⟨3276800,[T 0 11],[T 0 11]⟩,⟨6553600,[T 0 11],[T 0 15]⟩,⟨9830400,[T 0 11],[T 0 17]⟩,⟨13107200,[T 0 11,T 11 13,T 13 14,T 14 15],[T 0 18]⟩,⟨16384000,[T 0 13,T 13 16,T 16 17],[T 0 20]⟩,⟨19660800,[T 0 15,T 15 18],[T 0 21]⟩,⟨22937600,[T 0 16,T 16 18,T 18 19],[T 0 22]⟩,⟨26214400,[T 0 17,T 17 19],[T 0 23,T 23 24]⟩,⟨29491200,[T 0 18,T 18 20],[T 0 23,T 23 24,T 24 25]⟩,⟨32768000,[T 0 19,T 19 20],[T 0 24,T 24 25,T 25 26,T 26 27]⟩,⟨36044800,[T 0 20,T 20 21],[T 0 25,F 25 27,T 27 28,F 28 29,F 29 30]⟩,⟨39321600,[T 0 20,T 20 21,T 21 22],[T 0 25,F 25 28,F 28 30,F 30 31,F 31 32]⟩]
def p33 : Array SexticBands.Piece := #[⟨3276800,[T 0 11],[T 0 11]⟩,⟨6553600,[T 0 11],[T 0 14]⟩,⟨9830400,[T 0 11],[T 0 16]⟩,⟨13107200,[T 0 11,T 11 12,T 12 13],[T 0 17]⟩,⟨16384000,[T 0 12,T 12 14,T 14 15,T 15 16],[T 0 19]⟩,⟨19660800,[T 0 14,T 14 16,T 16 17],[T 0 20]⟩,⟨22937600,[T 0 15,T 15 17],[T 0 20,T 20 21]⟩,⟨26214400,[T 0 16,T 16 18],[T 0 21,T 21 22]⟩,⟨29491200,[T 0 17,T 17 18,T 18 19],[T 0 22,T 22 23,T 23 24]⟩,⟨32768000,[T 0 18,T 18 19],[T 0 23,F 23 25,F 25 26,F 26 27,F 27 28]⟩,⟨36044800,[T 0 19,T 19 20],[T 0 23,F 23 26,F 26 28,F 28 29,F 29 30,F 30 31]⟩,⟨39321600,[T 0 19,T 19 20],[T 0 24,F 24 27,F 27 29,F 29 31,F 31 32,F 32 33]⟩]
def p34 : Array SexticBands.Piece := #[⟨3276800,[T 0 10],[T 0 10]⟩,⟨6553600,[T 0 10],[T 0 13]⟩,⟨9830400,[T 0 10],[T 0 15]⟩,⟨13107200,[T 0 10,T 10 11],[T 0 16]⟩,⟨16384000,[T 0 11,T 11 13,T 13 14,T 14 15],[T 0 17]⟩,⟨19660800,[T 0 12,T 12 14,T 14 15],[T 0 18]⟩,⟨22937600,[T 0 14,T 14 16],[T 0 19]⟩,⟨26214400,[T 0 15,T 15 17],[T 0 20,T 20 21]⟩,⟨29491200,[T 0 16,T 16 17],[T 0 20,T 20 21,T 21 22,F 22 23,F 23 24,F 24 25]⟩,⟨32768000,[T 0 16,T 16 18],[T 0 21,F 21 23,F 23 25,F 25 26,F 26 27,F 27 28,F 28 29]⟩,⟨36044800,[T 0 17,T 17 18],[T 0 22,F 22 25,F 25 27,F 27 29,F 29 30,F 30 31]⟩,⟨39321600,[T 0 18,T 18 19],[F 0 23,F 23 27,F 27 30,F 30 32,F 32 33]⟩]
def p35 : Array SexticBands.Piece := #[⟨3276800,[T 0 9],[T 0 9]⟩,⟨6553600,[T 0 9],[T 0 12]⟩,⟨9830400,[T 0 9],[T 0 14]⟩,⟨13107200,[T 0 9],[T 0 15]⟩,⟨16384000,[T 0 9,T 9 11,T 11 12,T 12 13],[T 0 16]⟩,⟨19660800,[T 0 11,T 11 13,T 13 14],[T 0 17]⟩,⟨22937600,[T 0 12,T 12 14,T 14 15],[T 0 17]⟩,⟨26214400,[T 0 13,T 13 15],[T 0 18,T 18 19]⟩,⟨29491200,[T 0 14,T 14 16],[T 0 19,T 19 20,F 20 21,F 21 22,F 22 23,F 23 24,F 24 25,F 25 26,F 26 27]⟩,⟨32768000,[T 0 15,T 15 16],[T 0 19,F 19 21,F 21 23,F 23 25,F 25 27,F 27 28,F 28 29,F 29 30]⟩,⟨36044800,[T 0 15,T 15 17],[T 0 20,F 20 23,F 23 26,F 26 28,F 28 30,F 30 31,F 31 32]⟩,⟨39321600,[T 0 16,T 16 17],[F 0 21,F 21 25,F 25 28,F 28 30,F 30 32,F 32 33,F 33 34]⟩]
def p36 : Array SexticBands.Piece := #[⟨3276800,[T 0 8],[T 0 8]⟩,⟨6553600,[T 0 8],[T 0 11]⟩,⟨9830400,[T 0 8],[T 0 12]⟩,⟨13107200,[T 0 8],[T 0 14]⟩,⟨16384000,[T 0 8,T 8 9,T 9 10],[T 0 14]⟩,⟨19660800,[T 0 9,T 9 11,T 11 12,T 12 13],[T 0 15]⟩,⟨22937600,[T 0 10,T 10 12,T 12 13],[T 0 16]⟩,⟨26214400,[T 0 11,T 11 13,T 13 14],[T 0 16]⟩,⟨29491200,[T 0 12,T 12 14],[T 0 17,T 17 18,F 19 20,F 20 21,F 21 22,F 22 23,F 23 24,F 24 25,F 25 26,F 26 27,F 27 28,F 28 29]⟩,⟨32768000,[T 0 13,T 13 15],[T 0 18,F 18 20,F 20 22,F 22 24,F 24 26,F 26 28,F 28 29,F 29 30,F 30 31]⟩,⟨36044800,[T 0 14,T 14 15],[T 0 18,F 18 21,F 21 24,F 24 27,F 27 29,F 29 31,F 31 32,F 32 33]⟩,⟨39321600,[T 0 14,T 14 15],[F 0 19,F 19 23,F 23 27,F 27 30,F 30 32,F 32 33,F 33 34,F 34 35]⟩]
def p37 : Array SexticBands.Piece := #[⟨3276800,[T 0 7],[T 0 7]⟩,⟨6553600,[T 0 7],[T 0 10]⟩,⟨9830400,[T 0 7],[T 0 11]⟩,⟨13107200,[T 0 7],[T 0 12]⟩,⟨16384000,[T 0 7,T 7 8],[T 0 13]⟩,⟨19660800,[T 0 7,T 7 9,T 9 10],[T 0 13]⟩,⟨22937600,[T 0 9,T 9 10,T 10 11,T 11 12],[T 0 14]⟩,⟨26214400,[T 0 9,T 9 11,T 11 12],[T 0 15,F 21 22,F 22 23,F 23 24,F 24 25,F 25 26]⟩,⟨29491200,[T 0 10,T 10 12,T 12 13],[T 0 15,F 18 19,F 19 20,F 20 21,F 21 23,F 23 25,F 25 27,F 27 28,F 28 29,F 29 30]⟩,⟨32768000,[T 0 11,T 11 13],[T 0 15,T 15 16,F 16 17,F 17 18,F 18 20,F 20 22,F 22 25,F 25 27,F 27 29,F 29 30,F 30 31,F 31 32]⟩,⟨36044800,[T 0 12,T 12 13],[T 0 16,F 16 18,F 18 21,F 21 24,F 24 27,F 27 30,F 30 32,F 32 33,F 33 34]⟩,⟨39321600,[T 0 12,T 12 13,T 13 14],[T 0 16,F 16 19,F 19 23,F 23 27,F 27 30,F 30 32,F 32 34,F 34 35]⟩]
def p38 : Array SexticBands.Piece := #[⟨3276800,[T 0 6],[T 0 6]⟩,⟨6553600,[T 0 6],[T 0 8]⟩,⟨9830400,[T 0 6],[T 0 9]⟩,⟨13107200,[T 0 6],[T 0 10]⟩,⟨16384000,[T 0 6],[T 0 11]⟩,⟨19660800,[T 0 6,T 6 7],[T 0 11]⟩,⟨22937600,[T 0 7,T 7 8],[T 0 12]⟩,⟨26214400,[T 0 7,T 7 9,T 9 10],[T 0 12,F 19 20,F 20 21,F 21 22,F 22 23,F 23 24,F 24 25,F 25 26,F 26 27,F 27 28]⟩,⟨29491200,[T 0 8,T 8 10,T 10 11],[T 0 13,F 17 18,F 18 19,F 19 21,F 21 23,F 23 25,F 25 27,F 27 29,F 29 30,F 30 31]⟩,⟨32768000,[T 0 9,T 9 11],[T 0 13,F 16 17,F 17 19,F 19 22,F 22 25,F 25 28,F 28 30,F 30 31,F 31 32,F 32 33]⟩,⟨36044800,[T 0 9,T 9 11],[T 0 14,F 15 16,F 16 18,F 18 21,F 21 25,F 25 28,F 28 31,F 31 33,F 33 34]⟩,⟨39321600,[T 0 10,T 10 11,T 11 12],[T 0 14,F 14 15,F 15 17,F 17 21,F 21 25,F 25 29,F 29 32,F 32 34,F 34 35,F 35 36]⟩]
def p39 : Array SexticBands.Piece := #[⟨3276800,[T 0 5],[T 0 5]⟩,⟨6553600,[T 0 5],[T 0 7]⟩,⟨9830400,[T 0 5],[T 0 8]⟩,⟨13107200,[T 0 5],[T 0 8]⟩,⟨16384000,[T 0 5],[T 0 9]⟩,⟨19660800,[T 0 5],[T 0 9]⟩,⟨22937600,[T 0 5],[T 0 10,F 20 21,F 21 22,F 22 23,F 23 24,F 24 25,F 25 26]⟩,⟨26214400,[T 0 5,T 5 6],[T 0 10,F 17 18,F 18 19,F 19 21,F 21 23,F 23 25,F 25 27,F 27 28,F 28 29]⟩,⟨29491200,[T 0 6,T 6 7],[T 0 10,F 16 17,F 17 19,F 19 21,F 21 24,F 24 27,F 27 29,F 29 30,F 30 31,F 31 32]⟩,⟨32768000,[T 0 6,T 6 7,T 7 8],[T 0 11,F 15 16,F 16 18,F 18 21,F 21 25,F 25 28,F 28 30,F 30 32,F 32 33,F 33 34]⟩,⟨36044800,[T 0 7,T 7 8,T 8 9],[T 0 11,F 14 15,F 15 17,F 17 20,F 20 24,F 24 28,F 28 31,F 31 33,F 33 34,F 34 35]⟩,⟨39321600,[T 0 7,T 7 8,T 8 9],[T 0 11,F 14 16,F 16 19,F 19 24,F 24 28,F 28 32,F 32 34,F 34 35,F 35 36,F 36 37]⟩]
def p40 : Array SexticBands.Piece := #[⟨3276800,[T 0 4],[T 0 4]⟩,⟨6553600,[T 0 4],[T 0 5]⟩,⟨9830400,[T 0 4],[T 0 6]⟩,⟨13107200,[T 0 4],[T 0 6]⟩,⟨16384000,[T 0 4],[T 0 7]⟩,⟨19660800,[T 0 4],[T 0 7]⟩,⟨22937600,[T 0 4],[T 0 7,F 17 18,F 18 19,F 19 20,F 20 22,F 22 24,F 24 25,F 25 26,F 26 27,F 27 28]⟩,⟨26214400,[T 0 4],[T 0 7,F 16 17,F 17 19,F 19 21,F 21 24,F 24 26,F 26 28,F 28 29,F 29 30]⟩,⟨29491200,[T 0 4],[T 0 8,F 15 16,F 16 18,F 18 21,F 21 24,F 24 27,F 27 29,F 29 31,F 31 32]⟩,⟨32768000,[T 0 4],[T 0 8,F 14 15,F 15 17,F 17 20,F 20 24,F 24 28,F 28 31,F 31 33,F 33 34]⟩,⟨36044800,[T 0 4],[T 0 8,F 13 14,F 14 16,F 16 20,F 20 25,F 25 29,F 29 32,F 32 34,F 34 35,F 35 36]⟩,⟨39321600,[T 0 4,T 4 5],[T 0 8,F 13 14,F 14 17,F 17 22,F 22 27,F 27 31,F 31 34,F 34 36,F 36 37]⟩]
def p41 : Array SexticBands.Piece := #[⟨3276800,[T 0 2],[T 0 2]⟩,⟨6553600,[T 0 2],[T 0 3]⟩,⟨9830400,[T 0 2],[T 0 3]⟩,⟨13107200,[T 0 2],[T 0 3]⟩,⟨16384000,[T 0 2],[T 0 4]⟩,⟨19660800,[T 0 2],[T 0 4,F 17 18,F 18 19,F 19 20,F 20 21,F 21 22,F 22 23,F 23 24,F 24 25,F 25 26]⟩,⟨22937600,[T 0 2],[T 0 4,F 15 16,F 16 17,F 17 19,F 19 21,F 21 23,F 23 25,F 25 27,F 27 28,F 28 29]⟩,⟨26214400,[T 0 2],[T 0 4,F 14 15,F 15 17,F 17 20,F 20 23,F 23 26,F 26 28,F 28 30,F 30 31]⟩,⟨29491200,[T 0 2],[T 0 4,F 13 14,F 14 16,F 16 19,F 19 23,F 23 27,F 27 30,F 30 32,F 32 33]⟩,⟨32768000,[T 0 2],[T 0 4,F 12 13,F 13 15,F 15 19,F 19 24,F 24 28,F 28 31,F 31 33,F 33 34,F 34 35]⟩,⟨36044800,[T 0 2],[T 0 4,F 12 13,F 13 16,F 16 21,F 21 26,F 26 30,F 30 33,F 33 35,F 35 36]⟩,⟨39321600,[T 0 2],[T 0 4,F 12 14,F 14 18,F 18 24,F 24 29,F 29 33,F 33 35,F 35 36,F 36 37,F 37 38]⟩]
def p42 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[F 18 19,F 19 20,F 20 21,F 21 22,F 22 23]⟩,⟨19660800,[],[F 14 15,F 15 16,F 16 18,F 18 20,F 20 22,F 22 24,F 24 25,F 25 26,F 26 27]⟩,⟨22937600,[],[F 13 14,F 14 16,F 16 19,F 19 22,F 22 25,F 25 27,F 27 28,F 28 29,F 29 30]⟩,⟨26214400,[],[F 11 12,F 12 13,F 13 15,F 15 19,F 19 23,F 23 26,F 26 29,F 29 31,F 31 32]⟩,⟨29491200,[],[F 11 12,F 12 14,F 14 18,F 18 23,F 23 27,F 27 30,F 30 32,F 32 33,F 33 34]⟩,⟨32768000,[],[F 10 11,F 11 13,F 13 17,F 17 23,F 23 28,F 28 31,F 31 33,F 33 34,F 34 35]⟩,⟨36044800,[],[F 10 12,F 12 16,F 16 22,F 22 28,F 28 32,F 32 34,F 34 36,F 36 37]⟩,⟨39321600,[],[F 9 10,F 10 12,F 12 17,F 17 24,F 24 30,F 30 34,F 34 36,F 36 37,F 37 38]⟩]
def p43 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[F 15 16,F 16 17,F 17 18,F 18 19,F 19 20,F 20 21,F 21 22,F 22 23,F 23 24]⟩,⟨19660800,[],[F 12 13,F 13 14,F 14 16,F 16 19,F 19 22,F 22 24,F 24 26,F 26 27,F 27 28]⟩,⟨22937600,[],[F 10 11,F 11 12,F 12 14,F 14 17,F 17 21,F 21 24,F 24 27,F 27 29,F 29 30]⟩,⟨26214400,[],[F 9 10,F 10 12,F 12 15,F 15 20,F 20 25,F 25 28,F 28 30,F 30 31,F 31 32]⟩,⟨29491200,[],[F 9 10,F 10 12,F 12 16,F 16 22,F 22 27,F 27 30,F 30 32,F 32 33,F 33 34]⟩,⟨32768000,[],[F 8 9,F 9 11,F 11 15,F 15 21,F 21 27,F 27 31,F 31 33,F 33 34,F 34 35,F 35 36]⟩,⟨36044800,[],[F 7 8,F 8 10,F 10 14,F 14 21,F 21 27,F 27 32,F 32 35,F 35 36,F 36 37]⟩,⟨39321600,[],[F 7 8,F 8 10,F 10 15,F 15 22,F 22 29,F 29 33,F 33 36,F 36 37,F 37 38]⟩]
def p44 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[F 13 14,F 14 15,F 15 17,F 17 19,F 19 21,F 21 23,F 23 24,F 24 25]⟩,⟨19660800,[],[F 10 11,F 11 12,F 12 14,F 14 17,F 17 20,F 20 23,F 23 25,F 25 27,F 27 28]⟩,⟨22937600,[],[F 8 9,F 9 10,F 10 12,F 12 15,F 15 19,F 19 23,F 23 26,F 26 28,F 28 29,F 29 30,F 30 31]⟩,⟨26214400,[],[F 7 8,F 8 10,F 10 13,F 13 18,F 18 23,F 23 27,F 27 30,F 30 31,F 31 32,F 32 33]⟩,⟨29491200,[],[F 5 6,F 6 7,F 7 9,F 9 12,F 12 17,F 17 23,F 23 28,F 28 31,F 31 33,F 33 34]⟩,⟨32768000,[],[F 1 2,F 2 3,F 3 4,F 4 5,F 5 6,F 6 8,F 8 12,F 12 18,F 18 25,F 25 30,F 30 33,F 33 35,F 35 36]⟩,⟨36044800,[],[F 0 2,F 2 4,F 4 6,F 6 9,F 9 14,F 14 21,F 21 28,F 28 32,F 32 35,F 35 36,F 36 37]⟩,⟨39321600,[],[F 0 3,F 3 5,F 5 8,F 8 13,F 13 21,F 21 28,F 28 33,F 33 36,F 36 37,F 37 38]⟩]
def p45 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[F 15 16,F 16 17,F 17 18,F 18 19,F 19 20,F 20 21]⟩,⟨16384000,[],[F 10 11,F 11 12,F 12 14,F 14 16,F 16 19,F 19 21,F 21 23,F 23 24,F 24 25,F 25 26]⟩,⟨19660800,[],[F 7 8,F 8 9,F 9 11,F 11 14,F 14 18,F 18 22,F 22 25,F 25 27,F 27 28,F 28 29]⟩,⟨22937600,[],[F 1 2,F 2 3,F 3 4,F 4 5,F 5 7,F 7 9,F 9 12,F 12 17,F 17 22,F 22 26,F 26 28,F 28 30,F 30 31]⟩,⟨26214400,[],[F 0 3,F 3 6,F 6 9,F 9 14,F 14 20,F 20 25,F 25 29,F 29 31,F 31 32,F 32 33]⟩,⟨29491200,[⟨⟨0,1⟩,false,26214400⟩],[F 0 5,F 5 9,F 9 15,F 15 22,F 22 27,F 27 31,F 31 33,F 33 34]⟩,⟨32768000,[⟨⟨0,1⟩,false,29491200⟩],[F 0 6,F 6 12,F 12 20,F 20 27,F 27 31,F 31 34,F 34 35,F 35 36]⟩,⟨36044800,[⟨⟨0,1⟩,false,32768000⟩],[F 0 7,F 7 14,F 14 22,F 22 29,F 29 33,F 33 35,F 35 36,F 36 37]⟩,⟨39321600,[⟨⟨0,2⟩,false,36044800⟩],[F 0 9,F 9 18,F 18 26,F 26 32,F 32 35,F 35 37,F 37 38]⟩]
def p46 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[F 12 13,F 13 14,F 14 15,F 15 17,F 17 19,F 19 20,F 20 21,F 21 22]⟩,⟨16384000,[],[F 5 6,F 6 7,F 7 8,F 8 10,F 10 13,F 13 16,F 16 19,F 19 22,F 22 24,F 24 25,F 25 26]⟩,⟨19660800,[],[F 0 3,F 3 6,F 6 9,F 9 13,F 13 18,F 18 22,F 22 25,F 25 27,F 27 28,F 28 29]⟩,⟨22937600,[⟨⟨0,1⟩,false,19660800⟩],[F 0 5,F 5 10,F 10 16,F 16 22,F 22 26,F 26 29,F 29 30,F 30 31]⟩,⟨26214400,[T 0 1],[F 0 7,F 7 14,F 14 21,F 21 26,F 26 29,F 29 31,F 31 32,F 32 33]⟩,⟨29491200,[⟨⟨0,2⟩,false,26214400⟩],[F 0 9,F 9 17,F 17 24,F 24 29,F 29 32,F 32 33,F 33 34]⟩,⟨32768000,[T 0 2],[F 0 11,F 11 20,F 20 27,F 27 31,F 31 34,F 34 35,F 35 36]⟩,⟨36044800,[T 0 3],[F 0 13,F 13 23,F 23 30,F 30 34,F 34 36,F 36 37]⟩,⟨39321600,[T 0 3],[F 0 14,F 14 24,F 24 31,F 31 35,F 35 37,F 37 38]⟩]
def p47 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[F 7 8,F 8 9,F 9 11,F 11 13,F 13 16,F 16 18,F 18 20,F 20 21,F 21 22,F 22 23]⟩,⟨16384000,[],[F 0 3,F 3 6,F 6 10,F 10 15,F 15 19,F 19 22,F 22 24,F 24 25,F 25 26,F 26 27]⟩,⟨19660800,[⟨⟨0,1⟩,false,16384000⟩],[F 0 7,F 7 13,F 13 19,F 19 24,F 24 27,F 27 28,F 28 29]⟩,⟨22937600,[⟨⟨0,2⟩,false,19660800⟩],[F 0 9,F 9 17,F 17 23,F 23 27,F 27 29,F 29 30,F 30 31]⟩,⟨26214400,[T 0 2],[F 0 12,F 12 21,F 21 27,F 27 30,F 30 32,F 32 33]⟩,⟨29491200,[T 0 3],[F 0 14,F 14 23,F 23 29,F 29 32,F 32 33,F 33 34]⟩,⟨32768000,[T 0 4],[F 0 16,F 16 25,F 25 30,F 30 33,F 33 35,F 35 36]⟩,⟨36044800,[T 0 4],[F 0 17,F 17 26,F 26 32,F 32 35,F 35 36,F 36 37]⟩,⟨39321600,[T 0 5],[F 0 18,F 18 28,F 28 33,F 33 36,F 36 37,F 37 38]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowsG2 : ∀ j : Fin 16, GoodRow grid table 0 21 (32 + j.val)
  | ⟨0, _⟩ => checked_row grid table 0 21 32 ⟨1310720000,⟨856060000,926860000⟩,⟨-992540000,-926740000⟩,⟨49977600,91750400⟩,⟨26396800,66453800⟩,⟨36148800,79273600⟩,⟨0,0⟩⟩ rfl p32 (by decide +kernel)
  | ⟨1, _⟩ => checked_row grid table 0 21 33 ⟨1310720000,⟨780720000,856180000⟩,⟨-1052840000,-992420000⟩,⟨49140800,91644000⟩,⟨27500800,67985400⟩,⟨35206400,78115800⟩,⟨0,0⟩⟩ rfl p33 (by decide +kernel)
  | ⟨2, _⟩ => checked_row grid table 0 21 34 ⟨1310720000,⟨701160000,780840000⟩,⟨-1107420000,-1052720000⟩,⟨48185600,91312200⟩,⟨28588000,69477800⟩,⟨34242400,76910400⟩,⟨0,0⟩⟩ rfl p34 (by decide +kernel)
  | ⟨3, _⟩ => checked_row grid table 0 21 35 ⟨1310720000,⟨617800000,701280000⟩,⟨-1156000000,-1107300000⟩,⟨47113600,90760600⟩,⟨29657600,70928200⟩,⟨33257600,75660200⟩,⟨0,0⟩⟩ rfl p35 (by decide +kernel)
  | ⟨4, _⟩ => checked_row grid table 0 21 36 ⟨1310720000,⟨531080000,617920000⟩,⟨-1198320000,-1155880000⟩,⟨45928800,89990600⟩,⟨30709600,72335200⟩,⟨32252800,74363800⟩,⟨0,0⟩⟩ rfl p36 (by decide +kernel)
  | ⟨5, _⟩ => checked_row grid table 0 21 37 ⟨1310720000,⟨441500000,531200000⟩,⟨-1234160000,-1198200000⟩,⟨44632800,89003600⟩,⟨31743200,73698800⟩,⟨31228800,73021200⟩,⟨0,0⟩⟩ rfl p37 (by decide +kernel)
  | ⟨6, _⟩ => checked_row grid table 0 21 38 ⟨1310720000,⟨349520000,441620000⟩,⟨-1263300000,-1234040000⟩,⟨43229600,87803800⟩,⟨32757600,75017600⟩,⟨30186400,71636600⟩,⟨0,0⟩⟩ rfl p38 (by decide +kernel)
  | ⟨7, _⟩ => checked_row grid table 0 21 39 ⟨1310720000,⟨255640000,349640000⟩,⟨-1285580000,-1263180000⟩,⟨41721600,86391200⟩,⟨33752800,76291600⟩,⟨29124800,70208600⟩,⟨0,0⟩⟩ rfl p39 (by decide +kernel)
  | ⟨8, _⟩ => checked_row grid table 0 21 40 ⟨1310720000,⟨160380000,255760000⟩,⟨-1300920000,-1285460000⟩,⟨40114400,84770000⟩,⟨34727200,77519400⟩,⟨28046400,68737200⟩,⟨0,0⟩⟩ rfl p40 (by decide +kernel)
  | ⟨9, _⟩ => checked_row grid table 0 21 41 ⟨1310720000,⟨64240000,160500000⟩,⟨-1309200000,-1300800000⟩,⟨38409600,82944400⟩,⟨35680000,78701000⟩,⟨26951200,67225200⟩,⟨0,0⟩⟩ rfl p41 (by decide +kernel)
  | ⟨10, _⟩ => checked_row grid table 0 21 42 ⟨1310720000,⟨-32220000,64360000⟩,⟨-1310720000,-1309080000⟩,⟨36612000,80920000⟩,⟨36612000,79835000⟩,⟨25839200,65672600⟩,⟨0,0⟩⟩ rfl p42 (by decide +kernel)
  | ⟨11, _⟩ => checked_row grid table 0 21 43 ⟨1310720000,⟨-128520000,-32100000⟩,⟨-1310380000,-1304340000⟩,⟨34727200,78701000⟩,⟨37522400,80920000⟩,⟨24712000,64079400⟩,⟨0,0⟩⟩ rfl p43 (by decide +kernel)
  | ⟨12, _⟩ => checked_row grid table 0 21 44 ⟨1310720000,⟨-224140000,-128400000⟩,⟨-1304460000,-1291360000⟩,⟨32757600,76291600⟩,⟨38409600,81957400⟩,⟨23569600,62448400⟩,⟨0,0⟩⟩ rfl p44 (by decide +kernel)
  | ⟨13, _⟩ => checked_row grid table 0 21 45 ⟨1310720000,⟨-318520000,-224020000⟩,⟨-1291480000,-1271360000⟩,⟨30709600,73698800⟩,⟨39273600,82944400⟩,⟨22413600,60781000⟩,⟨0,0⟩⟩ rfl p45 (by decide +kernel)
  | ⟨14, _⟩ => checked_row grid table 0 21 46 ⟨1310720000,⟨-411200000,-318400000⟩,⟨-1271480000,-1244500000⟩,⟨28588000,70928200⟩,⟨40114400,83882400⟩,⟨21243200,59075800⟩,⟨0,0⟩⟩ rfl p46 (by decide +kernel)
  | ⟨15, _⟩ => checked_row grid table 0 21 47 ⟨1310720000,⟨-501640000,-411080000⟩,⟨-1244620000,-1210880000⟩,⟨26396800,67985400⟩,⟨40930400,84770000⟩,⟨20060800,57334200⟩,⟨0,0⟩⟩ rfl p47 (by decide +kernel)
  | ⟨_ + 16, h⟩ => absurd h (by omega)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
theorem boundsG2 : ∀ j : Fin 16, ∀ k : Fin 32, mass k (32 + j.val) ≤ table.lower (32 + j.val) (projectionRange grid (32 + j.val) (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def p48 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[F 12 13,F 13 14,F 14 15,F 15 16,F 16 17,F 17 18]⟩,⟨13107200,[],[F 0 1,F 1 3,F 3 6,F 6 9,F 9 13,F 13 17,F 17 20,F 20 22,F 22 23,F 23 24]⟩,⟨16384000,[⟨⟨0,1⟩,false,13107200⟩],[F 0 7,F 7 14,F 14 20,F 20 23,F 23 25,F 25 26,F 26 27]⟩,⟨19660800,[T 0 2],[F 0 10,F 10 18,F 18 23,F 23 26,F 26 28,F 28 29]⟩,⟨22937600,[T 0 3],[F 0 13,F 13 21,F 21 26,F 26 29,F 29 30,F 30 31]⟩,⟨26214400,[T 0 4],[F 0 16,F 16 24,F 24 29,F 29 31,F 31 32,F 32 33]⟩,⟨29491200,[T 0 4],[F 0 17,F 17 26,F 26 31,F 31 33,F 33 34,F 34 35]⟩,⟨32768000,[T 0 5],[F 0 19,F 19 27,F 27 32,F 32 34,F 34 35,F 35 36]⟩,⟨36044800,[T 0 6],[F 0 20,F 20 29,F 29 33,F 33 35,F 35 36,F 36 37]⟩,⟨39321600,[T 0 6],[F 0 21,F 21 30,F 30 35,F 35 37,F 37 38]⟩]
def p49 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[F 6 7,F 7 8,F 8 9,F 9 11,F 11 13,F 13 15,F 15 17,F 17 18,F 18 19,F 19 20]⟩,⟨13107200,[],[F 0 5,F 5 11,F 11 16,F 16 20,F 20 22,F 22 23,F 23 24]⟩,⟨16384000,[⟨⟨0,2⟩,false,13107200⟩],[F 0 10,F 10 18,F 18 23,F 23 25,F 25 26,F 26 27]⟩,⟨19660800,[T 0 3],[F 0 14,F 14 22,F 22 26,F 26 28,F 28 29,F 29 30]⟩,⟨22937600,[T 0 4],[F 0 16,F 16 24,F 24 28,F 28 30,F 30 31]⟩,⟨26214400,[T 0 5],[F 0 18,F 18 26,F 26 30,F 30 32,F 32 33]⟩,⟨29491200,[T 0 6],[F 0 20,F 20 28,F 28 32,F 32 34,F 34 35]⟩,⟨32768000,[T 0 7],[F 0 21,F 21 29,F 29 33,F 33 35,F 35 36]⟩,⟨36044800,[T 0 7],[F 0 22,F 22 30,F 30 34,F 34 36,F 36 37]⟩,⟨39321600,[T 0 8],[F 0 23,F 23 31,F 31 35,F 35 37,F 37 38]⟩]
def p50 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[F 1 2,F 2 4,F 4 7,F 7 11,F 11 15,F 15 18,F 18 20,F 20 21]⟩,⟨13107200,[T 0 1],[F 0 9,F 9 17,F 17 21,F 21 23,F 23 24,F 24 25]⟩,⟨16384000,[T 0 2],[F 0 14,F 14 21,F 21 25,F 25 27,F 27 28]⟩,⟨19660800,[T 0 4],[F 0 17,F 17 24,F 24 27,F 27 29,F 29 30]⟩,⟨22937600,[T 0 5],[F 0 18,F 18 26,F 26 29,F 29 31]⟩,⟨26214400,[T 0 6],[F 0 20,F 20 27,F 27 31,F 31 32,F 32 33]⟩,⟨29491200,[T 0 7],[F 0 21,F 21 29,F 29 32,F 32 34]⟩,⟨32768000,[T 0 8],[F 0 22,F 22 30,F 30 33,F 33 35,F 35 36]⟩,⟨36044800,[T 0 9],[F 0 23,F 23 31,F 31 35,F 35 36,F 36 37]⟩,⟨39321600,[T 0 9],[F 0 24,F 24 32,F 32 36,F 36 37,F 37 38]⟩]
def p51 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[F 0 4,F 4 11,F 11 16,F 16 19,F 19 21,F 21 22]⟩,⟨13107200,[T 0 2],[F 0 13,F 13 20,F 20 23,F 23 24,F 24 25]⟩,⟨16384000,[T 0 3],[F 0 16,F 16 23,F 23 26,F 26 27,F 27 28]⟩,⟨19660800,[T 0 5],[F 0 18,F 18 25,F 25 28,F 28 29,F 29 30]⟩,⟨22937600,[T 0 6],[F 0 20,F 20 27,F 27 30,F 30 31]⟩,⟨26214400,[T 0 7],[F 0 21,F 21 28,F 28 31,F 31 32,F 32 33]⟩,⟨29491200,[T 0 8],[F 0 23,F 23 30,F 30 33,F 33 34]⟩,⟨32768000,[T 0 9],[F 0 24,F 24 31,F 31 34,F 34 35,F 35 36]⟩,⟨36044800,[T 0 10],[F 0 25,F 25 32,F 32 35,F 35 36,F 36 37]⟩,⟨39321600,[T 0 11],[F 0 25,F 25 33,F 33 36,F 36 37,F 37 38]⟩]
def p52 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[F 6 7,F 7 8,F 8 10,F 10 12,F 12 14,F 14 15,F 15 16,F 16 17]⟩,⟨9830400,[⟨⟨0,1⟩,false,6553600⟩],[F 0 9,F 9 17,F 17 20,F 20 22]⟩,⟨13107200,[T 0 3],[F 0 15,F 15 21,F 21 24,F 24 25]⟩,⟨16384000,[T 0 4],[F 0 18,F 18 24,F 24 27,F 27 28]⟩,⟨19660800,[T 0 6],[F 0 20,F 20 26,F 26 28,F 28 29,F 29 30]⟩,⟨22937600,[T 0 7],[F 0 21,F 21 28,F 28 30,F 30 31]⟩,⟨26214400,[T 0 8],[F 0 22,F 22 29,F 29 32,F 32 33]⟩,⟨29491200,[T 0 9],[F 0 24,F 24 30,F 30 33,F 33 34]⟩,⟨32768000,[T 0 10],[F 0 25,F 25 32,F 32 34,F 34 35,F 35 36]⟩,⟨36044800,[T 0 11],[F 0 26,F 26 33,F 33 35,F 35 36,F 36 37]⟩,⟨39321600,[T 0 12],[F 0 26,F 26 33,F 33 36,F 36 37,F 37 38]⟩]
def p53 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[F 3 4,F 4 8,F 8 13,F 13 16,F 16 17,F 17 18]⟩,⟨9830400,[T 0 1],[F 0 13,F 13 19,F 19 22,F 22 23]⟩,⟨13107200,[T 0 3],[F 0 17,F 17 23,F 23 25,F 25 26]⟩,⟨16384000,[T 0 5],[F 0 19,F 19 25,F 25 27,F 27 28]⟩,⟨19660800,[T 0 7],[F 0 21,F 21 27,F 27 29,F 29 30]⟩,⟨22937600,[T 0 8],[F 0 22,F 22 28,F 28 30,F 30 31]⟩,⟨26214400,[T 0 10],[F 0 23,F 23 29,F 29 32,F 32 33]⟩,⟨29491200,[T 0 11],[F 0 24,F 24 31,F 31 33,F 33 34]⟩,⟨32768000,[T 0 12],[F 0 25,F 25 32,F 32 34,F 34 35]⟩,⟨36044800,[T 0 12],[F 0 26,F 26 33,F 33 35,F 35 36,F 36 37]⟩,⟨39321600,[T 0 13],[F 0 27,F 27 34,F 34 36,F 36 37,F 37 38]⟩]
def p54 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[F 1 4,F 4 13,F 13 17,F 17 19]⟩,⟨9830400,[T 0 2],[F 0 15,F 15 21,F 21 23]⟩,⟨13107200,[T 0 4],[F 0 18,F 18 23,F 23 25,F 25 26]⟩,⟨16384000,[T 0 6],[F 0 20,F 20 25,F 25 27,F 27 28]⟩,⟨19660800,[T 0 8],[F 0 22,F 22 27,F 27 29,F 29 30]⟩,⟨22937600,[T 0 9],[F 0 23,F 23 29,F 29 31]⟩,⟨26214400,[T 0 11],[F 0 24,F 24 30,F 30 32,F 32 33]⟩,⟨29491200,[T 0 12],[F 0 25,F 25 31,F 31 33,F 33 34]⟩,⟨32768000,[T 0 13],[F 0 26,F 26 32,F 32 34,F 34 35]⟩,⟨36044800,[T 0 14],[F 0 27,F 27 33,F 33 35,F 35 36]⟩,⟨39321600,[T 0 14],[F 0 28,F 28 34,F 34 36,F 36 37]⟩]
def p55 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[F 0 13,F 13 18,F 18 19,F 19 20]⟩,⟨9830400,[T 0 3],[F 0 17,F 17 22,F 22 23]⟩,⟨13107200,[T 0 5],[F 0 19,F 19 24,F 24 25,F 25 26]⟩,⟨16384000,[T 0 7],[F 0 21,F 21 26,F 26 27,F 27 28]⟩,⟨19660800,[T 0 9],[F 0 22,F 22 27,F 27 29,F 29 30]⟩,⟨22937600,[T 0 10],[F 0 24,F 24 29,F 29 31]⟩,⟨26214400,[T 0 12],[F 0 25,F 25 30,F 30 32,F 32 33]⟩,⟨29491200,[T 0 13],[F 0 26,F 26 31,F 31 33,F 33 34]⟩,⟨32768000,[T 0 14],[F 0 27,F 27 33,F 33 35]⟩,⟨36044800,[T 0 15],[F 0 28,F 28 34,F 34 36]⟩,⟨39321600,[T 0 16],[F 0 29,F 29 35,F 35 37]⟩]
def p56 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[F 0 15,F 15 19,F 19 20]⟩,⟨9830400,[T 0 3],[F 0 18,F 18 22,F 22 23]⟩,⟨13107200,[T 0 6],[F 0 20,F 20 24,F 24 25,F 25 26]⟩,⟨16384000,[T 0 8],[F 0 21,F 21 26,F 26 27,F 27 28]⟩,⟨19660800,[T 0 10],[F 0 23,F 23 28,F 28 29]⟩,⟨22937600,[T 0 11],[F 0 24,F 24 29,F 29 31]⟩,⟨26214400,[T 0 12],[F 0 25,F 25 30,F 30 32]⟩,⟨29491200,[T 0 14],[F 0 26,F 26 31,F 31 33,F 33 34]⟩,⟨32768000,[T 0 15],[F 0 27,F 27 33,F 33 34,F 34 35]⟩,⟨36044800,[T 0 16],[F 0 28,F 28 34,F 34 35,F 35 36]⟩,⟨39321600,[T 0 17],[F 0 29,F 29 35,F 35 36,F 36 37]⟩]
def p57 : Array SexticBands.Piece := #[⟨3276800,[],[F 7 15]⟩,⟨6553600,[T 0 1],[F 0 16,F 16 20]⟩,⟨9830400,[T 0 4],[F 0 18,F 18 22,F 22 23]⟩,⟨13107200,[T 0 7],[F 0 20,F 20 24,F 24 25,F 25 26]⟩,⟨16384000,[T 0 9],[F 0 22,F 22 26,F 26 27,F 27 28]⟩,⟨19660800,[T 0 10],[F 0 23,F 23 28,F 28 29]⟩,⟨22937600,[T 0 12],[F 0 25,F 25 29,F 29 30,F 30 31]⟩,⟨26214400,[T 0 13],[F 0 26,F 26 31,F 31 32]⟩,⟨29491200,[T 0 15],[F 0 27,F 27 32,F 32 33]⟩,⟨32768000,[T 0 16],[F 0 28,F 28 33,F 33 34]⟩,⟨36044800,[T 0 17],[F 0 29,F 29 34,F 34 35]⟩,⟨39321600,[T 0 18],[F 0 30,F 30 35,F 35 36]⟩]
def p58 : Array SexticBands.Piece := #[⟨3276800,[],[F 5 16]⟩,⟨6553600,[T 0 1],[F 0 17,F 17 20,F 20 21]⟩,⟨9830400,[T 0 5],[F 0 19,F 19 23]⟩,⟨13107200,[T 0 7],[F 0 21,F 21 25,F 25 26]⟩,⟨16384000,[T 0 9],[F 0 22,F 22 26,F 26 27,F 27 28]⟩,⟨19660800,[T 0 11],[F 0 24,F 24 28,F 28 29]⟩,⟨22937600,[T 0 13],[F 0 25,F 25 29,F 29 30,F 30 31]⟩,⟨26214400,[T 0 14],[F 0 26,F 26 31,F 31 32]⟩,⟨29491200,[T 0 16],[F 0 27,F 27 32,F 32 33]⟩,⟨32768000,[T 0 17],[F 0 28,F 28 33,F 33 34]⟩,⟨36044800,[T 0 18],[F 0 29,F 29 34,F 34 35]⟩,⟨39321600,[T 0 19],[F 0 30,F 30 35,F 35 36]⟩]
def p59 : Array SexticBands.Piece := #[⟨3276800,[],[F 4 16]⟩,⟨6553600,[T 0 2],[F 0 17,F 17 20,F 20 21]⟩,⟨9830400,[T 0 5],[F 0 19,F 19 23]⟩,⟨13107200,[T 0 8],[F 0 21,F 21 25,F 25 26]⟩,⟨16384000,[T 0 10],[F 0 23,F 23 27]⟩,⟨19660800,[T 0 12],[F 0 24,F 24 28,F 28 29]⟩,⟨22937600,[T 0 14],[F 0 25,F 25 29,F 29 30]⟩,⟨26214400,[T 0 15],[F 0 26,F 26 30,F 30 31]⟩,⟨29491200,[T 0 16],[F 0 27,F 27 32,F 32 33]⟩,⟨32768000,[T 0 18],[F 0 28,F 28 33,F 33 34]⟩,⟨36044800,[T 0 19],[F 0 29,F 29 34,F 34 35]⟩,⟨39321600,[T 0 20],[F 0 30,F 30 35,F 35 36]⟩]
def p60 : Array SexticBands.Piece := #[⟨3276800,[],[F 3 17]⟩,⟨6553600,[T 0 2],[F 0 18,F 18 20,F 20 21]⟩,⟨9830400,[T 0 6],[F 0 19,F 19 23]⟩,⟨13107200,[T 0 9],[F 0 21,F 21 25]⟩,⟨16384000,[T 0 11],[F 0 23,F 23 26,F 26 27]⟩,⟨19660800,[T 0 13],[F 0 24,F 24 28,F 28 29]⟩,⟨22937600,[T 0 14],[F 0 25,F 25 29,F 29 30]⟩,⟨26214400,[T 0 16],[F 0 27,F 27 30,F 30 31]⟩,⟨29491200,[T 0 17],[F 0 28,F 28 32]⟩,⟨32768000,[T 0 18],[F 0 29,F 29 33]⟩,⟨36044800,[T 0 20],[F 0 30,F 30 34]⟩,⟨39321600,[T 0 21],[F 0 30,F 30 34,F 34 35]⟩]
def p61 : Array SexticBands.Piece := #[⟨3276800,[],[F 2 17]⟩,⟨6553600,[T 0 3],[F 0 18,F 18 20,F 20 21]⟩,⟨9830400,[T 0 6],[F 0 20,F 20 23]⟩,⟨13107200,[T 0 9],[F 0 21,F 21 25]⟩,⟨16384000,[T 0 11],[F 0 23,F 23 26,F 26 27]⟩,⟨19660800,[T 0 13],[F 0 24,F 24 28]⟩,⟨22937600,[T 0 15],[F 0 25,F 25 29]⟩,⟨26214400,[T 0 17],[F 0 27,F 27 30,F 30 31]⟩,⟨29491200,[T 0 18],[F 0 28,F 28 31,F 31 32]⟩,⟨32768000,[T 0 19],[F 0 29,F 29 32,F 32 33]⟩,⟨36044800,[T 0 20],[F 0 30,F 30 33,F 33 34]⟩,⟨39321600,[T 0 22],[F 0 31,F 31 34,F 34 35]⟩]
def p62 : Array SexticBands.Piece := #[⟨3276800,[],[T 1 2,F 2 16]⟩,⟨6553600,[T 0 3],[F 0 17,F 17 20]⟩,⟨9830400,[T 0 7],[F 0 19,F 19 22,F 22 23]⟩,⟨13107200,[T 0 10],[F 0 21,F 21 24,F 24 25]⟩,⟨16384000,[T 0 12],[F 0 23,F 23 26]⟩,⟨19660800,[T 0 14],[F 0 24,T 24 27,F 27 28]⟩,⟨22937600,[T 0 16],[F 0 25,F 25 29]⟩,⟨26214400,[T 0 17],[F 0 27,F 27 30]⟩,⟨29491200,[T 0 19],[F 0 28,F 28 31]⟩,⟨32768000,[T 0 20],[F 0 29,F 29 32]⟩,⟨36044800,[T 0 21],[F 0 30,F 30 33]⟩,⟨39321600,[T 0 22],[F 0 31,F 31 34]⟩]
def p63 : Array SexticBands.Piece := #[⟨3276800,[],[T 1 5,F 5 16]⟩,⟨6553600,[T 0 4],[F 0 17,T 17 19,F 19 20]⟩,⟨9830400,[T 0 7],[F 0 19,F 19 22]⟩,⟨13107200,[T 0 10],[F 0 21,F 21 24]⟩,⟨16384000,[T 0 13],[F 0 22,T 22 25,F 25 26]⟩,⟨19660800,[T 0 15],[F 0 24,T 24 27]⟩,⟨22937600,[T 0 17],[F 0 25,T 25 28]⟩,⟨26214400,[T 0 18],[F 0 26,T 26 29,F 29 30]⟩,⟨29491200,[T 0 20],[F 0 28,T 28 30,F 30 31]⟩,⟨32768000,[T 0 21],[F 0 29,T 29 31,F 31 32]⟩,⟨36044800,[T 0 22],[F 0 30,T 30 32]⟩,⟨39321600,[T 0 23],[F 0 31,T 31 33]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowsG3 : ∀ j : Fin 16, GoodRow grid table 0 21 (48 + j.val)
  | ⟨0, _⟩ => checked_row grid table 0 21 48 ⟨1310720000,⟨-589360000,-501520000⟩,⟨-1211000000,-1170700000⟩,⟨24142400,64880200⟩,⟨41721600,85605800⟩,⟨18866400,55559000⟩,⟨0,0⟩⟩ rfl p48 (by decide +kernel)
  | ⟨1, _⟩ => checked_row grid table 0 21 49 ⟨1310720000,⟨-673900000,-589240000⟩,⟨-1170820000,-1124180000⟩,⟨21830400,61619600⟩,⟨42488800,86391200⟩,⟨17660000,53750200⟩,⟨0,0⟩⟩ rfl p49 (by decide +kernel)
  | ⟨2, _⟩ => checked_row grid table 0 21 50 ⟨1310720000,⟨-754780000,-673780000⟩,⟨-1124300000,-1071560000⟩,⟨19464800,58209200⟩,⟨43229600,87123400⟩,⟨16443200,51909200⟩,⟨0,0⟩⟩ rfl p50 (by decide +kernel)
  | ⟨3, _⟩ => checked_row grid table 0 21 51 ⟨1310720000,⟨-831560000,-754660000⟩,⟨-1071680000,-1013140000⟩,⟨17052800,54658800⟩,⟨43944000,87803800⟩,⟨15216800,50037400⟩,⟨0,0⟩⟩ rfl p51 (by decide +kernel)
  | ⟨4, _⟩ => checked_row grid table 0 21 52 ⟨1310720000,⟨-903840000,-831440000⟩,⟨-1013260000,-949220000⟩,⟨14600000,50976800⟩,⟨44632800,88431000⟩,⟨13980800,48134800⟩,⟨0,0⟩⟩ rfl p52 (by decide +kernel)
  | ⟨5, _⟩ => checked_row grid table 0 21 53 ⟨1310720000,⟨-971220000,-903720000⟩,⟨-949340000,-880160000⟩,⟨12111200,47173000⟩,⟨45294400,89003600⟩,⟨12736000,46202800⟩,⟨0,0⟩⟩ rfl p53 (by decide +kernel)
  | ⟨6, _⟩ => checked_row grid table 0 21 54 ⟨1310720000,⟨-1033360000,-971100000⟩,⟨-880280000,-806320000⟩,⟨9593600,43254400⟩,⟨45928800,89524400⟩,⟨11484800,44244200⟩,⟨0,0⟩⟩ rfl p54 (by decide +kernel)
  | ⟨7, _⟩ => checked_row grid table 0 21 55 ⟨1310720000,⟨-1089880000,-1033240000⟩,⟨-806440000,-728120000⟩,⟨7052800,39232200⟩,⟨46535200,89990600⟩,⟨10225600,42257600⟩,⟨0,0⟩⟩ rfl p55 (by decide +kernel)
  | ⟨8, _⟩ => checked_row grid table 0 21 56 ⟨1310720000,⟨-1140500000,-1089760000⟩,⟨-728240000,-645980000⟩,⟨4495200,35114800⟩,⟨47113600,90403600⟩,⟨8960800,40247200⟩,⟨0,0⟩⟩ rfl p56 (by decide +kernel)
  | ⟨9, _⟩ => checked_row grid table 0 21 57 ⟨1310720000,⟨-1184920000,-1140380000⟩,⟨-646100000,-560340000⟩,⟨1927200,30913400⟩,⟨47664000,90760600⟩,⟨7690400,38211600⟩,⟨0,0⟩⟩ rfl p57 (by decide +kernel)
  | ⟨10, _⟩ => checked_row grid table 0 21 58 ⟨1310720000,⟨-1222940000,-1184800000⟩,⟨-560460000,-471660000⟩,⟨-1129800,26637800⟩,⟨48185600,91064400⟩,⟨6415200,36152200⟩,⟨0,0⟩⟩ rfl p58 (by decide +kernel)
  | ⟨11, _⟩ => checked_row grid table 0 21 59 ⟨1310720000,⟨-1254340000,-1222820000⟩,⟨-471780000,-380420000⟩,⟨-5629400,22296400⟩,⟨48677600,91312200⟩,⟨5136000,34071800⟩,⟨0,0⟩⟩ rfl p59 (by decide +kernel)
  | ⟨12, _⟩ => checked_row grid table 0 21 60 ⟨1310720000,⟨-1278920000,-1254220000⟩,⟨-380540000,-287120000⟩,⟨-10116400,17903200⟩,⟨49140800,91505400⟩,⟨3854400,31970400⟩,⟨0,0⟩⟩ rfl p60 (by decide +kernel)
  | ⟨13, _⟩ => checked_row grid table 0 21 61 ⟨1310720000,⟨-1296580000,-1278800000⟩,⟨-287240000,-192260000⟩,⟨-14578200,13466600⟩,⟨49574400,91644000⟩,⟨2569600,29850800⟩,⟨0,0⟩⟩ rfl p61 (by decide +kernel)
  | ⟨14, _⟩ => checked_row grid table 0 21 62 ⟨1310720000,⟨-1307220000,-1296460000⟩,⟨-192380000,-96360000⟩,⟨-19006400,8996400⟩,⟨49977600,91726600⟩,⟨1284000,27713000⟩,⟨0,0⟩⟩ rfl p62 (by decide +kernel)
  | ⟨15, _⟩ => checked_row grid table 0 21 63 ⟨1310720000,⟨-1310720000,-1307100000⟩,⟨-96480000,60000⟩,⟨-23387000,4505200⟩,⟨50351200,91750400⟩,⟨-4200,25558400⟩,⟨0,0⟩⟩ rfl p63 (by decide +kernel)
  | ⟨_ + 16, h⟩ => absurd h (by omega)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
theorem boundsG3 : ∀ j : Fin 16, ∀ k : Fin 32, mass k (48 + j.val) ≤ table.lower (48 + j.val) (projectionRange grid (48 + j.val) (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def p64 : Array SexticBands.Piece := #[⟨3276800,[],[F 1 15,T 15 16]⟩,⟨6553600,[T 0 4],[F 0 16,T 16 19,T 19 20]⟩,⟨9830400,[T 0 8],[F 0 18,T 18 21,T 21 22]⟩,⟨13107200,[T 0 11],[F 0 20,T 20 23,T 23 24]⟩,⟨16384000,[T 0 13],[F 0 22,T 22 25]⟩,⟨19660800,[T 0 15],[F 0 24,T 24 26,T 26 27]⟩,⟨22937600,[T 0 17],[T 0 25,T 25 27,T 27 28]⟩,⟨26214400,[T 0 19],[T 0 26,T 26 29]⟩,⟨29491200,[T 0 20],[T 0 27,T 27 30]⟩,⟨32768000,[T 0 22],[T 0 28,T 28 31]⟩,⟨36044800,[T 0 23],[T 0 29,T 29 32]⟩,⟨39321600,[T 0 24],[T 0 30,T 30 32,T 32 33]⟩]
def p65 : Array SexticBands.Piece := #[⟨3276800,[T 0 3],[F 0 13,T 13 15,T 15 16]⟩,⟨6553600,[T 0 4],[F 0 15,T 15 18,T 18 19]⟩,⟨9830400,[T 0 8],[F 0 18,T 18 21]⟩,⟨13107200,[T 0 11],[T 0 20,T 20 23]⟩,⟨16384000,[T 0 13],[F 0 22,T 22 24,T 24 25]⟩,⟨19660800,[T 0 15,T 15 16],[T 0 23,T 23 26]⟩,⟨22937600,[T 0 17],[T 0 25,T 25 27]⟩,⟨26214400,[T 0 19],[T 0 26,T 26 28]⟩,⟨29491200,[T 0 20,T 20 21],[T 0 27,T 27 29]⟩,⟨32768000,[T 0 22],[T 0 28,T 28 30]⟩,⟨36044800,[T 0 23],[T 0 29,T 29 31]⟩,⟨39321600,[T 0 24],[T 0 30,T 30 32]⟩]
def p66 : Array SexticBands.Piece := #[⟨3276800,[T 0 4],[F 0 12,T 12 15,T 15 16]⟩,⟨6553600,[T 0 4],[T 0 14,T 14 18,T 18 19]⟩,⟨9830400,[T 0 8],[T 0 17,T 17 20,T 20 21]⟩,⟨13107200,[T 0 11],[T 0 20,T 20 22,T 22 23]⟩,⟨16384000,[T 0 13,T 13 14],[T 0 22,T 22 24]⟩,⟨19660800,[T 0 15,T 15 16],[T 0 23,T 23 25]⟩,⟨22937600,[T 0 17,T 17 18],[T 0 25,T 25 26]⟩,⟨26214400,[T 0 19],[T 0 26,T 26 27,T 27 28]⟩,⟨29491200,[T 0 20,T 20 21],[T 0 27,T 27 28]⟩,⟨32768000,[T 0 22],[T 0 28,T 28 29]⟩,⟨36044800,[T 0 23,T 23 24],[T 0 29,T 29 30]⟩,⟨39321600,[T 0 24,T 24 25],[T 0 30,T 30 31]⟩]
def p67 : Array SexticBands.Piece := #[⟨3276800,[T 0 5],[F 0 9,T 9 13,T 13 15,T 15 16]⟩,⟨6553600,[T 0 5],[T 0 14,T 14 17,T 17 18]⟩,⟨9830400,[T 0 8],[T 0 17,T 17 20]⟩,⟨13107200,[T 0 11],[T 0 20,T 20 22]⟩,⟨16384000,[T 0 13,T 13 14],[T 0 21,T 21 23]⟩,⟨19660800,[T 0 15,T 15 16],[T 0 23,T 23 25]⟩,⟨22937600,[T 0 17,T 17 18],[T 0 24,T 24 26]⟩,⟨26214400,[T 0 19,T 19 20],[T 0 26,T 26 27]⟩,⟨29491200,[T 0 20,T 20 21],[T 0 27,T 27 28]⟩,⟨32768000,[T 0 21,T 21 22],[T 0 28,T 28 29]⟩,⟨36044800,[T 0 23,T 23 24],[T 0 29]⟩,⟨39321600,[T 0 24,T 24 25],[T 0 30]⟩]
def p68 : Array SexticBands.Piece := #[⟨3276800,[T 0 6],[T 0 6,T 6 12,T 12 14,T 14 15]⟩,⟨6553600,[T 0 6],[T 0 14,T 14 17,T 17 18]⟩,⟨9830400,[T 0 8],[T 0 17,T 17 19,T 19 20]⟩,⟨13107200,[T 0 11],[T 0 20,T 20 21]⟩,⟨16384000,[T 0 13,T 13 14],[T 0 21,T 21 23]⟩,⟨19660800,[T 0 15,T 15 16],[T 0 23,T 23 24]⟩,⟨22937600,[T 0 17,T 17 18],[T 0 24,T 24 25]⟩,⟨26214400,[T 0 18,T 18 19,T 19 20],[T 0 25,T 25 26]⟩,⟨29491200,[T 0 20,T 20 21],[T 0 27]⟩,⟨32768000,[T 0 21,T 21 22,T 22 23],[T 0 28]⟩,⟨36044800,[T 0 22,T 22 24],[T 0 29]⟩,⟨39321600,[T 0 23,T 23 25],[T 0 29]⟩]
def p69 : Array SexticBands.Piece := #[⟨3276800,[T 0 6],[T 0 6,T 6 12,T 12 14,T 14 15]⟩,⟨6553600,[T 0 6],[T 0 14,T 14 17,T 17 18]⟩,⟨9830400,[T 0 7,T 7 8],[T 0 17,T 17 19]⟩,⟨13107200,[T 0 10,T 10 11],[T 0 19,T 19 21]⟩,⟨16384000,[T 0 13,T 13 14],[T 0 21,T 21 22]⟩,⟨19660800,[T 0 15,T 15 16],[T 0 23]⟩,⟨22937600,[T 0 17,T 17 18],[T 0 24]⟩,⟨26214400,[T 0 18,T 18 19,T 19 20],[T 0 25]⟩,⟨29491200,[T 0 19,T 19 21],[T 0 26]⟩,⟨32768000,[T 0 21,T 21 22,T 22 23],[T 0 27]⟩,⟨36044800,[T 0 22,T 22 24],[T 0 28]⟩,⟨39321600,[T 0 23,T 23 25],[T 0 29]⟩]
def p70 : Array SexticBands.Piece := #[⟨3276800,[T 0 7],[T 0 7,T 7 12,T 12 14,T 14 15]⟩,⟨6553600,[T 0 7],[T 0 14,T 14 16,T 16 17]⟩,⟨9830400,[T 0 7],[T 0 17,T 17 19]⟩,⟨13107200,[T 0 10,T 10 11],[T 0 19,T 19 20]⟩,⟨16384000,[T 0 12,T 12 13],[T 0 21]⟩,⟨19660800,[T 0 14,T 14 15,T 15 16],[T 0 22]⟩,⟨22937600,[T 0 16,T 16 17,T 17 18],[T 0 24]⟩,⟨26214400,[T 0 18,T 18 19,T 19 20],[T 0 25]⟩,⟨29491200,[T 0 19,T 19 21],[T 0 26]⟩,⟨32768000,[T 0 20,T 20 22,T 22 23],[T 0 27]⟩,⟨36044800,[T 0 21,T 21 23,T 23 24],[T 0 28]⟩,⟨39321600,[T 0 22,T 22 24,T 24 25],[T 0 28]⟩]
def p71 : Array SexticBands.Piece := #[⟨3276800,[T 0 7],[T 0 7,T 7 12,T 12 14]⟩,⟨6553600,[T 0 7],[T 0 14,T 14 16]⟩,⟨9830400,[T 0 7],[T 0 17,T 17 18]⟩,⟨13107200,[T 0 10],[T 0 19]⟩,⟨16384000,[T 0 12,T 12 13],[T 0 20,T 20 21]⟩,⟨19660800,[T 0 14,T 14 15,T 15 16],[T 0 22]⟩,⟨22937600,[T 0 16,T 16 17,T 17 18],[T 0 23]⟩,⟨26214400,[T 0 17,T 17 19],[T 0 24]⟩,⟨29491200,[T 0 18,T 18 20,T 20 21],[T 0 25]⟩,⟨32768000,[T 0 20,T 20 22],[T 0 26]⟩,⟨36044800,[T 0 21,T 21 23,T 23 24],[T 0 27]⟩,⟨39321600,[T 0 22,T 22 24,T 24 25],[T 0 28]⟩]
def p72 : Array SexticBands.Piece := #[⟨3276800,[T 0 8],[T 0 8,T 8 12,T 12 13,T 13 14]⟩,⟨6553600,[T 0 8],[T 0 14,T 14 16]⟩,⟨9830400,[T 0 8],[T 0 16,T 16 17]⟩,⟨13107200,[T 0 9,T 9 10],[T 0 18,T 18 19]⟩,⟨16384000,[T 0 12,T 12 13],[T 0 20]⟩,⟨19660800,[T 0 13,T 13 15],[T 0 21]⟩,⟨22937600,[T 0 15,T 15 17],[T 0 22]⟩,⟨26214400,[T 0 16,T 16 18,T 18 19],[T 0 23]⟩,⟨29491200,[T 0 18,T 18 20,T 20 21],[T 0 24]⟩,⟨32768000,[T 0 19,T 19 21,T 21 22],[T 0 25]⟩,⟨36044800,[T 0 20,T 20 22,T 22 23,T 23 24],[T 0 26]⟩,⟨39321600,[T 0 21,T 21 24,T 24 25],[T 0 27]⟩]
def p73 : Array SexticBands.Piece := #[⟨3276800,[T 0 8],[T 0 8,T 8 12,T 12 13]⟩,⟨6553600,[T 0 8],[T 0 14,T 14 15]⟩,⟨9830400,[T 0 8],[T 0 16,T 16 17]⟩,⟨13107200,[T 0 9,T 9 10],[T 0 18]⟩,⟨16384000,[T 0 11,T 11 12],[T 0 19]⟩,⟨19660800,[T 0 13,T 13 14,T 14 15],[T 0 21]⟩,⟨22937600,[T 0 14,T 14 16,T 16 17],[T 0 22]⟩,⟨26214400,[T 0 16,T 16 18,T 18 19],[T 0 23]⟩,⟨29491200,[T 0 17,T 17 19,T 19 20],[T 0 24]⟩,⟨32768000,[T 0 18,T 18 20,T 20 21,T 21 22],[T 0 24]⟩,⟨36044800,[T 0 19,T 19 22,T 22 23],[T 0 25]⟩,⟨39321600,[T 0 20,T 20 23,T 23 24],[T 0 26]⟩]
def p74 : Array SexticBands.Piece := #[⟨3276800,[T 0 8],[T 0 8,T 8 11,T 11 12,T 12 13]⟩,⟨6553600,[T 0 8],[T 0 13,T 13 14]⟩,⟨9830400,[T 0 8],[T 0 15,T 15 16]⟩,⟨13107200,[T 0 8,T 8 9],[T 0 17]⟩,⟨16384000,[T 0 10,T 10 11,T 11 12],[T 0 19]⟩,⟨19660800,[T 0 12,T 12 14],[T 0 20]⟩,⟨22937600,[T 0 14,T 14 16],[T 0 21]⟩,⟨26214400,[T 0 15,T 15 17,T 17 18],[T 0 22]⟩,⟨29491200,[T 0 16,T 16 18,T 18 19,T 19 20],[T 0 23]⟩,⟨32768000,[T 0 17,T 17 20,T 20 21],[T 0 23]⟩,⟨36044800,[T 0 18,T 18 21,T 21 22],[T 0 24]⟩,⟨39321600,[T 0 19,T 19 22],[T 0 25]⟩]
def p75 : Array SexticBands.Piece := #[⟨3276800,[T 0 8],[T 0 8,T 8 11,T 11 12]⟩,⟨6553600,[T 0 8],[T 0 13,T 13 14]⟩,⟨9830400,[T 0 8],[T 0 15]⟩,⟨13107200,[T 0 8],[T 0 16]⟩,⟨16384000,[T 0 10,T 10 11],[T 0 18]⟩,⟨19660800,[T 0 11,T 11 13],[T 0 19]⟩,⟨22937600,[T 0 13,T 13 15],[T 0 20]⟩,⟨26214400,[T 0 14,T 14 16,T 16 17],[T 0 21]⟩,⟨29491200,[T 0 15,T 15 17,T 17 18,T 18 19],[T 0 22]⟩,⟨32768000,[T 0 16,T 16 19,T 19 20],[T 0 22]⟩,⟨36044800,[T 0 17,T 17 20,T 20 21],[T 0 23]⟩,⟨39321600,[T 0 18,T 18 21],[T 0 24]⟩]
def p76 : Array SexticBands.Piece := #[⟨3276800,[T 0 8],[T 0 8,T 8 10,T 10 11]⟩,⟨6553600,[T 0 8],[T 0 12,T 12 13]⟩,⟨9830400,[T 0 8],[T 0 14]⟩,⟨13107200,[T 0 8],[T 0 16]⟩,⟨16384000,[T 0 9,T 9 10],[T 0 17]⟩,⟨19660800,[T 0 10,T 10 12],[T 0 18]⟩,⟨22937600,[T 0 12,T 12 14],[T 0 19]⟩,⟨26214400,[T 0 13,T 13 15,T 15 16],[T 0 20]⟩,⟨29491200,[T 0 14,T 14 16,T 16 17,T 17 18],[T 0 20]⟩,⟨32768000,[T 0 15,T 15 17,T 17 18,T 18 19],[T 0 21]⟩,⟨36044800,[T 0 16,T 16 18,T 18 19],[T 0 22]⟩,⟨39321600,[T 0 17,T 17 20],[T 0 22]⟩]
def p77 : Array SexticBands.Piece := #[⟨3276800,[T 0 8],[T 0 8,T 8 10,T 10 11]⟩,⟨6553600,[T 0 8],[T 0 12]⟩,⟨9830400,[T 0 8],[T 0 13]⟩,⟨13107200,[T 0 8],[T 0 15]⟩,⟨16384000,[T 0 8,T 8 9],[T 0 16]⟩,⟨19660800,[T 0 9,T 9 11],[T 0 17]⟩,⟨22937600,[T 0 11,T 11 12,T 12 13],[T 0 18]⟩,⟨26214400,[T 0 12,T 12 14,T 14 15],[T 0 18]⟩,⟨29491200,[T 0 13,T 13 15,T 15 16],[T 0 19]⟩,⟨32768000,[T 0 14,T 14 16,T 16 17],[T 0 20]⟩,⟨36044800,[T 0 14,T 14 17,T 17 18],[T 0 20]⟩,⟨39321600,[T 0 15,T 15 18],[T 0 21]⟩]
def p78 : Array SexticBands.Piece := #[⟨3276800,[T 0 7],[T 0 7,T 7 9,T 9 10]⟩,⟨6553600,[T 0 7],[T 0 11]⟩,⟨9830400,[T 0 7],[T 0 12]⟩,⟨13107200,[T 0 7],[T 0 14]⟩,⟨16384000,[T 0 7,T 7 8],[T 0 15]⟩,⟨19660800,[T 0 8,T 8 9,T 9 10],[T 0 15]⟩,⟨22937600,[T 0 10,T 10 11,T 11 12],[T 0 16]⟩,⟨26214400,[T 0 11,T 11 12,T 12 13],[T 0 17]⟩,⟨29491200,[T 0 11,T 11 13,T 13 14,T 14 15],[T 0 18]⟩,⟨32768000,[T 0 12,T 12 14,T 14 15,T 15 16],[T 0 18]⟩,⟨36044800,[T 0 13,T 13 15,T 15 16],[T 0 19]⟩,⟨39321600,[T 0 14,T 14 16,T 16 17],[T 0 19]⟩]
def p79 : Array SexticBands.Piece := #[⟨3276800,[T 0 7],[T 0 7,T 7 9]⟩,⟨6553600,[T 0 7],[T 0 10]⟩,⟨9830400,[T 0 7],[T 0 11]⟩,⟨13107200,[T 0 7],[T 0 12]⟩,⟨16384000,[T 0 7],[T 0 13]⟩,⟨19660800,[T 0 7,T 7 8],[T 0 14]⟩,⟨22937600,[T 0 8,T 8 9,T 9 10],[T 0 15]⟩,⟨26214400,[T 0 9,T 9 10,T 10 11],[T 0 15]⟩,⟨29491200,[T 0 10,T 10 12,T 12 13],[T 0 16]⟩,⟨32768000,[T 0 11,T 11 13,T 13 14],[T 0 16]⟩,⟨36044800,[T 0 11,T 11 13,T 13 14,T 14 15],[T 0 17]⟩,⟨39321600,[T 0 12,T 12 14,T 14 15],[T 0 17]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowsG4 : ∀ j : Fin 16, GoodRow grid table 0 21 (64 + j.val)
  | ⟨0, _⟩ => checked_row grid table 0 21 64 ⟨1310720000,⟨-1310720000,-1307100000⟩,⟨-60000,96480000⟩,⟨-27713000,4200⟩,⟨50694400,91750400⟩,⟨-2255400,23387000⟩,⟨0,0⟩⟩ rfl p64 (by decide +kernel)
  | ⟨1, _⟩ => checked_row grid table 0 21 65 ⟨1310720000,⟨-1307220000,-1296460000⟩,⟨96360000,192380000⟩,⟨-31970400,-2569600⟩,⟨51007200,91750400⟩,⟨-4505200,21203000⟩,⟨0,0⟩⟩ rfl p65 (by decide +kernel)
  | ⟨2, _⟩ => checked_row grid table 0 21 66 ⟨1310720000,⟨-1296580000,-1278800000⟩,⟨192260000,287240000⟩,⟨-36152200,-5136000⟩,⟨51289600,91750400⟩,⟨-6753600,19006400⟩,⟨0,0⟩⟩ rfl p66 (by decide +kernel)
  | ⟨3, _⟩ => checked_row grid table 0 21 67 ⟨1310720000,⟨-1278920000,-1254220000⟩,⟨287120000,380540000⟩,⟨-40247200,-7690400⟩,⟨51540000,91750400⟩,⟨-8996400,16797200⟩,⟨0,0⟩⟩ rfl p67 (by decide +kernel)
  | ⟨4, _⟩ => checked_row grid table 0 21 68 ⟨1310720000,⟨-1254340000,-1222820000⟩,⟨380420000,471780000⟩,⟨-44244200,-10225600⟩,⟨51760000,91750400⟩,⟨-11235000,14578200⟩,⟨0,0⟩⟩ rfl p68 (by decide +kernel)
  | ⟨5, _⟩ => checked_row grid table 0 21 69 ⟨1310720000,⟨-1222940000,-1184800000⟩,⟨471660000,560460000⟩,⟨-48134800,-12736000⟩,⟨51858400,91750400⟩,⟨-13466600,12350800⟩,⟨0,0⟩⟩ rfl p69 (by decide +kernel)
  | ⟨6, _⟩ => checked_row grid table 0 21 70 ⟨1310720000,⟨-1184920000,-1140380000⟩,⟨560340000,646100000⟩,⟨-51909200,-15216800⟩,⟨51654400,91750400⟩,⟨-15689800,10116400⟩,⟨0,0⟩⟩ rfl p70 (by decide +kernel)
  | ⟨7, _⟩ => checked_row grid table 0 21 71 ⟨1310720000,⟨-1140500000,-1089760000⟩,⟨645980000,728240000⟩,⟨-55559000,-17660000⟩,⟨51418400,91750400⟩,⟨-17903200,7875000⟩,⟨0,0⟩⟩ rfl p71 (by decide +kernel)
  | ⟨8, _⟩ => checked_row grid table 0 21 72 ⟨1310720000,⟨-1089880000,-1033240000⟩,⟨728120000,806440000⟩,⟨-59075800,-20060800⟩,⟨51152000,91750400⟩,⟨-20106800,5629400⟩,⟨0,0⟩⟩ rfl p72 (by decide +kernel)
  | ⟨9, _⟩ => checked_row grid table 0 21 73 ⟨1310720000,⟨-1033360000,-971100000⟩,⟨806320000,880280000⟩,⟨-62448400,-22413600⟩,⟨50854400,91750400⟩,⟨-22296400,3381000⟩,⟨0,0⟩⟩ rfl p73 (by decide +kernel)
  | ⟨10, _⟩ => checked_row grid table 0 21 74 ⟨1310720000,⟨-971220000,-903720000⟩,⟨880160000,949340000⟩,⟨-65672600,-24712000⟩,⟨50527200,91750400⟩,⟨-24474800,1129800⟩,⟨0,0⟩⟩ rfl p74 (by decide +kernel)
  | ⟨11, _⟩ => checked_row grid table 0 21 75 ⟨1310720000,⟨-903840000,-831440000⟩,⟨949220000,1013260000⟩,⟨-68737200,-26951200⟩,⟨50168800,91747600⟩,⟨-26637800,-640800⟩,⟨0,0⟩⟩ rfl p75 (by decide +kernel)
  | ⟨12, _⟩ => checked_row grid table 0 21 76 ⟨1310720000,⟨-831560000,-754660000⟩,⟨1013140000,1071680000⟩,⟨-71636600,-29124800⟩,⟨49780000,91691600⟩,⟨-28784000,-1927200⟩,⟨0,0⟩⟩ rfl p76 (by decide +kernel)
  | ⟨13, _⟩ => checked_row grid table 0 21 77 ⟨1310720000,⟨-754780000,-673780000⟩,⟨1071560000,1124300000⟩,⟨-74363800,-31228800⟩,⟨49361600,91581000⟩,⟨-30913400,-3212000⟩,⟨0,0⟩⟩ rfl p77 (by decide +kernel)
  | ⟨14, _⟩ => checked_row grid table 0 21 78 ⟨1310720000,⟨-673900000,-589240000⟩,⟨1124180000,1170820000⟩,⟨-76910400,-33257600⟩,⟨48912800,91415800⟩,⟨-33024600,-4495200⟩,⟨0,0⟩⟩ rfl p78 (by decide +kernel)
  | ⟨15, _⟩ => checked_row grid table 0 21 79 ⟨1310720000,⟨-589360000,-501520000⟩,⟨1170700000,1211000000⟩,⟨-79273600,-35206400⟩,⟨48435200,91194600⟩,⟨-35114800,-5776000⟩,⟨0,0⟩⟩ rfl p79 (by decide +kernel)
  | ⟨_ + 16, h⟩ => absurd h (by omega)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
theorem boundsG4 : ∀ j : Fin 16, ∀ k : Fin 32, mass k (64 + j.val) ≤ table.lower (64 + j.val) (projectionRange grid (64 + j.val) (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def p80 : Array SexticBands.Piece := #[⟨3276800,[T 0 6],[T 0 6,T 6 8]⟩,⟨6553600,[T 0 6],[T 0 9]⟩,⟨9830400,[T 0 6],[T 0 10]⟩,⟨13107200,[T 0 6],[T 0 11]⟩,⟨16384000,[T 0 6],[T 0 12]⟩,⟨19660800,[T 0 6],[T 0 12]⟩,⟨22937600,[T 0 7,T 7 8],[T 0 13]⟩,⟨26214400,[T 0 8,T 8 9],[T 0 14]⟩,⟨29491200,[T 0 8,T 8 9,T 9 10],[T 0 14]⟩,⟨32768000,[T 0 9,T 9 10,T 10 11,T 11 12],[T 0 14]⟩,⟨36044800,[T 0 10,T 10 11,T 11 12,T 12 13],[T 0 15]⟩,⟨39321600,[T 0 10,T 10 12,T 12 13],[T 0 15]⟩]
def p81 : Array SexticBands.Piece := #[⟨3276800,[T 0 6],[T 0 6,T 6 7]⟩,⟨6553600,[T 0 6],[T 0 8]⟩,⟨9830400,[T 0 6],[T 0 9]⟩,⟨13107200,[T 0 6],[T 0 9]⟩,⟨16384000,[T 0 6],[T 0 10]⟩,⟨19660800,[T 0 6],[T 0 11]⟩,⟨22937600,[T 0 6],[T 0 11]⟩,⟨26214400,[T 0 6,T 6 7],[T 0 12]⟩,⟨29491200,[T 0 6,T 6 7,T 7 8],[T 0 12]⟩,⟨32768000,[T 0 7,T 7 8,T 8 9],[T 0 12]⟩,⟨36044800,[T 0 8,T 8 9],[T 0 13]⟩,⟨39321600,[T 0 8,T 8 9,T 9 10],[T 0 13]⟩]
def p82 : Array SexticBands.Piece := #[⟨3276800,[T 0 5],[T 0 5,T 5 6]⟩,⟨6553600,[T 0 5],[T 0 6]⟩,⟨9830400,[T 0 5],[T 0 7]⟩,⟨13107200,[T 0 5],[T 0 8]⟩,⟨16384000,[T 0 5],[T 0 8]⟩,⟨19660800,[T 0 5],[T 0 9]⟩,⟨22937600,[T 0 5],[T 0 9]⟩,⟨26214400,[T 0 5],[T 0 9]⟩,⟨29491200,[T 0 5],[T 0 10]⟩,⟨32768000,[T 0 5],[T 0 10]⟩,⟨36044800,[T 0 5,T 5 6],[T 0 10]⟩,⟨39321600,[T 0 6,T 6 7],[T 0 10,F 21 22]⟩]
def p83 : Array SexticBands.Piece := #[⟨3276800,[T 0 4],[T 0 4]⟩,⟨6553600,[T 0 4],[T 0 5]⟩,⟨9830400,[T 0 4],[T 0 5]⟩,⟨13107200,[T 0 4],[T 0 5]⟩,⟨16384000,[T 0 4],[T 0 6]⟩,⟨19660800,[T 0 4],[T 0 6]⟩,⟨22937600,[T 0 4],[T 0 6]⟩,⟨26214400,[T 0 4],[T 0 6]⟩,⟨29491200,[T 0 4],[T 0 7]⟩,⟨32768000,[T 0 4],[T 0 7]⟩,⟨36044800,[T 0 4],[T 0 7]⟩,⟨39321600,[T 0 4],[T 0 7,F 17 18,F 18 19,F 19 20,F 20 21,F 21 22,F 22 23,F 23 24,F 24 25]⟩]
def p84 : Array SexticBands.Piece := #[⟨3276800,[T 0 2],[T 0 2]⟩,⟨6553600,[T 0 2],[T 0 2]⟩,⟨9830400,[T 0 2],[T 0 2]⟩,⟨13107200,[T 0 2],[T 0 2]⟩,⟨16384000,[T 0 2],[T 0 2]⟩,⟨19660800,[T 0 2],[T 0 2]⟩,⟨22937600,[T 0 2],[T 0 2]⟩,⟨26214400,[T 0 2],[T 0 3]⟩,⟨29491200,[T 0 2],[T 0 3]⟩,⟨32768000,[T 0 2],[T 0 3]⟩,⟨36044800,[T 0 2],[T 0 3,F 16 17,F 17 18,F 18 19,F 19 20,F 20 21,F 21 22,F 22 23,F 23 24]⟩,⟨39321600,[T 0 2],[T 0 3,F 14 15,F 15 16,F 16 17,F 17 18,F 18 19,F 19 20,F 20 21,F 21 22,F 22 23,F 23 24,F 24 25,F 25 26,F 26 27]⟩]
def p85 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[],[]⟩,⟨32768000,[],[F 14 15,F 15 16,F 16 17,F 17 18,F 18 19,F 19 20,F 20 21,F 21 22]⟩,⟨36044800,[],[F 12 13,F 13 14,F 14 15,F 15 16,F 16 17,F 17 18,F 18 19,F 19 20,F 20 21,F 21 22,F 22 23,F 23 24,F 24 25]⟩,⟨39321600,[],[F 11 12,F 12 13,F 13 14,F 14 16,F 16 18,F 18 20,F 20 22,F 22 24,F 24 25,F 25 26,F 26 27,F 27 28]⟩]
def p86 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[],[]⟩,⟨32768000,[],[F 12 13,F 13 14,F 14 15,F 15 16,F 16 17,F 17 18,F 18 19,F 19 20,F 20 21,F 21 22,F 22 23]⟩,⟨36044800,[],[F 10 11,F 11 12,F 12 13,F 13 14,F 14 16,F 16 18,F 18 20,F 20 22,F 22 23,F 23 24,F 24 25,F 25 26]⟩,⟨39321600,[],[F 9 10,F 10 11,F 11 12,F 12 14,F 14 16,F 16 18,F 18 20,F 20 22,F 22 24,F 24 25,F 25 26,F 26 27,F 27 28]⟩]
def p87 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[],[F 12 13,F 13 14,F 14 15,F 15 16,F 16 17,F 17 18,F 18 19]⟩,⟨32768000,[],[F 8 9,F 9 10,F 10 11,F 11 12,F 12 13,F 13 14,F 14 15,F 15 16,F 16 17,F 17 18,F 18 19,F 19 20,F 20 21,F 21 22,F 22 23]⟩,⟨36044800,[],[F 1 2,F 2 3,F 3 4,F 4 5,F 5 6,F 6 7,F 7 8,F 8 9,F 9 10,F 10 12,F 12 14,F 14 16,F 16 18,F 18 20,F 20 22,F 22 23,F 23 24,F 24 25,F 25 26]⟩,⟨39321600,[],[F 0 2,F 2 4,F 4 5,F 5 6,F 6 7,F 7 9,F 9 11,F 11 13,F 13 16,F 16 19,F 19 21,F 21 23,F 23 25,F 25 26,F 26 27,F 27 28]⟩]
def p88 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[],[F 0 2,F 2 4,F 4 5,F 5 6,F 6 7,F 7 8,F 8 9,F 9 10,F 10 11,F 11 12,F 12 13,F 13 14,F 14 15,F 15 16,F 16 17,F 17 18,F 18 19,F 19 20]⟩,⟨32768000,[],[F 0 4,F 4 6,F 6 8,F 8 10,F 10 12,F 12 14,F 14 16,F 16 18,F 18 20,F 20 21,F 21 22,F 22 23]⟩,⟨36044800,[⟨⟨0,1⟩,false,32768000⟩],[F 0 5,F 5 8,F 8 11,F 11 14,F 14 17,F 17 19,F 19 21,F 21 23,F 23 24,F 24 25,F 25 26]⟩,⟨39321600,[⟨⟨0,1⟩,false,36044800⟩],[F 0 6,F 6 10,F 10 13,F 13 16,F 16 19,F 19 22,F 22 24,F 24 26,F 26 27,F 27 28]⟩]
def p89 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[F 2 3,F 3 4]⟩,⟨26214400,[],[F 0 3,F 3 5,F 5 7,F 7 9,F 9 10,F 10 11,F 11 12,F 12 13,F 13 14,F 14 15,F 15 16,F 16 17]⟩,⟨29491200,[⟨⟨0,1⟩,false,26214400⟩],[F 0 5,F 5 8,F 8 10,F 10 12,F 12 14,F 14 16,F 16 17,F 17 18,F 18 19,F 19 20,F 20 21]⟩,⟨32768000,[⟨⟨0,2⟩,false,29491200⟩],[F 0 7,F 7 11,F 11 14,F 14 17,F 17 19,F 19 21,F 21 22,F 22 23,F 23 24]⟩,⟨36044800,[⟨⟨0,2⟩,false,32768000⟩],[F 0 8,F 8 12,F 12 16,F 16 19,F 19 21,F 21 23,F 23 24,F 24 25,F 25 26]⟩,⟨39321600,[⟨⟨0,3⟩,false,36044800⟩],[F 0 9,F 9 14,F 14 18,F 18 21,F 21 23,F 23 25,F 25 26,F 26 27,F 27 28]⟩]
def p90 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[F 0 3,F 3 6,F 6 8,F 8 9,F 9 10,F 10 11,F 11 12,F 12 13]⟩,⟨26214400,[⟨⟨0,1⟩,false,22937600⟩],[F 0 6,F 6 9,F 9 11,F 11 13,F 13 15,F 15 16,F 16 17,F 17 18]⟩,⟨29491200,[⟨⟨0,2⟩,false,26214400⟩],[F 0 8,F 8 12,F 12 15,F 15 17,F 17 19,F 19 20,F 20 21,F 21 22]⟩,⟨32768000,[⟨⟨0,3⟩,false,29491200⟩],[F 0 9,F 9 14,F 14 17,F 17 19,F 19 21,F 21 22,F 22 23,F 23 24]⟩,⟨36044800,[⟨⟨0,4⟩,false,32768000⟩],[F 0 10,F 10 15,F 15 19,F 19 22,F 22 24,F 24 25,F 25 26]⟩,⟨39321600,[T 0 4],[F 0 12,F 12 17,F 17 21,F 21 24,F 24 26,F 26 27,F 27 28]⟩]
def p91 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[F 0 2,F 2 4,F 4 5,F 5 6,F 6 7,F 7 8]⟩,⟨22937600,[⟨⟨0,1⟩,false,19660800⟩],[F 0 5,F 5 8,F 8 10,F 10 12,F 12 13,F 13 14,F 14 15]⟩,⟨26214400,[T 0 2],[F 0 8,F 8 12,F 12 14,F 14 16,F 16 17,F 17 18,F 18 19]⟩,⟨29491200,[T 0 3],[F 0 10,F 10 14,F 14 17,F 17 19,F 19 20,F 20 21,F 21 22]⟩,⟨32768000,[T 0 4],[F 0 11,F 11 16,F 16 19,F 19 21,F 21 23,F 23 24]⟩,⟨36044800,[T 0 5],[F 0 12,F 12 17,F 17 21,F 21 23,F 23 25,F 25 26]⟩,⟨39321600,[T 0 5],[F 0 14,F 14 20,F 20 23,F 23 25,F 25 27,F 27 28]⟩]
def p92 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[⟨⟨0,1⟩,false,16384000⟩],[F 0 4,F 4 7,F 7 9,F 9 10,F 10 11]⟩,⟨22937600,[⟨⟨0,2⟩,false,19660800⟩],[F 0 7,F 7 11,F 11 13,F 13 14,F 14 15,F 15 16]⟩,⟨26214400,[T 0 3],[F 0 9,F 9 13,F 13 16,F 16 18,F 18 19,F 19 20]⟩,⟨29491200,[T 0 4],[F 0 11,F 11 16,F 16 19,F 19 21,F 21 22]⟩,⟨32768000,[T 0 5],[F 0 13,F 13 18,F 18 21,F 21 23,F 23 24,F 24 25]⟩,⟨36044800,[T 0 6],[F 0 14,F 14 19,F 19 22,F 22 24,F 24 25,F 25 26,F 26 27]⟩,⟨39321600,[T 0 7],[F 0 15,F 15 21,F 21 24,F 24 26,F 26 27,F 27 28]⟩]
def p93 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[F 2 3,F 3 4,F 4 5]⟩,⟨19660800,[⟨⟨0,1⟩,false,16384000⟩],[F 0 6,F 6 9,F 9 11,F 11 12,F 12 13]⟩,⟨22937600,[⟨⟨0,3⟩,false,19660800⟩],[F 0 9,F 9 13,F 13 15,F 15 16,F 16 17]⟩,⟨26214400,[T 0 4],[F 0 11,F 11 15,F 15 17,F 17 19,F 19 20]⟩,⟨29491200,[T 0 5],[F 0 13,F 13 17,F 17 20,F 20 21,F 21 22,F 22 23]⟩,⟨32768000,[T 0 6],[F 0 14,F 14 19,F 19 22,F 22 23,F 23 24,F 24 25]⟩,⟨36044800,[T 0 7],[F 0 15,F 15 21,F 21 24,F 24 25,F 25 26,F 26 27]⟩,⟨39321600,[T 0 8],[F 0 17,F 17 22,F 22 25,F 25 27,F 27 28]⟩]
def p94 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[F 0 2,F 2 4,F 4 6,F 6 7,F 7 8]⟩,⟨19660800,[⟨⟨0,2⟩,false,16384000⟩],[F 0 7,F 7 10,F 10 12,F 12 13,F 13 14]⟩,⟨22937600,[⟨⟨0,4⟩,false,19660800⟩],[F 0 10,F 10 14,F 14 16,F 16 17,F 17 18]⟩,⟨26214400,[T 0 5],[F 0 12,F 12 16,F 16 18,F 18 19,F 19 20,F 20 21]⟩,⟨29491200,[T 0 6],[F 0 14,F 14 19,F 19 21,F 21 22,F 22 23]⟩,⟨32768000,[T 0 7],[F 0 15,F 15 20,F 20 23,F 23 24,F 24 25]⟩,⟨36044800,[T 0 8],[F 0 17,F 17 22,F 22 25,F 25 26,F 26 27]⟩,⟨39321600,[T 0 9],[F 0 18,F 18 23,F 23 26,F 26 27,F 27 28]⟩]
def p95 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[F 0 4,F 4 7,F 7 8,F 8 9]⟩,⟨19660800,[⟨⟨0,3⟩,false,16384000⟩],[F 0 8,F 8 11,F 11 13,F 13 14,F 14 15]⟩,⟨22937600,[T 0 4],[F 0 11,F 11 15,F 15 17,F 17 18]⟩,⟨26214400,[T 0 6],[F 0 13,F 13 17,F 17 19,F 19 20,F 20 21]⟩,⟨29491200,[T 0 7],[F 0 15,F 15 19,F 19 21,F 21 22,F 22 23]⟩,⟨32768000,[T 0 8],[F 0 16,F 16 21,F 21 23,F 23 24,F 24 25]⟩,⟨36044800,[T 0 9],[F 0 18,F 18 23,F 23 25,F 25 26,F 26 27]⟩,⟨39321600,[T 0 10],[F 0 19,F 19 24,F 24 26,F 26 27,F 27 28]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowsG5 : ∀ j : Fin 16, GoodRow grid table 0 21 (80 + j.val)
  | ⟨0, _⟩ => checked_row grid table 0 21 80 ⟨1310720000,⟨-501640000,-411080000⟩,⟨1210880000,1244620000⟩,⟨-81445000,-37069600⟩,⟨47928000,90918800⟩,⟨-37184000,-7052800⟩,⟨0,0⟩⟩ rfl p80 (by decide +kernel)
  | ⟨1, _⟩ => checked_row grid table 0 21 81 ⟨1310720000,⟨-411200000,-318400000⟩,⟨1244500000,1271480000⟩,⟨-83420400,-38844000⟩,⟨47392000,90588400⟩,⟨-39232200,-8325600⟩,⟨0,0⟩⟩ rfl p81 (by decide +kernel)
  | ⟨2, _⟩ => checked_row grid table 0 21 82 ⟨1310720000,⟨-318520000,-224020000⟩,⟨1271360000,1291480000⟩,⟨-85194200,-40525600⟩,⟨46828000,90203400⟩,⟨-41255200,-9593600⟩,⟨0,0⟩⟩ rfl p82 (by decide +kernel)
  | ⟨3, _⟩ => checked_row grid table 0 21 83 ⟨1310720000,⟨-224140000,-128400000⟩,⟨1291360000,1304460000⟩,⟨-86763600,-42108800⟩,⟨46235200,89765200⟩,⟨-43254400,-10856000⟩,⟨0,0⟩⟩ rfl p83 (by decide +kernel)
  | ⟨4, _⟩ => checked_row grid table 0 21 84 ⟨1310720000,⟨-128520000,-32100000⟩,⟨1304340000,1310380000⟩,⟨-88123000,-43590400⟩,⟨45615200,89271000⟩,⟨-45227000,-12111200⟩,⟨0,0⟩⟩ rfl p84 (by decide +kernel)
  | ⟨5, _⟩ => checked_row grid table 0 21 85 ⟨1310720000,⟨-32220000,64360000⟩,⟨1309080000,1310720000⟩,⟨-89271000,-44967200⟩,⟨44967200,88723600⟩,⟨-47173000,-13359200⟩,⟨0,0⟩⟩ rfl p85 (by decide +kernel)
  | ⟨6, _⟩ => checked_row grid table 0 21 86 ⟨1310720000,⟨64240000,160500000⟩,⟨1300800000,1309200000⟩,⟨-90203400,-46235200⟩,⟨44292000,88123000⟩,⟨-49089600,-14600000⟩,⟨0,0⟩⟩ rfl p86 (by decide +kernel)
  | ⟨7, _⟩ => checked_row grid table 0 21 87 ⟨1310720000,⟨160380000,255760000⟩,⟨1285460000,1300920000⟩,⟨-90918800,-47392000⟩,⟨43590400,87469200⟩,⟨-50976800,-15831200⟩,⟨0,0⟩⟩ rfl p87 (by decide +kernel)
  | ⟨8, _⟩ => checked_row grid table 0 21 88 ⟨1310720000,⟨255640000,349640000⟩,⟨1263180000,1285580000⟩,⟨-91415800,-48435200⟩,⟨42862400,86763600⟩,⟨-52834600,-17052800⟩,⟨0,0⟩⟩ rfl p88 (by decide +kernel)
  | ⟨9, _⟩ => checked_row grid table 0 21 89 ⟨1310720000,⟨349520000,441620000⟩,⟨1234040000,1263300000⟩,⟨-91691600,-49361600⟩,⟨42108800,86004800⟩,⟨-54658800,-18264000⟩,⟨0,0⟩⟩ rfl p89 (by decide +kernel)
  | ⟨10, _⟩ => checked_row grid table 0 21 90 ⟨1310720000,⟨441500000,531200000⟩,⟨1198200000,1234160000⟩,⟨-91750400,-50168800⟩,⟨41329600,85194200⟩,⟨-56450800,-19464800⟩,⟨0,0⟩⟩ rfl p90 (by decide +kernel)
  | ⟨11, _⟩ => checked_row grid table 0 21 91 ⟨1310720000,⟨531080000,617920000⟩,⟨1155880000,1198320000⟩,⟨-91750400,-50854400⟩,⟨40525600,84333200⟩,⟨-58209200,-20653600⟩,⟨0,0⟩⟩ rfl p91 (by decide +kernel)
  | ⟨12, _⟩ => checked_row grid table 0 21 92 ⟨1310720000,⟨617800000,701280000⟩,⟨1107300000,1156000000⟩,⟨-91750400,-51418400⟩,⟨39696800,83420400⟩,⟨-59932600,-21830400⟩,⟨0,0⟩⟩ rfl p92 (by decide +kernel)
  | ⟨13, _⟩ => checked_row grid table 0 21 93 ⟨1310720000,⟨701160000,780840000⟩,⟨1052720000,1107420000⟩,⟨-91750400,-51760000⟩,⟨38844000,82457200⟩,⟨-61619600,-22993600⟩,⟨0,0⟩⟩ rfl p93 (by decide +kernel)
  | ⟨14, _⟩ => checked_row grid table 0 21 94 ⟨1310720000,⟨780720000,856180000⟩,⟨992420000,1052840000⟩,⟨-91750400,-51289600⟩,⟨37968800,81445000⟩,⟨-63268800,-24142400⟩,⟨0,0⟩⟩ rfl p94 (by decide +kernel)
  | ⟨15, _⟩ => checked_row grid table 0 21 95 ⟨1310720000,⟨856060000,926860000⟩,⟨926740000,992540000⟩,⟨-91750400,-50694400⟩,⟨37069600,80383800⟩,⟨-64880200,-25277600⟩,⟨0,0⟩⟩ rfl p95 (by decide +kernel)
  | ⟨_ + 16, h⟩ => absurd h (by omega)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
theorem boundsG5 : ∀ j : Fin 16, ∀ k : Fin 32, mass k (80 + j.val) ≤ table.lower (80 + j.val) (projectionRange grid (80 + j.val) (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def p96 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[⟨⟨0,1⟩,false,13107200⟩],[F 0 5,F 5 8,F 8 9,F 9 10]⟩,⟨19660800,[T 0 3],[F 0 9,F 9 12,F 12 14,F 14 15]⟩,⟨22937600,[T 0 5],[F 0 12,F 12 16,F 16 17,F 17 18]⟩,⟨26214400,[T 0 7],[F 0 14,F 14 18,F 18 20,F 20 21]⟩,⟨29491200,[T 0 8],[F 0 16,F 16 20,F 20 22,F 22 23]⟩,⟨32768000,[T 0 9],[F 0 17,F 17 22,F 22 24,F 24 25]⟩,⟨36044800,[T 0 10],[F 0 19,F 19 24,F 24 26,F 26 27]⟩,⟨39321600,[T 0 11],[F 0 20,F 20 25,F 25 27,F 27 28]⟩]
def p97 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[⟨⟨0,2⟩,false,13107200⟩],[F 0 6,F 6 9,F 9 10,F 10 11]⟩,⟨19660800,[T 0 4],[F 0 10,F 10 13,F 13 15]⟩,⟨22937600,[T 0 6],[F 0 13,F 13 16,F 16 18,F 18 19]⟩,⟨26214400,[T 0 7],[F 0 15,F 15 19,F 19 20,F 20 21]⟩,⟨29491200,[T 0 9],[F 0 16,F 16 20,F 20 22,F 22 23]⟩,⟨32768000,[T 0 10],[F 0 18,F 18 22,F 22 24,F 24 25]⟩,⟨36044800,[T 0 11],[F 0 19,F 19 24,F 24 26,F 26 27]⟩,⟨39321600,[T 0 12],[F 0 21,F 21 25,F 25 27,F 27 28]⟩]
def p98 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[T 0 2],[F 0 7,F 7 10,F 10 11,F 11 12]⟩,⟨19660800,[T 0 4],[F 0 11,F 11 14,F 14 15,F 15 16]⟩,⟨22937600,[T 0 6],[F 0 13,F 13 17,F 17 18,F 18 19]⟩,⟨26214400,[T 0 8],[F 0 15,F 15 19,F 19 20,F 20 21]⟩,⟨29491200,[T 0 10],[F 0 17,F 17 21,F 21 22,F 22 23]⟩,⟨32768000,[T 0 11],[F 0 19,F 19 23,F 23 24,F 24 25]⟩,⟨36044800,[T 0 12],[F 0 20,F 20 24,F 24 26]⟩,⟨39321600,[T 0 13],[F 0 21,F 21 26,F 26 27,F 27 28]⟩]
def p99 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[⟨⟨0,3⟩,false,13107200⟩],[F 0 8,F 8 11,F 11 12]⟩,⟨19660800,[T 0 5],[F 0 11,F 11 14,F 14 15,F 15 16]⟩,⟨22937600,[T 0 7],[F 0 14,F 14 17,F 17 18,F 18 19]⟩,⟨26214400,[T 0 9],[F 0 16,F 16 20,F 20 21]⟩,⟨29491200,[T 0 10],[F 0 18,F 18 22,F 22 23]⟩,⟨32768000,[T 0 12],[F 0 19,F 19 23,F 23 24,F 24 25]⟩,⟨36044800,[T 0 13],[F 0 21,F 21 25,F 25 26]⟩,⟨39321600,[T 0 14],[F 0 22,F 22 26,F 26 27,F 27 28]⟩]
def p100 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[F 1 2,F 2 3,F 3 4,F 4 5]⟩,⟨16384000,[T 0 3],[F 0 8,F 8 11,F 11 12,F 12 13]⟩,⟨19660800,[T 0 6],[F 0 12,F 12 15,F 15 16]⟩,⟨22937600,[T 0 8],[F 0 15,F 15 18,F 18 19]⟩,⟨26214400,[T 0 10],[F 0 17,F 17 20,F 20 21]⟩,⟨29491200,[T 0 11],[F 0 18,F 18 22,F 22 23]⟩,⟨32768000,[T 0 13],[F 0 20,F 20 23,F 23 24,F 24 25]⟩,⟨36044800,[T 0 14],[F 0 21,F 21 25,F 25 26]⟩,⟨39321600,[T 0 15],[F 0 22,F 22 26,F 26 27]⟩]
def p101 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[F 0 3,F 3 5,F 5 6,F 6 7]⟩,⟨16384000,[T 0 4],[F 0 9,F 9 12,F 12 13]⟩,⟨19660800,[T 0 6],[F 0 13,F 13 16]⟩,⟨22937600,[T 0 9],[F 0 15,F 15 18,F 18 19]⟩,⟨26214400,[T 0 10],[F 0 17,F 17 20,F 20 21]⟩,⟨29491200,[T 0 12],[F 0 19,F 19 22,F 22 23]⟩,⟨32768000,[T 0 13],[F 0 20,F 20 24,F 24 25]⟩,⟨36044800,[T 0 15],[F 0 22,F 22 25,F 25 26]⟩,⟨39321600,[T 0 16],[F 0 23,F 23 26,F 26 27]⟩]
def p102 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[⟨⟨0,1⟩,false,9830400⟩],[F 0 4,T 4 6,T 6 7,F 7 8]⟩,⟨16384000,[T 0 4],[F 0 10,T 10 12,F 12 13]⟩,⟨19660800,[T 0 7],[F 0 13,F 13 16,F 16 17]⟩,⟨22937600,[T 0 9],[F 0 16,T 16 18,F 18 19]⟩,⟨26214400,[T 0 11],[F 0 18,T 18 20,F 20 21]⟩,⟨29491200,[T 0 13],[F 0 19,F 19 22,F 22 23]⟩,⟨32768000,[T 0 14],[F 0 21,F 21 24]⟩,⟨36044800,[T 0 15],[F 0 22,F 22 25,F 25 26]⟩,⟨39321600,[T 0 17],[F 0 23,F 23 26,F 26 27]⟩]
def p103 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[T 0 1],[F 0 5,T 5 7,T 7 8]⟩,⟨16384000,[T 0 5],[T 0 10,F 10 13]⟩,⟨19660800,[T 0 8],[T 0 13,F 13 16,F 16 17]⟩,⟨22937600,[T 0 10],[F 0 16,T 16 18,F 18 19]⟩,⟨26214400,[T 0 12],[F 0 18,T 18 20,F 20 21]⟩,⟨29491200,[T 0 13],[F 0 20,T 20 22,F 22 23]⟩,⟨32768000,[T 0 15],[F 0 21,F 21 24]⟩,⟨36044800,[T 0 16],[T 0 22,F 22 25]⟩,⟨39321600,[T 0 17],[F 0 24,T 24 26,F 26 27]⟩]
def p104 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[T 0 2],[F 0 6,T 6 8,T 8 9]⟩,⟨16384000,[T 0 5],[F 0 11,T 11 13,F 13 14]⟩,⟨19660800,[T 0 8],[F 0 14,T 14 16,F 16 17]⟩,⟨22937600,[T 0 10],[T 0 16,T 16 18,F 18 19]⟩,⟨26214400,[T 0 12],[T 0 18,T 18 20,F 20 21]⟩,⟨29491200,[T 0 14],[F 0 20,T 20 22]⟩,⟨32768000,[T 0 16],[T 0 21,F 21 24]⟩,⟨36044800,[T 0 17],[F 0 23,T 23 25]⟩,⟨39321600,[T 0 18],[F 0 24,T 24 26]⟩]
def p105 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[T 0 2],[F 0 7,T 7 9,F 9 10]⟩,⟨16384000,[T 0 6],[T 0 11,T 11 13,T 13 14]⟩,⟨19660800,[T 0 9],[T 0 14,T 14 16,F 16 17]⟩,⟨22937600,[T 0 11],[F 0 17,F 17 19]⟩,⟨26214400,[T 0 13],[T 0 18,T 18 20,F 20 21]⟩,⟨29491200,[T 0 15],[T 0 20,T 20 22]⟩,⟨32768000,[T 0 16],[F 0 22,T 22 23,F 23 24]⟩,⟨36044800,[T 0 18],[F 0 23,T 23 25]⟩,⟨39321600,[T 0 19],[T 0 24,T 24 26]⟩]
def p106 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[T 0 3],[T 0 7,T 7 9,T 9 10]⟩,⟨16384000,[T 0 6],[F 0 12,T 12 14]⟩,⟨19660800,[T 0 9],[F 0 15,T 15 16]⟩,⟨22937600,[T 0 12],[T 0 17,T 17 18,F 18 19]⟩,⟨26214400,[T 0 14],[F 0 19,T 19 20]⟩,⟨29491200,[T 0 15],[T 0 20,T 20 22]⟩,⟨32768000,[T 0 17],[T 0 22,T 22 23]⟩,⟨36044800,[T 0 18],[T 0 23,T 23 24]⟩,⟨39321600,[T 0 20],[T 0 24,F 24 26]⟩]
def p107 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[T 0 3],[T 0 8,T 8 10]⟩,⟨16384000,[T 0 7],[T 0 12,F 12 14]⟩,⟨19660800,[T 0 10],[F 0 15,T 15 16]⟩,⟨22937600,[T 0 12],[T 0 17,T 17 18]⟩,⟨26214400,[T 0 14],[T 0 19,T 19 20]⟩,⟨29491200,[T 0 16],[T 0 20,T 20 21]⟩,⟨32768000,[T 0 17],[T 0 22,T 22 23]⟩,⟨36044800,[T 0 19],[T 0 23,T 23 24]⟩,⟨39321600,[T 0 20],[T 0 24,T 24 25]⟩]
def p108 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[T 0 4],[T 0 8,T 8 10]⟩,⟨16384000,[T 0 7],[T 0 12,F 12 14]⟩,⟨19660800,[T 0 10],[T 0 15,T 15 16]⟩,⟨22937600,[T 0 12],[T 0 17,T 17 18]⟩,⟨26214400,[T 0 14],[T 0 19,T 19 20]⟩,⟨29491200,[T 0 16],[T 0 20,T 20 21]⟩,⟨32768000,[T 0 17,T 17 18],[T 0 22]⟩,⟨36044800,[T 0 19],[T 0 23]⟩,⟨39321600,[T 0 20],[T 0 24,F 24 25]⟩]
def p109 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[T 0 4],[F 0 9,T 9 10]⟩,⟨16384000,[T 0 7],[T 0 12,T 12 13,F 13 14]⟩,⟨19660800,[T 0 10],[T 0 15,T 15 16]⟩,⟨22937600,[T 0 12],[T 0 17,T 17 18]⟩,⟨26214400,[T 0 14,T 14 15],[T 0 19]⟩,⟨29491200,[T 0 16],[T 0 20,F 20 21]⟩,⟨32768000,[T 0 17,T 17 18],[T 0 22]⟩,⟨36044800,[T 0 19],[T 0 23]⟩,⟨39321600,[T 0 20,T 20 21],[T 0 24]⟩]
def p110 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[F 1 2,F 2 3]⟩,⟨13107200,[T 0 4],[T 0 9,T 9 10]⟩,⟨16384000,[T 0 8],[T 0 12,T 12 13]⟩,⟨19660800,[T 0 10],[T 0 15]⟩,⟨22937600,[T 0 12,T 12 13],[T 0 17]⟩,⟨26214400,[T 0 14,T 14 15],[T 0 19]⟩,⟨29491200,[T 0 16],[T 0 20]⟩,⟨32768000,[T 0 17,T 17 18],[T 0 21]⟩,⟨36044800,[T 0 19,T 19 20],[T 0 23]⟩,⟨39321600,[T 0 20,T 20 21],[T 0 24]⟩]
def p111 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[F 0 2,F 2 4,F 4 5]⟩,⟨13107200,[T 0 4],[T 0 9,T 9 10]⟩,⟨16384000,[T 0 8],[T 0 12,T 12 13]⟩,⟨19660800,[T 0 10,T 10 11],[T 0 15]⟩,⟨22937600,[T 0 12,T 12 13],[T 0 17]⟩,⟨26214400,[T 0 14,T 14 15],[T 0 18]⟩,⟨29491200,[T 0 16,T 16 17],[T 0 20]⟩,⟨32768000,[T 0 17,T 17 18],[T 0 21]⟩,⟨36044800,[T 0 19,T 19 20],[F 0 23]⟩,⟨39321600,[T 0 20,T 20 21],[T 0 24]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowsG6 : ∀ j : Fin 16, GoodRow grid table 0 21 (96 + j.val)
  | ⟨0, _⟩ => checked_row grid table 0 21 96 ⟨1310720000,⟨926740000,992540000⟩,⟨856060000,926860000⟩,⟨-91750400,-49977600⟩,⟨36148800,79273600⟩,⟨-66453800,-26396800⟩,⟨0,0⟩⟩ rfl p96 (by decide +kernel)
  | ⟨1, _⟩ => checked_row grid table 0 21 97 ⟨1310720000,⟨992420000,1052840000⟩,⟨780720000,856180000⟩,⟨-91644000,-49140800⟩,⟨35206400,78115800⟩,⟨-67985400,-27500800⟩,⟨0,0⟩⟩ rfl p97 (by decide +kernel)
  | ⟨2, _⟩ => checked_row grid table 0 21 98 ⟨1310720000,⟨1052720000,1107420000⟩,⟨701160000,780840000⟩,⟨-91312200,-48185600⟩,⟨34242400,76910400⟩,⟨-69477800,-28588000⟩,⟨0,0⟩⟩ rfl p98 (by decide +kernel)
  | ⟨3, _⟩ => checked_row grid table 0 21 99 ⟨1310720000,⟨1107300000,1156000000⟩,⟨617800000,701280000⟩,⟨-90760600,-47113600⟩,⟨33257600,75660200⟩,⟨-70928200,-29657600⟩,⟨0,0⟩⟩ rfl p99 (by decide +kernel)
  | ⟨4, _⟩ => checked_row grid table 0 21 100 ⟨1310720000,⟨1155880000,1198320000⟩,⟨531080000,617920000⟩,⟨-89990600,-45928800⟩,⟨32252800,74363800⟩,⟨-72335200,-30709600⟩,⟨0,0⟩⟩ rfl p100 (by decide +kernel)
  | ⟨5, _⟩ => checked_row grid table 0 21 101 ⟨1310720000,⟨1198200000,1234160000⟩,⟨441500000,531200000⟩,⟨-89003600,-44632800⟩,⟨31228800,73021200⟩,⟨-73698800,-31743200⟩,⟨0,0⟩⟩ rfl p101 (by decide +kernel)
  | ⟨6, _⟩ => checked_row grid table 0 21 102 ⟨1310720000,⟨1234040000,1263300000⟩,⟨349520000,441620000⟩,⟨-87803800,-43229600⟩,⟨30186400,71636600⟩,⟨-75017600,-32757600⟩,⟨0,0⟩⟩ rfl p102 (by decide +kernel)
  | ⟨7, _⟩ => checked_row grid table 0 21 103 ⟨1310720000,⟨1263180000,1285580000⟩,⟨255640000,349640000⟩,⟨-86391200,-41721600⟩,⟨29124800,70208600⟩,⟨-76291600,-33752800⟩,⟨0,0⟩⟩ rfl p103 (by decide +kernel)
  | ⟨8, _⟩ => checked_row grid table 0 21 104 ⟨1310720000,⟨1285460000,1300920000⟩,⟨160380000,255760000⟩,⟨-84770000,-40114400⟩,⟨28046400,68737200⟩,⟨-77519400,-34727200⟩,⟨0,0⟩⟩ rfl p104 (by decide +kernel)
  | ⟨9, _⟩ => checked_row grid table 0 21 105 ⟨1310720000,⟨1300800000,1309200000⟩,⟨64240000,160500000⟩,⟨-82944400,-38409600⟩,⟨26951200,67225200⟩,⟨-78701000,-35680000⟩,⟨0,0⟩⟩ rfl p105 (by decide +kernel)
  | ⟨10, _⟩ => checked_row grid table 0 21 106 ⟨1310720000,⟨1309080000,1310720000⟩,⟨-32220000,64360000⟩,⟨-80920000,-36612000⟩,⟨25839200,65672600⟩,⟨-79835000,-36612000⟩,⟨0,0⟩⟩ rfl p106 (by decide +kernel)
  | ⟨11, _⟩ => checked_row grid table 0 21 107 ⟨1310720000,⟨1304340000,1310380000⟩,⟨-128520000,-32100000⟩,⟨-78701000,-34727200⟩,⟨24712000,64079400⟩,⟨-80920000,-37522400⟩,⟨0,0⟩⟩ rfl p107 (by decide +kernel)
  | ⟨12, _⟩ => checked_row grid table 0 21 108 ⟨1310720000,⟨1291360000,1304460000⟩,⟨-224140000,-128400000⟩,⟨-76291600,-32757600⟩,⟨23569600,62448400⟩,⟨-81957400,-38409600⟩,⟨0,0⟩⟩ rfl p108 (by decide +kernel)
  | ⟨13, _⟩ => checked_row grid table 0 21 109 ⟨1310720000,⟨1271360000,1291480000⟩,⟨-318520000,-224020000⟩,⟨-73698800,-30709600⟩,⟨22413600,60781000⟩,⟨-82944400,-39273600⟩,⟨0,0⟩⟩ rfl p109 (by decide +kernel)
  | ⟨14, _⟩ => checked_row grid table 0 21 110 ⟨1310720000,⟨1244500000,1271480000⟩,⟨-411200000,-318400000⟩,⟨-70928200,-28588000⟩,⟨21243200,59075800⟩,⟨-83882400,-40114400⟩,⟨0,0⟩⟩ rfl p110 (by decide +kernel)
  | ⟨15, _⟩ => checked_row grid table 0 21 111 ⟨1310720000,⟨1210880000,1244620000⟩,⟨-501640000,-411080000⟩,⟨-67985400,-26396800⟩,⟨20060800,57334200⟩,⟨-84770000,-40930400⟩,⟨0,0⟩⟩ rfl p111 (by decide +kernel)
  | ⟨_ + 16, h⟩ => absurd h (by omega)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
theorem boundsG6 : ∀ j : Fin 16, ∀ k : Fin 32, mass k (96 + j.val) ≤ table.lower (96 + j.val) (projectionRange grid (96 + j.val) (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def p112 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[⟨⟨0,1⟩,false,6553600⟩],[F 0 4,F 4 5]⟩,⟨13107200,[T 0 5],[T 0 9,T 9 10]⟩,⟨16384000,[T 0 8],[T 0 12,T 12 13]⟩,⟨19660800,[T 0 10,T 10 11],[T 0 15]⟩,⟨22937600,[T 0 12,T 12 13],[T 0 17]⟩,⟨26214400,[T 0 14,T 14 15],[T 0 18]⟩,⟨29491200,[T 0 16,T 16 17],[T 0 20]⟩,⟨32768000,[T 0 17,T 17 18],[T 0 21]⟩,⟨36044800,[T 0 18,T 18 20],[T 0 22]⟩,⟨39321600,[T 0 20,T 20 21],[T 0 23]⟩]
def p113 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[T 0 1],[T 0 4,F 4 6]⟩,⟨13107200,[T 0 5],[F 0 10]⟩,⟨16384000,[T 0 8],[T 0 12,F 12 13]⟩,⟨19660800,[T 0 10,T 10 11],[F 0 15]⟩,⟨22937600,[T 0 12,T 12 13],[T 0 16]⟩,⟨26214400,[T 0 14,T 14 15],[T 0 18]⟩,⟨29491200,[T 0 15,T 15 17],[T 0 19]⟩,⟨32768000,[T 0 17,T 17 18,⟨⟨18,19⟩,false,29491200⟩],[F 0 21]⟩,⟨36044800,[T 0 18,T 18 20],[T 0 22]⟩,⟨39321600,[T 0 19,T 19 21],[T 0 23]⟩]
def p114 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[T 0 1],[F 0 5,F 5 6]⟩,⟨13107200,[T 0 5],[F 0 10]⟩,⟨16384000,[T 0 8],[T 0 12]⟩,⟨19660800,[T 0 10,T 10 11],[T 0 14]⟩,⟨22937600,[T 0 12,T 12 13],[T 0 16]⟩,⟨26214400,[T 0 14,T 14 15],[F 0 18]⟩,⟨29491200,[T 0 15,⟨⟨15,17⟩,false,26214400⟩],[T 0 19]⟩,⟨32768000,[T 0 16,T 16 18],[T 0 20]⟩,⟨36044800,[T 0 18,T 18 19],[T 0 21]⟩,⟨39321600,[T 0 19,T 19 20],[F 0 23]⟩]
def p115 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[⟨⟨0,2⟩,false,6553600⟩],[F 0 6]⟩,⟨13107200,[T 0 5],[F 0 10]⟩,⟨16384000,[T 0 8],[T 0 12]⟩,⟨19660800,[T 0 10,T 10 11],[T 0 14]⟩,⟨22937600,[T 0 12,T 12 13],[T 0 16]⟩,⟨26214400,[T 0 13,T 13 15],[T 0 17]⟩,⟨29491200,[T 0 15,⟨⟨15,17⟩,false,26214400⟩],[F 0 19]⟩,⟨32768000,[T 0 16,T 16 18],[F 0 20]⟩,⟨36044800,[T 0 17,⟨⟨17,19⟩,false,32768000⟩],[F 0 21]⟩,⟨39321600,[T 0 18,T 18 19],[F 0 22]⟩]
def p116 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[T 0 2],[F 0 6]⟩,⟨13107200,[T 0 5],[F 0 10]⟩,⟨16384000,[T 0 8],[T 0 12]⟩,⟨19660800,[T 0 10,T 10 11],[T 0 14]⟩,⟨22937600,[T 0 12,T 12 13],[F 0 16]⟩,⟨26214400,[T 0 13,⟨⟨13,15⟩,false,22937600⟩],[F 0 17]⟩,⟨29491200,[T 0 14,T 14 16],[T 0 18]⟩,⟨32768000,[T 0 16,T 16 17],[T 0 19]⟩,⟨36044800,[T 0 17,T 17 18],[T 0 20,F 20 21]⟩,⟨39321600,[T 0 18],[T 0 21,F 21 22]⟩]
def p117 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[T 0 2],[F 0 6]⟩,⟨13107200,[T 0 5],[T 0 9]⟩,⟨16384000,[T 0 8],[F 0 12]⟩,⟨19660800,[T 0 10,T 10 11],[F 0 14]⟩,⟨22937600,[T 0 11,T 11 12,T 12 13],[T 0 15]⟩,⟨26214400,[T 0 13,T 13 14],[T 0 16]⟩,⟨29491200,[T 0 14,T 14 15],[F 0 18]⟩,⟨32768000,[T 0 15,T 15 16],[F 0 19]⟩,⟨36044800,[T 0 16,T 16 17],[F 0 20,F 20 21]⟩,⟨39321600,[T 0 17],[F 0 21,F 21 22,F 22 23]⟩]
def p118 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[T 0 2],[T 0 6]⟩,⟨13107200,[T 0 5],[T 0 9]⟩,⟨16384000,[T 0 7,T 7 8],[T 0 11]⟩,⟨19660800,[T 0 9,T 9 10],[T 0 13]⟩,⟨22937600,[T 0 11,T 11 12,⟨⟨12,13⟩,false,19660800⟩],[F 0 15]⟩,⟨26214400,[T 0 12,T 12 13],[F 0 16]⟩,⟨29491200,[T 0 13,T 13 14],[F 0 17,F 17 18]⟩,⟨32768000,[T 0 14,T 14 15],[F 0 18,F 18 19,F 19 20]⟩,⟨36044800,[T 0 15,T 15 16],[F 0 19,F 19 20,F 20 21]⟩,⟨39321600,[T 0 16],[F 0 20,F 20 22,F 22 23]⟩]
def p119 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[T 0 2,⟨⟨2,3⟩,false,6553600⟩],[T 0 6]⟩,⟨13107200,[T 0 5],[F 0 9]⟩,⟨16384000,[T 0 7,T 7 8],[F 0 11]⟩,⟨19660800,[T 0 9,T 9 10],[F 0 13]⟩,⟨22937600,[T 0 10,⟨⟨10,12⟩,false,19660800⟩],[F 0 14]⟩,⟨26214400,[T 0 11,⟨⟨11,13⟩,false,22937600⟩],[F 0 15]⟩,⟨29491200,[T 0 12,T 12 13],[F 0 16,F 16 17,F 17 18]⟩,⟨32768000,[T 0 13,T 13 14],[F 0 17,F 17 19,F 19 20]⟩,⟨36044800,[T 0 14,⟨⟨14,15⟩,false,32768000⟩],[F 0 18,F 18 20,F 20 21]⟩,⟨39321600,[T 0 15],[F 0 19,F 19 21,F 21 22,F 22 23]⟩]
def p120 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[T 0 2,T 2 3],[T 0 6]⟩,⟨13107200,[T 0 5],[F 0 9]⟩,⟨16384000,[T 0 7],[T 0 10]⟩,⟨19660800,[T 0 8,T 8 9,⟨⟨9,10⟩,false,16384000⟩],[F 0 12]⟩,⟨22937600,[T 0 9,T 9 11],[F 0 13]⟩,⟨26214400,[T 0 11,⟨⟨11,12⟩,false,22937600⟩],[F 0 14,F 14 15]⟩,⟨29491200,[T 0 12],[F 0 15,F 15 16,F 16 17,F 17 18]⟩,⟨32768000,[⟨⟨0,13⟩,false,29491200⟩],[F 0 16,F 16 18,F 18 19,F 19 20]⟩,⟨36044800,[T 0 13],[F 0 17,F 17 19,F 19 20,F 20 21,F 21 22]⟩,⟨39321600,[⟨⟨0,14⟩,false,36044800⟩],[F 0 18,F 18 21,F 21 22,F 22 23]⟩]
def p121 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[F 0 1,F 1 2]⟩,⟨9830400,[T 0 2],[F 0 6]⟩,⟨13107200,[T 0 5],[F 0 8]⟩,⟨16384000,[T 0 6,T 6 7],[F 0 10]⟩,⟨19660800,[T 0 8,T 8 9],[F 0 11]⟩,⟨22937600,[T 0 9,T 9 10],[F 0 12,F 12 13]⟩,⟨26214400,[T 0 10,⟨⟨10,11⟩,false,22937600⟩],[F 0 14,F 14 15,F 15 16]⟩,⟨29491200,[T 0 11],[F 0 14,F 14 16,F 16 17,F 17 18]⟩,⟨32768000,[⟨⟨0,12⟩,false,29491200⟩],[F 0 15,F 15 17,F 17 18,F 18 19,F 19 20]⟩,⟨36044800,[T 0 12],[F 0 16,F 16 19,F 19 20,F 20 21,F 21 22]⟩,⟨39321600,[⟨⟨0,13⟩,false,36044800⟩],[F 0 17,F 17 20,F 20 22,F 22 23,F 23 24]⟩]
def p122 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[F 0 2]⟩,⟨9830400,[T 0 2],[F 0 6]⟩,⟨13107200,[T 0 4],[F 0 8]⟩,⟨16384000,[T 0 6],[F 0 9]⟩,⟨19660800,[T 0 7,T 7 8],[F 0 10]⟩,⟨22937600,[T 0 8,T 8 9],[F 0 11,F 11 12,F 12 13]⟩,⟨26214400,[T 0 9],[F 0 12,F 12 13,F 13 14,F 14 15,F 15 16]⟩,⟨29491200,[T 0 9,T 9 10],[F 0 13,F 13 15,F 15 16,F 16 17,F 17 18]⟩,⟨32768000,[T 0 10],[F 0 14,F 14 16,F 16 18,F 18 19,F 19 20]⟩,⟨36044800,[⟨⟨0,11⟩,false,32768000⟩],[F 0 15,F 15 18,F 18 20,F 20 21,F 21 22]⟩,⟨39321600,[T 0 11],[F 0 16,F 16 19,F 19 21,F 21 22,F 22 23,F 23 24]⟩]
def p123 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[F 0 2]⟩,⟨9830400,[T 0 2],[F 0 5]⟩,⟨13107200,[T 0 4],[F 0 7]⟩,⟨16384000,[T 0 5],[F 0 8]⟩,⟨19660800,[T 0 6,T 6 7],[F 0 9]⟩,⟨22937600,[T 0 7,⟨⟨7,8⟩,false,19660800⟩],[F 0 10,F 10 11,F 11 12,F 12 13]⟩,⟨26214400,[T 0 7,T 7 8],[F 0 11,F 11 13,F 13 14,F 14 15,F 15 16]⟩,⟨29491200,[T 0 8,⟨⟨8,9⟩,false,26214400⟩],[F 0 12,F 12 14,F 14 16,F 16 17,F 17 18,F 18 19]⟩,⟨32768000,[T 0 9],[F 0 13,F 13 15,F 15 17,F 17 18,F 18 19,F 19 20,F 20 21]⟩,⟨36044800,[T 0 9],[F 0 14,F 14 17,F 17 19,F 19 20,F 20 21,F 21 22,F 22 23]⟩,⟨39321600,[⟨⟨0,10⟩,false,36044800⟩],[F 0 14,F 14 17,F 17 20,F 20 22,F 22 23,F 23 24,F 24 25]⟩]
def p124 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[F 0 2]⟩,⟨9830400,[T 0 2],[F 0 5]⟩,⟨13107200,[T 0 3],[F 0 6]⟩,⟨16384000,[T 0 4],[F 0 7]⟩,⟨19660800,[T 0 5,⟨⟨5,6⟩,false,16384000⟩],[F 0 8]⟩,⟨22937600,[T 0 5,T 5 6],[F 0 9,F 9 10,F 10 11,F 11 12,F 12 13]⟩,⟨26214400,[T 0 6,⟨⟨6,7⟩,false,22937600⟩],[F 0 10,F 10 12,F 12 13,F 13 14,F 14 15,F 15 16,F 16 17]⟩,⟨29491200,[T 0 7],[F 0 11,F 11 13,F 13 15,F 15 16,F 16 17,F 17 18,F 18 19]⟩,⟨32768000,[T 0 7],[F 0 11,F 11 14,F 14 16,F 16 18,F 18 19,F 19 20,F 20 21]⟩,⟨36044800,[⟨⟨0,8⟩,false,32768000⟩],[F 0 12,F 12 15,F 15 17,F 17 19,F 19 21,F 21 22,F 22 23]⟩,⟨39321600,[T 0 8],[F 0 12,F 12 15,F 15 18,F 18 20,F 20 22,F 22 23,F 23 24,F 24 25]⟩]
def p125 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[F 0 2]⟩,⟨9830400,[T 0 1],[F 0 4]⟩,⟨13107200,[T 0 2],[F 0 5]⟩,⟨16384000,[T 0 3],[F 0 6]⟩,⟨19660800,[T 0 3],[F 0 7]⟩,⟨22937600,[T 0 4,⟨⟨4,5⟩,false,19660800⟩],[F 0 7,F 7 8,F 8 9,F 9 10,F 10 11,F 11 12,F 12 13,F 13 14]⟩,⟨26214400,[T 0 4,T 4 5],[F 0 8,F 8 9,F 9 10,F 10 11,F 11 12,F 12 13,F 13 14,F 14 15,F 15 16,F 16 17]⟩,⟨29491200,[T 0 5],[F 0 9,F 9 11,F 11 13,F 13 15,F 15 16,F 16 17,F 17 18,F 18 19,F 19 20]⟩,⟨32768000,[T 0 5,⟨⟨5,6⟩,false,29491200⟩],[F 0 9,F 9 11,F 11 13,F 13 15,F 15 17,F 17 19,F 19 20,F 20 21,F 21 22]⟩,⟨36044800,[T 0 5,T 5 6],[F 0 10,F 10 13,F 13 16,F 16 18,F 18 20,F 20 21,F 21 22,F 22 23,F 23 24]⟩,⟨39321600,[T 0 6],[F 0 10,F 10 13,F 13 16,F 16 19,F 19 21,F 21 23,F 23 24,F 24 25]⟩]
def p126 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[F 0 2]⟩,⟨13107200,[T 0 1],[F 0 3]⟩,⟨16384000,[T 0 1],[T 0 3]⟩,⟨19660800,[T 0 1],[F 0 4]⟩,⟨22937600,[T 0 2],[F 0 5,F 7 8,F 8 9,F 9 10,F 10 11,F 11 12,F 12 13,F 13 14,F 14 15]⟩,⟨26214400,[T 0 2],[F 0 5,F 6 7,F 7 8,F 8 9,F 9 10,F 10 11,F 11 12,F 12 13,F 13 14,F 14 15,F 15 16,F 16 17,F 17 18]⟩,⟨29491200,[T 0 2],[F 0 6,F 6 7,F 7 8,F 8 10,F 10 12,F 12 14,F 14 16,F 16 17,F 17 18,F 18 19,F 19 20]⟩,⟨32768000,[T 0 2,T 2 3],[F 0 6,F 6 7,F 7 9,F 9 11,F 11 13,F 13 15,F 15 17,F 17 19,F 19 20,F 20 21,F 21 22]⟩,⟨36044800,[T 0 3],[F 0 6,F 6 8,F 8 10,F 10 13,F 13 16,F 16 18,F 18 20,F 20 22,F 22 23,F 23 24]⟩,⟨39321600,[T 0 3,⟨⟨3,4⟩,false,36044800⟩],[F 0 7,F 7 9,F 9 12,F 12 15,F 15 18,F 18 20,F 20 22,F 22 23,F 23 24,F 24 25,F 25 26]⟩]
def p127 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[F 7 8,F 8 9,F 9 10,F 10 11,F 11 12]⟩,⟨22937600,[],[F 6 7,F 7 8,F 8 9,F 9 10,F 10 11,F 11 12,F 12 13,F 13 14,F 14 15,F 15 16]⟩,⟨26214400,[],[F 6 7,F 7 8,F 8 9,F 9 11,F 11 13,F 13 14,F 14 15,F 15 16,F 16 17,F 17 18]⟩,⟨29491200,[],[F 5 6,F 6 7,F 7 9,F 9 11,F 11 13,F 13 15,F 15 17,F 17 18,F 18 19,F 19 20,F 20 21]⟩,⟨32768000,[],[F 5 6,F 6 8,F 8 10,F 10 12,F 12 14,F 14 16,F 16 18,F 18 20,F 20 21,F 21 22,F 22 23]⟩,⟨36044800,[],[F 5 6,F 6 8,F 8 10,F 10 13,F 13 16,F 16 18,F 18 20,F 20 22,F 22 23,F 23 24]⟩,⟨39321600,[],[F 5 6,F 6 8,F 8 11,F 11 14,F 14 17,F 17 20,F 20 22,F 22 24,F 24 25,F 25 26]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowsG7 : ∀ j : Fin 16, GoodRow grid table 0 21 (112 + j.val)
  | ⟨0, _⟩ => checked_row grid table 0 21 112 ⟨1310720000,⟨1170700000,1211000000⟩,⟨-589360000,-501520000⟩,⟨-64880200,-24142400⟩,⟨18866400,55559000⟩,⟨-85605800,-41721600⟩,⟨0,0⟩⟩ rfl p112 (by decide +kernel)
  | ⟨1, _⟩ => checked_row grid table 0 21 113 ⟨1310720000,⟨1124180000,1170820000⟩,⟨-673900000,-589240000⟩,⟨-61619600,-21830400⟩,⟨17660000,53750200⟩,⟨-86391200,-42488800⟩,⟨0,0⟩⟩ rfl p113 (by decide +kernel)
  | ⟨2, _⟩ => checked_row grid table 0 21 114 ⟨1310720000,⟨1071560000,1124300000⟩,⟨-754780000,-673780000⟩,⟨-58209200,-19464800⟩,⟨16443200,51909200⟩,⟨-87123400,-43229600⟩,⟨0,0⟩⟩ rfl p114 (by decide +kernel)
  | ⟨3, _⟩ => checked_row grid table 0 21 115 ⟨1310720000,⟨1013140000,1071680000⟩,⟨-831560000,-754660000⟩,⟨-54658800,-17052800⟩,⟨15216800,50037400⟩,⟨-87803800,-43944000⟩,⟨0,0⟩⟩ rfl p115 (by decide +kernel)
  | ⟨4, _⟩ => checked_row grid table 0 21 116 ⟨1310720000,⟨949220000,1013260000⟩,⟨-903840000,-831440000⟩,⟨-50976800,-14600000⟩,⟨13980800,48134800⟩,⟨-88431000,-44632800⟩,⟨0,0⟩⟩ rfl p116 (by decide +kernel)
  | ⟨5, _⟩ => checked_row grid table 0 21 117 ⟨1310720000,⟨880160000,949340000⟩,⟨-971220000,-903720000⟩,⟨-47173000,-12111200⟩,⟨12736000,46202800⟩,⟨-89003600,-45294400⟩,⟨0,0⟩⟩ rfl p117 (by decide +kernel)
  | ⟨6, _⟩ => checked_row grid table 0 21 118 ⟨1310720000,⟨806320000,880280000⟩,⟨-1033360000,-971100000⟩,⟨-43254400,-9593600⟩,⟨11484800,44244200⟩,⟨-89524400,-45928800⟩,⟨0,0⟩⟩ rfl p118 (by decide +kernel)
  | ⟨7, _⟩ => checked_row grid table 0 21 119 ⟨1310720000,⟨728120000,806440000⟩,⟨-1089880000,-1033240000⟩,⟨-39232200,-7052800⟩,⟨10225600,42257600⟩,⟨-89990600,-46535200⟩,⟨0,0⟩⟩ rfl p119 (by decide +kernel)
  | ⟨8, _⟩ => checked_row grid table 0 21 120 ⟨1310720000,⟨645980000,728240000⟩,⟨-1140500000,-1089760000⟩,⟨-35114800,-4495200⟩,⟨8960800,40247200⟩,⟨-90403600,-47113600⟩,⟨0,0⟩⟩ rfl p120 (by decide +kernel)
  | ⟨9, _⟩ => checked_row grid table 0 21 121 ⟨1310720000,⟨560340000,646100000⟩,⟨-1184920000,-1140380000⟩,⟨-30913400,-1927200⟩,⟨7690400,38211600⟩,⟨-90760600,-47664000⟩,⟨0,0⟩⟩ rfl p121 (by decide +kernel)
  | ⟨10, _⟩ => checked_row grid table 0 21 122 ⟨1310720000,⟨471660000,560460000⟩,⟨-1222940000,-1184800000⟩,⟨-26637800,1129800⟩,⟨6415200,36152200⟩,⟨-91064400,-48185600⟩,⟨0,0⟩⟩ rfl p122 (by decide +kernel)
  | ⟨11, _⟩ => checked_row grid table 0 21 123 ⟨1310720000,⟨380420000,471780000⟩,⟨-1254340000,-1222820000⟩,⟨-22296400,5629400⟩,⟨5136000,34071800⟩,⟨-91312200,-48677600⟩,⟨0,0⟩⟩ rfl p123 (by decide +kernel)
  | ⟨12, _⟩ => checked_row grid table 0 21 124 ⟨1310720000,⟨287120000,380540000⟩,⟨-1278920000,-1254220000⟩,⟨-17903200,10116400⟩,⟨3854400,31970400⟩,⟨-91505400,-49140800⟩,⟨0,0⟩⟩ rfl p124 (by decide +kernel)
  | ⟨13, _⟩ => checked_row grid table 0 21 125 ⟨1310720000,⟨192260000,287240000⟩,⟨-1296580000,-1278800000⟩,⟨-13466600,14578200⟩,⟨2569600,29850800⟩,⟨-91644000,-49574400⟩,⟨0,0⟩⟩ rfl p125 (by decide +kernel)
  | ⟨14, _⟩ => checked_row grid table 0 21 126 ⟨1310720000,⟨96360000,192380000⟩,⟨-1307220000,-1296460000⟩,⟨-8996400,19006400⟩,⟨1284000,27713000⟩,⟨-91726600,-49977600⟩,⟨0,0⟩⟩ rfl p126 (by decide +kernel)
  | ⟨15, _⟩ => checked_row grid table 0 21 127 ⟨1310720000,⟨-60000,96480000⟩,⟨-1310720000,-1307100000⟩,⟨-4505200,23387000⟩,⟨-4200,25558400⟩,⟨-91750400,-50351200⟩,⟨0,0⟩⟩ rfl p127 (by decide +kernel)
  | ⟨_ + 16, h⟩ => absurd h (by omega)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
theorem boundsG7 : ∀ j : Fin 16, ∀ k : Fin 32, mass k (112 + j.val) ≤ table.lower (112 + j.val) (projectionRange grid (112 + j.val) (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def p128 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[F 5 6,F 6 7,F 7 8,F 8 9,F 9 10,F 10 11,F 11 12,F 12 13]⟩,⟨22937600,[],[F 4 5,F 5 6,F 6 7,F 7 8,F 8 9,F 9 10,F 10 11,F 11 12,F 12 13,F 13 14,F 14 15,F 15 16]⟩,⟨26214400,[],[F 4 5,F 5 6,F 6 8,F 8 10,F 10 12,F 12 14,F 14 15,F 15 16,F 16 17,F 17 18,F 18 19]⟩,⟨29491200,[],[F 4 5,F 5 7,F 7 9,F 9 11,F 11 13,F 13 15,F 15 17,F 17 18,F 18 19,F 19 20,F 20 21]⟩,⟨32768000,[],[F 3 4,F 4 5,F 5 7,F 7 9,F 9 12,F 12 15,F 15 17,F 17 19,F 19 20,F 20 21,F 21 22,F 22 23]⟩,⟨36044800,[],[F 3 4,F 4 6,F 6 8,F 8 11,F 11 14,F 14 17,F 17 19,F 19 21,F 21 22,F 22 23,F 23 24,F 24 25]⟩,⟨39321600,[],[F 3 4,F 4 6,F 6 9,F 9 12,F 12 15,F 15 18,F 18 21,F 21 23,F 23 24,F 24 25,F 25 26]⟩]
def p129 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[F 0 2]⟩,⟨19660800,[],[F 0 3,F 6 7,F 7 8,F 8 9,F 9 10,F 10 11]⟩,⟨22937600,[⟨⟨0,1⟩,false,19660800⟩],[F 0 3,F 3 4,F 4 5,F 5 6,F 6 7,F 7 8,F 8 9,F 9 10,F 10 11,F 11 12,F 12 13,F 13 14,F 14 15]⟩,⟨26214400,[⟨⟨0,1⟩,false,22937600⟩],[F 0 4,F 4 5,F 5 6,F 6 8,F 8 10,F 10 12,F 12 14,F 14 15,F 15 16,F 16 17,F 17 18]⟩,⟨29491200,[⟨⟨0,1⟩,false,26214400⟩],[F 0 4,F 4 6,F 6 8,F 8 10,F 10 12,F 12 14,F 14 16,F 16 17,F 17 18,F 18 19,F 19 20]⟩,⟨32768000,[⟨⟨0,2⟩,false,29491200⟩],[F 0 5,F 5 7,F 7 9,F 9 12,F 12 14,F 14 16,F 16 18,F 18 20,F 20 21,F 21 22]⟩,⟨36044800,[⟨⟨0,2⟩,false,32768000⟩],[F 0 5,F 5 8,F 8 11,F 11 14,F 14 17,F 17 19,F 19 21,F 21 22,F 22 23,F 23 24]⟩,⟨39321600,[⟨⟨0,2⟩,false,36044800⟩],[F 0 6,F 6 9,F 9 12,F 12 15,F 15 18,F 18 21,F 21 23,F 23 24,F 24 25,F 25 26]⟩]
def p130 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[⟨⟨0,1⟩,false,9830400⟩],[F 0 2]⟩,⟨16384000,[⟨⟨0,2⟩,false,13107200⟩],[F 0 4]⟩,⟨19660800,[⟨⟨0,2⟩,false,16384000⟩],[F 0 5,F 5 6,F 6 7,F 7 8,F 8 9,F 9 10]⟩,⟨22937600,[⟨⟨0,3⟩,false,19660800⟩],[F 0 6,F 6 8,F 8 9,F 9 10,F 10 11,F 11 12,F 12 13,F 13 14]⟩,⟨26214400,[T 0 3],[F 0 7,F 7 9,F 9 11,F 11 13,F 13 14,F 14 15,F 15 16,F 16 17,F 17 18]⟩,⟨29491200,[⟨⟨0,4⟩,false,26214400⟩],[F 0 7,F 7 10,F 10 12,F 12 14,F 14 16,F 16 17,F 17 18,F 18 19,F 19 20]⟩,⟨32768000,[⟨⟨0,4⟩,false,29491200⟩],[F 0 8,F 8 11,F 11 14,F 14 16,F 16 18,F 18 19,F 19 20,F 20 21,F 21 22]⟩,⟨36044800,[T 0 4],[F 0 9,F 9 12,F 12 15,F 15 18,F 18 20,F 20 21,F 21 22,F 22 23,F 23 24]⟩,⟨39321600,[⟨⟨0,5⟩,false,36044800⟩],[F 0 9,F 9 13,F 13 16,F 16 19,F 19 21,F 21 23,F 23 24,F 24 25,F 25 26]⟩]
def p131 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[⟨⟨0,2⟩,false,9830400⟩],[F 0 3]⟩,⟨16384000,[⟨⟨0,3⟩,false,13107200⟩],[F 0 5,F 5 6]⟩,⟨19660800,[⟨⟨0,4⟩,false,16384000⟩],[F 0 6,F 6 7,F 7 8,F 8 9,F 9 10]⟩,⟨22937600,[T 0 4],[F 0 8,F 8 10,F 10 11,F 11 12,F 12 13,F 13 14]⟩,⟨26214400,[⟨⟨0,5⟩,false,22937600⟩],[F 0 8,F 8 10,F 10 12,F 12 14,F 14 15,F 15 16,F 16 17]⟩,⟨29491200,[T 0 5],[F 0 9,F 9 12,F 12 14,F 14 16,F 16 17,F 17 18,F 18 19,F 19 20]⟩,⟨32768000,[⟨⟨0,6⟩,false,29491200⟩],[F 0 10,F 10 13,F 13 16,F 16 18,F 18 19,F 19 20,F 20 21,F 21 22]⟩,⟨36044800,[T 0 6],[F 0 11,F 11 15,F 15 18,F 18 20,F 20 21,F 21 22,F 22 23,F 23 24]⟩,⟨39321600,[T 0 6],[F 0 11,F 11 15,F 15 18,F 18 20,F 20 22,F 22 23,F 23 24,F 24 25]⟩]
def p132 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[⟨⟨0,2⟩,false,9830400⟩],[F 0 4]⟩,⟨16384000,[⟨⟨0,4⟩,false,13107200⟩],[F 0 6,F 6 7]⟩,⟨19660800,[⟨⟨0,5⟩,false,16384000⟩],[F 0 8,F 8 9,F 9 10]⟩,⟨22937600,[⟨⟨0,6⟩,false,19660800⟩],[F 0 9,F 9 11,F 11 12,F 12 13,F 13 14]⟩,⟨26214400,[T 0 6],[F 0 10,F 10 12,F 12 14,F 14 15,F 15 16,F 16 17]⟩,⟨29491200,[⟨⟨0,7⟩,false,26214400⟩],[F 0 11,F 11 14,F 14 16,F 16 17,F 17 18,F 18 19]⟩,⟨32768000,[T 0 7],[F 0 12,F 12 15,F 15 17,F 17 19,F 19 20,F 20 21]⟩,⟨36044800,[⟨⟨0,8⟩,false,32768000⟩],[F 0 13,F 13 16,F 16 19,F 19 21,F 21 22,F 22 23]⟩,⟨39321600,[T 0 8],[F 0 13,F 13 17,F 17 20,F 20 22,F 22 23,F 23 24,F 24 25]⟩]
def p133 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[⟨⟨0,3⟩,false,9830400⟩],[F 0 5]⟩,⟨16384000,[⟨⟨0,5⟩,false,13107200⟩],[F 0 7]⟩,⟨19660800,[⟨⟨0,6⟩,false,16384000⟩],[F 0 9,F 9 10]⟩,⟨22937600,[⟨⟨0,7⟩,false,19660800⟩],[F 0 10,F 10 12,F 12 13,F 13 14]⟩,⟨26214400,[⟨⟨0,8⟩,false,22937600⟩],[F 0 11,F 11 13,F 13 14,F 14 15,F 15 16,F 16 17]⟩,⟨29491200,[T 0 8],[F 0 12,F 12 15,F 15 17,F 17 18,F 18 19]⟩,⟨32768000,[⟨⟨0,9⟩,false,29491200⟩],[F 0 13,F 13 16,F 16 18,F 18 19,F 19 20,F 20 21]⟩,⟨36044800,[T 0 9],[F 0 14,F 14 17,F 17 19,F 19 21,F 21 22,F 22 23]⟩,⟨39321600,[⟨⟨0,10⟩,false,36044800⟩],[F 0 15,F 15 19,F 19 21,F 21 23,F 23 24,F 24 25]⟩]
def p134 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[⟨⟨0,4⟩,false,9830400⟩],[F 0 5]⟩,⟨16384000,[⟨⟨0,6⟩,false,13107200⟩],[F 0 8]⟩,⟨19660800,[⟨⟨0,7⟩,false,16384000⟩],[F 0 9,F 9 10,F 10 11]⟩,⟨22937600,[⟨⟨0,8⟩,false,19660800⟩],[F 0 11,F 11 12,F 12 13,F 13 14]⟩,⟨26214400,[⟨⟨0,9⟩,false,22937600⟩],[F 0 12,F 12 14,F 14 15,F 15 16]⟩,⟨29491200,[T 0 9],[F 0 13,F 13 16,F 16 17,F 17 18,F 18 19]⟩,⟨32768000,[T 0 10],[F 0 14,F 14 17,F 17 19,F 19 20,F 20 21]⟩,⟨36044800,[⟨⟨0,11⟩,false,32768000⟩],[F 0 15,F 15 18,F 18 20,F 20 21,F 21 22,F 22 23]⟩,⟨39321600,[T 0 11],[F 0 16,F 16 20,F 20 22,F 22 23,F 23 24]⟩]
def p135 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[⟨⟨0,4⟩,false,9830400⟩],[F 0 6]⟩,⟨16384000,[T 0 6],[F 0 8]⟩,⟨19660800,[⟨⟨0,8⟩,false,16384000⟩],[F 0 10,F 10 11]⟩,⟨22937600,[⟨⟨0,9⟩,false,19660800⟩],[F 0 12,F 12 13,F 13 14]⟩,⟨26214400,[⟨⟨0,10⟩,false,22937600⟩],[F 0 13,F 13 15,F 15 16]⟩,⟨29491200,[⟨⟨0,11⟩,false,26214400⟩],[F 0 14,F 14 16,F 16 17,F 17 18,F 18 19]⟩,⟨32768000,[T 0 11],[F 0 15,F 15 18,F 18 19,F 19 20,F 20 21]⟩,⟨36044800,[T 0 12],[F 0 16,F 16 19,F 19 21,F 21 22]⟩,⟨39321600,[T 0 12],[F 0 17,F 17 20,F 20 22,F 22 23,F 23 24]⟩]
def p136 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[⟨⟨0,4⟩,false,9830400⟩],[F 0 6]⟩,⟨16384000,[⟨⟨0,7⟩,false,13107200⟩],[F 0 9]⟩,⟨19660800,[⟨⟨0,9⟩,false,16384000⟩],[F 0 11]⟩,⟨22937600,[⟨⟨0,10⟩,false,19660800⟩],[F 0 12,F 12 13,F 13 14]⟩,⟨26214400,[⟨⟨0,11⟩,false,22937600⟩],[F 0 14,F 14 15,F 15 16]⟩,⟨29491200,[⟨⟨0,12⟩,false,26214400⟩],[F 0 15,F 15 17,F 17 18]⟩,⟨32768000,[T 0 12],[F 0 16,F 16 18,F 18 19,F 19 20]⟩,⟨36044800,[T 0 13],[F 0 17,F 17 20,F 20 21,F 21 22]⟩,⟨39321600,[⟨⟨0,14⟩,false,36044800⟩],[F 0 18,F 18 21,F 21 23,F 23 24]⟩]
def p137 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[⟨⟨0,4⟩,false,9830400⟩],[F 0 6]⟩,⟨16384000,[⟨⟨0,7⟩,false,13107200⟩,⟨⟨7,8⟩,false,13107200⟩],[F 0 9]⟩,⟨19660800,[T 0 9],[F 0 11]⟩,⟨22937600,[⟨⟨0,11⟩,false,19660800⟩],[F 0 13,F 13 14]⟩,⟨26214400,[⟨⟨0,12⟩,false,22937600⟩],[F 0 15,F 15 16]⟩,⟨29491200,[⟨⟨0,13⟩,false,26214400⟩],[F 0 16,F 16 17,F 17 18]⟩,⟨32768000,[T 0 13],[F 0 17,F 17 19,F 19 20]⟩,⟨36044800,[T 0 14],[F 0 18,F 18 20,F 20 21,F 21 22]⟩,⟨39321600,[T 0 15],[F 0 19,F 19 22,F 22 23,F 23 24]⟩]
def p138 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[⟨⟨0,4⟩,false,9830400⟩],[F 0 6]⟩,⟨16384000,[T 0 7,⟨⟨7,8⟩,false,13107200⟩],[T 0 9]⟩,⟨19660800,[T 0 9,⟨⟨9,10⟩,false,16384000⟩],[F 0 12]⟩,⟨22937600,[T 0 11],[F 0 14]⟩,⟨26214400,[T 0 12],[F 0 15,F 15 16]⟩,⟨29491200,[T 0 13],[F 0 16,F 16 18]⟩,⟨32768000,[T 0 14],[F 0 18,F 18 19,F 19 20]⟩,⟨36044800,[T 0 15],[F 0 19,F 19 21,F 21 22]⟩,⟨39321600,[T 0 16],[F 0 20,F 20 22,F 22 23]⟩]
def p139 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[⟨⟨0,4⟩,false,9830400⟩],[F 0 6]⟩,⟨16384000,[T 0 7,⟨⟨7,8⟩,false,13107200⟩],[F 0 10]⟩,⟨19660800,[⟨⟨0,10⟩,false,16384000⟩,⟨⟨10,11⟩,false,16384000⟩],[F 0 12]⟩,⟨22937600,[⟨⟨0,12⟩,false,19660800⟩],[F 0 14]⟩,⟨26214400,[T 0 13],[F 0 16]⟩,⟨29491200,[T 0 14],[F 0 17,F 17 18]⟩,⟨32768000,[T 0 15],[F 0 18,F 18 19,F 19 20]⟩,⟨36044800,[T 0 16],[F 0 19,F 19 21,F 21 22]⟩,⟨39321600,[T 0 17],[F 0 21,F 21 23]⟩]
def p140 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[⟨⟨0,4⟩,false,9830400⟩],[T 0 6]⟩,⟨16384000,[T 0 7,⟨⟨7,8⟩,false,13107200⟩],[F 0 10]⟩,⟨19660800,[⟨⟨0,10⟩,false,16384000⟩,⟨⟨10,11⟩,false,16384000⟩],[T 0 12]⟩,⟨22937600,[⟨⟨0,12⟩,false,19660800⟩,⟨⟨12,13⟩,false,19660800⟩],[T 0 14]⟩,⟨26214400,[T 0 13,T 13 14],[F 0 16]⟩,⟨29491200,[T 0 15],[F 0 18]⟩,⟨32768000,[T 0 16],[F 0 19,F 19 20]⟩,⟨36044800,[T 0 17],[F 0 20,F 20 21]⟩,⟨39321600,[⟨⟨0,18⟩,false,36044800⟩],[F 0 21,F 21 22,F 22 23]⟩]
def p141 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[⟨⟨0,4⟩,false,9830400⟩],[T 0 6]⟩,⟨16384000,[T 0 7,⟨⟨7,8⟩,false,13107200⟩],[T 0 10]⟩,⟨19660800,[T 0 10,⟨⟨10,11⟩,false,16384000⟩],[F 0 13]⟩,⟨22937600,[T 0 12,T 12 13],[F 0 15]⟩,⟨26214400,[T 0 14,⟨⟨14,15⟩,false,22937600⟩],[T 0 16]⟩,⟨29491200,[T 0 15,⟨⟨15,16⟩,false,26214400⟩],[F 0 18]⟩,⟨32768000,[⟨⟨0,17⟩,false,29491200⟩],[T 0 19,F 19 20]⟩,⟨36044800,[⟨⟨0,18⟩,false,32768000⟩],[T 0 20,F 20 21]⟩,⟨39321600,[⟨⟨0,19⟩,false,36044800⟩],[F 0 22,F 22 23]⟩]
def p142 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[T 0 3],[T 0 6]⟩,⟨16384000,[T 0 7],[T 0 10]⟩,⟨19660800,[T 0 10,⟨⟨10,11⟩,false,16384000⟩],[F 0 13]⟩,⟨22937600,[T 0 12,T 12 13],[T 0 15]⟩,⟨26214400,[T 0 14,T 14 15],[F 0 17]⟩,⟨29491200,[⟨⟨0,16⟩,false,26214400⟩],[T 0 18]⟩,⟨32768000,[T 0 17,⟨⟨17,18⟩,false,29491200⟩],[F 0 20]⟩,⟨36044800,[T 0 18,⟨⟨18,19⟩,false,32768000⟩],[F 0 21]⟩,⟨39321600,[T 0 19,⟨⟨19,20⟩,false,36044800⟩],[F 0 22]⟩]
def p143 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[T 0 3],[F 0 6]⟩,⟨16384000,[T 0 7],[T 0 10]⟩,⟨19660800,[T 0 10],[T 0 13]⟩,⟨22937600,[T 0 12,T 12 13],[T 0 15]⟩,⟨26214400,[T 0 14,T 14 15],[T 0 17]⟩,⟨29491200,[T 0 16,T 16 17],[F 0 19]⟩,⟨32768000,[T 0 17,T 17 18],[T 0 20]⟩,⟨36044800,[T 0 18,T 18 19],[T 0 21]⟩,⟨39321600,[T 0 20],[T 0 22]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowsG8 : ∀ j : Fin 16, GoodRow grid table 0 21 (128 + j.val)
  | ⟨0, _⟩ => checked_row grid table 0 21 128 ⟨1310720000,⟨-96480000,60000⟩,⟨-1310720000,-1307100000⟩,⟨-4200,27713000⟩,⟨-2255400,23387000⟩,⟨-91750400,-50694400⟩,⟨0,0⟩⟩ rfl p128 (by decide +kernel)
  | ⟨1, _⟩ => checked_row grid table 0 21 129 ⟨1310720000,⟨-192380000,-96360000⟩,⟨-1307220000,-1296460000⟩,⟨2569600,31970400⟩,⟨-4505200,21203000⟩,⟨-91750400,-51007200⟩,⟨0,0⟩⟩ rfl p129 (by decide +kernel)
  | ⟨2, _⟩ => checked_row grid table 0 21 130 ⟨1310720000,⟨-287240000,-192260000⟩,⟨-1296580000,-1278800000⟩,⟨5136000,36152200⟩,⟨-6753600,19006400⟩,⟨-91750400,-51289600⟩,⟨0,0⟩⟩ rfl p130 (by decide +kernel)
  | ⟨3, _⟩ => checked_row grid table 0 21 131 ⟨1310720000,⟨-380540000,-287120000⟩,⟨-1278920000,-1254220000⟩,⟨7690400,40247200⟩,⟨-8996400,16797200⟩,⟨-91750400,-51540000⟩,⟨0,0⟩⟩ rfl p131 (by decide +kernel)
  | ⟨4, _⟩ => checked_row grid table 0 21 132 ⟨1310720000,⟨-471780000,-380420000⟩,⟨-1254340000,-1222820000⟩,⟨10225600,44244200⟩,⟨-11235000,14578200⟩,⟨-91750400,-51760000⟩,⟨0,0⟩⟩ rfl p132 (by decide +kernel)
  | ⟨5, _⟩ => checked_row grid table 0 21 133 ⟨1310720000,⟨-560460000,-471660000⟩,⟨-1222940000,-1184800000⟩,⟨12736000,48134800⟩,⟨-13466600,12350800⟩,⟨-91750400,-51858400⟩,⟨0,0⟩⟩ rfl p133 (by decide +kernel)
  | ⟨6, _⟩ => checked_row grid table 0 21 134 ⟨1310720000,⟨-646100000,-560340000⟩,⟨-1184920000,-1140380000⟩,⟨15216800,51909200⟩,⟨-15689800,10116400⟩,⟨-91750400,-51654400⟩,⟨0,0⟩⟩ rfl p134 (by decide +kernel)
  | ⟨7, _⟩ => checked_row grid table 0 21 135 ⟨1310720000,⟨-728240000,-645980000⟩,⟨-1140500000,-1089760000⟩,⟨17660000,55559000⟩,⟨-17903200,7875000⟩,⟨-91750400,-51418400⟩,⟨0,0⟩⟩ rfl p135 (by decide +kernel)
  | ⟨8, _⟩ => checked_row grid table 0 21 136 ⟨1310720000,⟨-806440000,-728120000⟩,⟨-1089880000,-1033240000⟩,⟨20060800,59075800⟩,⟨-20106800,5629400⟩,⟨-91750400,-51152000⟩,⟨0,0⟩⟩ rfl p136 (by decide +kernel)
  | ⟨9, _⟩ => checked_row grid table 0 21 137 ⟨1310720000,⟨-880280000,-806320000⟩,⟨-1033360000,-971100000⟩,⟨22413600,62448400⟩,⟨-22296400,3381000⟩,⟨-91750400,-50854400⟩,⟨0,0⟩⟩ rfl p137 (by decide +kernel)
  | ⟨10, _⟩ => checked_row grid table 0 21 138 ⟨1310720000,⟨-949340000,-880160000⟩,⟨-971220000,-903720000⟩,⟨24712000,65672600⟩,⟨-24474800,1129800⟩,⟨-91750400,-50527200⟩,⟨0,0⟩⟩ rfl p138 (by decide +kernel)
  | ⟨11, _⟩ => checked_row grid table 0 21 139 ⟨1310720000,⟨-1013260000,-949220000⟩,⟨-903840000,-831440000⟩,⟨26951200,68737200⟩,⟨-26637800,-640800⟩,⟨-91747600,-50168800⟩,⟨0,0⟩⟩ rfl p139 (by decide +kernel)
  | ⟨12, _⟩ => checked_row grid table 0 21 140 ⟨1310720000,⟨-1071680000,-1013140000⟩,⟨-831560000,-754660000⟩,⟨29124800,71636600⟩,⟨-28784000,-1927200⟩,⟨-91691600,-49780000⟩,⟨0,0⟩⟩ rfl p140 (by decide +kernel)
  | ⟨13, _⟩ => checked_row grid table 0 21 141 ⟨1310720000,⟨-1124300000,-1071560000⟩,⟨-754780000,-673780000⟩,⟨31228800,74363800⟩,⟨-30913400,-3212000⟩,⟨-91581000,-49361600⟩,⟨0,0⟩⟩ rfl p141 (by decide +kernel)
  | ⟨14, _⟩ => checked_row grid table 0 21 142 ⟨1310720000,⟨-1170820000,-1124180000⟩,⟨-673900000,-589240000⟩,⟨33257600,76910400⟩,⟨-33024600,-4495200⟩,⟨-91415800,-48912800⟩,⟨0,0⟩⟩ rfl p142 (by decide +kernel)
  | ⟨15, _⟩ => checked_row grid table 0 21 143 ⟨1310720000,⟨-1211000000,-1170700000⟩,⟨-589360000,-501520000⟩,⟨35206400,79273600⟩,⟨-35114800,-5776000⟩,⟨-91194600,-48435200⟩,⟨0,0⟩⟩ rfl p143 (by decide +kernel)
  | ⟨_ + 16, h⟩ => absurd h (by omega)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
theorem boundsG8 : ∀ j : Fin 16, ∀ k : Fin 32, mass k (128 + j.val) ≤ table.lower (128 + j.val) (projectionRange grid (128 + j.val) (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def p144 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[T 0 3],[F 0 6]⟩,⟨16384000,[T 0 7],[T 0 10]⟩,⟨19660800,[T 0 10],[T 0 13]⟩,⟨22937600,[T 0 12,T 12 13],[T 0 15]⟩,⟨26214400,[T 0 14,T 14 15],[T 0 17]⟩,⟨29491200,[T 0 16,T 16 17],[T 0 19]⟩,⟨32768000,[T 0 17,⟨⟨17,19⟩,false,29491200⟩],[T 0 20]⟩,⟨36044800,[T 0 19,T 19 20],[F 0 22]⟩,⟨39321600,[T 0 20,T 20 21],[F 0 23]⟩]
def p145 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[⟨⟨0,3⟩,false,9830400⟩],[F 0 6]⟩,⟨16384000,[T 0 7],[T 0 10]⟩,⟨19660800,[T 0 10],[T 0 13]⟩,⟨22937600,[T 0 12,T 12 13],[T 0 15]⟩,⟨26214400,[T 0 14,T 14 15],[T 0 17]⟩,⟨29491200,[T 0 16,T 16 17],[T 0 19]⟩,⟨32768000,[T 0 17,T 17 18],[T 0 20]⟩,⟨36044800,[T 0 19,T 19 20],[T 0 22]⟩,⟨39321600,[T 0 20,T 20 21],[T 0 23]⟩]
def p146 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[T 0 2],[T 0 5,T 5 6]⟩,⟨16384000,[T 0 7],[T 0 10,F 10 11]⟩,⟨19660800,[T 0 10],[T 0 13]⟩,⟨22937600,[T 0 12],[F 0 16]⟩,⟨26214400,[T 0 14,T 14 15],[T 0 17]⟩,⟨29491200,[T 0 16],[T 0 19]⟩,⟨32768000,[T 0 18],[F 0 21]⟩,⟨36044800,[T 0 19,T 19 20],[T 0 22]⟩,⟨39321600,[T 0 20,T 20 21],[T 0 23]⟩]
def p147 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[T 0 2],[T 0 5,T 5 6]⟩,⟨16384000,[T 0 7],[T 0 10,T 10 11]⟩,⟨19660800,[T 0 10],[T 0 13,T 13 14]⟩,⟨22937600,[T 0 12],[F 0 16]⟩,⟨26214400,[T 0 14],[F 0 18]⟩,⟨29491200,[T 0 16],[T 0 19]⟩,⟨32768000,[T 0 18],[T 0 21]⟩,⟨36044800,[T 0 19],[T 0 22]⟩,⟨39321600,[T 0 20,T 20 21],[T 0 23]⟩]
def p148 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[T 0 2],[T 0 5,T 5 6]⟩,⟨16384000,[T 0 6],[T 0 10,T 10 11]⟩,⟨19660800,[T 0 10],[T 0 13,T 13 14]⟩,⟨22937600,[T 0 12],[T 0 16]⟩,⟨26214400,[T 0 14],[T 0 18]⟩,⟨29491200,[T 0 16],[T 0 19,T 19 20]⟩,⟨32768000,[T 0 18],[T 0 21]⟩,⟨36044800,[T 0 19],[T 0 22]⟩,⟨39321600,[T 0 20],[T 0 23,F 23 24]⟩]
def p149 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[T 0 1],[T 0 4,T 4 5,T 5 6]⟩,⟨16384000,[T 0 6],[T 0 10,T 10 11]⟩,⟨19660800,[T 0 9],[T 0 13,T 13 14]⟩,⟨22937600,[T 0 12],[F 0 16]⟩,⟨26214400,[T 0 14],[F 0 18]⟩,⟨29491200,[T 0 16],[T 0 19,T 19 20]⟩,⟨32768000,[T 0 17],[T 0 21,F 21 22]⟩,⟨36044800,[T 0 19],[T 0 22,T 22 23]⟩,⟨39321600,[T 0 20],[T 0 23,T 23 24]⟩]
def p150 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[T 0 1],[T 0 4,T 4 5]⟩,⟨16384000,[T 0 6],[F 0 10,T 10 11]⟩,⟨19660800,[T 0 9],[T 0 13,T 13 14]⟩,⟨22937600,[T 0 11],[T 0 15,F 15 17]⟩,⟨26214400,[T 0 13],[T 0 17,F 17 19]⟩,⟨29491200,[T 0 15],[T 0 19,T 19 20]⟩,⟨32768000,[T 0 17],[F 0 21,T 21 22]⟩,⟨36044800,[T 0 18],[T 0 22,T 22 23]⟩,⟨39321600,[T 0 19],[T 0 23,T 23 24]⟩]
def p151 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[⟨⟨0,1⟩,false,9830400⟩],[T 0 3,T 3 4,F 4 5]⟩,⟨16384000,[T 0 5],[T 0 9,F 9 11]⟩,⟨19660800,[T 0 8],[F 0 13,T 13 14]⟩,⟨22937600,[T 0 11],[T 0 15,F 15 17]⟩,⟨26214400,[T 0 13],[T 0 17,F 17 19]⟩,⟨29491200,[T 0 15],[T 0 19,T 19 20,F 20 21]⟩,⟨32768000,[T 0 16],[T 0 20,T 20 22]⟩,⟨36044800,[T 0 17],[F 0 22,T 22 23,F 23 24]⟩,⟨39321600,[T 0 19],[T 0 23,F 23 25]⟩]
def p152 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[F 0 2,T 2 3,F 3 4]⟩,⟨16384000,[T 0 5],[T 0 9,F 9 11]⟩,⟨19660800,[T 0 8],[T 0 12,T 12 14]⟩,⟨22937600,[T 0 10],[F 0 15,F 15 17]⟩,⟨26214400,[T 0 12],[F 0 17,F 17 19]⟩,⟨29491200,[T 0 14],[F 0 19,F 19 21]⟩,⟨32768000,[T 0 15],[T 0 20,T 20 22]⟩,⟨36044800,[T 0 17],[F 0 22,F 22 24]⟩,⟨39321600,[T 0 18],[F 0 23,F 23 25]⟩]
def p153 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[F 0 1,F 1 2,F 2 3]⟩,⟨16384000,[T 0 4],[F 0 9,T 9 10,F 10 11]⟩,⟨19660800,[T 0 7],[T 0 12,F 12 14]⟩,⟨22937600,[T 0 10],[F 0 15,F 15 17]⟩,⟨26214400,[T 0 12],[F 0 17,F 17 19]⟩,⟨29491200,[T 0 13],[T 0 18,F 18 21]⟩,⟨32768000,[T 0 15],[F 0 20,T 20 22,F 22 23]⟩,⟨36044800,[T 0 16],[T 0 21,F 21 24]⟩,⟨39321600,[T 0 17],[F 0 23,F 23 25]⟩]
def p154 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[T 0 4],[T 0 8,F 8 10,F 10 11]⟩,⟨19660800,[T 0 7],[F 0 12,F 12 14]⟩,⟨22937600,[T 0 9],[T 0 14,T 14 16,F 16 17]⟩,⟨26214400,[T 0 11],[T 0 16,F 16 19]⟩,⟨29491200,[T 0 13],[F 0 18,F 18 21]⟩,⟨32768000,[T 0 14],[F 0 20,T 20 22,F 22 23]⟩,⟨36044800,[T 0 15],[F 0 21,F 21 24]⟩,⟨39321600,[T 0 16],[F 0 22,F 22 25,F 25 26]⟩]
def p155 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[T 0 3],[F 0 8,F 8 10]⟩,⟨19660800,[T 0 6],[F 0 11,T 11 13,F 13 14]⟩,⟨22937600,[T 0 8],[F 0 14,T 14 16,F 16 17]⟩,⟨26214400,[T 0 10],[F 0 16,F 16 19]⟩,⟨29491200,[T 0 12],[F 0 18,T 18 20,F 20 21]⟩,⟨32768000,[T 0 13],[F 0 19,F 19 22,F 22 23]⟩,⟨36044800,[T 0 15],[F 0 21,F 21 24,F 24 25]⟩,⟨39321600,[T 0 16],[F 0 22,F 22 25,F 25 26]⟩]
def p156 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[T 0 3],[F 0 7,F 7 9,F 9 10]⟩,⟨19660800,[T 0 6],[F 0 11,F 11 13,F 13 14]⟩,⟨22937600,[T 0 8],[F 0 13,F 13 16,F 16 17]⟩,⟨26214400,[T 0 10],[F 0 15,F 15 18,F 18 19]⟩,⟨29491200,[T 0 11],[F 0 17,F 17 20,F 20 21]⟩,⟨32768000,[T 0 12],[F 0 19,F 19 22,F 22 23]⟩,⟨36044800,[T 0 14],[F 0 20,F 20 23,F 23 24,F 24 25]⟩,⟨39321600,[T 0 15],[F 0 21,F 21 25,F 25 26]⟩]
def p157 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[T 0 2],[F 0 7,F 7 9,F 9 10]⟩,⟨19660800,[T 0 5],[F 0 10,F 10 13,F 13 14]⟩,⟨22937600,[T 0 7],[F 0 13,F 13 16,F 16 17]⟩,⟨26214400,[T 0 9],[F 0 15,F 15 18,F 18 19]⟩,⟨29491200,[T 0 10],[F 0 17,F 17 20,F 20 21]⟩,⟨32768000,[T 0 12],[F 0 18,F 18 22,F 22 23]⟩,⟨36044800,[T 0 13],[F 0 20,F 20 23,F 23 24,F 24 25]⟩,⟨39321600,[T 0 14],[F 0 21,F 21 25,F 25 26]⟩]
def p158 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[⟨⟨0,2⟩,false,13107200⟩],[F 0 6,F 6 8,F 8 9]⟩,⟨19660800,[T 0 4],[F 0 10,F 10 12,F 12 13]⟩,⟨22937600,[T 0 6],[F 0 12,F 12 15,F 15 16,F 16 17]⟩,⟨26214400,[T 0 8],[F 0 14,F 14 17,F 17 18,F 18 19]⟩,⟨29491200,[T 0 9],[F 0 16,F 16 19,F 19 21]⟩,⟨32768000,[T 0 11],[F 0 17,F 17 21,F 21 22,F 22 23]⟩,⟨36044800,[T 0 12],[F 0 19,F 19 23,F 23 24,F 24 25]⟩,⟨39321600,[T 0 13],[F 0 20,F 20 24,F 24 26]⟩]
def p159 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[⟨⟨0,1⟩,false,13107200⟩],[F 0 5,F 5 7,F 7 8]⟩,⟨19660800,[⟨⟨0,4⟩,false,16384000⟩],[F 0 9,F 9 11,F 11 12,F 12 13]⟩,⟨22937600,[⟨⟨0,6⟩,false,19660800⟩],[F 0 11,F 11 14,F 14 15,F 15 16]⟩,⟨26214400,[T 0 7],[F 0 13,F 13 17,F 17 18,F 18 19]⟩,⟨29491200,[T 0 9],[F 0 15,F 15 19,F 19 20,F 20 21]⟩,⟨32768000,[T 0 10],[F 0 17,F 17 21,F 21 22,F 22 23]⟩,⟨36044800,[T 0 11],[F 0 18,F 18 22,F 22 24,F 24 25]⟩,⟨39321600,[T 0 12],[F 0 19,F 19 23,F 23 25,F 25 26]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowsG9 : ∀ j : Fin 16, GoodRow grid table 0 21 (144 + j.val)
  | ⟨0, _⟩ => checked_row grid table 0 21 144 ⟨1310720000,⟨-1244620000,-1210880000⟩,⟨-501640000,-411080000⟩,⟨37069600,81445000⟩,⟨-37184000,-7052800⟩,⟨-90918800,-47928000⟩,⟨0,0⟩⟩ rfl p144 (by decide +kernel)
  | ⟨1, _⟩ => checked_row grid table 0 21 145 ⟨1310720000,⟨-1271480000,-1244500000⟩,⟨-411200000,-318400000⟩,⟨38844000,83420400⟩,⟨-39232200,-8325600⟩,⟨-90588400,-47392000⟩,⟨0,0⟩⟩ rfl p145 (by decide +kernel)
  | ⟨2, _⟩ => checked_row grid table 0 21 146 ⟨1310720000,⟨-1291480000,-1271360000⟩,⟨-318520000,-224020000⟩,⟨40525600,85194200⟩,⟨-41255200,-9593600⟩,⟨-90203400,-46828000⟩,⟨0,0⟩⟩ rfl p146 (by decide +kernel)
  | ⟨3, _⟩ => checked_row grid table 0 21 147 ⟨1310720000,⟨-1304460000,-1291360000⟩,⟨-224140000,-128400000⟩,⟨42108800,86763600⟩,⟨-43254400,-10856000⟩,⟨-89765200,-46235200⟩,⟨0,0⟩⟩ rfl p147 (by decide +kernel)
  | ⟨4, _⟩ => checked_row grid table 0 21 148 ⟨1310720000,⟨-1310380000,-1304340000⟩,⟨-128520000,-32100000⟩,⟨43590400,88123000⟩,⟨-45227000,-12111200⟩,⟨-89271000,-45615200⟩,⟨0,0⟩⟩ rfl p148 (by decide +kernel)
  | ⟨5, _⟩ => checked_row grid table 0 21 149 ⟨1310720000,⟨-1310720000,-1309080000⟩,⟨-32220000,64360000⟩,⟨44967200,89271000⟩,⟨-47173000,-13359200⟩,⟨-88723600,-44967200⟩,⟨0,0⟩⟩ rfl p149 (by decide +kernel)
  | ⟨6, _⟩ => checked_row grid table 0 21 150 ⟨1310720000,⟨-1309200000,-1300800000⟩,⟨64240000,160500000⟩,⟨46235200,90203400⟩,⟨-49089600,-14600000⟩,⟨-88123000,-44292000⟩,⟨0,0⟩⟩ rfl p150 (by decide +kernel)
  | ⟨7, _⟩ => checked_row grid table 0 21 151 ⟨1310720000,⟨-1300920000,-1285460000⟩,⟨160380000,255760000⟩,⟨47392000,90918800⟩,⟨-50976800,-15831200⟩,⟨-87469200,-43590400⟩,⟨0,0⟩⟩ rfl p151 (by decide +kernel)
  | ⟨8, _⟩ => checked_row grid table 0 21 152 ⟨1310720000,⟨-1285580000,-1263180000⟩,⟨255640000,349640000⟩,⟨48435200,91415800⟩,⟨-52834600,-17052800⟩,⟨-86763600,-42862400⟩,⟨0,0⟩⟩ rfl p152 (by decide +kernel)
  | ⟨9, _⟩ => checked_row grid table 0 21 153 ⟨1310720000,⟨-1263300000,-1234040000⟩,⟨349520000,441620000⟩,⟨49361600,91691600⟩,⟨-54658800,-18264000⟩,⟨-86004800,-42108800⟩,⟨0,0⟩⟩ rfl p153 (by decide +kernel)
  | ⟨10, _⟩ => checked_row grid table 0 21 154 ⟨1310720000,⟨-1234160000,-1198200000⟩,⟨441500000,531200000⟩,⟨50168800,91750400⟩,⟨-56450800,-19464800⟩,⟨-85194200,-41329600⟩,⟨0,0⟩⟩ rfl p154 (by decide +kernel)
  | ⟨11, _⟩ => checked_row grid table 0 21 155 ⟨1310720000,⟨-1198320000,-1155880000⟩,⟨531080000,617920000⟩,⟨50854400,91750400⟩,⟨-58209200,-20653600⟩,⟨-84333200,-40525600⟩,⟨0,0⟩⟩ rfl p155 (by decide +kernel)
  | ⟨12, _⟩ => checked_row grid table 0 21 156 ⟨1310720000,⟨-1156000000,-1107300000⟩,⟨617800000,701280000⟩,⟨51418400,91750400⟩,⟨-59932600,-21830400⟩,⟨-83420400,-39696800⟩,⟨0,0⟩⟩ rfl p156 (by decide +kernel)
  | ⟨13, _⟩ => checked_row grid table 0 21 157 ⟨1310720000,⟨-1107420000,-1052720000⟩,⟨701160000,780840000⟩,⟨51760000,91750400⟩,⟨-61619600,-22993600⟩,⟨-82457200,-38844000⟩,⟨0,0⟩⟩ rfl p157 (by decide +kernel)
  | ⟨14, _⟩ => checked_row grid table 0 21 158 ⟨1310720000,⟨-1052840000,-992420000⟩,⟨780720000,856180000⟩,⟨51289600,91750400⟩,⟨-63268800,-24142400⟩,⟨-81445000,-37968800⟩,⟨0,0⟩⟩ rfl p158 (by decide +kernel)
  | ⟨15, _⟩ => checked_row grid table 0 21 159 ⟨1310720000,⟨-992540000,-926740000⟩,⟨856060000,926860000⟩,⟨50694400,91750400⟩,⟨-64880200,-25277600⟩,⟨-80383800,-37069600⟩,⟨0,0⟩⟩ rfl p159 (by decide +kernel)
  | ⟨_ + 16, h⟩ => absurd h (by omega)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
theorem boundsG9 : ∀ j : Fin 16, ∀ k : Fin 32, mass k (144 + j.val) ≤ table.lower (144 + j.val) (projectionRange grid (144 + j.val) (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def p160 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[⟨⟨0,1⟩,false,13107200⟩],[F 0 4,F 4 6,F 6 7]⟩,⟨19660800,[T 0 3],[F 0 8,F 8 10,F 10 11,F 11 12]⟩,⟨22937600,[T 0 5],[F 0 10,F 10 13,F 13 15,F 15 16]⟩,⟨26214400,[T 0 6],[F 0 13,F 13 16,F 16 18,F 18 19]⟩,⟨29491200,[T 0 8],[F 0 14,F 14 18,F 18 20,F 20 21]⟩,⟨32768000,[T 0 9],[F 0 16,F 16 20,F 20 22,F 22 23]⟩,⟨36044800,[T 0 10],[F 0 17,F 17 21,F 21 23,F 23 24,F 24 25]⟩,⟨39321600,[T 0 11],[F 0 18,F 18 23,F 23 25,F 25 26]⟩]
def p161 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[F 0 2,F 2 4,F 4 5]⟩,⟨19660800,[T 0 2],[F 0 7,F 7 9,F 9 10,F 10 11]⟩,⟨22937600,[T 0 4],[F 0 9,F 9 12,F 12 14,F 14 15]⟩,⟨26214400,[T 0 5],[F 0 12,F 12 15,F 15 17,F 17 18]⟩,⟨29491200,[T 0 7],[F 0 13,F 13 17,F 17 19,F 19 20,F 20 21]⟩,⟨32768000,[T 0 8],[F 0 15,F 15 19,F 19 21,F 21 22,F 22 23]⟩,⟨36044800,[T 0 9],[F 0 16,F 16 21,F 21 23,F 23 24,F 24 25]⟩,⟨39321600,[T 0 10],[F 0 17,F 17 22,F 22 24,F 24 25,F 25 26]⟩]
def p162 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[⟨⟨0,2⟩,false,16384000⟩],[F 0 6,F 6 8,F 8 9,F 9 10]⟩,⟨22937600,[T 0 3],[F 0 8,F 8 11,F 11 13,F 13 14]⟩,⟨26214400,[⟨⟨0,5⟩,false,22937600⟩],[F 0 10,F 10 14,F 14 16,F 16 17,F 17 18]⟩,⟨29491200,[T 0 6],[F 0 12,F 12 16,F 16 18,F 18 19,F 19 20]⟩,⟨32768000,[T 0 7],[F 0 14,F 14 18,F 18 20,F 20 21,F 21 22]⟩,⟨36044800,[T 0 8],[F 0 15,F 15 20,F 20 22,F 22 23,F 23 24]⟩,⟨39321600,[T 0 8],[F 0 16,F 16 21,F 21 24,F 24 25,F 25 26]⟩]
def p163 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[⟨⟨0,1⟩,false,16384000⟩],[F 0 4,F 4 6,F 6 7,F 7 8,F 8 9]⟩,⟨22937600,[T 0 2],[F 0 7,F 7 10,F 10 12,F 12 13]⟩,⟨26214400,[⟨⟨0,4⟩,false,22937600⟩],[F 0 9,F 9 12,F 12 14,F 14 15,F 15 16,F 16 17]⟩,⟨29491200,[⟨⟨0,5⟩,false,26214400⟩],[F 0 11,F 11 15,F 15 17,F 17 18,F 18 19,F 19 20]⟩,⟨32768000,[⟨⟨0,6⟩,false,29491200⟩],[F 0 12,F 12 16,F 16 19,F 19 21,F 21 22]⟩,⟨36044800,[T 0 6],[F 0 14,F 14 18,F 18 21,F 21 23,F 23 24]⟩,⟨39321600,[T 0 7],[F 0 15,F 15 20,F 20 23,F 23 25,F 25 26]⟩]
def p164 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[F 0 2,F 2 4,F 4 5,F 5 6]⟩,⟨22937600,[⟨⟨0,2⟩,false,19660800⟩],[F 0 6,F 6 8,F 8 10,F 10 11,F 11 12]⟩,⟨26214400,[⟨⟨0,3⟩,false,22937600⟩],[F 0 8,F 8 11,F 11 13,F 13 14,F 14 15,F 15 16]⟩,⟨29491200,[⟨⟨0,4⟩,false,26214400⟩],[F 0 9,F 9 13,F 13 15,F 15 17,F 17 18,F 18 19]⟩,⟨32768000,[⟨⟨0,5⟩,false,29491200⟩],[F 0 11,F 11 15,F 15 18,F 18 20,F 20 21,F 21 22]⟩,⟨36044800,[T 0 5],[F 0 12,F 12 17,F 17 20,F 20 22,F 22 23,F 23 24]⟩,⟨39321600,[T 0 6],[F 0 13,F 13 18,F 18 21,F 21 23,F 23 24,F 24 25,F 25 26]⟩]
def p165 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[⟨⟨0,1⟩,false,19660800⟩],[F 0 4,F 4 6,F 6 7,F 7 8,F 8 9]⟩,⟨26214400,[⟨⟨0,2⟩,false,22937600⟩],[F 0 6,F 6 9,F 9 11,F 11 12,F 12 13,F 13 14,F 14 15]⟩,⟨29491200,[⟨⟨0,3⟩,false,26214400⟩],[F 0 8,F 8 11,F 11 13,F 13 15,F 15 16,F 16 17,F 17 18,F 18 19]⟩,⟨32768000,[T 0 3],[F 0 9,F 9 13,F 13 16,F 16 18,F 18 19,F 19 20,F 20 21,F 21 22]⟩,⟨36044800,[T 0 4],[F 0 10,F 10 14,F 14 17,F 17 19,F 19 21,F 21 22,F 22 23,F 23 24]⟩,⟨39321600,[⟨⟨0,5⟩,false,36044800⟩],[F 0 11,F 11 16,F 16 19,F 19 22,F 22 24,F 24 25,F 25 26]⟩]
def p166 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[F 0 1,F 1 2,F 2 3,F 3 4,F 4 5]⟩,⟨26214400,[⟨⟨0,1⟩,false,22937600⟩],[F 0 4,F 4 6,F 6 7,F 7 8,F 8 9,F 9 10,F 10 11,F 11 12,F 12 13]⟩,⟨29491200,[⟨⟨0,1⟩,false,26214400⟩],[F 0 6,F 6 9,F 9 11,F 11 13,F 13 14,F 14 15,F 15 16,F 16 17,F 17 18]⟩,⟨32768000,[⟨⟨0,2⟩,false,29491200⟩],[F 0 7,F 7 10,F 10 13,F 13 15,F 15 17,F 17 18,F 18 19,F 19 20,F 20 21]⟩,⟨36044800,[⟨⟨0,3⟩,false,32768000⟩],[F 0 8,F 8 12,F 12 15,F 15 17,F 17 19,F 19 21,F 21 22,F 22 23,F 23 24]⟩,⟨39321600,[T 0 3],[F 0 9,F 9 13,F 13 16,F 16 19,F 19 21,F 21 23,F 23 24,F 24 25,F 25 26]⟩]
def p167 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[F 0 1,F 1 2,F 2 3,F 3 4]⟩,⟨29491200,[],[F 0 3,F 3 5,F 5 6,F 6 7,F 7 8,F 8 9,F 9 10,F 10 11,F 11 12,F 12 13,F 13 14,F 14 15,F 15 16,F 16 17]⟩,⟨32768000,[⟨⟨0,1⟩,false,29491200⟩],[F 0 4,F 4 7,F 7 9,F 9 11,F 11 13,F 13 15,F 15 16,F 16 17,F 17 18,F 18 19,F 19 20,F 20 21]⟩,⟨36044800,[⟨⟨0,1⟩,false,32768000⟩],[F 0 6,F 6 9,F 9 11,F 11 13,F 13 15,F 15 17,F 17 19,F 19 20,F 20 21,F 21 22,F 22 23]⟩,⟨39321600,[⟨⟨0,2⟩,false,36044800⟩],[F 0 7,F 7 10,F 10 13,F 13 16,F 16 18,F 18 20,F 20 22,F 22 23,F 23 24,F 24 25,F 25 26]⟩]
def p168 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[],[]⟩,⟨32768000,[],[F 8 9,F 9 10,F 10 11,F 11 12,F 12 13,F 13 14,F 14 15,F 15 16,F 16 17,F 17 18,F 18 19,F 19 20]⟩,⟨36044800,[],[F 0 2,F 2 3,F 3 4,F 4 5,F 5 6,F 6 7,F 7 8,F 8 9,F 9 10,F 10 11,F 11 13,F 13 15,F 15 17,F 17 19,F 19 20,F 20 21,F 21 22,F 22 23]⟩,⟨39321600,[],[F 0 3,F 3 5,F 5 7,F 7 9,F 9 11,F 11 13,F 13 15,F 15 17,F 17 19,F 19 21,F 21 22,F 22 23,F 23 24,F 24 25,F 25 26]⟩]
def p169 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[],[]⟩,⟨32768000,[],[F 12 13,F 13 14,F 14 15,F 15 16,F 16 17,F 17 18,F 18 19,F 19 20]⟩,⟨36044800,[],[F 10 11,F 11 12,F 12 13,F 13 14,F 14 15,F 15 16,F 16 17,F 17 18,F 18 19,F 19 20,F 20 21,F 21 22,F 22 23]⟩,⟨39321600,[],[F 8 9,F 9 10,F 10 11,F 11 12,F 12 14,F 14 16,F 16 18,F 18 20,F 20 22,F 22 23,F 23 24,F 24 25,F 25 26]⟩]
def p170 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[],[]⟩,⟨32768000,[],[F 14 15,F 15 16,F 16 17,F 17 18,F 18 19]⟩,⟨36044800,[],[F 12 13,F 13 14,F 14 15,F 15 16,F 16 17,F 17 18,F 18 19,F 19 20,F 20 21,F 21 22,F 22 23]⟩,⟨39321600,[],[F 11 12,F 12 13,F 13 14,F 14 16,F 16 18,F 18 20,F 20 21,F 21 22,F 22 23,F 23 24,F 24 25,F 25 26]⟩]
def p171 : Array SexticBands.Piece := #[⟨3276800,[T 0 1],[T 0 1]⟩,⟨6553600,[T 0 1],[T 0 2]⟩,⟨9830400,[T 0 1],[T 0 2]⟩,⟨13107200,[T 0 1],[T 0 2]⟩,⟨16384000,[T 0 1],[T 0 2]⟩,⟨19660800,[T 0 1],[T 0 2]⟩,⟨22937600,[T 0 1],[T 0 2]⟩,⟨26214400,[T 0 1],[T 0 2]⟩,⟨29491200,[T 0 1],[T 0 2]⟩,⟨32768000,[T 0 1],[T 0 3]⟩,⟨36044800,[T 0 1],[T 0 3,F 16 17,F 17 18,F 18 19,F 19 20,F 20 21]⟩,⟨39321600,[T 0 1],[T 0 3,F 14 15,F 15 16,F 16 17,F 17 18,F 18 19,F 19 20,F 20 21,F 21 22,F 22 23,F 23 24,F 24 25]⟩]
def p172 : Array SexticBands.Piece := #[⟨3276800,[T 0 3],[T 0 3,T 3 4]⟩,⟨6553600,[T 0 3],[T 0 4]⟩,⟨9830400,[T 0 3],[T 0 5]⟩,⟨13107200,[T 0 3],[T 0 5]⟩,⟨16384000,[T 0 3],[T 0 5]⟩,⟨19660800,[T 0 3],[T 0 6]⟩,⟨22937600,[T 0 3],[T 0 6]⟩,⟨26214400,[T 0 3],[T 0 6]⟩,⟨29491200,[T 0 3],[T 0 6]⟩,⟨32768000,[T 0 3],[T 0 7]⟩,⟨36044800,[T 0 3],[T 0 7]⟩,⟨39321600,[T 0 3],[T 0 7,F 17 18,F 18 19,F 19 20,F 20 21,F 21 22,F 22 23]⟩]
def p173 : Array SexticBands.Piece := #[⟨3276800,[T 0 4],[T 0 4,T 4 5]⟩,⟨6553600,[T 0 4],[T 0 6]⟩,⟨9830400,[T 0 4],[T 0 7]⟩,⟨13107200,[T 0 4],[T 0 7]⟩,⟨16384000,[T 0 4],[T 0 8]⟩,⟨19660800,[T 0 4],[T 0 8]⟩,⟨22937600,[T 0 4],[T 0 9]⟩,⟨26214400,[T 0 4],[T 0 9]⟩,⟨29491200,[T 0 4,T 4 5],[T 0 9]⟩,⟨32768000,[T 0 5,T 5 6],[T 0 9]⟩,⟨36044800,[T 0 5,T 5 6],[T 0 10]⟩,⟨39321600,[T 0 6,T 6 7],[T 0 10]⟩]
def p174 : Array SexticBands.Piece := #[⟨3276800,[T 0 5],[T 0 5,T 5 6]⟩,⟨6553600,[T 0 5],[T 0 7]⟩,⟨9830400,[T 0 5],[T 0 8]⟩,⟨13107200,[T 0 5],[T 0 9]⟩,⟨16384000,[T 0 5],[T 0 10]⟩,⟨19660800,[T 0 5],[T 0 10]⟩,⟨22937600,[T 0 5,T 5 6],[T 0 11]⟩,⟨26214400,[T 0 6,T 6 7],[T 0 11]⟩,⟨29491200,[T 0 6,T 6 7,T 7 8],[T 0 12]⟩,⟨32768000,[T 0 7,T 7 8,T 8 9],[T 0 12]⟩,⟨36044800,[T 0 8,T 8 9],[T 0 12]⟩,⟨39321600,[T 0 8,T 8 9,T 9 10],[T 0 13]⟩]
def p175 : Array SexticBands.Piece := #[⟨3276800,[T 0 5],[T 0 5,T 5 7]⟩,⟨6553600,[T 0 5],[T 0 8]⟩,⟨9830400,[T 0 5],[T 0 9]⟩,⟨13107200,[T 0 5],[T 0 10]⟩,⟨16384000,[T 0 5],[T 0 11]⟩,⟨19660800,[T 0 6,T 6 7],[T 0 12]⟩,⟨22937600,[T 0 7,T 7 8],[T 0 12]⟩,⟨26214400,[T 0 8,T 8 9],[T 0 13]⟩,⟨29491200,[T 0 8,T 8 9,T 9 10],[T 0 14]⟩,⟨32768000,[T 0 9,T 9 10,T 10 11],[T 0 14]⟩,⟨36044800,[T 0 10,T 10 11,T 11 12],[T 0 14]⟩,⟨39321600,[T 0 10,T 10 12,T 12 13],[T 0 15]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowsG10 : ∀ j : Fin 16, GoodRow grid table 0 21 (160 + j.val)
  | ⟨0, _⟩ => checked_row grid table 0 21 160 ⟨1310720000,⟨-926860000,-856060000⟩,⟨926740000,992540000⟩,⟨49977600,91750400⟩,⟨-66453800,-26396800⟩,⟨-79273600,-36148800⟩,⟨0,0⟩⟩ rfl p160 (by decide +kernel)
  | ⟨1, _⟩ => checked_row grid table 0 21 161 ⟨1310720000,⟨-856180000,-780720000⟩,⟨992420000,1052840000⟩,⟨49140800,91644000⟩,⟨-67985400,-27500800⟩,⟨-78115800,-35206400⟩,⟨0,0⟩⟩ rfl p161 (by decide +kernel)
  | ⟨2, _⟩ => checked_row grid table 0 21 162 ⟨1310720000,⟨-780840000,-701160000⟩,⟨1052720000,1107420000⟩,⟨48185600,91312200⟩,⟨-69477800,-28588000⟩,⟨-76910400,-34242400⟩,⟨0,0⟩⟩ rfl p162 (by decide +kernel)
  | ⟨3, _⟩ => checked_row grid table 0 21 163 ⟨1310720000,⟨-701280000,-617800000⟩,⟨1107300000,1156000000⟩,⟨47113600,90760600⟩,⟨-70928200,-29657600⟩,⟨-75660200,-33257600⟩,⟨0,0⟩⟩ rfl p163 (by decide +kernel)
  | ⟨4, _⟩ => checked_row grid table 0 21 164 ⟨1310720000,⟨-617920000,-531080000⟩,⟨1155880000,1198320000⟩,⟨45928800,89990600⟩,⟨-72335200,-30709600⟩,⟨-74363800,-32252800⟩,⟨0,0⟩⟩ rfl p164 (by decide +kernel)
  | ⟨5, _⟩ => checked_row grid table 0 21 165 ⟨1310720000,⟨-531200000,-441500000⟩,⟨1198200000,1234160000⟩,⟨44632800,89003600⟩,⟨-73698800,-31743200⟩,⟨-73021200,-31228800⟩,⟨0,0⟩⟩ rfl p165 (by decide +kernel)
  | ⟨6, _⟩ => checked_row grid table 0 21 166 ⟨1310720000,⟨-441620000,-349520000⟩,⟨1234040000,1263300000⟩,⟨43229600,87803800⟩,⟨-75017600,-32757600⟩,⟨-71636600,-30186400⟩,⟨0,0⟩⟩ rfl p166 (by decide +kernel)
  | ⟨7, _⟩ => checked_row grid table 0 21 167 ⟨1310720000,⟨-349640000,-255640000⟩,⟨1263180000,1285580000⟩,⟨41721600,86391200⟩,⟨-76291600,-33752800⟩,⟨-70208600,-29124800⟩,⟨0,0⟩⟩ rfl p167 (by decide +kernel)
  | ⟨8, _⟩ => checked_row grid table 0 21 168 ⟨1310720000,⟨-255760000,-160380000⟩,⟨1285460000,1300920000⟩,⟨40114400,84770000⟩,⟨-77519400,-34727200⟩,⟨-68737200,-28046400⟩,⟨0,0⟩⟩ rfl p168 (by decide +kernel)
  | ⟨9, _⟩ => checked_row grid table 0 21 169 ⟨1310720000,⟨-160500000,-64240000⟩,⟨1300800000,1309200000⟩,⟨38409600,82944400⟩,⟨-78701000,-35680000⟩,⟨-67225200,-26951200⟩,⟨0,0⟩⟩ rfl p169 (by decide +kernel)
  | ⟨10, _⟩ => checked_row grid table 0 21 170 ⟨1310720000,⟨-64360000,32220000⟩,⟨1309080000,1310720000⟩,⟨36612000,80920000⟩,⟨-79835000,-36612000⟩,⟨-65672600,-25839200⟩,⟨0,0⟩⟩ rfl p170 (by decide +kernel)
  | ⟨11, _⟩ => checked_row grid table 0 21 171 ⟨1310720000,⟨32100000,128520000⟩,⟨1304340000,1310380000⟩,⟨34727200,78701000⟩,⟨-80920000,-37522400⟩,⟨-64079400,-24712000⟩,⟨0,0⟩⟩ rfl p171 (by decide +kernel)
  | ⟨12, _⟩ => checked_row grid table 0 21 172 ⟨1310720000,⟨128400000,224140000⟩,⟨1291360000,1304460000⟩,⟨32757600,76291600⟩,⟨-81957400,-38409600⟩,⟨-62448400,-23569600⟩,⟨0,0⟩⟩ rfl p172 (by decide +kernel)
  | ⟨13, _⟩ => checked_row grid table 0 21 173 ⟨1310720000,⟨224020000,318520000⟩,⟨1271360000,1291480000⟩,⟨30709600,73698800⟩,⟨-82944400,-39273600⟩,⟨-60781000,-22413600⟩,⟨0,0⟩⟩ rfl p173 (by decide +kernel)
  | ⟨14, _⟩ => checked_row grid table 0 21 174 ⟨1310720000,⟨318400000,411200000⟩,⟨1244500000,1271480000⟩,⟨28588000,70928200⟩,⟨-83882400,-40114400⟩,⟨-59075800,-21243200⟩,⟨0,0⟩⟩ rfl p174 (by decide +kernel)
  | ⟨15, _⟩ => checked_row grid table 0 21 175 ⟨1310720000,⟨411080000,501640000⟩,⟨1210880000,1244620000⟩,⟨26396800,67985400⟩,⟨-84770000,-40930400⟩,⟨-57334200,-20060800⟩,⟨0,0⟩⟩ rfl p175 (by decide +kernel)
  | ⟨_ + 16, h⟩ => absurd h (by omega)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
theorem boundsG10 : ∀ j : Fin 16, ∀ k : Fin 32, mass k (160 + j.val) ≤ table.lower (160 + j.val) (projectionRange grid (160 + j.val) (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def p176 : Array SexticBands.Piece := #[⟨3276800,[T 0 6],[T 0 6,T 6 7,T 7 8]⟩,⟨6553600,[T 0 6],[T 0 9]⟩,⟨9830400,[T 0 6],[T 0 11]⟩,⟨13107200,[T 0 6],[T 0 12]⟩,⟨16384000,[T 0 6,T 6 7],[T 0 13]⟩,⟨19660800,[T 0 7,T 7 8],[T 0 13]⟩,⟨22937600,[T 0 8,T 8 9,T 9 10],[T 0 14]⟩,⟨26214400,[T 0 9,T 9 10,T 10 11],[T 0 15]⟩,⟨29491200,[T 0 10,T 10 11,T 11 12],[T 0 15]⟩,⟨32768000,[T 0 11,T 11 13,T 13 14],[T 0 16]⟩,⟨36044800,[T 0 11,T 11 13,T 13 14],[T 0 16]⟩,⟨39321600,[T 0 12,T 12 14],[T 0 17]⟩]
def p177 : Array SexticBands.Piece := #[⟨3276800,[T 0 6],[T 0 6,T 6 8,T 8 9]⟩,⟨6553600,[T 0 6],[T 0 10]⟩,⟨9830400,[T 0 6],[T 0 12]⟩,⟨13107200,[T 0 6],[T 0 13]⟩,⟨16384000,[T 0 7,T 7 8],[T 0 14]⟩,⟨19660800,[T 0 8,T 8 9,T 9 10],[T 0 15]⟩,⟨22937600,[T 0 9,T 9 11],[T 0 16]⟩,⟨26214400,[T 0 10,T 10 12,T 12 13],[T 0 16]⟩,⟨29491200,[T 0 11,T 11 13,T 13 14],[T 0 17]⟩,⟨32768000,[T 0 12,T 12 14,T 14 15],[T 0 18]⟩,⟨36044800,[T 0 13,T 13 15,T 15 16],[T 0 18]⟩,⟨39321600,[T 0 14,T 14 16],[T 0 19]⟩]
def p178 : Array SexticBands.Piece := #[⟨3276800,[T 0 6],[T 0 6,T 6 8,T 8 9]⟩,⟨6553600,[T 0 6],[T 0 10,T 10 11]⟩,⟨9830400,[T 0 6],[T 0 12]⟩,⟨13107200,[T 0 6,T 6 7],[T 0 14]⟩,⟨16384000,[T 0 8,T 8 9],[T 0 15]⟩,⟨19660800,[T 0 9,T 9 10,T 10 11],[T 0 16]⟩,⟨22937600,[T 0 11,T 11 12,T 12 13],[T 0 17]⟩,⟨26214400,[T 0 12,T 12 13,T 13 14],[T 0 18]⟩,⟨29491200,[T 0 13,T 13 15,T 15 16],[T 0 18]⟩,⟨32768000,[T 0 13,T 13 15,T 15 16,T 16 17],[T 0 19]⟩,⟨36044800,[T 0 14,T 14 16,T 16 17],[T 0 20]⟩,⟨39321600,[T 0 15,T 15 17,T 17 18],[T 0 20]⟩]
def p179 : Array SexticBands.Piece := #[⟨3276800,[T 0 6],[T 0 6,T 6 9,T 9 10]⟩,⟨6553600,[T 0 6],[T 0 11,T 11 12]⟩,⟨9830400,[T 0 6],[T 0 13]⟩,⟨13107200,[T 0 7],[T 0 15]⟩,⟨16384000,[T 0 9,T 9 10],[T 0 16]⟩,⟨19660800,[T 0 10,T 10 11,T 11 12],[T 0 17]⟩,⟨22937600,[T 0 11,T 11 13,T 13 14],[T 0 18]⟩,⟨26214400,[T 0 13,T 13 15],[T 0 19]⟩,⟨29491200,[T 0 14,T 14 16,T 16 17],[T 0 20]⟩,⟨32768000,[T 0 15,T 15 17,T 17 18],[T 0 20]⟩,⟨36044800,[T 0 15,T 15 18,T 18 19],[T 0 21]⟩,⟨39321600,[T 0 16,T 16 19],[T 0 22]⟩]
def p180 : Array SexticBands.Piece := #[⟨3276800,[T 0 6],[T 0 6,T 6 9,T 9 10]⟩,⟨6553600,[T 0 6],[T 0 11,T 11 12]⟩,⟨9830400,[T 0 6],[T 0 14]⟩,⟨13107200,[T 0 7,T 7 8],[T 0 15]⟩,⟨16384000,[T 0 9,T 9 10,T 10 11],[T 0 17]⟩,⟨19660800,[T 0 11,T 11 12,T 12 13],[T 0 18]⟩,⟨22937600,[T 0 12,T 12 14,T 14 15],[T 0 19]⟩,⟨26214400,[T 0 14,T 14 16],[T 0 20]⟩,⟨29491200,[T 0 15,T 15 17,T 17 18],[T 0 21]⟩,⟨32768000,[T 0 16,T 16 18,T 18 19],[T 0 22]⟩,⟨36044800,[T 0 17,T 17 19,T 19 20],[T 0 22]⟩,⟨39321600,[T 0 17,T 17 20],[T 0 23]⟩]
def p181 : Array SexticBands.Piece := #[⟨3276800,[T 0 5],[T 0 5,T 5 9,T 9 10,T 10 11]⟩,⟨6553600,[T 0 5],[T 0 12,T 12 13]⟩,⟨9830400,[T 0 6],[T 0 14,T 14 15]⟩,⟨13107200,[T 0 8,T 8 9],[T 0 16]⟩,⟨16384000,[T 0 10,T 10 11],[T 0 18]⟩,⟨19660800,[T 0 12,T 12 13],[T 0 19]⟩,⟨22937600,[T 0 13,T 13 15],[T 0 20]⟩,⟨26214400,[T 0 14,T 14 16,T 16 17],[T 0 21]⟩,⟨29491200,[T 0 16,T 16 18,T 18 19],[T 0 22]⟩,⟨32768000,[T 0 17,T 17 19,T 19 20],[T 0 23]⟩,⟨36044800,[T 0 18,T 18 20,T 20 21],[T 0 23]⟩,⟨39321600,[T 0 18,T 18 21,T 21 22],[T 0 24]⟩]
def p182 : Array SexticBands.Piece := #[⟨3276800,[T 0 5],[T 0 5,T 5 9,T 9 11]⟩,⟨6553600,[T 0 5],[T 0 12,T 12 14]⟩,⟨9830400,[T 0 6],[T 0 15]⟩,⟨13107200,[T 0 8,T 8 9],[T 0 17]⟩,⟨16384000,[T 0 11,T 11 12],[T 0 18]⟩,⟨19660800,[T 0 12,T 12 13,T 13 14],[T 0 20]⟩,⟨22937600,[T 0 14,T 14 15,T 15 16],[T 0 21]⟩,⟨26214400,[T 0 15,T 15 17,T 17 18],[T 0 22]⟩,⟨29491200,[T 0 16,T 16 18,T 18 19],[T 0 23]⟩,⟨32768000,[T 0 17,T 17 20,T 20 21],[T 0 24]⟩,⟨36044800,[T 0 18,T 18 21,T 21 22],[T 0 24]⟩,⟨39321600,[T 0 19,T 19 22,T 22 23],[T 0 25]⟩]
def p183 : Array SexticBands.Piece := #[⟨3276800,[T 0 4],[T 0 4,T 4 9,T 9 11,T 11 12]⟩,⟨6553600,[T 0 4],[T 0 12,T 12 14]⟩,⟨9830400,[T 0 6],[T 0 15,T 15 16]⟩,⟨13107200,[T 0 9],[T 0 17]⟩,⟨16384000,[T 0 11,T 11 12],[T 0 19]⟩,⟨19660800,[T 0 13,T 13 14],[T 0 20]⟩,⟨22937600,[T 0 14,T 14 16],[T 0 21]⟩,⟨26214400,[T 0 16,T 16 18],[T 0 23]⟩,⟨29491200,[T 0 17,T 17 19,T 19 20],[T 0 24]⟩,⟨32768000,[T 0 18,T 18 20,T 20 21],[T 0 24]⟩,⟨36044800,[T 0 19,T 19 21,T 21 22,T 22 23],[T 0 25]⟩,⟨39321600,[T 0 20,T 20 23,T 23 24],[T 0 26]⟩]
def p184 : Array SexticBands.Piece := #[⟨3276800,[T 0 3],[F 0 6,T 6 10,T 10 12]⟩,⟨6553600,[T 0 3],[T 0 12,T 12 14,T 14 15]⟩,⟨9830400,[T 0 6,T 6 7],[T 0 15,T 15 17]⟩,⟨13107200,[T 0 9,T 9 10],[T 0 18]⟩,⟨16384000,[T 0 11,T 11 12],[T 0 19]⟩,⟨19660800,[T 0 13,T 13 14,T 14 15],[T 0 21]⟩,⟨22937600,[T 0 15,T 15 16,T 16 17],[T 0 22]⟩,⟨26214400,[T 0 16,T 16 18],[T 0 23]⟩,⟨29491200,[T 0 18,T 18 20],[T 0 24]⟩,⟨32768000,[T 0 19,T 19 21],[T 0 25]⟩,⟨36044800,[T 0 20,T 20 22,T 22 23],[T 0 26]⟩,⟨39321600,[T 0 21,T 21 23,T 23 24],[T 0 27]⟩]
def p185 : Array SexticBands.Piece := #[⟨3276800,[T 0 2],[F 0 8,T 8 11,T 11 12]⟩,⟨6553600,[T 0 3],[T 0 12,T 12 15]⟩,⟨9830400,[T 0 7],[T 0 16,T 16 17]⟩,⟨13107200,[T 0 9,T 9 10],[T 0 18,T 18 19]⟩,⟨16384000,[T 0 12],[T 0 20]⟩,⟨19660800,[T 0 14,T 14 15],[T 0 21]⟩,⟨22937600,[T 0 15,T 15 16,T 16 17],[T 0 22]⟩,⟨26214400,[T 0 17,T 17 18],[T 0 24]⟩,⟨29491200,[T 0 18,T 18 20],[T 0 25]⟩,⟨32768000,[T 0 19,T 19 21,T 21 22],[T 0 26]⟩,⟨36044800,[T 0 21,T 21 23],[T 0 27]⟩,⟨39321600,[T 0 22,T 22 24],[T 0 28]⟩]
def p186 : Array SexticBands.Piece := #[⟨3276800,[],[T 1 5,T 5 9,T 9 11,T 11 12,T 12 13]⟩,⟨6553600,[T 0 3],[T 0 12,T 12 15,T 15 16]⟩,⟨9830400,[T 0 7],[T 0 16,T 16 18]⟩,⟨13107200,[T 0 10],[T 0 18,T 18 19,T 19 20]⟩,⟨16384000,[T 0 12,T 12 13],[T 0 20,T 20 21]⟩,⟨19660800,[T 0 14,T 14 15],[T 0 21,T 21 22]⟩,⟨22937600,[T 0 16,T 16 17],[T 0 23]⟩,⟨26214400,[T 0 17,T 17 18,T 18 19],[T 0 24]⟩,⟨29491200,[T 0 19,T 19 20],[T 0 25]⟩,⟨32768000,[T 0 20,T 20 21,T 21 22],[T 0 26]⟩,⟨36044800,[T 0 21,T 21 23],[T 0 27]⟩,⟨39321600,[T 0 22,T 22 24],[T 0 28]⟩]
def p187 : Array SexticBands.Piece := #[⟨3276800,[],[T 1 4,F 4 10,T 10 12]⟩,⟨6553600,[T 0 3],[F 0 13,T 13 15,T 15 16]⟩,⟨9830400,[T 0 7],[T 0 15,T 15 18]⟩,⟨13107200,[T 0 10],[T 0 18,T 18 20]⟩,⟨16384000,[T 0 12],[T 0 20,T 20 21]⟩,⟨19660800,[T 0 14,T 14 15],[T 0 22,T 22 23]⟩,⟨22937600,[T 0 16,T 16 17],[T 0 23,T 23 24]⟩,⟨26214400,[T 0 17,T 17 18],[T 0 24,T 24 25]⟩,⟨29491200,[T 0 19,T 19 20],[T 0 25,T 25 26]⟩,⟨32768000,[T 0 20,T 20 21],[T 0 26,T 26 27]⟩,⟨36044800,[T 0 21,T 21 22,T 22 23],[T 0 27]⟩,⟨39321600,[T 0 22,T 22 24],[T 0 28]⟩]
def p188 : Array SexticBands.Piece := #[⟨3276800,[],[F 2 11,T 11 12]⟩,⟨6553600,[T 0 3],[F 0 13,T 13 15,T 15 16]⟩,⟨9830400,[T 0 7],[F 0 16,T 16 18,T 18 19]⟩,⟨13107200,[T 0 9,T 9 10],[T 0 18,T 18 20]⟩,⟨16384000,[T 0 12],[T 0 20,T 20 22]⟩,⟨19660800,[T 0 14],[T 0 21,T 21 23]⟩,⟨22937600,[T 0 16],[T 0 23,T 23 24]⟩,⟨26214400,[T 0 17,T 17 18],[T 0 24,T 24 25]⟩,⟨29491200,[T 0 19,T 19 20],[T 0 25,T 25 26]⟩,⟨32768000,[T 0 20,T 20 21],[T 0 27]⟩,⟨36044800,[T 0 21,T 21 22],[T 0 28]⟩,⟨39321600,[T 0 22,T 22 24],[T 0 29]⟩]
def p189 : Array SexticBands.Piece := #[⟨3276800,[],[F 2 12]⟩,⟨6553600,[T 0 3],[F 0 14,T 14 16]⟩,⟨9830400,[T 0 6],[F 0 16,T 16 18,T 18 19]⟩,⟨13107200,[T 0 9],[F 0 18,T 18 20,T 20 21]⟩,⟨16384000,[T 0 12],[T 0 20,T 20 22]⟩,⟨19660800,[T 0 14],[F 0 22,T 22 24]⟩,⟨22937600,[T 0 16],[T 0 23,T 23 25]⟩,⟨26214400,[T 0 17,T 17 18],[T 0 24,T 24 26]⟩,⟨29491200,[T 0 19],[T 0 25,T 25 27]⟩,⟨32768000,[T 0 20,T 20 21],[T 0 27,T 27 28]⟩,⟨36044800,[T 0 21,T 21 22],[T 0 28,T 28 29]⟩,⟨39321600,[T 0 23],[T 0 29,T 29 30]⟩]
def p190 : Array SexticBands.Piece := #[⟨3276800,[],[F 3 12]⟩,⟨6553600,[T 0 3],[F 0 14,T 14 16]⟩,⟨9830400,[T 0 6],[F 0 16,F 16 19]⟩,⟨13107200,[T 0 9],[F 0 18,T 18 21]⟩,⟨16384000,[T 0 12],[F 0 20,F 20 23]⟩,⟨19660800,[T 0 14],[F 0 22,T 22 24]⟩,⟨22937600,[T 0 16],[T 0 23,T 23 25]⟩,⟨26214400,[T 0 17],[T 0 24,T 24 26,T 26 27]⟩,⟨29491200,[T 0 19],[F 0 26,F 26 28]⟩,⟨32768000,[T 0 20],[T 0 27,F 27 29]⟩,⟨36044800,[T 0 21,T 21 22],[T 0 28,T 28 29,T 29 30]⟩,⟨39321600,[T 0 23],[T 0 29,T 29 30]⟩]
def p191 : Array SexticBands.Piece := #[⟨3276800,[],[F 4 11]⟩,⟨6553600,[T 0 2],[F 0 13,F 13 16,F 16 17]⟩,⟨9830400,[T 0 6],[F 0 16,F 16 19]⟩,⟨13107200,[T 0 9],[F 0 18,T 18 21]⟩,⟨16384000,[T 0 11],[F 0 20,T 20 23]⟩,⟨19660800,[T 0 13],[F 0 22,T 22 24,F 24 25]⟩,⟨22937600,[T 0 15],[F 0 23,T 23 26]⟩,⟨26214400,[T 0 17],[F 0 25,T 25 27]⟩,⟨29491200,[T 0 19],[F 0 26,T 26 28]⟩,⟨32768000,[T 0 20],[F 0 27,T 27 29]⟩,⟨36044800,[T 0 21],[F 0 28,T 28 30]⟩,⟨39321600,[T 0 22],[F 0 29,T 29 31]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowsG11 : ∀ j : Fin 16, GoodRow grid table 0 21 (176 + j.val)
  | ⟨0, _⟩ => checked_row grid table 0 21 176 ⟨1310720000,⟨501520000,589360000⟩,⟨1170700000,1211000000⟩,⟨24142400,64880200⟩,⟨-85605800,-41721600⟩,⟨-55559000,-18866400⟩,⟨0,0⟩⟩ rfl p176 (by decide +kernel)
  | ⟨1, _⟩ => checked_row grid table 0 21 177 ⟨1310720000,⟨589240000,673900000⟩,⟨1124180000,1170820000⟩,⟨21830400,61619600⟩,⟨-86391200,-42488800⟩,⟨-53750200,-17660000⟩,⟨0,0⟩⟩ rfl p177 (by decide +kernel)
  | ⟨2, _⟩ => checked_row grid table 0 21 178 ⟨1310720000,⟨673780000,754780000⟩,⟨1071560000,1124300000⟩,⟨19464800,58209200⟩,⟨-87123400,-43229600⟩,⟨-51909200,-16443200⟩,⟨0,0⟩⟩ rfl p178 (by decide +kernel)
  | ⟨3, _⟩ => checked_row grid table 0 21 179 ⟨1310720000,⟨754660000,831560000⟩,⟨1013140000,1071680000⟩,⟨17052800,54658800⟩,⟨-87803800,-43944000⟩,⟨-50037400,-15216800⟩,⟨0,0⟩⟩ rfl p179 (by decide +kernel)
  | ⟨4, _⟩ => checked_row grid table 0 21 180 ⟨1310720000,⟨831440000,903840000⟩,⟨949220000,1013260000⟩,⟨14600000,50976800⟩,⟨-88431000,-44632800⟩,⟨-48134800,-13980800⟩,⟨0,0⟩⟩ rfl p180 (by decide +kernel)
  | ⟨5, _⟩ => checked_row grid table 0 21 181 ⟨1310720000,⟨903720000,971220000⟩,⟨880160000,949340000⟩,⟨12111200,47173000⟩,⟨-89003600,-45294400⟩,⟨-46202800,-12736000⟩,⟨0,0⟩⟩ rfl p181 (by decide +kernel)
  | ⟨6, _⟩ => checked_row grid table 0 21 182 ⟨1310720000,⟨971100000,1033360000⟩,⟨806320000,880280000⟩,⟨9593600,43254400⟩,⟨-89524400,-45928800⟩,⟨-44244200,-11484800⟩,⟨0,0⟩⟩ rfl p182 (by decide +kernel)
  | ⟨7, _⟩ => checked_row grid table 0 21 183 ⟨1310720000,⟨1033240000,1089880000⟩,⟨728120000,806440000⟩,⟨7052800,39232200⟩,⟨-89990600,-46535200⟩,⟨-42257600,-10225600⟩,⟨0,0⟩⟩ rfl p183 (by decide +kernel)
  | ⟨8, _⟩ => checked_row grid table 0 21 184 ⟨1310720000,⟨1089760000,1140500000⟩,⟨645980000,728240000⟩,⟨4495200,35114800⟩,⟨-90403600,-47113600⟩,⟨-40247200,-8960800⟩,⟨0,0⟩⟩ rfl p184 (by decide +kernel)
  | ⟨9, _⟩ => checked_row grid table 0 21 185 ⟨1310720000,⟨1140380000,1184920000⟩,⟨560340000,646100000⟩,⟨1927200,30913400⟩,⟨-90760600,-47664000⟩,⟨-38211600,-7690400⟩,⟨0,0⟩⟩ rfl p185 (by decide +kernel)
  | ⟨10, _⟩ => checked_row grid table 0 21 186 ⟨1310720000,⟨1184800000,1222940000⟩,⟨471660000,560460000⟩,⟨-1129800,26637800⟩,⟨-91064400,-48185600⟩,⟨-36152200,-6415200⟩,⟨0,0⟩⟩ rfl p186 (by decide +kernel)
  | ⟨11, _⟩ => checked_row grid table 0 21 187 ⟨1310720000,⟨1222820000,1254340000⟩,⟨380420000,471780000⟩,⟨-5629400,22296400⟩,⟨-91312200,-48677600⟩,⟨-34071800,-5136000⟩,⟨0,0⟩⟩ rfl p187 (by decide +kernel)
  | ⟨12, _⟩ => checked_row grid table 0 21 188 ⟨1310720000,⟨1254220000,1278920000⟩,⟨287120000,380540000⟩,⟨-10116400,17903200⟩,⟨-91505400,-49140800⟩,⟨-31970400,-3854400⟩,⟨0,0⟩⟩ rfl p188 (by decide +kernel)
  | ⟨13, _⟩ => checked_row grid table 0 21 189 ⟨1310720000,⟨1278800000,1296580000⟩,⟨192260000,287240000⟩,⟨-14578200,13466600⟩,⟨-91644000,-49574400⟩,⟨-29850800,-2569600⟩,⟨0,0⟩⟩ rfl p189 (by decide +kernel)
  | ⟨14, _⟩ => checked_row grid table 0 21 190 ⟨1310720000,⟨1296460000,1307220000⟩,⟨96360000,192380000⟩,⟨-19006400,8996400⟩,⟨-91726600,-49977600⟩,⟨-27713000,-1284000⟩,⟨0,0⟩⟩ rfl p190 (by decide +kernel)
  | ⟨15, _⟩ => checked_row grid table 0 21 191 ⟨1310720000,⟨1307100000,1310720000⟩,⟨-60000,96480000⟩,⟨-23387000,4505200⟩,⟨-91750400,-50351200⟩,⟨-25558400,4200⟩,⟨0,0⟩⟩ rfl p191 (by decide +kernel)
  | ⟨_ + 16, h⟩ => absurd h (by omega)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
theorem boundsG11 : ∀ j : Fin 16, ∀ k : Fin 32, mass k (176 + j.val) ≤ table.lower (176 + j.val) (projectionRange grid (176 + j.val) (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def p192 : Array SexticBands.Piece := #[⟨3276800,[],[F 6 10]⟩,⟨6553600,[T 0 2],[F 0 13,F 13 16,F 16 17]⟩,⟨9830400,[T 0 5],[F 0 16,F 16 19,F 19 20]⟩,⟨13107200,[T 0 8],[F 0 18,T 18 21,F 21 22]⟩,⟨16384000,[T 0 11],[F 0 20,T 20 23,F 23 24]⟩,⟨19660800,[T 0 13],[F 0 22,F 22 25]⟩,⟨22937600,[T 0 15],[F 0 23,T 23 26,F 26 27]⟩,⟨26214400,[T 0 17],[F 0 25,F 25 28]⟩,⟨29491200,[T 0 18],[F 0 26,F 26 29]⟩,⟨32768000,[T 0 19],[F 0 27,F 27 30]⟩,⟨36044800,[T 0 21],[F 0 28,F 28 31]⟩,⟨39321600,[T 0 22],[F 0 29,F 29 32]⟩]
def p193 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[T 0 1],[F 0 13,F 13 16,F 16 17]⟩,⟨9830400,[T 0 5],[F 0 16,F 16 19,F 19 20]⟩,⟨13107200,[T 0 8],[F 0 18,F 18 22]⟩,⟨16384000,[T 0 10],[F 0 20,T 20 23,F 23 24]⟩,⟨19660800,[T 0 12],[F 0 22,F 22 25,F 25 26]⟩,⟨22937600,[T 0 14],[F 0 23,F 23 27]⟩,⟨26214400,[T 0 16],[F 0 25,F 25 28]⟩,⟨29491200,[T 0 17],[F 0 26,F 26 29]⟩,⟨32768000,[T 0 19],[F 0 27,F 27 30]⟩,⟨36044800,[T 0 20],[F 0 28,F 28 31]⟩,⟨39321600,[T 0 21],[F 0 29,F 29 32]⟩]
def p194 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[T 0 1],[F 0 12,F 12 16]⟩,⟨9830400,[T 0 4],[F 0 15,F 15 19,F 19 20]⟩,⟨13107200,[T 0 7],[F 0 18,F 18 22]⟩,⟨16384000,[T 0 10],[F 0 20,F 20 24]⟩,⟨19660800,[T 0 12],[F 0 22,F 22 25,F 25 26]⟩,⟨22937600,[T 0 14],[F 0 23,F 23 27]⟩,⟨26214400,[T 0 15],[F 0 25,F 25 28,F 28 29]⟩,⟨29491200,[T 0 17],[F 0 26,F 26 29,F 29 30]⟩,⟨32768000,[T 0 18],[F 0 27,F 27 30,F 30 31]⟩,⟨36044800,[T 0 19],[F 0 28,F 28 31,F 31 32]⟩,⟨39321600,[T 0 20],[F 0 29,F 29 32,F 32 33]⟩]
def p195 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[F 0 10,F 10 15,F 15 16]⟩,⟨9830400,[T 0 4],[F 0 15,F 15 19,F 19 20]⟩,⟨13107200,[T 0 7],[F 0 18,F 18 22]⟩,⟨16384000,[T 0 9],[F 0 20,F 20 24,F 24 25]⟩,⟨19660800,[T 0 11],[F 0 21,F 21 25,F 25 26]⟩,⟨22937600,[T 0 13],[F 0 23,F 23 27,F 27 28]⟩,⟨26214400,[T 0 14],[F 0 24,F 24 28,F 28 29]⟩,⟨29491200,[T 0 16],[F 0 26,F 26 30]⟩,⟨32768000,[T 0 17],[F 0 27,F 27 31]⟩,⟨36044800,[T 0 18],[F 0 28,F 28 32]⟩,⟨39321600,[T 0 19],[F 0 29,F 29 33]⟩]
def p196 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[F 1 9,F 9 14,F 14 15,F 15 16]⟩,⟨9830400,[T 0 3],[F 0 14,F 14 19,F 19 20]⟩,⟨13107200,[T 0 6],[F 0 17,F 17 21,F 21 22,F 22 23]⟩,⟨16384000,[T 0 8],[F 0 19,F 19 24,F 24 25]⟩,⟨19660800,[T 0 10],[F 0 21,F 21 25,F 25 26,F 26 27]⟩,⟨22937600,[T 0 12],[F 0 23,F 23 27,F 27 28]⟩,⟨26214400,[T 0 14],[F 0 24,F 24 28,F 28 29]⟩,⟨29491200,[T 0 15],[F 0 25,F 25 30,F 30 31]⟩,⟨32768000,[T 0 16],[F 0 26,F 26 31,F 31 32]⟩,⟨36044800,[T 0 17],[F 0 28,F 28 32,F 32 33]⟩,⟨39321600,[T 0 18],[F 0 28,F 28 33,F 33 34]⟩]
def p197 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[F 2 6,F 6 11,F 11 14,F 14 15]⟩,⟨9830400,[T 0 2],[F 0 13,F 13 18,F 18 19,F 19 20]⟩,⟨13107200,[T 0 5],[F 0 17,F 17 21,F 21 22,F 22 23]⟩,⟨16384000,[T 0 8],[F 0 19,F 19 23,F 23 25]⟩,⟨19660800,[T 0 10],[F 0 21,F 21 25,F 25 26,F 26 27]⟩,⟨22937600,[T 0 11],[F 0 22,F 22 27,F 27 28]⟩,⟨26214400,[T 0 13],[F 0 24,F 24 28,F 28 29,F 29 30]⟩,⟨29491200,[T 0 14],[F 0 25,F 25 30,F 30 31]⟩,⟨32768000,[T 0 15],[F 0 26,F 26 31,F 31 32]⟩,⟨36044800,[T 0 16],[F 0 27,F 27 32,F 32 33]⟩,⟨39321600,[T 0 17],[F 0 28,F 28 33,F 33 34]⟩]
def p198 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[F 4 6,F 6 9,F 9 12,F 12 13,F 13 14]⟩,⟨9830400,[T 0 2],[F 0 12,F 12 17,F 17 19]⟩,⟨13107200,[T 0 5],[F 0 16,F 16 21,F 21 22,F 22 23]⟩,⟨16384000,[T 0 7],[F 0 18,F 18 23,F 23 25]⟩,⟨19660800,[T 0 9],[F 0 20,F 20 25,F 25 26,F 26 27]⟩,⟨22937600,[T 0 10],[F 0 22,F 22 27,F 27 28,F 28 29]⟩,⟨26214400,[T 0 12],[F 0 23,F 23 28,F 28 30]⟩,⟨29491200,[T 0 13],[F 0 25,F 25 30,F 30 31]⟩,⟨32768000,[T 0 14],[F 0 26,F 26 31,F 31 32,F 32 33]⟩,⟨36044800,[T 0 15],[F 0 27,F 27 32,F 32 33,F 33 34]⟩,⟨39321600,[T 0 16],[F 0 28,F 28 33,F 33 34,F 34 35]⟩]
def p199 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[F 7 8,F 8 9,F 9 10,F 10 11]⟩,⟨9830400,[T 0 1],[F 0 10,F 10 16,F 16 18,F 18 19]⟩,⟨13107200,[T 0 4],[F 0 15,F 15 20,F 20 22,F 22 23]⟩,⟨16384000,[T 0 6],[F 0 18,F 18 23,F 23 25]⟩,⟨19660800,[T 0 8],[F 0 20,F 20 25,F 25 27]⟩,⟨22937600,[T 0 10],[F 0 21,F 21 26,F 26 28,F 28 29]⟩,⟨26214400,[T 0 11],[F 0 23,F 23 28,F 28 30]⟩,⟨29491200,[T 0 12],[F 0 24,F 24 29,F 29 31,F 31 32]⟩,⟨32768000,[T 0 13],[F 0 25,F 25 31,F 31 32,F 32 33]⟩,⟨36044800,[T 0 14],[F 0 26,F 26 32,F 32 34]⟩,⟨39321600,[T 0 15],[F 0 27,F 27 33,F 33 35]⟩]
def p200 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[F 0 7,F 7 13,F 13 16,F 16 18,F 18 19]⟩,⟨13107200,[T 0 3],[F 0 14,F 14 19,F 19 21,F 21 22]⟩,⟨16384000,[T 0 5],[F 0 17,F 17 22,F 22 24,F 24 25]⟩,⟨19660800,[T 0 7],[F 0 19,F 19 24,F 24 26,F 26 27]⟩,⟨22937600,[T 0 9],[F 0 21,F 21 26,F 26 28,F 28 29]⟩,⟨26214400,[T 0 10],[F 0 22,F 22 28,F 28 30]⟩,⟨29491200,[T 0 11],[F 0 24,F 24 29,F 29 31,F 31 32]⟩,⟨32768000,[T 0 12],[F 0 25,F 25 31,F 31 33]⟩,⟨36044800,[T 0 13],[F 0 26,F 26 32,F 32 34]⟩,⟨39321600,[T 0 14],[F 0 27,F 27 33,F 33 35]⟩]
def p201 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[F 0 3,F 3 8,F 8 13,F 13 16,F 16 17,F 17 18]⟩,⟨13107200,[T 0 2],[F 0 12,F 12 18,F 18 21,F 21 22]⟩,⟨16384000,[T 0 4],[F 0 16,F 16 22,F 22 24,F 24 25]⟩,⟨19660800,[T 0 6],[F 0 18,F 18 24,F 24 26,F 26 27]⟩,⟨22937600,[T 0 8],[F 0 20,F 20 26,F 26 28,F 28 29]⟩,⟨26214400,[T 0 9],[F 0 21,F 21 27,F 27 29,F 29 30,F 30 31]⟩,⟨29491200,[T 0 10],[F 0 23,F 23 29,F 29 31,F 31 32]⟩,⟨32768000,[T 0 11],[F 0 24,F 24 30,F 30 32,F 32 33]⟩,⟨36044800,[T 0 12],[F 0 25,F 25 31,F 31 33,F 33 34,F 34 35]⟩,⟨39321600,[T 0 13],[F 0 26,F 26 32,F 32 35,F 35 36]⟩]
def p202 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[F 2 4,F 4 7,F 7 10,F 10 13,F 13 15,F 15 16,F 16 17]⟩,⟨13107200,[⟨⟨0,2⟩,false,9830400⟩],[F 0 10,F 10 16,F 16 19,F 19 21,F 21 22]⟩,⟨16384000,[T 0 4],[F 0 14,F 14 20,F 20 23,F 23 24,F 24 25]⟩,⟨19660800,[T 0 5],[F 0 17,F 17 23,F 23 26,F 26 27]⟩,⟨22937600,[T 0 7],[F 0 19,F 19 25,F 25 28,F 28 29]⟩,⟨26214400,[T 0 8],[F 0 21,F 21 27,F 27 29,F 29 30,F 30 31]⟩,⟨29491200,[T 0 9],[F 0 22,F 22 28,F 28 31,F 31 32]⟩,⟨32768000,[T 0 10],[F 0 23,F 23 30,F 30 32,F 32 33,F 33 34]⟩,⟨36044800,[T 0 11],[F 0 24,F 24 31,F 31 34,F 34 35]⟩,⟨39321600,[T 0 12],[F 0 25,F 25 32,F 32 35,F 35 36]⟩]
def p203 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[F 5 6,F 6 7,F 7 8,F 8 9,F 9 10,F 10 11,F 11 12,F 12 13,F 13 14,F 14 15]⟩,⟨13107200,[⟨⟨0,1⟩,false,9830400⟩],[F 0 7,F 7 13,F 13 17,F 17 19,F 19 20,F 20 21]⟩,⟨16384000,[T 0 3],[F 0 12,F 12 19,F 19 22,F 22 24,F 24 25]⟩,⟨19660800,[T 0 4],[F 0 15,F 15 22,F 22 25,F 25 26,F 26 27]⟩,⟨22937600,[T 0 6],[F 0 18,F 18 24,F 24 27,F 27 28,F 28 29]⟩,⟨26214400,[T 0 7],[F 0 19,F 19 26,F 26 29,F 29 30,F 30 31]⟩,⟨29491200,[T 0 8],[F 0 21,F 21 28,F 28 31,F 31 32]⟩,⟨32768000,[T 0 9],[F 0 22,F 22 29,F 29 32,F 32 33,F 33 34]⟩,⟨36044800,[T 0 10],[F 0 23,F 23 30,F 30 33,F 33 34,F 34 35]⟩,⟨39321600,[T 0 11],[F 0 24,F 24 31,F 31 34,F 34 35,F 35 36]⟩]
def p204 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[F 0 4,F 4 9,F 9 13,F 13 16,F 16 18,F 18 19,F 19 20,F 20 21]⟩,⟨16384000,[T 0 2],[F 0 10,F 10 17,F 17 21,F 21 23,F 23 24]⟩,⟨19660800,[T 0 3],[F 0 14,F 14 21,F 21 24,F 24 26,F 26 27]⟩,⟨22937600,[T 0 5],[F 0 16,F 16 23,F 23 26,F 26 28,F 28 29]⟩,⟨26214400,[T 0 6],[F 0 18,F 18 25,F 25 28,F 28 30,F 30 31]⟩,⟨29491200,[T 0 7],[F 0 20,F 20 27,F 27 30,F 30 32]⟩,⟨32768000,[T 0 8],[F 0 21,F 21 28,F 28 31,F 31 33,F 33 34]⟩,⟨36044800,[T 0 9],[F 0 22,F 22 29,F 29 33,F 33 34,F 34 35]⟩,⟨39321600,[T 0 10],[F 0 23,F 23 31,F 31 34,F 34 36]⟩]
def p205 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[F 1 2,F 2 4,F 4 7,F 7 10,F 10 13,F 13 15,F 15 17,F 17 18,F 18 19,F 19 20]⟩,⟨16384000,[T 0 1],[F 0 7,F 7 13,F 13 18,F 18 21,F 21 23,F 23 24]⟩,⟨19660800,[⟨⟨0,3⟩,false,16384000⟩],[F 0 11,F 11 18,F 18 22,F 22 24,F 24 26,F 26 27]⟩,⟨22937600,[T 0 4],[F 0 14,F 14 21,F 21 25,F 25 27,F 27 28,F 28 29]⟩,⟨26214400,[T 0 5],[F 0 16,F 16 23,F 23 27,F 27 29,F 29 30,F 30 31]⟩,⟨29491200,[T 0 6],[F 0 18,F 18 25,F 25 29,F 29 31,F 31 32]⟩,⟨32768000,[T 0 7],[F 0 19,F 19 27,F 27 31,F 31 33,F 33 34]⟩,⟨36044800,[T 0 8],[F 0 21,F 21 29,F 29 32,F 32 34,F 34 35]⟩,⟨39321600,[T 0 8],[F 0 22,F 22 30,F 30 34,F 34 36]⟩]
def p206 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[F 5 6,F 6 7,F 7 8,F 8 9,F 9 10,F 10 11,F 11 12,F 12 13,F 13 14,F 14 15,F 15 16,F 16 17,F 17 18]⟩,⟨16384000,[],[F 0 4,F 4 9,F 9 13,F 13 17,F 17 20,F 20 22,F 22 23]⟩,⟨19660800,[⟨⟨0,2⟩,false,16384000⟩],[F 0 9,F 9 15,F 15 20,F 20 23,F 23 25,F 25 26]⟩,⟨22937600,[⟨⟨0,3⟩,false,19660800⟩],[F 0 12,F 12 19,F 19 24,F 24 26,F 26 28,F 28 29]⟩,⟨26214400,[T 0 4],[F 0 14,F 14 22,F 22 26,F 26 28,F 28 30,F 30 31]⟩,⟨29491200,[T 0 5],[F 0 16,F 16 24,F 24 28,F 28 30,F 30 31,F 31 32]⟩,⟨32768000,[T 0 5],[F 0 17,F 17 25,F 25 30,F 30 32,F 32 33,F 33 34]⟩,⟨36044800,[T 0 6],[F 0 19,F 19 27,F 27 31,F 31 33,F 33 34,F 34 35]⟩,⟨39321600,[T 0 7],[F 0 20,F 20 28,F 28 33,F 33 35,F 35 36]⟩]
def p207 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[F 1 3,F 3 5,F 5 7,F 7 9,F 9 11,F 11 14,F 14 16,F 16 18,F 18 20,F 20 21,F 21 22,F 22 23]⟩,⟨19660800,[⟨⟨0,1⟩,false,16384000⟩],[F 0 6,F 6 11,F 11 16,F 16 20,F 20 23,F 23 25,F 25 26]⟩,⟨22937600,[⟨⟨0,2⟩,false,19660800⟩],[F 0 9,F 9 16,F 16 21,F 21 24,F 24 26,F 26 27,F 27 28]⟩,⟨26214400,[⟨⟨0,3⟩,false,22937600⟩],[F 0 11,F 11 19,F 19 24,F 24 27,F 27 29,F 29 30]⟩,⟨29491200,[T 0 3],[F 0 13,F 13 21,F 21 26,F 26 29,F 29 31,F 31 32]⟩,⟨32768000,[T 0 4],[F 0 15,F 15 23,F 23 28,F 28 31,F 31 33,F 33 34]⟩,⟨36044800,[T 0 5],[F 0 16,F 16 25,F 25 30,F 30 33,F 33 34,F 34 35]⟩,⟨39321600,[T 0 5],[F 0 18,F 18 27,F 27 32,F 32 34,F 34 35,F 35 36]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowsG12 : ∀ j : Fin 16, GoodRow grid table 0 21 (192 + j.val)
  | ⟨0, _⟩ => checked_row grid table 0 21 192 ⟨1310720000,⟨1307100000,1310720000⟩,⟨-96480000,60000⟩,⟨-27713000,4200⟩,⟨-91750400,-50694400⟩,⟨-23387000,2255400⟩,⟨0,0⟩⟩ rfl p192 (by decide +kernel)
  | ⟨1, _⟩ => checked_row grid table 0 21 193 ⟨1310720000,⟨1296460000,1307220000⟩,⟨-192380000,-96360000⟩,⟨-31970400,-2569600⟩,⟨-91750400,-51007200⟩,⟨-21203000,4505200⟩,⟨0,0⟩⟩ rfl p193 (by decide +kernel)
  | ⟨2, _⟩ => checked_row grid table 0 21 194 ⟨1310720000,⟨1278800000,1296580000⟩,⟨-287240000,-192260000⟩,⟨-36152200,-5136000⟩,⟨-91750400,-51289600⟩,⟨-19006400,6753600⟩,⟨0,0⟩⟩ rfl p194 (by decide +kernel)
  | ⟨3, _⟩ => checked_row grid table 0 21 195 ⟨1310720000,⟨1254220000,1278920000⟩,⟨-380540000,-287120000⟩,⟨-40247200,-7690400⟩,⟨-91750400,-51540000⟩,⟨-16797200,8996400⟩,⟨0,0⟩⟩ rfl p195 (by decide +kernel)
  | ⟨4, _⟩ => checked_row grid table 0 21 196 ⟨1310720000,⟨1222820000,1254340000⟩,⟨-471780000,-380420000⟩,⟨-44244200,-10225600⟩,⟨-91750400,-51760000⟩,⟨-14578200,11235000⟩,⟨0,0⟩⟩ rfl p196 (by decide +kernel)
  | ⟨5, _⟩ => checked_row grid table 0 21 197 ⟨1310720000,⟨1184800000,1222940000⟩,⟨-560460000,-471660000⟩,⟨-48134800,-12736000⟩,⟨-91750400,-51858400⟩,⟨-12350800,13466600⟩,⟨0,0⟩⟩ rfl p197 (by decide +kernel)
  | ⟨6, _⟩ => checked_row grid table 0 21 198 ⟨1310720000,⟨1140380000,1184920000⟩,⟨-646100000,-560340000⟩,⟨-51909200,-15216800⟩,⟨-91750400,-51654400⟩,⟨-10116400,15689800⟩,⟨0,0⟩⟩ rfl p198 (by decide +kernel)
  | ⟨7, _⟩ => checked_row grid table 0 21 199 ⟨1310720000,⟨1089760000,1140500000⟩,⟨-728240000,-645980000⟩,⟨-55559000,-17660000⟩,⟨-91750400,-51418400⟩,⟨-7875000,17903200⟩,⟨0,0⟩⟩ rfl p199 (by decide +kernel)
  | ⟨8, _⟩ => checked_row grid table 0 21 200 ⟨1310720000,⟨1033240000,1089880000⟩,⟨-806440000,-728120000⟩,⟨-59075800,-20060800⟩,⟨-91750400,-51152000⟩,⟨-5629400,20106800⟩,⟨0,0⟩⟩ rfl p200 (by decide +kernel)
  | ⟨9, _⟩ => checked_row grid table 0 21 201 ⟨1310720000,⟨971100000,1033360000⟩,⟨-880280000,-806320000⟩,⟨-62448400,-22413600⟩,⟨-91750400,-50854400⟩,⟨-3381000,22296400⟩,⟨0,0⟩⟩ rfl p201 (by decide +kernel)
  | ⟨10, _⟩ => checked_row grid table 0 21 202 ⟨1310720000,⟨903720000,971220000⟩,⟨-949340000,-880160000⟩,⟨-65672600,-24712000⟩,⟨-91750400,-50527200⟩,⟨-1129800,24474800⟩,⟨0,0⟩⟩ rfl p202 (by decide +kernel)
  | ⟨11, _⟩ => checked_row grid table 0 21 203 ⟨1310720000,⟨831440000,903840000⟩,⟨-1013260000,-949220000⟩,⟨-68737200,-26951200⟩,⟨-91747600,-50168800⟩,⟨640800,26637800⟩,⟨0,0⟩⟩ rfl p203 (by decide +kernel)
  | ⟨12, _⟩ => checked_row grid table 0 21 204 ⟨1310720000,⟨754660000,831560000⟩,⟨-1071680000,-1013140000⟩,⟨-71636600,-29124800⟩,⟨-91691600,-49780000⟩,⟨1927200,28784000⟩,⟨0,0⟩⟩ rfl p204 (by decide +kernel)
  | ⟨13, _⟩ => checked_row grid table 0 21 205 ⟨1310720000,⟨673780000,754780000⟩,⟨-1124300000,-1071560000⟩,⟨-74363800,-31228800⟩,⟨-91581000,-49361600⟩,⟨3212000,30913400⟩,⟨0,0⟩⟩ rfl p205 (by decide +kernel)
  | ⟨14, _⟩ => checked_row grid table 0 21 206 ⟨1310720000,⟨589240000,673900000⟩,⟨-1170820000,-1124180000⟩,⟨-76910400,-33257600⟩,⟨-91415800,-48912800⟩,⟨4495200,33024600⟩,⟨0,0⟩⟩ rfl p206 (by decide +kernel)
  | ⟨15, _⟩ => checked_row grid table 0 21 207 ⟨1310720000,⟨501520000,589360000⟩,⟨-1211000000,-1170700000⟩,⟨-79273600,-35206400⟩,⟨-91194600,-48435200⟩,⟨5776000,35114800⟩,⟨0,0⟩⟩ rfl p207 (by decide +kernel)
  | ⟨_ + 16, h⟩ => absurd h (by omega)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
theorem boundsG12 : ∀ j : Fin 16, ∀ k : Fin 32, mass k (192 + j.val) ≤ table.lower (192 + j.val) (projectionRange grid (192 + j.val) (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def p208 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[F 7 8,F 8 9,F 9 10,F 10 11,F 11 12,F 12 13,F 13 14,F 14 16,F 16 17,F 17 18,F 18 19,F 19 20,F 20 21,F 21 22]⟩,⟨19660800,[],[F 0 2,F 2 5,F 5 8,F 8 11,F 11 14,F 14 17,F 17 20,F 20 22,F 22 24,F 24 25,F 25 26]⟩,⟨22937600,[⟨⟨0,1⟩,false,19660800⟩],[F 0 6,F 6 11,F 11 16,F 16 20,F 20 23,F 23 25,F 25 27,F 27 28]⟩,⟨26214400,[⟨⟨0,2⟩,false,22937600⟩],[F 0 8,F 8 14,F 14 20,F 20 24,F 24 27,F 27 29,F 29 30]⟩,⟨29491200,[T 0 2],[F 0 10,F 10 17,F 17 23,F 23 27,F 27 30,F 30 31,F 31 32]⟩,⟨32768000,[T 0 3],[F 0 12,F 12 20,F 20 26,F 26 30,F 30 32,F 32 33,F 33 34]⟩,⟨36044800,[T 0 3],[F 0 13,F 13 22,F 22 28,F 28 32,F 32 34,F 34 35]⟩,⟨39321600,[T 0 4],[F 0 15,F 15 24,F 24 30,F 30 33,F 33 35,F 35 36]⟩]
def p209 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[F 14 15,F 15 16,F 16 17,F 17 18,F 18 19,F 19 20]⟩,⟨19660800,[],[F 6 7,F 7 8,F 8 9,F 9 10,F 10 12,F 12 14,F 14 16,F 16 18,F 18 20,F 20 22,F 22 23,F 23 24,F 24 25]⟩,⟨22937600,[],[F 0 2,F 2 4,F 4 6,F 6 8,F 8 11,F 11 14,F 14 18,F 18 21,F 21 24,F 24 26,F 26 27,F 27 28]⟩,⟨26214400,[],[F 0 4,F 4 8,F 8 12,F 12 17,F 17 22,F 22 25,F 25 27,F 27 29,F 29 30]⟩,⟨29491200,[⟨⟨0,1⟩,false,26214400⟩],[F 0 6,F 6 11,F 11 17,F 17 22,F 22 26,F 26 29,F 29 31,F 31 32]⟩,⟨32768000,[⟨⟨0,2⟩,false,29491200⟩],[F 0 8,F 8 15,F 15 21,F 21 26,F 26 30,F 30 32,F 32 33,F 33 34]⟩,⟨36044800,[⟨⟨0,2⟩,false,32768000⟩],[F 0 9,F 9 17,F 17 24,F 24 29,F 29 32,F 32 34,F 34 35]⟩,⟨39321600,[⟨⟨0,3⟩,false,36044800⟩],[F 0 11,F 11 19,F 19 26,F 26 31,F 31 34,F 34 35,F 35 36]⟩]
def p210 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[F 12 13,F 13 14,F 14 15,F 15 17,F 17 19,F 19 21,F 21 22,F 22 23,F 23 24]⟩,⟨22937600,[],[F 8 9,F 9 10,F 10 12,F 12 14,F 14 17,F 17 20,F 20 23,F 23 25,F 25 26,F 26 27,F 27 28]⟩,⟨26214400,[],[F 2 3,F 3 4,F 4 5,F 5 6,F 6 7,F 7 9,F 9 11,F 11 14,F 14 18,F 18 22,F 22 25,F 25 27,F 27 28,F 28 29,F 29 30]⟩,⟨29491200,[],[F 0 2,F 2 4,F 4 6,F 6 8,F 8 11,F 11 15,F 15 20,F 20 24,F 24 27,F 27 29,F 29 30,F 30 31,F 31 32]⟩,⟨32768000,[],[F 0 4,F 4 7,F 7 11,F 11 16,F 16 22,F 22 27,F 27 30,F 30 32,F 32 33,F 33 34]⟩,⟨36044800,[⟨⟨0,1⟩,false,32768000⟩],[F 0 5,F 5 9,F 9 14,F 14 20,F 20 26,F 26 30,F 30 32,F 32 34,F 34 35]⟩,⟨39321600,[⟨⟨0,1⟩,false,36044800⟩],[F 0 6,F 6 12,F 12 19,F 19 26,F 26 31,F 31 34,F 34 35,F 35 36]⟩]
def p211 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[F 14 15,F 15 16,F 16 17,F 17 18,F 18 19,F 19 20,F 20 21,F 21 22,F 22 23,F 23 24]⟩,⟨22937600,[],[F 11 12,F 12 13,F 13 15,F 15 17,F 17 19,F 19 21,F 21 23,F 23 25,F 25 26,F 26 27]⟩,⟨26214400,[],[F 9 10,F 10 11,F 11 13,F 13 16,F 16 19,F 19 22,F 22 25,F 25 27,F 27 28,F 28 29,F 29 30]⟩,⟨29491200,[],[F 8 9,F 9 10,F 10 12,F 12 15,F 15 19,F 19 23,F 23 26,F 26 28,F 28 30,F 30 31,F 31 32]⟩,⟨32768000,[],[F 6 7,F 7 8,F 8 10,F 10 13,F 13 17,F 17 22,F 22 26,F 26 29,F 29 31,F 31 32,F 32 33]⟩,⟨36044800,[],[F 4 5,F 5 6,F 6 7,F 7 9,F 9 12,F 12 17,F 17 23,F 23 28,F 28 31,F 31 33,F 33 34,F 34 35]⟩,⟨39321600,[],[F 1 2,F 2 3,F 3 4,F 4 5,F 5 7,F 7 10,F 10 14,F 14 20,F 20 26,F 26 30,F 30 33,F 33 35,F 35 36]⟩]
def p212 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[F 16 17,F 17 18,F 18 19,F 19 20,F 20 21,F 21 22,F 22 23]⟩,⟨22937600,[],[F 13 14,F 14 15,F 15 16,F 16 18,F 18 20,F 20 22,F 22 24,F 24 25,F 25 26,F 26 27]⟩,⟨26214400,[],[F 11 12,F 12 13,F 13 15,F 15 17,F 17 20,F 20 23,F 23 25,F 25 27,F 27 28,F 28 29]⟩,⟨29491200,[],[F 10 11,F 11 12,F 12 14,F 14 17,F 17 21,F 21 25,F 25 28,F 28 30,F 30 31,F 31 32]⟩,⟨32768000,[],[F 9 10,F 10 11,F 11 13,F 13 16,F 16 20,F 20 24,F 24 28,F 28 30,F 30 32,F 32 33]⟩,⟨36044800,[],[F 9 10,F 10 12,F 12 16,F 16 21,F 21 26,F 26 30,F 30 32,F 32 34,F 34 35]⟩,⟨39321600,[],[F 8 9,F 9 11,F 11 15,F 15 20,F 20 26,F 26 30,F 30 33,F 33 35,F 35 36]⟩]
def p213 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[F 15 16,F 16 17,F 17 18,F 18 19,F 19 20,F 20 21,F 21 22,F 22 23,F 23 24,F 24 25,F 25 26]⟩,⟨26214400,[],[F 14 15,F 15 17,F 17 19,F 19 21,F 21 23,F 23 25,F 25 27,F 27 28,F 28 29]⟩,⟨29491200,[],[F 12 13,F 13 14,F 14 16,F 16 19,F 19 22,F 22 25,F 25 27,F 27 29,F 29 30,F 30 31]⟩,⟨32768000,[],[F 12 13,F 13 15,F 15 18,F 18 22,F 22 26,F 26 29,F 29 31,F 31 32,F 32 33]⟩,⟨36044800,[],[F 11 12,F 12 14,F 14 17,F 17 21,F 21 25,F 25 29,F 29 31,F 31 33,F 33 34,F 34 35]⟩,⟨39321600,[],[F 10 11,F 11 13,F 13 16,F 16 21,F 21 26,F 26 30,F 30 33,F 33 35,F 35 36]⟩]
def p214 : Array SexticBands.Piece := #[⟨3276800,[T 0 3],[T 0 3]⟩,⟨6553600,[T 0 3],[T 0 3]⟩,⟨9830400,[T 0 3],[T 0 3]⟩,⟨13107200,[T 0 3],[T 0 4]⟩,⟨16384000,[T 0 3],[T 0 4]⟩,⟨19660800,[T 0 3],[T 0 4]⟩,⟨22937600,[T 0 3],[T 0 4,F 19 20,F 20 21,F 21 22,F 22 23,F 23 24]⟩,⟨26214400,[T 0 3],[T 0 4,F 16 17,F 17 18,F 18 19,F 19 21,F 21 23,F 23 24,F 24 25,F 25 26,F 26 27,F 27 28]⟩,⟨29491200,[T 0 3],[T 0 4,F 15 16,F 16 17,F 17 19,F 19 21,F 21 23,F 23 25,F 25 27,F 27 28,F 28 29,F 29 30]⟩,⟨32768000,[T 0 3],[T 0 4,F 14 15,F 15 17,F 17 20,F 20 23,F 23 26,F 26 28,F 28 30,F 30 31,F 31 32]⟩,⟨36044800,[T 0 3],[T 0 5,F 13 14,F 14 16,F 16 19,F 19 23,F 23 27,F 27 30,F 30 32,F 32 33,F 33 34]⟩,⟨39321600,[T 0 3],[T 0 5,F 13 14,F 14 16,F 16 20,F 20 24,F 24 28,F 28 31,F 31 33,F 33 34,F 34 35,F 35 36]⟩]
def p215 : Array SexticBands.Piece := #[⟨3276800,[T 0 4],[T 0 4,T 4 5]⟩,⟨6553600,[T 0 4],[T 0 5]⟩,⟨9830400,[T 0 4],[T 0 6]⟩,⟨13107200,[T 0 4],[T 0 6]⟩,⟨16384000,[T 0 4],[T 0 7]⟩,⟨19660800,[T 0 4],[T 0 7]⟩,⟨22937600,[T 0 4],[T 0 7]⟩,⟨26214400,[T 0 4],[T 0 8,F 19 20,F 20 21,F 21 22,F 22 23,F 23 24,F 24 25,F 25 26]⟩,⟨29491200,[T 0 4],[T 0 8,F 17 18,F 18 19,F 19 21,F 21 23,F 23 25,F 25 26,F 26 27,F 27 28,F 28 29]⟩,⟨32768000,[T 0 4],[T 0 8,F 16 17,F 17 19,F 19 21,F 21 24,F 24 26,F 26 28,F 28 29,F 29 30,F 30 31,F 31 32]⟩,⟨36044800,[T 0 4],[T 0 8,F 15 16,F 16 18,F 18 21,F 21 24,F 24 27,F 27 29,F 29 31,F 31 32,F 32 33]⟩,⟨39321600,[T 0 4],[T 0 9,F 14 15,F 15 17,F 17 20,F 20 24,F 24 28,F 28 31,F 31 33,F 33 34,F 34 35]⟩]
def p216 : Array SexticBands.Piece := #[⟨3276800,[T 0 6],[T 0 6]⟩,⟨6553600,[T 0 6],[T 0 7]⟩,⟨9830400,[T 0 6],[T 0 8]⟩,⟨13107200,[T 0 6],[T 0 9]⟩,⟨16384000,[T 0 6],[T 0 9]⟩,⟨19660800,[T 0 6],[T 0 10]⟩,⟨22937600,[T 0 6],[T 0 10]⟩,⟨26214400,[T 0 6],[T 0 10]⟩,⟨29491200,[T 0 6],[T 0 11,F 19 20,F 20 21,F 21 22,F 22 23,F 23 24,F 24 25,F 25 26,F 26 27,F 27 28]⟩,⟨32768000,[T 0 6,T 6 7],[T 0 11,F 17 18,F 18 19,F 19 21,F 21 23,F 23 25,F 25 27,F 27 28,F 28 29,F 29 30,F 30 31]⟩,⟨36044800,[T 0 6,T 6 7,T 7 8],[T 0 11,F 16 17,F 17 18,F 18 20,F 20 22,F 22 25,F 25 27,F 27 29,F 29 31,F 31 32,F 32 33]⟩,⟨39321600,[T 0 7,T 7 8,T 8 9],[T 0 12,F 16 17,F 17 19,F 19 22,F 22 25,F 25 28,F 28 30,F 30 32,F 32 33,F 33 34]⟩]
def p217 : Array SexticBands.Piece := #[⟨3276800,[T 0 7],[T 0 7]⟩,⟨6553600,[T 0 7],[T 0 9]⟩,⟨9830400,[T 0 7],[T 0 10]⟩,⟨13107200,[T 0 7],[T 0 11]⟩,⟨16384000,[T 0 7],[T 0 11]⟩,⟨19660800,[T 0 7],[T 0 12]⟩,⟨22937600,[T 0 7],[T 0 12]⟩,⟨26214400,[T 0 7,T 7 8,T 8 9],[T 0 13]⟩,⟨29491200,[T 0 8,T 8 9,T 9 10],[T 0 13,F 21 22,F 22 23,F 23 24,F 24 25,F 25 26]⟩,⟨32768000,[T 0 8,T 8 10,T 10 11],[T 0 14,F 19 20,F 20 21,F 21 22,F 22 23,F 23 25,F 25 26,F 26 27,F 27 28,F 28 29,F 29 30]⟩,⟨36044800,[T 0 9,T 9 11,T 11 12],[T 0 14,F 17 18,F 18 19,F 19 21,F 21 23,F 23 25,F 25 27,F 27 29,F 29 30,F 30 31,F 31 32]⟩,⟨39321600,[T 0 9,T 9 11,T 11 12],[T 0 14,F 16 17,F 17 19,F 19 21,F 21 24,F 24 27,F 27 29,F 29 31,F 31 32,F 32 33,F 33 34]⟩]
def p218 : Array SexticBands.Piece := #[⟨3276800,[T 0 8],[T 0 8]⟩,⟨6553600,[T 0 8],[T 0 10]⟩,⟨9830400,[T 0 8],[T 0 11]⟩,⟨13107200,[T 0 8],[T 0 12]⟩,⟨16384000,[T 0 8],[T 0 13]⟩,⟨19660800,[T 0 8],[T 0 14]⟩,⟨22937600,[T 0 8,T 8 9,T 9 10],[T 0 14]⟩,⟨26214400,[T 0 9,T 9 11,T 11 12],[T 0 15]⟩,⟨29491200,[T 0 10,T 10 12,T 12 13],[T 0 15]⟩,⟨32768000,[T 0 10,T 10 12,T 12 13],[T 0 16,F 20 21,F 21 22,F 22 23,F 23 24,F 24 25,F 25 26,F 26 27,F 27 28]⟩,⟨36044800,[T 0 11,T 11 13,T 13 14],[T 0 16,F 18 19,F 19 20,F 20 22,F 22 24,F 24 26,F 26 28,F 28 29,F 29 30,F 30 31]⟩,⟨39321600,[T 0 12,T 12 14],[T 0 17,F 17 18,F 18 20,F 20 22,F 22 25,F 25 27,F 27 29,F 29 31,F 31 32,F 32 33]⟩]
def p219 : Array SexticBands.Piece := #[⟨3276800,[T 0 9],[T 0 9]⟩,⟨6553600,[T 0 9],[T 0 11]⟩,⟨9830400,[T 0 9],[T 0 13]⟩,⟨13107200,[T 0 9],[T 0 14]⟩,⟨16384000,[T 0 9],[T 0 15]⟩,⟨19660800,[T 0 9,T 9 10,T 10 11],[T 0 15]⟩,⟨22937600,[T 0 10,T 10 12,T 12 13],[T 0 16]⟩,⟨26214400,[T 0 11,T 11 13,T 13 14],[T 0 17]⟩,⟨29491200,[T 0 12,T 12 14,T 14 15],[T 0 17]⟩,⟨32768000,[T 0 12,T 12 15],[T 0 18,F 21 22,F 22 23,F 23 24,F 24 25,F 25 26]⟩,⟨36044800,[T 0 13,T 13 15],[T 0 18,T 18 19,F 19 20,F 20 21,F 21 22,F 22 24,F 24 25,F 25 26,F 26 27,F 27 28,F 28 29,F 29 30]⟩,⟨39321600,[T 0 14,T 14 16],[T 0 19,F 19 21,F 21 23,F 23 25,F 25 27,F 27 29,F 29 30,F 30 31,F 31 32]⟩]
def p220 : Array SexticBands.Piece := #[⟨3276800,[T 0 10],[T 0 10]⟩,⟨6553600,[T 0 10],[T 0 13]⟩,⟨9830400,[T 0 10],[T 0 14]⟩,⟨13107200,[T 0 10],[T 0 15]⟩,⟨16384000,[T 0 10,T 10 11],[T 0 16]⟩,⟨19660800,[T 0 10,T 10 12,T 12 13],[T 0 17]⟩,⟨22937600,[T 0 11,T 11 13,T 13 14,T 14 15],[T 0 18]⟩,⟨26214400,[T 0 12,T 12 14,T 14 16],[T 0 18]⟩,⟨29491200,[T 0 13,T 13 16],[T 0 19]⟩,⟨32768000,[T 0 14,T 14 16,T 16 17],[T 0 20]⟩,⟨36044800,[T 0 15,T 15 17],[T 0 20,T 20 21,T 21 22,F 22 23,F 23 24,F 24 25,F 25 26,F 26 27,F 27 28,F 28 29]⟩,⟨39321600,[T 0 16,T 16 17],[T 0 21,F 21 23,F 23 25,F 25 27,F 27 28,F 28 29,F 29 30,F 30 31]⟩]
def p221 : Array SexticBands.Piece := #[⟨3276800,[T 0 10],[T 0 10,T 10 11]⟩,⟨6553600,[T 0 10],[T 0 14]⟩,⟨9830400,[T 0 10],[T 0 15]⟩,⟨13107200,[T 0 10],[T 0 16]⟩,⟨16384000,[T 0 10,T 10 11,T 11 12,T 12 13],[T 0 17]⟩,⟨19660800,[T 0 11,T 11 13,T 13 14,T 14 15],[T 0 18]⟩,⟨22937600,[T 0 13,T 13 15,T 15 16,T 16 17],[T 0 19]⟩,⟨26214400,[T 0 14,T 14 16,T 16 17],[T 0 20]⟩,⟨29491200,[T 0 15,T 15 18],[T 0 21]⟩,⟨32768000,[T 0 16,T 16 18],[T 0 21,T 21 22]⟩,⟨36044800,[T 0 16,T 16 18,T 18 19],[T 0 22,T 22 23,T 23 24,F 24 25,F 25 26,F 26 27]⟩,⟨39321600,[T 0 17,T 17 19],[T 0 22,F 22 24,F 24 26,F 26 27,F 27 28,F 28 29,F 29 30]⟩]
def p222 : Array SexticBands.Piece := #[⟨3276800,[T 0 11],[T 0 11,T 11 12]⟩,⟨6553600,[T 0 11],[T 0 14]⟩,⟨9830400,[T 0 11],[T 0 16]⟩,⟨13107200,[T 0 11],[T 0 18]⟩,⟨16384000,[T 0 11,T 11 13,T 13 14],[T 0 19]⟩,⟨19660800,[T 0 13,T 13 15,T 15 16,T 16 17],[T 0 20]⟩,⟨22937600,[T 0 14,T 14 16,T 16 17,T 17 18],[T 0 21]⟩,⟨26214400,[T 0 15,T 15 18],[T 0 21]⟩,⟨29491200,[T 0 16,T 16 19],[T 0 22]⟩,⟨32768000,[T 0 17,T 17 19,T 19 20],[T 0 23,T 23 24]⟩,⟨36044800,[T 0 18,T 18 20],[T 0 23,T 23 24,T 24 25,F 25 26]⟩,⟨39321600,[T 0 19,T 19 20,T 20 21],[T 0 24,F 24 26,F 26 27,F 27 28,F 28 29]⟩]
def p223 : Array SexticBands.Piece := #[⟨3276800,[T 0 11],[T 0 11,T 11 12]⟩,⟨6553600,[T 0 11],[T 0 15]⟩,⟨9830400,[T 0 11],[T 0 17]⟩,⟨13107200,[T 0 11,T 11 12],[T 0 19]⟩,⟨16384000,[T 0 12,T 12 14,T 14 15],[T 0 20]⟩,⟨19660800,[T 0 14,T 14 16,T 16 17,T 17 18],[T 0 21]⟩,⟨22937600,[T 0 15,T 15 18,T 18 19],[T 0 22]⟩,⟨26214400,[T 0 16,T 16 19,T 19 20],[T 0 23]⟩,⟨29491200,[T 0 18,T 18 20],[T 0 23]⟩,⟨32768000,[T 0 18,T 18 21],[T 0 24,T 24 25]⟩,⟨36044800,[T 0 19,T 19 21],[T 0 25,T 25 26]⟩,⟨39321600,[T 0 20,T 20 22],[T 0 25,T 25 26,T 26 27,F 27 28]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowsG13 : ∀ j : Fin 16, GoodRow grid table 0 21 (208 + j.val)
  | ⟨0, _⟩ => checked_row grid table 0 21 208 ⟨1310720000,⟨411080000,501640000⟩,⟨-1244620000,-1210880000⟩,⟨-81445000,-37069600⟩,⟨-90918800,-47928000⟩,⟨7052800,37184000⟩,⟨0,0⟩⟩ rfl p208 (by decide +kernel)
  | ⟨1, _⟩ => checked_row grid table 0 21 209 ⟨1310720000,⟨318400000,411200000⟩,⟨-1271480000,-1244500000⟩,⟨-83420400,-38844000⟩,⟨-90588400,-47392000⟩,⟨8325600,39232200⟩,⟨0,0⟩⟩ rfl p209 (by decide +kernel)
  | ⟨2, _⟩ => checked_row grid table 0 21 210 ⟨1310720000,⟨224020000,318520000⟩,⟨-1291480000,-1271360000⟩,⟨-85194200,-40525600⟩,⟨-90203400,-46828000⟩,⟨9593600,41255200⟩,⟨0,0⟩⟩ rfl p210 (by decide +kernel)
  | ⟨3, _⟩ => checked_row grid table 0 21 211 ⟨1310720000,⟨128400000,224140000⟩,⟨-1304460000,-1291360000⟩,⟨-86763600,-42108800⟩,⟨-89765200,-46235200⟩,⟨10856000,43254400⟩,⟨0,0⟩⟩ rfl p211 (by decide +kernel)
  | ⟨4, _⟩ => checked_row grid table 0 21 212 ⟨1310720000,⟨32100000,128520000⟩,⟨-1310380000,-1304340000⟩,⟨-88123000,-43590400⟩,⟨-89271000,-45615200⟩,⟨12111200,45227000⟩,⟨0,0⟩⟩ rfl p212 (by decide +kernel)
  | ⟨5, _⟩ => checked_row grid table 0 21 213 ⟨1310720000,⟨-64360000,32220000⟩,⟨-1310720000,-1309080000⟩,⟨-89271000,-44967200⟩,⟨-88723600,-44967200⟩,⟨13359200,47173000⟩,⟨0,0⟩⟩ rfl p213 (by decide +kernel)
  | ⟨6, _⟩ => checked_row grid table 0 21 214 ⟨1310720000,⟨-160500000,-64240000⟩,⟨-1309200000,-1300800000⟩,⟨-90203400,-46235200⟩,⟨-88123000,-44292000⟩,⟨14600000,49089600⟩,⟨0,0⟩⟩ rfl p214 (by decide +kernel)
  | ⟨7, _⟩ => checked_row grid table 0 21 215 ⟨1310720000,⟨-255760000,-160380000⟩,⟨-1300920000,-1285460000⟩,⟨-90918800,-47392000⟩,⟨-87469200,-43590400⟩,⟨15831200,50976800⟩,⟨0,0⟩⟩ rfl p215 (by decide +kernel)
  | ⟨8, _⟩ => checked_row grid table 0 21 216 ⟨1310720000,⟨-349640000,-255640000⟩,⟨-1285580000,-1263180000⟩,⟨-91415800,-48435200⟩,⟨-86763600,-42862400⟩,⟨17052800,52834600⟩,⟨0,0⟩⟩ rfl p216 (by decide +kernel)
  | ⟨9, _⟩ => checked_row grid table 0 21 217 ⟨1310720000,⟨-441620000,-349520000⟩,⟨-1263300000,-1234040000⟩,⟨-91691600,-49361600⟩,⟨-86004800,-42108800⟩,⟨18264000,54658800⟩,⟨0,0⟩⟩ rfl p217 (by decide +kernel)
  | ⟨10, _⟩ => checked_row grid table 0 21 218 ⟨1310720000,⟨-531200000,-441500000⟩,⟨-1234160000,-1198200000⟩,⟨-91750400,-50168800⟩,⟨-85194200,-41329600⟩,⟨19464800,56450800⟩,⟨0,0⟩⟩ rfl p218 (by decide +kernel)
  | ⟨11, _⟩ => checked_row grid table 0 21 219 ⟨1310720000,⟨-617920000,-531080000⟩,⟨-1198320000,-1155880000⟩,⟨-91750400,-50854400⟩,⟨-84333200,-40525600⟩,⟨20653600,58209200⟩,⟨0,0⟩⟩ rfl p219 (by decide +kernel)
  | ⟨12, _⟩ => checked_row grid table 0 21 220 ⟨1310720000,⟨-701280000,-617800000⟩,⟨-1156000000,-1107300000⟩,⟨-91750400,-51418400⟩,⟨-83420400,-39696800⟩,⟨21830400,59932600⟩,⟨0,0⟩⟩ rfl p220 (by decide +kernel)
  | ⟨13, _⟩ => checked_row grid table 0 21 221 ⟨1310720000,⟨-780840000,-701160000⟩,⟨-1107420000,-1052720000⟩,⟨-91750400,-51760000⟩,⟨-82457200,-38844000⟩,⟨22993600,61619600⟩,⟨0,0⟩⟩ rfl p221 (by decide +kernel)
  | ⟨14, _⟩ => checked_row grid table 0 21 222 ⟨1310720000,⟨-856180000,-780720000⟩,⟨-1052840000,-992420000⟩,⟨-91750400,-51289600⟩,⟨-81445000,-37968800⟩,⟨24142400,63268800⟩,⟨0,0⟩⟩ rfl p222 (by decide +kernel)
  | ⟨15, _⟩ => checked_row grid table 0 21 223 ⟨1310720000,⟨-926860000,-856060000⟩,⟨-992540000,-926740000⟩,⟨-91750400,-50694400⟩,⟨-80383800,-37069600⟩,⟨25277600,64880200⟩,⟨0,0⟩⟩ rfl p223 (by decide +kernel)
  | ⟨_ + 16, h⟩ => absurd h (by omega)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
theorem boundsG13 : ∀ j : Fin 16, ∀ k : Fin 32, mass k (208 + j.val) ≤ table.lower (208 + j.val) (projectionRange grid (208 + j.val) (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def p224 : Array SexticBands.Piece := #[⟨3276800,[T 0 12],[T 0 12,T 12 13]⟩,⟨6553600,[T 0 12],[T 0 16]⟩,⟨9830400,[T 0 12],[T 0 18]⟩,⟨13107200,[T 0 12,T 12 13],[T 0 19]⟩,⟨16384000,[T 0 13,T 13 15,T 15 16],[T 0 21]⟩,⟨19660800,[T 0 15,T 15 17,T 17 18,T 18 19],[T 0 22]⟩,⟨22937600,[T 0 16,T 16 19,T 19 20],[T 0 23]⟩,⟨26214400,[T 0 18,T 18 21],[T 0 24]⟩,⟨29491200,[T 0 19,T 19 21,T 21 22],[T 0 25]⟩,⟨32768000,[T 0 20,T 20 22],[T 0 25,T 25 26]⟩,⟨36044800,[T 0 21,T 21 23],[T 0 26,T 26 27]⟩,⟨39321600,[T 0 21,T 21 23],[T 0 27,T 27 28]⟩]
def p225 : Array SexticBands.Piece := #[⟨3276800,[T 0 12],[T 0 12,T 12 13,T 13 14]⟩,⟨6553600,[T 0 12],[T 0 16]⟩,⟨9830400,[T 0 12],[T 0 19]⟩,⟨13107200,[T 0 12,T 12 13,T 13 14],[T 0 20]⟩,⟨16384000,[T 0 14,T 14 16,T 16 17],[T 0 22]⟩,⟨19660800,[T 0 16,T 16 18,T 18 19],[T 0 23]⟩,⟨22937600,[T 0 17,T 17 20,T 20 21],[T 0 24]⟩,⟨26214400,[T 0 19,T 19 22],[T 0 25]⟩,⟨29491200,[T 0 20,T 20 23],[T 0 26]⟩,⟨32768000,[T 0 21,T 21 23],[T 0 26]⟩,⟨36044800,[T 0 22,T 22 24],[T 0 27]⟩,⟨39321600,[T 0 23,T 23 24,T 24 25],[T 0 28,T 28 29]⟩]
def p226 : Array SexticBands.Piece := #[⟨3276800,[T 0 12],[T 0 12,T 12 14]⟩,⟨6553600,[T 0 12],[T 0 17]⟩,⟨9830400,[T 0 12],[T 0 19]⟩,⟨13107200,[T 0 12,T 12 14],[T 0 21]⟩,⟨16384000,[T 0 15,T 15 17,T 17 18],[T 0 22]⟩,⟨19660800,[T 0 17,T 17 19,T 19 20],[T 0 24]⟩,⟨22937600,[T 0 18,T 18 21,T 21 22],[T 0 25]⟩,⟨26214400,[T 0 20,T 20 22,T 22 23],[T 0 26]⟩,⟨29491200,[T 0 21,T 21 24],[T 0 27]⟩,⟨32768000,[T 0 22,T 22 24,T 24 25],[T 0 27]⟩,⟨36044800,[T 0 23,T 23 25],[T 0 28]⟩,⟨39321600,[T 0 24,T 24 26],[T 0 29]⟩]
def p227 : Array SexticBands.Piece := #[⟨3276800,[T 0 12],[T 0 12,T 12 14,T 14 15]⟩,⟨6553600,[T 0 12],[T 0 17]⟩,⟨9830400,[T 0 12],[T 0 20]⟩,⟨13107200,[T 0 13,T 13 14,T 14 15],[T 0 21]⟩,⟨16384000,[T 0 15,T 15 17,T 17 18],[T 0 23]⟩,⟨19660800,[T 0 17,T 17 19,T 19 20],[T 0 24]⟩,⟨22937600,[T 0 19,T 19 21,T 21 22],[T 0 25]⟩,⟨26214400,[T 0 20,T 20 23,T 23 24],[T 0 26]⟩,⟨29491200,[T 0 22,T 22 24,T 24 25],[T 0 27]⟩,⟨32768000,[T 0 23,T 23 25,T 25 26],[T 0 28]⟩,⟨36044800,[T 0 24,T 24 26],[T 0 29]⟩,⟨39321600,[T 0 25,T 25 27],[T 0 30]⟩]
def p228 : Array SexticBands.Piece := #[⟨3276800,[T 0 12],[T 0 12,T 12 15]⟩,⟨6553600,[T 0 12],[T 0 18]⟩,⟨9830400,[T 0 12],[T 0 20]⟩,⟨13107200,[T 0 14,T 14 15],[T 0 22]⟩,⟨16384000,[T 0 16,T 16 18],[T 0 23]⟩,⟨19660800,[T 0 18,T 18 20,T 20 21],[T 0 25]⟩,⟨22937600,[T 0 20,T 20 22],[T 0 26]⟩,⟨26214400,[T 0 21,T 21 23,T 23 24],[T 0 27]⟩,⟨29491200,[T 0 22,T 22 25,T 25 26],[T 0 28]⟩,⟨32768000,[T 0 23,T 23 26,T 26 27],[T 0 29]⟩,⟨36044800,[T 0 25,T 25 27],[T 0 30]⟩,⟨39321600,[T 0 25,T 25 28],[T 0 31]⟩]
def p229 : Array SexticBands.Piece := #[⟨3276800,[T 0 13],[T 0 13,T 13 15,T 15 16]⟩,⟨6553600,[T 0 13],[T 0 18]⟩,⟨9830400,[T 0 13],[T 0 20]⟩,⟨13107200,[T 0 14,T 14 15,T 15 16],[T 0 22]⟩,⟨16384000,[T 0 17,T 17 18],[T 0 24]⟩,⟨19660800,[T 0 19,T 19 20,T 20 21],[T 0 25]⟩,⟨22937600,[T 0 20,T 20 22,T 22 23],[T 0 26]⟩,⟨26214400,[T 0 22,T 22 24],[T 0 28]⟩,⟨29491200,[T 0 23,T 23 25,T 25 26],[T 0 29]⟩,⟨32768000,[T 0 24,T 24 26,T 26 27],[T 0 29]⟩,⟨36044800,[T 0 25,T 25 27,T 27 28],[T 0 30]⟩,⟨39321600,[T 0 26,T 26 29],[T 0 31]⟩]
def p230 : Array SexticBands.Piece := #[⟨3276800,[T 0 13],[T 0 13,T 13 16]⟩,⟨6553600,[T 0 13],[T 0 18,T 18 19]⟩,⟨9830400,[T 0 13],[T 0 21]⟩,⟨13107200,[T 0 15,T 15 16],[T 0 23]⟩,⟨16384000,[T 0 17,T 17 18,T 18 19],[T 0 24]⟩,⟨19660800,[T 0 19,T 19 20,T 20 21],[T 0 26]⟩,⟨22937600,[T 0 21,T 21 22,T 22 23],[T 0 27]⟩,⟨26214400,[T 0 22,T 22 24],[T 0 28]⟩,⟨29491200,[T 0 24,T 24 25,T 25 26],[T 0 29]⟩,⟨32768000,[T 0 25,T 25 27],[T 0 30]⟩,⟨36044800,[T 0 26,T 26 28],[T 0 31]⟩,⟨39321600,[T 0 27,T 27 29],[T 0 32]⟩]
def p231 : Array SexticBands.Piece := #[⟨3276800,[T 0 12],[T 0 12,T 12 16,T 16 17]⟩,⟨6553600,[T 0 12],[T 0 18,T 18 19,T 19 20]⟩,⟨9830400,[T 0 12],[T 0 21,T 21 22]⟩,⟨13107200,[T 0 15,T 15 16],[T 0 23]⟩,⟨16384000,[T 0 18,T 18 19],[T 0 24]⟩,⟨19660800,[T 0 20,T 20 21],[T 0 26]⟩,⟨22937600,[T 0 21,T 21 22],[T 0 27]⟩,⟨26214400,[T 0 23,T 23 24],[T 0 28]⟩,⟨29491200,[T 0 24,T 24 25],[T 0 29]⟩,⟨32768000,[T 0 25,T 25 27],[T 0 30]⟩,⟨36044800,[T 0 26,T 26 28],[T 0 31]⟩,⟨39321600,[T 0 27,T 27 29],[T 0 32]⟩]
def p232 : Array SexticBands.Piece := #[⟨3276800,[T 0 12],[T 0 12,T 12 16,T 16 17]⟩,⟨6553600,[T 0 12],[T 0 18,T 18 20]⟩,⟨9830400,[T 0 12],[T 0 21,T 21 22]⟩,⟨13107200,[T 0 15,T 15 16],[T 0 23,T 23 24]⟩,⟨16384000,[T 0 18],[T 0 25]⟩,⟨19660800,[T 0 20,T 20 21],[T 0 26]⟩,⟨22937600,[T 0 22],[T 0 27,T 27 28]⟩,⟨26214400,[T 0 23,T 23 24],[T 0 29]⟩,⟨29491200,[T 0 24,T 24 25],[T 0 30]⟩,⟨32768000,[T 0 26],[T 0 31]⟩,⟨36044800,[T 0 27,T 27 28],[T 0 31]⟩,⟨39321600,[T 0 28,T 28 29],[T 0 32]⟩]
def p233 : Array SexticBands.Piece := #[⟨3276800,[T 0 12],[T 0 12,T 12 16,T 16 17,T 17 18]⟩,⟨6553600,[T 0 12],[T 0 18,T 18 20,T 20 21]⟩,⟨9830400,[T 0 12],[T 0 21,T 21 23]⟩,⟨13107200,[T 0 16],[T 0 23,T 23 24]⟩,⟨16384000,[T 0 18],[T 0 25,T 25 26]⟩,⟨19660800,[T 0 20],[T 0 26,T 26 27]⟩,⟨22937600,[T 0 22],[T 0 27,T 27 28]⟩,⟨26214400,[T 0 23,T 23 24],[T 0 29]⟩,⟨29491200,[T 0 25],[T 0 30]⟩,⟨32768000,[T 0 26],[T 0 31]⟩,⟨36044800,[T 0 27],[T 0 32]⟩,⟨39321600,[T 0 28],[T 0 33]⟩]
def p234 : Array SexticBands.Piece := #[⟨3276800,[T 0 12],[T 0 12,T 12 17,T 17 18]⟩,⟨6553600,[T 0 12],[T 0 18,T 18 21]⟩,⟨9830400,[T 0 12],[T 0 21,T 21 23]⟩,⟨13107200,[T 0 16],[T 0 23,T 23 25]⟩,⟨16384000,[T 0 18],[T 0 25,T 25 26]⟩,⟨19660800,[T 0 20],[T 0 26,T 26 28]⟩,⟨22937600,[T 0 22],[T 0 27,T 27 29]⟩,⟨26214400,[T 0 23],[T 0 29,T 29 30]⟩,⟨29491200,[T 0 24],[T 0 30,T 30 31]⟩,⟨32768000,[T 0 26],[T 0 31,T 31 32]⟩,⟨36044800,[T 0 27],[T 0 32,T 32 33]⟩,⟨39321600,[T 0 28],[T 0 33,T 33 34]⟩]
def p235 : Array SexticBands.Piece := #[⟨3276800,[T 0 11],[T 0 11,T 11 16,T 16 18]⟩,⟨6553600,[T 0 11],[T 0 18,T 18 21]⟩,⟨9830400,[T 0 12],[T 0 21,T 21 23,T 23 24]⟩,⟨13107200,[T 0 15],[T 0 23,T 23 25]⟩,⟨16384000,[T 0 18],[T 0 24,T 24 27]⟩,⟨19660800,[T 0 20],[T 0 26,T 26 28]⟩,⟨22937600,[T 0 21],[T 0 27,T 27 29]⟩,⟨26214400,[T 0 23],[T 0 28,T 28 30,T 30 31]⟩,⟨29491200,[T 0 24],[T 0 29,T 29 31,T 31 32]⟩,⟨32768000,[T 0 25],[T 0 31,T 31 32,T 32 33]⟩,⟨36044800,[T 0 26],[T 0 31,T 31 33]⟩,⟨39321600,[T 0 27],[T 0 32,T 32 34]⟩]
def p236 : Array SexticBands.Piece := #[⟨3276800,[T 0 11],[T 0 11,T 11 16,T 16 18]⟩,⟨6553600,[T 0 11],[T 0 17,T 17 21]⟩,⟨9830400,[T 0 12],[T 0 20,T 20 23,T 23 24]⟩,⟨13107200,[T 0 15],[T 0 22,T 22 25,T 25 26]⟩,⟨16384000,[T 0 17],[T 0 24,T 24 27]⟩,⟨19660800,[T 0 19],[T 0 26,T 26 28,T 28 29]⟩,⟨22937600,[T 0 21],[T 0 27,T 27 29,T 29 30]⟩,⟨26214400,[T 0 22],[T 0 28,T 28 31]⟩,⟨29491200,[T 0 23],[T 0 29,T 29 32]⟩,⟨32768000,[T 0 24],[T 0 30,T 30 33]⟩,⟨36044800,[T 0 25],[T 0 31,T 31 34]⟩,⟨39321600,[T 0 26],[T 0 32,T 32 34,T 34 35]⟩]
def p237 : Array SexticBands.Piece := #[⟨3276800,[T 0 11],[T 0 11,T 11 16,T 16 18]⟩,⟨6553600,[T 0 11],[T 0 17,T 17 20,T 20 21,T 21 22]⟩,⟨9830400,[T 0 11],[T 0 20,T 20 23,T 23 24]⟩,⟨13107200,[T 0 14],[T 0 22,T 22 25,T 25 26]⟩,⟨16384000,[T 0 17],[T 0 24,T 24 27]⟩,⟨19660800,[T 0 18],[T 0 25,T 25 28,T 28 29]⟩,⟨22937600,[T 0 20],[T 0 26,T 26 29,T 29 30]⟩,⟨26214400,[T 0 21],[T 0 28,T 28 31]⟩,⟨29491200,[T 0 23],[T 0 29,T 29 32]⟩,⟨32768000,[T 0 24],[T 0 30,T 30 33]⟩,⟨36044800,[T 0 25],[T 0 31,T 31 34]⟩,⟨39321600,[T 0 26],[T 0 32,T 32 35]⟩]
def p238 : Array SexticBands.Piece := #[⟨3276800,[T 0 10],[T 0 10,T 10 15,T 15 17,T 17 18]⟩,⟨6553600,[T 0 10],[T 0 17,T 17 20,T 20 21,T 21 22]⟩,⟨9830400,[T 0 11],[T 0 19,T 19 23,T 23 24]⟩,⟨13107200,[T 0 14],[T 0 21,T 21 25,T 25 26]⟩,⟨16384000,[T 0 16],[T 0 23,T 23 27,T 27 28]⟩,⟨19660800,[T 0 18],[T 0 25,T 25 28,T 28 29]⟩,⟨22937600,[T 0 19],[T 0 26,T 26 29,T 29 30]⟩,⟨26214400,[T 0 21],[T 0 27,T 27 31,T 31 32]⟩,⟨29491200,[T 0 22],[T 0 28,T 28 32,T 32 33]⟩,⟨32768000,[T 0 23],[T 0 29,T 29 33,T 33 34]⟩,⟨36044800,[T 0 24],[T 0 30,T 30 34,T 34 35]⟩,⟨39321600,[T 0 25],[T 0 31,T 31 35,T 35 36]⟩]
def p239 : Array SexticBands.Piece := #[⟨3276800,[T 0 10],[T 0 10,T 10 15,T 15 17,T 17 18]⟩,⟨6553600,[T 0 10],[T 0 16,T 16 20,T 20 21,T 21 22]⟩,⟨9830400,[T 0 11],[T 0 19,T 19 22,T 22 24]⟩,⟨13107200,[T 0 13],[T 0 21,T 21 25,T 25 26]⟩,⟨16384000,[T 0 16],[T 0 23,T 23 26,T 26 27,T 27 28]⟩,⟨19660800,[T 0 17],[T 0 24,T 24 28,T 28 29]⟩,⟨22937600,[T 0 19],[T 0 25,T 25 29,T 29 30,T 30 31]⟩,⟨26214400,[T 0 20],[F 0 27,T 27 30,T 30 31,T 31 32]⟩,⟨29491200,[T 0 21],[T 0 28,T 28 32,T 32 33]⟩,⟨32768000,[T 0 22],[T 0 29,T 29 33,T 33 34]⟩,⟨36044800,[T 0 23],[F 0 30,T 30 34,T 34 35]⟩,⟨39321600,[T 0 24],[F 0 31,F 31 35,T 35 36]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowsG14 : ∀ j : Fin 16, GoodRow grid table 0 21 (224 + j.val)
  | ⟨0, _⟩ => checked_row grid table 0 21 224 ⟨1310720000,⟨-992540000,-926740000⟩,⟨-926860000,-856060000⟩,⟨-91750400,-49977600⟩,⟨-79273600,-36148800⟩,⟨26396800,66453800⟩,⟨0,0⟩⟩ rfl p224 (by decide +kernel)
  | ⟨1, _⟩ => checked_row grid table 0 21 225 ⟨1310720000,⟨-1052840000,-992420000⟩,⟨-856180000,-780720000⟩,⟨-91644000,-49140800⟩,⟨-78115800,-35206400⟩,⟨27500800,67985400⟩,⟨0,0⟩⟩ rfl p225 (by decide +kernel)
  | ⟨2, _⟩ => checked_row grid table 0 21 226 ⟨1310720000,⟨-1107420000,-1052720000⟩,⟨-780840000,-701160000⟩,⟨-91312200,-48185600⟩,⟨-76910400,-34242400⟩,⟨28588000,69477800⟩,⟨0,0⟩⟩ rfl p226 (by decide +kernel)
  | ⟨3, _⟩ => checked_row grid table 0 21 227 ⟨1310720000,⟨-1156000000,-1107300000⟩,⟨-701280000,-617800000⟩,⟨-90760600,-47113600⟩,⟨-75660200,-33257600⟩,⟨29657600,70928200⟩,⟨0,0⟩⟩ rfl p227 (by decide +kernel)
  | ⟨4, _⟩ => checked_row grid table 0 21 228 ⟨1310720000,⟨-1198320000,-1155880000⟩,⟨-617920000,-531080000⟩,⟨-89990600,-45928800⟩,⟨-74363800,-32252800⟩,⟨30709600,72335200⟩,⟨0,0⟩⟩ rfl p228 (by decide +kernel)
  | ⟨5, _⟩ => checked_row grid table 0 21 229 ⟨1310720000,⟨-1234160000,-1198200000⟩,⟨-531200000,-441500000⟩,⟨-89003600,-44632800⟩,⟨-73021200,-31228800⟩,⟨31743200,73698800⟩,⟨0,0⟩⟩ rfl p229 (by decide +kernel)
  | ⟨6, _⟩ => checked_row grid table 0 21 230 ⟨1310720000,⟨-1263300000,-1234040000⟩,⟨-441620000,-349520000⟩,⟨-87803800,-43229600⟩,⟨-71636600,-30186400⟩,⟨32757600,75017600⟩,⟨0,0⟩⟩ rfl p230 (by decide +kernel)
  | ⟨7, _⟩ => checked_row grid table 0 21 231 ⟨1310720000,⟨-1285580000,-1263180000⟩,⟨-349640000,-255640000⟩,⟨-86391200,-41721600⟩,⟨-70208600,-29124800⟩,⟨33752800,76291600⟩,⟨0,0⟩⟩ rfl p231 (by decide +kernel)
  | ⟨8, _⟩ => checked_row grid table 0 21 232 ⟨1310720000,⟨-1300920000,-1285460000⟩,⟨-255760000,-160380000⟩,⟨-84770000,-40114400⟩,⟨-68737200,-28046400⟩,⟨34727200,77519400⟩,⟨0,0⟩⟩ rfl p232 (by decide +kernel)
  | ⟨9, _⟩ => checked_row grid table 0 21 233 ⟨1310720000,⟨-1309200000,-1300800000⟩,⟨-160500000,-64240000⟩,⟨-82944400,-38409600⟩,⟨-67225200,-26951200⟩,⟨35680000,78701000⟩,⟨0,0⟩⟩ rfl p233 (by decide +kernel)
  | ⟨10, _⟩ => checked_row grid table 0 21 234 ⟨1310720000,⟨-1310720000,-1309080000⟩,⟨-64360000,32220000⟩,⟨-80920000,-36612000⟩,⟨-65672600,-25839200⟩,⟨36612000,79835000⟩,⟨0,0⟩⟩ rfl p234 (by decide +kernel)
  | ⟨11, _⟩ => checked_row grid table 0 21 235 ⟨1310720000,⟨-1310380000,-1304340000⟩,⟨32100000,128520000⟩,⟨-78701000,-34727200⟩,⟨-64079400,-24712000⟩,⟨37522400,80920000⟩,⟨0,0⟩⟩ rfl p235 (by decide +kernel)
  | ⟨12, _⟩ => checked_row grid table 0 21 236 ⟨1310720000,⟨-1304460000,-1291360000⟩,⟨128400000,224140000⟩,⟨-76291600,-32757600⟩,⟨-62448400,-23569600⟩,⟨38409600,81957400⟩,⟨0,0⟩⟩ rfl p236 (by decide +kernel)
  | ⟨13, _⟩ => checked_row grid table 0 21 237 ⟨1310720000,⟨-1291480000,-1271360000⟩,⟨224020000,318520000⟩,⟨-73698800,-30709600⟩,⟨-60781000,-22413600⟩,⟨39273600,82944400⟩,⟨0,0⟩⟩ rfl p237 (by decide +kernel)
  | ⟨14, _⟩ => checked_row grid table 0 21 238 ⟨1310720000,⟨-1271480000,-1244500000⟩,⟨318400000,411200000⟩,⟨-70928200,-28588000⟩,⟨-59075800,-21243200⟩,⟨40114400,83882400⟩,⟨0,0⟩⟩ rfl p238 (by decide +kernel)
  | ⟨15, _⟩ => checked_row grid table 0 21 239 ⟨1310720000,⟨-1244620000,-1210880000⟩,⟨411080000,501640000⟩,⟨-67985400,-26396800⟩,⟨-57334200,-20060800⟩,⟨40930400,84770000⟩,⟨0,0⟩⟩ rfl p239 (by decide +kernel)
  | ⟨_ + 16, h⟩ => absurd h (by omega)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
theorem boundsG14 : ∀ j : Fin 16, ∀ k : Fin 32, mass k (224 + j.val) ≤ table.lower (224 + j.val) (projectionRange grid (224 + j.val) (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

def p240 : Array SexticBands.Piece := #[⟨3276800,[T 0 9],[T 0 9,T 9 14,T 14 16,T 16 17,T 17 18]⟩,⟨6553600,[T 0 9],[T 0 15,T 15 19,T 19 21,T 21 22]⟩,⟨9830400,[T 0 10],[T 0 18,T 18 22,T 22 23,T 23 24]⟩,⟨13107200,[T 0 13],[T 0 20,T 20 24,T 24 25,T 25 26]⟩,⟨16384000,[T 0 15],[T 0 22,T 22 26,T 26 27,T 27 28]⟩,⟨19660800,[T 0 16],[F 0 24,F 24 28,T 28 29]⟩,⟨22937600,[T 0 18],[T 0 25,T 25 29,T 29 30,T 30 31]⟩,⟨26214400,[T 0 19],[F 0 27,F 27 31,T 31 32]⟩,⟨29491200,[T 0 20],[F 0 28,F 28 32,T 32 33]⟩,⟨32768000,[T 0 21],[F 0 29,F 29 33,T 33 34,F 34 35]⟩,⟨36044800,[T 0 22],[F 0 30,F 30 34,T 34 35,F 35 36]⟩,⟨39321600,[T 0 23],[F 0 31,F 31 35,T 35 36,F 36 37]⟩]
def p241 : Array SexticBands.Piece := #[⟨3276800,[T 0 8],[T 0 8,T 8 13,T 13 15,T 15 16,T 16 17]⟩,⟨6553600,[T 0 8],[T 0 15,T 15 19,T 19 20,T 20 21]⟩,⟨9830400,[T 0 10],[T 0 17,T 17 21,T 21 23,T 23 24]⟩,⟨13107200,[T 0 12],[T 0 20,T 20 24,T 24 25,T 25 26]⟩,⟨16384000,[T 0 14],[F 0 22,F 22 26,T 26 27,T 27 28]⟩,⟨19660800,[T 0 16],[F 0 24,F 24 28,T 28 29,F 29 30]⟩,⟨22937600,[T 0 17],[F 0 25,F 25 30,T 30 31]⟩,⟨26214400,[T 0 18],[F 0 27,F 27 31,T 31 32,F 32 33]⟩,⟨29491200,[T 0 19],[F 0 28,F 28 32,F 32 34]⟩,⟨32768000,[T 0 20],[F 0 29,F 29 34,F 34 35]⟩,⟨36044800,[T 0 21],[F 0 30,F 30 35,F 35 36]⟩,⟨39321600,[T 0 22],[F 0 31,F 31 36,F 36 37]⟩]
def p242 : Array SexticBands.Piece := #[⟨3276800,[T 0 8],[T 0 8,T 8 12,T 12 14,T 14 15,T 15 16,T 16 17]⟩,⟨6553600,[T 0 8],[T 0 14,T 14 18,T 18 20,T 20 21]⟩,⟨9830400,[T 0 9],[T 0 17,T 17 21,T 21 23,T 23 24]⟩,⟨13107200,[T 0 12],[T 0 19,F 19 24,F 24 26]⟩,⟨16384000,[T 0 14],[F 0 22,F 22 27,T 27 28,F 28 29]⟩,⟨19660800,[T 0 15],[F 0 24,F 24 29,F 29 30]⟩,⟨22937600,[T 0 16],[F 0 25,F 25 30,F 30 32]⟩,⟨26214400,[T 0 17],[F 0 27,F 27 32,F 32 33]⟩,⟨29491200,[T 0 18],[F 0 28,F 28 33,F 33 34,F 34 35]⟩,⟨32768000,[T 0 19],[F 0 29,F 29 34,F 34 35,F 35 36]⟩,⟨36044800,[T 0 20],[F 0 30,F 30 35,F 35 36,F 36 37]⟩,⟨39321600,[T 0 21],[F 0 31,F 31 36,F 36 37,F 37 38]⟩]
def p243 : Array SexticBands.Piece := #[⟨3276800,[T 0 7],[T 0 7,T 7 11,T 11 13,T 13 15,T 15 16]⟩,⟨6553600,[T 0 7],[T 0 13,T 13 17,T 17 19,T 19 20,T 20 21]⟩,⟨9830400,[T 0 9],[T 0 16,F 16 21,F 21 23,F 23 24]⟩,⟨13107200,[T 0 11],[F 0 20,F 20 25,F 25 27]⟩,⟨16384000,[T 0 13],[F 0 22,F 22 27,F 27 29]⟩,⟨19660800,[T 0 14],[F 0 24,F 24 29,F 29 31]⟩,⟨22937600,[T 0 15],[F 0 25,F 25 30,F 30 32,F 32 33]⟩,⟨26214400,[T 0 16],[F 0 26,F 26 31,F 31 33,F 33 34]⟩,⟨29491200,[T 0 17],[F 0 28,F 28 33,F 33 35]⟩,⟨32768000,[T 0 18],[F 0 29,F 29 34,F 34 36]⟩,⟨36044800,[T 0 19],[F 0 29,F 29 35,F 35 37,F 37 38]⟩,⟨39321600,[T 0 20],[F 0 30,F 30 36,F 36 38,F 38 39]⟩]
def p244 : Array SexticBands.Piece := #[⟨3276800,[T 0 6],[T 0 6,T 6 10,T 10 12,T 12 13,T 13 14,T 14 15,T 15 16]⟩,⟨6553600,[T 0 6],[T 0 12,T 12 16,F 16 19,T 19 20,F 20 21]⟩,⟨9830400,[T 0 8],[F 0 17,F 17 22,F 22 24,F 24 25]⟩,⟨13107200,[T 0 10],[F 0 20,F 20 25,F 25 27,F 27 28]⟩,⟨16384000,[T 0 12],[F 0 22,F 22 27,F 27 29,F 29 30]⟩,⟨19660800,[T 0 13],[F 0 24,F 24 29,F 29 31,F 31 32]⟩,⟨22937600,[T 0 14],[F 0 25,F 25 30,F 30 32,F 32 33]⟩,⟨26214400,[T 0 15],[F 0 26,F 26 32,F 32 34,F 34 35]⟩,⟨29491200,[T 0 16],[F 0 27,F 27 33,F 33 35,F 35 36]⟩,⟨32768000,[T 0 17],[F 0 28,F 28 34,F 34 36,F 36 37]⟩,⟨36044800,[T 0 18],[F 0 29,F 29 35,F 35 37,F 37 38]⟩,⟨39321600,[T 0 19],[F 0 30,F 30 36,F 36 38,F 38 39]⟩]
def p245 : Array SexticBands.Piece := #[⟨3276800,[T 0 5],[T 0 5,T 5 9,T 9 11,T 11 12,T 12 13,T 13 14]⟩,⟨6553600,[T 0 5],[T 0 12,F 12 18,F 18 21,F 21 22,F 22 23]⟩,⟨9830400,[T 0 8],[F 0 18,F 18 23,F 23 25,F 25 26]⟩,⟨13107200,[T 0 10],[F 0 21,F 21 26,F 26 28,F 28 29]⟩,⟨16384000,[T 0 11],[F 0 23,F 23 28,F 28 30,F 30 31]⟩,⟨19660800,[T 0 12],[F 0 24,F 24 29,F 29 31,F 31 32]⟩,⟨22937600,[T 0 14],[F 0 25,F 25 31,F 31 33,F 33 34]⟩,⟨26214400,[T 0 14],[F 0 26,F 26 32,F 32 34,F 34 35]⟩,⟨29491200,[T 0 15],[F 0 27,F 27 33,F 33 35,F 35 36]⟩,⟨32768000,[T 0 16],[F 0 28,F 28 34,F 34 36,F 36 37,F 37 38]⟩,⟨36044800,[T 0 17],[F 0 29,F 29 35,F 35 37,F 37 38,F 38 39]⟩,⟨39321600,[T 0 17],[F 0 30,F 30 36,F 36 38,F 38 39,F 39 40]⟩]
def p246 : Array SexticBands.Piece := #[⟨3276800,[T 0 4],[T 0 4,T 4 7,T 7 9,T 9 10,T 10 11,T 11 12,T 12 13]⟩,⟨6553600,[T 0 4],[T 0 11,F 11 20,F 20 23,F 23 24]⟩,⟨9830400,[T 0 7],[F 0 18,F 18 24,F 24 26,F 26 27]⟩,⟨13107200,[T 0 9],[F 0 21,F 21 26,F 26 28,F 28 29]⟩,⟨16384000,[T 0 10],[F 0 23,F 23 28,F 28 30,F 30 31]⟩,⟨19660800,[T 0 12],[F 0 24,F 24 30,F 30 32,F 32 33]⟩,⟨22937600,[T 0 13],[F 0 25,F 25 31,F 31 33,F 33 34]⟩,⟨26214400,[T 0 13],[F 0 26,F 26 32,F 32 34,F 34 35,F 35 36]⟩,⟨29491200,[T 0 14],[F 0 27,F 27 33,F 33 36,F 36 37]⟩,⟨32768000,[T 0 15],[F 0 28,F 28 34,F 34 37,F 37 38]⟩,⟨36044800,[T 0 16],[F 0 28,F 28 35,F 35 38,F 38 39]⟩,⟨39321600,[T 0 16],[F 0 29,F 29 36,F 36 39,F 39 40]⟩]
def p247 : Array SexticBands.Piece := #[⟨3276800,[T 0 4],[T 0 4,T 4 7,T 7 8,T 8 9,T 9 10,T 10 11,F 15 19]⟩,⟨6553600,[T 0 4],[T 0 10,F 10 21,F 21 24]⟩,⟨9830400,[T 0 7],[F 0 18,F 18 24,F 24 26,F 26 27]⟩,⟨13107200,[T 0 8],[F 0 22,F 22 27,F 27 29,F 29 30]⟩,⟨16384000,[T 0 10],[F 0 23,F 23 29,F 29 31,F 31 32]⟩,⟨19660800,[T 0 11],[F 0 24,F 24 30,F 30 32,F 32 33]⟩,⟨22937600,[T 0 12],[F 0 25,F 25 31,F 31 33,F 33 34,F 34 35]⟩,⟨26214400,[T 0 12],[F 0 26,F 26 32,F 32 35,F 35 36]⟩,⟨29491200,[T 0 13],[F 0 27,F 27 33,F 33 36,F 36 37]⟩,⟨32768000,[T 0 14],[F 0 27,F 27 34,F 34 37,F 37 38]⟩,⟨36044800,[T 0 14],[F 0 28,F 28 35,F 35 38,F 38 39,F 39 40]⟩,⟨39321600,[T 0 15],[F 0 29,F 29 36,F 36 39,F 39 40,F 40 41]⟩]
def p248 : Array SexticBands.Piece := #[⟨3276800,[T 0 3],[T 0 3,T 3 5,T 5 6,T 6 7,T 7 8,T 8 9,F 12 21]⟩,⟨6553600,[T 0 4],[T 0 9,F 9 22,F 22 24,F 24 25]⟩,⟨9830400,[T 0 6],[F 0 18,F 18 25,F 25 27,F 27 28]⟩,⟨13107200,[T 0 7],[F 0 22,F 22 27,F 27 29,F 29 30]⟩,⟨16384000,[T 0 9],[F 0 23,F 23 29,F 29 31,F 31 32]⟩,⟨19660800,[T 0 10],[F 0 24,F 24 30,F 30 32,F 32 33,F 33 34]⟩,⟨22937600,[T 0 10],[F 0 25,F 25 31,F 31 34,F 34 35]⟩,⟨26214400,[T 0 11],[F 0 26,F 26 32,F 32 35,F 35 36]⟩,⟨29491200,[T 0 12],[F 0 26,F 26 33,F 33 36,F 36 37,F 37 38]⟩,⟨32768000,[T 0 12],[F 0 27,F 27 34,F 34 37,F 37 38,F 38 39]⟩,⟨36044800,[T 0 13],[F 0 27,F 27 35,F 35 38,F 38 39,F 39 40]⟩,⟨39321600,[T 0 14],[F 0 28,F 28 36,F 36 39,F 39 40,F 40 41]⟩]
def p249 : Array SexticBands.Piece := #[⟨3276800,[T 0 1],[T 0 1,T 1 3,T 3 4,T 4 5,T 5 6,T 6 7,F 10 22]⟩,⟨6553600,[T 0 3],[T 0 8,F 8 22,F 22 25,F 25 26]⟩,⟨9830400,[T 0 5],[F 0 17,F 17 25,F 25 28]⟩,⟨13107200,[T 0 6],[F 0 23,F 23 28,F 28 30,F 30 31]⟩,⟨16384000,[T 0 8],[F 0 23,F 23 29,F 29 31,F 31 32]⟩,⟨19660800,[T 0 8],[F 0 24,F 24 30,F 30 33,F 33 34]⟩,⟨22937600,[T 0 9],[F 0 25,F 25 31,F 31 34,F 34 35,F 35 36]⟩,⟨26214400,[T 0 10],[F 0 25,F 25 32,F 32 35,F 35 36,F 36 37]⟩,⟨29491200,[T 0 11],[F 0 26,F 26 33,F 33 36,F 36 37,F 37 38]⟩,⟨32768000,[T 0 11],[F 0 26,F 26 34,F 34 37,F 37 39]⟩,⟨36044800,[T 0 12],[F 0 27,F 27 35,F 35 38,F 38 40]⟩,⟨39321600,[T 0 12],[F 0 27,F 27 35,F 35 39,F 39 41]⟩]
def p250 : Array SexticBands.Piece := #[⟨3276800,[],[T 1 2,F 9 23]⟩,⟨6553600,[T 0 2],[F 0 8,F 8 23,F 23 26]⟩,⟨9830400,[T 0 4],[F 0 17,F 17 25,F 25 28,F 28 29]⟩,⟨13107200,[T 0 6],[F 0 23,F 23 28,F 28 30,F 30 31]⟩,⟨16384000,[T 0 6],[F 0 24,F 24 30,F 30 32,F 32 33]⟩,⟨19660800,[T 0 7],[F 0 24,F 24 30,F 30 33,F 33 34]⟩,⟨22937600,[T 0 8],[F 0 25,F 25 32,F 32 35,F 35 36]⟩,⟨26214400,[T 0 9],[F 0 25,F 25 32,F 32 35,F 35 36,F 36 37]⟩,⟨29491200,[T 0 9],[F 0 25,F 25 33,F 33 36,F 36 38]⟩,⟨32768000,[T 0 10],[F 0 26,F 26 34,F 34 37,F 37 39,F 39 40]⟩,⟨36044800,[T 0 10],[F 0 26,F 26 34,F 34 38,F 38 40,F 40 41]⟩,⟨39321600,[T 0 11],[F 0 27,F 27 35,F 35 39,F 39 41,F 41 42]⟩]
def p251 : Array SexticBands.Piece := #[⟨3276800,[],[F 7 23]⟩,⟨6553600,[T 0 2],[F 0 7,F 7 23,F 23 26,F 26 27]⟩,⟨9830400,[T 0 3],[F 0 16,F 16 25,F 25 28,F 28 29]⟩,⟨13107200,[T 0 4],[F 0 24,F 24 29,F 29 31]⟩,⟨16384000,[T 0 5],[F 0 24,F 24 30,F 30 32,F 32 33]⟩,⟨19660800,[T 0 6],[F 0 24,F 24 31,F 31 33,F 33 34,F 34 35]⟩,⟨22937600,[T 0 7],[F 0 24,F 24 31,F 31 34,F 34 35,F 35 36]⟩,⟨26214400,[T 0 7],[F 0 25,F 25 32,F 32 35,F 35 37]⟩,⟨29491200,[T 0 8],[F 0 25,F 25 33,F 33 36,F 36 38,F 38 39]⟩,⟨32768000,[T 0 8],[F 0 25,F 25 33,F 33 37,F 37 39,F 39 40]⟩,⟨36044800,[T 0 8],[F 0 26,F 26 34,F 34 38,F 38 40,F 40 41]⟩,⟨39321600,[T 0 9],[F 0 26,F 26 35,F 35 39,F 39 41,F 41 42]⟩]
def p252 : Array SexticBands.Piece := #[⟨3276800,[],[F 6 24]⟩,⟨6553600,[T 0 1],[F 0 6,F 6 24,F 24 26,F 26 27]⟩,⟨9830400,[T 0 2],[F 0 15,F 15 25,F 25 28,F 28 29,F 29 30]⟩,⟨13107200,[T 0 3],[F 0 23,F 23 29,F 29 31,F 31 32]⟩,⟨16384000,[T 0 4],[F 0 24,F 24 30,F 30 32,F 32 33]⟩,⟨19660800,[T 0 4],[F 0 24,F 24 31,F 31 34,F 34 35]⟩,⟨22937600,[T 0 5],[F 0 24,F 24 31,F 31 34,F 34 36]⟩,⟨26214400,[T 0 5],[F 0 25,F 25 32,F 32 36,F 36 37,F 37 38]⟩,⟨29491200,[T 0 6],[F 0 25,F 25 33,F 33 37,F 37 38,F 38 39]⟩,⟨32768000,[T 0 6],[F 0 25,F 25 33,F 33 37,F 37 39,F 39 40]⟩,⟨36044800,[T 0 7],[F 0 25,F 25 34,F 34 38,F 38 40,F 40 41]⟩,⟨39321600,[T 0 7],[F 0 26,F 26 35,F 35 39,F 39 41,F 41 42]⟩]
def p253 : Array SexticBands.Piece := #[⟨3276800,[],[F 5 24]⟩,⟨6553600,[],[F 0 5,F 5 24,F 24 27]⟩,⟨9830400,[T 0 1],[F 0 12,F 12 25,F 25 28,F 28 29,F 29 30]⟩,⟨13107200,[T 0 2],[F 0 18,F 18 27,F 27 30,F 30 31,F 31 32]⟩,⟨16384000,[T 0 2],[F 0 24,F 24 30,F 30 32,F 32 33,F 33 34]⟩,⟨19660800,[T 0 3],[F 0 24,F 24 31,F 31 34,F 34 35]⟩,⟨22937600,[T 0 3],[F 0 24,F 24 31,F 31 35,F 35 36,F 36 37]⟩,⟨26214400,[T 0 4],[F 0 24,F 24 32,F 32 36,F 36 37,F 37 38]⟩,⟨29491200,[T 0 4],[F 0 25,F 25 33,F 33 37,F 37 38,F 38 39]⟩,⟨32768000,[T 0 4],[F 0 25,F 25 34,F 34 38,F 38 40]⟩,⟨36044800,[T 0 4],[F 0 25,F 25 34,F 34 38,F 38 40,F 40 41]⟩,⟨39321600,[T 0 5],[F 0 25,F 25 34,F 34 39,F 39 41,F 41 42]⟩]
def p254 : Array SexticBands.Piece := #[⟨3276800,[],[F 6 24]⟩,⟨6553600,[],[F 4 24,F 24 27]⟩,⟨9830400,[],[F 0 2,F 2 5,F 5 24,F 24 28,F 28 29,F 29 30]⟩,⟨13107200,[],[F 0 6,F 6 24,F 24 29,F 29 31,F 31 32]⟩,⟨16384000,[],[F 0 9,F 9 25,F 25 30,F 30 32,F 32 33,F 33 34]⟩,⟨19660800,[⟨⟨0,1⟩,false,16384000⟩],[F 0 11,F 11 25,F 25 31,F 31 34,F 34 35]⟩,⟨22937600,[T 0 1],[F 0 14,F 14 27,F 27 33,F 33 35,F 35 36,F 36 37]⟩,⟨26214400,[T 0 1],[F 0 16,F 16 28,F 28 34,F 34 37,F 37 38]⟩,⟨29491200,[T 0 1],[F 0 19,F 19 30,F 30 35,F 35 38,F 38 39]⟩,⟨32768000,[T 0 2],[F 0 21,F 21 31,F 31 36,F 36 39,F 39 40]⟩,⟨36044800,[T 0 2],[F 0 24,F 24 33,F 33 38,F 38 40,F 40 41,F 41 42]⟩,⟨39321600,[T 0 2],[F 0 24,F 24 34,F 34 39,F 39 41,F 41 42,F 42 43]⟩]
def p255 : Array SexticBands.Piece := #[⟨3276800,[],[F 8 24]⟩,⟨6553600,[],[F 5 24,F 24 26,F 26 27]⟩,⟨9830400,[],[F 4 10,F 10 24,F 24 28,F 28 29,F 29 30]⟩,⟨13107200,[],[F 3 5,F 5 24,F 24 29,F 29 31,F 31 32]⟩,⟨16384000,[],[F 3 7,F 7 24,F 24 30,F 30 32,F 32 33,F 33 34]⟩,⟨19660800,[],[F 3 9,F 9 25,F 25 31,F 31 34,F 34 35]⟩,⟨22937600,[],[F 3 10,F 10 25,F 25 32,F 32 35,F 35 36,F 36 37]⟩,⟨26214400,[],[F 2 3,F 3 11,F 11 26,F 26 33,F 33 36,F 36 37,F 37 38]⟩,⟨29491200,[],[F 2 3,F 3 12,F 12 26,F 26 33,F 33 37,F 37 39]⟩,⟨32768000,[],[F 2 4,F 4 24,F 24 33,F 33 37,F 37 39,F 39 40]⟩,⟨36044800,[],[F 2 5,F 5 24,F 24 33,F 33 38,F 38 40,F 40 41,F 41 42]⟩,⟨39321600,[],[F 2 5,F 5 24,F 24 34,F 34 39,F 39 41,F 41 42,F 42 43]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowsG15 : ∀ j : Fin 16, GoodRow grid table 0 21 (240 + j.val)
  | ⟨0, _⟩ => checked_row grid table 0 21 240 ⟨1310720000,⟨-1211000000,-1170700000⟩,⟨501520000,589360000⟩,⟨-64880200,-24142400⟩,⟨-55559000,-18866400⟩,⟨41721600,85605800⟩,⟨0,0⟩⟩ rfl p240 (by decide +kernel)
  | ⟨1, _⟩ => checked_row grid table 0 21 241 ⟨1310720000,⟨-1170820000,-1124180000⟩,⟨589240000,673900000⟩,⟨-61619600,-21830400⟩,⟨-53750200,-17660000⟩,⟨42488800,86391200⟩,⟨0,0⟩⟩ rfl p241 (by decide +kernel)
  | ⟨2, _⟩ => checked_row grid table 0 21 242 ⟨1310720000,⟨-1124300000,-1071560000⟩,⟨673780000,754780000⟩,⟨-58209200,-19464800⟩,⟨-51909200,-16443200⟩,⟨43229600,87123400⟩,⟨0,0⟩⟩ rfl p242 (by decide +kernel)
  | ⟨3, _⟩ => checked_row grid table 0 21 243 ⟨1310720000,⟨-1071680000,-1013140000⟩,⟨754660000,831560000⟩,⟨-54658800,-17052800⟩,⟨-50037400,-15216800⟩,⟨43944000,87803800⟩,⟨0,0⟩⟩ rfl p243 (by decide +kernel)
  | ⟨4, _⟩ => checked_row grid table 0 21 244 ⟨1310720000,⟨-1013260000,-949220000⟩,⟨831440000,903840000⟩,⟨-50976800,-14600000⟩,⟨-48134800,-13980800⟩,⟨44632800,88431000⟩,⟨0,0⟩⟩ rfl p244 (by decide +kernel)
  | ⟨5, _⟩ => checked_row grid table 0 21 245 ⟨1310720000,⟨-949340000,-880160000⟩,⟨903720000,971220000⟩,⟨-47173000,-12111200⟩,⟨-46202800,-12736000⟩,⟨45294400,89003600⟩,⟨0,0⟩⟩ rfl p245 (by decide +kernel)
  | ⟨6, _⟩ => checked_row grid table 0 21 246 ⟨1310720000,⟨-880280000,-806320000⟩,⟨971100000,1033360000⟩,⟨-43254400,-9593600⟩,⟨-44244200,-11484800⟩,⟨45928800,89524400⟩,⟨0,0⟩⟩ rfl p246 (by decide +kernel)
  | ⟨7, _⟩ => checked_row grid table 0 21 247 ⟨1310720000,⟨-806440000,-728120000⟩,⟨1033240000,1089880000⟩,⟨-39232200,-7052800⟩,⟨-42257600,-10225600⟩,⟨46535200,89990600⟩,⟨0,0⟩⟩ rfl p247 (by decide +kernel)
  | ⟨8, _⟩ => checked_row grid table 0 21 248 ⟨1310720000,⟨-728240000,-645980000⟩,⟨1089760000,1140500000⟩,⟨-35114800,-4495200⟩,⟨-40247200,-8960800⟩,⟨47113600,90403600⟩,⟨0,0⟩⟩ rfl p248 (by decide +kernel)
  | ⟨9, _⟩ => checked_row grid table 0 21 249 ⟨1310720000,⟨-646100000,-560340000⟩,⟨1140380000,1184920000⟩,⟨-30913400,-1927200⟩,⟨-38211600,-7690400⟩,⟨47664000,90760600⟩,⟨0,0⟩⟩ rfl p249 (by decide +kernel)
  | ⟨10, _⟩ => checked_row grid table 0 21 250 ⟨1310720000,⟨-560460000,-471660000⟩,⟨1184800000,1222940000⟩,⟨-26637800,1129800⟩,⟨-36152200,-6415200⟩,⟨48185600,91064400⟩,⟨0,0⟩⟩ rfl p250 (by decide +kernel)
  | ⟨11, _⟩ => checked_row grid table 0 21 251 ⟨1310720000,⟨-471780000,-380420000⟩,⟨1222820000,1254340000⟩,⟨-22296400,5629400⟩,⟨-34071800,-5136000⟩,⟨48677600,91312200⟩,⟨0,0⟩⟩ rfl p251 (by decide +kernel)
  | ⟨12, _⟩ => checked_row grid table 0 21 252 ⟨1310720000,⟨-380540000,-287120000⟩,⟨1254220000,1278920000⟩,⟨-17903200,10116400⟩,⟨-31970400,-3854400⟩,⟨49140800,91505400⟩,⟨0,0⟩⟩ rfl p252 (by decide +kernel)
  | ⟨13, _⟩ => checked_row grid table 0 21 253 ⟨1310720000,⟨-287240000,-192260000⟩,⟨1278800000,1296580000⟩,⟨-13466600,14578200⟩,⟨-29850800,-2569600⟩,⟨49574400,91644000⟩,⟨0,0⟩⟩ rfl p253 (by decide +kernel)
  | ⟨14, _⟩ => checked_row grid table 0 21 254 ⟨1310720000,⟨-192380000,-96360000⟩,⟨1296460000,1307220000⟩,⟨-8996400,19006400⟩,⟨-27713000,-1284000⟩,⟨49977600,91726600⟩,⟨0,0⟩⟩ rfl p254 (by decide +kernel)
  | ⟨15, _⟩ => checked_row grid table 0 21 255 ⟨1310720000,⟨-96480000,60000⟩,⟨1307100000,1310720000⟩,⟨-4505200,23387000⟩,⟨-25558400,4200⟩,⟨50351200,91750400⟩,⟨0,0⟩⟩ rfl p255 (by decide +kernel)
  | ⟨_ + 16, h⟩ => absurd h (by omega)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
theorem boundsG15 : ∀ j : Fin 16, ∀ k : Fin 32, mass k (240 + j.val) ≤ table.lower (240 + j.val) (projectionRange grid (240 + j.val) (k.val*8) 8) (2*grid.cap) table.bins := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
theorem blockMass : ∀ k : Fin 32, 7615 ≤ ∑ i ∈ range 256, mass k i := by decide +kernel
end EHP.Certificates.SexticPhase.Local
open EHP EHP.Certificates EHP.Certificates.SexticPhase EHP.Certificates.SexticPhase.Local EHP.Certificates.SexticBands Polynomial Complex Set Finset
open scoped ENNReal
set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro F hF hd hc c3 lo hi φ hφ phase β hβ low
  obtain ⟨k, hlo, hhi⟩ := exists_uniform_cell 32 (by decide) β ((8:ℝ)*(Real.pi/256)) hβ.1 (by linarith [hβ.2])
  have hk : β ∈ SexticCubic.angleCell 256 (k.val*8) 8 := by
    refine ⟨?_, ?_⟩
    · calc ((k.val*8 : ℕ) : ℝ) * (Real.pi / 256) = (k.val : ℝ) * ((8 : ℝ) * (Real.pi / 256)) := by push_cast; ring
        _ ≤ β := hlo
    · calc β ≤ ((k.val + 1 : ℕ) : ℝ) * ((8 : ℝ) * (Real.pi / 256)) := hhi
        _ = ((k.val*8 + 8 : ℕ) : ℝ) * (Real.pi / 256) := by push_cast; ring
  refine ⟨mass k,blockMass k,?_⟩
  intro i hl hu θ hθ
  have hq : i / 16 < 16 := by omega
  have row : GoodRow grid table 0 21 i := by
    interval_cases hq_i : i / 16
    · exact (show 0 + i % 16 = i by omega) ▸ rowsG0 ⟨i % 16, Nat.mod_lt i (by decide)⟩
    · exact (show 16 + i % 16 = i by omega) ▸ rowsG1 ⟨i % 16, Nat.mod_lt i (by decide)⟩
    · exact (show 32 + i % 16 = i by omega) ▸ rowsG2 ⟨i % 16, Nat.mod_lt i (by decide)⟩
    · exact (show 48 + i % 16 = i by omega) ▸ rowsG3 ⟨i % 16, Nat.mod_lt i (by decide)⟩
    · exact (show 64 + i % 16 = i by omega) ▸ rowsG4 ⟨i % 16, Nat.mod_lt i (by decide)⟩
    · exact (show 80 + i % 16 = i by omega) ▸ rowsG5 ⟨i % 16, Nat.mod_lt i (by decide)⟩
    · exact (show 96 + i % 16 = i by omega) ▸ rowsG6 ⟨i % 16, Nat.mod_lt i (by decide)⟩
    · exact (show 112 + i % 16 = i by omega) ▸ rowsG7 ⟨i % 16, Nat.mod_lt i (by decide)⟩
    · exact (show 128 + i % 16 = i by omega) ▸ rowsG8 ⟨i % 16, Nat.mod_lt i (by decide)⟩
    · exact (show 144 + i % 16 = i by omega) ▸ rowsG9 ⟨i % 16, Nat.mod_lt i (by decide)⟩
    · exact (show 160 + i % 16 = i by omega) ▸ rowsG10 ⟨i % 16, Nat.mod_lt i (by decide)⟩
    · exact (show 176 + i % 16 = i by omega) ▸ rowsG11 ⟨i % 16, Nat.mod_lt i (by decide)⟩
    · exact (show 192 + i % 16 = i by omega) ▸ rowsG12 ⟨i % 16, Nat.mod_lt i (by decide)⟩
    · exact (show 208 + i % 16 = i by omega) ▸ rowsG13 ⟨i % 16, Nat.mod_lt i (by decide)⟩
    · exact (show 224 + i % 16 = i by omega) ▸ rowsG14 ⟨i % 16, Nat.mod_lt i (by decide)⟩
    · exact (show 240 + i % 16 = i by omega) ▸ rowsG15 ⟨i % 16, Nat.mod_lt i (by decide)⟩
  have bound : mass k i ≤ table.lower i (projectionRange grid i (k.val*8) 8) (2*grid.cap) table.bins := by
    interval_cases hq_i : i / 16
    · exact (show 0 + i % 16 = i by omega) ▸ boundsG0 ⟨i % 16, Nat.mod_lt i (by decide)⟩ k
    · exact (show 16 + i % 16 = i by omega) ▸ boundsG1 ⟨i % 16, Nat.mod_lt i (by decide)⟩ k
    · exact (show 32 + i % 16 = i by omega) ▸ boundsG2 ⟨i % 16, Nat.mod_lt i (by decide)⟩ k
    · exact (show 48 + i % 16 = i by omega) ▸ boundsG3 ⟨i % 16, Nat.mod_lt i (by decide)⟩ k
    · exact (show 64 + i % 16 = i by omega) ▸ boundsG4 ⟨i % 16, Nat.mod_lt i (by decide)⟩ k
    · exact (show 80 + i % 16 = i by omega) ▸ boundsG5 ⟨i % 16, Nat.mod_lt i (by decide)⟩ k
    · exact (show 96 + i % 16 = i by omega) ▸ boundsG6 ⟨i % 16, Nat.mod_lt i (by decide)⟩ k
    · exact (show 112 + i % 16 = i by omega) ▸ boundsG7 ⟨i % 16, Nat.mod_lt i (by decide)⟩ k
    · exact (show 128 + i % 16 = i by omega) ▸ boundsG8 ⟨i % 16, Nat.mod_lt i (by decide)⟩ k
    · exact (show 144 + i % 16 = i by omega) ▸ boundsG9 ⟨i % 16, Nat.mod_lt i (by decide)⟩ k
    · exact (show 160 + i % 16 = i by omega) ▸ boundsG10 ⟨i % 16, Nat.mod_lt i (by decide)⟩ k
    · exact (show 176 + i % 16 = i by omega) ▸ boundsG11 ⟨i % 16, Nat.mod_lt i (by decide)⟩ k
    · exact (show 192 + i % 16 = i by omega) ▸ boundsG12 ⟨i % 16, Nat.mod_lt i (by decide)⟩ k
    · exact (show 208 + i % 16 = i by omega) ▸ boundsG13 ⟨i % 16, Nat.mod_lt i (by decide)⟩ k
    · exact (show 224 + i % 16 = i by omega) ▸ boundsG14 ⟨i % 16, Nat.mod_lt i (by decide)⟩ k
    · exact (show 240 + i % 16 = i by omega) ▸ boundsG15 ⟨i % 16, Nat.mod_lt i (by decide)⟩ k
  have hcent : EHP.IsCentered F := by simpa [EHP.IsCentered,hd] using hc
  have hf : grid.fourth.Contains (1000*‖F.coeff 4‖) := by simpa [grid,IntSpan.Contains] using And.intro lo hi
  have hg : 1000*‖F.coeff 3‖ = (grid.third:ℝ) := by norm_num [grid,c3]
  have ph : SexticCubic.angleCell 256 0 21 φ := by norm_num [SexticCubic.angleCell] at hφ ⊢; exact hφ
  have th : θ ∈ SexticCubic.angleCell 256 i 1 := ⟨hθ.1.le,hθ.2.le⟩
  have w := row.witness (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    F hF hd hcent φ β θ phase low hf hg th ph hk
  obtain ⟨c,hm,hr⟩ := witness_counts (by decide) w
  refine ⟨c,?_,?_⟩
  · exact bound.trans hm
  · simpa only [grid,missingSlicePair,angle_count_zero_eq,curveIntersectionCount,normalProjection,Set.mem_ofPred_eq,hd,Nat.reduceSub,Nat.cast_ofNat] using hr
