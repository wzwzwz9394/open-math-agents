import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H3_R1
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
def grid : SexticBands.Grid := ⟨256,128,10240000,64,⟨575,675⟩,600⟩
def scores : Array ℕ := #[0x2d2c2b2a2a28272623303436,0x353432302f2e2c2b29323738,0x3a3a39383533302e2c303639,0x3d3c3a3a393735332e2b3436,0x3f3e3c3b3a383735342e3335,0x403f3e3d3b3a383735323133,0x42403f3d3c3a393735343231,0x4242403f3d3c3a3835343234,0x4442413f3e3c3a3836343230,0x444341413f3c3a3837353336,0x454442413f3d3b3837353334,0x464443413f3d3a3836343036,0x464543413f3d3a3836333239,0x474543413f3d3a3736353339,0x474543413f3d3a383736343a,0x474543413f3d3b393837353a,0x47464442403e3c393837353a,0x48464543413f3d3a3937363a,0x4947454341403e3b39383739,0x4947464442403d3a39383638,0x4948464442413e3b38373638,0x4a48464443403e3b39383636,0x4a48464542403d3a38373535,0x49484644423f3d3a37363533,0x4a48474442403d3a37353432,0x4948464443403d3a36353331,0x47464543423f3c393533322f,0x45434341403e3b383433312e,0x4442413f3d3d3b3832312f2c,0x42413f3e3b39393632302f2c,0x413f3e3b3a373734302e2d2a,0x3e3d3b39373533312d2c2b28,0x3c3a39363532312e2b2a2926,0x3b383534312f2d2a29282624,0x3b3932302e2b2b2726252422,0x3c39312c2929252424232220,0x3b37322a25222120201f1e1c,0x37333029221e1e1d1d1c1b1a,0x332e2b29241d1a1919181716,0x2e2c2a27241f181514141312,0x2b2a2725211f1a110f0f0f0e,0x262522211e1c191409090808,0x201f1d1b191713100a000000,0x2321201e1c1917130e080000,0x272624211f1d1916120d0000,0x2c2a282622201d1a16110900,0x2e2d2b292724211e19150f04,0x302e2d2b292724201c17120b,0x31302e2c2b2926231f1b160f,0x32312f2d2c2a2825211e1915,0x3432302e2d2b292723201b1f,0x353332302e2c2a2825211c25,0x373533312f2d2b2826221f2b,0x38363432302e2c292725202d,0x39373533312f2d2a28252830,0x3938363432302e2b29262c34,0x3a38363533312f2c29273237,0x3b3a373533322f2d2a263439,0x3c3a383634322f2d2a27373b,0x3c3a38363532302d2a31383b,0x3c3a39373532302d2a32393b,0x3c3b39373433302d2a343a3e,0x3d3b39363532302d2e383c3d,0x3d3b383735322f2c333a3c3c,0x3c3a393634312f2d353a3b3b,0x3c3a383633312e2d35393a3b,0x3b3a383533302f2e37393a3a,0x3a393734322f2e2e36383839,0x3a383633312f2f2e35363737,0x39373533302f2f2e33353637,0x383534312f2e2e2d32343535,0x373432302f2e2e2d31323333,0x3433312e2e2d2d2c2f313131,0x33312e2d2c2c2b2b2d2f2f2f,0x312e2c2b2b2b2a2a2c2d2d2d,0x2e2c2a2a2a2929282a2a2b2b,0x2c2928272727262627282829,0x282726262525252425262627,0x252424232322222222232424,0x2221212120201f1f1f202021,0x1f1e1e1e1d1d1c1c1c1d1d1d,0x1b1b1a1a1a1a19191918191a,0x161616151515151414141515,0x1010101010100f0f0f0f0f10,0x70707070707070707070706,0x0,0x0,0x0,0x0,0x0,0xc0000000000000000000000,0x120900000000000000000000,0x150e00000000000000000000,0x161109000000000000000000,0x18140e000000000000000000,0x191611070000000000000000,0x1b18130b0000000000000000,0x1c19150e0000000000000000,0x1d1a16110700000000000000,0x1f1b18130b00000000000000,0x201c19140e00000000000000,0x211d1a161004000000000000,0x221e1a171209000000000000,0x221f1c18130d000000000000,0x23201d191510000000000000,0x24211e1a1611080000000000,0x24221f1b17130b0000000000,0x2522201c18130e0000000000,0x25231f1c18140e0200000000,0x2522201d1915100800000000,0x2523201c1915110b00000000,0x24221f1d1a16120c00000000,0x2522201d1916120e04000000,0x24221f1d1a17130f08000000,0x23221f1d1a16130f0a000000,0x23211f1c191714100c000000,0x22201e1b1a1713100c060000,0x211f1d1b191614110d080000,0x201f1d1a181513100d090000,0x201e1b19171513100c0a0300,0x1e1c1a181714120f0d0a0600,0x1d1a18171513110e0c090700,0x1a19171614110f0d0c0a0701,0x1715141312100e0c0b090602,0x1313110f0e0d0c0a09070503,0xe0d0d0b0b0a080806060504,0x70707060605050505040403,0x0,0x0,0x20000000000000000000000,0xd0906030000000000000000,0xf0d09060300000000000000,0x120f0c080500000000000000,0x14110d0a0600000000000000,0x15120f0b0700000000000000,0x1613100d0800000000000000,0x1714110c0800000000000000,0x1815110e0800000000000000,0x1915120e0800000000000000,0x1916130f0700000000000000,0x1a17130e0600000000000000,0x1b17130e0500000000000000,0x1b17120c0400000000000000,0x1a16120c0200000000000000,0x1a16120b0000000000000000,0x1b17120c0000000000000000,0x1a16120c0000000000000000,0x1a16110b0000000000000000,0x1b17110b0000000000000000,0x1a16110a0000000000000000,0x1a1610090000000000000000,0x19150f080000000000000000,0x18140f060000000000000000,0x19140e060000000000000000,0x18130e000000000000000000,0x16120d000000000000000000,0x16120b000000000000000000,0x151009000000000000000000,0x130e07000000000000000000,0x120d02000000000000000000,0x100b00000000000000000000,0xf0a00000000000000000000,0xe0500000000000000000000,0xb0000000000000000000000,0x50000000000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x70606060606060606060606,0xd0d0d0d0d0c0c0c0c0c0c0c,0x131212121211111110101011,0x161616151515141414131415,0x191919181817171716161717,0x1e1c1b1a1a19191818181a1b,0x21201e1d1c1c1b1b1a1a1c1d,0x2522201f1e1d1d1c1c1b1e1f,0x272523211f1d1d1c1c1b2021,0x29272524211f1e1e1d1c2222,0x2a29272523211e1e1d1c2223,0x2d2a29272522201e1d1c2425,0x2e2c2a282624211f1d1c2426,0x2f2d2b292725221f1d1b2126,0x302e2c2a272623201d1b2023,0x312e2d2b282724211e1b1e23,0x312f2e2b292624221f1b1821,0x32302e2c2a2724221f1c1720,0x33302e2c2a2825221e1b181d,0x32312f2c2a2725221f1b1719,0x33312e2d2a2825211e1b1611,0x33312f2c2a2724221d1a150f,0x32302e2b292624211d1a140d,0x31302e2c292623201c18120a,0x312f2d2b2826221f1b161106,0x302e2c2a2725211e1a150e00,0x2f2e2b292624201d19130b00,0x2f2d2b2825231f1c18110600,0x2e2c2a2824221e1a150e0000,0x2d2b292723211d19130a0000,0x2c2a2825231f1c1610030000,0x2b292724221e1a150d000000,0x2a2825231f1d171207000000,0x292724221e1a150d00000000,0x2825231f1c17120700000000,0x2524211e19140d0000000000,0x24221e1a1610030000000000,0x221f1b171209000000000000,0x1e1b17120c00000000000000,0x1a17130d0300000000000000,0x16120e070000000000000000,0x120e09000000000000000000,0xe0a00000000000000000000,0x120b0b0b0b0b0b0b0b0a0a0a,0x131313121212121211111112,0x191818181817171716161617,0x1e1d1d1d1c1c1c1b1b1a1a1b,0x222222212120201f1f1e1e1f,0x262525242423232222212222,0x2d2929282827272625252425,0x312e2c2b2b2a292928272727,0x34322f2d2c2b2b2a29292a2a,0x3835332f2e2e2d2c2c2b2c2d,0x3a38353131302f2e2e2d2f2f,0x3b3a3733323130302f2f3131,0x3d3b38353433323231323333,0x3e3d3a373534343332343535,0x3f3e3b393635353433363637,0x403f3c3a3737363534373839,0x41403d3b3838373635393a3a,0x43403e3c39393837383a3b3b,0x43413f3d3a393938393c3c3d,0x44423f3e3b3939383b3d3e3f,0x4442403f3c3a39393d3f403f,0x4443403e3c3a39383d3f4041,0x4442403e3c3938383e404041,0x4342403e3b3a39383d404141,0x4341403e3b3938373b404142,0x43413f3e3c393837393f4142,0x43413f3d3c39383736404242,0x43413f3d3b3a3736343f4244,0x42413f3d3b393635343e4346,0x42403f3d3b393735343d4748,0x42403e3c3b3937343337484a,0x41403e3c3a3836343231484c,0x403f3d3c3a3836343137484c,0x3f3e3d3b39373533313a454e,0x3f3d3c3a39373533313c404b,0x3d3c3b3a38363432303d4147,0x3d3b3a3836353432343e4245,0x3b39383636343331353e4244,0x393836363433312f343d4042,0x373534343231302e313b3d40,0x3433323231302d2b2936393d,0x302f2d2d2c2b29282633383a]
def table : Table := ⟨12,3276800,fun i k => ((scores[i]?.getD 0) >>> (8*k))%256⟩
def mass : Fin 64 → ℕ → ℕ := fun k i => (((#[0x36343430302323232626272728282a2a2a2a2a2b2b2c2c2c2c2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2c2c2c2b2b2b2a2a2a2a2a28282727262623232330303434,0x3838373732292929292b2b2c2c2e2e2f2f30303232323434343435353535353535353535353535353534343432323230302f2f2f2e2e2c2b2b29292929323237,0x3639393630302c2c2c2c2e2e30333335353538383939393a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a39393938383535333330302e2e2c2c2c2c3036,0x34343634342b2b2b2b2e33333535373739393a3a3a3a3a3a3c3c3c3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3c3c3c3c3a3a3a3a3a39393737353533332e2e2b2b2b,0x2e33333533332e2e2e34343535373738383a3a3b3b3b3c3c3e3e3e3e3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3e3e3e3c3c3c3b3b3b3a3a383837373535342e2e2e,0x313131333331313132323535373738383a3a3b3b3d3d3e3e3e3f3f3f3f4040404040404040404040404040403f3f3f3e3e3e3d3d3b3b3b3a3a38373735353232,0x343231313131313232343435353737393a3a3c3c3c3d3d3f3f3f404040424242424242424242424242424242404040403f3f3f3d3d3c3c3a3a39393737353534,0x3432323232343232323234343538383a3a3c3c3d3d3f3f3f4040404242424242424242424242424242424242424242424240403f3f3f3d3d3c3c3a3a38383535,0x343432323030303030323234363638383a3a3c3c3e3e3f3f3f4141424242424444444444444444444444444444444242424141413f3f3f3e3e3c3c3a3a383836,0x37353533333336363333333535373738383a3a3c3c3f3f41414141414343434344444444444444444444444444444443434341414141413f3f3f3c3c3a383837,0x3737353533333334343333333535373738383b3d3d3f3f3f41414242424444444545454545454545454545454545454444444442424241413f3f3d3d3b3b3838,0x3836363430303030363030303034343638383a3a3d3d3f3f4141414343434444444646464646464646464646464646464444444443434141413f3f3d3d3a3a38,0x383836333332323232393232323233363638383a3a3d3d3f3f4141414343454545454646464646464646464646464646464545454343434141413f3f3d3d3a3a,0x37373636353533333339393333333535363637373a3a3d3d3f3f41414343434545454547474747474747474747474747474745454543434341413f3f3f3d3d3a,0x3a3838373736363434343a3a3434343636373738383a3d3d3f3f3f41414343434545454747474747474747474747474747474545454543434341413f3f3d3d3a,0x3b3b3939383837353535353a3535353537373839393b3b3d3d3f3f4141414343434545454747474747474747474747474747474545454543434141413f3f3d3d,0x3e3c3c3939383737353535353a3535353537383839393c3c3e3e404042424244444646464647474747474747474747474747474746464644444442424240403e,0x3f3f3d3a3a393937373636363a3a363636373739393a3a3d3d3f3f41414343454545464646464848484848484848484848484848484646464545454343414141,0x40403e3e3b3b393938383737373939373737383839393b3b3e404041414143434545454747474949494949494949494949494949494747474745454543434141,0x4240403d3d3a3a3939383636363638363636363838393a3a3d3d4040424244444446464647474749494949494949494949494949494947474747464644444442,0x424241413e3e3b3b3837373636363638363636363738383b3b3e3e41414242444444464648484848494949494949494949494949494949484848464646444444,0x43434340403e3b3b393938383636363636363636383839393b3b3e3e404043434444464646484848484a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4848484646464444,0x45424240403d3d3a3a383837373535353535353535373738383a3a3d404042424245454646464848484a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4848484846464645,0x444442423f3f3d3d3a3a3737363535333333333335353636373a3a3d3d3f3f424244444446464648484849494949494949494949494949494948484848464644,0x444444424240403d3d3a3a3735353434323232323234343537373a3a3d3d404042424444444747484848484a4a4a4a4a4a4a4a4a4a4a4a4a4a4a484848474747,0x46444443434340403d3a3a363635353333313131313133353536363a3a3d3d404043434444464646484848484949494949494949494949494949494848484646,0x4545434342423f3f3c3c393935353333322f2f2f2f2f32323333353539393c3f3f42424243434545454646464747474747474747474747474747474646464645,0x434341414140403e3e3b3b383834343331312e2e2e2e2e313133333438383b3b3e3e404041414143434343434345454545454545454545454545454543434343,0x4141413f3f3f3d3d3d3d3b3b38383231312f2f2c2c2c2c2c2f2f31323238383b3b3d3d3d3d3f3f3f414142424242444444444444444444444444444444424242,0x413f3f3f3e3e3b3b3b3939393636323230302f2f2c2c2c2c2c2f303032323636393939393b3b3e3e3f3f3f414141414242424242424242424242424242424141,0x3f3f3e3e3e3b3b3a3a37373737343430302e2e2d2a2a2a2a2a2d2d2e2e303034343737373a3a3a3b3b3e3e3e3f3f3f4141414141414141414141414141413f3f,0x3d3d3d3b3b39393937373535333331312d2d2c2b2b28282828282b2b2c2c2d31313333353537373939393b3b3b3d3d3d3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3d,0x3a3a3a3939393636363535323231312e2e2b2a2a2929262626262629292a2b2b2e2e31313232353536363639393a3a3a3a3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c,0x3b38383835353534343131312f2f2d2a2a292928282626242424242426282829292a2a2d2d2f2f31313434353535383838383b3b3b3b3b3b3b3b3b3b3b3b3b3b,0x3b3939393932323230302e2e2b2b2b2b27272626252524222222222224242525262627272b2b2b2e2e2e30303232323939393b3b3b3b3b3b3b3b3b3b3b3b3b3b,0x3c3c3939393931312c2c2c292929292525242424242322222020202020222223232424242525292929292c2c2c3131313939393c3c3c3c3c3c3c3c3c3c3c3c3c,0x3b3b3b3737373232322a2a2a2525222221212020201f1f1e1e1c1c1c1c1c1e1e1f202020202121222225252a2a2a3232373737373b3b3b3b3b3b3b3b3b3b3b3b,0x3737373733333330303029292222221e1e1e1d1d1d1d1c1c1b1b1a1a1a1a1a1b1c1c1d1d1d1d1e1e1e1e22222929303030333333333737373737373737373737,0x333333332e2e2e2e2b2b2b292924241d1d1a1a19191919181817161616161617171818191919191a1d1d24242429292b2b2b2e2e2e3333333333333333333333,0x2e2e2e2e2e2c2c2c2c2a2a27272724241f1f18181515141414131312121212121313141414151518181f1f24242727272a2a2a2c2c2c2e2e2e2e2e2e2e2e2e2e,0x2b2b2b2b2b2b2a2a2a27272725252521211f1f1a1a11110f0f0f0f0f0e0e0e0e0e0f0f0f0f0f11111a1a1f1f212125252527272a2a2a2a2b2b2b2b2b2b2b2b2b,0x2626262626262625252522222221211e1e1e1c1c19141409090909080808080808080809090909141419191c1c1e1e2121222222252525252626262626262626,0x202020202020201f1f1f1f1d1d1d1b1b19191717131310100a0a0000000000000000000000000a0a10101317171919191b1b1d1d1d1f1f1f2020202020202020,0x23232323232323232121212120201e1e1e1c1c1919171713130e0e0800000000000000000008080e1313171719191c1c1e1e1e20202021212123232323232323,0x2727272727272727272626262424242121211f1f1d1d19191616120d0d0000000000000000000d1212161619191d1d1f1f212121242426262626272727272727,0x2c2c2c2c2c2c2c2c2c2c2a2a2a282828262622222220201d1a1a161611110909000000000009111116161a1a1d1d2020222226262828282a2a2a2a2c2c2c2c2c,0x2e2e2e2e2e2e2e2e2e2e2d2d2d2d2b2b2b29292727242421211e1e191915150f04040404040f0f151519191e1e21242427272729292b2b2b2d2d2d2e2e2e2e2e,0x30303030303030303030302e2e2e2e2d2d2b2b2b29292727242420201c1c1712120b0b0b0b0b121217171c20202424272729292b2b2b2d2d2d2e2e2e30303030,0x3131313131313131313131313030302e2e2e2c2c2c2b2b2929262623231f1b1b16160f0f0f0f0f16161b1f1f2323262629292b2b2c2c2c2e2e30303030313131,0x323232323232323232323232323131312f2f2f2d2d2c2c2c2a2a28252521211e1e19191515151515191e1e2121252528282a2a2c2c2d2d2f2f2f313131313232,0x34343434343434343434343434323232323030302e2e2d2d2b2b29292727232320201b1b1b1f1f1b1b1b202023232727292b2b2d2d2d2e2e3030303232323434,0x35353535353535353535353535353333333332323030302e2e2c2c2a2a28282525211c1c1c1c251c1c1c1c21212528282a2a2c2c2e2e30303032323233333335,0x3737373737373737373737373737373535353333333131312f2f2d2d2b2b28282622221f1f1f1f2b1f1f1f1f22262628282b2b2d2d2f2f313131333335353535,0x3638383838383838383838383838383836363634343432323030302e2e2c2929272725252020202d2d2020202525272729292c2c2e2e30303232343434363636,0x3739393939393939393939393939393937373737353535333331312f2f2d2d2a2a282825252528283030282525252528282a2a2d2f2f31313133333535353737,0x3838393939393939393939393939393939383838383636343434323230302e2e2b2b29292626262c2c342c2c26262626292b2b2e2e3030323234343436363638,0x3838383a3a3a3a3a3a3a3a3a3a3a3a3a3a3a383838363636353535333331312f2f2c2c2927272727323237323227272729292c2c2f2f31313333353535363638,0x3a3a3a3a3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3a3a3a373737353533333332322f2d2d2a2a2626262634393934342626262a2a2d2d2f2f323233333535373737,0x383a3a3a3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3a3a3a3a3838383636343432322f2f2d2d2a2a27272737373b3b37272727272a2a2d2d2f323234343436363838,0x38383a3a3a3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3a3a3a3a38383636363535323230302d2d2a2a2a313138383b383831312a2a2a2d2d30303232353536363638,0x39393a3a3a3a3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3a3a3a3939393737373535323230302d2d2a2a2a323239393b393932322a2a2a2d2d303032323535373737,0x3939393b3b3b3b3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3b3b3b39393937373434343333302d2d2a2a2a2a34343a3e3e3a3a342a2a2a2a2d2d3030333334343737,0x363939393b3b3b3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3b3b3b3b39393936363535323230302d2d2d2d2e2e383c3c3d3d3c38382e2e2d2d2d2d30323235353536,0x37373838383b3b3b3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3b3b3b3b3838373737353532322f2f2c2c2c2c333a3a3c3c3c3c3c3a3a33332c2c2c2f2f3232353537,0x36363639393a3a3a3a3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3a3a3a393939363636343431312f2f2d2d2d35353a3a3b3b3b3b3b3a3a352d2d2d2d2f2f31313434,0x3336363838383a3a3a3a3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3a3a3a383838363633333331312e2d2d2d2d353539393a3b3b3a3a3935352d2d2d2d2e2e313133,0x333335353838383a3a3a3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3a3a3a3a3838383535333330302f2f2e2e2e2e3737393a3a3a3a3a393937372e2e2e2e2f303033,0x32323434343737373939393a3a3a3a3a3a3a3a3a3a3a3a3a3a3a39393939373734343432322f2f2e2e2e2e2e2e3638383838393838383836362e2e2e2e2e2f2f,0x2f31313333333636383838383a3a3a3a3a3a3a3a3a3a3a3a3a3a3a38383836363633333331312f2f2f2f2e2e2e3535363637373737373636352e2e2e2e2f2f2f,0x2f2f303033333535353737373739393939393939393939393939393937373735353533333030302f2f2f2e2e2e2e3333353536373736363533332e2e2e2e2f2f,0x2e2e2f2f2f31313434343535353838383838383838383838383838383535353534343431312f2f2e2e2e2e2d2d2d2d3232343535353535343432322d2d2d2d2e,0x2e2e2e2f2f3030303232323434343737373737373737373737373737373434343432323030302f2f2e2e2e2e2d2d2d2d3132323333333333323231312d2d2d2e,0x2d2d2d2d2e2e2e2e2e3131333333333434343434343434343434343434343333333131312e2e2e2e2e2d2d2d2d2c2c2c2f2f3131313131313131312f2c2c2c2c,0x2b2b2b2c2c2c2c2d2d2e2e2e313131313333333333333333333333333333333131312e2e2e2d2d2c2c2c2c2c2b2b2b2b2b2d2d2f2f2f2f2f2f2f2f2d2d2b2b2b,0x2a2a2a2b2b2b2b2b2b2b2c2c2c2e2e2e3131313131313131313131313131312e2e2e2e2c2c2c2b2b2b2b2b2b2a2a2a2a2a2a2c2c2d2d2d2d2d2d2d2d2c2c2a2a,0x2828292929292a2a2a2a2a2a2a2a2c2c2c2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2c2c2c2c2a2a2a2a2a2a2a29292929282828282a2a2a2b2b2b2b2b2a2a2a2a28,0x2626262626272727272727272828292929292c2c2c2c2c2c2c2c2c2c2c2c2c2c2c29292928282827272727272727262626262627272828282829282828282726,0x24242424252525252525262626262627272727282828282828282828282828282828272727262626262625252525252524242424252526262627272626262525,0x22222222222222222323232323242424242424252525252525252525252525252525242424242424242323232322222222222222222222232424242424232322,0x1f1f1f1f1f1f1f20202020212121212121212121222222222222222222222222222222212121212121212121202020201f1f1f1f1f1f1f202020202120202020,0x1d1c1c1c1c1c1c1c1d1d1d1d1e1e1e1e1e1e1e1e1e1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1e1e1e1e1e1e1e1e1e1d1d1d1d1c1c1c1c1c1c1c1d1d1d1d1d1d1d1d,0x1818181919191919191a1a1a1a1a1a1a1a1a1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1a1a1a1a1a1a1a1a1a1a191919191918181818191a1a1919,0x14141414141414141515151515151515161616161616161616161616161616161616161616161616161616161515151515151515141414141414141515151515,0xf0f0f0f0f0f0f0f0f0f10101010101010101010101010101010101010101010101010101010101010101010101010101010100f0f0f0f0f0f0f0f0f0f0f100f,0x6060707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707060606,0x0,0x0,0x0,0x0,0x0,0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c000000000000000000000000000000000000000000,0x909091212121212121212121212121212120909090900000000000000000000000000000000,0xe0e0e0e1515151515151515151515151515150e0e0e00000000000000000000000000000000,0x9090911111111161616161616161616161616161616111111090909000000000000000000000000,0xe0e0e141414181818181818181818181818181818141414140e0e0e0000000000000000000000,0x707071111111616161919191919191919191919191919191616161611110707070000000000000000,0xb0b0b1313181818181b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1818181313130b0b0b00000000000000,0xe0e151515191919191c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1919191515150e0e00000000000000,0x7070711111616161a1a1a1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1a1a1a1a1616161111070700000000,0xb0b1313131818181b1b1b1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1b1b1b1b18181313130b0b000000,0xe0e14141419191c1c1c1c2020202020202020202020202020201c1c1c1919191414140e0e0000,0x400000000000000000000000000000000000000000000000404101016161a1a1a1d1d1d1d2121212121212121212121212121211d1d1d1a1a1a161610101004,0x90000000000000000000000000000000000000000000000090912121217171a1a1a1e1e1e2222222222222222222222222222221e1e1e1e1a1a1a1717121209,0xd0d00000000000000000000000000000000000000000000000d0d13131818181c1c1c1f1f1f2222222222222222222222222222221f1f1f1f1c1c1818181313,0x1510100000000000000000000000000000000000000000000000101015151919191d1d202020202323232323232323232323232323232020201d1d1d19191915,0x161611110800000000000000000000000000000000000000000808111116161a1a1e1e1e212121212424242424242424242424242424242121211e1e1e1a1a16,0x171713130b0b00000000000000000000000000000000000000000b13131717171b1b1f1f1f222222242424242424242424242424242424222222221f1f1f1b1b,0x1c181813130e0e000000000000000000000000000000000000000e0e131318181c1c1c2020202222222525252525252525252525252525252222222220201c1c,0x1c1c181814140e0e020200000000000000000000000000000002020e0e141418181c1c1c1f1f232323232525252525252525252525252525252323231f1f1f1c,0x1d1d19191915151008080000000000000000000000000000000008081010151519191d1d20202022222222252525252525252525252525252525222222202020,0x201c1c1919151511110b0b000000000000000000000000000000000b0b1115151919191c1c202020232323252525252525252525252525252525232323232020,0x1f1d1d1d1a1a161612120c0c0000000000000000000000000000000c0c121216161a1a1d1d1d1f1f1f222222242424242424242424242424242424222222221f,0x20201d1d1d1919161612120e0e0400000000000000000000000004040e0e1212161619191d1d1d20202222222225252525252525252525252525252522222220,0x1f1f1f1d1d1a1a1a1717130f0f080800000000000000000000000008080f0f131317171a1a1d1d1f1f1f22222222242424242424242424242424242424222222,0x221f1f1f1d1d1a1a161613130f0f0a0a0000000000000000000000000a0a0f0f1316161a1a1a1d1d1f1f1f222222232323232323232323232323232323222222,0x21211f1f1c1c1c19191717141410100c0c0000000000000000000000000c10101414171719191c1c1c1f1f1f2121212323232323232323232323232323232121,0x20201e1e1e1b1b1b1a1a1717131310100c0606000000000000000000060c0c1010131317171a1a1b1b1b1e1e2020202022222222222222222222222222222220,0x1f1f1f1d1d1d1b1b19191916161411110d0d0808000000000000000008080d0d11111414161619191b1b1d1d1d1f1f1f1f212121212121212121212121212121,0x1f1f1f1f1d1d1d1a1a18181515131310100d0d0909000000000000000009090d0d10101315151818181a1a1d1d1d1f1f1f202020202020202020202020202020,0x201e1e1e1e1b1b19191917171515131310100c0c0a0303000000000003030a0a0c10101313151517171919191b1b1b1e1e1e2020202020202020202020202020,0x1e1e1c1c1c1a1a1a1818181717141412120f0f0d0a0a0606000000000006060a0d0d0f0f1212141417171818181a1a1c1c1c1c1e1e1e1e1e1e1e1e1e1e1e1e1e,0x1d1d1d1a1a1a18181817171515151313110e0e0c0c0909070700000000000709090c0c0e0e11111313151517171818181a1a1a1a1d1d1d1d1d1d1d1d1d1d1d1d,0x1a1a1a191919191717171616141411110f0f0d0d0c0c0a0a07010101010107070a0a0c0c0d0d0f111114141416161717171919191a1a1a1a1a1a1a1a1a1a1a1a,0x17171717151515151414131313121210100e0e0c0c0b0b0906060202020202060609090b0c0c0e0e101012121313131414141515151717171717171717171717,0x13131313131313131111110f0f0f0e0e0d0d0c0c0a0a0907070505030303030305050709090a0a0c0c0d0d0e0e0f0f0f11111313131313131313131313131313,0xe0e0e0e0e0e0d0d0d0d0d0d0b0b0b0b0b0a0a08080806060606050504040404040506060606080808080a0a0b0b0b0b0d0d0d0d0d0d0d0e0e0e0e0e0e0e0e0e,0x7070707070707070707070707060606060505050505050505040404030303030304040404050505050505050606060606070707070707070707070707070707,0x0,0x0,0x2020202020202020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020202,0xd0d0d0d0d0d0d0d0d090909090606060303000000000000000000000000000000000000000000000000000000000000000003030606060909090d0d0d0d0d0d,0xf0f0f0f0f0f0f0f0f0f0d0d0d0d0909060606030300000000000000000000000000000000000000000000000000000003030606060909090d0d0d0f0f0f0f0f,0x12121212121212121212120f0f0f0c0c0c080808050500000000000000000000000000000000000000000000000000000005050808080c0c0f0f0f0f12121212,0x1414141414141414141414141111110d0d0d0a0a06060600000000000000000000000000000000000000000000000000000006060a0a0d0d0d11111111141414,0x151515151515151515151515121212120f0f0f0b0b07070000000000000000000000000000000000000000000000000000000707070b0b0f0f0f121212151515,0x161616161616161616161616161313131310100d0d0d080800000000000000000000000000000000000000000000000000000008080d0d0d1010101313131616,0x17171717171717171717171717171414141111110c0c0c080800000000000000000000000000000000000000000000000000000008080c0c0c11111414141417,0x1818181818181818181818181818181515151111110e0e08080800000000000000000000000000000000000000000000000000000008080e0e11111115151515,0x191919191919191919191919191919151515151212120e0e08080000000000000000000000000000000000000000000000000000000808080e0e121212151515,0x161919191919191919191919191919191616161613130f0f0f070700000000000000000000000000000000000000000000000000000007070f0f0f1313131616,0x17171a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1717171313130e0e0e060600000000000000000000000000000000000000000000000000000006060e0e0e13131717,0x1717171b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1717171313130e0e05050500000000000000000000000000000000000000000000000000000005050e0e13131317,0x1717171b1b1b1b1b1b1b1b1b1b1b1b1b1b1b171717171212120c0c04040000000000000000000000000000000000000000000000000000000404040c0c121212,0x121616161a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1616161612120c0c0c020200000000000000000000000000000000000000000000000000000002020c0c0c1212,0x12161616161a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1616161212120b0b0b000000000000000000000000000000000000000000000000000000000000000b0b0b12,0x1212171717171b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1717171212120c0c00000000000000000000000000000000000000000000000000000000000000000c0c12,0x1212121616161a1a1a1a1a1a1a1a1a1a1a1a1a1a1a161616161212120c0c00000000000000000000000000000000000000000000000000000000000000000c0c,0xb1111111616161a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1616161611110b0b0b000000000000000000000000000000000000000000000000000000000000000b0b,0xb0b1111171717171b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1717171111110b0b0b000000000000000000000000000000000000000000000000000000000000000b,0xa0a111111161616161a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1616161111110a0a0000000000000000000000000000000000000000000000000000000000000000,0x9091010101616161a1a1a1a1a1a1a1a1a1a1a1a1a1a1a16161616101010090900000000000000000000000000000000000000000000000000000000000000,0x808080f0f0f151515191919191919191919191919191919151515150f0f080808000000000000000000000000000000000000000000000000000000000000,0x606060f0f141414141818181818181818181818181818181414140f0f0f0606060000000000000000000000000000000000000000000000000000000000,0x6060e0e0e141414141919191919191919191919191919191414140e0e0e06060000000000000000000000000000000000000000000000000000000000,0xe0e0e131313181818181818181818181818181818131313130e0e0e000000000000000000000000000000000000000000000000000000000000,0xd0d0d121212161616161616161616161616161616121212120d0d000000000000000000000000000000000000000000000000000000000000,0xb0b121212121616161616161616161616161616161212120b0b0b0000000000000000000000000000000000000000000000000000000000,0x909091010101015151515151515151515151515151510101009090900000000000000000000000000000000000000000000000000000000,0x707070e0e0e1313131313131313131313131313130e0e0e0e070707000000000000000000000000000000000000000000000000000000,0x202020d0d0d1212121212121212121212121212120d0d0d0d0202000000000000000000000000000000000000000000000000000000,0xb0b0b0b1010101010101010101010101010100b0b0b0000000000000000000000000000000000000000000000000000000000,0xa0a0a0a0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0a0a0a00000000000000000000000000000000000000000000000000000000,0x505050e0e0e0e0e0e0e0e0e0e0e0e0e0e0e05050505000000000000000000000000000000000000000000000000000000,0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b000000000000000000000000000000000000000000000000000000000000,0x505050505050505050505050505050000000000000000000000000000000000000000000000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x6060606060606060606060606060606060606060606060606070707070707070707070707070707060606060606060606060606060606060606060606060606,0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0c0c0c0c0c0c0c0c0c0c0c0c,0x10111110101010101010111111111111121212121212121212121213131313131313131313131313131312121212121212121212121111111111101010101010,0x14141515141313131314141414141515151515151516161616161616161616161616161616161616161616161616161616151515151515141414141414131313,0x16171717171716161616161717171717171818181818191919191919191919191919191919191919191919191919191919181818181817171717171716161616,0x18181a1a1b1a1a18181818181818191919191a1a1a1a1a1b1b1c1c1c1c1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1c1c1c1b1b1b1a1a1a1a1a191919191818181818,0x1a1a1a1c1d1d1c1c1a1a1a1a1a1b1b1b1b1c1c1c1c1d1d1e1e1e202020202121212121212121212121212121212020201e1e1e1d1d1c1c1c1c1c1b1b1b1a1a1a,0x1b1b1b1e1e1f1f1e1b1b1b1b1c1c1c1c1d1d1d1e1e1e1f1f202020222222252525252525252525252525252525222222222020201f1f1e1e1d1d1d1d1c1c1c1c,0x1c1b1b1b20202120201b1b1b1b1c1c1c1d1d1d1d1f1f2121212323232525252727272727272727272727272727272525252523232121211f1f1d1d1d1d1c1c1c,0x1d1c1c1c1c22222222221c1c1c1d1d1e1e1e1e1f1f212124242425252727272729292929292929292929292929292927272725252524242421211f1f1e1e1e1e,0x1d1d1c1c1c1c22232322221c1c1c1d1d1e1e1e1e212123232525272727292929292a2a2a2a2a2a2a2a2a2a2a2a2a2a2a292929272727252523232321211e1e1e,0x1e1d1d1c1c1c24242525241c1c1c1c1d1d1e1e20222225252527272929292a2a2a2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2a2a2a2a29292927272525222220201e,0x1f1f1d1d1c1c1c24242624241c1c1c1c1d1f1f2121242426262828282a2a2a2c2c2c2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2c2c2c2c2a2a282828262624242121,0x221f1f1d1b1b1b1b21212621211b1b1b1d1d1f1f2222252527272929292b2b2d2d2d2d2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2d2d2d2b2b2b2929292727252522,0x2320201d1d1b1b1b1b20232320201b1b1b1d1d20202323262627272a2a2c2c2c2e2e2e2e3030303030303030303030303030302e2e2e2c2c2c2a2a2727272626,0x242421211e1e1b1b1b1e1e23231e1b1b1b1b1e1e21212427272828282b2b2d2d2d2e2e2e3131313131313131313131313131312e2e2e2e2d2d2d2b2b28282727,0x26242422221f1f1b1818181821181818181b1b1f22222424262629292b2b2b2e2e2e2f2f2f3131313131313131313131313131312f2f2f2f2e2e2b2b2b292926,0x2727242422221f1c1c1717171720171717171c1f1f2222242427272a2a2c2c2c2e2e303030303232323232323232323232323232323030302e2e2e2c2c2c2a2a,0x2a28282522221e1e1b1b1818181d1d1818181b1b1e1e2222252528282a2a2c2c2e2e2e303030303333333333333333333333333333333030302e2e2e2c2c2a2a,0x2a2727252522221f1f1b1b17171719191717171b1b1f1f22222527272a2a2a2c2c2f2f2f313131323232323232323232323232323232313131312f2f2f2c2c2a,0x2a2a2828252521211e1e1b1616111111111116161b1b1e2121252528282a2a2d2d2d2e2e2e313131333333333333333333333333333333313131312e2e2d2d2d,0x2c2a2a2727242422221d1a1a15150f0f0f0f0f15151a1d1d2222242427272a2a2c2c2c2f2f313131313333333333333333333333333333333131312f2f2f2c2c,0x2b29292926262421211d1d1a1a14140d0d0d0d0d141a1a1d1d21212424262629292b2b2e2e2e303030303232323232323232323232323232323030302e2e2e2b,0x2c2c29292626232320201c1c1818120a0a0a0a0a121218181c1c20202326262929292c2c2e2e2e303030313131313131313131313131313131303030302e2e2e,0x2b2b2b2828262622221f1f1b1b1611110606060606111116161b1f1f2222262628282b2b2b2d2d2d2f2f2f3131313131313131313131313131312f2f2f2f2d2d,0x2c2a2a2a2727252521211e1e1a15150e0e00000000000e0e151a1a1e1e2121252527272a2a2a2c2c2e2e2e2e3030303030303030303030303030302e2e2e2c2c,0x2b2b29292626262424201d1d191913130b0b00000000000b131319191d1d20202424262629292b2b2b2e2e2e2e2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2e2e2e2b,0x2b2b2b2828252523231f1f1c1c181811110600000000000606111118181c1c1f232325252528282b2b2b2d2d2d2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2d2d2d2d,0x2c2a2a282828242422221e1e1a1a15150e0000000000000000000e0e151a1a1e1e222224242828282a2a2a2c2c2c2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2c2c2c,0x2b292929272727232321211d1d1919130a0a0000000000000000000a131319191d1d2121232327272729292b2b2b2b2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2b2b,0x2a2a28282825252323231f1f1c16161010030300000000000000000303101016161c1c1f1f232325252828282a2a2a2a2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2a,0x292929272727242422221e1e1a1a15150d0d0000000000000000000000000d0d15151a1e1e22222224242727272929292b2b2b2b2b2b2b2b2b2b2b2b2b2b2b29,0x2828282825252323231f1f1d1d17171212070700000000000000000000000007121217171d1d1f1f2323232525252828282a2a2a2a2a2a2a2a2a2a2a2a2a2a2a,0x292727272424242222221e1e1a1a15150d0d0000000000000000000000000000000d0d15151a1a1e1e2222222424272727272929292929292929292929292929,0x28282525252323231f1f1c1c1c1717120707000000000000000000000000000000000707121217171c1c1f1f2323232525252528282828282828282828282828,0x2525242424242121211e1e191914140d0d00000000000000000000000000000000000000000d14141919191e1e21212124242425252525252525252525252525,0x242424222222221e1e1a1a1a161610100303000000000000000000000000000000000000000303101016161a1a1a1e1e1e222222242424242424242424242424,0x222222221f1f1f1b1b1b171717121209090000000000000000000000000000000000000000000000090912121717171b1b1f1f1f1f2222222222222222222222,0x1e1e1e1e1e1b1b1b17171712120c0c0c0000000000000000000000000000000000000000000000000000000c0c12121717171b1b1b1b1e1e1e1e1e1e1e1e1e1e,0x1a1a1a1a1a171717171313130d0d03030000000000000000000000000000000000000000000000000000000303030d0d1313131717171a1a1a1a1a1a1a1a1a1a,0x161616161616121212120e0e070707000000000000000000000000000000000000000000000000000000000000000707070e0e0e121212161616161616161616,0x121212121212120e0e0e0909090000000000000000000000000000000000000000000000000000000000000000000000000009090e0e0e0e1212121212121212,0xe0e0e0e0e0e0e0e0a0a0a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0a0a0a0e0e0e0e0e0e0e,0x12121212121212120b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0a0a0a0a0a0a0a0a0a0a0a0a0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b12121212121212,0x13131313131313131313131313131312121212121212121212121111111111111112111111111111111212121212121212121212131313131313131313131313,0x19191919191919191919181818181818181818181817171717171716161616161616171616161616161617171717171718181818181818181818181919191919,0x1e1e1e1e1e1e1e1e1e1e1e1d1d1d1d1d1d1d1d1c1c1c1c1c1c1b1b1b1b1a1a1a1a1a1b1b1a1a1a1a1a1b1b1b1b1c1c1c1c1c1c1d1d1d1d1d1d1d1d1d1e1e1e1e,0x22222222222222222222222222222222222221212121202020201f1f1f1f1e1e1e1e1e1f1f1e1e1e1e1e1f1f1f1f202020212121212122222222222222222222,0x26262626262626262626262625252525252524242424242323232322222222212121222222222221212121222222232323232424242424252525252525262626,0x2d2d2d2d2d2d2d2d2d2d2d2d2d292929292929282828282827272727262625252524242424252424242425252526262727272728282828282929292929292d2d,0x31313131313131313131313131312e2e2e2c2c2c2b2b2b2b2b2a2a29292928282727272727272727272727272828292929292a2a2b2b2b2b2c2c2c2e2e2e2e31,0x3434343434343434343434343434323232322f2f2f2d2d2c2c2b2b2b2b2a2a29292929292a2a2a2a2a2929292929292a2a2b2b2b2c2c2c2d2d2f2f2f32323234,0x3838383838383838383838383838383535353533332f2f2f2e2e2e2e2d2d2c2c2c2c2b2b2b2c2c2d2c2c2b2b2b2b2c2c2c2d2d2e2e2e2e2f2f2f333333353535,0x383a3a3a3a3a3a3a3a3a3a3a3a3a3a3a383838353535313131313130302f2f2e2e2e2d2d2d2d2f2f2f2f2f2d2d2d2e2e2e2e2f2f303031313131313535383838,0x3a3a3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3a3a3a373737333332323231313030302f2f2f2f2f2f31313131312f2f2f2f2f303030303131323233333737373a3a,0x3b3b3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3b3b3b3b3838383535343433333232323231313131323333333333323231313131323232333334343435353838383b,0x3d3d3d3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3d3d3d3d3a3a373737353534343434333332323234343535353535343432323233333434343435353737373a3a3a,0x3e3e3e3e3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3e3e3e3b3b3b393939363635353535343433333336363636373636363633333334343535353536363939393b3b,0x3c3f3f3f3f4040404040404040404040404040403f3f3f3c3c3c3a3a37373737373635353434343437373839393838373434343435353636373737373a3a3c3c,0x3d3d404040414141414141414141414141414141404040403d3d3d3b3b383838383737363635353535393a3a3a3a3a39393535353536363738383838383b3b3d,0x3e3e3e404040434343434343434343434343434343404040403e3e3c3c3c39393939383837373737383a3a3b3b3b3b3b3a3a38383737373838393939393c3c3c,0x3d3f3f414141414343434343434343434343434343434141413f3f3f3d3d3d3a3a3939393938383839393c3c3c3c3d3c3c3c3c3938383838393939393a3a3d3d,0x3e3f3f3f424242424444444444444444444444444444444242423f3f3f3e3e3b3b3b393939383838383b3b3d3d3e3f3f3e3e3d3b3b38383838393939393b3b3e,0x3f3f404040424242444444444444444444444444444444424242424040403f3f3c3c3a3a3939393939393d3d3f3f3f3f3f3f3f3f3d3d39393939393a3a3c3c3c,0x3e3e3e4040404343434444444444444444444444444444444343434340403e3e3e3c3c3a3a3939383838383d3f3f40404140403f3f3d3d38383839393a3a3c3c,0x3c3e3e3e4040424242424444444444444444444444444444444242424040403e3e3e3c3c393938383838383e3e4040404041404040403e38383838383839393c,0x3b3b3e3e404040424242424343434343434343434343434343434242424040403e3e3b3b3b3a3a39383838383d3d40404141414141403d3d3838383839393a3a,0x3b3b3b3e3e404040414141434343434343434343434343434343414141414040403e3e3b3b39393838373737373b3b40414142424140403b3b37373737383939,0x393c3c3e3e3e3f3f3f414141434343434343434343434343434343414141413f3f3e3e3e3c3c3939383837373737393f3f41414241413f3f3939373737383839,0x39393c3c3d3d3d3f3f414141414343434343434343434343434343434141413f3f3f3d3d3d3c3c39393838373736363640404242424242404036363637373838,0x373a3a3b3b3d3d3f3f3f414141414343434343434343434343434343434141413f3f3f3d3d3b3b3b3a3a373636343434343f3f42444442423f34343434363637,0x3639393b3b3b3d3d3f3f3f414141424242424242424242424242424242414141413f3f3f3d3d3b3b393936363535343434343e43434646433e3e343434343535,0x373739393b3b3d3d3d3f3f3f404040424242424242424242424242424242404040403f3f3d3d3d3b3b3939373735353434343d3d47474847473d3d3434343535,0x34373739393b3b3c3c3c3e3e404040404242424242424242424242424242424040403e3e3e3c3c3c3b3b393937373434333333373748484a4848373733333334,0x3434363638383a3a3c3c3e3e3e404040404141414141414141414141414141414040403e3e3e3c3c3a3a3a3838363434323231313131484c4c48483131313232,0x3134343638383a3a3a3c3c3d3d3d3f3f3f4040404040404040404040404040403f3f3f3f3d3d3d3c3c3a3a383836363434313131313748484c4c483737313131,0x3133333535373739393b3b3b3d3d3d3e3e3e3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3e3e3e3e3d3d3b3b3b39393737353533333131313a3a45454e45453a3a3131,0x313133333535373739393a3a3a3c3c3d3d3d3d3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3d3d3d3c3c3c3a3a3a39393737353533333131313c3c40404b40403c3c31,0x30303032323434363638383a3a3b3b3b3c3c3c3c3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3c3c3c3b3b3b3a3a3838383636343232303030303d3d41474741413d30,0x34343232323234353536363638383a3a3a3b3b3b3d3d3d3d3d3d3d3d3d3d3d3d3d3d3d3b3b3b3b3a3a3a38383636353534343232323234343e42424545423e3e,0x3e35353131313333343436363636363838383939393b3b3b3b3b3b3b3b3b3b3b3b3b3b3b39393939383836363636363434333331313131353e3e42424442423e,0x3d3d342f2f2f2f3131333334343636363636383838383939393939393939393939393939393838383636363636363434333331312f2f2f34343d3d4040424040,0x3d3b31312e2e2e2e30303131323234343434343535353537373737373737373737373737373735353534343434343232323131302e2e2e2e31313b3b3d40403d,0x393636292929292b2b2d30303131313232323232333333343434343434343434343434343434333333333232323232313130302d2d2b2b292929293639393d3d,0x38383333262626282829292b2b2c2c2d2d2d2d2d2d2f2f2f3030303030303030303030303030302f2f2f2f2d2d2d2d2d2c2c2b2b29292828262626333338383a] : Array ℕ)[i]?.getD 0) >>> (8*k.val))%256

def p0 : Array SexticBands.Piece := #[⟨3276800,[F 14 16,F 16 21,F 21 32,F 32 39],[F 11 40]⟩,⟨6553600,[F 16 17,F 17 18,F 18 20,F 20 24,F 24 30,F 30 36],[F 10 40,F 40 42]⟩,⟨9830400,[F 20 21,F 21 22,F 22 23,F 23 25,F 25 27,F 27 30,F 30 32,F 32 33,F 33 34],[F 9 40,F 40 43]⟩,⟨13107200,[],[F 9 40,F 40 44]⟩,⟨16384000,[],[F 8 40,F 40 44,F 44 45,F 45 46]⟩,⟨19660800,[],[F 8 40,F 40 45,F 45 46,F 46 47]⟩,⟨22937600,[],[F 8 40,F 40 46,F 46 47,F 47 48]⟩,⟨26214400,[],[F 7 13,F 13 41,F 41 47,F 47 48,F 48 49]⟩,⟨29491200,[],[F 7 17,F 17 41,F 41 47,F 47 49]⟩,⟨32768000,[],[F 7 20,F 20 42,F 42 48,F 48 50]⟩,⟨36044800,[],[F 7 23,F 23 43,F 43 49,F 49 51]⟩,⟨39321600,[],[F 7 25,F 25 43,F 43 49,F 49 51,F 51 52]⟩]
def p1 : Array SexticBands.Piece := #[⟨3276800,[T 0 3,F 15 16,F 16 19,F 19 26,F 26 38],[T 0 3,F 13 40]⟩,⟨6553600,[T 0 3,F 18 19,F 19 21,F 21 24,F 24 29,F 29 35,F 35 36],[T 0 4,F 12 40,F 40 41,F 41 42]⟩,⟨9830400,[T 0 3,⟨⟨22,23⟩,false,9830400⟩,F 23 24,F 24 25,F 25 26,F 26 28,F 28 30,F 30 31,F 31 32,F 32 33],[T 0 4,F 11 40,F 40 43]⟩,⟨13107200,[T 0 3],[T 0 4,F 10 40,F 40 43,F 43 44]⟩,⟨16384000,[T 0 3],[T 0 5,F 10 40,F 40 44,F 44 45]⟩,⟨19660800,[T 0 3],[T 0 5,F 10 40,F 40 45,F 45 46]⟩,⟨22937600,[T 0 3],[T 0 5,F 9 40,F 40 45,F 45 47]⟩,⟨26214400,[T 0 3],[T 0 5,F 9 40,F 40 46,F 46 48]⟩,⟨29491200,[T 0 3],[T 0 5,F 9 40,F 40 47,F 47 49]⟩,⟨32768000,[T 0 3],[T 0 5,F 8 9,F 9 40,F 40 47,F 47 49,F 49 50]⟩,⟨36044800,[T 0 3],[T 0 6,F 8 14,F 14 41,F 41 48,F 48 50,F 50 51]⟩,⟨39321600,[T 0 3],[T 0 6,F 8 18,F 18 41,F 41 48,F 48 51,F 51 52]⟩]
def p2 : Array SexticBands.Piece := #[⟨3276800,[T 0 5,F 17 19,F 19 24,F 24 35,F 35 38],[T 0 5,F 14 40]⟩,⟨6553600,[T 0 5,F 20 21,F 21 23,F 23 26,F 26 31,F 31 35],[T 0 6,F 13 40,F 40 41]⟩,⟨9830400,[T 0 5,⟨⟨25,26⟩,false,9830400⟩,F 26 27,F 27 28,F 28 29,F 29 30,⟨⟨30,31⟩,false,9830400⟩],[T 0 7,F 13 40,F 40 42,F 42 43]⟩,⟨13107200,[T 0 5],[T 0 7,F 12 40,F 40 43,F 43 44]⟩,⟨16384000,[T 0 5],[T 0 7,F 11 40,F 40 44,F 44 45]⟩,⟨19660800,[T 0 5],[T 0 8,F 11 40,F 40 45,F 45 46]⟩,⟨22937600,[T 0 5,T 5 6],[T 0 8,F 10 40,F 40 45,F 45 47]⟩,⟨26214400,[T 0 5,T 5 6,T 6 7],[T 0 8,F 10 40,F 40 46,F 46 48]⟩,⟨29491200,[T 0 6,T 6 7],[T 0 9,F 9 12,F 12 40,F 40 46,F 46 48,F 48 49]⟩,⟨32768000,[T 0 6,T 6 7],[T 0 9,F 9 19,F 19 41,F 41 47,F 47 49,F 49 50]⟩,⟨36044800,[T 0 6,T 6 7],[F 0 10,F 10 40,F 40 47,F 47 50,F 50 51]⟩,⟨39321600,[T 0 7],[F 0 13,F 13 40,F 40 48,F 48 50,F 50 51]⟩]
def p3 : Array SexticBands.Piece := #[⟨3276800,[T 0 6,F 18 19,⟨⟨19,22⟩,false,3276800⟩,F 22 29,F 29 37],[T 0 6,F 16 39]⟩,⟨6553600,[T 0 6,F 22 23,F 23 25,F 25 28,F 28 32,F 32 34],[T 0 8,F 15 39,F 39 41]⟩,⟨9830400,[T 0 6],[T 0 9,F 14 39,F 39 42]⟩,⟨13107200,[T 0 6,T 6 7],[T 0 9,F 13 39,F 39 43]⟩,⟨16384000,[T 0 6,T 6 8],[T 0 10,F 12 39,F 39 43,F 43 44,F 44 45]⟩,⟨19660800,[T 0 7,T 7 8],[T 0 10,T 10 11,F 12 39,F 39 44,F 44 45,F 45 46]⟩,⟨22937600,[T 0 8],[T 0 11,F 11 39,F 39 45,F 45 46,F 46 47]⟩,⟨26214400,[T 0 8,T 8 9],[T 0 11,F 11 39,F 39 45,F 45 47,F 47 48]⟩,⟨29491200,[T 0 9],[T 0 12,F 12 40,F 40 46,F 46 48,F 48 49]⟩,⟨32768000,[T 0 9],[F 0 14,F 14 40,F 40 47,F 47 49]⟩,⟨36044800,[T 0 9,T 9 10],[F 0 16,F 16 40,F 40 47,F 47 49,F 49 50]⟩,⟨39321600,[T 0 9,T 9 10],[F 0 17,F 17 40,F 40 47,F 47 50,F 50 51]⟩]
def p4 : Array SexticBands.Piece := #[⟨3276800,[T 0 8,F 20 21,F 21 24,F 24 31,F 31 36],[T 0 8,F 18 39]⟩,⟨6553600,[T 0 8,F 24 25,F 25 26,F 26 28,F 28 30,F 30 32,F 32 33],[T 0 10,F 16 39,F 39 40]⟩,⟨9830400,[T 0 8],[T 0 11,F 15 39,F 39 41,F 41 42]⟩,⟨13107200,[T 0 8,T 8 9],[T 0 11,T 11 12,T 12 13,T 13 14,F 14 39,F 39 42,F 42 43]⟩,⟨16384000,[T 0 9],[T 0 12,T 12 13,F 13 39,F 39 43,F 43 44]⟩,⟨19660800,[T 0 9,T 9 10],[T 0 13,F 13 39,F 39 44,F 44 45]⟩,⟨22937600,[T 0 10],[T 0 13,F 13 39,F 39 44,F 44 46]⟩,⟨26214400,[T 0 10,T 10 11],[T 0 14,F 14 39,F 39 45,F 45 47]⟩,⟨29491200,[T 0 11],[F 0 16,F 16 40,F 40 46,F 46 48]⟩,⟨32768000,[T 0 11],[F 0 18,F 18 40,F 40 46,F 46 48,F 48 49]⟩,⟨36044800,[T 0 11,T 11 12],[F 0 19,F 19 40,F 40 47,F 47 49,F 49 50]⟩,⟨39321600,[T 0 12],[F 0 21,F 21 41,F 41 48,F 48 50,F 50 51]⟩]
def p5 : Array SexticBands.Piece := #[⟨3276800,[T 0 9,F 22 23,F 23 26,F 26 33,F 33 36],[T 0 9,F 19 38]⟩,⟨6553600,[T 0 9,⟨⟨27,28⟩,false,6553600⟩,F 28 29,F 29 30,F 30 31],[T 0 11,T 11 12,T 12 13,T 13 14,F 18 38,F 38 40]⟩,⟨9830400,[T 0 9],[T 0 13,T 13 14,T 14 15,T 15 16,T 16 17,F 17 38,F 38 41]⟩,⟨13107200,[T 0 10],[T 0 13,T 13 15,F 15 38,F 38 42,F 42 43]⟩,⟨16384000,[T 0 10,T 10 11],[T 0 14,F 14 38,F 38 42,F 42 43,F 43 44]⟩,⟨19660800,[T 0 11],[T 0 15,F 15 39,F 39 43,F 43 44,F 44 45]⟩,⟨22937600,[T 0 12],[T 0 15,F 15 39,F 39 44,F 44 45,F 45 46]⟩,⟨26214400,[T 0 12],[T 0 16,F 16 39,F 39 45,F 45 46,F 46 47]⟩,⟨29491200,[T 0 13],[F 0 18,F 18 39,F 39 45,F 45 47,F 47 48]⟩,⟨32768000,[T 0 13],[F 0 20,F 20 40,F 40 46,F 46 48,F 48 49]⟩,⟨36044800,[T 0 13],[F 0 23,F 23 41,F 41 47,F 47 49,F 49 50]⟩,⟨39321600,[T 0 14],[F 0 25,F 25 42,F 42 48,F 48 50]⟩]
def p6 : Array SexticBands.Piece := #[⟨3276800,[T 0 11,F 24 25,F 25 28,F 28 34,⟨⟨34,35⟩,false,3276800⟩],[T 0 11,F 21 37]⟩,⟨6553600,[T 0 11],[T 0 13,T 13 14,T 14 15,T 15 16,T 16 17,T 17 18,T 18 19,F 19 38,F 38 39]⟩,⟨9830400,[T 0 11],[T 0 14,T 14 16,T 16 18,F 18 38,F 38 40,F 40 41]⟩,⟨13107200,[T 0 11],[T 0 15,T 15 17,F 17 38,F 38 41,F 41 42]⟩,⟨16384000,[T 0 12],[T 0 16,F 16 38,F 38 42,F 42 43]⟩,⟨19660800,[T 0 13],[T 0 17,F 17 38,F 38 43,F 43 44]⟩,⟨22937600,[T 0 13],[T 0 18,F 18 38,F 38 43,F 43 45]⟩,⟨26214400,[T 0 14],[T 0 18,F 18 39,F 39 44,F 44 46]⟩,⟨29491200,[T 0 14],[F 0 20,F 20 39,F 39 45,F 45 47]⟩,⟨32768000,[T 0 15],[F 0 23,F 23 40,F 40 46,F 46 48]⟩,⟨36044800,[T 0 15],[F 0 25,F 25 41,F 41 46,F 46 48,F 48 49]⟩,⟨39321600,[T 0 16],[F 0 28,F 28 42,F 42 47,F 47 49,F 49 50]⟩]
def p7 : Array SexticBands.Piece := #[⟨3276800,[T 0 12,⟨⟨27,29⟩,false,3276800⟩,F 29 32,F 32 33],[T 0 12,T 12 13,T 13 14,T 14 15,T 15 16,T 16 17,T 17 18,T 18 19,T 19 20,F 22 36]⟩,⟨6553600,[T 0 12],[T 0 15,T 15 17,T 17 19,T 19 20,T 20 21,F 21 37,F 37 38]⟩,⟨9830400,[T 0 12],[T 0 16,T 16 19,F 19 37,F 37 39,F 39 40]⟩,⟨13107200,[T 0 12],[T 0 17,F 17 37,F 37 40,F 40 41]⟩,⟨16384000,[T 0 13],[T 0 18,F 18 37,F 37 41,F 41 42,F 42 43]⟩,⟨19660800,[T 0 14],[T 0 19,F 19 38,F 38 42,F 42 43,F 43 44]⟩,⟨22937600,[T 0 15],[T 0 20,F 20 38,F 38 43,F 43 44,F 44 45]⟩,⟨26214400,[T 0 15],[T 0 20,F 20 39,F 39 44,F 44 45,F 45 46]⟩,⟨29491200,[T 0 16],[F 0 22,F 22 39,F 39 44,F 44 46,F 46 47]⟩,⟨32768000,[T 0 16],[F 0 25,F 25 41,F 41 46,F 46 47,F 47 48]⟩,⟨36044800,[T 0 17],[F 0 28,F 28 42,F 42 46,F 46 48,F 48 49]⟩,⟨39321600,[T 0 17],[F 0 30,F 30 43,F 43 47,F 47 49]⟩]
def p8 : Array SexticBands.Piece := #[⟨3276800,[T 0 13],[T 0 13,T 13 15,T 15 17,T 17 19,T 19 20,T 20 21,T 21 22,T 22 23,T 23 24,F 24 35]⟩,⟨6553600,[T 0 13],[T 0 16,T 16 19,T 19 21,T 21 22,F 22 36,F 36 37]⟩,⟨9830400,[T 0 13],[T 0 18,T 18 21,F 21 36,F 36 39]⟩,⟨13107200,[T 0 13],[T 0 19,F 19 36,F 36 40,F 40 41]⟩,⟨16384000,[T 0 14],[T 0 20,F 20 37,F 37 41,F 41 42]⟩,⟨19660800,[T 0 15],[T 0 21,F 21 37,F 37 42,F 42 43]⟩,⟨22937600,[T 0 16],[T 0 21,F 21 38,F 38 42,F 42 44]⟩,⟨26214400,[T 0 17],[T 0 22,F 22 38,F 38 43,F 43 45]⟩,⟨29491200,[T 0 17],[F 0 24,F 24 39,F 39 44,F 44 46]⟩,⟨32768000,[T 0 18],[F 0 27,F 27 41,F 41 45,F 45 47]⟩,⟨36044800,[T 0 18],[F 0 30,F 30 42,F 42 46,F 46 47,F 47 48]⟩,⟨39321600,[T 0 19],[F 0 32,F 32 43,F 43 47,F 47 48,F 48 49]⟩]
def p9 : Array SexticBands.Piece := #[⟨3276800,[T 0 15,T 16 17,T 17 18,T 18 19,T 19 20,T 20 21],[T 0 15,T 15 18,T 18 20,T 20 22,T 22 23,T 23 24,T 24 25,T 25 26,F 26 34]⟩,⟨6553600,[T 0 15],[T 0 18,T 18 21,T 21 23,T 23 25,F 25 35,F 35 36]⟩,⟨9830400,[T 0 15],[T 0 19,T 19 23,F 23 35,F 35 38]⟩,⟨13107200,[T 0 15],[T 0 20,F 20 35,F 35 39,F 39 40]⟩,⟨16384000,[T 0 15],[T 0 21,F 21 36,F 36 40,F 40 41]⟩,⟨19660800,[T 0 16],[T 0 22,F 22 37,F 37 41,F 41 42]⟩,⟨22937600,[T 0 17],[T 0 23,F 23 38,F 38 42,F 42 43]⟩,⟨26214400,[T 0 18],[T 0 24,F 24 38,F 38 43,F 43 44,F 44 45]⟩,⟨29491200,[T 0 19],[F 0 26,F 26 39,F 39 44,F 44 45,F 45 46]⟩,⟨32768000,[T 0 19],[F 0 29,F 29 41,F 41 45,F 45 46]⟩,⟨36044800,[T 0 20],[F 0 31,F 31 42,F 42 46,F 46 47]⟩,⟨39321600,[T 0 20],[F 0 34,F 34 43,F 43 47,F 47 48]⟩]
def p10 : Array SexticBands.Piece := #[⟨3276800,[T 0 16,T 16 17,T 17 18,T 18 19,T 19 20,T 20 21,T 21 22,T 22 23,T 23 24],[T 0 16,T 16 20,T 20 22,T 22 24,T 24 25,T 25 26,T 26 27,T 27 28]⟩,⟨6553600,[T 0 16],[T 0 19,T 19 23,T 23 25,T 25 27,F 27 33,F 33 34,F 34 35]⟩,⟨9830400,[T 0 16],[T 0 20,T 20 24,F 24 34,F 34 36,F 36 37]⟩,⟨13107200,[T 0 16],[T 0 22,F 22 34,F 34 38,F 38 39]⟩,⟨16384000,[T 0 16],[T 0 23,F 23 36,F 36 39,F 39 40]⟩,⟨19660800,[T 0 17],[T 0 24,F 24 37,F 37 40,F 40 41,F 41 42]⟩,⟨22937600,[T 0 18],[T 0 25,F 25 37,F 37 41,F 41 42,F 42 43]⟩,⟨26214400,[T 0 19],[T 0 25,F 25 38,F 38 42,F 42 43,F 43 44]⟩,⟨29491200,[T 0 20],[F 0 27,F 27 39,F 39 43,F 43 44,F 44 45]⟩,⟨32768000,[T 0 20],[F 0 30,F 30 41,F 41 44,F 44 45,F 45 46]⟩,⟨36044800,[T 0 21],[F 0 33,F 33 42,F 42 45,F 45 46,F 46 47]⟩,⟨39321600,[T 0 22],[F 0 36,F 36 44,F 44 46,F 46 47]⟩]
def p11 : Array SexticBands.Piece := #[⟨3276800,[T 0 17,T 17 19,T 19 21,T 21 22,T 22 23,T 23 24,T 24 25],[T 0 17,T 17 21,T 21 24,T 24 26,T 26 27,T 27 28,T 28 29]⟩,⟨6553600,[T 0 17],[T 0 20,T 20 24,T 24 27,T 27 29,T 29 30,T 30 31]⟩,⟨9830400,[T 0 17],[T 0 22,T 22 26,F 26 32,F 32 35]⟩,⟨13107200,[T 0 17],[T 0 23,F 23 33,F 33 36,F 36 37]⟩,⟨16384000,[T 0 17],[T 0 24,F 24 35,F 35 38,F 38 39]⟩,⟨19660800,[T 0 18],[T 0 25,F 25 36,F 36 39,F 39 40]⟩,⟨22937600,[T 0 19],[T 0 26,F 26 37,F 37 40,F 40 41,F 41 42]⟩,⟨26214400,[T 0 20],[T 0 27,F 27 38,F 38 41,F 41 42,F 42 43]⟩,⟨29491200,[T 0 21],[T 0 28,F 28 39,F 39 42,F 42 43,F 43 44]⟩,⟨32768000,[T 0 22],[F 0 31,F 31 41,F 41 44,F 44 45]⟩,⟨36044800,[T 0 22],[F 0 34,F 34 42,F 42 45,F 45 46]⟩,⟨39321600,[T 0 23],[F 0 37,F 37 44,F 44 46,F 46 47]⟩]
def p12 : Array SexticBands.Piece := #[⟨3276800,[T 0 18,T 18 21,T 21 23,T 23 24,T 24 25,T 25 26,T 26 27],[T 0 18,T 18 23,T 23 26,T 26 28,T 28 29,T 29 30]⟩,⟨6553600,[T 0 18],[T 0 21,T 21 26,T 26 28,T 28 30,T 30 31,T 31 32]⟩,⟨9830400,[T 0 18],[T 0 23,T 23 28,T 28 30,T 30 32,T 32 33]⟩,⟨13107200,[T 0 18],[T 0 24,F 24 31,F 31 34,T 34 35,F 35 36]⟩,⟨16384000,[T 0 18],[T 0 26,F 26 34,F 34 37,F 37 38]⟩,⟨19660800,[T 0 19],[T 0 27,F 27 35,F 35 38,F 38 39]⟩,⟨22937600,[T 0 20],[T 0 28,F 28 37,F 37 40,F 40 41]⟩,⟨26214400,[T 0 21],[T 0 28,F 28 38,F 38 41,F 41 42]⟩,⟨29491200,[T 0 22],[F 0 30,F 30 39,F 39 42,F 42 43]⟩,⟨32768000,[T 0 23],[F 0 33,F 33 41,F 41 43,F 43 44]⟩,⟨36044800,[T 0 24],[F 0 36,F 36 42,F 42 44,F 44 45]⟩,⟨39321600,[T 0 24],[F 0 37,F 37 43,F 43 45,F 45 46]⟩]
def p13 : Array SexticBands.Piece := #[⟨3276800,[T 0 19,T 19 22,T 22 24,T 24 25,T 25 26,T 26 27],[T 0 19,T 19 24,T 24 27,T 27 29,T 29 30]⟩,⟨6553600,[T 0 19],[T 0 22,T 22 27,T 27 29,T 29 31,T 31 32]⟩,⟨9830400,[T 0 19],[T 0 24,T 24 29,T 29 31,T 31 32,T 32 33,T 33 34]⟩,⟨13107200,[T 0 19],[T 0 26,T 26 31,T 31 33,T 33 34,T 34 35]⟩,⟨16384000,[T 0 19],[T 0 27,F 27 33,T 33 35,T 35 36]⟩,⟨19660800,[T 0 20],[T 0 28,F 28 35,F 35 37,F 37 38]⟩,⟨22937600,[T 0 21],[T 0 29,F 29 36,F 36 39,F 39 40]⟩,⟨26214400,[T 0 22],[T 0 30,F 30 38,F 38 40,F 40 41]⟩,⟨29491200,[T 0 23],[F 0 31,F 31 39,F 39 41,F 41 42]⟩,⟨32768000,[T 0 24],[F 0 34,F 34 40,F 40 42,F 42 43]⟩,⟨36044800,[T 0 25],[F 0 35,F 35 41,F 41 43,F 43 44]⟩,⟨39321600,[T 0 26],[F 0 36,F 36 42,F 42 44,F 44 45]⟩]
def p14 : Array SexticBands.Piece := #[⟨3276800,[T 0 20,T 20 23,T 23 25,T 25 26,T 26 27,T 27 28],[T 0 20,T 20 25,T 25 28,T 28 29,T 29 30]⟩,⟨6553600,[T 0 20],[T 0 23,T 23 28,T 28 30,T 30 31,T 31 32]⟩,⟨9830400,[T 0 20],[T 0 25,T 25 30,T 30 32,T 32 33,T 33 34]⟩,⟨13107200,[T 0 20],[T 0 27,T 27 32,T 32 34,T 34 35]⟩,⟨16384000,[T 0 20],[T 0 28,T 28 33,T 33 35,T 35 36]⟩,⟨19660800,[T 0 21],[T 0 29,T 29 34,T 34 36,T 36 37]⟩,⟨22937600,[T 0 22],[T 0 30,F 30 36,T 36 38,T 38 39]⟩,⟨26214400,[T 0 23],[T 0 31,F 31 37,T 37 39,F 39 40]⟩,⟨29491200,[T 0 24],[T 0 32,F 32 38,F 38 40,F 40 41]⟩,⟨32768000,[T 0 25],[F 0 34,F 34 40,T 40 41,F 41 42]⟩,⟨36044800,[T 0 26],[F 0 35,F 35 41,T 41 42,F 42 43]⟩,⟨39321600,[T 0 27],[F 0 36,F 36 42,T 42 43,F 43 44]⟩]
def p15 : Array SexticBands.Piece := #[⟨3276800,[T 0 21,T 21 24,T 24 26,T 26 27,T 27 28],[T 0 21,T 21 26,T 26 28,T 28 29,T 29 30]⟩,⟨6553600,[T 0 21],[T 0 24,T 24 29,T 29 31,T 31 32]⟩,⟨9830400,[T 0 21],[T 0 26,T 26 31,T 31 33,T 33 34]⟩,⟨13107200,[T 0 21],[T 0 28,T 28 32,T 32 34,T 34 35]⟩,⟨16384000,[T 0 21],[T 0 29,T 29 33,T 33 35,T 35 36]⟩,⟨19660800,[T 0 22],[T 0 30,T 30 35,T 35 37]⟩,⟨22937600,[T 0 23],[T 0 31,T 31 36,T 36 38]⟩,⟨26214400,[T 0 24],[T 0 32,T 32 37,T 37 39]⟩,⟨29491200,[T 0 25],[T 0 33,T 33 38,T 38 40]⟩,⟨32768000,[T 0 26],[T 0 33,F 33 39,T 39 40,T 40 41]⟩,⟨36044800,[T 0 27],[T 0 34,F 34 40,T 40 41,T 41 42]⟩,⟨39321600,[T 0 28],[F 0 36,F 36 41,T 41 42,T 42 43]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowsG0 : ∀ j : Fin 16, GoodRow grid table 15 11 (0 + j.val)
  | ⟨0, _⟩ => checked_row grid table 15 11 0 ⟨1310720000,⟨-60000,96480000⟩,⟨1307100000,1310720000⟩,⟨27581600,63690300⟩,⟨-55512000,-23936100⟩,⟨143117500,174706200⟩,⟨0,0⟩⟩ rfl p0 (by decide +kernel)
  | ⟨1, _⟩ => checked_row grid table 15 11 1 ⟨1310720000,⟨96360000,192380000⟩,⟨1296460000,1307220000⟩,⟨34819700,71712000⟩,⟨-51372900,-20276800⟩,⟨144235300,175343400⟩,⟨0,0⟩⟩ rfl p1 (by decide +kernel)
  | ⟨2, _⟩ => checked_row grid table 15 11 2 ⟨1310720000,⟨192260000,287240000⟩,⟨1278800000,1296580000⟩,⟨41975000,79563600⟩,⟨-47201400,-16606000⟩,⟨145265700,175875300⟩,⟨0,0⟩⟩ rfl p2 (by decide +kernel)
  | ⟨3, _⟩ => checked_row grid table 15 11 3 ⟨1310720000,⟨287120000,380540000⟩,⟨1254220000,1278920000⟩,⟨49026800,87223500⟩,⟨-43000200,-12923700⟩,⟨146206400,176301900⟩,⟨0,0⟩⟩ rfl p3 (by decide +kernel)
  | ⟨4, _⟩ => checked_row grid table 15 11 4 ⟨1310720000,⟨380420000,471780000⟩,⟨1222820000,1254340000⟩,⟨55961300,94672800⟩,⟨-38777400,-9234500⟩,⟨147062000,176620500⟩,⟨0,0⟩⟩ rfl p4 (by decide +kernel)
  | ⟨5, _⟩ => checked_row grid table 15 11 5 ⟨1310720000,⟨471660000,560460000⟩,⟨1184800000,1222940000⟩,⟨62762400,101895300⟩,⟨-34527600,-5540700⟩,⟨147827900,176833800⟩,⟨0,0⟩⟩ rfl p5 (by decide +kernel)
  | ⟨6, _⟩ => checked_row grid table 15 11 6 ⟨1310720000,⟨560340000,646100000⟩,⟨1140380000,1184920000⟩,⟨69409400,108869400⟩,⟨-30258900,-1842300⟩,⟨148506400,176941800⟩,⟨0,0⟩⟩ rfl p6 (by decide +kernel)
  | ⟨7, _⟩ => checked_row grid table 15 11 7 ⟨1310720000,⟨645980000,728240000⟩,⟨1089760000,1140500000⟩,⟨75890800,115584300⟩,⟨-25971300,2178900⟩,⟨149092900,176947200⟩,⟨0,0⟩⟩ rfl p7 (by decide +kernel)
  | ⟨8, _⟩ => checked_row grid table 15 11 8 ⟨1310720000,⟨728120000,806440000⟩,⟨1033240000,1089880000⟩,⟨82190500,122018400⟩,⟨-21667500,6520500⟩,⟨149592000,176947200⟩,⟨0,0⟩⟩ rfl p8 (by decide +kernel)
  | ⟨9, _⟩ => checked_row grid table 15 11 9 ⟨1310720000,⟨806320000,880280000⟩,⟨971100000,1033360000⟩,⟨88290100,128160900⟩,⟨-17350200,10856700⟩,⟨149999100,176947200⟩,⟨0,0⟩⟩ rfl p9 (by decide +kernel)
  | ⟨10, _⟩ => checked_row grid table 15 11 10 ⟨1310720000,⟨880160000,949340000⟩,⟨903720000,971220000⟩,⟨94178100,133992900⟩,⟨-13024800,15187500⟩,⟨150169300,176947200⟩,⟨0,0⟩⟩ rfl p10 (by decide +kernel)
  | ⟨11, _⟩ => checked_row grid table 15 11 11 ⟨1310720000,⟨949220000,1013260000⟩,⟨831440000,903840000⟩,⟨99840700,139503600⟩,⟨-8688600,19510200⟩,⟨149805900,176947200⟩,⟨0,0⟩⟩ rfl p11 (by decide +kernel)
  | ⟨12, _⟩ => checked_row grid table 15 11 12 ⟨1310720000,⟨1013140000,1071680000⟩,⟨754660000,831560000⟩,⟨105259500,144676800⟩,⟨-4349700,23819400⟩,⟨149352800,176947200⟩,⟨0,0⟩⟩ rfl p12 (by decide +kernel)
  | ⟨13, _⟩ => checked_row grid table 15 11 13 ⟨1310720000,⟨1071560000,1124300000⟩,⟨673780000,754780000⟩,⟨110427600,149501700⟩,⟨-8100,28115100⟩,⟨148810000,176947200⟩,⟨0,0⟩⟩ rfl p13 (by decide +kernel)
  | ⟨14, _⟩ => checked_row grid table 15 11 14 ⟨1310720000,⟨1124180000,1170820000⟩,⟨589240000,673900000⟩,⟨115328900,153967500⟩,⟨3691500,32394600⟩,⟨148177500,176901300⟩,⟨0,0⟩⟩ rfl p14 (by decide +kernel)
  | ⟨15, _⟩ => checked_row grid table 15 11 15 ⟨1310720000,⟨1170700000,1211000000⟩,⟨501520000,589360000⟩,⟨119949600,158060700⟩,⟨7387600,36655200⟩,⟨147457600,176742000⟩,⟨0,0⟩⟩ rfl p15 (by decide +kernel)
  | ⟨_ + 16, h⟩ => absurd h (by omega)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
theorem boundsG0 : ∀ j : Fin 16, ∀ k : Fin 64, mass k (0 + j.val) ≤ table.lower (0 + j.val) (projectionRange grid (0 + j.val) (k.val*4) 4) (2*grid.cap) table.bins := by decide +kernel

def p16 : Array SexticBands.Piece := #[⟨3276800,[T 0 21,T 21 25,T 25 27,T 27 28],[T 0 21,T 21 27,T 27 29,T 29 30]⟩,⟨6553600,[T 0 21],[T 0 25,T 25 30,T 30 31,T 31 32]⟩,⟨9830400,[T 0 21],[T 0 27,T 27 31,T 31 33,T 33 34]⟩,⟨13107200,[T 0 21],[T 0 28,T 28 33,T 33 34,T 34 35]⟩,⟨16384000,[T 0 21],[T 0 30,T 30 34,T 34 36]⟩,⟨19660800,[T 0 23],[T 0 31,T 31 35,T 35 37]⟩,⟨22937600,[T 0 24],[T 0 32,T 32 36,T 36 38]⟩,⟨26214400,[T 0 25],[T 0 33,T 33 37,T 37 39]⟩,⟨29491200,[T 0 26],[T 0 34,T 34 38,T 38 39,T 39 40]⟩,⟨32768000,[T 0 27],[T 0 34,T 34 39,T 39 40,T 40 41]⟩,⟨36044800,[T 0 28],[T 0 35,T 35 40,T 40 41,T 41 42]⟩,⟨39321600,[T 0 29],[T 0 36,T 36 40,T 40 42]⟩]
def p17 : Array SexticBands.Piece := #[⟨3276800,[T 0 22,T 22 25,T 25 27,T 27 28],[T 0 22,T 22 27,T 27 29,T 29 30]⟩,⟨6553600,[T 0 22],[T 0 26,T 26 30,T 30 31,T 31 32]⟩,⟨9830400,[T 0 22],[T 0 28,T 28 32,T 32 33]⟩,⟨13107200,[T 0 22],[T 0 29,T 29 33,T 33 34,T 34 35]⟩,⟨16384000,[T 0 22],[T 0 30,T 30 34,T 34 35,T 35 36]⟩,⟨19660800,[T 0 24],[T 0 32,T 32 36,T 36 37]⟩,⟨22937600,[T 0 25],[T 0 33,T 33 37,T 37 38]⟩,⟨26214400,[T 0 26],[T 0 34,T 34 38,T 38 39]⟩,⟨29491200,[T 0 27],[T 0 34,T 34 38,T 38 39,T 39 40]⟩,⟨32768000,[T 0 28],[T 0 35,T 35 39,T 39 40,T 40 41]⟩,⟨36044800,[T 0 29],[T 0 36,T 36 40,T 40 41]⟩,⟨39321600,[T 0 30],[T 0 37,T 37 41,T 41 42]⟩]
def p18 : Array SexticBands.Piece := #[⟨3276800,[T 0 23,T 23 26,T 26 27],[T 0 23,T 23 28,T 28 29,T 29 30]⟩,⟨6553600,[T 0 23],[T 0 26,T 26 30,T 30 31,T 31 32]⟩,⟨9830400,[T 0 23],[T 0 28,T 28 32,T 32 33]⟩,⟨13107200,[T 0 23],[T 0 30,T 30 33,T 33 34]⟩,⟨16384000,[T 0 23],[T 0 31,T 31 35,T 35 36]⟩,⟨19660800,[T 0 25],[T 0 32,T 32 36,T 36 37]⟩,⟨22937600,[T 0 26],[T 0 33,T 33 37,T 37 38]⟩,⟨26214400,[T 0 27],[T 0 34,T 34 38]⟩,⟨29491200,[T 0 28],[T 0 35,T 35 38,T 38 39]⟩,⟨32768000,[T 0 29],[T 0 36,T 36 39,T 39 40]⟩,⟨36044800,[T 0 30],[T 0 37,T 37 40,T 40 41]⟩,⟨39321600,[T 0 31],[T 0 37,T 37 41,T 41 42]⟩]
def p19 : Array SexticBands.Piece := #[⟨3276800,[T 0 23,T 23 26,T 26 27],[T 0 23,T 23 28,T 28 29]⟩,⟨6553600,[T 0 23],[T 0 27,T 27 30,T 30 31]⟩,⟨9830400,[T 0 23],[T 0 29,T 29 32,T 32 33]⟩,⟨13107200,[T 0 23],[T 0 30,T 30 33,T 33 34]⟩,⟨16384000,[T 0 23],[T 0 32,T 32 35]⟩,⟨19660800,[T 0 25],[T 0 33,T 33 36]⟩,⟨22937600,[T 0 27],[T 0 34,T 34 37]⟩,⟨26214400,[T 0 28],[T 0 35,T 35 38]⟩,⟨29491200,[T 0 29],[T 0 36,T 36 38,T 38 39]⟩,⟨32768000,[T 0 30],[T 0 36,T 36 39,T 39 40]⟩,⟨36044800,[T 0 31],[T 0 37,T 37 40]⟩,⟨39321600,[T 0 32],[T 0 38,T 38 41]⟩]
def p20 : Array SexticBands.Piece := #[⟨3276800,[T 0 23,T 23 26,T 26 27],[T 0 23,T 23 28,T 28 29]⟩,⟨6553600,[T 0 23],[T 0 27,T 27 30,T 30 31]⟩,⟨9830400,[T 0 23],[T 0 29,T 29 32]⟩,⟨13107200,[T 0 23],[T 0 31,T 31 33]⟩,⟨16384000,[T 0 24],[T 0 32,T 32 34,T 34 35]⟩,⟨19660800,[T 0 26],[T 0 33,T 33 35,T 35 36]⟩,⟨22937600,[T 0 28],[T 0 34,T 34 36,T 36 37]⟩,⟨26214400,[T 0 29],[T 0 35,T 35 37]⟩,⟨29491200,[T 0 30],[T 0 36,T 36 38]⟩,⟨32768000,[T 0 31],[T 0 37,T 37 39]⟩,⟨36044800,[T 0 32],[T 0 38,T 38 40]⟩,⟨39321600,[T 0 33],[T 0 38,T 38 40]⟩]
def p21 : Array SexticBands.Piece := #[⟨3276800,[T 0 24,T 24 26],[T 0 24,T 24 28]⟩,⟨6553600,[T 0 24],[T 0 27,T 27 30]⟩,⟨9830400,[T 0 24],[T 0 29,T 29 31,T 31 32]⟩,⟨13107200,[T 0 24],[T 0 31,T 31 33]⟩,⟨16384000,[T 0 25],[T 0 32,T 32 34]⟩,⟨19660800,[T 0 27],[T 0 33,T 33 35]⟩,⟨22937600,[T 0 28],[T 0 34,T 34 36]⟩,⟨26214400,[T 0 30],[T 0 35,T 35 37]⟩,⟨29491200,[T 0 31],[T 0 36,T 36 37]⟩,⟨32768000,[T 0 32],[T 0 37,T 37 38]⟩,⟨36044800,[T 0 33],[T 0 38,T 38 39]⟩,⟨39321600,[T 0 34],[T 0 39,T 39 40]⟩]
def p22 : Array SexticBands.Piece := #[⟨3276800,[T 0 24,T 24 25],[T 0 24,T 24 27,T 27 28]⟩,⟨6553600,[T 0 24],[T 0 27,T 27 29]⟩,⟨9830400,[T 0 24],[T 0 29,T 29 31]⟩,⟨13107200,[T 0 24],[T 0 31,T 31 32]⟩,⟨16384000,[T 0 24,T 24 25],[T 0 32,T 32 33]⟩,⟨19660800,[T 0 27],[T 0 33,T 33 34]⟩,⟨22937600,[T 0 28,T 28 29],[T 0 34,T 34 35]⟩,⟨26214400,[T 0 30],[T 0 35,T 35 36]⟩,⟨29491200,[T 0 31,T 31 32],[T 0 36,T 36 37]⟩,⟨32768000,[T 0 32,T 32 33],[T 0 37]⟩,⟨36044800,[T 0 33,T 33 34],[T 0 38]⟩,⟨39321600,[T 0 34,T 34 35],[T 0 39]⟩]
def p23 : Array SexticBands.Piece := #[⟨3276800,[T 0 24],[T 0 24,T 24 27]⟩,⟨6553600,[T 0 24],[T 0 27,T 27 28,T 28 29]⟩,⟨9830400,[T 0 24],[T 0 29,T 29 30]⟩,⟨13107200,[T 0 24],[T 0 31]⟩,⟨16384000,[T 0 24,T 24 25,T 25 26],[T 0 32]⟩,⟨19660800,[T 0 26,T 26 28],[T 0 33]⟩,⟨22937600,[T 0 28,T 28 29],[T 0 34]⟩,⟨26214400,[T 0 29,T 29 31],[T 0 35]⟩,⟨29491200,[T 0 30,T 30 32],[T 0 36]⟩,⟨32768000,[T 0 31,T 31 33],[T 0 37]⟩,⟨36044800,[T 0 32,T 32 34],[T 0 38]⟩,⟨39321600,[T 0 33,T 33 35],[T 0 38]⟩]
def p24 : Array SexticBands.Piece := #[⟨3276800,[T 0 24],[T 0 24,T 24 26]⟩,⟨6553600,[T 0 24],[T 0 27,T 27 28]⟩,⟨9830400,[T 0 24],[T 0 29]⟩,⟨13107200,[T 0 24],[T 0 31]⟩,⟨16384000,[T 0 24,T 24 25,T 25 26],[T 0 32]⟩,⟨19660800,[T 0 25,T 25 27,T 27 28],[T 0 33]⟩,⟨22937600,[T 0 27,T 27 29,T 29 30],[T 0 34]⟩,⟨26214400,[T 0 29,T 29 31],[T 0 35]⟩,⟨29491200,[T 0 30,T 30 32],[T 0 36]⟩,⟨32768000,[T 0 31,T 31 33,T 33 34],[T 0 37]⟩,⟨36044800,[T 0 32,T 32 34,T 34 35],[T 0 37]⟩,⟨39321600,[T 0 33,T 33 35,T 35 36],[T 0 38]⟩]
def p25 : Array SexticBands.Piece := #[⟨3276800,[T 0 24],[T 0 24,T 24 25]⟩,⟨6553600,[T 0 24],[T 0 27]⟩,⟨9830400,[T 0 24],[T 0 29]⟩,⟨13107200,[T 0 24],[T 0 30]⟩,⟨16384000,[T 0 24,T 24 25,T 25 26],[T 0 32]⟩,⟨19660800,[T 0 24,T 24 27,T 27 28],[T 0 33]⟩,⟨22937600,[T 0 26,T 26 29,T 29 30],[T 0 34]⟩,⟨26214400,[T 0 28,T 28 31,T 31 32],[T 0 35]⟩,⟨29491200,[T 0 29,T 29 32,T 32 33],[T 0 35]⟩,⟨32768000,[T 0 30,T 30 33,T 33 34],[T 0 36]⟩,⟨36044800,[T 0 31,T 31 34,T 34 35],[T 0 37]⟩,⟨39321600,[T 0 32,T 32 35],[T 0 38]⟩]
def p26 : Array SexticBands.Piece := #[⟨3276800,[T 0 23],[T 0 23,T 23 24]⟩,⟨6553600,[T 0 23],[T 0 27]⟩,⟨9830400,[T 0 23],[T 0 28]⟩,⟨13107200,[T 0 23],[T 0 30]⟩,⟨16384000,[T 0 23,T 23 25,T 25 26],[T 0 31]⟩,⟨19660800,[T 0 23,T 23 27,T 27 28],[T 0 32]⟩,⟨22937600,[T 0 25,T 25 29,T 29 30],[T 0 33]⟩,⟨26214400,[T 0 27,T 27 30,T 30 31,T 31 32],[T 0 34]⟩,⟨29491200,[T 0 28,T 28 31,T 31 32],[T 0 35]⟩,⟨32768000,[T 0 29,T 29 33],[T 0 36]⟩,⟨36044800,[T 0 30,T 30 33,T 33 34],[T 0 36]⟩,⟨39321600,[T 0 31,T 31 34],[T 0 37]⟩]
def p27 : Array SexticBands.Piece := #[⟨3276800,[T 0 23],[T 0 23]⟩,⟨6553600,[T 0 23],[T 0 26]⟩,⟨9830400,[T 0 23],[T 0 28]⟩,⟨13107200,[T 0 23],[T 0 29]⟩,⟨16384000,[T 0 23,T 23 25,T 25 26],[T 0 30]⟩,⟨19660800,[T 0 23,T 23 26,T 26 28],[T 0 31]⟩,⟨22937600,[T 0 24,T 24 28,T 28 29,T 29 30],[T 0 32]⟩,⟨26214400,[T 0 26,T 26 30,T 30 31],[T 0 33]⟩,⟨29491200,[T 0 27,T 27 31],[T 0 34]⟩,⟨32768000,[T 0 28,T 28 32],[T 0 35]⟩,⟨36044800,[T 0 29,T 29 32],[T 0 35]⟩,⟨39321600,[T 0 30,T 30 33],[T 0 36]⟩]
def p28 : Array SexticBands.Piece := #[⟨3276800,[T 0 22],[T 0 22]⟩,⟨6553600,[T 0 22],[T 0 25]⟩,⟨9830400,[T 0 22],[T 0 27]⟩,⟨13107200,[T 0 22],[T 0 28]⟩,⟨16384000,[T 0 22,T 22 24,T 24 25,T 25 26],[T 0 30]⟩,⟨19660800,[T 0 22,T 22 25,T 25 27,T 27 28],[T 0 31]⟩,⟨22937600,[T 0 22,T 22 27,T 27 29],[T 0 32]⟩,⟨26214400,[T 0 24,T 24 28,T 28 29],[T 0 32]⟩,⟨29491200,[T 0 26,T 26 30],[T 0 33]⟩,⟨32768000,[T 0 27,T 27 30,T 30 31],[T 0 34]⟩,⟨36044800,[T 0 28,T 28 31],[T 0 35]⟩,⟨39321600,[T 0 29,T 29 32],[T 0 35,T 35 36]⟩]
def p29 : Array SexticBands.Piece := #[⟨3276800,[T 0 22],[T 0 22]⟩,⟨6553600,[T 0 22],[T 0 25]⟩,⟨9830400,[T 0 22],[T 0 26]⟩,⟨13107200,[T 0 22],[T 0 28]⟩,⟨16384000,[T 0 22,T 22 23,T 23 24,T 24 25],[T 0 29]⟩,⟨19660800,[T 0 22,T 22 25,T 25 26,T 26 27],[T 0 30]⟩,⟨22937600,[T 0 22,T 22 26,T 26 27],[T 0 30]⟩,⟨26214400,[T 0 23,T 23 27,T 27 28],[T 0 31]⟩,⟨29491200,[T 0 24,T 24 28,T 28 29],[T 0 32,T 32 33]⟩,⟨32768000,[T 0 25,T 25 29],[T 0 33,T 33 34]⟩,⟨36044800,[T 0 27,T 27 30],[T 0 33,T 33 34,T 34 35]⟩,⟨39321600,[T 0 27,T 27 30],[T 0 34,T 34 35,T 35 36]⟩]
def p30 : Array SexticBands.Piece := #[⟨3276800,[T 0 21],[T 0 21]⟩,⟨6553600,[T 0 21],[T 0 24]⟩,⟨9830400,[T 0 21],[T 0 25]⟩,⟨13107200,[T 0 21],[T 0 27]⟩,⟨16384000,[T 0 21,T 21 22,T 22 23,T 23 24],[T 0 28]⟩,⟨19660800,[T 0 21,T 21 24,T 24 25,T 25 26],[T 0 29]⟩,⟨22937600,[T 0 21,T 21 25,T 25 26],[T 0 29]⟩,⟨26214400,[T 0 21,T 21 26,T 26 27],[T 0 30,T 30 31]⟩,⟨29491200,[T 0 23,T 23 27],[T 0 31,T 31 32]⟩,⟨32768000,[T 0 24,T 24 28],[T 0 32,T 32 33,T 33 34]⟩,⟨36044800,[T 0 25,T 25 28],[T 0 32,T 32 33,T 33 34,T 34 35]⟩,⟨39321600,[T 0 26,T 26 29],[T 0 33,T 33 34,T 34 35,T 35 36]⟩]
def p31 : Array SexticBands.Piece := #[⟨3276800,[T 0 20],[T 0 20]⟩,⟨6553600,[T 0 20],[T 0 23]⟩,⟨9830400,[T 0 20],[T 0 24]⟩,⟨13107200,[T 0 20],[T 0 25]⟩,⟨16384000,[T 0 20,T 20 21,T 21 22,T 22 23],[T 0 26]⟩,⟨19660800,[T 0 20,T 20 22,T 22 24],[T 0 27]⟩,⟨22937600,[T 0 20,T 20 23,T 23 25],[T 0 28]⟩,⟨26214400,[T 0 20,T 20 24,T 24 25],[T 0 29,T 29 30]⟩,⟨29491200,[T 0 21,T 21 25,T 25 26],[T 0 30,T 30 31]⟩,⟨32768000,[T 0 22,T 22 26],[T 0 30,T 30 31,T 31 32,T 32 33]⟩,⟨36044800,[T 0 23,T 23 27],[T 0 31,T 31 32,T 32 33,T 33 34]⟩,⟨39321600,[T 0 24,T 24 27],[T 0 31,T 31 33,T 33 34,T 34 35]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowsG1 : ∀ j : Fin 16, GoodRow grid table 15 11 (16 + j.val)
  | ⟨0, _⟩ => checked_row grid table 15 11 16 ⟨1310720000,⟨1210880000,1244620000⟩,⟨411080000,501640000⟩,⟨124285100,161773200⟩,⟨11081400,40891500⟩,⟨146645700,176474700⟩,⟨0,0⟩⟩ rfl p16 (by decide +kernel)
  | ⟨1, _⟩ => checked_row grid table 15 11 17 ⟨1310720000,⟨1244500000,1271480000⟩,⟨318400000,411200000⟩,⟨128319300,165096900⟩,⟨14766000,45103500⟩,⟨145746400,176102100⟩,⟨0,0⟩⟩ rfl p17 (by decide +kernel)
  | ⟨2, _⟩ => checked_row grid table 15 11 18 ⟨1310720000,⟨1271360000,1291480000⟩,⟨224020000,318520000⟩,⟨132045300,168023700⟩,⟨18443700,49291200⟩,⟨144759700,175624200⟩,⟨0,0⟩⟩ rfl p18 (by decide +kernel)
  | ⟨3, _⟩ => checked_row grid table 15 11 19 ⟨1310720000,⟨1291360000,1304460000⟩,⟨128400000,224140000⟩,⟨135451600,170545500⟩,⟨22109900,53446500⟩,⟨143685600,175038300⟩,⟨0,0⟩⟩ rfl p19 (by decide +kernel)
  | ⟨4, _⟩ => checked_row grid table 15 11 20 ⟨1310720000,⟨1304340000,1310380000⟩,⟨32100000,128520000⟩,⟨138533600,172654200⟩,⟨25762300,57569400⟩,⟨142526400,174349800⟩,⟨0,0⟩⟩ rfl p20 (by decide +kernel)
  | ⟨5, _⟩ => checked_row grid table 15 11 21 ⟨1310720000,⟨1309080000,1310720000⟩,⟨-64360000,32220000⟩,⟨141279800,174349800⟩,⟨29398600,61657200⟩,⟨141279800,173553300⟩,⟨0,0⟩⟩ rfl p21 (by decide +kernel)
  | ⟨6, _⟩ => checked_row grid table 15 11 22 ⟨1310720000,⟨1300800000,1309200000⟩,⟨-160500000,-64240000⟩,⟨143685600,175624200⟩,⟨33018800,65709900⟩,⟨139948100,172654200⟩,⟨0,0⟩⟩ rfl p22 (by decide +kernel)
  | ⟨7, _⟩ => checked_row grid table 15 11 23 ⟨1310720000,⟨1285460000,1300920000⟩,⟨-255760000,-160380000⟩,⟨145746400,176474700⟩,⟨36616000,69722100⟩,⟨138533600,171649800⟩,⟨0,0⟩⟩ rfl p23 (by decide +kernel)
  | ⟨8, _⟩ => checked_row grid table 15 11 24 ⟨1310720000,⟨1263180000,1285580000⟩,⟨-349640000,-255640000⟩,⟨147457600,176901300⟩,⟨40194800,73693800⟩,⟨137034000,170545500⟩,⟨0,0⟩⟩ rfl p24 (by decide +kernel)
  | ⟨9, _⟩ => checked_row grid table 15 11 25 ⟨1310720000,⟨1234040000,1263300000⟩,⟨-441620000,-349520000⟩,⟨148810000,176947200⟩,⟨43748300,77619600⟩,⟨135451600,169335900⟩,⟨0,0⟩⟩ rfl p25 (by decide +kernel)
  | ⟨10, _⟩ => checked_row grid table 15 11 26 ⟨1310720000,⟨1198200000,1234160000⟩,⟨-531200000,-441500000⟩,⟨149805900,176947200⟩,⟨47274200,81496800⟩,⟨133788700,168023700⟩,⟨0,0⟩⟩ rfl p26 (by decide +kernel)
  | ⟨11, _⟩ => checked_row grid table 15 11 27 ⟨1310720000,⟨1155880000,1198320000⟩,⟨-617920000,-531080000⟩,⟨149592000,176947200⟩,⟨50772500,85328100⟩,⟨132045300,166611600⟩,⟨0,0⟩⟩ rfl p27 (by decide +kernel)
  | ⟨12, _⟩ => checked_row grid table 15 11 28 ⟨1310720000,⟨1107300000,1156000000⟩,⟨-701280000,-617800000⟩,⟨148506400,176947200⟩,⟨54240900,89105400⟩,⟨130221400,165096900⟩,⟨0,0⟩⟩ rfl p28 (by decide +kernel)
  | ⟨13, _⟩ => checked_row grid table 15 11 29 ⟨1310720000,⟨1052720000,1107420000⟩,⟨-780840000,-701160000⟩,⟨147062000,176833800⟩,⟨57674800,92831400⟩,⟨128319300,163485000⟩,⟨0,0⟩⟩ rfl p29 (by decide +kernel)
  | ⟨14, _⟩ => checked_row grid table 15 11 30 ⟨1310720000,⟨992420000,1052840000⟩,⟨-856180000,-780720000⟩,⟨145265700,176301900⟩,⟨61074200,96500700⟩,⟨126339000,161773200⟩,⟨0,0⟩⟩ rfl p30 (by decide +kernel)
  | ⟨15, _⟩ => checked_row grid table 15 11 31 ⟨1310720000,⟨926740000,992540000⟩,⟨-926860000,-856060000⟩,⟨143117500,175343400⟩,⟨64439100,100110600⟩,⟨124285100,159964200⟩,⟨0,0⟩⟩ rfl p31 (by decide +kernel)
  | ⟨_ + 16, h⟩ => absurd h (by omega)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
theorem boundsG1 : ∀ j : Fin 16, ∀ k : Fin 64, mass k (16 + j.val) ≤ table.lower (16 + j.val) (projectionRange grid (16 + j.val) (k.val*4) 4) (2*grid.cap) table.bins := by decide +kernel

def p32 : Array SexticBands.Piece := #[⟨3276800,[T 0 19],[T 0 19]⟩,⟨6553600,[T 0 19],[T 0 22]⟩,⟨9830400,[T 0 19],[T 0 23]⟩,⟨13107200,[T 0 19],[T 0 24]⟩,⟨16384000,[T 0 19,T 19 20,T 20 21],[T 0 25]⟩,⟨19660800,[T 0 19,T 19 21,T 21 22,T 22 23],[T 0 26]⟩,⟨22937600,[T 0 19,T 19 22,T 22 23],[T 0 27]⟩,⟨26214400,[T 0 19,T 19 23,T 23 24],[T 0 27,T 27 28,T 28 29]⟩,⟨29491200,[T 0 19,T 19 24],[T 0 28,T 28 29,T 29 30]⟩,⟨32768000,[T 0 20,T 20 24,T 24 25],[T 0 29,T 29 30,T 30 31,T 31 32]⟩,⟨36044800,[T 0 22,T 22 25],[T 0 29,T 29 31,T 31 32,T 32 33]⟩,⟨39321600,[T 0 22,T 22 26],[T 0 30,T 30 32,T 32 33,T 33 34]⟩]
def p33 : Array SexticBands.Piece := #[⟨3276800,[T 0 18],[T 0 18]⟩,⟨6553600,[T 0 18],[T 0 20]⟩,⟨9830400,[T 0 18],[T 0 22]⟩,⟨13107200,[T 0 18],[T 0 23]⟩,⟨16384000,[T 0 18],[T 0 24]⟩,⟨19660800,[T 0 18,T 18 19,T 19 20,T 20 21],[T 0 24]⟩,⟨22937600,[T 0 18,T 18 20,T 20 22],[T 0 25]⟩,⟨26214400,[T 0 18,T 18 21,T 21 22],[T 0 26,T 26 27]⟩,⟨29491200,[T 0 18,T 18 22,T 22 23],[T 0 26,T 26 27,T 27 28,T 28 29]⟩,⟨32768000,[T 0 18,T 18 23],[T 0 27,T 27 28,T 28 29,T 29 30]⟩,⟨36044800,[T 0 20,T 20 23,T 23 24],[T 0 28,T 28 29,T 29 30,T 30 31,T 31 32]⟩,⟨39321600,[T 0 21,T 21 24],[T 0 28,T 28 30,T 30 31,T 31 32,T 32 33,F 33 34,F 34 35]⟩]
def p34 : Array SexticBands.Piece := #[⟨3276800,[T 0 17],[T 0 17]⟩,⟨6553600,[T 0 17],[T 0 19]⟩,⟨9830400,[T 0 17],[T 0 20]⟩,⟨13107200,[T 0 17],[T 0 21]⟩,⟨16384000,[T 0 17],[T 0 22]⟩,⟨19660800,[T 0 17,T 17 18,T 18 19,T 19 20],[T 0 23]⟩,⟨22937600,[T 0 17,T 17 19,T 19 20],[T 0 23]⟩,⟨26214400,[T 0 17,T 17 19,T 19 21],[T 0 24,T 24 25]⟩,⟨29491200,[T 0 17,T 17 20,T 20 21],[T 0 25,T 25 26,T 26 27]⟩,⟨32768000,[T 0 17,T 17 21,T 21 22],[T 0 25,T 25 26,T 26 27,T 27 28]⟩,⟨36044800,[T 0 17,T 17 21,T 21 22],[T 0 26,T 26 27,T 27 28,T 28 29,T 29 30,F 30 31,F 31 32,F 32 33,F 33 34,F 34 35]⟩,⟨39321600,[T 0 18,T 18 22],[T 0 26,T 26 28,T 28 29,F 29 31,F 31 33,F 33 35,F 35 36,F 36 37]⟩]
def p35 : Array SexticBands.Piece := #[⟨3276800,[T 0 16],[T 0 16]⟩,⟨6553600,[T 0 16],[T 0 18]⟩,⟨9830400,[T 0 16],[T 0 19]⟩,⟨13107200,[T 0 16],[T 0 20]⟩,⟨16384000,[T 0 16],[T 0 20]⟩,⟨19660800,[T 0 16],[T 0 21]⟩,⟨22937600,[T 0 16,T 16 17,T 17 18,T 18 19],[T 0 22]⟩,⟨26214400,[T 0 16,T 16 18,T 18 19],[T 0 22]⟩,⟨29491200,[T 0 16,T 16 18,T 18 20],[T 0 23,T 23 24]⟩,⟨32768000,[T 0 16,T 16 19,T 19 20],[T 0 23,T 23 24,T 24 25,F 30 31,F 31 32,F 32 33,F 33 34]⟩,⟨36044800,[T 0 16,T 16 19,T 19 20],[T 0 24,T 24 25,T 25 26,T 26 27,F 27 28,F 28 29,F 29 30,F 30 32,F 32 34,F 34 35,F 35 36,F 36 37]⟩,⟨39321600,[T 0 16,T 16 20,T 20 21],[T 0 24,T 24 25,T 25 26,T 26 27,F 27 29,F 29 31,F 31 33,F 33 35,F 35 37,F 37 38,F 38 39]⟩]
def p36 : Array SexticBands.Piece := #[⟨3276800,[T 0 14],[T 0 14]⟩,⟨6553600,[T 0 14],[T 0 16]⟩,⟨9830400,[T 0 14],[T 0 17]⟩,⟨13107200,[T 0 14],[T 0 18]⟩,⟨16384000,[T 0 14],[T 0 18]⟩,⟨19660800,[T 0 14],[T 0 19]⟩,⟨22937600,[T 0 14],[T 0 20]⟩,⟨26214400,[T 0 14,T 14 15,T 15 16,T 16 17],[T 0 20]⟩,⟨29491200,[T 0 14,T 14 16,T 16 17,T 17 18],[T 0 21,F 30 31,F 31 32,F 32 33]⟩,⟨32768000,[T 0 14,T 14 16,T 16 18],[T 0 21,T 21 22,F 27 28,F 28 29,F 29 31,F 31 33,F 33 34,F 34 35,F 35 36,F 36 37]⟩,⟨36044800,[T 0 14,T 14 17,T 17 18],[T 0 21,T 21 22,T 22 23,F 25 26,F 26 27,F 27 29,F 29 32,F 32 34,F 34 36,F 36 37,F 37 38,F 38 39]⟩,⟨39321600,[T 0 14,T 14 17,T 17 19],[T 0 22,T 22 23,T 23 24,F 24 25,F 25 27,F 27 30,F 30 33,F 33 36,F 36 38,F 38 39,F 39 40]⟩]
def p37 : Array SexticBands.Piece := #[⟨3276800,[T 0 13],[T 0 13]⟩,⟨6553600,[T 0 13],[T 0 14]⟩,⟨9830400,[T 0 13],[T 0 15]⟩,⟨13107200,[T 0 13],[T 0 16]⟩,⟨16384000,[T 0 13],[T 0 16]⟩,⟨19660800,[T 0 13],[T 0 17]⟩,⟨22937600,[T 0 13],[T 0 17]⟩,⟨26214400,[T 0 13],[T 0 18,F 30 31,F 31 32,F 32 33]⟩,⟨29491200,[T 0 13,T 13 14],[T 0 18,F 27 28,F 28 30,F 30 32,F 32 34,F 34 35,F 35 36]⟩,⟨32768000,[T 0 13,T 13 14,T 14 15,T 15 16],[T 0 19,F 25 26,F 26 28,F 28 31,F 31 34,F 34 36,F 36 37,F 37 38]⟩,⟨36044800,[T 0 13,T 13 15,T 15 16],[T 0 19,F 24 25,F 25 27,F 27 30,F 30 33,F 33 36,F 36 38,F 38 39,F 39 40]⟩,⟨39321600,[T 0 13,T 13 15,T 15 16,T 16 17],[T 0 19,T 19 20,F 23 25,F 25 29,F 29 33,F 33 37,F 37 39,F 39 40,F 40 41]⟩]
def p38 : Array SexticBands.Piece := #[⟨3276800,[T 0 11],[T 0 11]⟩,⟨6553600,[T 0 11],[T 0 12]⟩,⟨9830400,[T 0 11],[T 0 13]⟩,⟨13107200,[T 0 11],[T 0 14]⟩,⟨16384000,[T 0 11],[T 0 14]⟩,⟨19660800,[T 0 11],[T 0 15]⟩,⟨22937600,[T 0 11],[T 0 15,F 29 30,F 30 31,F 31 32]⟩,⟨26214400,[T 0 11],[T 0 15,F 26 27,F 27 29,F 29 31,F 31 33,F 33 34,F 34 35,F 35 36]⟩,⟨29491200,[T 0 11],[T 0 16,F 24 25,F 25 27,F 27 30,F 30 33,F 33 35,F 35 36,F 36 37,F 37 38]⟩,⟨32768000,[T 0 11],[T 0 16,F 23 24,F 24 26,F 26 30,F 30 34,F 34 37,F 37 38,F 38 39]⟩,⟨36044800,[T 0 11],[T 0 16,F 22 23,F 23 26,F 26 30,F 30 34,F 34 37,F 37 39,F 39 40,F 40 41]⟩,⟨39321600,[T 0 11,T 11 12,T 12 13],[T 0 17,F 21 22,F 22 25,F 25 30,F 30 35,F 35 38,F 38 40,F 40 41,F 41 42]⟩]
def p39 : Array SexticBands.Piece := #[⟨3276800,[T 0 9],[T 0 9]⟩,⟨6553600,[T 0 9],[T 0 10]⟩,⟨9830400,[T 0 9],[T 0 11]⟩,⟨13107200,[T 0 9],[T 0 11]⟩,⟨16384000,[T 0 9],[T 0 12]⟩,⟨19660800,[T 0 9],[T 0 12,F 28 29,F 29 30,F 30 31]⟩,⟨22937600,[T 0 9],[T 0 12,F 25 26,F 26 28,F 28 30,F 30 32,F 32 33,F 33 34,F 34 35]⟩,⟨26214400,[T 0 9],[T 0 13,F 23 24,F 24 26,F 26 29,F 29 32,F 32 34,F 34 36,F 36 37]⟩,⟨29491200,[T 0 9],[T 0 13,F 22 23,F 23 26,F 26 30,F 30 34,F 34 36,F 36 38,F 38 39]⟩,⟨32768000,[T 0 9],[T 0 13,F 21 22,F 22 25,F 25 30,F 30 35,F 35 38,F 38 39,F 39 40,F 40 41]⟩,⟨36044800,[T 0 9],[T 0 13,F 20 21,F 21 24,F 24 30,F 30 35,F 35 38,F 38 40,F 40 41,F 41 42]⟩,⟨39321600,[T 0 9],[T 0 14,F 20 22,F 22 27,F 27 33,F 33 38,F 38 41,F 41 42,F 42 43]⟩]
def p40 : Array SexticBands.Piece := #[⟨3276800,[T 0 7],[T 0 7]⟩,⟨6553600,[T 0 7],[T 0 8]⟩,⟨9830400,[T 0 7],[T 0 8]⟩,⟨13107200,[T 0 7],[T 0 8]⟩,⟨16384000,[T 0 7],[T 0 9,F 28 29]⟩,⟨19660800,[T 0 7],[T 0 9,F 24 25,F 25 27,F 27 29,F 29 31,F 31 32,F 32 33,F 33 34]⟩,⟨22937600,[T 0 7],[T 0 9,F 22 24,F 24 27,F 27 31,F 31 34,F 34 35,F 35 36,F 36 37]⟩,⟨26214400,[T 0 7],[T 0 9,F 21 23,F 23 27,F 27 32,F 32 35,F 35 37,F 37 38]⟩,⟨29491200,[T 0 7],[T 0 10,F 20 22,F 22 27,F 27 32,F 32 36,F 36 38,F 38 39,F 39 40]⟩,⟨32768000,[T 0 7],[T 0 10,F 19 21,F 21 26,F 26 32,F 32 37,F 37 39,F 39 40,F 40 41]⟩,⟨36044800,[T 0 7],[T 0 10,F 18 19,F 19 22,F 22 29,F 29 35,F 35 39,F 39 41,F 41 42,F 42 43]⟩,⟨39321600,[T 0 7],[T 0 10,F 18 20,F 20 26,F 26 34,F 34 39,F 39 42,F 42 43,F 43 44]⟩]
def p41 : Array SexticBands.Piece := #[⟨3276800,[T 0 4],[T 0 4]⟩,⟨6553600,[T 0 4],[T 0 4]⟩,⟨9830400,[T 0 4],[T 0 5]⟩,⟨13107200,[T 0 4],[T 0 5]⟩,⟨16384000,[T 0 4],[T 0 5,F 22 23,F 23 25,F 25 28,F 28 30,F 30 32,F 32 33]⟩,⟨19660800,[T 0 4],[T 0 5,F 20 21,F 21 24,F 24 28,F 28 32,F 32 34,F 34 35,F 35 36]⟩,⟨22937600,[T 0 4],[T 0 5,F 19 21,F 21 26,F 26 31,F 31 34,F 34 36,F 36 37,F 37 38]⟩,⟨26214400,[T 0 4],[T 0 5,F 18 20,F 20 26,F 26 32,F 32 36,F 36 38,F 38 39]⟩,⟨29491200,[T 0 4],[T 0 5,F 17 18,F 18 22,F 22 29,F 29 35,F 35 38,F 38 40,F 40 41]⟩,⟨32768000,[T 0 4],[T 0 5,F 17 20,F 20 28,F 28 35,F 35 39,F 39 41,F 41 42]⟩,⟨36044800,[T 0 4],[T 0 6,F 16 17,F 17 22,F 22 31,F 31 37,F 37 41,F 41 42,F 42 43]⟩,⟨39321600,[T 0 4],[T 0 6,F 16 19,F 19 28,F 28 36,F 36 41,F 41 43,F 43 44]⟩]
def p42 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[F 22 24,F 24 27,F 27 29,F 29 31,F 31 32]⟩,⟨16384000,[],[F 19 21,F 21 26,F 26 30,F 30 33,F 33 34,F 34 35]⟩,⟨19660800,[],[F 18 22,F 22 28,F 28 33,F 33 35,F 35 36,F 36 37]⟩,⟨22937600,[],[F 16 17,F 17 22,F 22 30,F 30 35,F 35 37,F 37 38,F 38 39]⟩,⟨26214400,[],[F 15 16,F 16 20,F 20 29,F 29 35,F 35 38,F 38 39,F 39 40]⟩,⟨29491200,[],[F 15 18,F 18 27,F 27 35,F 35 39,F 39 41,F 41 42]⟩,⟨32768000,[],[F 14 16,F 16 25,F 25 34,F 34 39,F 39 41,F 41 42,F 42 43]⟩,⟨36044800,[],[F 13 14,F 14 18,F 18 29,F 29 37,F 37 41,F 41 43,F 43 44]⟩,⟨39321600,[],[F 13 15,F 15 24,F 24 34,F 34 40,F 40 43,F 43 44,F 44 45]⟩]
def p43 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[F 22 24,F 24 26,F 26 28,F 28 29,F 29 30]⟩,⟨13107200,[],[F 19 23,F 23 28,F 28 31,F 31 33]⟩,⟨16384000,[],[F 17 23,F 23 30,F 30 33,F 33 35,F 35 36]⟩,⟨19660800,[],[F 15 18,F 18 27,F 27 33,F 33 36,F 36 37,F 37 38]⟩,⟨22937600,[],[F 14 17,F 17 27,F 27 34,F 34 37,F 37 39]⟩,⟨26214400,[],[F 13 15,F 15 25,F 25 34,F 34 38,F 38 40,F 40 41]⟩,⟨29491200,[],[F 12 14,F 14 25,F 25 34,F 34 39,F 39 41,F 41 42]⟩,⟨32768000,[],[F 11 12,F 12 16,F 16 28,F 28 36,F 36 40,F 40 42,F 42 43]⟩,⟨36044800,[],[F 11 13,F 13 25,F 25 35,F 35 40,F 40 43,F 43 44]⟩,⟨39321600,[],[F 10 11,F 11 15,F 15 28,F 28 37,F 37 42,F 42 44,F 44 45]⟩]
def p44 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[F 19 25,F 25 29,F 29 31,F 31 32]⟩,⟨13107200,[],[F 16 24,F 24 30,F 30 33,F 33 34]⟩,⟨16384000,[],[F 14 20,F 20 29,F 29 34,F 34 36]⟩,⟨19660800,[],[F 13 22,F 22 31,F 31 36,F 36 38]⟩,⟨22937600,[],[F 11 12,F 12 21,F 21 32,F 32 37,F 37 39,F 39 40]⟩,⟨26214400,[],[F 10 11,F 11 19,F 19 31,F 31 37,F 37 40,F 40 41]⟩,⟨29491200,[],[F 9 10,F 10 15,F 15 29,F 29 37,F 37 40,F 40 42]⟩,⟨32768000,[],[F 8 9,F 9 12,F 12 27,F 27 36,F 36 41,F 41 43,F 43 44]⟩,⟨36044800,[],[F 7 8,F 8 10,F 10 24,F 24 35,F 35 41,F 41 43,F 43 44,F 44 45]⟩,⟨39321600,[],[F 7 9,F 9 21,F 21 34,F 34 41,F 41 44,F 44 45,F 45 46]⟩]
def p45 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[F 20 26,F 26 28,F 28 29]⟩,⟨9830400,[],[F 16 27,F 27 31,F 31 32,F 32 33]⟩,⟨13107200,[],[F 13 20,F 20 30,F 30 34,F 34 35]⟩,⟨16384000,[],[F 11 12,F 12 27,F 27 34,F 34 36,F 36 37]⟩,⟨19660800,[],[F 10 17,F 17 30,F 30 36,F 36 38,F 38 39]⟩,⟨22937600,[],[F 8 9,F 9 18,F 18 31,F 31 37,F 37 39,F 39 40]⟩,⟨26214400,[],[F 7 9,F 9 23,F 23 34,F 34 39,F 39 41]⟩,⟨29491200,[],[F 5 6,F 6 9,F 9 28,F 28 37,F 37 41,F 41 42,F 42 43]⟩,⟨32768000,[],[F 4 6,F 6 14,F 14 31,F 31 39,F 39 42,F 42 43,F 43 44]⟩,⟨36044800,[],[F 3 5,F 5 12,F 12 30,F 30 39,F 39 43,F 43 44,F 44 45]⟩,⟨39321600,[],[F 2 5,F 5 18,F 18 34,F 34 41,F 41 44,F 44 45,F 45 46]⟩]
def p46 : Array SexticBands.Piece := #[⟨3276800,[],[F 22 26]⟩,⟨6553600,[],[F 16 28,F 28 30,F 30 31]⟩,⟨9830400,[],[F 13 28,F 28 32,F 32 33,F 33 34]⟩,⟨13107200,[],[F 11 29,F 29 34,F 34 35,F 35 36]⟩,⟨16384000,[],[F 8 9,F 9 22,F 22 33,F 33 36,F 36 37,F 37 38]⟩,⟨19660800,[],[F 6 7,F 7 15,F 15 31,F 31 36,F 36 38,F 38 39]⟩,⟨22937600,[],[F 5 9,F 9 29,F 29 37,F 37 39,F 39 40,F 40 41]⟩,⟨26214400,[],[F 3 5,F 5 18,F 18 33,F 33 39,F 39 41,F 41 42]⟩,⟨29491200,[],[F 2 6,F 6 28,F 28 37,F 37 41,F 41 42,F 42 43]⟩,⟨32768000,[],[F 1 6,F 6 30,F 30 39,F 39 42,F 42 43,F 43 44]⟩,⟨36044800,[],[F 0 6,F 6 30,F 30 39,F 39 43,F 43 44,F 44 45]⟩,⟨39321600,[],[F 0 14,F 14 33,F 33 41,F 41 44,F 44 45,F 45 46]⟩]
def p47 : Array SexticBands.Piece := #[⟨3276800,[],[F 18 29]⟩,⟨6553600,[],[F 14 29,F 29 32]⟩,⟨9830400,[],[F 11 30,F 30 33,F 33 34]⟩,⟨13107200,[],[F 8 30,F 30 35,F 35 36]⟩,⟨16384000,[],[F 6 21,F 21 33,F 33 37,F 37 38]⟩,⟨19660800,[],[F 4 15,F 15 32,F 32 37,F 37 39,F 39 40]⟩,⟨22937600,[],[F 2 10,F 10 31,F 31 38,F 38 40,F 40 41]⟩,⟨26214400,[],[F 1 13,F 13 32,F 32 39,F 39 41,F 41 42]⟩,⟨29491200,[],[F 0 15,F 15 33,F 33 40,F 40 42,F 42 43]⟩,⟨32768000,[⟨⟨0,1⟩,false,29491200⟩],[F 0 23,F 23 36,F 36 41,F 41 43,F 43 44]⟩,⟨36044800,[⟨⟨0,1⟩,false,32768000⟩],[F 0 30,F 30 40,F 40 43,F 43 45]⟩,⟨39321600,[⟨⟨0,2⟩,false,36044800⟩],[F 0 31,F 31 40,F 40 44,F 44 46]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowsG2 : ∀ j : Fin 16, GoodRow grid table 15 11 (32 + j.val)
  | ⟨0, _⟩ => checked_row grid table 15 11 32 ⟨1310720000,⟨856060000,926860000⟩,⟨-992540000,-926740000⟩,⟨140624300,173963700⟩,⟨67762600,103661100⟩,⟨122155300,158060700⟩,⟨0,0⟩⟩ rfl p32 (by decide +kernel)
  | ⟨1, _⟩ => checked_row grid table 15 11 33 ⟨1310720000,⟨780720000,856180000⟩,⟨-1052840000,-992420000⟩,⟨137793000,172165500⟩,⟨71047000,107149500⟩,⟨119949600,156060000⟩,⟨0,0⟩⟩ rfl p33 (by decide +kernel)
  | ⟨2, _⟩ => checked_row grid table 15 11 34 ⟨1310720000,⟨701160000,780840000⟩,⟨-1107420000,-1052720000⟩,⟨134630500,169951500⟩,⟨74287700,110573100⟩,⟨117674900,153967500⟩,⟨0,0⟩⟩ rfl p34 (by decide +kernel)
  | ⟨3, _⟩ => checked_row grid table 15 11 35 ⟨1310720000,⟨617800000,701280000⟩,⟨-1156000000,-1107300000⟩,⟨131143700,167329800⟩,⟨77484700,113931900⟩,⟨115328900,151780500⟩,⟨0,0⟩⟩ rfl p35 (by decide +kernel)
  | ⟨4, _⟩ => checked_row grid table 15 11 36 ⟨1310720000,⟨531080000,617920000⟩,⟨-1198320000,-1155880000⟩,⟨127339500,164303100⟩,⟨80633400,117220500⟩,⟨112911600,149501700⟩,⟨0,0⟩⟩ rfl p36 (by decide +kernel)
  | ⟨5, _⟩ => checked_row grid table 15 11 37 ⟨1310720000,⟨441500000,531200000⟩,⟨-1234160000,-1198200000⟩,⟨123229400,160882200⟩,⟨83733800,120436200⟩,⟨110427600,147133800⟩,⟨0,0⟩⟩ rfl p37 (by decide +kernel)
  | ⟨6, _⟩ => checked_row grid table 15 11 38 ⟨1310720000,⟨349520000,441620000⟩,⟨-1263300000,-1234040000⟩,⟨118822600,157072500⟩,⟨86785900,123581700⟩,⟨107876900,144676800⟩,⟨0,0⟩⟩ rfl p38 (by decide +kernel)
  | ⟨7, _⟩ => checked_row grid table 15 11 39 ⟨1310720000,⟨255640000,349640000⟩,⟨-1285580000,-1263180000⟩,⟨114128300,152884800⟩,⟨89782800,126654300⟩,⟨105259500,142133400⟩,⟨0,0⟩⟩ rfl p39 (by decide +kernel)
  | ⟨8, _⟩ => checked_row grid table 15 11 40 ⟨1310720000,⟨160380000,255760000⟩,⟨-1300920000,-1285460000⟩,⟨109160300,148327200⟩,⟨92726800,129648600⟩,⟨102580000,139503600⟩,⟨0,0⟩⟩ rfl p40 (by decide +kernel)
  | ⟨9, _⟩ => checked_row grid table 15 11 41 ⟨1310720000,⟨64240000,160500000⟩,⟨-1309200000,-1300800000⟩,⟨103927800,143415900⟩,⟨95615600,132564600⟩,⟨99840700,136790100⟩,⟨0,0⟩⟩ rfl p41 (by decide +kernel)
  | ⟨10, _⟩ => checked_row grid table 15 11 42 ⟨1310720000,⟨-32220000,64360000⟩,⟨-1310720000,-1309080000⟩,⟨98446900,138156300⟩,⟨98446900,135402300⟩,⟨97039300,133992900⟩,⟨0,0⟩⟩ rfl p42 (by decide +kernel)
  | ⟨11, _⟩ => checked_row grid table 15 11 43 ⟨1310720000,⟨-128520000,-32100000⟩,⟨-1310380000,-1304340000⟩,⟨92726800,132564600⟩,⟨101218400,138156300⟩,⟨94178100,131114700⟩,⟨0,0⟩⟩ rfl p43 (by decide +kernel)
  | ⟨12, _⟩ => checked_row grid table 15 11 44 ⟨1310720000,⟨-224140000,-128400000⟩,⟨-1304460000,-1291360000⟩,⟨86785900,126654300⟩,⟨103927800,140826600⟩,⟨91261700,128160900⟩,⟨0,0⟩⟩ rfl p44 (by decide +kernel)
  | ⟨13, _⟩ => checked_row grid table 15 11 45 ⟨1310720000,⟨-318520000,-224020000⟩,⟨-1291480000,-1271360000⟩,⟨80633400,120436200⟩,⟨106575100,143415900⟩,⟨88290100,125126100⟩,⟨0,0⟩⟩ rfl p45 (by decide +kernel)
  | ⟨14, _⟩ => checked_row grid table 15 11 46 ⟨1310720000,⟨-411200000,-318400000⟩,⟨-1271480000,-1244500000⟩,⟨74287700,113931900⟩,⟨109160300,145916100⟩,⟨85265600,122018400⟩,⟨0,0⟩⟩ rfl p46 (by decide +kernel)
  | ⟨15, _⟩ => checked_row grid table 15 11 47 ⟨1310720000,⟨-501640000,-411080000⟩,⟨-1244620000,-1210880000⟩,⟨67762600,107149500⟩,⟨111676500,148327200⟩,⟨82190500,118837800⟩,⟨0,0⟩⟩ rfl p47 (by decide +kernel)
  | ⟨_ + 16, h⟩ => absurd h (by omega)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
theorem boundsG2 : ∀ j : Fin 16, ∀ k : Fin 64, mass k (32 + j.val) ≤ table.lower (32 + j.val) (projectionRange grid (32 + j.val) (k.val*4) 4) (2*grid.cap) table.bins := by decide +kernel

def p48 : Array SexticBands.Piece := #[⟨3276800,[],[F 15 30]⟩,⟨6553600,[],[F 11 31,F 31 33]⟩,⟨9830400,[],[F 8 31,F 31 34,F 34 35]⟩,⟨13107200,[],[F 6 31,F 31 35,F 35 36,F 36 37]⟩,⟨16384000,[],[F 3 31,F 31 36,F 36 38]⟩,⟨19660800,[],[F 2 31,F 31 37,F 37 39,F 39 40]⟩,⟨22937600,[],[F 0 28,F 28 37,F 37 40,F 40 41]⟩,⟨26214400,[⟨⟨0,1⟩,false,22937600⟩],[F 0 31,F 31 39,F 39 41,F 41 42]⟩,⟨29491200,[T 0 1],[F 0 31,F 31 39,F 39 42,F 42 43]⟩,⟨32768000,[⟨⟨0,2⟩,false,29491200⟩],[F 0 31,F 31 40,F 40 43,F 43 44]⟩,⟨36044800,[⟨⟨0,3⟩,false,32768000⟩],[F 0 32,F 32 41,F 41 44,F 44 45]⟩,⟨39321600,[T 0 3],[F 0 32,F 32 41,F 41 45,F 45 46]⟩]
def p49 : Array SexticBands.Piece := #[⟨3276800,[F 22 23,F 23 24,F 24 25],[F 13 31]⟩,⟨6553600,[],[F 9 31,F 31 33,F 33 34]⟩,⟨9830400,[],[F 6 32,F 32 35,F 35 36]⟩,⟨13107200,[],[F 4 32,F 32 36,F 36 37]⟩,⟨16384000,[],[F 2 32,F 32 37,F 37 38,F 38 39]⟩,⟨19660800,[],[F 0 32,F 32 38,F 38 40]⟩,⟨22937600,[⟨⟨0,1⟩,false,19660800⟩],[F 0 32,F 32 39,F 39 41]⟩,⟨26214400,[⟨⟨0,2⟩,false,22937600⟩],[F 0 32,F 32 39,F 39 41,F 41 42]⟩,⟨29491200,[T 0 2],[F 0 32,F 32 40,F 40 42,F 42 43]⟩,⟨32768000,[T 0 3],[F 0 33,F 33 41,F 41 43,F 43 44]⟩,⟨36044800,[T 0 4],[F 0 33,F 33 41,F 41 44,F 44 45]⟩,⟨39321600,[T 0 4],[F 0 33,F 33 42,F 42 45,F 45 46]⟩]
def p50 : Array SexticBands.Piece := #[⟨3276800,[F 18 19,F 19 21,F 21 24,F 24 28],[F 11 32]⟩,⟨6553600,[],[F 7 32,F 32 34]⟩,⟨9830400,[],[F 4 32,F 32 35,F 35 36]⟩,⟨13107200,[],[F 2 32,F 32 36,F 36 37]⟩,⟨16384000,[],[F 0 32,F 32 37,F 37 39]⟩,⟨19660800,[⟨⟨0,1⟩,false,16384000⟩],[F 0 32,F 32 38,F 38 40]⟩,⟨22937600,[T 0 2],[F 0 33,F 33 39,F 39 41]⟩,⟨26214400,[T 0 3],[F 0 33,F 33 40,F 40 42]⟩,⟨29491200,[T 0 3],[F 0 33,F 33 40,F 40 43]⟩,⟨32768000,[T 0 4],[F 0 33,F 33 41,F 41 44]⟩,⟨36044800,[T 0 5],[F 0 34,F 34 42,F 42 44,F 44 45]⟩,⟨39321600,[T 0 6],[F 0 34,F 34 42,F 42 45,F 45 46]⟩]
def p51 : Array SexticBands.Piece := #[⟨3276800,[⟨⟨15,16⟩,false,3276800⟩,F 16 18,F 18 22,F 22 28,F 28 29],[F 9 32]⟩,⟨6553600,[],[F 6 33,F 33 34]⟩,⟨9830400,[],[F 3 33,F 33 36]⟩,⟨13107200,[],[F 1 33,F 33 37,F 37 38]⟩,⟨16384000,[⟨⟨0,1⟩,false,13107200⟩],[F 0 33,F 33 38,F 38 39]⟩,⟨19660800,[T 0 2],[F 0 33,F 33 39,F 39 40]⟩,⟨22937600,[T 0 3],[F 0 33,F 33 39,F 39 41]⟩,⟨26214400,[T 0 4],[F 0 34,F 34 40,F 40 42]⟩,⟨29491200,[T 0 5],[F 0 34,F 34 41,F 41 43]⟩,⟨32768000,[T 0 6],[F 0 34,F 34 41,F 41 44]⟩,⟨36044800,[T 0 6],[F 0 34,F 34 42,F 42 44,F 44 45]⟩,⟨39321600,[T 0 7],[F 0 35,F 35 43,F 43 45,F 45 46]⟩]
def p52 : Array SexticBands.Piece := #[⟨3276800,[⟨⟨13,14⟩,false,3276800⟩,⟨⟨14,16⟩,false,3276800⟩,F 16 20,⟨⟨20,28⟩,false,3276800⟩,F 28 30],[F 7 33]⟩,⟨6553600,[],[F 4 33,F 33 35]⟩,⟨9830400,[],[F 2 33,F 33 36]⟩,⟨13107200,[],[F 0 33,F 33 37,F 37 38]⟩,⟨16384000,[T 0 1],[F 0 33,F 33 38,F 38 39]⟩,⟨19660800,[T 0 3],[F 0 34,F 34 39,F 39 40]⟩,⟨22937600,[T 0 4],[F 0 34,F 34 40,F 40 41]⟩,⟨26214400,[T 0 5],[F 0 34,F 34 40,F 40 42]⟩,⟨29491200,[T 0 6],[F 0 34,F 34 41,F 41 43]⟩,⟨32768000,[T 0 7],[F 0 35,F 35 42,F 42 44]⟩,⟨36044800,[T 0 8],[F 0 35,F 35 42,F 42 44,F 44 45]⟩,⟨39321600,[T 0 9],[F 0 35,F 35 43,F 43 45,F 45 46]⟩]
def p53 : Array SexticBands.Piece := #[⟨3276800,[F 12 13,⟨⟨13,16⟩,false,3276800⟩,F 16 22,F 22 30],[F 6 33]⟩,⟨6553600,[],[F 3 33,F 33 35]⟩,⟨9830400,[],[F 0 33,F 33 36,F 36 37]⟩,⟨13107200,[T 0 1],[F 0 34,F 34 37,F 37 38]⟩,⟨16384000,[T 0 2],[F 0 34,F 34 38,F 38 39]⟩,⟨19660800,[T 0 4],[F 0 34,F 34 39,F 39 40]⟩,⟨22937600,[T 0 5],[F 0 34,F 34 40,F 40 41]⟩,⟨26214400,[T 0 6],[F 0 34,F 34 40,F 40 42]⟩,⟨29491200,[T 0 7],[F 0 35,F 35 41,F 41 43]⟩,⟨32768000,[T 0 8],[F 0 35,F 35 42,F 42 44]⟩,⟨36044800,[T 0 9],[F 0 35,F 35 42,F 42 44,F 44 45]⟩,⟨39321600,[T 0 10],[F 0 36,F 36 43,F 43 45,F 45 46]⟩]
def p54 : Array SexticBands.Piece := #[⟨3276800,[⟨⟨11,13⟩,false,3276800⟩,F 13 17,⟨⟨17,26⟩,false,3276800⟩,F 26 31],[F 5 33]⟩,⟨6553600,[⟨⟨19,20⟩,false,6553600⟩,⟨⟨20,21⟩,false,6553600⟩,F 21 22,⟨⟨22,24⟩,false,6553600⟩,F 24 25,⟨⟨25,26⟩,false,6553600⟩],[F 2 34,F 34 35]⟩,⟨9830400,[],[F 0 34,F 34 36,F 36 37]⟩,⟨13107200,[T 0 2],[F 0 34,F 34 37,F 37 38]⟩,⟨16384000,[T 0 3],[F 0 34,F 34 38,F 38 39]⟩,⟨19660800,[T 0 5],[F 0 34,F 34 39,F 39 40]⟩,⟨22937600,[T 0 6],[F 0 34,F 34 40,F 40 41]⟩,⟨26214400,[T 0 7],[F 0 35,F 35 41,F 41 42]⟩,⟨29491200,[T 0 8],[F 0 35,F 35 41,F 41 43]⟩,⟨32768000,[T 0 9],[F 0 35,F 35 42,F 42 44]⟩,⟨36044800,[T 0 10],[F 0 36,F 36 43,F 43 44,F 44 45]⟩,⟨39321600,[T 0 11],[F 0 36,F 36 43,F 43 45,F 45 46]⟩]
def p55 : Array SexticBands.Piece := #[⟨3276800,[T 9 10,⟨⟨10,12⟩,false,3276800⟩,⟨⟨12,16⟩,false,3276800⟩,F 16 25,F 25 31],[F 4 34]⟩,⟨6553600,[⟨⟨17,18⟩,false,6553600⟩,⟨⟨18,19⟩,false,6553600⟩,⟨⟨19,21⟩,false,6553600⟩,F 21 23,⟨⟨23,26⟩,false,6553600⟩,F 26 27],[F 1 34,F 34 35]⟩,⟨9830400,[T 0 1],[F 0 34,F 34 36,F 36 37]⟩,⟨13107200,[T 0 3],[F 0 34,F 34 37,F 37 38]⟩,⟨16384000,[T 0 4],[F 0 34,F 34 38,F 38 39]⟩,⟨19660800,[T 0 6],[F 0 34,F 34 39,F 39 40]⟩,⟨22937600,[T 0 7],[F 0 35,F 35 40,F 40 41]⟩,⟨26214400,[T 0 8],[F 0 35,F 35 41,F 41 42]⟩,⟨29491200,[T 0 9],[F 0 35,F 35 41,F 41 43]⟩,⟨32768000,[T 0 10],[F 0 36,F 36 42,F 42 43,F 43 44]⟩,⟨36044800,[T 0 11],[F 0 36,F 36 43,F 43 44,F 44 45]⟩,⟨39321600,[T 0 12],[F 0 37,F 37 43,F 43 45]⟩]
def p56 : Array SexticBands.Piece := #[⟨3276800,[T 7 8,T 8 10,T 10 13,F 13 19,F 19 31],[F 3 34]⟩,⟨6553600,[T 13 14,T 14 15,T 15 16,T 16 17,⟨⟨17,19⟩,false,6553600⟩,⟨⟨19,22⟩,false,6553600⟩,F 22 25,⟨⟨25,28⟩,false,6553600⟩],[F 0 34,F 34 35]⟩,⟨9830400,[T 0 2],[F 0 34,F 34 36,F 36 37]⟩,⟨13107200,[T 0 3],[F 0 34,F 34 37,F 37 38]⟩,⟨16384000,[T 0 5],[F 0 34,F 34 38,F 38 39]⟩,⟨19660800,[T 0 7],[F 0 34,F 34 39,F 39 40]⟩,⟨22937600,[T 0 8],[F 0 35,F 35 40,F 40 41]⟩,⟨26214400,[T 0 9],[F 0 35,F 35 40,F 40 42]⟩,⟨29491200,[T 0 10],[F 0 36,F 36 41,F 41 42,F 42 43]⟩,⟨32768000,[T 0 11],[F 0 36,F 36 42,F 42 43]⟩,⟨36044800,[T 0 12],[F 0 36,F 36 42,F 42 44]⟩,⟨39321600,[T 0 13],[F 0 37,F 37 43,F 43 45]⟩]
def p57 : Array SexticBands.Piece := #[⟨3276800,[T 6 8,T 8 11,T 11 15,⟨⟨15,25⟩,false,3276800⟩,F 25 31],[F 2 34]⟩,⟨6553600,[T 11 12,T 12 13,T 13 15,T 15 17,T 17 19,⟨⟨19,22⟩,false,6553600⟩,⟨⟨22,26⟩,false,6553600⟩,F 26 28],[F 0 34,F 34 35]⟩,⟨9830400,[T 0 2],[F 0 34,F 34 36]⟩,⟨13107200,[T 0 4],[F 0 34,F 34 37,F 37 38]⟩,⟨16384000,[T 0 6],[F 0 34,F 34 38,F 38 39]⟩,⟨19660800,[T 0 7],[F 0 35,F 35 39,F 39 40]⟩,⟨22937600,[T 0 9],[F 0 35,F 35 40,F 40 41]⟩,⟨26214400,[T 0 10],[F 0 35,F 35 40,F 40 41]⟩,⟨29491200,[T 0 11],[F 0 36,F 36 41,F 41 42]⟩,⟨32768000,[T 0 12],[F 0 36,F 36 42,F 42 43]⟩,⟨36044800,[T 0 14],[F 0 36,F 36 42,F 42 44]⟩,⟨39321600,[T 0 14],[F 0 37,F 37 43,F 43 44,F 44 45]⟩]
def p58 : Array SexticBands.Piece := #[⟨3276800,[T 5 7,T 7 11,T 11 16,F 16 28,F 28 31],[F 1 34]⟩,⟨6553600,[T 0 1,T 9 10,T 10 12,T 12 14,T 14 17,⟨⟨17,20⟩,false,6553600⟩,⟨⟨20,24⟩,false,6553600⟩,F 24 28],[F 0 34,F 34 35]⟩,⟨9830400,[T 0 3],[F 0 34,F 34 36]⟩,⟨13107200,[T 0 5],[F 0 34,F 34 37]⟩,⟨16384000,[T 0 7],[F 0 34,F 34 38]⟩,⟨19660800,[T 0 8],[F 0 34,F 34 39]⟩,⟨22937600,[T 0 10],[F 0 35,F 35 39,F 39 40]⟩,⟨26214400,[T 0 11],[F 0 35,F 35 40,F 40 41]⟩,⟨29491200,[T 0 12],[F 0 36,F 36 41,F 41 42]⟩,⟨32768000,[T 0 13],[F 0 36,F 36 42,F 42 43]⟩,⟨36044800,[T 0 15],[F 0 37,F 37 42,F 42 43]⟩,⟨39321600,[T 0 16],[F 0 37,F 37 43,F 43 44]⟩]
def p59 : Array SexticBands.Piece := #[⟨3276800,[T 4 6,T 6 11,T 11 17,F 17 31],[F 1 33]⟩,⟨6553600,[T 0 1,T 8 9,T 9 11,T 11 14,T 14 18,T 18 21,⟨⟨21,26⟩,false,6553600⟩,F 26 28],[F 0 33,F 33 35]⟩,⟨9830400,[T 0 4,T 13 14,T 14 15,T 15 16,T 16 17,T 17 18,T 18 19,T 19 20,T 20 21,T 21 22],[F 0 33,F 33 36]⟩,⟨13107200,[T 0 5],[F 0 34,F 34 37]⟩,⟨16384000,[T 0 7],[F 0 34,F 34 37,F 37 38]⟩,⟨19660800,[T 0 9],[F 0 34,F 34 38,F 38 39]⟩,⟨22937600,[T 0 10],[F 0 35,F 35 39,F 39 40]⟩,⟨26214400,[T 0 12],[F 0 35,F 35 40,F 40 41]⟩,⟨29491200,[T 0 13],[F 0 35,F 35 40,F 40 41]⟩,⟨32768000,[T 0 14],[F 0 36,F 36 41,F 41 42]⟩,⟨36044800,[T 0 15],[F 0 36,F 36 42,F 42 43]⟩,⟨39321600,[T 0 16],[F 0 37,F 37 43,F 43 44]⟩]
def p60 : Array SexticBands.Piece := #[⟨3276800,[T 4 8,T 8 15,⟨⟨15,26⟩,false,3276800⟩,F 26 31],[F 1 33]⟩,⟨6553600,[T 0 2,T 7 9,T 9 13,T 13 18,T 18 22,⟨⟨22,27⟩,false,6553600⟩,⟨⟨27,28⟩,false,6553600⟩],[F 0 33,F 33 34]⟩,⟨9830400,[T 0 4,T 12 13,T 13 15,T 15 17,T 17 19,T 19 21,T 21 22,T 22 23],[F 0 33,F 33 35]⟩,⟨13107200,[T 0 6],[F 0 33,F 33 36]⟩,⟨16384000,[T 0 8],[F 0 33,F 33 37]⟩,⟨19660800,[T 0 10],[F 0 34,F 34 38]⟩,⟨22937600,[T 0 11],[F 0 34,F 34 39]⟩,⟨26214400,[T 0 13],[F 0 35,F 35 39,F 39 40]⟩,⟨29491200,[T 0 14],[F 0 35,F 35 40,F 40 41]⟩,⟨32768000,[T 0 15],[F 0 36,F 36 41,F 41 42]⟩,⟨36044800,[T 0 16],[F 0 36,F 36 41,F 41 42]⟩,⟨39321600,[T 0 17],[F 0 37,F 37 42,F 42 43]⟩]
def p61 : Array SexticBands.Piece := #[⟨3276800,[T 0 4,T 4 10,T 10 18,F 18 30],[F 0 32]⟩,⟨6553600,[T 0 4,T 7 10,T 10 15,T 15 20,T 20 24,⟨⟨24,27⟩,false,6553600⟩],[F 0 32,F 32 33,F 33 34]⟩,⟨9830400,[T 0 4,T 11 13,T 13 16,T 16 19,T 19 21,T 21 23,T 23 24],[F 0 32,F 32 35]⟩,⟨13107200,[T 0 6],[F 0 33,F 33 36]⟩,⟨16384000,[T 0 8],[F 0 33,F 33 36,F 36 37]⟩,⟨19660800,[T 0 10],[F 0 33,F 33 37,F 37 38]⟩,⟨22937600,[T 0 12],[F 0 34,F 34 38,F 38 39]⟩,⟨26214400,[T 0 13],[F 0 34,F 34 39]⟩,⟨29491200,[T 0 15],[F 0 35,F 35 40]⟩,⟨32768000,[T 0 16],[F 0 35,F 35 40,F 40 41]⟩,⟨36044800,[T 0 17],[F 0 36,F 36 41,F 41 42]⟩,⟨39321600,[T 0 18],[F 0 36,F 36 42]⟩]
def p62 : Array SexticBands.Piece := #[⟨3276800,[T 0 7,T 7 16,⟨⟨16,29⟩,false,3276800⟩],[F 0 32]⟩,⟨6553600,[T 0 7,T 7 12,T 12 18,T 18 23,T 23 26,T 26 27],[F 0 32,F 32 33]⟩,⟨9830400,[T 0 7,T 10 12,T 12 15,T 15 19,T 19 22,T 22 24,T 24 25],[F 0 32,F 32 34]⟩,⟨13107200,[T 0 7,T 16 17,T 17 18,T 18 19,T 19 20],[F 0 32,F 32 35]⟩,⟨16384000,[T 0 9],[F 0 32,F 32 36]⟩,⟨19660800,[T 0 11],[F 0 33,F 33 37]⟩,⟨22937600,[T 0 12],[F 0 33,F 33 37,F 37 38]⟩,⟨26214400,[T 0 14],[F 0 34,F 34 38,F 38 39]⟩,⟨29491200,[T 0 15],[F 0 34,F 34 39]⟩,⟨32768000,[T 0 17],[F 0 35,F 35 40]⟩,⟨36044800,[T 0 18],[F 0 36,F 36 40,F 40 41]⟩,⟨39321600,[T 0 19],[F 0 36,F 36 41,F 41 42]⟩]
def p63 : Array SexticBands.Piece := #[⟨3276800,[T 0 9,T 9 19,F 19 29],[F 0 31]⟩,⟨6553600,[T 0 9,T 9 16,T 16 22,T 22 25,T 25 27,T 27 28],[F 0 31,T 31 32]⟩,⟨9830400,[T 0 9,T 9 10,T 10 13,T 13 17,T 17 21,T 21 23,T 23 24,T 24 25],[F 0 31,T 31 33]⟩,⟨13107200,[T 0 9,T 14 15,T 15 16,T 16 17,T 17 18,T 18 19,T 19 20,T 20 21,T 21 22],[F 0 31,T 31 34]⟩,⟨16384000,[T 0 9],[F 0 32,T 32 35]⟩,⟨19660800,[T 0 11],[F 0 32,F 32 36]⟩,⟨22937600,[T 0 13],[F 0 33,F 33 37]⟩,⟨26214400,[T 0 15],[F 0 33,F 33 38]⟩,⟨29491200,[T 0 16],[F 0 34,T 34 38,T 38 39]⟩,⟨32768000,[T 0 17],[F 0 35,F 35 39]⟩,⟨36044800,[T 0 19],[F 0 35,F 35 40]⟩,⟨39321600,[T 0 20],[F 0 36,T 36 40,T 40 41]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowsG3 : ∀ j : Fin 16, GoodRow grid table 15 11 (48 + j.val)
  | ⟨0, _⟩ => checked_row grid table 15 11 48 ⟨1310720000,⟨-589360000,-501520000⟩,⟨-1211000000,-1170700000⟩,⟨61074200,100110600⟩,⟨114128300,150651900⟩,⟨79064800,115584300⟩,⟨0,0⟩⟩ rfl p48 (by decide +kernel)
  | ⟨1, _⟩ => checked_row grid table 15 11 49 ⟨1310720000,⟨-673900000,-589240000⟩,⟨-1170820000,-1124180000⟩,⟨54240900,92831400⟩,⟨116511100,152884800⟩,⟨75890800,112260600⟩,⟨0,0⟩⟩ rfl p49 (by decide +kernel)
  | ⟨2, _⟩ => checked_row grid table 15 11 50 ⟨1310720000,⟨-754780000,-673780000⟩,⟨-1124300000,-1071560000⟩,⟨47274200,85328100⟩,⟨118822600,155025900⟩,⟨72673100,108869400⟩,⟨0,0⟩⟩ rfl p50 (by decide +kernel)
  | ⟨3, _⟩ => checked_row grid table 15 11 51 ⟨1310720000,⟨-831560000,-754660000⟩,⟨-1071680000,-1013140000⟩,⟨40194800,77619600⟩,⟨121062800,157072500⟩,⟨69409400,105413400⟩,⟨0,0⟩⟩ rfl p51 (by decide +kernel)
  | ⟨4, _⟩ => checked_row grid table 15 11 52 ⟨1310720000,⟨-903840000,-831440000⟩,⟨-1013260000,-949220000⟩,⟨33018800,69722100⟩,⟨123229400,159024600⟩,⟨66106600,101895300⟩,⟨0,0⟩⟩ rfl p52 (by decide +kernel)
  | ⟨5, _⟩ => checked_row grid table 15 11 53 ⟨1310720000,⟨-971220000,-903720000⟩,⟨-949340000,-880160000⟩,⟨25762300,61657200⟩,⟨125322400,160882200⟩,⟨62762400,98312400⟩,⟨0,0⟩⟩ rfl p53 (by decide +kernel)
  | ⟨6, _⟩ => checked_row grid table 15 11 54 ⟨1310720000,⟨-1033360000,-971100000⟩,⟨-880280000,-806320000⟩,⟨18443700,53446500⟩,⟨127339500,162642600⟩,⟨59379100,94672800⟩,⟨0,0⟩⟩ rfl p54 (by decide +kernel)
  | ⟨7, _⟩ => checked_row grid table 15 11 55 ⟨1310720000,⟨-1089880000,-1033240000⟩,⟨-806440000,-728120000⟩,⟨11081400,45103500⟩,⟨129280700,164303100⟩,⟨55961300,90976500⟩,⟨0,0⟩⟩ rfl p55 (by decide +kernel)
  | ⟨8, _⟩ => checked_row grid table 15 11 56 ⟨1310720000,⟨-1140500000,-1089760000⟩,⟨-728240000,-645980000⟩,⟨3691500,36655200⟩,⟨131143700,165866400⟩,⟨52509000,87223500⟩,⟨0,0⟩⟩ rfl p56 (by decide +kernel)
  | ⟨9, _⟩ => checked_row grid table 15 11 57 ⟨1310720000,⟨-1184920000,-1140380000⟩,⟨-646100000,-560340000⟩,⟨-4349700,28115100⟩,⟨132926200,167329800⟩,⟨49026800,83419200⟩,⟨0,0⟩⟩ rfl p57 (by decide +kernel)
  | ⟨10, _⟩ => checked_row grid table 15 11 58 ⟨1310720000,⟨-1222940000,-1184800000⟩,⟨-560460000,-471660000⟩,⟨-13024800,19510200⟩,⟨134630500,168690600⟩,⟨45514700,79563600⟩,⟨0,0⟩⟩ rfl p58 (by decide +kernel)
  | ⟨11, _⟩ => checked_row grid table 15 11 59 ⟨1310720000,⟨-1254340000,-1222820000⟩,⟨-471780000,-380420000⟩,⟨-21667500,10856700⟩,⟨136252000,169951500⟩,⟨41975000,75662100⟩,⟨0,0⟩⟩ rfl p59 (by decide +kernel)
  | ⟨12, _⟩ => checked_row grid table 15 11 60 ⟨1310720000,⟨-1278920000,-1254220000⟩,⟨-380540000,-287120000⟩,⟨-30258900,2178900⟩,⟨137793000,171109800⟩,⟨38407700,71712000⟩,⟨0,0⟩⟩ rfl p60 (by decide +kernel)
  | ⟨13, _⟩ => checked_row grid table 15 11 61 ⟨1310720000,⟨-1296580000,-1278800000⟩,⟨-287240000,-192260000⟩,⟨-38777400,-5540700⟩,⟨139251200,172165500⟩,⟨34819700,67721400⟩,⟨0,0⟩⟩ rfl p61 (by decide +kernel)
  | ⟨14, _⟩ => checked_row grid table 15 11 62 ⟨1310720000,⟨-1307220000,-1296460000⟩,⟨-192380000,-96360000⟩,⟨-47201400,-12923700⟩,⟨140624300,173118600⟩,⟨31211000,63690300⟩,⟨0,0⟩⟩ rfl p62 (by decide +kernel)
  | ⟨15, _⟩ => checked_row grid table 15 11 63 ⟨1310720000,⟨-1310720000,-1307100000⟩,⟨-96480000,60000⟩,⟨-55512000,-20276800⟩,⟨141914600,173963700⟩,⟨27581600,59618700⟩,⟨0,0⟩⟩ rfl p63 (by decide +kernel)
  | ⟨_ + 16, h⟩ => absurd h (by omega)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
theorem boundsG3 : ∀ j : Fin 16, ∀ k : Fin 64, mass k (48 + j.val) ≤ table.lower (48 + j.val) (projectionRange grid (48 + j.val) (k.val*4) 4) (2*grid.cap) table.bins := by decide +kernel

def p64 : Array SexticBands.Piece := #[⟨3276800,[T 0 10,T 10 20,F 20 28,T 28 29],[F 0 30]⟩,⟨6553600,[T 0 10,T 10 18,T 18 23,T 23 26,T 26 27],[F 0 30,T 30 31,T 31 32]⟩,⟨9830400,[T 0 10,T 10 14,T 14 19,T 19 22,T 22 24,T 24 25],[F 0 30,T 30 32,T 32 33]⟩,⟨13107200,[T 0 10,T 13 14,T 14 16,T 16 18,T 18 20,T 20 21,T 21 22],[F 0 31,T 31 33,T 33 34]⟩,⟨16384000,[T 0 10],[F 0 31,T 31 34,T 34 35]⟩,⟨19660800,[T 0 11],[F 0 32,T 32 35,T 35 36]⟩,⟨22937600,[T 0 13],[F 0 32,T 32 36]⟩,⟨26214400,[T 0 15],[F 0 33,F 33 37]⟩,⟨29491200,[T 0 16],[F 0 33,T 33 37,T 37 38]⟩,⟨32768000,[T 0 18],[F 0 34,T 34 38,T 38 39]⟩,⟨36044800,[T 0 19],[F 0 35,T 35 39]⟩,⟨39321600,[T 0 20],[F 0 35,F 35 40]⟩]
def p65 : Array SexticBands.Piece := #[⟨3276800,[T 0 11,T 11 21,⟨⟨21,27⟩,false,3276800⟩,T 27 28,T 28 29],[F 0 29,T 29 30]⟩,⟨6553600,[T 0 11,T 11 19,T 19 24,T 24 26,T 26 27],[F 0 29,T 29 31]⟩,⟨9830400,[T 0 11,T 11 16,T 16 20,T 20 23,T 23 24,T 24 25],[F 0 29,T 29 32]⟩,⟨13107200,[T 0 11,T 13 14,T 14 16,T 16 18,T 18 20,T 20 21,T 21 22],[F 0 30,T 30 33]⟩,⟨16384000,[T 0 11],[F 0 30,T 30 33,T 33 34]⟩,⟨19660800,[T 0 11],[F 0 31,T 31 34,T 34 35]⟩,⟨22937600,[T 0 13],[F 0 31,T 31 35,T 35 36]⟩,⟨26214400,[T 0 15],[F 0 32,T 32 36]⟩,⟨29491200,[T 0 17],[F 0 33,F 33 37]⟩,⟨32768000,[T 0 18],[F 0 33,T 33 37,T 37 38]⟩,⟨36044800,[T 0 19,T 19 20],[F 0 34,T 34 38]⟩,⟨39321600,[T 0 21],[F 0 35,F 35 39]⟩]
def p66 : Array SexticBands.Piece := #[⟨3276800,[T 0 13,T 13 22,T 22 26,T 26 28],[F 0 28,T 28 29,T 29 30]⟩,⟨6553600,[T 0 13,T 13 20,T 20 24,T 24 26,T 26 27],[F 0 28,T 28 30,T 30 31]⟩,⟨9830400,[T 0 13,T 13 18,T 18 22,T 22 24,T 24 25],[F 0 28,T 28 31,T 31 32]⟩,⟨13107200,[T 0 13,T 13 15,T 15 17,T 17 19,T 19 21,T 21 22],[F 0 29,T 29 32,T 32 33]⟩,⟨16384000,[T 0 13],[F 0 29,T 29 32,T 32 33]⟩,⟨19660800,[T 0 13],[F 0 30,T 30 33,T 33 34]⟩,⟨22937600,[T 0 13],[F 0 31,T 31 34,T 34 35]⟩,⟨26214400,[T 0 15],[F 0 31,T 31 35,T 35 36]⟩,⟨29491200,[T 0 17],[F 0 32,T 32 36]⟩,⟨32768000,[T 0 18,T 18 19],[F 0 33,T 33 36,T 36 37]⟩,⟨36044800,[T 0 19,T 19 20],[F 0 33,T 33 37,T 37 38]⟩,⟨39321600,[T 0 21],[F 0 34,T 34 38]⟩]
def p67 : Array SexticBands.Piece := #[⟨3276800,[T 0 13,T 13 22,T 22 26,T 26 27,T 27 28],[F 0 27,T 27 29]⟩,⟨6553600,[T 0 13,T 13 20,T 20 24,T 24 26],[F 0 27,T 27 29,T 29 30]⟩,⟨9830400,[T 0 13,T 13 18,T 18 22,T 22 24,T 24 25],[F 0 27,T 27 30,T 30 31]⟩,⟨13107200,[T 0 13,T 13 15,T 15 17,T 17 19,T 19 21,T 21 22],[F 0 28,T 28 31,T 31 32]⟩,⟨16384000,[T 0 13],[F 0 28,T 28 32,T 32 33]⟩,⟨19660800,[T 0 13],[F 0 29,T 29 33]⟩,⟨22937600,[T 0 13],[F 0 30,T 30 33,T 33 34]⟩,⟨26214400,[T 0 15],[F 0 30,T 30 34,T 34 35]⟩,⟨29491200,[T 0 17],[F 0 31,T 31 35]⟩,⟨32768000,[T 0 18,T 18 19],[F 0 32,T 32 35,T 35 36]⟩,⟨36044800,[T 0 19,T 19 20],[F 0 33,T 33 36,T 36 37]⟩,⟨39321600,[T 0 20,T 20 21],[F 0 33,T 33 37]⟩]
def p68 : Array SexticBands.Piece := #[⟨3276800,[T 0 14,T 14 22,T 22 26,T 26 27],[F 0 26,T 26 28]⟩,⟨6553600,[T 0 14,T 14 21,T 21 24,T 24 25,T 25 26],[F 0 26,T 26 29]⟩,⟨9830400,[T 0 14,T 14 19,T 19 22,T 22 23,T 23 24],[F 0 26,T 26 29,T 29 30]⟩,⟨13107200,[T 0 14,T 14 17,T 17 19,T 19 21,T 21 22],[F 0 27,T 27 30,T 30 31]⟩,⟨16384000,[T 0 14],[F 0 27,T 27 31,T 31 32]⟩,⟨19660800,[T 0 14],[F 0 28,T 28 32,T 32 33]⟩,⟨22937600,[T 0 14],[F 0 29,T 29 32,T 32 33]⟩,⟨26214400,[T 0 15],[F 0 30,T 30 33,T 33 34]⟩,⟨29491200,[T 0 16,T 16 17],[T 0 30,T 30 34]⟩,⟨32768000,[T 0 18,T 18 19],[T 0 31,T 31 34,T 34 35]⟩,⟨36044800,[T 0 19,T 19 20],[F 0 32,T 32 35,T 35 36]⟩,⟨39321600,[T 0 20,T 20 21,T 21 22],[T 0 32,T 32 36]⟩]
def p69 : Array SexticBands.Piece := #[⟨3276800,[T 0 15,T 15 23,T 23 26,T 26 27],[F 0 24,T 24 27,T 27 28]⟩,⟨6553600,[T 0 15,T 15 21,T 21 24,T 24 25],[F 0 25,T 25 28,T 28 29]⟩,⟨9830400,[T 0 15,T 15 20,T 20 22,T 22 23,T 23 24],[F 0 25,T 25 28,T 28 29]⟩,⟨13107200,[T 0 15,T 15 18,T 18 20,T 20 21],[F 0 26,T 26 29,T 29 30]⟩,⟨16384000,[T 0 15],[F 0 26,T 26 30,T 30 31]⟩,⟨19660800,[T 0 15],[F 0 27,T 27 31,T 31 32]⟩,⟨22937600,[T 0 15],[T 0 28,T 28 32]⟩,⟨26214400,[T 0 15],[T 0 29,T 29 32,T 32 33]⟩,⟨29491200,[T 0 16,T 16 17],[T 0 30,T 30 33,T 33 34]⟩,⟨32768000,[T 0 17,T 17 19],[T 0 30,T 30 33,T 33 34]⟩,⟨36044800,[T 0 19,T 19 20],[T 0 31,T 31 34,T 34 35]⟩,⟨39321600,[T 0 20,T 20 21,T 21 22],[T 0 32,T 32 35]⟩]
def p70 : Array SexticBands.Piece := #[⟨3276800,[T 0 15,T 15 22,T 22 25,T 25 26],[F 0 23,T 23 26,T 26 27]⟩,⟨6553600,[T 0 15,T 15 21,T 21 24,T 24 25],[F 0 23,T 23 27,T 27 28]⟩,⟨9830400,[T 0 15,T 15 19,T 19 22,T 22 23],[F 0 23,T 23 27,T 27 28,T 28 29]⟩,⟨13107200,[T 0 15,T 15 18,T 18 20,T 20 21],[T 0 24,T 24 28,T 28 29]⟩,⟨16384000,[T 0 15],[T 0 25,T 25 29,T 29 30]⟩,⟨19660800,[T 0 15],[T 0 26,T 26 30,T 30 31]⟩,⟨22937600,[T 0 15],[T 0 27,T 27 31]⟩,⟨26214400,[T 0 15],[T 0 28,T 28 31,T 31 32]⟩,⟨29491200,[T 0 15,T 15 17],[T 0 29,T 29 32]⟩,⟨32768000,[T 0 17,T 17 18,T 18 19],[T 0 30,T 30 33]⟩,⟨36044800,[T 0 18,T 18 20],[T 0 31,T 31 33]⟩,⟨39321600,[T 0 20,T 20 21,T 21 22],[T 0 32,T 32 34]⟩]
def p71 : Array SexticBands.Piece := #[⟨3276800,[T 0 16,T 16 22,T 22 24,T 24 25],[F 0 21,T 21 25,T 25 26]⟩,⟨6553600,[T 0 16,T 16 21,T 21 23,T 23 24],[F 0 21,T 21 25,T 25 27]⟩,⟨9830400,[T 0 16,T 16 20,T 20 22],[T 0 22,T 22 26,T 26 27,T 27 28]⟩,⟨13107200,[T 0 16,T 16 18,T 18 19,T 19 20,T 20 21],[T 0 23,T 23 27,T 27 28]⟩,⟨16384000,[T 0 16],[T 0 25,T 25 28,T 28 29]⟩,⟨19660800,[T 0 16],[T 0 26,T 26 29,T 29 30]⟩,⟨22937600,[T 0 16],[T 0 27,T 27 30]⟩,⟨26214400,[T 0 16],[T 0 28,T 28 30,T 30 31]⟩,⟨29491200,[T 0 16,T 16 17],[T 0 29,T 29 31]⟩,⟨32768000,[T 0 16,T 16 18],[T 0 30,T 30 32]⟩,⟨36044800,[T 0 18,T 18 20],[T 0 30,T 30 32]⟩,⟨39321600,[T 0 19,T 19 21,T 21 22],[T 0 31,T 31 33]⟩]
def p72 : Array SexticBands.Piece := #[⟨3276800,[T 0 16,T 16 22,T 22 24],[F 0 19,T 19 24,T 24 25]⟩,⟨6553600,[T 0 16,T 16 21,T 21 23],[T 0 20,T 20 25,T 25 26]⟩,⟨9830400,[T 0 16,T 16 19,T 19 21,T 21 22],[T 0 22,T 22 26,T 26 27]⟩,⟨13107200,[T 0 16,T 16 18,T 18 19,T 19 20],[T 0 23,T 23 26,T 26 27]⟩,⟨16384000,[T 0 16],[T 0 24,T 24 27,T 27 28]⟩,⟨19660800,[T 0 16],[T 0 25,T 25 28,T 28 29]⟩,⟨22937600,[T 0 16],[T 0 26,T 26 29]⟩,⟨26214400,[T 0 16],[T 0 27,T 27 29,T 29 30]⟩,⟨29491200,[T 0 16],[T 0 28,T 28 30]⟩,⟨32768000,[T 0 16,T 16 17,T 17 18],[T 0 29,T 29 30,T 30 31]⟩,⟨36044800,[T 0 17,T 17 19,T 19 20],[T 0 30,T 30 31]⟩,⟨39321600,[T 0 18,T 18 20,T 20 21],[T 0 30,T 30 31]⟩]
def p73 : Array SexticBands.Piece := #[⟨3276800,[T 0 16,T 16 21,T 21 23],[F 0 17,T 17 22,T 22 24]⟩,⟨6553600,[T 0 16,T 16 20,T 20 22],[T 0 20,T 20 24,T 24 25]⟩,⟨9830400,[T 0 16,T 16 19,T 19 20,T 20 21],[T 0 21,T 21 25,T 25 26]⟩,⟨13107200,[T 0 16,T 16 18,T 18 19],[T 0 23,T 23 26]⟩,⟨16384000,[T 0 16],[T 0 24,T 24 26,T 26 27]⟩,⟨19660800,[T 0 16],[T 0 25,T 25 27]⟩,⟨22937600,[T 0 16],[T 0 26,T 26 28]⟩,⟨26214400,[T 0 16],[T 0 27,T 27 28]⟩,⟨29491200,[T 0 16],[T 0 27,T 27 29]⟩,⟨32768000,[T 0 16,T 16 17],[T 0 28,T 28 29]⟩,⟨36044800,[T 0 16,T 16 18,T 18 19],[T 0 29,T 29 30]⟩,⟨39321600,[T 0 17,T 17 19,T 19 20,T 20 21],[T 0 30]⟩]
def p74 : Array SexticBands.Piece := #[⟨3276800,[T 0 16,T 16 20,T 20 22],[T 0 16,T 16 21,T 21 23]⟩,⟨6553600,[T 0 16,T 16 20,T 20 21],[T 0 19,T 19 23,T 23 24]⟩,⟨9830400,[T 0 16,T 16 19,T 19 20],[T 0 21,T 21 24,T 24 25]⟩,⟨13107200,[T 0 16,T 16 17,T 17 18,T 18 19],[T 0 22,T 22 24,T 24 25]⟩,⟨16384000,[T 0 16],[T 0 23,T 23 25,T 25 26]⟩,⟨19660800,[T 0 16],[T 0 24,T 24 26]⟩,⟨22937600,[T 0 16],[T 0 25,T 25 26,T 26 27]⟩,⟨26214400,[T 0 16],[T 0 26,T 26 27]⟩,⟨29491200,[T 0 16],[T 0 27]⟩,⟨32768000,[T 0 16],[T 0 27,T 27 28]⟩,⟨36044800,[T 0 16,T 16 18],[T 0 28]⟩,⟨39321600,[T 0 16,T 16 19,T 19 20],[T 0 29]⟩]
def p75 : Array SexticBands.Piece := #[⟨3276800,[T 0 16,T 16 20,T 20 21],[T 0 16,T 16 20,T 20 22]⟩,⟨6553600,[T 0 16,T 16 19,T 19 20],[T 0 19,T 19 22,T 22 23]⟩,⟨9830400,[T 0 16,T 16 18,T 18 19],[T 0 20,T 20 23]⟩,⟨13107200,[T 0 16,T 16 17,T 17 18],[T 0 21,T 21 23,T 23 24]⟩,⟨16384000,[T 0 16],[T 0 22,T 22 24]⟩,⟨19660800,[T 0 16],[T 0 23,T 23 24,T 24 25]⟩,⟨22937600,[T 0 16],[T 0 24,T 24 25]⟩,⟨26214400,[T 0 16],[T 0 25,T 25 26]⟩,⟨29491200,[T 0 16],[T 0 26]⟩,⟨32768000,[T 0 16],[T 0 26]⟩,⟨36044800,[T 0 16,T 16 17],[T 0 27]⟩,⟨39321600,[T 0 16,T 16 18,T 18 19],[T 0 27]⟩]
def p76 : Array SexticBands.Piece := #[⟨3276800,[T 0 15,T 15 19,T 19 20],[T 0 15,T 15 19,T 19 21]⟩,⟨6553600,[T 0 15,T 15 18,T 18 19],[T 0 18,T 18 21]⟩,⟨9830400,[T 0 15,T 15 17,T 17 18],[T 0 19,T 19 21,T 21 22]⟩,⟨13107200,[T 0 15,T 15 16,T 16 17],[T 0 21,T 21 22]⟩,⟨16384000,[T 0 15],[T 0 21,T 21 23]⟩,⟨19660800,[T 0 15],[T 0 22,T 22 23]⟩,⟨22937600,[T 0 15],[T 0 23,T 23 24]⟩,⟨26214400,[T 0 15],[T 0 24]⟩,⟨29491200,[T 0 15],[T 0 24]⟩,⟨32768000,[T 0 15],[T 0 25]⟩,⟨36044800,[T 0 15,T 15 16],[T 0 25]⟩,⟨39321600,[T 0 15,T 15 17,T 17 18],[T 0 26]⟩]
def p77 : Array SexticBands.Piece := #[⟨3276800,[T 0 15,T 15 18,T 18 19],[T 0 15,T 15 18,T 18 19,T 19 20]⟩,⟨6553600,[T 0 15,T 15 17,T 17 18],[T 0 17,T 17 19,T 19 20]⟩,⟨9830400,[T 0 15,T 15 16,T 16 17],[T 0 18,T 18 20,T 20 21]⟩,⟨13107200,[T 0 15,T 15 16],[T 0 19,T 19 21]⟩,⟨16384000,[T 0 15],[T 0 20,T 20 21]⟩,⟨19660800,[T 0 15],[T 0 21,T 21 22]⟩,⟨22937600,[T 0 15],[T 0 22]⟩,⟨26214400,[T 0 15],[T 0 22]⟩,⟨29491200,[T 0 15],[T 0 23]⟩,⟨32768000,[T 0 15],[T 0 23]⟩,⟨36044800,[T 0 15],[T 0 24]⟩,⟨39321600,[T 0 15,T 15 16],[T 0 24]⟩]
def p78 : Array SexticBands.Piece := #[⟨3276800,[T 0 14,T 14 17,T 17 18],[T 0 14,T 14 17,T 17 18]⟩,⟨6553600,[T 0 14,T 14 16,T 16 17],[T 0 16,T 16 18,T 18 19]⟩,⟨9830400,[T 0 14,T 14 15,T 15 16],[T 0 17,T 17 19]⟩,⟨13107200,[T 0 14,T 14 15],[T 0 18,T 18 19]⟩,⟨16384000,[T 0 14],[T 0 19,T 19 20]⟩,⟨19660800,[T 0 14],[T 0 20]⟩,⟨22937600,[T 0 14],[T 0 20]⟩,⟨26214400,[T 0 14],[T 0 21]⟩,⟨29491200,[T 0 14],[T 0 21]⟩,⟨32768000,[T 0 14],[T 0 22]⟩,⟨36044800,[T 0 14],[T 0 22]⟩,⟨39321600,[T 0 14],[T 0 23]⟩]
def p79 : Array SexticBands.Piece := #[⟨3276800,[T 0 13,T 13 15,T 15 16],[T 0 13,T 13 16,T 16 17]⟩,⟨6553600,[T 0 13,T 13 15],[T 0 15,T 15 17]⟩,⟨9830400,[T 0 13,T 13 14,T 14 15],[T 0 16,T 16 17]⟩,⟨13107200,[T 0 13],[T 0 17,T 17 18]⟩,⟨16384000,[T 0 13],[T 0 18]⟩,⟨19660800,[T 0 13],[T 0 18]⟩,⟨22937600,[T 0 13],[T 0 19]⟩,⟨26214400,[T 0 13],[T 0 19]⟩,⟨29491200,[T 0 13],[T 0 20]⟩,⟨32768000,[T 0 13],[T 0 20]⟩,⟨36044800,[T 0 13],[T 0 20]⟩,⟨39321600,[T 0 13],[T 0 21]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowsG4 : ∀ j : Fin 16, GoodRow grid table 15 11 (64 + j.val)
  | ⟨0, _⟩ => checked_row grid table 15 11 64 ⟨1310720000,⟨-1310720000,-1307100000⟩,⟨-60000,96480000⟩,⟨-63690300,-27581600⟩,⟨143117500,174706200⟩,⟨23936100,55512000⟩,⟨0,0⟩⟩ rfl p64 (by decide +kernel)
  | ⟨1, _⟩ => checked_row grid table 15 11 65 ⟨1310720000,⟨-1307220000,-1296460000⟩,⟨96360000,192380000⟩,⟨-71712000,-34819700⟩,⟨144235300,175343400⟩,⟨20276800,51372900⟩,⟨0,0⟩⟩ rfl p65 (by decide +kernel)
  | ⟨2, _⟩ => checked_row grid table 15 11 66 ⟨1310720000,⟨-1296580000,-1278800000⟩,⟨192260000,287240000⟩,⟨-79563600,-41975000⟩,⟨145265700,175875300⟩,⟨16606000,47201400⟩,⟨0,0⟩⟩ rfl p66 (by decide +kernel)
  | ⟨3, _⟩ => checked_row grid table 15 11 67 ⟨1310720000,⟨-1278920000,-1254220000⟩,⟨287120000,380540000⟩,⟨-87223500,-49026800⟩,⟨146206400,176301900⟩,⟨12923700,43000200⟩,⟨0,0⟩⟩ rfl p67 (by decide +kernel)
  | ⟨4, _⟩ => checked_row grid table 15 11 68 ⟨1310720000,⟨-1254340000,-1222820000⟩,⟨380420000,471780000⟩,⟨-94672800,-55961300⟩,⟨147062000,176620500⟩,⟨9234500,38777400⟩,⟨0,0⟩⟩ rfl p68 (by decide +kernel)
  | ⟨5, _⟩ => checked_row grid table 15 11 69 ⟨1310720000,⟨-1222940000,-1184800000⟩,⟨471660000,560460000⟩,⟨-101895300,-62762400⟩,⟨147827900,176833800⟩,⟨5540700,34527600⟩,⟨0,0⟩⟩ rfl p69 (by decide +kernel)
  | ⟨6, _⟩ => checked_row grid table 15 11 70 ⟨1310720000,⟨-1184920000,-1140380000⟩,⟨560340000,646100000⟩,⟨-108869400,-69409400⟩,⟨148506400,176941800⟩,⟨1842300,30258900⟩,⟨0,0⟩⟩ rfl p70 (by decide +kernel)
  | ⟨7, _⟩ => checked_row grid table 15 11 71 ⟨1310720000,⟨-1140500000,-1089760000⟩,⟨645980000,728240000⟩,⟨-115584300,-75890800⟩,⟨149092900,176947200⟩,⟨-2178900,25971300⟩,⟨0,0⟩⟩ rfl p71 (by decide +kernel)
  | ⟨8, _⟩ => checked_row grid table 15 11 72 ⟨1310720000,⟨-1089880000,-1033240000⟩,⟨728120000,806440000⟩,⟨-122018400,-82190500⟩,⟨149592000,176947200⟩,⟨-6520500,21667500⟩,⟨0,0⟩⟩ rfl p72 (by decide +kernel)
  | ⟨9, _⟩ => checked_row grid table 15 11 73 ⟨1310720000,⟨-1033360000,-971100000⟩,⟨806320000,880280000⟩,⟨-128160900,-88290100⟩,⟨149999100,176947200⟩,⟨-10856700,17350200⟩,⟨0,0⟩⟩ rfl p73 (by decide +kernel)
  | ⟨10, _⟩ => checked_row grid table 15 11 74 ⟨1310720000,⟨-971220000,-903720000⟩,⟨880160000,949340000⟩,⟨-133992900,-94178100⟩,⟨150169300,176947200⟩,⟨-15187500,13024800⟩,⟨0,0⟩⟩ rfl p74 (by decide +kernel)
  | ⟨11, _⟩ => checked_row grid table 15 11 75 ⟨1310720000,⟨-903840000,-831440000⟩,⟨949220000,1013260000⟩,⟨-139503600,-99840700⟩,⟨149805900,176947200⟩,⟨-19510200,8688600⟩,⟨0,0⟩⟩ rfl p75 (by decide +kernel)
  | ⟨12, _⟩ => checked_row grid table 15 11 76 ⟨1310720000,⟨-831560000,-754660000⟩,⟨1013140000,1071680000⟩,⟨-144676800,-105259500⟩,⟨149352800,176947200⟩,⟨-23819400,4349700⟩,⟨0,0⟩⟩ rfl p76 (by decide +kernel)
  | ⟨13, _⟩ => checked_row grid table 15 11 77 ⟨1310720000,⟨-754780000,-673780000⟩,⟨1071560000,1124300000⟩,⟨-149501700,-110427600⟩,⟨148810000,176947200⟩,⟨-28115100,8100⟩,⟨0,0⟩⟩ rfl p77 (by decide +kernel)
  | ⟨14, _⟩ => checked_row grid table 15 11 78 ⟨1310720000,⟨-673900000,-589240000⟩,⟨1124180000,1170820000⟩,⟨-153967500,-115328900⟩,⟨148177500,176901300⟩,⟨-32394600,-3691500⟩,⟨0,0⟩⟩ rfl p78 (by decide +kernel)
  | ⟨15, _⟩ => checked_row grid table 15 11 79 ⟨1310720000,⟨-589360000,-501520000⟩,⟨1170700000,1211000000⟩,⟨-158060700,-119949600⟩,⟨147457600,176742000⟩,⟨-36655200,-7387600⟩,⟨0,0⟩⟩ rfl p79 (by decide +kernel)
  | ⟨_ + 16, h⟩ => absurd h (by omega)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
theorem boundsG4 : ∀ j : Fin 16, ∀ k : Fin 64, mass k (64 + j.val) ≤ table.lower (64 + j.val) (projectionRange grid (64 + j.val) (k.val*4) 4) (2*grid.cap) table.bins := by decide +kernel

def p80 : Array SexticBands.Piece := #[⟨3276800,[T 0 12,T 12 14],[T 0 12,T 12 14,T 14 15]⟩,⟨6553600,[T 0 12,T 12 13,T 13 14],[T 0 14,T 14 15]⟩,⟨9830400,[T 0 12,T 12 13],[T 0 15,T 15 16]⟩,⟨13107200,[T 0 12],[T 0 15,T 15 16]⟩,⟨16384000,[T 0 12],[T 0 16]⟩,⟨19660800,[T 0 12],[T 0 16]⟩,⟨22937600,[T 0 12],[T 0 17]⟩,⟨26214400,[T 0 12],[T 0 17]⟩,⟨29491200,[T 0 12],[T 0 18]⟩,⟨32768000,[T 0 12],[T 0 18]⟩,⟨36044800,[T 0 12],[T 0 18]⟩,⟨39321600,[T 0 12],[T 0 19]⟩]
def p81 : Array SexticBands.Piece := #[⟨3276800,[T 0 11,T 11 12,T 12 13],[T 0 11,T 11 13]⟩,⟨6553600,[T 0 11,T 11 12],[T 0 12,T 12 13]⟩,⟨9830400,[T 0 11],[T 0 13]⟩,⟨13107200,[T 0 11],[T 0 13,T 13 14]⟩,⟨16384000,[T 0 11],[T 0 14]⟩,⟨19660800,[T 0 11],[T 0 14]⟩,⟨22937600,[T 0 11],[T 0 15]⟩,⟨26214400,[T 0 11],[T 0 15]⟩,⟨29491200,[T 0 11],[T 0 15]⟩,⟨32768000,[T 0 11],[T 0 15]⟩,⟨36044800,[T 0 11],[T 0 16]⟩,⟨39321600,[T 0 11],[T 0 16]⟩]
def p82 : Array SexticBands.Piece := #[⟨3276800,[T 0 9,T 9 10],[T 0 9,T 9 10,T 10 11]⟩,⟨6553600,[T 0 9,T 9 10],[T 0 10,T 10 11]⟩,⟨9830400,[T 0 9],[T 0 11]⟩,⟨13107200,[T 0 9],[T 0 11]⟩,⟨16384000,[T 0 9],[T 0 11]⟩,⟨19660800,[T 0 9],[T 0 12]⟩,⟨22937600,[T 0 9],[T 0 12]⟩,⟨26214400,[T 0 9],[T 0 12]⟩,⟨29491200,[T 0 9],[T 0 12]⟩,⟨32768000,[T 0 9],[T 0 13]⟩,⟨36044800,[T 0 9],[T 0 13]⟩,⟨39321600,[T 0 9],[T 0 13]⟩]
def p83 : Array SexticBands.Piece := #[⟨3276800,[T 0 7,T 7 8],[T 0 7,T 7 8]⟩,⟨6553600,[T 0 7],[T 0 7,T 7 8]⟩,⟨9830400,[T 0 7],[T 0 8]⟩,⟨13107200,[T 0 7],[T 0 8]⟩,⟨16384000,[T 0 7],[T 0 8]⟩,⟨19660800,[T 0 7],[T 0 8]⟩,⟨22937600,[T 0 7],[T 0 9]⟩,⟨26214400,[T 0 7],[T 0 9]⟩,⟨29491200,[T 0 7],[T 0 9]⟩,⟨32768000,[T 0 7],[T 0 9]⟩,⟨36044800,[T 0 7],[T 0 9]⟩,⟨39321600,[T 0 7],[T 0 9]⟩]
def p84 : Array SexticBands.Piece := #[⟨3276800,[T 0 3],[T 0 3]⟩,⟨6553600,[T 0 3],[T 0 3,T 3 4]⟩,⟨9830400,[T 0 3],[T 0 4]⟩,⟨13107200,[T 0 3],[T 0 4]⟩,⟨16384000,[T 0 3],[T 0 4]⟩,⟨19660800,[T 0 3],[T 0 4]⟩,⟨22937600,[T 0 3],[T 0 4]⟩,⟨26214400,[T 0 3],[T 0 4]⟩,⟨29491200,[T 0 3],[T 0 4]⟩,⟨32768000,[T 0 3],[T 0 4]⟩,⟨36044800,[T 0 3],[T 0 4]⟩,⟨39321600,[T 0 3],[T 0 4]⟩]
def p85 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[],[]⟩,⟨32768000,[],[]⟩,⟨36044800,[],[]⟩,⟨39321600,[],[]⟩]
def p86 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[],[]⟩,⟨32768000,[],[]⟩,⟨36044800,[],[]⟩,⟨39321600,[],[]⟩]
def p87 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[],[]⟩,⟨32768000,[],[]⟩,⟨36044800,[],[]⟩,⟨39321600,[],[]⟩]
def p88 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[],[]⟩,⟨32768000,[],[]⟩,⟨36044800,[],[]⟩,⟨39321600,[],[]⟩]
def p89 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[],[]⟩,⟨32768000,[],[]⟩,⟨36044800,[],[]⟩,⟨39321600,[],[]⟩]
def p90 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[],[]⟩,⟨32768000,[],[]⟩,⟨36044800,[],[]⟩,⟨39321600,[],[F 8 9,F 9 10,F 10 11,F 11 12,F 12 13,F 13 14,F 14 15,F 15 16,F 16 17,F 17 18,F 18 19,F 19 20]⟩]
def p91 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[],[]⟩,⟨32768000,[],[]⟩,⟨36044800,[],[F 8 9,F 9 10,F 10 11,F 11 12,F 12 13,F 13 14,F 14 15,F 15 16,F 16 17]⟩,⟨39321600,[],[F 4 5,F 5 7,F 7 9,F 9 11,F 11 13,F 13 15,F 15 17,F 17 18,F 18 19,F 19 20,F 20 21,F 21 22]⟩]
def p92 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[],[]⟩,⟨32768000,[],[]⟩,⟨36044800,[],[F 5 6,F 6 8,F 8 10,F 10 12,F 12 14,F 14 16,F 16 17,F 17 18,F 18 19]⟩,⟨39321600,[],[F 2 3,F 3 6,F 6 10,F 10 14,F 14 17,F 17 19,F 19 20,F 20 21,F 21 22,F 22 23]⟩]
def p93 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[],[]⟩,⟨32768000,[],[F 7 8,F 8 9,F 9 10,F 10 11,F 11 12,F 12 13,F 13 14,F 14 15,F 15 16]⟩,⟨36044800,[],[F 3 5,F 5 8,F 8 11,F 11 14,F 14 16,F 16 18,F 18 19,F 19 20]⟩,⟨39321600,[],[F 1 4,F 4 9,F 9 14,F 14 17,F 17 20,F 20 22,F 22 23]⟩]
def p94 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[],[]⟩,⟨32768000,[],[F 4 5,F 5 7,F 7 9,F 9 11,F 11 13,F 13 15,F 15 16,F 16 17,F 17 18]⟩,⟨36044800,[],[F 1 3,F 3 7,F 7 11,F 11 15,F 15 18,F 18 20,F 20 21]⟩,⟨39321600,[],[F 0 5,F 5 12,F 12 17,F 17 20,F 20 22,F 22 23,F 23 24]⟩]
def p95 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[],[F 7 8,F 8 9,F 9 10,F 10 11,F 11 12,F 12 13,F 13 14]⟩,⟨32768000,[],[F 2 3,F 3 5,F 5 8,F 8 11,F 11 14,F 14 16,F 16 17,F 17 18,F 18 19]⟩,⟨36044800,[],[F 0 4,F 4 10,F 10 15,F 15 18,F 18 20,F 20 21,F 21 22]⟩,⟨39321600,[⟨⟨0,1⟩,false,36044800⟩],[F 0 8,F 8 15,F 15 19,F 19 22,F 22 23,F 23 24]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowsG5 : ∀ j : Fin 16, GoodRow grid table 15 11 (80 + j.val)
  | ⟨0, _⟩ => checked_row grid table 15 11 80 ⟨1310720000,⟨-501640000,-411080000⟩,⟨1210880000,1244620000⟩,⟨-161773200,-124285100⟩,⟨146645700,176474700⟩,⟨-40891500,-11081400⟩,⟨0,0⟩⟩ rfl p80 (by decide +kernel)
  | ⟨1, _⟩ => checked_row grid table 15 11 81 ⟨1310720000,⟨-411200000,-318400000⟩,⟨1244500000,1271480000⟩,⟨-165096900,-128319300⟩,⟨145746400,176102100⟩,⟨-45103500,-14766000⟩,⟨0,0⟩⟩ rfl p81 (by decide +kernel)
  | ⟨2, _⟩ => checked_row grid table 15 11 82 ⟨1310720000,⟨-318520000,-224020000⟩,⟨1271360000,1291480000⟩,⟨-168023700,-132045300⟩,⟨144759700,175624200⟩,⟨-49291200,-18443700⟩,⟨0,0⟩⟩ rfl p82 (by decide +kernel)
  | ⟨3, _⟩ => checked_row grid table 15 11 83 ⟨1310720000,⟨-224140000,-128400000⟩,⟨1291360000,1304460000⟩,⟨-170545500,-135451600⟩,⟨143685600,175038300⟩,⟨-53446500,-22109900⟩,⟨0,0⟩⟩ rfl p83 (by decide +kernel)
  | ⟨4, _⟩ => checked_row grid table 15 11 84 ⟨1310720000,⟨-128520000,-32100000⟩,⟨1304340000,1310380000⟩,⟨-172654200,-138533600⟩,⟨142526400,174349800⟩,⟨-57569400,-25762300⟩,⟨0,0⟩⟩ rfl p84 (by decide +kernel)
  | ⟨5, _⟩ => checked_row grid table 15 11 85 ⟨1310720000,⟨-32220000,64360000⟩,⟨1309080000,1310720000⟩,⟨-174349800,-141279800⟩,⟨141279800,173553300⟩,⟨-61657200,-29398600⟩,⟨0,0⟩⟩ rfl p85 (by decide +kernel)
  | ⟨6, _⟩ => checked_row grid table 15 11 86 ⟨1310720000,⟨64240000,160500000⟩,⟨1300800000,1309200000⟩,⟨-175624200,-143685600⟩,⟨139948100,172654200⟩,⟨-65709900,-33018800⟩,⟨0,0⟩⟩ rfl p86 (by decide +kernel)
  | ⟨7, _⟩ => checked_row grid table 15 11 87 ⟨1310720000,⟨160380000,255760000⟩,⟨1285460000,1300920000⟩,⟨-176474700,-145746400⟩,⟨138533600,171649800⟩,⟨-69722100,-36616000⟩,⟨0,0⟩⟩ rfl p87 (by decide +kernel)
  | ⟨8, _⟩ => checked_row grid table 15 11 88 ⟨1310720000,⟨255640000,349640000⟩,⟨1263180000,1285580000⟩,⟨-176901300,-147457600⟩,⟨137034000,170545500⟩,⟨-73693800,-40194800⟩,⟨0,0⟩⟩ rfl p88 (by decide +kernel)
  | ⟨9, _⟩ => checked_row grid table 15 11 89 ⟨1310720000,⟨349520000,441620000⟩,⟨1234040000,1263300000⟩,⟨-176947200,-148810000⟩,⟨135451600,169335900⟩,⟨-77619600,-43748300⟩,⟨0,0⟩⟩ rfl p89 (by decide +kernel)
  | ⟨10, _⟩ => checked_row grid table 15 11 90 ⟨1310720000,⟨441500000,531200000⟩,⟨1198200000,1234160000⟩,⟨-176947200,-149805900⟩,⟨133788700,168023700⟩,⟨-81496800,-47274200⟩,⟨0,0⟩⟩ rfl p90 (by decide +kernel)
  | ⟨11, _⟩ => checked_row grid table 15 11 91 ⟨1310720000,⟨531080000,617920000⟩,⟨1155880000,1198320000⟩,⟨-176947200,-149592000⟩,⟨132045300,166611600⟩,⟨-85328100,-50772500⟩,⟨0,0⟩⟩ rfl p91 (by decide +kernel)
  | ⟨12, _⟩ => checked_row grid table 15 11 92 ⟨1310720000,⟨617800000,701280000⟩,⟨1107300000,1156000000⟩,⟨-176947200,-148506400⟩,⟨130221400,165096900⟩,⟨-89105400,-54240900⟩,⟨0,0⟩⟩ rfl p92 (by decide +kernel)
  | ⟨13, _⟩ => checked_row grid table 15 11 93 ⟨1310720000,⟨701160000,780840000⟩,⟨1052720000,1107420000⟩,⟨-176833800,-147062000⟩,⟨128319300,163485000⟩,⟨-92831400,-57674800⟩,⟨0,0⟩⟩ rfl p93 (by decide +kernel)
  | ⟨14, _⟩ => checked_row grid table 15 11 94 ⟨1310720000,⟨780720000,856180000⟩,⟨992420000,1052840000⟩,⟨-176301900,-145265700⟩,⟨126339000,161773200⟩,⟨-96500700,-61074200⟩,⟨0,0⟩⟩ rfl p94 (by decide +kernel)
  | ⟨15, _⟩ => checked_row grid table 15 11 95 ⟨1310720000,⟨856060000,926860000⟩,⟨926740000,992540000⟩,⟨-175343400,-143117500⟩,⟨124285100,159964200⟩,⟨-100110600,-64439100⟩,⟨0,0⟩⟩ rfl p95 (by decide +kernel)
  | ⟨_ + 16, h⟩ => absurd h (by omega)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
theorem boundsG5 : ∀ j : Fin 16, ∀ k : Fin 64, mass k (80 + j.val) ≤ table.lower (80 + j.val) (projectionRange grid (80 + j.val) (k.val*4) 4) (2*grid.cap) table.bins := by decide +kernel

def p96 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[],[F 5 6,F 6 8,F 8 10,F 10 12,F 12 13,F 13 14,F 14 15,F 15 16]⟩,⟨32768000,[],[F 1 3,F 3 7,F 7 12,F 12 15,F 15 17,F 17 18,F 18 19,F 19 20]⟩,⟨36044800,[⟨⟨0,1⟩,false,32768000⟩],[F 0 7,F 7 14,F 14 18,F 18 20,F 20 21,F 21 22,F 22 23]⟩,⟨39321600,[⟨⟨0,2⟩,false,36044800⟩],[F 0 10,F 10 17,F 17 21,F 21 23,F 23 24,F 24 25]⟩]
def p97 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[],[F 3 5,F 5 8,F 8 11,F 11 13,F 13 15,F 15 16,F 16 17]⟩,⟨32768000,[],[F 0 4,F 4 10,F 10 15,F 15 18,F 18 19,F 19 20,F 20 21]⟩,⟨36044800,[⟨⟨0,2⟩,false,32768000⟩],[F 0 9,F 9 16,F 16 20,F 20 22,F 22 23]⟩,⟨39321600,[T 0 3],[F 0 12,F 12 19,F 19 22,F 22 24,F 24 25]⟩]
def p98 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[F 6 7,F 7 8,F 8 9,F 9 10,F 10 11,F 11 12,F 12 13]⟩,⟨29491200,[],[F 1 2,F 2 5,F 5 9,F 9 13,F 13 16,F 16 17,F 17 18]⟩,⟨32768000,[⟨⟨0,1⟩,false,29491200⟩],[F 0 7,F 7 14,F 14 18,F 18 20,F 20 21]⟩,⟨36044800,[⟨⟨0,3⟩,false,32768000⟩],[F 0 11,F 11 18,F 18 21,F 21 23]⟩,⟨39321600,[T 0 4],[F 0 13,F 13 20,F 20 23,F 23 25]⟩]
def p99 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[F 4 5,F 5 7,F 7 9,F 9 11,F 11 13,F 13 14,F 14 15]⟩,⟨29491200,[],[F 0 3,F 3 9,F 9 14,F 14 17,F 17 18,F 18 19]⟩,⟨32768000,[⟨⟨0,2⟩,false,29491200⟩],[F 0 9,F 9 16,F 16 19,F 19 21,F 21 22]⟩,⟨36044800,[T 0 3],[F 0 12,F 12 19,F 19 22,F 22 23,F 23 24]⟩,⟨39321600,[T 0 5],[F 0 14,F 14 21,F 21 24,F 24 25,F 25 26]⟩]
def p100 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[F 2 3,F 3 6,F 6 10,F 10 13,F 13 15,F 15 16]⟩,⟨29491200,[⟨⟨0,1⟩,false,26214400⟩],[F 0 7,F 7 13,F 13 17,F 17 19]⟩,⟨32768000,[⟨⟨0,3⟩,false,29491200⟩],[F 0 11,F 11 18,F 18 21,F 21 22]⟩,⟨36044800,[T 0 4],[F 0 13,F 13 20,F 20 23,F 23 24]⟩,⟨39321600,[T 0 6],[F 0 16,F 16 22,F 22 25,F 25 26]⟩]
def p101 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[F 7 8,F 8 9,F 9 10,F 10 11]⟩,⟨26214400,[],[F 1 4,F 4 9,F 9 13,F 13 15,F 15 16,F 16 17]⟩,⟨29491200,[⟨⟨0,2⟩,false,26214400⟩],[F 0 9,F 9 15,F 15 18,F 18 19,F 19 20]⟩,⟨32768000,[⟨⟨0,4⟩,false,29491200⟩],[F 0 12,F 12 19,F 19 21,F 21 22]⟩,⟨36044800,[T 0 5],[F 0 15,F 15 21,F 21 23,F 23 24]⟩,⟨39321600,[T 0 7],[F 0 17,F 17 23,F 23 25,F 25 26]⟩]
def p102 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[F 4 5,F 5 7,F 7 9,F 9 11,F 11 12,F 12 13]⟩,⟨26214400,[],[F 0 5,F 5 11,F 11 15,F 15 17,F 17 18]⟩,⟨29491200,[⟨⟨0,3⟩,false,26214400⟩],[F 0 10,F 10 17,F 17 19,F 19 20]⟩,⟨32768000,[T 0 4],[F 0 13,F 13 19,F 19 22]⟩,⟨36044800,[T 0 6],[F 0 16,F 16 22,F 22 24]⟩,⟨39321600,[T 0 8],[F 0 18,F 18 24,F 24 25,F 25 26]⟩]
def p103 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[F 2 4,F 4 7,F 7 10,F 10 12,F 12 14,F 14 15]⟩,⟨26214400,[T 0 1],[F 0 8,F 8 14,F 14 17,F 17 18]⟩,⟨29491200,[T 0 3],[F 0 12,F 12 18,F 18 20,F 20 21]⟩,⟨32768000,[T 0 5],[F 0 14,F 14 20,F 20 22,F 22 23]⟩,⟨36044800,[T 0 7],[F 0 17,F 17 22,F 22 24]⟩,⟨39321600,[T 0 8],[F 0 18,F 18 24,T 24 25,F 25 26]⟩]
def p104 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[F 0 2,F 2 7,F 7 12,F 12 14,F 14 15,F 15 16]⟩,⟨26214400,[T 0 2],[F 0 9,F 9 15,F 15 18,F 18 19]⟩,⟨29491200,[T 0 4],[F 0 13,F 13 19,T 19 20,F 20 21]⟩,⟨32768000,[T 0 6],[F 0 15,F 15 21,T 21 22,F 22 23]⟩,⟨36044800,[T 0 8],[F 0 17,F 17 23,T 23 24]⟩,⟨39321600,[T 0 9],[F 0 19,F 19 24,T 24 25,F 25 26]⟩]
def p105 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[F 4 5,T 5 6,F 6 8,F 8 10,F 10 11,F 11 12]⟩,⟨22937600,[T 0 1],[F 0 6,F 6 12,F 12 15,T 15 16]⟩,⟨26214400,[T 0 3],[F 0 11,F 11 17,F 17 19]⟩,⟨29491200,[T 0 5],[F 0 14,F 14 19,F 19 21]⟩,⟨32768000,[T 0 7],[F 0 16,F 16 21,T 21 22,F 22 23]⟩,⟨36044800,[T 0 9],[F 0 18,F 18 23,T 23 24]⟩,⟨39321600,[T 0 10],[F 0 20,F 20 25,F 25 26]⟩]
def p106 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[F 2 4,F 4 7,F 7 10,F 10 12,F 12 13]⟩,⟨22937600,[T 0 2],[F 0 8,F 8 14,T 14 16,F 16 17]⟩,⟨26214400,[T 0 4],[F 0 12,T 12 17,F 17 19]⟩,⟨29491200,[T 0 6],[F 0 15,F 15 20,T 20 21]⟩,⟨32768000,[T 0 8],[F 0 17,F 17 22,F 22 23]⟩,⟨36044800,[T 0 10],[F 0 19,T 19 23,T 23 24]⟩,⟨39321600,[T 0 11],[F 0 20,F 20 25]⟩]
def p107 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[F 0 1,F 1 5,F 5 10,F 10 13,F 13 14]⟩,⟨22937600,[T 0 2],[F 0 10,F 10 15,F 15 17]⟩,⟨26214400,[T 0 5],[F 0 13,F 13 18,T 18 19]⟩,⟨29491200,[T 0 7],[F 0 15,F 15 20,T 20 21]⟩,⟨32768000,[T 0 9],[F 0 17,F 17 22,F 22 23]⟩,⟨36044800,[T 0 10],[F 0 19,T 19 23,T 23 24]⟩,⟨39321600,[T 0 12],[F 0 20,T 20 24,T 24 25]⟩]
def p108 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[F 6 7,F 7 8]⟩,⟨19660800,[],[F 0 5,F 5 11,T 11 13,T 13 14]⟩,⟨22937600,[T 0 3],[F 0 11,F 11 16,T 16 17]⟩,⟨26214400,[T 0 5],[F 0 14,F 14 18,T 18 19]⟩,⟨29491200,[T 0 7],[F 0 16,F 16 20,F 20 21]⟩,⟨32768000,[T 0 9],[F 0 18,F 18 22]⟩,⟨36044800,[T 0 11],[F 0 19,F 19 23,F 23 24]⟩,⟨39321600,[T 0 12],[F 0 21,T 21 24,F 24 25]⟩]
def p109 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[F 3 4,F 4 6,F 6 8,F 8 10,F 10 11]⟩,⟨19660800,[T 0 1],[F 0 8,F 8 13,T 13 14,F 14 15]⟩,⟨22937600,[T 0 4],[F 0 12,F 12 16,T 16 17]⟩,⟨26214400,[T 0 6],[F 0 14,F 14 18,T 18 19]⟩,⟨29491200,[T 0 8],[F 0 16,F 16 20,F 20 21]⟩,⟨32768000,[T 0 9,T 9 10],[F 0 18,F 18 22]⟩,⟨36044800,[T 0 11],[F 0 19,F 19 23]⟩,⟨39321600,[T 0 13],[F 0 21,F 21 24]⟩]
def p110 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[F 1 3,F 3 7,F 7 10,T 10 11,F 11 12]⟩,⟨19660800,[T 0 2],[F 0 9,F 9 14,F 14 15]⟩,⟨22937600,[T 0 4],[F 0 12,F 12 16,T 16 17]⟩,⟨26214400,[T 0 6],[F 0 15,T 15 18,F 18 19]⟩,⟨29491200,[T 0 8],[F 0 17,F 17 20]⟩,⟨32768000,[T 0 10],[F 0 18,T 18 21,F 21 22]⟩,⟨36044800,[T 0 11,T 11 12],[F 0 20,F 20 23]⟩,⟨39321600,[T 0 13],[F 0 21,F 21 24]⟩]
def p111 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[F 0 4,F 4 9,F 9 11,F 11 12]⟩,⟨19660800,[T 0 3],[F 0 10,F 10 14,T 14 15]⟩,⟨22937600,[T 0 5],[F 0 13,T 13 16,T 16 17]⟩,⟨26214400,[T 0 7],[F 0 15,T 15 18,F 18 19]⟩,⟨29491200,[T 0 9],[F 0 17,F 17 20]⟩,⟨32768000,[T 0 10],[F 0 18,F 18 21]⟩,⟨36044800,[T 0 12],[F 0 20,T 20 22]⟩,⟨39321600,[T 0 13],[F 0 21,T 21 23]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowsG6 : ∀ j : Fin 16, GoodRow grid table 15 11 (96 + j.val)
  | ⟨0, _⟩ => checked_row grid table 15 11 96 ⟨1310720000,⟨926740000,992540000⟩,⟨856060000,926860000⟩,⟨-173963700,-140624300⟩,⟨122155300,158060700⟩,⟨-103661100,-67762600⟩,⟨0,0⟩⟩ rfl p96 (by decide +kernel)
  | ⟨1, _⟩ => checked_row grid table 15 11 97 ⟨1310720000,⟨992420000,1052840000⟩,⟨780720000,856180000⟩,⟨-172165500,-137793000⟩,⟨119949600,156060000⟩,⟨-107149500,-71047000⟩,⟨0,0⟩⟩ rfl p97 (by decide +kernel)
  | ⟨2, _⟩ => checked_row grid table 15 11 98 ⟨1310720000,⟨1052720000,1107420000⟩,⟨701160000,780840000⟩,⟨-169951500,-134630500⟩,⟨117674900,153967500⟩,⟨-110573100,-74287700⟩,⟨0,0⟩⟩ rfl p98 (by decide +kernel)
  | ⟨3, _⟩ => checked_row grid table 15 11 99 ⟨1310720000,⟨1107300000,1156000000⟩,⟨617800000,701280000⟩,⟨-167329800,-131143700⟩,⟨115328900,151780500⟩,⟨-113931900,-77484700⟩,⟨0,0⟩⟩ rfl p99 (by decide +kernel)
  | ⟨4, _⟩ => checked_row grid table 15 11 100 ⟨1310720000,⟨1155880000,1198320000⟩,⟨531080000,617920000⟩,⟨-164303100,-127339500⟩,⟨112911600,149501700⟩,⟨-117220500,-80633400⟩,⟨0,0⟩⟩ rfl p100 (by decide +kernel)
  | ⟨5, _⟩ => checked_row grid table 15 11 101 ⟨1310720000,⟨1198200000,1234160000⟩,⟨441500000,531200000⟩,⟨-160882200,-123229400⟩,⟨110427600,147133800⟩,⟨-120436200,-83733800⟩,⟨0,0⟩⟩ rfl p101 (by decide +kernel)
  | ⟨6, _⟩ => checked_row grid table 15 11 102 ⟨1310720000,⟨1234040000,1263300000⟩,⟨349520000,441620000⟩,⟨-157072500,-118822600⟩,⟨107876900,144676800⟩,⟨-123581700,-86785900⟩,⟨0,0⟩⟩ rfl p102 (by decide +kernel)
  | ⟨7, _⟩ => checked_row grid table 15 11 103 ⟨1310720000,⟨1263180000,1285580000⟩,⟨255640000,349640000⟩,⟨-152884800,-114128300⟩,⟨105259500,142133400⟩,⟨-126654300,-89782800⟩,⟨0,0⟩⟩ rfl p103 (by decide +kernel)
  | ⟨8, _⟩ => checked_row grid table 15 11 104 ⟨1310720000,⟨1285460000,1300920000⟩,⟨160380000,255760000⟩,⟨-148327200,-109160300⟩,⟨102580000,139503600⟩,⟨-129648600,-92726800⟩,⟨0,0⟩⟩ rfl p104 (by decide +kernel)
  | ⟨9, _⟩ => checked_row grid table 15 11 105 ⟨1310720000,⟨1300800000,1309200000⟩,⟨64240000,160500000⟩,⟨-143415900,-103927800⟩,⟨99840700,136790100⟩,⟨-132564600,-95615600⟩,⟨0,0⟩⟩ rfl p105 (by decide +kernel)
  | ⟨10, _⟩ => checked_row grid table 15 11 106 ⟨1310720000,⟨1309080000,1310720000⟩,⟨-32220000,64360000⟩,⟨-138156300,-98446900⟩,⟨97039300,133992900⟩,⟨-135402300,-98446900⟩,⟨0,0⟩⟩ rfl p106 (by decide +kernel)
  | ⟨11, _⟩ => checked_row grid table 15 11 107 ⟨1310720000,⟨1304340000,1310380000⟩,⟨-128520000,-32100000⟩,⟨-132564600,-92726800⟩,⟨94178100,131114700⟩,⟨-138156300,-101218400⟩,⟨0,0⟩⟩ rfl p107 (by decide +kernel)
  | ⟨12, _⟩ => checked_row grid table 15 11 108 ⟨1310720000,⟨1291360000,1304460000⟩,⟨-224140000,-128400000⟩,⟨-126654300,-86785900⟩,⟨91261700,128160900⟩,⟨-140826600,-103927800⟩,⟨0,0⟩⟩ rfl p108 (by decide +kernel)
  | ⟨13, _⟩ => checked_row grid table 15 11 109 ⟨1310720000,⟨1271360000,1291480000⟩,⟨-318520000,-224020000⟩,⟨-120436200,-80633400⟩,⟨88290100,125126100⟩,⟨-143415900,-106575100⟩,⟨0,0⟩⟩ rfl p109 (by decide +kernel)
  | ⟨14, _⟩ => checked_row grid table 15 11 110 ⟨1310720000,⟨1244500000,1271480000⟩,⟨-411200000,-318400000⟩,⟨-113931900,-74287700⟩,⟨85265600,122018400⟩,⟨-145916100,-109160300⟩,⟨0,0⟩⟩ rfl p110 (by decide +kernel)
  | ⟨15, _⟩ => checked_row grid table 15 11 111 ⟨1310720000,⟨1210880000,1244620000⟩,⟨-501640000,-411080000⟩,⟨-107149500,-67762600⟩,⟨82190500,118837800⟩,⟨-148327200,-111676500⟩,⟨0,0⟩⟩ rfl p111 (by decide +kernel)
  | ⟨_ + 16, h⟩ => absurd h (by omega)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
theorem boundsG6 : ∀ j : Fin 16, ∀ k : Fin 64, mass k (96 + j.val) ≤ table.lower (96 + j.val) (projectionRange grid (96 + j.val) (k.val*4) 4) (2*grid.cap) table.bins := by decide +kernel

def p112 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[F 4 5,F 5 6,F 6 7,F 7 8]⟩,⟨16384000,[T 0 1],[F 0 7,F 7 11,T 11 12,F 12 13]⟩,⟨19660800,[T 0 3],[F 0 11,T 11 14,T 14 15]⟩,⟨22937600,[T 0 5],[F 0 13,T 13 16,F 16 17]⟩,⟨26214400,[T 0 7],[F 0 15,F 15 18]⟩,⟨29491200,[T 0 9],[F 0 17,T 17 19,F 19 20]⟩,⟨32768000,[T 0 11],[F 0 18,F 18 21]⟩,⟨36044800,[T 0 12],[F 0 20,F 20 22]⟩,⟨39321600,[T 0 13,T 13 14],[F 0 21,F 21 23]⟩]
def p113 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[F 2 4,F 4 7,F 7 9,F 9 10]⟩,⟨16384000,[⟨⟨0,2⟩,false,13107200⟩],[F 0 8,F 8 12,F 12 13]⟩,⟨19660800,[T 0 4],[F 0 11,F 11 15]⟩,⟨22937600,[T 0 6],[F 0 14,T 14 16,F 16 17]⟩,⟨26214400,[T 0 8],[F 0 15,F 15 18]⟩,⟨29491200,[T 0 9,T 9 10],[F 0 17,T 17 19]⟩,⟨32768000,[T 0 11],[T 0 18,T 18 20]⟩,⟨36044800,[T 0 12,T 12 13],[T 0 19,T 19 21]⟩,⟨39321600,[T 0 13,T 13 14],[F 0 21,T 21 22]⟩]
def p114 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[F 0 3,F 3 7,F 7 9,F 9 10]⟩,⟨16384000,[T 0 2],[F 0 9,F 9 12,F 12 13]⟩,⟨19660800,[T 0 4],[F 0 12,F 12 15]⟩,⟨22937600,[T 0 6],[F 0 14,T 14 16]⟩,⟨26214400,[T 0 8],[T 0 15,T 15 17,F 17 18]⟩,⟨29491200,[T 0 10],[F 0 17,F 17 19]⟩,⟨32768000,[T 0 11],[F 0 18,F 18 20]⟩,⟨36044800,[T 0 12,T 12 13],[T 0 19,T 19 20,F 20 21]⟩,⟨39321600,[T 0 13,T 13 14],[T 0 20,T 20 21]⟩]
def p115 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[⟨⟨0,1⟩,false,9830400⟩],[F 0 6,F 6 10,F 10 11]⟩,⟨16384000,[T 0 3],[F 0 10,F 10 13]⟩,⟨19660800,[T 0 5],[F 0 12,T 12 14,F 14 15]⟩,⟨22937600,[T 0 7],[F 0 14,F 14 16]⟩,⟨26214400,[T 0 8],[T 0 15,F 15 17]⟩,⟨29491200,[T 0 10],[F 0 17,T 17 18]⟩,⟨32768000,[T 0 11,T 11 12],[F 0 18,T 18 19]⟩,⟨36044800,[T 0 12,T 12 13],[T 0 19,F 19 20]⟩,⟨39321600,[T 0 13,T 13 14],[T 0 20,F 20 21]⟩]
def p116 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[F 2 3,F 3 5,F 5 7,F 7 8]⟩,⟨13107200,[T 0 1],[F 0 7,F 7 10,F 10 11]⟩,⟨16384000,[T 0 3],[F 0 10,F 10 13]⟩,⟨19660800,[T 0 5],[F 0 12,F 12 14]⟩,⟨22937600,[T 0 7],[F 0 14,T 14 15,F 15 16]⟩,⟨26214400,[T 0 8,T 8 9],[T 0 15,T 15 16,F 16 17]⟩,⟨29491200,[T 0 10],[T 0 16,T 16 17]⟩,⟨32768000,[T 0 11,T 11 12],[F 0 18]⟩,⟨36044800,[T 0 12,T 12 13],[F 0 19]⟩,⟨39321600,[T 0 13,T 13 14],[F 0 20]⟩]
def p117 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[F 0 1,F 1 5,F 5 8]⟩,⟨13107200,[T 0 2],[F 0 8,F 8 11]⟩,⟨16384000,[T 0 4],[F 0 11,T 11 12,F 12 13]⟩,⟨19660800,[T 0 5,T 5 6],[F 0 12,F 12 14]⟩,⟨22937600,[T 0 7],[F 0 14,F 14 15]⟩,⟨26214400,[T 0 8,T 8 9],[F 0 15,F 15 16]⟩,⟨29491200,[T 0 10],[T 0 16,F 16 17]⟩,⟨32768000,[T 0 11,T 11 12],[T 0 17]⟩,⟨36044800,[T 0 12,T 12 13],[T 0 18]⟩,⟨39321600,[T 0 13,T 13 14],[T 0 19]⟩]
def p118 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[F 0 5,F 5 8,F 8 9]⟩,⟨13107200,[T 0 2],[F 0 9,F 9 11]⟩,⟨16384000,[T 0 4],[F 0 11,T 11 12]⟩,⟨19660800,[T 0 6],[F 0 12,T 12 13]⟩,⟨22937600,[T 0 7],[T 0 13,T 13 14]⟩,⟨26214400,[T 0 8,T 8 9],[F 0 15]⟩,⟨29491200,[T 0 10],[F 0 16]⟩,⟨32768000,[T 0 11,T 11 12],[F 0 17]⟩,⟨36044800,[T 0 12,T 12 13],[F 0 18]⟩,⟨39321600,[T 0 13,T 13 14],[T 0 18]⟩]
def p119 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[F 3 4,F 4 5,F 5 6]⟩,⟨9830400,[T 0 1],[F 0 7,F 7 9]⟩,⟨13107200,[T 0 2],[F 0 9,T 9 10]⟩,⟨16384000,[T 0 4],[T 0 10,F 10 12]⟩,⟨19660800,[T 0 6],[F 0 12,F 12 13]⟩,⟨22937600,[T 0 7],[T 0 13,F 13 14]⟩,⟨26214400,[T 0 8,T 8 9],[T 0 14]⟩,⟨29491200,[T 0 9,T 9 10],[T 0 15]⟩,⟨32768000,[T 0 10,T 10 11],[T 0 16]⟩,⟨36044800,[T 0 11,T 11 12,T 12 13],[F 0 17]⟩,⟨39321600,[T 0 12,T 12 13,T 13 14],[F 0 18]⟩]
def p120 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[F 1 5,F 5 6,F 6 7]⟩,⟨9830400,[T 0 1],[F 0 7,F 7 9]⟩,⟨13107200,[T 0 3],[F 0 9,F 9 10]⟩,⟨16384000,[T 0 4],[T 0 10,T 10 11]⟩,⟨19660800,[T 0 6],[T 0 11,F 11 12]⟩,⟨22937600,[T 0 7],[F 0 13]⟩,⟨26214400,[T 0 8,T 8 9],[F 0 14]⟩,⟨29491200,[T 0 9,T 9 10],[T 0 14]⟩,⟨32768000,[T 0 10,T 10 11],[T 0 15]⟩,⟨36044800,[T 0 11,T 11 12],[T 0 16]⟩,⟨39321600,[T 0 11,T 11 13],[F 0 17]⟩]
def p121 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[F 0 5,F 5 7]⟩,⟨9830400,[T 0 1],[F 0 7,T 7 8]⟩,⟨13107200,[T 0 3],[F 0 9]⟩,⟨16384000,[T 0 4],[F 0 10]⟩,⟨19660800,[T 0 5,T 5 6],[T 0 11]⟩,⟨22937600,[T 0 6,T 6 7],[T 0 12]⟩,⟨26214400,[T 0 7,T 7 8],[F 0 13]⟩,⟨29491200,[T 0 8,T 8 9],[F 0 14]⟩,⟨32768000,[T 0 9,T 9 10],[T 0 14]⟩,⟨36044800,[T 0 10,T 10 11],[T 0 15]⟩,⟨39321600,[T 0 11,T 11 12,T 12 13],[F 0 16]⟩]
def p122 : Array SexticBands.Piece := #[⟨3276800,[],[F 3 4]⟩,⟨6553600,[],[F 0 6,F 6 7]⟩,⟨9830400,[T 0 2],[F 0 7,F 7 8]⟩,⟨13107200,[T 0 3],[T 0 8,F 8 9]⟩,⟨16384000,[T 0 4],[T 0 9]⟩,⟨19660800,[T 0 5],[T 0 10]⟩,⟨22937600,[T 0 6],[T 0 11]⟩,⟨26214400,[T 0 7,T 7 8],[F 0 12]⟩,⟨29491200,[T 0 8,T 8 9],[F 0 13]⟩,⟨32768000,[T 0 8,T 8 9,T 9 10],[T 0 13]⟩,⟨36044800,[T 0 9,T 9 10,T 10 11],[F 0 14]⟩,⟨39321600,[T 0 10,T 10 11],[F 0 15]⟩]
def p123 : Array SexticBands.Piece := #[⟨3276800,[],[F 2 4]⟩,⟨6553600,[],[F 0 5,T 5 6]⟩,⟨9830400,[T 0 2],[T 0 6,T 6 7]⟩,⟨13107200,[T 0 3],[T 0 7,F 7 8]⟩,⟨16384000,[T 0 4],[T 0 8]⟩,⟨19660800,[T 0 4,T 4 5],[T 0 9]⟩,⟨22937600,[T 0 5,T 5 6],[T 0 10]⟩,⟨26214400,[T 0 6,T 6 7],[F 0 11]⟩,⟨29491200,[T 0 7,T 7 8],[T 0 11]⟩,⟨32768000,[T 0 7,T 7 8],[F 0 12]⟩,⟨36044800,[T 0 8,T 8 9],[T 0 12]⟩,⟨39321600,[T 0 8,T 8 9,T 9 10],[F 0 13]⟩]
def p124 : Array SexticBands.Piece := #[⟨3276800,[],[T 1 2,T 2 3,T 3 4]⟩,⟨6553600,[],[T 0 4,T 4 5]⟩,⟨9830400,[T 0 1],[T 0 6]⟩,⟨13107200,[T 0 2],[T 0 7]⟩,⟨16384000,[T 0 3],[T 0 7]⟩,⟨19660800,[T 0 4],[T 0 8]⟩,⟨22937600,[T 0 4,T 4 5],[T 0 8]⟩,⟨26214400,[T 0 5],[T 0 9]⟩,⟨29491200,[T 0 5,T 5 6],[T 0 9]⟩,⟨32768000,[T 0 6,T 6 7],[T 0 10]⟩,⟨36044800,[T 0 6,T 6 7,T 7 8],[F 0 11]⟩,⟨39321600,[T 0 7,T 7 8],[T 0 11]⟩]
def p125 : Array SexticBands.Piece := #[⟨3276800,[T 0 1],[T 0 1,T 1 2,T 2 3]⟩,⟨6553600,[T 0 1],[T 0 4]⟩,⟨9830400,[T 0 1],[T 0 5]⟩,⟨13107200,[T 0 1],[T 0 5]⟩,⟨16384000,[T 0 2],[T 0 6]⟩,⟨19660800,[T 0 2],[T 0 6]⟩,⟨22937600,[T 0 3],[T 0 7]⟩,⟨26214400,[T 0 3,T 3 4],[T 0 7]⟩,⟨29491200,[T 0 4],[T 0 7]⟩,⟨32768000,[T 0 4,T 4 5],[T 0 8]⟩,⟨36044800,[T 0 4,T 4 5],[T 0 8]⟩,⟨39321600,[T 0 5],[F 0 9]⟩]
def p126 : Array SexticBands.Piece := #[⟨3276800,[T 0 1],[T 0 1,T 1 2]⟩,⟨6553600,[T 0 1],[T 0 3]⟩,⟨9830400,[T 0 1],[T 0 3]⟩,⟨13107200,[T 0 1],[T 0 4]⟩,⟨16384000,[T 0 1],[T 0 4]⟩,⟨19660800,[T 0 1],[T 0 4]⟩,⟨22937600,[T 0 1],[T 0 4]⟩,⟨26214400,[T 0 1],[T 0 5]⟩,⟨29491200,[T 0 1],[T 0 5]⟩,⟨32768000,[T 0 2],[T 0 5]⟩,⟨36044800,[T 0 2],[T 0 5]⟩,⟨39321600,[T 0 2],[T 0 5]⟩]
def p127 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[],[]⟩,⟨32768000,[],[]⟩,⟨36044800,[],[]⟩,⟨39321600,[],[]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowsG7 : ∀ j : Fin 16, GoodRow grid table 15 11 (112 + j.val)
  | ⟨0, _⟩ => checked_row grid table 15 11 112 ⟨1310720000,⟨1170700000,1211000000⟩,⟨-589360000,-501520000⟩,⟨-100110600,-61074200⟩,⟨79064800,115584300⟩,⟨-150651900,-114128300⟩,⟨0,0⟩⟩ rfl p112 (by decide +kernel)
  | ⟨1, _⟩ => checked_row grid table 15 11 113 ⟨1310720000,⟨1124180000,1170820000⟩,⟨-673900000,-589240000⟩,⟨-92831400,-54240900⟩,⟨75890800,112260600⟩,⟨-152884800,-116511100⟩,⟨0,0⟩⟩ rfl p113 (by decide +kernel)
  | ⟨2, _⟩ => checked_row grid table 15 11 114 ⟨1310720000,⟨1071560000,1124300000⟩,⟨-754780000,-673780000⟩,⟨-85328100,-47274200⟩,⟨72673100,108869400⟩,⟨-155025900,-118822600⟩,⟨0,0⟩⟩ rfl p114 (by decide +kernel)
  | ⟨3, _⟩ => checked_row grid table 15 11 115 ⟨1310720000,⟨1013140000,1071680000⟩,⟨-831560000,-754660000⟩,⟨-77619600,-40194800⟩,⟨69409400,105413400⟩,⟨-157072500,-121062800⟩,⟨0,0⟩⟩ rfl p115 (by decide +kernel)
  | ⟨4, _⟩ => checked_row grid table 15 11 116 ⟨1310720000,⟨949220000,1013260000⟩,⟨-903840000,-831440000⟩,⟨-69722100,-33018800⟩,⟨66106600,101895300⟩,⟨-159024600,-123229400⟩,⟨0,0⟩⟩ rfl p116 (by decide +kernel)
  | ⟨5, _⟩ => checked_row grid table 15 11 117 ⟨1310720000,⟨880160000,949340000⟩,⟨-971220000,-903720000⟩,⟨-61657200,-25762300⟩,⟨62762400,98312400⟩,⟨-160882200,-125322400⟩,⟨0,0⟩⟩ rfl p117 (by decide +kernel)
  | ⟨6, _⟩ => checked_row grid table 15 11 118 ⟨1310720000,⟨806320000,880280000⟩,⟨-1033360000,-971100000⟩,⟨-53446500,-18443700⟩,⟨59379100,94672800⟩,⟨-162642600,-127339500⟩,⟨0,0⟩⟩ rfl p118 (by decide +kernel)
  | ⟨7, _⟩ => checked_row grid table 15 11 119 ⟨1310720000,⟨728120000,806440000⟩,⟨-1089880000,-1033240000⟩,⟨-45103500,-11081400⟩,⟨55961300,90976500⟩,⟨-164303100,-129280700⟩,⟨0,0⟩⟩ rfl p119 (by decide +kernel)
  | ⟨8, _⟩ => checked_row grid table 15 11 120 ⟨1310720000,⟨645980000,728240000⟩,⟨-1140500000,-1089760000⟩,⟨-36655200,-3691500⟩,⟨52509000,87223500⟩,⟨-165866400,-131143700⟩,⟨0,0⟩⟩ rfl p120 (by decide +kernel)
  | ⟨9, _⟩ => checked_row grid table 15 11 121 ⟨1310720000,⟨560340000,646100000⟩,⟨-1184920000,-1140380000⟩,⟨-28115100,4349700⟩,⟨49026800,83419200⟩,⟨-167329800,-132926200⟩,⟨0,0⟩⟩ rfl p121 (by decide +kernel)
  | ⟨10, _⟩ => checked_row grid table 15 11 122 ⟨1310720000,⟨471660000,560460000⟩,⟨-1222940000,-1184800000⟩,⟨-19510200,13024800⟩,⟨45514700,79563600⟩,⟨-168690600,-134630500⟩,⟨0,0⟩⟩ rfl p122 (by decide +kernel)
  | ⟨11, _⟩ => checked_row grid table 15 11 123 ⟨1310720000,⟨380420000,471780000⟩,⟨-1254340000,-1222820000⟩,⟨-10856700,21667500⟩,⟨41975000,75662100⟩,⟨-169951500,-136252000⟩,⟨0,0⟩⟩ rfl p123 (by decide +kernel)
  | ⟨12, _⟩ => checked_row grid table 15 11 124 ⟨1310720000,⟨287120000,380540000⟩,⟨-1278920000,-1254220000⟩,⟨-2178900,30258900⟩,⟨38407700,71712000⟩,⟨-171109800,-137793000⟩,⟨0,0⟩⟩ rfl p124 (by decide +kernel)
  | ⟨13, _⟩ => checked_row grid table 15 11 125 ⟨1310720000,⟨192260000,287240000⟩,⟨-1296580000,-1278800000⟩,⟨5540700,38777400⟩,⟨34819700,67721400⟩,⟨-172165500,-139251200⟩,⟨0,0⟩⟩ rfl p125 (by decide +kernel)
  | ⟨14, _⟩ => checked_row grid table 15 11 126 ⟨1310720000,⟨96360000,192380000⟩,⟨-1307220000,-1296460000⟩,⟨12923700,47201400⟩,⟨31211000,63690300⟩,⟨-173118600,-140624300⟩,⟨0,0⟩⟩ rfl p126 (by decide +kernel)
  | ⟨15, _⟩ => checked_row grid table 15 11 127 ⟨1310720000,⟨-60000,96480000⟩,⟨-1310720000,-1307100000⟩,⟨20276800,55512000⟩,⟨27581600,59618700⟩,⟨-173963700,-141914600⟩,⟨0,0⟩⟩ rfl p127 (by decide +kernel)
  | ⟨_ + 16, h⟩ => absurd h (by omega)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
theorem boundsG7 : ∀ j : Fin 16, ∀ k : Fin 64, mass k (112 + j.val) ≤ table.lower (112 + j.val) (projectionRange grid (112 + j.val) (k.val*4) 4) (2*grid.cap) table.bins := by decide +kernel

def p128 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[],[]⟩,⟨32768000,[],[]⟩,⟨36044800,[],[]⟩,⟨39321600,[],[]⟩]
def p129 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[],[]⟩,⟨32768000,[],[]⟩,⟨36044800,[],[]⟩,⟨39321600,[],[F 0 1,F 1 2]⟩]
def p130 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[],[F 0 2,F 2 3]⟩,⟨32768000,[⟨⟨0,1⟩,false,29491200⟩],[F 0 3,F 3 4,F 4 5]⟩,⟨36044800,[⟨⟨0,1⟩,false,32768000⟩],[F 0 4,F 4 5,F 5 6,F 6 7,F 7 8]⟩,⟨39321600,[⟨⟨0,2⟩,false,36044800⟩],[F 0 5,F 5 7,F 7 8,F 8 9,F 9 10,F 10 11]⟩]
def p131 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[F 0 2,F 2 3]⟩,⟨29491200,[⟨⟨0,1⟩,false,26214400⟩],[F 0 4,F 4 5]⟩,⟨32768000,[⟨⟨0,2⟩,false,29491200⟩],[F 0 5,F 5 6,F 6 7]⟩,⟨36044800,[⟨⟨0,3⟩,false,32768000⟩],[F 0 6,F 6 8,F 8 9,F 9 10]⟩,⟨39321600,[⟨⟨0,3⟩,false,36044800⟩],[F 0 7,F 7 9,F 9 10,F 10 11,F 11 12]⟩]
def p132 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[⟨⟨0,1⟩,false,22937600⟩],[F 0 3,F 3 4]⟩,⟨29491200,[⟨⟨0,2⟩,false,26214400⟩],[F 0 5,F 5 6]⟩,⟨32768000,[⟨⟨0,3⟩,false,29491200⟩],[F 0 6,F 6 8,F 8 9]⟩,⟨36044800,[⟨⟨0,4⟩,false,32768000⟩],[F 0 7,F 7 9,F 9 10,F 10 11]⟩,⟨39321600,[⟨⟨0,5⟩,false,36044800⟩],[F 0 8,F 8 10,F 10 11,F 11 12,F 12 13]⟩]
def p133 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[⟨⟨0,2⟩,false,22937600⟩],[F 0 4]⟩,⟨29491200,[⟨⟨0,3⟩,false,26214400⟩],[F 0 6,F 6 7]⟩,⟨32768000,[⟨⟨0,4⟩,false,29491200⟩],[F 0 7,F 7 8,F 8 9]⟩,⟨36044800,[⟨⟨0,5⟩,false,32768000⟩],[F 0 8,F 8 10,F 10 11,F 11 12]⟩,⟨39321600,[⟨⟨0,6⟩,false,36044800⟩],[F 0 9,F 9 11,F 11 12,F 12 13,F 13 14]⟩]
def p134 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[⟨⟨0,2⟩,false,22937600⟩],[F 0 4,F 4 5]⟩,⟨29491200,[⟨⟨0,4⟩,false,26214400⟩],[F 0 6,F 6 7]⟩,⟨32768000,[⟨⟨0,5⟩,false,29491200⟩],[F 0 8,F 8 9,F 9 10]⟩,⟨36044800,[⟨⟨0,6⟩,false,32768000⟩],[F 0 9,F 9 11,F 11 12]⟩,⟨39321600,[⟨⟨0,7⟩,false,36044800⟩],[F 0 10,F 10 12,F 12 13,F 13 14]⟩]
def p135 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[⟨⟨0,3⟩,false,22937600⟩],[F 0 5]⟩,⟨29491200,[⟨⟨0,5⟩,false,26214400⟩],[F 0 7,F 7 8]⟩,⟨32768000,[⟨⟨0,6⟩,false,29491200⟩],[F 0 9,F 9 10]⟩,⟨36044800,[⟨⟨0,7⟩,false,32768000⟩],[F 0 10,F 10 11,F 11 12]⟩,⟨39321600,[⟨⟨0,8⟩,false,36044800⟩],[F 0 11,F 11 13,F 13 14]⟩]
def p136 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[⟨⟨0,3⟩,false,22937600⟩],[F 0 5]⟩,⟨29491200,[⟨⟨0,5⟩,false,26214400⟩],[F 0 7]⟩,⟨32768000,[⟨⟨0,7⟩,false,29491200⟩],[F 0 9,F 9 10]⟩,⟨36044800,[⟨⟨0,8⟩,false,32768000⟩],[F 0 11,F 11 12]⟩,⟨39321600,[⟨⟨0,9⟩,false,36044800⟩],[F 0 12,F 12 13,F 13 14]⟩]
def p137 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[⟨⟨0,3⟩,false,22937600⟩],[F 0 5]⟩,⟨29491200,[⟨⟨0,6⟩,false,26214400⟩],[F 0 8]⟩,⟨32768000,[⟨⟨0,7⟩,false,29491200⟩],[F 0 9,F 9 10]⟩,⟨36044800,[⟨⟨0,9⟩,false,32768000⟩],[F 0 11,F 11 12]⟩,⟨39321600,[⟨⟨0,10⟩,false,36044800⟩],[F 0 12,F 12 13,F 13 14]⟩]
def p138 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[⟨⟨0,3⟩,false,22937600⟩],[F 0 5]⟩,⟨29491200,[⟨⟨0,6⟩,false,26214400⟩],[F 0 8]⟩,⟨32768000,[⟨⟨0,8⟩,false,29491200⟩],[F 0 10]⟩,⟨36044800,[T 0 9],[F 0 12]⟩,⟨39321600,[⟨⟨0,11⟩,false,36044800⟩],[F 0 13,F 13 14]⟩]
def p139 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[⟨⟨0,3⟩,false,22937600⟩],[F 0 4]⟩,⟨29491200,[⟨⟨0,6⟩,false,26214400⟩,⟨⟨6,7⟩,false,26214400⟩],[F 0 8]⟩,⟨32768000,[⟨⟨0,9⟩,false,29491200⟩],[F 0 10]⟩,⟨36044800,[⟨⟨0,10⟩,false,32768000⟩],[F 0 12]⟩,⟨39321600,[T 0 11],[F 0 13,F 13 14]⟩]
def p140 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[⟨⟨0,2⟩,false,22937600⟩],[F 0 4]⟩,⟨29491200,[⟨⟨0,6⟩,false,26214400⟩],[F 0 8]⟩,⟨32768000,[⟨⟨0,8⟩,false,29491200⟩,⟨⟨8,9⟩,false,29491200⟩],[F 0 10]⟩,⟨36044800,[T 0 10,⟨⟨10,11⟩,false,32768000⟩],[F 0 12]⟩,⟨39321600,[⟨⟨0,12⟩,false,36044800⟩],[F 0 14]⟩]
def p141 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[⟨⟨0,2⟩,false,22937600⟩],[F 0 3]⟩,⟨29491200,[⟨⟨0,6⟩,false,26214400⟩],[F 0 8]⟩,⟨32768000,[⟨⟨0,8⟩,false,29491200⟩,⟨⟨8,9⟩,false,29491200⟩],[F 0 10]⟩,⟨36044800,[T 0 10,⟨⟨10,11⟩,false,32768000⟩],[F 0 12]⟩,⟨39321600,[⟨⟨0,12⟩,false,36044800⟩,⟨⟨12,13⟩,false,36044800⟩],[F 0 14]⟩]
def p142 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[⟨⟨0,1⟩,false,22937600⟩],[F 0 3]⟩,⟨29491200,[⟨⟨0,5⟩,false,26214400⟩],[F 0 7]⟩,⟨32768000,[⟨⟨0,8⟩,false,29491200⟩],[F 0 10]⟩,⟨36044800,[T 0 10,⟨⟨10,11⟩,false,32768000⟩],[T 0 12]⟩,⟨39321600,[⟨⟨0,12⟩,false,36044800⟩,⟨⟨12,13⟩,false,36044800⟩],[F 0 14]⟩]
def p143 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[F 0 1,F 1 2]⟩,⟨29491200,[⟨⟨0,5⟩,false,26214400⟩],[F 0 7]⟩,⟨32768000,[⟨⟨0,8⟩,false,29491200⟩],[F 0 10]⟩,⟨36044800,[⟨⟨0,10⟩,false,32768000⟩],[T 0 12]⟩,⟨39321600,[⟨⟨0,12⟩,false,36044800⟩],[T 0 14]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowsG8 : ∀ j : Fin 16, GoodRow grid table 15 11 (128 + j.val)
  | ⟨0, _⟩ => checked_row grid table 15 11 128 ⟨1310720000,⟨-96480000,60000⟩,⟨-1310720000,-1307100000⟩,⟨27581600,63690300⟩,⟨23936100,55512000⟩,⟨-174706200,-143117500⟩,⟨0,0⟩⟩ rfl p128 (by decide +kernel)
  | ⟨1, _⟩ => checked_row grid table 15 11 129 ⟨1310720000,⟨-192380000,-96360000⟩,⟨-1307220000,-1296460000⟩,⟨34819700,71712000⟩,⟨20276800,51372900⟩,⟨-175343400,-144235300⟩,⟨0,0⟩⟩ rfl p129 (by decide +kernel)
  | ⟨2, _⟩ => checked_row grid table 15 11 130 ⟨1310720000,⟨-287240000,-192260000⟩,⟨-1296580000,-1278800000⟩,⟨41975000,79563600⟩,⟨16606000,47201400⟩,⟨-175875300,-145265700⟩,⟨0,0⟩⟩ rfl p130 (by decide +kernel)
  | ⟨3, _⟩ => checked_row grid table 15 11 131 ⟨1310720000,⟨-380540000,-287120000⟩,⟨-1278920000,-1254220000⟩,⟨49026800,87223500⟩,⟨12923700,43000200⟩,⟨-176301900,-146206400⟩,⟨0,0⟩⟩ rfl p131 (by decide +kernel)
  | ⟨4, _⟩ => checked_row grid table 15 11 132 ⟨1310720000,⟨-471780000,-380420000⟩,⟨-1254340000,-1222820000⟩,⟨55961300,94672800⟩,⟨9234500,38777400⟩,⟨-176620500,-147062000⟩,⟨0,0⟩⟩ rfl p132 (by decide +kernel)
  | ⟨5, _⟩ => checked_row grid table 15 11 133 ⟨1310720000,⟨-560460000,-471660000⟩,⟨-1222940000,-1184800000⟩,⟨62762400,101895300⟩,⟨5540700,34527600⟩,⟨-176833800,-147827900⟩,⟨0,0⟩⟩ rfl p133 (by decide +kernel)
  | ⟨6, _⟩ => checked_row grid table 15 11 134 ⟨1310720000,⟨-646100000,-560340000⟩,⟨-1184920000,-1140380000⟩,⟨69409400,108869400⟩,⟨1842300,30258900⟩,⟨-176941800,-148506400⟩,⟨0,0⟩⟩ rfl p134 (by decide +kernel)
  | ⟨7, _⟩ => checked_row grid table 15 11 135 ⟨1310720000,⟨-728240000,-645980000⟩,⟨-1140500000,-1089760000⟩,⟨75890800,115584300⟩,⟨-2178900,25971300⟩,⟨-176947200,-149092900⟩,⟨0,0⟩⟩ rfl p135 (by decide +kernel)
  | ⟨8, _⟩ => checked_row grid table 15 11 136 ⟨1310720000,⟨-806440000,-728120000⟩,⟨-1089880000,-1033240000⟩,⟨82190500,122018400⟩,⟨-6520500,21667500⟩,⟨-176947200,-149592000⟩,⟨0,0⟩⟩ rfl p136 (by decide +kernel)
  | ⟨9, _⟩ => checked_row grid table 15 11 137 ⟨1310720000,⟨-880280000,-806320000⟩,⟨-1033360000,-971100000⟩,⟨88290100,128160900⟩,⟨-10856700,17350200⟩,⟨-176947200,-149999100⟩,⟨0,0⟩⟩ rfl p137 (by decide +kernel)
  | ⟨10, _⟩ => checked_row grid table 15 11 138 ⟨1310720000,⟨-949340000,-880160000⟩,⟨-971220000,-903720000⟩,⟨94178100,133992900⟩,⟨-15187500,13024800⟩,⟨-176947200,-150169300⟩,⟨0,0⟩⟩ rfl p138 (by decide +kernel)
  | ⟨11, _⟩ => checked_row grid table 15 11 139 ⟨1310720000,⟨-1013260000,-949220000⟩,⟨-903840000,-831440000⟩,⟨99840700,139503600⟩,⟨-19510200,8688600⟩,⟨-176947200,-149805900⟩,⟨0,0⟩⟩ rfl p139 (by decide +kernel)
  | ⟨12, _⟩ => checked_row grid table 15 11 140 ⟨1310720000,⟨-1071680000,-1013140000⟩,⟨-831560000,-754660000⟩,⟨105259500,144676800⟩,⟨-23819400,4349700⟩,⟨-176947200,-149352800⟩,⟨0,0⟩⟩ rfl p140 (by decide +kernel)
  | ⟨13, _⟩ => checked_row grid table 15 11 141 ⟨1310720000,⟨-1124300000,-1071560000⟩,⟨-754780000,-673780000⟩,⟨110427600,149501700⟩,⟨-28115100,8100⟩,⟨-176947200,-148810000⟩,⟨0,0⟩⟩ rfl p141 (by decide +kernel)
  | ⟨14, _⟩ => checked_row grid table 15 11 142 ⟨1310720000,⟨-1170820000,-1124180000⟩,⟨-673900000,-589240000⟩,⟨115328900,153967500⟩,⟨-32394600,-3691500⟩,⟨-176901300,-148177500⟩,⟨0,0⟩⟩ rfl p142 (by decide +kernel)
  | ⟨15, _⟩ => checked_row grid table 15 11 143 ⟨1310720000,⟨-1211000000,-1170700000⟩,⟨-589360000,-501520000⟩,⟨119949600,158060700⟩,⟨-36655200,-7387600⟩,⟨-176742000,-147457600⟩,⟨0,0⟩⟩ rfl p143 (by decide +kernel)
  | ⟨_ + 16, h⟩ => absurd h (by omega)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
theorem boundsG8 : ∀ j : Fin 16, ∀ k : Fin 64, mass k (128 + j.val) ≤ table.lower (128 + j.val) (projectionRange grid (128 + j.val) (k.val*4) 4) (2*grid.cap) table.bins := by decide +kernel

def p144 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[T 0 4],[F 0 7]⟩,⟨32768000,[T 0 7,⟨⟨7,8⟩,false,29491200⟩],[T 0 10]⟩,⟨36044800,[⟨⟨0,10⟩,false,32768000⟩],[T 0 12]⟩,⟨39321600,[⟨⟨0,12⟩,false,36044800⟩],[T 0 14]⟩]
def p145 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[⟨⟨0,4⟩,false,26214400⟩],[F 0 7,F 7 8]⟩,⟨32768000,[T 0 7],[T 0 10,F 10 11]⟩,⟨36044800,[T 0 9,⟨⟨9,10⟩,false,32768000⟩],[T 0 12,F 12 13]⟩,⟨39321600,[T 0 11,⟨⟨11,12⟩,false,36044800⟩],[T 0 14,F 14 15]⟩]
def p146 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[⟨⟨0,4⟩,false,26214400⟩],[T 0 6,T 6 7,F 7 8]⟩,⟨32768000,[⟨⟨0,7⟩,false,29491200⟩],[T 0 10,F 10 11]⟩,⟨36044800,[T 0 9],[T 0 12,T 12 13]⟩,⟨39321600,[T 0 11],[T 0 14,T 14 15]⟩]
def p147 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[T 0 3],[T 0 6,T 6 7,F 7 8]⟩,⟨32768000,[T 0 6],[F 0 10,T 10 11]⟩,⟨36044800,[T 0 9],[T 0 12,T 12 13]⟩,⟨39321600,[T 0 11],[T 0 14,T 14 15]⟩]
def p148 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[T 0 3],[T 0 6,T 6 7,F 7 8]⟩,⟨32768000,[T 0 6],[F 0 10,T 10 11]⟩,⟨36044800,[T 0 9],[T 0 12,F 12 14]⟩,⟨39321600,[T 0 11],[T 0 14,F 14 16]⟩]
def p149 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[T 0 2],[T 0 5,T 5 7,F 7 8]⟩,⟨32768000,[T 0 6],[T 0 9,T 9 11]⟩,⟨36044800,[T 0 8],[T 0 12,T 12 14]⟩,⟨39321600,[T 0 10],[T 0 14,T 14 16]⟩]
def p150 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[⟨⟨0,2⟩,false,26214400⟩],[F 0 5,F 5 7]⟩,⟨32768000,[T 0 5],[T 0 9,T 9 11]⟩,⟨36044800,[T 0 8],[F 0 12,T 12 14]⟩,⟨39321600,[T 0 10],[T 0 14,T 14 16]⟩]
def p151 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[⟨⟨0,1⟩,false,26214400⟩],[F 0 4,F 4 6,F 6 7]⟩,⟨32768000,[T 0 4],[T 0 8,F 8 11]⟩,⟨36044800,[T 0 7],[T 0 11,F 11 14]⟩,⟨39321600,[T 0 9],[F 0 14,T 14 16]⟩]
def p152 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[],[F 0 3,F 3 5,F 5 6]⟩,⟨32768000,[T 0 4],[F 0 8,T 8 10,T 10 11]⟩,⟨36044800,[T 0 6],[F 0 11,F 11 14]⟩,⟨39321600,[T 0 8],[T 0 13,F 13 16]⟩]
def p153 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[],[F 0 1,F 1 3,F 3 4,F 4 5,F 5 6]⟩,⟨32768000,[T 0 3],[F 0 7,F 7 10,F 10 11]⟩,⟨36044800,[⟨⟨0,6⟩,false,32768000⟩],[F 0 11,T 11 13,F 13 14]⟩,⟨39321600,[T 0 8],[F 0 13,F 13 16,F 16 17]⟩]
def p154 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[],[]⟩,⟨32768000,[⟨⟨0,3⟩,false,29491200⟩],[F 0 7,F 7 10,F 10 11]⟩,⟨36044800,[T 0 5],[F 0 10,F 10 13,F 13 14]⟩,⟨39321600,[T 0 7],[F 0 12,T 12 15,F 15 16,F 16 17]⟩]
def p155 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[],[]⟩,⟨32768000,[⟨⟨0,2⟩,false,29491200⟩],[F 0 6,F 6 9,F 9 10,F 10 11]⟩,⟨36044800,[T 0 4],[F 0 9,F 9 12,F 12 13,F 13 14]⟩,⟨39321600,[T 0 6],[F 0 12,F 12 15,F 15 16]⟩]
def p156 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[],[]⟩,⟨32768000,[⟨⟨0,1⟩,false,29491200⟩],[F 0 5,F 5 8,F 8 9,F 9 10]⟩,⟨36044800,[⟨⟨0,4⟩,false,32768000⟩],[F 0 9,F 9 12,F 12 13,F 13 14]⟩,⟨39321600,[⟨⟨0,6⟩,false,36044800⟩],[F 0 11,F 11 15,F 15 16]⟩]
def p157 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[],[]⟩,⟨32768000,[],[F 0 3,F 3 6,F 6 8,F 8 9]⟩,⟨36044800,[⟨⟨0,3⟩,false,32768000⟩],[F 0 8,F 8 11,F 11 12,F 12 13]⟩,⟨39321600,[⟨⟨0,5⟩,false,36044800⟩],[F 0 10,F 10 14,F 14 15,F 15 16]⟩]
def p158 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[],[]⟩,⟨32768000,[],[F 1 3,F 3 5,F 5 6,F 6 7,F 7 8]⟩,⟨36044800,[⟨⟨0,2⟩,false,32768000⟩],[F 0 6,F 6 10,F 10 12]⟩,⟨39321600,[⟨⟨0,4⟩,false,36044800⟩],[F 0 9,F 9 13,F 13 15]⟩]
def p159 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[],[]⟩,⟨32768000,[],[F 3 4,F 4 5]⟩,⟨36044800,[⟨⟨0,1⟩,false,32768000⟩],[F 0 5,F 5 8,F 8 10,F 10 11,F 11 12]⟩,⟨39321600,[⟨⟨0,3⟩,false,36044800⟩],[F 0 8,F 8 12,F 12 14,F 14 15]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowsG9 : ∀ j : Fin 16, GoodRow grid table 15 11 (144 + j.val)
  | ⟨0, _⟩ => checked_row grid table 15 11 144 ⟨1310720000,⟨-1244620000,-1210880000⟩,⟨-501640000,-411080000⟩,⟨124285100,161773200⟩,⟨-40891500,-11081400⟩,⟨-176474700,-146645700⟩,⟨0,0⟩⟩ rfl p144 (by decide +kernel)
  | ⟨1, _⟩ => checked_row grid table 15 11 145 ⟨1310720000,⟨-1271480000,-1244500000⟩,⟨-411200000,-318400000⟩,⟨128319300,165096900⟩,⟨-45103500,-14766000⟩,⟨-176102100,-145746400⟩,⟨0,0⟩⟩ rfl p145 (by decide +kernel)
  | ⟨2, _⟩ => checked_row grid table 15 11 146 ⟨1310720000,⟨-1291480000,-1271360000⟩,⟨-318520000,-224020000⟩,⟨132045300,168023700⟩,⟨-49291200,-18443700⟩,⟨-175624200,-144759700⟩,⟨0,0⟩⟩ rfl p146 (by decide +kernel)
  | ⟨3, _⟩ => checked_row grid table 15 11 147 ⟨1310720000,⟨-1304460000,-1291360000⟩,⟨-224140000,-128400000⟩,⟨135451600,170545500⟩,⟨-53446500,-22109900⟩,⟨-175038300,-143685600⟩,⟨0,0⟩⟩ rfl p147 (by decide +kernel)
  | ⟨4, _⟩ => checked_row grid table 15 11 148 ⟨1310720000,⟨-1310380000,-1304340000⟩,⟨-128520000,-32100000⟩,⟨138533600,172654200⟩,⟨-57569400,-25762300⟩,⟨-174349800,-142526400⟩,⟨0,0⟩⟩ rfl p148 (by decide +kernel)
  | ⟨5, _⟩ => checked_row grid table 15 11 149 ⟨1310720000,⟨-1310720000,-1309080000⟩,⟨-32220000,64360000⟩,⟨141279800,174349800⟩,⟨-61657200,-29398600⟩,⟨-173553300,-141279800⟩,⟨0,0⟩⟩ rfl p149 (by decide +kernel)
  | ⟨6, _⟩ => checked_row grid table 15 11 150 ⟨1310720000,⟨-1309200000,-1300800000⟩,⟨64240000,160500000⟩,⟨143685600,175624200⟩,⟨-65709900,-33018800⟩,⟨-172654200,-139948100⟩,⟨0,0⟩⟩ rfl p150 (by decide +kernel)
  | ⟨7, _⟩ => checked_row grid table 15 11 151 ⟨1310720000,⟨-1300920000,-1285460000⟩,⟨160380000,255760000⟩,⟨145746400,176474700⟩,⟨-69722100,-36616000⟩,⟨-171649800,-138533600⟩,⟨0,0⟩⟩ rfl p151 (by decide +kernel)
  | ⟨8, _⟩ => checked_row grid table 15 11 152 ⟨1310720000,⟨-1285580000,-1263180000⟩,⟨255640000,349640000⟩,⟨147457600,176901300⟩,⟨-73693800,-40194800⟩,⟨-170545500,-137034000⟩,⟨0,0⟩⟩ rfl p152 (by decide +kernel)
  | ⟨9, _⟩ => checked_row grid table 15 11 153 ⟨1310720000,⟨-1263300000,-1234040000⟩,⟨349520000,441620000⟩,⟨148810000,176947200⟩,⟨-77619600,-43748300⟩,⟨-169335900,-135451600⟩,⟨0,0⟩⟩ rfl p153 (by decide +kernel)
  | ⟨10, _⟩ => checked_row grid table 15 11 154 ⟨1310720000,⟨-1234160000,-1198200000⟩,⟨441500000,531200000⟩,⟨149805900,176947200⟩,⟨-81496800,-47274200⟩,⟨-168023700,-133788700⟩,⟨0,0⟩⟩ rfl p154 (by decide +kernel)
  | ⟨11, _⟩ => checked_row grid table 15 11 155 ⟨1310720000,⟨-1198320000,-1155880000⟩,⟨531080000,617920000⟩,⟨149592000,176947200⟩,⟨-85328100,-50772500⟩,⟨-166611600,-132045300⟩,⟨0,0⟩⟩ rfl p155 (by decide +kernel)
  | ⟨12, _⟩ => checked_row grid table 15 11 156 ⟨1310720000,⟨-1156000000,-1107300000⟩,⟨617800000,701280000⟩,⟨148506400,176947200⟩,⟨-89105400,-54240900⟩,⟨-165096900,-130221400⟩,⟨0,0⟩⟩ rfl p156 (by decide +kernel)
  | ⟨13, _⟩ => checked_row grid table 15 11 157 ⟨1310720000,⟨-1107420000,-1052720000⟩,⟨701160000,780840000⟩,⟨147062000,176833800⟩,⟨-92831400,-57674800⟩,⟨-163485000,-128319300⟩,⟨0,0⟩⟩ rfl p157 (by decide +kernel)
  | ⟨14, _⟩ => checked_row grid table 15 11 158 ⟨1310720000,⟨-1052840000,-992420000⟩,⟨780720000,856180000⟩,⟨145265700,176301900⟩,⟨-96500700,-61074200⟩,⟨-161773200,-126339000⟩,⟨0,0⟩⟩ rfl p158 (by decide +kernel)
  | ⟨15, _⟩ => checked_row grid table 15 11 159 ⟨1310720000,⟨-992540000,-926740000⟩,⟨856060000,926860000⟩,⟨143117500,175343400⟩,⟨-100110600,-64439100⟩,⟨-159964200,-124285100⟩,⟨0,0⟩⟩ rfl p159 (by decide +kernel)
  | ⟨_ + 16, h⟩ => absurd h (by omega)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
theorem boundsG9 : ∀ j : Fin 16, ∀ k : Fin 64, mass k (144 + j.val) ≤ table.lower (144 + j.val) (projectionRange grid (144 + j.val) (k.val*4) 4) (2*grid.cap) table.bins := by decide +kernel

def p160 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[],[]⟩,⟨32768000,[],[]⟩,⟨36044800,[],[F 0 4,F 4 7,F 7 9,F 9 10,F 10 11]⟩,⟨39321600,[⟨⟨0,2⟩,false,36044800⟩],[F 0 7,F 7 11,F 11 13,F 13 14]⟩]
def p161 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[],[]⟩,⟨32768000,[],[]⟩,⟨36044800,[],[F 0 1,F 1 3,F 3 5,F 5 7,F 7 8,F 8 9,F 9 10]⟩,⟨39321600,[⟨⟨0,1⟩,false,36044800⟩],[F 0 6,F 6 9,F 9 11,F 11 12,F 12 13,F 13 14]⟩]
def p162 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[],[]⟩,⟨32768000,[],[]⟩,⟨36044800,[],[F 3 4,F 4 5,F 5 6,F 6 7,F 7 8]⟩,⟨39321600,[⟨⟨0,1⟩,false,36044800⟩],[F 0 4,F 4 7,F 7 9,F 9 11,F 11 12,F 12 13]⟩]
def p163 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[],[]⟩,⟨32768000,[],[]⟩,⟨36044800,[],[]⟩,⟨39321600,[],[F 0 1,F 1 3,F 3 5,F 5 7,F 7 9,F 9 10,F 10 11]⟩]
def p164 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[],[]⟩,⟨32768000,[],[]⟩,⟨36044800,[],[]⟩,⟨39321600,[],[F 3 4,F 4 5,F 5 6,F 6 7,F 7 8]⟩]
def p165 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[],[]⟩,⟨32768000,[],[]⟩,⟨36044800,[],[]⟩,⟨39321600,[],[]⟩]
def p166 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[],[]⟩,⟨32768000,[],[]⟩,⟨36044800,[],[]⟩,⟨39321600,[],[]⟩]
def p167 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[],[]⟩,⟨32768000,[],[]⟩,⟨36044800,[],[]⟩,⟨39321600,[],[]⟩]
def p168 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[],[]⟩,⟨32768000,[],[]⟩,⟨36044800,[],[]⟩,⟨39321600,[],[]⟩]
def p169 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[],[]⟩,⟨32768000,[],[]⟩,⟨36044800,[],[]⟩,⟨39321600,[],[]⟩]
def p170 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[],[]⟩,⟨32768000,[],[]⟩,⟨36044800,[],[]⟩,⟨39321600,[],[]⟩]
def p171 : Array SexticBands.Piece := #[⟨3276800,[T 0 3],[T 0 3]⟩,⟨6553600,[T 0 3],[T 0 3]⟩,⟨9830400,[T 0 3],[T 0 3]⟩,⟨13107200,[T 0 3],[T 0 3]⟩,⟨16384000,[T 0 3],[T 0 3]⟩,⟨19660800,[T 0 3],[T 0 3]⟩,⟨22937600,[T 0 3],[T 0 3]⟩,⟨26214400,[T 0 3],[T 0 3]⟩,⟨29491200,[T 0 3],[T 0 3]⟩,⟨32768000,[T 0 3],[T 0 3]⟩,⟨36044800,[T 0 3],[T 0 3]⟩,⟨39321600,[T 0 3],[T 0 4]⟩]
def p172 : Array SexticBands.Piece := #[⟨3276800,[T 0 5,T 5 6],[T 0 5,T 5 6]⟩,⟨6553600,[T 0 5],[T 0 6,T 6 7]⟩,⟨9830400,[T 0 5],[T 0 7]⟩,⟨13107200,[T 0 5],[T 0 7]⟩,⟨16384000,[T 0 5],[T 0 7]⟩,⟨19660800,[T 0 5],[T 0 7]⟩,⟨22937600,[T 0 5],[T 0 7]⟩,⟨26214400,[T 0 5],[T 0 8]⟩,⟨29491200,[T 0 5],[T 0 8]⟩,⟨32768000,[T 0 5],[T 0 8]⟩,⟨36044800,[T 0 5],[T 0 8]⟩,⟨39321600,[T 0 5],[T 0 8]⟩]
def p173 : Array SexticBands.Piece := #[⟨3276800,[T 0 7,T 7 8],[T 0 7,T 7 8,T 8 9]⟩,⟨6553600,[T 0 7],[T 0 8,T 8 9]⟩,⟨9830400,[T 0 7],[T 0 9]⟩,⟨13107200,[T 0 7],[T 0 9]⟩,⟨16384000,[T 0 7],[T 0 10]⟩,⟨19660800,[T 0 7],[T 0 10]⟩,⟨22937600,[T 0 7],[T 0 10]⟩,⟨26214400,[T 0 7],[T 0 11]⟩,⟨29491200,[T 0 7],[T 0 11]⟩,⟨32768000,[T 0 7],[T 0 11]⟩,⟨36044800,[T 0 7],[T 0 11]⟩,⟨39321600,[T 0 7],[T 0 12]⟩]
def p174 : Array SexticBands.Piece := #[⟨3276800,[T 0 8,T 8 9,T 9 10],[T 0 8,T 8 10,T 10 11]⟩,⟨6553600,[T 0 8,T 8 9],[T 0 10,T 10 11]⟩,⟨9830400,[T 0 8],[T 0 10,T 10 11]⟩,⟨13107200,[T 0 8],[T 0 11,T 11 12]⟩,⟨16384000,[T 0 8],[T 0 12]⟩,⟨19660800,[T 0 8],[T 0 12]⟩,⟨22937600,[T 0 8],[T 0 13]⟩,⟨26214400,[T 0 8],[T 0 13]⟩,⟨29491200,[T 0 8],[T 0 13]⟩,⟨32768000,[T 0 8],[T 0 14]⟩,⟨36044800,[T 0 8],[T 0 14]⟩,⟨39321600,[T 0 8],[T 0 14]⟩]
def p175 : Array SexticBands.Piece := #[⟨3276800,[T 0 9,T 9 11],[T 0 9,T 9 11,T 11 12]⟩,⟨6553600,[T 0 9,T 9 10],[T 0 11,T 11 12,T 12 13]⟩,⟨9830400,[T 0 9],[T 0 12,T 12 13]⟩,⟨13107200,[T 0 9],[T 0 13]⟩,⟨16384000,[T 0 9],[T 0 13,T 13 14]⟩,⟨19660800,[T 0 9],[T 0 14]⟩,⟨22937600,[T 0 9],[T 0 14]⟩,⟨26214400,[T 0 9],[T 0 15]⟩,⟨29491200,[T 0 9],[T 0 15]⟩,⟨32768000,[T 0 9],[T 0 16]⟩,⟨36044800,[T 0 9],[T 0 16]⟩,⟨39321600,[T 0 9],[T 0 16]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowsG10 : ∀ j : Fin 16, GoodRow grid table 15 11 (160 + j.val)
  | ⟨0, _⟩ => checked_row grid table 15 11 160 ⟨1310720000,⟨-926860000,-856060000⟩,⟨926740000,992540000⟩,⟨140624300,173963700⟩,⟨-103661100,-67762600⟩,⟨-158060700,-122155300⟩,⟨0,0⟩⟩ rfl p160 (by decide +kernel)
  | ⟨1, _⟩ => checked_row grid table 15 11 161 ⟨1310720000,⟨-856180000,-780720000⟩,⟨992420000,1052840000⟩,⟨137793000,172165500⟩,⟨-107149500,-71047000⟩,⟨-156060000,-119949600⟩,⟨0,0⟩⟩ rfl p161 (by decide +kernel)
  | ⟨2, _⟩ => checked_row grid table 15 11 162 ⟨1310720000,⟨-780840000,-701160000⟩,⟨1052720000,1107420000⟩,⟨134630500,169951500⟩,⟨-110573100,-74287700⟩,⟨-153967500,-117674900⟩,⟨0,0⟩⟩ rfl p162 (by decide +kernel)
  | ⟨3, _⟩ => checked_row grid table 15 11 163 ⟨1310720000,⟨-701280000,-617800000⟩,⟨1107300000,1156000000⟩,⟨131143700,167329800⟩,⟨-113931900,-77484700⟩,⟨-151780500,-115328900⟩,⟨0,0⟩⟩ rfl p163 (by decide +kernel)
  | ⟨4, _⟩ => checked_row grid table 15 11 164 ⟨1310720000,⟨-617920000,-531080000⟩,⟨1155880000,1198320000⟩,⟨127339500,164303100⟩,⟨-117220500,-80633400⟩,⟨-149501700,-112911600⟩,⟨0,0⟩⟩ rfl p164 (by decide +kernel)
  | ⟨5, _⟩ => checked_row grid table 15 11 165 ⟨1310720000,⟨-531200000,-441500000⟩,⟨1198200000,1234160000⟩,⟨123229400,160882200⟩,⟨-120436200,-83733800⟩,⟨-147133800,-110427600⟩,⟨0,0⟩⟩ rfl p165 (by decide +kernel)
  | ⟨6, _⟩ => checked_row grid table 15 11 166 ⟨1310720000,⟨-441620000,-349520000⟩,⟨1234040000,1263300000⟩,⟨118822600,157072500⟩,⟨-123581700,-86785900⟩,⟨-144676800,-107876900⟩,⟨0,0⟩⟩ rfl p166 (by decide +kernel)
  | ⟨7, _⟩ => checked_row grid table 15 11 167 ⟨1310720000,⟨-349640000,-255640000⟩,⟨1263180000,1285580000⟩,⟨114128300,152884800⟩,⟨-126654300,-89782800⟩,⟨-142133400,-105259500⟩,⟨0,0⟩⟩ rfl p167 (by decide +kernel)
  | ⟨8, _⟩ => checked_row grid table 15 11 168 ⟨1310720000,⟨-255760000,-160380000⟩,⟨1285460000,1300920000⟩,⟨109160300,148327200⟩,⟨-129648600,-92726800⟩,⟨-139503600,-102580000⟩,⟨0,0⟩⟩ rfl p168 (by decide +kernel)
  | ⟨9, _⟩ => checked_row grid table 15 11 169 ⟨1310720000,⟨-160500000,-64240000⟩,⟨1300800000,1309200000⟩,⟨103927800,143415900⟩,⟨-132564600,-95615600⟩,⟨-136790100,-99840700⟩,⟨0,0⟩⟩ rfl p169 (by decide +kernel)
  | ⟨10, _⟩ => checked_row grid table 15 11 170 ⟨1310720000,⟨-64360000,32220000⟩,⟨1309080000,1310720000⟩,⟨98446900,138156300⟩,⟨-135402300,-98446900⟩,⟨-133992900,-97039300⟩,⟨0,0⟩⟩ rfl p170 (by decide +kernel)
  | ⟨11, _⟩ => checked_row grid table 15 11 171 ⟨1310720000,⟨32100000,128520000⟩,⟨1304340000,1310380000⟩,⟨92726800,132564600⟩,⟨-138156300,-101218400⟩,⟨-131114700,-94178100⟩,⟨0,0⟩⟩ rfl p171 (by decide +kernel)
  | ⟨12, _⟩ => checked_row grid table 15 11 172 ⟨1310720000,⟨128400000,224140000⟩,⟨1291360000,1304460000⟩,⟨86785900,126654300⟩,⟨-140826600,-103927800⟩,⟨-128160900,-91261700⟩,⟨0,0⟩⟩ rfl p172 (by decide +kernel)
  | ⟨13, _⟩ => checked_row grid table 15 11 173 ⟨1310720000,⟨224020000,318520000⟩,⟨1271360000,1291480000⟩,⟨80633400,120436200⟩,⟨-143415900,-106575100⟩,⟨-125126100,-88290100⟩,⟨0,0⟩⟩ rfl p173 (by decide +kernel)
  | ⟨14, _⟩ => checked_row grid table 15 11 174 ⟨1310720000,⟨318400000,411200000⟩,⟨1244500000,1271480000⟩,⟨74287700,113931900⟩,⟨-145916100,-109160300⟩,⟨-122018400,-85265600⟩,⟨0,0⟩⟩ rfl p174 (by decide +kernel)
  | ⟨15, _⟩ => checked_row grid table 15 11 175 ⟨1310720000,⟨411080000,501640000⟩,⟨1210880000,1244620000⟩,⟨67762600,107149500⟩,⟨-148327200,-111676500⟩,⟨-118837800,-82190500⟩,⟨0,0⟩⟩ rfl p175 (by decide +kernel)
  | ⟨_ + 16, h⟩ => absurd h (by omega)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
theorem boundsG10 : ∀ j : Fin 16, ∀ k : Fin 64, mass k (160 + j.val) ≤ table.lower (160 + j.val) (projectionRange grid (160 + j.val) (k.val*4) 4) (2*grid.cap) table.bins := by decide +kernel

def p176 : Array SexticBands.Piece := #[⟨3276800,[T 0 9,T 9 12,T 12 13],[T 0 9,T 9 12,T 12 13,T 13 14]⟩,⟨6553600,[T 0 9,T 9 11,T 11 12],[T 0 12,T 12 14]⟩,⟨9830400,[T 0 9],[T 0 13,T 13 14,T 14 15]⟩,⟨13107200,[T 0 9],[T 0 14,T 14 15]⟩,⟨16384000,[T 0 9],[T 0 15]⟩,⟨19660800,[T 0 9],[T 0 15,T 15 16]⟩,⟨22937600,[T 0 9],[T 0 16]⟩,⟨26214400,[T 0 9],[T 0 17]⟩,⟨29491200,[T 0 9],[T 0 17]⟩,⟨32768000,[T 0 9],[T 0 18]⟩,⟨36044800,[T 0 9,T 9 10],[T 0 18]⟩,⟨39321600,[T 0 9,T 9 11,T 11 12],[T 0 18]⟩]
def p177 : Array SexticBands.Piece := #[⟨3276800,[T 0 10,T 10 13,T 13 14],[T 0 10,T 10 13,T 13 14,T 14 15]⟩,⟨6553600,[T 0 10,T 10 12,T 12 13],[T 0 12,T 12 15]⟩,⟨9830400,[T 0 10],[T 0 14,T 14 16]⟩,⟨13107200,[T 0 10],[T 0 15,T 15 16]⟩,⟨16384000,[T 0 10],[T 0 16,T 16 17]⟩,⟨19660800,[T 0 10],[T 0 17]⟩,⟨22937600,[T 0 10],[T 0 17,T 17 18]⟩,⟨26214400,[T 0 10],[T 0 18]⟩,⟨29491200,[T 0 10],[T 0 19]⟩,⟨32768000,[T 0 10,T 10 11],[T 0 19]⟩,⟨36044800,[T 0 10,T 10 11,T 11 12],[T 0 20]⟩,⟨39321600,[T 0 11,T 11 13],[T 0 20]⟩]
def p178 : Array SexticBands.Piece := #[⟨3276800,[T 0 10,T 10 13,T 13 14,T 14 15],[F 0 11,T 11 14,T 14 15,T 15 16]⟩,⟨6553600,[T 0 10,T 10 12,T 12 13],[T 0 13,T 13 16,T 16 17]⟩,⟨9830400,[T 0 10],[T 0 15,T 15 17]⟩,⟨13107200,[T 0 10],[T 0 16,T 16 17,T 17 18]⟩,⟨16384000,[T 0 10],[T 0 17,T 17 18]⟩,⟨19660800,[T 0 10],[T 0 18,T 18 19]⟩,⟨22937600,[T 0 10],[T 0 18,T 18 19]⟩,⟨26214400,[T 0 10],[T 0 19,T 19 20]⟩,⟨29491200,[T 0 10,T 10 11],[T 0 20]⟩,⟨32768000,[T 0 11,T 11 12],[T 0 20]⟩,⟨36044800,[T 0 11,T 11 13],[T 0 21]⟩,⟨39321600,[T 0 12,T 12 14,T 14 15],[T 0 22]⟩]
def p179 : Array SexticBands.Piece := #[⟨3276800,[T 0 9,T 9 13,T 13 15,T 15 16],[F 0 13,T 13 16,T 16 17]⟩,⟨6553600,[T 0 9,T 9 12,T 12 13,T 13 14],[T 0 13,T 13 16,T 16 17,T 17 18]⟩,⟨9830400,[T 0 9],[T 0 15,T 15 18]⟩,⟨13107200,[T 0 9],[T 0 16,T 16 18,T 18 19]⟩,⟨16384000,[T 0 9],[T 0 18,T 18 19]⟩,⟨19660800,[T 0 9],[T 0 19,T 19 20]⟩,⟨22937600,[T 0 9],[T 0 19,T 19 20]⟩,⟨26214400,[T 0 9,T 9 10],[T 0 20,T 20 21]⟩,⟨29491200,[T 0 10,T 10 11,T 11 12],[T 0 21]⟩,⟨32768000,[T 0 12,T 12 13],[T 0 22]⟩,⟨36044800,[T 0 12,T 12 14,T 14 15],[T 0 22]⟩,⟨39321600,[T 0 13,T 13 15,T 15 16],[T 0 23]⟩]
def p180 : Array SexticBands.Piece := #[⟨3276800,[T 0 9,T 9 13,T 13 15,T 15 16],[F 0 15,T 15 17,T 17 18]⟩,⟨6553600,[T 0 9,T 9 12,T 12 14,T 14 15],[F 0 15,T 15 18,T 18 19]⟩,⟨9830400,[T 0 9],[T 0 15,T 15 18,T 18 19]⟩,⟨13107200,[T 0 9],[T 0 17,T 17 19,T 19 20]⟩,⟨16384000,[T 0 9],[T 0 18,T 18 20,T 20 21]⟩,⟨19660800,[T 0 9],[T 0 19,T 19 21]⟩,⟨22937600,[T 0 9],[T 0 20,T 20 21,T 21 22]⟩,⟨26214400,[T 0 10,T 10 11],[T 0 21,T 21 22]⟩,⟨29491200,[T 0 11,T 11 12,T 12 13],[T 0 22,T 22 23]⟩,⟨32768000,[T 0 12,T 12 14],[T 0 23]⟩,⟨36044800,[T 0 13,T 13 15],[T 0 23,T 23 24]⟩,⟨39321600,[T 0 14,T 14 16,T 16 17],[T 0 24]⟩]
def p181 : Array SexticBands.Piece := #[⟨3276800,[T 0 8,T 8 13,T 13 16,T 16 17],[F 0 16,T 16 18]⟩,⟨6553600,[T 0 8,T 8 11,T 11 13,T 13 14,T 14 15],[F 0 16,T 16 19]⟩,⟨9830400,[T 0 8],[F 0 17,T 17 19,T 19 20]⟩,⟨13107200,[T 0 8],[F 0 18,T 18 20,T 20 21]⟩,⟨16384000,[T 0 8],[T 0 19,T 19 21,T 21 22]⟩,⟨19660800,[T 0 8],[T 0 20,T 20 22]⟩,⟨22937600,[T 0 9,T 9 10],[T 0 21,T 21 23]⟩,⟨26214400,[T 0 11,T 11 12],[T 0 22,T 22 23]⟩,⟨29491200,[T 0 12,T 12 13],[T 0 23,T 23 24]⟩,⟨32768000,[T 0 13,T 13 14,T 14 15],[T 0 23,T 23 24]⟩,⟨36044800,[T 0 14,T 14 15,T 15 16],[T 0 24,T 24 25]⟩,⟨39321600,[T 0 15,T 15 17],[T 0 25]⟩]
def p182 : Array SexticBands.Piece := #[⟨3276800,[T 0 7,T 7 12,T 12 15,T 15 17,T 17 18],[F 0 17,T 17 19]⟩,⟨6553600,[T 0 7,T 7 9,T 9 12,T 12 14,T 14 15,T 15 16],[F 0 18,T 18 20]⟩,⟨9830400,[T 0 7],[F 0 18,T 18 20,T 20 21]⟩,⟨13107200,[T 0 7],[F 0 19,T 19 21,T 21 22]⟩,⟨16384000,[T 0 7],[F 0 20,T 20 22,T 22 23]⟩,⟨19660800,[T 0 8,T 8 9],[T 0 20,T 20 23]⟩,⟨22937600,[T 0 10],[T 0 21,T 21 23,T 23 24]⟩,⟨26214400,[T 0 11,T 11 12],[T 0 22,T 22 24,T 24 25]⟩,⟨29491200,[T 0 12,T 12 13,T 13 14],[T 0 23,T 23 25]⟩,⟨32768000,[T 0 14,T 14 15],[T 0 24,T 24 25,T 25 26]⟩,⟨36044800,[T 0 15,T 15 16],[T 0 25,T 25 26]⟩,⟨39321600,[T 0 16,T 16 17,T 17 18],[T 0 26,T 26 27]⟩]
def p183 : Array SexticBands.Piece := #[⟨3276800,[T 0 6,T 6 11,T 11 15,T 15 17,T 17 18],[F 0 19,T 19 20]⟩,⟨6553600,[T 0 6,T 7 9,T 9 11,T 11 13,T 13 14,T 14 15,T 15 16],[F 0 19,T 19 20,T 20 21]⟩,⟨9830400,[T 0 6],[F 0 19,T 19 21,T 21 22]⟩,⟨13107200,[T 0 6],[F 0 20,T 20 22,T 22 23]⟩,⟨16384000,[T 0 7],[F 0 21,T 21 23,T 23 24]⟩,⟨19660800,[T 0 9],[T 0 21,T 21 24]⟩,⟨22937600,[T 0 10,T 10 11],[T 0 22,T 22 24,T 24 25]⟩,⟨26214400,[T 0 12],[T 0 23,T 23 25,T 25 26]⟩,⟨29491200,[T 0 13,T 13 14],[T 0 24,T 24 26]⟩,⟨32768000,[T 0 14,T 14 15],[T 0 25,T 25 27]⟩,⟨36044800,[T 0 15,T 15 16,T 16 17],[T 0 26,T 26 27]⟩,⟨39321600,[T 0 16,T 16 17,T 17 18],[T 0 26,T 26 28]⟩]
def p184 : Array SexticBands.Piece := #[⟨3276800,[T 0 3,T 3 4,T 4 8,T 8 13,T 13 16,T 16 18],[F 0 20]⟩,⟨6553600,[T 0 3,T 7 8,T 8 10,T 10 12,T 12 14,T 14 15,T 15 16],[F 0 20,T 20 21]⟩,⟨9830400,[T 0 4],[F 0 20,T 20 22,T 22 23]⟩,⟨13107200,[T 0 5],[F 0 21,T 21 23,T 23 24]⟩,⟨16384000,[T 0 7],[F 0 21,T 21 24]⟩,⟨19660800,[T 0 9],[F 0 22,T 22 25]⟩,⟨22937600,[T 0 10,T 10 11],[F 0 23,T 23 25,T 25 26]⟩,⟨26214400,[T 0 12],[F 0 24,T 24 26,T 26 27]⟩,⟨29491200,[T 0 13,T 13 14],[F 0 25,T 25 27]⟩,⟨32768000,[T 0 14,T 14 15],[T 0 25,T 25 27,T 27 28]⟩,⟨36044800,[T 0 15,T 15 16,T 16 17],[T 0 26,T 26 28]⟩,⟨39321600,[T 0 17,T 17 18],[T 0 27,T 27 29]⟩]
def p185 : Array SexticBands.Piece := #[⟨3276800,[T 4 7,T 7 12,T 12 16,T 16 18,T 18 19],[F 1 20,T 20 21]⟩,⟨6553600,[T 0 2,T 8 9,T 9 10,T 10 12,T 12 13,T 13 14,T 14 15,T 15 16],[F 0 21,T 21 22]⟩,⟨9830400,[T 0 4],[F 0 21,T 21 23]⟩,⟨13107200,[T 0 5],[F 0 22,T 22 24]⟩,⟨16384000,[T 0 7],[F 0 22,F 22 25]⟩,⟨19660800,[T 0 9],[F 0 23,F 23 26]⟩,⟨22937600,[T 0 10,T 10 11],[F 0 24,T 24 26,T 26 27]⟩,⟨26214400,[T 0 12],[F 0 25,T 25 27]⟩,⟨29491200,[T 0 13,T 13 14],[F 0 25,T 25 28]⟩,⟨32768000,[T 0 14,T 14 15],[F 0 26,F 26 29]⟩,⟨36044800,[T 0 16,T 16 17],[F 0 27,T 27 29]⟩,⟨39321600,[T 0 17,T 17 18],[F 0 28,T 28 30]⟩]
def p186 : Array SexticBands.Piece := #[⟨3276800,[T 4 5,T 5 8,T 8 12,⟨⟨12,16⟩,false,3276800⟩,T 16 18,T 18 19],[F 1 21]⟩,⟨6553600,[T 0 1,T 9 10,T 10 11,T 11 12,T 12 13,T 13 14,T 14 15],[F 0 21,F 21 23]⟩,⟨9830400,[T 0 3],[F 0 22,F 22 24]⟩,⟨13107200,[T 0 5],[F 0 22,F 22 25]⟩,⟨16384000,[T 0 7],[F 0 23,F 23 26]⟩,⟨19660800,[T 0 9],[F 0 24,F 24 27]⟩,⟨22937600,[T 0 10,T 10 11],[F 0 24,T 24 27,F 27 28]⟩,⟨26214400,[T 0 12],[F 0 25,T 25 28]⟩,⟨29491200,[T 0 13,T 13 14],[F 0 26,F 26 29]⟩,⟨32768000,[T 0 14,T 14 15],[F 0 27,F 27 30]⟩,⟨36044800,[T 0 16],[F 0 28,T 28 30]⟩,⟨39321600,[T 0 17,T 17 18],[F 0 28,F 28 31]⟩]
def p187 : Array SexticBands.Piece := #[⟨3276800,[T 5 6,T 6 8,T 8 11,T 11 14,F 14 18],[F 2 22]⟩,⟨6553600,[T 0 1],[F 0 22,T 22 23]⟩,⟨9830400,[T 0 3],[F 0 22,T 22 24]⟩,⟨13107200,[T 0 5],[F 0 23,T 23 25,F 25 26]⟩,⟨16384000,[T 0 7],[F 0 23,T 23 26,F 26 27]⟩,⟨19660800,[T 0 9],[F 0 24,T 24 27]⟩,⟨22937600,[T 0 10],[F 0 25,F 25 28]⟩,⟨26214400,[T 0 12],[F 0 26,F 26 29]⟩,⟨29491200,[T 0 13],[F 0 27,F 27 30]⟩,⟨32768000,[T 0 14,T 14 15],[F 0 27,T 27 30,F 30 31]⟩,⟨36044800,[T 0 16],[F 0 28,T 28 31]⟩,⟨39321600,[T 0 17],[F 0 29,F 29 32]⟩]
def p188 : Array SexticBands.Piece := #[⟨3276800,[T 6 7,T 7 9,T 9 12,⟨⟨12,15⟩,false,3276800⟩,F 15 18],[F 2 22]⟩,⟨6553600,[],[F 0 22,T 22 23]⟩,⟨9830400,[T 0 3],[F 0 22,F 22 25]⟩,⟨13107200,[T 0 5],[F 0 23,F 23 26]⟩,⟨16384000,[T 0 7],[F 0 24,F 24 27]⟩,⟨19660800,[T 0 8],[F 0 24,F 24 28]⟩,⟨22937600,[T 0 10],[F 0 25,F 25 29]⟩,⟨26214400,[T 0 11,T 11 12],[F 0 26,F 26 30]⟩,⟨29491200,[T 0 13],[F 0 27,T 27 30,F 30 31]⟩,⟨32768000,[T 0 14,T 14 15],[F 0 28,T 28 31]⟩,⟨36044800,[T 0 15,T 15 16],[F 0 28,F 28 32]⟩,⟨39321600,[T 0 17],[F 0 29,F 29 33]⟩]
def p189 : Array SexticBands.Piece := #[⟨3276800,[T 8 9,T 9 11,T 11 13,⟨⟨13,16⟩,false,3276800⟩,⟨⟨16,18⟩,false,3276800⟩],[F 3 22]⟩,⟨6553600,[],[F 0 22,F 22 24]⟩,⟨9830400,[T 0 2],[F 0 22,F 22 25]⟩,⟨13107200,[T 0 4],[F 0 23,F 23 26]⟩,⟨16384000,[T 0 6],[F 0 24,F 24 27,F 27 28]⟩,⟨19660800,[T 0 8],[F 0 25,F 25 28,F 28 29]⟩,⟨22937600,[T 0 10],[F 0 25,F 25 29,F 29 30]⟩,⟨26214400,[T 0 11],[F 0 26,F 26 30,F 30 31]⟩,⟨29491200,[T 0 13],[F 0 27,F 27 31]⟩,⟨32768000,[T 0 14],[F 0 28,F 28 32]⟩,⟨36044800,[T 0 15],[F 0 29,F 29 33]⟩,⟨39321600,[T 0 16,T 16 17],[F 0 29,T 29 33,F 33 34]⟩]
def p190 : Array SexticBands.Piece := #[⟨3276800,[T 10 11,T 11 12,T 12 13,T 13 14,⟨⟨14,16⟩,false,3276800⟩,⟨⟨16,17⟩,false,3276800⟩],[F 4 22]⟩,⟨6553600,[],[F 1 22,F 22 24]⟩,⟨9830400,[T 0 2],[F 0 22,F 22 25]⟩,⟨13107200,[T 0 4],[F 0 23,F 23 26,F 26 27]⟩,⟨16384000,[T 0 6],[F 0 24,F 24 28]⟩,⟨19660800,[T 0 7,T 7 8],[F 0 25,F 25 29]⟩,⟨22937600,[T 0 9],[F 0 26,F 26 30]⟩,⟨26214400,[T 0 11],[F 0 26,F 26 31]⟩,⟨29491200,[T 0 12],[F 0 27,F 27 32]⟩,⟨32768000,[T 0 14],[F 0 28,F 28 32,F 32 33]⟩,⟨36044800,[T 0 15],[F 0 29,F 29 33,F 33 34]⟩,⟨39321600,[T 0 16],[F 0 30,F 30 34]⟩]
def p191 : Array SexticBands.Piece := #[⟨3276800,[],[F 5 22]⟩,⟨6553600,[],[F 2 22,F 22 24]⟩,⟨9830400,[T 0 1],[F 0 22,F 22 25,F 25 26]⟩,⟨13107200,[T 0 3],[F 0 23,F 23 27]⟩,⟨16384000,[T 0 5],[F 0 24,F 24 28]⟩,⟨19660800,[T 0 7],[F 0 25,F 25 29,F 29 30]⟩,⟨22937600,[T 0 9],[F 0 26,F 26 30,F 30 31]⟩,⟨26214400,[T 0 10],[F 0 26,F 26 31,F 31 32]⟩,⟨29491200,[T 0 12],[F 0 27,F 27 32,F 32 33]⟩,⟨32768000,[T 0 13],[F 0 28,F 28 33]⟩,⟨36044800,[T 0 15],[F 0 29,F 29 34]⟩,⟨39321600,[T 0 16],[F 0 30,T 30 34,T 34 35]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowsG11 : ∀ j : Fin 16, GoodRow grid table 15 11 (176 + j.val)
  | ⟨0, _⟩ => checked_row grid table 15 11 176 ⟨1310720000,⟨501520000,589360000⟩,⟨1170700000,1211000000⟩,⟨61074200,100110600⟩,⟨-150651900,-114128300⟩,⟨-115584300,-79064800⟩,⟨0,0⟩⟩ rfl p176 (by decide +kernel)
  | ⟨1, _⟩ => checked_row grid table 15 11 177 ⟨1310720000,⟨589240000,673900000⟩,⟨1124180000,1170820000⟩,⟨54240900,92831400⟩,⟨-152884800,-116511100⟩,⟨-112260600,-75890800⟩,⟨0,0⟩⟩ rfl p177 (by decide +kernel)
  | ⟨2, _⟩ => checked_row grid table 15 11 178 ⟨1310720000,⟨673780000,754780000⟩,⟨1071560000,1124300000⟩,⟨47274200,85328100⟩,⟨-155025900,-118822600⟩,⟨-108869400,-72673100⟩,⟨0,0⟩⟩ rfl p178 (by decide +kernel)
  | ⟨3, _⟩ => checked_row grid table 15 11 179 ⟨1310720000,⟨754660000,831560000⟩,⟨1013140000,1071680000⟩,⟨40194800,77619600⟩,⟨-157072500,-121062800⟩,⟨-105413400,-69409400⟩,⟨0,0⟩⟩ rfl p179 (by decide +kernel)
  | ⟨4, _⟩ => checked_row grid table 15 11 180 ⟨1310720000,⟨831440000,903840000⟩,⟨949220000,1013260000⟩,⟨33018800,69722100⟩,⟨-159024600,-123229400⟩,⟨-101895300,-66106600⟩,⟨0,0⟩⟩ rfl p180 (by decide +kernel)
  | ⟨5, _⟩ => checked_row grid table 15 11 181 ⟨1310720000,⟨903720000,971220000⟩,⟨880160000,949340000⟩,⟨25762300,61657200⟩,⟨-160882200,-125322400⟩,⟨-98312400,-62762400⟩,⟨0,0⟩⟩ rfl p181 (by decide +kernel)
  | ⟨6, _⟩ => checked_row grid table 15 11 182 ⟨1310720000,⟨971100000,1033360000⟩,⟨806320000,880280000⟩,⟨18443700,53446500⟩,⟨-162642600,-127339500⟩,⟨-94672800,-59379100⟩,⟨0,0⟩⟩ rfl p182 (by decide +kernel)
  | ⟨7, _⟩ => checked_row grid table 15 11 183 ⟨1310720000,⟨1033240000,1089880000⟩,⟨728120000,806440000⟩,⟨11081400,45103500⟩,⟨-164303100,-129280700⟩,⟨-90976500,-55961300⟩,⟨0,0⟩⟩ rfl p183 (by decide +kernel)
  | ⟨8, _⟩ => checked_row grid table 15 11 184 ⟨1310720000,⟨1089760000,1140500000⟩,⟨645980000,728240000⟩,⟨3691500,36655200⟩,⟨-165866400,-131143700⟩,⟨-87223500,-52509000⟩,⟨0,0⟩⟩ rfl p184 (by decide +kernel)
  | ⟨9, _⟩ => checked_row grid table 15 11 185 ⟨1310720000,⟨1140380000,1184920000⟩,⟨560340000,646100000⟩,⟨-4349700,28115100⟩,⟨-167329800,-132926200⟩,⟨-83419200,-49026800⟩,⟨0,0⟩⟩ rfl p185 (by decide +kernel)
  | ⟨10, _⟩ => checked_row grid table 15 11 186 ⟨1310720000,⟨1184800000,1222940000⟩,⟨471660000,560460000⟩,⟨-13024800,19510200⟩,⟨-168690600,-134630500⟩,⟨-79563600,-45514700⟩,⟨0,0⟩⟩ rfl p186 (by decide +kernel)
  | ⟨11, _⟩ => checked_row grid table 15 11 187 ⟨1310720000,⟨1222820000,1254340000⟩,⟨380420000,471780000⟩,⟨-21667500,10856700⟩,⟨-169951500,-136252000⟩,⟨-75662100,-41975000⟩,⟨0,0⟩⟩ rfl p187 (by decide +kernel)
  | ⟨12, _⟩ => checked_row grid table 15 11 188 ⟨1310720000,⟨1254220000,1278920000⟩,⟨287120000,380540000⟩,⟨-30258900,2178900⟩,⟨-171109800,-137793000⟩,⟨-71712000,-38407700⟩,⟨0,0⟩⟩ rfl p188 (by decide +kernel)
  | ⟨13, _⟩ => checked_row grid table 15 11 189 ⟨1310720000,⟨1278800000,1296580000⟩,⟨192260000,287240000⟩,⟨-38777400,-5540700⟩,⟨-172165500,-139251200⟩,⟨-67721400,-34819700⟩,⟨0,0⟩⟩ rfl p189 (by decide +kernel)
  | ⟨14, _⟩ => checked_row grid table 15 11 190 ⟨1310720000,⟨1296460000,1307220000⟩,⟨96360000,192380000⟩,⟨-47201400,-12923700⟩,⟨-173118600,-140624300⟩,⟨-63690300,-31211000⟩,⟨0,0⟩⟩ rfl p190 (by decide +kernel)
  | ⟨15, _⟩ => checked_row grid table 15 11 191 ⟨1310720000,⟨1307100000,1310720000⟩,⟨-60000,96480000⟩,⟨-55512000,-20276800⟩,⟨-173963700,-141914600⟩,⟨-59618700,-27581600⟩,⟨0,0⟩⟩ rfl p191 (by decide +kernel)
  | ⟨_ + 16, h⟩ => absurd h (by omega)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
theorem boundsG11 : ∀ j : Fin 16, ∀ k : Fin 64, mass k (176 + j.val) ≤ table.lower (176 + j.val) (projectionRange grid (176 + j.val) (k.val*4) 4) (2*grid.cap) table.bins := by decide +kernel

def p192 : Array SexticBands.Piece := #[⟨3276800,[],[F 6 21]⟩,⟨6553600,[],[F 3 22,F 22 24]⟩,⟨9830400,[],[F 0 22,F 22 25,F 25 26]⟩,⟨13107200,[T 0 2],[F 0 23,F 23 27]⟩,⟨16384000,[T 0 5],[F 0 24,F 24 28,F 28 29]⟩,⟨19660800,[T 0 6],[F 0 25,F 25 29,F 29 30]⟩,⟨22937600,[T 0 8],[F 0 25,F 25 30,F 30 31]⟩,⟨26214400,[T 0 10],[F 0 26,F 26 31,F 31 32]⟩,⟨29491200,[T 0 11],[F 0 27,F 27 32,F 32 33]⟩,⟨32768000,[T 0 13],[F 0 28,F 28 33,F 33 34]⟩,⟨36044800,[T 0 14],[F 0 29,F 29 34,F 34 35]⟩,⟨39321600,[T 0 15],[F 0 30,F 30 35,F 35 36]⟩]
def p193 : Array SexticBands.Piece := #[⟨3276800,[],[F 8 21]⟩,⟨6553600,[],[F 4 21,F 21 23,F 23 24]⟩,⟨9830400,[],[F 0 22,F 22 25,F 25 26]⟩,⟨13107200,[T 0 2],[F 0 22,F 22 27]⟩,⟨16384000,[T 0 4],[F 0 23,F 23 28,F 28 29]⟩,⟨19660800,[T 0 6],[F 0 24,F 24 29,F 29 30]⟩,⟨22937600,[T 0 7],[F 0 25,F 25 30,F 30 31]⟩,⟨26214400,[T 0 9],[F 0 26,F 26 32]⟩,⟨29491200,[T 0 10],[F 0 27,F 27 33]⟩,⟨32768000,[T 0 12],[F 0 28,F 28 33,F 33 34]⟩,⟨36044800,[T 0 13],[F 0 29,F 29 34,F 34 35]⟩,⟨39321600,[T 0 14],[F 0 30,F 30 35,F 35 36]⟩]
def p194 : Array SexticBands.Piece := #[⟨3276800,[],[F 10 20]⟩,⟨6553600,[],[F 5 21,F 21 23]⟩,⟨9830400,[],[F 2 21,F 21 25,F 25 26]⟩,⟨13107200,[T 0 1],[F 0 22,F 22 27]⟩,⟨16384000,[T 0 3],[F 0 23,F 23 28,F 28 29]⟩,⟨19660800,[T 0 5],[F 0 24,F 24 29,F 29 30]⟩,⟨22937600,[T 0 6],[F 0 25,F 25 31,F 31 32]⟩,⟨26214400,[T 0 8],[F 0 26,F 26 32,F 32 33]⟩,⟨29491200,[T 0 10],[F 0 27,F 27 33,F 33 34]⟩,⟨32768000,[T 0 11],[F 0 28,F 28 34,F 34 35]⟩,⟨36044800,[T 0 12],[F 0 29,F 29 35,F 35 36]⟩,⟨39321600,[T 0 13],[F 0 29,F 29 35,F 35 36]⟩]
def p195 : Array SexticBands.Piece := #[⟨3276800,[],[F 12 18]⟩,⟨6553600,[],[F 6 20,F 20 22,F 22 23]⟩,⟨9830400,[],[F 3 21,F 21 25]⟩,⟨13107200,[],[F 0 21,F 21 26,F 26 27]⟩,⟨16384000,[T 0 2],[F 0 22,F 22 28,F 28 29]⟩,⟨19660800,[T 0 4],[F 0 23,F 23 29,F 29 30]⟩,⟨22937600,[T 0 6],[F 0 24,F 24 30,F 30 32]⟩,⟨26214400,[T 0 7],[F 0 26,F 26 32,F 32 33]⟩,⟨29491200,[T 0 9],[F 0 27,F 27 33,F 33 34]⟩,⟨32768000,[T 0 10],[F 0 27,F 27 34,F 34 35]⟩,⟨36044800,[T 0 11],[F 0 28,F 28 35,F 35 36]⟩,⟨39321600,[T 0 12],[F 0 29,F 29 35,F 35 37]⟩]
def p196 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[F 8 19,F 19 21,F 21 22]⟩,⟨9830400,[],[F 4 20,F 20 24,F 24 25]⟩,⟨13107200,[],[F 1 20,F 20 26,F 26 27]⟩,⟨16384000,[T 0 1],[F 0 21,F 21 27,F 27 29]⟩,⟨19660800,[T 0 3],[F 0 23,F 23 29,F 29 30]⟩,⟨22937600,[T 0 5],[F 0 24,F 24 30,F 30 32]⟩,⟨26214400,[T 0 6],[F 0 25,F 25 31,F 31 33]⟩,⟨29491200,[T 0 8],[F 0 26,F 26 33,F 33 34]⟩,⟨32768000,[T 0 9],[F 0 27,F 27 34,F 34 35]⟩,⟨36044800,[T 0 10],[F 0 28,F 28 35,F 35 36]⟩,⟨39321600,[T 0 11],[F 0 29,F 29 36,F 36 37]⟩]
def p197 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[F 10 18,F 18 20,F 20 21]⟩,⟨9830400,[],[F 5 19,F 19 23,F 23 24]⟩,⟨13107200,[],[F 2 19,F 19 25,F 25 27]⟩,⟨16384000,[],[F 0 20,F 20 27,F 27 29]⟩,⟨19660800,[T 0 2],[F 0 22,F 22 29,F 29 30]⟩,⟨22937600,[T 0 4],[F 0 23,F 23 30,F 30 32]⟩,⟨26214400,[T 0 5],[F 0 24,F 24 31,F 31 33]⟩,⟨29491200,[T 0 7],[F 0 25,F 25 32,F 32 34]⟩,⟨32768000,[T 0 8],[F 0 26,F 26 33,F 33 35]⟩,⟨36044800,[T 0 9],[F 0 27,F 27 34,F 34 36,F 36 37]⟩,⟨39321600,[T 0 10],[F 0 28,F 28 35,F 35 37]⟩]
def p198 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[F 13 16,F 16 18,F 18 19]⟩,⟨9830400,[],[F 7 18,F 18 22,F 22 23,F 23 24]⟩,⟨13107200,[],[F 3 18,F 18 24,F 24 26,F 26 27]⟩,⟨16384000,[],[F 1 19,F 19 26,F 26 28,F 28 29]⟩,⟨19660800,[T 0 1],[F 0 20,F 20 28,F 28 30]⟩,⟨22937600,[T 0 3],[F 0 22,F 22 29,F 29 31,F 31 32]⟩,⟨26214400,[T 0 4],[F 0 23,F 23 31,F 31 33]⟩,⟨29491200,[T 0 6],[F 0 25,F 25 32,F 32 34]⟩,⟨32768000,[T 0 7],[F 0 26,F 26 33,F 33 35,F 35 36]⟩,⟨36044800,[T 0 8],[F 0 27,F 27 34,F 34 36,F 36 37]⟩,⟨39321600,[T 0 9],[F 0 28,F 28 35,F 35 37,F 37 38]⟩]
def p199 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[F 9 16,F 16 21,F 21 22,F 22 23]⟩,⟨13107200,[],[F 5 17,F 17 23,F 23 25,F 25 26]⟩,⟨16384000,[],[F 2 17,F 17 25,F 25 28]⟩,⟨19660800,[],[F 0 18,F 18 27,F 27 29,F 29 30]⟩,⟨22937600,[T 0 2],[F 0 21,F 21 29,F 29 31,F 31 32]⟩,⟨26214400,[T 0 3],[F 0 22,F 22 30,F 30 32,F 32 33]⟩,⟨29491200,[T 0 5],[F 0 24,F 24 32,F 32 34,F 34 35]⟩,⟨32768000,[T 0 6],[F 0 25,F 25 33,F 33 35,F 35 36]⟩,⟨36044800,[T 0 7],[F 0 26,F 26 34,F 34 36,F 36 37]⟩,⟨39321600,[T 0 8],[F 0 27,F 27 35,F 35 37,F 37 38]⟩]
def p200 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[F 11 14,F 14 18,F 18 20,F 20 21]⟩,⟨13107200,[],[F 6 14,F 14 21,F 21 24,F 24 25]⟩,⟨16384000,[],[F 3 15,F 15 24,F 24 27,F 27 28]⟩,⟨19660800,[],[F 1 16,F 16 26,F 26 29,F 29 30]⟩,⟨22937600,[T 0 1],[F 0 18,F 18 27,F 27 30,F 30 31,F 31 32]⟩,⟨26214400,[T 0 2],[F 0 21,F 21 29,F 29 32,F 32 33]⟩,⟨29491200,[T 0 4],[F 0 22,F 22 31,F 31 34,F 34 35]⟩,⟨32768000,[T 0 5],[F 0 24,F 24 32,F 32 35,F 35 36]⟩,⟨36044800,[T 0 6],[F 0 25,F 25 33,F 33 36,F 36 37]⟩,⟨39321600,[T 0 7],[F 0 26,F 26 34,F 34 37,F 37 38]⟩]
def p201 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[F 15 16,F 16 17,F 17 18]⟩,⟨13107200,[],[F 8 12,F 12 18,F 18 22,F 22 24]⟩,⟨16384000,[],[F 5 14,F 14 22,F 22 26,F 26 27]⟩,⟨19660800,[],[F 2 13,F 13 23,F 23 27,F 27 29,F 29 30]⟩,⟨22937600,[],[F 0 14,F 14 25,F 25 29,F 29 31]⟩,⟨26214400,[⟨⟨0,2⟩,false,22937600⟩],[F 0 18,F 18 28,F 28 31,F 31 33]⟩,⟨29491200,[⟨⟨0,3⟩,false,26214400⟩],[F 0 21,F 21 30,F 30 33,F 33 34]⟩,⟨32768000,[T 0 4],[F 0 22,F 22 31,F 31 34,F 34 35,F 35 36]⟩,⟨36044800,[T 0 5],[F 0 24,F 24 33,F 33 36,F 36 37]⟩,⟨39321600,[T 0 6],[F 0 25,F 25 34,F 34 37,F 37 38]⟩]
def p202 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[F 10 11,F 11 14,F 14 18,F 18 21,F 21 22,F 22 23]⟩,⟨16384000,[],[F 6 9,F 9 17,F 17 23,F 23 25,F 25 26,F 26 27]⟩,⟨19660800,[],[F 3 7,F 7 18,F 18 25,F 25 28,F 28 29]⟩,⟨22937600,[],[F 1 10,F 10 22,F 22 28,F 28 30,F 30 31]⟩,⟨26214400,[⟨⟨0,1⟩,false,22937600⟩],[F 0 14,F 14 26,F 26 30,F 30 32,F 32 33]⟩,⟨29491200,[⟨⟨0,2⟩,false,26214400⟩],[F 0 18,F 18 28,F 28 32,F 32 34]⟩,⟨32768000,[T 0 3],[F 0 20,F 20 30,F 30 34,F 34 35,F 35 36]⟩,⟨36044800,[T 0 4],[F 0 22,F 22 32,F 32 35,F 35 36,F 36 37]⟩,⟨39321600,[T 0 5],[F 0 23,F 23 33,F 33 36,F 36 37,F 37 38]⟩]
def p203 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[F 14 15,F 15 16,F 16 17,F 17 18,F 18 19,F 19 20,F 20 21]⟩,⟨16384000,[],[F 8 10,F 10 15,F 15 20,F 20 23,F 23 25,F 25 26]⟩,⟨19660800,[],[F 5 9,F 9 17,F 17 23,F 23 26,F 26 28]⟩,⟨22937600,[],[F 2 3,F 3 11,F 11 21,F 21 27,F 27 29,F 29 30,F 30 31]⟩,⟨26214400,[],[F 1 11,F 11 23,F 23 29,F 29 31,F 31 32]⟩,⟨29491200,[⟨⟨0,1⟩,false,26214400⟩],[F 0 14,F 14 26,F 26 31,F 31 33,F 33 34]⟩,⟨32768000,[⟨⟨0,2⟩,false,29491200⟩],[F 0 17,F 17 28,F 28 33,F 33 35]⟩,⟨36044800,[⟨⟨0,3⟩,false,32768000⟩],[F 0 20,F 20 30,F 30 34,F 34 36,F 36 37]⟩,⟨39321600,[⟨⟨0,4⟩,false,36044800⟩],[F 0 21,F 21 31,F 31 35,F 35 37,F 37 38]⟩]
def p204 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[F 11 12,F 12 14,F 14 17,F 17 20,F 20 22,F 22 23,F 23 24]⟩,⟨19660800,[],[F 7 10,F 10 16,F 16 21,F 21 24,F 24 26,F 26 27,F 27 28]⟩,⟨22937600,[],[F 4 7,F 7 15,F 15 22,F 22 26,F 26 28,F 28 29,F 29 30]⟩,⟨26214400,[],[F 2 7,F 7 18,F 18 26,F 26 30,F 30 31,F 31 32]⟩,⟨29491200,[],[F 0 5,F 5 18,F 18 27,F 27 31,F 31 33,F 33 34]⟩,⟨32768000,[⟨⟨0,1⟩,false,29491200⟩],[F 0 13,F 13 25,F 25 31,F 31 34,F 34 35]⟩,⟨36044800,[⟨⟨0,2⟩,false,32768000⟩],[F 0 16,F 16 28,F 28 33,F 33 35,F 35 36,F 36 37]⟩,⟨39321600,[⟨⟨0,3⟩,false,36044800⟩],[F 0 19,F 19 30,F 30 35,F 35 37,F 37 38]⟩]
def p205 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[F 15 16,F 16 17,F 17 18,F 18 19,F 19 20,F 20 21,F 21 22]⟩,⟨19660800,[],[F 9 10,F 10 12,F 12 16,F 16 20,F 20 23,F 23 25,F 25 26,F 26 27]⟩,⟨22937600,[],[F 6 8,F 8 13,F 13 19,F 19 24,F 24 27,F 27 28,F 28 29]⟩,⟨26214400,[],[F 4 8,F 8 16,F 16 23,F 23 28,F 28 30,F 30 31,F 31 32]⟩,⟨29491200,[],[F 2 7,F 7 17,F 17 25,F 25 30,F 30 32,F 32 33]⟩,⟨32768000,[],[F 0 5,F 5 17,F 17 26,F 26 31,F 31 33,F 33 34,F 34 35]⟩,⟨36044800,[⟨⟨0,1⟩,false,32768000⟩],[F 0 11,F 11 24,F 24 31,F 31 34,F 34 36]⟩,⟨39321600,[⟨⟨0,2⟩,false,36044800⟩],[F 0 15,F 15 27,F 27 33,F 33 36,F 36 37,F 37 38]⟩]
def p206 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[F 12 13,F 13 14,F 14 16,F 16 18,F 18 20,F 20 22,F 22 23,F 23 24,F 24 25]⟩,⟨22937600,[],[F 8 9,F 9 11,F 11 15,F 15 19,F 19 23,F 23 26,F 26 27,F 27 28]⟩,⟨26214400,[],[F 6 9,F 9 14,F 14 20,F 20 25,F 25 28,F 28 30,F 30 31]⟩,⟨29491200,[],[F 3 4,F 4 8,F 8 16,F 16 23,F 23 28,F 28 31,F 31 32,F 32 33]⟩,⟨32768000,[],[F 2 6,F 6 15,F 15 24,F 24 29,F 29 32,F 32 34,F 34 35]⟩,⟨36044800,[],[F 0 2,F 2 11,F 11 22,F 22 29,F 29 33,F 33 35,F 35 36]⟩,⟨39321600,[],[F 0 9,F 9 21,F 21 29,F 29 34,F 34 36,F 36 37]⟩]
def p207 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[F 18 19,F 19 20,F 20 21]⟩,⟨22937600,[],[F 11 12,F 12 13,F 13 15,F 15 17,F 17 20,F 20 22,F 22 24,F 24 25,F 25 26,F 26 27]⟩,⟨26214400,[],[F 8 9,F 9 11,F 11 14,F 14 18,F 18 22,F 22 25,F 25 27,F 27 29,F 29 30]⟩,⟨29491200,[],[F 6 8,F 8 12,F 12 18,F 18 23,F 23 27,F 27 30,F 30 31,F 31 32]⟩,⟨32768000,[],[F 4 7,F 7 13,F 13 20,F 20 26,F 26 30,F 30 32,F 32 33,F 33 34]⟩,⟨36044800,[],[F 2 4,F 4 10,F 10 19,F 19 26,F 26 31,F 31 33,F 33 35,F 35 36]⟩,⟨39321600,[],[F 1 5,F 5 14,F 14 23,F 23 30,F 30 34,F 34 36,F 36 37]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowsG12 : ∀ j : Fin 16, GoodRow grid table 15 11 (192 + j.val)
  | ⟨0, _⟩ => checked_row grid table 15 11 192 ⟨1310720000,⟨1307100000,1310720000⟩,⟨-96480000,60000⟩,⟨-63690300,-27581600⟩,⟨-174706200,-143117500⟩,⟨-55512000,-23936100⟩,⟨0,0⟩⟩ rfl p192 (by decide +kernel)
  | ⟨1, _⟩ => checked_row grid table 15 11 193 ⟨1310720000,⟨1296460000,1307220000⟩,⟨-192380000,-96360000⟩,⟨-71712000,-34819700⟩,⟨-175343400,-144235300⟩,⟨-51372900,-20276800⟩,⟨0,0⟩⟩ rfl p193 (by decide +kernel)
  | ⟨2, _⟩ => checked_row grid table 15 11 194 ⟨1310720000,⟨1278800000,1296580000⟩,⟨-287240000,-192260000⟩,⟨-79563600,-41975000⟩,⟨-175875300,-145265700⟩,⟨-47201400,-16606000⟩,⟨0,0⟩⟩ rfl p194 (by decide +kernel)
  | ⟨3, _⟩ => checked_row grid table 15 11 195 ⟨1310720000,⟨1254220000,1278920000⟩,⟨-380540000,-287120000⟩,⟨-87223500,-49026800⟩,⟨-176301900,-146206400⟩,⟨-43000200,-12923700⟩,⟨0,0⟩⟩ rfl p195 (by decide +kernel)
  | ⟨4, _⟩ => checked_row grid table 15 11 196 ⟨1310720000,⟨1222820000,1254340000⟩,⟨-471780000,-380420000⟩,⟨-94672800,-55961300⟩,⟨-176620500,-147062000⟩,⟨-38777400,-9234500⟩,⟨0,0⟩⟩ rfl p196 (by decide +kernel)
  | ⟨5, _⟩ => checked_row grid table 15 11 197 ⟨1310720000,⟨1184800000,1222940000⟩,⟨-560460000,-471660000⟩,⟨-101895300,-62762400⟩,⟨-176833800,-147827900⟩,⟨-34527600,-5540700⟩,⟨0,0⟩⟩ rfl p197 (by decide +kernel)
  | ⟨6, _⟩ => checked_row grid table 15 11 198 ⟨1310720000,⟨1140380000,1184920000⟩,⟨-646100000,-560340000⟩,⟨-108869400,-69409400⟩,⟨-176941800,-148506400⟩,⟨-30258900,-1842300⟩,⟨0,0⟩⟩ rfl p198 (by decide +kernel)
  | ⟨7, _⟩ => checked_row grid table 15 11 199 ⟨1310720000,⟨1089760000,1140500000⟩,⟨-728240000,-645980000⟩,⟨-115584300,-75890800⟩,⟨-176947200,-149092900⟩,⟨-25971300,2178900⟩,⟨0,0⟩⟩ rfl p199 (by decide +kernel)
  | ⟨8, _⟩ => checked_row grid table 15 11 200 ⟨1310720000,⟨1033240000,1089880000⟩,⟨-806440000,-728120000⟩,⟨-122018400,-82190500⟩,⟨-176947200,-149592000⟩,⟨-21667500,6520500⟩,⟨0,0⟩⟩ rfl p200 (by decide +kernel)
  | ⟨9, _⟩ => checked_row grid table 15 11 201 ⟨1310720000,⟨971100000,1033360000⟩,⟨-880280000,-806320000⟩,⟨-128160900,-88290100⟩,⟨-176947200,-149999100⟩,⟨-17350200,10856700⟩,⟨0,0⟩⟩ rfl p201 (by decide +kernel)
  | ⟨10, _⟩ => checked_row grid table 15 11 202 ⟨1310720000,⟨903720000,971220000⟩,⟨-949340000,-880160000⟩,⟨-133992900,-94178100⟩,⟨-176947200,-150169300⟩,⟨-13024800,15187500⟩,⟨0,0⟩⟩ rfl p202 (by decide +kernel)
  | ⟨11, _⟩ => checked_row grid table 15 11 203 ⟨1310720000,⟨831440000,903840000⟩,⟨-1013260000,-949220000⟩,⟨-139503600,-99840700⟩,⟨-176947200,-149805900⟩,⟨-8688600,19510200⟩,⟨0,0⟩⟩ rfl p203 (by decide +kernel)
  | ⟨12, _⟩ => checked_row grid table 15 11 204 ⟨1310720000,⟨754660000,831560000⟩,⟨-1071680000,-1013140000⟩,⟨-144676800,-105259500⟩,⟨-176947200,-149352800⟩,⟨-4349700,23819400⟩,⟨0,0⟩⟩ rfl p204 (by decide +kernel)
  | ⟨13, _⟩ => checked_row grid table 15 11 205 ⟨1310720000,⟨673780000,754780000⟩,⟨-1124300000,-1071560000⟩,⟨-149501700,-110427600⟩,⟨-176947200,-148810000⟩,⟨-8100,28115100⟩,⟨0,0⟩⟩ rfl p205 (by decide +kernel)
  | ⟨14, _⟩ => checked_row grid table 15 11 206 ⟨1310720000,⟨589240000,673900000⟩,⟨-1170820000,-1124180000⟩,⟨-153967500,-115328900⟩,⟨-176901300,-148177500⟩,⟨3691500,32394600⟩,⟨0,0⟩⟩ rfl p206 (by decide +kernel)
  | ⟨15, _⟩ => checked_row grid table 15 11 207 ⟨1310720000,⟨501520000,589360000⟩,⟨-1211000000,-1170700000⟩,⟨-158060700,-119949600⟩,⟨-176742000,-147457600⟩,⟨7387600,36655200⟩,⟨0,0⟩⟩ rfl p207 (by decide +kernel)
  | ⟨_ + 16, h⟩ => absurd h (by omega)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
theorem boundsG12 : ∀ j : Fin 16, ∀ k : Fin 64, mass k (192 + j.val) ≤ table.lower (192 + j.val) (projectionRange grid (192 + j.val) (k.val*4) 4) (2*grid.cap) table.bins := by decide +kernel

def p208 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[F 16 17,F 17 18,F 18 19,F 19 20,F 20 21,F 21 22,F 22 23,F 23 24,F 24 25]⟩,⟨26214400,[],[F 11 12,F 12 13,F 13 15,F 15 17,F 17 20,F 20 23,F 23 25,F 25 27,F 27 28,F 28 29]⟩,⟨29491200,[],[F 8 9,F 9 10,F 10 12,F 12 15,F 15 19,F 19 23,F 23 26,F 26 28,F 28 30,F 30 31]⟩,⟨32768000,[],[F 6 7,F 7 9,F 9 13,F 13 18,F 18 23,F 23 27,F 27 30,F 30 32,F 32 33]⟩,⟨36044800,[],[F 4 5,F 5 7,F 7 11,F 11 17,F 17 23,F 23 28,F 28 31,F 31 33,F 33 34,F 34 35]⟩,⟨39321600,[],[F 3 5,F 5 10,F 10 17,F 17 24,F 24 30,F 30 33,F 33 35,F 35 36,F 36 37]⟩]
def p209 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[F 15 16,F 16 17,F 17 18,F 18 19,F 19 21,F 21 23,F 23 24,F 24 25,F 25 26,F 26 27]⟩,⟨29491200,[],[F 12 13,F 13 14,F 14 16,F 16 18,F 18 21,F 21 24,F 24 26,F 26 28,F 28 29,F 29 30]⟩,⟨32768000,[],[F 10 11,F 11 13,F 13 16,F 16 20,F 20 24,F 24 27,F 27 29,F 29 31,F 31 32,F 32 33]⟩,⟨36044800,[],[F 8 9,F 9 11,F 11 14,F 14 19,F 19 24,F 24 28,F 28 31,F 31 33,F 33 34,F 34 35]⟩,⟨39321600,[],[F 6 7,F 7 9,F 9 13,F 13 18,F 18 24,F 24 29,F 29 32,F 32 34,F 34 35,F 35 36]⟩]
def p210 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[F 21 22,F 22 23,F 23 24]⟩,⟨29491200,[],[F 16 17,F 17 18,F 18 19,F 19 21,F 21 23,F 23 25,F 25 26,F 26 27,F 27 28,F 28 29]⟩,⟨32768000,[],[F 13 14,F 14 15,F 15 17,F 17 19,F 19 22,F 22 25,F 25 27,F 27 29,F 29 30,F 30 31,F 31 32]⟩,⟨36044800,[],[F 11 12,F 12 13,F 13 15,F 15 18,F 18 22,F 22 26,F 26 29,F 29 31,F 31 32,F 32 33,F 33 34]⟩,⟨39321600,[],[F 10 11,F 11 13,F 13 16,F 16 20,F 20 25,F 25 29,F 29 32,F 32 34,F 34 35,F 35 36]⟩]
def p211 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[],[F 20 21,F 21 22,F 22 23,F 23 24,F 24 25,F 25 26,F 26 27]⟩,⟨32768000,[],[F 17 18,F 18 19,F 19 20,F 20 22,F 22 24,F 24 26,F 26 28,F 28 29,F 29 30,F 30 31]⟩,⟨36044800,[],[F 15 16,F 16 17,F 17 19,F 19 21,F 21 24,F 24 27,F 27 29,F 29 31,F 31 32,F 32 33]⟩,⟨39321600,[],[F 13 14,F 14 15,F 15 17,F 17 20,F 20 23,F 23 26,F 26 29,F 29 31,F 31 33,F 33 34,F 34 35]⟩]
def p212 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[],[]⟩,⟨32768000,[],[F 20 21,F 21 22,F 22 23,F 23 24,F 24 25,F 25 26,F 26 27,F 27 28,F 28 29]⟩,⟨36044800,[],[F 18 19,F 19 20,F 20 21,F 21 23,F 23 25,F 25 27,F 27 29,F 29 30,F 30 31,F 31 32]⟩,⟨39321600,[],[F 16 17,F 17 18,F 18 20,F 20 22,F 22 25,F 25 28,F 28 30,F 30 32,F 32 33,F 33 34]⟩]
def p213 : Array SexticBands.Piece := #[⟨3276800,[],[]⟩,⟨6553600,[],[]⟩,⟨9830400,[],[]⟩,⟨13107200,[],[]⟩,⟨16384000,[],[]⟩,⟨19660800,[],[]⟩,⟨22937600,[],[]⟩,⟨26214400,[],[]⟩,⟨29491200,[],[]⟩,⟨32768000,[],[]⟩,⟨36044800,[],[F 21 22,F 22 23,F 23 24,F 24 25,F 25 26,F 26 27,F 27 28,F 28 29,F 29 30,F 30 31]⟩,⟨39321600,[],[F 19 20,F 20 21,F 21 22,F 22 24,F 24 26,F 26 28,F 28 30,F 30 31,F 31 32,F 32 33]⟩]
def p214 : Array SexticBands.Piece := #[⟨3276800,[T 0 5],[T 0 5]⟩,⟨6553600,[T 0 5],[T 0 5]⟩,⟨9830400,[T 0 5],[T 0 5]⟩,⟨13107200,[T 0 5],[T 0 6]⟩,⟨16384000,[T 0 5],[T 0 6]⟩,⟨19660800,[T 0 5],[T 0 6]⟩,⟨22937600,[T 0 5],[T 0 6]⟩,⟨26214400,[T 0 5],[T 0 6]⟩,⟨29491200,[T 0 5],[T 0 6]⟩,⟨32768000,[T 0 5],[T 0 6]⟩,⟨36044800,[T 0 5],[T 0 6]⟩,⟨39321600,[T 0 5],[T 0 6,F 24 25,F 25 26,F 26 27,F 27 28,F 28 29,F 29 30,F 30 31]⟩]
def p215 : Array SexticBands.Piece := #[⟨3276800,[T 0 8,T 8 9],[T 0 8,T 8 9]⟩,⟨6553600,[T 0 8],[T 0 9]⟩,⟨9830400,[T 0 8],[T 0 9]⟩,⟨13107200,[T 0 8],[T 0 9]⟩,⟨16384000,[T 0 8],[T 0 10]⟩,⟨19660800,[T 0 8],[T 0 10]⟩,⟨22937600,[T 0 8],[T 0 10]⟩,⟨26214400,[T 0 8],[T 0 10]⟩,⟨29491200,[T 0 8],[T 0 10]⟩,⟨32768000,[T 0 8],[T 0 11]⟩,⟨36044800,[T 0 8],[T 0 11]⟩,⟨39321600,[T 0 8],[T 0 11]⟩]
def p216 : Array SexticBands.Piece := #[⟨3276800,[T 0 10,T 10 11],[T 0 10,T 10 11,T 11 12]⟩,⟨6553600,[T 0 10],[T 0 11,T 11 12]⟩,⟨9830400,[T 0 10],[T 0 12]⟩,⟨13107200,[T 0 10],[T 0 12]⟩,⟨16384000,[T 0 10],[T 0 13]⟩,⟨19660800,[T 0 10],[T 0 13]⟩,⟨22937600,[T 0 10],[T 0 13]⟩,⟨26214400,[T 0 10],[T 0 14]⟩,⟨29491200,[T 0 10],[T 0 14]⟩,⟨32768000,[T 0 10],[T 0 14]⟩,⟨36044800,[T 0 10],[T 0 14]⟩,⟨39321600,[T 0 10],[T 0 15]⟩]
def p217 : Array SexticBands.Piece := #[⟨3276800,[T 0 12,T 12 13],[T 0 12,T 12 13,T 13 14]⟩,⟨6553600,[T 0 12],[T 0 14]⟩,⟨9830400,[T 0 12],[T 0 14]⟩,⟨13107200,[T 0 12],[T 0 15]⟩,⟨16384000,[T 0 12],[T 0 15]⟩,⟨19660800,[T 0 12],[T 0 16]⟩,⟨22937600,[T 0 12],[T 0 16]⟩,⟨26214400,[T 0 12],[T 0 16]⟩,⟨29491200,[T 0 12],[T 0 17]⟩,⟨32768000,[T 0 12],[T 0 17]⟩,⟨36044800,[T 0 12],[T 0 17]⟩,⟨39321600,[T 0 12],[T 0 18]⟩]
def p218 : Array SexticBands.Piece := #[⟨3276800,[T 0 14,T 14 15],[T 0 14,T 14 15,T 15 16]⟩,⟨6553600,[T 0 14],[T 0 15,T 15 16]⟩,⟨9830400,[T 0 14],[T 0 16]⟩,⟨13107200,[T 0 14],[T 0 17]⟩,⟨16384000,[T 0 14],[T 0 17]⟩,⟨19660800,[T 0 14],[T 0 18]⟩,⟨22937600,[T 0 14],[T 0 18]⟩,⟨26214400,[T 0 14],[T 0 19]⟩,⟨29491200,[T 0 14],[T 0 19]⟩,⟨32768000,[T 0 14],[T 0 20]⟩,⟨36044800,[T 0 14],[T 0 20]⟩,⟨39321600,[T 0 14],[T 0 20]⟩]
def p219 : Array SexticBands.Piece := #[⟨3276800,[T 0 15,T 15 16,T 16 17],[T 0 15,T 15 17]⟩,⟨6553600,[T 0 15,T 15 16],[T 0 17,T 17 18]⟩,⟨9830400,[T 0 15],[T 0 18]⟩,⟨13107200,[T 0 15],[T 0 19]⟩,⟨16384000,[T 0 15],[T 0 19]⟩,⟨19660800,[T 0 15],[T 0 20]⟩,⟨22937600,[T 0 15],[T 0 20]⟩,⟨26214400,[T 0 15],[T 0 21]⟩,⟨29491200,[T 0 15],[T 0 21]⟩,⟨32768000,[T 0 15],[T 0 22]⟩,⟨36044800,[T 0 15],[T 0 22]⟩,⟨39321600,[T 0 15],[T 0 23]⟩]
def p220 : Array SexticBands.Piece := #[⟨3276800,[T 0 17,T 17 18],[T 0 17,T 17 18,T 18 19]⟩,⟨6553600,[T 0 17],[T 0 19]⟩,⟨9830400,[T 0 17],[T 0 20]⟩,⟨13107200,[T 0 17],[T 0 20]⟩,⟨16384000,[T 0 17],[T 0 21]⟩,⟨19660800,[T 0 17],[T 0 22]⟩,⟨22937600,[T 0 17],[T 0 22]⟩,⟨26214400,[T 0 17],[T 0 23]⟩,⟨29491200,[T 0 17],[T 0 23]⟩,⟨32768000,[T 0 17],[T 0 24]⟩,⟨36044800,[T 0 17],[T 0 24]⟩,⟨39321600,[T 0 17,T 17 18,T 18 19,T 19 20],[T 0 25]⟩]
def p221 : Array SexticBands.Piece := #[⟨3276800,[T 0 18,T 18 19],[T 0 18,T 18 20]⟩,⟨6553600,[T 0 18],[T 0 20,T 20 21]⟩,⟨9830400,[T 0 18],[T 0 21]⟩,⟨13107200,[T 0 18],[T 0 22]⟩,⟨16384000,[T 0 18],[T 0 23]⟩,⟨19660800,[T 0 18],[T 0 23]⟩,⟨22937600,[T 0 18],[T 0 24]⟩,⟨26214400,[T 0 18],[T 0 25]⟩,⟨29491200,[T 0 18],[T 0 25]⟩,⟨32768000,[T 0 18],[T 0 26]⟩,⟨36044800,[T 0 18,T 18 19,T 19 20],[T 0 26]⟩,⟨39321600,[T 0 18,T 18 20,T 20 21,T 21 22],[T 0 27]⟩]
def p222 : Array SexticBands.Piece := #[⟨3276800,[T 0 18,T 18 20,T 20 21],[T 0 18,T 18 21]⟩,⟨6553600,[T 0 18,T 18 19,T 19 20],[T 0 21,T 21 22]⟩,⟨9830400,[T 0 18],[T 0 22,T 22 23]⟩,⟨13107200,[T 0 18],[T 0 23]⟩,⟨16384000,[T 0 18],[T 0 24]⟩,⟨19660800,[T 0 18],[T 0 25]⟩,⟨22937600,[T 0 18],[T 0 25]⟩,⟨26214400,[T 0 18],[T 0 26]⟩,⟨29491200,[T 0 18],[T 0 27]⟩,⟨32768000,[T 0 18,T 18 19,T 19 20],[T 0 27]⟩,⟨36044800,[T 0 18,T 18 20,T 20 21,T 21 22],[T 0 28]⟩,⟨39321600,[T 0 18,T 18 21,T 21 22,T 22 23,T 23 24],[T 0 28]⟩]
def p223 : Array SexticBands.Piece := #[⟨3276800,[T 0 19,T 19 21,T 21 22],[T 0 19,T 19 22,T 22 23]⟩,⟨6553600,[T 0 19,T 19 20,T 20 21],[T 0 22,T 22 23]⟩,⟨9830400,[T 0 19],[T 0 23,T 23 24]⟩,⟨13107200,[T 0 19],[T 0 24,T 24 25]⟩,⟨16384000,[T 0 19],[T 0 25]⟩,⟨19660800,[T 0 19],[T 0 26]⟩,⟨22937600,[T 0 19],[T 0 27]⟩,⟨26214400,[T 0 19],[T 0 27]⟩,⟨29491200,[T 0 19],[T 0 28]⟩,⟨32768000,[T 0 19,T 19 20,T 20 21,T 21 22],[T 0 29]⟩,⟨36044800,[T 0 19,T 19 21,T 21 22,T 22 23,T 23 24],[T 0 29]⟩,⟨39321600,[T 0 19,T 19 22,T 22 24,T 24 25,T 25 26],[T 0 30]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowsG13 : ∀ j : Fin 16, GoodRow grid table 15 11 (208 + j.val)
  | ⟨0, _⟩ => checked_row grid table 15 11 208 ⟨1310720000,⟨411080000,501640000⟩,⟨-1244620000,-1210880000⟩,⟨-161773200,-124285100⟩,⟨-176474700,-146645700⟩,⟨11081400,40891500⟩,⟨0,0⟩⟩ rfl p208 (by decide +kernel)
  | ⟨1, _⟩ => checked_row grid table 15 11 209 ⟨1310720000,⟨318400000,411200000⟩,⟨-1271480000,-1244500000⟩,⟨-165096900,-128319300⟩,⟨-176102100,-145746400⟩,⟨14766000,45103500⟩,⟨0,0⟩⟩ rfl p209 (by decide +kernel)
  | ⟨2, _⟩ => checked_row grid table 15 11 210 ⟨1310720000,⟨224020000,318520000⟩,⟨-1291480000,-1271360000⟩,⟨-168023700,-132045300⟩,⟨-175624200,-144759700⟩,⟨18443700,49291200⟩,⟨0,0⟩⟩ rfl p210 (by decide +kernel)
  | ⟨3, _⟩ => checked_row grid table 15 11 211 ⟨1310720000,⟨128400000,224140000⟩,⟨-1304460000,-1291360000⟩,⟨-170545500,-135451600⟩,⟨-175038300,-143685600⟩,⟨22109900,53446500⟩,⟨0,0⟩⟩ rfl p211 (by decide +kernel)
  | ⟨4, _⟩ => checked_row grid table 15 11 212 ⟨1310720000,⟨32100000,128520000⟩,⟨-1310380000,-1304340000⟩,⟨-172654200,-138533600⟩,⟨-174349800,-142526400⟩,⟨25762300,57569400⟩,⟨0,0⟩⟩ rfl p212 (by decide +kernel)
  | ⟨5, _⟩ => checked_row grid table 15 11 213 ⟨1310720000,⟨-64360000,32220000⟩,⟨-1310720000,-1309080000⟩,⟨-174349800,-141279800⟩,⟨-173553300,-141279800⟩,⟨29398600,61657200⟩,⟨0,0⟩⟩ rfl p213 (by decide +kernel)
  | ⟨6, _⟩ => checked_row grid table 15 11 214 ⟨1310720000,⟨-160500000,-64240000⟩,⟨-1309200000,-1300800000⟩,⟨-175624200,-143685600⟩,⟨-172654200,-139948100⟩,⟨33018800,65709900⟩,⟨0,0⟩⟩ rfl p214 (by decide +kernel)
  | ⟨7, _⟩ => checked_row grid table 15 11 215 ⟨1310720000,⟨-255760000,-160380000⟩,⟨-1300920000,-1285460000⟩,⟨-176474700,-145746400⟩,⟨-171649800,-138533600⟩,⟨36616000,69722100⟩,⟨0,0⟩⟩ rfl p215 (by decide +kernel)
  | ⟨8, _⟩ => checked_row grid table 15 11 216 ⟨1310720000,⟨-349640000,-255640000⟩,⟨-1285580000,-1263180000⟩,⟨-176901300,-147457600⟩,⟨-170545500,-137034000⟩,⟨40194800,73693800⟩,⟨0,0⟩⟩ rfl p216 (by decide +kernel)
  | ⟨9, _⟩ => checked_row grid table 15 11 217 ⟨1310720000,⟨-441620000,-349520000⟩,⟨-1263300000,-1234040000⟩,⟨-176947200,-148810000⟩,⟨-169335900,-135451600⟩,⟨43748300,77619600⟩,⟨0,0⟩⟩ rfl p217 (by decide +kernel)
  | ⟨10, _⟩ => checked_row grid table 15 11 218 ⟨1310720000,⟨-531200000,-441500000⟩,⟨-1234160000,-1198200000⟩,⟨-176947200,-149805900⟩,⟨-168023700,-133788700⟩,⟨47274200,81496800⟩,⟨0,0⟩⟩ rfl p218 (by decide +kernel)
  | ⟨11, _⟩ => checked_row grid table 15 11 219 ⟨1310720000,⟨-617920000,-531080000⟩,⟨-1198320000,-1155880000⟩,⟨-176947200,-149592000⟩,⟨-166611600,-132045300⟩,⟨50772500,85328100⟩,⟨0,0⟩⟩ rfl p219 (by decide +kernel)
  | ⟨12, _⟩ => checked_row grid table 15 11 220 ⟨1310720000,⟨-701280000,-617800000⟩,⟨-1156000000,-1107300000⟩,⟨-176947200,-148506400⟩,⟨-165096900,-130221400⟩,⟨54240900,89105400⟩,⟨0,0⟩⟩ rfl p220 (by decide +kernel)
  | ⟨13, _⟩ => checked_row grid table 15 11 221 ⟨1310720000,⟨-780840000,-701160000⟩,⟨-1107420000,-1052720000⟩,⟨-176833800,-147062000⟩,⟨-163485000,-128319300⟩,⟨57674800,92831400⟩,⟨0,0⟩⟩ rfl p221 (by decide +kernel)
  | ⟨14, _⟩ => checked_row grid table 15 11 222 ⟨1310720000,⟨-856180000,-780720000⟩,⟨-1052840000,-992420000⟩,⟨-176301900,-145265700⟩,⟨-161773200,-126339000⟩,⟨61074200,96500700⟩,⟨0,0⟩⟩ rfl p222 (by decide +kernel)
  | ⟨15, _⟩ => checked_row grid table 15 11 223 ⟨1310720000,⟨-926860000,-856060000⟩,⟨-992540000,-926740000⟩,⟨-175343400,-143117500⟩,⟨-159964200,-124285100⟩,⟨64439100,100110600⟩,⟨0,0⟩⟩ rfl p223 (by decide +kernel)
  | ⟨_ + 16, h⟩ => absurd h (by omega)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
theorem boundsG13 : ∀ j : Fin 16, ∀ k : Fin 64, mass k (208 + j.val) ≤ table.lower (208 + j.val) (projectionRange grid (208 + j.val) (k.val*4) 4) (2*grid.cap) table.bins := by decide +kernel

def p224 : Array SexticBands.Piece := #[⟨3276800,[T 0 20,T 20 22,T 22 23],[T 0 20,T 20 23,T 23 24]⟩,⟨6553600,[T 0 20,T 20 21,T 21 22],[T 0 23,T 23 24,T 24 25]⟩,⟨9830400,[T 0 20],[T 0 24,T 24 25]⟩,⟨13107200,[T 0 20],[T 0 25,T 25 26]⟩,⟨16384000,[T 0 20],[T 0 26]⟩,⟨19660800,[T 0 20],[T 0 27]⟩,⟨22937600,[T 0 20],[T 0 28]⟩,⟨26214400,[T 0 20],[T 0 29]⟩,⟨29491200,[T 0 20],[T 0 29]⟩,⟨32768000,[T 0 20,T 20 21,T 21 22,T 22 23],[T 0 30]⟩,⟨36044800,[T 0 20,T 20 22,T 22 24,T 24 25],[T 0 31]⟩,⟨39321600,[T 0 20,T 20 23,T 23 25,T 25 26,T 26 27],[T 0 31]⟩]
def p225 : Array SexticBands.Piece := #[⟨3276800,[T 0 20,T 20 23,T 23 24],[T 0 20,T 20 24,T 24 25]⟩,⟨6553600,[T 0 20,T 20 22,T 22 23],[T 0 23,T 23 25,T 25 26]⟩,⟨9830400,[T 0 20,T 20 21],[T 0 25,T 25 26]⟩,⟨13107200,[T 0 20],[T 0 26,T 26 27]⟩,⟨16384000,[T 0 20],[T 0 27,T 27 28]⟩,⟨19660800,[T 0 20],[T 0 28]⟩,⟨22937600,[T 0 20],[T 0 29]⟩,⟨26214400,[T 0 20],[T 0 30]⟩,⟨29491200,[T 0 20,T 20 21],[T 0 30]⟩,⟨32768000,[T 0 20,T 20 22,T 22 23,T 23 24],[T 0 31]⟩,⟨36044800,[T 0 20,T 20 23,T 23 25,T 25 26],[T 0 32]⟩,⟨39321600,[T 0 21,T 21 24,T 24 26,T 26 27],[T 0 32]⟩]
def p226 : Array SexticBands.Piece := #[⟨3276800,[T 0 21,T 21 24,T 24 25],[T 0 21,T 21 25,T 25 26]⟩,⟨6553600,[T 0 21,T 21 23,T 23 24],[T 0 24,T 24 26,T 26 27]⟩,⟨9830400,[T 0 21,T 21 22],[T 0 25,T 25 27,T 27 28]⟩,⟨13107200,[T 0 21],[T 0 27,T 27 28]⟩,⟨16384000,[T 0 21],[T 0 28,T 28 29]⟩,⟨19660800,[T 0 21],[T 0 29]⟩,⟨22937600,[T 0 21],[T 0 30]⟩,⟨26214400,[T 0 21],[T 0 31]⟩,⟨29491200,[T 0 21,T 21 22],[T 0 31]⟩,⟨32768000,[T 0 21,T 21 23,T 23 24],[T 0 32]⟩,⟨36044800,[T 0 21,T 21 24,T 24 25,T 25 26],[T 0 33]⟩,⟨39321600,[T 0 22,T 22 25,T 25 27,T 27 28],[T 0 33]⟩]
def p227 : Array SexticBands.Piece := #[⟨3276800,[T 0 21,T 21 25,T 25 26],[T 0 21,T 21 26,T 26 27]⟩,⟨6553600,[T 0 21,T 21 24,T 24 25],[T 0 24,T 24 27,T 27 28]⟩,⟨9830400,[T 0 21,T 21 22,T 22 23],[T 0 26,T 26 28,T 28 29]⟩,⟨13107200,[T 0 21],[T 0 27,T 27 29]⟩,⟨16384000,[T 0 21],[T 0 29,T 29 30]⟩,⟨19660800,[T 0 21],[T 0 30,T 30 31]⟩,⟨22937600,[T 0 21],[T 0 31]⟩,⟨26214400,[T 0 21],[T 0 31,T 31 32]⟩,⟨29491200,[T 0 21,T 21 22,T 22 23],[T 0 32]⟩,⟨32768000,[T 0 21,T 21 23,T 23 24,T 24 25],[T 0 33]⟩,⟨36044800,[T 0 22,T 22 25,T 25 26,T 26 27],[T 0 34]⟩,⟨39321600,[T 0 23,T 23 26,T 26 27,T 27 28],[T 0 34]⟩]
def p228 : Array SexticBands.Piece := #[⟨3276800,[T 0 21,T 21 25,T 25 26,T 26 27],[T 0 21,T 21 26,T 26 28]⟩,⟨6553600,[T 0 21,T 21 24,T 24 25],[T 0 25,T 25 28,T 28 29]⟩,⟨9830400,[T 0 21,T 21 23,T 23 24],[T 0 26,T 26 29,T 29 30]⟩,⟨13107200,[T 0 21],[T 0 28,T 28 30]⟩,⟨16384000,[T 0 21],[T 0 29,T 29 31]⟩,⟨19660800,[T 0 21],[T 0 30,T 30 32]⟩,⟨22937600,[T 0 21],[T 0 31,T 31 32]⟩,⟨26214400,[T 0 21],[T 0 32,T 32 33]⟩,⟨29491200,[T 0 21,T 21 22,T 22 23],[T 0 33,T 33 34]⟩,⟨32768000,[T 0 21,T 21 24,T 24 25],[T 0 34]⟩,⟨36044800,[T 0 23,T 23 26,T 26 27],[T 0 34,T 34 35]⟩,⟨39321600,[T 0 24,T 24 27,T 27 28],[T 0 35]⟩]
def p229 : Array SexticBands.Piece := #[⟨3276800,[T 0 21,T 21 26,T 26 27,T 27 28],[T 0 21,T 21 27,T 27 28,T 28 29]⟩,⟨6553600,[T 0 21,T 21 25,T 25 26],[T 0 25,T 25 29,T 29 30]⟩,⟨9830400,[T 0 21,T 21 23,T 23 24],[T 0 27,T 27 30,T 30 31]⟩,⟨13107200,[T 0 21],[T 0 28,T 28 31]⟩,⟨16384000,[T 0 21],[T 0 29,T 29 32]⟩,⟨19660800,[T 0 21],[T 0 31,T 31 33]⟩,⟨22937600,[T 0 21],[T 0 32,T 32 33,T 33 34]⟩,⟨26214400,[T 0 21],[T 0 32,T 32 34]⟩,⟨29491200,[T 0 21,T 21 23],[T 0 33,T 33 35]⟩,⟨32768000,[T 0 22,T 22 24,T 24 25],[T 0 34,T 34 35]⟩,⟨36044800,[T 0 24,T 24 26,T 26 27],[T 0 35,T 35 36]⟩,⟨39321600,[T 0 25,T 25 27,T 27 28],[T 0 36]⟩]
def p230 : Array SexticBands.Piece := #[⟨3276800,[T 0 21,T 21 27,T 27 28],[T 0 21,T 21 28,T 28 29,T 29 30]⟩,⟨6553600,[T 0 21,T 21 25,T 25 27],[T 0 25,T 25 30,T 30 31]⟩,⟨9830400,[T 0 21,T 21 24,T 24 25],[T 0 27,T 27 31,T 31 32]⟩,⟨13107200,[T 0 21],[T 0 28,T 28 32]⟩,⟨16384000,[T 0 21],[T 0 30,T 30 33]⟩,⟨19660800,[T 0 21],[T 0 31,T 31 33,T 33 34]⟩,⟨22937600,[T 0 21],[T 0 32,T 32 34,T 34 35]⟩,⟨26214400,[T 0 21],[T 0 33,T 33 35]⟩,⟨29491200,[T 0 21,T 21 23],[T 0 34,T 34 36]⟩,⟨32768000,[T 0 23,T 23 25],[T 0 35,T 35 36]⟩,⟨36044800,[T 0 24,T 24 26,T 26 27],[T 0 35,T 35 37]⟩,⟨39321600,[T 0 25,T 25 27,T 27 28],[T 0 36,T 36 37]⟩]
def p231 : Array SexticBands.Piece := #[⟨3276800,[T 0 21,T 21 27,T 27 29],[T 0 21,T 21 28,T 28 30]⟩,⟨6553600,[T 0 21,T 21 26,T 26 27,T 27 28],[T 0 25,T 25 30,T 30 31]⟩,⟨9830400,[T 0 21,T 21 24,T 24 25,T 25 26],[T 0 27,T 27 31,T 31 32]⟩,⟨13107200,[T 0 21,T 21 22,T 22 23],[T 0 28,T 28 32,T 32 33]⟩,⟨16384000,[T 0 21],[T 0 30,T 30 33,T 33 34]⟩,⟨19660800,[T 0 21],[T 0 31,T 31 34,T 34 35]⟩,⟨22937600,[T 0 21],[T 0 32,T 32 35,T 35 36]⟩,⟨26214400,[T 0 21],[T 0 33,T 33 36]⟩,⟨29491200,[T 0 22,T 22 23],[T 0 34,T 34 37]⟩,⟨32768000,[T 0 23,T 23 25],[T 0 35,T 35 37]⟩,⟨36044800,[T 0 25,T 25 26],[T 0 36,T 36 38]⟩,⟨39321600,[T 0 26,T 26 27,T 27 28],[T 0 36,T 36 38,T 38 39]⟩]
def p232 : Array SexticBands.Piece := #[⟨3276800,[T 0 21,T 21 28,T 28 30],[T 0 21,T 21 29,T 29 31]⟩,⟨6553600,[T 0 21,T 21 26,T 26 28],[T 0 25,T 25 31,T 31 32]⟩,⟨9830400,[T 0 21,T 21 25,T 25 26,T 26 27],[T 0 27,T 27 32,T 32 33]⟩,⟨13107200,[T 0 21,T 21 22,T 22 23],[T 0 28,T 28 33,T 33 34]⟩,⟨16384000,[T 0 21],[T 0 30,T 30 34,T 34 35]⟩,⟨19660800,[T 0 21],[T 0 31,T 31 35,T 35 36]⟩,⟨22937600,[T 0 21],[T 0 32,T 32 36]⟩,⟨26214400,[T 0 21],[T 0 33,T 33 37]⟩,⟨29491200,[T 0 22,T 22 23],[T 0 34,T 34 37,T 37 38]⟩,⟨32768000,[T 0 24,T 24 25],[T 0 35,T 35 38]⟩,⟨36044800,[T 0 25,T 25 26],[T 0 36,T 36 39]⟩,⟨39321600,[T 0 26,T 26 27],[T 0 36,T 36 39,T 39 40]⟩]
def p233 : Array SexticBands.Piece := #[⟨3276800,[T 0 20,T 20 28,T 28 30,T 30 31],[T 0 20,T 20 29,T 29 31,T 31 32]⟩,⟨6553600,[T 0 20,T 20 26,T 26 28,T 28 29],[T 0 24,T 24 31,T 31 33]⟩,⟨9830400,[T 0 20,T 20 24,T 24 26,T 26 27],[T 0 26,T 26 32,T 32 34]⟩,⟨13107200,[T 0 20,T 20 22,T 22 23,T 23 24],[T 0 28,T 28 34,T 34 35]⟩,⟨16384000,[T 0 20],[T 0 30,T 30 35,T 35 36]⟩,⟨19660800,[T 0 20],[T 0 31,T 31 36,T 36 37]⟩,⟨22937600,[T 0 20],[T 0 32,T 32 37]⟩,⟨26214400,[T 0 21],[T 0 33,T 33 37,T 37 38]⟩,⟨29491200,[T 0 23],[T 0 34,T 34 38,T 38 39]⟩,⟨32768000,[T 0 24],[T 0 35,T 35 39]⟩,⟨36044800,[T 0 25,T 25 26],[T 0 36,T 36 40]⟩,⟨39321600,[T 0 27],[T 0 36,T 36 40,T 40 41]⟩]
def p234 : Array SexticBands.Piece := #[⟨3276800,[T 0 20,T 20 28,T 28 30,T 30 31],[T 0 20,T 20 29,T 29 32]⟩,⟨6553600,[T 0 20,T 20 27,T 27 29,T 29 30],[T 0 24,T 24 32,T 32 33,T 33 34]⟩,⟨9830400,[T 0 20,T 20 25,T 25 27,T 27 28],[T 0 26,T 26 33,T 33 34,T 34 35]⟩,⟨13107200,[T 0 20,T 20 22,T 22 24,T 24 25],[T 0 28,T 28 34,T 34 35,T 35 36]⟩,⟨16384000,[T 0 20],[T 0 29,T 29 35,T 35 36,T 36 37]⟩,⟨19660800,[T 0 20],[T 0 31,T 31 36,T 36 37]⟩,⟨22937600,[T 0 20],[T 0 32,T 32 37,T 37 38]⟩,⟨26214400,[T 0 21],[T 0 33,T 33 38,T 38 39]⟩,⟨29491200,[T 0 23],[T 0 34,T 34 39,T 39 40]⟩,⟨32768000,[T 0 24],[T 0 35,T 35 40]⟩,⟨36044800,[T 0 25],[T 0 35,T 35 40,T 40 41]⟩,⟨39321600,[T 0 26],[T 0 36,T 36 41,T 41 42]⟩]
def p235 : Array SexticBands.Piece := #[⟨3276800,[T 0 19,T 19 28,T 28 31,T 31 32],[T 0 19,T 19 29,T 29 32,T 32 33]⟩,⟨6553600,[T 0 19,T 19 26,T 26 29,T 29 30],[T 0 23,T 23 32,T 32 34]⟩,⟨9830400,[T 0 19,T 19 24,T 24 27,T 27 28],[T 0 26,T 26 33,T 33 35]⟩,⟨13107200,[T 0 19,T 19 21,T 21 23,T 23 24,T 24 25],[T 0 27,T 27 34,T 34 36]⟩,⟨16384000,[T 0 19],[T 0 29,T 29 36,T 36 37]⟩,⟨19660800,[T 0 19],[T 0 30,T 30 37,T 37 38]⟩,⟨22937600,[T 0 19],[T 0 31,T 31 37,T 37 39]⟩,⟨26214400,[T 0 20],[T 0 32,T 32 38,T 38 39,T 39 40]⟩,⟨29491200,[T 0 22],[T 0 33,T 33 39,T 39 40]⟩,⟨32768000,[T 0 23],[T 0 34,T 34 40,T 40 41]⟩,⟨36044800,[T 0 25],[T 0 35,T 35 41,T 41 42]⟩,⟨39321600,[T 0 26],[T 0 36,T 36 41,T 41 42]⟩]
def p236 : Array SexticBands.Piece := #[⟨3276800,[T 0 18,T 18 27,T 27 30,T 30 31,T 31 32],[T 0 18,T 18 29,T 29 32,T 32 33]⟩,⟨6553600,[T 0 18,T 18 25,T 25 28,T 28 30],[T 0 23,T 23 31,T 31 34]⟩,⟨9830400,[T 0 18,T 18 23,T 23 26,T 26 27,T 27 28],[T 0 25,T 25 33,T 33 35,T 35 36]⟩,⟨13107200,[T 0 18,T 18 20,T 20 22,T 22 23,T 23 24,T 24 25],[T 0 27,T 27 34,T 34 36,T 36 37]⟩,⟨16384000,[T 0 18],[F 0 30,T 30 36,T 36 37,T 37 38]⟩,⟨19660800,[T 0 18],[F 0 31,T 31 37,T 37 38]⟩,⟨22937600,[T 0 18],[F 0 32,T 32 38,T 38 39]⟩,⟨26214400,[T 0 20],[F 0 33,T 33 39,T 39 40]⟩,⟨29491200,[T 0 21],[F 0 34,T 34 39,T 39 40,T 40 41]⟩,⟨32768000,[T 0 23],[F 0 35,T 35 40,T 40 41]⟩,⟨36044800,[T 0 24],[F 0 36,T 36 41,T 41 42]⟩,⟨39321600,[T 0 25],[F 0 37,T 37 42,T 42 43]⟩]
def p237 : Array SexticBands.Piece := #[⟨3276800,[T 0 18,T 18 26,T 26 30,T 30 31,T 31 32],[T 0 18,T 18 28,T 28 32,T 32 33]⟩,⟨6553600,[T 0 18,T 18 25,T 25 28,T 28 29,T 29 30],[T 0 22,T 22 31,T 31 34,T 34 35]⟩,⟨9830400,[T 0 18,T 18 23,T 23 26,T 26 27,T 27 28],[T 0 24,F 24 33,T 33 35,T 35 36]⟩,⟨13107200,[T 0 18,T 18 19,T 19 20,T 20 21,T 21 22,T 22 23,T 23 24],[T 0 26,T 26 34,T 34 36,T 36 37]⟩,⟨16384000,[T 0 18],[F 0 30,T 30 36,T 36 37,T 37 38]⟩,⟨19660800,[T 0 18],[F 0 32,T 32 37,T 37 38,T 38 39]⟩,⟨22937600,[T 0 18],[F 0 33,T 33 38,T 38 39,T 39 40]⟩,⟨26214400,[T 0 19],[F 0 34,T 34 39,T 39 40]⟩,⟨29491200,[T 0 21],[F 0 35,T 35 40,T 40 41]⟩,⟨32768000,[T 0 22],[F 0 36,F 36 41,T 41 42]⟩,⟨36044800,[T 0 23],[F 0 36,T 36 41,T 41 42,T 42 43]⟩,⟨39321600,[T 0 24],[F 0 37,T 37 42,T 42 43]⟩]
def p238 : Array SexticBands.Piece := #[⟨3276800,[T 0 17,T 17 25,T 25 29,T 29 31,T 31 32],[T 0 17,F 17 31,T 31 33,T 33 34]⟩,⟨6553600,[T 0 17,T 17 24,T 24 27,T 27 29,T 29 30],[T 0 21,F 21 33,T 33 34,T 34 35]⟩,⟨9830400,[T 0 17,T 17 21,T 21 24,T 24 26,T 26 27,T 27 28],[T 0 23,F 23 34,T 34 35,T 35 36]⟩,⟨13107200,[T 0 17,T 18 19,T 19 20,T 20 21,T 21 22,T 22 23],[T 0 25,F 25 35,T 35 36,T 36 37]⟩,⟨16384000,[T 0 17],[F 0 31,F 31 37,T 37 38]⟩,⟨19660800,[T 0 17],[F 0 34,F 34 38,T 38 39]⟩,⟨22937600,[T 0 17],[F 0 34,F 34 39,T 39 40]⟩,⟨26214400,[T 0 18],[F 0 35,F 35 40,T 40 41]⟩,⟨29491200,[T 0 20],[F 0 36,F 36 41,T 41 42]⟩,⟨32768000,[T 0 21],[F 0 36,F 36 41,T 41 42,F 42 43]⟩,⟨36044800,[T 0 22],[F 0 37,F 37 42,T 42 43]⟩,⟨39321600,[T 0 23],[F 0 38,F 38 43,T 43 44]⟩]
def p239 : Array SexticBands.Piece := #[⟨3276800,[T 0 16,T 16 24,T 24 28,T 28 30,T 30 31,T 31 32],[T 0 16,F 16 33,T 33 34]⟩,⟨6553600,[T 0 16,T 16 22,T 22 26,T 26 28,T 28 29,T 29 30],[T 0 20,F 20 34,T 34 35]⟩,⟨9830400,[T 0 16,T 16 20,T 20 23,T 23 25,T 25 26,T 26 27],[T 0 23,F 23 35,T 35 36]⟩,⟨13107200,[T 0 16,T 19 20,T 20 21,T 21 22],[F 0 25,F 25 36,T 36 37,F 37 38]⟩,⟨16384000,[T 0 16],[F 0 32,F 32 38,F 38 39]⟩,⟨19660800,[T 0 16],[F 0 35,F 35 39,F 39 40]⟩,⟨22937600,[T 0 16],[F 0 35,F 35 40,F 40 41]⟩,⟨26214400,[T 0 18],[F 0 36,F 36 41,F 41 42]⟩,⟨29491200,[T 0 19],[F 0 36,F 36 41,T 41 42,F 42 43]⟩,⟨32768000,[T 0 20],[F 0 37,F 37 42,T 42 43]⟩,⟨36044800,[T 0 21],[F 0 38,F 38 43,F 43 44]⟩,⟨39321600,[T 0 22],[F 0 38,F 38 44,F 44 45]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowsG14 : ∀ j : Fin 16, GoodRow grid table 15 11 (224 + j.val)
  | ⟨0, _⟩ => checked_row grid table 15 11 224 ⟨1310720000,⟨-992540000,-926740000⟩,⟨-926860000,-856060000⟩,⟨-173963700,-140624300⟩,⟨-158060700,-122155300⟩,⟨67762600,103661100⟩,⟨0,0⟩⟩ rfl p224 (by decide +kernel)
  | ⟨1, _⟩ => checked_row grid table 15 11 225 ⟨1310720000,⟨-1052840000,-992420000⟩,⟨-856180000,-780720000⟩,⟨-172165500,-137793000⟩,⟨-156060000,-119949600⟩,⟨71047000,107149500⟩,⟨0,0⟩⟩ rfl p225 (by decide +kernel)
  | ⟨2, _⟩ => checked_row grid table 15 11 226 ⟨1310720000,⟨-1107420000,-1052720000⟩,⟨-780840000,-701160000⟩,⟨-169951500,-134630500⟩,⟨-153967500,-117674900⟩,⟨74287700,110573100⟩,⟨0,0⟩⟩ rfl p226 (by decide +kernel)
  | ⟨3, _⟩ => checked_row grid table 15 11 227 ⟨1310720000,⟨-1156000000,-1107300000⟩,⟨-701280000,-617800000⟩,⟨-167329800,-131143700⟩,⟨-151780500,-115328900⟩,⟨77484700,113931900⟩,⟨0,0⟩⟩ rfl p227 (by decide +kernel)
  | ⟨4, _⟩ => checked_row grid table 15 11 228 ⟨1310720000,⟨-1198320000,-1155880000⟩,⟨-617920000,-531080000⟩,⟨-164303100,-127339500⟩,⟨-149501700,-112911600⟩,⟨80633400,117220500⟩,⟨0,0⟩⟩ rfl p228 (by decide +kernel)
  | ⟨5, _⟩ => checked_row grid table 15 11 229 ⟨1310720000,⟨-1234160000,-1198200000⟩,⟨-531200000,-441500000⟩,⟨-160882200,-123229400⟩,⟨-147133800,-110427600⟩,⟨83733800,120436200⟩,⟨0,0⟩⟩ rfl p229 (by decide +kernel)
  | ⟨6, _⟩ => checked_row grid table 15 11 230 ⟨1310720000,⟨-1263300000,-1234040000⟩,⟨-441620000,-349520000⟩,⟨-157072500,-118822600⟩,⟨-144676800,-107876900⟩,⟨86785900,123581700⟩,⟨0,0⟩⟩ rfl p230 (by decide +kernel)
  | ⟨7, _⟩ => checked_row grid table 15 11 231 ⟨1310720000,⟨-1285580000,-1263180000⟩,⟨-349640000,-255640000⟩,⟨-152884800,-114128300⟩,⟨-142133400,-105259500⟩,⟨89782800,126654300⟩,⟨0,0⟩⟩ rfl p231 (by decide +kernel)
  | ⟨8, _⟩ => checked_row grid table 15 11 232 ⟨1310720000,⟨-1300920000,-1285460000⟩,⟨-255760000,-160380000⟩,⟨-148327200,-109160300⟩,⟨-139503600,-102580000⟩,⟨92726800,129648600⟩,⟨0,0⟩⟩ rfl p232 (by decide +kernel)
  | ⟨9, _⟩ => checked_row grid table 15 11 233 ⟨1310720000,⟨-1309200000,-1300800000⟩,⟨-160500000,-64240000⟩,⟨-143415900,-103927800⟩,⟨-136790100,-99840700⟩,⟨95615600,132564600⟩,⟨0,0⟩⟩ rfl p233 (by decide +kernel)
  | ⟨10, _⟩ => checked_row grid table 15 11 234 ⟨1310720000,⟨-1310720000,-1309080000⟩,⟨-64360000,32220000⟩,⟨-138156300,-98446900⟩,⟨-133992900,-97039300⟩,⟨98446900,135402300⟩,⟨0,0⟩⟩ rfl p234 (by decide +kernel)
  | ⟨11, _⟩ => checked_row grid table 15 11 235 ⟨1310720000,⟨-1310380000,-1304340000⟩,⟨32100000,128520000⟩,⟨-132564600,-92726800⟩,⟨-131114700,-94178100⟩,⟨101218400,138156300⟩,⟨0,0⟩⟩ rfl p235 (by decide +kernel)
  | ⟨12, _⟩ => checked_row grid table 15 11 236 ⟨1310720000,⟨-1304460000,-1291360000⟩,⟨128400000,224140000⟩,⟨-126654300,-86785900⟩,⟨-128160900,-91261700⟩,⟨103927800,140826600⟩,⟨0,0⟩⟩ rfl p236 (by decide +kernel)
  | ⟨13, _⟩ => checked_row grid table 15 11 237 ⟨1310720000,⟨-1291480000,-1271360000⟩,⟨224020000,318520000⟩,⟨-120436200,-80633400⟩,⟨-125126100,-88290100⟩,⟨106575100,143415900⟩,⟨0,0⟩⟩ rfl p237 (by decide +kernel)
  | ⟨14, _⟩ => checked_row grid table 15 11 238 ⟨1310720000,⟨-1271480000,-1244500000⟩,⟨318400000,411200000⟩,⟨-113931900,-74287700⟩,⟨-122018400,-85265600⟩,⟨109160300,145916100⟩,⟨0,0⟩⟩ rfl p238 (by decide +kernel)
  | ⟨15, _⟩ => checked_row grid table 15 11 239 ⟨1310720000,⟨-1244620000,-1210880000⟩,⟨411080000,501640000⟩,⟨-107149500,-67762600⟩,⟨-118837800,-82190500⟩,⟨111676500,148327200⟩,⟨0,0⟩⟩ rfl p239 (by decide +kernel)
  | ⟨_ + 16, h⟩ => absurd h (by omega)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
theorem boundsG14 : ∀ j : Fin 16, ∀ k : Fin 64, mass k (224 + j.val) ≤ table.lower (224 + j.val) (projectionRange grid (224 + j.val) (k.val*4) 4) (2*grid.cap) table.bins := by decide +kernel

def p240 : Array SexticBands.Piece := #[⟨3276800,[T 0 15,T 15 23,T 23 27,⟨⟨27,31⟩,false,3276800⟩,T 31 32],[T 0 15,F 15 34]⟩,⟨6553600,[T 0 15,T 15 21,T 21 25,T 25 27,T 27 28,T 28 29,T 29 30],[T 0 19,F 19 35,F 35 36]⟩,⟨9830400,[T 0 15,T 15 18,T 18 21,T 21 23,T 23 25,T 25 26,T 26 27],[T 0 22,F 22 36,F 36 37]⟩,⟨13107200,[T 0 15],[F 0 26,F 26 37,F 37 38,F 38 39]⟩,⟨16384000,[T 0 15],[F 0 33,F 33 39,F 39 40]⟩,⟨19660800,[T 0 15],[F 0 36,F 36 40,F 40 41]⟩,⟨22937600,[T 0 15],[F 0 36,F 36 41,F 41 42]⟩,⟨26214400,[T 0 17],[F 0 37,F 37 42,F 42 43]⟩,⟨29491200,[T 0 18],[F 0 37,F 37 42,F 42 43]⟩,⟨32768000,[T 0 19],[F 0 38,F 38 43,F 43 44]⟩,⟨36044800,[T 0 20],[F 0 38,F 38 44,F 44 45]⟩,⟨39321600,[T 0 21],[F 0 39,F 39 44,F 44 46]⟩]
def p241 : Array SexticBands.Piece := #[⟨3276800,[T 0 13,T 13 21,T 21 26,⟨⟨26,33⟩,false,3276800⟩],[T 0 13,F 13 35]⟩,⟨6553600,[T 0 13,T 13 18,T 18 22,T 22 25,T 25 27,T 27 28,T 28 29],[T 0 18,F 18 36,F 36 37]⟩,⟨9830400,[T 0 13,T 14 16,T 16 18,T 18 20,T 20 22,T 22 23,T 23 24,T 24 25,T 25 26],[T 0 20,F 20 37,F 37 38]⟩,⟨13107200,[T 0 13],[F 0 27,F 27 38,F 38 39]⟩,⟨16384000,[T 0 13],[F 0 34,F 34 40,F 40 41]⟩,⟨19660800,[T 0 13],[F 0 36,F 36 41,F 41 42]⟩,⟨22937600,[T 0 15],[F 0 37,F 37 42,F 42 43]⟩,⟨26214400,[T 0 16],[F 0 37,F 37 42,F 42 43]⟩,⟨29491200,[T 0 17],[F 0 38,F 38 43,F 43 44]⟩,⟨32768000,[T 0 18],[F 0 38,F 38 44,F 44 45]⟩,⟨36044800,[T 0 19],[F 0 39,F 39 44,F 44 46]⟩,⟨39321600,[T 0 20],[F 0 39,F 39 45,F 45 46,F 46 47]⟩]
def p242 : Array SexticBands.Piece := #[⟨3276800,[T 0 12,T 12 19,T 19 24,⟨⟨24,33⟩,false,3276800⟩,F 33 34],[T 0 12,F 12 36]⟩,⟨6553600,[T 0 12,T 12 17,T 17 21,T 21 24,T 24 26,T 26 27,T 27 28,T 28 29],[T 0 17,F 17 37,F 37 38]⟩,⟨9830400,[T 0 12,T 14 15,T 15 17,T 17 19,T 19 21,T 21 22,T 22 23,T 23 24,T 24 25],[F 0 20,F 20 37,F 37 39]⟩,⟨13107200,[T 0 12],[F 0 28,F 28 39,F 39 40]⟩,⟨16384000,[T 0 12],[F 0 37,F 37 41]⟩,⟨19660800,[T 0 12],[F 0 37,F 37 41,F 41 42]⟩,⟨22937600,[T 0 14],[F 0 38,F 38 42,F 42 43]⟩,⟨26214400,[T 0 15],[F 0 38,F 38 43,F 43 44]⟩,⟨29491200,[T 0 16],[F 0 38,F 38 44,F 44 45]⟩,⟨32768000,[T 0 17],[F 0 39,F 39 44,F 44 46]⟩,⟨36044800,[T 0 18],[F 0 39,F 39 45,F 45 46,F 46 47]⟩,⟨39321600,[T 0 19],[F 0 39,F 39 45,F 45 47]⟩]
def p243 : Array SexticBands.Piece := #[⟨3276800,[T 0 11,T 11 17,T 17 22,⟨⟨22,31⟩,false,3276800⟩,F 31 35],[T 0 11,F 11 37]⟩,⟨6553600,[T 0 11,T 11 15,T 15 18,T 18 21,T 21 23,T 23 25,⟨⟨25,27⟩,false,6553600⟩,F 27 29,F 29 31,⟨⟨31,32⟩,false,6553600⟩],[T 0 16,F 16 38,F 38 39]⟩,⟨9830400,[T 0 11,T 14 15,T 15 16,T 16 17,T 17 18,T 18 19,T 19 20,T 20 21,T 21 22,T 22 23,T 23 24],[F 0 21,F 21 38,F 38 40]⟩,⟨13107200,[T 0 11],[F 0 31,F 31 40,F 40 41]⟩,⟨16384000,[T 0 11],[F 0 38,F 38 41,F 41 42]⟩,⟨19660800,[T 0 12],[F 0 38,F 38 42,F 42 43]⟩,⟨22937600,[T 0 13],[F 0 38,F 38 43,F 43 44]⟩,⟨26214400,[T 0 14],[F 0 38,F 38 44,F 44 45]⟩,⟨29491200,[T 0 15],[F 0 39,F 39 44,F 44 45,F 45 46]⟩,⟨32768000,[T 0 16],[F 0 39,F 39 45,F 45 46,F 46 47]⟩,⟨36044800,[T 0 17],[F 0 39,F 39 45,F 45 47]⟩,⟨39321600,[T 0 18],[F 0 40,F 40 46,F 46 48]⟩]
def p244 : Array SexticBands.Piece := #[⟨3276800,[T 0 9,T 9 15,T 15 19,F 19 25,F 25 36],[T 0 9,F 9 38]⟩,⟨6553600,[T 0 9,T 9 10,T 10 12,T 12 15,T 15 18,T 18 20,T 20 22,T 22 23,⟨⟨23,25⟩,false,6553600⟩,F 25 28,⟨⟨28,32⟩,false,6553600⟩,F 32 33],[T 0 14,F 14 38,F 38 39]⟩,⟨9830400,[T 0 9,T 16 17,T 17 18,T 18 19,T 19 20,T 20 21],[F 0 24,F 24 39,F 39 40,F 40 41]⟩,⟨13107200,[T 0 9],[F 0 35,F 35 41,F 41 42]⟩,⟨16384000,[T 0 9],[F 0 38,F 38 42,F 42 43]⟩,⟨19660800,[T 0 11],[F 0 39,F 39 43,F 43 44]⟩,⟨22937600,[T 0 12],[F 0 39,F 39 44,F 44 45]⟩,⟨26214400,[T 0 13],[F 0 39,F 39 44,F 44 45,F 45 46]⟩,⟨29491200,[T 0 14],[F 0 39,F 39 45,F 45 46]⟩,⟨32768000,[T 0 15],[F 0 40,F 40 46,F 46 47]⟩,⟨36044800,[T 0 16],[F 0 40,F 40 46,F 46 48]⟩,⟨39321600,[T 0 17],[F 0 40,F 40 47,F 47 48,F 48 49]⟩]
def p245 : Array SexticBands.Piece := #[⟨3276800,[T 0 8,T 8 13,T 13 17,F 17 22,F 22 34,F 34 37],[T 0 8,F 8 39]⟩,⟨6553600,[T 0 8,T 10 11,T 11 13,T 13 15,T 15 17,T 17 19,T 19 20,T 20 21,⟨⟨21,23⟩,false,6553600⟩,⟨⟨23,27⟩,false,6553600⟩,F 27 32,F 32 34],[F 0 16,F 16 39,F 39 40]⟩,⟨9830400,[T 0 8],[F 0 29,F 29 40,F 40 41]⟩,⟨13107200,[T 0 8],[F 0 39,F 39 42]⟩,⟨16384000,[T 0 9],[F 0 39,F 39 43]⟩,⟨19660800,[T 0 10],[F 0 39,F 39 43,F 43 44]⟩,⟨22937600,[T 0 11],[F 0 39,F 39 44,F 44 45]⟩,⟨26214400,[T 0 12],[F 0 39,F 39 45,F 45 46]⟩,⟨29491200,[T 0 13],[F 0 40,F 40 45,F 45 47]⟩,⟨32768000,[T 0 14],[F 0 40,F 40 46,F 46 47,F 47 48]⟩,⟨36044800,[T 0 15],[F 0 40,F 40 46,F 46 48,F 48 49]⟩,⟨39321600,[T 0 16],[F 0 40,F 40 47,F 47 49]⟩]
def p246 : Array SexticBands.Piece := #[⟨3276800,[T 0 6,T 6 9,T 9 13,T 13 16,F 16 21,F 21 33,F 33 37],[F 0 8,F 8 39]⟩,⟨6553600,[T 0 6,T 10 11,T 11 12,T 12 13,T 13 14,T 14 15,T 15 16,T 16 17,T 17 18,T 18 19,⟨⟨19,21⟩,false,6553600⟩,F 21 24,F 24 29,F 29 35],[F 0 27,F 27 40,F 40 41]⟩,⟨9830400,[T 0 6,⟨⟨24,25⟩,false,9830400⟩,⟨⟨25,26⟩,false,9830400⟩,⟨⟨26,27⟩,false,9830400⟩,F 27 28,F 28 29,⟨⟨29,30⟩,false,9830400⟩,⟨⟨30,31⟩,false,9830400⟩],[F 0 39,F 39 42]⟩,⟨13107200,[T 0 6],[F 0 39,F 39 42,F 42 43]⟩,⟨16384000,[T 0 8],[F 0 40,F 40 43,F 43 44]⟩,⟨19660800,[T 0 9],[F 0 40,F 40 44,F 44 45]⟩,⟨22937600,[T 0 10],[F 0 40,F 40 45,F 45 46]⟩,⟨26214400,[T 0 11],[F 0 40,F 40 45,F 45 46,F 46 47]⟩,⟨29491200,[T 0 12],[F 0 40,F 40 46,F 46 47,F 47 48]⟩,⟨32768000,[T 0 13],[F 0 40,F 40 46,F 46 48]⟩,⟨36044800,[T 0 14],[F 0 40,F 40 47,F 47 49]⟩,⟨39321600,[T 0 14],[F 0 41,F 41 47,F 47 49,F 49 50]⟩]
def p247 : Array SexticBands.Piece := #[⟨3276800,[T 0 5,T 5 6,T 6 8,T 8 11,T 11 13,T 13 15,F 15 20,⟨⟨20,32⟩,false,3276800⟩,F 32 38],[F 0 40]⟩,⟨6553600,[T 0 5,T 13 14,T 14 15,T 15 16,T 16 17,T 17 18,⟨⟨18,20⟩,false,6553600⟩,⟨⟨20,24⟩,false,6553600⟩,F 24 30,F 30 36],[F 0 40,F 40 41]⟩,⟨9830400,[T 0 5,⟨⟨22,23⟩,false,9830400⟩,F 23 24,⟨⟨24,26⟩,false,9830400⟩,⟨⟨26,28⟩,false,9830400⟩,F 28 30,⟨⟨30,32⟩,false,9830400⟩,⟨⟨32,33⟩,false,9830400⟩],[F 0 40,F 40 42]⟩,⟨13107200,[T 0 6],[F 0 40,F 40 43]⟩,⟨16384000,[T 0 7],[F 0 40,F 40 44]⟩,⟨19660800,[T 0 8],[F 0 40,F 40 44,F 44 45]⟩,⟨22937600,[T 0 9],[F 0 40,F 40 45,F 45 46]⟩,⟨26214400,[T 0 10],[F 0 40,F 40 46,F 46 47]⟩,⟨29491200,[T 0 11],[F 0 40,F 40 46,F 46 48]⟩,⟨32768000,[T 0 12],[F 0 41,F 41 47,F 47 48,F 48 49]⟩,⟨36044800,[T 0 12],[F 0 41,F 41 47,F 47 49,F 49 50]⟩,⟨39321600,[T 0 13],[F 0 41,F 41 48,F 48 50]⟩]
def p248 : Array SexticBands.Piece := #[⟨3276800,[T 0 2,T 6 7,T 7 8,T 8 10,T 10 12,F 12 14,F 14 19,F 19 30,⟨⟨30,39⟩,false,3276800⟩],[F 0 40]⟩,⟨6553600,[T 0 2,F 16 17,F 17 19,⟨⟨19,23⟩,false,6553600⟩,F 23 29,F 29 36],[F 0 40,F 40 41,F 41 42]⟩,⟨9830400,[T 0 3,⟨⟨20,21⟩,false,9830400⟩,⟨⟨21,22⟩,false,9830400⟩,⟨⟨22,24⟩,false,9830400⟩,F 24 26,⟨⟨26,29⟩,false,9830400⟩,⟨⟨29,32⟩,false,9830400⟩,F 32 33,⟨⟨33,34⟩,false,9830400⟩],[F 0 40,F 40 42,F 42 43]⟩,⟨13107200,[T 0 5],[F 0 40,F 40 43,F 43 44]⟩,⟨16384000,[T 0 6],[F 0 40,F 40 44,F 44 45]⟩,⟨19660800,[T 0 7],[F 0 40,F 40 45,F 45 46]⟩,⟨22937600,[T 0 8],[F 0 41,F 41 46,F 46 47]⟩,⟨26214400,[T 0 9],[F 0 41,F 41 46,F 46 47,F 47 48]⟩,⟨29491200,[T 0 10],[F 0 41,F 41 47,F 47 48]⟩,⟨32768000,[T 0 11],[F 0 41,F 41 47,F 47 49]⟩,⟨36044800,[T 0 11],[F 0 41,F 41 48,F 48 50]⟩,⟨39321600,[T 0 12],[F 0 41,F 41 48,F 48 50,F 50 51]⟩]
def p249 : Array SexticBands.Piece := #[⟨3276800,[T 8 9,T 9 10,T 10 11,F 11 13,⟨⟨13,18⟩,false,3276800⟩,F 18 29,F 29 39],[T 1 4,F 4 41]⟩,⟨6553600,[T 0 1,F 15 16,F 16 18,⟨⟨18,22⟩,false,6553600⟩,F 22 28,F 28 37],[F 0 41,F 41 42]⟩,⟨9830400,[T 0 3,⟨⟨19,20⟩,false,9830400⟩,F 20 21,⟨⟨21,23⟩,false,9830400⟩,⟨⟨23,26⟩,false,9830400⟩,F 26 29,F 29 32,F 32 34],[F 0 41,F 41 43]⟩,⟨13107200,[T 0 4],[F 0 41,F 41 44]⟩,⟨16384000,[T 0 5],[F 0 41,F 41 45]⟩,⟨19660800,[T 0 6],[F 0 41,F 41 45,F 45 46]⟩,⟨22937600,[T 0 7],[F 0 41,F 41 46,F 46 47]⟩,⟨26214400,[T 0 8],[F 0 41,F 41 46,F 46 48]⟩,⟨29491200,[T 0 9],[F 0 41,F 41 47,F 47 48,F 48 49]⟩,⟨32768000,[T 0 9],[F 0 41,F 41 47,F 47 49,F 49 50]⟩,⟨36044800,[T 0 10],[F 0 41,F 41 48,F 48 50]⟩,⟨39321600,[T 0 10],[F 0 41,F 41 48,F 48 50,F 50 51]⟩]
def p250 : Array SexticBands.Piece := #[⟨3276800,[⟨⟨9,10⟩,false,3276800⟩,⟨⟨10,12⟩,false,3276800⟩,F 12 16,F 16 25,F 25 39],[F 2 41]⟩,⟨6553600,[T 0 1,F 14 15,F 15 17,⟨⟨17,21⟩,false,6553600⟩,F 21 27,F 27 36,F 36 37],[F 0 41,F 41 42]⟩,⟨9830400,[T 0 2,⟨⟨18,19⟩,false,9830400⟩,F 19 20,⟨⟨20,22⟩,false,9830400⟩,⟨⟨22,25⟩,false,9830400⟩,⟨⟨25,29⟩,false,9830400⟩,F 29 33,F 33 35],[F 0 41,F 41 43]⟩,⟨13107200,[T 0 3,⟨⟨25,26⟩,false,13107200⟩,⟨⟨26,27⟩,false,13107200⟩,⟨⟨27,28⟩,false,13107200⟩,⟨⟨28,29⟩,false,13107200⟩],[F 0 41,F 41 44,F 44 45]⟩,⟨16384000,[T 0 4],[F 0 41,F 41 45,F 45 46]⟩,⟨19660800,[T 0 5],[F 0 41,F 41 45,F 45 46,F 46 47]⟩,⟨22937600,[T 0 6],[F 0 41,F 41 46,F 46 47]⟩,⟨26214400,[T 0 6],[F 0 41,F 41 47,F 47 48]⟩,⟨29491200,[T 0 7],[F 0 41,F 41 47,F 47 49]⟩,⟨32768000,[T 0 8],[F 0 41,F 41 48,F 48 50]⟩,⟨36044800,[T 0 8],[F 0 41,F 41 48,F 48 50,F 50 51]⟩,⟨39321600,[T 0 9],[F 0 41,F 41 48,F 48 51,F 51 52]⟩]
def p251 : Array SexticBands.Piece := #[⟨3276800,[F 9 10,F 10 12,F 12 16,F 16 25,F 25 39],[F 3 41]⟩,⟨6553600,[⟨⟨13,14⟩,false,6553600⟩,F 14 15,F 15 17,F 17 21,F 21 27,F 27 36,F 36 37],[F 0 41,F 41 42]⟩,⟨9830400,[T 0 1,F 18 19,⟨⟨19,21⟩,false,9830400⟩,F 21 23,F 23 26,F 26 30,F 30 34,F 34 35],[F 0 41,F 41 43,F 43 44]⟩,⟨13107200,[T 0 2,⟨⟨24,25⟩,false,13107200⟩,F 25 26,F 26 27,F 27 28,F 28 29,⟨⟨29,30⟩,false,13107200⟩],[F 0 41,F 41 44,F 44 45]⟩,⟨16384000,[T 0 3],[F 0 41,F 41 45,F 45 46]⟩,⟨19660800,[T 0 4],[F 0 41,F 41 46,F 46 47]⟩,⟨22937600,[T 0 4],[F 0 41,F 41 46,F 46 47,F 47 48]⟩,⟨26214400,[T 0 5],[F 0 41,F 41 47,F 47 48,F 48 49]⟩,⟨29491200,[T 0 5],[F 0 41,F 41 47,F 47 49]⟩,⟨32768000,[T 0 6],[F 0 41,F 41 48,F 48 50]⟩,⟨36044800,[T 0 6],[F 0 41,F 41 48,F 48 50,F 50 51]⟩,⟨39321600,[T 0 7],[F 0 41,F 41 49,F 49 51,F 51 52]⟩]
def p252 : Array SexticBands.Piece := #[⟨3276800,[F 10 11,F 11 14,F 14 20,F 20 33,F 33 39],[F 4 41]⟩,⟨6553600,[F 14 15,F 15 17,F 17 20,⟨⟨20,26⟩,false,6553600⟩,F 26 34,F 34 37],[F 1 41,F 41 42]⟩,⟨9830400,[F 18 19,F 19 20,F 20 22,F 22 25,F 25 29,F 29 33,F 33 35],[F 0 41,F 41 43,F 43 44]⟩,⟨13107200,[T 0 1,⟨⟨24,25⟩,false,13107200⟩,F 25 26,F 26 27,F 27 28,F 28 29,⟨⟨29,30⟩,false,13107200⟩],[F 0 41,F 41 44,F 44 45]⟩,⟨16384000,[T 0 1],[F 0 41,F 41 45,F 45 46]⟩,⟨19660800,[T 0 2],[F 0 41,F 41 46,F 46 47]⟩,⟨22937600,[T 0 3],[F 0 41,F 41 46,F 46 47,F 47 48]⟩,⟨26214400,[T 0 3],[F 0 41,F 41 47,F 47 48,F 48 49]⟩,⟨29491200,[T 0 4],[F 0 41,F 41 47,F 47 49,F 49 50]⟩,⟨32768000,[T 0 4],[F 0 41,F 41 48,F 48 50]⟩,⟨36044800,[T 0 5],[F 0 41,F 41 48,F 48 50,F 50 51]⟩,⟨39321600,[T 0 5],[F 0 41,F 41 49,F 49 51,F 51 52]⟩]
def p253 : Array SexticBands.Piece := #[⟨3276800,[F 10 11,F 11 13,F 13 17,F 17 26,F 26 39],[F 6 41]⟩,⟨6553600,[F 14 15,F 15 17,F 17 20,F 20 25,F 25 33,F 33 37],[F 4 41,F 41 42]⟩,⟨9830400,[F 18 19,F 19 20,F 20 22,⟨⟨22,25⟩,false,9830400⟩,F 25 28,F 28 32,F 32 35],[F 2 7,F 7 41,F 41 43,F 43 44]⟩,⟨13107200,[F 25 26,F 26 27,F 27 28,F 28 29],[F 0 6,F 6 41,F 41 44,F 44 45]⟩,⟨16384000,[],[F 0 11,F 11 41,F 41 45,F 45 46]⟩,⟨19660800,[⟨⟨0,1⟩,false,16384000⟩],[F 0 16,F 16 41,F 41 46,F 46 47]⟩,⟨22937600,[T 0 1],[F 0 20,F 20 42,F 42 46,F 46 47,F 47 48]⟩,⟨26214400,[T 0 1],[F 0 24,F 24 43,F 43 47,F 47 48,F 48 49]⟩,⟨29491200,[T 0 2],[F 0 28,F 28 44,F 44 48,F 48 49,F 49 50]⟩,⟨32768000,[T 0 2],[F 0 32,F 32 45,F 45 49,F 49 50]⟩,⟨36044800,[T 0 2],[F 0 36,F 36 47,F 47 50,F 50 51]⟩,⟨39321600,[T 0 3],[F 0 40,F 40 48,F 48 51,F 51 52]⟩]
def p254 : Array SexticBands.Piece := #[⟨3276800,[F 11 12,F 12 14,F 14 19,F 19 30,F 30 39],[F 8 41]⟩,⟨6553600,[F 15 16,F 16 18,F 18 21,F 21 26,F 26 34,F 34 37],[F 7 41,F 41 42]⟩,⟨9830400,[F 19 20,F 20 21,F 21 23,F 23 26,F 26 29,F 29 32,F 32 34],[F 5 41,F 41 43,F 43 44]⟩,⟨13107200,[],[F 4 7,F 7 41,F 41 44,F 44 45]⟩,⟨16384000,[],[F 3 5,F 5 41,F 41 45,F 45 46]⟩,⟨19660800,[],[F 2 3,F 3 8,F 8 41,F 41 46,F 46 47]⟩,⟨22937600,[],[F 0 1,F 1 3,F 3 11,F 11 41,F 41 46,F 46 47,F 47 48]⟩,⟨26214400,[],[F 0 3,F 3 13,F 13 41,F 41 47,F 47 48,F 48 49]⟩,⟨29491200,[],[F 0 6,F 6 41,F 41 47,F 47 49,F 49 50]⟩,⟨32768000,[],[F 0 8,F 8 41,F 41 48,F 48 50]⟩,⟨36044800,[],[F 0 9,F 9 41,F 41 48,F 48 50,F 50 51]⟩,⟨39321600,[],[F 0 11,F 11 41,F 41 49,F 49 51,F 51 52]⟩]
def p255 : Array SexticBands.Piece := #[⟨3276800,[F 12 13,F 13 15,F 15 20,F 20 31,F 31 39],[F 10 41]⟩,⟨6553600,[F 15 16,F 16 17,F 17 19,F 19 23,F 23 29,F 29 37],[F 8 41,F 41 42]⟩,⟨9830400,[F 19 20,F 20 21,F 21 22,F 22 24,F 24 26,F 26 29,F 29 32,F 32 34],[F 7 41,F 41 43]⟩,⟨13107200,[],[F 7 41,F 41 44,F 44 45]⟩,⟨16384000,[],[F 6 23,F 23 42,F 42 45,F 45 46]⟩,⟨19660800,[],[F 6 31,F 31 43,F 43 46,F 46 47]⟩,⟨22937600,[],[F 5 9,F 9 41,F 41 46,F 46 47,F 47 48]⟩,⟨26214400,[],[F 5 11,F 11 41,F 41 47,F 47 48,F 48 49]⟩,⟨29491200,[],[F 5 13,F 13 41,F 41 47,F 47 49,F 49 50]⟩,⟨32768000,[],[F 5 14,F 14 41,F 41 48,F 48 50]⟩,⟨36044800,[],[F 4 5,F 5 16,F 16 42,F 42 48,F 48 50,F 50 51]⟩,⟨39321600,[],[F 4 7,F 7 41,F 41 49,F 49 51,F 51 52]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
theorem rowsG15 : ∀ j : Fin 16, GoodRow grid table 15 11 (240 + j.val)
  | ⟨0, _⟩ => checked_row grid table 15 11 240 ⟨1310720000,⟨-1211000000,-1170700000⟩,⟨501520000,589360000⟩,⟨-100110600,-61074200⟩,⟨-115584300,-79064800⟩,⟨114128300,150651900⟩,⟨0,0⟩⟩ rfl p240 (by decide +kernel)
  | ⟨1, _⟩ => checked_row grid table 15 11 241 ⟨1310720000,⟨-1170820000,-1124180000⟩,⟨589240000,673900000⟩,⟨-92831400,-54240900⟩,⟨-112260600,-75890800⟩,⟨116511100,152884800⟩,⟨0,0⟩⟩ rfl p241 (by decide +kernel)
  | ⟨2, _⟩ => checked_row grid table 15 11 242 ⟨1310720000,⟨-1124300000,-1071560000⟩,⟨673780000,754780000⟩,⟨-85328100,-47274200⟩,⟨-108869400,-72673100⟩,⟨118822600,155025900⟩,⟨0,0⟩⟩ rfl p242 (by decide +kernel)
  | ⟨3, _⟩ => checked_row grid table 15 11 243 ⟨1310720000,⟨-1071680000,-1013140000⟩,⟨754660000,831560000⟩,⟨-77619600,-40194800⟩,⟨-105413400,-69409400⟩,⟨121062800,157072500⟩,⟨0,0⟩⟩ rfl p243 (by decide +kernel)
  | ⟨4, _⟩ => checked_row grid table 15 11 244 ⟨1310720000,⟨-1013260000,-949220000⟩,⟨831440000,903840000⟩,⟨-69722100,-33018800⟩,⟨-101895300,-66106600⟩,⟨123229400,159024600⟩,⟨0,0⟩⟩ rfl p244 (by decide +kernel)
  | ⟨5, _⟩ => checked_row grid table 15 11 245 ⟨1310720000,⟨-949340000,-880160000⟩,⟨903720000,971220000⟩,⟨-61657200,-25762300⟩,⟨-98312400,-62762400⟩,⟨125322400,160882200⟩,⟨0,0⟩⟩ rfl p245 (by decide +kernel)
  | ⟨6, _⟩ => checked_row grid table 15 11 246 ⟨1310720000,⟨-880280000,-806320000⟩,⟨971100000,1033360000⟩,⟨-53446500,-18443700⟩,⟨-94672800,-59379100⟩,⟨127339500,162642600⟩,⟨0,0⟩⟩ rfl p246 (by decide +kernel)
  | ⟨7, _⟩ => checked_row grid table 15 11 247 ⟨1310720000,⟨-806440000,-728120000⟩,⟨1033240000,1089880000⟩,⟨-45103500,-11081400⟩,⟨-90976500,-55961300⟩,⟨129280700,164303100⟩,⟨0,0⟩⟩ rfl p247 (by decide +kernel)
  | ⟨8, _⟩ => checked_row grid table 15 11 248 ⟨1310720000,⟨-728240000,-645980000⟩,⟨1089760000,1140500000⟩,⟨-36655200,-3691500⟩,⟨-87223500,-52509000⟩,⟨131143700,165866400⟩,⟨0,0⟩⟩ rfl p248 (by decide +kernel)
  | ⟨9, _⟩ => checked_row grid table 15 11 249 ⟨1310720000,⟨-646100000,-560340000⟩,⟨1140380000,1184920000⟩,⟨-28115100,4349700⟩,⟨-83419200,-49026800⟩,⟨132926200,167329800⟩,⟨0,0⟩⟩ rfl p249 (by decide +kernel)
  | ⟨10, _⟩ => checked_row grid table 15 11 250 ⟨1310720000,⟨-560460000,-471660000⟩,⟨1184800000,1222940000⟩,⟨-19510200,13024800⟩,⟨-79563600,-45514700⟩,⟨134630500,168690600⟩,⟨0,0⟩⟩ rfl p250 (by decide +kernel)
  | ⟨11, _⟩ => checked_row grid table 15 11 251 ⟨1310720000,⟨-471780000,-380420000⟩,⟨1222820000,1254340000⟩,⟨-10856700,21667500⟩,⟨-75662100,-41975000⟩,⟨136252000,169951500⟩,⟨0,0⟩⟩ rfl p251 (by decide +kernel)
  | ⟨12, _⟩ => checked_row grid table 15 11 252 ⟨1310720000,⟨-380540000,-287120000⟩,⟨1254220000,1278920000⟩,⟨-2178900,30258900⟩,⟨-71712000,-38407700⟩,⟨137793000,171109800⟩,⟨0,0⟩⟩ rfl p252 (by decide +kernel)
  | ⟨13, _⟩ => checked_row grid table 15 11 253 ⟨1310720000,⟨-287240000,-192260000⟩,⟨1278800000,1296580000⟩,⟨5540700,38777400⟩,⟨-67721400,-34819700⟩,⟨139251200,172165500⟩,⟨0,0⟩⟩ rfl p253 (by decide +kernel)
  | ⟨14, _⟩ => checked_row grid table 15 11 254 ⟨1310720000,⟨-192380000,-96360000⟩,⟨1296460000,1307220000⟩,⟨12923700,47201400⟩,⟨-63690300,-31211000⟩,⟨140624300,173118600⟩,⟨0,0⟩⟩ rfl p254 (by decide +kernel)
  | ⟨15, _⟩ => checked_row grid table 15 11 255 ⟨1310720000,⟨-96480000,60000⟩,⟨1307100000,1310720000⟩,⟨20276800,55512000⟩,⟨-59618700,-27581600⟩,⟨141914600,173963700⟩,⟨0,0⟩⟩ rfl p255 (by decide +kernel)
  | ⟨_ + 16, h⟩ => absurd h (by omega)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
theorem boundsG15 : ∀ j : Fin 16, ∀ k : Fin 64, mass k (240 + j.val) ≤ table.lower (240 + j.val) (projectionRange grid (240 + j.val) (k.val*4) 4) (2*grid.cap) table.bins := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
theorem blockMass : ∀ k : Fin 64, 7615 ≤ ∑ i ∈ range 256, mass k i := by decide +kernel
end EHP.Certificates.SexticPhase.Local
open EHP EHP.Certificates EHP.Certificates.SexticPhase EHP.Certificates.SexticPhase.Local EHP.Certificates.SexticBands Polynomial Complex Set Finset
open scoped ENNReal
set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro F hF hd hc c3 lo hi φ hφ phase β hβ low
  obtain ⟨k, hlo, hhi⟩ := exists_uniform_cell 64 (by decide) β ((4:ℝ)*(Real.pi/256)) hβ.1 (by linarith [hβ.2])
  have hk : β ∈ SexticCubic.angleCell 256 (k.val*4) 4 := by
    refine ⟨?_, ?_⟩
    · calc ((k.val*4 : ℕ) : ℝ) * (Real.pi / 256) = (k.val : ℝ) * ((4 : ℝ) * (Real.pi / 256)) := by push_cast; ring
        _ ≤ β := hlo
    · calc β ≤ ((k.val + 1 : ℕ) : ℝ) * ((4 : ℝ) * (Real.pi / 256)) := hhi
        _ = ((k.val*4 + 4 : ℕ) : ℝ) * (Real.pi / 256) := by push_cast; ring
  refine ⟨mass k,blockMass k,?_⟩
  intro i hl hu θ hθ
  have hq : i / 16 < 16 := by omega
  have row : GoodRow grid table 15 11 i := by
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
  have bound : mass k i ≤ table.lower i (projectionRange grid i (k.val*4) 4) (2*grid.cap) table.bins := by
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
  have ph : SexticCubic.angleCell 256 15 11 φ := by norm_num [SexticCubic.angleCell] at hφ ⊢; exact hφ
  have th : θ ∈ SexticCubic.angleCell 256 i 1 := ⟨hθ.1.le,hθ.2.le⟩
  have w := row.witness (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    F hF hd hcent φ β θ phase low hf hg th ph hk
  obtain ⟨c,hm,hr⟩ := witness_counts (by decide) w
  refine ⟨c,?_,?_⟩
  · exact bound.trans hm
  · simpa only [grid,missingSlicePair,angle_count_zero_eq,curveIntersectionCount,normalProjection,Set.mem_ofPred_eq,hd,Nat.reduceSub,Nat.cast_ofNat] using hr
