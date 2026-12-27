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
    piecesPass (grid.col a 8 i) grid.H grid.scale grid.cap n
      ((grid.third:ℤ)*65536) 0 ps && goodRows a (i+1) tail

theorem intervalBlock (a i : ℕ) (rows : List (ℕ × List Piece))
    (h : goodRows a i rows = true) :
    Block grid a 8 i (i + rows.length) (rows.map Prod.fst).sum := by
  refine ⟨rows.map Prod.fst, by rw [List.length_map], rfl, ?_⟩
  induction rows generalizing i with
  | nil => exact trivial
  | cons p tail ih =>
    rcases p with ⟨n, ps⟩
    simp only [goodRows, Bool.and_eq_true] at h
    exact ⟨⟨ps, h.1⟩, ih (i+1) h.2⟩

def b28_000 : List (ℕ × List Piece) := [
  (99,[segment 24197243 14 1 0x300c2e270f68508b89c3da0c12e270f68100b89c3d9fbf2e270f67cf8b89c3d9ebd2e270f678f0b89c3d9dbb2e270f674e8b89c3d9cb92e270f670e0b89c3d9bb72e270f66cd8b89c3d9ab5, segment 70320128 0 3 0x35610000000c0680000000c88]),
  (108,[segment 23594734 16 2 0xc03800000041802d00ddc8910b4037721c32d00ddc8508b4037720c12d00ddc8100b403771fbf2d00ddc7cf8b403771ebc2d00ddc76e8b403771cb92d00ddc70e0b403771bb72d00ddc6cd8b403771ab52d00ddc68d00000004180, segment 70320128 1 3 0xd584000000300a00000010c000000004180]),
  (113,[segment 22382142 11 2 0x2f9000000010c00aac31f23462ab0c7c890caac31f21412ab0c7c80fcaac31f1f3d2ab0c7c78ecaac31f1d392ab0c7c70dcaac31f1b352ab0c7c68cc0000004300, segment 24585098 1 3 0xd3800000002f8b000000114000000004300, segment 70320128 1 3 0xd5800000002f8c000000016000000004300]),
  (117,[segment 22103552 13 2 0x2f9100000011000a8a30023c72a28c008d18a8a30022c52a28c008910a8a30021c22a28c008300a8a3001fbe2a28c007af0a8a3001dba2a28c0072e0a8a3001bb62a28c006ad00000004400, segment 24281196 1 3 0xd3800000002f91000000020000000004500, segment 70320128 1 3 0xd5800000002f93000000024000000004500]),
  (119,[segment 21831677 13 2 0x2f9300000011400a68ffea3c729a3ffa8d18a68ffea2c529a3ffa8910a68ffea1c229a3ffa8300a68ffe9fbe29a3ffa7af0a68ffe9dba29a3ffa72e0a68ffe9bb629a3ffa6ad00000004500, segment 23954135 1 3 0xd3800000002f95000000028000000004600, segment 70320128 1 3 0xd3800000002f9700000002c000000004680]),
  (120,[segment 21544410 11 2 0x2f9400000011800a45eed23c72917bb48d18a45eed22432917bb48504a45eed203f2917bb47cf4a45eed1e3b2917bb474e4a45eed1c372917bb46cd40000004600, segment 23624234 1 3 0xd1800000002f9800000002e000000004700, segment 70320128 1 3 0xd3800000002f9a000000032000000004780]),
  (123,[segment 22412805 13 8 0x2f9500000012850000000499300000012448000000489100000012040000000478f00000011c00aaff02a1c32abfc0a8508aaff02a0c12abfc0a8100aaff029fbf2abfc0a7cf8aaff029ebd2abfc0a78f0aaff029dbb2abfc0a74e8aaff029cb92abfc0a70e00000004700, segment 70320128 1 3 0xd1800000002f9c000000036000000004880]),
  (124,[segment 21722876 12 5 0x2f1600000012a500000004992000000122400000004780296edf88910a5bb7e21c3296edf88508a5bb7e20c1296edf88100a5bb7e1fbf296edf87cf4a5bb7e1e3b296edf874e8a5bb7e1cb9296edf870e00000004780, segment 22906516 1 3 0xd1800000002f9e00000003a000000004900, segment 70320128 1 3 0xd1800000002f9f00000003c000000004980])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb28_000 : Block grid 28 8 0 8 923 :=
  intervalBlock 28 0 b28_000 (by decide +kernel)

def b28_008 : List (ℕ × List Piece) := [
  (126,[segment 21511123 14 4 0xbc600000004b9500000012848000000488029077a68910a41de9a1c329077a68508a41de9a0c129077a68100a41de99fbf29077a67cf8a41de99ebd29077a678f0a41de99dbb29077a674e8a41de99cb929077a670e00000004880, segment 22540972 1 3 0xd1800000002fa000000003e000000004a00, segment 70320128 1 3 0xd1800000002fa1000000040000000004a80]),
  (127,[segment 21183254 13 4 0x2f1c000000136600000004b9400000012600a19d8b2244286762c870ca19d8b2142286762c8304a19d8b2040286762c7efca19d8b1f3e286762c7af4a19d8b1e3c286762c76eca19d8b1d3a286762c72e40000004980, segment 70320128 1 3 0xcf7c0000002f22000000042000000004b00]),
  (129,[segment 20507686 12 3 0x2e9a000000132540000004a00271d84c8b149c76132244271d84c870c9c76132142271d84c83049c7613203f271d84c7cf49c76131e3b271d84c74e89c76131cb9271d84c70e00000004a00, segment 21736031 1 3 0xcf7c0000002f23000000044000000004c00, segment 70320128 1 3 0xcf7c0000002f25000000048000000004c00]),
  (129,[segment 20252976 13 3 0xba740000004e1700000012c009a8498224426a1260870c9a8498214226a126083049a8498204026a12607efc9a84981f3e26a12607af49a84981e3c26a126076ec9a84981d3a26a126072e40000004b00, segment 70320128 1 3 0xcd7c0000002f25000000048000000004c80]),
  (131,[segment 19976033 13 3 0xba800000004f99000000130009867b0a2442619ec2870c9867b0a1422619ec283049867b0a0402619ec27efc9867b09f3e2619ec27af49867b09e3c2619ec276ec9867b09d3a2619ec272e40000004c00, segment 20886267 1 3 0xcd7c0000002f2700000004c000000004d80, segment 70320128 1 3 0xcd7c0000002f2800000004e000000004d80]),
  (131,[segment 19380751 13 3 0xb888000000509a0000001320093dd07a2c524f741e891093dd07a1c324f741e850893dd07a0c124f741e810093dd079fbf24f741e7cf893dd079ebd24f741e78f093dd079dbb24f741e74e80000004c80, segment 20432209 1 3 0xcb780000002ea800000004e000000004e00, segment 70320128 1 3 0xcd7c0000002f29000000050000000004e80]),
  (133,[segment 19095640 13 3 0xb894000000521c0000001360091b02c2244246c0b0870c91b02c2142246c0b0830491b02c2040246c0b07efc91b02c1f3e246c0b07af491b02c1e3c246c0b076ec91b02c1d3a246c0b072e40000004d80, segment 70320128 1 3 0xcb780000002ea9000000150000000004f00]),
  (133,[segment 18496649 13 3 0xb69c000000531d000000138008d1e44a2c5234791289108d1e44a1c3234791285088d1e44a0c1234791281008d1e449fbf23479127cf88d1e449ebd234791278f08d1e449dbb234791274e80000004e00, segment 70320128 1 3 0xc9780000002eab000000154000000004f80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb28_008 : Block grid 28 8 8 16 1039 :=
  intervalBlock 28 8 b28_008 (by decide +kernel)

def b28_016 : List (ℕ × List Piece) := [
  (134,[segment 18080841 12 2 0xb67c0000004f00227c892891089f224a1c3227c892850889f224a0c1227c892810089f2249fbf227c8927cf889f2249ebd227c89278f089f2249dbb227c89274e80000004f00, segment 18898395 1 3 0xc9740000002e2d000000158000000005000, segment 70320128 1 3 0xc9780000002ead000000158000000005000]),
  (134,[segment 17440696 12 2 0xb4800000004f802143f708b14850fdc22442143f70870c850fdc21422143f708304850fdc20402143f707efc850fdc1f3e2143f707af4850fdc1e3c2143f7076ec0000004f80, segment 18294512 1 3 0xc7740000002e2e00000015a000000005080, segment 70320128 1 3 0xc7740000002e2f00000015c000000005080]),
  (134,[segment 17101002 10 2 0xb4880000005080209e194891082786521c3209e194850882786520c1209e19481008278651fbf209e1947cf88278651ebd209e19478f00000005080, segment 70320128 1 3 0xc5740000002e3000000015e000000005100]),
  (133,[segment 16398567 9 2 0x2ca3000000144007d1c73a2441f471ce870c7d1c73a1421f471ce83047d1c73a0401f471ce7efc7d1c739f3e1f471ce7af40000005100, segment 17012847 1 3 0xc3700000002db1000000160000000005100, segment 70320128 1 3 0xc5700000002db2000000162000000005180]),
  (134,[segment 15867543 10 2 0xb09000000051801e43d2e8910790f4ba1c31e43d2e8508790f4ba0c11e43d2e8100790f4b9fbf1e43d2e7cf8790f4b9ebd1e43d2e78f00000005180, segment 70320128 1 3 0xc3700000002db3000000164000000005180]),
  (135,[segment 15668220 9 2 0x2c2600000014a007789fe204000000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c00000005280, segment 70320128 1 3 0xc16c0000002d34000000166000000005280]),
  (130,[segment 15604983 4 2 0xae9c0000005300000000170e00000005bb700000016cd80000005300, segment 16022325 1 2 0x2d3600000016a000000005300, segment 70320128 1 2 0x2d3600000016a000000005300]),
  (136,[segment 15601003 10 2 0xaca00000005380000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c00000005380, segment 70320128 1 3 0xbf680000002cb700000016c000000005380])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb28_016 : Block grid 28 8 16 24 1070 :=
  intervalBlock 28 16 b28_016 (by decide +kernel)

def b28_024 : List (ℕ × List Piece) := [
  (136,[segment 15692843 9 2 0x2b29000000150000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c40000005400, segment 70320128 1 3 0xbd680000002cb9000000170000000005400]),
  (136,[segment 15569804 9 2 0x2aaa000000152000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c40000005480, segment 70320128 1 3 0xbb680000002cba000000172000000005480]),
  (133,[segment 15410159 5 2 0x2a2c000000156000000005cb9000000170e00000005bb700000016cd80000005580, segment 15910842 1 2 0x2c3b000000174000000005580, segment 70320128 1 2 0x2c3c000000176000000005580]),
  (133,[segment 15211368 5 2 0x29ad000000158000000005cb9000000170e00000005bb700000016cd80000005600, segment 15805989 1 2 0x2bbc000000176000000005600, segment 70320128 1 2 0x2c3d000000178000000005600]),
  (138,[segment 15107953 10 2 0xa4b80000005680000000174e80000005cb9000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c80000005680, segment 70320128 1 3 0xb7600000002bbe00000017a000000005680]),
  (138,[segment 14973971 10 2 0xa2bc0000005700000000174e80000005cb9000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c80000005700, segment 70320128 1 3 0xb5600000002bbf00000017c000000005700]),
  (138,[segment 14717060 10 2 0xa0c00000005780000000174e80000005cb9000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c80000005780, segment 70320128 1 3 0xb35c0000002b3f00000017c000000005780]),
  (137,[segment 14626073 9 2 0x283000000015e000000005d3a000000172e40000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005780, segment 70320128 1 3 0xb1580000002ac000000017e000000005780])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb28_024 : Block grid 28 8 24 32 1089 :=
  intervalBlock 28 24 b28_024 (by decide +kernel)

def b28_032 : List (ℕ × List Piece) := [
  (135,[segment 14391663 7 2 0x27b1000000160000000005d3a000000172e40000005c3800000016edc0000005b3600000016ad40000005800, segment 70320128 1 2 0x2ac1000000180000000005800]),
  (135,[segment 14040847 6 2 0x9cc80000005880000000174e80000005cb9000000170e00000005bb700000016ad00000005880, segment 70320128 1 2 0x2a42000000182000000005880]),
  (135,[segment 13321165 5 2 0x2633000000164000000005e3c000000170dc0000005b35000000168cc0000005900, segment 14414548 1 2 0x29c2000000182000000005900, segment 70320128 1 2 0x29c3000000184000000005900]),
  (134,[segment 13025693 4 2 0x96cc0000005900000000172e00000005bb600000016acc0000005900, segment 14138217 1 2 0x2943000000184000000005900, segment 70320128 1 2 0x29c3000000184000000005900]),
  (134,[segment 12707102 4 2 0x94d00000005980000000174e40000005c3700000016cd00000005980, segment 13845220 1 2 0x28c3000000184000000005980, segment 70320128 1 2 0x2944000000186000000005980]),
  (134,[segment 12364737 4 3 0x654a000000092d40000005a00000000178f00000005cb800000016ed40000005a00, segment 70320128 1 2 0x2843000000184000000005a00]),
  (133,[segment 11998144 4 3 0x64c9000000090d40000005a00000000178f00000005cb800000016ed40000005a00, segment 70320128 1 2 0x27c4000000186000000005a00]),
  (133,[segment 11125157 3 3 0x1932400000023b600000016a000000005dba000000172d80000005a80, segment 12888265 1 2 0x2744000000186000000005a80, segment 70320128 1 2 0x27c5000000188000000005a80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb28_032 : Block grid 28 8 32 40 1073 :=
  intervalBlock 28 32 b28_032 (by decide +kernel)

def b28_040 : List (ℕ × List Piece) := [
  (133,[segment 10682144 3 3 0x18f1800000022b600000016a000000005e3b000000174d80000005a80, segment 12546155 1 3 0x19f3c00000066c4000000186000000005a80, segment 70320128 1 2 0x6745000000188000000005a80]),
  (131,[segment 10207630 2 3 0x63c5000000188dc0000001b00000000174d80000005a80, segment 12191022 1 2 0x6644000000186000000005a80, segment 70320128 1 2 0x66c5000000188000000005a80]),
  (132,[segment 9023347 2 3 0x6345000000188dc0000005b00000000178dc0000005b00, segment 11702813 1 3 0x1993000000065c3000000184000000005b00, segment 70320128 1 2 0x66c5000000188000000005b00]),
  (130,[segment 9008804 2 3 0x62c4000000186e00000001b80000000176dc0000005b00, segment 11328664 1 2 0x6543000000184000000005b00, segment 70320128 1 2 0x6645000000188000000005b00]),
  (129,[segment 8954475 2 4 0x18b140000006243000000184e00000001b80000000174dc0000005b00, segment 10833801 1 2 0x64c3000000184000000005b00, segment 70320128 1 2 0x6545000000188000000005b00]),
  (128,[segment 8242232 2 4 0x1891000000061c3000000184e40000001c00000000174dc0000005b00, segment 10331408 1 2 0x6443000000184000000005b00, segment 70320128 1 2 0x64c4000000186000000005b00]),
  (127,[segment 7484272 2 4 0x1870c0000006142000000182e40000001c00000000174dc0000005b00, segment 9612250 1 2 0x63c2000000182000000005b00, segment 70320128 1 2 0x6444000000186000000005b00]),
  (126,[segment 7423998 3 4 0x614200000018304000000603800000006e000000005dbb000000172dc0000005b00, segment 9297949 1 2 0x6342000000182000000005b00, segment 70320128 1 2 0x63c3000000184000000005b00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb28_040 : Block grid 28 8 40 48 1036 :=
  intervalBlock 28 40 b28_040 (by decide +kernel)

def b28_048 : List (ℕ × List Piece) := [
  (122,[segment 6622323 2 2 0x17edc0000005b00000000172dc0000005b00, segment 8759044 1 2 0x6241000000180000000005b00, segment 70320128 1 1 0x184000000005b00]),
  (121,[segment 5754082 2 2 0x17cdc0000005b00000000172dc0000005b00, segment 7792075 1 2 0x61c000000017e000000005b00, segment 8192431 1 1 0x182000000005b00, segment 70320128 1 1 0x182000000005b00]),
  (120,[segment 5691925 2 2 0x17adc0000005b00000000172dc0000005b00, segment 7587545 1 2 0x614000000017e000000005b00, segment 70320128 1 1 0x180000000005b00]),
  (119,[segment 4751121 2 2 0x178dc0000005b00000000172dc0000005b00, segment 6931541 1 2 0x603e00000017a000000005b00, segment 70320128 1 1 0x17e000000005b00]),
  (118,[segment 4677641 2 3 0x5ebd000000176d80000005a80000000170d80000005a80, segment 6706117 1 2 0x5fbe00000017a000000005a80, segment 70320128 1 1 0x17e000000005a80]),
  (115,[segment 4589988 2 2 0x174d80000005a8000000016ed80000005a80, segment 6036389 1 1 0x178000000005a80, segment 70320128 1 1 0x17c000000005a80]),
  (115,[segment 2468011 2 2 0x172d80000005a80000000170d80000005a80, segment 4486388 1 2 0x5e3b000000174000000005a80, segment 5262344 1 1 0x178000000005a80, segment 70320128 1 1 0x178000000005a80]),
  (112,[segment 3445864 2 2 0x170d40000005a0000000016cd40000005a00, segment 70320128 1 1 0x174000000005a00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb28_048 : Block grid 28 8 48 56 942 :=
  intervalBlock 28 48 b28_048 (by decide +kernel)

def b28_056 : List (ℕ × List Piece) := [
  (111,[segment 2236888 2 2 0x16ed40000005a0000000016cd40000005a00, segment 4227673 1 2 0x5d3a000000170000000005a00, segment 70320128 1 1 0x174000000005a00]),
  (109,[segment 2079884 2 2 0x16cd0000000598000000016ad00000005980, segment 3171955 1 2 0x5c3800000016e000000005980, segment 4068345 1 1 0x170000000005980, segment 70320128 1 1 0x172000000005980]),
  (107,[segment 3017130 2 3 0x5b3600000016acc0000005900000000168d00000005900, segment 70320128 1 1 0x16e000000005900]),
  (106,[segment 2853765 2 3 0x5ab5000000168cc0000005900000000166cc0000005900, segment 70320128 1 1 0x16c000000005900]),
  (104,[segment 2680947 2 3 0x5a34000000166c80000005880000000164c80000005880, segment 70320128 1 1 0x16a000000005880]),
  (101,[segment 1301465 2 2 0x164c40000005800000000164c80000005800, segment 2498199 1 1 0x166000000005800, segment 70320128 1 1 0x168000000005800]),
  (98,[segment 1053007 1 2 0x58b000000015e000000005780, segment 2304140 1 1 0x162000000005780, segment 70320128 1 1 0x166000000005780]),
  (97,[segment 2091276 2 2 0x160bc000000570000000015ebc0000005700, segment 70320128 1 1 0x164000000005700])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb28_056 : Block grid 28 8 56 64 833 :=
  intervalBlock 28 56 b28_056 (by decide +kernel)

def b28_064 : List (ℕ × List Piece) := [
  (95,[segment 1852722 2 3 0x57af00000015cb8000000568000000015cb80000005680, segment 70320128 1 1 0x160000000005680]),
  (93,[segment 1575670 2 3 0x572e00000015ab4000000560000000015ab40000005600, segment 70320128 1 1 0x15e000000005600]),
  (90,[segment 1237817 2 2 0x158b00000005580000000158b00000005580, segment 70320128 1 1 0x15a000000005580]),
  (87,[segment 70320128 1 2 0x55ab000000154000000005500]),
  (85,[segment 1962505 2 3 0x552a000000152a40000005400000000152a40000005400, segment 70320128 1 1 0x156000000005400]),
  (82,[segment 1496203 2 2 0x150a00000005380000000150a00000005380, segment 70320128 1 1 0x152000000005380]),
  (79,[segment 70320128 1 2 0x53a700000014c000000005300]),
  (76,[segment 2047371 2 2 0x14a94000000520000000014a940000005200, segment 70320128 1 1 0x14e000000005200])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb28_064 : Block grid 28 8 64 72 687 :=
  intervalBlock 28 64 b28_064 (by decide +kernel)

def b28_072 : List (ℕ × List Piece) := [
  (73,[segment 70320128 1 2 0x5224000000146000000005180]),
  (70,[segment 2325544 2 2 0x144880000005080000000144880000005080, segment 70320128 1 1 0x146000000005080]),
  (67,[segment 3432112 2 3 0x50a1000000140800000004f80000000140800000004f80, segment 70320128 1 1 0x144000000004f80]),
  (62,[segment 1902916 1 2 0x4f9e00000013a000000004e80, segment 4446576 1 1 0x13e000000004e80, segment 70320128 1 1 0x142000000004e80]),
  (60,[segment 2756603 2 2 0x13a740000004e0000000013a740000004e00, segment 70320128 1 1 0x13c000000004e00]),
  (56,[segment 3378419 2 2 0x1366c0000004d000000001366c0000004d00, segment 70320128 1 1 0x138000000004d00]),
  (52,[segment 3604389 2 2 0x132640000004c00000000132640000004c00, segment 70320128 1 1 0x134000000004c00]),
  (53,[segment 149067 2 3 0x1d3600000012e580000004a800048c9672e00000004a80, segment 3086467 1 3 0x76d40000004b9700000012c000000004a80, segment 70320128 1 2 0x1f2e00000012e000000004a80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb28_072 : Block grid 28 8 72 80 493 :=
  intervalBlock 28 72 b28_072 (by decide +kernel)

def b28_080 : List (ℕ × List Piece) := [
  (57,[segment 826026 2 4 0x7cc80000004a95000000128500000004980019355470dc0000004980, segment 6190951 1 2 0x1f2f000000128000000004980, segment 70320128 1 2 0x202800000012a000000004980]),
  (57,[segment 1393070 2 3 0x202f00000012444000000480002a835c72dc0000004800, segment 1607739 1 2 0x20ac000000122000000004800, segment 2790402 1 2 0x20ab000000122000000004800, segment 70320128 1 2 0x20aa000000122000000004800]),
  (56,[segment 2011581 3 2 0x20ac00000011a000f58de9db903d637a70d80000004680, segment 2314910 1 2 0x212800000011c000000004680, segment 8200055 1 2 0x212800000011c000000004680, segment 70320128 1 2 0x21a200000011e000000004680]),
  (57,[segment 2673144 4 3 0x21a90000001162c000000450005193f074e41464fc1c3605193f06ad00000004500, segment 3007629 1 3 0x8f1000000021a5000000114000000004500, segment 70320128 1 3 0x8f1000000021a5000000114000000004500]),
  (48,[segment 3322080 5 2 0x2227000000108001958701d3906561c070dc1958701b3506561c068cc0000004200, segment 3695523 1 3 0x911800000022a3000000108000000004200, segment 70320128 1 3 0x931800000022a2000000108000000004200]),
  (43,[segment 3831002 4 1 0x22a5074e9b476e81d3a6d1cb7074e9b46cd01d3a6d19b2, segment 4320745 0 2 0x951800000022a0, segment 4329380 0 2 0x951c0000002320, segment 70320128 0 2 0x9518000000229f]),
  (46,[segment 4472954 6 1 0x232308880f476ec22203d1d3a08880f472e022203d1bb608880f46ad022203d19b2, segment 4926180 0 2 0x971c000000231e, segment 70320128 0 2 0x971c000000231d]),
  (50,[segment 4985066 7 1 0x8e882608751dbb09821d474e82608751cb809821d46ed42608751a3309821d464c42608751830, segment 70320128 0 2 0x9920000000239b])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb28_080 : Block grid 28 8 80 88 414 :=
  intervalBlock 28 80 b28_080 (by decide +kernel)

def b28_088 : List (ℕ × List Piece) := [
  (53,[segment 5364801 6 1 0x23a00a3b88278f028ee209dbb0a3b88274e028ee209bb50a3b88268c828ee2098b0, segment 6097792 0 2 0x9b240000002419, segment 70320128 0 2 0x9d240000002419]),
  (56,[segment 5888105 6 1 0x241e0b3b0d278f02cec349d390b3b0d270d82cec349ab30b3b0d264c42cec34982f, segment 6663554 0 2 0x9d280000002497, segment 70320128 0 2 0x9f280000002496]),
  (59,[segment 6323960 6 1 0x249d0c0fdf078f0303f7c1d380c0fdf06ed4303f7c1a320c0fdf062c0303f7c17ae, segment 7221912 0 2 0x9f280000002495, segment 70320128 0 2 0x9f280000002494]),
  (62,[segment 6728747 5 1 0x926c3356159db90cd585670d43356159a320cd585662bc335615972d, segment 7767069 0 2 0xa12c0000002513, segment 70320128 0 2 0xa12c0000002512]),
  (64,[segment 7341452 6 1 0x251a0e00b1876e83802c61cb70e00b186cd03802c619b10e00b1860bc3802c6172d, segment 8319976 0 2 0xa12c0000002511, segment 70320128 0 2 0xa32c0000002510]),
  (67,[segment 7884989 6 1 0x25980f0a17a76e83c285e9cb70f0a17a6cd03c285e99b10f0a17a60bc3c285e972d, segment 8848557 0 2 0xa330000000258f, segment 70320128 0 2 0xa530000000258e]),
  (70,[segment 8107221 6 1 0x25970f769aa7af43dda6a9db90f769aa70d43dda6a9a310f769aa60b83dda6a96ac, segment 9372201 0 2 0xa530000000258d, segment 70320128 0 2 0xa530000000258c]),
  (72,[segment 8568675 6 1 0x25951057ec676e8415fb19cb71057ec66ccc415fb199301057ec65eb4415fb1962b, segment 9846929 0 3 0x29d30000000a534000000260c, segment 9882672 0 2 0xa734000000260b, segment 70320128 0 2 0xa734000000260a])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb28_088 : Block grid 28 8 88 96 503 :=
  intervalBlock 28 88 b28_088 (by decide +kernel)

def b28_096 : List (ℕ × List Piece) := [
  (74,[segment 9221493 8 1 0x26141196aea78f0465aba9dbb1196aea74e4465aba9c361196aea6acc465aba99301196aea5eb8465aba96ac, segment 10388004 0 2 0xa734000000260a, segment 70320128 0 2 0xa9340000002609]),
  (76,[segment 9463699 6 1 0x2613120cf2676e44833c99c35120cf2668c44833c9982e120cf265ab04833c995aa, segment 10890599 0 2 0xa7380000002688, segment 70320128 0 2 0xa9380000002687]),
  (78,[segment 9896138 6 1 0x269212e019476e84b80651cb612e01946ac84b806518af12e01945cb04b806515aa, segment 11357284 0 2 0xa9380000002687, segment 70320128 0 2 0xab380000002685]),
  (80,[segment 10370239 6 1 0x269013c797e76e84f1e5f9cb613c797e6ac84f1e5f98af13c797e5cb04f1e5f95aa, segment 11859447 0 2 0xa9380000002685, segment 70320128 0 2 0xab380000002684]),
  (83,[segment 10732036 7 1 0x9a3c51e1021e3b147840874e051e1021bb4147840866c051e10217ad147840858ac51e1021529, segment 12322203 0 3 0x2b560000000ab3c0000002704, segment 70320128 0 2 0xad3c0000002702]),
  (84,[segment 11146758 7 1 0x9a38550b031e3c1542c0c76e4550b031c351542c0c68c4550b03182e1542c0c5aac550b031529, segment 12790029 0 2 0xab3c0000002702, segment 70320128 0 2 0xad3c0000002701]),
  (86,[segment 11526504 7 1 0x9c3457f0b41dba15fc2d072dc57f0b41b3315fc2d064bc57f0b4172c15fc2d056a857f0b414a8, segment 13236361 0 3 0x2bd70000000ab3c0000002701, segment 13255189 0 2 0xad3c0000002700, segment 70320128 0 2 0xad3c0000002700]),
  (87,[segment 11907414 7 1 0x9c305ad8ab1dba16b62ac72dc5ad8ab1b3316b62ac64bc5ad8ab172c16b62ac56a85ad8ab14a8, segment 13675998 0 2 0xad3c0000002700, segment 70320128 0 2 0xad3c0000002700])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb28_096 : Block grid 28 8 96 104 648 :=
  intervalBlock 28 96 b28_096 (by decide +kernel)

def b28_104 : List (ℕ × List Piece) := [
  (88,[segment 12340705 7 1 0x9c2c5e26f09dba1789bc272dc5e26f09b331789bc264bc5e26f0972c1789bc256a85e26f094a8, segment 14134677 1 2 0x2b4f00000009c005e26f08080, segment 70320128 0 2 0xaf3c0000002700]),
  (90,[segment 12636567 7 1 0x9c286068cb9dba181a32e72d86068cb9ab2181a32e62b86068cb96ab181a32e54a46068cb9427, segment 14546329 1 2 0x2b4f00000009c000000004100, segment 70320128 1 2 0x2bd000000009e000000004180]),
  (91,[segment 12970734 7 1 0x9c2462f5771dba18bd5dc72d862f5771ab218bd5dc62b862f57716ab18bd5dc54a462f5771427, segment 14969354 1 2 0x2b5000000009e000000004180, segment 70320128 1 2 0x2bd000000009e000000004280]),
  (92,[segment 13318012 7 1 0x9c20659bbe1dba1966ef872d8659bbe1ab21966ef862b8659bbe16ab1966ef854a4659bbe1427, segment 15382172 1 2 0x2b5000000009e000000004200, segment 70320128 1 2 0x2bd000000009e000000004300]),
  (93,[segment 13532264 7 1 0x9c20673e341db919cf8d070d4673e341a3119cf8d060b4673e34162a19cf8d052a0673e3413a6, segment 15778522 1 2 0x2b5000000009e000000004280, segment 70320128 1 2 0x2bd000000009e000000004380]),
  (95,[segment 13940736 8 1 0x27071a970007af46a5c001db91a9700070d46a5c001a311a9700060b46a5c00162a1a9700052a06a5c0013a6, segment 16182674 1 2 0x2b5000000009e000000004380, segment 70320128 1 2 0x2bd000000009e000000004400]),
  (95,[segment 14017073 6 1 0x27061abc46278e86af1189cb51abc46268c06af11897ac1abc46256a46af1189427, segment 16539200 1 2 0x2b5000000009e000000004380, segment 70320128 1 2 0x2bd000000009e000000004500]),
  (97,[segment 14395133 7 1 0x9c146dd37e9ebc1b74dfa76e46dd37e9c351b74dfa68c06dd37e97ac1b74dfa56a46dd37e9427, segment 16918380 1 2 0x2b5000000009e000000004480, segment 70320128 1 2 0x2bd000000009e000000004580])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb28_104 : Block grid 28 8 104 112 741 :=
  intervalBlock 28 104 b28_104 (by decide +kernel)

def b28_112 : List (ℕ × List Piece) := [
  (98,[segment 14621014 7 1 0x9c146f8cab1e3a1be32ac72d46f8cab1a301be32ac5eb06f8cab15a91be32ac509c6f8cab1325, segment 17268845 1 2 0x2b5000000009e000000004500, segment 70320128 1 2 0x2bd000000009e000000004600]),
  (99,[segment 15052236 8 1 0x27041cb5b9878ec72d6e61d381cb5b986ed072d6e619b01cb5b985eb072d6e615a90000001509c72d6e61325, segment 17617426 1 2 0x2b5000000009e000000004580, segment 70320128 1 2 0x2bd000000009e000000004680]),
  (100,[segment 15531168 9 1 0x9c0c767e501e3c1d9f94076e8767e501cb71d9f9406ccc767e50192f1d9f9405cb0767e5015a90000001509c0000005325, segment 17955777 1 2 0x2b5000000009e000000004600, segment 70320128 1 2 0x2bd000000009e000000004700]),
  (101,[segment 15789335 9 1 0x9c0c78768b9dba1e1da2e72dc78768b9b331e1da2e64bc78768b972c1e1da2e56a4000000542700000014c940000005223, segment 18290851 1 2 0x2b5000000009e000000004680, segment 18348256 1 2 0x2bd000000009e000000004780, segment 70320128 1 2 0x2bd000000009e000000004780]),
  (102,[segment 16321572 9 1 0x9c087c86121d381f218486ed07c861219b01f218485eb47c8612162a000000152a000000053a600000014a9000000051a2, segment 18655112 1 2 0x2b4f00000009c000000004700, segment 70320128 1 2 0x2bd000000009e000000004800]),
  (103,[segment 16374896 9 1 0x9a087cee381d391f3b8e070d47cee381a311f3b8e060b4000000562a0000001529c00000053240000001468800000050a0, segment 18969438 1 2 0x2b4f00000009c000000004780, segment 70320128 1 2 0x2bd000000009e000000004880]),
  (104,[segment 16641973 9 1 0x9a047ef7da9dba1fbdf6a72dc7ef7da9b331fbdf6a64bc000000572c000000156a4000000542600000014a8c0000005121, segment 19309816 1 2 0x2b4f00000009c000000004800, segment 70320128 1 2 0x2bcf00000009c000000004900]),
  (105,[segment 16725821 8 1 0x26811fe6e7a76e47f9b9e9c351fe6e7a68c47f9b9e982d000000158a800000054a600000014a8c0000005120, segment 19799843 1 3 0xad580000002acf00000009c000000004880, segment 70320128 1 2 0x2b4f00000009c000000004a00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb28_112 : Block grid 28 8 112 120 812 :=
  intervalBlock 28 112 b28_112 (by decide +kernel)

def b28_120 : List (ℕ × List Piece) := [
  (104,[segment 16757051 7 1 0x98047fd89d9d371ff62766cc87fd89d98ae00000015aa800000054a600000014a88000000509f, segment 20287765 1 2 0x2acf00000009c000000004880, segment 70320128 1 2 0x2b4f00000009c000000004a80]),
  (106,[segment 16731979 7 1 0x98047fa7a59d371fe9e966cc800000058ae00000015aa40000005424000000146800000004f9d, segment 20728876 2 3 0x2ad50000000a938000000268000000015ab40000004900, segment 70320128 1 2 0x2b4f00000009c000000004b00]),
  (107,[segment 18565775 9 1 0x98008da5479b35000000168cc0000005931000000160b800000056ab0000001549c0000005324000000146840000004380, segment 21206888 1 2 0x2ace00000009a000000004a00, segment 21305712 1 2 0x2ace00000009a000000004b80, segment 70320128 1 2 0x2b4e00000009a000000004b80]),
  (108,[segment 19230070 9 1 0x960092b6bb1b36000000164c4000000582e00000015aac000000552800000014e940000005222000000142800000004580, segment 21715743 1 2 0x2a4e00000009a000000004b00, segment 70320128 1 2 0x2ace00000009a000000004c00]),
  (109,[segment 20008045 8 1 0x2580000000164c4000000582f00000015cb000000055a90000001509800000052a3000000144840000004700, segment 22158033 1 2 0x2a4d000000098000000004b80, segment 70320128 1 2 0x2ace00000009a000000004c80]),
  (110,[segment 20689055 10 1 0x2500000000168d000000059b3000000164c8000000582f00000015cb4000000562a0000001529c0000005324000000146880000004800, segment 22588867 1 2 0x2a4d000000098000000004c00, segment 70320128 1 2 0x2a4d000000098000000004d00]),
  (110,[segment 20987822 8 1 0x2480000000168d0000000582f00000015cb000000055a90000001509800000052a3000000144840000004900, segment 23010842 1 2 0x29cd000000098000000004c80, segment 70320128 1 2 0x2a4d000000098000000004d80]),
  (111,[segment 21692484 9 1 0x920000000059b3000000164c800000057ae00000015ab000000055a90000001509800000052a4000000146880000004a00, segment 23424757 1 2 0x29cc000000096000000004d00, segment 70320128 1 2 0x29cc000000096000000004e00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb28_120 : Block grid 28 8 120 128 865 :=
  intervalBlock 28 120 b28_120 (by decide +kernel)

def b28_128 : List (ℕ × List Piece) := [
  (111,[segment 22262446 10 1 0x2400000000164c800000058b1000000160c0000000572d000000158ac00000055290000001509c00000053250000001488c0000004b00, segment 23755584 1 2 0x294c000000096000000004d80, segment 70320128 1 2 0x29cc000000096000000004e00]),
  (111,[segment 22743173 9 1 0x900000000058b1000000160c000000057af00000015ab000000055aa000000152a000000053a600000014a900000004c00, segment 23988388 1 2 0x28cb000000094000000004e00, segment 70320128 1 2 0x294b000000094000000004e80]),
  (111,[segment 22848589 9 1 0x8e0000000058b1000000160c000000057af00000015ab000000055aa000000152a000000053a600000014a900000004c80, segment 24181312 1 2 0x28cb000000094000000004e00, segment 70320128 1 2 0x28cb000000094000000004e80]),
  (110,[segment 23299794 8 1 0x2300000000160c000000057af00000015cb8000000562b000000154a4000000542700000014c940000004d80, segment 24430890 1 2 0x284a000000092000000004e00, segment 70320128 1 2 0x284a000000092000000004f00]),
  (109,[segment 23473334 6 1 0x228000000015ab000000055aa000000152a000000053a600000014a900000004e00, segment 24627759 1 2 0x27c9000000090000000004e00, segment 24652655 1 2 0x284a000000092000000004f00, segment 70320128 1 2 0x284a000000092000000004f00]),
  (109,[segment 23991965 8 1 0x228000000015cb800000056ad000000158b000000055ab000000154a800000054a800000014e980000004e80, segment 24845562 1 2 0x2749000000090000000004e80, segment 70320128 1 2 0x27c9000000090000000004f00]),
  (110,[segment 24192497 9 1 0x8800000000572e00000015ab4000000562c000000156ac00000055290000001509c000000532600000014a940000004f00, segment 25023344 1 2 0x274800000008e000000004f00, segment 70320128 1 2 0x274800000008e000000004f00]),
  (110,[segment 24554237 11 1 0x860000000056ad000000158b000000055ab000000154a800000054a9000000150a000000053a700000014c9800000052a5000000148900000004f80, segment 70320128 1 2 0x26c700000008c000000004f80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb28_128 : Block grid 28 8 128 136 881 :=
  intervalBlock 28 128 b28_128 (by decide +kernel)

def b28_136 : List (ℕ × List Piece) := [
  (110,[segment 24605414 11 1 0x840000000056ad000000158b000000055ab000000154a800000054a9000000150a000000053a700000014c9800000052a5000000148900000005000, segment 70320128 1 2 0x264700000008c000000005000]),
  (110,[segment 24935714 10 2 0x185080000002080000000158b000000055ab000000154a800000054a9000000150a000000053a700000014c9800000052a5000000148900000005080, segment 70320128 1 2 0x25c600000008a000000005080]),
  (109,[segment 24959786 10 2 0x183040000002000000000158b000000055ab000000154a800000054a9000000150a000000053a700000014c9800000052a5000000148900000005080, segment 70320128 1 2 0x2545000000088000000005080]),
  (109,[segment 24948341 10 2 0x181000000001f80000000158b000000055ab000000154a800000054a9000000150a000000053a700000014c9800000052a5000000148900000005100, segment 70320128 1 2 0x24c4000000086000000005100]),
  (108,[segment 24900232 7 2 0x5fbf00000007c00000000562c000000156ac000000552a000000152a4000000542700000014c940000005180, segment 70320128 1 2 0x63c3000000084000000005180]),
  (107,[segment 24806300 6 2 0x17cf80000001e80000000158b000000055ab000000152a000000053a600000014a900000005180, segment 70320128 1 2 0x6342000000082000000005180]),
  (107,[segment 24107303 5 2 0x5ebd0000000780000000056ad000000156a800000054a800000014e940000005200, segment 26008786 1 2 0x22c1000000080000000005200, segment 70320128 1 2 0x62c2000000082000000005200]),
  (106,[segment 24453131 6 2 0x178f00000001d80000000158b000000055ab000000154a4000000542700000014c940000005200, segment 70320128 1 2 0x224000000007e000000005200])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb28_136 : Block grid 28 8 136 144 866 :=
  intervalBlock 28 136 b28_136 (by decide +kernel)

def b28_144 : List (ℕ × List Piece) := [
  (104,[segment 24156599 5 2 0x5dbb00000007400000000562c000000156ac00000054a800000014e940000005200, segment 70320128 1 2 0x613f00000007c000000005200]),
  (103,[segment 23755106 5 2 0x5d3a00000007200000000562c000000156ac00000054a800000014e940000005200, segment 26106338 1 2 0x20be00000007a000000005200, segment 70320128 1 2 0x60be00000007a000000005200]),
  (101,[segment 24037471 4 2 0x172e40000001c00000000156ac00000054a800000014e940000005200, segment 70320128 1 2 0x5fbd000000078000000005200]),
  (98,[segment 22590842 3 1 0x6c000000005529000000150980000005280, segment 26020443 1 2 0x1f3b000000074000000005280, segment 70320128 1 1 0x76000000005280]),
  (96,[segment 22836446 3 1 0x6a0000000054a800000014e940000005200, segment 25994853 1 2 0x5e3a000000072000000005200, segment 70320128 1 1 0x74000000005200]),
  (93,[segment 21971172 2 1 0x1a0000000014e940000005200, segment 25923661 1 1 0x6e000000005200, segment 70320128 1 1 0x170000000005200]),
  (95,[segment 22137736 3 2 0x5a330000000640000000054a800000014e940000005200, segment 70320128 1 2 0x5cb700000006c000000005200]),
  (92,[segment 20952790 3 1 0x620000000054a800000014e940000005200, segment 25540763 1 2 0x5bb5000000168000000005200, segment 70320128 1 1 0x16c000000005200])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb28_144 : Block grid 28 8 144 152 782 :=
  intervalBlock 28 144 b28_144 (by decide +kernel)

def b28_152 : List (ℕ × List Piece) := [
  (91,[segment 20981431 3 2 0x58b000000005e00000000542700000014c900000005180, segment 25558228 1 2 0x5b34000000166000000005180, segment 70320128 1 2 0x5bb5000000168000000005180]),
  (89,[segment 20943767 3 2 0x582f00000005c00000000542800000014c900000005180, segment 70320128 1 2 0x5a32000000162000000005180]),
  (86,[segment 19059571 3 2 0x572d0000000580000000053a600000014a8c0000005100, segment 25206555 1 2 0x593000000015e000000005100, segment 70320128 1 1 0x164000000005100]),
  (84,[segment 18693469 2 2 0x15ab0000000158000000014a8c0000005100, segment 24572877 1 2 0x582f00000015c000000005100, segment 70320128 1 1 0x160000000005100]),
  (81,[segment 18146778 2 2 0x156a80000001480000000148880000005080, segment 24523147 1 2 0x572d000000158000000005080, segment 70320128 1 1 0x15c000000005080]),
  (77,[segment 19668590 2 2 0x152a00000001380000000144840000005000, segment 24412554 1 1 0x156000000005000, segment 70320128 1 1 0x15a000000005000]),
  (76,[segment 18842474 3 2 0x542700000004c0000000051a3000000142800000004f80, segment 24223739 1 2 0x55aa000000152000000004f80, segment 70320128 1 1 0x156000000004f80]),
  (73,[segment 17615728 3 2 0x53250000000480000000051220000001407c0000004f00, segment 23905300 1 2 0x54a800000014e000000004f00, segment 70320128 1 1 0x152000000004f00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb28_152 : Block grid 28 8 152 160 657 :=
  intervalBlock 28 152 b28_152 (by decide +kernel)

def b28_160 : List (ℕ × List Piece) := [
  (69,[segment 18854914 2 2 0x1488c000000110000000013e780000004e80, segment 70320128 1 1 0x14c000000004e80]),
  (66,[segment 16767856 2 2 0x14484000000100000000013c740000004e00, segment 22413296 1 2 0x5224000000146000000004e00, segment 70320128 1 1 0x148000000004e00]),
  (62,[segment 17433041 2 2 0x1407c0000000f000000001386c0000004d00, segment 23181855 1 2 0x5122000000142000000004d00, segment 70320128 1 1 0x144000000004d00]),
  (58,[segment 17628014 2 3 0x4f1e00000013a740000000e000000001366c0000004c80, segment 70320128 1 1 0x13e000000004c80]),
  (53,[segment 17057140 2 2 0x1366c0000000d00000000132640000004b80, segment 70320128 1 1 0x138000000004b80]),
  (49,[segment 19984458 2 3 0x4c99000000130600000000b8000000012c580000004a80, segment 70320128 1 1 0x134000000004a80]),
  (43,[segment 21544781 2 3 0x4b1600000012a540000000a000000001264c0000004900, segment 70320128 1 1 0x12e000000004900]),
  (36,[segment 15270610 1 2 0x4912000000022000000004800, segment 70320128 1 1 0x124000000004800])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb28_160 : Block grid 28 8 160 168 436 :=
  intervalBlock 28 160 b28_160 (by decide +kernel)

def b28_168 : List (ℕ × List Piece) := [
  (28,[segment 70320128 1 2 0x470e00000001a000000004600]),
  (17,[segment 70320128 1 1 0x10000000004380]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb28_168 : Block grid 28 8 168 176 45 :=
  intervalBlock 28 168 b28_168 (by decide +kernel)

def b28_176 : List (ℕ × List Piece) := [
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
theorem cb28_176 : Block grid 28 8 176 184 0 :=
  intervalBlock 28 176 b28_176 (by decide +kernel)

def b28_184 : List (ℕ × List Piece) := [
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
theorem cb28_184 : Block grid 28 8 184 192 0 :=
  intervalBlock 28 184 b28_184 (by decide +kernel)

def b28_192 : List (ℕ × List Piece) := [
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
theorem cb28_192 : Block grid 28 8 192 200 0 :=
  intervalBlock 28 192 b28_192 (by decide +kernel)

def b28_200 : List (ℕ × List Piece) := [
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
theorem cb28_200 : Block grid 28 8 200 208 0 :=
  intervalBlock 28 200 b28_200 (by decide +kernel)

def b28_208 : List (ℕ × List Piece) := [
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
theorem cb28_208 : Block grid 28 8 208 216 0 :=
  intervalBlock 28 208 b28_208 (by decide +kernel)

def b28_216 : List (ℕ × List Piece) := [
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
theorem cb28_216 : Block grid 28 8 216 224 0 :=
  intervalBlock 28 216 b28_216 (by decide +kernel)

def b28_224 : List (ℕ × List Piece) := [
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
theorem cb28_224 : Block grid 28 8 224 232 0 :=
  intervalBlock 28 224 b28_224 (by decide +kernel)

def b28_232 : List (ℕ × List Piece) := [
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
theorem cb28_232 : Block grid 28 8 232 240 0 :=
  intervalBlock 28 232 b28_232 (by decide +kernel)

def b28_240 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (6,[segment 202060 2 1 0x5070062a981224018aa60408, segment 70320128 0 1 0x586]),
  (9,[segment 487254 1 1 0x161403b7ab0488, segment 593104 0 1 0x604, segment 70320128 0 2 0x182c0000000503]),
  (11,[segment 883541 1 1 0x180c06bdaa8489, segment 70320128 0 1 0x602]),
  (12,[segment 1071444 1 1 0x1808082caa0489, segment 1138766 0 1 0x601, segment 70320128 0 1 0x600]),
  (13,[segment 1378620 1 1 0x18040000004306, segment 70320128 0 1 0x600])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb28_240 : Block grid 28 8 240 248 51 :=
  intervalBlock 28 240 b28_240 (by decide +kernel)

def b28_248 : List (ℕ × List Piece) := [
  (12,[segment 1708896 1 1 0x16040000004387, segment 70320128 0 1 0x580]),
  (11,[segment 1969149 1 1 0x14040000004387, segment 70320128 0 1 0x500]),
  (13,[segment 2368706 1 1 0x12000000004100, segment 70320128 1 1 0x12000000004100]),
  (12,[segment 2480619 1 1 0xe000000004180, segment 70320128 1 1 0x10e000000004180]),
  (13,[segment 70320128 1 3 0x10e1c000000430600000000a000000004200]),
  (10,[segment 1999614 1 2 0x4284000000106000000004180, segment 70320128 1 1 0x10a000000004180]),
  (7,[segment 70320128 1 2 0x4183000000104000000004100]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb28_248 : Block grid 28 8 248 256 78 :=
  intervalBlock 28 248 b28_248 (by decide +kernel)

def b28_256 : List (ℕ × List Piece) := [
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
theorem cb28_256 : Block grid 28 8 256 264 0 :=
  intervalBlock 28 256 b28_256 (by decide +kernel)

def b28_264 : List (ℕ × List Piece) := [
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
theorem cb28_264 : Block grid 28 8 264 272 0 :=
  intervalBlock 28 264 b28_264 (by decide +kernel)

def b28_272 : List (ℕ × List Piece) := [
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
theorem cb28_272 : Block grid 28 8 272 280 0 :=
  intervalBlock 28 272 b28_272 (by decide +kernel)

def b28_280 : List (ℕ × List Piece) := [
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
theorem cb28_280 : Block grid 28 8 280 288 0 :=
  intervalBlock 28 280 b28_280 (by decide +kernel)

def b28_288 : List (ℕ × List Piece) := [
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
theorem cb28_288 : Block grid 28 8 288 296 0 :=
  intervalBlock 28 288 b28_288 (by decide +kernel)

def b28_296 : List (ℕ × List Piece) := [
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
theorem cb28_296 : Block grid 28 8 296 304 0 :=
  intervalBlock 28 296 b28_296 (by decide +kernel)

def b28_304 : List (ℕ × List Piece) := [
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
theorem cb28_304 : Block grid 28 8 304 312 0 :=
  intervalBlock 28 304 b28_304 (by decide +kernel)

def b28_312 : List (ℕ × List Piece) := [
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
theorem cb28_312 : Block grid 28 8 312 320 0 :=
  intervalBlock 28 312 b28_312 (by decide +kernel)

def b28_320 : List (ℕ × List Piece) := [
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
theorem cb28_320 : Block grid 28 8 320 328 0 :=
  intervalBlock 28 320 b28_320 (by decide +kernel)

def b28_328 : List (ℕ × List Piece) := [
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
theorem cb28_328 : Block grid 28 8 328 336 0 :=
  intervalBlock 28 328 b28_328 (by decide +kernel)

def b28_336 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (15,[segment 70320128 1 2 0x438700000010c000000004300]),
  (24,[segment 12078841 1 2 0x460b000000114000000004500, segment 70320128 1 1 0x118000000004500])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb28_336 : Block grid 28 8 336 344 39 :=
  intervalBlock 28 336 b28_336 (by decide +kernel)

def b28_344 : List (ℕ × List Piece) := [
  (31,[segment 14797327 1 3 0x12040000000478f00000001c000000004680, segment 70320128 1 1 0x120000000004680]),
  (37,[segment 17230436 2 3 0x4993000000124440000000800000000120400000004780, segment 70320128 1 1 0x128000000004780]),
  (42,[segment 17900531 2 3 0x4b1600000012a500000000980000000124480000004880, segment 70320128 1 1 0x12e000000004880]),
  (45,[segment 15145444 1 3 0x130600000004b9600000002a000000004980, segment 70320128 1 1 0x130000000004980]),
  (49,[segment 17111135 2 3 0x4d1a000000132600000000b8000000012c580000004a00, segment 70320128 1 1 0x136000000004a00]),
  (53,[segment 16097519 2 2 0x1386c0000000d0000000012e580000004a80, segment 19479454 1 2 0x4f1e00000013a000000004a80, segment 70320128 1 1 0x13c000000004a80]),
  (55,[segment 16968517 2 2 0x13c780000000e000000001305c0000004b00, segment 70320128 1 1 0x13e000000004b00]),
  (58,[segment 17430496 2 3 0x502000000013e780000000e80000000134680000004b80, segment 70320128 1 1 0x142000000004b80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb28_344 : Block grid 28 8 344 352 370 :=
  intervalBlock 28 344 b28_344 (by decide +kernel)

def b28_352 : List (ℕ × List Piece) := [
  (61,[segment 16002015 2 2 0x142800000000f80000000134640000004c00, segment 19839131 1 2 0x5223000000144000000004c00, segment 70320128 1 1 0x146000000004c00]),
  (62,[segment 17687400 2 2 0x1468c0000001080000000134640000004c00, segment 20248311 1 1 0x148000000004c00, segment 70320128 1 1 0x14a000000004c00]),
  (64,[segment 16226181 2 1 0x1100000000138680000004c80, segment 20144202 1 1 0x14a000000004c80, segment 70320128 1 1 0x14c000000004c80]),
  (66,[segment 18520017 2 2 0x14c980000001200000000136680000004c80, segment 70320128 1 1 0x14e000000004c80]),
  (67,[segment 18252471 2 1 0x1300000000136680000004c80, segment 20272130 1 1 0x150000000004c80, segment 70320128 1 1 0x152000000004c80]),
  (69,[segment 18765711 2 2 0x150a00000001380000000136680000004c80, segment 70320128 1 1 0x54000000004c80]),
  (71,[segment 18408430 3 1 0x50000000004e9c000000136680000004c80, segment 20068660 1 2 0x572c000000056000000004c80, segment 70320128 1 1 0x58000000004c80]),
  (72,[segment 19229570 3 2 0x55ab000000054000000004f1e00000013a740000004c80, segment 70320128 1 1 0x5a000000004c80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb28_352 : Block grid 28 8 352 360 532 :=
  intervalBlock 28 352 b28_352 (by decide +kernel)

def b28_360 : List (ℕ × List Piece) := [
  (73,[segment 18846789 3 2 0x562c000000056000000004f9f00000013c780000004c80, segment 19762064 1 1 0x5c000000004c80, segment 70320128 1 1 0x5c000000004c80]),
  (74,[segment 18895356 3 2 0x56ad000000058000000004f9f00000013c780000004c80, segment 70320128 1 1 0x5e000000004c80]),
  (78,[segment 18876172 7 2 0x572e00000005a000000004f1e00000013a740000004e1c0000001366c0000004d1a000000132640000004c00, segment 70320128 1 2 0x1a31000000060000000004c00]),
  (79,[segment 18767049 7 2 0x57af00000005c000000004f9f00000013c780000004e9d000000138700000004d9b000000134680000004c00, segment 70320128 1 2 0x1ab2000000062000000004c00]),
  (79,[segment 18600353 7 2 0x583000000005e000000004f9f00000013c780000004e9d000000138700000004d9b000000134680000004b80, segment 70320128 1 2 0x1b33000000064000000004b80]),
  (75,[segment 18034774 4 1 0x1800000000140800000004f9f00000013c780000004b00, segment 18614842 1 1 0x66000000004b00, segment 70320128 1 1 0x66000000004b00]),
  (75,[segment 17777634 4 1 0x188000000014284000000502000000013e7c0000004a80, segment 18331905 1 1 0x68000000004a80, segment 70320128 1 1 0x68000000004a80]),
  (79,[segment 17598257 8 1 0x190000000014284000000502000000013e7c0000004f1e00000013a740000004e1c0000001366c0000004a00, segment 70320128 1 2 0x1cb600000006a000000004a00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb28_360 : Block grid 28 8 360 368 612 :=
  intervalBlock 28 360 b28_360 (by decide +kernel)

def b28_368 : List (ℕ × List Piece) := [
  (74,[segment 17132857 4 1 0x19800000001448800000050a1000000140800000004900, segment 17723052 1 1 0x6c000000004900, segment 70320128 1 1 0x6c000000004900]),
  (74,[segment 16674514 4 1 0x1a000000001448800000050a1000000140800000004880, segment 17374029 1 1 0x6c000000004900, segment 70320128 1 1 0x6e000000004900]),
  (74,[segment 16299972 5 1 0x6a0000000051a30000001448800000050a1000000140800000004780, segment 17060323 1 1 0x6e000000004880, segment 70320128 1 1 0x6e000000004900]),
  (80,[segment 15572304 9 1 0x6a0000000052a50000001489000000051a30000001448800000050a000000013e780000004e9c000000136680000004680, segment 16704376 1 2 0x1eb9000000070000000004880, segment 70320128 1 2 0x1eb9000000070000000004900]),
  (79,[segment 15001589 8 1 0x1b0000000014c9800000052a50000001468800000050a000000013e780000004e9c000000136680000004580, segment 16332429 1 2 0x1eb9000000070000000004800, segment 70320128 1 2 0x1f39000000070000000004900]),
  (79,[segment 13958941 7 1 0x6e0000000052a400000014688000000509f00000013c700000004d990000001305c0000004380, segment 15908743 1 2 0x1f3a000000072000000004780, segment 15983772 1 2 0x1f3a000000072000000004880, segment 70320128 1 2 0x1f3a000000072000000004880]),
  (76,[segment 11820199 5 1 0x6e045a2e53952700000014c8c000000511e00000013a640000004c15, segment 15459385 1 2 0x1eba000000072000000004680, segment 70320128 1 1 0x74000000004800]),
  (77,[segment 11988226 5 1 0x70045b7681152700000014c8c000000511f00000013c680000004c96, segment 15132973 1 2 0x1f3a000000072000000004680, segment 70320128 1 2 0x203b000000074000000004800])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb28_368 : Block grid 28 8 368 376 613 :=
  intervalBlock 28 368 b28_368 (by decide +kernel)

def b28_376 : List (ℕ × List Piece) := [
  (75,[segment 11601232 4 1 0x1c811620aa0549c0000005323000000144780000004e99, segment 14612053 1 2 0x1fbb000000074000000004600, segment 14797953 1 1 0x74000000004780, segment 70320128 1 1 0x74000000004780]),
  (76,[segment 11596142 5 1 0x72045878b7162a161e2dc529800000052a2000000142780000004e9a, segment 14327142 1 2 0x1fbb000000074000000004600, segment 70320128 1 1 0x76000000004780]),
  (79,[segment 11141806 6 1 0x1c82154055c5aac550157152600000014a88000000509e00000013a680000004c97, segment 13848802 3 2 0x203b0000000740000000051a3000000144880000004580, segment 13958553 1 2 0x20bc000000076000000004700, segment 70320128 1 2 0x20bc000000076000000004700]),
  (76,[segment 11180598 5 1 0x7408554d1b15a8155346c4e9000000051a000000013e700000004d99, segment 13459406 1 2 0x203c000000076000000004500, segment 70320128 1 2 0x20bc000000076000000004680]),
  (77,[segment 10966150 7 1 0x740c53aa43162b14ea90c549c53aa431323000000144800000004f9d000000138680000004c98, segment 13068068 1 2 0x20bc000000076000000004500, segment 70320128 1 2 0x213c000000076000000004600]),
  (76,[segment 10812431 7 1 0x740c527e0796ad149f81e56a0527e0793a400000014684000000501e00000013a6c0000004d19, segment 12613051 1 2 0x20bc000000076000000004480, segment 70320128 1 2 0x213d000000078000000004580]),
  (76,[segment 10143494 6 1 0x1d041358e0c58a04d638313a3000000144800000004f9d000000138680000004c98, segment 12150815 2 2 0x82f00000001d800000001468c0000004400, segment 70320128 1 2 0x213d000000078000000004500]),
  (75,[segment 9911454 6 1 0x1d8512e793c5cb04b9e4f15a712e793c4c8c000000512000000013e740000004e1b, segment 11735650 1 3 0x850800000020bd000000078000000004380, segment 70320128 1 2 0x213d000000078000000004480])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb28_376 : Block grid 28 8 376 384 610 :=
  intervalBlock 28 376 b28_376 (by decide +kernel)

def b28_384 : List (ℕ × List Piece) := [
  (75,[segment 9633496 6 1 0x1d85125fdb05aa8497f6c14a5125fdb04884000000501e00000013a700000004d9a, segment 11289322 2 2 0x84f40000001e0015885d44c980000004300, segment 70320128 1 2 0x213d000000078000000004400]),
  (73,[segment 9301912 6 1 0x1d8611bdf305cb046f7cc15a711bdf304c8c46f7cc112000000013e780000004e9c, segment 10864149 1 2 0x213d000000078000000004280, segment 70320128 1 2 0x213d000000078000000004380]),
  (72,[segment 8706620 5 1 0x761c426d1e172a109b4785294426d1e1221109b47840780000004e9c, segment 10429603 1 3 0x850800000020bd000000078000000004200, segment 70320128 1 2 0x213d000000078000000004300]),
  (70,[segment 8373335 5 1 0x76203fe22b972b0ff88ae54983fe22b92a20ff88ae427c0000004f1d, segment 9975447 1 3 0x850800000020bd000000078000000004100, segment 70320128 1 2 0x213d000000078000000004200]),
  (68,[segment 7933053 4 1 0x1d890f218fa5eb43c863e96270f218fa4c883c863e909f, segment 9513799 1 2 0x20bd000000078000000004080, segment 70320128 1 2 0x213d000000078000000004180]),
  (67,[segment 7577239 4 1 0x1d8a0e73d2e5eac39cf4b95260e73d2e4a8839cf4b909f, segment 9053212 0 3 0x2142000000082f00000001d80, segment 70320128 0 2 0x84f40000001e00]),
  (67,[segment 7207907 5 1 0x762c36fdf197ad0dbf7c658a036fdf193a30dbf7c6448036fdf18f9e, segment 8594552 1 2 0x20bc0000000760041923c13a7, segment 70320128 0 2 0x84f00000001d80]),
  (65,[segment 6829925 5 1 0x7630341bb2972d0d06eca58a0341bb293a30d06eca4480341bb28f9e, segment 8126409 1 2 0x20bc000000076083dffe493a7, segment 70320128 0 2 0x84f00000001d80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb28_384 : Block grid 28 8 384 392 557 :=
  intervalBlock 28 384 b28_384 (by decide +kernel)

def b28_392 : List (ℕ × List Piece) := [
  (62,[segment 6431718 4 1 0x1d0d0c447cc5eb03111f315a70c447cc4c8c3111f31120, segment 7655866 0 2 0x80f00000001d83, segment 70320128 0 2 0x82f00000001d82]),
  (60,[segment 6026397 4 1 0x1d0e0b7e93a5eb82dfa4e96a90b7e93a50902dfa4e91a1, segment 7149759 0 2 0x80f00000001d85, segment 70320128 0 2 0x82f00000001d83]),
  (59,[segment 5726210 5 1 0x743c2bb001172e0aec0045aa82bb00114a50aec00448882bb00110a0, segment 6685207 0 2 0x80f00000001d86, segment 70320128 0 2 0x80f00000001d85]),
  (56,[segment 5186087 3 1 0x724027911397ab09e444e549827911392a2, segment 6184943 0 2 0x7eec0000001d08, segment 70320128 0 2 0x80f00000001d86]),
  (55,[segment 4863128 4 1 0x1c9109469305cb0251a4c15a709469304c8c251a4c1121, segment 5694397 0 2 0x7eec0000001d09, segment 70320128 0 2 0x7eec0000001d08]),
  (52,[segment 4514026 4 1 0x1c93089c1d45cac2270751527089c1d44c9022707511a2, segment 5201312 0 2 0x7cec0000001d0b, segment 70320128 0 2 0x7eec0000001d0a]),
  (50,[segment 4091503 4 1 0x1c1407cdcde5cac1f3737952707cdcde4c901f373791a2, segment 4698673 0 3 0x1f3e00000007ae80000001c8d, segment 70320128 0 2 0x7ce80000001c8c]),
  (46,[segment 3600764 3 1 0x6e541b78be172c06de2f8569c1b78be1324, segment 4181903 0 2 0x78e80000001c8f, segment 70320128 0 2 0x7ae80000001c8e])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb28_392 : Block grid 28 8 392 400 440 :=
  intervalBlock 28 392 b28_392 (by decide +kernel)

def b28_400 : List (ℕ × List Piece) := [
  (44,[segment 3202963 4 1 0x1b97061bf265ab0186fc995a8061bf264e94186fc99223, segment 70320128 0 2 0x76e40000001c10]),
  (41,[segment 2633866 3 1 0x6c6414184516a9050611450941418451223, segment 3129056 1 2 0x1d3800000006e4c17df7014a9, segment 70320128 0 2 0x76e00000001b92]),
  (38,[segment 2208257 3 1 0x6a6810d90096aa0436402529810d90092a4, segment 2590900 1 2 0x1cb700000006c5413c45a14a9, segment 70320128 0 2 0x72dc0000001b14]),
  (31,[segment 1766487 2 1 0x1a1c035e8ae58ac0d7a2b9527, segment 2054728 0 2 0x6ed80000001a98, segment 70320128 0 1 0x1a97]),
  (27,[segment 1309036 2 1 0x191e027f2d856a009fcb613a6, segment 70320128 0 1 0x1a1a]),
  (22,[segment 742527 2 1 0x1821016a8fe58a805aa3f94a6, segment 964978 0 2 0x66cc000000191e, segment 70320128 0 1 0x191d]),
  (14,[segment 362481 1 1 0x5c9002c3f89528, segment 70320128 0 1 0x17a2]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb28_400 : Block grid 28 8 400 408 217 :=
  intervalBlock 28 400 b28_400 (by decide +kernel)

def b28_408 : List (ℕ × List Piece) := [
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
theorem cb28_408 : Block grid 28 8 408 416 0 :=
  intervalBlock 28 408 b28_408 (by decide +kernel)

def b28_416 : List (ℕ × List Piece) := [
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
theorem cb28_416 : Block grid 28 8 416 424 0 :=
  intervalBlock 28 416 b28_416 (by decide +kernel)

def b28_424 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (12,[segment 70320128 1 1 0x10a000000004280]),
  (25,[segment 8959153 1 2 0x460c000000116000000004580, segment 70320128 1 1 0x118000000004580]),
  (34,[segment 70320128 1 2 0x489000000011e000000004780]),
  (41,[segment 70320128 1 3 0x12a540000004a14000000026000000004900]),
  (48,[segment 14629358 2 3 0x4c1800000012e5c0000000b0000000012c580000004a80, segment 70320128 1 1 0x132000000004a80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb28_424 : Block grid 28 8 424 432 160 :=
  intervalBlock 28 424 b28_424 (by decide +kernel)

def b28_432 : List (ℕ × List Piece) := [
  (52,[segment 12198357 2 2 0x134640000000c00000000132640000004b80, segment 70320128 1 1 0x136000000004b80]),
  (58,[segment 13359102 2 2 0x13a700000000d800000001366c0000004d00, segment 70320128 1 1 0x13c000000004d00]),
  (62,[segment 9624858 2 2 0x13e780000000e8000000013c780000004e00, segment 70320128 1 1 0x140000000004e00]),
  (67,[segment 13145025 2 3 0x5122000000142800000000f8000000013e7c0000004f00, segment 70320128 1 1 0x146000000004f00]),
  (71,[segment 9197315 2 3 0x5224000000146880000001080000000144880000005000, segment 12479246 1 1 0x14a000000005000, segment 70320128 1 1 0x14c000000005000]),
  (75,[segment 11618304 3 3 0x14c9800000052a40000000460000000051a3000000144880000005080, segment 70320128 1 1 0x150000000005080]),
  (78,[segment 10614096 2 3 0x542800000014e98000000128000000014a940000005180, segment 13151658 1 1 0x152000000005180, segment 70320128 1 1 0x154000000005180]),
  (81,[segment 9500369 2 2 0x152a0000000138000000014c940000005200, segment 14098506 1 1 0x156000000005200, segment 70320128 1 1 0x158000000005200])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb28_432 : Block grid 28 8 432 440 544 :=
  intervalBlock 28 432 b28_432 (by decide +kernel)

def b28_440 : List (ℕ × List Piece) := [
  (84,[segment 8271196 2 2 0x154a400000014000000001509c0000005300, segment 13048972 1 1 0x158000000005300, segment 70320128 1 1 0x15c000000005300]),
  (87,[segment 9574689 2 2 0x158ac0000001500000000152a00000005380, segment 13720872 1 1 0x15c000000005380, segment 70320128 1 1 0x160000000005380]),
  (91,[segment 8198984 2 2 0x15cb00000001580000000156a40000005400, segment 12577692 2 2 0x160c00000005780000000154a80000005400, segment 14199990 1 1 0x162000000005400, segment 70320128 1 1 0x164000000005400]),
  (93,[segment 11306775 2 3 0x583000000015eb40000001600000000156a80000005480, segment 70320128 1 1 0x164000000005480]),
  (95,[segment 9938206 2 3 0x58b1000000160b80000001680000000158ac0000005500, segment 14837295 1 1 0x166000000005500, segment 70320128 1 1 0x16a000000005500]),
  (97,[segment 10545905 2 2 0x164c0000000178000000015ab00000005580, segment 15078119 1 1 0x168000000005580, segment 70320128 1 1 0x16e000000005580]),
  (100,[segment 11033771 2 3 0x5a34000000166c4000000180000000015cb40000005600, segment 15290641 1 1 0x16c000000005600, segment 70320128 1 1 0x170000000005600]),
  (102,[segment 11427356 2 2 0x16ac8000000188000000015eb80000005680, segment 15477129 1 1 0x16e000000005680, segment 70320128 1 1 0x172000000005680])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb28_440 : Block grid 28 8 440 448 749 :=
  intervalBlock 28 440 b28_440 (by decide +kernel)

def b28_448 : List (ℕ × List Piece) := [
  (106,[segment 10025678 2 3 0x5bb700000016ccc0000001900000000162bc0000005700, segment 14577955 1 2 0x5d39000000170000000005700, segment 15641056 1 1 0x174000000005700, segment 70320128 1 1 0x176000000005700]),
  (108,[segment 10362638 2 3 0x5c3800000016ed00000001980000000164c00000005780, segment 15784311 1 2 0x5dba000000172000000005780, segment 70320128 1 1 0x178000000005780]),
  (110,[segment 12221444 2 3 0x5d3a000000172d80000001a80000000164c00000005780, segment 16702349 1 2 0x5ebc000000176000000005780, segment 70320128 1 1 0x17a000000005780]),
  (112,[segment 12391784 2 3 0x5dbb000000174dc0000001b00000000166c40000005800, segment 16832594 1 2 0x5fbd000000178000000005800, segment 70320128 1 1 0x17c000000005800]),
  (113,[segment 12524748 2 2 0x176e00000001b80000000168c40000005800, segment 16935273 1 2 0x603e00000017a000000005800, segment 70320128 1 1 0x17e000000005800]),
  (115,[segment 12623973 2 2 0x178e40000001c0000000016ac80000005880, segment 17699678 1 2 0x60be00000017a000000005880, segment 70320128 1 1 0x180000000005880]),
  (117,[segment 12692860 2 2 0x17cec0000001d0000000016ac80000005880, segment 17796188 1 2 0x613f00000017c000000005880, segment 70320128 1 2 0x6242000000182000000005880]),
  (119,[segment 15179190 3 2 0x5fbc000000076000000005b35000000168c80000005880, segment 18864275 1 2 0x6241000000180000000005880, segment 70320128 1 2 0x6343000000184000000005880])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb28_448 : Block grid 28 8 448 456 900 :=
  intervalBlock 28 448 b28_448 (by decide +kernel)

def b28_456 : List (ℕ × List Piece) := [
  (122,[segment 14020596 3 2 0x603d000000078000000005c3700000016ccc0000005900, segment 18550740 1 3 0x18d1800000062c1000000180000000005900, segment 70320128 1 2 0x63c4000000186000000005900]),
  (123,[segment 15152510 3 2 0x60bf00000007c000000005c3700000016ccc0000005900, segment 19549687 1 2 0x63c2000000182000000005900, segment 70320128 1 2 0x6445000000188000000005900]),
  (125,[segment 15108713 3 2 0x614000000007e000000005cb800000016ecc0000005900, segment 19693847 1 3 0x193240000006443000000184000000005900, segment 20007754 1 2 0x64c5000000188000000005900, segment 70320128 1 2 0x6545000000188000000005900]),
  (126,[segment 16095573 3 2 0x61c1000000080000000005cb800000016ecc0000005900, segment 20180181 1 3 0x1952800000064c5000000088000000005900, segment 70320128 1 2 0x65c600000018a000000005900]),
  (127,[segment 16979940 3 2 0x6242000000082000000005cb800000016ecc0000005900, segment 20818125 1 2 0x65c600000008a000000005900, segment 70320128 1 2 0x664800000008e000000005900]),
  (128,[segment 17773362 3 3 0x18d1800000062c4000000086000000005c3700000016ccc0000005900, segment 21185860 1 2 0x664800000008e000000005900, segment 70320128 1 2 0x66c9000000090000000005900]),
  (129,[segment 17681662 3 2 0x6344000000086000000005cb800000016ecc0000005900, segment 21425506 1 2 0x66c9000000090000000005900, segment 70320128 1 2 0x67ca000000092000000005900]),
  (131,[segment 18399661 3 3 0x1912000000063c3000000084000000005cb800000016ecc0000005900, segment 21876463 1 2 0x67ca000000092000000005900, segment 70320128 1 2 0x684b000000094000000005900])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb28_456 : Block grid 28 8 456 464 1011 :=
  intervalBlock 28 456 b28_456 (by decide +kernel)

def b28_464 : List (ℕ × List Piece) := [
  (131,[segment 19746888 3 3 0x1932000000063c3000000084000000005c3600000016ac80000005880, segment 22200609 1 2 0x684b000000094000000005880, segment 70320128 1 2 0x68cc000000096000000005880]),
  (132,[segment 20296123 3 3 0x195240000006442000000082000000005c3600000016ac80000005880, segment 70320128 1 2 0x68cc000000096000000005880]),
  (134,[segment 20802333 4 4 0x1972c000000654a000000193080000002080000000172e00000005bb600000016ac80000005880, segment 70320128 1 2 0x69cd000000098000000005880]),
  (134,[segment 21269269 4 4 0x1993000000065cb000000095080000002080000000174e80000005bb5000000168c40000005800, segment 23100746 1 2 0x6a4e00000009a000000005800, segment 70320128 1 2 0x6a4f00000009c000000005800]),
  (135,[segment 21183107 4 2 0x97040000002000000000174e40000005c3600000016ac40000005800, segment 23377517 1 2 0x6acf00000009c000000005800, segment 70320128 1 2 0x6b5000000009e000000005800]),
  (135,[segment 22082038 4 3 0x66cd000000099000000001f80000000170dc0000005b34000000166c00000005780, segment 23622230 1 2 0x6b5000000009e000000005780, segment 70320128 1 2 0x6bd10000000a0000000005780]),
  (136,[segment 22293166 5 3 0x19d3800000026c000000007e000000005d3a00000016ed80000005ab3000000164c00000005780, segment 23733705 1 2 0x6bd10000000a0000000005780, segment 70320128 1 2 0x2c510000000a0000000005780]),
  (136,[segment 23111371 8 3 0x67cf00000009cfc0000001f00000000170e00000005bb700000016cd80000005ab5000000168cc0000005931000000160c00000005700, segment 70320128 1 2 0x2c520000000a2000000005700])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb28_464 : Block grid 28 8 464 472 1073 :=
  intervalBlock 28 464 b28_464 (by decide +kernel)

def b28_472 : List (ℕ × List Piece) := [
  (136,[segment 22951370 8 2 0x9ef80000001e80000000172e40000005c3800000016edc0000005b3600000016ad000000059b2000000162c00000005680, segment 70320128 1 2 0x2cd30000000a4000000005680]),
  (136,[segment 23047515 8 2 0xa0f80000001e80000000172e40000005c3800000016edc0000005b3600000016ad000000059b2000000162c00000005600, segment 70320128 1 2 0x2d540000000a6000000005600]),
  (137,[segment 23154036 8 2 0xa2f40000001e00000000170e00000005bb700000016cd80000005ab4000000166c800000058b000000015ebc0000005600, segment 70320128 1 2 0x2dd40000000a6000000005600]),
  (137,[segment 23242167 9 2 0x293c000000076000000005c3800000016edc0000005b3600000016ad40000005a33000000164c4000000583000000015ebc0000005580, segment 70320128 1 2 0x2e550000000a8000000005580]),
  (137,[segment 23196432 10 2 0xa4ec0000001d00000000172e40000005c3800000016edc0000005b3600000016ad40000005a33000000164c4000000583000000015ebc0000005500, segment 70320128 1 2 0x2ed60000000aa000000005500]),
  (136,[segment 23200884 11 2 0x29ba000000072000000005cb9000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c00000005480, segment 70320128 1 2 0x2ed60000000aa000000005480]),
  (136,[segment 23179895 11 2 0x2a3a000000072000000005cb9000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c00000005400, segment 23947639 1 2 0x2f570000000ac000000005400, segment 70320128 1 2 0x2f570000000ac000000005400]),
  (136,[segment 23353214 11 2 0x2ab9000000070000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc0000005380, segment 70320128 1 2 0x2fd80000000ae000000005380])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb28_472 : Block grid 28 8 472 480 1091 :=
  intervalBlock 28 472 b28_472 (by decide +kernel)

def b28_480 : List (ℕ × List Piece) := [
  (136,[segment 23295320 11 2 0x2b3800000006e000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc0000005300, segment 70320128 1 2 0x30580000000ae000000005300]),
  (134,[segment 22967493 11 2 0x2b3800000006e000000005cb9000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c00000005200, segment 23724703 1 2 0x30590000000b0000000005200, segment 70320128 1 2 0x30590000000b0000000005280]),
  (134,[segment 22841300 11 2 0x2bb700000006c000000005cb9000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c00000005180, segment 23596773 1 2 0x30d90000000b0000000005180, segment 70320128 1 2 0x30da0000000b2000000005200]),
  (134,[segment 22908214 11 2 0x2c3700000006c000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc0000005100, segment 23458792 1 2 0x315a0000000b2000000005100, segment 70320128 1 2 0x315a0000000b2000000005180]),
  (133,[segment 22587962 11 2 0x2c3700000006c000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc0000005080, segment 23290117 1 2 0x315b0000000b4000000005080, segment 70320128 1 2 0x315b0000000b4000000005100]),
  (133,[segment 22275356 12 2 0xb2e00000001b80000000172e40000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc0000004f80, segment 23083578 1 2 0x31db0000000b4000000005000, segment 70320128 1 2 0x31db0000000b4000000005080]),
  (132,[segment 22241305 11 2 0x2d3a000000072000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc0000004f00, segment 22865685 1 2 0x31dc0000000b6000000004f80, segment 70320128 1 2 0x31dc0000000b6000000005000]),
  (132,[segment 21901970 12 2 0xb4f40000001e00000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb80000004e80, segment 22597901 1 2 0x325c0000000b6000000004f00, segment 70320128 1 2 0x325c0000000b6000000004f80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb28_480 : Block grid 28 8 480 488 1068 :=
  intervalBlock 28 480 b28_480 (by decide +kernel)

def b28_488 : List (ℕ × List Piece) := [
  (131,[segment 21783782 12 2 0xb7100000002180298c9cc7af4a632731e3c00000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc0000004d80, segment 22305038 1 2 0x325c0000000b6000000004e80, segment 70320128 1 2 0x325c0000000b6000000004f00]),
  (131,[segment 21829527 13 2 0x2dd80000000ae00a68bcba04029a2f2e7efca68bcb9f3e29a2f2e7af4a68bcb9e3c29a2f2e76eca68bcb9d3a29a2f2e72e40000005a34000000166cc0000005932000000162c40000004d00, segment 22190530 1 2 0x32dd0000000b8000000004e00, segment 70320128 1 2 0x32dd0000000b8000000004e80]),
  (130,[segment 21590104 13 1 0xb800a4b82c21c3292e0b08508a4b82c20c1292e0b08100a4b82c1fbf292e0b07cf8a4b82c1ebd292e0b078f0a4b82c1dbb292e0b074e8a4b82c1cb9292e0b070e00000004c00, segment 22575413 1 2 0x32dd0000000b8000000004d80, segment 70320128 1 2 0x32dd0000000b8000000004e00]),
  (130,[segment 21795722 12 1 0x2e0029927148910a649c521c329927148508a649c520c129927148100a649c51fbf29927147cf4a649c51e3b299271474e8a649c51cb9299271470e00000004b80, segment 22929033 1 2 0x335e0000000ba000000004d00, segment 70320128 1 2 0x335e0000000ba000000004d80]),
  (130,[segment 22120349 13 1 0xba00a8c3cea2442a30f3a870ca8c3cea1422a30f3a8304a8c3cea0402a30f3a7efca8c3ce9f3d2a30f3a78eca8c3ce9d3a2a30f3a72e4a8c3ce9c382a30f3a6edc0000004a80, segment 23283129 1 2 0x335e0000000ba000000004d00, segment 70320128 1 2 0x335e0000000ba000000004d00]),
  (129,[segment 22424221 13 1 0xba00ab154ea2442ac553a870cab154ea1422ac553a8304ab154ea0402ac553a7efcab154e9f3d2ac553a78ecab154e9d3a2ac553a72e4ab154e9c382ac553a6edc0000004a00, segment 70320128 1 2 0x335e0000000ba000000004c80]),
  (129,[segment 22396340 12 1 0x2e802ab7b688b14aadeda22442ab7b68870caadeda21422ab7b688300aadeda1fbe2ab7b687af0aadeda1dba2ab7b6872e0aadeda1bb72ab7b686cd80000004900, segment 23904547 1 2 0x33df0000000bc000000004c00, segment 70320128 1 2 0x33df0000000bc000000004c00]),
  (128,[segment 22754019 12 1 0x2f002b665c68910ad9971a1c32b665c68508ad9971a0c02b665c67ef8ad99719ebc2b665c676e8ad99719cb82b665c66edcad99719b362b665c66ad40000004800, segment 70320128 1 2 0x33df0000000bc000000004b80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb28_488 : Block grid 28 8 488 496 1038 :=
  intervalBlock 28 488 b28_488 (by decide +kernel)

def b28_496 : List (ℕ × List Piece) := [
  (127,[segment 22798023 12 1 0x2f002b7bd8e8b14adef63a2442b7bd8e870cadef63a1412b7bd8e80fcadef639f3d2b7bd8e78ecadef639d392b7bd8e70dcadef639b362b7bd8e6ad40000004700, segment 24443270 1 2 0x345f0000000bc000000004a80, segment 70320128 1 2 0x34600000000be000000004b00]),
  (126,[segment 23124139 13 1 0xbc00b06c55a2c52c1b1568910b06c55a1c32c1b1568508b06c55a0c12c1b15680fcb06c559f3d2c1b15678ecb06c559d392c1b15670dcb06c559b362c1b1566ad40000004680, segment 24682649 1 2 0x34600000000be000000004a00, segment 70320128 1 2 0x34e00000000be000000004a80]),
  (125,[segment 23121341 11 1 0xbe00b066dea2c52c19b7a8910b066dea1c22c19b7a8300b066de9fbe2c19b7a7af0b066de9dba2c19b7a72e0b066de9bb62c19b7a6ad40000004580, segment 24901960 1 2 0x34600000000be000000004980, segment 70320128 1 2 0x34e00000000be000000004a00]),
  (125,[segment 23191567 13 1 0xbe00b0f007a3462c3c01e8b14b0f007a2442c3c01e870cb0f007a1412c3c01e80fcb0f0079f3d2c3c01e78ecb0f0079d392c3c01e70dcb0f0079b352c3c01e68d00000004480, segment 25104909 1 2 0x34e00000000be000000004900, segment 70320128 1 2 0x34e00000000be000000004980]),
  (124,[segment 23353301 15 1 0xbe00b22beaa3462c8afaa8b14b22beaa2442c8afaa870cb22beaa1412c8afaa80fcb22bea9f3d2c8afaa78ecb22bea9d392c8afaa70dcb22bea9b352c8afaa68d0b22bea99b32c8afaa64c80000004300, segment 70320128 1 2 0x34e00000000be000000004880]),
  (122,[segment 23147747 12 1 0x2f802c269c68f1cb09a71a3462c269c68b10b09a71a1c22c269c68300b09a719fbe2c269c67aecb09a719d392c269c670dcb09a719b352c269c668cc0000004200, segment 25467108 1 2 0x34e10000000c0000000004780, segment 70320128 1 2 0x35610000000c0000000004800]),
  (120,[segment 22798714 11 1 0xc004adf0bd24482b7c2f48f1cadf0bd23452b7c2f4890cadf0bd21402b7c2f47ef4adf0bd1e3a2b7c2f472dcadf0bd1b352b7c2f468ccadf0bd1931, segment 25621712 1 2 0x34e10000000c0000000004680, segment 70320128 1 2 0x35610000000c0000000004700]),
  (120,[segment 23013687 11 1 0xc004af949ba3c72be526e8d14af949ba2432be526e8500af949b9fbd2be526e78e8af949b9cb72be526e6cd4af949b9a332be526e64c4af949b9830, segment 25759771 1 2 0x35610000000c0000000004600, segment 70320128 1 2 0x35610000000c0000000004680])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb28_496 : Block grid 28 8 496 504 989 :=
  intervalBlock 28 496 b28_496 (by decide +kernel)

def b28_504 : List (ℕ × List Piece) := [
  (119,[segment 23462497 13 1 0xc004b30130a3462cc04c28b14b30130a2432cc04c28504b30130a03f2cc04c27cf0b301309dba2cc04c272e0b301309bb62cc04c26ad0b3013099b22cc04c262c4b301309830, segment 25811428 1 2 0x35610000000c0000000004580, segment 70320128 1 2 0x35e10000000c0000000004580]),
  (117,[segment 23450344 13 1 0xc008b2e97423462cba5d08b14b2e97422442cba5d08708b2e97420c02cba5d07ef8b2e9741ebc2cba5d076e8b2e9741cb82cba5d06ed8b2e9741ab42cba5d066c8b2e97418b1, segment 25777147 1 2 0x35610000000c0000000004480, segment 70320128 1 2 0x35e10000000c0000000004480]),
  (115,[segment 23418797 12 1 0x30032caaf5a8d18b2abd6a2c52caaf5a8910b2abd6a1c22caaf5a8300b2abd69fbe2caaf5a7af0b2abd69dba2caaf5a72e0b2abd69bb62caaf5a6ad0b2abd699b2, segment 25728260 1 2 0x35610000000c0000000004380, segment 70320128 1 2 0x35e10000000c0000000004400]),
  (113,[segment 23686606 12 1 0x30042d2db9c8d18b4b6e722c52d2db9c8910b4b6e721c22d2db9c8300b4b6e71fbe2d2db9c7af0b4b6e71dba2d2db9c72e0b4b6e71bb62d2db9c6ad0b4b6e719b3, segment 25667270 1 2 0x35610000000c0000000004280, segment 70320128 1 2 0x35e10000000c0000000004300]),
  (107,[segment 23634777 8 1 0x30062d146b28708b451aca0c02d146b27ef8b451ac9ebc2d146b276e8b451ac9cb82d146b26ed8b451ac9ab4, segment 25596413 0 2 0xd5840000003000, segment 70320128 0 2 0xd7840000003000]),
  (107,[segment 23825299 11 1 0xc01cb5c5c9a2c52d717268910b5c5c9a1c32d717268508b5c5c9a0c02d717267ef8b5c5c99ebc2d7172676e8b5c5c99cb82d717266ed8b5c5c99ab5, segment 25510008 0 2 0xd5840000003000, segment 70320128 0 2 0xd7840000003000]),
  (107,[segment 23721143 13 1 0xc024b4fa5ba2c52d3e96e8910b4fa5ba1c32d3e96e8508b4fa5ba0c02d3e96e7ef8b4fa5b9ebc2d3e96e76e8b4fa5b9cb82d3e96e6ed8b4fa5b9ab52d3e96e68d0b4fa5b99b3, segment 25411725 0 3 0x35610000000c0240000000400, segment 70320128 0 3 0x35e10000000c0280000000480]),
  (96,[segment 23979226 7 1 0xc02cb6f26d22442dbc9b4870cb6f26d21422dbc9b48304b6f26d1f3d2dbc9b478ecb6f26d1d39, segment 25302705 0 2 0xd584000000300a, segment 70320128 0 2 0xd584000000300a])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb28_504 : Block grid 28 8 504 512 881 :=
  intervalBlock 28 504 b28_504 (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem band28 : Block grid 28 8 0 512 30458 :=
  (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb28_000 cb28_008) (EHP.Certificates.SexticBands.join cb28_016 cb28_024)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb28_032 cb28_040) (EHP.Certificates.SexticBands.join cb28_048 cb28_056))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb28_064 cb28_072) (EHP.Certificates.SexticBands.join cb28_080 cb28_088)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb28_096 cb28_104) (EHP.Certificates.SexticBands.join cb28_112 cb28_120)))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb28_128 cb28_136) (EHP.Certificates.SexticBands.join cb28_144 cb28_152)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb28_160 cb28_168) (EHP.Certificates.SexticBands.join cb28_176 cb28_184))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb28_192 cb28_200) (EHP.Certificates.SexticBands.join cb28_208 cb28_216)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb28_224 cb28_232) (EHP.Certificates.SexticBands.join cb28_240 cb28_248))))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb28_256 cb28_264) (EHP.Certificates.SexticBands.join cb28_272 cb28_280)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb28_288 cb28_296) (EHP.Certificates.SexticBands.join cb28_304 cb28_312))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb28_320 cb28_328) (EHP.Certificates.SexticBands.join cb28_336 cb28_344)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb28_352 cb28_360) (EHP.Certificates.SexticBands.join cb28_368 cb28_376)))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb28_384 cb28_392) (EHP.Certificates.SexticBands.join cb28_400 cb28_408)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb28_416 cb28_424) (EHP.Certificates.SexticBands.join cb28_432 cb28_440))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb28_448 cb28_456) (EHP.Certificates.SexticBands.join cb28_464 cb28_472)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb28_480 cb28_488) (EHP.Certificates.SexticBands.join cb28_496 cb28_504))))))

def b36_000 : List (ℕ × List Piece) := [
  (99,[segment 23084857 17 1 0xbe38b01f9ca1c32c07e728508b01f9ca0c12c07e728100b01f9c9fbf2c07e727cf8b01f9c9ebd2c07e7278f0b01f9c9dbb2c07e7274e8b01f9c9cb92c07e7270e0b01f9c9bb72c07e726cd8b01f9c9ab52c07e7268d0b01f9c99b3, segment 70320128 0 4 0xd7a800000034e00000000be440000000809]),
  (107,[segment 22312557 13 2 0x2f9000000010800aa3b36a2442a8ecda870caa3b36a1422a8ecda8304aa3b36a03f2a8ecda7cf4aa3b369e3b2a8ecda74e4aa3b369c372a8ecda6cd8aa3b369ab52a8ecda68d00000004200, segment 23830811 1 3 0xd3800000002f8b00000010c000000004200, segment 70320128 1 3 0xd3800000002f8b00000010e000000004200]),
  (112,[segment 21595299 12 2 0xbe48000000438029309468d18a4c251a2c529309468910a4c251a1c329309468504a4c251a03f29309467cf4a4c2519e3b293094674e4a4c2519c3729309466cd40000004380, segment 23495273 1 3 0xd1800000002f8d000000116000000004380, segment 70320128 1 3 0xd3800000002f8d000000116000000004380]),
  (115,[segment 20964895 11 2 0x2f13000000112009ff30fa3c727fcc3e890c9ff30fa14127fcc3e80fc9ff30f9f3d27fcc3e78ec9ff30f9d3927fcc3e70dc9ff30f9b3527fcc3e68cc0000004480, segment 23160061 1 3 0xd17c0000002f0f00000011c000000004480, segment 70320128 1 3 0xd17c0000002f0f00000011c000000004480]),
  (119,[segment 20656661 13 2 0x2f15000000116009d990aa3c7276642a8d189d990aa2c4276642a87089d990aa0c0276642a7ef89d990a9ebc276642a76e89d990a9cb8276642a6ed89d990a9ab4276642a66cc0000004580, segment 22799259 1 4 0x34e80000000cf7c0000002f12000000122000000004600, segment 70320128 1 3 0xd17c0000002f15000000028000000004680]),
  (121,[segment 20335020 12 2 0xbc58000000468026c93588f1c9b24d6234626c93588b109b24d621c226c935883009b24d61fbe26c93587af09b24d61dba26c935872e09b24d61bb626c93586ad00000004680, segment 22422890 1 4 0x34e80000000cf7c0000002f1600000002a000000004700, segment 70320128 1 3 0xd17c0000002f1800000002e000000004780]),
  (122,[segment 20667218 11 6 0x2f1700000012c580000004a9500000012850000000499300000011e009dada922c5276b6a489109dada921c3276b6a485089dada920c1276b6a480fc9dada91f3d276b6a478ec9dada91d39276b6a470e00000004780, segment 22028004 1 3 0xcf7c0000002f19000000030000000004880, segment 70320128 1 3 0xd17c0000002f1a000000032000000004880]),
  (124,[segment 20378814 12 9 0x2e99000000130600000004b9700000012c580000004a9500000012850000000499300000012448000000480026de97c89109b7a5f21c326de97c85089b7a5f20c126de97c81009b7a5f1fbe26de97c7af09b7a5f1dba26de97c72e49b7a5f1c3826de97c6edc0000004800, segment 21632883 1 3 0xcf7c0000002f1b000000134000000004980, segment 70320128 1 3 0xcf7c0000002f1d000000038000000004980])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb36_000 : Block grid 36 8 0 8 919 :=
  intervalBlock 36 0 b36_000 (by decide +kernel)

def b36_008 : List (ℕ × List Piece) := [
  (128,[segment 20219343 16 6 0xba6c0000004d190000001305c0000004b150000001284c00000049002690b9e89109a42e7a1c32690b9e85089a42e7a0c12690b9e81009a42e79fbf2690b9e7cf89a42e79ebd2690b9e78f09a42e79dbb2690b9e74e89a42e79cb92690b9e70e09a42e79bb72690b9e6cd80000004900, segment 70320128 2 4 0xd19c000000335e0000000ba780000000e8000000012c540000004a00]),
  (126,[segment 19832134 12 4 0xba6c0000004d1800000012e540000004a0025d3a8c8910974ea321c325d3a8c8508974ea320c125d3a8c8100974ea31fbf25d3a8c7cf8974ea31ebd25d3a8c78f0974ea31dbb25d3a8c74e80000004a00, segment 20777480 1 3 0xcd780000002ea000000003e000000004b00, segment 70320128 1 3 0xcd780000002ea1000000040000000004b00]),
  (129,[segment 19431565 14 4 0xb87c0000004f1b0000001345c0000004b00251011a8910944046a1c3251011a8508944046a0c1251011a81009440469fbf251011a7cf89440469ebd251011a78f09440469dbb251011a74e89440469cb9251011a70e00000004b00, segment 70320128 1 4 0x33e60000000cb780000002ea2000000142000000004c00]),
  (132,[segment 18986968 16 3 0x2e1d000000138600000004b802436fb0891090dbec21c32436fb0850890dbec20c12436fb0810090dbec1fbf2436fb07cf890dbec1ebd2436fb078f090dbec1dbb2436fb074e890dbec1cb92436fb070e090dbec1bb72436fb06cd80000004b80, segment 70320128 2 4 0xcf9800000032de0000000ba900000005180000000136680000004c80]),
  (129,[segment 18405212 12 3 0x2da000000013e680000004c80231aeb889108c6bae21c3231aeb885088c6bae20c1231aeb881008c6bae1fbf231aeb87cf88c6bae1ebd231aeb878f08c6bae1dbb231aeb874e80000004c80, segment 19397803 1 3 0xc9740000002e2600000014a000000004d80, segment 70320128 1 3 0xcb740000002e2600000014a000000004d80]),
  (130,[segment 17888714 11 3 0xb688000000509b00000013400887ae522c5221eb948910887ae521c3221eb948508887ae520c1221eb948100887ae51fbe221eb947af4887ae51e3c221eb9476ec0000004d00, segment 18909596 1 3 0xc9740000002e2800000014e000000004e00, segment 70320128 1 3 0xc9740000002e2800000014e000000004e80]),
  (131,[segment 17696264 11 3 0xb694000000521d00000013800870304224421c0c10870c870304214221c0c108304870304204021c0c107efc8703041f3e21c0c107af48703041e3c21c0c1076ec0000004e00, segment 18413449 1 3 0xc7740000002e2a000000152000000004f00, segment 70320128 1 3 0xc9740000002e2a000000152000000004f00]),
  (131,[segment 16977636 11 3 0xb498000000529e00000013a0081877222c52061dc8891081877221c32061dc8850881877220c12061dc881008187721fbf2061dc87cf88187721ebd2061dc878f00000004e80, segment 17891181 1 3 0xc5700000002dab000000154000000004f80, segment 70320128 1 3 0xc7740000002e2c000000156000000004f80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb36_008 : Block grid 36 8 8 16 1036 :=
  intervalBlock 36 8 b36_008 (by decide +kernel)

def b36_016 : List (ℕ × List Piece) := [
  (132,[segment 16738651 10 3 0x2d29000000150800000004f801fed2b689107fb4ada1c31fed2b685087fb4ada0c11fed2b681007fb4ad9fbf1fed2b67cf87fb4ad9ebd1fed2b678f00000004f80, segment 70320128 1 3 0xc5700000002dad000000158000000005000]),
  (134,[segment 16114696 12 3 0x2cab0000001548400000050001ebc81089107af20421c31ebc81085087af20420c11ebc81081007af2041fbf1ebc8107cf87af2041ebd1ebc81078f07af2041dbb1ebc81074e80000005000, segment 16850110 1 4 0x31e20000000c3700000002daf00000015c000000005080, segment 70320128 1 3 0xc5700000002daf00000015c000000005100]),
  (133,[segment 15750948 9 2 0x2ca300000014400782b9222441e0ae48870c782b9221421e0ae488304782b9220401e0ae487efc782b921f3e1e0ae487af40000005100, segment 16295870 1 3 0xc36c0000002d3000000015e000000005100, segment 70320128 1 3 0xc36c0000002d3000000015e000000005180]),
  (133,[segment 15277961 9 2 0x2c2400000014600748fc4a1c31d23f128508748fc4a0c11d23f128100748fc49fbf1d23f127cf8748fc49ebd1d23f1278f00000005180, segment 70320128 1 3 0xc16c0000002d32000000162000000005180]),
  (133,[segment 14581837 9 2 0x2ba5000000148006f4026a2441bd009a870c6f4026a1421bd009a83046f4026a0401bd009a7efc6f40269f3e1bd009a7af40000005200, segment 15092304 1 3 0xbf680000002cb3000000164000000005200, segment 70320128 1 3 0xbf6c0000002d33000000164000000005200]),
  (134,[segment 14402748 8 2 0xae9c00000053001b7897881006de25e1fbf00000016cd80000005ab5000000168d000000059b3000000164c80000005300, segment 70320128 1 3 0xbd680000002cb4000000166000000005300]),
  (135,[segment 14348776 9 2 0x2b2800000014e000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c40000005380, segment 70320128 1 3 0xbd680000002cb600000016a000000005380]),
  (135,[segment 14390573 9 2 0x2aa9000000150000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c40000005400, segment 70320128 1 3 0xbb640000002c3700000016c000000005400])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb36_016 : Block grid 36 8 16 24 1069 :=
  intervalBlock 36 16 b36_016 (by decide +kernel)

def b36_024 : List (ℕ × List Piece) := [
  (135,[segment 14208826 9 2 0x2a2a000000152000000005cb9000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c80000005480, segment 14687189 1 3 0xb9640000002c39000000170000000005480, segment 70320128 1 3 0xbb640000002c39000000170000000005480]),
  (136,[segment 14170775 9 2 0x2a2b000000154000000005cb9000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c80000005500, segment 70320128 1 3 0xb9600000002bba000000172000000005500]),
  (137,[segment 14096349 9 2 0x29ad000000158000000005cb9000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c80000005600, segment 70320128 1 3 0xb7600000002bbb000000174000000005600]),
  (137,[segment 13914665 9 2 0x292e00000015a000000005cb9000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c80000005680, segment 70320128 1 3 0xb55c0000002b3c000000176000000005680]),
  (137,[segment 13660968 9 2 0x28af00000015c000000005cb9000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c80000005700, segment 70320128 1 3 0xb3580000002abd000000178000000005700]),
  (137,[segment 13477174 9 2 0x283000000015e000000005d3a000000172e40000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005780, segment 70320128 1 3 0xb1580000002abe00000017a000000005780]),
  (136,[segment 13284480 9 2 0x27b000000015e000000005d3a000000172e40000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005780, segment 70320128 1 3 0xaf540000002a3f00000017c000000005780]),
  (137,[segment 13006799 10 2 0x9cc40000005800000000174e80000005cb9000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c80000005800, segment 70320128 1 3 0xaf540000002a4000000017e000000005800])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb36_024 : Block grid 36 8 24 32 1092 :=
  intervalBlock 36 24 b36_024 (by decide +kernel)

def b36_032 : List (ℕ × List Piece) := [
  (136,[segment 12632163 8 2 0x9ac80000005880000000174e80000005cb9000000170e00000005bb700000016cd80000005ab4000000166cc0000005880, segment 70320128 1 3 0xab5000000029c1000000180000000005880]),
  (136,[segment 12296886 7 2 0x2633000000164000000005dbb000000174e80000005cb9000000170e00000005bb600000016ad00000005900, segment 70320128 1 3 0xa94c0000002941000000180000000005900]),
  (135,[segment 11675219 4 2 0x96d00000005980000000174e40000005c3700000016cd00000005980, segment 12727434 1 3 0xa74800000028c2000000182000000005980, segment 70320128 1 2 0x2942000000182000000005980]),
  (134,[segment 11350527 4 2 0x94d00000005980000000174e40000005c3700000016cd00000005980, segment 12418352 1 3 0xa5440000002842000000182000000005980, segment 70320128 1 2 0x28c3000000184000000005980]),
  (133,[segment 10583994 3 2 0x24b5000000168000000005d39000000170d40000005a00, segment 12103174 1 2 0x27c2000000182000000005a00, segment 70320128 1 2 0x2843000000184000000005a00]),
  (134,[segment 10635428 6 3 0x644800000008ed40000005a00000000178f00000005dbb000000174e80000005cb800000016ed40000005a00, segment 70320128 1 3 0xa13c0000002743000000184000000005a00]),
  (132,[segment 10242649 3 4 0x644800000018f1c000000233600000016a000000005d39000000170d80000005a80, segment 70320128 1 2 0x26c3000000184000000005a80]),
  (132,[segment 9825657 3 3 0x18f1800000022b600000016a000000005dba000000172d80000005a80, segment 70320128 1 3 0x19d380000006643000000184000000005a80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb36_032 : Block grid 36 8 32 40 1072 :=
  intervalBlock 36 32 b36_032 (by decide +kernel)

def b36_040 : List (ℕ × List Piece) := [
  (132,[segment 8870171 3 3 0x18d1000000061b700000016c000000005e3b000000174dc0000005b00, segment 10697929 1 3 0x1993000000065c3000000184000000005b00, segment 70320128 1 2 0x6644000000186000000005b00]),
  (131,[segment 8914186 3 4 0x634600000018b1000000061b700000016c000000005e3c000000174dc0000005b00, segment 70320128 1 2 0x65c3000000184000000005b00]),
  (130,[segment 8394181 3 3 0x18b1000000061b700000016c000000005e3c000000174dc0000005b00, segment 70320128 1 2 0x6543000000184000000005b00]),
  (128,[segment 7750138 2 3 0x6243000000184e00000001b80000000174dc0000005b00, segment 9401324 1 2 0x6442000000182000000005b00, segment 70320128 1 2 0x64c4000000186000000005b00]),
  (128,[segment 6383973 2 3 0x61c2000000182e00000005b80000000176e00000005b80, segment 8530472 1 2 0x63c1000000180000000005b80, segment 70320128 1 2 0x6443000000184000000005b80]),
  (127,[segment 5598086 2 3 0x6141000000180e00000005b80000000176e00000005b80, segment 7948613 1 3 0x18d1800000062c1000000180000000005b80, segment 8258840 1 2 0x63c3000000184000000005b80, segment 70320128 1 2 0x63c3000000184000000005b80]),
  (125,[segment 5553919 2 2 0x180e00000005b80000000176e00000005b80, segment 7700681 1 2 0x624000000017e000000005b80, segment 70320128 1 2 0x6342000000182000000005b80]),
  (124,[segment 4722097 2 2 0x17ee00000005b80000000176e00000005b80, segment 6700294 1 2 0x61c000000017e000000005b80, segment 70320128 1 2 0x6241000000180000000005b80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb36_040 : Block grid 36 8 40 48 1025 :=
  intervalBlock 36 40 b36_040 (by decide +kernel)

def b36_048 : List (ℕ × List Piece) := [
  (123,[segment 3826279 2 2 0x17ce00000005b80000000176e00000005b80, segment 6019858 1 3 0x1850800000060be00000017a000000005b80, segment 6507306 1 2 0x61c1000000180000000005b80, segment 70320128 1 2 0x61c1000000180000000005b80]),
  (120,[segment 4591507 2 2 0x17adc0000005b00000000172dc0000005b00, segment 6247025 1 2 0x60bf00000017c000000005b00, segment 70320128 1 1 0x180000000005b00]),
  (119,[segment 3711251 2 2 0x178dc0000005b00000000172dc0000005b00, segment 5641658 1 2 0x5fbe00000017a000000005b00, segment 70320128 1 1 0x17e000000005b00]),
  (118,[segment 3629340 2 3 0x5e3c000000176dc0000005b00000000170dc0000005b00, segment 70320128 1 2 0x5f3d000000178000000005b00]),
  (117,[segment 2670406 2 3 0x5dbb000000174dc0000005b00000000170dc0000005b00, segment 4242578 1 2 0x5ebc000000176000000005b00, segment 70320128 1 1 0x17a000000005b00]),
  (115,[segment 2580230 2 3 0x5d3a000000172d80000005a8000000016ed80000005a80, segment 4070684 1 2 0x5e3b000000174000000005a80, segment 70320128 1 1 0x178000000005a80]),
  (113,[segment 2465977 2 3 0x5cb9000000170d80000005a8000000016edc0000005a80, segment 70320128 1 1 0x174000000005a80]),
  (111,[segment 2332438 2 3 0x5c3800000016ed40000005a0000000016cd80000005a00, segment 3107762 1 1 0x172000000005a00, segment 70320128 1 1 0x174000000005a00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb36_048 : Block grid 36 8 48 56 936 :=
  intervalBlock 36 48 b36_048 (by decide +kernel)

def b36_056 : List (ℕ × List Piece) := [
  (110,[segment 2191811 2 3 0x5bb700000016cd40000005a0000000016ad40000005a00, segment 70320128 1 1 0x170000000005a00]),
  (107,[segment 1087505 2 2 0x16ad0000000598000000016ad40000005980, segment 2044419 1 1 0x16c000000005980, segment 70320128 1 1 0x16e000000005980]),
  (105,[segment 934491 2 2 0x168cc0000005900000000168d00000005900, segment 1889729 1 1 0x16a000000005900, segment 70320128 1 1 0x16c000000005900]),
  (103,[segment 772632 2 2 0x166c80000005880000000166cc0000005880, segment 1727709 1 1 0x168000000005880, segment 70320128 1 1 0x16a000000005880]),
  (101,[segment 70320128 1 2 0x5932000000162000000005880]),
  (99,[segment 70320128 1 2 0x58b1000000160000000005800]),
  (97,[segment 70320128 1 2 0x583000000015e000000005780]),
  (94,[segment 70320128 1 1 0x15c000000005700])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb36_056 : Block grid 36 8 56 64 816 :=
  intervalBlock 36 56 b36_056 (by decide +kernel)

def b36_064 : List (ℕ × List Piece) := [
  (92,[segment 70320128 1 1 0x15a000000005680]),
  (90,[segment 70320128 1 1 0x158000000005600]),
  (88,[segment 493877 2 2 0x156ac0000005500000000156ac0000005500, segment 70320128 1 1 0x158000000005500]),
  (85,[segment 70320128 1 2 0x552a000000152000000005480]),
  (82,[segment 70320128 1 1 0x150000000005400]),
  (80,[segment 70320128 1 1 0x14e000000005380]),
  (77,[segment 70320128 1 2 0x532600000014a000000005280]),
  (74,[segment 70320128 1 1 0x148000000005200])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb36_064 : Block grid 36 8 64 72 668 :=
  intervalBlock 36 64 b36_064 (by decide +kernel)

def b36_072 : List (ℕ × List Piece) := [
  (72,[segment 953286 2 2 0x1468c00000051000000001468c0000005100, segment 70320128 1 1 0x148000000005100]),
  (68,[segment 2079704 2 2 0x142840000005000000000142840000005000, segment 70320128 1 1 0x146000000005000]),
  (65,[segment 70320128 1 2 0x502000000013e000000004f80]),
  (62,[segment 2117303 2 2 0x13c780000004e8000000013c780000004e80, segment 70320128 1 1 0x13e000000004e80]),
  (59,[segment 78849 1 3 0x74e40000004e9d000000136000000004d80, segment 3076391 1 2 0x1db9000000136000000004d80, segment 70320128 1 1 0x13c000000004d80]),
  (67,[segment 690000 2 3 0x1fb40000001366c0000004c800150ea074e40000004c80, segment 771209 1 2 0x2033000000134000000004c80, segment 3879524 1 2 0x2032000000134000000004c80, segment 70320128 1 2 0x20ae000000138000000004c80]),
  (71,[segment 1366695 4 4 0x82c40000004c99000000130600000004b80029b54e76ec0a6d539d39029b54e70e00000004b80, segment 4419546 1 3 0x890c000000212f000000130000000004b80, segment 70320128 1 2 0x21ab000000134000000004b80]),
  (69,[segment 2028264 3 2 0x21af00000012a000f79741dba03de5d072e00000004a80, segment 2205998 1 2 0x21ac00000012c000000004a80, segment 4439777 1 2 0x21ac00000012c000000004a80, segment 70320128 1 2 0x222900000012e000000004a80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb36_072 : Block grid 36 8 72 80 533 :=
  intervalBlock 36 72 b36_072 (by decide +kernel)

def b36_080 : List (ℕ × List Piece) := [
  (70,[segment 2535855 4 2 0x88b4000000498004d635e78ec1358d79d3804d635e6ed80000004980, segment 2911112 1 2 0x22a9000000128000000004980, segment 3325129 1 2 0x22a9000000128000000004980, segment 70320128 1 2 0x22a8000000128000000004980]),
  (71,[segment 3182351 4 3 0x22aa0000001224400000048000611e1e78e81847879cb70611e1e6cd40000004800, segment 5517898 1 3 0x931c0000002326000000122000000004800, segment 70320128 1 2 0x2324000000124000000004800]),
  (69,[segment 3776408 5 2 0x232800000011a001ccfcc1ebc0733f3076e41ccfcc1c360733f306ad00000004680, segment 4299116 1 3 0x972000000023a400000011c000000004680, segment 5523181 1 3 0x972000000023a300000011c000000004680, segment 70320128 1 3 0x992000000023a200000011c000000004680]),
  (65,[segment 4451675 6 3 0x23a6000000114280000004480087dab67af421f6ad9e3b087dab674e021f6ad9bb6087dab66ad00000004480, segment 6358665 1 3 0x99240000002421000000114000000004480, segment 70320128 1 3 0x9d240000002420000000114000000004480]),
  (57,[segment 5058398 6 2 0x9090000000420009a5ebc7af42697af1dba09a5ebc72dc2697af1b3509a5ebc68cc0000004200, segment 5651679 1 3 0x9b24000000241f000000108000000004200, segment 70320128 1 3 0x9d24000000241e000000108000000004200]),
  (51,[segment 5668246 6 1 0x24a20acfb2c78ec2b3ecb1d390acfb2c70dc2b3ecb1b350acfb2c68cc2b3ecb1932, segment 6277564 0 2 0x9d28000000249c, segment 70320128 0 2 0x9f28000000249c]),
  (54,[segment 6129610 6 1 0x25210bb0f947af42ec3e51e3b0bb0f9474e42ec3e51c360bb0f946ad02ec3e519b2, segment 6848675 0 2 0x9f2c000000251a, segment 70320128 0 2 0xa12c0000002519]),
  (57,[segment 6571865 6 1 0x251f0c88eb27af43223ac9dba0c88eb272dc3223ac9b340c88eb266c83223ac98b0, segment 7419447 0 2 0xa1300000002598, segment 70320128 0 2 0xa3300000002597])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb36_080 : Block grid 36 8 80 88 494 :=
  intervalBlock 36 80 b36_080 (by decide +kernel)

def b36_088 : List (ℕ × List Piece) := [
  (60,[segment 7191641 7 1 0x967436de2c9ebd0db78b278f036de2c9dba0db78b272e036de2c9bb50db78b268cc36de2c9931, segment 7983837 0 2 0xa3300000002596, segment 70320128 0 2 0xa5300000002595]),
  (63,[segment 7455790 6 1 0x259c0e3885c7cf838e2171e3a0e3885c72dc38e2171b340e3885c66c438e217182f, segment 8529983 0 2 0xa5340000002614, segment 70320128 0 2 0xa5340000002613]),
  (67,[segment 8010643 7 1 0x98683d1dc99ebc0f4772676e83d1dc99cb70f477266cd03d1dc999b10f4772660bc3d1dc9972e, segment 9062887 0 3 0x2a530000000a5340000002612, segment 70320128 0 2 0xa7340000002611]),
  (68,[segment 8613105 7 1 0x9a6441b6789ebd106d9e278ec41b6789d39106d9e270d841b6789ab3106d9e264c441b678982f, segment 9604531 0 2 0xa7380000002690, segment 70320128 0 2 0xa938000000268f]),
  (71,[segment 8974909 7 1 0x9a5c44791e9ebd111e47a78ec44791e9d38111e47a6ed444791e9a32111e47a62c044791e97ae, segment 10120464 0 2 0xa938000000268e, segment 70320128 0 2 0xa938000000268d]),
  (75,[segment 9314925 9 1 0x9a584711369f3e11c44da7af44711369e3b11c44da74e04711369bb511c44da68c847113698af11c44da5cb4471136962c, segment 10629655 0 3 0x2b550000000a93c000000270c, segment 70320128 0 2 0xab3c000000270b]),
  (76,[segment 9882375 7 1 0x9c504b65839ebc12d960e76e84b65839cb712d960e6cd04b658399b112d960e60bc4b6583972d, segment 11125744 0 2 0xab3c000000270a, segment 70320128 0 2 0xad3c0000002709]),
  (78,[segment 10191315 7 1 0x9c4c4dc0e99ebc13703a676e44dc0e99c3613703a66acc4dc0e9993013703a65eb84dc0e996ac, segment 11612297 0 2 0xad400000002789, segment 70320128 0 2 0xad400000002787])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb36_088 : Block grid 36 8 88 96 558 :=
  intervalBlock 36 88 b36_088 (by decide +kernel)

def b36_096 : List (ℕ × List Piece) := [
  (80,[segment 10734000 7 1 0x9e4851e4d81ebc147936076e451e4d81c3614793606acc51e4d8193014793605eb851e4d816ac, segment 12102263 0 2 0xad400000002787, segment 70320128 0 2 0xaf400000002786]),
  (84,[segment 11009536 9 1 0x9e4453ff001f3e14ffc007af453ff001e3a14ffc0072d853ff001ab214ffc0062bc53ff00172d14ffc0058ac53ff00152a, segment 12577380 0 3 0x2c570000000ad400000002785, segment 70320128 0 2 0xaf400000002784]),
  (85,[segment 11262470 7 1 0x9e4055ed031f3d157b40c78e855ed031cb6157b40c6ac855ed0318af157b40c5cb055ed0315aa, segment 13022329 0 3 0x2c580000000af400000002784, segment 13043647 0 2 0xaf400000002783, segment 70320128 0 2 0xaf400000002782]),
  (86,[segment 11770291 7 1 0x9e3859ccd99ebc167336676e459ccd99c35167336668c459ccd9982e16733665ab059ccd995aa, segment 13489819 0 2 0xaf440000002802, segment 70320128 0 2 0xb1440000002801]),
  (87,[segment 12280369 7 1 0xa0345db1189e3b176c46274e05db1189bb4176c46266c45db118982e176c4625ab05db11895aa, segment 13931040 0 2 0xaf440000002801, segment 70320128 0 2 0xb1440000002800]),
  (89,[segment 12656179 8 1 0x280c1823c667cf8608f199e3b1823c6674e0608f199bb41823c6666c4608f19982e1823c665ab0608f1995aa, segment 14360618 0 2 0xb1440000002800, segment 70320128 0 2 0xb1440000002800]),
  (90,[segment 12936713 7 1 0xa02c62b3049e3b18acc1274e062b3049bb418acc1266c062b30497ad18acc1258ac62b3049529, segment 14781096 1 2 0x2c510000000a00062b3048080, segment 70320128 0 2 0xb3440000002800]),
  (92,[segment 13373415 8 1 0x280a1981fce7cf86607f39e3a1981fce72dc6607f39b331981fce64c06607f397ad1981fce58ac6607f39529, segment 15216587 1 2 0x2c510000000a0000000004100, segment 70320128 1 2 0x2cd10000000a0000000004180])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb36_096 : Block grid 36 8 96 104 693 :=
  intervalBlock 36 96 b36_096 (by decide +kernel)

def b36_104 : List (ℕ × List Piece) := [
  (93,[segment 13714597 8 1 0x28091a2894a7cf868a2529e3a1a2894a72dc68a2529b331a2894a64c068a25297ad1a2894a58ac68a2529529, segment 15620984 1 2 0x2c520000000a2000000004180, segment 70320128 1 2 0x2cd20000000a2000000004200]),
  (94,[segment 13678095 7 1 0xa024685b079f3d1a16c1e78e8685b079cb61a16c1e6ac8685b0798ae1a16c1e5aac685b079529, segment 16004375 1 2 0x2c520000000a2000000004200, segment 70320128 1 2 0x2cd20000000a2000000004300]),
  (97,[segment 14076777 8 1 0x28081ad96d27cf46b65b49e3a1ad96d272d86b65b49ab21ad96d262b86b65b496ab1ad96d254a46b65b49427, segment 16395099 1 3 0xb5640000002c520000000a2000000004280, segment 70320128 1 2 0x2cd20000000a2000000004380]),
  (98,[segment 14472316 8 1 0x28071b9a8f87cf46e6a3e1e3a1b9a8f872d86e6a3e1ab21b9a8f862b86e6a3e16ab1b9a8f854a46e6a3e1427, segment 16772668 1 3 0xb5680000002cd20000000a2000000004300, segment 70320128 1 2 0x2d520000000a2000000004400]),
  (99,[segment 14852099 9 1 0xa0187150019f3e1c540067af47150019e3a1c5400672d87150019ab21c5400662b871500196ab1c5400654a47150019427, segment 17145965 1 2 0x2cd20000000a2000000004400, segment 70320128 1 2 0x2d520000000a2000000004480]),
  (101,[segment 14894580 8 1 0x28051c68be87cf471a2fa1e391c68be870d471a2fa1a311c68be860b471a2fa162a1c68be852a071a2fa13a6, segment 17488892 1 3 0xb5680000002cd20000000a2000000004480, segment 70320128 1 2 0x2d520000000a2000000004580]),
  (100,[segment 15079379 7 1 0xa014730be99ebb1cc2fa674d8730be99ab11cc2fa660b4730be9962a1cc2fa652a0730be993a6, segment 17830681 1 2 0x2c520000000a2000000004500, segment 70320128 1 2 0x2d520000000a2000000004600]),
  (102,[segment 15461095 8 1 0x28041d7d5ce7cf475f5739e391d7d5ce70d475f5739a311d7d5ce60b475f573962a1d7d5ce52a075f57393a6, segment 18165961 1 3 0xb5680000002c520000000a2000000004580, segment 70320128 1 2 0x2d520000000a2000000004680])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb36_104 : Block grid 36 8 104 112 784 :=
  intervalBlock 36 104 b36_104 (by decide +kernel)

def b36_112 : List (ℕ × List Piece) := [
  (102,[segment 15976026 9 1 0xa00c79e32d1f3e1e78cb47af479e32d1e3a1e78cb472d879e32d1ab21e78cb462b879e32d16ab1e78cb454a479e32d1427, segment 18496470 1 2 0x2c520000000a2000000004600, segment 70320128 1 2 0x2cd20000000a2000000004700]),
  (103,[segment 16193690 9 1 0xa00c7b8c4d1f3e1ee313478e87b8c4d1cb61ee31346ac87b8c4d18ae1ee31345aac00000055290000001509c0000005325, segment 18794240 1 2 0x2c520000000a2000000004680, segment 70320128 1 2 0x2cd20000000a2000000004780]),
  (104,[segment 16626573 9 1 0xa0087ed9c69e3b1fb671a74dc7ed9c69b331fb671a64bc7ed9c6972c000000156a800000054a800000014e9800000052a4, segment 19094372 1 2 0x2c510000000a0000000004700, segment 70320128 1 2 0x2cd20000000a2000000004800]),
  (105,[segment 16830550 10 1 0x2782201a0ac78ec80682b1d38201a0ac6ed080682b19b0201a0ac5eb480682b162a000000152a000000053a600000014a9000000051a2, segment 19425929 1 2 0x2c510000000a0000000004780, segment 70320128 1 2 0x2cd20000000a2000000004880]),
  (107,[segment 17204351 10 1 0x278120d08fe78ec83423f9d3820d08fe6ed083423f99b020d08fe5eb4000000562a0000001529c00000053250000001488c0000005121, segment 19711981 1 3 0xb3640000002c510000000a0000000004800, segment 70320128 1 2 0x2cd10000000a0000000004900]),
  (106,[segment 17370776 9 1 0x9e0484874c1e3b2121d3074e084874c1bb42121d3066c000000057ad000000158a800000054a700000014c9000000051a2, segment 20039892 1 2 0x2bd10000000a0000000004880, segment 70320128 1 2 0x2c510000000a0000000004980]),
  (108,[segment 17452385 9 1 0x9e048526b09dba2149ac272d88526b09ab22149ac262b800000056ab0000001549c000000532400000014684000000501f, segment 20539395 1 3 0xb1600000002bd10000000a0000000004900, segment 70320128 1 2 0x2c510000000a0000000004a80]),
  (107,[segment 17105829 7 1 0x9c048281d29db820a074a6ecc000000592f00000015cac000000552600000014a88000000509f, segment 20955294 1 3 0xaf5c0000002b5000000009e000000004900, segment 70320128 1 2 0x2c510000000a0000000004b00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb36_112 : Block grid 36 8 112 120 842 :=
  intervalBlock 36 112 b36_112 (by decide +kernel)

def b36_120 : List (ℕ × List Piece) := [
  (110,[segment 19073890 11 1 0x9c009185b11cb924616c46cd40000005a33000000164c4000000582e00000015aac000000552800000014e940000005223000000144840000004380, segment 21486347 1 2 0x2bd000000009e000000004a80, segment 70320128 1 2 0x2c5000000009e000000004b80]),
  (111,[segment 19673130 11 1 0x9a009618151bb700000016cd800000059b2000000162c000000057ae00000015aac000000552800000014e940000005223000000144840000004580, segment 21928639 1 2 0x2bd000000009e000000004b00, segment 70320128 1 2 0x2bd000000009e000000004c00]),
  (111,[segment 20290864 9 1 0x9a000000005ab5000000164c4000000582f00000015cb000000055a90000001509800000052a4000000146880000004700, segment 22364222 1 2 0x2b4f00000009c000000004b80, segment 70320128 1 2 0x2bd000000009e000000004c80]),
  (112,[segment 20977734 10 1 0x260000000016ad40000005a34000000164c4000000582f00000015cb4000000562a0000001529c00000053250000001488c0000004800, segment 22809031 1 2 0x2b4f00000009c000000004c00, segment 70320128 1 2 0x2b4f00000009c000000004d00]),
  (112,[segment 21409068 8 1 0x2600000000164c4000000582f00000015cb4000000562a0000001529c00000053250000001488c0000004900, segment 23199952 1 2 0x2acf00000009c000000004c80, segment 70320128 1 2 0x2b4f00000009c000000004d80]),
  (113,[segment 21979070 10 1 0x2580000000168d000000059b3000000164c8000000582f00000015cb4000000562b000000154a000000053a600000014a900000004a00, segment 23608385 1 2 0x2ace00000009a000000004d00, segment 70320128 1 2 0x2b4e00000009a000000004e00]),
  (114,[segment 22483413 10 1 0x2580000000166cc0000005932000000162c400000057ae00000015ab000000055aa000000152a000000053a600000014a900000004b00, segment 23991159 1 2 0x2ace00000009a000000004d80, segment 70320128 1 2 0x2ace00000009a000000004e80]),
  (114,[segment 22921177 9 1 0x940000000059b3000000164c800000057ae00000015ab000000055aa000000152a000000053a600000014a900000004c00, segment 24374981 1 2 0x2a4d000000098000000004e00, segment 70320128 1 2 0x2ace00000009a000000004f00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb36_120 : Block grid 36 8 120 128 897 :=
  intervalBlock 36 120 b36_120 (by decide +kernel)

def b36_128 : List (ℕ × List Piece) := [
  (114,[segment 23441765 10 1 0x2480000000164c800000058b1000000160c000000057af00000015cb4000000562b000000154a4000000542700000014c940000004c80, segment 24664615 1 2 0x29cd000000098000000004e80, segment 70320128 1 2 0x2a4d000000098000000004f00]),
  (114,[segment 23654240 8 1 0x2480000000162c4000000583000000015cb4000000562b000000154a4000000542700000014c940000004d80, segment 24863874 1 2 0x29cc000000096000000004e80, segment 70320128 1 2 0x29cc000000096000000004f80]),
  (114,[segment 23954264 9 1 0x900000000058b1000000160c000000057af00000015cb800000056ac000000156a800000054a800000014e980000004e00, segment 25051132 1 2 0x294c000000096000000004f00, segment 70320128 1 2 0x294c000000096000000004f80]),
  (113,[segment 24040614 7 1 0x8e00000000583000000015cb4000000562b000000154a4000000542700000014c940000004e80, segment 25215304 1 2 0x28cb000000094000000004f00, segment 70320128 1 2 0x28cb000000094000000004f80]),
  (112,[segment 24411336 8 1 0x2300000000160c000000057af00000015cb800000056ad000000156a800000054a800000014e980000004f00, segment 25412665 1 2 0x284a000000092000000004f00, segment 70320128 1 2 0x28cb000000094000000004f80]),
  (112,[segment 24776662 9 2 0x634600000008a0000000057af00000015cb800000056ad000000158b000000055ab000000154a800000054a800000014e9c0000004f80, segment 25566702 1 2 0x27ca000000092000000004f80, segment 70320128 1 2 0x284a000000092000000004f80]),
  (112,[segment 24851028 8 1 0x228000000015cb800000056ad000000158b000000055ab000000154a4000000542700000014c980000005000, segment 25706322 1 2 0x2749000000090000000005000, segment 70320128 1 2 0x27c9000000090000000005000]),
  (112,[segment 25144121 10 1 0x220000000015cb800000056ad000000158b000000055ab000000154a800000054a9000000150a000000053a700000014c980000005080, segment 70320128 1 2 0x66c800000008e000000005080])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb36_128 : Block grid 36 8 128 136 903 :=
  intervalBlock 36 128 b36_128 (by decide +kernel)

def b36_136 : List (ℕ × List Piece) := [
  (112,[segment 25149283 9 1 0x8600000000572e00000015ab4000000562c000000156ac000000552a000000152a000000053a700000014c980000005100, segment 70320128 1 2 0x664700000008c000000005100]),
  (112,[segment 25205037 8 1 0x210000000015ab4000000562c000000156ac00000055290000001509c000000532600000014a940000005180, segment 70320128 1 2 0x65c700000008c000000005180]),
  (111,[segment 25429291 9 2 0x61420000000820000000056ad000000158b000000055ab000000154a800000054a9000000150a000000053a700000014c980000005180, segment 70320128 1 2 0x654600000008a000000005180]),
  (111,[segment 25368534 8 2 0x18304000000200000000015ab4000000562c000000156ac000000552a000000152a4000000542700000014c980000005200, segment 70320128 1 2 0x64c5000000088000000005200]),
  (110,[segment 25269538 7 2 0x604000000007e0000000056ad000000158b000000055ab000000154a800000054a800000014e980000005200, segment 26297490 1 2 0x2444000000086000000005200, segment 70320128 1 2 0x6444000000086000000005200]),
  (110,[segment 24599494 5 2 0x5fbf00000007c00000000572e000000158ac0000005529000000150980000005280, segment 26346956 1 2 0x23c3000000084000000005280, segment 70320128 1 2 0x63c3000000084000000005280]),
  (108,[segment 24916187 5 2 0x5f3e00000007a0000000056ad000000156a800000054a800000014e980000005280, segment 70320128 1 2 0x62c2000000082000000005280]),
  (107,[segment 24646149 5 2 0x5ebd0000000780000000056ad000000156a800000054a800000014e980000005280, segment 70320128 1 2 0x6241000000080000000005280])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb36_136 : Block grid 36 8 136 144 881 :=
  intervalBlock 36 136 b36_136 (by decide +kernel)

def b36_144 : List (ℕ × List Piece) := [
  (106,[segment 23541096 4 2 0x178f00000001d8000000015cb800000055aa0000001529c0000005300, segment 26401707 1 2 0x613f00000007c000000005300, segment 70320128 1 2 0x61c000000007e000000005300]),
  (105,[segment 23847281 4 3 0x5dbb000000174e80000001c8000000015ab400000055aa0000001529c0000005300, segment 70320128 1 2 0x60be00000007a000000005300]),
  (104,[segment 23280241 4 3 0x5d3a000000172e40000001c0000000015ab400000055aa0000001529c0000005300, segment 26354739 1 2 0x603d000000078000000005300, segment 70320128 1 2 0x603e00000007a000000005300]),
  (102,[segment 21443845 3 2 0x5c3800000006e00000000562b0000001549c0000005300, segment 26043028 1 2 0x5f3b000000074000000005300, segment 70320128 1 2 0x5fbc000000076000000005300]),
  (100,[segment 21649791 3 2 0x5bb700000006c0000000055aa0000001529c0000005300, segment 26132345 1 2 0x5e3a000000072000000005300, segment 70320128 1 2 0x5ebb000000074000000005300]),
  (98,[segment 21800200 3 2 0x5b35000000068000000005529000000150980000005280, segment 26120479 1 2 0x5db9000000070000000005280, segment 70320128 1 2 0x5e3a000000172000000005280]),
  (96,[segment 21914056 3 2 0x5ab5000000066000000005529000000150980000005280, segment 25930557 1 2 0x5cb700000016c000000005280, segment 70320128 1 2 0x5d3800000016e000000005280]),
  (95,[segment 20571018 3 2 0x59b2000000062000000005529000000150980000005280, segment 25609431 1 2 0x5c3600000006a000000005280, segment 70320128 1 2 0x5cb700000016c000000005280])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb36_144 : Block grid 36 8 144 152 806 :=
  intervalBlock 36 144 b36_144 (by decide +kernel)

def b36_152 : List (ℕ × List Piece) := [
  (91,[segment 20525891 3 1 0x600000000054a800000014e940000005200, segment 25623863 1 2 0x5b34000000166000000005200, segment 70320128 1 1 0x16a000000005200]),
  (90,[segment 18616642 3 2 0x582f00000005c0000000054a800000014e940000005200, segment 25149562 1 2 0x5a32000000162000000005200, segment 70320128 1 1 0x168000000005200]),
  (87,[segment 20180188 2 2 0x15eb8000000168000000014c900000005180, segment 25145729 1 2 0x59b1000000160000000005180, segment 70320128 1 1 0x164000000005180]),
  (85,[segment 17759769 2 2 0x15ab0000000158000000014c900000005180, segment 24310413 1 2 0x582f00000015c000000005180, segment 70320128 1 1 0x160000000005180]),
  (81,[segment 19317435 2 2 0x158b000000015000000001488c0000005100, segment 24202990 1 1 0x15a000000005100, segment 70320128 1 1 0x15e000000005100]),
  (80,[segment 18571503 3 2 0x55290000000500000000052a5000000146880000005080, segment 24015514 1 2 0x56ac000000156000000005080, segment 70320128 1 1 0x15a000000005080]),
  (77,[segment 17501340 3 2 0x542700000004c000000005224000000144840000005000, segment 23711986 1 2 0x55aa000000152000000005000, segment 70320128 1 1 0x156000000005000]),
  (74,[segment 15952135 3 2 0x53250000000480000000051a3000000142800000004f80, segment 23217078 1 2 0x54a800000014e000000004f80, segment 70320128 1 1 0x152000000004f80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb36_152 : Block grid 36 8 152 160 665 :=
  intervalBlock 36 152 b36_152 (by decide +kernel)

def b36_160 : List (ℕ × List Piece) := [
  (70,[segment 17121424 2 2 0x1488c00000011000000001407c0000004f00, segment 22404723 1 1 0x14c000000004f00, segment 70320128 1 1 0x14e000000004f00]),
  (66,[segment 21049522 2 3 0x51a300000014488000000108000000013c780000004e00, segment 70320128 1 1 0x148000000004e00]),
  (63,[segment 14918835 2 2 0x1407c0000000f0000000013a700000004d80, segment 21820186 1 2 0x5122000000142000000004d80, segment 70320128 1 1 0x144000000004d80]),
  (58,[segment 18958031 2 2 0x13c740000000e000000001366c0000004c80, segment 70320128 1 1 0x13e000000004c80]),
  (54,[segment 22209509 2 3 0x4e1c0000001366c0000000d00000000130600000004b80, segment 70320128 1 1 0x13a000000004b80]),
  (49,[segment 21226775 2 2 0x132600000000b8000000012c580000004a80, segment 70320128 1 1 0x134000000004a80]),
  (43,[segment 18032482 1 2 0x4b1600000002a000000004980, segment 70320128 1 1 0x12c000000004980]),
  (36,[segment 16733627 1 2 0x4912000000022000000004800, segment 70320128 1 1 0x124000000004800])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb36_160 : Block grid 36 8 160 168 439 :=
  intervalBlock 36 160 b36_160 (by decide +kernel)

def b36_168 : List (ℕ × List Piece) := [
  (28,[segment 16167963 1 2 0x470e00000001a000000004600, segment 70320128 1 1 0x11c000000004600]),
  (17,[segment 70320128 1 1 0x10000000004380]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb36_168 : Block grid 36 8 168 176 45 :=
  intervalBlock 36 168 b36_168 (by decide +kernel)

def b36_176 : List (ℕ × List Piece) := [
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
theorem cb36_176 : Block grid 36 8 176 184 0 :=
  intervalBlock 36 176 b36_176 (by decide +kernel)

def b36_184 : List (ℕ × List Piece) := [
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
theorem cb36_184 : Block grid 36 8 184 192 0 :=
  intervalBlock 36 184 b36_184 (by decide +kernel)

def b36_192 : List (ℕ × List Piece) := [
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
theorem cb36_192 : Block grid 36 8 192 200 0 :=
  intervalBlock 36 192 b36_192 (by decide +kernel)

def b36_200 : List (ℕ × List Piece) := [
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
theorem cb36_200 : Block grid 36 8 200 208 0 :=
  intervalBlock 36 200 b36_200 (by decide +kernel)

def b36_208 : List (ℕ × List Piece) := [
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
theorem cb36_208 : Block grid 36 8 208 216 0 :=
  intervalBlock 36 208 b36_208 (by decide +kernel)

def b36_216 : List (ℕ × List Piece) := [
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
theorem cb36_216 : Block grid 36 8 216 224 0 :=
  intervalBlock 36 216 b36_216 (by decide +kernel)

def b36_224 : List (ℕ × List Piece) := [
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
theorem cb36_224 : Block grid 36 8 224 232 0 :=
  intervalBlock 36 224 b36_224 (by decide +kernel)

def b36_232 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (7,[segment 242574 2 1 0x689007671c183001d9c7058b, segment 70320128 0 1 0x708])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb36_232 : Block grid 36 8 232 240 7 :=
  intervalBlock 36 232 b36_232 (by decide +kernel)

def b36_240 : List (ℕ × List Piece) := [
  (11,[segment 592895 1 1 0x1e1c0485ff860b, segment 70320128 0 1 0x785]),
  (14,[segment 878843 2 1 0x78501ad1f6183006b47d858a, segment 70320128 0 2 0x20340000000603]),
  (15,[segment 1224780 1 1 0x2010095826060b, segment 1350477 0 1 0x802, segment 70320128 0 2 0x22240000000401]),
  (17,[segment 1521999 3 1 0x200c0b9ca7860c02e729e162c0b9ca7850a, segment 70320128 0 1 0x800]),
  (17,[segment 1786277 3 1 0x1e080da0d2858b000000114280000004489, segment 1928158 0 1 0x800, segment 70320128 0 1 0x800]),
  (16,[segment 2225985 1 1 0x1e04000000450a, segment 70320128 0 1 0x780]),
  (16,[segment 2540856 1 1 0x1e040000004489, segment 70320128 0 1 0x780]),
  (15,[segment 2971053 1 1 0x1c040000004489, segment 70320128 0 1 0x700])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb36_240 : Block grid 36 8 240 248 121 :=
  intervalBlock 36 240 b36_240 (by decide +kernel)

def b36_248 : List (ℕ × List Piece) := [
  (18,[segment 3456626 1 1 0x1a000000004180, segment 70320128 1 1 0x1a000000004180]),
  (18,[segment 3687098 1 2 0x460c000000016000000004200, segment 70320128 1 1 0x18000000004200]),
  (17,[segment 3777113 1 1 0x14000000004280, segment 70320128 1 1 0x114000000004280]),
  (16,[segment 3783558 1 2 0x4489000000010000000004280, segment 70320128 1 1 0x112000000004280]),
  (15,[segment 3454883 1 2 0x440700000000c000000004280, segment 70320128 1 1 0x110000000004280]),
  (12,[segment 2865198 1 2 0x4305000000108000000004200, segment 70320128 1 1 0x10c000000004200]),
  (9,[segment 70320128 1 2 0x4204000000106000000004180]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb36_248 : Block grid 36 8 248 256 105 :=
  intervalBlock 36 248 b36_248 (by decide +kernel)

def b36_256 : List (ℕ × List Piece) := [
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
theorem cb36_256 : Block grid 36 8 256 264 0 :=
  intervalBlock 36 256 b36_256 (by decide +kernel)

def b36_264 : List (ℕ × List Piece) := [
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
theorem cb36_264 : Block grid 36 8 264 272 0 :=
  intervalBlock 36 264 b36_264 (by decide +kernel)

def b36_272 : List (ℕ × List Piece) := [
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
theorem cb36_272 : Block grid 36 8 272 280 0 :=
  intervalBlock 36 272 b36_272 (by decide +kernel)

def b36_280 : List (ℕ × List Piece) := [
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
theorem cb36_280 : Block grid 36 8 280 288 0 :=
  intervalBlock 36 280 b36_280 (by decide +kernel)

def b36_288 : List (ℕ × List Piece) := [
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
theorem cb36_288 : Block grid 36 8 288 296 0 :=
  intervalBlock 36 288 b36_288 (by decide +kernel)

def b36_296 : List (ℕ × List Piece) := [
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
theorem cb36_296 : Block grid 36 8 296 304 0 :=
  intervalBlock 36 296 b36_296 (by decide +kernel)

def b36_304 : List (ℕ × List Piece) := [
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
theorem cb36_304 : Block grid 36 8 304 312 0 :=
  intervalBlock 36 304 b36_304 (by decide +kernel)

def b36_312 : List (ℕ × List Piece) := [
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
theorem cb36_312 : Block grid 36 8 312 320 0 :=
  intervalBlock 36 312 b36_312 (by decide +kernel)

def b36_320 : List (ℕ × List Piece) := [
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
theorem cb36_320 : Block grid 36 8 320 328 0 :=
  intervalBlock 36 320 b36_320 (by decide +kernel)

def b36_328 : List (ℕ × List Piece) := [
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
theorem cb36_328 : Block grid 36 8 328 336 0 :=
  intervalBlock 36 328 b36_328 (by decide +kernel)

def b36_336 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (15,[segment 70320128 1 2 0x438700000010c000000004300]),
  (24,[segment 70320128 1 3 0x11830000000458b000000114000000004500])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb36_336 : Block grid 36 8 336 344 39 :=
  intervalBlock 36 336 b36_336 (by decide +kernel)

def b36_344 : List (ℕ × List Piece) := [
  (30,[segment 12279604 1 2 0x478e00000011a000000004680, segment 70320128 1 1 0x11e000000004680]),
  (35,[segment 11069096 1 2 0x4911000000020000000004780, segment 14996249 1 1 0x124000000004780, segment 70320128 1 1 0x126000000004780]),
  (41,[segment 15662098 2 3 0x4a950000001284c0000000900000000124480000004880, segment 70320128 1 1 0x12c000000004880]),
  (44,[segment 15424701 2 2 0x12e580000000a80000000128500000004900, segment 70320128 1 1 0x130000000004900]),
  (49,[segment 11749179 2 2 0x132600000000b8000000012c540000004a00, segment 16884546 1 2 0x4d9a000000132000000004a00, segment 70320128 1 1 0x136000000004a00]),
  (52,[segment 13535345 2 2 0x136680000000c8000000012e580000004a80, segment 17610179 1 2 0x4e9d000000138000000004a80, segment 70320128 1 1 0x13a000000004a80]),
  (53,[segment 16484324 2 2 0x13a700000000d80000000130600000004a80, segment 70320128 1 1 0x13c000000004a80]),
  (56,[segment 16785002 2 3 0x4f9f00000013c780000000e80000000132640000004b00, segment 70320128 1 1 0x140000000004b00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb36_344 : Block grid 36 8 344 352 360 :=
  intervalBlock 36 344 b36_344 (by decide +kernel)

def b36_352 : List (ℕ × List Piece) := [
  (59,[segment 15372988 2 2 0x1407c0000000f00000000132600000004b80, segment 18869414 1 2 0x51a2000000142000000004b80, segment 70320128 1 1 0x144000000004b80]),
  (60,[segment 16836175 2 2 0x144880000001000000000132600000004b80, segment 19197786 1 1 0x146000000004b80, segment 70320128 1 1 0x148000000004b80]),
  (62,[segment 16687833 2 1 0x1100000000134640000004c00, segment 70320128 1 1 0x148000000004c00]),
  (64,[segment 17471934 2 2 0x14a940000001180000000134640000004c00, segment 70320128 1 1 0x4c000000004c00]),
  (65,[segment 17158026 2 1 0x1280000000134640000004c00, segment 19116503 1 1 0x4e000000004c00, segment 70320128 1 1 0x50000000004c00]),
  (67,[segment 17590690 2 2 0x14e9c0000001300000000134640000004c00, segment 70320128 1 1 0x52000000004c00]),
  (71,[segment 17196480 4 2 0x150a0000000138000000013c780000004e1b000000134640000004c00, segment 18831785 1 2 0x56ab000000054000000004c00, segment 70320128 1 2 0x56ab000000054000000004c00]),
  (69,[segment 17941395 4 1 0x148000000013a740000004e1c0000001366c0000004b80, segment 70320128 1 1 0x58000000004b80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb36_352 : Block grid 36 8 352 360 517 :=
  intervalBlock 36 352 b36_352 (by decide +kernel)

def b36_360 : List (ℕ × List Piece) := [
  (73,[segment 17945483 7 1 0x54000000004e9d000000138700000004d9b000000134680000004c99000000130600000004b80, segment 70320128 1 2 0x582e00000005a000000004b80]),
  (74,[segment 17872276 7 1 0x56000000004e9d000000138700000004d9b000000134680000004c99000000130600000004b80, segment 70320128 1 2 0x58af00000005c000000004b80]),
  (71,[segment 17461165 4 1 0x160000000013c780000004e9d000000138700000004b00, segment 17985502 1 1 0x5e000000004b00, segment 70320128 1 1 0x5e000000004b00]),
  (75,[segment 17316813 8 1 0x168000000013c780000004e9d000000138700000004d9b000000134680000004c99000000130600000004a80, segment 70320128 1 2 0x1a31000000060000000004a80]),
  (75,[segment 16993147 8 1 0x170000000013c780000004e9d000000138700000004d9b000000134680000004c99000000130600000004a00, segment 70320128 1 2 0x1ab2000000062000000004a00]),
  (75,[segment 16716662 8 1 0x178000000013e7c0000004f1e00000013a740000004e1c0000001366c0000004d1a000000132640000004980, segment 70320128 1 2 0x1b33000000064000000004980]),
  (75,[segment 16502094 8 1 0x180000000013e7c0000004f1e00000013a740000004e1c0000001366c0000004d1a000000132640000004900, segment 70320128 1 2 0x1bb3000000064000000004900]),
  (75,[segment 16037038 8 1 0x1880000000140800000004f9f00000013c780000004e9d000000138700000004d9b000000134680000004880, segment 16493432 1 2 0x1c34000000066000000004880, segment 70320128 1 2 0x1c34000000066000000004880])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb36_360 : Block grid 36 8 360 368 593 :=
  intervalBlock 36 360 b36_360 (by decide +kernel)

def b36_368 : List (ℕ × List Piece) := [
  (74,[segment 15542023 8 1 0x190000000014284000000502000000013e7c0000004f1e00000013a740000004e1c0000001366c0000004780, segment 16149312 1 2 0x1c35000000068000000004800, segment 70320128 1 2 0x1cb5000000068000000004880]),
  (75,[segment 14876613 8 1 0x19000000001448800000050a1000000140800000004f9e00000013a700000004d9a000000132640000004680, segment 15777479 1 2 0x1cb5000000068000000004800, segment 70320128 1 2 0x1cb600000006a000000004880]),
  (75,[segment 14151203 8 1 0x19800000001468c0000005122000000142800000004f9e00000013a700000004d9a000000132600000004500, segment 15416647 1 2 0x1d3600000006a000000004780, segment 70320128 1 2 0x1d3600000006a000000004800]),
  (72,[segment 13500605 6 1 0x1a00000000142800000004f9e00000013a6c0000004d190000001305c0000004380, segment 15051332 1 2 0x1d3700000006c000000004700, segment 70320128 1 1 0x6c000000004800]),
  (75,[segment 10739770 5 1 0x680451f01d14a600000014a88000000509d0000001385c0000004b13, segment 14409872 5 2 0x1d3700000006c0000000050a1000000140800000004f9f00000013c780000004580, segment 70320128 1 2 0x1db700000006c000000004780]),
  (72,[segment 10927978 5 1 0x6a04535fb514a614d7ed44a88000000509d000000138600000004b94, segment 14057993 1 2 0x1db700000006c000000004580, segment 14262315 1 1 0x6e000000004780, segment 70320128 1 1 0x6e000000004780]),
  (75,[segment 11293560 7 1 0x6c045629bc1427158a6f04c9000000051a1000000140740000004e19000000130580000004a94, segment 13804361 2 2 0x78e00000001b8000000013e7c0000004600, segment 70320128 1 2 0x1eb800000006e000000004700]),
  (74,[segment 10840617 6 1 0x1b0114ad45252a052b51493a400000014684000000501d000000138640000004c16, segment 13301652 2 2 0x78e00000001b80000000142840000004580, segment 70320128 1 2 0x1eb9000000070000000004680])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb36_368 : Block grid 36 8 368 376 592 :=
  intervalBlock 36 368 b36_368 (by decide +kernel)

def b36_376 : List (ℕ × List Piece) := [
  (72,[segment 10376643 5 1 0x6c084f2ae1942513cab864884000000501d000000138640000004c16, segment 12913597 1 2 0x1e3800000006e000000004500, segment 70320128 1 2 0x1f39000000070000000004680]),
  (73,[segment 10623328 7 1 0x6e08510cb014a814432c04e94510cb012220000001427c0000004f1c000000136640000004c17, segment 12522426 1 2 0x1eb9000000070000000004500, segment 70320128 1 2 0x1f39000000070000000004600]),
  (72,[segment 10000657 6 1 0x1b83131322254a44c4c88942513132224884000000501e00000013a6c0000004d18, segment 12066260 1 2 0x1eb9000000070000000004480, segment 70320128 1 2 0x1f39000000070000000004580]),
  (73,[segment 9805664 7 1 0x6e0c4acfb0152912b3ec050944acfb01221000000140780000004e9b000000134640000004c17, segment 11631499 2 2 0x7ce40000001c00000000142840000004400, segment 70320128 1 2 0x1fba000000072000000004500]),
  (72,[segment 9494173 7 1 0x6e10486f4e95aa121bd3a5298486f4e92a20000001427c0000004f1c000000136680000004c98, segment 11179572 2 2 0x7ce40000001c00000000142840000004380, segment 70320128 1 2 0x1fba000000072000000004480]),
  (71,[segment 9288176 7 1 0x701446dcf815aa11b73e0529846dcf812a211b73e0427c0000004f1d0000001386c0000004d19, segment 10705324 2 2 0x7ce80000001c80000000142840000004300, segment 70320128 1 2 0x1fba000000072000000004400]),
  (69,[segment 8769399 6 1 0x1c0610b9eee549842e7bb92a20000001427c0000004f1d0000001386c0000004d19, segment 10277696 1 2 0x1f3a000000072000000004280, segment 70320128 1 2 0x1fba000000072000000004380]),
  (68,[segment 8380846 5 1 0x70183ff0d7162a0ffc35c52943ff0d712210ffc35c40780000004e9c, segment 9880607 1 2 0x1f3a000000072000000004200, segment 70320128 1 2 0x1fba000000072000000004300])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb36_376 : Block grid 36 8 376 384 570 :=
  intervalBlock 36 376 b36_376 (by decide +kernel)

def b36_384 : List (ℕ × List Piece) := [
  (68,[segment 7971244 5 1 0x701c3cd0d616290f3435850903cd0d611a00f343583e740000004e1b, segment 9444713 1 3 0x7efc0000001f3a000000072000000004180, segment 70320128 1 2 0x1fba000000072000000004280]),
  (66,[segment 7628784 5 1 0x70203a33f8162a0e8cfe052943a33f812210e8cfe040780000004e9c, segment 9016218 1 2 0x1f3a000000072000000004100, segment 70320128 1 2 0x1fba000000072000000004180]),
  (63,[segment 7256874 4 1 0x1c090dd765458a8375d9514a50dd76544884375d95101e, segment 8537857 0 2 0x7ce40000001c00, segment 70320128 0 2 0x7ee80000001c80]),
  (63,[segment 6754983 4 1 0x1c0a0ce254e569833895392a10ce254e40783389538e9c, segment 8081185 0 2 0x7ce40000001c00, segment 70320128 0 2 0x7ee80000001c80]),
  (62,[segment 6496940 5 1 0x702c319156162b0c64558549831915612a20c64558427c3191560f1d, segment 7617153 0 2 0x7ce40000001c01, segment 70320128 0 2 0x7ce40000001c00]),
  (60,[segment 5890011 4 1 0x1b8c0b3bfb65ab02cefed95a60b3bfb64a842cefed901e, segment 7123603 0 3 0x1f3e00000007ae40000001c03, segment 70320128 0 2 0x7ce40000001c01]),
  (58,[segment 5693236 4 1 0x1b8d0adbe6858a02b6f9a13a30adbe6844802b6f9a0f9e, segment 6663794 0 2 0x7ae40000001c04, segment 70320128 0 2 0x7ce40000001c03]),
  (55,[segment 5168205 3 1 0x6e38276e26962909db89a5090276e2691a0, segment 6165016 0 2 0x78e40000001c06, segment 70320128 0 2 0x7ae40000001c04])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb36_384 : Block grid 36 8 384 392 495 :=
  intervalBlock 36 384 b36_384 (by decide +kernel)

def b36_392 : List (ℕ × List Piece) := [
  (54,[segment 4933039 4 1 0x1b8f0968b5e56a025a2d793a40968b5e468425a2d7901f, segment 5692372 0 2 0x78e40000001c07, segment 70320128 0 2 0x7ae40000001c06]),
  (51,[segment 4313526 3 1 0x6c4420e8db1628083a36c4e8c20e8db1120, segment 5191439 0 2 0x76e00000001b89, segment 70320128 0 2 0x78e00000001b88]),
  (50,[segment 4044767 4 1 0x1b1207b6fbe58ac1edbef952607b6fbe4a881edbef90a0, segment 4694088 1 2 0x1db800000006e2c23d0241326, segment 70320128 0 2 0x76e00000001b8a]),
  (47,[segment 3607602 4 1 0x1a9306e186456a81b861914a506e186448881b861910a0, segment 4196109 0 2 0x74dc0000001b0c, segment 70320128 0 2 0x76e00000001b8c]),
  (43,[segment 3127143 3 1 0x685417dbb395a705f6ece4c8c17dbb39121, segment 3680203 0 2 0x72dc0000001b0f, segment 70320128 0 2 0x74dc0000001b0e]),
  (41,[segment 2826203 4 1 0x1a160563fb656ac158fed95270563fb64c90158fed91a2, segment 70320128 0 2 0x70d80000001a90]),
  (38,[segment 2284251 3 1 0x6660116d6d95a8045b5b64e90116d6d91a2, segment 2668639 1 2 0x1bb50000000684c145c2f93a7, segment 70320128 0 2 0x6ed40000001a12]),
  (34,[segment 1862934 3 1 0x64680e368b15a9038da2c50940e368b1223, segment 2159728 0 2 0x6cd00000001995, segment 70320128 0 2 0x6cd00000001994])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb36_392 : Block grid 36 8 392 400 358 :=
  intervalBlock 36 392 b36_392 (by decide +kernel)

def b36_400 : List (ℕ × List Piece) := [
  (27,[segment 1368512 1 1 0x62700a70e014a5, segment 1634071 0 1 0x1918, segment 70320128 0 1 0x1917]),
  (24,[segment 985072 2 1 0x179e01e0fe054a00783f813a5, segment 1127646 0 2 0x64c4000000181b, segment 70320128 0 1 0x189a]),
  (16,[segment 528088 1 1 0x5a8404076c1426, segment 607546 0 1 0x171f, segment 70320128 0 1 0x171e]),
  (6,[segment 78604 1 1 0x52980099861427, segment 70320128 0 1 0x1525]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb36_400 : Block grid 36 8 400 408 73 :=
  intervalBlock 36 400 b36_400 (by decide +kernel)

def b36_408 : List (ℕ × List Piece) := [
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
theorem cb36_408 : Block grid 36 8 408 416 0 :=
  intervalBlock 36 408 b36_408 (by decide +kernel)

def b36_416 : List (ℕ × List Piece) := [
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
theorem cb36_416 : Block grid 36 8 416 424 0 :=
  intervalBlock 36 416 b36_416 (by decide +kernel)

def b36_424 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (12,[segment 70320128 1 1 0x10a000000004280]),
  (25,[segment 10293327 1 1 0x18000000004580, segment 70320128 1 1 0x118000000004580]),
  (34,[segment 14446041 1 2 0x4891000000020000000004780, segment 70320128 1 1 0x122000000004780]),
  (42,[segment 16983456 2 3 0x4a950000001285000000009800000001264c0000004900, segment 70320128 1 1 0x12c000000004900]),
  (48,[segment 16112543 2 2 0x1305c0000000b0000000012c580000004a80, segment 70320128 1 1 0x132000000004a80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb36_424 : Block grid 36 8 424 432 161 :=
  intervalBlock 36 424 b36_424 (by decide +kernel)

def b36_432 : List (ℕ × List Piece) := [
  (54,[segment 13742857 2 3 0x4d9b000000134680000000c80000000132640000004c00, segment 70320128 1 1 0x138000000004c00]),
  (58,[segment 10438473 2 2 0x13a700000000d80000000138700000004d00, segment 14828250 1 1 0x13c000000004d00, segment 70320128 1 1 0x13e000000004d00]),
  (63,[segment 11160997 2 3 0x502000000013e7c0000000f0000000013c780000004e00, segment 14939258 1 1 0x142000000004e00, segment 70320128 1 1 0x144000000004e00]),
  (67,[segment 11135202 2 2 0x144840000001000000000140800000004f00, segment 14553577 1 1 0x146000000004f00, segment 70320128 1 1 0x148000000004f00]),
  (71,[segment 10672105 2 2 0x1488c0000001100000000144880000005000, segment 70320128 1 1 0x14a000000005000]),
  (75,[segment 9930273 2 2 0x14c940000001200000000146880000005080, segment 15450041 1 2 0x542800000014e000000005080, segment 70320128 1 1 0x152000000005080]),
  (79,[segment 8974619 2 2 0x1509c000000130000000014a900000005180, segment 11992916 2 1 0x548000000014a940000005180, segment 14483485 1 1 0x154000000005180, segment 70320128 1 1 0x156000000005180]),
  (81,[segment 10838109 2 2 0x152a0000000138000000014c940000005200, segment 15388452 1 1 0x156000000005200, segment 70320128 1 1 0x15a000000005200])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb36_432 : Block grid 36 8 432 440 548 :=
  intervalBlock 36 432 b36_432 (by decide +kernel)

def b36_440 : List (ℕ × List Piece) := [
  (85,[segment 9579037 2 2 0x156a800000014800000001509c0000005300, segment 14326488 1 2 0x56ad000000158000000005300, segment 70320128 1 1 0x15c000000005300]),
  (88,[segment 10853193 2 3 0x56ad000000158ac0000001500000000152a00000005380, segment 14986710 1 1 0x15e000000005380, segment 70320128 1 1 0x160000000005380]),
  (91,[segment 11812479 2 3 0x57af00000015cb00000001580000000154a40000005400, segment 15462369 1 1 0x162000000005400, segment 70320128 1 1 0x164000000005400]),
  (94,[segment 10416114 3 2 0x582e00000005a0000000056ad000000156a80000005480, segment 15817882 1 2 0x59b2000000162000000005480, segment 70320128 1 1 0x168000000005480]),
  (95,[segment 11159752 2 2 0x162bc0000001700000000158ac0000005500, segment 16099061 1 1 0x166000000005500, segment 70320128 1 1 0x16a000000005500]),
  (98,[segment 11748298 2 3 0x59b3000000164c0000000178000000015ab00000005580, segment 16332812 1 1 0x16a000000005580, segment 70320128 1 1 0x16e000000005580]),
  (100,[segment 12218491 2 2 0x168c4000000180000000015cb40000005600, segment 16532818 1 1 0x16c000000005600, segment 70320128 1 1 0x170000000005600]),
  (104,[segment 10778561 2 3 0x5b3600000016acc0000001900000000160b80000005680, segment 15579173 1 2 0x5cb800000016e000000005680, segment 16703419 1 1 0x172000000005680, segment 70320128 1 1 0x174000000005680])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb36_440 : Block grid 36 8 440 448 755 :=
  intervalBlock 36 440 b36_440 (by decide +kernel)

def b36_448 : List (ℕ × List Piece) := [
  (106,[segment 11170170 2 3 0x5bb700000016cd00000001980000000162bc0000005700, segment 16848637 1 2 0x5d39000000170000000005700, segment 70320128 1 1 0x176000000005700]),
  (108,[segment 13142732 2 3 0x5cb9000000170d40000001a00000000162bc0000005700, segment 17797771 1 2 0x5e3b000000174000000005700, segment 70320128 1 1 0x178000000005700]),
  (110,[segment 11740449 2 2 0x172d80000001a80000000166c00000005780, segment 17072023 1 2 0x5ebb000000174000000005780, segment 17920424 1 1 0x17a000000005780, segment 70320128 1 1 0x17a000000005780]),
  (112,[segment 13485168 2 3 0x5dbb000000174e00000001b80000000166c00000005780, segment 18648438 1 2 0x5fbd000000178000000005780, segment 70320128 1 1 0x17e000000005780]),
  (114,[segment 13597931 2 2 0x178e40000001c00000000168c40000005800, segment 18089643 1 2 0x603e00000017a000000005800, segment 18778902 1 2 0x614000000017e000000005800, segment 70320128 1 1 0x180000000005800]),
  (115,[segment 15007682 2 2 0x17ae80000001c80000000168c40000005800, segment 19395554 1 2 0x613f00000017c000000005800, segment 70320128 1 1 0x182000000005800]),
  (117,[segment 13721119 2 2 0x17cf00000001d8000000016ac80000005880, segment 18926983 1 2 0x61bf00000017c000000005880, segment 19520753 1 2 0x62c2000000182000000005880, segment 70320128 1 1 0x184000000005880]),
  (120,[segment 15036646 3 2 0x5fbd000000078000000005bb600000016ac80000005880, segment 19602484 1 2 0x62c1000000180000000005880, segment 70320128 1 2 0x6343000000184000000005880])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb36_448 : Block grid 36 8 448 456 902 :=
  intervalBlock 36 448 b36_448 (by decide +kernel)

def b36_456 : List (ℕ × List Piece) := [
  (121,[segment 16181709 3 2 0x603e00000007a000000005bb600000016ac80000005880, segment 20559829 1 2 0x6342000000182000000005880, segment 70320128 1 2 0x6444000000186000000005880]),
  (122,[segment 16132757 2 2 0x185000000001f8000000016cc80000005880, segment 20702640 1 2 0x63c3000000084000000005880, segment 70320128 1 2 0x64c5000000188000000005880]),
  (125,[segment 17121641 3 2 0x61c1000000080000000005c3700000016cc80000005880, segment 21376234 1 3 0x1952800000064c5000000088000000005880, segment 70320128 1 2 0x654600000018a000000005880]),
  (126,[segment 17033527 3 2 0x6242000000082000000005c3700000016cc80000005880, segment 21581490 1 3 0x1972c000000654600000008a000000005880, segment 70320128 1 2 0x664700000008c000000005880]),
  (127,[segment 17903098 3 2 0x62c3000000084000000005c3700000016cc80000005880, segment 21967570 1 3 0x1993000000065c700000008c000000005880, segment 70320128 1 2 0x66c800000008e000000005880]),
  (128,[segment 18681207 3 2 0x6344000000086000000005c3700000016cc80000005880, segment 22400198 1 2 0x66c800000008e000000005880, segment 70320128 1 2 0x6749000000090000000005880]),
  (129,[segment 19386288 3 2 0x63c600000008a000000005c3700000016cc80000005880, segment 22712453 1 2 0x6749000000090000000005880, segment 70320128 1 2 0x67cb000000094000000005880]),
  (131,[segment 19258059 3 2 0x644700000008c000000005cb700000016cc80000005880, segment 22979910 1 3 0x1a14000000067ca000000092000000005880, segment 70320128 1 2 0x68cc000000096000000005880])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb36_456 : Block grid 36 8 456 464 1009 :=
  intervalBlock 36 456 b36_456 (by decide +kernel)

def b36_464 : List (ℕ × List Piece) := [
  (131,[segment 20603215 3 2 0x64c800000008e000000005c3600000016ac40000005800, segment 23296918 1 2 0x68cc000000096000000005800, segment 70320128 1 2 0x694d000000098000000005800]),
  (133,[segment 21131791 4 2 0x195200000002380000000172e00000005bb5000000168c40000005800, segment 23570474 1 3 0x1a74c000000694d000000098000000005800, segment 70320128 1 2 0x69ce00000009a000000005800]),
  (133,[segment 21617021 4 2 0x1951c0000002300000000172e00000005bb5000000168c40000005800, segment 23837840 1 2 0x69ce00000009a000000005800, segment 70320128 1 2 0x6a4e00000009a000000005800]),
  (134,[segment 22565916 5 3 0x1993000000065c700000008c000000005cb900000016ed80000005ab3000000164c00000005780, segment 70320128 1 2 0x2acf00000009c000000005780]),
  (135,[segment 22941967 5 4 0x66cd0000001993000000065c700000008c000000005cb900000016ed80000005ab3000000164c00000005780, segment 70320128 1 2 0x6b5000000009e000000005780]),
  (135,[segment 23267048 6 3 0x66cd0000001991c0000002300000000172e40000005c3800000016cd40000005a32000000162bc0000005700, segment 70320128 1 2 0x6bd10000000a0000000005700]),
  (135,[segment 23732386 7 3 0x19d3800000026c700000008c000000005c3800000016edc0000005b35000000168cc0000005931000000160bc0000005680, segment 70320128 1 2 0x2c520000000a2000000005680]),
  (136,[segment 23870723 8 3 0x67cf00000009d1c0000002300000000170e00000005bb700000016cd80000005ab4000000166c800000058b000000015ebc0000005680, segment 70320128 1 2 0x2cd20000000a2000000005680])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb36_464 : Block grid 36 8 464 472 1072 :=
  intervalBlock 36 464 b36_464 (by decide +kernel)

def b36_472 : List (ℕ × List Piece) := [
  (136,[segment 23622765 8 2 0x9f180000002280000000172e40000005c3800000016edc0000005ab4000000166c800000058b000000015eb80000005600, segment 24694460 1 2 0x2d530000000a4000000005600, segment 70320128 1 2 0x2d530000000a4000000005600]),
  (136,[segment 23710614 8 2 0xa1180000002280000000170e00000005bb700000016cd40000005a33000000164c4000000582f00000015cb80000005580, segment 24706850 1 2 0x2dd40000000a6000000005580, segment 70320128 1 2 0x2dd40000000a6000000005580]),
  (135,[segment 23786645 8 2 0xa31c0000002300000000170e00000005bb700000016cd80000005ab5000000168cc0000005931000000160bc0000005500, segment 24703009 1 2 0x2dd50000000a8000000005500, segment 70320128 1 2 0x2e550000000a8000000005500]),
  (135,[segment 23834667 9 2 0x294700000008c000000005c3800000016edc0000005b3600000016ad40000005a34000000166c800000058b000000015ebc0000005480, segment 24682518 1 2 0x2e550000000a8000000005480, segment 70320128 1 2 0x2ed50000000a8000000005480]),
  (135,[segment 24004076 11 2 0x29c800000008e000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc0000005400, segment 70320128 1 2 0x2ed60000000aa000000005400]),
  (135,[segment 23859871 12 2 0xa7240000002400000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb80000005380, segment 70320128 1 2 0x2f570000000ac000000005380]),
  (135,[segment 23837391 12 2 0xa9280000002480000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb80000005300, segment 70320128 1 2 0x2fd70000000ac000000005300]),
  (134,[segment 23793343 11 2 0x2acd000000098000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc0000005280, segment 70320128 1 2 0x2fd80000000ae000000005280])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb36_472 : Block grid 36 8 472 480 1081 :=
  intervalBlock 36 472 b36_472 (by decide +kernel)

def b36_480 : List (ℕ × List Piece) := [
  (134,[segment 23705317 11 2 0x2b520000000a2000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc0000005200, segment 24309463 1 2 0x30580000000ae000000005200, segment 70320128 1 2 0x30590000000b0000000005200]),
  (133,[segment 23415955 11 1 0xac000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc0000005180, segment 24176331 1 2 0x30590000000b0000000005180, segment 70320128 1 2 0x30d90000000b0000000005200]),
  (133,[segment 23315456 11 1 0xae000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc0000005100, segment 24020559 1 2 0x30da0000000b2000000005100, segment 70320128 1 2 0x30da0000000b2000000005180]),
  (133,[segment 22974019 12 1 0x2c00000000172e40000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc0000005000, segment 23825197 1 2 0x315a0000000b2000000005080, segment 23838818 1 2 0x315a0000000b2000000005100, segment 70320128 1 2 0x315a0000000b2000000005100]),
  (132,[segment 22820214 12 1 0x2c00000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb80000004f80, segment 23630421 1 2 0x315b0000000b4000000005000, segment 70320128 1 2 0x315b0000000b4000000005080]),
  (132,[segment 22652666 12 1 0x2c80000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb80000004f00, segment 23385788 1 2 0x31db0000000b4000000004f80, segment 70320128 1 2 0x31db0000000b4000000005000]),
  (131,[segment 22430276 12 1 0x2d00000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb80000004e00, segment 23124138 1 2 0x31dc0000000b6000000004f00, segment 70320128 1 2 0x31dc0000000b6000000004f80]),
  (131,[segment 22016586 13 1 0xb4000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc000000572e00000015ab40000004d80, segment 22821720 1 2 0x325c0000000b6000000004e80, segment 70320128 1 2 0x325c0000000b6000000004f00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb36_480 : Block grid 36 8 480 488 1059 :=
  intervalBlock 36 480 b36_480 (by decide +kernel)

def b36_488 : List (ℕ × List Piece) := [
  (130,[segment 22187468 13 1 0xb600a946e61f3e2a51b987af4a946e61e3c2a51b9876eca946e61d3a00000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc0000004c80, segment 70320128 1 2 0x325c0000000b6000000004e00]),
  (130,[segment 22040043 14 1 0x2d802a09bd68304a826f5a0402a09bd67efca826f59f3e2a09bd67af4a826f59e3c2a09bd676eca826f59d3a2a09bd672e4a826f59c382a09bd66edc00000059b3000000164c80000004c00, segment 22606792 1 2 0x32dd0000000b8000000004d80, segment 70320128 1 2 0x32dd0000000b8000000004e00]),
  (129,[segment 21912814 14 1 0x2e0029cb9dc870ca72e77214229cb9dc8304a72e77204029cb9dc7efca72e771f3e29cb9dc7af4a72e771e3c29cb9dc76eca72e771d3a29cb9dc72e4a72e771c3829cb9dc6edc0000004b00, segment 22946196 1 2 0x32dd0000000b8000000004d00, segment 70320128 1 2 0x32dd0000000b8000000004d80]),
  (129,[segment 21945733 12 1 0x2e0029dbb0a8910a76ec2a1c329dbb0a8508a76ec2a0c129dbb0a80fca76ec29f3d29dbb0a78eca76ec29d3929dbb0a70e0a76ec29bb729dbb0a6cd80000004a00, segment 23252761 1 2 0x335e0000000ba000000004c80, segment 70320128 1 2 0x335e0000000ba000000004d00]),
  (128,[segment 22223128 12 1 0x2e002a632308910a98c8c21c32a632308508a98c8c20c12a6323080fca98c8c1f3d2a6323078eca98c8c1d392a6323070e0a98c8c1bb72a632306cd80000004980, segment 23543400 1 2 0x335e0000000ba000000004c00, segment 70320128 1 2 0x335e0000000ba000000004c80]),
  (127,[segment 22439441 12 1 0x2e802accc228910ab3308a1c32accc228508ab3308a0c12accc228100ab33089fbe2accc227af0ab33089dba2accc2272e0ab33089bb72accc226cd80000004880, segment 23804018 1 2 0x335e0000000ba000000004b80, segment 70320128 1 2 0x33de0000000ba000000004c00]),
  (127,[segment 22389360 12 1 0x2e802ab44e08b14aad13822442ab44e0870caad13821422ab44e08300aad1381fbe2ab44e07af0aad1381dba2ab44e072e0aad1381bb62ab44e06ad40000004780, segment 24047745 1 2 0x33df0000000bc000000004b00, segment 70320128 1 2 0x33df0000000bc000000004b80]),
  (126,[segment 22608431 12 1 0x2f002b1f45e8b14ac7d17a2442b1f45e870cac7d17a1422b1f45e8300ac7d179fbe2b1f45e7af0ac7d179dba2b1f45e72e0ac7d179bb62b1f45e6ad40000004680, segment 24273702 1 2 0x33df0000000bc000000004a80, segment 70320128 1 2 0x345f0000000bc000000004b00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb36_488 : Block grid 36 8 488 496 1026 :=
  intervalBlock 36 488 b36_488 (by decide +kernel)

def b36_496 : List (ℕ × List Piece) := [
  (125,[segment 22449747 11 1 0xbc00ab4729a3462ad1ca68b14ab4729a1c22ad1ca68300ab47299fbe2ad1ca67af0ab47299dba2ad1ca672e0ab47299bb62ad1ca66ad00000004580, segment 24485783 1 2 0x33df0000000bc000000004a00, segment 70320128 1 2 0x345f0000000bc000000004a80]),
  (125,[segment 22632231 13 1 0xbc00acab93a3462b2ae4e8b14acab93a2442b2ae4e8708acab93a0c02b2ae4e7ef8acab939ebc2b2ae4e76e8acab939cb82b2ae4e6ed8acab939ab42b2ae4e66cc0000004480, segment 24677354 1 2 0x345f0000000bc000000004980, segment 70320128 1 2 0x345f0000000bc000000004a00]),
  (124,[segment 22620024 13 1 0xbc00ac93bc23462b24ef08b14ac93bc22432b24ef08504ac93bc203f2b24ef07cf4ac93bc1e3b2b24ef074e4ac93bc1c372b24ef06cd4ac93bc1a332b24ef064c80000004380, segment 24850053 1 2 0x34600000000be000000004900, segment 70320128 1 2 0x34e00000000be000000004980]),
  (122,[segment 22556580 11 1 0xbe00ac17d223c72b05f488d18ac17d222432b05f488504ac17d2203e2b05f487aecac17d21d382b05f486ed8ac17d21ab42b05f4866c80000004200, segment 25005158 1 2 0x34600000000be000000004800, segment 70320128 1 2 0x34e00000000be000000004880]),
  (121,[segment 21811312 10 1 0x2f81299a0e09324a6683823c6299a0e08b0ca668382140299a0e07ef0a668381db9299a0e070d8a668381ab3299a0e064c4a66838182f, segment 25137869 1 2 0x34600000000be000000004780, segment 70320128 1 2 0x34e00000000be000000004800]),
  (120,[segment 22182264 10 1 0x2f812a4f2f08f18a93cbc22c42a4f2f08704a93cbc203e2a4f2f07aeca93cbc1d382a4f2f06ed4a93cbc1a332a4f2f064c4a93cbc182f, segment 25237426 1 2 0x34e00000000be000000004680, segment 70320128 1 2 0x34e00000000be000000004780]),
  (119,[segment 22422233 10 1 0x2f812ac45b29120ab116ca3452ac45b28908ab116ca0bf2ac45b27cf0ab116c9db92ac45b270d8ab116c9ab42ac45b266c8ab116c98b0, segment 25271286 1 2 0x34e00000000be000000004600, segment 25292756 1 2 0x35600000000be000000004680, segment 70320128 1 2 0x35600000000be000000004680]),
  (118,[segment 22612303 12 1 0x2f822b2129e8f1cac84a7a3462b2129e8b14ac84a7a2432b2129e8500ac84a79fbd2b2129e78e8ac84a79cb72b2129e6cd4ac84a79a332b2129e64c4ac84a79830, segment 25233222 1 2 0x34e00000000be000000004580, segment 70320128 1 2 0x35600000000be000000004580])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb36_496 : Block grid 36 8 496 504 974 :=
  intervalBlock 36 496 b36_496 (by decide +kernel)

def b36_504 : List (ℕ × List Piece) := [
  (116,[segment 22564940 11 1 0xbe0cac282623c72b0a0988d18ac282622c52b0a098890cac282621402b0a0987ef4ac28261e3a2b0a09872dcac28261b352b0a09868ccac28261931, segment 25167028 1 2 0x34e00000000be000000004480, segment 70320128 1 2 0x35600000000be000000004500]),
  (114,[segment 22681527 11 1 0xbe10ad0bdba3c72b42f6e8d18ad0bdba2c42b42f6e8708ad0bdba0c02b42f6e7ef4ad0bdb9e3a2b42f6e72e0ad0bdb9bb62b42f6e6ad0ad0bdb99b2, segment 25087712 1 2 0x34e00000000be000000004380, segment 70320128 1 2 0x35600000000be000000004400]),
  (113,[segment 22746356 13 1 0xbe14ad8a7a23462b629e88b14ad8a7a22442b629e88708ad8a7a20c02b629e87ef8ad8a7a1ebc2b629e876e8ad8a7a1cb82b629e86ed8ad8a7a1ab42b629e866c8ad8a7a18b1, segment 25001602 1 2 0x34e00000000be000000004300, segment 70320128 1 2 0x35600000000be000000004300]),
  (111,[segment 22876652 13 1 0xbe18ae88f623462ba23d88b14ae88f622442ba23d8870cae88f621412ba23d880fcae88f61f3d2ba23d878ecae88f61d392ba23d870dcae88f61b352ba23d868ccae88f61932, segment 24895466 1 2 0x34e00000000be000000004200, segment 70320128 1 2 0x35600000000be000000004200]),
  (106,[segment 22828229 9 1 0xbe1cae2a62a2c52b8a98a8708ae2a62a0c02b8a98a7ef8ae2a629ebc2b8a98a76e8ae2a629cb82b8a98a6ed8ae2a629ab4, segment 24776568 0 2 0xd3800000002f80, segment 70320128 0 2 0xd5800000002f80]),
  (106,[segment 22684265 11 1 0xbe24ad1134a2c52b444d28910ad1134a1c22b444d28300ad11349fbe2b444d27af0ad11349dba2b444d272e0ad11349bb62b444d26ad0ad113499b3, segment 24644844 0 3 0x34e10000000c0a80000001480, segment 70320128 0 3 0x35620000000c2c00000001780]),
  (102,[segment 22524062 9 1 0xbe2cabd84f22c52af613c8708abd84f20c02af613c7ef8abd84f1ebc2af613c76e8abd84f1cb82af613c6ed8abd84f1ab4, segment 24502274 0 3 0x34e00000000be240000000402, segment 70320128 0 3 0x35600000000be600000000b84]),
  (100,[segment 22997625 12 1 0x2f8c2bdd4f28910af753ca1c32bdd4f28508af753ca0c12bdd4f28100af753c9fbe2bdd4f27af0af753c9dba2bdd4f272e0af753c9bb72bdd4f26cd8af753c9ab5, segment 24347268 0 3 0x34e00000000be280000000486, segment 70320128 0 3 0x34e00000000be2c0000000506])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb36_504 : Block grid 36 8 504 512 868 :=
  intervalBlock 36 504 b36_504 (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem band36 : Block grid 36 8 0 512 30458 :=
  (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb36_000 cb36_008) (EHP.Certificates.SexticBands.join cb36_016 cb36_024)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb36_032 cb36_040) (EHP.Certificates.SexticBands.join cb36_048 cb36_056))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb36_064 cb36_072) (EHP.Certificates.SexticBands.join cb36_080 cb36_088)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb36_096 cb36_104) (EHP.Certificates.SexticBands.join cb36_112 cb36_120)))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb36_128 cb36_136) (EHP.Certificates.SexticBands.join cb36_144 cb36_152)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb36_160 cb36_168) (EHP.Certificates.SexticBands.join cb36_176 cb36_184))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb36_192 cb36_200) (EHP.Certificates.SexticBands.join cb36_208 cb36_216)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb36_224 cb36_232) (EHP.Certificates.SexticBands.join cb36_240 cb36_248))))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb36_256 cb36_264) (EHP.Certificates.SexticBands.join cb36_272 cb36_280)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb36_288 cb36_296) (EHP.Certificates.SexticBands.join cb36_304 cb36_312))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb36_320 cb36_328) (EHP.Certificates.SexticBands.join cb36_336 cb36_344)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb36_352 cb36_360) (EHP.Certificates.SexticBands.join cb36_368 cb36_376)))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb36_384 cb36_392) (EHP.Certificates.SexticBands.join cb36_400 cb36_408)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb36_416 cb36_424) (EHP.Certificates.SexticBands.join cb36_432 cb36_440))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb36_448 cb36_456) (EHP.Certificates.SexticBands.join cb36_464 cb36_472)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb36_480 cb36_488) (EHP.Certificates.SexticBands.join cb36_496 cb36_504))))))

def b44_000 : List (ℕ × List Piece) := [
  (97,[segment 21844425 15 1 0xbc40a6a8e4a1c329aa3928508a6a8e4a0c129aa3928100a6a8e49fbf29aa3927cf4a6a8e49e3b29aa39274e4a6a8e49c3829aa3926edca6a8e49b3629aa3926ad4a6a8e49a3429aa39266cca6a8e49932, segment 23025503 0 4 0xd5a4000000345f0000000bc30000000058a, segment 70320128 0 4 0xd5a4000000345f0000000bc3c000000070a]),
  (104,[segment 21339167 13 3 0xbc48000000428500000010800a2ce0fa24428b383e870ca2ce0fa14228b383e8304a2ce0fa04028b383e7ef8a2ce0f9ebc28b383e76e8a2ce0f9cb828b383e6edca2ce0f9b3628b383e6ad40000004200, segment 22666533 1 3 0xcf7c0000002f0d00000010e000000004200, segment 70320128 1 3 0xd17c0000002f0d00000010e000000004200]),
  (111,[segment 20714379 14 2 0xbc4c000000438027827168b149e09c5a2442782716870c9e09c5a142278271683009e09c59fbe27827167af09e09c59dba278271672e09e09c59bb627827166ad49e09c59a34278271666cc0000004380, segment 22298352 1 4 0x34e80000000cf7c0000002f0f000000116000000004380, segment 70320128 1 3 0xd17c0000002f0e000000116000000004380]),
  (115,[segment 19684290 11 2 0x2e9500000011400962de123c7258b7848d18962de12243258b7848504962de1203e258b7847aec962de11d39258b78470dc962de11b35258b78468cc0000004500, segment 21913402 1 4 0x34670000000cd780000002e9000000011c000000004500, segment 70320128 1 3 0xcf780000002e9000000011e000000004500]),
  (120,[segment 18967579 12 2 0xba5c0000004600242d8368f1c90b60da346242d8368b1090b60da1c1242d83680f890b60d9ebb242d83674e090b60d9bb6242d8366ad090b60d99b2242d83662c40000004600, segment 21505111 2 4 0xd19c000000335e0000000ba4c000000490000000011c340000004600, segment 70320128 2 3 0x33de0000000ba4c000000490000000011e340000004600]),
  (121,[segment 18984145 13 2 0x2e9800000011c0090d668a3c724359a28d1890d668a2c524359a2890c90d668a14124359a280fc90d6689f3c24359a276e890d6689cb824359a26ed890d6689ab424359a266cc0000004700, segment 21094682 2 3 0x335e0000000ba580000004a800000001223c0000004700, segment 70320128 2 3 0x335e0000000ba580000004a800000001223c0000004700]),
  (121,[segment 18533905 10 2 0xb86400000048002359c228f1c8d6708a2c42359c2287088d6708a0bf2359c227cf08d67089dba2359c2272e08d67089bb62359c226ad00000004800, segment 20667889 2 3 0x32de0000000ba600000004b80000000126440000004800, segment 70320128 1 3 0xcd780000002e99000000130000000004880]),
  (124,[segment 18899022 13 8 0x2e1b000000134680000004c99000000130600000004b9700000012c580000004a950000001220090302722c5240c09c891090302721c3240c09c850890302720c1240c09c80fc9030271f3d240c09c78ec9030271d39240c09c70e09030271bb7240c09c6cd80000004880, segment 20225318 2 3 0x32dd0000000b86c0000004d0000000012a4c0000004900, segment 70320128 1 4 0x33e60000000cb740000002e1b000000134000000004980])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb44_000 : Block grid 44 8 0 8 913 :=
  intervalBlock 44 0 b44_000 (by decide +kernel)

def b44_008 : List (ℕ × List Piece) := [
  (123,[segment 18773211 11 8 0x2e1c000000136680000004c9800000012e5c0000004b1600000012a540000004a14000000126008f3a6da24423ce9b6870c8f3a6da14223ce9b683048f3a6da04023ce9b67efc8f3a6d9f3e23ce9b67af48f3a6d9e3c23ce9b676ec0000004980, segment 19764783 1 3 0xcb740000002e1d000000138000000004a00, segment 70320128 1 3 0xcb740000002e1e00000013a000000004a80]),
  (124,[segment 18306863 11 6 0x2d9e00000013a700000004d9a000000132600000004b9600000012a008bab97a24422eae5e870c8bab97a14222eae5e83048bab97a04022eae5e7efc8bab979f3e22eae5e7af48bab979e3c22eae5e76ec0000004a80, segment 19288952 1 3 0xc9740000002e2000000013e000000004b00, segment 70320128 1 3 0xcb740000002e2000000013e000000004b00]),
  (130,[segment 17966254 15 4 0x2d9e00000013a6c0000004d1800000012e0089125721c3224495c850889125720c1224495c81008912571fbf224495c7cf88912571ebd224495c78f08912571dbb224495c74e88912571cb9224495c70e08912571bb7224495c6cd80000004b80, segment 70320128 2 4 0xcd94000000325d0000000b8880000005080000000134640000004c00]),
  (126,[segment 17357496 10 4 0xb684000000501d000000138640000004c00211b5708910846d5c21c3211b5708508846d5c20c1211b5708100846d5c1fbf211b5707cf8846d5c1ebd211b57078f00000004c00, segment 18298453 1 3 0xc7700000002da4000000146000000004c80, segment 70320128 1 3 0xc7700000002da4000000146000000004c80]),
  (129,[segment 16994096 12 4 0xb49000000051a000000013e6c0000004d002069e60891081a79821c32069e60850881a79820c12069e60810081a7981fbf2069e607cf881a7981ebd2069e6078f081a7981dbb2069e6074e80000004d00, segment 70320128 2 3 0x31dc0000000b69800000052800000001386c0000004d00]),
  (132,[segment 16534060 14 3 0x2d22000000142700000004d801f8945889107e251621c31f8945885087e251620c11f8945881007e25161fbf1f894587cf87e25161ebd1f8945878f07e25161dbb1f8945874e87e25161cb91f8945870e00000004d80, segment 70320128 2 4 0xc98c000000315c0000000b6a0000000538000000013c740000004e00]),
  (128,[segment 15975304 9 3 0xb290000000519e00000013a0079e1c422441e78710870c79e1c421421e78710830479e1c420401e787107efc79e1c41f3e1e787107af40000004e80, segment 16740644 1 3 0xc36c0000002d2a000000152000000004e80, segment 70320128 1 3 0xc56c0000002d2a000000152000000004e80]),
  (129,[segment 15551028 9 3 0xb298000000529f00000013c0076a51a22441da9468870c76a51a21421da9468830476a51a20401da94687efc76a51a1f3e1da94687af40000004f00, segment 16192850 1 3 0xc36c0000002d2b000000154000000004f00, segment 70320128 1 3 0xc36c0000002d2c000000156000000004f80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb44_008 : Block grid 44 8 8 16 1021 :=
  intervalBlock 44 8 b44_008 (by decide +kernel)

def b44_016 : List (ℕ × List Piece) := [
  (130,[segment 15043467 9 3 0xb0a400000054210000001400072c5c5a2441cb1716870c72c5c5a1421cb1716830472c5c5a0401cb17167efc72c5c59f3e1cb17167af40000005000, segment 70320128 1 3 0xc16c0000002d2d000000158000000005000]),
  (132,[segment 14525408 10 3 0x2c2b0000001548800000050801bb47c089106ed1f021c31bb47c085086ed1f020c11bb47c081006ed1f01fbf1bb47c07cf86ed1f01ebd1bb47c078f00000005080, segment 70320128 1 4 0x30e00000000bf680000002caf00000015c000000005080]),
  (132,[segment 14089436 9 3 0xaeb40000005624000000146006b7e6e21c31adf9b885086b7e6e20c11adf9b881006b7e6e1fbf1adf9b87cf86b7e6e1ebd1adf9b878f00000005180, segment 70320128 1 3 0xbf680000002cb000000015e000000005180]),
  (132,[segment 13463388 9 3 0xacbc00000057250000001480066b7ae224419adeb8870c66b7ae214219adeb8830466b7ae204019adeb87efc66b7ae1f3e19adeb87af40000005200, segment 70320128 1 3 0xbd640000002c32000000162000000005200]),
  (132,[segment 13104145 8 3 0x2b3100000016098000000528018fe822870c63fa08a14218fe822830463fa08a04018fe8227efc63fa089f3e18fe8227af40000005280, segment 70320128 1 3 0xbb640000002c33000000164000000005280]),
  (133,[segment 12845738 8 2 0xaaa0000000538000000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c40000005380, segment 70320128 1 3 0xb9600000002bb4000000166000000005380]),
  (134,[segment 12845955 9 2 0x2a29000000150000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c40000005400, segment 70320128 1 3 0xb9600000002bb600000016a000000005400]),
  (134,[segment 12894899 8 2 0xa8a80000005480000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c80000005480, segment 70320128 1 3 0xb7600000002bb700000016c000000005480])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb44_016 : Block grid 44 8 16 24 1059 :=
  intervalBlock 44 16 b44_016 (by decide +kernel)

def b44_024 : List (ℕ × List Piece) := [
  (135,[segment 12734635 9 2 0x29ab000000154000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c40000005500, segment 13179861 1 3 0xb75c0000002b39000000170000000005500, segment 70320128 1 3 0xb75c0000002b39000000170000000005500]),
  (135,[segment 12677717 9 2 0x292c000000156000000005cb9000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c80000005580, segment 70320128 1 3 0xb55c0000002b3a000000172000000005580]),
  (135,[segment 12561832 9 2 0x28ad000000158000000005cb9000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c80000005600, segment 70320128 1 3 0xb3580000002abb000000174000000005600]),
  (135,[segment 12295954 9 2 0x282e00000015a000000005cb9000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c80000005680, segment 70320128 1 3 0xb1540000002a3c000000176000000005680]),
  (135,[segment 12243304 8 2 0xa0bc0000005700000000172e40000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005700, segment 70320128 1 3 0xaf540000002a3d000000178000000005700]),
  (135,[segment 11939121 8 2 0x9ec00000005780000000172e40000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005780, segment 70320128 1 3 0xad5000000029be00000017a000000005780]),
  (135,[segment 11661176 8 2 0x9cc40000005800000000174e80000005cb9000000170e00000005bb700000016cd80000005ab5000000168d00000005800, segment 70320128 1 3 0xab4c000000293f00000017c000000005800]),
  (135,[segment 11413907 8 2 0x9ac80000005880000000174e80000005cb9000000170e00000005bb700000016cd80000005ab5000000168d00000005880, segment 70320128 1 3 0xa94c000000293f00000017c000000005880])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb44_024 : Block grid 44 8 24 32 1080 :=
  intervalBlock 44 24 b44_024 (by decide +kernel)

def b44_032 : List (ℕ × List Piece) := [
  (135,[segment 11140113 8 2 0x98cc0000005900000000174e80000005cb9000000170e00000005bb700000016cd80000005ab5000000168d00000005900, segment 70320128 1 3 0xa74800000028c000000017e000000005900]),
  (133,[segment 10262926 4 2 0x94d00000005980000000172e00000005bb600000016ad00000005980, segment 11278181 1 2 0x284000000017e000000005980, segment 70320128 1 2 0x2841000000180000000005980]),
  (133,[segment 9936299 4 2 0x92d00000005980000000174e40000005c3700000016cd00000005980, segment 10963325 1 3 0xa34000000027c1000000180000000005980, segment 70320128 1 2 0x2842000000182000000005980]),
  (134,[segment 9585554 6 2 0x90d40000005a00000000178f00000005dbb000000174e80000005cb800000016ed40000005a00, segment 70320128 1 3 0xa13c0000002741000000180000000005a00]),
  (131,[segment 9213294 4 2 0x8ed40000005a00000000178f00000005cb800000016ed40000005a00, segment 70320128 1 2 0x26c2000000182000000005a00]),
  (131,[segment 8818411 3 4 0x63c700000018d1800000022b600000016a000000005d39000000170d80000005a80, segment 9930806 1 2 0x2642000000182000000005a80, segment 70320128 1 2 0x26c3000000184000000005a80]),
  (131,[segment 8400566 3 3 0x18d14000000223600000016a000000005dba000000172d80000005a80, segment 9557847 1 3 0x1993000000025c2000000182000000005a80, segment 70320128 1 2 0x2643000000184000000005a80]),
  (131,[segment 7466033 3 3 0x18b0c000000613700000016c000000005e3b000000174dc0000005b00, segment 9170209 1 3 0x1972800000064c2000000182000000005b00, segment 70320128 1 3 0x1992c0000006543000000184000000005b00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb44_032 : Block grid 44 8 32 40 1059 :=
  intervalBlock 44 32 b44_032 (by decide +kernel)

def b44_040 : List (ℕ × List Piece) := [
  (129,[segment 7491881 2 4 0x18b140000006243000000184dc0000005b00000000174dc0000005b00, segment 8769861 1 2 0x64c2000000182000000005b00, segment 70320128 1 2 0x6543000000184000000005b00]),
  (128,[segment 6997793 2 3 0x6243000000184dc0000005b00000000174dc0000005b00, segment 8352621 1 2 0x6442000000182000000005b00, segment 70320128 1 2 0x64c3000000184000000005b00]),
  (128,[segment 5860848 2 3 0x61c3000000184e00000005b80000000176e00000005b80, segment 7890689 1 2 0x63c1000000180000000005b80, segment 70320128 1 2 0x6443000000184000000005b80]),
  (127,[segment 5152878 2 2 0x182e00000005b80000000178e00000005b80, segment 7148623 1 3 0x18d1800000062c000000017e000000005b80, segment 7373132 1 2 0x63c2000000182000000005b80, segment 70320128 1 2 0x63c2000000182000000005b80]),
  (126,[segment 5085371 2 3 0x60c1000000180e00000005b80000000176e00000005b80, segment 6838214 1 2 0x62c000000017e000000005b80, segment 70320128 1 2 0x6342000000182000000005b80]),
  (124,[segment 4337260 2 2 0x17ee00000005b80000000176e00000005b80, segment 6290234 1 2 0x61c000000017e000000005b80, segment 70320128 1 2 0x62c1000000180000000005b80]),
  (123,[segment 3541637 2 2 0x17ce00000005b80000000176e00000005b80, segment 5367150 1 2 0x613f00000017c000000005b80, segment 5725954 1 2 0x61c1000000180000000005b80, segment 70320128 1 2 0x61c1000000180000000005b80]),
  (122,[segment 3473878 2 3 0x5f3e00000017ae00000005b80000000174e00000005b80, segment 5138385 1 2 0x60be00000017a000000005b80, segment 70320128 1 2 0x614000000017e000000005b80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb44_040 : Block grid 44 8 40 48 1007 :=
  intervalBlock 44 40 b44_040 (by decide +kernel)

def b44_048 : List (ℕ × List Piece) := [
  (119,[segment 2632610 2 2 0x178e00000005b80000000174e00000005b80, segment 4021973 1 2 0x5fbd000000178000000005b80, segment 4519491 1 1 0x17c000000005b80, segment 70320128 1 1 0x17c000000005b80]),
  (118,[segment 2557731 2 2 0x176e00000005b80000000172e00000005b80, segment 3857386 1 2 0x5f3d000000178000000005b80, segment 70320128 1 1 0x17a000000005b80]),
  (117,[segment 2464159 2 3 0x5dbb000000174dc0000005b00000000170dc0000005b00, segment 3641954 1 2 0x5ebc000000176000000005b00, segment 70320128 1 1 0x17a000000005b00]),
  (115,[segment 1573943 2 2 0x172dc0000005b00000000170dc0000005b00, segment 2970550 1 2 0x5e3c000000174000000005b00, segment 70320128 1 1 0x178000000005b00]),
  (113,[segment 1467194 1 2 0x5cb700000016c000000005b00, segment 2210248 1 1 0x172000000005b00, segment 70320128 1 1 0x174000000005b00]),
  (111,[segment 1339802 1 3 0x170e00000005bb600000016a000000005a80, segment 2040440 1 1 0x170000000005a80, segment 70320128 1 1 0x172000000005a80]),
  (111,[segment 1203124 2 2 0x16ed80000005a8000000016cd80000005a80, segment 70320128 1 1 0x170000000005a80]),
  (109,[segment 1056313 2 3 0x5b3600000016ad40000005a0000000016ad40000005a00, segment 70320128 1 1 0x16e000000005a00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb44_048 : Block grid 44 8 48 56 913 :=
  intervalBlock 44 48 b44_048 (by decide +kernel)

def b44_056 : List (ℕ × List Piece) := [
  (107,[segment 896199 2 3 0x5ab5000000168d00000005980000000168d00000005980, segment 70320128 1 1 0x16c000000005980]),
  (104,[segment 70320128 1 1 0x166000000005980]),
  (102,[segment 70320128 1 1 0x164000000005900]),
  (100,[segment 70320128 1 1 0x162000000005880]),
  (98,[segment 70320128 1 1 0x160000000005800]),
  (96,[segment 70320128 1 1 0x15e000000005780]),
  (94,[segment 70320128 1 1 0x15c000000005700]),
  (92,[segment 70320128 1 1 0x15a000000005680])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb44_056 : Block grid 44 8 56 64 793 :=
  intervalBlock 44 56 b44_056 (by decide +kernel)

def b44_064 : List (ℕ × List Piece) := [
  (90,[segment 70320128 1 1 0x158000000005600]),
  (88,[segment 70320128 1 1 0x156000000005580]),
  (86,[segment 70320128 1 1 0x154000000005500]),
  (84,[segment 70320128 1 1 0x152000000005480]),
  (80,[segment 70320128 1 1 0x14e000000005380]),
  (78,[segment 70320128 1 1 0x14c000000005300]),
  (76,[segment 70320128 1 1 0x14a000000005280]),
  (72,[segment 70320128 1 1 0x146000000005180])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb44_064 : Block grid 44 8 64 72 654 :=
  intervalBlock 44 64 b44_064 (by decide +kernel)

def b44_072 : List (ℕ × List Piece) := [
  (70,[segment 70320128 1 1 0x144000000005100]),
  (66,[segment 70320128 1 1 0x140000000005000]),
  (76,[segment 596157 3 3 0x80dc0000004f9f00000013c00048c5e9ebd012317a78ec0000004f00, segment 907713 1 2 0x20b500000013e000000004f00, segment 70320128 1 2 0x20b5000000140000000004f00]),
  (80,[segment 1171987 3 2 0x213400000013a0008f1099ebb023c42674e40000004e80, segment 70320128 1 3 0x8b1400000021b200000013c000000004e80]),
  (83,[segment 1867058 5 3 0x88c80000004e1c000000136000e3e991f3e038fa647aec0e3e991d39038fa6470e00000004d80, segment 70320128 1 3 0x8f14000000222f00000013a000000004d80]),
  (84,[segment 2551767 7 3 0x8abc0000004d1a000000132001377eb9f3e04ddfae7af41377eb9e3b04ddfae74e41377eb9c3804ddfae6edc0000004c80, segment 70320128 1 3 0x931c000000232c000000136000000004c80]),
  (83,[segment 3218670 6 3 0x232d000000130600000004b8006239dc7cf8188e771ebc06239dc76e8188e771cb806239dc6edc0000004b80, segment 70320128 1 3 0x952000000023aa000000132000000004b80]),
  (82,[segment 3658755 5 4 0x23ab00000012c580000004a95000000128001bea019f3e06fa8067aec1bea019d3806fa8066ed80000004a00, segment 4224041 1 3 0x9924000000242800000012e000000004a00, segment 5105415 1 3 0x9924000000242700000012e000000004a00, segment 70320128 1 3 0x9b24000000242700000012e000000004a00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb44_072 : Block grid 44 8 72 80 624 :=
  intervalBlock 44 72 b44_072 (by decide +kernel)

def b44_080 : List (ℕ × List Piece) := [
  (81,[segment 4628438 9 4 0x242900000012850000000499300000012400234feb1ebd08d3fac78f0234feb1dbb08d3fac74e4234feb1c3808d3fac6edc234feb1b3608d3fac6ad40000004900, segment 70320128 1 3 0x9b2800000024a5000000128000000004900]),
  (79,[segment 5124212 6 3 0x24a700000012244000000480009c60e87cf827183a1ebc09c60e876e827183a1cb809c60e86ed80000004800, segment 5608232 1 3 0x9d2c0000002523000000122000000004800, segment 70320128 1 3 0x9f2c0000002523000000122000000004800]),
  (77,[segment 5736679 7 3 0x9494000000470e00000011a002bc4739f3e0af11ce7af42bc4739e3b0af11ce74e42bc4739c370af11ce6cd40000004680, segment 70320128 1 3 0x9f2c000000252000000011c000000004680]),
  (73,[segment 6430997 8 3 0x25a30000001142800000044800c4422a7af431108a9e3b0c4422a74e431108a9c370c4422a6cd431108a9a340c4422a66cc0000004480, segment 70320128 1 3 0xa330000000259e000000114000000004480]),
  (66,[segment 6925391 9 2 0x25a10000001080034d6279f3e0d3589e7af034d6279dba0d3589e72e034d6279bb60d3589e6ad034d62799b30d3589e64c80000004200, segment 70320128 1 3 0xa534000000261b000000108000000004200]),
  (58,[segment 7470357 8 1 0x26200e3fa2a7cf838fe8a9ebd0e3fa2a78ec38fe8a9d390e3fa2a70dc38fe8a9b350e3fa2a68cc38fe8a9932, segment 70320128 0 2 0xa5340000002619]),
  (61,[segment 7908417 7 1 0x9a783c56209f3e0f158827af43c56209e3b0f1588274e03c56209bb60f158826ad03c562099b2, segment 8763130 0 2 0xa7380000002697, segment 70320128 0 2 0xa9380000002696]),
  (64,[segment 8311917 7 1 0x9a703f6a369f3e0fda8da7af43f6a369e3b0fda8da74e03f6a369bb50fda8da68cc3f6a369931, segment 9304710 0 2 0xa93c0000002715, segment 70320128 0 2 0xab3c0000002714])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb44_080 : Block grid 44 8 80 88 559 :=
  intervalBlock 44 80 b44_080 (by decide +kernel)

def b44_088 : List (ℕ × List Piece) := [
  (67,[segment 8726032 6 1 0x271b10a4c207cf44293081e3a10a4c2072dc4293081b3410a4c2066c842930818b0, segment 9834886 0 2 0xab3c0000002713, segment 70320128 0 2 0xab3c0000002712]),
  (69,[segment 9201742 6 1 0x2719118d09c7af04634271db9118d09c70d84634271ab3118d09c64c4463427182f, segment 10354688 0 2 0xab400000002791, segment 70320128 0 2 0xad400000002790]),
  (72,[segment 9666959 7 1 0x9e6049c0c79fbf127031e7af049c0c79db9127031e70d849c0c79ab3127031e64c449c0c7982f, segment 10874611 0 2 0xad40000000278f, segment 70320128 0 2 0xad40000000278e]),
  (75,[segment 10122216 8 1 0x2796134e7d07efc4d39f41f3e134e7d07af04d39f41db9134e7d070d84d39f41ab3134e7d064c44d39f4182f, segment 11382947 0 2 0xaf44000000280d, segment 70320128 0 2 0xaf44000000280c]),
  (77,[segment 10566593 7 1 0xa054509de09f3d142778278ec509de09d3814277826ed4509de09a32142778262c0509de097ae, segment 11878770 0 2 0xaf44000000280b, segment 70320128 0 2 0xb144000000280a]),
  (81,[segment 10852308 9 1 0xa05052cbea1fbf14b2fa87cf452cbea1e3a14b2fa872dc52cbea1b3414b2fa866c452cbea182f14b2fa85cb452cbea162c, segment 12353239 0 3 0x2cd80000000af440000002809, segment 70320128 0 2 0xb1440000002808]),
  (82,[segment 11393146 8 1 0x281215bb0f47efc56ec3d1f3d15bb0f478e856ec3d1cb715bb0f46cd056ec3d19b115bb0f460bc56ec3d172d, segment 12837322 0 2 0xb1480000002887, segment 70320128 0 2 0xb3480000002886]),
  (85,[segment 11657922 8 1 0x2891163c5847efc58f1611f3d163c58478e858f1611cb6163c5846acc58f1611930163c5845eb858f16116ac, segment 13279175 0 3 0x2d590000000b1480000002886, segment 70320128 0 2 0xb3480000002884])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb44_088 : Block grid 44 8 88 96 608 :=
  intervalBlock 44 88 b44_088 (by decide +kernel)

def b44_096 : List (ℕ × List Piece) := [
  (86,[segment 12172496 9 1 0xa2405cde681fbf17379a07cf85cde681ebc17379a076e45cde681c3617379a06acc5cde68193017379a05eb85cde6816ac, segment 13752242 0 2 0xb3480000002884, segment 70320128 0 2 0xb3480000002883]),
  (87,[segment 12313663 7 1 0xa23c5df21f9f3d177c87e78e85df21f9cb6177c87e6ac85df21f98af177c87e5cb45df21f962b, segment 14177186 0 2 0xb3480000002883, segment 70320128 0 2 0xb5480000002881]),
  (91,[segment 12688514 9 1 0xa23860ce41204018339047efc60ce411f3d183390478e460ce411c35183390468c460ce41182e18339045ab060ce4115aa, segment 14624685 0 3 0x2dda0000000b34c0000002901, segment 70320128 0 2 0xb54c0000002900]),
  (91,[segment 13360614 9 1 0xa43465eef31fbf197bbcc7cf465eef31e3b197bbcc74e065eef31bb5197bbcc68c865eef318af197bbcc5cb465eef3162b, segment 15044881 0 2 0xb54c0000002900, segment 70320128 0 2 0xb54c0000002900]),
  (92,[segment 13403279 7 1 0xa4306642479f3d199091e78e46642479c35199091e68c4664247982e199091e5ab066424795aa, segment 15428699 0 3 0x2ddb0000000b54c0000002900, segment 70320128 0 2 0xb74c0000002900]),
  (94,[segment 13742099 7 1 0xa42c68d8099f3c1a3602676e068d8099bb41a3602666c068d80997ad1a3602658ac68d8099529, segment 15852171 1 3 0xb9700000002d530000000a4000000004080, segment 70320128 1 2 0x2dd30000000a4000000004180]),
  (97,[segment 14123320 9 1 0xa4286bc09c1fbe1af02707aec6bc09c1d371af02706ccc6bc09c19301af02705eb46bc09c162b1af027054a46bc09c1428, segment 16265114 1 3 0xb96c0000002d530000000a4000000004180, segment 70320128 1 2 0x2dd30000000a4000000004200]),
  (98,[segment 14537481 10 1 0x29091bba6127efc6ee9849f3e1bba6127aec6ee9849d371bba6126ccc6ee98499301bba6125eb46ee984962b1bba61254a46ee9849428, segment 16647260 1 3 0xb96c0000002d530000000a4000000004200, segment 70320128 1 2 0x2dd30000000a4000000004280])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb44_096 : Block grid 44 8 96 104 736 :=
  intervalBlock 44 96 b44_096 (by decide +kernel)

def b44_104 : List (ℕ × List Piece) := [
  (99,[segment 14685276 8 1 0x29081c028b87ef8700a2e1ebb1c028b874dc700a2e1b331c028b864bc700a2e172c1c028b856a8700a2e14a8, segment 17003336 1 3 0xb96c0000002d530000000a4000000004280, segment 70320128 1 2 0x2dd40000000a6000000004380]),
  (100,[segment 15013251 8 1 0x29071ca2b067ef8728ac19ebb1ca2b0674dc728ac19b331ca2b0664bc728ac1972c1ca2b0656a8728ac194a8, segment 17369591 1 3 0xb9700000002dd40000000a6000000004300, segment 70320128 1 2 0x2dd40000000a6000000004400]),
  (101,[segment 15379321 9 1 0xa4187555bc9fbf1d556f27cf47555bc9e3a1d556f272d87555bc9ab21d556f262bc7555bc972c1d556f256a87555bc94a8, segment 17725112 1 2 0x2dd40000000a6000000004400, segment 70320128 1 2 0x2e540000000a6000000004480]),
  (102,[segment 15507878 8 1 0x29051d9434c7ef87650d31ebb1d9434c74dc7650d31b331d9434c64bc7650d3172c1d9434c56a87650d314a8, segment 18062813 1 2 0x2dd40000000a6000000004480, segment 70320128 1 2 0x2e540000000a6000000004580]),
  (103,[segment 15735262 8 1 0x29051e033bc7ef8780cef1eba1e033bc72d8780cef1ab21e033bc62b8780cef16ab1e033bc54a4780cef1427, segment 18388962 1 2 0x2dd40000000a6000000004500, segment 70320128 1 2 0x2e540000000a6000000004600]),
  (105,[segment 15984294 9 1 0xa41079f35320401e7cd4c7ef879f3531eba1e7cd4c72d879f3531ab21e7cd4c62b879f35316ab1e7cd4c54a479f3531427, segment 18704495 1 3 0xb96c0000002d540000000a6000000004580, segment 70320128 1 2 0x2e540000000a6000000004680]),
  (105,[segment 16223638 8 1 0x29031ef1b2c7ef87bc6cb1eba1ef1b2c72d87bc6cb1ab21ef1b2c62b87bc6cb16ab1ef1b2c54a47bc6cb1427, segment 19008639 1 3 0xb9700000002d530000000a4000000004600, segment 70320128 1 2 0x2dd40000000a6000000004700]),
  (105,[segment 16573098 9 1 0xa40c7e71551fbf1f9c5547cf47e71551e3a1f9c55472d87e71551ab21f9c55462b87e715516ab1f9c55454a47e71551427, segment 19301408 1 2 0x2d530000000a4000000004680, segment 70320128 1 2 0x2dd40000000a6000000004780])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb44_104 : Block grid 44 8 104 112 820 :=
  intervalBlock 44 104 b44_104 (by decide +kernel)

def b44_112 : List (ℕ × List Piece) := [
  (106,[segment 17029724 10 1 0x2902207b4b87efc81ed2e1f3d207b4b878e881ed2e1cb6207b4b86ac881ed2e18af207b4b85cb000000055aa000000152a000000053a7, segment 19583570 1 2 0x2d530000000a4000000004700, segment 70320128 1 2 0x2dd30000000a4000000004800]),
  (107,[segment 17208222 10 1 0x288220d273c7cf48349cf1e3a20d273c72d88349cf1ab220d273c62bc8349cf172c000000156a800000054a800000014e9800000052a4, segment 19870377 1 2 0x2d530000000a4000000004780, segment 70320128 1 2 0x2dd30000000a4000000004880]),
  (108,[segment 17594162 11 1 0xa204863b991f3e218ee6478ec863b991d37218ee646ccc863b991930218ee645eb4000000562b000000154a4000000542700000014c940000005223, segment 20136896 1 2 0x2d530000000a4000000004800, segment 70320128 1 2 0x2dd30000000a4000000004900]),
  (109,[segment 17739154 10 1 0x288121d5b247af08756c91db921d5b2470d48756c91a3121d5b2460b800000056ab000000154a000000053a600000014a9000000051a2, segment 20392832 1 2 0x2d530000000a4000000004880, segment 70320128 1 2 0x2dd30000000a4000000004980]),
  (111,[segment 17826336 10 1 0x288122004407af08801101db822004406ed088011019b000000015eb4000000562a0000001529c00000053240000001468800000050a0, segment 20677212 2 3 0x2d5a0000000b348000000288000000015cb80000004900, segment 70320128 1 2 0x2d530000000a4000000004a00]),
  (112,[segment 17551162 9 1 0xa00485e79d1ebb2179e7474dc85e79d1b332179e7464bc000000572b0000001549c0000005323000000144800000004f9e, segment 21114756 3 3 0xb5680000002cd20000000a200000000572e00000015ab40000004900, segment 21203298 1 2 0x2d530000000a4000000004a80, segment 70320128 1 2 0x2d530000000a4000000004b00]),
  (112,[segment 19395409 12 1 0x280024fe6a274e893f9a89bb624fe6a26ad000000059b2000000162c000000057ae00000015aac000000552800000014e9800000052a4000000146880000004380, segment 21632322 1 2 0x2cd20000000a2000000004a80, segment 70320128 1 2 0x2d520000000a2000000004b80]),
  (113,[segment 19842042 11 1 0x9e009761fd1cb925d87f470e00000005a33000000164c4000000582f00000015cb000000055a90000001509800000052a4000000146880000004580, segment 22077129 1 2 0x2cd20000000a2000000004b00, segment 70320128 1 2 0x2cd20000000a2000000004c00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb44_112 : Block grid 44 8 112 120 878 :=
  intervalBlock 44 112 b44_112 (by decide +kernel)

def b44_120 : List (ℕ × List Piece) := [
  (113,[segment 20533647 10 1 0x278000000016cd800000059b2000000162c000000057ae00000015ab000000055a90000001509c00000053250000001488c0000004700, segment 22508713 1 2 0x2c510000000a0000000004b80, segment 70320128 1 2 0x2cd20000000a2000000004c80]),
  (114,[segment 20912529 9 1 0x9c000000005b36000000166c800000058b000000015eb4000000562a0000001529c00000053250000001488c0000004800, segment 22926367 1 2 0x2c510000000a0000000004c00, segment 70320128 1 2 0x2cd10000000a0000000004d00]),
  (115,[segment 21620159 11 1 0x9c000000005ab5000000168d000000059b3000000162c000000057ae00000015ab000000055aa000000152a000000053a600000014a900000004900, segment 23331759 1 2 0x2c510000000a0000000004c80, segment 70320128 1 2 0x2c510000000a0000000004d80]),
  (115,[segment 21979867 9 1 0x9a000000005ab5000000168d000000058b000000015eb800000056ab000000154a000000053a600000014a900000004a00, segment 23724766 1 2 0x2bd000000009e000000004d00, segment 70320128 1 2 0x2c5000000009e000000004e00]),
  (116,[segment 22657880 10 1 0x2680000000168d000000059b3000000164c8000000582f00000015cb4000000562b000000154a4000000542700000014c940000004b00, segment 24105039 1 2 0x2bd000000009e000000004d80, segment 70320128 1 2 0x2bd000000009e000000004e80]),
  (116,[segment 23103205 9 1 0x98000000005a34000000166cc00000058b000000015eb800000056ac000000156a800000054a800000014e980000004c00, segment 24475652 1 2 0x2b4f00000009c000000004e00, segment 70320128 1 2 0x2bd000000009e000000004f00]),
  (117,[segment 23369926 10 1 0x2580000000168d000000059b3000000164c8000000582f00000015cb4000000562b000000154a4000000542700000014c940000004c80, segment 24834883 1 2 0x2b4f00000009c000000004e80, segment 70320128 1 2 0x2b4f00000009c000000004f00]),
  (117,[segment 23979165 9 1 0x960000000059b3000000164c800000058b100000015eb800000056ac000000156a800000054a800000014e980000004d80, segment 25191346 1 2 0x2ace00000009a000000004f00, segment 70320128 1 2 0x2b4f00000009c000000004f80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb44_120 : Block grid 44 8 120 128 923 :=
  intervalBlock 44 120 b44_120 (by decide +kernel)

def b44_128 : List (ℕ × List Piece) := [
  (117,[segment 24215122 9 1 0x94000000005932000000162c4000000583000000015eb800000056ac000000156a800000054a800000014e980000004e00, segment 25428455 1 2 0x2a4e00000009a000000004f80, segment 70320128 1 2 0x2ace00000009a000000005000]),
  (117,[segment 24383569 9 1 0x92000000005932000000162c4000000583000000015eb800000056ac000000156a800000054a800000014e980000004e80, segment 25588546 1 2 0x2a4d000000098000000004f80, segment 70320128 1 2 0x2a4d000000098000000005000]),
  (116,[segment 24554862 7 1 0x9200000000593200000015eb800000056ac000000156a800000054a800000014e980000004f00, segment 25723005 1 2 0x29cd000000098000000004f80, segment 70320128 1 2 0x29cd000000098000000005000]),
  (116,[segment 25003635 8 1 0x2400000000160c000000057af00000015cb800000056ac000000156a800000054a800000014e9c0000005000, segment 25873906 1 2 0x294c000000096000000005000, segment 70320128 1 2 0x294c000000096000000005000]),
  (116,[segment 25263578 10 1 0x2380000000160c000000057af00000015cb800000056ad000000158b000000055ab000000154a4000000542800000014e9c0000005080, segment 70320128 1 2 0x28cb000000094000000005080]),
  (115,[segment 25260159 9 1 0x8c00000000583000000015ebc000000572e00000015ab4000000562c000000156a800000054a800000014e9c0000005080, segment 26137938 1 2 0x284a000000092000000005080, segment 70320128 1 2 0x684b000000094000000005080]),
  (115,[segment 25583843 10 2 0x18d18000000228000000015ebc000000572e00000015ab4000000562c000000156ac000000552a000000152a4000000542800000014e9c0000005100, segment 70320128 1 2 0x27ca000000092000000005100]),
  (115,[segment 25572768 9 2 0x62c50000000880000000057af00000015cb800000056ad000000158b000000055ab000000154a4000000542800000014e9c0000005180, segment 70320128 1 2 0x2749000000090000000005180])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb44_128 : Block grid 44 8 128 136 927 :=
  intervalBlock 44 128 b44_128 (by decide +kernel)

def b44_136 : List (ℕ × List Piece) := [
  (115,[segment 25529624 8 2 0x18910000000218000000015ebc000000572e00000015ab4000000562c000000156a800000054a800000014e9c0000005200, segment 70320128 1 2 0x26c800000008e000000005200]),
  (114,[segment 25549271 8 2 0x1870c000000210000000015cb800000056ad000000158b000000055ab000000154a4000000542700000014c980000005200, segment 70320128 1 2 0x264700000008c000000005200]),
  (114,[segment 25339622 7 2 0x61420000000820000000057af00000015cb800000056ad000000156a800000054a800000014e980000005280, segment 26524409 1 2 0x25c600000008a000000005280, segment 70320128 1 2 0x65c700000008c000000005280]),
  (113,[segment 24654723 5 2 0x60c100000008000000000583000000015ab000000055aa0000001529c0000005300, segment 26566198 1 2 0x64c5000000088000000005300, segment 70320128 1 2 0x654600000008a000000005300]),
  (112,[segment 24972683 6 2 0x181000000001f8000000015ebc000000572e000000158ac00000055290000001509c0000005300, segment 70320128 1 2 0x6444000000086000000005300]),
  (111,[segment 24703938 5 2 0x5fbf00000007c0000000057af00000015ab000000055aa0000001529c0000005300, segment 70320128 1 2 0x63c3000000084000000005300]),
  (110,[segment 23635628 4 2 0x17cf80000001e80000000160c000000056ac000000156a00000005380, segment 26588529 1 2 0x62c2000000082000000005380, segment 70320128 1 2 0x6343000000084000000005380]),
  (109,[segment 23125730 4 2 0x17af40000001e00000000160c000000056ac000000156a00000005380, segment 26562923 1 2 0x6241000000080000000005380, segment 70320128 1 2 0x62c2000000082000000005380])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb44_136 : Block grid 44 8 136 144 898 :=
  intervalBlock 44 136 b44_136 (by decide +kernel)

def b44_144 : List (ℕ × List Piece) := [
  (108,[segment 23424412 5 2 0x5e3c0000000760000000057af00000015cb8000000562b000000154a00000005380, segment 26536461 1 2 0x61c000000007e000000005380, segment 70320128 1 2 0x6241000000080000000005380]),
  (106,[segment 22781670 3 2 0x5dbb0000000740000000056ac000000156a00000005380, segment 26485611 1 2 0x60be00000007a000000005380, segment 70320128 1 2 0x613f00000007c000000005380]),
  (105,[segment 23036528 4 2 0x174e40000001c0000000015cb8000000562b000000154a00000005380, segment 70320128 1 2 0x603d000000078000000005380]),
  (103,[segment 22211460 3 3 0x172e40000005c3800000006e00000000562b000000154a00000005380, segment 26276427 1 2 0x5f3c000000076000000005380, segment 70320128 1 2 0x5fbd000000078000000005380]),
  (102,[segment 21187375 3 2 0x5c3800000006c0000000056ac000000156a00000005380, segment 25697950 1 2 0x5eba000000072000000005380, segment 26088198 1 2 0x5f3b000000174000000005380, segment 70320128 1 2 0x5f3c000000076000000005380]),
  (99,[segment 21317576 3 1 0x6a00000000562b0000001549c0000005300, segment 26092124 1 2 0x5db9000000070000000005300, segment 70320128 1 2 0x5e3a000000172000000005300]),
  (98,[segment 21409382 3 2 0x5ab40000000660000000055aa0000001529c0000005300, segment 25865339 1 2 0x5d3800000006e000000005300, segment 70320128 1 2 0x5db9000000170000000005300]),
  (95,[segment 19924731 3 1 0x640000000055aa0000001529c0000005300, segment 25481467 1 2 0x5c3600000016a000000005300, segment 70320128 1 1 0x16e000000005300])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb44_144 : Block grid 44 8 144 152 816 :=
  intervalBlock 44 144 b44_144 (by decide +kernel)

def b44_152 : List (ℕ × List Piece) := [
  (93,[segment 19813393 3 2 0x5931000000060000000005529000000150980000005280, segment 25508634 1 2 0x5b34000000166000000005280, segment 70320128 1 1 0x16c000000005280]),
  (91,[segment 19593179 2 3 0x58b1000000160c00000001780000000150980000005280, segment 24888269 1 2 0x5ab3000000164000000005280, segment 70320128 1 1 0x168000000005280]),
  (89,[segment 19255030 3 2 0x57ae00000005a0000000054a900000014e940000005200, segment 24862072 1 2 0x59b2000000162000000005200, segment 70320128 1 1 0x166000000005200]),
  (86,[segment 18768487 2 3 0x572e00000015ab4000000160000000014c900000005180, segment 23793685 1 2 0x58b000000015e000000005180, segment 24794094 1 1 0x162000000005180, segment 70320128 1 1 0x162000000005180]),
  (83,[segment 18080112 2 2 0x158ac000000150000000014a8c0000005100, segment 24675853 1 2 0x57ae00000015a000000005100, segment 70320128 1 1 0x15e000000005100]),
  (80,[segment 17115237 2 2 0x154a40000001400000000148880000005080, segment 23305130 1 2 0x56ac000000156000000005080, segment 24500923 1 1 0x15a000000005080, segment 70320128 1 1 0x15c000000005080]),
  (76,[segment 18538439 2 2 0x152a40000001380000000144840000005000, segment 24251689 1 1 0x154000000005000, segment 70320128 1 1 0x158000000005000]),
  (74,[segment 19833066 2 3 0x53a700000014c980000001280000000142800000004f80, segment 70320128 1 1 0x152000000004f80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb44_152 : Block grid 44 8 152 160 672 :=
  intervalBlock 44 152 b44_152 (by decide +kernel)

def b44_160 : List (ℕ × List Piece) := [
  (71,[segment 18204960 2 2 0x14a9000000011800000001407c0000004f00, segment 23154982 1 2 0x53a700000014c000000004f00, segment 70320128 1 1 0x14e000000004f00]),
  (68,[segment 15698223 2 3 0x51a300000014488000000108000000013e780000004e80, segment 21941530 1 2 0x52a4000000146000000004e80, segment 70320128 1 1 0x14a000000004e80]),
  (63,[segment 19799390 2 3 0x50a1000000140800000000f8000000013a740000004d80, segment 70320128 1 1 0x144000000004d80]),
  (58,[segment 15988947 2 1 0xe80000000136680000004c80, segment 23080810 1 1 0x13e000000004c80, segment 70320128 1 1 0x140000000004c80]),
  (54,[segment 19580623 2 3 0x4e1c0000001366c0000000d00000000132640000004b80, segment 23057734 1 1 0x13a000000004b80, segment 70320128 1 1 0x13c000000004b80]),
  (49,[segment 17767184 2 2 0x132640000000c0000000012e5c0000004a80, segment 22201842 1 1 0x134000000004a80, segment 70320128 1 1 0x134000000004a80]),
  (44,[segment 19220777 2 2 0x12c580000000a80000000128500000004980, segment 70320128 1 1 0x12e000000004980]),
  (37,[segment 17938529 2 1 0x900000000122440000004800, segment 70320128 1 1 0x126000000004800])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb44_160 : Block grid 44 8 160 168 444 :=
  intervalBlock 44 160 b44_160 (by decide +kernel)

def b44_168 : List (ℕ × List Piece) := [
  (28,[segment 17178443 1 1 0x1c000000004600, segment 70320128 1 1 0x11c000000004600]),
  (17,[segment 70320128 1 1 0x10000000004380]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb44_168 : Block grid 44 8 168 176 45 :=
  intervalBlock 44 168 b44_168 (by decide +kernel)

def b44_176 : List (ℕ × List Piece) := [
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
theorem cb44_176 : Block grid 44 8 176 184 0 :=
  intervalBlock 44 176 b44_176 (by decide +kernel)

def b44_184 : List (ℕ × List Piece) := [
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
theorem cb44_184 : Block grid 44 8 184 192 0 :=
  intervalBlock 44 184 b44_184 (by decide +kernel)

def b44_192 : List (ℕ × List Piece) := [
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
theorem cb44_192 : Block grid 44 8 192 200 0 :=
  intervalBlock 44 192 b44_192 (by decide +kernel)

def b44_200 : List (ℕ × List Piece) := [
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
theorem cb44_200 : Block grid 44 8 200 208 0 :=
  intervalBlock 44 200 b44_200 (by decide +kernel)

def b44_208 : List (ℕ × List Piece) := [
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
theorem cb44_208 : Block grid 44 8 208 216 0 :=
  intervalBlock 44 208 b44_208 (by decide +kernel)

def b44_216 : List (ℕ × List Piece) := [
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
theorem cb44_216 : Block grid 44 8 216 224 0 :=
  intervalBlock 44 216 b44_216 (by decide +kernel)

def b44_224 : List (ℕ × List Piece) := [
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
theorem cb44_224 : Block grid 44 8 224 232 0 :=
  intervalBlock 44 224 b44_224 (by decide +kernel)

def b44_232 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (8,[segment 246492 1 1 0x222c01e16e078f, segment 270302 0 1 0x88a, segment 70320128 0 1 0x88a]),
  (12,[segment 584649 1 1 0x24240475e4870d, segment 703022 0 1 0x907, segment 70320128 0 1 0x987]),
  (15,[segment 1012149 1 1 0x261c07b8da878e, segment 1109620 0 1 0x985, segment 70320128 0 1 0x985]),
  (18,[segment 1302193 3 1 0x261809ef58878f027bd621c3409ef58860c, segment 70320128 0 1 0xa03]),
  (19,[segment 1545964 2 1 0x98502f2dd81e380bcb76068c, segment 1827967 0 1 0xa02, segment 70320128 0 1 0xa01])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb44_232 : Block grid 44 8 232 240 72 :=
  intervalBlock 44 232 b44_232 (by decide +kernel)

def b44_240 : List (ℕ × List Piece) := [
  (21,[segment 1921141 3 1 0x260c0ea83a878f03aa0ea1c34000000460c, segment 2139391 0 1 0xa00, segment 70320128 0 1 0xa00]),
  (21,[segment 2298661 4 1 0x983046264a1c38000000468d00000011830000000458b, segment 70320128 0 1 0xa00]),
  (20,[segment 2618305 2 1 0x98204fe7821c38000000468d, segment 2938755 0 1 0x980, segment 70320128 0 1 0xa00]),
  (20,[segment 3055659 1 1 0x2604000000468d, segment 3377627 0 1 0x980, segment 70320128 0 1 0x980]),
  (23,[segment 3329100 5 1 0x2404000000468d00000011830000000458b000000114280000004489, segment 70320128 1 1 0x26000000004100]),
  (22,[segment 3418655 3 1 0x2204000000468d000000116280000004488, segment 4183544 1 1 0x24000000004100, segment 70320128 1 1 0x24000000004180]),
  (23,[segment 4404631 2 1 0x800000000114280000004200, segment 4535806 1 1 0x22000000004200, segment 70320128 1 1 0x22000000004200]),
  (23,[segment 4750431 2 1 0x780000000114280000004280, segment 70320128 1 1 0x20000000004280])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb44_240 : Block grid 44 8 240 248 173 :=
  intervalBlock 44 240 b44_240 (by decide +kernel)

def b44_248 : List (ℕ × List Piece) := [
  (23,[segment 5002211 2 1 0x700000000112240000004300, segment 70320128 1 1 0x1e000000004300]),
  (24,[segment 5114138 3 2 0x468d000000018000000004489000000110200000004380, segment 70320128 1 2 0x478e00000011a000000004380]),
  (21,[segment 4920054 1 2 0x460c000000016000000004380, segment 5213687 1 1 0x118000000004380, segment 70320128 1 1 0x118000000004380]),
  (20,[segment 4912727 1 3 0x1162c000000450a000000012000000004380, segment 70320128 1 1 0x116000000004380]),
  (17,[segment 4585211 1 3 0x11224000000440700000010c000000004300, segment 70320128 1 1 0x112000000004300]),
  (14,[segment 3654173 1 2 0x438600000010a000000004280, segment 70320128 1 1 0x10e000000004280]),
  (11,[segment 70320128 1 2 0x4285000000108000000004200]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb44_248 : Block grid 44 8 248 256 130 :=
  intervalBlock 44 248 b44_248 (by decide +kernel)

def b44_256 : List (ℕ × List Piece) := [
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
theorem cb44_256 : Block grid 44 8 256 264 0 :=
  intervalBlock 44 256 b44_256 (by decide +kernel)

def b44_264 : List (ℕ × List Piece) := [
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
theorem cb44_264 : Block grid 44 8 264 272 0 :=
  intervalBlock 44 264 b44_264 (by decide +kernel)

def b44_272 : List (ℕ × List Piece) := [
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
theorem cb44_272 : Block grid 44 8 272 280 0 :=
  intervalBlock 44 272 b44_272 (by decide +kernel)

def b44_280 : List (ℕ × List Piece) := [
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
theorem cb44_280 : Block grid 44 8 280 288 0 :=
  intervalBlock 44 280 b44_280 (by decide +kernel)

def b44_288 : List (ℕ × List Piece) := [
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
theorem cb44_288 : Block grid 44 8 288 296 0 :=
  intervalBlock 44 288 b44_288 (by decide +kernel)

def b44_296 : List (ℕ × List Piece) := [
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
theorem cb44_296 : Block grid 44 8 296 304 0 :=
  intervalBlock 44 296 b44_296 (by decide +kernel)

def b44_304 : List (ℕ × List Piece) := [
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
theorem cb44_304 : Block grid 44 8 304 312 0 :=
  intervalBlock 44 304 b44_304 (by decide +kernel)

def b44_312 : List (ℕ × List Piece) := [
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
theorem cb44_312 : Block grid 44 8 312 320 0 :=
  intervalBlock 44 312 b44_312 (by decide +kernel)

def b44_320 : List (ℕ × List Piece) := [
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
theorem cb44_320 : Block grid 44 8 320 328 0 :=
  intervalBlock 44 320 b44_320 (by decide +kernel)

def b44_328 : List (ℕ × List Piece) := [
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
theorem cb44_328 : Block grid 44 8 328 336 0 :=
  intervalBlock 44 328 b44_328 (by decide +kernel)

def b44_336 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (15,[segment 70320128 1 2 0x438700000010c000000004300]),
  (23,[segment 7094774 1 2 0x458b000000114000000004500, segment 70320128 1 1 0x116000000004500])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb44_336 : Block grid 44 8 336 344 38 :=
  intervalBlock 44 336 b44_336 (by decide +kernel)

def b44_344 : List (ℕ × List Piece) := [
  (29,[segment 13575791 1 2 0x478e00000001a000000004600, segment 70320128 1 1 0x11e000000004600]),
  (35,[segment 15301703 2 3 0x491200000012240000000078000000011e3c0000004700, segment 70320128 1 1 0x126000000004700]),
  (39,[segment 13038297 2 2 0x1284c0000000900000000124480000004800, segment 70320128 1 1 0x12a000000004800]),
  (43,[segment 15311567 1 3 0x12e5c0000004b15000000028000000004900, segment 70320128 1 1 0x12e000000004900]),
  (46,[segment 14461933 1 3 0x132640000004c1700000002c000000004980, segment 70320128 1 1 0x132000000004980]),
  (50,[segment 13282893 2 2 0x134640000000c0000000012c540000004a00, segment 70320128 1 2 0x4e9d000000136000000004a00]),
  (53,[segment 14035656 2 2 0x1386c0000000d0000000012e580000004a80, segment 70320128 1 2 0x4f9f00000013a000000004a80]),
  (56,[segment 15951589 4 3 0x4f1e00000013a740000000e00000000130600000004b9700000012c580000004a80, segment 70320128 1 2 0x50a000000013e000000004a80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb44_344 : Block grid 44 8 344 352 351 :=
  intervalBlock 44 344 b44_344 (by decide +kernel)

def b44_352 : List (ℕ × List Piece) := [
  (56,[segment 14554767 2 1 0xf000000001305c0000004b00, segment 17770282 1 1 0x140000000004b00, segment 70320128 1 1 0x142000000004b00]),
  (58,[segment 15826641 2 2 0x142840000000f800000001305c0000004b00, segment 18033913 1 1 0x144000000004b00, segment 70320128 1 1 0x144000000004b00]),
  (62,[segment 16596097 4 2 0x144880000001080000000134680000004c990000001305c0000004b00, segment 70320128 1 2 0x5324000000146000000004b00]),
  (63,[segment 16287590 4 2 0x1468c00000011000000001366c0000004d1a0000001305c0000004b00, segment 70320128 1 2 0x53a600000004a000000004b00]),
  (65,[segment 17256661 5 2 0x52a5000000048000000004d1a000000132640000004c1800000012e5c0000004b00, segment 70320128 1 2 0x54a700000004c000000004b00]),
  (66,[segment 16887371 5 2 0x532600000004a000000004d9b000000134680000004c99000000130600000004b00, segment 70320128 1 2 0x5529000000050000000004b00]),
  (68,[segment 16953092 6 2 0x14e9c00000013000000001366c0000004d1a000000132640000004c1800000012e5c0000004b00, segment 70320128 1 2 0x562a000000052000000004b00]),
  (69,[segment 16540264 6 2 0x150a00000001380000000138700000004d9b000000134680000004c99000000130600000004b00, segment 17283839 1 2 0x56ab000000054000000004b00, segment 70320128 1 2 0x56ab000000054000000004b00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb44_352 : Block grid 44 8 352 360 507 :=
  intervalBlock 44 352 b44_352 (by decide +kernel)

def b44_360 : List (ℕ × List Piece) := [
  (69,[segment 16575150 6 1 0x14800000001366c0000004d1a000000132640000004c1800000012e5c0000004a80, segment 70320128 1 2 0x572c000000056000000004a80]),
  (70,[segment 16397816 7 1 0x54000000004e1c0000001366c0000004d1a000000132640000004c1800000012e5c0000004a00, segment 70320128 1 2 0x182d000000058000000004a00]),
  (70,[segment 16230453 7 1 0x56000000004e1c0000001366c0000004d1a000000132640000004c1800000012e5c0000004980, segment 70320128 1 2 0x18ae00000005a000000004980]),
  (71,[segment 15891111 7 1 0x58000000004e1c0000001366c0000004d1a000000132640000004c1800000012e5c0000004980, segment 70320128 1 2 0x192f00000005c000000004980]),
  (70,[segment 15583521 7 1 0x5a000000004e9d000000138700000004d9b000000134680000004c99000000130600000004880, segment 70320128 1 2 0x19b000000005e000000004880]),
  (70,[segment 15337067 7 1 0x5c000000004e9d000000138700000004d9b000000134680000004c99000000130600000004800, segment 70320128 1 2 0x1a31000000060000000004800]),
  (70,[segment 14616737 9 1 0x5c000000004f9f00000013c780000004e9d000000138700000004d9b000000134680000004c99000000130600000004700, segment 70320128 1 2 0x1ab2000000062000000004780]),
  (70,[segment 14089762 10 1 0x1780000000140800000004f9f00000013c780000004e9d000000138700000004d9b000000134680000004c99000000130600000004600, segment 14862710 1 2 0x1ab2000000062000000004780, segment 70320128 1 2 0x1b32000000062000000004780])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb44_360 : Block grid 44 8 360 368 560 :=
  intervalBlock 44 360 b44_360 (by decide +kernel)

def b44_368 : List (ℕ × List Piece) := [
  (70,[segment 13405029 7 1 0x600000000050a1000000140800000004f1d0000001386c0000004d190000001305c0000004500, segment 14437090 1 2 0x1b33000000064000000004700, segment 70320128 1 2 0x1bb3000000064000000004780]),
  (70,[segment 12641897 8 1 0x18800000001448800000050a100000013e780000004e9c000000136680000004c9800000012e580000004380, segment 14096691 1 2 0x1bb3000000064000000004680, segment 70320128 1 2 0x1bb4000000066000000004780]),
  (71,[segment 10216515 6 1 0x1881137c8864a8c000000512000000013e6c0000004d1600000012a480000004890, segment 13613767 4 2 0x6ecc000000190000000013c780000004e9d000000138700000004580, segment 13717427 1 2 0x1c34000000066000000004700, segment 70320128 1 2 0x1c34000000066000000004700]),
  (68,[segment 10363757 5 1 0x64044f11b692a3000000144800000004f9c000000136600000004b94, segment 13231485 1 2 0x1bb4000000066000000004580, segment 70320128 1 1 0x68000000004700]),
  (72,[segment 10119649 7 1 0x64044d34f093a5134d3c24888000000509f00000013c6c0000004d1700000012c500000004992, segment 12740864 5 2 0x1c35000000068000000004f9f00000013c780000004e9d000000138700000004500, segment 12875029 1 2 0x1cb5000000068000000004680, segment 70320128 1 2 0x1cb5000000068000000004680]),
  (72,[segment 10083469 7 1 0x66044cee4693a6133b91a4a8c000000512000000013e700000004d9800000012e540000004a13, segment 12366918 4 2 0x72d40000001a0000000013c780000004e9d000000138700000004500, segment 12447090 1 2 0x1d3600000006a000000004600, segment 70320128 1 2 0x1d3600000006a000000004600]),
  (70,[segment 9728049 7 1 0x66084a381893a6128e0624a8c000000512000000013e740000004e19000000130580000004a94, segment 11936688 3 2 0x1cb5000000068000000004f9f00000013c780000004480, segment 70320128 1 2 0x1d3600000006a000000004600]),
  (70,[segment 9582490 7 1 0x6808491bcd13a61246f344a8c000000512000000013e740000004e1a0000001325c0000004b15, segment 11515748 2 3 0x1d3a000000072d80000001a8000000013c780000004480, segment 70320128 1 2 0x1d3600000006a000000004580])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb44_368 : Block grid 44 8 368 376 563 :=
  intervalBlock 44 368 b44_368 (by decide +kernel)

def b44_376 : List (ℕ × List Piece) := [
  (68,[segment 9361924 7 1 0x680c476d02142811db4084c90476d0211a1000000140780000004e9b000000134600000004b96, segment 11080129 1 2 0x1d3600000006a000000004400, segment 70320128 1 2 0x1db600000006a000000004500]),
  (67,[segment 9177449 7 1 0x680c4604b493a611812d24a8c4604b4912000000013e780000004e9b000000134640000004c17, segment 10634918 1 2 0x1d3600000006a000000004380, segment 70320128 1 2 0x1db600000006a000000004480]),
  (67,[segment 8558989 6 1 0x1a04105331a5094414cc69221000000140780000004e9b000000134640000004c17, segment 10151000 1 3 0x76ec0000001d3600000006a000000004300, segment 70320128 1 2 0x1db700000006c000000004400]),
  (66,[segment 8311103 6 1 0x1a850fda27e50943f689f92210fda27e40780000004e9c000000136680000004c98, segment 9684646 1 3 0x76ec0000001d3600000006a000000004280, segment 70320128 1 2 0x1db700000006c000000004380]),
  (65,[segment 7910447 6 1 0x1a860f1685e50943c5a1792210f1685e40780000004e9c000000136680000004c98, segment 9241986 1 2 0x1db600000006a000000004200, segment 70320128 1 2 0x1db700000006c000000004300]),
  (64,[segment 7649743 6 1 0x1a860e9739e52a43a5ce794250e9739e48843a5ce7901e00000013a700000004d9a, segment 8823987 1 2 0x1db600000006a000000004180, segment 70320128 1 2 0x1db700000006c000000004280]),
  (63,[segment 7362054 6 1 0x1a870e0ac0c52a0382b0313a40e0ac0c4680382b030f9d0e0ac0c386c0000004d1a, segment 8442915 1 2 0x1db600000006a000000004100, segment 70320128 1 2 0x1e3700000006c000000004180]),
  (60,[segment 6824801 4 1 0x1a880d046c250903411b091a00d046c23e740000004e1b, segment 8016413 0 2 0x76d80000001a80, segment 70320128 0 2 0x76dc0000001b00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb44_376 : Block grid 44 8 376 384 520 :=
  intervalBlock 44 376 b44_376 (by decide +kernel)

def b44_384 : List (ℕ × List Piece) := [
  (60,[segment 6395761 4 1 0x1a890c32ee2529430cbb892200c32ee23e7430cbb88e1b, segment 7560438 0 3 0x1dbb000000074d80000001a80, segment 70320128 0 2 0x76d80000001a80]),
  (60,[segment 6019623 5 1 0x6a282ded1395290b7b44e50902ded1391a00b7b44e3e742ded138e1b, segment 7098899 1 3 0x76ec0000001d3600000006a0436290991a3, segment 70320128 0 2 0x76d80000001a80]),
  (57,[segment 5631302 4 1 0x1a0b0abda8c54982af6a312a10abda8c40782af6a30e9c, segment 6630326 0 2 0x74d80000001a82, segment 70320128 0 2 0x76d80000001a81]),
  (56,[segment 5229697 4 1 0x1a0c09f9902549827e64092a109f9902407827e6408e9c, segment 6148158 1 2 0x1d3600000006a102ee81f11a3, segment 70320128 0 2 0x74d80000001a83]),
  (53,[segment 4817035 4 1 0x1a0e093011654a024c04593a30930116447c24c0458f1d, segment 5670946 0 2 0x72d80000001a85, segment 70320128 0 2 0x74d80000001a84]),
  (52,[segment 4393681 4 1 0x1a0f08615a2549c218568932208615a2427c2185688f1d, segment 5172450 1 2 0x1cb600000006a1c2776711224, segment 70320128 0 2 0x72d80000001a86]),
  (49,[segment 3969590 4 1 0x1990079246c529c1e491b1322079246c427c1e491b0f1d, segment 4683926 1 2 0x1c350000000682423bc4b1224, segment 70320128 0 2 0x72d40000001a08]),
  (47,[segment 3613679 4 1 0x199106e47de52a01b91f793a306e47de44801b91f78f9e, segment 4190046 0 3 0x1c3800000006ed40000001a0a, segment 70320128 0 2 0x70d40000001a09])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb44_384 : Block grid 44 8 384 392 434 :=
  intervalBlock 44 384 b44_384 (by decide +kernel)

def b44_392 : List (ℕ × List Piece) := [
  (44,[segment 3068153 3 1 0x644c17687c94a405da1f2468017687c8f9e, segment 3674601 1 2 0x1bb4000000066341c08f492a5, segment 70320128 0 2 0x6ed0000000198b]),
  (41,[segment 2699148 3 1 0x62501497c614a50525f1848841497c6101f, segment 3186636 0 2 0x6cd0000000198e, segment 70320128 0 2 0x6cd0000000198e]),
  (37,[segment 2303781 3 1 0x605811939294a60464e4a4a8811939290a0, segment 2677658 0 2 0x6acc0000001911, segment 70320128 0 2 0x6acc0000001910]),
  (33,[segment 1843161 2 1 0x18180383fb250900e0fec91a1, segment 2164137 0 2 0x66c80000001893, segment 70320128 0 2 0x68c80000001892]),
  (30,[segment 1357327 2 1 0x171a0296c1e52900a5b0791a1, segment 1659293 1 2 0x1931000000060580ca8ce92a5, segment 70320128 0 2 0x64c40000001815]),
  (24,[segment 986126 2 1 0x169c01e181c509807860712a3, segment 1145186 0 2 0x60bc0000001719, segment 70320128 0 2 0x60bc0000001718]),
  (17,[segment 553233 2 1 0x159f010e2224e9c0438889324, segment 70320128 0 1 0x161c]),
  (7,[segment 96507 1 1 0x4e8c00bc7d9325, segment 70320128 0 1 0x1422])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb44_392 : Block grid 44 8 392 400 233 :=
  intervalBlock 44 392 b44_392 (by decide +kernel)

def b44_400 : List (ℕ × List Piece) := [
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
theorem cb44_400 : Block grid 44 8 400 408 0 :=
  intervalBlock 44 400 b44_400 (by decide +kernel)

def b44_408 : List (ℕ × List Piece) := [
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
theorem cb44_408 : Block grid 44 8 408 416 0 :=
  intervalBlock 44 408 b44_408 (by decide +kernel)

def b44_416 : List (ℕ × List Piece) := [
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
theorem cb44_416 : Block grid 44 8 416 424 0 :=
  intervalBlock 44 416 b44_416 (by decide +kernel)

def b44_424 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (12,[segment 70320128 1 1 0x10a000000004280]),
  (26,[segment 70320128 1 2 0x468d000000018000000004580]),
  (34,[segment 15710564 1 2 0x4891000000020000000004780, segment 70320128 1 1 0x122000000004780]),
  (42,[segment 18205592 2 2 0x12a540000000a000000001264c0000004900, segment 70320128 1 1 0x12c000000004900]),
  (48,[segment 17387193 2 2 0x130600000000b8000000012c580000004a80, segment 70320128 1 1 0x132000000004a80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb44_424 : Block grid 44 8 424 432 162 :=
  intervalBlock 44 424 b44_424 (by decide +kernel)

def b44_432 : List (ℕ × List Piece) := [
  (54,[segment 15076304 2 2 0x1366c0000000d00000000132640000004c00, segment 70320128 1 1 0x138000000004c00]),
  (59,[segment 16103808 2 3 0x4f1e00000013a740000000e000000001366c0000004d00, segment 70320128 1 1 0x13e000000004d00]),
  (63,[segment 12491247 2 2 0x1407c0000000f0000000013c780000004e00, segment 16185068 1 1 0x142000000004e00, segment 70320128 1 1 0x144000000004e00]),
  (67,[segment 12437901 2 2 0x144880000001080000000140800000004f00, segment 70320128 1 1 0x146000000004f00]),
  (72,[segment 11936650 3 2 0x5224000000046000000005122000000142840000005000, segment 70320128 1 1 0x14c000000005000]),
  (75,[segment 11141134 2 2 0x14c940000001200000000146880000005080, segment 16615804 1 2 0x542800000014e000000005080, segment 70320128 1 1 0x152000000005080]),
  (79,[segment 10148966 2 2 0x1509c000000130000000014a900000005180, segment 15634474 1 2 0x552a000000152000000005180, segment 70320128 1 1 0x156000000005180]),
  (82,[segment 11983101 2 3 0x552a000000152a0000000138000000014c940000005200, segment 16537415 1 1 0x158000000005200, segment 70320128 1 1 0x15a000000005200])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb44_432 : Block grid 44 8 432 440 551 :=
  intervalBlock 44 432 b44_432 (by decide +kernel)

def b44_440 : List (ℕ × List Piece) := [
  (85,[segment 10708528 2 2 0x156a800000014800000001509c0000005300, segment 15454552 1 1 0x15a000000005300, segment 70320128 1 1 0x15e000000005300]),
  (89,[segment 9342356 2 2 0x15aac0000001500000000154a00000005380, segment 14230342 2 2 0x15ebc0000005700000000152a40000005380, segment 16110359 1 1 0x160000000005380, segment 70320128 1 1 0x162000000005380]),
  (91,[segment 10554616 2 2 0x15cb40000001600000000156a40000005400, segment 14928336 1 2 0x58b1000000160000000005400, segment 16585689 1 1 0x164000000005400, segment 70320128 1 1 0x164000000005400]),
  (94,[segment 13620847 2 3 0x58b1000000160b80000001680000000156a80000005480, segment 70320128 1 1 0x166000000005480]),
  (96,[segment 12214899 2 3 0x5932000000162bc0000001700000000158ac0000005500, segment 17219909 1 1 0x168000000005500, segment 70320128 1 1 0x16c000000005500]),
  (100,[segment 12787380 3 3 0x168d000000059b10000000600000000057af00000015ab00000005580, segment 17445426 1 2 0x5bb600000016a000000005580, segment 70320128 1 1 0x16e000000005580]),
  (102,[segment 11309160 2 3 0x5ab5000000168c8000000188000000015eb40000005600, segment 16424945 1 2 0x5c3700000016c000000005600, segment 17633375 1 1 0x170000000005600, segment 70320128 1 1 0x172000000005600]),
  (104,[segment 11775366 2 3 0x5b3600000016acc0000001900000000160b80000005680, segment 17787438 1 2 0x5cb800000016e000000005680, segment 70320128 1 1 0x174000000005680])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb44_440 : Block grid 44 8 440 448 761 :=
  intervalBlock 44 440 b44_440 (by decide +kernel)

def b44_448 : List (ℕ × List Piece) := [
  (106,[segment 13888410 2 3 0x5c3800000016ed40000001a00000000160b80000005680, segment 18786283 1 2 0x5dba000000172000000005680, segment 70320128 1 1 0x176000000005680]),
  (108,[segment 12447333 2 2 0x170d80000001a80000000164bc0000005700, segment 18016278 1 2 0x5e3a000000172000000005700, segment 18901423 1 1 0x178000000005700, segment 70320128 1 1 0x17a000000005700]),
  (110,[segment 14287797 2 3 0x5d3a000000172dc0000001b00000000164bc0000005700, segment 19639371 1 2 0x5f3c000000176000000005700, segment 70320128 1 1 0x17c000000005700]),
  (112,[segment 14417507 2 2 0x176e00000001b80000000166c00000005780, segment 19053712 1 2 0x603d000000178000000005780, segment 70320128 1 1 0x17e000000005780]),
  (113,[segment 15881031 2 2 0x178e80000001c80000000166c00000005780, segment 20365494 1 2 0x60bf00000017c000000005780, segment 70320128 1 1 0x180000000005780]),
  (117,[segment 14563883 3 2 0x5ebb000000074000000005b35000000168c40000005800, segment 19886877 1 3 0x1870c000000613f00000017c000000005800, segment 70320128 1 2 0x6242000000182000000005800]),
  (118,[segment 15914475 3 2 0x5f3c000000076000000005b35000000168c40000005800, segment 21021749 1 2 0x624000000017e000000005800, segment 70320128 1 2 0x6343000000184000000005800]),
  (121,[segment 15891656 3 2 0x603e00000007a000000005bb600000016ac40000005800, segment 21123286 2 3 0x634600000018b040000006000000000164c80000005800, segment 70320128 1 2 0x63c4000000186000000005800])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb44_448 : Block grid 44 8 448 456 905 :=
  intervalBlock 44 448 b44_448 (by decide +kernel)

def b44_456 : List (ℕ × List Piece) := [
  (122,[segment 17027506 3 2 0x60bf00000007c000000005bb600000016ac40000005800, segment 21878876 1 3 0x1912000000063c3000000084000000005800, segment 70320128 1 2 0x6444000000186000000005800]),
  (122,[segment 18986320 3 2 0x614000000007e000000005b35000000168c40000005800, segment 22236227 1 2 0x6444000000086000000005800, segment 70320128 1 2 0x654600000008a000000005800]),
  (124,[segment 18900250 3 3 0x1891000000061c1000000080000000005b35000000168c40000005800, segment 22565501 1 2 0x6545000000088000000005800, segment 70320128 1 2 0x65c700000008c000000005800]),
  (125,[segment 19678395 3 3 0x18b140000006243000000084000000005b35000000168c40000005800, segment 22877146 1 2 0x65c700000008c000000005800, segment 70320128 1 2 0x664800000008e000000005800]),
  (126,[segment 20372697 3 3 0x18d1800000062c4000000086000000005b35000000168c40000005800, segment 70320128 1 2 0x664800000008e000000005800]),
  (128,[segment 20255646 3 3 0x18f1c0000006345000000088000000005bb5000000168c40000005800, segment 23459506 1 2 0x6749000000090000000005800, segment 70320128 1 2 0x67ca000000092000000005800]),
  (129,[segment 20878332 3 3 0x1912000000063c600000008a000000005bb5000000168c40000005800, segment 23735286 1 2 0x67ca000000092000000005800, segment 70320128 1 2 0x684b000000094000000005800]),
  (130,[segment 21439112 4 2 0x1911c0000002300000000170dc0000005b35000000168c40000005800, segment 24008488 1 2 0x684b000000094000000005800, segment 70320128 1 2 0x68cc000000096000000005800])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb44_456 : Block grid 44 8 456 464 1006 :=
  intervalBlock 44 456 b44_456 (by decide +kernel)

def b44_464 : List (ℕ × List Piece) := [
  (130,[segment 22520203 4 3 0x654a000000193200000002380000000170e00000005ab3000000164c00000005780, segment 70320128 1 2 0x68cc000000096000000005780]),
  (132,[segment 22410225 5 2 0x654a000000092000000005cb9000000170e00000005b34000000166c00000005780, segment 70320128 1 2 0x29cd000000098000000005780]),
  (132,[segment 22832783 4 2 0x1972c000000250000000016ed80000005ab3000000164bc0000005700, segment 24742481 1 2 0x6a4e00000009a000000005700, segment 70320128 1 2 0x6a4f00000009c000000005700]),
  (133,[segment 23218168 4 2 0x19930000000258000000016ed80000005ab3000000164bc0000005700, segment 24960336 1 2 0x6acf00000009c000000005700, segment 70320128 1 2 0x2b5000000009e000000005700]),
  (133,[segment 23995674 5 2 0x66cd000000098000000005b35000000168cc000000593000000015eb80000005680, segment 25165885 1 2 0x6b5000000009e000000005680, segment 70320128 1 2 0x2bd10000000a0000000005680]),
  (134,[segment 24266421 6 2 0x19d380000002680000000170e00000005ab4000000166c800000058b000000015eb80000005680, segment 25336229 1 2 0x6bd10000000a0000000005680, segment 70320128 1 2 0x2c510000000a0000000005680]),
  (134,[segment 24406815 7 1 0x9c000000005bb700000016cd80000005ab4000000166c800000058b000000015eb80000005600, segment 70320128 1 2 0x6c520000000a2000000005600]),
  (134,[segment 24494936 8 1 0x278000000016edc0000005b3600000016ad40000005a33000000164c4000000582f00000015cb80000005580, segment 70320128 1 2 0x2cd30000000a4000000005580])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb44_464 : Block grid 44 8 464 472 1062 :=
  intervalBlock 44 464 b44_464 (by decide +kernel)

def b44_472 : List (ℕ × List Piece) := [
  (134,[segment 24549076 8 2 0x1a140000000278000000016edc0000005b3600000016ad40000005a33000000164c4000000582f00000015cb80000005500, segment 70320128 1 2 0x2d530000000a4000000005500]),
  (135,[segment 24487597 9 1 0xa0000000005c3800000016edc0000005b3600000016ad40000005a33000000164c4000000582f00000015cb80000005500, segment 70320128 1 2 0x2dd40000000a6000000005500]),
  (135,[segment 24480822 10 1 0x2880000000170e00000005bb700000016cd80000005ab5000000168d000000059b2000000162c000000057af00000015cb80000005480, segment 70320128 1 2 0x2e550000000a8000000005480]),
  (135,[segment 24451092 11 1 0xa4000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005931000000160c000000057af00000015cb80000005400, segment 70320128 1 2 0x2ed60000000aa000000005400]),
  (134,[segment 24400642 11 1 0xa6000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc0000005380, segment 25151818 1 2 0x2ed60000000aa000000005380, segment 70320128 1 2 0x2f560000000aa000000005380]),
  (134,[segment 24480075 11 1 0xa8000000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb80000005300, segment 70320128 1 2 0x2f570000000ac000000005300]),
  (134,[segment 24228348 12 1 0x2a00000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb80000005280, segment 70320128 1 2 0x2fd70000000ac000000005280]),
  (134,[segment 24089638 13 1 0xaa000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc000000572e00000015ab40000005180, segment 24814118 1 3 0xc3800000002fd80000000ae000000005180, segment 70320128 1 2 0x30580000000ae000000005200])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb44_472 : Block grid 44 8 472 480 1075 :=
  intervalBlock 44 472 b44_472 (by decide +kernel)

def b44_480 : List (ℕ × List Piece) := [
  (133,[segment 23960325 12 1 0x2b00000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb80000005100, segment 24662568 1 2 0x30590000000b0000000005180, segment 70320128 1 2 0x30590000000b0000000005180]),
  (133,[segment 23787085 13 1 0xac000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc000000572e00000015ab40000005080, segment 70320128 1 2 0x30d90000000b0000000005100]),
  (132,[segment 23586632 12 1 0x2b80000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb80000005000, segment 70320128 1 2 0x30da0000000b2000000005080]),
  (132,[segment 23325406 13 1 0xb0000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc000000572e00000015ab40000004f00, segment 24070597 1 2 0x315a0000000b2000000005000, segment 70320128 1 2 0x315a0000000b2000000005000]),
  (133,[segment 23095198 15 1 0xb0000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc000000572e00000015ab4000000562c000000156ac0000004e80, segment 70320128 1 3 0xc98c000000315b0000000b4000000004f80]),
  (131,[segment 22705707 14 1 0x2c80000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb800000056ad000000158b00000004d80, segment 23550214 1 2 0x31db0000000b4000000004f00, segment 70320128 1 2 0x31db0000000b4000000004f00]),
  (132,[segment 22469292 16 1 0x2c80000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb800000056ad000000158b000000055ab000000154a80000004d00, segment 70320128 1 3 0xcb9000000031db0000000b4000000004e80]),
  (130,[segment 22297950 15 1 0xb400aa1eaf1e3c2a87abc76ec0000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb800000056ad000000158b00000004c00, segment 70320128 1 2 0x325c0000000b6000000004e00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb44_480 : Block grid 44 8 480 488 1056 :=
  intervalBlock 44 480 b44_480 (by decide +kernel)

def b44_488 : List (ℕ × List Piece) := [
  (131,[segment 22345955 17 1 0xb400aa7c719fbf2a9f1c67cf8aa7c719ebd2a9f1c678f0aa7c719dbb2a9f1c674e8aa7c719cb92a9f1c670e00000005a34000000166cc0000005932000000162c4000000583000000015ebc000000572e00000015ab40000004b80, segment 70320128 1 3 0xcd94000000325c0000000b6000000004d80]),
  (128,[segment 22088492 15 1 0xb600a8859620c12a216588100a885961fbf2a216587cf8a885961ebd2a2165878f0a885961dbb2a2165874e8a885961cb92a2165870e0a885961bb72a216586cd8a885961ab5000000164c80000004a80, segment 22916646 1 2 0x325d0000000b8000000004d00, segment 70320128 1 2 0x32dd0000000b8000000004d00]),
  (128,[segment 21842487 12 1 0x2d8029a946e870ca6a51ba14229a946e8304a6a51ba04029a946e7ef8a6a51b9ebc29a946e76e8a6a51b9cb829a946e6edca6a51b9b3629a946e6ad40000004a00, segment 23190152 1 2 0x32dd0000000b8000000004c80, segment 70320128 1 2 0x32dd0000000b8000000004d00]),
  (129,[segment 21943544 13 1 0xb800a76a7c224429da9f0870ca76a7c214229da9f08304a76a7c203f29da9f07cf4a76a7c1e3b29da9f074e4a76a7c1c3729da9f06cd8a76a7c1ab529da9f068d00000004900, segment 23432273 1 3 0xcf9800000032dd0000000b8000000004c00, segment 70320128 1 2 0x335d0000000b8000000004c80]),
  (127,[segment 22172760 13 1 0xb800a92a2c22442a4a8b0870ca92a2c21422a4a8b08304a92a2c203f2a4a8b07cf4a92a2c1e3b2a4a8b074e4a92a2c1c372a4a8b06cd8a92a2c1ab52a4a8b068d00000004800, segment 23674955 1 2 0x335e0000000ba000000004b80, segment 70320128 1 2 0x335e0000000ba000000004c00]),
  (128,[segment 22159950 13 1 0xba00a9112722442a4449c870ca9112721412a4449c80fca911271f3d2a4449c78eca911271d392a4449c70dca911271b352a4449c68d0a9112719b32a4449c64c80000004700, segment 23883276 1 3 0xd19c000000335e0000000ba000000004b00, segment 70320128 1 2 0x33de0000000ba000000004b80]),
  (127,[segment 22228036 14 1 0x2e802a658888b14a9962222442a65888870ca9962221412a6588880fca996221f3d2a6588878eca996221d392a6588870dca996221b352a6588868d0a9962219b32a6588864c80000004600, segment 24076963 1 3 0xd19c000000335e0000000ba000000004a80, segment 70320128 1 2 0x33de0000000ba000000004b00]),
  (124,[segment 22026858 11 1 0xba00a80d3522c52a034d48910a80d3521c22a034d48300a80d351fbe2a034d47aeca80d351d392a034d470dca80d351b352a034d468cc0000004500, segment 24225789 1 2 0x33df0000000bc000000004980, segment 70320128 1 2 0x33df0000000bc000000004a80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb44_488 : Block grid 44 8 488 496 1022 :=
  intervalBlock 44 488 b44_488 (by decide +kernel)

def b44_496 : List (ℕ × List Piece) := [
  (125,[segment 22181516 14 1 0x2e802a4ed188d18a93b4622c52a4ed188910a93b4621c22a4ed188300a93b461fbe2a4ed187aeca93b461d392a4ed1870dca93b461b352a4ed1868cca93b4619322a4ed1862c40000004400, segment 24384698 1 3 0xd3a000000033df0000000bc000000004900, segment 70320128 1 2 0x345f0000000bc000000004a00]),
  (124,[segment 22131501 13 1 0xbc00a8d996a3462a3665a8b14a8d996a2432a3665a8504a8d996a03e2a3665a7aeca8d9969d382a3665a6ed8a8d9969ab42a3665a66c8a8d99698b12a3665a60c00000004280, segment 24523433 1 3 0xd3a000000033df0000000bc000000004880, segment 70320128 1 2 0x345f0000000bc000000004900]),
  (122,[segment 21124765 10 1 0x2f01284ad3a9324a12b4ea447284ad3a8d10a12b4ea1c0284ad3a7ef0a12b4e9db8284ad3a6ed4a12b4e9a32284ad3a62c0a12b4e97ae, segment 24606037 1 3 0xd3a000000033df0000000bc000000004780, segment 70320128 1 2 0x345f0000000bc000000004880]),
  (121,[segment 21382335 10 1 0x2f0128c897e9120a3225fa3c628c897e8b0ca3225fa14028c897e7ef0a3225f9db828c897e6ed4a3225f9a3228c897e62c0a3225f97ae, segment 24746193 1 3 0xd3a000000033df0000000bc000000004700, segment 70320128 1 2 0x345f0000000bc000000004800]),
  (121,[segment 21842276 13 1 0xbc04a6a4b223c729a92c88d18a6a4b222c429a92c88704a6a4b2203e29a92c87aeca6a4b21d3829a92c86ed4a6a4b21a3329a92c864c4a6a4b2182f29a92c85cb8a6a4b216ad, segment 24760999 1 3 0xd5a4000000345f0000000bc000000004680, segment 70320128 1 2 0x34e00000000be000000004700]),
  (120,[segment 21693157 13 1 0xbc08a58172a44829605ca8f1ca58172a34629605ca8b10a58172a1c129605ca80f8a581729ebb29605ca74e0a581729bb529605ca68cca58172993129605ca60bca58172972e, segment 24687900 1 3 0xd5a400000034600000000be000000004600, segment 70320128 1 2 0x34e00000000be000000004680]),
  (117,[segment 22057033 12 1 0x2f022a120928f1ca84824a3462a120928b14a84824a2432a120928500a848249fbd2a1209278e8a848249cb72a120926cd4a848249a332a1209264c4a848249830, segment 24605128 1 2 0x34600000000be000000004580, segment 70320128 1 2 0x34e00000000be000000004580]),
  (117,[segment 22010563 12 1 0x2f8329fb5868d18a7ed61a2c529fb586890ca7ed61a14029fb5867ef4a7ed619e3a29fb58672dca7ed619b3529fb58668cca7ed61993129fb58660c0a7ed6197af, segment 24506800 1 3 0xd5a400000034600000000be000000004480, segment 70320128 1 2 0x34e00000000be000000004500])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb44_496 : Block grid 44 8 496 504 967 :=
  intervalBlock 44 496 b44_496 (by decide +kernel)

def b44_504 : List (ℕ × List Piece) := [
  (114,[segment 22235280 13 1 0xbe10a9a44823462a691208b14a9a44822442a691208708a9a44820c02a691207ef8a9a4481ebc2a6912076e8a9a4481cb82a691206ed8a9a4481ab42a6912066c8a9a44818b1, segment 24407493 1 2 0x34600000000be000000004400, segment 70320128 1 2 0x34e00000000be000000004400]),
  (114,[segment 22108920 14 1 0x2f852a2b5f08d18a8ad7c22c52a2b5f08910a8ad7c21c22a2b5f08300a8ad7c1fbe2a2b5f07af0a8ad7c1dba2a2b5f072e0a8ad7c1bb62a2b5f06ad0a8ad7c19b22a2b5f062c4a8ad7c1830, segment 24269212 1 3 0xd5a400000034600000000be000000004300, segment 70320128 1 2 0x34e00000000be000000004380]),
  (112,[segment 22039397 13 1 0xbe18a825b2a3462a096ca8b14a825b2a2442a096ca8708a825b2a0c02a096ca7ef8a825b29ebc2a096ca76e8a825b29cb82a096ca6ed8a825b29ab42a096ca66c8a825b298b1, segment 24131257 1 3 0xd5a400000034600000000be000000004200, segment 70320128 1 2 0x34e00000000be000000004280]),
  (110,[segment 21902561 14 1 0x2f8829c69c28d18a71a70a2c529c69c28910a71a70a1c329c69c28504a71a70a03f29c69c27cf4a71a709e3b29c69c274e4a71a709c3729c69c26cd4a71a709a3329c69c264c8a71a7098b1, segment 23980831 1 3 0xd5a400000034600000000be000000004100, segment 70320128 1 2 0x34e00000000be000000004180]),
  (105,[segment 21752570 11 1 0xbc24a5f57d2346297d5f48b14a5f57d2244297d5f48504a5f57d203f297d5f47cf4a5f57d1e3b297d5f474e4a5f57d1c37297d5f46cd4a5f57d1a33, segment 23828742 0 2 0xd17c0000002f00, segment 70320128 0 2 0xd37c0000002f00]),
  (104,[segment 21589204 12 1 0x2f0b292d9a88d18a4b66a22c5292d9a88910a4b66a21c3292d9a88504a4b66a203f292d9a87cf4a4b66a1e3b292d9a874e4a4b66a1c37292d9a86cd4a4b66a1a33, segment 23652453 0 3 0x345f0000000bc480000000880, segment 70320128 0 3 0x34e00000000be600000000b80]),
  (103,[segment 21809886 13 1 0xbc30a6656f224429995bc870ca6656f214129995bc80fca6656f1f3d29995bc78eca6656f1d3929995bc70dca6656f1b3529995bc68d0a6656f19b329995bc64c8a6656f18b1, segment 70320128 0 4 0xd5a4000000345f0000000bc300000000584]),
  (99,[segment 21874917 13 1 0xbc38a6e472a24429b91ca870ca6e472a14229b91ca8304a6e472a03f29b91ca7cf4a6e4729e3b29b91ca74e4a6e4729c3729b91ca6cd8a6e4729ab529b91ca68d0a6e47299b3, segment 70320128 0 4 0xd5a4000000345f0000000bc600000000b88])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb44_504 : Block grid 44 8 504 512 861 :=
  intervalBlock 44 504 b44_504 (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem band44 : Block grid 44 8 0 512 30458 :=
  (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb44_000 cb44_008) (EHP.Certificates.SexticBands.join cb44_016 cb44_024)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb44_032 cb44_040) (EHP.Certificates.SexticBands.join cb44_048 cb44_056))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb44_064 cb44_072) (EHP.Certificates.SexticBands.join cb44_080 cb44_088)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb44_096 cb44_104) (EHP.Certificates.SexticBands.join cb44_112 cb44_120)))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb44_128 cb44_136) (EHP.Certificates.SexticBands.join cb44_144 cb44_152)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb44_160 cb44_168) (EHP.Certificates.SexticBands.join cb44_176 cb44_184))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb44_192 cb44_200) (EHP.Certificates.SexticBands.join cb44_208 cb44_216)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb44_224 cb44_232) (EHP.Certificates.SexticBands.join cb44_240 cb44_248))))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb44_256 cb44_264) (EHP.Certificates.SexticBands.join cb44_272 cb44_280)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb44_288 cb44_296) (EHP.Certificates.SexticBands.join cb44_304 cb44_312))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb44_320 cb44_328) (EHP.Certificates.SexticBands.join cb44_336 cb44_344)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb44_352 cb44_360) (EHP.Certificates.SexticBands.join cb44_368 cb44_376)))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb44_384 cb44_392) (EHP.Certificates.SexticBands.join cb44_400 cb44_408)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb44_416 cb44_424) (EHP.Certificates.SexticBands.join cb44_432 cb44_440))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb44_448 cb44_456) (EHP.Certificates.SexticBands.join cb44_464 cb44_472)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb44_480 cb44_488) (EHP.Certificates.SexticBands.join cb44_496 cb44_504))))))


theorem summed (a total : ℕ) (h : 30457 ≤ total)
    (bl : Block grid a 8 0 512 total) :
    ∃ mass : ℕ → ℕ, 30457 ≤ ∑ i ∈ Finset.range 512, mass i ∧
      ∀ i : ℕ, i < 512 → RowBound grid a 8 i (mass i) := by
  obtain ⟨ms, hlen, hsum, hrows⟩ := bl
  have hn : ms.length = 512 := by omega
  refine ⟨fun i => ms[i]?.getD 0, ?_, ?_⟩
  · rw [← hn, mass_sum, hsum]
    exact h
  · intro i hi
    have r := rows_at (RowBound grid a 8) ms 0 i (by omega) hrows
    simpa only [zero_add] using r

end EHP.Certificates.SexticBands.ThreeQuarters

open EHP EHP.Certificates EHP.Certificates.SexticBands EHP.Certificates.SexticBands.ThreeQuarters Polynomial Complex Set Finset
open scoped ENNReal
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.H2 := by
  intro F hF hd hc c4 c3 φ hφ phase
  obtain ⟨a, he, ph, mass, htotal, rows⟩ : ∃ a : ℕ, a+8 ≤ 2*grid.N ∧
      φ ∈ SexticCubic.angleCell 512 a 8 ∧ ∃ mass : ℕ → ℕ,
      30457 ≤ ∑ i ∈ Finset.range 512, mass i ∧
      ∀ i : ℕ, i < 512 → RowBound grid a 8 i (mass i) := by
    by_cases cut : φ ≤ (36:ℝ)*(Real.pi/512)
    · refine ⟨28, by decide, ?_, summed 28 30458 (by decide) band28⟩
      norm_num [SexticCubic.angleCell] at hφ cut ⊢
      exact ⟨hφ.1, cut⟩
    · have h₃₆ := (lt_of_not_ge cut).le
      by_cases last : φ ≤ (44:ℝ)*(Real.pi/512)
      · refine ⟨36, by decide, ?_, summed 36 30458 (by decide) band36⟩
        norm_num [SexticCubic.angleCell] at h₃₆ last ⊢
        exact ⟨h₃₆, last⟩
      · refine ⟨44, by decide, ?_, summed 44 30458 (by decide) band44⟩
        have lower := (lt_of_not_ge last).le
        have upper : φ ≤ (52:ℝ)*(Real.pi/512) := by linarith [hφ.2, Real.pi_pos]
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
