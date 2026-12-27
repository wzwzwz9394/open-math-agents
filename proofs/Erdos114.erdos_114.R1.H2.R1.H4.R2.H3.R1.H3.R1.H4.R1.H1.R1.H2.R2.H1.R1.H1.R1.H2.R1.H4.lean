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

def b64_000 : List (ℕ × List Piece) := [
  (90,[segment 18464714 14 1 0x2d942337f94870c8cdfe521422337f9483048cdfe520402337f947efc8cdfe51f3d2337f9478ec8cdfe51d392337f9470dc8cdfe51b362337f946ad48cdfe51a342337f9466cc8cdfe51932, segment 19684973 1 3 0xcd94000000325c0000000b638962f369d3a, segment 70320128 0 4 0xcd94000000325c0000000b640000000078d]),
  (99,[segment 17777178 12 3 0x2d1600000010c18000000428021e8434891087a10d21c321e8434850887a10d20c121e843480fc87a10d1f3d21e843478ec87a10d1d3921e843470dc87a10d1b3521e843468d00000004280, segment 19244512 1 3 0xc9700000002d9000000010e000000004280, segment 70320128 1 3 0xc9700000002d9000000010e000000004280]),
  (107,[segment 17191408 14 2 0xb460000000448020ca3e089108328f821c320ca3e085048328f8203f20ca3e07cf48328f81e3b20ca3e074e48328f81c3720ca3e06cd48328f81a3420ca3e066cc8328f8193220ca3e062c40000004480, segment 18773606 2 4 0xcb9000000031db0000000b44c000000460023ceccc76ec0000004480, segment 70320128 1 4 0x32e40000000c76c0000002d12000000118000000004480]),
  (110,[segment 16635229 14 2 0xb46400000045801fbaaba8b147eeaaea2441fbaaba870c7eeaaea1411fbaaba80fc7eeaae9f3d1fbaaba78ec7eeaae9d391fbaaba70dc7eeaae9b351fbaaba68d07eeaae99b31fbaaba64c80000004580, segment 18296417 1 5 0xcb9400000032630000000c56c0000002d1400000011e000000004580, segment 70320128 1 4 0x32e40000000c76c0000002d1400000011e000000004580]),
  (113,[segment 15861739 11 2 0x2d1b00000011c007903f5a3461e40fd68b147903f5a2441e40fd687087903f5a0c01e40fd67ef47903f59e3a1e40fd672e07903f59bb61e40fd66ad00000004700, segment 17742101 1 4 0x32630000000c56c0000002d16000000124000000004700, segment 70320128 1 3 0xc76c0000002d16000000126000000004700]),
  (116,[segment 14637716 8 2 0xb27400000048001beb5288d106fad4a21c01beb5287ef06fad4a1db91beb52870d86fad4a1ab41beb52866c80000004800, segment 17286190 1 5 0xc78800000030da0000000b2600000004b9700000012a000000004800, segment 70320128 1 3 0xc5680000002c9700000012c000000004800]),
  (120,[segment 14191098 9 2 0x2c9e000000124006c44fd24481b113f48d106c44fd21c01b113f47ef06c44fd1db91b113f470d86c44fd1ab41b113f466c80000004900, segment 16740181 2 4 0xc58800000030da0000000b2640000004c000000001284c0000004900, segment 70320128 2 3 0x315a0000000b2640000004c000000001284c0000004900]),
  (121,[segment 13732333 10 2 0xb0800000004a001a313da912068c4f6a3c71a313da8d1068c4f6a1c11a313da80f468c4f69e3a1a313da72dc68c4f69b351a313da68cc0000004a00, segment 16216291 2 4 0xc58800000030590000000b06c0000004d0000000012c540000004a00, segment 70320128 1 4 0x31e20000000c3680000002c9c000000136000000004a00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb64_000 : Block grid 64 8 0 8 876 :=
  intervalBlock 64 0 b64_000 (by decide +kernel)

def b64_008 : List (ℕ × List Piece) := [
  (122,[segment 13260578 10 2 0xb0840000004a80194ae449120652b9123c6194ae448b0c652b91213f194ae447cec652b911d38194ae446ed8652b911ab4194ae4466cc0000004a80, segment 15682125 2 4 0xc3800000002fd90000000b0740000004e0000000012e580000004a80, segment 70320128 2 3 0x30590000000b0780000004e80000000130580000004a80]),
  (124,[segment 13858624 11 9 0xae8800000050a1000000140800000004f9f00000013c780000004e9d000000138700000004d9b00000012e0069bba022c51a6ee80891069bba021c31a6ee80850469bba0203f1a6ee807cf469bba01e3b1a6ee8074e469bba01c381a6ee806edc0000004b80, segment 15119846 2 4 0xc3800000002fd90000000b0800000004f80000000132600000004b80, segment 70320128 2 3 0x30590000000b0800000004f80000000134600000004b80]),
  (124,[segment 13633155 9 11 0xae9000000051a30000001448800000050a1000000140800000004f9f00000013c780000004e9d000000138700000004d9b00000013200680341a2441a00d06870c680341a1421a00d068304680341a03f1a00d067cf46803419e3b1a00d0674e80000004c80, segment 14529824 2 3 0x2fd80000000ae880000005080000000136680000004c80, segment 70320128 1 4 0x30e00000000bf600000002ba3000000144000000004c80]),
  (127,[segment 13346875 13 7 0xac94000000522300000014484000000501f00000013c740000004e1c0000001360065d41da1c31975076850865d41da0c11975076810065d41d9fbf19750767cf865d41d9ebd197507678f065d41d9dbb197507674e865d41d9cb9197507670e00000004d80, segment 70320128 2 5 0x30600000000bf7c0000002f580000000ae90000000518000000013a700000004d80]),
  (127,[segment 12808348 12 6 0xac9800000052a400000014684000000501f00000013c740000004e00186e138870c61b84e2142186e138830461b84e2040186e1387efc61b84e1f3e186e1387af461b84e1e3c186e13876ec61b84e1d3a186e13872e40000004e00, segment 70320128 2 4 0xbf780000002ed80000000ae98000000528000000013c740000004e00]),
  (125,[segment 12227435 9 5 0xaaa000000053a500000014888000000509f00000013c005d49b5a1c317526d685085d49b5a0c117526d681005d49b59fbf17526d67cf85d49b59ebd17526d678f00000004f00, segment 12767541 1 3 0xbb5c0000002b2800000014e000000004f00, segment 70320128 1 3 0xbb5c0000002b2800000014e000000004f00]),
  (125,[segment 11519249 8 4 0xaaa000000053a4000000146800000004f8015f8a22870c57e288a14215f8a22830457e288a04015f8a227efc57e2889f3e15f8a227af40000004f80, segment 12148644 1 3 0xb95c0000002b2a000000152000000004f80, segment 70320128 1 3 0xb95c0000002b2a000000152000000004f80]),
  (126,[segment 11038347 8 4 0xa8a800000054a600000014a880000005080150dd16870c543745a142150dd168304543745a040150dd167efc5437459f3e150dd167af40000005080, segment 11531064 1 3 0xb7580000002aab000000154000000005080, segment 70320128 1 3 0xb7580000002aab000000154000000005080])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb64_008 : Block grid 64 8 8 16 1000 :=
  intervalBlock 64 8 b64_008 (by decide +kernel)

def b64_016 : List (ℕ × List Piece) := [
  (126,[segment 10342474 8 4 0xa6b4000000562800000014e8c000000510013ba09489104ee82521c313ba09485084ee82520c113ba09481004ee8251fbf13ba0947cf80000005100, segment 10897084 1 3 0xb5580000002aad000000158000000005100, segment 70320128 1 3 0xb5580000002aad000000158000000005100]),
  (127,[segment 9965337 7 4 0x29b000000015eac0000005525000000148004c078ca1c31301e3285084c078ca0c11301e3281004c078c9fbf1301e327cf80000005200, segment 10294878 1 3 0xb3540000002a2e00000015a000000005200, segment 70320128 1 3 0xb3540000002a2e00000015a000000005200]),
  (127,[segment 9352578 7 4 0x2931000000160b000000055a600000014a00475ac121c311d6b048508475ac120c111d6b048100475ac11fbf11d6b047cf80000005280, segment 9666495 1 3 0xb15000000029af00000015c000000005280, segment 70320128 1 3 0xb15000000029b000000015e000000005280]),
  (128,[segment 8923677 8 3 0x28ae00000015a9c0000005300110543a850844150ea0c1110543a810044150e9fbf110543a7cf800000059b3000000164c80000005300, segment 9048050 1 3 0xb15000000029b1000000160000000005300, segment 70320128 1 3 0xb15000000029b1000000160000000005300]),
  (130,[segment 8862749 8 3 0x28b000000015ea4000000540000000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c00000005400, segment 70320128 1 4 0x2c580000000af4c0000002932000000162000000005400]),
  (130,[segment 8852774 8 3 0x2832000000162a8000000548000000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c00000005480, segment 70320128 1 4 0x2bd70000000ad4c0000002934000000166000000005480]),
  (130,[segment 8852094 8 3 0x27b3000000164ac000000550000000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c40000005500, segment 70320128 1 4 0x2b560000000ab4800000028b5000000168000000005500]),
  (130,[segment 8680765 8 3 0x2734000000166b00000005580000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c80000005580, segment 9012599 1 3 0xab4800000028b600000016a000000005580, segment 70320128 1 3 0xab4800000028b600000016a000000005580])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb64_016 : Block grid 64 8 16 24 1028 :=
  intervalBlock 64 16 b64_016 (by decide +kernel)

def b64_024 : List (ℕ × List Piece) := [
  (131,[segment 8621673 8 3 0x273600000016ab40000005600000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c80000005600, segment 70320128 1 4 0x2ad50000000a944000000283700000016c000000005600]),
  (131,[segment 8516332 8 3 0x26b700000016cb80000005680000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c80000005680, segment 70320128 1 4 0x2a540000000a7440000002839000000170000000005680]),
  (131,[segment 8259659 8 3 0x263800000016ebc0000005700000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c80000005700, segment 70320128 1 4 0x29d30000000a54000000027ba000000172000000005700]),
  (131,[segment 8031256 8 3 0x25b9000000170c00000005780000000172e40000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005780, segment 70320128 1 4 0x29520000000a33c000000273b000000174000000005780]),
  (131,[segment 7825903 8 3 0x253b000000174c40000005800000000172e40000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005800, segment 70320128 1 3 0xa33c000000273b000000174000000005800]),
  (131,[segment 7515526 8 3 0x24bc000000176c80000005880000000172e40000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005880, segment 70320128 1 3 0xa13800000026bc000000176000000005880]),
  (131,[segment 7123176 8 3 0x243c000000176cc0000005900000000174e80000005cb9000000170e00000005bb700000016cd80000005ab5000000168d00000005900, segment 70320128 1 4 0x27cf00000009d34000000263d000000178000000005900]),
  (131,[segment 6838130 8 3 0x23bd000000178d00000005980000000174e80000005cb9000000170e00000005bb700000016cd80000005ab5000000168d00000005980, segment 70320128 1 4 0x274e00000009b3000000025bd000000178000000005980])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb64_024 : Block grid 64 8 24 32 1048 :=
  intervalBlock 64 24 b64_024 (by decide +kernel)

def b64_032 : List (ℕ × List Piece) := [
  (130,[segment 6529130 8 3 0x233e00000017ad00000005980000000174e80000005cb9000000170e00000005bb700000016cd80000005ab5000000168d00000005980, segment 70320128 1 4 0x26cd0000000992c000000253e00000017a000000005980]),
  (130,[segment 5923017 6 3 0x22be00000017ad40000005a00000000176ec0000005d3a000000172e40000005c3700000016cd40000005a00, segment 6601463 2 3 0x25ca000000092f80000005e8000000016edc0000005a00, segment 70320128 1 3 0x992c000000253f00000017c000000005a00]),
  (129,[segment 5215539 4 3 0x223f00000017cd80000005a80000000178f00000005d39000000170d80000005a80, segment 6243125 1 3 0x9524000000243e00000017a000000005a80, segment 70320128 1 3 0x972c00000024bf00000017c000000005a80]),
  (128,[segment 5184919 5 4 0x61c3000000084fc0000005f3600000016a000000005dbb000000174e80000005cb800000016ed80000005a80, segment 70320128 1 4 0x24c90000001912000000023be00000017a000000005a80]),
  (127,[segment 4406596 3 4 0x6142000000183000000005fb700000016c000000005dba000000172dc0000005b00, segment 5471288 1 3 0x18f1c000000233e00000017a000000005b00, segment 70320128 1 2 0x23bf00000017c000000005b00]),
  (125,[segment 4350125 2 4 0x1850800000060bf00000017cdc0000005b00000000172dc0000005b00, segment 5045361 1 2 0x22bf00000017c000000005b00, segment 70320128 1 2 0x62bf00000017c000000005b00]),
  (125,[segment 4231069 4 4 0x18304000000603f00000017cdc0000005b00000000174e80000005cb9000000170dc0000005b00, segment 70320128 1 3 0x18b14000000623f00000017c000000005b00]),
  (125,[segment 3422314 4 3 0x603f00000017ce00000005b80000000176ec0000005d3a000000172e00000005b80, segment 70320128 1 3 0x1891000000061be00000017a000000005b80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb64_032 : Block grid 64 8 32 40 1019 :=
  intervalBlock 64 32 b64_032 (by decide +kernel)

def b64_040 : List (ℕ × List Piece) := [
  (124,[segment 2927426 3 3 0x17efc0000005f3800000016e000000005dbb000000174e00000005b80, segment 3735585 2 2 0x184f80000005e80000000170e00000005b80, segment 70320128 1 2 0x61bf00000017c000000005b80]),
  (123,[segment 2410122 3 2 0x5f3800000016e000000005dbb000000174e00000005b80, segment 3281709 2 2 0x182f40000005e00000000170e00000005b80, segment 70320128 1 2 0x613f00000017c000000005b80]),
  (121,[segment 1847220 2 2 0x17ae00000005b80000000174e00000005b80, segment 2800174 1 3 0x181000000005fbd000000178000000005b80, segment 70320128 1 2 0x603e00000017a000000005b80]),
  (120,[segment 1682792 3 2 0x5e3800000016e000000005d3a000000172e00000005b80, segment 2261962 2 2 0x17cf40000005e00000000170e00000005b80, segment 70320128 1 2 0x5fbd000000178000000005b80]),
  (118,[segment 1465519 3 2 0x5db800000016e000000005cb9000000170e00000005b80, segment 70320128 1 2 0x5ebc000000176000000005b80]),
  (116,[segment 851416 2 2 0x174e00000005b80000000172e40000005b80, segment 1165147 1 2 0x5dbb000000174000000005b80, segment 70320128 1 1 0x176000000005b80]),
  (115,[segment 594516 2 2 0x172e00000005b80000000170e00000005b80, segment 70320128 1 2 0x5d3a000000172000000005b80]),
  (112,[segment 70320128 1 1 0x16e000000005b80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb64_040 : Block grid 64 8 40 48 949 :=
  intervalBlock 64 40 b64_040 (by decide +kernel)

def b64_048 : List (ℕ × List Piece) := [
  (112,[segment 70320128 1 1 0x16e000000005b80]),
  (112,[segment 70320128 1 1 0x16e000000005b80]),
  (110,[segment 70320128 1 1 0x16c000000005b00]),
  (110,[segment 70320128 1 1 0x16c000000005b00]),
  (108,[segment 70320128 1 1 0x16a000000005a80]),
  (108,[segment 70320128 1 1 0x16a000000005a80]),
  (106,[segment 70320128 1 1 0x168000000005a00]),
  (104,[segment 70320128 1 1 0x166000000005980])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb64_048 : Block grid 64 8 48 56 870 :=
  intervalBlock 64 48 b64_048 (by decide +kernel)

def b64_056 : List (ℕ × List Piece) := [
  (104,[segment 70320128 1 1 0x166000000005980]),
  (102,[segment 70320128 1 1 0x164000000005900]),
  (102,[segment 70320128 1 3 0x16cd80000005ab5000000162000000005880]),
  (107,[segment 260160 4 7 0x5c3800000016edc0000005b3600000016ad40000005a34000000166cc000000580000000016cd80000005ab5000000168d00000005800, segment 70320128 1 9 0x172e40000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162000000005800]),
  (107,[segment 483497 4 9 0x5c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000578000000016cd80000005ab5000000168d00000005780, segment 70320128 1 10 0x5d3a000000172e40000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162000000005780]),
  (107,[segment 689628 4 11 0x5cb9000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c0000000570000000016ad40000005a34000000166cc0000005700, segment 70320128 1 10 0x5dbb000000174e80000005cb9000000170e00000005bb700000016cd80000005ab5000000168cc0000005931000000160000000005700]),
  (99,[segment 804795 1 8 0x5cb9000000170e00000005bb700000016cd80000005ab5000000168d000000059b300000015a000000005680, segment 911763 1 4 0x5ab4000000166c800000058b000000015e000000005680, segment 70320128 1 3 0x16cd40000005a33000000160000000005680]),
  (99,[segment 969991 1 10 0x5cb9000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000158000000005600, segment 70320128 1 4 0x5ab4000000166c800000058b000000015e000000005600])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb64_056 : Block grid 64 8 56 64 827 :=
  intervalBlock 64 56 b64_056 (by decide +kernel)

def b64_064 : List (ℕ × List Piece) := [
  (98,[segment 1015351 1 11 0x172e40000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c40000005830000000156000000005580, segment 70320128 1 5 0x16ad000000059b2000000162c000000057ae00000015a000000005580]),
  (87,[segment 380581 1 2 0x5cb9000000154000000005500, segment 835248 1 1 0x156000000005500, segment 1134329 1 1 0x158000000005500, segment 70320128 1 1 0x158000000005500]),
  (95,[segment 734626 1 7 0x82f00000005c3800000016edc0000005b3600000016ad40000005a34000000152000000005480, segment 70320128 1 2 0x21ba000000154000000005480]),
  (96,[segment 952963 2 4 0x88e40000005bb700000016cd8000000538001d15067ef80000005380, segment 70320128 1 2 0x22b8000000152000000005380]),
  (100,[segment 1351571 3 3 0x8adc0000005b3600000014c000a4fc9a0be0293f267af00000005300, segment 70320128 1 3 0x911c0000002335000000150000000005300]),
  (101,[segment 1712740 3 2 0x23b600000014a000d113221c103444c880f00000005280, segment 2400042 1 4 0x24c800000008ed000000059b300000014e000000005280, segment 70320128 1 2 0x2433000000150000000005280]),
  (104,[segment 1259910 3 2 0x243400000014600099cc32341026730c80e00000005180, segment 2999290 1 9 0x95240000002433000000164c800000058b1000000160c000000057af00000015cb800000056ad00000014a000000005180, segment 70320128 1 3 0x992800000024b100000014e000000005180]),
  (105,[segment 1336203 2 2 0x92c80000005100028c7168ee80000005100, segment 3600580 1 9 0x972800000024b1000000160c000000057af00000015cb800000056ad000000158b000000055ab000000148000000005100, segment 70320128 1 3 0x9b2c000000252f00000014c000000005100])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb64_064 : Block grid 64 8 64 72 786 :=
  intervalBlock 64 64 b64_064 (by decide +kernel)

def b64_072 : List (ℕ × List Piece) := [
  (105,[segment 1795166 2 2 0x94c40000005000036c8bc88e00000005000, segment 4208404 1 9 0x992c000000252f00000015cb800000056ad000000158b000000055ab000000154a800000054a9000000146000000005000, segment 70320128 1 3 0x9f3000000025ad000000148000000005000]),
  (106,[segment 2700592 3 2 0x25af00000013e00149a9823bf0526a607cdc0000004f80, segment 4807313 3 4 0x274c000000096b400000055ab0000001440024ad489fbe092b5227af00000004f80, segment 5165391 1 3 0xa134000000262b000000146000000004f80, segment 70320128 1 3 0xa134000000262b000000146000000004f80]),
  (109,[segment 3297124 4 2 0x98b80000004e800649ec88f101927b221ba0649ec872d40000004e80, segment 5170972 5 3 0x9f34000000262b0000001400027738e20c009dce387ef427738e1e3b09dce3874e40000004e80, segment 70320128 1 8 0x29520000000a334000000262a000000152a4000000542800000014e9c0000005326000000142000000004e80]),
  (103,[segment 4294638 3 2 0x26ac0000001360020c3f723400830fdc7ee40000004d80, segment 6071874 2 3 0x28ce00000009aa40000004f800b94c847cf40000004d80, segment 6511174 1 3 0xa53800000026a800000013e000000004d80, segment 70320128 1 3 0xa53800000026a8000000140000000004d80]),
  (103,[segment 5995690 6 2 0x9ca80000004c800b6f95487082dbe5520bf0b6f9547cec2dbe551d380b6f9546ed80000004c80, segment 7190329 2 4 0xa95000000029cf00000009c9c0000004e800db6e727af40000004c80, segment 70320128 1 3 0xa93c000000272600000013c000000004c80]),
  (101,[segment 6537594 6 2 0x9ca40000004b800c782f4870831e0bd20be0c782f47ae831e0bd1cb70c782f46cd40000004b80, segment 7859156 1 4 0x2ad50000000a94000000027a5000000136000000004b80, segment 70320128 1 3 0xab4000000027a4000000138000000004b80]),
  (99,[segment 7391130 6 3 0x27a700000012c580000004a800e18f3482fc3863cd1f3c0e18f3476e43863cd1c370e18f346cd40000004a80, segment 8542906 1 3 0xab4000000027a3000000132000000004a80, segment 70320128 1 3 0xab4000000027a2000000132000000004a80]),
  (98,[segment 8210655 8 3 0x28250000001285000000049800fa91be85083ea46fa0c10fa91be80fc3ea46f9f3d0fa91be78e83ea46f9cb80fa91be6ed80000004980, segment 9209359 1 3 0xad44000000282100000012e000000004980, segment 70320128 1 3 0xad44000000282000000012e000000004980])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb64_072 : Block grid 64 8 72 80 824 :=
  intervalBlock 64 72 b64_072 (by decide +kernel)

def b64_080 : List (ℕ × List Piece) := [
  (96,[segment 8739107 8 3 0x282400000012448000000488010ab246850842ac91a0c110ab24680fc42ac919f3c10ab24676e442ac919c3710ab2466cd40000004880, segment 9847349 1 3 0xaf48000000289f000000128000000004880, segment 70320128 1 3 0xaf48000000289e000000128000000004880]),
  (93,[segment 9358074 8 3 0x28a200000011e3c000000470011d95f4850847657d203f11d95f47cf447657d1e3a11d95f472e047657d1bb611d95f46ad00000004700, segment 10485635 1 3 0xb148000000289d000000122000000004700, segment 70320128 1 3 0xb148000000289c000000122000000004700]),
  (92,[segment 10022846 10 3 0x28a000000011a340000004600131df7c83044c77df2040131df7c7ef84c77df1ebc131df7c76e84c77df1cb8131df7c6ed84c77df1ab4131df7c66cc0000004600, segment 11108927 1 4 0x2d590000000b14c000000291b00000011c000000004600, segment 70320128 1 3 0xb34c000000291a00000011c000000004600]),
  (86,[segment 10708373 9 3 0xa47800000044890000001100051b2caa0c1146cb2a810051b2ca9fbe146cb2a7af051b2ca9dba146cb2a72e051b2ca9bb6146cb2a6ad00000004400, segment 11725820 1 3 0xb34c0000002918000000114000000004400, segment 70320128 1 3 0xb54c0000002918000000114000000004400]),
  (78,[segment 11235292 9 3 0xa47000000042040000001060055b7ee2040156dfb87ef855b7ee1ebc156dfb876e855b7ee1cb8156dfb86ed855b7ee1ab4156dfb866cc0000004180, segment 12319782 1 3 0xb5500000002996000000108000000004180, segment 70320128 1 3 0xb5500000002995000000108000000004180]),
  (73,[segment 11865068 10 1 0x299a16a17d881005a85f61fbf16a17d87cf85a85f61ebc16a17d876e85a85f61cb816a17d86ed85a85f61ab416a17d866cc5a85f61932, segment 12855550 0 2 0xb7500000002993, segment 70320128 0 2 0xb7500000002993]),
  (75,[segment 11921972 7 1 0xa6645af51a203f16bd4687cf45af51a1e3a16bd46872dc5af51a1b3516bd46868cc5af51a1931, segment 13327537 0 2 0xb7500000002991, segment 70320128 0 2 0xb7500000002990]),
  (79,[segment 12584448 10 1 0x2a171800c00830460030020401800c007ef86003001ebc1800c0076e86003001cb81800c006ed86003001ab41800c0066c860030018b1, segment 13808683 0 2 0xb9540000002a0e, segment 70320128 0 2 0xb9540000002a0e])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb64_080 : Block grid 64 8 80 88 672 :=
  intervalBlock 64 80 b64_080 (by decide +kernel)

def b64_088 : List (ℕ × List Piece) := [
  (81,[segment 12709140 8 1 0x2a16183da28850860f68a203f183da287cf460f68a1e3a183da2872dc60f68a1b34183da2866c860f68a18b0, segment 14262097 0 2 0xb9540000002a0c, segment 70320128 0 2 0xbb540000002a0b]),
  (85,[segment 13111838 10 1 0x2a14190243c850864090f20c1190243c80fc64090f1f3d190243c78e864090f1cb7190243c6cd064090f19b2190243c62c064090f17af, segment 14712475 0 3 0x2f5d0000000b9540000002a0a, segment 70320128 0 2 0xbb540000002a09]),
  (86,[segment 13503529 9 1 0xaa4c670614a14219c185283046706149fbe19c18527aec6706149d3819c18526ed46706149a3319c185264c4670614982f, segment 15146168 0 2 0xbb580000002a88, segment 70320128 0 2 0xbb580000002a87]),
  (90,[segment 13884079 10 1 0x2a911a7b55e850869ed57a0c11a7b55e80fc69ed579f3c1a7b55e76e469ed579c361a7b55e6acc69ed5799311a7b55e60bc69ed57972e, segment 15568502 0 3 0x2fde0000000bb580000002a86, segment 70320128 0 2 0xbd580000002a85]),
  (92,[segment 14216754 11 1 0xaa406c771921421b1dc6483046c7719203f1b1dc647cf06c77191db91b1dc6470d86c77191ab31b1dc6464c46c7719182f1b1dc645cb86c771916ad, segment 15982815 0 3 0x2fde0000000bb580000002a84, segment 70320128 0 2 0xbd580000002a83]),
  (93,[segment 14267222 8 1 0x2a8f1b366ac85046cd9ab203e1b366ac7aec6cd9ab1d371b366ac6cd06cd9ab19b11b366ac60bc6cd9ab172d, segment 16357387 0 3 0x2fdf0000000bd5c0000002b03, segment 70320128 0 2 0xbf5c0000002b01]),
  (96,[segment 14846933 11 1 0xac387145eaa1421c517aa83007145ea9fbe1c517aa7aec7145ea9d381c517aa6ed47145ea9a321c517aa62c07145ea97ae1c517aa5ab47145ea962c, segment 16786414 0 3 0x305f0000000bd5c0000002b01, segment 70320128 0 2 0xbf5c0000002b00]),
  (95,[segment 15290306 9 1 0xac3074a7e121421d29f84830474a7e11fbe1d29f847aec74a7e11d381d29f846ed474a7e11a321d29f8462c074a7e117ae, segment 17170090 0 2 0xbd5c0000002b00, segment 70320128 0 2 0xbf5c0000002b00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb64_088 : Block grid 64 8 88 96 718 :=
  intervalBlock 64 88 b64_088 (by decide +kernel)

def b64_096 : List (ℕ × List Piece) := [
  (99,[segment 15611260 11 1 0xac2c771abe21421dc6af88304771abe20401dc6af87ef4771abe1e3a1dc6af872dc771abe1b341dc6af866c4771abe182f1dc6af85cb4771abe162c, segment 17536886 1 3 0xc17c0000002f570000000ac00771abe0080, segment 70320128 1 2 0x2fd70000000ac0085cbbb0100]),
  (99,[segment 15807324 9 1 0xac287899ae21421e266b883007899ae1fbd1e266b878e87899ae1cb71e266b86cd07899ae19b11e266b860bc7899ae172d, segment 17892758 1 2 0x2fd70000000ac000000004100, segment 70320128 1 2 0x2fd70000000ac000000004180]),
  (100,[segment 16192791 9 1 0xac247b8a8ba1421ee2a2e83007b8a8b9fbd1ee2a2e78e87b8a8b9cb71ee2a2e6cd07b8a8b99b11ee2a2e60bc7b8a8b972d, segment 18237138 1 2 0x2fd70000000ac000000004180, segment 70320128 1 2 0x30570000000ac000000004200]),
  (101,[segment 16255069 8 1 0x2b081f010ba83007c042e9fbd1f010ba78e87c042e9cb61f010ba6acc7c042e99301f010ba5eb87c042e96ac, segment 18569904 1 2 0x2fd80000000ae000000004200, segment 70320128 1 2 0x30580000000ae000000004300]),
  (105,[segment 16606404 11 1 0xac1c7eb26221421fac98883007eb2621fbd1fac98878e87eb2621cb61fac9886acc7eb26219301fac9885eb87eb26216ac1fac98856ac7eb262152a, segment 18899400 1 3 0xc3800000002fd80000000ae000000004300, segment 70320128 1 2 0x30580000000ae000000004380]),
  (104,[segment 16636962 9 1 0xac1c7eee1121c31fbb84483007eee111fbd1fbb84478e47eee111c351fbb84468c87eee1118af1fbb8445cb47eee11162b, segment 19214238 1 2 0x2fd80000000ae000000004380, segment 70320128 1 2 0x30580000000ae000000004400]),
  (105,[segment 16872277 8 1 0x2b06202e6aa82fc80b9aa9f3c202e6aa76e080b9aa9bb4202e6aa66c480b9aa982e202e6aa5ab080b9aa95aa, segment 19495721 1 2 0x2fd80000000ae000000004400, segment 70320128 1 2 0x30580000000ae000000004500]),
  (106,[segment 17092438 8 1 0x2b052099eac83008267ab1fbc2099eac76e08267ab1bb42099eac66c48267ab182e2099eac5ab08267ab15aa, segment 19779485 1 2 0x2fd80000000ae000000004480, segment 70320128 1 2 0x30580000000ae000000004580])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb64_096 : Block grid 64 8 96 104 819 :=
  intervalBlock 64 96 b64_096 (by decide +kernel)

def b64_104 : List (ℕ × List Piece) := [
  (107,[segment 17297307 8 1 0x2b0420fdf36830083f7cd9fbc20fdf3676e083f7cd9bb420fdf3666c483f7cd982e20fdf365ab083f7cd95aa, segment 20056169 1 2 0x2fd80000000ae000000004500, segment 70320128 1 2 0x30580000000ae000000004600]),
  (108,[segment 17419476 9 1 0xac1084e66a21c321399a8830084e66a1fbd21399a878e484e66a1c3521399a868c484e66a182e21399a85ab084e66a15aa, segment 20310534 1 2 0x2fd80000000ae000000004580, segment 70320128 1 2 0x30580000000ae000000004680]),
  (111,[segment 17288265 8 1 0x2b0320f9892850083e6249fbc20f989276dc83e6249b3320f989264bc83e624972c20f989256a883e62494a8, segment 20526737 2 3 0x30600000000bf600000002b802726d226edc0000004600, segment 20598751 1 2 0x30580000000ae000000004700, segment 70320128 1 2 0x30580000000ae000000004780]),
  (112,[segment 17499764 8 1 0x2b022160ce8850085833a1fbc2160ce876dc85833a1b332160ce864bc85833a172c2160ce856a885833a14a8, segment 20769055 2 3 0x305f0000000bd5c0000002b00279d23e6edc0000004680, segment 70320128 1 2 0x30580000000ae000000004800]),
  (113,[segment 17956408 11 1 0xac0888ff1c21c3223fc70850888ff1c20bf223fc707cec88ff1c1d37223fc706ccc88ff1c1930223fc705eb488ff1c162b223fc7054a40000005428, segment 21044938 1 3 0xc17c0000002f570000000ac000000004780, segment 70320128 1 2 0x30580000000ae000000004880]),
  (114,[segment 18308298 12 1 0x2b0122eb99485088bae6520c022eb9947ef08bae651db822eb9946ed08bae6519b122eb99460b88bae6516ac22eb99456a800000054a9000000150a000000053a7, segment 21259818 1 3 0xc17c0000002f570000000ac000000004800, segment 70320128 1 2 0x2fd70000000ac000000004900]),
  (113,[segment 18307809 11 1 0xaa048bad70a14222eb5c283008bad709fbd22eb5c278e48bad709c3522eb5c268c48bad70982e00000015ab000000055aa000000152a000000053a7, segment 21417663 1 2 0x2f570000000ac000000004880, segment 70320128 1 2 0x2fd70000000ac000000004980]),
  (114,[segment 18485491 10 1 0x2a8123421e682fc8d08799f3b23421e674dc8d08799b3323421e664c08d087997ad000000158ac00000055290000001509c0000005325, segment 21532447 1 2 0x2f570000000ac000000004900, segment 70320128 1 2 0x2fd70000000ac000000004a00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb64_104 : Block grid 64 8 104 112 892 :=
  intervalBlock 64 104 b64_104 (by decide +kernel)

def b64_112 : List (ℕ × List Piece) := [
  (115,[segment 18657580 11 1 0xaa048e5896203e23962587ae88e58961cb623962586ac88e589618af00000015cb4000000562b000000154a4000000542700000014c940000005223, segment 21564766 1 3 0xbf780000002ed60000000aa000000004900, segment 70320128 1 2 0x2fd70000000ac000000004a80]),
  (117,[segment 20211488 17 1 0xa8009a33901f3e268ce407af49a33901e3c268ce4076ec9a33901d39268ce4070dc9a33901b35268ce4068cc9a33901931000000160c000000057ae00000015ab000000055aa000000152a4000000542800000014e9c0000004380, segment 21639634 1 2 0x2f560000000aa000000004a80, segment 70320128 1 2 0x2f560000000aa000000004b00]),
  (119,[segment 20754375 21 1 0xa8009e57e39e3c2795f8e76ec9e57e39d3a2795f8e72e49e57e39c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015eb800000056ac000000156a800000054a9000000150a000000053a700000014c980000004500, segment 22112349 1 3 0xbf780000002ed60000000aa000000004b00, segment 70320128 1 2 0x2f560000000aa000000004b80]),
  (118,[segment 21148990 16 1 0x2a002856a7c74e8a15a9f1cb92856a7c70e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160bc000000572d000000158ac0000005529000000150a00000004680, segment 22539841 1 2 0x2ed60000000aa000000004b80, segment 70320128 1 2 0x2f560000000aa000000004c00]),
  (119,[segment 21388025 14 1 0x298028cb5f270e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b000000015eb800000056ac000000156a800000054a800000014e9c0000004800, segment 22959825 1 2 0x2ed50000000a8000000004c00, segment 70320128 1 2 0x2ed60000000aa000000004c80]),
  (119,[segment 21991971 13 1 0xa6000000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160bc000000572d000000158ac0000005529000000150a00000004900, segment 23375820 1 2 0x2e550000000a8000000004c80, segment 70320128 1 2 0x2ed50000000a8000000004d00]),
  (120,[segment 22338878 12 1 0x290000000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c000000057ae00000015ab000000055aa000000152a00000004a00, segment 23747312 1 2 0x2e550000000a8000000004d00, segment 70320128 1 2 0x2e550000000a8000000004d80]),
  (121,[segment 22980672 13 1 0xa4000000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015eb800000056ac000000156a800000054a9000000150a00000004b00, segment 24128815 1 2 0x2e540000000a6000000004d80, segment 70320128 1 2 0x2e540000000a6000000004e00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb64_112 : Block grid 64 8 112 120 948 :=
  intervalBlock 64 112 b64_112 (by decide +kernel)

def b64_120 : List (ℕ × List Piece) := [
  (121,[segment 23083033 11 1 0xa2000000005b3600000016ad40000005a34000000166cc0000005932000000162c000000057ae00000015ab000000055aa000000152a00000004b80, segment 24466439 1 2 0x2dd40000000a6000000004e00, segment 70320128 1 2 0x2e540000000a6000000004e80]),
  (122,[segment 23579137 11 1 0xa0000000005b3600000016ad40000005a34000000166cc0000005931000000160bc000000572d000000158ac0000005529000000150a00000004c80, segment 24818911 1 2 0x2dd30000000a4000000004e80, segment 70320128 1 2 0x2dd40000000a6000000004f00]),
  (122,[segment 23844894 10 1 0x280000000016cd80000005ab5000000168d000000059b3000000162c000000057ae00000015ab000000055aa000000152a00000004d00, segment 25122654 1 2 0x2d530000000a4000000004f00, segment 70320128 1 2 0x2dd30000000a4000000004f80]),
  (123,[segment 24248963 10 1 0x278000000016ad40000005a34000000166cc0000005931000000160bc000000572d000000158ac0000005529000000150a00000004e00, segment 25432841 1 2 0x2d520000000a2000000004f80, segment 70320128 1 2 0x2d530000000a4000000005000]),
  (122,[segment 24512817 9 1 0x9c000000005ab5000000168d000000059b3000000164c4000000582f00000015cb4000000562b000000154a40000004e80, segment 25729453 1 2 0x2cd20000000a2000000004f80, segment 70320128 1 2 0x2cd20000000a2000000005080]),
  (122,[segment 24761539 8 1 0x270000000016ad40000005a34000000162c000000057ae00000015ab000000055aa000000152a00000004f00, segment 25995245 1 2 0x2c510000000a0000000005000, segment 26013245 1 2 0x2cd20000000a2000000005080, segment 26025877 1 2 0x2cd20000000a2000000005080, segment 70320128 1 2 0x2cd20000000a2000000005100]),
  (123,[segment 25308313 9 1 0x9a000000005a34000000166cc0000005932000000162c000000057ae00000015ab000000055aa000000152a40000005000, segment 26284993 1 2 0x2c510000000a0000000005080, segment 70320128 1 2 0x2c510000000a0000000005100]),
  (123,[segment 25542161 9 1 0x98000000005a34000000166cc0000005932000000162c4000000582f00000015cb4000000562b000000154a40000005080, segment 26552039 1 2 0x2bd000000009e000000005100, segment 70320128 1 2 0x2bd000000009e000000005180])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb64_120 : Block grid 64 8 120 128 978 :=
  intervalBlock 64 120 b64_120 (by decide +kernel)

def b64_128 : List (ℕ × List Piece) := [
  (122,[segment 25675701 7 1 0x980000000059b3000000164c8000000582f00000015cb4000000562b000000154a40000005100, segment 26693460 1 2 0x2b5000000009e000000005100, segment 70320128 1 2 0x2bd000000009e000000005200]),
  (122,[segment 25916220 8 1 0x2580000000166cc0000005932000000162c4000000583000000015eb800000056ac000000156a80000005180, segment 26764753 1 2 0x2acf00000009c000000005180, segment 70320128 1 2 0x2b4f00000009c000000005200]),
  (122,[segment 26095203 10 1 0x2500000000164c800000058b1000000160c000000057af00000015cb800000056ac000000156ac000000552a000000152a40000005200, segment 70320128 1 2 0x6a4e00000009a000000005200]),
  (123,[segment 26136481 11 1 0x92000000005932000000162c4000000583000000015ebc000000572e00000015ab000000055ab000000154a800000054a9000000150a00000005280, segment 70320128 1 2 0x2a4e00000009a000000005280]),
  (122,[segment 26164636 10 2 0x193240000002400000000162c4000000583000000015ebc000000572e00000015ab000000055ab000000154a800000054a9000000150a00000005280, segment 70320128 1 2 0x29cd000000098000000005280]),
  (122,[segment 26173621 10 2 0x191200000002380000000162c4000000583000000015ebc000000572e00000015ab4000000562b000000154a800000054a9000000150a00000005300, segment 70320128 1 2 0x294c000000096000000005300]),
  (121,[segment 26161766 9 2 0x63c700000008c0000000058b1000000160c000000057af00000015cb800000056ad000000158ac000000552a000000152a40000005380, segment 70320128 1 2 0x684b000000094000000005380]),
  (120,[segment 26087029 8 2 0x18d180000002280000000162c4000000583000000015ebc000000572e00000015ab000000055aa000000152a40000005380, segment 70320128 1 2 0x67ca000000092000000005380])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb64_128 : Block grid 64 8 128 136 974 :=
  intervalBlock 64 128 b64_128 (by decide +kernel)

def b64_136 : List (ℕ × List Piece) := [
  (120,[segment 25511815 6 2 0x18b140000002200000000164c8000000582f00000015cb4000000562b000000154a40000005400, segment 70320128 1 2 0x6749000000090000000005400]),
  (119,[segment 25277140 6 2 0x189100000002180000000164c800000058b100000015eb800000056ac000000156a40000005400, segment 70320128 1 2 0x26c800000008e000000005400]),
  (119,[segment 24994877 5 3 0x1891000000061c3000000084000000005932000000160bc000000572d000000158a80000005480, segment 26797768 1 2 0x264700000008c000000005480, segment 70320128 1 2 0x664800000008e000000005480]),
  (117,[segment 24654123 4 3 0x61c3000000185080000002080000000160bc000000572d000000158a80000005480, segment 26723977 1 2 0x654600000008a000000005480, segment 70320128 1 2 0x65c700000008c000000005480]),
  (116,[segment 24896414 5 3 0x1850800000060c10000000800000000058b1000000160c0000000572d000000158a80000005480, segment 70320128 1 2 0x64c5000000088000000005480]),
  (115,[segment 23769593 4 3 0x60c1000000181000000001f80000000164c800000057ae00000015aac0000005500, segment 26565865 1 2 0x63c4000000086000000005500, segment 70320128 1 2 0x6445000000088000000005500]),
  (114,[segment 22277229 3 2 0x5fbf00000007c0000000058af00000015cac0000005500, segment 26459394 1 2 0x6342000000082000000005500, segment 70320128 1 2 0x63c4000000086000000005500]),
  (112,[segment 22513875 3 2 0x5f3d00000007800000000582f00000015cac0000005500, segment 26329048 1 2 0x6241000000080000000005500, segment 70320128 1 2 0x6342000000082000000005500])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb64_136 : Block grid 64 8 136 144 932 :=
  intervalBlock 64 136 b64_136 (by decide +kernel)

def b64_144 : List (ℕ × List Piece) := [
  (111,[segment 21698695 3 2 0x5ebc00000007600000000582f00000015cac0000005500, segment 26166919 1 2 0x61c000000007e000000005500, segment 70320128 1 2 0x6241000000080000000005500]),
  (110,[segment 20723676 3 2 0x5e3b00000007400000000582f00000015cac0000005500, segment 25659534 1 3 0x1850800000060be00000007a000000005500, segment 70320128 1 2 0x61c000000007e000000005500]),
  (109,[segment 20869483 3 2 0x5dba00000007200000000582f00000015cac0000005500, segment 25698914 1 3 0x18304000000603d000000078000000005500, segment 70320128 1 2 0x60bf00000007c000000005500]),
  (106,[segment 20983115 3 2 0x5cb800000006e0000000057ae00000015aa80000005480, segment 25668246 1 2 0x5fbc000000076000000005480, segment 70320128 1 2 0x603e00000017a000000005480]),
  (105,[segment 19681843 3 2 0x5c3700000006c0000000057ae00000015aa80000005480, segment 25370353 1 3 0x17cf80000005eba000000172000000005480, segment 70320128 1 2 0x5f3c000000176000000005480]),
  (103,[segment 19676974 3 2 0x5bb600000006a00000000572d000000158a80000005480, segment 24939895 1 3 0x178f00000005db9000000170000000005480, segment 70320128 1 2 0x5ebb000000174000000005480]),
  (100,[segment 19621840 3 2 0x5ab40000000660000000056ac000000156a40000005400, segment 24943867 1 2 0x5d3800000016e000000005400, segment 70320128 1 2 0x5dba000000172000000005400]),
  (98,[segment 17740312 2 2 0x168cc0000001900000000158a40000005400, segment 24356409 1 2 0x5c3600000016a000000005400, segment 70320128 1 1 0x170000000005400])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb64_144 : Block grid 64 8 144 152 842 :=
  intervalBlock 64 144 b64_144 (by decide +kernel)

def b64_152 : List (ℕ × List Piece) := [
  (95,[segment 19299710 2 2 0x166c80000001880000000154a00000005380, segment 24345069 1 2 0x5bb600000016a000000005380, segment 70320128 1 1 0x16c000000005380]),
  (93,[segment 17010561 2 2 0x162c000000017800000001549c0000005300, segment 23435209 1 2 0x5ab3000000164000000005300, segment 24295039 1 1 0x16a000000005300, segment 70320128 1 1 0x16a000000005300]),
  (91,[segment 16426134 2 2 0x160bc00000017000000001529c0000005300, segment 22056469 1 2 0x59b2000000162000000005300, segment 23338354 1 1 0x166000000005300, segment 70320128 1 1 0x166000000005300]),
  (88,[segment 15634275 2 2 0x15cb40000001600000000150980000005280, segment 21790229 1 2 0x58b000000015e000000005280, segment 70320128 1 1 0x162000000005280]),
  (86,[segment 17179816 3 3 0x15ab4000000562b00000005400000000542800000014c940000005200, segment 22945197 1 2 0x582f00000015c000000005200, segment 70320128 1 1 0x160000000005200]),
  (83,[segment 16054025 3 2 0x55aa0000000520000000053a700000014a900000005180, segment 22586698 1 2 0x572d000000158000000005180, segment 70320128 1 1 0x15c000000005180]),
  (79,[segment 14485178 2 2 0x152a000000013800000001488c0000005100, segment 22038401 1 2 0x562c000000154000000005100, segment 70320128 1 1 0x158000000005100]),
  (75,[segment 15718065 2 2 0x14e980000001280000000144840000005000, segment 23059817 1 2 0x552a000000150000000005000, segment 70320128 1 1 0x154000000005000])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb64_152 : Block grid 64 8 152 160 690 :=
  intervalBlock 64 152 b64_152 (by decide +kernel)

def b64_160 : List (ℕ × List Piece) := [
  (72,[segment 16777826 2 2 0x14a940000001200000000142800000004f80, segment 70320128 1 1 0x14e000000004f80]),
  (68,[segment 17608182 2 2 0x1468c000000110000000013e780000004e80, segment 23061870 1 1 0x14a000000004e80, segment 70320128 1 1 0x14c000000004e80]),
  (64,[segment 18083798 2 2 0x14284000000100000000013c780000004e00, segment 70320128 1 1 0x144000000004e00]),
  (60,[segment 18010815 2 2 0x13e7c0000000f00000000138700000004d00, segment 70320128 1 1 0x140000000004d00]),
  (55,[segment 17041823 2 2 0x138700000000d80000000134680000004c00, segment 70320128 1 1 0x13a000000004c00]),
  (50,[segment 14284782 2 1 0xc80000000130600000004b00, segment 19767373 1 1 0x134000000004b00, segment 70320128 1 1 0x134000000004b00]),
  (44,[segment 21096262 2 1 0xb00000000128500000004980, segment 70320128 1 1 0x12e000000004980]),
  (37,[segment 19883478 1 2 0x4993000000024000000004800, segment 70320128 1 1 0x126000000004800])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb64_160 : Block grid 64 8 160 168 450 :=
  intervalBlock 64 160 b64_160 (by decide +kernel)

def b64_168 : List (ℕ × List Piece) := [
  (29,[segment 10920340 1 1 0x1c000000004680, segment 70320128 1 1 0x11c000000004680]),
  (18,[segment 9306012 2 1 0x400000000110200000004380, segment 70320128 1 1 0x12000000004380]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb64_168 : Block grid 64 8 168 176 47 :=
  intervalBlock 64 168 b64_168 (by decide +kernel)

def b64_176 : List (ℕ × List Piece) := [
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
theorem cb64_176 : Block grid 64 8 176 184 0 :=
  intervalBlock 64 176 b64_176 (by decide +kernel)

def b64_184 : List (ℕ × List Piece) := [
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
theorem cb64_184 : Block grid 64 8 184 192 0 :=
  intervalBlock 64 184 b64_184 (by decide +kernel)

def b64_192 : List (ℕ × List Piece) := [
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
theorem cb64_192 : Block grid 64 8 192 200 0 :=
  intervalBlock 64 192 b64_192 (by decide +kernel)

def b64_200 : List (ℕ × List Piece) := [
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
theorem cb64_200 : Block grid 64 8 200 208 0 :=
  intervalBlock 64 200 b64_200 (by decide +kernel)

def b64_208 : List (ℕ × List Piece) := [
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
theorem cb64_208 : Block grid 64 8 208 216 0 :=
  intervalBlock 64 208 b64_208 (by decide +kernel)

def b64_216 : List (ℕ × List Piece) := [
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
theorem cb64_216 : Block grid 64 8 216 224 0 :=
  intervalBlock 64 216 b64_216 (by decide +kernel)

def b64_224 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (10,[segment 277971 2 1 0xc110087ba62a54021ee98a14, segment 70320128 0 1 0xc90]),
  (16,[segment 628518 2 1 0xd0f0132e4c2e5c04cb930a93, segment 70320128 0 2 0x365c0000000b0c]),
  (19,[segment 1062990 1 1 0x3630081c270a93, segment 1227792 0 1 0xe0a, segment 70320128 0 1 0xe09]),
  (23,[segment 1476092 2 1 0xe0b02d0bf82c500b42fe0992, segment 1680752 0 2 0x3c6c0000000d07, segment 70320128 0 1 0xe87]),
  (27,[segment 1874881 4 1 0xe0903937822e5c0e4de08b14039378226480e4de08891, segment 70320128 0 2 0x3e680000000c85]),
  (28,[segment 2247509 3 1 0x3a201125aa8b9704496aa2c501125aa8992, segment 70320128 0 2 0x3c300000000583]),
  (31,[segment 2519964 4 1 0xe8704ce7382e581339ce0a9304ce73824441339ce0810, segment 2927945 0 2 0x40780000000e82, segment 70320128 0 2 0x3e5c0000000b01])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb64_224 : Block grid 64 8 224 232 154 :=
  intervalBlock 64 224 b64_224 (by decide +kernel)

def b64_232 : List (ℕ × List Piece) := [
  (32,[segment 2909192 5 1 0x3a181632040b97058c8102c581632040a93058c81024440000004810, segment 3300937 0 2 0x40780000000e81, segment 70320128 0 2 0x40780000000e80]),
  (33,[segment 3328387 6 1 0xe8506593062c581964c18a9406593062648000000489100000012040000000478f, segment 70320128 0 2 0x40780000000e80]),
  (35,[segment 3708371 8 1 0xe840712ba62c581c4ae98a950712ba6284c000000491200000012244000000481000000011e3c000000470e, segment 70320128 1 2 0x101e00000003a000000004080]),
  (36,[segment 4161342 9 1 0x3a0c1fbf9f0a9500000012850000000499300000012448000000489100000012040000000478f00000011c38000000468d, segment 70320128 1 2 0x101e00000003a000000004100]),
  (33,[segment 4395306 5 1 0x38082188950a9500000012850000000499300000012448000000480f, segment 5042014 1 1 0x3a000000004100, segment 70320128 1 1 0x3a000000004180]),
  (34,[segment 4568123 4 1 0xe0208b68762a54000000489000000011e38000000468c, segment 5481199 1 1 0x3a000000004180, segment 70320128 1 1 0x3a000000004200]),
  (36,[segment 5166660 6 1 0xe010000001285000000049930000001244800000048910000001203c000000470d, segment 5957271 1 2 0xf9d000000038000000004200, segment 70320128 1 1 0x3a000000004280]),
  (34,[segment 5394471 4 1 0xd8100000012850000000489000000011e38000000468c, segment 6382688 1 1 0x38000000004200, segment 70320128 1 1 0x38000000004280])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb64_232 : Block grid 64 8 232 240 273 :=
  intervalBlock 64 232 b64_232 (by decide +kernel)

def b64_240 : List (ℕ × List Piece) := [
  (35,[segment 5466442 5 1 0x34040000004a1400000012240000000478e00000011a30000000458a, segment 6780126 1 2 0xe9c000000036000000004200, segment 70320128 1 1 0x36000000004300]),
  (37,[segment 7097167 5 1 0x3400000000481000000011e3c000000470e00000011a340000004280, segment 70320128 1 2 0xe9c000000036000000004300]),
  (37,[segment 7491206 4 1 0xc8000000011e3c000000470e00000011a340000004380, segment 70320128 1 2 0xe1b000000034000000004380]),
  (38,[segment 7812925 4 1 0xc0000000011e3c000000470e00000011a340000004480, segment 70320128 1 2 0xd9a000000032000000004480]),
  (38,[segment 8034357 4 2 0x12e5c0000000b0000000011c38000000468d000000118300000004500, segment 70320128 1 2 0xd19000000030000000004500]),
  (36,[segment 8340657 2 2 0x12c580000000a8000000011c380000004580, segment 70320128 1 1 0x2e000000004580]),
  (36,[segment 8595125 3 2 0x4a9500000002800000000468d000000118300000004580, segment 70320128 1 2 0x4b9600000002a000000004580]),
  (33,[segment 8399665 2 2 0x1264c000000090000000011c380000004580, segment 70320128 1 1 0x28000000004580])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb64_240 : Block grid 64 8 240 248 290 :=
  intervalBlock 64 240 b64_240 (by decide +kernel)

def b64_248 : List (ℕ × List Piece) := [
  (33,[segment 8625157 3 2 0x491200000002200000000468d000000118300000004580, segment 70320128 1 2 0x4a13000000124000000004580]),
  (30,[segment 8113225 1 3 0x12244000000481000000001e000000004580, segment 70320128 1 1 0x122000000004580]),
  (28,[segment 6744074 1 2 0x478e00000001a000000004580, segment 70320128 1 1 0x11e000000004580]),
  (26,[segment 7543386 1 3 0x11c38000000468c000000016000000004500, segment 70320128 1 1 0x11c000000004500]),
  (23,[segment 70320128 1 3 0x11830000000458a000000112000000004480]),
  (18,[segment 5546253 1 2 0x448800000010e000000004380, segment 70320128 1 1 0x112000000004380]),
  (13,[segment 70320128 1 2 0x430600000010a000000004280]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb64_248 : Block grid 64 8 248 256 171 :=
  intervalBlock 64 248 b64_248 (by decide +kernel)

def b64_256 : List (ℕ × List Piece) := [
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
theorem cb64_256 : Block grid 64 8 256 264 0 :=
  intervalBlock 64 256 b64_256 (by decide +kernel)

def b64_264 : List (ℕ × List Piece) := [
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
theorem cb64_264 : Block grid 64 8 264 272 0 :=
  intervalBlock 64 264 b64_264 (by decide +kernel)

def b64_272 : List (ℕ × List Piece) := [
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
theorem cb64_272 : Block grid 64 8 272 280 0 :=
  intervalBlock 64 272 b64_272 (by decide +kernel)

def b64_280 : List (ℕ × List Piece) := [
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
theorem cb64_280 : Block grid 64 8 280 288 0 :=
  intervalBlock 64 280 b64_280 (by decide +kernel)

def b64_288 : List (ℕ × List Piece) := [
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
theorem cb64_288 : Block grid 64 8 288 296 0 :=
  intervalBlock 64 288 b64_288 (by decide +kernel)

def b64_296 : List (ℕ × List Piece) := [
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
theorem cb64_296 : Block grid 64 8 296 304 0 :=
  intervalBlock 64 296 b64_296 (by decide +kernel)

def b64_304 : List (ℕ × List Piece) := [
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
theorem cb64_304 : Block grid 64 8 304 312 0 :=
  intervalBlock 64 304 b64_304 (by decide +kernel)

def b64_312 : List (ℕ × List Piece) := [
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
theorem cb64_312 : Block grid 64 8 312 320 0 :=
  intervalBlock 64 312 b64_312 (by decide +kernel)

def b64_320 : List (ℕ × List Piece) := [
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
theorem cb64_320 : Block grid 64 8 320 328 0 :=
  intervalBlock 64 320 b64_320 (by decide +kernel)

def b64_328 : List (ℕ × List Piece) := [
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
theorem cb64_328 : Block grid 64 8 328 336 0 :=
  intervalBlock 64 328 b64_328 (by decide +kernel)

def b64_336 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (13,[segment 70320128 1 2 0x430600000010a000000004280]),
  (21,[segment 5852917 1 2 0x450a000000112000000004480, segment 70320128 1 1 0x114000000004480])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb64_336 : Block grid 64 8 336 344 34 :=
  intervalBlock 64 336 b64_336 (by decide +kernel)

def b64_344 : List (ℕ × List Piece) := [
  (27,[segment 70320128 1 3 0x11c38000000468c000000116000000004580]),
  (32,[segment 11694237 2 2 0x1203c000000070000000011c380000004680, segment 70320128 1 1 0x122000000004680]),
  (35,[segment 13498800 1 3 0x1264c0000004911000000020000000004700, segment 70320128 1 1 0x126000000004700]),
  (39,[segment 12982276 1 3 0x12a540000004a13000000024000000004800, segment 70320128 1 1 0x12a000000004800]),
  (42,[segment 11977099 2 2 0x12c540000000a00000000124440000004800, segment 14531204 1 2 0x4c1800000012e000000004800, segment 70320128 1 1 0x130000000004800]),
  (44,[segment 12459951 2 2 0x1305c0000000b00000000128500000004880, segment 14657419 1 1 0x132000000004880, segment 70320128 1 1 0x132000000004880]),
  (46,[segment 12627003 1 3 0x134680000004c99000000030000000004900, segment 14628272 1 1 0x134000000004900, segment 70320128 1 1 0x136000000004900]),
  (50,[segment 13700318 4 2 0x1366c0000000d0000000012a540000004a140000001264c0000004900, segment 70320128 1 2 0x4f1d000000138000000004900])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb64_344 : Block grid 64 8 344 352 315 :=
  intervalBlock 64 344 b64_344 (by decide +kernel)

def b64_352 : List (ℕ × List Piece) := [
  (51,[segment 14249705 3 3 0x13a740000004e1c000000036000000004a95000000128500000004900, segment 70320128 1 2 0x4f9e00000013a000000004900]),
  (53,[segment 13945811 4 2 0x13c780000000e8000000012c580000004a95000000128500000004900, segment 14823827 1 2 0x50a000000003e000000004900, segment 70320128 1 2 0x50a000000013e000000004900]),
  (55,[segment 14150737 5 2 0x4f9f00000003c000000004b1600000012a540000004a140000001264c0000004900, segment 70320128 1 2 0x11a1000000040000000004900]),
  (56,[segment 13763538 5 2 0x502000000003e000000004b9700000012c580000004a95000000128500000004900, segment 14511455 1 2 0x5223000000044000000004900, segment 70320128 1 2 0x5223000000044000000004900]),
  (57,[segment 13791748 5 1 0x42000000004b9700000012c580000004a95000000128500000004900, segment 70320128 1 2 0x52a4000000046000000004900]),
  (58,[segment 13710275 6 1 0x110000000012e5c0000004b1600000012a540000004a140000001264c0000004880, segment 70320128 1 2 0x13a5000000048000000004880]),
  (58,[segment 13514615 6 1 0x118000000012e5c0000004b1600000012a540000004a140000001264c0000004800, segment 70320128 1 2 0x542600000004a000000004800]),
  (59,[segment 13167118 6 1 0x120000000012e5c0000004b1600000012a540000004a140000001264c0000004800, segment 70320128 1 2 0x54a700000004c000000004800])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb64_352 : Block grid 64 8 352 360 447 :=
  intervalBlock 64 352 b64_352 (by decide +kernel)

def b64_360 : List (ℕ × List Piece) := [
  (58,[segment 12798961 6 1 0x1280000000130600000004b9700000012c580000004a95000000128500000004700, segment 13124664 1 2 0x552800000004e000000004700, segment 70320128 1 2 0x552800000004e000000004700]),
  (58,[segment 12429657 6 1 0x1300000000132640000004c1800000012e5c0000004b1600000012a540000004680, segment 12785631 1 2 0x15a9000000050000000004680, segment 70320128 1 2 0x55a9000000050000000004680]),
  (58,[segment 12010534 7 1 0x4e000000004c99000000130600000004b9700000012c580000004a95000000128500000004580, segment 12420350 1 2 0x162a000000052000000004600, segment 70320128 1 2 0x162a000000052000000004600]),
  (58,[segment 11593245 8 1 0x1400000000134680000004c99000000130600000004b9700000012c580000004a95000000128500000004480, segment 70320128 1 2 0x16ab000000054000000004580]),
  (59,[segment 10830381 9 1 0x52000000004e1c0000001366c0000004d1a000000132640000004c1700000012c540000004a140000001264c0000004300, segment 11665690 1 2 0x172b000000054000000004580, segment 70320128 1 2 0x172b000000054000000004600]),
  (56,[segment 8765333 5 1 0x52040000004e9b000000134600000004b9400000012644000000480f, segment 11208089 1 2 0x172b000000054000000004480, segment 70320128 1 1 0x56000000004580]),
  (59,[segment 8500720 6 1 0x15011036be03e780000004e9b000000134600000004b9400000012644000000480f, segment 10756541 3 3 0x5ebc000000172c000000056000000004c99000000130600000004400, segment 70320128 1 2 0x17ad000000058000000004580]),
  (57,[segment 8463715 6 1 0x150100000013c740000004e1b000000134600000004b95000000128480000004890, segment 10372225 1 2 0x17ad000000058000000004400, segment 70320128 1 2 0x182d000000058000000004500])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb64_360 : Block grid 64 8 360 368 463 :=
  intervalBlock 64 360 b64_360 (by decide +kernel)

def b64_368 : List (ℕ × List Piece) := [
  (58,[segment 8022674 6 1 0x15810f4d5243e780000004e9c000000136640000004c1600000012a4c0000004911, segment 9881166 2 2 0x60b40000001600000000134680000004380, segment 9950891 1 2 0x182d000000058000000004480, segment 70320128 1 2 0x182d000000058000000004480]),
  (56,[segment 7867134 6 1 0x15820f015fc3e780000004e9c000000136680000004c9700000012c500000004992, segment 9453841 1 2 0x182d000000058000000004380, segment 70320128 1 1 0x5a000000004480]),
  (57,[segment 7697740 7 1 0x58083abaa6101f00000013c740000004e1b000000134640000004c1700000012c540000004a13, segment 9012163 1 2 0x18ae00000005a000000004300, segment 70320128 1 2 0x18ae00000005a000000004400]),
  (57,[segment 7181915 6 1 0x16030db2cb6427c36cb2d8f1c000000136680000004c9700000012c540000004a13, segment 8533789 2 2 0x62b80000001680000000134680000004280, segment 70320128 1 2 0x18ae00000005a000000004380]),
  (55,[segment 6939303 6 1 0x16040d3c54e427c34f1538f1c000000136680000004c9800000012e580000004a94, segment 8050703 1 2 0x18ae00000005a000000004200, segment 70320128 1 2 0x192e00000005a000000004300]),
  (55,[segment 6687189 8 1 0x16040cc13aa44883304ea90a10cc13aa407c3304ea8f1c000000136680000004c9800000012e580000004a95, segment 7614952 1 2 0x18ae00000005a000000004200, segment 70320128 1 2 0x192e00000005a000000004280]),
  (53,[segment 6164053 5 1 0x58142f072a91200bc1caa3e742f072a8e1a000000132600000004b96, segment 7116910 1 2 0x18ae00000005a000000004100, segment 70320128 1 2 0x192e00000005a000000004200]),
  (50,[segment 5798584 4 1 0x16060b0f57042782c3d5c0e9b000000134640000004c17, segment 6692286 0 2 0x62b80000001680, segment 70320128 0 2 0x64b80000001680])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb64_368 : Block grid 64 8 368 376 441 :=
  intervalBlock 64 368 b64_368 (by decide +kernel)

def b64_376 : List (ℕ × List Piece) := [
  (50,[segment 5540441 4 1 0x16870a914b244802a452c8f9d0a914b238682a452c8c98, segment 6302800 0 2 0x62b80000001680, segment 70320128 0 2 0x64b80000001680]),
  (50,[segment 4995051 4 1 0x16080986fd64680261bf58f9c0986fd63664261bf58c17, segment 5875128 0 2 0x62b80000001680, segment 70320128 0 2 0x64b80000001680]),
  (49,[segment 4512378 4 1 0x1609089b4f44684226d3d101c089b4f43664226d3d0c17, segment 5437812 1 2 0x18ae00000005a08297cba0f1e, segment 70320128 0 2 0x64b80000001680]),
  (47,[segment 4199475 4 1 0x160a0802866468c200a19911e08028663a68200a198c98, segment 5019924 0 2 0x62b80000001683, segment 70320128 0 2 0x62b80000001682]),
  (45,[segment 3912803 3 1 0x582c1dda31919f07768c63c6c1dda318d19, segment 4571320 0 2 0x60b80000001684, segment 70320128 0 2 0x62b80000001683]),
  (44,[segment 3416089 4 1 0x160d068403246881a100c909d068403238681a100c8c98, segment 4096928 1 2 0x182e00000005a181f41d00f1e, segment 70320128 0 2 0x62b80000001685]),
  (41,[segment 3091021 3 1 0x5638179526919f05e549a3c6c1795268d19, segment 3640411 0 3 0x183000000005eb40000001608, segment 70320128 0 2 0x60b40000001607]),
  (39,[segment 2739006 3 1 0x563c14e59f11a0053967c3e7014e59f0d9a, segment 3159284 0 2 0x5eb00000001589, segment 70320128 0 2 0x5eb40000001609])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb64_376 : Block grid 64 8 376 384 365 :=
  intervalBlock 64 376 b64_376 (by decide +kernel)

def b64_384 : List (ℕ × List Piece) := [
  (36,[segment 2215322 3 1 0x544410e6cd11a00439b343e7010e6cd0d9a, segment 2664453 1 2 0x172c000000056301454028f9f, segment 70320128 0 2 0x5cb4000000160b]),
  (33,[segment 1856564 3 1 0x52480e2a1a11a1038a86840740e2a1a0e1b, segment 2174229 1 2 0x16ac0000000563810968a8f9f, segment 70320128 0 2 0x5ab0000000158d]),
  (27,[segment 1422166 2 1 0x141402b66ac44780ad9ab0e9c, segment 1671495 0 1 0x1510, segment 70320128 0 1 0x1510]),
  (24,[segment 996485 3 1 0x4e5c079a42912001e690a3e74079a428e1c, segment 70320128 0 2 0x54a40000001413]),
  (18,[segment 536422 1 1 0x4a640417b3111e, segment 651638 1 2 0x13a700000004c5c04f8bb1020, segment 70320128 0 1 0x1396]),
  (8,[segment 135270 2 1 0x111d00420cc40800108330f9f, segment 70320128 0 1 0x119c]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb64_384 : Block grid 64 8 384 392 146 :=
  intervalBlock 64 384 b64_384 (by decide +kernel)

def b64_392 : List (ℕ × List Piece) := [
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
theorem cb64_392 : Block grid 64 8 392 400 0 :=
  intervalBlock 64 392 b64_392 (by decide +kernel)

def b64_400 : List (ℕ × List Piece) := [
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
theorem cb64_400 : Block grid 64 8 400 408 0 :=
  intervalBlock 64 400 b64_400 (by decide +kernel)

def b64_408 : List (ℕ × List Piece) := [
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
theorem cb64_408 : Block grid 64 8 408 416 0 :=
  intervalBlock 64 408 b64_408 (by decide +kernel)

def b64_416 : List (ℕ × List Piece) := [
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
theorem cb64_416 : Block grid 64 8 416 424 0 :=
  intervalBlock 64 416 b64_416 (by decide +kernel)

def b64_424 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (13,[segment 70320128 1 1 0xc000000004280]),
  (26,[segment 70320128 1 1 0x1a000000004580]),
  (35,[segment 17943129 2 1 0x880000000120400000004780, segment 70320128 1 1 0x124000000004780]),
  (42,[segment 14696631 1 1 0x2a000000004980, segment 70320128 1 1 0x12a000000004980]),
  (48,[segment 14505454 2 1 0xc0000000012e5c0000004a80, segment 19695044 1 1 0x132000000004a80, segment 70320128 1 1 0x134000000004a80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb64_424 : Block grid 64 8 424 432 164 :=
  intervalBlock 64 424 b64_424 (by decide +kernel)

def b64_432 : List (ℕ × List Piece) := [
  (54,[segment 12288927 2 1 0xd80000000134680000004c00, segment 17455738 1 1 0x138000000004c00, segment 70320128 1 1 0x138000000004c00]),
  (59,[segment 14198120 2 2 0x13c780000000e80000000138700000004d00, segment 18402602 1 1 0x13e000000004d00, segment 70320128 1 1 0x140000000004d00]),
  (63,[segment 14785253 2 2 0x140800000000f8000000013c780000004e00, segment 70320128 1 1 0x142000000004e00]),
  (68,[segment 14656692 2 3 0x51a3000000144880000001080000000140800000004f00, segment 18008383 1 1 0x148000000004f00, segment 70320128 1 1 0x14a000000004f00]),
  (72,[segment 17281598 3 3 0x14a9400000052240000000460000000050a1000000140800000004f80, segment 70320128 1 1 0x14e000000004f80]),
  (76,[segment 16349747 3 3 0x14e9c000000532600000004a0000000051a3000000144880000005080, segment 70320128 1 1 0x152000000005080]),
  (78,[segment 15256791 2 2 0x1509c00000013000000001488c0000005100, segment 19721049 1 1 0x154000000005100, segment 70320128 1 1 0x158000000005100]),
  (83,[segment 11041480 2 2 0x154a4000000140000000014e940000005200, segment 16620265 2 2 0x158b0000000558000000014c980000005200, segment 18737698 1 1 0x15a000000005200, segment 70320128 1 1 0x15a000000005200])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb64_432 : Block grid 64 8 432 440 553 :=
  intervalBlock 64 432 b64_432 (by decide +kernel)

def b64_440 : List (ℕ × List Piece) := [
  (84,[segment 12711586 2 2 0x156a8000000148000000014e980000005280, segment 19358915 1 1 0x15a000000005280, segment 70320128 1 1 0x15e000000005280]),
  (87,[segment 13944196 2 2 0x15ab000000015800000001509c0000005300, segment 19781938 1 1 0x15e000000005300, segment 70320128 1 1 0x162000000005300]),
  (91,[segment 12473262 2 2 0x15eb40000001600000000154a00000005380, segment 18716747 1 2 0x5931000000160000000005380, segment 20086610 1 1 0x166000000005380, segment 70320128 1 1 0x166000000005380]),
  (93,[segment 15565553 2 3 0x58b1000000160bc0000001700000000154a40000005400, segment 70320128 1 1 0x166000000005400]),
  (96,[segment 16097332 2 3 0x59b3000000164c00000001780000000156a80000005480, segment 20502516 1 1 0x16a000000005480, segment 70320128 1 1 0x16c000000005480]),
  (99,[segment 14622020 2 3 0x5a34000000166c8000000188000000015aac0000005500, segment 20649846 1 2 0x5bb600000016a000000005500, segment 70320128 1 1 0x170000000005500]),
  (102,[segment 15043658 2 3 0x5b3600000016acc000000190000000015cb00000005580, segment 19697605 1 2 0x5cb800000016e000000005580, segment 20767007 1 1 0x172000000005580, segment 70320128 1 1 0x172000000005580]),
  (104,[segment 17050890 3 3 0x16edc0000005b3400000006600000000583000000015cb00000005580, segment 21614959 1 2 0x5dba000000172000000005580, segment 70320128 1 1 0x176000000005580])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb64_440 : Block grid 64 8 440 448 756 :=
  intervalBlock 64 440 b64_440 (by decide +kernel)

def b64_448 : List (ℕ × List Piece) := [
  (106,[segment 15611904 2 2 0x170d80000001a80000000160b40000005600, segment 21707270 1 2 0x5e3a000000172000000005600, segment 70320128 1 1 0x178000000005600]),
  (108,[segment 15792335 2 2 0x172dc0000001b00000000162b80000005680, segment 20949769 1 2 0x5ebb000000174000000005680, segment 21764537 1 1 0x17a000000005680, segment 70320128 1 1 0x17a000000005680]),
  (110,[segment 17420726 3 2 0x5d3800000006e000000005931000000160b80000005680, segment 22416389 1 2 0x5fbd000000178000000005680, segment 70320128 1 2 0x60bf00000017c000000005680]),
  (112,[segment 17456757 3 2 0x5dba0000000720000000059b2000000162b80000005680, segment 22464109 1 2 0x60be00000017a000000005680, segment 70320128 1 2 0x614000000017e000000005680]),
  (115,[segment 17458424 3 2 0x5ebb000000074000000005a33000000164bc0000005700, segment 23005931 1 3 0x1870c000000613e00000017a000000005700, segment 70320128 1 2 0x6241000000180000000005700]),
  (116,[segment 18700476 3 2 0x5f3c000000076000000005a33000000164bc0000005700, segment 23448107 1 2 0x624000000017e000000005700, segment 70320128 1 2 0x62c2000000182000000005700]),
  (117,[segment 19759815 3 2 0x5fbe00000007a000000005a33000000164bc0000005700, segment 23817096 1 2 0x62c2000000082000000005700, segment 70320128 1 2 0x6343000000184000000005700]),
  (118,[segment 19653280 3 2 0x603f00000007c000000005a33000000164bc0000005700, segment 23917066 1 2 0x6343000000084000000005700, segment 70320128 1 2 0x6444000000186000000005700])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb64_448 : Block grid 64 8 448 456 902 :=
  intervalBlock 64 448 b64_448 (by decide +kernel)

def b64_456 : List (ℕ × List Piece) := [
  (120,[segment 20543536 3 3 0x1850800000060c000000007e000000005a33000000164bc0000005700, segment 24413313 1 2 0x6444000000086000000005700, segment 70320128 1 2 0x64c5000000088000000005700]),
  (121,[segment 21317892 3 3 0x1870c0000006141000000080000000005a33000000164bc0000005700, segment 24667342 1 2 0x64c5000000088000000005700, segment 70320128 1 2 0x654600000008a000000005700]),
  (123,[segment 21159243 3 2 0x6243000000084000000005ab3000000164bc0000005700, segment 24902001 1 3 0x19930000000654600000008a000000005700, segment 70320128 1 2 0x664800000008e000000005700]),
  (124,[segment 21829637 3 2 0x62c4000000086000000005ab3000000164bc0000005700, segment 25120569 1 2 0x664800000008e000000005700, segment 70320128 1 2 0x66c9000000090000000005700]),
  (126,[segment 22422463 4 2 0x18d14000000220000000016cd40000005a33000000164bc0000005700, segment 25326087 1 3 0x19d3800000066c9000000090000000005700, segment 70320128 1 2 0x674a000000092000000005700]),
  (126,[segment 23575294 5 2 0x63c600000008a000000005b3600000016ad400000059b1000000160b80000005680, segment 70320128 1 2 0x67ca000000092000000005680]),
  (127,[segment 23410683 4 2 0x1911c000000230000000016edc0000005a32000000162b80000005680, segment 25722646 1 2 0x684b000000094000000005680, segment 70320128 1 2 0x68cc000000096000000005680]),
  (128,[segment 23824913 4 3 0x64c900000019120000000238000000016edc0000005a32000000162b80000005680, segment 25898202 1 2 0x68cc000000096000000005680, segment 70320128 1 2 0x694d000000098000000005680])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb64_456 : Block grid 64 8 456 464 995 :=
  intervalBlock 64 456 b64_456 (by decide +kernel)

def b64_464 : List (ℕ × List Piece) := [
  (128,[segment 24681338 5 3 0x1952800000064c9000000090000000005b36000000166c800000058b000000015eb40000005600, segment 26058486 1 2 0x694d000000098000000005600, segment 70320128 1 2 0x69ce00000009a000000005600]),
  (130,[segment 24972156 6 3 0x65cb00000019528000000248000000016cd80000005a33000000164c4000000582f00000015cb40000005600, segment 70320128 1 2 0x2a4e00000009a000000005600]),
  (130,[segment 25231945 7 2 0x65cb000000094000000005b3600000016ad400000059b2000000162c000000057ae00000015ab00000005580, segment 70320128 1 2 0x2acf00000009c000000005580]),
  (131,[segment 25462439 8 2 0x19930000000258000000016cd80000005ab5000000168d000000059b3000000164c4000000582f00000015cb40000005580, segment 70320128 1 2 0x2b5000000009e000000005580]),
  (131,[segment 25666413 8 2 0x19b34000000260000000016cd80000005ab5000000168d000000059b3000000164c4000000582f00000015cb40000005500, segment 70320128 1 2 0x2bd10000000a0000000005500]),
  (131,[segment 25822189 8 2 0x19d38000000268000000016cd80000005ab5000000168d000000059b3000000164c4000000582f00000015cb40000005480, segment 70320128 1 2 0x2c510000000a0000000005480]),
  (131,[segment 25650994 8 1 0x270000000016cd80000005ab5000000168cc0000005931000000160bc000000572d000000158b00000005400, segment 26573302 1 2 0x2cd20000000a2000000005400, segment 70320128 1 2 0x2cd20000000a2000000005400]),
  (131,[segment 25603555 9 1 0x9e000000005b3600000016ad40000005a34000000166cc0000005931000000160bc000000572d000000158b00000005380, segment 26476350 1 2 0x2d530000000a4000000005380, segment 70320128 1 2 0x2d530000000a4000000005380])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb64_464 : Block grid 64 8 464 472 1043 :=
  intervalBlock 64 464 b64_464 (by decide +kernel)

def b64_472 : List (ℕ × List Piece) := [
  (132,[segment 25534704 9 1 0xa0000000005b3600000016ad40000005a34000000166c800000058b000000015eb800000056ad000000158b00000005380, segment 26363868 1 2 0x2dd40000000a6000000005380, segment 70320128 1 2 0x2dd40000000a6000000005380]),
  (131,[segment 25447683 10 1 0x280000000016cd80000005ab5000000168d000000059b3000000164c4000000582f00000015cb800000056ad000000158b00000005300, segment 70320128 1 2 0x2dd40000000a6000000005300]),
  (130,[segment 25229308 10 1 0x288000000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c000000057ae00000015ab40000005200, segment 26095328 1 2 0x2e550000000a8000000005200, segment 70320128 1 2 0x2e550000000a8000000005280]),
  (130,[segment 25106341 11 1 0xa4000000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160bc000000572e00000015ab40000005180, segment 25936702 1 2 0x2ed50000000a8000000005180, segment 70320128 1 2 0x2ed60000000aa000000005200]),
  (130,[segment 24822314 10 1 0x298000000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c000000057ae00000015ab40000005100, segment 25749854 1 2 0x2ed60000000aa000000005180, segment 70320128 1 2 0x2f560000000aa000000005200]),
  (130,[segment 24675160 13 1 0xa6000000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb800000056ad000000158b00000005080, segment 25572706 1 2 0x2f560000000aa000000005100, segment 70320128 1 2 0x2f570000000ac000000005180]),
  (130,[segment 24507936 13 1 0xa8000000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb800000056ad000000158b00000005000, segment 25363218 1 2 0x2fd70000000ac000000005080, segment 70320128 1 2 0x2fd70000000ac000000005100]),
  (129,[segment 24132375 12 1 0x2a80000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160bc000000572e00000015ab40000004f00, segment 25125439 1 2 0x2fd80000000ae000000005000, segment 70320128 1 2 0x2fd80000000ae000000005080])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb64_472 : Block grid 64 8 472 480 1042 :=
  intervalBlock 64 472 b64_472 (by decide +kernel)

def b64_480 : List (ℕ × List Piece) := [
  (129,[segment 23901132 14 1 0x2a80000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb800000056ad000000158b00000004e80, segment 24887232 1 2 0x30580000000ae000000004f80, segment 70320128 1 2 0x30580000000ae000000005000]),
  (128,[segment 23653803 13 1 0xac000000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb800000056ad000000158b00000004e00, segment 24618791 1 2 0x30580000000ae000000004f00, segment 70320128 1 2 0x30590000000b0000000004f80]),
  (128,[segment 23414859 14 1 0x2b8000000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc000000572e00000015ab4000000562c000000156ac0000004d00, segment 24327802 1 2 0x30d90000000b0000000004e80, segment 70320128 1 2 0x30d90000000b0000000004f00]),
  (127,[segment 23042146 14 1 0x2b80000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb800000056ad000000158b00000004c80, segment 24015268 1 2 0x30d90000000b0000000004e00, segment 70320128 1 2 0x30d90000000b0000000004e80]),
  (128,[segment 22696067 16 1 0x2c00000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb800000056ad000000158b000000055ab000000154a80000004b80, segment 23679386 1 3 0xc78800000030da0000000b2000000004d80, segment 70320128 1 2 0x315a0000000b2000000004e00]),
  (126,[segment 22335226 16 1 0x2c002a99df474e8aa677d1cb900000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc000000572e00000015ab4000000562c000000156ac0000004a80, segment 23306366 1 2 0x315a0000000b2000000004d00, segment 70320128 1 2 0x315a0000000b2000000004d80]),
  (127,[segment 22430120 17 1 0xb200ab20d41e3c2ac835076ecab20d41d3a2ac835072e4ab20d41c382ac83506edc0000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb800000056ad000000158b00000004a00, segment 22924063 1 3 0xc98c000000315b0000000b4000000004c80, segment 70320128 1 2 0x31db0000000b4000000004d00]),
  (125,[segment 22295383 17 1 0xb200aa19ab9f3e2a866ae7af4aa19ab9e3c2a866ae76ecaa19ab9d3a2a866ae72e4aa19ab9c382a866ae6edcaa19ab9b362a866ae6ad4aa19ab9a34000000166cc0000005932000000162c4000000583000000015ebc0000004900, segment 22747361 1 2 0x31db0000000b4000000004c00, segment 70320128 1 2 0x31db0000000b4000000004c80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb64_480 : Block grid 64 8 480 488 1018 :=
  intervalBlock 64 480 b64_480 (by decide +kernel)

def b64_488 : List (ℕ × List Piece) := [
  (124,[segment 21951481 18 1 0x2c8029de7f28100a779fc9fbf29de7f27cf8a779fc9ebd29de7f278f0a779fc9dbb29de7f274e8a779fc9cb929de7f270e0a779fc9bb729de7f26cd8a779fc9ab529de7f268d0a779fc99b3000000164c800000058b1000000160c00000004800, segment 22928932 1 2 0x31db0000000b4000000004b80, segment 70320128 1 2 0x31db0000000b4000000004c00]),
  (125,[segment 21527269 14 1 0x2d00290f5ca8508a43d72a0c1290f5ca8100a43d729fbe290f5ca7af0a43d729dba290f5ca72e0a43d729bb6290f5ca6ad0a43d7299b3290f5ca64c8a43d7298b1000000160c00000004700, segment 23065016 1 3 0xcb9000000031dc0000000b6000000004b00, segment 70320128 1 2 0x325c0000000b6000000004b80]),
  (123,[segment 21118823 12 1 0x2d002847ece8910a11fb3a1c32847ece8508a11fb3a0c02847ece7ef8a11fb39ebb2847ece74e0a11fb39bb62847ece6ad0a11fb399b22847ece62c40000004580, segment 23195779 1 2 0x325c0000000b6000000004a80, segment 70320128 1 2 0x325c0000000b6000000004b00]),
  (124,[segment 21241535 14 1 0x2d802883d7e8910a20f5fa1c32883d7e8504a20f5fa03f2883d7e7cf4a20f5f9e3a2883d7e72e0a20f5f9bb62883d7e6ad0a20f5f99b22883d7e62c4a20f5f98302883d7e5ebc0000004480, segment 23309328 1 3 0xcd94000000325c0000000b6000000004a00, segment 70320128 1 2 0x32dc0000000b6000000004a80]),
  (123,[segment 20963934 13 1 0xb6009ff12f22c527fc4bc89109ff12f21c227fc4bc82fc9ff12f1f3c27fc4bc76e49ff12f1c3627fc4bc6ad09ff12f19b227fc4bc62c09ff12f17af27fc4bc5cb80000004300, segment 23401791 1 3 0xcd94000000325c0000000b6000000004980, segment 70320128 1 2 0x32dc0000000b6000000004a00]),
  (122,[segment 19222908 9 1 0xb60492a8be244724aa2f88d1092a8be21bf24aa2f87ce892a8be1cb524aa2f868c492a8be182e24aa2f85ab092a8be15aa, segment 23436718 2 4 0xcd9800000032e50000000c9740000002e002cb3b5c74e80000004880, segment 70320128 1 2 0x32dd0000000b8000000004980]),
  (120,[segment 19759185 10 1 0x2d8125b00a2912096c028a3c625b00a28b0c96c028a13f25b00a27cec96c0289d3725b00a26ccc96c028993025b00a25eb896c02896ac, segment 23493058 1 3 0xcd94000000325d0000000b8000000004800, segment 70320128 1 2 0x335d0000000b8000000004900]),
  (118,[segment 20239920 9 1 0xb8049a6b182345269ac60890c9a6b18213f269ac607cec9a6b181d37269ac606cd09a6b1819b1269ac6060bc9a6b18172d, segment 23479514 1 2 0x32dd0000000b8000000004780, segment 70320128 1 2 0x335d0000000b8000000004880])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb64_488 : Block grid 64 8 488 496 979 :=
  intervalBlock 64 488 b64_488 (by decide +kernel)

def b64_496 : List (ℕ × List Piece) := [
  (119,[segment 20163917 11 1 0xb80899d6a6a3c72675a9a8d1499d6a6a2432675a9a84fc99d6a69f3b2675a9a74dc99d6a69b342675a9a66c499d6a6982f2675a9a5cb499d6a6962c, segment 23364556 1 3 0xcf9800000032dd0000000b8000000004700, segment 70320128 1 2 0x335d0000000b8000000004800]),
  (118,[segment 20118584 10 1 0x2e02265f8708f1c997e1c2345265f8708908997e1c20bf265f8707cec997e1c1d37265f8706cd0997e1c19b1265f87060bc997e1c172d, segment 23234424 1 3 0xcf9800000032dd0000000b8000000004680, segment 70320128 1 2 0x335d0000000b8000000004700]),
  (117,[segment 20020375 10 1 0x2e03262f92e8f1c98be4ba345262f92e890898be4ba0bf262f92e7cec98be4b9d37262f92e6cd098be4b99b1262f92e60bc98be4b972d, segment 23090608 1 3 0xcf9800000032dd0000000b8000000004600, segment 70320128 1 2 0x335d0000000b8000000004680]),
  (115,[segment 20161903 10 1 0x2e032674ade8d1899d2b7a2c42674ade870499d2b7a03e2674ade7aec99d2b79d382674ade6ed499d2b79a322674ade62c099d2b797ae, segment 22906806 1 3 0xcf9800000032dd0000000b8000000004500, segment 70320128 1 2 0x335d0000000b8000000004600]),
  (114,[segment 20200685 12 1 0x2e0426879da8d189a1e76a2c526879da890c9a1e76a14126879da80f89a1e769ebb26879da74e09a1e769bb526879da68cc9a1e76993126879da60bc9a1e76972e, segment 22769420 1 3 0xcf9800000032dd0000000b8000000004480, segment 70320128 1 2 0x335d0000000b8000000004500]),
  (113,[segment 20051207 12 1 0x2e05263ea0e8d1898fa83a2c5263ea0e890c98fa83a141263ea0e80f898fa839ebb263ea0e74e098fa839bb5263ea0e68cc98fa839931263ea0e60bc98fa83972e, segment 22582417 1 3 0xcf9800000032dd0000000b8000000004400, segment 70320128 1 2 0x335d0000000b8000000004480]),
  (111,[segment 19935445 11 1 0xb81898186aa2c526061aa890c98186aa14126061aa80f898186a9ebb26061aa74e098186a9bb526061aa68cc98186a993126061aa60bc98186a972e, segment 22381924 1 3 0xcf9800000032dd0000000b8000000004300, segment 70320128 1 2 0x335d0000000b8000000004380]),
  (110,[segment 19709358 11 1 0xb81c965ed723462597b5c8b14965ed722432597b5c8504965ed7203e2597b5c7aec965ed71d382597b5c6ed4965ed71a332597b5c64c4965ed7182f, segment 22170657 1 3 0xcf9800000032dd0000000b8000000004280, segment 70320128 1 2 0x335d0000000b8000000004300])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb64_496 : Block grid 64 8 496 504 917 :=
  intervalBlock 64 496 b64_496 (by decide +kernel)

def b64_504 : List (ℕ × List Piece) := [
  (108,[segment 19781604 12 1 0x2e0825bafc88b1496ebf2224425bafc8870896ebf220c025bafc87ef496ebf21e3a25bafc872dc96ebf21b3525bafc868cc96ebf2193125bafc860c096ebf217af, segment 21947403 1 3 0xcf9800000032dd0000000b8000000004180, segment 70320128 1 2 0x335d0000000b8000000004200]),
  (105,[segment 19513798 9 1 0xb82494e0e32243253838c850494e0e3203f253838c7cf094e0e31db9253838c70d894e0e31ab4253838c66c894e0e318b0, segment 21711709 1 2 0x32dd0000000b8000000004100, segment 70320128 1 2 0x335d0000000b8000000004100]),
  (102,[segment 19226583 8 1 0x2e0b24abfae870892afeba0bf24abfae7cf092afeb9db924abfae70d892afeb9ab424abfae66c892afeb98b0, segment 21463730 0 2 0xcb740000002e00, segment 21469850 0 2 0xcd740000002e00, segment 70320128 0 2 0xcd740000002e00]),
  (102,[segment 19225963 11 1 0xb83092aeb5a2c524abad6891092aeb5a1c224abad6830092aeb59fbe24abad67aec92aeb59d3824abad66ed892aeb59ab424abad666c892aeb598b1, segment 21203064 0 2 0xcb740000002e00, segment 70320128 0 2 0xcd740000002e00]),
  (102,[segment 18977302 13 1 0xb83490c90b22c5243242c891090c90b21c3243242c850490c90b203f243242c7cf490c90b1e3a243242c72e090c90b1bb6243242c6ad090c90b19b2243242c62c490c90b1830, segment 20929678 0 3 0x33e60000000cb740000002e02, segment 70320128 0 2 0xcd740000002e01]),
  (97,[segment 18716645 11 1 0xb63c8ecbf2a2c523b2fca89108ecbf2a1c323b2fca85048ecbf2a03f23b2fca7cf48ecbf29e3a23b2fca72e08ecbf29bb623b2fca6ad08ecbf299b2, segment 20644784 0 3 0x32dd0000000b8580000000a85, segment 70320128 0 3 0x32dd0000000b8400000000784]),
  (93,[segment 18530417 10 1 0x2d9123580e289108d6038a1c323580e285048d6038a03f23580e27cf48d60389e3b23580e274e48d60389c3723580e26cd48d60389a33, segment 20343038 0 3 0x325c0000000b6480000000888, segment 70320128 0 3 0x335f0000000bcdc0000001b09]),
  (92,[segment 18781735 13 1 0xb6488f4b13a1c323d2c4e85088f4b13a0c123d2c4e81008f4b139fbe23d2c4e7af08f4b139dba23d2c4e72e08f4b139bb623d2c4e6ad48f4b139a3423d2c4e66cc8f4b139932, segment 70320128 0 4 0xcd94000000325c0000000b6700000000d8b])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb64_504 : Block grid 64 8 504 512 801 :=
  intervalBlock 64 504 b64_504 (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem band64 : Block grid 64 8 0 512 30458 :=
  (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb64_000 cb64_008) (EHP.Certificates.SexticBands.join cb64_016 cb64_024)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb64_032 cb64_040) (EHP.Certificates.SexticBands.join cb64_048 cb64_056))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb64_064 cb64_072) (EHP.Certificates.SexticBands.join cb64_080 cb64_088)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb64_096 cb64_104) (EHP.Certificates.SexticBands.join cb64_112 cb64_120)))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb64_128 cb64_136) (EHP.Certificates.SexticBands.join cb64_144 cb64_152)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb64_160 cb64_168) (EHP.Certificates.SexticBands.join cb64_176 cb64_184))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb64_192 cb64_200) (EHP.Certificates.SexticBands.join cb64_208 cb64_216)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb64_224 cb64_232) (EHP.Certificates.SexticBands.join cb64_240 cb64_248))))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb64_256 cb64_264) (EHP.Certificates.SexticBands.join cb64_272 cb64_280)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb64_288 cb64_296) (EHP.Certificates.SexticBands.join cb64_304 cb64_312))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb64_320 cb64_328) (EHP.Certificates.SexticBands.join cb64_336 cb64_344)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb64_352 cb64_360) (EHP.Certificates.SexticBands.join cb64_368 cb64_376)))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb64_384 cb64_392) (EHP.Certificates.SexticBands.join cb64_400 cb64_408)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb64_416 cb64_424) (EHP.Certificates.SexticBands.join cb64_432 cb64_440))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb64_448 cb64_456) (EHP.Certificates.SexticBands.join cb64_464 cb64_472)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb64_480 cb64_488) (EHP.Certificates.SexticBands.join cb64_496 cb64_504))))))

def b72_000 : List (ℕ × List Piece) := [
  (84,[segment 16870352 10 1 0x2c96202d7a0870c80b5e82142202d7a0830480b5e8203f202d7a07cf480b5e81e3b202d7a074e480b5e81c37202d7a06cd480b5e81a34, segment 18180371 0 2 0xc5680000002c8f, segment 70320128 0 2 0xc5680000002c8f]),
  (99,[segment 16538261 15 2 0x2c9700000010c007e2d4aa1421f8b52a83047e2d4aa0401f8b52a7efc7e2d4a9f3d1f8b52a78ec7e2d4a9d391f8b52a70dc7e2d4a9b361f8b52a6ad47e2d4a9a341f8b52a66cc7e2d4a99321f8b52a62c40000004300, segment 70320128 1 4 0x32630000000c5680000002c92000000110000000004300]),
  (101,[segment 15998982 11 3 0xb264000000450a000000112007a100321c31e8400c85087a100320c11e8400c80fc7a10031f3d1e8400c78ec7a10031d391e8400c70dc7a10031b361e8400c6ad40000004480, segment 17190087 1 3 0xc3680000002c94000000118000000004480, segment 70320128 1 3 0xc5680000002c94000000118000000004480]),
  (107,[segment 15255129 13 2 0x2c1b0000001180074632ca2441d18cb2870c74632ca1411d18cb280fc74632c9f3d1d18cb278ec74632c9d391d18cb270dc74632c9b351d18cb268d074632c99b31d18cb264c80000004600, segment 70320128 1 4 0x31610000000c1640000002c16000000120000000004600]),
  (108,[segment 14285645 9 2 0x2c1d00000011c006cfda6a2c51b3f69a890c6cfda6a1411b3f69a80f86cfda69ebb1b3f69a74e06cfda69bb61b3f69a6ad00000004700, segment 16131436 1 3 0xc1640000002c18000000126000000004700, segment 70320128 1 3 0xc3640000002c17000000126000000004700]),
  (112,[segment 12752691 7 2 0x2b9e00000012000614b99a3c51852e668904614b99a03d1852e6678e4614b999c361852e666acc0000004800, segment 15311947 3 4 0x30600000000bf640000002c1a00000012a0074d2259fbf1d348967cf80000004800, segment 15600156 1 3 0xc1640000002c1900000012c000000004800, segment 70320128 1 3 0xc1640000002c1900000012c000000004800]),
  (114,[segment 12368780 7 2 0x2ba0000000124005e5dc623c617977188b085e5dc620be17977187ae85e5dc61cb717977186cd00000004900, segment 15039690 1 4 0x305f0000000bd600000002b9b000000130000000004900, segment 70320128 1 3 0xbf600000002b9a000000132000000004900]),
  (119,[segment 11435117 8 2 0xac880000004a0015cf8da9324573e36a3c415cf8da86fc573e369f3a15cf8da72d8573e369ab315cf8da64c40000004a00, segment 14459259 2 5 0x2fde0000000bb600000002b9d0000001386c0000004d0000000012c540000004a00, segment 70320128 2 3 0x2fd80000000ae700000004d8000000012e540000004a00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb72_000 : Block grid 72 8 0 8 844 :=
  intervalBlock 72 0 b72_000 (by decide +kernel)

def b72_008 : List (ℕ × List Piece) := [
  (121,[segment 11115298 8 2 0xac8c0000004b001533644911854cd9122c2153364482f454cd911e39153364470d854cd911ab4153364466c80000004b00, segment 13862103 3 5 0xbd780000002ed70000000ac7c0000004f1d0000001380069c26b9ebd0000001305c0000004b00, segment 70320128 2 3 0x2f570000000ac780000004e800000001325c0000004b00]),
  (118,[segment 11138493 7 2 0x2aa40000001300054fadea345153eb7a890454fadea03d153eb7a78e854fade9cb7153eb7a6cd40000004c00, segment 13289641 1 3 0xb95c0000002b2000000013e000000004c00, segment 70320128 1 3 0xbb5c0000002b2000000013e000000004c00]),
  (122,[segment 11746981 9 10 0x2aa600000014a9400000052240000001468c000000512200000014284000000502000000013e7c0000004f1e00000013400599f52a2441667d4a870c599f52a1421667d4a8300599f529fbe1667d4a7af0599f529dba1667d4a72e40000004d00, segment 70320128 2 3 0x2e560000000aa8800000050800000001386c0000004d00]),
  (122,[segment 11443055 10 11 0x2a2700000014c9800000052a50000001489000000051a30000001448800000050a1000000140800000004f9f00000013c780000004e0015d36de870c574db7a14215d36de8304574db7a04015d36de7efc574db79f3e15d36de7af4574db79e3c15d36de76ec0000004e00, segment 12077623 1 3 0xb9580000002aa4000000146000000004e00, segment 70320128 1 3 0xb9580000002aa4000000146000000004e00]),
  (124,[segment 10994239 10 9 0x2a290000001509c00000053250000001488c0000005121000000140800000004f9f00000013c780000004e8014f847e850853e11fa0c114f847e810053e11f9fbf14f847e7cf853e11f9ebd14f847e78f053e11f9dbb14f847e74e80000004e80, segment 70320128 2 3 0x2dd50000000a898000000528000000013e780000004e80]),
  (123,[segment 10304417 8 7 0x29aa000000152a000000053a600000014a9000000051a2000000142800000004f8013a7742870c4e9dd0a14213a774283044e9dd0a04013a77427efc4e9dd09f3e13a77427af40000004f80, segment 10828779 1 3 0xb5540000002a2800000014e000000004f80, segment 70320128 1 3 0xb5540000002a2800000014e000000004f80]),
  (123,[segment 9758083 7 6 0x29ac000000156a4000000542600000014a8c0000005121000000140004a72c1a142129cb0683044a72c1a040129cb067efc4a72c19f3e129cb067af40000005000, segment 10190012 1 3 0xb35000000029a9000000150000000005000, segment 70320128 1 3 0xb35000000029aa000000152000000005000]),
  (124,[segment 9231692 7 5 0xa4b000000055a90000001509800000052a300000014400466ea62142119ba988304466ea62040119ba987efc466ea61f3e119ba987af40000005100, segment 9550930 1 3 0xb15000000029ab000000154000000005100, segment 70320128 1 3 0xb15000000029ab000000154000000005100])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb72_008 : Block grid 72 8 8 16 977 :=
  intervalBlock 72 8 b72_008 (by decide +kernel)

def b72_016 : List (ℕ × List Piece) := [
  (124,[segment 8693495 7 5 0xa2bc000000572c000000156a000000053a40000001460042537ba1421094dee830442537ba0401094dee7efc42537b9f3e1094dee7af40000005180, segment 70320128 1 3 0xaf4c000000292c000000156000000005180]),
  (125,[segment 7996956 7 4 0x282e00000015aa800000054a600000014a003d030e21420f40c3883043d030e20400f40c387efc3d030e1f3e0f40c387af40000005280, segment 70320128 1 3 0xad4800000028ae00000015a000000005280]),
  (125,[segment 7460911 6 4 0xa0c000000057ac0000001569c00000053000e3b05e850838ec17a0c10e3b05e810038ec179fbf0e3b05e7cf80000005300, segment 70320128 1 3 0xab4800000028af00000015c000000005300]),
  (125,[segment 7104522 6 4 0x9ec800000058ad000000158a0000000538000000016ad40000005a34000000166cc0000005932000000162c40000005380, segment 70320128 1 3 0xa944000000283000000015e000000005380]),
  (127,[segment 7113926 7 4 0x2735000000168c000000057aa000000152000000005b3600000016ad40000005a34000000166cc0000005932000000162c40000005480, segment 7331594 1 3 0xa94000000027b2000000162000000005480, segment 70320128 1 3 0xa9440000002832000000162000000005480]),
  (127,[segment 7067361 7 4 0x26b600000016ac4000000582b000000154000000005b3600000016ad40000005a34000000166cc0000005932000000162c40000005500, segment 70320128 1 3 0xa74000000027b3000000164000000005500]),
  (127,[segment 7057064 7 4 0x263700000016cc800000058ac000000156000000005bb700000016cd80000005ab5000000168d000000059b3000000164c80000005580, segment 70320128 1 3 0xa53c0000002734000000166000000005580]),
  (127,[segment 7015701 6 3 0x2634000000166b4000000560000000016edc0000005b3600000016ad40000005a34000000166cc0000005600, segment 70320128 1 3 0xa33c000000273600000016a000000005600])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb72_016 : Block grid 72 8 16 24 1007 :=
  intervalBlock 72 16 b72_016 (by decide +kernel)

def b72_024 : List (ℕ × List Piece) := [
  (128,[segment 6877177 7 3 0x96d40000005a2e00000015a000000005bb700000016cd80000005ab5000000168d000000059b3000000164c80000005680, segment 70320128 1 3 0xa33800000026b700000016c000000005680]),
  (128,[segment 6657330 7 3 0x94d80000005aaf00000015c000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005700, segment 70320128 1 3 0xa134000000263800000016e000000005700]),
  (128,[segment 6493047 7 3 0x92dc0000005b3000000015e000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005780, segment 70320128 1 3 0x9f340000002639000000170000000005780]),
  (128,[segment 6127253 8 3 0x23b800000016ec40000005800000000172e40000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005800, segment 70320128 1 3 0x9d3000000025ba000000172000000005800]),
  (128,[segment 5902257 8 3 0x2339000000170c80000005880000000172e40000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005880, segment 70320128 1 3 0x9b2c000000253a000000172000000005880]),
  (127,[segment 5519511 7 3 0x8ae80000005cb3000000164000000005cb9000000170e00000005bb700000016cd80000005ab5000000168d00000005900, segment 70320128 1 3 0x972800000024bb000000174000000005900]),
  (126,[segment 5157790 7 3 0x88ec0000005d33000000164000000005d3a000000172e40000005c3800000016edc0000005b3600000016ad40000005900, segment 70320128 1 3 0x9524000000243b000000174000000005900]),
  (124,[segment 4854705 5 5 0x1870c000000214000000017ef00000005db4000000166000000005d3a000000172e40000005c3800000016edc0000005980, segment 5286390 1 2 0x23bc000000176000000005980, segment 70320128 1 2 0x23bc000000176000000005980])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb72_024 : Block grid 72 8 24 32 1017 :=
  intervalBlock 72 24 b72_024 (by decide +kernel)

def b72_032 : List (ℕ × List Piece) := [
  (126,[segment 4528784 7 5 0x1850800000060c000000017ef00000005db5000000168000000005d3a000000172e40000005c3800000016edc0000005b3600000016ad40000005a00, segment 70320128 1 3 0x911c000000233c000000176000000005a00]),
  (124,[segment 4181807 4 5 0x6142000000183000000005fbd000000178d80000005a80000000174e80000005cb9000000170e00000005a80, segment 70320128 1 2 0x22bd000000178000000005a80]),
  (123,[segment 3814557 4 5 0x60c1000000181000000005fbd000000178d80000005a80000000174e80000005cb9000000170e00000005a80, segment 4212233 1 2 0x223d000000178000000005a80, segment 70320128 1 2 0x223d000000178000000005a80]),
  (122,[segment 3126556 2 4 0x181000000005fbd000000178dc0000005b00000000170dc0000005b00, segment 3816494 1 2 0x213d000000178000000005b00, segment 70320128 1 2 0x21bd000000178000000005b00]),
  (121,[segment 3024344 2 4 0x181000000005f3d000000178dc0000005b00000000170dc0000005b00, segment 3401934 1 2 0x60bd000000178000000005b00, segment 70320128 1 2 0x213d000000178000000005b00]),
  (121,[segment 2842965 3 4 0x5fbf00000017cf40000005e3700000016c000000005cb9000000170e00000005b00, segment 70320128 1 2 0x60bd000000178000000005b00]),
  (121,[segment 2163551 2 3 0x5f3d000000178e00000005b80000000172e00000005b80, segment 70320128 1 2 0x603d000000178000000005b80]),
  (120,[segment 1706889 2 3 0x5ebd000000178e00000005b80000000172e00000005b80, segment 2116248 1 2 0x5fbc000000176000000005b80, segment 70320128 1 2 0x5fbd000000178000000005b80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb72_032 : Block grid 72 8 32 40 978 :=
  intervalBlock 72 32 b72_032 (by decide +kernel)

def b72_040 : List (ℕ × List Piece) := [
  (119,[segment 1231584 2 3 0x5e3c000000176e00000005b80000000172e00000005b80, segment 1667292 1 2 0x5f3c000000176000000005b80, segment 70320128 1 2 0x5f3c000000176000000005b80]),
  (118,[segment 1042157 3 2 0x5db800000016e000000005cb9000000170e00000005b80, segment 70320128 1 2 0x5ebb000000174000000005b80]),
  (116,[segment 529888 1 2 0x5d39000000170000000005c00, segment 70320128 1 1 0x174000000005c00]),
  (114,[segment 70320128 1 1 0x170000000005c00]),
  (114,[segment 70320128 1 1 0x170000000005c00]),
  (112,[segment 70320128 1 1 0x16e000000005b80]),
  (112,[segment 70320128 1 1 0x16e000000005b80]),
  (112,[segment 70320128 1 1 0x16e000000005b80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb72_040 : Block grid 72 8 40 48 917 :=
  intervalBlock 72 40 b72_040 (by decide +kernel)

def b72_048 : List (ℕ × List Piece) := [
  (112,[segment 70320128 1 1 0x16e000000005b80]),
  (110,[segment 70320128 1 1 0x16c000000005b00]),
  (110,[segment 70320128 1 1 0x16c000000005b00]),
  (110,[segment 70320128 1 1 0x16c000000005b00]),
  (108,[segment 31762 1 1 0x16a000000005a80, segment 70320128 1 1 0x16a000000005a80]),
  (110,[segment 388702 1 5 0x172e40000005c3800000016edc0000005b36000000168000000005a00, segment 70320128 1 2 0x5c3700000016c000000005a00]),
  (112,[segment 768010 1 6 0x5d3a000000172e40000005c3800000016edc0000005b35000000168000000005a00, segment 70320128 1 3 0x174e40000005c3700000016c000000005a00]),
  (112,[segment 1058678 1 6 0x5dbb000000174e80000005cb800000016ed80000005ab4000000166000000005980, segment 70320128 1 3 0x176e80000005cb700000016c000000005980])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb72_048 : Block grid 72 8 48 56 884 :=
  intervalBlock 72 48 b72_048 (by decide +kernel)

def b72_056 : List (ℕ × List Piece) := [
  (113,[segment 1417076 2 8 0x178f00000005dbb000000174e80000005cb9000000170dc0000005b35000000168cc000000590000000016edc0000005900, segment 70320128 1 4 0x5ebc000000176e80000005cb700000016c000000005900]),
  (113,[segment 1702801 1 8 0x5ebd000000178f00000005dbb000000174e80000005cb800000016ed80000005ab3000000164000000005900, segment 70320128 1 4 0x5ebc000000176e80000005cb600000016a000000005900]),
  (113,[segment 1959976 2 8 0x17af40000005e3c000000176ec0000005d39000000170dc0000005b35000000168c8000000588000000016edc0000005880, segment 70320128 1 4 0x5f3d000000178e80000005cb600000016a000000005880]),
  (113,[segment 2258681 2 9 0x5f3e00000017af40000005e3c000000176ec0000005d39000000170dc0000005b34000000166c4000000580000000016cd80000005800, segment 70320128 1 5 0x17ef80000005ebc000000176e40000005c35000000168000000005800]),
  (115,[segment 2372918 5 10 0x5f3e00000017af40000005e3c000000176ec0000005d3a000000172e00000005bb600000016acc000000593000000015e000000005bb700000016cd80000005ab5000000168d00000005780, segment 70320128 1 6 0x2141000000080f40000005e3b000000174e00000005bb4000000166000000005780]),
  (115,[segment 2353460 6 10 0x17cf80000005ebd000000178f00000005dbb000000174e40000005c3700000016cd40000005a32000000162bc000000570000000016edc0000005b3600000016ad40000005a34000000166cc0000005700, segment 70320128 1 5 0x86f40000005e3a000000172dc0000005b33000000164000000005700]),
  (112,[segment 2391604 4 11 0x5f3e00000017af40000005e3c000000176ec0000005d3a000000172e00000005bb600000016ad000000059b1000000160b80000005680000000170e00000005bb700000016cd80000005680, segment 2864036 1 3 0x88e40000005ab2000000162000000005680, segment 70320128 1 3 0x88e80000005b33000000164000000005680]),
  (112,[segment 2802955 1 9 0x86f00000005dbb000000172e00000005bb600000016ad000000059b2000000162bc000000572d000000158000000005600, segment 2965644 1 3 0x8ae00000005a31000000160000000005600, segment 70320128 1 3 0x8ce00000005a31000000160000000005600])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb72_056 : Block grid 72 8 56 64 906 :=
  intervalBlock 72 56 b72_056 (by decide +kernel)

def b72_064 : List (ℕ × List Piece) := [
  (118,[segment 2931140 5 9 0x8ae80000005cb800000016ed80000005ab4000000166c800000058b000000015eb800000056ac000000156000000005ab5000000168d000000059b3000000164c80000005580, segment 70320128 1 5 0x932000000023b700000016cd000000059b000000015e000000005580]),
  (117,[segment 2890866 5 9 0x8ce00000005bb600000016ad000000059b2000000162c000000057ae00000015ab000000055aa000000152000000005a34000000166cc0000005932000000162c40000005480, segment 70320128 1 5 0x9524000000243600000016acc000000592f00000015c000000005480]),
  (117,[segment 2898924 4 10 0x90dc0000005b3600000016ad000000059b2000000162c000000057ae00000015ab000000055aa000000152a40000005400000000166cc0000005932000000162c40000005400, segment 70320128 1 5 0x972800000024b4000000166c4000000582d000000158000000005400]),
  (117,[segment 3082354 4 10 0x92d40000005a34000000166c800000058b000000015eb800000056ac000000156a800000054a9000000150a0000000538005e10e48304178439204005e10e47efc0000005380, segment 70320128 1 5 0x992c0000002532000000162bc000000572c000000156000000005380]),
  (117,[segment 3726347 6 11 0x2534000000166cc0000005932000000162c000000057ae00000015ab000000055aa000000152a4000000542800000014e9c0000005280071b81683041c6e05a040071b8167efc1c6e059f3e071b8167af40000005280, segment 70320128 1 5 0x9d3000000025b1000000160b800000056ab000000154000000005280]),
  (117,[segment 4343343 6 14 0x96c800000058b1000000160c000000057af00000015cb800000056ad000000158b000000055ab000000154a800000054a9000000150a000000053a700000014c9800000052000848c5e8304212317a0400848c5e7efc2123179f3e0848c5e7af40000005200, segment 70320128 1 5 0x9f34000000263000000015eb4000000562a000000152000000005200]),
  (118,[segment 4928987 8 13 0x2631000000160c000000057af00000015cb800000056ad000000158b000000055ab000000154a800000054a9000000150a000000053a700000014c9800000051800966bb68304259aeda0400966bb67efc259aed9f3e0966bb67af4259aed9e3c0966bb676ec0000005180, segment 70320128 1 5 0xa33800000026af00000015cb000000055a9000000150000000005180]),
  (114,[segment 5288512 5 9 0x9abc000000572e00000015ab4000000562c000000156ac000000552a000000152a400000054280000001420028592021410a1648080fc2859201f3d0a1648078ec0000005080, segment 5869424 1 4 0x28ce00000009ab000000054a700000014c000000005080, segment 70320128 1 3 0xa53800000026ab00000014e000000005080])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb72_064 : Block grid 72 8 64 72 935 :=
  intervalBlock 72 64 b72_064 (by decide +kernel)

def b72_072 : List (ℕ × List Piece) := [
  (111,[segment 5544310 5 5 0x9cb800000056ad000000158b000000055ab00000013e002a4cbb21c10a932ec80f82a4cbb1ebb0a932ec74e40000004f80, segment 6543465 1 3 0xa53c000000272a00000014a000000004f80, segment 70320128 1 3 0xa73c000000272b00000014a000000004f80]),
  (111,[segment 4510411 3 2 0x272d00000013c00226965a2bd089a59678dc0000004f00, segment 7193058 1 7 0xa74c000000295000000009ea800000054a9000000150a000000053a7000000144000000004f00, segment 70320128 1 3 0xa94000000027a8000000146000000004f00]),
  (111,[segment 5113364 3 2 0x27ab0000001380027030a244009c0c287ee40000004e00, segment 7827597 1 8 0x2a540000000a74000000027a800000014e9c000000532600000014a940000005224000000140000000004e00, segment 70320128 1 3 0xab440000002827000000144000000004e00]),
  (110,[segment 5706812 4 2 0xa0a80000004d000ae28788af82b8a1e1eb80ae28786ed00000004d00, segment 8511986 1 7 0xab540000002a510000000a09800000052a50000001489000000051a300000013e000000004d00, segment 70320128 1 3 0xad440000002825000000140000000004d00]),
  (110,[segment 6300531 4 2 0xa0a00000004c800c046e68af83011b99eb80c046e66ed00000004c80, segment 9047239 1 8 0x2b560000000ab4800000028a50000001489000000051a30000001448800000050a100000013a000000004c80, segment 9222573 1 3 0xaf4800000028a300000013c000000004c80, segment 70320128 1 3 0xaf4800000028a300000013c000000004c80]),
  (107,[segment 7367192 4 2 0xa29c0000004b800e0d4308d0838350c20bc0e0d43076dc0000004b80, segment 9629591 2 4 0xb1600000002bd20000000a28c0000004d80125df2e7efc0000004b80, segment 70320128 1 3 0xb14800000028a2000000138000000004b80]),
  (105,[segment 9292495 9 2 0x292500000012a0046e567a1c311b959e850846e567a0c011b959e7ef446e5679e3a11b959e72e046e5679bb611b959e6ad40000004a80, segment 70320128 1 3 0xb14c0000002920000000132000000004a80]),
  (103,[segment 9791905 8 2 0xa48c000000498012ad342870c4ab4d0a14212ad34282fc4ab4d09f3c12ad34276e44ab4d09c3712ad3426cd40000004980, segment 11133202 1 3 0xb34c000000291f00000012e000000004980, segment 70320128 1 3 0xb54c000000291e00000012e000000004980])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb72_072 : Block grid 72 8 72 80 868 :=
  intervalBlock 72 72 b72_072 (by decide +kernel)

def b72_080 : List (ℕ × List Piece) := [
  (100,[segment 10528610 9 3 0xa6880000004891000000120005053b121c31414ec485085053b120c01414ec47ef85053b11ebb1414ec474e45053b11c371414ec46cd40000004800, segment 11758694 1 3 0xb550000000299d000000128000000004800, segment 70320128 1 3 0xb550000000299c000000128000000004800]),
  (99,[segment 11059255 10 3 0x29a000000011e3c0000004700151806e870c54601ba142151806e830454601ba03f151806e7cf454601b9e3a151806e72e054601b9bb6151806e6ad00000004700, segment 12357414 1 4 0x2e5b0000000b550000000299b000000122000000004700, segment 70320128 1 3 0xb750000000299a000000122000000004700]),
  (96,[segment 11794617 11 3 0xa878000000460c0000001160059fc5ca142167f172830459fc5ca03f167f1727cf459fc5c9e3b167f17274e459fc5c9c37167f1726cd459fc5c9a34167f17266cc0000004580, segment 12958490 1 4 0x2edc0000000b7540000002a1900000011c000000004580, segment 70320128 1 3 0xb9540000002a1800000011c000000004580]),
  (91,[segment 12375648 10 3 0x2a1c000000112240000004400179acc085085e6b3020c1179acc081005e6b301fbe179acc07af05e6b301dba179acc072e05e6b301bb6179acc06ad00000004400, segment 13546566 1 3 0xb9540000002a16000000114000000004400, segment 70320128 1 3 0xb9540000002a16000000114000000004400]),
  (83,[segment 12938722 10 2 0xaa68000000418018adbc4830462b6f1204018adbc47ef862b6f11ebc18adbc476e862b6f11cb818adbc46ed862b6f11ab418adbc466cc0000004180, segment 14102489 1 3 0xbb580000002a94000000108000000004180, segment 70320128 1 3 0xbb580000002a93000000108000000004180]),
  (77,[segment 13326814 9 1 0xaa6465acef2142196b3bc830465acef203f196b3bc7cf465acef1e3b196b3bc74e465acef1c37196b3bc6cd465acef1a33, segment 14619077 0 2 0xbb580000002a91, segment 70320128 0 2 0xbd580000002a91]),
  (79,[segment 13735445 9 1 0xaa5c68cb0aa1421a32c2a830468cb0aa03f1a32c2a7cf468cb0a9e3b1a32c2a74e468cb0a9c371a32c2a6cd468cb0a9a33, segment 15063258 0 2 0xbd5c0000002b0f, segment 70320128 0 2 0xb92c000000250e]),
  (83,[segment 14131888 10 1 0x2b151af456085086bd15820c11af456081006bd1581fbe1af45607af06bd1581dba1af456072e06bd1581bb61af45606ad06bd15819b2, segment 15500824 0 2 0xbd5c0000002b0c, segment 70320128 0 2 0xbf5c0000002b0c])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb72_080 : Block grid 72 8 80 88 708 :=
  intervalBlock 72 80 b72_080 (by decide +kernel)

def b72_088 : List (ℕ × List Piece) := [
  (87,[segment 14272974 11 1 0xac506ce4e721421b3939c83046ce4e7203f1b3939c7cf46ce4e71e3a1b3939c72dc6ce4e71b351b3939c68cc6ce4e719311b3939c60c06ce4e717af, segment 15916044 0 3 0x305f0000000bd5c0000002b0a, segment 70320128 0 2 0xbf5c0000002b09]),
  (89,[segment 14577972 10 1 0x2b121bce268870c6f389a21421bce26883046f389a203f1bce2687cf06f389a1db91bce26870d86f389a1ab41bce26866c86f389a18b0, segment 16338716 0 2 0xbf5c0000002b07, segment 70320128 0 2 0xbf5c0000002b07]),
  (93,[segment 14937025 11 1 0xae4471f5e0a1c31c7d782850871f5e0a0c01c7d7827ef471f5e09e3a1c7d78272dc71f5e09b341c7d78266c871f5e098b01c7d7825ebc71f5e0972e, segment 16730462 0 3 0x30e00000000bf600000002b85, segment 70320128 0 2 0xc1600000002b84]),
  (94,[segment 15107615 10 1 0x2b901cd0c3e870c73430fa1411cd0c3e80fc73430f9f3c1cd0c3e76e473430f9c361cd0c3e6acc73430f99311cd0c3e60bc73430f972e, segment 17106169 0 3 0x30e00000000bf600000002b84, segment 70320128 0 2 0xc1600000002b82]),
  (95,[segment 15551031 9 1 0xae3876a51ba1c31da946e850476a51ba03f1da946e7cf076a51b9db91da946e70d876a51b9ab31da946e64c476a51b982f, segment 17504623 0 2 0xc1600000002b82, segment 70320128 0 2 0xc1600000002b81]),
  (97,[segment 15671574 9 1 0xae3477908b21c31de422c850477908b203e1de422c7aec77908b1d381de422c6ed477908b1a321de422c62c077908b17ae, segment 17870390 0 2 0xc1600000002b80, segment 70320128 0 2 0xc1600000002b80]),
  (97,[segment 16082221 8 1 0x2b8c1eaca5a85047ab296a03e1eaca5a7aec7ab2969d381eaca5a6ed47ab2969a321eaca5a62c07ab29697ae, segment 18223128 0 2 0xc1640000002c00, segment 70320128 0 2 0xc3640000002c00]),
  (98,[segment 16551324 8 1 0x2c0b1f91b3883007e46ce1fbe1f91b387aec7e46ce1d381f91b386ed47e46ce1a321f91b3862c07e46ce17ae, segment 18563523 0 3 0x31610000000c1640000002c00, segment 70320128 0 2 0xc3640000002c00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb72_088 : Block grid 72 8 88 96 750 :=
  intervalBlock 72 88 b72_088 (by decide +kernel)

def b72_096 : List (ℕ × List Piece) := [
  (102,[segment 16837360 11 1 0xb02880757821c3201d5e0850880757820c0201d5e07ef88075781ebb201d5e074e08075781bb5201d5e068c880757818b0201d5e05eb880757816ad, segment 18892957 1 3 0xc58400000030590000000b0000000004100, segment 70320128 1 2 0x30d90000000b0000000004180]),
  (104,[segment 16893708 11 1 0xb02480e38621c32038e18850880e38620c02038e187ef480e3861e3a2038e1872dc80e3861b342038e1866c480e386182f2038e185cb480e386162c, segment 19210027 1 3 0xc58400000030590000000b0000000004200, segment 70320128 1 2 0x30d90000000b0000000004280]),
  (104,[segment 17231928 10 1 0x2c0820de070870c83781c214220de070830083781c1fbd20de07078e883781c1cb720de0706cd083781c19b120de07060bc83781c172d, segment 19526919 1 2 0x30d90000000b0000000004280, segment 70320128 1 2 0x30d90000000b0000000004300]),
  (105,[segment 17227383 8 1 0x2c0720dbcee8504836f3ba03e20dbcee7ae8836f3b9cb620dbcee6acc836f3b993020dbcee5eb8836f3b96ac, segment 19793433 1 2 0x30d90000000b0000000004300, segment 70320128 1 2 0x30d90000000b0000000004400]),
  (107,[segment 17528932 9 1 0xb01885bc3221c3216f0c8850485bc32203e216f0c87ae885bc321cb6216f0c86acc85bc321930216f0c85eb885bc3216ac, segment 20086156 1 2 0x30d90000000b0000000004400, segment 70320128 1 2 0x31590000000b0000000004480]),
  (108,[segment 17810502 9 1 0xb01487e22321c321f888c850487e223203e21f888c7ae887e2231cb621f888c6acc87e223193021f888c5eb887e22316ac, segment 20355035 1 2 0x30d90000000b0000000004480, segment 70320128 1 2 0x31590000000b0000000004500]),
  (109,[segment 17855678 8 1 0x2c04220e97c8500883a5f1fbd220e97c78e4883a5f1c35220e97c68c8883a5f18af220e97c5cb4883a5f162b, segment 20607901 1 2 0x30d90000000b0000000004500, segment 70320128 1 2 0x31590000000b0000000004600]),
  (111,[segment 17970631 10 1 0x2c042246b8e8910891ae3a1c32246b8e8504891ae3a03d2246b8e78e4891ae39c352246b8e68c8891ae398af2246b8e5cb4891ae3962b, segment 20850306 1 3 0xc58400000030590000000b0000000004580, segment 70320128 1 2 0x31590000000b0000000004680])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb72_096 : Block grid 72 8 96 104 850 :=
  intervalBlock 72 96 b72_096 (by decide +kernel)

def b72_104 : List (ℕ × List Piece) := [
  (112,[segment 18190481 10 1 0x2c0322b212289108ac848a1c322b212285048ac848a03d22b212278e48ac8489c3522b212268c88ac84898af22b21225cb48ac848962b, segment 21078884 1 3 0xc58400000030590000000b0000000004600, segment 70320128 1 2 0x30d90000000b0000000004700]),
  (113,[segment 18349969 11 1 0xae088bffc8a24422fff22870c8bffc8a14122fff2280f48bffc89e3922fff2270d48bffc89a3222fff2262bc8bffc8972d22fff2258ac8bffc8952a, segment 21322807 1 3 0xc58400000030590000000b0000000004680, segment 70320128 1 2 0x30d90000000b0000000004780]),
  (112,[segment 18193310 8 1 0x2b8222b373c87088acdcf20be22b373c7ae48acdcf1c3522b373c68c48acdcf182e22b373c5ab08acdcf15aa, segment 21530854 1 2 0x30590000000b0000000004700, segment 70320128 1 2 0x30d90000000b0000000004800]),
  (114,[segment 18212681 8 1 0x2b8122bce9287048af3a4a03d22bce9278e08af3a49bb422bce9266c08af3a497ad22bce9258ac8af3a49529, segment 21679618 1 3 0xc38400000030590000000b0000000004780, segment 70320128 1 2 0x30d90000000b0000000004900]),
  (114,[segment 18553112 9 1 0xae048d8c8c2244236323087048d8c8c203d236323078e48d8c8c1c35236323068c48d8c8c182e23632305ab08d8c8c15aa, segment 21860348 1 2 0x30590000000b0000000004800, segment 70320128 1 2 0x30d90000000b0000000004980]),
  (116,[segment 18815329 12 1 0x2b8123e32c2870c8f8cb0a14023e32c27ef08f8cb09db823e32c26ed08f8cb099b123e32c260b88f8cb096ac23e32c256a800000054a9000000150a000000053a7, segment 21958941 1 3 0xc3800000002fd80000000ae000000004880, segment 70320128 1 2 0x30d90000000b0000000004a00]),
  (117,[segment 18684040 11 1 0xac048e8c4421c223a311082fc8e8c441f3b23a311074dc8e8c441b3323a311064c08e8c4417ad000000158ac00000055290000001509c0000005325, segment 21968693 2 3 0x30600000000bf600000002b8029e6e6a70e00000004900, segment 70320128 1 2 0x30580000000ae000000004a80]),
  (119,[segment 20506077 19 1 0xac009c72ee9fbf271cbba7cf89c72ee9ebd271cbba78ec9c72ee9d39271cbba70dc9c72ee9b35271cbba68cc9c72ee9931000000160c000000057af00000015cb800000056ad000000158b000000055ab000000154a800000054a9000000150a00000004380, segment 22009812 1 3 0xc3800000002fd80000000ae000000004a00, segment 70320128 1 2 0x30580000000ae000000004a80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb72_104 : Block grid 72 8 104 112 917 :=
  intervalBlock 72 104 b72_104 (by decide +kernel)

def b72_112 : List (ℕ × List Piece) := [
  (119,[segment 21153122 22 1 0x2b002858ac47af4a162b11e3c2858ac476eca162b11d3a2858ac472e4a162b11c382858ac46edca162b11b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc000000572e00000015ab4000000562c000000156ac000000552a000000152a40000004500, segment 70320128 1 2 0x2fd80000000ae000000004b00]),
  (120,[segment 21347012 21 1 0xaa00a2dd621dbb28b758874e8a2dd621cb928b758870e0a2dd621bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb800000056ad000000158b000000055ab000000154a800000054a9000000150a00000004680, segment 22399689 1 2 0x2fd70000000ac000000004b80, segment 70320128 1 2 0x2fd70000000ac000000004b80]),
  (122,[segment 21602921 21 1 0xaa00a4d1349d3a29344d272e4a4d1349c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc000000572e00000015ab4000000562c000000156ac000000552a000000152a4000000542800000014e9c0000004780, segment 22832310 1 3 0xc17c0000002f570000000ac000000004c00, segment 70320128 1 2 0x2fd70000000ac000000004c80]),
  (120,[segment 21635554 12 1 0x2a0029443c472e40000005c3800000016edc0000005b3600000016ad400000059b2000000162c000000057ae00000015ab000000055aa000000152a00000004880, segment 23216859 1 2 0x2f570000000ac000000004c00, segment 70320128 1 2 0x2fd70000000ac000000004d00]),
  (122,[segment 22137356 13 1 0xa8000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005931000000160bc000000572d000000158ac0000005529000000150a00000004980, segment 23624783 1 2 0x2f560000000aa000000004d00, segment 70320128 1 2 0x2f560000000aa000000004d80]),
  (122,[segment 22499276 12 1 0x298000000016edc0000005b3600000016ad40000005a34000000166cc0000005931000000160bc000000572d000000158ac0000005529000000150a00000004a80, segment 23995516 1 2 0x2ed60000000aa000000004d80, segment 70320128 1 2 0x2f560000000aa000000004e00]),
  (123,[segment 23095932 12 1 0x298000000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c000000057ae00000015ab000000055aa000000152a40000004b80, segment 24346517 1 2 0x2ed50000000a8000000004e00, segment 70320128 1 2 0x2ed60000000aa000000004e80]),
  (123,[segment 23415737 11 1 0xa4000000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b000000015eb800000056ac000000156a80000004c80, segment 24691058 1 2 0x2e550000000a8000000004e80, segment 70320128 1 2 0x2ed50000000a8000000004f00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb72_112 : Block grid 72 8 112 120 971 :=
  intervalBlock 72 112 b72_112 (by decide +kernel)

def b72_120 : List (ℕ × List Piece) := [
  (124,[segment 23952739 12 1 0x290000000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160bc000000572d000000158ac000000552a000000152a40000004d00, segment 25009684 1 2 0x2e550000000a8000000004f00, segment 70320128 1 2 0x2e550000000a8000000004f80]),
  (124,[segment 24223567 11 1 0xa2000000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000582f00000015cb4000000562b000000154a80000004e00, segment 25303479 1 2 0x2dd40000000a6000000004f80, segment 70320128 1 2 0x2e540000000a6000000005000]),
  (124,[segment 24498118 10 1 0x280000000016cd80000005ab5000000168d000000059b3000000164c800000058b000000015eb800000056ac000000156a80000004e80, segment 25599512 1 2 0x2dd40000000a6000000004f80, segment 70320128 1 2 0x2dd40000000a6000000005000]),
  (124,[segment 24718313 9 1 0xa0000000005ab5000000168d000000059b3000000164c800000058b000000015eb800000056ac000000156a80000004f00, segment 25866109 1 2 0x2d530000000a4000000005000, segment 70320128 1 2 0x2dd30000000a4000000005080]),
  (125,[segment 25224208 10 1 0x278000000016ad40000005a34000000166cc0000005932000000162c4000000582f00000015cb4000000562b000000154a80000005000, segment 26126485 1 2 0x2d530000000a4000000005080, segment 70320128 1 2 0x2d530000000a4000000005100]),
  (125,[segment 25413616 10 1 0x270000000016ad40000005a34000000166cc0000005932000000162c4000000582f00000015cb4000000562b000000154a80000005080, segment 26373859 1 2 0x2cd20000000a2000000005100, segment 70320128 1 2 0x2cd20000000a2000000005180]),
  (125,[segment 25657846 9 1 0x9c000000005a34000000166cc0000005932000000162c4000000582f00000015cb4000000562b000000154a80000005100, segment 26607183 1 2 0x2c510000000a0000000005180, segment 70320128 1 2 0x2cd20000000a2000000005200]),
  (125,[segment 26041277 10 1 0x2680000000168d000000059b3000000164c800000058b1000000160c000000057ae00000015ab000000055ab000000154a80000005180, segment 26829988 1 2 0x2c510000000a0000000005180, segment 70320128 1 2 0x2c510000000a0000000005200])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb72_120 : Block grid 72 8 120 128 996 :=
  intervalBlock 72 120 b72_120 (by decide +kernel)

def b72_128 : List (ℕ × List Piece) := [
  (125,[segment 25937567 8 1 0x2600000000168d000000059b3000000164c800000058b000000015eb800000056ac000000156a80000005200, segment 26923623 1 2 0x2bd000000009e000000005200, segment 70320128 1 2 0x2bd000000009e000000005280]),
  (125,[segment 26005764 8 1 0x2580000000168d000000059b3000000164c800000058b000000015eb800000056ac000000156a80000005280, segment 26965436 1 2 0x2b4f00000009c000000005280, segment 70320128 1 2 0x2b5000000009e000000005280]),
  (125,[segment 26241110 9 2 0x65cb0000000940000000059b3000000164c800000058b1000000160c000000057ae00000015ab000000055ab000000154a80000005300, segment 26981158 1 2 0x2acf00000009c000000005300, segment 70320128 1 2 0x2acf00000009c000000005300]),
  (124,[segment 26153530 9 2 0x654a0000000920000000059b3000000164c800000058b1000000160c000000057af00000015cb4000000562b000000154a80000005300, segment 70320128 1 2 0x2a4e00000009a000000005300]),
  (124,[segment 26039741 8 2 0x193240000002400000000166cc0000005932000000162c4000000583000000015eb800000056ac000000156a80000005380, segment 26969030 1 2 0x29cd000000098000000005380, segment 70320128 1 2 0x29cd000000098000000005380]),
  (124,[segment 25897389 8 2 0x191200000002380000000166cc0000005932000000162c4000000583000000015eb800000056ac000000156a80000005400, segment 26944780 1 2 0x294c000000096000000005400, segment 70320128 1 2 0x694d000000098000000005400]),
  (123,[segment 26099915 8 3 0x644800000018f1c0000002300000000164c800000058b1000000160c000000057af00000015cb4000000562b000000154a80000005400, segment 26912200 1 2 0x28cb000000094000000005400, segment 70320128 1 2 0x68cc000000096000000005400]),
  (122,[segment 25513942 5 3 0x18f1c000000634600000008a0000000058b000000015eb800000056ac000000156a80000005480, segment 26865981 1 2 0x67ca000000092000000005480, segment 70320128 1 2 0x284b000000094000000005480])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb72_128 : Block grid 72 8 128 136 992 :=
  intervalBlock 72 128 b72_128 (by decide +kernel)

def b72_136 : List (ℕ × List Piece) := [
  (121,[segment 25263135 5 3 0x18d1800000062c50000000880000000059b3000000160bc000000572d000000158a80000005480, segment 26802318 1 2 0x6749000000090000000005480, segment 70320128 1 2 0x27ca000000092000000005480]),
  (121,[segment 24967584 5 2 0x62c40000000860000000059b3000000162c000000057ae00000015aac0000005500, segment 70320128 1 2 0x66c800000008e000000005500]),
  (120,[segment 24621127 5 2 0x62430000000840000000059b3000000162c000000057ae00000015aac0000005500, segment 70320128 1 2 0x264700000008c000000005500]),
  (118,[segment 24211882 4 2 0x187080000002080000000166cc000000582e00000015aac0000005500, segment 26522164 1 2 0x654600000008a000000005500, segment 70320128 1 2 0x65c700000008c000000005500]),
  (119,[segment 22938159 4 2 0x185040000002000000000166c800000058b000000015eb00000005580, segment 26412290 1 3 0x1952800000064c5000000088000000005580, segment 70320128 1 2 0x654600000008a000000005580]),
  (117,[segment 23170829 4 2 0x183000000001f80000000166cc00000058b000000015eb00000005580, segment 26282318 1 2 0x6444000000086000000005580, segment 70320128 1 2 0x6445000000088000000005580]),
  (115,[segment 22507177 3 3 0x181000000005fbf00000007c0000000058b000000015eb00000005580, segment 26130710 1 2 0x6343000000084000000005580, segment 70320128 1 2 0x63c4000000086000000005580]),
  (114,[segment 21725009 3 3 0x17efc0000005f3d0000000780000000058b000000015eb00000005580, segment 25952713 1 2 0x62c1000000080000000005580, segment 70320128 1 2 0x6342000000082000000005580])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb72_136 : Block grid 72 8 136 144 945 :=
  intervalBlock 72 136 b72_136 (by decide +kernel)

def b72_144 : List (ℕ × List Piece) := [
  (112,[segment 21903527 3 3 0x17cf80000005ebc00000007600000000582f00000015cb00000005580, segment 25737851 1 2 0x61c000000007e000000005580, segment 70320128 1 2 0x6241000000180000000005580]),
  (111,[segment 19694448 3 2 0x5e3b0000000740000000058b000000015eb00000005580, segment 25102064 1 3 0x1850800000060be00000007a000000005580, segment 70320128 1 2 0x61c000000017e000000005580]),
  (110,[segment 19791823 3 2 0x5dba0000000720000000058b000000015eb00000005580, segment 25134503 1 3 0x18304000000603d000000078000000005580, segment 70320128 1 2 0x60bf00000017c000000005580]),
  (107,[segment 19851384 3 2 0x5cb800000006e00000000582f00000015cac0000005500, segment 24698582 1 2 0x5fbc000000176000000005500, segment 70320128 1 2 0x603e00000017a000000005500]),
  (105,[segment 19875605 3 2 0x5c3700000006c0000000057ae00000015aac0000005500, segment 24714790 1 2 0x5ebb000000174000000005500, segment 70320128 1 2 0x5fbd000000178000000005500]),
  (102,[segment 18301503 2 2 0x16ed80000001a8000000015aa80000005480, segment 24165458 1 2 0x5db9000000170000000005480, segment 24668923 1 1 0x176000000005480, segment 70320128 1 1 0x176000000005480]),
  (101,[segment 18163170 3 2 0x5ab400000006600000000572d000000158a80000005480, segment 24167055 1 2 0x5d3800000016e000000005480, segment 70320128 1 2 0x5dba000000172000000005480]),
  (98,[segment 19646487 2 3 0x5ab5000000168cc0000001900000000156a40000005400, segment 24125170 1 2 0x5cb700000016c000000005400, segment 70320128 1 1 0x170000000005400])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb72_144 : Block grid 72 8 144 152 846 :=
  intervalBlock 72 144 b72_144 (by decide +kernel)

def b72_152 : List (ℕ × List Piece) := [
  (97,[segment 17637068 3 3 0x166cc00000059310000000600000000056ad000000156a40000005400, segment 23371152 1 2 0x5bb5000000168000000005400, segment 70320128 1 1 0x16e000000005400]),
  (94,[segment 17211008 2 3 0x5932000000162c00000001780000000154a00000005380, segment 22213049 1 2 0x5ab4000000166000000005380, segment 23299864 1 1 0x16a000000005380, segment 70320128 1 1 0x16a000000005380]),
  (91,[segment 16631850 2 3 0x583000000015eb800000016800000001529c0000005300, segment 23188637 1 2 0x59b2000000162000000005300, segment 70320128 1 1 0x168000000005300]),
  (88,[segment 15851665 2 2 0x15cb40000001600000000150980000005280, segment 23031041 1 2 0x58b000000015e000000005280, segment 70320128 1 1 0x164000000005280]),
  (86,[segment 17351053 3 3 0x15ab4000000562b00000005400000000542800000014c940000005200, segment 22809959 1 2 0x582f00000015c000000005200, segment 70320128 1 1 0x160000000005200]),
  (83,[segment 16251029 3 2 0x55aa0000000520000000053a700000014a900000005180, segment 22487341 1 2 0x572d000000158000000005180, segment 70320128 1 1 0x15c000000005180]),
  (79,[segment 14717273 2 2 0x152a000000013800000001488c0000005100, segment 21992138 1 2 0x562c000000154000000005100, segment 70320128 1 1 0x158000000005100]),
  (75,[segment 12537959 2 1 0x1280000000148880000005080, segment 18822254 1 1 0x150000000005080, segment 21193501 1 1 0x152000000005080, segment 70320128 1 1 0x154000000005080])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb72_152 : Block grid 72 8 152 160 693 :=
  intervalBlock 72 152 b72_152 (by decide +kernel)

def b72_160 : List (ℕ × List Piece) := [
  (72,[segment 16961881 2 2 0x14a940000001200000000142800000004f80, segment 70320128 1 1 0x14e000000004f80]),
  (68,[segment 14078108 2 1 0x11000000001407c0000004f00, segment 20794833 1 1 0x148000000004f00, segment 70320128 1 1 0x14c000000004f00]),
  (64,[segment 14270844 2 1 0x100000000013c740000004e00, segment 21452196 1 1 0x144000000004e00, segment 70320128 1 1 0x146000000004e00]),
  (60,[segment 18270119 2 2 0x13e7c0000000f00000000138700000004d00, segment 70320128 1 1 0x140000000004d00]),
  (55,[segment 17395442 2 2 0x138700000000d80000000134680000004c00, segment 70320128 1 1 0x13a000000004c00]),
  (50,[segment 14763683 2 1 0xc80000000130600000004b00, segment 70320128 1 1 0x134000000004b00]),
  (44,[segment 15772353 2 1 0xb0000000012a540000004980, segment 21434843 1 1 0x12e000000004980, segment 70320128 1 1 0x12e000000004980]),
  (37,[segment 20259778 1 1 0x26000000004800, segment 70320128 1 1 0x126000000004800])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb72_160 : Block grid 72 8 160 168 450 :=
  intervalBlock 72 160 b72_160 (by decide +kernel)

def b72_168 : List (ℕ × List Piece) := [
  (30,[segment 11423367 2 1 0x70000000011c380000004680, segment 70320128 1 1 0x1e000000004680]),
  (18,[segment 70320128 1 1 0x12000000004380]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb72_168 : Block grid 72 8 168 176 48 :=
  intervalBlock 72 168 b72_168 (by decide +kernel)

def b72_176 : List (ℕ × List Piece) := [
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
theorem cb72_176 : Block grid 72 8 176 184 0 :=
  intervalBlock 72 176 b72_176 (by decide +kernel)

def b72_184 : List (ℕ × List Piece) := [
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
theorem cb72_184 : Block grid 72 8 184 192 0 :=
  intervalBlock 72 184 b72_184 (by decide +kernel)

def b72_192 : List (ℕ × List Piece) := [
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
theorem cb72_192 : Block grid 72 8 192 200 0 :=
  intervalBlock 72 192 b72_192 (by decide +kernel)

def b72_200 : List (ℕ × List Piece) := [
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
theorem cb72_200 : Block grid 72 8 200 208 0 :=
  intervalBlock 72 200 b72_200 (by decide +kernel)

def b72_208 : List (ℕ × List Piece) := [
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
theorem cb72_208 : Block grid 72 8 208 216 0 :=
  intervalBlock 72 208 b72_208 (by decide +kernel)

def b72_216 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (11,[segment 260850 2 1 0xd94007f5e4305c01fd790b16, segment 70320128 0 1 0xe12]),
  (17,[segment 691491 2 1 0xe910151a4632640546918c16, segment 70320128 0 1 0xf0e]),
  (21,[segment 1059002 2 1 0xf0f0205174326008145d0b95, segment 1261201 0 2 0x40800000000f8c, segment 70320128 0 1 0xf8b])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb72_216 : Block grid 72 8 216 224 49 :=
  intervalBlock 72 216 b72_216 (by decide +kernel)

def b72_224 : List (ℕ × List Piece) := [
  (25,[segment 1473183 2 1 0xf8d02cf53e32580b3d4f8a94, segment 1734648 0 2 0x44840000001009, segment 70320128 0 2 0x4484000000100a]),
  (28,[segment 1905461 3 1 0x402c0e899a8d1a03a266a30580e899a8a94, segment 2186541 0 2 0x44840000001007, segment 70320128 0 2 0x44540000000a06]),
  (30,[segment 2129250 2 1 0x100a040fac43460103eb10b94, segment 2623135 0 2 0x44540000000a05, segment 70320128 0 2 0x44380000000684]),
  (33,[segment 2676325 4 1 0x1008051acca3468146b328c98051acca2e54146b328a13, segment 70320128 0 2 0x46540000000a03]),
  (35,[segment 3028007 4 1 0x108705c684e3468171a138c9805c684e2e54171a138a13, segment 3463492 0 2 0x48880000001082, segment 70320128 0 2 0x48880000001081]),
  (36,[segment 3352657 4 1 0x108606650a234681994288c9806650a22e541994288a13, segment 3841823 0 2 0x48880000001081, segment 70320128 0 2 0x48880000001080]),
  (34,[segment 3853093 3 1 0x42141d65928c99075964a2e581d65928a94, segment 4218834 0 1 0x1080, segment 70320128 0 1 0x1080]),
  (34,[segment 4211309 2 1 0x108408084da2e582021368a94, segment 4635892 0 1 0x1080, segment 70320128 0 1 0x1080])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb72_224 : Block grid 72 8 224 232 255 :=
  intervalBlock 72 224 b72_224 (by decide +kernel)

def b72_232 : List (ℕ × List Piece) := [
  (34,[segment 4447740 2 1 0x1003087bbf8305c21eefe0b15, segment 5102828 0 1 0x1080, segment 5123328 0 1 0x1080, segment 70320128 0 1 0x1080]),
  (38,[segment 4806097 5 1 0x400c24aae88c1800000012e5c24aae88b15000000126480000004890, segment 5598668 1 1 0x42000000004180, segment 70320128 1 1 0x42000000004200]),
  (42,[segment 5327150 9 1 0x40080000004b9700000012c580000004a9500000012850000000499200000012240000000478f00000011c38000000468d, segment 70320128 1 2 0x1222000000042000000004200]),
  (40,[segment 5540881 5 1 0x40080000004b9700000012a50000000499200000012240000000478e, segment 6516548 1 2 0x11a1000000040000000004200, segment 70320128 1 1 0x42000000004280]),
  (39,[segment 5890161 4 1 0xf810000001284c00000049110000001203c000000470d, segment 6990658 1 1 0x40000000004280, segment 70320128 1 1 0x40000000004300]),
  (41,[segment 6087196 5 1 0x3e040000004a9400000012648000000489000000011e38000000468c, segment 7385203 1 2 0x112000000003e000000004280, segment 70320128 1 2 0x11a1000000040000000004300]),
  (40,[segment 6216127 4 1 0xf010000001284c000000491000000011e34000000460b, segment 7823925 1 2 0x10a000000003e000000004280, segment 70320128 1 1 0x3e000000004380]),
  (42,[segment 7985297 7 1 0x3a00000000499300000012448000000489100000012040000000478f00000011c380000004280, segment 70320128 1 2 0x109f00000003c000000004380])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb72_232 : Block grid 72 8 232 240 316 :=
  intervalBlock 72 232 b72_232 (by decide +kernel)

def b72_240 : List (ℕ × List Piece) := [
  (40,[segment 8472587 3 1 0x38000000004912000000122440000004400, segment 70320128 1 1 0x3c000000004400]),
  (40,[segment 8795931 3 1 0x36000000004891000000120400000004480, segment 70320128 1 1 0x3a000000004480]),
  (41,[segment 9163272 3 1 0x34000000004891000000120400000004580, segment 70320128 1 1 0x38000000004580]),
  (41,[segment 9344839 3 1 0x32000000004891000000120400000004600, segment 70320128 1 1 0x36000000004600]),
  (39,[segment 9559317 2 1 0xc00000000120400000004600, segment 70320128 1 1 0x32000000004600]),
  (39,[segment 9798885 2 1 0xb80000000120400000004680, segment 70320128 1 1 0x30000000004680]),
  (38,[segment 9697153 2 2 0x12c580000000a80000000120400000004680, segment 70320128 1 1 0x2e000000004680]),
  (36,[segment 9965512 1 3 0x12a540000004a14000000026000000004680, segment 70320128 1 1 0x12a000000004680])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb72_240 : Block grid 72 8 240 248 314 :=
  intervalBlock 72 240 b72_240 (by decide +kernel)

def b72_248 : List (ℕ × List Piece) := [
  (34,[segment 8412530 1 2 0x4993000000024000000004680, segment 10121010 1 1 0x126000000004680, segment 70320128 1 1 0x128000000004680]),
  (32,[segment 9478056 1 2 0x4911000000020000000004600, segment 70320128 1 1 0x124000000004600]),
  (30,[segment 7771908 1 2 0x480f00000001c000000004600, segment 70320128 1 1 0x120000000004600]),
  (27,[segment 6521642 1 2 0x470d000000018000000004580, segment 8515585 1 1 0x11c000000004580, segment 70320128 1 1 0x11e000000004580]),
  (24,[segment 6667632 1 2 0x460b000000114000000004500, segment 70320128 1 1 0x118000000004500]),
  (20,[segment 70320128 1 3 0x114280000004489000000110000000004400]),
  (13,[segment 70320128 1 2 0x430600000010a000000004280]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb72_248 : Block grid 72 8 248 256 180 :=
  intervalBlock 72 248 b72_248 (by decide +kernel)

def b72_256 : List (ℕ × List Piece) := [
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
theorem cb72_256 : Block grid 72 8 256 264 0 :=
  intervalBlock 72 256 b72_256 (by decide +kernel)

def b72_264 : List (ℕ × List Piece) := [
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
theorem cb72_264 : Block grid 72 8 264 272 0 :=
  intervalBlock 72 264 b72_264 (by decide +kernel)

def b72_272 : List (ℕ × List Piece) := [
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
theorem cb72_272 : Block grid 72 8 272 280 0 :=
  intervalBlock 72 272 b72_272 (by decide +kernel)

def b72_280 : List (ℕ × List Piece) := [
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
theorem cb72_280 : Block grid 72 8 280 288 0 :=
  intervalBlock 72 280 b72_280 (by decide +kernel)

def b72_288 : List (ℕ × List Piece) := [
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
theorem cb72_288 : Block grid 72 8 288 296 0 :=
  intervalBlock 72 288 b72_288 (by decide +kernel)

def b72_296 : List (ℕ × List Piece) := [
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
theorem cb72_296 : Block grid 72 8 296 304 0 :=
  intervalBlock 72 296 b72_296 (by decide +kernel)

def b72_304 : List (ℕ × List Piece) := [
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
theorem cb72_304 : Block grid 72 8 304 312 0 :=
  intervalBlock 72 304 b72_304 (by decide +kernel)

def b72_312 : List (ℕ × List Piece) := [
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
theorem cb72_312 : Block grid 72 8 312 320 0 :=
  intervalBlock 72 312 b72_312 (by decide +kernel)

def b72_320 : List (ℕ × List Piece) := [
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
theorem cb72_320 : Block grid 72 8 320 328 0 :=
  intervalBlock 72 320 b72_320 (by decide +kernel)

def b72_328 : List (ℕ × List Piece) := [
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
theorem cb72_328 : Block grid 72 8 328 336 0 :=
  intervalBlock 72 328 b72_328 (by decide +kernel)

def b72_336 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (13,[segment 70320128 1 2 0x430600000010a000000004280]),
  (20,[segment 70320128 1 2 0x4509000000110000000004400])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb72_336 : Block grid 72 8 336 344 33 :=
  intervalBlock 72 336 b72_336 (by decide +kernel)

def b72_344 : List (ℕ × List Piece) := [
  (26,[segment 7765074 1 2 0x468c000000116000000004580, segment 70320128 1 1 0x11a000000004580]),
  (30,[segment 11340445 1 3 0x12040000000478e00000001a000000004600, segment 70320128 1 1 0x120000000004600]),
  (34,[segment 11151136 1 3 0x12448000000489000000001e000000004700, segment 70320128 1 1 0x124000000004700]),
  (37,[segment 10350225 1 3 0x128500000004992000000022000000004780, segment 12097338 1 1 0x128000000004780, segment 70320128 1 1 0x128000000004780]),
  (39,[segment 12489706 1 3 0x12c580000004a94000000026000000004780, segment 70320128 1 1 0x12c000000004780]),
  (41,[segment 11383320 1 2 0x4b9600000002a000000004800, segment 13365563 1 1 0x12e000000004800, segment 70320128 1 1 0x130000000004800]),
  (43,[segment 12530201 1 3 0x132640000004c1800000002e000000004800, segment 13617013 1 1 0x132000000004800, segment 70320128 1 1 0x134000000004800]),
  (45,[segment 12338251 1 2 0x4d1a000000032000000004880, segment 70320128 1 1 0x134000000004880])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb72_344 : Block grid 72 8 344 352 295 :=
  intervalBlock 72 344 b72_344 (by decide +kernel)

def b72_352 : List (ℕ × List Piece) := [
  (47,[segment 12057018 2 1 0xd00000000126480000004880, segment 13511808 1 1 0x38000000004880, segment 70320128 1 1 0x138000000004880]),
  (49,[segment 12971309 2 2 0x13a740000000e00000000128500000004880, segment 70320128 1 1 0x3c000000004880]),
  (49,[segment 12970936 2 2 0x13c780000000e80000000128500000004800, segment 70320128 1 1 0x3e000000004800]),
  (53,[segment 12715149 5 2 0x4f9f00000003c000000004a140000001264c0000004912000000122440000004800, segment 70320128 1 2 0x11a1000000040000000004800]),
  (51,[segment 12477321 3 2 0x502000000003e000000004a95000000128500000004780, segment 70320128 1 1 0x44000000004780]),
  (52,[segment 12284534 3 1 0x42000000004a95000000128500000004780, segment 70320128 1 1 0x46000000004780]),
  (52,[segment 11859072 3 1 0x44000000004b1600000012a540000004700, segment 12104212 1 1 0x48000000004700, segment 70320128 1 1 0x48000000004700]),
  (53,[segment 11566887 5 1 0x46000000004b1600000012a540000004a140000001264c0000004600, segment 70320128 1 2 0x53a5000000048000000004600])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb72_352 : Block grid 72 8 352 360 406 :=
  intervalBlock 72 352 b72_352 (by decide +kernel)

def b72_360 : List (ℕ × List Piece) := [
  (50,[segment 11148062 3 1 0x46000000004b9700000012c580000004580, segment 11407001 1 1 0x4a000000004580, segment 70320128 1 1 0x4a000000004580]),
  (50,[segment 10647722 4 1 0x1200000000130600000004b9700000012c580000004480, segment 11045694 1 1 0x4c000000004500, segment 70320128 1 1 0x4c000000004500]),
  (50,[segment 9801345 4 1 0x1280000000132640000004b150000001284c0000004300, segment 10659602 1 1 0x4e000000004480, segment 70320128 1 1 0x4e000000004500]),
  (52,[segment 8207168 6 1 0x130100000013a740000004d19000000130580000004a9300000012440000000478e, segment 10190696 1 2 0x152800000004e000000004400, segment 70320128 1 1 0x50000000004500]),
  (52,[segment 7764147 5 1 0x4e040000004e1b000000134640000004c1600000012a4c0000004910, segment 9732362 1 2 0x15a9000000050000000004380, segment 70320128 1 2 0x1629000000050000000004480]),
  (52,[segment 7709020 6 1 0x138100000013a740000004d9a000000132600000004b95000000128480000004890, segment 9366249 1 2 0x15a9000000050000000004380, segment 70320128 1 1 0x52000000004480]),
  (50,[segment 7585711 5 1 0x50040000004d190000001305c0000004b150000001284c0000004911, segment 8929383 1 1 0x52000000004380, segment 70320128 1 1 0x52000000004400]),
  (52,[segment 7167948 7 1 0x500836afe60f1e0dabf98386c0000004d190000001305c0000004b150000001284c0000004911, segment 8478103 1 2 0x162a000000052000000004300, segment 70320128 1 2 0x16aa000000052000000004380])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb72_360 : Block grid 72 8 360 368 408 :=
  intervalBlock 72 360 b72_360 (by decide +kernel)

def b72_368 : List (ℕ × List Piece) := [
  (53,[segment 6655518 7 1 0x500832c70f0f1d0000001386c0000004d190000001305c0000004b150000001284c0000004911, segment 7985163 2 2 0x5aa80000001480000000130600000004280, segment 70320128 1 2 0x16aa000000052000000004380]),
  (51,[segment 6453404 6 1 0x14830c4f1383c74313c4e0e1b000000134640000004c1700000012c540000004a13, segment 7494984 1 2 0x16aa000000052000000004200, segment 70320128 1 2 0x172b000000054000000004300]),
  (50,[segment 6125680 6 1 0x14840baf0e03e782ebc380e9c000000136680000004c9800000012e580000004a94, segment 7049889 1 2 0x16ab000000054000000004180, segment 70320128 1 2 0x172b000000054000000004280]),
  (51,[segment 5842042 9 1 0x52142c923d0f9e0b248f43a702c923d0d9a000000132600000004b9600000012a540000004a140000001264c0000004912, segment 70320128 1 2 0x172b000000054000000004180]),
  (50,[segment 5523569 9 1 0x52142a24388f9e0a890e23a702a24388d9a0a890e232600000004b9700000012c580000004a95000000128500000004993, segment 70320128 1 2 0x172b000000054000000004100]),
  (47,[segment 5066228 6 1 0x148609a9be8408026a6fa0f9f09a9be83c7026a6fa0d9909a9be8305c0000004b16, segment 5706177 0 2 0x5cac0000001500, segment 70320128 0 2 0x5cac0000001500]),
  (46,[segment 4632657 5 1 0x521c235828902008d60a23e702358288d9908d60a2305c0000004b16, segment 5308061 0 2 0x5aac0000001500, segment 70320128 0 2 0x5cac0000001500]),
  (43,[segment 4120997 3 1 0x52201f70d2901f07dc34a3c6c1f70d28d18, segment 4879571 0 2 0x58700000000d81, segment 70320128 0 1 0x1500])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb72_368 : Block grid 72 8 368 376 391 :=
  intervalBlock 72 368 b72_368 (by decide +kernel)

def b72_376 : List (ℕ × List Piece) := [
  (43,[segment 3842361 4 1 0x1489075427240801d509c8f9c075427236641d509c8c17, segment 4456261 0 2 0x5aac0000001503, segment 70320128 0 2 0x5cac0000001502]),
  (42,[segment 3394062 4 1 0x148b067941c428419e507101d067941c386419e5070c17, segment 4017500 0 3 0x16ac000000056680000000c84, segment 70320128 0 2 0x587c0000000f03]),
  (39,[segment 3003145 3 1 0x503016e984901d05ba612386416e9848c17, segment 3555099 0 2 0x58a80000001486, segment 70320128 0 2 0x5aa80000001485]),
  (37,[segment 2718307 3 1 0x503414bd31901d052f4c6386814bd318c98, segment 3102116 0 2 0x58a80000001488, segment 70320128 0 2 0x58a80000001487]),
  (34,[segment 2212917 3 1 0x4e3c10e21a901e043886a3a6810e21a8c98, segment 2627547 0 2 0x56a4000000140a, segment 70320128 0 2 0x56a40000001409]),
  (29,[segment 1840334 2 1 0x1310038299c407c0e0a670f1b, segment 2146399 0 1 0x140c, segment 70320128 0 1 0x140b]),
  (26,[segment 1444278 2 1 0x129202c136c3e700b04db0d9a, segment 70320128 0 1 0x138e]),
  (22,[segment 1025479 2 1 0x121401f4b8e3e7407d2e38e1b, segment 70320128 0 1 0x1311])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb72_376 : Block grid 72 8 376 384 272 :=
  intervalBlock 72 376 b72_376 (by decide +kernel)

def b72_384 : List (ℕ × List Piece) := [
  (17,[segment 583162 2 1 0x1197011cbf43e7c0472fd0f1c, segment 70320128 0 1 0x1214]),
  (8,[segment 144030 1 1 0x406c01194f0f1d, segment 70320128 0 2 0x4284000000101a]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb72_384 : Block grid 72 8 384 392 25 :=
  intervalBlock 72 384 b72_384 (by decide +kernel)

def b72_392 : List (ℕ × List Piece) := [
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
theorem cb72_392 : Block grid 72 8 392 400 0 :=
  intervalBlock 72 392 b72_392 (by decide +kernel)

def b72_400 : List (ℕ × List Piece) := [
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
theorem cb72_400 : Block grid 72 8 400 408 0 :=
  intervalBlock 72 400 b72_400 (by decide +kernel)

def b72_408 : List (ℕ × List Piece) := [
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
theorem cb72_408 : Block grid 72 8 408 416 0 :=
  intervalBlock 72 408 b72_408 (by decide +kernel)

def b72_416 : List (ℕ × List Piece) := [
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
theorem cb72_416 : Block grid 72 8 416 424 0 :=
  intervalBlock 72 416 b72_416 (by decide +kernel)

def b72_424 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (13,[segment 70320128 1 1 0xc000000004280]),
  (26,[segment 70320128 1 1 0x1a000000004580]),
  (35,[segment 18468647 2 1 0x880000000120400000004780, segment 70320128 1 1 0x124000000004780]),
  (42,[segment 20932861 2 1 0xa800000001264c0000004900, segment 70320128 1 1 0x12c000000004900]),
  (48,[segment 15036079 2 1 0xc0000000012e5c0000004a80, segment 20249367 1 1 0x132000000004a80, segment 70320128 1 1 0x134000000004a80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb72_424 : Block grid 72 8 424 432 164 :=
  intervalBlock 72 424 b72_424 (by decide +kernel)

def b72_432 : List (ℕ × List Piece) := [
  (54,[segment 12813072 2 1 0xd80000000134680000004c00, segment 17999394 1 1 0x138000000004c00, segment 70320128 1 1 0x13a000000004c00]),
  (59,[segment 14724868 2 2 0x13c780000000e80000000138700000004d00, segment 18961560 1 1 0x13e000000004d00, segment 70320128 1 1 0x140000000004d00]),
  (64,[segment 15310430 3 2 0x502000000003e000000004f1e00000013a740000004e00, segment 70320128 1 1 0x144000000004e00]),
  (68,[segment 15176493 2 3 0x51a3000000144880000001080000000140800000004f00, segment 70320128 1 1 0x148000000004f00]),
  (72,[segment 17829936 3 3 0x14a9400000052240000000460000000050a1000000140800000004f80, segment 70320128 1 1 0x14e000000004f80]),
  (75,[segment 13758292 2 2 0x14e9c0000001280000000146880000005080, segment 19425934 1 1 0x150000000005080, segment 70320128 1 1 0x152000000005080]),
  (78,[segment 15764361 2 2 0x1509c00000013000000001488c0000005100, segment 20375456 1 1 0x154000000005100, segment 70320128 1 1 0x158000000005100]),
  (82,[segment 14522276 2 2 0x154a4000000140000000014c940000005200, segment 19318310 1 1 0x158000000005200, segment 70320128 1 1 0x15a000000005200])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb72_432 : Block grid 72 8 432 440 552 :=
  intervalBlock 72 432 b72_432 (by decide +kernel)

def b72_440 : List (ℕ × List Piece) := [
  (85,[segment 13167421 2 2 0x158ac000000150000000014e980000005280, segment 19966692 1 2 0x57af00000015a000000005280, segment 70320128 1 1 0x15e000000005280]),
  (87,[segment 14402893 2 2 0x15ab000000015800000001509c0000005300, segment 20412146 1 1 0x15e000000005300, segment 70320128 1 1 0x162000000005300]),
  (90,[segment 15326283 2 2 0x15eb80000001680000000152a00000005380, segment 20729893 1 1 0x162000000005380, segment 70320128 1 1 0x166000000005380]),
  (94,[segment 13802530 2 3 0x58b1000000160bc0000001700000000156a40000005400, segment 19628277 1 2 0x5a33000000164000000005400, segment 20964020 1 1 0x168000000005400, segment 70320128 1 1 0x16a000000005400]),
  (95,[segment 16549218 2 2 0x164c40000001800000000156a80000005480, segment 70320128 1 1 0x168000000005480]),
  (99,[segment 15030716 2 3 0x5a34000000166c8000000188000000015aac0000005500, segment 21270091 1 2 0x5bb600000016a000000005500, segment 70320128 1 1 0x170000000005500]),
  (101,[segment 17250375 2 3 0x5b3600000016acc000000190000000015aac0000005500, segment 22226163 1 2 0x5cb800000016e000000005500, segment 70320128 1 1 0x172000000005500]),
  (103,[segment 15751326 2 2 0x16cd40000001a0000000015eb00000005580, segment 21427606 1 2 0x5db9000000170000000005580, segment 22296761 1 1 0x174000000005580, segment 70320128 1 1 0x176000000005580])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb72_440 : Block grid 72 8 440 448 754 :=
  intervalBlock 72 440 b72_440 (by decide +kernel)

def b72_448 : List (ℕ × List Piece) := [
  (106,[segment 17626359 3 2 0x5c3600000006a00000000582f00000015cb00000005580, segment 22951362 1 2 0x5ebb000000174000000005580, segment 70320128 1 2 0x5f3d000000178000000005580]),
  (108,[segment 17729023 3 2 0x5cb700000006c0000000058b000000015eb40000005600, segment 23023037 1 2 0x5f3c000000176000000005600, segment 70320128 1 2 0x5fbe00000017a000000005600]),
  (108,[segment 17783175 2 2 0x174e40000001c00000000160b40000005600, segment 23048464 1 2 0x5fbc000000176000000005600, segment 23533883 1 1 0x17c000000005600, segment 70320128 1 1 0x17c000000005600]),
  (113,[segment 17796861 3 2 0x5e3a0000000720000000059b2000000162b80000005680, segment 23597942 1 3 0x1850800000060bd000000178000000005680, segment 70320128 1 2 0x614000000017e000000005680]),
  (113,[segment 17773879 2 2 0x17aec0000001d00000000164b80000005680, segment 23611710 1 2 0x613f00000007c000000005680, segment 24036998 1 2 0x6241000000180000000005680, segment 70320128 1 2 0x6241000000180000000005680]),
  (115,[segment 20196745 3 2 0x5f3d0000000780000000059b2000000162b80000005680, segment 24392668 1 2 0x6241000000080000000005680, segment 70320128 1 2 0x62c2000000182000000005680]),
  (117,[segment 21130061 3 3 0x181000000005fbe00000007a0000000059b2000000162b80000005680, segment 70320128 1 2 0x6342000000082000000005680]),
  (118,[segment 20992614 3 3 0x18304000000603f00000007c0000000059b2000000162b80000005680, segment 24946470 1 2 0x63c3000000084000000005680, segment 70320128 1 2 0x6444000000086000000005680])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb72_448 : Block grid 72 8 448 456 898 :=
  intervalBlock 72 448 b72_448 (by decide +kernel)

def b72_456 : List (ℕ × List Piece) := [
  (119,[segment 21775753 3 3 0x1850800000060c000000007e0000000059b2000000162b80000005680, segment 25174799 1 2 0x6444000000086000000005680, segment 70320128 1 2 0x64c600000008a000000005680]),
  (121,[segment 21602152 3 2 0x61c2000000082000000005a32000000162b80000005680, segment 25339566 1 3 0x1952800000064c5000000088000000005680, segment 70320128 1 2 0x65c700000008c000000005680]),
  (123,[segment 22273043 4 2 0x1890c000000210000000016ad000000059b2000000162b80000005680, segment 25575917 1 3 0x1993000000065c700000008c000000005680, segment 70320128 1 2 0x664800000008e000000005680]),
  (123,[segment 22857925 4 2 0x18b10000000218000000016cd800000059b2000000162b80000005680, segment 25763737 1 2 0x664800000008e000000005680, segment 70320128 1 2 0x66c9000000090000000005680]),
  (124,[segment 23372644 4 2 0x18d14000000220000000016cd800000059b2000000162b80000005680, segment 70320128 1 2 0x66c9000000090000000005680]),
  (125,[segment 23822463 4 2 0x18f18000000228000000016cd800000059b1000000160b40000005600, segment 26108740 1 2 0x67ca000000092000000005600, segment 70320128 1 2 0x284b000000094000000005600]),
  (126,[segment 24220288 4 2 0x1911c0000002300000000168cc000000593000000015eb40000005600, segment 26257200 1 2 0x684b000000094000000005600, segment 70320128 1 2 0x68cc000000096000000005600]),
  (126,[segment 25055635 5 3 0x19324000000644800000008e0000000059b2000000162c000000057ae00000015ab00000005580, segment 26389730 1 2 0x68cc000000096000000005580, segment 70320128 1 2 0x694d000000098000000005580])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb72_456 : Block grid 72 8 456 464 987 :=
  intervalBlock 72 456 b72_456 (by decide +kernel)

def b72_464 : List (ℕ × List Piece) := [
  (128,[segment 25323845 6 3 0x654a00000019324000000240000000016ad400000059b2000000162c000000057ae00000015ab00000005580, segment 70320128 1 2 0x29cd000000098000000005580]),
  (128,[segment 25559217 8 2 0x19528000000248000000016ad40000005a34000000166cc0000005932000000162c000000057ae00000015ab00000005500, segment 70320128 1 2 0x2a4e00000009a000000005500]),
  (129,[segment 25765361 8 2 0x1972c000000250000000016ad40000005a34000000166cc0000005932000000162c000000057ae00000015ab00000005500, segment 70320128 1 2 0x2acf00000009c000000005500]),
  (129,[segment 25944089 8 2 0x19930000000258000000016ad40000005a34000000166cc0000005931000000160bc000000572d000000158b00000005480, segment 70320128 1 2 0x2b5000000009e000000005480]),
  (129,[segment 26098075 8 2 0x19b34000000260000000016ad40000005a34000000166cc0000005931000000160bc000000572d000000158b00000005400, segment 70320128 1 2 0x2bd10000000a0000000005400]),
  (130,[segment 25898641 8 1 0x268000000016cd80000005ab5000000168d000000059b2000000162c000000057ae00000015ab00000005400, segment 70320128 1 2 0x2c510000000a0000000005400]),
  (130,[segment 25859417 8 1 0x270000000016cd80000005ab5000000168d000000059b2000000162c000000057ae00000015ab00000005380, segment 26790087 1 2 0x2cd20000000a2000000005380, segment 70320128 1 2 0x2cd20000000a2000000005380]),
  (130,[segment 25780263 9 1 0x9e000000005b3600000016ad40000005a34000000166cc0000005931000000160bc000000572d000000158b00000005300, segment 26652304 1 2 0x2d530000000a4000000005300, segment 70320128 1 2 0x2d530000000a4000000005300])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb72_464 : Block grid 72 8 464 472 1033 :=
  intervalBlock 72 464 b72_464 (by decide +kernel)

def b72_472 : List (ℕ × List Piece) := [
  (129,[segment 25878040 11 1 0xa0000000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb800000056ad000000158b00000005280, segment 70320128 1 2 0x2d530000000a4000000005280]),
  (129,[segment 25482709 9 1 0xa0000000005b3600000016ad40000005a34000000166cc0000005931000000160bc000000572d000000158b00000005200, segment 26334055 1 2 0x2dd40000000a6000000005200, segment 70320128 1 2 0x2dd40000000a6000000005280]),
  (129,[segment 25335265 10 1 0x288000000016cd80000005ab5000000168d000000059b3000000164c800000058b000000015eb800000056ad000000158b00000005180, segment 26152225 1 2 0x2e550000000a8000000005180, segment 70320128 1 2 0x2e550000000a8000000005200]),
  (128,[segment 24977742 9 1 0xa4000000005bb700000016cd80000005ab5000000168d000000059b3000000164c4000000582f00000015cb40000005080, segment 25943862 1 2 0x2e550000000a8000000005100, segment 70320128 1 2 0x2ed50000000a8000000005180]),
  (129,[segment 24990614 13 1 0xa6000000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc000000572e00000015ab4000000562c000000156ac0000005000, segment 70320128 1 2 0x2ed60000000aa000000005100]),
  (129,[segment 24604731 14 1 0x298000000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc000000572e00000015ab4000000562c000000156ac0000004f80, segment 70320128 1 2 0x2f560000000aa000000005080]),
  (128,[segment 24337682 13 1 0xa8000000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb800000056ad000000158b00000004f00, segment 25257309 1 2 0x2f570000000ac000000005000, segment 70320128 1 2 0x2fd70000000ac000000005080]),
  (128,[segment 23858278 12 1 0x2a00000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b000000015eb800000056ac000000156ac0000004e00, segment 25003561 1 2 0x2fd70000000ac000000004f80, segment 70320128 1 2 0x2fd70000000ac000000005000])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb72_472 : Block grid 72 8 472 480 1029 :=
  intervalBlock 72 472 b72_472 (by decide +kernel)

def b72_480 : List (ℕ × List Piece) := [
  (127,[segment 23618742 13 1 0xaa000000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057ae00000015ab4000000562c000000156ac0000004d80, segment 24707865 1 2 0x2fd80000000ae000000004f00, segment 70320128 1 2 0x30580000000ae000000004f80]),
  (127,[segment 23363703 15 1 0xac000000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb800000056ad000000158b000000055ab000000154a80000004c80, segment 24416377 1 2 0x30580000000ae000000004e80, segment 70320128 1 2 0x30580000000ae000000004f00]),
  (126,[segment 22988824 15 1 0xac000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc000000572e00000015ab4000000562c000000156ac0000004c00, segment 24091790 1 2 0x30580000000ae000000004e00, segment 70320128 1 2 0x30d90000000b0000000004e80]),
  (125,[segment 22641345 15 1 0xae000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc000000572e00000015ab4000000562c000000156ac0000004b00, segment 23742911 1 2 0x30590000000b0000000004d80, segment 70320128 1 2 0x30d90000000b0000000004e00]),
  (125,[segment 22229374 17 1 0xae00a998bf1cb9000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb800000056ad000000158b000000055ab000000154a80000004a00, segment 23360950 1 2 0x30d90000000b0000000004d00, segment 70320128 1 2 0x30d90000000b0000000004d80]),
  (124,[segment 22327169 17 1 0xb000aa57c09d3a2a95f0272e4aa57c09c382a95f026edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc000000572e00000015ab4000000562c000000156ac0000004900, segment 70320128 1 2 0x30da0000000b2000000004c80]),
  (124,[segment 22113684 19 1 0xb000a8b6ca1ebd2a2db2878f0a8b6ca1dbb2a2db2874e8a8b6ca1cb92a2db2870e0a8b6ca1bb72a2db286cd8a8b6ca1ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb800000056ad000000158b00000004800, segment 22567348 1 2 0x315a0000000b2000000004c00, segment 70320128 1 2 0x315a0000000b2000000004c00]),
  (123,[segment 21830630 20 1 0x2c0029a37cc7efca68df31f3e29a37cc7af4a68df31e3c29a37cc76eca68df31d3a29a37cc72e4a68df31c3829a37cc6edca68df31b3629a37cc6ad4a68df31a34000000166cc0000005932000000162c4000000583000000015ebc000000572e00000015ab40000004700, segment 70320128 1 2 0x315a0000000b2000000004b80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb72_480 : Block grid 72 8 480 488 1001 :=
  intervalBlock 72 480 b72_480 (by decide +kernel)

def b72_488 : List (ℕ × List Piece) := [
  (122,[segment 21372873 15 1 0xb200a30fe4a0c128c3f928100a30fe49fbf28c3f927cf8a30fe49ebc28c3f9276e8a30fe49cb828c3f926ed8a30fe49ab4000000166cc0000005932000000162c4000000583000000015ebc0000004600, segment 22804784 1 2 0x315b0000000b4000000004b00, segment 70320128 1 2 0x31db0000000b4000000004b80]),
  (121,[segment 20881039 13 1 0xb2009f4f47a1c327d3d1e85089f4f47a0c027d3d1e7ef89f4f479ebc27d3d1e76e49f4f479c3727d3d1e6cd49f4f479a3327d3d1e64c4000000583000000015ebc0000004480, segment 22886507 1 2 0x31db0000000b4000000004a00, segment 70320128 1 2 0x31db0000000b4000000004b00]),
  (120,[segment 20244863 10 1 0x2d00269d2fe89109a74bfa140269d2fe7ef49a74bf9e3a269d2fe72dc9a74bf9b34269d2fe66c89a74bf98b0269d2fe5eb80000004300, segment 22923545 1 2 0x31db0000000b4000000004980, segment 70320128 1 2 0x325b0000000b4000000004a80]),
  (118,[segment 19061725 8 1 0x2d01245b7ba8d10916deea1c0245b7ba7eec916dee9d36245b7ba6ac8916dee98af245b7ba5cb4916dee962b, segment 22968356 1 2 0x31db0000000b4000000004880, segment 70320128 1 2 0x325c0000000b6000000004a00]),
  (117,[segment 19185962 8 1 0x2d0124982548b0c926095213f24982547ce89260951cb624982546ac892609518af24982545cb4926095162b, segment 23007145 1 2 0x31dc0000000b6000000004800, segment 70320128 1 2 0x325c0000000b6000000004980]),
  (118,[segment 19205695 9 1 0xb40492871fa3c724a1c7e8b0c92871fa13f24a1c7e7ce892871f9cb624a1c7e6ac892871f98af24a1c7e5cb492871f962b, segment 22954064 1 3 0xcb9000000031dc0000000b6000000004780, segment 70320128 1 2 0x325c0000000b6000000004900]),
  (117,[segment 19807217 10 1 0x2d8125c77e28d18971df8a2c425c77e28708971df8a0bf25c77e27cec971df89d3725c77e26cd0971df899b125c77e260bc971df8972d, segment 22862945 1 2 0x325c0000000b6000000004780, segment 70320128 1 2 0x32dc0000000b6000000004800]),
  (115,[segment 19714323 9 1 0xb608966889a2c4259a2268708966889a0bf259a2267cec9668899d37259a2266cd096688999b1259a22660bc966889972d, segment 22712892 1 2 0x325c0000000b6000000004680, segment 70320128 1 2 0x32dc0000000b6000000004780])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb72_488 : Block grid 72 8 488 496 948 :=
  intervalBlock 72 488 b72_488 (by decide +kernel)

def b72_496 : List (ℕ × List Piece) := [
  (114,[segment 19604700 9 1 0xb60c95926e22c425649b8870895926e20bf25649b87cec95926e1d3725649b86cd095926e19b125649b860bc95926e172d, segment 22548548 1 2 0x325c0000000b6000000004600, segment 70320128 1 2 0x32dc0000000b6000000004700]),
  (115,[segment 19479877 10 1 0x2d832527a8a8b10949ea2a1c22527a8a82fc949ea29f3b2527a8a74dc949ea29b342527a8a66c4949ea2982f2527a8a5cb4949ea2962c, segment 22370003 1 3 0xcd94000000325c0000000b6000000004580, segment 70320128 1 2 0x32dc0000000b6000000004680]),
  (112,[segment 19644505 10 1 0x2d8425780b28b1495e02ca24325780b2850095e02c9fbd25780b278e895e02c9cb725780b26cd095e02c99b225780b262c095e02c97ae, segment 22190030 1 2 0x325c0000000b6000000004500, segment 70320128 1 2 0x32dc0000000b6000000004580]),
  (111,[segment 19437685 10 1 0x2d8525130ea8b14944c3aa24325130ea8500944c3a9fbd25130ea78e8944c3a9cb725130ea6cd0944c3a99b225130ea62c0944c3a97ae, segment 21986985 1 2 0x325c0000000b6000000004480, segment 70320128 1 2 0x32dc0000000b6000000004500]),
  (109,[segment 19412813 11 1 0xb618941ba6a2c52506e9a8910941ba6a1c32506e9a8504941ba6a03e2506e9a7aec941ba69d382506e9a6ed4941ba69a332506e9a64c4941ba6982f, segment 21771118 1 2 0x325c0000000b6000000004380, segment 70320128 1 2 0x32dc0000000b6000000004400]),
  (108,[segment 19222103 11 1 0xb61c92a72ba2c524a9cae891092a72ba1c324a9cae850492a72ba03e24a9cae7aec92a72b9d3824a9cae6ed492a72b9a3324a9cae64c492a72b982f, segment 21542436 1 2 0x325c0000000b6000000004300, segment 70320128 1 2 0x32dc0000000b6000000004380]),
  (106,[segment 19016556 10 1 0x2d8824456d88b149115b6224424456d885049115b6203e24456d87aec9115b61d3824456d86ed49115b61a3324456d864c49115b6182f, segment 21272793 1 2 0x325c0000000b6000000004200, segment 70320128 1 2 0x32dc0000000b6000000004300]),
  (105,[segment 18797727 10 1 0x2d8923da93e8b148f6a4fa24423da93e85048f6a4fa03e23da93e7aec8f6a4f9d3823da93e6ed48f6a4f9a3323da93e64c48f6a4f982f, segment 21042889 1 2 0x325c0000000b6000000004180, segment 70320128 1 2 0x32dc0000000b6000000004200])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb72_496 : Block grid 72 8 496 504 880 :=
  intervalBlock 72 496 b72_496 (by decide +kernel)

def b72_504 : List (ℕ × List Piece) := [
  (102,[segment 18565292 8 1 0x2d8a236915887088da45620bf23691587cf08da4561db9236915870d88da4561ab4236915866c88da45618b0, segment 20772886 1 2 0x325c0000000b6008da4560100, segment 20777764 0 2 0xcb700000002d80, segment 70320128 0 2 0xcb700000002d80]),
  (101,[segment 18432243 9 1 0xb62c8ca079a24423281e685048ca079a03f23281e67cf08ca0799db923281e670d88ca0799ab423281e666c88ca07998b0, segment 20497647 0 2 0xc9700000002d80, segment 70320128 0 2 0xc9700000002d80]),
  (101,[segment 18092223 10 1 0x2d8c228217e89108a085fa1c3228217e85048a085fa03f228217e7cf08a085f9db9228217e70d88a085f9ab4228217e66c88a085f98b0, segment 20194836 0 2 0xc9700000002d80, segment 70320128 0 2 0xc9700000002d80]),
  (98,[segment 17733086 9 1 0xb438874aef22c521d2bbc8708874aef20bf21d2bbc7cf0874aef1db921d2bbc70d8874aef1ab421d2bbc66c8874aef18b0, segment 19886935 0 2 0xc76c0000002d02, segment 70320128 0 2 0xc96c0000002d01]),
  (96,[segment 17670381 9 1 0xb43c86d076a24421b41da870886d076a0c021b41da7ef486d0769e3a21b41da72dc86d0769b3521b41da68cc86d0769931, segment 19573234 0 2 0xc76c0000002d04, segment 70320128 0 2 0xc5540000002a03]),
  (94,[segment 17549272 12 1 0x2d112178fb0891085e3ec21c32178fb0850885e3ec20c02178fb07ef885e3ec1ebc2178fb076e885e3ec1cb82178fb06ed885e3ec1ab42178fb066c885e3ec18b1, segment 19254357 0 3 0x31db0000000b4240000000406, segment 70320128 0 3 0x31db0000000b44c0000000906]),
  (90,[segment 17461518 10 1 0x2d12214e21c870c8538872142214e21c83008538871fbe214e21c7af08538871dba214e21c72e08538871bb6214e21c6ad085388719b3, segment 18913640 0 3 0x31dc0000000b694000000120a, segment 70320128 0 3 0x31db0000000b4440000000809]),
  (87,[segment 17221951 11 1 0xb25083649fa1c320d927e850883649fa0c120d927e80fc83649f9f3d20d927e78ec83649f9d3920d927e70dc83649f9b3520d927e68d083649f99b3, segment 70320128 0 3 0x315b0000000b44c000000090c])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb72_504 : Block grid 72 8 504 512 769 :=
  intervalBlock 72 504 b72_504 (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem band72 : Block grid 72 8 0 512 30458 :=
  (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb72_000 cb72_008) (EHP.Certificates.SexticBands.join cb72_016 cb72_024)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb72_032 cb72_040) (EHP.Certificates.SexticBands.join cb72_048 cb72_056))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb72_064 cb72_072) (EHP.Certificates.SexticBands.join cb72_080 cb72_088)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb72_096 cb72_104) (EHP.Certificates.SexticBands.join cb72_112 cb72_120)))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb72_128 cb72_136) (EHP.Certificates.SexticBands.join cb72_144 cb72_152)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb72_160 cb72_168) (EHP.Certificates.SexticBands.join cb72_176 cb72_184))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb72_192 cb72_200) (EHP.Certificates.SexticBands.join cb72_208 cb72_216)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb72_224 cb72_232) (EHP.Certificates.SexticBands.join cb72_240 cb72_248))))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb72_256 cb72_264) (EHP.Certificates.SexticBands.join cb72_272 cb72_280)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb72_288 cb72_296) (EHP.Certificates.SexticBands.join cb72_304 cb72_312))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb72_320 cb72_328) (EHP.Certificates.SexticBands.join cb72_336 cb72_344)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb72_352 cb72_360) (EHP.Certificates.SexticBands.join cb72_368 cb72_376)))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb72_384 cb72_392) (EHP.Certificates.SexticBands.join cb72_400 cb72_408)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb72_416 cb72_424) (EHP.Certificates.SexticBands.join cb72_432 cb72_440))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb72_448 cb72_456) (EHP.Certificates.SexticBands.join cb72_464 cb72_472)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb72_480 cb72_488) (EHP.Certificates.SexticBands.join cb72_496 cb72_504))))))

def b80_000 : List (ℕ × List Piece) := [
  (82,[segment 15327971 11 1 0xae5c74f171a1421d3c5c6830474f171a03f1d3c5c67cf474f1719e3b1d3c5c674e474f1719c371d3c5c66cd474f1719a341d3c5c666cc74f1719932, segment 16568457 0 3 0x31610000000c1640000002c11, segment 70320128 0 2 0xc3640000002c10]),
  (95,[segment 14953340 13 3 0xae64000000438700000010c007215be21421c856f883047215be20401c856f87ef87215be1ebc1c856f876e87215be1cb81c856f86ed87215be1ab51c856f868d07215be19b31c856f864c80000004300, segment 70320128 1 4 0x30e00000000bf600000002b93000000110000000004300]),
  (98,[segment 14240462 10 2 0xae6c00000045001b2959c870c6ca56721421b2959c83046ca567203f1b2959c7cf46ca5671e3b1b2959c74e46ca5671c371b2959c6cd40000004500, segment 15500562 1 3 0xbf600000002b96000000118000000004500, segment 70320128 1 3 0xbf600000002b95000000118000000004500]),
  (103,[segment 13459044 11 3 0xac74000000468d0000001180066af32224419abcc8870c66af32214119abcc880fc66af321f3d19abcc878e866af321cb819abcc86ed866af321ab419abcc866cc0000004600, segment 14959294 1 4 0x305f0000000bd5c0000002b18000000120000000004600, segment 70320128 1 3 0xbf5c0000002b17000000120000000004600]),
  (105,[segment 12904291 11 2 0x2b1f00000011e006273b1a244189cec6870c6273b1a142189cec683006273b19fbe189cec67aec6273b19d39189cec670dc6273b19b35189cec668d00000004780, segment 14395741 1 3 0xbd5c0000002b1a000000126000000004780, segment 70320128 1 3 0xbd5c0000002b19000000126000000004780]),
  (108,[segment 12142354 9 2 0x2aa0000000122005ca38922c51728e24890c5ca38921411728e2480f85ca3891ebb1728e2474e05ca3891bb61728e246ad00000004880, segment 13810315 1 3 0xbb5c0000002b1b00000012c000000004880, segment 70320128 1 3 0xbd5c0000002b1b00000012c000000004880]),
  (111,[segment 10440137 6 2 0xaa88000000498013e9b928d104fa6e4a1bf13e9b927ce84fa6e49cb613e9b926acc0000004980, segment 13012219 2 4 0xbb740000002e560000000aa740000004c0018d19f67efc0000004980, segment 70320128 1 3 0xbb580000002a9d000000132000000004980]),
  (113,[segment 9661224 5 2 0x2a2300000012a0049b5942445126d65088fc49b5941f3a126d65072d80000004a80, segment 12580933 1 6 0x2e5c0000000b7580000002a9f00000013c780000004e9d000000134000000004a80, segment 70320128 1 3 0xb9580000002a9e000000136000000004a80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb80_000 : Block grid 80 8 0 8 815 :=
  intervalBlock 80 0 b80_000 (by decide +kernel)

def b80_008 : List (ℕ × List Piece) := [
  (113,[segment 9216583 5 2 0x2a2500000012e00465123a3c5119448e89004651239fbb119448e74dc0000004b80, segment 12000115 1 4 0x2d550000000a8840000004f1d000000138000000004b80, segment 12023290 1 3 0xb7540000002a2000000013a000000004b80, segment 70320128 1 3 0xb7540000002a2000000013a000000004b80]),
  (118,[segment 8827338 6 2 0xa6980000004c8010d639491184358e522c110d639480f04358e51db810d63946ed40000004c80, segment 11359535 2 5 0x2d5a0000000b3540000002a22000000142800000004f8015aaa5e7cf80000004c80, segment 70320128 1 4 0x2dd50000000a88c000000512000000013e000000004c80]),
  (118,[segment 9141946 7 5 0xa6a000000053a700000014c9800000052a50000001360045bf5d2243116fd74850045bf5d1fbd116fd7478e845bf5d1cb8116fd746ed80000004d80, segment 10753249 1 4 0x2cd40000000a6940000005222000000142000000004d80, segment 70320128 1 3 0xb55000000029a2000000142000000004d80]),
  (118,[segment 9015677 6 9 0x2929000000150a000000053a700000014c9800000052a50000001489000000051a3000000144880000004e0011322fa870844c8bea0c011322fa7ef444c8be9e3b11322fa74e40000004e00, segment 70320128 1 3 0xb14c0000002924000000146000000004e00]),
  (120,[segment 8873681 8 11 0x28aa000000152a4000000542800000014e9c000000532600000014a9400000052240000001468c0000005122000000142840000004f0010ecda2870c43b368a14210ecda2830443b368a03f10ecda27cf443b3689e3c10ecda276ec0000004f00, segment 70320128 1 3 0xb14c000000292600000014a000000004f00]),
  (121,[segment 8475062 7 10 0x28ad000000158ac00000055290000001509c00000053250000001489000000051a30000001448800000050a10000001400040a8db2142102a36c830440a8db2040102a36c7efc40a8db1f3e102a36c7af40000005000, segment 8829114 1 3 0xaf4800000028a800000014e000000005000, segment 70320128 1 3 0xaf4800000028a800000014e000000005000]),
  (121,[segment 7865519 7 9 0xa0b800000056ac000000156a800000054a800000014e9800000052a40000001468c0000005122000000142003c0257a1420f0095e83043c0257a0400f0095e7efc3c02579f3e0f0095e7af40000005080, segment 8170731 1 3 0xad4800000028a9000000150000000005080, segment 70320128 1 3 0xad4800000028a9000000150000000005080]),
  (122,[segment 7250247 7 7 0x9eb800000056ac000000156a800000054a800000014e9800000052a4000000146003750a3a1420dd428e83043750a3a0400dd428e7efc3750a39f3e0dd428e7af40000005180, segment 70320128 1 3 0xab44000000282a000000152000000005180])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb80_008 : Block grid 80 8 8 16 951 :=
  intervalBlock 80 8 b80_008 (by decide +kernel)

def b80_016 : List (ℕ × List Piece) := [
  (122,[segment 6638983 6 6 0x9ec000000057ad000000158a800000054a700000014c9400000052000ca9b0e830432a6c3a0400ca9b0e7efc32a6c39f3e0ca9b0e7af40000005200, segment 70320128 1 3 0xa94000000027ac000000156000000005200]),
  (122,[segment 6007425 6 6 0x9cc800000058af00000015cb000000055a90000001509800000052800b7550285082dd540a0c10b7550281002dd5409fbf0b755027cf80000005280, segment 6198963 1 3 0xa73c000000272d000000158000000005280, segment 70320128 1 3 0xa73c000000272d000000158000000005280]),
  (123,[segment 5383655 6 6 0x9ad000000059b1000000160b800000056ab000000154a000000053800a44bce85082912f3a0c10a44bce81002912f39fbf0a44bce7cf80000005380, segment 70320128 1 3 0xa53c000000272e00000015a000000005380]),
  (123,[segment 5313338 6 5 0x2634000000166c4000000582d000000158a4000000540000000016ad40000005a34000000166cc0000005932000000162c40000005400, segment 5479239 1 3 0xa33800000026b000000015e000000005400, segment 70320128 1 3 0xa33800000026b000000015e000000005400]),
  (123,[segment 5333265 6 5 0x25b5000000168c800000058ae00000015aa8000000548000000016ad40000005a34000000166cc0000005932000000162c40000005480, segment 70320128 1 3 0xa1340000002631000000160000000005480]),
  (123,[segment 5345171 6 5 0x253700000016cd000000059b000000015eac000000550000000016cd80000005ab5000000168d000000059b3000000164c80000005500, segment 70320128 1 3 0x9f3000000025b2000000162000000005500]),
  (124,[segment 5232626 6 5 0x24b9000000170d80000005ab2000000162b4000000560000000016cd80000005ab5000000168d000000059b3000000164c80000005600, segment 70320128 1 3 0x9d3000000025b4000000166000000005600]),
  (124,[segment 5139702 6 5 0x243a000000172dc0000005b33000000164b8000000568000000016edc0000005b3600000016ad40000005a34000000166cc0000005680, segment 70320128 1 3 0x9b2c0000002535000000168000000005680])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb80_016 : Block grid 80 8 16 24 984 :=
  intervalBlock 80 16 b80_016 (by decide +kernel)

def b80_024 : List (ℕ × List Piece) := [
  (124,[segment 4972783 6 5 0x23bb000000174e00000005bb4000000166bc000000570000000016edc0000005b3600000016ad40000005a34000000166cc0000005700, segment 70320128 1 3 0x992800000024b600000016a000000005700]),
  (124,[segment 4702636 7 5 0x8af00000005db9000000170d40000005a3000000015e000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005780, segment 70320128 1 3 0x9724000000243700000016c000000005780]),
  (121,[segment 4381842 4 5 0x223d000000178e80000005cb600000016ac40000005800000000170e00000005bb700000016cd80000005800, segment 4764254 1 2 0x23b700000016c000000005800, segment 70320128 1 2 0x23b800000016e000000005800]),
  (124,[segment 4166072 8 6 0x1850800000020be00000017aec0000005d3700000016cc80000005880000000172e40000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005880, segment 70320128 1 3 0x931c000000233800000016e000000005880]),
  (122,[segment 3897034 7 6 0x60c1000000180fc0000005f3c000000176e00000005bb2000000162000000005cb9000000170e00000005bb700000016cd80000005ab5000000168d00000005880, segment 70320128 1 3 0x8f140000002239000000170000000005880]),
  (119,[segment 3655585 3 7 0x18304000000604000000017efc0000005f3d000000178e40000005c33000000164000000005cb9000000170e00000005900, segment 3939283 1 2 0x21b9000000170000000005900, segment 70320128 1 2 0x21ba000000172000000005900]),
  (121,[segment 3360139 5 6 0x604000000017efc0000005f3d000000178e40000005c34000000166000000005cb9000000170e00000005bb700000016cd80000005980, segment 70320128 1 3 0x890800000020ba000000172000000005980]),
  (121,[segment 3145037 4 6 0x181000000005fbf00000017cf40000005e3a000000172d40000005a00000000170e00000005bb700000016cd80000005a00, segment 70320128 1 4 0x61c2000000182fc0000005f3a000000172000000005a00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb80_024 : Block grid 80 8 24 32 976 :=
  intervalBlock 80 24 b80_024 (by decide +kernel)

def b80_032 : List (ℕ × List Piece) := [
  (119,[segment 2713667 3 5 0x17efc0000005f3d000000178e80000005cb5000000168000000005c3800000016edc0000005a00, segment 70320128 1 3 0x183000000005fbb000000174000000005a00]),
  (119,[segment 2342549 3 5 0x17cf80000005ebd000000178ec0000005d3600000016a000000005cb9000000170e00000005a80, segment 70320128 1 3 0x180fc0000005f3b000000174000000005a80]),
  (119,[segment 2038609 3 5 0x17cf80000005ebd000000178e80000005cb600000016a000000005c3800000016edc0000005a80, segment 70320128 1 3 0x180fc0000005f3b000000174000000005a80]),
  (117,[segment 1571097 1 4 0x5ebd000000178ec0000005d3700000016c000000005b00, segment 1733955 1 2 0x5ebb000000174000000005b00, segment 70320128 1 2 0x5f3b000000174000000005b00]),
  (117,[segment 1299827 2 4 0x178f00000005dba000000172dc0000005b00000000170e00000005b00, segment 70320128 1 2 0x5ebb000000174000000005b00]),
  (114,[segment 738909 1 2 0x5cb800000016e000000005b80, segment 878218 1 1 0x172000000005b80, segment 70320128 1 1 0x172000000005b80]),
  (114,[segment 441160 1 2 0x5cb800000016e000000005b80, segment 70320128 1 1 0x172000000005b80]),
  (112,[segment 70320128 1 1 0x16e000000005b80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb80_032 : Block grid 80 8 32 40 931 :=
  intervalBlock 80 32 b80_032 (by decide +kernel)

def b80_040 : List (ℕ × List Piece) := [
  (112,[segment 70320128 1 1 0x16e000000005b80]),
  (114,[segment 70320128 1 1 0x170000000005c00]),
  (114,[segment 70320128 1 1 0x170000000005c00]),
  (114,[segment 70320128 1 1 0x170000000005c00]),
  (114,[segment 70320128 1 1 0x170000000005c00]),
  (112,[segment 70320128 1 1 0x16e000000005b80]),
  (112,[segment 70320128 1 1 0x16e000000005b80]),
  (113,[segment 70320128 1 2 0x5c3800000016e000000005b80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb80_040 : Block grid 80 8 40 48 905 :=
  intervalBlock 80 40 b80_040 (by decide +kernel)

def b80_048 : List (ℕ × List Piece) := [
  (115,[segment 459423 1 3 0x174e80000005cb800000016e000000005b80, segment 70320128 1 2 0x5d39000000170000000005b80]),
  (115,[segment 877353 1 4 0x5dbb000000174e80000005cb700000016c000000005b00, segment 70320128 1 2 0x5dba000000172000000005b00]),
  (116,[segment 1281848 1 4 0x5e3c000000176e80000005cb700000016c000000005b00, segment 70320128 1 2 0x5e3a000000172000000005b00]),
  (118,[segment 1639194 3 5 0x17af40000005e3c000000176e80000005cb600000016a000000005c3800000016edc0000005a80, segment 70320128 1 3 0x17ef80000005eba000000172000000005a80]),
  (118,[segment 2043428 2 6 0x17cf80000005ebd000000178f00000005dba000000172d80000005a80000000170e00000005a80, segment 70320128 1 3 0x17ef80000005eba000000172000000005a80]),
  (118,[segment 2315626 3 5 0x17cf80000005ebc000000176e40000005c35000000168000000005c3800000016edc0000005a00, segment 70320128 1 3 0x180f80000005eba000000172000000005a00]),
  (119,[segment 2725546 4 6 0x17efc0000005f3e00000017af00000005db9000000170d00000005980000000170e00000005bb700000016cd80000005980, segment 70320128 1 4 0x6141000000180fc0000005f3a000000172000000005980]),
  (118,[segment 3045638 2 7 0x604000000017efc0000005f3e00000017af00000005db9000000170d00000005980000000170e00000005980, segment 70320128 1 3 0x82f80000005eb9000000170000000005980])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb80_048 : Block grid 80 8 48 56 937 :=
  intervalBlock 80 48 b80_048 (by decide +kernel)

def b80_056 : List (ℕ × List Piece) := [
  (119,[segment 3315173 4 7 0x604000000017efc0000005f3d000000178ec0000005d3800000016ecc0000005900000000170e00000005bb700000016cd80000005900, segment 70320128 1 3 0x86f80000005eb9000000170000000005900]),
  (119,[segment 3477970 4 8 0x18304000000604000000017efc0000005f3d000000178ec0000005d3700000016cc80000005880000000170e00000005bb700000016cd80000005880, segment 3763509 1 3 0x88f80000005eb800000016e000000005880, segment 70320128 1 3 0x8af80000005eb800000016e000000005880]),
  (121,[segment 3648967 7 8 0x60c1000000181000000005fbf00000017cf40000005e3a000000172d80000005ab1000000160000000005cb9000000170e00000005bb700000016cd80000005ab5000000168d00000005800, segment 70320128 1 4 0x23c600000008af40000005e3700000016c000000005800]),
  (119,[segment 3840531 5 6 0x213e00000017af00000005db9000000170d40000005a3000000015e000000005cb9000000170e00000005bb700000016cd80000005780, segment 4269575 1 3 0x8ef00000005db600000016a000000005780, segment 70320128 1 2 0x233700000016c000000005780]),
  (122,[segment 4190518 7 5 0x88ec0000005d3800000016ed000000059af00000015c000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005700, segment 70320128 1 3 0x952000000023b600000016a000000005700]),
  (122,[segment 4468168 6 5 0x233a000000172dc0000005b33000000164b8000000568000000016edc0000005b3600000016ad40000005a34000000166cc0000005680, segment 70320128 1 3 0x97240000002435000000168000000005680]),
  (122,[segment 4551715 6 5 0x23b800000016ed40000005a31000000160b4000000560000000016edc0000005b3600000016ad40000005a34000000166cc0000005600, segment 70320128 1 3 0x992800000024b4000000166000000005600]),
  (122,[segment 4706647 6 5 0x243700000016cd000000059b000000015eb0000000558000000016cd80000005ab5000000168d000000059b3000000164c80000005580, segment 70320128 1 3 0x9b2c0000002532000000162000000005580])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb80_056 : Block grid 80 8 56 64 966 :=
  intervalBlock 80 56 b80_056 (by decide +kernel)

def b80_064 : List (ℕ × List Piece) := [
  (122,[segment 4811923 5 5 0x94d80000005ab3000000164bc000000572b000000154000000005ab5000000168d000000059b3000000164c80000005500, segment 70320128 1 3 0x9d3000000025b1000000160000000005500]),
  (122,[segment 4753645 5 6 0x25b600000016acc000000593000000015eb4000000562a000000152000000005a34000000166cc0000005932000000162c40000005480, segment 70320128 1 3 0x9f3000000025b000000015e000000005480]),
  (118,[segment 4705658 2 6 0x98d000000059b1000000160b800000056ab000000154a00000005380000000168d00000005380, segment 4810518 1 3 0x9acc000000592e00000015a000000005380, segment 70320128 1 3 0x9acc000000592e00000015a000000005380]),
  (121,[segment 5095571 6 6 0x98cc000000593000000015eb4000000562a0000001529c000000530009b8126850826e049a0c109b8126810026e0499fbf09b81267cf80000005300, segment 70320128 1 4 0x28ce00000009ac800000058ad000000158000000005300]),
  (121,[segment 5721634 6 7 0x26b1000000160bc000000572d000000158a800000054a800000014e9800000052800ae9c4485082ba71120c10ae9c4481002ba7111fbf0ae9c447cf80000005280, segment 70320128 1 3 0xa53c000000272c000000156000000005280]),
  (120,[segment 6422647 6 9 0x2731000000160bc000000572d000000158ac00000055290000001509c00000053250000001489000000051800c400ee830431003ba0400c400ee7efc31003b9f3e0c400ee7af40000005180, segment 70320128 1 3 0xa74000000027ab000000154000000005180]),
  (120,[segment 6992495 6 9 0x27af00000015cb4000000562b000000154a4000000542700000014c9400000052240000001468c00000051000d564de8304355937a0400d564de7efc3559379f3e0d564de7af40000005100, segment 7264879 1 4 0x2a510000000a0b40000005629000000150000000005100, segment 70320128 1 3 0xa94000000027aa000000152000000005100]),
  (119,[segment 7551394 7 11 0xa0b4000000562c000000156a800000054a800000014e9c000000532600000014a9400000052240000001468c000000512200000014000399cd121420e673448304399cd120400e673447efc399cd11f3e0e673447af40000005000, segment 7931833 1 3 0xab44000000282800000014e000000005000, segment 70320128 1 3 0xad44000000282800000014e000000005000])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb80_064 : Block grid 80 8 64 72 963 :=
  intervalBlock 80 64 b80_064 (by decide +kernel)

def b80_072 : List (ℕ × List Piece) := [
  (119,[segment 7991773 6 12 0xa0b000000055ab000000154a800000054a9000000150a000000053a700000014c9800000052a50000001489000000051a3000000144880000004f800f3e3ba870c3cf8eea1420f3e3ba83003cf8ee9fbe0f3e3ba7af00000004f80, segment 8590960 1 4 0x2b520000000a2a800000054a600000014a000000004f80, segment 70320128 1 3 0xaf4800000028a700000014c000000004f80]),
  (118,[segment 8078128 6 8 0xa2a800000054a9000000150a000000053a700000014c9800000052a5000000148900000004e800f68660890c3da19821410f6866080f83da1981ebb0f6866074e40000004e80, segment 9239334 1 4 0x2bd20000000a29c0000005324000000146000000004e80, segment 70320128 1 3 0xaf4800000028a5000000148000000004e80]),
  (116,[segment 7798496 6 2 0xa4a40000004d800edfdc08d0c3b7f70213e0edfdc07ae83b7f701cb70edfdc06cd40000004d80, segment 9881775 1 5 0xaf4c000000292600000014a9000000051a2000000142000000004d80, segment 70320128 1 4 0x2c530000000a49800000052a3000000144000000004d80]),
  (116,[segment 7795953 5 2 0x2928000000134003b7a78a3c30ede9e284f43b7a789e380ede9e26ed40000004d00, segment 10503128 1 5 0xb15000000029a40000001468800000050a000000013e000000004d00, segment 70320128 1 4 0x2dda0000000b35000000029a3000000140000000004d00]),
  (114,[segment 8483596 5 2 0x29a60000001300040b9862446102e6188b0040b9861fbb102e61874dc0000004c00, segment 11166143 1 6 0x2d5a0000000b35000000029a200000014284000000502000000013a000000004c00, segment 70320128 1 3 0xb55000000029a100000013c000000004c00]),
  (113,[segment 8716736 5 2 0x29a500000012c004280e0234110a038080ec4280e01d3610a03806acc0000004b00, segment 11742624 1 6 0x2ddb0000000b5540000002a2000000013e7c0000004f1e000000136000000004b00, segment 70320128 1 3 0xb7540000002a1f000000138000000004b00]),
  (110,[segment 9570287 5 2 0x2a23000000128004903f7a3c41240fde86fc4903f79f3a1240fde72d80000004a00, segment 12070488 2 5 0x2e5c0000000b76c0000002d550000000a87c0000004c801705cb07efc0000004a00, segment 12411361 1 3 0xb9540000002a1e000000132000000004a00, segment 70320128 1 3 0xb9540000002a1e000000132000000004a00]),
  (107,[segment 11622742 9 2 0x2aa10000001240058acab2244162b2ac870c58acab2141162b2ac80f858acab1ebb162b2ac74e458acab1c37162b2ac6cd40000004900, segment 13005563 1 3 0xb9580000002a9d00000012e000000004900, segment 70320128 1 3 0xb9580000002a9c00000012e000000004900])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb80_072 : Block grid 80 8 72 80 913 :=
  intervalBlock 80 72 b80_072 (by decide +kernel)

def b80_080 : List (ℕ × List Piece) := [
  (106,[segment 12071031 10 2 0xaa80000000480017060ee89105c183ba1c217060ee83005c183b9fbd17060ee78e85c183b9cb817060ee6ed85c183b9ab417060ee66cc0000004800, segment 13603192 1 4 0x2f5d0000000b9580000002a9b000000128000000004800, segment 70320128 1 3 0xbb580000002a9a000000128000000004800]),
  (101,[segment 12811310 10 3 0x2a9e00000011c380000004680186f85c870c61be172141186f85c80fc61be171f3d186f85c78ec61be171d39186f85c70dc61be171b35186f85c68d00000004680, segment 14187739 1 3 0xbb5c0000002b19000000122000000004680, segment 70320128 1 3 0xbd5c0000002b19000000122000000004680]),
  (98,[segment 13516616 9 3 0xac70000000460c00000011600671fa4214219c7e908304671fa4203f19c7e907cf4671fa41e3b19c7e9074e4671fa41c3719c7e906cd40000004580, segment 14738855 1 3 0xbd5c0000002b1700000011a000000004580, segment 70320128 1 3 0xbd5c0000002b1700000011c000000004580]),
  (95,[segment 14190289 12 2 0xac6800000044001b10da285086c4368a0c11b10da281006c43689fbe1b10da27af06c43689dba1b10da272e06c43689bb61b10da26ad46c43689a341b10da266cc0000004400, segment 15303328 1 4 0x305f0000000bd5c0000002b15000000112000000004400, segment 70320128 1 3 0xbf5c0000002b14000000112000000004400]),
  (87,[segment 14706277 11 2 0x2b9800000010600703332a1421c0ccca8304703332a0401c0ccca7efc7033329f3d1c0ccca78ec7033329d391c0ccca70dc7033329b351c0ccca68d00000004180, segment 15840844 1 3 0xbf600000002b92000000108000000004180, segment 70320128 1 3 0xc1600000002b92000000108000000004180]),
  (82,[segment 15130915 12 1 0x2b971cdc2468508737091a0c11cdc24681007370919fbf1cdc2467cf47370919e3b1cdc24674e47370919c371cdc2466cd47370919a341cdc24666cc7370919932, segment 70320128 0 3 0x305c0000000b6f80000001e8f]),
  (86,[segment 15216970 12 1 0x2b951d06294870c7418a521421d0629483047418a5203f1d062947cf47418a51e3b1d0629474e47418a51c371d062946cd47418a51a331d0629464c87418a518b1, segment 16708948 0 3 0x31610000000c1600000002b8d, segment 70320128 0 3 0x30d90000000b048000000088c]),
  (87,[segment 15556463 10 1 0x2c141dabede870c76afb7a1421dabede830076afb79fbe1dabede7af076afb79dba1dabede72e076afb79bb61dabede6ad076afb799b2, segment 17111189 0 3 0x30590000000b084000000100a, segment 17119369 0 3 0x30db0000000b4d40000001a0a, segment 70320128 0 3 0x30dc0000000b6d80000001a8a])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb80_080 : Block grid 80 8 80 88 742 :=
  intervalBlock 80 80 b80_080 (by decide +kernel)

def b80_088 : List (ℕ × List Piece) := [
  (91,[segment 15725810 10 1 0x2c121dfe9e4870c77fa7921421dfe9e4830077fa791fbd1dfe9e478e877fa791cb71dfe9e46cd477fa791a331dfe9e464c477fa791830, segment 17500632 0 3 0x31610000000c1640000002c08, segment 70320128 0 2 0xc3640000002c07]),
  (93,[segment 15868893 9 1 0xb0447911eea2441e447ba87087911eea0c01e447ba7ef47911ee9e3a1e447ba72dc7911ee9b341e447ba66c87911ee98b0, segment 17876903 0 2 0xc3640000002c05, segment 70320128 0 2 0xc3640000002c04]),
  (97,[segment 16263600 12 1 0x2c0f1f0536089107c14d821c31f0536085087c14d820c01f053607ef47c14d81e3a1f0536072dc7c14d81b341f0536066c87c14d818b01f053605ebc7c14d8172e, segment 18237305 0 3 0x31e20000000c3640000002c03, segment 70320128 0 2 0xc5640000002c02]),
  (99,[segment 16576115 11 1 0xb2387e7739a2441f9dce6870c7e7739a1411f9dce680f87e77399ebb1f9dce674e07e77399bb51f9dce668cc7e773999311f9dce660bc7e7739972e, segment 18586549 0 3 0x31e20000000c3680000002c81, segment 70320128 0 2 0xc5680000002c80]),
  (99,[segment 16874795 9 1 0xb23080be95a244202fa56850480be95a03e202fa567aec80be959d38202fa566ed480be959a33202fa5664c480be95982f, segment 18922304 0 2 0xc5680000002c80, segment 70320128 0 2 0xc5680000002c80]),
  (99,[segment 17180481 8 1 0x2c8b20c4e8285048313a0a03e20c4e827aec8313a09d3820c4e826ed48313a09a3320c4e8264c48313a0982f, segment 19262363 0 2 0xc5680000002c80, segment 70320128 0 2 0xc5680000002c80]),
  (102,[segment 17436299 10 1 0x2c8a2141d168910850745a1c32141d168504850745a03f2141d167cf08507459db92141d1670d88507459ab32141d1664c4850745982f, segment 19569380 1 2 0x315a0000000b2008507458100, segment 70320128 1 2 0x31da0000000b2000000004100]),
  (105,[segment 17697085 12 1 0x2c8921c127a891087049ea1c321c127a850887049ea0c021c127a7ef487049e9e3a21c127a72dc87049e9b3421c127a66c887049e98b021c127a5eb887049e96ad, segment 19875130 1 3 0xc98c000000315a0000000b2000000004180, segment 70320128 1 2 0x31da0000000b2000000004200])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb80_088 : Block grid 80 8 88 96 785 :=
  intervalBlock 80 88 b80_088 (by decide +kernel)

def b80_096 : List (ℕ × List Piece) := [
  (106,[segment 17944388 12 1 0x2c882239e88891088e7a221c32239e88850888e7a220c02239e887ef488e7a21e3a2239e8872dc88e7a21b342239e8866c888e7a218b02239e885eb888e7a216ad, segment 20168203 1 3 0xc98c000000315a0000000b2000000004200, segment 70320128 1 2 0x31da0000000b2000000004280]),
  (108,[segment 18178075 12 1 0x2c8722ac03689108ab00da1c322ac03685048ab00da03e22ac0367aec8ab00d9d3822ac0366ed48ab00d9a3222ac03662c08ab00d97ae22ac0365ab48ab00d962c, segment 20448779 1 3 0xc98c000000315a0000000b2000000004300, segment 70320128 1 2 0x31da0000000b2000000004380]),
  (109,[segment 18398075 12 1 0x2c8623176f689108c5dbda1c323176f685048c5dbda03e23176f67aec8c5dbd9d3823176f66ed48c5dbd9a3223176f662c08c5dbd97ae23176f65ab48c5dbd962c, segment 20714591 1 3 0xc98c000000315a0000000b2000000004380, segment 70320128 1 2 0x31db0000000b4000000004400]),
  (110,[segment 18429408 11 1 0xb2148c9af022442326bc087088c9af020c02326bc07ef48c9af01e3a2326bc072dc8c9af01b342326bc066c48c9af0182f2326bc05cb48c9af0162c, segment 20947712 1 3 0xc98c000000315a0000000b2000000004400, segment 70320128 1 2 0x31db0000000b4000000004500]),
  (111,[segment 18383718 10 1 0x2c8523106cc8b148c41b3224323106cc85048c41b3203e23106cc7ae88c41b31cb623106cc6acc8c41b3193023106cc5eb88c41b316ac, segment 21192021 1 3 0xc98c000000315a0000000b2000000004480, segment 70320128 1 2 0x31db0000000b4000000004580]),
  (111,[segment 18560183 9 1 0xb2108d9a5ba243236696e85048d9a5ba03e236696e7ae88d9a5b9cb6236696e6acc8d9a5b9930236696e5eb88d9a5b96ac, segment 21433710 1 2 0x315a0000000b2000000004580, segment 70320128 1 2 0x31db0000000b4000000004600]),
  (112,[segment 18708046 9 1 0xb20c8ebb2722c523aec9c87048ebb27203e23aec9c7ae88ebb271cb623aec9c6acc8ebb27193023aec9c5eb88ebb2716ac, segment 21639244 1 2 0x315a0000000b2000000004600, segment 70320128 1 2 0x31db0000000b4000000004700]),
  (113,[segment 18579707 8 1 0x2c8323701f689088dc07da0be23701f67ae88dc07d9cb623701f66ac88dc07d98af23701f65cb48dc07d962b, segment 21842279 1 2 0x315a0000000b2000000004680, segment 70320128 1 2 0x31da0000000b2000000004780])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb80_096 : Block grid 80 8 96 104 880 :=
  intervalBlock 80 96 b80_096 (by decide +kernel)

def b80_104 : List (ℕ × List Piece) := [
  (114,[segment 18737663 9 1 0xb2088ef4ffa2c523bd3fe87088ef4ffa0be23bd3fe7ae88ef4ff9cb623bd3fe6ac88ef4ff98af23bd3fe5cb48ef4ff962b, segment 21990050 1 2 0x315a0000000b2000000004700, segment 70320128 1 2 0x31da0000000b2000000004800]),
  (114,[segment 18874075 8 1 0x2c8123ffdb687088fff6da0be23ffdb67ae88fff6d9cb623ffdb66ac88fff6d98af23ffdb65cb48fff6d962b, segment 22163331 1 2 0x30da0000000b2000000004780, segment 70320128 1 2 0x31da0000000b2000000004880]),
  (117,[segment 18582605 9 1 0xb0048dc626a346237189a8b0c8dc626a13f237189a7ce88dc6269cb5237189a68c48dc626982e237189a5ab08dc62695aa, segment 22324923 1 3 0xc78800000030da0000000b2000000004800, segment 22381681 1 2 0x315a0000000b2000000004900, segment 70320128 1 2 0x315a0000000b2000000004900]),
  (116,[segment 18951653 10 1 0x2c012425bca8b149096f2a2422425bca82f89096f29eba2425bca72d89096f29ab22425bca62bc9096f2972d2425bca58ac000000552a, segment 22443348 1 2 0x30da0000000b2000000004880, segment 70320128 1 2 0x315a0000000b2000000004980]),
  (117,[segment 19101588 12 1 0x2c01246ef288b1491bbca2244246ef28870491bbca203d246ef2878e491bbca1c35246ef2868c891bbca18af246ef285cb491bbca162b000000154a800000054a9, segment 22391907 1 2 0x30da0000000b2000000004900, segment 70320128 1 2 0x315a0000000b2000000004a00]),
  (119,[segment 20575991 17 1 0xb0009cfb7ba0c1273edee81009cfb7b9fbf273edee7cf49cfb7b9e3b273edee74e49cfb7b9c37273edee6cd49cfb7b9a33273edee64c4000000583000000015ebc000000572e00000015ab4000000562c000000156ac0000004300, segment 22424772 1 2 0x30d90000000b0000000004a00, segment 70320128 1 2 0x30d90000000b0000000004a80]),
  (120,[segment 21036927 17 1 0xae00a07fbf9fbf281fefe7cf8a07fbf9ebd281fefe78eca07fbf9d39281fefe70dca07fbf9b35281fefe68cc0000005932000000162c4000000583000000015ebc000000572e00000015ab4000000562c000000156ac0000004500, segment 22361704 1 2 0x30d90000000b0000000004a80, segment 70320128 1 2 0x30d90000000b0000000004b00]),
  (120,[segment 21471141 20 1 0x2b8028f3f4a7af4a3cfd29e3c28f3f4a76eca3cfd29d3a28f3f4a72e4a3cfd29c3828f3f4a6edca3cfd29b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc000000572e00000015ab4000000562c000000156ac0000004600, segment 22310087 1 2 0x30590000000b0000000004b00, segment 70320128 1 2 0x30d90000000b0000000004b80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb80_104 : Block grid 80 8 104 112 937 :=
  intervalBlock 80 104 b80_104 (by decide +kernel)

def b80_112 : List (ℕ × List Piece) := [
  (121,[segment 21790762 19 1 0xac00a640151e3c299005476eca640151d3a299005472e4a640151c3829900546edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc000000572e00000015ab4000000562c000000156ac0000004780, segment 22594046 1 2 0x30580000000ae000000004b80, segment 70320128 1 2 0x30590000000b0000000004c00]),
  (122,[segment 21963212 18 1 0x2b0029e439874e8a790e61cb929e439870e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb800000056ad000000158b000000055ab000000154a80000004880, segment 23006513 1 2 0x30580000000ae000000004c00, segment 70320128 1 2 0x30580000000ae000000004c80]),
  (122,[segment 22146438 14 1 0x2b0000000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015eb800000056ac000000156ac000000552a000000152a40000004980, segment 23417873 1 2 0x2fd80000000ae000000004c80, segment 70320128 1 2 0x30580000000ae000000004d00]),
  (123,[segment 22491857 13 1 0xaa000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000582f00000015cb4000000562b000000154a80000004a80, segment 23789003 1 2 0x2fd70000000ac000000004d00, segment 70320128 1 2 0x2fd70000000ac000000004d80]),
  (125,[segment 23123259 16 1 0x2a8000000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc000000572e00000015ab4000000562c000000156ac000000552a000000152a40000004b80, segment 70320128 1 2 0x2fd70000000ac000000004e00]),
  (124,[segment 23342556 12 1 0x2a0000000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c000000057ae00000015ab000000055ab000000154a80000004c00, segment 24484399 1 2 0x2f570000000ac000000004e00, segment 70320128 1 2 0x2fd70000000ac000000004e80]),
  (125,[segment 23734855 13 1 0xa6000000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057ae00000015ab000000055ab000000154a80000004d00, segment 24805701 1 2 0x2f560000000aa000000004e80, segment 70320128 1 2 0x2f560000000aa000000004f00]),
  (125,[segment 24004263 11 1 0xa6000000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b000000015eb800000056ac000000156ac0000004d80, segment 25102336 1 2 0x2ed60000000aa000000004f00, segment 70320128 1 2 0x2ed60000000aa000000004f80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb80_112 : Block grid 80 8 112 120 987 :=
  intervalBlock 80 112 b80_112 (by decide +kernel)

def b80_120 : List (ℕ × List Piece) := [
  (126,[segment 24396011 11 1 0xa4000000005b3600000016ad40000005a34000000166cc0000005932000000162c000000057ae00000015ab000000055ab000000154a80000004e80, segment 25390564 1 2 0x2ed50000000a8000000004f80, segment 70320128 1 2 0x2ed50000000a8000000005000]),
  (126,[segment 24769616 12 1 0x290000000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057ae00000015ab4000000562c000000156ac0000004f00, segment 25657326 1 2 0x2e550000000a8000000005000, segment 70320128 1 2 0x2e550000000a8000000005080]),
  (126,[segment 24843463 9 1 0xa2000000005b3600000016ad40000005a34000000166cc0000005931000000160bc000000572d000000158ac0000004f80, segment 25903148 1 2 0x2dd40000000a6000000005080, segment 70320128 1 2 0x2e540000000a6000000005100]),
  (127,[segment 25171644 10 1 0x280000000016cd80000005ab5000000168d000000059b3000000164c800000058b000000015eb800000056ac000000156ac0000005080, segment 26146107 1 2 0x2dd40000000a6000000005100, segment 70320128 1 2 0x2dd40000000a6000000005180]),
  (126,[segment 25340184 8 1 0x278000000016cd80000005ab5000000168d00000005931000000160bc000000572d000000158ac0000005100, segment 26358270 1 2 0x2d530000000a4000000005100, segment 26368460 1 2 0x2d530000000a4000000005180, segment 70320128 1 2 0x2d530000000a4000000005200]),
  (126,[segment 25694475 8 1 0x278000000016ad40000005a34000000166cc0000005932000000162c000000057ae00000015ab00000005180, segment 26563193 1 2 0x2cd20000000a2000000005180, segment 70320128 1 2 0x2d530000000a4000000005200]),
  (127,[segment 25858031 9 1 0x9c000000005ab5000000168d000000059b3000000164c800000058b000000015eb800000056ac000000156ac0000005200, segment 26755393 1 2 0x2cd20000000a2000000005200, segment 70320128 1 2 0x2cd20000000a2000000005280]),
  (127,[segment 26006112 8 1 0x268000000016ad40000005a34000000166cc0000005931000000160bc000000572d000000158ac0000005280, segment 26955708 1 2 0x2c510000000a0000000005280, segment 70320128 1 2 0x2c510000000a0000000005300])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb80_120 : Block grid 80 8 120 128 1011 :=
  intervalBlock 80 120 b80_120 (by decide +kernel)

def b80_128 : List (ℕ × List Piece) := [
  (127,[segment 26334796 10 2 0x19b340000002600000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb4000000562c000000156ac0000005300, segment 70320128 1 2 0x2bd10000000a0000000005300]),
  (127,[segment 26244553 9 2 0x664c000000096000000005a34000000166cc0000005932000000162c4000000583000000015eb800000056ac000000156ac0000005380, segment 70320128 1 2 0x2b5000000009e000000005380]),
  (126,[segment 26132852 8 2 0x1972c0000002500000000168d000000059b3000000164c800000058b000000015eb800000056ac000000156ac0000005380, segment 70320128 1 2 0x2acf00000009c000000005380]),
  (126,[segment 25995399 8 1 0x2500000000168d000000059b3000000164c800000058b1000000160bc000000572d000000158ac0000005400, segment 70320128 1 2 0x2a4e00000009a000000005400]),
  (126,[segment 26173373 9 2 0x654a0000000920000000059b3000000164c800000058b1000000160c000000057af00000015cb4000000562c000000156ac0000005480, segment 70320128 1 2 0x29cd000000098000000005480]),
  (125,[segment 26010174 8 2 0x193240000002400000000166cc0000005932000000162c4000000583000000015eb800000056ac000000156ac0000005480, segment 70320128 1 2 0x694d000000098000000005480]),
  (125,[segment 25405390 6 2 0x191200000002380000000168d00000005931000000160bc000000572d000000158ac0000005500, segment 70320128 1 2 0x28cc000000096000000005500]),
  (123,[segment 25138400 5 2 0x63c700000008c000000005a34000000162c000000057ae00000015aac0000005500, segment 26666126 1 2 0x67cb000000094000000005500, segment 70320128 1 2 0x684b000000094000000005500])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb80_128 : Block grid 80 8 128 136 1005 :=
  intervalBlock 80 128 b80_128 (by decide +kernel)

def b80_136 : List (ℕ × List Piece) := [
  (123,[segment 24247537 4 2 0x18d18000000228000000016ad4000000593000000015eb00000005580, segment 26559350 1 2 0x6749000000090000000005580, segment 70320128 1 2 0x67ca000000092000000005580]),
  (122,[segment 23831771 4 2 0x18b10000000218000000016ad4000000593000000015eb00000005580, segment 26436476 1 2 0x66c800000008e000000005580, segment 70320128 1 2 0x2749000000090000000005580]),
  (121,[segment 24053344 5 2 0x6243000000084000000005a34000000166cc00000058af00000015cb00000005580, segment 70320128 1 2 0x264700000008c000000005580]),
  (121,[segment 22796592 4 2 0x187080000002080000000168cc0000005931000000160b40000005600, segment 26169453 1 3 0x1972c000000654600000008a000000005600, segment 70320128 1 2 0x65c700000008c000000005600]),
  (119,[segment 22155621 3 2 0x61410000000800000000059b1000000160b40000005600, segment 26016190 1 2 0x64c5000000088000000005600, segment 70320128 1 2 0x654600000008a000000005600]),
  (118,[segment 22361279 4 2 0x183000000001f80000000168d00000005931000000160b40000005600, segment 25841943 1 2 0x6444000000086000000005600, segment 70320128 1 2 0x64c5000000088000000005600]),
  (116,[segment 21600085 3 2 0x603f00000007c000000005931000000160b40000005600, segment 25642947 1 2 0x6342000000082000000005600, segment 70320128 1 2 0x63c4000000086000000005600]),
  (114,[segment 20709670 3 2 0x5f3d000000078000000005931000000160b40000005600, segment 25164388 1 2 0x6241000000080000000005600, segment 70320128 1 2 0x6342000000182000000005600])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb80_136 : Block grid 80 8 136 144 954 :=
  intervalBlock 80 136 b80_136 (by decide +kernel)

def b80_144 : List (ℕ × List Piece) := [
  (113,[segment 20851496 3 2 0x5ebc000000076000000005931000000160b40000005600, segment 25137935 1 2 0x61c000000007e000000005600, segment 70320128 1 2 0x6241000000180000000005600]),
  (111,[segment 18417786 2 2 0x178ec0000001d00000000162b40000005600, segment 24351910 1 2 0x60be00000007a000000005600, segment 70320128 1 2 0x61c000000017e000000005600]),
  (110,[segment 19831863 3 2 0x5dba0000000720000000058b000000015eb00000005580, segment 24736271 1 3 0x18304000000603d000000178000000005580, segment 70320128 1 2 0x613f00000017c000000005580]),
  (106,[segment 18460908 2 2 0x172e00000001b8000000015eb00000005580, segment 23839032 1 2 0x5f3b000000174000000005580, segment 70320128 1 1 0x17a000000005580]),
  (106,[segment 18421357 3 2 0x5c3700000006c00000000582f00000015cb00000005580, segment 23851603 1 2 0x5ebb000000174000000005580, segment 70320128 1 2 0x5fbd000000178000000005580]),
  (104,[segment 18325266 3 2 0x5bb600000006a0000000057ae00000015aac0000005500, segment 23821607 1 2 0x5e3a000000172000000005500, segment 70320128 1 2 0x5ebc000000176000000005500]),
  (101,[segment 16408370 2 2 0x16ad0000000198000000015cac0000005500, segment 22244274 1 2 0x5d3800000016e000000005500, segment 70320128 1 1 0x172000000005500]),
  (99,[segment 17945122 2 3 0x5ab5000000168cc0000001900000000158a80000005480, segment 23106489 1 2 0x5c3700000016c000000005480, segment 70320128 1 1 0x170000000005480])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb80_144 : Block grid 80 8 144 152 850 :=
  intervalBlock 80 144 b80_144 (by decide +kernel)

def b80_152 : List (ℕ × List Piece) := [
  (97,[segment 17629803 3 2 0x59b10000000600000000056ad000000156a40000005400, segment 23031730 1 2 0x5bb600000016a000000005400, segment 70320128 1 1 0x16e000000005400]),
  (93,[segment 17202253 2 2 0x162c00000001780000000154a40000005400, segment 70320128 1 1 0x166000000005400]),
  (92,[segment 14309488 2 3 0x583000000015eb80000001680000000154a00000005380, segment 20396703 1 2 0x59b2000000162000000005380, segment 21809532 1 1 0x166000000005380, segment 70320128 1 1 0x168000000005380]),
  (88,[segment 15854877 2 2 0x15cb400000016000000001509c0000005300, segment 21557725 1 1 0x160000000005300, segment 70320128 1 1 0x164000000005300]),
  (85,[segment 14815829 2 2 0x158ac000000150000000014e980000005280, segment 21198396 1 1 0x15c000000005280, segment 70320128 1 1 0x160000000005280]),
  (83,[segment 13406334 2 2 0x156a8000000148000000014c940000005200, segment 20677982 1 2 0x572e000000158000000005200, segment 70320128 1 1 0x15c000000005200]),
  (80,[segment 14724896 3 2 0x54a800000004e0000000053260000001488c0000005100, segment 21727279 1 2 0x562b000000154000000005100, segment 70320128 1 1 0x15a000000005100]),
  (76,[segment 12579008 2 2 0x14e980000001280000000146880000005080, segment 18732079 1 2 0x54a9000000150000000005080, segment 21000298 1 1 0x154000000005080, segment 70320128 1 1 0x154000000005080])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb80_152 : Block grid 80 8 152 160 694 :=
  intervalBlock 80 152 b80_152 (by decide +kernel)

def b80_160 : List (ℕ × List Piece) := [
  (72,[segment 13478221 2 1 0x1200000000144840000005000, segment 19775448 1 1 0x14c000000005000, segment 70320128 1 1 0x150000000005000]),
  (68,[segment 14095221 2 1 0x11000000001407c0000004f00, segment 20642272 1 1 0x148000000004f00, segment 70320128 1 1 0x14c000000004f00]),
  (64,[segment 14289055 2 1 0x100000000013c740000004e00, segment 21278664 1 1 0x144000000004e00, segment 70320128 1 1 0x146000000004e00]),
  (60,[segment 18224783 2 2 0x13e7c0000000f00000000138700000004d00, segment 70320128 1 1 0x140000000004d00]),
  (55,[segment 17379732 2 2 0x138700000000d80000000134680000004c00, segment 70320128 1 1 0x13a000000004c00]),
  (51,[segment 20059723 2 2 0x134680000000c8000000012e5c0000004b00, segment 70320128 1 1 0x136000000004b00]),
  (44,[segment 15831104 2 1 0xb0000000012a540000004980, segment 21368781 1 1 0x12e000000004980, segment 70320128 1 1 0x12e000000004980]),
  (37,[segment 20287950 1 1 0x26000000004800, segment 70320128 1 1 0x126000000004800])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb80_160 : Block grid 80 8 160 168 451 :=
  intervalBlock 80 160 b80_160 (by decide +kernel)

def b80_168 : List (ℕ × List Piece) := [
  (30,[segment 70320128 1 1 0x1e000000004680]),
  (18,[segment 70320128 1 1 0x12000000004380]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb80_168 : Block grid 80 8 168 176 48 :=
  intervalBlock 80 168 b80_168 (by decide +kernel)

def b80_176 : List (ℕ × List Piece) := [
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
theorem cb80_176 : Block grid 80 8 176 184 0 :=
  intervalBlock 80 176 b80_176 (by decide +kernel)

def b80_184 : List (ℕ × List Piece) := [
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
theorem cb80_184 : Block grid 80 8 184 192 0 :=
  intervalBlock 80 184 b80_184 (by decide +kernel)

def b80_192 : List (ℕ × List Piece) := [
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
theorem cb80_192 : Block grid 80 8 192 200 0 :=
  intervalBlock 80 192 b80_192 (by decide +kernel)

def b80_200 : List (ℕ × List Piece) := [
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
theorem cb80_200 : Block grid 80 8 200 208 0 :=
  intervalBlock 80 200 b80_200 (by decide +kernel)

def b80_208 : List (ℕ × List Piece) := [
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
theorem cb80_208 : Block grid 80 8 208 216 0 :=
  intervalBlock 80 208 b80_208 (by decide +kernel)

def b80_216 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (11,[segment 240253 1 1 0x3a5801d53e8d99, segment 322159 0 2 0x3e7c0000000f15, segment 70320128 0 1 0xf94]),
  (19,[segment 702279 3 1 0x404c055ba38e1c0156e8e3668055ba38c98, segment 70320128 0 2 0x447c0000000f10]),
  (23,[segment 1080567 2 1 0x1091020f9ee3868083e7b8c97, segment 70320128 0 3 0x12240000000468c000000110e]),
  (27,[segment 1483175 3 1 0x443c0b50d38e9d02d434e36600b50d38b96, segment 1773056 0 2 0x4a90000000118b, segment 70320128 0 2 0x4a740000000e0a]),
  (28,[segment 1963613 2 1 0x118d03becba386c0efb2e8d18, segment 2244706 0 1 0x1209, segment 70320128 0 1 0x1208]),
  (33,[segment 2313163 4 1 0x118c04697963a7411a5e58e1a0469796325c11a5e58b15, segment 2704959 0 2 0x4e940000001207, segment 70320128 0 2 0x4e940000001206]),
  (35,[segment 2722547 3 1 0x482814c5798e1a05315e6325c14c5798b15, segment 3143917 0 2 0x4e980000001285, segment 70320128 0 2 0x4e840000001004])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb80_216 : Block grid 80 8 216 224 176 :=
  intervalBlock 80 216 b80_216 (by decide +kernel)

def b80_224 : List (ℕ × List Piece) := [
  (37,[segment 3099704 4 1 0x120905e98703a7417a61c0e1a05e9870325c17a61c0b15, segment 70320128 0 2 0x4e700000000d83]),
  (39,[segment 3363659 4 1 0x1208066a6963a7419a9a58e19066a696305819a9a58a94, segment 3998330 0 2 0x50980000001282, segment 70320128 0 2 0x50980000001281]),
  (40,[segment 3787643 4 1 0x120707396f63a741ce5bd8e1907396f630581ce5bd8a94, segment 4394942 0 2 0x50980000001281, segment 70320128 0 2 0x52980000001280]),
  (41,[segment 4208132 5 1 0x4818201b020e1c0806c083664201b020c160806c082a500000004993, segment 4797045 0 2 0x50980000001280, segment 70320128 0 2 0x52980000001280]),
  (41,[segment 4539403 4 1 0x120508a8816386c22a2058d1808a88162e580000004a94, segment 5180884 0 2 0x50980000001280, segment 70320128 0 2 0x52980000001280]),
  (41,[segment 4936593 4 1 0x1204096a722346425a9c88c1700000012c540000004a13, segment 5659936 0 2 0x50980000001280, segment 70320128 0 2 0x52980000001280]),
  (45,[segment 5367983 6 1 0x12030a3d15e366828f4578c9800000012e580000004a94000000126480000004891, segment 6143072 1 2 0x142600000004a000000004180, segment 70320128 1 2 0x142600000004a000000004200]),
  (44,[segment 5689977 5 1 0x480c2b693c8d190ada4f2305c0000004b150000001284c0000004911, segment 6632493 1 2 0x1425000000048000000004200, segment 70320128 1 1 0x4a000000004280])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb80_224 : Block grid 80 8 224 232 328 :=
  intervalBlock 80 224 b80_224 (by decide +kernel)

def b80_232 : List (ℕ × List Piece) := [
  (45,[segment 5874667 6 1 0x11820b347d634640000004c1700000012c540000004a1300000012444000000480f, segment 7070270 1 2 0x13a5000000048000000004200, segment 70320128 1 1 0x4a000000004300]),
  (46,[segment 6319985 6 1 0x1181000000134680000004c1700000012c540000004a1300000012444000000480f, segment 7533168 1 2 0x13a5000000048000000004280, segment 70320128 1 2 0x13a5000000048000000004300]),
  (44,[segment 6813897 5 1 0x46040000004c9900000012c540000004a1300000012444000000480f, segment 8019287 1 1 0x48000000004300, segment 70320128 1 1 0x48000000004380]),
  (46,[segment 6738602 5 1 0x44040000004c1700000012c540000004a120000001223c000000470d, segment 8421256 1 2 0x1324000000046000000004300, segment 70320128 1 2 0x1324000000046000000004400]),
  (45,[segment 6929484 5 1 0x42040000004c1700000012c50000000499100000012038000000468c, segment 8857235 1 2 0x12a3000000044000000004300, segment 70320128 1 1 0x46000000004400]),
  (44,[segment 8827991 4 1 0x108000000012a540000004a140000001264c0000004300, segment 9290108 1 1 0x44000000004400, segment 70320128 1 1 0x44000000004480]),
  (46,[segment 9473604 5 1 0x40000000004a140000001264c0000004912000000122440000004400, segment 70320128 1 2 0x1222000000042000000004400]),
  (47,[segment 9876872 5 1 0x3e000000004993000000124480000004891000000120400000004500, segment 70320128 1 2 0x11a1000000040000000004500])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb80_232 : Block grid 80 8 232 240 363 :=
  intervalBlock 80 232 b80_232 (by decide +kernel)

def b80_240 : List (ℕ × List Piece) := [
  (45,[segment 10257968 3 1 0x3c000000004993000000124480000004580, segment 70320128 1 1 0x40000000004580]),
  (46,[segment 10487422 3 1 0x3a000000004993000000124480000004680, segment 70320128 1 1 0x3e000000004680]),
  (47,[segment 10748611 5 1 0x3800000000491200000012244000000481000000011e3c0000004680, segment 70320128 1 2 0x101e00000003a000000004680]),
  (44,[segment 11039835 2 2 0x1366c0000000d00000000124480000004700, segment 70320128 1 1 0x38000000004700]),
  (43,[segment 11313464 2 2 0x134680000000c80000000122440000004700, segment 70320128 1 1 0x36000000004700]),
  (42,[segment 10959652 1 2 0x4c99000000030000000004780, segment 70320128 1 1 0x132000000004780]),
  (41,[segment 10565329 2 2 0x12e5c0000000b00000000124480000004780, segment 70320128 1 1 0x130000000004780]),
  (39,[segment 10776368 2 2 0x12c580000000a80000000122440000004700, segment 70320128 1 1 0x12e000000004700])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb80_240 : Block grid 80 8 240 248 347 :=
  intervalBlock 80 240 b80_240 (by decide +kernel)

def b80_248 : List (ℕ × List Piece) := [
  (37,[segment 10856931 1 3 0x12a540000004a14000000026000000004700, segment 70320128 1 1 0x12a000000004700]),
  (35,[segment 9405911 1 2 0x4992000000022000000004700, segment 70320128 1 1 0x126000000004700]),
  (32,[segment 8629595 1 2 0x489000000001e000000004680, segment 70320128 1 1 0x122000000004680]),
  (30,[segment 9291485 2 2 0x11e38000000068000000011a340000004600, segment 70320128 1 1 0x120000000004600]),
  (25,[segment 9191165 1 3 0x11a34000000460b000000114000000004500, segment 70320128 1 1 0x11a000000004500]),
  (20,[segment 7734221 1 2 0x4509000000110000000004400, segment 70320128 1 1 0x114000000004400]),
  (15,[segment 70320128 1 2 0x438700000010c000000004300]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb80_248 : Block grid 80 8 248 256 194 :=
  intervalBlock 80 248 b80_248 (by decide +kernel)

def b80_256 : List (ℕ × List Piece) := [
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
theorem cb80_256 : Block grid 80 8 256 264 0 :=
  intervalBlock 80 256 b80_256 (by decide +kernel)

def b80_264 : List (ℕ × List Piece) := [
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
theorem cb80_264 : Block grid 80 8 264 272 0 :=
  intervalBlock 80 264 b80_264 (by decide +kernel)

def b80_272 : List (ℕ × List Piece) := [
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
theorem cb80_272 : Block grid 80 8 272 280 0 :=
  intervalBlock 80 272 b80_272 (by decide +kernel)

def b80_280 : List (ℕ × List Piece) := [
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
theorem cb80_280 : Block grid 80 8 280 288 0 :=
  intervalBlock 80 280 b80_280 (by decide +kernel)

def b80_288 : List (ℕ × List Piece) := [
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
theorem cb80_288 : Block grid 80 8 288 296 0 :=
  intervalBlock 80 288 b80_288 (by decide +kernel)

def b80_296 : List (ℕ × List Piece) := [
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
theorem cb80_296 : Block grid 80 8 296 304 0 :=
  intervalBlock 80 296 b80_296 (by decide +kernel)

def b80_304 : List (ℕ × List Piece) := [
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
theorem cb80_304 : Block grid 80 8 304 312 0 :=
  intervalBlock 80 304 b80_304 (by decide +kernel)

def b80_312 : List (ℕ × List Piece) := [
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
theorem cb80_312 : Block grid 80 8 312 320 0 :=
  intervalBlock 80 312 b80_312 (by decide +kernel)

def b80_320 : List (ℕ × List Piece) := [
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
theorem cb80_320 : Block grid 80 8 320 328 0 :=
  intervalBlock 80 320 b80_320 (by decide +kernel)

def b80_328 : List (ℕ × List Piece) := [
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
theorem cb80_328 : Block grid 80 8 328 336 0 :=
  intervalBlock 80 328 b80_328 (by decide +kernel)

def b80_336 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (12,[segment 70320128 1 1 0x10a000000004280]),
  (19,[segment 5085972 1 2 0x4489000000110000000004400, segment 70320128 1 1 0x112000000004400])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb80_336 : Block grid 80 8 336 344 31 :=
  intervalBlock 80 336 b80_336 (by decide +kernel)

def b80_344 : List (ℕ × List Piece) := [
  (24,[segment 8199446 1 2 0x460b000000114000000004500, segment 70320128 1 1 0x118000000004500]),
  (28,[segment 10604091 1 3 0x11e3c000000470d000000018000000004580, segment 70320128 1 1 0x11e000000004580]),
  (32,[segment 10385767 1 3 0x12244000000480f00000001c000000004680, segment 70320128 1 1 0x122000000004680]),
  (35,[segment 9531606 1 3 0x1264c0000004911000000020000000004700, segment 11041254 1 1 0x126000000004700, segment 70320128 1 1 0x126000000004700]),
  (37,[segment 11275484 1 3 0x12a540000004a13000000024000000004700, segment 70320128 1 1 0x12a000000004700]),
  (39,[segment 10170040 1 2 0x4b15000000028000000004780, segment 11987371 1 1 0x12c000000004780, segment 70320128 1 1 0x12e000000004780]),
  (41,[segment 11134433 2 2 0x12e5c0000000b00000000124480000004780, segment 70320128 1 1 0x130000000004780]),
  (42,[segment 11581996 1 2 0x4c99000000030000000004780, segment 70320128 1 1 0x132000000004780])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb80_344 : Block grid 80 8 344 352 278 :=
  intervalBlock 80 344 b80_344 (by decide +kernel)

def b80_352 : List (ℕ × List Piece) := [
  (44,[segment 11732917 2 2 0x134680000000c80000000124480000004780, segment 70320128 1 1 0x36000000004780]),
  (45,[segment 11376194 2 2 0x1366c0000000d000000001264c0000004780, segment 70320128 1 1 0x38000000004780]),
  (46,[segment 11339656 3 1 0x38000000004993000000124480000004700, segment 70320128 1 1 0x3c000000004700]),
  (47,[segment 11195471 3 1 0x3a000000004993000000124480000004700, segment 70320128 1 1 0x3e000000004700]),
  (47,[segment 10861746 3 1 0x3c000000004993000000124480000004680, segment 70320128 1 1 0x40000000004680]),
  (47,[segment 10494278 3 1 0x3e000000004a140000001264c0000004600, segment 10729980 1 1 0x42000000004600, segment 70320128 1 1 0x42000000004600]),
  (46,[segment 10104675 3 1 0x40000000004a140000001264c0000004500, segment 10377270 1 1 0x44000000004500, segment 70320128 1 1 0x44000000004500]),
  (45,[segment 9694427 3 1 0x42000000004a95000000128500000004400, segment 10022078 1 1 0x44000000004480, segment 70320128 1 1 0x46000000004480])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb80_352 : Block grid 80 8 352 360 367 :=
  intervalBlock 80 352 b80_352 (by decide +kernel)

def b80_360 : List (ℕ × List Piece) := [
  (49,[segment 9266778 8 1 0x110000000012c580000004a95000000128500000004993000000124480000004891000000120400000004300, segment 70320128 1 2 0x1324000000046000000004480]),
  (47,[segment 7473008 5 1 0x46040000004c1700000012c540000004a120000001223c000000470d, segment 9167532 1 2 0x1325000000048000000004380, segment 70320128 1 1 0x48000000004480]),
  (47,[segment 7025434 5 1 0x46040000004c9800000012e540000004a120000001223c000000470d, segment 8768307 1 2 0x13a5000000048000000004300, segment 70320128 1 1 0x4a000000004400]),
  (48,[segment 6786835 5 1 0x48040000004c9800000012e580000004a9300000012440000000478e, segment 8325331 1 2 0x142600000004a000000004300, segment 70320128 1 2 0x142600000004a000000004400]),
  (46,[segment 6583158 5 1 0x48040000004c1700000012c540000004a1300000012444000000480f, segment 7849103 1 2 0x142600000004a000000004280, segment 70320128 1 1 0x4a000000004380]),
  (44,[segment 6418241 4 1 0x12820000001305c0000004b150000001284c0000004911, segment 7452192 1 1 0x4a000000004280, segment 70320128 1 1 0x4c000000004300]),
  (45,[segment 5935583 5 1 0x4a0c2d48ef8d190000001305c0000004b150000001284c0000004911, segment 6964469 1 2 0x14a700000004c000000004200, segment 70320128 1 1 0x4c000000004280]),
  (43,[segment 5717050 4 1 0x12830ae787434642b9e1d0c1700000012c540000004a13, segment 6499613 1 1 0x4c000000004180, segment 70320128 1 1 0x4c000000004200])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb80_360 : Block grid 80 8 360 368 369 :=
  intervalBlock 80 360 b80_360 (by decide +kernel)

def b80_368 : List (ℕ × List Piece) := [
  (45,[segment 5283309 6 1 0x12840a13bda386c284ef68d190a13bda305c0000004b150000001284c0000004912, segment 6022245 1 2 0x14a700000004c000000004100, segment 70320128 1 2 0x152700000004c000000004180]),
  (43,[segment 4916177 6 1 0x128509607a23a742581e88e1c09607a236642581e88c1709607a22c540000004a14, segment 5534225 0 2 0x549c0000001300, segment 70320128 0 2 0x549c0000001300]),
  (43,[segment 4622441 7 1 0x4c182344348e9d08d10d238702344348d9a08d10d232602344348b9600000012a540000004a14, segment 5112694 0 2 0x549c0000001300, segment 70320128 0 2 0x549c0000001300]),
  (42,[segment 4035711 5 1 0x4a1c1eca3f8f1e07b28fe3a741eca3f8e1907b28fe30581eca3f8a94, segment 4731864 0 2 0x529c0000001300, segment 70320128 0 2 0x549c0000001300]),
  (39,[segment 3553420 2 1 0x128806c71183c681b1c460c96, segment 4309456 0 2 0x529c0000001302, segment 70320128 0 1 0x1300]),
  (39,[segment 3304468 4 1 0x1289064d8283c7819360a0e9a064d828325c19360a0b15, segment 3898783 0 2 0x529c0000001303, segment 70320128 0 2 0x549c0000001302]),
  (37,[segment 3016478 4 1 0x128a05c0e3c3a6c17038f0d1805c0e3c2e5817038f0a95, segment 70320128 0 2 0x506c0000000d04]),
  (35,[segment 2597817 3 1 0x4a2c13d1dc8e9c04f4772366013d1dc8b96, segment 3024325 0 2 0x509c0000001306, segment 70320128 0 2 0x50700000000d85])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb80_368 : Block grid 80 8 368 376 323 :=
  intervalBlock 80 368 b80_368 (by decide +kernel)

def b80_376 : List (ℕ × List Piece) := [
  (32,[segment 2190245 3 1 0x483410b5d28e9c042d74a366010b5d28b96, segment 2573597 0 2 0x4e980000001288, segment 70320128 0 2 0x50880000001087]),
  (30,[segment 1766943 3 1 0x46380d7b0f8f1e035ec3e3a680d7b0f8c97, segment 2105712 0 2 0x4e98000000128a, segment 70320128 0 2 0x4c680000000c89]),
  (25,[segment 1450677 2 1 0x119002c456a38680b115a8c98, segment 70320128 0 1 0x120c]),
  (21,[segment 1034983 2 1 0x111201f95ce386c07e5738d19, segment 70320128 0 1 0x118f]),
  (16,[segment 534902 2 1 0x101501052ec3a740414bb0d99, segment 70320128 0 1 0x1092]),
  (8,[segment 136525 2 1 0xe980042a9a366c010aa68d1a, segment 70320128 0 1 0xf17]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb80_376 : Block grid 80 8 376 384 132 :=
  intervalBlock 80 376 b80_376 (by decide +kernel)

def b80_384 : List (ℕ × List Piece) := [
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
theorem cb80_384 : Block grid 80 8 384 392 0 :=
  intervalBlock 80 384 b80_384 (by decide +kernel)

def b80_392 : List (ℕ × List Piece) := [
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
theorem cb80_392 : Block grid 80 8 392 400 0 :=
  intervalBlock 80 392 b80_392 (by decide +kernel)

def b80_400 : List (ℕ × List Piece) := [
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
theorem cb80_400 : Block grid 80 8 400 408 0 :=
  intervalBlock 80 400 b80_400 (by decide +kernel)

def b80_408 : List (ℕ × List Piece) := [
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
theorem cb80_408 : Block grid 80 8 408 416 0 :=
  intervalBlock 80 408 b80_408 (by decide +kernel)

def b80_416 : List (ℕ × List Piece) := [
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
theorem cb80_416 : Block grid 80 8 416 424 0 :=
  intervalBlock 80 416 b80_416 (by decide +kernel)

def b80_424 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (13,[segment 70320128 1 1 0xc000000004280]),
  (26,[segment 70320128 1 1 0x1a000000004580]),
  (35,[segment 18758974 2 1 0x880000000120400000004780, segment 70320128 1 1 0x124000000004780]),
  (42,[segment 21297720 2 1 0xa800000001264c0000004900, segment 70320128 1 1 0x12c000000004900]),
  (49,[segment 20604302 2 2 0x132640000000c0000000012c580000004a80, segment 70320128 1 1 0x134000000004a80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb80_424 : Block grid 80 8 424 432 165 :=
  intervalBlock 80 424 b80_424 (by decide +kernel)

def b80_432 : List (ℕ × List Piece) := [
  (54,[segment 13095902 2 1 0xd80000000134680000004c00, segment 18328641 1 1 0x138000000004c00, segment 70320128 1 1 0x13a000000004c00]),
  (59,[segment 15023221 2 2 0x13c780000000e80000000138700000004d00, segment 19316655 1 1 0x13e000000004d00, segment 70320128 1 1 0x140000000004d00]),
  (63,[segment 15615861 2 2 0x140800000000f8000000013c780000004e00, segment 70320128 1 1 0x142000000004e00]),
  (68,[segment 18931886 3 3 0x1468c0000005122000000042000000004f9f00000013c780000004e80, segment 70320128 1 1 0x14a000000004e80]),
  (71,[segment 14904347 2 2 0x14a940000001180000000142800000004f80, segment 20779008 1 1 0x14c000000004f80, segment 70320128 1 1 0x14e000000004f80]),
  (75,[segment 14038603 2 2 0x14e9c0000001280000000146880000005080, segment 19826516 1 1 0x150000000005080, segment 70320128 1 1 0x152000000005080]),
  (78,[segment 16068522 2 2 0x152a400000013800000001488c0000005100, segment 20833993 1 1 0x154000000005100, segment 70320128 1 1 0x158000000005100]),
  (82,[segment 17469183 2 3 0x55ab000000154a4000000140000000014a900000005180, segment 70320128 1 1 0x15a000000005180])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb80_432 : Block grid 80 8 432 440 550 :=
  intervalBlock 80 432 b80_432 (by decide +kernel)

def b80_440 : List (ℕ × List Piece) := [
  (84,[segment 16113490 2 2 0x158ac000000150000000014c940000005200, segment 21847472 1 1 0x15c000000005200, segment 70320128 1 1 0x160000000005200]),
  (87,[segment 14658584 2 2 0x15ab000000015800000001509c0000005300, segment 20853524 1 1 0x15e000000005300, segment 70320128 1 1 0x162000000005300]),
  (90,[segment 15587564 2 2 0x15eb80000001680000000152a00000005380, segment 21182823 1 1 0x162000000005380, segment 70320128 1 1 0x166000000005380]),
  (94,[segment 16283817 3 2 0x58af00000005c00000000562c000000154a00000005380, segment 22466400 1 2 0x5ab4000000166000000005380, segment 70320128 1 1 0x16a000000005380]),
  (96,[segment 16808731 2 3 0x59b3000000164c40000001800000000156a40000005400, segment 22591385 1 2 0x5b35000000168000000005400, segment 70320128 1 1 0x16c000000005400]),
  (97,[segment 17201980 2 2 0x166c80000001880000000158a80000005480, segment 22682187 1 1 0x16c000000005480, segment 70320128 1 1 0x170000000005480]),
  (101,[segment 17492836 2 3 0x5b3600000016ad0000000198000000015aac0000005500, segment 22742198 1 2 0x5cb800000016e000000005500, segment 70320128 1 1 0x172000000005500]),
  (103,[segment 17700094 3 2 0x5b350000000680000000057ae00000015aac0000005500, segment 23469121 1 2 0x5db9000000170000000005500, segment 70320128 1 1 0x176000000005500])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb80_440 : Block grid 80 8 440 448 752 :=
  intervalBlock 80 440 b80_440 (by decide +kernel)

def b80_448 : List (ℕ × List Piece) := [
  (105,[segment 17839029 3 2 0x5c3600000006a00000000582f00000015cb00000005580, segment 23507690 1 2 0x5e3a000000172000000005580, segment 70320128 1 1 0x178000000005580]),
  (107,[segment 19382673 3 2 0x5cb800000006e00000000582f00000015cb00000005580, segment 24048314 1 2 0x5f3c000000176000000005580, segment 70320128 1 2 0x603e00000017a000000005580]),
  (108,[segment 17956435 2 2 0x174e40000001c00000000160b40000005600, segment 23484544 1 2 0x5fbc000000176000000005600, segment 24080700 1 1 0x17c000000005600, segment 70320128 1 1 0x17c000000005600]),
  (111,[segment 19333683 3 2 0x5dba000000072000000005931000000160b40000005600, segment 24523685 1 2 0x60be00000007a000000005600, segment 70320128 1 2 0x61c000000017e000000005600]),
  (113,[segment 19258577 3 2 0x5ebc000000076000000005931000000160b40000005600, segment 24539321 1 3 0x1870c000000613f00000007c000000005600, segment 70320128 1 2 0x6241000000180000000005600]),
  (114,[segment 20364894 3 2 0x5f3d000000078000000005931000000160b40000005600, segment 25156472 1 2 0x6241000000080000000005600, segment 70320128 1 2 0x62c2000000182000000005600]),
  (116,[segment 21303353 3 3 0x181000000005fbe00000007a000000005931000000160b40000005600, segment 25240616 1 2 0x6342000000082000000005600, segment 70320128 1 2 0x63c3000000084000000005600]),
  (117,[segment 22103708 3 3 0x18304000000603f00000007c000000005931000000160b40000005600, segment 25598315 1 2 0x63c3000000084000000005600, segment 70320128 1 2 0x6444000000086000000005600])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb80_448 : Block grid 80 8 448 456 891 :=
  intervalBlock 80 448 b80_448 (by decide +kernel)

def b80_456 : List (ℕ × List Piece) := [
  (119,[segment 22788625 4 3 0x6142000000183040000002000000000168d00000005931000000160b40000005600, segment 25781375 1 2 0x64c5000000088000000005600, segment 70320128 1 2 0x64c600000008a000000005600]),
  (121,[segment 22589406 4 2 0x187080000002080000000168cc0000005931000000160b40000005600, segment 25947135 1 3 0x1972c000000654600000008a000000005600, segment 70320128 1 2 0x65c700000008c000000005600]),
  (121,[segment 23173762 4 2 0x1890c000000210000000016ad40000005931000000160b40000005600, segment 26115629 1 2 0x65c700000008c000000005600, segment 70320128 1 2 0x664800000008e000000005600]),
  (122,[segment 23679260 4 2 0x18b10000000218000000016ad40000005931000000160b40000005600, segment 26269989 1 2 0x664800000008e000000005600, segment 70320128 1 2 0x66c9000000090000000005600]),
  (123,[segment 24705800 5 3 0x18d1800000062c5000000088000000005a34000000164c4000000582f00000015cb00000005580, segment 70320128 1 2 0x6749000000090000000005580]),
  (124,[segment 24501018 4 3 0x63c700000018d180000002280000000166c800000058af00000015cb00000005580, segment 26527122 1 2 0x67ca000000092000000005580, segment 70320128 1 2 0x284b000000094000000005580]),
  (125,[segment 24834351 4 3 0x644800000018f1c0000002300000000166c800000058af00000015cb00000005580, segment 26632946 1 2 0x684b000000094000000005580, segment 70320128 1 2 0x68cc000000096000000005580]),
  (125,[segment 25568861 6 3 0x64c9000000191200000002380000000168d000000059b3000000160bc000000572d000000158ac0000005500, segment 26722871 1 2 0x68cc000000096000000005500, segment 70320128 1 2 0x694d000000098000000005500])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb80_456 : Block grid 80 8 456 464 980 :=
  intervalBlock 80 456 b80_456 (by decide +kernel)

def b80_464 : List (ℕ × List Piece) := [
  (127,[segment 25372122 6 2 0x19324000000240000000016ad400000059b2000000162c000000057ad000000158ac0000005500, segment 26804282 1 2 0x29cd000000098000000005500, segment 70320128 1 2 0x29cd000000098000000005500]),
  (127,[segment 25963752 8 2 0x195280000002480000000168d000000059b3000000164c800000058b000000015eb800000056ac000000156ac0000005480, segment 70320128 1 2 0x2a4e00000009a000000005480]),
  (127,[segment 26118156 8 2 0x1972c0000002500000000168d000000059b3000000164c800000058b000000015eb800000056ac000000156ac0000005400, segment 70320128 1 2 0x2acf00000009c000000005400]),
  (127,[segment 26207495 9 2 0x664c000000096000000005a34000000166cc0000005932000000162c4000000582f00000015cb4000000562c000000156ac0000005380, segment 70320128 1 2 0x2b5000000009e000000005380]),
  (128,[segment 26051822 8 1 0x260000000016ad40000005a34000000166cc0000005931000000160bc000000572d000000158ac0000005380, segment 27004743 1 2 0x2bd000000009e000000005380, segment 70320128 1 2 0x2bd10000000a0000000005380]),
  (128,[segment 26130894 9 1 0x9a000000005ab5000000168d000000059b3000000164c800000058b000000015eb800000056ac000000156ac0000005300, segment 26996535 1 2 0x2c510000000a0000000005300, segment 70320128 1 2 0x2c510000000a0000000005300]),
  (128,[segment 25831459 8 1 0x270000000016ad40000005a34000000166cc0000005931000000160bc000000572d000000158ac0000005280, segment 26838533 1 2 0x2cd20000000a2000000005280, segment 70320128 1 2 0x2cd20000000a2000000005300]),
  (127,[segment 25920731 9 1 0x9e000000005ab5000000168d000000059b3000000164c800000058b1000000160bc000000572d000000158b00000005200, segment 26668083 1 2 0x2cd20000000a2000000005200, segment 70320128 1 2 0x2d530000000a4000000005280])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb80_464 : Block grid 80 8 464 472 1019 :=
  intervalBlock 80 464 b80_464 (by decide +kernel)

def b80_472 : List (ℕ × List Piece) := [
  (127,[segment 25539821 9 1 0x9e000000005ab5000000168d000000059b3000000164c800000058b000000015eb800000056ac000000156ac0000005180, segment 26475795 1 2 0x2d530000000a4000000005180, segment 70320128 1 2 0x2d530000000a4000000005200]),
  (127,[segment 25369187 9 1 0xa0000000005ab5000000168d000000059b3000000164c800000058b000000015eb800000056ac000000156ac0000005100, segment 26272235 1 2 0x2dd40000000a6000000005100, segment 70320128 1 2 0x2dd40000000a6000000005180]),
  (126,[segment 24896660 8 1 0x288000000016cd80000005ab5000000168d00000005931000000160bc000000572d000000158ac0000005000, segment 26014679 1 2 0x2dd40000000a6000000005080, segment 70320128 1 2 0x2e540000000a6000000005180]),
  (127,[segment 24703967 10 1 0x288000000016cd80000005ab5000000168d000000059b3000000164c4000000582f00000015cb4000000562b000000154a80000004f80, segment 25819789 1 2 0x2e550000000a8000000005080, segment 70320128 1 2 0x2e550000000a8000000005100]),
  (127,[segment 24494569 11 1 0xa4000000005b3600000016ad40000005a34000000166cc0000005932000000162c000000057ae00000015ab000000055ab000000154a80000004f00, segment 25570639 1 2 0x2ed50000000a8000000005000, segment 70320128 1 2 0x2ed50000000a8000000005080]),
  (126,[segment 24268105 10 1 0x298000000016cd80000005ab5000000168d000000059b3000000164c800000058b000000015eb800000056ac000000156ac0000004e80, segment 25301829 1 2 0x2ed60000000aa000000004f80, segment 70320128 1 2 0x2ed60000000aa000000005000]),
  (126,[segment 23993791 13 1 0xa6000000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160bc000000572d000000158b000000055ab000000154a80000004d80, segment 25022257 1 2 0x2f560000000aa000000004f00, segment 70320128 1 2 0x2f560000000aa000000004f80]),
  (125,[segment 23718054 14 1 0x2a0000000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc000000572e00000015ab4000000562c000000156ac0000004d00, segment 24718363 1 2 0x2f570000000ac000000004e80, segment 70320128 1 2 0x2fd70000000ac000000004f00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb80_472 : Block grid 80 8 472 480 1011 :=
  intervalBlock 80 472 b80_472 (by decide +kernel)

def b80_480 : List (ℕ × List Piece) := [
  (125,[segment 23418859 15 1 0xaa000000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb800000056ad000000158b000000055ab000000154a80000004c00, segment 24402396 1 2 0x2fd70000000ac000000004e00, segment 70320128 1 2 0x2fd70000000ac000000004e80]),
  (124,[segment 22808114 13 1 0xaa000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c000000057ae00000015ab000000055ab000000154a80000004b00, segment 24062120 1 2 0x2fd70000000ac000000004d80, segment 70320128 1 2 0x2fd80000000ae000000004e00]),
  (123,[segment 22618921 15 1 0xac000000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb800000056ad000000158b000000055ab000000154a80000004a80, segment 23703817 1 2 0x2fd80000000ae000000004d00, segment 70320128 1 2 0x30580000000ae000000004d80]),
  (123,[segment 22046500 16 1 0x2b002a0ce4872e40000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc000000572d000000158b000000055ab000000154a80000004980, segment 23318436 1 2 0x30580000000ae000000004c80, segment 70320128 1 2 0x30580000000ae000000004d00]),
  (122,[segment 22106988 17 1 0xae00a8a9b61d3a2a2a6d872e4a8a9b61c382a2a6d86edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc000000572e00000015ab4000000562c000000156ac0000004880, segment 22918678 1 2 0x30590000000b0000000004c00, segment 70320128 1 2 0x30d90000000b0000000004c80]),
  (122,[segment 21949155 19 1 0xae00a775719e3c29dd5c676eca775719d3a29dd5c672e4a775719c3829dd5c66edca775719b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc000000572e00000015ab4000000562c000000156ac0000004780, segment 22489901 1 2 0x30d90000000b0000000004b80, segment 70320128 1 2 0x30d90000000b0000000004c00]),
  (121,[segment 21410139 19 1 0xae00a358ad9fbf28d62b67cf8a358ad9ebd28d62b678f0a358ad9dbb28d62b674e4a358ad9c3728d62b66cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb800000056ad000000158b00000004600, segment 22427112 1 2 0x30d90000000b0000000004b00, segment 70320128 1 2 0x30d90000000b0000000004b80]),
  (120,[segment 21212345 16 1 0x2c0028759728100a1d65c9fbf28759727cf8a1d65c9ebc287597276e8a1d65c9cb828759726ed8a1d65c9ab4000000166cc0000005932000000162c4000000583000000015ebc000000572e00000015ab40000004500, segment 22506015 1 2 0x30da0000000b2000000004a80, segment 70320128 1 2 0x315a0000000b2000000004b00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb80_480 : Block grid 80 8 480 488 980 :=
  intervalBlock 80 480 b80_480 (by decide +kernel)

def b80_488 : List (ℕ × List Piece) := [
  (119,[segment 20442165 14 1 0x2c0026fd86a85089bf61aa0c126fd86a80fc9bf61a9f3c26fd86a76e49bf61a9c3626fd86a6ad09bf61a99b226fd86a62c000000057af00000015cb800000056ad000000158b00000004300, segment 22552768 1 2 0x30da0000000b2000000004a00, segment 70320128 1 2 0x315a0000000b2000000004a80]),
  (117,[segment 19096914 11 1 0xb00491b2a922c5246caa4890891b2a920be246caa47ae891b2a91cb6246caa46ac891b2a918af246caa45cb491b2a9162b000000154a800000054a9, segment 22570140 1 2 0x30da0000000b2000000004900, segment 70320128 1 2 0x315a0000000b2000000004a00]),
  (116,[segment 18982745 8 1 0x2c812434eb2890890d3aca0be2434eb27ae490d3ac9c352434eb268c490d3ac982e2434eb25ab090d3ac95aa, segment 22560753 1 2 0x30da0000000b2000000004880, segment 70320128 1 2 0x31da0000000b2000000004980]),
  (116,[segment 18982227 9 1 0xb20490d2a9a3462434aa6890c90d2a9a13f2434aa67ce890d2a99cb62434aa66ac890d2a998af2434aa65cb490d2a9962b, segment 22491602 1 2 0x315a0000000b2000000004800, segment 70320128 1 2 0x31db0000000b4000000004900]),
  (115,[segment 18930169 8 1 0x2c81241b3f28908906cfca0be241b3f27ae8906cfc9cb6241b3f26ac8906cfc98af241b3f25cb4906cfc962b, segment 22360041 1 2 0x315b0000000b4000000004780, segment 70320128 1 2 0x31db0000000b4000000004880]),
  (114,[segment 18808456 8 1 0x2c8223dfd1089088f7f4420be23dfd107ae88f7f441cb623dfd106ac88f7f4418af23dfd105cb48f7f44162b, segment 22190774 1 2 0x315b0000000b4000000004700, segment 70320128 1 2 0x31db0000000b4000000004800]),
  (113,[segment 18648733 8 1 0x2c832391d3a89088e474ea0be2391d3a7ae88e474e9cb62391d3a6ac88e474e98af2391d3a5cb48e474e962b, segment 21995304 1 2 0x315b0000000b4000000004680, segment 70320128 1 2 0x31db0000000b4000000004780]),
  (113,[segment 19015322 9 1 0xb40c91134d22432444d34850491134d203e2444d347ae891134d1cb62444d346acc91134d19302444d345eb891134d16ac, segment 21810139 1 2 0x31db0000000b4000000004600, segment 70320128 1 2 0x325b0000000b4000000004680])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb80_488 : Block grid 80 8 488 496 923 :=
  intervalBlock 80 488 b80_488 (by decide +kernel)

def b80_496 : List (ℕ × List Piece) := [
  (112,[segment 18861813 9 1 0xb4108fe77aa24323f9dea85048fe77aa03e23f9dea7ae88fe77a9cb623f9dea6acc8fe77a993023f9dea5eb88fe77a96ac, segment 21624902 1 2 0x31db0000000b4000000004580, segment 70320128 1 2 0x325b0000000b4000000004600]),
  (110,[segment 18693736 9 1 0xb4148e9f3422c523a7cd087088e9f3420bf23a7cd07cec8e9f341d3723a7cd06cd08e9f3419b123a7cd060bc8e9f34172d, segment 21377097 1 2 0x31db0000000b4000000004480, segment 70320128 1 2 0x325b0000000b4000000004580]),
  (109,[segment 18863641 11 1 0xb4148feb0ca24423fac32870c8feb0ca14223fac3283008feb0c9fbd23fac3278e88feb0c9cb723fac326cd08feb0c99b223fac3262c08feb0c97ae, segment 21166359 1 2 0x31db0000000b4000000004400, segment 70320128 1 2 0x325b0000000b4000000004480]),
  (108,[segment 18601850 10 1 0x2d06237aef489108debbd21c2237aef483008debbd1fbd237aef478e88debbd1cb7237aef46cd08debbd19b2237aef462c08debbd17ae, segment 20917591 1 2 0x31db0000000b4000000004380, segment 70320128 1 2 0x325b0000000b4000000004400]),
  (106,[segment 18319467 9 1 0xb41c8bc435a24422f10d685048bc435a03e22f10d67aec8bc4359d3822f10d66ed48bc4359a3222f10d662c08bc43597ae, segment 20642477 1 2 0x31db0000000b4000000004280, segment 70320128 1 2 0x325b0000000b4000000004380]),
  (105,[segment 18254144 10 1 0x2d0822d128089108b44a021c322d128085048b44a0203e22d12807aec8b44a01d3822d12806ed48b44a01a3322d128064c48b44a0182f, segment 20379454 1 2 0x31db0000000b4000000004200, segment 70320128 1 2 0x31db0000000b4000000004280]),
  (104,[segment 18009089 10 1 0x2d0922598028910896600a1c322598028504896600a03e22598027aec8966009d3822598026ed48966009a33225980264c4896600982f, segment 20090886 1 2 0x31db0000000b4000000004180, segment 70320128 1 2 0x31db0000000b4000000004200]),
  (100,[segment 17677904 8 1 0x2c8a21b7ca0850486df28203e21b7ca07aec86df281d3821b7ca06ed486df281a3321b7ca064c486df28182f, segment 19789383 0 3 0x32630000000c56c0000002d00, segment 70320128 0 2 0xc76c0000002d00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb80_496 : Block grid 80 8 496 504 854 :=
  intervalBlock 80 496 b80_496 (by decide +kernel)

def b80_504 : List (ℕ × List Piece) := [
  (99,[segment 17479731 9 1 0xb22c855c19a24421570668504855c19a03f21570667cf0855c199db9215706670d8855c199ab4215706666c8855c1998b0, segment 19486581 0 2 0xc5680000002c80, segment 70320128 0 2 0xc7680000002c80]),
  (99,[segment 16947185 9 1 0xb234814bf8a2442052fe28708814bf8a0bf2052fe27cf0814bf89db92052fe270d8814bf89ab32052fe264c4814bf8982f, segment 19166960 0 2 0xc5680000002c80, segment 70320128 0 2 0xc7680000002c80]),
  (97,[segment 16867448 10 1 0x2c8e202c0f0891080b03c21c3202c0f0850480b03c203f202c0f07cf080b03c1db9202c0f070d880b03c1ab4202c0f066c880b03c18b0, segment 18834868 0 2 0xc5680000002c82, segment 70320128 0 2 0xc5680000002c81]),
  (95,[segment 16589777 9 1 0xb23c7e91e8a2441fa47a285047e91e8a03f1fa47a27cf07e91e89db91fa47a270d87e91e89ab41fa47a266c87e91e898b0, segment 18488546 0 2 0xc5680000002c84, segment 70320128 0 2 0xc5680000002c83]),
  (92,[segment 16337807 9 1 0xb2447ca5c7a1c31f2971e85087ca5c7a0c01f2971e7ef47ca5c79e3a1f2971e72dc7ca5c79b351f2971e68cc7ca5c79931, segment 18128247 0 2 0xc3680000002c86, segment 70320128 0 2 0xc5680000002c85]),
  (88,[segment 16190405 9 1 0xb0487b85e2a1c31ee178a83007b85e29fbe1ee178a7af07b85e29dba1ee178a72e07b85e29bb61ee178a6ad07b85e299b2, segment 17765702 0 2 0xc3640000002c0a, segment 70320128 0 3 0x315a0000000b2680000000c88]),
  (87,[segment 15909051 11 1 0xb05079605da1c31e58176850879605da0c11e5817680fc79605d9f3d1e5817678ec79605d9d391e5817670dc79605d9b351e5817668cc79605d9932, segment 17385821 0 3 0x30d90000000b04c000000090b, segment 70320128 0 3 0x30da0000000b2780000000e8b]),
  (83,[segment 15819104 11 1 0xb05878b0b021421e2c2c0830478b0b020401e2c2c07efc78b0b01f3d1e2c2c078ec78b0b01d391e2c2c070dc78b0b01b351e2c2c068d078b0b019b3, segment 70320128 0 2 0xc1640000002c0e])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb80_504 : Block grid 80 8 504 512 740 :=
  intervalBlock 80 504 b80_504 (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem band80 : Block grid 80 8 0 512 30458 :=
  (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb80_000 cb80_008) (EHP.Certificates.SexticBands.join cb80_016 cb80_024)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb80_032 cb80_040) (EHP.Certificates.SexticBands.join cb80_048 cb80_056))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb80_064 cb80_072) (EHP.Certificates.SexticBands.join cb80_080 cb80_088)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb80_096 cb80_104) (EHP.Certificates.SexticBands.join cb80_112 cb80_120)))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb80_128 cb80_136) (EHP.Certificates.SexticBands.join cb80_144 cb80_152)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb80_160 cb80_168) (EHP.Certificates.SexticBands.join cb80_176 cb80_184))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb80_192 cb80_200) (EHP.Certificates.SexticBands.join cb80_208 cb80_216)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb80_224 cb80_232) (EHP.Certificates.SexticBands.join cb80_240 cb80_248))))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb80_256 cb80_264) (EHP.Certificates.SexticBands.join cb80_272 cb80_280)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb80_288 cb80_296) (EHP.Certificates.SexticBands.join cb80_304 cb80_312))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb80_320 cb80_328) (EHP.Certificates.SexticBands.join cb80_336 cb80_344)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb80_352 cb80_360) (EHP.Certificates.SexticBands.join cb80_368 cb80_376)))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb80_384 cb80_392) (EHP.Certificates.SexticBands.join cb80_400 cb80_408)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb80_416 cb80_424) (EHP.Certificates.SexticBands.join cb80_432 cb80_440))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb80_448 cb80_456) (EHP.Certificates.SexticBands.join cb80_464 cb80_472)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb80_480 cb80_488) (EHP.Certificates.SexticBands.join cb80_496 cb80_504))))))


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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.H4 := by
  intro F hF hd hc c4 c3 φ hφ phase
  obtain ⟨a, he, ph, mass, htotal, rows⟩ : ∃ a : ℕ, a+8 ≤ 2*grid.N ∧
      φ ∈ SexticCubic.angleCell 512 a 8 ∧ ∃ mass : ℕ → ℕ,
      30457 ≤ ∑ i ∈ Finset.range 512, mass i ∧
      ∀ i : ℕ, i < 512 → RowBound grid a 8 i (mass i) := by
    by_cases cut : φ ≤ (72:ℝ)*(Real.pi/512)
    · refine ⟨64, by decide, ?_, summed 64 30458 (by decide) band64⟩
      norm_num [SexticCubic.angleCell] at hφ cut ⊢
      exact ⟨hφ.1, cut⟩
    · have h₇₂ := (lt_of_not_ge cut).le
      by_cases last : φ ≤ (80:ℝ)*(Real.pi/512)
      · refine ⟨72, by decide, ?_, summed 72 30458 (by decide) band72⟩
        norm_num [SexticCubic.angleCell] at h₇₂ last ⊢
        exact ⟨h₇₂, last⟩
      · refine ⟨80, by decide, ?_, summed 80 30458 (by decide) band80⟩
        have lower := (lt_of_not_ge last).le
        have upper : φ ≤ (88:ℝ)*(Real.pi/512) := by linarith [hφ.2, Real.pi_pos]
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
