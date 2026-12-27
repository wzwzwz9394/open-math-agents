import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @damred
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H1.R1.H2.R2.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.lean (via LTS Wiki)
-- Credit: @bigdegenenergy for the sextic slice inequalities and interval verifier (PR #337396).
-- The two phase partitions, height bands and checked row aggregation below are new.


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
    piecesPass (grid.col a 7 i) grid.H grid.scale grid.cap n
      ((grid.third:ℤ)*65536) 0 ps && goodRows a (i+1) tail

theorem intervalBlock (a i : ℕ) (rows : List (ℕ × List Piece))
    (h : goodRows a i rows = true) :
    Block grid a 7 i (i + rows.length) (rows.map Prod.fst).sum := by
  refine ⟨rows.map Prod.fst, by rw [List.length_map], rfl, ?_⟩
  induction rows generalizing i with
  | nil => exact trivial
  | cons p tail ih =>
    rcases p with ⟨n, ps⟩
    simp only [goodRows, Bool.and_eq_true] at h
    exact ⟨⟨ps, h.1⟩, ih (i+1) h.2⟩

def b50_000 : List (ℕ × List Piece) := [
  (94,[segment 21475723 16 1 0x2e9028f63168508a3d8c5a0c128f63168100a3d8c59fbf28f63167cf8a3d8c59ebd28f631678f0a3d8c59dbb28f631674e8a3d8c59cb928f631670e0a3d8c59bb728f63166cd8a3d8c59ab528f631668d0a3d8c599b3, segment 70320128 0 4 0xd3a000000033df0000000bc98000000128b]),
  (106,[segment 20892630 17 2 0x2e9200000010a009f65eb21c327d97ac85089f65eb20c127d97ac81009f65eb1fbf27d97ac7cf89f65eb1ebc27d97ac76e89f65eb1cb927d97ac70e09f65eb1bb727d97ac6cd89f65eb1ab527d97ac68d09f65eb19b327d97ac64c80000004280, segment 70320128 1 4 0x34e80000000cf780000002e8e00000010e000000004280]),
  (110,[segment 20541347 19 2 0x2e94000000110009cb7d1a1c3272df4685089cb7d1a0c1272df4681009cb7d19fbf272df467cf89cb7d19ebd272df4678f09cb7d19dbb272df4674e89cb7d19cb9272df4670e09cb7d19bb7272df466cd89cb7d19ab5272df4668d09cb7d199b3272df4664c80000004400, segment 70320128 1 4 0x34670000000cd780000002e8f000000116000000004400]),
  (118,[segment 19175661 17 2 0x2e9600000011400924c76a34624931da8b14924c76a24424931da8708924c76a0c024931da7ef8924c769ebc24931da76e8924c769cb824931da6ed8924c769ab424931da66cc924c76993224931da62c4924c76983024931da5ebc0000004500, segment 70320128 4 4 0xd19c000000335e0000000ba44000000478000000011a34000000460c0000001162c0000004500]),
  (120,[segment 18617445 15 2 0x2e17000000118008e0a32a34623828ca8b148e0a32a24323828ca85048e0a32a03e23828ca7aec8e0a329d3923828ca70dc8e0a329b3523828ca68cc8e0a32993223828ca62c48e0a32983023828ca5ebc0000004600, segment 70320128 2 5 0x34680000000cf9800000032dd0000000b84c000000490000000011c340000004600]),
  (122,[segment 18171365 15 2 0x2e1900000011c008aa2f2a3c722a8bca8d188aa2f2a2c522a8bca890c8aa2f2a14022a8bca7ef48aa2f29e3a22a8bca72e08aa2f29bb622a8bca6ad08aa2f299b322a8bca64c88aa2f298b122a8bca60c00000004700, segment 70320128 2 4 0xcf9800000032dd0000000b8580000004a800000001223c0000004700]),
  (124,[segment 17782969 14 2 0xb868000000480021eb1728f1c87ac5ca34621eb1728b1487ac5ca24321eb172850087ac5c9fbd21eb17278e887ac5c9cb821eb1726ed887ac5c9ab421eb17266cc87ac5c993221eb17262c40000004800, segment 70320128 2 5 0x33e70000000cd94000000325d0000000b8600000004b80000000126440000004800]),
  (125,[segment 18144142 15 7 0xb6700000004d9b000000134680000004c99000000130600000004b97000000124008a6dc72244229b71c870c8a6dc72142229b71c83048a6dc7203f229b71c7cf48a6dc71e3b229b71c74e48a6dc71c38229b71c6edc8a6dc71b36229b71c6ad48a6dc71a34229b71c66cc0000004900, segment 70320128 2 4 0xcd94000000325d0000000b86c0000004d0000000012a4c0000004900])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb50_000 : Block grid 50 7 0 8 919 :=
  intervalBlock 50 0 b50_000 (by decide +kernel)

def b50_008 : List (ℕ × List Piece) := [
  (125,[segment 18309447 14 9 0x2d9d000000138700000004d9b000000134680000004c99000000130600000004b9700000012c580000004a0022ec28e85088bb0a3a0c122ec28e81008bb0a39fbf22ec28e7cf88bb0a39ebd22ec28e78f08bb0a39dbb22ec28e74e88bb0a39cb922ec28e70e08bb0a39bb722ec28e6cd80000004a00, segment 70320128 2 3 0x325c0000000b6780000004e8000000012e540000004a00]),
  (127,[segment 17940065 13 6 0x2d9f00000013c740000004e1b000000134640000004c1700000012c0088df30a1422237cc2830488df30a0402237cc27efc88df309f3e2237cc27af488df309e3c2237cc276ec88df309d3a2237cc272e488df309c382237cc26edc0000004b00, segment 70320128 2 4 0xcb9000000031dc0000000b6800000004f800000001325c0000004b00]),
  (128,[segment 17277154 14 5 0x2d2000000013e740000004e1a000000132600000004b8020f41c4870c83d071214220f41c4830483d071204020f41c47efc83d0711f3e20f41c47af483d0711e3c20f41c476ec83d0711d3a20f41c472e483d0711c3820f41c46edc0000004b80, segment 70320128 2 4 0xcb9000000031dc0000000b6880000005080000000134600000004b80]),
  (129,[segment 16807897 13 5 0xb48c000000512000000013e740000004e1a00000013200803beca1c3200efb28508803beca0c1200efb28100803bec9fbf200efb27cf8803bec9ebd200efb278f0803bec9dbb200efb274e8803bec9cb9200efb270e00000004c80, segment 70320128 2 4 0xc98c000000315b0000000b4900000005180000000138680000004c80]),
  (129,[segment 16353408 12 4 0xb29000000051a000000013e700000004d801f3110085087cc44020c11f3110081007cc4401fbf1f311007cf87cc4401ebd1f3110078f07cc4401dbb1f3110074e87cc4401cb91f3110070e00000004d80, segment 70320128 2 3 0x315b0000000b498000000528000000013a700000004d80]),
  (130,[segment 15833868 12 4 0xb29c0000005322000000142740000004e001e33618870c78cd8621421e33618830478cd8620401e336187efc78cd861f3e1e336187af478cd861e3c1e3361876ec78cd861d3a1e3361872e40000004e00, segment 70320128 2 4 0xc78800000030db0000000b4a0000000538000000013c740000004e00]),
  (130,[segment 15329290 11 3 0xb094000000521f00000013c0074f40521c31d3d014850874f40520c11d3d014810074f4051fbf1d3d0147cf874f4051ebd1d3d01478f074f4051dbb1d3d01474e80000004f00, segment 70320128 1 4 0x31610000000c1680000002caa000000152000000004f00]),
  (130,[segment 14868163 10 3 0x2c2700000014c800000004f801c5bd868508716f61a0c11c5bd868100716f619fbf1c5bd867cf8716f619ebd1c5bd8678f0716f619dbb1c5bd8674e80000004f80, segment 70320128 2 3 0x305a0000000b2b00000005580000000142800000004f80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb50_008 : Block grid 50 7 8 16 1028 :=
  intervalBlock 50 8 b50_008 (by decide +kernel)

def b50_016 : List (ℕ × List Piece) := [
  (131,[segment 14286871 10 3 0x2ba90000001508800000050801b4002e870c6d000ba1421b4002e83046d000ba0401b4002e7efc6d000b9f3e1b4002e7af46d000b9e3c1b4002e76ec0000005080, segment 70320128 1 4 0x30600000000bf640000002c2d000000158000000005080]),
  (131,[segment 13777937 9 3 0xaeac000000552300000014400691e08a1421a478228304691e08a0401a478227efc691e089f3e1a478227af4691e089e3c1a4782276ec0000005100, segment 70320128 1 4 0x30600000000bd640000002c2f00000015c000000005100]),
  (131,[segment 13309977 8 3 0x2b2d00000015894000000520019630328508658c0ca0c119630328100658c0c9fbf19630327cf8658c0c9ebd196303278f00000005200, segment 70320128 1 3 0xbd640000002c3000000015e000000005200]),
  (131,[segment 12675602 8 3 0x2aaf00000015c980000005280182d424850860b50920c1182d424810060b5091fbf182d4247cf860b5091ebd182d42478f00000005280, segment 70320128 1 3 0xbb600000002bb2000000162000000005280]),
  (131,[segment 12285042 7 3 0xaac4000000582700000014c005dba3920c1176e8e481005dba391fbf176e8e47cf800000059b3000000164c80000005300, segment 70320128 1 3 0xb9600000002bb3000000164000000005300]),
  (131,[segment 12223452 7 3 0xa8c800000058a800000014e000000005b3600000016ad40000005a34000000166cc0000005932000000162c40000005380, segment 70320128 1 3 0xb75c0000002b35000000168000000005380]),
  (133,[segment 12164469 8 2 0xa6a8000000548000000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c40000005480, segment 70320128 1 3 0xb75c0000002b3600000016a000000005480]),
  (133,[segment 12173834 7 2 0x29ab000000154000000005bb700000016cd80000005ab5000000168d000000059b3000000164c80000005500, segment 70320128 1 3 0xb5580000002ab700000016c000000005500])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb50_016 : Block grid 50 7 16 24 1052 :=
  intervalBlock 50 16 b50_016 (by decide +kernel)

def b50_024 : List (ℕ × List Piece) := [
  (133,[segment 12109052 7 2 0x292c000000156000000005bb700000016cd80000005ab5000000168d000000059b3000000164c80000005580, segment 70320128 1 3 0xb3580000002ab9000000170000000005580]),
  (134,[segment 11930400 8 2 0xa2b40000005600000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c80000005600, segment 70320128 1 3 0xb3540000002a3a000000172000000005600]),
  (134,[segment 11738248 8 2 0xa0b80000005680000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c80000005680, segment 70320128 1 3 0xb1540000002a3b000000174000000005680]),
  (134,[segment 11665955 7 2 0x282f00000015c000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005700, segment 70320128 1 3 0xaf5000000029bc000000176000000005700]),
  (134,[segment 11413578 7 2 0x27b000000015e000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005780, segment 70320128 1 3 0xad5000000029bd000000178000000005780]),
  (134,[segment 11128580 7 2 0x2731000000160000000005cb9000000170e00000005bb700000016cd80000005ab5000000168d00000005800, segment 70320128 1 3 0xab4c000000293e00000017a000000005800]),
  (134,[segment 10878372 7 2 0x26b2000000162000000005cb9000000170e00000005bb700000016cd80000005ab5000000168d00000005880, segment 70320128 1 3 0xa94800000028bf00000017c000000005880]),
  (134,[segment 10605977 7 2 0x2633000000164000000005cb9000000170e00000005bb700000016cd80000005ab5000000168d00000005900, segment 70320128 1 3 0xa74800000028bf00000017c000000005900])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb50_024 : Block grid 50 7 24 32 1071 :=
  intervalBlock 50 24 b50_024 (by decide +kernel)

def b50_032 : List (ℕ × List Piece) := [
  (133,[segment 10271246 7 2 0x25b3000000164000000005cb9000000170e00000005bb700000016cd80000005ab5000000168d00000005900, segment 70320128 1 3 0xa544000000284000000017e000000005900]),
  (132,[segment 10001484 6 2 0x94d00000005980000000172e40000005c3800000016edc0000005b3600000016ad40000005980, segment 70320128 1 2 0x27c1000000180000000005980]),
  (132,[segment 9469753 7 2 0x2435000000168000000005d3a000000172e40000005c3800000016edc0000005b3600000016ad40000005a00, segment 70320128 1 2 0x2741000000180000000005a00]),
  (131,[segment 9118157 7 2 0x23b5000000168000000005d3a000000172e40000005c3800000016edc0000005b3600000016ad40000005a00, segment 70320128 1 2 0x26c1000000180000000005a00]),
  (131,[segment 8460722 5 2 0x233600000016a000000005dbb000000174e80000005cb800000016ed80000005a80, segment 70320128 1 2 0x2641000000180000000005a80]),
  (129,[segment 8587700 5 4 0x634600000018b14000000223600000016a000000005cb9000000170e00000005bb700000016cd80000005a80, segment 70320128 1 2 0x25c2000000182000000005a80]),
  (129,[segment 7962163 4 3 0x62c4000000086dc0000005b00000000174e80000005cb9000000170dc0000005b00, segment 70320128 1 2 0x2542000000182000000005b00]),
  (128,[segment 7542637 4 3 0x6242000000182dc0000005b00000000174e80000005cb9000000170dc0000005b00, segment 70320128 1 2 0x64c2000000182000000005b00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb50_032 : Block grid 50 7 32 40 1045 :=
  intervalBlock 50 32 b50_032 (by decide +kernel)

def b50_040 : List (ℕ × List Piece) := [
  (127,[segment 7371870 4 4 0x1891000000061c2000000182dc0000005b00000000172e40000005c3800000016edc0000005b00, segment 70320128 1 2 0x6442000000182000000005b00]),
  (127,[segment 6651407 3 3 0x1870800000060b800000016e000000005d3a000000172e00000005b80, segment 70320128 1 2 0x63c2000000182000000005b80]),
  (126,[segment 6157267 3 3 0x1850800000060b800000016e000000005d3a000000172e00000005b80, segment 70320128 1 2 0x6341000000180000000005b80]),
  (125,[segment 5567313 3 3 0x18304000000603800000016e000000005d3a000000172e00000005b80, segment 70320128 1 2 0x62c1000000180000000005b80]),
  (124,[segment 4944803 3 3 0x181000000005fb800000016e000000005d3a000000172e00000005b80, segment 70320128 1 2 0x624000000017e000000005b80]),
  (122,[segment 4738843 3 3 0x17efc0000005f3800000016e000000005cb9000000170e00000005b80, segment 70320128 1 2 0x61c000000017e000000005b80]),
  (121,[segment 4113055 3 3 0x17cf80000005eb800000016e000000005cb9000000170e00000005b80, segment 70320128 1 2 0x60bf00000017c000000005b80]),
  (119,[segment 3879221 2 3 0x5ebd000000178e00000005b80000000170e00000005b80, segment 70320128 1 1 0x17c000000005b80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb50_040 : Block grid 50 7 40 48 991 :=
  intervalBlock 50 40 b50_040 (by decide +kernel)

def b50_048 : List (ℕ × List Piece) := [
  (118,[segment 3254433 2 3 0x5e3c000000176e00000005b80000000170e00000005b80, segment 70320128 1 1 0x17a000000005b80]),
  (116,[segment 70320128 1 3 0x176ec0000005d3800000016e000000005b80]),
  (114,[segment 70320128 1 3 0x174e80000005cb700000016c000000005b00]),
  (112,[segment 70320128 1 2 0x5c3700000016c000000005b00]),
  (111,[segment 70320128 1 2 0x5c3800000016c000000005b00]),
  (108,[segment 70320128 1 1 0x16a000000005a80]),
  (108,[segment 70320128 1 1 0x16a000000005a80]),
  (106,[segment 70320128 1 1 0x168000000005a00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb50_048 : Block grid 50 7 48 56 893 :=
  intervalBlock 50 48 b50_048 (by decide +kernel)

def b50_056 : List (ℕ × List Piece) := [
  (104,[segment 70320128 1 1 0x166000000005980]),
  (104,[segment 70320128 1 1 0x166000000005980]),
  (102,[segment 70320128 1 1 0x164000000005900]),
  (100,[segment 70320128 1 1 0x162000000005880]),
  (98,[segment 70320128 1 1 0x160000000005800]),
  (96,[segment 70320128 1 1 0x15e000000005780]),
  (94,[segment 70320128 1 1 0x15c000000005700]),
  (92,[segment 70320128 1 1 0x15a000000005680])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb50_056 : Block grid 50 7 56 64 790 :=
  intervalBlock 50 56 b50_056 (by decide +kernel)

def b50_064 : List (ℕ × List Piece) := [
  (90,[segment 70320128 1 1 0x158000000005600]),
  (88,[segment 70320128 1 1 0x156000000005580]),
  (86,[segment 70320128 1 1 0x154000000005500]),
  (82,[segment 70320128 1 1 0x150000000005400]),
  (80,[segment 70320128 1 1 0x14e000000005380]),
  (78,[segment 70320128 1 1 0x14c000000005300]),
  (74,[segment 70320128 1 1 0x148000000005200]),
  (81,[segment 435728 2 2 0x80e4000000518000d4c207af40000005180, segment 70320128 1 2 0x20b8000000148000000005180])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb50_064 : Block grid 50 7 64 72 659 :=
  intervalBlock 50 64 b50_064 (by decide +kernel)

def b50_072 : List (ℕ × List Piece) := [
  (86,[segment 969171 4 2 0x84d8000000508001d93a67cf40764e99e3b01d93a674e80000005080, segment 70320128 1 3 0x891000000021b5000000146000000005080]),
  (88,[segment 1721215 5 2 0x2234000000140000d21bf9f3e03486fe7af00d21bf9dbb03486fe74e80000005000, segment 70320128 1 2 0x22b2000000144000000005000]),
  (90,[segment 2209947 6 2 0x8ac80000004f0004371367efc10dc4d9f3c043713676e810dc4d9cb9043713670e00000004f00, segment 70320128 1 3 0x931c000000232f000000140000000004f00]),
  (90,[segment 2990832 6 3 0x23b000000013a740000004e0005b45e07cf816d1781ebc05b45e076e816d1781cb905b45e070e00000004e00, segment 70320128 1 3 0x952000000023ad00000013e000000004e00]),
  (90,[segment 3612540 6 3 0x242e0000001366c0000004d0006e3ef87efc1b8fbe1f3d06e3ef878ec1b8fbe1d3906e3ef870e00000004d00, segment 70320128 1 3 0x9924000000242b00000013a000000004d00]),
  (90,[segment 4246764 7 3 0x92b00000004c99000000130002066761fbf08199d87cf42066761e3b08199d874e42066761c3808199d86edc0000004c00, segment 70320128 1 3 0x9b2800000024a9000000136000000004c00]),
  (90,[segment 4821487 9 3 0x94ac0000004b9700000012c0024c8f79fbf09323de7cf824c8f79ebc09323de76e824c8f79cb809323de6edc24c8f79b3609323de6ad40000004b00, segment 70320128 1 4 0x27cf00000009d2c0000002527000000132000000004b00]),
  (89,[segment 5409430 9 3 0x94a40000004a950000001280029454b1fbf0a5152c7cf429454b1e3b0a5152c74e429454b1c370a5152c6cd829454b1ab50a5152c68d00000004a00, segment 70320128 1 3 0xa13000000025a500000012e000000004a00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb50_072 : Block grid 50 7 72 80 713 :=
  intervalBlock 50 72 b50_072 (by decide +kernel)

def b50_080 : List (ℕ × List Piece) := [
  (87,[segment 6186111 9 3 0x969c0000004993000000124002f323f9f3e0bcc8fe7af42f323f9e3b0bcc8fe74e42f323f9c370bcc8fe6cd82f323f9ab50bcc8fe68d00000004900, segment 70320128 1 3 0xa3340000002622000000128000000004900]),
  (85,[segment 6882992 10 4 0x989400000048910000001204000000047800d20d607cf83483581ebd0d20d6078f03483581dba0d20d6072e03483581bb70d20d606cd83483581ab50d20d6068d00000004780, segment 70320128 1 3 0xa5340000002620000000122000000004780]),
  (82,[segment 7505244 10 4 0x9a8c000000470e00000011a3400000046000e50ab87af43942ae1e3c0e50ab876ec3942ae1d390e50ab870dc3942ae1b360e50ab86ad43942ae1a340e50ab866cc0000004600, segment 70320128 1 3 0xa738000000269e00000011c000000004600]),
  (79,[segment 8055222 11 3 0x9a84000000450a000000112003d74db1f3e0f5d36c7af43d74db1e3c0f5d36c76e83d74db1cb80f5d36c6ed83d74db1ab50f5d36c68d03d74db19b30f5d36c64c80000004480, segment 70320128 1 3 0xa93c000000271b000000114000000004480]),
  (71,[segment 8627340 10 2 0x9c7c000000420010749187cf841d2461ebd107491878ec41d2461d39107491870dc41d2461b35107491868d041d24619b3107491864c80000004200, segment 70320128 1 3 0xab3c0000002719000000108000000004200]),
  (64,[segment 9154935 10 1 0x279e11762ee7cf845d8bb9ebd11762ee78ec45d8bb9d3911762ee70dc45d8bb9b3511762ee68d045d8bb99b311762ee64c845d8bb98b1, segment 70320128 0 2 0xad400000002797]),
  (67,[segment 9640818 11 1 0x9e70498db91f3e12636e47af4498db91e3c12636e476e8498db91cb812636e46ed8498db91ab412636e466cc498db9193212636e462c4498db91830, segment 70320128 0 2 0xad400000002794]),
  (70,[segment 10125916 11 1 0xa0684d412e1f3e13504b87af44d412e1e3c13504b876e84d412e1cb813504b86ed84d412e1ab413504b866cc4d412e193213504b862c44d412e1830, segment 70320128 0 2 0xaf440000002812])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb50_080 : Block grid 50 7 80 88 605 :=
  intervalBlock 50 80 b50_080 (by decide +kernel)

def b50_088 : List (ℕ × List Piece) := [
  (74,[segment 10364193 12 1 0x281913c4a427efc4f12909f3e13c4a427af44f12909e3b13c4a4274e44f12909c3713c4a426cd44f12909a3313c4a4264c44f1290983013c4a425ebc4f1290972e, segment 70320128 0 3 0x2cd80000000af440000002810]),
  (76,[segment 10820220 12 1 0x281714a34f87efc528d3e1f3e14a34f87af4528d3e1e3b14a34f874e4528d3e1c3714a34f86cd4528d3e1a3314a34f864c4528d3e183014a34f85ebc528d3e172e, segment 70320128 0 3 0x2d5a0000000b148000000288e]),
  (79,[segment 11265979 12 1 0x2896157cf767efc55f3dd9f3e157cf767af055f3dd9dba157cf7672e055f3dd9bb6157cf766ad055f3dd99b2157cf7662c055f3dd97af157cf765cb855f3dd96ad, segment 70320128 0 3 0x2d590000000b148000000288c]),
  (81,[segment 11588647 11 1 0xa254586a139fbf161a84e7cf4586a139e3b161a84e74e0586a139bb5161a84e68cc586a139931161a84e60bc586a13972e161a84e5ab4586a13962c, segment 70320128 0 3 0x2ddb0000000b348000000288a]),
  (84,[segment 12121132 13 1 0xa44c5c7a161fbf171e8587cf85c7a161ebd171e85878ec5c7a161d39171e85870d85c7a161ab4171e85866c85c7a1618b0171e8585ebc5c7a16172e171e8585ab45c7a16162c, segment 70320128 0 3 0x2dda0000000b34c0000002908]),
  (85,[segment 12542539 12 1 0x291217ec4967efc5fb1259f3e17ec4967af45fb1259e3b17ec49674e05fb1259bb517ec49668cc5fb125993117ec49660bc5fb125972e17ec4965ab45fb125962c, segment 70320128 0 2 0xb54c0000002906]),
  (88,[segment 12658456 11 1 0xa44460938c20401824e307efc60938c1f3d1824e3078e860938c1cb71824e306cd060938c19b11824e3060bc60938c172d1824e3058b060938c15ab, segment 70320128 0 3 0x2e5b0000000b54c0000002905]),
  (90,[segment 13046936 12 1 0x291018e29308100638a4c1fbf18e29307cf4638a4c1e3a18e293072dc638a4c1b3418e293066c4638a4c182f18e29305cb4638a4c162c18e293056ac638a4c152a, segment 70320128 0 3 0x2e5c0000000b7500000002983])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb50_088 : Block grid 50 7 88 96 657 :=
  intervalBlock 50 88 b50_088 (by decide +kernel)

def b50_096 : List (ℕ × List Piece) := [
  (92,[segment 13623948 12 1 0x298e19fc5187efc67f1461f3d19fc51878ec67f1461d3819fc5186ed467f1461a3219fc51862c067f14617ae19fc5185ab467f146162c19fc51856ac67f146152a, segment 70320128 0 4 0xbb740000002e5c0000000b7500000002982]),
  (94,[segment 13827475 12 1 0x298d1a5fb267efc697ec99f3e1a5fb267af0697ec99db91a5fb2670d8697ec99ab31a5fb2664c0697ec997ae1a5fb265ab0697ec995ab1a5fb2654a8697ec994a9, segment 70320128 0 3 0x2edc0000000b7500000002980]),
  (95,[segment 14280855 12 1 0x298c1b3d12e7efc6cf44b9f3d1b3d12e78e86cf44b9cb71b3d12e6cd06cf44b99b11b3d12e60bc6cf44b972d1b3d12e58b06cf44b95ab1b3d12e54a86cf44b94a9, segment 70320128 1 3 0xbb700000002dd40000000a6006cf44b8000]),
  (96,[segment 14720176 13 1 0xa62c704e581fbf1c139607cf8704e581ebc1c1396076e8704e581cb71c139606cd0704e5819b11c1396060bc704e58172d1c1396058b0704e5815ab1c1396054a8704e5814a9, segment 70320128 1 3 0xbb740000002e540000000a6000000004080]),
  (98,[segment 14871993 13 1 0xa6287176dc9fbf1c5db727cf87176dc9ebc1c5db7276e47176dc9c361c5db726acc7176dc99301c5db725eb87176dc96ac1c5db7256ac7176dc952a1c5db7252a47176dc9428, segment 16703769 2 3 0x2edd0000000b9540000002a001fdc23268d00000004100, segment 70320128 1 2 0x2ed50000000a8000000004180]),
  (100,[segment 15141726 12 1 0x29891ce16bc81007385af1fbe1ce16bc7aec7385af1d381ce16bc6ed47385af1a321ce16bc62bc7385af172d1ce16bc58ac7385af152a1ce16bc52a47385af1428, segment 17082937 2 4 0xbd780000002edd0000000b9540000002a00209547268d00000004180, segment 70320128 1 2 0x2ed50000000a8000000004280]),
  (101,[segment 15677945 13 1 0xa820779cfc9fbf1de73f27cf8779cfc9ebc1de73f276e4779cfc9c361de73f26acc779cfc99301de73f25eb8779cfc96ac1de73f256ac779cfc952a1de73f252a4779cfc9428, segment 70320128 1 3 0xbd740000002e550000000a8000000004280]),
  (102,[segment 15772035 12 1 0x2a081e153067ef87854c19ebb1e1530674e07854c19bb51e1530668c87854c198af1e153065cb47854c1962b1e1530654a87854c194a91e1530650a07854c193a7, segment 70320128 1 3 0xbd740000002e550000000a8000000004300])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb50_096 : Block grid 50 7 96 104 778 :=
  intervalBlock 50 96 b50_096 (by decide +kernel)

def b50_104 : List (ℕ × List Piece) := [
  (104,[segment 16023644 13 1 0xa81c7a402e20401e900b87efc7a402e1f3d1e900b878e87a402e1cb71e900b86cd07a402e19b11e900b860b87a402e16ac1e900b856a87a402e14a91e900b850a07a402e13a7, segment 18151430 2 3 0x2f5d0000000b9540000002a00229f00c68d00000004380, segment 70320128 1 2 0x2ed50000000a8000000004480]),
  (105,[segment 16292194 12 1 0x2a061f132c481007c4cb11fbe1f132c47aec7c4cb11d381f132c46ed07c4cb119b11f132c460b87c4cb116ac1f132c456a87c4cb114a91f132c450a07c4cb113a7, segment 18486328 2 3 0x2f5d0000000b9540000002a00234287068d00000004400, segment 70320128 1 2 0x2ed50000000a8000000004500]),
  (106,[segment 16545717 12 1 0x2a051f8ef6a81007e3bda9fbe1f8ef6a7aec7e3bda9d381f8ef6a6ed07e3bda99b11f8ef6a60b87e3bda96ac1f8ef6a56a87e3bda94a91f8ef6a50a07e3bda93a7, segment 18808462 2 3 0x2f5d0000000b9540000002a0023dfd1c68d00000004480, segment 70320128 1 2 0x2ed50000000a8000000004580]),
  (107,[segment 16785852 13 1 0xa6108010de204020043787ef88010de1ebb200437874e08010de1bb4200437866c48010de182e20043785ab08010de15aa200437852a48010de142820043784e9c8010de1326, segment 70320128 1 4 0x2f5e0000000bb740000002e550000000a8000000004580]),
  (108,[segment 16795349 13 1 0xa61080236aa0402008daa7efc80236a9f3c2008daa76e080236a9bb42008daa66c080236a97ad2008daa58ac80236a95292008daa50a080236a93a72008daa4c9880236a92a5, segment 19419872 3 3 0xbb740000002e550000000a8009429701a34250a5c066cc0000004580, segment 70320128 1 2 0x2ed50000000a8000000004680]),
  (110,[segment 16791137 12 1 0x29832006cc28304801b30a03f2006cc27cec801b309d372006cc26ccc801b30992f2006cc25cb0801b3095aa2006cc252a000000053a700000014c9800000052a5, segment 19685899 4 3 0x2edd0000000b9540000002a00258c41668d096310599b3258c41664c80000004600, segment 70320128 1 2 0x2ed50000000a8000000004780]),
  (110,[segment 17356065 14 1 0x2983211aa428100846a909fbe211aa427aec846a909d37211aa426ccc846a909930211aa425eb4846a90962b211aa4254a4000000542800000014e9c000000532600000014a940000005224, segment 19991497 2 3 0x2edd0000000b9540000002a00262179266cc0000004700, segment 70320128 1 2 0x2ed50000000a8000000004800]),
  (111,[segment 17687174 14 1 0x298221bc50c7ef886f1431ebb21bc50c74dc86f1431b3321bc50c64c086f14317ad21bc50c58ac86f1431529000000150a000000053a700000014c9800000052a50000001489000000051a3, segment 20259392 2 3 0x2edd0000000b9540000002a0026a448066cc0000004780, segment 70320128 1 2 0x2ed50000000a8000000004880])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb50_104 : Block grid 50 7 104 112 861 :=
  intervalBlock 50 104 b50_104 (by decide +kernel)

def b50_112 : List (ℕ × List Piece) := [
  (112,[segment 17956457 16 1 0x2982223fcd27efc88ff349f3e223fcd27aec88ff349d38223fcd26ed088ff3499b1223fcd260b800000056ac000000156a800000054a800000014e9c000000532600000014a9400000052240000001468c0000005122, segment 20516081 2 3 0x2edc0000000b750000000298027219e266cc0000004800, segment 70320128 1 2 0x2ed50000000a8000000004900]),
  (113,[segment 18164552 15 1 0xa4048a95a41fbf22a56907cf88a95a41ebb22a569074dc8a95a41b3322a569064c08a95a417ad000000158ac00000055290000001509c00000053250000001489000000051a30000001448800000050a1, segment 20759894 2 4 0xbb740000002e5c0000000b75000000029802798aac66cc0000004880, segment 70320128 1 2 0x2e550000000a8000000004980]),
  (113,[segment 18483915 15 1 0xa4048d05659fbf23415967cf48d05659e3a234159672dc8d05659b34234159666c48d0565982e00000015ab000000055aa000000152a000000053a600000014a9000000051a30000001448800000050a1, segment 20993303 2 3 0x2e5c0000000b7500000002980280aa2e66cc0000004900, segment 70320128 1 2 0x2e540000000a6000000004a00]),
  (114,[segment 18505773 14 1 0x2901234c05a7efc8d30169f3e234c05a7af08d30169db9234c05a70d48d30169a32234c05a62bc000000572c000000156a4000000542600000014a9000000051a2000000142840000005020, segment 21124339 2 3 0x2e5c0000000b750000000298000000015ab40000004980, segment 70320128 1 2 0x2e540000000a6000000004a80]),
  (115,[segment 19685783 17 1 0xa2009630cb9e3c258c32e76ec9630cb9d39258c32e70dc9630cb9b35258c32e68cc0000005931000000160bc000000572d000000158ac00000055290000001509c00000053250000001489000000051a3000000144880000004280, segment 21598050 2 3 0x2e5c0000000b750000000298000000015ab40000004a00, segment 70320128 1 2 0x2dd40000000a6000000004b00]),
  (115,[segment 20548358 19 1 0xa2009cc5831cb9273160c70e09cc5831bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160bc000000572d000000158ac00000055290000001509c000000532600000014a9400000052240000001468c0000004480, segment 70320128 1 3 0xb96c0000002d530000000a4000000004b00]),
  (116,[segment 20944336 16 1 0x288027f2ba06edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c000000057ae00000015ab000000055aa000000152a000000053a600000014a9400000052240000001468c0000004600, segment 70320128 1 3 0xb76c0000002d530000000a4000000004b80]),
  (117,[segment 21344666 15 1 0xa0000000005b3600000016ad40000005a34000000166cc0000005932000000162c000000057ae00000015ab000000055aa000000152a000000053a600000014a9400000052240000001468c0000004780, segment 70320128 1 3 0xb76c0000002d530000000a4000000004c00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb50_112 : Block grid 50 7 112 120 915 :=
  intervalBlock 50 112 b50_112 (by decide +kernel)

def b50_120 : List (ℕ × List Piece) := [
  (117,[segment 22014072 15 1 0xa0000000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057ae00000015ab000000055aa000000152a000000053a700000014c9800000052a5000000148900000004880, segment 70320128 1 3 0xb76c0000002cd20000000a2000000004c80]),
  (118,[segment 22381518 14 1 0x278000000016ad40000005a34000000166cc0000005932000000162c4000000582f00000015cb4000000562b000000154a4000000542700000014c9800000052a5000000148900000004980, segment 70320128 1 3 0xb5680000002cd20000000a2000000004d00]),
  (118,[segment 23015735 14 1 0x2780000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb4000000562b000000154a4000000542800000014e9c000000532600000014a940000004a80, segment 70320128 1 2 0x2cd20000000a2000000004d80]),
  (119,[segment 23364245 14 1 0x2700000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb4000000562b000000154a4000000542800000014e9c000000532600000014a940000004b80, segment 70320128 1 3 0xb3640000002c510000000a0000000004e00]),
  (119,[segment 23660100 13 1 0x9a000000005a34000000166cc0000005932000000162c4000000583000000015eb800000056ac000000156a800000054a800000014e9c000000532600000014a940000004c00, segment 70320128 1 2 0x2c510000000a0000000004e80]),
  (119,[segment 24233598 13 1 0x9a0000000059b3000000164c800000058b1000000160c000000057af00000015cb800000056ac000000156a800000054a9000000150a000000053a700000014c980000004d00, segment 70320128 1 2 0x2bd000000009e000000004f00]),
  (120,[segment 24334215 12 1 0x2600000000166cc0000005932000000162c4000000583000000015eb800000056ac000000156a800000054a800000014e9c000000532600000014a940000004d80, segment 70320128 1 2 0x2bd000000009e000000004f80]),
  (120,[segment 24744894 11 1 0x960000000059b3000000164c800000058b1000000160c000000057ae00000015ab000000055aa000000152a000000053a700000014c980000004e80, segment 70320128 1 3 0xaf5c0000002b4f00000009c000000004f80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb50_120 : Block grid 50 7 120 128 950 :=
  intervalBlock 50 120 b50_120 (by decide +kernel)

def b50_128 : List (ℕ × List Piece) := [
  (119,[segment 25167746 11 1 0x96000000005932000000162c4000000583000000015ebc000000572e00000015ab000000055aa000000152a4000000542800000014e9c0000004f00, segment 70320128 1 2 0x2acf00000009c000000005000]),
  (119,[segment 25278211 10 1 0x2500000000162c4000000583000000015ebc000000572d000000158ac0000005529000000150a000000053a700000014c980000004f80, segment 70320128 1 3 0x1ab540000002a4e00000009a000000005000]),
  (118,[segment 25536308 12 1 0x2480000000162c4000000583000000015ebc000000572e00000015ab4000000562c000000156ac000000552a000000152a4000000542800000014e9c0000005000, segment 70320128 1 2 0x2a4d000000098000000005080]),
  (117,[segment 25795213 11 1 0x9000000000583000000015ebc000000572e00000015ab4000000562c000000156ac000000552a000000152a4000000542800000014e9c0000005080, segment 70320128 1 2 0x29cd000000098000000005080]),
  (116,[segment 26083853 9 1 0x900000000057af00000015cb800000056ad000000158b000000055ab000000154a800000054a9000000150a00000005100, segment 70320128 1 2 0x294c000000096000000005100]),
  (116,[segment 26105702 9 1 0x8e0000000057af00000015cb800000056ad000000158b000000055ab000000154a800000054a9000000150a00000005180, segment 70320128 1 2 0x28cb000000094000000005180]),
  (116,[segment 26103901 9 1 0x8c0000000057af00000015cb800000056ad000000158b000000055ab000000154a800000054a9000000150a00000005200, segment 70320128 1 2 0x284a000000092000000005200]),
  (115,[segment 26156897 9 1 0x8a00000000572e00000015ab4000000562c000000156ac000000552a000000152a4000000542800000014e9c0000005200, segment 70320128 1 2 0x27ca000000092000000005200])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb50_128 : Block grid 50 7 128 136 936 :=
  intervalBlock 50 128 b50_128 (by decide +kernel)

def b50_136 : List (ℕ × List Piece) := [
  (115,[segment 26299163 8 2 0x18b14000000220000000015cb800000056ad000000158b000000055ab000000154a800000054a9000000150a00000005280, segment 70320128 1 2 0x2749000000090000000005280]),
  (115,[segment 26247727 8 2 0x18910000000218000000015ab4000000562c000000156ac000000552a000000152a4000000542800000014e9c0000005300, segment 70320128 1 2 0x26c800000008e000000005300]),
  (114,[segment 26265845 8 2 0x1870c000000210000000015ab4000000562c000000156ac000000552a000000152a4000000542800000014e9c0000005300, segment 70320128 1 2 0x264700000008c000000005300]),
  (114,[segment 26040811 8 2 0x18508000000208000000015cb800000056ad000000158b000000055ab000000154a800000054a9000000150a00000005380, segment 70320128 1 2 0x654600000008a000000005380]),
  (113,[segment 25881150 7 2 0x60c100000008000000000572e00000015ab4000000562c000000156ac000000552a000000152a00000005380, segment 70320128 1 2 0x64c5000000088000000005380]),
  (112,[segment 25671181 6 2 0x181000000001f8000000015cb800000056ad000000158b000000055aa000000152a00000005380, segment 70320128 1 2 0x2444000000086000000005380]),
  (111,[segment 25404750 5 2 0x5fbf00000007c00000000572e00000015ab4000000562b000000154a40000005400, segment 70320128 1 2 0x6343000000084000000005400]),
  (110,[segment 25070329 5 2 0x5f3e00000007a00000000572e00000015ab4000000562b000000154a40000005400, segment 70320128 1 2 0x62c2000000082000000005400])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb50_136 : Block grid 50 7 136 144 904 :=
  intervalBlock 50 136 b50_136 (by decide +kernel)

def b50_144 : List (ℕ × List Piece) := [
  (109,[segment 24652590 5 3 0x17af40000005e3c00000007600000000572e00000015ab4000000562b000000154a40000005400, segment 70320128 1 2 0x61c000000007e000000005400]),
  (107,[segment 24874349 5 3 0x178f00000005dbb0000000740000000056ad000000158b000000055ab000000154a40000005400, segment 70320128 1 2 0x613f00000007c000000005400]),
  (106,[segment 23485925 5 2 0x5d3a00000007200000000572e00000015ab4000000562c000000156a40000005400, segment 70320128 1 2 0x603e00000007a000000005400]),
  (104,[segment 23683452 5 2 0x5cb90000000700000000056ad000000158b000000055ab000000154a40000005400, segment 70320128 1 2 0x5fbd000000078000000005400]),
  (102,[segment 23857462 5 2 0x5c3700000006c00000000562c000000156ac000000552a000000152a00000005380, segment 70320128 1 2 0x5f3b000000174000000005380]),
  (100,[segment 24000543 4 3 0x5bb700000016cd80000001a80000000156ac000000552a000000152a00000005380, segment 70320128 1 2 0x5e3a000000172000000005380]),
  (99,[segment 21865532 4 2 0x16ad40000001a00000000158b000000055ab000000154a00000005380, segment 70320128 1 2 0x5d3800000016e000000005380]),
  (96,[segment 23151120 4 2 0x168cc0000001900000000154a800000054a90000001509c0000005300, segment 70320128 1 2 0x5cb700000016c000000005300])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb50_144 : Block grid 50 7 144 152 823 :=
  intervalBlock 50 144 b50_144 (by decide +kernel)

def b50_152 : List (ℕ × List Piece) := [
  (94,[segment 23175730 4 3 0x59b3000000164c80000001880000000152a4000000542800000014e9c0000005300, segment 70320128 1 2 0x5bb600000016a000000005300]),
  (91,[segment 23150376 4 2 0x162c00000001780000000150a000000053a700000014c980000005280, segment 70320128 1 1 0x168000000005280]),
  (89,[segment 23064070 3 3 0x160c000000057af00000005c0000000053a700000014c980000005280, segment 70320128 1 1 0x164000000005280]),
  (87,[segment 21278378 3 2 0x572d0000000580000000053a700000014c940000005200, segment 70320128 1 2 0x5931000000160000000005200]),
  (84,[segment 20810425 3 2 0x562c00000005600000000532600000014a900000005180, segment 70320128 1 1 0x15e000000005180]),
  (81,[segment 22116098 3 3 0x156ac000000552a0000000520000000052240000001468c0000005100, segment 70320128 1 1 0x15a000000005100]),
  (78,[segment 21440518 3 2 0x54a800000004e0000000051a3000000144880000005080, segment 70320128 1 1 0x156000000005080]),
  (74,[segment 22592684 2 2 0x14e980000001280000000142840000005000, segment 70320128 1 1 0x154000000005000])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb50_152 : Block grid 50 7 152 160 678 :=
  intervalBlock 50 152 b50_152 (by decide +kernel)

def b50_160 : List (ℕ × List Piece) := [
  (70,[segment 23542576 2 2 0x14a90000000118000000013e7c0000004f00, segment 70320128 1 1 0x150000000004f00]),
  (67,[segment 22448374 2 2 0x14688000000108000000013c780000004e80, segment 70320128 1 1 0x14a000000004e80]),
  (62,[segment 70320128 1 3 0x14284000000502000000003e000000004d80]),
  (58,[segment 70320128 1 2 0x4f1e00000003a000000004d00]),
  (54,[segment 70320128 1 2 0x4e1c000000036000000004c00]),
  (48,[segment 70320128 1 2 0x4c99000000030000000004a80]),
  (42,[segment 70320128 1 1 0x2a000000004980]),
  (36,[segment 70320128 1 1 0x24000000004800])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb50_160 : Block grid 50 7 160 168 437 :=
  intervalBlock 50 160 b50_160 (by decide +kernel)

def b50_168 : List (ℕ × List Piece) := [
  (28,[segment 70320128 1 1 0x1c000000004600]),
  (17,[segment 70320128 1 1 0x10000000004380]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb50_168 : Block grid 50 7 168 176 45 :=
  intervalBlock 50 168 b50_168 (by decide +kernel)

def b50_176 : List (ℕ × List Piece) := [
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
theorem cb50_176 : Block grid 50 7 176 184 0 :=
  intervalBlock 50 176 b50_176 (by decide +kernel)

def b50_184 : List (ℕ × List Piece) := [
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
theorem cb50_184 : Block grid 50 7 184 192 0 :=
  intervalBlock 50 184 b50_184 (by decide +kernel)

def b50_192 : List (ℕ × List Piece) := [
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
theorem cb50_192 : Block grid 50 7 192 200 0 :=
  intervalBlock 50 192 b50_192 (by decide +kernel)

def b50_200 : List (ℕ × List Piece) := [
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
theorem cb50_200 : Block grid 50 7 200 208 0 :=
  intervalBlock 50 200 b50_200 (by decide +kernel)

def b50_208 : List (ℕ × List Piece) := [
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
theorem cb50_208 : Block grid 50 7 208 216 0 :=
  intervalBlock 50 208 b50_208 (by decide +kernel)

def b50_216 : List (ℕ × List Piece) := [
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
theorem cb50_216 : Block grid 50 7 216 224 0 :=
  intervalBlock 50 216 b50_216 (by decide +kernel)

def b50_224 : List (ℕ × List Piece) := [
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
theorem cb50_224 : Block grid 50 7 224 232 0 :=
  intervalBlock 50 224 b50_224 (by decide +kernel)

def b50_232 : List (ℕ × List Piece) := [
  (7,[segment 70320128 0 1 0x98d]),
  (13,[segment 700458 3 1 0x282c055815089101560542040055815078f, segment 70320128 0 2 0x2a280000000488]),
  (16,[segment 1133099 3 1 0x2a2408a51588910229456204008a515878f, segment 70320128 0 1 0xb06]),
  (19,[segment 1530394 3 1 0x2c1c0bad0d089102eb43420400bad0d078f, segment 70320128 0 1 0xb04]),
  (22,[segment 1816798 4 1 0xb0603771bc22440ddc6f080f03771bc1c380ddc6f068d, segment 70320128 0 2 0x30380000000682]),
  (23,[segment 2192854 5 1 0x2c1410baeb0891042ebac204010baeb078f042ebac1c3810baeb068d, segment 70320128 0 1 0xb81]),
  (24,[segment 2521568 5 1 0x2c10133cf0089104cf3c02040133cf0078f04cf3c01c38000000468d, segment 70320128 0 1 0xb80]),
  (25,[segment 2914144 5 1 0x2c0c163bb00810058eec01e3c000000470e00000011a34000000460c, segment 70320128 0 2 0x32600000000b80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb50_232 : Block grid 50 7 232 240 149 :=
  intervalBlock 50 232 b50_232 (by decide +kernel)

def b50_240 : List (ℕ × List Piece) := [
  (26,[segment 3240564 5 1 0x2c08000000470e00000011a34000000460c0000001162c000000450a, segment 70320128 1 2 0xc1700000002c000000004080]),
  (26,[segment 3787828 4 1 0xb0100000011c38000000468d00000011830000000458b, segment 70320128 1 1 0x2c000000004100]),
  (27,[segment 4022248 6 1 0xa8100000011c38000000468d00000011830000000458b000000114280000004489, segment 70320128 1 2 0xc1700000002c000000004100]),
  (26,[segment 4492181 5 1 0x2a04000000468d00000011830000000458b000000114280000004489, segment 70320128 1 1 0x2a000000004180]),
  (26,[segment 5142140 3 1 0x2800000000460c0000001162c0000004100, segment 70320128 1 1 0x2a000000004200]),
  (26,[segment 70320128 1 1 0x26000000004280]),
  (27,[segment 70320128 1 1 0x24000000004380]),
  (27,[segment 70320128 1 2 0x4891000000020000000004400])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb50_240 : Block grid 50 7 240 248 211 :=
  intervalBlock 50 240 b50_240 (by decide +kernel)

def b50_248 : List (ℕ × List Piece) := [
  (26,[segment 70320128 1 2 0x481000000001e000000004400]),
  (24,[segment 70320128 1 1 0x1c000000004400]),
  (23,[segment 70320128 1 2 0x468d000000018000000004400]),
  (21,[segment 70320128 1 2 0x460c000000014000000004400]),
  (19,[segment 70320128 1 2 0x4509000000010000000004380]),
  (14,[segment 70320128 1 1 0x10c000000004300]),
  (10,[segment 70320128 1 1 0x108000000004200]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb50_248 : Block grid 50 7 248 256 137 :=
  intervalBlock 50 248 b50_248 (by decide +kernel)

def b50_256 : List (ℕ × List Piece) := [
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
theorem cb50_256 : Block grid 50 7 256 264 0 :=
  intervalBlock 50 256 b50_256 (by decide +kernel)

def b50_264 : List (ℕ × List Piece) := [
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
theorem cb50_264 : Block grid 50 7 264 272 0 :=
  intervalBlock 50 264 b50_264 (by decide +kernel)

def b50_272 : List (ℕ × List Piece) := [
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
theorem cb50_272 : Block grid 50 7 272 280 0 :=
  intervalBlock 50 272 b50_272 (by decide +kernel)

def b50_280 : List (ℕ × List Piece) := [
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
theorem cb50_280 : Block grid 50 7 280 288 0 :=
  intervalBlock 50 280 b50_280 (by decide +kernel)

def b50_288 : List (ℕ × List Piece) := [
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
theorem cb50_288 : Block grid 50 7 288 296 0 :=
  intervalBlock 50 288 b50_288 (by decide +kernel)

def b50_296 : List (ℕ × List Piece) := [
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
theorem cb50_296 : Block grid 50 7 296 304 0 :=
  intervalBlock 50 296 b50_296 (by decide +kernel)

def b50_304 : List (ℕ × List Piece) := [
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
theorem cb50_304 : Block grid 50 7 304 312 0 :=
  intervalBlock 50 304 b50_304 (by decide +kernel)

def b50_312 : List (ℕ × List Piece) := [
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
theorem cb50_312 : Block grid 50 7 312 320 0 :=
  intervalBlock 50 312 b50_312 (by decide +kernel)

def b50_320 : List (ℕ × List Piece) := [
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
theorem cb50_320 : Block grid 50 7 320 328 0 :=
  intervalBlock 50 320 b50_320 (by decide +kernel)

def b50_328 : List (ℕ × List Piece) := [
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
theorem cb50_328 : Block grid 50 7 328 336 0 :=
  intervalBlock 50 328 b50_328 (by decide +kernel)

def b50_336 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (12,[segment 70320128 1 1 0x10a000000004280]),
  (22,[segment 70320128 1 2 0x458a000000112000000004480])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb50_336 : Block grid 50 7 336 344 34 :=
  intervalBlock 50 336 b50_336 (by decide +kernel)

def b50_344 : List (ℕ × List Piece) := [
  (28,[segment 70320128 1 2 0x470d000000118000000004600]),
  (33,[segment 70320128 1 2 0x489000000001e000000004700]),
  (38,[segment 70320128 1 2 0x4a13000000024000000004800]),
  (41,[segment 70320128 1 2 0x4b15000000028000000004880]),
  (44,[segment 70320128 1 2 0x4c1700000002c000000004900]),
  (48,[segment 16695098 2 2 0x134640000000c00000000128500000004980, segment 70320128 1 1 0x136000000004980]),
  (51,[segment 16794464 2 3 0x4e1c0000001366c0000000d0000000012a540000004a00, segment 70320128 1 1 0x13a000000004a00]),
  (53,[segment 16756206 3 2 0x4e9d000000038000000004b1600000012a540000004a00, segment 70320128 1 1 0x13e000000004a00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb50_344 : Block grid 50 7 344 352 336 :=
  intervalBlock 50 344 b50_344 (by decide +kernel)

def b50_352 : List (ℕ × List Piece) := [
  (55,[segment 17201005 2 3 0x4f9f00000013c780000000e8000000012c580000004a80, segment 70320128 1 1 0x140000000004a80]),
  (57,[segment 17014091 3 2 0x502000000003e000000004b9700000012c580000004a80, segment 70320128 1 2 0x51a2000000142000000004a80]),
  (59,[segment 16752200 4 2 0x142840000001000000000130600000004b9700000012c580000004a80, segment 70320128 1 2 0x52a4000000146000000004a80]),
  (60,[segment 17135228 3 2 0x51a3000000044000000004b9700000012c580000004a80, segment 70320128 1 1 0x4a000000004a80]),
  (62,[segment 16880853 4 2 0x148900000001180000000130600000004b9700000012c580000004a80, segment 70320128 1 2 0x542700000004c000000004a80]),
  (63,[segment 16731946 4 2 0x14a940000001200000000130600000004b9700000012c580000004a80, segment 70320128 1 2 0x152800000004e000000004a80]),
  (64,[segment 16477354 4 1 0x1300000000130600000004b9700000012c580000004a80, segment 70320128 1 2 0x55a9000000050000000004a80]),
  (65,[segment 16196001 5 1 0x4e000000004c99000000130600000004b9700000012c580000004a00, segment 70320128 1 2 0x562a000000052000000004a00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb50_352 : Block grid 50 7 352 360 485 :=
  intervalBlock 50 352 b50_352 (by decide +kernel)

def b50_360 : List (ℕ × List Piece) := [
  (66,[segment 15934369 5 1 0x50000000004d1a000000132640000004c1800000012e5c0000004a00, segment 70320128 1 2 0x172c000000056000000004a00]),
  (66,[segment 15725055 5 1 0x52000000004d1a000000132640000004c1800000012e5c0000004980, segment 70320128 1 2 0x17ad000000058000000004980]),
  (66,[segment 15410481 5 1 0x54000000004d1a000000132640000004c1800000012e5c0000004900, segment 70320128 1 2 0x182d000000058000000004900]),
  (66,[segment 15073846 5 1 0x56000000004d9b000000134680000004c99000000130600000004880, segment 70320128 1 2 0x18ae00000005a000000004880]),
  (66,[segment 14684888 6 1 0x16000000001366c0000004d1a000000132640000004c1800000012e5c0000004780, segment 70320128 1 2 0x192f00000005c000000004780]),
  (66,[segment 14356588 6 1 0x1680000000138700000004d9b000000134680000004c99000000130600000004700, segment 70320128 1 2 0x19b000000005e000000004780]),
  (67,[segment 13690964 9 1 0x5a000000004e9d000000138700000004d9b000000134680000004c99000000130600000004b9700000012c580000004600, segment 70320128 1 2 0x1a3000000005e000000004700]),
  (68,[segment 13012968 11 1 0x5c000000004f9f00000013c780000004e9d000000138700000004d9b000000134640000004c1800000012e5c0000004b1600000012a540000004480, segment 70320128 2 2 0x68c4000000180000000011c380000004680])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb50_360 : Block grid 50 7 360 368 531 :=
  intervalBlock 50 360 b50_360 (by decide +kernel)

def b50_368 : List (ℕ × List Piece) := [
  (68,[segment 12278863 10 1 0x1780000000140800000004f9f00000013c780000004e9c000000136680000004c9800000012e580000004a95000000128500000004300, segment 70320128 1 2 0x1ab2000000062000000004680]),
  (68,[segment 10619988 9 1 0x600400000052240000001468c0000005121000000140780000004e9b0000001345c0000004b14000000126480000004891, segment 12985376 3 2 0x1ab2000000062000000004d9b000000134680000004580, segment 70320128 1 2 0x1b32000000062000000004680]),
  (68,[segment 10261848 8 1 0x18011392ab0488c0000005121000000140780000004e9b0000001345c0000004b14000000126480000004891, segment 12574549 3 2 0x1b32000000062000000004e1c0000001366c0000004500, segment 70320128 1 2 0x1bb3000000064000000004680]),
  (67,[segment 10457205 10 1 0x188113f20ea489000000051a30000001448800000050a000000013e780000004e9b000000134600000004b9600000012a500000004993, segment 70320128 1 3 0x6edc0000001b33000000064000000004500]),
  (68,[segment 9960680 10 1 0x188112ff9d04a94000000522412ff9d0468800000050a000000013e780000004e9b000000134600000004b9600000012a500000004993, segment 11719553 2 2 0x6ecc0000001900000000138700000004500, segment 70320128 1 2 0x1c34000000066000000004580]),
  (67,[segment 9607763 9 1 0x6208494d2992a412534a6468800000050a000000013e740000004e1a0000001325c0000004b15000000128500000004993, segment 11275273 2 2 0x6ed00000001980000000138700000004480, segment 70320128 1 2 0x1c34000000066000000004580]),
  (67,[segment 9437157 11 1 0x640847fff292a50000001489047fff291a2000000142800000004f9e00000013a700000004d9a000000132600000004b9600000012a540000004a14, segment 10818507 2 2 0x70d00000001980000000138700000004400, segment 70320128 1 2 0x1c34000000066000000004500]),
  (66,[segment 9027458 10 1 0x19031137f044c9844dfc112a41137f044684000000501f00000013c740000004e1b000000134640000004c1700000012c580000004a95, segment 10363757 2 2 0x70d0000000198000000013a740000004380, segment 70320128 1 2 0x1cb4000000066000000004480])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb50_368 : Block grid 50 7 368 376 539 :=
  intervalBlock 50 368 b50_368 (by decide +kernel)

def b50_376 : List (ℕ × List Piece) := [
  (65,[segment 8713424 10 1 0x1904109e9a04c94427a681223109e9a044800000004f9e00000013a700000004d9a000000132600000004b9700000012c580000004a95, segment 70320128 1 2 0x1c34000000066000000004380]),
  (64,[segment 8461125 10 1 0x1904102368a4c98408da292a4102368a4684000000501f00000013c740000004e1b000000134640000004c1800000012e5c0000004b16, segment 70320128 1 2 0x1c34000000066000000004300]),
  (63,[segment 8176864 11 1 0x66143e627013260f989c04a943e627012230f989c044843e6270101f00000013c740000004e1b000000134680000004c99000000130600000004b97, segment 70320128 1 2 0x1cb4000000066000000004280]),
  (63,[segment 7607425 9 1 0x66183a0a4093a70e829024c903a0a4091a10e8290240780000004e9c000000136680000004c99000000130600000004b97, segment 70320128 1 2 0x1cb4000000066000000004200]),
  (62,[segment 7115728 9 1 0x661c3649e813a70d927a04c903649e811a00d927a03e740000004e1b000000134680000004c99000000130600000004b97, segment 8135226 2 3 0x1cb9000000070d000000019800f8447440800000004100, segment 70320128 1 2 0x1cb5000000068000000004200]),
  (60,[segment 6799072 8 1 0x19880cf7dc04e9c33df7013240cf7dc0468033df700f9d0cf7dc0386c0000004d1a000000132640000004c18, segment 70320128 1 3 0x72e40000001c34000000066000000004080]),
  (58,[segment 6457433 7 1 0x662431442c93a50c510b2488431442c901e0c510b23a700000004d9b000000134680000004c99, segment 70320128 0 3 0x1cb9000000070d00000001980]),
  (57,[segment 5939369 6 1 0x198a0b541524e902d505491a00b541523e742d50548e1b000000134682d50548c99, segment 70320128 0 2 0x70d00000001980])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb50_376 : Block grid 50 7 376 384 492 :=
  intervalBlock 50 376 b50_376 (by decide +kernel)

def b50_384 : List (ℕ × List Piece) := [
  (55,[segment 5544595 6 1 0x190b0a9352650a02a4d4993a40a9352646802a4d498f9d0a93526386c2a4d498d1a, segment 70320128 0 2 0x70d00000001982]),
  (54,[segment 5137631 6 1 0x190c09cc9be509427326f922109cc9be407827326f8e9c09cc9be366c27326f8d1a, segment 70320128 0 2 0x70d00000001983]),
  (51,[segment 4808984 6 1 0x190d092c2304e9824b08c12a2092c230427c24b08c0f1d092c230387024b08c0d9b, segment 70320128 0 2 0x6ed00000001985]),
  (49,[segment 4455553 6 1 0x190e087f9024e9821fe4092a3087f902448021fe408f9e087f9023a7421fe408e1c, segment 70320128 0 2 0x6ed00000001986]),
  (47,[segment 3930056 6 1 0x188f077ef904e9c1dfbe41323077ef9044801dfbe40f9e077ef903a741dfbe40e1c, segment 70320128 0 2 0x6ccc0000001908]),
  (44,[segment 3551764 6 1 0x189106c64284e9c1b190a132406c642846841b190a101f06c64283c781b190a0e9d, segment 70320128 0 2 0x6ccc000000190a]),
  (41,[segment 3130071 5 1 0x604817e16b93a705f85ae4c9017e16b91a105f85ae407c17e16b8f1e, segment 70320128 0 2 0x6ac8000000188c]),
  (38,[segment 2620733 4 1 0x179404ffa7a4e9013fe9e91a104ffa7a407c13fe9e8f1e, segment 70320128 0 2 0x68c8000000188e])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb50_384 : Block grid 50 7 384 392 379 :=
  intervalBlock 50 384 b50_384 (by decide +kernel)

def b50_392 : List (ℕ × List Piece) := [
  (34,[segment 2203453 4 1 0x17960433e7a4c9410cf9e92220433e7a428010cf9e8f9f, segment 70320128 0 2 0x66c40000001810]),
  (31,[segment 1689391 3 1 0x5a5c0ce39793a60338e5e4a880ce39790a0, segment 70320128 0 2 0x62c00000001793]),
  (26,[segment 1233976 3 1 0x5868096a1c1323025a8704484096a1c1020, segment 70320128 0 2 0x5ebc0000001716]),
  (20,[segment 847365 3 1 0x567006770292a5019dc0a488c0677029122, segment 70320128 0 1 0x1619]),
  (12,[segment 363580 2 1 0x141f00b1878489002c61e11a3, segment 70320128 0 1 0x149d]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb50_392 : Block grid 50 7 392 400 123 :=
  intervalBlock 50 392 b50_392 (by decide +kernel)

def b50_400 : List (ℕ × List Piece) := [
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
theorem cb50_400 : Block grid 50 7 400 408 0 :=
  intervalBlock 50 400 b50_400 (by decide +kernel)

def b50_408 : List (ℕ × List Piece) := [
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
theorem cb50_408 : Block grid 50 7 408 416 0 :=
  intervalBlock 50 408 b50_408 (by decide +kernel)

def b50_416 : List (ℕ × List Piece) := [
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
theorem cb50_416 : Block grid 50 7 416 424 0 :=
  intervalBlock 50 416 b50_416 (by decide +kernel)

def b50_424 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (12,[segment 70320128 1 1 0x10a000000004280]),
  (25,[segment 70320128 1 1 0x18000000004580]),
  (34,[segment 70320128 1 1 0x22000000004780]),
  (40,[segment 70320128 1 1 0x28000000004900]),
  (46,[segment 70320128 1 1 0x2e000000004a80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb50_424 : Block grid 50 7 424 432 157 :=
  intervalBlock 50 424 b50_424 (by decide +kernel)

def b50_432 : List (ℕ × List Piece) := [
  (52,[segment 70320128 1 1 0x34000000004c00]),
  (57,[segment 70320128 1 1 0x3a000000004d00]),
  (62,[segment 70320128 1 2 0x502000000003e000000004e00]),
  (66,[segment 70320128 1 2 0x5122000000042000000004f00]),
  (71,[segment 15878489 2 2 0x148900000001180000000142840000005000, segment 70320128 1 1 0x14e000000005000]),
  (74,[segment 17392763 2 2 0x14c980000001280000000144880000005080, segment 70320128 1 1 0x152000000005080]),
  (78,[segment 16402166 2 2 0x1509c0000001300000000148900000005180, segment 70320128 1 1 0x156000000005180]),
  (81,[segment 17309924 2 2 0x154a4000000140000000014a940000005200, segment 70320128 1 1 0x15a000000005200])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb50_432 : Block grid 50 7 432 440 541 :=
  intervalBlock 50 432 b50_432 (by decide +kernel)

def b50_440 : List (ℕ × List Piece) := [
  (84,[segment 17876757 2 3 0x562c000000156a8000000148000000014c980000005280, segment 70320128 1 1 0x15e000000005280]),
  (88,[segment 16868373 2 3 0x572e00000015ab00000001580000000150a00000005380, segment 70320128 1 1 0x162000000005380]),
  (91,[segment 15669490 3 2 0x57ad00000005800000000552a000000152a40000005400, segment 70320128 1 1 0x164000000005400]),
  (94,[segment 16190808 3 3 0x162c4000000582f00000005c0000000055ab000000154a80000005480, segment 70320128 1 1 0x168000000005480]),
  (97,[segment 14895910 3 2 0x593000000005e0000000056ad000000158ac0000005500, segment 70320128 1 1 0x16a000000005500]),
  (99,[segment 16900938 3 3 0x168d000000059b10000000600000000056ad000000158b00000005580, segment 70320128 1 1 0x16e000000005580]),
  (102,[segment 15659275 3 2 0x5ab30000000640000000057af00000015cb40000005600, segment 70320128 1 1 0x170000000005600]),
  (104,[segment 17338383 3 3 0x16edc0000005b340000000660000000057af00000015cb40000005600, segment 70320128 1 2 0x5dba000000172000000005600])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb50_440 : Block grid 50 7 440 448 759 :=
  intervalBlock 50 440 b50_440 (by decide +kernel)

def b50_448 : List (ℕ × List Piece) := [
  (106,[segment 17488028 3 3 0x170e00000005bb500000006800000000583000000015eb80000005680, segment 70320128 1 1 0x176000000005680]),
  (109,[segment 16285477 4 2 0x172dc0000001b00000000164c800000058b1000000160bc0000005700, segment 70320128 1 2 0x5f3c000000176000000005700]),
  (111,[segment 17685663 4 3 0x5dbb000000174e00000001b80000000164c800000058b1000000160bc0000005700, segment 70320128 1 2 0x5fbe00000017a000000005700]),
  (113,[segment 17739303 4 3 0x5e3c000000176e40000001c00000000166cc0000005932000000162c00000005780, segment 70320128 1 2 0x60bf00000017c000000005780]),
  (115,[segment 17767442 4 3 0x5ebd000000178ec0000001d00000000168d000000059b3000000164c00000005780, segment 70320128 1 2 0x613f00000017c000000005780]),
  (116,[segment 18852547 4 2 0x17cf00000001d80000000168d000000059b3000000164c00000005780, segment 70320128 1 2 0x6241000000180000000005780]),
  (118,[segment 18827429 4 2 0x17ef40000001e0000000016ad40000005a33000000164c00000005780, segment 70320128 1 2 0x62c1000000180000000005780]),
  (120,[segment 19738167 4 3 0x60c1000000180fc0000001f0000000016ad40000005a34000000166c40000005800, segment 70320128 1 2 0x6343000000184000000005800])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb50_448 : Block grid 50 7 448 456 908 :=
  intervalBlock 50 448 b50_448 (by decide +kernel)

def b50_456 : List (ℕ × List Piece) := [
  (122,[segment 19678319 4 3 0x6142000000183000000001f8000000016cd80000005ab4000000166c40000005800, segment 70320128 1 2 0x6444000000086000000005800]),
  (123,[segment 20462536 4 3 0x61c300000018504000000200000000016cd80000005ab4000000166c40000005800, segment 70320128 1 2 0x64c5000000088000000005800]),
  (124,[segment 21153188 4 3 0x624400000018708000000208000000016cd80000005ab4000000166c40000005800, segment 70320128 1 2 0x65c700000008c000000005800]),
  (126,[segment 21064794 5 2 0x62c4000000086000000005bb700000016cd80000005ab4000000166c40000005800, segment 70320128 1 2 0x664800000008e000000005800]),
  (127,[segment 21679547 5 2 0x6345000000088000000005bb700000016cd80000005ab4000000166c40000005800, segment 70320128 1 2 0x66c9000000090000000005800]),
  (128,[segment 22227060 5 2 0x63c600000008a000000005bb700000016cd80000005ab4000000166c40000005800, segment 70320128 1 2 0x674a000000092000000005800]),
  (128,[segment 23241795 6 2 0x1911c000000230000000016cd80000005ab5000000168d000000059b2000000162c00000005780, segment 70320128 1 2 0x684b000000094000000005780]),
  (129,[segment 23641822 6 2 0x19320000000238000000016cd80000005ab5000000168d000000059b2000000162c00000005780, segment 70320128 1 2 0x68cc000000096000000005780])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb50_456 : Block grid 50 7 456 464 1007 :=
  intervalBlock 50 456 b50_456 (by decide +kernel)

def b50_464 : List (ℕ × List Piece) := [
  (131,[segment 23575323 6 3 0x654a00000019324000000240000000016edc0000005b3600000016ad40000005a33000000164c00000005780, segment 70320128 1 2 0x694d000000098000000005780]),
  (131,[segment 24337709 7 3 0x1972c000000654a000000092000000005b3600000016ad40000005a34000000166cc0000005931000000160bc0000005700, segment 70320128 1 2 0x2a4e00000009a000000005700]),
  (132,[segment 24279757 7 2 0x65cb000000094000000005bb700000016cd80000005ab5000000168cc0000005931000000160bc0000005700, segment 70320128 1 2 0x2acf00000009c000000005700]),
  (132,[segment 24919847 8 2 0x19930000000258000000016cd80000005ab5000000168d000000059b2000000162c000000057af00000015cb80000005680, segment 70320128 1 2 0x2b5000000009e000000005680]),
  (133,[segment 25174659 9 2 0x66cd000000098000000005b3600000016ad40000005a34000000166cc0000005931000000160c000000057af00000015cb80000005680, segment 70320128 1 2 0x6bd10000000a0000000005680]),
  (133,[segment 25384443 10 2 0x19d38000000268000000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb80000005600, segment 70320128 1 2 0x6c520000000a2000000005600]),
  (133,[segment 25434473 10 2 0x19f3c000000270000000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb80000005580, segment 70320128 1 2 0x2cd20000000a2000000005580]),
  (133,[segment 25194183 9 1 0x9e000000005bb700000016cd80000005ab5000000168d000000059b2000000162c000000057af00000015cb80000005500, segment 70320128 1 2 0x2d530000000a4000000005500])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb50_464 : Block grid 50 7 464 472 1058 :=
  intervalBlock 50 464 b50_464 (by decide +kernel)

def b50_472 : List (ℕ × List Piece) := [
  (134,[segment 25198602 10 1 0x280000000016edc0000005b3600000016ad40000005a34000000166cc0000005931000000160c000000057af00000015cb80000005500, segment 70320128 1 2 0x2dd40000000a6000000005500]),
  (134,[segment 25184030 11 1 0xa2000000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb80000005480, segment 70320128 1 2 0x2e550000000a8000000005480]),
  (133,[segment 25363417 10 1 0x290000000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb80000005400, segment 70320128 1 2 0x2e550000000a8000000005400]),
  (133,[segment 25094409 11 1 0xa4000000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc000000572e00000015ab40000005380, segment 70320128 1 2 0x2ed60000000aa000000005380]),
  (133,[segment 25029696 11 1 0xa6000000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc000000572e00000015ab40000005300, segment 70320128 1 2 0x2f560000000aa000000005300]),
  (133,[segment 24945536 11 1 0xa8000000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc000000572e00000015ab40000005280, segment 70320128 1 2 0x2f570000000ac000000005280]),
  (133,[segment 24791710 12 1 0x2a8000000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc000000572e00000015ab40000005180, segment 70320128 1 2 0x2fd80000000ae000000005200]),
  (133,[segment 24514026 13 1 0xaa000000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb800000056ad000000158b00000005100, segment 70320128 1 2 0x30580000000ae000000005180])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb50_472 : Block grid 50 7 472 480 1066 :=
  intervalBlock 50 472 b50_472 (by decide +kernel)

def b50_480 : List (ℕ × List Piece) := [
  (133,[segment 24380992 13 1 0xac000000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb800000056ad000000158b00000005080, segment 70320128 1 3 0xc58800000030590000000b0000000005100]),
  (133,[segment 24226621 13 1 0xae000000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb800000056ad000000158b00000005000, segment 70320128 1 3 0xc58800000030d90000000b0000000005080]),
  (132,[segment 23850759 14 1 0x2b80000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb800000056ad000000158b00000004f00, segment 70320128 1 3 0xc78800000030da0000000b2000000005000]),
  (132,[segment 23653550 14 1 0x2c0000000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc000000572e00000015ab4000000562c000000156ac0000004e80, segment 70320128 1 3 0xc78c000000315a0000000b2000000004f80]),
  (131,[segment 23438501 14 1 0x2c0000000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc000000572e00000015ab4000000562c000000156ac0000004e00, segment 70320128 1 3 0xc98c000000315b0000000b4000000004f00]),
  (131,[segment 23019255 15 1 0xb2000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc000000572e00000015ab4000000562c000000156ac0000004d00, segment 70320128 1 3 0xc99000000031db0000000b4000000004e80]),
  (130,[segment 22734344 15 1 0xb2000000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb800000056ad000000158b000000055ab000000154a80000004c80, segment 70320128 1 3 0xcb9000000031db0000000b4000000004e00]),
  (129,[segment 22782768 15 1 0xb400add1981e3c2b7466076ecadd1981d3a2b7466072e40000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb800000056ad000000158b00000004b80, segment 70320128 1 2 0x325c0000000b6000000004d80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb50_480 : Block grid 50 7 480 488 1051 :=
  intervalBlock 50 480 b50_480 (by decide +kernel)

def b50_488 : List (ℕ × List Piece) := [
  (129,[segment 22641832 17 1 0xb400acbe541fbf2b2f9507cf8acbe541ebd2b2f95078f0acbe541dbb2b2f95074e8acbe541cb92b2f95070e0acbe541bb72b2f9506cd800000059b3000000164c800000058b1000000160c000000057af00000015cb80000004a80, segment 70320128 1 3 0xcd94000000325c0000000b6000000004d00]),
  (129,[segment 22316251 17 1 0xb600aa426da1422a909b68304aa426da0402a909b67efcaa426d9f3e2a909b67af4aa426d9e3c2a909b676ecaa426d9d3a2a909b672e4aa426d9c382a909b66edcaa426d9b362a909b66ad4aa426d9a342a909b666cc0000004a00, segment 70320128 1 3 0xcd94000000325d0000000b8000000004c80]),
  (128,[segment 22423883 16 1 0x2d802ac52968508ab14a5a0c12ac52968100ab14a59fbf2ac52967cf8ab14a59ebc2ac529676e8ab14a59cb92ac529670e0ab14a59bb72ac52966cd8ab14a59ab52ac529668d0ab14a599b32ac529664c80000004900, segment 70320128 1 3 0xcf9800000032dd0000000b8000000004c00]),
  (128,[segment 22437621 15 1 0xb800ab2f7aa1c32acbdea8508ab2f7aa0c12acbdea8100ab2f7a9fbe2acbdea7af0ab2f7a9dba2acbdea72e0ab2f7a9bb72acbdea6cd8ab2f7a9ab52acbdea68d0ab2f7a99b32acbdea64c80000004800, segment 70320128 1 3 0xcf9800000032dd0000000b8000000004b80]),
  (127,[segment 22616996 16 1 0x2e002b23748870cac8dd221422b237488304ac8dd220402b237487ef8ac8dd21ebc2b2374876e8ac8dd21cb82b237486edcac8dd21b362b237486ad4ac8dd21a342b2374866ccac8dd219322b2374862c40000004700, segment 70320128 1 3 0xd1a0000000335e0000000ba000000004b00]),
  (127,[segment 22454228 16 1 0x2e002ad3fa88910ab4fea21c32ad3fa88508ab4fea20c12ad3fa880fcab4fea1f3d2ad3fa878ecab4fea1d392ad3fa870dcab4fea1b352ad3fa868d0ab4fea19b32ad3fa864c8ab4fea18b12ad3fa860c00000004600, segment 70320128 1 3 0xd19c000000335e0000000ba000000004a80]),
  (126,[segment 22598736 16 1 0x2e802b1a8a08910ac6a2821c32b1a8a08508ac6a2820c12b1a8a080fcac6a281f3d2b1a8a078ecac6a281d392b1a8a070dcac6a281b352b1a8a068d0ac6a2819b32b1a8a064c8ac6a2818b12b1a8a060c00000004500, segment 70320128 1 3 0xd19c000000335e0000000ba000000004a00]),
  (126,[segment 22358432 17 1 0xba00aa94d022c52aa53408910aa94d021c32aa53408504aa94d0203f2aa53407cf4aa94d01e3b2aa534074e4aa94d01c372aa53406cd4aa94d01a332aa534064c8aa94d018b12aa534060c0aa94d017af2aa53405cb80000004380, segment 70320128 1 4 0x34e90000000d1a000000033de0000000ba000000004980])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb50_488 : Block grid 50 7 488 496 1020 :=
  intervalBlock 50 488 b50_488 (by decide +kernel)

def b50_496 : List (ℕ × List Piece) := [
  (125,[segment 22098248 16 1 0x2e802a262908d18a898a422c52a26290890ca898a421412a2629080f8a898a41ebb2a2629074e0a898a41bb62a262906ad0a898a419b22a2629062c4a898a418302a262905ebca898a4172e2a262905ab40000004200, segment 70320128 1 3 0xd3a000000033df0000000bc000000004900]),
  (124,[segment 21243678 14 1 0x2e812884e3c9120a2138f23c62884e3c8b0ca2138f21402884e3c7ef0a2138f1db82884e3c6ed4a2138f1a322884e3c62c0a2138f17ae2884e3c5ab4a2138f162c2884e3c56aca2138f152a, segment 24560209 2 3 0x34e80000000cf7c0000002f002ed84a274e80000004800, segment 70320128 1 2 0x345f0000000bc000000004900]),
  (123,[segment 21775144 15 1 0xbc04a6219423c729886508d18a6219422c429886508704a62194203e29886507aeca621941d3829886506ed4a621941a33298865064c4a62194182f29886505cb8a6219416ad298865058b0a6219415ab, segment 24628166 2 3 0x34e80000000cf7c0000002f002ef978c74e80000004780, segment 70320128 1 3 0xd5a4000000345f0000000bc000000004800]),
  (122,[segment 21829028 15 1 0xbc04a68ad223c729a2b488d18a68ad222c429a2b488708a68ad220bf29a2b487cf0a68ad21db929a2b4870d8a68ad21ab429a2b4866c8a68ad218b029a2b485ebca68ad2172e29a2b485ab4a68ad2162c, segment 70320128 1 4 0x356a0000000d3a000000033df0000000bc000000004700]),
  (120,[segment 22046398 16 1 0x2f022a0cd7c8d18a8335f22c52a0cd7c8910a8335f21c22a0cd7c8300a8335f1fbd2a0cd7c78e8a8335f1cb72a0cd7c6cd4a8335f1a332a0cd7c64c4a8335f18302a0cd7c5ebca8335f172e2a0cd7c5ab4a8335f162c, segment 70320128 1 3 0xd5a4000000345f0000000bc000000004600]),
  (119,[segment 21961555 16 1 0x2f0329e36a68d18a78da9a2c529e36a68910a78da9a1c229e36a68300a78da99fbd29e36a678e8a78da99cb729e36a66cd4a78da99a3329e36a664c4a78da9983029e36a65ebca78da9972e29e36a65ab4a78da9962c, segment 70320128 1 3 0xd5a4000000345f0000000bc000000004580]),
  (118,[segment 21999602 15 1 0xbc0ca7d7f9234629f5fe48b14a7d7f9224329f5fe48504a7d7f9203f29f5fe47cf0a7d7f91db929f5fe470dca7d7f91b3529f5fe468cca7d7f9193129f5fe460c0a7d7f917af29f5fe45cb8a7d7f916ad, segment 70320128 1 3 0xd5a4000000345f0000000bc000000004500]),
  (116,[segment 22053279 16 1 0x2f042a1033e8b14a840cfa2442a1033e8708a840cfa0c02a1033e7ef8a840cf9ebc2a1033e76e8a840cf9cb82a1033e6ed8a840cf9ab42a1033e66c8a840cf98b12a1033e60c0a840cf97af2a1033e5cb8a840cf96ad, segment 70320128 1 3 0xd5a4000000345f0000000bc000000004400])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb50_496 : Block grid 50 7 496 504 967 :=
  intervalBlock 50 496 b50_496 (by decide +kernel)

def b50_504 : List (ℕ × List Piece) := [
  (114,[segment 22126088 16 1 0x2f052a33c108b14a8cf0422442a33c10870ca8cf0421412a33c1080fca8cf041f3d2a33c1078eca8cf041d392a33c1070dca8cf041b352a33c1068cca8cf0419322a33c1062c4a8cf0418302a33c105ebca8cf04172e, segment 70320128 1 3 0xd5a4000000345f0000000bc000000004380]),
  (113,[segment 21987684 16 1 0x2f0629f02c88b14a7c0b2224429f02c8870ca7c0b2214129f02c880fca7c0b21f3d29f02c878eca7c0b21d3929f02c870dca7c0b21b3529f02c868cca7c0b2193229f02c862c4a7c0b2183029f02c85ebca7c0b2172e, segment 70320128 1 3 0xd5a4000000345f0000000bc000000004280]),
  (111,[segment 21862328 16 1 0x2f0729b2f708910a6cbdc21c329b2f708508a6cbdc20c029b2f707ef8a6cbdc1ebc29b2f7076e8a6cbdc1cb829b2f706ed8a6cbdc1ab429b2f7066cca6cbdc193229b2f7062c4a6cbdc183029b2f705ebca6cbdc172e, segment 70320128 1 3 0xd5a4000000345f0000000bc000000004180]),
  (109,[segment 21670297 16 1 0x2f0929553328b14a554cca2442955332870ca554cca14229553328300a554cc9fbe29553327af0a554cc9dba295533272e0a554cc9bb629553326ad0a554cc99b3295533264c8a554cc98b1295533260c0a554cc97af, segment 70320128 1 3 0xd5a4000000345f0000000bc00a554cc8100]),
  (107,[segment 21731816 16 1 0x2f0a29733d08910a5ccf421c329733d08508a5ccf420c129733d080fca5ccf41f3d29733d078eca5ccf41d3929733d070dca5ccf41b3529733d068d0a5ccf419b329733d064c8a5ccf418b129733d060c0a5ccf417af, segment 70320128 0 3 0x35690000000d17c0000002f00]),
  (106,[segment 21300893 16 1 0x2f0c28a0d3a8b14a2834ea24428a0d3a870ca2834ea14228a0d3a8300a2834e9fbe28a0d3a7af0a2834e9dba28a0d3a72e0a2834e9bb628a0d3a6ad0a2834e99b328a0d3a64c8a2834e98b128a0d3a60c0a2834e97af, segment 70320128 0 5 0x356a0000000d3a000000033df0000000bc4c0000000901]),
  (102,[segment 21522580 16 1 0x2f0d290d128870ca4344a2142290d1288304a4344a2040290d1287efca4344a1f3d290d12878eca4344a1d39290d12870dca4344a1b36290d1286ad4a4344a1a34290d12866cca4344a1932290d12862c4a4344a1830, segment 70320128 0 5 0x34e80000000cf7c0000002f1d000000038180000000284]),
  (97,[segment 21514560 16 1 0x2e8f29092808508a424a020c129092808100a424a01fbf29092807cf8a424a01ebc290928076e8a424a01cb9290928070e0a424a01bb729092806cd8a424a01ab5290928068d0a424a019b3290928064c8a424a018b1, segment 70320128 0 4 0xd3a000000033df0000000bc3c0000000708])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb50_504 : Block grid 50 7 504 512 859 :=
  intervalBlock 50 504 b50_504 (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem band50 : Block grid 50 7 0 512 30559 :=
  (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb50_000 cb50_008) (EHP.Certificates.SexticBands.join cb50_016 cb50_024)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb50_032 cb50_040) (EHP.Certificates.SexticBands.join cb50_048 cb50_056))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb50_064 cb50_072) (EHP.Certificates.SexticBands.join cb50_080 cb50_088)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb50_096 cb50_104) (EHP.Certificates.SexticBands.join cb50_112 cb50_120)))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb50_128 cb50_136) (EHP.Certificates.SexticBands.join cb50_144 cb50_152)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb50_160 cb50_168) (EHP.Certificates.SexticBands.join cb50_176 cb50_184))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb50_192 cb50_200) (EHP.Certificates.SexticBands.join cb50_208 cb50_216)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb50_224 cb50_232) (EHP.Certificates.SexticBands.join cb50_240 cb50_248))))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb50_256 cb50_264) (EHP.Certificates.SexticBands.join cb50_272 cb50_280)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb50_288 cb50_296) (EHP.Certificates.SexticBands.join cb50_304 cb50_312))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb50_320 cb50_328) (EHP.Certificates.SexticBands.join cb50_336 cb50_344)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb50_352 cb50_360) (EHP.Certificates.SexticBands.join cb50_368 cb50_376)))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb50_384 cb50_392) (EHP.Certificates.SexticBands.join cb50_400 cb50_408)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb50_416 cb50_424) (EHP.Certificates.SexticBands.join cb50_432 cb50_440))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb50_448 cb50_456) (EHP.Certificates.SexticBands.join cb50_464 cb50_472)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb50_480 cb50_488) (EHP.Certificates.SexticBands.join cb50_496 cb50_504))))))

def b57_000 : List (ℕ × List Piece) := [
  (93,[segment 20103336 15 1 0xb848996054214226581508304996054204026581507efc9960541f3d265815078ec9960541d39265815070e09960541bb726581506cd89960541ab5265815068d099605419b3265815064c899605418b1, segment 70320128 0 4 0xd19c000000335e0000000ba90000000118c]),
  (103,[segment 19681821 16 2 0xb8500000004280258a43a870c96290ea142258a43a830496290ea040258a43a7efc96290e9f3d258a43a78ec96290e9d39258a43a70e096290e9bb7258a43a6cd896290e9ab5258a43a68d096290e99b3258a43a64c80000004280, segment 70320128 1 4 0x33e60000000cb740000002e0f00000010e000000004280]),
  (109,[segment 19027141 16 2 0xb8580000004400244a98a8910912a62a1c3244a98a8508912a62a0c1244a98a80fc912a629f3d244a98a78ec912a629d39244a98a70dc912a629b36244a98a6ad4912a629a34244a98a66cc912a629932244a98a62c40000004400, segment 70320128 1 4 0x33e60000000cb740000002e11000000118000000004400]),
  (114,[segment 18333392 15 2 0x2d97000000116008bdf6822c522f7da089108bdf6821c322f7da085048bdf68203f22f7da07cf48bdf681e3b22f7da074e48bdf681c3722f7da06cd48bdf681a3422f7da066cc8bdf68193222f7da062c40000004580, segment 70320128 1 5 0xcf9c00000033650000000c9700000002d9200000011e000000004580]),
  (120,[segment 17227655 15 2 0x2d9900000011a00836fc3a3c720dbf0e8d18836fc3a2c420dbf0e8708836fc3a0bf20dbf0e7cf0836fc39db920dbf0e70dc836fc39b3520dbf0e68cc836fc3993220dbf0e62c4836fc3983020dbf0e5ebc0000004680, segment 70320128 4 5 0x33650000000c9700000002d940000001264c000000490000000012040000000478f00000011c380000004680]),
  (122,[segment 16824572 14 2 0xb668000000478020171f88f1c805c7e234620171f88b10805c7e21c220171f882fc805c7e1f3c20171f876e4805c7e1c3720171f86cd4805c7e1a3320171f864c8805c7e18b120171f860c00000004780, segment 19037471 4 4 0xcb9000000031dc0000000b6580000004a80244fa3e76ec0000004912000000122400000004780, segment 70320128 2 4 0xcd94000000325c0000000b6580000004a80000000124400000004780]),
  (123,[segment 16407715 15 2 0x2d1c000000122007d2e51a3c71f4b9468d187d2e51a2c51f4b946890c7d2e51a1401f4b9467ef47d2e519e3a1f4b94672e07d2e519bb61f4b9466ad07d2e5199b31f4b94664c87d2e5198b11f4b94660c00000004880, segment 70320128 2 4 0xcb9000000031dc0000000b6640000004c00000000128480000004880]),
  (124,[segment 16097211 14 2 0xb47400000049801eb3f768d187acfdda2c51eb3f76890c7acfdda1411eb3f7680f87acfdd9ebb1eb3f7674e47acfdd9c371eb3f766cd47acfdd9a341eb3f7666cc7acfdd99321eb3f7662c40000004980, segment 70320128 3 4 0x32630000000c56c0000002d1b000000134000000004b1600000012a500000004980])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb57_000 : Block grid 57 7 0 8 908 :=
  intervalBlock 57 0 b57_000 (by decide +kernel)

def b57_008 : List (ℕ × List Piece) := [
  (126,[segment 16510945 14 8 0xb47c0000004f1e00000013a740000004e1c0000001366c0000004d1a000000132640000004a801f7dfc289107df7f0a1c31f7dfc285087df7f0a0c11f7dfc280fc7df7f09f3d1f7dfc278ec7df7f09d3a1f7dfc272e47df7f09c381f7dfc26edc7df7f09b361f7dfc26ad40000004a80, segment 70320128 3 4 0x32630000000c56c0000002d1e00000013a000000004c1800000012e580000004a80]),
  (127,[segment 16045645 13 10 0x2ca000000013e7c0000004f1e00000013a740000004e1c0000001366c0000004d1a000000132640000004c1800000012c007a6b26a2441e9ac9a870c7a6b26a1421e9ac9a83047a6b26a03f1e9ac9a7cf47a6b269e3b1e9ac9a74e87a6b269cb91e9ac9a70e07a6b269bb71e9ac9a6cd80000004b00, segment 70320128 2 5 0x32640000000c78c000000315b0000000b4800000004f800000001325c0000004b00]),
  (127,[segment 15876168 13 7 0xb28800000050a000000013e780000004e9c000000136680000004c990000001300079202421421e48090830479202420401e480907efc7920241f3e1e480907af47920241e3c1e4809076ec7920241d3a1e4809072e47920241c381e480906edc0000004c00, segment 70320128 2 4 0xc78800000030da0000000b2880000005080000000136640000004c00]),
  (129,[segment 15231824 14 5 0x2c23000000144800000004f9d0000001386c0000004d001d0d6a0870c7435a821421d0d6a083047435a820401d0d6a07efc7435a81f3e1d0d6a07af47435a81e3c1d0d6a076ec7435a81d3a1d0d6a072e47435a81c381d0d6a06edc0000004d00, segment 15955419 3 4 0x31610000000c1680000002ca40000001460079baed9ebd0000001386c0000004d00, segment 70320128 2 5 0x31e30000000c58800000030da0000000b29400000052000000001386c0000004d00]),
  (129,[segment 14808716 12 5 0x2c2600000014a8c000000512000000013e740000004e001c3ed18870c70fb4621421c3ed18830470fb4620401c3ed187efc70fb461f3e1c3ed187af470fb461e3c1c3ed1876ec70fb461d3a1c3ed1872e40000004e00, segment 70320128 2 4 0xc58800000030590000000b098000000528000000013c740000004e00]),
  (129,[segment 14290436 12 4 0xae9800000052a2000000142780000004e801b41c08870c6d070221421b41c0883046d070220401b41c087efc6d07021f3e1b41c087af46d07021e3c1b41c0876ec6d07021d3a1b41c0872e40000004e80, segment 70320128 2 4 0xc3800000002fd90000000b0a0000000538000000013e780000004e80]),
  (129,[segment 13896249 10 4 0xaea40000005425000000148800000004f801a8147285086a051ca0c11a8147281006a051c9fbf1a814727cf86a051c9ebd1a8147278f06a051c9dbb1a8147274e80000004f80, segment 70320128 1 4 0x30600000000bf640000002c2a000000152000000004f80]),
  (130,[segment 13222530 11 3 0xac9c00000053210000001400064e14121c31938504850864e14120c11938504810064e1411fbf19385047cf864e1411ebd193850478f064e1411dbb193850474e80000005000, segment 70320128 2 4 0xbf7c0000002f580000000aeb00000005580000000142840000005000])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb57_008 : Block grid 57 7 8 16 1026 :=
  intervalBlock 57 8 b57_008 (by decide +kernel)

def b57_016 : List (ℕ × List Piece) := [
  (130,[segment 12763775 9 3 0xaca400000054230000001440061613fa14218584fe830461613fa04018584fe7efc61613f9f3e18584fe7af461613f9e3c18584fe76ec0000005100, segment 70320128 1 4 0x2f5e0000000bb600000002bad000000158000000005100]),
  (130,[segment 12115558 9 3 0xaaac0000005524000000146005c6f3321c3171bccc85085c6f3320c1171bccc81005c6f331fbf171bccc7cf85c6f331ebd171bccc78f00000005180, segment 70320128 1 4 0x2edd0000000b95c0000002b2f00000015c000000005180]),
  (130,[segment 11551285 9 3 0xa8b400000056250000001480058211aa1c3160846a850858211aa0c1160846a810058211a9fbf160846a7cf858211a9ebd160846a78f00000005200, segment 70320128 1 4 0x2e5c0000000b75c0000002b3000000015e000000005200]),
  (131,[segment 10979577 8 3 0x2a2f00000015c9c000000530014f11f2870c53c47ca14214f11f2830453c47ca04014f11f27efc53c47c9f3e14f11f27af40000005300, segment 70320128 1 4 0x2ddb0000000b5580000002ab1000000160000000005300]),
  (131,[segment 10699385 8 3 0x29b1000000160a0000000538000000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c00000005380, segment 70320128 1 3 0xb5580000002ab3000000164000000005380]),
  (131,[segment 10675209 8 3 0x2932000000162a4000000540000000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c00000005400, segment 70320128 1 3 0xb3540000002a34000000166000000005400]),
  (132,[segment 10713097 8 3 0x2934000000166a8000000548000000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c40000005480, segment 70320128 1 3 0xb3540000002a3600000016a000000005480]),
  (133,[segment 10609152 8 3 0x28b600000016ab0000000558000000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c40000005580, segment 70320128 1 3 0xb15000000029b700000016c000000005580])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb57_016 : Block grid 57 7 16 24 1048 :=
  intervalBlock 57 16 b57_016 (by decide +kernel)

def b57_024 : List (ℕ × List Piece) := [
  (133,[segment 10510605 8 3 0x283700000016cb40000005600000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c80000005600, segment 70320128 1 3 0xaf5000000029b800000016e000000005600]),
  (133,[segment 10403425 8 3 0x27b800000016eb80000005680000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c80000005680, segment 70320128 1 3 0xad4c0000002939000000170000000005680]),
  (133,[segment 10283866 7 3 0x9ee80000005caf00000015c000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005700, segment 70320128 1 3 0xad4c000000293b000000174000000005700]),
  (133,[segment 10083492 7 2 0x273000000015e000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005780, segment 70320128 1 3 0xab4800000028bc000000176000000005780]),
  (134,[segment 9768035 8 2 0x9ac40000005800000000172e40000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005800, segment 70320128 1 3 0xa94800000028bc000000176000000005800]),
  (134,[segment 9485020 8 2 0x98c80000005880000000172e40000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005880, segment 70320128 1 3 0xa744000000283d000000178000000005880]),
  (133,[segment 9128353 8 2 0x96c80000005880000000172e40000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005880, segment 70320128 1 3 0xa54000000027be00000017a000000005880]),
  (132,[segment 9001932 7 2 0x2533000000164000000005cb9000000170e00000005bb700000016cd80000005ab5000000168d00000005900, segment 70320128 1 3 0xa34000000027bf00000017c000000005900])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb57_024 : Block grid 57 7 24 32 1065 :=
  intervalBlock 57 24 b57_024 (by decide +kernel)

def b57_032 : List (ℕ × List Piece) := [
  (132,[segment 8615589 7 2 0x24b4000000166000000005cb9000000170e00000005bb700000016cd80000005ab5000000168d00000005980, segment 70320128 1 3 0xa13c000000273f00000017c000000005980]),
  (132,[segment 8193055 7 2 0x2435000000168000000005d3a000000172e40000005c3800000016edc0000005b3600000016ad40000005a00, segment 70320128 1 3 0x9f3800000026c000000017e000000005a00]),
  (131,[segment 7839621 7 2 0x23b5000000168000000005d3a000000172e40000005c3800000016edc0000005b3600000016ad40000005a00, segment 70320128 1 3 0x9d38000000264000000017e000000005a00]),
  (131,[segment 6836612 5 2 0x22b600000016a000000005e3c000000176ec0000005d39000000170d80000005a80, segment 70320128 1 3 0x992c000000254000000017e000000005a80]),
  (129,[segment 7079500 5 4 0x62c500000008904000000603600000016a000000005d3a000000172e40000005c3800000016ed80000005a80, segment 70320128 1 2 0x254000000017e000000005a80]),
  (129,[segment 6369269 5 4 0x624400000018704000000603700000016c000000005dbb000000174e80000005cb9000000170dc0000005b00, segment 70320128 1 3 0x19324000000244000000017e000000005b00]),
  (128,[segment 5932180 4 3 0x61c1000000180dc0000005b00000000176ec0000005d3a000000172dc0000005b00, segment 70320128 1 3 0x1912000000023c000000017e000000005b00]),
  (127,[segment 5474901 4 3 0x6141000000180dc0000005b00000000176ec0000005d3a000000172dc0000005b00, segment 70320128 1 3 0x18f1c000000634000000017e000000005b00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb57_032 : Block grid 57 7 32 40 1039 :=
  intervalBlock 57 32 b57_032 (by decide +kernel)

def b57_040 : List (ℕ × List Piece) := [
  (127,[segment 4997497 3 4 0x614200000018304000000603800000016e000000005dbb000000174e00000005b80, segment 70320128 1 3 0x18d1800000062c000000017e000000005b80]),
  (126,[segment 4497698 3 3 0x18304000000603800000016e000000005dbb000000174e00000005b80, segment 70320128 1 3 0x18b14000000624000000017e000000005b80]),
  (124,[segment 4380713 3 3 0x181000000005fb800000016e000000005d3a000000172e00000005b80, segment 70320128 1 2 0x624000000017e000000005b80]),
  (123,[segment 3779248 3 3 0x17efc0000005f3800000016e000000005d3a000000172e00000005b80, segment 70320128 1 2 0x613f00000017c000000005b80]),
  (122,[segment 3148142 3 3 0x17cf80000005eb800000016e000000005d3a000000172e00000005b80, segment 70320128 1 2 0x60be00000017a000000005b80]),
  (120,[segment 2944284 3 3 0x17af40000005e3800000016e000000005cb9000000170e00000005b80, segment 70320128 1 2 0x603e00000017a000000005b80]),
  (119,[segment 2310107 3 3 0x178f00000005db800000016e000000005cb9000000170e00000005b80, segment 70320128 1 2 0x5f3d000000178000000005b80]),
  (117,[segment 2080269 2 3 0x5dbb000000174e00000005b80000000170e00000005b80, segment 70320128 1 1 0x178000000005b80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb57_040 : Block grid 57 7 40 48 978 :=
  intervalBlock 57 40 b57_040 (by decide +kernel)

def b57_048 : List (ℕ × List Piece) := [
  (115,[segment 70320128 1 3 0x174e80000005cb800000016e000000005b80]),
  (114,[segment 70320128 1 3 0x172e40000005c3800000016e000000005b80]),
  (111,[segment 70320128 1 2 0x5bb700000016c000000005b00]),
  (110,[segment 70320128 1 1 0x16c000000005b00]),
  (108,[segment 70320128 1 1 0x16a000000005a80]),
  (108,[segment 70320128 1 1 0x16a000000005a80]),
  (106,[segment 70320128 1 1 0x168000000005a00]),
  (106,[segment 70320128 1 1 0x168000000005a00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb57_048 : Block grid 57 7 48 56 878 :=
  intervalBlock 57 48 b57_048 (by decide +kernel)

def b57_056 : List (ℕ × List Piece) := [
  (104,[segment 70320128 1 1 0x166000000005980]),
  (102,[segment 70320128 1 1 0x164000000005900]),
  (102,[segment 70320128 1 1 0x164000000005900]),
  (100,[segment 70320128 1 1 0x162000000005880]),
  (98,[segment 70320128 1 1 0x160000000005800]),
  (96,[segment 70320128 1 1 0x15e000000005780]),
  (94,[segment 70320128 1 1 0x15c000000005700]),
  (92,[segment 70320128 1 1 0x15a000000005680])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb57_056 : Block grid 57 7 56 64 788 :=
  intervalBlock 57 56 b57_056 (by decide +kernel)

def b57_064 : List (ℕ × List Piece) := [
  (90,[segment 70320128 1 1 0x158000000005600]),
  (86,[segment 70320128 1 1 0x154000000005500]),
  (84,[segment 70320128 1 1 0x152000000005480]),
  (82,[segment 70320128 1 1 0x150000000005400]),
  (85,[segment 70320128 1 2 0x203c00000014e000000005380]),
  (91,[segment 684013 3 2 0x213900000014a000537f6a03f014dfda7cf00000005280, segment 70320128 1 2 0x21b700000014e000000005280]),
  (95,[segment 1365677 4 2 0x88d80000005200029ad5a80f80a6b569ebc029ad5a76ec0000005200, segment 70320128 1 3 0x8f1800000022b400000014c000000005200]),
  (97,[segment 1807485 5 2 0x2335000000144000dca3ea0c003728fa7ef00dca3e9dba03728fa72e40000005100, segment 70320128 1 4 0x24c90000000911c000000233200000014a000000005100])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb57_064 : Block grid 57 7 64 72 710 :=
  intervalBlock 57 64 b57_064 (by decide +kernel)

def b57_072 : List (ℕ × List Piece) := [
  (98,[segment 2498620 5 2 0x23b30000001420013101e20bf04c40787cf013101e1dba04c407872e40000005080, segment 70320128 1 3 0x95240000002430000000148000000005080]),
  (99,[segment 2942373 6 2 0x90c40000004f80059cb4a83041672d2a03d059cb4a78e81672d29cb8059cb4a6edc0000004f80, segment 3643541 2 3 0x264a000000092b8000000510006f312a7af40000004f80, segment 70320128 1 3 0x992800000024ae000000146000000004f80]),
  (98,[segment 3763333 7 2 0x24af00000013a001cb642a0c1072d90a80f81cb6429ebb072d90a74e41cb6429c38072d90a6edc0000004e80, segment 70320128 1 3 0x9b2c000000252c000000142000000004e80]),
  (100,[segment 4167759 6 2 0x94b80000004e0007f309e85001fcc279fbc07f309e76e41fcc279c3707f309e6cd80000004e00, segment 5030291 2 4 0x9f3c000000274c000000096a80000004f80099832678f00000004e00, segment 70320128 1 3 0x9f3000000025aa000000140000000004e00]),
  (99,[segment 4910430 8 2 0x96b00000004d00095dabc83042576af203f095dabc7cf02576af1db9095dabc70dc2576af1b36095dabc6ad40000004d00, segment 5716066 2 3 0x284c000000096a00000004e800ae70c476ec0000004d00, segment 70320128 1 3 0xa13000000025a800000013c000000004d00]),
  (99,[segment 5688483 9 3 0x98a80000004c99000000130002b6651a0c10ad994681002b66519fbe0ad99467aec2b66519d390ad994670dc2b66519b360ad99466ad40000004c00, segment 6396875 2 4 0xa54800000028cd000000098980000004d800c3379676ec0000004c00, segment 70320128 1 4 0x29d30000000a3340000002626000000138000000004c00]),
  (97,[segment 6508900 10 3 0x26a800000012e5c0000004b000c6a2c8810031a8b21fbf0c6a2c87cf831a8b21ebc0c6a2c876e831a8b21cb80c6a2c86edc31a8b21b360c6a2c86ad40000004b00, segment 70320128 1 4 0x29d30000000a53800000026a4000000132000000004b00]),
  (96,[segment 6878929 9 3 0x9a9c0000004a9500000012800347b68a0c10d1eda280fc347b689f3d0d1eda278e8347b689cb80d1eda26ed8347b689ab50d1eda268d00000004a00, segment 70320128 1 4 0x2a540000000a73c000000272200000012e000000004a00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb57_072 : Block grid 57 7 72 80 786 :=
  intervalBlock 57 72 b57_072 (by decide +kernel)

def b57_080 : List (ℕ × List Piece) := [
  (93,[segment 7693669 10 4 0x9c9400000049930000001244800000048800eacaca81003ab2b29fbf0eacaca7cf43ab2b29e3b0eacaca74e43ab2b29c370eacaca6cd83ab2b29ab50eacaca68d00000004880, segment 70320128 1 4 0x2ad50000000a93c0000002720000000128000000004880]),
  (91,[segment 8394066 11 3 0x9e8c000000481000000011e00400aa91fbf1002aa47cf8400aa91ebd1002aa478ec400aa91d391002aa470dc400aa91b361002aa46ad4400aa91a341002aa466cc0000004780, segment 70320128 1 4 0x2b560000000ab40000000279e000000122000000004780]),
  (88,[segment 8925520 11 3 0x9e84000000468d000000118004418a81fbf11062a07cf84418a81ebc11062a076e84418a81cb811062a06ed84418a81ab511062a068d04418a819b311062a064c80000004600, segment 70320128 1 4 0x2bd70000000ad40000000279c00000011c000000004600]),
  (85,[segment 9437006 11 2 0x281f0000001120047ffa71fbf11ffe9c7cf447ffa71e3b11ffe9c74e447ffa71c3711ffe9c6cd447ffa71a3411ffe9c66cc47ffa7193211ffe9c62c40000004480, segment 10283271 2 4 0xb1600000002bd10000000a0680000004500139d20e70e00000004480, segment 70320128 1 4 0x2cd80000000af440000002819000000114000000004480]),
  (76,[segment 10151229 12 3 0x281d000000108100000004180135ca7a7efc4d729e9f3e135ca7a7af44d729e9e3b135ca7a74e44d729e9c37135ca7a6cd44d729e9a34135ca7a66cc4d729e9932135ca7a62c40000004180, segment 70320128 1 4 0x2cd90000000b1480000002897000000108000000004180]),
  (70,[segment 10572009 11 1 0xa27050a8749fbf142a1d27cf850a8749ebc142a1d276e850a8749cb8142a1d26ed850a8749ab4142a1d266cc50a8749932142a1d262c450a8749830, segment 70320128 0 3 0x2d590000000b1480000002895]),
  (73,[segment 10926787 11 1 0xa268535d619fbf14d75867cf4535d619e3b14d758674e4535d619c3714d75866cd4535d619a3314d758664c8535d6198b114d758660c0535d6197af, segment 70320128 0 3 0x2d5a0000000b3480000002892]),
  (77,[segment 11257644 12 1 0x29191578e58810055e3961fbf1578e587cf455e3961e3b1578e5874e055e3961bb61578e586ad055e39619b21578e5862c455e39618301578e585ebc55e396172e, segment 12446852 1 3 0xb7680000002cd30000000a4405ef6421bb7, segment 70320128 0 3 0x2e5b0000000b54c000000290f])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb57_080 : Block grid 57 7 80 88 653 :=
  intervalBlock 57 80 b57_080 (by decide +kernel)

def b57_088 : List (ℕ × List Piece) := [
  (79,[segment 11790328 13 1 0xa45c59f3fc2040167cff07efc59f3fc1f3e167cff07af059f3fc1dba167cff072e059f3fc1bb6167cff06ad059f3fc19b2167cff062c459f3fc1830167cff05ebc59f3fc172e, segment 70320128 0 4 0xb9700000002ddb0000000b54c000000290e]),
  (82,[segment 12118841 12 1 0x2996171d67281005c759c9fbe171d6727af05c759c9dba171d67272dc5c759c9b35171d67268cc5c759c9931171d67260c05c759c97af171d6725cb85c759c96ad, segment 13406336 1 3 0xb96c0000002d540000000a6306648401bb7, segment 70320128 0 3 0x2edc0000000b750000000298b]),
  (84,[segment 12643048 13 1 0xa6506075742040181d5d07efc6075741f3d181d5d078ec6075741d39181d5d070dc6075741b35181d5d068cc6075741931181d5d060c060757417af181d5d05cb860757416ad, segment 70320128 0 4 0xbb740000002e5c0000000b750000000298a]),
  (87,[segment 12763134 12 1 0x29931857ffc8304615fff20401857ffc7ef8615fff1ebc1857ffc76e4615fff1c361857ffc6acc615fff19311857ffc60bc615fff172e1857ffc5ab4615fff162c, segment 14318987 1 3 0xbb700000002dd40000000a6206d3ec59bb7, segment 70320128 0 3 0x2f5d0000000b9500000002987]),
  (89,[segment 13161737 11 1 0xa848646a84a040191aa127ef8646a849ebb191aa1274e0646a849bb5191aa1268c8646a8498b0191aa125eb8646a8496ad191aa1258b0646a8495ab, segment 14762715 1 3 0xbb740000002e550000000a81870a16d9b36, segment 70320128 0 3 0x2f5d0000000b9540000002a05]),
  (92,[segment 13542872 12 1 0x2a1019d4bb083046752ec204019d4bb07ef86752ec1ebb19d4bb074e06752ec1bb519d4bb068c86752ec18b019d4bb05eb86752ec16ad19d4bb058b06752ec15ab, segment 15195331 1 4 0x2f5e0000000bb740000002e550000000a81073ee619b36, segment 70320128 0 3 0x2fdf0000000bb540000002a03]),
  (93,[segment 13915994 12 1 0x2a0f1a8aeb483046a2bad20401a8aeb47ef86a2bad1ebb1a8aeb474e06a2bad1bb51a8aeb468c86a2bad18b01a8aeb45eb86a2bad16ad1a8aeb458b06a2bad15ab, segment 15616927 1 3 0xbd740000002e550000000a80c7725cf9b36, segment 70320128 0 3 0x2fde0000000bb540000002a02]),
  (95,[segment 14278241 12 1 0x2a0e1b3bcc283046cef30a03f1b3bcc27cf46cef309e3a1b3bcc272dc6cef309b341b3bcc266c46cef30982f1b3bcc25cb46cef30962c1b3bcc256ac6cef30952a, segment 16027565 1 3 0xbd740000002e550000000a8047a47d69b36, segment 70320128 0 3 0x2fde0000000bb540000002a00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb57_088 : Block grid 57 7 88 96 701 :=
  intervalBlock 57 88 b57_088 (by decide +kernel)

def b57_096 : List (ℕ × List Piece) := [
  (97,[segment 14499274 12 1 0x2a0d1ba7b9483046e9ee5203f1ba7b947cf06e9ee51db91ba7b9470d86e9ee51ab31ba7b9464c06e9ee517ae1ba7b945ab06e9ee515ab1ba7b9454a86e9ee514a9, segment 16426078 1 4 0x2fdf0000000bd780000002ed60000000aa007d522f1b36, segment 70320128 0 4 0xc1800000002fdf0000000bd580000002a80]),
  (98,[segment 14967590 12 1 0x2a8c1c8c64c8304723193203f1c8c64c7cf47231931e3a1c8c64c72dc7231931b341c8c64c66c4723193182f1c8c64c5cb4723193162c1c8c64c56ac723193152a, segment 16815123 2 3 0x2fde0000000bb580000002a8020128266cd80000004000, segment 70320128 1 3 0xc17c0000002f560000000aa000000004080]),
  (100,[segment 15293807 12 1 0x2a8b1d2bade830474aeb7a03f1d2bade7cf074aeb79db91d2bade70d874aeb79ab31d2bade64c074aeb797ae1d2bade5ab074aeb795ab1d2bade54a874aeb794a9, segment 17191431 3 3 0xbf780000002ed60000000aa008329039b3620ca40e6ad40000004080, segment 70320128 1 3 0xc17c0000002f560000000aa000000004100]),
  (101,[segment 15607671 12 1 0x2a8a1dc4eee83047713bba03f1dc4eee7cf07713bb9db91dc4eee70d87713bb9ab31dc4eee64c07713bb97ae1dc4eee5ab07713bb95ab1dc4eee54a87713bb94a9, segment 17563248 2 3 0x2fde0000000bb580000002a80217fce06ad40000004180, segment 70320128 1 3 0xc17c0000002f560000000aa000000004200]),
  (102,[segment 15908725 12 1 0x2a891e57eea8304795fbaa03f1e57eea7cf0795fba9db91e57eea70d8795fba9ab31e57eea64c0795fba97ae1e57eea5ab0795fba95ab1e57eea54a8795fba94a9, segment 17920157 2 3 0x2fdf0000000bd580000002a80222e13a6ad40000004200, segment 70320128 1 3 0xc17c0000002f560000000aa000000004280]),
  (105,[segment 15932487 12 1 0x2a881e6388e8304798e23a03f1e6388e7cf0798e239db81e6388e6ed0798e2399b11e6388e60b8798e2396ac1e6388e56a8798e2394a91e6388e50a0798e2393a7, segment 18253670 4 3 0x2fde0000000bb580000002a8022d0ecc6cd88b43b31ab522d0ecc68d00000004280, segment 70320128 1 3 0xc17c0000002f560000000aa000000004380]),
  (106,[segment 16290657 13 1 0xaa1c7c49b0a0c11f126c280fc7c49b09f3c1f126c276e47c49b09c351f126c268c87c49b098af1f126c25cb47c49b0962b1f126c254a87c49b094a91f126c250a07c49b093a7, segment 18585218 4 3 0x2fdf0000000bd580000002a802372d046cd88dcb411ab52372d0468d00000004300, segment 70320128 1 3 0xc17c0000002f560000000aa000000004400]),
  (107,[segment 16631318 13 1 0xaa187ee30b20c11fb8c2c80fc7ee30b1f3c1fb8c2c76e47ee30b1c351fb8c2c68c87ee30b18af1fb8c2c5cb47ee30b162b1fb8c2c54a87ee30b14a91fb8c2c50a07ee30b13a7, segment 18917745 3 3 0xbf7c0000002f560000000aa009054b89ab524152e268d00000004400, segment 70320128 1 3 0xc3840000002fd70000000ac000000004480])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb57_096 : Block grid 57 7 96 104 816 :=
  intervalBlock 57 96 b57_096 (by decide +kernel)

def b57_104 : List (ℕ × List Piece) := [
  (108,[segment 16954460 14 1 0x2a8520568b88304815a2e204020568b87ef8815a2e1ebb20568b874e0815a2e1bb520568b868c8815a2e18af20568b85cb4815a2e162b20568b854a8815a2e14a920568b850a0815a2e13a7, segment 19231530 3 3 0xbf7c0000002f560000000aa0092b9951ab524ae65468d00000004480, segment 70320128 1 3 0xc3840000002fd70000000ac000000004500]),
  (110,[segment 16814869 13 1 0xaa1480498aa142201262a830480498aa03f201262a7cec80498a9d37201262a6ccc80498a9930201262a5eb480498a962b201262a54a480498a9428201262a4e9c80498a9326, segment 19509671 4 3 0x2fdf0000000bd580000002a80253634e6cd894d8d39ab5253634e68d00000004500, segment 70320128 1 3 0xc3840000002fd70000000ac000000004600]),
  (110,[segment 17222242 13 1 0xaa1083653120c120d94c480fc8365311f3c20d94c476e08365311bb420d94c466c4836531182e20d94c45ab083653115aa20d94c452a4836531142820d94c44e9c8365311326, segment 19823212 3 3 0xbf7c0000002f560000000aa00973d361ab525cf4d868d00000004580, segment 70320128 1 2 0x2fd70000000ac000000004680]),
  (111,[segment 17490288 13 1 0xaa0c8570b820c1215c2e080fc8570b81f3c215c2e076e08570b81bb4215c2e066c48570b8182e215c2e05ab08570b815aa215c2e052a48570b81428215c2e04e9c8570b81326, segment 20099032 3 3 0xbf780000002ed60000000aa009957ec1ab52655fb068d00000004600, segment 70320128 1 3 0xc17c0000002f560000000aa000000004700]),
  (112,[segment 17401057 12 1 0x2a8321309c2850884c270a0c021309c27ef084c2709db821309c26ed084c27099b021309c25eb484c270962b21309c254a4000000542800000014e9c0000005326, segment 20362651 3 3 0xbf780000002ed60000000aa009b5acd9ab526d6b3668d00000004680, segment 70320128 1 3 0xc17c0000002f560000000aa000000004780]),
  (113,[segment 17646560 14 1 0x2a0221a87c0830486a1f0203f21a87c07cf086a1f01db821a87c06ed086a1f019b021a87c05eb486a1f0162b21a87c054a4000000542800000014e9c000000532600000014a940000005224, segment 20614428 3 4 0x2fdf0000000bd780000002ed60000000aa009d468e1ab52751a3868d00000004700, segment 70320128 1 3 0xc17c0000002f560000000aa000000004800]),
  (114,[segment 17966593 15 1 0xa808891300a0c12244c0280fc8913009f3b2244c0274dc8913009b332244c0264c089130097ad2244c0258ac8913009529000000150a000000053a700000014c9800000052a50000001489000000051a3, segment 20845094 4 3 0x2f5e0000000bb580000002a8027c244c6ad49f09131a3427c244c66cc0000004780, segment 70320128 1 3 0xc17c0000002f560000000aa000000004880]),
  (116,[segment 18219211 16 1 0x2a0122c019683048b0065a04022c01967ef48b00659e3922c019670d48b00659a3122c019660b800000056ac000000156a800000054a800000014e9c000000532600000014a9400000052240000001468c0000005122, segment 21037997 5 3 0xbd780000002ed60000000aa00a081d69b36282075a6ad4a081d69a34282075a66cc0000004800, segment 70320128 1 4 0x30600000000bf7c0000002f560000000aa000000004900])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb57_104 : Block grid 57 7 104 112 894 :=
  intervalBlock 57 104 b57_104 (by decide +kernel)

def b57_112 : List (ℕ × List Piece) := [
  (116,[segment 18431994 15 1 0xa8048c9ffd20c12327ff481008c9ffd1fbe2327ff47aec8c9ffd1d372327ff46ccc8c9ffd19302327ff45eb4000000562b000000154a4000000542700000014c9400000052240000001468c0000005122, segment 21295539 4 3 0x2f5e0000000bb580000002a80289e3666ad4a278d99a34289e36666cc0000004880, segment 70320128 1 2 0x2f560000000aa000000004a00]),
  (116,[segment 18868652 16 1 0x2a0123fd35881008ff4d61fbe23fd3587aec8ff4d61d3823fd3586ed48ff4d61a3223fd35862bc000000572d000000158ac00000055290000001509c00000053250000001489000000051a30000001448800000050a1, segment 21419705 3 3 0xbd740000002e550000000a800a36b5c9a3428dad7266cc0000004900, segment 70320128 1 3 0xbf780000002ed60000000aa000000004a00]),
  (116,[segment 19715751 18 1 0x2980259ad4e7cf8966b539ebd259ad4e78f0966b539dba259ad4e72e0966b539bb6259ad4e6ad0966b5399b2000000162c000000057ae00000015ab000000055aa000000152a000000053a600000014a9400000052240000001468c0000004180, segment 70320128 1 4 0x2f5e0000000bb740000002e550000000a8000000004a00]),
  (117,[segment 20621072 22 1 0x29802754e2076ec9d53881d3a2754e2072e49d53881c382754e206edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc000000572d000000158ac0000005529000000150a000000053a700000014c9800000052a5000000148900000004400, segment 70320128 1 4 0x2f5e0000000bb740000002e550000000a8000000004a80]),
  (119,[segment 20740302 19 1 0xa4009e3c671d3a278f19c72e49e3c671c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005931000000160bc000000572d000000158ac00000055290000001509c000000532600000014a9400000052240000001468c0000004580, segment 22395170 3 3 0xbb740000002e550000000a800000000572e00000015ab40000004b00, segment 70320128 1 3 0xbd740000002e550000000a8000000004c00]),
  (119,[segment 21248771 16 1 0x2900288760670e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c4000000582f00000015cb4000000562b000000154a4000000542700000014c9800000052a5000000148900000004700, segment 22824643 2 3 0x2edd0000000b950000000298000000015cb80000004b80, segment 70320128 1 2 0x2e540000000a6000000004c80]),
  (120,[segment 21492139 15 1 0xa2000000005bb700000016cd80000005ab5000000168d000000059b2000000162c000000057ae00000015ab000000055aa000000152a000000053a600000014a9400000052240000001468c0000004800, segment 23228386 3 3 0xb9700000002dd40000000a600000000572e00000015ab40000004c00, segment 70320128 1 2 0x2e540000000a6000000004d00]),
  (121,[segment 21999691 14 1 0x288000000016edc0000005b3600000016ad40000005a34000000166c800000058b000000015eb800000056ac000000156a800000054a800000014e9800000052a5000000148900000004900, segment 23621393 3 3 0xb9700000002dd40000000a600000000572e00000015ab40000004c80, segment 70320128 1 3 0xbb740000002dd40000000a6000000004d80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb57_112 : Block grid 57 7 112 120 944 :=
  intervalBlock 57 112 b57_112 (by decide +kernel)

def b57_120 : List (ℕ × List Piece) := [
  (121,[segment 22499212 14 1 0x280000000016cd80000005ab5000000168d000000059b3000000164c4000000582f00000015cb4000000562b000000154a4000000542700000014c9800000052a5000000148900000004a00, segment 23999306 3 3 0xb76c0000002d530000000a400000000572e00000015ab40000004d00, segment 70320128 1 2 0x2dd30000000a4000000004e00]),
  (122,[segment 22968134 13 1 0xa0000000005b3600000016ad40000005a34000000166cc0000005931000000160bc000000572d000000158ac00000055290000001509c000000532600000014a940000004b00, segment 24362238 3 3 0xb76c0000002d530000000a400000000572e00000015ab40000004d80, segment 70320128 1 3 0xb9700000002d530000000a4000000004e80]),
  (122,[segment 23450908 13 1 0x9e000000005ab5000000168d000000059b3000000164c800000058b000000015eb800000056ac000000156a800000054a800000014e9c000000532600000014a940000004c00, segment 24709554 3 3 0xb5680000002cd20000000a200000000572e00000015ab40000004e00, segment 70320128 1 2 0x2d530000000a4000000004f00]),
  (122,[segment 23855875 12 1 0x278000000016ad40000005a34000000166cc0000005932000000162c000000057ae00000015ab000000055aa000000152a000000053a700000014c980000004c80, segment 25048936 2 3 0x2d5a0000000b348000000288000000015ab40000004e80, segment 70320128 1 2 0x2cd20000000a2000000004f80]),
  (122,[segment 24348597 12 1 0x2700000000168d000000059b3000000164c800000058b1000000160bc000000572d000000158ac0000005529000000150a000000053a700000014c980000004d80, segment 25371921 2 3 0x2cd90000000b144000000280000000015ab40000004f00, segment 70320128 1 2 0x2cd20000000a2000000004f80]),
  (122,[segment 24639848 12 1 0x2680000000168d000000059b3000000164c800000058b1000000160bc000000572d000000158ac0000005529000000150a000000053a700000014c980000004e00, segment 70320128 1 3 0xb3640000002c510000000a0000000004f80]),
  (122,[segment 25193031 12 1 0x2680000000166cc0000005932000000162c4000000583000000015ebc000000572d000000158ac000000552a000000152a4000000542800000014e9c0000004f00, segment 70320128 1 3 0xb1600000002bd000000009e000000005000]),
  (123,[segment 25184347 10 1 0x2600000000166cc0000005932000000162c000000057ae00000015ab000000055aa000000152a000000053a700000014c980000004f80, segment 26270034 2 2 0xaf40000000278000000015ab40000005080, segment 70320128 1 2 0x2bd000000009e000000005100])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb57_120 : Block grid 57 7 120 128 976 :=
  intervalBlock 57 120 b57_120 (by decide +kernel)

def b57_128 : List (ℕ × List Piece) := [
  (122,[segment 25515072 11 1 0x960000000059b3000000164c800000058b1000000160c000000057af00000015cb4000000562b000000154a4000000542800000014e9c0000005000, segment 26445744 2 2 0xad3c000000270000000015ab40000005080, segment 70320128 1 2 0x2b4f00000009c000000005100]),
  (122,[segment 25753418 11 1 0x96000000005932000000162c4000000583000000015ebc000000572e00000015ab000000055aa000000152a4000000542800000014e9c0000005080, segment 70320128 1 3 0xad580000002acf00000009c000000005100]),
  (121,[segment 25846685 10 1 0x2500000000162c4000000583000000015ebc000000572e00000015ab000000055aa000000152a4000000542800000014e9c0000005100, segment 70320128 1 3 0x1ab540000002a4e00000009a000000005100]),
  (120,[segment 26095244 11 1 0x920000000058b1000000160c000000057af00000015cb800000056ad000000158b000000055ab000000154a800000054a9000000150a00000005180, segment 70320128 1 2 0x29cd000000098000000005180]),
  (120,[segment 26073867 11 1 0x900000000058b1000000160c000000057af00000015cb800000056ad000000158b000000055ab000000154a800000054a9000000150a00000005200, segment 70320128 1 2 0x294d000000098000000005200]),
  (120,[segment 26311241 10 2 0x191200000002380000000160c000000057af00000015cb800000056ad000000158b000000055ab000000154a800000054a9000000150a00000005280, segment 70320128 1 2 0x68cc000000096000000005280]),
  (119,[segment 26264980 10 2 0x18f1c0000002300000000160c000000057af00000015cb800000056ad000000158b000000055ab000000154a800000054a9000000150a00000005280, segment 70320128 1 2 0x684b000000094000000005280]),
  (119,[segment 26191318 10 2 0x18d180000002280000000160c000000057af00000015cb800000056ad000000158b000000055ab000000154a800000054a9000000150a00000005300, segment 70320128 1 2 0x67ca000000092000000005300])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb57_128 : Block grid 57 7 128 136 963 :=
  intervalBlock 57 128 b57_128 (by decide +kernel)

def b57_136 : List (ℕ × List Piece) := [
  (119,[segment 26087080 9 2 0x62c500000008800000000583000000015ebc000000572e00000015ab4000000562c000000156a800000054a9000000150a00000005380, segment 70320128 1 2 0x2749000000090000000005380]),
  (118,[segment 25948023 8 2 0x189100000002180000000160c000000057af00000015cb800000056ad000000158ac0000005529000000150a00000005380, segment 70320128 1 2 0x26c800000008e000000005380]),
  (118,[segment 25297806 6 2 0x1870c0000002100000000162c4000000583000000015eb800000056ac000000156a40000005400, segment 70320128 1 2 0x264700000008c000000005400]),
  (116,[segment 25548096 7 2 0x614200000008200000000583000000015ebc000000572e00000015ab4000000562b000000154a40000005400, segment 70320128 1 2 0x654600000008a000000005400]),
  (115,[segment 25274907 6 2 0x183040000002000000000160c000000057af00000015cb4000000562b000000154a40000005400, segment 70320128 1 2 0x64c5000000088000000005400]),
  (115,[segment 24276211 6 2 0x181000000001f80000000162c4000000583000000015ebc000000572d000000158a80000005480, segment 70320128 1 2 0x2444000000086000000005480]),
  (114,[segment 23784254 6 2 0x17efc0000001f00000000162c4000000583000000015ebc000000572d000000158a80000005480, segment 70320128 1 3 0x18f1c0000006343000000084000000005480]),
  (112,[segment 24034326 5 2 0x5f3e00000007a00000000583000000015ebc000000572d000000158a80000005480, segment 70320128 1 2 0x62c2000000082000000005480])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb57_136 : Block grid 57 7 136 144 927 :=
  intervalBlock 57 136 b57_136 (by decide +kernel)

def b57_144 : List (ℕ × List Piece) := [
  (111,[segment 23431203 5 2 0x5ebd00000007800000000583000000015ebc000000572d000000158a80000005480, segment 70320128 1 3 0x1891000000061c000000007e000000005480]),
  (109,[segment 23644922 5 2 0x5e3b0000000740000000057af00000015cb800000056ad000000158a80000005480, segment 70320128 1 2 0x613f00000007c000000005480]),
  (108,[segment 22891525 4 3 0x5dbb000000174e80000001c8000000015ebc000000572d000000158a80000005480, segment 70320128 1 3 0x18304000000603e00000007a000000005480]),
  (106,[segment 21962173 4 2 0x172e40000001c0000000015ebc000000572d000000158a80000005480, segment 70320128 1 2 0x5fbc000000076000000005480]),
  (104,[segment 22088752 4 2 0x170dc0000001b0000000015cb800000056ac000000156a40000005400, segment 70320128 1 3 0x17cf80000005ebb000000174000000005400]),
  (102,[segment 22177088 4 2 0x16ed80000001a8000000015ab4000000562c000000156a40000005400, segment 70320128 1 2 0x5e3a000000172000000005400]),
  (101,[segment 20885622 4 3 0x5b3600000016ad40000001a0000000015ab4000000562c000000156a40000005400, segment 70320128 1 3 0x176ec0000005d3800000016e000000005400]),
  (98,[segment 20839620 4 2 0x168cc0000001900000000158b000000055ab000000154a00000005380, segment 70320128 1 2 0x5cb700000016c000000005380])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb57_144 : Block grid 57 7 144 152 839 :=
  intervalBlock 57 144 b57_144 (by decide +kernel)

def b57_152 : List (ℕ × List Piece) := [
  (96,[segment 20731771 4 3 0x59b3000000164c80000001880000000156ac000000552a000000152a00000005380, segment 70320128 1 2 0x5bb600000016a000000005380]),
  (94,[segment 18737483 4 2 0x162c00000001780000000156ac000000552a0000001529c0000005300, segment 24401212 2 2 0x16ad0000000598000000014e9c0000005300, segment 70320128 1 2 0x5bb700000016a000000005300]),
  (91,[segment 20252301 4 3 0x583000000015ebc0000001700000000152a4000000542800000014e980000005280, segment 70320128 1 2 0x5a33000000164000000005280]),
  (88,[segment 19827119 4 2 0x15cb40000001600000000150a000000053a700000014c940000005200, segment 70320128 1 2 0x5931000000160000000005200]),
  (85,[segment 21234536 3 3 0x15ab4000000562c00000005600000000532600000014a900000005180, segment 70320128 1 2 0x583000000015e000000005180]),
  (82,[segment 20626551 3 2 0x55aa0000000520000000052a50000001488c0000005100, segment 70320128 1 2 0x572e00000015a000000005100]),
  (79,[segment 19727133 3 2 0x54a800000004e000000005224000000146880000005080, segment 70320128 1 2 0x562c000000156000000005080]),
  (76,[segment 18362957 3 2 0x53a700000004c0000000051a3000000144840000005000, segment 70320128 1 2 0x552a000000152000000005000])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb57_152 : Block grid 57 7 152 160 691 :=
  intervalBlock 57 152 b57_152 (by decide +kernel)

def b57_160 : List (ℕ × List Piece) := [
  (72,[segment 19455809 3 2 0x52a50000000480000000050a1000000140800000004f80, segment 70320128 1 1 0x14e000000004f80]),
  (68,[segment 20356809 3 2 0x51a3000000044000000004f9f00000013c780000004e80, segment 70320128 1 1 0x14a000000004e80]),
  (64,[segment 20997694 2 2 0x14284000000100000000013a740000004e00, segment 70320128 1 1 0x146000000004e00]),
  (60,[segment 21254252 2 3 0x4f9f00000013c780000000e800000001366c0000004d00, segment 70320128 1 1 0x140000000004d00]),
  (55,[segment 20886437 2 2 0x138700000000d80000000132640000004c00, segment 70320128 1 1 0x13a000000004c00]),
  (50,[segment 19242851 2 2 0x132640000000c0000000012e5c0000004b00, segment 70320128 1 1 0x134000000004b00]),
  (43,[segment 70320128 1 1 0x2c000000004980]),
  (37,[segment 70320128 1 2 0x4993000000024000000004800])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb57_160 : Block grid 57 7 160 168 449 :=
  intervalBlock 57 160 b57_160 (by decide +kernel)

def b57_168 : List (ℕ × List Piece) := [
  (28,[segment 70320128 1 1 0x1c000000004600]),
  (17,[segment 70320128 1 1 0x10000000004380]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb57_168 : Block grid 57 7 168 176 45 :=
  intervalBlock 57 168 b57_168 (by decide +kernel)

def b57_176 : List (ℕ × List Piece) := [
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
theorem cb57_176 : Block grid 57 7 176 184 0 :=
  intervalBlock 57 176 b57_176 (by decide +kernel)

def b57_184 : List (ℕ × List Piece) := [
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
theorem cb57_184 : Block grid 57 7 184 192 0 :=
  intervalBlock 57 184 b57_184 (by decide +kernel)

def b57_192 : List (ℕ × List Piece) := [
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
theorem cb57_192 : Block grid 57 7 192 200 0 :=
  intervalBlock 57 192 b57_192 (by decide +kernel)

def b57_200 : List (ℕ × List Piece) := [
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
theorem cb57_200 : Block grid 57 7 200 208 0 :=
  intervalBlock 57 200 b57_200 (by decide +kernel)

def b57_208 : List (ℕ × List Piece) := [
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
theorem cb57_208 : Block grid 57 7 208 216 0 :=
  intervalBlock 57 208 b57_208 (by decide +kernel)

def b57_216 : List (ℕ × List Piece) := [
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
theorem cb57_216 : Block grid 57 7 216 224 0 :=
  intervalBlock 57 216 b57_216 (by decide +kernel)

def b57_224 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (3,[segment 52535 1 1 0x264800669b8993, segment 70320128 0 1 0xa11]),
  (12,[segment 469742 2 1 0xb0e00e55dc26480395770891, segment 70320128 0 1 0xb8c]),
  (17,[segment 898173 3 1 0x303006da3e8a1401b68fa264806da3e8891, segment 70320128 0 1 0xc89]),
  (21,[segment 1319807 4 1 0xc8a02846fe28500a11bf899202846fe22440a11bf8810, segment 70320128 0 2 0x36680000000c87])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb57_224 : Block grid 57 7 224 232 53 :=
  intervalBlock 57 224 b57_224 (by decide +kernel)

def b57_232 : List (ℕ × List Piece) := [
  (24,[segment 1676717 4 1 0xc880332b5a284c0ccad689110332b5a20400ccad6878f, segment 70320128 0 2 0x386c0000000d05]),
  (26,[segment 1976539 4 1 0xc8703c51b628480f146d889003c51b61e3c0f146d870e, segment 70320128 0 2 0x386c0000000d03]),
  (28,[segment 2382146 5 1 0x3418122ca10a14048b2842648122ca10890048b2841e3c122ca1070e, segment 70320128 0 2 0x38480000000881]),
  (29,[segment 2743213 6 1 0xd05053b75a285014edd68993053b75a2444000000481000000011e3c000000470e, segment 70320128 0 2 0x386c0000000d00]),
  (30,[segment 3177168 7 1 0x3410183d680993060f5a02448000000489100000012040000000478f00000011c38000000468d, segment 70320128 1 2 0xe1b000000034000000004000]),
  (31,[segment 3552753 7 1 0x340c1b1af8891200000012244000000481000000011e3c000000470e00000011a34000000460c, segment 70320128 1 2 0xe1b000000034000000004080]),
  (31,[segment 3879331 7 1 0x3208000000489100000012040000000478f00000011c38000000468d00000011830000000458b, segment 70320128 1 2 0xe1b000000034000000004100]),
  (32,[segment 4368877 7 1 0x3204000000489100000012040000000478f00000011c38000000468d00000011830000000458b, segment 70320128 1 2 0xe1b000000034000000004180])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb57_232 : Block grid 57 7 232 240 231 :=
  intervalBlock 57 232 b57_232 (by decide +kernel)

def b57_240 : List (ℕ × List Piece) := [
  (33,[segment 4642190 8 1 0xc8100000012244000000481000000011e3c000000470e00000011a34000000460c0000001162c000000450a, segment 5167746 2 2 0x36680000000c8000000011c380000004180, segment 70320128 1 2 0xd9a000000032000000004200]),
  (32,[segment 4956971 8 1 0xc0100000012244000000481000000011e3c000000470e00000011a34000000460c0000001162c000000450a, segment 70320128 1 2 0xd9a000000032000000004200]),
  (32,[segment 5811442 6 1 0xb8000000011e3c000000470e00000011a34000000460c0000001162c0000004100, segment 70320128 1 2 0xd19000000030000000004200]),
  (31,[segment 6348763 3 1 0x2c00000000468d000000118300000004280, segment 70320128 1 2 0xc9800000002e000000004280]),
  (32,[segment 6675514 3 1 0x2a00000000468d000000118300000004380, segment 70320128 1 2 0xc1700000002c000000004380]),
  (32,[segment 6930239 3 1 0x2800000000460c0000001162c0000004400, segment 70320128 1 2 0xb9600000002a000000004400]),
  (32,[segment 7217800 3 1 0x2600000000460c0000001162c0000004480, segment 70320128 1 2 0xb15000000028000000004480]),
  (31,[segment 7439307 2 1 0x9000000001162c0000004500, segment 70320128 1 1 0x26000000004500])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb57_240 : Block grid 57 7 240 248 255 :=
  intervalBlock 57 240 b57_240 (by decide +kernel)

def b57_248 : List (ℕ × List Piece) := [
  (30,[segment 7554296 2 2 0x1224400000008000000001162c0000004500, segment 70320128 1 2 0x4992000000122000000004500]),
  (28,[segment 70320128 1 3 0x12040000000478f00000001c000000004500]),
  (26,[segment 7433720 2 2 0x11c380000000680000000114280000004480, segment 70320128 1 1 0x11e000000004480]),
  (24,[segment 70320128 1 3 0x11a34000000460c000000016000000004480]),
  (21,[segment 70320128 1 3 0x1162c0000004509000000110000000004400]),
  (17,[segment 70320128 1 2 0x440800000010e000000004380]),
  (11,[segment 70320128 1 2 0x4285000000108000000004200]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb57_248 : Block grid 57 7 248 256 157 :=
  intervalBlock 57 248 b57_248 (by decide +kernel)

def b57_256 : List (ℕ × List Piece) := [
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
theorem cb57_256 : Block grid 57 7 256 264 0 :=
  intervalBlock 57 256 b57_256 (by decide +kernel)

def b57_264 : List (ℕ × List Piece) := [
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
theorem cb57_264 : Block grid 57 7 264 272 0 :=
  intervalBlock 57 264 b57_264 (by decide +kernel)

def b57_272 : List (ℕ × List Piece) := [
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
theorem cb57_272 : Block grid 57 7 272 280 0 :=
  intervalBlock 57 272 b57_272 (by decide +kernel)

def b57_280 : List (ℕ × List Piece) := [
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
theorem cb57_280 : Block grid 57 7 280 288 0 :=
  intervalBlock 57 280 b57_280 (by decide +kernel)

def b57_288 : List (ℕ × List Piece) := [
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
theorem cb57_288 : Block grid 57 7 288 296 0 :=
  intervalBlock 57 288 b57_288 (by decide +kernel)

def b57_296 : List (ℕ × List Piece) := [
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
theorem cb57_296 : Block grid 57 7 296 304 0 :=
  intervalBlock 57 296 b57_296 (by decide +kernel)

def b57_304 : List (ℕ × List Piece) := [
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
theorem cb57_304 : Block grid 57 7 304 312 0 :=
  intervalBlock 57 304 b57_304 (by decide +kernel)

def b57_312 : List (ℕ × List Piece) := [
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
theorem cb57_312 : Block grid 57 7 312 320 0 :=
  intervalBlock 57 312 b57_312 (by decide +kernel)

def b57_320 : List (ℕ × List Piece) := [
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
theorem cb57_320 : Block grid 57 7 320 328 0 :=
  intervalBlock 57 320 b57_320 (by decide +kernel)

def b57_328 : List (ℕ × List Piece) := [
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
theorem cb57_328 : Block grid 57 7 328 336 0 :=
  intervalBlock 57 328 b57_328 (by decide +kernel)

def b57_336 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (12,[segment 70320128 1 1 0x10a000000004280]),
  (21,[segment 70320128 1 2 0x458b000000112000000004480])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb57_336 : Block grid 57 7 336 344 33 :=
  intervalBlock 57 336 b57_336 (by decide +kernel)

def b57_344 : List (ℕ × List Piece) := [
  (28,[segment 70320128 1 2 0x470d000000118000000004600]),
  (33,[segment 70320128 1 2 0x489000000001e000000004700]),
  (37,[segment 14167931 2 2 0x126480000000880000000120400000004780, segment 70320128 1 1 0x128000000004780]),
  (40,[segment 15202408 2 2 0x12a500000000980000000122440000004800, segment 70320128 1 1 0x12e000000004800]),
  (44,[segment 14497071 3 2 0x4b9600000002a000000004993000000124480000004880, segment 70320128 1 2 0x4d1a000000130000000004880]),
  (47,[segment 14878447 3 2 0x4c9800000002e000000004a140000001264c0000004900, segment 70320128 1 2 0x4e1c000000134000000004900]),
  (50,[segment 14996833 3 3 0x1366c0000004d1a000000032000000004a95000000128500000004980, segment 70320128 1 2 0x4f1e000000138000000004980]),
  (52,[segment 14949731 4 2 0x138700000000d8000000012c580000004a95000000128500000004980, segment 70320128 1 2 0x4f9e00000013a000000004980])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb57_344 : Block grid 57 7 344 352 331 :=
  intervalBlock 57 344 b57_344 (by decide +kernel)

def b57_352 : List (ℕ × List Piece) := [
  (54,[segment 15608303 3 3 0x13c780000004e9d000000038000000004b1600000012a540000004a00, segment 70320128 1 2 0x50a000000013e000000004a00]),
  (56,[segment 15350869 4 2 0x13e7c0000000f0000000012e5c0000004b1600000012a540000004a00, segment 70320128 1 2 0x5121000000140000000004a00]),
  (58,[segment 15029149 5 2 0x502000000003e000000004c1800000012e5c0000004b1600000012a540000004a00, segment 70320128 1 2 0x5223000000044000000004a00]),
  (59,[segment 15690878 4 2 0x14488000000108000000012e5c0000004b1600000012a540000004a00, segment 70320128 1 2 0x1324000000046000000004a00]),
  (60,[segment 15639445 4 2 0x1468c000000110000000012e5c0000004b1600000012a540000004a00, segment 70320128 1 2 0x53a600000004a000000004a00]),
  (61,[segment 15288665 5 2 0x5224000000046000000004c1800000012e5c0000004b1600000012a540000004980, segment 70320128 1 2 0x542700000004c000000004980]),
  (62,[segment 15156725 5 1 0x4a000000004c1800000012e5c0000004b1600000012a540000004980, segment 70320128 1 2 0x152800000004e000000004980]),
  (62,[segment 14901067 5 1 0x4c000000004c1800000012e5c0000004b1600000012a540000004900, segment 70320128 1 2 0x15a9000000050000000004900])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb57_352 : Block grid 57 7 352 360 472 :=
  intervalBlock 57 352 b57_352 (by decide +kernel)

def b57_360 : List (ℕ × List Piece) := [
  (62,[segment 14568938 5 1 0x4e000000004c99000000130600000004b9700000012c580000004880, segment 70320128 1 2 0x562a000000052000000004880]),
  (62,[segment 14330114 5 1 0x50000000004c99000000130600000004b9700000012c580000004800, segment 70320128 1 2 0x56ab000000054000000004800]),
  (63,[segment 13899578 6 1 0x1480000000134680000004c99000000130600000004b9700000012c580000004780, segment 70320128 1 2 0x172c000000056000000004780]),
  (62,[segment 13634364 5 1 0x54000000004c99000000130600000004b9700000012c580000004700, segment 70320128 1 2 0x17ad000000058000000004700]),
  (63,[segment 13056525 8 1 0x15000000001366c0000004d1a000000132640000004c1800000012e5c0000004b1600000012a540000004600, segment 70320128 1 2 0x182d000000058000000004680]),
  (64,[segment 12402183 10 1 0x158000000013a740000004e1c0000001366c0000004d1a000000132640000004c1800000012e5c0000004b1600000012a540000004500, segment 70320128 1 2 0x18ae00000005a000000004680]),
  (64,[segment 11674931 10 1 0x160000000013c780000004e9d000000138700000004d9a000000132600000004b9600000012a540000004a140000001264c0000004300, segment 70320128 1 3 0x64c800000018af00000005c000000004600]),
  (65,[segment 9664890 9 1 0x5a04000000512200000014284000000502000000013e740000004e19000000130540000004a1200000012240000000478f, segment 12212875 4 3 0x1932000000062bc0000001700000000134680000004c99000000130600000004500, segment 70320128 1 2 0x19af00000005c000000004600])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb57_360 : Block grid 57 7 360 368 505 :=
  intervalBlock 57 360 b57_360 (by decide +kernel)

def b57_368 : List (ℕ × List Piece) := [
  (64,[segment 9672282 9 1 0x5a04000000512200000014284000000501f00000013c700000004d99000000130580000004a93000000124440000004810, segment 11825240 3 2 0x192f00000005c000000004d1a000000132640000004500, segment 70320128 1 2 0x19b000000005e000000004600]),
  (65,[segment 9269271 9 1 0x5c0446b80b91a311ae02e4484000000501f00000013c740000004e1a0000001325c0000004b14000000126480000004891, segment 11368833 4 2 0x66c000000017800000001366c0000004d1a000000132640000004480, segment 70320128 1 2 0x1a3000000005e000000004580]),
  (65,[segment 9133196 10 1 0x1701116b918468c0000005122116b91842800000004f9e00000013a6c0000004d1800000012e540000004a13000000124480000004891, segment 10943757 3 3 0x68d000000019b000000005e000000004d9b000000134680000004480, segment 70320128 1 2 0x1a31000000060000000004580]),
  (64,[segment 8645495 9 1 0x5c0800000051a3107d6ee448441f5bb901e00000013a6c0000004d1800000012e540000004a13000000124480000004891, segment 10505165 3 2 0x1a31000000060000000004d9b000000134680000004400, segment 70320128 1 2 0x1ab1000000060000000004500]),
  (63,[segment 8815303 11 1 0x5e0843416391a310d058e448800000050a110d058e407c0000004f1d0000001386c0000004d190000001305c0000004b15000000128500000004993, segment 70320128 1 3 0x6ad40000001a31000000060000000004400]),
  (63,[segment 8257636 10 1 0x17830fc00c848903f003211a20fc00c8427c0000004f1d0000001386c0000004d190000001305c0000004b15000000128500000004993, segment 9591835 2 2 0x6ac400000018000000001366c0000004380, segment 70320128 1 2 0x1ab1000000060000000004400]),
  (62,[segment 7787118 9 1 0x5e103b693712230eda4dc44803b69370f9d0000001386c0000004d190000001305c0000004b15000000128500000004993, segment 9119582 2 2 0x6ac400000018000000001366c0000004300, segment 70320128 1 2 0x1b32000000062000000004380]),
  (61,[segment 7765980 10 1 0x18040ecffb848903b3fee11a20ecffb842803b3fee0f9e00000013a700000004d9a000000132600000004b9700000012c580000004a95, segment 8647370 2 2 0x6ac40000001800000000138700000004280, segment 70320128 1 2 0x1b32000000062000000004300])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb57_368 : Block grid 57 7 368 376 507 :=
  intervalBlock 57 368 b57_368 (by decide +kernel)

def b57_376 : List (ℕ × List Piece) := [
  (60,[segment 7278214 9 1 0x601437874312240de1d0c4684378743101e00000013a700000004d9a000000132600000004b9700000012c580000004a95, segment 70320128 1 3 0x6cd80000001ab2000000062000000004200]),
  (59,[segment 6863322 9 1 0x6018345ced12a50d173b4488c345ced11200d173b43e740000004e1b000000134640000004c1800000012e5c0000004b16, segment 70320128 1 3 0x6cd80000001ab2000000062000000004180]),
  (58,[segment 6439208 8 1 0x18070c482504a8c312094111f0c482503c700000004d9a000000132640000004c1800000012e5c0000004b16, segment 70320128 1 3 0x6cd80000001ab2000000062000000004100]),
  (57,[segment 5900901 7 1 0x60202d053293260b414ca4a882d0532909e0b414ca3a6c2d05328d19000000130600000004b97, segment 6915973 3 2 0x1ab10000000600034c3c28f9f0d30f0a3c780000004000, segment 70320128 1 2 0x1b32000000062000000004100]),
  (55,[segment 5564370 6 1 0x18090a9cfa44a882a73e9109e0a9cfa43a6c2a73e90d19000000130600000004b97, segment 6501268 1 2 0x1ab1000000060003199ca0f9f, segment 70320128 0 2 0x6cc80000001880]),
  (54,[segment 5200736 7 1 0x602827adb0132609eb6c04a8c27adb0111f09eb6c03c7027adb00d9a000000132640000004c18, segment 6059441 1 2 0x1ab1000000060042e3ad88f9f, segment 70320128 0 2 0x6ac40000001800]),
  (52,[segment 4823027 6 1 0x180b0932fe64c9824cbf992a40932fe6467c24cbf98f1c0932fe636680000004c99, segment 5606356 1 2 0x1ab10000000600c2ac5ea1020, segment 70320128 0 2 0x6ac40000001802]),
  (50,[segment 4430310 5 1 0x5e3021ccf3132408733cc467c21ccf30f1c08733cc366821ccf30c99, segment 70320128 0 3 0x1ab5000000068c40000001804])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb57_376 : Block grid 57 7 376 384 445 :=
  intervalBlock 57 376 b57_376 (by decide +kernel)

def b57_384 : List (ℕ × List Piece) := [
  (48,[segment 4015103 5 1 0x5e341ea1ff932607a87fe4a841ea1ff901d07a87fe386c1ea1ff8d1a, segment 4669197 1 2 0x1a3100000006018239f869020, segment 70320128 0 2 0x68c40000001805]),
  (45,[segment 3787070 6 1 0x178e073927c4a941ce49f1222073927c427c1ce49f0f1d073927c38701ce49f0d9b, segment 70320128 0 2 0x66c40000001807]),
  (42,[segment 3261898 5 1 0x5c4018e2e512a30638b94447c18e2e50f1d0638b94387018e2e50d9b, segment 70320128 0 2 0x66c00000001789]),
  (40,[segment 2730966 4 1 0x169105357ac4a8814d5eb109e05357ac3a7014d5eb0d9b, segment 70320128 0 2 0x64c0000000178b]),
  (36,[segment 2405810 4 1 0x16930496b644a8c125ad911200496b643e78125ad90e9d, segment 70320128 0 2 0x62bc000000170d]),
  (33,[segment 1928722 4 1 0x161503adc244a900eb70911a003adc243e780eb7090e9d, segment 70320128 0 2 0x60b80000001690]),
  (29,[segment 1445844 3 1 0x565c0b07ea12a402c1fa846800b07ea0f9e, segment 70320128 0 2 0x5cb40000001612]),
  (24,[segment 967170 3 1 0x5264076101122201d8404427c0761010f1e, segment 70320128 0 2 0x58b00000001595])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb57_384 : Block grid 57 7 384 392 297 :=
  intervalBlock 57 384 b57_384 (by decide +kernel)

def b57_392 : List (ℕ × List Piece) := [
  (17,[segment 591747 2 1 0x139b0120f0646840483c19020, segment 70320128 0 1 0x1499]),
  (7,[segment 112879 2 1 0x122000371de448800dc7790a1, segment 70320128 0 1 0x129f]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb57_392 : Block grid 57 7 392 400 24 :=
  intervalBlock 57 392 b57_392 (by decide +kernel)

def b57_400 : List (ℕ × List Piece) := [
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
theorem cb57_400 : Block grid 57 7 400 408 0 :=
  intervalBlock 57 400 b57_400 (by decide +kernel)

def b57_408 : List (ℕ × List Piece) := [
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
theorem cb57_408 : Block grid 57 7 408 416 0 :=
  intervalBlock 57 408 b57_408 (by decide +kernel)

def b57_416 : List (ℕ × List Piece) := [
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
theorem cb57_416 : Block grid 57 7 416 424 0 :=
  intervalBlock 57 416 b57_416 (by decide +kernel)

def b57_424 : List (ℕ × List Piece) := [
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (0,[segment 70320128 0 0 0x0]),
  (12,[segment 70320128 1 1 0x10a000000004280]),
  (25,[segment 70320128 1 1 0x18000000004580]),
  (34,[segment 70320128 1 1 0x22000000004780]),
  (41,[segment 70320128 1 1 0x2a000000004900]),
  (48,[segment 19030558 2 1 0xc0000000012c580000004a80, segment 70320128 1 1 0x134000000004a80])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb57_424 : Block grid 57 7 424 432 160 :=
  intervalBlock 57 424 b57_424 (by decide +kernel)

def b57_432 : List (ℕ × List Piece) := [
  (54,[segment 16799739 2 1 0xd80000000132640000004c00, segment 70320128 1 1 0x138000000004c00]),
  (59,[segment 17758120 2 2 0x13c780000000e800000001366c0000004d00, segment 70320128 1 1 0x13e000000004d00]),
  (63,[segment 17798224 2 2 0x140800000000f8000000013a740000004e00, segment 70320128 1 1 0x144000000004e00]),
  (68,[segment 14043810 3 2 0x512200000004200000000502000000013e7c0000004f00, segment 70320128 1 1 0x148000000004f00]),
  (72,[segment 16658097 2 3 0x52a5000000148900000001180000000142840000005000, segment 70320128 1 1 0x14e000000005000]),
  (75,[segment 18184875 2 3 0x53a700000014c980000001280000000144880000005080, segment 70320128 1 1 0x152000000005080]),
  (79,[segment 14672857 3 2 0x542700000004c0000000052a5000000148900000005180, segment 70320128 1 1 0x154000000005180]),
  (82,[segment 16029428 3 2 0x552900000005000000000532600000014a940000005200, segment 70320128 1 1 0x15a000000005200])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb57_432 : Block grid 57 7 432 440 552 :=
  intervalBlock 57 432 b57_432 (by decide +kernel)

def b57_440 : List (ℕ × List Piece) := [
  (86,[segment 14770782 3 2 0x562b00000005400000000542800000014e980000005280, segment 70320128 1 2 0x57af00000015c000000005280]),
  (89,[segment 15705144 3 3 0x15cb800000056ac0000000560000000054a9000000150a00000005380, segment 70320128 1 1 0x160000000005380]),
  (92,[segment 14342701 3 2 0x57ae00000005a0000000055ab000000154a40000005400, segment 70320128 1 2 0x5932000000162000000005400]),
  (95,[segment 15046682 3 3 0x162c4000000582f00000005c00000000562c000000156a80000005480, segment 70320128 1 2 0x5a34000000166000000005480]),
  (98,[segment 13600473 4 2 0x164c0000000178000000015cb800000056ad000000158ac0000005500, segment 70320128 1 2 0x5b35000000168000000005500]),
  (100,[segment 16004612 4 3 0x5a34000000166c8000000188000000015cb800000056ad000000158ac0000005500, segment 70320128 1 2 0x5c3700000016c000000005500]),
  (102,[segment 16329872 4 2 0x16acc000000190000000015ebc000000572e00000015ab00000005580, segment 70320128 1 2 0x5d3a000000170000000005580]),
  (105,[segment 16579736 4 3 0x5bb700000016cd40000001a00000000160c000000057af00000015cb40000005600, segment 70320128 1 2 0x5dba000000172000000005600])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb57_440 : Block grid 57 7 440 448 767 :=
  intervalBlock 57 440 b57_440 (by decide +kernel)

def b57_448 : List (ℕ × List Piece) := [
  (108,[segment 15190832 4 2 0x170d80000001a80000000164c800000058b1000000160b80000005680, segment 20314572 2 2 0x178e80000005c8000000015cb80000005680, segment 70320128 1 2 0x5f3e000000178000000005680]),
  (109,[segment 16913360 4 2 0x172dc0000001b00000000164c800000058b1000000160b80000005680, segment 70320128 1 2 0x5f3c000000176000000005680]),
  (112,[segment 17011416 4 3 0x5dbb000000174e40000001c00000000166cc0000005932000000162bc0000005700, segment 70320128 1 3 0x181000000005fbd000000178000000005700]),
  (114,[segment 17072987 4 3 0x5e3c000000176e80000001c80000000168d000000059b2000000162bc0000005700, segment 21824838 2 2 0x182f80000005e8000000015ebc0000005700, segment 70320128 1 2 0x614000000017e000000005700]),
  (115,[segment 18361064 4 2 0x17aec0000001d00000000168d000000059b2000000162bc0000005700, segment 70320128 1 3 0x1870c000000613f00000017c000000005700]),
  (118,[segment 17097363 4 2 0x17cf00000001d8000000016cd80000005ab4000000166c00000005780, segment 22437743 2 3 0x6244000000187000000001f80000000160c00000005780, segment 70320128 1 2 0x62c2000000182000000005780]),
  (119,[segment 19398614 4 3 0x604000000017ef80000001e8000000016ad40000005a33000000164c00000005780, segment 70320128 1 3 0x18d1800000062c2000000082000000005780]),
  (120,[segment 20308727 4 3 0x60c1000000180fc0000001f0000000016ad40000005a33000000164c00000005780, segment 70320128 1 2 0x63c3000000084000000005780])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb57_448 : Block grid 57 7 448 456 915 :=
  intervalBlock 57 448 b57_448 (by decide +kernel)

def b57_456 : List (ℕ × List Piece) := [
  (122,[segment 20220062 4 3 0x6142000000183000000001f8000000016cd80000005ab4000000166c00000005780, segment 70320128 1 3 0x193240000006444000000086000000005780]),
  (123,[segment 20999865 5 3 0x1870c0000006141000000080000000005b3600000016ad40000005a33000000164c00000005780, segment 70320128 1 3 0x1952800000064c600000008a000000005780]),
  (125,[segment 20882023 5 2 0x6243000000084000000005bb700000016cd80000005ab4000000166c00000005780, segment 70320128 1 3 0x1993000000065c700000008c000000005780]),
  (126,[segment 21562346 5 2 0x62c4000000086000000005bb700000016cd80000005ab4000000166c00000005780, segment 70320128 1 3 0x19b34000000664800000008e000000005780]),
  (127,[segment 22167040 5 2 0x6345000000088000000005bb700000016cd80000005ab4000000166c00000005780, segment 70320128 1 3 0x19d3800000066c9000000090000000005780]),
  (128,[segment 22703644 6 2 0x18f18000000228000000016edc0000005b3600000016ad40000005a33000000164c00000005780, segment 70320128 1 2 0x67ca000000092000000005780]),
  (129,[segment 23186520 6 2 0x1911c000000230000000016edc0000005b3600000016ad40000005a32000000162bc0000005700, segment 70320128 1 3 0x1a344000000684b000000094000000005700]),
  (130,[segment 23618374 6 2 0x19320000000238000000016edc0000005b3600000016ad40000005a32000000162bc0000005700, segment 70320128 1 3 0x1a54800000068cc000000096000000005700])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb57_456 : Block grid 57 7 456 464 1010 :=
  intervalBlock 57 456 b57_456 (by decide +kernel)

def b57_464 : List (ℕ × List Piece) := [
  (131,[segment 24007431 6 3 0x654a00000019324000000240000000016edc0000005b3600000016ad000000059b2000000162bc0000005700, segment 70320128 1 3 0x1a74c000000694d000000098000000005700]),
  (131,[segment 24777252 7 3 0x1972c000000654a000000092000000005b3600000016ad40000005a34000000166c800000058b000000015eb80000005680, segment 70320128 1 2 0x2a4e00000009a000000005680]),
  (132,[segment 25061627 7 3 0x1993000000065cb000000094000000005b3600000016ad40000005a34000000166c800000058b000000015eb80000005680, segment 70320128 1 2 0x2acf00000009c000000005680]),
  (132,[segment 25318790 8 2 0x19930000000258000000016cd80000005ab5000000168d000000059b2000000162c000000057ae00000015ab40000005600, segment 70320128 1 2 0x6b5000000009e000000005600]),
  (132,[segment 25550729 9 2 0x66cd000000098000000005b3600000016ad40000005a34000000166cc0000005931000000160bc000000572e00000015ab40000005580, segment 70320128 1 2 0x6bd10000000a0000000005580]),
  (133,[segment 25736738 9 2 0x674e00000009a000000005b3600000016ad40000005a34000000166cc0000005931000000160bc000000572e00000015ab40000005580, segment 70320128 1 2 0x6c520000000a2000000005580]),
  (133,[segment 25759042 11 2 0x67cf00000009c000000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc000000572e00000015ab40000005500, segment 70320128 1 2 0x2cd30000000a4000000005500]),
  (133,[segment 25474611 9 1 0x9e000000005b3600000016ad40000005a34000000166c800000058b000000015eb800000056ad000000158b00000005480, segment 70320128 1 2 0x2d530000000a4000000005480])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb57_464 : Block grid 57 7 464 472 1057 :=
  intervalBlock 57 464 b57_464 (by decide +kernel)

def b57_472 : List (ℕ × List Piece) := [
  (133,[segment 25451144 10 1 0x280000000016cd80000005ab5000000168d000000059b3000000164c4000000582f00000015cb800000056ad000000158b00000005400, segment 70320128 1 2 0x2dd40000000a6000000005400]),
  (133,[segment 25408297 11 1 0xa2000000005b3600000016ad40000005a34000000166cc0000005932000000162c000000057af00000015cb800000056ad000000158b00000005380, segment 70320128 1 2 0x2e550000000a8000000005380]),
  (132,[segment 25575771 11 1 0xa4000000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc000000572e00000015ab40000005300, segment 70320128 1 2 0x2e550000000a8000000005300]),
  (133,[segment 25252896 13 1 0xa4000000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb800000056ad000000158b00000005280, segment 70320128 1 3 0xbd780000002ed60000000aa000000005280]),
  (133,[segment 25145548 13 1 0xa6000000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb800000056ad000000158b00000005200, segment 70320128 1 3 0xbf7c0000002f560000000aa000000005200]),
  (133,[segment 25017359 13 1 0xa8000000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb800000056ad000000158b00000005180, segment 70320128 1 3 0xc1800000002f570000000ac000000005200]),
  (132,[segment 24913052 12 1 0x2a8000000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb800000056ad000000158b00000005100, segment 70320128 1 2 0x2fd80000000ae000000005180]),
  (132,[segment 24689794 13 1 0xaa000000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb800000056ad000000158b00000005080, segment 70320128 1 2 0x30580000000ae000000005100])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb57_472 : Block grid 57 7 472 480 1061 :=
  intervalBlock 57 472 b57_472 (by decide +kernel)

def b57_480 : List (ℕ × List Piece) := [
  (133,[segment 24255631 15 1 0xac000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc000000572e00000015ab4000000562c000000156ac0000004f80, segment 25092354 2 3 0x30e10000000c1640000002c00000000162c40000005080, segment 70320128 1 3 0xc58400000030590000000b0000000005100]),
  (132,[segment 24036238 15 1 0xac000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc000000572e00000015ab4000000562c000000156ac0000004f00, segment 70320128 1 3 0xc58800000030d90000000b0000000005000]),
  (132,[segment 23789286 15 1 0xae000000005c3800000016edc0000005b3600000016ad40000005a34000000166cc0000005932000000162c4000000583000000015ebc000000572e00000015ab4000000562c000000156ac0000004e80, segment 70320128 1 4 0x31e30000000c58800000030d90000000b0000000004f80]),
  (132,[segment 23513323 16 1 0x2c00000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb800000056ad000000158b000000055ab000000154a80000004d80, segment 24348036 2 3 0x31e30000000c5680000002c80000000162c40000004f00, segment 70320128 1 3 0xc990000000315a0000000b2000000004f80]),
  (131,[segment 23205875 16 1 0x2c00000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb800000056ad000000158b000000055ab000000154a80000004d00, segment 70320128 1 4 0x32640000000c78c000000315a0000000b2000000004e80]),
  (130,[segment 22867545 16 1 0x2c80000000170e00000005bb700000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb800000056ad000000158b000000055ab000000154a80000004c00, segment 70320128 1 3 0xc99000000031db0000000b4000000004e00]),
  (129,[segment 22729054 17 1 0xb200ad68af1dbb2b5a2bc74e8ad68af1cb900000016cd80000005ab5000000168d000000059b3000000164c800000058b1000000160c000000057af00000015cb800000056ad000000158b000000055ab000000154a80000004b00, segment 70320128 1 3 0xcb9400000031db0000000b4000000004d80]),
  (128,[segment 22792681 16 1 0x2d002b793d27af4ade4f49e3c2b793d276ecade4f49d3a2b793d272e4ade4f49c382b793d26edc0000005a34000000166cc0000005932000000162c4000000583000000015ebc000000572e00000015ab40000004a80, segment 70320128 1 3 0xcb9000000031dc0000000b6000000004d00])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb57_480 : Block grid 57 7 480 488 1047 :=
  intervalBlock 57 480 b57_480 (by decide +kernel)

def b57_488 : List (ℕ × List Piece) := [
  (128,[segment 22524704 18 1 0x2d002af66408100abd9901fbf2af66407cf8abd9901ebd2af664078f0abd9901dbb2af664074e8abd9901cb92af664070e0abd9901bb72af66406cd8abd9901ab52af664068d00000005932000000162c4000000583000000015ebc0000004980, segment 70320128 1 3 0xcd98000000325c0000000b6000000004c80]),
  (128,[segment 22157804 16 1 0x2d802a433d88508a90cf620c12a433d88100a90cf61fbf2a433d87cf8a90cf61ebc2a433d876e8a90cf61cb82a433d86edca90cf61b362a433d86ad4a90cf61a342a433d866cca90cf619322a433d862c40000004880, segment 70320128 1 3 0xcd94000000325c0000000b6000000004c00]),
  (128,[segment 22062761 16 1 0x2d802a14d52870ca85354a1422a14d528304a85354a0402a14d527ef8a853549ebc2a14d5276e8a853549cb82a14d526ed8a853549ab52a14d5268d0a8535499b32a14d5264c8a8535498b12a14d5260c00000004780, segment 23579901 2 3 0x33660000000cb740000002e002cf99fa74e80000004b80, segment 70320128 1 3 0xcf9800000032dd0000000b8000000004c00]),
  (127,[segment 22011658 15 1 0xb600a7ef8521c329fbe148508a7ef8520c029fbe147ef8a7ef851ebc29fbe1476e8a7ef851cb829fbe146ed8a7ef851ab429fbe1466cca7ef85193229fbe1462c4a7ef85183029fbe145ebc0000004680, segment 70320128 1 4 0x33e70000000cd9800000032dd0000000b8000000004b00]),
  (127,[segment 22015831 16 1 0x2e0029fdeae8910a7f7aba1c329fdeae8508a7f7aba0c029fdeae7ef8a7f7ab9ebc29fdeae76e8a7f7ab9cb829fdeae6ed8a7f7ab9ab429fdeae66cca7f7ab993229fdeae62c4a7f7ab983029fdeae5ebc0000004580, segment 23858285 2 3 0x33e60000000cb740000002e002d818da74e80000004a80, segment 70320128 1 3 0xd19c000000335d0000000b8000000004b00]),
  (126,[segment 21763665 15 1 0xb800a60b28a2c52982ca28910a60b28a1c22982ca28300a60b289fbe2982ca27aeca60b289d382982ca26ed8a60b289ab42982ca266c8a60b2898b12982ca260c0a60b2897af2982ca25cb80000004400, segment 23970288 2 3 0x33e60000000cb740000002e002db83e072e40000004a00, segment 70320128 1 3 0xd19c000000335d0000000b8000000004a80]),
  (126,[segment 21465338 16 1 0x2e0028f11f48d18a3c47d22c528f11f48910a3c47d21c228f11f482fca3c47d1f3c28f11f476e4a3c47d1c3628f11f46ad0a3c47d19b228f11f462c0a3c47d17af28f11f45cb8a3c47d16ad28f11f458b00000004280, segment 24059615 3 4 0x34680000000cf9c000000335e0000000ba00b78f6f9d3a2de3dbe72e40000004900, segment 70320128 1 3 0xd19c000000335e0000000ba000000004a00]),
  (125,[segment 20134921 13 1 0xb804999e04a4c92667812911c999e04a34426678128700999e049fbb266781274dc999e049b33266781264c0999e0497ae26678125ab0999e0495ab266781254a8999e0494a9, segment 24096358 5 3 0xcf9800000032de0000000ba00b7d7331dbb2df5ccc74e8b7d7331cb92df5ccc70e00000004800, segment 70320128 1 3 0xd3a000000033de0000000ba000000004980])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb57_488 : Block grid 57 7 488 496 1015 :=
  intervalBlock 57 488 b57_488 (by decide +kernel)

def b57_496 : List (ℕ × List Piece) := [
  (123,[segment 21086239 14 1 0x2e81283803e8f1ca0e00fa345283803e8908a0e00fa0bf283803e7ceca0e00f9d38283803e6ed4a0e00f9a32283803e62c0a0e00f97ae283803e5ab4a0e00f962c283803e56aca0e00f952a, segment 24195283 2 3 0x34670000000cd780000002e802e261a672e40000004800, segment 70320128 1 3 0xd3a000000033de0000000ba000000004880]),
  (123,[segment 21099754 15 1 0xba04a0fa7523c7283e9d48d14a0fa752243283e9d48500a0fa751fbd283e9d478e8a0fa751cb7283e9d46cd0a0fa7519b2283e9d462c0a0fa7517ae283e9d45ab4a0fa75162c283e9d456aca0fa75152a, segment 24147126 3 3 0xd19c000000335e0000000ba00b83a5b1d3a2e0e96c72e40000004780, segment 70320128 1 3 0xd3a000000033de0000000ba000000004800]),
  (122,[segment 21033601 15 1 0xba08a07940a3c7281e5028d14a07940a243281e5028500a079409fbd281e50278e8a079409cb7281e5026cd0a0794099b2281e50262c0a0794097ae281e5025ab4a07940962c281e50256aca07940952a, segment 24032648 4 3 0x34670000000cd780000002e802dd6b1074e8b75ac41cb92dd6b1070e00000004680, segment 70320128 1 3 0xd3a000000033de0000000ba000000004780]),
  (120,[segment 21305927 15 1 0xba08a28d23a34628a348e8b14a28d23a24328a348e8504a28d23a03e28a348e7aeca28d239d3828a348e6ed4a28d239a3328a348e64c4a28d23982f28a348e5cb8a28d2396ad28a348e58b0a28d2395ab, segment 23937812 2 4 0xd3a400000034670000000cd780000002e802da862872e40000004600, segment 70320128 1 3 0xd3a000000033de0000000ba000000004680]),
  (119,[segment 21191304 15 1 0xba0ca1ad442346286b5108b14a1ad442243286b5108504a1ad44203e286b5107aeca1ad441d38286b5106ed4a1ad441a33286b51064c4a1ad44182f286b5105cb8a1ad4416ad286b51058b0a1ad4415ab, segment 23807706 2 3 0x34e80000000cf780000002e802d68db472e40000004580, segment 70320128 1 3 0xd5a000000033de0000000ba000000004600]),
  (118,[segment 21056556 15 1 0xba10a0a616234628298588b14a0a616224328298588504a0a616203e28298587aeca0a6161d3828298586ed4a0a6161a33282985864c4a0a616182f28298585cb8a0a61616ad282985858b0a0a61615ab, segment 23664492 2 3 0x34e80000000cf780000002e802d22ed872e40000004500, segment 70320128 1 3 0xd5a000000033de0000000ba000000004580]),
  (116,[segment 21236029 15 1 0xba10a2049ea2c5288127a8910a2049ea1c2288127a8300a2049e9fbd288127a78e8a2049e9cb7288127a6cd4a2049e9a33288127a64c4a2049e9830288127a5ebca2049e972e288127a5ab4a2049e962c, segment 23507187 2 3 0x34e80000000cf780000002e802cd61e672e40000004400, segment 70320128 1 3 0xd5a000000033de0000000ba000000004480]),
  (115,[segment 21060433 15 1 0xba14a0ada8a2c5282b6a28910a0ada8a1c2282b6a28300a0ada89fbd282b6a278e8a0ada89cb7282b6a26cd4a0ada89a33282b6a264c4a0ada89830282b6a25ebca0ada8972e282b6a25ab4a0ada8962c, segment 23337329 2 3 0x34e80000000cf780000002e802c832e272e40000004380, segment 70320128 1 3 0xd5a000000033de0000000ba000000004400])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb57_496 : Block grid 57 7 496 504 956 :=
  intervalBlock 57 496 b57_496 (by decide +kernel)

def b57_504 : List (ℕ × List Piece) := [
  (113,[segment 21180444 16 1 0x2e8628660388b14a1980e224428660388708a1980e20c028660387ef8a1980e1ebc286603876e8a1980e1cb828660386ed8a1980e1ab4286603866c8a1980e18b1286603860c0a1980e17af28660385cb8a1980e16ad, segment 23153832 2 3 0x34e80000000cf780000002e802c2995072e40000004280, segment 70320128 1 3 0xd5a000000033de0000000ba000000004300]),
  (111,[segment 20968311 16 1 0x2e8827fe6ee8b149ff9bba24427fe6ee87089ff9bba0c027fe6ee7ef89ff9bb9ebc27fe6ee76e89ff9bb9cb827fe6ee6ed89ff9bb9ab427fe6ee66c89ff9bb98b127fe6ee60c09ff9bb97af27fe6ee5cb89ff9bb96ad, segment 22958386 2 3 0x34e80000000cf780000002e802bca26472e40000004180, segment 70320128 1 3 0xd5a000000033de0000000ba000000004200]),
  (109,[segment 20841651 16 1 0x2e8927c09668b149f0259a24427c0966870c9f0259a14227c096683009f02599fbe27c09667af09f02599dba27c096672e09f02599bb627c09666ad09f025999b227c096662c49f0259983027c09665ebc9f0259972e, segment 70320128 1 3 0xd3a000000033de0000000ba000000004100]),
  (108,[segment 20642365 16 1 0x2e8a275f47a8b149d7d1ea244275f47a870c9d7d1ea141275f47a80fc9d7d1e9f3d275f47a78ec9d7d1e9d39275f47a70dc9d7d1e9b35275f47a68cc9d7d1e9932275f47a62c49d7d1e9830275f47a5ebc9d7d1e972e, segment 70320128 1 3 0xd3a000000033de0000000ba009d7d1e8080]),
  (106,[segment 20523413 15 1 0xba2c9c94caa244272532a870c9c94caa141272532a80fc9c94ca9f3d272532a78ec9c94ca9d39272532a70dc9c94ca9b35272532a68cc9c94ca9932272532a62c49c94ca9830272532a5ebc9c94ca972e, segment 70320128 0 4 0xd3a400000034670000000cd780000002e80]),
  (104,[segment 20241702 15 1 0xba349a6e932244269ba4c870c9a6e932141269ba4c80fc9a6e931f3d269ba4c78ec9a6e931d39269ba4c70dc9a6e931b35269ba4c68cc9a6e931932269ba4c62c49a6e931830269ba4c5ebc9a6e93172e, segment 70320128 0 5 0x34e90000000d19c000000335e0000000ba240000000402]),
  (99,[segment 20502433 16 1 0x2e8f271af42870c9c6bd0a142271af4283049c6bd0a040271af427efc9c6bd09f3d271af4278ec9c6bd09d39271af4270dc9c6bd09b36271af426ad49c6bd09a34271af4266cc9c6bd09932271af4262c49c6bd09830, segment 70320128 0 4 0xd19c000000335e0000000ba380000000686]),
  (96,[segment 20328527 16 1 0x2e1026c609e870c9b1827a14226c609e83049b1827a04026c609e7efc9b18279f3e26c609e7af09b18279dba26c609e72e09b18279bb726c609e6cd89b18279ab526c609e68d09b182799b326c609e64c89b182798b1, segment 70320128 0 4 0xd19c000000335d0000000b83c0000000709])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cb57_504 : Block grid 57 7 504 512 846 :=
  intervalBlock 57 504 b57_504 (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem band57 : Block grid 57 7 0 512 30820 :=
  (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb57_000 cb57_008) (EHP.Certificates.SexticBands.join cb57_016 cb57_024)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb57_032 cb57_040) (EHP.Certificates.SexticBands.join cb57_048 cb57_056))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb57_064 cb57_072) (EHP.Certificates.SexticBands.join cb57_080 cb57_088)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb57_096 cb57_104) (EHP.Certificates.SexticBands.join cb57_112 cb57_120)))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb57_128 cb57_136) (EHP.Certificates.SexticBands.join cb57_144 cb57_152)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb57_160 cb57_168) (EHP.Certificates.SexticBands.join cb57_176 cb57_184))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb57_192 cb57_200) (EHP.Certificates.SexticBands.join cb57_208 cb57_216)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb57_224 cb57_232) (EHP.Certificates.SexticBands.join cb57_240 cb57_248))))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb57_256 cb57_264) (EHP.Certificates.SexticBands.join cb57_272 cb57_280)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb57_288 cb57_296) (EHP.Certificates.SexticBands.join cb57_304 cb57_312))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb57_320 cb57_328) (EHP.Certificates.SexticBands.join cb57_336 cb57_344)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb57_352 cb57_360) (EHP.Certificates.SexticBands.join cb57_368 cb57_376)))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb57_384 cb57_392) (EHP.Certificates.SexticBands.join cb57_400 cb57_408)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb57_416 cb57_424) (EHP.Certificates.SexticBands.join cb57_432 cb57_440))) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb57_448 cb57_456) (EHP.Certificates.SexticBands.join cb57_464 cb57_472)) (EHP.Certificates.SexticBands.join (EHP.Certificates.SexticBands.join cb57_480 cb57_488) (EHP.Certificates.SexticBands.join cb57_496 cb57_504))))))


theorem summed (a total : ℕ) (h : 30457 ≤ total)
    (bl : Block grid a 7 0 512 total) :
    ∃ mass : ℕ → ℕ, 30457 ≤ ∑ i ∈ Finset.range 512, mass i ∧
      ∀ i : ℕ, i < 512 → RowBound grid a 7 i (mass i) := by
  obtain ⟨ms, hlen, hsum, hrows⟩ := bl
  have hn : ms.length = 512 := by omega
  refine ⟨fun i => ms[i]?.getD 0, ?_, ?_⟩
  · rw [← hn, mass_sum, hsum]
    exact h
  · intro i hi
    have r := rows_at (RowBound grid a 7) ms 0 i (by omega) hrows
    simpa only [zero_add] using r

end EHP.Certificates.SexticBands.ThreeQuarters

open EHP EHP.Certificates EHP.Certificates.SexticBands EHP.Certificates.SexticBands.ThreeQuarters Polynomial Complex Set Finset
open scoped ENNReal
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.H3 := by
  intro F hF hd hc c4 c3 φ hφ phase
  obtain ⟨a, he, ph, mass, htotal, rows⟩ : ∃ a : ℕ, a+7 ≤ 2*grid.N ∧
      φ ∈ SexticCubic.angleCell 512 a 7 ∧ ∃ mass : ℕ → ℕ,
      30457 ≤ ∑ i ∈ Finset.range 512, mass i ∧
      ∀ i : ℕ, i < 512 → RowBound grid a 7 i (mass i) := by
    by_cases cut : φ ≤ (57:ℝ)*(Real.pi/512)
    · refine ⟨50, by decide, ?_, summed 50 30559 (by decide) band50⟩
      norm_num [SexticCubic.angleCell] at hφ cut ⊢
      exact ⟨hφ.1, cut⟩
    · refine ⟨57, by decide, ?_, summed 57 30820 (by decide) band57⟩
      have lower := (lt_of_not_ge cut).le
      norm_num [SexticCubic.angleCell] at hφ lower ⊢
      exact ⟨lower, hφ.2⟩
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
