import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

noncomputable section
section ParametricCircleIntegralBackport
open MeasureTheory Metric Set Filter
open scoped Real Topology Interval NNReal
variable {𝕜 E H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℂ E] [SMulCommClass 𝕜 ℂ E]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H]
  {c : ℂ} {R : ℝ} {s : Set H} {bound : ℂ → ℝ}
end ParametricCircleIntegralBackport

-- ==== EHP.BivariatePolynomial
section
open MvPolynomial
open scoped BigOperators

namespace EHP

theorem mvPolynomial_curve_hasDerivAt {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℂ) (f : ℂ → σ → ℂ) (f' : σ → ℂ) (z : ℂ)
    (hf : ∀ i, HasDerivAt (fun t => f t i) (f' i) z) :
    HasDerivAt (fun t => MvPolynomial.eval (f t) P)
      (∑ i, MvPolynomial.eval (f z) (pderiv i P) * f' i) z := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [eval_C, pderiv_C, map_zero, zero_mul, Finset.sum_const_zero]
      using hasDerivAt_const z a
  | add P Q hP hQ =>
    change HasDerivAt (fun t => MvPolynomial.eval (f t) P)
      (∑ i, MvPolynomial.eval (f z) (pderiv i P) * f' i) z at hP
    change HasDerivAt (fun t => MvPolynomial.eval (f t) Q)
      (∑ i, MvPolynomial.eval (f z) (pderiv i Q) * f' i) z at hQ
    simpa only [map_add, add_mul, Finset.sum_add_distrib] using! HasDerivAt.add hP hQ
  | mul_X P j hP =>
    change HasDerivAt (fun t => MvPolynomial.eval (f t) P)
      (∑ i, MvPolynomial.eval (f z) (pderiv i P) * f' i) z at hP
    have hterm (i : σ) : MvPolynomial.eval (f z) (pderiv i (P * X j)) * f' i =
        MvPolynomial.eval (f z) (pderiv i P) * f' i * f z j +
          if i = j then MvPolynomial.eval (f z) P * f' j else 0 := by
      by_cases hij : i = j
      · subst i
        simp only [pderiv_mul, map_add, map_mul, eval_X, pderiv_X_self, map_one,
          mul_one, ite_true, eq_self]
        ring
      · simp only [pderiv_mul, map_add, map_mul, eval_X, pderiv_X_of_ne (Ne.symm hij),
          map_zero, mul_zero, add_zero, if_neg hij]
        ring
    have hsum : (∑ i, MvPolynomial.eval (f z) (pderiv i (P * X j)) * f' i) =
        (∑ i, MvPolynomial.eval (f z) (pderiv i P) * f' i) * f z j +
          MvPolynomial.eval (f z) P * f' j := by
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      simp
    simpa only [map_mul, eval_X, hsum] using! HasDerivAt.mul hP (hf j)

def bivariateEval (P : MvPolynomial (Fin 2) ℂ) (t y : ℂ) : ℂ :=
  MvPolynomial.eval ![t, y] P

theorem bivariateEval_hasDerivAt (P : MvPolynomial (Fin 2) ℂ)
    (t y : ℂ → ℂ) (t' y' z : ℂ)
    (ht : HasDerivAt t t' z) (hy : HasDerivAt y y' z) :
    HasDerivAt (fun w => bivariateEval P (t w) (y w))
      (bivariateEval (pderiv 0 P) (t z) (y z) * t' +
        bivariateEval (pderiv 1 P) (t z) (y z) * y') z := by
  have H := mvPolynomial_curve_hasDerivAt P (fun w => ![t w, y w]) ![t', y'] z
    (fun i => by fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> assumption)
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, bivariateEval] using H

theorem bivariateEval_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : MvPolynomial (Fin 2) ℂ) (t y : E → ℂ) (z : E)
    (ht : AnalyticAt ℂ t z) (hy : AnalyticAt ℂ y z) :
    AnalyticAt ℂ (fun w => bivariateEval P (t w) (y w)) z := by
  apply AnalyticAt.aeval_mvPolynomial
  intro i
  fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> assumption

end EHP
end

-- ==== EHP.BivariateDividedDifference
section
open MvPolynomial Complex
namespace EHP

/-- Polynomial divided difference in the second variable, evaluated along
two analytic germs. This representation also covers points where they agree. -/
theorem bivariate_analytic_divided_difference (P : MvPolynomial (Fin 2) ℂ)
    (g h : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) (hh : AnalyticAt ℂ h 0) (h0 : g 0=h 0) :
    ∃ D : ℂ → ℂ, AnalyticAt ℂ D 0 ∧ D 0=bivariateEval (pderiv 1 P) 0 (g 0) ∧
      ∀ t, bivariateEval P t (g t)-bivariateEval P t (h t)=(g t-h t)*D t := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    exact ⟨fun _=>0,analyticAt_const,by simp [bivariateEval],fun t=>by simp [bivariateEval]⟩
  | add P Q hP hQ =>
    obtain ⟨D,hDa,hD0,hD⟩ := hP
    obtain ⟨E,hEa,hE0,hE⟩ := hQ
    refine ⟨fun t => D t+E t,hDa.add hEa,by simp [hD0,hE0,bivariateEval],?_⟩
    intro t
    have a := hD t
    have b := hE t
    simp only [bivariateEval,map_add] at *
    linear_combination a+b
  | mul_X P i hP =>
    obtain ⟨D,hDa,hD0,hD⟩ := hP
    fin_cases i
    · refine ⟨fun t => D t*t,hDa.mul analyticAt_id,?_,?_⟩
      · simp [bivariateEval,pderiv_mul]
      · intro t
        have e := hD t
        simp only [bivariateEval,map_mul,eval_X]
        change bivariateEval P t (g t)*t - bivariateEval P t (h t)*t=(g t-h t)*(D t*t)
        linear_combination t*e
    · refine ⟨fun t => D t*g t + bivariateEval P t (h t),
        (hDa.mul hg).add (bivariateEval_analyticAt P id h 0 analyticAt_id hh),?_,?_⟩
      · simp [bivariateEval,hD0,pderiv_mul,h0]; ring
      · intro t
        have e := hD t
        simp only [bivariateEval,map_mul,eval_X]
        change bivariateEval P t (g t)*g t-bivariateEval P t (h t)*h t =
          (g t-h t)*(D t*g t+bivariateEval P t (h t))
        linear_combination (g t)*e

end EHP
end

-- ==== EHP.AnalyticCoefficientTools
section
open Complex Filter
open scoped Topology BigOperators

end

-- ==== EHP.AnalyticTaylorSeries
section
open Complex Filter
open scoped Topology BigOperators

namespace EHP

/-- Formal coefficients obtained from the actual analytic derivatives
at zero. Algebraic operations below require analyticity where needed. -/
def analyticTaylorSeries (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => iteratedDeriv n f 0 / (n.factorial : ℂ)

@[simp] theorem analyticTaylorSeries_coeff (f : ℂ → ℂ) (n : ℕ) :
    PowerSeries.coeff n (analyticTaylorSeries f) = iteratedDeriv n f 0 / (n.factorial : ℂ) :=
  PowerSeries.coeff_mk n _

@[simp] theorem analyticTaylorSeries_coeff_zero (f : ℂ → ℂ) :
    PowerSeries.coeff 0 (analyticTaylorSeries f) = f 0 := by simp

theorem analyticTaylorSeries_congr (f g : ℂ → ℂ) (he : f =ᶠ[𝓝 (0 : ℂ)] g) :
    analyticTaylorSeries f = analyticTaylorSeries g := by
  ext n
  simp only [analyticTaylorSeries_coeff, he.iteratedDeriv_eq n]

@[simp] theorem analyticTaylorSeries_const (c : ℂ) :
    analyticTaylorSeries (fun _ => c) = PowerSeries.C c := by
  ext n
  by_cases hn : n = 0
  · subst n; simp
  · simp [analyticTaylorSeries_coeff, iteratedDeriv_const, hn, PowerSeries.coeff_C]

@[simp] theorem analyticTaylorSeries_id :
    analyticTaylorSeries (fun t : ℂ => t) = PowerSeries.X := by
  ext n
  simp only [analyticTaylorSeries_coeff, iteratedDeriv_fun_id_zero, PowerSeries.coeff_X]
  by_cases hn : n = 1
  · subst n; norm_num
  · simp [hn]

theorem analyticTaylorSeries_sub (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    analyticTaylorSeries (fun t => f t - g t) = analyticTaylorSeries f - analyticTaylorSeries g := by
  ext n
  simp only [analyticTaylorSeries_coeff, map_sub,
    iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_div]

theorem analyticTaylorSeries_mul (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    analyticTaylorSeries (fun t => f t * g t) = analyticTaylorSeries f * analyticTaylorSeries g := by
  ext n
  rw [analyticTaylorSeries_coeff, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt,
    Finset.sum_div, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [analyticTaylorSeries_coeff]
  rw [Nat.cast_choose ℂ (by have := Finset.mem_range.mp hi; omega)]
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn0]

theorem analyticTaylorSeries_pow (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (k : ℕ) :
    analyticTaylorSeries (fun t => f t ^ k) = analyticTaylorSeries f ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ]
    have hk : AnalyticAt ℂ (fun t => f t ^ k) 0 := hf.pow k
    rw [analyticTaylorSeries_mul (fun t => f t ^ k) f hk hf, ih]

end EHP
end

-- ==== EHP.Definitions
section
/-!
# The geometric statement of the EHP conjecture

Length is one-dimensional Hausdorff measure in the ordinary Euclidean
metric on `ℂ`. It is kept in `ℝ≥0∞`, so infinite length is never silently
converted to zero. The finiteness obligation is recorded explicitly.
-/

open Polynomial
open scoped MeasureTheory ENNReal

namespace EHP

/-- The polynomial lemniscate, as a set without traversal multiplicities. -/
def lemniscate (p : ℂ[X]) : Set ℂ := {z | ‖p.eval z‖ = 1}

/-- The model of degree `n` appearing in the manuscript. -/
def model (n : ℕ) : ℂ[X] := X ^ n - 1

/-- The proposed equality family, with its unit constant written explicitly. -/
def extremalPolynomial (n : ℕ) (z₀ v : ℂ) : ℂ[X] := (X - C z₀) ^ n - C v

@[simp] theorem mem_lemniscate (p : ℂ[X]) (z : ℂ) :
    z ∈ lemniscate p ↔ ‖p.eval z‖ = 1 := Iff.rfl

@[simp] theorem model_eval (n : ℕ) (z : ℂ) :
    (model n).eval z = z ^ n - 1 := by simp [model]

@[simp] theorem extremalPolynomial_eval (n : ℕ) (z₀ v z : ℂ) :
    (extremalPolynomial n z₀ v).eval z = (z - z₀) ^ n - v := by
  simp [extremalPolynomial]

end EHP
end

-- ==== EHP.CriticalValues
section
open Polynomial

end

-- ==== EHP.Symmetries
section
open Polynomial
open scoped MeasureTheory

end

-- ==== EHP.Normalization
section
open Polynomial

end

-- ==== EHP.AlgebraicReduction
section
open Polynomial

end

-- ==== EHP.RootContinuity
section
open Polynomial Filter
open scoped Topology

end

-- ==== EHP.CoefficientSpace
section
open Polynomial Filter
open scoped Topology

end

-- ==== EHP.LemniscateUniformBound
section
open Polynomial Filter Set
open scoped Topology NNReal

end

-- ==== EHP.PolynomialSublevelBound
section
open Polynomial Filter Set
open scoped Topology NNReal

end

-- ==== EHP.HomogenizedPolynomial
section
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators

namespace EHP

/-- In reciprocal exterior coordinates the equation p(f(w))=w^n is
the nonsingular polynomial equation H(t,y)=1, with t=1/w and y=t*f(w). -/
def homogenizedPolynomial (p : ℂ[X]) : MvPolynomial (Fin 2) ℂ :=
  ∑ j ∈ p.support, MvPolynomial.C (p.coeff j) *
    MvPolynomial.X 0 ^ (p.natDegree - j) * MvPolynomial.X 1 ^ j

theorem homogenizedPolynomial_eval (p : ℂ[X]) (t y : ℂ) :
    bivariateEval (homogenizedPolynomial p) t y = (p.scaleRoots t).eval y := by
  simp only [homogenizedPolynomial, bivariateEval, map_sum, map_mul, map_pow,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    scaleRoots, eval_finsetSum, eval_monomial]

theorem homogenizedPolynomial_eval_zero (p : ℂ[X]) (hp : p.Monic) (y : ℂ) :
    bivariateEval (homogenizedPolynomial p) 0 y = y ^ p.natDegree := by
  rw [homogenizedPolynomial_eval, scaleRoots_zero, hp.leadingCoeff, one_smul, eval_pow, eval_X]

theorem homogenizedPolynomial_partial_y (p : ℂ[X]) (t y : ℂ) :
    bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) t y =
      (p.scaleRoots t).derivative.eval y := by
  have H := bivariateEval_hasDerivAt (homogenizedPolynomial p)
    (fun _ => t) (fun z => z) 0 1 y (hasDerivAt_const y t) (hasDerivAt_id y)
  simp only [homogenizedPolynomial_eval, mul_zero, mul_one, zero_add] at H
  exact H.unique ((p.scaleRoots t).hasDerivAt y)

theorem homogenizedPolynomial_eval_nonzero (p : ℂ[X]) (t y : ℂ) (ht : t ≠ 0) :
    bivariateEval (homogenizedPolynomial p) t y = t ^ p.natDegree * p.eval (y / t) := by
  rw [homogenizedPolynomial_eval]
  have he : t * (y / t) = y := by field_simp
  conv_lhs => rw [← he, scaleRoots_eval_mul]

end EHP
end

-- ==== EHP.HomogenizedRootBounds
section
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators

end

-- ==== EHP.Deformation.Picard
section
open Metric Filter
open scoped Topology

end

-- ==== EHP.Deformation.HolomorphicODE
section
open Metric Filter
open scoped Topology

end

-- ==== EHP.Deformation.ODEUniqueness
section
open Metric Filter
open scoped Topology

end

-- ==== EHP.Deformation.UniformExistence
section
open Metric

namespace EHP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] [ProperSpace E]

end EHP
end

-- ==== EHP.Deformation.Continuation
section
open Metric Filter Set
open scoped Topology

end

-- ==== EHP.Deformation.GlobalExistence
section
open Metric Set

namespace EHP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] [ProperSpace E]

end EHP
end

-- ==== EHP.Deformation.LinearODE
section
end

-- ==== EHP.PolynomialImplicitFlow
section
open MvPolynomial Metric Set
open scoped Topology

end

-- ==== EHP.PolynomialImplicitUniqueness
section
open MvPolynomial Metric Set Filter
open scoped Topology

end

-- ==== EHP.BasicGeometry
section
open Polynomial MeasureTheory
open scoped ENNReal

end

-- ==== EHP.RegularLength
section
open Polynomial MeasureTheory Filter
open scoped ENNReal Topology

end

-- ==== EHP.LocalPower
section
open Polynomial

end

-- ==== EHP.ExteriorCoordinate
section
open Polynomial Filter
open scoped Topology

end

-- ==== EHP.ExteriorDiskMultiplier
section
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators

end

-- ==== EHP.ExteriorGerm
section
open Polynomial Filter Metric Asymptotics
open scoped Topology

end

-- ==== EHP.RegularFibers
section
open Polynomial

end

-- ==== EHP.PowerCurves
section
open Polynomial MeasureTheory Filter
open scoped ENNReal Topology

end

-- ==== EHP.LengthFiniteness
section
open Polynomial MeasureTheory Filter
open scoped ENNReal Topology

end

-- ==== EHP.HausdorffDistortion
section
open Polynomial MeasureTheory Filter
open scoped ENNReal NNReal Topology

end

-- ==== EHP.ImageLengthMeasure
section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology

end

-- ==== EHP.ConformalLength
section
open Polynomial MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology

end

-- ==== EHP.CircleLength
section
open MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology

end

-- ==== EHP.PowerLine
section
open Polynomial MeasureTheory Metric
open scoped ENNReal NNReal

end

-- ==== EHP.ExteriorSheets
section
open Polynomial Filter Metric
open scoped Topology

end

-- ==== EHP.ExteriorUnitDisk
section
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators

end

-- ==== EHP.Deformation.MixedDerivatives
section
open Metric Set Filter MeasureTheory Complex
open scoped Topology Real

end

-- ==== EHP.Deformation.Algebra
section
/-!
# Polynomial division underlying the deformation

This module proves only the algebraic assertions. Existence and continuation
of the parameter-dependent polynomial and source flows are separate obligations.
-/

open Polynomial

end

-- ==== EHP.Deformation.Coefficients
section
open Polynomial

end

-- ==== EHP.Deformation.PolynomialFlow
section
open Polynomial Metric

end

-- ==== EHP.Deformation.CoefficientTrajectory
section
open Polynomial

end

-- ==== EHP.Deformation.Quotient
section
open Polynomial

end

-- ==== EHP.Deformation.SourceFlow
section
open Polynomial Metric

end

-- ==== EHP.Deformation.Evaluation
section
open Polynomial Filter
open scoped Topology

end

-- ==== EHP.Deformation.Mobius
section
end

-- ==== EHP.Deformation.LocalLift
section
open Polynomial Metric Filter
open scoped Topology

end

-- ==== EHP.Deformation.CriticalTrajectory
section
open Polynomial Filter
open scoped Topology

end

-- ==== EHP.Deformation.JetAlgebra
section
open Polynomial

end

-- ==== EHP.Deformation.JetTrajectory
section
open Polynomial Filter
open scoped Topology

end

-- ==== EHP.Deformation.CriticalMultiplicity
section
open Polynomial

end

-- ==== EHP.Deformation.CriticalValuesFlow
section
open Polynomial Metric Filter
open scoped Topology

end

-- ==== EHP.Deformation.CriticalResultant
section
open Polynomial

end

-- ==== EHP.Deformation.FlowUniqueness
section
open Polynomial

end

-- ==== EHP.Deformation.CriticalPropagation
section
open Polynomial Metric Filter
open scoped Topology

end

-- ==== EHP.CriticalCompactness
section
open Polynomial Filter
open scoped Topology

namespace EHP

/-- Scaling the source by `s` while preserving the monic leading term. -/
def scaledCoefficients (n : ℕ) (s : ℝ) (a : Fin n → ℂ) : Fin n → ℂ :=
  fun j => (s : ℂ) ^ (n - j.val) * a j

@[simp] theorem scaledCoefficients_zero (n : ℕ) (a : Fin n → ℂ) :
    scaledCoefficients n 0 a = 0 := by
  funext j
  simp [scaledCoefficients, show n - j.val ≠ 0 by omega]

@[simp] theorem scaledCoefficients_one (n : ℕ) (a : Fin n → ℂ) :
    scaledCoefficients n 1 a = a := by
  funext j
  simp [scaledCoefficients]

end EHP
end

-- ==== EHP.Deformation.FlowBounds
section
open Polynomial Metric

end

-- ==== EHP.Deformation.GlobalPolynomialFlow
section
open Polynomial Metric Set

end

-- ==== EHP.Deformation.SourceBound
section
open Polynomial

end

-- ==== EHP.Deformation.GlobalSourceFlow
section
open Polynomial Metric Set Filter
open scoped Topology

end

-- ==== EHP.Deformation.SourceInjectivity
section
open Polynomial Metric Set

end

-- ==== EHP.Deformation.SourceNeighborhood
section
open Polynomial Metric Set

end

-- ==== EHP.Deformation.Dependence
section
open Metric Set

namespace EHP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

variable [CompleteSpace E] [ProperSpace E]

end EHP
end

-- ==== EHP.Deformation.SourceContinuity
section
open Polynomial Metric Set
open scoped NNReal

end

-- ==== EHP.Deformation.SourceBounds
section
open Polynomial Metric Set

end

-- ==== EHP.Deformation.AnalyticLift
section
open Polynomial Metric Set Filter
open scoped Topology NNReal

end

-- ==== EHP.Deformation.UnivalentSource
section
open Polynomial Metric Set

end

-- ==== EHP.Deformation.FiberCoverage
section
open Polynomial Metric Set

end

-- ==== EHP.Deformation.SourceDerivative
section
open Polynomial Metric Set Filter
open scoped Topology NNReal

end

-- ==== EHP.Deformation.Jacobian
section
open Polynomial Metric Set Filter
open scoped Topology

end

-- ==== EHP.Deformation.SquareRoot
section
open Polynomial Metric Set Filter
open scoped Topology

end

-- ==== EHP.ExteriorJacobian
section
open Polynomial Complex Filter Metric Set
open scoped Topology

namespace EHP

/-- The derivative of the inverse map, expressed in the reciprocal
coordinate, extends holomorphically across the origin. -/
def exteriorJacobian (g : ℂ → ℂ) (t : ℂ) : ℂ := g t - t * deriv g t

end EHP
end

-- ==== EHP.ExteriorGermVariation
section
open Complex Filter Metric Set
open scoped Topology

namespace EHP

theorem unit_disk_mul_mem {a t : ℂ} (ha : ‖a‖≤1) (ht : t∈ball (0:ℂ) 1) :
    a*t∈ball (0:ℂ) 1 := by
  rw [mem_ball, dist_zero_right] at ht ⊢
  rw [norm_mul]
  simpa only [one_mul] using mul_lt_mul' ha ht (norm_nonneg _) (by norm_num : (0:ℝ)<1)

theorem iteratedDeriv_unit_disk_dilation (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (ball (0:ℂ) 1)) (a : ℂ) (ha : ‖a‖≤1) (j : ℕ) :
    iteratedDeriv j (fun t => f (a*t)) 0 = a^j * iteratedDeriv j f 0 := by
  have h0 : (0:ℂ)∈ball 0 1 := mem_ball_self zero_lt_one
  have hdiff : ContDiffOn ℂ j f (ball (0:ℂ) 1) :=
    fun t ht => (hf t ht).contDiffAt.contDiffWithinAt
  have hh := iteratedDerivWithin_comp_const_smul h0 isOpen_ball.uniqueDiffOn hdiff a
    (fun _ ht => unit_disk_mul_mem ha ht)
  rw [mul_zero, iteratedDerivWithin_of_isOpen isOpen_ball h0,
    iteratedDerivWithin_of_isOpen isOpen_ball h0] at hh
  exact hh

/-- If two normalized inverse multipliers first differ by t^n K(t), this
determines the nth coefficient of their derivative square roots. -/
theorem exterior_sqrt_coefficient_of_contact (n : ℕ) (hn : 0<n)
    (g k H J K : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) (hk : AnalyticAt ℂ k 0)
    (hH : AnalyticAt ℂ H 0) (hJ : AnalyticAt ℂ J 0) (hK : AnalyticAt ℂ K 0)
    (hH0 : H 0=1) (hJ0 : J 0=1)
    (hsH : (fun t => H t^2) =ᶠ[𝓝 0] exteriorJacobian g)
    (hsJ : (fun t => J t^2) =ᶠ[𝓝 0] exteriorJacobian k)
    (he : (fun t => g t-k t) =ᶠ[𝓝 0] (fun t => t^n*K t)) :
    iteratedDeriv n H 0/(n.factorial:ℂ) - iteratedDeriv n J 0/(n.factorial:ℂ) =
      (1-(n:ℂ))*K 0/2 := by
  let L : ℂ → ℂ := fun t => ((1-(n:ℂ))*K t-t*deriv K t)/(H t+J t)
  have hden : H 0+J 0≠0 := by rw [hH0,hJ0]; norm_num
  have hL : AnalyticAt ℂ L 0 :=
    ((analyticAt_const.mul hK).sub (analyticAt_id.mul hK.deriv)).div (hH.add hJ) hden
  have hnear : ∀ᶠ t in 𝓝 0, H t+J t≠0 := (hH.add hJ).continuousAt.eventually_ne hden
  have hLid : (fun t => H t-J t) =ᶠ[𝓝 0] (fun t => t^n*L t) := by
    filter_upwards [he, he.deriv, hsH, hsJ, hnear, hg.eventually_analyticAt,
      hk.eventually_analyticAt, hK.eventually_analyticAt] with t hval hd hsq₁ hsq₂ hd₀ hgt hkt hKt
    have hd₁ := (hgt.differentiableAt.hasDerivAt.sub hkt.differentiableAt.hasDerivAt).deriv
    have hd₂ := (((hasDerivAt_id t).pow n).mul hKt.differentiableAt.hasDerivAt).deriv
    change deriv (fun w => g w-k w) t = deriv (fun w => w^n*K w) t at hd
    change deriv (fun w => g w-k w) t = deriv g t-deriv k t at hd₁
    rw [hd₁] at hd
    change deriv (fun w : ℂ => w^n*K w) t = _ at hd₂
    rw [hd₂] at hd
    simp only [Pi.pow_apply,id_eq, mul_one] at hd
    have hpower : t*t^(n-1)=t^n := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      simp [pow_succ,mul_comm]
    dsimp only [exteriorJacobian] at hsq₁ hsq₂
    dsimp only [L]
    rw [← mul_div_assoc, eq_div_iff hd₀]
    calc
      (H t-J t)*(H t+J t) = H t^2-J t^2 := by ring
      _ = (g t-k t)-t*(deriv g t-deriv k t) := by rw [hsq₁,hsq₂]; ring
      _ = t^n*((1-(n:ℂ))*K t-t*deriv K t) := by
        rw [hval,hd]
        linear_combination -(n:ℂ)*K t*hpower
  have hc := congrArg (PowerSeries.coeff n) (analyticTaylorSeries_congr _ _ hLid)
  rw [analyticTaylorSeries_sub H J hH hJ, map_sub,
    analyticTaylorSeries_mul (fun t : ℂ => t^n) L (analyticAt_id.pow n) hL,
    analyticTaylorSeries_pow (fun t : ℂ => t) analyticAt_id n, analyticTaylorSeries_id] at hc
  have hx := PowerSeries.coeff_X_pow_mul (analyticTaylorSeries L) n 0
  simp only [zero_add, analyticTaylorSeries_coeff_zero] at hx
  rw [hx] at hc
  simpa only [analyticTaylorSeries_coeff, L, zero_mul, sub_zero, hH0,hJ0,
    show (1:ℂ)+1=2 by norm_num] using hc

end EHP
end

-- ==== EHP.ExteriorMultiplierNormalization
section
open Polynomial Complex Filter Metric Set Asymptotics
open scoped Topology BigOperators

namespace EHP

theorem homogenizedPolynomial_partial_y_origin (p : ℂ[X]) (hp : p.Monic) :
    bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) 0 1 = p.natDegree := by
  rw [homogenizedPolynomial_partial_y, scaleRoots_zero, hp.leadingCoeff, one_smul,
    derivative_X_pow]
  simp

end EHP
end

-- ==== EHP.AffineExteriorCoefficient
section
open Complex Polynomial Filter Metric Set
open scoped Topology

namespace EHP

/-- The change in the nth inverse coefficient under target translation
and scaling. The square roots are normalized by their value at zero. -/
theorem affine_exterior_nth_coefficient (n : ℕ) (hn : 0<n)
    (p q : ℂ[X]) (hp : p.Monic) (hdp : p.natDegree=n) (hdq : q.natDegree=n)
    (a c : ℂ) (ha : a≠0) (has : ‖a‖≤1)
    (hq : ∀ z, q.eval z=(a^n)⁻¹*(p.eval (a*z)-c))
    (g H gq Hq : ℂ → ℂ)
    (hg0 : g 0=1) (hga : AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg : ∀ t∈ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (hH0 : H 0=1) (hHa : AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH : ∀ t∈ball (0:ℂ) 1, H t^2=exteriorJacobian g t)
    (hgq0 : gq 0=1) (hgqa : AnalyticOnNhd ℂ gq (ball (0:ℂ) 1))
    (hgq : ∀ t∈ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial q) t (gq t)=1)
    (hHq0 : Hq 0=1) (hHqa : AnalyticOnNhd ℂ Hq (ball (0:ℂ) 1))
    (hHq : ∀ t∈ball (0:ℂ) 1, Hq t^2=exteriorJacobian gq t) :
    iteratedDeriv n H 0/(n.factorial:ℂ) =
      ((1-(n:ℂ)⁻¹)/2)*c+a^n*(iteratedDeriv n Hq 0/(n.factorial:ℂ)) := by
  let k : ℂ → ℂ := fun t => gq (a*t)
  let J : ℂ → ℂ := fun t => Hq (a*t)
  have h0 : (0:ℂ)∈ball 0 1 := mem_ball_self zero_lt_one
  have hk0 : k 0=1 := by simp [k,hgq0]
  have hJ0 : J 0=1 := by simp [J,hHq0]
  have hka : AnalyticAt ℂ k 0 :=
    (hgqa _ (unit_disk_mul_mem has h0)).comp (analyticAt_const.mul analyticAt_id)
  have hJa : AnalyticAt ℂ J 0 :=
    (hHqa _ (unit_disk_mul_mem has h0)).comp (analyticAt_const.mul analyticAt_id)
  have hkp (t : ℂ) (ht : t∈ball 0 1) :
      bivariateEval (homogenizedPolynomial p) t (k t)=1+c*t^n := by
    by_cases ht₀ : t=0
    · simp [ht₀,hk0,homogenizedPolynomial_eval_zero p hp,hn.ne']
    have e := hgq (a*t) (unit_disk_mul_mem has ht)
    rw [homogenizedPolynomial_eval_nonzero _ _ _ (mul_ne_zero ha ht₀),hdq,hq,mul_pow] at e
    have e' : a*(gq (a*t)/(a*t))=k t/t := by dsimp only [k]; field_simp
    rw [e'] at e
    have he : t^n*(p.eval (k t/t)-c)=1 := by
      calc
        _ = (a^n*t^n)*((a^n)⁻¹*(p.eval (k t/t)-c)) := by field_simp
        _ = 1 := e
    rw [homogenizedPolynomial_eval_nonzero _ _ _ ht₀,hdp]
    linear_combination he
  have hsJ : (fun t => J t^2) =ᶠ[𝓝 0] exteriorJacobian k := by
    filter_upwards [isOpen_ball.mem_nhds h0] with t ht
    have hqt := hHq (a*t) (unit_disk_mul_mem has ht)
    have hder : deriv k t=deriv gq (a*t)*a := by
      simpa only [k,Function.comp_def,id_eq,mul_one] using
        ((hgqa _ (unit_disk_mul_mem has ht)).differentiableAt.hasDerivAt.comp t
          ((hasDerivAt_id t).const_mul a)).deriv
    change Hq (a*t)^2=k t-t*deriv k t
    rw [hqt,exteriorJacobian,hder]
    dsimp only [k]
    ring
  obtain ⟨D,hDa,hD0,hD⟩ := bivariate_analytic_divided_difference (homogenizedPolynomial p)
    g k (hga 0 h0) hka (hg0.trans hk0.symm)
  rw [hg0,homogenizedPolynomial_partial_y_origin p hp,hdp] at hD0
  have hn₀ : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
  have hD₀ : D 0≠0 := hD0 ▸ hn₀
  let K : ℂ → ℂ := fun t => -c/D t
  have hKa : AnalyticAt ℂ K 0 := analyticAt_const.div hDa hD₀
  have he : (fun t => g t-k t) =ᶠ[𝓝 0] (fun t => t^n*K t) := by
    filter_upwards [isOpen_ball.mem_nhds h0,hDa.continuousAt.eventually_ne hD₀] with t ht hdt
    have hsub := hD t
    rw [hg t ht,hkp t ht] at hsub
    dsimp only [K]
    rw [←mul_div_assoc,eq_div_iff hdt]
    linear_combination -hsub
  have hc := exterior_sqrt_coefficient_of_contact n hn g k H J K
    (hga 0 h0) hka (hHa 0 h0) hJa hKa hH0 hJ0
    (Filter.mem_of_superset (isOpen_ball.mem_nhds h0) hH) hsJ he
  dsimp only [J,K] at hc
  rw [iteratedDeriv_unit_disk_dilation Hq hHqa a has n,hD0] at hc
  have hfac : (1-(n:ℂ))*(-c/(n:ℂ))/2=((1-(n:ℂ)⁻¹)/2)*c := by field_simp; ring
  rw [hfac] at hc
  linear_combination hc

end EHP
end

end

namespace EHP
open Polynomial

theorem bivariateEval_homogenized_sum8 (p : ℂ[X]) (hd : p.natDegree = 8) (t y : ℂ) :
    bivariateEval (homogenizedPolynomial p) t y =
      ∑ k ∈ Finset.range (8+1), p.coeff k * t^(8-k) * y^k := by
  simp only [homogenizedPolynomial, bivariateEval, map_sum, map_mul, map_pow,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← hd]
  apply Finset.sum_subset
  · intro k hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_ne_zero (mem_support_iff.mp hk)))
  · intro k hk hnk
    rw [notMem_support_iff.mp hnk, zero_mul, zero_mul]

end EHP

open Polynomial
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro p q hp hd hdq a c ha has hq g H gq Hq hg0 hga hg hH0 hHa hH hgq0 hgqa hgq hHq0 hHqa hHq
  have h := EHP.affine_exterior_nth_coefficient 8 (by decide) p q hp hd hdq a c ha has hq
    g H gq Hq hg0 hga
    (fun t ht => by rw [EHP.bivariateEval_homogenized_sum8 p hd]; exact hg t ht)
    hH0 hHa hH hgq0 hgqa
    (fun t ht => by rw [EHP.bivariateEval_homogenized_sum8 q hdq]; exact hgq t ht)
    hHq0 hHqa hHq
  simpa only [Nat.cast_ofNat] using h
