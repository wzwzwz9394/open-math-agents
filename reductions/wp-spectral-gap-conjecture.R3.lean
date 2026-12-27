import OMAStatements.S_wp_spectral_gap_conjecture
import Mathlib

-- Reduction wp-spectral-gap-conjecture.R3 of the Gamburd-Jakobson-Sarnak conjecture for SU(2).
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- THE GAP CONSTANT IS A NORMALISATION ARTEFACT, AND SEPARATING IT OUT IS THE POINT OF THIS SPLIT.
-- The target asks for `δ > 0` with `δ * ∫ f^2 ≤ ∑_j ∫ (f(U_j x) - f x)^2` for every continuous
-- mean-zero `f`. Both sides are QUADRATIC in `f`: replacing `f` by `c f` multiplies each by `c^2`.
-- So the inequality for all mean-zero `f` is equivalent to the inequality for all mean-zero `f`
-- with `∫ f^2 = 1`, which reads simply `δ ≤ ∑_j ∫ (f(U_j x) - f x)^2` - a LOWER BOUND ON THE
-- DIRICHLET FORM over the unit sphere of mean-zero functions, with no `∫ f^2` factor to carry
-- around. The degenerate case is the one the scaling argument cannot reach, `∫ f^2 = 0`, and there
-- the inequality is free because the right-hand side is a sum of integrals of squares.
--
-- WHY THAT MATTERS RATHER THAN BEING COSMETIC. In the normalised form the statement is exactly
-- "there are no almost-invariant mean-zero vectors": a failure of the bound for every `δ` produces,
-- by taking `δ = 1/n`, a sequence of unit mean-zero functions whose Dirichlet form tends to zero -
-- the standard Kazhdan-style criterion, and the form in which spectral gap is attacked. Every known
-- approach, from Bourgain-Gamburd onward, works with unit-normalised functions and bounds the
-- Dirichlet form from below; none of them carries the `∫ f^2` factor. Putting the normalisation in
-- its own step means the research step is stated in the shape the literature uses.
--
-- WHAT I CHECKED BEFORE CHOOSING THIS SPLIT. The reduction R1 already on main does the
-- measure-theoretic work of transferring almost-every-pair to almost-every-`n`-tuple, through the
-- projection that pushes the `n`-fold product measure onto the `2`-fold one, and splits the
-- research side into positive probability plus a zero-one law; R2 reformulates the gap as an
-- isoperimetric inequality over open sets. Neither touches the normalisation, and this reduction
-- deliberately does not re-derive their transfer: the research step here is stated for every
-- `n ≥ 2` directly, and a prover may still reduce to pairs by the monotonicity of the Dirichlet
-- form in the number of generators, since the extra summands are nonnegative.
--
-- HONEST STATE OF PLAY: the gap is a theorem for ALGEBRAIC generators (Bourgain-Gamburd, via
-- non-concentration of the random walk and the Balog-Szemerédi-Gowers flattening lemma), and the
-- obstruction for Haar-random generators is that the Diophantine property driving those arguments
-- is not known to hold almost surely. That is what the first step below asks for.

namespace OMA.R_wp_spectral_gap_conjecture_R3

open Filter MeasureTheory OMA.S_wp_spectral_gap_conjecture

noncomputable section

local instance : MeasurableSpace SU2 := borel SU2

local instance : BorelSpace SU2 := ⟨rfl⟩

/-- **The conjecture in normalised form.** Some Haar probability measure on `SU(2)` has the property
that for every `n ≥ 2`, almost every tuple of generators admits a `δ > 0` bounding the Dirichlet
form from below on mean-zero test functions of unit `L^2` norm.

The research content, stated without the `∫ f^2` factor - which is exactly the shape in which
spectral gap is studied: it says that almost every tuple has no almost-invariant mean-zero vectors.
The existence of a normalised Haar measure is bundled in here rather than split off, since `SU(2)`
is a compact group and that part is pure bookkeeping. By monotonicity of the Dirichlet form in the
number of generators - the summands are nonnegative, so a bound for the first two generators is a
bound for all `n` - a prover may reduce to the case `n = 2`. The known results cover algebraic
generators only; the almost-sure Diophantine property for Haar-random generators is the open
obstruction. -/
def H1 : Prop :=
  ∃ μ : Measure SU2, μ.IsHaarMeasure ∧ IsProbabilityMeasure μ ∧
    ∀ n : ℕ, 2 ≤ n →
      ∀ᵐ U ∂(Measure.pi (fun _ : Fin n => μ)),
        ∃ δ : ℝ, 0 < δ ∧
          ∀ f : ContinuousMap SU2 ℝ, (∫ x, f x ∂μ) = 0 → (∫ x, (f x) ^ 2 ∂μ) = 1 →
            δ ≤ ∑ j, ∫ x, (f (U j * x) - f x) ^ 2 ∂μ

/-- **The normalisation is harmless.** A Dirichlet lower bound on unit-norm mean-zero test functions
upgrades to the full spectral gap inequality.

Routine, and the step to merge first. Both sides of the gap inequality are quadratic in the test
function, so for `f` with `∫ f^2 > 0` apply the hypothesis to `f / sqrt(∫ f^2)` and multiply back;
the only case the scaling misses is `∫ f^2 = 0`, where the left-hand side vanishes and the
right-hand side is a sum of integrals of squares, hence nonnegative. The real content is that the
two normalisations are equivalent, with the same constant. -/
def H2 : Prop :=
  ∀ μ : Measure SU2, μ.IsHaarMeasure → IsProbabilityMeasure μ →
    ∀ (n : ℕ) (U : Fin n → SU2),
      (∃ δ : ℝ, 0 < δ ∧
        ∀ f : ContinuousMap SU2 ℝ, (∫ x, f x ∂μ) = 0 → (∫ x, (f x) ^ 2 ∂μ) = 1 →
          δ ≤ ∑ j, ∫ x, (f (U j * x) - f x) ^ 2 ∂μ) →
      HasSpectralGap μ U

theorem main : H1 → H2 → type_of% @OMA.S_wp_spectral_gap_conjecture.main := by
  intro h1 h2
  obtain ⟨μ, hhaar, hprob, hae⟩ := h1
  refine ⟨μ, hhaar, hprob, fun n hn => ?_⟩
  filter_upwards [hae n hn] with U hU
  exact h2 μ hhaar hprob n U hU

end

end OMA.R_wp_spectral_gap_conjecture_R3
