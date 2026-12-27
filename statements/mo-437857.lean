import Mathlib

/-!
# The shells of Bacher's prime series

Source: https://mathoverflow.net/questions/437857 (Roland Bacher)
Credit: @asternberg

The source asks for an explanation of the ring structure without specifying
a conjectural law for the radii. The following gives finite radial counts,
a two-term location estimate, and two limiting statements. Use the original
pₙ−n exponents throughout. Term i in zero-based Lean indexing has n=i+1.

At radius r, the largest of the weights changes when the affine functions
(pₙ−n) log r − log(n!) cross. Wherever one term outweighs all others
together the circle has no roots, and its exact interior count is the
exponent of that term. Thus two such radii delimit a shell of known size.
When two distinct terms dominate, the equation in z for that shell is
close to z^gap = −(j+1)!/(i+1)!, with a bound from the remaining weights.
This gives both radial and angular information. We include unconditional
counts for the 250-term truncation in the question.

Inside the convergence disk the counts eventually stabilize on every
circle avoiding zeros of the infinite series. Globally the average
absolute log-radius error from the limiting circle |z| = e goes to zero.
To exclude the common zero at zero and take e as unit radius we use the
polynomial Q with trunc N z = z Q(z/e). Roots are counted with
multiplicity. The assertions allow exceptional roots and do not require
every pair of terms to predict an isolated ring.
-/

namespace OMA.S_mo_437857
open Filter Topology
noncomputable section

def power (i : ℕ) := Nat.nth Nat.Prime i - (i+1)
def term (i : ℕ) (z : ℂ) := z ^ power i / ((i+1).factorial : ℂ)
def weight (i : ℕ) (r : ℝ) := r ^ power i / ((i+1).factorial : ℝ)
def trunc (N : ℕ) (z : ℂ) := ∑ i ∈ Finset.range N, term i z
def series (z : ℂ) := ∑' i, term i z
def zeros (f : ℂ → ℂ) (r : ℝ) : ℕ :=
  ∑ᶠ z, if ‖z‖ < r then (analyticOrderAt f z).toNat else 0
def scaled (N : ℕ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range N, Polynomial.monomial (power i - 1)
    ((Real.exp (power i - 1 : ℕ) : ℂ) / ((i+1).factorial : ℂ))

def deviation (N : ℕ) : ℝ :=
  (((scaled N).roots).map (fun z => |Real.log ‖z‖|)).sum / (scaled N).natDegree

theorem main :
    (∀ N i : ℕ, i < N → ∀ r : ℝ, 0 < r →
      (∑ j ∈ (Finset.range N).erase i, weight j r) < weight i r →
      (∀ z : ℂ, ‖z‖ = r → trunc N z ≠ 0) ∧ zeros (trunc N) r = power i) ∧
    (∀ N i j : ℕ, i < j → j < N → ∀ z : ℂ, z ≠ 0 → trunc N z = 0 →
      ‖z ^ (power j - power i) + ((j+1).factorial : ℂ) / ((i+1).factorial : ℂ)‖ ≤
        ((j+1).factorial : ℝ) *
        (∑ k ∈ ((Finset.range N).erase i).erase j, weight k ‖z‖) / ‖z‖ ^ power i) ∧
    (zeros (trunc 250) 1 = 1 ∧ zeros (trunc 250) (233/100) = 1199 ∧
      zeros (trunc 250) 4 = 1330 ∧ zeros (trunc 250) 7 = 1333) ∧
    (AnalyticOnNhd ℂ series (Metric.ball 0 (Real.exp 1)) ∧
      ∀ r : ℝ, 0 < r → r < Real.exp 1 → (∀ z : ℂ, ‖z‖ = r → series z ≠ 0) →
        ∀ᶠ N : ℕ in atTop, zeros (trunc N) r = zeros series r) ∧
    (∀ (N : ℕ) (z : ℂ), trunc N z = z * (scaled N).eval (z / (Real.exp 1 : ℂ))) ∧
    Tendsto deviation atTop (𝓝 0) := by
  sorry

end
end OMA.S_mo_437857
