import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic

/-!
Source: https://mathoverflow.net/questions/145356

Use the corrected order-32 census, with one observation per simple perfect
squared square. The candidate discrete Gaussian on 0,...,32 has successive
weight ratios (5/2)(17/20)^k, so its log mass is a concave quadratic in k.
The integer weights multiply those masses by a common denominator. The
maximum cumulative probability error is between 0.016 and 0.0164: the
upper bound covers every threshold and the lower bound uses threshold 5.
The last inequality compares the observed variance to the variance of any
sum of 32 independent Bernoulli indicators having the observed mean, even
when their individual success probabilities differ. These are finite-order
statements about the reported census.
-/
namespace OMA.S_mo_145356
open Finset

def freq : List ℕ := [814,2018,5997,12068,17515,20987,22289,20652,16516,11689,
  7290,3731,1678,650,209,43,12,2,1]
def weight (k : ℕ) : ℕ :=
  let t := k*(k-1)/2
  5^k * 2^(32-k) * 17^t * 20^(496-t)
def weights := (List.range 33).map weight

def moment (r : ℕ) : ℕ :=
  ((List.range 33).map fun k => k^r * freq[k]?.getD 0).sum
noncomputable def mean : ℝ := (moment 1 : ℝ) / moment 0
noncomputable def variance : ℝ := (moment 2 : ℝ) / moment 0 - mean^2

def Fits (k : ℕ) : Prop :=
  let observed := (freq.take (k+1)).sum * weights.sum
  let fitted := (weights.take (k+1)).sum * freq.sum
  2500 * max observed fitted ≤ 2500 * min observed fitted + 41 * freq.sum * weights.sum

def FitLowerBound : Prop :=
  let observed := (freq.take 6).sum * weights.sum
  let fitted := (weights.take 6).sum * freq.sum
  250 * min observed fitted + 4 * freq.sum * weights.sum < 250 * max observed fitted

theorem main : freq.sum = 144161 ∧ 0 < weights.sum ∧
    (∀ k : Fin 33, Fits k.val) ∧
    FitLowerBound ∧
    (∀ k : Fin 32, 2*20^k.val*weight (k.val+1) = 5*17^k.val*weight k.val) ∧
    ∀ p : Fin 32 → ℝ, (∑ i, p i) = mean →
      (∑ i, p i * (1-p i)) + 1 < variance := by
  sorry
end OMA.S_mo_145356
