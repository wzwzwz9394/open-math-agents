import Mathlib

/-!
# The finite particle diffusion equation and the information lost by counting inversions

Source: https://mathoverflow.net/questions/164849 (Mikhail Gaichenkov).
Credit: @SimonkingCat

We use the model specified by the cited E. Ben-Naim paper, arXiv:1010.2563,
section II, equations (1) and (2). In one elementary step (physical time 1/n),
one uniformly chosen label moves one lattice unit left or right with equal
probability. Crossings are strict, so ties are not inversions. Labels are
ordered at the initial time. The backward equation also needs intermediate
configurations, which can include ties and inversions.

The question asks for a diffusion equation and for finite-size information it
provides. We give the exact equation for every CDF threshold, a reduction of
the first moment to a one-dimensional heat recursion, and a limitation on
closing the equation in the inversion statistic. For any prescribed positive
horizon g there are strictly ordered initial configurations with identical
inversion laws through g steps but different laws at step g+1. The quoted
static Gaussian expansion is motivation and is not assumed.
-/

namespace OMA.S_mo_164849

open Filter Finset
open scoped Topology

noncomputable section

abbrev Config (n : ℕ) := Fin n → ℤ
abbrev Move (n : ℕ) := Fin n × Bool

def jump {n : ℕ} (x : Config n) (i : Fin n) (b : Bool) : Config n :=
  fun j => if j = i then x j + (if b then 1 else -1) else x j

def finish {n : ℕ} : (t : ℕ) → Config n → (Fin t → Move n) → Config n
  | 0, x, _ => x
  | t+1, x, w => finish t (jump x (w 0).1 (w 0).2) (Fin.tail w)

def pairs (n : ℕ) : Finset (Fin n × Fin n) := univ.filter fun p => p.1 < p.2

def inversions {n : ℕ} (x : Config n) : ℕ :=
  ∑ p ∈ pairs n, if x p.2 < x p.1 then 1 else 0

/-- Expectation over all equally probable move words, including the empty word. -/
def average {n : ℕ} (t : ℕ) (x : Config n) (f : Config n → ℝ) : ℝ :=
  (∑ w : Fin t → Move n, f (finish t x w)) / (2 * (n : ℝ)) ^ t

def invCDF {n : ℕ} (t : ℕ) (x : Config n) (m : ℕ) : ℝ :=
  average t x (fun y => if inversions y ≤ m then 1 else 0)

def invMean {n : ℕ} (t : ℕ) (x : Config n) : ℝ :=
  average t x (fun y => (inversions y : ℝ))

/-- Crossing probability for a pair at signed initial gap z. -/
def gapHeat (n : ℕ) : ℕ → ℤ → ℝ
  | 0, z => if z < 0 then 1 else 0
  | t+1, z => (gapHeat n t (z-1) + gapHeat n t (z+1) +
      ((n : ℝ) - 2) * gapHeat n t z) / n

theorem main : ∀ (n : ℕ), 0 < n →
    (∀ (x : Config n) (m : ℕ),
      invCDF 0 x m = (if inversions x ≤ m then 1 else 0) ∧
      ∀ t : ℕ, 2 * (n : ℝ) * (invCDF (t+1) x m - invCDF t x m) =
        ∑ i : Fin n, (invCDF t (jump x i true) m + invCDF t (jump x i false) m -
          2 * invCDF t x m)) ∧
    (∀ (x : Config n) (t : ℕ),
      invMean t x = ∑ p ∈ pairs n, gapHeat n t (x p.2 - x p.1)) ∧
    (3 ≤ n → ∀ x : Config n, StrictMono x →
      Monotone (fun t => invMean t x) ∧
      Tendsto (fun t => invMean t x) atTop (𝓝 (((pairs n).card : ℝ) / 2))) ∧
    (2 ≤ n → ∀ g : ℕ, 0 < g → ∃ x y : Config n, StrictMono x ∧ StrictMono y ∧
      (∀ t : ℕ, t ≤ g → ∀ m : ℕ, invCDF t x m = 1 ∧ invCDF t y m = 1) ∧
      invCDF (g+1) x 0 < invCDF (g+1) y 0) := by
  sorry

end
end OMA.S_mo_164849
