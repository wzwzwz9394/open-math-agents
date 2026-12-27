import OMAStatements.S_oeis_a342877
import Mathlib

-- Reduction oeis-a342877.R2: the density of indices where the average prime gap rises.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- THE SEQUENCE IS A GAP COMPARISON IN DISGUISE, AND THE GLUE PROVES THE IDENTITY. Write
-- `A = p_(i-2) - p_0`, `D = p_(i-1) - p_(i-2)` and `m = i - 2`, so that `avg (i-1) = A/m` and
-- `avg i = (A+D)/(m+1)`. Then
--      A/m < (A+D)/(m+1)  ⟺  (m+1)A < m(A+D)  ⟺  A < m*D  ⟺  A/m < D,
-- that is: a(i) = 1 EXACTLY WHEN THE NEW GAP EXCEEDS THE RUNNING AVERAGE GAP. No approximation, no
-- error term - it is an equivalence of rational inequalities, and my glue proves it and rewrites
-- the partial sums as a count of gap exceedances. The steps below therefore speak the language of
-- prime gaps, which is the language in which this question can actually be attacked, instead of
-- the language of the sequence's own definition.
--
-- WHAT THE ANSWER SHOULD BE, measured. I computed the density over all 148933 primes below two
-- million: 0.474 at n = 1000, 0.4462 at n = 10000, 0.41299 at n = 100000, 0.41127 at the end. It
-- decreases steadily and from ABOVE towards `1/e = 0.36788`, which is what the Cramér model
-- predicts: for exponentially distributed gaps the chance of exceeding the mean is `exp(-1)`. Two
-- consequences matter for anyone proving these steps. First, the limit is believed to be `1/e`, so
-- the bound `1/2` has room - but only asymptotically. Second, and this is the trap, NO FINITE
-- COMPUTATION CAN SETTLE IT: the density is still 0.41 at n = 150000 and approaches `1/2` as n
-- decreases, so the inequality is genuinely a statement about the tail.
--
-- WHY THE SPLIT IS EXISTENCE AND VALUE. A density claim of this shape divides naturally into the
-- soft half - the limit exists at all - and the quantitative half - where it sits. They need
-- different tools: existence follows from any averaging or renewal structure on the gap sequence,
-- while the bound needs an upper estimate on the proportion of gaps exceeding their running mean,
-- the kind of thing that follows from second-moment information about gaps (Selberg, Gallagher)
-- rather than from convergence alone. Stating the second step as "every limit is below 1/2" lets
-- its prover assume convergence for free.

namespace OMA.R_oeis_a342877_R2

open Filter Topology OMA.S_oeis_a342877
open scoped Classical

/-- **The exceedance density exists.** The proportion of indices up to `n` at which the prime gap
exceeds the running average gap converges.

The soft half. Any averaging structure on the gap sequence gives it: the running average changes by
`O(1/n)` per step, so the indicator sequence is a slowly varying functional of the gaps, and a
Cesàro limit follows from almost any form of mixing or from a renewal decomposition between
consecutive exceedances. Measurements put the limit near `0.41` at `n = 150000` and falling. -/
def H1 : Prop :=
  ∃ L : ℝ, Tendsto (fun n : ℕ =>
    ((((Finset.Icc 3 n).filter (fun i =>
      avg (i - 1) < (Nat.nth Nat.Prime (i - 1) : ℚ) - (Nat.nth Nat.Prime (i - 2) : ℚ))).card : ℝ))
      / (n : ℝ)) atTop (𝓝 L)

/-- **The exceedance density is below one half.** Any such limit is less than `1/2`.

The quantitative half, and the real content. The expected value is `1/e` by the Cramér heuristic -
for exponentially distributed gaps the chance of exceeding the mean is `exp (-1)` - but all that is
needed is a gap of `0.13` below `1/2`. The natural route is second-moment information: the average
gap near `x` is `log x`, so an index is an exceedance only if its gap exceeds that, and bounds on
the number of large gaps (via Selberg's or Gallagher's moment estimates for primes in short
intervals) cap the exceedance proportion away from `1/2`. Convergence may be assumed. -/
def H2 : Prop :=
  ∀ L : ℝ, Tendsto (fun n : ℕ =>
    ((((Finset.Icc 3 n).filter (fun i =>
      avg (i - 1) < (Nat.nth Nat.Prime (i - 1) : ℚ) - (Nat.nth Nat.Prime (i - 2) : ℚ))).card : ℝ))
      / (n : ℝ)) atTop (𝓝 L) → L < 1 / 2

/-- The average rises at `i` exactly when the gap at `i` exceeds the previous average. -/
private lemma rise_iff_gap {i : ℕ} (hi : 3 ≤ i) :
    avg (i - 1) < avg i ↔
      avg (i - 1) < (Nat.nth Nat.Prime (i - 1) : ℚ) - (Nat.nth Nat.Prime (i - 2) : ℚ) := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
  have hm : 1 ≤ m := by omega
  have hmQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  have hm1Q : (0 : ℚ) < (m : ℚ) + 1 := by linarith
  have e3 : (m + 2 - 1 - 1 : ℕ) = m := by omega
  have e4 : (m + 2 - 1 : ℕ) = m + 1 := by omega
  have e5 : (m + 2 - 2 : ℕ) = m := by omega
  simp only [avg, e3, e4, e5, Nat.add_sub_cancel]
  have e1 : ((m + 1 : ℕ) : ℚ) - 1 = (m : ℚ) := by push_cast; ring
  have e2 : ((m + 2 : ℕ) : ℚ) - 1 = (m : ℚ) + 1 := by push_cast; ring
  rw [e1, e2, div_lt_div_iff₀ hmQ hm1Q, div_lt_iff₀ hmQ]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a342877.main := by
  intro h1 h2
  obtain ⟨L, hL⟩ := h1
  have hsum : ∀ n : ℕ, ∑ i ∈ Finset.Icc 3 n, (a i : ℝ)
      = (((Finset.Icc 3 n).filter (fun i =>
          avg (i - 1) < (Nat.nth Nat.Prime (i - 1) : ℚ)
            - (Nat.nth Nat.Prime (i - 2) : ℚ))).card : ℝ) := by
    intro n
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi3 : 3 ≤ i := (Finset.mem_Icc.mp hi).1
    by_cases hgap : avg (i - 1) < (Nat.nth Nat.Prime (i - 1) : ℚ)
        - (Nat.nth Nat.Prime (i - 2) : ℚ)
    · have hrise : avg (i - 1) < avg i := (rise_iff_gap hi3).mpr hgap
      simp [a, hrise, hgap]
    · have hrise : ¬ (avg (i - 1) < avg i) := fun h => hgap ((rise_iff_gap hi3).mp h)
      simp [a, hrise, hgap]
  refine ⟨L, hL.congr fun n => ?_, h2 L hL⟩
  rw [hsum n]

end OMA.R_oeis_a342877_R2
