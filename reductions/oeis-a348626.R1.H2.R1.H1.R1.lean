import OMAReductions.R_oeis_a348626_R1_H2_R1
import Mathlib

/-!
# A triangular Fourier test for exponentially close rounding
Credit: @Zihanbubu. Source: https://oeis.org/A348626.
Use the upper crossing inequality of @jh005479-sudo in R1.

The square packet of modes 0 through n is nonnegative at any
phase. Below the exponential threshold, all its differences have
cosine at least one half. After cubic normalization this pays
for a harmonic hit. We reverse the order in the finite triangle:
H2 asks for summable one-sided bounds on oscillatory tails indexed
by pairs of modes, without any exceptional-set cutoffs. Individual
absolute bounds of order (1+max(i,j))^(-2) alone would not suffice.
-/

namespace OMA.R_oeis_a348626_R1_H2_R1_H1_R1
open Filter Finset OMA.S_oeis_a348626
open scoped Topology

def H1 : Prop :=
  ∀ (x : ℝ) (n N : ℕ), 0 ≤ x → n < N →
    (if x < 6 * Real.exp (-(n : ℝ)) then 1 / ((n : ℝ)+1) else 0) ≤
    ∑ p ∈ range N ×ˢ range N, if p.1 ≤ n ∧ p.2 ≤ n then
      2 * Real.cos (((p.1:ℝ) - p.2) * x / 12) / ((n:ℝ)+1)^3 else 0

def H2 : Prop :=
  let δ := fun n : ℕ => (a (n+1) : ℝ) - Real.sqrt (1 / (1 - ((st n).1 : ℝ)))
  ∃ B : ℕ × ℕ → ℝ, (∀ p, 0 ≤ B p) ∧ Summable B ∧
    ∀ (p : ℕ × ℕ) (N : ℕ), (∑ n ∈ range N, if p.1 ≤ n ∧ p.2 ≤ n then
      2 * Real.cos (((p.1:ℝ) - p.2) * δ n / 12) / ((n:ℝ)+1)^3 else 0) ≤ B p

theorem main : H1 → H2 → OMA.R_oeis_a348626_R1_H2_R1.H1 := by
  intro packet hb
  obtain ⟨B,pos,sb,ub⟩ := hb
  let δ := fun n : ℕ => (a (n+1) : ℝ) - Real.sqrt (1 / (1 - ((st n).1 : ℝ)))
  let K := fun (n : ℕ) (p : ℕ × ℕ) => if p.1 ≤ n ∧ p.2 ≤ n then
    2 * Real.cos (((p.1:ℝ) - p.2) * δ n / 12) / ((n:ℝ)+1)^3 else 0
  have lower (n : ℕ) : 0 ≤ δ n := by
    let g : ℝ := 1 - ((st n).1 : ℝ)
    let A : ℝ := a (n+1)
    have hlo : 1 < g*A^2 := (ParallelA348626.remainder_bounds n).2.2.1
    have hg : 0 < g := pos_of_mul_pos_left (lt_trans zero_lt_one hlo) (sq_nonneg A)
    change 0 ≤ A - Real.sqrt (1/g)
    exact sub_nonneg.mpr ((Real.sqrt_le_iff).mpr
      ⟨Nat.cast_nonneg _,(div_le_iff₀ hg).mpr (by linarith)⟩)
  change Summable (fun n => if δ n < 6 * Real.exp (-(n : ℝ)) then 1 / ((n : ℝ)+1) else 0)
  apply summable_of_sum_range_le (c := ∑' p, B p) (by intro n; split <;> positivity)
  intro N
  let R := range N ×ˢ range N
  calc
    _ ≤ ∑ n ∈ range N, ∑ p ∈ R, K n p :=
      sum_le_sum fun n hn => packet _ n N (lower n) (mem_range.mp hn)
    _ = ∑ p ∈ R, ∑ n ∈ range N, K n p := sum_comm
    _ ≤ ∑ p ∈ R, B p := sum_le_sum fun p _ => ub p N
    _ ≤ ∑' p, B p := sb.sum_le_tsum _ (fun p _ => pos p)

end OMA.R_oeis_a348626_R1_H2_R1_H1_R1
