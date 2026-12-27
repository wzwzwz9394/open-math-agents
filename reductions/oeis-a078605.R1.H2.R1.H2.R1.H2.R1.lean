import OMAReductions.R_oeis_a078605_R1_H2_R1_H2_R1
import Mathlib

/-!
# Two raw growth ratios in a common square-summable neighborhood
Credit: @Zihanbubu. Walk definitions by @saladasa.
Sources: https://oeis.org/A078605 and https://oeis.org/A078717.

Compare the raw counts and the raw totals of squared endpoint
displacements separately, with the count growth limit as reference.
Only H2 involves the unweighted growth law alone. H3 tests the
weighted coefficients against that same canonical scale. Both are
open estimates. The scalar bound H1 and an eventual comparison
then control the normalized series. The quotient identity is valid
also for zero entries under Lean's totalized division.
-/

namespace OMA.R_oeis_a078605_R1_H2_R1_H2_R1_H2_R1
open Filter Finset OMA.S_oeis_a078605
open scoped Topology

def H1 : Prop :=
  ∀ a b c : ℝ, 0 < c → c/2 ≤ b →
    (a/b - 1)^2 ≤ 8/c^2 * ((a-c)^2 + (b-c)^2)

def H2 : Prop :=
  let B := fun n : ℕ => ((walks (n+2)).card : ℝ) / (walks n).card
  let c := limUnder atTop B
  0 < c ∧ Tendsto B atTop (𝓝 c) ∧ Summable (fun n => (B n - c)^2)

def H3 : Prop :=
  let c := limUnder atTop (fun n : ℕ => ((walks (n+2)).card : ℝ) / (walks n).card)
  Summable (fun n : ℕ =>
    ((totalSquaredDisplacement (n+2) : ℝ) / totalSquaredDisplacement n - c)^2)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a078605_R1_H2_R1_H2_R1.H2 := by
  intro h g w
  let B := fun n : ℕ => ((walks (n+2)).card : ℝ) / (walks n).card
  let A := fun n : ℕ => (totalSquaredDisplacement (n+2) : ℝ) / totalSquaredDisplacement n
  let c := limUnder atTop B
  change 0 < c ∧ Tendsto B atTop (𝓝 c) ∧ Summable (fun n => (B n-c)^2) at g
  change Summable (fun n => (A n-c)^2) at w
  obtain ⟨hc,ht,hs⟩ := g
  refine Summable.of_norm_bounded_eventually_nat ((w.add hs).mul_left (8/c^2)) ?_
  filter_upwards [ht.eventually (Ioi_mem_nhds (show c/2 < c by linarith))] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), div_div_div_comm]
  exact h _ _ _ hc (le_of_lt hn)

end OMA.R_oeis_a078605_R1_H2_R1_H2_R1_H2_R1
