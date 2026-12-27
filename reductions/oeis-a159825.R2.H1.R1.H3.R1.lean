import OMAReductions.R_oeis_a159825_R2_H1_R1
import Mathlib

/-!
# Two moment tests on blocks of rational approximants
Credit: @Zihanbubu. Source: https://oeis.org/A159825.
This continues the irrationality branch of @teamwong111's R2.

For a fractional part x, the quadratic x - x^2 lies below the
distance to every integer. Its average is accessible via two
power sums. The thresholds leave slack around 1/2 and 1/3,
the benchmarks for uniform fractional parts. No distribution
law is invoked. Both arithmetic estimates remain open.
-/

namespace OMA.R_oeis_a159825_R2_H1_R1_H3_R1
open Filter Finset OMA.S_oeis_a159825
open scoped Topology

def H1 : Prop :=
  let P := fun (n : ℕ) (x : ℚ) => ∑ j ∈ range (2*n+1), x^j / (j.factorial : ℚ)
  let x := fun n : ℕ => Int.fract ((n.factorial : ℚ) * P n (P n (P n 1)))
  ∀ N : ℕ, ∃ n ≥ N, 49/100 * (n:ℚ) ≤ ∑ i ∈ Ico n (2*n), x i

def H2 : Prop :=
  let P := fun (n : ℕ) (x : ℚ) => ∑ j ∈ range (2*n+1), x^j / (j.factorial : ℚ)
  let x := fun n : ℕ => Int.fract ((n.factorial : ℚ) * P n (P n (P n 1)))
  ∀ᶠ n : ℕ in atTop, (∑ i ∈ Ico n (2*n), (x i)^2) ≤ 7/20 * (n:ℚ)

lemma minorant (q : ℚ) (z : ℤ) : Int.fract q - (Int.fract q)^2 ≤ |q - z| := by
  rcases le_or_gt z ⌊q⌋ with h | h
  · have lo : (z:ℚ) ≤ ⌊q⌋ := by exact_mod_cast h
    have t := sq_nonneg (Int.fract q)
    unfold Int.fract at t ⊢
    linarith only [lo, t, le_abs_self (q-z)]
  · have up : (⌊q⌋:ℚ) + 1 ≤ z := by exact_mod_cast (show ⌊q⌋+1 ≤ z by omega)
    have t := sq_nonneg (1 - Int.fract q)
    unfold Int.fract at t ⊢
    linarith only [up, t, neg_le_abs (q-z)]

theorem main : H1 → H2 → OMA.R_oeis_a159825_R2_H1_R1.H3 := by
  intro h1 h2 N
  let P := fun (n : ℕ) (x : ℚ) => ∑ j ∈ range (2*n+1), x^j / (j.factorial : ℚ)
  let x := fun n : ℕ => Int.fract ((n.factorial : ℚ) * P n (P n (P n 1)))
  obtain ⟨M, hM⟩ := eventually_atTop.1 h2
  obtain ⟨n, hn, hs⟩ := h1 (max (max N M) 1)
  have ht : (∑ i ∈ Ico n (2*n), (x i)^2) ≤ 7/20 * (n:ℚ) := hM n (by omega)
  change 49/100 * (n:ℚ) ≤ ∑ i ∈ Ico n (2*n), x i at hs
  have hit : ∃ i ∈ Ico n (2*n), 1/8 ≤ x i - (x i)^2 := by
    by_contra! bad
    have small := sum_le_sum fun i hi => (bad i hi).le
    rw [sum_sub_distrib, sum_const, Nat.card_Ico, show 2*n-n = n by omega, nsmul_eq_mul] at small
    have pos : (0:ℚ) < n := by exact_mod_cast (show 0 < n by omega)
    linarith only [hs, ht, small, pos]
  obtain ⟨i, hi, e⟩ := hit
  exact ⟨i, le_trans (by omega : N ≤ n) (mem_Ico.mp hi).1, fun z => e.trans (minorant _ z)⟩

end OMA.R_oeis_a159825_R2_H1_R1_H3_R1
