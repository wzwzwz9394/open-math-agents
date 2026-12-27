import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H2_R3
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R3.H2.R3.H1`

For every prime `p`, every `n`, and every `j ≥ 1`, Euclidean division of `n` by `p ^ j` gives
`(2 * n) / p ^ j - 2 * (n / p ^ j) = if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0`. Summing over
`j ∈ Icc 1 (Nat.log p (2 * n))` yields the exact equality with the Kummer carry-count cardinality.
-/

open Finset

private lemma carry_indicator {d n : ℕ} (hd : 0 < d) :
    (2 * n) / d - 2 * (n / d) = if d ≤ 2 * (n % d) then 1 else 0 := by
  have := Nat.mod_lt n hd
  have h2 : 2 * n = d * (2 * (n / d)) + 2 * (n % d) := by
    have := Nat.div_add_mod n d
    rw [Nat.mul_left_comm]
    omega
  rw [h2, Nat.mul_add_div hd, Nat.add_sub_cancel_left]
  split_ifs with h
  · exact Nat.div_eq_of_lt_le (by omega) (by omega)
  · exact Nat.div_eq_of_lt (by omega)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H2_R3.H1 := by
  intro p n hp
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (carry_indicator (pow_pos hp.pos j)).symm

