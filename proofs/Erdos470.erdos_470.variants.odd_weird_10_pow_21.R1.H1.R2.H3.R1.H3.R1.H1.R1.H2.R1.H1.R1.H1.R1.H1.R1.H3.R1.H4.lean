import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
/-! The four largest primes force the abundancy index below two. -/

open Finset

-- Multiplying by 1538 avoids any rounding of the geometric series.
private theorem localBound (p : ℕ) (hp : 1539 ≤ p) (e : ℕ) :
    1538 * (∑ k ∈ range (e + 1), p ^ k) + 1 ≤ 1539 * p ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ, pow_succ]
    have h := Nat.mul_le_mul_left (p ^ e) hp
    linarith

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro n r ps hlarge h11 _ _ hr h7 _ h3 h5 _ ho ha _ hc hs
  subst r
  exfalso
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hc
  have hm (t : ℕ) : t ∈ n.primeFactors ↔ t ∈ 3 :: 5 :: 7 :: ps := by
    rw [← hs, Finset.mem_sort]
  let S : Finset ℕ := {3, 5, 7, 11}
  have sub : S ⊆ n.primeFactors := by
    intro p hp
    simp only [S, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> rw [hm] <;> simp [h11.1]
  let U := n.primeFactors \ S
  have cardU : U.card = 4 := by
    unfold U
    rw [card_sdiff_of_subset sub, hc]
    decide
  have hU (p : ℕ) (hp : p ∈ U) : 1539 ≤ p := by
    obtain ⟨hp, hout⟩ := mem_sdiff.mp hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hps := (hm p).mp hp
    simp only [List.mem_cons] at hps
    simp only [S, mem_insert, mem_singleton, not_or] at hout
    have hn2 : p ≠ 2 := by
      rintro rfl
      have hd := Nat.dvd_of_mem_primeFactors hp
      rw [Nat.odd_iff] at ho
      omega
    have hp11 : 11 < p := by
      by_contra! h
      interval_cases p <;> first | omega | norm_num at hp'
    have hl := hlarge p (by rcases hps with rfl | rfl | rfl | h <;> omega) hp11
    by_contra! h
    interval_cases p <;> norm_num at hp'
  let D := fun p => ∑ k ∈ range (n.factorization p + 1), p ^ k
  let V := fun p => p ^ n.factorization p
  have hprod : (∏ p ∈ U, 1538 * D p) ≤ ∏ p ∈ U, 1539 * V p := by
    refine prod_le_prod' fun p hp => ?_
    exact (Nat.le_add_right _ 1).trans (localBound p (hU p hp) _)
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, cardU] at hprod
  have hD : ∏ p ∈ S, D p = 2304 := by
    norm_num [S, D, h3, h5, h7, h11.2, sum_range_succ]
  have hV : ∏ p ∈ S, V p = 1155 := by
    norm_num [S, V, h3, h5, h7, h11.2]
  have hsum := Nat.abundant_iff_sum_divisors.mp ha
  rw [Nat.sum_divisors hn] at hsum
  have hv : n = (∏ p ∈ U, V p) * 1155 := by
    unfold U
    rw [← hV, prod_sdiff sub]
    exact Nat.prod_primeFactors_pow_factorization hn
  change 2 * n < ∏ p ∈ n.primeFactors, D p at hsum
  rw [← prod_sdiff sub, hD] at hsum
  nth_rw 1 [hv] at hsum
  change 2 * ((∏ p ∈ U, V p) * 1155) < (∏ p ∈ U, D p) * 2304 at hsum
  omega
