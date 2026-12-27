import OMAReductions.R_EuclidNumbers_euclid_numbers_are_square_free_R1_H2_R1
import Mathlib

/-!
# Half-interval carries for a prime prefix

Let P be the product of the first n primes and r the next prime.
A repeated prime divisor q of P + 1 forces q²r ≤ P + 1. Indeed P has
exactly one factor of two, so the cofactor cannot be one, and its
least prime divisor is outside the prefix.

For each base a the carry in multiplying k by a modulo q is ⌊ak/q⌋.
Pairing k with q-k gives the weight 2⌊ak/q⌋ + 1 - a modulo q.
The first input expresses the single-base Fermat quotient by these
weighted carries. The second asks that the aggregate be nonzero at
the surviving prime divisors. The proof linearizes the whole prefix
modulo q², where all products of two first-order terms vanish.
-/

namespace OMA.R_EuclidNumbers_euclid_numbers_are_square_free_R1_H2_R1_H2_R1

open Finset

private noncomputable def primeProduct (n : ℕ) := ∏ i ∈ range n, Nat.nth Nat.Prime i

private lemma later (i : ℕ) : 2 < Nat.nth Nat.Prime (i + 1) := by
  simpa only [Nat.nth_prime_zero_eq_two] using
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (show 0 < i + 1 by omega)

private lemma not_square (n q : ℕ) (hn : 0 < n) (ho : Odd q) :
    1 + primeProduct n ≠ q ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have oddTail (t : ℕ) : Odd (∏ i ∈ range t, Nat.nth Nat.Prime (i + 1)) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [prod_range_succ]
      exact ih.mul ((Nat.prime_nth_prime _).odd_of_ne_two (later t).ne')
  obtain ⟨u, hu⟩ := oddTail m
  obtain ⟨v, rfl⟩ := ho
  unfold primeProduct
  rw [prod_range_succ', Nat.nth_prime_zero_eq_two, hu]
  intro he
  have hv : (2 * v + 1) ^ 2 = 4 * (v * v + v) + 1 := by ring
  omega

private lemma size_bound (n q : ℕ) (hn : 0 < n) (ho : Odd q)
    (hd : q ^ 2 ∣ 1 + primeProduct n) :
    q ^ 2 * Nat.nth Nat.Prime n ≤ 1 + primeProduct n := by
  obtain ⟨c, hc⟩ := hd
  have hc0 : 0 < c := by
    by_contra! h
    rw [show c = 0 by omega, mul_zero] at hc
    omega
  have hc1 : c ≠ 1 := by
    intro he
    rw [he, mul_one] at hc
    exact not_square n q hn ho hc
  have hp := Nat.minFac_prime hc1
  have outside : n ≤ Nat.count Nat.Prime c.minFac := by
    by_contra! h
    have hdiv : c.minFac ∣ primeProduct n := by
      have h' := dvd_prod_of_mem (Nat.nth Nat.Prime) (mem_range.mpr h)
      rwa [Nat.nth_count hp] at h'
    have hsum : c.minFac ∣ 1 + primeProduct n := by
      rw [hc]
      exact dvd_mul_of_dvd_right (Nat.minFac_dvd c) _
    exact hp.not_dvd_one ((Nat.dvd_add_left hdiv).mp hsum)
  have hl := Nat.nth_monotone Nat.infinite_setOfPred_prime outside
  rw [Nat.nth_count hp] at hl
  rw [hc]
  exact Nat.mul_le_mul_left _ (hl.trans (Nat.minFac_le hc0))

private lemma linearize (q : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    (∏ i ∈ range n, (1 + (q : ZMod (q ^ 2)) * f i)) =
      1 + (q : ZMod (q ^ 2)) * (↑(∑ i ∈ range n, f i) : ZMod (q ^ 2)) := by
  have zero : (q : ZMod (q ^ 2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih, sum_range_succ, Nat.cast_add]
    generalize (↑(∑ i ∈ range n, f i) : ZMod (q ^ 2)) = x
    linear_combination x * (f n : ZMod (q ^ 2)) * zero

private lemma lift_base (q a b : ℕ) (hq : q.Prime) (ha : a.Prime) (hlt : a < q)
    (h : (a ^ (q - 1) - 1) / q ≡ b [MOD q]) :
    (a : ZMod (q ^ 2)) ^ (q - 1) = 1 + (q : ZMod (q ^ 2)) * b := by
  let : Fact q.Prime := ⟨hq⟩
  have hu : (a : ZMod q) ≠ 0 := fun he =>
    hlt.not_ge (Nat.le_of_dvd ha.pos ((ZMod.natCast_eq_zero_iff _ _).mp he))
  have hm : 1 ≡ a ^ (q - 1) [MOD q] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_one, Nat.cast_pow, ZMod.pow_card_sub_one_eq_one hu]
  have hpos : 1 ≤ a ^ (q - 1) := Nat.one_le_pow _ _ ha.pos
  have hd := (Nat.modEq_iff_dvd' hpos).mp hm
  have eq := h.mul_left' q
  rw [Nat.mul_div_cancel' hd, ← pow_two] at eq
  have hfinal := eq.add_left 1
  rw [Nat.add_sub_of_le hpos] at hfinal
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_mul] using
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hfinal

/-- Single-base quotient identity after pairing opposite multipliers. -/
def H1 : Prop :=
  ∀ q a : ℕ, q.Prime → 2 < q → a.Prime → a < q →
    (a ^ (q - 1) - 1) / q ≡
      ∑ k ∈ Icc 1 (q / 2), (2 * (a * k / q) + (q + 1 - a)) * (a * k) ^ (q - 2) [MOD q]

/-- Nonvanishing of the half-interval carry sum at first-order divisors
within the cofactor bound. -/
def H2 : Prop :=
  ∀ n q : ℕ, 6 ≤ n → q.Prime → Nat.nth Nat.Prime n ≤ q →
    q ^ 2 * Nat.nth Nat.Prime n ≤ 1 + ∏ i ∈ range n, Nat.nth Nat.Prime i →
    q ∣ 1 + ∏ i ∈ range n, Nat.nth Nat.Prime i →
    ¬ q ∣ ∑ i ∈ range n, ∑ k ∈ Icc 1 (q / 2),
      (2 * (Nat.nth Nat.Prime i * k / q) + (q + 1 - Nat.nth Nat.Prime i)) *
        (Nat.nth Nat.Prime i * k) ^ (q - 2)

theorem main : H1 → H2 → OMA.R_EuclidNumbers_euclid_numbers_are_square_free_R1_H2_R1.H2 := by
  intro h₁ h₂ n q hn hq hl _ he
  have hq2 : 2 < q := lt_of_lt_of_le ((later 0).trans_le
    (Nat.nth_monotone Nat.infinite_setOfPred_prime (show 0 + 1 ≤ n by omega))) hl
  have ho := hq.odd_of_ne_two hq2.ne'
  have hd : q ^ 2 ∣ 1 + primeProduct n := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add, Nat.cast_one, primeProduct, Nat.cast_prod, he, add_neg_cancel]
  have bound := size_bound n q (by omega) ho hd
  apply h₂ n q hn hq hl bound (dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hd)
  let f := fun i : ℕ => ∑ k ∈ Icc 1 (q / 2),
    (2 * (Nat.nth Nat.Prime i * k / q) + (q + 1 - Nat.nth Nat.Prime i)) *
      (Nat.nth Nat.Prime i * k) ^ (q - 2)
  have even : Even (q - 1) := by
    obtain ⟨t, ht⟩ := ho
    exact ⟨t, by omega⟩
  have eq : 1 + (q : ZMod (q ^ 2)) * (↑(∑ i ∈ range n, f i) : ZMod (q ^ 2)) = 1 := by
    rw [← linearize]
    calc
      _ = ∏ i ∈ range n, (Nat.nth Nat.Prime i : ZMod (q ^ 2)) ^ (q - 1) := by
        refine prod_congr rfl fun i hi => ?_
        have lt := (Nat.nth_strictMono Nat.infinite_setOfPred_prime (mem_range.mp hi)).trans_le hl
        have prime := Nat.prime_nth_prime i
        exact (lift_base q _ (f i) hq prime lt (h₁ q _ hq hq2 prime lt)).symm
      _ = 1 := by rw [prod_pow, he, even.neg_one_pow]
  have zero := add_left_cancel (eq.trans (add_zero (1 : ZMod (q ^ 2))).symm)
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, pow_two] at zero
  exact Nat.dvd_of_mul_dvd_mul_left hq.pos zero

end OMA.R_EuclidNumbers_euclid_numbers_are_square_free_R1_H2_R1_H2_R1
