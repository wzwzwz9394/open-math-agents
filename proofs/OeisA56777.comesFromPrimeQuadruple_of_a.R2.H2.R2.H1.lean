import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R2
import Mathlib

-- Credit: @7fff-zip
-- Shorter proof by @wcwishson
-- The totient jump alone suffices.

open Nat ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- A partner with at least five prime factors has a large proper divisor
obtained by deleting a least prime factor. -/
private lemma cube_long_partner {p m : ℕ}
    (hl : 5 ≤ m.primeFactorsList.length)
    (hd : m = m.totient + p^2) (hnear : p^3 ≤ m + 12) : False := by
  have hm : m ≠ 0 := by rintro rfl; simp at hl
  let r := m.minFac
  have hr : r.Prime := minFac_prime (show m ≠ 1 by rintro rfl; simp at hl)
  have large : r^5 ≤ m := calc
    _ ≤ r^m.primeFactorsList.length := Nat.pow_le_pow_right hr.pos hl
    _ ≤ m.primeFactorsList.prod := List.pow_card_le_prod _ _ fun _ hi =>
      minFac_le_of_dvd (prime_of_mem_primeFactorsList hi).two_le (dvd_of_mem_primeFactorsList hi)
    _ = _ := prod_primeFactorsList hm
  obtain ⟨d,eq⟩ : ∃ d, m = r*d := minFac_dvd m
  have dpos : 0 < d := Nat.pos_of_ne_zero fun e => hm (by rw [eq,e,mul_zero])
  have dlt : d < m := (lt_mul_of_one_lt_left dpos hr.one_lt).trans_eq eq.symm
  have dd : d ∣ m := ⟨r,eq.trans (mul_comm _ _)⟩
  have ub : d ≤ p^2 := by
    have sub := divisors_subset_properDivisors hm dd dlt.ne
    have hsum : d ≤ ∑ i ∈ m.properDivisors, i.totient :=
      (sum_totient d).symm.le.trans (Finset.sum_le_sum_of_subset sub)
    have ht := sum_totient m
    rw [← insert_self_properDivisors hm,Finset.sum_insert self_notMem_properDivisors] at ht
    omega
  have low : r^4 ≤ d := by
    rw [show r^5 = r*r^4 by ring,eq] at large
    exact Nat.le_of_mul_le_mul_left large hr.pos
  have sixteen : 16 ≤ p^2 := (Nat.pow_le_pow_left hr.two_le 4).trans (low.trans ub)
  have pr : p ≤ r := by
    by_contra! lt
    have lower := Nat.mul_le_mul_right (p^2) (show r+1 ≤ p by omega)
    have upper := Nat.mul_le_mul_left r ub
    rw [add_mul,one_mul,show p*p^2 = p^3 by ring] at lower
    omega
  have gt := Nat.pow_lt_pow_right hr.one_lt (show 2 < 4 by decide)
  exact gt.not_ge (low.trans (ub.trans (Nat.pow_le_pow_left pr 2)))

private lemma cube_totient {p : ℕ} (hp : p.Prime) :
    (p^3).totient + p^2 = p^3 := by
  rw [Nat.totient_prime_pow_succ hp 2,← mul_add_one,Nat.sub_add_cancel hp.one_lt.le]
  ring

theorem OMA.solution : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R2.H1 := by
  intro a b hb ht _ hs
  rcases hs with ⟨p,hp,e,hl⟩|⟨p,hp,e,hl⟩
  · have hc := cube_totient hp
    rw [← e] at hc
    exact cube_long_partner (p := p) hl (by omega) (by omega)
  · have hc := cube_totient hp
    rw [← e] at hc
    exact cube_long_partner (p := p) hl (by omega) (by omega)
