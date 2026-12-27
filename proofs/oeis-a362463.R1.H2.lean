import OMAReductions.R_oeis_a362463_R1
import Mathlib

-- Credit: @jmillertasirio
open OMA.S_oeis_a362463

private lemma tail_parity (i : ℕ) : row 0 (i+2) % 2 = 1 := by
  have h : 2 < Nat.nth Nat.Prime (i+1) := by
    rw [← Nat.nth_prime_zero_eq_two]
    exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.succ_pos _)
  have ho := (Nat.prime_nth_prime (i+1)).odd_of_ne_two h.ne'
  rw [row, p, ← Nat.odd_iff]
  exact ho

private lemma diff_mod (x y : ℕ) : Int.natAbs ((x : ℤ) - y) % 2 = (x + y) % 2 := by
  rcases Int.natAbs_eq ((x : ℤ) - y) with h | h <;> omega

private lemma parity (k : ℕ) :
    row (k+1) 1 % 2 = 1 ∧ ∀ i : ℕ, row (k+1) (i+2) % 2 = 0 := by
  induction k with
  | zero =>
    constructor
    · have e : row 0 1 = 2 := Nat.nth_prime_zero_eq_two
      have h : row 0 (1+1) % 2 = 1 := tail_parity 0
      rw [row, diff_mod, Nat.add_mod, h, e]
    · intro i
      have h : row 0 (i+2+1) % 2 = 1 := tail_parity (i+1)
      rw [row, diff_mod, Nat.add_mod, h, tail_parity]
  | succ k ih =>
    constructor
    · have h : row (k+1) (1+1) % 2 = 0 := ih.2 0
      rw [row, diff_mod, Nat.add_mod, h, ih.1]
    · intro i
      have h : row (k+1) (i+2+1) % 2 = 0 := ih.2 (i+1)
      rw [row, diff_mod, Nat.add_mod, h, ih.2]

theorem OMA.solution : OMA.R_oeis_a362463_R1.H2 := by
  rintro (_ | k) hk
  · omega
  · have := (parity k).1
    omega
