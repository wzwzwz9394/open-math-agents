import OMAReductions.R_oeis_a309655_R2
import Mathlib

-- Credit: @jmillertasirio
/-! An even positive partial sum of primes has an odd number of terms.
Consequently a crossing between consecutive odd indices pins down any equality. -/

open OMA.S_oeis_a309655

private theorem step (i : ℕ) : S (i+1) = S i + Nat.nth Nat.Prime i :=
  Finset.sum_range_succ _ _

private theorem grows : StrictMono S := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [step]
  exact lt_add_of_pos_right _ (Nat.prime_nth_prime i).pos

private theorem parity (i : ℕ) : S (i+1) % 2 = i % 2 := by
  induction i with
  | zero => simp [S, Nat.nth_prime_zero_eq_two]
  | succ i ih =>
    have h : Nat.nth Nat.Prime (i+1) % 2 = 1 := by
      apply (Nat.prime_nth_prime (i+1)).eq_two_or_odd.resolve_left
      have ht := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.zero_lt_succ i)
      rw [Nat.nth_prime_zero_eq_two] at ht
      exact ht.ne'
    rw [step (i+1)]
    omega

theorem OMA.solution : OMA.R_oeis_a309655_R2.H1 := by
  intro n j hn hj lo hi
  have join (m : ℕ) : S (n+m) = S n + F n m :=
    Finset.sum_range_add (Nat.nth Nat.Prime) n m
  unfold a
  rw [Nat.sInf_eq_zero]
  constructor
  · rintro (⟨m, hm⟩ | he)
    · have eq := join m
      have target : S (n+m) = 2 * S n := by omega
      rw [← target] at lo hi
      have hl := grows.lt_iff_lt.mp lo
      have hu := grows.le_iff_le.mp hi
      have he := parity (n+m-1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n+m), target] at he
      obtain ⟨k, hk⟩ := hj
      rw [show j = n+m by omega, target]
    · have hmem : S n ∈ {d : ℕ | ∃ m, F n m + d = S n} := ⟨0, by simp [F]⟩
      rw [he] at hmem
      exact False.elim hmem
  · intro h
    have hnj := grows.le_iff_le.mp (show S n ≤ S j by omega)
    have hh := join (j-n)
    rw [Nat.add_sub_of_le hnj] at hh
    left
    exact ⟨j-n, by omega⟩
