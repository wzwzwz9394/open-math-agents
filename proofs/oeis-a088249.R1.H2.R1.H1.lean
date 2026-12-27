import OMAReductions.R_oeis_a088249_R1_H2_R1
import Mathlib

open OMA.S_oeis_a088249

private lemma nth_prime_eq {k p : ℕ} (hp : Nat.Prime p) (hc : Nat.count Nat.Prime p = k) :
    Nat.nth Nat.Prime k = p := by
  rw [← hc]
  exact Nat.nth_count hp

private lemma nthPrime_vals :
    nthPrime 2 = 3 ∧ nthPrime 4 = 7 ∧ nthPrime 5 = 11 ∧ nthPrime 6 = 13 ∧
    nthPrime 7 = 17 ∧ nthPrime 8 = 19 ∧ nthPrime 9 = 23 ∧ nthPrime 10 = 29 ∧
    nthPrime 11 = 31 ∧ nthPrime 12 = 37 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact nth_prime_eq (by norm_num) (by simp only [Nat.count_succ, Nat.count_zero]; norm_num)
  · exact nth_prime_eq (by norm_num) (by simp only [Nat.count_succ, Nat.count_zero]; norm_num)
  · exact nth_prime_eq (by norm_num) (by simp only [Nat.count_succ, Nat.count_zero]; norm_num)
  · exact nth_prime_eq (by norm_num) (by simp only [Nat.count_succ, Nat.count_zero]; norm_num)
  · exact nth_prime_eq (by norm_num) (by simp only [Nat.count_succ, Nat.count_zero]; norm_num)
  · exact nth_prime_eq (by norm_num) (by simp only [Nat.count_succ, Nat.count_zero]; norm_num)
  · exact nth_prime_eq (by norm_num) (by simp only [Nat.count_succ, Nat.count_zero]; norm_num)
  · exact nth_prime_eq (by norm_num) (by simp only [Nat.count_succ, Nat.count_zero]; norm_num)
  · exact nth_prime_eq (by norm_num) (by simp only [Nat.count_succ, Nat.count_zero]; norm_num)
  · exact nth_prime_eq (by norm_num) (by simp only [Nat.count_succ, Nat.count_zero]; norm_num)

theorem OMA.solution : OMA.R_oeis_a088249_R1_H2_R1.H1 := by
  intro n hn1 hle hne1 hne3 hmsd
  obtain ⟨e2, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := nthPrime_vals
  rcases (by omega :
      n = 2 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [e2]; exact ⟨3, by norm_num, by decide, by decide⟩
  · rw [e4]; exact ⟨7, by norm_num, by decide, by decide⟩
  · rw [e5]; exact ⟨11, by norm_num, by decide, by decide⟩
  · rw [e6]; exact ⟨131, by norm_num, by decide, by decide⟩
  · rw [e7]; exact ⟨17471, by norm_num, by decide, by decide⟩
  · rw [e8]; exact ⟨191, by norm_num, by decide, by decide⟩
  · rw [e9] at hmsd; exact absurd (by decide : msd10 23 ∈ ({2, 4, 5, 6, 8} : Finset ℕ)) hmsd
  · rw [e10] at hmsd; exact absurd (by decide : msd10 29 ∈ ({2, 4, 5, 6, 8} : Finset ℕ)) hmsd
  · rw [e11]; exact ⟨313, by norm_num, by decide, by decide⟩
  · rw [e12]; exact ⟨373, by norm_num, by decide, by decide⟩
