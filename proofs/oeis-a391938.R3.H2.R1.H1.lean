import OMAReductions.R_oeis_a391938_R3_H2_R1

-- Step oeis-a391938.R3.H2.R1.H1: hypothesis H1 of reduction oeis-a391938.R3.H2.R1
-- Credit: @bdolan02
-- Source: https://oeis.org/A391938 (Antti Karttunen). Statement by Sudharsan Rajendiran.
-- @walterreade split the case of @vavo's R3 handled here at 300.
-- We use R3.arithDeriv_mul (its product rule credits @KKKkr-coder) and R3.prime_one.
-- If the cofactor b is greater than one then its derivative is positive,
-- so a fixed point forces b + r ≤ 300, hence primorialLog k = b*r ≤ 22500.
-- This leaves a small closed check of the original functions at k, with no search over b or r.

open OMA.S_oeis_a391938 OMA.R_oeis_a391938_R3

private theorem derivative_pos {b : ℕ} (hb : 1 < b) : 0 < arithDeriv b := by
  obtain ⟨p, hp, c, rfl⟩ := Nat.exists_prime_and_dvd (show b ≠ 1 by omega)
  have hc : c ≠ 0 := by rintro rfl; simp at hb
  rw [arithDeriv_mul hp.ne_zero hc, prime_one hp, one_mul]
  omega

private def checkIndex (k : ℕ) : Bool :=
  if k == 0 || k == 5 then true
  else if primorialLog k ≤ 22500 then decide (A373842 k ≠ k)
  else true

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2400 in
private theorem bounded : ∀ k : Fin 301, checkIndex k = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a391938_R3_H2_R1.H1 := by
  intro k b r hk hpp he hs _ hr _ hlog heq
  have hk0 : k ≠ 0 := fun h => hpp 2 Nat.prime_two (by rw [h]; exact dvd_zero _)
  have hk5 : k ≠ 5 := by
    rintro rfl
    rcases he with h | h
    · omega
    · exact h (Nat.prime_iff.mp (by decide : Nat.Prime 5)).squarefree
  have hb0 : b ≠ 0 := fun h => hs.ne_zero (hlog.trans (by rw [h, zero_mul]))
  have hb1 : b ≠ 1 := by
    rintro rfl
    have h1 : arithDeriv 1 = 0 := by simp [arithDeriv]
    rw [h1, mul_zero, add_zero] at heq
    rw [heq] at he
    exact he.elim (by decide : ¬ 2 ∣ 1) (fun h => h squarefree_one)
  have hsum : b + r ≤ 300 := by
    have hp := Nat.mul_le_mul_left r (show 1 ≤ arithDeriv b from derivative_pos (by omega))
    omega
  have bound : primorialLog k ≤ 22500 := by
    rw [hlog]
    have hs' : (b : ℤ) + r ≤ 300 := by exact_mod_cast hsum
    have hsq := mul_self_le_mul_self (show 0 ≤ (b : ℤ) + r by positivity) hs'
    have ht : (b : ℤ) * r ≤ 22500 := by
      nlinarith [sq_nonneg ((b : ℤ) - r)]
    exact_mod_cast ht
  have hv : checkIndex k = true := bounded ⟨k, by omega⟩
  simp [checkIndex, hk0, hk5, bound] at hv
  apply hv
  unfold A373842
  rw [hlog, arithDeriv_mul hb0 hr.ne_zero, prime_one hr, heq]
  ring
