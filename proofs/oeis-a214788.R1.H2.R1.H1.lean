import OMAReductions.R_oeis_a214788_R1_H2_R1

-- Step oeis-a214788.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a214788.R1.H2.R1
-- Credit: @bdolan02
-- https://oeis.org/A214788, statement by Sudharsan Rajendiran.
-- n = 1001 case of @thread3d's split (#285883) of @goldjoshua81-dev's R1.
-- We use @ermeth's observation for the preceding interval. A nonzero
-- b n must satisfy its defining divisibility at that very index.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0833bab499b06cc1c3232fdd3800ecf5e3c9b675/proofs/oeis-a214788.R1.H1.lean

open OMA.S_oeis_a214788

theorem OMA.solution : OMA.R_oeis_a214788_R1_H2_R1.H1 := by
  classical
  intro n _ h hn
  subst n
  have he : b 1001 = 998 := by omega
  unfold b at he
  split at he
  · rename_i hex
    have hv := (Nat.find_spec hex).2
    rw [he] at hv
    have hres : (Nat.fib (998-1) + 5) % 1001 = 458 := by norm_num
    rw [Nat.mod_eq_zero_of_dvd hv] at hres
    exact False.elim ((by decide : (0 : ℕ) ≠ 458) hres)
  · exact False.elim ((by decide : (0 : ℕ) ≠ 998) he)
