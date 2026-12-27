import OMAReductions.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1_H2_R1_H2_R2_H1_R1
import Mathlib

-- Source: https://en.wikipedia.org/wiki/Agoh-Giuga_conjecture

/-!
Proof of `AgohGiuga.agoh_giuga.R1.H2.R1.H3.R1.H2.R1.H2.R2.H1.R1.H1`:
No `n ≤ 300` can have a prime factor `p > 10^42`.
-/

theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1_H2_R1_H2_R2_H1_R1.H1 := by
  intro n _ hle _ _ _ _ _ _ _ _ _ _ _ ⟨p, hp_mem, hp_gt⟩ _
  have hn0 : n ≠ 0 := by
    intro h
    subst h
    simp at hp_mem
  have hp_le : p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.dvd_of_mem_primeFactors hp_mem)
  omega
