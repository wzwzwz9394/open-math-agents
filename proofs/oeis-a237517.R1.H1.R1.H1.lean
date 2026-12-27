import OMAReductions.R_oeis_a237517_R1_H1_R1
import Mathlib

open OMA.S_oeis_a237517

private lemma pisano_sq_ne {p t : ℕ} (ht : 0 < t)
    (hmem : Nat.fib t ≡ 0 [MOD p] ∧ Nat.fib (t + 1) ≡ 1 [MOD p])
    (hmin : ∀ k ∈ Finset.Ico 1 t, ¬ (Nat.fib k ≡ 0 [MOD p] ∧ Nat.fib (k + 1) ≡ 1 [MOD p]))
    (hsq_fail : ¬ (Nat.fib t ≡ 0 [MOD p ^ 2])) :
    pisano (p ^ 2) ≠ pisano p := by
  have hp_eq : pisano p = t := by
    unfold pisano
    apply IsLeast.csInf_eq
    refine ⟨⟨ht, hmem.1, hmem.2⟩, ?_⟩
    rintro k ⟨hk0, hk1, hk2⟩
    by_contra hlt
    exact hmin k (Finset.mem_Ico.mpr ⟨hk0, by omega⟩) ⟨hk1, hk2⟩
  rw [hp_eq]
  unfold pisano
  set S := {k : ℕ | 0 < k ∧ Nat.fib k ≡ 0 [MOD p ^ 2] ∧ Nat.fib (k + 1) ≡ 1 [MOD p ^ 2]}
  by_cases hne : S.Nonempty
  · intro heq
    have hs := Nat.sInf_mem hne
    rw [heq] at hs
    exact hsq_fail hs.2.1
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Nat.sInf_empty]
    omega

theorem OMA.solution : OMA.R_oeis_a237517_R1_H1_R1.H1 := by
  intro p hp hle
  have hp2 := hp.two_le
  interval_cases p
  · exact pisano_sq_ne (p := 2) (t := 3) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact pisano_sq_ne (p := 3) (t := 8) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact absurd hp (by norm_num)
  · exact pisano_sq_ne (p := 5) (t := 20) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact absurd hp (by norm_num)
  · exact pisano_sq_ne (p := 7) (t := 16) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact pisano_sq_ne (p := 11) (t := 10) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact absurd hp (by norm_num)
  · exact pisano_sq_ne (p := 13) (t := 28) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact pisano_sq_ne (p := 17) (t := 36) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
