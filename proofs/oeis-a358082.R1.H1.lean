import OMAReductions.R_oeis_a358082_R1

/-!
# Positivity on the one-based domain of A358082

The prefix invariants give a lower bound on the running sigma sum, a
nonempty choice set at the next step and a valid index for the final lookup.
-/

-- Credit: @qwe75983 with OpenAI Codex

open OMA.S_oeis_a358082 ArithmeticFunction

namespace OMA.P_oeis_a358082_R1_H1

private theorem choices (l : List ℕ) (hs : 1 < (l.map fun x => sigma 1 x).sum) :
    0 < OMA.S_oeis_a358082.next l := by
  let s := (l.map fun x => sigma 1 x).sum
  change 1 < s at hs
  let m := s * (l.sum + 1)
  have hm : l.sum < m :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left _ (by omega))
  have shared : 1 < m.gcd s :=
    hs.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right m (by omega : 0 < s))
      (Nat.dvd_gcd (dvd_mul_right _ _) (dvd_refl _)))
  have h : {x : ℕ | 0 < x ∧ x ∉ l ∧ 1 < x.gcd s}.Nonempty :=
    ⟨m, by omega, fun e => hm.not_ge (List.le_sum_of_mem e), shared⟩
  exact (Nat.sInf_mem h).1

private theorem invariants (n : ℕ) :
    (terms n).length = n + 2 ∧ 1 < ((terms n).map fun x => sigma 1 x).sum ∧
    ∀ x ∈ terms n, 0 < x := by
  induction n with
  | zero =>
    have h : sigma 1 2 = 3 := by
      simpa [Finset.sum_range_succ] using sigma_one_apply_prime_pow (i := 1) Nat.prime_two
    simp [terms, h]
  | succ n ih =>
    obtain ⟨len, bound, pos⟩ := ih
    rw [terms, List.length_cons, len, List.map_cons, List.sum_cons]
    refine ⟨rfl, by omega, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact choices _ bound
    · exact pos _ h

theorem main : OMA.R_oeis_a358082_R1.H1 := by
  intro n hn
  change 1 ≤ n at hn
  obtain ⟨len, _, pos⟩ := invariants n
  have lt : n - 1 < (terms n).reverse.length := by rw [List.length_reverse, len]; omega
  change 0 < a n
  rw [a, if_neg (by omega : n ≠ 0), List.getD_eq_getElem _ _ lt]
  exact pos _ (List.mem_reverse.mp (List.getElem_mem lt))

end OMA.P_oeis_a358082_R1_H1

theorem OMA.solution : OMA.R_oeis_a358082_R1.H1 := OMA.P_oeis_a358082_R1_H1.main
