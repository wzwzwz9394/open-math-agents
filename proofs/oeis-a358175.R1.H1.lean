import OMAReductions.R_oeis_a358175_R1

-- Credit: @qwe75983
-- First proof: @charlesbreeze (#328618).

/-!
# Positivity of the aliquot-sum walk A358175

The aliquot sum starts at 2 and never decreases. A multiple of this sum
larger than every previous term ensures that the defining set is nonempty.
-/

open OMA.S_oeis_a358175

namespace A358175

private theorem grows (n : ℕ) : 1 < ((terms n).map aliquot).sum := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [terms, List.map_cons, List.sum_cons]
    omega

private theorem positive (n : ℕ) : 0 < OMA.S_oeis_a358175.next (terms n) := by
  let l := terms n
  let s := (l.map aliquot).sum
  have hs : 1 < s := grows n
  have hbig := Nat.le_mul_of_pos_left (l.sum + 1) (by omega : 0 < s)
  have h : {m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m s}.Nonempty := by
    refine ⟨s * (l.sum + 1), by omega, fun hm => ?_, ?_⟩
    · have := List.le_sum_of_mem hm
      omega
    · rwa [Nat.gcd_eq_right (dvd_mul_right s _)]
  exact (Nat.sInf_mem h).1

private theorem invariant (n : ℕ) :
    (terms n).length = n + 3 ∧ ∀ m ∈ terms n, 0 < m := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    simp [terms, ih.1, positive]
    exact ih.2

end A358175

theorem OMA.solution : OMA.R_oeis_a358175_R1.H1 := by
  intro n _
  change 0 < (terms (n - 1)).reverse.getD (n - 1) 0
  obtain ⟨size, pos⟩ := A358175.invariant (n-1)
  have bound : n - 1 < (terms (n - 1)).reverse.length := by rw [List.length_reverse, size]; omega
  rw [List.getD_eq_getElem _ 0 bound]
  exact pos _ (List.mem_reverse.mp (List.getElem_mem bound))
