import OMAStatements.S_oeis_a259775
import Mathlib.Tactic

open OMA.S_oeis_a259775

def cl (r j : ℕ) : ℚ := (2*(j : ℚ)+r+2)*((j+r+1).factorial : ℚ) /
    (((r+2).factorial : ℚ)*(j.factorial : ℚ))

lemma cf (r j : ℕ) : partialSums r j = cl r j := by
  induction r generalizing j with
  | zero =>
    simp [partialSums, cl, Nat.factorial_succ]
    field_simp
  | succ r ih =>
    induction j with
    | zero =>
      simp [partialSums, ih, cl, Nat.factorial_succ]
      field_simp
      ring
    | succ j hj =>
      rw [show partialSums (r+1) (j+1) = partialSums (r+1) j + partialSums r (j+1) from
        Finset.sum_range_succ _ _, hj, ih]
      simp only [cl, Nat.succ_add, Nat.add_succ, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_succ, Nat.cast_add]
      field_simp
      ring

set_option maxHeartbeats 2500000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a259775.main := by
  intro t
  obtain ⟨k,rfl|rfl⟩ := Nat.even_or_odd' t
  all_goals
    have e (i : ℕ) : (2*k+i)/2 = k+i/2 := by omega
    simp [path,cf,Nat.add_assoc,e,show 2*k/2 = k by omega]
    simp only [cl,Nat.succ_add,Nat.add_succ,Nat.factorial_succ,
      Nat.cast_mul,Nat.cast_succ,Nat.cast_add]
    field_simp
    ring
