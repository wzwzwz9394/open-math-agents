import OMAStatements.S_oeis_a259914
import Mathlib.Tactic

open OMA.S_oeis_a259914

def closed (r j : ℕ) : ℚ := (6*(j : ℚ)^2+6*j*r+12*j+(r+3)*(r+2))*((j+r+1).factorial : ℚ) /
    (((r+3).factorial : ℚ)*(j.factorial : ℚ))

lemma closed_form (r j : ℕ) : partialSums r j = closed r j := by
  induction r generalizing j with
  | zero => simp [partialSums, closed, Nat.factorial_succ]; field_simp; ring
  | succ r ih =>
    induction j with
    | zero => simp [partialSums, ih, closed, Nat.factorial_succ]; field_simp; ring
    | succ j hj =>
      erw [show partialSums (r+1) (j+1) = partialSums (r+1) j + partialSums r (j+1) from
        Finset.sum_range_succ _ _, hj, ih]
      simp only [closed, Nat.succ_add, Nat.add_succ, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_succ, Nat.cast_add]
      field_simp
      ring

set_option maxHeartbeats 2500000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a259914.main := by
  intro t
  obtain ⟨k,rfl|rfl⟩ := Nat.even_or_odd' t
  all_goals
    have e (i : ℕ) : (2*k+i)/2 = k+i/2 := by omega
    simp [path,closed_form,Nat.add_assoc,e,show 2*k/2 = k by omega]
    simp only [closed,Nat.succ_add,Nat.add_succ,Nat.factorial_succ,
      Nat.cast_mul,Nat.cast_succ,Nat.cast_add]
    field_simp
    ring
