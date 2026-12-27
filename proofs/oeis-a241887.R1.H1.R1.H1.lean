import OMAReductions.R_oeis_a241887_R1_H1_R1

-- Credit: @nobody519

open OMA.S_oeis_a241887

theorem OMA.solution : OMA.R_oeis_a241887_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a241887_R1_H1_R1.H1
  intro J hfix t m htm ht hj hreturn hgap
  have step (i : ℕ) (x : ℤ) : state (i + 1) x =
      if x = (i : ℤ) then state i (J i)
      else if x = J i then state i (i : ℤ) else state i x := rfl
  -- The value written at J t survives until the next visit.
  have stored (r : ℕ) (hr : t + 1 ≤ r) (hm : r ≤ m) : state r (J t) = t := by
    induction r, hr using Nat.le_induction with
    | base => rw [step, if_neg hj.ne, if_pos rfl, ht]
    | succ r hr ih =>
      rw [step, if_neg (show J t ≠ (r : ℤ) by omega),
        if_neg (hgap r hr hm).symm, ih (by omega)]
  have readback : state (m + 1) (m : ℤ) = t := by
    rw [step, if_pos rfl, hreturn, stored m htm le_rfl]
  have next : state (m + 1) ((m : ℤ) + 1) = (m : ℤ) + 1 := by
    rw [step, if_neg (by omega), if_neg (by omega)]
    exact hfix m _ (Or.inr le_rfl)
  change state (m + 1) (↑(m + 1 : ℕ) : ℤ) -
    state (m + 1) ((↑(m + 1 : ℕ) : ℤ) - 1) + 1 = _
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, next, readback]
  omega
