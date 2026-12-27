import OMAReductions.R_mse_3587363_R2_H3_R1

-- Step mse-3587363.R2.H3.R1.H1
-- Credit: @qwe75983

/-!
If the proposed identity holds, n! + c² is (cd)². For each n in the
stated range a single gap check excludes all c and d at once.
-/

-- Newton iteration only proposes witnesses. Both bounds are checked.
private def improve (x : ℕ) : ℕ → ℕ
  | 0 => 2 ^ (x.log2 / 2 + 1)
  | k+1 =>
    let y := improve x k
    (y + x / y) / 2

private def gap (n : ℕ) : Bool :=
  let r := improve n.factorial 13
  decide (r ^ 2 ≤ n.factorial) && decide (n.factorial + n ≤ (r+1) ^ 2)

private theorem gaps : (List.range' 8 293).all gap = true := by decide +kernel

theorem OMA.solution : OMA.R_mse_3587363_R2_H3_R1.H1 := by
  intro n c d hi lo hc hsmall hd _ _ he
  have mem : n ∈ List.range' 8 293 := by
    exact List.mem_range'.mpr ⟨n-8, by omega, by simp; omega⟩
  let r := improve n.factorial 13
  have hr : r ^ 2 ≤ n.factorial ∧ n.factorial + n ≤ (r+1)^2 := by
    simpa only [gap, r, Bool.and_eq_true, decide_eq_true_eq] using
      (List.all_eq_true.mp gaps n mem)
  have hpos : 1 ≤ d ^ 2 := by
    obtain ⟨r, rfl⟩ := hd
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hs : (c*d)^2 = n.factorial + c^2 := by
    rw [he, mul_pow, ← mul_add_one, Nat.sub_add_cancel hpos]
  have hlow : n.factorial < (c*d)^2 := by rw [hs]; exact Nat.lt_add_of_pos_right (by positivity)
  have hhigh : (c*d)^2 < (r + 1) ^ 2 := by rw [hs]; omega
  have hlo := Nat.le_sqrt'.mpr hr.1
  have hl := Nat.sqrt_lt'.mpr hlow
  have hu := Nat.sqrt_lt'.mpr hhigh
  rw [Nat.sqrt_eq'] at hu
  omega
