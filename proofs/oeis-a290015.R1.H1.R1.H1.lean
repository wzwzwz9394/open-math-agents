import OMAReductions.R_oeis_a290015_R1_H1_R1

-- Credit: @damred
-- Bounding the individual terms leaves only three sums below 301.
private theorem lengths : ∀ l : Fin 10, l.val.Prime → 5 ≤ l.val →
    l.val = 5 ∨ l.val = 7 := by decide +kernel

private theorem three : ∀ i : Fin 18,
    1 + i.val + i.val^2 ≠ 121 ∧ 1 + i.val + i.val^2 ≠ 127 := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a290015_R1_H1_R1.H1 := by
  intro p b c l hp _ _ hc hprime hl h3 hsum
  have term (x n i : ℕ) (hi : i < n) :
      x^i ≤ ∑ j ∈ Finset.range n, x^j :=
    Finset.single_le_sum (f := fun j => x^j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hi)
  have hb' : b < 18 := by
    apply Nat.lt_of_not_ge
    intro h
    have hu := (Nat.pow_le_pow_left h 2).trans (term b 3 2 (by decide))
    omega
  have hc' : c < 5 := by
    apply Nat.lt_of_not_ge
    intro h
    have hu := (Nat.pow_le_pow_left h 4).trans (term c l 4 (by omega))
    omega
  have hl' : l < 10 := by
    apply Nat.lt_of_not_ge
    intro h
    have hu := (Nat.pow_le_pow_left hc 9).trans (term c l 9 (by omega))
    omega
  have he : p = 1 + b + b^2 := by
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add,
      Nat.pow_zero, Nat.pow_one] using h3
  have hn := three ⟨b,hb'⟩
  change 1 + b + b^2 ≠ 121 ∧ 1 + b + b^2 ≠ 127 at hn
  have hlen : l = 5 ∨ l = 7 := lengths ⟨l,hl'⟩ hprime hl
  have hbase : c = 2 ∨ c = 3 ∨ c = 4 := by omega
  left
  rcases hlen with rfl | rfl <;> rcases hbase with rfl | rfl | rfl <;>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add,
      Nat.pow_zero, Nat.pow_one] at hsum <;> omega
