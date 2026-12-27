import OMAStatements.S_oeis_a081923

-- A081923. Shorter proof by @MMexicann.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a081923.lean#L4-L49 (via LTS Wiki)
open OMA.S_oeis_a081923 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a081923.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let F (k : ℕ) := (m + 1).choose k * 2 ^ (m + 1 - k) * (k + 1).factorial
  let G (k : ℕ) := (m + 1).choose k * 2 ^ (m + 2 - k) * (k + 1).factorial
  -- Pascal's identity splits the next row into the doubled row and a weighted copy.
  have doubled : ∑ k ∈ range (m + 3), G k = 2 * a (m + 1) := by
    rw [sum_range_succ, show G (m + 2) = 0 by simp [G], add_zero, a, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have := mem_range.mp hk
    dsimp [G]
    rw [show m + 2 - k = m + 1 - k + 1 by omega, pow_succ]
    ring
  have up : a (m + 2) = 2 * a (m + 1) + ∑ k ∈ range (m + 2), (k + 2) * F k := by
    rw [← doubled, a, sum_range_succ', sum_range_succ' G, add_right_comm _ (G 0),
      ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    dsimp [F, G]
    rw [Nat.choose_succ_succ, Nat.factorial_succ (k + 1),
      show m + 2 - (k + 1) = m + 1 - k by omega]
    ring
  -- The previous row supplies the complementary weight m+1−k.
  have down : 2 * (m + 1) * a m = ∑ k ∈ range (m + 2), (m + 1 - k) * F k := by
    rw [sum_range_succ, Nat.sub_self, zero_mul, add_zero, a, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have := mem_range.mp hk
    dsimp [F]
    calc
      _ = m.choose k * (m + 1) * 2 ^ (m + 1 - k) * (k + 1).factorial := by
        rw [show m + 1 - k = m - k + 1 by omega, pow_succ]
        ring
      _ = _ := by rw [Nat.choose_mul_succ_eq]; ring
  change a (m + 2) + 2 * (m + 1) * a m = (m + 5) * a (m + 1)
  rw [up, down, a, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  have := mem_range.mp hk
  change 2 * F k + (k + 2) * F k + (m + 1 - k) * F k = (m + 5) * F k
  rw [← add_mul, ← add_mul, show 2 + (k + 2) + (m + 1 - k) = m + 5 by omega]
