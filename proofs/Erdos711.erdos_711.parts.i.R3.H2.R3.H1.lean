import OMAReductions.R_Erdos711_erdos_711_parts_i_R3_H2_R3

-- Step Erdos711.erdos_711.parts.i.R3.H2.R3.H1: hypothesis H1 of reduction Erdos711.erdos_711.parts.i.R3.H2.R3
-- Credit: @meat-daemon-404
-- H1 := ∃ N : ℕ, ∀ n ≥ N, ∀ m, ∃ L,     Erdos711.HasDivisibleDistinctTuple n m L ∧ L ≤ n ^ 2

-- Source: https://www.erdosproblems.com/711
-- Quadratic base case of the reduction by @zxcipo753 (#288728).
-- The right endpoint is excluded in the Lean definition.

private lemma next_multiple (b i : ℕ) :
    let a := (i + 1) * (b / (i + 1) + 1)
    b < a ∧ a ≤ b + (i + 1) := by
  dsimp only
  rw [Nat.mul_add, Nat.mul_one]
  have hdiv := Nat.div_add_mod b (i + 1)
  have hmod := Nat.mod_lt b (show 0 < i + 1 by omega)
  omega

theorem OMA.solution : OMA.R_Erdos711_erdos_711_parts_i_R3_H2_R3.H1 := by
  refine ⟨2, ?_⟩
  intro n hn m
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let b (i : Fin (k + 1)) := m + i.val * k
  let a (i : Fin (k + 1)) := (i.val + 1) * (b i / (i.val + 1) + 1)
  have ha (i) : b i < a i ∧ a i ≤ b i + (i.val + 1) := next_multiple _ _
  -- Every block except the last has room for the next multiple.
  have hmono : StrictMono a := by
    intro i j hij
    have h := Nat.mul_le_mul_right k (show i.val + 1 ≤ j.val from hij)
    rw [Nat.succ_mul] at h
    have hi := (ha i).2
    have hj := (ha j).1
    change i.val < j.val at hij
    unfold b at hi hj
    omega
  refine ⟨(k + 1)^2, ⟨a, hmono.injective, ?_⟩, le_rfl⟩
  intro i
  refine ⟨lt_of_le_of_lt (Nat.le_add_right _ _) (ha i).1, ?_, ⟨_, rfl⟩⟩
  -- Even the last block ends at most at m + k² + k + 1.
  apply lt_of_le_of_lt (ha i).2
  have hi : i.val ≤ k := Nat.le_of_lt_succ i.isLt
  unfold b
  nlinarith [Nat.mul_le_mul_right k hi]
