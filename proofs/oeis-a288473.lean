import OMAStatements.S_oeis_a288473

open OMA.S_oeis_a288473

-- A trailing unpaired zero is the only obstruction to the recurrence.
-- Rewriting preserves the identity, and the seed is one complete pair.
def L (w : List Bool) : ℕ → ℤ
  | 0 => w.length
  | i+1 => L (step w) i

def P (w) := L w 3 = L w 2 + 4 * L w 1 - 2 * L w 0

theorem preserve (w) : P w → P (step w) := by
  induction w using step.induct <;> simp [P, L, step] at * <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a288473.main := by
  intro n
  induction n using A288476.induct <;> try rfl
  rename_i n a b c
  rw [A288476, ← a, ← b, ← c]
  have h (k) : P (word k) := by
    induction k with
    | zero => rfl
    | succ k ih => exact preserve _ ih
  exact h n
