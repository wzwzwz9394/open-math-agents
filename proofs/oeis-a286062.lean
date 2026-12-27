import OMAStatements.S_oeis_a286062

-- Shorter proof of oeis-a286062. Credit: @AssamTx
open OMA.S_oeis_a286062

-- A trailing unpaired zero is the only obstruction to the recurrence.
-- Rewriting preserves the identity, and the seed is one complete pair.
def L (w : List Bool) : ℕ → ℤ
  | 0 => w.length
  | i+1 => L (rewrite w) i

def P (w) := L w 3 = 2 * L w 2 + 1 * L w 1 - 1 * L w 0

theorem step (w) : P w → P (rewrite w) := by
  induction w using rewrite.induct <;> simp [P, L, rewrite] at * <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a286062.main := by
  intro n
  induction n using reference.induct <;> try rfl
  rename_i n a b c
  rw [reference, ← a, ← b, ← c]
  have h (k) : P (word k) := by
    induction k with
    | zero => rfl
    | succ k ih => exact step _ ih
  exact h n
