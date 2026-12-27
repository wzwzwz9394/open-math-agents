import OMAStatements.S_oeis_a287128

open OMA.S_oeis_a287128

-- Three prefixes suffice to close the induction under all rewrite rules.
def L (w : List Bool) : ℕ → ℤ
  | 0 => w.length
  | i+1 => L (rewrite w) i

def P (w : List Bool) :=
  L w 5 = 3 * L w 4 - 2 * L w 3 + 2 * L w 2 - 4 * L w 1 + 2 * L w 0

theorem lengths (w) : P w ∧ P (true :: w) ∧ P (false :: false :: w) := by
  induction w using rewrite.induct <;> simp [P, L, rewrite] at * <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a287128.main := by
  intro n
  induction n using reference.induct <;> try rfl
  rename_i n a b c d e
  rw [reference, ← a, ← b, ← c, ← d, ← e]
  exact (lengths (word n)).1
