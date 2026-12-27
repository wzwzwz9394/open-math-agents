import OMAStatements.S_oeis_a288380

open OMA.S_oeis_a288380

-- The five-pass recurrence holds for every input. The prefixes 1 and
-- 00 cover the two ways a pending zero propagates into later passes.
def L (w : List Bool) : ℕ → ℤ
  | 0 => w.length
  | i+1 => L (rewriteWord w) i

def P (w) := L w 5 = 3 * L w 4 - 3 * L w 3 + 3 * L w 2 - 3 * L w 1 + L w 0

theorem lengths (w) : P w ∧ P (true :: w) ∧ P (false :: false :: w) := by
  induction w using rewriteWord.induct <;>
    simp only [P, L, rewriteWord, List.length_cons, List.length_nil] at * <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a288380.main := by
  intro n
  induction n using a.induct <;> try rfl
  rename_i n h i j k l
  rw [a, ← h, ← i, ← j, ← k, ← l]
  simpa only [P, L, word, Function.iterate_succ_apply'] using (lengths (word n)).1
