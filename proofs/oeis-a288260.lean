import OMAStatements.S_oeis_a288260

open OMA.S_oeis_a288260

-- Both rules satisfy the same length identity after the first pass.
-- The prefixes 1 and 00 account for a pending zero on later passes.
def L (f : List Bool → List Bool) (w : List Bool) : ℕ → ℤ
  | 0 => w.length
  | i+1 => L f (f w) i

def P (f w) := L f w 5 = 2 * L f w 4 + 2 * L f w 2 - 3 * L f w 1

def Q (f w) := P f w ∧ P f (true :: w) ∧ P f (false :: false :: w)

open RuleA in
theorem ruleA (w) : Q rewrite w := by
  induction w using rewrite.induct <;> simp [Q, P, L, rewrite] at * <;> omega

open RuleB in
theorem ruleB (w) : Q rewrite w := by
  induction w using rewrite.induct <;> simp [Q, P, L, rewrite] at * <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a288260.main := by
  intro n
  induction n using reference.induct <;> try exact ⟨rfl, rfl⟩
  rename_i n a b c
  cases n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n =>
    rw [reference]
    constructor
    · rw [← a.1, ← b.1, ← c.1]
      exact (ruleA (RuleA.word n)).1
    · rw [← a.2, ← b.2, ← c.2]
      exact (ruleB (RuleB.word n)).1
