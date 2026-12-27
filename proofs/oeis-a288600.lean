import OMAStatements.S_oeis_a288600

-- Credit: ＠zanperko (Žan Perko), shorter proof

open OMA.S_oeis_a288600

def L (w : List Bool) : ℕ → ℤ
  | 0 => w.length
  | i+1 => L (rewrite w) i

def P (w) := L w 4 = 2 * L w 3 - L w 1

-- Each prefix describes the unmatched bits at the start of later passes.
def Z (w : List Bool) := false :: w
def I (w : List Bool) := true :: w

set_option maxHeartbeats 600000 in
theorem lengths (w) :
    P w ∧ P (Z w) ∧ P (I w) ∧ P (Z (Z w)) ∧ P (Z (I w)) ∧ P (I (Z w)) ∧
    P (Z (Z (Z w))) ∧ P (Z (Z (I w))) ∧ P (Z (I (I w))) ∧ P (I (Z (Z w))) := by
  induction w using rewrite.induct
  case case2 b => cases b <;> unfold P <;> decide
  all_goals simp [P, L, Z, I, rewrite] at * <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a288600.main := by
  intro n
  induction n using reference.induct <;> try rfl
  rename_i n a b
  rw [reference, ← a, ← b]
  exact (lengths (word n)).1
