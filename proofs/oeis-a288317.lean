import OMAStatements.S_oeis_a288317

open OMA.S_oeis_a288317

-- The blocks 000100, 00001, 0100 and 0000001 rewrite independently.
-- Every word after the first two steps ends with one spare zero.
inductive Good : List Bool → Prop
  | tail : Good [false]
  | a {w} : Good w → Good (false :: false :: false :: true :: false :: false :: w)
  | b {w} : Good w → Good (false :: false :: false :: false :: true :: w)
  | c {w} : Good w → Good (false :: true :: false :: false :: w)
  | d {w} : Good w → Good (false :: false :: false :: false :: false :: false :: true :: w)

theorem step {w} (h : Good w) : Good (rewrite w) := by
  induction h with
  | tail => exact .tail
  | a _ ih => exact .a (.b ih)
  | b _ ih => exact .a (.c ih)
  | c _ ih => exact .d ih
  | d _ ih => exact .a (.c (.c ih))

def L (w : List Bool) : ℕ → ℤ
  | 0 => w.length
  | i+1 => L (rewrite w) i

theorem lengths {w} (h : Good w) :
    L w 4 = L w 3 + 3 * L w 2 - 2 * L w 1 - L w 0 := by
  induction h <;> simp [L, rewrite] at * <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a288317.main := by
  intro n
  induction n using reference.induct <;> try rfl
  rename_i n a b c d
  rw [reference, ← a, ← b, ← c, ← d]
  cases n with
  | zero => rfl
  | succ n =>
    have p (k) : Good (word (k+2)) := by
      induction k with
      | zero => exact .a .tail
      | succ k ih => exact step ih
    exact lengths (p n)
