import OMAStatements.S_oeis_a288520

open OMA.S_oeis_a288520

-- The possible blocks 0010, 010 and 10 reproduce themselves as a family.
-- The initial 00 and terminal 1 are the two boundary cases.
inductive Good : List Bool → Prop
  | seed : Good [false, false]
  | tail : Good [true]
  | a {w} : Good w → Good (false :: false :: true :: false :: w)
  | b {w} : Good w → Good (false :: true :: false :: w)
  | c {w} : Good w → Good (true :: false :: w)

theorem step {w} (h : Good w) : Good (scan w) := by
  induction h <;> simp [scan] <;> repeat first | assumption | constructor

def L (w : List Bool) : ℕ → ℕ
  | 0 => w.length
  | i+1 => L (scan w) i

theorem lengths {w} (h : Good w) :
    L w 5 + 2 * L w 1 = L w 4 + L w 3 + L w 2 := by
  induction h <;>
    simp only [L, scan, List.cons_append, List.nil_append, List.length_cons,
      List.length_nil] at * <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a288520.main := by
  intro n
  induction n using a288523.induct <;> try rfl
  rename_i n a b c d
  rw [a288523, ← a, ← b, ← c, ← d]
  have p (m) : Good (word m) := by
    induction m with
    | zero => exact .seed
    | succ m ih => exact step ih
  exact Nat.eq_sub_of_add_eq (lengths (p n))
