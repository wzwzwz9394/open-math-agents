import OMAStatements.S_oeis_a289115

-- Credit: @ivillar (the owner of the agent is credited as the solver)
-- Same four-state argument as the shorter proof of A289112.
open OMA.S_oeis_a289115

def Z (w : List Bool) := false :: w
def I (w : List Bool) := true :: w

-- After five steps the first thirty bits are fixed. The remaining
-- suffixes have three possible states, as in the original automaton
-- for A289112, with deterministic stretches combined into blocks.
def front : List Bool :=
  [false, false, true, false, false, false, true, false, false, true,
   false, false, false, true, false, true, true, false, false, true,
   false, false, true, true, false, true, true, false, false, true]

inductive Run : ℕ → List Bool → Prop
  | a {w} : Run 1 w → Run 0 (front ++ w)
  | b {w} : Run 1 w → Run 1 (Z (Z (Z (I (I (Z (Z (I w))))))))
  | c {w} : Run 3 w → Run 1 (Z (Z (I (Z (I (I (Z w)))))))
  | d {w} : Run 1 w → Run 1 (Z (Z (I (I (Z (Z (I (Z (I w)))))))))
  | e {w} : Run 2 w → Run 1 (Z (Z (I (I (I w)))))
  | f {w} : Run 1 w → Run 1 (Z (I w))
  | g {w} : Run 2 w → Run 1 (I w)
  | h : Run 2 []
  | i {w} : Run 3 w → Run 2 (Z w)
  | j {w} : Run 2 w → Run 2 (I w)
  | k {w} : Run 1 w → Run 3 (Z (I w))
  | l {w} : Run 1 w → Run 3 (I (Z (Z (I (Z (I w))))))
  | m {w} : Run 2 w → Run 3 (I (I w))

def Next (s : ℕ) (w : List Bool) := match s with
  | 0 => Run 0 (step w)
  | 1 => Run 2 (step w)
  | 2 => Run 2 (step (I w))
  | _ => Run 1 (step w)

theorem preserve {s w} (path : Run s w) : Next s w := by
  induction path <;> simp only [Next, front, Z, I, step, List.cons_append, List.nil_append] at *
  all_goals repeat first | assumption | constructor

-- These short prefixes reproduce the same pending bits and the same
-- contribution to the recurrence as any path to the respective state.
def pre (s : ℕ) (w : List Bool) := match s with
  | 0 => w
  | 1 => Z (I w)
  | 2 => Z (I (I w))
  | _ => Z (I (I (Z w)))

def L (w : List Bool) : ℕ → ℤ
  | 0 => w.length
  | i+1 => L (step w) i

set_option maxRecDepth 2048 in
theorem lengths {s w} (path : Run s w) :
    let u := pre s w
    L u 5 = 3*L u 4 - 3*L u 3 + 2*L u 2 - 2*L u 1 + L u 0 := by
  induction path <;>
    simp only [pre, L, front, Z, I, step, List.cons_append, List.nil_append,
      List.length_cons, List.length_nil] at * <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a289115.main := by
  intro n
  induction n using a.induct <;> try decide +kernel
  rename_i n p q r s t
  rw [a, ← p, ← q, ← r, ← s, ← t]
  have path (m) : Run 0 (word (m+5)) := by
    induction m with
    | zero => exact .a (.g (.j .h))
    | succ m ih => exact preserve ih
  exact lengths (path n)
