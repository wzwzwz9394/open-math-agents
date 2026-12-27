import OMAStatements.S_oeis_a287525

open OMA.S_oeis_a287525

def Z (w : List Bool) := false :: w
def I (w : List Bool) := true :: w

-- Each state stands for a prefix. Path s w means that w can finish a
-- word whose initial bits have brought the scanner to state s.
inductive Path : ℕ → List Bool → Prop
  | a : Path 0 []
  | b {w} : Path 0 w → Path 0 (Z (Z w))
  | c {w} : Path 1 w → Path 0 (I w)
  | d {w} : Path 2 w → Path 1 (Z w)
  | e {w} : Path 0 w → Path 1 (I (Z (Z (Z w))))
  | f {w} : Path 0 w → Path 2 (Z (Z w))
  | g {w} : Path 3 w → Path 2 (Z (I w))
  | h {w} : Path 3 w → Path 2 (I (Z (Z (I w))))
  | i {w} : Path 2 w → Path 3 (Z w)
  | j {w} : Path 0 w → Path 3 (I (Z (Z (Z w))))

-- A pass changes the state and may leave one pending bit to scan.
def Next (s : ℕ) (w : List Bool) := match s with
  | 0 => Path 0 (rewrite w)
  | 1 => Path 0 (rewrite (I w))
  | 2 => Path 1 (rewrite w)
  | _ => Path 2 (rewrite (I w))

theorem step {s w} (path : Path s w) : Next s w := by
  induction path <;> simp only [Next, Z, I, rewrite, List.cons_append, List.nil_append] at *
  all_goals repeat first | assumption | constructor

def pre (s : ℕ) (w : List Bool) := match s with
  | 0 => w
  | 1 => I w
  | 2 => I (Z w)
  | _ => I (Z (Z (I w)))

def L (w : List Bool) : ℕ → ℤ
  | 0 => w.length
  | i+1 => L (rewrite w) i

-- All paths satisfy the same recurrence once their prefix is restored.
theorem lengths {s w} (path : Path s w) :
    let u := pre s w
    L u 6 = L u 5 + L u 4 - L u 3 + L u 2 + L u 1 := by
  induction path <;>
    simp only [pre, L, Z, I, rewrite, List.cons_append, List.nil_append,
      List.length_cons, List.length_nil] at * <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a287525.main := by
  intro n
  induction n using reference.induct <;> try rfl
  rename_i n a b c d e
  rw [reference, ← a, ← b, ← c, ← d, ← e]
  have p (m) : Path 0 (word m) := by
    induction m with
    | zero => exact .b .a
    | succ m ih => exact step ih
  exact lengths (p n)
