import OMAStatements.S_oeis_a289107

open OMA.S_oeis_a289107

def Z (w : List Bool) := false :: w
def I (w : List Bool) := true :: w

-- Each state stands for a prefix. Path s w means that w can finish a
-- word whose initial bits have brought the scanner to state s.
inductive Path : ℕ → List Bool → Prop
  | a : Path 0 (Z (Z []))
  | b {w} : Path 1 w → Path 0 (Z (Z (I (Z w))))
  | c : Path 1 []
  | d {w} : Path 2 w → Path 1 (Z (Z w))
  | e {w} : Path 3 w → Path 1 (Z (I w))
  | f {w} : Path 4 w → Path 1 (I (I w))
  | g : Path 2 []
  | h {w} : Path 5 w → Path 2 (Z w)
  | i {w} : Path 4 w → Path 2 (I (I w))
  | j {w} : Path 6 w → Path 3 (Z w)
  | k {w} : Path 1 w → Path 4 (Z w)
  | l : Path 5 []
  | m {w} : Path 2 w → Path 5 (Z w)
  | n {w} : Path 3 w → Path 5 (I w)
  | o : Path 6 []
  | p {w} : Path 2 w → Path 6 (Z w)
  | q {w} : Path 3 w → Path 6 (I w)

-- A pass changes the state and may leave one pending bit to scan.
def Next (s : ℕ) (w : List Bool) := match s with
  | 0 => Path 0 (rewrite w)
  | 1 => Path 5 (rewrite w)
  | 2 => Path 6 (rewrite w)
  | 3 => Path 4 (rewrite w)
  | 4 => Path 3 (rewrite (I w))
  | 5 => Path 6 (rewrite (Z w))
  | _ => Path 4 (rewrite (Z w))

theorem step {s w} (path : Path s w) : Next s w := by
  induction path <;> simp only [Next, Z, I, rewrite, List.cons_append, List.nil_append] at *
  all_goals repeat first | assumption | constructor

def pre (s : ℕ) (w : List Bool) := match s with
  | 0 => w
  | 1 => Z (Z (I (Z w)))
  | 2 => Z (Z (I (Z (Z (Z w)))))
  | 3 => Z (Z (I (Z (Z (I w)))))
  | 4 => Z (Z (I (Z (I (I w)))))
  | 5 => Z (Z (I (Z (Z (Z (Z w))))))
  | _ => Z (Z (I (Z (Z (I (Z w))))))

def L (w : List Bool) : ℕ → ℤ
  | 0 => w.length
  | i+1 => L (rewrite w) i

-- All paths satisfy the same recurrence once their prefix is restored.
theorem lengths {s w} (path : Path s w) :
    let u := pre s w
    L u 5 = 2 * L u 4 - L u 2 := by
  induction path <;>
    simp only [pre, L, Z, I, rewrite, List.cons_append, List.nil_append,
      List.length_cons, List.length_nil] at * <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a289107.main := by
  intro n
  induction n using reference.induct <;> try rfl
  rename_i n a b
  rw [reference, ← a, ← b]
  have p (m) : Path 0 (word m) := by
    induction m with
    | zero => exact .a
    | succ m ih => exact step ih
  exact lengths (p n)
