import OMAStatements.S_oeis_a288511

-- Credit: @Aryan-Poonacha
open OMA.S_oeis_a288511

-- Internal blocks are 10, 100, 1000. A leading 0 or 000 alternates
-- between passes. The ten possible endings run through a cycle.
inductive Atom where
  | a | b | c | s | l
  | t0 | t1 | t2 | t3 | t4 | t5 | t6 | t7 | t8 | t9

-- W x n counts the contribution of x after n passes. Move the leading
-- 00 of each rewritten block to its predecessor.
def W : Atom → ℕ → ℤ
  | .a, 0 => 2
  | .b, 0 | .l, 0 => 3
  | .c, 0 => 4
  | .s, 0 => 1
  | .t1, 0 | .t2, 0 | .t7, 0 | .t8, 0 => 9
  | .t9, 0 => 10
  | _, 0 => 8
  | .a, n+1 => W .b n
  | .b, n+1 => W .c n
  | .c, n+1 => W .a n + (W .a n + W .b n)
  | .s, n+1 => W .l n
  | .l, n+1 => W .s n + (W .a n + W .c n)
  | .t0, n+1 => W .t1 n
  | .t1, n+1 => W .t2 n + 1
  | .t2, n+1 => W .a n + (W .a n + W .t3 n) + 1
  | .t3, n+1 => W .t4 n + 1
  | .t4, n+1 => W .a n + W .t5 n
  | .t5, n+1 => W .t6 n + 1
  | .t6, n+1 => W .t7 n + 1
  | .t7, n+1 => W .a n + W .t8 n + 1
  | .t8, n+1 => W .t9 n
  | .t9, n+1 => W .c n + W .t0 n + 1

def P (f : ℕ → ℤ) := f 13 =
  2*f 12 - f 11 + 2*f 10 - 4*f 9 + 4*f 8 - 4*f 7 + 4*f 6 - 4*f 5 +
    4*f 4 - 3*f 3 + 2*f 2 - 3*f 1 + 2*f 0

theorem atom (x) : P (W x) := by cases x <;> unfold P <;> decide

theorem plus {f g} (h : P f) (k : P g) : P (fun i => f i + g i) := by
  simp only [P] at *
  omega

-- Factor out the first 1, so the formulas for a cut are independent
-- of the following block. A final 1 survives every pass unchanged.
def A (w : List Bool) := false :: true :: w
def B (w) := false :: A w
def C (w) := false :: B w

inductive Body : List Bool → (ℕ → ℤ) → Prop
  | a {w f} : Body w f → Body (A w) (fun i => W .a i + f i)
  | b {w f} : Body w f → Body (B w) (fun i => W .b i + f i)
  | c {w f} : Body w f → Body (C w) (fun i => W .c i + f i)
  | one {w f} : Body w f → Body (w ++ [true]) (fun i => f i + 1)
  | t0 : Body (A (A (B []))) (W .t0)
  | t1 : Body (B (B (A []))) (W .t1)
  | t2 : Body (C (C [])) (W .t2)
  | t3 : Body (B (A (A []))) (W .t3)
  | t4 : Body (C (B [])) (W .t4)
  | t5 : Body (A (B (A []))) (W .t5)
  | t6 : Body (B (C [])) (W .t6)
  | t7 : Body (C (A (A []))) (W .t7)
  | t8 : Body (A (B (B []))) (W .t8)
  | t9 : Body (B (C (A []))) (W .t9)

theorem trailing (w) : rewrite (w ++ [true]) = rewrite w ++ [true] := by
  induction w using rewrite.induct
  case case2 b => cases b <;> simp [rewrite]
  all_goals simp_all only [List.cons_append, List.nil_append, rewrite]

theorem shift {w f} (h : Body w f) :
    ∃ v, rewrite (true :: w) = false :: false :: true :: v ∧ Body v (fun i => f (i+1)) := by
  induction h
  case one ih =>
    obtain ⟨v, eq, hv⟩ := ih
    exact ⟨_, (trailing _).trans (by rw [eq]), .one hv⟩
  all_goals try
    rename_i ih
    obtain ⟨v, eq, hv⟩ := ih
    simp only [W, Int.add_assoc]
    first
    | refine ⟨_, ?_, .b hv⟩
    | refine ⟨_, ?_, .c hv⟩
    | refine ⟨_, ?_, .a (.a (.b hv))⟩
    simp [A, B, C, rewrite, eq]
  case' t0 => refine ⟨_, ?_, .t1⟩
  case' t1 => refine ⟨_, ?_, .one .t2⟩
  case' t2 => refine ⟨_, ?_, .one (.a (.a .t3))⟩
  case' t3 => refine ⟨_, ?_, .one .t4⟩
  case' t4 => refine ⟨_, ?_, .a .t5⟩
  case' t5 => refine ⟨_, ?_, .one .t6⟩
  case' t6 => refine ⟨_, ?_, .one .t7⟩
  case' t7 => refine ⟨_, ?_, .one (.a .t8)⟩
  case' t8 => refine ⟨_, ?_, .t9⟩
  case' t9 => refine ⟨_, ?_, .one (.c .t0)⟩
  all_goals simp [A, B, C, rewrite]

theorem value {w f} (h : Body w f) : ((true :: w).length : ℤ) = f 0 ∧ P f := by
  induction h
  all_goals first
    | exact ⟨rfl, atom _⟩
    | rename_i ih
      constructor
      · simp [A, B, C, W] at *
        omega
      · first | exact plus (atom _) ih.2 | exact plus ih.2 (g := fun _ => 1) (by unfold P; decide)

inductive Full : List Bool → (ℕ → ℤ) → Prop
  | short {w f} : Body w f → Full (false :: true :: w) (fun i => W .s i + f i)
  | long {w f} : Body w f → Full (false :: false :: false :: true :: w) (fun i => W .l i + f i)

theorem advance {w f} (h : Full w f) : Full (rewrite w) (fun i => f (i+1)) := by
  cases h with
  | short hc =>
    obtain ⟨v, eq, hv⟩ := shift hc
    rw [rewrite, eq]
    exact .long hv
  | long hc =>
    obtain ⟨v, eq, hv⟩ := shift hc
    simp only [rewrite, eq, List.cons_append, List.nil_append, W, Int.add_assoc]
    exact .short (.a (.c hv))

theorem info {w f} (h : Full w f) : (w.length : ℤ) = f 0 ∧ P f := by
  cases h with
  | short hc | long hc =>
    obtain ⟨e, p⟩ := value hc
    refine ⟨?_, plus (atom _) p⟩
    simp [W] at *
    omega

def seed (i) := W .l i + (W .b i + (W .t0 i + 1 + 1 + 1))

theorem orbit (k) : Full (word (k+6)) (fun i => seed (k+i)) := by
  induction k with
  | zero =>
    simp only [Nat.zero_add, word, rewrite, List.cons_append, List.nil_append]
    exact .long (.b (.one (.one (.one .t0))))
  | succ k ih => simpa only [Nat.succ_add, Nat.add_succ, word] using advance ih

theorem exactSeed (k) : seed k = source (k+6) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => decide +kernel
    | m+13 =>
      have e (j : ℕ) (hj : j < 13) := ih (m+j) (by omega)
      have h := (info (orbit m)).2
      simp (disch := decide) only [P, e] at h
      change seed (m+13) = source (m+3+16)
      rw [source]
      exact h

theorem OMA.solution : type_of% @OMA.S_oeis_a288511.main := by
  rintro (_|_|_|_|_|_|k)
  all_goals first
    | exact (info (orbit _)).1.trans (exactSeed _)
    | simp [source, word, rewrite]
