import OMAStatements.S_oeis_a285665

-- Credit: @Smarcastic, original proof of A285665.
-- Shorter proof: @micmor624 with Codex, gpt-6
-- Based on the block decomposition in the previous proof
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/414c6bd3a88708dff9c32eb6bc573bba9bf8f29f/proofs/oeis-a285665.lean

open OMA.S_oeis_a285665

private def g (k : ℕ) := List.replicate k false ++ [true]

private inductive Phase | a | b | c | d | e | f

-- Each phase specifies the suffix, the number of extra 001 blocks, and its successor.
private def tail : Phase → List Bool × ℕ × Phase
  | .a => (g 5 ++ [false], 0, .b)
  | .b => (g 2 ++ List.replicate 5 false, 0, .c)
  | .c => (g 5 ++ g 2 ++ [false], 1, .d)
  | .d => (g 6 ++ List.replicate 4 false, 2, .e)
  | .e => (g 5 ++ g 2, 1, .f)
  | .f => (g 6 ++ List.replicate 3 false, 2, .a)

-- Count the three block types in arbitrary order.
private inductive V : List Bool → ℕ → ℕ → ℕ → Phase → Prop
  | endp (i) : V (tail i).1 0 0 0 i
  | a {s x y z i} : V s x y z i → V (g 2 ++ s) (x+1) y z i
  | b {s x y z i} : V s x y z i → V (g 5 ++ s) x (y+1) z i
  | c {s x y z i} : V s x y z i → V (g 6 ++ s) x y (z+1) i

private theorem step {s x y z i} (h : V s x y z i) :
    V (rewrite s) (y + 2*z + (tail i).2.1 + 1) (x+z) y (tail i).2.2 := by
  suffices ∃ t, rewrite s = g 2 ++ t ∧ V t (y + 2*z + (tail i).2.1) (x+z) y (tail i).2.2 by
    obtain ⟨t,e,h⟩ := this
    rw [e]
    exact .a h
  induction h with
  | endp i =>
    cases i
    · exact ⟨_,rfl,.endp .b⟩
    · exact ⟨_,rfl,.endp .c⟩
    · exact ⟨_,rfl,.a (.endp .d)⟩
    · exact ⟨_,rfl,.a (.a (.endp .e))⟩
    · exact ⟨_,rfl,.a (.endp .f)⟩
    · exact ⟨_,rfl,.a (.a (.endp .a))⟩
  | @a s x y z i h ih =>
    obtain ⟨t,e,v⟩ := ih
    refine ⟨g 5 ++ t, ?_, ?_⟩
    · change g 2 ++ [false,false,false] ++ rewrite s = _
      rw [e]; rfl
    · rw [show x+1+z = x+z+1 by omega]
      exact .b v
  | @b s x y z i h ih =>
    obtain ⟨t,e,v⟩ := ih
    refine ⟨g 2 ++ (g 6 ++ t), ?_, ?_⟩
    · change rewrite (g 5) ++ rewrite s = _
      rw [e]; rfl
    · rw [show y+1+2*z+(tail i).2.1 = y+2*z+(tail i).2.1+1 by omega]
      exact .a (.c v)
  | @c s x y z i h ih =>
    obtain ⟨t,e,v⟩ := ih
    refine ⟨g 2 ++ (g 2 ++ (g 5 ++ t)), ?_, ?_⟩
    · change rewrite (g 6) ++ rewrite s = _
      rw [e]; rfl
    · rw [show y+2*(z+1)+(tail i).2.1 = y+2*z+(tail i).2.1+2 by omega]
      exact .a (.a (.b v))

private theorem len {s x y z i} (h : V s x y z i) :
    s.length = 3*x + 6*y + 7*z + (tail i).1.length := by
  induction h <;> simp [g] <;> omega

private theorem valid (n : ℕ) : ∃ x y z i, V (word (n+3)) x y z i := by
  induction n with
  | zero => exact ⟨_,_,_,_,.a (.endp .a)⟩
  | succ n ih =>
    obtain ⟨x,y,z,i,h⟩ := ih
    exact ⟨_,_,_,_,step h⟩

private def L : ℕ → ℕ → ℕ → ℕ → Phase → ℕ
  | 0,x,y,z,i => 3*x+6*y+7*z+(tail i).1.length
  | k+1,x,y,z,i => L k (y+2*z+(tail i).2.1+1) (x+z) y (tail i).2.2

private theorem eval {n x y z i} (h : V (word n) x y z i) (k : ℕ) :
    (word (n+k)).length = L k x y z i := by
  induction k generalizing n x y z i with
  | zero => exact len h
  | succ k ih =>
    rw [show n+k.succ = n+1+k by omega]
    exact ih (step h)

set_option maxRecDepth 8192 in
theorem OMA.solution : type_of% @OMA.S_oeis_a285665.main := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
    | n+10 =>
      obtain ⟨x,y,z,i,h⟩ := valid n
      rw [reference, ← ih _ (by omega), ← ih _ (by omega), ← ih _ (by omega),
        ← ih _ (by omega), ← ih _ (by omega), ← ih _ (by omega)]
      rw [eval h 7, eval h 6, eval h 5, eval h 4, eval h 3, eval h 2, eval h 0]
      let f k := L k 0 0 0 i
      have : f 7 + f 4 + f 3 + 2*f 0 = f 6 + 2*f 5 + 2*f 2 := by cases i <;> decide
      simp only [f,L] at *
      omega
