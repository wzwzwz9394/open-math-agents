import OMAReductions.R_Rule30_centerColumn_frequency_half_R1_H2_R1_H2_R1

/- Consider the first 26 cells behind the moving right edge of the pattern.
Their evolution is autonomous, and the block returns to its seed at time 1024.
For a white boundary with n = 2m we inspect just the 13 times m through m+12.
This leaves at most four possible residues for m in each period. -/

-- Credit: @damred

namespace RightStrip

private def advance (w : ℕ) : ℕ :=
  (w ^^^ ((w <<< 1) ||| (w <<< 2))) % (2 ^ 26)

private def strip : ℕ → ℕ
  | 0 => 1
  | t + 1 => advance (strip t)

private def white : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | j + 1, i, w =>
    !(w.testBit (2*i+1)) && white j (i+1) (advance w)

private def checkStrip : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | j + 1, t, w =>
    (!white 13 0 w || t == 0 || t == 4 || t == 256 || t == 260) &&
    checkStrip j (t+1) (advance w)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem returns : strip 1024 = 1 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked : checkStrip 1024 0 1 = true := by
  decide +kernel

private theorem outside (t : ℕ) (x : ℤ) (hx : (t : ℤ) < x) :
    Rule30.state t x = false := by
  induction t generalizing x with
  | zero => rw [Rule30.state_zero, decide_eq_false (by omega)]
  | succ t ih =>
    rw [Rule30.state_succ, Rule30.step, ih (x-1) (by omega), ih x (by omega),
      ih (x+1) (by omega)]
    rfl

private theorem readBit (t j : ℕ) (hj : j < 26) :
    Rule30.state t ((t : ℤ) - j) = (strip t).testBit j := by
  induction t generalizing j with
  | zero =>
    rw [Rule30.state_zero, strip]
    cases j with
    | zero => rfl
    | succ j =>
      rw [decide_eq_false (by omega)]
      exact (Bool.eq_false_iff.mpr (fun h => by
        have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
        omega)).symm
  | succ t ih =>
    have shift (d : ℕ) :
        Rule30.state t ((t : ℤ) - j + d) =
          (decide (j ≥ d) && (strip t).testBit (j-d)) := by
      by_cases h : j ≥ d
      · rw [decide_eq_true h, Bool.true_and, ← ih (j-d) (by omega)]
        congr 1
        omega
      · rw [decide_eq_false h, Bool.false_and, outside _ _ (by omega)]
    rw [Rule30.state_succ, Rule30.step, strip, advance, Nat.testBit_mod_two_pow,
      decide_eq_true hj, Bool.true_and, Nat.testBit_xor, Nat.testBit_or,
      Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, ← ih j hj, ← shift 1, ← shift 2]
    rw [show ((↑(t+1) : ℤ) - j - 1) = (t : ℤ) - j by omega,
      show ((↑(t+1) : ℤ) - j + 1) = (t : ℤ) - j + 2 by omega,
      show ((↑(t+1) : ℤ) - j) = (t : ℤ) - j + 1 by omega]
    rfl

private theorem edge (t : ℕ) : Rule30.state t t = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Rule30.state_succ, Rule30.step, outside t (↑(t+1)) (by omega),
      outside t (↑(t+1)+1) (by omega), show (↑(t+1) : ℤ) - 1 = t by omega, ih]
    rfl

private theorem period (t : ℕ) : strip (t + 1024) = strip t := by
  induction t with
  | zero => exact returns
  | succ t ih =>
    rw [show t+1+1024 = t+1024+1 by omega, strip, ih, strip]

private theorem strip_mod (t : ℕ) : strip (t % 1024) = strip t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : t < 1024
    · rw [Nat.mod_eq_of_lt h]
    · rw [Nat.mod_eq_sub_mod (by omega : 1024 ≤ t), ih (t-1024) (by omega)]
      have hp := period (t-1024)
      rw [show t-1024+1024=t by omega] at hp
      exact hp.symm

private theorem sound (j t r : ℕ) (lo : t ≤ r) (hi : r < t+j)
    (hc : checkStrip j t (strip t) = true) (hw : white 13 0 (strip r) = true) :
    r = 0 ∨ r = 4 ∨ r = 256 ∨ r = 260 := by
  induction j generalizing t with
  | zero => omega
  | succ j ih =>
    rw [checkStrip, Bool.and_eq_true] at hc
    by_cases h : r = t
    · subst r
      have hh := hc.1
      simp only [hw, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hh
      omega
    · exact ih (t+1) (by omega) (by omega) hc.2

private def allWhite (n : ℕ) : Bool :=
  (List.range n).all (fun t => !(Rule30.state t ((n : ℤ) - 1 - (t : ℤ))))

private theorem residues (n : ℕ) (hn : 26 ≤ n) (h : allWhite n = true) :
    n % 2048 = 0 ∨ n % 2048 = 8 ∨ n % 2048 = 512 ∨ n % 2048 = 520 := by
  have off (t : ℕ) (ht : t < n) :
      Rule30.state t ((n : ℤ) - 1 - (t : ℤ)) = false := by
    have hh := List.all_eq_true.mp h t (List.mem_range.mpr ht)
    simpa using hh
  let m := n / 2
  have he : n = 2*m := by
    by_cases hn' : n = 2*m+1
    · have h' := off m (by omega)
      rw [show (n : ℤ) - 1 - m = m by omega, edge] at h'
      contradiction
    · unfold m at *
      omega
  have hw (j i : ℕ) (hi : i+j ≤ 13) : white j i (strip (m+i)) = true := by
    induction j generalizing i with
    | zero => rfl
    | succ j ih =>
      have hz := off (m+i) (by omega)
      rw [show (n : ℤ) - 1 - ↑(m+i) = (↑(m+i) : ℤ) - ↑(2*i+1) by omega,
        readBit _ _ (by omega)] at hz
      rw [white, hz]
      exact ih (i+1) (by omega)
  have w : white 13 0 (strip (m % 1024)) = true := by
    rw [strip_mod]
    exact hw 13 0 (by omega)
  have hs := sound 1024 0 (m % 1024) (by omega) (by omega) checked w
  omega

/- Each floor counts one residue class in [0,N). Allow every n < 26
   as a possible exception, since we used 13 tests. -/
private def budget (N : ℕ) : ℕ :=
  min N 26 + (N+2047)/2048 + (N+2039)/2048 + (N+1535)/2048 + (N+1527)/2048

private theorem budgetStep (n : ℕ) :
    (budget n : ℤ) + (if allWhite n then (1 : ℤ) else 0) ≤ (budget (n+1) : ℤ) := by
  unfold budget
  split
  · next h =>
      by_cases hn : 26 ≤ n
      · have := residues n hn h
        omega
      · omega
  · omega

private theorem countBound (k : ℕ) (hk : k ≤ 301) (N : ℕ) (hN : 30000 ≤ N)
    (s : ℤ) (hs : s ≤ (budget N : ℤ)) : (k : ℤ) * s ≤ (N : ℤ) := by
  have a := Int.mul_le_mul_of_nonneg_left hs (by omega : (0 : ℤ) ≤ k)
  have b := Int.mul_le_mul_of_nonneg_right (by omega : (k : ℤ) ≤ 301)
    (by omega : (0 : ℤ) ≤ budget N)
  have c : (301 : ℤ) * budget N ≤ N := by
    unfold budget
    omega
  exact Int.le_trans a (Int.le_trans b c)

end RightStrip

open RightStrip

theorem OMA.solution : OMA.R_Rule30_centerColumn_frequency_half_R1_H2_R1_H2_R1.H1 := by
  intro k _ hk
  refine ⟨30000, ?_⟩
  intro N hN
  apply RightStrip.countBound k hk N hN
  clear hN
  induction N with
  | zero => simp [budget]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact Int.le_trans (Int.add_le_add_right ih _) (RightStrip.budgetStep n)
