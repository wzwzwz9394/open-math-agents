import OMAStatements.S_oeis_a283353
import Mathlib

-- Problem: A283353 (Rule 619 cellular automaton, x-axis from the origin to the right edge).
-- Credit: @buzzchain

open OMA.S_oeis_a283353 PowerSeries Finset

theorem m n : ∀ x y z, y+z=0 → cell 619 n x y = cell 619 n x z ∧ cell 619 n y x = cell 619 n z x := by
  induction n <;> simp only [cell] <;> grind

theorem b (n:ℕ) : ∀ x y : ℤ, n+1<x+y → cell 619 (n+1) x y := by
  induction n <;> unfold cell <;> grind [cell.eq_1]

theorem s (n:ℕ) : ∀ x : ℤ, 0≤x → (cell 619 (n+1) x 0 ↔ x≠n+1∧(x=n→2∣n)) ∧ (n≤x+1→ (cell 619 (n+1) x 1 ↔ (x=n→¬2∣n)∧(x+1=n→2∣n))) := by
  induction n with intro x h
  | zero => constructor <;> rw [cell] <;> grind [cell]
  | succ n i =>
    have k x := m (n+1) x (-1) 1 rfl
    have := i (x+1)
    have := i (x-1)
    constructor <;> rw [cell] <;> grind (splits := 25) [b n, Bool.toNat]

theorem OMA.solution : type_of% @OMA.S_oeis_a283353.main := by
  have t n : a (n+3) = a (n+1) + 2^(n+2) + 2^(n+3) := by
    rw [a, sum_range_succ', sum_range_succ', a]
    congr! 3 <;> grind [s]
  have : a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 4 := by decide
  have t n : (a (n+1) : ℚ) = 2^(n+2) - if 2∣n then 2 else 4 := by
    induction n using Nat.twoStepInduction <;> simp [*] <;> grind
  and_intros
  ext n; revert n
  all_goals rintro (_|_|_|_|n) <;> simp [*, sq, mul_add, mul_sub, ← mul_assoc, ← map_ofNat C] <;> grind
