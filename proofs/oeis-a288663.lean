import OMAStatements.S_oeis_a288663
import Mathlib

open OMA.S_oeis_a288663 Finset PowerSeries

theorem m n : ∀ x y, cell 493 n x y = cell 493 n y x ∧ cell 493 n x (-y) = cell 493 n x y := by
  induction n <;> unfold cell <;> grind

theorem s (n:ℕ) : ∀ x y : ℤ, 0≤y → y≤x → x≤y+3∨n<2*x → (cell 493 n x y ↔ if n<2*x then ¬2∣n else x=y+1 ∨ x=y∧2∣n∧(2*x<n∨x=0) ∨ x=y+2∧(2∣n ↔ ¬2∣x∧2*x<n) ∨ x=y+3∧(2∣y → 2*x<n)) := by
  have t : ∀ c d e f g : Bool, (493).testBit (c.toNat+2*(d.toNat+e.toNat+f.toNat+g.toNat)) = if c then ¬(d=e∧e=f∧f=g) else d=e∧e=f∧f=g ∨ (d^^e^^f^^g) := by decide
  induction n <;> intro x y _ _ _ <;> simp only [cell, t] <;> grind (splits := 20) [m]

theorem OMA.solution : type_of% @OMA.S_oeis_a288663.main := by
  have t n : a (n+3) = 2*a (n+1) + if 2∣n then 2^(n+3) else 1 := by
    rw [a, sum_range_succ', sum_range_succ, a, mul_sum, add_assoc]
    congr 1
    exact sum_congr rfl fun k h => by grind [s, pow_succ (2:ℤ) (n+1-k)]
    grind [s]
  have : a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 1 := by decide
  constructor
  ext n; revert n
  all_goals rintro (_|_|_|_|_|_|_|n) <;> simp [*, sq, mul_add, mul_sub, ← mul_assoc, ← map_ofNat C] <;> grind
