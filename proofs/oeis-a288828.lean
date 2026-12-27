import OMAStatements.S_oeis_a288828
import Mathlib

open OMA.S_oeis_a288828 PowerSeries Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a288828.main := by
  have : ∀ c d e f g : Bool, (515).testBit (c.toNat+2*(d.toNat+e.toNat+f.toNat+g.toNat)) = (d=e∧e=f∧f=g∧(d→c):) := by decide
  have s n : ∀ x y : ℤ, state (n+1) x y ↔ let r := x.natAbs+y.natAbs; n+1<r∨2∣r∧(r<n∨r=0) := by
    induction n <;> intro x y <;> rw [state, this] <;> grind (splits := 30) [state.eq_1]
  have t n : a (n+4) = 2*a (n+2) + 1 + 2^(n+4) := by
    rw [a, sum_range_succ', sum_range_succ, a, mul_sum]
    congr 2
    · congr! 1 with k h
      grind [pow_succ 2 (n+2-k)]
    all_goals grind
  have : a 0 = 1 ∧ a 1 = 3 ∧ a 2 = 5 ∧ a 3 = 11 := by decide
  constructor; swap
  ext n; revert n
  all_goals rintro (_|_|_|_|_|_|n) <;> simp [sq, mul_sub, ← mul_assoc, -eq_intCast, ← map_ofNat C] <;> grind
