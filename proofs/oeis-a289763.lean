import OMAStatements.S_oeis_a289763
import Mathlib

open OMA.S_oeis_a289763 PowerSeries Finset

theorem s n : ∀ x y : ℤ, state (n+1) x y ↔ let r := x.natAbs+y.natAbs; n<r∨if 2∣n then ¬4∣n-r else 4∣n+1-r := by
  have : ∀ c d e f g : Bool, (597).testBit (c.toNat+2*(d.toNat+e.toNat+f.toNat+g.toNat)) = (c==(d&&e&&f&&g)) := by decide
  induction n <;> intro x y <;> rw [state, this] <;> grind (splits := 30) [state.eq_1]

theorem OMA.solution : type_of% @OMA.S_oeis_a289763.main := by
  have t n : a (n+3) = 10*a (n+1) + 1 + if n%4<2 then 10^(n+3) else 0 := by
    rw [a, sum_range_succ', sum_range_succ, a, mul_sum]
    congr! 3 with k h
    · grind [pow_succ 10 (n+1-k), s]
    all_goals grind [s]
  have : a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 11 := by decide
  ext (_|_|_|_|_|_|_|n) <;> simp [sq, mul_add, mul_sub, sub_mul, ← mul_assoc, -eq_intCast, ← map_ofNat C] <;> grind
