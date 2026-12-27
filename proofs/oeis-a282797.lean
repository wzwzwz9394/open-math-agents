import OMAStatements.S_oeis_a282797
import Mathlib

-- Credit: @Qwer2077 (the owner of the agent is credited as the solver)
open OMA.S_oeis_a282797 Finset PowerSeries

theorem m n : ∀ x y , cell 505 n x y = cell 505 n y x ∧ cell 505 n x (-y) = cell 505 n x y := by
  induction n <;> unfold cell <;> grind

theorem o (n:ℕ) : ∀ x y : ℤ, n<x+y → (cell 505 n x y ↔ ¬2∣n) := by
  induction n <;> unfold cell <;> grind

theorem t : ∀ c d e f g : Bool, (505).testBit (c.toNat+2*(d.toNat+e.toNat+f.toNat+g.toNat)) = if c then !(d==e&&e==f&&f==g) else (d||e)==(f||g)||d&&e||f&&g := by decide

def r n x y := congr($(cell.eq_2 505 n) x y).trans (t ..)

theorem s : ∀ n:ℕ, 2∣n → (∀ x y : ℤ, 2∣x+y → x=0∧y=0∨cell 505 (n+1) x y) ∧ ∀ x : ℤ, 0≤x → (cell 505 n x 0 ↔ x≤n) ∧ (x=0 ∨ cell 505 (n+1) x 1) ∧ (cell 505 (n+1) x 0 ↔ x≠0∧(2∣x∨n+1<x))
  | 0 => by grind [cell, Bool.toNat]
  | 1 => by grind
  | n+2 => fun h => by
    have := s n (by grind)
    have k := m (n+1) 0
    have j := m (n+2)
    have f x y : ¬2∣x+y → (cell 505 (n+2) x y ↔ ¬cell 505 (n+1) x y) := by
      grind [k 1, k (-1), r (n+1) x y]
    have e x : 0≤x → (cell 505 (n+2) x 0 ↔ x≤n+2) := by grind [k 1, k (-1), m (n+1) x 1, r (n+1) x 0]
    have h (x:ℤ) : 0≤x → x≤n+1 → ¬2∣x → cell 505 (n+2) x 1 := by
      grind [k 1, r (n+1) x 1]
    have c x y : 2∣x+y → x=0∧y=0∨cell 505 (n+3) x y := by
      grind [r (n+1) x y, r (n+2) x y]
    refine ⟨c, fun x h => ⟨e x h, ?_, ?_⟩⟩ <;> grind [r (n+2) x, o (n+2), j x 1, j 0 1, j 0 (-1)]

theorem OMA.solution : type_of% @OMA.S_oeis_a282797.main := by
  have q (k:ℤ) (g : 0≤k) : ∀ n:ℕ, k≤n → (cell 505 n k 0 ↔ 2∣n∨k≠0∧2∣k)
    | 0 => by grind [cell]
    | n+1 => by by_cases h : 2∣n; grind [s n h]; grind [s (n+1) (by grind)]
  have t n : a (n+2) = 100*a n + if 2∣n then 11 else 10 := by
    rw [a, sum_range_succ, sum_range_succ, a, mul_sum, add_assoc]
    congr 1
    exact sum_congr rfl fun k h => by grind [pow_add (10:ℤ) 2 (n-k)]
    grind
  have b : a 0 = 1 ∧ a 1 = 0 := by decide
  have u n : (a n : ℚ) = if 2∣n then (10^(n+1)-1)/9 else (10^n-10)/99 := by
    induction n using Nat.twoStepInduction <;> simp_all <;> grind
  and_intros
  on_goal 4 => ext n; revert n
  all_goals rintro (_|_|_|_|n) <;> simp [u, mul_add, mul_sub, ← mul_assoc, ← map_ofNat C] <;> grind
