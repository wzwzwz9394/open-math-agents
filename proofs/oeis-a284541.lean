import OMAStatements.S_oeis_a284541
import Mathlib

open OMA.S_oeis_a284541 Finset PowerSeries
theorem m n : ∀ x y, cell 974 n (-x) y = cell 974 n x y ∧ cell 974 n x (-y) = cell 974 n x y := by
  induction n <;> unfold cell <;> grind
theorem t : ∀ c d e f g : Bool, (974).testBit (c.toNat+2*(d.toNat+e.toNat+f.toNat+g.toNat)) = ((d^^e^^f^^g)||d&&e&&f&&g||c&&!(d||e||f||g)) := by decide
def r n x y := congr($(cell.eq_2 974 n) x y).trans (t ..)
theorem s : ∀ (t:ℕ) (x y:ℤ), let m := (t-x-y)/2; 0≤x → (m<0 → ¬cell 974 t x y) ∧
   (y=0 → (cell 974 t x y ↔ 0≤ m ∧ (m=1 → 2∣x) ∧ (m=2 → x%4=0∨x%4=3))) ∧
   (y=1 → (cell 974 t x y ↔ 0≤ m ∧ (m=0 → 2∣x) ∧ (m=1 → x%4=2) ∧ (m=2 → 1<x))) ∧
   (y=2 → (cell 974 t x y ↔ 0≤ m ∧ (m=0 → x%4≤1) ∧ (m=1 → x%4≠2) ∧ (m=2 → x≠0))) ∧
   (y=3 → m<1 ∨ m=1∧x%8≠2 → (cell 974 t x y ↔ m=0∧x%4=0 ∨ m=1∧x%8≠4∧1<x)) ∧
   (y=4 → m<1 → (cell 974 t x y ↔ m=0∧x%8<4))
  | 0, x, y => by grind [cell]
  | t+1, x, y => by
    intro _ h
    have := s t x y
    have := s t (x+1) y
    have := s t (x-1) y
    have := s t x (y+1)
    have := s t x (y-1)
    have := r t x y
    have := (m t 1 y).1
    have := (m t x 1).2
    obtain rfl|h := h.eq_or_lt <;> and_intros <;> intro a <;> try subst a
    all_goals grind (splits := 15)

theorem OMA.solution : type_of% @OMA.S_oeis_a284541.main := by
  have q n x h := (s n x 0 h).2.1 rfl
  have b : a 0 = 1 ∧ a 1 = 11 ∧ a 2 = 111 ∧ a 3 = 1011 ∧ a 4 = 10111 := by simp [a, sum_range_succ, q]; rfl
  have g (n:ℕ) : ∑ k∈range n, (10:ℚ)^(n+5-k) = (10^(n+6)-10^6)/9 := by
    induction n <;> simp [sum_range_succ', *]; ring
  have p n : (a (n+5):ℚ) = (10^(n+6)-1)/9-if n%4=0 then 10100 else if n%4=1 then 111000 else if n%4=2 then 100100 else 1000 := by
    simp only [a, sum_range_succ]
    rw [sum_ite_of_true (by grind)]
    simp [g]
    grind
  constructor
  ext n; revert n
  all_goals rintro (_|_|_|_|_|_|_|_|_|_|n) <;> simp [b, p, pow_succ, coeff_X, mul_add, mul_sub, ← mul_assoc, ← map_ofNat C] <;> grind
