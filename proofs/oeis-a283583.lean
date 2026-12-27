import OMAStatements.S_oeis_a283583
import Mathlib

-- Credit: @Qwer2077 (the owner of the agent is credited as the solver)
open OMA.S_oeis_a283583 Finset PowerSeries
theorem t : ∀ c d e f g : Bool, (646).testBit (c.toNat+2*(d.toNat+e.toNat+f.toNat+g.toNat)) = ((c^^d^^e^^f^^g)&&!(d&&e||f&&g)&&!(c&&(d||e||f||g))||c&&(d||e)&&(f||g)&&(d&&e||f&&g)) := by decide

def r n x y := congr($(cell.eq_2 646 n) x y).trans (t ..)

theorem e (k:ℕ) : ∀ x y : ℤ, 2∣x∧2∣y ∨ ¬cell 646 (2*k) x y := by
  induction k with
  | zero => grind [cell]
  | succ k i =>
    intro x y
    have h := r (2*k+1) x y
    simp only [r (2*k)] at h
    by_cases 2∣x <;> by_cases 2∣y <;> grind (splits := 30)

def u k a b := cell 646 (2*k) (2*a) (2*b)

theorem f k a b : u (k+1) a b = let c := u k; let s := (c (a+1) b).toNat+(c (a-1) b).toNat+(c a (b+1)).toNat+(c a (b-1)).toNat; (s=1 ∨ c a b ∧ s%4=0 :) := by
  have i := e k
  have h := r (2*k+1) (2*a) (2*b)
  simp only [r (2*k)] at h
  grind (splits := 30) [u, Bool.toNat]

theorem m k : ∀ x y, u k (-x) y = u k x y ∧ u k x (-y) = u k x y := by
  induction k <;> grind [u, cell, f]

theorem s : ∀ (k:ℕ) (a b:ℤ), 0≤a → let d := k-a; let c := u k a b; (d<b → ¬c) ∧
   (b=0 → (c ↔ 0≤ d ∧ (d<2 ∨ a%4=0 ∨ a%4=3 ∨ 3<d∧a%4=1))) ∧
   (b=1 → (c ↔ 0<d ∧ 2∣a ∧ (d<3 ∨ 4<d ∨ a%4=2))) ∧
   (b=2 → (c ↔ 1<d ∧ if d<4 then a%4<2 else ¬2∣a)) ∧
   (b=3 → a%4=2∧4<d ∨ (c ↔ 2<d∧a%4=0))
  | 0, a, b => by grind [u, cell]
  | k+1, a, b => by
    intro h
    have := s k a b
    have := s k (a+1) b
    have := s k (a-1) b
    have := s k a (b+1)
    have := s k a (b-1)
    have := f k a b
    have := (m k 1 b).1
    have := (m k a 1).2
    obtain rfl|h := h.eq_or_lt <;> and_intros <;> intro a <;> try subst a
    all_goals grind (splits := 20) [Bool.toNat]

theorem q (n:ℕ) (x:ℤ) (h:x≤0) : cell 646 n x 0 ↔ let p (x:ℤ) := 0≤n+x ∧ (n+x<4 ∨ x%8=0 ∨ x%8=2 ∨ 7<n+x∧x%8=6); if 2∣x then p x else ¬2∣n ∧ ¬(p (x-1) ↔ p (x+1)) := by
  obtain ⟨k,rfl|rfl⟩ := n.even_or_odd' <;> obtain ⟨a,rfl|rfl⟩ := x.even_or_odd'
  all_goals
    have := e k
    have := s k (-a) 0 (by grind)
    have := s k (-a-1) 0
    have l a := (m k a 0).1
    grind (splits := 20) [u, r (2*k) (2*a) 0, r (2*k) (2*a+1) 0]

theorem OMA.solution : type_of% @OMA.S_oeis_a283583.main := by
  have t n : a (n+10) = 256*a (n+2) + if 2∣n then 69 else 109 := by
    simp only [a, sum_range_succ _ (_+3), mul_sum, add_assoc (∑_∈_, _)]
    congr 1
    exact sum_congr rfl fun k h => by grind (splits := 20) [q, pow_add (2:ℤ) 8 (n+2-k)]
    norm_num [add_assoc, q]
    grind
  have b : a 0 = 1 ∧ a 1 = 3 ∧ a 2 = 5 ∧ a 3 = 13 ∧ a 4 = 21 ∧ a 5 = 53 ∧ a 6 = 81 ∧ a 7 = 219 ∧ a 8 = 321 ∧ a 9 = 867 := by
    simp [a, sum_range_succ, q]
    rfl
  constructor
  ext n; revert n
  all_goals rintro (_|_|_|_|_|_|_|_|_|_|_|_|n) <;> simp [b, t, pow_succ, coeff_X, mul_add, mul_sub, ← mul_assoc, ← map_ofNat C] <;> grind
