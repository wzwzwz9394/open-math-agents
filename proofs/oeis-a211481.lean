import OMAStatements.S_oeis_a211481
import Mathlib

-- Credit: @ivillar
open OMA.S_oeis_a211481 PowerSeries Finset
def K (x y : ℤ) := max x (max (-x) (max y ((2*x+3*y+1)/2)))
theorem A (n) : a n = ∑ k ∈ range (n+1), (5*k/2 + if k%3 = 0 then 1 else 0) := by
  have : a n = #((range (n+1)).sigma fun k => Icc (-(2*k/3:ℤ)) (3*k-(k+1)/2-(2*k+2)/3)) := by
    refine card_nbij' (fun (_, x, y) => ⟨(K x y).toNat, if 2*K x y ≤ 2*x+3*y+1 ∨ x = K x y then y else if y = K x y then y - (y+1)/2 - x else 3*K x y - (K x y+1)/2 - y⟩) (fun ⟨k, s⟩ => if s ≤ k then (n - 2*min (k:ℤ) (k-(3*s+1)/2) - 3*s, min (k:ℤ) (k-(3*s+1)/2), s) else (n - 2*max (-k:ℤ) (k-(k+1)/2-s) - 3*(k - max 0 (s-2*k+(k+1)/2)), max (-k:ℤ) (k-(k+1)/2-s), k - max 0 (s-2*k+(k+1)/2))) ?_ ?_ ?_ ?_
    · rintro ⟨w, x, y⟩ h
      have e : 0 ≤ K x y := by unfold K; omega
      lift K x y to ℕ using e with k hk
      simp [K] at *
      have : ((k:ℤ)+1)/2 + (2*k+2)/3 ≤ 2*k := by clear hk; rcases k with _ | _ | k <;> grind
      split_ifs <;> omega
    · rintro ⟨k, s⟩ h
      simp at *
      split_ifs <;> simp <;> omega
    · rintro ⟨w, x, y⟩ h
      have e : 0 ≤ K x y := by unfold K; omega
      lift K x y to ℕ using e with k hk
      simp [K] at *
      split_ifs <;> (try simp) <;> omega
    · rintro ⟨k, s⟩ h
      simp at *
      by_cases e : s ≤ k
      · rw [if_pos e]
        have : K (min (k:ℤ) (k-(3*s+1)/2)) s = k := by unfold K; omega
        simp [this]
        omega
      · rw [if_neg e]
        have : K (max (-k:ℤ) (k-(k+1)/2-s)) (k - max 0 (s-2*k+(k+1)/2)) = k := by unfold K; omega
        simp [this]
        split_ifs <;> omega
  simp [this]
  congr with k
  grind
theorem OMA.solution : type_of% @OMA.S_oeis_a211481.main := by
  have B n : 4 * a n + 2 * ((n+1)/2) = 5*n*(n+1) + 4*(n/3) + 4 := by
    rw [A]
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ]; grind
  constructor
  · ring_nf
    ext (_ | _ | _ | _ | _ | _ | n) <;> simp [coeff_X, coeff_mul_X_pow', -eq_intCast, ← map_ofNat C] <;> grind
  · rintro (_ | _ | _ | _ | _ | _ | n) _ <;> grind
