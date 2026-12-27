import OMAStatements.S_oeis_a067057
import Mathlib

open PowerSeries Finset OMA.S_oeis_a067057
theorem h (n : ℕ) (x y : ℤ) : 48 * ∑ S ∈ (Icc 1 n).powerset, (x + ∑ i ∈ S, (i : ℤ)) * (y + ∑ i ∈ Icc 1 n \ S, (i : ℤ)) = 2 ^ n * (48 * x * y + 12 * n * (n + 1) * (x + y) + (n - 1) * n * (n + 1) * (3 * n + 2)) := by
  induction n generalizing x y with
  | zero => simp [mul_assoc]
  | succ n ih =>
    have e := ih (x + n + 1) y
    have f := ih x (y + n + 1)
    have a : n + 1 ∉ Icc 1 n := by simp
    rw [← insert_Icc_right_eq_Icc_add_one (by omega), sum_powerset_insert a, mul_add]
    convert congr($f + $e) using 1
    · congr! 3 with S hS S hS
      all_goals
        have : n + 1 ∉ S := fun h => a (mem_powerset.1 hS h)
        simp [*, insert_sdiff_of_notMem, insert_sdiff_insert, sdiff_insert_of_notMem]
        grind
    · push_cast
      grind
theorem k (n : ℕ) : 96 * (a n : ℤ) = 2 ^ n * ((n - 1) * n * (n + 1) * (3 * n + 2)) := by
  have := h n 0 0
  rcases n with _ | _ | m
  · rfl
  · rfl
  have ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((m + 1) * (m + 2) * (m + 3) * (3 * m + 8)) 8).1 (by push_cast; generalize (m : ZMod 8) = m; decide +revert)
  have : (2 : ℤ) ^ (m + 2) * ((m + 1) * (m + 2) * (m + 3) * (3 * m + 8)) = 32 * (2 ^ m * c) := by grind
  simp [a] at *
  ring_nf at *
  omega
theorem OMA.solution : type_of% @OMA.S_oeis_a067057.main := by
  ext (_ | _ | _ | _ | _ | _ | _ | n) <;> simp [A, pow_succ, mul_add, mul_sub, ← mul_assoc, coeff_X, -eq_intCast, ← map_ofNat C] <;> grind [k]
