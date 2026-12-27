import OMAStatements.S_oeis_a211435
import Mathlib

-- Credit: @ivillar
open OMA.S_oeis_a211435 PowerSeries Finset
theorem A (n) : a n = ∑ k ∈ range (2*n+1), (2*(k/5)+1) := by
  have : a n = #((range (2*n+1)).sigma fun k => Icc (-(k/5:ℤ)) (k/5)) := by
    refine card_nbij' (fun t => ⟨(n - min t.1 t.2.1).toNat, (t.2.1 - t.1)/5⟩) (fun s => (n - s.1 - 5*min 0 s.2, n - s.1 + 5*max 0 s.2, s.2 + s.1 - 5*max 0 s.2 - n)) ?_ ?_ ?_ ?_ <;> intro <;> simp <;> grind
  simp [this]
  congr with k
  grind
theorem B (n) : 5 * ∑ k ∈ range n, (2*(k/5)+1) = n^2 + n%5*(5-n%5) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    have : n%5 < 5 := by omega
    have : (n+1)%5 = (n%5+1)%5 := by omega
    rw [this]
    interval_cases n%5 <;> grind
theorem OMA.solution : type_of% @OMA.S_oeis_a211435.main := by
  have B n := A n ▸ B (2*n+1)
  constructor
  · ring_nf
    ext (_ | _ | _ | _ | _ | _ | _ | n) <;> simp [coeff_X, coeff_mul_X_pow', -eq_intCast, ← map_ofNat C] <;> grind
  · rintro (_ | _ | _ | _ | _ | _ | _ | n) _ <;> grind
