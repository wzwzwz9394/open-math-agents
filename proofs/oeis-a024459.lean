import OMAStatements.S_oeis_a024459
import Mathlib.Tactic

-- Original Lean proof: @eliayousf.

namespace OpenMath.A024459

open Finset PowerSeries

open OMA.S_oeis_a024459

private theorem partial_succ (n m : ℕ) :
    weightedSum n (m + 1) = weightedSum n m + fibonacci (m + 1) * lucas (n - m) := by
  simp only [weightedSum, Finset.sum_range_succ]

private theorem partial_recur (n m : ℕ) (hm : m ≤ n + 1) :
    weightedSum (n + 2) m = weightedSum (n + 1) m + weightedSum n m := by
  unfold weightedSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [show n + 2 - k = (n - k) + 2 by omega, lucas,
    show n + 1 - k = (n - k) + 1 by omega, mul_add]

private def d (n : ℕ) : ℤ := a (n + 2) - a (n + 1) - a n

private theorem d_even (n : ℕ) : d (2 * n) = fibonacci (n + 1) * lucas n := by
  unfold d a
  rw [show (2*n+2+1)/2 = n+1 by omega,
    show (2*n+1+1)/2 = n+1 by omega, show (2*n+1)/2 = n by omega,
    partial_succ (2*n+2), partial_succ (2*n+1), partial_recur (2*n) n (by omega),
    show 2*n+2-n = n+2 by omega, show 2*n+1-n = n+1 by omega, lucas]
  ring

private theorem d_odd (n : ℕ) : d (2 * n + 1) = fibonacci (n + 2) * lucas (n + 2) := by
  unfold d a
  rw [show (2*n+1+2+1)/2 = (n+1)+1 by omega,
    show (2*n+1+1+1)/2 = n+1 by omega, show (2*n+1+1)/2 = n+1 by omega,
    partial_succ, partial_recur (2*n+1) (n+1) (by omega),
    show 2*n+1+2-(n+1)=n+2 by omega]
  ring

private theorem d_recur (n : ℕ) :
    d (n + 6) = 2*d (n + 4) + 2*d (n + 2) - d n := by
  obtain ⟨k,rfl|rfl⟩ : ∃ k, n = 2*k ∨ n = 2*k+1 := ⟨n/2,by omega⟩
  · rw [show 2*k+6=2*(k+3) by omega, show 2*k+4=2*(k+2) by omega,show 2*k+2=2*(k+1) by omega]
    simp only [d_even,fibonacci.eq_3 (k+2),fibonacci.eq_3 (k+1),lucas.eq_3 (k+1),lucas.eq_3 k]
    ring
  · simp only [show ∀ j, 2*k+1+j=2*k+j+1 from fun j => by omega]
    rw [show 2*k+6=2*(k+3) by omega, show 2*k+4=2*(k+2) by omega,show 2*k+2=2*(k+1) by omega]
    simp only [d_odd,fibonacci.eq_3 (k+3),fibonacci.eq_3 (k+2),lucas.eq_3 (k+3),lucas.eq_3 (k+2)]
    ring

private noncomputable def fibResidual : ℤ⟦X⟧ := (1-X-X^2) * PowerSeries.mk a

private theorem first_coeff (n : ℕ) :
    coeff n fibResidual =
      a n - (if 1 ≤ n then a (n-1) else 0) - (if 2 ≤ n then a (n-2) else 0) := by
  have hp : (1-X-X^2 : ℤ⟦X⟧) = 1-X^1-X^2 := by simp
  rw [fibResidual, hp]
  simp only [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_mk]

private theorem first_shifted (n : ℕ) :
    coeff (n+2) fibResidual = d n := by
  rw [first_coeff, if_pos (by omega), if_pos (by omega),
    show n+2-1 = n+1 by omega, show n+2-2 = n by omega, d]

end OpenMath.A024459

open Finset PowerSeries OpenMath.A024459 OMA.S_oeis_a024459 in
/-- Mathar's ordinary generating function. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a024459.main := by
  have hden :
      ((1+X^2 : ℤ⟦X⟧) * (1+X-X^2) * (1-X-X^2)^2) =
        (1-X-X^2) * (1-C 2*X^2-C 2*X^4+X^6) := by
    simp
    ring
  rw [hden, mul_comm (1-X-X^2 : ℤ⟦X⟧), mul_assoc]
  change _ * fibResidual = _
  ext n
  simp only [sub_mul, add_mul, one_mul, map_add, map_sub, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  by_cases hn : n < 8
  · interval_cases n <;>
      simp only [coeff_X, coeff_X_pow] <;>
      norm_num [first_coeff, a, weightedSum, lucas, fibonacci, Finset.sum_range_succ]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 8 := ⟨n - 8, by omega⟩
    simp (disch := omega) only [if_pos,if_neg,Nat.add_sub_assoc,Nat.reduceSub,coeff_X,coeff_X_pow]
    rw [first_shifted (k+6), first_shifted (k+4),first_shifted (k+2),first_shifted k,d_recur]
    ring
