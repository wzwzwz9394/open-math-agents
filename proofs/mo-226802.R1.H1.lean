import OMAReductions.R_mo_226802_R1

open scoped BigOperators
open Polynomial

theorem OMA.solution : OMA.R_mo_226802_R1.H1 := by
  intro p hmon hodd
  refine ⟨?_, ?_⟩
  · by_contra hnot
    have ho : Odd p.natDegree := Nat.not_even_iff_odd.mp hnot
    have hc0 : p.coeff p.natDegree = 0 := hodd p.natDegree ho
    have hc1 : p.coeff p.natDegree = 1 := hmon.coeff_natDegree
    linarith
  · intro x
    rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases he : Even i
    · rw [he.neg_pow]
    · have ho : Odd i := Nat.not_even_iff_odd.mp he
      simp [hodd i ho]
