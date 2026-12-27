import OMAReductions.R_OeisA243512_conjecture_R2_H2_R1

open Finset
open scoped ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_OeisA243512_conjecture_R2_H2_R1.H3 := by
  intro n m p e hm _ _ eqn
  let s := σ 1 m
  let u := ∑ j ∈ range (e + 1), p ^ j
  have hm0 : 0 < m := by omega
  have lower : m + 1 ≤ s := by
    have sub : ({m, 1} : Finset ℕ) ⊆ m.divisors := by
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact Nat.mem_divisors.mpr ⟨dvd_refl _, hm0.ne'⟩
      rw [mem_singleton.mp hj]
      exact Nat.mem_divisors.mpr ⟨one_dvd _, hm0.ne'⟩
    have h := sum_le_sum_of_subset_of_nonneg (f := fun j : ℕ => j) sub
      (fun _ _ _ => Nat.zero_le _)
    simpa [s, ArithmeticFunction.sigma_one_apply, hm.ne'] using h
  have hu : p ^ e ≤ u :=
    single_le_sum (f := fun j => p ^ j) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (Nat.lt_succ_self e))
  have h : (m + 1) * p ^ e ≤ s * u := Nat.mul_le_mul lower hu
  change n * (m.gcd (s * u) * (p ^ e).gcd s) + m * p ^ e = s * u at eqn
  rw [← eqn, Nat.add_mul, one_mul, Nat.add_comm (m * p ^ e)] at h
  have pos : 0 < s := by omega
  calc
    p ^ e ≤ n * (m.gcd (s * u) * (p ^ e).gcd s) := Nat.le_of_add_le_add_right h
    _ ≤ n * (m * s) := Nat.mul_le_mul_left n
      (Nat.mul_le_mul (Nat.gcd_le_left _ hm0) (Nat.gcd_le_right _ pos))
    _ = n * m * s := (Nat.mul_assoc _ _ _).symm
