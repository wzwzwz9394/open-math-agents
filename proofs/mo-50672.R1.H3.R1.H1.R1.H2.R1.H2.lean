import OMAReductions.R_mo_50672_R1_H3_R1_H1_R1_H2_R1

-- Step mo-50672.R1.H3.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction mo-50672.R1.H3.R1.H1.R1.H2.R1
-- Credit: @amp2600
-- H2 := ∀ (a : ℕ → ℚ) (num den : Polynomial ℚ), den.coeff 0 ≠ 0 →     den.toPowerSeries * PowerSeries.mk a = num.toPowerSeries →       ∃ k : ℕ, ∃ B M : Matrix (Fin k) (Fin k) ℚ,         ∀ n, a n = (B * M ^ n).trace

open Finset

theorem OMA.solution : OMA.R_mo_50672_R1_H3_R1_H1_R1_H2_R1.H2 := by
  classical
  intro a num den h0 he
  let k := num.natDegree + den.natDegree + 1
  have hk : 0 < k := by unfold k; omega
  let c : ℕ → ℚ := fun j => -(den.coeff (k-j) / den.coeff 0)
  have recu (n : ℕ) : ∑ j : Fin k, a (n+j.val) * c j.val = a (n+k) := by
    have h := congrArg (PowerSeries.coeff (n+k)) he
    rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        sum_range_succ, sum_range_add] at h
    simp only [Polynomial.toPowerSeries, PowerSeries.coeff_mk, Nat.sub_self,
      Nat.add_sub_add_left, Polynomial.coeff_eq_zero_of_natDegree_lt
        (show num.natDegree < n+k from by unfold k; omega)] at h
    have hz : ∑ i ∈ range n, a i * den.coeff (n+k-i) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      have := mem_range.mp hi
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by unfold k; omega),mul_zero]
    rw [hz,zero_add] at h
    rw [Fin.sum_univ_eq_sum_range (fun j => a (n+j) * c j)]
    simp only [c, mul_neg, sum_neg_distrib, div_eq_mul_inv, ← mul_assoc, ← sum_mul]
    rw [← div_eq_mul_inv, ← neg_div, div_eq_iff h0]
    linarith only [h]
  let z : Fin k := ⟨0,hk⟩
  let B : Matrix (Fin k) (Fin k) ℚ := Matrix.of fun i j => if i = z then a j.val else 0
  let M : Matrix (Fin k) (Fin k) ℚ := Matrix.of fun i j =>
    if h : j.val+1 < k then (if i = ⟨j.val+1,h⟩ then 1 else 0) else c i.val
  have states (n : ℕ) (i j : Fin k) :
      (B * M ^ n) i j = if i = z then a (n+j.val) else 0 := by
    induction n generalizing j with
    | zero => simp [B]
    | succ n ih =>
      rw [pow_succ, ← Matrix.mul_assoc, Matrix.mul_apply]
      by_cases hi : i = z
      · simp only [ih, if_pos hi, M, Matrix.of_apply]
        by_cases hj : j.val+1 < k
        · simp only [dif_pos hj, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
          congr 1
          omega
        · simp only [dif_neg hj]
          rw [recu, show n+1+j.val = n+k by omega]
      · simp [ih,hi]
  refine ⟨k,B,M,fun n => ?_⟩
  rw [Matrix.trace]
  simp only [Matrix.diag_apply,states]
  rw [sum_ite_eq', if_pos (mem_univ z)]
  rfl
