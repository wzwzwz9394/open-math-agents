import OMAStatements.S_oeis_a025093
import Mathlib.Tactic.LinearCombination

/-!
Colin Barker conjectured the recurrence and generating function for A025093.
Source: https://oeis.org/A025093
-/

namespace A025093Proof

open OMA.S_oeis_a025093 PowerSeries

private def q0 (n k : ℕ) : ℤ :=
  ∑ i ∈ Finset.Icc 1 k, L i * (2 * ((n : ℤ) - i) + 3)

private theorem q1 (n k : ℕ) :
    q0 n (k + 1) = q0 n k + L (k + 1) * (2 * ((n : ℤ) - (k + 1 : ℕ)) + 3) := by
  unfold q0
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]

private theorem q2 (n k : ℕ) :
    q0 (n + 2) k - 2 * q0 (n + 1) k + q0 n k = 0 := by
  unfold q0
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  push_cast
  ring

private def q3 (n : ℕ) : ℤ := a (n + 2) - 2 * a (n + 1) + a n

private theorem q4 (k : ℕ) : q3 (2 * k) = -(2 * (k : ℤ) + 1) * L (k + 1) := by
  unfold q3 a
  have h₀ : (2 * k + 1) / 2 = k := by omega
  have h₁ : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  have h₂ : (2 * k + 2 + 1) / 2 = k + 1 := by omega
  rw [h₂, h₁, h₀]
  change q0 (2 * k + 2) (k + 1) - 2 * q0 (2 * k + 1) (k + 1) +
    q0 (2 * k) k = _
  rw [q1 (2 * k + 2) k, q1 (2 * k + 1) k]
  push_cast
  linear_combination q2 (2 * k) k

private theorem q5 (k : ℕ) : q3 (2 * k + 1) = (2 * (k : ℤ) + 5) * L (k + 2) := by
  unfold q3 a
  have h₀ : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  have h₁ : (2 * k + 1 + 1 + 1) / 2 = k + 1 := by omega
  have h₂ : (2 * k + 1 + 2 + 1) / 2 = k + 2 := by omega
  rw [h₂, h₁, h₀]
  change q0 ((2 * k + 1) + 2) ((k + 1) + 1) -
    2 * q0 ((2 * k + 1) + 1) (k + 1) + q0 (2 * k + 1) (k + 1) = _
  rw [q1 ((2 * k + 1) + 2) (k + 1)]
  push_cast
  linear_combination q2 (2 * k + 1) (k + 1)

private def q6 (b c : ℤ) (m : ℕ) : ℤ := (b * (m : ℤ) + c) * L m

private theorem q7 (b c : ℤ) (m : ℕ) :
    q6 b c (m + 4) - 2 * q6 b c (m + 3) - q6 b c (m + 2) +
      2 * q6 b c (m + 1) + q6 b c m = 0 := by
  have h₂ : L (m + 2) = L (m + 1) + L m := rfl
  have h₃ : L (m + 3) = L (m + 2) + L (m + 1) := rfl
  have h₄ : L (m + 4) = L (m + 3) + L (m + 2) := rfl
  unfold q6
  rw [h₄, h₃, h₂]
  push_cast
  ring

private theorem q8 (m : ℕ) :
    q3 (m + 8) - 2 * q3 (m + 6) - q3 (m + 4) +
      2 * q3 (m + 2) + q3 m = 0 := by
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · have he : m = 2 * k := by omega
    have term (j : ℕ) : q3 (m + 2 * j) = q6 (-2) 1 (k + 1 + j) := by
      rw [show m + 2 * j = 2 * (k + j) by omega, q4, q6,
        show k + j + 1 = k + 1 + j by omega]
      push_cast
      ring
    have h := q7 (-2) 1 (k + 1)
    rw [← term 4, ← term 3, ← term 2, ← term 1, ← term 0] at h
    simpa using h
  · have term (j : ℕ) : q3 (m + 2 * j) = q6 2 1 (k + 2 + j) := by
      rw [show m + 2 * j = 2 * (k + j) + 1 by omega, q5, q6,
        show k + j + 2 = k + 2 + j by omega]
      push_cast
      ring
    have h := q7 2 1 (k + 2)
    rw [← term 4, ← term 3, ← term 2, ← term 1, ← term 0] at h
    simpa using h

private theorem q9 (n : ℕ) (hn : 10 ≤ n) :
    a n = 2 * a (n - 1) + a (n - 2) - 4 * a (n - 3) + 3 * a (n - 4) - 2 * a (n - 5) -
      a (n - 6) + 4 * a (n - 7) - 3 * a (n - 8) + 2 * a (n - 9) - a (n - 10) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m + 10 := ⟨n-10,by omega⟩
  have h := q8 m
  unfold q3 at h
  simp only [Nat.add_assoc,Nat.reduceAdd,Nat.reduceSubDiff] at h ⊢
  linear_combination h

end A025093Proof

open A025093Proof PowerSeries OMA.S_oeis_a025093 in
theorem OMA.solution : type_of% @OMA.S_oeis_a025093.main := by
  refine ⟨fun n hn => q9 n (by omega),?_⟩
  ring_nf
  ext (_|n)
  · simp; decide
  simp only [map_add,map_sub,map_neg,← map_ofNat C,coeff_mul_C,
    coeff_X_pow_mul',coeff_succ_X_mul,coeff_X_pow,coeff_X,coeff_mk]
  by_cases hn : 9 ≤ n
  · simp (disch := omega) only [if_pos,if_neg]
    have h := q9 (n+1) (by omega)
    rw [Nat.add_sub_cancel] at h
    linear_combination h
  · have g : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 := by omega
    rcases g with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
