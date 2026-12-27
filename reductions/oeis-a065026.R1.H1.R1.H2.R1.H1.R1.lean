import OMAReductions.R_oeis_a065026_R1_H1_R1_H2_R1
import Mathlib

/-!
# A parity-sensitive growth test for the greedy sequence A065026
Credit: @Zihanbubu. Source: https://oeis.org/A065026
For the product estimate of @kumagi. The polynomial is suggested by
Colin Barker's conjecture. Neither that conjecture nor the recurrence
is used. A single pair of global amplitude bounds would waste too much
at the initial peaks. Only odd times odd needs the higher lower bound,
and that output index is automatically odd and at least five.
-/

namespace OMA.R_oeis_a065026_R1_H1_R1_H2_R1_H1_R1
open Filter Finset OMA.S_oeis_a065026
open scoped Topology

/-- Upper envelopes by parity, including the early peaks. -/
def H1 : Prop :=
  ∀ r : ℝ, 7/4 ≤ r → r ≤ 9/5 → r^6 - 2*r^4 - 4*r^2 + 2 = 0 →
    ∀ n : ℕ, 2 ≤ n →
      (a n : ℝ) ≤ (if n%2 = 0 then (5 : ℝ)/3 else 25/12) * r^(n-1)

/-- The stronger lower envelope is only needed on odd indices from 5 on. -/
def H2 : Prop :=
  ∀ r : ℝ, 7/4 ≤ r → r ≤ 9/5 → r^6 - 2*r^4 - 4*r^2 + 2 = 0 →
    ∀ n : ℕ, 3 ≤ n →
      (if n%2 = 1 ∧ 5 ≤ n then (3 : ℝ)/2 else 6/5) * r^(n-1) ≤ a n

lemma scale : ∃ r : ℝ, 7/4 ≤ r ∧ r ≤ 9/5 ∧ r^6 - 2*r^4 - 4*r^2 + 2 = 0 := by
  let f := fun x : ℝ => x^6 - 2*x^4 - 4*x^2 + 2
  have hc : Continuous f := by unfold f; fun_prop
  have mem : (0 : ℝ) ∈ Set.Icc (f (7/4)) (f (9/5)) := by
    constructor <;> norm_num [f]
  obtain ⟨r,⟨lo,hi⟩,e⟩ := intermediate_value_Icc (by norm_num : (7 : ℝ)/4 ≤ 9/5)
    hc.continuousOn mem
  exact ⟨r,lo,hi,e⟩

lemma constants (k l : ℕ) (hk : 2 ≤ k) (hl : 2 ≤ l) :
    (if k%2 = 0 then (5 : ℝ)/3 else 25/12) *
    (if l%2 = 0 then (5 : ℝ)/3 else 25/12) ≤
    3 * (if (k+l-1)%2 = 1 ∧ 5 ≤ k+l-1 then (3 : ℝ)/2 else 6/5) := by
  split_ifs <;> first | norm_num; done | omega

theorem main : H1 → H2 → OMA.R_oeis_a065026_R1_H1_R1_H2_R1.H1 := by
  intro hi lo k l hk hl
  obtain ⟨r,h₁,h₂,h₃⟩ := scale
  have rp : 0 ≤ r := by linarith
  have h := mul_le_mul (hi r h₁ h₂ h₃ k hk) (hi r h₁ h₂ h₃ l hl)
    (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans (hi r h₁ h₂ h₃ k hk))
  rw [mul_mul_mul_comm, ← pow_add, show k-1+(l-1) = k+l-1-1 by omega] at h
  have step := mul_le_mul_of_nonneg_right (constants k l hk hl)
    (pow_nonneg rp (k+l-1-1))
  rw [mul_assoc 3] at step
  have out := (h.trans step).trans (mul_le_mul_of_nonneg_left
    (lo r h₁ h₂ h₃ (k+l-1) (by omega)) (by norm_num : (0 : ℝ) ≤ 3))
  exact_mod_cast out

end OMA.R_oeis_a065026_R1_H1_R1_H2_R1_H1_R1
