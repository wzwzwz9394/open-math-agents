import OMAReductions.R_LittlewoodConjecture_littlewood_conjecture_R2
import Mathlib.Tactic

-- Reduction LittlewoodConjecture.littlewood_conjecture.R2.H2.R2 of step LittlewoodConjecture.littlewood_conjecture.R2.H2
-- Credit: @TheBeems

namespace OMA.R_LittlewoodConjecture_littlewood_conjecture_R2_H2_R2

theorem combine {M T U V d x y n : ℝ}
    (hM : 0 < M) (hT : 0 < T) (hV : 0 < V)
    (hd : 0 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h₁ : 4 * M^2 * T^3 * U * V * d ≤ 1)
    (hn : n ≤ 2 * M * T^2 * U * V)
    (h₂ : 2 * M * T * U * x ≤ 1)
    (h₃ : V * y ≤ U * x + n * d) : M * (n * x * y) ≤ 1 := by
  have hnx : n * x ≤ T * V := calc
    n * x ≤ (2 * M * T^2 * U * V) * x := mul_le_mul_of_nonneg_right hn hx
    _ = (T * V) * (2 * M * T * U * x) := by ring
    _ ≤ (T * V) * 1 := mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = T * V := mul_one _
  have he : (2 * M * T) * (n * d) ≤ 1 := calc
    (2 * M * T) * (n * d) ≤ (2 * M * T) * ((2 * M * T^2 * U * V) * d) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn hd) (by positivity)
    _ = 4 * M^2 * T^3 * U * V * d := by ring
    _ ≤ 1 := h₁
  have hs := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 2 * M * T by positivity)
  have hmy : M * T * V * y ≤ 1 := by linarith only [hs, he, h₂]
  calc
    M * (n * x * y) ≤ M * ((T * V) * y) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnx hy) hM.le
    _ = M * T * V * y := by ring
    _ ≤ 1 := hmy

-- Dual multiplicative approximation. Orient so B is nonzero.
-- The weight max 1 |A| includes forms supported on one coordinate.
def H1 : Prop :=
  ∀ a b : ℝ, ∀ K : ℝ, 0 < K →
    ∃ s t : ℝ, ((s = a ∧ t = b) ∨ (s = b ∧ t = a)) ∧
    ∃ A B C : ℤ, B ≠ 0 ∧
      K * max 1 |(A : ℝ)| * |(B : ℝ)| * |A * s + B * t - C| ≤ 1

-- Finite transference for any linear form. Set L = 2 M T max(1,|A|).
-- Classify k = 0,...,L |B| by the fractional part of k T s in L bins
-- and k T C - A floor(k T s) modulo |B|. A collision gives n = T
-- times the index difference. The floor difference p is nearest since
-- 1/L ≤ 1/2, and B divides n C - A p, giving the second estimate.
def H2 : Prop :=
  ∀ (s t : ℝ) (A B C : ℤ), B ≠ 0 → ∀ M T : ℕ, 0 < M → 0 < T →
    ∃ n : ℕ, T ≤ n ∧
      (n : ℝ) ≤ 2 * (M : ℝ) * (T : ℝ)^2 * max 1 |(A : ℝ)| * |(B : ℝ)| ∧
      2 * (M : ℝ) * T * max 1 |(A : ℝ)| * distToNearestInt (n * s) ≤ 1 ∧
      |(B : ℝ)| * distToNearestInt (n * t) ≤
        max 1 |(A : ℝ)| * distToNearestInt (n * s) + n * |A * s + B * t - C|

theorem main : H1 → H2 → OMA.R_LittlewoodConjecture_littlewood_conjecture_R2.H2 := by
  intro dual transfer a b m N
  let M := m + 1
  let T := N + 1
  have hm : 0 < M := Nat.succ_pos _
  have ht : 0 < T := Nat.succ_pos _
  have hm' : (0 : ℝ) < M := by exact_mod_cast hm
  have ht' : (0 : ℝ) < T := by exact_mod_cast ht
  obtain ⟨s, t, hor, A, B, C, hb, small⟩ :=
    dual a b (4 * (M : ℝ)^2 * (T : ℝ)^3) (by positivity)
  obtain ⟨n, lower, upper, hfirst, hsecond⟩ := transfer s t A B C hb M T hm ht
  have hv : 0 < |(B : ℝ)| := abs_pos.mpr (by exact_mod_cast hb)
  have h := combine hm' ht' hv (abs_nonneg _) (distToNearestInt_nonneg _)
    (distToNearestInt_nonneg _) small upper hfirst hsecond
  refine ⟨n, le_trans (Nat.le_succ N) lower, ?_⟩
  rw [show (m : ℝ) + 1 = (M : ℝ) by simp [M]]
  rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · rw [mul_right_comm (n : ℝ)]
    exact h

end OMA.R_LittlewoodConjecture_littlewood_conjecture_R2_H2_R2
