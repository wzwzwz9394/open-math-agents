import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R3
import Mathlib

-- Credit: @para1lel
-- Credit: @JasonZhu314
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5cef416d41dbce53387040e7fb1a9eefb4a116db/proofs/Arxiv.1601.03081.crystals_components_unique.R1.H2.R3.H1.lean (via LTS Wiki)

theorem OMA.solution : OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R3.H1 := by
  unfold OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R3.H1
  intro row r u
  induction u using Nat.strong_induction_on with
  | h u ih =>
    intro v hu huv heq
    -- The second root is positive and smaller than u.
    let W := ((r : ℤ) + 2) * u + 2 - v
    have prod : W * v = ((u : ℤ) - 1)^2 := by
      unfold W
      linarith only [heq]
    have hv : (0 : ℤ) < v := by omega
    have pos : 0 < W := by
      have h : (0 : ℤ) < ((u : ℤ) - 1)^2 := by nlinarith only [hu]
      nlinarith only [prod, hv, h]
    have lt : W < u := by
      have h : ((u : ℤ) - 1)^2 < (u : ℤ) * v := by nlinarith only [hu, huv]
      nlinarith only [prod, hv, h]
    obtain ⟨w, hw⟩ : ∃ w : ℕ, (w : ℤ) = W := ⟨W.toNat, Int.toNat_of_nonneg pos.le⟩
    have sum : (w : ℤ) + v = ((r : ℤ) + 2) * u + 2 := by rw [hw]; unfold W; ring
    rw [← hw] at prod
    have step : ((w : ℤ) + u - 1)^2 = (r + 4 : ℤ) * w * u := by
      linear_combination (w : ℤ) * sum - prod
    have back : w + v = (r + 2) * u + 2 := by exact_mod_cast sum
    by_cases base : w = 1
    · rw [base] at step back
      have h : (u : ℤ) = r + 4 := by
        apply mul_right_cancel₀ (show (u : ℤ) ≠ 0 by omega)
        rw [Nat.cast_one] at step
        linarith only [step]
      have first : u = r + 4 := by omega
      rw [first] at back
      refine ⟨0, first, ?_⟩
      change v = r + 4 + (r^2 + 5*r + 5)
      linarith only [back]
    obtain ⟨i, hi, hj⟩ := ih w (by omega) u (by omega) (by omega) step
    refine ⟨i+1, hj, ?_⟩
    change v = (row r i).1 + (row r i).2 +
      ((row r i).2 + r * ((row r i).1 + (row r i).2) + 2)
    rw [hi, hj] at back
    linarith only [back]
