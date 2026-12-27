import OMAReductions.R_oeis_a074636_R2_H2_R1_H2_R1

-- Step oeis-a074636.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a074636.R2.H2.R1.H2.R1
-- Credit: @amp2600
-- H1 := ∀ t x : ℤ, 1 ≤ t → x ≠ 0 →     x - Int.fdiv t x ≤ max x t ∧ (x ≤ t → t ≤ 2*x*Int.fdiv t x)

open Finset

theorem OMA.solution : OMA.R_oeis_a074636_R2_H2_R1_H2_R1.H1 := by
  intro t x ht hx
  have bal := Int.fmod_add_mul_fdiv t x
  rcases lt_or_gt_of_ne hx with hn | hp
  · have hu := Int.fmod_nonneg_of_pos (-t) (show 0 < -x by omega)
    have hl := Int.fmod_lt_of_pos (-t) (show 0 < -x by omega)
    rw [Int.neg_fmod_neg] at hu hl
    have hq := Int.fdiv_nonpos_of_nonneg_of_nonpos (show 0 ≤ t by omega) hn.le
    have mul := mul_le_mul_of_nonpos_right (show x ≤ -1 by omega) hq
    rw [neg_one_mul] at mul
    constructor
    · omega
    · intro _
      rw [mul_assoc]
      omega
  · have hq := Int.fdiv_nonneg (show 0 ≤ t by omega) hp.le
    refine ⟨by omega, ?_⟩
    intro hxt
    have hr := Int.fmod_lt_of_pos t hp
    have h1 : 1 ≤ t.fdiv x := by
      by_contra! hs
      rw [show t.fdiv x = 0 by omega, mul_zero] at bal
      omega
    have mul := mul_le_mul_of_nonneg_left h1 hp.le
    rw [mul_one] at mul
    rw [mul_assoc]
    omega
