import OMAReductions.R_mo_350448_R1_H1_R1

-- Step mo-350448.R1.H1.R1.H1: hypothesis H1 of reduction mo-350448.R1.H1.R1
-- Credit: @Stewasev

open OMA.S_mo_350448 in
theorem OMA.solution : OMA.R_mo_350448_R1_H1_R1.H1 := by
  rintro ⟨k, hk, hb⟩
  have hp : 0 < Real.sqrt k := Real.sqrt_pos.mpr (by exact_mod_cast hk)
  refine ⟨1 / Real.sqrt k, div_pos one_pos hp, ?_⟩
  intro G _ _ hc
  have hs : (0 : ℝ) ≤ (Sid G : ℝ) := Nat.cast_nonneg _
  have h := hb G hc
  have hq : Real.sqrt (Fintype.card G) ≤ Real.sqrt k * (Sid G : ℝ) := by
    rw [← Real.sqrt_sq hs, ← Real.sqrt_mul (Nat.cast_nonneg k)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast h)
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hp]
  nlinarith [hq]
