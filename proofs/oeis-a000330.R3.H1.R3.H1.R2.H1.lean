import OMAReductions.R_oeis_a000330_R3_H1_R3_H1_R2

-- Step oeis-a000330.R3.H1.R3.H1.R2.H1: hypothesis H1 of reduction oeis-a000330.R3.H1.R3.H1.R2
-- Credit: @Cameron-Lyons (witness for 5323 in proofs/oeis-a000330.R3.H1.R1.H2.lean on upstream main,
--   triple (-7531886055067, -42268493457962, 42348061588074), giving t = a + b + c + 1 and d = t - a)
-- Credit: @ihor-sokoliuk (reduction oeis-a000330.R3.H1.R3.H1.R2, PR #324971)
-- Credit: @bdolan02 (direct arithmetic certificate for this step)
-- H1 := ∃ t : ℤ, 4 ≤ t % 8 ∧ t % 9 ≠ 3 ∧ t % 9 ≠ 8 ∧ t % 5 ≠ 0 ∧ t % 5 ≠ 3 ∧ t % 7 ≠ 3 ∧
--   let m := generalizedPolygonalPyramidal 4 t - 5323
--   ∃ d ∈ m.divisors, d.natAbs ^ 3 ≤ m.natAbs ∧
--     let D := (2*t+1-d)^2 - 4*(m/d)
--     D.sqrt * D.sqrt = D

open OMA.S_oeis_a000330

theorem OMA.solution : OMA.R_oeis_a000330_R3_H1_R3_H1_R2.H1 := by
  refine ⟨-7452317924954, by decide, by decide, by decide, by decide, by decide, by decide,
    79568130113, ?_, by decide +kernel, ?_⟩
  · exact Int.mem_divisors.mpr
      ⟨⟨-1733858754735998311380028224, by decide +kernel⟩, by decide +kernel⟩
  · exact (Int.exists_mul_self _).mp ⟨84616555046036, by decide +kernel⟩
