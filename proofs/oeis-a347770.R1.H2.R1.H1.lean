import OMAReductions.R_oeis_a347770_R1_H2_R1

-- Source: https://oeis.org/A347770 (Sudharsan Rajendiran)
-- Credit: @damred
open OMA.S_oeis_a347770

-- Each odd square below 301 reaches a fixed point by the eighth step.
-- The orbit of 25 stabilizes at 6, while the others stabilize at 0.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem stabilizes :
    ∀ i : Fin 18, (i.val * i.val) % 2 = 1 →
      s (s^[8] (i.val * i.val)) = s^[8] (i.val * i.val) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a347770_R1_H2_R1.H1 := by
  rintro n k j hn hk hperiod htwo hodd ⟨a, rfl⟩
  have ha : a < 18 := by
    by_contra! h
    have low : 18 * 18 ≤ a * a := Nat.mul_le_mul h h
    omega
  have hfix : s (s^[8] (a * a)) = s^[8] (a * a) :=
    stabilizes ⟨a, ha⟩ (Nat.odd_iff.mp hodd)
  have heq : s^[8] (a * a) = a * a := by
    calc
      _ = s^[k * 8 - 8] (s^[8] (a * a)) := (Function.iterate_fixed hfix _).symm
      _ = s^[k * 8] (a * a) := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega : 8 ≤ k * 8)]
      _ = a * a := by
        rw [Function.iterate_mul]
        exact Function.iterate_fixed hperiod 8
  rw [heq] at hfix
  exact False.elim (htwo (by rw [hfix, hfix]))
