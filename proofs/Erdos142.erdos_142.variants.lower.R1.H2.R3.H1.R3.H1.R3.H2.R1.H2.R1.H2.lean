import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R3_H2_R1_H2_R1
import Mathlib
open Real

/-!
# log(3^(2^j))^ε is at least a constant times (2^j)^ε

Step H2 of reduction R1.H2.R3.H1.R3.H1.R3.H2.R1.H2.R1 of Erdős 142 (reduction by
@JordiPosthumus): for every ε > 0 there is c₂ > 0 with c₂ (2^j)^ε ≤ (log 3^(2^j))^ε for all
j ≥ 1. Elementary, with c₂ = (log 3)^ε.

Proof. log(3^(2^j)) = 2^j log 3, and (2^j log 3)^ε = (2^j)^ε (log 3)^ε because both factors
are nonnegative. So the inequality holds with equality.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R3_H2_R1_H2_R1.H2 := by
  intro ε hε
  have hl : 0 < log 3 := log_pos (by norm_num)
  refine ⟨log 3 ^ ε, rpow_pos_of_pos hl ε, fun j _ => ?_⟩
  have e : log (((3 ^ (2 ^ j) : ℕ) : ℝ)) = ((2 ^ j : ℕ) : ℝ) * log 3 := by
    rw [Nat.cast_pow, log_pow, Nat.cast_ofNat]
  rw [e, mul_rpow (Nat.cast_nonneg _) hl.le, mul_comm]
