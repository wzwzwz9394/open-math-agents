import OMAReductions.R_wp_grunbaum_nash_williams_conjecture_R2_H2_R1_H2_R1

/-!
Adapted under the Apache License, Version 2.0 from
fireflySentinel-experiments/wp-open-math-problem-llm-experiment
(https://github.com/fireflySentinel-experiments/wp-open-math-problem-llm-experiment/tree/e82b1d1a946eb6dc9b2e9f09ea427e180d38e438/grunbaum-nash-williams/lean).
Original license: Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
Statement wp-grunbaum-nash-williams-conjecture credited to @Folqr.
Ported from Lean 4.35 to Lean 4.33.1 and partitioned into a closed atomic R2 reduction tree
(each file <= 524,288 B) proving OMA.S_wp_grunbaum_nash_williams_conjecture.main.
-/

section
namespace GNW.ExtData
open Classical
variable {V : Type*} {m : ℕ} (E : ExtData V m)

private theorem _proof_3 {k : ℕ} (hk : k < E.Q.length) : E.prev k ≠ E.nxt k := by

  have hL := E.two_le_length
  unfold prev nxt
  split_ifs with h1 h2 h2
  · exact fun h => E.qi_ne_ω h2 h.symm
  · omega
  · intro h; exact absurd (E.qi_inj (by omega) h2 h) (by omega)
  · exact E.qi_ne_ω (by omega)

end GNW.ExtData
end

theorem OMA.solution : OMA.R_wp_grunbaum_nash_williams_conjecture_R2_H2_R1_H2_R1.H1 := by
  exact @GNW.ExtData._proof_3
