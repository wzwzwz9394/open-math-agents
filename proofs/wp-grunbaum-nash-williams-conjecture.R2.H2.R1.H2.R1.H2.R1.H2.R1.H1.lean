import OMAReductions.R_wp_grunbaum_nash_williams_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1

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
namespace GNW.PGraph
open Classical
variable {V W : Type*}
variable [DecidableEq W] (P : PGraph V)
variable (f : V → W) (hf : Set.InjOn f ↑P.verts)

private theorem _proof_5 {u : V} (hu : u ∈ P.verts) (y : W) : (P.mapOn f hf).adj (f u) y ↔ ∃ v, f v = y ∧ P.adj u v := by

  constructor
  · rintro ⟨u', v, hu', rfl, h⟩
    rw [hf (P.adj_mem h) hu hu'] at h
    exact ⟨v, rfl, h⟩
  · rintro ⟨v, rfl, h⟩
    exact P.mapOn_adj_of_adj f hf h

end GNW.PGraph
end

theorem OMA.solution : OMA.R_wp_grunbaum_nash_williams_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact @GNW.PGraph._proof_5
