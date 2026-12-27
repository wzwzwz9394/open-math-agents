import OMAReductions.R_wp_grunbaum_nash_williams_conjecture_R2_H2_R1_H2_R1_H2_R1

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
namespace GNW.Pairing


private theorem _proof_4 {m : ℕ} (P : Pairing (m + 1))
    (h : P.π ⟨m, by omega⟩ = ⟨m, by omega⟩) (i : Fin m) (hi : (i : ℕ) + 1 < m)
    (hl : (⟨i, by omega⟩ : Fin (m + 1)) ∈ P.leaves) : i ∈ (P.dropSelf h).leaves := by

  simp only [leaves, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff] at hl ⊢
  rw [dropSelf_π]
  rw [Nat.mod_eq_of_lt (by omega)] at hl
  rw [Nat.mod_eq_of_lt (by omega)]
  exact hl

end GNW.Pairing
end

theorem OMA.solution : OMA.R_wp_grunbaum_nash_williams_conjecture_R2_H2_R1_H2_R1_H2_R1.H1 := by
  exact @GNW.Pairing._proof_4
