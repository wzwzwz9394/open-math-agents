import OMAStatements.S_oeis_a305579

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a305579.lean#L9-L17 (via LTS Wiki)
-- Original solution by @MattGaiser (PRs 91110, 91134).
-- The zeroth row entry gives parity. The strict inclusion follows from positivity.
open OMA.S_oeis_a305579

theorem OMA.solution : type_of% @OMA.S_oeis_a305579.main := by
  refine ⟨fun k hk => by simpa [row, rows] using (hk.2 0).1, fun h => ?_⟩
  exact Nat.not_succ_le_zero 0 (h ⟨0, rfl⟩ : good 0).1
