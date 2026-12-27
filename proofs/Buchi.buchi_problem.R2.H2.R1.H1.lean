import OMAReductions.R_Buchi_buchi_problem_R2_H2_R1

/-!
Adapted under Apache License 2.0 from:
- Evan Sinclair Smith, buchi-palomar, https://github.com/evnsnclr/buchi-palomar,
  commit 32287af3914d1b86cea20df814524c116d8d915a (Apache-2.0)
- OpenAI, openai/math (Apache-2.0)
- The Formal Conjectures Authors, google-deepmind/formal-conjectures (Apache-2.0)
Statement R2 of Buchi.buchi_problem credited to @bigdegenenergy.
This closed atomic reduction tree partitions the 637-module proof of Büchi's problem
into self-contained reductions and leaf proofs (each <= 524,288 B), replacing `diag_bound`
with explicit `BoundCore` proof terms, `scl` with elementary proofs, `opaque` with
`Classical.choose`, and `local notation`/disallowed attributes with plain Lean 4.
-/

namespace OAI.NumberTheory.ABC.Witt
open Finsupp
variable {σ τ M : Type 0} [AddCommMonoid M]

private theorem _proof_1 (v : τ → M) (φ : σ → τ) (m : σ →₀ ℕ) : weight v (mapDomain φ m) = weight (v ∘ φ) m := by

  rw [weight_apply, sum_mapDomain_index]
  · rfl
  · intro; rw [zero_nsmul]
  · intros; rw [add_nsmul]

end OAI.NumberTheory.ABC.Witt

theorem OMA.solution : OMA.R_Buchi_buchi_problem_R2_H2_R1.H1 := by
  exact @OAI.NumberTheory.ABC.Witt._proof_1
