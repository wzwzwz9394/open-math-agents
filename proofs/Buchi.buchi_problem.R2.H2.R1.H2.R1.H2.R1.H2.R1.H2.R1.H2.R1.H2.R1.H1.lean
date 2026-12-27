import OMAReductions.R_Buchi_buchi_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Classical
variable {C D : Type 0} [Finite C]

private theorem _proof_7 [Fintype D] (q : D × C → ℤ) : load q = ∑ i, load (fun a => q (i,a)) := by

  let := Fintype.ofFinite C
  simp [load_eq_sum, Fintype.sum_prod_type]

end OAI.NumberTheory.Transcendence.Tensor.Diagonal

theorem OMA.solution : OMA.R_Buchi_buchi_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact @OAI.NumberTheory.Transcendence.Tensor.Diagonal._proof_7
