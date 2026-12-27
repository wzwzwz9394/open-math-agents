import OMAReductions.R_arxiv_1807_02955_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, "The irrationality exponent of pi is 2" (2026),
repo https://github.com/openai/math, commit 3344da59991ed94f9ba711217b29c1d760badfa6,
path lean/OAI/NumberTheory/PiExponent, license Apache-2.0.
Statement arxiv-1807.02955 credited to @faddat; reduction R1 credited to @bigdegenenergy.
This closed atomic reduction tree partitions the 839-module (4.1 MB) formal proof of
`PiEventualLowerBound` and `AnalyticAggregateStatement` into 9 reductions and 10 leaf proofs (each <= 460 KB).
-/


namespace OAI.PiExponent.PowerCover
variable {σ k : Type*} [Fintype σ] [CommSemiring k]

private theorem _proof_4 (w : σ → ℕ) (hw : ∀ i, 0 < w i) : Function.Injective (powerSubstitution (k := k) w) := by

  rw [powerSubstitution_eq_mapDomainAlgHom]
  exact AddMonoidAlgebra.mapDomain_injective (scale_injective w hw)

end OAI.PiExponent.PowerCover

theorem OMA.solution : OMA.R_arxiv_1807_02955_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact @OAI.PiExponent.PowerCover._proof_4.{0, 0}
