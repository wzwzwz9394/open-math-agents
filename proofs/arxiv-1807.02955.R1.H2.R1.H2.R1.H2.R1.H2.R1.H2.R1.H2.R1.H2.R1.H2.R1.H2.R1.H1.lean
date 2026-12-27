import OMAReductions.R_arxiv_1807_02955_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, "The irrationality exponent of pi is 2" (2026),
repo https://github.com/openai/math, commit 3344da59991ed94f9ba711217b29c1d760badfa6,
path lean/OAI/NumberTheory/PiExponent, license Apache-2.0.
Statement arxiv-1807.02955 credited to @faddat; reduction R1 credited to @bigdegenenergy.
This closed atomic reduction tree partitions the 839-module (4.1 MB) formal proof of
`PiEventualLowerBound` and `AnalyticAggregateStatement` into 9 reductions and 10 leaf proofs (each <= 460 KB).
-/

universe u
namespace OAI.PiExponent.LocalSectionOrder
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames

private theorem _proof_9 {A : Type u} [CommRing A] {M : (Spec (CommRingCat.of A)).Modules}
    (e f : M ≅ O (Spec (CommRingCat.of A)))
    (s : O (Spec (CommRingCat.of A)) ⟶ M) : zeroScheme e s = zeroScheme f s := by

  unfold zeroScheme
  rw [zeroIdeal_frame_independent e f]

end OAI.PiExponent.LocalSectionOrder

theorem OMA.solution : OMA.R_arxiv_1807_02955_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact @OAI.PiExponent.LocalSectionOrder._proof_9.{0}
