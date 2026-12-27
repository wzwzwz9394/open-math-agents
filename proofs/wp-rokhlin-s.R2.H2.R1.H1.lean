import OMAReductions.R_wp_rokhlin_s_R2_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/Dynamics/MultipleMixing, license Apache-2.0).
This closed atomic reduction tree partitions the 13-module (~1.34 MB)
proof of Rokhlin's multiple mixing theorem into 3 reductions and 4 leaf proofs,
each <= 450 KB.
-/

namespace OAI.Rokhlin
open MeasureTheory
local instance : MeasurableSpace Circle := inferInstanceAs (MeasurableSpace (Submonoid.unitSphere ℂ))
local instance : BorelSpace Circle := inferInstanceAs (BorelSpace (Submonoid.unitSphere ℂ))
variable {I : Type}

lemma torusWord_L2_dense [Countable I] (μ : Measure (I → Circle)) [IsFiniteMeasure μ] :
    (Submodule.span ℂ (Set.range (fun w => ContinuousMap.toLp 2 μ ℂ (torusWord (I := I) w)))).topologicalClosure = ⊤ := by
  exact dense_span_continuous_toLp μ (torusWord (I := I)) torusWord_dense

end OAI.Rokhlin

theorem OMA.solution : OMA.R_wp_rokhlin_s_R2_H2_R1.H1 := by
  intro I _ μ hμ
  exact @OAI.Rokhlin.torusWord_L2_dense I _ μ hμ
