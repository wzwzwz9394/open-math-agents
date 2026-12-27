import OMAReductions.R_mo_485683_R1
import Mathlib

-- Credit: @longvvy
-- Credit: @bigdegenenergy
-- Credit: @xterLeVrai (shortening)

open OMA.S_mo_485683

theorem OMA.solution : OMA.R_mo_485683_R1.H1 := by
  intro G N a T
  have : IsClosed (N.toStarSubalgebra : Set (Op G ℕ)) := by
    simpa [N.centralizer_centralizer] using
      (Set.centralizer (N : Set (Op G ℕ))).isClosed_centralizer
  let : CStarAlgebra N.toStarSubalgebra := StarSubalgebra.cstarAlgebra N.toStarSubalgebra
  refine ⟨fun hT ↦ ?_, (StarAlgEquiv.norm_map a T).le⟩
  have h : IsSelfAdjoint T := Subtype.ext hT.isSelfAdjoint
  let ι := N.toStarSubalgebra.subtype
  have hs : SpectrumRestricts T ContinuousMap.realToNNReal := by
    rw [SpectrumRestricts.nnreal_iff, ← h.map_spectrum_real ι Subtype.coe_injective]
    exact SpectrumRestricts.nnreal_iff.mp hT.spectrumRestricts
  obtain ⟨X, hx, -, hsq⟩ := CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts h hs
  have he : star X * X = T := by rw [hx.star_eq, hsq]
  change (ι (a T)).IsPositive
  rw [← he, map_mul, map_star, map_mul, map_star]
  exact (ι (a X)).isPositive_adjoint_comp_self
