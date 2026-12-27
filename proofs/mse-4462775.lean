import OMAStatements.S_mse_4462775

-- Original solution by @lucasfreund2-cmd (#7375), with later versions
-- by @VestigeClub (#11036) and @futurum-dev (#11327).
-- The open mapping theorem makes D a neighborhood of zero,
-- so the same compact set witnesses compactness of the identity of Y.
open Filter
theorem OMA.solution : type_of% @OMA.S_mse_4462775.main := by
  intro 𝕜 X Y _ _ _ _ _ _ _ T h ⟨D, k, s⟩
  have b := Metric.ball_mem_nhds (0 : X) one_pos
  let L : X →L[𝕜] Y := ⟨T, IsCompactOperator.continuous
    ⟨D, k, mem_of_superset b (Set.image_subset_iff.mp s)⟩⟩
  exact .of_isCompactOperator_id ⟨D, k, by
    simpa using mem_of_superset ((L.isOpenMap h).image_mem_nhds b) s⟩
