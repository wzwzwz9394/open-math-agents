import OMAReductions.R_Erdos597_erdos_597_variants_baumgartner_R1_H1_R1

open Cardinal Ordinal Set

theorem OMA.solution : OMA.R_Erdos597_erdos_597_variants_baumgartner_R1_H1_R1.H3 := by
  unfold OMA.R_Erdos597_erdos_597_variants_baumgartner_R1_H1_R1.H3
  rw [← ord_aleph]
  intro W e t
  letI := Cardinal.noMaxOrder (aleph0_le_aleph (1 : Ordinal.{0}))
  obtain ⟨u, htu⟩ := exists_gt t
  by_contra! h
  have small := Cardinal.mk_Iio_lt u (by simp [W])
  apply small.not_ge
  exact ⟨⟨fun x => ⟨e x, (h x).trans_lt htu⟩, fun _ _ eq =>
    e.injective (congrArg Subtype.val eq)⟩⟩
