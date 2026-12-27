import OMAReductions.R_mo_286253_R1_H1_R1

-- Step mo-286253.R1.H1.R1.H1
-- Credit: @qixingyiguan

open Cardinal

theorem OMA.solution : OMA.R_mo_286253_R1_H1_R1.H1 := by
  intro α hα
  obtain ⟨r, wo, ht⟩ := Cardinal.exists_ord_eq α
  refine ⟨r, wo, fun a => ?_⟩
  -- For an initial ordinal, every proper initial segment has smaller cardinality.
  have small : #{b // r b a} < #α := Cardinal.card_typein_lt a ht
  rw [← Cardinal.le_aleph0_iff_set_countable, ← Cardinal.lt_aleph_one_iff]
  exact small.trans_le hα
