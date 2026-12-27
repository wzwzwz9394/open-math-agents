import OMAStatements.S_mo_333645
open Finset

-- Take C of maximal size with pairwise disjoint translates c+T (Set.PairwiseDisjoint);
-- maximality gives univ ⊆ C + (T - T), then card_add_le and card_sub_le.
open Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_333645.main := by
  intro G _ _ _ T p ε ⟨a, ha⟩ _ hn hm
  classical
  obtain ⟨C, hC, hmax⟩ := exists_max_image {C : Finset G | (C : Set G).PairwiseDisjoint fun c => T.image (c + ·)} card ⟨∅, by simp⟩
  simp only [mem_filter_univ] at hC hmax
  refine ⟨C, hC, (card_le_card fun x _ => ?_).trans (card_add_le.trans (Nat.mul_le_mul_left _ (card_sub_le.trans (sq _).ge))), fun c _ => by simp [← compl_filter]; linarith [sum_compl_add_sum T p]⟩
  by_contra h
  simp [mem_add, mem_sub] at h
  exact (hmax _ (coe_insert x C ▸ hC.insert fun d hd _ => disjoint_left.2 fun y hy hy' => by simp at hy hy'; exact h d hd _ hy' _ hy (by abel))).not_gt (card_lt_card (ssubset_insert fun hx => h x hx a ha a ha (by simp)))
