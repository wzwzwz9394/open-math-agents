import OMAReductions.R_arxiv_2101_03537_R2
import Mathlib

-- Credit: @KoaOkano
-- Credit: @xterLeVrai (shortening)

open Finset

theorem OMA.solution : OMA.R_arxiv_2101_03537_R2.H1 := by
  intro m n K G S T _ rows
  let c j := K * (S.filter fun i => G i j = true).card
  let V := T.filter fun j => c j ≤ S.card
  have sub : V ⊆ T := filter_subset _ _
  have half : T.card ≤ 2 * V.card := by
    let D := T.filter fun j => ¬ c j ≤ S.card
    have part : V.card + D.card = T.card := card_filter_add_card_filter_not _
    by_contra! h
    have lt : D.card * (2*S.card) < S.card * T.card := calc
      _ = ∑ _ ∈ D, 2*S.card := by simp
      _ < ∑ j ∈ D, 2*c j := sum_lt_sum_of_nonempty (card_pos.mp (by omega))
        fun j hj => Nat.mul_lt_mul_of_pos_left (not_le.mp (mem_filter.mp hj).2) (by decide)
      _ ≤ ∑ j ∈ T, 2*c j := sum_le_sum_of_subset (filter_subset _ _)
      _ = ∑ i ∈ S, 2*K * (T.filter fun j => G i j = true).card := by
        simp only [c, card_filter, ← mul_sum, mul_assoc]
        rw [sum_comm]
      _ ≤ ∑ _ ∈ S, T.card := sum_le_sum fun i hi => (rows i hi).le
      _ = _ := by simp
    nlinarith only [lt, Nat.mul_le_mul_left S.card (show T.card ≤ 2*D.card by omega)]
  refine ⟨V, sub, half, ?_, fun j hj => (mem_filter.mp hj).2⟩
  intro i hi
  have h := card_le_card (filter_subset_filter (fun j => G i j = true) sub)
  have u := (Nat.mul_le_mul_left (2*K) h).trans (rows i hi).le
  rw [mul_assoc] at u
  omega
