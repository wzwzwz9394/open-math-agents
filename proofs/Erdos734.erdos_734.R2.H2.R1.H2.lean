import OMAReductions.R_Erdos734_erdos_734_R2_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos734_erdos_734_R2_H2_R1.H2 := by
  intro n P linear
  classical
  let pairs := powersetCard 2 (univ : Finset (Fin n))
  let covered := fun s : Finset (Fin n) => ∃ e ∈ P, s ⊆ e
  have shadows : pairs.filter covered = P.biUnion (powersetCard 2) := by
    ext s
    simp only [pairs, covered, mem_filter, mem_powersetCard, subset_univ, true_and,
      mem_biUnion]
    exact ⟨fun ⟨hs, e, he, sub⟩ => ⟨e, he, sub, hs⟩,
      fun ⟨e, he, sub, hs⟩ => ⟨hs, e, he, sub⟩⟩
  have disj : (P : Set (Finset (Fin n))).PairwiseDisjoint (powersetCard 2) := by
    intro e he f hf ne
    apply Finset.disjoint_left.mpr
    intro s se sf
    obtain ⟨sub, hs⟩ := mem_powersetCard.mp se
    have h := (card_le_card (subset_inter sub (mem_powersetCard.mp sf).1)).trans
      (linear e he f hf ne)
    omega
  have count := card_filter_add_card_filter_not (s := pairs) covered
  rw [shadows, card_biUnion disj] at count
  simpa only [pairs, covered, card_powersetCard, card_univ, Fintype.card_fin] using count
