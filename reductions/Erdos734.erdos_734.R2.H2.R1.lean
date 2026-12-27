import OMAReductions.R_Erdos734_erdos_734_R2

/-!
Maximize the pair weight of a linear family of proper cliques of order at least
three under size quotas. A deficit within one quota suffices. The second step
is finite double counting: the two-element shadows are disjoint, so the
deficit counts the edges that can be inserted as blocks of order two.
-/

namespace OMA.R_Erdos734_erdos_734_R2_H2_R1

open Filter Finset

/-- A packing problem with a scalar objective and no covering constraints. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ᶠ n : ℕ in atTop,
    ∃ (P : Finset (Finset (Fin n))) (d : ℕ),
      (∀ e ∈ P, 3 ≤ e.card ∧ e.card < n) ∧
      (∀ e ∈ P, ∀ f ∈ P, e ≠ f → (e ∩ f).card ≤ 1) ∧
      (∀ t : ℕ, {e ∈ P | e.card = t}.card ≤ d) ∧
      d ^ 2 ≤ C * n ∧ n.choose 2 ≤ (∑ e ∈ P, e.card.choose 2) + d

/-- Count the complement of the union of the disjoint pair shadows. -/
def H2 : Prop :=
  ∀ (n : ℕ) (P : Finset (Finset (Fin n))),
    (∀ e ∈ P, ∀ f ∈ P, e ≠ f → (e ∩ f).card ≤ 1) →
    (∑ e ∈ P, e.card.choose 2) +
      {s ∈ powersetCard 2 (univ : Finset (Fin n)) | ¬ ∃ e ∈ P, s ⊆ e}.card =
      n.choose 2

theorem main : H1 → H2 → OMA.R_Erdos734_erdos_734_R2.H2 := by
  rintro ⟨C, hC⟩ count
  refine ⟨C, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 3] with n hn hn3
  obtain ⟨P, d, sizes, linear, quota, bound, weight⟩ := hn
  let L := {s ∈ powersetCard 2 (univ : Finset (Fin n)) | ¬ ∃ e ∈ P, s ⊆ e}
  have small : L.card ≤ d := by
    apply Nat.le_of_add_le_add_left
    exact (count n P linear).le.trans weight
  have leave : ∀ s : Finset (Fin n), s ∈ L ↔ s.card = 2 ∧ ¬ ∃ e ∈ P, s ⊆ e := by
    intro s
    simp only [L, mem_filter, mem_powersetCard, subset_univ, true_and]
  refine ⟨P ∪ L, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro e he
    rcases mem_union.mp he with hp | hl
    · exact le_trans (by decide : 2 ≤ 3) (sizes e hp).1
    · exact ((leave e).mp hl).1.ge
  · intro s hs
    have eq_of_leave : ∀ f ∈ L, s ⊆ f → f = s := by
      intro f hf sub
      exact (eq_of_subset_of_card_le sub (((leave f).mp hf).1.trans hs.symm).le).symm
    by_cases cov : ∃ e ∈ P, s ⊆ e
    · obtain ⟨e, he, se⟩ := cov
      refine ⟨e, ⟨mem_union_left _ he, se⟩, ?_⟩
      rintro f ⟨hf, sf⟩
      rcases mem_union.mp hf with hp | hl
      · by_contra ne
        have h := (card_le_card (subset_inter sf se)).trans (linear f hp e he ne)
        omega
      · obtain rfl := eq_of_leave f hl sf
        exact False.elim (((leave _).mp hl).2 ⟨e, he, se⟩)
    · refine ⟨s, ⟨mem_union_right _ ((leave s).mpr ⟨hs, cov⟩), Subset.rfl⟩, ?_⟩
      rintro f ⟨hf, sf⟩
      rcases mem_union.mp hf with hp | hl
      · exact False.elim (cov ⟨f, hp, sf⟩)
      · exact eq_of_leave f hl sf
  · intro e he
    rcases mem_union.mp he with hp | hl
    · exact (sizes e hp).2
    · rw [((leave e).mp hl).1]
      omega
  · intro t
    apply le_trans _ bound
    apply Nat.pow_le_pow_left
    by_cases ht : t = 2
    · apply le_trans _ small
      apply card_le_card
      intro e he
      obtain ⟨hm, hsize⟩ := mem_filter.mp he
      rcases mem_union.mp hm with hp | hl
      · have := (sizes e hp).1
        omega
      · exact hl
    · apply le_trans _ (quota t)
      apply card_le_card
      intro e he
      obtain ⟨hm, hsize⟩ := mem_filter.mp he
      refine mem_filter.mpr ⟨?_, hsize⟩
      rcases mem_union.mp hm with hp | hl
      · exact hp
      · exact False.elim (ht (hsize.symm.trans ((leave e).mp hl).1))

end OMA.R_Erdos734_erdos_734_R2_H2_R1
