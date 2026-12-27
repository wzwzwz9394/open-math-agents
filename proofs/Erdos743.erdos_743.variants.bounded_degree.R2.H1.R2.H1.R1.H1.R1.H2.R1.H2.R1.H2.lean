import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1

-- Step Erdos743.erdos_743.variants.bounded_degree.R2.H1.R2.H1.R1.H1.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos743.erdos_743.variants.bounded_degree.R2.H1.R2.H1.R1.H1.R1.H2.R1.H2.R1
-- Credit: @amp2600
-- H2 := ∀ (n : ℕ) (ι : Type) [Fintype ι] (R : SimpleGraph (Fin n)) (root : ι → Fin n),     (∀ X : Finset (Fin n),       (univ.filter fun j => root j ∈ X).card ≤ (univ.filter fun e => e ∈ R.edgeSet ∧ ∃ v ∈ X, v ∈ e).card) →     ∃ y : ι → Fin n, (∀ j, R.Adj (root j) (y j)) ∧       Function.Injective (fun j => s(root j, y j))

open Finset SimpleGraph
open scoped Classical

theorem OMA.solution : OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro n ι _ R root bound
  let E (j : ι) := univ.filter fun e => e ∈ R.edgeSet ∧ root j ∈ e
  have hall : ∀ I : Finset ι, I.card ≤ (I.biUnion E).card := by
    intro I
    refine le_trans ?_ (le_trans (bound (I.image root)) ?_)
    · exact card_le_card fun j hj =>
        mem_filter.mpr ⟨mem_univ _, mem_image_of_mem root hj⟩
    · apply card_le_card
      intro e he
      obtain ⟨_, heR, v, hv, heV⟩ := mem_filter.mp he
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
      exact mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨mem_univ _, heR, heV⟩⟩
  obtain ⟨f, hinj, hf⟩ := (all_card_le_biUnion_card_iff_exists_injective E).mp hall
  have hm (j : ι) : root j ∈ f j := (mem_filter.mp (hf j)).2.2
  refine ⟨fun j => Sym2.Mem.other (hm j), ?_, ?_⟩
  · intro j
    rw [← mem_edgeSet, Sym2.other_spec]
    exact (mem_filter.mp (hf j)).2.1
  · intro i j hij
    apply hinj
    exact (Sym2.other_spec (hm i)).symm.trans (hij.trans (Sym2.other_spec (hm j)))
