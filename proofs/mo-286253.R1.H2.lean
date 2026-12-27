import OMAReductions.R_mo_286253_R1

-- Step mo-286253.R1.H2: hypothesis H2 of reduction mo-286253.R1
-- Credit: @amp2600
-- H2 := ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X],     ∀ I : Set (Set X), IsBorelSigmaIdeal I →       (∀ C : Set (Set X), (∀ A ∈ C, MeasurableSet A ∧ A ∈ I) → ⋃₀ C = Set.univ →         ∃ D : Set (Set X), #D ≤ #C ∧ (∀ A ∈ D, MeasurableSet A ∧ A ∈ I) ∧           D.PairwiseDisjoint id ∧ ⋃₀ D = Set.univ) →       covDisjoint I ≤ cov I

open Finset
open Cardinal OMA.S_mo_286253

theorem OMA.solution : OMA.R_mo_286253_R1.H2 := by
  intro X _ _ _ _ I hI refineCover
  -- The Borel base gives a cover without choosing a minimal family.
  let C := {A : Set X | MeasurableSet A ∧ A ∈ I}
  have full : ⋃₀ C = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    have hx : x ∈ ⋃₀ I := by rw [hI.2.2.2.2]; trivial
    obtain ⟨A, hA, xa⟩ := hx
    obtain ⟨B, hB, measurable, sub⟩ := hI.2.2.2.1 A hA
    exact ⟨B, ⟨measurable, hB⟩, sub xa⟩
  unfold cov
  refine le_csInf ⟨Cardinal.mk C, C, rfl, fun _ h => h, full⟩ ?_
  rintro κ ⟨E, rfl, hE, cover⟩
  obtain ⟨D, le, borel, disj, all⟩ := refineCover E hE cover
  unfold covDisjoint
  exact le_trans (csInf_le (OrderBot.bddBelow _) ⟨D, rfl, borel, disj, all⟩) le
