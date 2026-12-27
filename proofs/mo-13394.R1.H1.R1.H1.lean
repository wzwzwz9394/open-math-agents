import OMAReductions.R_mo_13394_R1_H1_R1


theorem OMA.solution : OMA.R_mo_13394_R1_H1_R1.H1 := by
  intro X _ _ B C hfin ι s x M hM hweak
  let e : ↥s ≃ Fin s.card := s.equivFin
  let y : Fin s.card → X := fun j => x (e.symm j).1
  have hsum_eq : ∀ g : X → ℝ, (∑ j : Fin s.card, g (y j)) = ∑ i ∈ s, g (x i) := by
    intro g
    calc
      (∑ j : Fin s.card, g (y j)) = ∑ u : ↥s, g (x u.1) :=
        Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
      _ = ∑ i ∈ s, g (x i) := Finset.sum_coe_sort s (fun i => g (x i))
  rw [← hsum_eq (fun z => ‖B z‖ ^ 2)]
  refine hfin s.card y M hM (fun f hf => ?_)
  rw [hsum_eq (fun z => (f z) ^ 2)]
  exact hweak f hf
