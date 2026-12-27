import OMAReductions.R_mo_508230_R1

open OMA.S_mo_508230

theorem OMA.solution : OMA.R_mo_508230_R1.H1 := by
  refine ⟨fun K hK => ?_, fun X _ _ _ orbit hdense hfin => ?_⟩
  · refine hK.of_isClosed_subset isClosed_frontier ?_
    calc frontier K ⊆ closure K := frontier_subset_closure
      _ = K := hK.isClosed.closure_eq
  · have hcl : closure (Set.range orbit) = Set.range orbit := hfin.isClosed.closure_eq
    rw [hdense.closure_range] at hcl
    have huniv : (Set.univ : Set X).Finite := hcl ▸ hfin
    haveI : Finite X := Set.finite_univ_iff.mp huniv
    exact not_finite X
