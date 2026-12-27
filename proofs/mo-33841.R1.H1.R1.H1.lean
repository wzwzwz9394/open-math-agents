import OMAReductions.R_mo_33841_R1_H1_R1


theorem OMA.solution : OMA.R_mo_33841_R1_H1_R1.H1 := by
  intro N _ hcontr hncomp
  have : ContractibleSpace N := hcontr
  have hpath : PathConnectedSpace N := inferInstance
  have hconn : ConnectedSpace N := inferInstance
  have hinf : Infinite N := by
    rw [← not_finite_iff_infinite]
    intro hfin
    have : Finite N := hfin
    exact hncomp ⟨Set.finite_univ.isCompact⟩
  exact ⟨hpath, hconn, hinf⟩
