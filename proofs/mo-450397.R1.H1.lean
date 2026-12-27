import OMAReductions.R_mo_450397_R1

open OMA.S_mo_450397

theorem OMA.solution : OMA.R_mo_450397_R1.H1 := by
  refine ⟨fun n G ⟨e⟩ => Finite.of_equiv (Fin n) e.symm, fun G₁ G₂ _ _ ⟨iso⟩ => ?_⟩
  constructor
  · rintro ⟨F, L, fF, fL, nfF, nfL, algFL, hgal, hunr, ⟨e⟩, hmax⟩
    exact ⟨F, L, fF, fL, nfF, nfL, algFL, hgal, hunr, ⟨e.trans iso⟩, hmax⟩
  · rintro ⟨F, L, fF, fL, nfF, nfL, algFL, hgal, hunr, ⟨e⟩, hmax⟩
    exact ⟨F, L, fF, fL, nfF, nfL, algFL, hgal, hunr, ⟨e.trans iso.symm⟩, hmax⟩
