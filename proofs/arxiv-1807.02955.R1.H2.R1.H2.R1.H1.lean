import OMAReductions.R_arxiv_1807_02955_R1_H2_R1_H2_R1

/-!
Proof of `OMA.R_arxiv_1807_02955_R1_H2_R1_H2_R1.H1` (`OAI.PiExponentSeshadri.Projective._milestoneProp_2.{0}`).

By `sectionsMorphism_eq_framedAtlas`, `sectionsMorphism k s hcover` coincides with the morphism
associated to the framed coordinate atlas `atlasOfFramedSections k s U e a ha`. By `U.hom_ext`,
equality with `g` follows from checking agreement after precomposition with each chart `U.f i`,
where `CoordinateAtlas.cover_morphism` reduces the left-hand side to `coordinatesMap`, matching
`hg i`.
-/

namespace OMA.P_arxiv_1807_02955_R1_H2_R1_H2_R1_H1

open OAI.PiExponentSeshadri.Projective

private theorem H1_proof : OMA.R_arxiv_1807_02955_R1_H2_R1_H2_R1.H1 := by
  intro K σ _ X M k s hcover U e a ha g hg
  rw [sectionsMorphism_eq_framedAtlas k s hcover U e a ha]
  apply U.hom_ext
  intro i
  exact (CoordinateAtlas.cover_morphism (atlasOfFramedSections k s U e a ha) i).trans (hg i)

end OMA.P_arxiv_1807_02955_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_arxiv_1807_02955_R1_H2_R1_H2_R1.H1 :=
  OMA.P_arxiv_1807_02955_R1_H2_R1_H2_R1_H1.H1_proof
