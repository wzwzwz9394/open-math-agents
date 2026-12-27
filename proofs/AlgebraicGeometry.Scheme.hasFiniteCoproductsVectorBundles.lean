import FormalConjectures.Paper.HartshorneConjecture
import Mathlib

/-
Direct sums of bundles. Construct the binary cofan in the induced category
itself and use the universal property for carriers to define its desc.
This avoids introducing or lifting along a fully faithful functor.
The rank calculations and the empty free sheaf use the previous proof,
originally credited to @Minimisthupper.
-/
-- Source: https://stacks.math.columbia.edu/tag/01C5
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/49937e713954df6c7fa7e3d9d683fa31c0ea0b5c/proofs/AlgebraicGeometry.Scheme.hasFiniteCoproductsVectorBundles.lean (via LTS Wiki)

noncomputable section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace SheafOfModules

universe u
variable (S : Scheme.{u})

private instance (W : S.Opens) : (overFunctor S.ringCatSheaf W).IsLeftAdjoint :=
  inferInstanceAs (pushforward (𝟙 (S.ringCatSheaf.over W))).IsLeftAdjoint

private lemma free_empty_rank :
    IsVectorBundleWithRank (J := Opens.grothendieckTopology S)
      (free (R := S.ringCatSheaf) PEmpty.{u + 1}) 0 := by
  let D : (free (R := S.ringCatSheaf) PEmpty.{u + 1}).FiniteRankVectorBundleData :=
    { OpensIndex := PUnit.{u + 1}
      opens := fun _ => ⊤
      coversTop := by simp [Opens.coversTop_iff, IsOpenCover]
      BasisIndex := fun _ => PEmpty.{u + 1}
      locallyFree := fun _ => (mapFreeIso (overFunctor S.ringCatSheaf ⊤) _ (Iso.refl _)).symm
      finite := fun _ => inferInstance }
  exact { exists_vector_bundle_data := ⟨D, fun _ => Nat.card_of_isEmpty⟩ }

private def restrictTrivialization {M : S.Modules} (D : M.FiniteRankVectorBundleData)
    (i : D.OpensIndex) {W : S.Opens} (h : W ≤ D.opens i) :
    M.over W ≅ free (D.BasisIndex i) :=
  let f : W ⟶ D.opens i := homOfLE h
  ((overFunctorMap S.ringCatSheaf f).app M).symm ≪≫
    (overMap S.ringCatSheaf f).mapIso (D.locallyFree i) ≪≫
    (mapFreeIso (overMap S.ringCatSheaf f) _ (overMapUnitIso f).symm).symm

private lemma coprod_rank {M N : S.Modules} {m n : ℕ}
    (hM : IsVectorBundleWithRank (J := Opens.grothendieckTopology S) M m)
    (hN : IsVectorBundleWithRank (J := Opens.grothendieckTopology S) N n) :
    IsVectorBundleWithRank (J := Opens.grothendieckTopology S) (M ⨿ N) (m + n) := by
  obtain ⟨DM, hDM⟩ := hM.exists_vector_bundle_data
  obtain ⟨DN, hDN⟩ := hN.exists_vector_bundle_data
  have := DM.finite
  have := DN.finite
  let D : (M ⨿ N).FiniteRankVectorBundleData :=
    { OpensIndex := DM.OpensIndex × DN.OpensIndex
      opens := fun p => DM.opens p.1 ⊓ DN.opens p.2
      coversTop := by
        rw [Opens.coversTop_iff, IsOpenCover, ← iSup_inf_iSup]
        rw [(Opens.coversTop_iff S _).mp DM.coversTop, (Opens.coversTop_iff S _).mp DN.coversTop, inf_top_eq]
      BasisIndex := fun p => DM.BasisIndex p.1 ⊕ DN.BasisIndex p.2
      locallyFree := fun p =>
        (PreservesColimitPair.iso (overFunctor S.ringCatSheaf (DM.opens p.1 ⊓ DN.opens p.2)) M N).symm ≪≫
          coprod.mapIso (restrictTrivialization S DM p.1 inf_le_left)
            (restrictTrivialization S DN p.2 inf_le_right) ≪≫ freeSumIso _ _
      finite := fun _ => inferInstance }
  refine { exists_vector_bundle_data := ⟨D, fun p => ?_⟩ }
  simp [D, Nat.card_sum, hDM, hDN]

private lemma finite_sums : HasFiniteCoproducts S.VectorBundles := by
  refine @CategoryTheory.hasFiniteCoproducts_of_has_binary_and_initial S.VectorBundles _ ?_ ?_
  · refine @hasBinaryCoproducts_of_hasColimit_pair S.VectorBundles _ ?_
    intro X Y
    let B : S.VectorBundles :=
      ⟨X.carrier ⨿ Y.carrier, X.rank + Y.rank,
        coprod_rank S X.isLocallyFreeFiniteConstantRank Y.isLocallyFreeFiniteConstantRank⟩
    refine ⟨⟨BinaryCofan.mk (⟨coprod.inl⟩ : X ⟶ B) (⟨coprod.inr⟩ : Y ⟶ B),
      BinaryCofan.isColimitMk (fun s => ⟨coprod.desc s.inl.hom s.inr.hom⟩)
        (fun s => InducedCategory.hom_ext (coprod.inl_desc ..))
        (fun s => InducedCategory.hom_ext (coprod.inr_desc ..)) ?_⟩⟩
    intro s f h k
    exact InducedCategory.hom_ext (coprod.hom_ext
      ((congrArg (·.hom) h).trans (coprod.inl_desc ..).symm)
      ((congrArg (·.hom) k).trans (coprod.inr_desc ..).symm))
  · let Z : S.VectorBundles := ⟨_, 0, free_empty_rank S⟩
    let e (Y : S.VectorBundles) : (Z ⟶ Y) ≃ (PEmpty.{u + 1} → Y.carrier.sections) :=
      InducedCategory.homEquiv.trans (freeHomEquiv _)
    have (Y : S.VectorBundles) : Unique (Z ⟶ Y) := (e Y).unique
    exact hasInitial_of_unique Z

theorem OMA.solution : type_of% @AlgebraicGeometry.Scheme.hasFiniteCoproductsVectorBundles := by
  exact finite_sums

end
