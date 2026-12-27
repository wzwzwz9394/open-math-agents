import OMAReductions.R_mo_500472_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open Polynomial

private theorem mapGalSolvable {k F : Type} [Field k] [Field F] [Algebra k F]
    (q : k[X]) [Group.IsSolvable q.Gal] :
    Group.IsSolvable (q.map (algebraMap k F)).Gal := by
  classical
  let r := q.map (algebraMap k F)
  let E := r.SplittingField
  have hmap : q.map (algebraMap k E) = r.map (algebraMap F E) := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  let _ : Fact ((q.map (algebraMap k E)).Splits) := ⟨hmap.symm ▸ SplittingField.splits r⟩
  let scalars : (E ≃ₐ[F] E) →* (E ≃ₐ[k] E) :=
    { toFun := fun σ ↦ σ.restrictScalars k
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  apply Group.isSolvable_of_isSolvable_injective (f := (Gal.restrict q E).comp scalars)
  rw [injective_iff_map_eq_one]
  intro σ hσ
  apply Gal.ext
  intro x hx
  have hxq : x ∈ q.rootSet E := by
    rw [rootSet_def, aroots_def, hmap]
    exact hx
  have h := Gal.restrict_smul (p := q) (E := E) (scalars σ) ⟨x, hxq⟩
  change Gal.restrict q E (scalars σ) = 1 at hσ
  rw [hσ, one_smul] at h
  exact h.symm

private theorem constantHasSolvablePolynomial (k F : Type) [Field k] [Finite k]
    [Field F] [Algebra k F] (i : AlgebraicClosure k →ₐ[k] AlgebraicClosure F)
    (x : AlgebraicClosure k) :
    ∃ q : F[X], q.Separable ∧ Group.IsSolvable q.Gal ∧ aeval (i x) q = 0 := by
  let q := minpoly k x
  have hq : q.Separable := PerfectField.separable_of_irreducible (minpoly.irreducible (Algebra.IsIntegral.isIntegral x))
  have : Finite q.SplittingField := Module.finite_of_finite k
  have hSolvable : Group.IsSolvable q.Gal := by
    change Group.IsSolvable (q.SplittingField ≃ₐ[k] q.SplittingField)
    exact Group.isSolvable_of_comm mul_comm'
  refine ⟨q.map (algebraMap k F), hq.map, mapGalSolvable q, ?_⟩
  rw [aeval_def, Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq, ← aeval_def,
    aeval_algHom_apply, show aeval x q = 0 from minpoly.aeval k x, map_zero]

theorem OMA.solution : OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro F _ f d hMonic hDegree hd ⟨k, hk, hkFinite, hkF, g, hg⟩
  let S := AlgebraicClosure k
  let L := AlgebraicClosure F
  let i : S →ₐ[k] L := IsAlgClosed.lift
  have hRange : (Set.range i).Infinite := Set.infinite_range_of_injective i.injective
  obtain ⟨a, ⟨b, rfl⟩, ha⟩ := hRange.exists_notMem_finite (d.rootSet_finite L)
  have ha' : aeval (i b) d ≠ 0 := fun h ↦ ha ((mem_rootSet_of_ne hd).mpr h)
  let q := g.map (aeval b).toRingHom
  have hMonicG : g.Monic := by
    rw [← hg] at hMonic
    exact (Polynomial.map_injective (algebraMap k F) (algebraMap k F).injective).monic_map_iff.mpr hMonic
  have hDegreeG : 0 < g.natDegree := by
    rwa [← hMonicG.natDegree_map (Polynomial.mapRingHom (algebraMap k F)), hg]
  have hDegreeQ : 0 < q.natDegree := by
    change 0 < (g.map (aeval b).toRingHom).natDegree
    rwa [hMonicG.natDegree_map]
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root q (ne_of_gt (natDegree_pos_iff_degree_pos.mp hDegreeQ))
  change q.eval z = 0 at hz
  refine ⟨i b, i z, ha', ?_, constantHasSolvablePolynomial k F i b,
    constantHasSolvablePolynomial k F i z⟩
  rw [← hg, Polynomial.eval₂_map]
  have hEval : (aeval (i b)).toRingHom.comp (Polynomial.mapRingHom (algebraMap k F)) =
      i.toRingHom.comp (aeval b).toRingHom := by
    ext c
    · simp [IsScalarTower.algebraMap_apply k F L]
    · simp
  rw [hEval]
  change g.eval₂ (i.toRingHom.comp (aeval b).toRingHom) (i.toRingHom z) = 0
  rw [← Polynomial.hom_eval₂, ← Polynomial.eval_map, hz, map_zero]

