import OMAReductions.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open Polynomial
open OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
open scoped Pointwise

private def SectionCertificate {F : Type} [Field F] (f : F[X][X]) (d q : F[X]) : Prop :=
  q.Separable ∧ ∃ g h : F[X],
    q ∣ f.eval₂ (aeval g).toRingHom h ∧ ¬ q ∣ aeval g d

private theorem pointFromCover {F E : Type} [Field F] [Field E] [Algebra F E]
    {c f : F[X][X]} {d e : F[X]}
    (g h : Localization.Away (AdjoinRoot.of c e))
    (hf : f.eval₂ (aeval g).toRingHom h = 0) (hd : IsUnit (aeval g d))
    (a z : E) (ha : aeval a e ≠ 0) (hz : c.eval₂ (aeval a).toRingHom z = 0) :
    ∃ b w : E, aeval b d ≠ 0 ∧ f.eval₂ (aeval b).toRingHom w = 0 := by
  let ev := AdjoinRoot.liftAlgHom c (aeval a) z hz
  have he : IsUnit (ev (AdjoinRoot.of c e)) := by
    rw [show ev (AdjoinRoot.of c e) = aeval a e from
      AdjoinRoot.liftAlgHom_of c (aeval a) z hz e]
    exact ha.isUnit
  let j : Localization.Away (AdjoinRoot.of c e) →ₐ[F] E :=
    IsLocalization.Away.liftAlgHom (AdjoinRoot.of c e) he
  have hcomp : j.toRingHom.comp (aeval g).toRingHom = (aeval (j g)).toRingHom :=
    (congrArg AlgHom.toRingHom (aeval_algHom j g)).symm
  refine ⟨j g, j h, ?_, ?_⟩
  · rw [aeval_algHom_apply]
    exact (hd.map j).ne_zero
  · have hh := congrArg j.toRingHom hf
    rwa [Polynomial.hom_eval₂, hcomp, map_zero] at hh

private theorem sectionOfPrimitive {F E : Type} [Field F] [Field E] [Algebra F E]
    [Algebra.IsSeparable F E] (f : F[X][X]) (d : F[X])
    (u : E) (hu : IntermediateField.adjoin F {u} = ⊤)
    (a z : E) (ha : aeval a d ≠ 0) (hz : f.eval₂ (aeval a).toRingHom z = 0) :
    SectionCertificate f d (minpoly F u) := by
  have hs : Function.Surjective (aeval (R := F) u) := by
    apply (AlgHom.range_eq_top _).mp
    rw [← Algebra.adjoin_singleton_eq_range_aeval, ← IntermediateField.adjoin_toSubalgebra, hu]
    rfl
  obtain ⟨g, hg⟩ := hs a
  obtain ⟨h, hh⟩ := hs z
  have hcomp : (aeval (R := F) u).toRingHom.comp (aeval (R := F) g).toRingHom =
      (aeval a).toRingHom := by
    rw [← hg]
    exact (congrArg AlgHom.toRingHom (aeval_algHom (aeval u) g)).symm
  refine ⟨Algebra.IsSeparable.isSeparable F u, g, h, ?_, ?_⟩
  · apply minpoly.dvd F u
    change (aeval u).toRingHom (f.eval₂ (aeval g).toRingHom h) = 0
    rw [Polynomial.hom_eval₂, hcomp]
    exact hh.symm ▸ hz
  · intro hdiv
    obtain ⟨r, hr⟩ := hdiv
    have hr' := congrArg (aeval u : F[X] →ₐ[F] E) hr
    change ((aeval (R := F) u).toRingHom.comp (aeval (R := F) g).toRingHom) d = _ at hr'
    rw [hcomp, map_mul, minpoly.aeval, zero_mul] at hr'
    exact ha hr'

private theorem commutativeOfInjective {G H : Type} [Group G] [Group H] [IsMulCommutative H]
    (j : G →* H) (hj : Function.Injective j) : IsMulCommutative G := by
  refine isMulCommutative_iff.mpr fun a b ↦ hj ?_
  rw [map_mul, map_mul, mul_comm' (j a) (j b)]

private theorem commutativeOfSurjective {G H : Type} [Group G] [Group H] [IsMulCommutative G]
    (j : G →* H) (hj : Function.Surjective j) : IsMulCommutative H := by
  refine isMulCommutative_iff.mpr ?_
  intro a b
  obtain ⟨u, rfl⟩ := hj a
  obtain ⟨v, rfl⟩ := hj b
  rw [← map_mul, ← map_mul, mul_comm' u v]

private theorem mapGalCommutative {k F : Type} [Field k] [Field F] [Algebra k F]
    (q : k[X]) [IsMulCommutative q.Gal] :
    IsMulCommutative (q.map (algebraMap k F)).Gal := by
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
  apply commutativeOfInjective ((Gal.restrict q E).comp scalars)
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

private theorem constantPolynomial {k F : Type} [Field k] [Finite k]
    [Field F] [Algebra k F] (j : AlgebraicClosure k →ₐ[k] AlgebraicClosure F)
    (b : AlgebraicClosure k) :
    ∃ q : F[X], q.Separable ∧ IsMulCommutative q.Gal ∧ aeval (j b) q = 0 := by
  let q := minpoly k b
  have hq : q.Separable :=
    PerfectField.separable_of_irreducible (minpoly.irreducible (Algebra.IsIntegral.isIntegral b))
  have : Finite q.SplittingField := Module.finite_of_finite k
  have : IsMulCommutative q.Gal := by
    change IsMulCommutative (q.SplittingField ≃ₐ[k] q.SplittingField)
    exact isMulCommutative_iff.mpr mul_comm'
  refine ⟨q.map (algebraMap k F), hq.map, mapGalCommutative q, ?_⟩
  rw [aeval_def, Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq, ← aeval_def,
    aeval_algHom_apply, show aeval b q = 0 from minpoly.aeval k b, map_zero]

private theorem jointCommutativeField {F : Type} [Field F] (a z : AlgebraicClosure F)
    (q r : F[X]) (hq : q.Separable) (hqGal : IsMulCommutative q.Gal) (hqa : aeval a q = 0)
    (hr : r.Separable) (hrGal : IsMulCommutative r.Gal) (hrz : aeval z r = 0) :
    ∃ E : IntermediateField F (AlgebraicClosure F),
      FiniteDimensional F E ∧ IsGalois F E ∧ IsMulCommutative (E ≃ₐ[F] E) ∧
        a ∈ E ∧ z ∈ E := by
  let E := IntermediateField.adjoin F ((q * r).rootSet (AlgebraicClosure F))
  have hSplit : (q * r).IsSplittingField F E :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  let e := IsSplittingField.algEquiv E (q * r)
  have hFin : FiniteDimensional F E := FiniteDimensional.of_injective e.toLinearMap e.injective
  have hSep : Algebra.IsSeparable F E := by
    apply (IntermediateField.isSeparable_adjoin_iff_isSeparable F (AlgebraicClosure F)).mpr
    intro x hx
    have hRoot := aeval_eq_zero_of_mem_rootSet hx
    rw [map_mul, mul_eq_zero] at hRoot
    exact hRoot.elim (fun h ↦ hq.of_dvd (minpoly.dvd F x h))
      (fun h ↦ hr.of_dvd (minpoly.dvd F x h))
  have hNormal : Normal F E := Normal.of_isSplittingField (q * r)
  have : IsMulCommutative ((q * r).SplittingField ≃ₐ[F] (q * r).SplittingField) := by
    change IsMulCommutative (q * r).Gal
    exact commutativeOfInjective (Gal.restrictProd q r) (Gal.restrictProd_injective q r)
  refine ⟨E, hFin, isGalois_iff.mpr ⟨hSep, hNormal⟩,
    commutativeOfInjective e.autCongr.toMonoidHom e.autCongr.injective, ?_, ?_⟩
  · exact IntermediateField.subset_adjoin F _
      ((mem_rootSet_of_ne (mul_ne_zero hq.ne_zero hr.ne_zero)).mpr (by simp [hqa]))
  · exact IntermediateField.subset_adjoin F _
      ((mem_rootSet_of_ne (mul_ne_zero hq.ne_zero hr.ne_zero)).mpr (by simp [hrz]))

theorem OMA.solution : OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro F _ f d hc
  obtain ⟨k, hk, hkFinite, hkF, c, hc, hPos, e, he, g, h, hf, hd⟩ := hc
  let S := AlgebraicClosure k
  let L := AlgebraicClosure F
  let j : S →ₐ[k] L := IsAlgClosed.lift
  have hRange : (Set.range j).Infinite := Set.infinite_range_of_injective j.injective
  obtain ⟨_, ⟨b, rfl⟩, hb⟩ := hRange.exists_notMem_finite (e.rootSet_finite L)
  have hb' : aeval (j b) e ≠ 0 := fun heval ↦ hb ((mem_rootSet_of_ne he).mpr heval)
  let s := c.map (aeval b).toRingHom
  have hDegree : 0 < s.natDegree := by
    change 0 < (c.map (aeval b).toRingHom).natDegree
    rwa [hc.natDegree_map]
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_root s (ne_of_gt (natDegree_pos_iff_degree_pos.mp hDegree))
  change s.eval w = 0 at hw
  let cF := c.map (Polynomial.mapRingHom (algebraMap k F))
  have hz : cF.eval₂ (aeval (j b)).toRingHom (j w) = 0 := by
    change (c.map _).eval₂ _ _ = _
    rw [Polynomial.eval₂_map]
    have hEval : (aeval (j b)).toRingHom.comp (Polynomial.mapRingHom (algebraMap k F)) =
        j.toRingHom.comp (aeval b).toRingHom := by
      ext t
      · simp [IsScalarTower.algebraMap_apply k F L]
      · simp
    rw [hEval]
    change c.eval₂ (j.toRingHom.comp (aeval b).toRingHom) (j.toRingHom w) = 0
    rw [← Polynomial.hom_eval₂, ← Polynomial.eval_map, hw, map_zero]
  obtain ⟨q, hq, hqGal, hqb⟩ := constantPolynomial j b
  obtain ⟨r, hr, hrGal, hrw⟩ := constantPolynomial j w
  obtain ⟨E, hFin, hGal, hComm, hbE, hwE⟩ :=
    jointCommutativeField (j b) (j w) q r hq hqGal hqb hr hrGal hrw
  let a : E := ⟨j b, hbE⟩
  let z : E := ⟨j w, hwE⟩
  have ha : aeval a e ≠ 0 := by
    intro ha
    apply hb'
    change aeval (E.val a) e = 0
    rw [aeval_algHom_apply, ha, map_zero]
  have hz' : cF.eval₂ (aeval a).toRingHom z = 0 := by
    apply E.val.injective
    change E.val.toRingHom (cF.eval₂ (aeval a).toRingHom z) = E.val.toRingHom 0
    have hcomp : E.val.toRingHom.comp (aeval a).toRingHom = (aeval (j b)).toRingHom :=
      (congrArg AlgHom.toRingHom (aeval_algHom E.val a)).symm
    rwa [Polynomial.hom_eval₂, hcomp, map_zero]
  obtain ⟨x, y, hx, hy⟩ := pointFromCover g h hf hd a z ha hz'
  obtain ⟨u, hu⟩ := Field.exists_primitive_element F E
  have : Fact (((minpoly F u).map (algebraMap F E)).Splits) := ⟨Normal.splits inferInstance u⟩
  have : IsMulCommutative (minpoly F u).Gal :=
    commutativeOfSurjective (Gal.restrict (minpoly F u) E) (Gal.restrict_surjective _ _)
  refine ⟨minpoly F u, ?_, sectionOfPrimitive f d u hu x y hx hy⟩
  rw [show (2 : ℕ) = 1 + 1 from rfl, derivedSeries_succ, derivedSeries_one, commutator_eq_bot]
  simp
