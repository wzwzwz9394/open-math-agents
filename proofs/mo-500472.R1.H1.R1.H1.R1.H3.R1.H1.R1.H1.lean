import OMAReductions.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
The primitive element theorem gives reduced residue representatives for both coordinates.
-/

open Polynomial

namespace OMA.P_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1
open OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1

private def HasSolvablePoint {F : Type} [Field F] (f : F[X][X]) (d : F[X]) : Prop :=
  ∃ a z : AlgebraicClosure F, aeval a d ≠ 0 ∧ f.eval₂ (aeval a).toRingHom z = 0 ∧
    (∃ q : F[X], q.Separable ∧ Group.IsSolvable q.Gal ∧ aeval a q = 0) ∧
    (∃ r : F[X], r.Separable ∧ Group.IsSolvable r.Gal ∧ aeval z r = 0)

private def ResiduePoint {F : Type} [Field F] (f : F[X][X]) (d q : F[X]) : Prop :=
  q.Monic ∧ Irreducible q ∧ q.Separable ∧ Group.IsSolvable q.Gal ∧
    ∃ g h : F[X], g.natDegree < q.natDegree ∧ h.natDegree < q.natDegree ∧
      f.eval₂ (aeval g).toRingHom h %ₘ q = 0 ∧ aeval g d %ₘ q ≠ 0

private def KummerSection {F : Type} [Field F] (f : F[X][X]) (d : F[X]) : Prop :=
  ∃ (n : ℕ) (b : F) (g h : F[X]), 0 < n ∧
    let q : F[X] := X ^ n - C b
    q.Separable ∧ q ∣ f.eval₂ (aeval g).toRingHom h ∧ IsCoprime q (aeval g d)

private def ArtinSchreierSection {F : Type} [Field F] (f : F[X][X]) (d : F[X]) : Prop :=
  ∃ (p : ℕ) (b : F) (g h : F[X]), p.Prime ∧ CharP F p ∧
    let q : F[X] := X ^ p - X - C b
    q.Separable ∧ q ∣ f.eval₂ (aeval g).toRingHom h ∧ IsCoprime q (aeval g d)

private def Certificate {F : Type} [Field F] (f : F[X][X]) (d g h q : F[X]) : Prop :=
  q.Separable ∧ 0 < q.natDegree ∧ Group.IsSolvable q.Gal ∧
    q ∣ f.eval₂ (aeval g).toRingHom h ∧ IsCoprime q (aeval g d)

private theorem fromSolvableExtension {F E : Type} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] [Group.IsSolvable (E ≃ₐ[F] E)]
    (f : F[X][X]) (d : F[X]) (a z : E) (ha : aeval a d ≠ 0)
    (hz : f.eval₂ (aeval a).toRingHom z = 0) : HasSolvablePoint f d := by
  let i : E →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  have hx (x : E) :
      ∃ q : F[X], q.Separable ∧ Group.IsSolvable q.Gal ∧ aeval (i x) q = 0 := by
    have hs : Fact (((minpoly F x).map (algebraMap F E)).Splits) :=
      ⟨Normal.splits inferInstance x⟩
    let := hs
    have hGal : Group.IsSolvable (minpoly F x).Gal :=
      Group.isSolvable_of_surjective (AlgEquiv.restrictNormalHom_surjective E)
    exact ⟨minpoly F x, Algebra.IsSeparable.isSeparable F x, hGal, by
      rw [aeval_algHom_apply i, minpoly.aeval, map_zero]⟩
  refine ⟨i a, i z, ?_, ?_, hx a, hx z⟩
  · rw [aeval_algHom_apply i]
    exact fun h ↦ ha (i.injective (h.trans (map_zero i).symm))
  · have he : i.toRingHom.comp (aeval a).toRingHom = (aeval (R := F) (i a)).toRingHom :=
      (congrArg AlgHom.toRingHom (aeval_algHom i a)).symm
    have h := congrArg i.toRingHom hz
    rwa [Polynomial.hom_eval₂, he, map_zero] at h

private theorem ofCertificate {F : Type} [Field F] (f : F[X][X]) (d g h q : F[X])
    (cert : Certificate f d g h q) : HasSolvablePoint f d := by
  obtain ⟨hSep, hDegree, hSol, hDiv, hCoprime⟩ := cert
  let E := q.SplittingField
  let : IsGalois F E := IsGalois.of_separable_splitting_field hSep
  let : Group.IsSolvable (E ≃ₐ[F] E) := hSol
  have hD : (q.map (algebraMap F E)).degree ≠ 0 := by
    rw [degree_map_eq_of_injective (algebraMap F E).injective]
    exact degree_ne_of_natDegree_ne (Nat.ne_of_gt hDegree)
  obtain ⟨u, hu⟩ := (SplittingField.splits q).exists_eval_eq_zero hD
  have hu' : aeval u q = 0 := by simpa [aeval_def, eval_map] using hu
  have hComp : (aeval (R := F) u).toRingHom.comp (aeval g).toRingHom =
      (aeval (R := F) (aeval u g)).toRingHom :=
    (congrArg AlgHom.toRingHom (aeval_algHom (aeval u) g)).symm
  refine fromSolvableExtension f d (aeval u g) (aeval u h) ?_ ?_
  · intro hZero
    obtain ⟨v, w, hvw⟩ := hCoprime
    have hh := congrArg (aeval u : F[X] →ₐ[F] E) hvw
    have hgd : aeval u (aeval g d) = aeval (aeval u g) d :=
      DFunLike.congr_fun hComp d
    simp [hu', hgd, hZero] at hh
  · obtain ⟨s, hs⟩ := hDiv
    have hh := congrArg (aeval u : F[X] →ₐ[F] E) hs
    change (aeval u).toRingHom (f.eval₂ (aeval g).toRingHom h) = _ at hh
    rw [Polynomial.hom_eval₂, hComp] at hh
    simpa [hu'] using hh

private theorem evalCompose {F E : Type} [Field F] [Field E] [Algebra F E]
    (u : E) (g : F[X]) :
    (aeval (R := F) u).toRingHom.comp (aeval g).toRingHom =
      (aeval (R := F) (aeval u g)).toRingHom :=
  (congrArg AlgHom.toRingHom (aeval_algHom (aeval u) g)).symm

private theorem toResiduePoint {F E : Type} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] [Group.IsSolvable (E ≃ₐ[F] E)]
    (f : F[X][X]) (d : F[X]) (a z : E) (ha : aeval a d ≠ 0)
    (hz : f.eval₂ (aeval a).toRingHom z = 0) : ∃ q, ResiduePoint f d q := by
  obtain ⟨u, hu⟩ := Field.exists_primitive_element F E
  let q := minpoly F u
  have huInt : IsIntegral F u := Algebra.IsIntegral.isIntegral u
  have hMonic : q.Monic := minpoly.monic huInt
  have hIrr : Irreducible q := minpoly.irreducible huInt
  have hq1 : q ≠ 1 := fun h ↦ hIrr.not_isUnit (h ▸ isUnit_one)
  have hq0 : aeval u q = 0 := minpoly.aeval F u
  have hSplit : Fact ((q.map (algebraMap F E)).Splits) := ⟨Normal.splits inferInstance u⟩
  let := hSplit
  have hSol : Group.IsSolvable q.Gal :=
    Group.isSolvable_of_surjective (AlgEquiv.restrictNormalHom_surjective E)
  have hSurj : Function.Surjective (aeval (R := F) u) := by
    apply (AlgHom.range_eq_top _).mp
    rw [← Algebra.adjoin_singleton_eq_range_aeval, ← IntermediateField.adjoin_toSubalgebra,
      hu]
    rfl
  obtain ⟨a0, ha0⟩ := hSurj a
  obtain ⟨z0, hz0⟩ := hSurj z
  let g := a0 %ₘ q
  let h := z0 %ₘ q
  have hg : aeval u g = a := (aeval_modByMonic_eq_self_of_root hq0).trans ha0
  have hh : aeval u h = z := (aeval_modByMonic_eq_self_of_root hq0).trans hz0
  refine ⟨q, hMonic, hIrr, Algebra.IsSeparable.isSeparable F u, hSol, g, h,
    natDegree_modByMonic_lt a0 hMonic hq1, natDegree_modByMonic_lt z0 hMonic hq1, ?_, ?_⟩
  · apply (modByMonic_eq_zero_iff_dvd hMonic).mpr
    apply minpoly.dvd F u
    change (aeval u).toRingHom (f.eval₂ (aeval g).toRingHom h) = 0
    rw [Polynomial.hom_eval₂, evalCompose, hg]
    change f.eval₂ (aeval a).toRingHom (aeval u h) = 0
    rw [hh]
    exact hz
  · intro hm
    have he := congrArg (aeval u : F[X] →ₐ[F] E) hm
    rw [aeval_modByMonic_eq_self_of_root hq0, map_zero] at he
    change ((aeval (R := F) u).toRingHom.comp (aeval g).toRingHom) d = 0 at he
    rw [evalCompose, hg] at he
    exact ha he

private theorem artinSchreierSolvable {F : Type} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p] (b : F) :
    Group.IsSolvable (X ^ p - X - C b).Gal := by
  let q : F[X] := X ^ p - X - C b
  let E := q.SplittingField
  let _ : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
  change Group.IsSolvable (E ≃ₐ[F] E)
  apply Group.isSolvable_of_comm
  intro σ τ
  suffices he : (σ * τ).toAlgHom = (τ * σ).toAlgHom by
    exact AlgEquiv.ext fun y ↦ congrArg (fun m : E →ₐ[F] E ↦ m y) he
  apply AlgHom.ext_of_adjoin_eq_top (SplittingField.adjoin_rootSet q)
  intro x hx
  have hRoot : x ^ p - x - algebraMap F E b = 0 := by
    simpa [q] using (aeval_eq_zero_of_mem_rootSet hx : aeval x q = 0)
  have fixDifference (α β : E ≃ₐ[F] E) : β (α x - x) = α x - x := by
    have h := congrArg α hRoot
    rw [map_sub, map_sub, map_pow, α.commutes, map_zero] at h
    have hpow : (α x - x) ^ p = α x - x := by
      rw [sub_pow_char]
      linear_combination h - hRoot
    obtain ⟨n, hn⟩ := (mem_bot_iff_intCast p E).mp ((Subfield.mem_bot_iff_pow_eq_self E p).mpr hpow)
    rw [← hn, map_intCast]
  have heq (α β : E ≃ₐ[F] E) : β (α x) = β x + (α x - x) := by
    calc
      β (α x) = β (x + (α x - x)) := by
        congr 1
        ring
      _ = β x + (α x - x) := by rw [map_add, fixDifference α β]
  change σ (τ x) = τ (σ x)
  calc
    σ (τ x) = σ x + (τ x - x) := heq τ σ
    _ = τ x + (σ x - x) := by ring
    _ = τ (σ x) := (heq σ τ).symm

private theorem jointField {F : Type} [Field F] (a z : AlgebraicClosure F)
    (q r : F[X]) (hq : q.Separable) (hqGal : Group.IsSolvable q.Gal) (hqa : aeval a q = 0)
    (hr : r.Separable) (hrGal : Group.IsSolvable r.Gal) (hrz : aeval z r = 0) :
    ∃ E : IntermediateField F (AlgebraicClosure F),
      FiniteDimensional F E ∧ IsGalois F E ∧ Group.IsSolvable (E ≃ₐ[F] E) ∧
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
  have hSol : Group.IsSolvable ((q * r).SplittingField ≃ₐ[F] (q * r).SplittingField) :=
    gal_mul_isSolvable hqGal hrGal
  refine ⟨E, hFin, isGalois_iff.mpr ⟨hSep, hNormal⟩,
    Group.isSolvable_of_isSolvable_injective (f := e.autCongr.toMonoidHom) e.autCongr.injective,
    ?_, ?_⟩
  · exact IntermediateField.subset_adjoin F _
      ((mem_rootSet_of_ne (mul_ne_zero hq.ne_zero hr.ne_zero)).mpr (by simp [hqa]))
  · exact IntermediateField.subset_adjoin F _
      ((mem_rootSet_of_ne (mul_ne_zero hq.ne_zero hr.ne_zero)).mpr (by simp [hrz]))

theorem bridge : H1 := by
  intro F _ f d
  refine ⟨?_, ?_⟩
  swap
  · rintro (⟨n, b, g, h, hn, hSep, hDiv, hCop⟩ | ⟨p, b, g, h, hp, hChar, hSep, hDiv, hCop⟩)
    · let q : F[X] := X ^ n - C b
      have hDeg : 0 < q.natDegree := by simpa only [q, natDegree_X_pow_sub_C] using hn
      exact ofCertificate f d g h q ⟨hSep, hDeg, gal_X_pow_sub_C_isSolvable n b, hDiv, hCop⟩
    · let _ : Fact p.Prime := ⟨hp⟩
      let _ : CharP F p := hChar
      let q : F[X] := X ^ p - X - C b
      have hDeg : q.natDegree = p := by
        have hX : (X : F[X]).natDegree < (X ^ p : F[X]).natDegree := by
          simpa only [natDegree_X, natDegree_X_pow] using hp.one_lt
        have hXC : (C b).natDegree < (X ^ p - X : F[X]).natDegree := by
          rw [natDegree_sub_eq_left_of_natDegree_lt hX, natDegree_X_pow, natDegree_C]
          exact hp.pos
        rw [show q = X ^ p - X - C b from rfl, natDegree_sub_eq_left_of_natDegree_lt hXC,
          natDegree_sub_eq_left_of_natDegree_lt hX, natDegree_X_pow]
      exact ofCertificate f d g h q ⟨hSep, hDeg.symm ▸ hp.pos,
        artinSchreierSolvable p b, hDiv, hCop⟩
  constructor
  · rintro ⟨a, z, ha, hz, ⟨q, hq, hqGal, hqa⟩, ⟨r, hr, hrGal, hrz⟩⟩
    obtain ⟨E, hFin, hGal, hSol, haE, hzE⟩ := jointField a z q r hq hqGal hqa hr hrGal hrz
    let aE : E := ⟨a, haE⟩
    let zE : E := ⟨z, hzE⟩
    refine toResiduePoint f d aE zE ?_ ?_
    · intro h
      apply ha
      change aeval (E.val aE) d = 0
      rw [aeval_algHom_apply E.val, h, map_zero]
    · apply E.val.injective
      change E.val.toRingHom (f.eval₂ (aeval aE).toRingHom zE) = E.val.toRingHom 0
      have hComp : E.val.toRingHom.comp (aeval aE).toRingHom = (aeval a).toRingHom :=
        (congrArg AlgHom.toRingHom (aeval_algHom E.val aE)).symm
      rw [Polynomial.hom_eval₂, hComp, map_zero]
      exact hz
  · rintro ⟨q, hMonic, hIrr, hSep, hSol, g, h, _, _, hRem, hNZ⟩
    have hCop : IsCoprime q (aeval g d) :=
      (hIrr.isCoprime_or_dvd _).resolve_right (fun hDiv ↦
        hNZ ((modByMonic_eq_zero_iff_dvd hMonic).mpr hDiv))
    exact ofCertificate f d g h q ⟨hSep, hIrr.natDegree_pos, hSol,
      (modByMonic_eq_zero_iff_dvd hMonic).mp hRem, hCop⟩

end OMA.P_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 :=
  OMA.P_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1.bridge
