import OMAReductions.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open Polynomial

namespace OMA.P_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2

/-- Two polynomials with a common root over a field are not coprime. -/
private theorem notCoprime {E : Type} [Field E] (u v : E[X]) (b : E)
    (hu : u.eval b = 0) (hv : v.eval b = 0) : ¬ IsCoprime u v := by
  intro h
  have hUnit := h.isUnit_of_dvd' (dvd_iff_isRoot.mpr hu) (dvd_iff_isRoot.mpr hv)
  rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_X_sub_C] at hUnit
  simp at hUnit

end OMA.P_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2

open OMA.P_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2

theorem OMA.solution :
    OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  intro F E _ _ _ hFin hGal hSolE f a b hf hab
  have : FiniteDimensional F E := hFin
  have : IsGalois F E := hGal
  have : Group.IsSolvable (E ≃ₐ[F] E) := hSolE
  have hint : IsIntegral F b := IsIntegral.of_finite F b
  set s : F[X] := minpoly F b with hs
  have hsm : s.Monic := minpoly.monic hint
  have hssep : s.Separable := Algebra.IsSeparable.isSeparable F b
  have : Fact ((s.map (algebraMap F E)).Splits) :=
    ⟨Normal.splits (inferInstance : Normal F E) b⟩
  have hsol : Group.IsSolvable s.Gal :=
    Group.isSolvable_of_surjective (Polynomial.Gal.restrict_surjective s E)
  refine ⟨s, hsm, hssep, hsol, minpoly.natDegree_pos hint, ?_⟩
  -- the resultant of `f` with `s` vanishes at `a`, because `f(a, -)` and `s` share the root `b`
  set phi : F[X] →+* E := (aeval a).toRingHom with hphi
  have hcoe : ∀ x : F[X], aeval a x = phi x := fun _ => rfl
  have hmapC : (s.map C).map phi = s.map (algebraMap F E) := by
    rw [Polynomial.map_map]
    exact congrArg (fun g => s.map g) (RingHom.ext fun c => by simp [hphi])
  have hdf : (f.map phi).natDegree = f.natDegree := hf.natDegree_map phi
  have hdsC : (s.map C).natDegree = s.natDegree := hsm.natDegree_map (C : F →+* F[X])
  have hdsE : (s.map (algebraMap F E)).natDegree = s.natDegree :=
    hsm.natDegree_map (algebraMap F E)
  have hzero : Polynomial.resultant (f.map phi) (s.map (algebraMap F E))
      f.natDegree s.natDegree = 0 := by
    have hz : Polynomial.resultant (f.map phi) (s.map (algebraMap F E)) = 0 := by
      rw [Polynomial.resultant_eq_zero_iff]
      refine ⟨Or.inl (hf.map phi).ne_zero, notCoprime _ _ b ?_ ?_⟩
      · rw [Polynomial.eval_map]; exact hab
      · rw [Polynomial.eval_map, ← Polynomial.aeval_def, hs]; exact minpoly.aeval F b
    rwa [hdf, hdsE] at hz
  calc aeval a (f.resultant (s.map C))
      = Polynomial.resultant (f.map phi) ((s.map C).map phi)
          f.natDegree (s.map C).natDegree := by
        rw [Polynomial.resultant_map_map]; exact hcoe _
    _ = Polynomial.resultant (f.map phi) (s.map (algebraMap F E))
          f.natDegree s.natDegree := by rw [hmapC, hdsC]
    _ = 0 := hzero
