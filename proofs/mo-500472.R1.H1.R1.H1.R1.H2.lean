import OMAReductions.R_mo_500472_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open Polynomial OMA.R_mo_500472_R1_H1_R1_H1_R1

namespace OMA.P_mo_500472_R1_H1_R1_H1_R1_H2

noncomputable abbrev generic {F : Type} [Field F] (f : F[X][X]) :=
  f.map (algebraMap F[X] (RatFunc F))

private noncomputable def genericMap (F : Type) [Field F] (f : F[X][X]) :
    AdjoinRoot f →ₐ[F] AdjoinRoot (generic f) :=
  AdjoinRoot.mapAlgHom (IsScalarTower.toAlgHom F F[X] (RatFunc F))
    f (generic f) (by simp only [IsScalarTower.coe_toAlgHom, dvd_refl, generic])

private theorem genericMap_mk (F : Type) [Field F] (f q : F[X][X]) :
    genericMap F f (AdjoinRoot.mk f q) =
      AdjoinRoot.mk (generic f) (q.map (algebraMap F[X] (RatFunc F))) := by
  simp only [genericMap, AdjoinRoot.coe_mapAlgHom, AdjoinRoot.map, AdjoinRoot.lift_mk,
    IsScalarTower.coe_toAlgHom]
  rw [← Polynomial.eval₂_map, ← AdjoinRoot.algebraMap_eq, ← Polynomial.aeval_def,
    AdjoinRoot.aeval_eq]

private theorem genericMap_of (F : Type) [Field F] (f : F[X][X]) (b : F[X]) :
    genericMap F f (AdjoinRoot.of f b) =
      AdjoinRoot.of (generic f) (algebraMap F[X] (RatFunc F) b) := by
  simp only [genericMap, AdjoinRoot.coe_mapAlgHom, IsScalarTower.coe_toAlgHom,
    AdjoinRoot.map_of]

theorem clearDenominators : H2 := by
  intro F _ f hf n m r h
  classical
  obtain ⟨x, hx⟩ := h
  let K := RatFunc F
  let B := AdjoinRoot f
  let T := AdjoinRoot (generic f)
  let j : B →ₐ[F] T := genericMap F f
  have hj : Function.Injective j := by
    apply (injective_iff_map_eq_zero j).mpr
    intro a
    induction a using AdjoinRoot.induction_on with
    | ih q =>
      intro hq
      change j (AdjoinRoot.mk f q) = 0 at hq
      rw [show j (AdjoinRoot.mk f q) = _ from genericMap_mk F f q,
        AdjoinRoot.mk_eq_zero, ← Polynomial.modByMonic_eq_zero_iff_dvd
          (hf.map (algebraMap F[X] K)), ← Polynomial.map_modByMonic _ hf,
        Polynomial.map_eq_zero_iff (RatFunc.algebraMap_injective F)] at hq
      exact AdjoinRoot.mk_eq_zero.mpr ((Polynomial.modByMonic_eq_zero_iff_dvd hf).mp hq)
  have hrep (z : T) :
      ∃ (a : B) (s : F[X]), s ≠ 0 ∧ j a = j (AdjoinRoot.of f s) * z := by
    induction z using AdjoinRoot.induction_on with
    | ih q =>
      let M := nonZeroDivisors F[X]
      obtain ⟨s, hs, hq⟩ := IsLocalization.integerNormalization_spec M q
      refine ⟨AdjoinRoot.mk f (IsLocalization.integerNormalization M q), s,
        nonZeroDivisors.ne_zero hs, ?_⟩
      rw [show j (AdjoinRoot.mk f _) = _ from genericMap_mk F f _, hq,
        Algebra.smul_def, IsScalarTower.algebraMap_apply F[X] K K[X],
        ← Polynomial.C_eq_algebraMap, map_mul, AdjoinRoot.mk_C,
        show j (AdjoinRoot.of f s) = _ from genericMap_of F f s]
  choose a s hs has using fun i ↦ hrep (x i)
  let d : F[X] := ∏ i, s i
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hs i
  let L := Localization.Away (AdjoinRoot.of f d)
  have hunit (b : F[X]) (hb : b ≠ 0) : IsUnit (j (AdjoinRoot.of f b)) := by
    rw [show j (AdjoinRoot.of f b) = _ from genericMap_of F f b]
    exact (RatFunc.algebraMap_ne_zero hb).isUnit.map (AdjoinRoot.of (generic f))
  let k : L →ₐ[F] T :=
    IsLocalization.Away.liftAlgHom (AdjoinRoot.of f d) (hunit d hd)
  have hk (b : B) : k (algebraMap B L b) = j b :=
    IsLocalization.Away.lift_eq _ (hunit d hd) b
  have hkInj : Function.Injective k := by
    change Function.Injective k.toRingHom
    apply (IsLocalization.injective_iff_map_algebraMap_eq
      (Submonoid.powers (AdjoinRoot.of f d)) k.toRingHom).mpr
    intro b c
    change _ ↔ k (algebraMap B L b) = k (algebraMap B L c)
    rw [hk, hk]
    exact ⟨fun h ↦ by rw [← hk b, ← hk c, h], fun h ↦ congrArg _ (hj h)⟩
  have hu (i : Fin n) : IsUnit (algebraMap B L (AdjoinRoot.of f (s i))) :=
    IsLocalization.Away.isUnit_of_dvd (AdjoinRoot.of f d)
      (map_dvd (AdjoinRoot.of f) (Finset.dvd_prod_of_mem s (Finset.mem_univ i)))
  choose u huInv using fun i ↦ isUnit_iff_exists_inv.mp (hu i)
  let y : Fin n → L := fun i ↦ u i * algebraMap B L (a i)
  have hy (i : Fin n) : k (y i) = x i := by
    have hi := congrArg k (huInv i)
    rw [map_mul, map_one, hk] at hi
    change k (u i * algebraMap B L (a i)) = x i
    rw [map_mul, hk, has, ← mul_assoc, mul_comm (k (u i)),
      hi, one_mul]
  refine ⟨d, hd, y, fun i ↦ hkInj ?_⟩
  change k (MvPolynomial.aeval y (r i)) = k 0
  rw [map_zero, MvPolynomial.comp_aeval_apply]
  simpa only [hy] using hx i

end OMA.P_mo_500472_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_500472_R1_H1_R1_H1_R1.H2 :=
  OMA.P_mo_500472_R1_H1_R1_H1_R1_H2.clearDenominators
