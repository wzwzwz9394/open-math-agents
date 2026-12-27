import OMAReductions.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
/-! Restrict the projection to separable fibers and seek a point over the solvable hull. -/

open Polynomial

namespace OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1

private abbrev SolvableStage (F : Type) [Field F] :=
  {E : IntermediateField F (AlgebraicClosure F) //
    FiniteDimensional F E ∧ IsGalois F E ∧ Group.IsSolvable (E ≃ₐ[F] E)}

private noncomputable def SolvableHull (F : Type) [Field F] : IntermediateField F (AlgebraicClosure F) :=
  ⨆ E : SolvableStage F, E.val

private def HullPoint (F : Type) [Field F] (f : F[X][X]) (d : F[X]) : Prop :=
  ∃ a z : SolvableHull F, aeval a d ≠ 0 ∧ f.eval₂ (aeval a).toRingHom z = 0

private noncomputable def fiberResultant {F : Type} [Field F] (f : F[X][X]) : F[X] :=
  f.resultant f.derivative

theorem fiberResultant_map {R S : Type} [CommRing R] [Field S] (f : R[X]) (hf : f.Monic)
    (φ : R →+* S) :
    (f.map φ).resultant (f.map φ).derivative = φ (f.resultant f.derivative) := by
  have hdegree : (f.derivative.map φ).natDegree ≤ f.derivative.natDegree :=
    natDegree_map_le
  have hpad := resultant_add_right_deg (f.map φ) (f.derivative.map φ)
    (f.map φ).natDegree (f.derivative.map φ).natDegree
    (f.derivative.natDegree - (f.derivative.map φ).natDegree) le_rfl
  rw [Nat.add_sub_of_le hdegree, ← leadingCoeff, (hf.map φ).leadingCoeff,
    one_pow, one_mul] at hpad
  rw [derivative_map, ← hpad, hf.natDegree_map, resultant_map_map]

theorem fiberResultant_ne_zero {F : Type} [Field F] {f : F[X][X]} (hf : f.Monic)
    (hs : (f.map (algebraMap F[X] (RatFunc F))).Separable) : fiberResultant f ≠ 0 := by
  intro h
  have hne := resultant_ne_zero _ _ hs
  rw [fiberResultant_map _ hf, ← fiberResultant, h, map_zero] at hne
  exact hne rfl

theorem fiber_separable_of_dvd {F E : Type} [Field F] [Field E] [Algebra F E]
    {f : F[X][X]} (hf : f.Monic) {d : F[X]} (hd : fiberResultant f ∣ d)
    {a : E} (ha : aeval a d ≠ 0) :
    (f.map (aeval a).toRingHom).Separable := by
  have hn : aeval a (fiberResultant f) ≠ 0 := by
    rintro hz
    obtain ⟨g, rfl⟩ := hd
    exact ha (by simp [hz])
  have hu : IsUnit ((f.map (aeval a).toRingHom).resultant (f.map (aeval a).toRingHom).derivative) := by
    rw [fiberResultant_map _ hf]
    exact hn.isUnit
  exact (isUnit_resultant_iff_isCoprime (hf.map _)).mp hu

private def SectionCertificate {F : Type} [Field F] (f : F[X][X]) (d q : F[X]) : Prop :=
  q.Separable ∧ ∃ g h : F[X],
    q ∣ f.eval₂ (aeval g).toRingHom h ∧ ¬ q ∣ aeval g d

private def CoverMap {F : Type} [Field F] (c f : F[X][X]) (d : F[X]) : Prop :=
  ∃ e : F[X], e ≠ 0 ∧
    ∃ g h : Localization.Away (AdjoinRoot.of c e),
      f.eval₂ (aeval g).toRingHom h = 0 ∧ IsUnit (aeval g d)

private def ConstantCover {F : Type} [Field F] (f : F[X][X]) (d : F[X]) : Prop :=
  ∃ (k : Type) (_ : Field k) (_ : Finite k) (_ : Algebra k F) (c : k[X][X]),
    c.Monic ∧ 0 < c.natDegree ∧
      CoverMap (c.map (Polynomial.mapRingHom (algebraMap k F))) f d

private def SolvableCover {F : Type} [Field F] (f : F[X][X]) (d : F[X]) : Prop :=
  ∃ c : F[X][X], c.Monic ∧ 0 < c.natDegree ∧
    Irreducible (c.map
      ((algebraMap (AlgebraicClosure F)[X] (RatFunc (AlgebraicClosure F))).comp
        (Polynomial.mapRingHom (algebraMap F (AlgebraicClosure F))))) ∧
    (c.map (algebraMap F[X] (RatFunc F))).Separable ∧
    Group.IsSolvable (c.map (algebraMap F[X] (RatFunc F))).Gal ∧ CoverMap c f d

private def FixedPoint {F : Type} [Field F] (f : F[X][X]) (d : F[X]) (n : ℕ) : Prop :=
  ∃ r : F[X], r.Separable ∧
    ∃ a z : r.SplittingField,
      aeval a d ≠ 0 ∧ f.eval₂ (aeval a).toRingHom z = 0 ∧
      ∀ σ ∈ derivedSeries r.Gal n, σ a = a ∧ σ z = z

-- Find a point over the directed union after removing the inseparable fibers.
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (RatFunc (ZMod p)) F],
    FiniteDimensional (RatFunc (ZMod p)) F → IsGalois (RatFunc (ZMod p)) F →
    Group.IsSolvable (F ≃ₐ[RatFunc (ZMod p)] F) →
    ∀ (f : F[X][X]) (d : F[X]), f.Monic → 4 < f.natDegree →
      fiberResultant f ∣ d →
      Irreducible (f.map
        ((algebraMap (AlgebraicClosure F)[X] (RatFunc (AlgebraicClosure F))).comp
          (Polynomial.mapRingHom (algebraMap F (AlgebraicClosure F))))) →
      (f.map (algebraMap F[X] (RatFunc F))).Separable → d ≠ 0 →
      ¬ (∃ (k : Type) (_ : Field k) (_ : Finite k) (_ : Algebra k F) (g : k[X][X]),
        g.map (Polynomial.mapRingHom (algebraMap k F)) = f) →
      ¬ (∃ g h q : F[X], g.natDegree ≤ 4 ∧ h.natDegree ≤ 4 ∧
        q.Separable ∧ 0 < q.natDegree ∧ Group.IsSolvable q.Gal ∧
        q ∣ f.eval₂ (aeval g).toRingHom h ∧ IsCoprime q (aeval g d)) →
      ¬ (∃ q : F[X], q.natDegree ≤ 2 * f.natDegree ∧ Group.IsSolvable q.Gal ∧
        SectionCertificate f d q) →
      ¬ Group.IsSolvable (f.map (algebraMap F[X] (RatFunc F))).Gal →
      ¬ FixedPoint f d 2 →
      ¬ ConstantCover f d →
      ¬ SolvableCover f d →
      HullPoint F f d


-- A point over the union descends to a common finite solvable Galois stage.
def H2 : Prop :=
  ∀ (F : Type) [Field F] (f : F[X][X]) (d : F[X]),
    HullPoint F f d → ∃ n : ℕ, FixedPoint f d n

private theorem certificateOfDvd {F : Type} [Field F] {f : F[X][X]} {d e q : F[X]}
    (hde : d ∣ e) (h : SectionCertificate f e q) : SectionCertificate f d q := by
  obtain ⟨hs, g, z, hEq, he⟩ := h
  have hmap := map_dvd (aeval (R := F) g).toRingHom hde
  exact ⟨hs, g, z, hEq, fun hd ↦ he (hd.trans hmap)⟩

private theorem coverOfDvd {F : Type} [Field F] {c f : F[X][X]} {d e : F[X]}
    (hde : d ∣ e) (h : CoverMap c f e) : CoverMap c f d := by
  obtain ⟨j, hj, a, z, hz, he⟩ := h
  obtain ⟨v, rfl⟩ := hde
  exact ⟨j, hj, a, z, hz, isUnit_of_mul_isUnit_left (by simpa only [map_mul] using he)⟩

private theorem fixedOfDvd {F : Type} [Field F] {f : F[X][X]} {d e : F[X]} {n : ℕ}
    (hde : d ∣ e) (h : FixedPoint f e n) : FixedPoint f d n := by
  obtain ⟨r, hr, a, z, he, hz, hfixed⟩ := h
  obtain ⟨v, rfl⟩ := hde
  refine ⟨r, hr, a, z, ?_, hz, hfixed⟩
  intro ha
  exact he (by rw [map_mul, ha, zero_mul])

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro arithmetic bridge p hp F hF hAlg hFin hGal hSol f d hf hDeg hGeom hSep hd
    hConst hParam hSmall hGen hFixed hConstant hCover
  let e := d * fiberResultant f
  have he : e ≠ 0 := mul_ne_zero hd (fiberResultant_ne_zero hf hSep)
  have hde : d ∣ e := ⟨fiberResultant f, rfl⟩
  have hres : fiberResultant f ∣ e := ⟨d, mul_comm _ _⟩
  have hp' : ¬ (∃ g h q : F[X], g.natDegree ≤ 4 ∧ h.natDegree ≤ 4 ∧
      q.Separable ∧ 0 < q.natDegree ∧ Group.IsSolvable q.Gal ∧
      q ∣ f.eval₂ (aeval g).toRingHom h ∧ IsCoprime q (aeval g e)) := by
    rintro ⟨g, z, q, hg, hz, hs, hpos, hsol, hdiv, hcop⟩
    have hmap := map_dvd (aeval (R := F) g).toRingHom hde
    exact hParam ⟨g, z, q, hg, hz, hs, hpos, hsol, hdiv,
      hcop.of_isCoprime_of_dvd_right hmap⟩
  have hs' : ¬ (∃ q : F[X], q.natDegree ≤ 2 * f.natDegree ∧ Group.IsSolvable q.Gal ∧
      SectionCertificate f e q) := by
    rintro ⟨q, hb, hsol, hq⟩
    exact hSmall ⟨q, hb, hsol, certificateOfDvd hde hq⟩
  have hf' : ¬ FixedPoint f e 2 := fun he' ↦ hFixed (fixedOfDvd hde he')
  have hc' : ¬ ConstantCover f e := by
    rintro ⟨k, hk, hkfin, hkalg, c, hMon, hpos, hc⟩
    exact hConstant ⟨k, hk, hkfin, hkalg, c, hMon, hpos, coverOfDvd hde hc⟩
  have hv' : ¬ SolvableCover f e := by
    rintro ⟨c, hMon, hpos, hi, hs, hsol, hc⟩
    exact hCover ⟨c, hMon, hpos, hi, hs, hsol, coverOfDvd hde hc⟩
  have hpoint := arithmetic p F hFin hGal hSol f e hf hDeg hres hGeom hSep he
    hConst hp' hs' hGen hf' hc' hv'
  obtain ⟨n, hn⟩ := bridge F f e hpoint
  exact ⟨n, fixedOfDvd hde hn⟩

end OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
