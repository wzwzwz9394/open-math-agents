import OMAReductions.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
A point can be sought in any separable splitting field. If a derived subgroup fixes
its coordinates, the fixed field and the certificate retain the same derived length bound.
-/

open Polynomial

namespace OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1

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

private def SolvablePoint {F : Type} [Field F] (f : F[X][X]) (d : F[X]) (n : ℕ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : Algebra F E),
    FiniteDimensional F E ∧ IsGalois F E ∧ derivedSeries (E ≃ₐ[F] E) n = ⊥ ∧
      ∃ a z : E, aeval a d ≠ 0 ∧ f.eval₂ (aeval a).toRingHom z = 0

-- Seek a point in any separable splitting field with coordinates fixed by a derived subgroup.
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (RatFunc (ZMod p)) F],
    FiniteDimensional (RatFunc (ZMod p)) F → IsGalois (RatFunc (ZMod p)) F →
    Group.IsSolvable (F ≃ₐ[RatFunc (ZMod p)] F) →
    ∀ (f : F[X][X]) (d : F[X]), f.Monic → 4 < f.natDegree →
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
      ∃ n : ℕ, FixedPoint f d n

-- Descend the coordinates to the fixed field of the derived subgroup.
def H2 : Prop :=
  ∀ (F : Type) [Field F] (f : F[X][X]) (d : F[X]) (n : ℕ),
    FixedPoint f d n → SolvablePoint f d n

-- Encode both coordinates by polynomials in a primitive element.
def H3 : Prop :=
  ∀ (F : Type) [Field F] (f : F[X][X]) (d : F[X]) (n : ℕ),
    SolvablePoint f d n → ∃ q : F[X], derivedSeries q.Gal n = ⊥ ∧ SectionCertificate f d q

theorem main : H1 → H2 → H3 →
    OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro hFixed hDescend hEncode p hp F hF hAlg hFin hGal hSol f d hf hDeg
    hGeom hSep hd hConst hParam _ hSmall hGen hMeta hnConstant hnSolvable
  have hNoFixedTwo : ¬ FixedPoint f d 2 := fun hPoint ↦
    hMeta (hEncode F f d 2 (hDescend F f d 2 hPoint))
  obtain ⟨n, hPoint⟩ := hFixed p F hFin hGal hSol f d hf hDeg hGeom hSep hd hConst
    hParam hSmall hGen hNoFixedTwo hnConstant hnSolvable
  obtain ⟨q, hDerived, hSection⟩ := hEncode F f d n (hDescend F f d n hPoint)
  exact ⟨q, ⟨⟨n, hDerived⟩⟩, hSection⟩

end OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1
