import OMAReductions.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Polynomial

namespace OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1

private def SectionCertificate {F : Type} [Field F] (f : F[X][X]) (d q : F[X]) : Prop :=
  q.Separable ∧ ∃ g h : F[X],
    q ∣ f.eval₂ (aeval g).toRingHom h ∧ ¬ q ∣ aeval g d

-- A map from an open part of the source curve, with image away from the divisor.
private def CoverMap {F : Type} [Field F] (c f : F[X][X]) (d : F[X]) : Prop :=
  ∃ e : F[X], e ≠ 0 ∧
    ∃ g h : Localization.Away (AdjoinRoot.of c e),
      f.eval₂ (aeval g).toRingHom h = 0 ∧ IsUnit (aeval g d)

-- A model over a finite subfield can be used after a change of coordinates.
private def ConstantCover {F : Type} [Field F] (f : F[X][X]) (d : F[X]) : Prop :=
  ∃ (k : Type) (_ : Field k) (_ : Finite k) (_ : Algebra k F) (c : k[X][X]),
    c.Monic ∧ 0 < c.natDegree ∧
      CoverMap (c.map (Polynomial.mapRingHom (algebraMap k F))) f d

-- A geometrically integral source can have a different solvable projection.
private def SolvableCover {F : Type} [Field F] (f : F[X][X]) (d : F[X]) : Prop :=
  ∃ c : F[X][X], c.Monic ∧ 0 < c.natDegree ∧
    Irreducible (c.map
      ((algebraMap (AlgebraicClosure F)[X] (RatFunc (AlgebraicClosure F))).comp
        (Polynomial.mapRingHom (algebraMap F (AlgebraicClosure F))))) ∧
    (c.map (algebraMap F[X] (RatFunc F))).Separable ∧
    Group.IsSolvable (c.map (algebraMap F[X] (RatFunc F))).Gal ∧ CoverMap c f d

def H1 : Prop :=
  ∀ (F : Type) [Field F] (f : F[X][X]) (d : F[X]),
    ConstantCover f d →
      ∃ q : F[X], derivedSeries q.Gal 2 = ⊥ ∧ SectionCertificate f d q

def H2 : Prop :=
  ∀ (F : Type) [Field F] [Infinite F] (f : F[X][X]) (d : F[X]),
    SolvableCover f d →
      ∃ q : F[X], Group.IsSolvable q.Gal ∧ SectionCertificate f d q

-- The remaining arithmetic case has neither type of source cover.

def H3 : Prop :=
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
      let sectionCertificate := fun q : F[X] ↦
        q.Separable ∧ ∃ g h : F[X],
          q ∣ f.eval₂ (aeval g).toRingHom h ∧ ¬ q ∣ aeval g d
      ¬ (∃ q : F[X], q.natDegree ≤ 2 * f.natDegree ∧ Group.IsSolvable q.Gal ∧
        sectionCertificate q) →
      ¬ Group.IsSolvable (f.map (algebraMap F[X] (RatFunc F))).Gal →
      ¬ (∃ q : F[X], derivedSeries q.Gal 2 = ⊥ ∧ sectionCertificate q) →
      ¬ ConstantCover f d →
      ¬ SolvableCover f d →
      ∃ q : F[X], Group.IsSolvable q.Gal ∧ sectionCertificate q

theorem main : H1 → H2 → H3 →
    OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
  classical
  intro hConstant hSolvable hArithmetic p hp F hF hAlg hFin hGal hSol
    f d hf hDeg hGeom hSep hd hConst hParam _ hSmall hGen hMeta
  have hnConstant : ¬ ConstantCover f d := by
    intro hc
    exact hMeta (hConstant F f d hc)
  have : Infinite (RatFunc (ZMod p)) :=
    Infinite.of_injective _ (RatFunc.algebraMap_injective (ZMod p))
  have : Infinite F :=
    Infinite.of_injective _ (algebraMap (RatFunc (ZMod p)) F).injective
  by_cases hs : SolvableCover f d
  · exact hSolvable F f d hs
  exact hArithmetic p F hFin hGal hSol f d hf hDeg hGeom hSep hd hConst hParam
    hSmall hGen hMeta hnConstant hs

end OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
