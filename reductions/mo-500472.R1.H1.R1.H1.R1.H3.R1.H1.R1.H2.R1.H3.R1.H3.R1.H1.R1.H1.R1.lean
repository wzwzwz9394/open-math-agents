import OMAReductions.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Reduce a solvable point to a factor of a univariate resultant. -/

open Polynomial

namespace OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1

private abbrev SolvableStage (F : Type) [Field F] :=
  {E : IntermediateField F (AlgebraicClosure F) //
    FiniteDimensional F E ∧ IsGalois F E ∧ Group.IsSolvable (E ≃ₐ[F] E)}

private noncomputable def SolvableHull (F : Type) [Field F] : IntermediateField F (AlgebraicClosure F) :=
  ⨆ E : SolvableStage F, E.val

private noncomputable def fiberResultant {F : Type} [Field F] (f : F[X][X]) : F[X] :=
  f.resultant f.derivative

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

private def ResultantCertificate {F : Type} [Field F] (f : F[X][X]) (d : F[X]) : Prop :=
  ∃ r s : F[X], 0 < r.natDegree ∧ r.Separable ∧ Group.IsSolvable r.Gal ∧
    s.Monic ∧ s.Separable ∧ Group.IsSolvable s.Gal ∧
    r ∣ f.resultant (s.map C) ∧ IsCoprime r d

-- Find a solvable factor of a univariate resultant.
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
      ResultantCertificate f d


-- Realize the roots of a separable solvable polynomial in the hull.
def H2 : Prop :=
  ∀ (F : Type) [Field F] (r : F[X]), r.Separable → Group.IsSolvable r.Gal →
    (r.map (algebraMap F (SolvableHull F))).Splits

-- A common zero of the resultant and r gives a point when both polynomials split.
def H3 : Prop :=
  ∀ (F E : Type) [Field F] [Field E] [Algebra F E]
    (f : F[X][X]) (d r s : F[X]), f.Monic → 0 < r.natDegree → s.Monic →
    (r.map (algebraMap F E)).Splits → (s.map (algebraMap F E)).Splits →
    r ∣ f.resultant (s.map C) → IsCoprime r d →
    ∃ a z : E, aeval a d ≠ 0 ∧ f.eval₂ (aeval a).toRingHom z = 0

theorem main : H1 → H2 → H3 → OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro arithmetic split lift p hp F hF hAlg hFin hGal hSol f d hf hDeg
    hRes hGeom hSep hd hConst hParam hSmall hGen hFixed hConstant hCover
  obtain ⟨r, s, hr, hrs, hrg, hs, hss, hsg, hdiv, hcop⟩ :=
    arithmetic p F hFin hGal hSol f d hf hDeg hRes hGeom hSep hd
      hConst hParam hSmall hGen hFixed hConstant hCover
  exact lift F (SolvableHull F) f d r s hf hr hs (split F r hrs hrg)
    (split F s hss hsg) hdiv hcop

end OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
