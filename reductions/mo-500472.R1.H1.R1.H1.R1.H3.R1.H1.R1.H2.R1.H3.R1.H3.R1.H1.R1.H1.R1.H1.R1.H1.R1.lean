import OMAReductions.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split the solvable-point leaf into a geometric point over a solvable stage and a
resultant bridge.  The bridge is elementary; the point is the arithmetic core. -/

open Polynomial

namespace OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- The plane curve `f = 0` has a point away from `d = 0` over a finite solvable Galois stage.
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (RatFunc (ZMod p)) F],
    FiniteDimensional (RatFunc (ZMod p)) F → IsGalois (RatFunc (ZMod p)) F →
    Group.IsSolvable (F ≃ₐ[RatFunc (ZMod p)] F) →
    ∀ (f : F[X][X]) (d : F[X]), f.Monic → 4 < f.natDegree →
      Irreducible (f.map
        ((algebraMap (AlgebraicClosure F)[X] (RatFunc (AlgebraicClosure F))).comp
          (Polynomial.mapRingHom (algebraMap F (AlgebraicClosure F))))) →
      (f.map (algebraMap F[X] (RatFunc F))).Separable → d ≠ 0 →
      ∃ (E : Type) (_ : Field E) (_ : Algebra F E),
        FiniteDimensional F E ∧ IsGalois F E ∧ Group.IsSolvable (E ≃ₐ[F] E) ∧
        ∃ a b : E, f.eval₂ (aeval a).toRingHom b = 0 ∧ aeval a d ≠ 0

-- A point of the curve forces a monic separable polynomial with solvable Galois group whose
-- resultant with `f` vanishes at the same abscissa.
def H2 : Prop :=
  ∀ (F E : Type) [Field F] [Field E] [Algebra F E],
    FiniteDimensional F E → IsGalois F E → Group.IsSolvable (E ≃ₐ[F] E) →
    ∀ (f : F[X][X]) (a b : E), f.Monic → f.eval₂ (aeval a).toRingHom b = 0 →
      ∃ s : F[X], s.Monic ∧ s.Separable ∧ Group.IsSolvable s.Gal ∧
        0 < s.natDegree ∧ aeval a (f.resultant (s.map C)) = 0

theorem main : H1 → H2 →
    OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro geom bridge p hp F hF hAlg hFin hGal hSol f d hf hDeg hRes hGeom hSep hd
    hConst hParam hSmall hGen hFixed hConstant hCover hPair
  obtain ⟨E, hE, hFE, hFinE, hGalE, hSolE, a, b, hab, hAvoid⟩ :=
    geom p F hFin hGal hSol f d hf hDeg hGeom hSep hd
  obtain ⟨s, hs, hsSep, hsSol, _, hres⟩ := bridge F E hFinE hGalE hSolE f a b hf hab
  exact ⟨s, hs, hsSep, hsSol, E, hE, hFE, hFinE, hGalE, hSolE, a, hres, hAvoid⟩

end OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
