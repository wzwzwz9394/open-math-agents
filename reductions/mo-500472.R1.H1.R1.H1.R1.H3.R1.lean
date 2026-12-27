import OMAReductions.R_mo_500472_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open Polynomial

namespace OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1

-- A point with separate solvable polynomial certificates for its coordinates.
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
      ∃ a z : AlgebraicClosure F, aeval a d ≠ 0 ∧ f.eval₂ (aeval a).toRingHom z = 0 ∧
        (∃ q : F[X], q.Separable ∧ Group.IsSolvable q.Gal ∧ aeval a q = 0) ∧
        (∃ r : F[X], r.Separable ∧ Group.IsSolvable r.Gal ∧ aeval z r = 0)

-- Both coordinates lie in a joint finite solvable Galois extension.
def H2 : Prop :=
  ∀ (F : Type) [Field F] (a z : AlgebraicClosure F)
    (q r : F[X]), q.Separable → Group.IsSolvable q.Gal → aeval a q = 0 →
    r.Separable → Group.IsSolvable r.Gal → aeval z r = 0 →
    ∃ E : IntermediateField F (AlgebraicClosure F),
      FiniteDimensional F E ∧ IsGalois F E ∧ Group.IsSolvable (E ≃ₐ[F] E) ∧
      a ∈ E ∧ z ∈ E

-- Models defined over finite fields have points over finite constant extensions.
def H3 : Prop :=
  ∀ (F : Type) [Field F] (f : F[X][X]) (d : F[X]),
    f.Monic → 0 < f.natDegree → d ≠ 0 →
    (∃ (k : Type) (_ : Field k) (_ : Finite k) (_ : Algebra k F) (g : k[X][X]),
      g.map (Polynomial.mapRingHom (algebraMap k F)) = f) →
    ∃ a z : AlgebraicClosure F, aeval a d ≠ 0 ∧ f.eval₂ (aeval a).toRingHom z = 0 ∧
      (∃ q : F[X], q.Separable ∧ Group.IsSolvable q.Gal ∧ aeval a q = 0) ∧
      (∃ r : F[X], r.Separable ∧ Group.IsSolvable r.Gal ∧ aeval z r = 0)

-- A solvable factor along a polynomial parametrization gives a point away from the divisor.
def H4 : Prop :=
  ∀ (F : Type) [Field F] (f : F[X][X]) (d : F[X]) (g h q : F[X]),
    g.natDegree ≤ 4 → h.natDegree ≤ 4 →
    q.Separable → 0 < q.natDegree → Group.IsSolvable q.Gal →
    q ∣ f.eval₂ (aeval g).toRingHom h → IsCoprime q (aeval g d) →
    ∃ (E : Type) (_ : Field E) (_ : Algebra F E),
      FiniteDimensional F E ∧ IsGalois F E ∧ Group.IsSolvable (E ≃ₐ[F] E) ∧
      ∃ a z : E, aeval a d ≠ 0 ∧ f.eval₂ (aeval a).toRingHom z = 0

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_500472_R1_H1_R1_H1_R1.H3 := by
  classical
  intro hArithmetic hJoint hConstant hParametrized p _ F _ _ hFin hGal hSol f d hf hDeg hGeom hSep hd
  by_cases hSection : ∃ g h q : F[X], g.natDegree ≤ 4 ∧ h.natDegree ≤ 4 ∧
    q.Separable ∧ 0 < q.natDegree ∧ Group.IsSolvable q.Gal ∧
    q ∣ f.eval₂ (aeval g).toRingHom h ∧ IsCoprime q (aeval g d)
  · obtain ⟨g, h, q, hg, hh, hq, hPos, hQSol, hDvd, hCoprime⟩ := hSection
    exact hParametrized F f d g h q hg hh hq hPos hQSol hDvd hCoprime
  have hPoint : ∃ a z : AlgebraicClosure F, aeval a d ≠ 0 ∧ f.eval₂ (aeval a).toRingHom z = 0 ∧
      (∃ q : F[X], q.Separable ∧ Group.IsSolvable q.Gal ∧ aeval a q = 0) ∧
      (∃ r : F[X], r.Separable ∧ Group.IsSolvable r.Gal ∧ aeval z r = 0) := by
    by_cases hc : ∃ (k : Type) (_ : Field k) (_ : Finite k) (_ : Algebra k F) (g : k[X][X]),
      g.map (Polynomial.mapRingHom (algebraMap k F)) = f
    · exact hConstant F f d hf (lt_trans (by decide : 0 < 4) hDeg) hd hc
    · exact hArithmetic p F hFin hGal hSol f d hf hDeg hGeom hSep hd hc hSection
  obtain ⟨a, z, ha, hz, ⟨q, hqSep, hqSol, hqa⟩, ⟨r, hrSep, hrSol, hrz⟩⟩ := hPoint
  obtain ⟨E, hEF, hEG, hES, haE, hzE⟩ :=
    hJoint F a z q r hqSep hqSol hqa hrSep hrSol hrz
  let a' : E := ⟨a, haE⟩
  let z' : E := ⟨z, hzE⟩
  have hEval : E.val.toRingHom.comp (aeval a').toRingHom = (aeval a).toRingHom :=
    RingHom.ext fun q ↦ (aeval_algHom_apply E.val a' q).symm
  refine ⟨E, inferInstance, inferInstance, hEF, hEG, hES, a', z', ?_, ?_⟩
  · intro h
    apply ha
    change aeval (E.val a') d = 0
    rw [aeval_algHom_apply E.val a' d, h, map_zero]
  · apply E.val.injective
    change E.val.toRingHom (f.eval₂ (aeval a').toRingHom z') = E.val.toRingHom 0
    rw [Polynomial.hom_eval₂, hEval, map_zero]
    exact hz

end OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1
