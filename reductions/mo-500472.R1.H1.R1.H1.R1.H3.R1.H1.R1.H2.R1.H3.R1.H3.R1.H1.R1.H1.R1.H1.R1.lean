import OMAReductions.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Separate low-degree resultant factors from roots over solvable stages. -/

open Polynomial

namespace OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1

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

private theorem permFourSolvable : Group.IsSolvable (Equiv.Perm (Fin 4)) := by
  let A := alternatingGroup (Fin 4)
  let N := alternatingGroup.kleinFour (Fin 4)
  have h4 : Nat.card (Fin 4) = 4 := by simp
  have : N.Normal := alternatingGroup.normal_kleinFour h4
  have hKlein : IsKleinFour N := alternatingGroup.kleinFour_isKleinFour h4
  have : IsMulCommutative N := hKlein.isMulCommutative
  have hIndex := N.index_mul_card
  rw [N.index_eq_card, alternatingGroup.kleinFour_card_of_card_eq_four h4,
    alternatingGroup.card_of_card_eq_four h4] at hIndex
  change Nat.card (A ⧸ N) * 4 = 12 at hIndex
  have hCard : Nat.card (A ⧸ N) = 3 := by omega
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : IsCyclic (A ⧸ N) := isCyclic_of_prime_card hCard
  have : Group.IsSolvable A := (Group.isSolvable_iff_subgroup_quotient N).mpr
    ⟨Group.isSolvable_of_comm mul_comm', Group.isSolvable_of_comm mul_comm'⟩
  apply Group.isSolvable_of_ker_le_range A.subtype Equiv.Perm.sign
  rw [A.range_subtype]
  exact le_rfl

private theorem solvableOfDegreeLEFour {F : Type} [Field F] (q : F[X])
    (hDegree : q.natDegree ≤ 4) : Group.IsSolvable q.Gal := by
  classical
  let L := q.SplittingField
  have : Fact ((q.map (algebraMap F L)).Splits) := ⟨SplittingField.splits q⟩
  have hCard : Fintype.card (q.rootSet L) ≤ 4 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact (q.ncard_rootSet_le L).trans hDegree
  let e : q.rootSet L ↪ Fin 4 :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hCard)
  have : Group.IsSolvable (Equiv.Perm (Fin 4)) := permFourSolvable
  have : Group.IsSolvable (Equiv.Perm (q.rootSet L)) :=
    Group.isSolvable_of_isSolvable_injective
      (Equiv.Perm.extendDomainHom_injective (Equiv.ofInjective e e.injective))
  exact Group.isSolvable_of_isSolvable_injective (Gal.galActionHom_injective q L)

private def LowDegreeFactor {F : Type} [Field F] (f : F[X][X]) (d : F[X]) : Prop :=
  ∃ r s : F[X], 0 < r.natDegree ∧ r.natDegree ≤ 4 ∧ r.Separable ∧
    s.Monic ∧ s.Separable ∧ r ∣ f.resultant (s.map C) ∧ IsCoprime r d ∧
    Group.IsSolvable s.Gal

-- Find a root over a solvable stage when no factor of degree at most four works.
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
      ¬ SolvableCover f d → ¬ LowDegreeFactor f d →
      ∃ s : F[X], s.Monic ∧ s.Separable ∧ Group.IsSolvable s.Gal ∧
        ∃ (E : Type) (_ : Field E) (_ : Algebra F E),
          FiniteDimensional F E ∧ IsGalois F E ∧ Group.IsSolvable (E ≃ₐ[F] E) ∧
          ∃ a : E, aeval a (f.resultant (s.map C)) = 0 ∧ aeval a d ≠ 0

-- Extract the minimal polynomial of a root away from the excluded divisor.
def H2 : Prop :=
  ∀ (F E : Type) [Field F] [Field E] [Algebra F E],
    IsGalois F E → Group.IsSolvable (E ≃ₐ[F] E) →
    ∀ (a : E) (v d : F[X]), aeval a v = 0 → aeval a d ≠ 0 →
      ∃ r : F[X], 0 < r.natDegree ∧ r.Separable ∧ Group.IsSolvable r.Gal ∧
        r ∣ v ∧ IsCoprime r d

theorem main : H1 → H2 → OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
  classical
  intro arithmetic extract p hp F hF hAlg hFin hGal hSol f d hf hDeg
    hRes hGeom hSep hd hConst hParam hSmall hGen hFixed hConstant hCover
  by_cases hPair : LowDegreeFactor f d
  · obtain ⟨r, s, hr, hrDeg, hrSep, hs, hsSep, hDiv, hCoprime, hsSolvable⟩ := hPair
    exact ⟨r, s, hr, hrSep, solvableOfDegreeLEFour r hrDeg, hs, hsSep,
      hsSolvable, hDiv, hCoprime⟩
  obtain ⟨s, hs, hsSep, hsSolvable, E, hE, hFE, _, hGalE, hSolE, a, ha, hAvoid⟩ :=
    arithmetic p F hFin hGal hSol f d hf hDeg hRes hGeom hSep hd
      hConst hParam hSmall hGen hFixed hConstant hCover hPair
  obtain ⟨r, hr, hrSep, hrSolvable, hDiv, hCoprime⟩ :=
    extract F E hGalE hSolE a _ d ha hAvoid
  exact ⟨r, s, hr, hrSep, hrSolvable, hs, hsSep, hsSolvable, hDiv, hCoprime⟩

end OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
