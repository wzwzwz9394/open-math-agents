import OMAReductions.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open Polynomial

namespace OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1

-- Extract a monic irreducible factor that avoids the divisor.
def H1 : Prop :=
  ∀ (F : Type) [Field F] (f : F[X][X]) (d q g h : F[X]),
    q.Separable → Group.IsSolvable q.Gal →
    q ∣ f.eval₂ (aeval g).toRingHom h → ¬ q ∣ aeval g d →
    ∃ r : F[X], r ∣ q ∧ r.Monic ∧ Irreducible r ∧ r.Separable ∧ Group.IsSolvable r.Gal ∧
      ∃ g' h' : F[X], g'.natDegree < r.natDegree ∧ h'.natDegree < r.natDegree ∧
        f.eval₂ (aeval g').toRingHom h' %ₘ r = 0 ∧ aeval g' d %ₘ r ≠ 0

-- A generically solvable cover has a separable solvable fiber away from the divisor.
def H2 : Prop :=
  ∀ (F : Type) [Field F] [Infinite F] (f : F[X][X]) (d : F[X]),
    f.Monic → (f.map (algebraMap F[X] (RatFunc F))).Separable →
    Group.IsSolvable (f.map (algebraMap F[X] (RatFunc F))).Gal → d ≠ 0 →
    ∃ a : F, d.eval a ≠ 0 ∧ (f.map (evalRingHom a)).Separable ∧
      Group.IsSolvable (f.map (evalRingHom a)).Gal

-- Find a solvable factor on a polynomial section in the remaining arithmetic case.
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
      ∃ q : F[X], Group.IsSolvable q.Gal ∧ sectionCertificate q

private theorem constantSection {F : Type} [Field F] (f : F[X][X]) (a : F) :
    f.eval₂ (aeval (C a)).toRingHom X = f.map (evalRingHom a) := by
  have hC : (aeval (C a)).toRingHom = C.comp (evalRingHom a) :=
    RingHom.ext fun b ↦ eval₂_at_apply (p := b) C a
  rw [hC, ← eval₂_map, eval₂_C_X]

theorem main : H1 → H2 → H3 → OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  classical
  intro hExtract hSpecialize hArithmetic p hp F hF hAlg hFin hGal hSol f d hf hDeg
    hGeom hSep hd hConst hParam residue kummer artinSchreier hRad hLow
  let sectionCertificate := fun q : F[X] ↦
    q.Separable ∧ ∃ g h : F[X],
      q ∣ f.eval₂ (aeval g).toRingHom h ∧ ¬ q ∣ aeval g d
  have extract (q : F[X]) (hqs : Group.IsSolvable q.Gal) (hq : sectionCertificate q) :
      ∃ r : F[X], r ∣ q ∧ residue r := by
    obtain ⟨hSepQ, g, h, hDiv, hAvoid⟩ := hq
    exact hExtract F f d q g h hSepQ hqs hDiv hAvoid
  have finish (q : F[X]) (hqs : Group.IsSolvable q.Gal) (hq : sectionCertificate q) :
      ∃ r : F[X], 2 * f.natDegree < r.natDegree ∧ residue r := by
    obtain ⟨r, _, hr⟩ := extract q hqs hq
    exact ⟨r, lt_of_not_ge (fun hb ↦ hLow r hb hr), hr⟩
  have hSmall : ¬ (∃ q : F[X], q.natDegree ≤ 2 * f.natDegree ∧ Group.IsSolvable q.Gal ∧
      sectionCertificate q) := by
    rintro ⟨q, hb, hqs, hq⟩
    obtain ⟨r, hrq, hr⟩ := extract q hqs hq
    exact hLow r ((natDegree_le_of_dvd hrq hq.1.ne_zero).trans hb) hr
  by_cases hGen : Group.IsSolvable (f.map (algebraMap F[X] (RatFunc F))).Gal
  · have : Infinite (RatFunc (ZMod p)) :=
      Infinite.of_injective _ (RatFunc.algebraMap_injective (ZMod p))
    have : Infinite F :=
      Infinite.of_injective _ (algebraMap (RatFunc (ZMod p)) F).injective
    obtain ⟨a, ha, hfs, hsg⟩ := hSpecialize F f d hf hSep hGen hd
    exfalso
    refine hParam ⟨C a, X, f.map (evalRingHom a), by simp, by simp, hfs, ?_, hsg, ?_, ?_⟩
    · rw [hf.natDegree_map]
      omega
    · rw [constantSection]
    · have hu : IsUnit (aeval (C a) d) := by
        change IsUnit (d.eval₂ C (C a))
        rw [eval₂_at_apply]
        exact ha.isUnit.map C
      obtain ⟨i, hi⟩ := isUnit_iff_exists_inv.mp hu
      exact ⟨0, i, by simpa [mul_comm] using hi⟩
  by_cases hMeta : ∃ q : F[X], derivedSeries q.Gal 2 = ⊥ ∧ sectionCertificate q
  · obtain ⟨q, hq, hSection⟩ := hMeta
    exact finish q ⟨⟨2, hq⟩⟩ hSection
  obtain ⟨q, hqs, hSection⟩ :=
    hArithmetic p F hFin hGal hSol f d hf hDeg hGeom hSep hd hConst hParam hSmall hGen hMeta
  exact finish q hqs hSection

end OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
