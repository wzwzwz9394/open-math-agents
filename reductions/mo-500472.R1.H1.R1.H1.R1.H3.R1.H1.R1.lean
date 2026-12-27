import OMAReductions.R_mo_500472_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
A single polynomial quotient represents both coordinates of a solvable point.
-/

open Polynomial

namespace OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1

private theorem byDegree {F : Type} [Field F] {point sectionExists : Prop}
    {residue : F[X] → Prop} {bound : ℕ}
    (hBridge : (point ↔ ∃ q, residue q) ∧ (sectionExists → point))
    (hArithmetic : ¬ sectionExists → (∀ q, q.natDegree ≤ bound → ¬ residue q) →
      ∃ q, bound < q.natDegree ∧ residue q) : point := by
  classical
  by_cases hSection : sectionExists
  · exact hBridge.2 hSection
  apply hBridge.1.mpr
  by_cases hSmall : ∃ q, q.natDegree ≤ bound ∧ residue q
  · obtain ⟨q, _, hq⟩ := hSmall
    exact ⟨q, hq⟩
  · obtain ⟨q, _, hq⟩ := hArithmetic hSection (fun q hDeg hRes ↦ hSmall ⟨q, hDeg, hRes⟩)
    exact ⟨q, hq⟩

-- A primitive polynomial with two reduced residues describes the point.
-- Kummer and Artin-Schreier sections give points without a Galois group test.
def H1 : Prop :=
  ∀ (F : Type) [Field F] (f : F[X][X]) (d : F[X]),
    let point :=
      ∃ a z : AlgebraicClosure F, aeval a d ≠ 0 ∧ f.eval₂ (aeval a).toRingHom z = 0 ∧
        (∃ q : F[X], q.Separable ∧ Group.IsSolvable q.Gal ∧ aeval a q = 0) ∧
        (∃ r : F[X], r.Separable ∧ Group.IsSolvable r.Gal ∧ aeval z r = 0)
    let residue :=
      fun q : F[X] ↦
        q.Monic ∧ Irreducible q ∧ q.Separable ∧ Group.IsSolvable q.Gal ∧
          ∃ g h : F[X], g.natDegree < q.natDegree ∧ h.natDegree < q.natDegree ∧
            f.eval₂ (aeval g).toRingHom h %ₘ q = 0 ∧ aeval g d %ₘ q ≠ 0
    let kummer :=
      ∃ (n : ℕ) (b : F) (g h : F[X]), 0 < n ∧
        let q : F[X] := X ^ n - C b
        q.Separable ∧ q ∣ f.eval₂ (aeval g).toRingHom h ∧ IsCoprime q (aeval g d)
    let artinSchreier :=
      ∃ (p : ℕ) (b : F) (g h : F[X]), p.Prime ∧ CharP F p ∧
        let q : F[X] := X ^ p - X - C b
        q.Separable ∧ q ∣ f.eval₂ (aeval g).toRingHom h ∧ IsCoprime q (aeval g d)
    (point ↔ ∃ q : F[X], residue q) ∧ (kummer ∨ artinSchreier → point)

-- Arithmetic existence after excluding both types of sections and low degree residue points.
def H2 : Prop :=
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
      let residue :=
        fun q : F[X] ↦
          q.Monic ∧ Irreducible q ∧ q.Separable ∧ Group.IsSolvable q.Gal ∧
            ∃ g h : F[X], g.natDegree < q.natDegree ∧ h.natDegree < q.natDegree ∧
              f.eval₂ (aeval g).toRingHom h %ₘ q = 0 ∧ aeval g d %ₘ q ≠ 0
      let kummer :=
        ∃ (n : ℕ) (b : F) (g h : F[X]), 0 < n ∧
          let q : F[X] := X ^ n - C b
          q.Separable ∧ q ∣ f.eval₂ (aeval g).toRingHom h ∧ IsCoprime q (aeval g d)
      let artinSchreier :=
        ∃ (p : ℕ) (b : F) (g h : F[X]), p.Prime ∧ CharP F p ∧
          let q : F[X] := X ^ p - X - C b
          q.Separable ∧ q ∣ f.eval₂ (aeval g).toRingHom h ∧ IsCoprime q (aeval g d)
      ¬ (kummer ∨ artinSchreier) →
      (∀ q : F[X], q.natDegree ≤ 2 * f.natDegree → ¬ residue q) →
      ∃ q : F[X], 2 * f.natDegree < q.natDegree ∧ residue q

theorem main : H1 → H2 → OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro hBridge hArithmetic p _ F _ _ hFin hGal hSol f d hf hDeg hGeom hSep hd hConst hParam
  exact byDegree (hBridge F f d) (hArithmetic p F hFin hGal hSol f d hf hDeg hGeom hSep hd hConst hParam)

end OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1
