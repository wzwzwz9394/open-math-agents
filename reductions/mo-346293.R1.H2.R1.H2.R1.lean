import OMAReductions.R_mo_346293_R1_H2_R1

/-!
Split H2 at d = 300.
-/

namespace OMA.R_mo_346293_R1_H2_R1_H2_R1

open CategoryTheory TopologicalSpace
open scoped Manifold ContDiff

def H1 : Prop :=
  ∀ (d : ℕ), d ≤ 300 → ∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ∞ X]
    (U : Opens X) (x : X), (U : Set X) ⊆ (chartAt (Fin d → ℂ) x).source →
      Convex ℝ (chartAt (Fin d → ℂ) x '' (U : Set X)) →
      ∀ k : ℕ, Subsingleton
        (((presheafToSheaf (Opens.grothendieckTopology (TopCat.of X)) AddCommGrpCat.{0}).obj
          ((smoothSheafCommRing (𝓘(ℂ, Fin d → ℂ)) (𝓘(ℂ, ℂ)) X ℂ).obj ⋙
            (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat.{0}))).H' (k + 1) U)

def H2 : Prop :=
  ∀ (d : ℕ), 300 < d → ∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ∞ X]
    (U : Opens X) (x : X), (U : Set X) ⊆ (chartAt (Fin d → ℂ) x).source →
      Convex ℝ (chartAt (Fin d → ℂ) x '' (U : Set X)) →
      ∀ k : ℕ, Subsingleton
        (((presheafToSheaf (Opens.grothendieckTopology (TopCat.of X)) AddCommGrpCat.{0}).obj
          ((smoothSheafCommRing (𝓘(ℂ, Fin d → ℂ)) (𝓘(ℂ, ℂ)) X ℂ).obj ⋙
            (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat.{0}))).H' (k + 1) U)

theorem main : H1 → H2 → OMA.R_mo_346293_R1_H2_R1.H2 := by
  intro h1 h2 d
  by_cases h : d ≤ 300
  · exact h1 d h
  · exact h2 d (Nat.lt_of_not_ge h)

end OMA.R_mo_346293_R1_H2_R1_H2_R1
