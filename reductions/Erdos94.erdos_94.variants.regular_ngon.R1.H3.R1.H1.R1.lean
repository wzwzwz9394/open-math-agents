import OMAReductions.R_Erdos94_erdos_94_variants_regular_ngon_R1_H3_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_Erdos94_erdos_94_variants_regular_ngon_R1_H3_R1_H1_R1

open Finset Filter EuclideanGeometry
open scoped Classical BigOperators EuclideanGeometry

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (P : Finset ℝ²), P.card = n → ConvexIndep (P : Set ℝ²) →
    (∃ u ∈ distanceSet P, n < distanceMultiplicity P u) →
    (∃ (q : ℕ) (f : ℝ² →ᵃ[ℝ] ℝ²) (c : ℝ), 1048576 ≤ q ∧
      0 < c ∧ (∀ x y, dist (f x) (f y) = c*dist x y) ∧
      (Erdos94.regularNGon q).image f ⊆ P ∧ P.card ≤ 2*q) →
    ∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ)^2 ≤
      (if n % 2 = 1 then (n : ℝ)^2*((n : ℝ)-1)/2
        else (n : ℝ)^3/2-3*(n : ℝ)^2/4)

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (P : Finset ℝ²), P.card = n → ConvexIndep (P : Set ℝ²) →
    (∃ u ∈ distanceSet P, n < distanceMultiplicity P u) →
    (∃ (q : ℕ) (f : ℝ² →ᵃ[ℝ] ℝ²) (c : ℝ), 1048576 ≤ q ∧
      0 < c ∧ (∀ x y, dist (f x) (f y) = c*dist x y) ∧
      (Erdos94.regularNGon q).image f ⊆ P ∧ P.card ≤ 2*q) →
    ∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ)^2 ≤
      (if n % 2 = 1 then (n : ℝ)^2*((n : ℝ)-1)/2
        else (n : ℝ)^3/2-3*(n : ℝ)^2/4)

theorem main : H1 → H2 → OMA.R_Erdos94_erdos_94_variants_regular_ngon_R1_H3_R1.H1 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_Erdos94_erdos_94_variants_regular_ngon_R1_H3_R1_H1_R1
