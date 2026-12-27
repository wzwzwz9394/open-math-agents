import OMAReductions.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

open OMA.S_mo_373510 AlgebraicTopology CategoryTheory CategoryTheory.Limits

noncomputable section

private abbrev Surface := ClosedComplexManifold.{0} 2

private abbrev RealHomology (X : TopCat.{0}) (n : ℕ) : ModuleCat.{0} ℝ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj (ModuleCat.of ℝ ℝ)).obj X

private abbrev betti (X : TopCat.{0}) (n : ℕ) : ℕ :=
  Module.finrank ℝ (RealHomology X n)

private def eulerNumber (X : TopCat.{0}) : ℤ :=
  GradedObject.eulerChar (ComplexShape.down ℕ) (RealHomology X)

private theorem betti_zero (X : TopCat.{0}) [PathConnectedSpace X] :
    betti X 0 = 1 := by
  simpa using (asIso (X.singularHomology₀ε (ModuleCat.of ℝ ℝ))).toLinearEquiv.finrank_eq

private theorem betti_isZero {X : TopCat.{0}} {n : ℕ}
    (hn : IsZero (RealHomology X n)) : betti X n = 0 := by
  letI := ModuleCat.subsingleton_of_isZero hn
  exact Module.finrank_zero_of_subsingleton

private theorem euler_four (X : TopCat.{0}) (hHigh : ∀ n > 4, betti X n = 0) :
    eulerNumber X = (betti X 0 : ℤ) - betti X 1 + betti X 2 - betti X 3 + betti X 4 := by
  unfold eulerNumber
  rw [GradedObject.eulerChar_eq_sum_finSet_of_finrankSupport_subset _ _ (Finset.range 5)]
  · norm_num [Finset.sum_range_succ, ComplexShape.χ] <;> ring
  · rw [GradedObject.finrankSupport_subset_iff]
    intro n hn
    exact hHigh n (by simp at hn; omega)

-- Compact complex surfaces have finite-dimensional singular homology supported in degrees at most four.
def H1 : Prop :=
  ∀ Y : Surface, (∀ n, Module.Finite ℝ (RealHomology (TopCat.of Y.carrier) n)) ∧
    ∀ n > 4, IsZero (RealHomology (TopCat.of Y.carrier) n)

-- Poincaré duality pairs the Betti numbers in complementary degrees.
def H2 : Prop :=
  ∀ Y : Surface, let X := TopCat.of Y.carrier
    betti X 4 = betti X 0 ∧ betti X 3 = betti X 1

-- First singular homology vanishes in a simply connected space.
def H3 : Prop :=
  ∀ (X : TopCat.{0}), SimplyConnectedSpace X → IsZero (RealHomology X 1)

-- The Noether formula and the topological interpretation of the second Chern number give this value.
def H4 : Prop :=
  ∀ Y : Surface, SimplyConnectedSpace Y.carrier → Nonempty (KahlerForm Y) →
    (∃ σ : HolomorphicTwoForm Y, ∀ e z, z ∈ e.val.target → σ.form e z ≠ 0) →
    eulerNumber (TopCat.of Y.carrier) = 24

private theorem symplectic_nonvanishing (Y : Surface) (σ : HolomorphicTwoForm Y)
    (hnondegenerate : σ.IsNondegenerate) :
    ∀ e z, z ∈ e.val.target → σ.form e z ≠ 0 := by
  intro e z hz hzero
  have hv := hnondegenerate e z hz (fun _ => (1 : ℂ)) (fun w => by simp [hzero])
  exact one_ne_zero (congrFun hv 0)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro hFinite hDual hFirst hEuler Y hY
  let X := TopCat.of Y.carrier
  haveI : SimplyConnectedSpace X := hY.1
  have b0 : betti X 0 = 1 := betti_zero X
  have b1 : betti X 1 = 0 := betti_isZero (hFirst X hY.1)
  obtain ⟨b4, b3⟩ := hDual Y
  change betti X 4 = betti X 0 at b4
  change betti X 3 = betti X 1 at b3
  obtain ⟨hConnected, hKahler, σ, _, hSigma, _⟩ := hY
  have e := hEuler Y hConnected hKahler ⟨σ, symplectic_nonvanishing Y σ hSigma⟩
  change eulerNumber X = 24 at e
  rw [euler_four X (fun n hn => betti_isZero ((hFinite Y).2 n hn)),
    b4, b3, b0, b1] at e
  refine ⟨(hFinite Y).1 2, ?_⟩
  change betti X 2 ≤ 22
  omega

end

end OMA.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
