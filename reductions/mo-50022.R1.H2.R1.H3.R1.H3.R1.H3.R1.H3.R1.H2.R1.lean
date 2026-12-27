import OMAReductions.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_50022 Polynomial

namespace OMA.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1

private def unitSign (x : ℤ) : Prop := x = 1 ∨ x = -1

private def listLeading (a : List ℤ) : ℤ :=
  a.foldr (fun x lead => if lead = 0 then x else lead) 0

private def Eligible (a : List ℤ) : Prop :=
  (unitSign (a.getD 0 0) ∧ unitSign (listLeading a)) ∧
    a.sum ≠ 0 ∧ ¬ a.sum * listLeading a < 0

private def Witness (p : Polynomial ℤ) : Prop :=
  ∃ s : Finset ℕ, s.Nonempty ∧ 0 ∉ s ∧ p ∣ 1 - ∑ i ∈ s, X ^ i

private def period (p : Polynomial ℤ) : ℕ := (2 * p.natDegree + 1).factorial

private def BoundedUnitRoot (p : Polynomial ℤ) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ p.eval₂ (Int.castRingHom ℂ) z = 0 ∧ z ^ period p ≠ 1

-- Number theory: a divisor of a polynomial 1 - (sum of distinct positive powers)
-- has no unit-circle root outside the bounded period test.
def H1 : Prop :=
  ∀ p : Polynomial ℤ,
    (∃ z : ℂ, ‖z‖ = 1 ∧ p.eval₂ (Int.castRingHom ℂ) z = 0 ∧
      z ^ (2 * p.natDegree + 1).factorial ≠ 1) →
    ¬ ∃ s : Finset ℕ, s.Nonempty ∧ 0 ∉ s ∧ p ∣ 1 - ∑ i ∈ s, X ^ i

-- Computability: the eligibility test together with the unit-circle root test
-- is semi-decidable.
def H2 : Prop :=
  REPred (fun a : List ℤ =>
    let p := polynomialOfCoefficients a
    Eligible a ∧
      ∃ z : ℂ, ‖z‖ = 1 ∧ p.eval₂ (Int.castRingHom ℂ) z = 0 ∧
        z ^ (2 * p.natDegree + 1).factorial ≠ 1)

theorem main : H1 → H2 → OMA.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro hnt hre
  change REPred (fun a : List ℤ =>
    let p := polynomialOfCoefficients a
    Eligible a ∧ BoundedUnitRoot p ∧ ¬ Witness p)
  refine hre.of_eq fun a => ?_
  constructor
  · rintro ⟨he, hb⟩
    exact ⟨he, hb, hnt _ hb⟩
  · rintro ⟨he, hb, _⟩
    exact ⟨he, hb⟩

end OMA.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
