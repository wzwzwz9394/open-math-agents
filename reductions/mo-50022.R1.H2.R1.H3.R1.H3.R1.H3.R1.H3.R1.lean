import OMAReductions.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_50022 Polynomial

namespace OMA.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1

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

private def RootBounds (p : Polynomial ℤ) : Prop :=
  (∀ z : ℂ, p.eval₂ (Int.castRingHom ℂ) z = 0 → 1 / 2 < ‖z‖ ∧ ‖z‖ < 2) ∧
  (∀ r : ℝ, 0 < r → p.eval₂ (Int.castRingHom ℝ) r = 0 →
    r ≤ 1 ∧ ∀ z : ℂ, p.eval₂ (Int.castRingHom ℂ) z = 0 → r ≤ ‖z‖) ∧
  (∀ k : ℕ, ∃ t : Finset ℕ, t ⊆ Finset.range (k + 1) ∧ 0 ∉ t ∧
    ∀ z : ℂ, p.eval₂ (Int.castRingHom ℂ) z = 0 → ‖z‖ < 1 →
      ‖1 - ∑ i ∈ t, z ^ i‖ * (1 - ‖z‖) ≤ ‖z‖ ^ (k + 1))

-- The root bounds and all prefix tests can be confirmed for eligible polynomials
-- with a unit-circle root of infinite order.
def H1 : Prop :=
  REPred (fun a : List ℤ =>
    let p := polynomialOfCoefficients a
    Eligible a ∧ BoundedUnitRoot p ∧ RootBounds p)

-- Non-divisibility can be certified for eligible polynomials with a unit-circle
-- root of infinite order.
def H2 : Prop :=
  REPred (fun a : List ℤ =>
    let p := polynomialOfCoefficients a
    Eligible a ∧ BoundedUnitRoot p ∧ ¬ Witness p)

theorem main : H1 → H2 → OMA.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2
  unfold H1 REPred at h1
  unfold H2 REPred at h2
  change REPred (fun a : List ℤ =>
    let p := polynomialOfCoefficients a
    Eligible a ∧ BoundedUnitRoot p ∧ RootBounds p ∧ ¬ Witness p)
  have hb := Partrec.bind h1 ((h2.comp Computable.fst).to₂)
  refine hb.dom_re.of_eq fun a => ?_
  simp only [Part.bind_dom, Part.assert, Part.some_dom, exists_prop, and_true]
  constructor
  · rintro ⟨⟨he, hu, hr⟩, ⟨_, _, hw⟩⟩
    exact ⟨he, hu, hr, hw⟩
  · rintro ⟨he, hu, hr, hw⟩
    exact ⟨⟨he, hu, hr⟩, ⟨he, hu, hw⟩⟩

end OMA.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
