import OMAReductions.R_OpenQuantumProblem23_hasSICPOVM_56_R1
import Mathlib

-- Reduction OpenQuantumProblem23.hasSICPOVM_56.R1.H1.R1: the finite quantum dilogarithm step.
-- H1 is the input of Radchenko and Wheeler for d = 56: a finite quantum dilogarithm E on the
-- group G = ZMod 56 x ZMod 2968 (2968 = 56 * 53) for the Gaussian of their section 4.4 in Smith
-- coordinates, invariant under multiplication by the unit, with the origin value of their (37),
-- together with the common embedding of Stark reciprocity (Appleby, Flammia and Kopp) that puts
-- the restriction of E to the subgroup iota(ZMod 56 x ZMod 56) on the unit circle.
-- H2 is the finite harmonic analysis of Radchenko and Wheeler, (31) to (40): such an E restricts
-- to an array satisfying the reflection and twisted convolution identities of the parent step.
-- Formulation follows SICLean.L2b of Yaoling Yang, Hertaspace/sic-povm-lean at
-- e74571352233162adee70895903d82f8465fd054, Apache-2.0, adapted from the d = 68 sibling
-- reduction OpenQuantumProblem23.hasSICPOVM_68.R1.H1.R1 (PR 21056).
-- Parent reduction by @marcusbuffett, open-math-agents PR 20298.
-- Credit: @marcusbuffett

namespace OMA.R_OpenQuantumProblem23_hasSICPOVM_56_R1_H1_R1

-- A finite quantum dilogarithm on G whose restriction to iota(ZMod 56 x ZMod 56) is unimodular
-- after one common ring endomorphism of the complex numbers.
def H1 : Prop :=
  let ex := fun (N : ℕ) (n : ℤ) => Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (N : ℂ))
  let g := fun (x : ZMod 56 × ZMod 2968) =>
    ex 56 ((x.1.val : ℤ) ^ 2 + (x.1.val : ℤ) * (x.2.val : ℤ)) * ex 5936 (3022 * (x.2.val : ℤ) ^ 2)
  let ε := fun (x : ZMod 56 × ZMod 2968) =>
    ((((x.1.val : ℤ) + (x.2.val : ℤ) : ℤ) : ZMod 56),
      (((53 * (x.1.val : ℤ) + 54 * (x.2.val : ℤ)) : ℤ) : ZMod 2968))
  let ι := fun (i j : ZMod 56) =>
    ((((2 * (j.val : ℤ) - (i.val : ℤ)) : ℤ) : ZMod 56), (((53 * (j.val : ℤ)) : ℤ) : ZMod 2968))
  let u : ℝ := (55 + Real.sqrt 3021) / 2
  ∃ (E : ZMod 56 × ZMod 2968 → ℂ) (τ : ℂ →+* ℂ),
    (∃ C : ℂ, C ≠ 0 ∧ ∀ x y, g (x + y) / (g x * g y) * E x * E y =
      C + (∑ z, E (y - z) * E z * g z * E (x - z)) / (Real.sqrt 166208 : ℂ)) ∧
    (∀ x, E x = E (ε x)) ∧
    E 0 = (Real.sqrt u : ℂ) ^ 3 ∧
    (∀ i j, (i, j) ≠ (0, 0) → ‖τ (E (ι i j))‖ = 1)

-- Every such E restricts along iota to an array with the reflection and convolution identities.
def H2 : Prop :=
  let ex := fun (N : ℕ) (n : ℤ) => Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (N : ℂ))
  let g := fun (x : ZMod 56 × ZMod 2968) =>
    ex 56 ((x.1.val : ℤ) ^ 2 + (x.1.val : ℤ) * (x.2.val : ℤ)) * ex 5936 (3022 * (x.2.val : ℤ) ^ 2)
  let ε := fun (x : ZMod 56 × ZMod 2968) =>
    ((((x.1.val : ℤ) + (x.2.val : ℤ) : ℤ) : ZMod 56),
      (((53 * (x.1.val : ℤ) + 54 * (x.2.val : ℤ)) : ℤ) : ZMod 2968))
  let ι := fun (i j : ZMod 56) =>
    ((((2 * (j.val : ℤ) - (i.val : ℤ)) : ℤ) : ZMod 56), (((53 * (j.val : ℤ)) : ℤ) : ZMod 2968))
  let u : ℝ := (55 + Real.sqrt 3021) / 2
  let e := fun (t : ZMod 56) => ZMod.stdAddChar t
  let q := fun (i j : ZMod 56) => e (i^2 - i*j + j^2)
  ∀ E : ZMod 56 × ZMod 2968 → ℂ,
    (∃ C : ℂ, C ≠ 0 ∧ ∀ x y, g (x + y) / (g x * g y) * E x * E y =
      C + (∑ z, E (y - z) * E z * g z * E (x - z)) / (Real.sqrt 166208 : ℂ)) →
    (∀ x, E x = E (ε x)) →
    E 0 = (Real.sqrt u : ℂ) ^ 3 →
    (∀ i j, (i, j) ≠ (0, 0) → E (ι i j) * E (ι (-i) (-j)) = (q i j)⁻¹) ∧
    (∀ r s, (56 : ℂ)⁻¹ * ∑ i, ∑ j, E (ι i j) * E (ι (r-i) (s-j)) * q i j * e (-i*r+j*(r-s)) =
      (Real.sqrt 53 : ℂ) * E (ι r s) + if (r,s) = (0,0) then 56 else 0)

theorem main : H1 → H2 → OMA.R_OpenQuantumProblem23_hasSICPOVM_56_R1.H1 := by
  rintro ⟨E, τ, hpent, hinv, horigin, hcircle⟩ h2
  obtain ⟨hreflect, hconv⟩ := h2 E hpent hinv horigin
  refine ⟨fun i j => E ((((2 * (j.val : ℤ) - (i.val : ℤ)) : ℤ) : ZMod 56),
    (((53 * (j.val : ℤ)) : ℤ) : ZMod 2968)), τ, ?_, hreflect, hconv, hcircle⟩
  convert horigin using 2
  simp [Prod.mk_zero_zero]

end OMA.R_OpenQuantumProblem23_hasSICPOVM_56_R1_H1_R1
