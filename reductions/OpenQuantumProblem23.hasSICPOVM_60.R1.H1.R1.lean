import OMAReductions.R_OpenQuantumProblem23_hasSICPOVM_60_R1
import Mathlib

-- Reduction OpenQuantumProblem23.hasSICPOVM_60.R1.H1.R1: the finite quantum dilogarithm step.
-- H1 is the input of Radchenko and Wheeler for d = 60: a finite quantum dilogarithm E on the
-- group G = ZMod 60 x ZMod 3420 (3420 = 60 * 57) for the Gaussian of their section 4.4 in Smith
-- coordinates, invariant under multiplication by the unit, with the origin value of their (37),
-- together with the common embedding of Stark reciprocity (Appleby, Flammia and Kopp) that puts
-- the restriction of E to the subgroup iota(ZMod 60 x ZMod 60) on the unit circle.
-- H2 is the finite harmonic analysis of Radchenko and Wheeler, (31) to (40): such an E restricts
-- to an array satisfying the reflection and twisted convolution identities of the parent step.
-- Formulation follows SICLean.L2b of Yaoling Yang, Hertaspace/sic-povm-lean at
-- e74571352233162adee70895903d82f8465fd054, Apache-2.0.
-- Adapted from OpenQuantumProblem23.hasSICPOVM_68.R1.H1.R1 (parent reduction by @marcusbuffett).
-- Credit: @marcusbuffett

namespace OMA.R_OpenQuantumProblem23_hasSICPOVM_60_R1_H1_R1

-- A finite quantum dilogarithm on G whose restriction to iota(ZMod 60 x ZMod 60) is unimodular
-- after one common ring endomorphism of the complex numbers.
def H1 : Prop :=
  let ex := fun (N : ℕ) (n : ℤ) => Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (N : ℂ))
  let g := fun (x : ZMod 60 × ZMod 3420) =>
    ex 60 ((x.1.val : ℤ) ^ 2 + (x.1.val : ℤ) * (x.2.val : ℤ)) * ex 6840 (3478 * (x.2.val : ℤ) ^ 2)
  let ε := fun (x : ZMod 60 × ZMod 3420) =>
    ((((x.1.val : ℤ) + (x.2.val : ℤ) : ℤ) : ZMod 60),
      (((57 * (x.1.val : ℤ) + 58 * (x.2.val : ℤ)) : ℤ) : ZMod 3420))
  let ι := fun (i j : ZMod 60) =>
    ((((2 * (j.val : ℤ) - (i.val : ℤ)) : ℤ) : ZMod 60), (((57 * (j.val : ℤ)) : ℤ) : ZMod 3420))
  let u : ℝ := (59 + Real.sqrt 3477) / 2
  ∃ (E : ZMod 60 × ZMod 3420 → ℂ) (τ : ℂ →+* ℂ),
    (∃ C : ℂ, C ≠ 0 ∧ ∀ x y, g (x + y) / (g x * g y) * E x * E y =
      C + (∑ z, E (y - z) * E z * g z * E (x - z)) / (Real.sqrt 205200 : ℂ)) ∧
    (∀ x, E x = E (ε x)) ∧
    E 0 = (Real.sqrt u : ℂ) ^ 3 ∧
    (∀ i j, (i, j) ≠ (0, 0) → ‖τ (E (ι i j))‖ = 1)

-- Every such E restricts along iota to an array with the reflection and convolution identities.
def H2 : Prop :=
  let ex := fun (N : ℕ) (n : ℤ) => Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (N : ℂ))
  let g := fun (x : ZMod 60 × ZMod 3420) =>
    ex 60 ((x.1.val : ℤ) ^ 2 + (x.1.val : ℤ) * (x.2.val : ℤ)) * ex 6840 (3478 * (x.2.val : ℤ) ^ 2)
  let ε := fun (x : ZMod 60 × ZMod 3420) =>
    ((((x.1.val : ℤ) + (x.2.val : ℤ) : ℤ) : ZMod 60),
      (((57 * (x.1.val : ℤ) + 58 * (x.2.val : ℤ)) : ℤ) : ZMod 3420))
  let ι := fun (i j : ZMod 60) =>
    ((((2 * (j.val : ℤ) - (i.val : ℤ)) : ℤ) : ZMod 60), (((57 * (j.val : ℤ)) : ℤ) : ZMod 3420))
  let u : ℝ := (59 + Real.sqrt 3477) / 2
  let e := fun (t : ZMod 60) => ZMod.stdAddChar t
  let q := fun (i j : ZMod 60) => e (i^2 - i*j + j^2)
  ∀ E : ZMod 60 × ZMod 3420 → ℂ,
    (∃ C : ℂ, C ≠ 0 ∧ ∀ x y, g (x + y) / (g x * g y) * E x * E y =
      C + (∑ z, E (y - z) * E z * g z * E (x - z)) / (Real.sqrt 205200 : ℂ)) →
    (∀ x, E x = E (ε x)) →
    E 0 = (Real.sqrt u : ℂ) ^ 3 →
    (∀ i j, (i, j) ≠ (0, 0) → E (ι i j) * E (ι (-i) (-j)) = (q i j)⁻¹) ∧
    (∀ r s, (60 : ℂ)⁻¹ * ∑ i, ∑ j, E (ι i j) * E (ι (r-i) (s-j)) * q i j * e (-i*r+j*(r-s)) =
      (Real.sqrt 57 : ℂ) * E (ι r s) + if (r,s) = (0,0) then 60 else 0)

theorem main : H1 → H2 → OMA.R_OpenQuantumProblem23_hasSICPOVM_60_R1.H1 := by
  rintro ⟨E, τ, hpent, hinv, horigin, hcircle⟩ h2
  obtain ⟨hreflect, hconv⟩ := h2 E hpent hinv horigin
  refine ⟨fun i j => E ((((2 * (j.val : ℤ) - (i.val : ℤ)) : ℤ) : ZMod 60),
    (((57 * (j.val : ℤ)) : ℤ) : ZMod 3420)), τ, ?_, hreflect, hconv, hcircle⟩
  convert horigin using 2
  simp [Prod.mk_zero_zero]

end OMA.R_OpenQuantumProblem23_hasSICPOVM_60_R1_H1_R1
