import OMAReductions.R_hartree_fock_binds_a_negative_atomic_ion_R1

-- Finite trial space and stability for neutral fluorine.
-- By @yizhizhangxiu with Codex. Based on the owner's H3_progress and H3_verify.
-- Only a reduction. The finite trial bound and approximation are NOT proved here.
-- The space uses homogeneous real harmonic polynomials of degrees zero through three.
-- An orthonormal trial family is used directly, so no conditioning factor is needed.
-- The stability constant separates half the gradient defect, 81 for the
-- direct field, 40.5 for the occupied energies, and 167 for the density error.
-- The norm budget 0.05168 is twice the finite-space energy reserve 0.02584.

namespace OMA.R_hartree_fock_binds_a_negative_atomic_ion_R1_H3_R1
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

def H1 : Prop :=
  let modes : Set (E3 → ℂ) := {f | ∃ (a : ℕ) (p : E3 → ℝ),
    ((a ∈ ([1366,2056,5656,8540,14439,210,570] : List ℕ) ∧ p = fun _ => 1) ∨
     (a ∈ ([855,1520,2731,4687,10484,120,400] : List ℕ) ∧
       ∃ i : Fin 3, p = fun x => x i) ∨
     (a ∈ ([330,1180,3600] : List ℕ) ∧
       ∃ i j : Fin 3, i ≠ j ∧
         (p = (fun x => x i * x j) ∨ p = fun x => (x i)^2 - (x j)^2)) ∨
     (a ∈ ([450,2300] : List ℕ) ∧
       (p = (fun x => x 0 * x 1 * x 2) ∨
        ∃ i j : Fin 3, i ≠ j ∧ p = fun x => x i * ((x i)^2 - 3*(x j)^2)))) ∧
    f = fun x => ((p x * Real.exp (-((a : ℝ)/1000)*‖x‖) : ℝ) : ℂ)}
  ∀ (ψ : Fin 9 → E3 → Fin 2 → ℂ) (h : Fin 9 → Fin 2 → Fin 3 → E3 → ℂ),
  IsAdmissible ψ h → (∀ i σ, (fun x => ψ i x σ) ∈ Submodule.span ℂ modes) →
  (-99.43336 : ℝ) ≤ hfEnergy 9 ψ h

def H2 : Prop :=
  let modes : Set (E3 → ℂ) := {f | ∃ (a : ℕ) (p : E3 → ℝ),
    ((a ∈ ([1366,2056,5656,8540,14439,210,570] : List ℕ) ∧ p = fun _ => 1) ∨
     (a ∈ ([855,1520,2731,4687,10484,120,400] : List ℕ) ∧
       ∃ i : Fin 3, p = fun x => x i) ∨
     (a ∈ ([330,1180,3600] : List ℕ) ∧
       ∃ i j : Fin 3, i ≠ j ∧
         (p = (fun x => x i * x j) ∨ p = fun x => (x i)^2 - (x j)^2)) ∨
     (a ∈ ([450,2300] : List ℕ) ∧
       (p = (fun x => x 0 * x 1 * x 2) ∨
        ∃ i j : Fin 3, i ≠ j ∧ p = fun x => x i * ((x i)^2 - 3*(x j)^2)))) ∧
    f = fun x => ((p x * Real.exp (-((a : ℝ)/1000)*‖x‖) : ℝ) : ℂ)}
  ∃ (φ : Fin 9 → E3 → Fin 2 → ℂ) (g : Fin 9 → Fin 2 → Fin 3 → E3 → ℂ) (ψ : Fin 9 → E3 → Fin 2 → ℂ) (h : Fin 9 → Fin 2 → Fin 3 → E3 → ℂ),
  IsAdmissible φ g ∧ (∀ (χ : Fin 9 → E3 → Fin 2 → ℂ) (k : Fin 9 → Fin 2 → Fin 3 → E3 → ℂ), IsAdmissible χ k → hfEnergy 9 φ g ≤ hfEnergy 9 χ k) ∧
  IsAdmissible ψ h ∧ (∀ i σ, (fun x => ψ i x σ) ∈ Submodule.span ℂ modes) ∧
  (∑ i, ∑ σ, ∑ j, (∫ x, ‖h i σ j x - g i σ j x‖ ^ 2)) +
    577 * (∑ i, ∑ σ, (∫ x, ‖ψ i x σ - φ i x σ‖ ^ 2)) ≤ 0.05168

def H3 : Prop :=
  ∀ (φ : Fin 9 → E3 → Fin 2 → ℂ) (g : Fin 9 → Fin 2 → Fin 3 → E3 → ℂ) (ψ : Fin 9 → E3 → Fin 2 → ℂ) (h : Fin 9 → Fin 2 → Fin 3 → E3 → ℂ),
  IsAdmissible φ g → (∀ (χ : Fin 9 → E3 → Fin 2 → ℂ) (k : Fin 9 → Fin 2 → Fin 3 → E3 → ℂ), IsAdmissible χ k → hfEnergy 9 φ g ≤ hfEnergy 9 χ k) →
  IsAdmissible ψ h →
  let d : ℝ :=
    (∑ i, ∑ σ, ∑ j, (∫ x, ‖h i σ j x - g i σ j x‖ ^ 2)) +
        577 * (∑ i, ∑ σ, (∫ x, ‖ψ i x σ - φ i x σ‖ ^ 2))
  d ≤ 0.05168 → hfEnergy 9 ψ h - hfEnergy 9 φ g ≤ d / 2

theorem main : H1 → H2 → H3 → OMA.R_hartree_fock_binds_a_negative_atomic_ion_R1.H3 := by
  intro bound approx stability χ k adm
  obtain ⟨φ,g,ψ,h,ag,mn,atry,mem,small⟩ := approx
  have lower := bound ψ h atry mem
  have upper := stability φ g ψ h ag mn atry small
  have le := mn χ k adm
  change (-994592/10000 : ℝ) ≤ hfEnergy 9 χ k
  linarith only [lower,upper,small,le]

end OMA.R_hartree_fock_binds_a_negative_atomic_ion_R1_H3_R1
