import OMAReductions.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Reduction Erdos1062.erdos_1062.parts.ii.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1.R1 of Erdős Problem 1062 (Part ii)
-- Credit: @wojcik-kacper
-- Proof architecture: Liam Kruer and Jensen Kohlmeyer, hexagon:2611.00774v1 (CC BY 4.0)
-- Lean 4 formalization source: miraleung/formal-conjectures-proofs/erdos-1062 (Apache-2.0)

/-
# Two-Way Split of Hyperplane Finiteness (Steps 5-8)

Splits `OMA.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1` (hyperplane finiteness for the three-place rational Subspace Theorem)
at the product-of-rational-hyperplanes Roth lemma interface:

1. `H1`: **Product-of-rational-hyperplanes Roth's lemma (Step 6)** — for a nonzero
   multihomogeneous integer polynomial `P` of multidegree `r` and `m` rational hyperplanes with
   sufficiently large coordinate ratios, some pure Hasse derivative of small weighted order fails
   to vanish on the product of hyperplanes.
   Source modules: `Erdos1062Roth`, `Erdos1062Hyperplane` (plus `mvPolynomial_exists_eval_ne_zero_grid`
   from `Erdos1062Dichotomy` and `IsMultiHomogeneous` from `Erdos1062AuxPoly`, ~269 KB).
2. `H2`: **Hyperplane finiteness from hyperplane Roth's lemma (Steps 5, 7-8)** — assuming
   the product-of-rational-hyperplanes Roth lemma, proves hyperplane finiteness via the
   three-place height dichotomy and balanced auxiliary polynomial construction.
   Source modules: `Erdos1062Dichotomy`, `Erdos1062AuxPoly`, `Erdos1062HyperplaneFiniteness` (~295 KB).
-/

namespace OMA.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1

open scoped BigOperators

/-- Step 6 (product-of-rational-hyperplanes Roth's lemma), stated without extra top-level
definitions. -/
def H1 : Prop :=
  ∀ {m n : ℕ} (hm : 0 < m) (P : MvPolynomial (Fin m × Fin n) ℤ) (_ : P ≠ 0)
    (r : Fin m → ℕ) (_ : ∀ h, 0 < r h)
    (_ : ∀ e ∈ P.support, ∀ h, (∑ i, e (h, i)) = r h)
    (w : Fin m → Fin n → ℤ) (i₀ j₀ : Fin m → Fin n)
    (_ : ∀ h, j₀ h ≠ i₀ h) (_ : ∀ h, w h (i₀ h) ≠ 0)
    (η : ℝ) (_ : 0 < η) (_ : η ≤ 1 / 2)
    (_ : ∀ h : Fin (m - 1), (r ⟨h.1 + 1, by omega⟩ : ℝ) ≤ η ^ (2 ^ (m - 1)) * (r ⟨h.1, by omega⟩ : ℝ))
    (_ : ∀ h, Real.log ((∑ α ∈ P.support, (P.coeff α).natAbs : ℕ) : ℝ) + 4 * (m : ℝ) * (r ⟨0, hm⟩ : ℝ) ≤
      η ^ (2 ^ (m - 1)) * (r h : ℝ) *
        Real.log (max (-(w h (j₀ h) : ℚ) / (w h (i₀ h) : ℚ)).num.natAbs
          (-(w h (j₀ h) : ℚ) / (w h (i₀ h) : ℚ)).den : ℝ)),
    ∃ j : Fin m → ℕ, (∑ h, (j h : ℝ) / (r h : ℝ)) ≤ 2 * (m : ℝ) * η ∧
      ∃ x : Fin m → Fin n → ℚ, (∀ h, ∑ i, (w h i : ℚ) * x h i = 0) ∧
        MvPolynomial.aeval (fun p : Fin m × Fin n => x p.1 p.2)
          (∑ α ∈ P.support,
            MvPolynomial.monomial
              (α - Finsupp.equivFunOnFinite.symm (fun p => if p.2 = i₀ p.1 then j p.1 else 0))
              (P.coeff α * ∏ p : Fin m × Fin n, ((α p).choose (if p.2 = i₀ p.1 then j p.1 else 0) : ℤ))) ≠ 0

/-- Steps 5, 7-8 (hyperplane finiteness) assuming the product-of-rational-hyperplanes Roth
lemma. -/
def H2 : Prop :=
  (∀ {m n : ℕ} (hm : 0 < m) (P : MvPolynomial (Fin m × Fin n) ℤ) (_ : P ≠ 0)
    (r : Fin m → ℕ) (_ : ∀ h, 0 < r h)
    (_ : ∀ e ∈ P.support, ∀ h, (∑ i, e (h, i)) = r h)
    (w : Fin m → Fin n → ℤ) (i₀ j₀ : Fin m → Fin n)
    (_ : ∀ h, j₀ h ≠ i₀ h) (_ : ∀ h, w h (i₀ h) ≠ 0)
    (η : ℝ) (_ : 0 < η) (_ : η ≤ 1 / 2)
    (_ : ∀ h : Fin (m - 1), (r ⟨h.1 + 1, by omega⟩ : ℝ) ≤ η ^ (2 ^ (m - 1)) * (r ⟨h.1, by omega⟩ : ℝ))
    (_ : ∀ h, Real.log ((∑ α ∈ P.support, (P.coeff α).natAbs : ℕ) : ℝ) + 4 * (m : ℝ) * (r ⟨0, hm⟩ : ℝ) ≤
      η ^ (2 ^ (m - 1)) * (r h : ℝ) *
        Real.log (max (-(w h (j₀ h) : ℚ) / (w h (i₀ h) : ℚ)).num.natAbs
          (-(w h (j₀ h) : ℚ) / (w h (i₀ h) : ℚ)).den : ℝ)),
    ∃ j : Fin m → ℕ, (∑ h, (j h : ℝ) / (r h : ℝ)) ≤ 2 * (m : ℝ) * η ∧
      ∃ x : Fin m → Fin n → ℚ, (∀ h, ∑ i, (w h i : ℚ) * x h i = 0) ∧
        MvPolynomial.aeval (fun p : Fin m × Fin n => x p.1 p.2)
          (∑ α ∈ P.support,
            MvPolynomial.monomial
              (α - Finsupp.equivFunOnFinite.symm (fun p => if p.2 = i₀ p.1 then j p.1 else 0))
              (P.coeff α * ∏ p : Fin m × Fin n, ((α p).choose (if p.2 = i₀ p.1 then j p.1 else 0) : ℤ))) ≠ 0) →
  ∀ {n : ℕ} (_ : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℚ) (_ : IsUnit A.det)
    (cInf c2 c3 : Fin n → ℝ) (_ : ∀ i, c2 i ≤ 0) (_ : ∀ i, c3 i ≤ 0)
    (_ : (∑ i, cInf i) + (∑ i, c2 i) + (∑ i, c3 i) < 0) {C : ℝ} (_ : 1 ≤ C),
    ∃ S : Finset (Submodule ℚ (Fin n → ℚ)), (∀ W ∈ S, W ≠ ⊤) ∧
      ∀ q : ℝ, 0 ≤ q → ∀ y : Fin (n - 1) → Fin n → ℤ,
        LinearIndependent ℚ (fun b i => (y b i : ℚ)) →
        (∀ b i, |∑ j, (A i j : ℝ) * (y b j : ℝ)| ≤ C * Real.exp (cInf i * q)) →
        (∀ b i, (padicNorm 2 (y b i : ℚ) : ℝ) ≤ C * Real.exp (c2 i * q)) →
        (∀ b i, (padicNorm 3 (y b i : ℚ) : ℝ) ≤ C * Real.exp (c3 i * q)) →
        Submodule.span ℚ (Set.range (fun b i => (y b i : ℚ))) ∈ S

theorem main : H1 → H2 → OMA.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2
  exact h2 h1

end OMA.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
