import OMAReductions.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Reduction Erdos1062.erdos_1062.parts.ii.R1.H2.R1.H2.R1.H3.R1.H2.R1 of Erdős Problem 1062 (Part ii)
-- Credit: @wojcik-kacper
-- Proof architecture: Liam Kruer and Jensen Kohlmeyer, hexagon:2611.00774v1 (CC BY 4.0)
-- Lean 4 formalization source: miraleung/formal-conjectures-proofs/erdos-1062 (Apache-2.0)

/-
# Two-Way Split of the Three-Place Rational Subspace Theorem (Theorem 7.1)

Splits `OMA.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H3_R1.H2` (the three-place rational
Subspace Theorem for `v ∈ {∞, 2, 3}`) at the exact hyperplane-finiteness interface:

1. `H1`: **Hyperplane finiteness (Steps 5-8)** — for every `n ≥ 2`, `A ∈ GL_n(ℚ)`, three-place
   exponents `cInf, c2, c3` with `c2, c3 ≤ 0` and `∑ (cInf + c2 + c3) < 0`, and constant `C ≥ 1`,
   all hyperplanes spanned by `n - 1` linearly independent integer solutions belong to a finite
   family of proper `ℚ`-subspaces.
   Will be further split into `hyperplane_roth_lemma` (~266 KB) and
   `Dichotomy + AuxPoly + HyperplaneFiniteness` (~290 KB).
2. `H2`: **Compound matrix reduction and LLL/Davenport rounding (Steps 2-4)** — assuming
   hyperplane finiteness, proves the full three-place rational Subspace Theorem.
   Source modules: `Erdos1062Lattice`, `Erdos1062Davenport`, `Erdos1062Compound`,
   `Erdos1062SubspaceProof` (~380 KB, already ported and verified).
-/

namespace OMA.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H3_R1_H2_R1

open scoped BigOperators

/-- Hyperplane finiteness (Steps 5-8): all hyperplanes spanned by `n - 1` linearly independent
small integer solutions lie in a finite family of proper `ℚ`-subspaces. -/
def H1 : Prop :=
  ∀ {n : ℕ} (_ : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℚ) (_ : IsUnit A.det)
    (cInf c2 c3 : Fin n → ℝ)
    (_ : ∀ i, c2 i ≤ 0) (_ : ∀ i, c3 i ≤ 0)
    (_ : (∑ i, cInf i) + (∑ i, c2 i) + (∑ i, c3 i) < 0)
    {C : ℝ} (_ : 1 ≤ C),
    ∃ S : Finset (Submodule ℚ (Fin n → ℚ)),
      (∀ W ∈ S, W ≠ ⊤) ∧
      ∀ (q : ℝ), 0 ≤ q →
        ∀ (y : Fin (n - 1) → (Fin n → ℤ)),
          LinearIndependent ℚ (fun b i => (y b i : ℚ)) →
          (∀ b i, |∑ j, (A i j : ℝ) * (y b j : ℝ)| ≤ C * Real.exp (cInf i * q)) →
          (∀ b i, (padicNorm 2 (y b i : ℚ) : ℝ) ≤ C * Real.exp (c2 i * q)) →
          (∀ b i, (padicNorm 3 (y b i : ℚ) : ℝ) ≤ C * Real.exp (c3 i * q)) →
          Submodule.span ℚ (Set.range (fun b i => (y b i : ℚ))) ∈ S

/-- Steps 2-4 (LLL reduction, Davenport rounding, compound matrix reduction) yielding the
three-place rational Subspace Theorem from hyperplane finiteness. -/
def H2 : Prop :=
  (∀ {n : ℕ} (_ : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℚ) (_ : IsUnit A.det)
    (cInf c2 c3 : Fin n → ℝ)
    (_ : ∀ i, c2 i ≤ 0) (_ : ∀ i, c3 i ≤ 0)
    (_ : (∑ i, cInf i) + (∑ i, c2 i) + (∑ i, c3 i) < 0)
    {C : ℝ} (_ : 1 ≤ C),
    ∃ S : Finset (Submodule ℚ (Fin n → ℚ)),
      (∀ W ∈ S, W ≠ ⊤) ∧
      ∀ (q : ℝ), 0 ≤ q →
        ∀ (y : Fin (n - 1) → (Fin n → ℤ)),
          LinearIndependent ℚ (fun b i => (y b i : ℚ)) →
          (∀ b i, |∑ j, (A i j : ℝ) * (y b j : ℝ)| ≤ C * Real.exp (cInf i * q)) →
          (∀ b i, (padicNorm 2 (y b i : ℚ) : ℝ) ≤ C * Real.exp (c2 i * q)) →
          (∀ b i, (padicNorm 3 (y b i : ℚ) : ℝ) ≤ C * Real.exp (c3 i * q)) →
          Submodule.span ℚ (Set.range (fun b i => (y b i : ℚ))) ∈ S) →
  ∀ (d : ℕ) (_ : 2 ≤ d) (A : Matrix (Fin d) (Fin d) ℚ) (_ : IsUnit A.det)
    (cInf c2 c3 : Fin d → ℝ) (_ : ∀ i, c2 i ≤ 0) (_ : ∀ i, c3 i ≤ 0)
    (_ : (∑ i, cInf i) + (∑ i, c2 i) + (∑ i, c3 i) < 0),
    ∃ S : Finset (Submodule ℚ (Fin d → ℚ)),
      (∀ W ∈ S, W ≠ ⊤) ∧
      ∀ (q : ℝ), 0 ≤ q → ∀ (x : Fin d → ℤ),
        (∀ i, |(∑ j, (A i j : ℝ) * (x j : ℝ))| ≤ Real.exp (cInf i * q)) →
        (∀ i, (padicNorm 2 (x i : ℚ) : ℝ) ≤ Real.exp (c2 i * q)) →
        (∀ i, (padicNorm 3 (x i : ℚ) : ℝ) ≤ Real.exp (c3 i * q)) →
        ∃ W ∈ S, (fun i => (x i : ℚ)) ∈ W

theorem main : H1 → H2 → OMA.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2
  exact h2 h1

end OMA.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H3_R1_H2_R1
