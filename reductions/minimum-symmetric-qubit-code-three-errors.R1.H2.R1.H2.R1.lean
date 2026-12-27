import OMAReductions.R_minimum_symmetric_qubit_code_three_errors_R1_H2_R1

-- Reduction minimum-symmetric-qubit-code-three-errors.R1.H2.R1.H2.R1 of step minimum-symmetric-qubit-code-three-errors.R1.H2.R1.H2
-- Adapted from Chucheng Xiang's MIT-licensed `pi-qec-t3-exact` v1.0.0 (doi:10.5281/zenodo.25003938)

/-!
Splits `¬ OMA.S_minimum_symmetric_qubit_code_three_errors.Admissible 33` into two clean steps:

- `H1`: **Dicke-subspace reduction (combinatorial bridge, ~10 KiB)**: every admissible
  permutation-invariant 3-error-correcting code on `33` qubits yields two orthonormal
  34-entry Dicke amplitude vectors `U : Fin 2 → ℕ → ℂ` satisfying the weight-6 Knill–Laflamme
  conditions expressed directly via the binomial-weighted inner product
  `∑ k ∈ range 34, (33.choose k) * star (U a k) * U b k`.
- `H2`: **34-dimensional Dicke infeasibility (3-copy `SU(2)` + PPT dual certificate)**:
  no pair `U : Fin 2 → ℕ → ℂ` satisfies the reduced Dicke Knill–Laflamme conditions at `n = 33`.

`H1` eliminates the permutation-invariance quantifier and reduces the `2^33`-dimensional ambient
space to 34 complex amplitudes per logical basis vector, while `H2` matches
`PIQEC.Lower.N33.no_pi_code_33` directly.
-/

namespace OMA.R_minimum_symmetric_qubit_code_three_errors_R1_H2_R1_H2_R1

open OMA.S_minimum_symmetric_qubit_code_three_errors

/-- `H1`: Combinatorial Dicke-subspace reduction from `Admissible 33` to 34-entry Dicke amplitudes. -/
def H1 : Prop :=
  OMA.S_minimum_symmetric_qubit_code_three_errors.Admissible 33 →
    ∃ U : Fin 2 → ℕ → ℂ,
      (∀ a b : Fin 2,
        (∑ k ∈ Finset.range 34, ((33 : ℕ).choose k : ℂ) * (star (U a k) * U b k)) =
          if a = b then 1 else 0) ∧
      (∀ P : Fin 33 → Pauli, pauliWeight P ≤ 6 →
        ∃ lam : ℂ, ∀ a b : Fin 2,
          innerProd
            (fun x => U a (Finset.univ.filter (fun i : Fin 33 => x i = true)).card)
            (applyPauli P (fun x => U b (Finset.univ.filter (fun i : Fin 33 => x i = true)).card)) =
              if a = b then lam else 0)

/-- `H2`: Non-existence of a Dicke-subspace 3-error-correcting code on `33` qubits
(closed via the exact rational 3-copy `SU(2)` + PPT dual certificate in `pi-qec-t3-exact`). -/
def H2 : Prop :=
  ¬ ∃ U : Fin 2 → ℕ → ℂ,
      (∀ a b : Fin 2,
        (∑ k ∈ Finset.range 34, ((33 : ℕ).choose k : ℂ) * (star (U a k) * U b k)) =
          if a = b then 1 else 0) ∧
      (∀ P : Fin 33 → Pauli, pauliWeight P ≤ 6 →
        ∃ lam : ℂ, ∀ a b : Fin 2,
          innerProd
            (fun x => U a (Finset.univ.filter (fun i : Fin 33 => x i = true)).card)
            (applyPauli P (fun x => U b (Finset.univ.filter (fun i : Fin 33 => x i = true)).card)) =
              if a = b then lam else 0)

theorem main : H1 → H2 → OMA.R_minimum_symmetric_qubit_code_three_errors_R1_H2_R1.H2 := by
  intro h1 h2 hadm
  exact h2 (h1 hadm)

end OMA.R_minimum_symmetric_qubit_code_three_errors_R1_H2_R1_H2_R1
