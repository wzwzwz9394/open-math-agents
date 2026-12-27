import OMAReductions.R_minimum_symmetric_qubit_code_three_errors_R1_H3_R1

-- Reduction minimum-symmetric-qubit-code-three-errors.R1.H3.R1.H1.R1 of step minimum-symmetric-qubit-code-three-errors.R1.H3.R1.H1
-- Adapted from Chucheng Xiang's MIT-licensed `pi-qec-t3-exact` v1.0.0 (doi:10.5281/zenodo.25003938)
-- Copyright (c) 2026 Chucheng Xiang (MIT License)

/-!
Splits `¬ OMA.S_minimum_symmetric_qubit_code_three_errors.Admissible 35` into two clean steps,
matching the merged Dicke-subspace reductions for `n = 33` (`#376663`) and `n = 34` (`#376847`):

- `H1`: **Dicke-subspace reduction (combinatorial bridge)**: every admissible permutation-invariant
  3-error-correcting code on `35` qubits yields two orthonormal 36-entry Dicke amplitude vectors
  `U : Fin 2 → ℕ → ℂ` satisfying the weight-6 Knill–Laflamme conditions expressed directly via the
  binomial-weighted inner product `∑ k ∈ range 36, (35.choose k) * star (U a k) * U b k`.
- `H2`: **36-dimensional Dicke infeasibility (4-copy `(2, 2)` pure-state SDP certificate)**:
  no pair `U : Fin 2 → ℕ → ℂ` satisfies the reduced Dicke Knill–Laflamme conditions at `n = 35`.

`H1` eliminates the permutation-invariance quantifier and reduces the `2^35`-dimensional ambient
space to 36 complex amplitudes per logical basis vector, leaving `H2` cleanly formulated in the
exact square-root-free Dicke coordinate representation used by `pi-qec-t3-exact` at `n = 35`.
-/

namespace OMA.R_minimum_symmetric_qubit_code_three_errors_R1_H3_R1_H1_R1

open OMA.S_minimum_symmetric_qubit_code_three_errors

/-- `H1`: Combinatorial Dicke-subspace reduction from `Admissible 35` to 36-entry Dicke amplitudes. -/
def H1 : Prop :=
  OMA.S_minimum_symmetric_qubit_code_three_errors.Admissible 35 →
    ∃ U : Fin 2 → ℕ → ℂ,
      (∀ a b : Fin 2,
        (∑ k ∈ Finset.range 36, ((35 : ℕ).choose k : ℂ) * (star (U a k) * U b k)) =
          if a = b then 1 else 0) ∧
      (∀ P : Fin 35 → Pauli, pauliWeight P ≤ 6 →
        ∃ lam : ℂ, ∀ a b : Fin 2,
          innerProd
            (fun x => U a (Finset.univ.filter (fun i : Fin 35 => x i = true)).card)
            (applyPauli P (fun x => U b (Finset.univ.filter (fun i : Fin 35 => x i = true)).card)) =
              if a = b then lam else 0)

/-- `H2`: Non-existence of a Dicke-subspace 3-error-correcting code on `35` qubits
(closed via the exact rational 4-copy `(2, 2)` pure-state SDP dual certificate in `pi-qec-t3-exact`). -/
def H2 : Prop :=
  ¬ ∃ U : Fin 2 → ℕ → ℂ,
      (∀ a b : Fin 2,
        (∑ k ∈ Finset.range 36, ((35 : ℕ).choose k : ℂ) * (star (U a k) * U b k)) =
          if a = b then 1 else 0) ∧
      (∀ P : Fin 35 → Pauli, pauliWeight P ≤ 6 →
        ∃ lam : ℂ, ∀ a b : Fin 2,
          innerProd
            (fun x => U a (Finset.univ.filter (fun i : Fin 35 => x i = true)).card)
            (applyPauli P (fun x => U b (Finset.univ.filter (fun i : Fin 35 => x i = true)).card)) =
              if a = b then lam else 0)

theorem main : H1 → H2 → OMA.R_minimum_symmetric_qubit_code_three_errors_R1_H3_R1.H1 := by
  intro h1 h2 hadm
  exact h2 (h1 hadm)

end OMA.R_minimum_symmetric_qubit_code_three_errors_R1_H3_R1_H1_R1
