import OMAReductions.R_minimum_symmetric_qubit_code_three_errors_R1

-- Reduction minimum-symmetric-qubit-code-three-errors.R1.H3.R1 of step minimum-symmetric-qubit-code-three-errors.R1.H3

/-!
Splits `¬ OMA.S_minimum_symmetric_qubit_code_three_errors.Admissible 35 ∧ ¬ OMA.S_minimum_symmetric_qubit_code_three_errors.Admissible 36` into:
- `H1`: non-existence on `35` qubits,
- `H2`: non-existence on `36` qubits.
-/

namespace OMA.R_minimum_symmetric_qubit_code_three_errors_R1_H3_R1

/-- Non-existence of an admissible 3-error-correcting permutation-invariant code on `35` qubits. -/
def H1 : Prop :=
  ¬ OMA.S_minimum_symmetric_qubit_code_three_errors.Admissible 35

/-- Non-existence of an admissible 3-error-correcting permutation-invariant code on `36` qubits. -/
def H2 : Prop :=
  ¬ OMA.S_minimum_symmetric_qubit_code_three_errors.Admissible 36

theorem main : H1 → H2 → OMA.R_minimum_symmetric_qubit_code_three_errors_R1.H3 :=
  fun h1 h2 => And.intro h1 h2

end OMA.R_minimum_symmetric_qubit_code_three_errors_R1_H3_R1
