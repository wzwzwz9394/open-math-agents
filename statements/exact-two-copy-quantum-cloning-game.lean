import Mathlib

/-!
# Exact two-copy value of the unrestricted two-player quantum cloning game: the lower bound 9/16

Source: https://arxiv.org/html/2608.00930v1#S6

A referee holds qubits `R_1, R_2`; Alice holds qubits `A_1, A_2` and a private register `E_A` of
positive finite dimension `dA`; Bob holds `B_1, B_2` and `E_B` of dimension `dB`. The initial state
`ρ` is any positive semidefinite trace-one matrix on all registers. Both players receive the same
uniformly random `x = (x_1, x_2) ∈ {0,1}^2`; Alice applies a unitary `U_x` to `A_1 A_2 E_A` and Bob
a unitary `V_x` to `B_1 B_2 E_B`. With `Q_{0,j} = A_j`, `Q_{1,j} = B_j`, the projector `P_x`
projects each pair `(R_j, Q_{x_j, j})` onto `|Φ+> = (|00> + |11>) / √2` and is the identity on the
other registers. The value of a strategy is `(1/4) ∑_x Tr (P_x W_x ρ W_x^†)` with
`W_x = I ⊗ U_x ⊗ V_x`. The problem asks for the exact supremum; the source places it between
`(5 + √17)/16` and `(11 + √65)/32`.

PARTIAL result stated here (the supremum is NOT determined): `main` exhibits finite dimensions,
a state and response unitaries whose value is exactly `9/16`, so the supremum is at least `9/16`.

Conventions. A basis index of the joint system is `((r_1, r_2), (a_1, a_2, e_A), (b_1, b_2, e_B))`.
`phiPlus r q r' q'` is the entry of `|Φ+><Φ+|` at `((r, q), (r', q'))`, namely `1/2` if `r = q` and
`r' = q'` and `0` otherwise. `respOp U V` is the matrix of `I ⊗ U ⊗ V`.
-/

namespace OMA.S_exact_two_copy_quantum_cloning_game

open scoped Matrix ComplexOrder

/-- Basis index of a player register `(Q_1, Q_2, E)` with private dimension `d`. -/
abbrev Reg (d : ℕ) := Fin 2 × Fin 2 × Fin d

/-- Basis index of the joint system `R_1 R_2`, `A_1 A_2 E_A`, `B_1 B_2 E_B`. -/
abbrev Idx (dA dB : ℕ) := (Fin 2 × Fin 2) × Reg dA × Reg dB

/-- The value of the referee qubit `R_j` (`j = 0` stands for `R_1`, `j = 1` for `R_2`). -/
def refBit {dA dB : ℕ} (j : Fin 2) (i : Idx dA dB) : Fin 2 :=
  if j = 0 then i.1.1 else i.1.2

/-- The value of Alice's qubit `A_j`. -/
def aliceBit {dA dB : ℕ} (j : Fin 2) (i : Idx dA dB) : Fin 2 :=
  if j = 0 then i.2.1.1 else i.2.1.2.1

/-- The value of Bob's qubit `B_j`. -/
def bobBit {dA dB : ℕ} (j : Fin 2) (i : Idx dA dB) : Fin 2 :=
  if j = 0 then i.2.2.1 else i.2.2.2.1

/-- The challenge bit `x_j`. -/
def challengeBit (x : Fin 2 × Fin 2) (j : Fin 2) : Fin 2 :=
  if j = 0 then x.1 else x.2

/-- The value of the tested qubit `Q_{x_j, j}`. -/
def playedBit {dA dB : ℕ} (x : Fin 2 × Fin 2) (j : Fin 2) (i : Idx dA dB) : Fin 2 :=
  if challengeBit x j = 0 then aliceBit j i else bobBit j i

/-- The value of the untested qubit `Q_{1 - x_j, j}`. -/
def idleBit {dA dB : ℕ} (x : Fin 2 × Fin 2) (j : Fin 2) (i : Idx dA dB) : Fin 2 :=
  if challengeBit x j = 0 then bobBit j i else aliceBit j i

/-- The entry of `|Φ+><Φ+|` at `((r, q), (r', q'))`. -/
noncomputable def phiPlus (r q r' q' : Fin 2) : ℂ :=
  if r = q ∧ r' = q' then 1 / 2 else 0

/-- The projector `P_x`: `|Φ+><Φ+|` on each pair `(R_j, Q_{x_j, j})`, identity elsewhere. -/
noncomputable def projP {dA dB : ℕ} (x : Fin 2 × Fin 2) : Matrix (Idx dA dB) (Idx dA dB) ℂ :=
  fun i k =>
    (∏ j : Fin 2, phiPlus (refBit j i) (playedBit x j i) (refBit j k) (playedBit x j k)) *
      (if (∀ j : Fin 2, idleBit x j i = idleBit x j k) ∧ i.2.1.2.2 = k.2.1.2.2 ∧
          i.2.2.2.2 = k.2.2.2.2 then 1 else 0)

/-- The matrix of `I_{R_1 R_2} ⊗ U ⊗ V`. -/
noncomputable def respOp {dA dB : ℕ} (U : Matrix (Reg dA) (Reg dA) ℂ)
    (V : Matrix (Reg dB) (Reg dB) ℂ) : Matrix (Idx dA dB) (Idx dA dB) ℂ :=
  fun i k => (if i.1 = k.1 then 1 else 0) * U i.2.1 k.2.1 * V i.2.2 k.2.2

/-- The winning probability averaged over the four challenges. -/
noncomputable def gameValue {dA dB : ℕ} (ρ : Matrix (Idx dA dB) (Idx dA dB) ℂ)
    (U : Fin 2 × Fin 2 → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Fin 2 × Fin 2 → Matrix (Reg dB) (Reg dB) ℂ) : ℂ :=
  (1 / 4) * ∑ x : Fin 2 × Fin 2,
    (projP x * respOp (U x) (V x) * ρ * (respOp (U x) (V x))ᴴ).trace

theorem main : ∃ dA dB : ℕ, 0 < dA ∧ 0 < dB ∧
    ∃ ρ : Matrix (Idx dA dB) (Idx dA dB) ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧
    ∃ U : Fin 2 × Fin 2 → Matrix (Reg dA) (Reg dA) ℂ,
    ∃ V : Fin 2 × Fin 2 → Matrix (Reg dB) (Reg dB) ℂ,
      (∀ x, U x ∈ Matrix.unitaryGroup (Reg dA) ℂ) ∧
      (∀ x, V x ∈ Matrix.unitaryGroup (Reg dB) ℂ) ∧
      gameValue ρ U V = 9 / 16 := by
  sorry

end OMA.S_exact_two_copy_quantum_cloning_game
