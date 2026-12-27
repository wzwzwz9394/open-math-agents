import OMAReductions.R_minimum_symmetric_qubit_code_three_errors_R1_H2_R1_H3_R1

-- Reduction minimum-symmetric-qubit-code-three-errors.R1.H2.R1.H3.R1.H2.R1
-- of step minimum-symmetric-qubit-code-three-errors.R1.H2.R1.H3.R1.H2 (n = 34 twin)
-- Adapted from Chucheng Xiang's MIT-licensed `pi-qec-t3-exact` v1.0.0 (doi:10.5281/zenodo.25003938)

/-!
`n = 34` twin of `minimum-symmetric-qubit-code-three-errors.R1.H2.R1.H2.R1.H2.R1`.
Splits `H2 := ¬ DickeFeasible34` (35-dimensional Dicke infeasibility for `n = 34, t = 3`) into:

- `H1`: Dicke-weight normalization bridge (`U : Fin 2 → ℕ → ℂ` → orthonormal `v : Fin 2 → Fin 35 → ℂ`).
- `H2`: Pure 3-copy `SU(2)` + PPT dual soundness (certificate-independent weak duality).
- `H3`: Existence of the exact 3-copy `SU(2)` + PPT dual certificate for `n = 34, t = 3`
  (instantiated from `PIQEC.Lower.N34` and `N34Blocks/*`).
-/

namespace OMA.R_minimum_symmetric_qubit_code_three_errors_R1_H2_R1_H3_R1_H2_R1

open OMA.S_minimum_symmetric_qubit_code_three_errors

/-- `H1`: Dicke-weight normalization from binomial-weighted `U : Fin 2 → ℕ → ℂ` to an
orthonormal pair `v : Fin 2 → Fin 35 → ℂ` satisfying weight-6 Knill–Laflamme conditions. -/
def H1 : Prop :=
  (∃ U : Fin 2 → ℕ → ℂ,
    (∀ a b : Fin 2,
      (∑ k ∈ Finset.range 35, ((34 : ℕ).choose k : ℂ) * (star (U a k) * U b k)) =
        if a = b then 1 else 0) ∧
    (∀ P : Fin 34 → Pauli, pauliWeight P ≤ 6 →
      ∃ lam : ℂ, ∀ a b : Fin 2,
        innerProd
          (fun x => U a (Finset.univ.filter (fun i : Fin 34 => x i = true)).card)
          (applyPauli P (fun x => U b (Finset.univ.filter (fun i : Fin 34 => x i = true)).card)) =
            if a = b then lam else 0)) →
  ∃ v : Fin 2 → Fin 35 → ℂ,
    (∀ a b : Fin 2, (∑ k : Fin 35, star (v a k) * v b k) = if a = b then 1 else 0) ∧
    (∀ P : Fin 34 → Pauli, pauliWeight P ≤ 6 →
      ∃ lam : ℂ, ∀ a b : Fin 2,
        innerProd
          (fun x =>
            let k := (Finset.univ.filter (fun i : Fin 34 => x i = true)).card
            v a ⟨k, Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin 34))⟩ / (Real.sqrt ((34 : ℕ).choose k : ℝ) : ℂ))
          (applyPauli P (fun x =>
            let k := (Finset.univ.filter (fun i : Fin 34 => x i = true)).card
            v b ⟨k, Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin 34))⟩ / (Real.sqrt ((34 : ℕ).choose k : ℝ) : ℂ))) =
            if a = b then lam else 0)

/-- `H2`: Pure 3-copy `SU(2)` + PPT dual soundness (certificate-independent weak duality). -/
def H2 : Prop :=
  let φ : (Fin 2 → Fin 35 → ℂ) → Fin 2 → (Fin 34 → Bool) → ℂ := fun v a x =>
    let k := (Finset.univ.filter (fun i : Fin 34 => x i = true)).card
    v a ⟨k, Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin 34))⟩ / (Real.sqrt ((34 : ℕ).choose k : ℝ) : ℂ)
  (∃ (y0 : ℚ) (S Q : (Fin 35 × Fin 35 × Fin 35) → (Fin 35 × Fin 35 × Fin 35) → ℂ),
    y0 < 0 ∧
    (∀ x : (Fin 35 × Fin 35 × Fin 35) → ℂ, 0 ≤ (∑ i, ∑ j, star (x i) * S i j * x j).re) ∧
    (∀ x : (Fin 35 × Fin 35 × Fin 35) → ℂ, 0 ≤ (∑ i, ∑ j, star (x i) * Q i j * x j).re) ∧
    (∀ v : Fin 2 → Fin 35 → ℂ,
      (∀ a b : Fin 2, (∑ k : Fin 35, star (v a k) * v b k) = if a = b then 1 else 0) →
      (∀ P : Fin 34 → Pauli, pauliWeight P ≤ 6 → ∃ lam : ℂ, ∀ a b : Fin 2,
        innerProd (φ v a) (applyPauli P (φ v b)) = if a = b then lam else 0) →
      let P := fun i j : Fin 35 => v 0 i * star (v 0 j) + v 1 i * star (v 1 j)
      (∑ i : Fin 35 × Fin 35 × Fin 35, ∑ j : Fin 35 × Fin 35 × Fin 35,
        (S i j * (P j.1 i.1 * P j.2.1 i.2.1 * P j.2.2 i.2.2) + Q i j * (P j.1 i.1 * P j.2.1 i.2.1 * P i.2.2 j.2.2)).re) ≤
        (y0 : ℝ) * (∑ i : Fin 35 × Fin 35 × Fin 35, (P i.1 i.1 * P i.2.1 i.2.1 * P i.2.2 i.2.2).re))) →
  ¬ ∃ v : Fin 2 → Fin 35 → ℂ,
      (∀ a b : Fin 2, (∑ k : Fin 35, star (v a k) * v b k) = if a = b then 1 else 0) ∧
      (∀ P : Fin 34 → Pauli, pauliWeight P ≤ 6 → ∃ lam : ℂ, ∀ a b : Fin 2,
        innerProd (φ v a) (applyPauli P (φ v b)) = if a = b then lam else 0)

/-- `H3`: Existence of the exact 3-copy `SU(2)` + PPT dual certificate for `n = 34, t = 3`
(instantiated from `PIQEC.Lower.N34`). -/
def H3 : Prop :=
  ∃ (y0 : ℚ) (S Q : (Fin 35 × Fin 35 × Fin 35) → (Fin 35 × Fin 35 × Fin 35) → ℂ),
    y0 < 0 ∧
    (∀ x : (Fin 35 × Fin 35 × Fin 35) → ℂ, 0 ≤ (∑ i, ∑ j, star (x i) * S i j * x j).re) ∧
    (∀ x : (Fin 35 × Fin 35 × Fin 35) → ℂ, 0 ≤ (∑ i, ∑ j, star (x i) * Q i j * x j).re) ∧
    (∀ v : Fin 2 → Fin 35 → ℂ,
      (∀ a b : Fin 2, (∑ k : Fin 35, star (v a k) * v b k) = if a = b then 1 else 0) →
      (∀ P : Fin 34 → Pauli, pauliWeight P ≤ 6 → ∃ lam : ℂ, ∀ a b : Fin 2,
        innerProd
          (fun x => let k := (Finset.univ.filter (fun i : Fin 34 => x i = true)).card; v a ⟨k, Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin 34))⟩ / (Real.sqrt ((34 : ℕ).choose k : ℝ) : ℂ))
          (applyPauli P (fun x => let k := (Finset.univ.filter (fun i : Fin 34 => x i = true)).card; v b ⟨k, Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin 34))⟩ / (Real.sqrt ((34 : ℕ).choose k : ℝ) : ℂ))) =
          if a = b then lam else 0) →
      let P := fun i j : Fin 35 => v 0 i * star (v 0 j) + v 1 i * star (v 1 j)
      (∑ i : Fin 35 × Fin 35 × Fin 35, ∑ j : Fin 35 × Fin 35 × Fin 35,
        (S i j * (P j.1 i.1 * P j.2.1 i.2.1 * P j.2.2 i.2.2) + Q i j * (P j.1 i.1 * P j.2.1 i.2.1 * P i.2.2 j.2.2)).re) ≤
        (y0 : ℝ) * (∑ i : Fin 35 × Fin 35 × Fin 35, (P i.1 i.1 * P i.2.1 i.2.1 * P i.2.2 i.2.2).re))

theorem main : H1 → H2 → H3 → OMA.R_minimum_symmetric_qubit_code_three_errors_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 hU
  exact h2 h3 (h1 hU)

end OMA.R_minimum_symmetric_qubit_code_three_errors_R1_H2_R1_H3_R1_H2_R1
