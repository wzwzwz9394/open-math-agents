import OMAReductions.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `mo-336798.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3`
unifying both branches as asymmetric rational symmetric orthogonal projections:

- `H1`: Spectral factorization of asymmetric rational `GQ(q, q^2)` orthogonal projections (`4 <= q`):
  every rational symmetric idempotent `P` of order `n = (q + 1) * (q ^ 3 + 1)` with diagonal
  `q / (q + 1)^2`, off-diagonal entries in `{1 / (q * (q + 1)^2), -1 / (q + 1)^2}`, and
  asymmetric negative-entry graph factors via its eigenvalue-1 orthonormal basis as `P = Q * Q^T`
  with `Q^T * Q = I_d` (`d = q * (q^2 - q + 1)`), eliminating real coordinates and `d`.
- `H2`: Eigenspace projection recognition for asymmetric involutory Hadamard braid matrices
  (`4 <= |m|`, `¬ (3 ∣ m)`): every rational symmetric idempotent `E` of order `n = 16 * m^2`
  with diagonal `(4 * m + 1) / (8 * m)`, off-diagonal entries in `{1 / (8 * m), -1 / (8 * m)}`,
  trivial permutation automorphism group, and Hadamard-product eigenspace condition
  `E *ᵥ (s x * s y) = (if s x y = 1 then s x * s y else 0)` (where
  `s x v = 8 * m * E x v - (if x = v then 4 * m else 0)`) induces an asymmetric involutory
  braid matrix `U = 2 • E - 1` satisfying `(U * diag(4 * m * U x))^3 = 1`.
- `H3`: Existence of either such an asymmetric rational `GQ(q, q^2)` projection `P` (`4 <= q`)
  or such an asymmetric rational Hadamard eigenspace projection `E` (`4 <= |m|`, `¬ (3 ∣ m)`).
-/

namespace OMA.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

/-- Spectral factorization of asymmetric rational `GQ(q, q^2)` orthogonal projections (`4 <= q`). -/
def H1 : Prop :=
  ∀ {n q : ℕ} (P : Matrix (Fin n) (Fin n) ℚ),
    4 ≤ q →
    n = (q + 1) * (q ^ 3 + 1) →
    P.transpose = P →
    P * P = P →
    (∀ x : Fin n, P x x = (q : ℚ) / ((q : ℚ) + 1) ^ 2) →
    (∀ x y : Fin n, x ≠ y →
      P x y = 1 / ((q : ℚ) * ((q : ℚ) + 1) ^ 2) ∨
      P x y = -(1 / ((q : ℚ) + 1) ^ 2)) →
    (∀ σ : Equiv.Perm (Fin n),
      (∀ x y : Fin n, (P (σ x) (σ y) < 0) ↔ (P x y < 0)) →
      ∀ x : Fin n, σ x = x) →
    ∃ (d : ℕ) (Q : Fin n → Fin d → ℝ),
      2 ≤ q ∧
      n = (q + 1) * (q ^ 3 + 1) ∧
      d = q * (q ^ 2 - q + 1) ∧
      (∀ i j : Fin d, ∑ x : Fin n, Q x i * Q x j = if i = j then 1 else 0) ∧
      (∀ x : Fin n, ∑ i : Fin d, Q x i ^ 2 = (q : ℝ) / ((q : ℝ) + 1) ^ 2) ∧
      (∀ x y : Fin n, x ≠ y →
        (∑ i : Fin d, Q x i * Q y i = 1 / ((q : ℝ) * ((q : ℝ) + 1) ^ 2)) ∨
        (∑ i : Fin d, Q x i * Q y i = -(1 / ((q : ℝ) + 1) ^ 2))) ∧
      (∀ σ : Equiv.Perm (Fin n),
        (∀ x y : Fin n,
          (∑ i : Fin d, Q (σ x) i * Q (σ y) i < 0) ↔
            (∑ i : Fin d, Q x i * Q y i < 0)) →
        ∀ x : Fin n, σ x = x)

/-- Eigenspace projection recognition for asymmetric involutory Hadamard braid matrices. -/
def H2 : Prop :=
  ∀ {n : ℕ} (m : ℤ) (E : Matrix (Fin n) (Fin n) ℚ),
    4 ≤ |m| →
    ¬ (3 ∣ m) →
    (n : ℤ) = 16 * m ^ 2 →
    E.transpose = E →
    E * E = E →
    (∀ x : Fin n, E x x = (4 * (m : ℚ) + 1) / (8 * (m : ℚ))) →
    (∀ x y : Fin n, x ≠ y →
      E x y = 1 / (8 * (m : ℚ)) ∨ E x y = -(1 / (8 * (m : ℚ)))) →
    (∀ x y z : Fin n,
      (∑ v : Fin n, E z v *
        ((8 * (m : ℚ) * E x v - if x = v then 4 * (m : ℚ) else 0) *
         (8 * (m : ℚ) * E y v - if y = v then 4 * (m : ℚ) else 0))) =
      if 8 * (m : ℚ) * E x y - (if x = y then 4 * (m : ℚ) else 0) = 1 then
        (8 * (m : ℚ) * E x z - if x = z then 4 * (m : ℚ) else 0) *
        (8 * (m : ℚ) * E y z - if y = z then 4 * (m : ℚ) else 0)
      else 0) →
    (∀ σ : Equiv.Perm (Fin n), (∀ x y : Fin n, E (σ x) (σ y) = E x y) → ∀ x : Fin n, σ x = x) →
    ∃ U : Matrix (Fin n) (Fin n) ℚ,
      m ≠ 0 ∧
      ¬ (3 ∣ m) ∧
      (n : ℤ) = 16 * m ^ 2 ∧
      U.transpose = U ∧
      U * U = 1 ∧
      (∀ x : Fin n, U x x = 1 / (4 * (m : ℚ))) ∧
      (∀ x y : Fin n, U x y = 1 / (4 * (m : ℚ)) ∨ U x y = -(1 / (4 * (m : ℚ)))) ∧
      (∀ x : Fin n,
        (U * Matrix.diagonal (fun v : Fin n => (4 * (m : ℚ)) * U x v)) ^ 3 = 1) ∧
      (∀ σ : Equiv.Perm (Fin n), (∀ x y : Fin n, U (σ x) (σ y) = U x y) → ∀ x : Fin n, σ x = x)

/-- Existence of an asymmetric rational `GQ(q, q^2)` or Hadamard eigenspace projection. -/
def H3 : Prop :=
  (∃ (n q : ℕ) (P : Matrix (Fin n) (Fin n) ℚ),
    4 ≤ q ∧
    n = (q + 1) * (q ^ 3 + 1) ∧
    P.transpose = P ∧
    P * P = P ∧
    (∀ x : Fin n, P x x = (q : ℚ) / ((q : ℚ) + 1) ^ 2) ∧
    (∀ x y : Fin n, x ≠ y →
      P x y = 1 / ((q : ℚ) * ((q : ℚ) + 1) ^ 2) ∨
      P x y = -(1 / ((q : ℚ) + 1) ^ 2)) ∧
    (∀ σ : Equiv.Perm (Fin n),
      (∀ x y : Fin n, (P (σ x) (σ y) < 0) ↔ (P x y < 0)) →
      ∀ x : Fin n, σ x = x)) ∨
  (∃ (n : ℕ) (m : ℤ) (E : Matrix (Fin n) (Fin n) ℚ),
    4 ≤ |m| ∧
    ¬ (3 ∣ m) ∧
    (n : ℤ) = 16 * m ^ 2 ∧
    E.transpose = E ∧
    E * E = E ∧
    (∀ x : Fin n, E x x = (4 * (m : ℚ) + 1) / (8 * (m : ℚ))) ∧
    (∀ x y : Fin n, x ≠ y →
      E x y = 1 / (8 * (m : ℚ)) ∨ E x y = -(1 / (8 * (m : ℚ)))) ∧
    (∀ x y z : Fin n,
      (∑ v : Fin n, E z v *
        ((8 * (m : ℚ) * E x v - if x = v then 4 * (m : ℚ) else 0) *
         (8 * (m : ℚ) * E y v - if y = v then 4 * (m : ℚ) else 0))) =
      if 8 * (m : ℚ) * E x y - (if x = y then 4 * (m : ℚ) else 0) = 1 then
        (8 * (m : ℚ) * E x z - if x = z then 4 * (m : ℚ) else 0) *
        (8 * (m : ℚ) * E y z - if y = z then 4 * (m : ℚ) else 0)
      else 0) ∧
    (∀ σ : Equiv.Perm (Fin n), (∀ x y : Fin n, E (σ x) (σ y) = E x y) → ∀ x : Fin n, σ x = x))

theorem main :
    H1 → H2 → H3 →
      OMA.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
  rintro h1 h2 (⟨n, q, P, hq, hn, hsym, hidem, hdiag, hoff, hasym⟩ |
    ⟨n, m, E, hm, h3m, hn, hsym, hidem, hdiag, hoff, heig, hasym⟩)
  · rcases h1 P hq hn hsym hidem hdiag hoff hasym with ⟨d, Q, hQ⟩
    exact Or.inl ⟨n, d, q, Q, hQ⟩
  · rcases h2 m E hm h3m hn hsym hidem hdiag hoff heig hasym with ⟨U, hU⟩
    exact Or.inr ⟨n, m, U, hU⟩

end OMA.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
