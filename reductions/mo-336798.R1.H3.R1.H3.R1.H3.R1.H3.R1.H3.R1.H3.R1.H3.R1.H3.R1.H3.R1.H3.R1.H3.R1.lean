import OMAReductions.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `mo-336798.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3`
eliminating all rational matrices in favor of pure integer zero-one incidence equations:

- `H1`: Cubic point-line incidence recognition for asymmetric `GQ(q, q^2)` orthogonal projections
  (`4 <= q`): any zero-one point-line incidence matrix `N : Matrix (Fin n) (Fin m) Z` with
  `n = (q + 1) * (q ^ 3 + 1)`, `m = (q ^ 2 + 1) * (q ^ 3 + 1)`, row sum `q ^ 2 + 1`, column sum
  `q + 1`, off-diagonal `N * N.transpose` entries in `{0, 1}`, cubic incidence equation
  `N * N.transpose * N = (q ^ 2 + q) • N + J`, and asymmetric point-collinearity Gram matrix `N * N.transpose`
  induces an asymmetric rational `GQ(q, q^2)` orthogonal projection
  `P = 1 - (1 / (q * (q + 1))) • (N * N.transpose) + (1 / (q * (q + 1)^2)) • J`.
- `H2`: Symmetric Menon design recognition for asymmetric Hadamard eigenspace projections
  (`4 <= |m|`, `¬ (3 ∣ m)`): any symmetric zero-diagonal zero-one matrix
  `A : Matrix (Fin n) (Fin n) Z` of order `n = 16 * m ^ 2` satisfying the symmetric Menon design
  equation `A * A = (4 * m ^ 2) • 1 + (4 * m ^ 2 - 2 * m) • J`, the triple-intersection parity
  equation `2 * sum_v A x v * A y v * A z v = 4 * m ^ 2 - 3 * m - m * (1 - 2 * A x y) * (1 - 2 * A y z) * (1 - 2 * A z x)`
  for pairwise distinct `x, y, z`, and trivial permutation automorphism group induces an asymmetric
  rational Hadamard eigenspace projection `E = (1 / 2) • 1 + (1 / (8 * m)) • (J - 2 • A)`.
- `H3`: Existence of either such an asymmetric `GQ(q, q^2)` point-line incidence matrix `N`
  (`4 <= q`) or such an asymmetric triply-regular Menon design matrix `A` (`4 <= |m|`, `¬ (3 ∣ m)`).
-/

namespace OMA.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

/-- Cubic point-line incidence recognition for asymmetric `GQ(q, q^2)` orthogonal projections. -/
def H1 : Prop :=
  ∀ {n m q : ℕ} (N : Matrix (Fin n) (Fin m) ℤ),
    4 ≤ q →
    n = (q + 1) * (q ^ 3 + 1) →
    m = (q ^ 2 + 1) * (q ^ 3 + 1) →
    (∀ p : Fin n, ∀ l : Fin m, N p l = 0 ∨ N p l = 1) →
    (∀ p : Fin n, ∑ l : Fin m, N p l = (q : ℤ) ^ 2 + 1) →
    (∀ l : Fin m, ∑ p : Fin n, N p l = (q : ℤ) + 1) →
    (∀ x y : Fin n, x ≠ y → (N * N.transpose) x y = 0 ∨ (N * N.transpose) x y = 1) →
    N * N.transpose * N = ((q : ℤ) ^ 2 + (q : ℤ)) • N + Matrix.of (fun _ _ => (1 : ℤ)) →
    (∀ σ : Equiv.Perm (Fin n),
      (∀ x y : Fin n, (N * N.transpose) (σ x) (σ y) = (N * N.transpose) x y) →
      ∀ x : Fin n, σ x = x) →
    ∃ P : Matrix (Fin n) (Fin n) ℚ,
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
        ∀ x : Fin n, σ x = x)

/-- Symmetric Menon design recognition for asymmetric Hadamard eigenspace projections. -/
def H2 : Prop :=
  ∀ {n : ℕ} (m : ℤ) (A : Matrix (Fin n) (Fin n) ℤ),
    4 ≤ |m| →
    ¬ (3 ∣ m) →
    (n : ℤ) = 16 * m ^ 2 →
    (∀ x y : Fin n, A x y = 0 ∨ A x y = 1) →
    (∀ x : Fin n, A x x = 0) →
    A.transpose = A →
    A * A = (4 * m ^ 2) • (1 : Matrix (Fin n) (Fin n) ℤ) +
      (4 * m ^ 2 - 2 * m) • Matrix.of (fun _ _ => (1 : ℤ)) →
    (∀ x y z : Fin n, x ≠ y → y ≠ z → x ≠ z →
      2 * (∑ v : Fin n, A x v * A y v * A z v) =
        4 * m ^ 2 - 3 * m - m * (1 - 2 * A x y) * (1 - 2 * A y z) * (1 - 2 * A z x)) →
    (∀ σ : Equiv.Perm (Fin n), (∀ x y : Fin n, A (σ x) (σ y) = A x y) → ∀ x : Fin n, σ x = x) →
    ∃ E : Matrix (Fin n) (Fin n) ℚ,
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
      (∀ σ : Equiv.Perm (Fin n), (∀ x y : Fin n, E (σ x) (σ y) = E x y) → ∀ x : Fin n, σ x = x)

/-- Existence of an asymmetric `GQ(q, q^2)` incidence matrix or triply-regular Menon design matrix. -/
def H3 : Prop :=
  (∃ (n m q : ℕ) (N : Matrix (Fin n) (Fin m) ℤ),
    4 ≤ q ∧
    n = (q + 1) * (q ^ 3 + 1) ∧
    m = (q ^ 2 + 1) * (q ^ 3 + 1) ∧
    (∀ p : Fin n, ∀ l : Fin m, N p l = 0 ∨ N p l = 1) ∧
    (∀ p : Fin n, ∑ l : Fin m, N p l = (q : ℤ) ^ 2 + 1) ∧
    (∀ l : Fin m, ∑ p : Fin n, N p l = (q : ℤ) + 1) ∧
    (∀ x y : Fin n, x ≠ y → (N * N.transpose) x y = 0 ∨ (N * N.transpose) x y = 1) ∧
    N * N.transpose * N = ((q : ℤ) ^ 2 + (q : ℤ)) • N + Matrix.of (fun _ _ => (1 : ℤ)) ∧
    (∀ σ : Equiv.Perm (Fin n),
      (∀ x y : Fin n, (N * N.transpose) (σ x) (σ y) = (N * N.transpose) x y) →
      ∀ x : Fin n, σ x = x)) ∨
  (∃ (n : ℕ) (m : ℤ) (A : Matrix (Fin n) (Fin n) ℤ),
    4 ≤ |m| ∧
    ¬ (3 ∣ m) ∧
    (n : ℤ) = 16 * m ^ 2 ∧
    (∀ x y : Fin n, A x y = 0 ∨ A x y = 1) ∧
    (∀ x : Fin n, A x x = 0) ∧
    A.transpose = A ∧
    A * A = (4 * m ^ 2) • (1 : Matrix (Fin n) (Fin n) ℤ) +
      (4 * m ^ 2 - 2 * m) • Matrix.of (fun _ _ => (1 : ℤ)) ∧
    (∀ x y z : Fin n, x ≠ y → y ≠ z → x ≠ z →
      2 * (∑ v : Fin n, A x v * A y v * A z v) =
        4 * m ^ 2 - 3 * m - m * (1 - 2 * A x y) * (1 - 2 * A y z) * (1 - 2 * A z x)) ∧
    (∀ σ : Equiv.Perm (Fin n), (∀ x y : Fin n, A (σ x) (σ y) = A x y) → ∀ x : Fin n, σ x = x))

theorem main :
    H1 → H2 → H3 →
      OMA.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
  rintro h1 h2 (⟨n, m, q, N, hq, hn, hm, h01, hrow, hcol, hoff, hcub, hasym⟩ |
    ⟨n, m, A, hm, h3m, hn, h01, hdiag, hsym, hsq, htri, hasym⟩)
  · rcases h1 N hq hn hm h01 hrow hcol hoff hcub hasym with ⟨P, hP⟩
    exact Or.inl ⟨n, q, P, hP⟩
  · rcases h2 m A hm h3m hn h01 hdiag hsym hsq htri hasym with ⟨E, hE⟩
    exact Or.inr ⟨n, m, E, hE⟩

end OMA.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
