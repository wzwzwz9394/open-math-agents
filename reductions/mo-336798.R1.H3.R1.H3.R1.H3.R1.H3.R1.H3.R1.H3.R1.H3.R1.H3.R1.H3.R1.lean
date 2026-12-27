import OMAReductions.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `mo-336798.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3` to
orthonormal-column Parseval frames and involutory rational braid matrices:

- `H1`: Orthonormal-column Parseval frame recognition for asymmetric `GQ(q, q^2)` unit-sphere
  two-distance codes: any `n = (q + 1) * (q ^ 3 + 1)` vectors (`q >= 2`) in `R^d`
  (`d = q * (q ^ 2 - q + 1)`) forming an isometric embedding `Q^T Q = I_d` with constant
  squared row norm `q / (q + 1)^2`, off-diagonal inner products in
  `{1 / (q * (q + 1)^2), -1 / (q + 1)^2}`, and asymmetric negative-inner-product graph
  rescale via `v = ((q + 1) / sqrt q) * Q` to an asymmetric unit-sphere Parseval two-distance code.
- `H2`: Involutory braid-relation recognition for asymmetric `ZMod 2` triple-weight matrices:
  any symmetric involutory rational matrix `U` of order `n = 16 * m^2` (`m != 0`, `¬ (3 ∣ m)`)
  with diagonal `1 / (4 * m)`, entries in `{1 / (4 * m), -1 / (4 * m)}`, trivial permutation
  automorphism group, and order-3 braid relation `(U * diag(4 * m * U x))^3 = 1` for every `x`
  defines an asymmetric `ZMod 2` triple-weight matrix `C` (the arithmetic filter `¬ (3 ∣ m)` is
  necessary from integrality of first-subconstituent eigenvalue multiplicities).
- `H3`: Existence of either such an asymmetric orthonormal-column Parseval frame `Q` or
  such an asymmetric involutory braid matrix `U`.
-/

namespace OMA.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

/-- Orthonormal-column Parseval frame recognition for asymmetric `GQ(q, q^2)` two-distance codes. -/
def H1 : Prop :=
  ∀ {n d q : ℕ} (Q : Fin n → Fin d → ℝ),
    2 ≤ q →
    n = (q + 1) * (q ^ 3 + 1) →
    d = q * (q ^ 2 - q + 1) →
    (∀ i j : Fin d, ∑ x : Fin n, Q x i * Q x j = if i = j then 1 else 0) →
    (∀ x : Fin n, ∑ i : Fin d, Q x i ^ 2 = (q : ℝ) / ((q : ℝ) + 1) ^ 2) →
    (∀ x y : Fin n, x ≠ y →
      (∑ i : Fin d, Q x i * Q y i = 1 / ((q : ℝ) * ((q : ℝ) + 1) ^ 2)) ∨
      (∑ i : Fin d, Q x i * Q y i = -(1 / ((q : ℝ) + 1) ^ 2))) →
    (∀ σ : Equiv.Perm (Fin n),
      (∀ x y : Fin n,
        (∑ i : Fin d, Q (σ x) i * Q (σ y) i < 0) ↔
          (∑ i : Fin d, Q x i * Q y i < 0)) →
      ∀ x : Fin n, σ x = x) →
    ∃ v : Fin n → Fin d → ℝ,
      2 ≤ q ∧
      n = (q + 1) * (q ^ 3 + 1) ∧
      d = q * (q ^ 2 - q + 1) ∧
      (∀ x : Fin n, ∑ i : Fin d, v x i ^ 2 = 1) ∧
      (∀ x y : Fin n, x ≠ y →
        (∑ i : Fin d, (v x i - v y i) ^ 2 = 2 - 2 / (q : ℝ) ^ 2) ∨
        (∑ i : Fin d, (v x i - v y i) ^ 2 = 2 + 2 / (q : ℝ))) ∧
      (∀ w : Fin d → ℝ,
        ∑ x : Fin n, (∑ i : Fin d, v x i * w i) ^ 2 =
          (((q : ℝ) + 1) ^ 2 / (q : ℝ)) * ∑ i : Fin d, w i ^ 2) ∧
      (∀ σ : Equiv.Perm (Fin n),
        (∀ x y : Fin n,
          (∑ i : Fin d, (v (σ x) i - v (σ y) i) ^ 2 = 2 + 2 / (q : ℝ)) ↔
            (∑ i : Fin d, (v x i - v y i) ^ 2 = 2 + 2 / (q : ℝ))) →
        ∀ x : Fin n, σ x = x)

/-- Involutory braid-relation recognition for asymmetric `ZMod 2` triple-weight matrices. -/
def H2 : Prop :=
  ∀ {n : ℕ} (m : ℤ) (U : Matrix (Fin n) (Fin n) ℚ),
    m ≠ 0 →
    ¬ (3 ∣ m) →
    (n : ℤ) = 16 * m ^ 2 →
    U.transpose = U →
    U * U = 1 →
    (∀ x : Fin n, U x x = 1 / (4 * (m : ℚ))) →
    (∀ x y : Fin n, U x y = 1 / (4 * (m : ℚ)) ∨ U x y = -(1 / (4 * (m : ℚ)))) →
    (∀ x : Fin n,
      (U * Matrix.diagonal (fun v : Fin n => (4 * (m : ℚ)) * U x v)) ^ 3 = 1) →
    (∀ σ : Equiv.Perm (Fin n), (∀ x y : Fin n, U (σ x) (σ y) = U x y) → ∀ x : Fin n, σ x = x) →
    ∃ C : Fin n → Fin n → ZMod 2,
      m ≠ 0 ∧
      (n : ℤ) = 16 * m ^ 2 ∧
      (∀ x : Fin n, C x x = 0) ∧
      (∀ x y : Fin n, C x y = C y x) ∧
      (∀ x y z : Fin n,
        ((Finset.univ.filter fun v : Fin n => C x v + C y v + C z v = 1).card : ℤ) =
          if C x y + C y z + C z x = 1 then 8 * m ^ 2 + 2 * m
          else 8 * m ^ 2 - 2 * m) ∧
      (∀ σ : Equiv.Perm (Fin n), (∀ x y : Fin n, C (σ x) (σ y) = C x y) → ∀ x : Fin n, σ x = x)

/-- Existence of an asymmetric orthonormal-column Parseval frame or involutory braid matrix. -/
def H3 : Prop :=
  (∃ (n d q : ℕ) (Q : Fin n → Fin d → ℝ),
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
      ∀ x : Fin n, σ x = x)) ∨
  (∃ (n : ℕ) (m : ℤ) (U : Matrix (Fin n) (Fin n) ℚ),
    m ≠ 0 ∧
    ¬ (3 ∣ m) ∧
    (n : ℤ) = 16 * m ^ 2 ∧
    U.transpose = U ∧
    U * U = 1 ∧
    (∀ x : Fin n, U x x = 1 / (4 * (m : ℚ))) ∧
    (∀ x y : Fin n, U x y = 1 / (4 * (m : ℚ)) ∨ U x y = -(1 / (4 * (m : ℚ)))) ∧
    (∀ x : Fin n,
      (U * Matrix.diagonal (fun v : Fin n => (4 * (m : ℚ)) * U x v)) ^ 3 = 1) ∧
    (∀ σ : Equiv.Perm (Fin n), (∀ x y : Fin n, U (σ x) (σ y) = U x y) → ∀ x : Fin n, σ x = x))

theorem main :
    H1 → H2 → H3 →
      OMA.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
  rintro h1 h2 (⟨n, d, q, Q, hq, hn, hd, horth, hnorm, hip, hasym⟩ |
    ⟨n, m, U, hm, h3m, hn, hsym, hinv, hdiag, hpm, hbraid, hasym⟩)
  · rcases h1 Q hq hn hd horth hnorm hip hasym with ⟨v, hv⟩
    exact Or.inl ⟨n, d, q, v, hv⟩
  · rcases h2 m U hm h3m hn hsym hinv hdiag hpm hbraid hasym with ⟨C, hC⟩
    exact Or.inr ⟨n, m, C, hC⟩

end OMA.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
