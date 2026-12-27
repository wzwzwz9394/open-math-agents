import OMAReductions.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1
import Mathlib

-- Reduction Erdos1062.erdos_1062.parts.ii.R1.H2.R1.H2.R1.H3.R1 of Erdős Problem 1062 (Part ii)
-- Credit: @wojcik-kacper
-- Proof architecture: Liam Kruer and Jensen Kohlmeyer, hexagon:2611.00774v1 (CC BY 4.0)
-- Lean 4 formalization source: miraleung/formal-conjectures-proofs/erdos-1062 (Apache-2.0)

/-
# Analytic and Diophantine Split for Erdős Problem 1062 (Part ii)

Splits `OMA.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1.H3`
(`∃ c : ℝ, Tendsto (fun n => (U n : ℝ) / n) atTop (𝓝 c) ∧ Irrational c`)
around the explicit Kruer–Kohlmeyer constant

`c = (32 + ∑' k : ℕ, φ([4^k]_3) * 4^(-k) + ∑' k : ℕ, ψ([3^k]_4) * 3^(-k)) / 180`

(numerically `c ≈ 0.6729656511994893...`) and the three-place rational Subspace Theorem
for `v ∈ {∞, 2, 3}`:

1. `H1`: **Limiting density (Theorem 1.2)** — `U(n) / n → c` as `n → ∞`.
2. `H2`: **Three-place rational Subspace Theorem (Theorem 7.1)** — for `d ≥ 2`,
   `A ∈ GL_d(ℚ)`, and exponents `cInf, c2, c3 : Fin d → ℝ` with `c2 i, c3 i ≤ 0` and
   `∑ i, cInf i + ∑ i, c2 i + ∑ i, c3 i < 0`, all integer solutions to the three-place
   exponential system lie in a finite union of proper `ℚ`-linear subspaces of `ℚ^d`.
3. `H3`: **Conditional irrationality (Section 6 + Theorem 7.3 + Proposition 7.4)** —
   assuming the three-place rational Subspace Theorem, `c` is irrational.
-/

namespace OMA.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H3_R1

open Filter
open scoped Topology BigOperators Classical

/-- Limiting density formula (Theorem 1.2): `U(n) / n → c`, where
`180 * c = 32 + Σ₄ + Σ₃`. -/
def H1 : Prop :=
  let U (n : ℕ) : ℕ :=
    ((Finset.Icc 1 n).filter (fun m => Nat.Coprime m 6)).sum fun m =>
      let q := n / m
      let j := Nat.log 4 q
      let b := Nat.log 3 q
      let bB := Nat.log 3 (q / 10)
      1 + j + b + (if 2 * 4 ^ j ≤ q ∧ 2 * 3 ^ b ≤ q then 1 else 0) -
        (if 10 ≤ q ∧ 10 * 3 ^ bB ≤ q ∧ q < 12 * 3 ^ bB ∧ 4 * q < 5 * 4 ^ j then 1 else 0)
  let φ (t : ℝ) : ℝ :=
    30 * (if t < 3 / 2 then 1 else 0) - 60 * (if 2 ≤ t then 1 else 0) -
      60 * (if 10 / 9 ≤ t ∧ t < 4 / 3 then 1 else 0) +
      48 * (if t < 16 / 15 ∨ 8 / 3 ≤ t then 1 else 0)
  let ψ (s : ℝ) : ℝ :=
    30 * (if s < 2 then 1 else 0) - 60 * (if 2 ≤ s then 1 else 0) -
      6 * (if 8 / 5 ≤ s ∧ s < 2 then 1 else 0) +
      5 * (if 4 / 3 ≤ s ∧ s < 5 / 3 then 1 else 0)
  let c : ℝ :=
    (32 + ∑' k : ℕ, φ ((4 : ℝ) ^ k / (3 : ℝ) ^ ⌊Real.logb 3 ((4 : ℝ) ^ k)⌋) * (4 : ℝ) ^ (-(k : ℤ)) +
      ∑' k : ℕ, ψ ((3 : ℝ) ^ k / (4 : ℝ) ^ ⌊Real.logb 4 ((3 : ℝ) ^ k)⌋) * (3 : ℝ) ^ (-(k : ℤ))) / 180
  Tendsto (fun n : ℕ => (U n : ℝ) / (n : ℝ)) atTop (𝓝 c)

/-- Three-place rational Subspace Theorem for `v ∈ {∞, 2, 3}` (Theorem 7.1). -/
def H2 : Prop :=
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

/-- Conditional irrationality of `c` assuming the three-place rational Subspace Theorem
(Section 6 rotation return identities + Theorem 7.3 + Proposition 7.4). -/
def H3 : Prop :=
  (∀ (d : ℕ) (_ : 2 ≤ d) (A : Matrix (Fin d) (Fin d) ℚ) (_ : IsUnit A.det)
    (cInf c2 c3 : Fin d → ℝ) (_ : ∀ i, c2 i ≤ 0) (_ : ∀ i, c3 i ≤ 0)
    (_ : (∑ i, cInf i) + (∑ i, c2 i) + (∑ i, c3 i) < 0),
    ∃ S : Finset (Submodule ℚ (Fin d → ℚ)),
      (∀ W ∈ S, W ≠ ⊤) ∧
      ∀ (q : ℝ), 0 ≤ q → ∀ (x : Fin d → ℤ),
        (∀ i, |(∑ j, (A i j : ℝ) * (x j : ℝ))| ≤ Real.exp (cInf i * q)) →
        (∀ i, (padicNorm 2 (x i : ℚ) : ℝ) ≤ Real.exp (c2 i * q)) →
        (∀ i, (padicNorm 3 (x i : ℚ) : ℝ) ≤ Real.exp (c3 i * q)) →
        ∃ W ∈ S, (fun i => (x i : ℚ)) ∈ W) →
  let φ (t : ℝ) : ℝ :=
    30 * (if t < 3 / 2 then 1 else 0) - 60 * (if 2 ≤ t then 1 else 0) -
      60 * (if 10 / 9 ≤ t ∧ t < 4 / 3 then 1 else 0) +
      48 * (if t < 16 / 15 ∨ 8 / 3 ≤ t then 1 else 0)
  let ψ (s : ℝ) : ℝ :=
    30 * (if s < 2 then 1 else 0) - 60 * (if 2 ≤ s then 1 else 0) -
      6 * (if 8 / 5 ≤ s ∧ s < 2 then 1 else 0) +
      5 * (if 4 / 3 ≤ s ∧ s < 5 / 3 then 1 else 0)
  let c : ℝ :=
    (32 + ∑' k : ℕ, φ ((4 : ℝ) ^ k / (3 : ℝ) ^ ⌊Real.logb 3 ((4 : ℝ) ^ k)⌋) * (4 : ℝ) ^ (-(k : ℤ)) +
      ∑' k : ℕ, ψ ((3 : ℝ) ^ k / (4 : ℝ) ^ ⌊Real.logb 4 ((3 : ℝ) ^ k)⌋) * (3 : ℝ) ^ (-(k : ℤ))) / 180
  Irrational c

theorem main : H1 → H2 → H3 → OMA.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3
  exact ⟨_, h1, h3 h2⟩

end OMA.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H3_R1
