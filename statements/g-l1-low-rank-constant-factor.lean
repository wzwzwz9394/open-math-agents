import Mathlib

/-!
# Constant-factor entrywise ℓ₁ rank-k approximation with variable k

Source: https://vaclavrozhon.github.io/TCS500/
Reference: Z. Song, D. P. Woodruff, and P. Zhong, "Low Rank Approximation with Entrywise
ℓ₁-Norm Error", STOC 2017 (and SODA 2019, DOI: 10.1137/1.9781611975482.47).
Credit: @sbkoth

Open problem: does there exist a fixed constant `C ≥ 1` and a deterministic polynomial-time
algorithm that, given a rational matrix `A ∈ ℚ^{m × n}` and a target rank `k` (as part of
the input, `1 ≤ k ≤ min m n`), outputs rational factors `U ∈ ℚ^{m × k}` and `V ∈ ℚ^{k × n}`
such that the entrywise `ℓ₁` error `‖A - U V‖₁` is at most `C` times the optimal real
rank-`k` entrywise `ℓ₁` error?

Conventions:
* Entrywise `ℓ₁` error is `∑ i, ∑ j, |A i j - (U * V) i j|` over `ℝ`.
* `optL1 A k` is the infimum over all real factorizations `U ∈ ℝ^{m × k}`, `V ∈ ℝ^{k × n}`
  (equivalently, all real matrices `B` of rank at most `k`).
* Inputs `(m, n, k, A)` and outputs `(U, V)` are encoded in exact self-delimiting binary via
  `encRat`, so polynomial time means polynomial in `m`, `n`, `k`, and the bit lengths of
  the entries of `A`.
* Deterministic polynomial-time computability (`PolyTime`) is modeled by Mathlib's
  `Turing.TM2ComputableInPolyTime` on `List Bool` with finite stack alphabets
  `∀ s, Finite (machine.tm.Γ s)`.
* `main` states the affirmative answer. (A proof of either `main` or its negation resolves
  the problem.)
-/

namespace OMA.S_g_l1_low_rank_constant_factor

/-- Entrywise `ℓ₁` norm of a real matrix. -/
def entryL1 {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, |M i j|

/-- Cast a rational matrix to a real matrix. -/
def toRealMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j => (A i j : ℝ)

/-- Optimal entrywise `ℓ₁` error of approximating `A` by a real matrix of rank at most `k`
(factored as `U * V` with `U ∈ ℝ^{m × k}`, `V ∈ ℝ^{k × n}`). -/
noncomputable def optL1 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (k : ℕ) : ℝ :=
  sInf {d : ℝ | ∃ (U : Matrix (Fin m) (Fin k) ℝ) (V : Matrix (Fin k) (Fin n) ℝ),
    entryL1 (toRealMat A - U * V) = d}

/-- Self-delimiting binary encoding of a natural number. -/
def encNat (n : ℕ) : List Bool :=
  (Nat.bits n).flatMap (fun b => [true, b]) ++ [false, false]

/-- Self-delimiting binary encoding of a rational number (sign, |num|, den). -/
def encRat (q : ℚ) : List Bool :=
  decide (q.num < 0) :: encNat q.num.natAbs ++ encNat q.den

/-- Exact binary encoding of a rational matrix in row-major order. -/
def encMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) : List Bool :=
  (List.finRange m).flatMap (fun i =>
    (List.finRange n).flatMap (fun j => encRat (A i j)))

/-- Exact binary encoding of an input instance `(m, n, k, A)`. -/
def encInput {m n : ℕ} (k : ℕ) (A : Matrix (Fin m) (Fin n) ℚ) : List Bool :=
  encNat m ++ encNat n ++ encNat k ++ encMatrix A

/-- Exact binary encoding of an output pair of rational factor matrices `(U, V)`. -/
def encOutput {m n k : ℕ} (U : Matrix (Fin m) (Fin k) ℚ) (V : Matrix (Fin k) (Fin n) ℚ) :
    List Bool :=
  encMatrix U ++ encMatrix V

/-- Deterministic polynomial-time computability on Boolean strings via a finite-alphabet TM2
machine. -/
def PolyTime (f : List Bool → List Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (id : List Bool → List Bool) f,
    ∀ s, Finite (machine.tm.Γ s)

/-- Is there a deterministic polynomial-time constant-factor approximation algorithm for
entrywise `ℓ₁` rank-`k` approximation with `k` given as part of the input? (A proof of
either this statement or its negation resolves the problem.) -/
theorem main :
    ∃ (C : ℚ) (f : List Bool → List Bool),
      1 ≤ C ∧
      PolyTime f ∧
      ∀ (m n k : ℕ) (A : Matrix (Fin m) (Fin n) ℚ),
        1 ≤ m → 1 ≤ n → 1 ≤ k → k ≤ min m n →
        ∃ (U : Matrix (Fin m) (Fin k) ℚ) (V : Matrix (Fin k) (Fin n) ℚ),
          f (encInput k A) = encOutput U V ∧
          entryL1 (toRealMat A - toRealMat (U * V)) ≤ (C : ℝ) * optL1 A k := by
  sorry

end OMA.S_g_l1_low_rank_constant_factor
