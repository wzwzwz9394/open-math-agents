import Mathlib

/-!
# Maximum Clique on disk graphs in polynomial time

Source: problem `maximum-clique-disk-graphs-complexity` of Left to Solve.

Is Maximum Clique on disk graphs solvable in polynomial time (the alternative being NP-hardness)?
The input is a family of closed disks in the plane with rational centres and radii together with an
integer `k`, and the question is whether the intersection graph of the disks has a clique of size at
least `k`.

Encoding. A disk is a rational centre and a non-negative rational radius. Two closed disks meet
exactly when the distance of their centres is at most the sum of their radii, which squared is the
rational condition `(c₁.1 - c₂.1) ^ 2 + (c₁.2 - c₂.2) ^ 2 ≤ (r₁ + r₂) ^ 2`, so no real numbers are
needed. A clique of the intersection graph is a set of indices whose disks pairwise meet.

The instance is a bit string: `code j` writes `j` in binary prefixed by its length in unary, an
integer is a sign bit and that code, a rational is its numerator and denominator, and the instance
lists the number of disks, their centres and radii, and `k`. The algorithm is a deterministic
multi-stack Turing machine with a polynomial bound on its number of steps
(`Turing.TM2ComputableInPolyTime`, polynomially equivalent to multitape Turing machines). `main`
asserts that such an algorithm exists; a proof of its negation says Maximum Clique on disk graphs is
not in `P` (which NP-hardness would give under `P ≠ NP`).
-/

namespace OMA.S_maximum_clique_disk_graphs_complexity

/-- `j` in binary, prefixed by its length in unary; a prefix-free code of length `O(log j)`. -/
def code (j : ℕ) : List Bool := List.replicate (Nat.bits j).length true ++ false :: Nat.bits j

/-- An integer: a sign bit and the code of its absolute value. -/
def intCode (z : ℤ) : List Bool := decide (z < 0) :: code z.natAbs

/-- A rational: its numerator and its denominator. -/
def ratCode (q : ℚ) : List Bool := intCode q.num ++ code q.den

/-- Two closed disks meet. -/
def Meets (c₁ : ℚ × ℚ) (r₁ : ℚ) (c₂ : ℚ × ℚ) (r₂ : ℚ) : Prop :=
  (c₁.1 - c₂.1) ^ 2 + (c₁.2 - c₂.2) ^ 2 ≤ (r₁ + r₂) ^ 2

/-- The intersection graph of the disks has a clique of size at least `k`. -/
def HasClique {n : ℕ} (ctr : Fin n → ℚ × ℚ) (rad : Fin n → ℚ) (k : ℕ) : Prop :=
  ∃ S : Finset (Fin n), k ≤ S.card ∧
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Meets (ctr i) (rad i) (ctr j) (rad j)

/-- The instance: the number of disks, their centres and radii, then `k`. -/ def instCode {n : ℕ}
(ctr : Fin n → ℚ × ℚ) (rad : Fin n → ℚ) (k : ℕ) : List Bool := code n ++ (List.ofFn fun i =>
ratCode (ctr i).1 ++ ratCode (ctr i).2 ++ ratCode (rad i)).flatten ++ code k

/-- Maximum Clique on disk graphs is solvable in polynomial time. -/
theorem main :
    ∃ A : List Bool → Bool,
      Nonempty (Turing.TM2ComputableInPolyTime id Computability.encodeBool A) ∧
        ∀ (n k : ℕ) (ctr : Fin n → ℚ × ℚ) (rad : Fin n → ℚ), (∀ i, 0 ≤ rad i) →
          (A (instCode ctr rad k) = true ↔ HasClique ctr rad k) := by
  sorry

end OMA.S_maximum_clique_disk_graphs_complexity
