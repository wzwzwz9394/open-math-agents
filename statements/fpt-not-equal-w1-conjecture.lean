import Mathlib

/-!
# FPT is not equal to W[1]

Source: problem `fpt-not-equal-w1-conjecture` of Left to Solve.

Prove that `FPT ≠ W[1]`; equivalently, that `k`-Clique (parameterized by the solution size `k`) has
no algorithm running in time `f k * |x| ^ O(1)` for a computable `f`.

Encoding. A graph on `n` vertices is a function `u : Edge n → Bool` on the ordered pairs `i < j`,
and `HasClique u k` says that some `k` vertices are pairwise adjacent. The instance `(G, k)` is
written as `n`, the adjacency matrix row by row, and `k`, the numbers in a prefix-free binary code,
so `N` is the length of that bit string.

An algorithm is a deterministic multi-stack Turing machine (`Turing.TM2ComputableAux Bool Bool`
gives the machine with its two alphabet identifications, as in Mathlib's `Turing.TM2Computable`)
and the step count is bounded per instance by `Turing.TM2OutputsInTime`, which is what makes the
bound `f k * (N + 2) ^ c` expressible: a bundled `Turing.TM2ComputableInPolyTime` would bound the
time by a polynomial in the input length alone, and the point here is a bound that may grow
arbitrarily with the parameter `k` while the exponent `c` stays fixed. `f` is total computable in
the sense of Mathlib's `Computable`. `main` asserts that no such algorithm exists, which is `FPT ≠
W[1]`; a proof of its negation puts `k`-Clique in `FPT` and so collapses `W[1]` to `FPT`. -/

namespace OMA.S_fpt_not_equal_w1_conjecture

/-- `k` in binary, prefixed by its length in unary; a prefix-free code of length `O(log k)`. -/
def code (k : ℕ) : List Bool := List.replicate (Nat.bits k).length true ++ false :: Nat.bits k

/-- The possible edges of a graph on `n` vertices. -/
abbrev Edge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- The adjacency matrix of the graph with edge set `u`. -/
def adj {n : ℕ} (u : Edge n → Bool) : Fin n → Fin n → Bool :=
  fun i j => if h : i < j then u ⟨(i, j), h⟩ else if h' : j < i then u ⟨(j, i), h'⟩ else false

/-- The graph has `k` pairwise adjacent vertices. -/
def HasClique {n : ℕ} (u : Edge n → Bool) (k : ℕ) : Prop :=
  ∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → adj u i j = true

/-- The instance `(G, k)`: `n`, the adjacency matrix row by row, then `k`. -/
def instCode {n : ℕ} (u : Edge n → Bool) (k : ℕ) : List Bool :=
  code n ++ (List.ofFn fun i => List.ofFn fun j => adj u i j).flatten ++ code k

/-- Clique is not fixed-parameter tractable: no algorithm decides it in `f k * (N + 2) ^ c` steps
for a computable `f` and a fixed exponent `c`. -/
theorem main :
    ¬ ∃ (M : Turing.TM2ComputableAux Bool Bool) (f : ℕ → ℕ) (c : ℕ),
      Computable f ∧ (∀ k, 1 ≤ f k) ∧
        ∀ (n k : ℕ) (u : Edge n → Bool), ∃ b : Bool, (b = true ↔ HasClique u k) ∧
          Nonempty (Turing.TM2OutputsInTime M.tm
            (List.map M.inputAlphabet.invFun (instCode u k))
            (some (List.map M.outputAlphabet.invFun (Computability.encodeBool b)))
            (f k * ((instCode u k).length + 2) ^ c)) := by
  sorry

end OMA.S_fpt_not_equal_w1_conjecture
