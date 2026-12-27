import Mathlib

/-!
# A minimal pair of K-degrees below the halting problem

Source: https://arxiv.org/abs/2611.38265
Credit: @sbkoth

Open problem: do there exist two non-K-trivial `Δ₂⁰` (halting-problem-computable) infinite
binary sequences `x, y : ℕ → Bool` forming a minimal pair for prefix-free Kolmogorov
complexity reducibility `≤_K`, i.e., such that every infinite binary sequence `z` with
`z ≤_K x` and `z ≤_K y` is K-trivial?

Conventions:
* A prefix-free partial computable machine `M : List Bool →. List Bool` satisfies
  `Partrec M` and has prefix-free halting domain: if `M p` and `M q` both halt and `p` is a
  prefix of `q`, then `p = q`.
* `U` is a universal prefix-free machine if for every prefix-free machine `M`, there is a
  constant `c` such that every output `s ∈ M p` has a `U`-program `q` of length
  `q.length ≤ p.length + c`. (By the invariance theorem, `K_U` is unique up to an additive
  constant, so `≤_K` and K-triviality do not depend on the choice of `U`.)
* `x ≤_K y` means `∃ c : ℕ, ∀ n : ℕ, K U (x↾n) ≤ K U (y↾n) + c`.
* `x` is K-trivial iff `x ≤_K 0^ω`.
* By Shoenfield's Limit Lemma, `x : ℕ → Bool` is computable from the halting problem (`Δ₂⁰`)
  iff it is limit-computable: `∃ f : ℕ → ℕ → Bool, Computable₂ f ∧ ∀ n, ∃ s₀, ∀ s ≥ s₀,
  f n s = x n`.
* `main` states the affirmative answer. (A proof of either `main` or its negation resolves
  the problem.)
-/

namespace OMA.S_minimal_pair_delta2_k

/-- A set of bit strings is prefix-free if no element is a proper prefix of another. -/
def IsPrefixFree (S : Set (List Bool)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, (∃ r : List Bool, p ++ r = q) → p = q

/-- A partial computable prefix-free machine on bit strings. -/
def IsPrefixFreeMachine (M : List Bool →. List Bool) : Prop :=
  Partrec M ∧ IsPrefixFree {p : List Bool | (M p).Dom}

/-- A universal prefix-free machine (additive invariance over all prefix-free machines). -/
def IsUniversalPrefixFree (U : List Bool →. List Bool) : Prop :=
  IsPrefixFreeMachine U ∧
  ∀ M : List Bool →. List Bool, IsPrefixFreeMachine M →
    ∃ c : ℕ, ∀ p s : List Bool, s ∈ M p →
      ∃ q : List Bool, s ∈ U q ∧ q.length ≤ p.length + c

/-- Prefix-free Kolmogorov complexity of `s` relative to `U`. -/
noncomputable def K (U : List Bool →. List Bool) (s : List Bool) : ℕ :=
  sInf {k : ℕ | ∃ p : List Bool, s ∈ U p ∧ p.length = k}

/-- First `n` bits of an infinite binary sequence `x`. -/
def prefixOf (x : ℕ → Bool) (n : ℕ) : List Bool :=
  (List.range n).map x

/-- `K`-reducibility: `K(x↾n) ≤ K(y↾n) + c` for some constant `c` and all `n`. -/
def KLe (U : List Bool →. List Bool) (x y : ℕ → Bool) : Prop :=
  ∃ c : ℕ, ∀ n : ℕ, K U (prefixOf x n) ≤ K U (prefixOf y n) + c

/-- `x` is K-trivial iff `x ≤_K 0^ω`. -/
def IsKTrivial (U : List Bool →. List Bool) (x : ℕ → Bool) : Prop :=
  KLe U x (fun _ => false)

/-- `Δ₂⁰` (computable from the halting problem), characterized by Shoenfield's Limit Lemma
as existence of a total computable approximation converging pointwise. -/
def IsDelta2 (x : ℕ → Bool) : Prop :=
  ∃ f : ℕ → ℕ → Bool, Computable₂ f ∧ ∀ n : ℕ, ∃ s₀ : ℕ, ∀ s ≥ s₀, f n s = x n

/-- Do there exist two non-K-trivial `Δ₂⁰` sequences forming a minimal pair of `K`-degrees?
(A proof of either this statement or its negation resolves the problem.) -/
theorem main :
    ∀ U : List Bool →. List Bool,
      IsUniversalPrefixFree U →
      ∃ x y : ℕ → Bool,
        IsDelta2 x ∧
        IsDelta2 y ∧
        ¬ IsKTrivial U x ∧
        ¬ IsKTrivial U y ∧
        ∀ z : ℕ → Bool, KLe U z x → KLe U z y → IsKTrivial U z := by
  sorry

end OMA.S_minimal_pair_delta2_k
