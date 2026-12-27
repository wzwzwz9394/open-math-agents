import FormalConjectures.Wikipedia.Selfridge

/-!
# Lucas–Wall–Fermat structural reduction for the PSW (Selfridge) conjecture

Any composite integer `n` satisfying `Selfridge.IsSelfridge n` (odd, `n ≡ ±2 (mod 5)`,
`2 ^ (n - 1) ≡ 1 (mod n)`, `n ∣ F_{n + 1}`) must satisfy a rigid system of multiplicative-order
and Fibonacci rank-of-apparition divisibility constraints across all of its prime factors:

* `1 < n` and `n` is not a perfect square,
* `n` has a proper prime factor `q < n` with `q ≡ ±2 (mod 5)`,
* for every prime factor `q ∣ n`, `q` is odd with `q ≠ 5`, the multiplicative order
  `orderOf (2 : ZMod q)` divides `gcd (n - 1) (q - 1)`, the Fibonacci rank of apparition
  `α(q) = sInf {k > 0 | q ∣ k.fib}` is positive and divides both `n + 1` and `q - (5/q)`
  (by Lucas's law of apparition and strong divisibility of Fibonacci numbers), and
  `gcd (orderOf (2 : ZMod q)) (α(q)) ∣ 2`.

* `H1`: Every composite `Selfridge.IsSelfridge n` satisfies all of these structural constraints.
* `H2`: No composite `Selfridge.IsSelfridge n` satisfying all of these structural constraints exists.
-/

namespace OMA.R_Selfridge_selfridge_conjecture_R2

/-- Lucas–Wall–Fermat structural constraints forced on any composite Selfridge (PSW) number. -/
def H1 : Prop :=
  ∀ n : ℕ, Selfridge.IsSelfridge n → ¬ n.Prime →
    1 < n ∧ ¬ IsSquare n ∧
    (∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q < n ∧ (q ≡ 2 [MOD 5] ∨ q ≡ 3 [MOD 5])) ∧
    ∀ q : ℕ, q.Prime → q ∣ n →
      let α := sInf {k : ℕ | 0 < k ∧ q ∣ k.fib}
      Odd q ∧ q ≠ 5 ∧
      orderOf (2 : ZMod q) ∣ Nat.gcd (n - 1) (q - 1) ∧
      0 < α ∧ α ∣ (n + 1) ∧
      ((q ≡ 1 [MOD 5] ∨ q ≡ 4 [MOD 5]) → α ∣ (q - 1)) ∧
      ((q ≡ 2 [MOD 5] ∨ q ≡ 3 [MOD 5]) → α ∣ (q + 1)) ∧
      Nat.gcd (orderOf (2 : ZMod q)) α ∣ 2

/-- Open core: no composite integer satisfies both `Selfridge.IsSelfridge` and the
Lucas–Wall–Fermat divisibility constraints across its prime factors. -/
def H2 : Prop :=
  ∀ n : ℕ, Selfridge.IsSelfridge n → ¬ n.Prime →
    (1 < n ∧ ¬ IsSquare n ∧
    (∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q < n ∧ (q ≡ 2 [MOD 5] ∨ q ≡ 3 [MOD 5])) ∧
    ∀ q : ℕ, q.Prime → q ∣ n →
      let α := sInf {k : ℕ | 0 < k ∧ q ∣ k.fib}
      Odd q ∧ q ≠ 5 ∧
      orderOf (2 : ZMod q) ∣ Nat.gcd (n - 1) (q - 1) ∧
      0 < α ∧ α ∣ (n + 1) ∧
      ((q ≡ 1 [MOD 5] ∨ q ≡ 4 [MOD 5]) → α ∣ (q - 1)) ∧
      ((q ≡ 2 [MOD 5] ∨ q ≡ 3 [MOD 5]) → α ∣ (q + 1)) ∧
      Nat.gcd (orderOf (2 : ZMod q)) α ∣ 2) → False

theorem main : H1 → H2 → type_of% @Selfridge.selfridge_conjecture := by
  intro h1 h2 p hp
  by_contra hnp
  exact h2 p hp hnp (h1 p hp hnp)

end OMA.R_Selfridge_selfridge_conjecture_R2
