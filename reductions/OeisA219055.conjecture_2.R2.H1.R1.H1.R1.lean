import OMAReductions.R_OeisA219055_conjecture_2_R2_H1_R1

-- Reduction OeisA219055.conjecture_2.R2.H1.R1.H1.R1 of step OeisA219055.conjecture_2.R2.H1.R1.H1
-- Credit: @sbkoth

/-
Reduces OeisA219055.conjecture_2.R2.H1.R1.H1 by eliminating the redundant second prime
variable (p = n - (q + 6*B), or q = n - p when B = 0) and decomposing into the four exact
prime-tuple arity regimes:
- H1: A = 0, B = 0 — asymptotic Goldbach with distinct primes (2-tuple).
- H2: A = 0, B > 0 — even n as p + (q + 6B) with q, q+6B, p prime and q+6B < p (3-tuple, low pair).
- H3: 0 < A ≤ 300, B = 0 — even n as p + q with p, p+6A, q prime and q < p (3-tuple, high pair).
- H4: 0 < A ≤ 300, B > 0 — one-variable 4-tuple Goldbach (n - (q+6B) and +6A prime).
-/

namespace OMA.R_OeisA219055_conjecture_2_R2_H1_R1_H1_R1

/-- Case A = 0, B = 0: every sufficiently large even n is a sum of two distinct primes. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, n % 2 = 0 →
    ∃ q : ℕ, 2 * q < n ∧ q.Prime ∧ (n - q).Prime

/-- Case A = 0, B > 0: 3-prime shifted Goldbach with the 6B-pair on the smaller summand. -/
def H2 : Prop :=
  ∀ B : ℕ, 0 < B → ∃ N : ℕ, ∀ n ≥ N, n % 2 = 0 →
    ∃ q : ℕ, 2 * (q + 6 * B) < n ∧ q.Prime ∧ (q + 6 * B).Prime ∧ (n - (q + 6 * B)).Prime

/-- Case 0 < A ≤ 300, B = 0: 3-prime shifted Goldbach with the 6A-pair on the larger summand. -/
def H3 : Prop :=
  ∀ A : ℕ, 0 < A → A ≤ 300 → ∃ N : ℕ, ∀ n ≥ N, n % 2 = 0 →
    ∃ p : ℕ, n < 2 * p ∧ p < n ∧ p.Prime ∧ (p + 6 * A).Prime ∧ (n - p).Prime

/-- Case 0 < A ≤ 300, B > 0: 4-prime shifted Goldbach reduced to a single variable q. -/
def H4 : Prop :=
  ∀ A B : ℕ, 0 < A → A ≤ 300 → 0 < B → ∃ N : ℕ, ∀ n ≥ N, n % 2 = 0 →
    ∃ q : ℕ, 2 * (q + 6 * B) < n ∧ q.Prime ∧ (q + 6 * B).Prime ∧
      (n - (q + 6 * B)).Prime ∧ (n - (q + 6 * B) + 6 * A).Prime

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA219055_conjecture_2_R2_H1_R1.H1 := by
  intro h1 h2 h3 h4 A B hA
  by_cases hA0 : A = 0
  · subst hA0
    by_cases hB0 : B = 0
    · subst hB0
      obtain ⟨N, hN⟩ := h1
      refine ⟨N, fun n hn he => ?_⟩
      obtain ⟨q, hqlt, hqp, hnp⟩ := hN n hn he
      refine ⟨n - q, q, by omega, hnp, ?_, hqp, ?_, by omega⟩
      · simpa using hnp
      · simpa using hqp
    · obtain ⟨N, hN⟩ := h2 B (by omega)
      refine ⟨N, fun n hn he => ?_⟩
      obtain ⟨q, hqlt, hqp, hqBp, hnp⟩ := hN n hn he
      refine ⟨n - (q + 6 * B), q, by omega, hnp, ?_, hqp, hqBp, by omega⟩
      simpa using hnp
  · by_cases hB0 : B = 0
    · subst hB0
      obtain ⟨N, hN⟩ := h3 A (by omega) hA
      refine ⟨N, fun n hn he => ?_⟩
      obtain ⟨p, hp1, hp2, hpp, hpAp, hnq⟩ := hN n hn he
      refine ⟨p, n - p, by omega, hpp, hpAp, hnq, ?_, by omega⟩
      simpa using hnq
    · obtain ⟨N, hN⟩ := h4 A B (by omega) hA (by omega)
      refine ⟨N, fun n hn he => ?_⟩
      obtain ⟨q, hqlt, hqp, hqBp, hnp, hpAp⟩ := hN n hn he
      exact ⟨n - (q + 6 * B), q, by omega, hnp, hpAp, hqp, hqBp, by omega⟩

end OMA.R_OeisA219055_conjecture_2_R2_H1_R1_H1_R1
