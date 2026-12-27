import OMAReductions.R_oeis_a384537_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a384537_R1_H1_R1

open OMA.S_oeis_a384537
open OMA.S_oeis_a384537
open OMA.S_oeis_a384537
open OMA.S_oeis_a384537
open OMA.S_oeis_a384537
open OMA.S_oeis_a384537
open OMA.S_oeis_a384537
open OMA.S_oeis_a384537
open OMA.S_oeis_a384537
open OMA.S_oeis_a384537
open OMA.S_oeis_a384537
open OMA.S_oeis_a384537
open OMA.S_oeis_a384537
open OMA.S_oeis_a384537
open OMA.S_oeis_a384537
open OMA.S_oeis_a384537
open OMA.S_oeis_a384537
open OMA.S_oeis_a384537
open OMA.S_oeis_a384537
open OMA.S_oeis_a384537
open OMA.S_oeis_a384537
open OMA.S_oeis_a384537
open OMA.S_oeis_a384537
open OMA.S_oeis_a384537
open OMA.S_oeis_a384537
open OMA.S_oeis_a384537
open OMA.S_oeis_a384537
open OMA.S_oeis_a384537
open OMA.S_oeis_a384537
open OMA.S_oeis_a384537
open OMA.S_oeis_a384537
open OMA.S_oeis_a384537

def H1 : Prop :=
  ∀ n b c : ℕ, n ≤ 300 → b < c → ¬ Squarefree n → ¬ IsPrimePow n →
    (¬ ∀ p ∈ n.primeFactors, n.factorization p = 1 ∨ p = 2 ∧ n.factorization p = 2) →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ n = p ^ 2 * q) →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ n = p ^ 5 * q) →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ n = p ^ 6 * q) →
    (¬ ∃ e q : ℕ, q.Prime ∧ 3 < q ∧ 0 < e ∧ n = 3 ^ e * q) →
    (¬ ∃ e q : ℕ, q.Prime ∧ 5 < q ∧ 0 < e ∧ n = 5 ^ e * q) →
    (¬ ∃ p e q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p ≤ 256 ∧ 3 ≤ e ∧ e ≤ 4 ∧ n = p ^ e * q) →
    (¬ ∃ p e q : ℕ, p.Prime ∧ 3 ≤ e ∧ q.Prime ∧ p < q ∧ p ^ (e - 1) ≤ q ∧ n = p ^ e * q) →
    n.factorization (n.primeFactors.sup id) = 1 →
    (∀ p e q : ℕ, p.Prime → q.Prime → p < q → 3 ≤ e → n = p ^ e * q →
      p ≠ 2 ∧ ¬ p ∣ e ∧ max p e < b ∧ b < q ∧ q < c ∧
      (Nat.digits b q).length = 2 ∧
      (∃ m : ℕ, 0 < m ∧ m < p ∧ p * b + e = q * m ∧ p ^ e - 1 = m * b ^ 2 ∧
        (¬ q ∣ c → b < m ^ 2 ∧ p ^ 2 * b < m ^ 4 ∧ ¬ b.Coprime c ∧
        ∃ k : ℕ, c = b + q * k ∧ 0 < k ∧ k < b ∧
          (m + p * k) * c = p ^ e - 1 ∧ b ∣ (m + p * k) * k ∧ p ∣ b * (e * k + 1) - 1)) ∧
      ¬ b.Prime ∧ (e = 3 → ∀ r : ℕ, r.Prime → r ∣ b → r < p) ∧
      (4 ≤ e → b.Coprime e → ¬ b.Coprime c ∧ ¬ IsPrimePow b) ∧
      (q ∣ c ↔ 5 ≤ e) ∧
      (q ∣ c → ∃ k t : ℕ, c = q * k ∧ 2 ≤ k ∧ 0 < t ∧ e * k + 1 = p * t ∧
        q * k ^ 2 + t = p ^ (e - 1) ∧ k ∣ t ^ e - 1 ∧ (Odd e → 2 ≤ t) ∧
        k ^ 4 < p ^ (e - 1) ∧
        (t = 1 → (e - 1).Prime ∧ (p = e ^ 2 + 1 ∨ p = e ^ 2 * (e - 1) + 1)) ∧
        (e = 7 ∧ p ≠ 3 → 20 < t))) →
    (∀ p ts, factorTokens n = p :: ts →
      n < (p + 1) * (ts.foldr max 0) ^ ts.length * ts.prod) →
    IsDavisIn n b → IsDavisIn n c →
    (∃ t ∈ (factorTokens n).tail, (Nat.digits b t).length ≠ (Nat.digits c t).length) → False

def H2 : Prop :=
  ∀ n b c : ℕ, 300 < n → b < c → ¬ Squarefree n → ¬ IsPrimePow n →
    (¬ ∀ p ∈ n.primeFactors, n.factorization p = 1 ∨ p = 2 ∧ n.factorization p = 2) →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ n = p ^ 2 * q) →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ n = p ^ 5 * q) →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ n = p ^ 6 * q) →
    (¬ ∃ e q : ℕ, q.Prime ∧ 3 < q ∧ 0 < e ∧ n = 3 ^ e * q) →
    (¬ ∃ e q : ℕ, q.Prime ∧ 5 < q ∧ 0 < e ∧ n = 5 ^ e * q) →
    (¬ ∃ p e q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p ≤ 256 ∧ 3 ≤ e ∧ e ≤ 4 ∧ n = p ^ e * q) →
    (¬ ∃ p e q : ℕ, p.Prime ∧ 3 ≤ e ∧ q.Prime ∧ p < q ∧ p ^ (e - 1) ≤ q ∧ n = p ^ e * q) →
    n.factorization (n.primeFactors.sup id) = 1 →
    (∀ p e q : ℕ, p.Prime → q.Prime → p < q → 3 ≤ e → n = p ^ e * q →
      p ≠ 2 ∧ ¬ p ∣ e ∧ max p e < b ∧ b < q ∧ q < c ∧
      (Nat.digits b q).length = 2 ∧
      (∃ m : ℕ, 0 < m ∧ m < p ∧ p * b + e = q * m ∧ p ^ e - 1 = m * b ^ 2 ∧
        (¬ q ∣ c → b < m ^ 2 ∧ p ^ 2 * b < m ^ 4 ∧ ¬ b.Coprime c ∧
        ∃ k : ℕ, c = b + q * k ∧ 0 < k ∧ k < b ∧
          (m + p * k) * c = p ^ e - 1 ∧ b ∣ (m + p * k) * k ∧ p ∣ b * (e * k + 1) - 1)) ∧
      ¬ b.Prime ∧ (e = 3 → ∀ r : ℕ, r.Prime → r ∣ b → r < p) ∧
      (4 ≤ e → b.Coprime e → ¬ b.Coprime c ∧ ¬ IsPrimePow b) ∧
      (q ∣ c ↔ 5 ≤ e) ∧
      (q ∣ c → ∃ k t : ℕ, c = q * k ∧ 2 ≤ k ∧ 0 < t ∧ e * k + 1 = p * t ∧
        q * k ^ 2 + t = p ^ (e - 1) ∧ k ∣ t ^ e - 1 ∧ (Odd e → 2 ≤ t) ∧
        k ^ 4 < p ^ (e - 1) ∧
        (t = 1 → (e - 1).Prime ∧ (p = e ^ 2 + 1 ∨ p = e ^ 2 * (e - 1) + 1)) ∧
        (e = 7 ∧ p ≠ 3 → 20 < t))) →
    (∀ p ts, factorTokens n = p :: ts →
      n < (p + 1) * (ts.foldr max 0) ^ ts.length * ts.prod) →
    IsDavisIn n b → IsDavisIn n c →
    (∃ t ∈ (factorTokens n).tail, (Nat.digits b t).length ≠ (Nat.digits c t).length) → False

theorem main : H1 → H2 → OMA.R_oeis_a384537_R1.H1 := by
  intro h1 h2 n b c
  by_cases h : n ≤ 300
  · exact h1 n b c h
  · exact h2 n b c (Nat.lt_of_not_ge h)

end OMA.R_oeis_a384537_R1_H1_R1
