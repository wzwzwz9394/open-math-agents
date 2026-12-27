import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1_H3_R1

/-!
Split H1 at a = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1_H3_R1_H1_R1

def H1 : Prop :=
  ∀ a b i j p l M N r s u v : ℕ, a ≤ 300 → ∀ x y : ℤ,
    0 < a → 0 < b → 2 ≤ i → 2 ≤ j → 3 ≤ l → Odd l →
    Nat.Coprime a b → Even a → Odd b →
    (¬ ∃ t : ℕ, 0 < t ∧ a = 2 ^ t) → (¬ ∃ t : ℕ, 0 < t ∧ b = 2 ^ t) →
    2 < p → p.Prime → p % 4 = 1 → Nat.Coprime i j →
    0 < N → N < M → M.Coprime N →
    0 < r → r < s → Odd r → Odd s → r.Coprime s → r * s = b →
    M - N = r ^ j → M + N = s ^ j → 2 * p ^ l = s ^ (2 * j) + r ^ (2 * j) →
    0 < u → 0 < v → 2 * u * v = a →
    ((Even M ∧ Odd N ∧ Odd v ∧ (2 * u).Coprime v ∧ M = 2 ^ (i - 1) * u ^ i ∧ N = v ^ i) ∨
     (Odd M ∧ Even N ∧ Odd u ∧ u.Coprime (2 * v) ∧ M = u ^ i ∧ N = 2 ^ (i - 1) * v ^ i)) →
    (Even j → Odd M ∧ Even N) →
    IsCoprime x y → x ^ 2 + y ^ 2 = (p : ℤ) → x ∣ (M : ℤ) → y ∣ (N : ℤ) →
    (⟨x, y⟩ : Zsqrtd (-1)) ^ l ≠ ⟨(M : ℤ), (N : ℤ)⟩

def H2 : Prop :=
  ∀ a b i j p l M N r s u v : ℕ, 300 < a → ∀ x y : ℤ,
    0 < a → 0 < b → 2 ≤ i → 2 ≤ j → 3 ≤ l → Odd l →
    Nat.Coprime a b → Even a → Odd b →
    (¬ ∃ t : ℕ, 0 < t ∧ a = 2 ^ t) → (¬ ∃ t : ℕ, 0 < t ∧ b = 2 ^ t) →
    2 < p → p.Prime → p % 4 = 1 → Nat.Coprime i j →
    0 < N → N < M → M.Coprime N →
    0 < r → r < s → Odd r → Odd s → r.Coprime s → r * s = b →
    M - N = r ^ j → M + N = s ^ j → 2 * p ^ l = s ^ (2 * j) + r ^ (2 * j) →
    0 < u → 0 < v → 2 * u * v = a →
    ((Even M ∧ Odd N ∧ Odd v ∧ (2 * u).Coprime v ∧ M = 2 ^ (i - 1) * u ^ i ∧ N = v ^ i) ∨
     (Odd M ∧ Even N ∧ Odd u ∧ u.Coprime (2 * v) ∧ M = u ^ i ∧ N = 2 ^ (i - 1) * v ^ i)) →
    (Even j → Odd M ∧ Even N) →
    IsCoprime x y → x ^ 2 + y ^ 2 = (p : ℤ) → x ∣ (M : ℤ) → y ∣ (N : ℤ) →
    (⟨x, y⟩ : Zsqrtd (-1)) ^ l ≠ ⟨(M : ℤ), (N : ℤ)⟩

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 a b i j p l M N r s u v
  by_cases h : a ≤ 300
  · exact h1 a b i j p l M N r s u v h
  · exact h2 a b i j p l M N r s u v (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1_H3_R1_H1_R1
