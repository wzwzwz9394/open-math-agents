import OMAReductions.R_Erdos687_erdos_687_parts_iii_R4_H2_R1

/-!
Split H2 at ε = 0.
-/

namespace OMA.R_Erdos687_erdos_687_parts_iii_R4_H2_R1_H2_R1

open Filter Erdos687
open scoped Asymptotics

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ε < 1 → ∀ᶠ x : ℕ in atTop,
    ∀ b : ℕ, ⌈(x : ℝ) ^ (1 + ε)⌉₊ ^ 3 < b ^ 2 →
      2 * b + ⌈(x : ℝ) ^ (1 + ε)⌉₊ < primorial x → b.Coprime (primorial x) →
      (∀ c ≤ primorial x, b ≤ c + ⌈(x : ℝ) ^ (1 + ε)⌉₊ →
        c ≤ b + 2 * ⌈(x : ℝ) ^ (1 + ε)⌉₊ + 1 →
        ⌈(x : ℝ) ^ (1 + ε)⌉₊ < 4 * (primorial x / (primorial x).gcd c) * x) →
      (∀ c ≤ primorial x,
        (b < c + primorial x / (primorial x).gcd c →
          b + ⌈(x : ℝ) ^ (1 + ε)⌉₊ < c + primorial x / (primorial x).gcd c) ∧
        (b < c - primorial x / (primorial x).gcd c →
          b + ⌈(x : ℝ) ^ (1 + ε)⌉₊ < c - primorial x / (primorial x).gcd c)) →
      (∀ p k : ℕ, p.Prime → x < p → 1 ≤ k →
        b < p ^ k → b + ⌈(x : ℝ) ^ (1 + ε)⌉₊ < p ^ k) →
      (∀ p q : ℕ, p.Prime → q.Prime → x < p → x < q →
        b < p * q → b + ⌈(x : ℝ) ^ (1 + ε)⌉₊ < p * q) →
      (∀ u a d : ℕ, u ∣ primorial x → primorial x / u ≤ x ^ 2 → a * u ≤ primorial x →
        1 ≤ d → d ≤ x → a.Coprime (primorial x / u) → d.Coprime u →
        (b < a * u + d * (primorial x / u) →
          b + ⌈(x : ℝ) ^ (1 + ε)⌉₊ < a * u + d * (primorial x / u)) ∧
        (d * (primorial x / u) ≤ a * u → b < a * u - d * (primorial x / u) →
          b + ⌈(x : ℝ) ^ (1 + ε)⌉₊ < a * u - d * (primorial x / u))) →
      ∃ m ∈ Finset.Icc 1 ⌈(x : ℝ) ^ (1 + ε)⌉₊, (b + m).Coprime (primorial x)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ε < 1 → ∀ᶠ x : ℕ in atTop,
    ∀ b : ℕ, ⌈(x : ℝ) ^ (1 + ε)⌉₊ ^ 3 < b ^ 2 →
      2 * b + ⌈(x : ℝ) ^ (1 + ε)⌉₊ < primorial x → b.Coprime (primorial x) →
      (∀ c ≤ primorial x, b ≤ c + ⌈(x : ℝ) ^ (1 + ε)⌉₊ →
        c ≤ b + 2 * ⌈(x : ℝ) ^ (1 + ε)⌉₊ + 1 →
        ⌈(x : ℝ) ^ (1 + ε)⌉₊ < 4 * (primorial x / (primorial x).gcd c) * x) →
      (∀ c ≤ primorial x,
        (b < c + primorial x / (primorial x).gcd c →
          b + ⌈(x : ℝ) ^ (1 + ε)⌉₊ < c + primorial x / (primorial x).gcd c) ∧
        (b < c - primorial x / (primorial x).gcd c →
          b + ⌈(x : ℝ) ^ (1 + ε)⌉₊ < c - primorial x / (primorial x).gcd c)) →
      (∀ p k : ℕ, p.Prime → x < p → 1 ≤ k →
        b < p ^ k → b + ⌈(x : ℝ) ^ (1 + ε)⌉₊ < p ^ k) →
      (∀ p q : ℕ, p.Prime → q.Prime → x < p → x < q →
        b < p * q → b + ⌈(x : ℝ) ^ (1 + ε)⌉₊ < p * q) →
      (∀ u a d : ℕ, u ∣ primorial x → primorial x / u ≤ x ^ 2 → a * u ≤ primorial x →
        1 ≤ d → d ≤ x → a.Coprime (primorial x / u) → d.Coprime u →
        (b < a * u + d * (primorial x / u) →
          b + ⌈(x : ℝ) ^ (1 + ε)⌉₊ < a * u + d * (primorial x / u)) ∧
        (d * (primorial x / u) ≤ a * u → b < a * u - d * (primorial x / u) →
          b + ⌈(x : ℝ) ^ (1 + ε)⌉₊ < a * u - d * (primorial x / u))) →
      ∃ m ∈ Finset.Icc 1 ⌈(x : ℝ) ^ (1 + ε)⌉₊, (b + m).Coprime (primorial x)

theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_parts_iii_R4_H2_R1.H2 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_Erdos687_erdos_687_parts_iii_R4_H2_R1_H2_R1
