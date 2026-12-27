import OMAReductions.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R1_H1_R1_H1_R1

/-!
Split H1 at r = 300.
-/

namespace OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R1_H1_R1_H1_R1_H1_R1

open Finset Filter Real
open scoped Classical

def H1 : Prop :=
  ∀ (r : ℕ), r ≤ 300 → ∀ (A : ℝ), ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 100 ∧
    ∀ᶠ X : ℕ in Filter.atTop, ∃ p₀ : ℕ,
      ∀ (V s a : ℕ), 1 ≤ V → Squarefree V → (V : ℝ) ≤ (X : ℝ) ^ (2 * ε₀) →
        (∀ p : ℕ, p.Prime → p ∣ V → (p : ℝ) ≤ Real.log (X : ℝ) ^ 2) →
        (p₀.Prime → ¬ p₀ ∣ V) → s ≤ X → Nat.Coprime a V →
        (X : ℝ) / (2 * (V.totient : ℝ) * Real.log (X : ℝ)) ≤
          (((Finset.Ioc (X + s) (2 * X + s)).filter
            (fun p => p.Prime ∧ p % V = a % V)).card : ℝ) ∧
        ∀ f : ℕ → ℕ, (∀ q : ℕ, 1 ≤ q → f q % V = a % V ∧ Nat.Coprime (f q) (V * q)) →
          ∑ q ∈ (Finset.Icc 1 ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊).filter
              (fun q => Squarefree q ∧ Nat.Coprime q V ∧ (p₀.Prime → ¬ p₀ ∣ q)),
            (r : ℝ) ^ q.primeFactors.card *
              |(((Finset.Ioc (X + s) (2 * X + s)).filter
                  (fun p => p.Prime ∧ p % (V * q) = f q % (V * q))).card : ℝ) -
                (((Finset.Ioc (X + s) (2 * X + s)).filter
                  (fun p => p.Prime ∧ p % V = a % V)).card : ℝ) / (q.totient : ℝ)| ≤
            (X : ℝ) / ((V.totient : ℝ) * Real.log (X : ℝ) ^ A)

def H2 : Prop :=
  ∀ (r : ℕ), 300 < r → ∀ (A : ℝ), ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 100 ∧
    ∀ᶠ X : ℕ in Filter.atTop, ∃ p₀ : ℕ,
      ∀ (V s a : ℕ), 1 ≤ V → Squarefree V → (V : ℝ) ≤ (X : ℝ) ^ (2 * ε₀) →
        (∀ p : ℕ, p.Prime → p ∣ V → (p : ℝ) ≤ Real.log (X : ℝ) ^ 2) →
        (p₀.Prime → ¬ p₀ ∣ V) → s ≤ X → Nat.Coprime a V →
        (X : ℝ) / (2 * (V.totient : ℝ) * Real.log (X : ℝ)) ≤
          (((Finset.Ioc (X + s) (2 * X + s)).filter
            (fun p => p.Prime ∧ p % V = a % V)).card : ℝ) ∧
        ∀ f : ℕ → ℕ, (∀ q : ℕ, 1 ≤ q → f q % V = a % V ∧ Nat.Coprime (f q) (V * q)) →
          ∑ q ∈ (Finset.Icc 1 ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊).filter
              (fun q => Squarefree q ∧ Nat.Coprime q V ∧ (p₀.Prime → ¬ p₀ ∣ q)),
            (r : ℝ) ^ q.primeFactors.card *
              |(((Finset.Ioc (X + s) (2 * X + s)).filter
                  (fun p => p.Prime ∧ p % (V * q) = f q % (V * q))).card : ℝ) -
                (((Finset.Ioc (X + s) (2 * X + s)).filter
                  (fun p => p.Prime ∧ p % V = a % V)).card : ℝ) / (q.totient : ℝ)| ≤
            (X : ℝ) / ((V.totient : ℝ) * Real.log (X : ℝ) ^ A)

theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 r
  by_cases h : r ≤ 300
  · exact h1 r h
  · exact h2 r (Nat.lt_of_not_ge h)

end OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R1_H1_R1_H1_R1_H1_R1
