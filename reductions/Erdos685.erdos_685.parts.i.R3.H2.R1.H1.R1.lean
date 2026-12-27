import OMAReductions.R_Erdos685_erdos_685_parts_i_R3_H2_R1

/-!
Split H1 at ε = 1.
-/

namespace OMA.R_Erdos685_erdos_685_parts_i_R3_H2_R1_H1_R1

open Filter Finset Real
open ArithmeticFunction hiding log
open OMA.R_Erdos685_erdos_685_parts_i_R3 in

def H1 : Prop :=
  ∀ ε > (0 : ℝ), ε ≤ 1 → ∀ τ > (0 : ℝ), ∃ η ∈ Set.Ioc 0 τ, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    (n : ℝ) ^ ε < (k : ℝ) → (k : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
      -τ * k * log n ≤
        ∑ p ∈ (((Ioo k n).filter Nat.Prime).filter (fun p : ℕ => log p ≤ (1 - η) * log n)).filter
            (fun p : ℕ => log k + η * log n < log p),
          ((if n % p < k then (1 : ℝ) else 0) - (k : ℝ) / p) * (log n - log p)

def H2 : Prop :=
  ∀ ε > (0 : ℝ), 1 < ε → ∀ τ > (0 : ℝ), ∃ η ∈ Set.Ioc 0 τ, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    (n : ℝ) ^ ε < (k : ℝ) → (k : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
      -τ * k * log n ≤
        ∑ p ∈ (((Ioo k n).filter Nat.Prime).filter (fun p : ℕ => log p ≤ (1 - η) * log n)).filter
            (fun p : ℕ => log k + η * log n < log p),
          ((if n % p < k then (1 : ℝ) else 0) - (k : ℝ) / p) * (log n - log p)

theorem main : H1 → H2 → OMA.R_Erdos685_erdos_685_parts_i_R3_H2_R1.H1 := by
  intro h1 h2 ε hpos
  rcases le_or_gt ε 1 with hle | hgt
  · exact h1 ε hpos hle
  · exact h2 ε hpos hgt

end OMA.R_Erdos685_erdos_685_parts_i_R3_H2_R1_H1_R1
