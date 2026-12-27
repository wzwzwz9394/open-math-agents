import OMAReductions.R_mo_42902_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_mo_42902_R1_H2_R1_H2_R1

open Matrix Finset
open scoped BigOperators ComplexConjugate

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → 5 ≤ n → ∀ (α β : Fin n → ℂ) (W : Matrix.unitaryGroup (Fin n) ℂ),
    (¬ ∃ a b : ℂ, ∃ i₀ : Fin n, ∀ i, i ≠ i₀ → α i = a ∨ α i = b) →
    (¬ ∃ a b : ℂ, ∃ i₀ : Fin n, ∀ i, i ≠ i₀ → β i = a ∨ β i = b) →
    (∀ (I J : Finset (Fin n)), 0 < I.card → I.card < n → I.card = J.card →
      ∃ i ∈ I, ∃ j ∉ J, (W : Matrix (Fin n) (Fin n) ℂ) i j ≠ 0) →
    (∃ σ : Equiv.Perm (Fin n),
      Complex.re ((Equiv.Perm.sign σ : ℂ) * star (W : Matrix (Fin n) (Fin n) ℂ).det *
        ∏ i, (W : Matrix (Fin n) (Fin n) ℂ) i (σ i)) < 0) →
    (diagonal α + (W : Matrix (Fin n) (Fin n) ℂ) * diagonal β *
        star (W : Matrix (Fin n) (Fin n) ℂ)).det ∈
      convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) => ∏ i, (α i + β (σ i)))

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → 5 ≤ n → ∀ (α β : Fin n → ℂ) (W : Matrix.unitaryGroup (Fin n) ℂ),
    (¬ ∃ a b : ℂ, ∃ i₀ : Fin n, ∀ i, i ≠ i₀ → α i = a ∨ α i = b) →
    (¬ ∃ a b : ℂ, ∃ i₀ : Fin n, ∀ i, i ≠ i₀ → β i = a ∨ β i = b) →
    (∀ (I J : Finset (Fin n)), 0 < I.card → I.card < n → I.card = J.card →
      ∃ i ∈ I, ∃ j ∉ J, (W : Matrix (Fin n) (Fin n) ℂ) i j ≠ 0) →
    (∃ σ : Equiv.Perm (Fin n),
      Complex.re ((Equiv.Perm.sign σ : ℂ) * star (W : Matrix (Fin n) (Fin n) ℂ).det *
        ∏ i, (W : Matrix (Fin n) (Fin n) ℂ) i (σ i)) < 0) →
    (diagonal α + (W : Matrix (Fin n) (Fin n) ℂ) * diagonal β *
        star (W : Matrix (Fin n) (Fin n) ℂ)).det ∈
      convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) => ∏ i, (α i + β (σ i)))

theorem main : H1 → H2 → OMA.R_mo_42902_R1_H2_R1.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_42902_R1_H2_R1_H2_R1
