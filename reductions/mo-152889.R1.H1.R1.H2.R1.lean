import OMAReductions.R_mo_152889_R1_H1_R1

/-!
Split H2 at n = 0.
-/

namespace OMA.R_mo_152889_R1_H1_R1_H2_R1

open OMA.S_mo_152889

def H1 : Prop :=
  ∀ n : ℤ, n ≤ 0 → 0 < n → Odd n → 3 ∣ n → ¬ 9 ∣ n → ¬ 29 ∣ n →
    n % 7 ∉ ({3, 5, 6} : Finset ℤ) →
    n % 17 ∉ ({3, 5, 6, 7, 10, 11, 12, 14} : Finset ℤ) →
    n % 23 ∉ ({5, 7, 10, 11, 14, 15, 17, 19, 20, 21, 22} : Finset ℤ) →
    (7 ∣ n → ¬ (17 ∣ n ∨ 23 ∣ n)) →
    (∀ d m : ℤ, 1 < d → n = d^2*m → m ∉ Rep Q₂) →
    n ∈ Rep Q₂ → n ∈ Rep Q₁

def H2 : Prop :=
  ∀ n : ℤ, 0 < n → 0 < n → Odd n → 3 ∣ n → ¬ 9 ∣ n → ¬ 29 ∣ n →
    n % 7 ∉ ({3, 5, 6} : Finset ℤ) →
    n % 17 ∉ ({3, 5, 6, 7, 10, 11, 12, 14} : Finset ℤ) →
    n % 23 ∉ ({5, 7, 10, 11, 14, 15, 17, 19, 20, 21, 22} : Finset ℤ) →
    (7 ∣ n → ¬ (17 ∣ n ∨ 23 ∣ n)) →
    (∀ d m : ℤ, 1 < d → n = d^2*m → m ∉ Rep Q₂) →
    n ∈ Rep Q₂ → n ∈ Rep Q₁

theorem main : H1 → H2 → OMA.R_mo_152889_R1_H1_R1.H2 := by
  intro h1 h2 n
  rcases le_or_gt n 0 with hle | hgt
  · exact h1 n hle
  · exact h2 n hgt

end OMA.R_mo_152889_R1_H1_R1_H2_R1
