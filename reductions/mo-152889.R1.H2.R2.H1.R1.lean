import OMAReductions.R_mo_152889_R1_H2_R2

/-!
Split H1 at n = 0.
-/

namespace OMA.R_mo_152889_R1_H2_R2_H1_R1

open OMA.S_mo_152889

def H1 : Prop :=
  ∀ n : ℤ, n ≤ 0 → 0 < n → Odd n → n % 3 = 1 → ¬ 29 ∣ n →
    (n % 5 ∈ ({2, 3} : Finset ℤ) →
      n % 17 ∉ ({3, 5, 6, 7, 10, 11, 12, 14} : Finset ℤ)) →
    (n % 5 ∈ ({2, 3} : Finset ℤ) →
      n % 19 ∉ ({2, 3, 8, 10, 12, 13, 14, 15, 18} : Finset ℤ)) →
    (n % 7 ∈ ({3, 5, 6} : Finset ℤ) →
      n % 11 ∉ ({2, 6, 7, 8, 10} : Finset ℤ)) →
    (n % 11 ∈ ({2, 6, 7, 8, 10} : Finset ℤ) →
      n % 17 ∉ ({3, 5, 6, 7, 10, 11, 12, 14} : Finset ℤ)) →
    (n % 11 ∈ ({2, 6, 7, 8, 10} : Finset ℤ) →
      n % 19 ∉ ({0, 2, 3, 8, 10, 12, 13, 14, 15, 18} : Finset ℤ)) →
    (n % 13 ∈ ({2, 5, 6, 7, 8, 11} : Finset ℤ) →
      n % 17 ∉ ({3, 5, 6, 7, 10, 11, 12, 14} : Finset ℤ)) →
    (n % 13 ∈ ({2, 5, 6, 7, 8, 11} : Finset ℤ) →
      n % 19 ∉ ({2, 3, 8, 10, 12, 13, 14, 15, 18} : Finset ℤ)) →
    (∀ d m : ℤ, 1 < d → n = d^2*m → m ∉ Rep Q₁) →
    n ∈ Rep Q₁ → n ∈ Rep Q₂

def H2 : Prop :=
  ∀ n : ℤ, 0 < n → 0 < n → Odd n → n % 3 = 1 → ¬ 29 ∣ n →
    (n % 5 ∈ ({2, 3} : Finset ℤ) →
      n % 17 ∉ ({3, 5, 6, 7, 10, 11, 12, 14} : Finset ℤ)) →
    (n % 5 ∈ ({2, 3} : Finset ℤ) →
      n % 19 ∉ ({2, 3, 8, 10, 12, 13, 14, 15, 18} : Finset ℤ)) →
    (n % 7 ∈ ({3, 5, 6} : Finset ℤ) →
      n % 11 ∉ ({2, 6, 7, 8, 10} : Finset ℤ)) →
    (n % 11 ∈ ({2, 6, 7, 8, 10} : Finset ℤ) →
      n % 17 ∉ ({3, 5, 6, 7, 10, 11, 12, 14} : Finset ℤ)) →
    (n % 11 ∈ ({2, 6, 7, 8, 10} : Finset ℤ) →
      n % 19 ∉ ({0, 2, 3, 8, 10, 12, 13, 14, 15, 18} : Finset ℤ)) →
    (n % 13 ∈ ({2, 5, 6, 7, 8, 11} : Finset ℤ) →
      n % 17 ∉ ({3, 5, 6, 7, 10, 11, 12, 14} : Finset ℤ)) →
    (n % 13 ∈ ({2, 5, 6, 7, 8, 11} : Finset ℤ) →
      n % 19 ∉ ({2, 3, 8, 10, 12, 13, 14, 15, 18} : Finset ℤ)) →
    (∀ d m : ℤ, 1 < d → n = d^2*m → m ∉ Rep Q₁) →
    n ∈ Rep Q₁ → n ∈ Rep Q₂

theorem main : H1 → H2 → OMA.R_mo_152889_R1_H2_R2.H1 := by
  intro h1 h2 n
  rcases le_or_gt n 0 with hle | hgt
  · exact h1 n hle
  · exact h2 n hgt

end OMA.R_mo_152889_R1_H2_R2_H1_R1
