import OMAReductions.R_mo_152889_R1_H2_R2

/-!
Split H2 at n = 0.
-/

namespace OMA.R_mo_152889_R1_H2_R2_H2_R1

open OMA.S_mo_152889

def H1 : Prop :=
  ∀ n : ℤ, n ≤ 0 → 0 < n → Odd n → 3 ∣ n → ¬ 9 ∣ n → ¬ 29 ∣ n →
    n % 5 ∉ ({2, 3} : Finset ℤ) →
    n % 7 ∉ ({3, 5, 6} : Finset ℤ) →
    n % 17 ∉ ({3, 5, 6, 7, 10, 11, 12, 14} : Finset ℤ) →
    n % 19 ∉ ({2, 3, 8, 10, 12, 13, 14, 15, 18} : Finset ℤ) →
    n % 23 ∉ ({5, 7, 10, 11, 14, 15, 17, 19, 20, 21, 22} : Finset ℤ) →
    n % 41 ∉ ({3, 6, 7, 11, 12, 13, 14, 15, 17, 19, 22, 24, 26, 27, 28, 29, 30, 34, 35, 38} : Finset ℤ) →
    (7 ∣ n → ¬ (17 ∣ n ∨ 19 ∣ n ∨ 23 ∣ n ∨ 41 ∣ n)) →
    (19 ∣ n → n % 11 ∉ ({2, 6, 7, 8, 10} : Finset ℤ)) →
    (∀ d m : ℤ, 1 < d → n = d^2*m → m ∉ Rep Q₁) →
    n ∈ Rep Q₁ → n ∈ Rep Q₂

def H2 : Prop :=
  ∀ n : ℤ, 0 < n → 0 < n → Odd n → 3 ∣ n → ¬ 9 ∣ n → ¬ 29 ∣ n →
    n % 5 ∉ ({2, 3} : Finset ℤ) →
    n % 7 ∉ ({3, 5, 6} : Finset ℤ) →
    n % 17 ∉ ({3, 5, 6, 7, 10, 11, 12, 14} : Finset ℤ) →
    n % 19 ∉ ({2, 3, 8, 10, 12, 13, 14, 15, 18} : Finset ℤ) →
    n % 23 ∉ ({5, 7, 10, 11, 14, 15, 17, 19, 20, 21, 22} : Finset ℤ) →
    n % 41 ∉ ({3, 6, 7, 11, 12, 13, 14, 15, 17, 19, 22, 24, 26, 27, 28, 29, 30, 34, 35, 38} : Finset ℤ) →
    (7 ∣ n → ¬ (17 ∣ n ∨ 19 ∣ n ∨ 23 ∣ n ∨ 41 ∣ n)) →
    (19 ∣ n → n % 11 ∉ ({2, 6, 7, 8, 10} : Finset ℤ)) →
    (∀ d m : ℤ, 1 < d → n = d^2*m → m ∉ Rep Q₁) →
    n ∈ Rep Q₁ → n ∈ Rep Q₂

theorem main : H1 → H2 → OMA.R_mo_152889_R1_H2_R2.H2 := by
  intro h1 h2 n
  rcases le_or_gt n 0 with hle | hgt
  · exact h1 n hle
  · exact h2 n hgt

end OMA.R_mo_152889_R1_H2_R2_H2_R1
