import OMAReductions.R_mo_152889_R1_H1_R1

/-!
Split H1 at n = 0.
-/

namespace OMA.R_mo_152889_R1_H1_R1_H1_R1

open OMA.S_mo_152889

def H1 : Prop :=
  ∀ n : ℤ, n ≤ 0 → 0 < n → Odd n → n % 3 = 1 → ¬ 29 ∣ n →
    (n % 5 ∉ ({2, 3} : Finset ℤ) ∨
     n % 17 ∉ ({3, 5, 6, 7, 10, 11, 12, 14} : Finset ℤ)) →
    (∀ d m : ℤ, 1 < d → n = d^2*m → m ∉ Rep Q₂) →
    n ∈ Rep Q₂ → n ∈ Rep Q₁

def H2 : Prop :=
  ∀ n : ℤ, 0 < n → 0 < n → Odd n → n % 3 = 1 → ¬ 29 ∣ n →
    (n % 5 ∉ ({2, 3} : Finset ℤ) ∨
     n % 17 ∉ ({3, 5, 6, 7, 10, 11, 12, 14} : Finset ℤ)) →
    (∀ d m : ℤ, 1 < d → n = d^2*m → m ∉ Rep Q₂) →
    n ∈ Rep Q₂ → n ∈ Rep Q₁

theorem main : H1 → H2 → OMA.R_mo_152889_R1_H1_R1.H1 := by
  intro h1 h2 n
  rcases le_or_gt n 0 with hle | hgt
  · exact h1 n hle
  · exact h2 n hgt

end OMA.R_mo_152889_R1_H1_R1_H1_R1
