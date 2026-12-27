import OMAReductions.R_oeis_a088249_R1

namespace OMA.R_oeis_a088249_R1_H2_R1

open OMA.S_oeis_a088249

/-- Verifies palindromic prime prefixes across the first twelve prime indices `1 ≤ n ≤ 12` (`p₁ = 2` through `p₁₂ = 37`). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 12 → n ≠ 1 → n ≠ 3 →
    msd10 (nthPrime n) ∉ ({2, 4, 5, 6, 8} : Finset ℕ) →
      ∃ p : ℕ, IsPalindromicPrimeStartingWith (nthPrime n) p

/-- Remaining open prime indices `12 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 12 < n →
    msd10 (nthPrime n) ∉ ({2, 4, 5, 6, 8} : Finset ℕ) →
      ∃ p : ℕ, IsPalindromicPrimeStartingWith (nthPrime n) p

theorem main : H1 → H2 → OMA.R_oeis_a088249_R1.H2 := by
  intro h1 h2 n hn hn1 hn3 hmsd
  by_cases hle : n ≤ 12
  · exact h1 n hn hle hn1 hn3 hmsd
  · exact h2 n (by omega) hmsd

end OMA.R_oeis_a088249_R1_H2_R1
