import OMAReductions.R_oeis_a237523_R1

/-!
Scaling both summands by u multiplies the totient by u² if all prime
factors of u already divide their product. Separate indices reached
this way from strictly smaller seeds, along with the seed 16.
-/

namespace OMA.R_oeis_a237523_R1_H3_R1

def H1 : Prop :=
  (∀ k l u : ℕ, 0 < k → k < l → 0 < u →
    u.primeFactors ⊆ (k*l).primeFactors → IsSquare (Nat.totient (k*l)) →
    ∃ j, 0 < j ∧ 2*j < u*(k+l) ∧ IsSquare (Nat.totient (j*(u*(k+l)-j)))) ∧
  ∀ u : ℕ, 0 < u → u.primeFactors ⊆ ({2,3,5} : Finset ℕ) →
    ∃ j, 0 < j ∧ 2*j < 16*u ∧ IsSquare (Nat.totient (j*(16*u-j)))

def H2 : Prop :=
  ∀ n : ℕ, 5 < n → n ≠ 10 → n ≠ 15 → n ≠ 20 → n ≠ 60 → n ≠ 105 → n ≠ 16 →
    (¬ ∃ k l u : ℕ, 0 < k ∧ k < l ∧ 1 < u ∧ u.primeFactors ⊆ (k*l).primeFactors ∧
      IsSquare (Nat.totient (k*l)) ∧ n = u*(k+l)) →
    ∃ j, 0 < j ∧ 2*j < n ∧ IsSquare (Nat.totient (j*(n-j)))

theorem main : H1 → H2 → OMA.R_oeis_a237523_R1.H3 := by
  intro h1 h2 n hn h10 h15 h20 h60 h105
  by_cases h16 : n = 16
  · subst n
    simpa using h1.2 1 (by decide) (by simp)
  by_cases hs : ∃ k l u : ℕ, 0 < k ∧ k < l ∧ 1 < u ∧ u.primeFactors ⊆ (k*l).primeFactors ∧
      IsSquare (Nat.totient (k*l)) ∧ n = u*(k+l)
  · obtain ⟨k,l,u,hk,hl,hu,hsub,hq,rfl⟩ := hs
    exact h1.1 k l u hk hl (by omega) hsub hq
  · exact h2 n hn h10 h15 h20 h60 h105 h16 hs

end OMA.R_oeis_a237523_R1_H3_R1
