import OMAReductions.R_mo_294576_R1

/-!
# Reduction of mo-294576.R1.H2 using admissibility of `{0, 2}` and explicit primality radii for `2 ≤ n ≤ 6`

The offset pair `{0, 2}` is admissible modulo every prime `p`, so `primeTuples` immediately yields
infinitely many twin-prime bases `{a : ℕ | a.Prime ∧ (a + 2).Prime}.Infinite`. Together with explicit
primality-radius witnesses for `2 ≤ n ≤ 6`, this reduces `H2` to `n ≥ 7` and `nfpr`.
-/

namespace OMA.R_mo_294576_R1_H2_R1

open OMA.S_mo_294576

/-- Admissibility of `{0, 2}` and primality-radius witnesses for all centers `2 ≤ n ≤ 6`. -/
def H1 : Prop :=
  admissible ({0, 2} : Finset ℕ) ∧
  ∀ n : ℕ, 2 ≤ n → n ≤ 6 → ∃ r : ℕ, primalityRadius n r

/-- Deduction of `(∀ n ≥ 7, ∃ r, primalityRadius n r) ∧ nfpr` given `primeTuples` and infinite twin primes. -/
def H2 : Prop :=
  primeTuples →
  Set.Infinite {a : ℕ | Nat.Prime a ∧ Nat.Prime (a + 2)} →
  (∀ n : ℕ, 7 ≤ n → ∃ r : ℕ, primalityRadius n r) ∧ nfpr

theorem main : H1 → H2 → OMA.R_mo_294576_R1.H2 := by
  rintro ⟨hadm02, hsmall⟩ h2 hpt
  have htwins : Set.Infinite {a : ℕ | Nat.Prime a ∧ Nat.Prime (a + 2)} := by
    refine (hpt ({0, 2} : Finset ℕ) hadm02).mono ?_
    intro a ha
    exact ⟨by simpa using ha 0 (by simp), by simpa using ha 2 (by simp)⟩
  rcases h2 hpt htwins with ⟨hlarge, hnfpr⟩
  refine ⟨?_, hnfpr⟩
  intro n hn2
  by_cases hn6 : n ≤ 6
  · exact hsmall n hn2 hn6
  · exact hlarge n (by omega)

end OMA.R_mo_294576_R1_H2_R1
