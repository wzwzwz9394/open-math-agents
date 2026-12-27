import OMAReductions.R_oeis_a359337_R1_H1_R1_H2_R1

-- Reduction oeis-a359337.R1.H1.R1.H2.R1.H2.R1 of step oeis-a359337.R1.H1.R1.H2.R1.H2
-- Credit: @Pampasgras

/-!
A359337, the tie step for the rows from 1498 on, split again by the size of the row.

`H1` is the step for the rows `1498 ≤ m < 1804`: a finite statement about explicit integer
polynomials, which an exact computation can settle. Together with the proved rows below 1498
and the two proved steps (adjacent parity maxima, curvature at live positions) it gives the
conjecture for every `n ≤ 1806`.
`H2` is the same statement for the rows `m ≥ 1804`.
-/

namespace OMA.R_oeis_a359337_R1_H1_R1_H2_R1_H2_R1
open Polynomial

/-- The tie step for the rows from 1498 to 1804 (exclusive). -/
def H1 : Prop :=
  ∀ m : ℕ, 1498 ≤ m → m < 1804 →
    let u : ℕ[X] := ∏ k ∈ Finset.range m,
      ∑ i ∈ Finset.range (k+3), (X : ℕ[X]) ^ Nat.nth Nat.Prime i
    let c := u * (∑ i ∈ Finset.range (m+2), (X : ℕ[X]) ^ Nat.nth Nat.Prime i)
    let f := fun (s j : ℕ) => c.coeff j + (u * X^s).coeff j
    let live := fun j => ∀ i : ℕ, i % 2 = j % 2 → ∃ s : ℕ, f s i ≤ f s j
    ∀ j : ℕ, live j → live (j+2) →
      ∀ q : ℕ, Nat.Prime q → Nat.nth Nat.Prime (m+1) < q →
        c.coeff j + (u * X^q).coeff j = c.coeff (j+2) + (u * X^q).coeff (j+2) →
          ∃ r : ℕ, Nat.Prime r ∧ Nat.nth Nat.Prime (m+1) < r ∧ r < q

/-- The tie step for the rows from 1804 on. -/
def H2 : Prop :=
  ∀ m : ℕ, 1804 ≤ m →
    let u : ℕ[X] := ∏ k ∈ Finset.range m,
      ∑ i ∈ Finset.range (k+3), (X : ℕ[X]) ^ Nat.nth Nat.Prime i
    let c := u * (∑ i ∈ Finset.range (m+2), (X : ℕ[X]) ^ Nat.nth Nat.Prime i)
    let f := fun (s j : ℕ) => c.coeff j + (u * X^s).coeff j
    let live := fun j => ∀ i : ℕ, i % 2 = j % 2 → ∃ s : ℕ, f s i ≤ f s j
    ∀ j : ℕ, live j → live (j+2) →
      ∀ q : ℕ, Nat.Prime q → Nat.nth Nat.Prime (m+1) < q →
        c.coeff j + (u * X^q).coeff j = c.coeff (j+2) + (u * X^q).coeff (j+2) →
          ∃ r : ℕ, Nat.Prime r ∧ Nat.nth Nat.Prime (m+1) < r ∧ r < q

theorem main : H1 → H2 → OMA.R_oeis_a359337_R1_H1_R1_H2_R1.H2 := by
  intro small large m hm
  rcases lt_or_ge m 1804 with h | h
  · exact small m hm h
  · exact large m h

end OMA.R_oeis_a359337_R1_H1_R1_H2_R1_H2_R1
