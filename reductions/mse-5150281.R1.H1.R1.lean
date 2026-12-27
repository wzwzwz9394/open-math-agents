import OMAReductions.R_mse_5150281_R1

/-!
# Reduction of mse-5150281.R1.H1 via the modulo-30 Sophie Germain wheel and `carry_test`

Every prime `p > 7` such that `2 * p + 1` is also prime avoids `p % 3 = 1` (else `3 ∣ 2 * p + 1`)
and `p % 5 = 2` (else `5 ∣ 2 * p + 1`), locking `p % 30 ∈ {11, 23, 29}` (eliminating 5 of the 8
coprime residue classes modulo 30). Combined with `carry_test`, the quotient-and-Jacobi conditions
collapse to `|∑ value ∈ support, value ^ p| ≤ 1` on those three residue classes.
-/

namespace OMA.R_mse_5150281_R1_H1_R1

open Finset

/-- Modulo-30 wheel lock for every Sophie Germain prime `p > 7`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 < p → (2 * p + 1).Prime →
    p % 30 = 11 ∨ p % 30 = 23 ∨ p % 30 = 29

/-- Unit-bounded `p`-th power sum on the three admissible Sophie Germain classes modulo 30. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7 < p → (2 * p + 1).Prime →
    (p % 30 = 11 ∨ p % 30 = 23 ∨ p % 30 = 29) →
    ∃ support : Finset ℤ, Odd support.card ∧ support.card ≤ p ∧
      (∀ value ∈ support, 1 < |value|) ∧ |∑ value ∈ support, value ^ p| ≤ 1

theorem main : H1 → H2 → OMA.R_mse_5150281_R1.H1 := by
  intro hwheel hsol p hp _ hgt7 hsafe
  obtain ⟨support, hodd, hshort, hvalid, hsum⟩ := hsol p hp hgt7 hsafe (hwheel p hp hgt7 hsafe)
  obtain ⟨hcarry, hjac⟩ := (OMA.R_mse_5150281_R1.carry_test p hp.pos hsafe support hshort).mp hsum
  exact ⟨support, hodd, hshort, hvalid, hcarry, hjac⟩

end OMA.R_mse_5150281_R1_H1_R1
