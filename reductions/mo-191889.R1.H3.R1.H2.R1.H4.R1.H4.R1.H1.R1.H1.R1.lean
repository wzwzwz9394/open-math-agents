import OMAReductions.R_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Split the cofactor range 2329 to 3216 into two halves.

Each half asks: for a cofactor k in the range with every prime of k
congruent to 1 mod 8, no coprime x, y give x ^ 4 + y ^ 4 = b ^ 3 * k ^ 2
below the cut. The four-prime structure of b is dropped; the grid sieve
for a fixed cofactor works for every b up to the census cap.
-/

namespace OMA.R_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1

/-- Cofactors 2329 through 2713. -/
def H1 : Prop :=
  ∀ b k x y : ℕ, 2329 ≤ k → k ≤ 2713 → (∀ p ∈ k.primeFactors, p % 8 = 1) → x.Coprime y →
    x ^ 4 + y ^ 4 = b ^ 3 * k ^ 2 → b ^ 3 * k ^ 2 < 3088257489493360278725196965477359217 → False

/-- Cofactors 2714 through 3216. -/
def H2 : Prop :=
  ∀ b k x y : ℕ, 2714 ≤ k → k ≤ 3216 → (∀ p ∈ k.primeFactors, p % 8 = 1) → x.Coprime y →
    x ^ 4 + y ^ 4 = b ^ 3 * k ^ 2 → b ^ 3 * k ^ 2 < 3088257489493360278725196965477359217 → False

theorem main : H1 → H2 → OMA.R_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1.H1 := by
  intro h1 h2 b k x y _ _ _ _ _ _ _ klo khi kpr _ _ _ _ _ hc he cut
  by_cases hk : k ≤ 2713
  · exact h1 b k x y klo hk kpr hc he cut
  · exact h2 b k x y (by omega) khi kpr hc he cut

end OMA.R_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1
