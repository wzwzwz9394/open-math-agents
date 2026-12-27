import OMAReductions.R_oeis_a251239_R2

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a251239_R2_H2_R1

open S_oeis_a251239
open OMA.S_oeis_a251239
open OMA.Yellowstone

def H1 : Prop :=
  ∀ n p x : ℕ, n ≤ 300 → p.Prime → 11 ≤ p → first p = n + 4 →
    (Y (n + 2)).minFac ≠ 2 → x < p → (Y (n + 2)).minFac ∣ x →
      x ∈ rowList (n + 2) ∨ ¬ (Y (n + 5)).Coprime x

def H2 : Prop :=
  ∀ n p x : ℕ, 300 < n → p.Prime → 11 ≤ p → first p = n + 4 →
    (Y (n + 2)).minFac ≠ 2 → x < p → (Y (n + 2)).minFac ∣ x →
      x ∈ rowList (n + 2) ∨ ¬ (Y (n + 5)).Coprime x

theorem main : H1 → H2 → OMA.R_oeis_a251239_R2.H2 := by
  intro h1 h2 n p x
  by_cases h : n ≤ 300
  · exact h1 n p x h
  · exact h2 n p x (Nat.lt_of_not_ge h)

end OMA.R_oeis_a251239_R2_H2_R1
