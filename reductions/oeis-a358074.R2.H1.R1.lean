import OMAReductions.R_oeis_a358074_R2

/-!
Split H1 at i = 300.
-/

namespace OMA.R_oeis_a358074_R2_H1_R1

open OMA.S_oeis_a358074

def H1 : Prop :=
  ∀ i j k l x y z w N : ℕ, i ≤ 300 → 1 ≤ i → i < j → j < k → k < l →
    x^2 + i.factorial = N → y^2 + j.factorial = N →
    z^2 + k.factorial = N → w^2 + l.factorial = N →
    18 < j → l < 2*j → 4*N ≤ j.factorial^2 + 4 →
    ¬ (4*(x-y) ≤ j ∧ k = j+1) →
    ¬ (i.factorial ≤ (k.factorial/j.factorial-1)*(x-y)^2 ∧
      (k.factorial-j.factorial)^4 < (l.factorial-j.factorial)^3) →
    w = 0 →
    (∀ p : ℕ, p.Prime → 2*p ≤ l → 2*p+3 ≤ l) →
    ¬ (j = i+1 ∨ k = j+1) → ¬ (j-i ≤ 4 ∧ k-j ≤ 4) → l ≠ k+1 →
    False

def H2 : Prop :=
  ∀ i j k l x y z w N : ℕ, 300 < i → 1 ≤ i → i < j → j < k → k < l →
    x^2 + i.factorial = N → y^2 + j.factorial = N →
    z^2 + k.factorial = N → w^2 + l.factorial = N →
    18 < j → l < 2*j → 4*N ≤ j.factorial^2 + 4 →
    ¬ (4*(x-y) ≤ j ∧ k = j+1) →
    ¬ (i.factorial ≤ (k.factorial/j.factorial-1)*(x-y)^2 ∧
      (k.factorial-j.factorial)^4 < (l.factorial-j.factorial)^3) →
    w = 0 →
    (∀ p : ℕ, p.Prime → 2*p ≤ l → 2*p+3 ≤ l) →
    ¬ (j = i+1 ∨ k = j+1) → ¬ (j-i ≤ 4 ∧ k-j ≤ 4) → l ≠ k+1 →
    False

theorem main : H1 → H2 → OMA.R_oeis_a358074_R2.H1 := by
  intro h1 h2 i j k l x y z w N
  by_cases h : i ≤ 300
  · exact h1 i j k l x y z w N h
  · exact h2 i j k l x y z w N (Nat.lt_of_not_ge h)

end OMA.R_oeis_a358074_R2_H1_R1
