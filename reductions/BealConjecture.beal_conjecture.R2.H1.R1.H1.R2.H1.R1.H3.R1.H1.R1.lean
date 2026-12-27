import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H1_R1_H3_R1

/-!
Split H1 at u = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H1_R1_H3_R1_H1_R1

def H1 : Prop :=
  ∀ u c e z x y : ℕ, u ≤ 300 → 3 ≤ u → 82 ≤ c → e.Prime → Odd e → z.Prime → Odd z → z < e → 5 ≤ e → u.Coprime c →
    z ∣ u → 0 < x → 2 * z + 1 ≤ y → Odd y → ¬ z ∣ y → x.Coprime y →
    z * x * y = u → z ^ (e - 1) + 1 ≤ c → c - 1 = z ^ (e - 1) * x ^ e →
    (∑ k ∈ Finset.range z, c ^ k) = z * y ^ e →
    (∀ r : ℕ, r.Prime → r ∣ y → r % (2 * z) = 1) →
    ((2 ∣ u ∧ Odd c) ∨ (Odd u ∧ 2 ∣ c)) →
    (2 ∣ u → 2 ^ e * z ^ (e - 1) ∣ c - 1 ∧ c % 16 = 1) →
    (2 ∣ c → u % 8 = 7 ∧ (5 ≤ z → u % 16 = 15)) →
    1 + u ^ e ≠ c ^ z

def H2 : Prop :=
  ∀ u c e z x y : ℕ, 300 < u → 3 ≤ u → 82 ≤ c → e.Prime → Odd e → z.Prime → Odd z → z < e → 5 ≤ e → u.Coprime c →
    z ∣ u → 0 < x → 2 * z + 1 ≤ y → Odd y → ¬ z ∣ y → x.Coprime y →
    z * x * y = u → z ^ (e - 1) + 1 ≤ c → c - 1 = z ^ (e - 1) * x ^ e →
    (∑ k ∈ Finset.range z, c ^ k) = z * y ^ e →
    (∀ r : ℕ, r.Prime → r ∣ y → r % (2 * z) = 1) →
    ((2 ∣ u ∧ Odd c) ∨ (Odd u ∧ 2 ∣ c)) →
    (2 ∣ u → 2 ^ e * z ^ (e - 1) ∣ c - 1 ∧ c % 16 = 1) →
    (2 ∣ c → u % 8 = 7 ∧ (5 ≤ z → u % 16 = 15)) →
    1 + u ^ e ≠ c ^ z

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H1_R1_H3_R1.H1 := by
  intro h1 h2 u c e z x y
  by_cases h : u ≤ 300
  · exact h1 u c e z x y h
  · exact h2 u c e z x y (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H1_R1_H3_R1_H1_R1
