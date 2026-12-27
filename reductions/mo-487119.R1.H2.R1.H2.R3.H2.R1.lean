import OMAReductions.R_mo_487119_R1_H2_R1_H2_R3

/-!
Split H2 at n = 300.
-/

namespace OMA.R_mo_487119_R1_H2_R1_H2_R3_H2_R1

open OMA.S_mo_487119

def H1 : Prop :=
  ∀ n q r : ℕ, n ≤ 300 → n % 2 = 1 → q.Prime → q ∣ n → n.minFac < q →
    ¬ q ≡ 1 [MOD n.minFac] → r.Prime → r ∣ n → n.minFac < r → r ≠ q →
    finalB n ≠ n

def H2 : Prop :=
  ∀ n q r : ℕ, 300 < n → n % 2 = 1 → q.Prime → q ∣ n → n.minFac < q →
    ¬ q ≡ 1 [MOD n.minFac] → r.Prime → r ∣ n → n.minFac < r → r ≠ q →
    finalB n ≠ n

theorem main : H1 → H2 → OMA.R_mo_487119_R1_H2_R1_H2_R3.H2 := by
  intro h1 h2 n q r
  by_cases h : n ≤ 300
  · exact h1 n q r h
  · exact h2 n q r (Nat.lt_of_not_ge h)

end OMA.R_mo_487119_R1_H2_R1_H2_R3_H2_R1
