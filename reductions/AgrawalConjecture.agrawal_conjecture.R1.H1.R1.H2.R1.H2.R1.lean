import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R1_H1_R1_H2_R1

namespace OMA.R_AgrawalConjecture_agrawal_conjecture_R1_H1_R1_H2_R1_H2_R1

open Polynomial Finset

def H1 : Prop :=
  ∀ n p : ℕ, 21 ≤ n → n ≤ 35 → ¬ n.Prime → Odd n → 3 ≤ n.minFac →
    p.Prime → (p % 6 = 1 ∨ p % 6 = 5) → 2 ≤ n % p → n % p + 2 ≤ p →
    (p + 2) * n.minFac ≤ n →
    ∃ q k : ℕ, q.Prime ∧ 1 ≤ k ∧ q ^ k ∣ n ∧
      ¬ (X ^ p - 1 : (ZMod (q ^ k))[X]) ∣ (X - 1) ^ n - (X ^ n - 1)

def H2 : Prop :=
  ∀ n p : ℕ, 35 < n → ¬ n.Prime → Odd n → 3 ≤ n.minFac →
    p.Prime → (p % 6 = 1 ∨ p % 6 = 5) → 2 ≤ n % p → n % p + 2 ≤ p →
    (p + 2) * n.minFac ≤ n →
    ∃ q k : ℕ, q.Prime ∧ 1 ≤ k ∧ q ^ k ∣ n ∧
      ¬ (X ^ p - 1 : (ZMod (q ^ k))[X]) ∣ (X - 1) ^ n - (X ^ n - 1)

theorem main :
    H1 → H2 → OMA.R_AgrawalConjecture_agrawal_conjecture_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n p hn21 hnpr hodd hmin hp hp6 hmod1 hmod2 hle
  by_cases hn35 : n ≤ 35
  · exact h1 n p hn21 hn35 hnpr hodd hmin hp hp6 hmod1 hmod2 hle
  · exact h2 n p (by omega) hnpr hodd hmin hp hp6 hmod1 hmod2 hle

end OMA.R_AgrawalConjecture_agrawal_conjecture_R1_H1_R1_H2_R1_H2_R1
