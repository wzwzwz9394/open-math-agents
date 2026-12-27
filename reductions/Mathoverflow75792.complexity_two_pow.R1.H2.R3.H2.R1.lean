import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R1_H2_R3

/-!
Split H2 at n = 300.
-/

namespace OMA.R_Mathoverflow75792_complexity_two_pow_R1_H2_R3_H2_R1

open Mathoverflow75792

def H1 : Prop :=
  ∀ n x u v a b c : ℕ, n ≤ 300 → 3 ≤ n → 2 ≤ x → 2 ≤ u → u ≤ v →
    x + u*v = 2^n → 2*x < u*v → (x*(u*v))^3 ≤ 3^(2*n-1) →
    Reachable x a → Reachable u b → Reachable v c → 2*n ≤ a+b+c

-- The cubic bound follows the proof in the accepted H2.R1.H1 and
-- complexity_three_pow files of this project.

def H2 : Prop :=
  ∀ n x u v a b c : ℕ, 300 < n → 3 ≤ n → 2 ≤ x → 2 ≤ u → u ≤ v →
    x + u*v = 2^n → 2*x < u*v → (x*(u*v))^3 ≤ 3^(2*n-1) →
    Reachable x a → Reachable u b → Reachable v c → 2*n ≤ a+b+c

-- The cubic bound follows the proof in the accepted H2.R1.H1 and
-- complexity_three_pow files of this project.

theorem main : H1 → H2 → OMA.R_Mathoverflow75792_complexity_two_pow_R1_H2_R3.H2 := by
  intro h1 h2 n x u v a b c
  by_cases h : n ≤ 300
  · exact h1 n x u v a b c h
  · exact h2 n x u v a b c (Nat.lt_of_not_ge h)

end OMA.R_Mathoverflow75792_complexity_two_pow_R1_H2_R3_H2_R1
