import OMAReductions.R_mo_315770_R3_H2_R1

/-!
Split H1 at q = 300.
-/

namespace OMA.R_mo_315770_R3_H2_R1_H1_R1

open OMA.R_mo_315770_R3

def H1 : Prop :=
  ∀ q e p : ℕ, q ≤ 300 → q.Prime → 4 ≤ e → p.Prime → q ≤ p →
    p*q^e+1 ∣ Nat.lcm ((q^e).divisors.lcm fun d => d+1)
      (((q^e).divisors.erase 1).lcm fun d => d-1) →
    ∃ i < e, ¬ p*q^i+1 ∣ Nat.lcm ((q^e).divisors.lcm fun s => s+1)
      (((q^e).divisors.erase (q^i)).lcm fun s => Nat.dist (q^i) s / Nat.gcd (q^i) (Nat.dist (q^i) s))

def H2 : Prop :=
  ∀ q e p : ℕ, 300 < q → q.Prime → 4 ≤ e → p.Prime → q ≤ p →
    p*q^e+1 ∣ Nat.lcm ((q^e).divisors.lcm fun d => d+1)
      (((q^e).divisors.erase 1).lcm fun d => d-1) →
    ∃ i < e, ¬ p*q^i+1 ∣ Nat.lcm ((q^e).divisors.lcm fun s => s+1)
      (((q^e).divisors.erase (q^i)).lcm fun s => Nat.dist (q^i) s / Nat.gcd (q^i) (Nat.dist (q^i) s))

theorem main : H1 → H2 → OMA.R_mo_315770_R3_H2_R1.H1 := by
  intro h1 h2 q e p
  by_cases h : q ≤ 300
  · exact h1 q e p h
  · exact h2 q e p (Nat.lt_of_not_ge h)

end OMA.R_mo_315770_R3_H2_R1_H1_R1
