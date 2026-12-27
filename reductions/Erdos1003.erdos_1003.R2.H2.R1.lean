import OMAReductions.R_Erdos1003_erdos_1003_R2

namespace OMA.R_Erdos1003_erdos_1003_R2_H2_R1

open scoped Nat

/- Write φ a = g*x and φ b = g*y in lowest terms. Appending primes
1 + y*t and 1 + x*t balances the two totients. The determinant a*y - b*x
then fixes t by division of b - a - 1. For example a = 4, b = 15 gives
x = 1, y = 4, determinant 1 and t = 10, hence primes 41 and 11. -/

/-- The open prime-pair search on cofactors. Each pair with positive
determinant gives at most one candidate multiplier. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ a b g x y d t : ℕ,
    N < a ∧ φ a = g * x ∧ φ b = g * y ∧ Nat.Coprime x y ∧
    0 < d ∧ a * y = b * x + d ∧ b = a + 1 + d * t ∧
    (y * t + 1).Prime ∧ (x * t + 1).Prime ∧
    Nat.Coprime a (y * t + 1) ∧ Nat.Coprime b (x * t + 1)

/-- Cross-multiplying the reduced totients gives a common totient
after adjoining the two fresh prime factors. -/
def H2 : Prop :=
  ∀ a b g x y t : ℕ, φ a = g * x → φ b = g * y →
    (y * t + 1).Prime → (x * t + 1).Prime →
    Nat.Coprime a (y * t + 1) → Nat.Coprime b (x * t + 1) →
    φ (a * (y * t + 1)) = φ (b * (x * t + 1))

theorem balance : H2 := by
  intro a b g x y t ha hb hp hq hpa hqb
  rw [Nat.totient_mul hpa, Nat.totient_mul hqb, Nat.totient_prime hp,
    Nat.totient_prime hq, ha, hb, Nat.add_sub_cancel, Nat.add_sub_cancel]
  ring

theorem main : H1 → H2 → OMA.R_Erdos1003_erdos_1003_R2.H2 := by
  intro search equalize n _
  obtain ⟨a, b, g, x, y, d, t, hn, ha, hb, _, _, hd, ht, hp, hq, hpa, hqb⟩ :=
    search n
  have step : a * (y * t + 1) + 1 = b * (x * t + 1) := by
    calc
      _ = a * y * t + a + 1 := by ring
      _ = b * x * t + (a + 1 + d * t) := by rw [hd]; ring
      _ = b * (x * t + 1) := by rw [← ht]; ring
  refine ⟨a * (y * t + 1), ?_, ?_⟩
  · rw [Nat.mul_add, Nat.mul_one]
    omega
  · rw [step]
    exact equalize a b g x y t ha hb hp hq hpa hqb

end OMA.R_Erdos1003_erdos_1003_R2_H2_R1
