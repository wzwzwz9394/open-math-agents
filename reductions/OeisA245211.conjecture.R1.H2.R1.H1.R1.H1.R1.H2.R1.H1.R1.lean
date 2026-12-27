import OMAReductions.R_OeisA245211_conjecture_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Tactic

/-! Step OeisA245211.conjecture.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1: squarefree `m` with `gcd(m, F(m)) > 1`, `63 ≤ ω(m) < 97`, `ω(m)` odd and `ω(m) + 2` not a prime power.
Here `n = m p q` is a squarefree fixed point of A245211 (`squarefree_lift`) whose count `ω(n) = ω(m) + 2` is odd,
lies in `[65, 99)` and is not a prime power, i.e. one of 65, 69, 75, 77, 85, 87, 91, 93, 95. These counts are the
statements of the merged R2 steps OeisA245211.conjecture.R2.H3.R1.H1, R2.H3.R1.H2.R1.H1,
R2.H3.R1.H2.R1.H2.R1.H2.R1.H2 and R2.H3.R1.H2.R1.H2.R1.H2.R1.H1; they are split in three (65/69/77, 75, 85 to 95)
so that each proof stays well inside the checker's time limit. -/

namespace OMA.R_OeisA245211_conjecture_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-- Squarefree fixed points with 65, 69 or 77 prime factors. -/
def H1 : Prop := ∀ n : ℕ, Squarefree n →
  (n.primeFactors.card = 65 ∨ n.primeFactors.card = 69 ∨ n.primeFactors.card = 77) → OeisA245211.a n ≠ n

/-- Squarefree fixed points with 75 prime factors. -/
def H2 : Prop := ∀ n : ℕ, Squarefree n → n.primeFactors.card = 75 → OeisA245211.a n ≠ n

/-- Squarefree fixed points with an odd count in `[85, 99)` that is not a prime power. -/
def H3 : Prop := ∀ n : ℕ, Squarefree n → 85 ≤ n.primeFactors.card → n.primeFactors.card < 99 →
  Odd n.primeFactors.card →
  (∀ s k : ℕ, s.Prime → 0 < k → n.primeFactors.card ≠ s ^ k) → OeisA245211.a n ≠ n

theorem main : H1 → H2 → H3 → OMA.R_OeisA245211_conjecture_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro g1 g2 g3
  intro m p q K F h0 h8 hω hsq h3 hrm hp hq hmp hmq hpq hpgt hqgt heven hncop ho hpp h63 hfam heq
  obtain ⟨hsqn, ha, hcn⟩ := OMA.R_OeisA245211_conjecture_R1_H2_R1_H1_R1_H1_R1.squarefree_lift m p q hsq hp hq hmp hmq hpq heq
  have hodd : Odd (m * p * q).primeFactors.card := by rw [hcn]; exact ho.add_even (by decide)
  have hpow : ∀ s k : ℕ, s.Prime → 0 < k → (m * p * q).primeFactors.card ≠ s ^ k := by rw [hcn]; exact hpp
  by_cases h85 : 85 ≤ (m * p * q).primeFactors.card
  · exact g3 _ hsqn h85 (by omega) hodd hpow ha
  · have h67 : (m * p * q).primeFactors.card ≠ 67 := by simpa using hpow 67 1 (by norm_num) one_pos
    have h71 : (m * p * q).primeFactors.card ≠ 71 := by simpa using hpow 71 1 (by norm_num) one_pos
    have h73 : (m * p * q).primeFactors.card ≠ 73 := by simpa using hpow 73 1 (by norm_num) one_pos
    have h79 : (m * p * q).primeFactors.card ≠ 79 := by simpa using hpow 79 1 (by norm_num) one_pos
    have h81 : (m * p * q).primeFactors.card ≠ 81 := by simpa using hpow 3 4 (by norm_num) (by norm_num)
    have h83 : (m * p * q).primeFactors.card ≠ 83 := by simpa using hpow 83 1 (by norm_num) one_pos
    obtain ⟨k, hk⟩ := hodd
    have hc : (m * p * q).primeFactors.card = 65 ∨ (m * p * q).primeFactors.card = 69 ∨
        (m * p * q).primeFactors.card = 75 ∨ (m * p * q).primeFactors.card = 77 := by omega
    rcases hc with h | h | h | h
    · exact g1 _ hsqn (Or.inl h) ha
    · exact g1 _ hsqn (Or.inr (Or.inl h)) ha
    · exact g2 _ hsqn h ha
    · exact g1 _ hsqn (Or.inr (Or.inr h)) ha

end OMA.R_OeisA245211_conjecture_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
