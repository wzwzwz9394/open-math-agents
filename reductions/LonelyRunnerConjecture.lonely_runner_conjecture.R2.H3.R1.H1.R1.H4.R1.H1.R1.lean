import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R1

/-!
Split H1 at m = 300.
-/

namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R1_H1_R1

def H1 : Prop :=
  ∀ m a b c d e : ℕ, m ≤ 300 → 0 < m → m ≤ 1017 →
    0 < a → 0 < b → 0 < c → 0 < d → 0 < e → a ≤ 1023 → b ≤ 1023 → c ≤ 1023 → d ≤ 1023 → e ≤ 1023 →
    ∃ p q : ℕ, 0 < q ∧ ∀ v ∈ List.range' m 13 ++ [a,b,c,d,e],
      q ≤ 19 * ((p*v) % q) ∧ 19 * ((p*v) % q) ≤ 18*q

def H2 : Prop :=
  ∀ m a b c d e : ℕ, 300 < m → 0 < m → m ≤ 1017 →
    0 < a → 0 < b → 0 < c → 0 < d → 0 < e → a ≤ 1023 → b ≤ 1023 → c ≤ 1023 → d ≤ 1023 → e ≤ 1023 →
    ∃ p q : ℕ, 0 < q ∧ ∀ v ∈ List.range' m 13 ++ [a,b,c,d,e],
      q ≤ 19 * ((p*v) % q) ∧ 19 * ((p*v) % q) ≤ 18*q

theorem main : H1 → H2 → OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R1.H1 := by
  intro h1 h2 m a b c d e
  by_cases h : m ≤ 300
  · exact h1 m a b c d e h
  · exact h2 m a b c d e (Nat.lt_of_not_ge h)

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R1_H1_R1
