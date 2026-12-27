import OMAReductions.R_erdos_271_R3

/-!
Split H1 at n = 300.
-/

namespace OMA.R_erdos_271_R3_H1_R1

open Filter Asymptotics
open OMA.S_erdos_271

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (a : ℕ → ℕ), 3 ≤ n → IsStanleySeq n a →
    (fun k : ℕ => (a k : ℝ)) =O[atTop] fun k : ℕ => (k : ℝ) ^ 2 / Real.log k

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (a : ℕ → ℕ), 3 ≤ n → IsStanleySeq n a →
    (fun k : ℕ => (a k : ℝ)) =O[atTop] fun k : ℕ => (k : ℝ) ^ 2 / Real.log k

theorem main : H1 → H2 → OMA.R_erdos_271_R3.H1 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_erdos_271_R3_H1_R1
