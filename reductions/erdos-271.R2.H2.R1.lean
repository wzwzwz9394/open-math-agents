import OMAReductions.R_erdos_271_R2

/-!
Split H2 at n = 300.
-/

namespace OMA.R_erdos_271_R2_H2_R1

open Filter Asymptotics
open OMA.S_erdos_271

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (a : ℕ → ℕ), IsStanleySeq n a → 2 ≤ n →
    ¬ ((fun k : ℕ => (a k : ℝ)) =Θ[atTop] fun k : ℕ => (k : ℝ) ^ Real.logb 2 3) →
    (fun k : ℕ => (k : ℝ) ^ 2 / Real.log k) =O[atTop] fun k : ℕ => (a k : ℝ)

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (a : ℕ → ℕ), IsStanleySeq n a → 2 ≤ n →
    ¬ ((fun k : ℕ => (a k : ℝ)) =Θ[atTop] fun k : ℕ => (k : ℝ) ^ Real.logb 2 3) →
    (fun k : ℕ => (k : ℝ) ^ 2 / Real.log k) =O[atTop] fun k : ℕ => (a k : ℝ)

theorem main : H1 → H2 → OMA.R_erdos_271_R2.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_erdos_271_R2_H2_R1
