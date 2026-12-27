import OMAReductions.R_oeis_a067126_R1_H2_R1

/-!
Split H1 at k = 100300.
-/

namespace OMA.R_oeis_a067126_R1_H2_R1_H1_R1

open OMA.S_oeis_a067126
open OMA.S_oeis_a067126 A067126Deficit
open OMA.S_oeis_a067126 OMA.R_oeis_a067126_R1
open OMA.S_oeis_a067126
open OMA.S_oeis_a067126
open OMA.S_oeis_a067126
open OMA.S_oeis_a067126 A067126Deficit
open OMA.S_oeis_a067126
open OMA.S_oeis_a067126 A067126Deficit
open OMA.S_oeis_a067126 A067126Gap A067126Deficit

def H1 : Prop :=
  ∀ k : ℕ, 100000 ≤ k → k ≤ 100300 → k ≤ 70500000000000 →
    (∃ r : ℕ, r.Prime ∧ k^2 < r ∧ r < k*(k+1)) ∧
    (∃ r : ℕ, r.Prime ∧ k*(k+1) < r ∧ r < (k+1)^2)

def H2 : Prop :=
  ∀ k : ℕ, 100300 < k → k ≤ 70500000000000 →
    (∃ r : ℕ, r.Prime ∧ k^2 < r ∧ r < k*(k+1)) ∧
    (∃ r : ℕ, r.Prime ∧ k*(k+1) < r ∧ r < (k+1)^2)

theorem main : H1 → H2 → OMA.R_oeis_a067126_R1_H2_R1.H1 := by
  intro h1 h2 k hn
  by_cases h : k ≤ 100300
  · exact h1 k hn h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a067126_R1_H2_R1_H1_R1
