import OMAReductions.R_Erdos1073_erdos_1073_R1_H2_R1

/-!
Split H2 at s = 0.
-/

namespace OMA.R_Erdos1073_erdos_1073_R1_H2_R1_H2_R1

open Filter Asymptotics
open scoped Topology BigOperators
open scoped BigOperators
open Filter Asymptotics
open scoped Topology BigOperators
open Finset
open scoped BigOperators
open scoped BigOperators
open Filter Asymptotics
open scoped Topology BigOperators

def H1 : Prop :=
  ∀ s : ℝ, s ≤ 0 → 0 < s →
    Summable (fun u : {u : ℕ |
      (∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ u = p*q*r) ∧
        ∃ n : ℕ, u ∣ n.factorial + 1} => (u.val : ℝ) ^ (-s))

def H2 : Prop :=
  ∀ s : ℝ, 0 < s → 0 < s →
    Summable (fun u : {u : ℕ |
      (∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ u = p*q*r) ∧
        ∃ n : ℕ, u ∣ n.factorial + 1} => (u.val : ℝ) ^ (-s))

theorem main : H1 → H2 → OMA.R_Erdos1073_erdos_1073_R1_H2_R1.H2 := by
  intro h1 h2 s
  rcases le_or_gt s 0 with hle | hgt
  · exact h1 s hle
  · exact h2 s hgt

end OMA.R_Erdos1073_erdos_1073_R1_H2_R1_H2_R1
