import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-!
Split H3 at n = 302.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1

open Polynomial MeasureTheory Filter Metric Set
open scoped ENNReal
open Polynomial MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open Polynomial MeasureTheory Set Filter Topology Real

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 302 → ∃ q : ℂ[X], q.Monic ∧ q.natDegree = n ∧ q.coeff (n-1) = 0 ∧
    (∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z‖ = 1) ∧
    ∀ p : ℂ[X], p.Monic → p.natDegree = n →
      Erdos114.lemniscateLength p ≤ Erdos114.lemniscateLength q

def H2 : Prop :=
  ∀ n : ℕ, 302 < n → ∃ q : ℂ[X], q.Monic ∧ q.natDegree = n ∧ q.coeff (n-1) = 0 ∧
    (∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z‖ = 1) ∧
    ∀ p : ℂ[X], p.Monic → p.natDegree = n →
      Erdos114.lemniscateLength p ≤ Erdos114.lemniscateLength q

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 302
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
