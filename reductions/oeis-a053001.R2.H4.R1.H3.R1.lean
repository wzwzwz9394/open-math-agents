import OMAReductions.R_oeis_a053001_R2_H4_R1

/-!
Split H3 at z = 0.
-/

namespace OMA.R_oeis_a053001_R2_H4_R1_H3_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction
open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction ArithmeticFunction.zeta
open ZMod Complex
open scoped ComplexConjugate
open ZMod in
open ZMod in

def H1 : Prop :=
  ∀ z : ℝ, z ≤ 0 → 687 ≤ z →
    (-(1/12:ℝ) ≤ (∑ d ∈ Icc 1 ⌊z⌋₊, (moebius d:ℝ)/d)*Real.log z) ∧
    (1249/1250 ≤ ∑ d ∈ Icc 1 ⌊z⌋₊, (moebius d:ℝ)/d*(Real.log z-Real.log d))

def H2 : Prop :=
  ∀ z : ℝ, 0 < z → 687 ≤ z →
    (-(1/12:ℝ) ≤ (∑ d ∈ Icc 1 ⌊z⌋₊, (moebius d:ℝ)/d)*Real.log z) ∧
    (1249/1250 ≤ ∑ d ∈ Icc 1 ⌊z⌋₊, (moebius d:ℝ)/d*(Real.log z-Real.log d))

theorem main : H1 → H2 → OMA.R_oeis_a053001_R2_H4_R1.H3 := by
  intro h1 h2 z
  rcases le_or_gt z 0 with hle | hgt
  · exact h1 z hle
  · exact h2 z hgt

end OMA.R_oeis_a053001_R2_H4_R1_H3_R1
