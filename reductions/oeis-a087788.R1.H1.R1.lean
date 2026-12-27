import OMAReductions.R_oeis_a087788_R1

/-!
Split H1 at a = 300.
-/

namespace OMA.R_oeis_a087788_R1_H1_R1

open Finset OMA.S_oeis_a087788
open Filter
open scoped Classical
open Asymptotics in

def H1 : Prop :=
  ∀ a b c : ℕ, a ≤ 300 → 0 < a → a < b → b < c → a.Coprime b → a.Coprime c → b.Coprime c →
    ∃ L : ℝ, (a = 1 → b = 2 → c = 3 → 0 < L) ∧
    Tendsto (fun X : ℕ =>
      (↑((Icc 1 X).filter fun g => a*b*c < g ∧ g^3*(a*b*c) ≤ X ∧
        a ∣ g*(b*c)+(b+c) ∧ b ∣ g*(a*c)+(a+c) ∧ c ∣ g*(a*b)+(a+b) ∧
        (g*a+1).Prime ∧ (g*b+1).Prime ∧ (g*c+1).Prime).card : ℝ) *
        (Real.log X ^ 3 / (X:ℝ)^(1/3:ℝ))) atTop (nhds L)

def H2 : Prop :=
  ∀ a b c : ℕ, 300 < a → 0 < a → a < b → b < c → a.Coprime b → a.Coprime c → b.Coprime c →
    ∃ L : ℝ, (a = 1 → b = 2 → c = 3 → 0 < L) ∧
    Tendsto (fun X : ℕ =>
      (↑((Icc 1 X).filter fun g => a*b*c < g ∧ g^3*(a*b*c) ≤ X ∧
        a ∣ g*(b*c)+(b+c) ∧ b ∣ g*(a*c)+(a+c) ∧ c ∣ g*(a*b)+(a+b) ∧
        (g*a+1).Prime ∧ (g*b+1).Prime ∧ (g*c+1).Prime).card : ℝ) *
        (Real.log X ^ 3 / (X:ℝ)^(1/3:ℝ))) atTop (nhds L)

theorem main : H1 → H2 → OMA.R_oeis_a087788_R1.H1 := by
  intro h1 h2 a b c
  by_cases h : a ≤ 300
  · exact h1 a b c h
  · exact h2 a b c (Nat.lt_of_not_ge h)

end OMA.R_oeis_a087788_R1_H1_R1
