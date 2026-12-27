import OMAReductions.R_oeis_a282318_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a282318_R1_H2_R1_H2_R1

open Real
open Real Finset
open Finset
open Finset Real
open Real Finset
open Finset Real
open Finset Real
open Finset Real
open Real
open Finset Real
open Finset Real
open Finset Real

def H1 : Prop :=
  ∀ n d a : ℕ, n ≤ 300 → 3 ≤ d → a.Coprime d → 8000000000 ≤ n →
    (100000 < d → 0.03 * Real.sqrt (d:ℝ) * (Real.log d)^3 ≤ Real.log n) →
    |(fun (n d a : ℕ) => ∑ p ∈ (Finset.range (n+1)).filter (fun p => p.Prime ∧ p ≡ a [MOD d]), Real.log p) n d a - n / (d.totient : ℝ)| < n / (160*Real.log n)

def H2 : Prop :=
  ∀ n d a : ℕ, 300 < n → 3 ≤ d → a.Coprime d → 8000000000 ≤ n →
    (100000 < d → 0.03 * Real.sqrt (d:ℝ) * (Real.log d)^3 ≤ Real.log n) →
    |(fun (n d a : ℕ) => ∑ p ∈ (Finset.range (n+1)).filter (fun p => p.Prime ∧ p ≡ a [MOD d]), Real.log p) n d a - n / (d.totient : ℝ)| < n / (160*Real.log n)

theorem main : H1 → H2 → OMA.R_oeis_a282318_R1_H2_R1.H2 := by
  intro h1 h2 n d a
  by_cases h : n ≤ 300
  · exact h1 n d a h
  · exact h2 n d a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a282318_R1_H2_R1_H2_R1
