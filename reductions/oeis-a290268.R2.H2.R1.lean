import OMAReductions.R_oeis_a290268_R2

/-!
Split H2 at D = 300.
-/

namespace OMA.R_oeis_a290268_R2_H2_R1

open Polynomial Finset OMA.S_oeis_a290268
open scoped fwdDiff
open Finset
open OMA.S_oeis_a290268 Finset
open OMA.S_oeis_a290268
open PowerSeries in
open PowerSeries in
open Polynomial Finset OMA.S_oeis_a290268
open scoped fwdDiff
open OMA.R_oeis_a290268_R2.Prior

def H1 : Prop :=
  ∀ D k q : ℕ, D ≤ 300 → 3 ≤ D → 0 < k → 1 ≤ q → (q ≠ 2*D ∨ Odd (k+D)) →
    (fwdDiff (2:ℚ))^[k] (fun z : ℚ =>
      (∏ i ∈ range (2*k+(2*D+q+1)), (C z + X - C (i:ℚ) : Polynomial ℚ)).coeff D)
      (2*(D:ℚ)) ≠ 0

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in

def H2 : Prop :=
  ∀ D k q : ℕ, 300 < D → 3 ≤ D → 0 < k → 1 ≤ q → (q ≠ 2*D ∨ Odd (k+D)) →
    (fwdDiff (2:ℚ))^[k] (fun z : ℚ =>
      (∏ i ∈ range (2*k+(2*D+q+1)), (C z + X - C (i:ℚ) : Polynomial ℚ)).coeff D)
      (2*(D:ℚ)) ≠ 0

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in

theorem main : H1 → H2 → OMA.R_oeis_a290268_R2.H2 := by
  intro h1 h2 D k q
  by_cases h : D ≤ 300
  · exact h1 D k q h
  · exact h2 D k q (Nat.lt_of_not_ge h)

end OMA.R_oeis_a290268_R2_H2_R1
