import OMAReductions.R_oeis_a386703_R1_H3_R1

/-!
Split H3 at n = 300.
-/

namespace OMA.R_oeis_a386703_R1_H3_R1_H3_R1

open PowerSeries PowerSeries.WithPiTopology Finset OMA.S_oeis_a386703
open Filter Finset PowerSeries PowerSeries.WithPiTopology
open OMA.S_oeis_a386703
open scoped BigOperators Topology
open OMA.S_oeis_a386703 Finset
open scoped Classical
open OMA.S_oeis_a386703 Finset
open scoped Classical
open OMA.S_oeis_a386703
open Finset
open scoped BigOperators
open Finset PowerSeries
open Finset PowerSeries OMA.S_oeis_a386703
open OMA.S_oeis_a386703
open OMA.S_oeis_a386703
open OMA.S_oeis_a386703

def H1 : Prop :=
  ∀ n l s : ℕ, n ≤ 300 → 4096 < n → l.Prime → l % 24 = 1 → 24*n+1 = l*s^2 →
    (24*n+1).factorization l % 4 = 1 →
    (∃ u j : ℕ, 0 < j ∧ 24*n+1 = u^2+24*j^2) → Odd (p n) → q n % 4 = 2 →
    ¬ (q n/2) ∣ ((p n-1)/2)

def H2 : Prop :=
  ∀ n l s : ℕ, 300 < n → 4096 < n → l.Prime → l % 24 = 1 → 24*n+1 = l*s^2 →
    (24*n+1).factorization l % 4 = 1 →
    (∃ u j : ℕ, 0 < j ∧ 24*n+1 = u^2+24*j^2) → Odd (p n) → q n % 4 = 2 →
    ¬ (q n/2) ∣ ((p n-1)/2)

theorem main : H1 → H2 → OMA.R_oeis_a386703_R1_H3_R1.H3 := by
  intro h1 h2 n l s
  by_cases h : n ≤ 300
  · exact h1 n l s h
  · exact h2 n l s (Nat.lt_of_not_ge h)

end OMA.R_oeis_a386703_R1_H3_R1_H3_R1
