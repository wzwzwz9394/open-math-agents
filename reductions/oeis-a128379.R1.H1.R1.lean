import OMAReductions.R_oeis_a128379_R1
import Mathlib

/-! Continuing the partial-sum reduction of @tarnhold.
Use the Jacobi cube identity (Euler product cubed as a series supported on
triangular numbers) and a bounded modular test on an eightfold convolution.
No tau values or nested partial sums occur in the witness problem. -/
-- Credit: @Zihanbubu

namespace OMA.R_oeis_a128379_R1_H1_R1
open Finset
open scoped Classical
noncomputable section

open OMA.S_oeis_a128379 PowerSeries

private def theta (n : ℕ) : PowerSeries ℤ :=
  ∑ t ∈ range (n+1), PowerSeries.C ((-1 : ℤ)^t * (2*(t:ℤ)+1)) * X^(t*(t+1)/2)

private def shell (m : ℕ) : ℤ := coeff m (X * theta m ^ 8)

private def smooth (f : ℕ → ℤ) (k n : ℕ) : ℤ :=
  ∑ m ∈ Icc 1 n, (Nat.multichoose k (n-m) : ℤ) * f m

private lemma advance (f : ℕ → ℤ) (k n : ℕ) :
    smooth f (k+1) (n+1) = smooth f (k+1) n + smooth f k (n+1) := by
  unfold smooth
  rw [sum_Icc_succ_top (by omega : 1 ≤ n+1), sum_Icc_succ_top (by omega : 1 ≤ n+1),
    ← add_assoc, ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun m hm => ?_
    have h := (mem_Icc.mp hm).2
    rw [show n+1-m = n-m+1 by omega, Nat.multichoose_succ_succ]
    push_cast
    ring
  · simp

private lemma collapse (k n : ℕ) (hn : 1 ≤ n) : S k n = smooth tau k n := by
  induction k generalizing n with
  | zero =>
    rw [S, smooth, sum_eq_single n]
    · simp
    · intro m hm hne
      have h := (mem_Icc.mp hm).2
      rw [show n-m = n-m-1+1 by omega]
      simp
    · simp [hn]
  | succ k ih =>
    suffices h : ∀ u : ℕ, S (k+1) u = smooth tau (k+1) u from h n
    intro u
    induction u with
    | zero => simp [S, smooth]
    | succ u ihu =>
      rw [S, sum_Icc_succ_top (by omega : 1 ≤ u+1), advance, ← ihu, ih _ (by omega), S]

/-- Coefficient version of Jacobi's identity, with the eighth power
recovering the exponent 24. -/
def H1 : Prop := ∀ m : ℕ, 1 ≤ m →
  coeff m (X * (∏ j ∈ Icc 1 m, (1-X^j)^3 : PowerSeries ℤ)^8) = shell m

/-- Small prime certificates for signed triangular shells with a single
stars-and-bars weight. -/
def H2 : Prop := ∀ k n : ℕ, 1 ≤ k → k ≤ 22 → 6 ≤ n →
  ∃ p : ℕ, p.Prime ∧ p ≤ n+31 ∧
    (∑ m ∈ Icc 1 n, (Nat.multichoose k (n-m) : ZMod p) * (shell m : ZMod p)) ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a128379_R1.H1 := by
  intro ht hw k n hl hu hn
  obtain ⟨p, _, _, hp⟩ := hw k n hl hu hn
  have eq : S k n = smooth shell k n := by
    rw [collapse k n (by omega)]
    refine sum_congr rfl fun m hm => ?_
    rw [← ht m (mem_Icc.mp hm).1, ← Finset.prod_pow]
    simp only [tau, ← pow_mul, show 3*8 = (24:ℕ) by decide]
  intro he
  rw [eq] at he
  apply hp
  simpa [smooth] using congrArg (fun z : ℤ => (z : ZMod p)) he

end
end OMA.R_oeis_a128379_R1_H1_R1

