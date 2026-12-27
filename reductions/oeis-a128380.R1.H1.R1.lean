import OMAReductions.R_oeis_a128380_R1
import Mathlib

/-! Short binomial transforms, following @tarnhold.
Inputs: Niebur, A formula for Ramanujan's tau-function (1975),
and Ramanujan's congruence mod 691. Only a doubly sieved locus
needs an off-diagonal convolution certificate. -/
-- Credit: @Zihanbubu

namespace OMA.R_oeis_a128380_R1_H1_R1
open Finset
open scoped Classical
noncomputable section

open OMA.S_oeis_a128380

private def sig (r n : ℕ) : ℤ := ∑ d ∈ n.divisors, (d : ℤ)^r
private def diag (n : ℕ) : ℤ := (n : ℤ)^4 * sig 1 n
private def off (n : ℕ) : ℤ :=
  ∑ m ∈ Ico 1 n, (35 * (m : ℤ)^4 - 52 * (m : ℤ)^3 * n + 18 * (m : ℤ)^2 * (n : ℤ)^2) *
    sig 1 m * sig 1 (n-m)

private def bin (k n : ℕ) (f : ℕ → ℤ) : ℤ :=
  ∑ j ∈ range (k+1), (k.choose j : ℤ) * (if j < n then f (n-j) else 0)

private lemma linear (k n : ℕ) (f g h : ℕ → ℤ) (a : ℤ)
    (hf : ∀ t, 0 < t → f t = g t - a * h t) :
    bin k n f = bin k n g - a * bin k n h := by
  unfold bin
  rw [Finset.mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j < n
  · simp only [if_pos hj, hf _ (Nat.sub_pos_of_lt hj)]
    ring
  · simp [hj]

/-- Niebur's identity. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → tau n = diag n - 24 * off n

/-- Ramanujan's congruence. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → (691 : ℤ) ∣ sig 11 n - tau n

/-- A bounded modular separation on the simultaneous divisor-sum sieve.
The convolution need only be evaluated after both simple tests succeed. -/
def H3 : Prop := ∀ k n : ℕ, 1 ≤ k → k ≤ 23 → 6 ≤ n →
  (24 : ℤ) ∣ bin k n diag → (691 : ℤ) ∣ bin k n (sig 11) →
  ∃ p : ℕ, p.Prime ∧ p ≤ n + 31 ∧
    (bin k n off : ZMod p) ≠ ((bin k n diag / 24 : ℤ) : ZMod p)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a128380_R1.H1 := by
  intro hn hr hs k n hk hu hl he
  change bin k n tau = 0 at he
  have hd : bin k n diag = 24 * bin k n off := by
    have h := linear k n tau diag off 24 hn
    linarith
  have hr' : (691 : ℤ) ∣ bin k n (sig 11) := by
    rw [← sub_zero (bin k n (sig 11)), ← he]
    unfold bin
    rw [← sum_sub_distrib]
    refine Finset.dvd_sum fun j _ => ?_
    rw [← mul_sub]
    by_cases hj : j < n
    · rw [if_pos hj, if_pos hj]
      exact dvd_mul_of_dvd_right (hr _ (by omega)) _
    · simp [hj]
  obtain ⟨p, _, _, hp⟩ := hs k n hk hu hl ⟨_, hd⟩ hr'
  apply hp
  rw [hd, Int.mul_ediv_cancel_left _ (by decide : (24 : ℤ) ≠ 0)]

end
end OMA.R_oeis_a128380_R1_H1_R1

