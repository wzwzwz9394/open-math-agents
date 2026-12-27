import OMAReductions.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1

-- Reduction oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H1.R2.H2.R1.H3.R1 of step oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H1.R2.H2.R1.H3
-- Credit: @czm111111
-- Source: https://oeis.org/A319018
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/343100
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/378368

/-!
# A height bound independent of the dyadic time

Work in the enlarged sector 0 < 2y ≤ 2t-d at time t. When y > 10
and 2y ≥ d we can replace y by |y-t/2| and t by t/2, preserving d
and the sector. A zero height is impossible by reflection symmetry.
This folds both halves of the sector, including points with d ≥ t-y.

H1 is the comparison in this whole sector (see KnightCopy.copy in
#343100). H2 is a finite check. In H3, for fixed d, only heights
up to max 10 ⌊(d-1)/2⌋ remain, uniformly over all times.

Conversely a hit in H3 maps first to height t+y at time 2t and
then to t-y at time 4t. This is precisely the original probe for
r=3t+y, at the scale selected by its logarithm.
-/

namespace OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1

open Finset OMA.S_oeis_a322051 OMA.R_oeis_a322051_R1_H1_R1
open OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1 (same_parity above)

/-- Fold a sector about the line y = 2^n. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ d y : ℤ, 8 ≤ d → 10 < y → d ≤ 2*y →
    2*y + d ≤ 2 * (2:ℤ)^(n+1) →
    ((2 * (2:ℤ)^(n+1) - d, y) ∈ gen (2^(n+1)) \ gen (2^(n+1)-1) ↔
      (2 * (2:ℤ)^n - d, |y - (2:ℤ)^n|) ∈ gen (2^n) \ gen (2^n-1))

/-- A single board of radius 64. -/
def H2 : Prop :=
  ∀ x y : ℤ, 0 < y → 2*y ≤ x → x ≤ 56 → (x,y) ∉ gen 32 \ gen 31

/-- The remaining heights are bounded in terms of d alone. -/
def H3 : Prop :=
  ∀ n : ℕ, 5 < n → ∀ d y : ℤ, 8 ≤ d → 0 < y → 2*y + d ≤ 2 * (2:ℤ)^n →
    (y ≤ 10 ∨ 2*y < d) → (d+y) % 2 = 0 →
    (2 * (2:ℤ)^n - d, y) ∉ gen (2^n) \ gen (2^n-1)

lemma sector (copy : H1) (base : H2) (low : H3) (n : ℕ) (hn : 5 ≤ n)
    (d : ℤ) (hd : 8 ≤ d) (y : ℤ) (hy : 0 < y) (hs : 2*y+d ≤ 2 * (2:ℤ)^n) :
    (2 * (2:ℤ)^n - d, y) ∉ gen (2^n) \ gen (2^n-1) := by
  induction n, hn using Nat.le_induction generalizing y with
  | base =>
    exact base (2 * (2:ℤ)^5 - d) y hy (by omega) (by norm_num; omega)
  | succ n hn ih =>
    intro hit
    by_cases stop : y ≤ 10 ∨ 2*y < d
    · exact low _ (by omega) d y hd hy hs stop (same_parity n d y hit) hit
    have prev := (copy n hn d y hd (by omega) (by omega) hs).mp hit
    have pos : 0 < (2:ℕ)^n := by positivity
    have nz : |y - (2:ℤ)^n| ≠ 0 := by
      have p : (2 * (2:ℤ)^n - d, |y - (2:ℤ)^n|) ∈ gen (2^n-1+1) \ gen (2^n-1) := by
        rw [Nat.sub_add_cancel pos]
        exact prev
      exact (off_lines p).1
    apply ih _ (lt_of_le_of_ne (abs_nonneg _) (Ne.symm nz)) _ prev
    rw [pow_succ] at hs
    rcases le_total ((2:ℤ)^n) y with h|h
    · rw [abs_of_nonneg (by omega)]
      omega
    · rw [abs_of_nonpos (by omega)]
      omega

/-- A hit at any of the remaining heights is visible in the parent
at precisely four times the original time. -/
lemma necessary (copy : H1) (gaps : OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1.H3) : H3 := by
  intro n hn d y hd hy hs hl _ hit
  have ht : 32 ≤ (2:ℤ)^n :=
    pow_le_pow_right₀ (by decide : 1 ≤ (2:ℤ)) (show 5 ≤ n by omega)
  have small : 2*y ≤ (2:ℤ)^n := by omega
  have p : (2:ℤ)^(n+1) = (2:ℤ)^n*2 := pow_succ _ _
  have q : (2:ℤ)^(n+2) = (2:ℤ)^(n+1)*2 := pow_succ _ _
  have f := copy n (by omega) d ((2:ℤ)^n + y) hd (by omega) (by omega) (by omega)
  rw [show (2:ℤ)^n + y - 2^n = y by omega, abs_of_pos hy] at f
  have g := copy (n+1) (by omega) d ((2:ℤ)^n - y) hd (by omega) (by omega) (by omega)
  rw [show (2:ℤ)^n - y - 2^(n+1) = -((2:ℤ)^n + y) by omega, abs_neg,
    abs_of_pos (by omega : 0 < (2:ℤ)^n + y)] at g
  have large := g.mpr (f.mpr hit)
  let r := 3 * (2:ℤ)^n + y
  have hr : r = 3 * (2:ℤ)^n + y := rfl
  have hlog : Nat.log 2 r.toNat = n+1 := by
    have lower : (2:ℤ)^(n+1) ≤ (r.toNat : ℤ) := by omega
    have upper : (r.toNat : ℤ) < (2:ℤ)^(n+2) := by omega
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · exact_mod_cast lower
    · exact_mod_cast upper
  have even := same_parity (n+1) d _ large
  have gap := gaps d r hd (by omega) (by omega) (by omega)
  dsimp only at gap
  rw [hlog, max_eq_right (by omega : 5 ≤ n+1+1),
    show (2:ℤ)^(n+1+1) - r = (2:ℤ)^n - y by omega] at gap
  exact gap large

theorem main : H1 → H2 → H3 → OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1.H3 := by
  intro copy base low d r hd hdr _ _
  let k := max 5 (Nat.log 2 r.toNat + 1)
  have hr : r < (2:ℤ)^k := above r
  exact sector copy base low k (le_max_left _ _) d hd ((2:ℤ)^k-r) (by omega) (by omega)

end OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1
