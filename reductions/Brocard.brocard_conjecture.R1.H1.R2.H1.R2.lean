import OMAReductions.R_Brocard_brocard_conjecture_R1_H1_R2
import Mathlib

-- Reduction Brocard.brocard_conjecture.R1.H1.R2.H1.R2 of step Brocard.brocard_conjecture.R1.H1.R2.H1
-- Credit: @JasonZhu314
-- Credit: @osvo
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/OeisA229969.conjecture_3b.R2.H1.R1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/02a73d7f39becd072b99d0760a93936aa1ed826b/reductions/oeis-a219864.R1.H2.R1.lean#L20-L40 (via LTS Wiki)

/-
For even x, sift (x², x(x+1)) only up to the cube root of the upper endpoint.
Every surviving composite is a product of two primes, one below x and one above.
Count those pairs separately in the thin strip between the two hyperbolas.

Both numerical bounds are conjectural. In a sieve check over even x from 34
through 22000, the smallest normalized survivor count (count times floor(log₂ x)
divided by x) was 7/9 at x = 108. The largest normalized pair count was
171/268 at x = 536. The proposed separating constant is 7/10.
-/

open Finset

namespace OMA.R_Brocard_brocard_conjecture_R1_H1_R2_H1_R2

-- Adapted from @osvo's semiprime_of_rough_composite with an explicit quotient.
private theorem rough_quotient {m : ℕ} (hm : 1 < m) (hc : ¬m.Prime)
    (hrough : m < m.minFac ^ 3) :
    (m / m.minFac).Prime ∧ m.minFac ≤ m / m.minFac := by
  let s := m / m.minFac
  have hfac : m = m.minFac * s := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
  have hrs : m.minFac ≤ s := Nat.minFac_le_div (by omega) hc
  have hrp : m.minFac.Prime := Nat.minFac_prime (by omega)
  refine ⟨?_, hrs⟩
  by_contra hsp
  have hs2 := hrp.two_le.trans hrs
  have hsd : s ∣ m := ⟨m.minFac, by simpa [Nat.mul_comm] using hfac⟩
  have hsmall : m.minFac ≤ s.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (show s ≠ 1 by omega)).two_le
      ((Nat.minFac_dvd s).trans hsd)
  have hsq : m.minFac ^ 2 ≤ s :=
    (Nat.pow_le_pow_left hsmall 2).trans (Nat.minFac_sq_le_self (by omega) hsp)
  have hcube : m.minFac ^ 3 ≤ m := calc
    m.minFac ^ 3 = m.minFac * m.minFac ^ 2 := by rw [pow_succ']
    _ ≤ m.minFac * s := Nat.mul_le_mul_left _ hsq
    _ = m := hfac.symm
  exact (not_le_of_gt hrough) hcube

private theorem straddle {x p q : ℕ} (hpq : p ≤ q)
    (lo : x ^ 2 < p * q) (hi : p * q < x * (x + 1)) : p < x ∧ x < q := by
  have hq : x < q := by
    by_contra! h
    exact (not_le_of_gt lo) (by simpa [sq] using Nat.mul_le_mul (hpq.trans h) h)
  refine ⟨?_, hq⟩
  by_contra! h
  exact (not_le_of_gt hi) (Nat.mul_le_mul h hq)

/-- Lower bound for the sifted interval. -/
def H1 : Prop :=
  ∀ x : ℕ, 34 ≤ x → x % 2 = 0 →
    7 * x < 10 * Nat.log 2 x *
      ((Ioo (x ^ 2) (x * (x + 1))).filter fun y => x * (x + 1) ≤ y.minFac ^ 3).card

/-- Upper bound for prime pairs in the product strip. -/
def H2 : Prop :=
  ∀ x : ℕ, 34 ≤ x → x % 2 = 0 →
    10 * Nat.log 2 x *
      (((Ioo 1 x) ×ˢ Ioo x (x * (x + 1))).filter fun z =>
        z.1.Prime ∧ z.2.Prime ∧ x * (x + 1) ≤ z.1 ^ 3 ∧
        z.1 * z.2 ∈ Ioo (x ^ 2) (x * (x + 1))).card ≤ 7 * x

theorem main : H1 → H2 → OMA.R_Brocard_brocard_conjecture_R1_H1_R2.H1 := by
  intro lower upper x hx he
  let B := x * (x + 1)
  let S := (Ioo (x ^ 2) B).filter fun y => B ≤ y.minFac ^ 3
  let T := ((Ioo 1 x) ×ˢ Ioo x B).filter fun z =>
    z.1.Prime ∧ z.2.Prime ∧ B ≤ z.1 ^ 3 ∧ z.1 * z.2 ∈ Ioo (x ^ 2) B
  have more : T.card < S.card := by
    by_contra! h
    exact (not_le_of_gt (lower x hx he))
      ((Nat.mul_le_mul_left (10 * Nat.log 2 x) h).trans (upper x hx he))
  have prime : ∃ y ∈ S, Nat.Prime y := by
    by_contra! composite
    let F (y : ℕ) := (y.minFac, y / y.minFac)
    have recover (y : ℕ) : (F y).1 * (F y).2 = y :=
      Nat.mul_div_cancel' (Nat.minFac_dvd y)
    apply (not_le_of_gt more)
    refine Finset.card_le_card_of_injOn F ?_ ?_
    · intro y hy
      obtain ⟨hi, rough⟩ := Finset.mem_filter.mp hy
      obtain ⟨lo, up⟩ := Finset.mem_Ioo.mp hi
      have hy1 : 1 < y := by nlinarith
      have hp := Nat.minFac_prime (show y ≠ 1 by omega)
      obtain ⟨hq, hle⟩ := rough_quotient hy1 (composite y hy) (up.trans_le rough)
      have hstrip : (F y).1 * (F y).2 ∈ Ioo (x ^ 2) B := by rw [recover]; exact hi
      obtain ⟨hl, hu⟩ := Finset.mem_Ioo.mp hstrip
      obtain ⟨hp', hq'⟩ := straddle hle hl hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Ioo.mpr ⟨hp.one_lt, hp'⟩,
          Finset.mem_Ioo.mpr ⟨hq', (Nat.div_le_self y _).trans_lt up⟩⟩,
        hp, hq, rough, hstrip⟩
    · intro y _ z _ heq
      exact (recover y).symm.trans ((congrArg (fun w : ℕ × ℕ => w.1 * w.2) heq).trans
        (recover z))
  obtain ⟨y, hy, hp⟩ := prime
  obtain ⟨lo, up⟩ := Finset.mem_Ioo.mp (Finset.mem_filter.mp hy).1
  have hxy : x < y := by nlinarith
  have free (q : ℕ) (hq : 2 ≤ q) (hqx : q < x) (hdiv : q ∣ y) : False := by
    have h := Nat.minFac_le_of_dvd hq hdiv
    rw [hp.minFac_eq] at h
    omega
  refine ⟨y, lo, up, ?_, fun q _ hq hqx => free q (by omega) hqx⟩
  have residues : ∀ r : Fin 6, r.val % 2 ≠ 0 → r.val % 3 ≠ 0 →
      r.val = 1 ∨ r.val = 5 := by decide
  apply residues ⟨y % 6, Nat.mod_lt _ (by decide)⟩
  · change y % 6 % 2 ≠ 0
    rw [Nat.mod_mod_of_dvd y (by decide : 2 ∣ 6)]
    exact fun h => free 2 (by decide) (by omega) (Nat.dvd_of_mod_eq_zero h)
  · change y % 6 % 3 ≠ 0
    rw [Nat.mod_mod_of_dvd y (by decide : 3 ∣ 6)]
    exact fun h => free 3 (by decide) (by omega) (Nat.dvd_of_mod_eq_zero h)

end OMA.R_Brocard_brocard_conjecture_R1_H1_R2_H1_R2
