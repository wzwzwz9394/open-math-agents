import OMAReductions.R_oeis_a229088_R1

-- Step oeis-a229088.R1.H2: hypothesis H2 of reduction oeis-a229088.R1
-- Credit: @amp2600
-- H2 := ∀ k : ℕ, 1 < k → 4 * Nat.gcd (ArithmeticFunction.sigma 1 k) k = k → IsTerm k

open Finset OMA.S_oeis_a229088

namespace QuarterSplit

/-- The two summands are congruent whenever their total is an odd multiple of
half the modulus and the first summand has reduced denominator four. -/
theorem same_residue {s t k r : ℕ} (hk : 0 < k)
    (ht : 2*(s+t) = k*(2*r+1)) (hg : 4*Nat.gcd s k = k) : s % k = t % k := by
  let g := Nat.gcd s k
  have e : k = 4*g := hg.symm
  obtain ⟨q,hq⟩ : g ∣ s := Nat.gcd_dvd_left _ _
  have oddq : q = 2*(q/2)+1 := by
    by_contra h
    have ev : q = 2*(q/2) := by omega
    have hs : 2*g ∣ s := ⟨q/2, by rw [hq]; nth_rw 1 [ev]; ring⟩
    have hd : 2*g ∣ k := ⟨2, by rw [e]; ring⟩
    have bad : 2*g ∣ g := Nat.dvd_gcd hs hd
    have := Nat.le_of_dvd (show 0 < g by omega) bad
    omega
  have hs : s = g*(2*(q/2)+1) := by rw [← oddq]; exact hq
  have eq : s + k*r = t + k*(q/2) := by
    rw [e] at ht ⊢
    nlinarith only [ht,hs]
  have rem := congrArg (fun i : ℕ => i % k) eq
  simpa only [Nat.add_mul_mod_self_left] using rem

-- Total identity adapted from @blakewest's reduction R2.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/226525

theorem total {k : ℕ} (hk : 0 < k) :
    ArithmeticFunction.sigma 1 k + antisigma k = k * (k + 1) / 2 := by
  have split : (Icc 1 k).filter (fun d => d ∣ k) = k.divisors := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hd⟩
      exact ⟨hd, hk.ne'⟩
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hk, Nat.le_of_dvd hk hd⟩, hd⟩
  have interval : (∑ i ∈ Icc 1 k, i) = ∑ i ∈ range (k+1), i := by
    apply sum_subset
    · intro a ha
      simp only [mem_Icc, mem_range] at *
      omega
    · intro a ha hb
      simp only [mem_range, mem_Icc] at *
      omega
  rw [ArithmeticFunction.sigma_one_apply, ← split, antisigma, sum_filter_add_sum_filter_not,
    interval, sum_range_id]
  simp [Nat.mul_comm]



end QuarterSplit

theorem OMA.solution : OMA.R_oeis_a229088_R1.H2 := by
  intro k hk hg
  have hp : 0 < k := by omega
  refine ⟨hp, QuarterSplit.same_residue (r := 2 * Nat.gcd (ArithmeticFunction.sigma 1 k) k) hp ?_ hg⟩
  rw [QuarterSplit.total hp]
  have e : 2 * (2 * Nat.gcd (ArithmeticFunction.sigma 1 k) k) = k := by omega
  rw [e]
  have evenprod : 2 ∣ k * (k + 1) := dvd_mul_of_dvd_left (by omega) _
  exact Nat.mul_div_cancel' evenprod
