import OMAStatements.S_oeis_a036263

-- Reduction oeis-a036263.R1 of A036263: Second differences of primes.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a036263_R1

open Filter Asymptotics
open scoped BigOperators Topology

open OMA.S_oeis_a036263

/-- **The Cramer-model statistic.** The sum of the larger of each pair of
consecutive prime gaps is asymptotically `(3/2) p_n`.

This is where all the content sits. Writing `|x - y| = 2 max x y - (x + y)` turns
the conjecture into exactly this statement, and the constant `3/2` is the
signature of the exponential distribution: if consecutive gaps behaved like
independent exponentials of mean `λ`, then `E max = (3/2) λ` while `E gap = λ`,
and summing over `n ≈ p_n / log p_n` gaps gives `(3/2) p_n`. So this hypothesis
says the maximum-of-two-gaps statistic follows the Cramer model, a first-order
consequence of the Hardy-Littlewood prime tuple conjecture (Gallagher's theorem
derives the Poisson law for gaps from uniform Hardy-Littlewood), and it is open:
no unconditional result controls the joint distribution of two consecutive
gaps. -/
def H1 : Prop :=
  (fun n : ℕ => ∑ i ∈ Finset.Icc 1 n,
      ((max (prime (i + 1) - prime i) (prime (i + 2) - prime (i + 1)) : ℤ) : ℝ)) ~[atTop]
    (fun n : ℕ => (3 / 2 : ℝ) * (prime n : ℝ))

/-- **The two shifted primes are asymptotically the same.** `p_{n+1} + p_{n+2} ~ 2 p_n`.

This is the harmless half, a consequence of the prime number theorem in the form
`p_n ~ n log n`, and it is the only input the telescoping part of the argument
needs; it needs no information about gaps. -/
def H2 : Prop :=
  (fun n : ℕ => (prime (n + 1) : ℝ) + (prime (n + 2) : ℝ)) ~[atTop]
    (fun n : ℕ => 2 * (prime n : ℝ))

/-- `p_n → ∞`, so a constant is `o(p_n)`. -/
private lemma tendsto_prime : Tendsto (fun n : ℕ => ‖(prime n : ℝ)‖) atTop atTop := by
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hge : ∀ n : ℕ, ((n : ℝ) + (-1)) ≤ ‖(prime n : ℝ)‖ := by
    intro n
    have h : (n - 1 : ℕ) ≤ Nat.nth Nat.Prime (n - 1) := hmono.le_apply
    have h' : ((n - 1 : ℕ) : ℝ) ≤ (prime n : ℝ) := by
      simpa [prime] using (Nat.cast_le (α := ℝ)).2 h
    have hn : (n : ℝ) + (-1) ≤ ((n - 1 : ℕ) : ℝ) := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · simp [h0]
      · rw [Nat.cast_sub h0]
        simp
    calc (n : ℝ) + (-1) ≤ ((n - 1 : ℕ) : ℝ) := hn
      _ ≤ (prime n : ℝ) := h'
      _ ≤ ‖(prime n : ℝ)‖ := le_abs_self _
  exact tendsto_atTop_mono hge
    (tendsto_atTop_add_const_right _ (-1 : ℝ) tendsto_natCast_atTop_atTop)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a036263.main := by
  intro h1 h2
  -- the telescoping sum of `p_{i+2} - p_i`
  have tel : ∀ n : ℕ, ∑ i ∈ Finset.Icc 1 n, ((prime (i + 2) : ℝ) - (prime i : ℝ))
      = (prime (n + 1) : ℝ) + (prime (n + 2) : ℝ)
        - ((prime 1 : ℝ) + (prime 2 : ℝ)) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      push_cast
      ring
  -- `|a i| = 2 * bigGap i - (p_{i+2} - p_i)` pointwise
  have key : ∀ i : ℕ, |(a i : ℝ)|
      = 2 * ((max (prime (i + 1) - prime i) (prime (i + 2) - prime (i + 1)) : ℤ) : ℝ)
        - ((prime (i + 2) : ℝ) - (prime i : ℝ)) := by
    intro i
    have hb : ((max (prime (i + 1) - prime i) (prime (i + 2) - prime (i + 1)) : ℤ) : ℝ)
        = max ((prime (i + 1) : ℝ) - (prime i : ℝ))
            ((prime (i + 2) : ℝ) - (prime (i + 1) : ℝ)) := by
      push_cast [Int.cast_max]
      ring_nf
    have ha : (a i : ℝ)
        = ((prime (i + 2) : ℝ) - (prime (i + 1) : ℝ)) - ((prime (i + 1) : ℝ) - (prime i : ℝ)) := by
      simp only [a]
      push_cast
      ring
    rw [ha, hb]
    rcases le_total ((prime (i + 1) : ℝ) - (prime i : ℝ))
        ((prime (i + 2) : ℝ) - (prime (i + 1) : ℝ)) with h | h
    · rw [max_eq_right h, abs_of_nonneg (by linarith)]
      ring
    · rw [max_eq_left h, abs_of_nonpos (by linarith)]
      ring
  -- rewrite the left-hand side
  have expand : ∀ n : ℕ, ∑ i ∈ Finset.Icc 1 n, |(a i : ℝ)|
      = 2 * (∑ i ∈ Finset.Icc 1 n,
          ((max (prime (i + 1) - prime i) (prime (i + 2) - prime (i + 1)) : ℤ) : ℝ))
        - ((prime (n + 1) : ℝ) + (prime (n + 2) : ℝ) - ((prime 1 : ℝ) + (prime 2 : ℝ))) := by
    intro n
    rw [← tel n, Finset.sum_congr rfl (fun i _ => key i), Finset.sum_sub_distrib,
      ← Finset.mul_sum]
  -- the three little-o pieces
  have e1 : (fun n : ℕ => (∑ i ∈ Finset.Icc 1 n,
        ((max (prime (i + 1) - prime i) (prime (i + 2) - prime (i + 1)) : ℤ) : ℝ))
        - (3 / 2 : ℝ) * (prime n : ℝ))
      =o[atTop] (fun n : ℕ => (prime n : ℝ)) := by
    have := h1.isLittleO
    refine this.trans_isBigO ?_
    simpa using (isBigO_const_mul_self (3 / 2 : ℝ) (fun n : ℕ => (prime n : ℝ)) atTop)
  have e2 : (fun n : ℕ => ((prime (n + 1) : ℝ) + (prime (n + 2) : ℝ)) - 2 * (prime n : ℝ))
      =o[atTop] (fun n : ℕ => (prime n : ℝ)) := by
    have := h2.isLittleO
    refine this.trans_isBigO ?_
    simpa using (isBigO_const_mul_self (2 : ℝ) (fun n : ℕ => (prime n : ℝ)) atTop)
  have e3 : (fun _ : ℕ => ((prime 1 : ℝ) + (prime 2 : ℝ)))
      =o[atTop] (fun n : ℕ => (prime n : ℝ)) :=
    isLittleO_const_left.2 (Or.inr tendsto_prime)
  have final := ((e1.const_mul_left (2 : ℝ)).sub e2).add e3
  show ((fun n : ℕ => ∑ i ∈ Finset.Icc 1 n, |(a i : ℝ)|) - fun n : ℕ => (prime n : ℝ))
      =o[atTop] fun n : ℕ => (prime n : ℝ)
  refine final.congr' (Filter.Eventually.of_forall fun n => ?_) (Filter.EventuallyEq.refl _ _)
  simp only [Pi.sub_apply]
  rw [expand n]
  ring

end OMA.R_oeis_a036263_R1
