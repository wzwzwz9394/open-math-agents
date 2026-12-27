import OMAStatements.S_oeis_a196935

-- Reduction oeis-a196935.R3
-- Credit: @teamwong111

namespace OMA.R_oeis_a196935_R3

open ArithmeticFunction Finset

/- Sieve the upper endpoint at the fifth root of 2p, with the lower
   endpoint already prime. Separate the lower sieve estimate, the signed
   parity estimate and the upper bound on products of three primes.
   All three are pointwise in the prescribed prime center. -/

/-- Lower bound for the number of survivors, on the scale p / log² p. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 11 ≤ p →
  let S := (range p).filter fun k =>
    0 < k ∧ 6*k < p ∧ (p - 6*k).Prime ∧ 2*p < (p + 6*k).minFac ^ 5
  p ≤ S.card * (Nat.log 2 p + 1)^2

/-- One-sided Liouville estimate over the sifted endpoints. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 11 ≤ p →
  let S := (range p).filter fun k =>
    0 < k ∧ 6*k < p ∧ (p - 6*k).Prime ∧ 2*p < (p + 6*k).minFac ^ 5
  3 * (∑ k ∈ S, liouville (p + 6*k)) ≤ (S.card : ℤ)

/-- At most a quarter of survivors have exactly three factors with multiplicity. -/
def H3 : Prop := ∀ p : ℕ, p.Prime → 11 ≤ p →
  let S := (range p).filter fun k =>
    0 < k ∧ 6*k < p ∧ (p - 6*k).Prime ∧ 2*p < (p + 6*k).minFac ^ 5
  4 * (S.filter fun k => cardFactors (p + 6*k) = 3).card ≤ S.card

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/oeis-a214016.R1.H1.R1.lean#L33-L51 (via LTS Wiki)
lemma rough_size {m : ℕ} (hm : 1 < m) (hr : m < m.minFac ^ 5) :
    cardFactors m < 5 := by
  have h := List.pow_card_le_prod m.primeFactorsList m.minFac fun _ ha =>
    Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList ha).two_le
      (Nat.dvd_of_mem_primeFactorsList ha)
  rw [Nat.prod_primeFactorsList (by omega)] at h
  rw [cardFactors_apply]
  by_contra! h5
  exact hr.not_ge ((Nat.pow_le_pow_right (Nat.minFac_pos m) h5).trans h)

/-- The only odd factor counts possible here are one and three. -/
lemma parity_identity (S : Finset ℕ) (r : ℕ → ℕ)
    (h : ∀ k ∈ S, 1 < r k ∧ r k < (r k).minFac ^ 5) :
    2 * ((S.filter fun k => (r k).Prime).card : ℤ) +
    2 * ((S.filter fun k => cardFactors (r k) = 3).card : ℤ) +
    (∑ k ∈ S, liouville (r k)) = (S.card : ℤ) := by
  have term : ∀ k ∈ S, 2 * (if (r k).Prime then (1 : ℤ) else 0) +
      2 * (if cardFactors (r k) = 3 then (1 : ℤ) else 0) + liouville (r k) = 1 := by
    intro k hk
    obtain ⟨h1,h5⟩ := h k hk
    have lo := cardFactors_pos_iff_one_lt.mpr h1
    have hi := rough_size h1 h5
    simp only [← cardFactors_eq_one_iff_prime, liouville_apply (show r k ≠ 0 by omega)]
    interval_cases cardFactors (r k) <;> norm_num
  have total := sum_congr (s₁ := S) rfl term
  simpa only [sum_add_distrib, ← mul_sum, sum_boole, sum_const, nsmul_eq_mul,
    mul_one] using total

lemma survivor_bound (S : Finset ℕ) (r : ℕ → ℕ)
    (h : ∀ k ∈ S, 1 < r k ∧ r k < (r k).minFac ^ 5)
    (hL : 3 * (∑ k ∈ S, liouville (r k)) ≤ (S.card : ℤ))
    (hT : 4 * (S.filter fun k => cardFactors (r k) = 3).card ≤ S.card) :
    S.card ≤ 12 * (S.filter fun k => (r k).Prime).card := by
  have := parity_identity S r h
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a196935.main := by
  intro h1 h2 h3 n hn
  let p := Nat.nth Nat.Prime (n - 1)
  have hp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have hl : 11 ≤ p := by
    simpa only [Nat.nth_prime_four_eq_eleven] using
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (show 4 ≤ n - 1 by omega)
  let S := (range p).filter fun k =>
    0 < k ∧ 6*k < p ∧ (p - 6*k).Prime ∧ 2*p < (p + 6*k).minFac ^ 5
  have hs : p ≤ S.card * (Nat.log 2 p + 1)^2 := h1 p hp hl
  have pos : 0 < S.card := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, zero_mul] at hs
    omega
  have rough : ∀ k ∈ S, 1 < p + 6*k ∧ p + 6*k < (p + 6*k).minFac ^ 5 := by
    intro k hk
    obtain ⟨_, _, hk', _, hr⟩ := mem_filter.mp hk
    exact ⟨by omega, by omega⟩
  have bound := survivor_bound S (fun k => p + 6*k) rough (h2 p hp hl) (h3 p hp hl)
  have good : 0 < (S.filter fun k => (p + 6*k).Prime).card := by omega
  obtain ⟨k, hk⟩ := card_pos.mp good
  obtain ⟨hkS, hplus⟩ := mem_filter.mp hk
  obtain ⟨_, hk0, hkp, hminus, _⟩ := mem_filter.mp hkS
  exact ⟨k, hk0, hkp, hminus, hplus⟩

end OMA.R_oeis_a196935_R3
