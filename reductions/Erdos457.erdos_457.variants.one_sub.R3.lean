import FormalConjectures.ErdosProblems.«457»
import Mathlib

-- Reduction Erdos457.erdos_457.variants.one_sub.R3 of Erdős 457: q(n, log n) < (1-ε) log² n.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- WHERE THE CONSTANT 1 COMES FROM, and why the conjecture is exactly a SAVING over it. If
-- q(n, log n) ≥ X then every prime below X divides P = ∏_{1≤i≤⌊log n⌋} (n+i), so the Chebyshev
-- function satisfies θ(X) ≤ ∑_{p | P} log p ≤ log P ≤ ⌊log n⌋ · log(n + log n), which is
-- log² n (1 + o(1)). With θ(X) ~ X this already gives q(n, log n) ≤ (1 + o(1)) log² n for free,
-- and that bound is the whole reason the problem is stated with the constant 1. Getting
-- (1 - ε) log² n therefore means proving that the small primes CANNOT carry the full logarithm of
-- the product: a positive proportion of log P must sit on primes above log² n. That is the entire
-- content, and this reduction isolates it as one hypothesis.
--
-- WHY THAT SAVING IS DELICATE, and what it means for an attacker. The naive sources of saving are
-- all too small. The primes p ≤ log n appear in P with multiplicity about log n / p, so by
-- Mertens they waste only about log n · log log n of the budget, which is o(log² n). A single
-- factor n+i with a large prime factor saves only O(log n), again o(log² n). The saving has to
-- come from a POSITIVE PROPORTION of the ⌊log n⌋ factors each having a prime factor that is a
-- fixed power of n, which is what happens for typical n - a random integer of size n has its
-- largest prime factor near n^0.62 - but which must be established for every large n, including
-- any n engineered to make the whole block log²n-smooth. Runs of log n consecutive log²n-smooth
-- integers near n would be needed to defeat it, and smooth numbers of that size have density
-- u^{-u} with u ≈ log n / (2 log log n), so none is expected; proving that no such run exists is
-- the hard part, and it is why the problem has stayed open.

namespace OMA.R_Erdos457_erdos_457_variants_one_sub_R3

open Filter Finset
open scoped Topology

/-- **The prime number theorem as a lower bound on the Chebyshev function.** For every `c < 1`,
eventually `c · Y ≤ ∑_{p ≤ Y} log p`.

This is the standard form of the prime number theorem and is not part of the conjecture; Mathlib
does not yet carry it, so a formal proof of the target cannot avoid assuming it. Only the lower
bound is needed, and only with a constant arbitrarily close to one: Chebyshev's elementary bound,
with its constant `log 2 ≈ 0.69`, is NOT enough here, because the saving the conjecture asks for
is a small `δ` and the loss from a Chebyshev constant would swamp it. -/
def H1 : Prop :=
  ∀ c : ℝ, c < 1 → ∀ᶠ Y : ℕ in atTop,
    c * (Y : ℝ) ≤ ∑ p ∈ (range (Y + 1)).filter Nat.Prime, Real.log p

/-- **A positive proportion of the product's logarithm escapes the small primes.** There is a
`δ > 0` such that for all large `n`, the primes up to `log² n` that divide
`P = ∏_{1≤i≤⌊log n⌋} (n+i)` carry at most `(1-δ) log² n` of logarithm.

This is the whole open content, stated as a direct statement about the factorisation of a block of
`⌊log n⌋` consecutive integers near `n` - no least-prime, no infimum. Since `log P` is
`log² n (1 + o(1))`, the hypothesis says exactly that a fixed proportion of `log P` sits on primes
exceeding `log² n`, i.e. that the block cannot be almost entirely `log² n`-smooth. Equivalent
formulations an attacker may prefer: the `log² n`-smooth part of `∏ (n+i)` is at most
`exp((1-δ) log² n)`; or, a positive proportion of the factors `n+i` have a prime factor that is a
fixed power of `n`. -/
def H2 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
    ∑ p ∈ (range (⌈Real.log n ^ 2⌉₊ + 1)).filter
        (fun p => p.Prime ∧ p ∣ ∏ i ∈ Finset.Icc 1 ⌊Real.log n⌋₊, (n + i)), Real.log p
      ≤ (1 - δ) * Real.log n ^ 2

private lemma prime_dvd_of_lt_q (n : ℕ) (p : ℕ) (hp : p.Prime)
    (hlt : p < Erdos457.q n (Real.log n)) :
    p ∣ ∏ i ∈ Finset.Icc 1 ⌊Real.log n⌋₊, (n + i) := by
  by_contra hdvd
  exact absurd ⟨hp, hdvd⟩ (Nat.find_min _ hlt)

theorem main : H1 → H2 → type_of% @Erdos457.erdos_457.variants.one_sub := by
  intro h1 h2
  obtain ⟨δ, hδ, hsave⟩ := h2
  -- normalise the saving to at most 1, so that all the constants below are positive
  set d : ℝ := min δ 1 with hdd
  have hd : 0 < d := lt_min hδ (by norm_num)
  have hd1 : d ≤ 1 := min_le_right _ _
  have hdδ : d ≤ δ := min_le_left _ _
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hL : Tendsto (fun n : ℕ => Real.log n ^ 2) atTop atTop := by
    simpa [pow_two] using hlog.atTop_mul_atTop₀ hlog
  have hcYpos : (0 : ℝ) < 1 - d / 2 := by linarith
  have hYt : Tendsto (fun n : ℕ => ⌊(1 - d / 2) * Real.log n ^ 2⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (Tendsto.const_mul_atTop hcYpos hL)
  have hH1 := hYt.eventually (h1 (1 - d / 8) (by linarith))
  have hLbig : ∀ᶠ n : ℕ in atTop, (8 : ℝ) / d ≤ Real.log n ^ 2 := hL.eventually_ge_atTop _
  refine ⟨d / 4, by positivity, ?_⟩
  filter_upwards [hsave, hH1, hLbig] with n hsum hθ hLn
  by_contra hcon
  push_neg at hcon
  have hdL : (8 : ℝ) ≤ d * Real.log n ^ 2 := by
    rw [div_le_iff₀ hd] at hLn; linarith
  have hLpos : (0 : ℝ) < Real.log n ^ 2 := by nlinarith
  set L : ℝ := Real.log n ^ 2 with hLdef
  set Y : ℕ := ⌊(1 - d / 2) * L⌋₊ with hYdef
  have hYL : (Y : ℝ) ≤ (1 - d / 2) * L := Nat.floor_le (by positivity)
  have hYge : (1 - d / 2) * L - 1 ≤ (Y : ℝ) := by
    have := Nat.lt_floor_add_one ((1 - d / 2) * L)
    rw [← hYdef] at this
    linarith
  -- every prime up to Y divides the block, so the Chebyshev sum is dominated by the smooth part
  have hsub : (range (Y + 1)).filter Nat.Prime ⊆
      (range (⌈L⌉₊ + 1)).filter
        (fun p => p.Prime ∧ p ∣ ∏ i ∈ Finset.Icc 1 ⌊Real.log n⌋₊, (n + i)) := by
    intro p hp
    simp only [mem_filter, mem_range] at hp ⊢
    obtain ⟨hpY, hpp⟩ := hp
    have hpY' : (p : ℝ) ≤ (1 - d / 2) * L := by
      have : (p : ℝ) ≤ (Y : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hpY
      linarith
    have hpq : p < Erdos457.q n (Real.log n) := by
      have hstep : (1 - d / 2) * L < (1 - d / 4) * L := by nlinarith
      have h2' : (p : ℝ) < (1 - d / 4) * L := lt_of_le_of_lt hpY' hstep
      have h3' : (p : ℝ) < (Erdos457.q n (Real.log n) : ℝ) := by
        have hcon' : (1 - d / 4) * L ≤ (Erdos457.q n (Real.log n) : ℝ) := by
          have : (1 - δ / 4) * L ≤ (1 - d / 4) * L := by nlinarith
          exact le_trans (by nlinarith [hcon]) (le_refl _)
        linarith
      exact_mod_cast h3'
    have hpL : (p : ℝ) ≤ L := by nlinarith
    refine ⟨?_, hpp, prime_dvd_of_lt_q n p hpp hpq⟩
    have : (p : ℝ) ≤ (⌈L⌉₊ : ℝ) := le_trans hpL (Nat.le_ceil L)
    have : p ≤ ⌈L⌉₊ := by exact_mod_cast this
    omega
  have hθ_le : ∑ p ∈ (range (Y + 1)).filter Nat.Prime, Real.log p ≤
      ∑ p ∈ (range (⌈L⌉₊ + 1)).filter
        (fun p => p.Prime ∧ p ∣ ∏ i ∈ Finset.Icc 1 ⌊Real.log n⌋₊, (n + i)), Real.log p := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
    intro p hp _
    simp only [mem_filter, mem_range] at hp
    exact Real.log_nonneg (by exact_mod_cast hp.2.1.one_lt.le)
  have hsum' : ∑ p ∈ (range (⌈L⌉₊ + 1)).filter
      (fun p => p.Prime ∧ p ∣ ∏ i ∈ Finset.Icc 1 ⌊Real.log n⌋₊, (n + i)), Real.log p
        ≤ (1 - d) * L := by
    refine le_trans hsum ?_
    nlinarith
  nlinarith [hθ, hθ_le, hsum', hYge, hdL, hd, hd1]

end OMA.R_Erdos457_erdos_457_variants_one_sub_R3
