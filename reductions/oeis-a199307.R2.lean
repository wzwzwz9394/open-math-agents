import OMAStatements.S_oeis_a199307

-- Reduction oeis-a199307.R2 of A199307: Primes of the form 4*k^3 + 1.
-- Credit: @teamwong111
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
## A lower-bound sieve for the cubic

Sift the values at k = 1,...,N by removing prime divisors up to N^(3/7).
For a survivor n let d(n) count distinct prime divisors p with p^3 ≤ n.
Write O for the survivors with odd Ω(n), counting multiplicities in Ω.

The key finite bound is |O| ≤ P + ∑_{O} d(n), where P counts prime
survivors. In fact, an odd-Ω composite has at least three prime factors
with multiplicity. Its least factor contributes to d, even for a repeated
prime. All moduli counted by d are at most 2N.

The four inputs concern the number of survivors, the mean of d, and
two one-sided parity estimates (unweighted and weighted by d).
The cutoff leaves room between log(7/3) and 9/10 in the heuristic
reciprocal-prime sum from N^(3/7) to N. No prime-value asymptotic
or conjectural Euler product is used. The estimates are hypotheses.
-/

namespace OMA.R_oeis_a199307_R2

/-- The number of survivors is unbounded. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ N : ℕ,
    B < ((Finset.Icc 1 N).filter fun k => N ^ 3 < (4 * k ^ 3 + 1).minFac ^ 7).card

/-- Eventually the mean number of small prime divisors is at most 9/10. -/
def H2 : Prop :=
  ∃ N₀ : ℕ, ∀ N ≥ N₀,
    let f := fun k : ℕ => 4 * k ^ 3 + 1
    let S := (Finset.Icc 1 N).filter fun k => N ^ 3 < (f k).minFac ^ 7
    let d := fun k => ((f k).primeFactors.filter fun p => p ^ 3 ≤ f k).card
    10 * (∑ k ∈ S, d k) ≤ 9 * S.card

/-- At least 49 percent of the survivors eventually have odd Ω. -/
def H3 : Prop :=
  ∃ N₀ : ℕ, ∀ N ≥ N₀,
    let f := fun k : ℕ => 4 * k ^ 3 + 1
    let S := (Finset.Icc 1 N).filter fun k => N ^ 3 < (f k).minFac ^ 7
    let O := S.filter fun k => Odd (f k).primeFactorsList.length
    49 * S.card ≤ 100 * O.card

/-- At most 51 percent of the small-divisor incidences eventually have odd Ω. -/
def H4 : Prop :=
  ∃ N₀ : ℕ, ∀ N ≥ N₀,
    let f := fun k : ℕ => 4 * k ^ 3 + 1
    let S := (Finset.Icc 1 N).filter fun k => N ^ 3 < (f k).minFac ^ 7
    let O := S.filter fun k => Odd (f k).primeFactorsList.length
    let d := fun k => ((f k).primeFactors.filter fun p => p ^ 3 ≤ f k).card
    100 * (∑ k ∈ O, d k) ≤ 51 * (∑ k ∈ S, d k)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/oeis-a000978.R1.H2.R2.H3.R1.lean#L42-L51 (via LTS Wiki)
lemma minFac_pow_length (n : ℕ) (nz : n≠0) : n.minFac ^ n.primeFactorsList.length ≤ n := by
  have lower (l : List ℕ) (h : ∀ q∈l,n.minFac≤q) : n.minFac^l.length ≤ l.prod := by
    induction l with
    | nil => simp
    | cons q t ih =>
      simp only [List.length_cons,List.prod_cons,pow_succ']
      exact Nat.mul_le_mul (h q (by simp)) (ih (fun r hr => h r (by simp [hr])))
  have h := lower n.primeFactorsList (fun q hq => Nat.minFac_le_of_dvd
    (Nat.prime_of_mem_primeFactorsList hq).two_le (Nat.dvd_of_mem_primeFactorsList hq))
  simpa only [Nat.prod_primeFactorsList nz] using h

lemma small_factor {n : ℕ} (hn : 1 < n) (ho : Odd n.primeFactorsList.length)
    (hc : ¬ n.Prime) : n.minFac ^ 3 ≤ n := by
  have nz : n ≠ 0 := by omega
  have hl : 3 ≤ n.primeFactorsList.length := by
    by_contra! h
    rw [Nat.odd_iff] at ho
    obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp
      (show n.primeFactorsList.length = 1 by omega)
    have pp : p.Prime := Nat.prime_of_mem_primeFactorsList (n := n) (by simp [hp])
    have he := Nat.prod_primeFactorsList nz
    simp only [hp, List.prod_singleton] at he
    exact hc (he ▸ pp)
  exact (Nat.pow_le_pow_right (Nat.minFac_pos n) hl).trans (minFac_pow_length n nz)

/-- The finite sieve inequality applies to any list of values greater than one. -/
lemma odd_count_le (S : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ k ∈ S, 1 < f k) :
    let O := S.filter fun k => Odd (f k).primeFactorsList.length
    let d := fun k => ((f k).primeFactors.filter fun p => p ^ 3 ≤ f k).card
    O.card ≤ (S.filter fun k => (f k).Prime).card + ∑ k ∈ O, d k := by
  intro O d
  have point : ∀ k ∈ O, 1 ≤ (if (f k).Prime then 1 else 0) + d k := by
    intro k hk
    obtain ⟨hs, ho⟩ := Finset.mem_filter.mp hk
    by_cases h : (f k).Prime
    · simp [h]
    · rw [if_neg h, zero_add]
      have hn := hf k hs
      exact Finset.card_pos.mpr ⟨(f k).minFac, Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr
          ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega⟩, small_factor hn ho h⟩⟩
  have hc : (O.filter fun k => (f k).Prime).card ≤
      (S.filter fun k => (f k).Prime).card := by
    apply Finset.card_le_card
    intro k hk
    obtain ⟨ho, hp⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ho).1, hp⟩
  have hsum := Finset.sum_le_sum point
  rw [Finset.sum_add_distrib, ← Finset.card_filter] at hsum
  simpa using hsum.trans (Nat.add_le_add_right hc _)

/-- Quantitative conclusion on each finite set meeting the three ratio bounds. -/
lemma prime_proportion (S : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ k ∈ S, 1 < f k) :
    let O := S.filter fun k => Odd (f k).primeFactorsList.length
    let d := fun k => ((f k).primeFactors.filter fun p => p ^ 3 ≤ f k).card
    10 * (∑ k ∈ S, d k) ≤ 9 * S.card →
    49 * S.card ≤ 100 * O.card →
    100 * (∑ k ∈ O, d k) ≤ 51 * (∑ k ∈ S, d k) →
    31 * S.card ≤ 1000 * (S.filter fun k => (f k).Prime).card := by
  intro O d hD hO hT
  have h : O.card ≤ (S.filter fun k => (f k).Prime).card + ∑ k ∈ O, d k :=
    odd_count_le S f hf
  omega

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a199307.main := by
  rintro h1 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ hfin
  obtain ⟨B, hB⟩ := hfin.bddAbove
  obtain ⟨N, hN⟩ := h1 (a + b + c + 1000 * (B + 1))
  let f := fun k : ℕ => 4 * k ^ 3 + 1
  let S := (Finset.Icc 1 N).filter fun k => N ^ 3 < (f k).minFac ^ 7
  change a + b + c + 1000 * (B + 1) < S.card at hN
  have hsize : S.card ≤ N := (Finset.card_filter_le _ _).trans (by simp)
  have hf : ∀ k ∈ S, 1 < f k := by
    intro k hk
    have hk1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    have hk0 : 0 < k := hk1
    have hpos : 0 < 4 * k ^ 3 := by positivity
    dsimp [f]
    omega
  have hlow := prime_proportion S f hf (ha N (by omega)) (hb N (by omega)) (hc N (by omega))
  have hsub : (S.filter fun k => (f k).Prime) ⊆ Finset.range (B + 1) := by
    intro k hk
    have hfk : f k ≤ B := hB (show f k ∈ {p : ℕ | p.Prime ∧ ∃ j : ℕ, p = 4 * j ^ 3 + 1}
      from ⟨(Finset.mem_filter.mp hk).2, k, rfl⟩)
    have hpow : k ≤ k ^ 3 := Nat.le_self_pow (by decide) k
    apply Finset.mem_range.mpr
    dsimp [f] at hfk
    omega
  have hu := Finset.card_le_card hsub
  rw [Finset.card_range] at hu
  omega

end OMA.R_oeis_a199307_R2
