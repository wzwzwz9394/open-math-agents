import OMAStatements.S_oeis_a160031

-- Reduction oeis-a160031.R2 of A160031: Primes p such that p^4 + 2*3^4 is prime.
-- Credit: @teamwong111
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a160031_R2
open ArithmeticFunction Finset

/- For each dyadic interval, sift the quartic only up to the input prime p.
   Write S for the number left, L for the sum of the Liouville function on
   the surviving values, and D for their total number of distinct prime
   divisors q with p < q and q^3 ≤ p^4 + 162. The finite inequality below
   gives 2P ≥ S - L - 2D, where P counts prime outputs among the survivors. -/

/-- The sifted set is nonempty at arbitrarily large scales. -/
def H1 : Prop :=
  ∀ b : ℕ, ∃ k : ℕ, b ≤ k ∧
    ((Ico (2^k) (2^(k+1))).filter fun p : ℕ =>
      p.Prime ∧ p < (p^4 + 162).minFac).Nonempty

/-- A one-sided bound on the parity bias, allowing up to 5/8 even. -/
def H2 : Prop :=
  ∃ a : ℕ, ∀ k : ℕ, a ≤ k →
    let s := (Ico (2^k) (2^(k+1))).filter fun p : ℕ =>
      p.Prime ∧ p < (p^4 + 162).minFac
    4 * (∑ p ∈ s, liouville (p^4 + 162)) ≤ (s.card : ℤ)

/-- An upper bound on divisor incidences in the range just above p. -/
def H3 : Prop :=
  ∃ a : ℕ, ∀ k : ℕ, a ≤ k →
    let s := (Ico (2^k) (2^(k+1))).filter fun p : ℕ =>
      p.Prime ∧ p < (p^4 + 162).minFac
    3 * (∑ p ∈ s, (((p^4 + 162).primeFactors.filter fun q =>
      p < q ∧ q^3 ≤ p^4 + 162).card : ℤ)) ≤ (s.card : ℤ)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/reductions/oeis-a000978.R1.H2.R2.H3.R1.lean#L42-L51 (via LTS Wiki)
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

/-- Odd multiplicity leaves just two possibilities. A prime contributes to P.
    Otherwise there are at least three factors and the least one contributes to D. -/
lemma parity_bound {p n : ℕ} (hn : 1 < n) (hs : p < n.minFac) :
    (1 : ℤ) ≤ liouville n +
      2 * ((n.primeFactors.filter fun q => p < q ∧ q^3 ≤ n).card : ℤ) +
      2 * (if n.Prime then 1 else 0) := by
  rw [liouville_apply (by omega : n ≠ 0)]
  rcases Nat.even_or_odd (cardFactors n) with he | ho
  · rw [he.neg_one_pow]
    split <;> omega
  rw [ho.neg_one_pow]
  by_cases hp : n.Prime
  · rw [if_pos hp]
    omega
  rw [if_neg hp]
  have hne : cardFactors n ≠ 1 := mt cardFactors_eq_one_iff_prime.mp hp
  obtain ⟨j, hj⟩ := ho
  have hlen : 3 ≤ n.primeFactorsList.length := by
    rw [← cardFactors_apply]
    omega
  have hcube : n.minFac ^ 3 ≤ n :=
    (Nat.pow_le_pow_right (Nat.minFac_pos n) hlen).trans (minFac_pow_length n (by omega))
  have hq : n.minFac ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n, by omega⟩
  have hpos : 0 < (n.primeFactors.filter fun q => p < q ∧ q^3 ≤ n).card :=
    Finset.card_pos.mpr ⟨n.minFac, mem_filter.mpr ⟨hq, hs, hcube⟩⟩
  omega

/-- A finite inequality valid for any sifted family, without distribution assumptions. -/
lemma count_bound (s : Finset ℕ) (f : ℕ → ℕ) (h : ∀ p ∈ s, 1 < f p ∧ p < (f p).minFac) :
    (s.card : ℤ) ≤ (∑ p ∈ s, liouville (f p)) +
      2 * (∑ p ∈ s, (((f p).primeFactors.filter fun q => p < q ∧ q^3 ≤ f p).card : ℤ)) +
      2 * ((s.filter fun p => (f p).Prime).card : ℤ) := by
  have ha := Finset.sum_le_sum (s := s) (fun p hp => parity_bound (h p hp).1 (h p hp).2)
  simpa only [sum_const, nsmul_eq_mul, mul_one, sum_add_distrib, ← Finset.mul_sum,
    sum_boole] using ha

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a160031.main := by
  rintro h₁ ⟨a, h₂⟩ ⟨b, h₃⟩
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨k, hk, hne⟩ := h₁ (N + a + b)
  let s := (Ico (2^k) (2^(k+1))).filter fun p : ℕ =>
    p.Prime ∧ p < (p^4 + 162).minFac
  have hs : 0 < s.card := card_pos.mpr hne
  specialize h₂ k (by omega)
  specialize h₃ k (by omega)
  have hc := count_bound s (fun p => p^4 + 162) (by
    intro p hp
    exact ⟨by omega, (mem_filter.mp hp).2.2⟩)
  have hcount : s.card ≤ 24 * (s.filter fun p => (p^4 + 162).Prime).card := by
    dsimp only [s] at h₂ h₃ hc ⊢
    omega
  have hpos : 0 < (s.filter fun p => (p^4 + 162).Prime).card := by omega
  obtain ⟨p, hp⟩ := card_pos.mp hpos
  obtain ⟨hp', hf⟩ := mem_filter.mp hp
  obtain ⟨hI, hpq⟩ := mem_filter.mp hp'
  have hpow : k < 2^k := Nat.lt_two_pow_self
  exact ⟨p, ⟨hpq.1, hf⟩, lt_of_lt_of_le (by omega : N < 2^k) (mem_Ico.mp hI).1⟩

end OMA.R_oeis_a160031_R2
