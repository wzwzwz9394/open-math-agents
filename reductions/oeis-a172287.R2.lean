import OMAStatements.S_oeis_a172287

/-!
# A172287 from parity estimates on two sifted linear forms

Credit: @teamwong111
The progression from the earlier notes of @Solfanbtc and @hafidh561
forces the unwanted output to be composite. Write q = 2p - 3. Start
with all integers in that progression and sieve both p and q, with
cutoff q^(2/9). The reciprocal exponent 9/2 leaves room for a sieve
of dimension two while keeping at most four factors on each side.

The unsigned tasks are nonemptiness and control of the three-factor
exceptions, counted with multiplicity in each number. The two signed
tasks bound the marginal and joint Liouville sums on the same set.
Only the joint estimate needs to hold on a subsequence. None of the
four hypotheses requires primality of either linear form as input.
-/

namespace OMA.R_oeis_a172287_R2

open Finset ArithmeticFunction

/-- The dimension-two sifted set is eventually nonempty. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ X : ℕ, A ≤ X →
    0 < ((Ico X (2 * X)).filter (fun p : ℕ =>
      p % 7 = 3 ∧ (2 * p - 3) ^ 2 < (p * (2 * p - 3)).minFac ^ 9)).card

/-- Upper bound for the union of the two three-factor exceptions. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ X : ℕ, A ≤ X →
    let R := (Ico X (2 * X)).filter (fun p : ℕ =>
      p % 7 = 3 ∧ (2 * p - 3) ^ 2 < (p * (2 * p - 3)).minFac ^ 9)
    9 * (R.filter (fun p => cardFactors p = 3 ∨ cardFactors (2 * p - 3) = 3)).card
      ≤ 2 * R.card

/-- One-sided estimate for the sum of the two individual signs. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ X : ℕ, A ≤ X →
    let R := (Ico X (2 * X)).filter (fun p : ℕ =>
      p % 7 = 3 ∧ (2 * p - 3) ^ 2 < (p * (2 * p - 3)).minFac ^ 9)
    20 * (∑ p ∈ R, (liouville p + liouville (2 * p - 3))) ≤ (R.card : ℤ)

/-- The joint sign is not too negatively biased on arbitrarily late blocks. -/
def H4 : Prop :=
  ∀ B : ℕ, ∃ X : ℕ, B < X ∧
    let R := (Ico X (2 * X)).filter (fun p : ℕ =>
      p % 7 = 3 ∧ (2 * p - 3) ^ 2 < (p * (2 * p - 3)).minFac ^ 9);
    -(R.card : ℤ) ≤ 20 * (∑ p ∈ R, liouville (p * (2 * p - 3)))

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

lemma at_most_four {m n y : ℕ} (hm : 1 < m) (hd : m ∣ n)
    (hy : m ≤ y) (hs : y ^ 2 < n.minFac ^ 9) : cardFactors m ≤ 4 := by
  have hmin := Nat.minFac_le_of_dvd (Nat.minFac_prime hm.ne').two_le
    (dvd_trans (Nat.minFac_dvd m) hd)
  by_contra! h
  have h5 : m.minFac ^ 5 ≤ m :=
    (Nat.pow_le_pow_right (Nat.minFac_pos m) h).trans (minFac_pow_length m (by omega))
  have h10 : m.minFac ^ 10 ≤ y ^ 2 := by
    rw [show 10 = 5 * 2 by decide, pow_mul]
    exact Nat.pow_le_pow_left (h5.trans hy) _
  exact hs.not_ge ((Nat.pow_le_pow_left hmin 9).trans
    ((Nat.pow_le_pow_right (Nat.minFac_pos m) (by decide : 9 ≤ 10)).trans h10))

/-- The product of the two odd-factor indicators is exact apart from
the possible three-factor terms. -/
lemma parity_bound {p q : ℕ} (hp : 1 < p) (hq : 1 < q)
    (h1 : cardFactors p ≤ 4) (h2 : cardFactors q ≤ 4) :
    (1 : ℤ) - (liouville p + liouville q) + liouville (p * q) ≤
      4 * (if p.Prime ∧ q.Prime then 1 else 0) +
      4 * (if cardFactors p = 3 ∨ cardFactors q = 3 then 1 else 0) := by
  have hp' := cardFactors_pos_iff_one_lt.mpr hp
  have hq' := cardFactors_pos_iff_one_lt.mpr hq
  simp only [liouville_apply_mul, liouville_apply (show p ≠ 0 by omega),
    liouville_apply (show q ≠ 0 by omega), ← cardFactors_eq_one_iff_prime]
  interval_cases cardFactors p <;> interval_cases cardFactors q <;> decide

lemma count_pairs (R : Finset ℕ)
    (hr : ∀ p ∈ R, 3 < p ∧ (2 * p - 3) ^ 2 < (p * (2 * p - 3)).minFac ^ 9) :
    (R.card : ℤ) - (∑ p ∈ R, (liouville p + liouville (2 * p - 3))) +
      (∑ p ∈ R, liouville (p * (2 * p - 3))) ≤
    4 * ((R.filter (fun p => p.Prime ∧ (2 * p - 3).Prime)).card : ℤ) +
    4 * ((R.filter (fun p => cardFactors p = 3 ∨ cardFactors (2 * p - 3) = 3)).card : ℤ) := by
  have bound : (∑ p ∈ R, ((1 : ℤ) - (liouville p + liouville (2 * p - 3)) +
      liouville (p * (2 * p - 3)))) ≤ ∑ p ∈ R,
        (4 * (if p.Prime ∧ (2 * p - 3).Prime then 1 else 0) +
         4 * (if cardFactors p = 3 ∨ cardFactors (2 * p - 3) = 3 then 1 else 0)) := by
    apply sum_le_sum
    intro p hp
    obtain ⟨h, hs⟩ := hr p hp
    have h1 : 1 < p := by omega
    have h2 : 1 < 2 * p - 3 := by omega
    exact parity_bound h1 h2
      (at_most_four h1 (dvd_mul_right _ _) (by omega) hs)
      (at_most_four h2 (dvd_mul_left _ _) le_rfl hs)
  simpa only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
    mul_one, ← Finset.mul_sum, sum_boole] using bound

lemma forced_composite (p : ℕ) (hp : 3 < p) (h : p % 7 = 3) :
    ¬ (3 * p - 2).Prime := by
  have hd : 7 ∣ 3 * p - 2 := ⟨(3 * p - 2) / 7, by omega⟩
  intro ht
  have := (Nat.dvd_prime_two_le ht (by decide : 2 ≤ 7)).mp hd
  omega

/-- A quantitative consequence on each block satisfying the three bounds. -/
lemma block_bound (R : Finset ℕ)
    (hr : ∀ p ∈ R, 3 < p ∧ (2 * p - 3) ^ 2 < (p * (2 * p - 3)).minFac ^ 9)
    (ht : 9 * (R.filter (fun p => cardFactors p = 3 ∨ cardFactors (2 * p - 3) = 3)).card
      ≤ 2 * R.card)
    (hs : 20 * (∑ p ∈ R, (liouville p + liouville (2 * p - 3))) ≤ (R.card : ℤ))
    (hc : -(R.card : ℤ) ≤ 20 * (∑ p ∈ R, liouville (p * (2 * p - 3)))) :
    R.card ≤ 360 * (R.filter (fun p => p.Prime ∧ (2 * p - 3).Prime)).card := by
  have := count_pairs R hr
  omega

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a172287.main := by
  rintro ⟨A, ha⟩ ⟨B, hb⟩ ⟨C, hc⟩ hd
  apply Set.infinite_iff_exists_gt.mpr
  intro b
  obtain ⟨X, hX, hcorr⟩ := hd (A + B + C + b + 3)
  let R := (Ico X (2 * X)).filter (fun p : ℕ =>
    p % 7 = 3 ∧ (2 * p - 3) ^ 2 < (p * (2 * p - 3)).minFac ^ 9)
  have hR : ∀ p ∈ R, 3 < p ∧ (2 * p - 3) ^ 2 < (p * (2 * p - 3)).minFac ^ 9 := by
    intro p hp
    obtain ⟨hi, _, hs⟩ := mem_filter.mp hp
    exact ⟨lt_of_lt_of_le (by omega : 3 < X) (mem_Ico.mp hi).1, hs⟩
  have hn : 0 < R.card := ha X (by omega)
  have hcount := block_bound R hR (hb X (by omega)) (hc X (by omega)) hcorr
  have hpos : 0 < (R.filter (fun p => p.Prime ∧ (2 * p - 3).Prime)).card := by omega
  obtain ⟨p, hp⟩ := card_pos.mp hpos
  obtain ⟨hpR, prime, shifted⟩ := mem_filter.mp hp
  obtain ⟨hi, h7, _⟩ := mem_filter.mp hpR
  have hlow := (mem_Ico.mp hi).1
  exact ⟨p, ⟨prime, Or.inl ⟨shifted, forced_composite p (by omega) h7⟩⟩, by omega⟩

end OMA.R_oeis_a172287_R2
