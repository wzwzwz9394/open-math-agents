import OMAStatements.S_oeis_a160024

-- Reduction of OEIS A160024. Credit: @teamwong111
-- S(X) consists of odd primes p up to X for which every prime divisor of
-- F(p) = p^4 + 14722 exceeds p. Count two kinds of prime divisors, with
-- each distinct divisor counted once per input. The estimates allow
-- bounded additive errors and do not require an asymptotic for S(X).

namespace OMA.R_oeis_a160024_R2

-- Unbounded supply of sifted inputs, allowing composite values of F.
def H1 : Prop :=
  ∀ k : ℕ, ∃ X : ℕ, k <
    ((Finset.Iic X).filter fun p => 2 < p ∧ p.Prime ∧ p < (p ^ 4 + 14722).minFac).card

-- Mean number of prime divisors congruent to 1 modulo 4.
def H2 : Prop :=
  ∃ C : ℕ, ∀ X : ℕ,
    let s := (Finset.Iic X).filter fun p => 2 < p ∧ p.Prime ∧ p < (p ^ 4 + 14722).minFac
    3 * (∑ p ∈ s, ((p ^ 4 + 14722).primeFactors.filter fun q => q % 4 = 1).card)
      ≤ 2 * s.card + C

-- Mean number of prime divisors congruent to 3 modulo 4 up to the cube root.
def H3 : Prop :=
  ∃ C : ℕ, ∀ X : ℕ,
    let s := (Finset.Iic X).filter fun p => 2 < p ∧ p.Prime ∧ p < (p ^ 4 + 14722).minFac
    4 * (∑ p ∈ s, ((p ^ 4 + 14722).primeFactors.filter fun q =>
      q % 4 = 3 ∧ q ^ 3 ≤ p ^ 4 + 14722).card) ≤ s.card + C

-- If a composite has no prime factor up to its cube root, division by
-- the least prime factor leaves a prime.
lemma prime_cofactor {n : ℕ} (hn : 1 < n) (hc : ¬ n.Prime) (h : n < n.minFac ^ 3) :
    (n / n.minFac).Prime := by
  have hm := Nat.minFac_prime hn.ne'
  have hr := (Nat.minFac_le_div (by omega : 0 < n) hc)
  have hd := Nat.div_dvd_of_dvd (Nat.minFac_dvd n)
  by_contra hr'
  have hr2 := hm.two_le.trans hr
  have hmin := Nat.minFac_le_of_dvd
    (Nat.minFac_prime (by omega : n / n.minFac ≠ 1)).two_le
    ((Nat.minFac_dvd _).trans hd)
  have hs := Nat.minFac_sq_le_self (by omega : 0 < n / n.minFac) hr'
  apply h.not_ge
  calc
    n.minFac ^ 3 = n.minFac * n.minFac ^ 2 := by ring
    _ ≤ n.minFac * (n / n.minFac) :=
      Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hmin 2).trans hs)
    _ = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)

lemma residue_pair (a b : ℕ) (h : (a * b) % 4 = 3) :
    a % 4 = 1 ∨ (a % 4 = 3 ∧ b % 4 = 1) := by
  rw [Nat.mul_mod] at h
  have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  rcases ha with ha | ha | ha | ha <;> rw [ha] at h <;> omega

-- Every composite n congruent to 3 modulo 4 contributes to at least one sum.
lemma divisor_cover {n : ℕ} (hmod : n % 4 = 3) (hc : ¬ n.Prime) :
    1 ≤ (n.primeFactors.filter fun q => q % 4 = 1).card +
      (n.primeFactors.filter fun q => q % 4 = 3 ∧ q ^ 3 ≤ n).card := by
  have hn : 1 < n := by omega
  have hm : n.minFac ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hn.ne', Nat.minFac_dvd n, by omega⟩
  have hmul := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  rcases residue_pair n.minFac (n / n.minFac) (by rw [hmul, hmod]) with h1 | ⟨h3, h1⟩
  · exact Nat.le_add_right_of_le (Finset.card_pos.mpr
      ⟨n.minFac, Finset.mem_filter.mpr ⟨hm, h1⟩⟩)
  · by_cases hsmall : n.minFac ^ 3 ≤ n
    · exact Nat.le_add_left_of_le (Finset.card_pos.mpr
        ⟨n.minFac, Finset.mem_filter.mpr ⟨hm, h3, hsmall⟩⟩)
    · have hr : n / n.minFac ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨prime_cofactor hn hc (lt_of_not_ge hsmall),
          Nat.div_dvd_of_dvd (Nat.minFac_dvd n), by omega⟩
      exact Nat.le_add_right_of_le (Finset.card_pos.mpr
        ⟨n / n.minFac, Finset.mem_filter.mpr ⟨hr, h1⟩⟩)

lemma quartic_mod {p : ℕ} (hp : p.Prime) (h : 2 < p) : (p ^ 4 + 14722) % 4 = 3 := by
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  have hr : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rw [Nat.add_mod, Nat.pow_mod]
  rcases hr with hr | hr <;> rw [hr]

-- Finite quantitative bound, valid without any of the three estimates.
lemma sifted_bound (s : Finset ℕ) (hs : ∀ p ∈ s, 2 < p ∧ p.Prime) :
    s.card ≤ (s.filter fun p => (p ^ 4 + 14722).Prime).card +
      (∑ p ∈ s, ((p ^ 4 + 14722).primeFactors.filter fun q => q % 4 = 1).card) +
      (∑ p ∈ s, ((p ^ 4 + 14722).primeFactors.filter fun q =>
        q % 4 = 3 ∧ q ^ 3 ≤ p ^ 4 + 14722).card) := by
  rw [Finset.card_eq_sum_ones s, Finset.card_eq_sum_ite (Finset.filter_subset _ s),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hgt, hprime⟩ := hs p hp
  simp only [Finset.mem_filter, hp, true_and]
  by_cases hf : (p ^ 4 + 14722).Prime
  · rw [if_pos hf]
    exact Nat.le_add_right_of_le (Nat.le_add_right _ _)
  · rw [if_neg hf, zero_add]
    exact divisor_cover (quartic_mod hprime hgt) hf

-- The two incidence bounds leave at least one twelfth, up to a bounded error.
lemma combine {N P U V A B : ℕ} (hc : N ≤ P + U + V)
    (ha : 3 * U ≤ 2 * N + A) (hb : 4 * V ≤ N + B) :
    N ≤ 12 * P + 4 * A + 3 * B := by omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a160024.main := by
  rintro supply ⟨A, ha⟩ ⟨B, hb⟩
  rw [Set.infinite_iff_exists_gt]
  intro a
  obtain ⟨X, hx⟩ := supply (12 * (a + 1) + 4 * A + 3 * B)
  let s := (Finset.Iic X).filter fun p => 2 < p ∧ p.Prime ∧ p < (p ^ 4 + 14722).minFac
  have hs (p : ℕ) (hp : p ∈ s) : 2 < p ∧ p.Prime := by
    obtain ⟨_, hgt, hpr, _⟩ := Finset.mem_filter.mp hp
    exact ⟨hgt, hpr⟩
  have hc := combine (sifted_bound s hs) (ha X) (hb X)
  change 12 * (a + 1) + 4 * A + 3 * B < s.card at hx
  by_contra h
  have sub : (s.filter fun p => (p ^ 4 + 14722).Prime) ⊆ Finset.Iic a := by
    intro p hp
    obtain ⟨hps, hpf⟩ := Finset.mem_filter.mp hp
    apply Finset.mem_Iic.mpr
    apply le_of_not_gt
    intro hgt
    apply h
    refine ⟨p, ⟨(hs p hps).2, ?_⟩, hgt⟩
    rw [add_assoc]
    exact hpf
  have hcard := Finset.card_le_card sub
  rw [Nat.card_Iic] at hcard
  omega

end OMA.R_oeis_a160024_R2
