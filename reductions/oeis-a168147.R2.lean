import OMAStatements.S_oeis_a168147

-- Reduction oeis-a168147.R2 of A168147: Primes of the form 10*n^3 + 1.
-- Credit: @teamwong111

namespace OMA.R_oeis_a168147_R2

open Finset

/- Sift the values m = 10*n^3 + 1 at the seventh root of m. Count prime
   factors with multiplicity throughout, so a square p^2 contributes twice
   to the count of factors at most the square root.

   The first estimate only asks for rough values. The second concerns
   divisibility by small prime powers, and the third is a one-sided bound
   on the parity bias. None of the estimates prescribes a prime value. -/

/-- Arbitrarily large blocks contain a value with no prime factor ≤ m^(1/7).
    On paper this follows from Greaves, Sieves in Number Theory, p. 173
    (doi:10.1007/978-3-662-04658-6_6). The reciprocal polynomial is Eisenstein
    at 2 and the original polynomial has constant term 1. Apply the sieve with
    s = 9/4 up to Y, so each surviving prime factor p has p^7 ≥ Y^(28/9),
    eventually greater than 10 Y^3 + 1. Take X = n - 1 for unbounded such n. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ X : ℕ, B ≤ X ∧
    ((Ioc X (2 * X)).filter (fun n =>
      10 * n ^ 3 + 1 < (10 * n ^ 3 + 1).minFac ^ 7)).Nonempty

/-- The mean number of small prime factors in the sifted set is at most 4/3. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ X : ℕ, A ≤ X →
    let f := fun n : ℕ => 10 * n ^ 3 + 1
    let R := (Ioc X (2 * X)).filter (fun n => f n < (f n).minFac ^ 7)
    3 * (∑ n ∈ R, ((f n).primeFactorsList.filter
      (fun p => decide (p ^ 2 ≤ f n))).length) ≤ 4 * R.card

/-- At least two fifths of the sifted values have an odd number of factors. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ X : ℕ, A ≤ X →
    let f := fun n : ℕ => 10 * n ^ 3 + 1
    let R := (Ioc X (2 * X)).filter (fun n => f n < (f n).minFac ^ 7)
    2 * R.card ≤ 5 * (∑ n ∈ R, (f n).primeFactorsList.length % 2)

/-- Two occurrences above the square root would have product greater than m. -/
lemma large_count (m : ℕ) (hm : 1 < m) :
    (m.primeFactorsList.filter (fun p => !decide (p ^ 2 ≤ m))).length ≤ 1 := by
  let big := fun p : ℕ => !decide (p ^ 2 ≤ m)
  have hd : (m.primeFactorsList.filter big).prod ∣ m :=
    (List.filter_sublist.prod_dvd_prod).trans
      (dvd_of_eq (Nat.prod_primeFactorsList (by omega : m ≠ 0)))
  change (m.primeFactorsList.filter big).length ≤ 1
  match he : m.primeFactorsList.filter big with
  | [] => simp
  | [p] => simp
  | p :: q :: l =>
    have hp : p ∈ m.primeFactorsList.filter big := by rw [he]; simp
    have hq : q ∈ m.primeFactorsList.filter big := by rw [he]; simp
    have hp' : m < p ^ 2 := by simpa [big] using (List.mem_filter.mp hp).2
    have hq' : m < q ^ 2 := by simpa [big] using (List.mem_filter.mp hq).2
    rw [he, List.prod_cons, List.prod_cons, ← mul_assoc] at hd
    have hle := Nat.le_of_dvd (by omega : 0 < m) ((dvd_mul_right (p * q) l.prod).trans hd)
    rcases le_total p q with h | h
    · exact False.elim ((not_lt_of_ge (Nat.mul_le_mul_left p h))
        (by rw [← pow_two]; exact hle.trans_lt hp'))
    · exact False.elim ((not_lt_of_ge (Nat.mul_le_mul_right q h))
        (by rw [← pow_two]; exact hle.trans_lt hq'))

/-- A composite with an odd number of prime factors has at least three,
    of which at least two are at most its square root. -/
lemma composite_count (m : ℕ) (hm : 1 < m) (hc : ¬ m.Prime) :
    1 + m.primeFactorsList.length % 2 ≤
      (m.primeFactorsList.filter (fun p => decide (p ^ 2 ≤ m))).length := by
  have hzero : m.primeFactorsList.length ≠ 0 := by
    rw [Ne, List.length_eq_zero_iff, Nat.primeFactorsList_eq_nil]
    omega
  have hone : m.primeFactorsList.length ≠ 1 := by
    intro h
    obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp h
    have hpm := Nat.prod_primeFactorsList (by omega : m ≠ 0)
    rw [hp, List.prod_singleton] at hpm
    apply hc
    apply Nat.prime_of_mem_primeFactorsList (n := m)
    rw [hp, hpm]
    simp
  have hlen := List.length_eq_length_filter_add (l := m.primeFactorsList)
    (fun p => decide (p ^ 2 ≤ m))
  have hlarge := large_count m hm
  omega

/-- A quantitative form of the sieve inequality, independent of the cubic. -/
lemma prime_count (R : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ n ∈ R, 1 < f n)
    (hs : 3 * (∑ n ∈ R, ((f n).primeFactorsList.filter
      (fun p => decide (p ^ 2 ≤ f n))).length) ≤ 4 * R.card)
    (ho : 2 * R.card ≤ 5 * (∑ n ∈ R, (f n).primeFactorsList.length % 2)) :
    R.card ≤ 30 * (R.filter (fun n => (f n).Prime)).card := by
  have h : (∑ n ∈ R, (1 + (f n).primeFactorsList.length % 2)) ≤
      ∑ n ∈ R, (((f n).primeFactorsList.filter
        (fun p => decide (p ^ 2 ≤ f n))).length + 2 * (if (f n).Prime then 1 else 0)) := by
    apply sum_le_sum
    intro n hn
    by_cases hprime : (f n).Prime
    · rw [if_pos hprime]
      omega
    · simpa [hprime] using composite_count (f n) (hf n hn) hprime
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← card_filter] at h
  simp only [sum_const, smul_eq_mul, mul_one] at h
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a168147.main := by
  rintro h1 ⟨A, h2⟩ ⟨C, h3⟩
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨X, hX, hr⟩ := h1 (max B (max A C))
  let f := fun n : ℕ => 10 * n ^ 3 + 1
  let R := (Ioc X (2 * X)).filter (fun n => f n < (f n).minFac ^ 7)
  have hx (n : ℕ) (hn : n ∈ R) : X < n := (mem_Ioc.mp (mem_filter.mp hn).1).1
  have hg (n : ℕ) (hn : n ∈ R) : n < f n := by
    have := Nat.le_self_pow (by decide : 3 ≠ 0) n
    unfold f
    omega
  have hb := prime_count R f (fun n hn => lt_of_le_of_lt (by have := hx n hn; omega) (hg n hn))
    (h2 X (by omega)) (h3 X (by omega))
  have hrpos : 0 < R.card := card_pos.mpr hr
  have hp : 0 < (R.filter (fun n => (f n).Prime)).card := by omega
  obtain ⟨n, hn, hprime⟩ := filter_nonempty_iff.mp (card_pos.mp hp)
  exact ⟨f n, ⟨hprime, n, rfl⟩, lt_trans (by have := hx n hn; omega) (hg n hn)⟩

end OMA.R_oeis_a168147_R2
