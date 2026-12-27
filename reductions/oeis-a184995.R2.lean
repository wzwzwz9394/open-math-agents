import OMAStatements.S_oeis_a184995

-- Reduction oeis-a184995.R2 of A184995: Irregular triangle T, read by rows, in which row n lists the primes p <= n such that 2n-p is also prime.
-- Credit: @teamwong111
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a184995_R2

/-!
For N = 2n, keep the complements m of primes that have no prime factor
at most the cube root of N. A composite survivor has exactly two prime
factors counted with multiplicity. Counting these by their ordered sizes
a ≤ b gives an exact correction, including when a = b.

The two open estimates use the same scale, with the local factors for
odd primes dividing N. The first counts sifted shifts of primes. The
second counts representations N = p + ab with all three variables prime.
Their strict separation suffices. The numerical constant is a choice of
threshold for the estimates, and no asymptotic formula is assumed.
-/

open Finset

/-- Lower bound for the count after removing small prime divisors. -/
def H1 : Prop :=
  ∀ n : ℕ, 100 ≤ n →
    let N := 2 * n
    let S := (Icc 2 (N - 2)).filter fun m => (N - m).Prime ∧ N < m.minFac ^ 3
    3 * (n : ℝ) * (∏ r ∈ N.primeFactors.erase 2, ((r : ℝ) - 1) / (r - 2 : ℝ)) <
      (S.card : ℝ) * Real.log N ^ 2

/-- Upper bound for the bilinear count, counting a square once. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 ≤ n →
    let N := 2 * n
    let T := (N.primesLE ×ˢ N.primesLE).filter fun x =>
      x.1 ≤ x.2 ∧ N < x.1 ^ 3 ∧ x.1 * x.2 ∈ Icc 2 (N - 2) ∧ (N - x.1 * x.2).Prime
    (T.card : ℝ) * Real.log N ^ 2 ≤
      3 * (n : ℝ) * (∏ r ∈ N.primeFactors.erase 2, ((r : ℝ) - 1) / (r - 2 : ℝ))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/oeis-a078611.R3.lean#L21-L43 (via LTS Wiki)
lemma composite_below_cube {n : ℕ} (hn : 1 < n) (hcomp : ¬ n.Prime)
    (hcube : n < n.minFac ^ 3) :
    ∃ b, b.Prime ∧ n.minFac ≤ b ∧ n = n.minFac * b := by
  let a := n.minFac
  let b := n / a
  have ha : a.Prime := Nat.minFac_prime (by omega)
  have hab : n = a * b := by
    simpa [a, b, Nat.mul_comm] using (Nat.div_mul_cancel (Nat.minFac_dvd n)).symm
  have hle : a ≤ b := Nat.minFac_le_div (by omega) hcomp
  refine ⟨b, ?_, hle, hab⟩
  by_contra hb
  have hb2 : 2 ≤ b := ha.two_le.trans hle
  have hbn : b ∣ n := ⟨a, hab.trans (Nat.mul_comm a b)⟩
  have hleast : a ≤ b.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : b ≠ 1)).two_le
      ((Nat.minFac_dvd b).trans hbn)
  have hsquare : a ^ 2 ≤ b :=
    (Nat.pow_le_pow_left hleast 2).trans (Nat.minFac_sq_le_self (by omega) hb)
  have hthree : a ^ 3 ≤ n := calc
    a ^ 3 = a * (a ^ 2) := by ring
    _ ≤ a * b := Nat.mul_le_mul_left a hsquare
    _ = n := hab.symm
  exact (not_lt_of_ge hthree) hcube

lemma least_factor {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a ≤ b) :
    (a * b).minFac = a := by
  have hle := Nat.minFac_le_of_dvd ha.two_le (dvd_mul_right a b)
  have hp : (a * b).minFac.Prime :=
    Nat.minFac_prime (by have := ha.two_le.trans (Nat.le_mul_of_pos_right a hb.pos); omega)
  rcases hp.dvd_mul.mp (Nat.minFac_dvd (a * b)) with h | h
  · exact (ha.eq_one_or_self_of_dvd _ h).resolve_left hp.ne_one
  · have := (hb.eq_one_or_self_of_dvd _ h).resolve_left hp.ne_one
    omega

/-- Multiplication bijects the sorted prime pairs with precisely the
composite survivors. This identity holds without either estimate. -/
lemma sieve_identity (N : ℕ) :
    let S := (Icc 2 (N - 2)).filter fun m => (N - m).Prime ∧ N < m.minFac ^ 3
    let T := (N.primesLE ×ˢ N.primesLE).filter fun x =>
      x.1 ≤ x.2 ∧ N < x.1 ^ 3 ∧ x.1 * x.2 ∈ Icc 2 (N - 2) ∧ (N - x.1 * x.2).Prime
    S.card = (S.filter Nat.Prime).card + T.card := by
  intro S T
  have bij : T.card = (S.filter fun m => ¬m.Prime).card := by
    refine card_bij (fun x _ => x.1 * x.2) ?_ ?_ ?_
    · rintro ⟨a, b⟩ h
      simp only [T, mem_filter, mem_product, Nat.mem_primesLE] at h
      obtain ⟨⟨⟨_, ha⟩, _, hb⟩, hab, hc, hm, hp⟩ := h
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hm, hp, by rwa [least_factor ha hb hab]⟩,
        Nat.not_prime_mul ha.ne_one hb.ne_one⟩
    · rintro ⟨a, b⟩ h ⟨c, d⟩ k (he : a * b = c * d)
      simp only [T, mem_filter, mem_product, Nat.mem_primesLE] at h k
      obtain ⟨⟨⟨_, ha⟩, _, hb⟩, hab, _⟩ := h
      obtain ⟨⟨⟨_, hc⟩, _, hd⟩, hcd, _⟩ := k
      have hac : a = c := by
        rw [← least_factor ha hb hab, he, least_factor hc hd hcd]
      subst c
      exact Prod.ext rfl (Nat.mul_left_cancel ha.pos he)
    · intro m h
      simp only [S, mem_filter, mem_Icc] at h
      obtain ⟨⟨⟨hm, hu⟩, hp, hcube⟩, hcomp⟩ := h
      have hmn : m ≤ N := by omega
      obtain ⟨b, hb, hle, he⟩ :=
        composite_below_cube (by omega : 1 < m) hcomp (lt_of_le_of_lt hmn hcube)
      have ha : m.minFac.Prime := Nat.minFac_prime (by omega)
      have hbN : b ≤ N := calc
        b ≤ m.minFac * b := Nat.le_mul_of_pos_left b ha.pos
        _ = m := he.symm
        _ ≤ N := hmn
      refine ⟨(m.minFac, b), ?_, he.symm⟩
      simp only [T, mem_filter, mem_product, Nat.mem_primesLE, ← he]
      exact ⟨⟨⟨hle.trans hbN, ha⟩, hbN, hb⟩, hle, hcube, mem_Icc.mpr ⟨hm, hu⟩, hp⟩
  rw [bij, card_filter_add_card_filter_not]

lemma row_of_pair {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p + q = 2 * n) :
    ∃ r : ℕ, r.Prime ∧ r ≤ n ∧ (2 * n - r).Prime := by
  by_cases hle : p ≤ n
  · exact ⟨p, hp, hle, by rwa [show 2 * n - p = q by omega]⟩
  · exact ⟨q, hq, by omega, by rwa [show 2 * n - q = p by omega]⟩

lemma small_rows :
    ∀ n ∈ Icc 2 99, ∃ p ∈ Icc 2 n, Nat.Prime p ∧ Nat.Prime (2 * n - p) := by
  decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a184995.main := by
  intro lower upper n hn
  by_cases small : n < 100
  · obtain ⟨p, hp, hpp, hq⟩ := small_rows n (mem_Icc.mpr ⟨hn, by omega⟩)
    exact ⟨p, hpp, (mem_Icc.mp hp).2, hq⟩
  have hn' : 100 ≤ n := by omega
  let N := 2 * n
  let S := (Icc 2 (N - 2)).filter fun m => (N - m).Prime ∧ N < m.minFac ^ 3
  let T := (N.primesLE ×ˢ N.primesLE).filter fun x =>
    x.1 ≤ x.2 ∧ N < x.1 ^ 3 ∧ x.1 * x.2 ∈ Icc 2 (N - 2) ∧ (N - x.1 * x.2).Prime
  have gap : (T.card : ℝ) * Real.log N ^ 2 < (S.card : ℝ) * Real.log N ^ 2 :=
    lt_of_le_of_lt (upper n hn') (lower n hn')
  have more : T.card < S.card := by
    by_contra! h
    exact gap.not_ge (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (sq_nonneg _))
  have counts : S.card = (S.filter Nat.Prime).card + T.card := sieve_identity N
  obtain ⟨m, hm⟩ := card_pos.mp (by omega : 0 < (S.filter Nat.Prime).card)
  obtain ⟨hs, hprime⟩ := mem_filter.mp hm
  obtain ⟨hi, hp, _⟩ := mem_filter.mp hs
  have hle := (mem_Icc.mp hi).2
  exact row_of_pair hprime hp (Nat.add_sub_of_le (by omega : m ≤ N))

end OMA.R_oeis_a184995_R2
