import OMAReductions.R_Erdos10_erdos_10_variants_granville_soundararajan_odd_R2

namespace OMA.R_Erdos10_erdos_10_variants_granville_soundararajan_odd_R2_H1_R1

/- For each n that escapes the two-power test, form the distinct remainders m ≥ 2
   after removing three distinct even powers of two. Sieve these first up to the
   sixth root of n, then up to the cube root. The first count supplies a common
   scale for a lower bound on the second count and an upper bound on products pq.
   The cube cutoff ensures that these products exhaust the composite survivors. -/

/-- Below 905 a single power suffices for every composite 4k + 9. -/
def H1 : Prop :=
  ∀ k : Fin 224, (4 * k.val + 9).Prime ∨
    ∃ e : Fin 10, (4 * k.val + 9 - 2 ^ e.val).Prime

/-- More than a third of the first sieve's survivors pass the second sieve. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 4 = 1 → 905 ≤ n → n ∉ Erdos10.sumPrimeAndTwoPows 2 →
    let triples := (Finset.Icc 1 (Nat.log 2 n)).powersetCard 3
    let A := (triples.image fun s => n - ∑ i ∈ s, 2 ^ i).filter (fun m => 2 ≤ m)
    (A.filter fun m => n < m.minFac ^ 6).card <
      3 * (A.filter fun m => n < m.minFac ^ 3).card

open scoped Classical in
/-- Products of two primes above the cube root account for at most a third
of the first sieve's survivors. The two prime factors may coincide. -/
def H3 : Prop :=
  ∀ n : ℕ, n % 4 = 1 → 905 ≤ n → n ∉ Erdos10.sumPrimeAndTwoPows 2 →
    let triples := (Finset.Icc 1 (Nat.log 2 n)).powersetCard 3
    let A := (triples.image fun s => n - ∑ i ∈ s, 2 ^ i).filter (fun m => 2 ≤ m)
    3 * (A.filter fun m => ∃ p q : ℕ,
      p.Prime ∧ q.Prime ∧ n < p ^ 3 ∧ p ≤ q ∧ m = p * q).card ≤
        (A.filter fun m => n < m.minFac ^ 6).card

/-- Trial division up to 30 suffices in this range. For small inputs stop
before the input itself so that a prime never divides the factorial. -/
lemma prime_of_trial_division (m : ℕ) (h : m < 905) (hm : 2 ≤ m)
    (hg : m.Coprime (Nat.factorial (min 30 (m - 1)))) : m.Prime := by
  have hmin := (Nat.coprime_factorial_iff (by omega : m ≠ 1)).mp hg
  by_contra hc
  have hlt := (Nat.not_prime_iff_minFac_lt hm).mp hc
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < m) hc
  have hbound : 31 ^ 2 ≤ m.minFac ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem initial_range : H1 := by
  let test := fun m : ℕ => 2 ≤ m ∧ m.Coprime (Nat.factorial (min 30 (m - 1)))
  have check : ∀ k : Fin 224, test (4 * k.val + 9) ∨
      ∃ e : Fin 10, test (4 * k.val + 9 - 2 ^ e.val) := by
    dsimp only [test]
    decide +kernel
  intro k
  rcases check k with h | ⟨e, he⟩
  · exact Or.inl (prime_of_trial_division _ (by omega) h.1 h.2)
  · have bound : 4 * k.val + 9 - 2 ^ e.val < 905 :=
      lt_of_le_of_lt (Nat.sub_le _ _) (by omega)
    exact Or.inr ⟨e, prime_of_trial_division _ bound he.1 he.2⟩

lemma rough_composite (n m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n)
    (hr : n < m.minFac ^ 3) (hc : ¬ m.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n < p ^ 3 ∧ p ≤ q ∧ m = p * q := by
  obtain ⟨q, hq⟩ := Nat.minFac_dvd m
  have hp := Nat.minFac_prime (show m ≠ 1 by omega)
  have hq2 : 2 ≤ q := by
    have hlt := (Nat.not_prime_iff_minFac_lt hm).mp hc
    by_contra! h
    rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl <;> simp at hq <;> omega
  have hd : q ∣ m := ⟨m.minFac, hq.trans (mul_comm _ _)⟩
  have hle := Nat.minFac_le_of_dvd hq2 hd
  refine ⟨m.minFac, q, hp, ?_, hr, hle, hq⟩
  by_contra hnp
  have hmin : m.minFac ≤ q.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : q ≠ 1)).two_le
      ((Nat.minFac_dvd q).trans hd)
  have hsq : m.minFac ^ 2 ≤ q :=
    (Nat.pow_le_pow_left hmin 2).trans (Nat.minFac_sq_le_self (by omega) hnp)
  exact (not_lt_of_ge (calc
    m.minFac ^ 3 = m.minFac * m.minFac ^ 2 := by ring
    _ ≤ m.minFac * q := Nat.mul_le_mul_left _ hsq
    _ = m := hq.symm
    _ ≤ n := hmn)) hr

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos10_erdos_10_variants_granville_soundararajan_odd_R2.H1 := by
  classical
  intro h1 h2 h3 n hmod hn hc
  by_cases hsmall : n < 905
  · let k : Fin 224 := ⟨(n - 9) / 4, by omega⟩
    have hk : 4 * k.val + 9 = n := by dsimp [k]; omega
    have ht := h1 k
    rw [hk] at ht
    obtain ⟨e, he⟩ := ht.resolve_left hc
    have := he.two_le
    refine ⟨n - 2 ^ e.val, e.val ::ₘ 0, he, by simp, ?_⟩
    simp only [Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons,
      Multiset.sum_zero, add_zero]
    omega
  by_cases hshort : n ∈ Erdos10.sumPrimeAndTwoPows 2
  · obtain ⟨p, s, hp, hs, he⟩ := hshort
    exact ⟨p, s, hp, by omega, he⟩
  have hlarge : 905 ≤ n := by omega
  let triples := (Finset.Icc 1 (Nat.log 2 n)).powersetCard 3
  let A := (triples.image fun s => n - ∑ i ∈ s, 2 ^ i).filter (fun m => 2 ≤ m)
  let R := A.filter fun m => n < m.minFac ^ 3
  let B := A.filter fun m => ∃ p q : ℕ,
    p.Prime ∧ q.Prime ∧ n < p ^ 3 ∧ p ≤ q ∧ m = p * q
  have hcount : 3 * B.card < 3 * R.card :=
    lt_of_le_of_lt (h3 n hmod hlarge hshort) (h2 n hmod hlarge hshort)
  obtain ⟨m, hm, hmb⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card (show B.card < R.card by omega)
  obtain ⟨ha, hr⟩ := Finset.mem_filter.mp hm
  obtain ⟨hi, hm2⟩ := Finset.mem_filter.mp ha
  obtain ⟨s, hs, he⟩ := Finset.mem_image.mp hi
  have hp : m.Prime := by
    by_contra hcomp
    exact hmb (Finset.mem_filter.mpr ⟨ha, rough_composite n m hm2 (by omega) hr hcomp⟩)
  refine ⟨m, s.val, hp, ?_, ?_⟩
  · change s.card ≤ 3
    exact (Finset.mem_powersetCard.mp hs).2.le
  · change m + (∑ i ∈ s, 2 ^ i) = n
    omega

end OMA.R_Erdos10_erdos_10_variants_granville_soundararajan_odd_R2_H1_R1
