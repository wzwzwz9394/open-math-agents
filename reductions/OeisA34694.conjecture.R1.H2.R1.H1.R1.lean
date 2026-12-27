import OMAReductions.R_OeisA34694_conjecture_R1_H2_R1

/-!
# A cube-root sieve and a bilinear count for odd moduli

Use just the candidates 2mk + 1 below m², even in the initial range where
the parent permits a longer progression. Sieve by primes p with p³ ≤ m².
If a surviving integer is composite, its least prime factor p is below m
and the cofactor must be prime, since three factors at least p would
already give a product above m².

The second estimate counts prime pairs in inverse residue classes modulo
2m under a hyperbola. It requires no sieving of the progression and even
allows the second prime to be smaller than the first. The quotient of the
product by 2m recovers the original index, so an upper bound needs no
uniqueness convention for the pairs.
-/

namespace OMA.R_OeisA34694_conjecture_R1_H2_R1_H1_R1

open Finset

private def cutoff (m : ℕ) : ℕ := 4 * m ^ 2 / (5 * m.totient * Nat.log 2 m)

private def sifted (m : ℕ) : Finset ℕ :=
  (Icc 1 (m / 2)).filter fun k =>
    ∀ p ∈ Nat.primesLE m, p ^ 3 ≤ m ^ 2 → ¬ p ∣ 2 * m * k + 1

private def factors (m : ℕ) : Finset ℕ :=
  (Nat.primesLE (m - 1)).filter fun p => m ^ 2 < p ^ 3

private def partners (m p : ℕ) : Finset ℕ :=
  (Nat.primesLE (m ^ 2 / p)).filter fun q => p * q % (2 * m) = 1

private lemma below_square {m k : ℕ} (hm : 5000 < m) (ho : m % 2 = 1)
    (hk : k ≤ m / 2) : 2 * m * k + 1 < m ^ 2 := by
  have h := Nat.mul_le_mul_left m (show 2 * k + 1 ≤ m by omega)
  nlinarith only [h, hm]

private lemma prime_cofactor {n p q : ℕ} (hp : p = n.minFac)
    (he : p * q = n) (hq : 1 < q) (hsmall : n < p ^ 3) : q.Prime := by
  by_contra hc
  have hd : q.minFac ∣ n := he ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd q) p
  have hle : p ≤ q.minFac := by
    rw [hp]
    exact Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : q ≠ 1)).two_le hd
  have hs := (Nat.pow_le_pow_left hle 2).trans
    (Nat.minFac_sq_le_self (by omega : 0 < q) hc)
  have hh : p ^ 3 ≤ n := by
    calc
      _ = p * p ^ 2 := by ring
      _ ≤ p * q := Nat.mul_le_mul_left p hs
      _ = n := he
  exact (not_lt_of_ge hh) hsmall

private def covered (m : ℕ) : Finset ℕ :=
  (factors m).biUnion fun p => (partners m p).image fun q => p * q / (2 * m)

private lemma capture {m k : ℕ} (hm : 5000 < m) (ho : m % 2 = 1)
    (hk : k ∈ sifted m) (hc : ¬ (2 * m * k + 1).Prime) : k ∈ covered m := by
  obtain ⟨hr, hsieve⟩ := mem_filter.mp hk
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hr
  let n := 2 * m * k + 1
  let p := n.minFac
  have hn : 1 < n := by
    have := Nat.mul_le_mul_left (2 * m) hk1
    dsimp [n]
    omega
  have hsq : n < m ^ 2 := below_square hm ho hk2
  have hp : p.Prime := Nat.minFac_prime hn.ne'
  have hd : p ∣ n := Nat.minFac_dvd n
  have hp2 : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega : 0 < n) hc
  have hpm : p < m := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (hp2.trans_lt hsq)
  have hcube : m ^ 2 < p ^ 3 := by
    by_contra! h
    exact hsieve p (Nat.mem_primesLE.mpr ⟨hpm.le, hp⟩) h hd
  obtain ⟨q, he⟩ := hd
  have hq : 1 < q := by
    have hlt : p < n := by
      have := hp.two_le
      nlinarith
    by_contra! h
    have := Nat.mul_le_mul_left p h
    omega
  have hprime := prime_cofactor (p := p) (n := n) rfl he.symm hq (hsq.trans hcube)
  have hmod : n % (2 * m) = 1 := by
    simp only [n, Nat.mul_add_mod, Nat.mod_eq_of_lt (show 1 < 2 * m by omega)]
  have hdiv : n / (2 * m) = k := by
    rw [show n = 1 + 2 * m * k by unfold n; omega, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt (show 1 < 2 * m by omega), zero_add]
  refine mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega, hp⟩, hcube⟩,
    mem_image.mpr ⟨q, mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨?_, hprime⟩, ?_⟩, ?_⟩⟩
  · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by rw [mul_comm, ← he]; exact hsq.le)
  · rwa [← he]
  · rwa [← he]

/-- Lower estimate for the number of indices surviving small prime division. -/
def H1 : Prop :=
  ∀ m : ℕ, 5000 < m → m % 2 = 1 → cutoff m < (sifted m).card

/-- Upper estimate for the sum of prime counts in the inverse classes. -/
def H2 : Prop :=
  ∀ m : ℕ, 5000 < m → m % 2 = 1 →
    (∑ p ∈ factors m, (partners m p).card) ≤ cutoff m

theorem main : H1 → H2 → OMA.R_OeisA34694_conjecture_R1_H2_R1.H1 := by
  intro lower upper m hm ho
  have hcard : (covered m).card ≤ cutoff m := by
    unfold covered
    exact card_biUnion_le.trans ((sum_le_sum fun p _ => card_image_le).trans (upper m hm ho))
  obtain ⟨k, hk, hout⟩ := Finset.exists_mem_notMem_of_card_lt_card (hcard.trans_lt (lower m hm ho))
  have hk2 := (mem_Icc.mp (mem_filter.mp hk).1).2
  refine ⟨k, ?_, by_contra fun hc => hout (capture hm ho hk hc)⟩
  split <;> omega

end OMA.R_OeisA34694_conjecture_R1_H2_R1_H1_R1
