import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R2

/-!
Eliminate all cases with `p ≤ 3` or `q ≤ 3` unconditionally from the jump equations
`M = p²q + h`, `φ(M) = φ(p²q) + h`, `σ(M) = σ(p²q) + h` (`h ∈ {12, -12}`),
`Ω(M) ≥ 5`, derive the exact linear identities
  `p * φ(M) + R = (p - 1) * M`,   `R = p²(p - 1) - h`,
  `p² * σ(M) = (p² + p + 1) * M + T`,   `T = p²(p² + p + 1) - (p + 1) * h`,
plus `¬ 2 ∣ M`, `¬ p ∣ M`, and `gcd(M, φ(M)) ∣ R`, and prove that when `p² ≤ q`
every prime factor `r` of `M` satisfies `p < r`.

The remaining `p, q ≥ 5` problem splits cleanly into the bounded range `q < p²` (`H1`)
and the unbounded range `p² ≤ q` with all prime factors of `M` strictly above `p` (`H2`).
-/

-- Reduction OeisA56777.comesFromPrimeQuadruple_of_a.R2.H2.R2.H2.R1 of step OeisA56777.comesFromPrimeQuadruple_of_a.R2.H2.R2.H2
-- Credit: @sbkoth

namespace OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R2_H2_R1

open Nat
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ p q M : ℕ, ∀ h : ℤ,
    p.Prime → q.Prime → p ≠ q → 5 ≤ p → 5 ≤ q →
    (h = 12 ∨ h = -12) →
    (M : ℤ) = (p : ℤ) ^ 2 * q + h →
    5 ≤ M.primeFactorsList.length →
    ¬ 2 ∣ M → ¬ p ∣ M →
    (p : ℤ) * totient M + ((p : ℤ) ^ 2 * (p - 1) - h) = (p - 1) * M →
    (p : ℤ) ^ 2 * σ 1 M = ((p : ℤ) ^ 2 + p + 1) * M + ((p : ℤ) ^ 2 * (p ^ 2 + p + 1) - (p + 1) * h) →
    (Nat.gcd M (totient M) : ℤ) ∣ ((p : ℤ) ^ 2 * (p - 1) - h) →
    q < p ^ 2 → False

def H2 : Prop :=
  ∀ p q M : ℕ, ∀ h : ℤ,
    p.Prime → q.Prime → p ≠ q → 5 ≤ p → 5 ≤ q →
    (h = 12 ∨ h = -12) →
    (M : ℤ) = (p : ℤ) ^ 2 * q + h →
    5 ≤ M.primeFactorsList.length →
    ¬ 2 ∣ M → ¬ p ∣ M →
    (p : ℤ) * totient M + ((p : ℤ) ^ 2 * (p - 1) - h) = (p - 1) * M →
    (p : ℤ) ^ 2 * σ 1 M = ((p : ℤ) ^ 2 + p + 1) * M + ((p : ℤ) ^ 2 * (p ^ 2 + p + 1) - (p + 1) * h) →
    (Nat.gcd M (totient M) : ℤ) ∣ ((p : ℤ) ^ 2 * (p - 1) - h) →
    p ^ 2 ≤ q → (∀ r ∈ M.primeFactors, p < r) → False

lemma primeFactorsList_length_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).primeFactorsList.length = a.primeFactorsList.length + b.primeFactorsList.length := by
  have h := Nat.perm_primeFactorsList_mul ha hb
  rw [h.length_eq, List.length_append]

lemma primeFactorsList_prime_eq {p : ℕ} (hp : p.Prime) :
    p.primeFactorsList = [p] := by
  have hprod : p.primeFactorsList.prod = p := Nat.prod_primeFactorsList hp.ne_zero
  have hmem : ∀ q ∈ p.primeFactorsList, q = p := fun q hq =>
    (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactorsList hq) hp).mp
      (Nat.dvd_of_mem_primeFactorsList hq)
  have hlen : p.primeFactorsList = List.replicate p.primeFactorsList.length p :=
    List.eq_replicate_iff.mpr ⟨rfl, hmem⟩
  rw [hlen, List.prod_replicate] at hprod
  have h1 : p.primeFactorsList.length = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h0 | h2
    · have : p.primeFactorsList.length = 0 := by omega
      rw [this, pow_zero] at hprod; exact hp.ne_one hprod.symm
    · have : p ^ 2 ≤ p ^ p.primeFactorsList.length := Nat.pow_le_pow_right hp.pos (by omega)
      nlinarith [hp.two_le]
  rw [hlen, h1]; rfl

lemma primeFactorsList_length_prime {p : ℕ} (hp : p.Prime) :
    p.primeFactorsList.length = 1 := by rw [primeFactorsList_prime_eq hp]; rfl

lemma totient_prime_mul_le {M r : ℕ} (hr : r.Prime) (hdvd : r ∣ M) :
    r * totient M ≤ (r - 1) * M := by
  by_cases hM : M = 0
  · subst hM; simp
  have hprod_le : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      (∏ p ∈ s, (p - 1)) ≤ ∏ p ∈ s, p := fun s _ =>
    Finset.prod_le_prod' fun p _ => Nat.sub_le p 1
  have hr_mem : r ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hdvd, hM⟩
  have hsplit_num : ∏ p ∈ M.primeFactors, (p - 1) =
      (r - 1) * ∏ p ∈ M.primeFactors.erase r, (p - 1) := by
    rw [← Finset.mul_prod_erase M.primeFactors (fun p => p - 1) hr_mem]
  have hsplit_den : ∏ p ∈ M.primeFactors, p =
      r * ∏ p ∈ M.primeFactors.erase r, p := by
    rw [← Finset.mul_prod_erase M.primeFactors (fun p => p) hr_mem]
  have htot := Nat.totient_mul_prod_primeFactors M
  -- htot : totient M * ∏ p ∈ M.primeFactors, p = M * ∏ p ∈ M.primeFactors, (p - 1)
  have hprod_pos : 0 < ∏ p ∈ M.primeFactors.erase r, p :=
    Finset.prod_pos fun p hp =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).pos
  have hle_erase : ∏ p ∈ M.primeFactors.erase r, (p - 1) ≤
      ∏ p ∈ M.primeFactors.erase r, p :=
    hprod_le _ fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
  have hstep : r * totient M * ∏ p ∈ M.primeFactors.erase r, p ≤
      (r - 1) * M * ∏ p ∈ M.primeFactors.erase r, p := by
    calc r * totient M * ∏ p ∈ M.primeFactors.erase r, p
        = totient M * (r * ∏ p ∈ M.primeFactors.erase r, p) := by ring
      _ = totient M * ∏ p ∈ M.primeFactors, p := by rw [← hsplit_den]
      _ = M * ∏ p ∈ M.primeFactors, (p - 1) := htot
      _ = M * ((r - 1) * ∏ p ∈ M.primeFactors.erase r, (p - 1)) := by rw [hsplit_num]
      _ = (r - 1) * M * ∏ p ∈ M.primeFactors.erase r, (p - 1) := by ring
      _ ≤ (r - 1) * M * ∏ p ∈ M.primeFactors.erase r, p :=
          Nat.mul_le_mul_left _ hle_erase
  exact Nat.le_of_mul_le_mul_right hstep hprod_pos

lemma le_mul_defect {u r : ℕ} (hr : r.Prime) (hdvd : r ∣ u) :
    u ≤ r * (u - totient u) := by
  have h := totient_prime_mul_le hr hdvd
  have hφ_le : totient u ≤ u := Nat.totient_le u
  have hr1 : 1 ≤ r := hr.one_lt.le
  zify [hφ_le, hr1] at h ⊢
  linarith

lemma minFac_pow_le_of_length_ge {n k : ℕ} (hn : n ≠ 0)
    (hk : k ≤ n.primeFactorsList.length) : n.minFac ^ k ≤ n := by
  have hmin_ge : 1 ≤ n.minFac := Nat.minFac_pos n
  calc n.minFac ^ k
      ≤ n.minFac ^ n.primeFactorsList.length := Nat.pow_le_pow_right hmin_ge hk
    _ = (n.primeFactorsList.map (fun _ => n.minFac)).prod := by simp
    _ ≤ n.primeFactorsList.prod := by
        simpa only [List.map_id] using List.prod_le_prod' (f := fun _ => n.minFac) (g := id)
          fun x hx => Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hx).two_le
            (Nat.dvd_of_mem_primeFactorsList hx)
    _ = n := Nat.prod_primeFactorsList hn

lemma sigma_one_ge_self {n : ℕ} (hn : 0 < n) : n ≤ σ 1 n := by
  rw [ArithmeticFunction.sigma_one_apply]
  have hmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hn.ne'⟩
  exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hmem

lemma sigma_one_prime_pow_ge_mul {r a : ℕ} (hr : r.Prime) :
    (r - 1) * σ 1 (r ^ a) = r ^ (a + 1) - 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hr]
  have h := geom_sum_mul (r : ℤ) (a + 1)
  have hr1 : 1 ≤ r := hr.one_lt.le
  have hpow1 : 1 ≤ r ^ (a + 1) := Nat.one_le_pow _ _ hr.pos
  zify [hr1, hpow1]
  linarith

lemma sigma_two_pow_mul_ge {M a u : ℕ} (ha : 3 ≤ a) (hu : 0 < u) (hodd : Odd u)
    (hM : M = 2 ^ a * u) : 7 * M ≤ 8 * (σ 1 M - M) := by
  have hcop : Nat.Coprime (2 ^ a) u := by
    exact (Nat.coprime_two_left.mpr hodd).pow_left a
  have hsig : σ 1 M = σ 1 (2 ^ a) * σ 1 u := by
    rw [hM, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop]
  have hsig2 : σ 1 (2 ^ a) = 2 ^ (a + 1) - 1 := by
    have := sigma_one_prime_pow_ge_mul (a := a) Nat.prime_two
    omega
  have hsigu : u ≤ σ 1 u := sigma_one_ge_self hu
  have h1 : (2 ^ (a + 1) - 1) * u ≤ σ 1 M := by
    rw [hsig, hsig2]
    exact Nat.mul_le_mul_left _ hsigu
  have h2pow : 8 ≤ 2 ^ a := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have hsub : M ≤ σ 1 M := sigma_one_ge_self (by rw [hM]; positivity)
  have hpow_eq : 2 ^ (a + 1) = 2 * 2 ^ a := by ring
  rw [hM] at h1 hsub ⊢
  zify [hsub, Nat.one_le_pow (a + 1) 2 (by norm_num)] at h1 ⊢
  have hpow_eq' : (2 : ℤ) ^ (a + 1) = 2 * (2 : ℤ) ^ a := by ring
  rw [hpow_eq'] at h1
  have h2pow' : (8 : ℤ) ≤ (2 ^ a : ℤ) := by exact_mod_cast h2pow
  nlinarith

lemma sigma_three_pow_mul_ge {M a v : ℕ} (ha : 2 ≤ a) (hv : 0 < v) (h3 : ¬ 3 ∣ v)
    (hM : M = 3 ^ a * v) : 13 * M ≤ 9 * σ 1 M := by
  have hcop : Nat.Coprime (3 ^ a) v := by
    exact (Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left a
  have hsig : σ 1 M = σ 1 (3 ^ a) * σ 1 v := by
    rw [hM, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop]
  have hsig3 : 2 * σ 1 (3 ^ a) = 3 ^ (a + 1) - 1 := by
    have := sigma_one_prime_pow_ge_mul (a := a) Nat.prime_three
    omega
  have hsigv : v ≤ σ 1 v := sigma_one_ge_self hv
  have h3pow : 9 ≤ 3 ^ a := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have hpow_eq : 3 ^ (a + 1) = 3 * 3 ^ a := by ring
  have h9sig3 : 13 * 3 ^ a ≤ 9 * σ 1 (3 ^ a) := by
    have : 2 * (13 * 3 ^ a) ≤ 2 * (9 * σ 1 (3 ^ a)) := by
      have : 2 * (9 * σ 1 (3 ^ a)) = 9 * (2 * σ 1 (3 ^ a)) := by ring
      rw [this, hsig3, hpow_eq]
      omega
    omega
  calc 13 * M = 13 * 3 ^ a * v := by rw [hM]; ring
    _ ≤ 9 * σ 1 (3 ^ a) * σ 1 v := Nat.mul_le_mul h9sig3 hsigv
    _ = 9 * σ 1 M := by rw [hsig]; ring

lemma totient_p2q {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    totient (p ^ 2 * q) = p * (p - 1) * (q - 1) := by
  have hcop : Nat.Coprime (p ^ 2) q :=
    ((Nat.coprime_primes hp hq).mpr hpq).pow_left 2
  rw [Nat.totient_mul hcop, Nat.totient_prime_pow hp (by norm_num), Nat.totient_prime hq]
  ring

lemma sigma_p2q {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    σ 1 (p ^ 2 * q) = (p ^ 2 + p + 1) * (q + 1) := by
  have hcop : Nat.Coprime (p ^ 2) q :=
    ((Nat.coprime_primes hp hq).mpr hpq).pow_left 2
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
    ArithmeticFunction.sigma_one_apply_prime_pow hp,
    ← pow_one q, ArithmeticFunction.sigma_one_apply_prime_pow hq]
  simp [Finset.sum_range_succ]
  ring

lemma factor_out_prime_pow {M r : ℕ} (hM : M ≠ 0) (hr : r.Prime) :
    ∃ a u : ℕ, M = r ^ a * u ∧ ¬ r ∣ u ∧ 0 < u ∧ a = M.factorization r := by
  refine ⟨M.factorization r, M / r ^ M.factorization r, ?_, ?_, ?_, rfl⟩
  · exact (Nat.mul_div_cancel' (Nat.ordProj_dvd M r)).symm
  · exact Nat.not_dvd_ordCompl hr hM
  · exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hM) (Nat.ordProj_dvd M r))
      (pow_pos hr.pos _)

lemma no_p_two {q M : ℕ} {h : ℤ} (hq : q.Prime) (hpq : 2 ≠ q)
    (hh : h = 12 ∨ h = -12) (hM_eq : (M : ℤ) = 4 * q + h)
    (hφ : (totient M : ℤ) = 2 * (q - 1) + h)
    (hσ : (σ 1 M : ℤ) = 7 * (q + 1) + h)
    (h5 : 5 ≤ M.primeFactorsList.length) : False := by
  have hq_odd : Odd q := hq.odd_of_ne_two hpq.symm
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hM_pos : 0 < M := by omega
  have hM_ne : M ≠ 0 := hM_pos.ne'
  rcases hh with rfl | rfl
  · -- h = +12: M = 4q + 12, 2 | M implies 2 * φ(M) ≤ M, contradicting φ(M) = 2q + 10.
    have h2dvd : 2 ∣ M := by omega
    have hle := totient_prime_mul_le Nat.prime_two h2dvd
    omega
  · -- h = -12: M = 4*(q - 3). Since q is odd, q - 3 is even, so 8 | M.
    have hq_ge5 : 5 ≤ q := by
      rcases eq_or_lt_of_le hq3 with rfl | hgt
      · omega
      · by_contra hlt
        have : q = 4 := by omega
        rw [this] at hq; norm_num at hq
    have h8dvd : 8 ∣ M := by
      obtain ⟨t, ht⟩ := hq_odd
      omega
    obtain ⟨a, u, hMfac, h2u, hu_pos, ha_eq⟩ := factor_out_prime_pow hM_ne Nat.prime_two
    have ha_ge3 : 3 ≤ a := by
      rw [ha_eq]
      exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hM_ne).mp h8dvd
    have hu_odd : Odd u := Nat.not_even_iff_odd.mp fun ⟨t, ht⟩ => h2u ⟨t, by omega⟩
    have hsig_lb := sigma_two_pow_mul_ge ha_ge3 hu_pos hu_odd hMfac
    have hq_le35 : q ≤ 35 := by
      have hM_nat : M = 4 * q - 12 := by omega
      have hσ_nat : σ 1 M = 7 * q - 5 := by omega
      omega
    have hM_nat : M = 4 * q - 12 := by omega
    have hφ_nat : totient M = 2 * q - 14 := by omega
    have hσ_nat : σ 1 M = 7 * q - 5 := by omega
    -- Finite check for primes q ∈ [5, 35].
    have hcases : q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 23 ∨ q = 29 ∨ q = 31 := by
      by_contra hnot
      interval_cases q <;> first | (exact hnot (by tauto)) | (norm_num at hq)
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have : M = 2 * (2 * 2) := by omega
      rw [this, primeFactorsList_length_mul (by norm_num) (by norm_num),
        primeFactorsList_length_mul (by norm_num) (by norm_num),
        primeFactorsList_length_prime (by norm_num)] at h5; omega
    · have : M = 2 * (2 * (2 * 2)) := by omega
      rw [this, primeFactorsList_length_mul (by norm_num) (by norm_num),
        primeFactorsList_length_mul (by norm_num) (by norm_num),
        primeFactorsList_length_mul (by norm_num) (by norm_num),
        primeFactorsList_length_prime (by norm_num)] at h5; omega
    · have : M = 32 := by omega
      subst this; have : totient 32 = 16 := by decide
      omega
    · have : M = 40 := by omega
      subst this; have : totient 40 = 16 := by decide
      omega
    · have : M = 56 := by omega
      subst this; have : totient 56 = 24 := by decide
      omega
    · have : M = 64 := by omega
      subst this; have : totient 64 = 32 := by decide
      omega
    · have : M = 80 := by omega
      subst this; have : σ 1 80 = 186 := by
        have h : σ 1 (2 ^ 4 * 5) = σ 1 (2 ^ 4) * σ 1 5 :=
          ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide)
        rw [show (80 : ℕ) = 2 ^ 4 * 5 by norm_num, h,
          ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two,
          show σ 1 5 = σ 1 (5 ^ 1) by norm_num,
          ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
        norm_num [Finset.sum_range_succ]
      omega
    · have : M = 104 := by omega
      subst this; have : totient 104 = 48 := by decide
      omega
    · have : M = 112 := by omega
      subst this; have : σ 1 112 = 248 := by
        have h : σ 1 (2 ^ 4 * 7) = σ 1 (2 ^ 4) * σ 1 7 :=
          ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide)
        rw [show (112 : ℕ) = 2 ^ 4 * 7 by norm_num, h,
          ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two,
          show σ 1 7 = σ 1 (7 ^ 1) by norm_num,
          ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
        norm_num [Finset.sum_range_succ]
      omega

lemma no_p_three {q M : ℕ} {h : ℤ} (hq : q.Prime) (hpq : 3 ≠ q)
    (hh : h = 12 ∨ h = -12) (hM_eq : (M : ℤ) = 9 * q + h)
    (hφ : (totient M : ℤ) = 6 * (q - 1) + h)
    (h5 : 5 ≤ M.primeFactorsList.length) : False := by
  by_cases hq2 : q = 2
  · subst hq2
    rcases hh with rfl | rfl
    · have : M = 2 * (3 * 5) := by omega
      rw [this, primeFactorsList_length_mul (by norm_num) (by norm_num),
        primeFactorsList_length_mul (by norm_num) (by norm_num),
        primeFactorsList_length_prime (by norm_num), primeFactorsList_length_prime (by norm_num),
        primeFactorsList_length_prime (by norm_num)] at h5; omega
    · have : M = 2 * 3 := by omega
      rw [this, primeFactorsList_length_mul (by norm_num) (by norm_num),
        primeFactorsList_length_prime (by norm_num), primeFactorsList_length_prime (by norm_num)] at h5; omega
  have hq5 : 5 ≤ q := by
    have hq2' := hq.two_le
    by_contra hlt
    interval_cases q
    · exact hq2 rfl
    · exact hpq rfl
    · norm_num at hq
  have hq_odd : Odd q := hq.odd_of_ne_two hq2
  have h3M : 3 ∣ M := by rcases hh with rfl | rfl <;> omega
  let u := M / 3
  have hM_eq3 : M = 3 * u := (Nat.mul_div_cancel' h3M).symm
  have h3u : ¬ 3 ∣ u := by rcases hh with rfl | rfl <;> omega
  have hcop : Nat.Coprime 3 u := Nat.prime_three.coprime_iff_not_dvd.mpr h3u
  have hφM : totient M = 2 * totient u := by
    rw [hM_eq3, Nat.totient_mul hcop, Nat.totient_prime Nat.prime_three]
  have hu_pos : 0 < u := by rcases hh with rfl | rfl <;> omega
  have hlen_u : 4 ≤ u.primeFactorsList.length := by
    have hperm : (3 * u).primeFactorsList.Perm (3 :: u.primeFactorsList) := by
      have := Nat.perm_primeFactorsList_mul (by norm_num : (3 : ℕ) ≠ 0) hu_pos.ne'
      rwa [primeFactorsList_prime_eq Nat.prime_three] at this
    rw [hM_eq3, hperm.length_eq, List.length_cons] at h5
    omega
  have hu_def : u - totient u ≤ 5 := by
    rcases hh with rfl | rfl <;> omega
  have hr_prime : u.minFac.Prime := Nat.minFac_prime (by
    rcases hh with rfl | rfl <;> omega)
  have hu_odd : Odd u := by
    obtain ⟨t, ht⟩ := hq_odd
    have ht2 : 2 ≤ t := by omega
    rcases hh with rfl | rfl
    · exact ⟨3 * t + 3, by omega⟩
    · exact ⟨3 * t - 1, by omega⟩
  have h2u : ¬ 2 ∣ u := fun ⟨t, ht⟩ => by
    obtain ⟨s, hs⟩ := hu_odd
    omega
  have hr_ge5 : 5 ≤ u.minFac := by
    have h2 := hr_prime.two_le
    by_contra hlt
    interval_cases h : u.minFac
    · exact h2u (h ▸ Nat.minFac_dvd u)
    · exact h3u (h ▸ Nat.minFac_dvd u)
    · exact absurd hr_prime (by norm_num)
  have hr4 : u.minFac ^ 4 ≤ u := minFac_pow_le_of_length_ge hu_pos.ne' hlen_u
  have hdef_lb : u ≤ u.minFac * (u - totient u) :=
    le_mul_defect hr_prime (Nat.minFac_dvd u)
  have hr3 : u.minFac ^ 3 ≤ 5 := by nlinarith
  have : 5 ^ 3 ≤ u.minFac ^ 3 := Nat.pow_le_pow_left hr_ge5 3
  omega

lemma no_q_two {p M : ℕ} {h : ℤ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hh : h = 12 ∨ h = -12) (hM_eq : (M : ℤ) = 2 * p ^ 2 + h)
    (hφ : (totient M : ℤ) = p * (p - 1) + h)
    (h5 : 5 ≤ M.primeFactorsList.length) : False := by
  by_cases hp_eq5 : p = 5
  · subst hp_eq5
    rcases hh with rfl | rfl
    · have : M = 2 * 31 := by omega
      rw [this, primeFactorsList_length_mul (by norm_num) (by norm_num),
        primeFactorsList_length_prime (by norm_num), primeFactorsList_length_prime (by norm_num)] at h5; omega
    · have : M = 2 * 19 := by omega
      rw [this, primeFactorsList_length_mul (by norm_num) (by norm_num),
        primeFactorsList_length_prime (by norm_num), primeFactorsList_length_prime (by norm_num)] at h5; omega
  have hp7 : 7 ≤ p := by
    by_contra hlt
    interval_cases p
    · exact hp_eq5 rfl
    · norm_num at hp
  have h2M : 2 ∣ M := by rcases hh with rfl | rfl <;> omega
  let u := M / 2
  have hM_eq2 : M = 2 * u := (Nat.mul_div_cancel' h2M).symm
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hu_odd : Odd u := by
    obtain ⟨t, ht⟩ := hp_odd
    have hp2 : p ^ 2 = 4 * t ^ 2 + 4 * t + 1 := by rw [ht]; ring
    rcases hh with rfl | rfl
    · exact ⟨2 * t ^ 2 + 2 * t + 3, by nlinarith⟩
    · refine ⟨2 * t ^ 2 + 2 * t - 3, ?_⟩
      have ht3 : 3 ≤ t := by omega
      zify [show 3 ≤ 2 * t ^ 2 + 2 * t by nlinarith]
      nlinarith
  have hcop : Nat.Coprime 2 u := Nat.coprime_two_left.mpr hu_odd
  have hφM : totient M = totient u := by
    rw [hM_eq2, Nat.totient_mul hcop, Nat.totient_two, one_mul]
  have hu_pos : 0 < u := by nlinarith
  have hlen_u : 4 ≤ u.primeFactorsList.length := by
    have hperm : (2 * u).primeFactorsList.Perm (2 :: u.primeFactorsList) := by
      have := Nat.perm_primeFactorsList_mul (by norm_num : (2 : ℕ) ≠ 0) hu_pos.ne'
      rwa [primeFactorsList_prime_eq Nat.prime_two] at this
    rw [hM_eq2, hperm.length_eq, List.length_cons] at h5
    omega
  have hu_def : u - totient u ≤ p + 6 := by
    have hφ_le : totient u ≤ u := Nat.totient_le u
    rcases hh with rfl | rfl <;> zify [hφ_le] <;> nlinarith
  have hr_prime : u.minFac.Prime := Nat.minFac_prime (by nlinarith)
  have hr4 : u.minFac ^ 4 ≤ u := minFac_pow_le_of_length_ge hu_pos.ne' hlen_u
  have hdef_lb : u ≤ u.minFac * (u - totient u) :=
    le_mul_defect hr_prime (Nat.minFac_dvd u)
  have hu_lb : p ^ 2 - 6 ≤ u := by rcases hh with rfl | rfl <;> zify [show 6 ≤ p ^ 2 by nlinarith] <;> nlinarith
  have hu_ub : u ≤ p ^ 2 + 6 := by rcases hh with rfl | rfl <;> zify <;> nlinarith
  have hpow : u ^ 4 ≤ u * (p + 6) ^ 4 := by
    calc u ^ 4 ≤ (u.minFac * (u - totient u)) ^ 4 := Nat.pow_le_pow_left hdef_lb 4
      _ = u.minFac ^ 4 * (u - totient u) ^ 4 := by ring
      _ ≤ u * (p + 6) ^ 4 := Nat.mul_le_mul hr4 (Nat.pow_le_pow_left hu_def 4)
  have hu3 : u ^ 3 ≤ (p + 6) ^ 4 := by
    nlinarith [sq_nonneg u]
  have hcontra : (p + 6) ^ 4 < (p ^ 2 - 6) ^ 3 := by
    zify [show 6 ≤ p ^ 2 by nlinarith]
    nlinarith [pow_nonneg (show (0 : ℤ) ≤ (p : ℤ) - 7 by omega) 2,
      pow_nonneg (show (0 : ℤ) ≤ (p : ℤ) - 7 by omega) 3,
      pow_nonneg (show (0 : ℤ) ≤ (p : ℤ) - 7 by omega) 4,
      pow_nonneg (show (0 : ℤ) ≤ (p : ℤ) - 7 by omega) 5,
      pow_nonneg (show (0 : ℤ) ≤ (p : ℤ) - 7 by omega) 6]
  have : (p ^ 2 - 6) ^ 3 ≤ u ^ 3 := Nat.pow_le_pow_left hu_lb 3
  omega

lemma no_q_three {p M : ℕ} {h : ℤ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hh : h = 12 ∨ h = -12) (hM_eq : (M : ℤ) = 3 * p ^ 2 + h)
    (hφ : (totient M : ℤ) = 2 * p * (p - 1) + h)
    (hσ : (σ 1 M : ℤ) = 4 * (p ^ 2 + p + 1) + h)
    (h5 : 5 ≤ M.primeFactorsList.length) : False := by
  have hp_ne3 : p ≠ 3 := by omega
  have hp2_mod3 : p ^ 2 % 3 = 1 := by
    have hmod : p % 3 = 1 ∨ p % 3 = 2 := by
      have : p % 3 ≠ 0 := fun h0 => hp_ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
        (Nat.dvd_of_mod_eq_zero h0)).symm
      omega
    rcases hmod with hm | hm <;> [ (have : (p * p) % 3 = 1 := by rw [Nat.mul_mod, hm]); (have : (p * p) % 3 = 1 := by rw [Nat.mul_mod, hm]) ] <;> simpa [sq] using this
  rcases hh with rfl | rfl
  · -- h = +12: M = 3*(p^2 + 4), 3 ∤ (p^2 + 4).
    have h3M : 3 ∣ M := by omega
    let u := M / 3
    have hM_eq3 : M = 3 * u := (Nat.mul_div_cancel' h3M).symm
    have hu_eq : u = p ^ 2 + 4 := by
      have : (M : ℤ) = 3 * u := by exact_mod_cast hM_eq3
      zify; linarith
    have h3u : ¬ 3 ∣ u := by
      intro ⟨k, hk⟩
      rw [hu_eq] at hk
      omega
    have hcop : Nat.Coprime 3 u := Nat.prime_three.coprime_iff_not_dvd.mpr h3u
    have hφM : totient M = 2 * totient u := by
      rw [hM_eq3, Nat.totient_mul hcop, Nat.totient_prime Nat.prime_three]
    have hu_pos : 0 < u := by omega
    have hlen_u : 4 ≤ u.primeFactorsList.length := by
      have hperm : (3 * u).primeFactorsList.Perm (3 :: u.primeFactorsList) := by
        have := Nat.perm_primeFactorsList_mul (by norm_num : (3 : ℕ) ≠ 0) hu_pos.ne'
        rwa [primeFactorsList_prime_eq Nat.prime_three] at this
      rw [hM_eq3, hperm.length_eq, List.length_cons] at h5
      omega
    have hu_def : u - totient u ≤ p := by
      have hφ_le : totient u ≤ u := Nat.totient_le u
      zify [hφ_le]; nlinarith
    have hr_prime : u.minFac.Prime := Nat.minFac_prime (by nlinarith)
    have hr4 : u.minFac ^ 4 ≤ u := minFac_pow_le_of_length_ge hu_pos.ne' hlen_u
    have hdef_lb : u ≤ u.minFac * (u - totient u) :=
      le_mul_defect hr_prime (Nat.minFac_dvd u)
    have hpow : u ^ 4 ≤ u * p ^ 4 := by
      calc u ^ 4 ≤ (u.minFac * (u - totient u)) ^ 4 := Nat.pow_le_pow_left hdef_lb 4
        _ = u.minFac ^ 4 * (u - totient u) ^ 4 := by ring
        _ ≤ u * p ^ 4 := Nat.mul_le_mul hr4 (Nat.pow_le_pow_left hu_def 4)
    have hu3 : u ^ 3 ≤ p ^ 4 := by nlinarith [sq_nonneg u]
    have : p ^ 4 < (p ^ 2 + 4) ^ 3 := by
      have : p ^ 4 ≤ p ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
      nlinarith [sq_nonneg p, sq_nonneg (p ^ 2)]
    rw [hu_eq] at hu3
    omega
  · -- h = -12: M = 3*(p^2 - 4), 9 | M, so 13*M ≤ 9*σ(M) forces p ≤ 13.
    have h9M : 9 ∣ M := by
      have h3p2 : 3 ∣ p ^ 2 - 4 := Nat.dvd_of_mod_eq_zero (by omega)
      have hM_nat : M = 3 * (p ^ 2 - 4) := by
        have h4 : 4 ≤ p ^ 2 := by nlinarith
        zify [h4]; linarith
      obtain ⟨k, hk⟩ := h3p2
      exact ⟨k, by rw [hM_nat, hk]; ring⟩
    have hM_pos : 0 < M := by nlinarith
    obtain ⟨a, v, hMfac, h3v, hv_pos, ha_eq⟩ := factor_out_prime_pow hM_pos.ne' Nat.prime_three
    have ha_ge2 : 2 ≤ a := by
      rw [ha_eq]
      exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hM_pos.ne').mp h9M
    have hsig_lb := sigma_three_pow_mul_ge ha_ge2 hv_pos h3v hMfac
    have hp_le13 : p ≤ 13 := by
      by_contra hgt
      have hp15 : 15 ≤ p := by
        by_contra h14
        have : p = 14 := by omega
        rw [this] at hp; norm_num at hp
      have hM_nat : (M : ℤ) = 3 * p ^ 2 - 12 := hM_eq
      have hsig_lb' : (13 : ℤ) * M ≤ 9 * σ 1 M := by exact_mod_cast hsig_lb
      nlinarith
    have hcases : p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
      interval_cases p <;> first | (left; rfl) | (right; left; rfl) | (right; right; left; rfl) | (right; right; right; rfl) | (exfalso; norm_num at hp)
    rcases hcases with rfl | rfl | rfl | rfl
    · have : M = 3 * (3 * 7) := by omega
      rw [this, primeFactorsList_length_mul (by norm_num) (by norm_num),
        primeFactorsList_length_mul (by norm_num) (by norm_num),
        primeFactorsList_length_prime (by norm_num), primeFactorsList_length_prime (by norm_num)] at h5
      omega
    · have : M = 3 * (3 * (3 * 5)) := by omega
      rw [this, primeFactorsList_length_mul (by norm_num) (by norm_num),
        primeFactorsList_length_mul (by norm_num) (by norm_num),
        primeFactorsList_length_mul (by norm_num) (by norm_num),
        primeFactorsList_length_prime (by norm_num), primeFactorsList_length_prime (by norm_num)] at h5
      omega
    · have : M = 3 * (3 * (3 * 13)) := by omega
      rw [this, primeFactorsList_length_mul (by norm_num) (by norm_num),
        primeFactorsList_length_mul (by norm_num) (by norm_num),
        primeFactorsList_length_mul (by norm_num) (by norm_num),
        primeFactorsList_length_prime (by norm_num), primeFactorsList_length_prime (by norm_num)] at h5
      omega
    · have : M = 3 * (3 * (5 * 11)) := by omega
      rw [this, primeFactorsList_length_mul (by norm_num) (by norm_num),
        primeFactorsList_length_mul (by norm_num) (by norm_num),
        primeFactorsList_length_mul (by norm_num) (by norm_num),
        primeFactorsList_length_prime (by norm_num), primeFactorsList_length_prime (by norm_num),
        primeFactorsList_length_prime (by norm_num)] at h5
      omega

lemma build_core {p q M : ℕ} {h : ℤ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hh : h = 12 ∨ h = -12) (hM_eq : (M : ℤ) = (p : ℤ) ^ 2 * q + h)
    (hφ_eq : (totient M : ℤ) = totient (p ^ 2 * q) + h)
    (hσ_eq : (σ 1 M : ℤ) = σ 1 (p ^ 2 * q) + h)
    (h5 : 5 ≤ M.primeFactorsList.length) :
    5 ≤ p ∧ 5 ≤ q ∧ ¬ 2 ∣ M ∧ ¬ p ∣ M ∧
    (p : ℤ) * totient M + ((p : ℤ) ^ 2 * (p - 1) - h) = (p - 1) * M ∧
    (p : ℤ) ^ 2 * σ 1 M = ((p : ℤ) ^ 2 + p + 1) * M + ((p : ℤ) ^ 2 * (p ^ 2 + p + 1) - (p + 1) * h) ∧
    (Nat.gcd M (totient M) : ℤ) ∣ ((p : ℤ) ^ 2 * (p - 1) - h) := by
  have hφN : totient (p ^ 2 * q) = p * (p - 1) * (q - 1) := totient_p2q hp hq hpq
  have hσN : σ 1 (p ^ 2 * q) = (p ^ 2 + p + 1) * (q + 1) := sigma_p2q hp hq hpq
  have hp5 : 5 ≤ p := by
    have hp2 := hp.two_le
    by_contra hlt
    interval_cases p
    · have hφ' : (totient M : ℤ) = 2 * (q - 1) + h := by
        have hq1 : 1 ≤ q := hq.one_lt.le
        rw [hφN] at hφ_eq; zify [hq1] at hφ_eq; linarith
      have hσ' : (σ 1 M : ℤ) = 7 * (q + 1) + h := by
        rw [hσN] at hσ_eq; push_cast at hσ_eq; linarith
      exact no_p_two hq hpq hh (by norm_num at hM_eq; linarith) hφ' hσ' h5
    · have hφ' : (totient M : ℤ) = 6 * (q - 1) + h := by
        have hq1 : 1 ≤ q := hq.one_lt.le
        rw [hφN] at hφ_eq; zify [hq1] at hφ_eq; linarith
      exact no_p_three hq hpq hh (by norm_num at hM_eq; linarith) hφ' h5
    · norm_num at hp
  have hq5 : 5 ≤ q := by
    have hq2 := hq.two_le
    by_contra hlt
    interval_cases q
    · have hφ' : (totient M : ℤ) = p * (p - 1) + h := by
        rw [hφN] at hφ_eq; have hp1 : 1 ≤ p := hp.one_lt.le
        zify [hp1] at hφ_eq; linarith
      exact no_q_two hp hp5 hh (by push_cast at hM_eq; linarith) hφ' h5
    · have hφ' : (totient M : ℤ) = 2 * p * (p - 1) + h := by
        rw [hφN] at hφ_eq; have hp1 : 1 ≤ p := hp.one_lt.le
        zify [hp1] at hφ_eq; linarith
      have hσ' : (σ 1 M : ℤ) = 4 * (p ^ 2 + p + 1) + h := by
        rw [hσN] at hσ_eq; push_cast at hσ_eq; linarith
      exact no_q_three hp hp5 hh (by push_cast at hM_eq; linarith) hφ' hσ' h5
    · norm_num at hq
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have hnot2M : ¬ 2 ∣ M := by
    intro h2
    obtain ⟨s, hs⟩ := hp_odd
    obtain ⟨t, ht⟩ := hq_odd
    obtain ⟨u, hu⟩ := h2
    have hM_even : (M : ℤ) % 2 = 0 := by omega
    have hN_odd : ((p : ℤ) ^ 2 * q) % 2 = 1 := by
      have : (p : ℤ) ^ 2 * q = (2 * s + 1) ^ 2 * (2 * t + 1) := by
        rw [hs, ht]; push_cast; ring
      rw [this]; ring_nf; omega
    rcases hh with rfl | rfl <;> omega
  have hnotpM : ¬ p ∣ M := by
    intro hpM
    have hpdvd_h : (p : ℤ) ∣ h := by
      have h1 : (p : ℤ) ∣ (M : ℤ) := by exact_mod_cast hpM
      have h2 : (p : ℤ) ∣ (p : ℤ) ^ 2 * q := by
        exact dvd_mul_of_dvd_left (dvd_pow_self _ (by norm_num)) _
      have heq : h = (M : ℤ) - (p : ℤ) ^ 2 * q := by linarith
      rw [heq]; exact dvd_sub h1 h2
    have hpdvd12 : p ∣ 12 := by
      rcases hh with rfl | rfl
      · exact_mod_cast hpdvd_h
      · exact_mod_cast dvd_neg.mp hpdvd_h
    have : p ≤ 12 := Nat.le_of_dvd (by norm_num) hpdvd12
    interval_cases p <;> omega
  have hid_φ : (p : ℤ) * totient M + ((p : ℤ) ^ 2 * (p - 1) - h) = (p - 1) * M := by
    have hp1 : 1 ≤ p := hp.one_lt.le
    have hq1 : 1 ≤ q := hq.one_lt.le
    rw [hφN] at hφ_eq
    have hφ_z : (totient M : ℤ) = (p : ℤ) * (p - 1) * (q - 1) + h := by
      zify [hp1, hq1] at hφ_eq; exact hφ_eq
    rw [hφ_z, hM_eq]; ring
  have hid_σ : (p : ℤ) ^ 2 * σ 1 M =
      ((p : ℤ) ^ 2 + p + 1) * M + ((p : ℤ) ^ 2 * (p ^ 2 + p + 1) - (p + 1) * h) := by
    rw [hσN] at hσ_eq
    have hσ_z : (σ 1 M : ℤ) = ((p : ℤ) ^ 2 + p + 1) * (q + 1) + h := by
      push_cast at hσ_eq; exact hσ_eq
    rw [hσ_z, hM_eq]; ring
  have hgcd_dvd : (Nat.gcd M (totient M) : ℤ) ∣ ((p : ℤ) ^ 2 * (p - 1) - h) := by
    have dM : (Nat.gcd M (totient M) : ℤ) ∣ (M : ℤ) := by
      exact_mod_cast Nat.gcd_dvd_left M (totient M)
    have dφ : (Nat.gcd M (totient M) : ℤ) ∣ (totient M : ℤ) := by
      exact_mod_cast Nat.gcd_dvd_right M (totient M)
    have heq : (p : ℤ) ^ 2 * (p - 1) - h = (p - 1) * M - p * totient M := by linarith
    rw [heq]
    exact dvd_sub (dvd_mul_of_dvd_right dM _) (dvd_mul_of_dvd_right dφ _)
  exact ⟨hp5, hq5, hnot2M, hnotpM, hid_φ, hid_σ, hgcd_dvd⟩

lemma all_primes_gt_of_sq_le {p q M : ℕ} {h : ℤ}
    (hp5 : 5 ≤ p) (hh : h = 12 ∨ h = -12) (hM_eq : (M : ℤ) = (p : ℤ) ^ 2 * q + h)
    (hnotp : ¬ p ∣ M)
    (hid_φ : (p : ℤ) * totient M + ((p : ℤ) ^ 2 * (p - 1) - h) = (p - 1) * M)
    (hsq : p ^ 2 ≤ q) :
    ∀ r ∈ M.primeFactors, p < r := by
  intro r hr_mem
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hr_dvd : r ∣ M := Nat.dvd_of_mem_primeFactors hr_mem
  have hr_ne_p : r ≠ p := fun heq => hnotp (heq ▸ hr_dvd)
  by_contra hle
  have hr_lt_p : r < p := by omega
  have hr_le : r ≤ p - 1 := by omega
  have hphi_le := totient_prime_mul_le hr_prime hr_dvd
  have hphi_z : (r : ℤ) * totient M ≤ ((r : ℤ) - 1) * M := by
    have hr1 : 1 ≤ r := hr_prime.one_lt.le
    zify [hr1] at hphi_le; exact hphi_le
  set R : ℤ := (p : ℤ) ^ 2 * (p - 1) - h
  have hM_le : ((p : ℤ) - r) * M ≤ r * R := by nlinarith
  have hR_le : R ≤ (p : ℤ) ^ 2 * (p - 1) + 12 := by rcases hh with rfl | rfl <;> omega
  have hR_nn : 0 ≤ R := by rcases hh with rfl | rfl <;> nlinarith
  have hM_ub : (M : ℤ) ≤ ((p : ℤ) - 1) * ((p : ℤ) ^ 2 * (p - 1) + 12) := by
    have h1 : (1 : ℤ) ≤ (p : ℤ) - r := by omega
    have h2 : (M : ℤ) ≤ ((p : ℤ) - r) * M := by nlinarith
    have h3 : (r : ℤ) * R ≤ ((p : ℤ) - 1) * ((p : ℤ) ^ 2 * (p - 1) + 12) := by
      have hr_z : (r : ℤ) ≤ (p : ℤ) - 1 := by omega
      nlinarith
    linarith
  have hM_lb : (p : ℤ) ^ 4 - 12 ≤ M := by
    have hsq_z : (p : ℤ) ^ 2 ≤ (q : ℤ) := by exact_mod_cast hsq
    rcases hh with rfl | rfl <;> nlinarith
  nlinarith [pow_nonneg (show (0 : ℤ) ≤ (p : ℤ) - 5 by omega) 2,
    pow_nonneg (show (0 : ℤ) ≤ (p : ℤ) - 5 by omega) 3]

theorem main : H1 → H2 →
    OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R2.H2 := by
  intro h1 h2 a b hb hφ hσ hcase
  rcases hcase with ⟨p, q, hp, hq, hpq, ha, h5b⟩ | ⟨p, q, hp, hq, hpq, hb_eq, h5a⟩
  · have hM_eq : (b : ℤ) = (p : ℤ) ^ 2 * q + 12 := by rw [hb, ha]; push_cast; ring
    obtain ⟨hp5, hq5, hnot2, hnotp, hid_φ, hid_σ, hgcd⟩ :=
      build_core hp hq hpq (Or.inl rfl) hM_eq
        (by rw [hφ, ha]; push_cast; ring)
        (by rw [hσ, ha]; push_cast; ring)
        h5b
    by_cases hlt : q < p ^ 2
    · exact h1 p q b 12 hp hq hpq hp5 hq5 (Or.inl rfl) hM_eq h5b hnot2 hnotp hid_φ hid_σ hgcd hlt
    · exact h2 p q b 12 hp hq hpq hp5 hq5 (Or.inl rfl) hM_eq h5b hnot2 hnotp hid_φ hid_σ hgcd
        (le_of_not_gt hlt) (all_primes_gt_of_sq_le hp5 (Or.inl rfl) hM_eq hnotp hid_φ (le_of_not_gt hlt))
  · have hM_eq : (a : ℤ) = (p : ℤ) ^ 2 * q + (-12) := by rw [hb_eq] at hb; linarith
    obtain ⟨hp5, hq5, hnot2, hnotp, hid_φ, hid_σ, hgcd⟩ :=
      build_core hp hq hpq (Or.inr rfl) hM_eq
        (by rw [hb_eq] at hφ; linarith)
        (by rw [hb_eq] at hσ; linarith)
        h5a
    by_cases hlt : q < p ^ 2
    · exact h1 p q a (-12) hp hq hpq hp5 hq5 (Or.inr rfl) hM_eq h5a hnot2 hnotp hid_φ hid_σ hgcd hlt
    · exact h2 p q a (-12) hp hq hpq hp5 hq5 (Or.inr rfl) hM_eq h5a hnot2 hnotp hid_φ hid_σ hgcd
        (le_of_not_gt hlt) (all_primes_gt_of_sq_le hp5 (Or.inr rfl) hM_eq hnotp hid_φ (le_of_not_gt hlt))

end OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R2_H2_R1
