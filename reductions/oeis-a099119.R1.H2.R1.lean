import OMAReductions.R_oeis_a099119_R1

/-!
# Reduction of `oeis-a099119.R1.H2` via CRT Elimination, Coprime Quotients, and Legendre Collapse

Unconditionally proved in this file:
1. Complete elimination of all `s ≤ 20`: every prime power has at most one prime divisor, while
   all seven composite values `s ∈ {6, 10, 12, 14, 15, 18, 20}` are discharged by exact Chinese
   Remainder Theorem enumeration bounded by `k * (k - d) ≤ d * s!`.
2. Coprime-quotient and strict valuation reduction for `21 ≤ s`: writing `g = gcd(k, d)`,
   `a = k / g`, `b = (k - d) / g`, we prove `a = b + d / g`, `Nat.Coprime a b`, `g * a * b ∣ s!`,
   and the universal strict inequality `v_p(d) < v_p((s - 1)!) + 1` (and likewise for `q`),
   forcing `p ∤ (d / g)`, `q ∤ (d / g)`, and exact shifted prime-power divisibility on `a` and `b`.
3. Exact Legendre collapse in the large-limiting-prime regime `s < max(p, q)^2`: writing
   `s = m * r` with `r > √s` and `2 ≤ m < r`, we prove `v_r((m * r - 1)!) + 1 = m` exactly and
   unify both orientations (`p > √s` and `q > √s`) into a single symmetric hypothesis.

This splits `oeis-a099119.R1.H2` orthogonally into:
- `H1`: small-limiting-primes coprime factorial-divisor core (`21 ≤ s`, `p^2 ≤ s`, `q^2 ≤ s`).
- `H2`: large-limiting-prime exact-exponent core (`s = m * r`, `2 ≤ m < r`, `u ∣ m`, `21 ≤ m * r`).
-/

namespace OMA.R_oeis_a099119_R1_H2_R1

open OMA.S_oeis_a099119

private theorem pair_bounds {pair : ℕ × ℕ} (hpair : pair ∈ estimates) :
    0 < pair.1 ∧ pair.1 ≤ 22 ∧ pair.1 < pair.2 ∧ 2 ≤ pair.2 := by
  simp only [estimates, List.mem_cons, List.not_mem_nil, or_false] at hpair
  rcases hpair with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem gcd_self_sub_eq {k d : ℕ} (hd : d ≤ k) :
    Nat.gcd k (k - d) = Nat.gcd k d := by
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
    have hsub : k - (k - d) = d := by omega
    conv_rhs => rw [← hsub]
    exact Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      (Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))

private theorem gcd_sub_eq {k d : ℕ} (hd : d ≤ k) :
    Nat.gcd (k - d) d = Nat.gcd k d := by
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    have hadd : k - d + d = k := Nat.sub_add_cancel hd
    conv_rhs => rw [← hadd]
    exact Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  · exact Nat.dvd_gcd (Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
      (Nat.gcd_dvd_right _ _)

private theorem crt_eliminate {s sfact B p q ep eq P Q inv M : ℕ}
    (hsfact : s.factorial = sfact)
    (hB : 22 * sfact < B * (B - 22))
    (hp : p.Prime) (hq : q.Prime)
    (hep : p ^ ep ∣ (s - 1).factorial) (heq : q ^ eq ∣ (s - 1).factorial)
    (hP : P = p ^ (ep + 1)) (hQ : Q = q ^ (eq + 1))
    (hinv : P * inv % Q = 1 % Q)
    (hBM : B ≤ M * (P * Q))
    (hcheck : estimates.all (fun pair =>
      (List.range M).all (fun m =>
        !(Nat.blt pair.2 (P * (pair.1 * inv % Q) + m * (P * Q)) &&
          (sfact % (P * (pair.1 * inv % Q) + m * (P * Q)) == 0) &&
          (sfact % (P * (pair.1 * inv % Q) + m * (P * Q) - pair.1) == 0)))) = true)
    {pair : ℕ × ℕ} (hpair : pair ∈ estimates) {k : ℕ}
    (hgt : pair.2 < k) (hk : k ∣ s.factorial) (hkd : (k - pair.1) ∣ s.factorial)
    (hp_dvd : p ^ ((s - 1).factorial.factorization p + 1) ∣ k)
    (hq_dvd : q ^ ((s - 1).factorial.factorization q + 1) ∣ (k - pair.1)) : False := by
  obtain ⟨hd_pos, hd_le, h12, _⟩ := pair_bounds hpair
  have hsfact_pos : 0 < sfact := by rw [← hsfact]; exact Nat.factorial_pos s
  rw [hsfact] at hk hkd
  have hP_pos : 0 < P := by rw [hP]; exact pow_pos hp.pos _
  have hQ_pos : 0 < Q := by rw [hQ]; exact pow_pos hq.pos _
  have hQ_gt1 : 1 < Q := by
    rw [hQ]
    calc 1 < q := hq.one_lt
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ (eq + 1) := Nat.pow_le_pow_right hq.pos (by omega)
  have hep_le : ep ≤ (s - 1).factorial.factorization p :=
    (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp hep
  have heq_le : eq ≤ (s - 1).factorial.factorization q :=
    (hq.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp heq
  have hPk : P ∣ k := by
    rw [hP]
    exact (Nat.pow_dvd_pow p (by omega : ep + 1 ≤ (s - 1).factorial.factorization p + 1)).trans hp_dvd
  have hQkd : Q ∣ (k - pair.1) := by
    rw [hQ]
    exact (Nat.pow_dvd_pow q (by omega : eq + 1 ≤ (s - 1).factorial.factorization q + 1)).trans hq_dvd
  have hprod_le : k * (k - pair.1) ≤ 22 * sfact := by
    have hlcm_dvd : Nat.lcm k (k - pair.1) ∣ sfact := Nat.lcm_dvd hk hkd
    have hlcm_le : Nat.lcm k (k - pair.1) ≤ sfact := Nat.le_of_dvd hsfact_pos hlcm_dvd
    have hgcd_dvd : Nat.gcd k (k - pair.1) ∣ pair.1 := by
      rw [gcd_self_sub_eq (by omega)]
      exact Nat.gcd_dvd_right _ _
    have hgcd_le : Nat.gcd k (k - pair.1) ≤ 22 :=
      le_trans (Nat.le_of_dvd hd_pos hgcd_dvd) hd_le
    calc k * (k - pair.1) = Nat.gcd k (k - pair.1) * Nat.lcm k (k - pair.1) :=
          (Nat.gcd_mul_lcm k (k - pair.1)).symm
      _ ≤ 22 * sfact := Nat.mul_le_mul hgcd_le hlcm_le
  have hk_lt_B : k < B := by
    by_contra hge
    have hkB : B ≤ k := by omega
    have hsubB : B - 22 ≤ k - pair.1 := by omega
    have := Nat.mul_le_mul hkB hsubB
    omega
  obtain ⟨t, ht⟩ := hPk
  have hmod_kd : (P * t) % Q = pair.1 % Q := by
    obtain ⟨u, hu⟩ := hQkd
    have hkeq : P * t = pair.1 + Q * u := by omega
    rw [hkeq, Nat.add_mul_mod_self_left]
  have ht_mod : t % Q = pair.1 * inv % Q := by
    have h1 : (P * t * inv) % Q = (pair.1 * inv) % Q := by
      rw [Nat.mul_mod, hmod_kd, ← Nat.mul_mod]
    have h2 : (P * inv * t) % Q = t % Q := by
      rw [Nat.mul_mod, hinv, ← Nat.mul_mod, one_mul]
    rw [← h2]
    have hcomm : P * inv * t = P * t * inv := by ring
    rw [hcomm, h1]
  set m := t / Q with hm_def
  have hk_form : k = P * (pair.1 * inv % Q) + m * (P * Q) := by
    have ht_eq : t = pair.1 * inv % Q + Q * m := by
      rw [← ht_mod, hm_def, add_comm]
      exact (Nat.div_add_mod t Q).symm
    rw [ht, ht_eq]
    ring
  have hm_lt : m < M := by
    by_contra hge
    have hMle : M ≤ m := by omega
    have h1 : M * (P * Q) ≤ m * (P * Q) := Nat.mul_le_mul_right (P * Q) hMle
    omega
  have h1 := List.all_eq_true.mp hcheck pair hpair
  have h2 := List.all_eq_true.mp h1 m (List.mem_range.mpr hm_lt)
  rw [← hk_form] at h2
  have hblt : Nat.blt pair.2 k = true := Nat.blt_eq.mpr hgt
  have hmod1 : (sfact % k == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hk)
  have hmod2 : (sfact % (k - pair.1) == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hkd)
  simp [hblt, hmod1, hmod2] at h2

private theorem prime_dvd_prime_pow_or {s p q : ℕ} (hs : 1 ≤ s) (hs20 : s ≤ 20)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hps : p ∣ s) (hqs : q ∣ s) :
    (s = 6 ∧ ((p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2))) ∨
    (s = 10 ∧ ((p = 2 ∧ q = 5) ∨ (p = 5 ∧ q = 2))) ∨
    (s = 12 ∧ ((p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2))) ∨
    (s = 14 ∧ ((p = 2 ∧ q = 7) ∨ (p = 7 ∧ q = 2))) ∨
    (s = 15 ∧ ((p = 3 ∧ q = 5) ∨ (p = 5 ∧ q = 3))) ∨
    (s = 18 ∧ ((p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2))) ∨
    (s = 20 ∧ ((p = 2 ∧ q = 5) ∨ (p = 5 ∧ q = 2))) := by
  have hp_le : p ≤ s := Nat.le_of_dvd (by omega) hps
  have hq_le : q ≤ s := Nat.le_of_dvd (by omega) hqs
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have hpmem : p ∈ List.range 21 := List.mem_range.mpr (by omega)
  have hqmem : q ∈ List.range 21 := List.mem_range.mpr (by omega)
  have hsmem : s ∈ List.range 21 := List.mem_range.mpr (by omega)
  have hcheck :
      (List.range 21).all (fun s =>
        (List.range 21).all (fun p =>
          (List.range 21).all (fun q =>
            !(decide (1 ≤ s) && decide p.Prime && decide q.Prime && decide (p ≠ q) &&
              (s % p == 0) && (s % q == 0)) ||
            decide ((s = 6 ∧ ((p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2))) ∨
              (s = 10 ∧ ((p = 2 ∧ q = 5) ∨ (p = 5 ∧ q = 2))) ∨
              (s = 12 ∧ ((p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2))) ∨
              (s = 14 ∧ ((p = 2 ∧ q = 7) ∨ (p = 7 ∧ q = 2))) ∨
              (s = 15 ∧ ((p = 3 ∧ q = 5) ∨ (p = 5 ∧ q = 3))) ∨
              (s = 18 ∧ ((p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2))) ∨
              (s = 20 ∧ ((p = 2 ∧ q = 5) ∨ (p = 5 ∧ q = 2))))))) = true := by decide
  have h1 := List.all_eq_true.mp hcheck s hsmem
  have h2 := List.all_eq_true.mp h1 p hpmem
  have h3 := List.all_eq_true.mp h2 q hqmem
  have hsp : (s % p == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hps)
  have hsq : (s % q == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hqs)
  simp [hs, hp, hq, hpq, hsp, hsq] at h3
  exact h3

private theorem small_s_impossible {pair : ℕ × ℕ} (hpair : pair ∈ estimates)
    {s p q k : ℕ} (hs20 : s ≤ 20) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hps : p ∣ s) (hqs : q ∣ s) (hgt : pair.2 < k)
    (hk : k ∣ s.factorial) (hkd : (k - pair.1) ∣ s.factorial)
    (hp_dvd : p ^ ((s - 1).factorial.factorization p + 1) ∣ k)
    (hq_dvd : q ^ ((s - 1).factorial.factorization q + 1) ∣ (k - pair.1)) : False := by
  have hs1 : 1 ≤ s := by
    by_contra h0
    have hs0 : s = 0 := by omega
    subst hs0
    rw [Nat.factorial_zero] at hk
    have := Nat.le_of_dvd (by decide) hk
    obtain ⟨_, _, _, h2ge⟩ := pair_bounds hpair
    omega
  rcases prime_dvd_prime_pow_or hs1 hs20 hp hq hpq hps hqs with
    ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
    ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
    ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
    ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
    ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
    ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
    ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact crt_eliminate (sfact := 720) (B := 148) (ep := 3) (eq := 1) (P := 16) (Q := 9) (inv := 4) (M := 2)
      (by decide) (by decide) hp hq (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide)
      hpair hgt hk hkd hp_dvd hq_dvd
  · exact crt_eliminate (sfact := 720) (B := 148) (ep := 1) (eq := 3) (P := 9) (Q := 16) (inv := 9) (M := 2)
      (by decide) (by decide) hp hq (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide)
      hpair hgt hk hkd hp_dvd hq_dvd
  · exact crt_eliminate (sfact := 3628800) (B := 8957) (ep := 7) (eq := 1) (P := 256) (Q := 25) (inv := 21) (M := 2)
      (by decide) (by decide) hp hq (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide)
      hpair hgt hk hkd hp_dvd hq_dvd
  · exact crt_eliminate (sfact := 3628800) (B := 8957) (ep := 1) (eq := 7) (P := 25) (Q := 256) (inv := 41) (M := 2)
      (by decide) (by decide) hp hq (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide)
      hpair hgt hk hkd hp_dvd hq_dvd
  · exact crt_eliminate (sfact := 479001600) (B := 102677) (ep := 8) (eq := 4) (P := 512) (Q := 243) (inv := 215) (M := 1)
      (by decide) (by decide) hp hq (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide)
      hpair hgt hk hkd hp_dvd hq_dvd
  · exact crt_eliminate (sfact := 479001600) (B := 102677) (ep := 4) (eq := 8) (P := 243) (Q := 512) (inv := 59) (M := 1)
      (by decide) (by decide) hp hq (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide)
      hpair hgt hk hkd hp_dvd hq_dvd
  · exact crt_eliminate (sfact := 87178291200) (B := 1384913) (ep := 10) (eq := 1) (P := 2048) (Q := 49) (inv := 44) (M := 14)
      (by decide) (by decide) hp hq (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide)
      hpair hgt hk hkd hp_dvd hq_dvd
  · exact crt_eliminate (sfact := 87178291200) (B := 1384913) (ep := 1) (eq := 10) (P := 49) (Q := 2048) (inv := 209) (M := 14)
      (by decide) (by decide) hp hq (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide)
      hpair hgt hk hkd hp_dvd hq_dvd
  · exact crt_eliminate (sfact := 1307674368000) (B := 5363681) (ep := 5) (eq := 2) (P := 729) (Q := 125) (inv := 119) (M := 59)
      (by decide) (by decide) hp hq (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide)
      hpair hgt hk hkd hp_dvd hq_dvd
  · exact crt_eliminate (sfact := 1307674368000) (B := 5363681) (ep := 2) (eq := 5) (P := 125) (Q := 729) (inv := 35) (M := 59)
      (by decide) (by decide) hp hq (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide)
      hpair hgt hk hkd hp_dvd hq_dvd
  · exact crt_eliminate (sfact := 6402373705728000) (B := 375302862) (ep := 15) (eq := 6) (P := 65536) (Q := 2187) (inv := 1921) (M := 3)
      (by decide) (by decide) hp hq (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide)
      hpair hgt hk hkd hp_dvd hq_dvd
  · exact crt_eliminate (sfact := 6402373705728000) (B := 375302862) (ep := 6) (eq := 15) (P := 2187) (Q := 65536) (inv := 7971) (M := 3)
      (by decide) (by decide) hp hq (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide)
      hpair hgt hk hkd hp_dvd hq_dvd
  · exact crt_eliminate (sfact := 2432902008176640000) (B := 7315999215) (ep := 16) (eq := 3) (P := 131072) (Q := 625) (inv := 158) (M := 90)
      (by decide) (by decide) hp hq (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide)
      hpair hgt hk hkd hp_dvd hq_dvd
  · exact crt_eliminate (sfact := 2432902008176640000) (B := 7315999215) (ep := 3) (eq := 16) (P := 625) (Q := 131072) (inv := 97937) (M := 90)
      (by decide) (by decide) hp hq (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide)
      hpair hgt hk hkd hp_dvd hq_dvd

private theorem mul_le_fact_val {p : ℕ} (hp : p.Prime) (r : ℕ) :
    r ≤ (r * p).factorial.factorization p := by
  induction r with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    have hp2 : 2 ≤ p := hp.two_le
    have hpos : 0 < (r + 1) * p := Nat.mul_pos (Nat.succ_pos r) hp.pos
    have hpred_ge : r * p ≤ (r + 1) * p - 1 := by
      have : (r + 1) * p = r * p + p := by ring
      omega
    have hle_pred : (r * p).factorial.factorization p ≤
        ((r + 1) * p - 1).factorial.factorization p :=
      (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).mpr
        (Nat.factorial_dvd_factorial hpred_ge) p
    have hmul_fac : 1 ≤ ((r + 1) * p).factorization p :=
      (hp.dvd_iff_one_le_factorization hpos.ne').mp (dvd_mul_left p (r + 1))
    have hfact_eq : ((r + 1) * p).factorial = ((r + 1) * p) * ((r + 1) * p - 1).factorial :=
      (Nat.mul_factorial_pred hpos.ne').symm
    rw [hfact_eq, Nat.factorization_mul hpos.ne' (Nat.factorial_ne_zero _)]
    change r + 1 ≤ ((r + 1) * p).factorization p + ((r + 1) * p - 1).factorial.factorization p
    omega

private theorem div_le_pred_fact_val_succ {s p : ℕ} (hp : p.Prime) (hps : p ∣ s) (hs : 1 ≤ s) :
    s / p ≤ (s - 1).factorial.factorization p + 1 := by
  obtain ⟨m, rfl⟩ := hps
  have hm1 : 1 ≤ m := by
    by_contra h0
    have : m = 0 := by omega
    subst this
    omega
  rw [Nat.mul_div_cancel_left m hp.pos]
  have hp2 : 2 ≤ p := hp.two_le
  have hle_pred : (m - 1) * p ≤ p * m - 1 := by
    cases m with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel]
      have : p * (k + 1) = k * p + p := by ring
      omega
  have h1 := mul_le_fact_val hp (m - 1)
  have h2 : ((m - 1) * p).factorial.factorization p ≤ (p * m - 1).factorial.factorization p :=
    (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).mpr
      (Nat.factorial_dvd_factorial hle_pred) p
  omega

private theorem val_d_lt_limiting {s p q d : ℕ} (hs21 : 21 ≤ s)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hps : p ∣ s) (hqs : q ∣ s)
    (hd_pos : 0 < d) (hd_le : d ≤ 22) :
    d.factorization p < (s - 1).factorial.factorization p + 1 := by
  have hdiv_le : s / p ≤ (s - 1).factorial.factorization p + 1 :=
    div_le_pred_fact_val_succ hp hps (by omega)
  have hpq_dvd : p * q ∣ s :=
    ((Nat.coprime_primes hp hq).mpr hpq).mul_dvd_of_dvd_of_dvd hps hqs
  have hq_dvd_div : q ∣ s / p := by
    obtain ⟨t, ht⟩ := hpq_dvd
    refine ⟨t, ?_⟩
    have : p * (q * t) = s := by rw [← mul_assoc]; exact ht.symm
    have hdiv : s / p = q * t := by
      rw [← this, Nat.mul_div_cancel_left _ hp.pos]
    exact hdiv
  have hdiv_ge_q : q ≤ s / p := by
    have hpos : 0 < s / p := Nat.div_pos (Nat.le_of_dvd (by omega) hps) hp.pos
    exact Nat.le_of_dvd hpos hq_dvd_div
  by_cases hp2 : p = 2
  · subst hp2
    have hval_le : d.factorization 2 ≤ 4 := by
      by_contra hgt
      have h5 : 5 ≤ d.factorization 2 := by omega
      have hdvd : 2 ^ 5 ∣ d := (hp.pow_dvd_iff_le_factorization (by omega)).mpr h5
      have := Nat.le_of_dvd hd_pos hdvd
      omega
    have : 10 ≤ s / 2 := by omega
    omega
  · by_cases hp3 : p = 3
    · subst hp3
      have hval_le : d.factorization 3 ≤ 2 := by
        by_contra hgt
        have h3 : 3 ≤ d.factorization 3 := by omega
        have hdvd : 3 ^ 3 ∣ d := (hp.pow_dvd_iff_le_factorization (by omega)).mpr h3
        have := Nat.le_of_dvd hd_pos hdvd
        omega
      have : 7 ≤ s / 3 := by omega
      omega
    · have hp5 : 5 ≤ p := by
        have h2 : 2 ≤ p := hp.two_le
        have h4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp
        omega
      have hval_le : d.factorization p ≤ 1 := by
        by_contra hgt
        have h2 : 2 ≤ d.factorization p := by omega
        have hdvd : p ^ 2 ∣ d := (hp.pow_dvd_iff_le_factorization (by omega)).mpr h2
        have hle1 : p ^ 2 ≤ d := Nat.le_of_dvd hd_pos hdvd
        have hle2 : 25 ≤ p ^ 2 := by nlinarith
        omega
      have hq2 : 2 ≤ q := hq.two_le
      omega

private theorem factorization_factorial_lt_sq {r n : ℕ} (hr : r.Prime) (hn : n < r ^ 2) :
    n.factorial.factorization r = n / r := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih (by omega)
    rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero n) (Nat.factorial_ne_zero n)]
    change (n + 1).factorization r + n.factorial.factorization r = (n + 1) / r
    rw [ih']
    by_cases hdvd : r ∣ n + 1
    · have hge1 : 1 ≤ (n + 1).factorization r :=
        (hr.dvd_iff_one_le_factorization (Nat.succ_ne_zero n)).mp hdvd
      have hlt2 : (n + 1).factorization r < 2 := by
        by_contra hge2
        have h2 : 2 ≤ (n + 1).factorization r := by omega
        have hsq : r ^ 2 ∣ n + 1 := (hr.pow_dvd_iff_le_factorization (Nat.succ_ne_zero n)).mpr h2
        have := Nat.le_of_dvd (Nat.succ_pos n) hsq
        omega
      have hval1 : (n + 1).factorization r = 1 := by omega
      obtain ⟨c, hc⟩ := hdvd
      have hc_pos : 0 < c := by
        by_contra h0
        have : c = 0 := by omega
        subst this
        omega
      have hdiv1 : (n + 1) / r = c := by rw [hc, Nat.mul_div_cancel_left c hr.pos]
      have hdiv2 : n / r = c - 1 := by
        have hn_eq : n = (c - 1) * r + (r - 1) := by
          cases c with
          | zero => omega
          | succ c' =>
            simp only [Nat.add_sub_cancel]
            have : r * (c' + 1) = c' * r + r := by ring
            have hr1 : 1 ≤ r := hr.pos
            omega
        rw [hn_eq, Nat.add_comm, Nat.add_mul_div_right _ _ hr.pos]
        have hr1 : r - 1 < r := Nat.sub_lt hr.pos Nat.one_pos
        rw [Nat.div_eq_of_lt hr1, zero_add]
      omega
    · have hval0 : (n + 1).factorization r = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hdvd
      have hmod : (n + 1) % r ≠ 0 := fun h => hdvd (Nat.dvd_of_mod_eq_zero h)
      have hdiv_eq : (n + 1) / r = n / r := by
        have h1 := Nat.div_add_mod (n + 1) r
        have h2 := Nat.div_add_mod n r
        have hm1 : (n + 1) % r < r := Nat.mod_lt _ hr.pos
        have hm2 : n % r < r := Nat.mod_lt _ hr.pos
        have hlt_a : r * ((n + 1) / r) < r * (n / r + 1) := by
          have : r * (n / r + 1) = r * (n / r) + r := by ring
          omega
        have hlt_b : r * (n / r) < r * ((n + 1) / r + 1) := by
          have : r * ((n + 1) / r + 1) = r * ((n + 1) / r) + r := by ring
          omega
        have hle1 : (n + 1) / r ≤ n / r := by
          have := lt_of_mul_lt_mul_left hlt_a (Nat.zero_le r)
          omega
        have hle2 : n / r ≤ (n + 1) / r := by
          have := lt_of_mul_lt_mul_left hlt_b (Nat.zero_le r)
          omega
        omega
      omega

private theorem pred_mul_fact_val {m r : ℕ} (hr : r.Prime) (hm : 2 ≤ m) (hmr : m < r) :
    (m * r - 1).factorial.factorization r + 1 = m := by
  have hlt : m * r - 1 < r ^ 2 := by
    have : m * r < r * r := Nat.mul_lt_mul_of_pos_right hmr hr.pos
    have hpos : 0 < m * r := Nat.mul_pos (by omega) hr.pos
    rw [sq]
    omega
  rw [factorization_factorial_lt_sq hr hlt]
  have hdiv : (m * r - 1) / r = m - 1 := by
    have heq : m * r - 1 = (m - 1) * r + (r - 1) := by
      cases m with
      | zero => omega
      | succ m' =>
        simp only [Nat.add_sub_cancel]
        have : (m' + 1) * r = m' * r + r := by ring
        have hr1 : 1 ≤ r := hr.pos
        omega
    rw [heq, add_comm, Nat.add_mul_div_right _ _ hr.pos,
      Nat.div_eq_of_lt (Nat.sub_lt hr.pos Nat.one_pos), zero_add]
  omega

private theorem strip_gcd_val {p d g x y e : ℕ} (hp : p.Prime)
    (hd_pos : 0 < d) (hx_pos : 0 < x) (hg_pos : 0 < g)
    (hg_eq : g = Nat.gcd x d) (hx_eq : x = g * y) (hg_dvd : g ∣ d)
    (hvd_lt : d.factorization p < e) (hpow : p ^ e ∣ x) :
    ¬ p ∣ (d / g) ∧ p ^ (e - d.factorization p) ∣ y := by
  have he_le : e ≤ x.factorization p :=
    (hp.pow_dvd_iff_le_factorization (by omega)).mp hpow
  have hgd_val : g.factorization p = d.factorization p := by
    rw [hg_eq, Nat.factorization_gcd (by omega) (by omega)]
    change min (x.factorization p) (d.factorization p) = d.factorization p
    omega
  have hdg_pos : 0 < d / g := Nat.div_pos (Nat.le_of_dvd hd_pos hg_dvd) hg_pos
  have hd_eq : d = g * (d / g) := (Nat.mul_div_cancel' hg_dvd).symm
  have hdg_val : (d / g).factorization p = 0 := by
    have hfac : d.factorization = g.factorization + (d / g).factorization := by
      conv_lhs => rw [hd_eq]
      exact Nat.factorization_mul (by omega) (by omega)
    have h := congrArg (fun f => f p) hfac
    change d.factorization p = g.factorization p + (d / g).factorization p at h
    omega
  have hndvd : ¬ p ∣ (d / g) := by
    intro h
    have h1 := (hp.dvd_iff_one_le_factorization (by omega)).mp h
    omega
  have hy_pos : 0 < y := by
    by_contra h0
    have : y = 0 := by omega
    subst this
    omega
  have hy_val : e - d.factorization p ≤ y.factorization p := by
    have hfac : x.factorization = g.factorization + y.factorization := by
      conv_lhs => rw [hx_eq]
      exact Nat.factorization_mul (by omega) (by omega)
    have h := congrArg (fun f => f p) hfac
    change x.factorization p = g.factorization p + y.factorization p at h
    omega
  exact ⟨hndvd, (hp.pow_dvd_iff_le_factorization (by omega)).mpr hy_val⟩

/-- Small-limiting-primes coprime factorial-divisor core (`21 ≤ s`, `p^2 ≤ s`, `q^2 ≤ s`):
after eliminating `s ≤ 20` and dividing out `g = gcd(k, d)`, no coprime factorial-divisor pair
`(a, b)` with `a = b + d / g` and `g * a * b ∣ s!` can carry both shifted limiting prime powers. -/
def H1 : Prop :=
  ∀ pair ∈ estimates, ∀ s p q g a b : ℕ,
    21 ≤ s → p.Prime → q.Prime → p ≠ q → p * q ∣ s → p ^ 2 ≤ s → q ^ 2 ≤ s →
    g ∣ pair.1 → 0 < g → ¬ p ∣ (pair.1 / g) → ¬ q ∣ (pair.1 / g) →
    a = b + pair.1 / g → Nat.Coprime a b → pair.2 < g * a →
    g * a * b ∣ s.factorial →
    p ^ ((s - 1).factorial.factorization p + 1 - pair.1.factorization p) ∣ a →
    q ^ ((s - 1).factorial.factorization q + 1 - pair.1.factorization q) ∣ b → False

/-- Large-limiting-prime exact-exponent core (`s = m * r` with `2 ≤ m < r`, `u ∣ m`, `21 ≤ m * r`):
when one limiting prime `r` exceeds `√s`, Legendre's formula collapses `v_r((m * r - 1)!) + 1 = m`
exactly, unifying both orientations (`x = y + d / g` and `y = x + d / g`). -/
def H2 : Prop :=
  ∀ pair ∈ estimates, ∀ m r u g x y : ℕ,
    21 ≤ m * r → 2 ≤ m → m < r → r.Prime → u.Prime → u ∣ m →
    g ∣ pair.1 → 0 < g → ¬ r ∣ (pair.1 / g) → ¬ u ∣ (pair.1 / g) →
    (x = y + pair.1 / g ∨ y = x + pair.1 / g) → Nat.Coprime x y →
    pair.2 < g * max x y → g * x * y ∣ (m * r).factorial →
    r ^ (m - pair.1.factorization r) ∣ x →
    u ^ ((m * r - 1).factorial.factorization u + 1 - pair.1.factorization u) ∣ y → False

theorem main : H1 → H2 → OMA.R_oeis_a099119_R1.H2 := by
  intro h1 h2 pair hpair s p q k hp hq hpq hps hqs hgt hk hkd hp_dvd hq_dvd
  by_cases hs20 : s ≤ 20
  · exact small_s_impossible hpair hs20 hp hq hpq hps hqs hgt hk hkd hp_dvd hq_dvd
  have hs21 : 21 ≤ s := by omega
  obtain ⟨hd_pos, hd_le, h12, _⟩ := pair_bounds hpair
  have hk_pos : 0 < k := by omega
  have hkd_pos : 0 < k - pair.1 := by omega
  have hpq_dvd : p * q ∣ s :=
    ((Nat.coprime_primes hp hq).mpr hpq).mul_dvd_of_dvd_of_dvd hps hqs
  set g := Nat.gcd k pair.1 with hg_def
  have hg_dvd_d : g ∣ pair.1 := Nat.gcd_dvd_right k pair.1
  have hg_dvd_k : g ∣ k := Nat.gcd_dvd_left k pair.1
  have hg_dvd_kd : g ∣ (k - pair.1) := Nat.dvd_sub hg_dvd_k hg_dvd_d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right k hd_pos
  set a := k / g with ha_def
  set b := (k - pair.1) / g with hb_def
  have hga : g * a = k := Nat.mul_div_cancel' hg_dvd_k
  have hgb : g * b = k - pair.1 := Nat.mul_div_cancel' hg_dvd_kd
  have hgd : g * (pair.1 / g) = pair.1 := Nat.mul_div_cancel' hg_dvd_d
  have hab_eq : a = b + pair.1 / g := by
    apply Nat.eq_of_mul_eq_mul_left hg_pos
    rw [mul_add, hga, hgb, hgd]
    omega
  have hcop : Nat.Coprime a b := by
    have hgcd_eq : Nat.gcd k (k - pair.1) = g := gcd_self_sub_eq (by omega)
    have hpos_gcd : 0 < Nat.gcd k (k - pair.1) := by rw [hgcd_eq]; exact hg_pos
    have h := Nat.coprime_div_gcd_div_gcd hpos_gcd
    rw [hgcd_eq] at h
    exact h
  have hgab_dvd : g * a * b ∣ s.factorial := by
    have hg_fact : g ∣ s.factorial := hg_dvd_k.trans hk
    obtain ⟨u, hu⟩ := hg_fact
    have ha_u : a ∣ u := by
      have : g * a ∣ g * u := by rw [hga, ← hu]; exact hk
      exact (Nat.mul_dvd_mul_iff_left hg_pos).mp this
    have hb_u : b ∣ u := by
      have : g * b ∣ g * u := by rw [hgb, ← hu]; exact hkd
      exact (Nat.mul_dvd_mul_iff_left hg_pos).mp this
    have hab_u : a * b ∣ u := hcop.mul_dvd_of_dvd_of_dvd ha_u hb_u
    rw [hu, mul_assoc]
    exact mul_dvd_mul_left g hab_u
  have hvp_lt : pair.1.factorization p < (s - 1).factorial.factorization p + 1 :=
    val_d_lt_limiting hs21 hp hq hpq hps hqs hd_pos hd_le
  have hvq_lt : pair.1.factorization q < (s - 1).factorial.factorization q + 1 :=
    val_d_lt_limiting hs21 hq hp hpq.symm hqs hps hd_pos hd_le
  obtain ⟨hnp_dg, hpa⟩ :=
    strip_gcd_val hp hd_pos hk_pos hg_pos hg_def hga.symm hg_dvd_d hvp_lt hp_dvd
  have hg_sub_eq : g = Nat.gcd (k - pair.1) pair.1 := (gcd_sub_eq (by omega)).symm
  obtain ⟨hnq_dg, hqb⟩ :=
    strip_gcd_val hq hd_pos hkd_pos hg_pos hg_sub_eq hgb.symm hg_dvd_d hvq_lt hq_dvd
  by_cases hsmall : p ^ 2 ≤ s ∧ q ^ 2 ≤ s
  · exact h1 pair hpair s p q g a b hs21 hp hq hpq hpq_dvd hsmall.1 hsmall.2
      hg_dvd_d hg_pos hnp_dg hnq_dg hab_eq hcop (by rw [hga]; exact hgt) hgab_dvd hpa hqb
  · have hlarge : s < p ^ 2 ∨ s < q ^ 2 := by omega
    rcases hlarge with hsp | hsq
    · set m := s / p with hm_def
      have hmr_eq : m * p = s := Nat.div_mul_cancel hps
      have hqm : q ∣ m := by
        obtain ⟨t, ht⟩ := hpq_dvd
        refine ⟨t, ?_⟩
        apply Nat.eq_of_mul_eq_mul_right hp.pos
        rw [hmr_eq, ht]
        ring
      have hm_pos : 0 < m :=
        Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hmr_eq; omega)
      have hm2 : 2 ≤ m := le_trans hq.two_le (Nat.le_of_dvd hm_pos hqm)
      have hmp : m < p := by
        rw [sq] at hsp
        nlinarith
      have hleg : (m * p - 1).factorial.factorization p + 1 = m :=
        pred_mul_fact_val hp hm2 hmp
      have hba : b ≤ a := by rw [hab_eq]; exact Nat.le_add_right b _
      have hmax : max a b = a := max_eq_left hba
      rw [← hmr_eq] at hs21 hgab_dvd hpa hqb
      rw [hleg] at hpa
      exact h2 pair hpair m p q g a b hs21 hm2 hmp hp hq hqm
        hg_dvd_d hg_pos hnp_dg hnq_dg (Or.inl hab_eq) hcop
        (by rw [hmax, hga]; exact hgt) hgab_dvd hpa hqb
    · set m := s / q with hm_def
      have hmr_eq : m * q = s := Nat.div_mul_cancel hqs
      have hpm : p ∣ m := by
        obtain ⟨t, ht⟩ := hpq_dvd
        refine ⟨t, ?_⟩
        apply Nat.eq_of_mul_eq_mul_right hq.pos
        rw [hmr_eq, ht]
        ring
      have hm_pos : 0 < m :=
        Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hmr_eq; omega)
      have hm2 : 2 ≤ m := le_trans hp.two_le (Nat.le_of_dvd hm_pos hpm)
      have hmq : m < q := by
        rw [sq] at hsq
        nlinarith
      have hleg : (m * q - 1).factorial.factorization q + 1 = m :=
        pred_mul_fact_val hq hm2 hmq
      have hba : b ≤ a := by rw [hab_eq]; exact Nat.le_add_right b _
      have hmax : max b a = a := max_eq_right hba
      have hgab_comm : g * b * a = g * a * b := by ring
      rw [← hmr_eq] at hs21 hgab_dvd hpa hqb
      rw [hleg] at hqb
      exact h2 pair hpair m q p g b a hs21 hm2 hmq hq hp hpm
        hg_dvd_d hg_pos hnq_dg hnp_dg (Or.inr hab_eq) hcop.symm
        (by rw [hmax, hga]; exact hgt) (by rw [hgab_comm]; exact hgab_dvd) hqb hpa

end OMA.R_oeis_a099119_R1_H2_R1
