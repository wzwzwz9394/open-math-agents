import OMAReductions.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R4_H2_R1

-- Source: https://oeis.org/A376338
-- Credit: @mradon1337

namespace OMA.P_oeis_a376338_R1_H2_R4_H1_R1_H2_R4_H2_R1_H1

open OMA.S_oeis_a376338

private lemma two_pow_dvd_prime_sub_one {q x k : ℕ} (hq : q.Prime) (hq_odd : Odd q)
    (hdvd : q ∣ x ^ (2 ^ k) + 1) : 2 ^ (k + 1) ∣ q - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have h1 : ((x ^ (2 ^ k) + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
  have hpow : (x : ZMod q) ^ (2 ^ k) = -1 := by
    push_cast at h1
    exact eq_neg_of_add_eq_zero_left h1
  have hne0 : (x : ZMod q) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by positivity)] at hpow
    have hq2 : (1 : ZMod q) ≠ 0 := one_ne_zero
    exact hq2 (neg_eq_zero.mp hpow.symm)
  have hpow2 : (x : ZMod q) ^ (2 ^ (k + 1)) = 1 := by
    rw [pow_succ, pow_mul, hpow]
    norm_num
  have hne1 : (x : ZMod q) ^ (2 ^ k) ≠ 1 := by
    rw [hpow]
    intro hneg
    have h2z : (2 : ZMod q) = 0 := by
      have hsub : (1 : ZMod q) - (-1 : ZMod q) = 0 := by rw [hneg, sub_self]
      ring_nf at hsub
      exact hsub
    have h2dvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h2z)
    have hqle : q ≤ 2 := Nat.le_of_dvd (by omega) h2dvd
    rcases hq_odd with ⟨r, hr⟩
    have hq2 := hq.two_le
    omega
  have hord_dvd : orderOf (x : ZMod q) ∣ 2 ^ (k + 1) := orderOf_dvd_of_pow_eq_one hpow2
  have hord_ndvd : ¬ orderOf (x : ZMod q) ∣ 2 ^ k := by
    intro h
    exact hne1 (orderOf_dvd_iff_pow_eq_one.mp h)
  have hord_eq : orderOf (x : ZMod q) = 2 ^ (k + 1) := by
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp hord_dvd with ⟨j, hjle, hjeq⟩
    have hjk : j = k + 1 := by
      by_contra hne
      have hjlek : j ≤ k := by omega
      exact hord_ndvd (hjeq ▸ Nat.pow_dvd_pow 2 hjlek)
    rw [hjeq, hjk]
  rw [← hord_eq]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hne0)

private lemma totient_eq_prod_of_squarefree {m : ℕ} (hm : Squarefree m) :
    m.totient = ∏ q ∈ m.primeFactors, (q - 1) := by
  have hm0 : m ≠ 0 := hm.ne_zero
  rw [Nat.totient_eq_prod_factorization hm0]
  refine Finset.prod_congr rfl fun q hq => ?_
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_dvd : q ∣ m := Nat.dvd_of_mem_primeFactors hq
  have hq2 : ¬ q ^ 2 ∣ m := by
    intro h2
    have h1 := hm q (by simpa [sq] using h2)
    exact hq_pr.ne_one (Nat.isUnit_iff.mp h1)
  have hfac1 : m.factorization q = 1 := by
    have hpos : 0 < m.factorization q :=
      Nat.Prime.factorization_pos_of_dvd hq_pr hm0 hq_dvd
    have hle1 : m.factorization q ≤ 1 := by
      by_contra hgt
      have hge2 : 2 ≤ m.factorization q := by omega
      exact hq2 (dvd_trans (Nat.pow_dvd_pow q hge2) (Nat.ordProj_dvd m q))
    omega
  rw [hfac1]
  simp

private lemma dvd_prod_two_distinct {S : Finset ℕ} {f : ℕ → ℕ} {a b : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    f a * f b ∣ ∏ x ∈ S, f x := by
  have hsub : ({a, b} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hdvd := Finset.prod_dvd_prod_of_subset {a, b} S f hsub
  rw [Finset.prod_pair hab] at hdvd
  exact hdvd

private lemma pow_four_sub_one_dvd_pow_sub_one {p a : ℕ} (h4 : 4 ∣ a) :
    p ^ 4 - 1 ∣ p ^ a - 1 := by
  rcases h4 with ⟨k, rfl⟩
  rw [pow_mul]
  simpa using Nat.sub_dvd_pow_sub_pow (p ^ 4) 1 k

private lemma odd_pow_add_one_dvd {x e : ℕ} (he : Odd e) :
    x + 1 ∣ x ^ e + 1 := by
  rcases he with ⟨j, rfl⟩
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases hx0 : x = 0
    · subst hx0; simp
    have h1 : x ^ (2 * (j + 1) + 1) + 1 =
        x ^ 2 * (x ^ (2 * j + 1) + 1) - (x ^ 2 - 1) := by
      have hpow : x ^ (2 * (j + 1) + 1) = x ^ 2 * x ^ (2 * j + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]
      have hmul : x ^ 2 * (x ^ (2 * j + 1) + 1) = x ^ 2 * x ^ (2 * j + 1) + x ^ 2 := by ring
      rw [hmul]
      have hx1 : 1 ≤ x ^ 2 := Nat.one_le_pow _ _ (by omega)
      omega
    have h2 : x + 1 ∣ x ^ 2 - 1 := by
      have : x ^ 2 - 1 = (x + 1) * (x - 1) := by
        zify [show 1 ≤ x ^ 2 from Nat.one_le_pow _ _ (by omega), show 1 ≤ x by omega]
        ring
      exact ⟨x - 1, this⟩
    rw [h1]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right ih _) h2

end OMA.P_oeis_a376338_R1_H2_R4_H1_R1_H2_R4_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R4_H2_R1.H1 := by
  intro p a hp_le hp_pr hp8 ha3 ha4 hsq _ hterm
  rcases hterm with ⟨_, hq_eq⟩
  have hp7 : 7 ≤ p := by omega
  have ha0 : a ≠ 0 := by omega
  have hpa_odd : Odd (p ^ a) := Odd.pow (hp_pr.odd_of_ne_two (by omega))
  have h2dvd : 2 ∣ p ^ a + 1 := by
    rcases hpa_odd with ⟨u, hu⟩
    exact ⟨u + 1, by omega⟩
  set m := (p ^ a + 1) / 2
  have h2m : 2 * m = p ^ a + 1 := Nat.mul_div_cancel' h2dvd
  have hpa_mod8 : p ^ a % 8 = 1 := by
    rcases ha4 with ⟨k, rfl⟩
    rw [pow_mul, Nat.pow_mod]
    have hp4 : p ^ 4 % 8 = 1 := by
      have : p % 8 = 7 := hp8
      rw [Nat.pow_mod, this]
    rw [hp4]
    simp
  have hm_odd : Odd m := by
    rw [Nat.odd_iff]
    omega
  have hm_cop : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    rcases hm_odd with ⟨u, hu⟩; omega)
  have htot_pa : (p ^ a).totient = p ^ (a - 1) * (p - 1) := Nat.totient_prime_pow hp_pr (by omega)
  have htot_pa1 : (p ^ a + 1).totient = m.totient := by
    rw [← h2m, Nat.totient_mul hm_cop, Nat.totient_two, one_mul]
  have hnat_eq : p ^ (a - 1) * (p - 1) = 2 * m.totient + 2 := by
    rw [htot_pa, htot_pa1] at hq_eq
    have hq2 : ((p ^ (a - 1) * (p - 1) : ℕ) : ℚ) = ((2 * m.totient + 2 : ℕ) : ℚ) := by
      have h1 : ((2 * m.totient + 2 : ℕ) : ℚ) = 2 * (m.totient : ℚ) + 2 := by push_cast; ring
      rw [h1]
      linarith
    exact Nat.cast_injective hq2
  have h_id : p * (2 * m.totient) + (p + 1) = (p ^ a - 1) * (p - 1) := by
    have hpa_ge : 1 ≤ p ^ a := Nat.one_le_pow _ _ (by omega)
    have hpp : p * p ^ (a - 1) = p ^ a := by
      conv_rhs => rw [show a = (a - 1) + 1 by omega, pow_succ']
    have h1 : p * (2 * m.totient + 2) = p ^ a * (p - 1) := by
      rw [← hnat_eq, ← mul_assoc, hpp]
    zify [hpa_ge, show 1 ≤ p by omega] at h1 ⊢
    linarith
  set t := (p + 1).factorization 2
  have h2t_dvd : 2 ^ t ∣ p + 1 := Nat.ordProj_dvd (p + 1) 2
  have h2t1_ndvd : ¬ 2 ^ (t + 1) ∣ p + 1 :=
    Nat.pow_succ_factorization_not_dvd (by omega) Nat.prime_two
  have h2_pm1 : 2 ∣ p - 1 := by omega
  have h2_p2p1 : 2 ∣ p ^ 2 + 1 := by
    have hpo : Odd (p ^ 2) := Odd.pow (hp_pr.odd_of_ne_two (by omega))
    rcases hpo with ⟨u, hu⟩
    exact ⟨u + 1, by omega⟩
  have hp4_fac : p ^ 4 - 1 = (p - 1) * (p + 1) * (p ^ 2 + 1) := by
    zify [show 1 ≤ p ^ 4 from Nat.one_le_pow _ _ (by omega), show 1 ≤ p by omega]
    ring
  have h2t2_p4 : 2 ^ (t + 2) ∣ p ^ 4 - 1 := by
    rw [hp4_fac]
    have hmul : 2 * 2 ^ t * 2 ∣ (p - 1) * (p + 1) * (p ^ 2 + 1) :=
      mul_dvd_mul (mul_dvd_mul h2_pm1 h2t_dvd) h2_p2p1
    have hpow : 2 ^ (t + 2) = 2 * 2 ^ t * 2 := by ring
    rwa [hpow]
  have h2t1_rhs : 2 ^ (t + 1) ∣ (p ^ a - 1) * (p - 1) := by
    have h1 : 2 ^ (t + 2) ∣ p ^ a - 1 :=
      dvd_trans h2t2_p4 (OMA.P_oeis_a376338_R1_H2_R4_H1_R1_H2_R4_H2_R1_H1.pow_four_sub_one_dvd_pow_sub_one ha4)
    exact dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (dvd_mul_of_dvd_left h1 _)
  have h_ndvd_tot : ¬ 2 ^ (t + 1) ∣ 2 * m.totient := by
    intro hdiv
    have hmul : 2 ^ (t + 1) ∣ p * (2 * m.totient) := dvd_mul_of_dvd_right hdiv p
    have hsub : p + 1 = (p ^ a - 1) * (p - 1) - p * (2 * m.totient) := by omega
    rw [hsub] at h2t1_ndvd
    exact h2t1_ndvd (Nat.dvd_sub h2t1_rhs hmul)
  have hm_gt1 : 1 < m := by
    have : 7 ^ 3 ≤ p ^ a := by
      calc
        7 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp7 3
        _ ≤ p ^ a := Nat.pow_le_pow_right (by omega) ha3
    omega
  have htot_prod : m.totient = ∏ q ∈ m.primeFactors, (q - 1) :=
    OMA.P_oeis_a376338_R1_H2_R4_H1_R1_H2_R4_H2_R1_H1.totient_eq_prod_of_squarefree hsq
  have hcard_ge2 : 2 ≤ m.primeFactors.card := by
    by_contra hlt
    have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hm_gt1
    have hcard1 : m.primeFactors.card = 1 := by
      have := hne.card_pos
      omega
    rcases Finset.card_eq_one.mp hcard1 with ⟨q, hq_eq_pf⟩
    have hq_mem : q ∈ m.primeFactors := by rw [hq_eq_pf]; exact Finset.mem_singleton_self q
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have htot_q : m.totient = q - 1 := by
      rw [htot_prod, hq_eq_pf, Finset.prod_singleton]
    have hm_eq_q : m = q := by
      have hprod := Nat.prod_primeFactors_of_squarefree hsq
      rw [hq_eq_pf, Finset.prod_singleton] at hprod
      exact hprod.symm
    have hbig : p ^ (a - 1) * (p - 1) < p ^ a + 1 := by
      have hpp : p ^ (a - 1) * p = p ^ a := by
        conv_rhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
      have hltp : p ^ (a - 1) * (p - 1) < p ^ (a - 1) * p :=
        Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      omega
    omega
  have h8_all : ∀ q ∈ m.primeFactors, 8 ∣ q - 1 := by
    intro q hq
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd_m : q ∣ m := Nat.dvd_of_mem_primeFactors hq
    have hq_odd : Odd q := by
      rcases hm_odd with ⟨u, hu⟩
      have hq2 : q ≠ 2 := by
        intro h2
        subst h2
        rcases hq_dvd_m with ⟨v, hv⟩
        omega
      exact hq_pr.odd_of_ne_two hq2
    have hq_pa1 : q ∣ p ^ a + 1 := by
      rw [← h2m]
      exact dvd_mul_of_dvd_right hq_dvd_m 2
    rcases ha4 with ⟨k, hk⟩
    have hq_pow : q ∣ (p ^ k) ^ (2 ^ 2) + 1 := by
      have : (p ^ k) ^ (2 ^ 2) = p ^ a := by
        rw [← pow_mul, hk]; congr 1; ring
      rwa [this]
    have := OMA.P_oeis_a376338_R1_H2_R4_H1_R1_H2_R4_H2_R1_H1.two_pow_dvd_prime_sub_one
      hq_pr hq_odd hq_pow
    simpa using this
  obtain ⟨q1, hq1, q2, hq2, hq12⟩ := Finset.one_lt_card.mp (by omega : 1 < m.primeFactors.card)
  have h128_dvd : 2 ^ 7 ∣ 2 * m.totient := by
    have hprod_dvd : (q1 - 1) * (q2 - 1) ∣ m.totient := by
      rw [htot_prod]
      exact OMA.P_oeis_a376338_R1_H2_R4_H1_R1_H2_R4_H2_R1_H1.dvd_prod_two_distinct hq1 hq2 hq12
    have h64 : 64 ∣ (q1 - 1) * (q2 - 1) := by
      have := mul_dvd_mul (h8_all q1 hq1) (h8_all q2 hq2)
      simpa using this
    have h128 : 2 * 64 ∣ 2 * m.totient := mul_dvd_mul_left 2 (dvd_trans h64 hprod_dvd)
    simpa using h128
  have ht_ge7 : 7 ≤ t := by
    by_contra hlt
    have hle : t + 1 ≤ 7 := by omega
    exact h_ndvd_tot (dvd_trans (Nat.pow_dvd_pow 2 hle) h128_dvd)
  have h128_p1 : 128 ∣ p + 1 := dvd_trans (Nat.pow_dvd_pow 2 ht_ge7) h2t_dvd
  have hp_eq : p = 127 := by
    rcases h128_p1 with ⟨c, hc⟩
    have hc_cases : c = 1 ∨ c = 2 := by omega
    rcases hc_cases with rfl | rfl
    · omega
    · have hp255 : p = 255 := by omega
      subst hp255
      exact absurd hp_pr (by norm_num)
  have ht_eq7 : t = 7 := by
    dsimp only [t]
    rw [hp_eq]
    have h128 : (127 + 1 : ℕ) = 2 ^ 7 := by norm_num
    rw [h128, Nat.Prime.factorization_pow Nat.prime_two]
    simp
  have h256_ndvd : ¬ 256 ∣ 2 * m.totient := by
    rw [ht_eq7] at h_ndvd_tot
    simpa using h_ndvd_tot
  by_cases ha8 : 8 ∣ a
  · have h16_all : ∀ q ∈ m.primeFactors, 16 ∣ q - 1 := by
      intro q hq
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hq_dvd_m : q ∣ m := Nat.dvd_of_mem_primeFactors hq
      have hq_odd : Odd q := by
        rcases hm_odd with ⟨u, hu⟩
        have hq2 : q ≠ 2 := by
          intro h2; subst h2; rcases hq_dvd_m with ⟨v, hv⟩; omega
        exact hq_pr.odd_of_ne_two hq2
      have hq_pa1 : q ∣ p ^ a + 1 := by
        rw [← h2m]; exact dvd_mul_of_dvd_right hq_dvd_m 2
      rcases ha8 with ⟨k, hk⟩
      have hq_pow : q ∣ (p ^ k) ^ (2 ^ 3) + 1 := by
        have : (p ^ k) ^ (2 ^ 3) = p ^ a := by
          rw [← pow_mul, hk]; congr 1; ring
        rwa [this]
      have := OMA.P_oeis_a376338_R1_H2_R4_H1_R1_H2_R4_H2_R1_H1.two_pow_dvd_prime_sub_one
        hq_pr hq_odd hq_pow
      simpa using this
    have hprod_dvd : (q1 - 1) * (q2 - 1) ∣ m.totient := by
      rw [htot_prod]
      exact OMA.P_oeis_a376338_R1_H2_R4_H1_R1_H2_R4_H2_R1_H1.dvd_prod_two_distinct hq1 hq2 hq12
    have h256_tot : 256 ∣ (q1 - 1) * (q2 - 1) := by
      have := mul_dvd_mul (h16_all q1 hq1) (h16_all q2 hq2)
      simpa using this
    exact h256_ndvd (dvd_mul_of_dvd_right (dvd_trans h256_tot hprod_dvd) 2)
  · rcases ha4 with ⟨e, rfl⟩
    have he_odd : Odd e := by
      rw [Nat.odd_iff]
      by_contra hne
      have h2e : 2 ∣ e := by omega
      rcases h2e with ⟨k, rfl⟩
      exact ha8 ⟨k, by ring⟩
    have h17_dvd_pa1 : 17 ∣ p ^ (4 * e) + 1 := by
      rw [hp_eq, pow_mul]
      have h17_base : 17 ∣ 127 ^ 4 + 1 := by norm_num
      exact dvd_trans h17_base
        (OMA.P_oeis_a376338_R1_H2_R4_H1_R1_H2_R4_H2_R1_H1.odd_pow_add_one_dvd he_odd)
    have h17_dvd_m : 17 ∣ m := by
      rw [← h2m] at h17_dvd_pa1
      exact (show Nat.Coprime 17 2 by norm_num).dvd_of_dvd_mul_left h17_dvd_pa1
    have h17_mem : 17 ∈ m.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by norm_num, h17_dvd_m, by omega⟩
    have hex_other : ∃ r ∈ m.primeFactors, r ≠ 17 := by
      by_cases h1 : q1 ≠ 17
      · exact ⟨q1, hq1, h1⟩
      · exact ⟨q2, hq2, by omega⟩
    rcases hex_other with ⟨r, hr, hr17⟩
    have hprod_dvd : (17 - 1) * (r - 1) ∣ m.totient := by
      rw [htot_prod]
      exact OMA.P_oeis_a376338_R1_H2_R4_H1_R1_H2_R4_H2_R1_H1.dvd_prod_two_distinct
        h17_mem hr hr17.symm
    have h128_mul : 128 ∣ (17 - 1) * (r - 1) := by
      have h1 := mul_dvd_mul (dvd_refl 16) (h8_all r hr)
      simpa using h1
    have h256_mul : 256 ∣ 2 * m.totient := by
      have h1 := mul_dvd_mul_left 2 (dvd_trans h128_mul hprod_dvd)
      simpa using h1
    exact h256_ndvd h256_mul
