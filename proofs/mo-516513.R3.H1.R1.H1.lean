import OMAReductions.R_mo_516513_R3_H1_R1
import Mathlib

private lemma geom_mul_add_one {p : ℕ} (hp : 0 < p) (e : ℕ) :
    (p - 1) * (∑ i ∈ Finset.range (e + 1), p ^ i) + 1 = p ^ (e + 1) := by
  have hs : p - 1 + 1 = p := by omega
  induction e with
  | zero => simpa using hs
  | succ e ih =>
    rw [Finset.sum_range_succ, mul_add]
    calc
      (p - 1) * (∑ i ∈ Finset.range (e + 1), p ^ i) + (p - 1) * p ^ (e + 1) + 1
          = ((p - 1) * (∑ i ∈ Finset.range (e + 1), p ^ i) + 1) + (p - 1) * p ^ (e + 1) := by ring
      _ = p ^ (e + 1) + (p - 1) * p ^ (e + 1) := by rw [ih]
      _ = (p - 1 + 1) * p ^ (e + 1) := by ring
      _ = p ^ (e + 1 + 1) := by rw [hs, pow_succ']; ring

private lemma mul_sigma_prime_pow_lt {p e a : ℕ} (hp : p.Prime) (ha0 : 0 < a) (hap : a + 1 ≤ p) :
    a * ArithmeticFunction.sigma 1 (p ^ e) < (a + 1) * p ^ e := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  have hg := geom_mul_add_one hp.pos e
  have hlt : (p - 1) * (∑ i ∈ Finset.range (e + 1), p ^ i) < p * p ^ e := by
    rw [← pow_succ']
    omega
  have h1 : (p - 1) * (a * ∑ i ∈ Finset.range (e + 1), p ^ i) < a * (p * p ^ e) := by
    have := Nat.mul_lt_mul_of_pos_left hlt ha0
    linarith
  have h2 : a * p ≤ (a + 1) * (p - 1) := by
    have : p = (p - 1) + 1 := by omega
    nlinarith
  have h3 : a * (p * p ^ e) ≤ (p - 1) * ((a + 1) * p ^ e) := by
    calc
      a * (p * p ^ e) = (a * p) * p ^ e := by ring
      _ ≤ ((a + 1) * (p - 1)) * p ^ e := Nat.mul_le_mul_right _ h2
      _ = (p - 1) * ((a + 1) * p ^ e) := by ring
  exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 h3)

private lemma odd_of_dvd_odd {a b : ℕ} (hb : Odd b) (h : a ∣ b) : Odd a := by
  obtain ⟨k, rfl⟩ := h
  exact (Nat.odd_mul.mp hb).1

private lemma sigma_one_lt_two_mul_of_odd_lt_105 {d : ℕ} (hd0 : 0 < d) (hodd : Odd d)
    (hlt : d < 105) : ArithmeticFunction.sigma 1 d < 2 * d := by
  by_cases hd1 : d = 1
  · subst hd1
    norm_num
  set p := d.minFac
  have hp : p.Prime := Nat.minFac_prime hd1
  have hp_dvd : p ∣ d := Nat.minFac_dvd d
  have hp_odd : Odd p := odd_of_dvd_odd hodd hp_dvd
  have hp3 : 3 ≤ p := by
    have hp2 : 2 ≤ p := hp.two_le
    obtain ⟨k, hk⟩ := hp_odd
    omega
  set e := d.factorization p
  have he : 1 ≤ e := (hp.dvd_iff_one_le_factorization (Nat.ne_of_gt hd0)).mp hp_dvd
  have hpe_dvd : p ^ e ∣ d := Nat.ordProj_dvd d p
  set m := d / p ^ e
  have hd_eq : d = p ^ e * m := (Nat.mul_div_cancel' hpe_dvd).symm
  have hm0 : 0 < m := Nat.pos_of_mul_pos_left (hd_eq ▸ hd0)
  have hp_ndvd_m : ¬ p ∣ m := Nat.not_dvd_ordCompl hp (Nat.ne_of_gt hd0)
  have hm_odd : Odd m := odd_of_dvd_odd hodd ⟨p ^ e, by linarith⟩
  have hcop : Nat.Coprime (p ^ e) m := (hp.coprime_iff_not_dvd.mpr hp_ndvd_m).pow_left e
  by_cases hm1 : m = 1
  · have hdpe : d = p ^ e := by simpa [hm1] using hd_eq
    rw [hdpe]
    have h := mul_sigma_prime_pow_lt (e := e) (a := 2) hp (by omega) hp3
    omega
  set q := m.minFac
  have hq : q.Prime := Nat.minFac_prime hm1
  have hq_dvd_m : q ∣ m := Nat.minFac_dvd m
  have hq_dvd_d : q ∣ d := hq_dvd_m.trans ⟨p ^ e, by linarith⟩
  have hq_odd : Odd q := odd_of_dvd_odd hm_odd hq_dvd_m
  have hp_le_q : p ≤ q := Nat.minFac_le_of_dvd hq.two_le hq_dvd_d
  have hp_ne_q : p ≠ q := fun h => hp_ndvd_m (h ▸ hq_dvd_m)
  have hq5 : 5 ≤ q := by
    obtain ⟨k, hk⟩ := hq_odd
    omega
  set f := m.factorization q
  have hf : 1 ≤ f := (hq.dvd_iff_one_le_factorization (Nat.ne_of_gt hm0)).mp hq_dvd_m
  have hqf_dvd : q ^ f ∣ m := Nat.ordProj_dvd m q
  set r := m / q ^ f
  have hm_eq : m = q ^ f * r := (Nat.mul_div_cancel' hqf_dvd).symm
  have hr0 : 0 < r := Nat.pos_of_mul_pos_left (hm_eq ▸ hm0)
  have hq_ndvd_r : ¬ q ∣ r := Nat.not_dvd_ordCompl hq (Nat.ne_of_gt hm0)
  have hr_odd : Odd r := odd_of_dvd_odd hm_odd ⟨q ^ f, by linarith⟩
  have hr1 : r = 1 := by
    by_contra hr1
    set s := r.minFac
    have hs : s.Prime := Nat.minFac_prime hr1
    have hs_dvd_r : s ∣ r := Nat.minFac_dvd r
    have hs_dvd_m : s ∣ m := hs_dvd_r.trans ⟨q ^ f, by linarith⟩
    have hs_odd : Odd s := odd_of_dvd_odd hr_odd hs_dvd_r
    have hq_le_s : q ≤ s := Nat.minFac_le_of_dvd hs.two_le hs_dvd_m
    have hq_ne_s : q ≠ s := fun h => hq_ndvd_r (h ▸ hs_dvd_r)
    have hs7 : 7 ≤ s := by
      obtain ⟨k, hk⟩ := hs_odd
      omega
    have hpe_ge : 3 ≤ p ^ e := le_trans hp3 (Nat.le_self_pow (by omega) p)
    have hqf_ge : 5 ≤ q ^ f := le_trans hq5 (Nat.le_self_pow (by omega) q)
    have hr_ge : 7 ≤ r := le_trans hs7 (Nat.le_of_dvd hr0 hs_dvd_r)
    have hmul : 105 ≤ d := by
      rw [hd_eq, hm_eq]
      nlinarith
    omega
  have hmqf : m = q ^ f := by simpa [hr1] using hm_eq
  rw [hmqf] at hcop
  rw [hd_eq, hmqf, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop]
  have hp_bd := mul_sigma_prime_pow_lt (e := e) (a := 2) hp (by omega) hp3
  have hq_bd := mul_sigma_prime_pow_lt (e := f) (a := 4) hq (by omega) hq5
  have h8 : 8 * (ArithmeticFunction.sigma 1 (p ^ e) * ArithmeticFunction.sigma 1 (q ^ f)) <
      15 * (p ^ e * q ^ f) := by
    calc
      8 * (ArithmeticFunction.sigma 1 (p ^ e) * ArithmeticFunction.sigma 1 (q ^ f))
          = (2 * ArithmeticFunction.sigma 1 (p ^ e)) * (4 * ArithmeticFunction.sigma 1 (q ^ f)) := by ring
      _ < (3 * p ^ e) * (5 * q ^ f) := Nat.mul_lt_mul_of_lt_of_lt hp_bd hq_bd
      _ = 15 * (p ^ e * q ^ f) := by ring
  omega

theorem OMA.solution : OMA.R_mo_516513_R3_H1_R1.H1 := by
  intro n hn hodd _ _ hperf
  obtain ⟨d, hd, hsig⟩ := hperf
  obtain ⟨hdvd, hdlt⟩ := Nat.mem_properDivisors.mp hd
  have hd0 : 0 < d := by
    by_contra h
    have hd_zero : d = 0 := by omega
    rw [hd_zero, zero_dvd_iff] at hdvd
    obtain ⟨k, hk⟩ := hodd
    omega
  have hd_odd : Odd d := odd_of_dvd_odd hodd hdvd
  have hd_lt : d < 105 := by
    obtain ⟨k, hk⟩ := hdvd
    have hk_ge : 3 ≤ k := by
      rcases k with _ | _ | _ | k
      · obtain ⟨j, hj⟩ := hodd
        omega
      · omega
      · obtain ⟨j, hj⟩ := hodd
        omega
      · omega
    nlinarith
  have hlt := sigma_one_lt_two_mul_of_odd_lt_105 hd0 hd_odd hd_lt
  omega
