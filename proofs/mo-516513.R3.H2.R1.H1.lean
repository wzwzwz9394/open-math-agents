import OMAReductions.R_mo_516513_R3_H2_R1
import Mathlib

namespace OddAbundantLe300

open Finset Nat ArithmeticFunction

private lemma geom_sum_mul (p e : ℕ) (hp : 1 ≤ p) :
    (p - 1) * (∑ i ∈ range (e + 1), p ^ i) + 1 = p ^ (e + 1) := by
  induction e with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, pow_zero, mul_one, pow_one]
    omega
  | succ e ih =>
    rw [sum_range_succ, mul_add, add_right_comm, ih]
    have h1 : p - 1 + 1 = p := by omega
    calc
      p ^ (e + 1) + (p - 1) * p ^ (e + 1) = (p - 1 + 1) * p ^ (e + 1) := by ring
      _ = p * p ^ (e + 1) := by rw [h1]
      _ = p ^ (e + 2) := by ring

private lemma sigma_prime_pow_bound (q : ℕ) {p e : ℕ} (hp : p.Prime) (hq : 2 ≤ q) (hqp : q ≤ p) :
    (q - 1) * sigma 1 (p ^ e) ≤ q * p ^ e := by
  rw [sigma_one_apply_prime_pow hp]
  have hgeom := geom_sum_mul p e hp.one_le
  rw [pow_succ'] at hgeom
  have h1 : (p - 1) * ∑ i ∈ range (e + 1), p ^ i ≤ p * p ^ e := by omega
  have hqp' : (q - 1) * p ≤ q * (p - 1) := by
    have hp1 : p = (p - 1) + 1 := by omega
    have hq1 : q = (q - 1) + 1 := by omega
    nlinarith
  have hmul : (p - 1) * ((q - 1) * ∑ i ∈ range (e + 1), p ^ i) ≤ (p - 1) * (q * p ^ e) := by
    calc
      (p - 1) * ((q - 1) * ∑ i ∈ range (e + 1), p ^ i)
          = (q - 1) * ((p - 1) * ∑ i ∈ range (e + 1), p ^ i) := by ring
      _ ≤ (q - 1) * (p * p ^ e) := Nat.mul_le_mul_left _ h1
      _ = ((q - 1) * p) * p ^ e := by ring
      _ ≤ (q * (p - 1)) * p ^ e := Nat.mul_le_mul_right _ hqp'
      _ = (p - 1) * (q * p ^ e) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by have := hp.two_le; omega)

private lemma peel_prime {n p : ℕ} (hn : 0 < n) (hp : p.Prime) :
    let e := n.factorization p
    let m := n / p ^ e
    p ^ e * m = n ∧ 0 < m ∧ ¬ p ∣ m ∧
      sigma 1 n = sigma 1 (p ^ e) * sigma 1 m := by
  dsimp only
  set e := n.factorization p
  set m := n / p ^ e
  have hdvd : p ^ e ∣ n := Nat.ordProj_dvd n p
  have hmul : p ^ e * m = n := Nat.mul_div_cancel' hdvd
  have hm : 0 < m :=
    Nat.pos_of_ne_zero fun hm0 => by rw [hm0, mul_zero] at hmul; omega
  have hndvd : ¬ p ∣ m := by
    intro hpm
    have hsucc : p ^ (e + 1) ∣ n := by
      rcases hpm with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      calc
        n = p ^ e * m := hmul.symm
        _ = p ^ e * (p * k) := by rw [hk]
        _ = p ^ (e + 1) * k := by rw [pow_succ, mul_assoc]
    exact Nat.pow_succ_factorization_not_dvd hn.ne' hp hsucc
  have hcop : (p ^ e).Coprime m := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left e
  have hsig : sigma 1 n = sigma 1 (p ^ e) * sigma 1 m := by
    conv_lhs => rw [← hmul]
    exact isMultiplicative_sigma.map_mul_of_coprime hcop
  exact ⟨hmul, hm, hndvd, hsig⟩

private lemma odd_of_dvd {a b : ℕ} (hb : Odd b) (h : a ∣ b) : Odd a := by
  rcases h with ⟨k, rfl⟩
  exact Odd.of_mul_left hb

private lemma bound_ge_11 {n : ℕ} (hn : 0 < n) (hle : n ≤ 100) (hodd : Odd n)
    (hfac : ∀ r, r.Prime → r ∣ n → 11 ≤ r) :
    10 * sigma 1 n ≤ 11 * n := by
  by_cases h1 : n = 1
  · subst h1
    simp [isMultiplicative_sigma.map_one]
  · set p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpn : p ∣ n := Nat.minFac_dvd n
    have hp11 : 11 ≤ p := hfac p hp hpn
    obtain ⟨hmul, hm, hndvd, _⟩ := peel_prime hn hp
    set e := n.factorization p
    set m := n / p ^ e
    have he : 1 ≤ e := (hp.dvd_iff_one_le_factorization hn.ne').mp hpn
    have hpe : p ≤ p ^ e := le_self_pow₀ hp.one_le (by omega)
    have hm1 : m = 1 := by
      by_contra hne
      set r := m.minFac
      have hr : r.Prime := Nat.minFac_prime (by omega)
      have hrm : r ∣ m := Nat.minFac_dvd m
      have hrn : r ∣ n := hrm.trans ⟨p ^ e, by rw [mul_comm, hmul]⟩
      have hpr : p ≤ r := Nat.minFac_le_of_dvd hr.two_le hrn
      have hrne : r ≠ p := fun heq => hndvd (heq ▸ hrm)
      have hrodd : Odd r := odd_of_dvd hodd hrn
      have hr13 : 13 ≤ r := by
        rcases hrodd with ⟨k, hk⟩
        omega
      have hmr : r ≤ m := Nat.le_of_dvd hm hrm
      have : 11 * 13 ≤ p ^ e * m := Nat.mul_le_mul (by omega) (by omega)
      omega
    rw [hm1, mul_one] at hmul
    rw [← hmul]
    exact sigma_prime_pow_bound 11 hp (by omega) hp11

private lemma bound_ge_7 {n : ℕ} (hn : 0 < n) (hle : n ≤ 100) (hodd : Odd n)
    (hfac : ∀ r, r.Prime → r ∣ n → 7 ≤ r) :
    60 * sigma 1 n ≤ 77 * n := by
  by_cases h1 : n = 1
  · subst h1
    simp [isMultiplicative_sigma.map_one]
  · set p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpn : p ∣ n := Nat.minFac_dvd n
    have hp7 : 7 ≤ p := hfac p hp hpn
    obtain ⟨hmul, hm, hndvd, hsig⟩ := peel_prime hn hp
    set e := n.factorization p
    set m := n / p ^ e
    have hmdvd : m ∣ n := ⟨p ^ e, by rw [mul_comm, hmul]⟩
    have hmle : m ≤ 100 := (Nat.le_of_dvd hn hmdvd).trans hle
    have hmodd : Odd m := odd_of_dvd hodd hmdvd
    have hmfac : ∀ r, r.Prime → r ∣ m → 11 ≤ r := by
      intro r hr hrm
      have hrn : r ∣ n := hrm.trans hmdvd
      have hpr : p ≤ r := Nat.minFac_le_of_dvd hr.two_le hrn
      have hrne : r ≠ p := fun heq => hndvd (heq ▸ hrm)
      by_contra hlt
      have : r = 8 ∨ r = 9 ∨ r = 10 := by omega
      rcases this with rfl | rfl | rfl <;> norm_num at hr
    have hb1 : 6 * sigma 1 (p ^ e) ≤ 7 * p ^ e :=
      sigma_prime_pow_bound 7 hp (by omega) hp7
    have hb2 : 10 * sigma 1 m ≤ 11 * m :=
      bound_ge_11 hm hmle hmodd hmfac
    have hprod := Nat.mul_le_mul hb1 hb2
    rw [hsig, ← hmul]
    linarith

private lemma sigma_prime_val {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  have h := sigma_one_apply_prime_pow (i := 1) hp
  simp only [pow_one, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero] at h
  omega

private lemma sigma_le_two_mul {n : ℕ} (hn : 0 < n) (hle : n ≤ 300) (hodd : Odd n) :
    sigma 1 n ≤ 2 * n := by
  by_cases h3 : 3 ∣ n
  · by_cases h5 : 5 ∣ n
    · have hp3 : Nat.Prime 3 := by decide
      have hp5 : Nat.Prime 5 := by decide
      obtain ⟨hmul1, hn1, hndvd3, hsig1⟩ := peel_prime hn hp3
      set a := n.factorization 3
      set n1 := n / 3 ^ a
      have ha : 1 ≤ a := (hp3.dvd_iff_one_le_factorization hn.ne').mp h3
      have h3a : 3 ≤ 3 ^ a := le_self_pow₀ (by omega) (by omega)
      have hn1dvd : n1 ∣ n := ⟨3 ^ a, by rw [mul_comm, hmul1]⟩
      have hn1odd : Odd n1 := odd_of_dvd hodd hn1dvd
      have h5n1 : 5 ∣ n1 := by
        have hcop : Nat.Coprime 5 (3 ^ a) := (by decide : Nat.Coprime 5 3).pow_right a
        exact hcop.dvd_of_dvd_mul_left (hmul1.symm ▸ h5)
      obtain ⟨hmul2, hm, hndvd5, hsig2⟩ := peel_prime hn1 hp5
      set b := n1.factorization 5
      set m := n1 / 5 ^ b
      have hb : 1 ≤ b := (hp5.dvd_iff_one_le_factorization hn1.ne').mp h5n1
      have h5b : 5 ≤ 5 ^ b := le_self_pow₀ (by omega) (by omega)
      have hmdvd1 : m ∣ n1 := ⟨5 ^ b, by rw [mul_comm, hmul2]⟩
      have hmodd : Odd m := odd_of_dvd hn1odd hmdvd1
      have hndvd3m : ¬ 3 ∣ m := fun h => hndvd3 (h.trans hmdvd1)
      have hmul : 3 ^ a * (5 ^ b * m) = n := by rw [hmul2, hmul1]
      have hsig : sigma 1 n = sigma 1 (3 ^ a) * (sigma 1 (5 ^ b) * sigma 1 m) := by
        rw [hsig1, hsig2]
      have h15m : 15 * m ≤ n := by
        calc
          15 * m = 3 * (5 * m) := by ring
          _ ≤ 3 ^ a * (5 ^ b * m) :=
            Nat.mul_le_mul h3a (Nat.mul_le_mul_right m h5b)
          _ = n := hmul
      have hm2 : m % 2 = 1 := Nat.odd_iff.mp hmodd
      have hm3 : m % 3 ≠ 0 := fun h => hndvd3m (Nat.dvd_of_mod_eq_zero h)
      have hm5 : m % 5 ≠ 0 := fun h => hndvd5 (Nat.dvd_of_mod_eq_zero h)
      have hm_le : m ≤ 20 := by omega
      have hm_split : (m = 1 ∨ m = 17 ∨ m = 19) ∨ (m = 7 ∨ m = 11 ∨ m = 13) := by
        have haux : ∀ x : ℕ, x ≤ 20 → x % 2 = 1 → x % 3 ≠ 0 → x % 5 ≠ 0 →
            (x = 1 ∨ x = 17 ∨ x = 19) ∨ (x = 7 ∨ x = 11 ∨ x = 13) := by
          intro x hx h2 h3 h5
          interval_cases x <;> omega
        exact haux m hm_le hm2 hm3 hm5
      rcases hm_split with hsmall | hmid
      · have hbm : 16 * sigma 1 m ≤ 17 * m := by
          rcases hsmall with hm_eq | hm_eq | hm_eq
          · rw [hm_eq, isMultiplicative_sigma.map_one]
            omega
          · rw [hm_eq, sigma_prime_val (by decide : Nat.Prime 17)]
            omega
          · rw [hm_eq, sigma_prime_val (by decide : Nat.Prime 19)]
            omega
        have hba : 2 * sigma 1 (3 ^ a) ≤ 3 * 3 ^ a :=
          sigma_prime_pow_bound 3 hp3 (by omega) (by omega)
        have hbb : 4 * sigma 1 (5 ^ b) ≤ 5 * 5 ^ b :=
          sigma_prime_pow_bound 5 hp5 (by omega) (by omega)
        have hprod := Nat.mul_le_mul hba (Nat.mul_le_mul hbb hbm)
        rw [hsig, ← hmul]
        linarith
      · have hmp : m.Prime ∧ 7 ≤ m := by
          rcases hmid with hm_eq | hm_eq | hm_eq <;> rw [hm_eq] <;>
            exact ⟨by decide, by omega⟩
        have ha1 : a = 1 := by
          by_contra hne
          have h3a9 : 9 ≤ 3 ^ a := calc
            9 = 3 ^ 2 := by norm_num
            _ ≤ 3 ^ a := Nat.pow_le_pow_right (by omega) (by omega)
          have : 9 * (5 * 7) ≤ 3 ^ a * (5 ^ b * m) :=
            Nat.mul_le_mul h3a9 (Nat.mul_le_mul h5b hmp.2)
          omega
        have hb1 : b = 1 := by
          by_contra hne
          have h5b25 : 25 ≤ 5 ^ b := calc
            25 = 5 ^ 2 := by norm_num
            _ ≤ 5 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
          have : 3 * (25 * 7) ≤ 3 ^ a * (5 ^ b * m) :=
            Nat.mul_le_mul h3a (Nat.mul_le_mul h5b25 hmp.2)
          omega
        rw [ha1, hb1, pow_one, pow_one] at hmul hsig
        rw [hsig, sigma_prime_val hp3, sigma_prime_val hp5, sigma_prime_val hmp.1]
        omega
    · have hp3 : Nat.Prime 3 := by decide
      obtain ⟨hmul, hm, hndvd3, hsig⟩ := peel_prime hn hp3
      set e := n.factorization 3
      set m := n / 3 ^ e
      have he : 1 ≤ e := (hp3.dvd_iff_one_le_factorization hn.ne').mp h3
      have h3e : 3 ≤ 3 ^ e := le_self_pow₀ (by omega) (by omega)
      have hmle : m ≤ 100 := by
        have : 3 * m ≤ 3 ^ e * m := Nat.mul_le_mul_right m h3e
        omega
      have hmdvd : m ∣ n := ⟨3 ^ e, by rw [mul_comm, hmul]⟩
      have hmodd : Odd m := odd_of_dvd hodd hmdvd
      have hmfac : ∀ r, r.Prime → r ∣ m → 7 ≤ r := by
        intro r hr hrm
        have hrn : r ∣ n := hrm.trans hmdvd
        have hrodd : Odd r := odd_of_dvd hodd hrn
        have hr3 : r ≠ 3 := fun heq => hndvd3 (heq ▸ hrm)
        have hr5 : r ≠ 5 := fun heq => h5 (heq ▸ hrn)
        have hr2 : 2 ≤ r := hr.two_le
        rcases hrodd with ⟨k, hk⟩
        omega
      have hb1 : 2 * sigma 1 (3 ^ e) ≤ 3 * 3 ^ e :=
        sigma_prime_pow_bound 3 hp3 (by omega) (by omega)
      have hb2 : 60 * sigma 1 m ≤ 77 * m :=
        bound_ge_7 hm hmle hmodd hmfac
      have hprod := Nat.mul_le_mul hb1 hb2
      rw [hsig, ← hmul]
      linarith
  · by_cases h1 : n = 1
    · subst h1
      simp [isMultiplicative_sigma.map_one]
    · set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpn : p ∣ n := Nat.minFac_dvd n
      have hp5 : 5 ≤ p := by
        have hpodd : Odd p := odd_of_dvd hodd hpn
        have hp3 : p ≠ 3 := fun heq => h3 (heq ▸ hpn)
        have hp2 : 2 ≤ p := hp.two_le
        rcases hpodd with ⟨k, hk⟩
        omega
      obtain ⟨hmul, hm, hndvd, hsig⟩ := peel_prime hn hp
      set e := n.factorization p
      set m := n / p ^ e
      have he : 1 ≤ e := (hp.dvd_iff_one_le_factorization hn.ne').mp hpn
      have hpe : 5 ≤ p ^ e := hp5.trans (le_self_pow₀ hp.one_le (by omega))
      have hmle : m ≤ 100 := by
        have : 5 * m ≤ p ^ e * m := Nat.mul_le_mul_right m hpe
        omega
      have hmdvd : m ∣ n := ⟨p ^ e, by rw [mul_comm, hmul]⟩
      have hmodd : Odd m := odd_of_dvd hodd hmdvd
      have hmfac : ∀ r, r.Prime → r ∣ m → 7 ≤ r := by
        intro r hr hrm
        have hrn : r ∣ n := hrm.trans hmdvd
        have hpr : p ≤ r := Nat.minFac_le_of_dvd hr.two_le hrn
        have hrne : r ≠ p := fun heq => hndvd (heq ▸ hrm)
        have hrodd : Odd r := odd_of_dvd hodd hrn
        rcases hrodd with ⟨k, hk⟩
        omega
      have hb1 : 4 * sigma 1 (p ^ e) ≤ 5 * p ^ e :=
        sigma_prime_pow_bound 5 hp (by omega) hp5
      have hb2 : 60 * sigma 1 m ≤ 77 * m :=
        bound_ge_7 hm hmle hmodd hmfac
      have hprod := Nat.mul_le_mul hb1 hb2
      rw [hsig, ← hmul]
      linarith

end OddAbundantLe300

theorem OMA.solution : OMA.R_mo_516513_R3_H2_R1.H1 := by
  intro n hle hodd hab _ _ _
  have hn : 0 < n := by
    rcases hodd with ⟨k, hk⟩
    omega
  have hsig : ArithmeticFunction.sigma 1 n ≤ 2 * n :=
    OddAbundantLe300.sigma_le_two_mul hn hle hodd
  unfold OMA.S_mo_516513.IsAbundant at hab
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsig
  omega
