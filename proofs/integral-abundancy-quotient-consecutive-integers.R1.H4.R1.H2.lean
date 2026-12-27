import OMAReductions.R_integral_abundancy_quotient_consecutive_integers_R1_H4_R1
import Mathlib

namespace OMA_IntAbund_H4R1H2

open ArithmeticFunction Finset
open scoped sigma

private abbrev B : ℕ := 318478853712049995294903882476492708253856206070307751809528680

/-! ### Part 1: Fast modular exponentiation and Pocklington primality test -/

private def powModF : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | k + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let h := powModF k (a * a % m) (e / 2) m
      if e % 2 = 0 then h else a * h % m

private lemma powModF_eq : ∀ (k a e m : ℕ), e < 2 ^ k → powModF k a e m = a ^ e % m
  | 0, a, e, m, h => by
    simp only [pow_zero] at h
    have : e = 0 := by omega
    subst this
    simp [powModF]
  | k + 1, a, e, m, h => by
    unfold powModF
    split_ifs with he0 hmod
    · subst he0; simp
    · have he_lt : e / 2 < 2 ^ k := by
        rw [pow_succ] at h; omega
      rw [powModF_eq k (a * a % m) (e / 2) m he_lt]
      have he_eq : e = 2 * (e / 2) := by omega
      conv_rhs => rw [he_eq, pow_mul, pow_two]
      rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]
    · have he_lt : e / 2 < 2 ^ k := by
        rw [pow_succ] at h; omega
      rw [powModF_eq k (a * a % m) (e / 2) m he_lt]
      have he_eq : e = 2 * (e / 2) + 1 := by omega
      conv_rhs => rw [he_eq, pow_succ', pow_mul, pow_two]
      dsimp only
      rw [Nat.mul_mod a ((a * a) ^ (e / 2)) m, Nat.pow_mod (a * a) (e / 2) m,
        Nat.mul_mod a ((a * a % m) ^ (e / 2) % m) m, Nat.mod_mod]

private lemma pocklington_prime {p a F fuel : ℕ} (hp : 2 ≤ p) (_hF : 1 ≤ F)
    (hFd : F ∣ p - 1) (hF2 : p < F * F) (hfuel : p < 2 ^ fuel)
    (hfermatF : powModF fuel a (p - 1) p = 1)
    (qs : List ℕ) (_hqs_prime : ∀ q ∈ qs, q.Prime)
    (hqs_dvd : ∀ q, q.Prime → q ∣ F → q ∈ qs)
    (hqs_gcdF : ∀ q ∈ qs, Nat.gcd (powModF fuel a ((p - 1) / q) p - 1) p = 1) :
    p.Prime := by
  have hfermat : a ^ (p - 1) % p = 1 := by
    rw [← powModF_eq fuel a (p - 1) p (by omega)]; exact hfermatF
  have hqs_gcd : ∀ q ∈ qs, Nat.gcd (a ^ ((p - 1) / q) % p - 1) p = 1 := by
    intro q hq
    have hlt : (p - 1) / q < 2 ^ fuel := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    rw [← powModF_eq fuel a ((p - 1) / q) p hlt]; exact hqs_gcdF q hq
  by_contra hnp
  have hrp : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hr_dvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hr_sq : p.minFac * p.minFac ≤ p := by
    simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hnp
  set r := p.minFac
  have : Fact r.Prime := ⟨hrp⟩
  have ha_pow_pos : 1 ≤ a ^ (p - 1) := by
    by_contra h
    have : a ^ (p - 1) = 0 := by omega
    rw [this, Nat.zero_mod] at hfermat
    omega
  have ha_modeq : a ^ (p - 1) ≡ 1 [MOD r] := by
    have h1 : p ∣ a ^ (p - 1) - 1 := by
      have := Nat.mod_add_div (a ^ (p - 1)) p
      rw [hfermat] at this
      exact ⟨a ^ (p - 1) / p, by omega⟩
    have h2 : r ∣ a ^ (p - 1) - 1 := dvd_trans hr_dvd h1
    exact ((Nat.modEq_iff_dvd' ha_pow_pos).mpr h2).symm
  have ha_zmod : (a : ZMod r) ^ (p - 1) = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ r).mpr ha_modeq
    simpa [Nat.cast_pow] using h
  have ha_ne0 : (a : ZMod r) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : p - 1 ≠ 0)] at ha_zmod
    exact zero_ne_one ha_zmod
  set o := orderOf (a : ZMod r)
  have ho_dvd_pm1 : o ∣ p - 1 := orderOf_dvd_of_pow_eq_one ha_zmod
  have ho_dvd_rm1 : o ∣ r - 1 := by
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha_ne0)
  have ho_pos : 0 < o := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨p - 1, by omega, ha_zmod⟩)
  have hF_cop : F.Coprime ((p - 1) / o) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    have hq_ex : ∃ q, q.Prime ∧ q ∣ Nat.gcd F ((p - 1) / o) :=
      ⟨(Nat.gcd F ((p - 1) / o)).minFac, Nat.minFac_prime hne, Nat.minFac_dvd _⟩
    obtain ⟨q, hqp, hqd⟩ := hq_ex
    have hqF : q ∣ F := dvd_trans hqd (Nat.gcd_dvd_left _ _)
    have hq_div : q ∣ (p - 1) / o := dvd_trans hqd (Nat.gcd_dvd_right _ _)
    have hq_mem : q ∈ qs := hqs_dvd q hqp hqF
    have hgcd1 : Nat.gcd (a ^ ((p - 1) / q) % p - 1) p = 1 := hqs_gcd q hq_mem
    have ho_dvd_quot : o ∣ (p - 1) / q := by
      obtain ⟨c, hc⟩ := hq_div
      have hpm1 : p - 1 = o * (q * c) := by
        rw [← hc, Nat.mul_div_cancel' ho_dvd_pm1]
      refine ⟨c, ?_⟩
      exact Nat.eq_of_mul_eq_mul_left hqp.pos (by rw [Nat.mul_div_cancel' (dvd_trans hqF hFd)]; linarith)
    have ha_q_zmod : (a : ZMod r) ^ ((p - 1) / q) = 1 := by
      obtain ⟨c, hc⟩ := ho_dvd_quot
      rw [hc, pow_mul, pow_orderOf_eq_one, one_pow]
    have ha_q_pos : 1 ≤ a ^ ((p - 1) / q) := by
      by_contra h
      have : a ^ ((p - 1) / q) = 0 := by omega
      have h0 : (a : ZMod r) ^ ((p - 1) / q) = 0 := by rw [← Nat.cast_pow, this, Nat.cast_zero]
      rw [h0] at ha_q_zmod
      exact zero_ne_one ha_q_zmod
    have hr_dvd_sub : r ∣ a ^ ((p - 1) / q) - 1 := by
      have hm : (a ^ ((p - 1) / q) : ℕ) ≡ 1 [MOD r] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        simpa [Nat.cast_pow] using ha_q_zmod
      exact (Nat.modEq_iff_dvd' ha_q_pos).mp hm.symm
    have hmod_pos : 1 ≤ a ^ ((p - 1) / q) % p := by
      by_contra h
      have h0 : a ^ ((p - 1) / q) % p = 0 := by omega
      have hp_dvd : p ∣ a ^ ((p - 1) / q) := Nat.dvd_of_mod_eq_zero h0
      have hr_dvd_pow : r ∣ a ^ ((p - 1) / q) := dvd_trans hr_dvd hp_dvd
      exact hrp.not_dvd_one ((Nat.dvd_add_left (by omega : r ∣ a ^ ((p - 1) / q) - 1)).mp (by
        rw [show 1 + (a ^ ((p - 1) / q) - 1) = a ^ ((p - 1) / q) by omega]
        exact hr_dvd_pow))
    have hr_dvd_mod_sub : r ∣ a ^ ((p - 1) / q) % p - 1 := by
      have heq : a ^ ((p - 1) / q) - 1 = a ^ ((p - 1) / q) % p - 1 + p * (a ^ ((p - 1) / q) / p) := by
        have := Nat.mod_add_div (a ^ ((p - 1) / q)) p
        omega
      rw [heq] at hr_dvd_sub
      exact (Nat.dvd_add_left (dvd_trans hr_dvd (dvd_mul_right p _))).mp hr_dvd_sub
    have hr_dvd_gcd : r ∣ Nat.gcd (a ^ ((p - 1) / q) % p - 1) p :=
      Nat.dvd_gcd hr_dvd_mod_sub hr_dvd
    rw [hgcd1] at hr_dvd_gcd
    exact hrp.not_dvd_one hr_dvd_gcd
  have hF_dvd_o : F ∣ o :=
    hF_cop.dvd_of_dvd_mul_right (by rwa [Nat.mul_div_cancel' ho_dvd_pm1])
  have hF_le_rm1 : F ≤ r - 1 := Nat.le_of_dvd (by have := hrp.two_le; omega) (dvd_trans hF_dvd_o ho_dvd_rm1)
  have hF_lt_r : F < r := by have := hrp.two_le; omega
  have : F * F < r * r := Nat.mul_lt_mul_of_lt_of_lt hF_lt_r hF_lt_r
  omega

/-! ### Part 2: Core `σ 1` and forced-divisor lemmas -/

private lemma sigma_pp_eq {q e : ℕ} (hq : q.Prime) :
    σ 1 (q ^ e) = ∑ i ∈ range (e + 1), q ^ i := by
  rw [ArithmeticFunction.sigma_apply, Nat.divisors_prime_pow hq, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, pow_one]

private lemma sigma_pp_eq_div {q e : ℕ} (hq : q.Prime) :
    (q - 1) * σ 1 (q ^ e) = q ^ (e + 1) - 1 := by
  rw [sigma_pp_eq hq]
  induction e with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    have hq2 := hq.two_le
    have h1 : 1 ≤ q ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
    have h2 : q ^ (k + 1) ≤ q * q ^ (k + 1) := Nat.le_mul_of_pos_left _ (by omega)
    rw [show q ^ (k + 1 + 1) = q * q ^ (k + 1) by ring]
    zify [h1, h2, show 1 ≤ q by omega, show 1 ≤ q * q ^ (k + 1) by nlinarith]
    ring

private lemma sigma_pp_val {q e v : ℕ} (hq : q.Prime)
    (h : (q - 1) * v = q ^ (e + 1) - 1) : σ 1 (q ^ e) = v := by
  have h1 := sigma_pp_eq_div (e := e) hq
  have hq2 := hq.two_le
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - 1) (h1.trans h.symm)

private lemma sigma_pp_mono {q e₁ e₂ : ℕ} (hq : q.Prime) (h : e₁ ≤ e₂) :
    σ 1 (q ^ e₁) ≤ σ 1 (q ^ e₂) := by
  rw [sigma_pp_eq hq, sigma_pp_eq hq]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h))

private lemma coprime_pow_sigma_pp {q e : ℕ} (hq : q.Prime) :
    (q ^ e).Coprime (σ 1 (q ^ e)) := by
  refine Nat.Coprime.pow_left e ?_
  rw [hq.coprime_iff_not_dvd, sigma_pp_eq hq]
  intro hd
  have hsum : ∑ i ∈ range (e + 1), q ^ i = 1 + q * ∑ i ∈ range e, q ^ i := by
    rw [Finset.sum_range_succ']
    simp only [pow_zero, pow_succ', Finset.mul_sum]
    ring
  rw [hsum] at hd
  exact hq.not_dvd_one ((Nat.dvd_add_left (dvd_mul_right q _)).mp hd)

private lemma sigma_pp_dvd_sigma {n q : ℕ} (hn : n ≠ 0) (hq : q ∈ n.primeFactors) :
    σ 1 (q ^ n.factorization q) ∣ σ 1 n := by
  have hqp := Nat.prime_of_mem_primeFactors hq
  set k := n.factorization q
  have hpow : q ^ k ∣ n :=
    (hqp.pow_dvd_iff_le_factorization hn).mpr le_rfl
  set m := n / q ^ k
  have hnm : n = q ^ k * m := (Nat.mul_div_cancel' hpow).symm
  have hcop : (q ^ k).Coprime m := by
    refine Nat.Coprime.pow_left _ ?_
    rw [hqp.coprime_iff_not_dvd]
    intro hd
    have hpow2 : q ^ (k + 1) ∣ n := by
      rw [hnm, pow_succ]
      exact Nat.mul_dvd_mul_left _ hd
    have hle := (hqp.pow_dvd_iff_le_factorization hn).mp hpow2
    omega
  rw [hnm, isMultiplicative_sigma.map_mul_of_coprime hcop]
  exact dvd_mul_right _ _

private lemma sigma_pp_dvd_of_mem {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hd : p ∣ n) :
    σ 1 (p ^ n.factorization p) ∣ σ 1 n :=
  sigma_pp_dvd_sigma hn (Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩)

private lemma abund_pair_bound {n p q : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hdp : p ∣ n) (hdq : q ∣ n) :
    σ 1 (p ^ n.factorization p) * σ 1 (q ^ n.factorization q) * n ≤
      p ^ n.factorization p * q ^ n.factorization q * σ 1 n := by
  set ep := n.factorization p
  set eq := n.factorization q
  have hcpq : (p ^ ep).Coprime (q ^ eq) :=
    ((Nat.coprime_primes hp hq).mpr hpq).pow _ _
  have hp_dvd : p ^ ep ∣ n := (hp.pow_dvd_iff_le_factorization hn).mpr le_rfl
  have hq_dvd : q ^ eq ∣ n := (hq.pow_dvd_iff_le_factorization hn).mpr le_rfl
  have hmul_dvd : p ^ ep * q ^ eq ∣ n := hcpq.mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd
  set m := n / (p ^ ep * q ^ eq)
  have hnm : n = p ^ ep * q ^ eq * m := (Nat.mul_div_cancel' hmul_dvd).symm
  have hcm : (p ^ ep * q ^ eq).Coprime m := by
    refine Nat.Coprime.mul_left (Nat.Coprime.pow_left _ ?_) (Nat.Coprime.pow_left _ ?_)
    · rw [hp.coprime_iff_not_dvd]; intro hd
      have h1 : p ^ (ep + 1) ∣ n := by
        rw [hnm, pow_succ]; exact ⟨q ^ eq * (m / p), by
          calc p ^ ep * q ^ eq * m = p ^ ep * q ^ eq * (p * (m / p)) := by rw [Nat.mul_div_cancel' hd]
            _ = p ^ ep * p * (q ^ eq * (m / p)) := by ring⟩
      have := (hp.pow_dvd_iff_le_factorization hn).mp h1; omega
    · rw [hq.coprime_iff_not_dvd]; intro hd
      have h1 : q ^ (eq + 1) ∣ n := by
        rw [hnm, pow_succ]; exact ⟨p ^ ep * (m / q), by
          calc p ^ ep * q ^ eq * m = p ^ ep * q ^ eq * (q * (m / q)) := by rw [Nat.mul_div_cancel' hd]
            _ = q ^ eq * q * (p ^ ep * (m / q)) := by ring⟩
      have := (hq.pow_dvd_iff_le_factorization hn).mp h1; omega
  have hsig : σ 1 n = σ 1 (p ^ ep) * σ 1 (q ^ eq) * σ 1 m := by
    rw [hnm, isMultiplicative_sigma.map_mul_of_coprime hcm,
      isMultiplicative_sigma.map_mul_of_coprime hcpq]
  have hm_le : m ≤ σ 1 m := by
    have hm_pos : 0 < m := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hnm; exact hn hnm)
    rw [ArithmeticFunction.sigma_apply]
    have hmem : m ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hm_pos.ne'⟩
    calc m = m ^ 1 := (pow_one m).symm
      _ ≤ ∑ d ∈ m.divisors, d ^ 1 := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
  rw [hsig, hnm]
  calc σ 1 (p ^ ep) * σ 1 (q ^ eq) * (p ^ ep * q ^ eq * m)
      = (p ^ ep * q ^ eq * (σ 1 (p ^ ep) * σ 1 (q ^ eq))) * m := by ring
    _ ≤ (p ^ ep * q ^ eq * (σ 1 (p ^ ep) * σ 1 (q ^ eq))) * σ 1 m := Nat.mul_le_mul_left _ hm_le
    _ = p ^ ep * q ^ eq * (σ 1 (p ^ ep) * σ 1 (q ^ eq) * σ 1 m) := by ring

private lemma even_fac {n q : ℕ} (hn : n ≠ 0) (hs : IsSquare n) (hq : q.Prime) :
    Even (n.factorization q) := by
  obtain ⟨k, hk⟩ := hs
  have hk0 : k ≠ 0 := by intro h; rw [h, mul_zero] at hk; exact hn hk
  rw [hk, Nat.factorization_mul hk0 hk0, Finsupp.add_apply]
  exact ⟨k.factorization q, rfl⟩

private lemma two_le_fac {n q : ℕ} (hn : n ≠ 0) (hs : IsSquare n) (hq : q.Prime)
    (hd : q ∣ n) : 2 ≤ n.factorization q := by
  have hev := even_fac hn hs hq
  have hpos : 1 ≤ n.factorization q := (hq.pow_dvd_iff_le_factorization hn).mp (by simpa using hd)
  obtain ⟨k, hk⟩ := hev
  omega

private lemma sigma_pp_mod3_of_mod3_eq1 {q e : ℕ} (hq : q.Prime) (hm : q % 3 = 1) :
    σ 1 (q ^ e) % 3 = (e + 1) % 3 := by
  rw [sigma_pp_eq hq]
  induction e with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih]
    have hp1 : q ^ (k + 1) % 3 = 1 := by
      rw [Nat.pow_mod, hm, one_pow]; rfl
    rw [hp1]
    omega

private lemma four_le_fac_of_mod3 {n q : ℕ} (hn : n ≠ 0) (hs : IsSquare n)
    (hnot3 : ¬ 3 ∣ σ 1 n) (hq : q.Prime) (hm : q % 3 = 1) (hd : q ∣ n) :
    4 ≤ n.factorization q ∧ (n.factorization q + 1) % 3 ≠ 0 := by
  have h2 := two_le_fac hn hs hq hd
  have hev := even_fac hn hs hq
  have hsd := sigma_pp_dvd_of_mem hn hq hd
  have hns : ¬ 3 ∣ σ 1 (q ^ n.factorization q) := fun h => hnot3 (dvd_trans h hsd)
  have hmod := sigma_pp_mod3_of_mod3_eq1 (e := n.factorization q) hq hm
  have hne0 : (n.factorization q + 1) % 3 ≠ 0 := by
    intro h0
    rw [h0] at hmod
    exact hns (Nat.dvd_of_mod_eq_zero hmod)
  refine ⟨?_, hne0⟩
  obtain ⟨k, hk⟩ := hev
  omega

private lemma valid_exp_of_mem {n q : ℕ} (hn : n ≠ 0) (hs : IsSquare n)
    (hnot3 : ¬ 3 ∣ σ 1 n) (hq : q.Prime) (hd : q ∣ n) :
    Even (n.factorization q) ∧ 2 ≤ n.factorization q ∧
      (q % 3 = 1 → 4 ≤ n.factorization q ∧ (n.factorization q + 1) % 3 ≠ 0) :=
  ⟨even_fac hn hs hq, two_le_fac hn hs hq hd, fun hm => four_le_fac_of_mod3 hn hs hnot3 hq hm hd⟩

private lemma sigma_ratio_mono {q e₁ e₂ : ℕ} (hq : q.Prime) (h : e₁ ≤ e₂) :
    σ 1 (q ^ e₁) * q ^ e₂ ≤ σ 1 (q ^ e₂) * q ^ e₁ := by
  induction e₂, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have hstep : σ 1 (q ^ k) * q ^ (k + 1) ≤ σ 1 (q ^ (k + 1)) * q ^ k := by
      have hs : σ 1 (q ^ (k + 1)) = σ 1 (q ^ k) + q ^ (k + 1) := by
        rw [sigma_pp_eq hq, sigma_pp_eq hq, Finset.sum_range_succ]
      have hge : σ 1 (q ^ k) ≤ q ^ (k + 1) * σ 1 (q ^ k) := by
        have := Nat.one_le_pow (k + 1) q hq.pos; nlinarith
      rw [hs, pow_succ]
      -- Need: σ(q^k) * (q^k * q) ≤ (σ(q^k) + q^k * q) * q^k
      -- iff σ(q^k) * (q - 1) ≤ q^(k+1)
      have hdiv := sigma_pp_eq_div (e := k) hq
      have hle : σ 1 (q ^ k) * (q - 1) ≤ q ^ (k + 1) := by
        rw [mul_comm, hdiv]; exact Nat.sub_le _ _
      have hq1 : 1 ≤ q := hq.pos
      have : σ 1 (q ^ k) * q = σ 1 (q ^ k) + σ 1 (q ^ k) * (q - 1) := by
        calc σ 1 (q ^ k) * q = σ 1 (q ^ k) * (1 + (q - 1)) := by rw [Nat.add_sub_of_le hq1]
          _ = σ 1 (q ^ k) + σ 1 (q ^ k) * (q - 1) := by ring
      calc σ 1 (q ^ k) * (q ^ k * q)
          = (σ 1 (q ^ k) * q) * q ^ k := by ring
        _ = (σ 1 (q ^ k) + σ 1 (q ^ k) * (q - 1)) * q ^ k := by rw [this]
        _ ≤ (σ 1 (q ^ k) + q ^ k * q) * q ^ k :=
            Nat.mul_le_mul_right _ (Nat.add_le_add_left (by simpa [pow_succ] using hle) _)
    have hq_pos : 0 < q ^ k := pow_pos hq.pos k
    have : (σ 1 (q ^ e₁) * q ^ (k + 1)) * q ^ k ≤ (σ 1 (q ^ (k + 1)) * q ^ e₁) * q ^ k := by
      calc (σ 1 (q ^ e₁) * q ^ (k + 1)) * q ^ k
          = (σ 1 (q ^ e₁) * q ^ k) * q ^ (k + 1) := by ring
        _ ≤ (σ 1 (q ^ k) * q ^ e₁) * q ^ (k + 1) := Nat.mul_le_mul_right _ ih
        _ = (σ 1 (q ^ k) * q ^ (k + 1)) * q ^ e₁ := by ring
        _ ≤ (σ 1 (q ^ (k + 1)) * q ^ k) * q ^ e₁ := Nat.mul_le_mul_right _ hstep
        _ = (σ 1 (q ^ (k + 1)) * q ^ e₁) * q ^ k := by ring
    exact Nat.le_of_mul_le_mul_right this hq_pos

private lemma not_seven_dvd_n {n : ℕ} (hn : n ≠ 0) (hs : IsSquare n)
    (hnot3 : ¬ 3 ∣ σ 1 n) (heq : 5 * σ 1 n = 7 * n) (h5 : 5 ∣ n) : ¬ 7 ∣ n := by
  intro h7
  have hp5 : Nat.Prime 5 := by decide
  have hp7 : Nat.Prime 7 := by decide
  have he5 : 2 ≤ n.factorization 5 := two_le_fac hn hs hp5 h5
  have he7 : 4 ≤ n.factorization 7 := (four_le_fac_of_mod3 hn hs hnot3 hp7 (by decide) h7).1
  have hab := abund_pair_bound hn hp5 hp7 (by decide) h5 h7
  have h5_r := sigma_ratio_mono hp5 he5
  have h7_r := sigma_ratio_mono hp7 he7
  have hs5 : σ 1 (5 ^ 2) = 31 := sigma_pp_val hp5 (by norm_num)
  have hs7 : σ 1 (7 ^ 4) = 2801 := sigma_pp_val hp7 (by norm_num)
  rw [hs5] at h5_r
  rw [hs7] at h7_r
  set e5 := n.factorization 5
  set e7 := n.factorization 7
  have hprod_le : (31 * 2801) * (5 ^ e5 * 7 ^ e7) ≤ (σ 1 (5 ^ e5) * σ 1 (7 ^ e7)) * (25 * 2401) := by
    have := Nat.mul_le_mul h5_r h7_r
    norm_num at this
    linarith
  have hmul : (31 * 2801) * (5 ^ e5 * 7 ^ e7) * n ≤ (25 * 2401) * (5 ^ e5 * 7 ^ e7) * σ 1 n := by
    calc (31 * 2801) * (5 ^ e5 * 7 ^ e7) * n
        ≤ (σ 1 (5 ^ e5) * σ 1 (7 ^ e7)) * (25 * 2401) * n := Nat.mul_le_mul_right _ hprod_le
      _ = (25 * 2401) * (σ 1 (5 ^ e5) * σ 1 (7 ^ e7) * n) := by ring
      _ ≤ (25 * 2401) * (5 ^ e5 * 7 ^ e7 * σ 1 n) := Nat.mul_le_mul_left _ hab
      _ = (25 * 2401) * (5 ^ e5 * 7 ^ e7) * σ 1 n := by ring
  have hcpos : 0 < 5 ^ e5 * 7 ^ e7 := mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _)
  have hfin : 31 * 2801 * n ≤ 25 * 2401 * σ 1 n := by
    have : 31 * 2801 * n * (5 ^ e5 * 7 ^ e7) ≤ 25 * 2401 * σ 1 n * (5 ^ e5 * 7 ^ e7) := by linarith
    exact Nat.le_of_mul_le_mul_right this hcpos
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  nlinarith

private lemma not_7_dvd_sigma_5_even {e : ℕ} (hev : Even e) : ¬ 7 ∣ σ 1 (5 ^ e) := by
  intro hd
  have hp5 : Nat.Prime 5 := by decide
  have h1 := sigma_pp_eq_div (e := e) hp5
  have h7d : 7 ∣ 5 ^ (e + 1) - 1 := by rw [← h1]; exact dvd_mul_of_dvd_right hd _
  have hpow : ∀ k : ℕ, 5 ^ (2 * k + 1) % 7 = 5 ∨ 5 ^ (2 * k + 1) % 7 = 6 ∨ 5 ^ (2 * k + 1) % 7 = 3 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, pow_add, Nat.mul_mod]
      have : 5 ^ 2 % 7 = 4 := by decide
      rw [this]
      rcases ih with h | h | h <;> simp [h]
  obtain ⟨k, hk⟩ := hev
  rw [hk, show k + k = 2 * k by ring] at h7d
  have hpos : 1 ≤ 5 ^ (2 * k + 1) := Nat.one_le_pow _ _ (by decide)
  have hm : 5 ^ (2 * k + 1) % 7 = 1 := by omega
  rcases hpow k with h | h | h <;> omega

private lemma tail_bound_5' {n e_min : ℕ} (hn : 0 < n) (hs : IsSquare n)
    (heq : 5 * σ 1 n = 7 * n) (h5 : 5 ∣ n) (hge : e_min ≤ n.factorization 5) :
    5 ^ e_min * σ 1 (5 ^ e_min) ≤ n := by
  have hp5 : Nat.Prime 5 := by decide
  set e5 := n.factorization 5
  have hpow : 5 ^ e5 ∣ n := (hp5.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl
  have hsd : σ 1 (5 ^ e5) ∣ σ 1 n := sigma_pp_dvd_of_mem hn.ne' hp5 h5
  have hds7 : σ 1 (5 ^ e5) ∣ 7 * n := dvd_trans hsd (by rw [← heq]; exact dvd_mul_left _ _)
  have hcop7 : (σ 1 (5 ^ e5)).Coprime 7 := by
    rw [Nat.coprime_comm, (by decide : Nat.Prime 7).coprime_iff_not_dvd]
    exact not_7_dvd_sigma_5_even (even_fac hn.ne' hs hp5)
  have hcop5 : (5 ^ e5).Coprime (σ 1 (5 ^ e5)) := coprime_pow_sigma_pp hp5
  have hdn : σ 1 (5 ^ e5) ∣ n := hcop7.dvd_of_dvd_mul_left hds7
  have hmul : 5 ^ e5 * σ 1 (5 ^ e5) ∣ n := hcop5.mul_dvd_of_dvd_of_dvd hpow hdn
  have hle : 5 ^ e5 * σ 1 (5 ^ e5) ≤ n := Nat.le_of_dvd hn hmul
  exact le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hge) (sigma_pp_mono hp5 hge)) hle

private lemma not_49_dvd_sigma {n : ℕ} (heq : 5 * σ 1 n = 7 * n) (h7n : ¬ 7 ∣ n) :
    ¬ 49 ∣ σ 1 n := by
  intro hd
  have h1 : 49 ∣ 7 * n := by rw [← heq]; exact dvd_mul_of_dvd_right hd 5
  exact h7n (by omega)

private lemma not_5_pow_e5_dvd_sigma {n : ℕ} (hn : 0 < n) (heq : 5 * σ 1 n = 7 * n) :
    ¬ 5 ^ n.factorization 5 ∣ σ 1 n := by
  intro hd
  have hp5 : Nat.Prime 5 := by decide
  have h1 : 5 ^ (n.factorization 5 + 1) ∣ 5 * σ 1 n := by
    rw [pow_succ']; exact Nat.mul_dvd_mul_left 5 hd
  rw [heq] at h1
  have hcop : (5 ^ (n.factorization 5 + 1)).Coprime 7 :=
    Nat.Coprime.pow_left _ (by decide)
  have h2 : 5 ^ (n.factorization 5 + 1) ∣ n := hcop.dvd_of_dvd_mul_left h1
  have hle := (hp5.pow_dvd_iff_le_factorization hn.ne').mp h2
  omega

private lemma tail_bound_p {n p e_min : ℕ} (hn : 0 < n) (heq : 5 * σ 1 n = 7 * n)
    (h5 : 5 ∣ n) (h7n : ¬ 7 ∣ n) (hp : p.Prime) (hp5 : p ≠ 5) (hdp : p ∣ n)
    (hge : e_min ≤ n.factorization p) :
    5 * p ^ e_min * σ 1 (p ^ e_min) ≤ 7 * n := by
  have hpr5 : Nat.Prime 5 := by decide
  set e5 := n.factorization 5
  set ep := n.factorization p
  have he5_pos : 1 ≤ e5 := (hpr5.pow_dvd_iff_le_factorization hn.ne').mp (by simpa using h5)
  have h5_dvd : 5 ^ e5 ∣ n := (hpr5.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl
  have hp_dvd : p ^ ep ∣ n := (hp.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl
  have hcop5p : (5 ^ e5).Coprime (p ^ ep) :=
    ((Nat.coprime_primes hpr5 hp).mpr hp5.symm).pow _ _
  have hM_dvd : 5 ^ e5 * p ^ ep ∣ n := hcop5p.mul_dvd_of_dvd_of_dvd h5_dvd hp_dvd
  set M := 5 ^ e5 * p ^ ep
  set s := σ 1 (p ^ ep)
  have hs_dvd_sig : s ∣ σ 1 n := sigma_pp_dvd_of_mem hn.ne' hp hdp
  have hs_dvd : s ∣ 7 * n := dvd_trans hs_dvd_sig (by rw [← heq]; exact dvd_mul_left _ _)
  have hM7_dvd : M * 7 ∣ 7 * n := by rw [mul_comm M 7]; exact Nat.mul_dvd_mul_left 7 hM_dvd
  have hlcm_dvd : Nat.lcm (M * 7) s ∣ 7 * n := Nat.lcm_dvd hM7_dvd hs_dvd
  have hlcm_le : Nat.lcm (M * 7) s ≤ 7 * n := Nat.le_of_dvd (by omega) hlcm_dvd
  have hgcd_dvd : Nat.gcd (M * 7) s ∣ 5 ^ (e5 - 1) * 7 := by
    have h1 : Nat.gcd (M * 7) s = Nat.gcd (5 ^ e5 * 7) s := by
      have hcp : (p ^ ep).Coprime s := coprime_pow_sigma_pp hp
      rw [show M * 7 = p ^ ep * (5 ^ e5 * 7) by ring]
      exact Nat.Coprime.gcd_mul_left_cancel _ hcp
    rw [h1]
    have hg5 : Nat.gcd (5 ^ e5) s ∣ 5 ^ (e5 - 1) := by
      have hd5 : Nat.gcd (5 ^ e5) s ∣ 5 ^ e5 := Nat.gcd_dvd_left _ _
      obtain ⟨k, hk, hgk⟩ := (Nat.dvd_prime_pow hpr5).mp hd5
      rw [hgk]
      have hne : k ≠ e5 := by
        intro hke
        subst hke
        have : 5 ^ e5 ∣ σ 1 n := dvd_trans (hgk ▸ Nat.gcd_dvd_right _ _) hs_dvd_sig
        exact not_5_pow_e5_dvd_sigma hn heq this
      exact Nat.pow_dvd_pow 5 (by omega)
    have hg7 : Nat.gcd 7 s ∣ 7 := Nat.gcd_dvd_left _ _
    have hcop57 : (5 ^ e5).Coprime 7 := Nat.Coprime.pow_left _ (by decide)
    rw [Nat.gcd_comm, Nat.Coprime.gcd_mul s hcop57, Nat.gcd_comm s, Nat.gcd_comm s]
    exact Nat.mul_dvd_mul hg5 hg7
  have hgcd_le : Nat.gcd (M * 7) s ≤ 5 ^ (e5 - 1) * 7 := Nat.le_of_dvd (by positivity) hgcd_dvd
  have hgml : Nat.gcd (M * 7) s * Nat.lcm (M * 7) s = M * 7 * s := Nat.gcd_mul_lcm _ _
  have hineq : M * 7 * s ≤ (5 ^ (e5 - 1) * 7) * (7 * n) := by
    rw [← hgml]
    exact Nat.mul_le_mul hgcd_le hlcm_le
  have hM_rw : M = 5 ^ (e5 - 1) * 5 * p ^ ep := by
    rw [show M = 5 ^ e5 * p ^ ep from rfl, ← pow_succ, Nat.sub_add_cancel he5_pos]
  have hcancel : (5 * p ^ ep * s) * (5 ^ (e5 - 1) * 7) ≤ (7 * n) * (5 ^ (e5 - 1) * 7) := by
    rw [hM_rw] at hineq; linarith
  have hres : 5 * p ^ ep * s ≤ 7 * n :=
    Nat.le_of_mul_le_mul_right hcancel (mul_pos (pow_pos (by decide) _) (by decide))
  calc 5 * p ^ e_min * σ 1 (p ^ e_min)
      ≤ 5 * p ^ ep * σ 1 (p ^ ep) := by
        have h1 : 5 * p ^ e_min ≤ 5 * p ^ ep := Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right hp.pos hge)
        exact Nat.mul_le_mul h1 (sigma_pp_mono hp hge)
    _ ≤ 7 * n := hres

private lemma lcm_bound {n M s : ℕ} (hn : 0 < n) (heq : 5 * σ 1 n = 7 * n)
    (hM : M ∣ n) (hs : s ∣ σ 1 n) :
    M * s ≤ Nat.gcd (M * 7) s * n := by
  have hs7 : s ∣ 7 * n := dvd_trans hs (by rw [← heq]; exact dvd_mul_left _ _)
  have hM7 : M * 7 ∣ 7 * n := by rw [mul_comm M 7]; exact Nat.mul_dvd_mul_left 7 hM
  have hlcm : Nat.lcm (M * 7) s ≤ 7 * n := Nat.le_of_dvd (by omega) (Nat.lcm_dvd hM7 hs7)
  have hgml : Nat.gcd (M * 7) s * Nat.lcm (M * 7) s = M * 7 * s := Nat.gcd_mul_lcm _ _
  have h1 : (M * s) * 7 ≤ (Nat.gcd (M * 7) s * n) * 7 := by
    have : M * 7 * s ≤ Nat.gcd (M * 7) s * (7 * n) := by
      rw [← hgml]; exact Nat.mul_le_mul_left _ hlcm
    linarith
  exact Nat.le_of_mul_le_mul_right h1 (by decide)

private lemma prime_dvd_n_of_dvd_sigma_pp {n p q : ℕ} (hn : 0 < n)
    (heq : 5 * σ 1 n = 7 * n) (hp : p.Prime) (hdp : p ∣ n)
    (hq : q.Prime) (hq7 : q ≠ 7) (hdq : q ∣ σ 1 (p ^ n.factorization p)) :
    q ∣ n := by
  have hsd : q ∣ 7 * n :=
    dvd_trans (dvd_trans hdq (sigma_pp_dvd_of_mem hn.ne' hp hdp))
      (by rw [← heq]; exact dvd_mul_left _ _)
  exact (hq.dvd_mul.mp hsd).resolve_left (fun h => hq7 ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h))

private lemma mul_dvd_n_coprime {n a b : ℕ} (ha : a ∣ n) (hb : b ∣ n) (hc : a.Coprime b) :
    a * b ∣ n := hc.mul_dvd_of_dvd_of_dvd ha hb

/-! ### Part 3: Helper to split even exponents >= e0 into cases -/

private lemma even_cases_from {e e0 : ℕ} (hev : Even e) (hge : e0 ≤ e) (h0 : Even e0) :
    e = e0 ∨ e0 + 2 ≤ e := by
  obtain ⟨k, hk⟩ := hev
  obtain ⟨k0, hk0⟩ := h0
  omega

private lemma mod3_skip {e e0 : ℕ} (hev : Even e) (hge : e0 ≤ e) (h0 : e0 % 6 = 0)
    (hne : (e + 1) % 3 ≠ 0) : e = e0 ∨ e0 + 4 ≤ e := by
  obtain ⟨k, hk⟩ := hev
  omega

private lemma mod3_skip4 {e e0 : ℕ} (hev : Even e) (hge : e0 ≤ e) (h0 : e0 % 6 = 4)
    (hne : (e + 1) % 3 ≠ 0) : e = e0 ∨ e0 + 2 ≤ e := by
  obtain ⟨k, hk⟩ := hev
  omega

private lemma not_5_dvd_of_v5_1 {n p : ℕ} (hn : 0 < n) (heq : 5 * σ 1 n = 7 * n)
    (h5 : n.factorization 5 = 2) (hp : p.Prime) (hdp : p ∣ n)
    (h5_other : 5 ∣ σ 1 (31 ^ n.factorization 31)) (h31 : 31 ∣ n) (hne : p ≠ 31) :
    ¬ 5 ∣ σ 1 (p ^ n.factorization p) := by
  intro hd5
  have hp5 : Nat.Prime 5 := by decide
  have hp31 : Nat.Prime 31 := by decide
  set e31 := n.factorization 31
  set ep := n.factorization p
  have hpow31 : 31 ^ e31 ∣ n := (hp31.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl
  have hpowp : p ^ ep ∣ n := (hp.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl
  have hcop : (31 ^ e31).Coprime (p ^ ep) :=
    ((Nat.coprime_primes hp31 hp).mpr hne.symm).pow _ _
  have hmul_dvd : 31 ^ e31 * p ^ ep ∣ n :=
    hcop.mul_dvd_of_dvd_of_dvd hpow31 hpowp
  set m := n / (31 ^ e31 * p ^ ep)
  have hnm : n = 31 ^ e31 * p ^ ep * m := (Nat.mul_div_cancel' hmul_dvd).symm
  have hcm : (31 ^ e31 * p ^ ep).Coprime m := by
    refine Nat.Coprime.mul_left (Nat.Coprime.pow_left _ ?_) (Nat.Coprime.pow_left _ ?_)
    · rw [hp31.coprime_iff_not_dvd]; intro hd
      have h1 : 31 ^ (e31 + 1) ∣ n := by
        rw [hnm, pow_succ]; exact ⟨p ^ ep * (m / 31), by
          calc 31 ^ e31 * p ^ ep * m = 31 ^ e31 * p ^ ep * (31 * (m / 31)) := by rw [Nat.mul_div_cancel' hd]
            _ = 31 ^ e31 * 31 * (p ^ ep * (m / 31)) := by ring⟩
      have := (hp31.pow_dvd_iff_le_factorization hn.ne').mp h1; omega
    · rw [hp.coprime_iff_not_dvd]; intro hd
      have h1 : p ^ (ep + 1) ∣ n := by
        rw [hnm, pow_succ]; exact ⟨31 ^ e31 * (m / p), by
          calc 31 ^ e31 * p ^ ep * m = 31 ^ e31 * p ^ ep * (p * (m / p)) := by rw [Nat.mul_div_cancel' hd]
            _ = p ^ ep * p * (31 ^ e31 * (m / p)) := by ring⟩
      have := (hp.pow_dvd_iff_le_factorization hn.ne').mp h1; omega
  have hsig : σ 1 n = σ 1 (31 ^ e31) * σ 1 (p ^ ep) * σ 1 m := by
    rw [hnm, isMultiplicative_sigma.map_mul_of_coprime hcm,
      isMultiplicative_sigma.map_mul_of_coprime hcop]
  have h25 : 25 ∣ σ 1 n := by
    rw [hsig]
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul h5_other hd5) _
  exact not_5_pow_e5_dvd_sigma hn heq (by rw [h5]; exact h25)


/-! ### Part 4: Certified prime lemmas -/

private lemma prime_3 : Nat.Prime 3 := by norm_num
private lemma prime_5 : Nat.Prime 5 := by norm_num
private lemma prime_7 : Nat.Prime 7 := by norm_num
private lemma prime_11 : Nat.Prime 11 := by norm_num
private lemma prime_13 : Nat.Prime 13 := by norm_num
private lemma prime_17 : Nat.Prime 17 := by norm_num
private lemma prime_19 : Nat.Prime 19 := by norm_num
private lemma prime_23 : Nat.Prime 23 := by norm_num
private lemma prime_29 : Nat.Prime 29 := by norm_num
private lemma prime_31 : Nat.Prime 31 := by norm_num
private lemma prime_37 : Nat.Prime 37 := by norm_num
private lemma prime_41 : Nat.Prime 41 := by norm_num
private lemma prime_43 : Nat.Prime 43 := by norm_num
private lemma prime_47 : Nat.Prime 47 := by norm_num
private lemma prime_53 : Nat.Prime 53 := by norm_num
private lemma prime_59 : Nat.Prime 59 := by norm_num
private lemma prime_67 : Nat.Prime 67 := by norm_num
private lemma prime_71 : Nat.Prime 71 := by norm_num
private lemma prime_89 : Nat.Prime 89 := by norm_num
private lemma prime_101 : Nat.Prime 101 := by norm_num
private lemma prime_103 : Nat.Prime 103 := by norm_num
private lemma prime_107 : Nat.Prime 107 := by norm_num
private lemma prime_109 : Nat.Prime 109 := by norm_num
private lemma prime_113 : Nat.Prime 113 := by norm_num
private lemma prime_127 : Nat.Prime 127 := by norm_num
private lemma prime_139 : Nat.Prime 139 := by norm_num
private lemma prime_149 : Nat.Prime 149 := by norm_num
private lemma prime_151 : Nat.Prime 151 := by norm_num
private lemma prime_163 : Nat.Prime 163 := by norm_num
private lemma prime_167 : Nat.Prime 167 := by norm_num
private lemma prime_181 : Nat.Prime 181 := by norm_num
private lemma prime_191 : Nat.Prime 191 := by norm_num
private lemma prime_193 : Nat.Prime 193 := by norm_num
private lemma prime_199 : Nat.Prime 199 := by norm_num
private lemma prime_211 : Nat.Prime 211 := by norm_num
private lemma prime_223 : Nat.Prime 223 := by norm_num
private lemma prime_233 : Nat.Prime 233 := by norm_num
private lemma prime_239 : Nat.Prime 239 := by norm_num
private lemma prime_251 : Nat.Prime 251 := by norm_num
private lemma prime_271 : Nat.Prime 271 := by norm_num
private lemma prime_277 : Nat.Prime 277 := by norm_num
private lemma prime_293 : Nat.Prime 293 := by norm_num
private lemma prime_331 : Nat.Prime 331 := by norm_num
private lemma prime_337 : Nat.Prime 337 := by norm_num
private lemma prime_347 : Nat.Prime 347 := by norm_num
private lemma prime_379 : Nat.Prime 379 := by norm_num
private lemma prime_397 : Nat.Prime 397 := by norm_num
private lemma prime_401 : Nat.Prime 401 := by norm_num
private lemma prime_433 : Nat.Prime 433 := by norm_num
private lemma prime_439 : Nat.Prime 439 := by norm_num
private lemma prime_461 : Nat.Prime 461 := by norm_num
private lemma prime_521 : Nat.Prime 521 := by norm_num
private lemma prime_571 : Nat.Prime 571 := by norm_num
private lemma prime_601 : Nat.Prime 601 := by norm_num
private lemma prime_617 : Nat.Prime 617 := by norm_num
private lemma prime_631 : Nat.Prime 631 := by norm_num
private lemma prime_691 : Nat.Prime 691 := by norm_num
private lemma prime_821 : Nat.Prime 821 := by norm_num
private lemma prime_823 : Nat.Prime 823 := by norm_num
private lemma prime_829 : Nat.Prime 829 := by norm_num
private lemma prime_883 : Nat.Prime 883 := by norm_num
private lemma prime_911 : Nat.Prime 911 := by norm_num
private lemma prime_919 : Nat.Prime 919 := by norm_num
private lemma prime_967 : Nat.Prime 967 := by norm_num
private lemma prime_991 : Nat.Prime 991 := by norm_num
private lemma prime_1063 : Nat.Prime 1063 := by norm_num
private lemma prime_1129 : Nat.Prime 1129 := by norm_num
private lemma prime_1213 : Nat.Prime 1213 := by norm_num
private lemma prime_1229 : Nat.Prime 1229 := by norm_num
private lemma prime_1361 : Nat.Prime 1361 := by norm_num
private lemma prime_1433 : Nat.Prime 1433 := by norm_num
private lemma prime_1607 : Nat.Prime 1607 := by norm_num
private lemma prime_1741 : Nat.Prime 1741 := by norm_num
private lemma prime_1753 : Nat.Prime 1753 := by norm_num
private lemma prime_1861 : Nat.Prime 1861 := by norm_num
private lemma prime_1889 : Nat.Prime 1889 := by norm_num
private lemma prime_2221 : Nat.Prime 2221 :=
  pocklington_prime (a := 2) (F := 185) (fuel := 13) (qs := [37, 5])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_37 | exact prime_5)
    (by
      intro q hqp hqd
      have hF_eq : (185 : ℕ) = 37^1 * 5^1 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_37).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_5).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)
private lemma prime_2897 : Nat.Prime 2897 :=
  pocklington_prime (a := 2) (F := 181) (fuel := 13) (qs := [181])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact prime_181)
    (by
      intro q hqp hqd
      have hF_eq : (181 : ℕ) = 181 ^ 1 := by norm_num
      rw [hF_eq] at hqd
      have := (Nat.prime_dvd_prime_iff_eq hqp prime_181).mp (Nat.Prime.dvd_of_dvd_pow hqp hqd); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel)
private lemma prime_3313 : Nat.Prime 3313 :=
  pocklington_prime (a := 2) (F := 207) (fuel := 13) (qs := [23, 3])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_23 | exact prime_3)
    (by
      intro q hqp hqd
      have hF_eq : (207 : ℕ) = 23^1 * 3^2 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_23).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_3).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)
private lemma prime_3631 : Nat.Prime 3631 :=
  pocklington_prime (a := 2) (F := 121) (fuel := 13) (qs := [11])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact prime_11)
    (by
      intro q hqp hqd
      have hF_eq : (121 : ℕ) = 11 ^ 2 := by norm_num
      rw [hF_eq] at hqd
      have := (Nat.prime_dvd_prime_iff_eq hqp prime_11).mp (Nat.Prime.dvd_of_dvd_pow hqp hqd); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel)
private lemma prime_3677 : Nat.Prime 3677 :=
  pocklington_prime (a := 2) (F := 919) (fuel := 13) (qs := [919])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact prime_919)
    (by
      intro q hqp hqd
      have hF_eq : (919 : ℕ) = 919 ^ 1 := by norm_num
      rw [hF_eq] at hqd
      have := (Nat.prime_dvd_prime_iff_eq hqp prime_919).mp (Nat.Prime.dvd_of_dvd_pow hqp hqd); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel)
private lemma prime_4159 : Nat.Prime 4159 :=
  pocklington_prime (a := 2) (F := 77) (fuel := 14) (qs := [11, 7])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_11 | exact prime_7)
    (by
      intro q hqp hqd
      have hF_eq : (77 : ℕ) = 11^1 * 7^1 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_11).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_7).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)
private lemma prime_4447 : Nat.Prime 4447 :=
  pocklington_prime (a := 2) (F := 247) (fuel := 14) (qs := [19, 13])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_19 | exact prime_13)
    (by
      intro q hqp hqd
      have hF_eq : (247 : ℕ) = 19^1 * 13^1 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_19).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_13).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)
private lemma prime_4751 : Nat.Prime 4751 :=
  pocklington_prime (a := 3) (F := 2375) (fuel := 14) (qs := [19, 5])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_19 | exact prime_5)
    (by
      intro q hqp hqd
      have hF_eq : (2375 : ℕ) = 19^1 * 5^3 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_19).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_5).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)
private lemma prime_5113 : Nat.Prime 5113 :=
  pocklington_prime (a := 11) (F := 639) (fuel := 14) (qs := [71, 3])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_71 | exact prime_3)
    (by
      intro q hqp hqd
      have hF_eq : (639 : ℕ) = 71^1 * 3^2 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_71).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_3).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)
private lemma prime_6247 : Nat.Prime 6247 :=
  pocklington_prime (a := 2) (F := 347) (fuel := 14) (qs := [347])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact prime_347)
    (by
      intro q hqp hqd
      have hF_eq : (347 : ℕ) = 347 ^ 1 := by norm_num
      rw [hF_eq] at hqd
      have := (Nat.prime_dvd_prime_iff_eq hqp prime_347).mp (Nat.Prime.dvd_of_dvd_pow hqp hqd); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel)
private lemma prime_6271 : Nat.Prime 6271 :=
  pocklington_prime (a := 2) (F := 209) (fuel := 14) (qs := [19, 11])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_19 | exact prime_11)
    (by
      intro q hqp hqd
      have hF_eq : (209 : ℕ) = 19^1 * 11^1 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_19).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_11).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)
private lemma prime_6569 : Nat.Prime 6569 :=
  pocklington_prime (a := 2) (F := 821) (fuel := 14) (qs := [821])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact prime_821)
    (by
      intro q hqp hqd
      have hF_eq : (821 : ℕ) = 821 ^ 1 := by norm_num
      rw [hF_eq] at hqd
      have := (Nat.prime_dvd_prime_iff_eq hqp prime_821).mp (Nat.Prime.dvd_of_dvd_pow hqp hqd); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel)
private lemma prime_8971 : Nat.Prime 8971 :=
  pocklington_prime (a := 2) (F := 299) (fuel := 15) (qs := [23, 13])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_23 | exact prime_13)
    (by
      intro q hqp hqd
      have hF_eq : (299 : ℕ) = 23^1 * 13^1 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_23).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_13).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)
private lemma prime_9781 : Nat.Prime 9781 :=
  pocklington_prime (a := 2) (F := 163) (fuel := 15) (qs := [163])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact prime_163)
    (by
      intro q hqp hqd
      have hF_eq : (163 : ℕ) = 163 ^ 1 := by norm_num
      rw [hF_eq] at hqd
      have := (Nat.prime_dvd_prime_iff_eq hqp prime_163).mp (Nat.Prime.dvd_of_dvd_pow hqp hqd); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel)
private lemma prime_13171 : Nat.Prime 13171 :=
  pocklington_prime (a := 2) (F := 439) (fuel := 15) (qs := [439])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact prime_439)
    (by
      intro q hqp hqd
      have hF_eq : (439 : ℕ) = 439 ^ 1 := by norm_num
      rw [hF_eq] at hqd
      have := (Nat.prime_dvd_prime_iff_eq hqp prime_439).mp (Nat.Prime.dvd_of_dvd_pow hqp hqd); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel)
private lemma prime_14251 : Nat.Prime 14251 :=
  pocklington_prime (a := 3) (F := 2375) (fuel := 15) (qs := [19, 5])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_19 | exact prime_5)
    (by
      intro q hqp hqd
      have hF_eq : (2375 : ℕ) = 19^1 * 5^3 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_19).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_5).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)
private lemma prime_14633 : Nat.Prime 14633 :=
  pocklington_prime (a := 2) (F := 1829) (fuel := 15) (qs := [59, 31])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_59 | exact prime_31)
    (by
      intro q hqp hqd
      have hF_eq : (1829 : ℕ) = 59^1 * 31^1 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_59).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_31).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)
private lemma prime_15601 : Nat.Prime 15601 :=
  pocklington_prime (a := 2) (F := 325) (fuel := 15) (qs := [13, 5])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_13 | exact prime_5)
    (by
      intro q hqp hqd
      have hF_eq : (325 : ℕ) = 13^1 * 5^2 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_13).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_5).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)
private lemma prime_16007 : Nat.Prime 16007 :=
  pocklington_prime (a := 2) (F := 151) (fuel := 15) (qs := [151])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact prime_151)
    (by
      intro q hqp hqd
      have hF_eq : (151 : ℕ) = 151 ^ 1 := by norm_num
      rw [hF_eq] at hqd
      have := (Nat.prime_dvd_prime_iff_eq hqp prime_151).mp (Nat.Prime.dvd_of_dvd_pow hqp hqd); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel)
private lemma prime_16069 : Nat.Prime 16069 :=
  pocklington_prime (a := 2) (F := 1339) (fuel := 15) (qs := [103, 13])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_103 | exact prime_13)
    (by
      intro q hqp hqd
      have hF_eq : (1339 : ℕ) = 103^1 * 13^1 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_103).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_13).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)
private lemma prime_17351 : Nat.Prime 17351 :=
  pocklington_prime (a := 2) (F := 347) (fuel := 16) (qs := [347])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact prime_347)
    (by
      intro q hqp hqd
      have hF_eq : (347 : ℕ) = 347 ^ 1 := by norm_num
      rw [hF_eq] at hqd
      have := (Nat.prime_dvd_prime_iff_eq hqp prime_347).mp (Nat.Prime.dvd_of_dvd_pow hqp hqd); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel)
private lemma prime_17573 : Nat.Prime 17573 :=
  pocklington_prime (a := 2) (F := 191) (fuel := 16) (qs := [191])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact prime_191)
    (by
      intro q hqp hqd
      have hF_eq : (191 : ℕ) = 191 ^ 1 := by norm_num
      rw [hF_eq] at hqd
      have := (Nat.prime_dvd_prime_iff_eq hqp prime_191).mp (Nat.Prime.dvd_of_dvd_pow hqp hqd); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel)
private lemma prime_17729 : Nat.Prime 17729 :=
  pocklington_prime (a := 2) (F := 277) (fuel := 16) (qs := [277])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact prime_277)
    (by
      intro q hqp hqd
      have hF_eq : (277 : ℕ) = 277 ^ 1 := by norm_num
      rw [hF_eq] at hqd
      have := (Nat.prime_dvd_prime_iff_eq hqp prime_277).mp (Nat.Prime.dvd_of_dvd_pow hqp hqd); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel)
private lemma prime_19531 : Nat.Prime 19531 :=
  pocklington_prime (a := 2) (F := 217) (fuel := 16) (qs := [31, 7])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_31 | exact prime_7)
    (by
      intro q hqp hqd
      have hF_eq : (217 : ℕ) = 31^1 * 7^1 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_31).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_7).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)
private lemma prime_19919 : Nat.Prime 19919 :=
  pocklington_prime (a := 2) (F := 433) (fuel := 16) (qs := [433])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact prime_433)
    (by
      intro q hqp hqd
      have hF_eq : (433 : ℕ) = 433 ^ 1 := by norm_num
      rw [hF_eq] at hqd
      have := (Nat.prime_dvd_prime_iff_eq hqp prime_433).mp (Nat.Prime.dvd_of_dvd_pow hqp hqd); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel)
private lemma prime_21407 : Nat.Prime 21407 :=
  pocklington_prime (a := 2) (F := 1529) (fuel := 16) (qs := [139, 11])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_139 | exact prime_11)
    (by
      intro q hqp hqd
      have hF_eq : (1529 : ℕ) = 139^1 * 11^1 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_139).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_11).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)
private lemma prime_21787 : Nat.Prime 21787 :=
  pocklington_prime (a := 2) (F := 3631) (fuel := 16) (qs := [3631])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact prime_3631)
    (by
      intro q hqp hqd
      have hF_eq : (3631 : ℕ) = 3631 ^ 1 := by norm_num
      rw [hF_eq] at hqd
      have := (Nat.prime_dvd_prime_iff_eq hqp prime_3631).mp (Nat.Prime.dvd_of_dvd_pow hqp hqd); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel)
private lemma prime_23549 : Nat.Prime 23549 :=
  pocklington_prime (a := 2) (F := 841) (fuel := 16) (qs := [29])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact prime_29)
    (by
      intro q hqp hqd
      have hF_eq : (841 : ℕ) = 29 ^ 2 := by norm_num
      rw [hF_eq] at hqd
      have := (Nat.prime_dvd_prime_iff_eq hqp prime_29).mp (Nat.Prime.dvd_of_dvd_pow hqp hqd); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel)
private lemma prime_23869 : Nat.Prime 23869 :=
  pocklington_prime (a := 2) (F := 221) (fuel := 16) (qs := [17, 13])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_17 | exact prime_13)
    (by
      intro q hqp hqd
      have hF_eq : (221 : ℕ) = 17^1 * 13^1 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_17).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_13).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)
private lemma prime_23971 : Nat.Prime 23971 :=
  pocklington_prime (a := 2) (F := 799) (fuel := 16) (qs := [47, 17])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_47 | exact prime_17)
    (by
      intro q hqp hqd
      have hF_eq : (799 : ℕ) = 47^1 * 17^1 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_47).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_17).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)
private lemma prime_31051 : Nat.Prime 31051 :=
  pocklington_prime (a := 3) (F := 575) (fuel := 16) (qs := [23, 5])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_23 | exact prime_5)
    (by
      intro q hqp hqd
      have hF_eq : (575 : ℕ) = 23^1 * 5^2 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_23).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_5).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)
private lemma prime_35671 : Nat.Prime 35671 :=
  pocklington_prime (a := 2) (F := 1189) (fuel := 17) (qs := [41, 29])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_41 | exact prime_29)
    (by
      intro q hqp hqd
      have hF_eq : (1189 : ℕ) = 41^1 * 29^1 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_41).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_29).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)
private lemma prime_36871 : Nat.Prime 36871 :=
  pocklington_prime (a := 2) (F := 1229) (fuel := 17) (qs := [1229])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact prime_1229)
    (by
      intro q hqp hqd
      have hF_eq : (1229 : ℕ) = 1229 ^ 1 := by norm_num
      rw [hF_eq] at hqd
      have := (Nat.prime_dvd_prime_iff_eq hqp prime_1229).mp (Nat.Prime.dvd_of_dvd_pow hqp hqd); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel)
private lemma prime_37537 : Nat.Prime 37537 :=
  pocklington_prime (a := 2) (F := 391) (fuel := 17) (qs := [23, 17])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_23 | exact prime_17)
    (by
      intro q hqp hqd
      have hF_eq : (391 : ℕ) = 23^1 * 17^1 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_23).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_17).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)
private lemma prime_42019 : Nat.Prime 42019 :=
  pocklington_prime (a := 2) (F := 7003) (fuel := 17) (qs := [149, 47])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_149 | exact prime_47)
    (by
      intro q hqp hqd
      have hF_eq : (7003 : ℕ) = 149^1 * 47^1 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_149).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_47).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)
private lemma prime_42407 : Nat.Prime 42407 :=
  pocklington_prime (a := 2) (F := 233) (fuel := 17) (qs := [233])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact prime_233)
    (by
      intro q hqp hqd
      have hF_eq : (233 : ℕ) = 233 ^ 1 := by norm_num
      rw [hF_eq] at hqd
      have := (Nat.prime_dvd_prime_iff_eq hqp prime_233).mp (Nat.Prime.dvd_of_dvd_pow hqp hqd); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel)
private lemma prime_59453 : Nat.Prime 59453 :=
  pocklington_prime (a := 2) (F := 14863) (fuel := 17) (qs := [167, 89])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_167 | exact prime_89)
    (by
      intro q hqp hqd
      have hF_eq : (14863 : ℕ) = 167^1 * 89^1 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_167).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_89).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)
private lemma prime_75821 : Nat.Prime 75821 :=
  pocklington_prime (a := 2) (F := 3791) (fuel := 18) (qs := [223, 17])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_223 | exact prime_17)
    (by
      intro q hqp hqd
      have hF_eq : (3791 : ℕ) = 223^1 * 17^1 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_223).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_17).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)
private lemma prime_93607 : Nat.Prime 93607 :=
  pocklington_prime (a := 2) (F := 15601) (fuel := 18) (qs := [15601])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact prime_15601)
    (by
      intro q hqp hqd
      have hF_eq : (15601 : ℕ) = 15601 ^ 1 := by norm_num
      rw [hF_eq] at hqd
      have := (Nat.prime_dvd_prime_iff_eq hqp prime_15601).mp (Nat.Prime.dvd_of_dvd_pow hqp hqd); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel)
private lemma prime_118907 : Nat.Prime 118907 :=
  pocklington_prime (a := 2) (F := 59453) (fuel := 18) (qs := [59453])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact prime_59453)
    (by
      intro q hqp hqd
      have hF_eq : (59453 : ℕ) = 59453 ^ 1 := by norm_num
      rw [hF_eq] at hqd
      have := (Nat.prime_dvd_prime_iff_eq hqp prime_59453).mp (Nat.Prime.dvd_of_dvd_pow hqp hqd); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel)
private lemma prime_243577 : Nat.Prime 243577 :=
  pocklington_prime (a := 2) (F := 3383) (fuel := 19) (qs := [199, 17])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_199 | exact prime_17)
    (by
      intro q hqp hqd
      have hF_eq : (3383 : ℕ) = 199^1 * 17^1 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_199).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_17).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)
private lemma prime_290999 : Nat.Prime 290999 :=
  pocklington_prime (a := 2) (F := 1753) (fuel := 20) (qs := [1753])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact prime_1753)
    (by
      intro q hqp hqd
      have hF_eq : (1753 : ℕ) = 1753 ^ 1 := by norm_num
      rw [hF_eq] at hqd
      have := (Nat.prime_dvd_prime_iff_eq hqp prime_1753).mp (Nat.Prime.dvd_of_dvd_pow hqp hqd); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel)
private lemma prime_292661 : Nat.Prime 292661 :=
  pocklington_prime (a := 2) (F := 14633) (fuel := 20) (qs := [14633])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact prime_14633)
    (by
      intro q hqp hqd
      have hF_eq : (14633 : ℕ) = 14633 ^ 1 := by norm_num
      rw [hF_eq] at hqd
      have := (Nat.prime_dvd_prime_iff_eq hqp prime_14633).mp (Nat.Prime.dvd_of_dvd_pow hqp hqd); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel)
private lemma prime_299699 : Nat.Prime 299699 :=
  pocklington_prime (a := 2) (F := 21407) (fuel := 20) (qs := [21407])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact prime_21407)
    (by
      intro q hqp hqd
      have hF_eq : (21407 : ℕ) = 21407 ^ 1 := by norm_num
      rw [hF_eq] at hqd
      have := (Nat.prime_dvd_prime_iff_eq hqp prime_21407).mp (Nat.Prime.dvd_of_dvd_pow hqp hqd); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel)
private lemma prime_307189 : Nat.Prime 307189 :=
  pocklington_prime (a := 2) (F := 1219) (fuel := 20) (qs := [53, 23])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_53 | exact prime_23)
    (by
      intro q hqp hqd
      have hF_eq : (1219 : ℕ) = 53^1 * 23^1 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_53).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_23).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)
private lemma prime_391337 : Nat.Prime 391337 :=
  pocklington_prime (a := 2) (F := 4447) (fuel := 20) (qs := [4447])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact prime_4447)
    (by
      intro q hqp hqd
      have hF_eq : (4447 : ℕ) = 4447 ^ 1 := by norm_num
      rw [hF_eq] at hqd
      have := (Nat.prime_dvd_prime_iff_eq hqp prime_4447).mp (Nat.Prime.dvd_of_dvd_pow hqp hqd); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel)
private lemma prime_482071 : Nat.Prime 482071 :=
  pocklington_prime (a := 2) (F := 16069) (fuel := 20) (qs := [16069])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact prime_16069)
    (by
      intro q hqp hqd
      have hF_eq : (16069 : ℕ) = 16069 ^ 1 := by norm_num
      rw [hF_eq] at hqd
      have := (Nat.prime_dvd_prime_iff_eq hqp prime_16069).mp (Nat.Prime.dvd_of_dvd_pow hqp hqd); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel)
private lemma prime_519499 : Nat.Prime 519499 :=
  pocklington_prime (a := 2) (F := 28861) (fuel := 20) (qs := [31, 19, 7])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact prime_31 | exact prime_19 | exact prime_7)
    (by
      intro q hqp hqd
      have hF_eq : (28861 : ℕ) = 31^1 * 19^1 * 7^2 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        rcases hqp.dvd_mul.mp h with h | h
        ·
          have := (Nat.prime_dvd_prime_iff_eq hqp prime_31).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
        · have := (Nat.prime_dvd_prime_iff_eq hqp prime_19).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_7).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · decide +kernel
      · decide +kernel
      · decide +kernel)
private lemma prime_637841 : Nat.Prime 637841 :=
  pocklington_prime (a := 2) (F := 1139) (fuel := 21) (qs := [67, 17])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_67 | exact prime_17)
    (by
      intro q hqp hqd
      have hF_eq : (1139 : ℕ) = 67^1 * 17^1 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_67).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_17).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)
private lemma prime_847727 : Nat.Prime 847727 :=
  pocklington_prime (a := 2) (F := 3503) (fuel := 21) (qs := [113, 31])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_113 | exact prime_31)
    (by
      intro q hqp hqd
      have hF_eq : (3503 : ℕ) = 113^1 * 31^1 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_113).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_31).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)
private lemma prime_918469 : Nat.Prime 918469 :=
  pocklington_prime (a := 2) (F := 25513) (fuel := 21) (qs := [823, 31])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_823 | exact prime_31)
    (by
      intro q hqp hqd
      have hF_eq : (25513 : ℕ) = 823^1 * 31^1 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_823).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_31).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)
private lemma prime_1275683 : Nat.Prime 1275683 :=
  pocklington_prime (a := 2) (F := 637841) (fuel := 22) (qs := [637841])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact prime_637841)
    (by
      intro q hqp hqd
      have hF_eq : (637841 : ℕ) = 637841 ^ 1 := by norm_num
      rw [hF_eq] at hqd
      have := (Nat.prime_dvd_prime_iff_eq hqp prime_637841).mp (Nat.Prime.dvd_of_dvd_pow hqp hqd); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel)
private lemma prime_1664101 : Nat.Prime 1664101 :=
  pocklington_prime (a := 2) (F := 1849) (fuel := 22) (qs := [43])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact prime_43)
    (by
      intro q hqp hqd
      have hF_eq : (1849 : ℕ) = 43 ^ 2 := by norm_num
      rw [hF_eq] at hqd
      have := (Nat.prime_dvd_prime_iff_eq hqp prime_43).mp (Nat.Prime.dvd_of_dvd_pow hqp hqd); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel)
private lemma prime_2426789 : Nat.Prime 2426789 :=
  pocklington_prime (a := 2) (F := 6667) (fuel := 23) (qs := [113, 59])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_113 | exact prime_59)
    (by
      intro q hqp hqd
      have hF_eq : (6667 : ℕ) = 113^1 * 59^1 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_113).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_59).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)
private lemma prime_3981071 : Nat.Prime 3981071 :=
  pocklington_prime (a := 2) (F := 20953) (fuel := 23) (qs := [911, 23])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_911 | exact prime_23)
    (by
      intro q hqp hqd
      have hF_eq : (20953 : ℕ) = 911^1 * 23^1 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_911).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_23).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)
private lemma prime_4760281 : Nat.Prime 4760281 :=
  pocklington_prime (a := 2) (F := 13223) (fuel := 24) (qs := [1889, 7])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_1889 | exact prime_7)
    (by
      intro q hqp hqd
      have hF_eq : (13223 : ℕ) = 1889^1 * 7^1 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_1889).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_7).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)
private lemma prime_5394583 : Nat.Prime 5394583 :=
  pocklington_prime (a := 2) (F := 299699) (fuel := 24) (qs := [299699])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact prime_299699)
    (by
      intro q hqp hqd
      have hF_eq : (299699 : ℕ) = 299699 ^ 1 := by norm_num
      rw [hF_eq] at hqd
      have := (Nat.prime_dvd_prime_iff_eq hqp prime_299699).mp (Nat.Prime.dvd_of_dvd_pow hqp hqd); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel)
private lemma prime_6823891 : Nat.Prime 6823891 :=
  pocklington_prime (a := 2) (F := 75821) (fuel := 24) (qs := [75821])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact prime_75821)
    (by
      intro q hqp hqd
      have hF_eq : (75821 : ℕ) = 75821 ^ 1 := by norm_num
      rw [hF_eq] at hqd
      have := (Nat.prime_dvd_prime_iff_eq hqp prime_75821).mp (Nat.Prime.dvd_of_dvd_pow hqp hqd); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel)
private lemma prime_7908811 : Nat.Prime 7908811 :=
  pocklington_prime (a := 2) (F := 2897) (fuel := 24) (qs := [2897])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact prime_2897)
    (by
      intro q hqp hqd
      have hF_eq : (2897 : ℕ) = 2897 ^ 1 := by norm_num
      rw [hF_eq] at hqd
      have := (Nat.prime_dvd_prime_iff_eq hqp prime_2897).mp (Nat.Prime.dvd_of_dvd_pow hqp hqd); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel)
private lemma prime_9384251 : Nat.Prime 9384251 :=
  pocklington_prime (a := 2) (F := 37537) (fuel := 25) (qs := [37537])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact prime_37537)
    (by
      intro q hqp hqd
      have hF_eq : (37537 : ℕ) = 37537 ^ 1 := by norm_num
      rw [hF_eq] at hqd
      have := (Nat.prime_dvd_prime_iff_eq hqp prime_37537).mp (Nat.Prime.dvd_of_dvd_pow hqp hqd); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel)
private lemma prime_9765029 : Nat.Prime 9765029 :=
  pocklington_prime (a := 2) (F := 26827) (fuel := 25) (qs := [193, 139])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_193 | exact prime_139)
    (by
      intro q hqp hqd
      have hF_eq : (26827 : ℕ) = 193^1 * 139^1 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_193).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_139).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)
private lemma prime_12207031 : Nat.Prime 12207031 :=
  pocklington_prime (a := 2) (F := 36991) (fuel := 25) (qs := [521, 71])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_521 | exact prime_71)
    (by
      intro q hqp hqd
      have hF_eq : (36991 : ℕ) = 521^1 * 71^1 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_521).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_71).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)
private lemma prime_12263431 : Nat.Prime 12263431 :=
  pocklington_prime (a := 2) (F := 408781) (fuel := 25) (qs := [1213, 337])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_1213 | exact prime_337)
    (by
      intro q hqp hqd
      have hF_eq : (408781 : ℕ) = 1213^1 * 337^1 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_1213).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_337).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)
private lemma prime_14686393 : Nat.Prime 14686393 :=
  pocklington_prime (a := 2) (F := 4601) (fuel := 25) (qs := [107, 43])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_107 | exact prime_43)
    (by
      intro q hqp hqd
      have hF_eq : (4601 : ℕ) = 107^1 * 43^1 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_107).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_43).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)
private lemma prime_21020917 : Nat.Prime 21020917 :=
  pocklington_prime (a := 2) (F := 13171) (fuel := 26) (qs := [13171])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact prime_13171)
    (by
      intro q hqp hqd
      have hF_eq : (13171 : ℕ) = 13171 ^ 1 := by norm_num
      rw [hF_eq] at hqd
      have := (Nat.prime_dvd_prime_iff_eq hqp prime_13171).mp (Nat.Prime.dvd_of_dvd_pow hqp hqd); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel)
private lemma prime_25654001 : Nat.Prime 25654001 :=
  pocklington_prime (a := 2) (F := 12827) (fuel := 26) (qs := [127, 101])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_127 | exact prime_101)
    (by
      intro q hqp hqd
      have hF_eq : (12827 : ℕ) = 127^1 * 101^1 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_127).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_101).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)
private lemma prime_31149623 : Nat.Prime 31149623 :=
  pocklington_prime (a := 2) (F := 16007) (fuel := 26) (qs := [16007])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact prime_16007)
    (by
      intro q hqp hqd
      have hF_eq : (16007 : ℕ) = 16007 ^ 1 := by norm_num
      rw [hF_eq] at hqd
      have := (Nat.prime_dvd_prime_iff_eq hqp prime_16007).mp (Nat.Prime.dvd_of_dvd_pow hqp hqd); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel)
private lemma prime_32009891 : Nat.Prime 32009891 :=
  pocklington_prime (a := 2) (F := 290999) (fuel := 26) (qs := [290999])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact prime_290999)
    (by
      intro q hqp hqd
      have hF_eq : (290999 : ℕ) = 290999 ^ 1 := by norm_num
      rw [hF_eq] at hqd
      have := (Nat.prime_dvd_prime_iff_eq hqp prime_290999).mp (Nat.Prime.dvd_of_dvd_pow hqp hqd); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel)
private lemma prime_41233879 : Nat.Prime 41233879 :=
  pocklington_prime (a := 2) (F := 327253) (fuel := 27) (qs := [3677, 89])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_3677 | exact prime_89)
    (by
      intro q hqp hqd
      have hF_eq : (327253 : ℕ) = 3677^1 * 89^1 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_3677).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_89).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)
private lemma prime_93249971 : Nat.Prime 93249971 :=
  pocklington_prime (a := 2) (F := 847727) (fuel := 28) (qs := [847727])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact prime_847727)
    (by
      intro q hqp hqd
      have hF_eq : (847727 : ℕ) = 847727 ^ 1 := by norm_num
      rw [hF_eq] at hqd
      have := (Nat.prime_dvd_prime_iff_eq hqp prime_847727).mp (Nat.Prime.dvd_of_dvd_pow hqp hqd); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel)
private lemma prime_96171653 : Nat.Prime 96171653 :=
  pocklington_prime (a := 2) (F := 23971) (fuel := 28) (qs := [23971])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact prime_23971)
    (by
      intro q hqp hqd
      have hF_eq : (23971 : ℕ) = 23971 ^ 1 := by norm_num
      rw [hF_eq] at hqd
      have := (Nat.prime_dvd_prime_iff_eq hqp prime_23971).mp (Nat.Prime.dvd_of_dvd_pow hqp hqd); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel)
private lemma prime_108365261 : Nat.Prime 108365261 :=
  pocklington_prime (a := 2) (F := 23869) (fuel := 28) (qs := [23869])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact prime_23869)
    (by
      intro q hqp hqd
      have hF_eq : (23869 : ℕ) = 23869 ^ 1 := by norm_num
      rw [hF_eq] at hqd
      have := (Nat.prime_dvd_prime_iff_eq hqp prime_23869).mp (Nat.Prime.dvd_of_dvd_pow hqp hqd); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel)
private lemma prime_146940067 : Nat.Prime 146940067 :=
  pocklington_prime (a := 2) (F := 89707) (fuel := 29) (qs := [823, 109])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_823 | exact prime_109)
    (by
      intro q hqp hqd
      have hF_eq : (89707 : ℕ) = 823^1 * 109^1 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_823).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_109).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)
private lemma prime_150332843 : Nat.Prime 150332843 :=
  pocklington_prime (a := 2) (F := 93607) (fuel := 29) (qs := [93607])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact prime_93607)
    (by
      intro q hqp hqd
      have hF_eq : (93607 : ℕ) = 93607 ^ 1 := by norm_num
      rw [hF_eq] at hqd
      have := (Nat.prime_dvd_prime_iff_eq hqp prime_93607).mp (Nat.Prime.dvd_of_dvd_pow hqp hqd); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel)
private lemma prime_211147099 : Nat.Prime 211147099 :=
  pocklington_prime (a := 2) (F := 482071) (fuel := 29) (qs := [482071])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact prime_482071)
    (by
      intro q hqp hqd
      have hF_eq : (482071 : ℕ) = 482071 ^ 1 := by norm_num
      rw [hF_eq] at hqd
      have := (Nat.prime_dvd_prime_iff_eq hqp prime_482071).mp (Nat.Prime.dvd_of_dvd_pow hqp hqd); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel)
private lemma prime_305175781 : Nat.Prime 305175781 :=
  pocklington_prime (a := 2) (F := 18631) (fuel := 30) (qs := [601, 31])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_601 | exact prime_31)
    (by
      intro q hqp hqd
      have hF_eq : (18631 : ℕ) = 601^1 * 31^1 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_601).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_31).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)
private lemma prime_466344409 : Nat.Prime 466344409 :=
  pocklington_prime (a := 2) (F := 36871) (fuel := 30) (qs := [36871])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact prime_36871)
    (by
      intro q hqp hqd
      have hF_eq : (36871 : ℕ) = 36871 ^ 1 := by norm_num
      rw [hF_eq] at hqd
      have := (Nat.prime_dvd_prime_iff_eq hqp prime_36871).mp (Nat.Prime.dvd_of_dvd_pow hqp hqd); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel)
private lemma prime_917087137 : Nat.Prime 917087137 :=
  pocklington_prime (a := 3) (F := 194959) (fuel := 31) (qs := [331, 31, 19])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact prime_331 | exact prime_31 | exact prime_19)
    (by
      intro q hqp hqd
      have hF_eq : (194959 : ℕ) = 331^1 * 31^1 * 19^1 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        rcases hqp.dvd_mul.mp h with h | h
        ·
          have := (Nat.prime_dvd_prime_iff_eq hqp prime_331).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
        · have := (Nat.prime_dvd_prime_iff_eq hqp prime_31).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_19).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · decide +kernel
      · decide +kernel
      · decide +kernel)
private lemma prime_1644512641 : Nat.Prime 1644512641 :=
  pocklington_prime (a := 2) (F := 856517) (fuel := 32) (qs := [19919, 43])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_19919 | exact prime_43)
    (by
      intro q hqp hqd
      have hF_eq : (856517 : ℕ) = 19919^1 * 43^1 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_19919).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_43).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)
private lemma prime_2238236249 : Nat.Prime 2238236249 :=
  pocklington_prime (a := 2) (F := 6823891) (fuel := 33) (qs := [6823891])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact prime_6823891)
    (by
      intro q hqp hqd
      have hF_eq : (6823891 : ℕ) = 6823891 ^ 1 := by norm_num
      rw [hF_eq] at hqd
      have := (Nat.prime_dvd_prime_iff_eq hqp prime_6823891).mp (Nat.Prime.dvd_of_dvd_pow hqp hqd); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel)
private lemma prime_2343849413 : Nat.Prime 2343849413 :=
  pocklington_prime (a := 2) (F := 6040849) (fuel := 33) (qs := [6247, 967])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_6247 | exact prime_967)
    (by
      intro q hqp hqd
      have hF_eq : (6040849 : ℕ) = 6247^1 * 967^1 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_6247).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_967).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)
private lemma prime_3202878953 : Nat.Prime 3202878953 :=
  pocklington_prime (a := 2) (F := 118907) (fuel := 33) (qs := [118907])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact prime_118907)
    (by
      intro q hqp hqd
      have hF_eq : (118907 : ℕ) = 118907 ^ 1 := by norm_num
      rw [hF_eq] at hqd
      have := (Nat.prime_dvd_prime_iff_eq hqp prime_118907).mp (Nat.Prime.dvd_of_dvd_pow hqp hqd); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel)
private lemma prime_3462179509 : Nat.Prime 3462179509 :=
  pocklington_prime (a := 2) (F := 96171653) (fuel := 33) (qs := [96171653])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact prime_96171653)
    (by
      intro q hqp hqd
      have hF_eq : (96171653 : ℕ) = 96171653 ^ 1 := by norm_num
      rw [hF_eq] at hqd
      have := (Nat.prime_dvd_prime_iff_eq hqp prime_96171653).mp (Nat.Prime.dvd_of_dvd_pow hqp hqd); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel)
private lemma prime_3652120847 : Nat.Prime 3652120847 :=
  pocklington_prime (a := 2) (F := 9765029) (fuel := 33) (qs := [9765029])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact prime_9765029)
    (by
      intro q hqp hqd
      have hF_eq : (9765029 : ℕ) = 9765029 ^ 1 := by norm_num
      rw [hF_eq] at hqd
      have := (Nat.prime_dvd_prime_iff_eq hqp prime_9765029).mp (Nat.Prime.dvd_of_dvd_pow hqp hqd); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel)
private lemma prime_9993477157 : Nat.Prime 9993477157 :=
  pocklington_prime (a := 2) (F := 243577) (fuel := 35) (qs := [243577])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact prime_243577)
    (by
      intro q hqp hqd
      have hF_eq : (243577 : ℕ) = 243577 ^ 1 := by norm_num
      rw [hF_eq] at hqd
      have := (Nat.prime_dvd_prime_iff_eq hqp prime_243577).mp (Nat.Prime.dvd_of_dvd_pow hqp hqd); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel)
private lemma prime_13080080081 : Nat.Prime 13080080081 :=
  pocklington_prime (a := 2) (F := 2302831) (fuel := 35) (qs := [1607, 1433])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_1607 | exact prime_1433)
    (by
      intro q hqp hqd
      have hF_eq : (2302831 : ℕ) = 1607^1 * 1433^1 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_1607).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_1433).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)
private lemma prime_13624382047 : Nat.Prime 13624382047 :=
  pocklington_prime (a := 2) (F := 12142943) (fuel := 35) (qs := [17573, 691])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_17573 | exact prime_691)
    (by
      intro q hqp hqd
      have hF_eq : (12142943 : ℕ) = 17573^1 * 691^1 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_17573).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_691).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)
private lemma prime_13971969971 : Nat.Prime 13971969971 :=
  pocklington_prime (a := 2) (F := 5394583) (fuel := 35) (qs := [5394583])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact prime_5394583)
    (by
      intro q hqp hqd
      have hF_eq : (5394583 : ℕ) = 5394583 ^ 1 := by norm_num
      rw [hF_eq] at hqd
      have := (Nat.prime_dvd_prime_iff_eq hqp prime_5394583).mp (Nat.Prime.dvd_of_dvd_pow hqp hqd); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel)
private lemma prime_16714058497 : Nat.Prime 16714058497 :=
  pocklington_prime (a := 2) (F := 21763097) (fuel := 35) (qs := [6569, 3313])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_6569 | exact prime_3313)
    (by
      intro q hqp hqd
      have hF_eq : (21763097 : ℕ) = 6569^1 * 3313^1 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_6569).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_3313).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)
private lemma prime_25085030513 : Nat.Prime 25085030513 :=
  pocklington_prime (a := 2) (F := 1275683) (fuel := 36) (qs := [1275683])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact prime_1275683)
    (by
      intro q hqp hqd
      have hF_eq : (1275683 : ℕ) = 1275683 ^ 1 := by norm_num
      rw [hF_eq] at hqd
      have := (Nat.prime_dvd_prime_iff_eq hqp prime_1275683).mp (Nat.Prime.dvd_of_dvd_pow hqp hqd); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel)
private lemma prime_167140584971 : Nat.Prime 167140584971 :=
  pocklington_prime (a := 2) (F := 16714058497) (fuel := 39) (qs := [16714058497])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact prime_16714058497)
    (by
      intro q hqp hqd
      have hF_eq : (16714058497 : ℕ) = 16714058497 ^ 1 := by norm_num
      rw [hF_eq] at hqd
      have := (Nat.prime_dvd_prime_iff_eq hqp prime_16714058497).mp (Nat.Prime.dvd_of_dvd_pow hqp hqd); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel)
private lemma prime_332207361361 : Nat.Prime 332207361361 :=
  pocklington_prime (a := 2) (F := 2865833) (fuel := 40) (qs := [9781, 293])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_9781 | exact prime_293)
    (by
      intro q hqp hqd
      have hF_eq : (2865833 : ℕ) = 9781^1 * 293^1 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_9781).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_293).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)
private lemma prime_734791904521 : Nat.Prime 734791904521 :=
  pocklington_prime (a := 2) (F := 211147099) (fuel := 41) (qs := [211147099])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact prime_211147099)
    (by
      intro q hqp hqd
      have hF_eq : (211147099 : ℕ) = 211147099 ^ 1 := by norm_num
      rw [hF_eq] at hqd
      have := (Nat.prime_dvd_prime_iff_eq hqp prime_211147099).mp (Nat.Prime.dvd_of_dvd_pow hqp hqd); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel)
private lemma prime_5196608121641 : Nat.Prime 5196608121641 :=
  pocklington_prime (a := 2) (F := 9993477157) (fuel := 44) (qs := [9993477157])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact prime_9993477157)
    (by
      intro q hqp hqd
      have hF_eq : (9993477157 : ℕ) = 9993477157 ^ 1 := by norm_num
      rw [hF_eq] at hqd
      have := (Nat.prime_dvd_prime_iff_eq hqp prime_9993477157).mp (Nat.Prime.dvd_of_dvd_pow hqp hqd); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel)
private lemma prime_10768274427527 : Nat.Prime 10768274427527 :=
  pocklington_prime (a := 2) (F := 69923859919) (fuel := 45) (qs := [1664101, 42019])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_1664101 | exact prime_42019)
    (by
      intro q hqp hqd
      have hF_eq : (69923859919 : ℕ) = 1664101^1 * 42019^1 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_1664101).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_42019).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)
private lemma prime_22125996444329 : Nat.Prime 22125996444329 :=
  pocklington_prime (a := 2) (F := 13624382047) (fuel := 46) (qs := [13624382047])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; exact prime_13624382047)
    (by
      intro q hqp hqd
      have hF_eq : (13624382047 : ℕ) = 13624382047 ^ 1 := by norm_num
      rw [hF_eq] at hqd
      have := (Nat.prime_dvd_prime_iff_eq hqp prime_13624382047).mp (Nat.Prime.dvd_of_dvd_pow hqp hqd); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      decide +kernel)
private lemma prime_143554218709131407 : Nat.Prime 143554218709131407 :=
  pocklington_prime (a := 2) (F := 2551893531289) (fuel := 58) (qs := [108365261, 23549])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_108365261 | exact prime_23549)
    (by
      intro q hqp hqd
      have hF_eq : (2551893531289 : ℕ) = 108365261^1 * 23549^1 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_108365261).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_23549).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)
private lemma prime_484563667343825089 : Nat.Prime 484563667343825089 :=
  pocklington_prime (a := 2) (F := 16283536901) (fuel := 60) (qs := [918469, 17729])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_918469 | exact prime_17729)
    (by
      intro q hqp hqd
      have hF_eq : (16283536901 : ℕ) = 918469^1 * 17729^1 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_918469).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_17729).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)
private lemma prime_625552508473588471 : Nat.Prime 625552508473588471 :=
  pocklington_prime (a := 2) (F := 10039359789337) (fuel := 61) (qs := [25654001, 391337])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_25654001 | exact prime_391337)
    (by
      intro q hqp hqd
      have hF_eq : (10039359789337 : ℕ) = 25654001^1 * 391337^1 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_25654001).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_391337).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)
private lemma prime_12567292335484050831661 : Nat.Prime 12567292335484050831661 :=
  pocklington_prime (a := 2) (F := 28743635550716003) (fuel := 75) (qs := [2343849413, 12263431])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_2343849413 | exact prime_12263431)
    (by
      intro q hqp hqd
      have hF_eq : (28743635550716003 : ℕ) = 2343849413^1 * 12263431^1 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_2343849413).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_12263431).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)
private lemma prime_751670559138758105956097 : Nat.Prime 751670559138758105956097 :=
  pocklington_prime (a := 2) (F := 28320999449177) (fuel := 81) (qs := [25085030513, 1129])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact prime_25085030513 | exact prime_1129)
    (by
      intro q hqp hqd
      have hF_eq : (28320999449177 : ℕ) = 25085030513^1 * 1129^1 := by norm_num
      rw [hF_eq] at hqd
      rcases hqp.dvd_mul.mp hqd with h | h
      ·
        have := (Nat.prime_dvd_prime_iff_eq hqp prime_25085030513).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hqp prime_1129).mp (Nat.Prime.dvd_of_dvd_pow hqp h); simp [this])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · decide +kernel
      · decide +kernel)

/-! ### Part 5: Forced-divisor case analysis -/

private lemma case_e5_2 (n : ℕ) (hn : 0 < n) (hB : n ≤ B) (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n)
    (heq : 5 * σ 1 n = 7 * n) (hs : IsSquare n) (hnot3 : ¬ 3 ∣ σ 1 n)
    (hd_5 : 5 ∣ n) (h7n : ¬ 7 ∣ n) (hf_5 : n.factorization 5 = 2) : False := by
  have hpow_5_2 : 5 ^ 2 ∣ n := (prime_5.pow_dvd_iff_le_factorization hn.ne').mpr hf_5.ge
  have hsig_5_2 : σ 1 (5 ^ 2) = 31 := sigma_pp_val prime_5 (by norm_num)
  have hdvd_31 : 31 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_31 (by norm_num) (by rw [hf_5, hsig_5_2])
  have hge_31 : 4 ≤ n.factorization 31 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_31 (by norm_num) hdvd_31).1
  have hpow_31 : 31 ^ 4 ∣ n := (prime_31.pow_dvd_iff_le_factorization hn.ne').mpr hge_31
  have hd_31 : 31 ∣ n := hdvd_31
  have hev_31 : Even (n.factorization 31) := even_fac hn.ne' hs prime_31
  have hmod3_31 : (n.factorization 31 + 1) % 3 ≠ 0 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_31 (by norm_num) hd_31).2
  have hsplit_31_4 : n.factorization 31 = 4 ∨ 6 ≤ n.factorization 31 := even_cases_from hev_31 hge_31 (by decide)
  rcases hsplit_31_4 with hf_31 | hge_31
  · have hpow_31_4 : 31 ^ 4 ∣ n := (prime_31.pow_dvd_iff_le_factorization hn.ne').mpr hf_31.ge
    have hsig_31_4 : σ 1 (31 ^ 4) = 954305 := sigma_pp_val prime_31 (by norm_num)
    have hdvd_11 : 11 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_31 hd_31 prime_11 (by norm_num) (by rw [hf_31, hsig_31_4]; norm_num)
    have hge_11 : 2 ≤ n.factorization 11 := two_le_fac hn.ne' hs prime_11 hdvd_11
    have hpow_11 : 11 ^ 2 ∣ n := (prime_11.pow_dvd_iff_le_factorization hn.ne').mpr hge_11
    have hdvd_17351 : 17351 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_31 hd_31 prime_17351 (by norm_num) (by rw [hf_31, hsig_31_4]; norm_num)
    have hge_17351 : 2 ≤ n.factorization 17351 := two_le_fac hn.ne' hs prime_17351 hdvd_17351
    have hpow_17351 : 17351 ^ 2 ∣ n := (prime_17351.pow_dvd_iff_le_factorization hn.ne').mpr hge_17351
    have hd_11 : 11 ∣ n := hdvd_11
    have hd_17351 : 17351 ∣ n := hdvd_17351
    have h5_31 : 5 ∣ σ 1 (31 ^ n.factorization 31) := by rw [hf_31, hsig_31_4]; norm_num
    have hev_17351 : Even (n.factorization 17351) := even_fac hn.ne' hs prime_17351
    have hsplit_17351_2 : n.factorization 17351 = 2 ∨ 4 ≤ n.factorization 17351 := even_cases_from hev_17351 hge_17351 (by decide)
    rcases hsplit_17351_2 with hf_17351 | hge_17351
    · have hpow_17351_2 : 17351 ^ 2 ∣ n := (prime_17351.pow_dvd_iff_le_factorization hn.ne').mpr hf_17351.ge
      have hsig_17351_2 : σ 1 (17351 ^ 2) = 301074553 := sigma_pp_val prime_17351 (by norm_num)
      have hdvd_13 : 13 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_17351 hd_17351 prime_13 (by norm_num) (by rw [hf_17351, hsig_17351_2]; norm_num)
      have hge_13 : 4 ≤ n.factorization 13 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_13 (by norm_num) hdvd_13).1
      have hpow_13 : 13 ^ 4 ∣ n := (prime_13.pow_dvd_iff_le_factorization hn.ne').mpr hge_13
      have hdvd_1063 : 1063 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_17351 hd_17351 prime_1063 (by norm_num) (by rw [hf_17351, hsig_17351_2]; norm_num)
      have hge_1063 : 4 ≤ n.factorization 1063 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_1063 (by norm_num) hdvd_1063).1
      have hpow_1063 : 1063 ^ 4 ∣ n := (prime_1063.pow_dvd_iff_le_factorization hn.ne').mpr hge_1063
      have hdvd_21787 : 21787 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_17351 hd_17351 prime_21787 (by norm_num) (by rw [hf_17351, hsig_17351_2]; norm_num)
      have hge_21787 : 4 ≤ n.factorization 21787 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_21787 (by norm_num) hdvd_21787).1
      have hpow_21787 : 21787 ^ 4 ∣ n := (prime_21787.pow_dvd_iff_le_factorization hn.ne').mpr hge_21787
      have hd_1063 : 1063 ∣ n := hdvd_1063
      have hev_1063 : Even (n.factorization 1063) := even_fac hn.ne' hs prime_1063
      have hmod3_1063 : (n.factorization 1063 + 1) % 3 ≠ 0 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_1063 (by norm_num) hd_1063).2
      have hsplit_1063_4 : n.factorization 1063 = 4 ∨ 6 ≤ n.factorization 1063 := even_cases_from hev_1063 hge_1063 (by decide)
      rcases hsplit_1063_4 with hf_1063 | hge_1063
      · have hpow_1063_4 : 1063 ^ 4 ∣ n := (prime_1063.pow_dvd_iff_le_factorization hn.ne').mpr hf_1063.ge
        have hsig_1063_4 : σ 1 (1063 ^ 4) = 1278032229041 := sigma_pp_val prime_1063 (by norm_num)
        have hM_1 : 5 ^ 2 * 31 ^ 4 ∣ n := mul_dvd_n_coprime hpow_5_2 hpow_31_4 (by norm_num)
        have hM_2 : 5 ^ 2 * 31 ^ 4 * 11 ^ 2 ∣ n := mul_dvd_n_coprime hM_1 hpow_11 (by norm_num)
        have hM_3 : 5 ^ 2 * 31 ^ 4 * 11 ^ 2 * 13 ^ 4 ∣ n := mul_dvd_n_coprime hM_2 hpow_13 (by norm_num)
        have hM_4 : 5 ^ 2 * 31 ^ 4 * 11 ^ 2 * 13 ^ 4 * 17351 ^ 2 ∣ n := mul_dvd_n_coprime hM_3 hpow_17351_2 (by norm_num)
        have hM_5 : 5 ^ 2 * 31 ^ 4 * 11 ^ 2 * 13 ^ 4 * 17351 ^ 2 * 1063 ^ 4 ∣ n := mul_dvd_n_coprime hM_4 hpow_1063_4 (by norm_num)
        have hM_6 : 5 ^ 2 * 31 ^ 4 * 11 ^ 2 * 13 ^ 4 * 17351 ^ 2 * 1063 ^ 4 * 21787 ^ 4 ∣ n := mul_dvd_n_coprime hM_5 hpow_21787 (by norm_num)
        have hsd_sig : σ 1 (1063 ^ n.factorization 1063) ∣ σ 1 n := sigma_pp_dvd_of_mem hn.ne' prime_1063 hd_1063
        rw [hf_1063, hsig_1063_4] at hsd_sig
        have hlcm := lcm_bound hn heq hM_6 hsd_sig
        have hgcd_le : Nat.gcd (5 ^ 2 * 31 ^ 4 * 11 ^ 2 * 13 ^ 4 * 17351 ^ 2 * 1063 ^ 4 * 21787 ^ 4 * 7) 1278032229041 ≤ 1 := by
          have hMv : 5 ^ 2 * 31 ^ 4 * 11 ^ 2 * 13 ^ 4 * 17351 ^ 2 * 1063 ^ 4 * 21787 ^ 4 * 7 = 48374380336530022453953429360809856204867434356011175 := by norm_num
          rw [hMv]; exact le_of_eq (by decide +kernel)
        have hlt_lcm : 1 * B < 5 ^ 2 * 31 ^ 4 * 11 ^ 2 * 13 ^ 4 * 17351 ^ 2 * 1063 ^ 4 * 21787 ^ 4 * 1278032229041 := by norm_num
        have h1_lcm : 5 ^ 2 * 31 ^ 4 * 11 ^ 2 * 13 ^ 4 * 17351 ^ 2 * 1063 ^ 4 * 21787 ^ 4 * 1278032229041 ≤ 1 * n := hlcm.trans (Nat.mul_le_mul_right n hgcd_le)
        have h2_lcm : 1 * n ≤ 1 * B := Nat.mul_le_mul_left 1 hB
        exact absurd (h1_lcm.trans h2_lcm) (not_le_of_gt hlt_lcm)
      have hsplit_1063_6 : n.factorization 1063 = 6 ∨ 10 ≤ n.factorization 1063 := mod3_skip hev_1063 hge_1063 (by decide) hmod3_1063
      rcases hsplit_1063_6 with hf_1063 | hge_1063
      · have hpow_1063_6 : 1063 ^ 6 ∣ n := (prime_1063.pow_dvd_iff_le_factorization hn.ne').mpr hf_1063.ge
        have hsig_1063_6 : σ 1 (1063 ^ 6) = 1444136799817230793 := sigma_pp_val prime_1063 (by norm_num)
        have hM_1 : 5 ^ 2 * 31 ^ 4 ∣ n := mul_dvd_n_coprime hpow_5_2 hpow_31_4 (by norm_num)
        have hM_2 : 5 ^ 2 * 31 ^ 4 * 11 ^ 2 ∣ n := mul_dvd_n_coprime hM_1 hpow_11 (by norm_num)
        have hM_3 : 5 ^ 2 * 31 ^ 4 * 11 ^ 2 * 13 ^ 4 ∣ n := mul_dvd_n_coprime hM_2 hpow_13 (by norm_num)
        have hM_4 : 5 ^ 2 * 31 ^ 4 * 11 ^ 2 * 13 ^ 4 * 17351 ^ 2 ∣ n := mul_dvd_n_coprime hM_3 hpow_17351_2 (by norm_num)
        have hM_5 : 5 ^ 2 * 31 ^ 4 * 11 ^ 2 * 13 ^ 4 * 17351 ^ 2 * 1063 ^ 6 ∣ n := mul_dvd_n_coprime hM_4 hpow_1063_6 (by norm_num)
        have hM_6 : 5 ^ 2 * 31 ^ 4 * 11 ^ 2 * 13 ^ 4 * 17351 ^ 2 * 1063 ^ 6 * 21787 ^ 4 ∣ n := mul_dvd_n_coprime hM_5 hpow_21787 (by norm_num)
        have hsd_sig : σ 1 (1063 ^ n.factorization 1063) ∣ σ 1 n := sigma_pp_dvd_of_mem hn.ne' prime_1063 hd_1063
        rw [hf_1063, hsig_1063_6] at hsd_sig
        have hlcm := lcm_bound hn heq hM_6 hsd_sig
        have hgcd_le : Nat.gcd (5 ^ 2 * 31 ^ 4 * 11 ^ 2 * 13 ^ 4 * 17351 ^ 2 * 1063 ^ 6 * 21787 ^ 4 * 7) 1444136799817230793 ≤ 1 := by
          have hMv : 5 ^ 2 * 31 ^ 4 * 11 ^ 2 * 13 ^ 4 * 17351 ^ 2 * 1063 ^ 6 * 21787 ^ 4 * 7 = 54661550174488492942271302621404952405957849931827591403575 := by norm_num
          rw [hMv]; exact le_of_eq (by decide +kernel)
        have hlt_lcm : 1 * B < 5 ^ 2 * 31 ^ 4 * 11 ^ 2 * 13 ^ 4 * 17351 ^ 2 * 1063 ^ 6 * 21787 ^ 4 * 1444136799817230793 := by norm_num
        have h1_lcm : 5 ^ 2 * 31 ^ 4 * 11 ^ 2 * 13 ^ 4 * 17351 ^ 2 * 1063 ^ 6 * 21787 ^ 4 * 1444136799817230793 ≤ 1 * n := hlcm.trans (Nat.mul_le_mul_right n hgcd_le)
        have h2_lcm : 1 * n ≤ 1 * B := Nat.mul_le_mul_left 1 hB
        exact absurd (h1_lcm.trans h2_lcm) (not_le_of_gt hlt_lcm)
      have hpow_1063_tail : 1063 ^ 10 ∣ n := (prime_1063.pow_dvd_iff_le_factorization hn.ne').mpr hge_1063
      have hM_1 : 5 ^ 2 * 31 ^ 4 ∣ n := mul_dvd_n_coprime hpow_5_2 hpow_31_4 (by norm_num)
      have hM_2 : 5 ^ 2 * 31 ^ 4 * 11 ^ 2 ∣ n := mul_dvd_n_coprime hM_1 hpow_11 (by norm_num)
      have hM_3 : 5 ^ 2 * 31 ^ 4 * 11 ^ 2 * 13 ^ 4 ∣ n := mul_dvd_n_coprime hM_2 hpow_13 (by norm_num)
      have hM_4 : 5 ^ 2 * 31 ^ 4 * 11 ^ 2 * 13 ^ 4 * 17351 ^ 2 ∣ n := mul_dvd_n_coprime hM_3 hpow_17351_2 (by norm_num)
      have hM_5 : 5 ^ 2 * 31 ^ 4 * 11 ^ 2 * 13 ^ 4 * 17351 ^ 2 * 21787 ^ 4 ∣ n := mul_dvd_n_coprime hM_4 hpow_21787 (by norm_num)
      have hM_6 : 5 ^ 2 * 31 ^ 4 * 11 ^ 2 * 13 ^ 4 * 17351 ^ 2 * 21787 ^ 4 * 1063 ^ 10 ∣ n := mul_dvd_n_coprime hM_5 hpow_1063_tail (by norm_num)
      have hle_M := Nat.le_of_dvd hn hM_6
      have hgt_M : B < 5 ^ 2 * 31 ^ 4 * 11 ^ 2 * 13 ^ 4 * 17351 ^ 2 * 21787 ^ 4 * 1063 ^ 10 := by norm_num
      exact absurd (hle_M.trans hB) (not_le_of_gt hgt_M)
    have hsplit_17351_4 : n.factorization 17351 = 4 ∨ 6 ≤ n.factorization 17351 := even_cases_from hev_17351 hge_17351 (by decide)
    rcases hsplit_17351_4 with hf_17351 | hge_17351
    · have hpow_17351_4 : 17351 ^ 4 ∣ n := (prime_17351.pow_dvd_iff_le_factorization hn.ne').mpr hf_17351.ge
      have hsig_17351_4 : σ 1 (17351 ^ 4) = 90640662218523505 := sigma_pp_val prime_17351 (by norm_num)
      have h5_17 : 5 ∣ σ 1 (17351 ^ n.factorization 17351) := by rw [hf_17351, hsig_17351_4]; norm_num
      exact not_5_dvd_of_v5_1 hn heq hf_5 prime_17351 hd_17351 h5_31 hd_31 (by norm_num) h5_17
    have hsplit_17351_6 : n.factorization 17351 = 6 ∨ 8 ≤ n.factorization 17351 := even_cases_from hev_17351 hge_17351 (by decide)
    rcases hsplit_17351_6 with hf_17351 | hge_17351
    · have hpow_17351_6 : 17351 ^ 6 ∣ n := (prime_17351.pow_dvd_iff_le_factorization hn.ne').mpr hf_17351.ge
      have hsig_17351_6 : σ 1 (17351 ^ 6) = 27288024064295136768026857 := sigma_pp_val prime_17351 (by norm_num)
      have hev_11 : Even (n.factorization 11) := even_fac hn.ne' hs prime_11
      have hsp11 : n.factorization 11 = 2 ∨ n.factorization 11 = 4 ∨ 6 ≤ n.factorization 11 := by
        rcases even_cases_from hev_11 hge_11 (by decide) with h | h
        · exact Or.inl h
        · rcases even_cases_from hev_11 h (by decide) with h2 | h2
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr h2)
      rcases hsp11 with hf_11 | hf_11 | hge_11
      · have hsig_11_2 : σ 1 (11 ^ 2) = 133 := sigma_pp_val prime_11 (by norm_num)
        have hdvd_19 : 19 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_11 hd_11 prime_19 (by norm_num) (by rw [hf_11, hsig_11_2]; norm_num)
        have hge_19 : 4 ≤ n.factorization 19 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_19 (by norm_num) hdvd_19).1
        have hpow_19 : 19 ^ 4 ∣ n := (prime_19.pow_dvd_iff_le_factorization hn.ne').mpr hge_19
        have hM_1 : 5 ^ 2 * 31 ^ 4 ∣ n := mul_dvd_n_coprime hpow_5_2 hpow_31_4 (by norm_num)
        have hM_2 : 5 ^ 2 * 31 ^ 4 * 11 ^ 2 ∣ n := mul_dvd_n_coprime hM_1 hpow_11 (by norm_num)
        have hM_3 : 5 ^ 2 * 31 ^ 4 * 11 ^ 2 * 19 ^ 4 ∣ n := mul_dvd_n_coprime hM_2 hpow_19 (by norm_num)
        have hM_4 : 5 ^ 2 * 31 ^ 4 * 11 ^ 2 * 19 ^ 4 * 17351 ^ 6 ∣ n := mul_dvd_n_coprime hM_3 hpow_17351_6 (by norm_num)
        have hsd_sig : σ 1 (17351 ^ n.factorization 17351) ∣ σ 1 n := sigma_pp_dvd_of_mem hn.ne' prime_17351 hd_17351
        rw [hf_17351, hsig_17351_6] at hsd_sig
        have hlcm := lcm_bound hn heq hM_4 hsd_sig
        have hgcd_le : Nat.gcd (5 ^ 2 * 31 ^ 4 * 11 ^ 2 * 19 ^ 4 * 17351 ^ 6 * 7) 27288024064295136768026857 ≤ 1 := by
          have hMv : 5 ^ 2 * 31 ^ 4 * 11 ^ 2 * 19 ^ 4 * 17351 ^ 6 * 7 = 69539514917712347087668647864234572433175 := by norm_num
          rw [hMv]; exact le_of_eq (by decide +kernel)
        have hlt_lcm : 1 * B < 5 ^ 2 * 31 ^ 4 * 11 ^ 2 * 19 ^ 4 * 17351 ^ 6 * 27288024064295136768026857 := by norm_num
        have h1_lcm : 5 ^ 2 * 31 ^ 4 * 11 ^ 2 * 19 ^ 4 * 17351 ^ 6 * 27288024064295136768026857 ≤ 1 * n := hlcm.trans (Nat.mul_le_mul_right n hgcd_le)
        have h2_lcm : 1 * n ≤ 1 * B := Nat.mul_le_mul_left 1 hB
        exact absurd (h1_lcm.trans h2_lcm) (not_le_of_gt hlt_lcm)
      · have hsig_11_4 : σ 1 (11 ^ 4) = 16105 := sigma_pp_val prime_11 (by norm_num)
        have h5_11 : 5 ∣ σ 1 (11 ^ n.factorization 11) := by rw [hf_11, hsig_11_4]; norm_num
        exact not_5_dvd_of_v5_1 hn heq hf_5 prime_11 hd_11 h5_31 hd_31 (by norm_num) h5_11
      · have hpow_11_6 : 11 ^ 6 ∣ n := (prime_11.pow_dvd_iff_le_factorization hn.ne').mpr hge_11
        have hM_1 : 5 ^ 2 * 31 ^ 4 ∣ n := mul_dvd_n_coprime hpow_5_2 hpow_31_4 (by norm_num)
        have hM_2 : 5 ^ 2 * 31 ^ 4 * 11 ^ 6 ∣ n := mul_dvd_n_coprime hM_1 hpow_11_6 (by norm_num)
        have hM_3 : 5 ^ 2 * 31 ^ 4 * 11 ^ 6 * 17351 ^ 6 ∣ n := mul_dvd_n_coprime hM_2 hpow_17351_6 (by norm_num)
        have hsd_sig : σ 1 (17351 ^ n.factorization 17351) ∣ σ 1 n := sigma_pp_dvd_of_mem hn.ne' prime_17351 hd_17351
        rw [hf_17351, hsig_17351_6] at hsd_sig
        have hlcm := lcm_bound hn heq hM_3 hsd_sig
        have hgcd_le : Nat.gcd (5 ^ 2 * 31 ^ 4 * 11 ^ 6 * 17351 ^ 6 * 7) 27288024064295136768026857 ≤ 1 := by
          have hMv : 5 ^ 2 * 31 ^ 4 * 11 ^ 6 * 17351 ^ 6 * 7 = 7812463362851930799414957477154552029175 := by norm_num
          rw [hMv]; exact le_of_eq (by decide +kernel)
        have hlt_lcm : 1 * B < 5 ^ 2 * 31 ^ 4 * 11 ^ 6 * 17351 ^ 6 * 27288024064295136768026857 := by norm_num
        have h1_lcm : 5 ^ 2 * 31 ^ 4 * 11 ^ 6 * 17351 ^ 6 * 27288024064295136768026857 ≤ 1 * n := hlcm.trans (Nat.mul_le_mul_right n hgcd_le)
        have h2_lcm : 1 * n ≤ 1 * B := Nat.mul_le_mul_left 1 hB
        exact absurd (h1_lcm.trans h2_lcm) (not_le_of_gt hlt_lcm)
    have ht := tail_bound_p hn heq hd_5 h7n prime_17351 (by norm_num) hd_17351 hge_17351
    rw [show σ 1 (17351 ^ 8) = 8215256145617337913294351861264609 from sigma_pp_val prime_17351 (by norm_num)] at ht
    have hgt_t : 7 * B < 5 * 17351 ^ 8 * 8215256145617337913294351861264609 := by norm_num
    exact absurd (ht.trans (Nat.mul_le_mul_left 7 hB)) (not_le_of_gt hgt_t)
  have hsplit_31_6 : n.factorization 31 = 6 ∨ 10 ≤ n.factorization 31 := mod3_skip hev_31 hge_31 (by decide) hmod3_31
  rcases hsplit_31_6 with hf_31 | hge_31
  · have hpow_31_6 : 31 ^ 6 ∣ n := (prime_31.pow_dvd_iff_le_factorization hn.ne').mpr hf_31.ge
    have hsig_31_6 : σ 1 (31 ^ 6) = 917087137 := sigma_pp_val prime_31 (by norm_num)
    have hdvd_917087137 : 917087137 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_31 hd_31 prime_917087137 (by norm_num) (by rw [hf_31, hsig_31_6])
    have hge_917087137 : 4 ≤ n.factorization 917087137 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_917087137 (by norm_num) hdvd_917087137).1
    have hpow_917087137 : 917087137 ^ 4 ∣ n := (prime_917087137.pow_dvd_iff_le_factorization hn.ne').mpr hge_917087137
    have hd_917087137 : 917087137 ∣ n := hdvd_917087137
    have hev_917087137 : Even (n.factorization 917087137) := even_fac hn.ne' hs prime_917087137
    have hmod3_917087137 : (n.factorization 917087137 + 1) % 3 ≠ 0 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_917087137 (by norm_num) hd_917087137).2
    have hsplit_917087137_4 : n.factorization 917087137 = 4 ∨ 6 ≤ n.factorization 917087137 := even_cases_from hev_917087137 hge_917087137 (by decide)
    rcases hsplit_917087137_4 with hf_917087137 | hge_917087137
    · have hpow_917087137_4 : 917087137 ^ 4 ∣ n := (prime_917087137.pow_dvd_iff_le_factorization hn.ne').mpr hf_917087137.ge
      have hsig_917087137_4 : σ 1 (917087137 ^ 4) = 707363113097541065394066657400343621 := sigma_pp_val prime_917087137 (by norm_num)
      have hM_1 : 5 ^ 2 * 31 ^ 6 ∣ n := mul_dvd_n_coprime hpow_5_2 hpow_31_6 (by norm_num)
      have hM_2 : 5 ^ 2 * 31 ^ 6 * 917087137 ^ 4 ∣ n := mul_dvd_n_coprime hM_1 hpow_917087137_4 (by norm_num)
      have hsd_sig : σ 1 (917087137 ^ n.factorization 917087137) ∣ σ 1 n := sigma_pp_dvd_of_mem hn.ne' prime_917087137 hd_917087137
      rw [hf_917087137, hsig_917087137_4] at hsd_sig
      have hlcm := lcm_bound hn heq hM_2 hsd_sig
      have hgcd_le : Nat.gcd (5 ^ 2 * 31 ^ 6 * 917087137 ^ 4 * 7) 707363113097541065394066657400343621 ≤ 1 := by
        have hMv : 5 ^ 2 * 31 ^ 6 * 917087137 ^ 4 * 7 = 109862789048799860395368206096103877800976872175 := by norm_num
        rw [hMv]; exact le_of_eq (by decide +kernel)
      have hlt_lcm : 1 * B < 5 ^ 2 * 31 ^ 6 * 917087137 ^ 4 * 707363113097541065394066657400343621 := by norm_num
      have h1_lcm : 5 ^ 2 * 31 ^ 6 * 917087137 ^ 4 * 707363113097541065394066657400343621 ≤ 1 * n := hlcm.trans (Nat.mul_le_mul_right n hgcd_le)
      have h2_lcm : 1 * n ≤ 1 * B := Nat.mul_le_mul_left 1 hB
      exact absurd (h1_lcm.trans h2_lcm) (not_le_of_gt hlt_lcm)
    have hpow_917087137_tail : 917087137 ^ 6 ∣ n := (prime_917087137.pow_dvd_iff_le_factorization hn.ne').mpr hge_917087137
    have hM_1 : 5 ^ 2 * 31 ^ 6 ∣ n := mul_dvd_n_coprime hpow_5_2 hpow_31_6 (by norm_num)
    have hM_2 : 5 ^ 2 * 31 ^ 6 * 917087137 ^ 6 ∣ n := mul_dvd_n_coprime hM_1 hpow_917087137_tail (by norm_num)
    have hle_M := Nat.le_of_dvd hn hM_2
    have hgt_M : B < 5 ^ 2 * 31 ^ 6 * 917087137 ^ 6 := by norm_num
    exact absurd (hle_M.trans hB) (not_le_of_gt hgt_M)
  have hsplit_31_10 : n.factorization 31 = 10 ∨ 12 ≤ n.factorization 31 := even_cases_from hev_31 hge_31 (by decide)
  rcases hsplit_31_10 with hf_31 | hge_31
  · have hpow_31_10 : 31 ^ 10 ∣ n := (prime_31.pow_dvd_iff_le_factorization hn.ne').mpr hf_31.ge
    have hsig_31_10 : σ 1 (31 ^ 10) = 846949229880161 := sigma_pp_val prime_31 (by norm_num)
    have hdvd_23 : 23 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_31 hd_31 prime_23 (by norm_num) (by rw [hf_31, hsig_31_10]; norm_num)
    have hge_23 : 2 ≤ n.factorization 23 := two_le_fac hn.ne' hs prime_23 hdvd_23
    have hpow_23 : 23 ^ 2 ∣ n := (prime_23.pow_dvd_iff_le_factorization hn.ne').mpr hge_23
    have hdvd_397 : 397 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_31 hd_31 prime_397 (by norm_num) (by rw [hf_31, hsig_31_10]; norm_num)
    have hge_397 : 4 ≤ n.factorization 397 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_397 (by norm_num) hdvd_397).1
    have hpow_397 : 397 ^ 4 ∣ n := (prime_397.pow_dvd_iff_le_factorization hn.ne').mpr hge_397
    have hdvd_617 : 617 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_31 hd_31 prime_617 (by norm_num) (by rw [hf_31, hsig_31_10]; norm_num)
    have hge_617 : 2 ≤ n.factorization 617 := two_le_fac hn.ne' hs prime_617 hdvd_617
    have hpow_617 : 617 ^ 2 ∣ n := (prime_617.pow_dvd_iff_le_factorization hn.ne').mpr hge_617
    have hdvd_150332843 : 150332843 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_31 hd_31 prime_150332843 (by norm_num) (by rw [hf_31, hsig_31_10]; norm_num)
    have hge_150332843 : 2 ≤ n.factorization 150332843 := two_le_fac hn.ne' hs prime_150332843 hdvd_150332843
    have hpow_150332843 : 150332843 ^ 2 ∣ n := (prime_150332843.pow_dvd_iff_le_factorization hn.ne').mpr hge_150332843
    have hd_150332843 : 150332843 ∣ n := hdvd_150332843
    have hev_150332843 : Even (n.factorization 150332843) := even_fac hn.ne' hs prime_150332843
    have hsplit_150332843_2 : n.factorization 150332843 = 2 ∨ 4 ≤ n.factorization 150332843 := even_cases_from hev_150332843 hge_150332843 (by decide)
    rcases hsplit_150332843_2 with hf_150332843 | hge_150332843
    · have hpow_150332843_2 : 150332843 ^ 2 ∣ n := (prime_150332843.pow_dvd_iff_le_factorization hn.ne').mpr hf_150332843.ge
      have hsig_150332843_2 : σ 1 (150332843 ^ 2) = 22599963834795493 := sigma_pp_val prime_150332843 (by norm_num)
      have hM_1 : 5 ^ 2 * 31 ^ 10 ∣ n := mul_dvd_n_coprime hpow_5_2 hpow_31_10 (by norm_num)
      have hM_2 : 5 ^ 2 * 31 ^ 10 * 23 ^ 2 ∣ n := mul_dvd_n_coprime hM_1 hpow_23 (by norm_num)
      have hM_3 : 5 ^ 2 * 31 ^ 10 * 23 ^ 2 * 397 ^ 4 ∣ n := mul_dvd_n_coprime hM_2 hpow_397 (by norm_num)
      have hM_4 : 5 ^ 2 * 31 ^ 10 * 23 ^ 2 * 397 ^ 4 * 617 ^ 2 ∣ n := mul_dvd_n_coprime hM_3 hpow_617 (by norm_num)
      have hM_5 : 5 ^ 2 * 31 ^ 10 * 23 ^ 2 * 397 ^ 4 * 617 ^ 2 * 150332843 ^ 2 ∣ n := mul_dvd_n_coprime hM_4 hpow_150332843_2 (by norm_num)
      have hsd_sig : σ 1 (150332843 ^ n.factorization 150332843) ∣ σ 1 n := sigma_pp_dvd_of_mem hn.ne' prime_150332843 hd_150332843
      rw [hf_150332843, hsig_150332843_2] at hsd_sig
      have hlcm := lcm_bound hn heq hM_5 hsd_sig
      have hgcd_le : Nat.gcd (5 ^ 2 * 31 ^ 10 * 23 ^ 2 * 397 ^ 4 * 617 ^ 2 * 150332843 ^ 2 * 7) 22599963834795493 ≤ 1 := by
        have hMv : 5 ^ 2 * 31 ^ 10 * 23 ^ 2 * 397 ^ 4 * 617 ^ 2 * 150332843 ^ 2 * 7 = 16216262111902981881208970818904363313824364501965575 := by norm_num
        rw [hMv]; exact le_of_eq (by decide +kernel)
      have hlt_lcm : 1 * B < 5 ^ 2 * 31 ^ 10 * 23 ^ 2 * 397 ^ 4 * 617 ^ 2 * 150332843 ^ 2 * 22599963834795493 := by norm_num
      have h1_lcm : 5 ^ 2 * 31 ^ 10 * 23 ^ 2 * 397 ^ 4 * 617 ^ 2 * 150332843 ^ 2 * 22599963834795493 ≤ 1 * n := hlcm.trans (Nat.mul_le_mul_right n hgcd_le)
      have h2_lcm : 1 * n ≤ 1 * B := Nat.mul_le_mul_left 1 hB
      exact absurd (h1_lcm.trans h2_lcm) (not_le_of_gt hlt_lcm)
    have hpow_150332843_tail : 150332843 ^ 4 ∣ n := (prime_150332843.pow_dvd_iff_le_factorization hn.ne').mpr hge_150332843
    have hM_1 : 5 ^ 2 * 31 ^ 10 ∣ n := mul_dvd_n_coprime hpow_5_2 hpow_31_10 (by norm_num)
    have hM_2 : 5 ^ 2 * 31 ^ 10 * 23 ^ 2 ∣ n := mul_dvd_n_coprime hM_1 hpow_23 (by norm_num)
    have hM_3 : 5 ^ 2 * 31 ^ 10 * 23 ^ 2 * 397 ^ 4 ∣ n := mul_dvd_n_coprime hM_2 hpow_397 (by norm_num)
    have hM_4 : 5 ^ 2 * 31 ^ 10 * 23 ^ 2 * 397 ^ 4 * 617 ^ 2 ∣ n := mul_dvd_n_coprime hM_3 hpow_617 (by norm_num)
    have hM_5 : 5 ^ 2 * 31 ^ 10 * 23 ^ 2 * 397 ^ 4 * 617 ^ 2 * 150332843 ^ 4 ∣ n := mul_dvd_n_coprime hM_4 hpow_150332843_tail (by norm_num)
    have hle_M := Nat.le_of_dvd hn hM_5
    have hgt_M : B < 5 ^ 2 * 31 ^ 10 * 23 ^ 2 * 397 ^ 4 * 617 ^ 2 * 150332843 ^ 4 := by norm_num
    exact absurd (hle_M.trans hB) (not_le_of_gt hgt_M)
  have hsplit_31_12 : n.factorization 31 = 12 ∨ 16 ≤ n.factorization 31 := mod3_skip hev_31 hge_31 (by decide) hmod3_31
  rcases hsplit_31_12 with hf_31 | hge_31
  · have hpow_31_12 : 31 ^ 12 ∣ n := (prime_31.pow_dvd_iff_le_factorization hn.ne').mpr hf_31.ge
    have hsig_31_12 : σ 1 (31 ^ 12) = 813918209914834753 := sigma_pp_val prime_31 (by norm_num)
    have hdvd_42407 : 42407 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_31 hd_31 prime_42407 (by norm_num) (by rw [hf_31, hsig_31_12]; norm_num)
    have hge_42407 : 2 ≤ n.factorization 42407 := two_le_fac hn.ne' hs prime_42407 hdvd_42407
    have hpow_42407 : 42407 ^ 2 ∣ n := (prime_42407.pow_dvd_iff_le_factorization hn.ne').mpr hge_42407
    have hdvd_2426789 : 2426789 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_31 hd_31 prime_2426789 (by norm_num) (by rw [hf_31, hsig_31_12]; norm_num)
    have hge_2426789 : 2 ≤ n.factorization 2426789 := two_le_fac hn.ne' hs prime_2426789 hdvd_2426789
    have hpow_2426789 : 2426789 ^ 2 ∣ n := (prime_2426789.pow_dvd_iff_le_factorization hn.ne').mpr hge_2426789
    have hdvd_7908811 : 7908811 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_31 hd_31 prime_7908811 (by norm_num) (by rw [hf_31, hsig_31_12]; norm_num)
    have hge_7908811 : 4 ≤ n.factorization 7908811 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_7908811 (by norm_num) hdvd_7908811).1
    have hpow_7908811 : 7908811 ^ 4 ∣ n := (prime_7908811.pow_dvd_iff_le_factorization hn.ne').mpr hge_7908811
    have hM_1 : 5 ^ 2 * 31 ^ 12 ∣ n := mul_dvd_n_coprime hpow_5_2 hpow_31_12 (by norm_num)
    have hM_2 : 5 ^ 2 * 31 ^ 12 * 42407 ^ 2 ∣ n := mul_dvd_n_coprime hM_1 hpow_42407 (by norm_num)
    have hM_3 : 5 ^ 2 * 31 ^ 12 * 42407 ^ 2 * 2426789 ^ 2 ∣ n := mul_dvd_n_coprime hM_2 hpow_2426789 (by norm_num)
    have hM_4 : 5 ^ 2 * 31 ^ 12 * 42407 ^ 2 * 2426789 ^ 2 * 7908811 ^ 4 ∣ n := mul_dvd_n_coprime hM_3 hpow_7908811 (by norm_num)
    have hle_M := Nat.le_of_dvd hn hM_4
    have hgt_M : B < 5 ^ 2 * 31 ^ 12 * 42407 ^ 2 * 2426789 ^ 2 * 7908811 ^ 4 := by norm_num
    exact absurd (hle_M.trans hB) (not_le_of_gt hgt_M)
  have hsplit_31_16 : n.factorization 31 = 16 ∨ 18 ≤ n.factorization 31 := even_cases_from hev_31 hge_31 (by decide)
  rcases hsplit_31_16 with hf_31 | hge_31
  · have hpow_31_16 : 31 ^ 16 ∣ n := (prime_31.pow_dvd_iff_le_factorization hn.ne').mpr hf_31.ge
    have hsig_31_16 : σ 1 (31 ^ 16) = 751670559138758105956097 := sigma_pp_val prime_31 (by norm_num)
    have hdvd_751670559138758105956097 : 751670559138758105956097 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_31 hd_31 prime_751670559138758105956097 (by norm_num) (by rw [hf_31, hsig_31_16])
    have hge_751670559138758105956097 : 2 ≤ n.factorization 751670559138758105956097 := two_le_fac hn.ne' hs prime_751670559138758105956097 hdvd_751670559138758105956097
    have hpow_751670559138758105956097 : 751670559138758105956097 ^ 2 ∣ n := (prime_751670559138758105956097.pow_dvd_iff_le_factorization hn.ne').mpr hge_751670559138758105956097
    have hM_1 : 5 ^ 2 * 31 ^ 16 ∣ n := mul_dvd_n_coprime hpow_5_2 hpow_31_16 (by norm_num)
    have hM_2 : 5 ^ 2 * 31 ^ 16 * 751670559138758105956097 ^ 2 ∣ n := mul_dvd_n_coprime hM_1 hpow_751670559138758105956097 (by norm_num)
    have hle_M := Nat.le_of_dvd hn hM_2
    have hgt_M : B < 5 ^ 2 * 31 ^ 16 * 751670559138758105956097 ^ 2 := by norm_num
    exact absurd (hle_M.trans hB) (not_le_of_gt hgt_M)
  have hsplit_31_18 : n.factorization 31 = 18 ∨ 22 ≤ n.factorization 31 := mod3_skip hev_31 hge_31 (by decide) hmod3_31
  rcases hsplit_31_18 with hf_31 | hge_31
  · have hpow_31_18 : 31 ^ 18 ∣ n := (prime_31.pow_dvd_iff_le_factorization hn.ne').mpr hf_31.ge
    have hsig_31_18 : σ 1 (31 ^ 18) = 722355407332346539823809249 := sigma_pp_val prime_31 (by norm_num)
    have hdvd_571 : 571 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_31 hd_31 prime_571 (by norm_num) (by rw [hf_31, hsig_31_18]; norm_num)
    have hge_571 : 4 ≤ n.factorization 571 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_571 (by norm_num) hdvd_571).1
    have hpow_571 : 571 ^ 4 ∣ n := (prime_571.pow_dvd_iff_le_factorization hn.ne').mpr hge_571
    have hdvd_14251 : 14251 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_31 hd_31 prime_14251 (by norm_num) (by rw [hf_31, hsig_31_18]; norm_num)
    have hge_14251 : 4 ≤ n.factorization 14251 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_14251 (by norm_num) hdvd_14251).1
    have hpow_14251 : 14251 ^ 4 ∣ n := (prime_14251.pow_dvd_iff_le_factorization hn.ne').mpr hge_14251
    have hM_1 : 5 ^ 2 * 31 ^ 18 ∣ n := mul_dvd_n_coprime hpow_5_2 hpow_31_18 (by norm_num)
    have hM_2 : 5 ^ 2 * 31 ^ 18 * 571 ^ 4 ∣ n := mul_dvd_n_coprime hM_1 hpow_571 (by norm_num)
    have hM_3 : 5 ^ 2 * 31 ^ 18 * 571 ^ 4 * 14251 ^ 4 ∣ n := mul_dvd_n_coprime hM_2 hpow_14251 (by norm_num)
    have hsd_sig : σ 1 (31 ^ n.factorization 31) ∣ σ 1 n := sigma_pp_dvd_of_mem hn.ne' prime_31 hd_31
    rw [hf_31, hsig_31_18] at hsd_sig
    have hlcm := lcm_bound hn heq hM_3 hsd_sig
    have hgcd_le : Nat.gcd (5 ^ 2 * 31 ^ 18 * 571 ^ 4 * 14251 ^ 4 * 7) 722355407332346539823809249 ≤ 8137321 := by
      have hMv : 5 ^ 2 * 31 ^ 18 * 571 ^ 4 * 14251 ^ 4 * 7 = 536382167617832707528471880067016490601536118577156596175 := by norm_num
      rw [hMv]; exact le_of_eq (by decide +kernel)
    have hlt_lcm : 8137321 * B < 5 ^ 2 * 31 ^ 18 * 571 ^ 4 * 14251 ^ 4 * 722355407332346539823809249 := by norm_num
    have h1_lcm : 5 ^ 2 * 31 ^ 18 * 571 ^ 4 * 14251 ^ 4 * 722355407332346539823809249 ≤ 8137321 * n := hlcm.trans (Nat.mul_le_mul_right n hgcd_le)
    have h2_lcm : 8137321 * n ≤ 8137321 * B := Nat.mul_le_mul_left 8137321 hB
    exact absurd (h1_lcm.trans h2_lcm) (not_le_of_gt hlt_lcm)
  have ht := tail_bound_p hn heq hd_5 h7n prime_31 (by norm_num) hd_31 hge_31
  rw [show σ 1 (31 ^ 22) = 667110388134976008804624141476513 from sigma_pp_val prime_31 (by norm_num)] at ht
  have hgt_t : 7 * B < 5 * 31 ^ 22 * 667110388134976008804624141476513 := by norm_num
  exact absurd (ht.trans (Nat.mul_le_mul_left 7 hB)) (not_le_of_gt hgt_t)

private lemma case_e5_4 (n : ℕ) (hn : 0 < n) (hB : n ≤ B) (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n)
    (heq : 5 * σ 1 n = 7 * n) (hs : IsSquare n) (hnot3 : ¬ 3 ∣ σ 1 n)
    (hd_5 : 5 ∣ n) (h7n : ¬ 7 ∣ n) (hf_5 : n.factorization 5 = 4) : False := by
  have hpow_5_4 : 5 ^ 4 ∣ n := (prime_5.pow_dvd_iff_le_factorization hn.ne').mpr hf_5.ge
  have hsig_5_4 : σ 1 (5 ^ 4) = 781 := sigma_pp_val prime_5 (by norm_num)
  have hdvd_11 : 11 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_11 (by norm_num) (by rw [hf_5, hsig_5_4]; norm_num)
  have hge_11 : 2 ≤ n.factorization 11 := two_le_fac hn.ne' hs prime_11 hdvd_11
  have hpow_11 : 11 ^ 2 ∣ n := (prime_11.pow_dvd_iff_le_factorization hn.ne').mpr hge_11
  have hdvd_71 : 71 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_71 (by norm_num) (by rw [hf_5, hsig_5_4]; norm_num)
  have hge_71 : 2 ≤ n.factorization 71 := two_le_fac hn.ne' hs prime_71 hdvd_71
  have hpow_71 : 71 ^ 2 ∣ n := (prime_71.pow_dvd_iff_le_factorization hn.ne').mpr hge_71
  have hd_11 : 11 ∣ n := hdvd_11
  have hd_71 : 71 ∣ n := hdvd_71
  have hev_71 : Even (n.factorization 71) := even_fac hn.ne' hs prime_71
  have hsplit_71_2 : n.factorization 71 = 2 ∨ 4 ≤ n.factorization 71 := even_cases_from hev_71 hge_71 (by decide)
  rcases hsplit_71_2 with hf_71 | hge_71
  · have hpow_71_2 : 71 ^ 2 ∣ n := (prime_71.pow_dvd_iff_le_factorization hn.ne').mpr hf_71.ge
    have hsig_71_2 : σ 1 (71 ^ 2) = 5113 := sigma_pp_val prime_71 (by norm_num)
    have hdvd_5113 : 5113 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_71 hd_71 prime_5113 (by norm_num) (by rw [hf_71, hsig_71_2])
    have hge_5113 : 4 ≤ n.factorization 5113 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_5113 (by norm_num) hdvd_5113).1
    have hpow_5113 : 5113 ^ 4 ∣ n := (prime_5113.pow_dvd_iff_le_factorization hn.ne').mpr hge_5113
    have hd_5113 : 5113 ∣ n := hdvd_5113
    have hev_5113 : Even (n.factorization 5113) := even_fac hn.ne' hs prime_5113
    have hmod3_5113 : (n.factorization 5113 + 1) % 3 ≠ 0 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_5113 (by norm_num) hd_5113).2
    have hsplit_5113_4 : n.factorization 5113 = 4 ∨ 6 ≤ n.factorization 5113 := even_cases_from hev_5113 hge_5113 (by decide)
    rcases hsplit_5113_4 with hf_5113 | hge_5113
    · have hpow_5113_4 : 5113 ^ 4 ∣ n := (prime_5113.pow_dvd_iff_le_factorization hn.ne').mpr hf_5113.ge
      have hsig_5113_4 : σ 1 (5113 ^ 4) = 683578065113141 := sigma_pp_val prime_5113 (by norm_num)
      have hdvd_11 : 11 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5113 hd_5113 prime_11 (by norm_num) (by rw [hf_5113, hsig_5113_4]; norm_num)
      have hge_11 : 2 ≤ n.factorization 11 := two_le_fac hn.ne' hs prime_11 hdvd_11
      have hpow_11 : 11 ^ 2 ∣ n := (prime_11.pow_dvd_iff_le_factorization hn.ne').mpr hge_11
      have hdvd_4751 : 4751 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5113 hd_5113 prime_4751 (by norm_num) (by rw [hf_5113, hsig_5113_4]; norm_num)
      have hge_4751 : 2 ≤ n.factorization 4751 := two_le_fac hn.ne' hs prime_4751 hdvd_4751
      have hpow_4751 : 4751 ^ 2 ∣ n := (prime_4751.pow_dvd_iff_le_factorization hn.ne').mpr hge_4751
      have hdvd_13080080081 : 13080080081 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5113 hd_5113 prime_13080080081 (by norm_num) (by rw [hf_5113, hsig_5113_4]; norm_num)
      have hge_13080080081 : 2 ≤ n.factorization 13080080081 := two_le_fac hn.ne' hs prime_13080080081 hdvd_13080080081
      have hpow_13080080081 : 13080080081 ^ 2 ∣ n := (prime_13080080081.pow_dvd_iff_le_factorization hn.ne').mpr hge_13080080081
      have hd_13080080081 : 13080080081 ∣ n := hdvd_13080080081
      have hev_13080080081 : Even (n.factorization 13080080081) := even_fac hn.ne' hs prime_13080080081
      have hsplit_13080080081_2 : n.factorization 13080080081 = 2 ∨ 4 ≤ n.factorization 13080080081 := even_cases_from hev_13080080081 hge_13080080081 (by decide)
      rcases hsplit_13080080081_2 with hf_13080080081 | hge_13080080081
      · have hpow_13080080081_2 : 13080080081 ^ 2 ∣ n := (prime_13080080081.pow_dvd_iff_le_factorization hn.ne').mpr hf_13080080081.ge
        have hsig_13080080081_2 : σ 1 (13080080081 ^ 2) = 171088494938453046643 := sigma_pp_val prime_13080080081 (by norm_num)
        have hM_1 : 5 ^ 4 * 11 ^ 2 ∣ n := mul_dvd_n_coprime hpow_5_4 hpow_11 (by norm_num)
        have hM_2 : 5 ^ 4 * 11 ^ 2 * 71 ^ 2 ∣ n := mul_dvd_n_coprime hM_1 hpow_71_2 (by norm_num)
        have hM_3 : 5 ^ 4 * 11 ^ 2 * 71 ^ 2 * 5113 ^ 4 ∣ n := mul_dvd_n_coprime hM_2 hpow_5113_4 (by norm_num)
        have hM_4 : 5 ^ 4 * 11 ^ 2 * 71 ^ 2 * 5113 ^ 4 * 13080080081 ^ 2 ∣ n := mul_dvd_n_coprime hM_3 hpow_13080080081_2 (by norm_num)
        have hsd_sig : σ 1 (13080080081 ^ n.factorization 13080080081) ∣ σ 1 n := sigma_pp_dvd_of_mem hn.ne' prime_13080080081 hd_13080080081
        rw [hf_13080080081, hsig_13080080081_2] at hsd_sig
        have hlcm := lcm_bound hn heq hM_4 hsd_sig
        have hgcd_le : Nat.gcd (5 ^ 4 * 11 ^ 2 * 71 ^ 2 * 5113 ^ 4 * 13080080081 ^ 2 * 7) 171088494938453046643 ≤ 1 := by
          have hMv : 5 ^ 4 * 11 ^ 2 * 71 ^ 2 * 5113 ^ 4 * 13080080081 ^ 2 * 7 = 312035568762569998845652972635987664482979375 := by norm_num
          rw [hMv]; exact le_of_eq (by decide +kernel)
        have hlt_lcm : 1 * B < 5 ^ 4 * 11 ^ 2 * 71 ^ 2 * 5113 ^ 4 * 13080080081 ^ 2 * 171088494938453046643 := by norm_num
        have h1_lcm : 5 ^ 4 * 11 ^ 2 * 71 ^ 2 * 5113 ^ 4 * 13080080081 ^ 2 * 171088494938453046643 ≤ 1 * n := hlcm.trans (Nat.mul_le_mul_right n hgcd_le)
        have h2_lcm : 1 * n ≤ 1 * B := Nat.mul_le_mul_left 1 hB
        exact absurd (h1_lcm.trans h2_lcm) (not_le_of_gt hlt_lcm)
      have hpow_13080080081_tail : 13080080081 ^ 4 ∣ n := (prime_13080080081.pow_dvd_iff_le_factorization hn.ne').mpr hge_13080080081
      have hM_1 : 5 ^ 4 * 11 ^ 2 ∣ n := mul_dvd_n_coprime hpow_5_4 hpow_11 (by norm_num)
      have hM_2 : 5 ^ 4 * 11 ^ 2 * 71 ^ 2 ∣ n := mul_dvd_n_coprime hM_1 hpow_71_2 (by norm_num)
      have hM_3 : 5 ^ 4 * 11 ^ 2 * 71 ^ 2 * 5113 ^ 4 ∣ n := mul_dvd_n_coprime hM_2 hpow_5113_4 (by norm_num)
      have hM_4 : 5 ^ 4 * 11 ^ 2 * 71 ^ 2 * 5113 ^ 4 * 13080080081 ^ 4 ∣ n := mul_dvd_n_coprime hM_3 hpow_13080080081_tail (by norm_num)
      have hle_M := Nat.le_of_dvd hn hM_4
      have hgt_M : B < 5 ^ 4 * 11 ^ 2 * 71 ^ 2 * 5113 ^ 4 * 13080080081 ^ 4 := by norm_num
      exact absurd (hle_M.trans hB) (not_le_of_gt hgt_M)
    have hsplit_5113_6 : n.factorization 5113 = 6 ∨ 10 ≤ n.factorization 5113 := mod3_skip hev_5113 hge_5113 (by decide) hmod3_5113
    rcases hsplit_5113_6 with hf_5113 | hge_5113
    · have hpow_5113_6 : 5113 ^ 6 ∣ n := (prime_5113.pow_dvd_iff_le_factorization hn.ne').mpr hf_5113.ge
      have hsig_5113_6 : σ 1 (5113 ^ 6) = 17870623449719804032543 := sigma_pp_val prime_5113 (by norm_num)
      have hdvd_113 : 113 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5113 hd_5113 prime_113 (by norm_num) (by rw [hf_5113, hsig_5113_6]; norm_num)
      have hge_113 : 2 ≤ n.factorization 113 := two_le_fac hn.ne' hs prime_113 hdvd_113
      have hpow_113 : 113 ^ 2 ∣ n := (prime_113.pow_dvd_iff_le_factorization hn.ne').mpr hge_113
      have hdvd_14686393 : 14686393 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5113 hd_5113 prime_14686393 (by norm_num) (by rw [hf_5113, hsig_5113_6]; norm_num)
      have hge_14686393 : 4 ≤ n.factorization 14686393 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_14686393 (by norm_num) hdvd_14686393).1
      have hpow_14686393 : 14686393 ^ 4 ∣ n := (prime_14686393.pow_dvd_iff_le_factorization hn.ne').mpr hge_14686393
      have hdvd_10768274427527 : 10768274427527 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5113 hd_5113 prime_10768274427527 (by norm_num) (by rw [hf_5113, hsig_5113_6]; norm_num)
      have hge_10768274427527 : 2 ≤ n.factorization 10768274427527 := two_le_fac hn.ne' hs prime_10768274427527 hdvd_10768274427527
      have hpow_10768274427527 : 10768274427527 ^ 2 ∣ n := (prime_10768274427527.pow_dvd_iff_le_factorization hn.ne').mpr hge_10768274427527
      have hM_1 : 5 ^ 4 * 11 ^ 2 ∣ n := mul_dvd_n_coprime hpow_5_4 hpow_11 (by norm_num)
      have hM_2 : 5 ^ 4 * 11 ^ 2 * 71 ^ 2 ∣ n := mul_dvd_n_coprime hM_1 hpow_71_2 (by norm_num)
      have hM_3 : 5 ^ 4 * 11 ^ 2 * 71 ^ 2 * 5113 ^ 6 ∣ n := mul_dvd_n_coprime hM_2 hpow_5113_6 (by norm_num)
      have hM_4 : 5 ^ 4 * 11 ^ 2 * 71 ^ 2 * 5113 ^ 6 * 113 ^ 2 ∣ n := mul_dvd_n_coprime hM_3 hpow_113 (by norm_num)
      have hM_5 : 5 ^ 4 * 11 ^ 2 * 71 ^ 2 * 5113 ^ 6 * 113 ^ 2 * 14686393 ^ 4 ∣ n := mul_dvd_n_coprime hM_4 hpow_14686393 (by norm_num)
      have hM_6 : 5 ^ 4 * 11 ^ 2 * 71 ^ 2 * 5113 ^ 6 * 113 ^ 2 * 14686393 ^ 4 * 10768274427527 ^ 2 ∣ n := mul_dvd_n_coprime hM_5 hpow_10768274427527 (by norm_num)
      have hle_M := Nat.le_of_dvd hn hM_6
      have hgt_M : B < 5 ^ 4 * 11 ^ 2 * 71 ^ 2 * 5113 ^ 6 * 113 ^ 2 * 14686393 ^ 4 * 10768274427527 ^ 2 := by norm_num
      exact absurd (hle_M.trans hB) (not_le_of_gt hgt_M)
    have ht := tail_bound_p hn heq hd_5 h7n prime_5113 (by norm_num) hd_5113 hge_5113
    rw [show σ 1 (5113 ^ 10) = 12213577002745734783483605695979814803 from sigma_pp_val prime_5113 (by norm_num)] at ht
    have hgt_t : 7 * B < 5 * 5113 ^ 10 * 12213577002745734783483605695979814803 := by norm_num
    exact absurd (ht.trans (Nat.mul_le_mul_left 7 hB)) (not_le_of_gt hgt_t)
  have hsplit_71_4 : n.factorization 71 = 4 ∨ 6 ≤ n.factorization 71 := even_cases_from hev_71 hge_71 (by decide)
  rcases hsplit_71_4 with hf_71 | hge_71
  · have hpow_71_4 : 71 ^ 4 ∣ n := (prime_71.pow_dvd_iff_le_factorization hn.ne').mpr hf_71.ge
    have hsig_71_4 : σ 1 (71 ^ 4) = 25774705 := sigma_pp_val prime_71 (by norm_num)
    have hdvd_211 : 211 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_71 hd_71 prime_211 (by norm_num) (by rw [hf_71, hsig_71_4]; norm_num)
    have hge_211 : 4 ≤ n.factorization 211 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_211 (by norm_num) hdvd_211).1
    have hpow_211 : 211 ^ 4 ∣ n := (prime_211.pow_dvd_iff_le_factorization hn.ne').mpr hge_211
    have hdvd_2221 : 2221 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_71 hd_71 prime_2221 (by norm_num) (by rw [hf_71, hsig_71_4]; norm_num)
    have hge_2221 : 4 ≤ n.factorization 2221 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_2221 (by norm_num) hdvd_2221).1
    have hpow_2221 : 2221 ^ 4 ∣ n := (prime_2221.pow_dvd_iff_le_factorization hn.ne').mpr hge_2221
    have hd_211 : 211 ∣ n := hdvd_211
    have hev_211 : Even (n.factorization 211) := even_fac hn.ne' hs prime_211
    have hmod3_211 : (n.factorization 211 + 1) % 3 ≠ 0 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_211 (by norm_num) hd_211).2
    have hsplit_211_4 : n.factorization 211 = 4 ∨ 6 ≤ n.factorization 211 := even_cases_from hev_211 hge_211 (by decide)
    rcases hsplit_211_4 with hf_211 | hge_211
    · have hpow_211_4 : 211 ^ 4 ∣ n := (prime_211.pow_dvd_iff_le_factorization hn.ne').mpr hf_211.ge
      have hsig_211_4 : σ 1 (211 ^ 4) = 1991558105 := sigma_pp_val prime_211 (by norm_num)
      have hdvd_1361 : 1361 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_211 hd_211 prime_1361 (by norm_num) (by rw [hf_211, hsig_211_4]; norm_num)
      have hge_1361 : 2 ≤ n.factorization 1361 := two_le_fac hn.ne' hs prime_1361 hdvd_1361
      have hpow_1361 : 1361 ^ 2 ∣ n := (prime_1361.pow_dvd_iff_le_factorization hn.ne').mpr hge_1361
      have hdvd_292661 : 292661 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_211 hd_211 prime_292661 (by norm_num) (by rw [hf_211, hsig_211_4]; norm_num)
      have hge_292661 : 2 ≤ n.factorization 292661 := two_le_fac hn.ne' hs prime_292661 hdvd_292661
      have hpow_292661 : 292661 ^ 2 ∣ n := (prime_292661.pow_dvd_iff_le_factorization hn.ne').mpr hge_292661
      have hd_292661 : 292661 ∣ n := hdvd_292661
      have hev_292661 : Even (n.factorization 292661) := even_fac hn.ne' hs prime_292661
      have hsplit_292661_2 : n.factorization 292661 = 2 ∨ 4 ≤ n.factorization 292661 := even_cases_from hev_292661 hge_292661 (by decide)
      rcases hsplit_292661_2 with hf_292661 | hge_292661
      · have hpow_292661_2 : 292661 ^ 2 ∣ n := (prime_292661.pow_dvd_iff_le_factorization hn.ne').mpr hf_292661.ge
        have hsig_292661_2 : σ 1 (292661 ^ 2) = 85650753583 := sigma_pp_val prime_292661 (by norm_num)
        have hM_1 : 5 ^ 4 * 11 ^ 2 ∣ n := mul_dvd_n_coprime hpow_5_4 hpow_11 (by norm_num)
        have hM_2 : 5 ^ 4 * 11 ^ 2 * 71 ^ 4 ∣ n := mul_dvd_n_coprime hM_1 hpow_71_4 (by norm_num)
        have hM_3 : 5 ^ 4 * 11 ^ 2 * 71 ^ 4 * 211 ^ 4 ∣ n := mul_dvd_n_coprime hM_2 hpow_211_4 (by norm_num)
        have hM_4 : 5 ^ 4 * 11 ^ 2 * 71 ^ 4 * 211 ^ 4 * 2221 ^ 4 ∣ n := mul_dvd_n_coprime hM_3 hpow_2221 (by norm_num)
        have hM_5 : 5 ^ 4 * 11 ^ 2 * 71 ^ 4 * 211 ^ 4 * 2221 ^ 4 * 1361 ^ 2 ∣ n := mul_dvd_n_coprime hM_4 hpow_1361 (by norm_num)
        have hM_6 : 5 ^ 4 * 11 ^ 2 * 71 ^ 4 * 211 ^ 4 * 2221 ^ 4 * 1361 ^ 2 * 292661 ^ 2 ∣ n := mul_dvd_n_coprime hM_5 hpow_292661_2 (by norm_num)
        have hsd_sig : σ 1 (292661 ^ n.factorization 292661) ∣ σ 1 n := sigma_pp_dvd_of_mem hn.ne' prime_292661 hd_292661
        rw [hf_292661, hsig_292661_2] at hsd_sig
        have hlcm := lcm_bound hn heq hM_6 hsd_sig
        have hgcd_le : Nat.gcd (5 ^ 4 * 11 ^ 2 * 71 ^ 4 * 211 ^ 4 * 2221 ^ 4 * 1361 ^ 2 * 292661 ^ 2 * 7) 85650753583 ≤ 1 := by
          have hMv : 5 ^ 4 * 11 ^ 2 * 71 ^ 4 * 211 ^ 4 * 2221 ^ 4 * 1361 ^ 2 * 292661 ^ 2 * 7 = 102935892113804509652092803611961857311300913983954375 := by norm_num
          rw [hMv]; exact le_of_eq (by decide +kernel)
        have hlt_lcm : 1 * B < 5 ^ 4 * 11 ^ 2 * 71 ^ 4 * 211 ^ 4 * 2221 ^ 4 * 1361 ^ 2 * 292661 ^ 2 * 85650753583 := by norm_num
        have h1_lcm : 5 ^ 4 * 11 ^ 2 * 71 ^ 4 * 211 ^ 4 * 2221 ^ 4 * 1361 ^ 2 * 292661 ^ 2 * 85650753583 ≤ 1 * n := hlcm.trans (Nat.mul_le_mul_right n hgcd_le)
        have h2_lcm : 1 * n ≤ 1 * B := Nat.mul_le_mul_left 1 hB
        exact absurd (h1_lcm.trans h2_lcm) (not_le_of_gt hlt_lcm)
      have hpow_292661_tail : 292661 ^ 4 ∣ n := (prime_292661.pow_dvd_iff_le_factorization hn.ne').mpr hge_292661
      have hM_1 : 5 ^ 4 * 11 ^ 2 ∣ n := mul_dvd_n_coprime hpow_5_4 hpow_11 (by norm_num)
      have hM_2 : 5 ^ 4 * 11 ^ 2 * 71 ^ 4 ∣ n := mul_dvd_n_coprime hM_1 hpow_71_4 (by norm_num)
      have hM_3 : 5 ^ 4 * 11 ^ 2 * 71 ^ 4 * 211 ^ 4 ∣ n := mul_dvd_n_coprime hM_2 hpow_211_4 (by norm_num)
      have hM_4 : 5 ^ 4 * 11 ^ 2 * 71 ^ 4 * 211 ^ 4 * 2221 ^ 4 ∣ n := mul_dvd_n_coprime hM_3 hpow_2221 (by norm_num)
      have hM_5 : 5 ^ 4 * 11 ^ 2 * 71 ^ 4 * 211 ^ 4 * 2221 ^ 4 * 1361 ^ 2 ∣ n := mul_dvd_n_coprime hM_4 hpow_1361 (by norm_num)
      have hM_6 : 5 ^ 4 * 11 ^ 2 * 71 ^ 4 * 211 ^ 4 * 2221 ^ 4 * 1361 ^ 2 * 292661 ^ 4 ∣ n := mul_dvd_n_coprime hM_5 hpow_292661_tail (by norm_num)
      have hle_M := Nat.le_of_dvd hn hM_6
      have hgt_M : B < 5 ^ 4 * 11 ^ 2 * 71 ^ 4 * 211 ^ 4 * 2221 ^ 4 * 1361 ^ 2 * 292661 ^ 4 := by norm_num
      exact absurd (hle_M.trans hB) (not_le_of_gt hgt_M)
    have hsplit_211_6 : n.factorization 211 = 6 ∨ 10 ≤ n.factorization 211 := mod3_skip hev_211 hge_211 (by decide) hmod3_211
    rcases hsplit_211_6 with hf_211 | hge_211
    · have hpow_211_6 : 211 ^ 6 ∣ n := (prime_211.pow_dvd_iff_le_factorization hn.ne').mpr hf_211.ge
      have hsig_211_6 : σ 1 (211 ^ 6) = 88666158392917 := sigma_pp_val prime_211 (by norm_num)
      have hdvd_307189 : 307189 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_211 hd_211 prime_307189 (by norm_num) (by rw [hf_211, hsig_211_6]; norm_num)
      have hge_307189 : 4 ≤ n.factorization 307189 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_307189 (by norm_num) hdvd_307189).1
      have hpow_307189 : 307189 ^ 4 ∣ n := (prime_307189.pow_dvd_iff_le_factorization hn.ne').mpr hge_307189
      have hdvd_41233879 : 41233879 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_211 hd_211 prime_41233879 (by norm_num) (by rw [hf_211, hsig_211_6]; norm_num)
      have hge_41233879 : 4 ≤ n.factorization 41233879 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_41233879 (by norm_num) hdvd_41233879).1
      have hpow_41233879 : 41233879 ^ 4 ∣ n := (prime_41233879.pow_dvd_iff_le_factorization hn.ne').mpr hge_41233879
      have hM_1 : 5 ^ 4 * 11 ^ 2 ∣ n := mul_dvd_n_coprime hpow_5_4 hpow_11 (by norm_num)
      have hM_2 : 5 ^ 4 * 11 ^ 2 * 71 ^ 4 ∣ n := mul_dvd_n_coprime hM_1 hpow_71_4 (by norm_num)
      have hM_3 : 5 ^ 4 * 11 ^ 2 * 71 ^ 4 * 211 ^ 6 ∣ n := mul_dvd_n_coprime hM_2 hpow_211_6 (by norm_num)
      have hM_4 : 5 ^ 4 * 11 ^ 2 * 71 ^ 4 * 211 ^ 6 * 2221 ^ 4 ∣ n := mul_dvd_n_coprime hM_3 hpow_2221 (by norm_num)
      have hM_5 : 5 ^ 4 * 11 ^ 2 * 71 ^ 4 * 211 ^ 6 * 2221 ^ 4 * 307189 ^ 4 ∣ n := mul_dvd_n_coprime hM_4 hpow_307189 (by norm_num)
      have hM_6 : 5 ^ 4 * 11 ^ 2 * 71 ^ 4 * 211 ^ 6 * 2221 ^ 4 * 307189 ^ 4 * 41233879 ^ 4 ∣ n := mul_dvd_n_coprime hM_5 hpow_41233879 (by norm_num)
      have hle_M := Nat.le_of_dvd hn hM_6
      have hgt_M : B < 5 ^ 4 * 11 ^ 2 * 71 ^ 4 * 211 ^ 6 * 2221 ^ 4 * 307189 ^ 4 * 41233879 ^ 4 := by norm_num
      exact absurd (hle_M.trans hB) (not_le_of_gt hgt_M)
    have hsplit_211_10 : n.factorization 211 = 10 ∨ 12 ≤ n.factorization 211 := even_cases_from hev_211 hge_211 (by decide)
    rcases hsplit_211_10 with hf_211 | hge_211
    · have hpow_211_10 : 211 ^ 10 ∣ n := (prime_211.pow_dvd_iff_le_factorization hn.ne').mpr hf_211.ge
      have hsig_211_10 : σ 1 (211 ^ 10) = 175746916309386111838061 := sigma_pp_val prime_211 (by norm_num)
      have hM_1 : 5 ^ 4 * 11 ^ 2 ∣ n := mul_dvd_n_coprime hpow_5_4 hpow_11 (by norm_num)
      have hM_2 : 5 ^ 4 * 11 ^ 2 * 71 ^ 4 ∣ n := mul_dvd_n_coprime hM_1 hpow_71_4 (by norm_num)
      have hM_3 : 5 ^ 4 * 11 ^ 2 * 71 ^ 4 * 211 ^ 10 ∣ n := mul_dvd_n_coprime hM_2 hpow_211_10 (by norm_num)
      have hM_4 : 5 ^ 4 * 11 ^ 2 * 71 ^ 4 * 211 ^ 10 * 2221 ^ 4 ∣ n := mul_dvd_n_coprime hM_3 hpow_2221 (by norm_num)
      have hsd_sig : σ 1 (211 ^ n.factorization 211) ∣ σ 1 n := sigma_pp_dvd_of_mem hn.ne' prime_211 hd_211
      rw [hf_211, hsig_211_10] at hsd_sig
      have hlcm := lcm_bound hn heq hM_4 hsd_sig
      have hgcd_le : Nat.gcd (5 ^ 4 * 11 ^ 2 * 71 ^ 4 * 211 ^ 10 * 2221 ^ 4 * 7) 175746916309386111838061 ≤ 1 := by
        have hMv : 5 ^ 4 * 11 ^ 2 * 71 ^ 4 * 211 ^ 10 * 2221 ^ 4 * 7 = 57255288812846155849189886351934544717338086854375 := by norm_num
        rw [hMv]; exact le_of_eq (by decide +kernel)
      have hlt_lcm : 1 * B < 5 ^ 4 * 11 ^ 2 * 71 ^ 4 * 211 ^ 10 * 2221 ^ 4 * 175746916309386111838061 := by norm_num
      have h1_lcm : 5 ^ 4 * 11 ^ 2 * 71 ^ 4 * 211 ^ 10 * 2221 ^ 4 * 175746916309386111838061 ≤ 1 * n := hlcm.trans (Nat.mul_le_mul_right n hgcd_le)
      have h2_lcm : 1 * n ≤ 1 * B := Nat.mul_le_mul_left 1 hB
      exact absurd (h1_lcm.trans h2_lcm) (not_le_of_gt hlt_lcm)
    have hsplit_211_12 : n.factorization 211 = 12 ∨ 14 ≤ n.factorization 211 := even_cases_from hev_211 hge_211 (by decide)
    rcases hsplit_211_12 with hf_211 | hge_211
    · have hpow_211_12 : 211 ^ 12 ∣ n := (prime_211.pow_dvd_iff_le_factorization hn.ne').mpr hf_211.ge
      have hsig_211_12 : σ 1 (211 ^ 12) = 7824428461010179085142313993 := sigma_pp_val prime_211 (by norm_num)
      have hM_1 : 5 ^ 4 * 11 ^ 2 ∣ n := mul_dvd_n_coprime hpow_5_4 hpow_11 (by norm_num)
      have hM_2 : 5 ^ 4 * 11 ^ 2 * 71 ^ 4 ∣ n := mul_dvd_n_coprime hM_1 hpow_71_4 (by norm_num)
      have hM_3 : 5 ^ 4 * 11 ^ 2 * 71 ^ 4 * 211 ^ 12 ∣ n := mul_dvd_n_coprime hM_2 hpow_211_12 (by norm_num)
      have hM_4 : 5 ^ 4 * 11 ^ 2 * 71 ^ 4 * 211 ^ 12 * 2221 ^ 4 ∣ n := mul_dvd_n_coprime hM_3 hpow_2221 (by norm_num)
      have hsd_sig : σ 1 (211 ^ n.factorization 211) ∣ σ 1 n := sigma_pp_dvd_of_mem hn.ne' prime_211 hd_211
      rw [hf_211, hsig_211_12] at hsd_sig
      have hlcm := lcm_bound hn heq hM_4 hsd_sig
      have hgcd_le : Nat.gcd (5 ^ 4 * 11 ^ 2 * 71 ^ 4 * 211 ^ 12 * 2221 ^ 4 * 7) 7824428461010179085142313993 ≤ 1 := by
        have hMv : 5 ^ 4 * 11 ^ 2 * 71 ^ 4 * 211 ^ 12 * 2221 ^ 4 * 7 = 2549062713236723704561782930274477865360608964843629375 := by norm_num
        rw [hMv]; exact le_of_eq (by decide +kernel)
      have hlt_lcm : 1 * B < 5 ^ 4 * 11 ^ 2 * 71 ^ 4 * 211 ^ 12 * 2221 ^ 4 * 7824428461010179085142313993 := by norm_num
      have h1_lcm : 5 ^ 4 * 11 ^ 2 * 71 ^ 4 * 211 ^ 12 * 2221 ^ 4 * 7824428461010179085142313993 ≤ 1 * n := hlcm.trans (Nat.mul_le_mul_right n hgcd_le)
      have h2_lcm : 1 * n ≤ 1 * B := Nat.mul_le_mul_left 1 hB
      exact absurd (h1_lcm.trans h2_lcm) (not_le_of_gt hlt_lcm)
    have ht := tail_bound_p hn heq hd_5 h7n prime_211 (by norm_num) hd_211 hge_211
    rw [show σ 1 (211 ^ 14) = 348351379512634183049620961282565 from sigma_pp_val prime_211 (by norm_num)] at ht
    have hgt_t : 7 * B < 5 * 211 ^ 14 * 348351379512634183049620961282565 := by norm_num
    exact absurd (ht.trans (Nat.mul_le_mul_left 7 hB)) (not_le_of_gt hgt_t)
  have hsplit_71_6 : n.factorization 71 = 6 ∨ 8 ≤ n.factorization 71 := even_cases_from hev_71 hge_71 (by decide)
  rcases hsplit_71_6 with hf_71 | hge_71
  · have hpow_71_6 : 71 ^ 6 ∣ n := (prime_71.pow_dvd_iff_le_factorization hn.ne').mpr hf_71.ge
    have hsig_71_6 : σ 1 (71 ^ 6) = 129930287977 := sigma_pp_val prime_71 (by norm_num)
    have hdvd_883 : 883 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_71 hd_71 prime_883 (by norm_num) (by rw [hf_71, hsig_71_6]; norm_num)
    have hge_883 : 4 ≤ n.factorization 883 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_883 (by norm_num) hdvd_883).1
    have hpow_883 : 883 ^ 4 ∣ n := (prime_883.pow_dvd_iff_le_factorization hn.ne').mpr hge_883
    have hdvd_21020917 : 21020917 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_71 hd_71 prime_21020917 (by norm_num) (by rw [hf_71, hsig_71_6]; norm_num)
    have hge_21020917 : 4 ≤ n.factorization 21020917 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_21020917 (by norm_num) hdvd_21020917).1
    have hpow_21020917 : 21020917 ^ 4 ∣ n := (prime_21020917.pow_dvd_iff_le_factorization hn.ne').mpr hge_21020917
    have hd_883 : 883 ∣ n := hdvd_883
    have hev_883 : Even (n.factorization 883) := even_fac hn.ne' hs prime_883
    have hmod3_883 : (n.factorization 883 + 1) % 3 ≠ 0 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_883 (by norm_num) hd_883).2
    have hsplit_883_4 : n.factorization 883 = 4 ∨ 6 ≤ n.factorization 883 := even_cases_from hev_883 hge_883 (by decide)
    rcases hsplit_883_4 with hf_883 | hge_883
    · have hpow_883_4 : 883 ^ 4 ∣ n := (prime_883.pow_dvd_iff_le_factorization hn.ne').mpr hf_883.ge
      have hsig_883_4 : σ 1 (883 ^ 4) = 608604182681 := sigma_pp_val prime_883 (by norm_num)
      have hM_1 : 5 ^ 4 * 11 ^ 2 ∣ n := mul_dvd_n_coprime hpow_5_4 hpow_11 (by norm_num)
      have hM_2 : 5 ^ 4 * 11 ^ 2 * 71 ^ 6 ∣ n := mul_dvd_n_coprime hM_1 hpow_71_6 (by norm_num)
      have hM_3 : 5 ^ 4 * 11 ^ 2 * 71 ^ 6 * 883 ^ 4 ∣ n := mul_dvd_n_coprime hM_2 hpow_883_4 (by norm_num)
      have hM_4 : 5 ^ 4 * 11 ^ 2 * 71 ^ 6 * 883 ^ 4 * 21020917 ^ 4 ∣ n := mul_dvd_n_coprime hM_3 hpow_21020917 (by norm_num)
      have hsd_sig : σ 1 (883 ^ n.factorization 883) ∣ σ 1 n := sigma_pp_dvd_of_mem hn.ne' prime_883 hd_883
      rw [hf_883, hsig_883_4] at hsd_sig
      have hlcm := lcm_bound hn heq hM_4 hsd_sig
      have hgcd_le : Nat.gcd (5 ^ 4 * 11 ^ 2 * 71 ^ 6 * 883 ^ 4 * 21020917 ^ 4 * 7) 608604182681 ≤ 11 := by
        have hMv : 5 ^ 4 * 11 ^ 2 * 71 ^ 6 * 883 ^ 4 * 21020917 ^ 4 * 7 = 8049389891749123852001441023661627071616710898576486479375 := by norm_num
        rw [hMv]; exact le_of_eq (by decide +kernel)
      have hlt_lcm : 11 * B < 5 ^ 4 * 11 ^ 2 * 71 ^ 6 * 883 ^ 4 * 21020917 ^ 4 * 608604182681 := by norm_num
      have h1_lcm : 5 ^ 4 * 11 ^ 2 * 71 ^ 6 * 883 ^ 4 * 21020917 ^ 4 * 608604182681 ≤ 11 * n := hlcm.trans (Nat.mul_le_mul_right n hgcd_le)
      have h2_lcm : 11 * n ≤ 11 * B := Nat.mul_le_mul_left 11 hB
      exact absurd (h1_lcm.trans h2_lcm) (not_le_of_gt hlt_lcm)
    have hpow_883_tail : 883 ^ 6 ∣ n := (prime_883.pow_dvd_iff_le_factorization hn.ne').mpr hge_883
    have hM_1 : 5 ^ 4 * 11 ^ 2 ∣ n := mul_dvd_n_coprime hpow_5_4 hpow_11 (by norm_num)
    have hM_2 : 5 ^ 4 * 11 ^ 2 * 71 ^ 6 ∣ n := mul_dvd_n_coprime hM_1 hpow_71_6 (by norm_num)
    have hM_3 : 5 ^ 4 * 11 ^ 2 * 71 ^ 6 * 21020917 ^ 4 ∣ n := mul_dvd_n_coprime hM_2 hpow_21020917 (by norm_num)
    have hM_4 : 5 ^ 4 * 11 ^ 2 * 71 ^ 6 * 21020917 ^ 4 * 883 ^ 6 ∣ n := mul_dvd_n_coprime hM_3 hpow_883_tail (by norm_num)
    have hle_M := Nat.le_of_dvd hn hM_4
    have hgt_M : B < 5 ^ 4 * 11 ^ 2 * 71 ^ 6 * 21020917 ^ 4 * 883 ^ 6 := by norm_num
    exact absurd (hle_M.trans hB) (not_le_of_gt hgt_M)
  have hsplit_71_8 : n.factorization 71 = 8 ∨ 10 ≤ n.factorization 71 := even_cases_from hev_71 hge_71 (by decide)
  rcases hsplit_71_8 with hf_71 | hge_71
  · have hpow_71_8 : 71 ^ 8 ∣ n := (prime_71.pow_dvd_iff_le_factorization hn.ne').mpr hf_71.ge
    have hsig_71_8 : σ 1 (71 ^ 8) = 654978581692129 := sigma_pp_val prime_71 (by norm_num)
    have hdvd_37 : 37 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_71 hd_71 prime_37 (by norm_num) (by rw [hf_71, hsig_71_8]; norm_num)
    have hge_37 : 4 ≤ n.factorization 37 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_37 (by norm_num) hdvd_37).1
    have hpow_37 : 37 ^ 4 ∣ n := (prime_37.pow_dvd_iff_le_factorization hn.ne').mpr hge_37
    have hdvd_5113 : 5113 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_71 hd_71 prime_5113 (by norm_num) (by rw [hf_71, hsig_71_8]; norm_num)
    have hge_5113 : 4 ≤ n.factorization 5113 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_5113 (by norm_num) hdvd_5113).1
    have hpow_5113 : 5113 ^ 4 ∣ n := (prime_5113.pow_dvd_iff_le_factorization hn.ne').mpr hge_5113
    have hdvd_3462179509 : 3462179509 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_71 hd_71 prime_3462179509 (by norm_num) (by rw [hf_71, hsig_71_8]; norm_num)
    have hge_3462179509 : 4 ≤ n.factorization 3462179509 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_3462179509 (by norm_num) hdvd_3462179509).1
    have hpow_3462179509 : 3462179509 ^ 4 ∣ n := (prime_3462179509.pow_dvd_iff_le_factorization hn.ne').mpr hge_3462179509
    have hM_1 : 5 ^ 4 * 11 ^ 2 ∣ n := mul_dvd_n_coprime hpow_5_4 hpow_11 (by norm_num)
    have hM_2 : 5 ^ 4 * 11 ^ 2 * 71 ^ 8 ∣ n := mul_dvd_n_coprime hM_1 hpow_71_8 (by norm_num)
    have hM_3 : 5 ^ 4 * 11 ^ 2 * 71 ^ 8 * 37 ^ 4 ∣ n := mul_dvd_n_coprime hM_2 hpow_37 (by norm_num)
    have hM_4 : 5 ^ 4 * 11 ^ 2 * 71 ^ 8 * 37 ^ 4 * 5113 ^ 4 ∣ n := mul_dvd_n_coprime hM_3 hpow_5113 (by norm_num)
    have hM_5 : 5 ^ 4 * 11 ^ 2 * 71 ^ 8 * 37 ^ 4 * 5113 ^ 4 * 3462179509 ^ 4 ∣ n := mul_dvd_n_coprime hM_4 hpow_3462179509 (by norm_num)
    have hle_M := Nat.le_of_dvd hn hM_5
    have hgt_M : B < 5 ^ 4 * 11 ^ 2 * 71 ^ 8 * 37 ^ 4 * 5113 ^ 4 * 3462179509 ^ 4 := by norm_num
    exact absurd (hle_M.trans hB) (not_le_of_gt hgt_M)
  have hsplit_71_10 : n.factorization 71 = 10 ∨ 12 ≤ n.factorization 71 := even_cases_from hev_71 hge_71 (by decide)
  rcases hsplit_71_10 with hf_71 | hge_71
  · have hpow_71_10 : 71 ^ 10 ∣ n := (prime_71.pow_dvd_iff_le_factorization hn.ne').mpr hf_71.ge
    have hsig_71_10 : σ 1 (71 ^ 10) = 3301747030310022361 := sigma_pp_val prime_71 (by norm_num)
    have hdvd_143554218709131407 : 143554218709131407 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_71 hd_71 prime_143554218709131407 (by norm_num) (by rw [hf_71, hsig_71_10]; norm_num)
    have hge_143554218709131407 : 2 ≤ n.factorization 143554218709131407 := two_le_fac hn.ne' hs prime_143554218709131407 hdvd_143554218709131407
    have hpow_143554218709131407 : 143554218709131407 ^ 2 ∣ n := (prime_143554218709131407.pow_dvd_iff_le_factorization hn.ne').mpr hge_143554218709131407
    have hd_143554218709131407 : 143554218709131407 ∣ n := hdvd_143554218709131407
    have ht := tail_bound_p hn heq hd_5 h7n prime_143554218709131407 (by norm_num) hd_143554218709131407 hge_143554218709131407
    rw [show σ 1 (143554218709131407 ^ 2) = 20607813709189133828671023102931057 from sigma_pp_val prime_143554218709131407 (by norm_num)] at ht
    have hgt_t : 7 * B < 5 * 143554218709131407 ^ 2 * 20607813709189133828671023102931057 := by norm_num
    exact absurd (ht.trans (Nat.mul_le_mul_left 7 hB)) (not_le_of_gt hgt_t)
  have hsplit_71_12 : n.factorization 71 = 12 ∨ 14 ≤ n.factorization 71 := even_cases_from hev_71 hge_71 (by decide)
  rcases hsplit_71_12 with hf_71 | hge_71
  · have hpow_71_12 : 71 ^ 12 ∣ n := (prime_71.pow_dvd_iff_le_factorization hn.ne').mpr hf_71.ge
    have hsig_71_12 : σ 1 (71 ^ 12) = 16644106779792822721873 := sigma_pp_val prime_71 (by norm_num)
    have hdvd_3202878953 : 3202878953 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_71 hd_71 prime_3202878953 (by norm_num) (by rw [hf_71, hsig_71_12]; norm_num)
    have hge_3202878953 : 2 ≤ n.factorization 3202878953 := two_le_fac hn.ne' hs prime_3202878953 hdvd_3202878953
    have hpow_3202878953 : 3202878953 ^ 2 ∣ n := (prime_3202878953.pow_dvd_iff_le_factorization hn.ne').mpr hge_3202878953
    have hdvd_5196608121641 : 5196608121641 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_71 hd_71 prime_5196608121641 (by norm_num) (by rw [hf_71, hsig_71_12]; norm_num)
    have hge_5196608121641 : 2 ≤ n.factorization 5196608121641 := two_le_fac hn.ne' hs prime_5196608121641 hdvd_5196608121641
    have hpow_5196608121641 : 5196608121641 ^ 2 ∣ n := (prime_5196608121641.pow_dvd_iff_le_factorization hn.ne').mpr hge_5196608121641
    have hM_1 : 5 ^ 4 * 11 ^ 2 ∣ n := mul_dvd_n_coprime hpow_5_4 hpow_11 (by norm_num)
    have hM_2 : 5 ^ 4 * 11 ^ 2 * 71 ^ 12 ∣ n := mul_dvd_n_coprime hM_1 hpow_71_12 (by norm_num)
    have hM_3 : 5 ^ 4 * 11 ^ 2 * 71 ^ 12 * 3202878953 ^ 2 ∣ n := mul_dvd_n_coprime hM_2 hpow_3202878953 (by norm_num)
    have hM_4 : 5 ^ 4 * 11 ^ 2 * 71 ^ 12 * 3202878953 ^ 2 * 5196608121641 ^ 2 ∣ n := mul_dvd_n_coprime hM_3 hpow_5196608121641 (by norm_num)
    have hle_M := Nat.le_of_dvd hn hM_4
    have hgt_M : B < 5 ^ 4 * 11 ^ 2 * 71 ^ 12 * 3202878953 ^ 2 * 5196608121641 ^ 2 := by norm_num
    exact absurd (hle_M.trans hB) (not_le_of_gt hgt_M)
  have hsplit_71_14 : n.factorization 71 = 14 ∨ 16 ≤ n.factorization 71 := even_cases_from hev_71 hge_71 (by decide)
  rcases hsplit_71_14 with hf_71 | hge_71
  · have hpow_71_14 : 71 ^ 14 ∣ n := (prime_71.pow_dvd_iff_le_factorization hn.ne').mpr hf_71.ge
    have hsig_71_14 : σ 1 (71 ^ 14) = 83902942276935619340961865 := sigma_pp_val prime_71 (by norm_num)
    have hdvd_31 : 31 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_71 hd_71 prime_31 (by norm_num) (by rw [hf_71, hsig_71_14]; norm_num)
    have hge_31 : 4 ≤ n.factorization 31 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_31 (by norm_num) hdvd_31).1
    have hpow_31 : 31 ^ 4 ∣ n := (prime_31.pow_dvd_iff_le_factorization hn.ne').mpr hge_31
    have hdvd_211 : 211 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_71 hd_71 prime_211 (by norm_num) (by rw [hf_71, hsig_71_14]; norm_num)
    have hge_211 : 4 ≤ n.factorization 211 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_211 (by norm_num) hdvd_211).1
    have hpow_211 : 211 ^ 4 ∣ n := (prime_211.pow_dvd_iff_le_factorization hn.ne').mpr hge_211
    have hdvd_991 : 991 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_71 hd_71 prime_991 (by norm_num) (by rw [hf_71, hsig_71_14]; norm_num)
    have hge_991 : 4 ≤ n.factorization 991 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_991 (by norm_num) hdvd_991).1
    have hpow_991 : 991 ^ 4 ∣ n := (prime_991.pow_dvd_iff_le_factorization hn.ne').mpr hge_991
    have hdvd_2221 : 2221 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_71 hd_71 prime_2221 (by norm_num) (by rw [hf_71, hsig_71_14]; norm_num)
    have hge_2221 : 4 ≤ n.factorization 2221 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_2221 (by norm_num) hdvd_2221).1
    have hpow_2221 : 2221 ^ 4 ∣ n := (prime_2221.pow_dvd_iff_le_factorization hn.ne').mpr hge_2221
    have hdvd_5113 : 5113 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_71 hd_71 prime_5113 (by norm_num) (by rw [hf_71, hsig_71_14]; norm_num)
    have hge_5113 : 4 ≤ n.factorization 5113 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_5113 (by norm_num) hdvd_5113).1
    have hpow_5113 : 5113 ^ 4 ∣ n := (prime_5113.pow_dvd_iff_le_factorization hn.ne').mpr hge_5113
    have hM_1 : 5 ^ 4 * 11 ^ 2 ∣ n := mul_dvd_n_coprime hpow_5_4 hpow_11 (by norm_num)
    have hM_2 : 5 ^ 4 * 11 ^ 2 * 71 ^ 14 ∣ n := mul_dvd_n_coprime hM_1 hpow_71_14 (by norm_num)
    have hM_3 : 5 ^ 4 * 11 ^ 2 * 71 ^ 14 * 31 ^ 4 ∣ n := mul_dvd_n_coprime hM_2 hpow_31 (by norm_num)
    have hM_4 : 5 ^ 4 * 11 ^ 2 * 71 ^ 14 * 31 ^ 4 * 211 ^ 4 ∣ n := mul_dvd_n_coprime hM_3 hpow_211 (by norm_num)
    have hM_5 : 5 ^ 4 * 11 ^ 2 * 71 ^ 14 * 31 ^ 4 * 211 ^ 4 * 991 ^ 4 ∣ n := mul_dvd_n_coprime hM_4 hpow_991 (by norm_num)
    have hM_6 : 5 ^ 4 * 11 ^ 2 * 71 ^ 14 * 31 ^ 4 * 211 ^ 4 * 991 ^ 4 * 2221 ^ 4 ∣ n := mul_dvd_n_coprime hM_5 hpow_2221 (by norm_num)
    have hM_7 : 5 ^ 4 * 11 ^ 2 * 71 ^ 14 * 31 ^ 4 * 211 ^ 4 * 991 ^ 4 * 2221 ^ 4 * 5113 ^ 4 ∣ n := mul_dvd_n_coprime hM_6 hpow_5113 (by norm_num)
    have hsd_sig : σ 1 (71 ^ n.factorization 71) ∣ σ 1 n := sigma_pp_dvd_of_mem hn.ne' prime_71 hd_71
    rw [hf_71, hsig_71_14] at hsd_sig
    have hlcm := lcm_bound hn heq hM_7 hsd_sig
    have hgcd_le : Nat.gcd (5 ^ 4 * 11 ^ 2 * 71 ^ 14 * 31 ^ 4 * 211 ^ 4 * 991 ^ 4 * 2221 ^ 4 * 5113 ^ 4 * 7) 83902942276935619340961865 ≤ 4048599754015465 := by
      have hMv : 5 ^ 4 * 11 ^ 2 * 71 ^ 14 * 31 ^ 4 * 211 ^ 4 * 991 ^ 4 * 2221 ^ 4 * 5113 ^ 4 * 7 = 1285727489124724234272487337337524065271085565673007874382404532615431711382968962079375 := by norm_num
      rw [hMv]; exact le_of_eq (by decide +kernel)
    have hlt_lcm : 4048599754015465 * B < 5 ^ 4 * 11 ^ 2 * 71 ^ 14 * 31 ^ 4 * 211 ^ 4 * 991 ^ 4 * 2221 ^ 4 * 5113 ^ 4 * 83902942276935619340961865 := by norm_num
    have h1_lcm : 5 ^ 4 * 11 ^ 2 * 71 ^ 14 * 31 ^ 4 * 211 ^ 4 * 991 ^ 4 * 2221 ^ 4 * 5113 ^ 4 * 83902942276935619340961865 ≤ 4048599754015465 * n := hlcm.trans (Nat.mul_le_mul_right n hgcd_le)
    have h2_lcm : 4048599754015465 * n ≤ 4048599754015465 * B := Nat.mul_le_mul_left 4048599754015465 hB
    exact absurd (h1_lcm.trans h2_lcm) (not_le_of_gt hlt_lcm)
  have hsplit_71_16 : n.factorization 71 = 16 ∨ 18 ≤ n.factorization 71 := even_cases_from hev_71 hge_71 (by decide)
  rcases hsplit_71_16 with hf_71 | hge_71
  · have hpow_71_16 : 71 ^ 16 ∣ n := (prime_71.pow_dvd_iff_le_factorization hn.ne').mpr hf_71.ge
    have hsig_71_16 : σ 1 (71 ^ 16) = 422954732018032457097788761537 := sigma_pp_val prime_71 (by norm_num)
    have hdvd_239 : 239 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_71 hd_71 prime_239 (by norm_num) (by rw [hf_71, hsig_71_16]; norm_num)
    have hge_239 : 2 ≤ n.factorization 239 := two_le_fac hn.ne' hs prime_239 hdvd_239
    have hpow_239 : 239 ^ 2 ∣ n := (prime_239.pow_dvd_iff_le_factorization hn.ne').mpr hge_239
    have hdvd_3652120847 : 3652120847 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_71 hd_71 prime_3652120847 (by norm_num) (by rw [hf_71, hsig_71_16]; norm_num)
    have hge_3652120847 : 2 ≤ n.factorization 3652120847 := two_le_fac hn.ne' hs prime_3652120847 hdvd_3652120847
    have hpow_3652120847 : 3652120847 ^ 2 ∣ n := (prime_3652120847.pow_dvd_iff_le_factorization hn.ne').mpr hge_3652120847
    have hdvd_484563667343825089 : 484563667343825089 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_71 hd_71 prime_484563667343825089 (by norm_num) (by rw [hf_71, hsig_71_16]; norm_num)
    have hge_484563667343825089 : 4 ≤ n.factorization 484563667343825089 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_484563667343825089 (by norm_num) hdvd_484563667343825089).1
    have hpow_484563667343825089 : 484563667343825089 ^ 4 ∣ n := (prime_484563667343825089.pow_dvd_iff_le_factorization hn.ne').mpr hge_484563667343825089
    have hM_1 : 5 ^ 4 * 11 ^ 2 ∣ n := mul_dvd_n_coprime hpow_5_4 hpow_11 (by norm_num)
    have hM_2 : 5 ^ 4 * 11 ^ 2 * 71 ^ 16 ∣ n := mul_dvd_n_coprime hM_1 hpow_71_16 (by norm_num)
    have hM_3 : 5 ^ 4 * 11 ^ 2 * 71 ^ 16 * 239 ^ 2 ∣ n := mul_dvd_n_coprime hM_2 hpow_239 (by norm_num)
    have hM_4 : 5 ^ 4 * 11 ^ 2 * 71 ^ 16 * 239 ^ 2 * 3652120847 ^ 2 ∣ n := mul_dvd_n_coprime hM_3 hpow_3652120847 (by norm_num)
    have hM_5 : 5 ^ 4 * 11 ^ 2 * 71 ^ 16 * 239 ^ 2 * 3652120847 ^ 2 * 484563667343825089 ^ 4 ∣ n := mul_dvd_n_coprime hM_4 hpow_484563667343825089 (by norm_num)
    have hle_M := Nat.le_of_dvd hn hM_5
    have hgt_M : B < 5 ^ 4 * 11 ^ 2 * 71 ^ 16 * 239 ^ 2 * 3652120847 ^ 2 * 484563667343825089 ^ 4 := by norm_num
    exact absurd (hle_M.trans hB) (not_le_of_gt hgt_M)
  have ht := tail_bound_p hn heq hd_5 h7n prime_71 (by norm_num) hd_71 hge_71
  rw [show σ 1 (71 ^ 18) = 2132114804102901616229953146908089 from sigma_pp_val prime_71 (by norm_num)] at ht
  have hgt_t : 7 * B < 5 * 71 ^ 18 * 2132114804102901616229953146908089 := by norm_num
  exact absurd (ht.trans (Nat.mul_le_mul_left 7 hB)) (not_le_of_gt hgt_t)

private lemma case_e5_6 (n : ℕ) (hn : 0 < n) (hB : n ≤ B) (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n)
    (heq : 5 * σ 1 n = 7 * n) (hs : IsSquare n) (hnot3 : ¬ 3 ∣ σ 1 n)
    (hd_5 : 5 ∣ n) (h7n : ¬ 7 ∣ n) (hf_5 : n.factorization 5 = 6) : False := by
  have hpow_5_6 : 5 ^ 6 ∣ n := (prime_5.pow_dvd_iff_le_factorization hn.ne').mpr hf_5.ge
  have hsig_5_6 : σ 1 (5 ^ 6) = 19531 := sigma_pp_val prime_5 (by norm_num)
  have hdvd_19531 : 19531 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_19531 (by norm_num) (by rw [hf_5, hsig_5_6])
  have hge_19531 : 4 ≤ n.factorization 19531 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_19531 (by norm_num) hdvd_19531).1
  have hpow_19531 : 19531 ^ 4 ∣ n := (prime_19531.pow_dvd_iff_le_factorization hn.ne').mpr hge_19531
  have hd_19531 : 19531 ∣ n := hdvd_19531
  have hev_19531 : Even (n.factorization 19531) := even_fac hn.ne' hs prime_19531
  have hmod3_19531 : (n.factorization 19531 + 1) % 3 ≠ 0 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_19531 (by norm_num) hd_19531).2
  have hsplit_19531_4 : n.factorization 19531 = 4 ∨ 6 ≤ n.factorization 19531 := even_cases_from hev_19531 hge_19531 (by decide)
  rcases hsplit_19531_4 with hf_19531 | hge_19531
  · have hpow_19531_4 : 19531 ^ 4 ∣ n := (prime_19531.pow_dvd_iff_le_factorization hn.ne').mpr hf_19531.ge
    have hsig_19531_4 : σ 1 (19531 ^ 4) = 145519152522099305 := sigma_pp_val prime_19531 (by norm_num)
    have hdvd_191 : 191 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_19531 hd_19531 prime_191 (by norm_num) (by rw [hf_19531, hsig_19531_4]; norm_num)
    have hge_191 : 2 ≤ n.factorization 191 := two_le_fac hn.ne' hs prime_191 hdvd_191
    have hpow_191 : 191 ^ 2 ∣ n := (prime_191.pow_dvd_iff_le_factorization hn.ne').mpr hge_191
    have hdvd_4760281 : 4760281 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_19531 hd_19531 prime_4760281 (by norm_num) (by rw [hf_19531, hsig_19531_4]; norm_num)
    have hge_4760281 : 4 ≤ n.factorization 4760281 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_4760281 (by norm_num) hdvd_4760281).1
    have hpow_4760281 : 4760281 ^ 4 ∣ n := (prime_4760281.pow_dvd_iff_le_factorization hn.ne').mpr hge_4760281
    have hdvd_32009891 : 32009891 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_19531 hd_19531 prime_32009891 (by norm_num) (by rw [hf_19531, hsig_19531_4]; norm_num)
    have hge_32009891 : 2 ≤ n.factorization 32009891 := two_le_fac hn.ne' hs prime_32009891 hdvd_32009891
    have hpow_32009891 : 32009891 ^ 2 ∣ n := (prime_32009891.pow_dvd_iff_le_factorization hn.ne').mpr hge_32009891
    have hM_1 : 5 ^ 6 * 19531 ^ 4 ∣ n := mul_dvd_n_coprime hpow_5_6 hpow_19531_4 (by norm_num)
    have hM_2 : 5 ^ 6 * 19531 ^ 4 * 191 ^ 2 ∣ n := mul_dvd_n_coprime hM_1 hpow_191 (by norm_num)
    have hM_3 : 5 ^ 6 * 19531 ^ 4 * 191 ^ 2 * 4760281 ^ 4 ∣ n := mul_dvd_n_coprime hM_2 hpow_4760281 (by norm_num)
    have hM_4 : 5 ^ 6 * 19531 ^ 4 * 191 ^ 2 * 4760281 ^ 4 * 32009891 ^ 2 ∣ n := mul_dvd_n_coprime hM_3 hpow_32009891 (by norm_num)
    have hle_M := Nat.le_of_dvd hn hM_4
    have hgt_M : B < 5 ^ 6 * 19531 ^ 4 * 191 ^ 2 * 4760281 ^ 4 * 32009891 ^ 2 := by norm_num
    exact absurd (hle_M.trans hB) (not_le_of_gt hgt_M)
  have hsplit_19531_6 : n.factorization 19531 = 6 ∨ 10 ≤ n.factorization 19531 := mod3_skip hev_19531 hge_19531 (by decide) hmod3_19531
  rcases hsplit_19531_6 with hf_19531 | hge_19531
  · have hpow_19531_6 : 19531 ^ 6 ∣ n := (prime_19531.pow_dvd_iff_le_factorization hn.ne').mpr hf_19531.ge
    have hsig_19531_6 : σ 1 (19531 ^ 6) = 55509730245833052523446637 := sigma_pp_val prime_19531 (by norm_num)
    have hdvd_631 : 631 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_19531 hd_19531 prime_631 (by norm_num) (by rw [hf_19531, hsig_19531_6]; norm_num)
    have hge_631 : 4 ≤ n.factorization 631 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_631 (by norm_num) hdvd_631).1
    have hpow_631 : 631 ^ 4 ∣ n := (prime_631.pow_dvd_iff_le_factorization hn.ne').mpr hge_631
    have hdvd_12567292335484050831661 : 12567292335484050831661 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_19531 hd_19531 prime_12567292335484050831661 (by norm_num) (by rw [hf_19531, hsig_19531_6]; norm_num)
    have hge_12567292335484050831661 : 4 ≤ n.factorization 12567292335484050831661 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_12567292335484050831661 (by norm_num) hdvd_12567292335484050831661).1
    have hpow_12567292335484050831661 : 12567292335484050831661 ^ 4 ∣ n := (prime_12567292335484050831661.pow_dvd_iff_le_factorization hn.ne').mpr hge_12567292335484050831661
    have hM_1 : 5 ^ 6 * 19531 ^ 6 ∣ n := mul_dvd_n_coprime hpow_5_6 hpow_19531_6 (by norm_num)
    have hM_2 : 5 ^ 6 * 19531 ^ 6 * 631 ^ 4 ∣ n := mul_dvd_n_coprime hM_1 hpow_631 (by norm_num)
    have hM_3 : 5 ^ 6 * 19531 ^ 6 * 631 ^ 4 * 12567292335484050831661 ^ 4 ∣ n := mul_dvd_n_coprime hM_2 hpow_12567292335484050831661 (by norm_num)
    have hle_M := Nat.le_of_dvd hn hM_3
    have hgt_M : B < 5 ^ 6 * 19531 ^ 6 * 631 ^ 4 * 12567292335484050831661 ^ 4 := by norm_num
    exact absurd (hle_M.trans hB) (not_le_of_gt hgt_M)
  have ht := tail_bound_p hn heq hd_5 h7n prime_19531 (by norm_num) hd_19531 hge_19531
  rw [show σ 1 (19531 ^ 10) = 8077315317090293020613028845818544336752661 from sigma_pp_val prime_19531 (by norm_num)] at ht
  have hgt_t : 7 * B < 5 * 19531 ^ 10 * 8077315317090293020613028845818544336752661 := by norm_num
  exact absurd (ht.trans (Nat.mul_le_mul_left 7 hB)) (not_le_of_gt hgt_t)

private lemma case_e5_8 (n : ℕ) (hn : 0 < n) (hB : n ≤ B) (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n)
    (heq : 5 * σ 1 n = 7 * n) (hs : IsSquare n) (hnot3 : ¬ 3 ∣ σ 1 n)
    (hd_5 : 5 ∣ n) (h7n : ¬ 7 ∣ n) (hf_5 : n.factorization 5 = 8) : False := by
  have hpow_5_8 : 5 ^ 8 ∣ n := (prime_5.pow_dvd_iff_le_factorization hn.ne').mpr hf_5.ge
  have hsig_5_8 : σ 1 (5 ^ 8) = 488281 := sigma_pp_val prime_5 (by norm_num)
  have hdvd_19 : 19 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_19 (by norm_num) (by rw [hf_5, hsig_5_8]; norm_num)
  have hge_19 : 4 ≤ n.factorization 19 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_19 (by norm_num) hdvd_19).1
  have hpow_19 : 19 ^ 4 ∣ n := (prime_19.pow_dvd_iff_le_factorization hn.ne').mpr hge_19
  have hdvd_31 : 31 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_31 (by norm_num) (by rw [hf_5, hsig_5_8]; norm_num)
  have hge_31 : 4 ≤ n.factorization 31 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_31 (by norm_num) hdvd_31).1
  have hpow_31 : 31 ^ 4 ∣ n := (prime_31.pow_dvd_iff_le_factorization hn.ne').mpr hge_31
  have hdvd_829 : 829 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_829 (by norm_num) (by rw [hf_5, hsig_5_8]; norm_num)
  have hge_829 : 4 ≤ n.factorization 829 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_829 (by norm_num) hdvd_829).1
  have hpow_829 : 829 ^ 4 ∣ n := (prime_829.pow_dvd_iff_le_factorization hn.ne').mpr hge_829
  have hd_829 : 829 ∣ n := hdvd_829
  have hev_829 : Even (n.factorization 829) := even_fac hn.ne' hs prime_829
  have hmod3_829 : (n.factorization 829 + 1) % 3 ≠ 0 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_829 (by norm_num) hd_829).2
  have hsplit_829_4 : n.factorization 829 = 4 ∨ 6 ≤ n.factorization 829 := even_cases_from hev_829 hge_829 (by decide)
  rcases hsplit_829_4 with hf_829 | hge_829
  · have hpow_829_4 : 829 ^ 4 ∣ n := (prime_829.pow_dvd_iff_le_factorization hn.ne').mpr hf_829.ge
    have hsig_829_4 : σ 1 (829 ^ 4) = 472870602941 := sigma_pp_val prime_829 (by norm_num)
    have hdvd_11 : 11 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_829 hd_829 prime_11 (by norm_num) (by rw [hf_829, hsig_829_4]; norm_num)
    have hge_11 : 2 ≤ n.factorization 11 := two_le_fac hn.ne' hs prime_11 hdvd_11
    have hpow_11 : 11 ^ 2 ∣ n := (prime_11.pow_dvd_iff_le_factorization hn.ne').mpr hge_11
    have hdvd_461 : 461 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_829 hd_829 prime_461 (by norm_num) (by rw [hf_829, hsig_829_4]; norm_num)
    have hge_461 : 2 ≤ n.factorization 461 := two_le_fac hn.ne' hs prime_461 hdvd_461
    have hpow_461 : 461 ^ 2 ∣ n := (prime_461.pow_dvd_iff_le_factorization hn.ne').mpr hge_461
    have hdvd_93249971 : 93249971 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_829 hd_829 prime_93249971 (by norm_num) (by rw [hf_829, hsig_829_4]; norm_num)
    have hge_93249971 : 2 ≤ n.factorization 93249971 := two_le_fac hn.ne' hs prime_93249971 hdvd_93249971
    have hpow_93249971 : 93249971 ^ 2 ∣ n := (prime_93249971.pow_dvd_iff_le_factorization hn.ne').mpr hge_93249971
    have hd_93249971 : 93249971 ∣ n := hdvd_93249971
    have hev_93249971 : Even (n.factorization 93249971) := even_fac hn.ne' hs prime_93249971
    have hsplit_93249971_2 : n.factorization 93249971 = 2 ∨ 4 ≤ n.factorization 93249971 := even_cases_from hev_93249971 hge_93249971 (by decide)
    rcases hsplit_93249971_2 with hf_93249971 | hge_93249971
    · have hpow_93249971_2 : 93249971 ^ 2 ∣ n := (prime_93249971.pow_dvd_iff_le_factorization hn.ne').mpr hf_93249971.ge
      have hsig_93249971_2 : σ 1 (93249971 ^ 2) = 8695557184750813 := sigma_pp_val prime_93249971 (by norm_num)
      have hM_1 : 5 ^ 8 * 19 ^ 4 ∣ n := mul_dvd_n_coprime hpow_5_8 hpow_19 (by norm_num)
      have hM_2 : 5 ^ 8 * 19 ^ 4 * 31 ^ 4 ∣ n := mul_dvd_n_coprime hM_1 hpow_31 (by norm_num)
      have hM_3 : 5 ^ 8 * 19 ^ 4 * 31 ^ 4 * 829 ^ 4 ∣ n := mul_dvd_n_coprime hM_2 hpow_829_4 (by norm_num)
      have hM_4 : 5 ^ 8 * 19 ^ 4 * 31 ^ 4 * 829 ^ 4 * 11 ^ 2 ∣ n := mul_dvd_n_coprime hM_3 hpow_11 (by norm_num)
      have hM_5 : 5 ^ 8 * 19 ^ 4 * 31 ^ 4 * 829 ^ 4 * 11 ^ 2 * 461 ^ 2 ∣ n := mul_dvd_n_coprime hM_4 hpow_461 (by norm_num)
      have hM_6 : 5 ^ 8 * 19 ^ 4 * 31 ^ 4 * 829 ^ 4 * 11 ^ 2 * 461 ^ 2 * 93249971 ^ 2 ∣ n := mul_dvd_n_coprime hM_5 hpow_93249971_2 (by norm_num)
      have hsd_sig : σ 1 (93249971 ^ n.factorization 93249971) ∣ σ 1 n := sigma_pp_dvd_of_mem hn.ne' prime_93249971 hd_93249971
      rw [hf_93249971, hsig_93249971_2] at hsd_sig
      have hlcm := lcm_bound hn heq hM_6 hsd_sig
      have hgcd_le : Nat.gcd (5 ^ 8 * 19 ^ 4 * 31 ^ 4 * 829 ^ 4 * 11 ^ 2 * 461 ^ 2 * 93249971 ^ 2 * 7) 8695557184750813 ≤ 1 := by
        have hMv : 5 ^ 8 * 19 ^ 4 * 31 ^ 4 * 829 ^ 4 * 11 ^ 2 * 461 ^ 2 * 93249971 ^ 2 * 7 = 34755377337406219336459647567942074947187778987109375 := by norm_num
        rw [hMv]; exact le_of_eq (by decide +kernel)
      have hlt_lcm : 1 * B < 5 ^ 8 * 19 ^ 4 * 31 ^ 4 * 829 ^ 4 * 11 ^ 2 * 461 ^ 2 * 93249971 ^ 2 * 8695557184750813 := by norm_num
      have h1_lcm : 5 ^ 8 * 19 ^ 4 * 31 ^ 4 * 829 ^ 4 * 11 ^ 2 * 461 ^ 2 * 93249971 ^ 2 * 8695557184750813 ≤ 1 * n := hlcm.trans (Nat.mul_le_mul_right n hgcd_le)
      have h2_lcm : 1 * n ≤ 1 * B := Nat.mul_le_mul_left 1 hB
      exact absurd (h1_lcm.trans h2_lcm) (not_le_of_gt hlt_lcm)
    have hpow_93249971_tail : 93249971 ^ 4 ∣ n := (prime_93249971.pow_dvd_iff_le_factorization hn.ne').mpr hge_93249971
    have hM_1 : 5 ^ 8 * 19 ^ 4 ∣ n := mul_dvd_n_coprime hpow_5_8 hpow_19 (by norm_num)
    have hM_2 : 5 ^ 8 * 19 ^ 4 * 31 ^ 4 ∣ n := mul_dvd_n_coprime hM_1 hpow_31 (by norm_num)
    have hM_3 : 5 ^ 8 * 19 ^ 4 * 31 ^ 4 * 829 ^ 4 ∣ n := mul_dvd_n_coprime hM_2 hpow_829_4 (by norm_num)
    have hM_4 : 5 ^ 8 * 19 ^ 4 * 31 ^ 4 * 829 ^ 4 * 11 ^ 2 ∣ n := mul_dvd_n_coprime hM_3 hpow_11 (by norm_num)
    have hM_5 : 5 ^ 8 * 19 ^ 4 * 31 ^ 4 * 829 ^ 4 * 11 ^ 2 * 461 ^ 2 ∣ n := mul_dvd_n_coprime hM_4 hpow_461 (by norm_num)
    have hM_6 : 5 ^ 8 * 19 ^ 4 * 31 ^ 4 * 829 ^ 4 * 11 ^ 2 * 461 ^ 2 * 93249971 ^ 4 ∣ n := mul_dvd_n_coprime hM_5 hpow_93249971_tail (by norm_num)
    have hle_M := Nat.le_of_dvd hn hM_6
    have hgt_M : B < 5 ^ 8 * 19 ^ 4 * 31 ^ 4 * 829 ^ 4 * 11 ^ 2 * 461 ^ 2 * 93249971 ^ 4 := by norm_num
    exact absurd (hle_M.trans hB) (not_le_of_gt hgt_M)
  have hsplit_829_6 : n.factorization 829 = 6 ∨ 10 ≤ n.factorization 829 := mod3_skip hev_829 hge_829 (by decide) hmod3_829
  rcases hsplit_829_6 with hf_829 | hge_829
  · have hpow_829_6 : 829 ^ 6 ∣ n := (prime_829.pow_dvd_iff_le_factorization hn.ne').mpr hf_829.ge
    have hsig_829_6 : σ 1 (829 ^ 6) = 324976066035776611 := sigma_pp_val prime_829 (by norm_num)
    have hdvd_71 : 71 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_829 hd_829 prime_71 (by norm_num) (by rw [hf_829, hsig_829_6]; norm_num)
    have hge_71 : 2 ≤ n.factorization 71 := two_le_fac hn.ne' hs prime_71 hdvd_71
    have hpow_71 : 71 ^ 2 ∣ n := (prime_71.pow_dvd_iff_le_factorization hn.ne').mpr hge_71
    have hdvd_31149623 : 31149623 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_829 hd_829 prime_31149623 (by norm_num) (by rw [hf_829, hsig_829_6]; norm_num)
    have hge_31149623 : 2 ≤ n.factorization 31149623 := two_le_fac hn.ne' hs prime_31149623 hdvd_31149623
    have hpow_31149623 : 31149623 ^ 2 ∣ n := (prime_31149623.pow_dvd_iff_le_factorization hn.ne').mpr hge_31149623
    have hdvd_146940067 : 146940067 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_829 hd_829 prime_146940067 (by norm_num) (by rw [hf_829, hsig_829_6]; norm_num)
    have hge_146940067 : 4 ≤ n.factorization 146940067 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_146940067 (by norm_num) hdvd_146940067).1
    have hpow_146940067 : 146940067 ^ 4 ∣ n := (prime_146940067.pow_dvd_iff_le_factorization hn.ne').mpr hge_146940067
    have hM_1 : 5 ^ 8 * 19 ^ 4 ∣ n := mul_dvd_n_coprime hpow_5_8 hpow_19 (by norm_num)
    have hM_2 : 5 ^ 8 * 19 ^ 4 * 31 ^ 4 ∣ n := mul_dvd_n_coprime hM_1 hpow_31 (by norm_num)
    have hM_3 : 5 ^ 8 * 19 ^ 4 * 31 ^ 4 * 829 ^ 6 ∣ n := mul_dvd_n_coprime hM_2 hpow_829_6 (by norm_num)
    have hM_4 : 5 ^ 8 * 19 ^ 4 * 31 ^ 4 * 829 ^ 6 * 71 ^ 2 ∣ n := mul_dvd_n_coprime hM_3 hpow_71 (by norm_num)
    have hM_5 : 5 ^ 8 * 19 ^ 4 * 31 ^ 4 * 829 ^ 6 * 71 ^ 2 * 31149623 ^ 2 ∣ n := mul_dvd_n_coprime hM_4 hpow_31149623 (by norm_num)
    have hM_6 : 5 ^ 8 * 19 ^ 4 * 31 ^ 4 * 829 ^ 6 * 71 ^ 2 * 31149623 ^ 2 * 146940067 ^ 4 ∣ n := mul_dvd_n_coprime hM_5 hpow_146940067 (by norm_num)
    have hle_M := Nat.le_of_dvd hn hM_6
    have hgt_M : B < 5 ^ 8 * 19 ^ 4 * 31 ^ 4 * 829 ^ 6 * 71 ^ 2 * 31149623 ^ 2 * 146940067 ^ 4 := by norm_num
    exact absurd (hle_M.trans hB) (not_le_of_gt hgt_M)
  have hsplit_829_10 : n.factorization 829 = 10 ∨ 12 ≤ n.factorization 829 := even_cases_from hev_829 hge_829 (by decide)
  rcases hsplit_829_10 with hf_829 | hge_829
  · have hpow_829_10 : 829 ^ 10 ∣ n := (prime_829.pow_dvd_iff_le_factorization hn.ne').mpr hf_829.ge
    have hsig_829_10 : σ 1 (829 ^ 10) = 153486258410425033593877628351 := sigma_pp_val prime_829 (by norm_num)
    have hM_1 : 5 ^ 8 * 19 ^ 4 ∣ n := mul_dvd_n_coprime hpow_5_8 hpow_19 (by norm_num)
    have hM_2 : 5 ^ 8 * 19 ^ 4 * 31 ^ 4 ∣ n := mul_dvd_n_coprime hM_1 hpow_31 (by norm_num)
    have hM_3 : 5 ^ 8 * 19 ^ 4 * 31 ^ 4 * 829 ^ 10 ∣ n := mul_dvd_n_coprime hM_2 hpow_829_10 (by norm_num)
    have hsd_sig : σ 1 (829 ^ n.factorization 829) ∣ σ 1 n := sigma_pp_dvd_of_mem hn.ne' prime_829 hd_829
    rw [hf_829, hsig_829_10] at hsd_sig
    have hlcm := lcm_bound hn heq hM_3 hsd_sig
    have hgcd_le : Nat.gcd (5 ^ 8 * 19 ^ 4 * 31 ^ 4 * 829 ^ 10 * 7) 153486258410425033593877628351 ≤ 1 := by
      have hMv : 5 ^ 8 * 19 ^ 4 * 31 ^ 4 * 829 ^ 10 * 7 = 50450393660652895319829358947285249344955859375 := by norm_num
      rw [hMv]; exact le_of_eq (by decide +kernel)
    have hlt_lcm : 1 * B < 5 ^ 8 * 19 ^ 4 * 31 ^ 4 * 829 ^ 10 * 153486258410425033593877628351 := by norm_num
    have h1_lcm : 5 ^ 8 * 19 ^ 4 * 31 ^ 4 * 829 ^ 10 * 153486258410425033593877628351 ≤ 1 * n := hlcm.trans (Nat.mul_le_mul_right n hgcd_le)
    have h2_lcm : 1 * n ≤ 1 * B := Nat.mul_le_mul_left 1 hB
    exact absurd (h1_lcm.trans h2_lcm) (not_le_of_gt hlt_lcm)
  have ht := tail_bound_p hn heq hd_5 h7n prime_829 (by norm_num) hd_829 hge_829
  rw [show σ 1 (829 ^ 12) = 105482049716238910512090055185570421 from sigma_pp_val prime_829 (by norm_num)] at ht
  have hgt_t : 7 * B < 5 * 829 ^ 12 * 105482049716238910512090055185570421 := by norm_num
  exact absurd (ht.trans (Nat.mul_le_mul_left 7 hB)) (not_le_of_gt hgt_t)

private lemma case_e5_10 (n : ℕ) (hn : 0 < n) (hB : n ≤ B) (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n)
    (heq : 5 * σ 1 n = 7 * n) (hs : IsSquare n) (hnot3 : ¬ 3 ∣ σ 1 n)
    (hd_5 : 5 ∣ n) (h7n : ¬ 7 ∣ n) (hf_5 : n.factorization 5 = 10) : False := by
  have hpow_5_10 : 5 ^ 10 ∣ n := (prime_5.pow_dvd_iff_le_factorization hn.ne').mpr hf_5.ge
  have hsig_5_10 : σ 1 (5 ^ 10) = 12207031 := sigma_pp_val prime_5 (by norm_num)
  have hdvd_12207031 : 12207031 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_12207031 (by norm_num) (by rw [hf_5, hsig_5_10])
  have hge_12207031 : 4 ≤ n.factorization 12207031 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_12207031 (by norm_num) hdvd_12207031).1
  have hpow_12207031 : 12207031 ^ 4 ∣ n := (prime_12207031.pow_dvd_iff_le_factorization hn.ne').mpr hge_12207031
  have hd_12207031 : 12207031 ∣ n := hdvd_12207031
  have hev_12207031 : Even (n.factorization 12207031) := even_fac hn.ne' hs prime_12207031
  have hmod3_12207031 : (n.factorization 12207031 + 1) % 3 ≠ 0 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_12207031 (by norm_num) hd_12207031).2
  have hsplit_12207031_4 : n.factorization 12207031 = 4 ∨ 6 ≤ n.factorization 12207031 := even_cases_from hev_12207031 hge_12207031 (by decide)
  rcases hsplit_12207031_4 with hf_12207031 | hge_12207031
  · have hpow_12207031_4 : 12207031 ^ 4 ∣ n := (prime_12207031.pow_dvd_iff_le_factorization hn.ne').mpr hf_12207031.ge
    have hsig_12207031_4 : σ 1 (12207031 ^ 4) = 22204460492503223940737724305 := sigma_pp_val prime_12207031 (by norm_num)
    have hM_1 : 5 ^ 10 * 12207031 ^ 4 ∣ n := mul_dvd_n_coprime hpow_5_10 hpow_12207031_4 (by norm_num)
    have hsd_sig : σ 1 (12207031 ^ n.factorization 12207031) ∣ σ 1 n := sigma_pp_dvd_of_mem hn.ne' prime_12207031 hd_12207031
    rw [hf_12207031, hsig_12207031_4] at hsd_sig
    have hlcm := lcm_bound hn heq hM_1 hsd_sig
    have hgcd_le : Nat.gcd (5 ^ 10 * 12207031 ^ 4 * 7) 22204460492503223940737724305 ≤ 5 := by
      have hMv : 5 ^ 10 * 12207031 ^ 4 * 7 = 1517882917134731269470596686005859375 := by norm_num
      rw [hMv]; exact le_of_eq (by decide +kernel)
    have hlt_lcm : 5 * B < 5 ^ 10 * 12207031 ^ 4 * 22204460492503223940737724305 := by norm_num
    have h1_lcm : 5 ^ 10 * 12207031 ^ 4 * 22204460492503223940737724305 ≤ 5 * n := hlcm.trans (Nat.mul_le_mul_right n hgcd_le)
    have h2_lcm : 5 * n ≤ 5 * B := Nat.mul_le_mul_left 5 hB
    exact absurd (h1_lcm.trans h2_lcm) (not_le_of_gt hlt_lcm)
  have ht := tail_bound_p hn heq hd_5 h7n prime_12207031 (by norm_num) hd_12207031 hge_12207031
  rw [show σ 1 (12207031 ^ 6) = 3308722314686854404364737547517870560634137 from sigma_pp_val prime_12207031 (by norm_num)] at ht
  have hgt_t : 7 * B < 5 * 12207031 ^ 6 * 3308722314686854404364737547517870560634137 := by norm_num
  exact absurd (ht.trans (Nat.mul_le_mul_left 7 hB)) (not_le_of_gt hgt_t)

private lemma case_e5_12 (n : ℕ) (hn : 0 < n) (hB : n ≤ B) (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n)
    (heq : 5 * σ 1 n = 7 * n) (hs : IsSquare n) (hnot3 : ¬ 3 ∣ σ 1 n)
    (hd_5 : 5 ∣ n) (h7n : ¬ 7 ∣ n) (hf_5 : n.factorization 5 = 12) : False := by
  have hsig_5_12 : σ 1 (5 ^ 12) = 305175781 := sigma_pp_val prime_5 (by norm_num)
  have hdvd_305175781 : 305175781 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_305175781 (by norm_num) (by rw [hf_5, hsig_5_12])
  have hge_305175781 : 4 ≤ n.factorization 305175781 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_305175781 (by norm_num) hdvd_305175781).1
  have hpow_305175781 : 305175781 ^ 4 ∣ n := (prime_305175781.pow_dvd_iff_le_factorization hn.ne').mpr hge_305175781
  have hd_305175781 : 305175781 ∣ n := hdvd_305175781
  have ht := tail_bound_p hn heq hd_5 h7n prime_305175781 (by norm_num) hd_305175781 hge_305175781
  rw [show σ 1 (305175781 ^ 4) = 8673617379884035530267283511161805 from sigma_pp_val prime_305175781 (by norm_num)] at ht
  have hgt_t : 7 * B < 5 * 305175781 ^ 4 * 8673617379884035530267283511161805 := by norm_num
  exact absurd (ht.trans (Nat.mul_le_mul_left 7 hB)) (not_le_of_gt hgt_t)

private lemma case_e5_14 (n : ℕ) (hn : 0 < n) (hB : n ≤ B) (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n)
    (heq : 5 * σ 1 n = 7 * n) (hs : IsSquare n) (hnot3 : ¬ 3 ∣ σ 1 n)
    (hd_5 : 5 ∣ n) (h7n : ¬ 7 ∣ n) (hf_5 : n.factorization 5 = 14) : False := by
  have hpow_5_14 : 5 ^ 14 ∣ n := (prime_5.pow_dvd_iff_le_factorization hn.ne').mpr hf_5.ge
  have hsig_5_14 : σ 1 (5 ^ 14) = 7629394531 := sigma_pp_val prime_5 (by norm_num)
  have hdvd_11 : 11 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_11 (by norm_num) (by rw [hf_5, hsig_5_14]; norm_num)
  have hge_11 : 2 ≤ n.factorization 11 := two_le_fac hn.ne' hs prime_11 hdvd_11
  have hpow_11 : 11 ^ 2 ∣ n := (prime_11.pow_dvd_iff_le_factorization hn.ne').mpr hge_11
  have hdvd_31 : 31 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_31 (by norm_num) (by rw [hf_5, hsig_5_14]; norm_num)
  have hge_31 : 4 ≤ n.factorization 31 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_31 (by norm_num) hdvd_31).1
  have hpow_31 : 31 ^ 4 ∣ n := (prime_31.pow_dvd_iff_le_factorization hn.ne').mpr hge_31
  have hdvd_71 : 71 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_71 (by norm_num) (by rw [hf_5, hsig_5_14]; norm_num)
  have hge_71 : 2 ≤ n.factorization 71 := two_le_fac hn.ne' hs prime_71 hdvd_71
  have hpow_71 : 71 ^ 2 ∣ n := (prime_71.pow_dvd_iff_le_factorization hn.ne').mpr hge_71
  have hdvd_181 : 181 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_181 (by norm_num) (by rw [hf_5, hsig_5_14]; norm_num)
  have hge_181 : 4 ≤ n.factorization 181 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_181 (by norm_num) hdvd_181).1
  have hpow_181 : 181 ^ 4 ∣ n := (prime_181.pow_dvd_iff_le_factorization hn.ne').mpr hge_181
  have hdvd_1741 : 1741 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_1741 (by norm_num) (by rw [hf_5, hsig_5_14]; norm_num)
  have hge_1741 : 4 ≤ n.factorization 1741 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_1741 (by norm_num) hdvd_1741).1
  have hpow_1741 : 1741 ^ 4 ∣ n := (prime_1741.pow_dvd_iff_le_factorization hn.ne').mpr hge_1741
  have hd_1741 : 1741 ∣ n := hdvd_1741
  have hev_1741 : Even (n.factorization 1741) := even_fac hn.ne' hs prime_1741
  have hmod3_1741 : (n.factorization 1741 + 1) % 3 ≠ 0 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_1741 (by norm_num) hd_1741).2
  have hsplit_1741_4 : n.factorization 1741 = 4 ∨ 6 ≤ n.factorization 1741 := even_cases_from hev_1741 hge_1741 (by decide)
  rcases hsplit_1741_4 with hf_1741 | hge_1741
  · have hpow_1741_4 : 1741 ^ 4 ∣ n := (prime_1741.pow_dvd_iff_le_factorization hn.ne').mpr hf_1741.ge
    have hsig_1741_4 : σ 1 (1741 ^ 4) = 9192732173405 := sigma_pp_val prime_1741 (by norm_num)
    have hdvd_167140584971 : 167140584971 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_1741 hd_1741 prime_167140584971 (by norm_num) (by rw [hf_1741, hsig_1741_4]; norm_num)
    have hge_167140584971 : 2 ≤ n.factorization 167140584971 := two_le_fac hn.ne' hs prime_167140584971 hdvd_167140584971
    have hpow_167140584971 : 167140584971 ^ 2 ∣ n := (prime_167140584971.pow_dvd_iff_le_factorization hn.ne').mpr hge_167140584971
    have hM_1 : 5 ^ 14 * 11 ^ 2 ∣ n := mul_dvd_n_coprime hpow_5_14 hpow_11 (by norm_num)
    have hM_2 : 5 ^ 14 * 11 ^ 2 * 31 ^ 4 ∣ n := mul_dvd_n_coprime hM_1 hpow_31 (by norm_num)
    have hM_3 : 5 ^ 14 * 11 ^ 2 * 31 ^ 4 * 71 ^ 2 ∣ n := mul_dvd_n_coprime hM_2 hpow_71 (by norm_num)
    have hM_4 : 5 ^ 14 * 11 ^ 2 * 31 ^ 4 * 71 ^ 2 * 181 ^ 4 ∣ n := mul_dvd_n_coprime hM_3 hpow_181 (by norm_num)
    have hM_5 : 5 ^ 14 * 11 ^ 2 * 31 ^ 4 * 71 ^ 2 * 181 ^ 4 * 1741 ^ 4 ∣ n := mul_dvd_n_coprime hM_4 hpow_1741_4 (by norm_num)
    have hM_6 : 5 ^ 14 * 11 ^ 2 * 31 ^ 4 * 71 ^ 2 * 181 ^ 4 * 1741 ^ 4 * 167140584971 ^ 2 ∣ n := mul_dvd_n_coprime hM_5 hpow_167140584971 (by norm_num)
    have hle_M := Nat.le_of_dvd hn hM_6
    have hgt_M : B < 5 ^ 14 * 11 ^ 2 * 31 ^ 4 * 71 ^ 2 * 181 ^ 4 * 1741 ^ 4 * 167140584971 ^ 2 := by norm_num
    exact absurd (hle_M.trans hB) (not_le_of_gt hgt_M)
  have hsplit_1741_6 : n.factorization 1741 = 6 ∨ 10 ≤ n.factorization 1741 := mod3_skip hev_1741 hge_1741 (by decide) hmod3_1741
  rcases hsplit_1741_6 with hf_1741 | hge_1741
  · have hpow_1741_6 : 1741 ^ 6 ∣ n := (prime_1741.pow_dvd_iff_le_factorization hn.ne').mpr hf_1741.ge
    have hsig_1741_6 : σ 1 (1741 ^ 6) = 27863915828896602547 := sigma_pp_val prime_1741 (by norm_num)
    have hM_1 : 5 ^ 14 * 11 ^ 2 ∣ n := mul_dvd_n_coprime hpow_5_14 hpow_11 (by norm_num)
    have hM_2 : 5 ^ 14 * 11 ^ 2 * 31 ^ 4 ∣ n := mul_dvd_n_coprime hM_1 hpow_31 (by norm_num)
    have hM_3 : 5 ^ 14 * 11 ^ 2 * 31 ^ 4 * 71 ^ 2 ∣ n := mul_dvd_n_coprime hM_2 hpow_71 (by norm_num)
    have hM_4 : 5 ^ 14 * 11 ^ 2 * 31 ^ 4 * 71 ^ 2 * 181 ^ 4 ∣ n := mul_dvd_n_coprime hM_3 hpow_181 (by norm_num)
    have hM_5 : 5 ^ 14 * 11 ^ 2 * 31 ^ 4 * 71 ^ 2 * 181 ^ 4 * 1741 ^ 6 ∣ n := mul_dvd_n_coprime hM_4 hpow_1741_6 (by norm_num)
    have hsd_sig : σ 1 (1741 ^ n.factorization 1741) ∣ σ 1 n := sigma_pp_dvd_of_mem hn.ne' prime_1741 hd_1741
    rw [hf_1741, hsig_1741_6] at hsd_sig
    have hlcm := lcm_bound hn heq hM_5 hsd_sig
    have hgcd_le : Nat.gcd (5 ^ 14 * 11 ^ 2 * 31 ^ 4 * 71 ^ 2 * 181 ^ 4 * 1741 ^ 6 * 7) 27863915828896602547 ≤ 71 := by
      have hMv : 5 ^ 14 * 11 ^ 2 * 31 ^ 4 * 71 ^ 2 * 181 ^ 4 * 1741 ^ 6 * 7 = 719339435867395313836693064532280089019085693359375 := by norm_num
      rw [hMv]; exact le_of_eq (by decide +kernel)
    have hlt_lcm : 71 * B < 5 ^ 14 * 11 ^ 2 * 31 ^ 4 * 71 ^ 2 * 181 ^ 4 * 1741 ^ 6 * 27863915828896602547 := by norm_num
    have h1_lcm : 5 ^ 14 * 11 ^ 2 * 31 ^ 4 * 71 ^ 2 * 181 ^ 4 * 1741 ^ 6 * 27863915828896602547 ≤ 71 * n := hlcm.trans (Nat.mul_le_mul_right n hgcd_le)
    have h2_lcm : 71 * n ≤ 71 * B := Nat.mul_le_mul_left 71 hB
    exact absurd (h1_lcm.trans h2_lcm) (not_le_of_gt hlt_lcm)
  have ht := tail_bound_p hn heq hd_5 h7n prime_1741 (by norm_num) hd_1741 hge_1741
  rw [show σ 1 (1741 ^ 10) = 255998390005849048852761389489711 from sigma_pp_val prime_1741 (by norm_num)] at ht
  have hgt_t : 7 * B < 5 * 1741 ^ 10 * 255998390005849048852761389489711 := by norm_num
  exact absurd (ht.trans (Nat.mul_le_mul_left 7 hB)) (not_le_of_gt hgt_t)

private lemma case_e5_16 (n : ℕ) (hn : 0 < n) (hB : n ≤ B) (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n)
    (heq : 5 * σ 1 n = 7 * n) (hs : IsSquare n) (hnot3 : ¬ 3 ∣ σ 1 n)
    (hd_5 : 5 ∣ n) (h7n : ¬ 7 ∣ n) (hf_5 : n.factorization 5 = 16) : False := by
  have hsig_5_16 : σ 1 (5 ^ 16) = 190734863281 := sigma_pp_val prime_5 (by norm_num)
  have hdvd_466344409 : 466344409 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_466344409 (by norm_num) (by rw [hf_5, hsig_5_16]; norm_num)
  have hge_466344409 : 4 ≤ n.factorization 466344409 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_466344409 (by norm_num) hdvd_466344409).1
  have hpow_466344409 : 466344409 ^ 4 ∣ n := (prime_466344409.pow_dvd_iff_le_factorization hn.ne').mpr hge_466344409
  have hd_466344409 : 466344409 ∣ n := hdvd_466344409
  have ht := tail_bound_p hn heq hd_5 h7n prime_466344409 (by norm_num) hd_466344409 hge_466344409
  rw [show σ 1 (466344409 ^ 4) = 47296292520890087074775827289550581 from sigma_pp_val prime_466344409 (by norm_num)] at ht
  have hgt_t : 7 * B < 5 * 466344409 ^ 4 * 47296292520890087074775827289550581 := by norm_num
  exact absurd (ht.trans (Nat.mul_le_mul_left 7 hB)) (not_le_of_gt hgt_t)

private lemma case_e5_18 (n : ℕ) (hn : 0 < n) (hB : n ≤ B) (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n)
    (heq : 5 * σ 1 n = 7 * n) (hs : IsSquare n) (hnot3 : ¬ 3 ∣ σ 1 n)
    (hd_5 : 5 ∣ n) (h7n : ¬ 7 ∣ n) (hf_5 : n.factorization 5 = 18) : False := by
  have hpow_5_18 : 5 ^ 18 ∣ n := (prime_5.pow_dvd_iff_le_factorization hn.ne').mpr hf_5.ge
  have hsig_5_18 : σ 1 (5 ^ 18) = 4768371582031 := sigma_pp_val prime_5 (by norm_num)
  have hdvd_191 : 191 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_191 (by norm_num) (by rw [hf_5, hsig_5_18]; norm_num)
  have hge_191 : 2 ≤ n.factorization 191 := two_le_fac hn.ne' hs prime_191 hdvd_191
  have hpow_191 : 191 ^ 2 ∣ n := (prime_191.pow_dvd_iff_le_factorization hn.ne').mpr hge_191
  have hdvd_6271 : 6271 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_6271 (by norm_num) (by rw [hf_5, hsig_5_18]; norm_num)
  have hge_6271 : 4 ≤ n.factorization 6271 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_6271 (by norm_num) hdvd_6271).1
  have hpow_6271 : 6271 ^ 4 ∣ n := (prime_6271.pow_dvd_iff_le_factorization hn.ne').mpr hge_6271
  have hdvd_3981071 : 3981071 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_3981071 (by norm_num) (by rw [hf_5, hsig_5_18]; norm_num)
  have hge_3981071 : 2 ≤ n.factorization 3981071 := two_le_fac hn.ne' hs prime_3981071 hdvd_3981071
  have hpow_3981071 : 3981071 ^ 2 ∣ n := (prime_3981071.pow_dvd_iff_le_factorization hn.ne').mpr hge_3981071
  have hd_6271 : 6271 ∣ n := hdvd_6271
  have hev_6271 : Even (n.factorization 6271) := even_fac hn.ne' hs prime_6271
  have hmod3_6271 : (n.factorization 6271 + 1) % 3 ≠ 0 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_6271 (by norm_num) hd_6271).2
  have hsplit_6271_4 : n.factorization 6271 = 4 ∨ 6 ≤ n.factorization 6271 := even_cases_from hev_6271 hge_6271 (by decide)
  rcases hsplit_6271_4 with hf_6271 | hge_6271
  · have hpow_6271_4 : 6271 ^ 4 ∣ n := (prime_6271.pow_dvd_iff_le_factorization hn.ne').mpr hf_6271.ge
    have hsig_6271_4 : σ 1 (6271 ^ 4) = 1546736959016705 := sigma_pp_val prime_6271 (by norm_num)
    have hdvd_734791904521 : 734791904521 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_6271 hd_6271 prime_734791904521 (by norm_num) (by rw [hf_6271, hsig_6271_4]; norm_num)
    have hge_734791904521 : 4 ≤ n.factorization 734791904521 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_734791904521 (by norm_num) hdvd_734791904521).1
    have hpow_734791904521 : 734791904521 ^ 4 ∣ n := (prime_734791904521.pow_dvd_iff_le_factorization hn.ne').mpr hge_734791904521
    have hM_1 : 5 ^ 18 * 191 ^ 2 ∣ n := mul_dvd_n_coprime hpow_5_18 hpow_191 (by norm_num)
    have hM_2 : 5 ^ 18 * 191 ^ 2 * 6271 ^ 4 ∣ n := mul_dvd_n_coprime hM_1 hpow_6271_4 (by norm_num)
    have hM_3 : 5 ^ 18 * 191 ^ 2 * 6271 ^ 4 * 3981071 ^ 2 ∣ n := mul_dvd_n_coprime hM_2 hpow_3981071 (by norm_num)
    have hM_4 : 5 ^ 18 * 191 ^ 2 * 6271 ^ 4 * 3981071 ^ 2 * 734791904521 ^ 4 ∣ n := mul_dvd_n_coprime hM_3 hpow_734791904521 (by norm_num)
    have hle_M := Nat.le_of_dvd hn hM_4
    have hgt_M : B < 5 ^ 18 * 191 ^ 2 * 6271 ^ 4 * 3981071 ^ 2 * 734791904521 ^ 4 := by norm_num
    exact absurd (hle_M.trans hB) (not_le_of_gt hgt_M)
  have hsplit_6271_6 : n.factorization 6271 = 6 ∨ 10 ≤ n.factorization 6271 := mod3_skip hev_6271 hge_6271 (by decide) hmod3_6271
  rcases hsplit_6271_6 with hf_6271 | hge_6271
  · have hpow_6271_6 : 6271 ^ 6 ∣ n := (prime_6271.pow_dvd_iff_le_factorization hn.ne').mpr hf_6271.ge
    have hsig_6271_6 : σ 1 (6271 ^ 6) = 60826113024330850498177 := sigma_pp_val prime_6271 (by norm_num)
    have hM_1 : 5 ^ 18 * 191 ^ 2 ∣ n := mul_dvd_n_coprime hpow_5_18 hpow_191 (by norm_num)
    have hM_2 : 5 ^ 18 * 191 ^ 2 * 6271 ^ 6 ∣ n := mul_dvd_n_coprime hM_1 hpow_6271_6 (by norm_num)
    have hM_3 : 5 ^ 18 * 191 ^ 2 * 6271 ^ 6 * 3981071 ^ 2 ∣ n := mul_dvd_n_coprime hM_2 hpow_3981071 (by norm_num)
    have hsd_sig : σ 1 (6271 ^ n.factorization 6271) ∣ σ 1 n := sigma_pp_dvd_of_mem hn.ne' prime_6271 hd_6271
    rw [hf_6271, hsig_6271_6] at hsd_sig
    have hlcm := lcm_bound hn heq hM_3 hsd_sig
    have hgcd_le : Nat.gcd (5 ^ 18 * 191 ^ 2 * 6271 ^ 6 * 3981071 ^ 2 * 7) 60826113024330850498177 ≤ 1 := by
      have hMv : 5 ^ 18 * 191 ^ 2 * 6271 ^ 6 * 3981071 ^ 2 * 7 = 938956566050155166863380485249601488692043304443359375 := by norm_num
      rw [hMv]; exact le_of_eq (by decide +kernel)
    have hlt_lcm : 1 * B < 5 ^ 18 * 191 ^ 2 * 6271 ^ 6 * 3981071 ^ 2 * 60826113024330850498177 := by norm_num
    have h1_lcm : 5 ^ 18 * 191 ^ 2 * 6271 ^ 6 * 3981071 ^ 2 * 60826113024330850498177 ≤ 1 * n := hlcm.trans (Nat.mul_le_mul_right n hgcd_le)
    have h2_lcm : 1 * n ≤ 1 * B := Nat.mul_le_mul_left 1 hB
    exact absurd (h1_lcm.trans h2_lcm) (not_le_of_gt hlt_lcm)
  have ht := tail_bound_p hn heq hd_5 h7n prime_6271 (by norm_num) hd_6271 hge_6271
  rw [show σ 1 (6271 ^ 10) = 94066994377632838258058493872893183361 from sigma_pp_val prime_6271 (by norm_num)] at ht
  have hgt_t : 7 * B < 5 * 6271 ^ 10 * 94066994377632838258058493872893183361 := by norm_num
  exact absurd (ht.trans (Nat.mul_le_mul_left 7 hB)) (not_le_of_gt hgt_t)

private lemma case_e5_20 (n : ℕ) (hn : 0 < n) (hB : n ≤ B) (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n)
    (heq : 5 * σ 1 n = 7 * n) (hs : IsSquare n) (hnot3 : ¬ 3 ∣ σ 1 n)
    (hd_5 : 5 ∣ n) (h7n : ¬ 7 ∣ n) (hf_5 : n.factorization 5 = 20) : False := by
  have hpow_5_20 : 5 ^ 20 ∣ n := (prime_5.pow_dvd_iff_le_factorization hn.ne').mpr hf_5.ge
  have hsig_5_20 : σ 1 (5 ^ 20) = 119209289550781 := sigma_pp_val prime_5 (by norm_num)
  have hdvd_31 : 31 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_31 (by norm_num) (by rw [hf_5, hsig_5_20]; norm_num)
  have hge_31 : 4 ≤ n.factorization 31 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_31 (by norm_num) hdvd_31).1
  have hpow_31 : 31 ^ 4 ∣ n := (prime_31.pow_dvd_iff_le_factorization hn.ne').mpr hge_31
  have hdvd_379 : 379 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_379 (by norm_num) (by rw [hf_5, hsig_5_20]; norm_num)
  have hge_379 : 4 ≤ n.factorization 379 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_379 (by norm_num) hdvd_379).1
  have hpow_379 : 379 ^ 4 ∣ n := (prime_379.pow_dvd_iff_le_factorization hn.ne').mpr hge_379
  have hdvd_19531 : 19531 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_19531 (by norm_num) (by rw [hf_5, hsig_5_20]; norm_num)
  have hge_19531 : 4 ≤ n.factorization 19531 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_19531 (by norm_num) hdvd_19531).1
  have hpow_19531 : 19531 ^ 4 ∣ n := (prime_19531.pow_dvd_iff_le_factorization hn.ne').mpr hge_19531
  have hdvd_519499 : 519499 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_519499 (by norm_num) (by rw [hf_5, hsig_5_20]; norm_num)
  have hge_519499 : 4 ≤ n.factorization 519499 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_519499 (by norm_num) hdvd_519499).1
  have hpow_519499 : 519499 ^ 4 ∣ n := (prime_519499.pow_dvd_iff_le_factorization hn.ne').mpr hge_519499
  have hM_1 : 5 ^ 20 * 31 ^ 4 ∣ n := mul_dvd_n_coprime hpow_5_20 hpow_31 (by norm_num)
  have hM_2 : 5 ^ 20 * 31 ^ 4 * 379 ^ 4 ∣ n := mul_dvd_n_coprime hM_1 hpow_379 (by norm_num)
  have hM_3 : 5 ^ 20 * 31 ^ 4 * 379 ^ 4 * 19531 ^ 4 ∣ n := mul_dvd_n_coprime hM_2 hpow_19531 (by norm_num)
  have hM_4 : 5 ^ 20 * 31 ^ 4 * 379 ^ 4 * 19531 ^ 4 * 519499 ^ 4 ∣ n := mul_dvd_n_coprime hM_3 hpow_519499 (by norm_num)
  have hle_M := Nat.le_of_dvd hn hM_4
  have hgt_M : B < 5 ^ 20 * 31 ^ 4 * 379 ^ 4 * 19531 ^ 4 * 519499 ^ 4 := by norm_num
  exact absurd (hle_M.trans hB) (not_le_of_gt hgt_M)

private lemma case_e5_22 (n : ℕ) (hn : 0 < n) (hB : n ≤ B) (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n)
    (heq : 5 * σ 1 n = 7 * n) (hs : IsSquare n) (hnot3 : ¬ 3 ∣ σ 1 n)
    (hd_5 : 5 ∣ n) (h7n : ¬ 7 ∣ n) (hf_5 : n.factorization 5 = 22) : False := by
  have hpow_5_22 : 5 ^ 22 ∣ n := (prime_5.pow_dvd_iff_le_factorization hn.ne').mpr hf_5.ge
  have hsig_5_22 : σ 1 (5 ^ 22) = 2980232238769531 := sigma_pp_val prime_5 (by norm_num)
  have hdvd_8971 : 8971 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_8971 (by norm_num) (by rw [hf_5, hsig_5_22]; norm_num)
  have hge_8971 : 4 ≤ n.factorization 8971 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_8971 (by norm_num) hdvd_8971).1
  have hpow_8971 : 8971 ^ 4 ∣ n := (prime_8971.pow_dvd_iff_le_factorization hn.ne').mpr hge_8971
  have hdvd_332207361361 : 332207361361 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_332207361361 (by norm_num) (by rw [hf_5, hsig_5_22]; norm_num)
  have hge_332207361361 : 4 ≤ n.factorization 332207361361 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_332207361361 (by norm_num) hdvd_332207361361).1
  have hpow_332207361361 : 332207361361 ^ 4 ∣ n := (prime_332207361361.pow_dvd_iff_le_factorization hn.ne').mpr hge_332207361361
  have hM_1 : 5 ^ 22 * 8971 ^ 4 ∣ n := mul_dvd_n_coprime hpow_5_22 hpow_8971 (by norm_num)
  have hM_2 : 5 ^ 22 * 8971 ^ 4 * 332207361361 ^ 4 ∣ n := mul_dvd_n_coprime hM_1 hpow_332207361361 (by norm_num)
  have hle_M := Nat.le_of_dvd hn hM_2
  have hgt_M : B < 5 ^ 22 * 8971 ^ 4 * 332207361361 ^ 4 := by norm_num
  exact absurd (hle_M.trans hB) (not_le_of_gt hgt_M)

private lemma case_e5_24 (n : ℕ) (hn : 0 < n) (hB : n ≤ B) (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n)
    (heq : 5 * σ 1 n = 7 * n) (hs : IsSquare n) (hnot3 : ¬ 3 ∣ σ 1 n)
    (hd_5 : 5 ∣ n) (h7n : ¬ 7 ∣ n) (hf_5 : n.factorization 5 = 24) : False := by
  have hpow_5_24 : 5 ^ 24 ∣ n := (prime_5.pow_dvd_iff_le_factorization hn.ne').mpr hf_5.ge
  have hsig_5_24 : σ 1 (5 ^ 24) = 74505805969238281 := sigma_pp_val prime_5 (by norm_num)
  have hdvd_11 : 11 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_11 (by norm_num) (by rw [hf_5, hsig_5_24]; norm_num)
  have hge_11 : 2 ≤ n.factorization 11 := two_le_fac hn.ne' hs prime_11 hdvd_11
  have hpow_11 : 11 ^ 2 ∣ n := (prime_11.pow_dvd_iff_le_factorization hn.ne').mpr hge_11
  have hdvd_71 : 71 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_71 (by norm_num) (by rw [hf_5, hsig_5_24]; norm_num)
  have hge_71 : 2 ≤ n.factorization 71 := two_le_fac hn.ne' hs prime_71 hdvd_71
  have hpow_71 : 71 ^ 2 ∣ n := (prime_71.pow_dvd_iff_le_factorization hn.ne').mpr hge_71
  have hdvd_101 : 101 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_101 (by norm_num) (by rw [hf_5, hsig_5_24]; norm_num)
  have hge_101 : 2 ≤ n.factorization 101 := two_le_fac hn.ne' hs prime_101 hdvd_101
  have hpow_101 : 101 ^ 2 ∣ n := (prime_101.pow_dvd_iff_le_factorization hn.ne').mpr hge_101
  have hdvd_251 : 251 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_251 (by norm_num) (by rw [hf_5, hsig_5_24]; norm_num)
  have hge_251 : 2 ≤ n.factorization 251 := two_le_fac hn.ne' hs prime_251 hdvd_251
  have hpow_251 : 251 ^ 2 ∣ n := (prime_251.pow_dvd_iff_le_factorization hn.ne').mpr hge_251
  have hdvd_401 : 401 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_401 (by norm_num) (by rw [hf_5, hsig_5_24]; norm_num)
  have hge_401 : 2 ≤ n.factorization 401 := two_le_fac hn.ne' hs prime_401 hdvd_401
  have hpow_401 : 401 ^ 2 ∣ n := (prime_401.pow_dvd_iff_le_factorization hn.ne').mpr hge_401
  have hdvd_9384251 : 9384251 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_9384251 (by norm_num) (by rw [hf_5, hsig_5_24]; norm_num)
  have hge_9384251 : 2 ≤ n.factorization 9384251 := two_le_fac hn.ne' hs prime_9384251 hdvd_9384251
  have hpow_9384251 : 9384251 ^ 2 ∣ n := (prime_9384251.pow_dvd_iff_le_factorization hn.ne').mpr hge_9384251
  have hd_9384251 : 9384251 ∣ n := hdvd_9384251
  have hev_9384251 : Even (n.factorization 9384251) := even_fac hn.ne' hs prime_9384251
  have hsplit_9384251_2 : n.factorization 9384251 = 2 ∨ 4 ≤ n.factorization 9384251 := even_cases_from hev_9384251 hge_9384251 (by decide)
  rcases hsplit_9384251_2 with hf_9384251 | hge_9384251
  · have hpow_9384251_2 : 9384251 ^ 2 ∣ n := (prime_9384251.pow_dvd_iff_le_factorization hn.ne').mpr hf_9384251.ge
    have hsig_9384251_2 : σ 1 (9384251 ^ 2) = 88064176215253 := sigma_pp_val prime_9384251 (by norm_num)
    have hM_1 : 5 ^ 24 * 11 ^ 2 ∣ n := mul_dvd_n_coprime hpow_5_24 hpow_11 (by norm_num)
    have hM_2 : 5 ^ 24 * 11 ^ 2 * 71 ^ 2 ∣ n := mul_dvd_n_coprime hM_1 hpow_71 (by norm_num)
    have hM_3 : 5 ^ 24 * 11 ^ 2 * 71 ^ 2 * 101 ^ 2 ∣ n := mul_dvd_n_coprime hM_2 hpow_101 (by norm_num)
    have hM_4 : 5 ^ 24 * 11 ^ 2 * 71 ^ 2 * 101 ^ 2 * 251 ^ 2 ∣ n := mul_dvd_n_coprime hM_3 hpow_251 (by norm_num)
    have hM_5 : 5 ^ 24 * 11 ^ 2 * 71 ^ 2 * 101 ^ 2 * 251 ^ 2 * 401 ^ 2 ∣ n := mul_dvd_n_coprime hM_4 hpow_401 (by norm_num)
    have hM_6 : 5 ^ 24 * 11 ^ 2 * 71 ^ 2 * 101 ^ 2 * 251 ^ 2 * 401 ^ 2 * 9384251 ^ 2 ∣ n := mul_dvd_n_coprime hM_5 hpow_9384251_2 (by norm_num)
    have hsd_sig : σ 1 (9384251 ^ n.factorization 9384251) ∣ σ 1 n := sigma_pp_dvd_of_mem hn.ne' prime_9384251 hd_9384251
    rw [hf_9384251, hsig_9384251_2] at hsd_sig
    have hlcm := lcm_bound hn heq hM_6 hsd_sig
    have hgcd_le : Nat.gcd (5 ^ 24 * 11 ^ 2 * 71 ^ 2 * 101 ^ 2 * 251 ^ 2 * 401 ^ 2 * 9384251 ^ 2 * 7) 88064176215253 ≤ 7 := by
      have hMv : 5 ^ 24 * 11 ^ 2 * 71 ^ 2 * 101 ^ 2 * 251 ^ 2 * 401 ^ 2 * 9384251 ^ 2 * 7 = 2316105715148477474096821993043704450130462646484375 := by norm_num
      rw [hMv]; exact le_of_eq (by decide +kernel)
    have hlt_lcm : 7 * B < 5 ^ 24 * 11 ^ 2 * 71 ^ 2 * 101 ^ 2 * 251 ^ 2 * 401 ^ 2 * 9384251 ^ 2 * 88064176215253 := by norm_num
    have h1_lcm : 5 ^ 24 * 11 ^ 2 * 71 ^ 2 * 101 ^ 2 * 251 ^ 2 * 401 ^ 2 * 9384251 ^ 2 * 88064176215253 ≤ 7 * n := hlcm.trans (Nat.mul_le_mul_right n hgcd_le)
    have h2_lcm : 7 * n ≤ 7 * B := Nat.mul_le_mul_left 7 hB
    exact absurd (h1_lcm.trans h2_lcm) (not_le_of_gt hlt_lcm)
  have hpow_9384251_tail : 9384251 ^ 4 ∣ n := (prime_9384251.pow_dvd_iff_le_factorization hn.ne').mpr hge_9384251
  have hM_1 : 5 ^ 24 * 11 ^ 2 ∣ n := mul_dvd_n_coprime hpow_5_24 hpow_11 (by norm_num)
  have hM_2 : 5 ^ 24 * 11 ^ 2 * 71 ^ 2 ∣ n := mul_dvd_n_coprime hM_1 hpow_71 (by norm_num)
  have hM_3 : 5 ^ 24 * 11 ^ 2 * 71 ^ 2 * 101 ^ 2 ∣ n := mul_dvd_n_coprime hM_2 hpow_101 (by norm_num)
  have hM_4 : 5 ^ 24 * 11 ^ 2 * 71 ^ 2 * 101 ^ 2 * 251 ^ 2 ∣ n := mul_dvd_n_coprime hM_3 hpow_251 (by norm_num)
  have hM_5 : 5 ^ 24 * 11 ^ 2 * 71 ^ 2 * 101 ^ 2 * 251 ^ 2 * 401 ^ 2 ∣ n := mul_dvd_n_coprime hM_4 hpow_401 (by norm_num)
  have hM_6 : 5 ^ 24 * 11 ^ 2 * 71 ^ 2 * 101 ^ 2 * 251 ^ 2 * 401 ^ 2 * 9384251 ^ 4 ∣ n := mul_dvd_n_coprime hM_5 hpow_9384251_tail (by norm_num)
  have hle_M := Nat.le_of_dvd hn hM_6
  have hgt_M : B < 5 ^ 24 * 11 ^ 2 * 71 ^ 2 * 101 ^ 2 * 251 ^ 2 * 401 ^ 2 * 9384251 ^ 4 := by norm_num
  exact absurd (hle_M.trans hB) (not_le_of_gt hgt_M)

private lemma case_e5_26 (n : ℕ) (hn : 0 < n) (hB : n ≤ B) (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n)
    (heq : 5 * σ 1 n = 7 * n) (hs : IsSquare n) (hnot3 : ¬ 3 ∣ σ 1 n)
    (hd_5 : 5 ∣ n) (h7n : ¬ 7 ∣ n) (hf_5 : n.factorization 5 = 26) : False := by
  have hpow_5_26 : 5 ^ 26 ∣ n := (prime_5.pow_dvd_iff_le_factorization hn.ne').mpr hf_5.ge
  have hsig_5_26 : σ 1 (5 ^ 26) = 1862645149230957031 := sigma_pp_val prime_5 (by norm_num)
  have hdvd_19 : 19 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_19 (by norm_num) (by rw [hf_5, hsig_5_26]; norm_num)
  have hge_19 : 4 ≤ n.factorization 19 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_19 (by norm_num) hdvd_19).1
  have hpow_19 : 19 ^ 4 ∣ n := (prime_19.pow_dvd_iff_le_factorization hn.ne').mpr hge_19
  have hdvd_31 : 31 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_31 (by norm_num) (by rw [hf_5, hsig_5_26]; norm_num)
  have hge_31 : 4 ≤ n.factorization 31 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_31 (by norm_num) hdvd_31).1
  have hpow_31 : 31 ^ 4 ∣ n := (prime_31.pow_dvd_iff_le_factorization hn.ne').mpr hge_31
  have hdvd_109 : 109 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_109 (by norm_num) (by rw [hf_5, hsig_5_26]; norm_num)
  have hge_109 : 4 ≤ n.factorization 109 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_109 (by norm_num) hdvd_109).1
  have hpow_109 : 109 ^ 4 ∣ n := (prime_109.pow_dvd_iff_le_factorization hn.ne').mpr hge_109
  have hdvd_271 : 271 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_271 (by norm_num) (by rw [hf_5, hsig_5_26]; norm_num)
  have hge_271 : 4 ≤ n.factorization 271 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_271 (by norm_num) hdvd_271).1
  have hpow_271 : 271 ^ 4 ∣ n := (prime_271.pow_dvd_iff_le_factorization hn.ne').mpr hge_271
  have hdvd_829 : 829 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_829 (by norm_num) (by rw [hf_5, hsig_5_26]; norm_num)
  have hge_829 : 4 ≤ n.factorization 829 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_829 (by norm_num) hdvd_829).1
  have hpow_829 : 829 ^ 4 ∣ n := (prime_829.pow_dvd_iff_le_factorization hn.ne').mpr hge_829
  have hdvd_4159 : 4159 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_4159 (by norm_num) (by rw [hf_5, hsig_5_26]; norm_num)
  have hge_4159 : 4 ≤ n.factorization 4159 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_4159 (by norm_num) hdvd_4159).1
  have hpow_4159 : 4159 ^ 4 ∣ n := (prime_4159.pow_dvd_iff_le_factorization hn.ne').mpr hge_4159
  have hdvd_31051 : 31051 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_31051 (by norm_num) (by rw [hf_5, hsig_5_26]; norm_num)
  have hge_31051 : 4 ≤ n.factorization 31051 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_31051 (by norm_num) hdvd_31051).1
  have hpow_31051 : 31051 ^ 4 ∣ n := (prime_31051.pow_dvd_iff_le_factorization hn.ne').mpr hge_31051
  have hM_1 : 5 ^ 26 * 19 ^ 4 ∣ n := mul_dvd_n_coprime hpow_5_26 hpow_19 (by norm_num)
  have hM_2 : 5 ^ 26 * 19 ^ 4 * 31 ^ 4 ∣ n := mul_dvd_n_coprime hM_1 hpow_31 (by norm_num)
  have hM_3 : 5 ^ 26 * 19 ^ 4 * 31 ^ 4 * 109 ^ 4 ∣ n := mul_dvd_n_coprime hM_2 hpow_109 (by norm_num)
  have hM_4 : 5 ^ 26 * 19 ^ 4 * 31 ^ 4 * 109 ^ 4 * 271 ^ 4 ∣ n := mul_dvd_n_coprime hM_3 hpow_271 (by norm_num)
  have hM_5 : 5 ^ 26 * 19 ^ 4 * 31 ^ 4 * 109 ^ 4 * 271 ^ 4 * 829 ^ 4 ∣ n := mul_dvd_n_coprime hM_4 hpow_829 (by norm_num)
  have hM_6 : 5 ^ 26 * 19 ^ 4 * 31 ^ 4 * 109 ^ 4 * 271 ^ 4 * 829 ^ 4 * 4159 ^ 4 ∣ n := mul_dvd_n_coprime hM_5 hpow_4159 (by norm_num)
  have hM_7 : 5 ^ 26 * 19 ^ 4 * 31 ^ 4 * 109 ^ 4 * 271 ^ 4 * 829 ^ 4 * 4159 ^ 4 * 31051 ^ 4 ∣ n := mul_dvd_n_coprime hM_6 hpow_31051 (by norm_num)
  have hle_M := Nat.le_of_dvd hn hM_7
  have hgt_M : B < 5 ^ 26 * 19 ^ 4 * 31 ^ 4 * 109 ^ 4 * 271 ^ 4 * 829 ^ 4 * 4159 ^ 4 * 31051 ^ 4 := by norm_num
  exact absurd (hle_M.trans hB) (not_le_of_gt hgt_M)

private lemma case_e5_28 (n : ℕ) (hn : 0 < n) (hB : n ≤ B) (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n)
    (heq : 5 * σ 1 n = 7 * n) (hs : IsSquare n) (hnot3 : ¬ 3 ∣ σ 1 n)
    (hd_5 : 5 ∣ n) (h7n : ¬ 7 ∣ n) (hf_5 : n.factorization 5 = 28) : False := by
  have hpow_5_28 : 5 ^ 28 ∣ n := (prime_5.pow_dvd_iff_le_factorization hn.ne').mpr hf_5.ge
  have hsig_5_28 : σ 1 (5 ^ 28) = 46566128730773925781 := sigma_pp_val prime_5 (by norm_num)
  have hdvd_59 : 59 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_59 (by norm_num) (by rw [hf_5, hsig_5_28]; norm_num)
  have hge_59 : 2 ≤ n.factorization 59 := two_le_fac hn.ne' hs prime_59 hdvd_59
  have hpow_59 : 59 ^ 2 ∣ n := (prime_59.pow_dvd_iff_le_factorization hn.ne').mpr hge_59
  have hdvd_35671 : 35671 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_35671 (by norm_num) (by rw [hf_5, hsig_5_28]; norm_num)
  have hge_35671 : 4 ≤ n.factorization 35671 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_35671 (by norm_num) hdvd_35671).1
  have hpow_35671 : 35671 ^ 4 ∣ n := (prime_35671.pow_dvd_iff_le_factorization hn.ne').mpr hge_35671
  have hdvd_22125996444329 : 22125996444329 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_22125996444329 (by norm_num) (by rw [hf_5, hsig_5_28]; norm_num)
  have hge_22125996444329 : 2 ≤ n.factorization 22125996444329 := two_le_fac hn.ne' hs prime_22125996444329 hdvd_22125996444329
  have hpow_22125996444329 : 22125996444329 ^ 2 ∣ n := (prime_22125996444329.pow_dvd_iff_le_factorization hn.ne').mpr hge_22125996444329
  have hM_1 : 5 ^ 28 * 59 ^ 2 ∣ n := mul_dvd_n_coprime hpow_5_28 hpow_59 (by norm_num)
  have hM_2 : 5 ^ 28 * 59 ^ 2 * 35671 ^ 4 ∣ n := mul_dvd_n_coprime hM_1 hpow_35671 (by norm_num)
  have hM_3 : 5 ^ 28 * 59 ^ 2 * 35671 ^ 4 * 22125996444329 ^ 2 ∣ n := mul_dvd_n_coprime hM_2 hpow_22125996444329 (by norm_num)
  have hle_M := Nat.le_of_dvd hn hM_3
  have hgt_M : B < 5 ^ 28 * 59 ^ 2 * 35671 ^ 4 * 22125996444329 ^ 2 := by norm_num
  exact absurd (hle_M.trans hB) (not_le_of_gt hgt_M)

private lemma case_e5_30 (n : ℕ) (hn : 0 < n) (hB : n ≤ B) (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n)
    (heq : 5 * σ 1 n = 7 * n) (hs : IsSquare n) (hnot3 : ¬ 3 ∣ σ 1 n)
    (hd_5 : 5 ∣ n) (h7n : ¬ 7 ∣ n) (hf_5 : n.factorization 5 = 30) : False := by
  have hpow_5_30 : 5 ^ 30 ∣ n := (prime_5.pow_dvd_iff_le_factorization hn.ne').mpr hf_5.ge
  have hsig_5_30 : σ 1 (5 ^ 30) = 1164153218269348144531 := sigma_pp_val prime_5 (by norm_num)
  have hdvd_1861 : 1861 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_1861 (by norm_num) (by rw [hf_5, hsig_5_30]; norm_num)
  have hge_1861 : 4 ≤ n.factorization 1861 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_1861 (by norm_num) hdvd_1861).1
  have hpow_1861 : 1861 ^ 4 ∣ n := (prime_1861.pow_dvd_iff_le_factorization hn.ne').mpr hge_1861
  have hdvd_625552508473588471 : 625552508473588471 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_625552508473588471 (by norm_num) (by rw [hf_5, hsig_5_30]; norm_num)
  have hge_625552508473588471 : 4 ≤ n.factorization 625552508473588471 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_625552508473588471 (by norm_num) hdvd_625552508473588471).1
  have hpow_625552508473588471 : 625552508473588471 ^ 4 ∣ n := (prime_625552508473588471.pow_dvd_iff_le_factorization hn.ne').mpr hge_625552508473588471
  have hM_1 : 5 ^ 30 * 1861 ^ 4 ∣ n := mul_dvd_n_coprime hpow_5_30 hpow_1861 (by norm_num)
  have hM_2 : 5 ^ 30 * 1861 ^ 4 * 625552508473588471 ^ 4 ∣ n := mul_dvd_n_coprime hM_1 hpow_625552508473588471 (by norm_num)
  have hle_M := Nat.le_of_dvd hn hM_2
  have hgt_M : B < 5 ^ 30 * 1861 ^ 4 * 625552508473588471 ^ 4 := by norm_num
  exact absurd (hle_M.trans hB) (not_le_of_gt hgt_M)

private lemma case_e5_32 (n : ℕ) (hn : 0 < n) (hB : n ≤ B) (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n)
    (heq : 5 * σ 1 n = 7 * n) (hs : IsSquare n) (hnot3 : ¬ 3 ∣ σ 1 n)
    (hd_5 : 5 ∣ n) (h7n : ¬ 7 ∣ n) (hf_5 : n.factorization 5 = 32) : False := by
  have hpow_5_32 : 5 ^ 32 ∣ n := (prime_5.pow_dvd_iff_le_factorization hn.ne').mpr hf_5.ge
  have hsig_5_32 : σ 1 (5 ^ 32) = 29103830456733703613281 := sigma_pp_val prime_5 (by norm_num)
  have hdvd_12207031 : 12207031 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_12207031 (by norm_num) (by rw [hf_5, hsig_5_32]; norm_num)
  have hge_12207031 : 4 ≤ n.factorization 12207031 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_12207031 (by norm_num) hdvd_12207031).1
  have hpow_12207031 : 12207031 ^ 4 ∣ n := (prime_12207031.pow_dvd_iff_le_factorization hn.ne').mpr hge_12207031
  have hM_1 : 5 ^ 32 * 12207031 ^ 4 ∣ n := mul_dvd_n_coprime hpow_5_32 hpow_12207031 (by norm_num)
  have hsd_sig : σ 1 (5 ^ n.factorization 5) ∣ σ 1 n := sigma_pp_dvd_of_mem hn.ne' prime_5 hd_5
  rw [hf_5, hsig_5_32] at hsd_sig
  have hlcm := lcm_bound hn heq hM_1 hsd_sig
  have hgcd_le : Nat.gcd (5 ^ 32 * 12207031 ^ 4 * 7) 29103830456733703613281 ≤ 12207031 := by
    have hMv : 5 ^ 32 * 12207031 ^ 4 * 7 = 3618914883457973645855418887152336537837982177734375 := by norm_num
    rw [hMv]; exact le_of_eq (by decide +kernel)
  have hlt_lcm : 12207031 * B < 5 ^ 32 * 12207031 ^ 4 * 29103830456733703613281 := by norm_num
  have h1_lcm : 5 ^ 32 * 12207031 ^ 4 * 29103830456733703613281 ≤ 12207031 * n := hlcm.trans (Nat.mul_le_mul_right n hgcd_le)
  have h2_lcm : 12207031 * n ≤ 12207031 * B := Nat.mul_le_mul_left 12207031 hB
  exact absurd (h1_lcm.trans h2_lcm) (not_le_of_gt hlt_lcm)

private lemma case_e5_34 (n : ℕ) (hn : 0 < n) (hB : n ≤ B) (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n)
    (heq : 5 * σ 1 n = 7 * n) (hs : IsSquare n) (hnot3 : ¬ 3 ∣ σ 1 n)
    (hd_5 : 5 ∣ n) (h7n : ¬ 7 ∣ n) (hf_5 : n.factorization 5 = 34) : False := by
  have hpow_5_34 : 5 ^ 34 ∣ n := (prime_5.pow_dvd_iff_le_factorization hn.ne').mpr hf_5.ge
  have hsig_5_34 : σ 1 (5 ^ 34) = 727595761418342590332031 := sigma_pp_val prime_5 (by norm_num)
  have hdvd_631 : 631 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_631 (by norm_num) (by rw [hf_5, hsig_5_34]; norm_num)
  have hge_631 : 4 ≤ n.factorization 631 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_631 (by norm_num) hdvd_631).1
  have hpow_631 : 631 ^ 4 ∣ n := (prime_631.pow_dvd_iff_le_factorization hn.ne').mpr hge_631
  have hdvd_19531 : 19531 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_19531 (by norm_num) (by rw [hf_5, hsig_5_34]; norm_num)
  have hge_19531 : 4 ≤ n.factorization 19531 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_19531 (by norm_num) hdvd_19531).1
  have hpow_19531 : 19531 ^ 4 ∣ n := (prime_19531.pow_dvd_iff_le_factorization hn.ne').mpr hge_19531
  have hM_1 : 5 ^ 34 * 631 ^ 4 ∣ n := mul_dvd_n_coprime hpow_5_34 hpow_631 (by norm_num)
  have hM_2 : 5 ^ 34 * 631 ^ 4 * 19531 ^ 4 ∣ n := mul_dvd_n_coprime hM_1 hpow_19531 (by norm_num)
  have hsd_sig : σ 1 (5 ^ n.factorization 5) ∣ σ 1 n := sigma_pp_dvd_of_mem hn.ne' prime_5 hd_5
  rw [hf_5, hsig_5_34] at hsd_sig
  have hlcm := lcm_bound hn heq hM_2 hsd_sig
  have hgcd_le : Nat.gcd (5 ^ 34 * 631 ^ 4 * 19531 ^ 4 * 7) 727595761418342590332031 ≤ 12324061 := by
    have hMv : 5 ^ 34 * 631 ^ 4 * 19531 ^ 4 * 7 = 93992574327232746644944740044302307069301605224609375 := by norm_num
    rw [hMv]; exact le_of_eq (by decide +kernel)
  have hlt_lcm : 12324061 * B < 5 ^ 34 * 631 ^ 4 * 19531 ^ 4 * 727595761418342590332031 := by norm_num
  have h1_lcm : 5 ^ 34 * 631 ^ 4 * 19531 ^ 4 * 727595761418342590332031 ≤ 12324061 * n := hlcm.trans (Nat.mul_le_mul_right n hgcd_le)
  have h2_lcm : 12324061 * n ≤ 12324061 * B := Nat.mul_le_mul_left 12324061 hB
  exact absurd (h1_lcm.trans h2_lcm) (not_le_of_gt hlt_lcm)

private lemma case_e5_36 (n : ℕ) (hn : 0 < n) (hB : n ≤ B) (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n)
    (heq : 5 * σ 1 n = 7 * n) (hs : IsSquare n) (hnot3 : ¬ 3 ∣ σ 1 n)
    (hd_5 : 5 ∣ n) (h7n : ¬ 7 ∣ n) (hf_5 : n.factorization 5 = 36) : False := by
  have hpow_5_36 : 5 ^ 36 ∣ n := (prime_5.pow_dvd_iff_le_factorization hn.ne').mpr hf_5.ge
  have hsig_5_36 : σ 1 (5 ^ 36) = 18189894035458564758300781 := sigma_pp_val prime_5 (by norm_num)
  have hdvd_149 : 149 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_149 (by norm_num) (by rw [hf_5, hsig_5_36]; norm_num)
  have hge_149 : 2 ≤ n.factorization 149 := two_le_fac hn.ne' hs prime_149 hdvd_149
  have hpow_149 : 149 ^ 2 ∣ n := (prime_149.pow_dvd_iff_le_factorization hn.ne').mpr hge_149
  have hdvd_13971969971 : 13971969971 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_13971969971 (by norm_num) (by rw [hf_5, hsig_5_36]; norm_num)
  have hge_13971969971 : 2 ≤ n.factorization 13971969971 := two_le_fac hn.ne' hs prime_13971969971 hdvd_13971969971
  have hpow_13971969971 : 13971969971 ^ 2 ∣ n := (prime_13971969971.pow_dvd_iff_le_factorization hn.ne').mpr hge_13971969971
  have hM_1 : 5 ^ 36 * 149 ^ 2 ∣ n := mul_dvd_n_coprime hpow_5_36 hpow_149 (by norm_num)
  have hM_2 : 5 ^ 36 * 149 ^ 2 * 13971969971 ^ 2 ∣ n := mul_dvd_n_coprime hM_1 hpow_13971969971 (by norm_num)
  have hsd_sig : σ 1 (5 ^ n.factorization 5) ∣ σ 1 n := sigma_pp_dvd_of_mem hn.ne' prime_5 hd_5
  rw [hf_5, hsig_5_36] at hsd_sig
  have hlcm := lcm_bound hn heq hM_2 hsd_sig
  have hgcd_le : Nat.gcd (5 ^ 36 * 149 ^ 2 * 13971969971 ^ 2 * 7) 18189894035458564758300781 ≤ 2081823525679 := by
    have hMv : 5 ^ 36 * 149 ^ 2 * 13971969971 ^ 2 * 7 = 441474903265680678405293831019662320613861083984375 := by norm_num
    rw [hMv]; exact le_of_eq (by decide +kernel)
  have hlt_lcm : 2081823525679 * B < 5 ^ 36 * 149 ^ 2 * 13971969971 ^ 2 * 18189894035458564758300781 := by norm_num
  have h1_lcm : 5 ^ 36 * 149 ^ 2 * 13971969971 ^ 2 * 18189894035458564758300781 ≤ 2081823525679 * n := hlcm.trans (Nat.mul_le_mul_right n hgcd_le)
  have h2_lcm : 2081823525679 * n ≤ 2081823525679 * B := Nat.mul_le_mul_left 2081823525679 hB
  exact absurd (h1_lcm.trans h2_lcm) (not_le_of_gt hlt_lcm)

private lemma case_e5_38 (n : ℕ) (hn : 0 < n) (hB : n ≤ B) (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n)
    (heq : 5 * σ 1 n = 7 * n) (hs : IsSquare n) (hnot3 : ¬ 3 ∣ σ 1 n)
    (hd_5 : 5 ∣ n) (h7n : ¬ 7 ∣ n) (hf_5 : n.factorization 5 = 38) : False := by
  have hpow_5_38 : 5 ^ 38 ∣ n := (prime_5.pow_dvd_iff_le_factorization hn.ne').mpr hf_5.ge
  have hsig_5_38 : σ 1 (5 ^ 38) = 454747350886464118957519531 := sigma_pp_val prime_5 (by norm_num)
  have hdvd_305175781 : 305175781 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_305175781 (by norm_num) (by rw [hf_5, hsig_5_38]; norm_num)
  have hge_305175781 : 4 ≤ n.factorization 305175781 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_305175781 (by norm_num) hdvd_305175781).1
  have hpow_305175781 : 305175781 ^ 4 ∣ n := (prime_305175781.pow_dvd_iff_le_factorization hn.ne').mpr hge_305175781
  have hM_1 : 5 ^ 38 * 305175781 ^ 4 ∣ n := mul_dvd_n_coprime hpow_5_38 hpow_305175781 (by norm_num)
  have hsd_sig : σ 1 (5 ^ n.factorization 5) ∣ σ 1 n := sigma_pp_dvd_of_mem hn.ne' prime_5 hd_5
  rw [hf_5, hsig_5_38] at hsd_sig
  have hlcm := lcm_bound hn heq hM_1 hsd_sig
  have hgcd_le : Nat.gcd (5 ^ 38 * 305175781 ^ 4 * 7) 454747350886464118957519531 ≤ 305175781 := by
    have hMv : 5 ^ 38 * 305175781 ^ 4 * 7 = 22088105273810027042076937689799032159498892724514007568359375 := by norm_num
    rw [hMv]; exact le_of_eq (by decide +kernel)
  have hlt_lcm : 305175781 * B < 5 ^ 38 * 305175781 ^ 4 * 454747350886464118957519531 := by norm_num
  have h1_lcm : 5 ^ 38 * 305175781 ^ 4 * 454747350886464118957519531 ≤ 305175781 * n := hlcm.trans (Nat.mul_le_mul_right n hgcd_le)
  have h2_lcm : 305175781 * n ≤ 305175781 * B := Nat.mul_le_mul_left 305175781 hB
  exact absurd (h1_lcm.trans h2_lcm) (not_le_of_gt hlt_lcm)

private lemma case_e5_40 (n : ℕ) (hn : 0 < n) (hB : n ≤ B) (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n)
    (heq : 5 * σ 1 n = 7 * n) (hs : IsSquare n) (hnot3 : ¬ 3 ∣ σ 1 n)
    (hd_5 : 5 ∣ n) (h7n : ¬ 7 ∣ n) (hf_5 : n.factorization 5 = 40) : False := by
  have hpow_5_40 : 5 ^ 40 ∣ n := (prime_5.pow_dvd_iff_le_factorization hn.ne').mpr hf_5.ge
  have hsig_5_40 : σ 1 (5 ^ 40) = 11368683772161602973937988281 := sigma_pp_val prime_5 (by norm_num)
  have hdvd_2238236249 : 2238236249 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_2238236249 (by norm_num) (by rw [hf_5, hsig_5_40]; norm_num)
  have hge_2238236249 : 2 ≤ n.factorization 2238236249 := two_le_fac hn.ne' hs prime_2238236249 hdvd_2238236249
  have hpow_2238236249 : 2238236249 ^ 2 ∣ n := (prime_2238236249.pow_dvd_iff_le_factorization hn.ne').mpr hge_2238236249
  have hM_1 : 5 ^ 40 * 2238236249 ^ 2 ∣ n := mul_dvd_n_coprime hpow_5_40 hpow_2238236249 (by norm_num)
  have hsd_sig : σ 1 (5 ^ n.factorization 5) ∣ σ 1 n := sigma_pp_dvd_of_mem hn.ne' prime_5 hd_5
  rw [hf_5, hsig_5_40] at hsd_sig
  have hlcm := lcm_bound hn heq hM_1 hsd_sig
  have hgcd_le : Nat.gcd (5 ^ 40 * 2238236249 ^ 2 * 7) 11368683772161602973937988281 ≤ 2238236249 := by
    have hMv : 5 ^ 40 * 2238236249 ^ 2 * 7 = 318940788423452704655574052594602108001708984375 := by norm_num
    rw [hMv]; exact le_of_eq (by decide +kernel)
  have hlt_lcm : 2238236249 * B < 5 ^ 40 * 2238236249 ^ 2 * 11368683772161602973937988281 := by norm_num
  have h1_lcm : 5 ^ 40 * 2238236249 ^ 2 * 11368683772161602973937988281 ≤ 2238236249 * n := hlcm.trans (Nat.mul_le_mul_right n hgcd_le)
  have h2_lcm : 2238236249 * n ≤ 2238236249 * B := Nat.mul_le_mul_left 2238236249 hB
  exact absurd (h1_lcm.trans h2_lcm) (not_le_of_gt hlt_lcm)

private lemma case_e5_42 (n : ℕ) (hn : 0 < n) (hB : n ≤ B) (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n)
    (heq : 5 * σ 1 n = 7 * n) (hs : IsSquare n) (hnot3 : ¬ 3 ∣ σ 1 n)
    (hd_5 : 5 ∣ n) (h7n : ¬ 7 ∣ n) (hf_5 : n.factorization 5 = 42) : False := by
  have hpow_5_42 : 5 ^ 42 ∣ n := (prime_5.pow_dvd_iff_le_factorization hn.ne').mpr hf_5.ge
  have hsig_5_42 : σ 1 (5 ^ 42) = 284217094304040074348449707031 := sigma_pp_val prime_5 (by norm_num)
  have hdvd_1644512641 : 1644512641 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_1644512641 (by norm_num) (by rw [hf_5, hsig_5_42]; norm_num)
  have hge_1644512641 : 4 ≤ n.factorization 1644512641 := (four_le_fac_of_mod3 hn.ne' hs hnot3 prime_1644512641 (by norm_num) hdvd_1644512641).1
  have hpow_1644512641 : 1644512641 ^ 4 ∣ n := (prime_1644512641.pow_dvd_iff_le_factorization hn.ne').mpr hge_1644512641
  have hM_1 : 5 ^ 42 * 1644512641 ^ 4 ∣ n := mul_dvd_n_coprime hpow_5_42 hpow_1644512641 (by norm_num)
  have hsd_sig : σ 1 (5 ^ n.factorization 5) ∣ σ 1 n := sigma_pp_dvd_of_mem hn.ne' prime_5 hd_5
  rw [hf_5, hsig_5_42] at hsd_sig
  have hlcm := lcm_bound hn heq hM_1 hsd_sig
  have hgcd_le : Nat.gcd (5 ^ 42 * 1644512641 ^ 4 * 7) 284217094304040074348449707031 ≤ 1644512641 := by
    have hMv : 5 ^ 42 * 1644512641 ^ 4 * 7 = 11640914159691868260924459415746839369376175454817712306976318359375 := by norm_num
    rw [hMv]; exact le_of_eq (by decide +kernel)
  have hlt_lcm : 1644512641 * B < 5 ^ 42 * 1644512641 ^ 4 * 284217094304040074348449707031 := by norm_num
  have h1_lcm : 5 ^ 42 * 1644512641 ^ 4 * 284217094304040074348449707031 ≤ 1644512641 * n := hlcm.trans (Nat.mul_le_mul_right n hgcd_le)
  have h2_lcm : 1644512641 * n ≤ 1644512641 * B := Nat.mul_le_mul_left 1644512641 hB
  exact absurd (h1_lcm.trans h2_lcm) (not_le_of_gt hlt_lcm)

private lemma case_e5_44 (n : ℕ) (hn : 0 < n) (hB : n ≤ B) (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n)
    (heq : 5 * σ 1 n = 7 * n) (hs : IsSquare n) (hnot3 : ¬ 3 ∣ σ 1 n)
    (hd_5 : 5 ∣ n) (h7n : ¬ 7 ∣ n) (hf_5 : n.factorization 5 = 44) : False := by
  have hpow_5_44 : 5 ^ 44 ∣ n := (prime_5.pow_dvd_iff_le_factorization hn.ne').mpr hf_5.ge
  have hsig_5_44 : σ 1 (5 ^ 44) = 7105427357601001858711242675781 := sigma_pp_val prime_5 (by norm_num)
  have hdvd_11 : 11 ∣ n := prime_dvd_n_of_dvd_sigma_pp hn heq prime_5 hd_5 prime_11 (by norm_num) (by rw [hf_5, hsig_5_44]; norm_num)
  have hge_11 : 2 ≤ n.factorization 11 := two_le_fac hn.ne' hs prime_11 hdvd_11
  have hpow_11 : 11 ^ 2 ∣ n := (prime_11.pow_dvd_iff_le_factorization hn.ne').mpr hge_11
  have hM_1 : 5 ^ 44 * 11 ^ 2 ∣ n := mul_dvd_n_coprime hpow_5_44 hpow_11 (by norm_num)
  have hsd_sig : σ 1 (5 ^ n.factorization 5) ∣ σ 1 n := sigma_pp_dvd_of_mem hn.ne' prime_5 hd_5
  rw [hf_5, hsig_5_44] at hsd_sig
  have hlcm := lcm_bound hn heq hM_1 hsd_sig
  have hgcd_le : Nat.gcd (5 ^ 44 * 11 ^ 2 * 7) 7105427357601001858711242675781 ≤ 11 := by
    have hMv : 5 ^ 44 * 11 ^ 2 * 7 = 4814637577510438859462738037109375 := by norm_num
    rw [hMv]; exact le_of_eq (by decide +kernel)
  have hlt_lcm : 11 * B < 5 ^ 44 * 11 ^ 2 * 7105427357601001858711242675781 := by norm_num
  have h1_lcm : 5 ^ 44 * 11 ^ 2 * 7105427357601001858711242675781 ≤ 11 * n := hlcm.trans (Nat.mul_le_mul_right n hgcd_le)
  have h2_lcm : 11 * n ≤ 11 * B := Nat.mul_le_mul_left 11 hB
  exact absurd (h1_lcm.trans h2_lcm) (not_le_of_gt hlt_lcm)

end OMA_IntAbund_H4R1H2

section
open ArithmeticFunction
open scoped sigma

theorem OMA.solution : OMA.R_integral_abundancy_quotient_consecutive_integers_R1_H4_R1.H2 := by
  intro n hn hB h2 h3 heq
  have hodd_sig : ¬ 2 ∣ σ 1 n := by
    intro hd
    have h1 : 2 ∣ 7 * n := by rw [← heq]; exact dvd_mul_of_dvd_right hd 5
    exact h2 (by omega)
  have hs : IsSquare n :=
    OMA.R_integral_abundancy_quotient_consecutive_integers_R1_H4_R1.square h2 hodd_sig
  have hnot3 : ¬ 3 ∣ σ 1 n := by
    intro hd
    have h1 : 3 ∣ 7 * n := by rw [← heq]; exact dvd_mul_of_dvd_right hd 5
    exact h3 (by omega)
  have hd_5 : 5 ∣ n := by
    have h1 : 5 ∣ 7 * n := by rw [← heq]; exact dvd_mul_right 5 _
    exact (by decide : Nat.Prime 5).dvd_mul.mp h1 |>.resolve_left (by decide)
  have h7n : ¬ 7 ∣ n := OMA_IntAbund_H4R1H2.not_seven_dvd_n hn.ne' hs hnot3 heq hd_5
  have hev_5 : Even (n.factorization 5) := OMA_IntAbund_H4R1H2.even_fac hn.ne' hs OMA_IntAbund_H4R1H2.prime_5
  have hge_5 : 2 ≤ n.factorization 5 := OMA_IntAbund_H4R1H2.two_le_fac hn.ne' hs OMA_IntAbund_H4R1H2.prime_5 hd_5
  have hle_44 : n.factorization 5 ≤ 44 := by
    by_contra h
    push_neg at h
    have h46 : 46 ≤ n.factorization 5 := by obtain ⟨k, hk⟩ := hev_5; omega
    have ht := OMA_IntAbund_H4R1H2.tail_bound_5' hn hs heq hd_5 h46
    rw [show σ 1 (5 ^ 46) = 177635683940025046467781066894531 from by
      exact OMA_IntAbund_H4R1H2.sigma_pp_val OMA_IntAbund_H4R1H2.prime_5 (by norm_num)] at ht
    have hgt : OMA_IntAbund_H4R1H2.B < 5 ^ 46 * (177635683940025046467781066894531) := by norm_num
    omega
  have hcases : n.factorization 5 = 2 ∨ n.factorization 5 = 4 ∨ n.factorization 5 = 6 ∨
      n.factorization 5 = 8 ∨ n.factorization 5 = 10 ∨ n.factorization 5 = 12 ∨
      n.factorization 5 = 14 ∨ n.factorization 5 = 16 ∨ n.factorization 5 = 18 ∨
      n.factorization 5 = 20 ∨ n.factorization 5 = 22 ∨ n.factorization 5 = 24 ∨
      n.factorization 5 = 26 ∨ n.factorization 5 = 28 ∨ n.factorization 5 = 30 ∨
      n.factorization 5 = 32 ∨ n.factorization 5 = 34 ∨ n.factorization 5 = 36 ∨
      n.factorization 5 = 38 ∨ n.factorization 5 = 40 ∨ n.factorization 5 = 42 ∨
      n.factorization 5 = 44 := by
    obtain ⟨k, hk⟩ := hev_5; omega
  rcases hcases with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact OMA_IntAbund_H4R1H2.case_e5_2 n hn hB h2 h3 heq hs hnot3 hd_5 h7n h
  · exact OMA_IntAbund_H4R1H2.case_e5_4 n hn hB h2 h3 heq hs hnot3 hd_5 h7n h
  · exact OMA_IntAbund_H4R1H2.case_e5_6 n hn hB h2 h3 heq hs hnot3 hd_5 h7n h
  · exact OMA_IntAbund_H4R1H2.case_e5_8 n hn hB h2 h3 heq hs hnot3 hd_5 h7n h
  · exact OMA_IntAbund_H4R1H2.case_e5_10 n hn hB h2 h3 heq hs hnot3 hd_5 h7n h
  · exact OMA_IntAbund_H4R1H2.case_e5_12 n hn hB h2 h3 heq hs hnot3 hd_5 h7n h
  · exact OMA_IntAbund_H4R1H2.case_e5_14 n hn hB h2 h3 heq hs hnot3 hd_5 h7n h
  · exact OMA_IntAbund_H4R1H2.case_e5_16 n hn hB h2 h3 heq hs hnot3 hd_5 h7n h
  · exact OMA_IntAbund_H4R1H2.case_e5_18 n hn hB h2 h3 heq hs hnot3 hd_5 h7n h
  · exact OMA_IntAbund_H4R1H2.case_e5_20 n hn hB h2 h3 heq hs hnot3 hd_5 h7n h
  · exact OMA_IntAbund_H4R1H2.case_e5_22 n hn hB h2 h3 heq hs hnot3 hd_5 h7n h
  · exact OMA_IntAbund_H4R1H2.case_e5_24 n hn hB h2 h3 heq hs hnot3 hd_5 h7n h
  · exact OMA_IntAbund_H4R1H2.case_e5_26 n hn hB h2 h3 heq hs hnot3 hd_5 h7n h
  · exact OMA_IntAbund_H4R1H2.case_e5_28 n hn hB h2 h3 heq hs hnot3 hd_5 h7n h
  · exact OMA_IntAbund_H4R1H2.case_e5_30 n hn hB h2 h3 heq hs hnot3 hd_5 h7n h
  · exact OMA_IntAbund_H4R1H2.case_e5_32 n hn hB h2 h3 heq hs hnot3 hd_5 h7n h
  · exact OMA_IntAbund_H4R1H2.case_e5_34 n hn hB h2 h3 heq hs hnot3 hd_5 h7n h
  · exact OMA_IntAbund_H4R1H2.case_e5_36 n hn hB h2 h3 heq hs hnot3 hd_5 h7n h
  · exact OMA_IntAbund_H4R1H2.case_e5_38 n hn hB h2 h3 heq hs hnot3 hd_5 h7n h
  · exact OMA_IntAbund_H4R1H2.case_e5_40 n hn hB h2 h3 heq hs hnot3 hd_5 h7n h
  · exact OMA_IntAbund_H4R1H2.case_e5_42 n hn hB h2 h3 heq hs hnot3 hd_5 h7n h
  · exact OMA_IntAbund_H4R1H2.case_e5_44 n hn hB h2 h3 heq hs hnot3 hd_5 h7n h
end
