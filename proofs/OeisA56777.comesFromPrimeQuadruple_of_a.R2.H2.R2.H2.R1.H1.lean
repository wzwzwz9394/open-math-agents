import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R2_H2_R1

-- Step OeisA56777.comesFromPrimeQuadruple_of_a.R2.H2.R2.H2.R1.H1: hypothesis H1 of reduction OeisA56777.comesFromPrimeQuadruple_of_a.R2.H2.R2.H2.R1
-- Credit: @huurou
-- H1 := ∀ p q M : ℕ, ∀ h : ℤ,     p.Prime → q.Prime → p ≠ q → 5 ≤ p → 5 ≤ q →     (h = 12 ∨ h = -12) →     (M : ℤ) = (p : ℤ) ^ 2 * q + h →     5 ≤ M.primeFactorsList.length →     ¬ 2 ∣ M → ¬ p ∣ M →     (p : ℤ) * totient M + ((p : ℤ) ^ 2 * (p - 1) - h) = (p - 1) * M →     (p : ℤ) ^ 2 * σ 1 M = ((p : ℤ) ^ 2 + p + 1) * M + ((p : ℤ) ^ 2 * (p ^ 2 + p + 1) - (p + 1) * h) →     (Nat.gcd M (totient M) : ℤ) ∣ ((p : ℤ) ^ 2 * (p - 1) - h) →     q < p ^ 2 → False

open scoped ArithmeticFunction.sigma

namespace OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R2_H2_R1

private def phiSigmaGap (n : ℕ) : ℤ :=
  (n : ℤ) ^ 2 - (n.totient : ℤ) * (σ 1 n : ℤ)

private lemma phiSigmaGap_prime_power {p : ℕ} (hp : p.Prime) (k : ℕ) :
    phiSigmaGap (p ^ (k + 1)) = (p : ℤ) ^ k := by
  have hp₁ : 1 ≤ p := hp.one_lt.le
  have hpow : 1 ≤ p ^ (k + 1 + 1) := Nat.one_le_pow _ _ hp.pos
  have hσ := sigma_one_prime_pow_ge_mul (a := k + 1) hp
  zify [hp₁, hpow] at hσ
  have hφ : ((p ^ (k + 1)).totient : ℤ) = (p : ℤ) ^ k * ((p : ℤ) - 1) := by
    rw [Nat.totient_prime_pow_succ hp, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp₁]
    norm_num
  unfold phiSigmaGap
  push_cast
  rw [hφ]
  linear_combination -(p : ℤ) ^ k * hσ

-- 素数冪での評価を、互いに素な積に対して組み合わせる。
private lemma phiSigmaGap_bound (r n : ℕ) (hn : 0 < n)
    (hr : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → r ≤ ℓ) :
    0 ≤ phiSigmaGap n ∧ (r : ℤ) * phiSigmaGap n ≤ (n : ℤ) * ((σ 1 n : ℤ) - n) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [phiSigmaGap]
  | prime_pow p e hp he =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    have hrp : (r : ℤ) ≤ p := by
      exact_mod_cast hr p hp (dvd_pow_self p (Nat.succ_ne_zero k))
    have hsum : 1 ≤ ∑ i ∈ Finset.range (k + 1), p ^ i := by
      simpa using (Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.succ_pos k) : 0 ∈ Finset.range (k + 1)))
    have hproper : 1 ≤ (σ 1 (p ^ (k + 1)) : ℤ) - ((p ^ (k + 1) : ℕ) : ℤ) := by
      rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Nat.cast_add]
      simpa only [add_sub_cancel_right] using (show (1 : ℤ) ≤
        ((∑ i ∈ Finset.range (k + 1), p ^ i : ℕ) : ℤ) by exact_mod_cast hsum)
    rw [phiSigmaGap_prime_power hp k]
    refine ⟨by positivity, ?_⟩
    calc
      (r : ℤ) * (p : ℤ) ^ k ≤ (p : ℤ) * (p : ℤ) ^ k :=
        mul_le_mul_of_nonneg_right hrp (by positivity)
      _ = ((p ^ (k + 1) : ℕ) : ℤ) * 1 := by push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hproper (by positivity)
  | coprime a b ha hb hab iha ihb =>
    obtain ⟨ha₀, ha₁⟩ := iha (by omega) fun ℓ hℓ hd =>
      hr ℓ hℓ (dvd_mul_of_dvd_left hd b)
    obtain ⟨hb₀, hb₁⟩ := ihb (by omega) fun ℓ hℓ hd =>
      hr ℓ hℓ (dvd_mul_of_dvd_right hd a)
    have hσa : (a : ℤ) ≤ σ 1 a := by
      exact_mod_cast sigma_one_ge_self (n := a) (by omega)
    have hσb : (b : ℤ) ≤ σ 1 b := by
      exact_mod_cast sigma_one_ge_self (n := b) (by omega)
    have hta : (a.totient : ℤ) * (σ 1 a : ℤ) ≤ (a : ℤ) ^ 2 := sub_nonneg.mp ha₀
    have htb : (b.totient : ℤ) * (σ 1 b : ℤ) ≤ (b : ℤ) ^ 2 := sub_nonneg.mp hb₀
    have hprod := mul_le_mul hta htb (by positivity) (sq_nonneg (a : ℤ))
    have herror := mul_nonneg ha₀ hb₀
    have hproper := mul_nonneg (mul_nonneg (show 0 ≤ (a : ℤ) by positivity)
      (show 0 ≤ (b : ℤ) by positivity)) (mul_nonneg (sub_nonneg.mpr hσa) (sub_nonneg.mpr hσb))
    have hsumA := mul_le_mul_of_nonneg_left ha₁ (sq_nonneg (b : ℤ))
    have hsumB := mul_le_mul_of_nonneg_left hb₁ (sq_nonneg (a : ℤ))
    have hsumE := mul_nonneg (show 0 ≤ (r : ℤ) by positivity) herror
    unfold phiSigmaGap at hsumA hsumB hsumE ⊢
    rw [Nat.totient_mul hab, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hab]
    push_cast
    constructor
    · nlinarith only [hprod]
    · nlinarith only [hsumA, hsumB, hsumE, hproper]

private lemma impossible_larger_q {p q r m h : ℤ} (hp : 5 ≤ p) (hr : 5 ≤ r)
    (hpGap : r + 2 ≤ p) (hqGap : r + 2 ≤ q)
    (hh₁ : -12 ≤ h) (hh₂ : h ≤ 12) (hm : m = p ^ 2 * q + h)
    (hmin : r ^ 5 ≤ m) (htot : m ≤ r * (p * (p + q - 1))) : False := by
  have hp₀ : 0 ≤ p := by omega
  have hq₀ : 0 ≤ q := by omega
  have hr₀ : 0 ≤ r := by omega
  have hrel : p * ((p - r) * (q - r) - r * (r - 1)) ≤ 12 := by
    nlinarith only [hm, htot, hh₁]
  have hprod : (p - r) * (q - r) ≤ r * (r - 1) + 2 := by
    by_contra! htoo
    have hthree : 3 ≤ (p - r) * (q - r) - r * (r - 1) := by omega
    nlinarith only [hrel, mul_le_mul_of_nonneg_left hthree hp₀, hp]
  have h2p := mul_le_mul_of_nonneg_right (show 2 ≤ q - r by omega)
    (show 0 ≤ p - r by omega)
  have h2q := mul_le_mul_of_nonneg_right (show 2 ≤ p - r by omega)
    (show 0 ≤ q - r by omega)
  have hpoly := mul_nonneg (show 0 ≤ r - 5 by omega) (show 0 ≤ r + 2 by omega)
  have h3p : 3 * p ≤ 2 * r ^ 2 := by nlinarith only [hprod, h2p, hpoly]
  have h3q : 3 * q ≤ 2 * r ^ 2 := by nlinarith only [hprod, h2q, hpoly]
  have hsmall : p ≤ 2 * r ∨ q ≤ 2 * r := by
    by_contra! hn
    obtain ⟨hp', hq'⟩ := hn
    have hmul := mul_le_mul (show r ≤ p - r by omega) (show r ≤ q - r by omega)
      hr₀ (show 0 ≤ p - r by omega)
    nlinarith only [hprod, hmul, hr]
  have hpq : 3 * (p * q) ≤ 4 * r ^ 3 := by
    rcases hsmall with hp' | hq'
    · nlinarith only [mul_le_mul hp' h3q (by omega : 0 ≤ 3 * q)
        (by omega : 0 ≤ 2 * r)]
    · nlinarith only [mul_le_mul h3p hq' hq₀ (by positivity : 0 ≤ 2 * r ^ 2)]
  have hsize := mul_le_mul h3p hpq (by positivity : 0 ≤ 3 * (p * q))
    (by positivity : 0 ≤ 2 * r ^ 2)
  have hr5 : (5 : ℤ) ^ 5 ≤ r ^ 5 := by gcongr
  nlinarith only [hsize, hr5, hmin, hm, hh₂]

private lemma impossible_smaller_q {p q r m h : ℤ} (hp : 5 ≤ p) (hq : 5 ≤ q)
    (hqGap : q + 2 ≤ r) (hh : h ≤ 12) (hm : m = p ^ 2 * q + h)
    (hmin : r ^ 5 ≤ m)
    (hcompat :
      r * (p ^ 4 + p * q ^ 2 - p - h * (q + 2 * p + 1)) ≤
        m * ((p + 1) * (q + 1) + p ^ 2)) : False := by
  have hp₀ : 0 ≤ p := by omega
  have hq₀ : 0 ≤ q := by omega
  have hr₀ : 0 ≤ r := by omega
  have hq2 : q ^ 2 ≤ p := by
    by_contra! hp'
    have hp2 : p ^ 2 ≤ (q ^ 2) ^ 2 := by gcongr
    have htop := mul_le_mul_of_nonneg_right hp2 hq₀
    have hbot : (q + 2) ^ 5 ≤ r ^ 5 := by gcongr
    nlinarith only [htop, hbot, hm, hh, hmin, hq, sq_nonneg q,
      show 0 ≤ q ^ 3 by positivity, show 0 ≤ q ^ 4 by positivity]
  have hp25 : 25 ≤ p := hq2.trans' (by nlinarith only [hq, sq_nonneg (q - 5)])
  have h5q : 5 * q ≤ p := by
    nlinarith only [hq2, mul_nonneg (show 0 ≤ q - 5 by omega) hq₀]
  have h4q : 4 * q + 4 ≤ p := by
    nlinarith only [hq2, mul_nonneg (show 0 ≤ q - 5 by omega)
      (show 0 ≤ q + 1 by omega)]
  let B := (p + 1) * (q + 1) + p ^ 2
  let D := p ^ 4 + p * q ^ 2 - p - h * (q + 2 * p + 1)
  change r * D ≤ m * B at hcompat
  have hB' : 4 * B ≤ 4 * p ^ 2 + 5 * p * q := by
    dsimp [B]
    nlinarith only [h4q, mul_nonneg (show 0 ≤ q - 5 by omega) hp₀]
  have hB : 4 * B ≤ 5 * p ^ 2 := by
    nlinarith only [hB', mul_le_mul_of_nonneg_left h5q hp₀]
  have hD : p ^ 4 - 37 * p ≤ D := by
    dsimp [D]
    have hterm := mul_le_mul_of_nonneg_right hh (show 0 ≤ q + 2 * p + 1 by omega)
    nlinarith only [hterm, h4q, hq, show 0 ≤ p * q ^ 2 by positivity]
  have hM : m ≤ p ^ 2 * q + 12 := by omega
  have hMB : 4 * (m * B) ≤ 4 * p ^ 4 * q + 5 * p ^ 4 + 60 * p ^ 2 := by
    have h₁ := mul_le_mul_of_nonneg_right hM (show 0 ≤ 4 * B by dsimp [B]; positivity)
    have h₂ := mul_le_mul_of_nonneg_left hB' (show 0 ≤ p ^ 2 * q by positivity)
    have h₃ := mul_le_mul_of_nonneg_left hq2 (show 0 ≤ 5 * p ^ 3 by positivity)
    have h₄ := mul_le_mul_of_nonneg_left hB (show 0 ≤ (12 : ℤ) by norm_num)
    nlinarith only [h₁, h₂, h₃, h₄]
  have hp2 : 625 ≤ p ^ 2 := by nlinarith only [hp25, sq_nonneg (p - 25)]
  have hp4 : 625 * p ^ 2 ≤ p ^ 4 := by
    nlinarith only [mul_le_mul_of_nonneg_right hp2 (sq_nonneg p)]
  have hD₀ : 0 ≤ p ^ 4 - 37 * p := by nlinarith only [hp4, hp25, sq_nonneg (p - 1)]
  have hRD := mul_le_mul hqGap hD hD₀ hr₀
  have hlast := mul_le_mul_of_nonneg_left (show q + 2 ≤ p by omega)
    (show 0 ≤ 148 * p by positivity)
  have hpos : 0 < p ^ 2 := by positivity
  nlinarith only [hcompat, hMB, hRD, hlast, hp4, hpos]

private lemma not_three_dvd {p q M : ℕ} {h : ℤ} (hp : p.Prime) (hq : q.Prime)
    (hp₅ : 5 ≤ p) (hq₅ : 5 ≤ q) (hh : h = 12 ∨ h = -12)
    (hM : (M : ℤ) = (p : ℤ) ^ 2 * q + h) : ¬ 3 ∣ M := by
  intro h3
  have hM₃ : (3 : ℤ) ∣ (M : ℤ) := by exact_mod_cast h3
  have hh₃ : (3 : ℤ) ∣ h := by rcases hh with rfl | rfl <;> decide
  have hprod := dvd_sub hM₃ hh₃
  rw [hM, add_sub_cancel_right] at hprod
  have hnat : 3 ∣ p ^ 2 * q := by exact_mod_cast hprod
  rcases Nat.prime_three.dvd_mul.mp hnat with hp₃ | hq₃
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (Nat.prime_three.dvd_of_dvd_pow hp₃)
    omega
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hq₃
    omega

private lemma not_q_dvd {p q M : ℕ} {h : ℤ} (hq : q.Prime)
    (hq₅ : 5 ≤ q) (hh : h = 12 ∨ h = -12)
    (hM : (M : ℤ) = (p : ℤ) ^ 2 * q + h) : ¬ q ∣ M := by
  intro hd
  have hM_q : (q : ℤ) ∣ (M : ℤ) := by exact_mod_cast hd
  have hprod : (q : ℤ) ∣ (p : ℤ) ^ 2 * q := dvd_mul_left _ _
  have hh_q := dvd_sub hM_q hprod
  rw [hM, add_sub_cancel_left] at hh_q
  have h12 : q ∣ 12 := by
    rcases hh with hh | hh
    · rw [hh] at hh_q
      exact_mod_cast hh_q
    · rw [hh, dvd_neg] at hh_q
      exact_mod_cast hh_q
  have hmul : q ∣ 3 * 2 ^ 2 := h12
  rcases hq.dvd_mul.mp hmul with h₃ | h₂
  · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h₃
    omega
  · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h₂)
    omega

end OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R2_H2_R1

open OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R2_H2_R1 in
theorem OMA.solution : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R2_H2_R1.H1 := by
  intro p q M h hp hq _ hp₅ hq₅ hh hM hlen hnot₂ hnot_p hφ hσ _ hqp
  have hpZ : (5 : ℤ) ≤ p := by exact_mod_cast hp₅
  have hqZ : (5 : ℤ) ≤ q := by exact_mod_cast hq₅
  have hp₀ : (0 : ℤ) < p := by omega
  have hh₁ : -12 ≤ h := by rcases hh with rfl | rfl <;> norm_num
  have hh₂ : h ≤ 12 := by rcases hh with rfl | rfl <;> norm_num
  have hm₁ : 1 < M := by
    by_contra! hm
    interval_cases M <;> simp at hlen
  have hA : (M : ℤ) - (M.totient : ℤ) = (p : ℤ) * (p + q - 1) := by
    apply mul_left_cancel₀ hp₀.ne'
    linear_combination -hφ + hM
  have hB : (σ 1 M : ℤ) - (M : ℤ) = ((p : ℤ) + 1) * (q + 1) + (p : ℤ) ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hp₀.ne')
    linear_combination hσ + ((p : ℤ) + 1) * hM
  have hD : phiSigmaGap M =
      (p : ℤ) ^ 4 + (p : ℤ) * (q : ℤ) ^ 2 - p - h * (q + 2 * (p : ℤ) + 1) := by
    unfold phiSigmaGap
    have hφ' : (M.totient : ℤ) = (M : ℤ) - (p : ℤ) * (p + q - 1) := by linarith [hA]
    have hσ' : (σ 1 M : ℤ) = (M : ℤ) + (((p : ℤ) + 1) * (q + 1) + (p : ℤ) ^ 2) := by
      linarith [hB]
    rw [hφ', hσ', hM]
    ring
  set r := M.minFac with hrdef
  have hrp : r.Prime := Nat.minFac_prime (by omega)
  have hr_dvd : r ∣ M := Nat.minFac_dvd M
  have hnot₃ := not_three_dvd hp hq hp₅ hq₅ hh hM
  have hr₅ : 5 ≤ r := by
    by_contra! hsmall
    have htwo := hrp.two_le
    interval_cases r
    · exact hnot₂ hr_dvd
    · exact hnot₃ hr_dvd
    · norm_num at hrp
  have hrZ : (5 : ℤ) ≤ r := by exact_mod_cast hr₅
  have hmin : (r : ℤ) ^ 5 ≤ (M : ℤ) := by
    exact_mod_cast minFac_pow_le_of_length_ge (show M ≠ 0 by omega) hlen
  have htot : (M : ℤ) ≤ (r : ℤ) * ((p : ℤ) * (p + q - 1)) := by
    rw [← hA]
    have h := le_mul_defect hrp hr_dvd
    zify [Nat.totient_le M] at h
    exact h
  have hrlt : r < p := by
    by_contra! hpr
    have hppow : (p : ℤ) ^ 5 ≤ (r : ℤ) ^ 5 := by exact_mod_cast (Nat.pow_le_pow_left hpr 5)
    have hpqZ : (q : ℤ) < (p : ℤ) ^ 2 := by exact_mod_cast hqp
    have htop := mul_le_mul_of_nonneg_left hpqZ.le (sq_nonneg (p : ℤ))
    have hp4 : (5 : ℤ) ^ 4 ≤ (p : ℤ) ^ 4 := by gcongr
    have hbot := mul_le_mul_of_nonneg_right hpZ (by positivity : 0 ≤ (p : ℤ) ^ 4)
    nlinarith only [hppow, hmin, hp4, htop, hbot, hM, hh₂]
  have hrq : r ≠ q := fun he => not_q_dvd hq hq₅ hh hM (he ▸ hr_dvd)
  have hp_odd := hp.eq_two_or_odd.resolve_left (by omega)
  have hq_odd := hq.eq_two_or_odd.resolve_left (by omega)
  have hr_odd := hrp.eq_two_or_odd.resolve_left (by omega)
  rcases lt_or_gt_of_ne hrq with hrq' | hqr'
  · have hpgap : (r : ℤ) + 2 ≤ p := by exact_mod_cast (show r + 2 ≤ p by omega)
    have hqgap : (r : ℤ) + 2 ≤ q := by exact_mod_cast (show r + 2 ≤ q by omega)
    exact impossible_larger_q hpZ hrZ hpgap hqgap hh₁ hh₂ hM hmin htot
  · have hqgap : (q : ℤ) + 2 ≤ r := by exact_mod_cast (show q + 2 ≤ r by omega)
    have hcompat := (phiSigmaGap_bound r M (by omega)
      (fun _ hℓ hd => Nat.minFac_le_of_dvd hℓ.two_le hd)).2
    rw [hD, hB] at hcompat
    exact impossible_smaller_q hpZ hqZ hqgap hh₂ hM hmin hcompat

