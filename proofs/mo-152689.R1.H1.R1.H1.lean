import OMAReductions.R_mo_152689_R1_H1_R1

-- Step mo-152689.R1.H1.R1.H1: hypothesis H1 of reduction mo-152689.R1.H1.R1
-- Credit: @dchaplinsky
-- H1 := ∀ (a : ℕ → ℤ) (A B C : ℤ), A ≠ B → A ≠ C → B ≠ C →     (∀ i < 48, a i = A ∨ a i = B ∨ a i = C) →     (∀ s k : ℕ, 1 ≤ k → k ≤ 45 → s+k ≤ 48 →       ∃ m : ℤ, (∑ i ∈ range k, a (s+i)) = (k:ℤ)*m^2) →     ∀ i < 48, a i = a 47

namespace TestTernary

/- Victor Wang, MathOverflow 152689, question 2.
In each interval, record the proportions of the first two symbols.
Their image under a fixed affine map gives the average. Four equally
spaced points force that map to be constant along a direction. A second
progression after projection can then force two symbols to be equal.
The table is checked and proved exhaustive below. -/
-- Source: https://mathoverflow.net/questions/152689
-- Integer descent by @nitdaman, https://github.com/lefttosolve2/open-math-agents/pull/852
-- Adaptation by @UlteriorAI, through four_sq_equal
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/mo-152689.R1.lean#L15-L743 (via LTS Wiki)

private lemma sq_mod_two (n : ℕ) : n ^ 2 % 2 = n % 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [sq, Nat.mul_mod, h]

private lemma sq_mod_four_of_odd {n : ℕ} (h : n % 2 = 1) : n ^ 2 % 4 = 1 := by
  obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
  rw [hk]
  have h1 : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
  rw [h1]
  omega

private lemma sq_mod_four_of_even {n : ℕ} (h : n % 2 = 0) : n ^ 2 % 4 = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
  rw [hk]
  have h1 : (2 * k) ^ 2 = 4 * (k * k) := by ring
  rw [h1]
  omega

private lemma coprime_mul_eq_mul_pos {A B C D : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (_hD : 0 < D) (hAB : Nat.Coprime A B) (hCD : Nat.Coprime C D) (heq : A * B = C * D) :
    ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      A = a * b ∧ B = c * d ∧ C = a * c ∧ D = b * d ∧
      Nat.Coprime a b ∧ Nat.Coprime a d ∧ Nat.Coprime b c ∧ Nat.Coprime c d := by
  set a := Nat.gcd A C
  have ha_pos : 0 < a := Nat.gcd_pos_of_pos_left C hA
  obtain ⟨b, hb⟩ := Nat.gcd_dvd_left A C
  obtain ⟨c, hc⟩ := Nat.gcd_dvd_right A C
  have hb_pos : 0 < b := by
    by_contra h
    have : b = 0 := by omega
    rw [this, mul_zero] at hb
    omega
  have hc_pos : 0 < c := by
    by_contra h
    have : c = 0 := by omega
    rw [this, mul_zero] at hc
    omega
  have hbc : Nat.Coprime b c := by
    have hgcd : Nat.gcd (a * b) (a * c) = a := by rw [← hb, ← hc]
    rw [Nat.gcd_mul_left] at hgcd
    have h1 : a * Nat.gcd b c = a * 1 := by simpa using hgcd
    exact Nat.eq_of_mul_eq_mul_left ha_pos h1
  have hmul : b * B = c * D := by
    have h1 : a * (b * B) = a * (c * D) := by
      calc a * (b * B) = (a * b) * B := by ring
        _ = A * B := by rw [← hb]
        _ = C * D := heq
        _ = (a * c) * D := by rw [hc]
        _ = a * (c * D) := by ring
    exact Nat.eq_of_mul_eq_mul_left ha_pos h1
  obtain ⟨d, hd⟩ := hbc.symm.dvd_of_dvd_mul_left ⟨D, hmul⟩
  have hd_pos : 0 < d := by
    by_contra h
    have : d = 0 := by omega
    rw [this, mul_zero] at hd
    omega
  have hD_eq : D = b * d := by
    have h1 : c * D = c * (b * d) := by
      calc c * D = b * B := hmul.symm
        _ = b * (c * d) := by rw [hd]
        _ = c * (b * d) := by ring
    exact Nat.eq_of_mul_eq_mul_left hc_pos h1
  have hab : Nat.Coprime a b := by
    rw [hc, hD_eq] at hCD
    exact (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hCD).1).1
  have had : Nat.Coprime a d := by
    rw [hb, hd] at hAB
    exact (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hAB).1).2
  have hcd : Nat.Coprime c d := by
    rw [hc, hD_eq] at hCD
    exact (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hCD).2).2
  exact ⟨a, b, c, d, ha_pos, hb_pos, hc_pos, hd_pos, hb, hd, hc, hD_eq, hab, had, hbc, hcd⟩

private lemma isSquare_of_coprime_mul_eq_sq_left {x y z : ℕ} (hxy : Nat.Coprime x y)
    (heq : x * y = z ^ 2) : ∃ u : ℕ, x = u ^ 2 := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  · set u := Nat.gcd x z
    have hx_pos : 0 < x := Nat.pos_of_ne_zero hx
    have hu_pos : 0 < u := Nat.gcd_pos_of_pos_left z hx_pos
    obtain ⟨x', hx'⟩ := Nat.gcd_dvd_left x z
    obtain ⟨z', hz'⟩ := Nat.gcd_dvd_right x z
    have hx'_pos : 0 < x' := by
      by_contra h; have : x' = 0 := by omega
      rw [this, mul_zero] at hx'; omega
    have hcop_xz : Nat.Coprime x' z' := by
      have hgcd : Nat.gcd (u * x') (u * z') = u := by rw [← hx', ← hz']
      rw [Nat.gcd_mul_left] at hgcd
      exact Nat.eq_of_mul_eq_mul_left hu_pos (by simpa using hgcd)
    have hmul : x' * y = u * z' ^ 2 := by
      have h1 : u * (x' * y) = u * (u * z' ^ 2) := by
        calc u * (x' * y) = (u * x') * y := by ring
          _ = x * y := by rw [← hx']
          _ = z ^ 2 := heq
          _ = (u * z') ^ 2 := by rw [hz']
          _ = u * (u * z' ^ 2) := by ring
      exact Nat.eq_of_mul_eq_mul_left hu_pos h1
    have hx'_dvd_u : x' ∣ u := (hcop_xz.pow_right 2).dvd_of_dvd_mul_right ⟨y, hmul.symm⟩
    obtain ⟨k, hk⟩ := hx'_dvd_u
    have hy_eq : y = k * z' ^ 2 := by
      have h1 : x' * y = x' * (k * z' ^ 2) := by rw [hmul, hk]; ring
      exact Nat.eq_of_mul_eq_mul_left hx'_pos h1
    have hk_dvd_x : k ∣ x := ⟨x' * x', by change x = u * x' at hx'; rw [hx', hk]; ring⟩
    have hk_dvd_y : k ∣ y := ⟨z' ^ 2, hy_eq⟩
    have hk1 : k = 1 := by
      have hkg : k ∣ Nat.gcd x y := Nat.dvd_gcd hk_dvd_x hk_dvd_y
      rw [hxy.gcd_eq_one] at hkg
      exact Nat.dvd_one.mp hkg
    refine ⟨u, ?_⟩
    change x = u * x' at hx'
    rw [hx', hk, hk1, mul_one, sq]

private lemma coprime_mul_eq_sq {x y z : ℕ} (hxy : Nat.Coprime x y) (heq : x * y = z ^ 2) :
    ∃ u v : ℕ, x = u ^ 2 ∧ y = v ^ 2 ∧ Nat.Coprime u v := by
  obtain ⟨u, hx⟩ := isSquare_of_coprime_mul_eq_sq_left hxy heq
  obtain ⟨v, hy⟩ := isSquare_of_coprime_mul_eq_sq_left hxy.symm (by rwa [mul_comm])
  have huv : Nat.Coprime u v := by
    rw [hx, hy, sq, sq] at hxy
    exact (Nat.coprime_mul_iff_left.mp (Nat.coprime_mul_iff_right.mp hxy).1).1
  exact ⟨u, v, hx, hy, huv⟩

private lemma coprime_half_sum_diff {m n : ℕ} (hmn : Nat.Coprime m n) (hsame : m % 2 = n % 2)
    (hlt : n < m) : Nat.Coprime ((m + n) / 2) ((m - n) / 2) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  have hp1 : p ∣ (m + n) / 2 := hpdvd.trans (Nat.gcd_dvd_left _ _)
  have hp2 : p ∣ (m - n) / 2 := hpdvd.trans (Nat.gcd_dvd_right _ _)
  have hpm : p ∣ m := by
    have : (m + n) / 2 + (m - n) / 2 = m := by omega
    rw [← this]; exact dvd_add hp1 hp2
  have hpn : p ∣ n := by
    have : (m + n) / 2 - (m - n) / 2 = n := by omega
    rw [← this]; exact Nat.dvd_sub hp1 hp2
  have hpg : p ∣ Nat.gcd m n := Nat.dvd_gcd hpm hpn
  rw [hmn.gcd_eq_one] at hpg
  exact hp.not_dvd_one hpg

private lemma coprime_sq_add_four_sq {a d : ℕ} (had : Nat.Coprime a d) :
    Nat.Coprime (a ^ 2 + d ^ 2) (4 * a ^ 2 + d ^ 2) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  have hp1 : p ∣ a ^ 2 + d ^ 2 := hpdvd.trans (Nat.gcd_dvd_left _ _)
  have hp2 : p ∣ 4 * a ^ 2 + d ^ 2 := hpdvd.trans (Nat.gcd_dvd_right _ _)
  have hp3a : p ∣ 3 * a ^ 2 := by
    have hsub : 4 * a ^ 2 + d ^ 2 - (a ^ 2 + d ^ 2) = 3 * a ^ 2 := by omega
    rw [← hsub]
    exact Nat.dvd_sub hp2 hp1
  rcases hp.dvd_mul.mp hp3a with hp3 | hpa2
  · have hp_eq : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp3
    subst hp_eq
    have hmod : (a ^ 2 + d ^ 2) % 3 = 0 := Nat.mod_eq_zero_of_dvd hp1
    have hsq : (a ^ 2 + d ^ 2) % 3 = ((a % 3) ^ 2 + (d % 3) ^ 2) % 3 := by
      simp [sq, Nat.add_mod, Nat.mul_mod]
    rw [hsq] at hmod
    have ha3 : 3 ∣ a := by
      rw [Nat.dvd_iff_mod_eq_zero]
      have ha_cases : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
      have hd_cases : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
      rcases ha_cases with ha | ha | ha <;> rcases hd_cases with hd | hd | hd <;>
        (simp [ha, hd] at hmod; try omega)
    have hd3 : 3 ∣ d := by
      rw [Nat.dvd_iff_mod_eq_zero]
      have ha_cases : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
      have hd_cases : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
      rcases ha_cases with ha | ha | ha <;> rcases hd_cases with hd | hd | hd <;>
        (simp [ha, hd] at hmod; try omega)
    have h3 : 3 ∣ Nat.gcd a d := Nat.dvd_gcd ha3 hd3
    rw [had.gcd_eq_one] at h3
    omega
  · have hpa : p ∣ a := hp.dvd_of_dvd_pow hpa2
    have hpd2 : p ∣ d ^ 2 := by
      have hsub : a ^ 2 + d ^ 2 - a ^ 2 = d ^ 2 := by omega
      rw [← hsub]
      exact Nat.dvd_sub hp1 hpa2
    have hpd : p ∣ d := hp.dvd_of_dvd_pow hpd2
    have hpg : p ∣ Nat.gcd a d := Nat.dvd_gcd hpa hpd
    rw [had.gcd_eq_one] at hpg
    exact hp.not_dvd_one hpg

private lemma eq_of_coprime_mul_eq {x y u v : ℕ} (hxy : Nat.Coprime x y) (huv : Nat.Coprime u v)
    (heq : x * u = y * v) : x = v ∧ y = u := by
  have hxv : x ∣ v := hxy.dvd_of_dvd_mul_left ⟨u, heq.symm⟩
  have hvx : v ∣ x := huv.symm.dvd_of_dvd_mul_right ⟨y, by rw [mul_comm v y, ← heq]⟩
  have h1 : x = v := Nat.dvd_antisymm hxv hvx
  have hyu : y ∣ u := hxy.symm.dvd_of_dvd_mul_left ⟨v, heq⟩
  have huy : u ∣ y := huv.dvd_of_dvd_mul_right ⟨x, by rw [mul_comm u x, heq]⟩
  exact ⟨h1, Nat.dvd_antisymm hyu huy⟩

private lemma system_S_to_P {A B C D : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (hAB_lt : B < A) (hAB : Nat.Coprime A B) (hCD : Nat.Coprime C D)
    (hsq : A ^ 2 + D ^ 2 = C ^ 2 + B ^ 2) (hmul : A * B = 2 * C * D) :
    ∃ a d b c : ℕ, 0 < a ∧ 0 < d ∧ Nat.Coprime a d ∧
      a ^ 2 + d ^ 2 = b ^ 2 ∧ 4 * a ^ 2 + d ^ 2 = c ^ 2 ∧ c ≤ A := by
  have h2AB : 2 ∣ A * B := ⟨C * D, by linarith⟩
  rcases Nat.prime_two.dvd_mul.mp h2AB with ⟨A', hA'⟩ | ⟨B', hB'⟩
  · have hA'_pos : 0 < A' := by omega
    have hA'B : Nat.Coprime A' B := by
      rw [hA'] at hAB
      exact (Nat.coprime_mul_iff_left.mp hAB).2
    have hmul' : A' * B = C * D := by nlinarith
    obtain ⟨a, b, c, d, ha, hb, hc, hd, hA'eq, hBeq, hCeq, hDeq, _, had, hbc, _⟩ :=
      coprime_mul_eq_mul_pos hA'_pos hB hC hD hA'B hCD hmul'
    have hpoly : b ^ 2 * (4 * a ^ 2 + d ^ 2) = c ^ 2 * (a ^ 2 + d ^ 2) := by
      rw [hA', hA'eq, hBeq, hCeq, hDeq] at hsq
      zify at hsq ⊢
      linear_combination hsq
    have hcop1 : Nat.Coprime (b ^ 2) (c ^ 2) := hbc.pow 2 2
    have hcop2 : Nat.Coprime (4 * a ^ 2 + d ^ 2) (a ^ 2 + d ^ 2) :=
      (coprime_sq_add_four_sq had).symm
    obtain ⟨h1, h2⟩ := eq_of_coprime_mul_eq hcop1 hcop2 hpoly
    refine ⟨a, d, b, c, ha, hd, had, h1.symm, h2.symm, ?_⟩
    have hcB : c ≤ B := by
      rw [hBeq]
      exact Nat.le_mul_of_pos_right c hd
    omega
  · have hB'_pos : 0 < B' := by omega
    have hAB' : Nat.Coprime A B' := by
      rw [hB'] at hAB
      exact (Nat.coprime_mul_iff_right.mp hAB).2
    have hmul' : A * B' = C * D := by nlinarith
    obtain ⟨a, b, c, d, ha, hb, hc, hd, hAeq, hB'eq, hCeq, hDeq, _, had, hbc, _⟩ :=
      coprime_mul_eq_mul_pos hA hB'_pos hC hD hAB' hCD hmul'
    have hpoly : b ^ 2 * (a ^ 2 + d ^ 2) = c ^ 2 * (a ^ 2 + 4 * d ^ 2) := by
      rw [hB', hAeq, hB'eq, hCeq, hDeq] at hsq
      zify at hsq ⊢
      linear_combination hsq
    have hcop1 : Nat.Coprime (b ^ 2) (c ^ 2) := hbc.pow 2 2
    have hcop2 : Nat.Coprime (a ^ 2 + d ^ 2) (a ^ 2 + 4 * d ^ 2) := by
      have h := coprime_sq_add_four_sq had.symm
      rwa [add_comm (d ^ 2) (a ^ 2), add_comm (4 * d ^ 2) (a ^ 2)] at h
    obtain ⟨h1, h2⟩ := eq_of_coprime_mul_eq hcop1 hcop2 hpoly
    refine ⟨d, a, c, b, hd, ha, had.symm, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · rw [hAeq]
      exact Nat.le_mul_of_pos_left b ha

private lemma system_P_odd_step {a d b c : ℕ} (ha : 0 < a) (hd : 0 < d) (had : Nat.Coprime a d)
    (hdeven : ¬ 2 ∣ d) (hb : a ^ 2 + d ^ 2 = b ^ 2) (hc : 4 * a ^ 2 + d ^ 2 = c ^ 2) :
    ∃ a1 d1 b1 c1 : ℕ, 0 < a1 ∧ 0 < d1 ∧ Nat.Coprime a1 d1 ∧
      a1 ^ 2 + d1 ^ 2 = b1 ^ 2 ∧ 4 * a1 ^ 2 + d1 ^ 2 = c1 ^ 2 ∧ c1 < c := by
  have hd_odd : d % 2 = 1 := by omega
  have haeven : 2 ∣ a := by
    by_contra haodd
    have ha_odd : a % 2 = 1 := by omega
    have h1 := sq_mod_four_of_odd ha_odd
    have h2 := sq_mod_four_of_odd hd_odd
    have hbm : b ^ 2 % 4 = 2 := by rw [← hb]; omega
    rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
    · have := sq_mod_four_of_even hb0; omega
    · have := sq_mod_four_of_odd hb1; omega
  obtain ⟨a', ha'⟩ := haeven
  have ha'_pos : 0 < a' := by omega
  have ha2_mod : a ^ 2 % 2 = 0 := by
    rw [ha']
    have h2 : (2 * a') ^ 2 = 2 * (2 * a' ^ 2) := by ring
    omega
  have hb_odd : b % 2 = 1 := by
    have h1 : b ^ 2 % 2 = 1 := by rw [← hb, Nat.add_mod, ha2_mod, sq_mod_two, hd_odd]
    rw [sq_mod_two] at h1; exact h1
  have hc_odd : c % 2 = 1 := by
    have h1 : c ^ 2 % 2 = 1 := by
      rw [← hc, Nat.add_mod]
      have h4 : (4 * a ^ 2) % 2 = 0 := by omega
      rw [h4, sq_mod_two, hd_odd]
    rw [sq_mod_two] at h1; exact h1
  have hdb : d < b := by nlinarith
  have hdc : d < c := by nlinarith
  have hbd_cop : Nat.Coprime b d := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpb : p ∣ b := hpdvd.trans (Nat.gcd_dvd_left _ _)
    have hpd : p ∣ d := hpdvd.trans (Nat.gcd_dvd_right _ _)
    have hpa2 : p ∣ a ^ 2 := by
      have hsub : b ^ 2 - d ^ 2 = a ^ 2 := by omega
      rw [← hsub]
      exact Nat.dvd_sub (dvd_pow hpb (by norm_num)) (dvd_pow hpd (by norm_num))
    have hpa : p ∣ a := hp.dvd_of_dvd_pow hpa2
    have hpg : p ∣ Nat.gcd a d := Nat.dvd_gcd hpa hpd
    rw [had.gcd_eq_one] at hpg
    exact hp.not_dvd_one hpg
  have hcd_cop : Nat.Coprime c d := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpc : p ∣ c := hpdvd.trans (Nat.gcd_dvd_left _ _)
    have hpd : p ∣ d := hpdvd.trans (Nat.gcd_dvd_right _ _)
    have hpne2 : p ≠ 2 := by intro h2; subst h2; exact hdeven hpd
    have hp4a2 : p ∣ 4 * a ^ 2 := by
      have hsub : c ^ 2 - d ^ 2 = 4 * a ^ 2 := by omega
      rw [← hsub]
      exact Nat.dvd_sub (dvd_pow hpc (by norm_num)) (dvd_pow hpd (by norm_num))
    have hpa2 : p ∣ a ^ 2 := by
      rcases hp.dvd_mul.mp hp4a2 with hp4 | hpa2
      · have : p ∣ 2 := hp.dvd_of_dvd_pow (by simpa using hp4 : p ∣ 2 ^ 2)
        exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this) hpne2
      · exact hpa2
    have hpa : p ∣ a := hp.dvd_of_dvd_pow hpa2
    have hpg : p ∣ Nat.gcd a d := Nat.dvd_gcd hpa hpd
    rw [had.gcd_eq_one] at hpg
    exact hp.not_dvd_one hpg
  have hxy1_cop : Nat.Coprime ((b + d) / 2) ((b - d) / 2) :=
    coprime_half_sum_diff hbd_cop (by omega) hdb
  have hxy1_mul : ((b + d) / 2) * ((b - d) / 2) = a' ^ 2 := by
    set x1 := (b + d) / 2
    set y1 := (b - d) / 2
    have h1 : 2 * x1 = b + d := by omega
    have h2 : 2 * y1 = b - d := by omega
    zify [hdb.le] at h1 h2 hb ha' ⊢
    have h4 : 4 * ((x1 : ℤ) * (y1 : ℤ)) = 4 * ((a' : ℤ) ^ 2) := by
      calc 4 * ((x1 : ℤ) * (y1 : ℤ))
          = (2 * (x1 : ℤ)) * (2 * (y1 : ℤ)) := by ring
        _ = ((b : ℤ) + (d : ℤ)) * ((b : ℤ) - (d : ℤ)) := by rw [h1, h2]
        _ = (b : ℤ) ^ 2 - (d : ℤ) ^ 2 := by ring
        _ = (a : ℤ) ^ 2 := by linarith only [hb]
        _ = (2 * (a' : ℤ)) ^ 2 := by rw [ha']
        _ = 4 * ((a' : ℤ) ^ 2) := by ring
    linarith only [h4]
  obtain ⟨p, q, hp_eq, hq_eq, hpq_cop⟩ := coprime_mul_eq_sq hxy1_cop hxy1_mul
  have hp_pos : 0 < p := by
    by_contra h; have : p = 0 := by omega
    rw [this] at hp_eq; omega
  have hq_pos : 0 < q := by
    by_contra h; have : q = 0 := by omega
    rw [this] at hq_eq; omega
  have ha'_pq : a' = p * q := by
    have hsq : a' ^ 2 = (p * q) ^ 2 := by
      calc a' ^ 2 = ((b + d) / 2) * ((b - d) / 2) := hxy1_mul.symm
        _ = p ^ 2 * q ^ 2 := by rw [hp_eq, hq_eq]
        _ = (p * q) ^ 2 := by ring
    exact (Nat.pow_left_inj (by norm_num : 2 ≠ 0)).mp hsq
  have hxy2_cop : Nat.Coprime ((c + d) / 2) ((c - d) / 2) :=
    coprime_half_sum_diff hcd_cop (by omega) hdc
  have hxy2_mul : ((c + d) / 2) * ((c - d) / 2) = a ^ 2 := by
    set x2 := (c + d) / 2
    set y2 := (c - d) / 2
    have h1 : 2 * x2 = c + d := by omega
    have h2 : 2 * y2 = c - d := by omega
    zify [hdc.le] at h1 h2 hc ⊢
    have h4 : 4 * ((x2 : ℤ) * (y2 : ℤ)) = 4 * ((a : ℤ) ^ 2) := by
      calc 4 * ((x2 : ℤ) * (y2 : ℤ))
          = (2 * (x2 : ℤ)) * (2 * (y2 : ℤ)) := by ring
        _ = ((c : ℤ) + (d : ℤ)) * ((c : ℤ) - (d : ℤ)) := by rw [h1, h2]
        _ = (c : ℤ) ^ 2 - (d : ℤ) ^ 2 := by ring
        _ = 4 * ((a : ℤ) ^ 2) := by linarith only [hc]
    linarith only [h4]
  obtain ⟨u, v, hu_eq, hv_eq, huv_cop⟩ := coprime_mul_eq_sq hxy2_cop hxy2_mul
  have hu_pos : 0 < u := by
    by_contra h; have : u = 0 := by omega
    rw [this] at hu_eq; omega
  have hv_pos : 0 < v := by
    by_contra h; have : v = 0 := by omega
    rw [this] at hv_eq; omega
  have ha_uv : a = u * v := by
    have hsq : a ^ 2 = (u * v) ^ 2 := by
      calc a ^ 2 = ((c + d) / 2) * ((c - d) / 2) := hxy2_mul.symm
        _ = u ^ 2 * v ^ 2 := by rw [hu_eq, hv_eq]
        _ = (u * v) ^ 2 := by ring
    exact (Nat.pow_left_inj (by norm_num : 2 ≠ 0)).mp hsq
  have hp2_sub_q2 : p ^ 2 = q ^ 2 + d := by omega
  have hu2_sub_v2 : u ^ 2 = v ^ 2 + d := by omega
  have huv_lt : v < u := by
    have : v ^ 2 < u ^ 2 := by omega
    nlinarith only [this]
  have hS_sq : u ^ 2 + q ^ 2 = p ^ 2 + v ^ 2 := by omega
  have hS_mul : u * v = 2 * p * q := by linarith only [ha', ha'_pq, ha_uv]
  obtain ⟨a1, d1, b1, c1, ha1, hd1, had1, hb1, hc1, hc1_le⟩ :=
    system_S_to_P hu_pos hv_pos hp_pos hq_pos huv_lt huv_cop hpq_cop hS_sq hS_mul
  have hu_lt_c : u < c := by
    have huc : u ^ 2 + v ^ 2 = c := by omega
    have hu_le : u ≤ u ^ 2 := Nat.le_self_pow (by norm_num : 2 ≠ 0) u
    have hv_pos2 : 0 < v ^ 2 := by positivity
    omega
  exact ⟨a1, d1, b1, c1, ha1, hd1, had1, hb1, hc1, lt_of_le_of_lt hc1_le hu_lt_c⟩

private lemma no_system_P :
    ∀ c : ℕ, ∀ a d b : ℕ, 0 < a → 0 < d → Nat.Coprime a d →
      a ^ 2 + d ^ 2 = b ^ 2 → 4 * a ^ 2 + d ^ 2 = c ^ 2 → False := by
  intro c
  induction c using Nat.strong_induction_on with
  | h c ih =>
    intro a d b ha hd had hb hc
    have hbc : b < c := by nlinarith
    by_cases hdeven : 2 ∣ d
    · obtain ⟨e, he⟩ := hdeven
      have he_pos : 0 < e := by omega
      have hc2 : 2 ∣ c := by
        have h2c2 : 2 ∣ c ^ 2 := ⟨2 * a ^ 2 + 2 * e ^ 2, by rw [← hc, he]; ring⟩
        exact Nat.prime_two.dvd_of_dvd_pow h2c2
      obtain ⟨f, hf⟩ := hc2
      have hea : Nat.Coprime e a := by
        rw [he] at had
        exact (Nat.coprime_mul_iff_right.mp had).2.symm
      have hf_eq : e ^ 2 + a ^ 2 = f ^ 2 := by nlinarith
      have hb_eq : 4 * e ^ 2 + a ^ 2 = b ^ 2 := by nlinarith
      exact ih b hbc e a f he_pos ha hea hf_eq hb_eq
    · obtain ⟨a1, d1, b1, c1, ha1, hd1, had1, hb1, hc1, hlt⟩ :=
        system_P_odd_step ha hd had hdeven hb hc
      exact ih c1 hlt a1 d1 b1 ha1 hd1 had1 hb1 hc1

private lemma no_system_S {A B C D : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (hAB_lt : B < A) (hAB : Nat.Coprime A B) (hCD : Nat.Coprime C D)
    (hsq : A ^ 2 + D ^ 2 = C ^ 2 + B ^ 2) (hmul : A * B = 2 * C * D) : False := by
  obtain ⟨a, d, b, c, ha, hd, had, hb, hc, _⟩ :=
    system_S_to_P hA hB hC hD hAB_lt hAB hCD hsq hmul
  exact no_system_P c a d b ha hd had hb hc

private lemma no_R_S_T_U {R S T U : ℕ} (hR : 0 < R) (hS : 0 < S) (_hT : 0 < T) (hU : 0 < U)
    (hRU : Nat.Coprime R U) (hTS : Nat.Coprime T S)
    (heq1 : T ^ 2 = S ^ 2 + 2 * R * U) (heq2 : R ^ 2 = U ^ 2 + T * S) : False := by
  have hTS_same : T % 2 = S % 2 := by
    have h1 : T ^ 2 % 2 = S ^ 2 % 2 := by
      have h2 : 2 * R * U = 2 * (R * U) := by ring
      rw [heq1, h2]; omega
    rw [sq_mod_two, sq_mod_two] at h1
    exact h1
  have hS_lt_T : S < T := by nlinarith
  have hU_lt_R : U < R := by nlinarith
  set α := (T + S) / 2
  set β := (T - S) / 2
  have hα_pos : 0 < α := by omega
  have hβ_pos : 0 < β := by omega
  have hαβ_cop : Nat.Coprime α β := coprime_half_sum_diff hTS hTS_same hS_lt_T
  have h1 : 2 * α = T + S := by omega
  have h2 : 2 * β = T - S := by omega
  have hS_sq : R ^ 2 + β ^ 2 = α ^ 2 + U ^ 2 := by
    zify [hS_lt_T.le] at h1 h2 heq2 ⊢
    nlinarith
  have hS_mul : R * U = 2 * α * β := by
    zify [hS_lt_T.le] at h1 h2 heq1 ⊢
    nlinarith
  exact no_system_S hR hU hα_pos hβ_pos hU_lt_R hRU hαβ_cop hS_sq hS_mul

private lemma no_sq_eq_two_mul_sq : ∀ x y : ℕ, 0 < x → y ^ 2 = 2 * x ^ 2 → False := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro y hx heq
    have hy2 : 2 ∣ y := Nat.prime_two.dvd_of_dvd_pow (n := 2) ⟨x ^ 2, heq⟩
    obtain ⟨y', rfl⟩ := hy2
    have hx2 : 2 ∣ x := Nat.prime_two.dvd_of_dvd_pow (n := 2) ⟨y' ^ 2, by linarith⟩
    obtain ⟨x', rfl⟩ := hx2
    have hx'_pos : 0 < x' := by omega
    exact ih x' (by omega) y' hx'_pos (by linarith)

private lemma no_four_odd_coprime_squares_ap {w1 x1 y1 z1 d1 : ℕ} (hd1 : 0 < d1)
    (hw1_pos : 0 < w1) (hwx_cop : Nat.Coprime w1 x1)
    (hw1_odd : w1 % 2 = 1) (hx1_odd : x1 % 2 = 1) (hy1_odd : y1 % 2 = 1) (hz1_odd : z1 % 2 = 1)
    (hx1_eq : x1 ^ 2 = w1 ^ 2 + d1) (hy1_eq : y1 ^ 2 = x1 ^ 2 + d1)
    (hz1_eq : z1 ^ 2 = y1 ^ 2 + d1) : False := by
  have hw1_lt_y1 : w1 < y1 := by nlinarith
  have hx1_lt_z1 : x1 < z1 := by nlinarith
  have hwy_cop : Nat.Coprime w1 y1 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpw : p ∣ w1 := hpdvd.trans (Nat.gcd_dvd_left _ _)
    have hpy : p ∣ y1 := hpdvd.trans (Nat.gcd_dvd_right _ _)
    have hpne2 : p ≠ 2 := by intro h2; subst h2; omega
    have hp2d1 : p ∣ 2 * d1 := by
      have hsub : y1 ^ 2 - w1 ^ 2 = 2 * d1 := by omega
      rw [← hsub]
      exact Nat.dvd_sub (dvd_pow hpy (by norm_num)) (dvd_pow hpw (by norm_num))
    have hpd1 : p ∣ d1 := by
      rcases hp.dvd_mul.mp hp2d1 with hp2 | hpd1
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2) hpne2
      · exact hpd1
    have hpx2 : p ∣ x1 ^ 2 := by
      rw [hx1_eq]
      exact dvd_add (dvd_pow hpw (by norm_num)) hpd1
    have hpx : p ∣ x1 := hp.dvd_of_dvd_pow hpx2
    have hpg : p ∣ Nat.gcd w1 x1 := Nat.dvd_gcd hpw hpx
    rw [hwx_cop.gcd_eq_one] at hpg
    exact hp.not_dvd_one hpg
  have hxz_cop : Nat.Coprime x1 z1 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpx : p ∣ x1 := hpdvd.trans (Nat.gcd_dvd_left _ _)
    have hpz : p ∣ z1 := hpdvd.trans (Nat.gcd_dvd_right _ _)
    have hpne2 : p ≠ 2 := by intro h2; subst h2; omega
    have hp2d1 : p ∣ 2 * d1 := by
      have hsub : z1 ^ 2 - x1 ^ 2 = 2 * d1 := by omega
      rw [← hsub]
      exact Nat.dvd_sub (dvd_pow hpz (by norm_num)) (dvd_pow hpx (by norm_num))
    have hpd1 : p ∣ d1 := by
      rcases hp.dvd_mul.mp hp2d1 with hp2 | hpd1
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2) hpne2
      · exact hpd1
    have hpw2 : p ∣ w1 ^ 2 := by
      have hsub : x1 ^ 2 - d1 = w1 ^ 2 := by omega
      rw [← hsub]
      exact Nat.dvd_sub (dvd_pow hpx (by norm_num)) hpd1
    have hpw : p ∣ w1 := hp.dvd_of_dvd_pow hpw2
    have hpg : p ∣ Nat.gcd w1 x1 := Nat.dvd_gcd hpw hpx
    rw [hwx_cop.gcd_eq_one] at hpg
    exact hp.not_dvd_one hpg
  set A0 := (y1 + w1) / 2
  set B0 := (y1 - w1) / 2
  set P0 := (z1 + x1) / 2
  set Q0 := (z1 - x1) / 2
  have hA0_pos : 0 < A0 := by omega
  have hB0_pos : 0 < B0 := by omega
  have hP0_pos : 0 < P0 := by omega
  have hQ0_pos : 0 < Q0 := by omega
  have hAB0_cop : Nat.Coprime A0 B0 := coprime_half_sum_diff hwy_cop.symm (by omega) hw1_lt_y1
  have hPQ0_cop : Nat.Coprime P0 Q0 := coprime_half_sum_diff hxz_cop.symm (by omega) hx1_lt_z1
  have hA0B0_eq : A0 * B0 = P0 * Q0 := by
    have h1 : 2 * A0 = y1 + w1 := by omega
    have h2 : 2 * B0 = y1 - w1 := by omega
    have h3 : 2 * P0 = z1 + x1 := by omega
    have h4 : 2 * Q0 = z1 - x1 := by omega
    zify [hw1_lt_y1.le, hx1_lt_z1.le] at h1 h2 h3 h4 hx1_eq hy1_eq hz1_eq ⊢
    have h4eq : 4 * ((A0 : ℤ) * (B0 : ℤ)) = 4 * ((P0 : ℤ) * (Q0 : ℤ)) := by
      calc 4 * ((A0 : ℤ) * (B0 : ℤ))
          = (2 * (A0 : ℤ)) * (2 * (B0 : ℤ)) := by ring
        _ = ((y1 : ℤ) + (w1 : ℤ)) * ((y1 : ℤ) - (w1 : ℤ)) := by rw [h1, h2]
        _ = (y1 : ℤ) ^ 2 - (w1 : ℤ) ^ 2 := by ring
        _ = (z1 : ℤ) ^ 2 - (x1 : ℤ) ^ 2 := by linarith only [hx1_eq, hy1_eq, hz1_eq]
        _ = ((z1 : ℤ) + (x1 : ℤ)) * ((z1 : ℤ) - (x1 : ℤ)) := by ring
        _ = (2 * (P0 : ℤ)) * (2 * (Q0 : ℤ)) := by rw [← h3, ← h4]
        _ = 4 * ((P0 : ℤ) * (Q0 : ℤ)) := by ring
    linarith only [h4eq]
  have hsq_rel : ((A0 : ℤ) ^ 2 + (B0 : ℤ) ^ 2) = ((P0 : ℤ) - (Q0 : ℤ)) ^ 2 := by
    have h1 : 2 * (A0 : ℤ) = (y1 : ℤ) + (w1 : ℤ) := by omega
    have h2 : 2 * (B0 : ℤ) = (y1 : ℤ) - (w1 : ℤ) := by omega
    have h3 : 2 * (P0 : ℤ) = (z1 : ℤ) + (x1 : ℤ) := by omega
    have h4 : 2 * (Q0 : ℤ) = (z1 : ℤ) - (x1 : ℤ) := by omega
    have h5 : (y1 : ℤ) ^ 2 + (w1 : ℤ) ^ 2 = 2 * (x1 : ℤ) ^ 2 := by
      have : y1 ^ 2 + w1 ^ 2 = 2 * x1 ^ 2 := by omega
      exact_mod_cast this
    have h4eq : 4 * ((A0 : ℤ) ^ 2 + (B0 : ℤ) ^ 2) = 4 * ((P0 : ℤ) - (Q0 : ℤ)) ^ 2 := by
      calc 4 * ((A0 : ℤ) ^ 2 + (B0 : ℤ) ^ 2)
          = (2 * (A0 : ℤ)) ^ 2 + (2 * (B0 : ℤ)) ^ 2 := by ring
        _ = ((y1 : ℤ) + (w1 : ℤ)) ^ 2 + ((y1 : ℤ) - (w1 : ℤ)) ^ 2 := by rw [h1, h2]
        _ = 2 * ((y1 : ℤ) ^ 2 + (w1 : ℤ) ^ 2) := by ring
        _ = 4 * (x1 : ℤ) ^ 2 := by linarith only [h5]
        _ = (2 * (x1 : ℤ)) ^ 2 := by ring
        _ = (2 * (P0 : ℤ) - 2 * (Q0 : ℤ)) ^ 2 := by rw [h3, h4]; ring
        _ = 4 * ((P0 : ℤ) - (Q0 : ℤ)) ^ 2 := by ring
    linarith only [h4eq]
  obtain ⟨r, s, t, u, hr, hs, ht, hu, hA0_eq, hB0_eq, hP0_eq, hQ0_eq, _, hru, hst, _⟩ :=
    coprime_mul_eq_mul_pos hA0_pos hB0_pos hP0_pos hQ0_pos hAB0_cop hPQ0_cop hA0B0_eq
  have hmaster : ((r : ℤ) ^ 2 - (u : ℤ) ^ 2) * ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) =
      2 * (r : ℤ) * (s : ℤ) * (t : ℤ) * (u : ℤ) := by
    have hA0z : (A0 : ℤ) = (r : ℤ) * (s : ℤ) := by exact_mod_cast hA0_eq
    have hB0z : (B0 : ℤ) = (t : ℤ) * (u : ℤ) := by exact_mod_cast hB0_eq
    have hP0z : (P0 : ℤ) = (r : ℤ) * (t : ℤ) := by exact_mod_cast hP0_eq
    have hQ0z : (Q0 : ℤ) = (s : ℤ) * (u : ℤ) := by exact_mod_cast hQ0_eq
    rw [hA0z, hB0z, hP0z, hQ0z] at hsq_rel
    linear_combination -hsq_rel
  have hcop_ru_diff : IsCoprime ((r : ℤ) * (u : ℤ)) ((r : ℤ) ^ 2 - (u : ℤ) ^ 2) := by
    have h1 : IsCoprime (r : ℤ) (u : ℤ) := by exact_mod_cast hru.isCoprime
    have hr_diff : IsCoprime (r : ℤ) ((r : ℤ) ^ 2 - (u : ℤ) ^ 2) := by
      have h2 : IsCoprime (r : ℤ) (-(u : ℤ) ^ 2) := (h1.pow_right).neg_right
      simpa [sub_eq_add_neg, sq] using h2.add_mul_right_right (r : ℤ)
    have hu_diff : IsCoprime (u : ℤ) ((r : ℤ) ^ 2 - (u : ℤ) ^ 2) := by
      have h2 : IsCoprime (u : ℤ) ((r : ℤ) ^ 2) := h1.symm.pow_right
      simpa [sub_eq_add_neg, sq] using h2.add_mul_right_right (-(u : ℤ))
    exact hr_diff.mul_left hu_diff
  have hcop_ts_diff : IsCoprime ((t : ℤ) * (s : ℤ)) ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) := by
    have h1 : IsCoprime (t : ℤ) (s : ℤ) := by exact_mod_cast hst.symm.isCoprime
    have ht_diff : IsCoprime (t : ℤ) ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) := by
      have h2 : IsCoprime (t : ℤ) (-(s : ℤ) ^ 2) := (h1.pow_right).neg_right
      simpa [sub_eq_add_neg, sq] using h2.add_mul_right_right (t : ℤ)
    have hs_diff : IsCoprime (s : ℤ) ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) := by
      have h2 : IsCoprime (s : ℤ) ((t : ℤ) ^ 2) := h1.symm.pow_right
      simpa [sub_eq_add_neg, sq] using h2.add_mul_right_right (-(s : ℤ))
    exact ht_diff.mul_left hs_diff
  have hru_dvd : (r : ℤ) * (u : ℤ) ∣ (t : ℤ) ^ 2 - (s : ℤ) ^ 2 := by
    have h1 : (r : ℤ) * (u : ℤ) ∣ ((r : ℤ) ^ 2 - (u : ℤ) ^ 2) * ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) :=
      ⟨2 * (s : ℤ) * (t : ℤ), by linarith⟩
    exact hcop_ru_diff.dvd_of_dvd_mul_left h1
  have hts_dvd : (t : ℤ) * (s : ℤ) ∣ (r : ℤ) ^ 2 - (u : ℤ) ^ 2 := by
    have h1 : (t : ℤ) * (s : ℤ) ∣ ((r : ℤ) ^ 2 - (u : ℤ) ^ 2) * ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) :=
      ⟨2 * (r : ℤ) * (u : ℤ), by linarith⟩
    exact hcop_ts_diff.dvd_of_dvd_mul_right h1
  obtain ⟨k1, hk1⟩ := hru_dvd
  obtain ⟨k2, hk2⟩ := hts_dvd
  have hprod_k : k1 * k2 = 2 := by
    have hrstu : (0 : ℤ) < (r : ℤ) * (s : ℤ) * (t : ℤ) * (u : ℤ) := by positivity
    have h1 : (k1 * k2) * ((r : ℤ) * (s : ℤ) * (t : ℤ) * (u : ℤ)) =
        2 * ((r : ℤ) * (s : ℤ) * (t : ℤ) * (u : ℤ)) := by
      calc (k1 * k2) * ((r : ℤ) * (s : ℤ) * (t : ℤ) * (u : ℤ))
          = ((t : ℤ) * (s : ℤ) * k2) * ((r : ℤ) * (u : ℤ) * k1) := by ring
        _ = ((r : ℤ) ^ 2 - (u : ℤ) ^ 2) * ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) := by rw [← hk1, ← hk2]
        _ = 2 * ((r : ℤ) * (s : ℤ) * (t : ℤ) * (u : ℤ)) := by linarith
    exact mul_right_cancel₀ hrstu.ne' h1
  have hk_cases : (k1 = 2 ∧ k2 = 1) ∨ (k1 = 1 ∧ k2 = 2) ∨
      (k1 = -2 ∧ k2 = -1) ∨ (k1 = -1 ∧ k2 = -2) := by
    have hk1_dvd : k1 ∣ 2 := ⟨k2, hprod_k.symm⟩
    have hle : k1.natAbs ≤ 2 := Nat.le_of_dvd (by norm_num) (Int.natAbs_dvd_natAbs.mpr hk1_dvd)
    have hne0 : k1 ≠ 0 := by intro h0; rw [h0, zero_mul] at hprod_k; omega
    have hcases : k1 = 1 ∨ k1 = 2 ∨ k1 = -1 ∨ k1 = -2 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · right; left; exact ⟨rfl, by omega⟩
    · left; exact ⟨rfl, by omega⟩
    · right; right; right; exact ⟨rfl, by omega⟩
    · right; right; left; exact ⟨rfl, by omega⟩
  rcases hk_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact no_R_S_T_U hr hs ht hu hru hst.symm (by zify; linarith) (by zify; linarith)
  · exact no_R_S_T_U ht hu hr hs hst.symm hru (by zify; linarith) (by zify; linarith)
  · exact no_R_S_T_U hu ht hs hr hru.symm hst (by zify; linarith) (by zify; linarith)
  · exact no_R_S_T_U hs hr hu ht hst hru.symm (by zify; linarith) (by zify; linarith)

private lemma no_four_squares_ap {w x y z d : ℕ} (hd : 0 < d)
    (hx : x ^ 2 = w ^ 2 + d) (hy : y ^ 2 = x ^ 2 + d) (hz : z ^ 2 = y ^ 2 + d) : False := by
  have hw_pos : 0 < w := by
    by_contra h
    have hw0 : w = 0 := by omega
    subst hw0
    have hx_pos : 0 < x := by nlinarith
    exact no_sq_eq_two_mul_sq x y hx_pos (by linarith)
  set g := Nat.gcd w x
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left x hw_pos
  obtain ⟨w1, hw1⟩ := Nat.gcd_dvd_left w x
  obtain ⟨x1, hx1⟩ := Nat.gcd_dvd_right w x
  have hg2_pos : 0 < g ^ 2 := by positivity
  have hwx_eq : g ^ 2 * x1 ^ 2 = g ^ 2 * w1 ^ 2 + d := by
    calc g ^ 2 * x1 ^ 2 = (g * x1) ^ 2 := by ring
      _ = x ^ 2 := by rw [← hx1]
      _ = w ^ 2 + d := hx
      _ = (g * w1) ^ 2 + d := by rw [hw1]
      _ = g ^ 2 * w1 ^ 2 + d := by ring
  have hle : w1 ^ 2 ≤ x1 ^ 2 := by nlinarith
  have hd_dvd : g ^ 2 ∣ d := by
    refine ⟨x1 ^ 2 - w1 ^ 2, ?_⟩
    zify [hle] at hwx_eq ⊢
    linarith
  obtain ⟨d1, hd1⟩ := hd_dvd
  have hgy2 : g ^ 2 ∣ y ^ 2 := ⟨x1 ^ 2 + d1, by rw [hy, hx1, hd1]; ring⟩
  have hgy : g ∣ y := (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hgy2
  obtain ⟨y1, hy1⟩ := hgy
  have hgz2 : g ^ 2 ∣ z ^ 2 := ⟨y1 ^ 2 + d1, by rw [hz, hy1, hd1]; ring⟩
  have hgz : g ∣ z := (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hgz2
  obtain ⟨z1, hz1⟩ := hgz
  have hd1_pos : 0 < d1 := by nlinarith
  have hx1_eq : x1 ^ 2 = w1 ^ 2 + d1 := by
    have : g ^ 2 * x1 ^ 2 = g ^ 2 * (w1 ^ 2 + d1) := by rw [hwx_eq, hd1]; ring
    exact Nat.eq_of_mul_eq_mul_left hg2_pos this
  have hy1_eq : y1 ^ 2 = x1 ^ 2 + d1 := by
    have : g ^ 2 * y1 ^ 2 = g ^ 2 * (x1 ^ 2 + d1) := by
      calc g ^ 2 * y1 ^ 2 = (g * y1) ^ 2 := by ring
        _ = y ^ 2 := by rw [← hy1]
        _ = x ^ 2 + d := hy
        _ = (g * x1) ^ 2 + g ^ 2 * d1 := by rw [hx1, hd1]
        _ = g ^ 2 * (x1 ^ 2 + d1) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg2_pos this
  have hz1_eq : z1 ^ 2 = y1 ^ 2 + d1 := by
    have : g ^ 2 * z1 ^ 2 = g ^ 2 * (y1 ^ 2 + d1) := by
      calc g ^ 2 * z1 ^ 2 = (g * z1) ^ 2 := by ring
        _ = z ^ 2 := by rw [← hz1]
        _ = y ^ 2 + d := hz
        _ = (g * y1) ^ 2 + g ^ 2 * d1 := by rw [hy1, hd1]
        _ = g ^ 2 * (y1 ^ 2 + d1) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg2_pos this
  have hwx_cop : Nat.Coprime w1 x1 := by
    have hgcd : Nat.gcd (g * w1) (g * x1) = g := by rw [← hw1, ← hx1]
    rw [Nat.gcd_mul_left] at hgcd
    exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using hgcd)
  have hw1_pos : 0 < w1 := by
    by_contra h; have : w1 = 0 := by omega
    rw [this, mul_zero] at hw1; omega
  have hd1_even : d1 % 2 = 0 := by
    by_contra hdodd
    have hwx_odd : w1 % 2 = 1 ∨ x1 % 2 = 1 := by
      by_contra h
      have h2g : 2 ∣ Nat.gcd w1 x1 := Nat.dvd_gcd (by omega) (by omega)
      rw [hwx_cop.gcd_eq_one] at h2g; omega
    rcases hwx_odd with hw_odd | hx_odd
    · have hy_odd : y1 % 2 = 1 := by
        have h1 : y1 ^ 2 % 2 = 1 := by
          have : y1 ^ 2 = w1 ^ 2 + 2 * d1 := by linarith
          rw [this, Nat.add_mod, sq_mod_two, hw_odd]; omega
        rwa [sq_mod_two] at h1
      have h1 := sq_mod_four_of_odd hw_odd
      have h2 := sq_mod_four_of_odd hy_odd
      have h3 : y1 ^ 2 = w1 ^ 2 + 2 * d1 := by linarith
      omega
    · have hz_odd : z1 % 2 = 1 := by
        have h1 : z1 ^ 2 % 2 = 1 := by
          have : z1 ^ 2 = x1 ^ 2 + 2 * d1 := by linarith
          rw [this, Nat.add_mod, sq_mod_two, hx_odd]; omega
        rwa [sq_mod_two] at h1
      have h1 := sq_mod_four_of_odd hx_odd
      have h2 := sq_mod_four_of_odd hz_odd
      have h3 : z1 ^ 2 = x1 ^ 2 + 2 * d1 := by linarith
      omega
  have hw1_odd : w1 % 2 = 1 := by
    by_contra h
    have hw2 : w1 % 2 = 0 := by omega
    have hx2 : x1 % 2 = 0 := by
      have h1 : x1 ^ 2 % 2 = 0 := by rw [hx1_eq, Nat.add_mod, sq_mod_two, hw2, hd1_even]
      rwa [sq_mod_two] at h1
    have h2g : 2 ∣ Nat.gcd w1 x1 := Nat.dvd_gcd (by omega) (by omega)
    rw [hwx_cop.gcd_eq_one] at h2g; omega
  have hx1_odd : x1 % 2 = 1 := by
    have h1 : x1 ^ 2 % 2 = 1 := by rw [hx1_eq, Nat.add_mod, sq_mod_two, hw1_odd, hd1_even]
    rwa [sq_mod_two] at h1
  have hy1_odd : y1 % 2 = 1 := by
    have h1 : y1 ^ 2 % 2 = 1 := by rw [hy1_eq, Nat.add_mod, sq_mod_two, hx1_odd, hd1_even]
    rwa [sq_mod_two] at h1
  have hz1_odd : z1 % 2 = 1 := by
    have h1 : z1 ^ 2 % 2 = 1 := by rw [hz1_eq, Nat.add_mod, sq_mod_two, hy1_odd, hd1_even]
    rwa [sq_mod_two] at h1
  exact no_four_odd_coprime_squares_ap hd1_pos hw1_pos hwx_cop
    hw1_odd hx1_odd hy1_odd hz1_odd hx1_eq hy1_eq hz1_eq


private theorem four_sq_equal (u v x y : ℤ)
    (h₁ : 2*v^2 = u^2+x^2) (h₂ : 2*x^2 = v^2+y^2) : u^2 = v^2 := by
  have up (a b c e : ℤ) (hab : a^2 < b^2)
      (h₁ : 2*b^2 = a^2+c^2) (h₂ : 2*c^2 = b^2+e^2) : False := by
    let d := (b^2 - a^2).toNat
    have hd : (d : ℤ) = b^2 - a^2 := Int.toNat_of_nonneg (by linarith)
    have hs (t : ℤ) : (t.natAbs : ℤ)^2 = t^2 := by rw [Int.natCast_natAbs, sq_abs]
    apply no_four_squares_ap (w := a.natAbs) (x := b.natAbs) (y := c.natAbs)
      (z := e.natAbs) (d := d)
    · have : 0 < (d : ℤ) := by omega
      exact_mod_cast this
    · exact_mod_cast (show (b.natAbs : ℤ)^2 = (a.natAbs : ℤ)^2 + d by rw [hs, hs, hd]; ring)
    · exact_mod_cast (show (c.natAbs : ℤ)^2 = (b.natAbs : ℤ)^2 + d by rw [hs, hs, hd]; linarith)
    · exact_mod_cast (show (e.natAbs : ℤ)^2 = (c.natAbs : ℤ)^2 + d by rw [hs, hs, hd]; linarith)
  rcases lt_trichotomy (u^2) (v^2) with h | h | h
  · exact (up _ _ _ _ h h₁ h₂).elim
  · exact h
  · exact (up y x v u (by linarith) (by linarith) (by linarith)).elim

open Polynomial Finset

def pack : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + 4*pack n (fun i => f (i+1))

def dig (w i : ℕ) := (w >>> (2*i)) % 4

def amount (w s k c : ℕ) : ℕ :=
  ∑ i ∈ range k, if dig w (s+i) = c then 1 else 0

theorem dig_pack (n : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i < 3)
    (i : ℕ) (hi : i < n) : dig (pack n f) i = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    have h₀ := hf 0 (Nat.zero_lt_succ n)
    cases i with
    | zero =>
      rw [pack, dig, Nat.shiftRight_eq_div_pow, Nat.mul_zero, pow_zero, Nat.div_one]
      omega
    | succ i =>
      have ht := ih (fun j => f (j+1)) (fun j hj => hf (j+1) (by omega)) i (by omega)
      rw [pack, dig, Nat.shiftRight_eq_div_pow, show 2*(i+1) = 2+2*i by omega,
        pow_add, ← Nat.div_div_eq_div_mul]
      rw [show (f 0 + 4*pack n (fun j => f (j+1))) / 2^2 =
        pack n (fun j => f (j+1)) by omega]
      rwa [dig, Nat.shiftRight_eq_div_pow] at ht

theorem pack_lt (n : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i < 3) : pack n f < 4^n := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    have h₀ := hf 0 (Nat.zero_lt_succ n)
    have ht := ih (fun j => f (j+1)) (fun j hj => hf (j+1) (by omega))
    rw [pack, pow_succ]
    omega

theorem amount_sum (w s k : ℕ) (valid : ∀ i < k, dig w (s+i) < 3) (a b c : ℤ) :
    (∑ i ∈ range k, if dig w (s+i) = 0 then a else if dig w (s+i) = 1 then b else c) =
      (k:ℤ)*c + (amount w s k 0:ℤ)*(a-c) + (amount w s k 1:ℤ)*(b-c) := by
  induction k with
  | zero => simp [amount]
  | succ k ih =>
    have hk := valid k (Nat.lt_succ_self k)
    have ht := ih (fun i hi => valid i (by omega))
    have step (r : ℕ) : amount w s (k+1) r =
        amount w s k r + if dig w (s+k) = r then 1 else 0 := by
      simp only [amount, sum_range_succ]
    rw [sum_range_succ, ht, step 0, step 1]
    rcases (show dig w (s+k) = 0 ∨ dig w (s+k) = 1 ∨ dig w (s+k) = 2 by omega) with
      h | h | h <;> simp [h] <;> ring

abbrev Pt := ℤ × ℤ

/-- The first four points form an arithmetic progression with nonzero step.
Either that step already rules out the projection or a second progression
survives after projecting along the step. -/
def testAP (a b c d e f g h : Pt) : Prop :=
  let r := b.1 - a.1
  let s := b.2 - a.2
  2*b.1 = a.1+c.1 ∧ 2*b.2 = a.2+c.2 ∧
  2*c.1 = b.1+d.1 ∧ 2*c.2 = b.2+d.2 ∧
  (r ≠ 0 ∨ s ≠ 0) ∧
  (r = 0 ∨ s = 0 ∨ r+s = 0 ∨
    (r*(2*f.2-e.2-g.2) - s*(2*f.1-e.1-g.1) = 0 ∧
     r*(2*g.2-f.2-h.2) - s*(2*g.1-f.1-h.1) = 0 ∧
     r*(f.2-e.2) - s*(f.1-e.1) ≠ 0))

instance (a b c d e f g h : Pt) : Decidable (testAP a b c d e f g h) := by
  unfold testAP
  infer_instance

def rep (L A u v : ℤ) (p : Pt) : Prop :=
  ∃ m : ℤ, L * m^2 = L * A + p.1 * u + p.2 * v

section
variable (four_sq_equal : ∀ u v x y : ℤ, 2*v^2 = u^2+x^2 → 2*x^2 = v^2+y^2 → u^2=v^2)

include four_sq_equal in
theorem forbidAP (L A u v : ℤ) (nL : L ≠ 0) (nu : u ≠ 0) (nv : v ≠ 0) (ne : u ≠ v)
    (a b c d e f g h : Pt) (ok : testAP a b c d e f g h)
    (ha : rep L A u v a) (hb : rep L A u v b) (hc : rep L A u v c) (hd : rep L A u v d)
    (he : rep L A u v e) (hf : rep L A u v f) (hg : rep L A u v g) (hh : rep L A u v h) :
    False := by
  -- In each projected progression the four squares force a zero first difference.
  have flat (w x y z : Pt)
      (hw : rep L A u v w) (hx : rep L A u v x) (hy : rep L A u v y) (hz : rep L A u v z)
      (h₁ : (2*x.1-w.1-y.1)*u + (2*x.2-w.2-y.2)*v = 0)
      (h₂ : (2*y.1-x.1-z.1)*u + (2*y.2-x.2-z.2)*v = 0) :
      (x.1-w.1)*u + (x.2-w.2)*v = 0 := by
    obtain ⟨i,hi⟩ := hw
    obtain ⟨j,hj⟩ := hx
    obtain ⟨k,hk⟩ := hy
    obtain ⟨l,hl⟩ := hz
    have ij : 2*j^2 = i^2+k^2 := by
      apply mul_left_cancel₀ nL
      linear_combination 2*hj - hi - hk + h₁
    have jk : 2*k^2 = j^2+l^2 := by
      apply mul_left_cancel₀ nL
      linear_combination 2*hk - hj - hl + h₂
    have eq := four_sq_equal i j k l ij jk
    linear_combination hi - hj - L*eq
  obtain ⟨h₁,h₂,h₃,h₄,nz,alt⟩ := ok
  let r := b.1-a.1
  let s := b.2-a.2
  have step : r*u + s*v = 0 := flat a b c d ha hb hc hd
    (by linear_combination u*h₁ + v*h₂)
    (by linear_combination u*h₃ + v*h₄)
  have nr : r ≠ 0 := by
    intro hr
    exact mul_ne_zero (nz.resolve_left (fun h => h hr)) nv (by linear_combination step - u*hr)
  have ns : s ≠ 0 := by
    intro hs
    exact mul_ne_zero nr nu (by linear_combination step - v*hs)
  have nrs : r+s ≠ 0 := by
    intro hrs
    exact mul_ne_zero nr (sub_ne_zero.mpr ne) (by linear_combination step - v*hrs)
  obtain ⟨left,right,det⟩ := ((alt.resolve_left nr).resolve_left ns).resolve_left nrs
  -- The second differences parallel to the first step also project to zero.
  have parallel (x y : ℤ) (hxy : r*y - s*x = 0) : x*u + y*v = 0 := by
    exact (mul_eq_zero.mp (show r*(x*u+y*v) = 0 by
      linear_combination x*step + v*hxy)).resolve_left nr
  have step' := flat e f g h he hf hg hh (parallel _ _ left) (parallel _ _ right)
  apply mul_ne_zero nv det
  linear_combination r*step' - (f.1-e.1)*step
end

/-- Count a digit in the first k base-four places, including leading zeroes.
Splitting on the quotient normalizes the word before each recursive call. -/
def tally : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k+1, w, c =>
    Nat.casesOn (w/4) (tally k 0 c) (fun u => tally k (u+1) c) +
      if w%4 = c then 1 else 0

theorem tally_amount (w s k c : ℕ) :
    tally k (w >>> (2*s)) c = amount w s k c := by
  induction k generalizing s with
  | zero => simp [tally, amount]
  | succ k ih =>
    have step (u : ℕ) :
        tally (k+1) u c = tally k (u/4) c + if u%4 = c then 1 else 0 := by
      rw [tally]
      cases u/4 <;> rfl
    have shift : (w >>> (2*s))/4 = w >>> (2*(s+1)) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
        Nat.mul_add, Nat.mul_one, pow_add]
      rfl
    rw [step, shift, ih, amount, amount, sum_range_succ']
    simp only [dig, add_zero, add_assoc, add_comm 1]
    rfl

/-- A common denominator for all lengths from 1 through 45. -/
def L84 : ℤ := 9419588158802421600

theorem L84_ne : L84 ≠ 0 := by decide +kernel

/-- In a sample index, the low six bits give the start and the next six the length. -/
def sample84 (w z : ℕ) : Pt :=
  let s := z%64
  let k := z/64%64
  let u := w >>> (2*s)
  let r := L84.toNat / k
  ((r * tally k u 0 : ℕ), (r * tally k u 1 : ℕ))

def legit84 (n z : ℕ) : Bool :=
  let s := z%64
  let k := z/64%64
  decide (s+k ≤ n ∧ 1 ≤ k ∧ k ≤ 45)

def Fits84 (n w : ℕ) (a b c : ℤ) : Prop :=
  (∀ i < n, dig w i < 3) ∧
  ∀ s k : ℕ, 1 ≤ k → k ≤ 45 → s+k ≤ n → ∃ m : ℤ,
    (∑ i ∈ range k, if dig w (s+i) = 0 then a else if dig w (s+i) = 1 then b else c) =
      (k:ℤ)*m^2

theorem sample84_spec {n w z : ℕ} {a b c : ℤ} (fit : Fits84 n w a b c)
    (ok : legit84 n z = true) : rep L84 c (a-c) (b-c) (sample84 w z) := by
  let s := z%64
  let k := z/64%64
  have good : s+k ≤ n ∧ 1 ≤ k ∧ k ≤ 45 := of_decide_eq_true ok
  obtain ⟨hn, hk, hu⟩ := good
  obtain ⟨m, hm⟩ := fit.2 s k hk hu hn
  rw [amount_sum w s k (fun i hi => fit.1 (s+i) (by omega)) a b c] at hm
  have denom : ∀ i : Fin 46, 1 ≤ i.val →
      ((L84.toNat / i.val : ℕ) : ℤ) * i.val = L84 := by decide +kernel
  have scale : ((L84.toNat / k : ℕ) : ℤ) * k = L84 := denom ⟨k, by omega⟩ hk
  refine ⟨m, ?_⟩
  simp only [sample84, tally_amount, Nat.cast_mul]
  calc
    L84 * m^2 = ((L84.toNat / k : ℕ) : ℤ) * ((k:ℤ) * m^2) := by
      rw [← mul_assoc, scale]
    _ = _ := by
      rw [← hm, mul_add, mul_add, ← mul_assoc, scale]
      ring

theorem dig_part (w s k i : ℕ) (hi : i < k) :
    dig ((w / 4^s) % 4^k) i = dig w (s+i) := by
  have form (v j : ℕ) : dig v j = v / 4^j % 4 := by
    rw [dig, Nat.shiftRight_eq_div_pow, pow_mul]
    rfl
  have split : (4:ℕ)^k = 4^i * 4^(k-i) := by
    rw [← pow_add, Nat.add_sub_of_le hi.le]
  have hd : (4:ℕ) ∣ 4^(k-i) := dvd_pow_self 4 (by omega)
  rw [form, form, split, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd,
    Nat.div_div_eq_div_mul, pow_add]

theorem fit_part {a b c : ℤ} {w n k s : ℕ} (h : Fits84 n w a b c) (bound : s+k ≤ n) :
    Fits84 k ((w / 4^s) % 4^k) a b c := by
  constructor
  · intro i hi
    rw [dig_part w s k i hi]
    exact h.1 (s+i) (by omega)
  · intro t j hj hu ht
    obtain ⟨m, hm⟩ := h.2 (s+t) j hj hu (by omega)
    refine ⟨m, ?_⟩
    rw [← hm]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [dig_part w s k (t+i) (by omega), Nat.add_assoc]

theorem pack_suffix (f : ℕ → ℕ) (n s : ℕ) (ok : ∀ i < n, f i < 3) (le : s ≤ n) :
    pack (n-s) (fun i => f (s+i)) = pack n f / 4^s := by
  induction s generalizing n f with
  | zero => simp
  | succ s ih =>
    obtain ⟨r,rfl⟩ : ∃ r, n = r+1 := ⟨n-1, by omega⟩
    have h₀ := ok 0 (Nat.zero_lt_succ r)
    have ht := ih (fun i => f (i+1)) r (fun i hi => ok (i+1) (by omega)) (by omega)
    rw [pack, pow_succ' 4 s, ← Nat.div_div_eq_div_mul]
    rw [show (f 0 + 4*pack r (fun i => f (i+1))) / 4 =
      pack r (fun i => f (i+1)) by omega, ← ht]
    simp only [Nat.succ_sub_succ_eq_sub, Nat.succ_add]

/-- A row lists eight intervals. Every field uses twelve bits. -/
def validRow (n w z : ℕ) : Bool :=
  let a := z
  let b := z >>> 12
  let c := z >>> 24
  let d := z >>> 36
  let e := z >>> 48
  let f := z >>> 60
  let g := z >>> 72
  let h := z >>> 84
  legit84 n a && legit84 n b && legit84 n c && legit84 n d &&
  legit84 n e && legit84 n f && legit84 n g && legit84 n h &&
  decide (testAP (sample84 w a) (sample84 w b) (sample84 w c) (sample84 w d)
    (sample84 w e) (sample84 w f) (sample84 w g) (sample84 w h))

/-- Enumerate a consecutive block in the obstruction table. -/
def scan84 (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, i => f i
  | k+1, i => scan84 f k (2*i) && scan84 f k (2*i+1)

def row84 (entries proofs : ℕ → ℕ) (j : ℕ) : Bool :=
  let e := entries j
  validRow (e%64) (e/64) (proofs j)

/-- Matching the first m letters requires only the low 2m bits. -/
def blocked84 (n w e : ℕ) : Bool :=
  let m := e%64
  decide (m ≤ n ∧ w%4^m = e/64)

/-- The decision table either names an obstruction or points to the
three children obtained by prepending the possible next letters. -/
def walk84 (slots entries : ℕ → ℕ) (N : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, w, i =>
    if slots i < N then blocked84 48 w (entries (slots i)) else decide (w = 0)
  | k+1, w, i =>
    let t := slots i
    if t < N then blocked84 (48-(k+1)) w (entries t) else
      let j := t-N
      walk84 slots entries N k (0+4*w) j &&
      walk84 slots entries N k (1+4*w) (j+1) &&
      walk84 slots entries N k (2+4*w) (j+2)

/-- Relabel the final symbol as zero and transport the window conditions
to the encoded block. -/
theorem ternary84
    (cover : ∀ (f : ℕ → ℕ), (∀ i < 48, f i < 3) → f 47 = 0 →
      ∀ (a b c : ℤ), a ≠ b → a ≠ c → b ≠ c →
      (∀ s k : ℕ, 1 ≤ k → k ≤ 45 → s+k ≤ 48 → ∃ m : ℤ,
        (∑ i ∈ range k, if dig (pack 48 f) (s+i) = 0 then a
          else if dig (pack 48 f) (s+i) = 1 then b else c) = (k:ℤ)*m^2) →
      pack 48 f = 0)
    (a : ℕ → ℤ) (A B C : ℤ) (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C)
    (alphabet : ∀ i < 48, a i = A ∨ a i = B ∨ a i = C)
    (win : ∀ s k : ℕ, 1 ≤ k → k ≤ 45 → s+k ≤ 48 → ∃ m : ℤ,
      (∑ i ∈ range k, a (s+i)) = (k:ℤ)*m^2) :
    ∀ i < 48, a i = a 47 := by
  obtain ⟨b,c,hb,hc,hbc,letters⟩ :
      ∃ b c : ℤ, a 47 ≠ b ∧ a 47 ≠ c ∧ b ≠ c ∧
        ∀ i < 48, a i = a 47 ∨ a i = b ∨ a i = c := by
    rcases alphabet 47 (by decide) with h | h | h
    · rw [h]
      exact ⟨B,C,ab,ac,bc,alphabet⟩
    · rw [h]
      refine ⟨A,C,ab.symm,bc,ac,fun i hi => ?_⟩
      exact or_left_comm.mp (alphabet i hi)
    · rw [h]
      refine ⟨A,B,ac.symm,bc.symm,ab,fun i hi => ?_⟩
      exact or_comm.mp (or_assoc.mpr (alphabet i hi))
  let f (i : ℕ) := if a i = a 47 then 0 else if a i = b then 1 else 2
  have hf (i : ℕ) (_hi : i < 48) : f i < 3 := by
    unfold f
    split_ifs <;> decide
  have decode (i : ℕ) (hi : i < 48) :
      (if dig (pack 48 f) i = 0 then a 47 else if dig (pack 48 f) i = 1 then b else c) = a i := by
    rw [dig_pack 48 f hf i hi]
    rcases letters i hi with h | h | h <;> simp [f, h, hb.symm, hc.symm, hbc.symm]
  have zero : pack 48 f = 0 := by
    apply cover f hf (by simp [f]) (a 47) b c hb hc hbc
    intro s k hk hk' hsk
    obtain ⟨m,hm⟩ := win s k hk hk' hsk
    refine ⟨m, ?_⟩
    rw [← hm]
    apply Finset.sum_congr rfl
    intro i hi
    exact decode (s+i) (by have := mem_range.mp hi; omega)
  intro i hi
  rw [← decode i hi, zero]
  simp [dig, Nat.shiftRight_eq_div_pow]

lemma scan84_spec (f : ℕ → Bool) (d i : ℕ) (h : scan84 f d i = true)
    (j : ℕ) (hl : i*2^d ≤ j) (hu : j < (i+1)*2^d) : f j = true := by
  induction d generalizing i with
  | zero =>
    rw [show j=i by simp only [pow_zero,mul_one] at hl hu;omega]
    exact h
  | succ d ih =>
    rw [scan84,Bool.and_eq_true] at h
    rw [pow_succ,←Nat.mul_assoc] at hl hu
    by_cases q : j < (2*i+1)*2^d
    · exact ih (2*i) h.1 (by convert hl using 1;ring) q
    · exact ih (2*i+1) h.2 (by omega) (by convert hu using 1;ring)

section
variable (rigid : ∀ u v x y : ℤ, 2*v^2 = u^2+x^2 → 2*x^2 = v^2+y^2 → u^2=v^2)
include rigid

lemma forbidValid {a b c : ℤ} {n w z : ℕ} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (fit : Fits84 n w a b c) (h : validRow n w z = true) : False := by
  simp only [validRow, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,hf⟩,hg⟩,hh⟩,ok⟩ := h
  exact forbidAP rigid L84 c (a-c) (b-c) L84_ne (sub_ne_zero.mpr ac) (sub_ne_zero.mpr bc)
    (fun e => ab (by linarith)) _ _ _ _ _ _ _ _ ok
    (sample84_spec fit ha) (sample84_spec fit hb) (sample84_spec fit hc) (sample84_spec fit hd)
    (sample84_spec fit he) (sample84_spec fit hf) (sample84_spec fit hg) (sample84_spec fit hh)

lemma discharge (entries witnesses : ℕ → ℕ)
    (checked : scan84 (fun j => if j < 2376 then row84 entries witnesses j else true) 12 0 = true)
    {a b c : ℤ} {w : ℕ} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (fit : Fits84 48 w a b c) {j k : ℕ} (hj : j < 2376) (hk : k ≤ 47)
    (bl : blocked84 (48-k) (w/4^k) (entries j) = true) : False := by
  have row := scan84_spec _ _ _ checked j (by simp) (by norm_num; omega)
  rw [if_pos hj] at row
  simp only [blocked84, decide_eq_true_eq] at bl
  obtain ⟨le,eq⟩ := bl
  have ft := fit_part (s:=k) (k:=(entries j)%64) fit (by omega)
  rw [eq] at ft
  exact forbidValid rigid ab ac bc ft (z := witnesses j) row

/-- At each internal node the next digit selects a checked child. At a leaf,
a matching row yields a contradiction, or the complete word is all zero. -/
lemma walk_sound (slots entries witnesses : ℕ → ℕ)
    (checked : scan84 (fun j => if j < 2376 then row84 entries witnesses j else true) 12 0 = true)
    {a b c : ℤ} {w : ℕ} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (fit : Fits84 48 w a b c) (k i : ℕ) (hk : k ≤ 47)
    (ok : walk84 slots entries 2376 k (w / 4^k) i = true) : w = 0 := by
  induction k generalizing i with
  | zero =>
    rw [walk84] at ok
    split at ok
    · rename_i h
      exact (discharge rigid entries witnesses checked ab ac bc fit h hk ok).elim
    · simpa using ok
  | succ k ih =>
    rw [walk84] at ok
    dsimp only at ok
    split at ok
    · rename_i h
      exact (discharge rigid entries witnesses checked ab ac bc fit h hk ok).elim
    · simp only [Bool.and_eq_true] at ok
      obtain ⟨⟨h0,h1⟩,h2⟩ := ok
      have de : dig w k + 4*(w/4^(k+1)) = w/4^k := by
        rw [dig, Nat.shiftRight_eq_div_pow, pow_mul, show 2^2=4 by decide, pow_succ,
          ←Nat.div_div_eq_div_mul]
        omega
      have := fit.1 k (by omega)
      rcases (show dig w k = 0 ∨ dig w k = 1 ∨ dig w k = 2 by omega) with hh|hh|hh
      · rw [hh] at de
        rw [de] at h0
        exact ih _ (by omega) h0
      · rw [hh] at de
        rw [de] at h1
        exact ih _ (by omega) h1
      · rw [hh] at de
        rw [de] at h2
        exact ih _ (by omega) h2

theorem proveCover (slots entries witnesses : ℕ → ℕ)
    (search : walk84 slots entries 2376 47 0 0 = true)
    (checked : scan84 (fun j => if j < 2376 then row84 entries witnesses j else true) 12 0 = true) :
    ∀ (f : ℕ → ℕ), (∀ i < 48, f i < 3) → f 47 = 0 →
      ∀ (a b c : ℤ), a ≠ b → a ≠ c → b ≠ c →
      (∀ s k : ℕ, 1 ≤ k → k ≤ 45 → s+k ≤ 48 → ∃ m : ℤ,
        (∑ i ∈ range k, if dig (pack 48 f) (s+i) = 0 then a
          else if dig (pack 48 f) (s+i) = 1 then b else c) = (k:ℤ)*m^2) →
      pack 48 f = 0 := by
  intro f hf last a b c ab ac bc win
  have fit : Fits84 48 (pack 48 f) a b c := by
    refine ⟨?_,win⟩
    intro i hi
    rw [dig_pack 48 f hf i hi]
    exact hf _ hi
  have ep := pack_suffix f 48 47 hf (by omega)
  have zero : pack 48 f /4^47 = 0 := by
    rw [←ep]
    change f (47+0)+4*0 = 0
    simp [last]
  apply walk_sound rigid slots entries witnesses checked ab ac bc fit 47 0 (by decide)
  rwa [zero]
end

private def positionsPage (p : ℕ) : ℕ :=
  if p < 21 then
    if p < 10 then
      if p < 5 then
        if p < 2 then
          if p < 1 then
            0xd8a0d8700530d8400520d8100040d7e0d7b0d7800510d7500170d720d6f0d6c0050004f0d690d660d630d600d5d0d5a0d57004e004d0d540d5100020d4e00010d4b0d480d4500000d420d3f004c0d3c004b0d39004a0d360d33001a0049004800470d3000460d2d000600450d2a004400430d270005004200410d24004000040d21003f0d1e0d1b003e00170d180d150d12003d003c0d0f00030d0c0d09003b0d060d030d00003a0cfd003900380cfa0cf700090cf40cf10cee00080ceb00070ce80037003600350ce500340ce20cdf00330cdc0cd90cd60cd30cd00ccd0cca00030cc70cc40cc10cbe0cbb0cb800020cb5000100320cb20caf00000cac0ca900310030002f0ca60ca300050ca00c9d0c9a002e0c970c940c910004002d0c8e0c8b0c880c8500170c820c7f0c7c0c790c760c730c7000020c6d00010c6a0c67002c00000c64002b0c610c5e0c5b00090c580c550c520008002a0c4f00290c4c00280c490c460c43001a0c4000270c3d0c3a0c370c340c310c2e0c2b00030c280c25000100260c220c1f00000c1c0c1900070c160c1300250c1000240c0d0c0a00230c070c0400060c010bfe0bfb00220bf8002100200011001f001e000f000b000a0bf5001d0bf20bef0bec00090be90be60be300080be000070bdd0bda0bd70bd40bd10bce001a0bcb0bc80bc50bc20bbf0bbc0bb90bb60bb300050bb00bad0baa0ba70ba40ba10b9e00040b9b0b980b950b920b8f00170b8c0b89001c0b860b830b800b7d0b7a0b770b7400020b7100010b6e0b6b0b6800000b650b620b5f001b0b5c0b590b560b5300090b500b4d0b4a00080b470b440b410b3e0b3b0b380b350b32001a0b2f0b2c0b290b260b23001900060b200b1d0b1a0b170b1400050b110b0e0b0b00180b080b050b0200040aff0afc0af90af60af300170af00aed0aea0ae70ae40ae100030ade0adb00010ad80ad50ad200000acf0acc0ac900160ac600070ac30ac00abd0aba0ab70ab400150ab10aae0aab0aa80aa500140aa20a9f0a9c00060a990a960a930a9000130a8d0a8a0a870a840a8100120a7e0a7b001100030a7800100a750a72000f0a6f0002000e00010a6c000d0a690000000c000b000a0a660a630a600a5d0a5a00090a570a540a5100080a4e00070a4b0a480a450a420a3f0a3c0a390a360a330a300a2d0a2a0a270a240a210a1e00060a1b0a180a150a120a0f00050a0c0a090a060a030a0009fd09fa000409f709f409f109ee09eb09e809e509e209df000309dc09d909d609d309d009cd000209ca000109c709c409c1000009be09bb09b809b509b209af09ac09a909a609a3000309a0099d099a099709940991098e098b09880002098500010982097f097c00000979097609730970096d096a096709640961095e095b095809550952094f094c0949
          else
            0x10ab10a800cf00ce000200cd000510a500cc00cb10a2000400ca109f001700c900c800c700c6109c10990001109600c500c400c300c200c1109300c0109000bf00be00bd003f00bc00bb00ba108d0003108a10871084108100b900b8107e107b1078000910751072106f0008106c106900b71066106300b600b500b410600006105d105a1057105410510005104e00b3104b1048000410451042000800b2000700b1103f00b0103c10391036001a103300af103000ae102d00ad102a102710241021101e00ac00ab101b001c1018101500aa00a900021012000100a8100f00a70000100c10091006001b00a6000700a51003100000a400a300a2001500a100a00ffd0ffa0ff70014009f0ff4009e00060ff10fee009d0feb0013009c0fe80fe50fe20fdf001200030fdc00100fd90fd6000f0fd30002000e006e0fd0009b0fcd009a0fca0fc70fc40fc100060fbe0fbb00990fb80fb500050fb20faf00690068000400980fac0fa90067006600170fa600970fa300030fa00f9d00960f9a0f97006300620f9400610060005f000600950f91005e0f8e0f8b000500940f88005d005c0f850f820f7f0004005b00930f7c0f790f760f730f700f6d0f6a00030f670f640f6100020f5e0f5b00090f580057005600080f5500070f520f4f00920f4c00550054001a0f4900910f460f4300530090008f0f400f3d0f3a0f370f340050004f0f310f2e008e0f2b008d0f280f250f2200020f1f003900380f1c008c00090f190f160f130008008b00070f100037003600350f0d00340f0a008a00330f070f040f010efe00030efb0ef80ef50ef20eef0eec00020ee9008900310030002f0ee60ee3000500880ee00edd0eda0004008700860ed70ed400020ed1008500090ece0ecb0ec80008002a008400290ec500280ec2008300820ebf00030ebc0eb9000b000a0eb6008100090080007f0eb30008007e00070eb0007d007c0ead007b0eaa001a007a0ea70ea400790ea10e9e0e9b007800770076007500740e980e95001700730e920e8f00720e8c0e890e8600710e830070006f0e800e7d0e7a0e770e7400020e71006e0e6e0e6b0e6800090e650e62006d00080e5f006c001a0e5c0e590e560e530e500e4d00060e4a0e470e440e410e3e00050e3b0e380e35006b006a0069006800040e320e2f0e2c006700660017006500640e290e260e230e2000030e1d0e1a0e170e140e11006300620e0e00010e0b0e080e0500000e0200610060005f00060dff0dfc005e0df90df600050df30df0005d005c0ded0dea0de70004005b0de40de10dde0ddb0dd80dd50dd20dcf00030dcc0dc90dc60dc30dc00dbd00020dba00010db70db4005a00000db100590dae00580dab00090da80057005600080da500070da20d9f0d9c0d9900550054001a0d960d930d9000050d8d
        else
          if p < 3 then
            0x213cc000513c900df00da13c613c3000313c00137000113bd00d813ba000013b700d713b400d613b113ae000800d5000700d413ab013613a8000613a513a2139f139c01351399139600d200d1139300d01390138d0008138a00b0138713841381001a137e00af137b1378137501341372136f00ac00ab136c001c00a900021369000100a8136600a7000013631360135d001b00a100a0135a135713540014009f1351009e0006134e134b009d13480013009c13451342133f133c00121339009a133613331330132d0099132a1327009813241321006700660017131e131b0004005b0093131813151312130f130c0092130900550054001a130600911303008f130012fd12fa12f712f412f112ee0008008a003312eb12e812e512e2000b000a12df007a0133013212dc01310130012f12d9012e12d612d3012d012c012b12d012cd000212ca12c70009012a12c40129000812c10128001a12be012712bb01260125012412b80000012301220121012012b50009011f12b212af000812ac000712a912a612a312a0129d129a011e0005129712941291011d128e128b1288000412851282011c011b011a127f127c000901191279011800081276000712731270126d126a12670117001a126401161261125e0115125b0114004d011312580002125500011252124f124c000001121249011101101246004c010f1243010e010d1240123d001a123a0048010c12371234123100060045010b122e0043122b0005004212281225010a12220109003c01080003121f121c121912160008121300071210120d00360107120a12071204120111fe010611fb0105010411f811f511f200060103010211ef11ec11e911e611e3000411e011dd01010003010000ff11da11d711d411d1000211ce11cb00fe00fd11c811c511c211bf11bc00fc11b900fb0019000600fa00f900f811b611b311b011ad000400f711aa11a711a411a10017119e119b00f6000300f51198000100f4119500f300001192118f118c0016118900071186118300f200f1118000f00015117d00ef117a1177117400141171116e00ee000600ed00ec00eb00ea001300e900e8116b1168116500121162115f00110003115c001011590002000e008100091156007e000700e7007d115311500079114d00e600e5114a00e40076114700e3114411410017113e113b1138007000e200e100e011351132112f0002112c00061129112611231120111d0005111a00df00de1117000400dd11140017006500dc00db00da1111110e0003110b110800d911051102000110ff00d810fc000010f900d710f600d610f310f0000800d5000700d410ed10ea10e710e410e110de006110db00d3000610d810d510d210cf10cc10c910c6000410c310c000d200d110bd00d010ba10b710b4000310b110ae
          else
            if p < 4 then
              0x16d516d2012716cf012616cc0124000116c916c616c3000016c016bd16ba0120017d011d017c16b7017b000416b416b1011c011b011a017a16ae004c16ab16a816a5010d16a2169f001a169c0048010c1699017901780006004516961693003e00171690003a168d168a003601071687017716841681167e167b1678010501041675017616720175166f00040174166c166901731666166316600002165d165a0000165716541651001a164e164b1648000516451642163f01720171163c0170000416391636016f163316300017016e016d001c162d0009162a162700fe00fd1624016c1621161e161b001a161816151612160f00fb0019160c1609160616031600001715fd15fa016b15f715f415f115ee000015eb15e8000715e515e215df016a15dc00f0001515d900ef016915d60168001415d315d000ee000615cd15ca000615c715c415c115be0017016715bb15b815b515b215af15ac15a90166016515a6016415a315a000170001159d01630162159a00081597159400b600b500b4016101601591015f0006158e158b015e0009015d15881585000800b2000700b11582157f015c157c1579001a15761573015b015a1570156d156a156700170159156401581561155e155b15580157001b0156155515520155154f01540153154c001a154915460152015101500019000615431540153d153a1537153415310017007b014f001a007a014e152e0076007500740073152b15280072014d1525014c007115220070006f151f151c00021519151600091513014b006c001a1510014a150d150a15071504006500641501014914fe14fb14f8000014f500610060005f000614f214ef014814ec14e9000314e614e30147000214e00001014614dd005a000014da0005014514d70144002e01430142000214d40001014114d1002c000014ce0140000914cb002a14c8002914c5002814c214bf002714bc14b914b614b3000314b014ad0001002614aa14a7000014a40024013f14a10023149e013e0006149b1498149500221492148f00090119148c0115148914860002013d000114831480147d00000112147a011101101477004c010f1474010e010d14710048010c146e146b146800060045010b013c004314650109003c010800031462145f145c0007145914561453013b1450144d0106144a01050104000601030102013a144714441441143e0004143b143801391435143200fc142f00fb001900f8142c142914261423000400f71420141d141a14170017000300f51414000100f4141100f30000140e140b1408001614050007140213ff00f200f113fc00f0001513f900ef13f613f313f0001400e900e813ed13ea13e70012007e000700e7007d013813e4007913e100e600e513de00e4007613db00e313d813d513d2007000e200e113cf
            else
              0x1c919d219cf000319cc19c90001002619c619c3000001c819c0011519bd19ba0002013d000101c719b719b40000011219b10111011001c60048010c19ae19ab19a80109003c0108000319a519a200f701c5199f01c4199c0017000300f51999000100f4199600f3000019931990198d0016007601c300e3198a19871984007000e200e119810002197e00da197b19780003197501370001197200d801c20000196f00d7196c00d6196901c1001a01c000af196600a900021963000100a8196000a70000195d195a1957001b000b000a19541951194e001a194b000001bf194800071945194201be01bd193f01bc0004193c1939011c011b011a01bb1936000719331930192d001a192a01ba192719241921191e191b191801b9191501b801b719120007190f190c1909001a19061903190018fd01b618fa18f701b501b418f418f1016f18ee01b30017016e016d001c18eb18e8001a18e501b218e2000600fa00f918df18dc01b1000501b001af18d918d6000418d318d001ae18cd18ca001718c718c418c118be01ad01ac01ab18bb0016007e000718b8007b18b5001a007918b218af18ac18a900e4007618a600e318a318a0001701aa189d01a90072189a189701a818941891188e01a700080061188b00d301a6188818851882187f187c00d1187900d0187601a5187300031870186d186a01a418670001186418610005185e185b185818551852184f00c800c700c6184c184901a31846184300011840183d183a000018371834183100c2182e182b001a182801a200be01a1004301a000b8019f019e019d182500081822181f00b600b500b4019c181c1819001a18161813181000ae180d00ad019b180a180700051804180117fe17fb17f817f517f2001700ab17ef001c17ec17e917e617e317e0019a000117dd17da019917d7019817d4000917d1019717ce000817cb17c8001a17c517c2015201510150001917bf17bc17b917b617b3001717b0000717ad17aa17a700a417a417a101960006179e179b009d17980013009c179501950194179200120005178f178c01931789178600510192001717831780177d177a01911777004e004d177400011771176e004900480047176b004617680190003f1765018f003e0017003d003c17620003175f175c003b018e1759018d003a1756175300071750003700360035174d018c174a0003018b174717440002174100010032173e018a0000173b173800310030002f1735173200050189172f002d172c1729172617231720171d0002171a000117171714002c00001711002b0188018701860009170e00030185170b0001002617080184000017051702000716ff16fc00250183002416f916f60182002216f3007d0181018016f016ed0017017f16ea012e16e7000916e416e116de16db16d8017e
      else
        if p < 7 then
          if p < 6 then
            0x4d1c66020a004c1c63004b1c60004a020902081c5d003d003c1c5a00031c571c54003b1c511c4e1c4b003a1c481c4500021c421c3f000001230122012101201c3c1c3900081c3602071c331c301c2d011e1c2a1c27011c011b011a1c24020600070205020402031c21020201151c1e1c1b00021c1800011c151c121c0f000001121c0c011101101c091c0600080201003601071c0302001c001bfd1bfa1bf701ff00021bf401fe00fe00fd01fd01fc1bf100f300001bee1beb1be8001601fb00ef1be51be21bdf00141bdc1bd9001200031bd600101bd30002000e009901fa1bd001f91bcd1bca00031bc71bc41bc100021bbe01f800921bbb1bb800530090008f01f71bb501f61bb21baf008d1bac1ba901f500021ba6008b00071ba300370036003501f400341ba0008a00331b9d01f31b9a1b9700031b941b9101f21b8e1b8b1b88000201f11b8500021b82008500091b7f002a0084002901f000281b7c008300821b7900031b761b73007e00071b7000611b6d00d301a61b6a1b6701ef1b641b611b5e01a51b5b000301ee1b581b5501a41b52000101ed1b4f000501ec1b4c01eb1b491b4601a31b431b4000011b3d1b3a1b3700001b341b311b2e00c21b2b01a200be1b281b2500b600b500b4019c00ae1b2200ad019b01ea1b1f01e901e81b1c01e71b1900171b1601e61b1301e51b10019a000101e41b0d01e31b0a015201510150001901e21b071b041b011afe0017019301e11afb0051019200171af801911af5004e004d1af2000101e01aef0049004800471aec00461ae90190003f1ae6018f003e0017003d003c1ae300031ae01add003b018e1ada018d003a1ad71ad4018c1ad10003018b1ace1acb00021ac8000100321ac5018a00001ac21abf00310030002f01df1abc000501891ab9002d01de1ab61ab301dd1ab01aad00021aaa00011aa701dc002c00001aa4000301851aa1000100261a9e018400001a9b017f1a98012e01db00091a951a9201da1a8f1a8c017e1a8900011a861a831a8000001a7d1a7a1a7701201a741a71011c011b011a017a000600451a6e1a6b003601071a6801771a651a6201d91a5f01741a5c1a5901731a561a5301d800021a5001d700001a4d1a4a1a47001a1a4401d61a411a3e01d5016f016e016d001c1a3b00fe00fd01d4016c1a381a3501d3001a01d201d11a321a2f01d0016b01cf1a2c1a2901ce00001a26007b014f001a007a014e1a2300760075007400731a201a1d0072014d1a1a014c00711a170070006f1a141a1100021a0e014b006c001a01cd014a1a0b006500641a0801491a051a0201cc000019ff014819fc19f9000319f619f30147000219f00001014619ed005a000019ea0142000219e70001014119e4002c000019e10140000919de002a19db002901cb002819d801ca002719d5
          else
            0x14009c02801ebb1eb81eb5001200031eb200101eaf0002000e006e1eac009b027f009a1ea91ea6027e1ea30099027d1ea01e9d00971e9a0003027c1e9700610060005f000600951e94005e027b1e91005b00931e8e1e8b027a1e881e8502791e8200031e7f02781e7c00021e79027700921e761e7302761e7000031e6d1e6a1e6700021e64008900310030002f02751e61000500881e5e008700861e5b1e5800021e5500031e521e4f0274012702730126027201240271000001bf1e4c00071e4902701e461e43026f01151e400114004d0113026e0002026d026c00071e3d026b1e3a026a02691e371e341e31026801b9026701761e2e1e2b026602650003010000ff1e2801b80264026300021e25000102620261026000001e221e1f025f01ae1e1c1e191e161e1301ad1e1000051e0d1e0a00cb1e0700041e04025e025d1e011dfe0017025c00c800c700c6025b025a01a30259025800010257025600c11dfb1df802551df500b900051df200b302541def0004000502531dec02521de9025100ab1de6001c02501de31de01ddd1dda1dd700a90002024f0001024e1dd400051dd1024d024c1dce00041dcb1dc800171dc51dc200a400a300a2001500061dbf1dbc009d1db90013009c1db6019501941db30012024b1db0000f024a0002000e007202491dad024800711daa0070006f1da7024702461da41da100021d9e0006024502441d9b024302420005024102401d98023f023e006500641d95023d023c1d921d8f023b1d8c006300621d89023a0007023902381d861d83000502371d8002361d7d1d7a1d7702351d740050004f1d7102341d6e1d6b02331d681d65004e004d1d621d5f00021d5c000102321d59023102301d56003d003c1d5300031d501d4d003b018e1d4a018d003a1d47003900381d44022f00091d41022e00071d3e0037003600351d3b00341d381d351d321d2f022d00021d2c022c00310030002f022b1d290005022a02290228002e1d26002d02271d231d2002261d1d000102251d1a002b01880187018600090224002a02230029022200281d171d14004c1d1102211d0e010d02201d0b021f021e003a1d08021d01761d0501751d0200040005021c1cff1cfc017201711cf901700004021b1cf6016f1cf3021a00171cf01ced1cea02191ce7021802171ce41ce101651cde1cdb02161cd8015b01591cd51cd21ccf1ccc1cc91cc600091cc302151cc01cbd01551cba0154007b014f001a007a1cb702140076007500741cb41cb100170072014d1cae014c00711cab0070006f1ca81ca51ca21c9f021302121c9c00031c991c961c9302111c90006300621c8d000602101c8a0005020f1c87005d005c1c841c811c7e0004000101461c7b020e00531c7800521c75000400511c720017020d020c1c6f1c6c020b1c69004e
        else
          if p < 8 then
            0x211301b501b400052110210d210a02eb01ae21072104210120fe01ad20fb007920f820f520f202ea00e4007202e920ef20ec02e802e701a802e620e920e601a70008019920e3019802e5000920e0019720dd000802e420da001a20d702e3015220d420d120ce007902e220cb20c800780077007220c520c220bf007120bc0070006f20b90247024620b620b3000220b0006e02e120ad20aa006d000820a7006c001a0065006420a4023d20a1209e02e002df209b0050004f209802342095209202de02dd208f208c0002208920862083001a0049004800472080003f02dc018f003e0017207d207a2077003d003c2074003b018e2071018d003a206e00390038206b022f0009206820652062000802db0007205f018a0000205c205901312056205302da012d20500009204d204a0129000820472044001a02d9204102d802d7017e02d602d5012702d4012602d3012402d2000002d1203e0009011f203b02d000082038000902cf203502ce00082032202f001a02cd0009202c202902cc02cb202600fb001920232020201d201a02ca2017000300f502c902c80000201420110007200e200b00f00015200800ef016920050168001420021fff00ee00eb00ea00131ffc02c70011000302c6001000061ff91ff61ff302c51ff0006500dc00db00da02c41fed000302c302c201a802c11fea1fe702c01fe402bf1fe10166000602be1fde1fdb02bd02bc01651fd802bb000302ba1fd502b91fd202b800ce000200cd000102b71fcf02b6000002b502b400c800c700c602b302b2000102b1016302b01fcc015b01591fc91fc61fc31fc01fbd0072014d1fba014c00711fb70070006f1fb402af02ae1fb11fae00021fab02ad00091fa81fa502ac1fa202ab1f9f1f9c000602aa02a91f9902a81f96006500641f931f9002a71f8d00031f8a1f871f8402111f81006300621f7e02a600001f7b00610060005f000602a51f78005e1f751f720005020f1f6f005d005c1f6c1f691f661f63000302a41f6002a3000902a202a1000702a0029f1f5d029e029d1f5a029c0050004f1f57029b1f541f51029a020b1f4e004e004d1f4b020902081f48003d003c1f4500031f421f3f003b02991f3c0298003a1f39029700310030002f02961f360005014502950144002e0143002b02941f33029300090292002a02910029029000281f30028f00271f2d028e1f2a1f27028d00001f240006028c028b028a02891f2100da02881f1e00031f1b1f1800011f1500d81f1200001f0f00d71f0c00d60061028700d302861f091f061f031f0000041efd1efa1ef7000302851ef400011ef100c500c400c300c200031eee1eeb1ee81ee500b71ee21edf00b600b500b41edc02841ed91ed61ed31ed0000400ae028300ad028202811ecd000100a81eca1ec71ec4001b1ec11ebe
          else
            if p < 9 then
              0x2c302c2000602be2362030e02bd02bc0165030d02bb000302ba235f02b9235c02b800ce000200cd000102b7235902b6000002b5000102b1016301592356030c23532350234d02ad0009234a02ab030b23470003030a234400630062234100610060005f005e233e233b005d005c2338000302a42335004e004d2332003d003c232f0003232c2329003b029923260298003a23230003030923200061028700d302860308231d231a231700040003028523140001030700c500c400c300c200032311230e230b230800b72305230200b600b500b422ff028422fc22f922f622f30004000100a822f022ed22ea001b22e722e40014009c028022e122de22db0012000322d8001022d50002000e006e0306009b22d2027e22cf0099027d22cc0003027c22c900610060005f005e027b22c6005b009322c322c0027a22bd22ba027922b722b4000222b122ae027622ab000322a822a522a20002229f0271000001bf02700305229c026f01152299026e0002026d026c00072296026b0304026a2293026602650003010000ff030301b8026402630002229000010262026102600000228d228a22872284228101ad030200c10301227e00050253227b02522278025100ab2275001c02502272030000a90002024f226f226c00a400a300a20015000622692266009d22630013019422600012024a0002000e00720249225d02480071225a0070006f225722540002225100650064224e00050237224b02ff023522480050004f224502fe0002224200390038223f003700360035223c00342239022d0002223622330002223002fd00000123012201210120222d222a00082227020722242221221e011e221b2218011c011b011a221502fc00022212220f220c000802010036010702fb0200220901ff0002220600f300002203220021fd001601fb00ef21fa21f721f4001421f121ee0012000321eb001021e80002000e01f921e521e2000321df21dc21d9000221d601f8009221d302fa0053009001f621d021cd01f5000221ca00370036003501f4003421c7008a003321c401f321c121be000321bb21b801f221b521b2006121af00d301a602f921ac01ef02f821a9000301ee21a621a301a421a0000101ed219d000102f7219a02f6000021972194219100c202f5218e00b600b500b4019c0003218b2188018d003a21852182018c217f0003018b217c217900022176000100322173018a00002170000102f4216d02f30000216a216721640120216102f2011c011b011a017a215e0036010702f10177215b02f001d9215801742155215201d80002214f01d70000214c0072014d214921460002214301482140213d0003213a2137014700022134000101462131005a0000212e000b000a212b212802ef2125212202ee02ed211f01b8211c211902ec2116
            else
              0x4037403730008037200b003710370259c036f036e259900ac00ab2596001c009f036d009e000625932590009d258d0013036c258a001225872584036b00690068000400032581036a00610060005f005e257e03690003257b257825752572256f00050368036700cb256c0004256925660017000625630366025425600004024c255d0004255a255700172554255102420005254e0365254b2548023e023d036425450363036225420005253f253c0361002e253925362533000400062530010203600176252d0175252a0004252725242521035f00f00015035e251e251b000602102518005e251525120005020f035d005d005c250f035c250c0004035b0007035a03592509029e035800532506005225030004005125000017012c012b24fd24fa012724f7012601250124035724f40008035624f10355035424ee011e0005035324eb24e8011d24e524e224df0004035224dc0351035024d9010624d60105010424d3034f034e034d24d024cd034c24ca000424c724c4034b00f824c124be034a24bb000400f724b824b5034924b20017000324af001000de24ac000400dd24a9001700d924a624a3034824a003470061249d00d30346249a249703452494000400cb2491000400ca248e00170344248b00080343248800b70342248500b600b500b424820006247f247c0341247924760005247300b3247003400004033f033e011c011b011a01bb246d01b801b7246a2467001a033d033c2464033b2461016f016e016d001c033a245e001a033901b203380337245b2458245501ad01ac01ab2452001601aa244f01a901a6244c033624492446033500d1244300d0244001a50334000303330332243d01a4033100010330032f032e032d001a032c032b032a0329243a032800ab2437001c032703260196000624342431009d242e00130194242b001203252428242524220002241f000100320324018a0000241c241900022416000103232413002c0000241000010026032201840000240d00240321240a018200220320031f2407240400f300002401031e23fe0016031d00ef23fb23f823f5001400e900e8031c031b23f2001223ef23ec23e9000523e600df000323e30137031a000023e000d723dd00d6000623da23d7031923d4013500d123d100d0031823ce013400ab23cb001c00a9000223c800a7000023c5031723c2001b00a100a023bf031623bc0014000623b923b6009d23b30013009c23b023ad005b00930315031423aa23a70313009223a423a1239e239b239823950008008a003323920312238f238c03110131238902cd00092386238302cc02cb238000fb0019237d02ca0310000300f502c9237a00072377237400f00015237101680014236e236b00ee00eb00ea0013000302c60010030f02c5236800da02c423650003
    else
      if p < 15 then
        if p < 12 then
          if p < 11 then
            0x3e903e800b703e703e600b600b500b403e503e403e327e527e227df000427dc27d927d600570056000827d327d003e227cd000203e100370036003527ca003403e027c7000227c427c10179017827be017703df27bb27b803de27b501050104017427b203dd017327af03dc03db000203da03d9000003d827ac03d703d627a900fb001903d503d403d303d203d1001727a6000727a303d003cf016a27a000f00015279d016800140165279a016403ce03cd00b600b500b40161015a03cc03cb279703ca0017015927940158279103c9278e278b0157001b278803c8015201510150001903c703c627852782277f0017277c03c52779000327762773000101462770005a000003c400010141276d002c000003c30003276a276700010026276403c2000027610024013f03c103c00022275e275b0009011927580002013d000103bf2755275201110110274f274c2749274600072743274003be013b273d01050104273a03bd0139273700fb0019000300f52734000100f42731272e03bc0016272b00072728272500f00015272200ef271f00e900e8271c271903bb0012271603ba2713000100a82710270d03b9001b00a100a003b8270a03b70014009c03b6270727042701001226fe26fb26f8009903b526f526f226ef0004005b009326ec26e903b426e6008a003303b326e303b226e0007926dd03b103b026da00e403af26d7001701aa26d401a901a603ae26d1019b26ce26cb26c826c5001703ad000926c2019726bf000802e426bc001a024c26b9000403ac000726b603ab26b326b0019426ad0012024a0002000e03aa26aa26a70039003803a9022f000926a403a826a1000802db0007269e269b003403a7000603a626982695269203a5268f268c0017006500dc00db0219268902182686268303a42680267d001703a3267a03a200062677267400062671266e266b2668001726652662265f03a103a0265c2659000026560006039f2653005e2650039e0005020f264d005d005c264a2647264400040003039d039c000600452641263e003e0017003b263b039b2638003a26350005014526320144002e0143002a262f0029262c00282629262600272623039a2620261d03990000261a0006261726142611260e000803980397260b03960395011e03940393000403920391011c011b011a039026082605001a038f010a2602038e25ff000825fc038d038c038b25f925f625f325f0038a038925ed000425ea25e70017038825e4038725e125de25db00da25d825d5000325d20386000125cf00d800d725cc00d60385038400080383038225c925c625c303810006038025c025bd25ba037f037e25b7000425b425b100d200d125ae00d00003037d037c037b037a0008037925ab00b7037825a800b600b500b40377037625a525a20375259f
          else
            0x44c011c011b011a2a4f00f300002a4c2a492a46001601fb00ef2a432a402a3d00142a3a2a3700120003044b0010044a0002000e000b000a2a3401a804492a312a2e01a700082a2b000700d42a282a252a22009d04480013006e04472a1f2a1c006d00082a19006c001a0006044604452a16044402422a1304432a10003900382a0d022f000904422a0a0441000802db00072a072a0400342a0104400009043f29fe0129000829fb29f8001a29f502d0000829f20007043e29ef02ce000829ec29e9001a29e60009043d29e329e0029e29dd29da029c043c043b29d7043a020b29d4002b043929d129ce000929cb29c829c5000829c20129000829bf0128001a29bc0009011f043829b9000829b6000729b329b0043729ad29aa0436011e29a70393000429a40435011c011b011a29a1299e01180008299b0117001a299801162995299204340008298f00360107298c038d298929860433038a298304320008038329800431297d0430297a2977042f042e2974042d00d200d1297100d000c900c800c700c6296e296b00bb00ba296800b829652962042c0009295f295c295900082956042b00b72953042a0429295004280004294d04270008294a00b0294729440426001a294100af293e293b2938042529350002000e2932292f001a292c042404232929000729260422000729232920291d0421291a2917001a291429110420290e02ee02ed0114004d0113290b0007290829052902001a007e000728ff007b28fc001a007228f928f628f30071041f28f028ed28ea041e041d28e7000128e428e10039003828de022f000928db28d828d50008041c000728d228cf0034041b041a0002041928cc00310030002f28c928c6002d28c328c028bd041828ba0001041728b7002b018801870186000928b428b1000728ae28ab004c041628a80415010d28a50414001a28a20179017804130177289f289c02ce00080005041228992896017000042893021a00172890016c288d288a2887001a288404112881287e0168001400060410287b000302c600102878040f2875000602102872005e286f040e0005020f286c005d005c040d2869040c00042866040b00082863040a2860285d0409011e040804070004285a0406011c011b011a0405285728542851284e0115284b284800020404284500000112284201110110283f283c001a2839040304022836040100080400000728332830282d03ff282a2827010628240105010403fe034f2821281e281b03fd03fc03fb000403fa000203f9281803f803f7281503f600fc281200fb001900f803f503f403f303f20004280f0007280c03f100f200f1280900f00015280603f0001428032800001700e003ef27fd27fa03ee000827f703ed27f427f127ee0347034627eb03ec27e803eb0004034403ea0008
        else
          if p < 13 then
            0x1102bfc0105010403fc03fb0004046303f600fc2bf900fb001903f303f200042bf603f000142bf303eb000403e903e800b703e703e600b600b500b403e503e403e32bf02bed046200042bea010501042be700fb001903d503d403d303d203d100172be40168001403ce03cd00b600b500b40161015a03cc03cb2be103ca00170159046101582bde03c904602bdb0157001b2bd803c8015201510150001903c703c62bd52bd2045f001700032bcf2bcc000101462bc9005a000003c4000101412bc6002c000003c300032bc32bc0000100262bbd03c200002bba0024013f03c103c000222bb7000103bf2bb42bb1011101102bae2bab2ba82ba5010501042ba200fb0019000300f52b9f000100f42b9c2b9903bc0016045e00072b962b9300f0001500e900e82b902b8d03bb0012000100a82b8a2b8703b9001b00a100a003b82b8403b70014009c03b62b812b7e2b7b001201aa2b7801a901a603ae2b75019b2b722b6f03ac00072b6c01942b690012024a0002000e0039003803a9022f00092b6603a82b63000802db00072b6003a32b5d03a2045d2b5a2b5703a103a02b542b5100002b4e0006039f2b4b000501452b480144002e0143002a2b4500292b4200282b3f2b3c00272b39039900002b36045c2b330008039803972b3003960395011e03920391011c011b011a0390038e2b2d0008045b2b2a2b2700d72b2400d603850384000800d12b2100d0037403730008036e045a00ac00ab2b1e001c036c2b1b0012033f033e011c011b011a01bb04592b18001a033d033c2b15033b2b12016f016e016d001c033a2b0f001a033901b2033803372b0c0458045701ad01ac01ab2b09001600d12b0600d0032e032d001a032c032b032a00ab2b03001c01942b0000122afd00022afa000100320324018a00002af72af400022af1000103232aee002c00002aeb000100260322018400002ae8002403212ae501820022032000f300002ae2031e2adf0016031d00ef2adc2ad92ad6001400e900e8031c031b2ad300122ad02acd2aca031a00002ac700d72ac400d600d12ac100d000ab2abe001c00a900022abb00a700002ab803172ab5001b00a100a02ab203162aaf0014000604562aac009d2aa9001302cd00092aa62aa300fb0019000300f502c92aa00168001404552a9d00ee00eb00ea0013000302c60010000302ba2a9a00ce000200cd000102b72a9702b6000002b52a9404542a9104532a8e00b600b500b42a8b2a8804520004000100a82a852a822a7f001b2a7c2a790014009c02802a762a732a70001200030451001004500002000e0003010000ff026300022a6d000102620261026000002a6a044f2a672a64000502532a6100ab2a5e001c00a90002024f2a5b044e00a400a300a2001501942a580012024a0002000e044d2a5500082a52
          else
            if p < 14 then
              0x2df1038d038c04b804b7038a00062dee04b6009904b504b4006900680004009804b32deb0067006600172de82de504b2024c2de200042ddf2ddc0017000504b104b004af002e2dd904ae2dd6000404ad011d2dd304ac2dd0000404ab2dcd034b04aa2dca00fc2dc700fb0019034a2dc4000403492dc100172dbe2dbb001700de2db8000400dd2db5001700d92db22daf04a901bc00042dac2da904a804a704a601b9033d2da604a504a401b30017033901b204a304a204a101b1000501b001af04a02da30004049f049e01ae049d2da00017049c2d9d0017049b2d9a019a00012d97049a01992d9401982d912d8e015201510150001904992d8b0017019304982d880051019200170049004800472d8500462d82018f003e0017003d003c2d7f00032d7c0497018d003a049600242d7904952d76003e00172d73003a04942d7001762d6d01752d6a000404932d6700172d6400092d6104922d5e0491049000fb0019048f2d5b00172d582d55001701672d52048e048d2d4f015b048c2d4c0017048b2d49048a04890157001b01562d46048801552d43015404872d40015201510150001900062d3d048604852d3a0484048304822d37007204810480047f00712d34047e00022d31023d047d047c0234047b2d2e022f00092d2b047a2d28000802db00072d25018a00002d2202d2000002d12d1f02cc02cb047904782d1c047702ca2d1902c800002d16047600072d130475047400ee047302a72d1002a600002d0d002a02910029029000282d0a028f00272d07028d00002d04047200002d0100d72cfe00d6009c02802cfb2cf82cf500122cf20002000e005b00932cef2cec027a2ce900032ce602782ce300022ce02cdd00022cda2cd700022cd4047100002cd104702cce00c22ccb00022cc8018a00002cc52cc200022cbf0001046f01dc002c00002cbc018400002cb900012cb6046e2cb300002cb0046d2cad0120000600452caa2ca701d92ca401d800022ca101d700002c9e2c9b00fe00fd01d4016c2c9801d201d12c9501ce00002c9201cd014a2c8f01cc00002c8c01482c892c86014700022c83005a00002c80014200022c7d002c00002c7a002a046c002901cb00282c7701ca00272c7401c9046b2c7100032c6e2c6b00f300002c68046a2c65001604692c622c5f0001046800d801c200002c5c00d72c5900d6046701c1001a01c000af2c5600a900022c5300a700002c5004662c4d001b2c4a042404232c4704652c44041e041d2c4100012c3e2c3b041c00072c382c3500310030002f2c322c2f002d2c2c2c29000104172c26002b01880187018600092c232c2001790178041301772c1d2c1a016c2c172c1401680014000604102c11000302c60010000602102c0e0005020f2c0b005d005c040d2c08040c00042c0504642c022bff0111
            else
              0x300700ad019b01ea300401e901e83001000101e42ffe019301e12ffb000101e02ff82ff5018c2ff20003018b2fef000100322fec050f00310030002f01df2fe9002d01de2fe6050e01dd2fe32fe000022fdd000301852fda000100262fd70001050d2fd42fd1050c012000032fce2fcb000101462fc8000101412fc500032fc22fbf000100262fbc050b000001c8000101c72fb9050a000001122fb6011101102fb305092fb000f701c52fad01c405080017000300f52faa000100f42fa72fa405070016000100a82fa12f9e0506001b044000092f9b2f982f95050501262f9201242f8f000002d12f8c00fb00192f892f86050402ab05032f832f8002110502006300622f7d2f7a2f77029e2f742f71029c0501043b2f6e2f6b003e0017002f2f682f652f6200092f5f05002f5c00082f59000004ff04fe00092f562f532f5000082f4d00b02f4a2f4700af2f4404fd2f41042504fc2f3e00ac2f3b2f38010d2f352f32001a2f2f0048010c02202f2c021f2f29003a04fb00062f26010200052f2304fa2f20017604f902192f1d02182f1a04f804f72f1700002f142f1104f604f5015504f401542f0e004c04f3004b04f2004a003b2f0b04f12f08003a04f02f052f02001a2eff0048010c04ef040304022efc04ee03ff04ed04ec04eb03fa000203f92ef903f82ef62ef303f600fc00f803f52ef003f303f2000400f704ea2eed04e904e8001700c104e700c004e62eea00b900062ee72ee400052ee100b304e52ede0004009901fa2edb2ed800530090008f01f72ed52ed22ecf03e2008d04e404e32ecc000203e10037003600352ec9003403e02ec600022ec3002a0084002904e2002804e104e02ec0001a2ebd04df2eba016e016d001c04de00c800c700c62eb72eb4019d2eb100082eae2eab2ea804dd2ea504dc2ea200092e9f01972e9c000804db2e99001a2e9604da015204d904d800172e93012704d7012604d6012404d5000004d42e902e8d001a2e8a0048010c04d3017901782e87003601072e84017703df2e8104d203de017404d103dd03d9000003d82e7e0170000404d02e7b016f2e7804cf00172e75016c2e7204ce2e6f001a2e6c03d72e6903d203d1001704cd2e66016b2e6304cc2e6004cb000004ca2e5d03ca00172e5a03c92e572e5403c801520151015000192e512e4e001704c9014a2e4b014904c82e482e45000004c7002a04c6002904c5002804c404c3002704c22e4200002e3f00012e3c04c12e39000001122e362e33010604c02e3000fc2e2d00ef04bf2e2a04be001400012e2700d82e24000004bd00d704bc00d62e212e1e001702192e1b02182e182e1503a42e122e0f04bb2e0c2e0900172e06003e0017003b2e03039b2e00003a04ba2dfd2dfa001a2df70048010c00060045010b2df4010a04b90109003c0108
      else
        if p < 18 then
          if p < 16 then
            0x32110072014d056e0070006f320e320b0002056d014b006c001a056c014a320832050022056b056a3202056931ff02ee02ed000131fc31f9056831f60567056601b501b431f331f000e4007631ed00e331ea31e70017007231e4056531e102e802e701a831de056431db0009056331d8000700d4007931d50562056100780077007231d2056031cf0071055f055e0131013031cc055d012d31c90009011f31c6055c000831c3000731c0007631bd00e331ba31b700170388055b0387055a31b4037f0559055805570003037d037c037403730008037200b031b105560555001a055400af31ae037031ab31a8036e31a500ac006e31a2009b027f009a319f319c3199036b05530097055200033196036a00610060005f005e3193036900033190318d02770092318a008900310030002f0551055000050368318731843181054f317e00c800c70001317b025600ab3178001c007b3175001a3172316f0242316c3169023e0363054e316631633160054d054c0235315d0050004f315a02343157054b000531543151314e054a00040001314b0549314800283145000505483142313f313c000431390547034b3136054600fc00f83133313000f7312d312a31273124001a033b3121016f016e016d001c033a311e001a0337311b31180076311500e33112310f001701aa054501a90061310c00d301a631090336054431060335054301a4033100010330032f054200c800c700c63103054100010540053f032e032d001a019b310030fd032930fa30f730f4053e0017053d30f130ee30eb053c019a0001053b049a019730e80008053a30e5001a30e2053901520193053830df0537019130dc000130d90536053500310030002f05340533002d05320531000130d630d330d0012730cd01260530012430ca017b0004052f052e001a000530c730c430c101700004052d30be016f30bb052c001730b8052b049130b530b230af015101500019048530ac30a930a6052a0017000130a3052930a0000001120528011101100001309d00d8309a000005273097309400d23091052600ac009c308e05250524308b00120001025702560252308802510250052330850522052130820001024e307f0520051f00a40006051e307c0233051d3079000102323076022c00310030002f022b3073002d0227307000010225306d051c051b306a051a021130670006021030640005020f3061305e0519000400010146305b0518020b0517000305163058003b051530550514003a0513000105123052304f0111011001fb00ef304c30493046001400033043001000033040303d008a0033303a01f33037303400033031302e302b000201f1000330283025007e0007302201ef301f301c000301ee3019000101ed3016000130133010300d00000511300a051000c200ae
          else
            if p < 17 then
              0x33f700530090008f01f733f433f133ee03e2008d04e404e333eb000203e133e8000233e533e204df33df016e016d001c05ac05ab33dc33d90048010c04d30179017803d9000003d804cb000004ca33d6000004c733d3000033d0047f007133cd047e000233ca023d047d047c0234047b33c7022f000933c4018a000033c102c8000033be02a6000033bb028d000033b8009c028033b505aa33b2001205a90002000e005b009333af33ac027a33a9000305a8027833a6000233a305a7000233a0339d0002339a05a600023397018a0000339433910002338e0001046f01dc002c0000338b01840000338800013385046e33820000337f046d337c012001d80002337901d70000337601ce0000337301cc000033700148336d336a014700023367005a00003364014200023361002c0000335e01cb0028335b01ca0027335805a50465335500013352334f00010417334c018600093349334601680014000302c600100005020f33433340040c000405a403c90460333d0157001b03c703c6333a000305a33337000101463334005a000003c4000101413331002c000003c30003332e332b00010026332803c200003325019433220012024a0002000e022f0009331f03a8331c0008045d05a2331933160000331300050145331003990000330d033d033c330a033705a1045801ab3307001605a000023304000100320324018a0000330132fe000232fb0001032332f8002c000032f50001002603220184000032f2000b000a32ef32ec02ce000832e932e6001a32e332e0059f002b059e32dd059d0009059c32da059b000832d70118000832d40117001a32d1011632ce32cb32c8001a00b8059a32c532c20599000832bf0427000832bc0426001a32b90598042532b6059700ac00ab32b3001c32b032ad001a32aa32a7042032a402ee02ed32a1329e001a329b32980596007b3295001a007232920595328f0071041f007e000700e70076328c00e3328932860017007000e200e100e0328305940593059203470346328003ec005700560008327d0007059105900092058f00550054001a058e0091327a32773274001a327101ba058d326e0007058c326b04df058b326801b6058a326501b501b432620589016f016e016d001c325f0588001a325c058701ae32590586058501ab05840016007b3256001a00723253058301a83250324d324a01a7000832470582001a000532443241323e058104dc00ab0580001c323b057f001a3238057e001a3235017201713232322f016f016e016d001c322c057d001a3229057c016b3226000004ca32233220057b057a05790166016205780008015e0009015d321d0577000805760575015c321a0574001a05730572015b015a03cc057101530570001a321703c6056f007b014f001a00760075007400733214
            else
              0x5335da005135d70017004e004d35d4020a004c35d1003d003c35ce05d835cb000835c8043735c5011b011a35c205d7043035bf05d600b035bc05d500af35b905d435b6042535b30002000e041e041d35b005d335ad000835aa0034041b041a00020419002f35a735a435a105d203ff03fa000203f9359e359b03e23598000203e135950002359203db000203da03d9000003d80003358f358c00010026358903c20000358603c000223583000300f53580000100f4357d357a03bc001605d100ef357700e900e83574357103bb0012009c03b6356e05d005cf0012005b0093356b356803b405ce00ce000200cd02b6000002b5009c0280356505cd05cc001205cb0002000e005b00933562355f027a355c35590002355605ca0002355305c902660265030301b8026402630002355002600000354d00c10301354a025005c8030000a90002024f019405c70012024a0002000e00050237354702ff0235354402fe00023541022d0002353e02fc0002353b01ff0002353800f30000353505c63532001605c505c4001205c30002000e01f905c2352f05c10002352c01f605c0352901f50002352601f400343523008a0033352001f305bf351d05be0002351a018a0000351702f30000351405bd3511012001d80002350e01d70000350b05bc000235080148350535020147000234ff005a000034fc000134f934f6007634f300e30388055b0387055a34f0037f0559055805570003037d037c037034ed34ea006e34e7009b027f009a34e434e134de036b055300970552000334db036a000334d834d50277009234d2000134cf025600ab05bb001c05ba34cc054d054c023534c9000134c6054934c3002834c034bd0547034b00f805b934ba00f705b834b7007634b400e301aa054501a900010330032f0001053b049a000134b10536000134ae34ab05b705b634a8015101500019048534a534a20001024e349f00010232349c000102253499051a021134960005020f34930001014634900518020b051700030516348d003b0515348a01fb00ef3487348405b50014000305b40010000305b33481008a0033347e01f3347b347800033475347205b2000201f10003346f346c000301ee3469000101ed3466000134633460345d00000511345a051000c2000101e43457000101e034543451018c344e0003018b344b000100323448002f01df3445002d01de344200030185343f00010026343c000305b1343900010146343600010141343300033430342d00010026342a050b000001c83427000002d105b000fb0019342405af050402ab05033421002f341e341b3418000004ff05ae00b0341505ad00af341204fd340f0425340c0000340934060048010c04ef04030402340304ee03ff04ed04ec04eb03fa000203f9340003f833fd009901fa33fa
        else
          if p < 19 then
            0x377206340002376f056c014a0633014904c8376c06323769054f376606310017063000c800c700c63763062f01a33760062e0006062d03660005062c00b3375d062b04b20006062a062900050628024d0006062701020005062604fa0173375a06250624000206230005062205ec0005062100cc0006375737540005375100b3054200c800c700c6374e054101a3374b062003293748061f01933745061e061d061c061b053701913742061a004606190003061806170006373f373c01563739373601553733015400063730372d372a052a00170616061506140005061300df0003061201370001061100d83727000005270610060f00d2060e052600ac009c372405250524060d0012060c007137210070006f371e371b00023718060b02c0371502bf3712016602b0370f015b0070006f370c02af02ae060a060900023709060802a7370602a1000702a0029f3703029e029d3700029c029b36fd36fa029a020b36f7026906070606025c00c800c700c6025b025a01a3025902580005025336f4025236f10251025036ee06050604023f023e023d023c36eb0603023b36e8023636e536e236df02350602023436dc36d9023336d636d336d000020601022f000936cd022e000736ca36c70034060036c4021136c10005020f36be36bb0519000436b8020b0517003b051536b50514003a36b236af000205ff36ac020005fe36a905fd36a601f236a336a0369d000201f105fc01a5369a05fb01a4369705fa01e6369401e505f9019a004e004d3691368e01dd368b0001368801dc017405f83685017305f73682022005f6021f367f003a04fb000605f50102000505f404fa367c017604f9000505f305ec3679005305f2003b367604f13673003a367004e6366d00b90006366a36670005366400b305f100c800c700c63661365e01a3365b05f000b8019f019e04dd365804dc3655004c010f000305ef05ee000505ed05ec36520053364f05eb003e0017003b364c039b3649003a364600690068000400670066001704a036430004049d36400017005101920017004e004d363d000105ea0536018f003e0017018d003a363a3637012705e901263634012405e8003e00173631003a362e362b01763628017536250004019905e7019802e50009362202470246361f018f003e0017018d003a361c006300623619005d005c361605e605e5361302a3000902a2029a020b05e4004e004d36100298003a360d000305e305e2000105e100c500c400c300c205e0360a00b705df360700b6008700863604025505de00b9000505dd00b3000505dc024d024c3601000435fe35fb00170063006235f8023a00070239023805db05da004e004d35f5018d003a35f2022005d9021f021e003a35ef021d017635ec35e935e635e30063006235e0005d005c35dd020e
          else
            if p < 20 then
              0x67b067a393a393704a101b1049f049e01ae049d3934001701930498067905370191393100490048004706780046392e003d003c392b000306773928007204813925047f00713922023d391f047c0234391c3919022f00093916047a3913000802d7017e02d602d5012702d4012602d3012402cd00093910390d02cc02cb390a02ca0676067502c00674390702ac390402ab3901067338fe02a738fb000338f8067238f5021138f2000602a538ef005e38ec06710005020f38e9029d0670029c029b066f38e6029a020b38e3000338e005e2028638dd066e066d38da38d738d4027938d1000338ce02780269066c38cb38c8026801b938c5025f01ae00060245024438c20243024238bf023f023e023d023c38bc38b9023b38b60233066b38b302310230066a003d003c38b00003066938ad003d003c38aa000338a738a4003b066838a1066701a5389e066601a4389b017406653898017306643895066301d0016b01cf0662389200650064388f01c9388c38893886000001c803a103a03883005e3880039e387d066100040003039d039c387a0028387706603874037f0003037d037c3871386e036b0003386b036a0003386838653862065f0004034d065e385f385c065d034b00f8065c385900f7065b385600033853001000b500b438500341384d384a00030333033200010330032f384700023844000103233841002c0000383e00240321383b031d00ef3838065a0659001400a90002383500a7000038320317382f001b00a100a0382c031638290014009c06583826008a0033382303123820065703110131381d065602ca0310000300f502c9065501680014000302c600100165030d02bb000302ba381a02b9065402b8000102b7381702ad0009381402ab030b38110003030a380e000302a4380b000303093808000302853805000100a8380237ff0653001b065206510014000306500010064f027e37fc0003027c37f9005e027b37f6005b009337f3064e027a37f0064d027637ed0003064c37ea0003010000ff00010262026101fb00ef37e7064b064a00140003064900100003064837e4008a003337e101f337de37db000337d837d5000301ee37d2000101ed37cf000102f737cc37c9064700c20003064637c637c3018c37c00003018b37bd0001003237ba0003064537b70001014637b437b10644042137ae011506430114004d011302670176064237ab01b80641000137a837a537a20115379f0114004d0113064001110110379c034f063f379903fb00040076379600e33793063e0017007000e200e100e03790378d0593378a03473787063d00b9063c009a063b063a0639378437810007059105900092058f058e00910638377e063706360576377b015c37780574001a05730572015b0076007500740073063537750070006f
            else
              0x6ce054900f805b93ab400f705b83ab1000101463aae000305163aab3aa805b50014000305b40010000305b33aa5008a00333aa201f33a9f3a9c00033a993a9605b2000201f106cd000004ff05ae00b03a9305ad00af3a9004ef0403040204ed04ec04eb03fa000203f9009901fa06cc3a8d00023a8a047e00023a87018a00003a8405aa3a81001205a90002000e005b00933a7e3a7b027a3a78000305a802783a7500023a7205a700023a6f000b000a3a6c007b06cb001a00723a693a663a630071041f006e3a603a5d06ca000906a900570056000800550054001a007b06c9001a00723a5a3a5701a83a543a513a4e01a700083a4b00c800c700c63a4806c83a45057700083a420574001a007b014f001a0072014d3a3f014b006c001a006500643a3c06c7000004c700723a39056506c602e802e701a83a36056406c50009056306c4000700d400723a333a303a2d0071055f006e3a2a06c306c2000906a93a27055d012d3a240009011f3a2100073a1e3a1b017e06c13a1801273a15012606c00124017d011d017c3a12052b049100793a0f00e606bf000206be007202e93a0c06bd02e802e701a802e63a09007902e23a060070006f3a03006e02e13a0039fd006c001a0065006439fa0050004f39f739f439f139ee0039003839eb06bc02da012d06bb0009011f06ba000902cf39e802ce000839e539e2001a0072014d39df000602aa02a906b902a806b80065006439dc0050004f39d90072024939d60005024102400065006439d3023d023c06b70050004f39d00039003839cd06b606b539ca0005021c39c706b401720171007b014f001a0072014d39c40209020839c106b30000012301220121012039be06b2011e39bb06b1011c06b0000205ff0083008239b806af0009056306ae000700d439b501a506ad000306ac06ab06aa000906a906a839b2001a39af06a7050539ac017e06a639a9012706a5012606a4012406a30009011f06a20007043e06a1000902cf06a00007069f069e39a6059f069d0009012a39a30009011f39a00007399d399a0007399739940007399104e0398e001a398b01b63988398501b501b43982017e069c397f012704d7012604d60124397c03d7069b0073069a06990698000206973979014a0696069506940693014904c8397606920009011906910002013d0001397304c1069000000112068f068e010604c0068d00fc397000ef04bf068c04be0014068b068a06890688396d03a5006500dc00db00da396a068701a802c106860165396706853964000039610684395e012d0683395b001a39580048010c3955010a39520109003c0108394f04b7038a006500dc00db00da394c394900d7068200d60385394600080383394306810006394004b6009904b504b4009804b30680067f393d067e008f067d067c
  else
    if p < 32 then
      if p < 26 then
        if p < 23 then
          if p < 22 then
            0x6d600d73c4600d600d13c4300d0036c3c40001200d13c3d00d001943c3a00123c3700023c34018a00003c31031e3c2e0016031b3c2b001200d73c2800d600d13c2500d000ab3c22001c00a900023c1f03173c1c001b3c193c16001204500002000e026300023c13026000003c1001943c0d0012024a0002000e011b011a3c0a00f300003c073c043c0100163bfe3bfb0012044a0002000e3bf801a506ad000306ac06ab3bf5017e069c3bf203d7069b3bef014a069606950694069306920009011906910002013d00013bec04c1069000000112068f068e010606d500ef04bf068c04be0014068b068a068901653be9068500da3be63be300d7068200d6067f3be0067e008f067d067c067b067a06d4019304980679067800463bdd000306773bda02d7017e02d6066d3bd73bd406d302793bd100033bce0278000306693bcb003d003c3bc800033bc53bc20003039d039c0003037d037c00033bbf3bbc034d065e3bb900f8065c3bb600033bb3001000b500b43bb003413bad3baa3ba700023ba4000103233ba1065a0659001400a900023b9e00a700003b9b03173b98001b00a100a03b9503163b920014008a00333b8f03123b8c0657065501680014000302c600100165030d02bb000302ba3b8902b9065402b8000102b73b86000302a43b83000302853b80000100a83b7d3b7a0653001b065206510014000306500010064f027e3b770003027c3b74064d02763b710003064c3b6e064b064a0014000306490010000306483b6b008a00333b6801f33b653b6200033b5f3b5c3b5901b806413b5601153b53064001110110063c009a063b063a063906d23b5006370636007306353b4d063400023b4a056c014a063301733b47062506240002062301a33b44062003293b41061f01933b3e061e061d061c061b0616061506140005061300df0003061201370001061100d83b3b000005270610060f00d2009c06d105250524060d00120070006f3b383b3500023b32060900023b2f01a3025902583b2c05fd3b2901f206d03b263b23000201f13b2004373b1d011b011a3b1a05d704303b1705d600b03b143b110002000e041a0002041903fa000203f93b0e00023b0b00033b083b0503c200003b02000300f53aff000100f43afc3af903bc001600e900e83af63af303bb001205d005cf0012005b00933af03aed03b405ce05cd05cc001205cb0002000e005b00933aea3ae7027a3ae43ae100023ade05ca00023adb05c902660265030301b80264026300023ad8026000003ad5019405c70012024a0002000e022d00023ad201ff00023acf00f300003acc05c63ac9001605c505c4001205c30002000e01f905c23ac605c100023ac301f605c03ac001f500023abd0388055b03870559055805570003037d037c00033aba3ab70277009206cf0001
          else
            0xda02883e2f02863e2c066e021507083e2901553e260154020e00533e2300523e20000400513e1d0017020a004c3e1a004b3e17004a003b3e14070701733e11070601c93e0e3e0b3e08043707053e050436011e07040435011c011b011a07030702017000040701021a00170700040f06ff3e020409011e011b011a04053dff06fe03ff06fd06fc001700e003ef06fb06fa03ed06f93dfc06f8034703463df903ec06f73df63df303a103a03df00006039f3ded3dea038d038c3de706f6038a00da06f53de400033de1038600013dde00d8038303823ddb3dd83dd50381000603803dd23dcf3dcc037f3dc93dc600d2037200b0037103703dc3036f036e3dc000ac06f4034f034e034d3dbd06f300f83dba06f200f73db706f100613db400d303413db13dae3dab034000043da83da5033503293da20328032703260196009d3d9f001300063d9c3d99009d3d960013009c3d9306f03d9000f0001500eb00ea0013005e3d8d3d8a3d873d84000400610060005f005e027b3d8106ef02793d7e00a300a20015009d3d7b001300053d7800b300053d75024d00053d7200df00063d6f3d6c00053d6900b306ee0340000400063d663d6301563d603d5d01553d5a015400063d573d543d5102c03d4e02bf3d4b0166000602be3d48060802a73d45000501ec3d4200053d3f00df00de06ed000400063d3c3d3900053d3600b304e53d330004018f003e0017018d003a3d303d2d3d2a000406ec3d270004026906eb06ea026701763d24000505dd00b302543d210004000505dc024d024c3d1e000406e93d1b001706e83d18029e3d15039300043d120428000403fc03fb000403f303f200043d0f00f000153d0c03eb00043d093d0600043d0303ca00173d0003c93cfd3cfa3cf7000406e7003e0017003b3cf4039b06e6003a3cf103893cee0004037e3ceb000403753ce8000402543ce50004024c3ce20004000503533cdf06e5011d3cdc3cd93cd60004034c3cd30004034a3cd0000400de3ccd000400d93cca3cc703453cc4000400cb3cc1000403433cbe00b7058e00913cbb06e40589016f016e016d001c01ab05840016016e016d001c00733cb83cb53cb20002056d056c014a3caf3cac0022056b055a3ca9037f055400af3ca6036e3ca300ac027f009a3ca006e33c9d036b03293c9a06e200013c9700d83c94000005273c913c8e00d2009c3c8b052505243c880012008a00333c8501f33c823c7f00033c7c3c793c76000201f100033c733c703c6d018c06e10003018b06e00001003206df3c6a000206de0003018506dd0001002606dc00033c673c64000300f506db000100f406da00033c613c5e000300f506d9000100f406d83c5b03bc001600e900e806d73c5803bb00123c553c52001201943c4f0012024a0002000e03a33c4c03a2045b3c49
        else
          if p < 24 then
            0x74507443fee017201713feb004c010f3fe800f200f100d704bc00d607430742001a018d003a3fe502863fe2066e00c400c300c207413fdf00b700b500b4074004383fdc00083fd904373fd63fd3003601070383073f04313fd00430073e3fcd00b0073d3fca00af073c3fc7073b3fc4041e041d3fc1041c00073fbe073a01153fbb3fb8000204043fb500000112040000073fb23faf3fac03ff3fa93fa6010603fe034f3fa33fa03f9d03fd3f9a03f803f73f9703f600fc00f803f503f407393f94034703463f9103ec3f8e3f8b03de3f8803d703d603d003cf016a3f8500f000153f8200073f7f3f7c00f000153f7900ef073801970737000802e40736001a03aa0735073407330732001a038f010a07313f76038d038c038b0730072f072e3f73038a072d3f70037f03793f6d00b700b500b4037703433f6a00b70342072c00b600b500b4072b03413f67072a3f6400f0001500eb00ea001300a300a20015009d3f6100133f5e00343f5b3f583f55000800370036003501f400343f5201f207293f4f3f4c04ee03ff3f4903f600fc00f704ea3f46008f01f73f433f40072803e23f3d03d7072700013f3a04c13f37000001123f343f3101063f2e00ef04bf3f2b04be0014009804b33f28015101500019019304983f253f2200463f1f00033f1c049700243f19049504890157001b048707260152015101500019005b00933f163f13027a3f1000033f0d02783f0a00023f073f0400023f013efe00023efb01483ef80725014700020724005a00000723014200020722002c0000072100033ef5072000a90002071f00a70000071e3ef2042404233eef01680014000302c600103eec0464071d3ee9011101103ee6010501043ee303f000143ee0010501043edd0168001400033eda3ed7000101463ed43ed1011101103ece010501043ecb00fb0019000300f53ec83ec503bc00163ec203b9001b3ebf03b700143ebc00023eb93eb63eb3001400a90002071c00a70000071b03173eb0001b00a100a0071a03163ead00143eaa01680014000302c60010000302ba3ea7000102b73ea400b500b43ea1000100a83e9e3e9b3e98001b3e953e9200140003045100103e8f3e8c00140003044b001000763e8900e300613e8600d307193e833e800559055805570003037d037c00613e7d00d301a60718033601993e7a019807173e7707163e74017e07153e7101270714017d011d017c0713017b00040712052c001701603e6e015f05280111011000793e6b00e6009f3e68009e0711071000170072014d3e650122012101203e62070f011e011b011a070e3e5f020005fe00da3e5c068702193e590218070d3e56070c00063e53070b00053e5005ec00063e4d070a01563e4a3e4701553e44015400063e413e3e3e3b02c03e38000602be3e35070902a73e32
          else
            if p < 25 then
              0x70a000602be41aa070902a741a700da028841a4017341a1070607620436011e07040435011c011b011a0703011b011a0405032703260196009d419e0013009d419b0013009c419806f006e40589016f016e016d001c01ab05840016016e016d001c00730761419541920022056b009c418f05250524418c0012008a0033418901f3418641830760000201f1075f018c06e10003018b06e00001003206df0003018506dd0001002606dc000300f506db000100f406da000300f506d9000100f406d8418003bc001600e900e806d7417d03bb0012417a41770012019441740012024a0002000e036c417100120194416e0012075e0002416b018a00004168031e41650016031b4162001200d7415f00d600d1415c00d006d500ef04bf068c04be001406780046415900030677415600034153001000b500b4415000010323414d065a0659001400a90002414a00a70000414703174144001b00a100a041410316413e001400730635413b063400024138009c06d105250524060d0012011b011a413541320002000e03c20000412f000300f5412c000100f44129412603bc001600e900e84123412003bb001205d005cf0012000b000a411d411a0009011f4117055c0008411400074111410e00090119075d0118000806bb0009011f410b02d0000806ba000902cf410802ce00084105075c001a01a802c14102075b02c0075a007b014f001a0072014d40ff40fc0759000840f940f6000840f30009011f40f0000902cf40ed0009011f04380758000840ea000740e740e40009011940e1000740de40db000740d840d501b640d240cf01b501b4026c000740cc026940c940c640c3026801b90233066b40c001db000940bd40ba02d0000840b702ce000840b40129000840b10436011e40ae0118000840ab011640a840a50434000840a20432000800b80757409f042c0009409c409940960008409304270008007b0756001a007207554090408d0071041f408a040b0008408704010008408403ee00084081407e0008038e407b0008038503840008037403730008009d407800134075075402420357407200080344406f0008033a406c001a033740694066406340600008405d00070753405a02ee02ed405701150643405400070752405107510750404e000906a9404b00074048404501b64042403f01b501b4074f02ec403c403901b501b4007902e2403640330078007740300071074e006e02e1402d402a006d00084027006c001a026c0007402402694021401e0233074d401b0202011540184015020005fe401201a5074c400f01dd400c40090048010c4006003601074003074b400004ed04ec04eb03fa000203f93ffd01be01bd00c63ffa074a01a33ff7074900b8019f019e019d0748000804db0747001a3ff4003601070746017703df3ff1
            else
              0x430f06fe03ff030f02c5430c00060045077f0156430943060155077e015400064303077d077c052a0017077b0428000403d503d403d303d203d10017430042fd0017024c42fa0004077a42f7001706e7003e001706e6003a42f407790778001742f1058701ae42ee03c6056f002d0532053142eb42e80777048542e5077642e2052a0017051a021107750005020f077442df0519000400f701c542dc01c4050800170006077342d904e542d6000404d904d8001703d203d1001742d342d00017077242cd00170771003e001704a204a101b104a042ca0004049f049e01ae049d42c70017049942c40017018f003e00170770003e0017076f017642c1017542be0004048f42bb0017076e42b80017048c42b5001706bf000206be06b30000012301220121012042b206b1011c06b0000205ff0083008242af42ac03d7069b069800020697014904c842a906910002013d069000000112076d02a742a60174066542a30173066442a0066301d0016b01cf0662429d01c9076c429a4297000001c800a90002429400a7000042910317076b001b00a100a0428e0316076a0014009c0658428b008a00334288031207690657000100a84285005b00934282008a0033427f01f3427c4279008a0033427601f34273427000010032426d00010026426a000100264267050b000001c84264000004ff42610000425e07680048010c03d9000003d804cb000004ca425b0000425802c800004255028d00004252009c0280424f05aa424c001205a90002000e018a0000424901840000424601d70000424301ce0000424001cc0000423d0148423a4237005a0000423400010026423103c20000422e0194422b0012024a0002000e03990000422801ab4225001605a000024222000100320324018a0000421f00010026032201840000421c421900070753026c000742160233074d4213020201154210420d01a5074c420a074b42074204003601070746017703df420100f200f100c400c300c200b500b4074003d003cf016a41fe00f0001541fb00f0001541f800ef073800b500b403770343076700b70342072c00b600b500b4072b41f500ef04bf41f204be00140151015000190766004641ef002441ec049504890157001b048707260152015101500019005b009341e941e6027a41e3000307650278014807640725014700020724005a00000723014200020722002c0000072100a90002071f00a70000071e41e001680014000302c6001041dd03f0001441da016800140003076341d70001014641d441d10111011041ce0105010441cb03b9001b41c803b7001441c541c2001400a90002071c00a70000071b031741bf001b00a100a0071a031641bc0014071941b941b6006141b300d301a607180336009f41b0009e012201210120011b011a070e000641ad
      else
        if p < 29 then
          if p < 27 then
            0x61806170003061201370001061100d8023307a8449e05fc01a5449b05fb01a4449805fa01e6449501e505f9019a07a701dd44920001448f01dc000305ef05ee000305e305e2000105e100c500c400c300c205df448c00b6008700864489000300f54486000100f4448307a603bc001605d100ef448000e900e8447d07a503bb0012005b0093447a07a403b405ce005b009344774474027a447100f30000446e008a0033446b000144684465000144620549007607a300e300010330032f0001053b049a0001445f445c0001024e445900010225445601fb00ef4453445005b50014000305b40010000101ed444d000101e4444a000101e044474444018c444100010032443e00010146443b000101414438005b009344354432027a442f0001046f01dc002c0000442c005a00004429002c00004426000104174423442001680014000302c60010441d0157001b000305a3441a000101464417005a000003c4000101414414002c000003c3000103234411002c0000440e440b017e06a64408000907a2440500094402050043ff000802cd000943fc02a3000902a2003d003c43f9026c000743f6026943f307a143f0000943ed01db000943ea0140000943e7035743e40008033a43e1001a032943de032843db00360107000607a0010243d80172017143d500fe00fd0006079f43d2002a43cf0029020e0053079e0052079d00040051079c0017020a004c079b004b079a004a0005041243cc43c90170000443c6016c43c343c0079903ff43bd017703df43ba03d703d600520798000400510797001700de0796000400dd0795001700d9079443b700cb0793000400ca079200170006079143b40006079043b100370036003501f40034078f43ae0589016f43ab0588001a033a43a8001a032943a5078e052d43a2016f439f052b0491439c0048010c04ef04030402439904ee03ff439603f8439304dd439004dc04db438d001a438a017703df438704d203de017404d103dd43840170000404d04381016f437e04cf0017437b016c437804ce4375001a437203d7436f04cd436c016b436904cc436604c9014a4363014904c84360435d435a0152004900480047003d003c4357078d000943540487435101520151015000190485434e048404790478078c047702ca434b047302a74348028f00274345002a046c002901cb0028078b01ca0027434201c9046b433f002d078a433c046303f600fc433900fb001903d503d403d303d203d10017433600fb0019433300f000150789002743300006432d07880006004507870006004507860156432a4327015507850154000643240784021507084321015507830154020e0053431e0052431b0004005143180017020a004c4315004b4312004a0005041207820702017000040701021a00170781016c0780
          else
            if p < 28 then
              0x724005a00000723014200020722002c00000721012201210120011b011a070e01ab0584001646030022056b0760000201f1075f018c06e10003018b06e00001003206df0003018506dd0001002606dc000b000a460045fd000707dd04e007dc001a45fa01b645f707db01b501b4007e000707da45f407d9001a007b0756001a0072075545f145ee02ce0008035707d8000845eb45e8001a032e032d001a032c032b032a45e5000707d7007e000707d645e2000707d545df01b645dc07d401b501b4007e000707d3074f02ec45d907d201b501b4007902e245d645d300780077006e02e145d045cd006d000845ca006c001a019b07d107d003ad000907cf01970737000802e40736001a072d45c7037f0270030545c445c107ce001a007b07cd001a45be07cc001a45bb0588001a007b07cb001a01a807ca45b845b501a7000845b20582001a45af057e001a45ac0577000805760575015c45a90574001a05730572015b007b014f001a45a6055c000807c9000745a345a0459d001a032e032d001a052f052e001a04e0459a001a459704df07c84594459107c704c3002704c207c607c5001a033d458e04a5048d458b015b0234047b07c4022f000907c3047a45880008046701c1001a01c000af458545820031003007c2000700d40061457f00d300ae457c00ad01994579019807c100074576007902e207c007bf00780077006e02e107be07bd006d000807bc006c001a07bb006d000807ba006c001a07b90129000807b80128001a07b70007457307b60118000807b50117001a07b401164570019b456d456a03ad0009456701974564000807b34561037f01a6455e03360329455b032807b20007455800610060005f005e027b07b101a34555062e0005455207b00005454f454c4549054a0004000545464543454002c007af000602be453d00050253453a0070006f4537000502410240000501ec4534000501894531452e04280004452b03d703d6452803ca0017452504df058b45220589016f016e016d001c000507ae451f451c4519016f0076007500740070006f45160076451300e30388055b0387055a4510037f0370450d450a01a645070336054445040335054301a40331019b450144fe032944fb44f844f5053e0017053d44f244ef44ec053c019a019744e90008053a44e6001a44e3053901520193053844e00537019144dd44da052c001744d7052b04910250052344d40522052107ad0233051d44d1002d022744ce050f00310030002f01df07ac002d01de44cb050e01dd44c804dd44c504dc44c204da015244bf03d707ab44bc03ca0017048c44b90017048744b60152002d07aa44b307a9002744b0036e045a00ac00ab44ad001c032e032d001a032c032b032a00ab44aa001c009d44a70013032944a4061f0537019144a10003
            else
              0x4786000203e101f50002478301f4003447800003477d036a0001477a0536000101e04777002d01de47744771000203e1476e004c04f3020e005307f50052079d0004020a004c476b00520798000400de0796000400dd0795001700d9079407f400cb0793000400ca0792001703294768078e07f301790178020e00534765005247620004020a004c07f2003b051507f10514003a0513475f003e001707f0003a04f004e5475c000407ef07ee475902090208475602310230066a003d003c4753003d003c4750003b0668474d00f7065b474a00030646474701554744015407ed052a0017003b051547410514003a473e473b003a4738018f003e0017018d003a47350298003a4732024c472f000407ec472c0017018d003a4729021e003a4726006300624723033707eb472007ea471d00080233074d471a4717020005fe471407e903ff00a300a20015009d47110013470e0034470b01f40034470801f207294705014847020725014700020724014200020722000346ff072000a90002071f000346fc07e8000300f507e700a90002071c00a70000071b031707e6001b00a9000246f900a7000046f6031746f3001b0003065000100003064c46f0000307e546ed46ea06370636017307e4062506240002062301f206d046e746e4000201f1041a0002041946e1000246de000346db07e303c2000046d805cb0002000e05ca000246d5024a0002000e022d000246d201ff000246cf00f3000046cc05c646c9001605c30002000e000307e246c605b2000201f106cd000004ff46c3000246c0018a000046bd05aa46ba001205a90002000e05a7000246b746b400310030019b07e146b107b346ae037f01a646ab033607b2000746a8000546a546a207e0054a000400050253469f00050189469c002d02274699002d01de4696050e01dd469307a701dd46900001468d01dc00c400c300c200870086468a000300f54687000100f4468407a603bc00160001468105490001467e467b000102254678467505b50014000305b40010000101ed4672000101e4466f00010146466c0001014146690001046f01dc002c00004666005a00004663002c00004660465d0009465a050007df000802cd00094657014000094654002a4651002907de016c464e464b079903ff4648017703df000607904645028f0027464201ca0027463f01c9046b463c01220121012000830082463901c9076c46364633000001c800a90002463000a70000462d0317076b001b00010032462a000100264627000100264624050b000001c84621000004ff461e0000461b028d0000461805aa4615001205a90002000e018a0000461201840000460f01d70000460c01ce0000460900c400c300c200b500b4074000244606049504890157001b00030765027801480764072501470002
        else
          if p < 30 then
            0x44604454939044402420005041249360781016c078006f74933493003960395011e030f02c5492d0099027d492a080e03c6056f0233051d4927051a021107750070006f492400650064492106b902a806b800650064491e023d023c06b7491b06b2011e4918017e069c491503d7069b4912014a0696069506940693490f02cc02cb490c02ca0676490902ac490602ab49030673490002a748fd000348fa067248f7021148f4000602a548f1005e48ee06710005020f48eb029d0670029c029b066f48e8029a020b48e5000348e205e2028648df066e48dc023b48d90233066b48d6005e48d3039e066048d0037f000348cd036a0003027c48ca005e027b48c7060802a748c4029a020b48c10233080d48be080c021148bb0063006248b8004e004d48b5000348b2036a48af000203e148ac000004c701cc000048a901ca002748a6070902a748a3028648a0066e080b489d037f489a00f0001500eb00ea0013005e48974894005e027b489106ef0279488e080a03c9488b4888080900044885018c06e10003018b06e04882000206de0003018506dd000300f506db000300f506d9000100f406d8080803bc0016487f0002080700a900020806080501a506ad000306ac06ab067f487c067e06d3027948790003487602780003039d039c000348734870486d0002080400010323486a000302c60010000302a44867000302854864000100a84861485e0653001b00030650001000030649001000030648485b000300f54858000100f44855485203bc001608030002484f05c30002000e05c10002484c000348494846000106ce0549000101464843484005b50014000305b40010000305b3483d000305a8027808020002483a48370007075248340007080148310007059105900092058f058e00910638482e073b482b03e903e800b7019b07d107d003ad00094828035b0007035a03594825029e02700305482201f80092481f033d080004a50234047b07c4047302a7481c0005481907b00005481603650005481307ff07fe4810010d480d0053009007fd480a024207fc4807023e07fb4804054d054c023507fa0329480107f9025247fe02510233051d47fb017547f80004015547f5015407f8002847f20065006447ef0050004f47ec023407f747e907f602a747e6023d023c47e30233066b47e001a347dd0620032947da061f019347d7061e061d061c061b060802a747d4029b47d147ce025247cb0251025047c806050604023f023e023d023c47c50603023b47c2023647bf47bc47b902350602023447b647b3023347b047ad47aa00020601022f000947a7022e000747a447a100340600479e000205ff479b020005fe029a020b05e4004e004d479805e0479500b7023805db05da004e004d4792003d003c478f478c0034041b478905d203ff
          else
            if p < 31 then
              0x4ac500514ac2001703414abf08284abc0340000400054ab900b306ee034000044ab6042800044ab34ab0000406e7003e001706e6003a4aad03754aaa000402544aa70004034c4aa40004047a4aa1000801c000af4a9e07b34a9b037f03294a98032803294a95082707a900274a92036e045a00ac00ab4a8f001c00ab4a8c001c009d4a89001300f300004a86008a00334a8301fb00ef4a80014807640725014700020724005a000007234a7d03b7001403164a7a0014009f4a77009e009d4a740013009c4a7106f0009c4a6e052505244a6b0012008a00334a680760000201f14a654a620012036c4a5f001201944a5c0012075e00024a59018a00004a56031608260014009c06d105250524060d00124a530002000e03c200004a5005d005cf0012006e4a4d009b02ab050308144a4a03d708114a4702cc02cb002f08104a440006082504b6009904b504b406f74a414a3e0099027d4a3b00034a38036a0003027c4a35005e027b4a32005e027b4a2f06ef02794a2c4a29080900044a26018c06e10003018b06e0067f0824067e06d302794a2300034a20027800034a1d4a1a000103234a17000302c60010000302a44a14000306490010000306484a11080300024a0e05c30002000e05c100024a0b08230007059105900092058f4a08073b4a0501f800924a0249ff00530090054c023507fa032949fc07f9025249f9025107f8002849f649f3000203e101f5000249f001f4003449ed07ea49ea000801f4003449e701f2072949e4014849e107250147000207240003065000100003064c49de000307e549db08220637063601f206d049d849d5000201f149d2000249cf03c2000049cc05cb0002000e05ca000249c9024a0002000e022d000249c60087008649c30083008249c0000b000a49bd007902e20821006e02e149ba49b7006d000800720820056049b4055c0008007b49b1001a007204810480047f0071081f007949ae0562007902e249ab006e02e1081e07bd006d000807bb006d000807b90129000807b80128001a07b60118000807b50117001a07b40116081d49a803d707ab01aa081c01a9007249a549a2007202e9499f0050004f499c499902ce00084996081b001a0072014d4993007202494990007b014f001a0072014d498d04e0081a001a498a01b501b4007204814987047f00714984060c007149810070006f497e0070006f497b02af02ae060a02470246497808190818497505d500af497205bc0002496f006e496c009b4969000907a249660009081749630009043d4960081600e4495d01b501b4495a01a7000849570815050402ab0503081449540813029e49510812029c494e03d70811494b02cc02cb047302a74948002f0810494500064942070b0006493f080f0006493c04b6009904b504b4009804b306800006
            else
              0x4c9f083d036b4c9c00fe00fd4c99004c010f4c96004c010f4c93083c001a4c90083b02424c8d0048010c04ef040304024c8a017901784c87083a083906604c84037f4c810436011e4c7e04340008038e4c7b0008033a4c78001a026c00074c750233074d4c72020201154c6f041e041d4c6c041c00074c69073a01154c664c63000204044c6000000112040000074c5d4c5a4c5703ff4c544c51010603fe034f4c4e4c4b4c4803fd4c4503f803f74c4203f600fc00f803f503f407394c3f034703464c3c03ec4c394c3603de4c3303d703d6038b0730072f072e4c30038a072d4c2d037f4c2a03f600fc4c2703d707274c24083801064c21010501044c1e00fb00194c1b06fe03ff03464c1803ec08374c15037f034d4c1206f3034c4c0f000403454c0c0004068f068e01060610060f00d24c0905fd4c0601ff00024c0301f500024c004bfd079903ff4bfa03d703d64bf703d70836002d078a4bf4046303f600fc4bf100fb00194bee00fb00194beb00f000154be80519000400f701c54be5000100a84be2005b00934bdf009c02804bdc4bd900f200f14bd600f000154bd300ef07384bd000ef04bf4bcd04be0014005b00934bca0003076502784bc703f000144bc401680014000307634bc1000101464bbe4bbb4bb80014075f018c06e10003018b06e00001003206df4bb503bb0012031b4bb2001206d500ef04bf068c04be001400034baf0010000103234bac065a06590014083503bb001200ae4ba900ad00794ba600e600794ba300e600764ba000e30388055b038708344b9d029e08334b9a001701aa4b9701a908324b9408314b9105d203ff00064b8e080f00060045010b00064b8b08304b88082f001700054b8500df4b820048010c0109003c010800da4b7f4b7c082e02a74b7903a103a04b7606604b73037f4b70082d00170051082c0017082b4b6d03e24b6a043400084b67043200084b640430073e4b61082a03ff4b5e038d038c072d4b5b037f000602be4b58070902a74b5500da02884b524b4f06fe03ff06fa03ed06f94b4c06f8034703a103a04b490006039f4b464b43038d038c4b4006f6038a00da06f54b3d00034b3a038600014b3700d8038303824b344b314b2e0381000603804b2b4b284b25037f4b224b1f00d2037200b0037103704b1c036f036e4b1900ac4b164b13033503294b1003284b0d03eb00044b0a03ca001703454b07000403434b0400b7036e4b0100ac03294afe06e208294afb00d200d14af800d000ab4af5001c068f068e0106066d4af24aef000302854aec0003027c4ae90610060f00d200054ae600cc00cb4ae3000407f602a74ae000de0796000400dd079500174add063d00b907ed052a00174ada4ad7000803444ad4000803794ad100b703434ace00b703414acb072a00034ac8049700b500b4
    else
      if p < 37 then
        if p < 34 then
          if p < 33 then
            0x3f8086704dd4e1c04dc04db4e19001a4e16017703df4e1304d203de017404d103dd4e100170000404d04e0d016f4e0a04cf00174e07016c086604ce4e04001a4e0103d7086504cd4dfe016b4dfb04cc086404c9014a0863014904c8086204790478078c047702ca0861047302a70860085f4df80777051a02110775048f4df50017048c4df20017014904c8085e076d02a7085d01cf06624def01ce00004dec01cc00004de903d003cf016a4de600f000154de3016800144de00105010400064ddd085c076e4dda00174dd7082a03ff01604dd4015f085b0574001a05730572015b048d4dd1015b4dce03ca0017048c4dcb001704874dc8015205df4dc500b64dc20157001b00d907944dbf04874dbc015204854db9048400064db60784085a03c6056f04854db307764db0052a001704e5085900044dad0858001707720857001704990856001705d500af4daa05bc00024da74da403d70811047302a70855085402a708534da1000203e14d9e000004c701cc00004d9b01ca00274d984d950002080700a9000208064d9200020804000101414d8f002c00004d8c014000094d8901ca00274d8601c9046b4d8301c9076c4d804d7d000001c800a900024d7a000100264d77050b000001c84d7400000852028d0000085105aa0850001205a90002000e4d710022056b0760000201f14d6e000901190233083e084f041e041d084e4d6b083d036b084d0048010c04ef040304024d68083a08394d65083801064d62010501044d5f00fb00194d5c00fb00194d5900f0001500f701c54d56000100a84d534d5000f000154d4d00ef07384d4a00ef04bf084c04be0014000307650278084b03f00014084a4d4700144d4403bb0012031b4d4100120076084900e30388055b038708324d3e083100054d3b00df082e02a7084803a103a00847082b4d3803e208294d3500d200d14d3200d000ab4d2f001c01c000af4d2c00ab4d29001c009d4d26001300f300004d234d2003b7001403164d1d0014009d4d1a0013009c4d1706f0009c4d1405250524084600120760000201f14d1108450012036c084400124d0e0809000407ea4d0b0008000b000a4d0807b60118000807b50117001a04e0081a001a06844d05012d4d020009012a4cff012900080233080d4cfc4cf90009011f0438075800084cf602d000084cf304320008007b0756001a007207554cf04ced040b00084cea4ce7000803574ce400084ce1006c001a04384cde00084cdb043708434cd8043707054cd50436011e4cd20409011e4ccf039300044ccc4cc900044cc60002056d011b011a4cc34cc0000901194cbd000708014cba00070842007e000700e708414cb7001a0840006c001a083f4cb4001a4cb101154cae00764cab00e3007000e200e10233083e4ca8041e041d4ca54ca205d203ff
          else
            0x4fb7000100264fb4018400004fb1086f00004fae000600454fab086c0000052701cf06624fa801ce00004fa501cc00004fa205bc00024f9f01cc00004f9c01ca00274f994f9600020807000101414f93002c00004f9001ca00274f8d01c9046b4f8a01c9076c4f87000100264f8400f701c54f8101c000af4f7e000b000a4f7b4f7801be01bd4f75000708954f7207cc001a08374f6f037f4f6c000707d5089407ce001a0893057e001a0892055c000808914f69001a04e04f66001a4f6304df07c8033d089004a507b401164f604f5d04df058b4f5a0589016f4f570589016f4f540588001a033a4f51001a4f4e058701ae049f049e01ae049d088f00174f4b06b1011c01ab4f480016007e00074f4500794f4200e600794f3f088e4f3c02ee02ed4f390071041f00614f3600d301a6071803364f33017e0715088d4f30037f055a4f2d037f03294f2a06e20001088c04c100054f2707ff00054f24088b000501ec4f214f1e00c800c70683088a001a01a34f1b0620000108890256000108884f184f1503d707274f120588001a4f0f0582001a4f0c088707c70234047b07c4019b0886088507b34f09037f01a64f060336055a4f03037f03704f00088401a64efd033605444efa0335054301a40331019b4ef7088303294ef408824ef1053e0017053d4eee08814eeb053c019a01974ee80008053a4ee5001a4ee20539015201930538088005370191087f4edf052c00174edc052b049102500523087e0522052107ad0233051d087d4ed904da01524ed603d707ab05370191087c023307a8087b05fa01e64ed3000101e44ed0000101e04ecd03294eca078e4ec7052b04914ec403d7087a08794ec1015204994ebe0017048f4ebb0017032703260196009d4eb8001301944eb5001200d14eb200d003294eaf07f90233051d087802330877087600034eac036a00014ea90536000101e04ea6002d01de4ea300f7065b4ea0000306464e9d00034e9a07e8000300f507e700034e9707e3000501894e94002d01de4e91050e01dd4e8e07a701dd4e8b00014e8801dc000300f54e8500014e820875000102250874087305b50014000305b400100001046f01dc002c00004e7f000100264e7c018400004e7900244e7604950003076502784e73000908174e700009087201db00094e6d4e6a017e069c0871063e001701264e6701240870000002d1086f00004e6403294e6106e24e5e004c010f4e5b004c086e02194e580218000600454e5501a34e5207494e4f003601070746017703df4e4c086d03ff4e4904ee03ff4e4603d70727003b4e43039b086c000005274e400582001a4e3d057e001a4e3a086b016f03294e37086a04dd4e3404dc4e3103d707ab0869016c08684e2e079903ff4e2b017703df03294e28078e052d4e25016f4e2204ee03ff4e1f
        else
          if p < 35 then
            0x3110131515508c60009087208c500095152514f000700d407c90007514c02cd00095149026c0007514608c403d708c308c203d7069b076d02a75143000608c10830000608c05140030f02c508bf01a802c1513d000602be513a000302ba08be023307a851370050004f51340072014d51310070006f512e08bd03d7081108bc02cc02cb08bb03d7069b08ba014a069608b902cc02cb08b802ca067608b702ac512b08b602a7512808b502115125000602a551220005020f511f029d0670029c029b066f511c029a020b511908b4023b51160233066b5113029a020b51100233080d510d005e08b3510a000302a4510700030285510407f602a751010233066b50fe023308b250fb004e004d50f80298003a50f5018d003a50f2028f002750ef028d000050ec01ce000050e9082e02a750e6068f068e0106066d08b150e30003028550e00003027c50dd000308b0049700b500b450da01fb00ef50d7008a003350d40099027d50d10003027c50ce005e027b50cb005e027b50c806ef027950c550c2018c06e106d3027950bf0803000250bc0003064c50b905ca000250b60087008650b308af0007084208ae000750b00270030508ad026c000750ad0267017650aa0263000208ac076d02a750a7000508ab088b000508aa50a4000650a1010200c10301509e000602be509b000502535098032908a908a8032908a7061f023307a850950006077350920072014d508f00720249508c00650064508908a602a75086060802a750830233080d5080032908a507f9025208a4025107f602a7507d023d023c507a032908a3061f019308a2061e060802a75077029b08a15074025208a002510250089f06050604023f023e023d023c50710603023b506e0236089e506b0234089d50680233089c5065022f00095062022e0007505f003d003c505c018d003a5059006300625056089b00345053022d0002505001ff0002504d002d0227504a000102255047000101e45044089a004c5041021e003a503e03290899086a08980009503b081908185038080c02115035006300625032004e004d502f080a03c9502c000101465029017550260004004e004d5023003d003c5020020a004c501d003d003c501a003b06685017003b0515501408970002056d011b011a50110233083e500e0610060f00d2089605fd500b01ff0002500801f500025005009c02805002005b00934fff000306484ffc05c100024ff901f800924ff601f500024ff301f400344ff001f400344fed01f207294fea01484fe70725000307e54fe401f206d04fe1008300824fde007e00074fdb0001088c04c1000108884fd805fa01e64fd5000101e44fd2000101e04fcf000101e04fcc002d01de4fc9000306464fc600034fc307e8002d01de4fc0050e01dd4fbd07a701dd4fba002c0000
          else
            if p < 36 then
              0x7d107d008ff07e903ff08fe0415010d52c602ce000852c3016c0868080b08fd037f52c00432000852bd040b000852ba0409011e08fc0002040408fb08fa03ff08f908f803fd08f703f803f700f803f503f4073908f60347034608f503ec072e08f4038a072d08f3037f034608f203ec083708f1037f52b700fb001952b403f0001452b10168001408f0082a03ff072d08ef037f08ee08ed037f52ae03eb000408ec08eb0004037508ea000452ab000203e152a8000208e9022d000208e808e7086d03ff52a500f0001552a201680014529f01050104529c0157001b52990002080400a9000252965293083a0839529001050104528d00fb0019528a00fb0019528700f00015000100a85284528100f00015527e03bb0012527b03b7001452780845001252750809000403b008e600e4019b52720885024c526f000408e507e903ff08e4526c03a55269062b04b203a3526603a20781016c078006f7526308e3080b08e2037f01555260015408e1040b000808e008df0008038e525d000808de08dd03ff08dc06fe03ff083708db037f08da082a03ff08d9038d038c08d806fe03ff08d706f8034708d6038d038c08d506f6038a000308d4038608d308d2038108d108d0037f037200b00371037008cf036f0379525a00b7037552570004034c5254000400ab5251001c036c524e00120194524b001200035248036a0003524508ce000302a408cd00cb524200040254523f00040359523c029e08cc52390004034d523606f3034c5233000403455230000408cb051900040003522d0010522a082d00170345522700040343522400b700cb522100040343521e00b70341521b072a03415218082801ab52150016088d08ca037f009d521200130194520f001200d1520c00d00003520907e3000300f55206084a52030014031b52000012083251fd083100d151fa00d000ab51f7001c00ab51f4001c009d51f1001300f3000051ee031651eb0014009d51e8001307ea51e500080311013151e2000302ba08be005e08b351df000302a451dc0003028551d90003028551d60003027c51d300b500b451d001fb00ef51cd0003027c51ca005e027b51c7005e027b51c40803000251c10003064c51be05ca000251bb0263000208ac00c1030151b8089b003451b5022d000251b201ff000251af011b011a51ac01ff000251a901f5000251a6009c028051a30003064851a005c10002519d01f50002519a01f40034519701f400345194000307e5519100030646518e05bc0002518b000b000a5188000508c95185007908c85182007202e9517f08c703d7087a007902e2517c047f00715179060c007151760070006f5173517001a700080070006f516d00650064516a0065006451670050004f5164023407f7516107ef07ee515e033707eb515b018a00005158
            else
              0x54a0000101e0549d000101e0549a000100265497000101415494000100265491548e00000907548b000004c7090600000852028d00000851018a00005488028d0000548501ce00005482008a0033547f002c0000547c01840000547901ce0000547601cc0000547301cc00005470002c0000546d546a0157001b01ab54670016000b000a54645461083c001a545e090b001a545b07ce001a545807cc001a54550589016f54520589016f544f0588001a544c0071041f54490588001a54460582001a54430582001a5440057e001a543d086b016f085b0574001a543a0022056b00015437090a0076543400e35431000906a9542e006c001a0076542b00e3007b5428001a07fb5425054d0893057e001a08915422001a033a541f001a0001541c0536000109090875000102250874085f541907770829541600d2009c09080525002d02275413000102255410000101e4540d00010146540a005b00935407014854040725000108885401000101e453fe000101e053fb000101e053f8002d01de53f5000353f207e8002d01de53ef0001002653ec0001014153e90001002653e600f701c553e353e00815050453dd003e001753da0048010c000553d705ec53d40000090753d10048010c005153ce001753cb088707c753c803ca001753c50858001704990856001753c2000004c7090600000852028d0000085153bf08380106090500ef04bf090453bc0017077253b90017083353b60017049d088f0017087953b30152049953b00017048f53ad0017002453aa0495003b53a7039b048f53a40017048c53a10017076e539e0017048c539b0017048753980152048753950152018a00005392028f0027538f028d0000538c01ce00005389008a003353865383018c06e1002c0000538001840000537d086f0000537a01ce0000537701cc0000537401cc0000537101ca0027536e536b00020807002c0000536801ca0027536501c000af5362535f04240423535c00fb0019535903f00014535601680014535301680014535001050104534d0157001b534a00020804534701050104534400fb0019534100fb0019533e03bb0012533b03b7001453380845001203a3533503a200ab5332001c036c532f00120194532c001201ab5329001601945326001200d1532300d00003532007e3084a531d0014031b531a001200d1531700d000ab5314001c00ab5311001c0316530e001400b500b4530b011b011a5308000b000a530553020444024252ff0129000852fc02d0000852f90129000852f60437084352f30437070552f00436011e083f52ed001a52ea0436011e52e70434000852e40434000852e10432000852de0430073e52db09030008047a0902000852d80002000e52d50424042352d209010421069e52cf059f52cc01b501b452c9073b0900019b
      else
        if p < 40 then
          if p < 38 then
            0x567701680014567401680014567101050104566e00020804566b01050104566803b70014084a5665001403165662001400b500b4565f0061565c00d301605659015f00065656070b07fe5653010d00065650070a000602be564d0175564a000456470409011e034d564406f3009d56410013005e08b3563e0005563b00b30005563800b3026701765635563203eb000408ec08eb0004037508ea0004562f080900040155562c0154037556290004034c56260004025456230004034c562000040345561d00040345561a000456170022056b0829561400d2009c090805250148561107250003560e07e8560b03bb0012560808450012036c56050012019456020012019455ff001200d155fc00d0000355f907e3031b55f6001200d155f300d0011b011a55f055ed01a506ad066d08b155ea000355e708ce000302a408cd000355e40010000300f555e1000302a455de0003028555db0003028555d80003064c55d50003064855d2000307e555cf017355cc0625089605fd55c955c60002000e55c3000208e9022d000208e800a9000255c00803000255bd05ca000255ba022d000255b701ff000255b401ff000255b105c1000255ae0001014655ab018a000055a8000b000a55a555a200c800c70072559f05650072559c0911007202e955990065006455960065006455930050004f559007c90007558d0050004f558a0072014d55870072014d558400720249558100650064557e00830082557b557801a506ad5575017e06a607c10007557207b40116556f556c017e069c06845569012d00da55660910047f0071090f023407f75563066d08b15560003d003c555d01cf0662555a00035557036a0003555408ce000302a408cd000355510010000300f5554e00f30000554b000302ba08be000302a455480003028555450003028555420003027c553f01fb00ef553c0003027c55390003064c5536000306485533000307e5553000030646552d552a0115090e5527063d00b901a35524062e0006079f55210173551e062501a3551b062000d9079455180070006f5515080c02115512003b0515090d089605fd550f05fa01e6550c5509003a04fb5506003a090c012655030124004e004d55000298003a54fd018d003a54fa0087008654f70006077354f4018d003a54f10063006254ee021e003a54eb0063006254e8004e004d54e5004e004d54e254df0002000e54dc000203e154d9000208e9022d000208e800a9000254d6000100a854d30803000254d005ca000254cd0263000208ac022d000254ca01ff000254c701ff000254c401f5000254c1009c028054be05c1000254bb01f5000254b805bc000254b5000154b2090a000154af05360001090908750001022508740001022554ac000101e454a90001014654a6005b009354a3000101e4
          else
            if p < 39 then
              0x3c583300030646583000d90794582d003b0515090d582a003a090c0298003a5827018d003a5824018d003a582107ea581e0008089b0034581b5818000208075815000208040003064c5812000307e5580f580c000208e9022d000208e800a90002580905ca00025806022d00025803018a00005800091500310030002d022757fd0087008657fa000100a857f70001090908750001022508740001022557f40001014157f1002c000057ee002c000057eb002a09140029028f002757e80083008257e500f3000057e20001002657df0001002657dc090600000852028d00000851028d000057d90184000057d6000b000a57d357d002ce000857cd000707d757ca000707d557c707ce001a57c40582001a57c10582001a57be057e001a57bb006c001a0893057e001a089157b8001a57b5088707c701c000af57b209150031003000ae57af00ad084157ac001a083f57a9001a019b57a60885000508c957a30005025357a0579d086b016f002d0227579a579703ca001700ab5794001c05fa01e6579100870086578e000100a8578b009c02805788000109090875000102250874000102255785000101e45782005b0093577f000101e4577c000101415779002c00005776002c0000577357700157001b02cd0009576d08980009576a576700fe00fd5764082f0017002a091400295761016c0868575e082d0017033a575b001a087957580152028f00275755575200fb00190006574f07880006574c0784024c57490004085f5746077700f701c55743005157400017573d085800170499085600170772573a0017049957370017048f57340017048f5731001700830082572e01cf0662572b00f30000572801fb00ef572500010026572200010026571f090600000852028d00000851028d0000571c01ce00005719008a0033571601840000571301ce0000571001ab570d0016570a00070753570700f00015090500ef04bf0024570404955701018c06e156fe03f0001456fb0168001456f80168001456f503b70014084a56f20014031656ef0014000656ec070a009d56e9001356e60022056b009c09080525014856e3072556e003bb001256dd08450012036c56da0012019456d70012019456d40012031b56d1001200030913001009120002000e000b000a56ce01a802c156cb56c80009011f56c50009011f56c202d0000856bf0434000856bc0434000856b90432000856b601b501b456b30432000856b0040b000808e1040b000808e008df0008038e56ad000807ea56aa000856a70007075356a40007075256a1081600e4569e01a70008026c0007569b569801be01bd56950036010756920430073e568f00f000150379568c00b7089b00345689568608380106090500ef04bf0024568304955680018c06e1567d00020807567a03f00014
            else
              0x13000159f805360003064659f559f20002080400a9000259ef000100a859ec000109090875002c000059e90001002659e60184000059e359e0017e069c0126091a012459dd004c086e59da062b04b259d700360107015559d4015459d1086b016f085f59ce077701cf066259cb59c800f00015000659c5085c076e59c2001759bf03ca001759bc082d0017000659b9078459b60858001705bc000259b359b0000004c7000359ad07e3000300f559aa0001014159a7002c000059a400f3000059a100010026599e090600000852599b0838010600f701c5599801fb00ef5995090500ef04bf084a59920014598f03bb0012031b598c00120829598900d201c000af5986009c02805983598003b700140316597d0014009c09080525597a08450012000b000a597759740009012a597101290008596e0009011f596b040b000808e1040b000808e008df0008596801a7000859650409011e011b011a0919596200070842595f000700d407c90007595c59590115090e5956083c001a59530048010c038e59500008594d08380106034d594a06f3089605fd5947594400fb001900f701c5594101fb00ef593e008a0033593b090500ef04bf5938018c06e1593503f00014084a59320014592f03bb0012031b592c00120003091300100076592900e308335926001700065923083000065920010200da591d091000060773591a59170430073e591403eb00040829591100d2066d08b1590e0005590b00cc00cb590800040379590500b700b500b40918017559020004000558ff00b308ec08eb0004037508ea0004037558fc000401c000af58f900ab58f6001c009c028058f3005b009358f058ed03b70014031658ea0014009c09080525014858e7072558e408450012036c58e1001209120002000e000358de036a58db08090004000358d807e8000358d508ce0003064858d20803000258cf05c1000258cc58c9000203e107ea58c6000858c3000208070003064c58c0000307e558bd58ba000208e905ca000258b7000b000a58b4007b0917001a007958b10562007902e258ae007258ab09110072014d58a80072014d58a50072024958a207b40116589f047f0071090f0070006f589c05bc00025899589600090817589302ee02ed58900071041f588d08150504588a0444024206f7588708e300650064588400035881036a080c0211587e587b000004c7005e08b358785875080900040003587207e80003586f07e30003586c08ce000302a408cd000300f55869000302a4586600030648586308030002586005c10002585d00010146585a5857073b090003595854029e0005585107ff0219584e021807fb584b054d003b5848039b023407f75845004e004d5842583f000203e10001583c05365839004c04f3020a004c58360916003e0017003d
        else
          if p < 41 then
            0x7fb0932054d033a0931001a000109300536085f092f07770829092e00d2002d02275b9f5b9c018c06e15b99000208075b960002080400010026092d00010141092c000100265b93092b0815050407fe5b90010d092a0048010c01755b8d00040929088707c7092803ca00170927000004c709260838010609045b8a001707720925001708795b87015201555b840154076e09240017028f00275b8101485b7e072500035b7b07e8002c00005b7801840000092300035b7507e3002c000009225b7200fb0019000300f55b6f092103bb0012092003b700145b6c0845001200ab5b69001c00a900025b66084a5b630014031b091f00120316091e0014000b000a5b605b5d012900085b5a02d000085b570129000807c900075b545b510430073e07c100075b4e07b401165b4b5b48073b09005b45016c08685b420409011e5b3f00fb00195b3c03eb00045b39000203e15b3600f00015000300f55b3300f300005b3001fb00ef5b2d5b2a03bb00125b2703b700145b2408450012019b5b2108850006079f5b1e06f75b1b08e300d907945b18038e5b15000803795b1200b700ab5b0f001c00035b0c036a00cb5b09000402545b060004034d5b0306f3000607735b0000cb5afd0004009d5afa001300a900025af7000100a85af4084a5af10014031b5aee0012009c02805aeb03165ae80014005e08b35ae500b500b40918005b00935ae2080300025adf0003064c5adc05ca00025ad9089b00345ad6011b011a0919008a00335ad3000306485ad005c100025acd000307e55aca000b000a5ac7007908c85ac4007202e95ac1007902e25abe047f0071090f5abb0071041f023407f75ab808c50009091d5ab5000906a95ab2006c001a02cd00095aaf000602be5aac0070006f5aa9005e08b35aa6004e004d5aa3028f00275aa0066d08b15a9d00b500b40918005b00935a9a01485a97072500035a9407e8080300025a910003064c5a8e05ca00025a8b026c00075a88000508aa091c00055a8505ec000502535a8200515a7f0017006500645a7c003d003c5a79089b00345a76002d02275a73089a004c5a70021e003a5a6d080c02115a6a003b5a67039b020a004c5a64003b0515090d011b011a0919089605fd5a61008a00335a5e5a5b018c06e1000306485a5805c100025a555a5200020807000307e55a4f05fa01e65a4c000306465a495a4600020804002c00005a43000100265a40018400005a3d01cf06625a3a05bc00025a3700035a3407e3000101415a31002c00005a2e000100265a2b000b000a5a285a25000708955a2207cc001a5a1f000707d508915a1c001a083f5a19001a033a5a16001a00795a13088e069e5a10059f5a0d01b501b400615a0a00d3091b00c800c701a35a0706205a04088707c705fa01e65a01087959fe0152009d59fb
          else
            if p < 42 then
              0x7735d7301755d700004009c02805d6d005b00935d6a01485d67072500035d6407e85d6100020807000b000a5d5e07b401165d5b5d5802ee02ed5d550071041f00035d5207e800035d4f07e3000300f55d4c02195d490218003b5d46039b00d907945d435d40000208075d3d0002080400a900025d3a000100a85d3700f300005d34000b000a5d315d2e006c001a08415d2b001a083f5d28001a000100a85d25009c02805d22005b00935d1f5d1c082f00175d19082d001700515d16001700f300005d1301fb00ef5d10008a00335d0d5d0a018c06e101485d070725000b000a5d045d0101b501b45cfe081600e45cfb01a700085cf8018c06e15cf5000208075cf20002080407fe5cef010d01755cec000401555ce9015401485ce6072500035ce307e800035ce007e3000300f55cdd00a900025cda000b000a5cd707c900075cd407c100075cd107b401165cce000300f55ccb00f300005cc801fb00ef5cc50006079f5cc200d907945cbf000607735cbc00a900025cb9000100a85cb6009c02805cb3005b00935cb0008a00335cad000b000a5caa5ca70071041f5ca4000906a95ca1006c001a005b00935c9e01485c9b072500035c9807e800055c9505ec00515c920017003b5c8f039b008a00335c8c5c89018c06e15c86000208075c830002080400035c8007e3000b000a5c7d083f5c7a001a069e5c77059f5c7401b501b45c710002080400a900025c6e000100a85c6b5c68062b04b201555c6501545c62082d001700035c5f07e3000300f55c5c00f300005c5901fb00ef5c56009c02805c53000b000a5c505c4d01a700085c4a000700d407c900075c4701fb00ef5c44008a00335c415c3e018c06e100065c3b0102000607735c3801755c350004009c02805c32005b00935c2f01485c2c072500035c2907e80316091e00145c2600020807092103bb0012000b000a5c2307b401165c20038e093b00085c1d02ee02ed5c1a0071041f00035c1707e800035c1407e3000300f55c110316091e001402195c0e0218003b5c0b039b093a03eb000400d907945c085c05000208075c0200020804092103bb001200a900025bff000100a85bfc000307e55bf900f300005bf6080300025bf3000b000a5bf00072093905655bed006c001a006500645bea08415be7001a083f5be4001a00030938036a000100a85be1009c02805bde005b00935bdb000307e55bd85bd5082f00175bd2082d00170937003a04fb004e004d5bcf00515bcc00170936000203e100f300005bc901fb00ef5bc6080300025bc3008a00335bc00001093005365bbd018c06e1000100265bba0927000004c701485bb70725002c00005bb4000b000a5bb15bae090b001a093507ce001a093407cc001a5bab01b501b45ba8086b016f5ba5081600e45ba201a700080076093300e3
            else
              0x94701b501b4015509460154000b000a094807c900075e69008a0033093e000607735e66005b00930941000b000a5e63094502ee02ed5e600071041f00035e5d07e3021909440218003b5e5a039b5e5700020804000b000a5e540943006c001a08415e51001a083f5e4e001a000100a80942009c02805e4b005b009309415e48082f00175e45082d001700510940001700f30000093f01fb00ef5e42008a0033093e093d018c06e10148093c0725000b000a5e3f5e3c01b501b45e39081600e45e3601a700085e33018c06e15e30000208075e2d0002080407fe5e2a010d01755e27000401555e24015401485e21072500035e1e07e800035e1b07e3000300f55e1800a900025e15000b000a5e1207c900075e0f07c100075e0c07b401165e09000300f55e0600f300005e0301fb00ef5e000006079f5dfd00d907945dfa000607735df700a900025df4000100a85df1009c02805dee005b00935deb008a00335de8000b000a5de55de20071041f5ddf000906a95ddc006c001a005b00935dd901485dd6072500035dd307e800055dd005ec00515dcd0017003b5dca039b008a00335dc75dc4018c06e15dc1000208075dbe0002080400035dbb07e3000b000a5db8083f5db5001a069e5db2059f5daf01b501b45dac0002080400a900025da9000100a85da65da3062b04b201555da001545d9d082d001700035d9a07e3000300f55d9700f300005d9401fb00ef5d91009c02805d8e000b000a5d8b5d8801a700085d85000700d407c900075d8201fb00ef5d7f008a00335d7c5d79018c06e100065d7601020006

private def positions (j : ℕ) : ℕ :=
  (positionsPage (j/512) >>> (16*(j%512))) &&& 65535

private def entryPage (p : ℕ) : ℕ :=
  if p < 9 then
    if p < 4 then
      if p < 2 then
        if p < 1 then
          0x2a88600000000000000000002a68600000000000000000002a48600000000000000000002a44700000000000000000002a28600000000000000000002a186000000000000000000029a86000000000000000000029847000000000000000000029807000000000000000000029286000000000000000000029247000000000000000000029207000000000000000000029087000000000000000000028a86000000000000000000028947000000000000000000028686000000000000000000028647000000000000000000026a86000000000000000000026847000000000000000000026247000000000000000000025546000000000000000000025507000000000000000000025487000000000000000000025447000000000000000000025187000000000000000000025147000000000000000000024a86000000000000000000024a47000000000000000000024587000000000000000000024547000000000000000000021a86000000000000000000021a47000000000000000000021a0700000000000000000002188700000000000000000002158700000000000000000002154700000000000000000002128700000000000000000002018700000000000000000001aa8600000000000000000001aa0700000000000000000001a88700000000000000000001a84700000000000000000001a28700000000000000000001a247000000000000000000019546000000000000000000019487000000000000000000019187000000000000000000018a87000000000000000000018a47000000000000000000018587000000000000000000018546000000000000000000016546000000000000000000016487000000000000000000016407000000000000000000016187000000000000000000016146000000000000000000016107000000000000000000016047000000000000000000015946000000000000000000015887000000000000000000015846000000000000000000015646000000000000000000015607000000000000000000015446000000000000000000015246000000000000000000015146000000000000000000014987000000000000000000014946000000000000000000014687000000000000000000014546000000000000000000012a87000000000000000000012a47000000000000000000012587000000000000000000012546000000000000000000012507000000000000000000012447000000000000000000012147000000000000000000010247000000000000000000009a47000000000000000000009a07000000000000000000009887000000000000000000009547000000000000000000009287000000000000000000008187000000000000000000006a87000000000000000000006587000000000000000000006507000000000000000000006447000000000000000000006147000000000000000000004247000000000000000000002547000000000000000000002187000000000000000000001a8700000000000000000000124700000000000000000000098700000000000000000000094700000000000000000000068700000000000000000000064700000000000000000000aa86000000000000000000009006000000000000000000008006000000000000000000002204000000000000000000006006000000000000000000005546000000000000000000001104000000000000000000004006000000000000000000002406000000000000000000002006000000000000000000001806000000000000000000001006000000000000000000000906000000000000000000000806000000000000000000000606000000000000000000000406000000000000000000000206000000000000000000000106000000000000000000000086000000000000000000000046000000000000000000002944000000000000000000002804000000000000000000002644000000000000000000001984000000000000000000001684000000000000000000001404000000000000000000000884000000000000000000000444000000000000000000000284000000000000000000000144
        else
          0x90807000000000000000000086547000000000000000000086507000000000000000000086108000000000000000000086047000000000000000000085947000000000000000000085907000000000000000000085888000000000000000000085288000000000000000000084908000000000000000000084847000000000000000000084247000000000000000000084188000000000000000000082548000000000000000000082508000000000000000000082447000000000000000000082147000000000000000000081a0700000000000000000008194800000000000000000008190800000000000000000008188700000000000000000008184700000000000000000008128700000000000000000008124700000000000000000006a608000000000000000000069a08000000000000000000069888000000000000000000069807000000000000000000069207000000000000000000068647000000000000000000068607000000000000000000068587000000000000000000065608000000000000000000065487000000000000000000065188000000000000000000064a47000000000000000000064a07000000000000000000064987000000000000000000064588000000000000000000064208000000000000000000064087000000000000000000064007000000000000000000062688000000000000000000062607000000000000000000061a07000000000000000000061208000000000000000000061087000000000000000000061007000000000000000000060608000000000000000000060487000000000000000000060407000000000000000000059608000000000000000000059487000000000000000000059188000000000000000000058a88000000000000000000058a47000000000000000000058a07000000000000000000058987000000000000000000058208000000000000000000058088000000000000000000058048000000000000000000058007000000000000000000056487000000000000000000056408000000000000000000056048000000000000000000056007000000000000000000055287000000000000000000055207000000000000000000054a87000000000000000000054a48000000000000000000054607000000000000000000052a8700000000000000000005240700000000000000000005210700000000000000000005208700000000000000000005204700000000000000000005160700000000000000000004a68700000000000000000004a60700000000000000000004a44800000000000000000004a148000000000000000000049a87000000000000000000049a07000000000000000000049208000000000000000000049087000000000000000000048608000000000000000000048487000000000000000000048248000000000000000000048187000000000000000000042688000000000000000000042608000000000000000000042507000000000000000000042487000000000000000000042447000000000000000000042187000000000000000000042147000000000000000000041a88000000000000000000041a08000000000000000000041887000000000000000000041287000000000000000000026a0800000000000000000002614800000000000000000002588800000000000000000002528800000000000000000002494800000000000000000002468800000000000000000002194800000000000000000002164800000000000000000002124800000000000000000001a44800000000000000000001a148000000000000000000019508000000000000000000019288000000000000000000018948000000000000000000018688000000000000000000012988000000000000000000012688000000000000000000012188000000000000000000009a88000000000000000000009648000000000000000000008588000000000000000000008548000000000000000000006988000000000000000000006548000000000000000000004a88000000000000000000004a4800000000000000000002a98600000000000000000002a907
      else
        if p < 3 then
          0x1a90880000000000000000000a49470000000000000000001a15880000000000000000001a15080000000000000000001a14480000000000000000001a1008000000000000000000196048000000000000000000196008000000000000000000192448000000000000000000011546000000000000000000191488000000000000000000190988000000000000000000190688000000000000000000089547000000000000000000089507000000000000000000189448000000000000000000089207000000000000000000089087000000000000000000089047000000000000000000186448000000000000000000184a09000000000000000000182509000000000000000000182108000000000000000000182048000000000000000000164589000000000000000000162408000000000000000000160988000000000000000000160909000000000000000000158208000000000000000000152888000000000000000000152008000000000000000000151a88000000000000000000151a0800000000000000000004a98700000000000000000004a90700000000000000000014a40800000000000000000014a10800000000000000000014928800000000000000000014868800000000000000000014860900000000000000000014804800000000000000000014658900000000000000000014648800000000000000000004640700000000000000000014628800000000000000000004610700000000000000000004608700000000000000000004604700000000000000000012a24800000000000000000012a149000000000000000000128a48000000000000000000128988000000000000000000126288000000000000000000126149000000000000000000124989000000000000000000121088000000000000000000120488000000000000000000120248000000000000000000109648000000000000000000109588000000000000000000109508000000000000000000108488000000000000000000108248000000000000000000106989000000000000000000102148000000000000000000101a0800000000000000000009840900000000000000000009588900000000000000000009240900000000000000000009188900000000000000000008640900000000000000000006a4490000000000000000000648090000000000000000000624490000000000000000000618090000000000000000000498090000000000000000000aa1470000000000000000000aa1070000000000000000000a98470000000000000000000a98080000000000000000000a90880000000000000000000a90070000000000000000000a89070000000000000000000a85880000000000000000000a85470000000000000000000a69080000000000000000000a68470000000000000000000a62480000000000000000000a46470000000000000000000a45870000000000000000000a45480000000000000000000a45070000000000000000000a41080000000000000000000a40880000000000000000000a40480000000000000000000a40070000000000000000000a29070000000000000000000a18070000000000000000000a15470000000000000000000a12070000000000000000000a10870000000000000000000a104700000000000000000009a90800000000000000000009a84700000000000000000009a248000000000000000000098a48000000000000000000098647000000000000000000098587000000000000000000098507000000000000000000098108000000000000000000098047000000000000000000098007000000000000000000096508000000000000000000096448000000000000000000096407000000000000000000096107000000000000000000095908000000000000000000094a47000000000000000000094987000000000000000000094907000000000000000000092507000000000000000000092108000000000000000000092047000000000000000000092007000000000000000000091948000000000000000000091907000000000000000000090908000000000000000000090847
        else
          0x49048a00000000000000000048658a00000000000000000048648a00000000000000000048644a00000000000000000048218a00000000000000000042584900000000000000000042108900000000000000000041a48a00000000000000000041924900000000000000000041908a00000000000000000041848a00000000000000000041248a00000000000000000041208900000000000000000041068a00000000000000000041040a00000000000000000040648a00000000000000000026128a00000000000000000026084a00000000000000000026024a00000000000000000025964a00000000000000000025928a00000000000000000024984a00000000000000000024928a00000000000000000024924a00000000000000000024918a00000000000000000024864a00000000000000000024858a00000000000000000024824a00000000000000000024618a00000000000000000024528a00000000000000000021924a00000000000000000021824a00000000000000000020984a00000000000000000020924a00000000000000000020864a00000000000000000020820a0000000000000000001a698a0000000000000000001a614a00000000000000000019214a00000000000000000019048a00000000000000000019018a00000000000000000018a14a00000000000000000018924a00000000000000000018648a00000000000000000018624a00000000000000000018618a00000000000000000018614a000000000000000000184a4a00000000000000000018498a00000000000000000018418a00000000000000000012618a00000000000000000012418a00000000000000000010648a00000000000000000010618a00000000000000000010498a00000000000000000010410a00000000000000000009824a00000000000000000009618a00000000000000000008524a00000000000000000008518a00000000000000000006924a00000000000000000006418a00000000000000000004a24a00000000000000000004a18a0000000000000000002a41080000000000000000002a25480000000000000000002a25080000000000000000002a14480000000000000000002a1008000000000000000000298a49000000000000000000291808000000000000000000290648000000000000000000290609000000000000000000289a49000000000000000000289848000000000000000000089807000000000000000000289148000000000000000000286148000000000000000000285808000000000000000000085647000000000000000000085607000000000000000000285208000000000000000000284948000000000000000000284909000000000000000000284088000000000000000000269088000000000000000000269008000000000000000000022a86000000000000000000262848000000000000000000261888000000000000000000260948000000000000000000260648000000000000000000058687000000000000000000256048000000000000000000055887000000000000000000055807000000000000000000252a48000000000000000000252a08000000000000000000252888000000000000000000252008000000000000000000249888000000000000000000248509000000000000000000046a87000000000000000000046a07000000000000000000246888000000000000000000241a09000000000000000000241208000000000000000000241088000000000000000000219289000000000000000000219148000000000000000000218649000000000000000000215289000000000000000000215188000000000000000000214648000000000000000000214588000000000000000000212048000000000000000000210848000000000000000000210188000000000000000000209649000000000000000000206a48000000000000000000206a080000000000000000002069880000000000000000002048480000000000000000002041880000000000000000002025080000000000000000002012880000000000000000000aa4470000000000000000000aa407
    else
      if p < 6 then
        if p < 5 then
          0x82618900000000000000000082604a00000000000000000082584a00000000000000000082484a00000000000000000082184a00000000000000000082104900000000000000000082094a00000000000000000082080a00000000000000000081a48900000000000000000081204900000000000000000080984a0000000000000000006a468a0000000000000000006a460a0000000000000000002a45480000000000000000006a418a00000000000000000069a48a00000000000000000069868a00000000000000000069848a00000000000000000029840800000000000000000069268a00000000000000000069248a000000000000000000292408000000000000000000691a8a00000000000000000069184900000000000000000029158800000000000000000029094800000000000000000069090a00000000000000000069060a00000000000000000069048a00000000000000000009024700000000000000000009020700000000000000000069018a00000000000000000068524900000000000000000065924a00000000000000000065920a000000000000000000658a8a00000000000000000065894a00000000000000000065890a00000000000000000065864a00000000000000000065860a00000000000000000065824a00000000000000000065820900000000000000000025468800000000000000000025148800000000000000000064964a00000000000000000064928a00000000000000000064920900000000000000000064868900000000000000000024840800000000000000000064824a000000000000000000045607000000000000000000245488000000000000000000640689000000000000000000240488000000000000000000628a4a00000000000000000062898a00000000000000000022858800000000000000000022854800000000000000000062594a00000000000000000062590a00000000000000000062584a00000000000000000022580800000000000000000062564a00000000000000000062560a00000000000000000062524a00000000000000000022520800000000000000000022498800000000000000000062494a00000000000000000062464a00000000000000000061a68a00000000000000000061a60a00000000000000000061a48a00000000000000000061964a00000000000000000061928a00000000000000000061904900000000000000000021898800000000000000000061868a00000000000000000061824a000000000000000000614a8a000000000000000000614a4900000000000000000021298800000000000000000061268a00000000000000000061048a000000000000000000609a8a00000000000000000060984a00000000000000000060964a00000000000000000060960a00000000000000000060958a00000000000000000060924a00000000000000000060864a00000000000000000060824a00000000000000000060690a00000000000000000020654800000000000000000060648a00000000000000000059648a00000000000000000009468700000000000000000009460700000000000000000059458a00000000000000000059158a00000000000000000058964a00000000000000000058928a00000000000000000058914900000000000000000006468700000000000000000016460800000000000000000056458a00000000000000000054a18a00000000000000000054658a00000000000000000052a10900000000000000000052498a00000000000000000052494900000000000000000012464800000000000000000052194900000000000000000012164800000000000000000051958a00000000000000000051898a00000000000000000051894900000000000000000011864800000000000000000051658a000000000000000000114a88000000000000000000114a480000000000000000004a244a00000000000000000049a68a00000000000000000049a60a00000000000000000049a48a00000000000000000049a44a00000000000000000049868a00000000000000000049258a00000000000000000049244a
        else
          0x61908b00000000000000000061848b0000000000000000004a418b00000000000000000049848b00000000000000000049248b00000000000000000041958b00000000000000000026184b00000000000000000026124b00000000000000000025824b00000000000000000025818b00000000000000000025218b0000000000000000001a424b0000000000000000001a418b0000000000000000001a124b00000000000000000019248b00000000000000000019218b000000000000000000a98a4a000000000000000000098947000000000000000000298908000000000000000000a89a4a000000000000000000a8524a000000000000000000a6984a000000000000000000a68a4a000000000000000000068947000000000000000000068907000000000000000000a62a4a000000000000000000a4698a000000000000000000a46289000000000000000000a4614a000000000000000000a29a4a000000000000000000a26a4a000000000000000000a24689000000000000000000a2464a000000000000000000a18689000000000000000000a1864a000000000000000000a15209000000000000000000a126890000000000000000001a89480000000000000000009a618a0000000000000000009a610a0000000000000000009a498a0000000000000000009a490a0000000000000000009a468a0000000000000000009a460a0000000000000000009a454a0000000000000000009a418a0000000000000000009a41090000000000000000001a284800000000000000000008a90700000000000000000018a84800000000000000000098698a00000000000000000098614a00000000000000000098610900000000000000000098494900000000000000000018480800000000000000000098418a00000000000000000098094900000000000000000018084800000000000000000096584a00000000000000000096494a00000000000000000096484a000000000000000000164808000000000000000000162a4800000000000000000096254a00000000000000000096248900000000000000000096194a00000000000000000096184a00000000000000000016180800000000000000000096090a00000000000000000096084a00000000000000000016068800000000000000000096060a00000000000000000096024a000000000000000000060187000000000000000000060107000000000000000000158a8800000000000000000095894a00000000000000000095890a00000000000000000095824a00000000000000000094a18900000000000000000092858900000000000000000092854a00000000000000000092698a00000000000000000092614a00000000000000000092608900000000000000000092594a00000000000000000092590a00000000000000000092584a00000000000000000092494a00000000000000000092418a00000000000000000092194a00000000000000000092084a00000000000000000091a98a00000000000000000091a90a00000000000000000091a68a00000000000000000091a60a00000000000000000091a48a00000000000000000011a40800000000000000000091a18a00000000000000000011a10800000000000000000091898a00000000000000000091868a00000000000000000091464a00000000000000000091458a000000000000000000109a8800000000000000000090984a00000000000000000090960a000000000000000000906a4a00000000000000000090698a00000000000000000090690a00000000000000000090654a00000000000000000090648a00000000000000000090618a00000000000000000090498a00000000000000000090418a00000000000000000086594a00000000000000000086590a00000000000000000086588a00000000000000000086584a00000000000000000086494a000000000000000000861a4a00000000000000000086188a00000000000000000086084a00000000000000000085188a000000000000000000849a4a00000000000000000084988a00000000000000000084984a00000000000000000084124a
      else
        if p < 7 then
          0x186180a00000000000000000186148a00000000000000000186084a00000000000000000186080a00000000000000000185288a00000000000000000185284a00000000000000000185248a00000000000000000185218a00000000000000000185200a00000000000000000185188a00000000000000000185148a00000000000000000184a88a00000000000000000184a84a00000000000000000184a48a00000000000000000184a40b00000000000000000184988a00000000000000000184980b00000000000000000184928a000000000000000001841a4b00000000000000000184108a00000000000000000182600a00000000000000000182480a00000000000000000182180a00000000000000000165964a00000000000000000165960b00000000000000000025190800000000000000000162560a00000000000000000162494b00000000000000000162468a00000000000000000162464b00000000000000000160958b00000000000000000159158b00000000000000000158248a00000000000000000152858b00000000000000000152160b00000000000000000152148a00000000000000000151a68b00000000000000000151a60a00000000000000000151a48a00000000000000000151958b0000000000000000014a288a0000000000000000014a248b0000000000000000014a240a0000000000000000014a188b0000000000000000014a164b00000000000000000149248a00000000000000000149240a00000000000000000149218a000000000000000000491a49000000000000000001491a0a00000000000000000149188a00000000000000000149148a00000000000000000148640a00000000000000000148548a00000000000000000148518a00000000000000000146248a00000000000000000046240900000000000000000046188900000000000000000146148a00000000000000000045288900000000000000000145248a00000000000000000145218a00000000000000000145188a00000000000000000145144a0000000000000000012a128a0000000000000000012a124a00000000000000000128a18a00000000000000000128a14b00000000000000000128928a00000000000000000128628a00000000000000000128618a00000000000000000128610b000000000000000001284a8a00000000000000000126180a00000000000000000126120a00000000000000000126090a00000000000000000126084a00000000000000000126080a00000000000000000126060a00000000000000000126024a00000000000000000126020a00000000000000000124a28a00000000000000000124a24a00000000000000000124a18a00000000000000000124a14b00000000000000000124a10b00000000000000000124928a00000000000000000124920b000000000000000001241a8a000000000000000001241a4b00000000000000000121908b00000000000000000121020b00000000000000000120824b00000000000000000120420b00000000000000000120214b00000000000000000120120b00000000000000000109608b00000000000000000108408a00000000000000000108218a00000000000000000108120b00000000000000000108108a00000000000000000106418b00000000000000000106188a00000000000000000104988a00000000000000000104808a00000000000000000104208a00000000000000000102120b00000000000000000102108a00000000000000000101a48a00000000000000000101208a0000000000000000009a988b00000000000000000098490b00000000000000000096588b00000000000000000096188b00000000000000000096094b00000000000000000094860b00000000000000000092604b00000000000000000092484b00000000000000000086484b00000000000000000086184b00000000000000000085824b000000000000000000826a4b00000000000000000069a44b00000000000000000069244b00000000000000000069068b00000000000000000068490b00000000000000000065644b00000000000000000064860b
        else
          if p < 8 then
            0x249240a000000000000000002491a8b00000000000000000249180a00000000000000000249148b00000000000000000249144a00000000000000000249048a00000000000000000249040a00000000000000000248644a00000000000000000248640b00000000000000000248614a00000000000000000248584a00000000000000000248580b00000000000000000248548a00000000000000000248544a00000000000000000248258b00000000000000000248204a00000000000000000246854b00000000000000000246284a00000000000000000246254b00000000000000000246180a00000000000000000246144a00000000000000000245284a00000000000000000245248a00000000000000000245244a00000000000000000245218a00000000000000000245214a00000000000000000245200a00000000000000000245188a00000000000000000245184a00000000000000000241900a00000000000000000241840a00000000000000000241240a00000000000000000219240a00000000000000000219210a00000000000000000219090a00000000000000000219060a00000000000000000219048a00000000000000000219040a00000000000000000219018a00000000000000000219010a00000000000000000218614a00000000000000000218610b00000000000000000218528b00000000000000000218524a00000000000000000218520b00000000000000000218518a00000000000000000218514a00000000000000000218258b00000000000000000218254a00000000000000000215218a00000000000000000215214a00000000000000000214924a00000000000000000214920b00000000000000000214914a00000000000000000214854a00000000000000000214614a00000000000000000214528b00000000000000000214524a00000000000000000212604b00000000000000000212010b00000000000000000210810b00000000000000000210418b00000000000000000210210b00000000000000000210128b00000000000000000209824b00000000000000000209244a00000000000000000208644a00000000000000000208404a00000000000000000208104a00000000000000000206904b00000000000000000204804a00000000000000000204210b00000000000000000204204a00000000000000000204124a00000000000000000202584a00000000000000000202104a00000000000000000201210b00000000000000000201204a000000000000000001a69a0b000000000000000001a6988b000000000000000001a6918b000000000000000001a6184b000000000000000001a4698b000000000000000001a4268b000000000000000001a41a8b000000000000000001a14a8b000000000000000001a12a0b000000000000000001a1288a000000000000000001a1240a00000000000000000196594a00000000000000000196580a00000000000000000096450900000000000000000015908800000000000000000015900800000000000000000192498a00000000000000000192494b00000000000000000192194b00000000000000000192180a00000000000000000192084a00000000000000000192080a00000000000000000191460a00000000000000000190498a00000000000000000190418b0000000000000000018a248a0000000000000000018a244a0000000000000000018a188a0000000000000000018a184a0000000000000000018a148a0000000000000000008a14490000000000000000018a128a0000000000000000018a124a0000000000000000018a100a000000000000000001894a8b00000000000000000189288a00000000000000000089244900000000000000000189240a000000000000000001891a8b00000000000000000089180900000000000000000189148a00000000000000000086908900000000000000000186900a00000000000000000186480a00000000000000000186288a00000000000000000186284b00000000000000000086258900000000000000000186254b00000000000000000186240a00000000000000000186194b
          else
            0x4a2898b000000000000000004a2848b000000000000000004a2494c000000000000000004a2490b000000000000000004a1894c000000000000000004a1288b000000000000000004984a8b000000000000000004984a4c00000000000000000498498c00000000000000000498268c000000000000000004981a8b000000000000000004981a4c00000000000000000492498c00000000000000000486418c00000000000000000425818c00000000000000000425808b00000000000000000420824b0000000000000000041a420b0000000000000000041a408c00000000000000000410654c00000000000000000410494c00000000000000000408408b00000000000000000406908b00000000000000000406424b00000000000000000404a28b00000000000000000404808b00000000000000000261a44c00000000000000000249a44c00000000000000000248618c00000000000000000245144c00000000000000000214864c00000000000000000214850c00000000000000000214514c00000000000000000208268c00000000000000000192588c0000000000000000018a288c00000000000000000186588c00000000000000000184924c00000000000000000128a28c000000000000000001284a0c00000000000000000128498c00000000000000000104194c000000000000000000981a8c00000000000000000094854c00000000000000000085218c00000000000000000085144c00000000000000000084084c00000000000000000084048c000000000000000000684a8c00000000000000000064254c0000000000000000004a288c0000000000000000004a124c00000000000000000048084c00000000000000000048048c000000000000000002a62a4b000000000000000002a4184a000000000000000002a26a4b000000000000000002a2594b000000000000000002a2590a000000000000000002a2584a000000000000000002a14a4b000000000000000002a1290b000000000000000002a1284a0000000000000000029a698a0000000000000000029a690b0000000000000000001a260800000000000000000291a90a00000000000000000291898b00000000000000000291894a00000000000000000291868b000000000000000002906a4b0000000000000000028a288a0000000000000000028a244a0000000000000000028a184a0000000000000000028a124a00000000000000000289284a00000000000000000289184a00000000000000000286284a00000000000000000286250a00000000000000000286244a00000000000000000286184a00000000000000000286180a00000000000000000286124a00000000000000000285298b00000000000000000285244b00000000000000000285184b00000000000000000285180a00000000000000000285144a00000000000000000284a84a00000000000000000284a24a00000000000000000284980a0000000000000000002a60480000000000000000002a600800000000000000000269a68a00000000000000000269a40a000000000000000000698a0900000000000000000262890a00000000000000000261868b00000000000000000261864a00000000000000000261268b00000000000000000261240a00000000000000000261048a00000000000000000261040a00000000000000000260864a00000000000000000260824b00000000000000000259650b00000000000000000259644b00000000000000000259624b00000000000000000259248b00000000000000000258964b00000000000000000258254b00000000000000000258194b00000000000000000252854b00000000000000000252180a00000000000000000252150b00000000000000000252144a0000000000000000024a284a0000000000000000024a244a0000000000000000024a184a0000000000000000024a148a0000000000000000024a144a0000000000000000024a124a0000000000000000024a100a00000000000000000249840a00000000000000000049604900000000000000000249600a00000000000000000249284a00000000000000000249268b
  else
    if p < 14 then
      if p < 11 then
        if p < 10 then
          0x290410a00000000000000000685298c00000000000000000684988b00000000000000000684928b00000000000000000259450a00000000000000000009160700000000000000000259150a00000000000000000656454c00000000000000000256450a00000000000000000654654c00000000000000000254650a00000000000000000654644b00000000000000000251650a00000000000000000651644b00000000000000000251460a00000000000000000651450c00000000000000000649608b00000000000000000649244b00000000000000000649068b00000000000000000649064b00000000000000000249060a00000000000000000248524a00000000000000000248518a00000000000000000248514a00000000000000000645644b00000000000000000645468b00000000000000000645148b00000000000000000641864b00000000000000000241860a00000000000000000240648a00000000000000000240640a00000000000000000228a28a00000000000000000228a14a000000000000000006258a8c00000000000000000624928b00000000000000000224920a00000000000000000624628b00000000000000000224614a00000000000000000224518a00000000000000000224514a0000000000000000021a460a0000000000000000021a454a0000000000000000021a418a0000000000000000021a410a00000000000000000619608b00000000000000000619214b00000000000000000619094b00000000000000000618928c00000000000000000218914a00000000000000000618628b000000000000000006184a8b00000000000000000218494a00000000000000000618418b00000000000000000218410a00000000000000000612618c00000000000000000212494a00000000000000000212410a00000000000000000210654a00000000000000000210648a00000000000000000210640a00000000000000000210618a00000000000000000210610a00000000000000000609820b00000000000000000608618b00000000000000000608210b00000000000000000608204b00000000000000000206410a00000000000000000606404b00000000000000000094650900000000000000000591450c000000000000000005894a0c00000000000000000589188c00000000000000000589184b00000000000000000182590a00000000000000000182584a00000000000000000582580b00000000000000000182524a00000000000000000024650800000000000000000560964c00000000000000000560960b00000000000000000560958c00000000000000000560948b0000000000000000054a158c0000000000000000054a148b00000000000000000548648b00000000000000000548618b0000000000000000012a148a000000000000000005291a0c00000000000000000529188c00000000000000000529184b00000000000000000528a10b00000000000000000128918a00000000000000000528610b00000000000000000528588c00000000000000000128584a00000000000000000128548a00000000000000000528528b00000000000000000128524a00000000000000000128518a00000000000000000524918b00000000000000000524858b00000000000000000124820a00000000000000000124518a00000000000000000521924b00000000000000000521480c00000000000000000521450c00000000000000000520210b00000000000000000519450c00000000000000000518918b00000000000000000518618b00000000000000000118610a00000000000000000118608a00000000000000000118518a00000000000000000516450c00000000000000000114a18a00000000000000000114918a00000000000000000114858a00000000000000000514850c00000000000000000514808b00000000000000000514650c00000000000000000114618a00000000000000000514590c00000000000000000114528a00000000000000000514520c000000000000000004a41a8b000000000000000004a41a4c000000000000000004a28a4b000000000000000004a28a0c
        else
          0xa24624b00000000000000000218a24a00000000000000000a18624b00000000000000000a184a4b00000000000000000a16250c00000000000000000a16248b00000000000000000a16244c00000000000000000215284a00000000000000000214a84a00000000000000000214a48a00000000000000000a14a44c00000000000000000214a24a00000000000000000214a18a00000000000000000a14a14b00000000000000000a14920b00000000000000000214624a00000000000000000a14520b00000000000000000a128a0c00000000000000000a12840c00000000000000000a12618b00000000000000000a10120b000000000000000009a98a8c000000000000000001a98a0a000000000000000009a89a8c000000000000000001a89a0a000000000000000009a8988b000000000000000001a68a0a000000000000000001a62a0a000000000000000000062907000000000000000001a29a0a000000000000000009a2988b000000000000000009a28a0c000000000000000001a2890a0000000000000000098a988b0000000000000000098a894b0000000000000000098a284b00000000000000000986904b00000000000000000986188b00000000000000000986098b00000000000000000986094b00000000000000000186090a00000000000000000184a28a00000000000000000184a24a00000000000000000184a18a00000000000000000982498b00000000000000000182490a00000000000000000180984a00000000000000000180980a00000000000000000165920a00000000000000000962464c00000000000000000161920a00000000000000000161908a00000000000000000161890a00000000000000000960944b00000000000000000160820a0000000000000000094a164c00000000000000000948644b00000000000000000948614b00000000000000000926904b00000000000000000926128b00000000000000000926068b000000000000000001258a8a00000000000000000125890a00000000000000000125824a00000000000000000125820a00000000000000000924914b00000000000000000124868a00000000000000000924854b00000000000000000924824b00000000000000000124628a00000000000000000924614c00000000000000000921924c00000000000000000121868a00000000000000000121820a000000000000000001209a8a00000000000000000120984a00000000000000000120980a00000000000000000120924a00000000000000000120920a0000000000000000091a454c00000000000000000118a28a00000000000000000118a24a00000000000000000118928a00000000000000000918914b00000000000000000918614b00000000000000000114514a00000000000000000109820a00000000000000000909808b00000000000000000906410b00000000000000000904924b00000000000000000904120b00000000000000000904108b00000000000000000864864c00000000000000000864858c00000000000000000864854b00000000000000000864258c00000000000000000864254b00000000000000000864194c00000000000000000861864c00000000000000000858258c00000000000000000858254b00000000000000000852468c00000000000000000852144b00000000000000000851868c00000000000000000851860b00000000000000000851484b00000000000000000851464b00000000000000000851458b00000000000000000851450c00000000000000000849824c00000000000000000825810b00000000000000000825804c000000000000000008209a8c00000000000000000820868c0000000000000000081a424c0000000000000000081a404b00000000000000000810418b00000000000000000809818b00000000000000000809604b00000000000000000808514b00000000000000000808404b00000000000000000804804b0000000000000000029a610a00000000000000000292610a00000000000000000292604a00000000000000000292460a00000000000000000691898c00000000000000000690688b
      else
        if p < 12 then
          0x849840b00000000000000000849240b00000000000000001849064d00000000000000001826098d00000000000000001826068d00000000000000001824868d00000000000000001824854d00000000000000001819094d00000000000000001819064d00000000000000001659464d00000000000000001659194d00000000000000001659164d00000000000000001651964d00000000000000000251950a000000000000000016258a8d00000000000000001625860d00000000000000001609484d00000000000000000609480b00000000000000001591964d00000000000000000011960800000000000000001591518c00000000000000001521824d0000000000000000151a460c00000000000000001519518c000000000000000004a46a4b00000000000000001492098c00000000000000001492094d00000000000000001491860c00000000000000001486484d00000000000000000486480b00000000000000001485824d00000000000000001485248d00000000000000001485218d00000000000000000465464b00000000000000000465164b00000000000000000464564b00000000000000000461a44b00000000000000000461a40b00000000000000000459464b00000000000000001290688c00000000000000001286248d00000000000000001284a48d00000000000000001284a18d00000000000000001284988c00000000000000001261288d00000000000000001249244d00000000000000001208218d00000000000000001204108d00000000000000001204104c00000000000000001202100c00000000000000001084108d00000000000000001084104c00000000000000001084048d00000000000000001081048d00000000000000001069098c00000000000000001064864d00000000000000001064104c00000000000000001048408d00000000000000001048108d00000000000000001048104c00000000000000001048048d00000000000000001042104c00000000000000001042048d00000000000000001041904c00000000000000001041204c00000000000000001021048d0000000000000000101a408c00000000000000001012848d00000000000000000964904d00000000000000000961928d00000000000000000948584d00000000000000000948524d00000000000000000918528d00000000000000000918524d00000000000000000848204d00000000000000000848084d00000000000000000842084d00000000000000000841048d00000000000000000812084d00000000000000000698608d00000000000000000692614d00000000000000000684a48d00000000000000000684a18d00000000000000000624a18d00000000000000000624a14d00000000000000000484108d00000000000000000484048d00000000000000000482084d00000000000000000481048d00000000000000000421048d00000000000000000261a48d00000000000000000214858d00000000000000000212084d00000000000000000192584d000000000000000001284a4d00000000000000000121048d000000000000000000189a0800000000000000000a906a4c00000000000000000a90698c00000000000000000a90690b00000000000000000a90684b00000000000000000a852a4c00000000000000000a85284b00000000000000000a84984b00000000000000000a84924b000000000000000000689a0900000000000000000a628a0c00000000000000000a46850c00000000000000000a46248b00000000000000000a46244c00000000000000000241a60a00000000000000000241a48a00000000000000000a41a40b00000000000000000241a18a00000000000000000a298a0c00000000000000000a28a60c00000000000000000a28a10c00000000000000000a289a0c00000000000000000228924a00000000000000000228624a00000000000000000228524a000000000000000002284a4a00000000000000000a284a0c00000000000000000a28404b00000000000000000a268a0c00000000000000000224a24a00000000000000000a24924b00000000000000000224904a
        else
          if p < 13 then
            0x582098b00000000000000000182090a00000000000000000581924b00000000000000002581920c00000000000000002581908c00000000000000002581904d00000000000000002521920c00000000000000002521608c00000000000000002521484d00000000000000002498490c00000000000000002496258d00000000000000002496250d00000000000000000492600b00000000000000000492480b00000000000000002492180c00000000000000000491a14b00000000000000000491894b00000000000000000486180b00000000000000002486098d000000000000000024691a4d00000000000000000461864b000000000000000004614a0b00000000000000002461484d00000000000000002451464d00000000000000002426098d00000000000000002426068d00000000000000002419094d00000000000000002419064d000000000000000024184a8d00000000000000002418494d00000000000000002192144d00000000000000002186188d00000000000000002160944c00000000000000002149184d00000000000000002148644c00000000000000002148584d00000000000000002148524d00000000000000002108208c00000000000000002108204d00000000000000002104124d00000000000000002101200c00000000000000002098498d00000000000000002098208c00000000000000002096064c00000000000000002084804d00000000000000002084208c00000000000000002084204d00000000000000002084084d00000000000000002082608c00000000000000002082108c00000000000000002081208c00000000000000002081084d00000000000000002048208c00000000000000002048204d00000000000000002048084d00000000000000002042084d00000000000000002025804c00000000000000002021484d00000000000000002012084d00000000000000001a69a44c00000000000000000269860a00000000000000000a69150b00000000000000000269060a00000000000000001a49808d00000000000000000a491a0b00000000000000001a46914c00000000000000000a45464b00000000000000000a42618b00000000000000001a42610c00000000000000001a42608d00000000000000001a42604c00000000000000001a41a10c00000000000000000a41064b00000000000000000241060a00000000000000001a12904c00000000000000001a12848d00000000000000001a12610c00000000000000001965928c00000000000000001965914d000000000000000019658a8c00000000000000000165890a00000000000000000165860a00000000000000001965194d00000000000000001965164d00000000000000001964654d00000000000000001964594d00000000000000000024590800000000000000001964564d00000000000000001959194d00000000000000001959164d00000000000000000159060a00000000000000000159048a00000000000000000959040b00000000000000001951964d00000000000000001945964d00000000000000000125860a00000000000000001924920c00000000000000001921920c00000000000000001921908c00000000000000001921904d00000000000000000921900b00000000000000001921608c00000000000000000921600b00000000000000001921484d00000000000000001921480c00000000000000001909608c00000000000000001909604d00000000000000000909600b00000000000000001906564d00000000000000001906484d00000000000000001906424d00000000000000001906128c00000000000000001906124d00000000000000001904928c00000000000000001904104c000000000000000018a2898d00000000000000001896258d00000000000000000892850b00000000000000001892848d00000000000000000892498b000000000000000018691a4d000000000000000018691a0d00000000000000001864860c00000000000000000862528b00000000000000000862468b00000000000000000861900b00000000000000000861840b00000000000000001861240c
          else
            0x2252850c00000000000000002249244c00000000000000006246918d00000000000000002246914c00000000000000002246850c00000000000000006246258d00000000000000002246250c00000000000000002246244c00000000000000006192588d00000000000000002189184c00000000000000002186494c000000000000000061491a8d00000000000000006149180d00000000000000006148580d00000000000000006148520d00000000000000006104120d00000000000000002082098c00000000000000000945148b00000000000000000646544b00000000000000000485148b000000000000000014691a4c000000000000000054691a0d00000000000000005464518d00000000000000005291a48d00000000000000005191518d00000000000000005191458d0000000000000000114a158c00000000000000004a28928e00000000000000004982608d00000000000000004924920e00000000000000004821200d00000000000000004821080d00000000000000004821020d00000000000000004820840d00000000000000004820480d00000000000000004820420d00000000000000004808480d00000000000000004808420d00000000000000004208480d00000000000000004208420d00000000000000004208120d00000000000000004186580d00000000000000002608218e00000000000000002581900e00000000000000002482098e00000000000000001a42600e00000000000000001904124e00000000000000001841064e00000000000000000981a40e00000000000000000960824e00000000000000000690418e00000000000000000642580e00000000000000002a62a24c00000000000000002a62698d00000000000000002a26a24c00000000000000002a25890c00000000000000002a12418d000000000000000029a6898d000000000000000029a6298d000000000000000029a6268d000000000000000001a26a0a000000000000000029a2698d0000000000000000291a490d0000000000000000291a454d00000000000000002906848d00000000000000000906840b000000000000000008a6898b0000000000000000089a898b0000000000000000089a298b00000000000000000898a98b00000000000000000892588b00000000000000000892580b00000000000000002862490c00000000000000002861068d00000000000000002861064c00000000000000000858958b0000000000000000284a418d0000000000000000284a184d0000000000000000284a124d00000000000000002849848d000000000000000026a6298d000000000000000026a6268d000000000000000002a6090a000000000000000002a6084a000000000000000006a6080b000000000000000026a2698d0000000000000000002269080000000000000000269a628d0000000000000000269a614c0000000000000000029a490a0000000000000000029a460a0000000000000000269a454c0000000000000000269a298d0000000000000000269a268d00000000000000002698a98d00000000000000002698a68d00000000000000000018a608000000000000000026989a8d0000000000000000268a698d0000000000000000021a490a00000000000000002618610c00000000000000002612904c00000000000000000612900b00000000000000002612848d00000000000000002612840c00000000000000002612610c00000000000000002612608d00000000000000002612604c00000000000000000612600b00000000000000002609a98d00000000000000002609848d00000000000000002609818d00000000000000002609218d00000000000000002609214c00000000000000002608614c00000000000000002608208c00000000000000002606908d00000000000000002606904c00000000000000000606900b00000000000000002596588c00000000000000000196490a000000000000000005962a0b00000000000000000196090a0000000000000000058a898b00000000000000002589628c00000000000000002586404d00000000000000000586250b00000000000000002582520c
    else
      if p < 16 then
        if p < 15 then
          0x5919590d00000000000000015914644f00000000000000015914590f00000000000000005914518d00000000000000015285148e00000000000000005194518d00000000000000004a46918d00000000000000014a46914f00000000000000004918520d00000000000000014914520e00000000000000004852460d00000000000000004852160d00000000000000014645194f00000000000000004594518d00000000000000004591518d00000000000000004519518d00000000000000004519158d00000000000000004516518d00000000000000012492498f00000000000000012410494f00000000000000012104804f00000000000000012104204f00000000000000012101204f00000000000000010619618f00000000000000009145244f00000000000000008521608f00000000000000008482084f00000000000000008412104f00000000000000008212084f0000000000000000628a188f00000000000000004a12904f00000000000000004841048f00000000000000004821208f00000000000000004121048f00000000000000000989a88b0000000000000000a898a24d00000000000000002896258c0000000000000000a896250d0000000000000000084a284b0000000000000000068a284b000000000000000022852a4c0000000000000000a262a24d0000000000000000a2628a4d0000000000000000a162584d00000000000000009a98260d00000000000000000269260a00000000000000001a691a4c000000000000000002691a0a000000000000000018a89a8c000000000000000098a2890d00000000000000009861864d00000000000000009826090d00000000000000009658254e00000000000000009625890d00000000000000009625860d00000000000000009625284d00000000000000009624624d00000000000000001619248c00000000000000009618a14d00000000000000001618a10c000000000000000004a1628b000000000000000094a1624d00000000000000009485248d00000000000000009485200d00000000000000009286254d00000000000000009286240d00000000000000009284a40d00000000000000009284a10d00000000000000009261a44d00000000000000001249868c00000000000000001246248c00000000000000009208210d000000000000000091a4684d000000000000000091a4624d000000000000000091a14a4d000000000000000011a14a0c00000000000000001189628c00000000000000009189624d000000000000000011894a0c000000000000000091891a4d000000000000000011891a0c00000000000000001189188c00000000000000001186188c00000000000000009145214e00000000000000001145200c00000000000000001145180c00000000000000001041064c00000000000000008641904d00000000000000008618610e00000000000000008514614e00000000000000008412100d00000000000000008412040d00000000000000008412010d00000000000000008410840d00000000000000008410810d00000000000000008410480d00000000000000008404840d00000000000000008404810d00000000000000008249a40d00000000000000008104840d00000000000000008104810d00000000000000008104210d000000000000000069a41a8e00000000000000002926184c00000000000000006924528d00000000000000002924520c0000000000000000691a490d0000000000000000691a460d0000000000000000691a148d00000000000000006918918d00000000000000006852918d00000000000000000852914b0000000000000000684a184d0000000000000000684a100d00000000000000002596258c00000000000000000196250a00000000000000000196190a00000000000000006564190d00000000000000006492498d00000000000000002454654c00000000000000006451460d00000000000000006419060d0000000000000000228a240c0000000000000000628a128e0000000000000000228a100c00000000000000006258948d00000000000000006258918d00000000000000006252858d
        else
          0x161960a00000000000000000119648a00000000000000004962588d00000000000000004962528d00000000000000004961928d00000000000000004961900d00000000000000064924920f00000000000000004190648d000000000000000624a1895000000000000000022492498e00000000000000059451951000000000000000059146450f00000000000000058259609000000000000000056451651000000000000000014851460e00000000000000004651458d000000000000000128a14a8e000000000000000528a14a5000000000000000051914518f00000000000000051464518f0000000000000004a1284a4f0000000000000004a101289000000000000000049249245000000000000000048212080f00000000000000048208480f00000000000000048104804f00000000000000042041084f00000000000000041959065000000000000000041210480f00000000000000040841084f000000000000000261a498500000000000000002596094900000000000000001a69068500000000000000001925864900000000000000002a628a60f0000000000000000a628a24d0000000000000002a628988f0000000000000000a626a60d0000000000000000a268a24d0000000000000002a14a284e00000000000000009a68a60d00000000000000009a62a60d00000000000000029a28a60f00000000000000029a28988f00000000000000009a26a60d000000000000000298a8988f000000000000000091a4984d000000000000000011a4980c000000000000000291a4690f00000000000000008a68a24d00000000000000008a62a24d00000000000000008a29a24d00000000000000008a26a24d00000000000000008a262a4d0000000000000002898a268f00000000000000028628a10e00000000000000008624a10d00000000000000028589628f00000000000000008589624d000000000000000084a1890d000000000000000084a1290d000000000000000269a6268f00000000000000026989a68f000000000000000268a29a0f000000000000000068a2988d000000000000000268a26a0f000000000000000068a2688d000000000000000068a2628d000000000000000062a2688d000000000000000062a2628d0000000000000000628a688d0000000000000000628a628d0000000000000000628a268d00000000000000006289a88d00000000000000006289a28d000000000000000062898a8d00000000000000026186188e00000000000000002098268c00000000000000026082180e00000000000000000164960a00000000000000025896250f00000000000000024a24964f00000000000000004864850d00000000000000024820980e00000000000000004618610d00000000000000004260924d00000000000000004190618d00000000000000021861864f00000000000000021820868f00000000000000021208408f00000000000000021208108f00000000000000021202108f00000000000000020926924f00000000000000000298690a0000000000000001a4691a0f00000000000000019659194f00000000000000019646594f00000000000000019451950f00000000000000009451944d00000000000000009451914d00000000000000019451650f00000000000000009451644d00000000000000019249244e00000000000000009151944d00000000000000009151914d00000000000000009146544d00000000000000009146514d00000000000000009146454d00000000000000009145944d00000000000000009145914d00000000000000009145194d00000000000000001064194c00000000000000019041240e00000000000000008924920d00000000000000018518698f000000000000000084984a0d00000000000000018410640e00000000000000008260924d00000000000000008190618d00000000000000006594590d00000000000000006591590d00000000000000006519590d00000000000000016514644f00000000000000016514590f00000000000000016454644f00000000000000016258960f00000000000000006258648d00000000000000002258640c
      else
        if p < 17 then
          0x92492186120000000000000092486486120000000000000092486186120000000000000092192186120000000000000092186186120000000000000011861861100000000000000091852461920000000000000086486186120000000000000086186186520000000000000086186186120000000000000082092082120000000000000082086082120000000000000082084820920000000000000000021a690a00000000000000691a4691920000000000000069069a41920000000000000069041a419200000000000000000219650a00000000000000649249245100000000000000641906419200000000000000624a18925200000000000000224924921000000000000000619258649200000000000000219258641000000000000000618648641200000000000000618618641200000000000000618618611200000000000000618618491200000000000000618612611200000000000000618612491200000000000000618498491200000000000000618492491200000000000000614918529200000000000000612612491200000000000000612492491200000000000000006516590d00000000000000528a14a29100000000000000514a145291000000000000005146451452000000000000005146145152000000000000005145945152000000000000005145245152000000000000004984924912000000000000004924924992000000000000004924924912000000000000004106104112000000000000004104904112000000000000004104841052000000000000002618618612000000000000002612618612000000000000002586496192000000000000002086082092000000000000002082482092000000000000002081082092000000000000001a498692520000000000000019249249120000000000000019219249120000000000000010490410520000000000000010420410520000000000000010418410520000000000000008928a240f00000000000000000249a60a0000000000000006989a628f000000000000000628a2628f00000000000000062898a28f00000000000000261861865000000000000000060982604f00000000000000008a89624d00000000000000008962584d00000000000000258209605000000000000000018209600e00000000000000248609215000000000000000046186188f00000000000000218618611100000000000000201208109000000000000000004691a48d00000000000000004546918d000000000000001a4106909000000000000000024106900e00000000000000000186590a00000000000000096465914f00000000000000192492499000000000000000091464514f00000000000000091451914f00000000000000090641908f00000000000000089249244f00000000000000184906129000000000000000046145180f00000000000000124924921100000000000000102104205000000000000000096582595100000000000000082582095100000000000000069a41a69100000000000000041a410691000000000000000a98a29a10000000000000000089a28a4d000000000000000284a2890e000000000000000a68a26a10000000000000000a62898a0f000000000000000a41a69050000000000000000a2898a24f000000000000000a2628a24f000000000000000a1452859000000000000000021452854e00000000000000000292690a00000000000000000226984a00000000000000008692614d00000000000000008692600d00000000000000008691a44d00000000000000008691a14d00000000000000098618610f00000000000000008260984d00000000000000000192590a00000000000000094a14529000000000000000011861864e00000000000000091852469000000000000000086186189000000000000000085214858f00000000000000085202145000000000000000084208408f00000000000000084121040f00000000000000084104840f000000000000000826a6099000000000000000082120840f00000000000000081082048f00000000000000080482048f00000000000000000261a60a00000000000000068528a150
        else
          if p < 18 then
            0x98492492494000000000000096592596494000000000000014861861852000000000000092492498494000000000000092492492494000000000000012492492452000000000000092492491894000000000000012492491852000000000000092492486494000000000000012492462452000000000000012492461852000000000000012491891852000000000000012491861852000000000000012462461852000000000000012461861852000000000000091892492494000000000000011891861852000000000000011861861892000000000000011861861852000000000000091452451494000000000000011452451452000000000000011451851452000000000000010412410412000000000000010410610412000000000000086492492494000000000000069a61a6985400000000000002849249249200000000000000016196588e0000000000000249619258120000000000000648618618540000000000000228a24a28920000000000000228a18a28920000000000000628a18a28540000000000000224924924920000000000000224924924520000000000000224624924920000000000000624618618540000000000000218924924920000000000000218918924920000000000000218624924920000000000000218624624920000000000000218618924920000000000000218618918920000000000000618618648540000000000000218618624920000000000000618618624540000000000000218618618920000000000000618618618540000000000000618618498540000000000000208218208120000000000000208209208120000000000000128514a1492000000000000012148521492000000000000049861861854000000000000002258a89650000000000000029a68a69a520000000000000291861861920000000000000269a61a69920000000000000269a49a699200000000000002618618619200000000000002618618611200000000000002612618619200000000000002596586595200000000000002596496595200000000000000596096581100000000000000582096081100000000000002498618619200000000000002498498619200000000000002492618619200000000000002492612619200000000000002492498619200000000000002492498499200000000000002492492619200000000000002492492499200000000000002492492469200000000000002492462469200000000000002486092185200000000000000461861865100000000000002182486095200000000000002148521485200000000000001a69a49a69200000000000001a69869a69200000000000000a69069a41100000000000000a4106904110000000000000196592596520000000000000196586596520000000000000192492492520000000000000192492492120000000000000192192492520000000000000089249249910000000000000186492492520000000000000186486492520000000000000186192492520000000000000186192192520000000000000186189189520000000000000186186492520000000000000186186486520000000000000186186192520000000000000186186189520000000000000186186186520000000000000184906124920000000000000165945965920000000000000162492492520000000000000011a454699000000000000001284a12849200000000000001241849069200000000000000009a29a60d00000000000000a28a68a29200000000000000a28a18a29200000000000000a2898a289200000000000000a28928a29200000000000000a28528a15100000000000000a145285151000000000000000001269a0a00000000000000986186189100000000000000982609825200000000000000000125960a00000000000000962589625200000000000000960965825200000000000000960825825200000000000000928624a152000000000000009261a49852000000000000001261a49810000000000000009249849812000000000000009249249812000000000000009249249212000000000000009249248612000000000000009249219212
          else
            0x8a262898a262898a262898ad45191464519146451914646d9a626989a626989a626989ad65919646591964659196466d2898a262898a262898a262ad21208482120848212084822d20848212084821208482122d14645191464519146451916d12104841210484121048412d10484121048412104841212d0848212084821208482120ad04841210484121048412106d0000000218928624a189285e00000001246149185246149e000000029a68a69a29a68a5e00000002182486092182485e00000001659459651659459e00000001241849061241849e00000000a68a29a28a68a29e00000000a29a28a68a29a29e000000009869261a4986925e00000000961925864961925e00000000928624a18928625e00000000921824860921825e00000000918524614918525e00000000906124184906125e00000000820420810820421e00000000810820420810821e0000000069261a498692619e00000000649619258649619e00000000624a18928624a19e00000000614918524614919e00000000612418490612419e00000000609218248609219e00000000594516514594515e00000000516514594516515e00000000420410810420411e00000000410810420410811e00000000208108204208109e00000000204208108204209e00000000108104204108105e00000000104204108104205e0000000000001269a49a6914000000000000219658659614000000000018a8962a258a980000000000245469151a45580000000000210128404a101800000000001202148085201800000000002a258a8962a2580000000000151a4546915198000000000009a9826a609a980000000000065641959065580000000000008520214808580000000000004a1012840498000000000000028a29a28a12000000000000021925864912000000000000128a24a2891400000000000001261a49861200000000000021451851461400000000000001451651451200000000000000068a69a24f000000000000002609a9821000000000000024820920825400000000000024104904125400000000000000190656411000000000000018410610419400000000000018208608219400000000000000094596518f0000000000000214a2852852000000000000021284a1285200000000000000029269a44e00000000000001869261a412

private def entry (j : ℕ) : ℕ :=
  (entryPage (j/128) >>> (96*(j%128))) &&& 79228162514264337593543950335

private def witnessPage (p : ℕ) : ℕ :=
  if p < 9 then
    if p < 4 then
      if p < 2 then
        if p < 1 then
          0x451800c10810451800c10810451800c20820451800c20820821800800410451800c10810851811800820851811800820451800c20820451800c20820821800800410451800c10810820c11800400820c11800400851811800830851811800830420c40c00400420c40c00400430831800810820c11800400851811800830851811800830410c40c00400410c40c00400410c00c40400410c00c40400820c11800400820c11800400821811800810821811800810430831800810820c11800400831811800800831811800800830c21800400830c21800400851811800840851811800840811811800800811811800800840c31800400840c31800400450841800800850c41800410841801810810841801810811801810c00800850c41800400811811800800811811800800810c01811800850c41800400440841800820830c21800400821811800800821811800800821811800800821811800800820c11811800850c31800400440841800820830c21800400851811800820851811800820460c40c00450460c40c00450410c40c00400410c40c00400831811800800831811800800830c41811800840c31800400420c40c00400420c40c00400850c41801810461810c00800840c31800400840c31800400450841800800850c41800411801810c00800850c41800400841801810810841801810810810c01811800850c41800400811811800800811811800800830c21800400830c21800400851811800840851811800840811811800800811811800800820c11811800850c31800400821811800800821811800800821811800800821811800800440841800820830c21800400820c11800400820c11800400851811800830851811800830420c40c00400420c40c00400851811800830851811800830430831800810820c11800400410c40c00400410c40c00400410c00c40400410c00c40400451800c20820451800c20820851811800820851811800820821800800410451800c10810451800c10810451800c10810851810810410451810c00800451800c10810451800c10810821800800410451800c10810451800c20820451800c20820831811800800831811800800430831800810820c11800400821811800810821811800810820c11800400820c11800400830c41811800840c31800400831811800800831811800800851811800820851811800820440841800820830c21800400460c40c00450460c40c00450410c40c00400410c40c00400420c40c00400420c40c00400850c41801810461810c00800841811800830841811800830460c40c00440460c40c00440460c40c00440460c40c00440450c40c20440840c31800400420c40c00400420c40c00400840c41801810461810c00800450c40c20440840c31800400841811800830841811800830460c40c00440460c40c00440460c40c00440460c40c00440420c40c00400420c40c00400840c41801810461810c00801031021011001031021011000830c31801810461810c10801031021011001031021011000830c31801810461810c10800820c01801810461810c10810420c20c00410461810c10810420c20c00410461810c10810820c01801810461810c10810840c31800400840c31800400440841800820830c21800400830c21800400830c21800400410c10c00400410c10c00400440841800820830c21800400840c31800400840c31800400410c10c00400410c10c00400830c21800400830c21800400430831800810820c11800400820c11800400820c11800400430831800810820c11800400820c11800400820c11800400821800800410451800c10810451800c20820451800c20820821800800410451800c10810451800c20820451800c20820451800c10810451800c10810451800c10810451800c10810451800c00800451800c00800451800c00800451800c00800420c10c00400420c10c00400420c10c00400420c10c00400410c10c00400410c10c00400410c10c00400410c10c00400420c10c00400420c10c00400420c10c00400420c10c00400410c10c00400410c10c00400410c10c00400410c10c00400420c10c00400420c10c00400420c10c00400420c10c0040
        else
          0x810c01811800850c41800400820c11811800850c31800400821811800800821811800800821821800800821821800800821811800800821811800800810c01811800850c41800400811811800800811811800800410c50c00400410c50c00400420c50c00400420c50c00400861821800840861821800840811811800800811811800800851811800840851811800840861c00840440471820c40801041021011001041021011000861821800800861821800800831811800800831811800800821811800810821811800810410c00c40400410c00c40401041021011001041021011000861821800830861821800830410c40c00400410c40c00400851811800830851811800830420c40c00400420c40c00400851811800830851811800830420811800800860c01800410430821800800860c51800410430821c10800860c11800400821811800810821811800810831811800800831811800800410c40c00400410c40c00400851811800830851811800830410c00c40400410c00c40400861820850450461820c50800850c41801810461810c00800811821800800811821800800460c40c00450460c40c00450851811800820851811800820410c40c00400410c40c00400821821800800821821800800831821800800831821800800831811800800831811800800830c41811800840c31800401c11810c00810860c21800400811811800800811811800800821811800800821811800800821821800800821821800800821811800800821811800800820c11811800850c31800400821821800800821821800800811811800800811811800800810c01811800850c41800400861820840440461820c00800840c41801810461810c00800861821800840861821800840450841c10820860c31800400460c40c00440460c40c00440841811800830841811800830460c40c00440460c40c00440861821800800861821800800861811800800861811800800410c00c50400410c00c50400450c40c20440840c31800400830c31801810461810c10800420c50c00400420c50c00400470c00c50460470c00c50461031021011001031021011000420c20c00410461810c10810820c01801810461810c10811031021011001031021011000861821810800861821810800830c31801810461810c10800450c40c20440840c31800400420c40c00400420c40c00400460c40c00440460c40c00440841811800830841811800830460c40c00440460c40c00440840c41801810461810c00800810c01811800850c41800400811811800800811811800800410c50c00400410c50c00400420c50c00400420c50c00400820c11811800850c31800400821811800800821811800800821821800800821821800800821811800800821811800800861821800840861821800840811811800800811811800800861c00840440471820c40800851811800840851811800841041021011001041021011000861821800830861821800830410c00c40400410c00c40400851811800830851811800830410c40c00400410c40c00400851811800830851811800830420c40c00400420c40c00401041021011001041021011000861821800800861821800800831811800800831811800800821811800810821811800810470c50c00450470c50c00450c51820c11800c51820c11800470c50c00450470c50c00450420c50c00400420c50c00401820c41800c01820c41800c01820c41800c01820c41800c00c41820c21800c41820c21801041031021001041031021000850c51811c00471820c30800470c50c00450470c50c00450420c50c00400420c50c00400470c50c00450470c50c00450c51820c11800c51820c11801820c41800c01820c41800c01820c41800c01820c41800c01041031021001041031021000c41820c21800c41820c21800850c51811c00471820c30801431421411401431421411401041031021001041031021000841c00820420471820c20801431421411401431421411401041031021001041031021001431421411401431421411401431421411401431421411400841c00820420471820c20800451800c10810451800c10810851810810410451810c0080
      else
        if p < 3 then
          0x861821810800861821810800420c40c00400420c40c00400410c00c50400410c00c50400861811800800861811800800861821800800861821800800450841c10820860c31800400861821800800861821800801041021011001041021011000821821800800821821800800830c21800400830c21800400861c00840440471820c40800410c50c00400410c50c00400420c50c00400420c50c00400830c41811800840c31800400831811800800831811800800831821800800831821800800410c40c00400410c40c00400460c40c00450460c40c00450851811800820851811800820821821800800821821800800831831800800831831800800831831800800831831800800430821c10800860c11800400430821800800860c51800410821831800800821831800800c51820c11800c51820c11800470c50c00450470c50c00450871831800840871831800841041031021001041031021001041031021001041031021001431421411401431421411401431421411401431421411400841c00820420471820c20801801810c00800850c41800400841801810810841801810810420c50c00400420c50c00400470c50c00450470c50c00451820c41800c01820c41800c00c51820c11800c51820c11800871831800840871831800840470c50c00450470c50c00450841831800800841831800800850c51811c00471820c30800420c40c00400420c40c00400c41820c21800c41820c21800410c40c00400410c40c00400851811800820851811800820460c40c00450460c40c00450420811800800860c01800410420c60c00400420c60c00400430821800800860c51800410430821c10800860c11800401c11810c00810860c21800400420c60c00400420c60c00401830c51800c01830c51800c00821821800800821821800800811821800800811821800800861820850450461820c50800861821800800861821800800861811800800861811800800410c00c50400410c00c50400861821800840861821800840861820840440461820c00800c41830c31800c41830c31800420c50c00400420c50c00400861821810800861821810800831831800810831831800810480c60c00460480c60c00460831831800810831831800810480c60c00460480c60c00460861831800840861831800840480c60c00460480c60c00460831831800810831831800810480c60c00460480c60c00460831831800810831831800810861831800840861831800840420c20c00410461810c10810820c01801810461810c10810830c31801810461810c10800420c50c00400420c50c00400470c00c50460470c00c50461031021011001031021011000830c31801810461810c10800861821810800861821810801031021011001031021011000861820840440461820c00800840c41801810461810c00800861821800840861821800840460c40c00440460c40c00440460c40c00440460c40c00440450841c10820860c31800400841811800830841811800830861821800800861821800800410c00c50400410c00c50400861811800800861811800800450c40c20440840c31800400840c41801810461810c00800420c40c00400420c40c00400450c40c20440840c31800400460c40c00440460c40c00440460c40c00440460c40c00440841811800830841811800830861820850450461820c50800850c41801810461810c00800811821800800811821800800821821800800821821800800410c40c00400410c40c00400460c40c00450460c40c00450851811800820851811800820831821800800831821800800831811800800831811800800830c41811800840c31800400430821800800860c51800410430821c10800860c11800400821811800810821811800810831811800800831811800800420811800800860c01800410410c00c40400410c00c40400410c40c00400410c40c00400851811800830851811800830821811800800821811800800821821800800821821800800821811800800821811800800820c11811800850c31800401c11810c00810860c2180040081181180080081181180080082182180080082182180080081181180080081181180080
        else
          0xc72412400c60c72412400c60490c71842800861432801410880c21842801452801420830410c70c00400410c70c00400882410860460491840c60800871831800840871831800840821831800800821831800801840c41800c31840c41800c30871831800840871831800840c72412400c40c72412400c40c72412400c40c72412400c40c72412400c30c72412400c30841831800800841831800800c22412400c10c22412400c10811412801400811412801400c72412400c30c72412400c30420c70c00400420c70c00400c72412400c60c72412400c60c72412400c60c72412400c60c62412400c50c62412400c50420c70c00400420c70c00400870c21822800861432801450420c70c00400420c70c00400870c71842800861432801450870c71842800861432801450870c71842800861402801450870c71842800861402801450c72412400c60c72412400c60872800850460861432801450490c70c00470490c70c00471840c51800c31840c51800c30c72412400c50c72412400c50c72412400c30c72412400c30c72412400c30c72412400c30c72412400c20c72412400c20871442801450871442801450c62412400c50c62412400c50420c70c00400420c70c00400420c70c00400420c70c00400c72412400c60c72412400c60c72412400c60c72412400c60490c70c00470490c70c00470872800850460861432801450870c21822800861432801450870c71842800861432801450870c71842800861432801450420c70c00400420c70c00400870c71842800861402801450870c71842800861402801450c72412400c60c72412400c61840c51800c31840c51800c30c72412400c50c72412400c50c72412400c30c72412400c30c72412400c30c72412400c30c72412400c20c72412400c20871442801450871442801450c62412400c50c62412400c50862800810451452801430851451441431401451441431401451441431401451441431400862800810451452801430850c62412400c50c62412400c51451441431401451441431401451441431401451441431401041031021001041031021001431421411401431421411400841c00820420471820c20801041031021001041031021001431421411401431421411400821831800800821831800800c51820c11800c51820c11800470c50c00450470c50c00450871831800840871831800840841831800800841831800800850c51811c00471820c30800420c40c00400420c40c00400c41820c21800c41820c21801820c41800c01820c41800c00420c50c00400420c50c00401801810c00800850c41800400841801810810841801810810470c50c00450470c50c00450c51820c11800c51820c11800871831800840871831800840470c50c00450470c50c00450861821800800861821800801041021011001041021011000830c21800400830c21800400861c00840440471820c40800821821800800821821800800420c50c00400420c50c00400410c50c00400410c50c00400420c40c00400420c40c00400861821810800861821810800820c01801810461810c10810420c20c00410461810c10810410c00c50400410c00c50400861811800800861811800800861821800800861821800800450841c10820860c31800400821821800800821821800800831831800800831831800800830c41811800840c31800400831811800800831811800800831821800800831821800800831831800800831831800800430821c10800860c11800400430821800800860c51800410420c60c00400420c60c00401c11810c00810860c21800401830c51800c01830c51800c00420c60c00400420c60c00400420811800800860c01800410430821c10800860c11800400430821800800860c51800410821821800800821821800800811821800800811821800800861820850450461820c50800c41830c31800c41830c31800861811800800861811800800410c00c50400410c00c50400861821800800861821800800861821800840861821800840861820840440461820c00800861821810800861821810800420c50c00400420c50c00400820c01801810461810c10810420c20c00410461810c1081
    else
      if p < 6 then
        if p < 5 then
          0x871831800840871831800840c72412400c40c72412400c41840c41800c31840c41800c30c72412400c40c72412400c40c72412400c30c72412400c30841831800800841831800800c22412400c10c22412400c10811412801400811412801400871831800840871831800840821831800800821831800800c72412400c30c72412400c30c12412400c00c12412400c00420812800801432801400821431421411401431421411402801830c40801432801400810c22402410c00c22402410c00c12412400c00c12412400c00420842800801432801410810c41820c21800c41820c21800c22412400c00c22412400c00420822800801432801410811820c41800c01820c41800c00c22412400c10c22412400c10871831800840871831800840470c50c00450470c50c00450420c50c00400420c50c00402801800c30800811442801400420822800800811442801400420812800800851442801400841801810810841801810811801810c00800850c41800400880c31812800871452801420871831800840871831800840c32402410c00c32402410c00832800820401422801400801451421411401451421411400c12412400c00c12412400c00420812800801452801400820c12412400c00c12412400c00812800820401422801400800882800870471452801410830c41830c31800c41830c31800420c50c00400420c50c00400861820840440461820c00800c32412400c00c32412400c00810c01802800821422801401830c51800c01830c51800c00420c60c00400420c60c00401c11810c00810860c21800400882800840470871442801420850c41801810461810c00800861820850450461820c50800420c60c00400420c60c00400420811800800860c01800410430822400800880c61800410430822400800880c11800400861821800800861821800801041021011001041021011000c42412400c00c42412400c00882800870470861452801400420822800800811452801400420c50c00400420c50c00400c42412400c00c42412400c00882800870470861452801422801800c50800811452801400410c50c00400410c50c00400821821800800821821800800810c51822800821422801402801800c50800851432801400c42412400c00c42412400c00490862800870881452801430420822800800811452801400c42412400c00c42412400c00430832800810821422801400831831800800831831800800821821800800821821800800810c01802800821422801400882800860470871442801420440872800820831422801400831831800800831831800800831821800800831821800800c41840c21800c41840c21800c72402410c40c72402410c41451421411401451421411400882800860470871402801450c41840c31800c41840c31800882800860470871412801450881811800800881811800800882800860470871402801450832800820401422801400800c72402410c50c72402410c50880c41842800871412801450450841c10820860c31800400880c21842800871402801450882410860460481840c10800420c40c00400420c40c00400851811800830851811800830c12412400c00c12412400c00c22412400c00c22412400c00c32412400c00c32412400c00810c01802800821452801400831831800810831831800810420c40c00400420c40c00400850c51811c00471820c30800c72412400c50c72412400c50881841830800881841830800c42412400c00c42412400c00480c60c00460480c60c00462801800c00401442801420820831831800810831831800810821821800800821821800800831831800810831831800810831821800800831821800800c72412400c30c72412400c32801800c00401442801420820861831800840861831800840821821800800821821800800c42412400c00c42412400c01041021011001041021011000861821800800861821800800410c70c00400410c70c00400c52412400c00c52412400c00490862800850881452801430490862800850881452801430490c70c00480490c70c00480810c01802800821452801400490c71842800861432801410410c70c00400410c70c0040
        else
          0x880c31832c00871442801460880c81852c00871442801460882c00860461462801440840880c81852c01462801440850880c81852c01462801420851041402811410c82422400c30870c51822c01462801430860870c51852c01462801430860470c70c50461462801440860872c00810461462801440860872c00840461462801430860872c00810461462801440860470c70c50461462801440860872c00840461462801430860870c51822c01462801430860870c51852c01462801430860c72412400c50c72412400c50420c40c00400420c40c00400850c51811c00471820c30800c42412400c00c42412400c00881841830800881841830800882410860460481840c10800c12412400c00c12412400c00420c40c00400420c40c00400851811800830851811800830c22412400c00c22412400c00c32412400c00c32412400c00831831800810831831800810810c01802800821452801400c42412400c00c42412400c00c72412400c30c72412400c30861831800840861831800842801800c00401442801420820831831800810831831800812801800c00401442801420820480c60c00460480c60c00460831831800810831831800810420c50c00400420c50c00400c32402410c00c32402410c00832800820401422801400800c12412400c00c12412400c00812800820401422801400800c12412400c00c12412400c00420812800801452801400821451421411401451421411400882800870471452801410830c41830c31800c41830c31800861820840440461820c00800850c41801810461810c00800861820850450461820c50800c32412400c00c32412400c00810c01802800821422801401830c51800c01830c51800c00420c60c00400420c60c00401c11810c00810860c21800400882800840470871442801420420c60c00400420c60c00400420811800800860c01800410c22402410c00c22402410c00c12412400c00c12412400c00420842800801432801410810c41820c21800c41820c21800470c50c00450470c50c00450c22412400c10c22412400c10871831800840871831800840c22412400c00c22412400c00420822800801432801410811820c41800c01820c41800c00420822800800811442801400420812800800851442801400420c50c00400420c50c00402801800c30800811442801400880c31812800871452801420841801810810841801810811801810c00800850c41800401431421411401431421411400c12412400c00c12412400c00420812800801432801400822801830c40801432801400810871831800840871831800840831831800800831831800800440872800820831422801400c42412400c00c42412400c00430832800810821422801400831831800800831831800800c42412400c00c42412400c00490862800870881452801430420822800800811452801400810c01802800821422801400882800860470871442801420c41840c21800c41840c21800c72402410c40c72402410c40c42412400c00c42412400c00882800870470861452801420c42412400c00c42412400c00882800870470861452801400420822800800811452801400420c50c00400420c50c00402801800c50800811452801400410c50c00400410c50c00402801800c50800851432801400810c51822800821422801400430822400800880c11800400430822400800880c61800410450841c10820860c31800400880c21842800871402801450880c41842800871412801450881811800800881811800800c41840c31800c41840c31800882800860470871412801451451421411401451421411400882800860470871402801450882800860470871402801450832800820401422801400800c72402410c50c72402410c50c52412400c00c52412400c00490862800850881452801430490c70c00480490c70c00480490862800850881452801430810c01802800821452801400490c71842800861432801410410c70c00400410c70c00400c72412400c60c72412400c60410c70c00400410c70c00400490c71842800861432801410410c70c00400410c70c00400880c21842801452801420830882410860460491840c6080
      else
        if p < 7 then
          0x810c01802800821422801400882800860470871442801420490862800870881452801430c42412400c00c42412400c00c41840c31800c41840c31800882800860470871412801450882800860470871402801450882800860470871402801451451421411401451421411400832800820401422801400800c72402410c50c72402410c50c42412400c00c42412400c00882800870470861452801422801800c50800811452801400841801850810841801850812801800c50800851432801400851851800810851851800810810c51822800821422801400872810830401442811400800430822400800880c61800410c22412400c10c22412400c10c22412400c00c22412400c00c12412400c00c12412400c00871442801450871442801450891850870470491850c00800861821800840861821800840c72412400c60c72412400c60810c51822c00821422811400420c70c00400420c70c00402c01800c50800851432811400891811800800891811800800c22422400c00c22422400c00862800810451452801430850891851840800891851840800c82422400c50c82422400c50c62412400c50c62412400c51452801461030c52422400c01451441431401451441431401451441431401451441431400c52422400c00c52422400c00c62412400c50c62412400c504a0862800820891462801420420c70c00400420c70c00402801800c00800831462801422c01801810800841432811400870c71842800861432801450420c70c00400420c70c00400870c21822800861432801450831831800800831831800800870c71842800861402801450870c71842800861402801450c72412400c60c72412400c60420c70c00400420c70c00400c72412400c60c72412400c60c72412400c60c72412400c61840c51800c31840c51800c30420c60c00400420c60c00401830c51800c01830c51800c00c72412400c50c72412400c50c41830c31800c41830c31800c72412400c30c72412400c30c72412400c30c72412400c30c72412400c20c72412400c20871442801450871442801450c12412400c00c12412400c00420812800801432801400820c22402410c00c22402410c00420c80c00400420c80c00400c12412400c00c12412400c00c22412400c00c22412400c00420822800801432801410810821851800800821851800800c22412400c10c22412400c10810c51822800821422801402801800c50800851432801400420822800800811452801400882800870470861452801400c42412400c00c42412400c02801800c50800811452801400882800870470861452801420c42412400c00c42412400c00c42412400c00c42412400c00490862800870881452801430420822800800811452801400420c80c00400420c80c00400891851800870891851800870810c01802800821422801400821851800800821851800800440872800820831422801400890c81852810861402811440890c31852c01462801430840c32422400c00c32422400c008918508704704a1850c70800c22422400c00c22422400c00420c80c00400420c80c00400c22422400c00c22422400c00891841852c01462801430850c22412400c00c22412400c00882410860460481840c10800c82422400c60c82422400c60c12412400c00c12412400c00c82422400c50c82422400c52801800c00401442801420822801800c00401442801420820c72412400c30c72412400c30c42412400c00c42412400c00c82422400c50c82422400c50c72412400c50c72412400c50881841830800881841830800c42412400c00c42412400c004a0c80c004804a0c80c004808818518008408818518008404a0c80c004804a0c80c004804a0c80c004804a0c80c00480c22422400c00c22422400c00881801850850881801850850880c31832c00871442801460880c81852c00871442801460880c81852c01462801440850880c81852c01462801420850882c00860461462801440841041402811410c82422400c304a0c80c004804a0c80c004804a0c80c004804a0c80c00480c22422400c00c22422400c008818018508508818018508504a0c80c004804a0c80c0048088185180084088185180084
        else
          if p < 8 then
            0x810c01802800821422801400820c31832c008314328114004308328008108214228014004a0872800880891462801420c42412400c00c42412400c00490862800870881452801430c42412400c00c42412400c02801800c50800851432801400851851800810851851800810810c51822800821422801402801800c50800811452801400841801850810841801850810882800870470861452801420c42412400c00c42412400c00872810830401442811400800430822400800880c61800410440852c00820831432811400882800840470871442801420820c31802c00831432811400810c01802800821422801400c32412400c00c32412400c00882800870471452801410830812800820401422801400800c12412400c00c12412400c00420812800801452801400820c12412400c00c12412400c01451421411401451421411400832800820401422801400800c32402410c00c32402410c00c22412400c10c22412400c10c22412400c00c22412400c00c12412400c00c12412400c00810c51822800821422801402801800c50800851432801402801800c50800811452801400420822800800811452801400882800870470861452801400c42412400c00c42412400c00882800870470861452801420c42412400c00c42412400c00810c01802800821422801400821851800800821851800800420c80c00400420c80c00400420822800800811452801400891851800870891851800870490862800870881452801430c42412400c00c42412400c00890c81852810861402811440440872800820831422801400420812800801432801400820c12412400c00c12412400c00420822800801432801410810821851800800821851800800c22412400c00c22412400c00c22412400c10c22412400c10c12412400c00c12412400c00420c80c00400420c80c00400c22402410c00c22402410c00890c31852c01462801430840c32422400c00c32422400c00c22422400c00c22422400c008918508704704a1850c70800c22422400c00c22422400c00420c80c00400420c80c00400c82422400c50c82422400c52801800c00401442801420822801800c00401442801420820c72412400c30c72412400c30c42412400c00c42412400c00891841852c01462801430850c22412400c00c22412400c00c82422400c60c82422400c60c12412400c00c12412400c00882410860460481840c10800881841830800881841830800c42412400c00c42412400c00c82422400c50c82422400c50c72412400c50c72412400c50430821800800890c81800410430821800800890c11800400c32402420c00c32402420c00812810820401442811400800c32422400c00c32422400c00440832c00810851422811400440c30c10430831422811400440882c00820831422811400c32422400c00c32422400c00c32412400c00c32412400c00810c01802800821452801400811412801400811412801400c22412400c10c22412400c10841831800800841831800800841c00820420471820c20801431421411401431421411400410c70c00400410c70c00400810c01802c00821422811400810c01802c00841422811400810c01802800821452801400490862800850881452801430c52412400c00c52412400c00882410860460491840c60800410c70c00400410c70c00400c82402420c50c82402420c50c32402410c00c32402410c00832800820401422801400800c12412400c00c12412400c00812800820401422801400800882800870471452801410830c41830c31800c41830c31800c12412400c00c12412400c00420812800801452801400821451421411401451421411400440852c00820831432811400c32412400c00c32412400c01830c51800c01830c51800c00810c01802800821422801400820c31802c00831432811400420c60c00400420c60c00400882800840470871442801420831831800800831831800800440872800820831422801400c41840c21800c41840c21800c42412400c00c42412400c004a0872800880891462801420831831800800831831800800820c31832c00831432811400430832800810821422801400810c01802c0084144281140
          else
            0x430821800800890c11800400c32402420c00c32402420c01860c11800c01860c11800c00812810820401442811400801860c11800c01860c11800c00c32422400c00c32422400c00820c31802c00831432811400c92432400c60c92432400c60c32432400c00c32432400c00440832c00810891472811400440852c00820831432811400c92432400c60c92432400c61860c81800c01860c81800c008a18118628014728014408508a1851862801472801440860891811800800891811800800891850870470491850c00802c018018108008414328114008a18618108008a1861810800843001811020843001811020833001811020833001811020c22422400c00c22422400c00891851840800891851840800c82422400c50c82422400c51452801461030c52422400c00c52422400c00c52422400c00c91860c81800c91860c81800c91860c81800c91860c81800890c91862c10881402811470873001851060873001851060892c10870471472811400811082401821060c92432400c61061843000811061843000810893001821020893001821020c91860c81800c91860c81800873001851060873001851060c91860c81800c91860c81800890c91862c10881402811471061843000811061843000811082401821060c92432400c60892c10870471472811400810893001821020893001821022821462801402821462801401472821412801472821412800882c008604604b1860c60801061853000861061853000860882c008604604b2432400c60882c008604604b2432400c61472821412801472821412802821462801402821462801401061853000861061853000860882c008604604b1860c60800882c008604604b2432400c60882c008604604b2432400c60c22422400c00c22422400c00862800810451452801430850c52422400c00c52422400c01452801461030c52422400c01451441431401451441431401451441431401451441431400891851840800891851840800c82422400c50c82422400c50c62412400c50c62412400c50871442801450871442801450891850870470491850c00800861821800840861821800840c72412400c60c72412400c62c01800c50800851432811400420c70c00400420c70c00400810c51822c00821422811400891811800800891811800800871442801450871442801450c72412400c20c72412400c20c72412400c30c72412400c30c72412400c30c72412400c30c72412400c50c72412400c51840c51800c31840c51800c30c72412400c60c72412400c60870c71842800861402801450870c71842800861402801450870c71842800861432801450420c70c00400420c70c00400870c21822800861432801452c01801810800841432811402801800c008008314628014204a0862800820891462801420420c70c00400420c70c00400c62412400c50c62412400c50c72412400c60c72412400c60c72412400c60c72412400c60420c70c00400420c70c00400841c00820420471820c20801431421411401431421411400811412801400811412801400c22412400c10c22412400c10841831800800841831800800882410860460491840c60800810c01802c00821422811400410c70c00400410c70c00400810c01802c00841422811400810c01802800821452801400490862800850881452801430c52412400c00c52412400c00410c70c00400410c70c00400c82402420c50c82402420c50430821800800890c81800410430821800800890c11800400c32402420c00c32402420c00812810820401442811400800c32422400c00c32422400c00440c30c10430831422811400440832c00810851422811400440882c00820831422811400810c01802800821452801400c32422400c00c32422400c00c32412400c00c32412400c00c72402410c50c72402410c50832800820401422801400800882800860470871402801450882800860470871412801450c41840c31800c41840c31800882800860470871402801451451421411401451421411400c41840c21800c41840c21800831831800800831831800800440872800820831422801400882800860470871442801420810c01802c0084144281140
  else
    if p < 14 then
      if p < 11 then
        if p < 10 then
          0xc62412400c50c62412400c52821801810800841432821402c01800c50800851432811400810c51822c00821422811400c42412400c00c42412400c00851811800840851811800840c72412400c30c72412400c30450842c10820c32432400400c42412400c00c42412400c00450842c10820c32432400400c72412400c50c72412400c50c82422400c50c82422400c50c12412400c00c12412400c00c82422400c60c82422400c60882410860460481840c10800c91860c00411071843000800890c81852810861402811440821851800800821851800800420c80c00400420c80c00400891851800870891851800870420822800800811452801400420822800800811452801400882800870470861452801400c42412400c00c42412400c00c22422400c00c22422400c00420c80c00400420c80c004008918508704704a1850c70800821851800800821851800800420822800801432801410810420812800801432801400820c12412400c00c12412400c00811412801400811412801400c22412400c10c22412400c10450842c108208a0c31800400810c01802c00821422811400410c70c00400410c70c00400810c01802c00841422811400810c01802800821452801400490862800850881452801430c52412400c00c52412400c00882800860470871402801451451421411401451421411400882800860470871412801450c41840c31800c41840c31800872810830401442811400800851851800810851851800810841801850810841801850810810c01802c00821472811400c41840c21800c41840c21800810c01802c00841442811400820c31832c008314328114004308328008108214228014004a0872800880891462801420c42412400c00c42412400c00c61860c01800c61860c01800810c01802800821422801400c32412400c00c32412400c01451421411401451421411400420812800801452801400820c12412400c00c12412400c00812800820401422801400800c12412400c00c12412400c00c32422400c00c32422400c00812810820401442811400800430821800800890c11800400430821800800890c81800410c32412400c00c32412400c00c32422400c00c32422400c00821831800800821831800800c61830c00411071843000800c32432400c00c32432400c00c32432400c00c32432400c00881851800840881851800840420812800800851442801400420822800800811442801400c22422400c00c22422400c02801800c308008114428014008218218008008218218008008a18518008008a1851800800470c70c504614628014408608a18118008008a1811800800872c008104614628014408608a18618508008a1861850800470c70c50461462801440860870c51852c01462801430860870c51822c01462801430862801830c40801432801400810c92432400c60c92432400c60c32432400c00c32432400c008818018508508818018508504a0c80c004804a0c80c004804208428008014328014108104a0c80c004804a0c80c00480c32432400c00c32432400c02801800c30800811442801400880c31812800871452801420c22422400c00c22422400c00420822800800811442801400420812800800851442801400880c81852c00871442801460880c31832c00871442801460c42412400c00c42412400c00c72402410c40c72402410c40881851800840881851800841021842431000c32432400c010418230008010418230008004a0c80c004804a0c80c00480c61830c00411041813000800880c81852c01462801440850880c81852c01462801420850410c70c00400410c70c00400490c71842800861432801410c72412400c60c72412400c604a0c91830c308a3001851041840c41800c31840c41800c30c72412400c40c72412400c40c72412400c40c72412400c408a30018410408a3001841041041402811410c82422400c304a0c91830c308a3001821010c72412400c30c72412400c304a0c91800c008a3001821010c22412400c10c22412400c10823001811010823001811010440882c00820831422811400c92432400c60c92432400c60430821800800890c8180041088300185107088300185107
        else
          0x880c81852c01462801440850c72402410c40c72402410c40880c81852c00871442801460880c31832c00871442801460c92432400c60c92432400c60881801850850881801850850c32432400c00c32432400c02801830c40801432801400810880c31812800871452801422801800c30800811442801400c32432400c00c32432400c00420812800800851442801400420822800800811442801400c22422400c00c22422400c004a0c80c004804a0c80c004804208428008014328014108104a0c80c004804a0c80c00481041823000801041823000801021842431000c32432400c008818518008408818518008404a0c80c004804a0c80c00480450842c10820c32432400400c42412400c00c42412400c00450842c10820c32432400400c72412400c50c72412400c50c82422400c50c82422400c50c42412400c00c42412400c00c72412400c30c72412400c30851811800840851811800840c12412400c00c12412400c00c82422400c60c82422400c60c91860c00411071843000800882410860460481840c10800c22422400c00c22422400c00420c80c00400420c80c004008918508704704a1850c70800890c81852810861402811440821851800800821851800800891851800870891851800870420c80c00400420c80c00400420822800800811452801400c42412400c00c42412400c00882800870470861452801400420822800800811452801400821851800800821851800800420822800801432801410810420812800801432801400820c12412400c00c12412400c00c72412400c20c72412400c22821801850800851432821400870c71842800861402801450870c71842800861402801450870c21822800861432801452c01801810800841432811400c62412400c50c62412400c52821801810800841432821402c01800c50800851432811400810c51822c00821422811400872810830401442811400800851851800810851851800810841801850810841801850811451421411401451421411400882800860470871402801450882800860470871412801450c41840c31800c41840c31800810c01802c00841442811400430832800810821422801400820c31832c008314328114004a0872800880891462801420c41840c21800c41840c21800810c01802c00821472811400c61860c01800c61860c01800810c01802800821422801400c32412400c00c32412400c01451421411401451421411400420812800801452801400820c12412400c00c12412400c00812800820401422801400800c12412400c00c12412400c00450842c108208a0c31800400c52412400c00c52412400c00490862800850881452801430810c01802800821452801400810c01802c00841422811400810c01802c00821422811400811412801400811412801400c32412400c00c32412400c00c32422400c00c32422400c00c32422400c00c32422400c00812810820401442811400800430821800800890c11800400430821800800890c81800410c32432400c00c32432400c00c92432400c60c92432400c60820c31802c00831432811400c92432400c60c92432400c60440852c00820831432811400440832c00810891472811401860c81800c01860c81800c00c92432400c60c92432400c60440882c00820831422811401860c11800c01860c11800c00c32422400c00c32422400c01860c11800c01860c11800c00812810820401442811400800c32402420c00c32402420c00430821800800890c11800400430821800800890c818004108830018510708830018510708a1811862801472801440852c018018108008414328114008a18618108008a18618108008430018110208430018110208330018110208330018110208a1851862801472801440860891811800800891811800800891850870470491850c00800c82422400c50c82422400c50891851840800891851840801452801461030c52422400c00c52422400c00c52422400c00c22422400c00c22422400c00c72412400c20c72412400c20870c71842800861402801450870c71842800861402801450870c21822800861432801452821801850800851432821402c0180181080084143281140
      else
        if p < 12 then
          0x810c01802c00841422811400810c01802c00821422811401013013001001013013001001013013001001013013001001013013001001013013001001023013001001023013001001023013001011023013001011013013001001013013001001013013001001013013001001043003011001043003011001013013001001013013001001013013001001013013001001033013001001033013001000c22412400c00c22412400c004508424008208b0c318004008b3400890490881402831421093003011071093003011070440832c00810851422811401033013001001033013001000861c00840440471820c40800882c008604604b2432400c61073003011061073003011060882c008604604b1860c60800882c008604604b2432400c60c32422400c00c32422400c00c91860c81800c91860c81801013013001001013013001000890c91862c10881402811471083003011071083003011070810c01802c008414228114010830030110710830030110704c08834008208b3010c810004c08834008008b3010c81000c22422400c00c22422400c00c22422400c00c22422400c00c32422400c00c32422400c00891851800870891851800870420c80c00400420c80c00400c82422400c60c82422400c62821801810800841432821401093013001081093013001081093013001081093013001081093013001081093013001082821801850800851432821401033013001021033013001020410ca0c00400410ca0c004008b18708904904c1870c90801093003011051093003011050c91860c00411071843000800450842c10820c32432400401093013001081093013001080c61830c00411071843000801093013001081093013001081093013001081093013001080c32432400c00c32432400c01073013001061073013001061041823000801041823000801093013001061093013001061093013001061093013001060c61830c004110418130008010930130010610930130010604a0c91830c308a30018510410930130010510930130010508a30018410408a30018410404a0c91830c308a30018210110930130010510930130010508a18618508008a1861850802051052001042051052001041093013001081093013001080420ca0c00400420ca0c004010930130010810930130010810930130010810930130010804c0ca0c004a04c0ca0c004a1093013001071093013001071093013001081093013001081093013001081093013001081093013001081093013001081083003011061083003011061093013001071093013001071093013001081093013001080420ca0c00400420ca0c004010930130010810930130010810930130010810930130010810930130010710930130010704c0ca0c004a04c0ca0c004a10930130010810930130010810930130010810930130010810830030110610830030110610930130010810930130010810930130010710930130010710830130010710830130010708924408704704c1870c708010930130010710930130010710830130010710830130010708924408704704c1870c708010930130010710930130010708218218008008218218008008a18118008008a18118008008a18518008008a1851800800470c70c50461462801440860872c008104614628014408608a18618508008a1861850800470c70c50461462801440860870c51852c01462801430860870c51822c01462801430860821831800800821831800800c61830c00411071843000800c32432400c00c32432400c00881851800840881851800840c32432400c00c32432400c00420812800800851442801400420822800800811442801400c22422400c00c22422400c02801800c308008114428014004a0c91830c308a30018510404a0c91800c008a30018210108230018110108230018110104a0c91830c308a3001821010c72412400c30c72412400c30c72412400c40c72412400c41840c41800c31840c41800c30c72412400c40c72412400c408a30018410408a3001841041041402811410c82422400c30c61830c00411041813000800c72412400c60c72412400c60880c81852c01462801420850490c7184280086143280141
        else
          if p < 13 then
            0x4a0c80c004804a0c80c00480c22402410c00c22402410c00881801850850881801850850c32432400c00c32432400c00c92432400c60c92432400c61023003011011023003011010c32432400c00c32432400c00c32432400c00c32432400c01023003011001023003011000c61860c01800c61860c01800893400830401090c23000800430823400801462801480830820c31832c00831432811400810c01802c00841442811400810c01802c00821472811400841801850810841801850810851851800810851851800810810c01802c008214228114010130130010010130130010008b3400830401090c23000800821851800800821851800800890c818528108614028114410930130010810930130010804308218008008b0c11800401013013001001013013001001013013001001013013001001013013001001013013001001013013001001013013001001023013001011023013001011023013001001023013001001033013001021033013001020410ca0c00400410ca0c00402821801810800841432821401093013001081093013001082821801850800851432821401093013001081093013001081093013001081093013001080c91860c004110718430008010930030110510930030110508b18708904904c1870c90800450842c10820c32432400401073013001061073013001061041823000801041823000800c32432400c00c32432400c01093013001061093013001060c61830c004110418130008010930130010610930130010610930130010610930130010608a30018410408a30018410404a0c91830c308a30018210104a0c91830c308a3001851041093013001051093013001050c61830c004110718430008010930130010810930130010810930130010810930130010810930130010810930130010808a18618508008a1861850802051052001042051052001041093013001051093013001050823001811010823001811010c72412400c30c72412400c31041402811410c82422400c31840c41800c31840c41800c31033003011021033003011020880c31832c00871442801461021842431000c32432400c004a0c80c004804a0c80c00480881801850850881801850850c32432400c00c32432400c01023003011011023003011010c92432400c60c92432400c60c32432400c00c32432400c004a0c80c004804a0c80c00480c22402410c00c22402410c00c32432400c00c32432400c01023003011001023003011000c32432400c00c32432400c00833001811020833001811021033003011011033003011010843001811020843001811020c72412400c30c72412400c30c72412400c30c72412400c31013013001001013013001001013013001001013013001001023013001001023013001001023013001001023013001000811821800800811821800801043013001001043013001001013013001001013013001001013013001001013013001001451441431401451441431401451441431401451441431401452801461030c52422400c01033013001001033013001001043013001001043013001000882800860470871402801451860c81800c01860c81800c00c32432400c00c32432400c00c92432400c60c92432400c61023003011011023003011010820c31802c00831432811400c92432400c60c92432400c60440852c00820831432811401023003011001023003011000440832c00810891472811400c92432400c60c92432400c61023003011001023003011000440882c00820831422811401052051042001052051042001093003011071093003011071093003011071093003011071860c11800c01860c11800c01013013001001013013001001860c11800c01860c11800c008830018510708830018510704308218008008b0c118004008b3400830401090c23000800890c81852810861402811441093013001081093013001080821851800800821851800800893400830401090c23000800430823400801462801480830c61860c01800c61860c01800841801850810841801850810851851800810851851800810820c31832c00831432811400810c01802c00841442811400810c01802c0082147281140
          else
            0xc92432400c60c92432400c61860c81800c01860c81800c01023003011001023003011000440832c00810891472811400c92432400c60c92432400c61023003011011023003011010c92432400c60c92432400c60c32432400c00c32432400c01013013001001013013001000c61860c01800c61860c01800810c01802c008214728114010230130010110230130010110230130010010230130010010130130010010130130010010130130010010130130010004308218008008b0c11800400823001811010823001811010891850870470491850c00800c32422400c00c32422400c00c82402420c50c82402420c51082401821060c92432400c608924408704704c1870c708010930130010710930130010710930130010810930130010810930130010810930130010810930130010810930130010808a18618108008a18618108008124518014010430030210208b3400830401090c230008008218818008008218818008010230130010010230130010010230130010010230130010010430130010010430130010010330030110110330030110110130130010010130130010010130130010010130130010010130130010010130130010010130130010010130130010010130130010010130130010010130130010010130130010010430030110010430030110010130130010010130130010008b24318814110930030210528418018508208314728414008b24018814910830030210628418018508208314728414008b24318814110930030210508b24018814910830030210608a18318828014928014208908a0ca18328014928014708908a0ca18328014928014708908a1831882801492801420890882c008604604b2432400c61033013001001033013001000882c008604604b2432400c60882c008604604b1860c60801073003011061073003011061043003011001043003011001013013001001013013001001013013001001013013001000c22412400c00c22412400c010330130010010330130010008b34008904908814028314204508424008208b0c31800401093003011071093003011070440832c00810851422811400c82422400c60c82422400c60c22422400c00c22422400c00c22422400c00c22422400c00c32422400c00c32422400c00891851800870891851800870420c80c00400420c80c00400890c91862c10881402811471013013001001013013001000c91860c81800c91860c81800c32422400c00c32422400c010830030110710830030110704c08834008208b3010c810004c08834008008b3010c81001083003011071083003011071013013001001013013001001013013001001013013001001451441431401451441431401451441431401451441431401452801461030c52422400c01033013001001033013001000861c00840440471820c40801033003011011033003011010833001811020833001811020c72412400c30c72412400c30c72412400c30c72412400c30843001811020843001811021013013001001013013001001013013001001013013001001043013001001043013001001023013001001023013001000811821800800811821800801023013001001023013001001043013001001043013001000882800860470871402801451860c81800c01860c81800c00c92432400c60c92432400c60440852c00820831432811401023003011001023003011000440832c00810891472811400c32432400c00c32432400c01023003011011023003011010c92432400c60c92432400c60820c31802c00831432811401052051042001052051042001093003011071093003011071093003011071093003011071013013001001013013001001860c11800c01860c11800c01860c11800c01860c11800c00883001851070883001851071023003011001023003011000c92432400c60c92432400c60440882c00820831422811400823001811010823001811010c72412400c30c72412400c31041402811410c82422400c31840c41800c31840c41800c304a0c80c004804a0c80c00481021842431000c32432400c01033003011021033003011020880c31832c00871442801460c32432400c00c32432400c0
    else
      if p < 16 then
        if p < 15 then
          0x1093013001081093013001080430823c00412843c018014110b30330010810b30330010810830030110610830030110608a0ca1832801492801470891093013001081093013001081023003011001023003011000440833c008108a14728514010130130010010130130010008b2401881491083003021061013013001001013013001001093003011071093003011070c22410c30400833031801001093013001081093013001081093013001081093013001081093013001061093013001061093013001061093013001061093013001051093013001051890cb1800c01890cb1800c008214208304010330330010004d3c008b04b1491893c028104d3c008b04b1491893c028104d3c008b04b1491893c02811060c924514410b18930008904e08a14808b10b30330010808c3c008a04a14a28014308310b30330010a10b30330010a04e0c92450ca10b18930008a10b30330010710b30330010704e08a14808b10b30330010808c3c008a04a14a28014308310b30330010a10b30330010a04e0c92450ca10b18930008a10b30330010710b3033001070c32422400c00c32422400c01093013001071093013001071082401821060c92432400c608924408704704c1870c70800c82402420c50c82402420c50891850870470491850c008008a18618108008a1861810801093013001081093013001081093013001081093013001081093013001081093013001082051052001042051052001040c72412400c40c72412400c408a30018410408a3001841040c72412400c40c72412400c40450842c10820c324324004008b18708904904c1870c90800410ca0c00400410ca0c00401093013001081093013001082841850c108208314228414004c08834008008b3010c810004c08834008208b3010c81001083003011071083003011071083003011071083003011070890c91862c10881402811471013013001001013013001000c91860c81800c91860c81800440832c008108514228114010930030110710930030110708b34008904908814028314204508424008208b0c31800401023013001011023013001011023013001001023013001001013013001001013013001001013013001001013013001001013013001001013013001000810c01802c00821472811400c61860c01800c61860c018004308218008008b0c11800401093003011071093003011071093003011071093003011071023003011001023003011000c92432400c60c92432400c60440832c00810891472811401023003011001023003011000c92432400c60c92432400c61023003011011023003011010c92432400c60c92432400c60c32432400c00c32432400c01860c81800c01860c81800c014818024208110530030210108430018110208430018110208330018110208330018110208230018110108230018110108b3400830401090c23000800821881800800821881800800812451801401043003021021023013001001023013001001023013001001023013001001043013001001043013001001013013001001013013001001013013001001013013001001033003011011033003011011013013001001013013001001013013001001013013001001013013001001013013001001013013001001013013001001013013001001013013001001043003011001043003011002841850c10820831422841400890c91862c10881402811471013013001001013013001000c91860c81800c91860c818004c08834008208b3010c810004c08834008008b3010c81001083003011071083003011071083003011071083003011071093003011071093003011070440832c008108514228114008b34008904908814028314204508424008208b0c318004008a30018410408a3001841040c72412400c40c72412400c40c72412400c40c72412400c42051052001042051052001040410ca0c00400410ca0c00400450842c10820c324324004008b18708904904c1870c9080109301300108109301300108083300181102083300181102148180242081105300302101084300181102084300181102109300301107109300301107109300301107109300301107102300301100102300301100
        else
          0xc72412400c60c72412400c60882410860460491840c60801013013001001013013001001013013001001013013001001023013001001023013001001023013001011023013001011890cb1800c01890cb1800c004c08834008008b3010c81001423c13c01401423c13c014008218818008008218818008010330430010010330430010004e0c92450ca10b18930008a1423c03c11411423c03c114110c30430010910c30430010908b2431881411093003021051093003011051093003011052841850c108208314228414014a3c03c114914a3c03c114910b30330010a10b30330010a10b30330010710b3033001071023033001001023033001001433c13c01411433c13c01410410cd0c00400410cd0c004010430330010010430330010010130330010010130330010010330330010010330330010010b30030310710b30030310714a3c13c014814a3c13c01480c22410c304008330318010010b30330010810b30330010814b3c13c014914b3c13c014914b3c13c014a14b3c13c014a14b3c13c014a14b3c13c014a14b3c13c014914b3c13c014910b30330010810b3033001081083003011061083003011060430823c00412843c018014110930130010810930130010810930130010810930130010808a0ca18328014928014708910930130010510930130010510930130010610930130010610b30030310710b3003031070430823c00412843c01801411093013001081093013001080430823c00412843c01801411013013001001013013001001860c11800c01860c11800c010b30330010910b3033001091093013001081093013001081093013001081093013001081093013001051093013001051093013001061093013001061093013001061093013001060c22410c304008330318010008b2401881491083003021061013013001001013013001000440833c008108a1472851401023003011001023003011001013013001001013013001001093003011071093003011071013033001001013033001001043033001001043033001001043003031001043003031001043003011001043003011001033033001001033033001001013013001001013013001001013013001001013013001001013013001001013013001001013013001001013013001001013013001001013013001001013013001001013013001001033003011011033003011011043013001001043013001001023013001001023013001001023013001001023013001000821881800800821881800801021842431000c32432400c00812451801401043003021020c72412400c50c72412400c51023033001001023033001001462410c31050843031801001023003011011023003011011481802420811053003021010410ca0c00400410ca0c004008b34008904908814028314204c08834008208b3010c81001890cb1800c01890cb1800c008214208304010330330010004d3c008b04b1491893c028104d3c008b04b1491893c028104d3c008b04b1491893c02811060c924514410b1893000890c72412400c50c72412400c51023033001001023033001001013033001001013033001001043033001001043033001001033033001001033033001001013013001001013013001001013013001001013013001001043003031001043003031001043003011001043003011000821881800800821881800801013013001001013013001001013013001001013013001001043013001001043013001001023013001001023013001001023013001001023013001001013013001001013013001001013013001001013013001001033003011011033003011011021842431000c32432400c00812451801401043003021020410ca0c00400410ca0c00401462410c310508430318010010230030110110230030110114818024208110530030210104c08834008208b3010c810008b3400890490881402831421093013001051093013001051093013001061093013001061093013001081093013001080430823c00412843c018014110b30030310710b3003031070430823c00412843c018014110b30330010910b3033001091013013001001013013001001860c11800c01860c11800c0
      else
        if p < 17 then
          0x1832404800c01832404800c01802434800c01802434800c00cf4802491890cf4802491890cf48024618c0cf48024618c0cf48024918c0cf48024918c0410cd0c00400410cd0c00401812414800c01812414800c00ce4802491860ce48024918618c0ce1800c018c0ce1800c00ce48024918c0ce48024918c1842414800c01842414800c00cf4802481880cf4802481880cf4802481880cf4802481880c72402410c50c72402410c54803011811000c04802430801832404800c01832404800c00cf4802491890cf4802491890430822400800880c618004108218b18008008218b18008010e18b3054800902464800cf1812414800c01812414800c00410cd0c00400410cd0c00400cf48024818b0cf48024818b1423c13c01401423c13c01400c14802401800c14802401800c14802401800c14802401800c14802401800c14802401801802404800c01802404800c01862404800c11862404800c11832404800c01832404800c01802434800c01802434800c00cf4802491890cf4802491891822414800c11822414800c10cf48024618c0cf48024618c0cf48024918c0cf48024918c1093013001081093013001080c43c23c13c00c43c23c13c00ca3c03c13c20ca3c03c13c21842414800c01842414800c01842414800c01842414800c01832404800c01832404800c01822404800c01822404800c00ce4802491860ce48024918618c0ce1800c018c0ce1800c00ce48024918c0ce48024918c1842414800c01842414800c00cf4802481880cf4802481880cf4802481880cf4802481880ce48024918c0ce48024918c0ce48024918c0ce48024918c0ce48024818a0ce48024818a0cf48024918a0cf48024918a0cf4802481880cf4802481880cf4802491890cf4802491890ce48024818a0ce48024818a0ce48024918c0ce48024918c0ce48024918c0ce48024918c0cf48024918a0cf48024918a0cf4802491890cf4802491890cf4802481880cf4802481880821420830401033033001000c72402410c40c72402410c40c22410c30400833031801001013033001001013033001001043033001001043033001000410cd0c00400410cd0c004010230330010010230330010020510520010420510520010410930130010810930130010814a3c03c114914a3c03c11492841850c10820831422841401423c13c01401423c13c01401890cb1800c01890cb1800c008218b18008008218b18008010c30430010910c30430010910930130010810930130010820510520010420510520010414a3c03c114914a3c03c11492841850c10820831422841400c72402410c40c72402410c40c22410c30400833031801000410cd0c00400410cd0c00401043033001001043033001001013033001001013033001001023033001001023033001001890cb1800c01890cb1800c01423c13c01401423c13c014008214208304010330330010008218b18008008218b18008010c30430010910c3043001090c43c23c13c00c43c23c13c00ca3c03c13c20ca3c03c13c20c43c23c13c00c43c23c13c00ca3c03c13c20ca3c03c13c210c30430010910c30430010910930030110510930030110508b24318814110930030210510330430010010330430010004e0c92450ca10b18930008a1423c03c11411423c03c114110b30330010710b30330010710b30330010a10b30330010a14a3c03c114914a3c03c11492841850c10820831422841400c72412400c60c72412400c60882410860460491840c60801023013001001023013001001023013001011023013001011013013001001013013001001013013001001013013001001890cb1800c01890cb1800c004c08834008008b3010c81000c72412400c60c72412400c61413c13c01401413c13c01400821881800800821881800801423c13c01401423c13c01400410cd0c00400410cd0c00401023033001001023033001001433c13c01411433c13c014110330330010010330330010010430330010010430330010010130330010010130330010014a3c13c014814a3c13c01480c22410c304008330318010010b30030310710b30030310710b30330010810b3033001080c72412400c60c72412400c61413c13c01401413c13c0140
        else
          if p < 18 then
            0x815000820401022825001401012815002801012815002800ce48024918c0ce48024918c05309050009114f50028810e0815000820401022825001400c14802401800c14802401800835000820401022825001401802404800c01802404800c005309050009114f50028810e1862404800c11862404800c11832404800c01832404800c01802434800c01802434800c00cf4802491890cf4802491890cf48024618c0cf48024618c0cf48024918c0cf48024918c0815000820401022825001400ce4802491860ce48024918618c0ce1800c018c0ce1800c00ce48024918c0ce48024918c10f28950028a10f28950028a1842414800c01842414800c00cf4802481880cf4802481881842414800c01842414800c01822404800c01822404800c005309050008f14f50028810e1012815002801012815002800ce48024918c0ce48024918c08b2401881491083003021061822414800c11822414800c10815000820401022825001400cf4802481880cf4802481881842414800c01842414800c010f28950028a10f28950028a0ce48024918c0ce48024918c18c0ce1800c018c0ce1800c00ce4802491860ce4802491860815000820401022825001400cf48024918c0cf48024918c0cf48024618c0cf48024618c0cf4802491890cf4802491891802434800c01802434800c01832404800c01832404800c01862404800c11862404800c105309050009114f50028810e1802404800c01802404800c00835000820401022825001400c14802401800c148024018008150008204010228250014005309050009114f50028810e1842414800c01842414800c01822404800c01822404800c00cf4802491890cf48024918910e18b3054800902464800cf05309050008f14f50028810e1433c13c01411433c13c01410cf4802491890cf4802491890ce48024918c0ce48024918c0cf4802481880cf4802481881842414800c01842414800c00ce48024918c0ce48024918c18c0ce1800c018c0ce1800c00ce4802491860ce4802491861822404800c01822404800c01842414800c01842414800c00ca3c03c13c20ca3c03c13c20c43c23c13c00c43c23c13c00cf48024918c0cf48024918c0cf48024618c0cf48024618c0cf4802491890cf4802491891802434800c01802434800c01832404800c01832404800c01862404800c11862404800c11802404800c01802404800c00c14802401800c14802401800c14802401800c14802401800c14802401800c14802401801812414800c01812414800c008218b18008008218b1800801822414800c11822414800c14803011811000c04802430801822404800c01822404800c01842414800c01842414800c00ca3c03c13c20ca3c03c13c20c43c23c13c00c43c23c13c00cf4802481880cf4802481881842414800c01842414800c00ce48024918c0ce48024918c18c0ce1800c018c0ce1800c00ce4802491860ce48024918608218b18008008218b1800800cf48024918c0cf48024918c0cf48024618c0cf48024618c0cf4802491890cf4802491891802434800c01802434800c00c14802401800c14802401801832404800c01832404800c01862404800c11862404800c11802404800c01802404800c00c14802401800c14802401800c14802401800c14802401801812414800c01812414800c00cf4802491890cf4802491890ce48024918c0ce48024918c1433c13c01411433c13c01414803011811000c04802430801822414800c11822414800c11093013001081093013001081832404800c01832404800c01822404800c01822404800c01842414800c01842414800c01842414800c01842414800c00ca3c03c13c20ca3c03c13c20c43c23c13c00c43c23c13c00430822400800880c618004108218b18008008218b18008010e18b3054800902464800cf0c72402410c50c72402410c54803011811000c04802430801832404800c01832404800c00cf4802491890cf4802491891822414800c11822414800c10cf48024818b0cf48024818b1423c13c01401423c13c01400c14802401800c14802401800c14802401800c14802401800c14802401800c14802401801802404800c01802404800c01862404800c11862404800c1
          else
            0x6c0a6b400ab2a3b404983d806c0a6b400ab2a3b404983d806c0a6b400ab2a3b404983d806c0a6b400ab2a3b404983d8081b400830403c4481b40280080b400850403c6483b4028006c0a6b400ab2a3b404983d8081b400830403c4481b40280080b400850403c6483b4028006c0a6b400ab2a3b404983d806c0a8b400aa2a3b4049a3da06c0a8b400aa2a3b4049a3da1983cf7803ce1983cf7803ce1983cf7803ce1983cf7803ce1953cc7803cf1953cc7803cf1983cf7803cd1983cf7803cd1953cc7803cf1953cc7803cf1983cf7803cd1983cf7803cd1833c37803c01833c37803c03c67803c01803c67803c01803c27803c01803c27803c01803c17803c01803c17803c01801983cf7803cd1983cf7803cd1983cf7803ce1983cf7803ce3c17803c01803c17803c01801983cf7803ce1983cf7803ce1963cd7803cf1963cd7803cf1823c27803c01823c27803c03c17803c01803c17803c01803c27803c01803c27803c01803c17803c01803c17803c01801983cf7803cd1983cf7803cd1983cf7803ce1983cf7803ce1983cf7803ce1983cf7803ce1833c37803c01833c37803c03c67803c01803c67803c01801823c27803c01823c27803c01963cd7803cf1963cd7803cf1953cc7803cf1953cc7803cf1983cf7803c91983cf7803c91983cf7803c91983cf7803c91953cc7803cf1953cc7803cf10f28950028a10f28950028a10f28950028a10f28950028a0450846000820c31c25435400450846000820c31c25435400450846000820c31c25435400450846000820c31c25435400946000920520d21cf5405430946000920520d21cf5405430450846000820c31c25435400450846000820c31c25435400946000920520d21cf5405430946000920520d21cf5405430cf4802491890cf4802491891812414800c01812414800c01012815002801012815002801812414800c01812414800c01012815002801012815002800cf4802491890cf48024918910b30030310710b3003031071433c13c01411433c13c014110f28950028a10f28950028a1012815002801012815002801433c13c01411433c13c014110f28950028a10f28950028a10128150028010128150028010b30030310710b3003031070cf4802491890cf48024918910e18b3054800902464800cf08b2401881491083003021061822414800c11822414800c1

private def witness (j : ℕ) : ℕ :=
  (witnessPage (j/128) >>> (96*(j%128))) &&& 79228162514264337593543950335

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem search_ok : walk84 positions entry 2376 47 0 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rows_ok : scan84 (fun j => if j < 2376 then row84 entry witness j else true) 12 0 = true := by decide +kernel

/-- Forty-eight terms with at most three distinct values are constant if all
consecutive averages of at most forty-five terms are squares. -/
theorem three_values :
  ∀ (a : ℕ → ℤ) (A B C : ℤ), A ≠ B → A ≠ C → B ≠ C →
    (∀ i < 48, a i = A ∨ a i = B ∨ a i = C) →
    (∀ s k : ℕ, 1 ≤ k → k ≤ 45 → s+k ≤ 48 →
      ∃ m : ℤ, (∑ i ∈ range k, a (s+i)) = (k:ℤ)*m^2) →
    ∀ i < 48, a i = a 47 :=
  ternary84 (proveCover four_sq_equal positions entry witness search_ok rows_ok)

end TestTernary

theorem OMA.solution : OMA.R_mo_152689_R1_H1_R1.H1 := TestTernary.three_values
