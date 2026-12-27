import OMAReductions.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1

-- Credit: @xterLeVrai
-- Original proof: @justinehler

theorem OMA.solution : OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  let N (a b c : ℤ) := a ^ 3 + 3 * b ^ 3 + 9 * c ^ 3 - 9 * a * b * c
  intro u v w d hd_sf hd_gt1 hd_mod hd_eq
  set A : ℤ := u ^ 2 - 3 * v * w
  set B : ℤ := 3 * w ^ 2 - u * v
  set C : ℤ := v ^ 2 - u * w
  have hA2 : A ^ 2 - 3 * B * C = u * (d : ℤ) := by
    rw [hd_eq]; dsimp [A, B, C]; ring
  have hC2 : 3 * C ^ 2 - A * B = v * (d : ℤ) := by
    rw [hd_eq]; dsimp [A, B, C]; ring
  have hB2 : B ^ 2 - A * C = w * (d : ℤ) := by
    rw [hd_eq]; dsimp [A, B, C]; ring
  have hcop_nat : Nat.Coprime B.natAbs d := by
    by_contra hnc
    have hgcd_ne : Nat.gcd B.natAbs d ≠ 1 := hnc
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hgcd_ne
    have hpB_nat : p ∣ B.natAbs := dvd_trans hpg (Nat.gcd_dvd_left _ _)
    have hpd_nat : p ∣ d := dvd_trans hpg (Nat.gcd_dvd_right _ _)
    have hpB : (p : ℤ) ∣ B := Int.natCast_dvd.mpr hpB_nat
    have hpd : (p : ℤ) ∣ (d : ℤ) := Int.natCast_dvd_natCast.mpr hpd_nat
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hp_not_dvd_3 : ¬ ((p : ℤ) ∣ 3) := by
      intro h
      have he : p = 3 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp
        (Int.natCast_dvd_natCast.mp h)
      subst p
      omega
    have hpA : (p : ℤ) ∣ A := by
      have hA2_dvd : (p : ℤ) ∣ A ^ 2 := by
        have heq : A ^ 2 = u * (d : ℤ) + 3 * B * C := by linarith [hA2]
        rw [heq]
        exact dvd_add (dvd_mul_of_dvd_right hpd u) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpB 3) C)
      exact hp_int.dvd_of_dvd_pow hA2_dvd
    have hpC : (p : ℤ) ∣ C := by
      have h3C2_dvd : (p : ℤ) ∣ 3 * C ^ 2 := by
        have heq : 3 * C ^ 2 = v * (d : ℤ) + A * B := by linarith [hC2]
        rw [heq]
        exact dvd_add (dvd_mul_of_dvd_right hpd v) (dvd_mul_of_dvd_right hpB A)
      rcases hp_int.dvd_or_dvd h3C2_dvd with h3 | hC2_dvd
      · exact (hp_not_dvd_3 h3).elim
      · exact hp_int.dvd_of_dvd_pow hC2_dvd
    obtain ⟨a', ha'⟩ := hpA
    obtain ⟨b', hb'⟩ := hpB
    obtain ⟨c', hc'⟩ := hpC
    obtain ⟨q, hq⟩ := hpd_nat
    have hpq_not_nat : ¬ (p ∣ q) := by
      rintro ⟨r, rfl⟩
      have hpp : p * p ∣ d := ⟨r, by rw [hq]; ring⟩
      exact hp.not_isUnit (hd_sf p hpp)
    have hpq_not : ¬ ((p : ℤ) ∣ (q : ℤ)) := fun h => hpq_not_nat (Int.natCast_dvd_natCast.mp h)
    have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hdq : (d : ℤ) = (p : ℤ) * (q : ℤ) := by exact_mod_cast hq
    -- The cofactor norm is d². A common prime divisor of A,B,C would
    -- contribute a third factor of p, contrary to squarefreeness of d.
    have he : (d : ℤ) ^ 2 = N A B C := by
      rw [hd_eq]; unfold N; dsimp [A, B, C]; ring
    have hq2 : (q : ℤ) ^ 2 = p * N a' b' c' := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hp0)
      rw [hdq, ha', hb', hc'] at he
      unfold N at he ⊢
      linear_combination he
    exact hpq_not (hp_int.dvd_of_dvd_pow (show (p : ℤ) ∣ (q : ℤ) ^ 2 from ⟨_, hq2⟩))
  have hB_ne : B ≠ 0 := by
    intro hB0
    rw [hB0, Int.natAbs_zero, Nat.coprime_zero_left] at hcop_nat
    omega
  refine ⟨hB_ne, ?_⟩
  intro s m hs
  have hcop_int : IsCoprime B (d : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr hcop_nat
  have hd_dvd_r : (d : ℤ) ∣ 2 * (m : ℤ) * A - 3 * C := by
    have hmul : B * (2 * (m : ℤ) * A - 3 * C) = (d : ℤ) * (A * s + u) := by
      linear_combination A * hs + hA2
    exact hcop_int.symm.dvd_of_dvd_mul_left ⟨A * s + u, hmul⟩
  have hd_dvd_t : (d : ℤ) ∣ 2 * (m : ℤ) * C - B := by
    have hmul : B * (2 * (m : ℤ) * C - B) = (d : ℤ) * (C * s - w) := by
      linear_combination C * hs - hB2
    exact hcop_int.symm.dvd_of_dvd_mul_left ⟨C * s - w, hmul⟩
  obtain ⟨r, hr⟩ := hd_dvd_r
  obtain ⟨t, ht⟩ := hd_dvd_t
  have hd0 : (d : ℤ) ≠ 0 := by omega
  have h1 : u * r + 3 * v * t + 3 * w * s = 2 * (m : ℤ) := by
    apply mul_left_cancel₀ hd0
    have hlin : u * A + 3 * v * C + 3 * w * B = (d : ℤ) := by
      rw [hd_eq]; dsimp [A, B, C]; ring
    have hlin3 : u * C + v * B + w * A = 0 := by dsimp [A, B, C]; ring
    linear_combination -u * hr - 3 * v * ht - 3 * w * hs + 2 * (m : ℤ) * hlin - 3 * hlin3
  have h2 : u * s + v * r + 3 * w * t = -1 := by
    apply mul_left_cancel₀ hd0
    have hlin : u * A + 3 * v * C + 3 * w * B = (d : ℤ) := by
      rw [hd_eq]; dsimp [A, B, C]; ring
    have hlin2 : u * B + v * A + 3 * w * C = 0 := by dsimp [A, B, C]; ring
    linear_combination -u * hs - v * hr - 3 * w * ht + 2 * (m : ℤ) * hlin2 - hlin
  have h3 : u * t + v * s + w * r = 0 := by
    apply mul_left_cancel₀ hd0
    have hlin2 : u * B + v * A + 3 * w * C = 0 := by dsimp [A, B, C]; ring
    have hlin3 : u * C + v * B + w * A = 0 := by dsimp [A, B, C]; ring
    linear_combination -u * ht - v * hs - w * hr + 2 * (m : ℤ) * hlin3 - hlin2
  refine ⟨r, t, h1, h2, h3, ?_⟩
  change (d : ℤ) * N r s t = _
  calc
    _ = N (u*r + 3*v*t + 3*w*s) (u*s + v*r + 3*w*t) (u*t + v*s + w*r) := by
      rw [hd_eq]; unfold N; ring
    _ = _ := by rw [h1, h2, h3]; unfold N; ring
