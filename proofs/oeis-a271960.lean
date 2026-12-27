import OMAStatements.S_oeis_a271960

open OMA.S_oeis_a271960 PowerSeries

private lemma coeff_subst_mul (A F K : PowerSeries ℚ) (hA : constantCoeff A = 0) (n : ℕ) :
    coeff n (subst A F * K) = ∑ j ∈ Finset.range (n + 1), coeff j F * coeff n (A ^ j * K) := by
  have hlow (m j : ℕ) (hm : m < j) : coeff m (A ^ j) = 0 := by
    obtain ⟨U, rfl⟩ := X_dvd_iff.mpr hA
    simp [mul_pow, coeff_X_pow_mul', Nat.not_le.mpr hm]
  calc coeff n (subst A F * K)
      = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          (∑ j ∈ Finset.range (n + 1), coeff j F * coeff p.1 (A ^ j)) * coeff p.2 K := by
        rw [coeff_mul]
        refine Finset.sum_congr rfl fun p hp => congrArg (· * coeff p.2 K) ?_
        rw [coeff_subst' (HasSubst.of_constantCoeff_zero hA)]
        simp only [smul_eq_mul]
        exact finsum_eq_sum_of_support_subset _ fun j hj => Finset.mem_range.mpr <| by
          by_contra h
          have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          exact hj (by simp [hlow p.1 j (by omega)])
    _ = _ := by
        simp_rw [Finset.sum_mul, coeff_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma diagonal (A h : PowerSeries ℚ) (hA : constantCoeff A = 0) (hh : h * A = X) (m : ℕ) :
    coeff m (derivative ℚ A * h ^ (m + 1)) = if m = 0 then 1 else 0 := by
  have hd : derivative ℚ h * A + h * derivative ℚ A = 1 := by
    simpa only [Derivation.leibniz, derivative_X, smul_eq_mul, mul_comm, add_comm] using
      congrArg (derivative ℚ) hh
  cases m with
  | zero => simpa [hA, mul_comm, coeff_zero_eq_constantCoeff] using congrArg constantCoeff hd
  | succ m =>
    have he : C (m + 1 : ℚ) * (derivative ℚ A * h ^ (m + 2)) +
        X * derivative ℚ (h ^ (m + 1)) = C (m + 1 : ℚ) * h ^ (m + 1) := by
      rw [derivative_pow]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one]
      calc _ = (m + 1) * h ^ (m + 1) * (derivative ℚ h * A + h * derivative ℚ A) := by
              rw [← hh]; ring
        _ = _ := by rw [hd]; ring
    have hc := congrArg (coeff (m + 1)) he
    rw [map_add, coeff_C_mul, coeff_C_mul, coeff_succ_X_mul, coeff_derivative] at hc
    have hm : (m + 1 : ℚ) ≠ 0 := by positivity
    simpa using (mul_eq_zero.mp (show (m + 1 : ℚ) * coeff (m + 1) (derivative ℚ A * h ^ (m + 2)) = 0
      by linarith)).resolve_left hm

private lemma vanishing (B O : PowerSeries ℚ) (hBO : B = O + C (-2) * X ^ 2)
    (hO : rescale (-1 : ℚ) O = -O) (hsq : O ^ 2 = subst (X ^ 2 : PowerSeries ℚ) B) :
    ∀ r s d : ℕ, s < 2 ^ r → 0 < d → coeff (2 * s + 2 ^ r * d) (B ^ s) = 0 := by
  intro r; induction r with
  | zero =>
    intro s d hs hd
    have : s = 0 := by simpa using hs
    subst s; simp [coeff_one, hd.ne']
  | succ r ih =>
    intro s d hs hd
    rw [hBO, add_pow, map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjs : j ≤ s := by simpa using hj
    have he : O ^ j * (C (-2) * X ^ 2) ^ (s - j) * (s.choose j : PowerSeries ℚ) =
        C ((-2) ^ (s - j) * (s.choose j : ℚ)) * (O ^ j * X ^ (2 * (s - j))) := by
      simp only [mul_pow, ← pow_mul, map_mul, map_pow, map_natCast]; ring
    rw [he, coeff_C_mul, show 2 * s + 2 ^ (r + 1) * d =
        (2 * j + 2 ^ (r + 1) * d) + 2 * (s - j) by omega, coeff_mul_X_pow]
    suffices coeff (2 * j + 2 ^ (r + 1) * d) (O ^ j) = 0 by rw [this, mul_zero]
    rcases Nat.even_or_odd j with ⟨i, hi⟩ | hjO
    · have hir : i < 2 ^ r := by rw [pow_succ] at hs; omega
      rw [show j = 2 * i by omega, pow_mul, hsq, ← subst_pow (HasSubst.X_pow (by omega : 2 ≠ 0)),
        show 2 * (2 * i) + 2 ^ (r + 1) * d = 2 * (2 * i + 2 ^ r * d) by rw [pow_succ]; ring,
        coeff_subst_X_pow (by omega : 2 ≠ 0), if_pos (dvd_mul_right 2 _),
        Nat.mul_div_right _ (by omega)]
      simpa using ih i d hir hd
    · have hm : Even (2 * j + 2 ^ (r + 1) * d) := ⟨j + 2 ^ r * d, by rw [pow_succ]; ring⟩
      have h1 := congrArg (coeff (2 * j + 2 ^ (r + 1) * d)) (map_pow (rescale (-1 : ℚ)) O j)
      rw [coeff_rescale, hO, hm.neg_one_pow, one_mul, neg_pow O j, hjO.neg_one_pow,
        neg_one_mul, map_neg] at h1
      linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a271960.main := by
  intro A h hA hA1 heq hh n k hk
  let : Invertible (coeff 1 A) := by rw [hA1]; exact invertibleOne
  set B := substInv A
  have hB : constantCoeff B = 0 := constantCoeff_substInv A
  have hB1 : coeff 1 B = 1 := by rw [coeff_one_substInv, invOf_eq_inv, hA1, inv_one]
  have hAB : subst B A = X := subst_substInv_right A hA
  have hBA : subst A B = X := subst_substInv_left A hA
  have hAs := HasSubst.of_constantCoeff_zero hA
  have hBs := HasSubst.of_constantCoeff_zero hB
  let O := B + C 2 * X ^ 2
  have hsq : O ^ 2 = subst (X ^ 2 : PowerSeries ℚ) B := by
    have hback : subst (A ^ 2) B = (X + 2 * A ^ 2) ^ 2 := by
      have hTs : HasSubst ((X + 2 * A ^ 2) ^ 2) := HasSubst.of_constantCoeff_zero' (by simp [hA])
      nth_rw 1 [heq]; rw [← subst_comp_subst_apply hAs hTs, hBA, subst_X hTs]
    have ht := congrArg (subst B) hback
    rw [subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' (by simp [hA])) hBs,
      subst_pow hBs, hAB, subst_pow hBs, subst_add hBs, subst_X hBs, subst_mul hBs,
      subst_pow hBs, hAB, show subst B (2 : PowerSeries ℚ) = C 2 by
        rw [show (2 : PowerSeries ℚ) = C 2 by simp only [map_ofNat], subst_C]; rfl] at ht
    exact ht.symm
  have hodd : rescale (-1 : ℚ) O = -O := by
    have hrs : rescale (-1 : ℚ) (subst (X ^ 2 : PowerSeries ℚ) B) = subst (X ^ 2) B := by
      ext m; rw [coeff_rescale, coeff_subst_X_pow (by omega : 2 ≠ 0)]
      split_ifs with hm
      · rw [(even_iff_two_dvd.mpr hm).neg_one_pow, one_mul]
      · simp
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow, hsq, hrs] :
        (rescale (-1 : ℚ) O) ^ 2 = O ^ 2) with he | he
    · have hc := congrArg (coeff 1) he
      have h1 : coeff 1 O = 1 := by norm_num [O, coeff_C_mul, coeff_X_pow, hB1]
      rw [coeff_rescale, h1] at hc; norm_num at hc
    · exact he
  set N := 2 ^ n
  set q := 2 ^ k
  have hpow : 2 ^ (k + 1) < N := Nat.pow_lt_pow_right (by omega) (by omega)
  obtain ⟨e, he⟩ : 2 ^ (k + 1) ∣ N := pow_dvd_pow 2 (by omega)
  have hv := vanishing B O (by dsimp [O]; rw [map_neg]; ring) hodd hsq (k + 1) q (e - 1)
    (by dsimp [q]; rw [pow_succ]; linarith [Nat.two_pow_pos k])
    (by by_contra hz; have : e ≤ 1 := by omega
        have : N ≤ 2 ^ (k + 1) := by rw [he]; nlinarith [Nat.one_le_two_pow (n := k + 1)]
        omega)
  have hidx : 2 * q + 2 ^ (k + 1) * (e - 1) = N := by
    rw [show 2 * q = 2 ^ (k + 1) by rw [pow_succ]; ring, Nat.mul_sub_left_distrib, mul_one, ← he]
    omega
  rw [hidx] at hv
  have hqpos : 0 < q := by positivity
  have hqN : q ≤ N := by omega
  have hN1 : N - 1 + 1 = N := by omega
  have hlag := by
    have h0 := coeff_subst_mul A (derivative ℚ (B ^ q)) (derivative ℚ A * h ^ N) hA (N - 1)
    rw [← mul_assoc, ← derivative_subst hAs, subst_pow hAs, hBA, derivative_pow, derivative_X,
      mul_one, mul_assoc, show (q : PowerSeries ℚ) = C (q : ℚ) by simp, coeff_C_mul,
      coeff_X_pow_mul', if_pos (by omega), show N - 1 - (q - 1) = N - q by omega] at h0
    rw [Finset.sum_eq_single (N - 1)] at h0
    · have hw : coeff (N - 1) (A ^ (N - 1) * (derivative ℚ A * h ^ N)) = 1 := by
        rw [show A ^ (N - 1) * (derivative ℚ A * h ^ N) =
            X ^ (N - 1) * (derivative ℚ A * h) by
          rw [show h ^ N = h ^ (N - 1) * h by rw [← pow_succ, hN1], ← hh, mul_pow]; ring,
          coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]
        simpa using diagonal A h hA hh 0
      rw [hw, mul_one, coeff_derivative, show ((N - 1 : ℕ) : ℚ) + 1 = N by exact_mod_cast hN1] at h0
      exact h0
    · intro j hj hjn
      have hjl : j ≤ N - 1 := by simpa using hj
      have hw : coeff (N - 1) (A ^ j * (derivative ℚ A * h ^ N)) = 0 := by
        rw [show A ^ j * (derivative ℚ A * h ^ N) =
            X ^ j * (derivative ℚ A * h ^ (N - 1 - j + 1)) by
          rw [show h ^ N = h ^ j * h ^ (N - 1 - j + 1) by rw [← pow_add]; congr 1; omega,
            ← hh, mul_pow]; ring,
          coeff_X_pow_mul', if_pos hjl, diagonal A h hA hh, if_neg (by omega)]
      rw [hw, mul_zero]
    · simp
  rw [hN1, hv, zero_mul] at hlag
  exact (mul_eq_zero.mp hlag).resolve_left (by positivity)
