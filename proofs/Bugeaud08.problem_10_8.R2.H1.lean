import OMAReductions.R_Bugeaud08_problem_10_8_R2

-- Proof of step Bugeaud08.problem_10_8.R2.H1:
-- Exact p-adic norm cancellation, nonnegativity and upper bound, rational elimination,
-- and fundamental-domain folding into (0, 1 / 2) \ ℚ.

private lemma padicNorm_pow_prime (p k : ℕ) (hp : p.Prime) :
    (p : ℚ) ^ k * padicNorm p ((p : ℚ) ^ k) = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  induction k with
  | zero =>
    rw [pow_zero, padicNorm.one, mul_one]
  | succ k ih =>
    rw [pow_succ, padicNorm.mul, padicNorm.padicNorm_p_of_prime]
    calc ((p : ℚ) ^ k * (p : ℚ)) * (padicNorm p ((p : ℚ) ^ k) * (p : ℚ)⁻¹)
        = ((p : ℚ) ^ k * padicNorm p ((p : ℚ) ^ k)) * ((p : ℚ) * (p : ℚ)⁻¹) := by ring
      _ = 1 * 1 := by rw [ih, mul_inv_cancel₀ hp0]
      _ = 1 := mul_one 1

private lemma mul_padicNorm_eq_nat (p k m : ℕ) (hp : p.Prime) (hndvd : ¬ p ∣ m) :
    ((p ^ k * m : ℕ) : ℚ) * padicNorm p ((p ^ k * m : ℕ) : ℚ) = (m : ℚ) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hm : padicNorm p (m : ℚ) = 1 := (padicNorm.nat_eq_one_iff m).mpr hndvd
  rw [Nat.cast_mul, padicNorm.mul, hm, mul_one, Nat.cast_pow]
  calc ((p : ℚ) ^ k * (m : ℚ)) * padicNorm p ((p : ℚ) ^ k)
      = ((p : ℚ) ^ k * padicNorm p ((p : ℚ) ^ k)) * (m : ℚ) := by ring
    _ = 1 * (m : ℚ) := by rw [padicNorm_pow_prime p k hp]
    _ = (m : ℚ) := one_mul (m : ℚ)

private lemma distToNearestInt_intCast (z : ℤ) : distToNearestInt (z : ℝ) = 0 := by
  unfold distToNearestInt
  rw [round_intCast, sub_self, abs_zero]

private lemma distToNearestInt_add_int (x : ℝ) (z : ℤ) :
    distToNearestInt (x + (z : ℝ)) = distToNearestInt x := by
  unfold distToNearestInt
  rw [round_add_intCast]
  congr 1
  push_cast
  ring

private lemma distToNearestInt_sub_int (x : ℝ) (z : ℤ) :
    distToNearestInt (x - (z : ℝ)) = distToNearestInt x := by
  unfold distToNearestInt
  rw [round_sub_intCast]
  congr 1
  push_cast
  ring

private lemma distToNearestInt_neg (x : ℝ) : distToNearestInt (-x) = distToNearestInt x := by
  unfold distToNearestInt
  apply le_antisymm
  · calc |-x - ↑(round (-x))|
        ≤ |-x - ↑(-round x)| := round_le (-x) (-round x)
      _ = |-(x - ↑(round x))| := by
          congr 1
          push_cast
          ring
      _ = |x - ↑(round x)| := abs_neg _
  · calc |x - ↑(round x)|
        ≤ |x - ↑(-round (-x))| := round_le x (-round (-x))
      _ = |-(-x - ↑(round (-x)))| := by
          congr 1
          push_cast
          ring
      _ = |-x - ↑(round (-x))| := abs_neg _

private lemma distToNearestInt_int_sub (z : ℤ) (x : ℝ) :
    distToNearestInt ((z : ℝ) - x) = distToNearestInt x := by
  rw [show (z : ℝ) - x = -x + (z : ℝ) by ring, distToNearestInt_add_int, distToNearestInt_neg]

theorem OMA.solution : OMA.R_Bugeaud08_problem_10_8_R2.H1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro p k m hp hndvd
    have hq := congrArg (fun x : ℚ => (x : ℝ)) (mul_padicNorm_eq_nat p k m hp hndvd)
    simpa only [Rat.cast_mul, Rat.cast_natCast] using hq
  · intro p q t hp
    haveI : Fact p.Prime := ⟨hp⟩
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    have hd0 : 0 ≤ distToNearestInt t := distToNearestInt_nonneg t
    have hpn0 : (0 : ℝ) ≤ (padicNorm p (q : ℚ) : ℝ) :=
      Rat.cast_nonneg.mpr (padicNorm.nonneg (q : ℚ))
    have hpn1 : (padicNorm p (q : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) :=
      Rat.cast_le.mpr (padicNorm.of_nat q)
    rw [Rat.cast_one] at hpn1
    refine ⟨mul_nonneg (mul_nonneg hq0 hpn0) hd0, ?_⟩
    have h1 : (q : ℝ) * (padicNorm p (q : ℚ) : ℝ) ≤ (q : ℝ) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hpn1 hq0
    exact mul_le_mul_of_nonneg_right h1 hd0
  · intro ξ
    by_cases hirr : Irrational ξ
    · right
      let f : ℝ := Int.fract ξ
      have hf_eq : f = ξ - (⌊ξ⌋ : ℝ) := (Int.self_sub_floor ξ).symm
      have hf_irr : Irrational f := by
        rw [hf_eq]
        exact hirr.sub_intCast ⌊ξ⌋
      have hf_nonneg : 0 ≤ f := Int.fract_nonneg ξ
      have hf_lt_one : f < 1 := Int.fract_lt_one ξ
      have hf_ne_zero : f ≠ 0 := by
        intro h
        exact hf_irr.ne_rat 0 (by rw [Rat.cast_zero]; exact h)
      have hf_pos : 0 < f := lt_of_le_of_ne hf_nonneg hf_ne_zero.symm
      have hf_ne_half : f ≠ 1 / 2 := by
        intro h
        exact hf_irr.ne_rational 1 2 (by push_cast; exact h)
      rcases lt_or_gt_of_ne hf_ne_half with hlt | hgt
      · refine ⟨f, hf_pos, hlt, hf_irr, fun q => ?_⟩
        have hsub : (q : ℝ) * f = (q : ℝ) * ξ - (((q : ℤ) * ⌊ξ⌋ : ℤ) : ℝ) := by
          rw [hf_eq]
          push_cast
          ring
        rw [hsub]
        exact distToNearestInt_sub_int ((q : ℝ) * ξ) ((q : ℤ) * ⌊ξ⌋)
      · have h1f_irr : Irrational (1 - f) := by
          have h := hf_irr.intCast_sub 1
          rwa [Int.cast_one] at h
        refine ⟨1 - f, by linarith, by linarith, h1f_irr, fun q => ?_⟩
        have hsub : (q : ℝ) * (1 - f) = (((q : ℤ) * (1 + ⌊ξ⌋) : ℤ) : ℝ) - (q : ℝ) * ξ := by
          rw [hf_eq]
          push_cast
          ring
        rw [hsub]
        exact distToNearestInt_int_sub ((q : ℤ) * (1 + ⌊ξ⌋)) ((q : ℝ) * ξ)
    · left
      obtain ⟨r, rfl⟩ := exists_rat_of_not_irrational hirr
      refine ⟨r.den, Nat.succ_le_of_lt r.den_pos, ?_⟩
      have hmul : (r.den : ℝ) * (r : ℝ) = (r.num : ℝ) := by
        rw [Rat.cast_def]
        exact mul_div_cancel₀ (r.num : ℝ) (Nat.cast_ne_zero.mpr r.den_ne_zero)
      rw [hmul]
      exact distToNearestInt_intCast r.num
