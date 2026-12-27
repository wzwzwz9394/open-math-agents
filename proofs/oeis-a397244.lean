import OMAStatements.S_oeis_a397244
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

-- Credit: @Volkopat (original proof and Fibbinary suffix lemmas)
-- Credit: @matteson (Frobenius formula)
-- Credit: @semyonfox (earlier shortening)
-- Credit: @StarrySky123123 (diagonal test and coefficient recurrence)
-- Source: https://oeis.org/A397244 (Paul D. Hanna)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/26866
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/128486

open PowerSeries

namespace OMA.P_oeis_a397244

open OMA.S_oeis_a397244

private lemma zmod2_ps_two : (2 : PowerSeries (ZMod 2)) = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  rw [← map_ofNat (PowerSeries.C (R := ZMod 2)), h, map_zero]

private lemma zmod2_ps_add_self (f : PowerSeries (ZMod 2)) : f + f = 0 := by
  rw [← two_mul, zmod2_ps_two, zero_mul]

private lemma zmod2_ps_add_sq (f g : PowerSeries (ZMod 2)) : (f + g) ^ 2 = f ^ 2 + g ^ 2 := by
  calc (f + g) ^ 2 = f ^ 2 + 2 * (f * g) + g ^ 2 := by ring
    _ = f ^ 2 + 0 * (f * g) + g ^ 2 := by rw [zmod2_ps_two]
    _ = f ^ 2 + g ^ 2 := by ring

private lemma coeff_sq_zmod2 (f : PowerSeries (ZMod 2)) (n : ℕ) :
    coeff n (f ^ 2) = if Even n then coeff (n / 2) f else 0 := by
  have h : expand 2 (by decide) f = f ^ 2 := by
    simpa only [ZMod.frobenius_zmod, MvPowerSeries.map_id, RingHom.id_apply,
      expand] using
      (MvPowerSeries.map_frobenius_expand (σ := Unit) (R := ZMod 2) 2 (by decide) (f := f))
  rw [← h, coeff_expand]
  simp only [even_iff_two_dvd]

private lemma isFibbinary_two_mul (r : ℕ) : isFibbinary (2 * r) ↔ isFibbinary r := by
  constructor
  · intro h i
    have hi := h (i + 1)
    rw [pow_succ', Nat.mul_div_mul_left _ _ (by decide : 0 < 2)] at hi
    exact hi
  · intro h i
    cases i with
    | zero => simp; omega
    | succ i' =>
      rw [pow_succ', Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]
      exact h i'

private lemma isFibbinary_four_mul_add_one (r : ℕ) : isFibbinary (4 * r + 1) ↔ isFibbinary r := by
  constructor
  · intro h i
    have hi := h (i + 2)
    have hdiv : (4 * r + 1) / 2 ^ (i + 2) = r / 2 ^ i := by
      rw [pow_succ', pow_succ', ← mul_assoc, ← Nat.div_div_eq_div_mul, show (4 * r + 1) / (2 * 2) = r by omega]
    rwa [hdiv] at hi
  · intro h i
    rcases i with _ | _ | i'
    · simp
    · rw [pow_one, show (4 * r + 1) / 2 = 2 * r by omega]; omega
    · have hdiv : (4 * r + 1) / 2 ^ (i' + 2) = r / 2 ^ i' := by
        rw [pow_succ', pow_succ', ← mul_assoc, ← Nat.div_div_eq_div_mul, show (4 * r + 1) / (2 * 2) = r by omega]
      rw [hdiv]
      exact h i'

private lemma not_isFibbinary_four_mul_add_three (r : ℕ) : ¬ isFibbinary (4 * r + 3) := by
  intro h; have h0 := h 0; simp at h0

/-- No positive diagonal coefficient of F^(2n) survives in characteristic two. -/
private lemma diagonal (F : PowerSeries (ZMod 2)) (n : ℕ) :
    0 < n → coeff n (F ^ (2*n)) = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rw [Nat.mul_comm, pow_mul, coeff_sq_zmod2]
    split_ifs with he
    · obtain ⟨r,hr⟩ := he
      rw [show n/2 = r by omega, show n = 2*r by omega]
      exact ih r (by omega) (by omega)
    · rfl

private lemma triangular (F B : PowerSeries (ZMod 2))
    (hb : constantCoeff B = 1)
    (h : ∀ n : ℕ, coeff n (F * B ^ (2*(n-1))) = 0) : F = 0 := by
  ext n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hh := h n
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i F * coeff j (B^(2*(n-1)))), Finset.sum_range_succ] at hh
    rw [Finset.sum_eq_zero (fun i hi => by rw [ih i (Finset.mem_range.mp hi), zero_mul]),
      zero_add, Nat.sub_self, coeff_zero_eq_constantCoeff, map_pow, hb, one_pow, mul_one] at hh
    exact hh

/-- Multiply X - (B-1)B² by the unit B^(2(n-1)) and test degree n.
For n > 1 all three diagonal terms vanish. -/
private lemma cubic (B : PowerSeries (ZMod 2)) (hb : constantCoeff B = 1)
    (h1 : coeff 1 B = 1) (he : ∀ n : ℕ, 1 < n → coeff n (B^(2*n+1)) = 0) :
    let U := B - 1
    X * U = U^2 + U^4 := by
  have hz : (X : PowerSeries (ZMod 2)) - (B-1)*B^2 = 0 := by
    apply triangular _ B hb
    intro n
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff, hb]
    | succ k =>
      rw [Nat.add_sub_cancel, sub_mul, mul_assoc, ← pow_add,
        show 2+2*k=2*(k+1) by omega, sub_mul, one_mul, ← pow_succ',
        map_sub, coeff_succ_X_mul, map_sub, diagonal B (k+1) (by omega)]
      by_cases hk : k = 0
      · subst k
        have h3 : coeff 1 (B^3) = 1 := by
          rw [show B^3=B*B^2 by ring, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => coeff i B * coeff j (B^2))]
          simp [Finset.sum_range_succ, coeff_sq_zmod2, h1, coeff_zero_eq_constantCoeff, hb]
        simpa using sub_eq_zero.mpr h3.symm
      rw [diagonal B k (by omega), he _ (by omega), sub_zero, sub_zero]
  intro U
  have hx : (X : PowerSeries (ZMod 2)) = U * B^2 := sub_eq_zero.mp hz
  have hs : B^2 = U^2 + 1 := by
    conv_lhs => rw [show B = U+1 by simp [U]]
    rw [zmod2_ps_add_sq,one_pow]
  rw [hx, hs]
  ring

/-- Reading XU = U² + U⁴ yields the two allowed binary suffixes. -/
private lemma support (U : PowerSeries (ZMod 2)) (hu : coeff 1 U = 1)
    (h : X * U = U^2 + U^4) (n : ℕ) :
    coeff n U = 1 ↔ ∃ m : ℕ, isFibbinary m ∧ n = 2*m+1 := by
  have row (j : ℕ) : coeff j U =
      if 2 ∣ j+1 then coeff ((j+1)/2) U +
        (if 2 ∣ (j+1)/2 then coeff ((j+1)/2/2) U else 0) else 0 := by
    have hh := congrArg (coeff (j+1)) h
    rw [coeff_succ_X_mul, map_add, show U^4=(U^2)^2 by ring] at hh
    simp only [coeff_sq_zmod2, even_iff_two_dvd] at hh
    rw [hh]
    split_ifs <;> simp
  have even (j : ℕ) (hj : 2 ∣ j) : coeff j U = 0 := by
    rw [row, if_neg (by omega)]
  have odd (m : ℕ) : coeff (2*m+1) U = 1 ↔ isFibbinary m := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hz : m = 0
      · subst m
        exact iff_of_true hu (fun i => by simp)
      rw [row, if_pos (by omega), show (2*m+1+1)/2=m+1 by omega]
      by_cases h2 : 2 ∣ m
      · obtain ⟨r,hr⟩ := h2
        rw [if_neg (by omega), add_zero, hr, isFibbinary_two_mul]
        exact ih r (by omega)
      rw [if_pos (by omega), even _ (by omega), zero_add]
      rcases show m = 4*(m/4)+1 ∨ m = 4*(m/4)+3 by omega with hm|hm
      · rw [show (m+1)/2=2*(m/4)+1 by omega, ih _ (by omega)]
        exact (isFibbinary_four_mul_add_one (m/4)).symm.trans (by rw [← hm])
      · rw [even _ (by omega)]
        have hnot : ¬ isFibbinary m := by
          intro hf
          exact not_isFibbinary_four_mul_add_three (m/4) (by rw [← hm]; exact hf)
        simp [hnot]
  constructor
  · intro he
    have ho : ¬ 2 ∣ n := by intro hn; rw [even n hn] at he; exact zero_ne_one he
    have hn : n = 2*(n/2)+1 := by omega
    exact ⟨n/2,(odd _).mp (by rw [← hn]; exact he),hn⟩
  · rintro ⟨m,hm,rfl⟩
    exact (odd m).mpr hm


private lemma odd_iff_zmod2_eq_one (z : ℤ) : Odd z ↔ (z : ZMod 2) = 1 := by
  constructor
  · rintro ⟨k, rfl⟩; push_cast; have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul, zero_add]
  · intro h
    rcases Int.even_or_odd z with ⟨k, rfl⟩ | hodd
    · push_cast at h
      have h2 : (k : ZMod 2) + (k : ZMod 2) = 0 := by
        generalize (k : ZMod 2) = x; revert x; decide
      rw [h2] at h; exact absurd h (by decide)
    · exact hodd

private theorem prove_main : type_of% @OMA.S_oeis_a397244.main := by
  classical
  intro A hA0 hA1 hEq
  let φ := map (Int.castRingHom (ZMod 2))
  set a2 : PowerSeries (ZMod 2) := φ A
  have ha2_0 : constantCoeff a2 = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff, hA0, map_one]
  have ha2_1 : coeff 1 a2 = 1 := by rw [coeff_map, hA1, map_one]
  have ha2_eq : ∀ n : ℕ, 1 < n → coeff n (a2 ^ (2 * n + 1)) = 0 := by
    intro n hn
    have h := congrArg (Int.castRingHom (ZMod 2)) (hEq n hn)
    simp only [map_mul, map_natCast, ← coeff_map, map_pow] at h
    have h2n : ((2 * n : ℕ) : ZMod 2) = 0 := by
      rw [Nat.cast_mul]
      have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
      rw [h2, zero_mul]
    have h2nm1 : ((2 * n - 1 : ℕ) : ZMod 2) = 1 := by
      have : (2 * n - 1) % 2 = 1 := by omega
      rw [← ZMod.natCast_mod, this]; rfl
    rw [h2n, zero_mul, h2nm1, one_mul] at h
    exact h.symm
  intro n hn
  rw [odd_iff_zmod2_eq_one]
  have hu : coeff 1 (a2-1) = 1 := by simp [ha2_1]
  have hn' : ((coeff n A : ℤ) : ZMod 2) = coeff n (a2-1) := by
    rw [map_sub, coeff_one, if_neg hn.ne', sub_zero, coeff_map]
    rfl
  rw [hn']
  exact support (a2-1) hu (cubic a2 ha2_0 ha2_1 ha2_eq) n

end OMA.P_oeis_a397244

theorem OMA.solution : type_of% @OMA.S_oeis_a397244.main :=
  OMA.P_oeis_a397244.prove_main
