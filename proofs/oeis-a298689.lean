import OMAStatements.S_oeis_a298689
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.Ring

-- Source: https://oeis.org/A298689 (Paul D. Hanna)
-- Credit: @Volkopat (statement #22014, proof #31477)
-- Credit: @kernl (#119361) and @Carson1903 (batch #175047)

-- Credit: @StarrySky123123 (general dilation orbit and consecutive factors)

open OMA.S_oeis_a298689 PowerSeries Finset
namespace OMA.Dilations

open Classical in
/-- Every positive coefficient of F(X^d) = F(X) + X^u is specified,
even if d is composite or divides u. -/
theorem orbit {R : Type*} [CommRing R] {d : ℕ} (hd : 1 < d) (u : ℕ)
    (F : PowerSeries R) (h : expand d (by omega) F = F + X ^ u) :
    ∀ n : ℕ, 0 < n → coeff n F = if ∃ k : ℕ, n = u * d ^ k then -1 else 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have e := congrArg (coeff n) h
    rw [coeff_expand, map_add, coeff_X_pow] at e
    have down := Nat.div_lt_self hn hd
    have recur (dv : d ∣ n) := ih (n / d) down (Nat.div_pos (Nat.le_of_dvd hn dv) (by omega))
    by_cases eq : n = u
    · subst u
      rw [if_pos rfl] at e
      rw [if_pos (show ∃ k : ℕ, n = n * d ^ k from ⟨0, by simp⟩)]
      have no : ¬ ∃ k : ℕ, n / d = n * d ^ k := by
        rintro ⟨k,hk⟩
        exact down.not_ge (hk.symm ▸ Nat.le_mul_of_pos_right n (pow_pos (by omega) k))
      split_ifs at e with dv
      · rw [recur dv, if_neg no] at e
        exact eq_neg_of_add_eq_zero_left e.symm
      · exact eq_neg_of_add_eq_zero_left e.symm
    rw [if_neg eq, add_zero] at e
    have step : (∃ k : ℕ, n = u * d ^ k) ↔ d ∣ n ∧ ∃ k : ℕ, n / d = u * d ^ k := by
      constructor
      · rintro ⟨_ | k,hk⟩
        · exact (eq (by simpa using hk)).elim
        rw [pow_succ, ← mul_assoc] at hk
        rw [hk, Nat.mul_div_cancel _ (by omega : 0 < d)]
        exact ⟨dvd_mul_left .., k, rfl⟩
      · rintro ⟨dv,k,hk⟩
        exact ⟨k + 1, by rw [pow_succ, ← mul_assoc, ← hk, Nat.div_mul_cancel dv]⟩
    rw [← e, step]
    by_cases dv : d ∣ n
    · simpa only [dv, if_true, true_and] using recur dv
    · simp [dv]

/-- Two consecutive factors divide every square-row binomial coefficient. -/
theorem consecutive (n : ℕ) (hn : 2 ≤ n) : n * (n + 1) ∣ Nat.choose (n ^ 2) n := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show (2+j)^2 = (1+j)*(2+j)+(2+j) by ring, Nat.choose_mul_add (by omega),
    show (1+j)*(2+j)+(2+j)-1 = (2+j)*(1+j)+(1+j) by rw [mul_comm (1+j)]; omega,
    show 2+j-1 = 1+j by omega, Nat.choose_mul_add (by omega),
    show 1+j+1 = 2+j by omega, ← mul_assoc]
  exact dvd_mul_right ..

end OMA.Dilations

theorem OMA.solution : type_of% @OMA.S_oeis_a298689.main := by
  intro A R ⟨hinv, h⟩ m hm
  let f := Int.castRingHom (ZMod 2)
  let B := PowerSeries.map f A
  let T := PowerSeries.map f R
  have inv : B * T = 1 := by rw [← map_mul, hinv, map_one]
  have reduce : B = 1 + X * T := by
    ext n
    rw [coeff_map, h n, map_sum]
    cases n with
    | zero => simp
    | succ n =>
      rw [← sum_subset (range_mono (by omega : 2 ≤ n + 1 + 1)) (by
        intro k _ hk
        have hk' : 2 ≤ k := Nat.le_of_not_gt (mt mem_range.mpr hk)
        have dv := (Nat.even_mul_succ_self k).two_dvd.trans (OMA.Dilations.consecutive k hk')
        rw [map_mul, map_natCast, (ZMod.natCast_eq_zero_iff _ 2).mpr dv, zero_mul])]
      rw [sum_range_succ, sum_range_one, map_add, coeff_succ_X_mul]
      simp [T, f]
  have sq : expand 2 (by decide) B = B + X ^ 1 := by
    have frob : expand 2 (by decide) B = B ^ 2 := by
      simpa [PowerSeries.expand] using MvPowerSeries.map_frobenius_expand (f := B) 2 (by decide)
    rw [frob, pow_one, pow_two]
    conv_lhs => lhs; rw [reduce]
    rw [add_mul, one_mul, mul_assoc, mul_comm T, inv, mul_one]
  have val := OMA.Dilations.orbit (by decide : 1 < 2) 1 B sq m hm
  rw [← ZMod.intCast_eq_one_iff_odd]
  change coeff m B = 1 ↔ _
  rw [val]
  simp [show (-1: ZMod 2) = 1 by decide]
