import OMAStatements.S_oeis_a107099
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Data.ZMod.Basic

-- Source: https://oeis.org/A107099 (Paul D. Hanna)
-- Credit: @Volkopat (statement #19288 and first LTS proof #24988)
-- Credit: @algiadev8 (site receipt 11049) and @PhantasticUniverse (batch #187015)
-- Credit: @StarrySky123123 (general support theorem for self-compositions)
-- Source: https://github.com/the-omega-institute/trureturing/pull/19258 (earlier related work)

open PowerSeries Finset OMA.S_oeis_a107099

namespace OMA.HalfIterate

/-- A series tangent to the identity inherits the support restriction on its
self-composition whenever the allowed exponents form a multiplicative submonoid
of the powers of the characteristic, and 2 is a unit. -/
theorem support_of_square {R : Type*} [CommRing R] (p : ℕ) [ExpChar R p]
    (two : IsUnit (2 : R)) (S : ℕ → Prop) (one : S 1)
    (mul : ∀ i j, S i → S j → S (i * j)) (powers : ∀ i, S i → ∃ k, i = p ^ k)
    (F : PowerSeries R) (h0 : coeff 0 F = 0) (h1 : coeff 1 F = 1)
    (h : ∀ n, ¬ S n →
      ∑ i ∈ range (n + 1), coeff i F * coeff n (F ^ i) = 0) :
    ∀ n, ¬ S n → coeff n F = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hz : n = 0
    · exact hz.symm ▸ h0
    have hne : n ≠ 1 := fun e => hn (e.symm ▸ one)
    have hn' : 1 < n := by omega
    -- The coefficient in degree n of F^n is the n-th power of its linear term.
    have diag : coeff n (F ^ n) = 1 := by
      have e := eq_shift_mul_X_add_const F
      rw [← coeff_zero_eq_constantCoeff, h0, map_zero, add_zero] at e
      rw [e, mul_pow, coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self,
        coeff_zero_eq_constantCoeff,
        map_pow, constantCoeff_mk, zero_add, h1, one_pow]
    have eq := h n hn
    rw [sum_range_succ, sum_eq_single 1] at eq
    · apply two.mul_left_cancel
      simpa only [h1, pow_one, one_mul, diag, mul_one, two_mul, mul_zero] using eq
    · intro i hi hi1
      have hi' := mem_range.mp hi
      by_cases allowed : S i
      · obtain ⟨k, rfl⟩ := powers i allowed
        have hp := expChar_ne_zero R p
        have hp' := pow_ne_zero k hp
        have large : 1 < p ^ k := by omega
        have frob : F ^ (p ^ k) =
            PowerSeries.map (iterateFrobenius R p k) (expand (p ^ k) hp' F) :=
          (MvPowerSeries.map_iterateFrobenius_expand p hp F k).symm
        rw [frob, coeff_map, coeff_expand]
        split_ifs with hd
        · have small : n / p ^ k < n := Nat.div_lt_self (by omega) large
          have outside : ¬ S (n / p ^ k) := by
            intro hs
            exact hn ((Nat.mul_div_cancel' hd) ▸ mul _ _ allowed hs)
          rw [ih _ small outside, map_zero, mul_zero]
        · rw [map_zero, mul_zero]
      · rw [ih i hi' allowed, zero_mul]
    · exact fun hnot => (hnot (mem_range.mpr hn')).elim

end OMA.HalfIterate

theorem OMA.solution : type_of% @OMA.S_oeis_a107099.main := by
  intro A hA n hn
  let f := Int.castRingHom (ZMod 3)
  let F := PowerSeries.map f A
  have h0 : coeff 0 F = 0 := by simp [F, hA.1]
  have h1 : coeff 1 F = 1 := by simp [F, hA.2.1]
  change coeff n A ≡ 0 [ZMOD ((3 : ℕ) : ℤ)]
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_zero]
  change coeff n F = 0
  refine OMA.HalfIterate.support_of_square 3 (by decide) (fun j => ∃ k : ℕ, j = 3 ^ k)
    ⟨0, rfl⟩ ?_ (fun _ h => h) F h0 h1 ?_ n hn
  · rintro _ _ ⟨k, rfl⟩ ⟨l, rfl⟩
    exact ⟨k + l, (pow_add 3 k l).symm⟩
  · intro m hm
    have hm1 : m ≠ 1 := fun e => hm ⟨0, e⟩
    have hm3 : m ≠ 3 := fun e => hm ⟨1, by simpa using e⟩
    have eq := congrArg (coeff m) hA.2.2
    rw [psComp, coeff_mk, map_add, coeff_X, if_neg hm1,
      show (4 : PowerSeries ℤ) = C 4 from rfl, coeff_C_mul, coeff_X_pow,
      if_neg hm3, mul_zero, add_zero] at eq
    simpa only [F, ← map_pow, coeff_map, map_sum, map_mul, map_zero] using congrArg f eq
