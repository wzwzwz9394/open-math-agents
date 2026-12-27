import OMAStatements.S_mo_261409
import Mathlib

/-!
# The small indices `n ≤ 2` of the super complementary Bell numbers

Write `e^(k)` for the super exponentials and `B k n = n! · [x^n] (1 - e^(k))`.
Every `e^(k)` has constant term `0`, so the substitution `e^(k+1) = 1 - exp (e^(k))`
only sees finitely many terms in each coefficient. Writing `l_k` and `q_k` for the
coefficients of `x` and `x^2` in `e^(k)`, one gets `l_0 = -1`, `q_0 = -1/2` and
`l_{k+1} = -l_k`, `q_{k+1} = -q_k - l_k^2 / 2`. Hence `l_k = ±1` for every `k`, and
`q_k = 0` exactly for odd `k`, while `q_k = -1/2` for even `k`.

So for every odd `k`: `B k 0 = 1`, `B k 1 = ±1` and `B k 2 = 0`. This proves the
direction `n = 2 → B k n = 0` and the cases `n = 0, 1` of the converse, in full.
What remains is that `B k n ≠ 0` for all `n ≥ 3`. We split it into
* `H1`: `k = 1`, the original conjecture of Wilf on the complementary Bell
  (Uppuluri–Carpenter) numbers, for which proofs exist in the literature;
* `H2`: odd `k ≥ 3`, the new part of the question.
-/

namespace OMA.R_mo_261409_R1

open OMA.S_mo_261409 PowerSeries

/-- Wilf's conjecture: the complementary Bell numbers vanish at no index `n ≥ 3`. -/
def H1 : Prop := ∀ n : ℕ, 3 ≤ n → B 1 n ≠ 0

/-- For odd `k ≥ 3`, the super complementary Bell numbers vanish at no index `n ≥ 3`. -/
def H2 : Prop := ∀ k : ℕ, Odd k → 3 ≤ k → ∀ n : ℕ, 3 ≤ n → B k n ≠ 0

theorem coeff_pow_of_lt {b : ℚ⟦X⟧} (hb : constantCoeff b = 0) {d e : ℕ} (h : e < d) :
    coeff e (b ^ d) = 0 := by
  have hX : X ∣ b := X_dvd_iff.mpr hb
  have hXd : (X : ℚ⟦X⟧) ^ d ∣ b ^ d := pow_dvd_pow_of_dvd hX d
  exact X_pow_dvd_iff.mp hXd e h

theorem coeff_subst_small {b : ℚ⟦X⟧} (hb : constantCoeff b = 0) (f : ℚ⟦X⟧) {e : ℕ}
    (he : e ≤ 2) :
    coeff e (subst b f) = ∑ d ∈ Finset.range 3, coeff d f • coeff e (b ^ d) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hb)]
  apply finsum_eq_sum_of_support_subset
  intro d hd
  simp only [Function.mem_support, Finset.coe_range, Set.mem_Iio] at hd ⊢
  by_contra hd3
  exact hd (by rw [coeff_pow_of_lt hb (by omega), smul_zero])

theorem coeff_sq_zero {b : ℚ⟦X⟧} (hb : constantCoeff b = 0) : coeff 0 (b ^ 2) = 0 :=
  coeff_pow_of_lt hb (by norm_num)

theorem coeff_sq_one {b : ℚ⟦X⟧} (hb : constantCoeff b = 0) : coeff 1 (b ^ 2) = 0 :=
  coeff_pow_of_lt hb (by norm_num)

theorem coeff_sq_two {b : ℚ⟦X⟧} (hb : constantCoeff b = 0) :
    coeff 2 (b ^ 2) = coeff 1 b * coeff 1 b := by
  have h0 : coeff 0 b = 0 := by rw [coeff_zero_eq_constantCoeff_apply]; exact hb
  rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ, h0]

theorem coeff_one_sub_exp (n : ℕ) :
    coeff n (1 - exp ℚ) = (if n = 0 then 1 else 0) - 1 / (n.factorial : ℚ) := by
  rw [map_sub, coeff_exp, coeff_one]
  simp

theorem E_facts (k : ℕ) :
    constantCoeff (E k) = 0 ∧ coeff 1 (E k) * coeff 1 (E k) = 1 ∧
      coeff 2 (E k) = (if Even k then -1 / 2 else 0) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · rw [← coeff_zero_eq_constantCoeff_apply]
      simp only [E, coeff_one_sub_exp]
      simp
    · simp only [E, coeff_one_sub_exp]
      norm_num
    · simp only [E, coeff_one_sub_exp]
      norm_num [Nat.factorial]
  | succ k ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    have hc0 : coeff 0 (E k) = 0 := by rw [coeff_zero_eq_constantCoeff_apply]; exact h0
    refine ⟨?_, ?_, ?_⟩
    · rw [← coeff_zero_eq_constantCoeff_apply]
      simp only [E]
      rw [coeff_subst_small h0 _ (by norm_num)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_one_sub_exp,
        coeff_sq_zero h0, pow_one, pow_zero, coeff_one, hc0]
      norm_num
    · simp only [E]
      rw [coeff_subst_small h0 _ (by norm_num)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_one_sub_exp,
        coeff_sq_one h0, pow_one, pow_zero, coeff_one]
      norm_num
      linarith
    · simp only [E]
      rw [coeff_subst_small h0 _ (by norm_num)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_one_sub_exp,
        coeff_sq_two h0, pow_one, pow_zero, coeff_one, h1, h2]
      rcases Nat.even_or_odd k with hk | hk
      · have hk' : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hk
        simp [hk, hk', Nat.factorial]
        norm_num
      · have hk' : Even (k + 1) := hk.add_one
        have hk'' : ¬ Even k := Nat.not_even_iff_odd.mpr hk
        simp [hk', hk'', Nat.factorial]
        norm_num

theorem B_zero (k : ℕ) : B k 0 ≠ 0 := by
  have h := (E_facts k).1
  simp only [B, Nat.factorial_zero, Nat.cast_one, one_mul, map_sub, coeff_one,
    coeff_zero_eq_constantCoeff_apply, h]
  norm_num

theorem B_one (k : ℕ) : B k 1 ≠ 0 := by
  have h := (E_facts k).2.1
  simp only [B, Nat.factorial_one, Nat.cast_one, one_mul, map_sub, coeff_one]
  intro h'
  have : coeff 1 (E k) = 0 := by simpa using h'
  rw [this] at h
  norm_num at h

theorem B_two {k : ℕ} (hk : Odd k) : B k 2 = 0 := by
  have h := (E_facts k).2.2
  have hk' : ¬ Even k := Nat.not_even_iff_odd.mpr hk
  simp only [hk', if_false] at h
  simp [B, map_sub, coeff_one, h]

theorem main : H1 → H2 → type_of% @OMA.S_mo_261409.main := by
  intro h1 h2 k hk n
  constructor
  · intro hB
    by_contra hn
    rcases Nat.lt_or_ge n 3 with hlt | hge
    · interval_cases n
      · exact B_zero k hB
      · exact B_one k hB
      · exact hn rfl
    · rcases Nat.lt_or_ge k 3 with hk3 | hk3
      · have : k = 1 := by
          obtain ⟨j, rfl⟩ := hk
          omega
        subst this
        exact h1 n hge hB
      · exact h2 k hk hk3 n hge hB
  · rintro rfl
    exact B_two hk

end OMA.R_mo_261409_R1
