import OMAReductions.R_Erdos50_erdos_50_R2_H1_R2_H1_R2
import Mathlib

-- Credit: @longvvy

/-!
# Erdos50.erdos_50.R2.H1.R2.H1.R2.H1

Weak two-sided Mertens bound for `Z m = ∏_{p ≤ m} (1 - 1/p)⁻¹`.

1. Lower bound: the Euler product over `(m+1)`-smooth numbers dominates the harmonic sum,
   which dominates `log m`; also `Z m ≥ 1`.
2. Upper bound: Mertens' first estimate `∑_{p ≤ n} log p / p ≤ log n + log 4` (from
   `∏ p^{⌊n/p⌋} ∣ n!` and Chebyshev's bound), then a discrete partial summation phrased as the
   monotonicity of `F m = ∑ 1/(p-1) - (S m - log 4)/log m - log log m + 1/m`, and
   `log (1 - 1/p)⁻¹ ≤ 1/(p-1)`.
-/

namespace OMAe50Mertens

private abbrev P (m : ℕ) : Finset ℕ := (Finset.range (m + 1)).filter Nat.Prime

private lemma pos {m p : ℕ} (hp : p ∈ P m) : 0 < (1 - (p : ℝ)⁻¹)⁻¹ :=
  inv_pos.2 (sub_pos.2 (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Finset.mem_filter.1 hp).2.one_lt)))

private lemma Z_pos (m : ℕ) : 0 < ∏ p ∈ P m, (1 - (p : ℝ)⁻¹)⁻¹ :=
  Finset.prod_pos fun _ => pos

private lemma harm (m : ℕ) : ∑ i ∈ Finset.Icc 1 m, (i : ℝ)⁻¹ ≤ ∏ p ∈ P m, (1 - (p : ℝ)⁻¹)⁻¹ :=
  (Finset.sum_congr rfl fun i hi => (Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt
    (Finset.mem_Icc.1 hi).1 (Nat.lt_succ_of_le (Finset.mem_Icc.1 hi).2)) _).symm).trans_le
    (sum_le_hasSum _ (fun i _ => Set.indicator_nonneg (fun _ _ => by simp) i)
      (hasSum_subtype_iff_indicator.1
        (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
          (f := (invMonoidHom : ℝ →* ℝ).comp (Nat.castRingHom ℝ).toMonoidHom)
          (fun hp => by simp; exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.one_lt)) _).2))

private lemma lower (m : ℕ) : 1 + Real.log m ≤ 2 * ∏ p ∈ P m, (1 - (p : ℝ)⁻¹)⁻¹ := by
  have := (show Real.log m ≤ ∑ i ∈ Finset.Icc 1 m, (i : ℝ)⁻¹ by
    simpa [harmonic_eq_sum_Icc] using log_le_harmonic_floor (m : ℝ) m.cast_nonneg).trans (harm m)
  linarith [Finset.one_le_prod (s := P m) fun p hp =>
    (one_le_inv₀ (inv_pos.1 (pos hp))).2 (by simp)]

private lemma pdvd (n : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p ^ (n / p)) ∣ n.factorial := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    rw [Finset.prod_insert hpS]
    have hp := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.prod_right fun q hq =>
      ((Nat.coprime_primes hp (hS' q hq)).2 fun h => hpS (h ▸ hq)).pow _ _)
      (((hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).2
        (by rw [Nat.factorization_factorial_mul hp]; omega)).trans
        (Nat.factorial_dvd_factorial (Nat.mul_div_le n p))) (ih hS')

private lemma mertens (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ P n, Real.log p / p ≤ Real.log n + Real.log 4 := by
  have hd := pdvd n (P n) fun _ hp => (Finset.mem_filter.1 hp).2
  have h1 := Real.log_le_log (by exact_mod_cast Nat.pos_of_dvd_of_pos hd n.factorial_pos)
    (by exact_mod_cast (Nat.le_of_dvd n.factorial_pos hd).trans n.factorial_le_pow :
      ((∏ p ∈ P n, p ^ (n / p) : ℕ) : ℝ) ≤ (n : ℝ) ^ n)
  push_cast at h1
  rw [Real.log_prod fun p hp =>
    (pow_pos (by exact_mod_cast (Finset.mem_filter.1 hp).2.pos) _).ne'] at h1
  simp only [Real.log_pow] at h1
  have h2 := Finset.sum_le_sum (s := P n) fun p hp =>
    show (n : ℝ) * (Real.log p / p) ≤ ((n / p : ℕ) : ℝ) * Real.log p + Real.log p by
      have := Nat.lt_floor_add_one ((n : ℝ) / p)
      rw [Nat.floor_div_eq_div] at this
      rw [mul_div_assoc', ← div_mul_eq_mul_div]
      nlinarith [mul_le_mul_of_nonneg_right this.le (Real.log_nonneg
        (show (1 : ℝ) ≤ p by exact_mod_cast (Finset.mem_filter.1 hp).2.one_le))]
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at h2
  have h3 : ∑ p ∈ P n, Real.log p ≤ Real.log 4 * n :=
    (Chebyshev.theta_eq_sum_primesLE_log n).symm.trans_le
      (Chebyshev.theta_le_log4_mul_x n.cast_nonneg)
  exact le_of_mul_le_mul_left (by linarith) (by exact_mod_cast hn : (0 : ℝ) < n)

private lemma sum_succ (f : ℕ → ℝ) (m : ℕ) :
    ∑ p ∈ P (m + 1), f p = ∑ p ∈ P m, f p + if (m + 1).Prime then f (m + 1) else 0 := by
  simp only [P, Finset.sum_filter, Finset.sum_range_succ]

private lemma aux {x : ℝ} (h : 1 < x) : (1 - x⁻¹)⁻¹ - 1 = (x - 1)⁻¹ := by
  have h0 : x ≠ 0 := (zero_lt_one.trans h).ne'
  have h1 : x - 1 ≠ 0 := (sub_pos.2 h).ne'
  field_simp
  ring

private noncomputable def F (m : ℕ) : ℝ :=
  ∑ p ∈ P m, ((p : ℝ) - 1)⁻¹ - (∑ p ∈ P m, Real.log p / p - Real.log 4) / Real.log m -
    Real.log (Real.log m) + (m : ℝ)⁻¹

private lemma F_le (m : ℕ) (hm : 2 ≤ m) : F m ≤ F 2 := by
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    refine le_trans ?_ ih
    have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
    have hle : (m : ℝ) ≤ (m + 1 : ℕ) := Nat.cast_le.2 (m.le_add_right 1)
    have ha : 0 < Real.log m := Real.log_pos (Nat.one_lt_cast.2 hm)
    have hab : Real.log m ≤ Real.log (m + 1 : ℕ) := Real.log_le_log hm0 hle
    have hb := ha.trans_le hab
    have h1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne'] at h1
    have key : (∑ p ∈ P m, Real.log p / p - Real.log 4) / Real.log m -
        (∑ p ∈ P m, Real.log p / p - Real.log 4) / Real.log (m + 1 : ℕ) ≤
        1 - Real.log m / Real.log (m + 1 : ℕ) := by
      rw [div_sub_div _ _ ha.ne' hb.ne', one_sub_div hb.ne', div_le_div_iff₀ (mul_pos ha hb) hb]
      nlinarith [mul_nonneg (mul_nonneg hb.le (sub_nonneg.2 hab))
        (sub_nonneg.2 (mertens m (by omega)))]
    unfold F
    simp only [sum_succ]
    split_ifs
    · rw [add_sub_right_comm _ (Real.log _ / _), add_div, div_div_cancel_left' hb.ne']
      have : (((m + 1 : ℕ) : ℝ) - 1)⁻¹ = (m : ℝ)⁻¹ := by simp
      linarith
    · simp only [add_zero]
      linarith [inv_anti₀ hm0 hle]

private lemma upper (m : ℕ) (hm : 2 ≤ m) :
    ∏ p ∈ P m, (1 - (p : ℝ)⁻¹)⁻¹ ≤ Real.exp (F 2 + 1) * Real.log m := by
  have ha : 0 < Real.log m := Real.log_pos (Nat.one_lt_cast.2 hm)
  have h := F_le m hm
  rw [← Real.exp_log ha, ← Real.exp_add, ← Real.log_le_iff_le_exp (Z_pos m),
    Real.log_prod fun _ hp => (pos hp).ne']
  refine (Finset.sum_le_sum (s := P m) fun p hp => (Real.log_le_sub_one_of_pos (pos hp)).trans_eq
      (aux (Nat.one_lt_cast.2 (Finset.mem_filter.1 hp).2.one_lt))).trans ?_
  unfold F at h ⊢
  linarith [div_le_one_of_le₀ (sub_le_iff_le_add.2 (mertens m (by omega))) ha.le,
    (by positivity : (0 : ℝ) ≤ (m : ℝ)⁻¹)]

end OMAe50Mertens

theorem OMA.solution : OMA.R_Erdos50_erdos_50_R2_H1_R2_H1_R2.H1 :=
  ⟨Real.exp (OMAe50Mertens.F 2 + 1) + 2, by positivity, fun m hm => ⟨by
    nlinarith [OMAe50Mertens.lower m, OMAe50Mertens.Z_pos m, Real.exp_pos (OMAe50Mertens.F 2 + 1)],
    by nlinarith [OMAe50Mertens.upper m hm, Real.exp_pos (OMAe50Mertens.F 2 + 1),
      Real.log_nonneg (Nat.one_le_cast.2 (by omega) : (1 : ℝ) ≤ m)]⟩⟩
