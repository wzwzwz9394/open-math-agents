import OMAStatements.S_mse_5149777_exponential_entropy
import Mathlib

-- Credit: @Masquer for the original interpolation argument and uniform evaluation.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/367333
-- Source: https://math.stackexchange.com/questions/5149777

/-! Let `F = exp H - bound`. Fix two different positive entries with sum `s`. Written through
`∏ (1 + p_i X)`, the bound is affine in the product of the two entries, so its value at `(s x, s (1 - x))` is the
mean, with weights `1 - t` and `t = 4 x (1 - x)`, of its values after merging the two entries and after averaging them.
For `exp H` the same mean is strictly smaller than the value (`W`), by `log (1 + t) < binEntropy x` (`B`) and concavity
of `y ↦ y ^ s`. So a minimiser of `F` on the simplex has equal positive entries, and there `F = 0` by telescoping (`U`).
Credit: @Masquer for the original interpolation argument (#367333), @IvanTrendafilov for the version before this one (#375198),
and Dang Dang for the question (https://math.stackexchange.com/questions/5149777). -/

open Real Finset Polynomial OMA.S_mse_5149777_exponential_entropy

open scoped Nat
noncomputable def L (n : ℕ) := ∑ k ∈ Icc 1 n, ((k : ℝ) * k !) • lcoeff ℝ k

theorem E {n} (p : Fin n → ℝ) : L n (∏ i, (1 + C (p i) * X)) = bound p := by
  simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, lcoeff_apply, bound, esymm, prod_one_add, finset_sum_coeff,
    powersetCard_eq_filter, sum_filter, prod_mul_distrib, ← map_prod, prod_const, coeff_C_mul_X_pow, powerset_univ, eq_comm]
  rfl

theorem U {n m : ℕ} (c : ℝ) (h : m * c = 1) (l : m ≤ n) : L n ((1 + C c * X) ^ m) = m := by
  have (N : ℕ) : L N ((1 + C c * X) ^ m) = m - m * ((N + 1)! * m.choose (N + 1) * c ^ (N + 1)) := by
    have e k : ((1 + C c * X) ^ m).coeff k = m.choose k * c ^ k := by
      rw [← coeff_one_add_X_pow ℝ, ← comp_C_mul_X_coeff]; simp
    simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, lcoeff_apply, e, smul_eq_mul]
    induction N with
    | zero => simp; linear_combination (m : ℝ) * h
    | succ N i =>
      rw [sum_Icc_succ_top (by simp), i]
      have := congrArg (Nat.cast (R := ℝ)) (Nat.add_one_mul_choose_eq m (N + 1))
      push_cast [Nat.choose_succ_succ, Nat.factorial_succ] at this ⊢
      linear_combination (N + 1) * N ! * c ^ (N + 1) * ((m - N - 1) * m.choose (N + 1) * h - m * c * this)
  rw [this, Nat.choose_eq_zero_of_lt (by omega)]; simp

theorem B {x : ℝ} (a : 0 < x) (b : x < 2⁻¹) : log (1 + 4 * x * (1 - x)) < binEntropy x := by
  by_contra! h
  let f x := binEntropy x - log (1 + 4 * x * (1 - x))
  let g x := log (1 - x) - log x - (4 - 8 * x) / (1 + 4 * x * (1 - x))
  have u {y : ℝ} (a : 0 < y) (b : y < 1) : HasDerivAt f (g y) y ∧ HasDerivAt g
      ((2 - 3 * (1 - 2 * y) ^ 2) * ((1 - 2 * y) ^ 2 / (y * (1 - y) * (1 + 4 * y * (1 - y)) ^ 2))) y := by
    have c : 0 < 1 + 4 * y * (1 - y) := by nlinarith
    have d := hasDerivAt_id' y
    have e : HasDerivAt (fun x => 1 + 4 * x * (1 - x)) (4 - 8 * y) y := by
      convert! ((d.const_mul 4).mul (d.const_sub 1)).const_add 1 using 1
      ring
    refine ⟨(hasDerivAt_binEntropy a.ne' b.ne).sub (e.log c.ne'), ?_⟩
    convert! (((d.const_sub 1).log (by linarith)).sub (d.log a.ne')).sub (((d.const_mul 8).const_sub 4).div e c.ne') using 1
    have : 1 - y ≠ 0 := by linarith
    have := c.ne'
    generalize e : 1 + 4 * y * (1 - y) = k at *
    field_simp
    subst k
    ring
  have c : ContinuousOn f (Set.Icc 0 1) := by
    refine binEntropy_continuous.continuousOn.sub (ContinuousOn.log (by fun_prop) fun y h => ?_)
    nlinarith [h.1, h.2, mul_nonneg h.1 (sub_nonneg.2 h.2)]
  have q {y z} (a : 0 < y) (b : y < z) (d : z ≤ 2⁻¹) : ∃ c, y < c ∧ c < z ∧ ∃ k > 0, (2 - 3 * (1 - 2 * c) ^ 2) * k = g z - g y := by
    obtain ⟨c, ⟨h, i⟩, j⟩ := exists_hasDerivAt_eq_slope g _ b
      (fun x h => (u (a.trans_le h.1) (by linarith [h.2])).2.continuousAt.continuousWithinAt) fun x h => (u (a.trans h.1) (by linarith [h.2])).2
    have := a.trans h
    have : 0 < 1 - 2 * c := by linarith
    have : 0 < 1 - c := by linarith
    have := sub_pos.2 b
    refine ⟨c, h, i, _ * (z - y), ?_, (mul_assoc ..).symm.trans (j ▸ div_mul_cancel₀ _ this.ne')⟩
    positivity
  obtain ⟨r, ⟨i, i'⟩, j⟩ := exists_hasDerivAt_eq_slope f g a (c.mono (Set.Icc_subset_Icc_right (by linarith))) fun y h => (u h.1 (by linarith [h.2])).1
  obtain ⟨s, ⟨k, k'⟩, l⟩ := exists_hasDerivAt_eq_slope f g b (c.mono (Set.Icc_subset_Icc a.le (by linarith))) fun y h => (u (a.trans h.1) (by linarith [h.2])).1
  obtain ⟨v, m, n, _, o, p⟩ := q i (i'.trans k) k'.le
  obtain ⟨w, m', n', _, o', p'⟩ := q (a.trans k) k' le_rfl
  have f1 : f 2⁻¹ = 0 := by dsimp only [f]; rw [binEntropy_two_inv]; norm_num
  have g1 : g 2⁻¹ = 0 := by norm_num [g]
  have G : g r ≤ 0 := j ▸ div_nonpos_of_nonpos_of_nonneg (by simp [f, h]) (by linarith)
  have H : 0 ≤ g s := l ▸ div_nonneg (by simp [f1, f, h]) (by linarith)
  have := nonneg_of_mul_nonneg_left (p.ge.trans' (by linarith)) o
  have := nonpos_of_mul_nonpos_left (p'.trans_le (by linarith)) o'
  nlinarith

noncomputable def w (s y : ℝ) := exp (negMulLog (s * y) + negMulLog (s * (1 - y)))

theorem W {s x : ℝ} (a : 0 < s) (b : s ≤ 1) (c : 0 < x) (d : x < 2⁻¹) :
    0 ≤ 1 - 4 * x * (1 - x) ∧ 0 ≤ 4 * x * (1 - x) ∧ (1 - 4 * x * (1 - x)) * w s 0 + 4 * x * (1 - x) * w s 2⁻¹ < w s x := by
  have h y : w s y = exp (negMulLog s) * exp (binEntropy y) ^ s := by
    rw [w, negMulLog_mul, negMulLog_mul, binEntropy_eq_negMulLog_add_negMulLog_one_sub, ← exp_mul, ← exp_add]
    ring_nf
  have i : 0 ≤ 1 - 4 * x * (1 - x) := by nlinarith [sq_nonneg (1 - 2 * x)]
  have j : 0 ≤ 4 * x * (1 - x) := by nlinarith
  have e := (concaveOn_rpow a.le b).2 (Set.mem_Ici.2 zero_le_one) (Set.mem_Ici.2 zero_le_two) i j (by ring)
  have f : 0 < 1 + 4 * x * (1 - x) := by linarith
  refine ⟨i, j, ?_⟩
  have g := rpow_lt_rpow f.le ((log_lt_iff_lt_exp f).1 (B c d)) a
  rw [h, h, h, binEntropy_zero, binEntropy_two_inv, exp_log two_pos, exp_zero]
  simp only [smul_eq_mul] at e
  rw [show (1 - 4 * x * (1 - x)) * 1 + 4 * x * (1 - x) * 2 = 1 + 4 * x * (1 - x) by ring] at e
  linarith [mul_lt_mul_of_pos_left (e.trans_lt g) (exp_pos (negMulLog s))]

abbrev S n := stdSimplex ℝ (Fin n)

noncomputable def F {n} (p : Fin n → ℝ) := exp (entropy p) - bound p

/-- Merging or averaging two different positive entries decreases `F`. -/
theorem Q {n} {p : Fin n → ℝ} (h : p ∈ S n) (H : ∀ q ∈ S n, F p ≤ F q) {i j} (a : 0 < p i) (b : p i < p j) :
    False := by
  have d : j ≠ i := fun h => b.ne (h ▸ rfl)
  let s := p i + p j
  let q y k := if k = i then s * y else if k = j then s * (1 - y) else p k
  have pr {M} [CommMonoid M] (g : ℝ → M) y : ∏ k, g (q y k) =
      g (s * y) * g (s * (1 - y)) * ∏ k ∈ (univ.erase i).erase j, g (p k) := by
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_erase.2 ⟨d, mem_univ j⟩), ← mul_assoc]
    simp only [q, d, if_true, if_false]
    exact congrArg _ (prod_congr rfl fun k h => by simp_all)
  have s0 : 0 < s := by linarith
  let x := p i / s
  have x0 : 0 < x := by positivity
  have x1 : x < 2⁻¹ := by rw [div_lt_iff₀ s0]; linarith
  have qx : q x = p := by
    have e : s * x = p i := mul_div_cancel₀ _ s0.ne'
    have : s * (1 - x) = p j := by rw [mul_one_sub, e]; simp [s]
    grind
  have T y (h0 : 0 ≤ y) (h1 : y ≤ 1) : q y ∈ S n := by
    constructor
    · intro k
      have := h.1 k
      have := mul_nonneg s0.le (sub_nonneg.2 h1)
      have := mul_nonneg s0.le h0
      grind
    · apply exp_injective
      rw [← h.2, ← qx, exp_sum, exp_sum, pr, pr, ← exp_add, ← exp_add]
      ring_nf
  have s1 : s ≤ 1 := h.2 ▸ add_le_sum (fun k _ => h.1 k) (mem_univ i) (mem_univ j) d.symm
  let R := ∏ k ∈ (univ.erase i).erase j, (1 + C (p k) * X)
  let K := ∏ k ∈ (univ.erase i).erase j, exp (negMulLog (p k))
  have K0 : 0 < K := prod_pos fun _ _ => exp_pos _
  have f y : F (q y) = w s y * K -
      (L n R + s * L n (X * R) + s ^ 2 * y * (1 - y) * L n (X ^ 2 * R)) := by
    rw [F, ← E, pr fun t => 1 + C t * X, w, exp_add]
    congr 1
    · rw [← pr fun t => exp (negMulLog t), ← exp_sum]
      simp [entropy, negMulLog]
    · have : (1 + C (s * y) * X) * (1 + C (s * (1 - y)) * X) * R =
          R + s • (X * R) + (s ^ 2 * y * (1 - y)) • (X ^ 2 * R) := by
        simp only [smul_eq_C_mul, map_mul, map_sub, map_pow, map_one]
        ring
      rw [this]; simp
  obtain ⟨c0, c1, z⟩ := W s0 s1 x0 x1
  have u := H _ (T 0 le_rfl zero_le_one)
  have v := H _ (T 2⁻¹ (by norm_num) (by norm_num))
  rw [← qx, f, f] at u v
  linarith [mul_lt_mul_of_pos_right z K0, mul_le_mul_of_nonneg_left u c0, mul_le_mul_of_nonneg_left v c1]

theorem V {n} {p : Fin n → ℝ} (h : p ∈ S n) (H : ∀ q ∈ S n, F p ≤ F q) (i j)
    (a : 0 < p i) (b : 0 < p j) : p i = p j := by
  by_contra c
  exact (lt_or_gt_of_ne c).elim (Q h H a) (Q h H b)

theorem Z {n} {p : Fin n → ℝ} (h : p ∈ S n) (H : ∀ i j, 0 < p i → 0 < p j → p i = p j) : F p = 0 := by
  obtain ⟨i, -, a⟩ := exists_lt_of_sum_lt (s := univ) (f := 0) (g := p) (by simp [h.2])
  have a : 0 < p i := a
  have r {M} [CommMonoid M] (g : ℝ → M) (b : g 0 = 1) : ∏ k, g (p k) = g (p i) ^ #{k | 0 < p k} := by
    rw [← prod_const, ← prod_subset (filter_subset (0 < p ·) univ)]
    · exact prod_congr rfl fun k c => by rw [H k i (mem_filter.1 c).2 a]
    · intro k _ c
      rw [← b, (h.1 k).antisymm' (by simpa using c)]
  have m : (#{k | 0 < p k} : ℝ) * p i = 1 := by
    apply exp_injective
    rw [← h.2, exp_sum, r _ exp_zero, exp_nat_mul]
  have e : exp (entropy p) = #{k | 0 < p k} := by
    have := r (fun t => exp (negMulLog t)) (by simp)
    rw [← exp_sum, ← exp_nat_mul] at this
    simp only [negMulLog, neg_mul, sum_neg_distrib] at this
    rw [entropy, this, mul_neg, ← mul_assoc, m, one_mul, ← log_inv, exp_log (by positivity), eq_comm]
    exact eq_inv_of_mul_eq_one_left m
  rw [F, e, ← E, r (fun t => 1 + C t * X) (by simp), U _ m (card_le_univ _ |>.trans_eq (by simp)), sub_self]

theorem OMA.solution : type_of% @OMA.S_mse_5149777_exponential_entropy.main := by
  intro n p a b
  have c : Continuous (F (n := n)) := ((continuous_finset_sum _ fun i _ => continuous_mul_log.comp (continuous_apply i)).neg.rexp).sub
    (by unfold bound esymm; fun_prop)
  obtain ⟨m, d, e⟩ := (isCompact_stdSimplex ℝ (Fin n)).exists_isMinOn ⟨p, a, b⟩ c.continuousOn
  have f := Z d (V d e)
  have g q (h : q ∈ S n) : 0 ≤ F q := f ▸ e h
  refine ⟨sub_nonneg.1 (g p ⟨a, b⟩), fun h => V ⟨a, b⟩ fun q i => ?_, fun h => (sub_eq_zero.1 (Z ⟨a, b⟩ h)).symm⟩
  rw [F, h, sub_self]
  exact g q i
