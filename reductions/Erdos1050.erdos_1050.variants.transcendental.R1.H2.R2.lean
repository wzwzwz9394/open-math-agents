import OMAReductions.R_Erdos1050_erdos_1050_variants_transcendental_R1

/-!
# From unbounded residuals at odd shifts to uniform certificates

Writing S(t) for the series, S(u) = 2 S(2u) - 1/(1+u). Thus any irrational
algebraic value would give one at an odd shift. There, the minimal polynomial
would give bounded scaled residuals, contrary to H2. The reciprocal separation
needed for the outer cutoff is proved independently below.
-/

namespace OMA.R_Erdos1050_erdos_1050_variants_transcendental_R1_H2_R2

open Finset Filter Topology
open OMA.R_Erdos1050_erdos_1050_variants_transcendental_R1

/-- Separation on the sequence of integer reciprocals, including zero. -/
def H1 : Prop :=
  ∀ p : Polynomial ℚ, p.Monic → Irreducible p → 2 ≤ p.natDegree →
    ∃ c : ℚ, 0 < c ∧ ∀ d : ℤ, c ≤ |p.eval (1 / (d : ℚ))|

/-- For a single odd shift the scaled rational residuals are unbounded. -/
def H2 : Prop :=
  ∀ p : Polynomial ℚ, p.Monic → Irreducible p → 2 ≤ p.natDegree →
    (∀ m : ℕ, 2 ≤ m → p ≠ Polynomial.X ^ 2 - Polynomial.C (m : ℚ)) →
    ∀ t : ℤ, Odd t → ∀ B : ℚ, ∃ L : ℕ,
      B < 2 ^ L * |p.eval (∑ n ∈ range L, 1 / ((2 : ℚ) ^ (n + 1) + t))|

/-- Continuity at zero leaves only finitely many reciprocals to check. -/
theorem reciprocal_separation : H1 := by
  intro p _ hi hd
  have pos (x : ℚ) : 0 < |p.eval x| :=
    abs_pos.mpr (hi.not_isRoot_of_natDegree_ne_one (by omega))
  have cv : Tendsto (fun d : ℤ => 1 / (d : ℚ)) cofinite (𝓝 0) := by
    rw [Int.cofinite_eq]
    have ht : Tendsto (fun d : ℤ => (d : ℚ)) (atBot ⊔ atTop) (Bornology.cobounded ℚ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      simpa only [Int.norm_cast_rat, Int.norm_cast_real] using
        (tendsto_norm_atTop_iff_cobounded.mpr (tendsto_intCast_atBot_sup_atTop_cobounded (α := ℝ)))
    simpa only [one_div, Function.comp_def] using tendsto_inv₀_cobounded.comp ht
  let c := |p.eval 0| / 2
  have hc : 0 < c := half_pos (pos 0)
  have tail : ∀ᶠ d : ℤ in cofinite, c < |p.eval (1 / (d : ℚ))| :=
    ((p.continuous.tendsto 0).comp cv).abs.eventually (lt_mem_nhds (half_lt_self (pos 0)))
  have hf := eventually_cofinite.mp tail
  obtain ⟨a, _, ha⟩ := exists_min_image (insert 0 hf.toFinset)
    (fun d : ℤ => |p.eval (1 / (d : ℚ))|) (by simp)
  refine ⟨min c |p.eval (1 / (a : ℚ))|, lt_min hc (pos _), fun d => ?_⟩
  by_cases h : c < |p.eval (1 / (d : ℚ))|
  · exact (min_le_left _ _).trans h.le
  exact (min_le_right _ _).trans (ha d (mem_insert_of_mem (hf.mem_toFinset.mpr h)))

lemma weight_le (p : Polynomial ℚ) (x : ℚ) (hx : 0 ≤ x) (h : x ≤ 4) :
    (∑ i ∈ range (p.natDegree + 1), |p.coeff i| * i * x ^ (i - 1)) ≤
      ∑ i ∈ range (p.natDegree + 1), |p.coeff i| * i * (4 : ℚ) ^ (i - 1) := by
  gcongr

lemma decay (b : ℚ) (c : ℚ) (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, ((k + 3) / (2 : ℚ) ^ k) * b < c := by
  have h : Tendsto (fun k : ℕ => ((k + 3) / (2 : ℝ) ^ k) * (b : ℝ)) atTop (𝓝 0) := by
    simpa [add_mul, div_eq_mul_inv] using
      ((tendsto_pow_const_div_const_pow_of_one_lt 1 (show (1 : ℝ) < 2 by norm_num)).add
        ((tendsto_pow_const_div_const_pow_of_one_lt 0 (show (1 : ℝ) < 2 by norm_num)).const_mul 3)).mul_const (b : ℝ)
  filter_upwards [h.eventually (gt_mem_nhds (show (0 : ℝ) < c by exact_mod_cast hc))] with k hk
  apply (Rat.cast_lt (K := ℝ)).mp
  push_cast
  exact hk

lemma tail_estimate (t : ℤ) :
    ∀ᶠ L : ℕ in atTop,
      |(∑' n : ℕ, 1 / ((2 : ℝ) ^ (n + 1) + t)) -
        ↑(∑ n ∈ range L, 1 / ((2 : ℚ) ^ (n + 1) + t) : ℚ)| ≤ 2 / (2 : ℝ) ^ L := by
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).eventually
    (eventually_ge_atTop |(t : ℝ)|)] with L hL
  exact prefix_error t L hL

lemma radius_limit : Tendsto (fun L : ℕ => 2 / (2 : ℝ) ^ L) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

lemma sum_limit (t : ℤ) :
    Tendsto (fun L : ℕ => (↑(∑ n ∈ range L, 1 / ((2 : ℚ) ^ (n + 1) + t) : ℚ) : ℝ))
      atTop (𝓝 (∑' n : ℕ, 1 / ((2 : ℝ) ^ (n + 1) + t))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ radius_limit
  filter_upwards [tail_estimate t] with L he
  rw [dist_comm, Real.dist_eq]
  exact he

/-- Removing the first summand at an even shift rescales the shift and the value. -/
lemma halve_shift (u : ℤ) :
    (∑' n : ℕ, 1 / ((2 : ℝ) ^ (n + 1) + u)) =
      2 * (∑' n : ℕ, 1 / ((2 : ℝ) ^ (n + 1) + (u + u : ℤ))) -
        ↑(1 / (1 + (u : ℚ)) : ℚ) := by
  let A := fun (t : ℤ) (L : ℕ) => ∑ n ∈ range L, 1 / ((2 : ℚ) ^ (n + 1) + t)
  have double (x : ℚ) : 2 * (1 / (x * 2 + ((u + u : ℤ) : ℚ))) = 1 / (x + u) := by
    rw [Int.cast_add, show x * 2 + (u + u : ℚ) = (x + u) * 2 by ring]
    rw [div_mul_eq_div_div]
    ring
  have step (L : ℕ) : 2 * A (u + u) (L + 1) - 1 / (1 + (u : ℚ)) = A u L := by
    dsimp only [A]
    rw [sum_range_succ', mul_add, Finset.mul_sum, pow_one]
    have first : 2 * (1 / (2 + ((u + u : ℤ) : ℚ))) = 1 / (1 + (u : ℚ)) := by
      simpa only [one_mul] using double 1
    rw [first, add_sub_cancel_right]
    apply sum_congr rfl
    intro n _
    rw [pow_succ (2 : ℚ) (n + 1)]
    exact double _
  apply tendsto_nhds_unique (sum_limit u)
  have lim := (((sum_limit (u + u)).comp (tendsto_add_atTop_nat 1)).const_mul 2).sub_const
    (↑(1 / (1 + (u : ℚ)) : ℚ) : ℝ)
  apply lim.congr'
  filter_upwards with L
  change 2 * (A (u + u) (L + 1) : ℝ) - _ = (A u L : ℝ)
  simpa only [Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat] using
    congrArg (fun q : ℚ => (q : ℝ)) (step L)

lemma weight_bound (p : Polynomial ℚ) (t : ℤ) (ht : t ≠ 0)
    (hn : ∀ n : ℕ, 1 ≤ n → t ≠ -(2 : ℤ) ^ n) :
    let A := fun L : ℕ => ∑ n ∈ range L, 1 / ((2 : ℚ) ^ (n + 1) + t)
    let W := fun x : ℚ => ∑ i ∈ range (p.natDegree + 1), |p.coeff i| * i * x ^ (i - 1)
    ∀ᶠ L : ℕ in atTop, W (|A L| + 2 / 2 ^ L) ≤ W 4 := by
  intro A W
  let s := ∑' n : ℕ, 1 / ((2 : ℝ) ^ (n + 1) + t)
  filter_upwards [tail_estimate t,
    radius_limit.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with L he hl
  change |s - (A L : ℝ)| ≤ _ at he
  apply weight_le _ _ (by positivity)
  have hs : |s| < 5 / 3 := uniform_abs_lt t ht hn
  have ha := abs_sub_le (A L : ℝ) s 0
  rw [sub_zero, sub_zero, abs_sub_comm] at ha
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact (show |(A L : ℝ)| + 2 / 2 ^ L ≤ 4 by linarith)

/-- A polynomial vanishing at the limit would bound the scaled residuals,
including the finitely many terms preceding the tail estimate. -/
lemma odd_nonvanishing (esc : H2) (p : Polynomial ℚ) (hm : p.Monic) (hi : Irreducible p)
    (hd : 2 ≤ p.natDegree)
    (ho : ∀ m : ℕ, 2 ≤ m → p ≠ Polynomial.X ^ 2 - Polynomial.C (m : ℚ))
    (t : ℤ) (ht : t ≠ 0) (hn : ∀ n : ℕ, 1 ≤ n → t ≠ -(2 : ℤ) ^ n) (odd : Odd t) :
    Polynomial.aeval (∑' n : ℕ, 1 / ((2 : ℝ) ^ (n + 1) + t)) p ≠ 0 := by
  intro hz
  let A := fun L : ℕ => ∑ n ∈ range L, 1 / ((2 : ℚ) ^ (n + 1) + t)
  let W := fun x : ℚ => ∑ i ∈ range (p.natDegree + 1), |p.coeff i| * i * x ^ (i - 1)
  let s := ∑' n : ℕ, 1 / ((2 : ℝ) ^ (n + 1) + t)
  let R := fun L : ℕ => 2 ^ L * |p.eval (A L)|
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tail_estimate t).and (weight_bound p t ht hn))
  obtain ⟨k, _, hk⟩ := exists_max_image (range (N + 1)) R (by simp)
  obtain ⟨L, hL⟩ := esc p hm hi hd ho t odd (max (R k) (2 * W 4))
  change max (R k) (2 * W 4) < R L at hL
  rcases lt_or_ge L N with hl | hl
  · exact (max_lt_iff.mp hL).1.not_ge (hk L (mem_range.mpr (by omega)))
  obtain ⟨he, hb⟩ := hN L hl
  have hr := polynomial_root_bound p (A L) s (2 / 2 ^ L) (by positivity) hz
    (by push_cast; exact he)
  have hu : |p.eval (A L)| ≤ 2 / (2 : ℚ) ^ L * W (|A L| + 2 / 2 ^ L) :=
    (Rat.cast_le (K := ℝ)).mp (by rw [Rat.cast_abs, Rat.cast_mul]; exact hr)
  have hv := hu.trans (mul_le_mul_of_nonneg_left hb (by positivity))
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm] at hv
  exact (max_lt_iff.mp hL).2.not_ge hv

/-- Descent on the absolute value of the shift. -/
lemma no_irrational_integral (esc : H2) (t : ℤ) (ht : t ≠ 0)
    (hn : ∀ n : ℕ, 1 ≤ n → t ≠ -(2 : ℤ) ^ n) :
    let s := ∑' n : ℕ, 1 / ((2 : ℝ) ^ (n + 1) + t)
    IsIntegral ℚ s → Irrational s → False := by
  induction t using (measure Int.natAbs).wf.induction with
  | h t ih =>
    intro s halg hirr
    rcases Int.even_or_odd t with ⟨u, rfl⟩ | odd
    · have hu : ∀ n : ℕ, 1 ≤ n → u ≠ -(2 : ℤ) ^ n := by
        intro n h e
        apply hn (n + 1) (by omega)
        rw [pow_succ, e]
        ring
      apply ih u (show u.natAbs < (u + u).natAbs by omega) (by omega) hu
      · rw [halve_shift]
        have htwo : IsIntegral ℚ (2 : ℝ) := by
          simpa using (isAlgebraic_ratCast ℚ (A := ℝ) 2).isIntegral
        exact (htwo.mul halg).sub (isAlgebraic_ratCast ℚ _).isIntegral
      · rw [halve_shift]
        apply Irrational.sub_ratCast
        simpa only [Nat.cast_ofNat] using hirr.natCast_mul (m := 2) (by decide)
    · let p := minpoly ℚ s
      have hd : 2 ≤ p.natDegree := (minpoly.two_le_natDegree_iff halg).mpr hirr
      have ho : ∀ m : ℕ, 2 ≤ m → p ≠ Polynomial.X ^ 2 - Polynomial.C (m : ℚ) := by
        intro m hm he
        have hr : Polynomial.aeval s p = 0 := minpoly.aeval _ _
        rw [he] at hr
        apply square_ne_large_integer t ht hn m hm
        simpa [s, sub_eq_zero] using hr
      exact odd_nonvanishing esc p (minpoly.monic halg) (minpoly.irreducible halg)
        hd ho t ht hn odd (minpoly.aeval _ _)

lemma inner (esc : H2) (p : Polynomial ℚ) (hi : Irreducible p) (hd : 2 ≤ p.natDegree)
    (t : ℤ) (ht : t ≠ 0) (hn : ∀ n : ℕ, 1 ≤ n → t ≠ -(2 : ℤ) ^ n) :
    let A := fun L : ℕ => ∑ n ∈ range L, 1 / ((2 : ℚ) ^ (n + 1) + t)
    let W := fun x : ℚ => ∑ i ∈ range (p.natDegree + 1), |p.coeff i| * i * x ^ (i - 1)
    ∀ᶠ L : ℕ in atTop, (2 / (2 : ℚ) ^ L) * W (|A L| + 2 / 2 ^ L) < |p.eval (A L)| := by
  intro A W
  let s := ∑' n : ℕ, 1 / ((2 : ℝ) ^ (n + 1) + t)
  have nz : Polynomial.aeval s p ≠ 0 := by
    intro hz
    have alg : IsAlgebraic ℚ s := ⟨p, hi.ne_zero, hz⟩
    apply no_irrational_integral esc t ht hn alg.isIntegral
    rintro ⟨q, hq⟩
    change (q : ℝ) = s at hq
    rw [← hq] at hz
    change Polynomial.aeval (algebraMap ℚ ℝ q) p = 0 at hz
    rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval] at hz
    apply hi.not_isRoot_of_natDegree_ne_one (by omega) (x := q)
    exact (algebraMap ℚ ℝ).injective (hz.trans (map_zero _).symm)
  have ev := ((p.continuous_aeval.tendsto s).comp (sum_limit t)).abs
  have low := (radius_limit.mul_const (W 4 : ℝ)).eventually_lt ev
    (by simpa using abs_pos.mpr nz)
  filter_upwards [weight_bound p t ht hn, low] with L hb hl
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb (by positivity))
  apply (Rat.cast_lt (K := ℝ)).mp
  change 2 / (2 : ℝ) ^ L * (W 4 : ℝ) < |Polynomial.aeval (algebraMap ℚ ℝ (A L)) p| at hl
  rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval] at hl
  rw [Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_abs]
  exact hl

theorem main : H1 → H2 → OMA.R_Erdos1050_erdos_1050_variants_transcendental_R1.H2 := by
  intro sep esc p hm hi hd _
  let W := (fun x : ℚ => ∑ i ∈ range (p.natDegree + 1), |p.coeff i| * i * x ^ (i - 1))
  obtain ⟨c, hc, hsep⟩ := sep p hm hi hd
  obtain ⟨K, hk, hu⟩ := ((decay (W 4) c hc).and (decay 1 1 (by norm_num))).exists
  rw [mul_one] at hu
  let S := Ioo (-(2 : ℤ) ^ (K + 1)) (2 ^ (K + 1))
  have allL : ∀ᶠ L : ℕ in atTop, ∀ t ∈ S, t ≠ 0 →
      (∀ j ∈ range (K + 1), t ≠ -(2 : ℤ) ^ (j + 1)) →
      (2 / (2 : ℚ) ^ L) * W (|(∑ n ∈ range L, 1 / ((2 : ℚ) ^ (n + 1) + t))| + 2 / 2 ^ L) <
        |p.eval ((∑ n ∈ range L, 1 / ((2 : ℚ) ^ (n + 1) + t)))| := by
    apply (eventually_all_finset S).mpr
    intro t ht
    by_cases h : t ≠ 0 ∧ ∀ j ∈ range (K + 1), t ≠ -(2 : ℤ) ^ (j + 1)
    · have hn : ∀ n : ℕ, 1 ≤ n → t ≠ -(2 : ℤ) ^ n := by
        rintro (_ | n) hn
        · omega
        by_cases hn' : n < K + 1
        · exact h.2 n (mem_range.mpr hn')
        have hp := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by decide) (show K + 1 ≤ n + 1 by omega)
        have hl := (mem_Ioo.mp ht).1
        omega
      filter_upwards [inner esc p hi hd t h.1 hn] with L hl
      exact fun _ _ => hl
    exact Eventually.of_forall fun _ a b => (h ⟨a,b⟩).elim
  obtain ⟨L, hl, hL⟩ := (allL.and (eventually_ge_atTop (K + 2))).exists
  refine ⟨K,L,hL,?_,hl⟩
  intro d _
  have ha : |1 / (d : ℚ)| ≤ 1 := by
    by_cases hz : d = 0
    · simp [hz]
    rw [abs_div, abs_one]
    exact one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 1)
      (show (1 : ℚ) ≤ |(d : ℚ)| by exact_mod_cast (show (1 : ℤ) ≤ |d| by have := abs_pos.mpr hz; omega)) |>.trans (by norm_num)
  apply lt_of_le_of_lt _ (hk.trans_le (hsep d))
  exact mul_le_mul_of_nonneg_left (weight_le p _ (by positivity) (by linarith)) (by positivity)

end OMA.R_Erdos1050_erdos_1050_variants_transcendental_R1_H2_R2
