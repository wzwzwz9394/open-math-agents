import OMAReductions.R_Erdos1002_erdos_1002_R1_H1_R1

/-! Midpoint quadrature for the fractional part sum. -/

open MeasureTheory Finset Set

private noncomputable def mid (q j : ℕ) : ℝ := (j + 1/2 : ℝ) / q

private lemma localFract {q k : ℕ} (hq : 0 < q) (hk : 0 < k) (hd : k ∣ q)
    (j : ℕ) {x : ℝ} (hx : x ∈ Ioo (-(1/2 : ℝ)) (1/2)) :
    Int.fract ((mid q j + x / q) * k) =
      Int.fract (mid q j * k) + x / q * k ∧ 0 < Int.fract (mid q j * k) := by
  obtain ⟨d, rfl⟩ := hd
  have hd' : 0 < d := Nat.pos_of_mul_pos_left hq
  have hD : (0 : ℝ) < d := by positivity
  have hK : (0 : ℝ) < k := by positivity
  have H (u : ℝ) (hu : u ∈ Ioo (-(1/2 : ℝ)) (1/2)) :
      Int.fract ((mid (k*d) j + u / ↑(k*d)) * k) =
        ((j % d : ℕ) + 1/2 + u : ℝ) / d := by
    obtain ⟨hl, hr⟩ := hu
    have he : ((j % d : ℕ) : ℝ) + 1 ≤ d := by exact_mod_cast Nat.mod_lt j hd'
    refine Int.fract_eq_iff.mpr ⟨div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (j%d)]) hD.le,
      (div_lt_iff₀ hD).mpr (by linarith), ((j / d : ℕ) : ℤ), ?_⟩
    have e := congrArg (Nat.cast : ℕ → ℝ) (Nat.mod_add_div j d)
    unfold mid
    rw [Int.cast_natCast]
    push_cast at e ⊢
    field_simp
    linear_combination -2 * e
  have h := H 0 (by constructor <;> norm_num)
  simp only [zero_div, add_zero] at h
  rw [H x hx, h]
  constructor
  · push_cast
    field_simp
  · positivity

private noncomputable def wave (x : ℝ) := Complex.exp (x * Complex.I)

private lemma grid {q : ℕ} (hq : 0 < q) (f : ℝ → ℂ) (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ = 1) (g : ℝ → ℂ) (c : ℕ → ℂ)
    (h : ∀ j, ∀ x ∈ Ioo (-(1/2 : ℝ)) (1/2), f (mid q j + x/q) = c j * g x) :
    (∫ x in Ioo (0 : ℝ) 1, f x) =
      (∑ j ∈ range q, c j) / q * ∫ x in Ioo (-(1/2 : ℝ)) (1/2), g x := by
  have hQ : (q : ℝ) ≠ 0 := by positivity
  have hC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  let a := fun i : ℕ => (i : ℝ) / q
  have hi (i : ℕ) (_ : i < q) : IntervalIntegrable f volume (a i) (a (i+1)) := by
    apply intervalIntegrable_iff.mpr
    rw [Set.uIoc]
    exact Integrable.of_bound hf.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => (hb x).le)
  have hs := intervalIntegral.sum_integral_adjacent_intervals hi
  rw [show a 0 = 0 by simp [a], show a q = 1 from div_self hQ,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hs
  rw [← hs, Finset.sum_div, Finset.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  have ht := intervalIntegral.integral_comp_add_div (a := -(1/2 : ℝ)) (b := 1/2) f hQ (mid q j)
  rw [show mid q j + -(1/2 : ℝ) / q = a j by unfold mid a; ring,
      show mid q j + (1/2 : ℝ) / q = a (j+1) by unfold mid a; push_cast; ring,
      Complex.real_smul, Complex.ofReal_natCast, intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo] at ht
  apply mul_left_cancel₀ hC
  rw [← ht, ← mul_assoc, mul_div_cancel₀ _ hC, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo (h j)

private lemma waveSum (q : ℕ) (b : ℕ → ℝ)
    (h : ∀ j < q, b (q-1-j) = -b j) :
    ∑ j ∈ range q, wave (b j) = ↑(∑ j ∈ range q, Real.cos (b j)) := by
  have e := sum_range_reflect (fun j => wave (b j)) q
  calc
    _ = ∑ j ∈ range q, (wave (b j) + wave (b (q-1-j))) / 2 := by
      rw [← Finset.sum_div, sum_add_distrib, e]
      ring
    _ = _ := by
      rw [Complex.ofReal_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [h j (mem_range.mp hj), Complex.ofReal_cos, Complex.cos, wave, wave, Complex.ofReal_neg]

private lemma midMod (q j k : ℕ) :
    Int.fract (mid q j * k) = ((((2*j+1)*k) % (2*q) : ℕ) : ℝ) / (2*q) := by
  rw [show mid q j * k = (↑((2*j+1)*k : ℕ) : ℝ) / ↑(2*q : ℕ) by
        unfold mid; push_cast; ring, Int.fract_div_natCast_eq_div_natCast_mod]
  push_cast
  rfl

theorem OMA.solution : OMA.R_Erdos1002_erdos_1002_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos1002_erdos_1002_R1_H1_R1.H1
  intro sample cell n hn t
  let s := Finset.Icc 1 n
  let m := ∑ k ∈ s, k
  let q := m * n.factorial
  have hm : 0 < m := Finset.sum_pos (fun k hk => (Finset.mem_Icc.mp hk).1)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hf := Nat.factorial_pos n
  have hq : 0 < q := Nat.mul_pos hm hf
  have hQ : (q : ℝ) ≠ 0 := by positivity
  have hd (k : ℕ) (hk : k ∈ s) : k ∣ q :=
    dvd_mul_of_dvd_right (Nat.dvd_factorial (Finset.mem_Icc.mp hk).1
      (Finset.mem_Icc.mp hk).2) _
  let S := fun y : ℝ => ∑ k ∈ s, (1/2 - Int.fract (y*k))
  let b := fun j => t / Real.log n * S (mid q j)
  let r := -t / Real.log n * (1 / (n.factorial : ℝ))
  have hr (j : ℕ) (hj : j < q) : b (q-1-j) = -b j := by
    have e : mid q (q-1-j) = 1 - mid q j := by
      unfold mid
      rw [Nat.cast_sub (by omega : j ≤ q-1), Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
      field_simp
      <;> ring
    unfold b S
    rw [e, ← mul_neg, ← Finset.sum_neg_distrib]
    apply congrArg (fun z : ℝ => t / Real.log n * z)
    refine sum_congr rfl fun k hk => ?_
    have hp := (localFract hq (Finset.mem_Icc.mp hk).1 (hd k hk) j
      (x := 0) (by constructor <;> norm_num)).2
    rw [sub_mul, one_mul, sub_eq_add_neg (k : ℝ), Int.fract_natCast_add, Int.fract_neg hp.ne']
    ring
  have hc (j : ℕ) {x : ℝ} (hx : x ∈ Ioo (-(1/2 : ℝ)) (1/2)) :
      S (mid q j + x/q) = S (mid q j) - x / n.factorial := by
    have e : x / n.factorial = ∑ k ∈ s, x / q * k := by
      rw [← Finset.mul_sum, ← Nat.cast_sum]
      change x / n.factorial = x / ↑(m * n.factorial) * m
      push_cast
      field_simp
    unfold S
    rw [e, ← Finset.sum_sub_distrib]
    refine sum_congr rfl fun k hk => ?_
    rw [(localFract hq (Finset.mem_Icc.mp hk).1 (hd k hk) j hx).1]
    ring
  have he : (∑ j ∈ range q, wave (b j)) / (q : ℂ) = ↑(sample n t) := by
    rw [waveSum q b hr]
    unfold sample b S
    simp only [midMod, Complex.ofReal_div, Complex.ofReal_natCast, s, q, m]
  let F := fun y : ℝ => 1 / Real.log n * S y
  have hF : Measurable F := by unfold F S; fun_prop
  have hg := grid hq (fun y => wave (t * F y)) (by unfold wave; fun_prop)
    (fun y => Complex.norm_exp_ofReal_mul_I _) (fun x => wave (r*x)) (fun j => wave (b j))
    (by
      intro j x hx
      have e : t * F (mid q j + x/q) = b j + r*x := by
        unfold F b r
        rw [hc j hx]
        ring
      rw [e, wave, wave, wave, Complex.ofReal_add, add_mul, Complex.exp_add])
  rw [he] at hg
  change charFun ((volume.restrict (Ioo (0 : ℝ) 1)).map F) t =
    (sample n t : ℂ) * charFun cell r
  rw [charFun_apply_real, integral_map hF.aemeasurable (by fun_prop), charFun_apply_real]
  simpa only [wave, Complex.ofReal_mul, cell] using hg
