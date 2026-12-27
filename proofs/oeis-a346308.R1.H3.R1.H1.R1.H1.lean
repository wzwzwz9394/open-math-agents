import OMAReductions.R_oeis_a346308_R1_H3_R1_H1_R1

-- Step oeis-a346308.R1.H3.R1.H1.R1.H1
-- Credit: @benfavre

open Real Finset Filter MeasureTheory Set
open scoped Classical Topology BigOperators

section Weyl2D

private abbrev T2 := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

private instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

private noncomputable def mode (j k : ℤ) (x y : ℝ) : ℂ :=
  Complex.exp (2 * ↑Real.pi * Complex.I * ((j : ℂ) * (x : ℂ) + (k : ℂ) * (y : ℂ)))

private lemma mode_periodic_x (j k : ℤ) (x y : ℝ) : mode j k (x + 1) y = mode j k x y := by
  simp only [mode]
  have h : 2 * ↑Real.pi * Complex.I * ((j : ℂ) * ((x + 1 : ℝ) : ℂ) + (k : ℂ) * (y : ℂ)) =
      2 * ↑Real.pi * Complex.I * ((j : ℂ) * (x : ℂ) + (k : ℂ) * (y : ℂ)) +
      (j : ℂ) * (2 * ↑Real.pi * Complex.I) := by push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma mode_periodic_y (j k : ℤ) (x y : ℝ) : mode j k x (y + 1) = mode j k x y := by
  simp only [mode]
  have h : 2 * ↑Real.pi * Complex.I * ((j : ℂ) * (x : ℂ) + (k : ℂ) * ((y + 1 : ℝ) : ℂ)) =
      2 * ↑Real.pi * Complex.I * ((j : ℂ) * (x : ℂ) + (k : ℂ) * (y : ℂ)) +
      (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma mode_mul (j₁ k₁ j₂ k₂ : ℤ) (x y : ℝ) :
    mode j₁ k₁ x y * mode j₂ k₂ x y = mode (j₁ + j₂) (k₁ + k₂) x y := by
  simp only [mode, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma mode_zero (x y : ℝ) : mode 0 0 x y = 1 := by
  simp [mode]

private lemma mode_orbit (j k : ℤ) (t : ℕ) :
    mode j k ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) =
      (Complex.exp (2 * ↑Real.pi * Complex.I *
        (((j : ℝ) * (1 / √2) + (k : ℝ) * (1 / √3) : ℝ) : ℂ))) ^ t := by
  simp only [mode, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma norm_exp_two_pi_I_mul_real (r : ℝ) :
    ‖Complex.exp (2 * ↑Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
  have h : 2 * ↑Real.pi * Complex.I * (r : ℂ) = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma integral_mode_1d (n : ℤ) :
    (∫ x in (0 : ℝ)..1, Complex.exp (2 * ↑Real.pi * Complex.I * ((n : ℂ) * (x : ℂ)))) =
      if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn
    simp
  · rw [if_neg hn]
    set c : ℂ := 2 * ↑Real.pi * Complex.I * (n : ℂ)
    have hc : c ≠ 0 := by
      dsimp [c]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact Int.cast_ne_zero.mpr hn
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c)
          (Complex.exp (2 * ↑Real.pi * Complex.I * ((n : ℂ) * (x : ℂ)))) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      have h2 := (Complex.hasDerivAt_exp (c * (x : ℂ))).comp x h1
      have h3 := h2.div_const c
      have heq : Complex.exp (c * (x : ℂ)) * c / c =
          Complex.exp (2 * ↑Real.pi * Complex.I * ((n : ℂ) * (x : ℂ))) := by
        rw [mul_div_cancel_right₀ _ hc]
        congr 1
        dsimp [c]
        ring
      rwa [heq] at h3
    have hint : IntervalIntegrable
        (fun x : ℝ => Complex.exp (2 * ↑Real.pi * Complex.I * ((n : ℂ) * (x : ℂ))))
        volume 0 1 := by
      apply Continuous.intervalIntegrable
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h1 : Complex.exp (c * (1 : ℝ)) = 1 := by
      have : c * ((1 : ℝ) : ℂ) = (n : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        dsimp [c]; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    have h0 : Complex.exp (c * (0 : ℝ)) = 1 := by simp
    rw [h1, h0, sub_self]

private lemma integral_mode_2d (j k : ℤ) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, mode j k x y) =
      if j = 0 ∧ k = 0 then 1 else 0 := by
  have hsplit : ∀ x y : ℝ,
      mode j k x y =
        Complex.exp (2 * ↑Real.pi * Complex.I * ((j : ℂ) * (x : ℂ))) *
        Complex.exp (2 * ↑Real.pi * Complex.I * ((k : ℂ) * (y : ℂ))) := by
    intro x y
    simp only [mode, ← Complex.exp_add]
    congr 1; ring
  simp_rw [hsplit, intervalIntegral.integral_const_mul, integral_mode_1d]
  rw [intervalIntegral.integral_mul_const, integral_mode_1d]
  by_cases hj : j = 0 <;> by_cases hk : k = 0 <;> simp [hj, hk]

private lemma weyl_mode (j k : ℤ) :
    Tendsto
      (fun L : ℕ =>
        ((1 / (L : ℝ) : ℝ) : ℂ) *
          ∑ t ∈ Finset.range L, mode j k ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)))
      atTop
      (nhds (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, mode j k x y)) := by
  rw [integral_mode_2d]
  by_cases hjk : j = 0 ∧ k = 0
  · rcases hjk with ⟨rfl, rfl⟩
    simp only [and_self, if_true, mode_zero, sum_const, card_range, nsmul_eq_mul, mul_one]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hL0c : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL0
    push_cast
    field_simp [hL0c]
  · rw [if_neg hjk]
    have hpair : (j, k) ≠ (0, 0) := by
      intro h
      exact hjk ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    set z : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I *
      (((j : ℝ) * (1 / √2) + (k : ℝ) * (1 / √3) : ℝ) : ℂ))
    have hz1 : z - 1 ≠ 0 := OMA.R_oeis_a346308_R1_H3_R1_H1_R1.denom_ne_zero j k hpair
    have hznorm : ‖z‖ = 1 := norm_exp_two_pi_I_mul_real _
    have hpos : 0 < ‖z - 1‖ := norm_pos_iff.mpr hz1
    have hbound : ∀ L : ℕ, 1 ≤ L →
        ‖((1 / (L : ℝ) : ℝ) : ℂ) *
          ∑ t ∈ Finset.range L, mode j k ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3))‖ ≤
        (2 / ‖z - 1‖) / (L : ℝ) := by
      intro L hL
      simp_rw [mode_orbit]
      have hgeom : (∑ t ∈ Finset.range L, z ^ t) = (z ^ L - 1) / (z - 1) := by
        have h := mul_geom_sum z L
        rw [eq_div_iff hz1]
        linear_combination h
      rw [hgeom, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ 1 / (L : ℝ)), norm_div]
      have hnum : ‖z ^ L - 1‖ ≤ 2 := by
        calc ‖z ^ L - 1‖ ≤ ‖z ^ L‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = ‖z‖ ^ L + 1 := by rw [norm_pow, norm_one]
          _ = 2 := by rw [hznorm, one_pow]; norm_num
      have hdiv : ‖z ^ L - 1‖ / ‖z - 1‖ ≤ 2 / ‖z - 1‖ :=
        div_le_div_of_nonneg_right hnum hpos.le
      calc (1 / (L : ℝ)) * (‖z ^ L - 1‖ / ‖z - 1‖)
          ≤ (1 / (L : ℝ)) * (2 / ‖z - 1‖) := mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = (2 / ‖z - 1‖) / (L : ℝ) := by ring
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((2 / ‖z - 1‖) / ε)
    refine ⟨max N 1, fun L hL => ?_⟩
    rw [dist_zero_right]
    have hL1 : 1 ≤ L := le_of_max_le_right hL
    have hLN : (N : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_of_max_le_left hL
    have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
    calc ‖((1 / (L : ℝ) : ℝ) : ℂ) *
          ∑ t ∈ Finset.range L, mode j k ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3))‖
        ≤ (2 / ‖z - 1‖) / (L : ℝ) := hbound L hL1
      _ < ε := by
          rw [div_lt_iff₀ hLpos]
          have h1 : (2 / ‖z - 1‖) / ε < (L : ℝ) := hN.trans_le hLN
          rwa [div_lt_iff₀ hε, mul_comm] at h1

private lemma periodic_add_int {f : ℝ → ℝ} (hf : ∀ x, f (x + 1) = f x) (x : ℝ) (n : ℤ) :
    f (x + n) = f x := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    rw [show x + ((k : ℝ) + 1) = (x + k) + 1 by ring, hf, ih]
  | pred k ih =>
    push_cast at ih ⊢
    have h := hf (x - (k : ℝ) - 1)
    rw [show x - (k : ℝ) - 1 + 1 = x - k by ring] at h
    rw [show x + (-(k : ℝ) - 1) = x - (k : ℝ) - 1 by ring, ← h]
    simpa [sub_eq_add_neg] using ih

private lemma addCircle_mk_eq_iff (x y : ℝ) :
    (x : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ)) ↔ ∃ n : ℤ, y = x + n := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hn
    linarith
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    simp only [zsmul_eq_mul, mul_one]
    ring

private lemma isQuotientMap_t2 :
    Topology.IsQuotientMap
      (fun p : ℝ × ℝ => ((p.1 : AddCircle (1 : ℝ)), (p.2 : AddCircle (1 : ℝ)))) := by
  have h1 := QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples (1 : ℝ))
  exact (h1.prodMap h1).isQuotientMap

private noncomputable def liftT2 (h : ℝ → ℝ → ℝ)
    (hc : Continuous (fun p : ℝ × ℝ => h p.1 p.2))
    (hx : ∀ x y, h (x + 1) y = h x y)
    (hy : ∀ x y, h x (y + 1) = h x y) : C(T2, ℝ) := by
  let f : T2 → ℝ := fun p =>
    Quotient.liftOn₂ p.1 p.2 h (by
      intro x₁ y₁ x₂ y₂ h1 h2
      have hx12 : (x₁ : AddCircle (1 : ℝ)) = (x₂ : AddCircle (1 : ℝ)) := Quotient.sound h1
      have hy12 : (y₁ : AddCircle (1 : ℝ)) = (y₂ : AddCircle (1 : ℝ)) := Quotient.sound h2
      obtain ⟨m, rfl⟩ := (addCircle_mk_eq_iff x₁ x₂).mp hx12
      obtain ⟨n, rfl⟩ := (addCircle_mk_eq_iff y₁ y₂).mp hy12
      have step1 : h (x₁ + m) (y₁ + n) = h x₁ (y₁ + n) :=
        periodic_add_int (f := fun x => h x (y₁ + n)) (fun x => hx x (y₁ + n)) x₁ m
      have step2 : h x₁ (y₁ + n) = h x₁ y₁ :=
        periodic_add_int (f := fun y => h x₁ y) (fun y => hy x₁ y) y₁ n
      exact (step1.trans step2).symm)
  refine ⟨f, ?_⟩
  rw [isQuotientMap_t2.continuous_iff]
  exact hc

private lemma liftT2_apply (h : ℝ → ℝ → ℝ)
    (hc : Continuous (fun p : ℝ × ℝ => h p.1 p.2))
    (hx : ∀ x y, h (x + 1) y = h x y)
    (hy : ∀ x y, h x (y + 1) = h x y) (x y : ℝ) :
    liftT2 h hc hx hy ((x : AddCircle (1 : ℝ)), (y : AddCircle (1 : ℝ))) = h x y :=
  rfl

private def IsTrigPoly (F : C(T2, ℝ)) : Prop :=
  ∃ L : List (ℂ × ℤ × ℤ), ∀ x y : ℝ,
    (F ((x : AddCircle (1 : ℝ)), (y : AddCircle (1 : ℝ))) : ℂ) =
      (L.map (fun t => t.1 * mode t.2.1 t.2.2 x y)).sum

private def trigSubalg : Subalgebra ℝ C(T2, ℝ) where
  carrier := {F | IsTrigPoly F}
  mul_mem' := by
    rintro F G ⟨L₁, hL₁⟩ ⟨L₂, hL₂⟩
    refine ⟨L₁.flatMap (fun a => L₂.map (fun b => (a.1 * b.1, a.2.1 + b.2.1, a.2.2 + b.2.2))), ?_⟩
    intro x y
    simp only [ContinuousMap.mul_apply, Complex.ofReal_mul, hL₁ x y, hL₂ x y]
    clear hL₁ hL₂
    induction L₁ with
    | nil => simp
    | cons a l₁ ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons, add_mul, ih]
      congr 1
      clear ih
      induction L₂ with
      | nil => simp
      | cons b l₂ ih2 =>
        simp only [List.map_cons, List.sum_cons, mul_add, ih2]
        congr 1
        rw [← mode_mul]
        ring
  add_mem' := by
    rintro F G ⟨L₁, hL₁⟩ ⟨L₂, hL₂⟩
    refine ⟨L₁ ++ L₂, ?_⟩
    intro x y
    simp only [ContinuousMap.add_apply, Complex.ofReal_add, hL₁ x y, hL₂ x y,
      List.map_append, List.sum_append]
  algebraMap_mem' := by
    intro r
    refine ⟨[((r : ℂ), 0, 0)], ?_⟩
    intro x y
    simp [mode_zero]

private lemma trigSubalg_separatesPoints : trigSubalg.SeparatesPoints := by
  let cx : C(T2, ℝ) := liftT2 (fun x _ => Real.cos (2 * Real.pi * x)) (by fun_prop)
    (fun x _ => by rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring,
      Real.cos_add_two_pi]) (fun _ _ => rfl)
  let sx : C(T2, ℝ) := liftT2 (fun x _ => Real.sin (2 * Real.pi * x)) (by fun_prop)
    (fun x _ => by rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring,
      Real.sin_add_two_pi]) (fun _ _ => rfl)
  let cy : C(T2, ℝ) := liftT2 (fun _ y => Real.cos (2 * Real.pi * y)) (by fun_prop)
    (fun _ _ => rfl)
    (fun _ y => by rw [show 2 * Real.pi * (y + 1) = 2 * Real.pi * y + 2 * Real.pi by ring,
      Real.cos_add_two_pi])
  let sy : C(T2, ℝ) := liftT2 (fun _ y => Real.sin (2 * Real.pi * y)) (by fun_prop)
    (fun _ _ => rfl)
    (fun _ y => by rw [show 2 * Real.pi * (y + 1) = 2 * Real.pi * y + 2 * Real.pi by ring,
      Real.sin_add_two_pi])
  have hcx : cx ∈ trigSubalg := by
    refine ⟨[((1 / 2 : ℂ), 1, 0), ((1 / 2 : ℂ), -1, 0)], ?_⟩
    intro x y
    simp only [cx, liftT2_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, mode, Int.cast_one, Int.cast_neg, Int.cast_zero, one_mul, zero_mul, add_zero,
      neg_mul]
    rw [Complex.ofReal_cos, Complex.cos]
    have h1 : 2 * ↑Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have h2 : 2 * ↑Real.pi * Complex.I * -(x : ℂ) = -(((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [h1, h2]
    push_cast
    ring
  have hsx : sx ∈ trigSubalg := by
    refine ⟨[((-Complex.I / 2 : ℂ), 1, 0), ((Complex.I / 2 : ℂ), -1, 0)], ?_⟩
    intro x y
    simp only [sx, liftT2_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, mode, Int.cast_one, Int.cast_neg, Int.cast_zero, one_mul, zero_mul, add_zero,
      neg_mul]
    rw [Complex.ofReal_sin, Complex.sin]
    have h1 : 2 * ↑Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have h2 : 2 * ↑Real.pi * Complex.I * -(x : ℂ) = -(((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [h1, h2]
    field_simp [Complex.I_ne_zero]
    ring
  have hcy : cy ∈ trigSubalg := by
    refine ⟨[((1 / 2 : ℂ), 0, 1), ((1 / 2 : ℂ), 0, -1)], ?_⟩
    intro x y
    simp only [cy, liftT2_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, mode, Int.cast_one, Int.cast_neg, Int.cast_zero, one_mul, zero_mul, zero_add,
      neg_mul]
    rw [Complex.ofReal_cos, Complex.cos]
    have h1 : 2 * ↑Real.pi * Complex.I * (y : ℂ) = ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have h2 : 2 * ↑Real.pi * Complex.I * -(y : ℂ) = -(((2 * Real.pi * y : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [h1, h2]
    push_cast
    ring
  have hsy : sy ∈ trigSubalg := by
    refine ⟨[((-Complex.I / 2 : ℂ), 0, 1), ((Complex.I / 2 : ℂ), 0, -1)], ?_⟩
    intro x y
    simp only [sy, liftT2_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, mode, Int.cast_one, Int.cast_neg, Int.cast_zero, one_mul, zero_mul, zero_add,
      neg_mul]
    rw [Complex.ofReal_sin, Complex.sin]
    have h1 : 2 * ↑Real.pi * Complex.I * (y : ℂ) = ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have h2 : 2 * ↑Real.pi * Complex.I * -(y : ℂ) = -(((2 * Real.pi * y : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [h1, h2]
    field_simp [Complex.I_ne_zero]
    ring
  have hsep1 : ∀ a b : ℝ,
      Real.cos (2 * Real.pi * a) = Real.cos (2 * Real.pi * b) →
      Real.sin (2 * Real.pi * a) = Real.sin (2 * Real.pi * b) →
      (a : AddCircle (1 : ℝ)) = (b : AddCircle (1 : ℝ)) := by
    intro a b hcos hsin
    have hexp : Complex.exp (((2 * Real.pi * a : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((2 * Real.pi * b : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    obtain ⟨n, hn⟩ := hexp
    have hpi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have heq_c : (a : ℂ) = (b : ℂ) + (n : ℂ) := by
      apply mul_left_cancel₀ hpi
      push_cast at hn ⊢
      linear_combination hn
    have heq_r : a = b + (n : ℝ) := by
      exact_mod_cast heq_c
    exact ((addCircle_mk_eq_iff a b).mpr ⟨-n, by push_cast; linarith⟩)
  intro p q hpq
  rcases p with ⟨p1, p2⟩
  rcases q with ⟨q1, q2⟩
  induction p1 using QuotientAddGroup.induction_on with
  | H x1 =>
  induction p2 using QuotientAddGroup.induction_on with
  | H y1 =>
  induction q1 using QuotientAddGroup.induction_on with
  | H x2 =>
  induction q2 using QuotientAddGroup.induction_on with
  | H y2 =>
  by_cases hx : (x1 : AddCircle (1 : ℝ)) = (x2 : AddCircle (1 : ℝ))
  · have hy : (y1 : AddCircle (1 : ℝ)) ≠ (y2 : AddCircle (1 : ℝ)) := by
      intro hy; exact hpq (Prod.ext hx hy)
    by_cases hc : Real.cos (2 * Real.pi * y1) = Real.cos (2 * Real.pi * y2)
    · refine ⟨sy, ⟨sy, hsy, rfl⟩, ?_⟩
      intro hs
      exact hy (hsep1 y1 y2 hc hs)
    · exact ⟨cy, ⟨cy, hcy, rfl⟩, hc⟩
  · by_cases hc : Real.cos (2 * Real.pi * x1) = Real.cos (2 * Real.pi * x2)
    · refine ⟨sx, ⟨sx, hsx, rfl⟩, ?_⟩
      intro hs
      exact hx (hsep1 x1 x2 hc hs)
    · exact ⟨cx, ⟨cx, hcx, rfl⟩, hc⟩

private lemma weyl_trigPoly (P : C(T2, ℝ)) (hP : P ∈ trigSubalg) :
    Tendsto
      (fun L : ℕ =>
        (1 / (L : ℝ)) * ∑ t ∈ Finset.range L,
          P (((t : ℝ) * (1 / √2) : AddCircle (1 : ℝ)), ((t : ℝ) * (1 / √3) : AddCircle (1 : ℝ))))
      atTop
      (nhds (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        P ((x : AddCircle (1 : ℝ)), (y : AddCircle (1 : ℝ))))) := by
  obtain ⟨Llist, hLlist⟩ := hP
  have hcomplex :
      Tendsto
        (fun L : ℕ =>
          ((1 / (L : ℝ) : ℝ) : ℂ) * ∑ t ∈ Finset.range L,
            (Llist.map (fun a => a.1 *
              mode a.2.1 a.2.2 ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)))).sum)
        atTop
        (nhds (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
          (Llist.map (fun a => a.1 * mode a.2.1 a.2.2 x y)).sum)) := by
    clear hLlist
    induction Llist with
    | nil =>
      simp only [List.map_nil, List.sum_nil, sum_const_zero, mul_zero,
        intervalIntegral.integral_zero]
      exact tendsto_const_nhds
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, sum_add_distrib, mul_add]
      have hhead :
          Tendsto
            (fun L : ℕ =>
              ((1 / (L : ℝ) : ℝ) : ℂ) * ∑ t ∈ Finset.range L,
                a.1 * mode a.2.1 a.2.2 ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)))
            atTop
            (nhds (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, a.1 * mode a.2.1 a.2.2 x y)) := by
        have h1 := (weyl_mode a.2.1 a.2.2).const_mul a.1
        have hsum_eq : ∀ L : ℕ,
            ((1 / (L : ℝ) : ℝ) : ℂ) * ∑ t ∈ Finset.range L,
              a.1 * mode a.2.1 a.2.2 ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) =
            a.1 * (((1 / (L : ℝ) : ℝ) : ℂ) * ∑ t ∈ Finset.range L,
              mode a.2.1 a.2.2 ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3))) := by
          intro L; rw [← mul_sum]; ring
        simp_rw [hsum_eq, intervalIntegral.integral_const_mul]
        exact h1
      have hadd_int :
          (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
            a.1 * mode a.2.1 a.2.2 x y + (tl.map (fun b => b.1 * mode b.2.1 b.2.2 x y)).sum) =
          (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, a.1 * mode a.2.1 a.2.2 x y) +
          (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
            (tl.map (fun b => b.1 * mode b.2.1 b.2.2 x y)).sum) := by
        have hc1 : Continuous (fun p : ℝ × ℝ => a.1 * mode a.2.1 a.2.2 p.1 p.2) := by
          unfold mode; fun_prop
        have hc2 : Continuous (fun p : ℝ × ℝ =>
            (tl.map (fun b => b.1 * mode b.2.1 b.2.2 p.1 p.2)).sum) := by
          clear ih hhead hc1
          induction tl with
          | nil => simpa using continuous_const
          | cons b tl' ih' =>
            simp only [List.map_cons, List.sum_cons]
            have hcb : Continuous (fun p : ℝ × ℝ => b.1 * mode b.2.1 b.2.2 p.1 p.2) := by
              unfold mode; fun_prop
            exact hcb.add ih'
        have hin : ∀ x : ℝ,
            (∫ y in (0 : ℝ)..1,
              a.1 * mode a.2.1 a.2.2 x y + (tl.map (fun b => b.1 * mode b.2.1 b.2.2 x y)).sum) =
            (∫ y in (0 : ℝ)..1, a.1 * mode a.2.1 a.2.2 x y) +
            (∫ y in (0 : ℝ)..1, (tl.map (fun b => b.1 * mode b.2.1 b.2.2 x y)).sum) := by
          intro x
          exact intervalIntegral.integral_add
            ((hc1.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
            ((hc2.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
        simp_rw [hin]
        refine intervalIntegral.integral_add ?_ ?_
        · apply Continuous.intervalIntegrable
          exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc1 0 1
        · apply Continuous.intervalIntegrable
          exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc2 0 1
      rw [hadd_int]
      exact hhead.add ih
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hcomplex
  have hlhs : ∀ L : ℕ,
      (((1 / (L : ℝ) : ℝ) : ℂ) * ∑ t ∈ Finset.range L,
        (Llist.map (fun a => a.1 *
          mode a.2.1 a.2.2 ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)))).sum).re =
      (1 / (L : ℝ)) * ∑ t ∈ Finset.range L,
        P (((t : ℝ) * (1 / √2) : AddCircle (1 : ℝ)), ((t : ℝ) * (1 / √3) : AddCircle (1 : ℝ))) := by
    intro L
    simp_rw [← hLlist, ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hrhs :
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        (Llist.map (fun a => a.1 * mode a.2.1 a.2.2 x y)).sum).re =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        P ((x : AddCircle (1 : ℝ)), (y : AddCircle (1 : ℝ))) := by
    simp_rw [← hLlist, intervalIntegral.integral_ofReal, Complex.ofReal_re]
  rw [hrhs] at hre
  exact hre.congr hlhs

private lemma weyl_continuous (h : ℝ → ℝ → ℝ)
    (hc : Continuous (fun p : ℝ × ℝ => h p.1 p.2))
    (hx : ∀ x y, h (x + 1) y = h x y)
    (hy : ∀ x y, h x (y + 1) = h x y) :
    Tendsto
      (fun L : ℕ =>
        (1 / (L : ℝ)) * ∑ t ∈ Finset.range L, h ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)))
      atTop
      (nhds (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, h x y)) := by
  let H : C(T2, ℝ) := liftT2 h hc hx hy
  have htop : trigSubalg.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
      trigSubalg trigSubalg_separatesPoints
  have hclos : H ∈ closure (trigSubalg : Set C(T2, ℝ)) := by
    have : H ∈ trigSubalg.topologicalClosure := by rw [htop]; trivial
    exact this
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨P, hP_mem, hP_dist⟩ := Metric.mem_closure_iff.mp hclos (ε / 3) (by positivity)
  have hP_unif : ∀ x y : ℝ,
      |h x y - P ((x : AddCircle (1 : ℝ)), (y : AddCircle (1 : ℝ)))| ≤ ε / 3 := by
    intro x y
    have h1 := ContinuousMap.dist_apply_le_dist ((x : AddCircle (1 : ℝ)), (y : AddCircle (1 : ℝ)))
      (f := H) (g := P)
    rw [Real.dist_eq, liftT2_apply] at h1
    exact h1.trans hP_dist.le
  have hweylP := weyl_trigPoly P hP_mem
  rw [Metric.tendsto_atTop] at hweylP
  obtain ⟨N, hN⟩ := hweylP (ε / 3) (by positivity)
  refine ⟨max N 1, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_of_max_le_right hL
  have hLN : N ≤ L := le_of_max_le_left hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  have h1 :
      |(1 / (L : ℝ)) * ∑ t ∈ Finset.range L, h ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) -
       (1 / (L : ℝ)) * ∑ t ∈ Finset.range L,
         P (((t : ℝ) * (1 / √2) : AddCircle (1 : ℝ)), ((t : ℝ) * (1 / √3) : AddCircle (1 : ℝ)))| ≤
      ε / 3 := by
    rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (L : ℝ))]
    have hsum :
        |∑ t ∈ Finset.range L, (h ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) -
          P (((t : ℝ) * (1 / √2) : AddCircle (1 : ℝ)), ((t : ℝ) * (1 / √3) : AddCircle (1 : ℝ))))| ≤
        ∑ _t ∈ Finset.range L, (ε / 3) := by
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun t _ => hP_unif _ _))
    rw [sum_const, card_range, nsmul_eq_mul] at hsum
    calc (1 / (L : ℝ)) * |∑ t ∈ Finset.range L, _|
        ≤ (1 / (L : ℝ)) * ((L : ℝ) * (ε / 3)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ε / 3 := by field_simp [hLpos.ne']
  have h2 :
      |(1 / (L : ℝ)) * ∑ t ∈ Finset.range L,
         P (((t : ℝ) * (1 / √2) : AddCircle (1 : ℝ)), ((t : ℝ) * (1 / √3) : AddCircle (1 : ℝ))) -
       ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
         P ((x : AddCircle (1 : ℝ)), (y : AddCircle (1 : ℝ)))| < ε / 3 := by
    simpa [Real.dist_eq] using hN L hLN
  have h3 :
      |(∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
          P ((x : AddCircle (1 : ℝ)), (y : AddCircle (1 : ℝ)))) -
       (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, h x y)| ≤ ε / 3 := by
    have hcP : Continuous (fun p : ℝ × ℝ =>
        P ((p.1 : AddCircle (1 : ℝ)), (p.2 : AddCircle (1 : ℝ)))) :=
      P.continuous.comp ((QuotientAddGroup.continuous_mk).prodMap QuotientAddGroup.continuous_mk)
    have hdiff_y : ∀ x : ℝ,
        |(∫ y in (0 : ℝ)..1, P ((x : AddCircle (1 : ℝ)), (y : AddCircle (1 : ℝ)))) -
         (∫ y in (0 : ℝ)..1, h x y)| ≤ ε / 3 := by
      intro x
      have hP_int : IntervalIntegrable
          (fun y => P ((x : AddCircle (1 : ℝ)), (y : AddCircle (1 : ℝ)))) volume 0 1 :=
        (hcP.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
      have hh_int : IntervalIntegrable (fun y => h x y) volume 0 1 :=
        (hc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
      rw [← intervalIntegral.integral_sub hP_int hh_int]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := ε / 3) (f := fun y => P ((x : AddCircle (1 : ℝ)), (y : AddCircle (1 : ℝ))) - h x y)
        (fun y _ => by
          rw [Real.norm_eq_abs, abs_sub_comm]
          exact hP_unif x y)
      simpa [Real.norm_eq_abs] using hnorm
    rw [← intervalIntegral.integral_sub
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcP 0 1).intervalIntegrable 0 1)
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 1).intervalIntegrable 0 1)]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := ε / 3)
      (f := fun x => (∫ y in (0 : ℝ)..1, P ((x : AddCircle (1 : ℝ)), (y : AddCircle (1 : ℝ)))) -
        (∫ y in (0 : ℝ)..1, h x y))
      (fun x _ => by rw [Real.norm_eq_abs]; exact hdiff_y x)
    simpa [Real.norm_eq_abs] using hnorm
  rw [Real.dist_eq]
  have htri : ∀ a b c d : ℝ, |a - d| ≤ |a - b| + |b - c| + |c - d| := by
    intro a b c d
    calc |a - d| = |(a - b) + ((b - c) + (c - d))| := by ring_nf
      _ ≤ |a - b| + |(b - c) + (c - d)| := abs_add_le _ _
      _ ≤ |a - b| + (|b - c| + |c - d|) := by linarith [abs_add_le (b - c) (c - d)]
      _ = |a - b| + |b - c| + |c - d| := by ring
  linarith [htri
    ((1 / (L : ℝ)) * ∑ t ∈ Finset.range L, h ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)))
    ((1 / (L : ℝ)) * ∑ t ∈ Finset.range L,
      P (((t : ℝ) * (1 / √2) : AddCircle (1 : ℝ)), ((t : ℝ) * (1 / √3) : AddCircle (1 : ℝ))))
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, P ((x : AddCircle (1 : ℝ)), (y : AddCircle (1 : ℝ))))
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, h x y)]

end Weyl2D

section Sandwich

private noncomputable def bumpLo (α δ : ℝ) (x : ℝ) : ℝ :=
  max 0 (min 1 (min ((Int.fract x - α) / δ) ((1 - Int.fract x) / δ)))

private noncomputable def bumpHi (α δ : ℝ) (x : ℝ) : ℝ :=
  1 - max 0 (min 1 (min (Int.fract x / δ) ((α - Int.fract x) / δ)))

private lemma bumpLo_periodic (α δ x : ℝ) : bumpLo α δ (x + 1) = bumpLo α δ x := by
  simp [bumpLo, Int.fract_add_one]

private lemma bumpHi_periodic (α δ x : ℝ) : bumpHi α δ (x + 1) = bumpHi α δ x := by
  simp [bumpHi, Int.fract_add_one]

private lemma continuous_fract_comp {φ : ℝ → ℝ} (hφ : Continuous φ) (h01 : φ 0 = φ 1) :
    Continuous (fun x : ℝ => φ (Int.fract x)) := by
  have hlift : Continuous (AddCircle.liftIco (1 : ℝ) 0 φ) :=
    AddCircle.liftIco_zero_continuous (by simpa using h01) hφ.continuousOn
  have heq : (fun x : ℝ => φ (Int.fract x)) =
      (AddCircle.liftIco (1 : ℝ) 0 φ) ∘ (fun x : ℝ => (x : AddCircle (1 : ℝ))) := by
    ext x
    simp only [Function.comp_apply]
    have hmk : (x : AddCircle (1 : ℝ)) = ((Int.fract x : ℝ) : AddCircle (1 : ℝ)) := by
      rw [addCircle_mk_eq_iff]
      refine ⟨-⌊x⌋, ?_⟩
      simp only [Int.fract, Int.cast_neg]
      ring
    rw [hmk, AddCircle.liftIco_zero_coe_apply ⟨Int.fract_nonneg x, by simpa using Int.fract_lt_one x⟩]
  rw [heq]
  exact hlift.comp QuotientAddGroup.continuous_mk

private lemma bumpLo_continuous {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) :
    Continuous (bumpLo α δ) := by
  let φ : ℝ → ℝ := fun t => max 0 (min 1 (min ((t - α) / δ) ((1 - t) / δ)))
  have hφ : Continuous φ := by dsimp [φ]; fun_prop
  have h0 : φ 0 = 0 := by
    dsimp [φ]
    have h1 : (0 - α) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    have h2 : min ((0 - α) / δ) ((1 - 0) / δ) ≤ 0 := le_trans (min_le_left _ _) h1
    have h3 : min 1 (min ((0 - α) / δ) ((1 - 0) / δ)) ≤ 0 := le_trans (min_le_right _ _) h2
    exact max_eq_left h3
  have h1 : φ 1 = 0 := by
    dsimp [φ]
    have h2 : min ((1 - α) / δ) ((1 - 1) / δ) ≤ 0 := by
      have : (1 - 1) / δ = 0 := by simp
      rw [this]; exact min_le_right _ _
    have h3 : min 1 (min ((1 - α) / δ) ((1 - 1) / δ)) ≤ 0 := le_trans (min_le_right _ _) h2
    exact max_eq_left h3
  exact continuous_fract_comp hφ (h0.trans h1.symm)

private lemma bumpHi_continuous {α δ : ℝ} (hα1 : α < 1) (hδ : 0 < δ) :
    Continuous (bumpHi α δ) := by
  let φ : ℝ → ℝ := fun t => 1 - max 0 (min 1 (min (t / δ) ((α - t) / δ)))
  have hφ : Continuous φ := by dsimp [φ]; fun_prop
  have h0 : φ 0 = 1 := by
    dsimp [φ]
    have h2 : min (0 / δ) ((α - 0) / δ) ≤ 0 := by
      rw [zero_div]; exact min_le_left _ _
    have h3 : min 1 (min (0 / δ) ((α - 0) / δ)) ≤ 0 := le_trans (min_le_right _ _) h2
    rw [max_eq_left h3, sub_zero]
  have h1 : φ 1 = 1 := by
    dsimp [φ]
    have ha : (α - 1) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    have h2 : min (1 / δ) ((α - 1) / δ) ≤ 0 := le_trans (min_le_right _ _) ha
    have h3 : min 1 (min (1 / δ) ((α - 1) / δ)) ≤ 0 := le_trans (min_le_right _ _) h2
    rw [max_eq_left h3, sub_zero]
  exact continuous_fract_comp hφ (h0.trans h1.symm)

private lemma bumpLo_bounds {α δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    0 ≤ bumpLo α δ x ∧ bumpLo α δ x ≤ (if α ≤ Int.fract x then 1 else 0) := by
  refine ⟨le_max_left _ _, ?_⟩
  by_cases h : α ≤ Int.fract x
  · rw [if_pos h]
    exact max_le zero_le_one (min_le_left _ _)
  · rw [if_neg h]
    have h1 : (Int.fract x - α) / δ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    have h2 : min 1 (min ((Int.fract x - α) / δ) ((1 - Int.fract x) / δ)) ≤ 0 :=
      le_trans (min_le_right _ _) (le_trans (min_le_left _ _) h1)
    exact max_le le_rfl h2

private lemma bumpHi_bounds {α δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    (if α ≤ Int.fract x then 1 else 0) ≤ bumpHi α δ x ∧ bumpHi α δ x ≤ 1 := by
  have hm_nonneg : 0 ≤ max 0 (min 1 (min (Int.fract x / δ) ((α - Int.fract x) / δ))) :=
    le_max_left _ _
  have hm_le1 : max 0 (min 1 (min (Int.fract x / δ) ((α - Int.fract x) / δ))) ≤ 1 :=
    max_le zero_le_one (min_le_left _ _)
  refine ⟨?_, by dsimp [bumpHi]; linarith⟩
  by_cases h : α ≤ Int.fract x
  · rw [if_pos h]
    dsimp [bumpHi]
    have h1 : (α - Int.fract x) / δ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    have h2 : min 1 (min (Int.fract x / δ) ((α - Int.fract x) / δ)) ≤ 0 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) h1)
    rw [max_eq_left h2, sub_zero]
  · rw [if_neg h]; dsimp [bumpHi]; linarith

private lemma bump_diff_integral_le {α δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : 2 * δ < α) (hδ2 : α + 2 * δ < 1) :
    (∫ x in (0 : ℝ)..1, (bumpHi α δ x - bumpLo α δ x)) ≤ 4 * δ := by
  have hα0 : 0 < α := by linarith
  have hα1 : α < 1 := by linarith
  have hcont : Continuous (fun x => bumpHi α δ x - bumpLo α δ x) :=
    (bumpHi_continuous hα1 hδ0).sub (bumpLo_continuous hα0 hδ0)
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun x => bumpHi α δ x - bumpLo α δ x) volume a b :=
    fun a b => hcont.intervalIntegrable a b
  have hle1 : ∀ x : ℝ, bumpHi α δ x - bumpLo α δ x ≤ 1 := fun x => by
    linarith [(bumpHi_bounds (α := α) hδ0 x).2, (bumpLo_bounds (α := α) hδ0 x).1]
  have hzero1 : ∀ x ∈ Set.Ioo δ (α - δ), bumpHi α δ x - bumpLo α δ x = 0 := by
    intro x ⟨hx1, hx2⟩
    have hx_fr : Int.fract x = x := Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    have hlo : bumpLo α δ x = 0 := by
      have hb := bumpLo_bounds (α := α) hδ0 x
      rw [hx_fr, if_neg (by linarith : ¬ α ≤ x)] at hb
      linarith
    have hhi : bumpHi α δ x = 0 := by
      dsimp [bumpHi]
      rw [hx_fr]
      have a1 : 1 ≤ x / δ := (one_le_div hδ0).mpr (by linarith)
      have a2 : 1 ≤ (α - x) / δ := (one_le_div hδ0).mpr (by linarith)
      have a3 : min 1 (min (x / δ) ((α - x) / δ)) = 1 := min_eq_left (le_min a1 a2)
      rw [a3, max_eq_right zero_le_one, sub_self]
    linarith
  have hzero2 : ∀ x ∈ Set.Ioo (α + δ) (1 - δ), bumpHi α δ x - bumpLo α δ x = 0 := by
    intro x ⟨hx1, hx2⟩
    have hx_fr : Int.fract x = x := Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    have hhi : bumpHi α δ x = 1 := by
      have hb := bumpHi_bounds (α := α) hδ0 x
      rw [hx_fr, if_pos (by linarith : α ≤ x)] at hb
      linarith
    have hlo : bumpLo α δ x = 1 := by
      dsimp [bumpLo]
      rw [hx_fr]
      have a1 : 1 ≤ (x - α) / δ := (one_le_div hδ0).mpr (by linarith)
      have a2 : 1 ≤ (1 - x) / δ := (one_le_div hδ0).mpr (by linarith)
      have a3 : min 1 (min ((x - α) / δ) ((1 - x) / δ)) = 1 := min_eq_left (le_min a1 a2)
      rw [a3, max_eq_right zero_le_one]
    linarith
  have hpiece_le : ∀ a b : ℝ, a ≤ b →
      (∫ x in a..b, (bumpHi α δ x - bumpLo α δ x)) ≤ b - a := by
    intro a b hab
    have h := intervalIntegral.integral_mono_on hab (hint a b) intervalIntegrable_const
      (fun x _ => hle1 x)
    simpa using h
  have hpiece_zero : ∀ a b : ℝ, a ≤ b →
      (∀ x ∈ Set.Ioo a b, bumpHi α δ x - bumpLo α δ x = 0) →
      (∫ x in a..b, (bumpHi α δ x - bumpLo α δ x)) = 0 := by
    intro a b hab hz
    rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_eq_zero_of_forall_eq_zero hz
  have hsplit :
      (∫ x in (0 : ℝ)..1, (bumpHi α δ x - bumpLo α δ x)) =
        (∫ x in (0 : ℝ)..δ, (bumpHi α δ x - bumpLo α δ x)) +
        (∫ x in δ..(α - δ), (bumpHi α δ x - bumpLo α δ x)) +
        (∫ x in (α - δ)..(α + δ), (bumpHi α δ x - bumpLo α δ x)) +
        (∫ x in (α + δ)..(1 - δ), (bumpHi α δ x - bumpLo α δ x)) +
        (∫ x in (1 - δ)..1, (bumpHi α δ x - bumpLo α δ x)) := by
    have s1 := intervalIntegral.integral_add_adjacent_intervals (hint 0 δ) (hint δ 1)
    have s2 := intervalIntegral.integral_add_adjacent_intervals (hint δ (α - δ)) (hint (α - δ) 1)
    have s3 := intervalIntegral.integral_add_adjacent_intervals (hint (α - δ) (α + δ)) (hint (α + δ) 1)
    have s4 := intervalIntegral.integral_add_adjacent_intervals (hint (α + δ) (1 - δ)) (hint (1 - δ) 1)
    linarith
  rw [hsplit,
    hpiece_zero δ (α - δ) (by linarith) hzero1,
    hpiece_zero (α + δ) (1 - δ) (by linarith) hzero2]
  have b1 := hpiece_le 0 δ (by linarith)
  have b2 := hpiece_le (α - δ) (α + δ) (by linarith)
  have b3 := hpiece_le (1 - δ) 1 (by linarith)
  linarith

private lemma weyl_nonneg_rect (α β : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (g : ℝ → ℝ → ℝ)
    (hg_cont : Continuous (fun p : ℝ × ℝ => g p.1 p.2))
    (hgx : ∀ x y, g (x + 1) y = g x y)
    (hgy : ∀ x y, g x (y + 1) = g x y)
    (hg_nonneg : ∀ x y, 0 ≤ g x y) :
    let rect (x y : ℝ) : ℝ := if α ≤ Int.fract x ∧ β ≤ Int.fract y then 1 else 0
    Tendsto
      (fun L : ℕ =>
        (1 / (L : ℝ)) * ∑ t ∈ Finset.range L,
          g ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) *
            rect ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)))
      atTop
      (nhds (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, g x y * rect x y)) := by
  intro rect
  let G : C(T2, ℝ) := liftT2 g hg_cont hgx hgy
  obtain ⟨M, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ x y : ℝ, g x y ≤ M := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn G.continuous.continuousOn
    refine ⟨max C 1, by positivity, fun x y => ?_⟩
    have h1 := hC ((x : AddCircle (1 : ℝ)), (y : AddCircle (1 : ℝ))) (mem_univ _)
    rw [Real.norm_eq_abs, liftT2_apply] at h1
    exact (le_abs_self _).trans (h1.trans (le_max_left _ _))
  have hMpos : 0 < M := hM.1
  have hMle : ∀ x y, g x y ≤ M := hM.2
  have hrect_eq : ∀ x y : ℝ,
      rect x y = (if α ≤ Int.fract x then (1 : ℝ) else 0) * (if β ≤ Int.fract y then 1 else 0) := by
    intro x y
    dsimp [rect]
    by_cases h1 : α ≤ Int.fract x <;> by_cases h2 : β ≤ Int.fract y <;> simp [h1, h2]
  have hrect_int_y : ∀ x : ℝ, IntervalIntegrable (fun y => g x y * rect x y) volume 0 1 := by
    intro x
    have h1 : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
        g x y * rect x y = (if α ≤ Int.fract x then 1 else 0) *
          (Set.Ici β).indicator (fun y => g x y) y := by
      intro y ⟨hy0, hy1⟩
      rw [hrect_eq, Int.fract_eq_self.mpr ⟨hy0.le, hy1⟩]
      by_cases h2 : β ≤ y
      · simp [h2]
      · simp [h2]
    have hae : (fun y => g x y * rect x y) =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)]
        (fun y => (if α ≤ Int.fract x then (1 : ℝ) else 0) *
          (Set.Ici β).indicator (fun y => g x y) y) := by
      change ∀ᵐ y ∂volume.restrict (Set.Ioc (0 : ℝ) 1), _
      rw [ae_restrict_iff' measurableSet_Ioc]
      have hne1 : ∀ᵐ y ∂volume, y ≠ (1 : ℝ) := by
        rw [ae_iff]; simp
      filter_upwards [hne1] with y hy1 ⟨hy0, hy1le⟩
      exact h1 y ⟨hy0, lt_of_le_of_ne hy1le hy1⟩
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine Integrable.congr ?_ hae.symm
    refine Integrable.const_mul ?_ _
    refine Integrable.indicator ?_ measurableSet_Ici
    exact (hg_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hrect_int_x : IntervalIntegrable (fun x => ∫ y in (0 : ℝ)..1, g x y * rect x y) volume 0 1 := by
    have h1 : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        (∫ y in (0 : ℝ)..1, g x y * rect x y) =
          (Set.Ici α).indicator (fun x => ∫ y in β..1, g x y) x := by
      intro x ⟨hx0, hx1⟩
      have hfx : Int.fract x = x := Int.fract_eq_self.mpr ⟨hx0.le, hx1⟩
      by_cases hxα : α ≤ x
      · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hxα)]
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (a := (0 : ℝ)) (b := β) (c := 1)
          ((hrect_int_y x).mono_set (Set.uIcc_subset_uIcc (by simp) (by simp [hβ0.le, hβ1.le])))
          ((hrect_int_y x).mono_set (Set.uIcc_subset_uIcc (by simp [hβ0.le, hβ1.le]) (by simp)))
        rw [← hsplit]
        have hleft : (∫ y in (0 : ℝ)..β, g x y * rect x y) = 0 := by
          rw [intervalIntegral.integral_of_le hβ0.le, integral_Ioc_eq_integral_Ioo]
          refine setIntegral_eq_zero_of_forall_eq_zero (fun y ⟨hy0, hyβ⟩ => ?_)
          rw [hrect_eq, Int.fract_eq_self.mpr ⟨hy0.le, hyβ.trans hβ1⟩, if_neg (not_le.mpr hyβ)]
          ring
        have hright : (∫ y in β..1, g x y * rect x y) = ∫ y in β..1, g x y := by
          rw [intervalIntegral.integral_of_le hβ1.le, intervalIntegral.integral_of_le hβ1.le,
            integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
          refine setIntegral_congr_fun measurableSet_Ioo (fun y ⟨hyβ, hy1⟩ => ?_)
          rw [hrect_eq, hfx, Int.fract_eq_self.mpr ⟨hβ0.le.trans hyβ.le, hy1⟩,
            if_pos hxα, if_pos hyβ.le]
          ring
        rw [hleft, zero_add, hright]
      · rw [Set.indicator_of_notMem (show x ∉ Set.Ici α from hxα)]
        have hz : ∀ y : ℝ, g x y * rect x y = 0 := by
          intro y; rw [hrect_eq, hfx, if_neg hxα]; ring
        simp [hz]
    have hae : (fun x => ∫ y in (0 : ℝ)..1, g x y * rect x y) =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)]
        (fun x => (Set.Ici α).indicator (fun x => ∫ y in β..1, g x y) x) := by
      change ∀ᵐ x ∂volume.restrict (Set.Ioc (0 : ℝ) 1), _
      rw [ae_restrict_iff' measurableSet_Ioc]
      have hne1 : ∀ᵐ x ∂volume, x ≠ (1 : ℝ) := by rw [ae_iff]; simp
      filter_upwards [hne1] with x hx1 ⟨hx0, hx1le⟩
      exact h1 x ⟨hx0, lt_of_le_of_ne hx1le hx1⟩
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine Integrable.congr ?_ hae.symm
    refine Integrable.indicator ?_ measurableSet_Ici
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg_cont β 1).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min (min (min (α / 3) ((1 - α) / 3)) (min (β / 3) ((1 - β) / 3))) (ε / (20 * M))
  have hδ0 : 0 < δ := by
    dsimp [δ]
    apply lt_min
    · apply lt_min <;> apply lt_min <;> linarith
    · positivity
  have hδa1 : 2 * δ < α := by
    have : δ ≤ α / 3 := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
    linarith
  have hδa2 : α + 2 * δ < 1 := by
    have : δ ≤ (1 - α) / 3 := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
    linarith
  have hδb1 : 2 * δ < β := by
    have : δ ≤ β / 3 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    linarith
  have hδb2 : β + 2 * δ < 1 := by
    have : δ ≤ (1 - β) / 3 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    linarith
  have hδeps : 8 * M * δ < ε / 2 := by
    have h1 : δ ≤ ε / (20 * M) := min_le_right _ _
    have h2 : 8 * M * δ ≤ 8 * M * (ε / (20 * M)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 8 * M * (ε / (20 * M)) = 2 / 5 * ε := by field_simp [hMpos.ne']; ring
    linarith
  let lo (x y : ℝ) : ℝ := g x y * bumpLo α δ x * bumpLo β δ y
  let hi (x y : ℝ) : ℝ := g x y * bumpHi α δ x * bumpHi β δ y
  have hlo_cont : Continuous (fun p : ℝ × ℝ => lo p.1 p.2) := by
    dsimp [lo]
    exact (hg_cont.mul ((bumpLo_continuous hα0 hδ0).comp continuous_fst)).mul
      ((bumpLo_continuous hβ0 hδ0).comp continuous_snd)
  have hhi_cont : Continuous (fun p : ℝ × ℝ => hi p.1 p.2) := by
    dsimp [hi]
    exact (hg_cont.mul ((bumpHi_continuous hα1 hδ0).comp continuous_fst)).mul
      ((bumpHi_continuous hβ1 hδ0).comp continuous_snd)
  have hlo_le : ∀ x y, lo x y ≤ g x y * rect x y := by
    intro x y
    dsimp [lo]
    rw [hrect_eq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hg_nonneg x y)
    exact mul_le_mul (bumpLo_bounds hδ0 x).2 (bumpLo_bounds hδ0 y).2
      (bumpLo_bounds hδ0 y).1 (by split_ifs <;> norm_num)
  have hle_hi : ∀ x y, g x y * rect x y ≤ hi x y := by
    intro x y
    dsimp [hi]
    rw [hrect_eq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hg_nonneg x y)
    exact mul_le_mul (bumpHi_bounds hδ0 x).1 (bumpHi_bounds hδ0 y).1
      (by split_ifs <;> norm_num) (le_trans (by split_ifs <;> norm_num) (bumpHi_bounds hδ0 x).1)
  have hint_lo_le :
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, lo x y) ≤
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, g x y * rect x y) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hlo_cont 0 1).intervalIntegrable 0 1)
      hrect_int_x (fun x _ => ?_)
    exact intervalIntegral.integral_mono_on zero_le_one
      ((hlo_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
      (hrect_int_y x) (fun y _ => hlo_le x y)
  have hint_le_hi :
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, g x y * rect x y) ≤
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, hi x y) := by
    refine intervalIntegral.integral_mono_on zero_le_one hrect_int_x
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hhi_cont 0 1).intervalIntegrable 0 1)
      (fun x _ => ?_)
    exact intervalIntegral.integral_mono_on zero_le_one (hrect_int_y x)
      ((hhi_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
      (fun y _ => hle_hi x y)
  have hgap :
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, hi x y) -
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, lo x y) ≤ 8 * M * δ := by
    have hdiff_pt : ∀ x y : ℝ,
        hi x y - lo x y ≤ M * ((bumpHi α δ x - bumpLo α δ x) + (bumpHi β δ y - bumpLo β δ y)) := by
      intro x y
      dsimp [hi, lo]
      have ha1 := bumpLo_bounds (α := α) hδ0 x
      have ha2 := bumpHi_bounds (α := α) hδ0 x
      have hb1 := bumpLo_bounds (α := β) hδ0 y
      have hb2 := bumpHi_bounds (α := β) hδ0 y
      have hdiff_prod : bumpHi α δ x * bumpHi β δ y - bumpLo α δ x * bumpLo β δ y ≤
          (bumpHi α δ x - bumpLo α δ x) + (bumpHi β δ y - bumpLo β δ y) := by
        have h1 : bumpHi α δ x * bumpHi β δ y - bumpLo α δ x * bumpLo β δ y =
            (bumpHi α δ x - bumpLo α δ x) * bumpHi β δ y +
            bumpLo α δ x * (bumpHi β δ y - bumpLo β δ y) := by ring
        have hd1 : 0 ≤ bumpHi α δ x - bumpLo α δ x := by linarith [ha1.2, ha2.1]
        have hd2 : 0 ≤ bumpHi β δ y - bumpLo β δ y := by linarith [hb1.2, hb2.1]
        have hlo_le1 : bumpLo α δ x ≤ 1 := ha1.2.trans (by split_ifs <;> norm_num)
        nlinarith [hb2.2, hlo_le1]
      have hnn : 0 ≤ bumpHi α δ x * bumpHi β δ y - bumpLo α δ x * bumpLo β δ y := by
        have h1 : bumpLo α δ x * bumpLo β δ y ≤ bumpHi α δ x * bumpHi β δ y :=
          mul_le_mul (ha1.2.trans ha2.1) (hb1.2.trans hb2.1) hb1.1 (ha1.1.trans (ha1.2.trans ha2.1))
        linarith
      calc g x y * bumpHi α δ x * bumpHi β δ y - g x y * bumpLo α δ x * bumpLo β δ y
          = g x y * (bumpHi α δ x * bumpHi β δ y - bumpLo α δ x * bumpLo β δ y) := by ring
        _ ≤ M * (bumpHi α δ x * bumpHi β δ y - bumpLo α δ x * bumpLo β δ y) :=
          mul_le_mul_of_nonneg_right (hMle x y) hnn
        _ ≤ M * ((bumpHi α δ x - bumpLo α δ x) + (bumpHi β δ y - bumpLo β δ y)) :=
          mul_le_mul_of_nonneg_left hdiff_prod hMpos.le
    have hcont_rhs : Continuous (fun p : ℝ × ℝ =>
        M * ((bumpHi α δ p.1 - bumpLo α δ p.1) + (bumpHi β δ p.2 - bumpLo β δ p.2))) :=
      continuous_const.mul
        ((((bumpHi_continuous hα1 hδ0).sub (bumpLo_continuous hα0 hδ0)).comp continuous_fst).add
         (((bumpHi_continuous hβ1 hδ0).sub (bumpLo_continuous hβ0 hδ0)).comp continuous_snd))
    rw [← intervalIntegral.integral_sub
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hhi_cont 0 1).intervalIntegrable 0 1)
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hlo_cont 0 1).intervalIntegrable 0 1)]
    have hle_int :
        (∫ x in (0 : ℝ)..1, (∫ y in (0 : ℝ)..1, hi x y) - (∫ y in (0 : ℝ)..1, lo x y)) ≤
        ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
          M * ((bumpHi α δ x - bumpLo α δ x) + (bumpHi β δ y - bumpLo β δ y)) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        (((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hhi_cont 0 1).sub
          (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hlo_cont 0 1)).intervalIntegrable 0 1)
        ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_rhs 0 1).intervalIntegrable 0 1)
        (fun x _ => ?_)
      have hhi_int : IntervalIntegrable (fun y => hi x y) volume 0 1 :=
        (hhi_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
      have hlo_int : IntervalIntegrable (fun y => lo x y) volume 0 1 :=
        (hlo_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
      rw [← intervalIntegral.integral_sub hhi_int hlo_int]
      exact intervalIntegral.integral_mono_on zero_le_one (hhi_int.sub hlo_int)
        ((hcont_rhs.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
        (fun y _ => hdiff_pt x y)
    have hcomp_rhs :
        (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
          M * ((bumpHi α δ x - bumpLo α δ x) + (bumpHi β δ y - bumpLo β δ y))) =
        M * ((∫ x in (0 : ℝ)..1, (bumpHi α δ x - bumpLo α δ x)) +
             (∫ y in (0 : ℝ)..1, (bumpHi β δ y - bumpLo β δ y))) := by
      simp_rw [intervalIntegral.integral_const_mul]
      congr 1
      have hb_int_f : IntervalIntegrable (fun y => bumpHi β δ y - bumpLo β δ y) volume 0 1 :=
        ((bumpHi_continuous hβ1 hδ0).sub (bumpLo_continuous hβ0 hδ0)).intervalIntegrable 0 1
      have ha_int_f : IntervalIntegrable (fun x => bumpHi α δ x - bumpLo α δ x) volume 0 1 :=
        ((bumpHi_continuous hα1 hδ0).sub (bumpLo_continuous hα0 hδ0)).intervalIntegrable 0 1
      have hin : ∀ x : ℝ,
          (∫ y in (0 : ℝ)..1, (bumpHi α δ x - bumpLo α δ x) + (bumpHi β δ y - bumpLo β δ y)) =
          (bumpHi α δ x - bumpLo α δ x) + ∫ y in (0 : ℝ)..1, (bumpHi β δ y - bumpLo β δ y) := by
        intro x
        rw [intervalIntegral.integral_add intervalIntegrable_const hb_int_f]
        simp
      simp_rw [hin]
      rw [intervalIntegral.integral_add ha_int_f intervalIntegrable_const]
      simp
    have ha_int := bump_diff_integral_le hδ0 hδa1 hδa2
    have hb_int := bump_diff_integral_le hδ0 hδb1 hδb2
    rw [hcomp_rhs] at hle_int
    nlinarith
  have hwlo := weyl_continuous lo hlo_cont
    (fun x y => by simp [lo, hgx, bumpLo_periodic])
    (fun x y => by simp [lo, hgy, bumpLo_periodic])
  have hwhi := weyl_continuous hi hhi_cont
    (fun x y => by simp [hi, hgx, bumpHi_periodic])
    (fun x y => by simp [hi, hgy, bumpHi_periodic])
  rw [Metric.tendsto_atTop] at hwlo hwhi
  obtain ⟨N₁, hN₁⟩ := hwlo (ε / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hwhi (ε / 2) (by positivity)
  refine ⟨max N₁ N₂, fun L hL => ?_⟩
  have h1 := hN₁ L (le_of_max_le_left hL)
  have h2 := hN₂ L (le_of_max_le_right hL)
  rw [Real.dist_eq] at h1 h2 ⊢
  have hsum_lo :
      (1 / (L : ℝ)) * ∑ t ∈ Finset.range L, lo ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) ≤
      (1 / (L : ℝ)) * ∑ t ∈ Finset.range L,
        g ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) *
          rect ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) :=
    mul_le_mul_of_nonneg_left (sum_le_sum (fun t _ => hlo_le _ _)) (by positivity)
  have hsum_hi :
      (1 / (L : ℝ)) * ∑ t ∈ Finset.range L,
        g ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) *
          rect ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) ≤
      (1 / (L : ℝ)) * ∑ t ∈ Finset.range L, hi ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) :=
    mul_le_mul_of_nonneg_left (sum_le_sum (fun t _ => hle_hi _ _)) (by positivity)
  rw [abs_lt] at h1 h2 ⊢
  constructor <;> linarith

end Sandwich

theorem OMA.solution : OMA.R_oeis_a346308_R1_H3_R1_H1_R1.H1 := by
  intro g hg_cont hgx hgy
  let α : ℝ := 1 - 1 / √2
  let β : ℝ := 1 - 1 / √3
  let rect (x y : ℝ) : ℝ := if α ≤ Int.fract x ∧ β ≤ Int.fract y then 1 else 0
  let f (x y : ℝ) : ℝ := rect x y - 1 / √6
  have hα0 : 0 < α := by
    dsimp [α]
    have h1 : (1 : ℝ) < √2 := by
      rw [Real.lt_sqrt zero_le_one]; norm_num
    have h2 : 1 / √2 < 1 := (div_lt_one (by positivity)).mpr h1
    linarith
  have hα1 : α < 1 := by
    dsimp [α]
    have : (0 : ℝ) < 1 / √2 := by positivity
    linarith
  have hβ0 : 0 < β := by
    dsimp [β]
    have h1 : (1 : ℝ) < √3 := by
      rw [Real.lt_sqrt zero_le_one]; norm_num
    have h2 : 1 / √3 < 1 := (div_lt_one (by positivity)).mpr h1
    linarith
  have hβ1 : β < 1 := by
    dsimp [β]
    have : (0 : ℝ) < 1 / √3 := by positivity
    linarith
  let gp (x y : ℝ) : ℝ := max (g x y) 0
  let gm (x y : ℝ) : ℝ := max (-g x y) 0
  have hgp_cont : Continuous (fun p : ℝ × ℝ => gp p.1 p.2) := hg_cont.max continuous_const
  have hgm_cont : Continuous (fun p : ℝ × ℝ => gm p.1 p.2) := hg_cont.neg.max continuous_const
  have hwp := weyl_nonneg_rect α β hα0 hα1 hβ0 hβ1 gp hgp_cont
    (fun x y => by simp [gp, hgx]) (fun x y => by simp [gp, hgy]) (fun x y => le_max_right _ _)
  have hwm := weyl_nonneg_rect α β hα0 hα1 hβ0 hβ1 gm hgm_cont
    (fun x y => by simp [gm, hgx]) (fun x y => by simp [gm, hgy]) (fun x y => le_max_right _ _)
  have hwc := weyl_continuous (fun x y => g x y * (1 / √6))
    (hg_cont.mul continuous_const)
    (fun x y => by simp [hgx]) (fun x y => by simp [hgy])
  have hcomb := (hwp.sub hwm).sub hwc
  have hdecomp : ∀ x y : ℝ, g x y * f x y = gp x y * rect x y - gm x y * rect x y - g x y * (1 / √6) := by
    intro x y
    dsimp [f, gp, gm]
    rcases le_total 0 (g x y) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hlhs : ∀ L : ℕ,
      (1 / (L : ℝ)) * ∑ t ∈ Finset.range L,
        g ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) *
          f ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) =
      ((1 / (L : ℝ)) * ∑ t ∈ Finset.range L,
        gp ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) *
          rect ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) -
       (1 / (L : ℝ)) * ∑ t ∈ Finset.range L,
        gm ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) *
          rect ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3))) -
      (1 / (L : ℝ)) * ∑ t ∈ Finset.range L,
        g ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) * (1 / √6) := by
    intro L
    simp_rw [hdecomp, sum_sub_distrib]
    ring
  have hrhs_int :
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, g x y * f x y) =
      ((∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, gp x y * rect x y) -
       (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, gm x y * rect x y)) -
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, g x y * (1 / √6)) := by
    have hrect_int_y : ∀ (h : ℝ → ℝ → ℝ), Continuous (fun p : ℝ × ℝ => h p.1 p.2) →
        ∀ x : ℝ, IntervalIntegrable (fun y => h x y * rect x y) volume 0 1 := by
      intro h hc x
      have h1 : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
          h x y * rect x y = (if α ≤ Int.fract x then (1 : ℝ) else 0) *
            (Set.Ici β).indicator (fun y => h x y) y := by
        intro y ⟨hy0, hy1⟩
        dsimp [rect]
        rw [Int.fract_eq_self.mpr ⟨hy0.le, hy1⟩]
        by_cases hαx : α ≤ Int.fract x <;> by_cases hβy : β ≤ y <;>
          simp [hαx, hβy, Set.indicator_of_mem, Set.indicator_of_notMem, Set.mem_Ici]
      have hae : (fun y => h x y * rect x y) =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)]
          (fun y => (if α ≤ Int.fract x then (1 : ℝ) else 0) *
            (Set.Ici β).indicator (fun y => h x y) y) := by
        change ∀ᵐ y ∂volume.restrict (Set.Ioc (0 : ℝ) 1), _
        rw [ae_restrict_iff' measurableSet_Ioc]
        have hne1 : ∀ᵐ y ∂volume, y ≠ (1 : ℝ) := by rw [ae_iff]; simp
        filter_upwards [hne1] with y hy1 ⟨hy0, hy1le⟩
        exact h1 y ⟨hy0, lt_of_le_of_ne hy1le hy1⟩
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine Integrable.congr ?_ hae.symm
      refine Integrable.const_mul ?_ _
      refine Integrable.indicator ?_ measurableSet_Ici
      exact (hc.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hrect_int_x : ∀ (h : ℝ → ℝ → ℝ), Continuous (fun p : ℝ × ℝ => h p.1 p.2) →
        IntervalIntegrable (fun x => ∫ y in (0 : ℝ)..1, h x y * rect x y) volume 0 1 := by
      intro h hc
      have h1 : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
          (∫ y in (0 : ℝ)..1, h x y * rect x y) =
            (Set.Ici α).indicator (fun x => ∫ y in β..1, h x y) x := by
        intro x ⟨hx0, hx1⟩
        have hfx : Int.fract x = x := Int.fract_eq_self.mpr ⟨hx0.le, hx1⟩
        by_cases hxα : α ≤ x
        · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hxα)]
          have hsplit := intervalIntegral.integral_add_adjacent_intervals
            (a := (0 : ℝ)) (b := β) (c := 1)
            ((hrect_int_y h hc x).mono_set (Set.uIcc_subset_uIcc (by simp) (by simp [hβ0.le, hβ1.le])))
            ((hrect_int_y h hc x).mono_set (Set.uIcc_subset_uIcc (by simp [hβ0.le, hβ1.le]) (by simp)))
          rw [← hsplit]
          have hleft : (∫ y in (0 : ℝ)..β, h x y * rect x y) = 0 := by
            rw [intervalIntegral.integral_of_le hβ0.le, integral_Ioc_eq_integral_Ioo]
            refine setIntegral_eq_zero_of_forall_eq_zero (fun y ⟨hy0, hyβ⟩ => ?_)
            dsimp [rect]
            rw [Int.fract_eq_self.mpr ⟨hy0.le, hyβ.trans hβ1⟩, if_neg (fun hp => not_le.mpr hyβ hp.2)]
            ring
          have hright : (∫ y in β..1, h x y * rect x y) = ∫ y in β..1, h x y := by
            rw [intervalIntegral.integral_of_le hβ1.le, intervalIntegral.integral_of_le hβ1.le,
              integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
            refine setIntegral_congr_fun measurableSet_Ioo (fun y ⟨hyβ, hy1⟩ => ?_)
            dsimp [rect]
            rw [hfx, Int.fract_eq_self.mpr ⟨hβ0.le.trans hyβ.le, hy1⟩, if_pos ⟨hxα, hyβ.le⟩]
            ring
          rw [hleft, zero_add, hright]
        · rw [Set.indicator_of_notMem (show x ∉ Set.Ici α from hxα)]
          have hz : ∀ y : ℝ, h x y * rect x y = 0 := by
            intro y; dsimp [rect]; rw [hfx, if_neg (fun hp => hxα hp.1)]; ring
          simp [hz]
      have hae : (fun x => ∫ y in (0 : ℝ)..1, h x y * rect x y) =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)]
          (fun x => (Set.Ici α).indicator (fun x => ∫ y in β..1, h x y) x) := by
        change ∀ᵐ x ∂volume.restrict (Set.Ioc (0 : ℝ) 1), _
        rw [ae_restrict_iff' measurableSet_Ioc]
        have hne1 : ∀ᵐ x ∂volume, x ≠ (1 : ℝ) := by rw [ae_iff]; simp
        filter_upwards [hne1] with x hx1 ⟨hx0, hx1le⟩
        exact h1 x ⟨hx0, lt_of_le_of_ne hx1le hx1⟩
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine Integrable.congr ?_ hae.symm
      refine Integrable.indicator ?_ measurableSet_Ici
      exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc β 1).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hin : ∀ x : ℝ,
        (∫ y in (0 : ℝ)..1, g x y * f x y) =
        ((∫ y in (0 : ℝ)..1, gp x y * rect x y) -
         (∫ y in (0 : ℝ)..1, gm x y * rect x y)) -
        (∫ y in (0 : ℝ)..1, g x y * (1 / √6)) := by
      intro x
      simp_rw [hdecomp]
      have hgc_int : IntervalIntegrable (fun y => g x y * (1 / √6)) volume 0 1 :=
        ((hg_cont.mul continuous_const).comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
      rw [intervalIntegral.integral_sub
        ((hrect_int_y gp hgp_cont x).sub (hrect_int_y gm hgm_cont x)) hgc_int,
        intervalIntegral.integral_sub (hrect_int_y gp hgp_cont x) (hrect_int_y gm hgm_cont x)]
    simp_rw [hin]
    rw [intervalIntegral.integral_sub
      ((hrect_int_x gp hgp_cont).sub (hrect_int_x gm hgm_cont))
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (hg_cont.mul continuous_const) 0 1).intervalIntegrable 0 1),
      intervalIntegral.integral_sub (hrect_int_x gp hgp_cont) (hrect_int_x gm hgm_cont)]
  change Tendsto
      (fun L : ℕ =>
        (1 / (L : ℝ)) * ∑ t ∈ Finset.range L,
          g ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) *
            f ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)))
      atTop
      (nhds (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, g x y * f x y))
  rw [hrhs_int]
  exact hcomb.congr (fun L => (hlhs L).symm)
