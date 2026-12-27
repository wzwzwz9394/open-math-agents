import OMAReductions.R_mo_434111_R1

-- Reduction mo-434111.R1.H1.R2 of step mo-434111.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_mo_434111_R1_H1_R2

open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

-- Use the odd integers in (m,m³] with multiplicity floor(m³/n) as a
-- comparison sum. Its Mangoldt mass can be bounded without the PNT.
private theorem log_factorial_lower (m : ℕ) :
    (m : ℝ) * Real.log m - m ≤ ∑ n ∈ Ioc 0 m, Real.log n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _)]
    push_cast
    by_cases hm : m = 0
    · simp [hm]
    have mp : 0 < (m : ℝ) := by positivity
    have ht := Real.log_le_sub_one_of_pos (show 0 < ((m : ℝ) + 1) / m by positivity)
    rw [Real.log_div (by positivity) mp.ne'] at ht
    have h := mul_le_mul_of_nonneg_left ht mp.le
    rw [mul_sub (m : ℝ) (_ / _) 1, mul_div_cancel₀ _ mp.ne'] at h
    linarith

private theorem log_factorial_upper (m : ℕ) :
    (∑ n ∈ Ioc 0 m, Real.log n) ≤ (m : ℝ) * Real.log m := by
  calc
    _ ≤ ∑ _n ∈ Ioc 0 m, Real.log m := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hn, hl⟩ := mem_Ioc.mp hn
      exact Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast hl)
    _ = _ := by simp

private theorem divisor_mean (m : ℕ) :
    ∑ n ∈ Ioc 0 m, Λ n * (↑(m / n) : ℝ) = ∑ n ∈ Ioc 0 m, Real.log n := by
  rw [← sum_Ioc_mul_zeta_eq_sum Λ, vonMangoldt_mul_zeta]
  rfl

-- Removing n ≤ m saves at least m² log(m!) from log((m³)!).
private theorem model_bound (m : ℕ) :
    (∑ n ∈ (Ioc m (m ^ 3)).filter Odd, Λ n * (↑(m ^ 3 / n) : ℝ)) ≤
      (m : ℝ) ^ 3 * (2 * Real.log m + 1) := by
  have sub : (Ioc m (m ^ 3)).filter Odd ⊆ Ioc m (m ^ 3) := filter_subset _ _
  have hle : m ≤ m ^ 3 := Nat.le_self_pow (by decide) m
  have low : (m : ℝ) ^ 2 * ((m : ℝ) * Real.log m - m) ≤
      ∑ n ∈ Ioc 0 m, Λ n * (↑(m ^ 3 / n) : ℝ) := by
    apply (mul_le_mul_of_nonneg_left (log_factorial_lower m) (sq_nonneg (m : ℝ))).trans
    rw [← divisor_mean, mul_sum]
    refine sum_le_sum fun n _ => ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ vonMangoldt_nonneg
    exact_mod_cast (show m ^ 2 * (m / n) ≤ m ^ 3 / n by
      simpa only [pow_succ m 2] using Nat.mul_div_le_mul_div_assoc (m^2) m n)
  have hcut : (Ioc 0 m) ∪ (Ioc m (m ^ 3)) = Ioc 0 (m ^ 3) := by
    ext i
    simp only [mem_union, mem_Ioc]
    omega
  have dis : Disjoint (Ioc 0 m) (Ioc m (m ^ 3)) := by
    simp only [disjoint_left, mem_Ioc]; omega
  have top := log_factorial_upper (m ^ 3)
  rw [← divisor_mean, ← hcut, sum_union dis] at top
  push_cast at top
  rw [Real.log_pow] at top
  norm_num only [Nat.cast_ofNat] at top
  refine le_trans (sum_le_sum_of_subset_of_nonneg sub
    (fun _ _ _ => mul_nonneg vonMangoldt_nonneg (by positivity))) ?_
  linarith

-- Vaughan’s identity, with a and b the two short truncations.
private theorem vaughan (a b : ArithmeticFunction ℝ) :
    a * ArithmeticFunction.log + -(a * b * (ζ : ArithmeticFunction ℝ)) +
      ((μ : ArithmeticFunction ℝ) - a) * (Λ - b) * ζ = Λ - b := by
  have e : (μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ) = 1 :=
    coe_moebius_mul_coe_zeta
  calc
    _ = ((μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) * (Λ - b) := by
      rw [← vonMangoldt_mul_zeta]
      ring
    _ = _ := by rw [e, one_mul]

private theorem growth (j : ℕ) : j ^ 2 ≤ OMA.S_mo_434111.s (2 * j) := by
  have hindex (n : ℕ) : n ≤ Nat.nth Nat.Prime n :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le n
  induction j with
  | zero => simp
  | succ j ih =>
    unfold OMA.S_mo_434111.s at *
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ]
    have h₁ := hindex (2*j)
    have h₂ := hindex (2*j + 1)
    nlinarith

-- Every prime hit beyond m^(1-δ) supplies at least 2(1-δ) log m.
private theorem weight_to_count (m : ℕ) (hm : 1 < (m : ℝ))
    {δ : ℝ} (hd' : δ < 1 / 2)
    (b : ArithmeticFunction ℝ) (hb : ∀ n, b n = if n ≤ m.sqrt then Λ n else 0) :
    let T := (Icc 1 m).filter fun j => Nat.Prime (OMA.S_mo_434111.s (2 * j))
    ((T.card : ℝ) - (m : ℝ) ^ (1 - δ)) * (2 * (1 - δ) * Real.log m) ≤
      ∑ j ∈ Icc 1 m, (Λ - b) (OMA.S_mo_434111.s (2 * j)) := by
  let T := (Icc 1 m).filter fun j => Nat.Prime (OMA.S_mo_434111.s (2 * j))
  let x := (m : ℝ) ^ (1 - δ)
  let P := T.filter fun j : ℕ => x < (j : ℝ)
  have mp : 0 < (m : ℝ) := by linarith
  have xp : 0 < x := by unfold x; positivity
  have x2 : (m : ℝ) ≤ x ^ 2 := by
    rw [show x ^ 2 = (m : ℝ) ^ ((1-δ)+(1-δ)) by rw [Real.rpow_add mp, sq]]
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hm.le (by linarith : (1:ℝ) ≤ 1-δ+(1-δ))
  have nnt (n : ℕ) : 0 ≤ (Λ - b) n := by
    rw [sub_eq_add_neg Λ b, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply, hb]
    split <;> simp [vonMangoldt_nonneg]
  have hbound (j : ℕ) (hj : j ∈ P) :
      2 * (1 - δ) * Real.log m ≤ (Λ - b) (OMA.S_mo_434111.s (2 * j)) := by
    obtain ⟨hjt, hl⟩ := mem_filter.mp hj
    have hpr := (mem_filter.mp hjt).2
    have hxj : x ^ 2 < (OMA.S_mo_434111.s (2 * j) : ℝ) := by
      apply lt_of_lt_of_le (pow_lt_pow_left₀ hl xp.le (by decide : 2 ≠ 0))
      exact_mod_cast growth j
    have hgt : m < OMA.S_mo_434111.s (2 * j) := by exact_mod_cast (x2.trans_lt hxj)
    rw [sub_eq_add_neg Λ b, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply, hb, if_neg
      ((Nat.sqrt_le_self m).trans_lt hgt).not_ge, neg_zero, add_zero, vonMangoldt_apply_prime hpr]
    have he := Real.log_le_log (by positivity) hxj.le
    rw [Real.log_pow, show x = (m : ℝ) ^ (1 - δ) from rfl, Real.log_rpow mp] at he
    norm_num only [Nat.cast_ofNat] at he
    linarith
  have sub : P ⊆ T := filter_subset _ _
  have hs : T \ P ⊆ Icc 1 ⌊x⌋₊ := by
    intro j hj
    obtain ⟨hjt, hnot⟩ := mem_sdiff.mp hj
    exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hjt).1).1,
      Nat.le_floor (le_of_not_gt fun h => hnot (mem_filter.mpr ⟨hjt,h⟩))⟩
  have hcnt : (T.card : ℝ) - x ≤ (P.card : ℝ) := by
    have h := card_le_card hs
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h
    have hle : T.card ≤ ⌊x⌋₊ + P.card := by
      rw [← card_sdiff_add_card_eq_card sub]
      exact Nat.add_le_add_right h _
    have hr : (T.card : ℝ) ≤ (⌊x⌋₊ : ℝ) + P.card := by exact_mod_cast hle
    linarith [Nat.floor_le xp.le]
  have cw : 0 ≤ 2 * (1 - δ) * Real.log m := by
    have := Real.log_pos hm
    have : 0 < 1 - δ := by linarith
    positivity
  apply le_trans (mul_le_mul_of_nonneg_right hcnt cw)
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact (sum_le_sum hbound).trans
    (sum_le_sum_of_subset_of_nonneg (sub.trans (filter_subset _ _)) (fun _ _ _ => nnt _))

private theorem model_scaled (m : ℕ) (hm : 1 < (m : ℝ))
    (b : ArithmeticFunction ℝ) (hb : ∀ n, b n = if n ≤ m.sqrt then Λ n else 0) :
    (∑ n ∈ (Ioc m (m ^ 3)).filter Odd, (Λ - b) n * (↑(m ^ 3 / n) : ℝ)) /
        ((m : ℝ) ^ 2 * Real.log m) ≤ 2 * m + m / Real.log m := by
  have mp : 0 < (m : ℝ) := by linarith
  have hl := Real.log_pos hm
  apply (div_le_iff₀ (by positivity)).mpr
  have he : (2 * (m:ℝ) + m / Real.log m) * (m ^ 2 * Real.log m) =
      (m : ℝ) ^ 3 * (2 * Real.log m + 1) := by field_simp
  rw [he]
  apply le_trans _ (model_bound m)
  apply le_of_eq
  refine sum_congr rfl fun n hn => ?_
  have hgt := (mem_Ioc.mp (mem_filter.mp hn).1).1
  rw [sub_eq_add_neg Λ b, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply,
    hb, if_neg ((Nat.sqrt_le_self m).trans_lt hgt).not_ge, neg_zero, add_zero]

private theorem combine (m : ℕ) (hm : 1 < (m : ℝ))
    (a b : ArithmeticFunction ℝ) (hb : ∀ n, b n = if n ≤ m.sqrt then Λ n else 0) (δ : ℝ) :
    let R := fun f : ArithmeticFunction ℝ =>
      (∑ j ∈ Icc 1 m, f (OMA.S_mo_434111.s (2 * j))) -
      (∑ n ∈ (Ioc m (m ^ 3)).filter Odd, f n * (↑(m ^ 3 / n) : ℝ)) /
        ((m : ℝ) ^ 2 * Real.log m)
    R (a * ArithmeticFunction.log) ≤ δ * m →
    R (-(a * b * (ζ : ArithmeticFunction ℝ))) ≤ δ * m →
    R (((μ : ArithmeticFunction ℝ) - a) * (Λ - b) * ζ) ≤ δ * m →
    (∑ j ∈ Icc 1 m, (Λ - b) (OMA.S_mo_434111.s (2 * j))) ≤
      (2 + 3 * δ) * m + m / Real.log m := by
  intro R h₁ h₂ h₃
  have hadd (f g : ArithmeticFunction ℝ) : R (f + g) = R f + R g := by
    simp only [R, ArithmeticFunction.add_apply, add_mul, sum_add_distrib, add_div]
    ring
  have h : R (Λ - b) ≤ 3 * δ * m := by
    rw [← vaughan a b, hadd, hadd]
    linarith
  unfold R at h
  linarith [model_scaled m hm b hb]

private theorem discarded {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, (m : ℝ) ^ (1 - δ) * Real.log m ≤ δ * m ∧
      1 < (m : ℝ) ∧ (m : ℝ) / Real.log m ≤ δ * m := by
  have h := (isLittleO_log_rpow_atTop hd).bound hd
  have hn : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hn.eventually h, hn.eventually (eventually_gt_atTop 1),
      (Real.tendsto_log_atTop.comp hn).eventually (eventually_ge_atTop (1/δ))] with m h₁ hm h₂
  change 1 < (m : ℝ) at hm
  change 1 / δ ≤ Real.log m at h₂
  have mp : 0 < (m : ℝ) := by linarith
  have lp := Real.log_pos hm
  have hp : 0 < (m : ℝ) ^ δ := by positivity
  change ‖Real.log (m : ℝ)‖ ≤ δ * ‖(m : ℝ) ^ δ‖ at h₁
  rw [Real.norm_of_nonneg lp.le, Real.norm_of_nonneg hp.le] at h₁
  refine ⟨?_, hm, ?_⟩
  · calc
      _ ≤ (m : ℝ) ^ (1 - δ) * (δ * (m : ℝ) ^ δ) :=
        mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = δ * m := by rw [mul_left_comm, ← Real.rpow_add mp, sub_add_cancel, Real.rpow_one]
  · have hx : 1 ≤ δ * Real.log m := by
      rw [mul_comm]
      exact (div_le_iff₀ hd).mp h₂
    rw [div_le_iff₀ lp, mul_right_comm δ (m : ℝ)]
    exact le_mul_of_one_le_left mp.le hx

private theorem finish_bound {δ A X m : ℝ} (hm : 1 < m) (hd : 0 < δ) (he : δ < 1/2)
    (dx : X * Real.log m ≤ δ * m)
    (hx : (A - X) * (2 * (1 - δ) * Real.log m) ≤ (2 + 3 * δ) * m + m / Real.log m)
    (hdiv : m / Real.log m ≤ δ * m) :
    A ≤ (1 + 7 * δ) * (m / Real.log m) := by
  have mp : 0 < m := by linarith
  have lp := Real.log_pos hm
  have coeff : 2 + 4 * δ ≤ 2 * (1 - δ) * (1 + 6 * δ) := by
    nlinarith [mul_nonneg hd.le (show 0 ≤ 1 - 2 * δ by linarith)]
  have h : (A - X) * Real.log m ≤ (1 + 6 * δ) * m := by
    apply le_of_mul_le_mul_left _ (show 0 < 2 * (1 - δ) by linarith)
    linarith [mul_le_mul_of_nonneg_right coeff mp.le]
  rw [← mul_div_assoc, le_div_iff₀ lp]
  linarith

/-- Upper discrepancy of the logarithmic sum with one small factor. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ m : ℕ in atTop,
    let a : ArithmeticFunction ℝ :=
      ⟨fun d => if d ≤ m.sqrt then (μ d : ℝ) else 0, by simp⟩
    let R := fun f : ArithmeticFunction ℝ =>
      (∑ j ∈ Icc 1 m, f (OMA.S_mo_434111.s (2 * j))) -
      (∑ n ∈ (Ioc m (m ^ 3)).filter Odd, f n * (↑(m ^ 3 / n) : ℝ)) /
        ((m : ℝ) ^ 2 * Real.log m)
    R (a * ArithmeticFunction.log) ≤ δ * m

/-- Lower discrepancy of the correction with two small factors. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ m : ℕ in atTop,
    let a : ArithmeticFunction ℝ :=
      ⟨fun d => if d ≤ m.sqrt then (μ d : ℝ) else 0, by simp⟩
    let b : ArithmeticFunction ℝ :=
      ⟨fun d => if d ≤ m.sqrt then Λ d else 0, by simp⟩
    let R := fun f : ArithmeticFunction ℝ =>
      (∑ j ∈ Icc 1 m, f (OMA.S_mo_434111.s (2 * j))) -
      (∑ n ∈ (Ioc m (m ^ 3)).filter Odd, f n * (↑(m ^ 3 / n) : ℝ)) /
        ((m : ℝ) ^ 2 * Real.log m)
    R (-(a * b * (ζ : ArithmeticFunction ℝ))) ≤ δ * m

/-- Upper discrepancy with both distinguished factors larger than √m. -/
def H3 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ m : ℕ in atTop,
    let a : ArithmeticFunction ℝ :=
      ⟨fun d => if d ≤ m.sqrt then (μ d : ℝ) else 0, by simp⟩
    let b : ArithmeticFunction ℝ :=
      ⟨fun d => if d ≤ m.sqrt then Λ d else 0, by simp⟩
    let R := fun f : ArithmeticFunction ℝ =>
      (∑ j ∈ Icc 1 m, f (OMA.S_mo_434111.s (2 * j))) -
      (∑ n ∈ (Ioc m (m ^ 3)).filter Odd, f n * (↑(m ^ 3 / n) : ℝ)) /
        ((m : ℝ) ^ 2 * Real.log m)
    R (((μ : ArithmeticFunction ℝ) - a) * (Λ - b) * ζ) ≤ δ * m

theorem main : H1 → H2 → H3 → OMA.R_mo_434111_R1.H1 := by
  intro small correction bilinear k
  let ε := 1 / ((k + 1 : ℕ) : ℝ)
  let δ := ε / 7
  have ep : 0 < ε := by unfold ε; positivity
  have eu : ε ≤ 1 := by
    apply (div_le_one (by positivity : 0 < ((k + 1 : ℕ) : ℝ))).mpr
    norm_cast
    omega
  have hd : 0 < δ := by unfold δ; positivity
  have he : δ < 1 / 2 := by unfold δ; linarith
  obtain ⟨M, hM⟩ := eventually_atTop.1
    ((discarded hd).and ((small δ hd).and ((correction δ hd).and (bilinear δ hd))))
  refine ⟨M, fun m hm => ?_⟩
  obtain ⟨⟨dx, mp, hdiv⟩, h₁, h₂, h₃⟩ := hM m hm
  let a : ArithmeticFunction ℝ :=
      ⟨fun d => if d ≤ m.sqrt then (μ d : ℝ) else 0, by simp⟩
  let b : ArithmeticFunction ℝ :=
      ⟨fun d => if d ≤ m.sqrt then Λ d else 0, by simp⟩
  have hb (n : ℕ) : b n = if n ≤ m.sqrt then Λ n else 0 := rfl
  have hw := combine m mp a b hb δ h₁ h₂ h₃
  have hi := weight_to_count m mp he b hb
  have final := finish_bound mp hd he dx (hi.trans hw) hdiv
  rw [show 7 * δ = ε by unfold δ; ring] at final
  exact final

end OMA.R_mo_434111_R1_H1_R2
