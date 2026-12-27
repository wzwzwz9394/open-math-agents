import OMAStatements.S_mo_423070

namespace OMA.S_mo_423070

open Filter Topology

variable {p : ℕ} [hp : Fact p.Prime]

private lemma differential_coeff (f : tate p) (n : ℕ) :
    (differential p f).val n = ((n + 1 : ℕ) : ℚ_[p]) * f.val (n + 1) := rfl

/-- 逐项积分时的分母至多造成线性增长。 -/
private lemma inv_norm_le (m : ℕ) (hm : m ≠ 0) :
    ‖(m : ℚ_[p])‖⁻¹ ≤ (m : ℝ) := by
  rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hm),
    Padic.valuation_natCast, zpow_neg, inv_inv, zpow_natCast]
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (pow_padicValNat_dvd (p := p))

private lemma derivative_mem {f : tate p} (hf : f ∈ dagger p) :
    differential p f ∈ dagger p := by
  obtain ⟨r, hr, h⟩ := hf
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  refine ⟨r, hr, squeeze_zero (fun n => by positivity) ?_ ((tendsto_add_atTop_iff_nat 1).mpr h)⟩
  intro n
  rw [differential_coeff, norm_mul]
  exact mul_le_mul
    (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one ℚ_[p] _))
    (pow_le_pow_right₀ hr.le (Nat.le_succ n)) (by positivity) (norm_nonneg _)

/-- 在较小的半径 s 上，因子 (s/r)^n 足以抵消积分分母。 -/
private lemma primitive_mem {f : tate p} (hf : f ∈ dagger p) :
    ∃ g ∈ dagger p, differential p g = f := by
  obtain ⟨r, hr, h⟩ := hf
  obtain ⟨s, hs, hsr⟩ := exists_between hr
  have hs0 : 0 < s := lt_trans zero_lt_one hs
  have hr0 : 0 < r := hs0.trans hsr
  let b : ℕ → ℚ_[p] := fun m => f.val (m - 1) / (m : ℚ_[p])
  have hb : Tendsto (fun m => ‖b m‖ * s ^ m) atTop (𝓝 0) := by
    have hq := tendsto_self_mul_const_pow_of_lt_one (show 0 ≤ s / r by positivity)
      ((div_lt_one hr0).mpr hsr)
    have hlim := (h.mul ((tendsto_add_atTop_iff_nat 1).mpr hq)).mul_const r
    rw [zero_mul, zero_mul] at hlim
    apply (tendsto_add_atTop_iff_nat 1).mp
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) hlim
    dsimp only [b]
    rw [Nat.add_sub_cancel, norm_div, div_eq_mul_inv]
    calc
      _ ≤ ‖f.val n‖ * ((n + 1 : ℕ) : ℝ) * s ^ (n + 1) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (inv_norm_le (p := p) _ (Nat.succ_ne_zero n))
            (norm_nonneg _)) (by positivity)
      _ = _ := by
        rw [div_pow, pow_succ r]
        field_simp
  have hb0 : Tendsto b atTop (𝓝 0) :=
    squeeze_zero_norm (fun m => le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hs.le)) hb
  refine ⟨⟨b, hb0⟩, ⟨s, hs, hb⟩, ?_⟩
  apply Subtype.ext
  funext n
  rw [differential_coeff]
  change ((n + 1 : ℕ) : ℚ_[p]) * b (n + 1) = f.val n
  simp only [b, Nat.add_sub_cancel]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))

/-- 将指数 m 按配对函数分成无穷多组。在第 i 组的每个区间
p^m ≤ n+1 < p^(m+1) 上取系数 p^m，其余区间取零。 -/
private noncomputable def form (p : ℕ) [hp : Fact p.Prime] (i : ℕ) : tate p :=
  ⟨fun n => if (Nat.unpair (Nat.log p (n + 1))).1 = i then
      (p : ℚ_[p]) ^ Nat.log p (n + 1) else 0, by
    have hlog : Tendsto (fun n => Nat.log p (n + 1)) atTop atTop := by
      refine tendsto_atTop.2 fun m => ?_
      filter_upwards [eventually_ge_atTop (p ^ m)] with n hn
      exact Nat.le_log_of_pow_le hp.out.one_lt (hn.trans (Nat.le_succ n))
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : ℚ_[p]))
      Padic.norm_p_lt_one
    change Tendsto _ atTop (𝓝 0)
    refine squeeze_zero_norm (fun n => ?_) (hpow.comp hlog)
    dsimp only [Function.comp_apply]
    split
    · exact (norm_pow _ _).le
    · rw [norm_zero]
      positivity⟩

private lemma form_coeff (i j k : ℕ) :
    (form p j).val (p ^ Nat.pair i k - 1) =
      if i = j then (p : ℚ_[p]) ^ Nat.pair i k else 0 := by
  have hpos : 1 ≤ p ^ Nat.pair i k := pow_pos hp.out.pos _
  simp only [form, Nat.sub_add_cancel hpos, Nat.log_pow hp.out.one_lt, Nat.unpair_pair]

/-- 在次数 p^m - 1 处比较系数。若有限线性组合恰当，则原函数的
系数在每组的无穷子列上恒等于该组的标量，故该标量只能为零。 -/
private lemma independent_classes (p : ℕ) [hp : Fact p.Prime] :
    LinearIndependent ℚ_[p]
      (fun i : ℕ => (LinearMap.range (differential p)).mkQ (form p i)) := by
  rw [linearIndependent_iff']
  intro s a h i hi
  have hmem : ∑ j ∈ s, a j • form p j ∈ LinearMap.range (differential p) := by
    rw [← Submodule.ker_mkQ (LinearMap.range (differential p)), LinearMap.mem_ker, map_sum]
    simpa only [map_smul] using h
  obtain ⟨g, hg⟩ := hmem
  have hsub (k : ℕ) : g.val (p ^ Nat.pair i k) = a i := by
    have hpos : 1 ≤ p ^ Nat.pair i k := pow_pos hp.out.pos _
    have he := congrArg (fun x : tate p => x.val (p ^ Nat.pair i k - 1)) hg
    simp only [differential_coeff, Nat.sub_add_cancel hpos, Nat.cast_pow,
      Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
      smul_eq_mul, form_coeff] at he
    rw [Finset.sum_eq_single_of_mem i hi] at he
    · rw [if_pos rfl, mul_comm (a i)] at he
      exact mul_left_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)) he
    · intro j _ hji
      rw [if_neg (Ne.symm hji), mul_zero]
  have hpair : Tendsto (Nat.pair i) atTop atTop :=
    tendsto_atTop_mono (Nat.right_le_pair i) tendsto_id
  have hg0 : Tendsto g.val atTop (𝓝 0) := g.property
  have ha : Tendsto (fun _ : ℕ => a i) atTop (𝓝 0) :=
    (hg0.comp ((tendsto_pow_atTop_atTop_of_one_lt hp.out.one_lt).comp hpair)).congr hsub
  exact tendsto_nhds_unique tendsto_const_nhds ha

end OMA.S_mo_423070

open OMA.S_mo_423070

theorem OMA.solution : type_of% @OMA.S_mo_423070.main := by
  intro p hp
  constructor
  · exact Set.ext fun f => ⟨fun ⟨g, hg, he⟩ => he ▸ derivative_mem hg, primitive_mem⟩
  · intro hfin
    exact Module.Finite.not_linearIndependent_of_infinite (R := ℚ_[p]) _
      (independent_classes p)
