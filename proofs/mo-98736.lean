import OMAStatements.S_mo_98736

open Filter Finset
open scoped Topology

namespace NilsequenceDensity

open OMA.S_mo_98736

noncomputable section

private def floorTerm (n : ℕ) : ℤ := ⌊(n : ℝ) * Real.sqrt 3⌋

private def carry (n r : ℕ) : ℤ := floorTerm (n + r) - floorTerm n - floorTerm r

private def totalCarry (n r : ℕ) : ℤ := floorTerm (n + 3 * r) - floorTerm n - 3 * floorTerm r

private theorem carry_zero_or_one (n r : ℕ) : carry n r = 0 ∨ carry n r = 1 := by
  have lo := Int.le_floor_add ((n : ℝ) * Real.sqrt 3) ((r : ℝ) * Real.sqrt 3)
  have hi := Int.le_floor_add_floor ((n : ℝ) * Real.sqrt 3) ((r : ℝ) * Real.sqrt 3)
  unfold carry floorTerm
  rw [Nat.cast_add, add_mul]
  omega

private theorem total_as_sum (n r : ℕ) :
    totalCarry n r = carry n r + carry (n + r) r + carry (n + 2 * r) r := by
  unfold totalCarry carry
  rw [show n + r + r = n + 2 * r by omega, show n + 2 * r + r = n + 3 * r by omega]
  ring

/-- The three coefficients sum to zero, and the middle one is positive. -/
private theorem difference_as_carries (n r : ℕ) :
    thirdDifference n r = Real.sqrt 2 *
      (-(n : ℝ) * carry n r + (2 * (n : ℝ) + 3 * (r : ℝ)) * carry (n + r) r -
        ((n : ℝ) + 3 * (r : ℝ)) * carry (n + 2 * r) r) := by
  unfold thirdDifference OMA.S_mo_98736.sequence carry floorTerm
  rw [show n + r + r = n + 2 * r by omega, show n + 2 * r + r = n + 3 * r by omega]
  push_cast
  ring

private theorem zero_iff_extreme (n r : ℕ) (hn : 0 < n) (hr : 0 < r) :
    thirdDifference n r = 0 ↔ totalCarry n r = 0 ∨ totalCarry n r = 3 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  rw [difference_as_carries, mul_eq_zero, or_iff_right hs, total_as_sum]
  rcases carry_zero_or_one n r with h₀ | h₀ <;>
    rcases carry_zero_or_one (n + r) r with h₁ | h₁ <;>
    rcases carry_zero_or_one (n + 2 * r) r with h₂ | h₂ <;>
    norm_num [h₀, h₁, h₂] <;> linarith

private def fracTerm (n : ℕ) : ℝ := Int.fract ((n : ℝ) * Real.sqrt 3)

private theorem carry_real (n d : ℕ) :
    (carry n d : ℝ) = fracTerm d + fracTerm n - fracTerm (n + d) := by
  unfold carry fracTerm floorTerm Int.fract
  push_cast
  ring

private def base (r : ℕ) : ℤ := floorTerm (3 * r) - 3 * floorTerm r

private theorem total_as_shift (n r : ℕ) : totalCarry n r = base r + carry n (3 * r) := by
  unfold base carry totalCarry
  ring

private theorem triple_frac (r : ℕ) : fracTerm (3 * r) = 3 * fracTerm r - (base r : ℝ) := by
  unfold fracTerm base floorTerm Int.fract
  push_cast
  ring

private theorem base_cases (r : ℕ) : base r = 0 ∨ base r = 1 ∨ base r = 2 := by
  have hs₀ : 0 ≤ fracTerm r := Int.fract_nonneg _
  have hs₁ : fracTerm r < 1 := Int.fract_lt_one _
  have hu₀ : 0 ≤ fracTerm (3 * r) := Int.fract_nonneg _
  have hu₁ : fracTerm (3 * r) < 1 := Int.fract_lt_one _
  have h := triple_frac r
  have hl : (-1 : ℤ) < base r := by
    exact_mod_cast (show (-1 : ℝ) < (base r : ℝ) by linarith)
  have ht : base r < (3 : ℤ) := by
    exact_mod_cast (show (base r : ℝ) < 3 by linarith)
  omega

private def carryAverage (d N : ℕ) : ℝ := (∑ i ∈ range N, (carry (i + 1) d : ℝ)) / N

/-- Subtracting a shifted sum leaves only the two boundary blocks of length `d`. -/
private theorem translate_sum (f : ℕ → ℝ) (N d : ℕ) :
    ∑ i ∈ range N, (f i - f (d + i)) =
      ∑ i ∈ range d, f i - ∑ i ∈ range d, f (N + i) := by
  rw [sum_sub_distrib]
  have h := sum_range_add f d N
  rw [Nat.add_comm d N, sum_range_add f N d] at h
  linarith only [h]

private theorem carryAverage_limit (d : ℕ) :
    Tendsto (carryAverage d) atTop (𝓝 (fracTerm d)) := by
  let f : ℕ → ℝ := fun i => fracTerm (i + 1)
  let boundary : ℕ → ℝ := fun N => ∑ i ∈ range d, f (N + i)
  have hb₀ (N) : 0 ≤ boundary N := sum_nonneg fun i _ => Int.fract_nonneg _
  have hb₁ (N) : boundary N ≤ d := by
    calc
      boundary N ≤ ∑ _i ∈ range d, (1 : ℝ) := sum_le_sum fun i _ => (Int.fract_lt_one _).le
      _ = d := by simp
  have hb : Tendsto (fun N : ℕ => boundary N / N) atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero (.of_forall hb₀) (.of_forall hb₁) tendsto_natCast_atTop_atTop
  have ha := tendsto_const_div_atTop_nhds_zero_nat (boundary 0)
  have hl : Tendsto (fun N : ℕ => fracTerm d + (boundary 0 / N - boundary N / N))
      atTop (𝓝 (fracTerm d)) := by
    simpa using (ha.sub hb).const_add (fracTerm d)
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hs : (∑ i ∈ range N, (carry (i + 1) d : ℝ)) =
      N * fracTerm d + (boundary 0 - boundary N) := by
    calc
      _ = ∑ i ∈ range N, (fracTerm d + (f i - f (d + i))) := by
        apply sum_congr rfl
        intro i _
        rw [carry_real]
        dsimp [f]
        rw [show i + 1 + d = d + i + 1 by omega]
        ring
      _ = _ := by
        rw [sum_add_distrib, translate_sum]
        simp [boundary]
  unfold carryAverage
  rw [hs]
  have hNZ : (N : ℝ) ≠ 0 := by positivity
  field_simp

/-- For the three possible base values the hit indicator is `1 - x`, `0`, or `x`. -/
private def model (b : ℤ) (x : ℝ) : ℝ := if b = 0 then 1 - x else if b = 1 then 0 else x

private noncomputable def hit (n r : ℕ) : ℝ := if thirdDifference n r = 0 then 1 else 0

private theorem hit_model (n r : ℕ) (hn : 0 < n) (hr : 0 < r) :
    hit n r = model (base r) (carry n (3 * r)) := by
  unfold hit model
  simp only [zero_iff_extreme n r hn hr, total_as_shift]
  rcases base_cases r with h | h | h <;>
    rcases carry_zero_or_one n (3 * r) with e | e <;> norm_num [h, e]

private theorem proportion_as_sum (r N : ℕ) :
    proportion r N = (∑ i ∈ range N, hit (i + 1) r) / N := by
  classical
  unfold proportion
  rw [← sum_boole (R := ℝ)]
  change (∑ i ∈ Icc 1 N, hit i r) / N = _
  have hI : Icc 1 N = Ico 1 (N + 1) := by ext i; simp
  rw [hI, sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

private theorem proportion_model (r N : ℕ) (hr : 0 < r) (hN : 0 < N) :
    proportion r N = model (base r) (carryAverage (3 * r) N) := by
  rw [proportion_as_sum]
  have hi (i : ℕ) := hit_model (i + 1) r (Nat.succ_pos i) hr
  simp_rw [hi]
  have hNZ : (N : ℝ) ≠ 0 := by positivity
  rcases base_cases r with h | h | h <;>
    simp [model, h, carryAverage, sum_sub_distrib, sub_div, div_self hNZ]

private theorem limit_value (r : ℕ) :
    model (base r) (fracTerm (3 * r)) =
      max 0 (1 - 3 * fracTerm r) + max 0 (3 * fracTerm r - 2) := by
  have h₀ : 0 ≤ fracTerm (3 * r) := Int.fract_nonneg _
  have h₁ : fracTerm (3 * r) < 1 := Int.fract_lt_one _
  have he := triple_frac r
  rcases base_cases r with h | h | h
  · rw [h] at he ⊢
    norm_num [model] at he ⊢
    rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    linarith
  · rw [h] at he ⊢
    norm_num [model] at he ⊢
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    norm_num
  · rw [h] at he ⊢
    norm_num [model] at he ⊢
    rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    linarith

private theorem fixed_step (r : ℕ) (hr : 0 < r) :
    Tendsto (proportion r) atTop (𝓝 (max 0 (1 - 3 * fracTerm r) + max 0 (3 * fracTerm r - 2))) := by
  rw [← limit_value]
  have hc : Continuous (model (base r)) := by
    unfold model
    split_ifs <;> fun_prop
  apply ((hc.tendsto _).comp (carryAverage_limit (3 * r))).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  exact (proportion_model r N hr hN).symm

end
end NilsequenceDensity

theorem OMA.solution : type_of% @OMA.S_mo_98736.main := by
  intro r hr
  exact NilsequenceDensity.fixed_step r hr
