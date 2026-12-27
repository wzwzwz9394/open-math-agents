import OMAStatements.S_oeis_a248520
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

open Real Filter Topology OMA.S_oeis_a248520

-- A uniform bound on the error in the linear approximation controls
-- both the individual floor increments and the density of selected indices.
theorem OMA.solution : type_of% @OMA.S_oeis_a248520.main := by
  classical
  let f (n : ℕ) := cot (π/(2*(n:ℝ)))
  have b (n : ℕ) (hn : 8 ≤ n) : 2/π*n-1/4 ≤ f n ∧ f n ≤ 2/π*n := by
    let x := π/(2*(n:ℝ))
    have he : (8:ℝ) ≤ n := by exact_mod_cast hn
    have hx : 0 < x := by unfold x; positivity
    have hx2 : x ≤ 1/2 := by
      unfold x
      rw [div_le_iff₀ (by positivity)]
      linarith [pi_lt_four]
    have hp : x < π/2 := by linarith [pi_gt_three]
    have hcos : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith,hp⟩
    change _ ≤ cot x ∧ cot x ≤ _
    rw [show 2/π*n = x⁻¹ by unfold x;field_simp, cot_eq_cos_div_sin]
    constructor
    · refine le_trans (b:=cos x/x) ?_ (div_le_div_of_nonneg_left hcos.le
        (sin_pos_of_pos_of_lt_pi hx (by linarith)) (sin_le hx.le))
      rw [le_div_iff₀ hx,sub_mul,inv_mul_cancel₀ hx.ne']
      nlinarith [one_sub_sq_div_two_le_cos (x:=x)]
    · simpa [tan_eq_sin_div_cos] using one_div_le_one_div_of_le hx (le_tan hx.le hp)
  have slope : 1/4 < 2/π ∧ 2/π < 3/4 := by
    rw [lt_div_iff₀ pi_pos,div_lt_iff₀ pi_pos]
    constructor <;> linarith [pi_gt_three,pi_lt_four]
  let c : ℤ := Nat.count selected 8 - (8-height 8)
  have count (n : ℕ) (hn : 8 ≤ n) : (Nat.count selected n : ℤ) = ((n:ℤ)-height n) + c := by
    induction n, hn using Nat.le_induction with
    | base => unfold c; omega
    | succ n hn ih =>
      have a := b n hn
      have u := b (n+1) (by omega)
      push_cast at u
      have lb : height n ≤ height (n+1) := Int.floor_mono (show f n ≤ f (n+1) by linarith)
      have ub : height (n+1) ≤ height n + 1 := by
        change ⌊f (n+1)⌋ ≤ ⌊f n⌋ + 1
        rw [← Int.floor_add_one]
        exact Int.floor_mono (by linarith)
      rw [Nat.count_succ,Nat.cast_add]
      simp only [selected,show 0<n by omega,true_and]
      split <;> push_cast <;> omega
  have hc : Tendsto (fun n : ℕ => (Nat.count selected n : ℝ)/n) atTop (𝓝 (1-2/π)) := by
    have eq (x : ℝ) : Tendsto (fun n : ℕ => 1-2/π + x/n) atTop (𝓝 (1-2/π)) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat x).const_add (1-2/π)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (eq (c-2)) (eq (c+2)) ?_ ?_
    all_goals
      filter_upwards [eventually_ge_atTop 8] with n hn
      have h := congrArg (Int.cast : ℤ → ℝ) (count n hn)
      have lo : f n < (height n : ℝ)+1 := Int.lt_floor_add_one _
      have hi : (height n : ℝ) ≤ f n := Int.floor_le _
      have b0 := b n hn
      have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0<n)
      push_cast at h
      first | rw [le_div_iff₀ hn',add_mul,div_mul_cancel₀ _ hn'.ne']
            | rw [div_le_iff₀ hn',add_mul,div_mul_cancel₀ _ hn'.ne']
      linarith
  have hs : (0 : ℝ) < 1-2/π := by linarith
  have hinf : (Set.ofPred selected).Infinite := fun hfin => hs.ne' (tendsto_nhds_unique hc
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_const_div_atTop_nhds_zero_nat (hfin.toFinset.card : ℝ))
      (Eventually.of_forall fun _ => by positivity)
      (Eventually.of_forall fun n => div_le_div_of_nonneg_right (by exact_mod_cast Nat.count_le_card hfin n) (Nat.cast_nonneg n))))
  have hrat := hc.comp (Nat.nth_strictMono hinf).tendsto_atTop
  simp only [Function.comp_def, Nat.count_nth_of_infinite hinf] at hrat
  rw [show π / (π - 2) = (1 - 2 / π)⁻¹ by
    field_simp [pi_ne_zero, hs.ne', (by linarith [pi_gt_three] : π - 2 ≠ 0)]]
  have hfin := (hrat.inv₀ hs.ne').mul (tendsto_natCast_div_add_atTop (1 : ℝ))
  rw [mul_one] at hfin
  refine hfin.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [inv_div,div_mul_div_cancel₀ hn']
