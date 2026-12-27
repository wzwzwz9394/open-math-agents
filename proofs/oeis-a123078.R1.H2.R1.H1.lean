import OMAReductions.R_oeis_a123078_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a123078_R1_H2_R1.H1 := by
  intro P _ hdens
  have hinf : (Set.ofPred P).Infinite := by
    by_contra hfin
    rw [Set.not_infinite] at hfin
    let M : ℕ := hfin.toFinset.sup id + 1
    have hbdd : ∀ x : ℕ, P x → x < M := by
      intro x hx
      have hle : x ≤ hfin.toFinset.sup id :=
        Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hx)
      dsimp [M]; omega
    have hconst : ∀ N : ℕ, M ≤ N → Nat.count P N = Nat.count P M := by
      intro N hN
      induction N, hN using Nat.le_induction with
      | base => rfl
      | succ N hMN ih =>
          rw [Nat.count_succ, ih]
          have hnot : ¬ P N := fun hPN => Nat.not_lt.mpr hMN (hbdd N hPN)
          simp [hnot]
    have hzero : Filter.Tendsto (fun N : ℕ => (Nat.count P N : ℝ) / (N : ℝ))
        Filter.atTop (nhds 0) := by
      have hc0 : Filter.Tendsto (fun N : ℕ => (Nat.count P M : ℝ) / (N : ℝ))
          Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      refine hc0.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop M] with N hN
      rw [hconst N hN]
    have heq : (1 / 1000 : ℝ) = 0 := tendsto_nhds_unique hdens hzero
    norm_num at heq
  have hj_atTop : Filter.Tendsto (Nat.nth P) Filter.atTop Filter.atTop :=
    (Nat.nth_strictMono hinf).tendsto_atTop
  have hcomp : Filter.Tendsto
      (fun k : ℕ => (Nat.count P (Nat.nth P k) : ℝ) / (Nat.nth P k : ℝ))
      Filter.atTop (nhds (1 / 1000 : ℝ)) :=
    hdens.comp hj_atTop
  have hk_over_j : Filter.Tendsto
      (fun k : ℕ => (k : ℝ) / (Nat.nth P k : ℝ))
      Filter.atTop (nhds (1 / 1000 : ℝ)) := by
    refine hcomp.congr fun k => ?_
    simp only [Nat.count_nth_of_infinite hinf k]
  have hinv := hk_over_j.inv₀ (by norm_num : (1 / 1000 : ℝ) ≠ 0)
  have hmul := hinv.mul_const ((1 / 1000 : ℝ))
  have hlim1 : ((1 / 1000 : ℝ)⁻¹ * (1 / 1000 : ℝ)) = 1 := by norm_num
  rw [hlim1] at hmul
  have hgnz : ∀ᶠ k : ℕ in Filter.atTop, 1000 * (k : ℝ) ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    positivity
  rw [Asymptotics.isEquivalent_iff_tendsto_one hgnz]
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  simp only [Pi.div_apply, inv_div]
  field_simp [ne_of_gt hkR]
