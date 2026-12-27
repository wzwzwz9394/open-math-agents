import OMAReductions.R_Erdos859_erdos_859_R1_H2_R1

open Filter Topology

theorem OMA.solution : OMA.R_Erdos859_erdos_859_R1_H2_R1.H1 := by
  intro P inst q hq hp
  let C := fun n : ℕ => (((Finset.range n).filter P).card : ℝ)
  let B : ℝ := ((Finset.Icc 1 q).filter P).card
  let E := fun n : ℕ => C n - n * (B / q)
  have step (n : ℕ) : C (n + 1) = C n + if P n then 1 else 0 := by
    unfold C
    by_cases h : P n <;> simp [Finset.range_add_one, Finset.filter_insert, h]
  have block (n : ℕ) (hn : 0 < n) : C (n + q) = C n + B := by
    induction n, hn using Nat.le_induction with
    | base =>
      have eq : Finset.range (1 + q) = insert 0 (Finset.Icc 1 q) := by
        ext i
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [step 0]
      unfold C B
      rw [eq]
      by_cases h : P 0 <;> simp [Finset.filter_insert, h, add_comm]
    | succ n hn ih =>
      rw [show n + 1 + q = n + q + 1 by omega, step, step n, ih]
      by_cases h : P n <;> simp [hp n hn, h, add_right_comm]
  have per (n : ℕ) (hn : 0 < n) : E (n + q) = E n := by
    unfold E
    rw [block n hn, Nat.cast_add]
    have h : (q : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  obtain ⟨M, hM⟩ := ((Finset.range (q + 1)).finite_toSet.image (fun n => |E n|)).bddAbove
  have bound (n : ℕ) : |E n| ≤ M := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n ≤ q
      · exact hM ⟨n, Finset.mem_range.mpr (by omega), rfl⟩
      · have e := per (n - q) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at e
        rw [e]
        exact ih (n - q) (by omega)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (M / ε)),
    eventually_gt_atTop (0 : ℕ)] with n hn hn0
  have pos : 0 < (n : ℝ) := by positivity
  change M / ε < (n : ℝ) at hn
  change dist (C n / n) (B / q) < ε
  rw [Real.dist_eq, show C n / n - B / q = E n / n by unfold E; rw [sub_div, mul_div_cancel_left₀ _ pos.ne'],
    abs_div, abs_of_pos pos, div_lt_iff₀ pos, mul_comm]
  exact (bound n).trans_lt ((div_lt_iff₀ hε).mp hn)
