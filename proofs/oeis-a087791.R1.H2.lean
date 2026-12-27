import OMAReductions.R_oeis_a087791_R1

namespace A5A087791

open Filter Asymptotics

lemma sq_bound (C s t : ℝ) (hC : 0 ≤ C) (hs : 0 ≤ s) (ht : 1 ≤ t)
    (h : s ^ 2 ≤ 2 * t ^ 2 + 2 * C * s) : s ≤ (2 * C + 2) * t := by
  by_contra hlt
  push_neg at hlt
  have ht0 : 0 < t := by linarith
  have hs' : 0 < s := lt_of_le_of_lt (by positivity) hlt
  nlinarith [mul_lt_mul_of_pos_right hlt hs', mul_lt_mul_of_pos_right hlt ht0, mul_le_mul_of_nonneg_left ht (mul_nonneg hC hs), mul_nonneg hC (mul_nonneg ht0.le ht0.le)]

theorem key (Q : ℕ → Prop) [DecidablePred Q]
    (h : (fun N : ℕ => ((Nat.count Q N : ℝ) - (N : ℝ) / 2)) =O[atTop]
      (fun N : ℕ => Real.sqrt (N : ℝ))) :
    (fun n : ℕ => ((Nat.nth Q n : ℝ) - 2 * (n : ℝ))) =O[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ)) := by
  obtain ⟨C, hC, hCw⟩ := h.exists_pos
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 hCw.bound
  have hN0' : ∀ N : ℕ, N0 ≤ N →
      |(Nat.count Q N : ℝ) - (N : ℝ) / 2| ≤ C * Real.sqrt (N : ℝ) := by
    intro N hN
    have := hN0 N hN
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at this
  have hinf : (Set.ofPred Q).Infinite := by
    intro hfin
    obtain ⟨M, hM⟩ := exists_nat_gt (4 * C + 2 * (hfin.toFinset.card : ℝ) + 2 + N0)
    have hc := hN0' (M ^ 2) (by
      have h1 : (N0 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith [(Nat.cast_nonneg _ : (0:ℝ) ≤ N0), (Nat.cast_nonneg _ : (0:ℝ) ≤ hfin.toFinset.card)]
      exact_mod_cast h1)
    have hcK : (Nat.count Q (M ^ 2) : ℝ) ≤ (hfin.toFinset.card : ℝ) := by
      exact_mod_cast Nat.count_le_card hfin _
    rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg M)] at hc
    nlinarith [(abs_le.mp hc).1, (Nat.cast_nonneg _ : (0:ℝ) ≤ N0), (Nat.cast_nonneg _ : (0:ℝ) ≤ hfin.toFinset.card)]
  refine Asymptotics.IsBigO.of_bound (2 * C * (2 * C + 2)) ?_
  rw [Filter.eventually_atTop]
  refine ⟨max N0 1, fun n hn => ?_⟩
  have hle : n ≤ Nat.nth Q n := (Nat.nth_strictMono hinf).id_le n
  have hb := hN0' (Nat.nth Q n) ((le_of_max_le_left hn).trans hle)
  rw [Nat.count_nth_of_infinite hinf n] at hb
  have hss : Real.sqrt (Nat.nth Q n : ℝ) ^ 2 = (Nat.nth Q n : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg _)
  have htt : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have ht1 : 1 ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast le_of_max_le_right hn)
  have hab := abs_le.mp hb
  have hst : Real.sqrt (Nat.nth Q n : ℝ) ≤ (2 * C + 2) * Real.sqrt (n : ℝ) :=
    sq_bound C _ _ hC.le (Real.sqrt_nonneg _) ht1 (by rw [hss, htt]; linarith [hab.1])
  have hmul := mul_le_mul_of_nonneg_left hst hC.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), abs_le]
  constructor <;> nlinarith [hab.1, hab.2]

end A5A087791

theorem OMA.solution : OMA.R_oeis_a087791_R1.H2 := by
  intro Q _ h
  exact A5A087791.key Q h
