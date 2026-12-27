import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_R1

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_R1_H2_R1

open Filter Real

/-- Simultaneous one-sided rational approximation preserving the order. -/
def H1 : Prop :=
  ∀ γ : Fin 4 → ℝ, StrictMono γ → γ 0 = 0 →
    ∀ᶠ k : ℕ in atTop, ∃ q : Fin 4 → ℚ, StrictMono q ∧
      ∀ i : Fin 4, γ i < (q i : ℝ) ∧ (q i : ℝ) < γ i + 1 / ((k : ℝ) + 1)

/-- A finite-scale sieve goal. Only rational locations and a single
precision are prescribed, and the winning pair may depend on both. -/
def H2 : Prop :=
  ∀ q : Fin 4 → ℚ, StrictMono q → q 0 = 0 → ∀ k : ℕ,
    ∃ (n : ℕ) (i j : Fin 4), k + 2 ≤ n ∧ i < j ∧
      |(primeGap n : ℝ) - ((q j : ℝ) - (q i : ℝ)) * log n| <
        (1 / ((k : ℝ) + 1)) * log n

theorem approximation : H1 := by
  intro γ hγ _
  have hs : ∀ᶠ k : ℕ in atTop, ∀ i j : Fin 4, i < j →
      γ i + 1 / ((k : ℝ) + 1) < γ j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i < j
    · have ht := (tendsto_const_nhds (x := γ i)).add tendsto_one_div_add_atTop_nhds_zero_nat
      exact (ht.eventually (gt_mem_nhds (show γ i + 0 < γ j by simpa using hγ h))).mono
        fun _ hk _ => hk
    · exact Eventually.of_forall fun _ hij => (h hij).elim
  filter_upwards [hs] with k hk
  choose q hq using fun i : Fin 4 => exists_rat_btwn
    (show γ i < γ i + 1 / ((k : ℝ) + 1) by exact lt_add_of_pos_right _ (by positivity))
  refine ⟨q, ?_, hq⟩
  intro i j hij
  exact Rat.cast_lt.mp (((hq i).2.trans (hk i j hij)).trans (hq j).1)

theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_variants_merikoski_R1.H2 := by
  intro ha hb γ hγ hz
  have hits : ∀ᶠ k : ℕ in atTop, ∃ i j : Fin 4, i < j ∧ ∃ n : ℕ, k ≤ n ∧
      |Erdos5.normalizedGap n - (γ j - γ i)| < 2 * (1 / ((k : ℝ) + 1)) := by
    filter_upwards [ha γ hγ hz] with k hk
    obtain ⟨q, hq, he⟩ := hk
    obtain ⟨n, i, j, hn, hij, hg⟩ := hb (fun l => q l - q 0)
      (fun _ _ h => sub_lt_sub_right (hq h) _) (sub_self _) k
    refine ⟨i, j, hij, n, by omega, ?_⟩
    have hp : 0 < log n := log_pos (by exact_mod_cast (show 1 < n by omega))
    simp only [Rat.cast_sub, sub_sub_sub_cancel_right] at hg
    have hd : |Erdos5.normalizedGap n - ((q j : ℝ) - q i)| < 1 / ((k : ℝ) + 1) := by
      unfold Erdos5.normalizedGap
      rw [div_sub' hp.ne', mul_comm (log n), abs_div, abs_of_pos hp, div_lt_iff₀ hp]
      exact hg
    rw [abs_lt] at hd ⊢
    constructor <;> linarith [(he i).1, (he i).2, (he j).1, (he j).2]
  obtain ⟨i, hi⟩ := frequently_exists.mp hits.frequently
  obtain ⟨j, hj⟩ := frequently_exists.mp hi
  refine ⟨i, j, hj.exists.choose_spec.1, ?_⟩
  apply mapClusterPt_iff_frequently.mpr
  intro s hs
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
  apply frequently_atTop.mpr
  intro N
  have ht := (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨k, ⟨_, n, hn, hd⟩, hk, he⟩ := (hj.and_eventually ((eventually_ge_atTop N).and
    (ht.eventually (gt_mem_nhds (show (2 : ℝ) * 0 < ε by simpa))))).exists
  refine ⟨n, hk.trans hn, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq]
  exact hd.trans he

end OMA.R_Erdos5_erdos_5_variants_merikoski_R1_H2_R1
