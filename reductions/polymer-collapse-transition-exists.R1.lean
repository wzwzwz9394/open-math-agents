import OMAStatements.S_polymer_collapse_transition_exists

-- Reduction polymer-collapse-transition-exists.R1
-- Credit: @gearashi
-- The convergence input is the single-ring limit of Janse van Rensburg et al.,
-- arXiv:2512.24303, section 3, equation (4), with the harmless rooting factor.
-- The separated contact classes below are a sufficient condition, still open.

namespace OMA.R_polymer_collapse_transition_exists_R1

open Filter Topology
open OMA.S_polymer_collapse_transition_exists

-- The linear Taylor terms cancel between the two tilts.
lemma analyticBound {f : ℝ → ℝ} {b : ℝ} (ha : AnalyticAt ℝ f b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h : ℝ in 𝓝 0,
      f (b + h) + f (b - h) - 2 * f b ≤ C * h ^ 2 := by
  obtain ⟨p, hp⟩ := ha
  obtain ⟨C, hC, hrem⟩ := Asymptotics.isBigO_iff'.mp (hp.isBigO_sub_partialSum_pow 2)
  have lin (h : ℝ) : p.partialSum 2 h = f b + h * p.coeff 1 := by
    rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_range_one,
      hp.coeff_zero, FormalMultilinearSeries.apply_eq_pow_smul_coeff, pow_one, smul_eq_mul]
  have upper : ∀ᶠ h : ℝ in 𝓝 0, f (b + h) - (f b + h * p.coeff 1) ≤ C * h ^ 2 := by
    filter_upwards [hrem] with h hh
    simp only [lin, Real.norm_eq_abs, sq_abs, abs_of_nonneg (sq_nonneg h)] at hh
    exact (le_abs_self _).trans hh
  have hn : Tendsto (fun h : ℝ => -h) (𝓝 0) (𝓝 0) := by
    simpa using (show Tendsto (fun h : ℝ => h) (𝓝 0) (𝓝 0) from tendsto_id).neg
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [upper, hn.eventually upper] with h h₁ h₂
  change f (b + -h) - (f b + -h * p.coeff 1) ≤ C * (-h) ^ 2 at h₂
  rw [sub_eq_add_neg b h]
  linear_combination h₁ + h₂

-- Starting at the origin bounds each coordinate by the number of steps taken.
lemma polygonsFinite (n : ℕ) : (polygons n).Finite := by
  cases n with
  | zero =>
    have hempty : polygons 0 = ∅ := by
      ext w
      simp [polygons]
    rw [hempty]
    exact Set.finite_empty
  | succ n =>
    have hbox : {x : Fin 3 → ℤ | ∀ j, x j ∈ Set.Icc (-(n : ℤ)) (n : ℤ)}.Finite :=
      Set.Finite.pi' (t := fun _ : Fin 3 => Set.Icc (-(n : ℤ)) (n : ℤ))
        (fun _ => Set.finite_Icc _ _)
    have hall : {w : Fin (n + 1) → Fin 3 → ℤ |
        ∀ i, ∀ j, w i j ∈ Set.Icc (-(n : ℤ)) (n : ℤ)}.Finite :=
      Set.Finite.pi' (t := fun _ : Fin (n + 1) =>
        {x : Fin 3 → ℤ | ∀ j, x j ∈ Set.Icc (-(n : ℤ)) (n : ℤ)}) (fun _ => hbox)
    apply hall.subset
    intro w hw i j
    have bound (a : ℕ) (ha : a < n + 1) : |w ⟨a, ha⟩ j| ≤ (a : ℤ) := by
      induction a with
      | zero =>
        rw [hw.2.2.1 ⟨0, ha⟩ rfl]
        simp
      | succ a ih =>
        have h : a < n := Nat.lt_of_succ_lt_succ ha
        have ha' : a < n + 1 := h.trans_le n.le_succ
        have step := hw.2.2.2 ⟨a, ha'⟩
        rw [finRotate_of_lt h] at step
        unfold Adjacent at step
        have diff : |w ⟨a, ha'⟩ j - w ⟨a + 1, ha⟩ j| ≤ 1 :=
          (Finset.single_le_sum (f := fun r : Fin 3 =>
            |w ⟨a, ha'⟩ r - w ⟨a + 1, ha⟩ r|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ j)).trans_eq step
        have prev := ih ha'
        rw [abs_le] at prev diff ⊢
        omega
    rcases i with ⟨a, ha⟩
    have hi := abs_le.mp (bound a ha)
    have han : (a : ℤ) ≤ (n : ℤ) := by omega
    exact Set.mem_Icc.mpr ⟨(neg_le_neg han).trans hi.1, hi.2.trans han⟩

-- A single family with fixed contact number gives an affine lower bound at every tilt.
lemma familyBound {n m : ℕ} (hf : (polygons n).Finite)
    {s : Finset (Fin n → Fin 3 → ℤ)} (hs : s.Nonempty)
    (hw : ∀ w ∈ s, w ∈ polygons n ∧ polygonContacts w = m) (x : ℝ) :
    Real.log (s.card : ℝ) + x * m ≤ Real.log (polygonSum n x) := by
  classical
  have hsub : s ⊆ hf.toFinset := by
    intro w h
    exact hf.mem_toFinset.mpr (hw w h).1
  have hcard : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have hmass : (s.card : ℝ) * Real.exp (x * m) ≤ polygonSum n x := by
    rw [polygonSum, finsum_mem_eq_finite_toFinset_sum _ hf]
    calc
      _ = ∑ _w ∈ s, Real.exp (x * m) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ w ∈ s, Real.exp (x * (polygonContacts w : ℝ)) := by
        apply Finset.sum_congr rfl
        intro w h
        rw [(hw w h).2]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun w _ _ => (Real.exp_pos _).le)
  have hlog := Real.log_le_log (mul_pos hcard (Real.exp_pos _)) hmass
  rwa [Real.log_mul hcard.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog

-- The thermodynamic limit, without a regularity assumption.
def H1 : Prop :=
  ∀ b : ℝ, Tendsto (fun k : ℕ => Real.log (polygonSum (2 * k) b) / (2 * (k : ℝ)))
    atTop (𝓝 (freeEnergy b))

-- At one b, for each M and arbitrarily small fixed h, two contact classes
-- separated in density by at least 4 M h each have Gibbs probability at least
-- exp(-n M h^2) for arbitrarily large even n. The separation may shrink with h.
def H2 : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ M : ℝ, 0 < M → ∀ δ : ℝ, 0 < δ →
    ∃ h : ℝ, 0 < h ∧ h < δ ∧ ∃ᶠ k : ℕ in atTop,
      ∃ i j : ℕ, 4 * M * h * (2 * (k : ℝ)) ≤ (j : ℝ) - i ∧
        ∀ m : ℕ, m = i ∨ m = j →
          ∃ s : Finset (Fin (2 * k) → Fin 3 → ℤ), s.Nonempty ∧
            (∀ w ∈ s, w ∈ polygons (2 * k) ∧ polygonContacts w = m) ∧
            Real.log (polygonSum (2 * k) b) ≤
              Real.log (s.card : ℝ) + b * m + M * h ^ 2 * (2 * (k : ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_polymer_collapse_transition_exists.main := by
  intro hlim hclasses
  unfold H1 at hlim
  unfold H2 at hclasses
  obtain ⟨b, hb, broad⟩ := hclasses
  refine ⟨b, hb, ?_⟩
  intro ha
  obtain ⟨C, hC, upper⟩ := analyticBound ha
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp upper
  obtain ⟨h, hh, hhδ, many⟩ := broad C hC δ hδ
  have hup := hball (y := h) (by simpa [Real.dist_eq, abs_of_pos hh] using hhδ)
  have lower : 2 * C * h ^ 2 ≤ freeEnergy (b + h) + freeEnergy (b - h) - 2 * freeEnergy b := by
    apply ge_of_tendsto_of_frequently
      (((hlim (b + h)).add (hlim (b - h))).sub ((hlim b).const_mul (2 : ℝ)))
    refine (many.and_eventually (eventually_gt_atTop 0)).mono ?_
    rintro k ⟨⟨i, j, gap, data⟩, hk⟩
    obtain ⟨s, hs, hsi, hi⟩ := data i (Or.inl rfl)
    obtain ⟨t, ht, htj, hj⟩ := data j (Or.inr rfl)
    have hm := familyBound (polygonsFinite (2 * k)) hs hsi (b - h)
    have hp := familyBound (polygonsFinite (2 * k)) ht htj (b + h)
    have hn : 0 < 2 * (k : ℝ) := by positivity
    change 2 * C * h ^ 2 ≤
      Real.log (polygonSum (2 * k) (b + h)) / (2 * (k : ℝ)) +
      Real.log (polygonSum (2 * k) (b - h)) / (2 * (k : ℝ)) -
      2 * (Real.log (polygonSum (2 * k) b) / (2 * (k : ℝ)))
    rw [← mul_div_assoc, ← add_div, ← sub_div, le_div_iff₀ hn]
    have hg := mul_le_mul_of_nonneg_left gap hh.le
    linear_combination hi + hj + hm + hp + hg
  have hpos := mul_pos hC (pow_pos hh 2)
  linarith only [lower, hup, hpos]

end OMA.R_polymer_collapse_transition_exists_R1
