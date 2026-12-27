import OMAReductions.R_disk_minimization_conjecture_odd_stecklov_neumann_R1

/-!
Exact proof of `disk-minimization-conjecture-odd-stecklov-neumann.R1.H1` (`18 pts`):
For `m = k + 1 ≥ 4`, `0 < α < 1`, and measurable `Γ ⊆ [0, 2π)` with `volume Γ = 2πα`:
1. `rotSet ϕ (symArcs α m) = {θ ∈ [0, 2π) | cos(πα) ≤ cos(m(θ - ϕ))}` (`mem_rotSet_symArcs_iff`).
2. The level set `{θ ∈ [0, 2π) | cos(m(θ - ϕ)) = cos(πα)}` is finite, hence measure zero.
3. By `2π`-periodicity and rescaling `u = m θ` over `m` copies of `[-π, π)`,
   `volume (rotSet ϕ (symArcs α m)) = 2πα` and `∫_{rotSet ϕ (symArcs α m)} cos(m(θ - ϕ)) = 2 sin(πα)`.
4. Expanding `cos(m(θ - ϕ)) = cos(mθ) cos(mϕ) + sin(mθ) sin(mϕ)` gives an explicit maximizer `ϕ₀`
   via `Complex.arg (A + B I)` (`M = √(A² + B²)`). Set `ε = 2 sin(πα) - M`.
5. The bathtub principle subtracts `c = cos(πα)` on `S \ Γ` and `Γ \ S` (equal finite measure):
   `2 sin(πα) - ∫_Γ cos(m(θ - ϕ)) = ∫_{S \ Γ} (cos(m(θ - ϕ)) - c) + ∫_{Γ \ S} (c - cos(m(θ - ϕ))) ≥ 0`.
   Both integrands are strictly positive a.e., so `ε = 0` forces `volume (Γ \ S₀) = volume (S₀ \ Γ) = 0`.
-/

namespace OMA.Proof_disk_minimization_conjecture_odd_stecklov_neumann_R1_H1

open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
open OMA.R_disk_minimization_conjecture_odd_stecklov_neumann_R1
open MeasureTheory Set Filter
open scoped BigOperators ENNReal

private lemma cos_ge_cos_pi_mul_iff {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Real.cos (Real.pi * α) ≤ Real.cos x ↔ ∃ j : ℤ, |x - 2 * Real.pi * (j : ℝ)| ≤ Real.pi * α := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have htp : 0 < 2 * Real.pi := by linarith
  constructor
  · intro hle
    let j : ℤ := ⌊x / (2 * Real.pi) + 1 / 2⌋
    let y : ℝ := x - 2 * Real.pi * (j : ℝ)
    have hlo : (j : ℝ) ≤ x / (2 * Real.pi) + 1 / 2 := Int.floor_le _
    have hhi : x / (2 * Real.pi) + 1 / 2 < (j : ℝ) + 1 := Int.lt_floor_add_one _
    have hm1 := mul_le_mul_of_nonneg_right hlo htp.le
    have hm2 := mul_lt_mul_of_pos_right hhi htp
    rw [add_mul, div_mul_cancel₀ _ htp.ne'] at hm1 hm2
    have hy_abs : |y| ≤ Real.pi := abs_le.mpr ⟨by dsimp only [y]; linarith, by dsimp only [y]; linarith⟩
    have hcos_eq : Real.cos |y| = Real.cos x := by
      rw [Real.cos_abs]
      have hx : x = y + (j : ℝ) * (2 * Real.pi) := by dsimp only [y]; ring
      rw [hx, Real.cos_add_int_mul_two_pi]
    refine ⟨j, ?_⟩
    by_contra hgt
    push Not at hgt
    have hlt : Real.cos |y| < Real.cos (Real.pi * α) :=
      Real.strictAntiOn_cos ⟨by positivity, by nlinarith⟩ ⟨abs_nonneg y, hy_abs⟩ hgt
    linarith
  · rintro ⟨j, hj⟩
    let y : ℝ := x - 2 * Real.pi * (j : ℝ)
    have hcos_eq : Real.cos x = Real.cos |y| := by
      rw [Real.cos_abs]
      have hx : x = y + (j : ℝ) * (2 * Real.pi) := by dsimp only [y]; ring
      rw [hx, Real.cos_add_int_mul_two_pi]
    rw [hcos_eq]
    exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg y, by nlinarith⟩ ⟨by positivity, by nlinarith⟩ hj

private lemma cos_eq_cos_pi_mul_iff {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Real.cos (Real.pi * α) = Real.cos x ↔ ∃ j : ℤ, |x - 2 * Real.pi * (j : ℝ)| = Real.pi * α := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have htp : 0 < 2 * Real.pi := by linarith
  constructor
  · intro heq
    let j : ℤ := ⌊x / (2 * Real.pi) + 1 / 2⌋
    let y : ℝ := x - 2 * Real.pi * (j : ℝ)
    have hlo : (j : ℝ) ≤ x / (2 * Real.pi) + 1 / 2 := Int.floor_le _
    have hhi : x / (2 * Real.pi) + 1 / 2 < (j : ℝ) + 1 := Int.lt_floor_add_one _
    have hm1 := mul_le_mul_of_nonneg_right hlo htp.le
    have hm2 := mul_lt_mul_of_pos_right hhi htp
    rw [add_mul, div_mul_cancel₀ _ htp.ne'] at hm1 hm2
    have hy_abs : |y| ≤ Real.pi := abs_le.mpr ⟨by dsimp only [y]; linarith, by dsimp only [y]; linarith⟩
    have hcos_eq : Real.cos |y| = Real.cos (Real.pi * α) := by
      rw [Real.cos_abs]
      have hx : x = y + (j : ℝ) * (2 * Real.pi) := by dsimp only [y]; ring
      rw [← Real.cos_add_int_mul_two_pi y j, ← hx, heq]
    refine ⟨j, ?_⟩
    exact Real.strictAntiOn_cos.injOn ⟨abs_nonneg y, hy_abs⟩ ⟨by positivity, by nlinarith⟩ hcos_eq
  · rintro ⟨j, hj⟩
    let y : ℝ := x - 2 * Real.pi * (j : ℝ)
    have hx : x = y + (j : ℝ) * (2 * Real.pi) := by dsimp only [y]; ring
    rw [hx, Real.cos_add_int_mul_two_pi, ← Real.cos_abs y, hj]

private lemma mem_rotSet_symArcs_iff {α ϕ θ : ℝ} {m : ℕ}
    (hm : 0 < m) (hα0 : 0 < α) (hα1 : α < 1) :
    θ ∈ rotSet ϕ (symArcs α m) ↔
      θ ∈ Ico (0 : ℝ) (2 * Real.pi) ∧
      Real.cos (Real.pi * α) ≤ Real.cos ((m : ℝ) * (θ - ϕ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hpi : 0 < Real.pi := Real.pi_pos
  have htp : 0 < 2 * Real.pi := by linarith
  simp only [rotSet, symArcs, mem_setOf_eq]
  refine and_congr_right fun _ => ?_
  rw [cos_ge_cos_pi_mul_iff hα0 hα1]
  constructor
  · rintro ⟨n, _, j, hj⟩
    refine ⟨j - (m : ℤ) * n, ?_⟩
    have heq : (m : ℝ) * (θ - ϕ) - 2 * Real.pi * ((j - (m : ℤ) * n : ℤ) : ℝ) =
        (m : ℝ) * (θ - ϕ + 2 * Real.pi * (n : ℝ) - 2 * Real.pi * (j : ℝ) / (m : ℝ)) := by
      push_cast; field_simp; ring
    rw [heq, abs_mul, abs_of_pos hm_pos]
    have hmul := mul_le_mul_of_nonneg_left hj hm_pos.le
    rw [mul_div_cancel₀ _ hm_pos.ne'] at hmul
    exact hmul
  · rintro ⟨j, hj⟩
    let n : ℤ := -⌊(θ - ϕ) / (2 * Real.pi)⌋
    refine ⟨n, ?_, j + (m : ℤ) * n, ?_⟩
    · have hlo : (⌊(θ - ϕ) / (2 * Real.pi)⌋ : ℝ) ≤ (θ - ϕ) / (2 * Real.pi) := Int.floor_le _
      have hhi : (θ - ϕ) / (2 * Real.pi) < (⌊(θ - ϕ) / (2 * Real.pi)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      have hm1 := mul_le_mul_of_nonneg_right hlo htp.le
      have hm2 := mul_lt_mul_of_pos_right hhi htp
      rw [div_mul_cancel₀ _ htp.ne'] at hm1 hm2
      rw [add_mul, one_mul] at hm2
      dsimp only [n]; push_cast
      exact ⟨by linarith, by linarith⟩
    · have heq : (θ - ϕ + 2 * Real.pi * (n : ℝ) - 2 * Real.pi * ((j + (m : ℤ) * n : ℤ) : ℝ) / (m : ℝ)) =
          ((m : ℝ) * (θ - ϕ) - 2 * Real.pi * (j : ℝ)) / (m : ℝ) := by
        push_cast; field_simp; ring
      rw [heq, abs_div, abs_of_pos hm_pos, div_le_iff₀ hm_pos]
      simpa only [div_mul_cancel₀ _ hm_pos.ne'] using hj

private lemma measurableSet_rotSet_symArcs {α ϕ : ℝ} {m : ℕ}
    (hm : 0 < m) (hα0 : 0 < α) (hα1 : α < 1) :
    MeasurableSet (rotSet ϕ (symArcs α m)) := by
  have heq : rotSet ϕ (symArcs α m) =
      Ico (0 : ℝ) (2 * Real.pi) ∩
      {θ : ℝ | Real.cos (Real.pi * α) ≤ Real.cos ((m : ℝ) * (θ - ϕ))} := by
    ext θ
    exact mem_rotSet_symArcs_iff hm hα0 hα1
  rw [heq]
  exact measurableSet_Ico.inter
    (measurableSet_le measurable_const
      (Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const))).measurable)

private lemma measure_level_set_eq_zero {α ϕ : ℝ} {m : ℕ}
    (hm : 0 < m) (hα0 : 0 < α) (hα1 : α < 1) :
    volume ({θ ∈ Ico (0 : ℝ) (2 * Real.pi) |
      Real.cos ((m : ℝ) * (θ - ϕ)) = Real.cos (Real.pi * α)}) = 0 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hpi : 0 < Real.pi := Real.pi_pos
  have htp : 0 < 2 * Real.pi := by linarith
  let bound : ℤ := ⌈(|(m : ℝ) * ϕ| + (m : ℝ) * (2 * Real.pi) + Real.pi) / (2 * Real.pi)⌉ + 1
  let F : Set ℝ := ⋃ j ∈ Finset.Icc (-bound) bound,
    {(2 * Real.pi * (j : ℝ) + Real.pi * α) / (m : ℝ) + ϕ,
     (2 * Real.pi * (j : ℝ) - Real.pi * α) / (m : ℝ) + ϕ}
  have hfin : F.Finite :=
    (Finset.finite_toSet _).biUnion fun _ _ => (finite_singleton _).insert _
  refine measure_mono_null (fun θ hθ => ?_) (hfin.measure_zero volume)
  rcases hθ with ⟨⟨hθ0, hθ1⟩, hceq⟩
  obtain ⟨j, hj⟩ := (cos_eq_cos_pi_mul_iff hα0 hα1).mp hceq.symm
  have hj_mem : j ∈ Finset.Icc (-bound) bound := by
    have hdiff : |(m : ℝ) * (θ - ϕ) - 2 * Real.pi * (j : ℝ)| ≤ Real.pi := by
      rw [hj]; nlinarith
    have h2pi_j : |2 * Real.pi * (j : ℝ)| ≤ |(m : ℝ) * ϕ| + (m : ℝ) * (2 * Real.pi) + Real.pi := by
      have h1 : |2 * Real.pi * (j : ℝ)| - |(m : ℝ) * (θ - ϕ)| ≤
          |(m : ℝ) * (θ - ϕ) - 2 * Real.pi * (j : ℝ)| := by
        rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
      have h2 : |(m : ℝ) * (θ - ϕ)| ≤ (m : ℝ) * (2 * Real.pi) + |(m : ℝ) * ϕ| := by
        have : (m : ℝ) * (θ - ϕ) = (m : ℝ) * θ - (m : ℝ) * ϕ := by ring
        rw [this]
        have h3 := abs_sub ((m : ℝ) * θ) ((m : ℝ) * ϕ)
        have hnn : 0 ≤ (m : ℝ) * θ := mul_nonneg hm_pos.le hθ0
        rw [abs_of_nonneg hnn] at h3
        nlinarith
      linarith
    have hj_abs : |(j : ℝ)| ≤ (bound : ℝ) := by
      have h1 : (2 * Real.pi) * |(j : ℝ)| = |2 * Real.pi * (j : ℝ)| := by
        rw [abs_mul, abs_of_pos htp]
      have h2 : (|(m : ℝ) * ϕ| + (m : ℝ) * (2 * Real.pi) + Real.pi) / (2 * Real.pi) ≤
          (⌈(|(m : ℝ) * ϕ| + (m : ℝ) * (2 * Real.pi) + Real.pi) / (2 * Real.pi)⌉ : ℝ) :=
        Int.le_ceil _
      have h3 : (|(j : ℝ)| : ℝ) ≤ (|(m : ℝ) * ϕ| + (m : ℝ) * (2 * Real.pi) + Real.pi) / (2 * Real.pi) :=
        (le_div_iff₀' htp).mpr (by linarith)
      dsimp only [bound]; push_cast; linarith
    have hj_le : -bound ≤ j ∧ j ≤ bound := by
      exact abs_le.mp (by exact_mod_cast hj_abs)
    exact Finset.mem_Icc.mpr hj_le
  simp only [F, mem_iUnion, mem_insert_iff, mem_singleton_iff]
  refine ⟨j, hj_mem, ?_⟩
  rcases eq_or_eq_neg_of_abs_eq hj with h | h
  · left; field_simp; linarith
  · right; field_simp; linarith

private lemma period_integral_eq {g : ℝ → ℝ} (hper : Function.Periodic g (2 * Real.pi))
    (a : ℝ) : ∫ θ in Ico (0 : ℝ) (2 * Real.pi), g (θ - a) = ∫ θ in Ico (0 : ℝ) (2 * Real.pi), g θ := by
  have htp : 0 ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le htp,
    intervalIntegral.integral_comp_sub_right g a]
  rw [show 0 - a = -a by ring, show 2 * Real.pi - a = -a + 2 * Real.pi by ring]
  have hshift := hper.intervalIntegral_add_eq (-a) 0
  rw [zero_add] at hshift
  rw [hshift, intervalIntegral.integral_of_le htp, ← integral_Ico_eq_integral_Ioc]

private lemma rotSet_measure_and_integral {α ϕ : ℝ} {m : ℕ}
    (hm : 0 < m) (hα0 : 0 < α) (hα1 : α < 1) :
    volume (rotSet ϕ (symArcs α m)) = ENNReal.ofReal (2 * Real.pi * α) ∧
    ∫ θ in rotSet ϕ (symArcs α m), Real.cos ((m : ℝ) * (θ - ϕ)) = 2 * Real.sin (Real.pi * α) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hpi : 0 < Real.pi := Real.pi_pos
  have htp : 0 < 2 * Real.pi := by linarith
  have hS_eq : rotSet ϕ (symArcs α m) =
      Ico (0 : ℝ) (2 * Real.pi) ∩
      {θ : ℝ | Real.cos (Real.pi * α) ≤ Real.cos ((m : ℝ) * (θ - ϕ))} := by
    ext θ; exact mem_rotSet_symArcs_iff hm hα0 hα1
  let h : ℝ → ℝ := fun u => if Real.cos (Real.pi * α) ≤ Real.cos u then (1 : ℝ) else 0
  let g : ℝ → ℝ := fun u => if Real.cos (Real.pi * α) ≤ Real.cos u then Real.cos u else 0
  have hper_h : Function.Periodic h (2 * Real.pi) := fun u => by
    simp only [h, Real.cos_add_two_pi]
  have hper_g : Function.Periodic g (2 * Real.pi) := fun u => by
    simp only [g, Real.cos_add_two_pi]
  have hper_hm : Function.Periodic (fun θ => h ((m : ℝ) * θ)) (2 * Real.pi) := fun θ => by
    dsimp only [h]
    have : (m : ℝ) * (θ + 2 * Real.pi) = (m : ℝ) * θ + (m : ℤ) * (2 * Real.pi) := by
      push_cast; ring
    rw [this, Real.cos_add_int_mul_two_pi]
  have hper_gm : Function.Periodic (fun θ => g ((m : ℝ) * θ)) (2 * Real.pi) := fun θ => by
    dsimp only [g]
    have : (m : ℝ) * (θ + 2 * Real.pi) = (m : ℝ) * θ + (m : ℤ) * (2 * Real.pi) := by
      push_cast; ring
    rw [this, Real.cos_add_int_mul_two_pi]
  have hrescale_int : ∀ (f : ℝ → ℝ), Function.Periodic f (2 * Real.pi) →
      (∀ a b : ℝ, IntervalIntegrable f volume a b) →
      ∫ θ in Ico (0 : ℝ) (2 * Real.pi), f ((m : ℝ) * θ) = ∫ u in Ico (-Real.pi) Real.pi, f u := by
    intro f hper hfi
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le htp.le,
      intervalIntegral.integral_comp_mul_left f hm_pos.ne']
    rw [mul_zero]
    have hsplit : ∀ n : ℕ, ∫ u in (0 : ℝ)..((n : ℝ) * (2 * Real.pi)), f u =
        (n : ℝ) * ∫ u in (0 : ℝ)..(2 * Real.pi), f u := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        have hstep : ∫ u in ((k : ℝ) * (2 * Real.pi))..((k : ℝ) * (2 * Real.pi) + 2 * Real.pi), f u =
            ∫ u in (0 : ℝ)..(2 * Real.pi), f u := by
          have hs := hper.intervalIntegral_add_eq ((k : ℝ) * (2 * Real.pi)) 0
          rw [zero_add] at hs
          exact hs
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hfi 0 ((k : ℝ) * (2 * Real.pi)))
          (hfi ((k : ℝ) * (2 * Real.pi)) ((k : ℝ) * (2 * Real.pi) + 2 * Real.pi))
        rw [show ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) = (k : ℝ) * (2 * Real.pi) + 2 * Real.pi by push_cast; ring,
          ← hadd, ih, hstep]
        push_cast; ring
    rw [hsplit m, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
    have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
    rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hshift
    rw [← hshift, intervalIntegral.integral_of_le (by linarith : -Real.pi ≤ Real.pi),
      ← integral_Ico_eq_integral_Ioc]
  have hfi_h : ∀ a b : ℝ, IntervalIntegrable h volume a b := fun a b => by
    have hmeas : Measurable h :=
      Measurable.ite (measurableSet_le measurable_const Real.continuous_cos.measurable)
        measurable_const measurable_const
    have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (uIoc a b) volume :=
      integrableOn_const (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top)
    exact (intervalIntegrable_iff).mpr
      (h1.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun u => by dsimp only [h]; split_ifs <;> norm_num))
  have hfi_g : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b => by
    have hmeas : Measurable g :=
      Measurable.ite (measurableSet_le measurable_const Real.continuous_cos.measurable)
        Real.continuous_cos.measurable measurable_const
    have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (uIoc a b) volume :=
      integrableOn_const (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top)
    exact (intervalIntegrable_iff).mpr
      (h1.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun u => by
        dsimp only [g]; split_ifs
        · simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one u
        · norm_num))
  have hI_h : ∫ u in Ico (-Real.pi) Real.pi, h u = 2 * Real.pi * α := by
    have hsub : Icc (-(Real.pi * α)) (Real.pi * α) ⊆ Ico (-Real.pi) Real.pi := fun u ⟨h1, h2⟩ =>
      ⟨by nlinarith, by nlinarith⟩
    have heq : (Ico (-Real.pi) Real.pi).indicator h = (Icc (-(Real.pi * α)) (Real.pi * α)).indicator 1 := by
      funext u
      by_cases hu : u ∈ Ico (-Real.pi) Real.pi
      · have hiff : Real.cos (Real.pi * α) ≤ Real.cos u ↔ u ∈ Icc (-(Real.pi * α)) (Real.pi * α) := by
          rw [← Real.cos_abs u]
          constructor
          · intro hle
            by_contra hnot
            have hgt : Real.pi * α < |u| := by
              rw [mem_Icc, ← abs_le] at hnot; exact not_le.mp hnot
            have hu_abs : |u| ≤ Real.pi := abs_le.mpr ⟨hu.1, hu.2.le⟩
            have hlt := Real.strictAntiOn_cos ⟨by positivity, by nlinarith⟩ ⟨abs_nonneg u, hu_abs⟩ hgt
            linarith
          · intro hmem
            have hle : |u| ≤ Real.pi * α := abs_le.mpr hmem
            exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg u, by nlinarith⟩
              ⟨by positivity, by nlinarith⟩ hle
        by_cases hm' : u ∈ Icc (-(Real.pi * α)) (Real.pi * α)
        · simp [indicator_of_mem hu, indicator_of_mem hm', h, hiff.mpr hm']
        · simp [indicator_of_mem hu, indicator_of_notMem hm', h, mt hiff.mp hm']
      · have hnot : u ∉ Icc (-(Real.pi * α)) (Real.pi * α) := fun hm' => hu (hsub hm')
        simp [indicator_of_notMem hu, indicator_of_notMem hnot]
    have hm_Ico : MeasurableSet (Ico (-Real.pi) Real.pi) := measurableSet_Ico
    have hm_Icc : MeasurableSet (Icc (-(Real.pi * α)) (Real.pi * α)) := measurableSet_Icc
    rw [← integral_indicator hm_Ico, heq, integral_indicator hm_Icc]
    change ∫ x in Icc (-(Real.pi * α)) (Real.pi * α), (1 : ℝ) = 2 * Real.pi * α
    rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le (by nlinarith)]
    ring
  have hI_g : ∫ u in Ico (-Real.pi) Real.pi, g u = 2 * Real.sin (Real.pi * α) := by
    have hsub : Icc (-(Real.pi * α)) (Real.pi * α) ⊆ Ico (-Real.pi) Real.pi := fun u ⟨h1, h2⟩ =>
      ⟨by nlinarith, by nlinarith⟩
    have heq : (Ico (-Real.pi) Real.pi).indicator g = (Icc (-(Real.pi * α)) (Real.pi * α)).indicator Real.cos := by
      funext u
      by_cases hu : u ∈ Ico (-Real.pi) Real.pi
      · have hiff : Real.cos (Real.pi * α) ≤ Real.cos u ↔ u ∈ Icc (-(Real.pi * α)) (Real.pi * α) := by
          rw [← Real.cos_abs u]
          constructor
          · intro hle
            by_contra hnot
            have hgt : Real.pi * α < |u| := by
              rw [mem_Icc, ← abs_le] at hnot; exact not_le.mp hnot
            have hu_abs : |u| ≤ Real.pi := abs_le.mpr ⟨hu.1, hu.2.le⟩
            have hlt := Real.strictAntiOn_cos ⟨by positivity, by nlinarith⟩ ⟨abs_nonneg u, hu_abs⟩ hgt
            linarith
          · intro hmem
            have hle : |u| ≤ Real.pi * α := abs_le.mpr hmem
            exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg u, by nlinarith⟩
              ⟨by positivity, by nlinarith⟩ hle
        by_cases hm' : u ∈ Icc (-(Real.pi * α)) (Real.pi * α)
        · simp [indicator_of_mem hu, indicator_of_mem hm', g, hiff.mpr hm']
        · simp [indicator_of_mem hu, indicator_of_notMem hm', g, mt hiff.mp hm']
      · have hnot : u ∉ Icc (-(Real.pi * α)) (Real.pi * α) := fun hm' => hu (hsub hm')
        simp [indicator_of_notMem hu, indicator_of_notMem hnot]
    rw [← integral_indicator measurableSet_Ico, heq, integral_indicator measurableSet_Icc,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by nlinarith),
      integral_cos, Real.sin_neg]
    ring
  classical
  have hS_meas : MeasurableSet (rotSet ϕ (symArcs α m)) := measurableSet_rotSet_symArcs hm hα0 hα1
  have hS_fin : volume (rotSet ϕ (symArcs α m)) ≠ ⊤ := by
    have hsub : rotSet ϕ (symArcs α m) ⊆ Ico (0 : ℝ) (2 * Real.pi) := fun _ h => h.1
    have hIco : volume (Ico (0 : ℝ) (2 * Real.pi)) ≠ ⊤ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hIco (measure_mono hsub)
  have hvol_eq : (volume (rotSet ϕ (symArcs α m))).toReal = 2 * Real.pi * α := by
    have h1 : (volume (rotSet ϕ (symArcs α m))).toReal =
        ∫ θ in Ico (0 : ℝ) (2 * Real.pi), h ((m : ℝ) * (θ - ϕ)) := by
      have hind : (rotSet ϕ (symArcs α m)).indicator (fun _ => (1 : ℝ)) =
          (Ico (0 : ℝ) (2 * Real.pi)).indicator (fun θ => h ((m : ℝ) * (θ - ϕ))) := by
        funext θ
        rw [indicator_apply, indicator_apply]
        by_cases hθ : θ ∈ Ico (0 : ℝ) (2 * Real.pi)
        · rw [if_pos hθ, hS_eq]
          simp [mem_inter_iff, hθ, h]
        · have hnot : θ ∉ rotSet ϕ (symArcs α m) := fun hx => hθ hx.1
          rw [if_neg hnot, if_neg hθ]
      change volume.real (rotSet ϕ (symArcs α m)) = _
      rw [← setIntegral_one_eq_measureReal, ← integral_indicator hS_meas, hind,
        integral_indicator measurableSet_Ico]
    rw [h1]
    have hper_eq := period_integral_eq hper_hm ϕ
    simpa [mul_sub] using hper_eq.trans ((hrescale_int h hper_h hfi_h).trans hI_h)
  refine ⟨?_, ?_⟩
  · rw [← ENNReal.ofReal_toReal hS_fin, hvol_eq]
  · have h1 : ∫ θ in rotSet ϕ (symArcs α m), Real.cos ((m : ℝ) * (θ - ϕ)) =
        ∫ θ in Ico (0 : ℝ) (2 * Real.pi), g ((m : ℝ) * (θ - ϕ)) := by
      have hind : (rotSet ϕ (symArcs α m)).indicator (fun θ => Real.cos ((m : ℝ) * (θ - ϕ))) =
          (Ico (0 : ℝ) (2 * Real.pi)).indicator (fun θ => g ((m : ℝ) * (θ - ϕ))) := by
        funext θ
        rw [indicator_apply, indicator_apply]
        by_cases hθ : θ ∈ Ico (0 : ℝ) (2 * Real.pi)
        · rw [if_pos hθ, hS_eq]
          simp [mem_inter_iff, hθ, g]
        · have hnot : θ ∉ rotSet ϕ (symArcs α m) := fun hx => hθ hx.1
          rw [if_neg hnot, if_neg hθ]
      rw [← integral_indicator hS_meas, hind, integral_indicator measurableSet_Ico]
    rw [h1]
    have hper_eq := period_integral_eq hper_gm ϕ
    simpa [mul_sub] using hper_eq.trans ((hrescale_int g hper_g hfi_g).trans hI_g)

theorem main_H1 : OMA.R_disk_minimization_conjecture_odd_stecklov_neumann_R1.H1 := by
  intro k hk _ α hα0 hα1 Γ hΓsub hΓmeas hΓvol
  let m : ℕ := k + 1
  have hm : 0 < m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hΓfin : volume Γ ≠ ⊤ := by rw [hΓvol]; exact ENNReal.ofReal_ne_top
  have hΓint_cos : IntegrableOn (fun θ => Real.cos ((m : ℝ) * θ)) Γ volume :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self).mono_set hΓsub
  have hΓint_sin : IntegrableOn (fun θ => Real.sin ((m : ℝ) * θ)) Γ volume :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self).mono_set hΓsub
  let A : ℝ := ∫ θ in Γ, Real.cos ((m : ℝ) * θ)
  let B : ℝ := ∫ θ in Γ, Real.sin ((m : ℝ) * θ)
  let z : ℂ := ⟨A, B⟩
  let M : ℝ := ‖z‖
  let ϕ0 : ℝ := Complex.arg z / (m : ℝ)
  have hf_eq : ∀ ϕ : ℝ,
      (∫ θ in Γ, Real.cos ((m : ℝ) * (θ - ϕ))) =
      A * Real.cos ((m : ℝ) * ϕ) + B * Real.sin ((m : ℝ) * ϕ) := by
    intro ϕ
    have htrig : ∀ θ : ℝ, Real.cos ((m : ℝ) * (θ - ϕ)) =
        Real.cos ((m : ℝ) * θ) * Real.cos ((m : ℝ) * ϕ) +
        Real.sin ((m : ℝ) * θ) * Real.sin ((m : ℝ) * ϕ) := fun θ => by
      rw [show (m : ℝ) * (θ - ϕ) = (m : ℝ) * θ - (m : ℝ) * ϕ by ring, Real.cos_sub]
    simp_rw [htrig]
    rw [integral_add (hΓint_cos.mul_const _) (hΓint_sin.mul_const _),
      integral_mul_const, integral_mul_const]
  have hf_le_M : ∀ ϕ : ℝ, (∫ θ in Γ, Real.cos ((m : ℝ) * (θ - ϕ))) ≤ M := by
    intro ϕ
    rw [hf_eq ϕ]
    have hsq : (A * Real.cos ((m : ℝ) * ϕ) + B * Real.sin ((m : ℝ) * ϕ)) ^ 2 ≤ M ^ 2 := by
      have hMsq : M ^ 2 = A ^ 2 + B ^ 2 := by
        dsimp only [M, z]; rw [Complex.sq_norm, Complex.normSq_mk]; ring
      have hcs := sq_nonneg (A * Real.sin ((m : ℝ) * ϕ) - B * Real.cos ((m : ℝ) * ϕ))
      have htrig := Real.cos_sq_add_sin_sq ((m : ℝ) * ϕ)
      nlinarith
    exact le_of_sq_le_sq hsq (norm_nonneg z)
  have hf_ϕ0 : (∫ θ in Γ, Real.cos ((m : ℝ) * (θ - ϕ0))) = M := by
    rw [hf_eq ϕ0]
    have hmϕ : (m : ℝ) * ϕ0 = Complex.arg z := by dsimp only [ϕ0]; field_simp
    rw [hmϕ]
    by_cases hz : z = 0
    · have hA0 : A = 0 := congrArg Complex.re hz
      have hB0 : B = 0 := congrArg Complex.im hz
      simp [M, hz, hA0, hB0]
    · have hM_ne : M ≠ 0 := norm_ne_zero_iff.mpr hz
      have hMsq : M ^ 2 = A ^ 2 + B ^ 2 := by
        dsimp only [M, z]; rw [Complex.sq_norm, Complex.normSq_mk]; ring
      rw [Complex.cos_arg hz, Complex.sin_arg]
      change A * (A / M) + B * (B / M) = M
      field_simp
      linarith
  -- Bathtub identity for any phase `ϕ`:
  have hbathtub : ∀ ϕ : ℝ,
      let S := rotSet ϕ (symArcs α m)
      let c := Real.cos (Real.pi * α)
      2 * Real.sin (Real.pi * α) - (∫ θ in Γ, Real.cos ((m : ℝ) * (θ - ϕ))) =
        (∫ θ in S \ Γ, (Real.cos ((m : ℝ) * (θ - ϕ)) - c)) +
        (∫ θ in Γ \ S, (c - Real.cos ((m : ℝ) * (θ - ϕ)))) := by
    intro ϕ S c
    have hSmeas : MeasurableSet S := measurableSet_rotSet_symArcs hm hα0 hα1
    obtain ⟨hSvol, hSint⟩ := rotSet_measure_and_integral (ϕ := ϕ) hm hα0 hα1
    have hSfin : volume S ≠ ⊤ := by rw [hSvol]; exact ENNReal.ofReal_ne_top
    have hSsub : S ⊆ Ico (0 : ℝ) (2 * Real.pi) := fun _ h => h.1
    have hvol_diff : volume (S \ Γ) = volume (Γ \ S) := by
      have h1 : volume S = volume (S ∩ Γ) + volume (S \ Γ) := by
        have hd : Disjoint (S ∩ Γ) (S \ Γ) := disjoint_sdiff_self_right.mono_left inter_subset_right
        rw [← measure_union hd (hSmeas.diff hΓmeas), inter_union_diff]
      have h2 : volume Γ = volume (S ∩ Γ) + volume (Γ \ S) := by
        have hd : Disjoint (Γ ∩ S) (Γ \ S) := disjoint_sdiff_self_right.mono_left inter_subset_right
        rw [inter_comm, ← measure_union hd (hΓmeas.diff hSmeas), inter_union_diff]
      have hne : volume (S ∩ Γ) ≠ ⊤ :=
        ne_top_of_le_ne_top hSfin (measure_mono inter_subset_left)
      have heq : volume (S ∩ Γ) + volume (S \ Γ) = volume (S ∩ Γ) + volume (Γ \ S) := by
        rw [← h1, ← h2, hSvol, hΓvol]
      exact (ENNReal.add_right_inj hne).mp heq
    have hci : IntegrableOn (fun θ => Real.cos ((m : ℝ) * (θ - ϕ))) (Ico (0 : ℝ) (2 * Real.pi)) volume :=
      (Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self
    have hS_split : (∫ θ in S, Real.cos ((m : ℝ) * (θ - ϕ))) =
        (∫ θ in S ∩ Γ, Real.cos ((m : ℝ) * (θ - ϕ))) +
        (∫ θ in S \ Γ, Real.cos ((m : ℝ) * (θ - ϕ))) := by
      have hd : Disjoint (S ∩ Γ) (S \ Γ) := disjoint_sdiff_self_right.mono_left inter_subset_right
      rw [← setIntegral_union hd (hSmeas.diff hΓmeas)
        (hci.mono_set (inter_subset_left.trans hSsub)) (hci.mono_set (sdiff_subset.trans hSsub)),
        inter_union_diff]
    have hΓ_split : (∫ θ in Γ, Real.cos ((m : ℝ) * (θ - ϕ))) =
        (∫ θ in S ∩ Γ, Real.cos ((m : ℝ) * (θ - ϕ))) +
        (∫ θ in Γ \ S, Real.cos ((m : ℝ) * (θ - ϕ))) := by
      have hd : Disjoint (Γ ∩ S) (Γ \ S) := disjoint_sdiff_self_right.mono_left inter_subset_right
      rw [inter_comm, ← setIntegral_union hd (hΓmeas.diff hSmeas)
        (hci.mono_set (inter_subset_left.trans hΓsub)) (hci.mono_set (sdiff_subset.trans hΓsub)),
        inter_union_diff]
    have hc_int_S : IntegrableOn (fun _ : ℝ => c) (S \ Γ) volume :=
      integrableOn_const (by exact ne_top_of_le_ne_top hSfin (measure_mono diff_subset))
    have hc_int_Γ : IntegrableOn (fun _ : ℝ => c) (Γ \ S) volume :=
      integrableOn_const (by exact ne_top_of_le_ne_top hΓfin (measure_mono diff_subset))
    have hsub1 : (∫ θ in S \ Γ, (Real.cos ((m : ℝ) * (θ - ϕ)) - c)) =
        (∫ θ in S \ Γ, Real.cos ((m : ℝ) * (θ - ϕ))) - (volume (S \ Γ)).toReal * c := by
      rw [integral_sub (hci.mono_set (diff_subset.trans hSsub)) hc_int_S,
        setIntegral_const, smul_eq_mul, Measure.real]
    have hsub2 : (∫ θ in Γ \ S, (c - Real.cos ((m : ℝ) * (θ - ϕ)))) =
        (volume (Γ \ S)).toReal * c - (∫ θ in Γ \ S, Real.cos ((m : ℝ) * (θ - ϕ))) := by
      rw [integral_sub hc_int_Γ (hci.mono_set (diff_subset.trans hΓsub)),
        setIntegral_const, smul_eq_mul, Measure.real]
    rw [hsub1, hsub2, hvol_diff, ← hSint, hS_split, hΓ_split]
    ring
  have hS_nn : ∀ ϕ : ℝ,
      0 ≤ (∫ θ in rotSet ϕ (symArcs α m) \ Γ, (Real.cos ((m : ℝ) * (θ - ϕ)) - Real.cos (Real.pi * α))) :=
    fun ϕ => setIntegral_nonneg (measurableSet_rotSet_symArcs hm hα0 hα1 |>.diff hΓmeas) fun θ hθ =>
      sub_nonneg.mpr ((mem_rotSet_symArcs_iff hm hα0 hα1).mp hθ.1).2
  have hΓ_nn : ∀ ϕ : ℝ,
      0 ≤ (∫ θ in Γ \ rotSet ϕ (symArcs α m), (Real.cos (Real.pi * α) - Real.cos ((m : ℝ) * (θ - ϕ)))) :=
    fun ϕ => setIntegral_nonneg (hΓmeas.diff (measurableSet_rotSet_symArcs hm hα0 hα1)) fun θ hθ => by
      have hnot : ¬ (Real.cos (Real.pi * α) ≤ Real.cos ((m : ℝ) * (θ - ϕ))) := fun hle =>
        hθ.2 ((mem_rotSet_symArcs_iff hm hα0 hα1).mpr ⟨hΓsub hθ.1, hle⟩)
      linarith
  let ε : ℝ := 2 * Real.sin (Real.pi * α) - M
  refine ⟨ε, ?_, ?_, ?_⟩
  · have hb := hbathtub ϕ0
    dsimp only at hb
    rw [hf_ϕ0] at hb
    linarith [hS_nn ϕ0, hΓ_nn ϕ0]
  · intro ϕ
    dsimp only [ε]
    linarith [hf_le_M ϕ]
  · intro hε0
    refine ⟨ϕ0, ?_⟩
    let S0 := rotSet ϕ0 (symArcs α m)
    let c := Real.cos (Real.pi * α)
    have hS0meas : MeasurableSet S0 := measurableSet_rotSet_symArcs hm hα0 hα1
    have hS0sub : S0 ⊆ Ico (0 : ℝ) (2 * Real.pi) := fun _ h => h.1
    have hci : IntegrableOn (fun θ => Real.cos ((m : ℝ) * (θ - ϕ0))) (Ico (0 : ℝ) (2 * Real.pi)) volume :=
      (Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self
    have hb := hbathtub ϕ0
    dsimp only at hb
    rw [hf_ϕ0] at hb
    have hzero_sum :
        (∫ θ in S0 \ Γ, (Real.cos ((m : ℝ) * (θ - ϕ0)) - c)) +
        (∫ θ in Γ \ S0, (c - Real.cos ((m : ℝ) * (θ - ϕ0)))) = 0 := by
      dsimp only [ε] at hε0; linarith
    have hS0_zero : (∫ θ in S0 \ Γ, (Real.cos ((m : ℝ) * (θ - ϕ0)) - c)) = 0 := by
      linarith [hS_nn ϕ0, hΓ_nn ϕ0]
    have hΓ0_zero : (∫ θ in Γ \ S0, (c - Real.cos ((m : ℝ) * (θ - ϕ0)))) = 0 := by
      linarith [hS_nn ϕ0, hΓ_nn ϕ0]
    have hc_int_Γ : IntegrableOn (fun _ : ℝ => c) (Γ \ S0) volume :=
      integrableOn_const (ne_top_of_le_ne_top (by rw [hΓvol]; exact ENNReal.ofReal_ne_top)
        (measure_mono diff_subset))
    have hc_int_S : IntegrableOn (fun _ : ℝ => c) (S0 \ Γ) volume :=
      integrableOn_const (ne_top_of_le_ne_top (by rw [(rotSet_measure_and_integral (ϕ := ϕ0) hm hα0 hα1).1]; exact ENNReal.ofReal_ne_top)
        (measure_mono diff_subset))
    have hdiff_Γ_int : IntegrableOn (fun θ => c - Real.cos ((m : ℝ) * (θ - ϕ0))) (Γ \ S0) volume :=
      hc_int_Γ.sub (hci.mono_set (diff_subset.trans hΓsub))
    have hdiff_S_int : IntegrableOn (fun θ => Real.cos ((m : ℝ) * (θ - ϕ0)) - c) (S0 \ Γ) volume :=
      (hci.mono_set (diff_subset.trans hS0sub)).sub hc_int_S
    have hΓ_ae : (fun θ => c - Real.cos ((m : ℝ) * (θ - ϕ0))) =ᵐ[volume.restrict (Γ \ S0)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (ae_restrict_of_forall_mem (hΓmeas.diff hS0meas) fun θ hθ => by
          have hnot : ¬ (c ≤ Real.cos ((m : ℝ) * (θ - ϕ0))) := fun hle =>
            hθ.2 ((mem_rotSet_symArcs_iff hm hα0 hα1).mpr ⟨hΓsub hθ.1, hle⟩)
          change 0 ≤ c - Real.cos ((m : ℝ) * (θ - ϕ0))
          linarith)
        hdiff_Γ_int).mp hΓ0_zero
    have hS_ae : (fun θ => Real.cos ((m : ℝ) * (θ - ϕ0)) - c) =ᵐ[volume.restrict (S0 \ Γ)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (ae_restrict_of_forall_mem (hS0meas.diff hΓmeas) fun θ hθ =>
          sub_nonneg.mpr ((mem_rotSet_symArcs_iff hm hα0 hα1).mp hθ.1).2)
        hdiff_S_int).mp hS0_zero
    refine ⟨?_, ?_⟩
    · rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply'] at hΓ_ae
      · have hsub : Γ \ S0 ⊆ {θ | ¬(c - Real.cos ((m : ℝ) * (θ - ϕ0)) = 0)} ∩ (Γ \ S0) :=
          fun θ hθ => ⟨by
            have hnot : ¬ (c ≤ Real.cos ((m : ℝ) * (θ - ϕ0))) := fun hle =>
              hθ.2 ((mem_rotSet_symArcs_iff hm hα0 hα1).mpr ⟨hΓsub hθ.1, hle⟩)
            exact ne_of_gt (sub_pos.mpr (not_le.mp hnot)), hθ⟩
        exact measure_mono_null hsub hΓ_ae
      · exact hΓmeas.diff hS0meas
    · rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply'] at hS_ae
      · have hsub : S0 \ Γ ⊆
            ({θ | ¬(Real.cos ((m : ℝ) * (θ - ϕ0)) - c = 0)} ∩ (S0 \ Γ)) ∪
            {θ ∈ Ico (0 : ℝ) (2 * Real.pi) | Real.cos ((m : ℝ) * (θ - ϕ0)) = c} :=
          fun θ hθ => by
            by_cases heq : Real.cos ((m : ℝ) * (θ - ϕ0)) = c
            · exact Or.inr ⟨hS0sub hθ.1, heq⟩
            · exact Or.inl ⟨sub_ne_zero.mpr heq, hθ⟩
        exact measure_mono_null hsub
          (measure_union_null hS_ae (measure_level_set_eq_zero hm hα0 hα1))
      · exact hS0meas.diff hΓmeas

end OMA.Proof_disk_minimization_conjecture_odd_stecklov_neumann_R1_H1

theorem OMA.solution : OMA.R_disk_minimization_conjecture_odd_stecklov_neumann_R1.H1 :=
  OMA.Proof_disk_minimization_conjecture_odd_stecklov_neumann_R1_H1.main_H1
