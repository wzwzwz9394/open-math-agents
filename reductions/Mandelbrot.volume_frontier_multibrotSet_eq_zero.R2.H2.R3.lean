import OMAReductions.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R2
import Mathlib

/-!
# Non-recurrent parameters and rescaled critical orbits

Separate growth along the critical value, transversality in the parameter,
and boundedness of the rescaled orbit maps. A large first derivative forces
an escape point on a small circle. A uniform bound on the first derivative near that
point then yields a disk of escaping parameters. Its relative radius may depend on
the parameter. Off-center differentiation rules out such disks at almost
every point of the frontier.
-/

namespace OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R2_H2_R3

open MeasureTheory Metric Set Filter Topology Mandelbrot

private lemma orbit_diff (n k : ℕ) :
    Differentiable ℂ (fun a : ℂ => (fun z : ℂ => z ^ n + a)^[k] 0) := by
  induction k with
  | zero => exact differentiable_const _
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact (ih.pow n).add differentiable_id

private lemma frontier_bound {n : ℕ} (hn : 2 ≤ n) {a : ℂ}
    (ha : a ∈ frontier (multibrotSet n)) (k : ℕ) :
    ‖(fun z : ℂ => z ^ n + a)^[k] 0‖ ≤ 2 := by
  have h : multibrotSet n ⊆ {w : ℂ | ‖(fun z : ℂ => z ^ n + w)^[k] 0‖ ≤ 2} := by
    rw [multibrotSet_eq hn]
    intro w hw
    have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have he : ((n : ℝ) - 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    exact (hw k).trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      he).trans_eq (Real.rpow_one _))
  exact closure_minimal h (isClosed_le (orbit_diff n k).continuous.norm continuous_const)
    (frontier_subset_closure ha)

/-- A local bound on a disk of radius four times the test radius
gives a quantitative hole in the sublevel set. -/
private lemma hole {f : ℂ → ℂ} {x : ℂ} {r C : ℝ} (hf : Differentiable ℂ f)
    (hr : 0 < r) (hC : 1 ≤ C) (hd : 3 < ‖deriv f x‖ * r)
    (hb : ∀ a ∈ closedBall x (4 * r), ‖f a‖ ≤ C) :
    ∃ w : ℂ, dist w x = r ∧ ∀ a ∈ closedBall w (r / C), 2 < ‖f a‖ := by
  have hex : ∃ w ∈ sphere x r, 3 < ‖f w‖ := by
    by_contra! h
    exact hd.not_ge ((le_div_iff₀ hr).mp
      (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hf.diffContOnCl h))
  obtain ⟨w, hw, hwf⟩ := hex
  rw [mem_sphere] at hw
  refine ⟨w, hw, ?_⟩
  have hp : 0 < C := by linarith
  have hsub : r / C ≤ r := div_le_self hr.le hC
  have hder : ∀ y ∈ closedBall w (r / C), ‖deriv f y‖ ≤ C / r := by
    intro y hy
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hf.diffContOnCl
    intro u hu
    apply hb
    rw [mem_closedBall] at hy ⊢
    rw [mem_sphere] at hu
    linarith [dist_triangle u y x, dist_triangle y w x]
  intro a ha
  have he := (convex_closedBall w (r / C)).norm_image_sub_le_of_norm_deriv_le
    (fun y _ => hf y) hder (mem_closedBall_self (by positivity)) ha
  have hle : ‖f a - f w‖ ≤ 1 := by
    refine he.trans ?_
    rw [← dist_eq_norm]
    calc
      _ ≤ C / r * (r / C) := mul_le_mul_of_nonneg_left (mem_closedBall.mp ha) (by positivity)
      _ = 1 := by field_simp
  linarith [norm_sub_norm_le (f w) (f a), norm_sub_rev (f w) (f a)]

/-- Simultaneous differentiation for integer enlargement factors suffices
even when the enlargement factor is chosen after the point. -/
private lemma no_holes (S : Set ℂ) (hs : MeasurableSet S) :
    ∀ᵐ x : ℂ ∂volume, x ∈ S →
      ∀ (C : ℝ), 1 ≤ C → ∀ (w : ℕ → ℂ) (r : ℕ → ℝ),
        Tendsto r atTop (𝓝 0) → (∀ j, 0 < r j) → (∀ j, dist (w j) x = r j) →
        ∃ j, (S ∩ closedBall (w j) (r j / C)).Nonempty := by
  rw [← ae_restrict_iff' hs]
  have h : ∀ᵐ x : ℂ ∂volume.restrict S, ∀ m : ℕ, ∀ (w : ℕ → ℂ) (δ : ℕ → ℝ),
      Tendsto δ atTop (𝓝[>] 0) → (∀ᶠ j in atTop, x ∈ closedBall (w j) (m * δ j)) →
      Tendsto (fun j => volume (S ∩ closedBall (w j) (δ j)) /
        volume (closedBall (w j) (δ j))) atTop (𝓝 1) := by
    apply ae_all_iff.mpr
    intro m
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div
      (volume : Measure ℂ) S (m : ℝ)] with x hx
    exact fun w δ ht hb => hx w δ ht hb
  filter_upwards [h] with x hx
  intro C hC w r hr hp hw
  have hc : 0 < C := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt C
  have ht : Tendsto (fun j => r j / C) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hr.div_const C, ?_⟩
    exact Eventually.of_forall fun j => div_pos (hp j) hc
  have hb : ∀ᶠ j in atTop, x ∈ closedBall (w j) ((m : ℝ) * (r j / C)) := by
    refine Eventually.of_forall fun j => ?_
    rw [mem_closedBall, dist_comm, hw]
    exact (mul_div_cancel₀ (r j) hc.ne').symm.le.trans
      (mul_le_mul_of_nonneg_right hm.le (div_pos (hp j) hc).le)
  obtain ⟨j, hj⟩ := ((hx m w _ ht hb).eventually_ne one_ne_zero).exists
  refine ⟨j, Set.nonempty_iff_ne_empty.mpr ?_⟩
  intro he
  exact hj (by simp [he])

/-- Growth along the critical value, allowing countably many exceptions. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ E : Set ℂ, E.Countable ∧
    ∀ c ∈ frontier (multibrotSet n), c ∉ E →
      (∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ k ≥ N, ε ≤ ‖(fun z : ℂ => z ^ n + c)^[k] 0‖) →
      Tendsto (fun k : ℕ => ‖deriv ((fun z : ℂ => z ^ n + c)^[k]) c‖) atTop atTop

/-- The parameter derivative eventually dominates a positive multiple of
the derivative in the dynamical plane. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ c ∈ frontier (multibrotSet n),
    (∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ k ≥ N, ε ≤ ‖(fun z : ℂ => z ^ n + c)^[k] 0‖) →
    let D := fun k : ℕ => ‖deriv ((fun z : ℂ => z ^ n + c)^[k]) c‖
    Tendsto D atTop atTop →
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ k in atTop,
      b * D k ≤ ‖deriv (fun a : ℂ => (fun z : ℂ => z ^ n + a)^[k + 1] 0) c‖

/-- For each fixed rescaled radius, bounded images along a subsequence suffice. -/
def H3 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ c ∈ frontier (multibrotSet n),
    (∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ k ≥ N, ε ≤ ‖(fun z : ℂ => z ^ n + c)^[k] 0‖) →
    let D := fun k : ℕ => ‖deriv ((fun z : ℂ => z ^ n + c)^[k]) c‖
    Tendsto D atTop atTop →
    ∀ R : ℝ, 0 < R → ∃ C : ℝ, 1 ≤ C ∧ ∃ᶠ k in atTop,
      ∀ a ∈ closedBall c (R / D k), ‖(fun z : ℂ => z ^ n + a)^[k + 1] 0‖ ≤ C

theorem main : H1 → H2 → H3 → OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R2.H2 := by
  intro growth transverse rescale n hn
  obtain ⟨E, hE, hg⟩ := growth n hn
  have hne : ∀ᵐ c : ℂ ∂volume, c ∉ E := by
    exact measure_eq_zero_iff_ae_notMem.mp (hE.measure_zero volume)
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hne, no_holes (frontier (multibrotSet n)) isClosed_frontier.measurableSet]
    with c hc hdens
  rintro ⟨hf, hnr⟩
  push Not at hnr
  let D := fun k : ℕ => ‖deriv ((fun z : ℂ => z ^ n + c)^[k]) c‖
  have hD : Tendsto D atTop atTop := hg c hf hc hnr
  obtain ⟨b, hb, htrans⟩ := transverse n hn c hf hnr hD
  obtain ⟨C, hC, hfreq⟩ := rescale n hn c hf hnr hD (4 * (4 / b)) (by positivity)
  let r := fun k => (4 / b) / D k
  have ho : ∀ j : ℕ, ∃ k ≥ j, 0 < r k ∧ ∃ w : ℂ, dist w c = r k ∧
      ∀ a ∈ closedBall w (r k / C), 2 < ‖(fun z : ℂ => z ^ n + a)^[k + 1] 0‖ := by
    intro j
    obtain ⟨k, hbound, htr, hpos, hj⟩ := (hfreq.and_eventually
      (htrans.and ((hD.eventually (eventually_gt_atTop 0)).and (eventually_ge_atTop j)))).exists
    have hr : 0 < r k := div_pos (by positivity) hpos
    refine ⟨k, hj, hr, hole (orbit_diff n (k + 1)) hr hC ?_ ?_⟩
    · have he : b * D k * r k = 4 := by
        dsimp only [r]
        field_simp
      exact (show 3 < b * D k * r k by linarith only [he]).trans_le
        (mul_le_mul_of_nonneg_right htr hr.le)
    · rw [show 4 * r k = 4 * (4 / b) / D k by simp only [r, mul_div_assoc]]
      exact hbound
  choose k hk hp w hw hesc using ho
  have ht : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  have hr : Tendsto (fun j => r (k j)) atTop (𝓝 0) :=
    (hD.comp ht).const_div_atTop (4 / b)
  obtain ⟨j, a, ha, hball⟩ := hdens hf C hC w _ hr hp hw
  exact (hesc j a hball).not_ge (frontier_bound hn ha (k j + 1))

end OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R2_H2_R3

