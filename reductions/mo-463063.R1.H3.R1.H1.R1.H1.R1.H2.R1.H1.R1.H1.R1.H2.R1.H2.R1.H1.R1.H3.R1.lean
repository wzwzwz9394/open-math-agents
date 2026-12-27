import OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# Collision corrections of the hard-disk gas as a sum over disk-disk contacts

Credit: @bigdegenenergy

The target compares the particle correction `mode - particleFree` with the collision term of
the mild Boltzmann equation. We put both sides in weak form.
- Particles. For the tuned frequency `frequency k / (1 - ε)`, the sine mode is even about the
  walls that the centers can reach, `|x 0| = 1 - ε`. Hence a wall contact does not change the
  mode of the free-flight prediction. A telescoping sum over the contacts of a trajectory
  leaves the disk-disk contacts only (`pairJumps_of_reaches`). The change of frequency costs
  `O(ε T)`, which tends to zero up to the time `horizon n`.
- Kinetic equation. `H2` moves the test function through the collision operator.

`H1` compares the two weak forms. It is the propagation of chaos for colliding pairs and it
stays open: a kinetic limit up to a slowly growing time in a box with specular walls.
`H2` is an identity for the collision integral, with no particles and no limit.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1

open OMA.S_mo_463063
open Set MeasureTheory ProbabilityTheory
open scoped Interval InnerProductSpace

open private phase box canonical averageMode frequency horizon canonicalFinite averageIntegrable
  time_rate normalize_isFiniteMeasure from
  OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
open private grid microscopic_modulus mean_speed normalize_mass from
  OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
open private IsKinetic dir from
  OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
open private Endpoint mode continuousOn_of_ordered_modulus from
  OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
open private particleFree collisionMode from
  OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The frequency for which the sine mode is even about the reachable walls. -/
private noncomputable def tuned (k : ℕ) (ε : ℝ) : ℝ := frequency k / (1 - ε)

open Classical in
/-- `J` is the sum, over the disk-disk contacts of a trajectory from `(x, v)` to `y`, of the
change of the averaged mode of the position that free flight predicts for the time `T`. -/
private def PairJumps {m : ℕ} (R : Fin 2 → ℝ) (ε a T : ℝ) (x v y : Config m) (J : ℝ) : Prop :=
  ∃ (l : ℕ) (t : Fin (l + 2) → ℝ) (q : Fin (l + 2) → Config m) (w : Fin (l + 1) → Config m),
    (StrictMono t ∧ t 0 = 0 ∧ t (Fin.last (l + 1)) = T ∧
      q 0 = x ∧ q (Fin.last (l + 1)) = y ∧ w 0 = v ∧
      (∀ k : Fin (l + 1),
        q k.succ = q k.castSucc + (t k.succ - t k.castSucc) • w k ∧
          ∀ s ∈ Icc (t k.castSucc) (t k.succ),
            Admissible R ε (q k.castSucc + (s - t k.castSucc) • w k)) ∧
      ∀ k : Fin l, ∃ u : Config m,
        IsContactNormal R ε (q k.castSucc.succ) u ∧
        ⟪w k.castSucc, u⟫_ℝ ≠ 0 ∧
        (∀ u', IsContactNormal R ε (q k.castSucc.succ) u' → ∃ c : ℝ, u' = c • u) ∧
        w k.succ = w k.castSucc - (2 * ⟪w k.castSucc, u⟫_ℝ / ‖u‖ ^ 2) • u) ∧
    J = ∑ k : Fin l,
      if ∃ i j : Fin m, i ≠ j ∧ separationSq (q k.castSucc.succ) i j = ε ^ 2 then
        averageMode a (q k.castSucc.succ + (T - t k.castSucc.succ) • w k.succ) -
          averageMode a (q k.castSucc.succ + (T - t k.castSucc.succ) • w k.castSucc)
      else 0

/-- The accumulated collision term with the free-flight test function on the density side. -/
private noncomputable def weakMode (r c : ℝ) (k : ℕ) (F : ℝ → Plane → Plane → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, ∫ x in {x : Plane | |x 0| ≤ 1 ∧ |x 1| ≤ r}, ∫ v : Plane, ∫ w : Plane,
    ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
      c * (max ⟪v - w, dir θ⟫_ℝ 0 * (F s x v * F s x w)) *
        (Real.sin (frequency k * (x 0 + (t - s) * (v - ⟪v - w, dir θ⟫_ℝ • dir θ) 0)) -
          Real.sin (frequency k * (x 0 + (t - s) * v 0)))

private lemma fin_telescope {l : ℕ} (g : Fin (l + 1) → ℝ) :
    ∑ k : Fin l, (g k.succ - g k.castSucc) = g (Fin.last l) - g 0 := by
  have h₁ := Fin.sum_univ_succ g
  have h₂ := Fin.sum_univ_castSucc g
  rw [Finset.sum_sub_distrib]
  linarith

private lemma sin_wall {A B : ℝ} (hA : Real.cos A = 0) : Real.sin (A - B) = Real.sin (A + B) := by
  rw [Real.sin_sub, Real.sin_add, hA]
  ring

/-- A wall contact does not change the tuned mode of the free-flight prediction. -/
private lemma wall_jump {m : ℕ} {r ε τ : ℝ} (hε : ε < 1) (k : ℕ) {q w w' u : Config m}
    {i : Fin m} {d : Fin 2} (hq : |q (i, d)| = box r d - ε)
    (hu : ∀ p : Fin m × Fin 2, u p = if p = (i, d) then 1 else 0)
    (hw : w' = w - (2 * ⟪w, u⟫_ℝ / ‖u‖ ^ 2) • u) :
    averageMode (tuned k ε) (q + τ • w') = averageMode (tuned k ε) (q + τ • w) := by
  have hus : u = EuclideanSpace.single (i, d) (1 : ℝ) := by
    ext p
    rw [hu p]
    simp
  have hin : ⟪w, u⟫_ℝ = w (i, d) := by
    rw [hus]
    simp [EuclideanSpace.inner_single_right]
  have hnorm : ‖u‖ = 1 := by
    rw [hus]
    simp
  have hw₁ : ∀ p : Fin m × Fin 2, w' p = if p = (i, d) then -w p else w p := by
    intro p
    rw [hw, hin, hnorm]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hu p]
    split_ifs with hp
    · rw [hp]; ring
    · ring
  unfold averageMode
  congr 1
  refine Finset.sum_congr rfl fun i' _ => ?_
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hw₁]
  split_ifs with hp
  · have hd : d = 0 := (Prod.mk.inj hp).2.symm
    have hi : i' = i := (Prod.mk.inj hp).1
    subst hd
    subst hi
    have hcos : Real.cos (tuned k ε * q (i', 0)) = 0 := by
      have hne : (1 : ℝ) - ε ≠ 0 := by linarith
      have hq' : |q (i', 0)| = 1 - ε := by simpa [box] using hq
      have hbase : Real.cos (tuned k ε * (1 - ε)) = 0 := by
        rw [tuned, div_mul_cancel₀ _ hne]
        refine Real.cos_eq_zero_iff.mpr ⟨(k : ℤ), ?_⟩
        unfold frequency
        push_cast
        ring
      rcases abs_choice (q (i', 0)) with h | h
      · rw [h] at hq'
        rw [hq', hbase]
      · rw [h] at hq'
        rw [show q (i', 0) = -(1 - ε) by linarith, mul_neg, Real.cos_neg, hbase]
    have h := sin_wall (B := tuned k ε * (τ * w (i', 0))) hcos
    rw [show tuned k ε * (q (i', 0) + τ * -w (i', 0)) =
        tuned k ε * q (i', 0) - tuned k ε * (τ * w (i', 0)) by ring, h]
    congr 1
    ring
  · rfl

/-- The exact collision identity: only disk-disk contacts contribute. -/
private lemma pairJumps_of_reaches {m : ℕ} {r ε T : ℝ} (hε : ε < 1) (k : ℕ)
    {x v y : Config m} (h : Reaches (box r) ε T x v y) :
    PairJumps (box r) ε (tuned k ε) T x v y
      (averageMode (tuned k ε) y - averageMode (tuned k ε) (x + T • v)) := by
  classical
  obtain ⟨l, t, q, w, hmono, ht0, htT, hq0, hqy, hw0, hseg, hcol⟩ := h
  refine ⟨l, t, q, w, ⟨hmono, ht0, htT, hq0, hqy, hw0, hseg, hcol⟩, ?_⟩
  let g : Fin (l + 1) → ℝ := fun e =>
    averageMode (tuned k ε) (q e.castSucc + (T - t e.castSucc) • w e)
  have hg : ∀ e : Fin (l + 1),
      g e = averageMode (tuned k ε) (q e.succ + (T - t e.succ) • w e) := by
    intro e
    dsimp only [g]
    congr 1
    rw [(hseg e).1]
    module
  have h0 : g 0 = averageMode (tuned k ε) (x + T • v) := by
    dsimp only [g]
    rw [Fin.castSucc_zero, hq0, ht0, hw0, sub_zero]
  have hlast : g (Fin.last l) = averageMode (tuned k ε) y := by
    rw [hg, Fin.succ_last, hqy, htT, sub_self, zero_smul, add_zero]
  rw [← h0, ← hlast, ← fin_telescope g]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hjump : g e.succ - g e.castSucc =
      averageMode (tuned k ε) (q e.castSucc.succ + (T - t e.castSucc.succ) • w e.succ) -
        averageMode (tuned k ε)
          (q e.castSucc.succ + (T - t e.castSucc.succ) • w e.castSucc) := by
    rw [hg e.castSucc]
    rfl
  rw [hjump]
  split_ifs with hpair
  · rfl
  · obtain ⟨u, hu, -, -, hrefl⟩ := hcol e
    rcases hu with ⟨i, d, hwall, hu⟩ | ⟨i, j, hij, hs, -⟩
    · rw [wall_jump hε k hwall hu hrefl, sub_self]
    · exact absurd ⟨i, j, hij, hs⟩ hpair

/-- Cost of a change of frequency along a free flight that starts in the box. -/
private lemma retune {m : ℕ} (hm : 0 < m) (a b s : ℝ) {x v : Config m}
    (hx : ∀ i, |x (i, 0)| ≤ 1) :
    |averageMode a (x + s • v) - averageMode b (x + s • v)| ≤
      |a - b| * (1 + |s| * (‖v‖ / Real.sqrt (m : ℝ))) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsqrt : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm'
  have hsum : ∑ i : Fin m, |v (i, 0)| ≤ Real.sqrt (m : ℝ) * ‖v‖ := by
    have hc := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin m => (1 : ℝ))
      (fun i => |v (i, 0)|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_abs] at hc
    refine hc.trans (mul_le_mul_of_nonneg_left ?_ hsqrt.le)
    have hsq : ∑ i : Fin m, (v (i, 0)) ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun i _ => ?_
      simpa only [Real.norm_eq_abs, sq_abs] using
        (Finset.single_le_sum (f := fun d : Fin 2 => ‖v (i, d)‖ ^ 2)
          (fun d _ => sq_nonneg _) (Finset.mem_univ (0 : Fin 2)))
    simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq
  have hterm : ∀ i : Fin m,
      |Real.sin (a * (x + s • v) (i, 0)) - Real.sin (b * (x + s • v) (i, 0))| ≤
        |a - b| * (1 + |s| * |v (i, 0)|) := by
    intro i
    refine (Real.abs_sin_sub_sin_le _ _).trans ?_
    rw [← sub_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    exact add_le_add (hx i) le_rfl
  unfold averageMode
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_nonneg hm'.le, div_le_iff₀ hm']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hterm i).trans ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have h := mul_le_mul_of_nonneg_left hsum (abs_nonneg s)
  have heq : (1 + |s| * (‖v‖ / Real.sqrt (m : ℝ))) * (m : ℝ) =
      m + |s| * (Real.sqrt (m : ℝ) * ‖v‖) := by
    have hss := Real.mul_self_sqrt hm'.le
    have hq : ‖v‖ / Real.sqrt (m : ℝ) * (m : ℝ) = Real.sqrt (m : ℝ) * ‖v‖ := by
      rw [div_mul_eq_mul_div, div_eq_iff hsqrt.ne']
      linear_combination (-‖v‖) * hss
    linear_combination |s| * hq
  rw [heq]
  linarith

private lemma canonical_mass (m : ℕ) (R : Fin 2 → ℝ) (ε : ℝ) :
    (canonical m R ε).real univ ≤ 1 := by
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  rw [ENNReal.ofReal_one]
  unfold canonical
  haveI := normalize_isFiniteMeasure
    (volume.restrict {x : Config m | Admissible R ε x ∧ ∀ i, x (i, 0) ≤ -ε})
  have hgauss : (stdGaussian (Config m)) univ = 1 := measure_univ
  rw [← univ_prod_univ, Measure.prod_prod, hgauss, mul_one]
  exact normalize_mass _

private lemma free_continuous (R : Fin 2 → ℝ) (ε a : ℝ) (m : ℕ) (hm : 0 < m) :
    Continuous fun t : ℝ => ∫ z : phase m, averageMode a (z.1 + t • z.2) ∂(canonical m R ε) := by
  have := canonicalFinite m R ε
  apply continuous_of_dominated (bound := fun _ : phase m => (1 : ℝ))
  · intro t
    exact (averageIntegrable (μ := canonical m R ε)
      (f := fun z => z.1 + t • z.2) (by fun_prop) a).aestronglyMeasurable
  · intro t
    filter_upwards [] with z
    rw [Real.norm_eq_abs]
    unfold averageMode
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
    apply (div_le_iff₀ (Nat.cast_pos.mpr hm)).mpr
    rw [one_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (by
      simpa using Finset.sum_le_sum (s := Finset.univ)
        (fun i _ => Real.abs_sin_le_one (a * (z.1 + t • z.2) (i, 0))))
  · exact integrable_const _
  · filter_upwards [] with z
    unfold averageMode
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fun_prop

private lemma mode_continuousOn {m : ℕ} {R : Fin 2 → ℝ} {ε a S T : ℝ} (hm : 0 < m) (ha : 0 < a)
    (hS : 0 < S) {f : ℝ → ℝ}
    (hf : ∀ t ∈ Icc S T, ∃ Φ : phase m → Config m, Measurable Φ ∧
      (∀ᵐ z ∂(canonical m R ε), Reaches R ε t z.1 z.2 (Φ z)) ∧
      f t = ∫ z, averageMode a (Φ z) ∂(canonical m R ε)) :
    ContinuousOn f (Icc S T) := by
  apply continuousOn_of_ordered_modulus
  intro e he
  have hL : 0 < a * (3 / 2) := by positivity
  refine ⟨e / (a * (3 / 2)), div_pos he hL, ?_⟩
  intro s hs t ht hst hdist
  obtain ⟨Φ, hΦm, hΦ, hΦeq⟩ := hf t ht
  obtain ⟨Ψ, hΨm, hΨ, hΨeq⟩ := hf s hs
  rw [hΦeq, hΨeq]
  have h := microscopic_modulus hm ha.le (hS.trans_le hs.1) hst hΦm hΨm hΦ hΨ
  have he' := (lt_div_iff₀ hL).mp hdist
  exact h.trans (by linarith only [he'])

/-- The tuned mode of the endpoint and of free flight are close to the original ones. -/
private lemma retune_expectation {m : ℕ} {r ε a b t : ℝ} (hm : 0 < m) (hε : 0 ≤ ε) (ht : 0 ≤ t)
    {Φ : phase m → Config m} (hΦm : Measurable Φ)
    (hΦ : ∀ᵐ z ∂(canonical m (box r) ε), Reaches (box r) ε t z.1 z.2 (Φ z)) :
    |((∫ z, averageMode a (Φ z) ∂(canonical m (box r) ε)) -
        ∫ z : phase m, averageMode a (z.1 + t • z.2) ∂(canonical m (box r) ε)) -
      ∫ z : phase m, (averageMode b (Φ z) - averageMode b (z.1 + t • z.2))
        ∂(canonical m (box r) ε)| ≤ |a - b| * (2 + t * (3 / 2)) := by
  let μ := canonical m (box r) ε
  have := canonicalFinite m (box r) ε
  have hs := mean_speed hm (box r) ε
  have hfree : Measurable fun z : phase m => z.1 + t • z.2 := by fun_prop
  have hi₁ := averageIntegrable (μ := μ) hΦm a
  have hi₂ := averageIntegrable (μ := μ) hfree a
  have hi₃ := averageIntegrable (μ := μ) hΦm b
  have hi₄ := averageIntegrable (μ := μ) hfree b
  have hadm : ∀ {x : Config m}, Admissible (box r) ε x → ∀ i, |x (i, 0)| ≤ 1 := by
    intro x hx i
    have h := hx.1 i 0
    have hb : box r 0 = 1 := by simp [box]
    rw [hb] at h
    linarith
  have hp : ∀ᵐ z ∂μ, ‖(averageMode a (Φ z) - averageMode a (z.1 + t • z.2)) -
      (averageMode b (Φ z) - averageMode b (z.1 + t • z.2))‖ ≤
      |a - b| * (2 + t * (‖z.2‖ / Real.sqrt (m : ℝ))) := by
    filter_upwards [hΦ] with z hz
    obtain ⟨l, τ, q, w, hmono, hτ0, hτT, hq0, hqy, hw0, hseg, -⟩ := hz
    have hx : Admissible (box r) ε z.1 := by
      have h := (hseg 0).2 (τ (0 : Fin (l + 1)).castSucc)
        ⟨le_rfl, (hmono (Fin.castSucc_lt_succ)).le⟩
      rwa [sub_self, zero_smul, add_zero, Fin.castSucc_zero, hq0] at h
    have hy : Admissible (box r) ε (Φ z) := by
      have h := (hseg (Fin.last l)).2 (τ (Fin.last l).succ)
        ⟨(hmono (Fin.castSucc_lt_succ)).le, le_rfl⟩
      rwa [← (hseg (Fin.last l)).1, Fin.succ_last, hqy] at h
    have h₁ := retune hm a b 0 (v := z.2) (hadm hy)
    rw [zero_smul, add_zero, abs_zero, zero_mul, add_zero, mul_one] at h₁
    have h₂ := retune hm a b t (v := z.2) (hadm hx)
    rw [abs_of_nonneg ht] at h₂
    rw [Real.norm_eq_abs, show (averageMode a (Φ z) - averageMode a (z.1 + t • z.2)) -
      (averageMode b (Φ z) - averageMode b (z.1 + t • z.2)) =
      (averageMode a (Φ z) - averageMode b (Φ z)) -
        (averageMode a (z.1 + t • z.2) - averageMode b (z.1 + t • z.2)) by ring]
    exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  have hjoin : ((∫ z, averageMode a (Φ z) ∂μ) - ∫ z, averageMode a (z.1 + t • z.2) ∂μ) -
      ∫ z, (averageMode b (Φ z) - averageMode b (z.1 + t • z.2)) ∂μ =
      ∫ z, ((averageMode a (Φ z) - averageMode a (z.1 + t • z.2)) -
        (averageMode b (Φ z) - averageMode b (z.1 + t • z.2))) ∂μ := by
    rw [← integral_sub hi₁ hi₂]
    exact (integral_sub (hi₁.sub hi₂) (hi₃.sub hi₄)).symm
  change |((∫ z, averageMode a (Φ z) ∂μ) - ∫ z, averageMode a (z.1 + t • z.2) ∂μ) -
      ∫ z, (averageMode b (Φ z) - averageMode b (z.1 + t • z.2)) ∂μ| ≤ _
  rw [hjoin, ← Real.norm_eq_abs]
  have hdom : Integrable
      (fun z : phase m => |a - b| * (2 + t * (‖z.2‖ / Real.sqrt (m : ℝ)))) μ :=
    ((integrable_const (2 : ℝ)).add (hs.1.const_mul t)).const_mul |a - b|
  refine (norm_integral_le_of_norm_le hdom hp).trans ?_
  rw [integral_const_mul, integral_add (integrable_const _) (hs.1.const_mul t),
    integral_const_mul, integral_const, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ (mul_le_mul_of_nonneg_left hs.2 ht))
    (abs_nonneg _)
  linarith [canonical_mass m (box r) ε]

/-- Chaos for colliding pairs: the expected sum of the jumps at disk-disk contacts is close,
on average over the observation window, to the weak collision term of the kinetic density. -/
def H1 : Prop :=
  ∀ (r cMin cMax : ℝ), 0 < r → 0 < cMin → cMin ≤ cMax →
    ∀ (k d : ℕ) (η A β ℓ : ℝ), 0 < η → 0 < β → 0 < ℓ → ℓ ≤ 1 / 2 → ∃ N : ℕ,
      ∀ (n : ℕ) (ε : ℝ) (j : ℕ) (F : ℝ → Plane → Plane → ℝ),
        N ≤ n → cMin ≤ ((n + 2 : ℕ) : ℝ) * ε → ((n + 2 : ℕ) : ℝ) * ε ≤ cMax →
        grid d j ≤ horizon n → IsKinetic r (((n + 2 : ℕ) : ℝ) * ε) A β F →
        ∀ g : ℝ → ℝ,
          (∀ t ∈ Icc (grid d j - ℓ) (grid d j),
            ∃ (Φ : phase (n + 2) → Config (n + 2)) (J : phase (n + 2) → ℝ),
              Measurable Φ ∧ Measurable J ∧
              (∀ᵐ z ∂(canonical (n + 2) (box r) ε),
                PairJumps (box r) ε (tuned k ε) t z.1 z.2 (Φ z) (J z)) ∧
              g t = ∫ z, J z ∂(canonical (n + 2) (box r) ε)) →
          |(∫ t in (grid d j - ℓ)..(grid d j), g t) -
            ∫ t in (grid d j - ℓ)..(grid d j),
              weakMode r (((n + 2 : ℕ) : ℝ) * ε) k F t| ≤ η * ℓ

/-- Weak form of the collision term of a kinetic density in the unfolded box. -/
def H2 : Prop :=
  ∀ (r c A β : ℝ), 0 < r → 0 < β →
    ∀ (k : ℕ) (F : ℝ → Plane → Plane → ℝ), IsKinetic r c A β F →
      ∀ t : ℝ, 0 ≤ t → collisionMode r c k F t = weakMode r c k F t

theorem main : H1 → H2 →
    OMA.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro hPair hWeak r cMin cMax hr hc hcc k d η A β ℓ hη hβ hℓ hℓhalf
  have hC : 0 < cMax := hc.trans_le hcc
  let a := frequency k
  have ha : 0 < a := by unfold a frequency; positivity
  obtain ⟨N₁, h₁⟩ := hPair r cMin cMax hr hc hcc k d (η / 2) A β ℓ (half_pos hη) hβ hℓ hℓhalf
  obtain ⟨N₂, h₂⟩ := time_rate (η / (14 * a * cMax)) (by positivity)
  obtain ⟨N₃, h₃⟩ := exists_nat_ge (2 * cMax)
  refine ⟨max N₁ (max N₂ N₃), ?_⟩
  intro n ε j F hn hlo hhi hTh hF f hf
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn₂ : N₂ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn₃ : N₃ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  let T := grid d j
  let S := T - ℓ
  let c := ((n + 2 : ℕ) : ℝ) * ε
  let M : ℝ := ((n + 2 : ℕ) : ℝ)
  have hM : 0 < M := by unfold M; positivity
  have hMc : 2 * cMax ≤ M := by
    refine h₃.trans ?_
    unfold M
    exact_mod_cast hn₃.trans (by omega)
  have hM1 : 1 ≤ M := by unfold M; exact_mod_cast (by omega : 1 ≤ n + 2)
  have hε : 0 < ε := pos_of_mul_pos_right (hc.trans_le hlo) hM.le
  have hεM : ε ≤ cMax / M := by
    rw [le_div_iff₀ hM, mul_comm]
    exact hhi
  have hεhalf : ε ≤ 1 / 2 := hεM.trans (by rw [div_le_iff₀ hM]; linarith)
  have hT : 1 ≤ T := by
    unfold T grid
    exact le_add_of_nonneg_right (by positivity)
  have hS : 0 < S := by dsimp [S]; linarith
  have hST : S ≤ T := by dsimp [S]; linarith
  have hlen : T - S = ℓ := by dsimp [S]; ring
  let b := tuned k ε
  have hb : 0 < b := by unfold b tuned; exact div_pos ha (by linarith)
  have hab : |a - b| ≤ 2 * a * ε := by
    have h1 : 0 < 1 - ε := by linarith
    have heq : a - b = -(a * ε / (1 - ε)) := by
      unfold b tuned
      change a - a / (1 - ε) = _
      field_simp
      ring
    rw [heq, abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ h1]
    nlinarith [mul_pos ha hε]
  classical
  let μ := canonical (n + 2) (box r) ε
  have hμ := canonicalFinite (n + 2) (box r) ε
  let free (t : ℝ) (z : phase (n + 2)) : Config (n + 2) := z.1 + t • z.2
  have hfreem (t : ℝ) : Measurable (free t) := by unfold free; fun_prop
  let Q (t : ℝ) (ht : t ∈ Icc S T) := (hf t ht).choose
  have hQ (t : ℝ) (ht : t ∈ Icc S T) : Endpoint r ε t (Q t ht) ∧ f t = mode r ε k (Q t ht) :=
    (hf t ht).choose_spec
  let e (t : ℝ) : ℝ := if ht : t ∈ Icc S T then ∫ z, averageMode b (Q t ht z) ∂μ else 0
  let g (t : ℝ) : ℝ := e t - ∫ z, averageMode b (free t z) ∂μ
  have hgint (t : ℝ) (ht : t ∈ Icc S T) :
      g t = ∫ z, (averageMode b (Q t ht z) - averageMode b (free t z)) ∂μ := by
    dsimp only [g, e]
    rw [dif_pos ht]
    exact (integral_sub (averageIntegrable (hQ t ht).1.1 b)
      (averageIntegrable (hfreem t) b)).symm
  have hgc : ContinuousOn g (Icc S T) := by
    refine ContinuousOn.sub ?_ (free_continuous (box r) ε b (n + 2) (by omega)).continuousOn
    refine mode_continuousOn (R := box r) (ε := ε) (by omega : 0 < n + 2) hb hS fun t ht => ?_
    exact ⟨Q t ht, (hQ t ht).1.1, (hQ t ht).1.2, by dsimp only [e]; rw [dif_pos ht]⟩
  have hfc : ContinuousOn f (Icc S T) :=
    mode_continuousOn (R := box r) (ε := ε) (by omega : 0 < n + 2) ha hS fun t ht =>
      ⟨Q t ht, (hQ t ht).1.1, (hQ t ht).1.2, (hQ t ht).2⟩
  have hpc : ContinuousOn (particleFree r ε n k) (Icc S T) :=
    (free_continuous (box r) ε a (n + 2) (by omega)).continuousOn
  have hgi := hgc.intervalIntegrable_of_Icc (μ := volume) hST
  have hdi := (hfc.sub hpc).intervalIntegrable_of_Icc (μ := volume) hST
  have hmain := h₁ n ε j F hn₁ hlo hhi hTh hF g (by
    intro t ht
    refine ⟨Q t ht, fun z => averageMode b (Q t ht z) - averageMode b (free t z),
      (hQ t ht).1.1, ?_, ?_, hgint t ht⟩
    · have hmeas (Ψ : phase (n + 2) → Config (n + 2)) (hΨ : Measurable Ψ) :
          Measurable fun z => averageMode b (Ψ z) := by
        unfold averageMode
        refine Measurable.div_const (Finset.measurable_sum _ fun i _ => ?_) _
        exact Real.measurable_sin.comp
          (((EuclideanSpace.proj (i, (0 : Fin 2))).continuous.measurable.comp hΨ).const_mul b)
      exact (hmeas _ (hQ t ht).1.1).sub (hmeas _ (hfreem t))
    · filter_upwards [(hQ t ht).1.2] with z hz
      exact pairJumps_of_reaches (by linarith) k hz)
  have hweak : (∫ t in S..T, weakMode r c k F t) = ∫ t in S..T, collisionMode r c k F t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hST] at ht
    exact (hWeak r c A β hr hβ k F hF t (hS.le.trans ht.1)).symm
  change |(∫ t in S..T, g t) - ∫ t in S..T, weakMode r c k F t| ≤ η / 2 * ℓ at hmain
  rw [hweak] at hmain
  have hsmall : 7 * a * ε * T ≤ η / 2 := by
    have hrate := h₂ n hn₂
    have hsq : Real.sqrt M ≤ M := by
      rw [Real.sqrt_le_left hM.le]
      nlinarith
    have hTM : T / M ≤ η / (14 * a * cMax) := by
      refine le_trans ?_ hrate
      refine (div_le_div_of_nonneg_right hTh hM.le).trans ?_
      exact div_le_div_of_nonneg_left ((zero_le_one.trans hT).trans hTh)
        (Real.sqrt_pos.mpr hM) hsq
    calc
      7 * a * ε * T ≤ 7 * a * (cMax / M) * T := by gcongr
      _ = 7 * a * cMax * (T / M) := by ring
      _ ≤ 7 * a * cMax * (η / (14 * a * cMax)) :=
        mul_le_mul_of_nonneg_left hTM (by positivity)
      _ = η / 2 := by field_simp; norm_num
  have herr : |∫ t in S..T, (f t - particleFree r ε n k t) - g t| ≤ η / 2 * ℓ := by
    rw [← hlen, ← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr hST)]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [uIoc_of_le hST] at ht
    have ht' : t ∈ Icc S T := Ioc_subset_Icc_self ht
    have ht0 : 0 ≤ t := hS.le.trans ht'.1
    rw [Real.norm_eq_abs, (hQ t ht').2, hgint t ht']
    refine (retune_expectation (a := a) (b := b) (by omega : 0 < n + 2) hε.le ht0
      (hQ t ht').1.1 (hQ t ht').1.2).trans ?_
    refine le_trans ?_ hsmall
    calc
      |a - b| * (2 + t * (3 / 2)) ≤ (2 * a * ε) * (7 / 2 * T) := by
        refine mul_le_mul hab ?_ (by positivity) (by positivity)
        linarith [ht'.2]
      _ = 7 * a * ε * T := by ring
  have hsplit : (∫ t in S..T, (f t - particleFree r ε n k t) - g t) =
      (∫ t in S..T, f t - particleFree r ε n k t) - ∫ t in S..T, g t :=
    intervalIntegral.integral_sub hdi hgi
  rw [hsplit] at herr
  change |(∫ t in S..T, f t - particleFree r ε n k t) -
    ∫ t in S..T, collisionMode r c k F t| ≤ η * ℓ
  exact (abs_sub_le _ (∫ t in S..T, g t) _).trans
    ((add_le_add herr hmain).trans_eq (by ring))

end OMA.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
