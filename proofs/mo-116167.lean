import OMAStatements.S_mo_116167
import Mathlib
open Real Metric

open MeasureTheory Set

namespace H116167

lemma vol_ball : volume.real (ball (0 : ℝ) 1) = 2 := by
  rw [ball_eq_Ioo]; simp [measureReal_def, volume_Ioo]; norm_num

lemma vol_half : (volume.restrict (ball (0 : ℝ) 1)).real (Ioi 0) = 1 := by
  rw [measureReal_def, Measure.restrict_apply measurableSet_Ioi, ball_eq_Ioo]
  have : Ioi (0:ℝ) ∩ Ioo (0 - 1) (0 + 1) = Ioo 0 1 := by
    ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioo, zero_sub, zero_add]; constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, by linarith, h3⟩
  rw [this, volume_Ioo]; simp

lemma int_ind (c : ℝ) (F : ℝ → ℝ) (hF : ∀ z, F z = (Ioi (0:ℝ)).indicator (fun _ => c) z) :
    ∫ z in ball (0 : ℝ) 1, F z = c := by
  have : F = (Ioi (0:ℝ)).indicator (fun _ => c) := funext hF
  rw [this, integral_indicator_const _ measurableSet_Ioi, vol_half]; simp

end H116167

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_116167.main) := by
  intro H
  have key := H (fun t => exp t - 1) (fun t => log (1 + t)) (fun _ => 1 / 2)
    (fun _ z => (Ioi (0:ℝ)).indicator (fun _ => 2) z) 1 1 one_pos one_pos
    (fun t ht => by simpa using ht)
    (fun a _ b _ hab => by simp only; linarith [exp_le_exp.mpr hab])
    ((convexOn_exp.subset (subset_univ _) (convex_Ici 0)).sub (concaveOn_const _ (convex_Ici 0)))
    (fun t ht => log_nonneg (by linarith))
    (fun a ha b hb hab => log_le_log (by simp at ha; linarith) (by linarith))
    (by
      have h1 := strictConcaveOn_log_Ioi.concaveOn
      have h2 : ConcaveOn ℝ (Ici (0:ℝ)) (fun t => log (1 + t)) := by
        refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
        simp at hx hy
        have := h1.2 (x := 1 + x) (y := 1 + y) (by simp; linarith) (by simp; linarith) ha hb hab
        simp only [smul_eq_mul] at this ⊢
        have e : a * (1 + x) + b * (1 + y) = 1 + (a * x + b * y) := by
          have : a + b = 1 := hab
          linarith [this]
        rw [e] at this; exact this
      exact h2)
    (fun t ht => by simp [log_exp])
    (fun t ht => by show exp (log (1 + t)) - 1 = t; rw [exp_log (by linarith)]; ring)
    continuous_const (fun _ => by norm_num)
    (by rw [setIntegral_const, H116167.vol_ball]; norm_num)
    (by
      apply Measurable.indicator measurable_const
      exact measurableSet_Ioi.preimage measurable_snd)
    ⟨2, fun x z => by by_cases hz : 0 < z <;> simp [hz]⟩
  have inner : ∀ x : ℝ, ∫ z in ball (0 : ℝ) 1,
      |(Ioi (0:ℝ)).indicator (fun _ => (2:ℝ)) z| * (1 / 2) = 1 := by
    intro x
    apply H116167.int_ind
    intro z; by_cases hz : 0 < z <;> simp [hz]
  beta_reduce at key
  rw [inner 0] at key
  rw [setIntegral_const, H116167.vol_ball] at key
  have rhs : ∫ z in ball (0 : ℝ) 1,
      log (1 + ∫ x in ball (0 : ℝ) 1,
        (exp |(Ioi (0:ℝ)).indicator (fun _ => (2:ℝ)) z| - 1)) * (1 / 2)
      = log (2 * exp 2 - 1) * (1 / 2) := by
    apply H116167.int_ind
    intro z
    rw [setIntegral_const, H116167.vol_ball]
    by_cases hz : 0 < z
    · simp [hz]; ring_nf
    · simp [hz]
  rw [rhs] at key
  have e1 : 1 + (2:ℝ) • (exp 1 - 1) = 2 * exp 1 - 1 := by simp; ring
  rw [e1] at key
  have he : (2:ℝ) < exp 1 := by
    have := add_one_lt_exp (x := 1) one_ne_zero; linarith
  have pos1 : 0 < 2 * exp 1 - 1 := by linarith
  have pos2 : 0 < 2 * exp 2 - 1 := by
    have := add_one_lt_exp (x := 2) (by norm_num); linarith
  have hsq : 2 * exp 2 - 1 < (2 * exp 1 - 1) ^ 2 := by
    have : exp 2 = exp 1 ^ 2 := by rw [← exp_nat_mul]; norm_num
    rw [this]; nlinarith
  have := log_lt_log pos2 hsq
  rw [log_pow] at this
  push_cast at this
  linarith
