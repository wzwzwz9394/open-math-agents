import OMAReductions.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

noncomputable section
open Set Metric ContinuousMap unitInterval

private theorem sphere_rebase
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Type*} [TopologicalSpace P] [PathConnectedSpace P]
    (b : sphere (0 : E) 1) (f : C(sphere (0 : E) 1, P)) (x : P) :
    ∃ g : C(sphere (0 : E) 1, P), g b = x ∧ f.Homotopic g := by
  classical
  let d (z : sphere (0 : E) 1) : ℝ := dist z b
  have hd : Continuous d := continuous_id.dist continuous_const
  let r (z : sphere (0 : E) 1) : ℝ := min 1 (max 0 (4 * d z - 1))
  have hr : Continuous r := continuous_const.min (continuous_const.max (by fun_prop))
  let v (p : I × sphere (0 : E) 1) : E :=
    (p.2 : E) + ((p.1 : ℝ) * (1 - r p.2)) • ((b : E) - (p.2 : E))
  have hv : Continuous v := by fun_prop
  have hnorm (z : sphere (0 : E) 1) : ‖(z : E)‖ = 1 := by
    simpa [mem_sphere, dist_zero_right] using z.property
  have hv0 (p : I × sphere (0 : E) 1) : v p ≠ 0 := by
    by_cases h : r p.2 = 1
    · simpa [v, h] using (norm_ne_zero_iff.mp (by rw [hnorm]; norm_num) : (p.2 : E) ≠ 0)
    have hd' : d p.2 < 1 / 2 := by
      by_contra! hb
      apply h
      exact min_eq_left (le_max_of_le_right (by linarith))
    have hr0 : 0 ≤ r p.2 := le_min zero_le_one (le_max_left _ _)
    have hr1 : r p.2 ≤ 1 := min_le_left _ _
    have ha : |(p.1 : ℝ) * (1 - r p.2)| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg p.1.2.1 (sub_nonneg.mpr hr1))]
      exact mul_le_one₀ p.1.2.2 (sub_nonneg.mpr hr1) (by linarith)
    intro hzero
    have heq : (p.2 : E) = -(((p.1 : ℝ) * (1 - r p.2)) • ((b : E) - (p.2 : E))) :=
      eq_neg_of_add_eq_zero_left hzero
    have hle : ‖(p.2 : E)‖ ≤ d p.2 := calc
      ‖(p.2 : E)‖ = ‖-(((p.1 : ℝ) * (1 - r p.2)) • ((b : E) - (p.2 : E)))‖ := congrArg norm heq
      _ = |(p.1 : ℝ) * (1 - r p.2)| * d p.2 := by
        rw [norm_neg, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, dist_comm]
        rfl
      _ ≤ d p.2 := by simpa using mul_le_mul_of_nonneg_right ha (dist_nonneg (x := p.2) (y := b))
    linarith [hnorm p.2]
  let a (p : I × sphere (0 : E) 1) : sphere (0 : E) 1 :=
    ⟨‖v p‖⁻¹ • v p, by
      simp [norm_smul,
        norm_ne_zero_iff.mpr (hv0 p)]⟩
  have ha : Continuous a := by
    apply Continuous.subtype_mk
    exact (hv.norm.inv₀ (fun p => norm_ne_zero_iff.mpr (hv0 p))).smul hv
  have ha0 (z : sphere (0 : E) 1) : a (0, z) = z := by
    apply Subtype.ext
    simp [a, v, hnorm]
  have ha1 (z : sphere (0 : E) 1) (hz : d z ≤ 1 / 4) : a (1, z) = b := by
    have hr0 : r z = 0 := by dsimp [r]; rw [max_eq_left (by linarith), min_eq_right zero_le_one]
    have hv1 : v (1, z) = (b : E) := by simp [v, hr0, add_sub_cancel]
    apply Subtype.ext
    simp [a, hv1, hnorm]
  let f₀ : C(sphere (0 : E) 1, P) := ⟨fun z => f (a (1, z)), by fun_prop⟩
  have h₀ : f.Homotopic f₀ := ⟨⟨⟨fun p => f (a p), f.continuous.comp ha⟩, by simp [ha0], fun _ => rfl⟩⟩
  let γ := PathConnectedSpace.somePath (f b) x
  let s (p : I × sphere (0 : E) 1) : I :=
    ⟨(p.1 : ℝ) * max 0 (1 - 4 * d p.2), mul_nonneg p.1.2.1 (le_max_left _ _),
      mul_le_one₀ p.1.2.2 (le_max_left _ _) (max_le zero_le_one (by linarith [dist_nonneg (x := p.2) (y := b)]))⟩
  have hs : Continuous s := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).mul (continuous_const.max (by fun_prop))
  let F (p : I × sphere (0 : E) 1) := if d p.2 ≤ 1 / 4 then γ (s p) else f₀ p.2
  have hF : Continuous F := by
    apply Continuous.if _ (γ.continuous.comp hs) (f₀.continuous.comp continuous_snd)
    intro p hp
    have hd' : d p.2 = 1 / 4 := frontier_le_subset_eq (hd.comp continuous_snd) continuous_const hp
    have hs0 : s p = 0 := by apply Subtype.ext; norm_num [s, hd']
    change γ (s p) = f₀ p.2
    rw [hs0, Path.source]
    change f b = f (a (1, p.2))
    rw [ha1 _ hd'.le]
  let g : C(sphere (0 : E) 1, P) := ⟨fun z => F (1, z), hF.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨g, ?_, h₀.trans ⟨⟨⟨F, hF⟩, ?_, fun _ => rfl⟩⟩⟩
  · have hb : d b ≤ 1 / 4 := by norm_num [d]
    have hsb : s (1, b) = 1 := by apply Subtype.ext; norm_num [s, d]
    change (if d b ≤ 1 / 4 then γ (s (1, b)) else f₀ b) = x
    rw [if_pos hb, hsb, Path.target]
  · intro z
    change (if d z ≤ 1 / 4 then γ (s (0, z)) else f₀ z) = f₀ z
    split_ifs with hz <;> try rfl
    have hs0 : s (0, z) = 0 := by apply Subtype.ext; simp [s]
    rw [hs0, Path.source]
    change f b = f (a (1, z))
    rw [ha1 _ hz]

theorem OMA.solution : OMA.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H4 := by
  intro P _ _ b f x
  exact sphere_rebase b f x
