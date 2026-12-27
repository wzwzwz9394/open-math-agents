import OMAReductions.R_mo_496032_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open scoped Topology
open Filter Metric OMA.S_mo_496032 OMA.R_mo_496032_R1_H1_R1_H1_R1 Set

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_mo_496032_R1_H1_R1_H1_R1.H3 := by
  intro X _ _ g t hcont hinj hlocal
  let secant (f : X → E3) (x y : X) := f x - f y
  let closeSecants (f h : X → E3) (x y : X) :=
    ‖secant h x y - secant f x y‖ ≤ (1 / 2 : ℝ) * ‖secant f x y‖
  have h : (∀ᶠ u in 𝓝 t, ∀ p ∈ (univ : Set (X × X)),
      closeSecants (g t) (g u) p.1 p.2) := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    rintro ⟨x, y⟩ -
    by_cases hxy : x = y
    · subst y
      obtain ⟨V, hV, hnear⟩ := hlocal x
      exact Filter.mem_of_superset (prod_mem_nhds hnear (prod_mem_nhds hV hV)) fun p hp =>
        hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2
    · have hf : Continuous (fun p : unitInterval × (X × X) => secant (g t) p.2.1 p.2.2) :=
        (hcont.comp (continuous_const.prodMk continuous_snd.fst)).sub
          (hcont.comp (continuous_const.prodMk continuous_snd.snd))
      have hg : Continuous (fun p : unitInterval × (X × X) => secant (g p.1) p.2.1 p.2.2) :=
        (hcont.comp (continuous_fst.prodMk continuous_snd.fst)).sub
          (hcont.comp (continuous_fst.prodMk continuous_snd.snd))
      have hpos : 0 < ‖secant (g t) x y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hinj.ne hxy))
      have hlt : ‖secant (g t) x y - secant (g t) x y‖ <
          (1 / 2 : ℝ) * ‖secant (g t) x y‖ := by
        rw [sub_self, norm_zero]
        exact mul_pos (by norm_num) hpos
      have hbound : Continuous (fun p : unitInterval × (X × X) =>
          (1 / 2 : ℝ) * ‖secant (g t) p.2.1 p.2.2‖) := continuous_const.mul hf.norm
      have hnear : ∀ᶠ p : unitInterval × (X × X) in 𝓝 (t, x, y),
          ‖secant (g p.1) p.2.1 p.2.2 - secant (g t) p.2.1 p.2.2‖ <
            (1 / 2 : ℝ) * ‖secant (g t) p.2.1 p.2.2‖ :=
        (hg.sub hf).norm.continuousAt.eventually_lt hbound.continuousAt hlt
      exact hnear.mono fun _ hp => hp.le
  exact h.mono fun u hu x y => hu (x, y) (mem_univ _)
