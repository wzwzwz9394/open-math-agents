import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1

-- Credit: @remuonageru
open Metric

namespace SiteFreeLocalization

abbrev V := EuclideanSpace ℝ (Fin 3)

noncomputable def ray (x : V) : V := ‖x‖⁻¹ • x

lemma unit_ray {x : V} (hx : 0 < ‖x‖) : ‖ray x‖ = 1 := by
  rw [ray, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hx.ne']

/-- In a cone with chordal diameter less than one, the farthest point sees
each nearer point at a distance strictly smaller than its own radius. -/
lemma near {x y : V} (hx : 0 < ‖x‖) (hxy : ‖x‖ ≤ ‖y‖)
    (h : dist (ray x) (ray y) < 1) : dist x y < ‖y‖ := by
  have hy := hx.trans_le hxy
  have he : x - y = ‖x‖ • (ray x - ray y) - (‖y‖ - ‖x‖) • ray y := by
    rw [smul_sub, sub_smul, show ‖x‖ • ray x = x from smul_inv_smul₀ hx.ne' _,
      show ‖y‖ • ray y = y from smul_inv_smul₀ hy.ne' _]
    abel
  rw [dist_eq_norm, he]
  refine lt_of_le_of_lt (norm_sub_le _ _) ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hx.le,
    Real.norm_of_nonneg (sub_nonneg.mpr hxy), unit_ray hy, mul_one, ← dist_eq_norm]
  linarith [mul_lt_mul_of_pos_left h hx]

end SiteFreeLocalization

open SiteFreeLocalization

theorem OMA.solution : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  obtain ⟨D, _, hD, hcov⟩ :=
    finite_cover_balls_of_compact (isCompact_closedBall (0 : V) 1)
      (show (0 : ℝ) < 1 / 3 by norm_num)
  have hDne : hD.toFinset.Nonempty := by
    obtain ⟨u, hu⟩ := Set.mem_iUnion.mp
      (hcov (show (0 : V) ∈ closedBall 0 1 by simp))
    exact ⟨u, hD.mem_toFinset.mpr (Set.mem_iUnion.mp hu).choose⟩
  refine ⟨hD.toFinset.card, Finset.card_pos.mpr hDne, ?_⟩
  intro n hn a S hS hs
  letI : NeZero n := ⟨by omega⟩
  let L := hD.toFinset ×ˢ (Finset.univ : Finset (Fin n))
  let F := fun q : V × Fin n => S.filter (fun x =>
    (∀ j, dist x (a q.2) ≤ dist x (a j)) ∧ dist (ray (x - a q.2)) q.1 < 1 / 3)
  have hpos (x : V) (hx : x ∈ S) (j : Fin n) : 0 < ‖x - a j‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hs x hx ⟨j, h.symm⟩))
  have hcover : S ⊆ L.biUnion F := by
    intro x hx
    obtain ⟨j, hj, hjm⟩ := Finset.exists_min_image Finset.univ (fun i => dist x (a i))
      Finset.univ_nonempty
    have hu : ray (x - a j) ∈ closedBall 0 1 := by
      rw [mem_closedBall, dist_zero_right, unit_ray (hpos x hx j)]
    obtain ⟨u, huv⟩ := Set.mem_iUnion.mp (hcov hu)
    obtain ⟨hud, hut⟩ := Set.mem_iUnion.mp huv
    exact Finset.mem_biUnion.mpr ⟨(u, j),
      Finset.mem_product.mpr ⟨hD.mem_toFinset.mpr hud, hj⟩,
      Finset.mem_filter.mpr ⟨hx, fun i => hjm i (Finset.mem_univ _), mem_ball.mp hut⟩⟩
  obtain ⟨q, _, hmax⟩ := Finset.exists_max_image L (fun q => (F q).card)
    (hDne.product Finset.univ_nonempty)
  have hb : S.card ≤ hD.toFinset.card * n * (F q).card := by
    have h := (Finset.card_le_card hcover).trans
      (Finset.card_biUnion_le_card_mul L F (F q).card hmax)
    simpa [L] using h
  have hne : (F q).Nonempty := by
    by_contra hnq
    rw [Finset.not_nonempty_iff_eq_empty.mp hnq, Finset.card_empty, mul_zero] at hb
    exact (Finset.card_pos.mpr hS).not_ge hb
  obtain ⟨c, hc, hfar⟩ := (F q).exists_max_image (fun x => dist x (a q.2)) hne
  obtain ⟨b, hbq, hrad⟩ := (F q).exists_max_image (fun x => dist x c) hne
  have hspec (x) (hx : x ∈ F q) : x ∈ S ∧
      (∀ j, dist x (a q.2) ≤ dist x (a j)) ∧ dist (ray (x - a q.2)) q.1 < 1 / 3 :=
    Finset.mem_filter.mp hx
  have hdist : dist b c < dist c (a q.2) := by
    have hf := hfar b hbq
    rw [dist_eq_norm, dist_eq_norm] at hf
    have he : dist (ray (b - a q.2)) (ray (c - a q.2)) < 1 := by
      refine lt_of_le_of_lt (dist_triangle_right _ _ q.1) ?_
      linarith [(hspec b hbq).2.2, (hspec c hc).2.2]
    have ht := near (hpos b (hspec b hbq).1 q.2) hf he
    rwa [dist_sub_right, ← dist_eq_norm] at ht
  obtain ⟨r, hrb, hrc⟩ := exists_between hdist
  exact ⟨c, r, F q, hc, lt_of_le_of_lt dist_nonneg hrb,
    fun j => hrc.trans_le ((hspec c hc).2.1 j),
    fun x hx => ⟨(hspec x hx).1, lt_of_le_of_lt (hrad x hx) hrb⟩, hb⟩
