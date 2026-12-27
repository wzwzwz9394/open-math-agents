import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1

open OMA.S_mo_379489 OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1 Set Metric

private abbrev TubeParam := Direction 3 × Space 3

private def tube (r : ℝ) (p : TubeParam) : Set (Space 3) :=
  {x | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ r}

private theorem tube_mono_of_dist {δ r R : ℝ} {p q : TubeParam}
    (h : dist p q ≤ r) (hr : δ + 2 * r ≤ R) :
    tube δ p ⊆ tube R q := by
  rw [Prod.dist_eq, max_le_iff] at h
  have hdir : dist (p.1 : Space 3) (q.1 : Space 3) ≤ r := h.1
  intro x hx
  obtain ⟨t, ht, hxt⟩ := hx
  refine ⟨t, ht, ?_⟩
  have hsmul : dist (t • (p.1 : Space 3)) (t • (q.1 : Space 3)) ≤ r := by
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_nonneg ht.1]
    calc
      _ ≤ t * r := mul_le_mul_of_nonneg_left hdir ht.1
      _ ≤ r := by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right ht.2 (dist_nonneg.trans hdir)
  have hshift : dist (p.2 + t • (q.1 : Space 3)) (q.2 + t • (q.1 : Space 3)) ≤ r := by
    simpa only [dist_add_right] using h.2
  have hturn : dist (p.2 + t • (p.1 : Space 3)) (p.2 + t • (q.1 : Space 3)) ≤ r := by
    simpa only [dist_add_left] using hsmul
  have hpath := dist_triangle4 x (p.2 + t • (p.1 : Space 3))
    (p.2 + t • (q.1 : Space 3)) (q.2 + t • (q.1 : Space 3))
  linarith

private theorem rpow_le_of_le_root {δ a b : ℝ}
    (hδ : 0 < δ) (ha : 0 < a) (hb : 0 < b) (hle : δ ≤ b ^ (1 / a)) :
    δ ^ a ≤ b := by
  calc
    δ ^ a ≤ (b ^ (1 / a)) ^ a := Real.rpow_le_rpow hδ.le hle ha.le
    _ = b ^ (1 / a * a) := (Real.rpow_mul hb.le _ _).symm
    _ = b := by rw [div_mul_cancel₀ _ ha.ne', Real.rpow_one]

private theorem transfer : H1 := by
  intro s σ hs hs₁ hσ
  obtain ⟨u, hsu, hu⟩ := exists_rat_btwn (lt_min hs₁ (by linarith : s < s + σ / 4))
  have hu₁ : (u : ℝ) < 1 := hu.trans_le (min_le_left _ _)
  have huσ : (u : ℝ) < s + σ / 4 := hu.trans_le (min_le_right _ _)
  obtain ⟨τ, hτ, hτlim⟩ := exists_rat_btwn
    (lt_min (by linarith : (0 : ℝ) < σ / 2) (sub_pos.mpr hu₁))
  have hτσ : (τ : ℝ) < σ / 2 := hτlim.trans_le (min_le_left _ _)
  have hτ₁ : (τ : ℝ) < 1 - (u : ℝ) := hτlim.trans_le (min_le_right _ _)
  let d₁ := (1 / 2 : ℝ) ^ (1 / (1 - s))
  let d₂ := (1 / 4 : ℝ) ^ (1 / ((u : ℝ) - s))
  refine ⟨u, τ, hs.trans hsu, hu₁, hτ, hτ₁, min (min d₁ d₂) 1, ?_, ?_⟩
  · exact lt_min (lt_min (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (by norm_num) _)) one_pos
  intro δ hδ hle T hsp
  have hδ₁ : δ ≤ 1 := hle.trans (min_le_right _ _)
  have hd₁ : δ ≤ d₁ := (hle.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hd₂ : δ ≤ d₂ := (hle.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hpow₁ := rpow_le_of_le_root hδ (sub_pos.mpr hs₁) (by norm_num) hd₁
  have hpow₂ := rpow_le_of_le_root hδ (sub_pos.mpr hsu) (by norm_num) hd₂
  have hsplit₁ : δ ^ (1 - s) * δ ^ s = δ := by
    rw [← Real.rpow_add hδ, sub_add_cancel, Real.rpow_one]
  have hsplit₂ : δ ^ ((u : ℝ) - s) * δ ^ s = δ ^ (u : ℝ) := by
    rw [← Real.rpow_add hδ, sub_add_cancel]
  have hsmall₁ := mul_le_mul_of_nonneg_right hpow₁ (Real.rpow_nonneg hδ.le s)
  have hsmall₂ := mul_le_mul_of_nonneg_right hpow₂ (Real.rpow_nonneg hδ.le s)
  rw [hsplit₁] at hsmall₁
  rw [hsplit₂] at hsmall₂
  have hball (q : TubeParam) : {p | p ∈ T ∧ dist p q ≤ δ ^ (u : ℝ)} ⊆
      {p | p ∈ T ∧ tube δ p ⊆ tube (δ ^ s) q} := by
    intro p hp
    exact ⟨hp.1, tube_mono_of_dist hp.2 (by linarith)⟩
  have hfinite (q : TubeParam) : {p | p ∈ T ∧ tube δ p ⊆ tube (δ ^ s) q}.Finite :=
    T.finite_toSet.subset fun _ hp => hp.1

  have hexp : δ ^ σ * (δ ^ s) ^ 2 ≤ δ ^ (τ : ℝ) * (δ ^ (u : ℝ)) ^ 2 := by
    rw [pow_two, pow_two, ← Real.rpow_add hδ, ← Real.rpow_add hδ,
      ← Real.rpow_add hδ, ← Real.rpow_add hδ]
    exact Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ (by linarith)
  have hbound (q : TubeParam) := (hsp q).trans
    (mul_le_mul_of_nonneg_right hexp (Nat.cast_nonneg _))
  constructor
  · intro q
    have htube : {p | p ∈ T ∧ tube δ p ⊆ tube (δ ^ (u : ℝ)) q} ⊆
        {p | p ∈ T ∧ tube δ p ⊆ tube (δ ^ s) q} := by
      intro p hp
      refine ⟨hp.1, hp.2.trans ?_⟩
      rintro x ⟨t, ht, hx⟩
      exact ⟨t, ht, hx.trans (Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ hsu.le)⟩
    exact (Nat.cast_le.mpr (Set.ncard_le_ncard htube (hfinite q))).trans (hbound q)
  · intro q
    exact (Nat.cast_le.mpr (Set.ncard_le_ncard (hball q) (hfinite q))).trans (hbound q)

end OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 :=
  OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1.transfer
