import OMAReductions.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3

open OMA.S_mo_294500 MeasureTheory Metric Set
open scoped ContDiff ENNReal RealInnerProductSpace Topology BigOperators

private noncomputable def capRadius (ν : ℝ) : ℝ := min (1 / 8) (ν / 16)

private def Admissible {d : ℕ} (ν : ℝ) (φ : Space d → ℝ) (c₁ c₂ : Space d) : Prop :=
  let a := capRadius ν
  let Ω := ball c₁ a ∪ ball c₂ a
  let D := fderiv ℝ φ
  let Δ := ‖D c₁ - D c₂‖
  ContDiffOn ℝ (5 * d : ℕ) φ Ω ∧
    (∀ u ∈ Ω, ‖D u‖ ≤ 2) ∧
    (∀ u ∈ Ω, ‖fderiv ℝ D u - (show Space d →L[ℝ] Space d →L[ℝ] ℝ from innerSL ℝ)‖ ≤ (1 : ℝ) / 100) ∧
    (∀ j : ℕ, 3 ≤ j → j ≤ 5 * d → ∀ u ∈ Ω, ‖iteratedFDeriv ℝ j φ u‖ ≤ (1 : ℝ) / 100) ∧
    ν ≤ Δ ∧ Δ ≤ 2 ∧
    (∀ u ∈ ball c₁ a, ∀ v ∈ ball c₂ a,
      Δ / 2 ≤ ‖D u - D v‖ ∧ ‖D u - D v‖ ≤ 2 * Δ)

private def PairGeometry {d : ℕ} (ν : ℝ) (φ : Space d → ℝ) (c₁ c₂ : Space d) : Prop :=
  let D := fderiv ℝ φ
  let a := capRadius ν
  let Δ := ‖D c₁ - D c₂‖
  (∀ c ∈ ({c₁, c₂} : Set (Space d)), ∀ u ∈ ball c a, ∀ v ∈ ball c a,
    ‖(D u - D v) - innerSL ℝ (u - v)‖ ≤ (1 / 100 : ℝ) * ‖u - v‖) ∧
  (∀ u ∈ ball c₁ a, ∀ v ∈ ball c₂ a,
    ‖(D u - D v) - (D c₁ - D c₂)‖ ≤ Δ / 4)

private def TransversalFibers {d : ℕ} (ν : ℝ) (φ : Space d → ℝ) (c₁ c₂ : Space d) : Prop :=
  let D := fderiv ℝ φ
  let a := capRadius ν
  ∀ z u v η : Space d, u ∈ ball c₁ a → v ∈ ball c₁ a → η ∈ ball c₂ a →
    z - u ∈ ball c₂ a → z - v ∈ ball c₂ a →
    φ u + φ (z - u) = φ v + φ (z - v) → ∀ t : ℝ,
      (1 / 10 : ℝ) * ‖u - v‖ ≤ ‖(D u - D v) - t • (D u - D η)‖

private lemma pair_geometry {d : ℕ} (hd : 2 ≤ d) {ν : ℝ} (hν : 0 < ν)
    {φ : Space d → ℝ} {c₁ c₂ : Space d} (hφ : Admissible ν φ c₁ c₂) :
    PairGeometry ν φ c₁ c₂ := by
  let D := fderiv ℝ φ
  let a := capRadius ν
  let J : Space d →L[ℝ] Space d →L[ℝ] ℝ := innerSL ℝ
  let E : Space d → (Space d →L[ℝ] ℝ) := fun u => D u - J u
  let Ω := ball c₁ a ∪ ball c₂ a
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  have hC : ContDiffOn ℝ (1 : ℕ) D Ω :=
    hφ.1.fderiv_of_isOpen (isOpen_ball.union isOpen_ball) (by
      norm_cast
      omega)
  have happ (c : Space d) (hc : ball c a ⊆ Ω) (u v : Space d)
      (hu : u ∈ ball c a) (hv : v ∈ ball c a) :
      ‖(D u - D v) - J (u - v)‖ ≤ (1 / 100 : ℝ) * ‖u - v‖ := by
    have hE (w : Space d) (hw : w ∈ ball c a) :
        HasFDerivAt E (fderiv ℝ D w - J) w := by
      have hwΩ := (isOpen_ball.union isOpen_ball).mem_nhds (hc hw)
      have hdiff := (hC.differentiableOn (by simp)).differentiableAt hwΩ
      exact hdiff.hasFDerivAt.sub J.hasFDerivAt
    have h := (convex_ball c a).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => (hE w hw).differentiableAt)
      (fun w hw => by
        rw [(hE w hw).fderiv]
        exact hφ.2.2.1 w (hc hw)) hv hu
    change ‖E u - E v‖ ≤ _ at h
    simpa only [E, map_sub, sub_sub_sub_comm] using h
  refine ⟨?_, ?_⟩
  · intro c hc u hu v hv
    simp only [mem_insert_iff, mem_singleton_iff] at hc
    rcases hc with hc | hc
    · subst c
      exact happ c₁ subset_union_left u v hu hv
    · subst c
      exact happ c₂ subset_union_right u v hu hv
  · intro u hu v hv
    have h₁ := happ c₁ subset_union_left u c₁ hu (mem_ball_self ha)
    have h₂ := happ c₂ subset_union_right c₂ v (mem_ball_self ha) hv
    have local_bound (p q : Space d)
        (h : ‖(D p - D q) - J (p - q)‖ ≤ (1 / 100 : ℝ) * ‖p - q‖) :
        ‖D p - D q‖ ≤ (101 / 100 : ℝ) * ‖p - q‖ := by
      have htri := norm_sub_norm_le (D p - D q) (J (p - q))
      have hJ : ‖J (p - q)‖ = ‖p - q‖ := innerSL_apply_norm ℝ _
      linarith
    have hu' := mem_ball.mp hu
    have hv' := mem_ball.mp hv
    rw [dist_eq_norm] at hu' hv'
    have hrad : a ≤ ν / 16 := min_le_right _ _
    have hgap : ν ≤ ‖D c₁ - D c₂‖ := hφ.2.2.2.2.1
    have he := norm_add_le (D u - D c₁) (D c₂ - D v)
    rw [norm_sub_rev v c₂] at hv'
    change ‖(D u - D v) - (D c₁ - D c₂)‖ ≤ ‖D c₁ - D c₂‖ / 4
    rw [show (D u - D v) - (D c₁ - D c₂) = (D u - D c₁) + (D c₂ - D v) by abel]
    linarith [local_bound u c₁ h₁, local_bound c₂ v h₂]

/-- On a fixed sum-frequency fiber, a secant is almost orthogonal
to the central difference of gradients. -/
theorem fiber_secant {d : ℕ} {ν : ℝ} {φ : Space d → ℝ} {c₁ c₂ : Space d}
    (hd : 2 ≤ d) (hφ : Admissible ν φ c₁ c₂) (hgeo : PairGeometry ν φ c₁ c₂)
    (z u v : Space d) (hu₁ : u ∈ ball c₁ (capRadius ν))
    (hv₁ : v ∈ ball c₁ (capRadius ν))
    (hu₂ : z - u ∈ ball c₂ (capRadius ν))
    (hv₂ : z - v ∈ ball c₂ (capRadius ν))
    (heq : φ u + φ (z - u) = φ v + φ (z - v)) :
    ‖(fderiv ℝ φ c₁ - fderiv ℝ φ c₂) (u - v)‖ ≤
      (‖fderiv ℝ φ c₁ - fderiv ℝ φ c₂‖ / 4) * ‖u - v‖ := by
  let D := fderiv ℝ φ
  let L := D c₁ - D c₂
  let a := capRadius ν
  let Ω := ball c₁ a ∪ ball c₂ a
  let K := ball c₁ a ∩ ball (z - c₂) a
  let F : Space d → ℝ := fun x => φ x + φ (z - x) - L x
  have hball (x : Space d) : x ∈ ball (z - c₂) a ↔ z - x ∈ ball c₂ a := by
    simp only [mem_ball, dist_eq_norm]
    rw [show z - x - c₂ = -(x - (z - c₂)) by abel, norm_neg]
  have hK : Convex ℝ K := (convex_ball c₁ a).inter (convex_ball (z - c₂) a)
  have hder (x : Space d) (hx : x ∈ K) :
      HasFDerivAt F (D x - D (z - x) - L) x := by
    have hdiff (y : Space d) (hy : y ∈ Ω) : DifferentiableAt ℝ φ y :=
      (hφ.1.differentiableOn (by
        have hd' : 5 * d ≠ 0 := by omega
        exact_mod_cast hd')).differentiableAt ((isOpen_ball.union isOpen_ball).mem_nhds hy)
    have hleft := (hdiff x (Or.inl hx.1)).hasFDerivAt
    have hright := (hdiff (z - x) (Or.inr ((hball x).mp hx.2))).hasFDerivAt
    have hsub : HasFDerivAt (fun w : Space d => z - w) (-ContinuousLinearMap.id ℝ (Space d)) x := by
      exact (hasFDerivAt_id x).const_sub z
    have hc : HasFDerivAt (fun w : Space d => φ (z - w)) (-D (z - x)) x := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id]
        using hright.comp x hsub
    rw [show F = (φ + fun w => φ (z - w)) - ⇑L from rfl]
    rw [sub_eq_add_neg (D x) (D (z - x))]
    exact (hleft.add hc).sub L.hasFDerivAt
  have huK : u ∈ K := ⟨hu₁, (hball u).mpr hu₂⟩
  have hvK : v ∈ K := ⟨hv₁, (hball v).mpr hv₂⟩
  have h := hK.norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (hder x hx).differentiableAt)
    (fun x hx => by
      rw [(hder x hx).fderiv]
      exact hgeo.2 _ hx.1 _ ((hball x).mp hx.2)) hvK huK
  have hF : F u - F v = -(L (u - v)) := by
    dsimp only [F]
    rw [heq, map_sub]
    ring
  rw [hF, norm_neg] at h
  exact h

/-- A quantitative form of transversality for the sum-frequency fibers.
It expresses the distance from a same-cap gradient difference to the
line spanned by a cross-cap gradient difference. -/
theorem transverse_fiber {d : ℕ} {ν : ℝ} {φ : Space d → ℝ} {c₁ c₂ : Space d}
    (hd : 2 ≤ d) (hφ : Admissible ν φ c₁ c₂) (hgeo : PairGeometry ν φ c₁ c₂)
    (z u v η : Space d) (hu₁ : u ∈ ball c₁ (capRadius ν))
    (hv₁ : v ∈ ball c₁ (capRadius ν)) (hη : η ∈ ball c₂ (capRadius ν))
    (hu₂ : z - u ∈ ball c₂ (capRadius ν))
    (hv₂ : z - v ∈ ball c₂ (capRadius ν))
    (heq : φ u + φ (z - u) = φ v + φ (z - v)) (t : ℝ) :
    (1 / 10 : ℝ) * ‖u - v‖ ≤
      ‖(fderiv ℝ φ u - fderiv ℝ φ v) - t • (fderiv ℝ φ u - fderiv ℝ φ η)‖ := by
  let D := fderiv ℝ φ
  let w := u - v
  let L := D c₁ - D c₂
  let A := D u - D η
  let G := D u - D v
  let J := innerSL ℝ w
  have hn : ‖J‖ = ‖w‖ := innerSL_apply_norm ℝ _
  have hG : ‖G - J‖ ≤ (1 / 100 : ℝ) * ‖w‖ := hgeo.1 c₁ (by simp) u hu₁ v hv₁
  have hA : ‖A - L‖ ≤ ‖L‖ / 4 := hgeo.2 u hu₁ η hη
  have hL : ‖L w‖ ≤ ‖L‖ / 4 * ‖w‖ :=
    fiber_secant hd hφ hgeo z u v hu₁ hv₁ hu₂ hv₂ heq
  have hA_lower : (3 / 4 : ℝ) * ‖L‖ ≤ ‖A‖ := by
    have h := norm_sub_norm_le L A
    rw [norm_sub_rev L A] at h
    linarith
  have hA_eval : ‖A w‖ ≤ (2 / 3 : ℝ) * ‖A‖ * ‖w‖ := by
    have hdiff : ‖(A - L) w‖ ≤ ‖L‖ / 4 * ‖w‖ :=
      ((A - L).le_opNorm w).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
    have hbound := norm_add_le ((A - L) w) (L w)
    rw [← add_apply, sub_add_cancel] at hbound
    have hprod := mul_le_mul_of_nonneg_right hA_lower (norm_nonneg w)
    linarith
  have hG_upper : ‖G‖ ≤ (101 / 100 : ℝ) * ‖w‖ := by
    linarith [norm_sub_norm_le G J]
  change (1 / 10 : ℝ) * ‖w‖ ≤ ‖G - t • A‖
  by_cases hsmall : ‖t‖ * ‖A‖ ≤ (6 / 5 : ℝ) * ‖w‖
  · rcases eq_or_ne w 0 with hw | hw
    · simp [hw]
    · have hwpos := norm_pos_iff.mpr hw
      have hwJ : J w = ‖w‖ ^ 2 := by
        change inner ℝ w w = ‖w‖ ^ 2
        exact real_inner_self_eq_norm_sq w
      have herr := (G - J).le_opNorm w
      have he := mul_le_mul_of_nonneg_right hG (norm_nonneg w)
      have hGw : (99 / 100 : ℝ) * ‖w‖ ^ 2 ≤ G w := by
        rw [sub_apply, hwJ, Real.norm_eq_abs] at herr
        nlinarith [neg_abs_le (G w - ‖w‖ ^ 2)]
      have htw := mul_le_mul_of_nonneg_left hA_eval (norm_nonneg t)
      have hm := mul_le_mul_of_nonneg_right hsmall (by positivity : 0 ≤ (2 / 3 : ℝ) * ‖w‖)
      have htw' : t * A w ≤ (4 / 5 : ℝ) * ‖w‖ ^ 2 := by
        have habs : t * A w ≤ ‖t‖ * ‖A w‖ := by
          rw [← norm_mul, Real.norm_eq_abs]
          exact le_abs_self _
        linarith
      have hop := (G - t • A).le_opNorm w
      rw [sub_apply, smul_apply, smul_eq_mul,
        Real.norm_eq_abs] at hop
      have hh : (1 / 10 : ℝ) * ‖w‖ * ‖w‖ ≤ ‖G - t • A‖ * ‖w‖ := by
        nlinarith [le_abs_self (G w - t * A w), sq_nonneg ‖w‖]
      exact le_of_mul_le_mul_right hh hwpos
  · have h := norm_sub_norm_le (t • A) G
    rw [norm_sub_rev (t • A) G, norm_smul] at h
    have hlarge : (6 / 5 : ℝ) * ‖w‖ < ‖t‖ * ‖A‖ := lt_of_not_ge hsmall
    linarith only [hlarge, h, hG_upper, norm_nonneg w]

private lemma admissible_swap {d : ℕ} {ν : ℝ} {φ : Space d → ℝ} {c₁ c₂ : Space d}
    (hφ : Admissible ν φ c₁ c₂) : Admissible ν φ c₂ c₁ := by
  unfold Admissible at hφ ⊢
  dsimp only at hφ ⊢
  rw [union_comm (ball c₂ (capRadius ν)) (ball c₁ (capRadius ν)),
    norm_sub_rev (fderiv ℝ φ c₂) (fderiv ℝ φ c₁)]
  obtain ⟨hC, hg, hh, hhigh, hgap, hmax, hsep⟩ := hφ
  refine ⟨hC, hg, hh, hhigh, hgap, hmax, fun u hu v hv => ?_⟩
  rw [norm_sub_rev (fderiv ℝ φ u) (fderiv ℝ φ v)]
  exact hsep v hv u hu

theorem result : OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro d hd ν hν φ c₁ c₂ hφ
  change Admissible ν φ c₁ c₂ at hφ
  have h := pair_geometry hd hν hφ
  have hswap := admissible_swap hφ
  have hs := pair_geometry hd hν hswap
  exact ⟨h, transverse_fiber hd hφ h, transverse_fiber hd hswap hs⟩

end OMA.P_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3

theorem OMA.solution : OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := OMA.P_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3.result
