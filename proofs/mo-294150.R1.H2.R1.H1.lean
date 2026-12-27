import OMAReductions.R_mo_294150_R1_H2_R1
import Mathlib

open Filter Topology
open OMA.S_mo_294150 (ClosedRiemannian Alexandrov BundlesOver)

private lemma subsingleton_of_closedRiemannian_zero
    {Y : Type} [MetricSpace Y] (hY : ClosedRiemannian 0 Y) : Subsingleton Y := by
  obtain ⟨hmid, A, _, hriem, _⟩ := hY
  have hdisc : ∀ y : Y, IsOpen ({y} : Set Y) := by
    intro y
    have hy : y ∈ (A y).source := hriem.1 y
    have heq : (A y).source = {y} := by
      ext z
      constructor
      · intro hz
        have hsub : A y z = A y y := Subsingleton.elim _ _
        exact (A y).injOn hz hy hsub
      · rintro rfl; exact hy
    rw [← heq]
    exact (A y).open_source
  refine ⟨fun x y => ?_⟩
  by_contra hxy
  have hpos : 0 < dist x y := dist_pos.mpr hxy
  obtain ⟨ε, hεpos, hε⟩ := Metric.isOpen_iff.mp (hdisc x) x rfl
  have hstep : ∀ k : ℕ, ∃ z : Y, dist x z = dist x y / 2 ^ k := by
    intro k
    induction k with
    | zero => exact ⟨y, by simp⟩
    | succ k ih =>
      obtain ⟨z, hz⟩ := ih
      obtain ⟨w, hw1, _⟩ := hmid x z
      refine ⟨w, ?_⟩
      rw [hw1, hz, pow_succ, div_div]
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hεpos hpos) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨z, hz⟩ := hstep k
  have hlt : dist x z < ε := by
    rw [hz]
    have h1 : (1 / 2 : ℝ) ^ k = (2 ^ k : ℝ)⁻¹ := by simp [one_div, inv_pow]
    rw [h1] at hk
    have h2 : dist x y * (2 ^ k : ℝ)⁻¹ < ε := by
      calc dist x y * (2 ^ k : ℝ)⁻¹
          = (2 ^ k : ℝ)⁻¹ * dist x y := mul_comm _ _
        _ < (ε / dist x y) * dist x y := mul_lt_mul_of_pos_right hk hpos
        _ = ε := div_mul_cancel₀ ε hpos.ne'
    simpa [div_eq_mul_inv] using h2
  have hzx : z = x := hε (by rwa [Metric.mem_ball, dist_comm])
  rw [hzx, dist_self] at hz
  have : 0 < dist x y / 2 ^ k := div_pos hpos (by positivity)
  linarith

private lemma bundlesOver_of_subsingleton
    {X Y : Type} [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y]
    (hsub : Subsingleton Y) : BundlesOver X Y := by
  let y₀ : Y := Classical.arbitrary Y
  let f : X → Y := fun _ => y₀
  have hsurj : Function.Surjective f := fun y =>
    ⟨Classical.arbitrary X, hsub.elim y₀ y⟩
  refine ⟨f, continuous_const, hsurj, X, inferInstance, fun y => ?_⟩
  let t : Bundle.Trivialization X f :=
    { toFun := fun x => (y₀, x)
      invFun := fun p => p.2
      source := Set.univ
      target := Set.univ
      map_source' := fun _ _ => Set.mem_univ _
      map_target' := fun _ _ => Set.mem_univ _
      left_inv' := fun _ _ => rfl
      right_inv' := fun p _ => Prod.ext (hsub.elim y₀ p.1) rfl
      open_source := isOpen_univ
      open_target := isOpen_univ
      continuousOn_toFun := (continuous_const.prodMk continuous_id).continuousOn
      continuousOn_invFun := continuous_snd.continuousOn
      baseSet := Set.univ
      open_baseSet := isOpen_univ
      source_eq := by simp
      target_eq := by simp
      proj_toFun := fun _ _ => rfl }
  exact ⟨t, Set.mem_univ y⟩

theorem OMA.solution : OMA.R_mo_294150_R1_H2_R1.H1 := by
  intro _ _ _ Y _ _ _ hY X _ _ _ _ _
  have hsub := subsingleton_of_closedRiemannian_zero hY
  exact Eventually.of_forall fun i => bundlesOver_of_subsingleton hsub
