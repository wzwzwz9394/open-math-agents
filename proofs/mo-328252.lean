import OMAStatements.S_mo_328252
import Mathlib

-- Credit: @BeiningWu
-- Source: https://mathoverflow.net/questions/328252
-- The natural map at exponent 1/2 misses the distance function.
-- A tensor in the image has a vanishing normalized mixed increment
-- at the diagonal. Distance has normalized mixed increment -2.

open OMA.S_mo_328252 Filter
open scoped TensorProduct Topology NNReal

namespace HolderCounterexample328252

private noncomputable def jump {X : Type} [MetricSpace X] (x y : X) :
    LittleSpace (1 / 2) X →ₗ[ℝ] ℝ :=
  evalAt (α := 1 / 2) x - evalAt (α := 1 / 2) y

private noncomputable def mixed {X : Type} [MetricSpace X] (x y : X) :
    AlgebraicTensor (1 / 2) X X →ₗ[ℝ] ℝ :=
  TensorPair (jump x y) (jump x y)

set_option maxHeartbeats 800000 in
private theorem mixed_small {X : Type} [MetricSpace X]
    (z : AlgebraicTensor (1 / 2) X X) (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : X, dist x y < δ → |mixed x y z| ≤ ε * dist x y := by
  revert ε
  induction z using TensorProduct.induction_on with
  | zero =>
    intro ε he
    refine ⟨1, one_pos, fun x y _ => ?_⟩
    rw [map_zero, abs_zero]
    exact mul_nonneg he.le dist_nonneg
  | tmul f g =>
    intro ε he
    have hf : Little (1 / 2) f.val := f.property
    have hg : Little (1 / 2) g.val := g.property
    obtain ⟨a, ha, hfa⟩ := hf ε he
    obtain ⟨b, hb, hgb⟩ := hg 1 one_pos
    refine ⟨min a b, lt_min ha hb, fun x y hxy => ?_⟩
    have h₁ := hfa x y (lt_of_lt_of_le hxy (min_le_left a b))
    have h₂ := hgb x y (lt_of_lt_of_le hxy (min_le_right a b))
    have hs : dist x y ^ ((1 / 2 : NNReal) : ℝ) = Real.sqrt (dist x y) :=
      (Real.sqrt_eq_rpow _).symm
    rw [hs] at h₁ h₂
    rw [one_mul] at h₂
    change |(f.val x - f.val y) * (g.val x - g.val y)| ≤ ε * dist x y
    rw [abs_mul]
    calc
      _ ≤ ε * Real.sqrt (dist x y) * Real.sqrt (dist x y) :=
        mul_le_mul h₁ h₂ (abs_nonneg _) (mul_nonneg he.le (Real.sqrt_nonneg _))
      _ = ε * dist x y := by
        rw [mul_assoc, Real.mul_self_sqrt (dist_nonneg : 0 ≤ dist x y)]
  | add u v hu hv =>
    intro ε he
    obtain ⟨a, ha, hua⟩ := hu (ε / 2) (half_pos he)
    obtain ⟨b, hb, hvb⟩ := hv (ε / 2) (half_pos he)
    refine ⟨min a b, lt_min ha hb, fun x y hxy => ?_⟩
    rw [map_add]
    calc
      _ ≤ |mixed x y u| + |mixed x y v| := abs_add_le _ _
      _ ≤ ε / 2 * dist x y + ε / 2 * dist x y :=
        add_le_add (hua x y (lt_of_lt_of_le hxy (min_le_left a b)))
          (hvb x y (lt_of_lt_of_le hxy (min_le_right a b)))
      _ = ε * dist x y := by ring

private theorem jump_scaled_dual {X : Type} [MetricSpace X] (x y : X)
    (hd : 0 < dist x y) : DualUnit ((Real.sqrt (dist x y))⁻¹ • jump x y) := by
  intro f C hf _
  have hs : 0 < Real.sqrt (dist x y) := Real.sqrt_pos.2 hd
  have hp : dist x y ^ ((1 / 2 : NNReal) : ℝ) = Real.sqrt (dist x y) :=
    (Real.sqrt_eq_rpow _).symm
  have h := hf.dist_le x y
  rw [Real.dist_eq, hp] at h
  change |(Real.sqrt (dist x y))⁻¹ * (f.val x - f.val y)| ≤ (C : ℝ)
  rw [abs_mul, abs_of_pos (inv_pos.mpr hs), mul_comm, ← div_eq_mul_inv, div_le_iff₀ hs]
  exact h

private theorem jump_pair_scale {X : Type} [MetricSpace X] (x y : X) (c : ℝ)
    (z : AlgebraicTensor (1 / 2) X X) :
    TensorPair (c • jump x y) (c • jump x y) z = c ^ 2 * mixed x y z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, mul_zero]
  | tmul f g =>
    change c * jump x y f * (c * jump x y g) = c ^ 2 * (jump x y f * jump x y g)
    ring
  | add u v hu hv => rw [map_add, map_add, hu, hv, mul_add]

private theorem mixed_bound {X : Type} [MetricSpace X]
    {z : AlgebraicTensor (1 / 2) X X} (hz : EpsBound 1 z)
    (x y : X) (hd : 0 < dist x y) : |mixed x y z| ≤ dist x y := by
  have hu := jump_scaled_dual x y hd
  have h := hz _ _ hu hu
  rw [jump_pair_scale, inv_pow, Real.sq_sqrt hd.le, abs_mul, abs_of_pos (inv_pos.mpr hd),
    mul_comm, ← div_eq_mul_inv, div_le_iff₀ hd, one_mul] at h
  exact h

private theorem distance_little (X : Type) [MetricSpace X] :
    Little (1 / 2) (fun p : X × X => dist p.1 p.2) := by
  intro ε hε
  refine ⟨(ε / 2) ^ 2, by positivity, fun x y hxy => ?_⟩
  have h := dist_dist_dist_le x.1 x.2 y.1 y.2
  rw [Real.dist_eq] at h
  have h₁ : dist x.1 y.1 ≤ dist x y := by
    rw [Prod.dist_eq]
    exact le_max_left _ _
  have h₂ : dist x.2 y.2 ≤ dist x y := by
    rw [Prod.dist_eq]
    exact le_max_right _ _
  have hs : Real.sqrt (dist x y) ≤ ε / 2 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hxy.le⟩
  have ht := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (dist x y))
  rw [Real.mul_self_sqrt dist_nonneg] at ht
  have half : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
  rw [half, ← Real.sqrt_eq_rpow]
  calc
    _ ≤ dist x y + dist x y := h.trans (add_le_add h₁ h₂)
    _ ≤ ε / 2 * Real.sqrt (dist x y) + ε / 2 * Real.sqrt (dist x y) := add_le_add ht ht
    _ = _ := by ring

private theorem close_pair (δ : ℝ) (hδ : 0 < δ) :
    ∃ x y : ↥(closure (Metric.ball (0 : Euclidean 1) 1)), 0 < dist x y ∧ dist x y < δ := by
  let r := min δ 1 / 2
  have hm : 0 < min δ 1 := lt_min hδ one_pos
  have hr : 0 < r := half_pos hm
  have hrδ : r < δ := lt_of_lt_of_le (half_lt_self hm) (min_le_left _ _)
  have hr₁ : r < 1 := lt_of_lt_of_le (half_lt_self hm) (min_le_right _ _)
  let v : Euclidean 1 := PiLp.single (β := fun _ : Fin 1 => ℝ) 2 0 r
  have hv : dist v 0 = r := by
    simp only [v, dist_zero_right, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos hr]
  have hv' : v ∈ closure (Metric.ball 0 1) :=
    subset_closure (Metric.mem_ball.mpr (hv.trans_lt hr₁))
  have h₀ : (0 : Euclidean 1) ∈ closure (Metric.ball 0 1) :=
    subset_closure (Metric.mem_ball_self one_pos)
  refine ⟨⟨v, hv'⟩, ⟨0, h₀⟩, ?_⟩
  change 0 < dist v 0 ∧ dist v 0 < δ
  rw [hv]
  exact ⟨hr, hrδ⟩

-- The two-point functionals refer only to the four scalar evaluations,
-- so convergence of the latter suffices when passing to the limit.
set_option maxHeartbeats 800000 in
private theorem mixed_expansion {X : Type} [MetricSpace X] (x y : X)
    (z : AlgebraicTensor (1 / 2) X X) :
    mixed x y z =
      (TensorPair (evalAt x) (evalAt x) z - TensorPair (evalAt x) (evalAt y) z) -
      (TensorPair (evalAt y) (evalAt x) z - TensorPair (evalAt y) (evalAt y) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul f g =>
    change (f.val x - f.val y) * (g.val x - g.val y) =
      (f.val x * g.val x - f.val x * g.val y) - (f.val y * g.val x - f.val y * g.val y)
    ring
  | add u v hu hv =>
    simp only [map_add, hu, hv]
    ring

set_option maxHeartbeats 800000 in
private theorem distance_obstruction {X : Type} [MetricSpace X]
    (hp : ∀ δ : ℝ, 0 < δ → ∃ x y : X, 0 < dist x y ∧ dist x y < δ) :
    ¬ InInjectiveCompletion (1 / 2) (fun p : X × X => dist p.1 p.2) := by
  rintro ⟨z, hc, hev⟩
  obtain ⟨N, hN⟩ := hc 1 one_pos
  obtain ⟨δ, hδ, hs⟩ := mixed_small (z N) (1 / 2) (by norm_num)
  obtain ⟨x, y, hd, hxy⟩ := hp δ hδ
  have ht : Tendsto (fun n => mixed x y (z n)) atTop
      (𝓝 ((dist x x - dist x y) - (dist y x - dist y y))) := by
    simp only [mixed_expansion]
    exact ((hev x x).sub (hev x y)).sub ((hev y x).sub (hev y y))
  have hlim : |((dist x x - dist x y) - (dist y x - dist y y)) -
      mixed x y (z N)| ≤ dist x y := by
    have htN : Tendsto (fun _ : ℕ => mixed x y (z N)) atTop (𝓝 (mixed x y (z N))) :=
      tendsto_const_nhds
    apply le_of_tendsto (ht.sub htN).abs
    filter_upwards [eventually_ge_atTop N] with n hn
    have hb := mixed_bound (hN n hn N le_rfl) x y hd
    rw [map_sub] at hb
    exact hb
  rw [dist_self, dist_self, dist_comm y x] at hlim
  have h₁ := (abs_le.mp hlim).1
  have h₂ := (abs_le.mp (hs x y hxy)).1
  linarith only [h₁, h₂, hd]

end HolderCounterexample328252

open HolderCounterexample328252

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_328252.main) := by
  intro h
  let U := Metric.ball (0 : Euclidean 1) 1
  have h₀ : U.Nonempty := ⟨0, Metric.mem_ball_self one_pos⟩
  have ho : IsOpen U := Metric.isOpen_ball
  have hb : Bornology.IsBounded U := Metric.isBounded_ball
  refine distance_obstruction close_pair ?_
  exact h 1 1 one_pos one_pos U U ho ho h₀ h₀ hb hb (1 / 2)
    (by norm_num) (by norm_num) (fun p => dist p.1 p.2) (distance_little (↥(closure U)))
