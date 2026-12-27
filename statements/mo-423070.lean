import Mathlib

namespace OMA.S_mo_423070

open Filter Topology

/-- 闭单位圆盘上 Tate 代数的系数空间。 -/
def tate (p : ℕ) [Fact p.Prime] : Submodule ℚ_[p] (ℕ → ℚ_[p]) where
  carrier := {a | Tendsto a atTop (𝓝 0)}
  zero_mem' := tendsto_const_nhds
  add_mem' := by
    intro a b ha hb
    change Tendsto a atTop (𝓝 0) at ha
    change Tendsto b atTop (𝓝 0) at hb
    change Tendsto (fun n => a n + b n) atTop (𝓝 0)
    simpa only [add_zero] using ha.add hb
  smul_mem' := by
    intro c a ha
    change Tendsto a atTop (𝓝 0) at ha
    change Tendsto (fun n => c * a n) atTop (𝓝 0)
    simpa only [mul_zero] using ha.const_mul c

/-- 以 dx 为基识别一阶微分形式后，de Rham 微分作用在系数上的公式。 -/
noncomputable def differential (p : ℕ) [Fact p.Prime] : tate p →ₗ[ℚ_[p]] tate p where
  toFun f := ⟨fun n => ((n + 1 : ℕ) : ℚ_[p]) * f.val (n + 1), by
    have hf : Tendsto f.val atTop (𝓝 0) := f.property
    change Tendsto _ atTop (𝓝 0)
    refine squeeze_zero_norm (a := fun n => ‖f.val (n + 1)‖) (fun n => ?_) ?_
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (IsUltrametricDist.norm_natCast_le_one ℚ_[p] _)
    · exact tendsto_zero_iff_norm_tendsto_zero.mp (hf.comp (tendsto_add_atTop_nat 1))⟩
  map_add' f g := Subtype.ext (funext fun n => mul_add _ _ _)
  map_smul' c f := Subtype.ext (funext fun n => mul_left_comm _ _ _)

/-- 在某个半径严格大于 1 的圆盘上收敛的级数。 -/
def dagger (p : ℕ) [Fact p.Prime] : Set (tate p) :=
  {f | ∃ r : ℝ, 1 < r ∧ Tendsto (fun n => ‖f.val n‖ * r ^ n) atTop (𝓝 0)}

/-- 仿射直线的两个系数模型。超收敛复形的一阶上同调为零，
而闭单位圆盘复形的一阶上同调在 ℚ_[p] 上无限维。 -/
theorem main : ∀ (p : ℕ) [Fact p.Prime],
    differential p '' dagger p = dagger p ∧
    ¬ FiniteDimensional ℚ_[p] ((tate p) ⧸ LinearMap.range (differential p)) := by sorry

end OMA.S_mo_423070
