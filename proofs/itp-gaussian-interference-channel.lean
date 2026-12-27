import OMAStatements.S_itp_gaussian_interference_channel

/-!
# 高斯 Han–Kobayashi 区域的反例

本文件改编自 Robin Wydaeghe 的 Noiseberg 形式化证明。
*A counterexample to the conjectured optimality of Gaussian Han–Kobayashi coding*
https://arxiv.org/abs/2612.24778
https://robinwydaeghe.com/gaussian-hk/gaussian-hk-proof.zip (v2)
https://doi.org/10.5281/zenodo.25236297

这里按依赖顺序合并各模块，直接使用 OMA 的速率区域和噪声密度定义。
展开局部算术策略，限定计算所需的资源选项，最后直接对上游命题构造反证。

两个交叉增益都为 √(1/2)，功率预算分别为 512000 和 6400。
对三个和速率约束的非负线性组合建立关于两路总功率的仿射上界。
逐相平均后，这个界对整个高斯区域的闭包仍成立。
采用包含非高斯输入的三相编码，所得可达和速率高出该界 4921 / 10^18 nats。
-/

section PrivateSquare

/-!
The private square in the finite Gaussian comparison (Sprint 71).
Here X = 1/(1+u/2) and Y = 1/(1+v/2). The bound on the product follows
from an explicit decomposition of its slack. No extremum argument is needed.
-/

namespace Noiseberg

open Real

/-- The two private factors have product at most 3/2 on the upper square. -/
theorem privateSquare_product {X Y : ℝ} (hX : 1 / 2 ≤ X) (hX' : X ≤ 1)
    (hY : 1 / 2 ≤ Y) (hY' : Y ≤ 1) :
    (Y + 2 * X * (1 - Y)) * (X + 2 * Y * (1 - X)) ≤ 3 / 2 := by
  have hx := sub_nonneg.mpr hX'
  have hy := sub_nonneg.mpr hY'
  have hxy : (1 - X) * (1 - Y) ≤ (1 / 2 : ℝ) * (1 / 2) :=
    mul_le_mul (by linarith) (by linarith) hy (by norm_num)
  have hc : 0 ≤ 1 / 2 - (1 - X) * (1 - Y) := by linarith only [hxy]
  have hx2 : 0 ≤ 2 * X - 1 := by linarith
  have hy2 : 0 ≤ 2 * Y - 1 := by linarith
  apply sub_nonneg.mp
  calc
    0 ≤ 2 * ((1 - X) * (1 - Y)) + (2 * X - 1) * (2 * Y - 1) *
        (1 / 2 - (1 - X) * (1 - Y)) := by positivity
    _ = 3 / 2 - (Y + 2 * X * (1 - Y)) * (X + 2 * Y * (1 - X)) := by ring

/-- The second log is nonnegative, so its weight can be increased to one. -/
theorem privateSquare_log {X Y β : ℝ} (hX : 1 / 2 ≤ X) (hX' : X ≤ 1)
    (hY : 1 / 2 ≤ Y) (hY' : Y ≤ 1) (hβ : β ≤ 1) :
    log (Y + 2 * X * (1 - Y)) + β * log (X + 2 * Y * (1 - X)) ≤
      log (3 / 2) := by
  have hB : 1 ≤ Y + 2 * X * (1 - Y) := by
    linarith only [mul_nonneg (show 0 ≤ 2 * X - 1 by linarith) (sub_nonneg.mpr hY')]
  have hC : 1 ≤ X + 2 * Y * (1 - X) := by
    linarith only [mul_nonneg (show 0 ≤ 2 * Y - 1 by linarith) (sub_nonneg.mpr hX')]
  have hB' := lt_of_lt_of_le zero_lt_one hB
  have hC' := lt_of_lt_of_le zero_lt_one hC
  refine le_trans (add_le_add le_rfl (mul_le_of_le_one_left (log_nonneg hC) hβ)) ?_
  rw [← log_mul hB'.ne' hC'.ne']
  exact log_le_log (mul_pos hB' hC') (privateSquare_product hX hX' hY hY')

/-- The change of coordinates takes the private interval [0,2] into [1/2,1]. -/
theorem privateSquare_recip {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 2) :
    1 / 2 ≤ 1 / (1 + u / 2) ∧ 1 / (1 + u / 2) ≤ 1 := by
  have hd : 0 < 1 + u / 2 := by positivity
  constructor
  · rw [le_div_iff₀ hd]
    linarith
  · rw [div_le_iff₀ hd]
    linarith

theorem privateFactor_eq {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (1 + v / (1 + u / 2)) / (1 + v / 2) =
      1 / (1 + v / 2) + 2 * (1 / (1 + u / 2)) * (1 - 1 / (1 + v / 2)) := by
  have hu' : 0 < 1 + u / 2 := by positivity
  have hv' : 0 < 1 + v / 2 := by positivity
  field_simp
  ring

/-- The weighted private increments in the original power coordinates. -/
theorem privateSquare_power_log {u v β : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 2)
    (hv : 0 ≤ v) (hv' : v ≤ 2) (hβ : β ≤ 1) :
    log ((1 + v / (1 + u / 2)) / (1 + v / 2)) +
      β * log ((1 + u / (1 + v / 2)) / (1 + u / 2)) ≤ log (3 / 2) := by
  obtain ⟨hX, hX'⟩ := privateSquare_recip hu hu'
  obtain ⟨hY, hY'⟩ := privateSquare_recip hv hv'
  rw [privateFactor_eq hu hv, privateFactor_eq hv hu]
  exact privateSquare_log hX hX' hY hY' hβ

/-- Bound the D row by the sum of the two output logs. This holds on the
entire feasible power domain, even outside the private square. -/
theorem privateRowD_le {p q u v : ℝ} (hu : 0 ≤ u) (hup : u ≤ p)
    (hv : 0 ≤ v) (hvq : v ≤ q) :
    log (((1 + u + q / 2) * (1 + v + p / 2)) / ((1 + u / 2) * (1 + v / 2))) ≤
      log (1 + p + q / 2) + log (1 + p / 2 + q) := by
  have hp := hu.trans hup
  have hq := hv.trans hvq
  have hA : 0 < 1 + p + q / 2 := by positivity
  have hN : 0 < 1 + p / 2 + q := by positivity
  rw [← log_mul hA.ne' hN.ne']
  apply log_le_log (by positivity)
  have hden : 1 ≤ (1 + u / 2) * (1 + v / 2) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  refine (div_le_self (by positivity) hden).trans ?_
  exact mul_le_mul (by linarith) (by linarith) (by positivity) hA.le

private theorem log_tangent_bound {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    log x ≤ log a + (x - a) / a := by
  have h := log_le_sub_one_of_pos (div_pos hx ha)
  rw [log_div hx.ne' ha.ne'] at h
  rw [sub_div, div_self ha.ne']
  linarith

/-- The symbolic surplus estimate from the independent finite audit.
A₀ and N₀ are the base outputs. V₀ and Vd₀ are the base private increment
and its nonnegative slope. The subtracted expression is the output and
private tangent, written before grouping the two prices. -/
theorem privateSquare_surplus {p q u v β η H A₀ N₀ p₀ V₀ Vd₀ : ℝ}
    (hu : 0 ≤ u) (hup : u ≤ p) (hu' : u ≤ 2)
    (hv : 0 ≤ v) (hvq : v ≤ q) (hv' : v ≤ 2)
    (hH : p + q ≤ H) (hβ : 0 ≤ β) (hβ' : β ≤ 1) (hη : 0 ≤ η)
    (hA₀ : 0 < A₀) (hN₀ : 0 < N₀) (hVd : 0 ≤ Vd₀) :
    let A := 1 + p + q / 2
    let N := 1 + p / 2 + q
    let S := log A + log ((1 + v / (1 + u / 2)) / (1 + v / 2))
    let T := log N + log ((1 + u / (1 + v / 2)) / (1 + u / 2))
    let D := log (((1 + u + q / 2) * (1 + v + p / 2)) / ((1 + u / 2) * (1 + v / 2)))
    let plane := (1 + η) * (log A₀ + (A - A₀) / A₀) +
      β * (log N₀ + (N - N₀) / N₀ + V₀ + Vd₀ * (p - p₀))
    S + β * T + η * D - plane ≤ log (3 / 2) - β * V₀ + β * p₀ * Vd₀ + η * log (1 + H) := by
  dsimp only
  have hp := hu.trans hup
  have hq := hv.trans hvq
  have hA : 0 < 1 + p + q / 2 := by positivity
  have hN : 0 < 1 + p / 2 + q := by positivity
  have hNH : log (1 + p / 2 + q) ≤ log (1 + H) :=
    log_le_log hN (by linarith)
  linarith only [privateSquare_power_log hu hu' hv hv' hβ',
    mul_le_mul_of_nonneg_left (privateRowD_le hu hup hv hvq) hη,
    mul_le_mul_of_nonneg_left (log_tangent_bound hA hA₀) (show 0 ≤ 1 + η by positivity),
    mul_le_mul_of_nonneg_left (log_tangent_bound hN hN₀) hβ,
    mul_le_mul_of_nonneg_left hNH hη, mul_nonneg (mul_nonneg hβ hVd) hp]

/-- Doubled-nat Gaussian objective with general weights on the S and T rows.
The two weights make the interchange of senders explicit. -/
noncomputable def privateScore (p q u v a b η : ℝ) : ℝ :=
  a * (log (1 + p + q / 2) + log ((1 + v / (1 + u / 2)) / (1 + v / 2))) +
  b * (log (1 + q + p / 2) + log ((1 + u / (1 + v / 2)) / (1 + u / 2))) +
  η * log (((1 + u + q / 2) * (1 + v + p / 2)) / ((1 + u / 2) * (1 + v / 2)))

theorem privateScore_swap (p q u v a b η : ℝ) :
    privateScore p q u v a b η = privateScore q p v u b a η := by
  unfold privateScore
  rw [mul_comm (1 + u + q / 2) (1 + v + p / 2), mul_comm (1 + u / 2) (1 + v / 2)]
  ring

private theorem log_gain {x y t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : x ≤ y * (1 + t)) : log x ≤ log y + t := by
  have hh : (x - y) / y ≤ t := (div_le_iff₀ hy).mpr (by linarith)
  exact (log_tangent_bound hx hy).trans (add_le_add le_rfl hh)

/-- Replacing v by zero loses at most v/(2+v) in the D row. -/
private theorem axis_D {p q u v : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    log (((1 + u + q / 2) * (1 + v + p / 2)) / ((1 + u / 2) * (1 + v / 2))) ≤
      log (((1 + u + q / 2) * (1 + 0 + p / 2)) / ((1 + u / 2) * (1 + 0 / 2))) +
        v / (2 + v) := by
  apply log_gain (by positivity) (by positivity)
  rw [← div_mul_div_comm, ← div_mul_div_comm, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : (1 + v + p / 2) / (1 + v / 2) =
      1 + p / 2 + (1 - p / 2) * (v / (2 + v)) := by
    have h₁ : 0 < 1 + v / 2 := by positivity
    have h₂ : 0 < 2 + v := by positivity
    field_simp
    ring
  rw [he]
  simp only [add_zero, zero_div, div_one]
  linarith only [mul_nonneg hp (show 0 ≤ v / (2 + v) by positivity)]

/-- If u is at least two, the gain in the second private increment on
setting v to zero is at least v/(2(2+v)). -/
private theorem axis_C {u v : ℝ} (hu : 2 ≤ u) (hv : 0 ≤ v) :
    log ((1 + u / (1 + v / 2)) / (1 + u / 2)) ≤
      log ((1 + u) / (1 + u / 2)) + -(v / (2 + v) / 2) := by
  have hu₀ : 0 ≤ u := by linarith
  apply log_gain (by positivity) (by positivity)
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he : u / (1 + v / 2) = u * (1 - v / (2 + v)) := by
    have h₁ : 0 < 1 + v / 2 := by positivity
    have h₂ : 0 < 2 + v := by positivity
    field_simp
    ring
  rw [he]
  linarith only [mul_nonneg (show 0 ≤ u - 1 by linarith) (show 0 ≤ v / (2 + v) by positivity)]

/-- A direct endpoint comparison, valid even at a cap. The displacement
v/(2+v) is exactly 1-Y. Thus no derivative at a boundary is required. -/
theorem privateScore_drop_v {p q u v a b η : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hu : 2 ≤ u) (hv : 0 < v) (ha : 0 ≤ a) (hη : 0 ≤ η) (hb : 2 * η < b) :
    privateScore p q u v a b η < privateScore p q u 0 a b η := by
  have hu₀ : 0 ≤ u := by linarith
  have hb₀ : 0 ≤ b := by linarith
  have hB : log ((1 + v / (1 + u / 2)) / (1 + v / 2)) ≤ 0 := by
    apply log_nonpos (by positivity)
    rw [div_le_iff₀ (by positivity : 0 < 1 + v / 2), one_mul]
    exact add_le_add le_rfl (div_le_div_of_nonneg_left hv.le (by norm_num) (by linarith))
  have hs : 0 < v / (2 + v) := by positivity
  have hd := axis_D hp hq hu₀ hv.le
  unfold privateScore
  simp only [add_zero, zero_div, div_one, log_one] at hd ⊢
  linarith only [mul_nonpos_of_nonneg_of_nonpos ha hB,
    mul_le_mul_of_nonneg_left (axis_C hu hv.le) hb₀, mul_le_mul_of_nonneg_left hd hη,
    mul_pos (sub_pos.mpr hb) hs]

theorem privateScore_drop_u {p q u v a b η : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hu : 0 < u) (hv : 2 ≤ v) (hb : 0 ≤ b) (hη : 0 ≤ η) (ha : 2 * η < a) :
    privateScore p q u v a b η < privateScore p q 0 v a b η := by
  rw [privateScore_swap p q u v, privateScore_swap p q 0 v]
  exact privateScore_drop_v hq hp hv hu hb hη ha

/-- At fixed totals any maximizer lies on a private axis or in the square.
The only comparisons used are with feasible points having one private power zero. -/
theorem privateScore_axis_or_square {p q u v β η : ℝ}
    (hu : 0 ≤ u) (hup : u ≤ p) (hv : 0 ≤ v) (hvq : v ≤ q)
    (hη : 0 ≤ η) (hβ : 2 * η < β) (hβ' : β ≤ 1)
    (h₁ : privateScore p q u 0 1 β η ≤ privateScore p q u v 1 β η)
    (h₂ : privateScore p q 0 v 1 β η ≤ privateScore p q u v 1 β η) :
    u = 0 ∨ v = 0 ∨ (u ≤ 2 ∧ v ≤ 2) := by
  have hp := hu.trans hup
  have hq := hv.trans hvq
  rcases hu.eq_or_lt with h | hu'
  · exact Or.inl h.symm
  rcases hv.eq_or_lt with h | hv'
  · exact Or.inr (Or.inl h.symm)
  refine Or.inr (Or.inr ⟨le_of_not_gt fun h => ?_, le_of_not_gt fun h => ?_⟩)
  · exact (privateScore_drop_v hp hq h.le hv' zero_le_one hη hβ).not_ge h₁
  · exact (privateScore_drop_u hp hq hu' h.le (by linarith) hη (hβ.trans_le hβ')).not_ge h₂

/-- A coarse rational estimate suffices on the private square. The main log
difference is at most 2 log(87/100), and 2000001 is less than 2^21. -/
theorem privateSquare_margin {β η p₀ : ℝ} (hβ : 999 / 1000 ≤ β) (hβ' : β ≤ 1)
    (hη : 0 ≤ η) (hη' : η ≤ 1 / 3000) (hp : 500000 ≤ p₀) :
    log (3 / 2) - β * log ((1 + p₀) / (1 + p₀ / 2)) +
      β * p₀ * (1 / ((1 + p₀) * (2 + p₀))) + η * log (1 + 2000000) < -(1 / 4) := by
  have hp₀ : 0 ≤ p₀ := by linarith
  have hd : 0 < 1 + p₀ / 2 := by positivity
  let r := (1 + p₀) / (1 + p₀ / 2)
  have hr : 0 < r := by unfold r; positivity
  have hr₁ : 199 / 100 ≤ r := by
    unfold r
    rw [le_div_iff₀ hd]
    linarith
  have hr₂ : r ≤ 2 := by
    unfold r
    rw [div_le_iff₀ hd]
    linarith
  have hlog : log r ≤ 1 := by linarith only [log_le_sub_one_of_pos hr, hr₂]
  have hmain : log (3 / 2) - log r ≤ -(26 / 100) := by
    have h := log_le_log (by norm_num : (0 : ℝ) < 3 / 2)
      (show 3 / 2 ≤ (87 / 100 : ℝ) ^ 2 * r by linarith only [hr₁])
    rw [log_mul (by norm_num) hr.ne', log_pow] at h
    simp only [Nat.cast_ofNat] at h
    linarith only [h, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 87 / 100)]
  have hbudget : log (1 + 2000000) ≤ 21 := by
    have h := log_le_log (by norm_num : (0 : ℝ) < 1 + 2000000)
      (show (1 : ℝ) + 2000000 ≤ 2 ^ 21 by norm_num)
    rw [log_pow] at h
    simp only [Nat.cast_ofNat] at h
    linarith only [h, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hderiv : β * p₀ * (1 / ((1 + p₀) * (2 + p₀))) ≤ 1 / 100000 := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity : 0 < (1 + p₀) * (2 + p₀))]
    linarith only [mul_le_of_le_one_left hp₀ hβ', mul_le_mul_of_nonneg_right hp hp₀, hp]
  have hw : log (3 / 2) - β * log r ≤ -(26 / 100) + 1 / 1000 := by
    linarith only [hmain, hβ, mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr hβ')]
  have he : η * log (1 + 2000000) ≤ 21 / 3000 := by
    exact (mul_le_mul_of_nonneg_left hbudget hη).trans (by linarith only [hη'])
  exact lt_of_le_of_lt (add_le_add (add_le_add hw hderiv) he) (by norm_num)

/-- Tangent of the first cap at the base totals. -/
noncomputable def privatePlane (p q β η p₀ q₀ : ℝ) : ℝ :=
  let A₀ := 1 + p₀ + q₀ / 2
  let N₀ := 1 + p₀ / 2 + q₀
  let V₀ := log ((1 + p₀) / (1 + p₀ / 2))
  let Vd₀ := 1 / ((1 + p₀) * (2 + p₀))
  (1 + η) * (log A₀ + (1 + p + q / 2 - A₀) / A₀) +
    β * (log N₀ + (1 + p / 2 + q - N₀) / N₀ + V₀ + Vd₀ * (p - p₀))

/-- For the finite audit, every feasible state in the square falls strictly
below the base tangent by more than 1/4 in the priced doubled-nat objective.
Only coarse bounds on the base point and weights are needed. -/
theorem privateSquare_finite {p q u v β η p₀ q₀ : ℝ}
    (hu : 0 ≤ u) (hup : u ≤ p) (hu' : u ≤ 2)
    (hv : 0 ≤ v) (hvq : v ≤ q) (hv' : v ≤ 2)
    (hH : p + q ≤ 2000000) (hβ : 999 / 1000 ≤ β) (hβ' : β ≤ 1)
    (hη : 0 ≤ η) (hη' : η ≤ 1 / 3000) (hp : 500000 ≤ p₀) (hq : 0 ≤ q₀) :
    privateScore p q u v 1 β η - privatePlane p q β η p₀ q₀ < -(1 / 4) := by
  have hp₀ : 0 ≤ p₀ := by linarith
  dsimp only [privateScore, privatePlane]
  rw [one_mul, show 1 + q + p / 2 = 1 + p / 2 + q by ring]
  refine lt_of_le_of_lt ?_ (privateSquare_margin hβ hβ' hη hη' hp)
  exact privateSquare_surplus (A₀ := 1 + p₀ + q₀ / 2) (N₀ := 1 + p₀ / 2 + q₀)
    hu hup hu' hv hvq hv' hH (by linarith) hβ' hη (by positivity) (by positivity) (by positivity)

/-- Pointwise reduction to two axes. Given both axis bounds at these totals,
the same bound applies at every feasible private split. The comparison allows
any nonnegative slack on top of the plane. -/
theorem privateScore_reduce {p q u v β η p₀ q₀ L : ℝ}
    (hu : 0 ≤ u) (hup : u ≤ p) (hv : 0 ≤ v) (hvq : v ≤ q)
    (hH : p + q ≤ 2000000) (hβ : 999 / 1000 ≤ β) (hβ' : β ≤ 1)
    (hη : 0 ≤ η) (hη' : η ≤ 1 / 3000) (hp : 500000 ≤ p₀) (hq : 0 ≤ q₀)
    (hl : privatePlane p q β η p₀ q₀ ≤ L)
    (h₁ : privateScore p q u 0 1 β η ≤ L) (h₂ : privateScore p q 0 v 1 β η ≤ L) :
    privateScore p q u v 1 β η ≤ L := by
  by_contra! h
  rcases privateScore_axis_or_square hu hup hv hvq hη (by linarith) hβ'
      (h₁.trans h.le) (h₂.trans h.le) with hzero | hzero | ⟨hu', hv'⟩
  · subst u
    exact h.not_ge h₂
  · subst v
    exact h.not_ge h₁
  · linarith only [h, hl, privateSquare_finite hu hup hu' hv hvq hv' hH hβ hβ' hη hη' hp hq]

/-- For the base private increment, applying the log tangent leaves only
the square (p - p₀)^2 after clearing positive denominators. -/
theorem privateIncrement_tangent {p p₀ : ℝ} (hp : 0 ≤ p) (hp₀ : 0 ≤ p₀) :
    log ((1 + p) / (1 + p / 2)) ≤ log ((1 + p₀) / (1 + p₀ / 2)) +
      1 / ((1 + p₀) * (2 + p₀)) * (p - p₀) := by
  apply log_gain (by positivity) (by positivity)
  have h₁ : 0 < 1 + p / 2 := by positivity
  have h₂ : 0 < 1 + p₀ / 2 := by positivity
  have h₃ : 0 < 1 + p₀ := by positivity
  have h₄ : 0 < 2 + p₀ := by positivity
  field_simp
  linarith only [sq_nonneg (p - p₀)]

/-- Tangent at any nonnegative point for the cap with u = p, v = 0.
The row weights are arbitrary, so the swapped cap follows as well. -/
theorem privateScore_weighted_cap {p q a b η p₀ q₀ : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b) (hη : 0 ≤ η)
    (hp₀ : 0 ≤ p₀) (hq₀ : 0 ≤ q₀) :
    let A₀ := 1 + p₀ + q₀ / 2
    let N₀ := 1 + p₀ / 2 + q₀
    privateScore p q p 0 a b η ≤
      (a + η) * (log A₀ + (1 + p + q / 2 - A₀) / A₀) +
      b * (log N₀ + (1 + p / 2 + q - N₀) / N₀ + log ((1 + p₀) / (1 + p₀ / 2)) +
        1 / ((1 + p₀) * (2 + p₀)) * (p - p₀)) := by
  have hA : 0 < 1 + p + q / 2 := by positivity
  have hN : 0 < 1 + p / 2 + q := by positivity
  have hA₀ : 0 < 1 + p₀ + q₀ / 2 := by positivity
  have hN₀ : 0 < 1 + p₀ / 2 + q₀ := by positivity
  have hd : 0 < 1 + p / 2 := by positivity
  dsimp only [privateScore]
  simp only [add_zero, zero_div, div_one, mul_one, log_one,
    mul_div_cancel_right₀ _ hd.ne', show 1 + q + p / 2 = 1 + p / 2 + q by ring]
  linarith only [mul_le_mul_of_nonneg_left (log_tangent_bound hA hA₀)
      (show 0 ≤ a + η by positivity),
    mul_le_mul_of_nonneg_left (log_tangent_bound hN hN₀) hb,
    mul_le_mul_of_nonneg_left (privateIncrement_tangent hp hp₀) hb]

/-- The state with all of the first power private and none of the second
is below the same plane for arbitrary nonnegative totals. -/
theorem privateScore_base_cap {p q β η p₀ q₀ : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hβ : 0 ≤ β) (hη : 0 ≤ η)
    (hp₀ : 0 ≤ p₀) (hq₀ : 0 ≤ q₀) :
    privateScore p q p 0 1 β η ≤ privatePlane p q β η p₀ q₀ := by
  exact privateScore_weighted_cap hp hq zero_le_one hβ hη hp₀ hq₀

/-- At the reverse cap the output weights are β+η and 1, and the private
increment is evaluated at the second power. The contact point can differ
from the base point of the supporting plane. -/
theorem privateScore_reverse_cap {p q β η p₁ q₁ : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hβ : 0 ≤ β) (hη : 0 ≤ η)
    (hp₁ : 0 ≤ p₁) (hq₁ : 0 ≤ q₁) :
    let N₁ := 1 + q₁ + p₁ / 2
    let A₁ := 1 + q₁ / 2 + p₁
    privateScore p q 0 q 1 β η ≤
      (β + η) * (log N₁ + (1 + q + p / 2 - N₁) / N₁) +
      (log A₁ + (1 + q / 2 + p - A₁) / A₁ + log ((1 + q₁) / (1 + q₁ / 2)) +
        1 / ((1 + q₁) * (2 + q₁)) * (q - q₁)) := by
  dsimp only
  rw [privateScore_swap]
  simpa only [one_mul] using privateScore_weighted_cap hq hp hβ zero_le_one hη hq₁ hp₁

end Noiseberg

end PrivateSquare

section Envelope

/-! Scalar bounds for the private logarithms on the two Gaussian axes. -/
namespace Noiseberg

open Real

noncomputable def privateB (x h b η : ℝ) : ℝ :=
  b * log (2 * (1 - h)) + η * log (2 + (x - 2) * h)

noncomputable def privateH (x b η : ℝ) : ℝ :=
  b * log (2 * b * x / ((b + η) * (x - 2))) + η * log (η * x / (b + η))

theorem privateB_recip {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ 1 / (w + 2) ∧ 1 / (w + 2) ≤ 1 / 2 :=
  ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

private lemma arg_pos {x h : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) (hh' : h ≤ 1/2) :
    0 < 2 + (x - 2) * h := by
  linarith only [mul_nonneg hx hh, hh']

/-- Compare both logarithms with tangents at arbitrary positive arguments. -/
private lemma tangent_pair {x h b η U V : ℝ}
    (hx : 0 ≤ x) (hh : 0 ≤ h) (hh' : h ≤ 1/2) (hb : 0 ≤ b) (hη : 0 ≤ η)
    (hU : 0 < U) (hV : 0 < V)
    (hs : b * (2 * (1 - h) / U - 1) + η * ((2 + (x - 2) * h) / V - 1) ≤ 0) :
    privateB x h b η ≤ b * log U + η * log V := by
  have ha : 0 < 2 * (1 - h) := by linarith
  have hc := arg_pos hx hh hh'
  have hu := log_le_sub_one_of_pos (div_pos ha hU)
  have hv := log_le_sub_one_of_pos (div_pos hc hV)
  rw [log_div ha.ne' hU.ne'] at hu
  rw [log_div hc.ne' hV.ne'] at hv
  unfold privateB
  linarith only [hs, mul_le_mul_of_nonneg_left hu hb, mul_le_mul_of_nonneg_left hv hη]

/-- At the two arguments in H the weighted tangent increments cancel.
This also covers the case where the formal optimizing h is negative. -/
theorem privateB_le_H {x h b η : ℝ}
    (hx : 2 < x) (hh : 0 ≤ h) (hh' : h ≤ 1/2) (hb : 0 < b) (hη : 0 < η) :
    privateB x h b η ≤ privateH x b η := by
  have hx₀ : 0 < x := by linarith
  have hx₂ := sub_pos.mpr hx
  unfold privateH
  apply tangent_pair hx₀.le hh hh' hb.le hη.le (by positivity) (by positivity)
  apply le_of_eq
  field_simp
  ring

/-- Below the cutoff, the weighted sum of private logarithms decreases as h increases.
In particular, the smallest feasible h gives the cap. -/
theorem privateB_cap {x k h₀ h b η : ℝ}
    (hx : 0 ≤ x) (hxk : x ≤ k) (hh₀ : 0 ≤ h₀) (h₀h : h₀ ≤ h) (hh' : h ≤ 1/2)
    (hb : 0 ≤ b) (hη : 0 ≤ η) (hcut : η * (k - 2) ≤ 2 * b) :
    privateB x h b η ≤ privateB x h₀ b η := by
  have h₀' := h₀h.trans hh'
  have hden : 0 < 1 - h₀ := by linarith
  have hV := arg_pos hx hh₀ h₀'
  have hs : η * (x - 2) * (1 - h₀) ≤ b * (2 + (x - 2) * h₀) := by
    rcases le_total x 2 with hx' | hx'
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hη (sub_nonpos.mpr hx')) hden.le) (mul_nonneg hb hV.le)
    · have h₁ := (mul_le_mul_of_nonneg_left (sub_le_sub_right hxk 2) hη).trans hcut
      linarith only [h₁, mul_nonneg (mul_nonneg (add_nonneg hb hη) (sub_nonneg.mpr hx')) hh₀]
  unfold privateB
  apply tangent_pair hx (hh₀.trans h₀h) hh' hb hη (by positivity) hV
  have hV' : 0 < 2 + h₀ * (x - 2) := by rwa [mul_comm h₀]
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr h₀h) (sub_nonneg.mpr hs)]

theorem privateB_cap_power {x k w y b η : ℝ}
    (hx : 0 ≤ x) (hxk : x ≤ k) (hw : 0 ≤ w) (hwy : w ≤ y)
    (hb : 0 ≤ b) (hη : 0 ≤ η) (hcut : η * (k - 2) ≤ 2 * b) :
    privateB x (1 / (w + 2)) b η ≤ privateB x (1 / (y + 2)) b η :=
  privateB_cap hx hxk (privateB_recip (hw.trans hwy)).1
    (one_div_le_one_div_of_le (by positivity) (by linarith)) (privateB_recip hw).2 hb hη hcut

/-- On R the same argument at h₀ = 0 gives a constant upper bound. -/
theorem privateB_zero_cap {x k h b η : ℝ}
    (hx : 0 ≤ x) (hxk : x ≤ k) (hh : 0 ≤ h) (hh' : h ≤ 1/2)
    (hb : 0 ≤ b) (hη : 0 ≤ η) (hcut : η * (k - 2) ≤ 2 * b) :
    privateB x h b η ≤ (b + η) * log 2 := by
  refine (privateB_cap hx hxk le_rfl hh hh' hb hη hcut).trans ?_
  simp only [privateB, sub_zero, mul_one, mul_zero, add_zero, add_mul, le_refl]

/-- Below the R cutoff, increase x to k, then use the certified gap
between H(k) and the intercept of the affine bound at r. -/
theorem privateB_small {x k r h b η d : ℝ}
    (hx : 0 ≤ x) (hxk : x ≤ k) (hk : 2 < k) (hh : 0 ≤ h) (hh' : h ≤ 1/2)
    (hb : 0 < b) (hη : 0 < η) (hd : 0 ≤ d)
    (hgap : privateH k b η ≤ privateH r b η - r * d) :
    privateB x h b η ≤ privateH r b η + d * (x - r) := by
  calc
    _ ≤ privateB k h b η := by
      unfold privateB
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (log_le_log (arg_pos hx hh hh')
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right (sub_le_sub_right hxk 2) hh))) hη.le)
    _ ≤ privateH k b η := privateB_le_H hk hh hh' hb hη
    _ ≤ _ := by linarith only [hgap, mul_nonneg hd hx]

/-- The constants in the log arguments cancel when comparing two values of H. -/
theorem privateH_sub {x r b η : ℝ} (hx : 2 < x) (hr : 2 < r) (hb : 0 < b) (hη : 0 < η) :
    privateH x b η - privateH r b η =
      b * log (x * (r - 2) / (r * (x - 2))) + η * log (x / r) := by
  have hx₀ : 0 < x := by linarith
  have hr₀ : 0 < r := by linarith
  have hx₂ := sub_pos.mpr hx
  have hr₂ := sub_pos.mpr hr
  have h₁ : x * (r - 2) / (r * (x - 2)) =
      (2 * b * x / ((b + η) * (x - 2))) / (2 * b * r / ((b + η) * (r - 2))) := by
    field_simp
  have h₂ : x / r = (η * x / (b + η)) / (η * r / (b + η)) := by field_simp
  unfold privateH
  rw [h₁, h₂, log_div (show 2 * b * x / ((b + η) * (x - 2)) ≠ 0 by positivity)
    (by positivity), log_div (show η * x / (b + η) ≠ 0 by positivity) (by positivity)]
  ring

/-- Express either private axis in scalar coordinates, with x the total
power of the common-only sender and w the other sender's private power. -/
theorem privateScore_axis_eq {x y w a b η : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w) :
    privateScore y x w 0 a b η = a * log (1 + y + x / 2) + b * log (1 + x + y / 2) +
      η * log (1 + y / 2) + privateB x (1 / (w + 2)) b η := by
  have hw₁ : 0 < 1 + w / 2 := by positivity
  have hw₂ : 0 < w + 2 := by positivity
  have h₁ : (1 + w) / (1 + w / 2) = 2 * (1 - 1 / (w + 2)) := by
    field_simp
    ring
  have h₂ : (1 + w + x / 2) * (1 + y / 2) / (1 + w / 2) =
      (1 + y / 2) * (2 + (x - 2) * (1 / (w + 2))) := by
    field_simp
    ring
  have hpos := arg_pos hx (privateB_recip hw).1 (privateB_recip hw).2
  simp only [privateScore, privateB, zero_div, add_zero, div_one, mul_one, log_one]
  rw [h₁, h₂, log_mul (by positivity) hpos.ne']
  ring

end Noiseberg

end Envelope

section Plane

/-! A pointwise affine certificate suffices for the actual coded-sharing region.
All rates here use bits, as in the pinned problem. -/
namespace Noiseberg

open OMA.S_itp_gaussian_interference_channel

noncomputable section

def cBits (s : ℝ) : ℝ := 1 / 2 * log2 (1 + s)

def rowS (a b c u d v : ℝ) : ℝ :=
  cBits ((c + u + a ^ 2 * d) / (1 + a ^ 2 * v)) + cBits (v / (1 + b ^ 2 * u))

def rowT (a b c u d v : ℝ) : ℝ :=
  cBits (u / (1 + a ^ 2 * v)) + cBits ((d + v + b ^ 2 * c) / (1 + b ^ 2 * u))

def rowD (a b c u d v : ℝ) : ℝ :=
  cBits ((u + a ^ 2 * d) / (1 + a ^ 2 * v)) + cBits ((v + b ^ 2 * c) / (1 + b ^ 2 * u))

/-- All four layer powers are arbitrary nonnegative reals. In particular no
statewise restriction on total powers has been imposed. -/
def HasPlane (a b P Q G : ℝ) : Prop :=
  ∃ β η l k : ℝ, 0 ≤ β ∧ 0 ≤ η ∧ 0 ≤ l ∧ 0 ≤ k ∧
  ∀ c u d v : ℝ, 0 ≤ c → 0 ≤ u → 0 ≤ d → 0 ≤ v →
    rowS a b c u d v + β * rowT a b c u d v + η * rowD a b c u d v ≤
    (1 + β + η) * G + l * (c + u - P) + k * (d + v - Q)

theorem plane_bound {a b P Q G r s : ℝ} (h : HasPlane a b P Q G)
    (hr : InGaussianHKRegion a b P Q r s) : r + s ≤ G := by
  obtain ⟨β, η, l, k, hb, he, hl, hk, plane⟩ := h
  obtain ⟨_, _, m, w, c, u, d, v, hw, hsum, hpos, hp, hq, rows⟩ := hr
  let S := fun i => rowS a b (c i) (u i) (d i) (v i)
  let T := fun i => rowT a b (c i) (u i) (d i) (v i)
  let D := fun i => rowD a b (c i) (u i) (d i) (v i)
  have hs : r + s ≤ ∑ i, w i * S i := rows.2.2.1
  have ht : r + s ≤ ∑ i, w i * T i := rows.2.2.2.1
  have hd : r + s ≤ ∑ i, w i * D i := rows.2.2.2.2.1
  have charge :
      (∑ i, w i * S i) + β * (∑ i, w i * T i) + η * (∑ i, w i * D i) ≤
      (1 + β + η) * G + l * ((∑ i, w i * (c i + u i)) - P) +
        k * ((∑ i, w i * (d i + v i)) - Q) := by
    have H : (∑ i, (w i * S i + β * (w i * T i) + η * (w i * D i))) ≤
        ∑ i, (w i * ((1 + β + η) * G) +
          l * (w i * (c i + u i) - w i * P) +
          k * (w i * (d i + v i) - w i * Q)) := by
      apply Finset.sum_le_sum
      intro i _
      have hi := mul_le_mul_of_nonneg_left
        (plane (c i) (u i) (d i) (v i) (hpos i).1 (hpos i).2.1
          (hpos i).2.2.1 (hpos i).2.2.2) (hw i)
      dsimp only [S, T, D]
      linarith only [hi]
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hsum, one_mul] using H
  have bound := add_le_add (add_le_add hs (mul_le_mul_of_nonneg_left ht hb))
      (mul_le_mul_of_nonneg_left hd he)
  apply le_of_mul_le_mul_left _ (show 0 < 1 + β + η by positivity)
  linarith only [bound.trans charge, mul_nonpos_of_nonneg_of_nonpos hl (sub_nonpos.mpr hp),
    mul_nonpos_of_nonneg_of_nonpos hk (sub_nonpos.mpr hq)]

theorem closed_bound {a b P Q G : ℝ} (h : HasPlane a b P Q G) :
    closure {p : ℝ × ℝ | InGaussianHKRegion a b P Q p.1 p.2} ⊆
      {p : ℝ × ℝ | p.1 + p.2 ≤ G} :=
  closure_minimal (fun _ hp => plane_bound h hp)
    (isClosed_le (continuous_fst.add continuous_snd) continuous_const)

end
end Noiseberg

end Plane

section Units

/-! Conversion between the bit rates in the Gaussian HK region and the
doubled natural logarithms in the private-power comparison. -/

namespace Noiseberg

open Real

private theorem scale_cBits (s : ℝ) :
    2 * log 2 * cBits s = log (1 + s) := by
  have h : 0 < log 2 := log_pos (by norm_num)
  unfold cBits OMA.S_itp_gaussian_interference_channel.log2
  field_simp

private theorem scale_rowS {c u d v : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u)
    (hd : 0 ≤ d) (hv : 0 ≤ v) :
    2 * log 2 * (cBits ((c + u + 1 / 2 * d) / (1 + 1 / 2 * v)) +
      cBits (v / (1 + 1 / 2 * u))) =
    log (1 + (c + u) + (d + v) / 2) + log ((1 + v / (1 + u / 2)) / (1 + v / 2)) := by
  have hv' : 0 < 1 + v / 2 := by positivity
  rw [mul_add, scale_cBits, scale_cBits, one_div_mul_eq_div, one_div_mul_eq_div,
    one_div_mul_eq_div, show 1 + (c + u + d / 2) / (1 + v / 2) =
      (1 + (c + u) + (d + v) / 2) / (1 + v / 2) by
        field_simp
        ring,
    log_div (by positivity) hv'.ne', log_div (by positivity) hv'.ne']
  ring

private theorem scale_rowD {c u d v : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u)
    (hd : 0 ≤ d) (hv : 0 ≤ v) :
    2 * log 2 * (cBits ((u + 1 / 2 * d) / (1 + 1 / 2 * v)) +
      cBits ((v + 1 / 2 * c) / (1 + 1 / 2 * u))) =
    log (((1 + u + (d + v) / 2) * (1 + v + (c + u) / 2)) /
      ((1 + u / 2) * (1 + v / 2))) := by
  have hu' : 0 < 1 + u / 2 := by positivity
  have hv' : 0 < 1 + v / 2 := by positivity
  rw [mul_add, scale_cBits, scale_cBits]
  simp only [one_div_mul_eq_div]
  rw [← log_mul (by positivity) (by positivity)]
  congr 1
  field_simp
  ring

/-- The three weighted HK rows agree at every split, including zero powers. -/
theorem rows_eq_privateScore {a b c u d v : ℝ} (β η : ℝ)
    (ha : a ^ 2 = 1 / 2) (hb : b ^ 2 = 1 / 2)
    (hc : 0 ≤ c) (hu : 0 ≤ u) (hd : 0 ≤ d) (hv : 0 ≤ v) :
    2 * log 2 * (rowS a b c u d v + β * rowT a b c u d v + η * rowD a b c u d v) =
      privateScore (c + u) (d + v) u v 1 β η := by
  unfold rowS rowT rowD privateScore
  rw [ha, hb, mul_add, mul_add, mul_left_comm (2 * log 2) β,
    mul_left_comm (2 * log 2) η, add_comm (cBits (u / (1 + 1 / 2 * v))),
    scale_rowS hc hu hd hv, scale_rowS hd hv hc hu, scale_rowD hc hu hd hv, one_mul]

/-- A centered affine bound in doubled nats gives a bit-rate plane after
rescaling both slopes. The intercept is charged at the power budgets. -/
theorem hasPlane_of_privateScore {a b P Q G β η l k B : ℝ}
    (ha : a ^ 2 = 1 / 2) (hb : b ^ 2 = 1 / 2)
    (hβ : 0 ≤ β) (hη : 0 ≤ η) (hl : 0 ≤ l) (hk : 0 ≤ k)
    (hbound : ∀ p q u v : ℝ, 0 ≤ u → u ≤ p → 0 ≤ v → v ≤ q →
      privateScore p q u v 1 β η ≤ B + l * (p - P) + k * (q - Q))
    (hG : B ≤ 2 * log 2 * ((1 + β + η) * G)) :
    HasPlane a b P Q G := by
  have hs : 0 < 2 * log 2 := mul_pos (by norm_num) (log_pos (by norm_num))
  refine ⟨β, η, l / (2 * log 2), k / (2 * log 2), hβ, hη,
    div_nonneg hl hs.le, div_nonneg hk hs.le, ?_⟩
  intro c u d v hc hu hd hv
  apply le_of_mul_le_mul_left _ hs
  rw [rows_eq_privateScore β η ha hb hc hu hd hv]
  refine (hbound (c + u) (d + v) u v hu (le_add_of_nonneg_left hc) hv
    (le_add_of_nonneg_left hd)).trans ?_
  rw [mul_add, mul_add, ← mul_assoc (2 * log 2) (l / _),
    ← mul_assoc (2 * log 2) (k / _), mul_div_cancel₀ _ hs.ne', mul_div_cancel₀ _ hs.ne']
  exact add_le_add (add_le_add hG le_rfl) le_rfl

end Noiseberg

end Units

section Unbounded

/-!
Extending the private-square argument to unbounded total powers. Moving the
second log tangent from N₀ to (101/100)N₀ lets its slope absorb the extra
η log N. The numerical upper bound on N₀ concerns only the fixed base point.
-/

namespace Noiseberg

open Real

/-- The extra η log N can be absorbed at a cost independent of N.
The shifted tangent has smaller slope because β+η ≤ (101/100)β. -/
theorem shifted_output_tangent {N N₀ β η : ℝ} (hN : 0 < N) (hN₀ : 0 < N₀)
    (hβ : 999 / 1000 ≤ β) (hβ' : β ≤ 1) (hη : 0 ≤ η) (hη' : η ≤ 1 / 3000) :
    (β + η) * log N ≤
      β * (log N₀ + (N - N₀) / N₀) + η * log N₀ + 1 / 100 := by
  have hc : (0 : ℝ) < 101 / 100 := by norm_num
  have hβη : 0 ≤ β + η := by linarith
  have hs : β + η ≤ 101 / 100 * β := by linarith
  have hratio : (β + η) * (N / (101 / 100 * N₀)) ≤ β * (N / N₀) := by
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (mul_pos hc hN₀) hN₀]
    linarith only [mul_le_mul_of_nonneg_right hs (mul_pos hN hN₀).le]
  have ht := log_le_sub_one_of_pos (div_pos hN (mul_pos hc hN₀))
  rw [log_div hN.ne' (mul_pos hc hN₀).ne', log_mul hc.ne' hN₀.ne'] at ht
  rw [sub_div, div_self hN₀.ne']
  linarith only [hratio, mul_le_mul_of_nonneg_left ht hβη,
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hc) hβη, hβ', hη]

/-- Every mixed-square state is below the base plane by more than 6/25.
The total powers p and q have no upper bound. -/
theorem privateSquare_unbounded {p q u v β η p₀ q₀ : ℝ}
    (hu : 0 ≤ u) (hup : u ≤ p) (hu' : u ≤ 2)
    (hv : 0 ≤ v) (hvq : v ≤ q) (hv' : v ≤ 2)
    (hN₀ : 1 + p₀ / 2 + q₀ ≤ 1 + 2000000) (hβ : 999 / 1000 ≤ β) (hβ' : β ≤ 1)
    (hη : 0 ≤ η) (hη' : η ≤ 1 / 3000) (hp : 500000 ≤ p₀) (hq : 0 ≤ q₀) :
    privateScore p q u v 1 β η - privatePlane p q β η p₀ q₀ < -(6 / 25) := by
  have hp' := hu.trans hup
  have hq' := hv.trans hvq
  have hp₀ : 0 ≤ p₀ := by linarith
  have hA : 0 < 1 + p + q / 2 := by positivity
  have hN : 0 < 1 + p / 2 + q := by positivity
  have hA₀ : 0 < 1 + p₀ + q₀ / 2 := by positivity
  have hN₀' : 0 < 1 + p₀ / 2 + q₀ := by positivity
  have htA : log (1 + p + q / 2) ≤ log (1 + p₀ + q₀ / 2) +
      (1 + p + q / 2 - (1 + p₀ + q₀ / 2)) / (1 + p₀ + q₀ / 2) := by
    have h := log_le_sub_one_of_pos (div_pos hA hA₀)
    rw [log_div hA.ne' hA₀.ne'] at h
    rw [sub_div, div_self hA₀.ne']
    linarith only [h]
  have hvd : 0 ≤ β * p * (1 / ((1 + p₀) * (2 + p₀))) := by
    have hβ₀ : 0 ≤ β := by linarith
    positivity
  dsimp only [privateScore, privatePlane]
  rw [one_mul, show 1 + q + p / 2 = 1 + p / 2 + q by ring]
  linarith only [privateSquare_power_log hu hu' hv hv' hβ',
    mul_le_mul_of_nonneg_left (privateRowD_le hu hup hv hvq) hη,
    mul_le_mul_of_nonneg_left htA (show 0 ≤ 1 + η by positivity),
    shifted_output_tangent hN hN₀' hβ hβ' hη hη',
    mul_le_mul_of_nonneg_left (log_le_log hN₀' hN₀) hη,
    hvd, privateSquare_margin hβ hβ' hη hη' hp]

/-- The two axis bounds imply the same bound on the entire nonnegative cone.
L can include a nonnegative slack above the original base plane. -/
theorem privateScore_reduce_unbounded {p q u v β η p₀ q₀ L : ℝ}
    (hu : 0 ≤ u) (hup : u ≤ p) (hv : 0 ≤ v) (hvq : v ≤ q)
    (hN₀ : 1 + p₀ / 2 + q₀ ≤ 1 + 2000000) (hβ : 999 / 1000 ≤ β) (hβ' : β ≤ 1)
    (hη : 0 ≤ η) (hη' : η ≤ 1 / 3000) (hp : 500000 ≤ p₀) (hq : 0 ≤ q₀)
    (hl : privatePlane p q β η p₀ q₀ ≤ L)
    (h₁ : privateScore p q u 0 1 β η ≤ L) (h₂ : privateScore p q 0 v 1 β η ≤ L) :
    privateScore p q u v 1 β η ≤ L := by
  by_contra! h
  rcases privateScore_axis_or_square hu hup hv hvq hη (by linarith) hβ'
      (h₁.trans h.le) (h₂.trans h.le) with hzero | hzero | ⟨hu', hv'⟩
  · subst u
    exact h.not_ge h₂
  · subst v
    exact h.not_ge h₁
  · have hs := privateSquare_unbounded hu hup hu' hv hvq hv' hN₀ hβ hβ' hη hη' hp hq
    linarith only [h, hl, hs]

end Noiseberg

end Unbounded

section Quadratic

/-! The private logarithm remainder is paid for by the joint tangent loss
on the entire half-line starting at k. -/
namespace Noiseberg

noncomputable section

/-- Coefficients in ascending powers of x-k after clearing the denominators. -/
def QuadraticCoeffs (b η r k V M : ℝ) : Prop :=
  let A := 4*b / (r*(r-2))
  let B := 3*η / r
  let S := V + M*(r-k)
  let d₀ := A*(r+2*k) - B*(k-2)
  let d₁ := 2*A - B
  0 ≤ (k-2)*(r+2*k) - d₀*S ∧
  0 ≤ (r+2*k) + 2*(k-2) - d₁*S - d₀*M ∧
  0 ≤ 2 - d₁*M

private lemma shiftedPolynomial (A B r k V M x : ℝ) :
    (x-2)*(r+2*x) - (A*(r+2*x) - B*(x-2))*(V+M*(x+r-2*k)) =
    let S := V + M*(r-k)
    let d₀ := A*(r+2*k) - B*(k-2)
    let d₁ := 2*A - B
    ((k-2)*(r+2*k) - d₀*S) +
    ((r+2*k) + 2*(k-2) - d₁*S - d₀*M)*(x-k) +
    (2 - d₁*M)*(x-k)^2 := by
  dsimp
  ring

theorem quadraticBound {x r b η k V M : ℝ} (hk : 2 < k) (hr : k ≤ r)
    (hx : k ≤ x) (hV : 0 < V) (hM : 0 ≤ M) (hc : QuadraticCoeffs b η r k V M) :
    2*b / (r*(r-2)*(x-2)) - 3*η / (2*r*(r+2*x)) ≤ 1 / (2*(V+M*(x+r-2*k))) := by
  have hx₂ := sub_pos.mpr (hk.trans_le hx)
  have hr₂ := sub_pos.mpr (hk.trans_le hr)
  have hr₀ : 0 < r := by linarith
  have hx₀ : 0 < x := by linarith
  have hsum : 0 ≤ x+r-2*k := by linarith
  have hden : 0 < 2*(V+M*(x+r-2*k)) := by positivity
  rw [le_div_iff₀ hden, ← sub_nonneg]
  apply nonneg_of_mul_nonneg_left _ (show 0 < (x-2)*(r+2*x) by positivity)
  have clear :
      (1 - (2*b / (r*(r-2)*(x-2)) - 3*η / (2*r*(r+2*x))) *
        (2*(V+M*(x+r-2*k)))) * ((x-2)*(r+2*x)) =
      (x-2)*(r+2*x) - (4*b/(r*(r-2))*(r+2*x) - 3*η/r*(x-2))*(V+M*(x+r-2*k)) := by
    field_simp
    ring
  rw [clear, shiftedPolynomial]
  obtain ⟨h₀,h₁,h₂⟩ := hc
  exact add_nonneg (add_nonneg h₀ (mul_nonneg h₁ (sub_nonneg.mpr hx)))
    (mul_nonneg h₂ (sq_nonneg _))

/- Exact contacts from sprint71/small71/data.txt, with the direct proof's
10⁻²⁷ displacement on each first coordinate. -/
def quadBeta : ℝ := 999735622430187654689872927529346009469 / 10^39
def quadEta : ℝ := 308515762316665101528065758264198828712 / 10^42
def quadRE : ℝ := 799708985384229776785787965434941543943 / 10^35 + 1 / 10^27
def quadRR : ℝ := 50476756167764332259437286123829426455 / 10^32 + 1 / 10^27

theorem quadraticE {x : ℝ} (hx : 6482 ≤ x) :
    2*quadBeta / (quadRE*(quadRE-2)*(x-2)) - 3*quadEta / (2*quadRE*(quadRE+2*x)) ≤
      1 / (2*(241000000000+360000*(x+quadRE-2*6482))) := by
  apply quadraticBound (by norm_num) (by norm_num [quadRE]) hx (by norm_num) (by norm_num)
  norm_num [QuadraticCoeffs, quadBeta, quadEta, quadRE]

theorem quadraticR {x : ℝ} (hx : 6482 ≤ x) :
    2*1 / (quadRR*(quadRR-2)*(x-2)) - 3*quadEta / (2*quadRR*(quadRR+2*x)) ≤
      1 / (2*(500000000000+700000*(x+quadRR-2*6482))) := by
  apply quadraticBound (by norm_num) (by norm_num [quadRR]) hx (by norm_num) (by norm_num)
  norm_num [QuadraticCoeffs, quadEta, quadRR]

end
end Noiseberg

end Quadratic

section Rates

/-!
Exact finite-rate arithmetic for Sprint 71. All quantities are ordinary nats per use.
The entropy estimates, the Gaussian optimization and the coding theorem enter as
explicit hypotheses. This file checks the choice of rates and the comparison.
-/

namespace Noiseberg

noncomputable section

def rateC1 : ℝ := 36404127435019128 / 10^18
def rateC2 : ℝ := 12260636876075930 / 10^18
def rateP1 : ℝ := 6478180794313362498 / 10^18
def rateP2 : ℝ := 53924815539387716 / 10^18
def rateSum : ℝ := rateC1 + rateC2 + rateP1 + rateP2

/-- Upper endpoint from bit71, including the allowance on the priced objective. -/
def gaussianCeiling : ℝ := 6580770374163840351 / 10^18

/-- Sharper endpoint from the separate roots71 calculation. -/
def rootsCeiling : ℝ := 6580770374163840350500925574746998226 / 10^36

def rateGap : ℝ := 492 / 10^17

theorem rates_pos : 0 < rateC1 ∧ 0 < rateC2 ∧ 0 < rateP1 ∧ 0 < rateP2 := by
  norm_num [rateC1, rateC2, rateP1, rateP2]

theorem rateSum_eq : rateSum = 6580770374163845272 / 10^18 := by
  norm_num [rateSum, rateC1, rateC2, rateP1, rateP2]

theorem rootsCeiling_lt : rootsCeiling < gaussianCeiling := by
  norm_num [rootsCeiling, gaussianCeiling]

theorem rateGap_pos : 0 < rateGap := by
  norm_num [rateGap]

theorem rateSum_slack : rateSum - (gaussianCeiling + rateGap) = 1 / 10^18 := by
  rw [rateSum_eq]
  norm_num [gaussianCeiling, rateGap]

theorem rateSum_gt : gaussianCeiling + rateGap < rateSum := by
  rw [← sub_pos, rateSum_slack]
  norm_num

theorem rate_separation {G C : ℝ} (hG : G ≤ gaussianCeiling) (hC : rateSum ≤ C) :
    G + rateGap < C :=
  lt_of_le_of_lt (add_le_add hG (le_refl rateGap)) (rateSum_gt.trans_le hC)

/-- Receiver order in bit71/audit.py is own common, other common, own private.
The first index denotes the sender and the second denotes the receiver.
Each lower endpoint is rounded down to 21 decimal places before comparison. -/
structure ReceiverBounds (c11 c21 p1 c22 c12 p2 : ℝ) : Prop where
  own1 : 36404127435019340165 / 10^21 ≤ c11
  other1 : 12260636876075930292 / 10^21 ≤ c21
  private1 : 6478180794313362498811 / 10^21 ≤ p1
  own2 : 12260636876076141785 / 10^21 ≤ c22
  other2 : 36404127435019128822 / 10^21 ≤ c12
  private2 : 53924815539387716814 / 10^21 ≤ p2

variable {c11 c21 p1 c22 c12 p2 : ℝ}

theorem ReceiverBounds.strict (h : ReceiverBounds c11 c21 p1 c22 c12 p2) :
    rateC1 < min c11 c12 ∧ rateC2 < min c21 c22 ∧ rateP1 < p1 ∧ rateP2 < p2 := by
  refine ⟨lt_min (lt_of_lt_of_le ?_ h.own1) (lt_of_lt_of_le ?_ h.other2),
    lt_min (lt_of_lt_of_le ?_ h.other1) (lt_of_lt_of_le ?_ h.own2),
    lt_of_lt_of_le ?_ h.private1, lt_of_lt_of_le ?_ h.private2⟩
  all_goals norm_num [rateC1, rateC2, rateP1, rateP2]

/-- Before rounding the four rates, the two minima retain the larger margin. -/
theorem ReceiverBounds.minima (h : ReceiverBounds c11 c21 p1 c22 c12 p2) :
    rootsCeiling + 49242 / 10^19 < min c11 c12 + min c21 c22 + p1 + p2 := by
  have hc1 : 36404127435019128822 / 10^21 ≤ min c11 c12 :=
    le_min (le_trans (by norm_num) h.own1) h.other2
  have hc2 : 12260636876075930292 / 10^21 ≤ min c21 c22 :=
    le_min h.other1 (le_trans (by norm_num) h.own2)
  apply lt_of_lt_of_le _ (add_le_add (add_le_add (add_le_add hc1 hc2) h.private1) h.private2)
  norm_num [rootsCeiling]

/-- Supply the coding implication for the two common and two private layers. -/
theorem ReceiverBounds.separation (h : ReceiverBounds c11 c21 p1 c22 c12 p2)
    {G C : ℝ} (hG : G ≤ gaussianCeiling)
    (coding : ∀ a b x y : ℝ, 0 < a ∧ 0 < b ∧ 0 < x ∧ 0 < y →
      a < min c11 c12 ∧ b < min c21 c22 ∧ x < p1 ∧ y < p2 → a + b + x + y ≤ C) :
    G + rateGap < C :=
  rate_separation hG (coding _ _ _ _ rates_pos h.strict)

theorem rate_separation_bits {G C : ℝ} (hG : G ≤ gaussianCeiling) (hC : rateSum ≤ C) :
    G / Real.log 2 + rateGap / Real.log 2 < C / Real.log 2 := by
  rw [← add_div]
  exact (div_lt_div_iff_of_pos_right (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
    (rate_separation hG hC)

/-- Group layers by sender and convert to the bit units of the region statement. -/
theorem sender_rates_bits :
    gaussianCeiling / Real.log 2 <
      (rateC1 + rateP1) / Real.log 2 + (rateC2 + rateP2) / Real.log 2 := by
  rw [← add_div, add_add_add_comm rateC1 rateP1 rateC2 rateP2]
  exact (div_lt_div_iff_of_pos_right (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
    (by simpa only [rateSum, add_assoc] using
      (lt_trans (lt_add_of_pos_right gaussianCeiling rateGap_pos) rateSum_gt))

end
end Noiseberg

end Rates

section Numbers

/-! Exact data for the affine comparison in `direct/short_logs.py`.
The E and R contacts are shifted by 10⁻²⁷ in both coordinates.
`Quadratic` defines the first coordinates and the common weights. -/

namespace Noiseberg

noncomputable section

def quadP0 : ℝ := 512106821918774044253586059709483209294 / 10^33
def quadQ0 : ℝ := 631316357145296051828961458051146252972 / 10^35
def quadSE : ℝ := 510028462120150740543597880022773672652 / 10^33 + 1 / 10^27
def quadSR : ℝ := 122811389575199716006791810054432273421 / 10^34 + 1 / 10^27

def quadA0 : ℝ := 1 + quadP0 + quadQ0 / 2
def quadN0 : ℝ := 1 + quadQ0 + quadP0 / 2
def quadV0 : ℝ := 2 * (1 + quadP0) / (2 + quadP0)
def quadNT : ℝ := 101 * quadN0 / 100

/-- Prices from the tangent at the base contact. -/
def quadPP : ℝ :=
  (1 + quadEta) / quadA0 + quadBeta / (2 * quadN0) +
    quadBeta * (1 / ((quadP0 + 1) * (quadP0 + 2)))

def quadPQ : ℝ := (1 + quadEta) / (2 * quadA0) + quadBeta / quadN0

/-- Maximum permitted intercept, with the budget charges subtracted. -/
def quadGoal : ℝ :=
  2 * (1 + quadBeta + quadEta) * gaussianCeiling - quadPP * 512000 - quadPQ * 6400

/- E has (a,b) = (1,β) and (x,y) = (q,p). -/
def quadEJ : ℝ := 1 + quadSE + quadRE / 2
def quadEL : ℝ := 1 + quadRE + quadSE / 2
def quadEY : ℝ := 1 + quadSE / 2
def quadEB : ℝ := 2 * quadBeta * quadRE / ((quadBeta + quadEta) * (quadRE - 2))
def quadED : ℝ := quadEta * quadRE / (quadBeta + quadEta)
def quadEDh : ℝ := quadEta / quadRE - 2 * quadBeta / (quadRE * (quadRE - 2))
def quadETx : ℝ := 1 / (2 * quadEJ) + quadBeta / quadEL + quadEDh
def quadETy : ℝ := 1 / quadEJ + quadBeta / (2 * quadEL) + quadEta / (quadSE + 2)

/- R has (a,b) = (β,1) and (x,y) = (p,q). -/
def quadRJ : ℝ := 1 + quadSR + quadRR / 2
def quadRL : ℝ := 1 + quadRR + quadSR / 2
def quadRY : ℝ := 1 + quadSR / 2
def quadRB : ℝ := 2 * 1 * quadRR / ((1 + quadEta) * (quadRR - 2))
def quadRD : ℝ := quadEta * quadRR / (1 + quadEta)
def quadRDh : ℝ := quadEta / quadRR - 2 * 1 / (quadRR * (quadRR - 2))
def quadRTx : ℝ := quadBeta / (2 * quadRJ) + 1 / quadRL + quadRDh
def quadRTy : ℝ := quadBeta / quadRJ + 1 / (2 * quadRL) + quadEta / (quadSR + 2)

end
end Noiseberg

end Numbers

section Assembly

namespace Noiseberg

theorem smallE {p q u : ℝ} (hu : 0 ≤ u) (hup : u ≤ p) (hq : 0 ≤ q)
    (hk : q ≤ 6482) :
    privateScore p q u 0 1 quadBeta quadEta ≤ privatePlane p q quadBeta quadEta quadP0 quadQ0 := by
  have hb : 0 ≤ quadBeta := by norm_num [quadBeta]
  have he : 0 ≤ quadEta := by norm_num [quadEta]
  have hp := hu.trans hup
  refine le_trans ?_ (privateScore_base_cap hp hq hb he (by norm_num [quadP0]) (by norm_num [quadQ0]))
  rw [privateScore_axis_eq hq hp hu, privateScore_axis_eq hq hp hp]
  exact add_le_add_right (privateB_cap_power hq hk hu hup hb he (by norm_num [quadBeta, quadEta])) _

/-- Conversion of the affine upper bound at the two budgets. -/
theorem plane_from_global {a b : ℝ} (ha : a ^ 2 = 1 / 2) (hb : b ^ 2 = 1 / 2)
    (hl : 0 ≤ quadPP) (hk : 0 ≤ quadPQ)
    (globalBound : ∀ p q u v : ℝ, 0 ≤ u → u ≤ p → 0 ≤ v → v ≤ q →
      privateScore p q u v 1 quadBeta quadEta ≤ quadGoal + quadPP*p + quadPQ*q) :
    HasPlane a b 512000 6400 (gaussianCeiling / Real.log 2) := by
  apply hasPlane_of_privateScore (B := 2 * (1 + quadBeta + quadEta) * gaussianCeiling)
    ha hb (show 0 ≤ quadBeta by norm_num [quadBeta]) (show 0 ≤ quadEta by norm_num [quadEta]) hl hk
  · intro p q u v hu hp hv hq
    refine (globalBound p q u v hu hp hv hq).trans (le_of_eq ?_)
    unfold quadGoal
    ring
  · have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
    apply le_of_eq
    field_simp

end Noiseberg

end Assembly

section LogInterval

/-! Finite enclosures for natural logarithms. On [1,2], the atanh argument
`(x-1)/(x+1)` lies in [0,1/3]. The same tail bound works throughout this interval. -/

namespace Noiseberg

/-- Twice the first `n` terms of the atanh series. -/
noncomputable def logSeries (z : ℝ) (n : ℕ) : ℝ :=
  2 * ∑ i ∈ Finset.range n, z ^ (2 * i + 1) / (2 * i + 1)

/-- The finite sum is a lower bound. Only the upper endpoint needs a tail term. -/
theorem logSeries_bounds {x : ℝ} (hx : 1 ≤ x) (hx' : x ≤ 2) (n : ℕ) :
    let s := logSeries ((x - 1) / (x + 1)) n
    s ≤ Real.log x ∧ Real.log x ≤ s + 2 * ((1/3 : ℝ) ^ (2*n+1) / (1 - (1/3 : ℝ)^2)) := by
  let z := (x - 1) / (x + 1)
  have hp : 0 < x + 1 := by linarith
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr hx) hp.le
  have hz' : z ≤ 1/3 := (div_le_iff₀ hp).mpr (by linarith)
  have hz1 : z < 1 := by linarith
  have he : (1 + z) / (1 - z) = x := by
    apply (div_eq_iff (sub_pos.mpr hz1).ne').mpr
    unfold z
    field_simp
    ring
  have hlo := Real.sum_range_le_log_div hz hz1 n
  have hhi := Real.log_div_le_sum_range_add hz hz1 n
  rw [he] at hlo hhi
  have ht : z ^ (2*n+1) / (1 - z^2) ≤ (1/3 : ℝ) ^ (2*n+1) / (1 - (1/3 : ℝ)^2) :=
    div_le_div₀ (by positivity) (pow_le_pow_left₀ hz hz' _) (by norm_num)
      (sub_le_sub_left (pow_le_pow_left₀ hz hz' 2) 1)
  change logSeries z n ≤ _ ∧ _ ≤ logSeries z n + _
  unfold logSeries
  constructor
  · linarith only [hlo]
  · linarith only [hhi, ht]

/-- The order and error budget used by the Sprint 71 verifier. -/
theorem logSeries_bounds_80 {x : ℝ} (hx : 1 ≤ x) (hx' : x ≤ 2) :
    let s := logSeries ((x - 1) / (x + 1)) 80
    s ≤ Real.log x ∧ Real.log x ≤ s + 1 / 10^74 := by
  obtain ⟨hl, hu⟩ := logSeries_bounds hx hx' 80
  exact ⟨hl, hu.trans (add_le_add_right (by norm_num) _)⟩

/-- Horner evaluation, starting at index `k` with `n` terms left. -/
def logHorner (w : ℚ) (k : ℕ) : ℕ → ℚ
  | 0 => 0
  | n+1 => logHorner w (k+1) n * w + 2 / (2 * k + 1)

/-- Exact rational approximation to `log x` for `1 ≤ x ≤ 2`. -/
def logSmall (x : ℚ) (n : ℕ) : ℚ :=
  let z := (x - 1) / (x + 1)
  logHorner (z^2) 0 n * z

private theorem logHorner_eq (z : ℚ) (k n : ℕ) :
    (logHorner (z^2) k n : ℝ) * (z : ℝ)^(2*k+1) =
      2 * ∑ i ∈ Finset.range n, (z : ℝ)^(2*(k+i)+1) / (2 * ((k+i : ℕ) : ℝ) + 1) := by
  induction n generalizing k with
  | zero => simp [logHorner]
  | succ n ih =>
    have shift (i : ℕ) : k + (i + 1) = k + 1 + i := by
      rw [add_comm i 1, ← add_assoc]
    rw [logHorner, Finset.sum_range_succ']
    let term (j : ℕ) := (z : ℝ)^(2*j+1) / (2 * (j : ℝ) + 1)
    have shiftSum : (∑ i ∈ Finset.range n, term (k + (i + 1))) =
        ∑ i ∈ Finset.range n, term (k + 1 + i) :=
      Finset.sum_congr rfl fun i _ => congrArg term (shift i)
    unfold term at shiftSum
    rw [shiftSum, Nat.add_zero]
    rw [mul_add (2 : ℝ), ← ih (k+1)]
    push_cast
    ring

theorem logSmall_eq (x : ℚ) (n : ℕ) :
    (logSmall x n : ℝ) = logSeries (((x : ℝ) - 1) / (x + 1)) n := by
  unfold logSmall logSeries
  simpa using logHorner_eq ((x - 1) / (x + 1)) 0 n

/-- Rational comparisons suffice to certify both endpoints for a reduced argument. -/
theorem logSmall_cert {x lo hi : ℚ} (hx : 1 ≤ x) (hx' : x ≤ 2)
    (hl : lo ≤ logSmall x 80) (hu : logSmall x 80 + 1 / 10^74 ≤ hi) :
    (lo : ℝ) ≤ Real.log x ∧ Real.log x ≤ (hi : ℝ) := by
  have bounds := logSeries_bounds_80 (x := (x : ℝ)) (by exact_mod_cast hx) (by exact_mod_cast hx')
  rw [← logSmall_eq] at bounds
  have hu' := (Rat.cast_le (K := ℝ)).mpr hu
  push_cast at hu'
  exact ⟨le_trans (by exact_mod_cast hl) bounds.1, bounds.2.trans hu'⟩


/-- Extend point enclosures by powers of two. The min and max account for
negative exponents, which occur when the input is below one. -/
theorem logScale_bounds {x y a b c d : ℝ} (k : ℤ)
    (hy : 0 < y) (hx : x = y * 2^k)
    (h : a ≤ Real.log y ∧ Real.log y ≤ b)
    (htwo : c ≤ Real.log 2 ∧ Real.log 2 ≤ d) :
    a + min (k * c) (k * d) ≤ Real.log x ∧ Real.log x ≤ b + max (k * c) (k * d) := by
  rw [hx, Real.log_mul hy.ne' (by positivity), Real.log_zpow]
  rcases le_total 0 (k : ℝ) with hk | hk
  · exact ⟨add_le_add h.1 ((min_le_left _ _).trans (mul_le_mul_of_nonneg_left htwo.1 hk)),
      add_le_add h.2 ((mul_le_mul_of_nonneg_left htwo.2 hk).trans (le_max_right _ _))⟩
  · exact ⟨add_le_add h.1 ((min_le_right _ _).trans (mul_le_mul_of_nonpos_left htwo.2 hk)),
      add_le_add h.2 ((mul_le_mul_of_nonpos_left htwo.1 hk).trans (le_max_left _ _))⟩

/-- An interval input requires just the lower estimate at its left endpoint
and the upper estimate at its right endpoint. -/
theorem logInterval_bounds {x l u a b : ℝ} (hl : 0 < l) (hx : l ≤ x) (hx' : x ≤ u)
    (ha : a ≤ Real.log l) (hb : Real.log u ≤ b) :
    a ≤ Real.log x ∧ Real.log x ≤ b :=
  ⟨ha.trans (Real.log_le_log hl hx), (Real.log_le_log (hl.trans_le hx) hx').trans hb⟩

/-! The short certificates in `direct/short_logs.py` reduce the argument further
using powers of `65/64`. This makes five terms enough for the fixed ceiling. -/

/-- Upper estimate of `log ((1+z)/(1-z))` on `[0,1/129]`. -/
noncomputable def logUpperFive (z : ℝ) : ℝ :=
  2 * (z + z^3/3 + z^5/5 + z^7/7 + z^9/9) + 2 / 10^23

theorem logUpperFive_bound {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1/129) :
    Real.log ((1 + z) / (1 - z)) ≤ logUpperFive z := by
  have ht : z^11 / (1 - z^2) ≤ (1/129 : ℝ)^11 / (1 - (1/129 : ℝ)^2) :=
    div_le_div₀ (by positivity) (pow_le_pow_left₀ hz hz' _) (by norm_num)
      (sub_le_sub_left (pow_le_pow_left₀ hz hz' 2) 1)
  have he : z^11 / (1 - z^2) ≤ 1 / 10^23 := ht.trans (by norm_num)
  have hu := Real.log_div_le_sum_range_add hz (by linarith) 5
  norm_num [Finset.sum_range_succ] at hu
  unfold logUpperFive
  linarith only [hu, he]

theorem logUpperUnit : Real.log (65/64) ≤ 1550418653596525415088/10^23 := by
  have h := logUpperFive_bound (z := 1/129) (by norm_num) le_rfl
  rw [show (1 + (1/129 : ℝ)) / (1 - 1/129) = 65/64 by norm_num] at h
  exact h.trans (by norm_num [logUpperFive])

private theorem logUpperUnitMul {z : ℝ} (j : ℕ) (hz : 0 ≤ z) (hz' : z ≤ 1/129) :
    Real.log ((65/64)^j * ((1+z)/(1-z))) ≤
      j * (1550418653596525415088/10^23 : ℝ) + logUpperFive z := by
  have hz1 : 0 < 1-z := by linarith
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  exact add_le_add (mul_le_mul_of_nonneg_left logUpperUnit (by positivity))
    (logUpperFive_bound hz hz')

theorem logUpperTwo : Real.log 2 ≤ 69314718055994530941840/10^23 := by
  have h := logUpperUnitMul (z := 548143158921425495694/10^23) 44 (by norm_num) (by norm_num)
  refine (Real.log_le_log (by norm_num : (0 : ℝ) < 2) ?_).trans (h.trans ?_)
  · norm_num
  · norm_num [logUpperFive]

/-- A row of the short logarithm table. Both exponents are nonnegative.
The last two columns give the atanh argument and upper bound in units of `10⁻²³`. -/
theorem logUpperRow {x : ℝ} (i j m n : ℕ) (hx : 0 < x)
    (hm : (m : ℝ)/10^23 ≤ 1/129)
    (harg : x ≤ 2^i * (65/64)^j * (1 + (m : ℝ)/10^23) / (1 - (m : ℝ)/10^23))
    (hval : i * (69314718055994530941840/10^23 : ℝ) +
      j * (1550418653596525415088/10^23 : ℝ) + logUpperFive ((m : ℝ)/10^23) ≤ (n : ℝ)/10^23) :
    Real.log x ≤ (n : ℝ)/10^23 := by
  have hz1 : 0 < 1 - (m : ℝ)/10^23 := by linarith
  rw [mul_div_assoc, mul_assoc] at harg
  refine (Real.log_le_log hx harg).trans ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  rw [add_assoc] at hval
  exact (add_le_add (mul_le_mul_of_nonneg_left logUpperTwo (by positivity))
    (logUpperUnitMul j (by positivity) hm)).trans hval

end Noiseberg

end LogInterval

section LogRows

/-! Upper bounds for the three base logs and five logs per axis.
Generated by `direct/gen_rows.py`. Each proof checks the range reduction
and the five-term upper bound by exact arithmetic. -/

namespace Noiseberg

theorem logA0_le : Real.log quadA0 ≤ 1315243545314994568538122 / 10^23 := by
  refine logUpperRow 18 43 455305954964616012454 1315243545314994568538122 ?_ ?_ ?_ ?_
  · norm_num [quadA0, quadP0, quadQ0]
  · norm_num
  · norm_num [quadA0, quadP0, quadQ0]
  · norm_num [logUpperFive]

theorem logN0_le : Real.log quadN0 ≤ 1247750175574423560666643 / 10^23 := by
  refine logUpperRow 18 0 42625280679451815590 1247750175574423560666643 ?_ ?_ ?_ ?_
  · norm_num [quadN0, quadP0, quadQ0]
  · norm_num
  · norm_num [quadN0, quadP0, quadQ0]
  · norm_num [logUpperFive]

theorem logV0_le : Real.log quadV0 ≤ 69314522784807323222797 / 10^23 := by
  refine logUpperRow 0 44 548045526260867207951 69314522784807323222797 ?_ ?_ ?_ ?_
  · norm_num [quadV0, quadP0]
  · norm_num
  · norm_num [quadV0, quadP0]
  · norm_num [logUpperFive]

theorem logEJ_le : Real.log quadEJ ≤ 1315003303137129001185148 / 10^23 := by
  refine logUpperRow 18 43 335186757003748017205 1315003303137129001185148 ?_ ?_ ?_ ?_
  · norm_num [quadEJ, quadSE, quadRE]
  · norm_num
  · norm_num [quadEJ, quadSE, quadRE]
  · norm_num [logUpperFive]

theorem logEL_le : Real.log quadEL ≤ 1247995615764402393097103 / 10^23 := by
  refine logUpperRow 18 0 165345227570820968436 1247995615764402393097103 ?_ ?_ ?_ ?_
  · norm_num [quadEL, quadSE, quadRE]
  · norm_num
  · norm_num [quadEL, quadSE, quadRE]
  · norm_num [logUpperFive]

theorem logEY_le : Real.log quadEY ≤ 1244907855200417323293063 / 10^23 := by
  refine logUpperRow 17 42 720019955706530933781 1244907855200417323293063 ?_ ?_ ?_ ?_
  · norm_num [quadEY, quadSE]
  · norm_num
  · norm_num [quadEY, quadSE]
  · norm_num [logUpperFive]

theorem logEB_le : Real.log quadEB ≤ 69308875307090370199454 / 10^23 := by
  refine logUpperRow 0 44 545221871778267620333 69308875307090370199454 ?_ ?_ ?_ ?_
  · norm_num [quadEB, quadRE, quadEta, quadBeta]
  · norm_num
  · norm_num [quadEB, quadRE, quadEta, quadBeta]
  · norm_num [logUpperFive]

theorem logED_le : Real.log quadED ≤ 90305122647899802820473 / 10^23 := by
  refine logUpperRow 1 13 417478622160488248791 90305122647899802820473 ?_ ?_ ?_ ?_
  · norm_num [quadED, quadRE, quadEta, quadBeta]
  · norm_num
  · norm_num [quadED, quadRE, quadEta, quadBeta]
  · norm_num [logUpperFive]

theorem logRJ_le : Real.log quadRJ ≤ 1248622362962900120801705 / 10^23 := by
  refine logUpperRow 18 0 478715320568864136576 1248622362962900120801705 ?_ ?_ ?_ ?_
  · norm_num [quadRJ, quadSR, quadRR]
  · norm_num
  · norm_num [quadRJ, quadSR, quadRR]
  · norm_num [logUpperFive]

theorem logRL_le : Real.log quadRL ≤ 1314394702784737852536339 / 10^23 := by
  refine logUpperRow 18 43 30887835110558069583 1314394702784737852536339 ?_ ?_ ?_ ?_
  · norm_num [quadRL, quadSR, quadRR]
  · norm_num
  · norm_num [quadRL, quadSR, quadRR]
  · norm_num [logUpperFive]

theorem logRY_le : Real.log quadRY ≤ 872283560391035191247195 / 10^23 := by
  refine logUpperRow 12 26 98029331394316501063 872283560391035191247195 ?_ ?_ ?_ ?_
  · norm_num [quadRY, quadSR]
  · norm_num
  · norm_num [quadRY, quadSR]
  · norm_num [logUpperFive]

theorem logRB_le : Real.log quadRB ≤ 69284267460642590255331 / 10^23 := by
  refine logUpperRow 0 44 532918306117677937656 69284267460642590255331 ?_ ?_ ?_ ?_
  · norm_num [quadRB, quadRR, quadEta]
  · norm_num
  · norm_num [quadRB, quadRR, quadEta]
  · norm_num [logUpperFive]

theorem logRD_le : Real.log quadRD ≤ 504780723769708413521386 / 10^23 := by
  refine logUpperRow 7 12 486332932995450143997 504780723769708413521386 ?_ ?_ ?_ ?_
  · norm_num [quadRD, quadRR, quadEta]
  · norm_num
  · norm_num [quadRD, quadRR, quadEta]
  · norm_num [logUpperFive]

end Noiseberg

end LogRows

section Base

/-!
The base tangent and the common ceiling. Three one-sided log bounds suffice
to control the intercept. The two slopes agree as exact rational expressions.
-/

namespace Noiseberg

open Real

/-- Write the base tangent in intercept and slope form. This identity
does not require constraints on the evaluation point. -/
theorem privatePlane_affine (p q β η p₀ q₀ : ℝ) :
    let A₀ := 1 + p₀ + q₀ / 2
    let N₀ := 1 + p₀ / 2 + q₀
    let V₀ := (1 + p₀) / (1 + p₀ / 2)
    let πp := (1 + η) / A₀ + β / (2 * N₀) + β * (1 / ((1 + p₀) * (2 + p₀)))
    let πq := (1 + η) / (2 * A₀) + β / N₀
    privatePlane p q β η p₀ q₀ =
      (1 + η) * log A₀ + β * (log N₀ + log V₀) - πp * p₀ - πq * q₀ +
        πp * p + πq * q := by
  dsimp only [privatePlane]
  simp only [div_mul_eq_div_div]
  ring

theorem quadPP_pos : 0 < quadPP := by
  unfold quadPP quadA0 quadN0 quadBeta quadEta quadP0 quadQ0
  positivity

theorem quadPQ_pos : 0 < quadPQ := by
  unfold quadPQ quadA0 quadN0 quadBeta quadEta quadP0 quadQ0
  positivity

/-- All fixed hypotheses needed in the unbounded private-square reduction. -/
theorem quad_square_parameters :
    1 + quadP0 / 2 + quadQ0 ≤ 1 + 2000000 ∧
    999 / 1000 ≤ quadBeta ∧ quadBeta ≤ 1 ∧ 0 ≤ quadEta ∧ quadEta ≤ 1 / 3000 ∧
    500000 ≤ quadP0 ∧ 0 ≤ quadQ0 := by
  norm_num [quadP0, quadQ0, quadBeta, quadEta]

/-- Insert the three upper log endpoints. All remaining arithmetic is rational. -/
theorem base_intercept_of_logs
    (hA : log quadA0 ≤ 1315243545314994568538122 / 10^23)
    (hN : log quadN0 ≤ 1247750175574423560666643 / 10^23)
    (hV : log quadV0 ≤ 69314522784807323222797 / 10^23) :
    (1 + quadEta) * log quadA0 + quadBeta * (log quadN0 + log quadV0) -
      quadPP * quadP0 - quadPQ * quadQ0 ≤ quadGoal := by
  have h := add_le_add
    (mul_le_mul_of_nonneg_left hA (by norm_num [quadEta] : 0 ≤ 1 + quadEta))
    (mul_le_mul_of_nonneg_left (add_le_add hN hV) (by norm_num [quadBeta] : 0 ≤ quadBeta))
  refine (sub_le_sub (sub_le_sub h (le_refl (quadPP * quadP0))) (le_refl (quadPQ * quadQ0))).trans ?_
  norm_num [quadGoal, gaussianCeiling, quadPP, quadPQ, quadA0, quadN0,
    quadP0, quadQ0, quadBeta, quadEta]

theorem base_plane_eq (p q : ℝ) :
    privatePlane p q quadBeta quadEta quadP0 quadQ0 =
      (1 + quadEta) * log quadA0 + quadBeta * (log quadN0 + log quadV0) -
        quadPP * quadP0 - quadPQ * quadQ0 + quadPP * p + quadPQ * q := by
  have hN : 1 + quadP0 / 2 + quadQ0 = quadN0 := by unfold quadN0; ring
  have hV : (1 + quadP0) / (1 + quadP0 / 2) = quadV0 := by norm_num [quadV0, quadP0]
  have h := privatePlane_affine p q quadBeta quadEta quadP0 quadQ0
  dsimp only at h
  rw [hN, hV] at h
  unfold quadPP quadPQ quadA0
  rw [add_comm quadP0 1, add_comm quadP0 2]
  exact h

/-- The ceiling dominates the base plane everywhere. Only its intercept
has changed, so the comparison also holds outside the nonnegative cone. -/
theorem base_le (p q : ℝ) :
    privatePlane p q quadBeta quadEta quadP0 quadQ0 ≤ quadGoal + quadPP * p + quadPQ * q := by
  rw [base_plane_eq]
  exact add_le_add (add_le_add (base_intercept_of_logs logA0_le logN0_le logV0_le)
    le_rfl) le_rfl

/-- At these fixed parameters, proving the ceiling on the two private axes
suffices for arbitrary feasible splits at each pair of total powers. -/
theorem quad_reduce {p q u v : ℝ}
    (hu : 0 ≤ u) (hup : u ≤ p) (hv : 0 ≤ v) (hvq : v ≤ q)
    (h₁ : privateScore p q u 0 1 quadBeta quadEta ≤ quadGoal + quadPP * p + quadPQ * q)
    (h₂ : privateScore p q 0 v 1 quadBeta quadEta ≤ quadGoal + quadPP * p + quadPQ * q) :
    privateScore p q u v 1 quadBeta quadEta ≤ quadGoal + quadPP * p + quadPQ * q := by
  obtain ⟨hN, hβ, hβ', hη, hη', hp₀, hq₀⟩ := quad_square_parameters
  exact privateScore_reduce_unbounded hu hup hv hvq hN hβ hβ' hη hη' hp₀ hq₀ (base_le p q) h₁ h₂

end Noiseberg

end Base

section LogLoss

/-! Quadratic lower bound for the loss to a logarithmic tangent. -/
namespace Noiseberg

noncomputable section

private def remLog (x : ℝ) := (x - 1) * (x + 5) / (2 * (1 + 2*x)) - Real.log x

private def logLossSlope (x : ℝ) := (x - 1)^3 / (x * (2*x+1)^2)

private lemma remDeriv {x : ℝ} (hx : 0 < x) : HasDerivAt remLog (logLossSlope x) x := by
  have id' := hasDerivAt_id' x
  have hd := ((id'.sub_const 1).mul (id'.add_const 5)).div
    (((id'.const_mul 2).const_add 1).const_mul 2) (by dsimp; positivity)
  convert hd.sub (Real.hasDerivAt_log hx.ne') using 1 <;> try rfl
  unfold logLossSlope
  dsimp
  field_simp
  ring

theorem logLoss {x : ℝ} (hx : 0 < x) :
    3 * (x-1)^2 / (2*(1+2*x)) ≤ x - 1 - Real.log x := by
  have hc : ∀ t : ℝ, 0 < t → ContinuousAt remLog t :=
    fun _ ht => (remDeriv ht).continuousAt
  have h : remLog 1 ≤ remLog x := by
    rcases le_total 1 x with h | h
    · have hmono : MonotoneOn remLog (Set.Ici 1) := by
        apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := logLossSlope) (convex_Ici 1)
        · exact fun t ht => (hc t (lt_of_lt_of_le zero_lt_one ht)).continuousWithinAt
        · exact fun t ht => (remDeriv (lt_of_lt_of_le zero_lt_one
            (Set.mem_Ici.mp (interior_subset ht)))).hasDerivWithinAt
        · intro t ht
          have ht1 := Set.mem_Ici.mp (interior_subset ht)
          have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
          exact div_nonneg (pow_nonneg (sub_nonneg.mpr ht1) _) (by positivity)
      exact hmono (Set.mem_Ici.mpr le_rfl) h h
    · have hanti : AntitoneOn remLog (Set.Ioc 0 1) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := logLossSlope) (convex_Ioc 0 1)
        · exact fun t ht => (hc t ht.1).continuousWithinAt
        · exact fun t ht => (remDeriv (Set.mem_Ioc.mp (interior_subset ht)).1).hasDerivWithinAt
        · intro t ht
          obtain ⟨ht0, ht1⟩ := Set.mem_Ioc.mp (interior_subset ht)
          apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
          rw [show (3:ℕ) = 2+1 from rfl, pow_succ]
          exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr ht1)
      exact hanti ⟨hx,h⟩ ⟨zero_lt_one, le_rfl⟩ h
  simp only [remLog, sub_self, zero_mul, zero_div, Real.log_one] at h
  have hden : 0 < 2*(1+2*x) := by positivity
  field_simp at h ⊢
  linarith

end
end Noiseberg

namespace Noiseberg

/-- Remainder of the optimized private logarithms about the contact at r.
The constants independent of x cancel before applying this inequality. -/
theorem privateRemainder {x r b η : ℝ} (hx : 2 < x) (hr : 2 < r)
    (hb : 0 ≤ b) (he : 0 ≤ η) :
    b * Real.log (x * (r - 2) / (r * (x - 2))) + η * Real.log (x / r) -
      (η / r - 2*b / (r * (r-2))) * (x-r) ≤
    (x-r)^2 * (2*b / (r*(r-2)*(x-2)) - 3*η / (2*r*(r+2*x))) := by
  have hx0 : 0 < x := by linarith
  have hr0 : 0 < r := by linarith
  have hx2 := sub_pos.mpr hx
  have hr2 := sub_pos.mpr hr
  have h₁ := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (show 0 < x * (r - 2) / (r * (x - 2)) by positivity)) hb
  have h₂ := mul_le_mul_of_nonneg_left
    (logLoss (show 0 < x / r by positivity)) he
  have first : b * Real.log (x * (r - 2) / (r * (x - 2))) +
      2*b / (r*(r-2)) * (x-r) ≤ (x-r)^2 * (2*b / (r*(r-2)*(x-2))) := by
    refine le_trans (add_le_add_left h₁ _) ?_
    apply le_of_eq
    field_simp
    ring
  have second : η * Real.log (x / r) - η/r * (x-r) ≤
      -( (x-r)^2 * (3*η / (2*r*(r+2*x)))) := by
    have eq : η * (3 * (x/r-1)^2 / (2*(1+2*(x/r)))) =
        (x-r)^2 * (3*η / (2*r*(r+2*x))) := by
      field_simp
    rw [eq] at h₂
    have eq' : η/r * (x-r) = η * (x/r-1) := by field_simp
    rw [eq']
    linarith only [h₂]
  linarith only [first, second]

end Noiseberg

end LogLoss

section OutputLoss

/-! Lower bound on the weighted loss of the two output logarithms to their tangents. -/
namespace Noiseberg

private lemma lossMonotone {s t V M : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hV : 0 < V) (hM : 0 ≤ M) :
    s^2 / (2 * (V + M * s)) ≤ t^2 / (2 * (V + M * t)) := by
  have ht := hs.trans hst
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [mul_nonneg (sub_nonneg.mpr hst)
    (show 0 ≤ V * (s + t) + M * s * t by positivity)]

private lemma twoCauchy {c d p q : ℝ} (u v : ℝ) (hc : 0 < c) (hd : 0 < d)
    (hp : 0 < p) (hq : 0 < q) :
    (c*u + d*v)^2 / (2 * (c^2*p + d^2*q)) ≤ u^2/(2*p) + v^2/(2*q) := by
  have hw : 0 < c^2*p + d^2*q := by positivity
  field_simp
  linarith only [sq_nonneg (c*p*v - d*q*u)]

private lemma lossDenom {a c M : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hm : c/a ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    c^2 * ((1+t)/a) ≤ c^2/a + M * (c*t) := by
  calc
    _ = c^2/a + c/a * (c*t) := by field_simp
    _ ≤ _ := by gcongr

private lemma singleLoss {z a : ℝ} (hz : 0 < z) (ha : 0 < a) :
    |z-1|^2 / (2*((1+|z-1|)/a)) ≤ a * (z - 1 - Real.log z) := by
  rw [sq_abs]
  calc
    _ = a * (3*(z-1)^2 / (2*(3*(1+|z-1|)))) := by field_simp
    _ ≤ a * (3*(z-1)^2 / (2*(1+2*z))) := by
      apply mul_le_mul_of_nonneg_left _ ha.le
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      linarith only [le_abs_self (z-1), abs_nonneg (z-1)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (logLoss hz) ha.le

/-- The two axes enter through the same linear relation between output displacements.
The bounds on the contact outputs are the three rational tests in direct/check.py. -/
theorem outputLoss {a b J L J₀ L₀ x r V M : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hJ : 0 < J) (hL : 0 < L)
    (hJ₀ : 0 < J₀) (hL₀ : 0 < L₀) (hV : 0 < V) (hM : 0 ≤ M)
    (hvar : (2 * J₀ / 3)^2 / a + (4 * L₀ / 3)^2 / b ≤ V)
    (hJm : (2 * J₀ / 3) / a ≤ M) (hLm : (4 * L₀ / 3) / b ≤ M)
    (hdisp : 3 * (x-r) = 4 * (L-L₀) - 2 * (J-J₀)) :
    (x-r)^2 / (2 * (V + M * |x-r|)) ≤
      a * (J/J₀ - 1 - Real.log (J/J₀)) + b * (L/L₀ - 1 - Real.log (L/L₀)) := by
  let c := 2 * J₀ / 3
  let d := 4 * L₀ / 3
  let t := |J/J₀ - 1|
  let u := |L/L₀ - 1|
  have hc : 0 < c := by unfold c; positivity
  have hd : 0 < d := by unfold d; positivity
  have ht : 0 ≤ t := abs_nonneg _
  have hu : 0 ≤ u := abs_nonneg _
  have hR : |x-r| ≤ c*t + d*u := by
    have eq : x-r = d*(L/L₀-1) - c*(J/J₀-1) := by
      calc
        _ = (4*(L-L₀) - 2*(J-J₀))/3 := by linarith only [hdisp]
        _ = _ := by unfold c d; field_simp
    rw [eq]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hd, abs_of_pos hc, add_comm]
  have hden : c^2 * ((1+t)/a) + d^2 * ((1+u)/b) ≤ V + M * (c*t + d*u) := by
    have h₁ := lossDenom ha hc hJm ht
    have h₂ := lossDenom hb hd hLm hu
    change c^2 / a + d^2 / b ≤ V at hvar
    linarith only [h₁, h₂, hvar]
  calc
    _ = |x-r|^2 / (2 * (V + M * |x-r|)) := by rw [sq_abs]
    _ ≤ (c*t + d*u)^2 / (2 * (V + M * (c*t + d*u))) :=
      lossMonotone (abs_nonneg _) hR hV hM
    _ ≤ (c*t + d*u)^2 / (2 * (c^2 * ((1+t)/a) + d^2 * ((1+u)/b))) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left hden (by norm_num))
    _ ≤ t^2 / (2*((1+t)/a)) + u^2 / (2*((1+u)/b)) :=
      twoCauchy t u hc hd (by positivity) (by positivity)
    _ ≤ _ := add_le_add (singleLoss (div_pos hJ hJ₀) ha)
        (singleLoss (div_pos hL hL₀) hb)

/-- Above the cutoff, the larger affine denominator is convenient for clearing
the rational curvature bound. This holds also at x = r. -/
theorem outputLossCutoff {a b J L J₀ L₀ x r V M k : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hJ : 0 < J) (hL : 0 < L)
    (hJ₀ : 0 < J₀) (hL₀ : 0 < L₀) (hV : 0 < V) (hM : 0 ≤ M)
    (hvar : (2 * J₀ / 3)^2 / a + (4 * L₀ / 3)^2 / b ≤ V)
    (hJm : (2 * J₀ / 3) / a ≤ M) (hLm : (4 * L₀ / 3) / b ≤ M)
    (hdisp : 3 * (x-r) = 4 * (L-L₀) - 2 * (J-J₀)) (hkx : k ≤ x) (hkr : k ≤ r) :
    (x-r)^2 / (2 * (V + M * (x+r-2*k))) ≤
      a * (J/J₀ - 1 - Real.log (J/J₀)) + b * (L/L₀ - 1 - Real.log (L/L₀)) := by
  refine le_trans ?_ (outputLoss ha hb hJ hL hJ₀ hL₀ hV hM hvar hJm hLm hdisp)
  have he : |x-r| ≤ x+r-2*k := abs_le.mpr ⟨by linarith, by linarith⟩
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
  gcongr

end Noiseberg

end OutputLoss

section AxisTangent

/-! A common axis certificate for either assignment of the users. -/
namespace Noiseberg

open Real
noncomputable section

def axisJ (x y : ℝ) : ℝ := 1 + y + x / 2

def axisLevel (x y a b η : ℝ) : ℝ :=
  a * log (axisJ x y) + b * log (axisJ y x) + η * log (1 + y / 2)

def axisDH (b η r : ℝ) : ℝ := η / r - 2*b / (r*(r-2))

def axisTX (a b η r s : ℝ) : ℝ :=
  a / (2 * axisJ r s) + b / axisJ s r + axisDH b η r

def axisTY (a b η r s : ℝ) : ℝ :=
  a / axisJ r s + b / (2 * axisJ s r) + η / (s+2)

/-- Fixed tests at the shifted contact. Only the intercept test contains logarithms. -/
structure AxisChecks (a b η r s k V M px py I : ℝ) : Prop where
  ha : 0 < a
  hb : 0 < b
  hη : 0 < η
  hk : 2 < k
  hr : k ≤ r
  hs : 0 ≤ s
  hV : 0 < V
  hM : 0 ≤ M
  hvar : (2 * axisJ r s / 3)^2 / a + (4 * axisJ s r / 3)^2 / b ≤ V
  hJm : (2 * axisJ r s / 3) / a ≤ M
  hLm : (4 * axisJ s r / 3) / b ≤ M
  quad : QuadraticCoeffs b η r k V M
  htx : axisTX a b η r s ≤ px
  hty : axisTY a b η r s ≤ py
  intercept : axisLevel r s a b η + privateH r b η -
    axisTX a b η r s * r - axisTY a b η r s * s ≤ I

/-- At small x on the reverse axis the private tangent at h = 0 suffices. -/
structure AxisSmallChecks (a b η r s k I : ℝ) : Prop where
  cap : η * (k-2) ≤ 2*b
  slope : 0 ≤ axisDH b η r
  intercept : axisLevel r s a b η + (b + η) * log 2 -
    (axisTX a b η r s - axisDH b η r) * r - axisTY a b η r s * s ≤ I

variable {a b η r s k V M px py I x y w : ℝ}

private lemma axisJ_pos (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 < axisJ x y := by
  unfold axisJ
  positivity

private lemma axisLoss_eq (a : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    a * (axisJ x y / axisJ r s - 1 - log (axisJ x y / axisJ r s)) =
      a * log (axisJ r s) - a * log (axisJ x y) +
      a / (2 * axisJ r s) * (x-r) + a / axisJ r s * (y-s) := by
  have hJ := axisJ_pos hx hy
  have hJ₀ := axisJ_pos hr hs
  rw [log_div hJ.ne' hJ₀.ne']
  have he : a * (axisJ x y / axisJ r s - 1) =
      a / (2 * axisJ r s) * (x-r) + a / axisJ r s * (y-s) := by
    field_simp
    unfold axisJ
    ring
  linarith only [he]

private lemma axisY_tangent (hy : 0 ≤ y) (hs : 0 ≤ s) (hη : 0 < η) :
    η * log (1+y/2) ≤ η * log (1+s/2) + η/(s+2) * (y-s) := by
  have hy₀ : 0 < 1 + y/2 := by positivity
  have hs₀ : 0 < 1 + s/2 := by positivity
  have h := log_le_sub_one_of_pos (div_pos hy₀ hs₀)
  rw [log_div hy₀.ne' hs₀.ne'] at h
  have he : (1+y/2)/(1+s/2) - 1 = (y-s)/(s+2) := by
    field_simp
    ring
  rw [he] at h
  rw [div_mul_eq_mul_div, mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_left h hη.le]

/-- The two log losses are exactly the available slack in the first two
tangents. The third tangent is used without its slack. -/
private lemma axisLevel_tangent (hc : AxisChecks a b η r s k V M px py I)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    axisLevel x y a b η +
      (a * (axisJ x y / axisJ r s - 1 - log (axisJ x y / axisJ r s)) +
       b * (axisJ y x / axisJ s r - 1 - log (axisJ y x / axisJ s r))) ≤
    axisLevel r s a b η + (axisTX a b η r s - axisDH b η r) * (x-r) +
      axisTY a b η r s * (y-s) := by
  have hr : 0 ≤ r := by linarith only [hc.hk, hc.hr]
  rw [axisLoss_eq a hx hy hr hc.hs, axisLoss_eq b hy hx hc.hs hr]
  unfold axisLevel axisTX axisTY
  linarith only [axisY_tangent hy hc.hs hc.hη]

private lemma axisPay (hc : AxisChecks a b η r s k V M px py I)
    (hx : k ≤ x) (hy : 0 ≤ y) :
    privateH x b η - privateH r b η - axisDH b η r * (x-r) ≤
      a * (axisJ x y / axisJ r s - 1 - log (axisJ x y / axisJ r s)) +
      b * (axisJ y x / axisJ s r - 1 - log (axisJ y x / axisJ s r)) := by
  have hx₂ := hc.hk.trans_le hx
  have hr₂ := hc.hk.trans_le hc.hr
  have hx₀ : 0 ≤ x := by linarith only [hx₂]
  have hr₀ : 0 ≤ r := by linarith only [hr₂]
  have hdisp : 3 * (x-r) =
      4 * (axisJ y x - axisJ s r) - 2 * (axisJ x y - axisJ r s) := by
    unfold axisJ
    ring
  have hLoss := outputLossCutoff hc.ha hc.hb (axisJ_pos hx₀ hy) (axisJ_pos hy hx₀)
    (axisJ_pos hr₀ hc.hs) (axisJ_pos hc.hs hr₀) hc.hV hc.hM
    hc.hvar hc.hJm hc.hLm hdisp hx hc.hr
  have hPay := mul_le_mul_of_nonneg_left
    (quadraticBound hc.hk hc.hr hx hc.hV hc.hM hc.quad) (sq_nonneg (x-r))
  rw [← mul_div_assoc, mul_one] at hPay
  rw [privateH_sub hx₂ hr₂ hc.hb hc.hη]
  exact (privateRemainder hx₂ hr₂ hc.hb.le hc.hη.le).trans (hPay.trans hLoss)

/-- The relaxed envelope is bounded globally throughout the large-x range. -/
theorem axisEnvelopeTangent (hc : AxisChecks a b η r s k V M px py I)
    (hx : k ≤ x) (hy : 0 ≤ y) :
    axisLevel x y a b η + privateH x b η ≤ I + px*x + py*y := by
  have hx₀ : 0 ≤ x := by linarith only [hc.hk, hx]
  linarith only [axisPay hc hx hy, axisLevel_tangent hc hx₀ hy, hc.intercept,
    mul_le_mul_of_nonneg_right hc.htx hx₀, mul_le_mul_of_nonneg_right hc.hty hy]

private lemma axisLog_nonneg (a : ℝ) (ha : 0 < a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ a * (axisJ x y / axisJ r s - 1 - log (axisJ x y / axisJ r s)) :=
  mul_nonneg ha.le (sub_nonneg.mpr (log_le_sub_one_of_pos
    (div_pos (axisJ_pos hx hy) (axisJ_pos hr hs))))

theorem axisSmallTangent (hc : AxisChecks a b η r s k V M px py I)
    (hs : AxisSmallChecks a b η r s k I) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    axisLevel x y a b η + (b + η) * log 2 ≤ I + px*x + py*y := by
  have hr : 0 ≤ r := by linarith only [hc.hk, hc.hr]
  have htx : axisTX a b η r s - axisDH b η r ≤ px := (sub_le_self _ hs.slope).trans hc.htx
  linarith only [axisLevel_tangent hc hx hy, hs.intercept,
    axisLog_nonneg a hc.ha hx hy hr hc.hs, axisLog_nonneg b hc.hb hy hx hc.hs hr,
    mul_le_mul_of_nonneg_right htx hx, mul_le_mul_of_nonneg_right hc.hty hy]

/-- For either orientation, the large-x comparison holds for every physical split. -/
theorem axisTangent (hc : AxisChecks a b η r s k V M px py I)
    (hx : k ≤ x) (hw : 0 ≤ w) (hwy : w ≤ y) :
    privateScore y x w 0 a b η ≤ I + px*x + py*y := by
  have hx₀ : 0 ≤ x := by linarith only [hc.hk, hx]
  have hy := hw.trans hwy
  obtain ⟨hh, hh'⟩ := privateB_recip hw
  rw [privateScore_axis_eq hx₀ hy hw]
  exact le_trans (add_le_add le_rfl (privateB_le_H (hc.hk.trans_le hx) hh hh' hc.hb hc.hη))
    (axisEnvelopeTangent hc hx hy)

/-- If the zero-h intercept also passes, the same plane works at all powers.
For the reverse axis, swap the users before applying this theorem. -/
theorem axisTangentAll (hc : AxisChecks a b η r s k V M px py I)
    (hs : AxisSmallChecks a b η r s k I) (hx : 0 ≤ x) (hw : 0 ≤ w) (hwy : w ≤ y) :
    privateScore y x w 0 a b η ≤ I + px*x + py*y := by
  rcases le_total k x with hk | hk
  · exact axisTangent hc hk hw hwy
  have hy := hw.trans hwy
  obtain ⟨hh, hh'⟩ := privateB_recip hw
  have hcap := privateB_zero_cap hx hk hh hh' hc.hb.le hc.hη.le hs.cap
  rw [privateScore_axis_eq hx hy hw]
  exact le_trans (add_le_add le_rfl hcap) (axisSmallTangent hc hs hx hy)

end
end Noiseberg

end AxisTangent

section Contacts

/-! Exact axis checks for the two displaced contacts. The upper bounds for
the logarithms enter only through the three intercept comparisons. -/
namespace Noiseberg

private lemma beta_nn : 0 ≤ quadBeta := by norm_num [quadBeta]
private lemma eta_nn : 0 ≤ quadEta := by norm_num [quadEta]

theorem checksE :
    AxisChecks 1 quadBeta quadEta quadRE quadSE 6482 241000000000 360000 quadPQ quadPP quadGoal := by
  constructor
  case intercept =>
    have level := add_le_add (add_le_add (mul_le_mul_of_nonneg_left logEJ_le zero_le_one)
      (mul_le_mul_of_nonneg_left logEL_le beta_nn)) (mul_le_mul_of_nonneg_left logEY_le eta_nn)
    have priv := add_le_add (mul_le_mul_of_nonneg_left logEB_le beta_nn)
      (mul_le_mul_of_nonneg_left logED_le eta_nn)
    refine (sub_le_sub (sub_le_sub (add_le_add level priv) le_rfl) le_rfl).trans ?_
    norm_num [axisTX, axisTY, axisJ, axisDH, QuadraticCoeffs,
    quadGoal, gaussianCeiling, quadPP, quadPQ, quadA0, quadN0, quadP0, quadQ0,
    quadRE, quadSE, quadRR, quadSR, quadBeta, quadEta]
  all_goals norm_num [axisTX, axisTY, axisJ, axisDH, QuadraticCoeffs,
    quadGoal, gaussianCeiling, quadPP, quadPQ, quadA0, quadN0, quadP0, quadQ0,
    quadRE, quadSE, quadRR, quadSR, quadBeta, quadEta]

theorem checksR :
    AxisChecks quadBeta 1 quadEta quadRR quadSR 6482 500000000000 700000 quadPP quadPQ quadGoal := by
  constructor
  case intercept =>
    have level := add_le_add (add_le_add (mul_le_mul_of_nonneg_left logRJ_le beta_nn)
      (mul_le_mul_of_nonneg_left logRL_le zero_le_one)) (mul_le_mul_of_nonneg_left logRY_le eta_nn)
    have priv := add_le_add (mul_le_mul_of_nonneg_left logRB_le zero_le_one)
      (mul_le_mul_of_nonneg_left logRD_le eta_nn)
    refine (sub_le_sub (sub_le_sub (add_le_add level priv) le_rfl) le_rfl).trans ?_
    norm_num [axisTX, axisTY, axisJ, axisDH, QuadraticCoeffs,
    quadGoal, gaussianCeiling, quadPP, quadPQ, quadA0, quadN0, quadP0, quadQ0,
    quadRE, quadSE, quadRR, quadSR, quadBeta, quadEta]
  all_goals norm_num [axisTX, axisTY, axisJ, axisDH, QuadraticCoeffs,
    quadGoal, gaussianCeiling, quadPP, quadPQ, quadA0, quadN0, quadP0, quadQ0,
    quadRE, quadSE, quadRR, quadSR, quadBeta, quadEta]

theorem smallR : AxisSmallChecks quadBeta 1 quadEta quadRR quadSR 6482 quadGoal := by
  constructor
  case intercept =>
    have level := add_le_add (add_le_add (mul_le_mul_of_nonneg_left logRJ_le beta_nn)
      (mul_le_mul_of_nonneg_left logRL_le zero_le_one)) (mul_le_mul_of_nonneg_left logRY_le eta_nn)
    have priv := mul_le_mul_of_nonneg_left logUpperTwo (add_nonneg zero_le_one eta_nn)
    refine (sub_le_sub (sub_le_sub (add_le_add level priv) le_rfl) le_rfl).trans ?_
    norm_num [axisTX, axisTY, axisJ, axisDH, QuadraticCoeffs,
    quadGoal, gaussianCeiling, quadPP, quadPQ, quadA0, quadN0, quadP0, quadQ0,
    quadRE, quadSE, quadRR, quadSR, quadBeta, quadEta]
  all_goals norm_num [axisTX, axisTY, axisJ, axisDH, QuadraticCoeffs,
    quadGoal, gaussianCeiling, quadPP, quadPQ, quadA0, quadN0, quadP0, quadQ0,
    quadRE, quadSE, quadRR, quadSR, quadBeta, quadEta]

end Noiseberg

end Contacts

section Gaussian

/-! Unconditional upper certificate for all powers, averaged row by row. -/
namespace Noiseberg

theorem global_certificate (p q u v : ℝ)
    (hu : 0 ≤ u) (hup : u ≤ p) (hv : 0 ≤ v) (hvq : v ≤ q) :
    privateScore p q u v 1 quadBeta quadEta ≤ quadGoal + quadPP * p + quadPQ * q := by
  apply quad_reduce hu hup hv hvq
  · rcases le_total q 6482 with h | h
    · exact (smallE hu hup (hv.trans hvq) h).trans (base_le p q)
    · rw [add_right_comm quadGoal]
      exact axisTangent checksE h hu hup
  · rw [privateScore_swap]
    exact axisTangentAll checksR smallR (hu.trans hup) hv hvq

theorem gaussian_plane {a b : ℝ} (ha : a ^ 2 = 1 / 2) (hb : b ^ 2 = 1 / 2) :
    HasPlane a b 512000 6400 (gaussianCeiling / Real.log 2) :=
  plane_from_global ha hb quadPP_pos.le quadPQ_pos.le global_certificate

open OMA.S_itp_gaussian_interference_channel

/-- This upper bound is in bits per channel use, with the exact natural-log
ceiling divided by log 2. It includes the closure and unbounded phase powers. -/
theorem gaussian_upper {a b : ℝ} (ha : a ^ 2 = 1 / 2) (hb : b ^ 2 = 1 / 2) :
    closure {p : ℝ × ℝ | InGaussianHKRegion a b 512000 6400 p.1 p.2} ⊆
      {p : ℝ × ℝ | p.1 + p.2 ≤ gaussianCeiling / Real.log 2} :=
  closed_bound (gaussian_plane ha hb)

end Noiseberg

end Gaussian

section Selection

/-!
Select one deterministic pair of codebooks for the joint error criterion.
The ensemble can have dependent entries. Only the book and the channel
noise are sampled independently. The final statement permits any finite
list of bad decoding events, for instance the six successive stages.
-/

open MeasureTheory
open scoped ENNReal

namespace Noiseberg

variable {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
variable (μ : Measure Ω) (ν : Measure Z) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Selection for arbitrary finite message sets. Outer probabilities suffice.
Taking measurable supersets before slicing avoids any joint measurability
assumption on a rule for choosing the decoder from the book. -/
theorem selectBook {I J : Type*} [Fintype I] [Fintype J]
    (E : I → J → Set (Ω × Z)) :
    ∃ b, (∑ i, ∑ j, ν.real (Prod.mk b ⁻¹' E i j)) ≤
      ∑ i, ∑ j, (μ.prod ν).real (E i j) := by
  let A (i : I) (j : J) := toMeasurable (μ.prod ν) (E i j)
  have hA (i : I) (j : J) : MeasurableSet (A i j) := measurableSet_toMeasurable _ _
  let cost (i : I) (j : J) (b : Ω) := ν.real (Prod.mk b ⁻¹' A i j)
  have hint (i : I) (j : J) : Integrable (cost i j) μ := by
    apply integrable_toReal_of_lintegral_ne_top
      (measurable_measure_prodMk_left (ν := ν) (hA i j)).aemeasurable
    rw [← Measure.prod_apply (hA i j)]
    exact measure_ne_top _ _
  have hmean (i : I) (j : J) : (∫ b, cost i j b ∂μ) = (μ.prod ν).real (E i j) := by
    unfold cost Measure.real
    rw [integral_toReal (measurable_measure_prodMk_left (ν := ν) (hA i j)).aemeasurable
      (Filter.Eventually.of_forall fun _ => measure_lt_top _ _), ← Measure.prod_apply (hA i j)]
    exact congrArg ENNReal.toReal (measure_toMeasurable _)
  have hrow (i : I) : Integrable (fun b => ∑ j, cost i j b) μ :=
    integrable_finsetSum _ fun j _ => hint i j
  obtain ⟨b, hb⟩ := exists_le_integral (integrable_finsetSum Finset.univ fun i _ => hrow i)
  refine ⟨b, le_trans ?_ (hb.trans_eq ?_)⟩
  · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      measureReal_mono (Set.preimage_mono (subset_toMeasurable (μ.prod ν) (E i j)))
  · rw [integral_finsetSum _ fun i _ => hrow i]
    exact Finset.sum_congr rfl fun i _ =>
      (integral_finsetSum _ fun j _ => hint i j).trans
        (Finset.sum_congr rfl fun j _ => hmean i j)

variable {M L n : ℕ}

/-- The normalization here is the one used by the pinned operational statement. -/
theorem selectBook_le [NeZero M] [NeZero L]
    (E : Fin M → Fin L → Set (Ω × Z)) {ε : ℝ}
    (hE : ∀ i j, (μ.prod ν).real (E i j) ≤ ε) :
    ∃ b, 1 / ((M * L : ℕ) : ℝ) * (∑ i, ∑ j, ν.real (Prod.mk b ⁻¹' E i j)) ≤ ε := by
  obtain ⟨b, hb⟩ := selectBook μ ν E
  refine ⟨b, ?_⟩
  have hcard : (0 : ℝ) < ((M * L : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos M) (NeZero.pos L))
  rw [one_div, inv_mul_le_iff₀ hcard]
  have hsum : (∑ i, ∑ j, (μ.prod ν).real (E i j)) ≤ ∑ _ : Fin M, ∑ _ : Fin L, ε :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hE i j
  exact hb.trans (hsum.trans_eq (by simp [mul_assoc]))

namespace Coding

open Filter Topology

/-- Fit whole periods of D symbols in every length n. The unused tail
provides power slack when the limiting active fraction α is below one. -/
theorem periodSchedule (D : ℕ) (hD : 0 < D) (α : ℝ) (ha : 0 < α) (ha' : α ≤ 1) :
    ∃ k : ℕ → ℕ, (∀ n, D * k n ≤ n) ∧ Tendsto k atTop atTop ∧
      Tendsto (fun n => (D : ℝ) * k n / n) atTop (𝓝 α) := by
  let β := α / D
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hb : 0 < β := div_pos ha hd
  have he : (D : ℝ) * β = α := mul_div_cancel₀ _ hd.ne'
  refine ⟨fun n => ⌊β * n⌋₊, ?_, tendsto_nat_floor_mul_atTop β hb, ?_⟩
  · intro n
    have h : (D : ℝ) * ⌊β * n⌋₊ ≤ (n : ℝ) := by
      calc
        _ ≤ D * (β * n) := mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) hd.le
        _ = α * n := by rw [← mul_assoc, he]
        _ ≤ n := mul_le_of_le_one_left (by positivity) ha'
    exact_mod_cast h
  · have h := ((tendsto_nat_floor_mul_div_atTop hb.le).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (D : ℝ)
    simpa only [Function.comp_def, he, mul_div_assoc] using h

/-- Convert a total bit rate to a grid of common and private indices.
Both layer rates are given in nats. The embedding works at every length. -/
theorem gridEmbedding (n : ℕ) (c p : ℝ) :
    Nonempty (Fin (Nat.max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * ((c + p) / Real.log 2))⌋₊) ↪
      (Fin ⌈Real.exp (n * c)⌉₊ × Fin ⌈Real.exp (n * p)⌉₊)) := by
  apply Function.Embedding.nonempty_of_card_le
  simp only [Fintype.card_fin, Fintype.card_prod]
  refine max_le (Nat.mul_pos (Nat.ceil_pos.mpr (Real.exp_pos _))
    (Nat.ceil_pos.mpr (Real.exp_pos _))) (Nat.floor_le_of_le ?_)
  have hlog := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  rw [Nat.cast_mul, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    mul_left_comm, mul_div_cancel₀ _ hlog, mul_add, Real.exp_add]
  exact mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (Real.exp_pos _).le (by positivity)

/-- Number of incorrect candidates when the layer book size is rounded up. -/
theorem rivalCount (r : ℝ) : ((⌈Real.exp r⌉₊ - 1 : ℕ) : ℝ) ≤ Real.exp r := by
  rw [Nat.cast_sub (Nat.ceil_pos.mpr (Real.exp_pos r)), Nat.cast_one]
  exact (sub_le_iff_le_add.mpr (Nat.ceil_lt_add_one (Real.exp_pos r).le).le)

abbrev Word (n : ℕ) := Fin n → ℝ

noncomputable def energy (x : Word n) : ℝ := ∑ t, x t ^ 2

/-- Replace only forbidden inputs. No deletion or renumbering of messages. -/
noncomputable def clip (P : ℝ) (x : Word n) : Word n :=
  if energy x ≤ n * P then x else 0

theorem clip_legal {P : ℝ} (hP : 0 ≤ P) (x : Word n) : energy (clip P x) ≤ n * P := by
  unfold clip
  split
  · assumption
  · simpa [energy] using mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hP

/-- Error under the two receiver equations for gain amplitudes a and b. -/
def jointError (a b : ℝ) (x y : Word n)
    (d₁ : Word n → Fin M) (d₂ : Word n → Fin L) (i : Fin M) (j : Fin L) :
    Set (Word n × Word n) :=
  {z | d₁ (fun t => x t + a * y t + z.1 t) ≠ i ∨
       d₂ (fun t => b * x t + y t + z.2 t) ≠ j}

/-- At a fixed book the joint error is a Borel event. -/
theorem jointError_measurable (a b : ℝ) (x y : Word n)
    {d₁ : Word n → Fin M} {d₂ : Word n → Fin L}
    (h₁ : Measurable d₁) (h₂ : Measurable d₂) (i : Fin M) (j : Fin L) :
    MeasurableSet (jointError a b x y d₁ d₂ i j) := by
  have u : Measurable (fun z : Word n × Word n => d₁ (fun t => x t + a * y t + z.1 t)) :=
    h₁.comp (by fun_prop)
  have v : Measurable (fun z : Word n × Word n => d₂ (fun t => b * x t + y t + z.2 t)) :=
    h₂.comp (by fun_prop)
  exact (measurableSet_eq_fun u (measurable_const (a := i))).compl.union
    (measurableSet_eq_fun v (measurable_const (a := j))).compl

/-- The selected error can be restated in the iterated Lebesgue integral
form used by the target, with any measurable joint density ρ. -/
theorem jointError_integral (ρ : Word n × Word n → ℝ≥0∞) (hρ : Measurable ρ)
    (a b : ℝ) (x y : Word n) {d₁ : Word n → Fin M} {d₂ : Word n → Fin L}
    (h₁ : Measurable d₁) (h₂ : Measurable d₂) (i : Fin M) (j : Fin L) :
    (volume.withDensity ρ).real (jointError a b x y d₁ d₂ i j) =
    (∫⁻ z₁ : Word n, ∫⁻ z₂ : Word n,
      if d₁ (fun t => x t + a * y t + z₁ t) ≠ i ∨ d₂ (fun t => b * x t + y t + z₂ t) ≠ j
      then ρ (z₁, z₂) else 0).toReal := by
  classical
  have h := jointError_measurable a b x y h₁ h₂ i j
  rw [measureReal_def, withDensity_apply _ h, ← lintegral_indicator h, Measure.volume_eq_prod,
    lintegral_prod _ (hρ.indicator h).aemeasurable]
  apply congrArg ENNReal.toReal
  apply lintegral_congr
  intro z₁
  apply lintegral_congr
  intro z₂
  by_cases he : (z₁, z₂) ∈ jointError a b x y d₁ d₂ i j
  · rw [Set.indicator_of_mem he]
    exact (if_pos he).symm
  · rw [Set.indicator_of_notMem he]
    exact (if_neg he).symm

variable {K : Type*} [Fintype K]

/-- At one stage, K indexes the wrong candidates only. Their scores can be
dependent. Once marginalization gives the exponential moment, this bound
does not depend on the input distribution. -/
theorem rivalBound (score : K → Ω → ℝ) (r t : ℝ)
    (hcount : (Fintype.card K : ℝ) ≤ Real.exp r)
    (hint : ∀ k, Integrable (fun w => Real.exp (score k w)) μ)
    (hmean : ∀ k, (∫ w, Real.exp (score k w) ∂μ) ≤ 1) :
    μ.real {w | ∃ k, r + t < score k w} ≤ Real.exp (-t) := by
  let A (k : K) := {w | Real.exp (r + t) ≤ Real.exp (score k w)}
  have sub : {w | ∃ k, r + t < score k w} ⊆ ⋃ k, A k := by
    rintro w ⟨k, hk⟩
    exact Set.mem_iUnion.mpr ⟨k, Real.exp_le_exp.mpr hk.le⟩
  have one (k : K) : μ.real (A k) ≤ 1 / Real.exp (r + t) := by
    rw [le_div_iff₀' (Real.exp_pos _)]
    exact (mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le) (hint k) _).trans (hmean k)
  refine (measureReal_mono sub).trans ((measureReal_iUnion_fintype_le A).trans ?_)
  calc
    _ ≤ ∑ _ : K, 1 / Real.exp (r + t) := Finset.sum_le_sum fun k _ => one k
    _ = (Fintype.card K : ℝ) * (1 / Real.exp (r + t)) := by simp
    _ ≤ Real.exp r * (1 / Real.exp (r + t)) := by gcongr
    _ = Real.exp (-t) := by
      rw [← mul_div_assoc, mul_one, ← Real.exp_sub]
      ring_nf

/-- Use one book for both receivers. A joint error on the unmodified
channel must imply one of the listed failures. The two overload
probabilities and the stage probabilities can have different budgets. -/
theorem selectClipped [NeZero M] [NeZero L]
    (noise : Measure (Word n × Word n)) [IsProbabilityMeasure noise]
    (a b : ℝ) {P Q ε : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (X : Ω → Fin M → Word n) (Y : Ω → Fin L → Word n)
    (D : Ω → Word n → Fin M) (F : Ω → Word n → Fin L)
    (hD : ∀ w, Measurable (D w)) (hF : ∀ w, Measurable (F w))
    (bad : Fin M → Fin L → K → Set (Ω × (Word n × Word n)))
    (cover : ∀ w i j z, z ∈ jointError a b (X w i) (Y w j) (D w) (F w) i j →
      ∃ k, (w, z) ∈ bad i j k)
    (budget : ∀ i j, μ.real {w | n * P < energy (X w i)} +
      μ.real {w | n * Q < energy (Y w j)} +
      (∑ k, (μ.prod noise).real (bad i j k)) ≤ ε) :
    ∃ (x : Fin M → Word n) (y : Fin L → Word n)
      (d₁ : Word n → Fin M) (d₂ : Word n → Fin L),
      Measurable d₁ ∧ Measurable d₂ ∧
      (∀ i, energy (x i) ≤ n * P) ∧ (∀ j, energy (y j) ≤ n * Q) ∧
      1 / ((M * L : ℕ) : ℝ) *
        (∑ i, ∑ j, noise.real (jointError a b (x i) (y j) d₁ d₂ i j)) ≤ ε := by
  let U (i : Fin M) := {w | n * P < energy (X w i)}
  let V (j : Fin L) := {w | n * Q < energy (Y w j)}
  let E (i : Fin M) (j : Fin L) := {s : Ω × (Word n × Word n) |
    s.2 ∈ jointError a b (clip P (X s.1 i)) (clip Q (Y s.1 j)) (D s.1) (F s.1) i j}
  have bound (i : Fin M) (j : Fin L) : (μ.prod noise).real (E i j) ≤ ε := by
    have sub : E i j ⊆ ((U i ∪ V j) ×ˢ Set.univ) ∪ ⋃ k, bad i j k := by
      rintro ⟨w, z⟩ hz
      by_cases hx : energy (X w i) ≤ n * P
      · by_cases hy : energy (Y w j) ≤ n * Q
        · right
          apply Set.mem_iUnion.mpr
          apply cover w i j z
          simpa only [E, Set.mem_ofPred_eq, clip, if_pos hx, if_pos hy] using hz
        · exact Or.inl ⟨Or.inr (lt_of_not_ge hy), Set.mem_univ _⟩
      · exact Or.inl ⟨Or.inl (lt_of_not_ge hx), Set.mem_univ _⟩
    refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans ?_)
    rw [measureReal_prod_prod, probReal_univ, mul_one]
    exact (add_le_add (measureReal_union_le _ _) (measureReal_iUnion_fintype_le _)).trans
      (budget i j)
  obtain ⟨w, hw⟩ := selectBook_le μ noise E bound
  exact ⟨fun i => clip P (X w i), fun j => clip Q (Y w j), D w, F w, hD w, hF w,
    fun _ => clip_legal hP _, fun _ => clip_legal hQ _, hw⟩

end Coding
end Noiseberg

end Selection

section Books

/-! Each unused word is independent of every measurable function of the
transmitted words and the channel noise. -/
open MeasureTheory ProbabilityTheory

namespace Noiseberg.Coding

section Products
variable {A B X Y R : Type*} [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace R]
  {μ : Measure A} {ν : Measure B} {ξ : Measure X} {υ : Measure Y} {ρ : Measure R}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
  [IsProbabilityMeasure υ] [IsProbabilityMeasure ρ]
  {f : A → X} {g : B → Y}

/-- A rival in the left book remains independent when a second book is sampled. -/
theorem rivalLeft {w : A → R}
    (h : MeasurePreserving (fun a => (f a, w a)) μ (ξ.prod ρ))
    (hg : MeasurePreserving g ν υ) :
    MeasurePreserving (fun p : A × B => ((f p.1, g p.2), w p.1))
      (μ.prod ν) ((ξ.prod υ).prod ρ) := by
  have ha := (measurePreserving_prodAssoc ξ ρ υ).comp (h.prod hg)
  have hb := ((MeasurePreserving.id ξ).prod (Measure.measurePreserving_swap (μ := ρ) (ν := υ))).comp ha
  exact (measurePreserving_prodAssoc ξ υ ρ).symm.comp hb

omit [IsProbabilityMeasure ξ] in
theorem rivalRight {w : B → R}
    (hf : MeasurePreserving f μ ξ)
    (h : MeasurePreserving (fun b => (g b, w b)) ν (υ.prod ρ)) :
    MeasurePreserving (fun p : A × B => ((f p.1, g p.2), w p.2))
      (μ.prod ν) ((ξ.prod υ).prod ρ) :=
  (measurePreserving_prodAssoc ξ υ ρ).symm.comp (hf.prod h)

theorem rivalEval {I : Type*} [Fintype I] (π : Measure X) [IsProbabilityMeasure π]
    {i j : I} (hne : j ≠ i) :
    MeasurePreserving (fun b : I → X => (b i, b j))
      (Measure.pi (fun _ : I => π)) (π.prod π) := by
  have hi := measurePreserving_eval (fun _ : I => π) i
  have hj := measurePreserving_eval (fun _ : I => π) j
  have h := (iIndepFun_pi (μ := fun _ : I => π) (X := fun _ => @id X)
    (fun _ => measurable_id.aemeasurable)).indepFun hne.symm
  refine ⟨hi.measurable.prodMk hj.measurable, ?_⟩
  exact (h.map_prod_eq_prod_map_map hi.measurable.aemeasurable hj.measurable.aemeasurable).trans
    (congrArg₂ Measure.prod hi.map_eq hj.map_eq)


omit [IsProbabilityMeasure μ] in
/-- Apply the observation to the true inputs only. -/
theorem rivalObserve {w : A → R} (h : MeasurePreserving (fun a => (f a, w a)) μ (ξ.prod ρ))
    {F : X → Y} (hF : Measurable F) :
    μ.map (fun a => (F (f a), w a)) = (ξ.map F).prod ρ :=
  (((hF.measurePreserving ξ).prod (MeasurePreserving.id ρ)).comp h).map_eq

end Products

noncomputable section

abbrev BookPair (n C P D Q : ℕ) :=
  ((Fin C → Word n) × (Fin P → Word n)) × ((Fin D → Word n) × (Fin Q → Word n))

abbrev Sent (n : ℕ) := ((Word n × Word n) × (Word n × Word n)) × (Word n × Word n)

variable {n C P D Q : ℕ}

abbrev bookLaw (C P D Q : ℕ) (c p d q : Measure (Word n)) : Measure (BookPair n C P D Q) :=
  ((Measure.pi (fun _ : Fin C => c)).prod (Measure.pi (fun _ : Fin P => p))).prod
    ((Measure.pi (fun _ : Fin D => d)).prod (Measure.pi (fun _ : Fin Q => q)))

abbrev sentLaw (c p d q : Measure (Word n)) (z : Measure (Word n × Word n)) : Measure (Sent n) :=
  ((c.prod p).prod (d.prod q)).prod z

def transmitted (i : Fin C × Fin P) (j : Fin D × Fin Q)
    (w : BookPair n C P D Q × (Word n × Word n)) : Sent n :=
  (((w.1.1.1 i.1, w.1.1.2 i.2), (w.1.2.1 j.1, w.1.2.2 j.2)), w.2)

variable (c p d q : Measure (Word n)) (z : Measure (Word n × Word n))
  [IsProbabilityMeasure c] [IsProbabilityMeasure p] [IsProbabilityMeasure d]
  [IsProbabilityMeasure q] [IsProbabilityMeasure z]
  (i : Fin C × Fin P) (j : Fin D × Fin Q)

private theorem pairedEval (u v : Measure (Word n)) [IsProbabilityMeasure u]
    [IsProbabilityMeasure v] (k : Fin C × Fin P) :
    MeasurePreserving (fun a : (Fin C → Word n) × (Fin P → Word n) => (a.1 k.1, a.2 k.2))
      ((Measure.pi (fun _ : Fin C => u)).prod (Measure.pi (fun _ : Fin P => v))) (u.prod v) :=
  (measurePreserving_eval (fun _ => u) k.1).prod (measurePreserving_eval (fun _ => v) k.2)

/-- The two words tested for a sender's power overflow have their original product law. -/
theorem bookSender1 :
    MeasurePreserving (fun w : BookPair n C P D Q => (w.1.1 i.1, w.1.2 i.2))
      (bookLaw C P D Q c p d q) (c.prod p) :=
  (pairedEval c p i).comp (measurePreserving_fst (μ := _) (ν := _))

theorem bookSender2 :
    MeasurePreserving (fun w : BookPair n C P D Q => (w.2.1 j.1, w.2.2 j.2))
      (bookLaw C P D Q c p d q) (d.prod q) :=
  (pairedEval d q j).comp (measurePreserving_snd (μ := _) (ν := _))

theorem transmitted_law :
    MeasurePreserving (transmitted i j) ((bookLaw C P D Q c p d q).prod z) (sentLaw c p d q z) :=
  ((pairedEval c p i).prod (pairedEval d q j)).prod (MeasurePreserving.id z)

theorem rivalC {r : Fin C} (hr : r ≠ i.1) :
    MeasurePreserving (fun w => (transmitted i j w, w.1.1.1 r))
      ((bookLaw C P D Q c p d q).prod z) ((sentLaw c p d q z).prod c) :=
  rivalLeft (rivalLeft (rivalLeft (rivalEval c hr) (measurePreserving_eval (fun _ => p) i.2))
    (pairedEval d q j)) (MeasurePreserving.id z)

theorem rivalP {r : Fin P} (hr : r ≠ i.2) :
    MeasurePreserving (fun w => (transmitted i j w, w.1.1.2 r))
      ((bookLaw C P D Q c p d q).prod z) ((sentLaw c p d q z).prod p) :=
  rivalLeft (rivalLeft (rivalRight (measurePreserving_eval (fun _ => c) i.1) (rivalEval p hr))
    (pairedEval d q j)) (MeasurePreserving.id z)

theorem rivalD {r : Fin D} (hr : r ≠ j.1) :
    MeasurePreserving (fun w => (transmitted i j w, w.1.2.1 r))
      ((bookLaw C P D Q c p d q).prod z) ((sentLaw c p d q z).prod d) :=
  rivalLeft (rivalRight (pairedEval c p i)
    (rivalLeft (rivalEval d hr) (measurePreserving_eval (fun _ => q) j.2))) (MeasurePreserving.id z)

theorem rivalQ {r : Fin Q} (hr : r ≠ j.2) :
    MeasurePreserving (fun w => (transmitted i j w, w.1.2.2 r))
      ((bookLaw C P D Q c p d q).prod z) ((sentLaw c p d q z).prod q) :=
  rivalLeft (rivalRight (pairedEval c p i)
    (rivalRight (measurePreserving_eval (fun _ => d) j.1) (rivalEval q hr))) (MeasurePreserving.id z)

def obsOwn1 (a : ℝ) (s : Sent n) : Word n :=
  (s.1.1.1 + s.1.1.2) + a • (s.1.2.1 + s.1.2.2) + s.2.1

theorem obsOwn1_measurable (a : ℝ) : Measurable (obsOwn1 (n := n) a) := by
  unfold obsOwn1
  fun_prop

theorem rivalOwn1 (a : ℝ) {r : Fin C} (hr : r ≠ i.1) :
    ((bookLaw C P D Q c p d q).prod z).map
      (fun w => (obsOwn1 a (transmitted i j w), w.1.1.1 r)) =
      ((sentLaw c p d q z).map (obsOwn1 a)).prod c :=
  rivalObserve (rivalC c p d q z i j hr) (obsOwn1_measurable a)

def obsOther1 (a : ℝ) (s : Sent n) : Word n :=
  s.1.1.2 + a • (s.1.2.1 + s.1.2.2) + s.2.1

theorem obsOther1_measurable (a : ℝ) : Measurable (obsOther1 (n := n) a) := by
  unfold obsOther1
  fun_prop

theorem rivalOther1 (a : ℝ) {r : Fin D} (hr : r ≠ j.1) :
    ((bookLaw C P D Q c p d q).prod z).map
      (fun w => (obsOther1 a (transmitted i j w), w.1.2.1 r)) =
      ((sentLaw c p d q z).map (obsOther1 a)).prod d :=
  rivalObserve (rivalD c p d q z i j hr) (obsOther1_measurable a)

def obsLast1 (a : ℝ) (s : Sent n) : Word n :=
  s.1.1.2 + a • s.1.2.2 + s.2.1

theorem obsLast1_measurable (a : ℝ) : Measurable (obsLast1 (n := n) a) := by
  unfold obsLast1
  fun_prop

theorem rivalLast1 (a : ℝ) {r : Fin P} (hr : r ≠ i.2) :
    ((bookLaw C P D Q c p d q).prod z).map
      (fun w => (obsLast1 a (transmitted i j w), w.1.1.2 r)) =
      ((sentLaw c p d q z).map (obsLast1 a)).prod p :=
  rivalObserve (rivalP c p d q z i j hr) (obsLast1_measurable a)

def obsOwn2 (a : ℝ) (s : Sent n) : Word n :=
  (s.1.2.1 + s.1.2.2) + a • (s.1.1.1 + s.1.1.2) + s.2.2

theorem obsOwn2_measurable (a : ℝ) : Measurable (obsOwn2 (n := n) a) := by
  unfold obsOwn2
  fun_prop

theorem rivalOwn2 (a : ℝ) {r : Fin D} (hr : r ≠ j.1) :
    ((bookLaw C P D Q c p d q).prod z).map
      (fun w => (obsOwn2 a (transmitted i j w), w.1.2.1 r)) =
      ((sentLaw c p d q z).map (obsOwn2 a)).prod d :=
  rivalObserve (rivalD c p d q z i j hr) (obsOwn2_measurable a)

def obsOther2 (a : ℝ) (s : Sent n) : Word n :=
  s.1.2.2 + a • (s.1.1.1 + s.1.1.2) + s.2.2

theorem obsOther2_measurable (a : ℝ) : Measurable (obsOther2 (n := n) a) := by
  unfold obsOther2
  fun_prop

theorem rivalOther2 (a : ℝ) {r : Fin C} (hr : r ≠ i.1) :
    ((bookLaw C P D Q c p d q).prod z).map
      (fun w => (obsOther2 a (transmitted i j w), w.1.1.1 r)) =
      ((sentLaw c p d q z).map (obsOther2 a)).prod c :=
  rivalObserve (rivalC c p d q z i j hr) (obsOther2_measurable a)

def obsLast2 (a : ℝ) (s : Sent n) : Word n :=
  s.1.2.2 + a • s.1.1.2 + s.2.2

theorem obsLast2_measurable (a : ℝ) : Measurable (obsLast2 (n := n) a) := by
  unfold obsLast2
  fun_prop

theorem rivalLast2 (a : ℝ) {r : Fin Q} (hr : r ≠ j.2) :
    ((bookLaw C P D Q c p d q).prod z).map
      (fun w => (obsLast2 a (transmitted i j w), w.1.2.2 r)) =
      ((sentLaw c p d q z).map (obsLast2 a)).prod q :=
  rivalObserve (rivalQ c p d q z i j hr) (obsLast2_measurable a)


section Coordinates

abbrev SentScalar := ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)

def pairCoord (t : Fin n) (s : Word n × Word n) : ℝ × ℝ := (s.1 t, s.2 t)

def sentCoord (t : Fin n) (s : Sent n) : SentScalar :=
  ((pairCoord t s.1.1, pairCoord t s.1.2), pairCoord t s.2)

variable (c₀ p₀ d₀ q₀ u v : Fin n → Measure ℝ)
  [∀ t, IsProbabilityMeasure (c₀ t)] [∀ t, IsProbabilityMeasure (p₀ t)]
  [∀ t, IsProbabilityMeasure (d₀ t)] [∀ t, IsProbabilityMeasure (q₀ t)]
  [∀ t, IsProbabilityMeasure (u t)] [∀ t, IsProbabilityMeasure (v t)]

abbrev sentCoordLaw (t : Fin n) : Measure SentScalar :=
  (((c₀ t).prod (p₀ t)).prod ((d₀ t).prod (q₀ t))).prod ((u t).prod (v t))

abbrev sentPiLaw : Measure (Sent n) :=
  sentLaw (Measure.pi c₀) (Measure.pi p₀) (Measure.pi d₀) (Measure.pi q₀)
    ((Measure.pi u).prod (Measure.pi v))

theorem pairCoord_measPreserving (t : Fin n) :
    MeasurePreserving (pairCoord t) ((Measure.pi c₀).prod (Measure.pi p₀)) ((c₀ t).prod (p₀ t)) :=
  (measurePreserving_eval c₀ t).prod (measurePreserving_eval p₀ t)

theorem sentCoord_measPreserving (t : Fin n) :
    MeasurePreserving (sentCoord t) (sentPiLaw c₀ p₀ d₀ q₀ u v)
      (sentCoordLaw c₀ p₀ d₀ q₀ u v t) :=
  ((pairCoord_measPreserving c₀ p₀ t).prod (pairCoord_measPreserving d₀ q₀ t)).prod
    (pairCoord_measPreserving u v t)

/-- Regroup layer words by time. No stationarity is needed. -/
theorem sentCoord_block :
    MeasurePreserving (fun s t => sentCoord t s) (sentPiLaw c₀ p₀ d₀ q₀ u v)
      (Measure.pi (sentCoordLaw c₀ p₀ d₀ q₀ u v)) := by
  have ha := (measurePreserving_arrowProdEquivProdArrow _ _ _ c₀ p₀).symm
  have hb := (measurePreserving_arrowProdEquivProdArrow _ _ _ d₀ q₀).symm
  have hz := (measurePreserving_arrowProdEquivProdArrow _ _ _ u v).symm
  have hab := (measurePreserving_arrowProdEquivProdArrow _ _ _
    (fun t => (c₀ t).prod (p₀ t)) (fun t => (d₀ t).prod (q₀ t))).symm.comp (ha.prod hb)
  exact (measurePreserving_arrowProdEquivProdArrow _ _ _
    (fun t => ((c₀ t).prod (p₀ t)).prod ((d₀ t).prod (q₀ t)))
    (fun t => (u t).prod (v t))).symm.comp (hab.prod hz)

theorem pairCoord_iIndep :
    iIndepFun pairCoord ((Measure.pi c₀).prod (Measure.pi p₀)) := by
  apply (iIndepFun_iff_map_fun_eq_pi_map
    (fun t => (pairCoord_measPreserving c₀ p₀ t).measurable.aemeasurable)).mpr
  simp_rw [(pairCoord_measPreserving c₀ p₀ _).map_eq]
  exact (measurePreserving_arrowProdEquivProdArrow _ _ _ c₀ p₀).symm.map_eq

theorem sentCoord_iIndep : iIndepFun sentCoord (sentPiLaw c₀ p₀ d₀ q₀ u v) := by
  apply (iIndepFun_iff_map_fun_eq_pi_map
    (fun t => (sentCoord_measPreserving c₀ p₀ d₀ q₀ u v t).measurable.aemeasurable)).mpr
  simp_rw [(sentCoord_measPreserving c₀ p₀ d₀ q₀ u v _).map_eq]
  exact (sentCoord_block c₀ p₀ d₀ q₀ u v).map_eq

variable {Y : Type*} [MeasurableSpace Y]

/-- Local statistics include both energy tests and transmitted likelihood scores. -/
theorem pairStat_law (F : Fin n → ℝ × ℝ → Y) (hF : ∀ t, Measurable (F t)) (t : Fin n) :
    MeasurePreserving (fun s => F t (pairCoord t s)) ((Measure.pi c₀).prod (Measure.pi p₀))
      (((c₀ t).prod (p₀ t)).map (F t)) :=
  ((hF t).measurePreserving _).comp (pairCoord_measPreserving c₀ p₀ t)

theorem pairStat_indep (F : Fin n → ℝ × ℝ → Y) (hF : ∀ t, Measurable (F t)) :
    Pairwise fun i j => IndepFun (fun s => F i (pairCoord i s)) (fun s => F j (pairCoord j s))
      ((Measure.pi c₀).prod (Measure.pi p₀)) :=
  fun _ _ hij => ((pairCoord_iIndep c₀ p₀).comp F hF).indepFun hij

theorem sentStat_law (F : Fin n → SentScalar → Y) (hF : ∀ t, Measurable (F t)) (t : Fin n) :
    MeasurePreserving (fun s => F t (sentCoord t s)) (sentPiLaw c₀ p₀ d₀ q₀ u v)
      ((sentCoordLaw c₀ p₀ d₀ q₀ u v t).map (F t)) :=
  ((hF t).measurePreserving _).comp (sentCoord_measPreserving c₀ p₀ d₀ q₀ u v t)

theorem sentStat_indep (F : Fin n → SentScalar → Y) (hF : ∀ t, Measurable (F t)) :
    Pairwise fun i j => IndepFun (fun s => F i (sentCoord i s)) (fun s => F j (sentCoord j s))
      (sentPiLaw c₀ p₀ d₀ q₀ u v) :=
  fun _ _ hij => ((sentCoord_iIndep c₀ p₀ d₀ q₀ u v).comp F hF).indepFun hij

end Coordinates

end
end Noiseberg.Coding

end Books

section States

/-! Exact three-phase schedule from Sprint 71. Each layer stores its variance and
fourth Hermite coefficient. A zero variance denotes a silent layer. -/

namespace Noiseberg.States

inductive Phase | base | E | R deriving DecidableEq
inductive Rx | one | two deriving DecidableEq

instance : Fintype Phase := ⟨{.base, .E, .R}, by intro s; cases s <;> simp⟩
instance : Fintype Rx := ⟨{.one, .two}, by intro r; cases r <;> simp⟩

def e : ℚ := 510028462120150740543597880022773672652 / 10^33
def f : ℚ := 799708985384229776785787965434941543943 / 10^35
def u : ℚ := 171137314892799905358194364272154229508 / 10^34
def l : ℚ := 50476756167764332259437286123829426455 / 10^32
def m : ℚ := 122811389575199716006791810054432273421 / 10^34
def v : ℚ := 328250806673639413931647131446062556323 / 10^35
def z : ℚ := 43597464610257318065807872107857223782 / 10^40
def y : ℚ := 133202492156024600551685342859397260232 / 10^40
def a : ℚ := 15 / 10^5
def m1 : ℚ := 373 / 10^5
def m2 : ℚ := -92 / 10^1
def w : ℚ := 1 - y - z
def p : ℚ := (512000 - z * e - y * l) / w
def q : ℚ := (6400 - z * f - y * m) / w

def mass : Phase → ℚ
  | .base => w
  | .E => z
  | .R => y

def budget : Rx → ℚ
  | .one => 512000
  | .two => 6400

def common : Phase → Rx → ℚ × ℚ
  | .base, .one => (0, 0)
  | .base, .two => (q, 0)
  | .E, .one => (e - u, a * m1)
  | .E, .two => (f, a * m2)
  | .R, .one => (l, 0)
  | .R, .two => (m - v, 0)

def privateLayer : Phase → Rx → ℚ × ℚ
  | .base, .one => (p, 0)
  | .E, .one => (u, a)
  | .R, .two => (v, 0)
  | _, _ => (0, 0)

def power (s : Phase) (r : Rx) : ℚ := (common s r).1 + (privateLayer s r).1

def other : Rx → Rx
  | .one => .two
  | .two => .one

def cross (t : ℚ × ℚ) : ℚ × ℚ := (t.1 / 2, t.2)

/-- The last layer stays undecoded. Drop decoded slots before removing silent layers. -/
def levels (s : Phase) (r : Rx) : List (ℚ × ℚ) :=
  [common s r, cross (common s (other r)), privateLayer s r, cross (privateLayer s (other r))]

def terms (s : Phase) (r : Rx) (k : ℕ) : List (ℚ × ℚ) :=
  ((levels s r).drop k).filter (fun t => t.1 != 0)

def outputVar (s : Phase) (r : Rx) (k : ℕ) : ℚ := 1 + ((terms s r k).map Prod.fst).sum

theorem terms_ge_four (s : Phase) (r : Rx) (k : ℕ) (hk : 4 ≤ k) : terms s r k = [] := by
  unfold terms
  rw [List.drop_eq_nil_of_le (show (levels s r).length ≤ k from hk)]
  rfl

theorem sum_phase {M : Type*} [AddCommMonoid M] (g : Phase → M) :
    ∑ s, g s = g .base + g .E + g .R := by
  rw [show (Finset.univ : Finset Phase) = {.base, .E, .R} from rfl]
  simp [add_assoc]

theorem mass_pos (s : Phase) : 0 < mass s := by cases s <;> decide +kernel

theorem budget_pos (r : Rx) : 0 < budget r := by cases r <;> decide +kernel

theorem layer_nonneg (s : Phase) (r : Rx) :
    0 ≤ (common s r).1 ∧ 0 ≤ (privateLayer s r).1 := by
  cases s <;> cases r <;> decide +kernel

theorem power_pos (s : Phase) (r : Rx) : 0 < power s r := by
  cases s <;> cases r <;> decide +kernel

theorem mass_sum : ∑ s, mass s = 1 := by
  rw [sum_phase]
  decide +kernel

theorem power_sum (r : Rx) : ∑ s, mass s * power s r = budget r := by
  rw [sum_phase]
  cases r <;> decide +kernel

theorem mass_pos_real (s : Phase) : 0 < (mass s : ℝ) := by exact_mod_cast mass_pos s

theorem budget_pos_real (r : Rx) : 0 < (budget r : ℝ) := by exact_mod_cast budget_pos r

theorem power_pos_real (s : Phase) (r : Rx) : 0 < (power s r : ℝ) := by
  exact_mod_cast power_pos s r

theorem mass_sum_real : ∑ s, (mass s : ℝ) = 1 := by
  rw [← Rat.cast_sum, mass_sum, Rat.cast_one]

theorem power_sum_real (r : Rx) : ∑ s, (mass s : ℝ) * (power s r : ℝ) = (budget r : ℝ) := by
  simp only [← Rat.cast_mul, ← Rat.cast_sum, power_sum]

private theorem filter_silent (ts : List (ℚ × ℚ)) :
    ((ts.filter (fun t => t.1 != 0)).map Prod.fst).sum = (ts.map Prod.fst).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    by_cases h : t.1 = 0 <;> simp [h, ih]

theorem outputVar_eq (s : Phase) (r : Rx) (k : ℕ) :
    outputVar s r k = 1 + (((levels s r).drop k).map Prod.fst).sum := by
  rw [outputVar, terms, filter_silent]

theorem outputVar_zero (s : Phase) (r : Rx) :
    outputVar s r 0 = 1 + power s r + power s (other r) / 2 := by
  simp [outputVar_eq, levels, power, cross]
  ring

theorem outputVar_one (s : Phase) (r : Rx) :
    outputVar s r 1 = 1 + (privateLayer s r).1 + power s (other r) / 2 := by
  simp [outputVar_eq, levels, power, cross]
  ring

theorem outputVar_two (s : Phase) (r : Rx) :
    outputVar s r 2 = 1 + (privateLayer s r).1 + (privateLayer s (other r)).1 / 2 := by
  simp [outputVar_eq, levels, cross, add_assoc]

theorem outputVar_three (s : Phase) (r : Rx) :
    outputVar s r 3 = 1 + (privateLayer s (other r)).1 / 2 := by
  simp [outputVar_eq, levels, cross]

theorem outputVar_ge_one (s : Phase) (r : Rx) (k : ℕ) : 1 ≤ outputVar s r k := by
  have hp := (power_pos s r).le
  have hq := (power_pos s (other r)).le
  have hx := (layer_nonneg s r).2
  have hy := (layer_nonneg s (other r)).2
  match k with
  | 0 => rw [outputVar_zero, add_assoc]; exact le_add_of_nonneg_right (add_nonneg hp (div_nonneg hq zero_le_two))
  | 1 => rw [outputVar_one, add_assoc]; exact le_add_of_nonneg_right (add_nonneg hx (div_nonneg hq zero_le_two))
  | 2 => rw [outputVar_two, add_assoc]; exact le_add_of_nonneg_right (add_nonneg hx (div_nonneg hy zero_le_two))
  | 3 => rw [outputVar_three]; exact le_add_of_nonneg_right (div_nonneg hy zero_le_two)
  | j + 4 => simp [outputVar, terms_ge_four s r (j + 4) (Nat.le_add_left _ _)]

theorem outputVar_pos (s : Phase) (r : Rx) (k : ℕ) : 0 < outputVar s r k :=
  lt_of_lt_of_le zero_lt_one (outputVar_ge_one s r k)

theorem outputVar_pos_real (s : Phase) (r : Rx) (k : ℕ) : 0 < (outputVar s r k : ℝ) := by
  exact_mod_cast outputVar_pos s r k

theorem terms_pos (s : Phase) (r : Rx) (k : ℕ) {t : ℚ × ℚ} (ht : t ∈ terms s r k) :
    0 < t.1 := by
  obtain ⟨h, hn⟩ := List.mem_filter.mp ht
  have hm := List.mem_of_mem_drop h
  have hne : t.1 ≠ 0 := by simpa using hn
  apply lt_of_le_of_ne _ hne.symm
  simp only [levels, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact (layer_nonneg s r).1
  · exact div_nonneg (layer_nonneg s (other r)).1 zero_le_two
  · exact (layer_nonneg s r).2
  · exact div_nonneg (layer_nonneg s (other r)).2 zero_le_two

end Noiseberg.States

end States

section InputLawFactor

/-! The quartic factor of a standardized layer's moment-generating function. -/
namespace Noiseberg

noncomputable def inputFactor (b : ℚ) (u : ℝ) : ℝ :=
  1 + (b : ℝ) * u + (if b < 0 then (b : ℝ) ^ 2 else 0) * u ^ 2

@[simp] theorem inputFactor_zero (b : ℚ) : inputFactor b 0 = 1 := by
  simp [inputFactor]

@[simp] theorem inputFactor_gaussian (u : ℝ) : inputFactor 0 u = 1 := by
  simp [inputFactor]

theorem inputFactor_continuous (b : ℚ) : Continuous (inputFactor b) :=
  (continuous_const.add (continuous_const.mul continuous_id)).add
    (continuous_const.mul (continuous_id.pow 2))

end Noiseberg

end InputLawFactor

section ChannelLawSlots

/-! The four receiver slots and the independent final noise slot. -/
namespace Noiseberg.States

def stageLayer (s : Phase) (r : Rx) : Fin 5 → ℚ × ℚ
  | 0 => common s r
  | 1 => cross (common s (other r))
  | 2 => privateLayer s r
  | 3 => cross (privateLayer s (other r))
  | 4 => (1, 0)

def stageSlots (k : ℕ) : Finset (Fin 5) := Finset.univ.filter fun i => k ≤ i.val

theorem stageLayer_mem (s : Phase) (r : Rx) (i : Fin 5) :
    stageLayer s r i ∈ levels s r ∨ stageLayer s r i = (1, 0) := by
  fin_cases i <;> simp [stageLayer, levels]

theorem stageVar_eq (s : Phase) (r : Rx) (k : ℕ) (hk : k ≤ 3) :
    (outputVar s r k : ℝ) = ∑ i ∈ stageSlots k, ((stageLayer s r i).1 : ℝ) := by
  rw [outputVar_eq, ← Rat.cast_sum]
  apply congrArg Rat.cast
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;>
    simp [stageSlots, Finset.sum_filter, Fin.sum_univ_succ, stageLayer, levels] <;> ring

private lemma filter_factors (ts : List (ℚ × ℚ)) (V t : ℝ) :
    ((ts.filter (fun c => c.1 != 0)).map (fun c =>
      inputFactor c.2 (((c.1 : ℝ) / V)^2 * t^4))).prod =
    (ts.map (fun c => inputFactor c.2 (((c.1 : ℝ) / V)^2 * t^4))).prod := by
  induction ts with
  | nil => rfl
  | cons c ts ih =>
    by_cases h : c.1 = 0 <;> simp [h, ih]

theorem stageProduct_eq (s : Phase) (r : Rx) (k : ℕ) (hk : k ≤ 3) (t : ℝ) :
    ((terms s r k).map (fun c =>
      inputFactor c.2 (((c.1 : ℝ) / (outputVar s r k : ℝ))^2 * t^4))).prod =
    ∏ i ∈ stageSlots k, inputFactor (stageLayer s r i).2
      ((((stageLayer s r i).1 : ℝ) / (outputVar s r k : ℝ))^2 * t^4) := by
  rw [terms, filter_factors]
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;>
    simp [stageSlots, Finset.prod_filter, Fin.prod_univ_succ, stageLayer, levels]

end Noiseberg.States

end ChannelLawSlots

section InputFloor

/-! Floors for the input density ratios in the finite schedule. -/

namespace Noiseberg

/-- The rational floor used in the receiver calculation. In the negative
branch, the leading coefficient of the residual quadratic must be positive. -/
def inputDensityFloor (b : ℚ) : ℚ :=
  if b < 0 then
    let a₂ := b + 862 * b ^ 2
    let a₁ := -6 * b - (420 + 28 * 424) * b ^ 2
    let a₀ := 1 + 3 * b + (105 - 424 ^ 2) * b ^ 2
    a₀ - a₁ ^ 2 / (4 * a₂)
  else 1 - 6 * b

noncomputable section

/-- Probabilists' fourth Hermite polynomial. -/
def inputHe4 (x : ℝ) : ℝ := x ^ 4 - 6 * x ^ 2 + 3

/-- Probabilists' eighth Hermite polynomial. -/
def inputHe8 (x : ℝ) : ℝ :=
  x ^ 8 - 28 * x ^ 6 + 210 * x ^ 4 - 420 * x ^ 2 + 105

/-- Density ratio to a standard Gaussian before scaling the layer. -/
def inputDensityRatio (b : ℚ) (x : ℝ) : ℝ :=
  if b < 0 then 1 + (b : ℝ) * inputHe4 x + (b : ℝ) ^ 2 * inputHe8 x
  else 1 + (b : ℝ) * inputHe4 x

private theorem quadratic_floor (u v w t : ℝ) (hu : 0 < u) :
    w - v ^ 2 / (4 * u) ≤ u * t ^ 2 + v * t + w := by
  apply sub_nonneg.mp
  rw [show u * t ^ 2 + v * t + w - (w - v ^ 2 / (4 * u)) =
      (2 * u * t + v) ^ 2 / (4 * u) by field_simp; ring]
  positivity

/-- Subtracting a square reduces the eighth-degree inequality to a
quadratic in the squared observation. -/
theorem inputDensityRatio_ge_floor (b : ℚ) (x : ℝ)
    (hb : b < 0 → 0 < b + 862 * b ^ 2) :
    (inputDensityFloor b : ℝ) ≤ inputDensityRatio b x := by
  unfold inputDensityRatio inputDensityFloor
  by_cases hn : b < 0
  · simp only [if_pos hn]
    push_cast
    have hu : 0 < (b : ℝ) + 862 * (b : ℝ) ^ 2 := by exact_mod_cast hb hn
    refine (quadratic_floor _ _ _ (x ^ 2) hu).trans ?_
    unfold inputHe4 inputHe8
    apply sub_nonneg.mp
    convert sq_nonneg ((b : ℝ) * (x ^ 4 - 14 * x ^ 2 - 424)) using 1
    ring
  · simp only [if_neg hn]
    push_cast
    have h : 0 ≤ (b : ℝ) := by exact_mod_cast le_of_not_gt hn
    unfold inputHe4
    apply sub_nonneg.mp
    rw [show 1 + (b : ℝ) * (x ^ 4 - 6 * x ^ 2 + 3) - (1 - 6 * (b : ℝ)) =
      (b : ℝ) * (x ^ 2 - 3) ^ 2 by ring]
    exact mul_nonneg h (sq_nonneg _)

open States

/-- Each layer in the unfiltered schedule, including silent slots, satisfies
the sign test for the quadratic and has a positive floor at most one. -/
theorem input_layer_floor (s : Phase) (r : Rx) {t : ℚ × ℚ} (ht : t ∈ levels s r) :
    2 / 5 < inputDensityFloor t.2 ∧ inputDensityFloor t.2 ≤ 1 ∧
    ∀ x : ℝ, (inputDensityFloor t.2 : ℝ) ≤ inputDensityRatio t.2 x := by
  have hc : t.2 = 0 ∨ t.2 = a * m1 ∨ t.2 = a * m2 ∨ t.2 = a := by
    simp only [levels, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;>
      cases s <;> cases r <;> simp [common, privateLayer, States.cross, other]
  have h : 2 / 5 < inputDensityFloor t.2 ∧ inputDensityFloor t.2 ≤ 1 ∧
      (t.2 < 0 → 0 < t.2 + 862 * t.2 ^ 2) := by
    rcases hc with h | h | h | h <;> rw [h] <;> norm_num [inputDensityFloor, a, m1, m2]
  exact ⟨h.1, h.2.1, fun x => inputDensityRatio_ge_floor _ x h.2.2⟩

private theorem floor_sublist {l u : List ℚ} (hs : u.Sublist l)
    (h : ∀ b ∈ l, 0 ≤ b ∧ b ≤ 1) :
    0 ≤ l.prod ∧ l.prod ≤ u.prod ∧ u.prod ≤ 1 := by
  induction hs with
  | slnil => simp
  | cons b _ ih =>
    simp only [List.prod_cons, List.forall_mem_cons] at h ⊢
    obtain ⟨hl, hm, hu⟩ := ih h.2
    exact ⟨mul_nonneg h.1.1 hl, (mul_le_of_le_one_left hl h.1.2).trans hm, hu⟩
  | cons_cons b _ ih =>
    simp only [List.prod_cons, List.forall_mem_cons] at h ⊢
    obtain ⟨hl, hm, hu⟩ := ih h.2
    exact ⟨mul_nonneg h.1.1 hl, mul_le_mul_of_nonneg_left hm h.1.1,
      (mul_le_of_le_one_left (hl.trans hm) h.1.2).trans hu⟩

private theorem terms_sublist_levels (s : Phase) (r : Rx) (k : ℕ) :
    (terms s r k).Sublist (levels s r) :=
  List.filter_sublist.trans (List.drop_sublist _ _)

/-- Removing decoded layers and silent slots only increases the product of
the floors. This covers every decoding stage at both receivers. -/
theorem input_floor_product (s : Phase) (r : Rx) (k : ℕ) :
    2 / 5 < ((terms s r k).map (fun t => inputDensityFloor t.2)).prod ∧
    ((terms s r k).map (fun t => inputDensityFloor t.2)).prod ≤ 1 := by
  have full : 2 / 5 < ((levels s r).map (fun t => inputDensityFloor t.2)).prod := by
    cases s <;> cases r <;>
      norm_num [levels, common, privateLayer, States.cross, other, inputDensityFloor, a, m1, m2]
  have h := (terms_sublist_levels s r k).map (fun t => inputDensityFloor t.2)
  have hl : ∀ b ∈ (levels s r).map (fun t => inputDensityFloor t.2), 0 ≤ b ∧ b ≤ 1 := by
    intro b hb
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
    have hr := input_layer_floor s r ht
    exact ⟨(by norm_num : (0 : ℚ) ≤ 2 / 5).trans hr.1.le, hr.2.1⟩
  obtain ⟨_, hm, hu⟩ := floor_sublist h hl
  exact ⟨full.trans_le hm, hu⟩

end
end Noiseberg

end InputFloor

section HermiteMGF

/-! Exponential moments of the probabilists' Hermite polynomials. -/
namespace Noiseberg

open MeasureTheory ProbabilityTheory Real
noncomputable section

/-- Probabilists' normalization, so the first three polynomials are 1, x, x² - 1. -/
def he : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | n+2, x => x * he (n+1) x - (n+1 : ℝ) * he n x

@[simp] theorem he_zero (x : ℝ) : he 0 x = 1 := by rw [he]
@[simp] theorem he_one (x : ℝ) : he 1 x = x := by rw [he]
theorem he_step (n : ℕ) (x : ℝ) :
    he (n+2) x = x * he (n+1) x - (n+1 : ℝ) * he n x := by rw [he]

/-- Extra powers of x let us take a derivative without leaving this family. -/
private def weight (k j : ℕ) (t x : ℝ) := x^j * he k x * exp (t*x)

private lemma weight_step (k j : ℕ) (t : ℝ) :
    weight (k+2) j t = fun x ↦ weight (k+1) (j+1) t x - (k+1 : ℝ) * weight k j t x := by
  funext x
  simp only [weight, he_step, pow_succ]
  ring

private lemma weight_one (j : ℕ) (t : ℝ) :
    weight 1 j t = weight 0 (j+1) t := by
  funext x
  simp only [weight, he_one, he_zero, mul_one, pow_succ]

private lemma weight_zero_integrable (j : ℕ) (t : ℝ) :
    Integrable (weight 0 j t) (gaussianReal 0 1) := by
  unfold weight
  simp only [he_zero, mul_one]
  exact integrable_pow_mul_exp_of_mem_interior_integrableExpSet
    (μ := gaussianReal 0 1) (X := fun x ↦ x) (v := t) (by simp) j

private lemma weight_integrable (k j : ℕ) (t : ℝ) :
    Integrable (weight k j t) (gaussianReal 0 1) := by
  induction k using Nat.twoStepInduction generalizing j with
  | zero => exact weight_zero_integrable j t
  | one => rw [weight_one]; exact weight_zero_integrable _ t
  | more k hk hk' =>
    rw [weight_step]
    exact (hk' (j+1)).sub ((hk j).const_mul _)

private def G (k j : ℕ) (t : ℝ) := ∫ x, weight k j t x ∂gaussianReal 0 1

private lemma G_one (j : ℕ) : G 1 j = G 0 (j+1) := by
  funext t
  unfold G
  rw [weight_one]

private lemma G_step (k j : ℕ) :
    G (k+2) j = fun t ↦ G (k+1) (j+1) t - (k+1 : ℝ) * G k j t := by
  funext t
  unfold G
  rw [weight_step, integral_sub (weight_integrable _ _ t) ((weight_integrable _ _ t).const_mul _),
    integral_const_mul]

private lemma G_zero_deriv (j : ℕ) (t : ℝ) :
    HasDerivAt (G 0 j) (G 0 (j+1) t) t := by
  unfold G weight
  simp only [he_zero, mul_one]
  exact hasDerivAt_integral_pow_mul_exp_real (μ := gaussianReal 0 1)
    (X := fun x ↦ x) (t := t) (by simp) j

private lemma G_deriv (k j : ℕ) (t : ℝ) :
    HasDerivAt (G k j) (G k (j+1) t) t := by
  induction k using Nat.twoStepInduction generalizing j with
  | zero => exact G_zero_deriv j t
  | one => rw [G_one, G_one]; exact G_zero_deriv _ t
  | more k hk hk' =>
    rw [G_step, G_step]
    exact (hk' (j+1)).sub ((hk j).const_mul _)

private lemma gauss_deriv (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ exp (s^2/2)) (exp (t^2/2) * t) t := by
  convert (((hasDerivAt_id' t).pow 2).div_const 2).exp using 1 <;> try rfl
  simp

private lemma G_zero : G 0 0 = fun t ↦ exp (t^2 / 2) := by
  have heq : G 0 0 = mgf (fun x ↦ x) (gaussianReal 0 1) := by
    funext t
    simp only [G, weight, he_zero, pow_zero, one_mul, mgf]
  rw [heq, mgf_fun_id_gaussianReal]
  simp

private lemma G_eval (k : ℕ) : G k 0 = fun t ↦ exp (t^2 / 2) * t^k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [G_zero]
  | one =>
    rw [G_one]
    funext t
    have hd := G_deriv 0 0 t
    rw [G_zero] at hd
    simpa only [pow_one] using hd.unique (gauss_deriv t)
  | more k hk hk' =>
    rw [G_step, hk]
    funext t
    have hd := G_deriv (k+1) 0 t
    rw [hk'] at hd
    rw [hd.unique ((gauss_deriv t).mul ((hasDerivAt_id' t).pow (k+1)))]
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_one_sub_one, mul_one, pow_succ]
    ring

theorem he_mgf_integrable (k : ℕ) (t : ℝ) :
    Integrable (fun x ↦ exp (t*x) * he k x) (gaussianReal 0 1) := by
  have h := weight_integrable k 0 t
  unfold weight at h
  simpa only [pow_zero, one_mul, mul_comm (he k _)] using h

theorem he_mgf (k : ℕ) (t : ℝ) :
    (∫ x, exp (t*x) * he k x ∂gaussianReal 0 1) = exp (t^2 / 2) * t^k := by
  simpa only [G, weight, pow_zero, one_mul, mul_comm (he k _)] using congrFun (G_eval k) t

theorem he_integrable (k : ℕ) : Integrable (he k) (gaussianReal 0 1) := by
  simpa using he_mgf_integrable k 0

theorem he_integral_succ (k : ℕ) : (∫ x, he (k+1) x ∂gaussianReal 0 1) = 0 := by
  simpa using he_mgf (k+1) 0

theorem he_continuous (k : ℕ) : Continuous (he k) := by
  induction k using Nat.twoStepInduction with
  | zero => simpa only [show he 0 = fun _ ↦ (1 : ℝ) from funext he_zero] using
      (continuous_const (X := ℝ) (y := (1 : ℝ)))
  | one => rw [show he 1 = id from funext he_one]; exact continuous_id
  | more k hk hk' =>
    rw [show he (k+2) = fun x ↦ x * he (k+1) x - (k+1 : ℝ) * he k x from funext (he_step k)]
    exact (continuous_id.mul hk').sub (continuous_const.mul hk)

end
end Noiseberg

end HermiteMGF

section InputLaw

/-! The standardized law of a scheduled input layer. -/
namespace Noiseberg

open MeasureTheory ProbabilityTheory Real
noncomputable section

/-- The layer's actual power is applied later by multiplying the random
variable by the square root of the power. -/
def inputLaw (b : ℚ) : Measure ℝ :=
  (gaussianReal 0 1).withDensity (fun x => ENNReal.ofReal (inputDensityRatio b x))

@[simp] theorem inputLaw_gaussian : inputLaw 0 = gaussianReal 0 1 := by
  simp [inputLaw, inputDensityRatio]

theorem input_layer_nonneg (s : States.Phase) (r : States.Rx) {t : ℚ × ℚ}
    (ht : t ∈ States.levels s r) : ∀ x, 0 ≤ inputDensityRatio t.2 x := by
  obtain ⟨hl, _, hf⟩ := input_layer_floor s r ht
  have hp : (0 : ℚ) ≤ inputDensityFloor t.2 := le_trans (by norm_num) hl.le
  exact fun x => le_trans (by exact_mod_cast hp) (hf x)

theorem inputDensityRatio_hermite (b : ℚ) (x : ℝ) :
    inputDensityRatio b x =
      1 + (b : ℝ) * he 4 x + (if b < 0 then (b : ℝ) ^ 2 else 0) * he 8 x := by
  have h₄ : he 4 x = inputHe4 x := by norm_num [he, inputHe4]; ring
  have h₈ : he 8 x = inputHe8 x := by norm_num [he, inputHe8]; ring
  rw [h₄, h₈, inputDensityRatio]
  split <;> simp

theorem inputDensityRatio_continuous (b : ℚ) : Continuous (inputDensityRatio b) := by
  rw [funext (inputDensityRatio_hermite b)]
  exact (continuous_const.add (continuous_const.mul (he_continuous 4))).add
    (continuous_const.mul (he_continuous 8))

variable (b : ℚ) (h : ∀ x, 0 ≤ inputDensityRatio b x)

include h

theorem inputLaw_mgf (t : ℝ) :
    mgf id (inputLaw b) t = exp (t ^ 2 / 2) * inputFactor b (t ^ 4) := by
  let c : ℝ := if b < 0 then (b : ℝ) ^ 2 else 0
  have hz := he_mgf_integrable 0 t
  have h₄ := (he_mgf_integrable 4 t).const_mul (b : ℝ)
  have h₈ := (he_mgf_integrable 8 t).const_mul c
  rw [mgf, inputLaw, integral_withDensity_eq_integral_toReal_smul
    (inputDensityRatio_continuous b).measurable.ennreal_ofReal (ae_of_all _ fun _ =>
      ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ x, exp (t * x) * he 0 x + (b : ℝ) * (exp (t * x) * he 4 x) +
        c * (exp (t * x) * he 8 x) ∂gaussianReal 0 1 := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [ENNReal.toReal_ofReal (h _), smul_eq_mul, id_eq]
      rw [inputDensityRatio_hermite, he_zero]
      unfold c
      ring
    _ = _ := by
      rw [integral_add (hz.fun_add h₄) h₈, integral_add hz h₄, integral_const_mul,
        integral_const_mul, he_mgf, he_mgf, he_mgf]
      unfold c inputFactor
      ring

theorem inputLaw_probability : IsProbabilityMeasure (inputLaw b) := by
  apply isProbabilityMeasure_iff_real.mpr
  simpa only [mgf_zero', zero_pow (by decide : (2 : ℕ) ≠ 0),
    zero_div, exp_zero, zero_pow (by decide : (4 : ℕ) ≠ 0), inputFactor_zero, one_mul]
    using inputLaw_mgf b h 0

/-- A nonzero MGF near zero gives finite moments of every natural order. -/
private theorem inputLaw_exp_near_zero :
    0 ∈ interior (integrableExpSet id (inputLaw b)) := by
  have := inputLaw_probability b h
  have hc : Continuous (mgf id (inputLaw b)) := by
    rw [funext (inputLaw_mgf b h)]
    exact (Real.continuous_exp.comp ((continuous_id.pow 2).div_const (2 : ℝ))).mul
      ((inputFactor_continuous b).comp (continuous_id.pow 4))
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hc.continuousAt.eventually_ne (show mgf id (inputLaw b) 0 ≠ 0 by simp)]
    with t ht
  exact of_not_not fun hn => ht (mgf_undef hn)

theorem inputLaw_integrable_pow (k : ℕ) :
    Integrable (fun x => x ^ k) (inputLaw b) :=
  integrable_pow_of_mem_interior_integrableExpSet (inputLaw_exp_near_zero b h) k

theorem inputLaw_memLp_four : MemLp id 4 (inputLaw b) := by
  simpa using memLp_of_mem_interior_integrableExpSet (inputLaw_exp_near_zero b h) 4

private def slope (b : ℚ) (t : ℝ) : ℝ :=
  exp (t ^ 2 / 2) * t * inputFactor b (t ^ 4) + exp (t ^ 2 / 2) *
    ((b : ℝ) * (4 * t ^ 3) + (if b < 0 then (b : ℝ) ^ 2 else 0) * (8 * t ^ 7))

omit h in
private theorem factor_deriv (t : ℝ) :
    HasDerivAt (fun s => inputFactor b (s ^ 4))
      ((b : ℝ) * (4 * t ^ 3) + (if b < 0 then (b : ℝ) ^ 2 else 0) * (8 * t ^ 7)) t := by
  unfold inputFactor
  simp_rw [← pow_mul]
  exact (((hasDerivAt_pow 4 t).const_mul (b : ℝ)).const_add 1).add
    ((hasDerivAt_pow 8 t).const_mul _)

private theorem inputLaw_mgf_deriv (t : ℝ) :
    HasDerivAt (mgf id (inputLaw b)) (slope b t) t := by
  rw [funext (inputLaw_mgf b h)]
  have he : HasDerivAt (fun s : ℝ => exp (s ^ 2 / 2)) (exp (t ^ 2 / 2) * t) t := by
    convert (((hasDerivAt_id' t).pow 2).div_const 2).exp using 1 <;> try rfl
    simp
  exact he.mul (factor_deriv b t)

theorem inputLaw_mean : (∫ x, x ∂inputLaw b) = 0 := by
  have hd := (hasDerivAt_mgf (inputLaw_exp_near_zero b h)).unique (inputLaw_mgf_deriv b h 0)
  simpa [slope] using hd

theorem inputLaw_secondMoment : (∫ x, x ^ 2 ∂inputLaw b) = 1 := by
  have hd : HasDerivAt (slope b) 1 0 := by
    have he := (((hasDerivAt_id' (0 : ℝ)).pow 2).div_const 2).exp
    have hp := ((hasDerivAt_pow 3 (0 : ℝ)).const_mul 4).const_mul (b : ℝ)
    have hq := ((hasDerivAt_pow 7 (0 : ℝ)).const_mul 8).const_mul
      (if b < 0 then (b : ℝ) ^ 2 else 0)
    convert ((he.mul (hasDerivAt_id' 0)).mul (factor_deriv b 0)).add (he.mul (hp.add hq))
      using 1 <;> try rfl
    norm_num
  have hd' := hasDerivAt_iteratedDeriv_mgf (inputLaw_exp_near_zero b h) 1
  rw [iteratedDeriv_one, show deriv (mgf id (inputLaw b)) = slope b from
    funext fun t => (inputLaw_mgf_deriv b h t).deriv] at hd'
  simpa using hd'.unique hd

end
end Noiseberg

end InputLaw

section Schedule

/-!
A fixed period for the rational three-state witness. All lengths are allowed.
The two margins in the score estimates have separate uses. The first is added
to the decoding threshold and the second separates that threshold from the mean.
-/

namespace Noiseberg.Coding

open Filter Topology
noncomputable section

def periodLength : ℕ := 10^40

def activeFraction : ℝ := 1 - 1 / 10^20

def testMargin : ℝ := 1 / 10^19

theorem periodLength_pos : 0 < periodLength := by norm_num [periodLength]
theorem activeFraction_pos : 0 < activeFraction := by norm_num [activeFraction]
theorem activeFraction_lt : activeFraction < 1 := by norm_num [activeFraction]
theorem testMargin_pos : 0 < testMargin := by norm_num [testMargin]

/-- Whole periods only. The remaining symbols are zero. -/
def periodCount (n : ℕ) : ℕ := ⌊(activeFraction / periodLength) * n⌋₊

def activeCount (n : ℕ) : ℕ := periodLength * periodCount n

def activeShare (n : ℕ) : ℝ := (activeCount n : ℝ) / n

def idleCount (n : ℕ) : ℕ := n - activeCount n

theorem activeCount_bound (n : ℕ) : (activeCount n : ℝ) ≤ activeFraction * n := by
  have hD : (0 : ℝ) < periodLength := Nat.cast_pos.mpr periodLength_pos
  have ha := activeFraction_pos
  rw [activeCount, Nat.cast_mul]
  calc
    _ ≤ (periodLength : ℝ) * (activeFraction / periodLength * n) :=
      mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) hD.le
    _ = activeFraction * n := by rw [← mul_assoc, mul_div_cancel₀ _ hD.ne']

theorem activeCount_le (n : ℕ) : activeCount n ≤ n := by
  have h : (activeCount n : ℝ) ≤ (n : ℝ) :=
    (activeCount_bound n).trans (mul_le_of_le_one_left (by positivity) activeFraction_lt.le)
  exact_mod_cast h

theorem periodCount_tendsto : Tendsto periodCount atTop atTop :=
  tendsto_nat_floor_mul_atTop _
    (div_pos activeFraction_pos (Nat.cast_pos.mpr periodLength_pos))

theorem activeShare_tendsto : Tendsto activeShare atTop (𝓝 activeFraction) := by
  have hD : (0 : ℝ) < periodLength := Nat.cast_pos.mpr periodLength_pos
  have h := ((tendsto_nat_floor_mul_div_atTop (div_pos activeFraction_pos hD).le).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (periodLength : ℝ)
  have he : (periodLength : ℝ) * (activeFraction / periodLength) = activeFraction :=
    mul_div_cancel₀ _ hD.ne'
  unfold activeShare
  simpa only [activeCount, periodCount, Nat.cast_mul, Function.comp_def,
    he, mul_div_assoc] using h

/-- A common positive gap at each of the six successive decoding tests. -/
structure ScoreSlack (a c11 c21 p1 c22 c12 p2 : ℝ) : Prop where
  own1 : rateC1 + testMargin + testMargin < a * c11
  other1 : rateC2 + testMargin + testMargin < a * c21
  private1 : rateP1 + testMargin + testMargin < a * p1
  own2 : rateC2 + testMargin + testMargin < a * c22
  other2 : rateC1 + testMargin + testMargin < a * c12
  private2 : rateP2 + testMargin + testMargin < a * p2

variable {c11 c21 p1 c22 c12 p2 : ℝ}

/-- The exact endpoint checks use a factor strictly below one. -/
theorem scoreSlack_limit (h : ReceiverBounds c11 c21 p1 c22 c12 p2) :
    ScoreSlack activeFraction c11 c21 p1 c22 c12 p2 := by
  have ha := activeFraction_pos.le
  refine ⟨lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h.own1 ha),
    lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h.other1 ha),
    lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h.private1 ha),
    lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h.own2 ha),
    lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h.other2 ha),
    lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h.private2 ha)⟩
  all_goals norm_num [activeFraction, testMargin, rateC1, rateC2, rateP1, rateP2]

/-- One eventual bound works for all six tests and every blocklength
beyond it, including lengths strictly between multiples of the period. -/
theorem scoreSlack_eventually (h : ReceiverBounds c11 c21 p1 c22 c12 p2) :
    ∀ᶠ n in atTop, ScoreSlack (activeShare n) c11 c21 p1 c22 c12 p2 := by
  have hs := scoreSlack_limit h
  filter_upwards [(activeShare_tendsto.mul_const c11).eventually (lt_mem_nhds hs.own1),
    (activeShare_tendsto.mul_const c21).eventually (lt_mem_nhds hs.other1),
    (activeShare_tendsto.mul_const p1).eventually (lt_mem_nhds hs.private1),
    (activeShare_tendsto.mul_const c22).eventually (lt_mem_nhds hs.own2),
    (activeShare_tendsto.mul_const c12).eventually (lt_mem_nhds hs.other2),
    (activeShare_tendsto.mul_const p2).eventually (lt_mem_nhds hs.private2)]
    with n h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩

open Noiseberg.States

/-- Counts in one period. The last two numerators are the two exact
decimal fractions in the input table, with common denominator 10^40. -/
def phaseMultiplicity : Phase → ℕ
  | .base => 9823200043233718081382506785032745515986
  | .E => 43597464610257318065807872107857223782
  | .R => 133202492156024600551685342859397260232

theorem phaseMultiplicity_real (s : Phase) :
    (phaseMultiplicity s : ℝ) = periodLength * (mass s : ℝ) := by
  cases s <;> norm_num [phaseMultiplicity, periodLength, mass, w, y, z]

theorem phaseMultiplicity_sum : ∑ s, phaseMultiplicity s = periodLength := by
  rw [sum_phase]
  norm_num [phaseMultiplicity, periodLength]

abbrev PeriodSlot := Σ s : Phase, Fin (phaseMultiplicity s)

abbrev ScheduleSlot (n : ℕ) := (Fin (periodCount n) × PeriodSlot) ⊕ Fin (idleCount n)

theorem card_scheduleSlot (n : ℕ) : Fintype.card (ScheduleSlot n) = n := by
  simp only [ScheduleSlot, PeriodSlot, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_sigma, Fintype.card_fin, phaseMultiplicity_sum]
  rw [Nat.mul_comm]
  exact Nat.add_sub_of_le (activeCount_le n)

/-- An ordering of the block positions. No expansion of the period is needed. -/
def slotEquiv (n : ℕ) : Fin n ≃ ScheduleSlot n :=
  Fintype.equivOfCardEq ((Fintype.card_fin n).trans (card_scheduleSlot n).symm)

def slotPhase {n : ℕ} : ScheduleSlot n → Option Phase
  | .inl (_, ⟨s, _⟩) => some s
  | .inr _ => none

def phaseAt {n : ℕ} (i : Fin n) : Option Phase := slotPhase (slotEquiv n i)

/-- The statistic is zero on idle positions. -/
def phaseValue (g : Phase → ℝ) : Option Phase → ℝ
  | some s => g s
  | none => 0

def phaseMean (g : Phase → ℝ) : ℝ := ∑ s, (mass s : ℝ) * g s

def blockMean (g : Phase → ℝ) (n : ℕ) : ℝ :=
  (∑ i : Fin n, phaseValue g (phaseAt i)) / n

/-- Exact sum over the actual Fin n positions, for every phase statistic.
An indicator gives the count of any one state. -/
theorem scheduled_sum (g : Phase → ℝ) (n : ℕ) :
    (∑ i : Fin n, phaseValue g (phaseAt i)) = activeCount n * phaseMean g := by
  let val : ScheduleSlot n → ℝ := fun t => phaseValue g (slotPhase t)
  change (∑ i : Fin n, val (slotEquiv n i)) = _
  rw [(slotEquiv n).sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [val, slotPhase, phaseValue, Fintype.sum_sigma, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_zero, add_zero,
    phaseMultiplicity_real, activeCount, Nat.cast_mul, phaseMean]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  ring

theorem blockMean_eq (g : Phase → ℝ) (n : ℕ) :
    blockMean g n = activeShare n * phaseMean g := by
  rw [blockMean, scheduled_sum, activeShare, div_mul_eq_mul_div]

/-- Mean score, energy or any other additive phase statistic per block use. -/
theorem blockMean_tendsto (g : Phase → ℝ) :
    Tendsto (blockMean g) atTop (𝓝 (activeFraction * phaseMean g)) := by
  rw [show blockMean g = fun n => activeShare n * phaseMean g from funext (blockMean_eq g)]
  exact activeShare_tendsto.mul_const _

/-- Integer counts of each phase on the length-n grid. -/
theorem scheduled_count (n : ℕ) (s : Phase) :
    (Finset.univ.filter (fun i : Fin n => phaseAt i = some s)).card =
      periodCount n * phaseMultiplicity s := by
  let g : Phase → ℝ := fun t => if t = s then 1 else 0
  have he (i : Fin n) : phaseValue g (phaseAt i) = if phaseAt i = some s then 1 else 0 := by
    cases phaseAt i <;> simp [g, phaseValue]
  have hm : phaseMean g = (mass s : ℝ) := by simp [phaseMean, g]
  have h := scheduled_sum g n
  simp_rw [he] at h
  rw [hm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  apply Nat.cast_injective (R := ℝ)
  rw [h, Nat.cast_mul, phaseMultiplicity_real, activeCount, Nat.cast_mul]
  ring

/-- Turn any one of the six per-use margins into a bound on the actual
score sum. The two terms on the left are threshold and extra gap. -/
theorem scheduled_score_gap {g : Phase → ℝ} {r : ℝ} {n : ℕ} (hn : 0 < n)
    (h : r + testMargin + testMargin < activeShare n * phaseMean g) :
    (n : ℝ) * (r + testMargin) + n * testMargin < ∑ i : Fin n, phaseValue g (phaseAt i) := by
  rw [← blockMean_eq, blockMean, lt_div_iff₀ (Nat.cast_pos.mpr hn)] at h
  linarith only [h]

def phasePower (r : Rx) (s : Phase) : ℝ := power s r

theorem phasePower_mean (r : Rx) : phaseMean (phasePower r) = (budget r : ℝ) :=
  power_sum_real r

theorem blockPower_tendsto (r : Rx) :
    Tendsto (blockMean (phasePower r)) atTop (𝓝 (activeFraction * (budget r : ℝ))) := by
  simpa only [phasePower_mean] using blockMean_tendsto (phasePower r)

/-- Energy slack is already available in the mean at every positive length. -/
theorem scheduled_power_gap (r : Rx) {n : ℕ} (hn : 0 < n) :
    (∑ i : Fin n, phaseValue (phasePower r) (phaseAt i)) + n * testMargin <
      (n : ℝ) * (budget r : ℝ) := by
  have hs : activeFraction * (budget r : ℝ) + testMargin < (budget r : ℝ) := by
    cases r <;> norm_num [activeFraction, testMargin, budget]
  rw [scheduled_sum, phasePower_mean]
  linarith only [mul_le_mul_of_nonneg_right (activeCount_bound n) (budget_pos_real r).le,
    mul_lt_mul_of_pos_left hs (show (0 : ℝ) < n from Nat.cast_pos.mpr hn)]

/-- Same schedule for all six decoding tests and both power constraints. -/
theorem schedule_eventually (h : ReceiverBounds c11 c21 p1 c22 c12 p2) :
    ∀ᶠ n in atTop, 0 < n ∧ ScoreSlack (activeShare n) c11 c21 p1 c22 c12 p2 ∧
      ∀ r : Rx, blockMean (phasePower r) n + testMargin < (budget r : ℝ) := by
  filter_upwards [eventually_gt_atTop 0, scoreSlack_eventually h] with n hn hs
  refine ⟨hn, hs, fun r => ?_⟩
  rw [blockMean, ← lt_sub_iff_add_lt, div_lt_iff₀ (Nat.cast_pos.mpr hn)]
  linarith only [scheduled_power_gap r hn]

end
end Noiseberg.Coding

end Schedule

section LayerPower

/-! Distributions of the transmitted amplitudes. Both idle coordinates and
zero-power layers transmit the constant zero. -/

open MeasureTheory Noiseberg.States

namespace Noiseberg.Coding
noncomputable section

def layerLaw (t : ℚ × ℚ) : Measure ℝ :=
  (inputLaw t.2).map (fun x : ℝ => Real.sqrt t.1 * x)

def commonLaw (r : Rx) : Option Phase → Measure ℝ
  | none => Measure.dirac 0
  | some s => layerLaw (common s r)

def privateLaw (r : Rx) : Option Phase → Measure ℝ
  | none => Measure.dirac 0
  | some s => layerLaw (privateLayer s r)

theorem layerLaw_silent : layerLaw (0, 0) = Measure.dirac 0 := by
  simp [layerLaw, Measure.map_const]

theorem layerLaw_probability (s : Phase) (r : Rx) {t : ℚ × ℚ} (ht : t ∈ levels s r) :
    IsProbabilityMeasure (layerLaw t) := by
  have := inputLaw_probability t.2 (input_layer_nonneg s r ht)
  unfold layerLaw
  exact Measure.isProbabilityMeasure_map (measurable_const_mul _).aemeasurable

instance commonLaw_probability (r : Rx) (s : Option Phase) :
    IsProbabilityMeasure (commonLaw r s) := by
  cases s with
  | none => simp only [commonLaw]; infer_instance
  | some s => exact layerLaw_probability s r (t := common s r) (by simp [levels])

instance privateLaw_probability (r : Rx) (s : Option Phase) :
    IsProbabilityMeasure (privateLaw r s) := by
  cases s with
  | none => simp only [privateLaw]; infer_instance
  | some s => exact layerLaw_probability s r (t := privateLayer s r) (by simp [levels])

abbrev commonWordLaw (r : Rx) (n : ℕ) :=
  Measure.pi (fun i : Fin n => commonLaw r (phaseAt i))

abbrev privateWordLaw (r : Rx) (n : ℕ) :=
  Measure.pi (fun i : Fin n => privateLaw r (phaseAt i))

end
end Noiseberg.Coding

end LayerPower

section PhysicalSlots

/-! The two receivers see the same four inputs, in different decoding orders.
The fifth slot is the receiver's own noise. -/
namespace Noiseberg.Coding

open MeasureTheory ProbabilityTheory States
noncomputable section

def physicalInput (r : Rx) (i : Fin 5) (w : SentScalar) : ℝ :=
  match r with
  | .one => ![w.1.1.1, w.1.2.1, w.1.1.2, w.1.2.2, w.2.1] i
  | .two => ![w.1.2.1, w.1.1.1, w.1.2.2, w.1.1.2, w.2.2] i

def physicalGain (a : ℝ) (i : Fin 5) : ℝ := ![1, a, 1, a, 1] i

def physicalObs (a : ℝ) (r : Rx) (k : ℕ) (w : SentScalar) : ℝ :=
  let c := physicalInput r 0 w
  let d := physicalInput r 1 w
  let p := physicalInput r 2 w
  let q := physicalInput r 3 w
  let z := physicalInput r 4 w
  match k with
  | 0 => (c + p) + a * (d + q) + z
  | 1 => p + a * (d + q) + z
  | 2 => p + a * q + z
  | _ => a * q + z

abbrev physicalLaw (s : Option Phase) : Measure SentScalar :=
  (((commonLaw .one s).prod (privateLaw .one s)).prod
    ((commonLaw .two s).prod (privateLaw .two s))).prod
      ((gaussianReal 0 1).prod (gaussianReal 0 1))

def physicalInputLaw (s : Option Phase) (r : Rx) (i : Fin 5) : Measure ℝ :=
  ![commonLaw r s, commonLaw (other r) s, privateLaw r s,
    privateLaw (other r) s, gaussianReal 0 1] i

instance physicalInputLaw_probability (s : Option Phase) (r : Rx) (i : Fin 5) :
    IsProbabilityMeasure (physicalInputLaw s r i) := by
  fin_cases i <;> simp [physicalInputLaw] <;> infer_instance

theorem physicalInput_measurable (r : Rx) (i : Fin 5) : Measurable (physicalInput r i) := by
  unfold physicalInput; cases r <;> fin_cases i <;> simp <;> fun_prop

theorem physicalObs_measurable (a : ℝ) (r : Rx) (k : ℕ) : Measurable (physicalObs a r k) := by
  have h := physicalInput_measurable r
  match k with
  | 0 => exact (((h 0).add (h 2)).add (((h 1).add (h 3)).const_mul a)).add (h 4)
  | 1 => exact ((h 2).add (((h 1).add (h 3)).const_mul a)).add (h 4)
  | 2 => exact ((h 2).add ((h 3).const_mul a)).add (h 4)
  | _ + 3 => exact ((h 3).const_mul a).add (h 4)

end
end Noiseberg.Coding

end PhysicalSlots

section DenseKernel

/-! Integer convolution with a shared denominator. All coefficient lists
start with the constant term. No rational reductions occur inside a power. -/

namespace Noiseberg.Dense

def add : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: add p q

def mul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => add (q.map (a * ·)) (0 :: mul p q)

def power (c : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | k + 1 => mul c (power c k)

/-- Horner evaluation with consecutive odd multipliers. -/
def weighted : List ℤ → ℕ → ℤ
  | [], _ => 0
  | a :: p, i => a + ((2 * i + 1 : ℕ) : ℤ) * weighted p (i + 1)

def moment (c : List ℤ) (d k : ℕ) : ℚ :=
  (weighted (power c k) 0 : ℚ) / (d ^ k : ℕ)

end Noiseberg.Dense

end DenseKernel

section DensePoly

/-! Interpretation of a dense integer coefficient table with a common denominator. -/

namespace Noiseberg.Dense

open Polynomial

noncomputable section

def raw : List ℤ → Polynomial ℚ
  | [] => 0
  | a :: p => C (a : ℚ) + X * raw p

def poly (c : List ℤ) (d : ℕ) : Polynomial ℚ :=
  C (d : ℚ)⁻¹ * raw c

end
end Noiseberg.Dense

end DensePoly

section EntropyTaylor

/-! A polynomial enclosure for twice the relative entropy integrand. -/
namespace Noiseberg

noncomputable section

/-- Terms of degrees two through seven. The missing linear term integrates
to zero when the density ratio is normalized. -/
def entropyPoly7 (h : ℝ) : ℝ :=
  h ^ 2 - h ^ 3 / 3 + h ^ 4 / 6 - h ^ 5 / 10 + h ^ 6 / 15 - h ^ 7 / 21

private def entropyError (h : ℝ) : ℝ :=
  2 * (1 + h) * Real.log (1 + h) - 2 * h - entropyPoly7 h

private def entropySlope (h : ℝ) : ℝ :=
  2 * Real.log (1 + h) -
    2 * (h - h ^ 2 / 2 + h ^ 3 / 3 - h ^ 4 / 4 + h ^ 5 / 5 - h ^ 6 / 6)

private lemma entropyError_deriv {x : ℝ} (hx : 0 < 1 + x) :
    HasDerivAt entropyError (entropySlope x) x := by
  have t := (hasDerivAt_id' x).const_add 1
  have a := (hasDerivAt_pow 2 x).sub ((hasDerivAt_pow 3 x).div_const 3)
  have b := (a.add ((hasDerivAt_pow 4 x).div_const 6)).sub ((hasDerivAt_pow 5 x).div_const 10)
  have p := (b.add ((hasDerivAt_pow 6 x).div_const 15)).sub ((hasDerivAt_pow 7 x).div_const 21)
  have e := ((t.const_mul 2).mul (t.log hx.ne')).sub ((hasDerivAt_id' x).const_mul 2)
  convert e.sub p using 1 <;> try rfl
  unfold entropySlope
  norm_num
  field_simp
  ring

private lemma entropySlope_deriv {x : ℝ} (hx : 0 < 1 + x) :
    HasDerivAt entropySlope (2 * x ^ 6 / (1 + x)) x := by
  have t := (hasDerivAt_id' x).const_add 1
  have a := (hasDerivAt_id' x).sub ((hasDerivAt_pow 2 x).div_const 2)
  have b := (a.add ((hasDerivAt_pow 3 x).div_const 3)).sub ((hasDerivAt_pow 4 x).div_const 4)
  have p := (b.add ((hasDerivAt_pow 5 x).div_const 5)).sub ((hasDerivAt_pow 6 x).div_const 6)
  convert ((t.log hx.ne').const_mul 2).sub (p.const_mul 2) using 1 <;> try rfl
  norm_num
  field_simp
  ring

/-- A function with nonnegative second derivative and a stationary zero at
the origin is nonnegative on the whole half-line containing that point. -/
private lemma nonneg_of_stationary_zero {a h : ℝ} (ha : a ≤ 0) (hh : a ≤ h)
    {f g k : ℝ → ℝ} (hf : ∀ x, a ≤ x → HasDerivAt f (g x) x)
    (hg : ∀ x, a ≤ x → HasDerivAt g (k x) x) (hk : ∀ x, a ≤ x → 0 ≤ k x)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) : 0 ≤ f h := by
  have mono : MonotoneOn g (Set.Ici a) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := k) (convex_Ici a)
    · exact fun x hx => (hg x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hg x (interior_subset hx)).hasDerivWithinAt
    · exact fun x hx => hk x (interior_subset hx)
  rcases lt_trichotomy 0 h with pos | eq | neg
  · obtain ⟨x, hx, slope⟩ := exists_hasDerivAt_eq_slope f g pos
      (fun t ht => (hf t (ha.trans ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => hf t (ha.trans ht.1.le))
    have hsign := mono ha (ha.trans hx.1.le) hx.1.le
    rw [hg0, slope, hf0, sub_zero, sub_zero] at hsign
    simpa only [zero_mul] using (le_div_iff₀ pos).mp hsign
  · exact (eq ▸ hf0.ge : 0 ≤ f h)
  · obtain ⟨x, hx, slope⟩ := exists_hasDerivAt_eq_slope f g neg
      (fun t ht => (hf t (hh.trans ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => hf t (hh.trans ht.1.le))
    have hsign := mono (hh.trans hx.1.le) ha hx.2.le
    rw [hg0, slope, hf0] at hsign
    simpa only [zero_mul, sub_nonpos] using (div_le_iff₀ (sub_pos.mpr neg)).mp hsign

/-- Pointwise enclosure valid for every positive floor `m ≤ 1` on the
density ratio `1 + h`. There is no upper bound on the perturbation `h`. -/
theorem entropyTaylor7 {m h : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hh : m ≤ 1 + h) :
    0 ≤ 2 * (1 + h) * Real.log (1 + h) - 2 * h - entropyPoly7 h ∧
    2 * (1 + h) * Real.log (1 + h) - 2 * h - entropyPoly7 h ≤ h ^ 8 / (28 * m) := by
  have ha := sub_nonpos.mpr hm1
  have hh' : m - 1 ≤ h := by linarith
  have pos : ∀ x : ℝ, m - 1 ≤ x → 0 < 1 + x := by intros; linarith
  have he : entropyError 0 = 0 := by simp [entropyError, entropyPoly7]
  have hs : entropySlope 0 = 0 := by simp [entropySlope]
  change 0 ≤ entropyError h ∧ entropyError h ≤ h ^ 8 / (28 * m)
  constructor
  · exact nonneg_of_stationary_zero ha hh' (g := entropySlope)
      (k := fun x => 2 * x ^ 6 / (1 + x))
      (fun x hx => entropyError_deriv (pos x hx))
      (fun x hx => entropySlope_deriv (pos x hx))
      (fun x hx => div_nonneg (by positivity) (pos x hx).le) he hs
  · apply sub_nonneg.mp
    apply nonneg_of_stationary_zero ha hh'
      (f := fun x => x ^ 8 / (28 * m) - entropyError x)
      (g := fun x => 8 * x ^ 7 / (28 * m) - entropySlope x)
      (k := fun x => 2 * x ^ 6 / m - 2 * x ^ 6 / (1 + x))
    · intro x hx
      convert ((hasDerivAt_pow 8 x).div_const (28 * m)).sub
        (entropyError_deriv (pos x hx)) using 1 <;> try rfl
    · intro x hx
      convert (((hasDerivAt_pow 7 x).const_mul 8).div_const (28 * m)).sub
        (entropySlope_deriv (pos x hx)) using 1 <;> try rfl
      norm_num
      ring
    · intro x hx
      exact sub_nonneg.mpr (div_le_div_of_nonneg_left (by positivity) hm (by linarith))
    · simp [he]
    · simp [hs]

end
end Noiseberg

end EntropyTaylor

section Moments

/-! Raw moments of the standard normal law and the finite coefficient sum
used for polynomials in the squared observation. -/

namespace Noiseberg

open MeasureTheory ProbabilityTheory

theorem gaussian_integrable_pow (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n) (gaussianReal 0 1) :=
  integrable_pow_of_mem_interior_integrableExpSet (X := fun x ↦ x) (by simp) n

private theorem gaussian_moment_deriv (n : ℕ) :
    (∫ x, x ^ n ∂gaussianReal 0 1) =
      iteratedDeriv n (fun t : ℝ ↦ Real.exp (t ^ 2 / 2)) 0 := by
  simpa only [mgf_fun_id_gaussianReal, zero_mul, zero_add, NNReal.coe_one, one_mul, Pi.pow_apply]
    using (iteratedDeriv_mgf_zero (X := fun x ↦ x) (μ := gaussianReal 0 1) (by simp) n).symm

/-- Differentiate the identity M'(t) = t M(t) another n + 1 times at zero.
Only the term differentiating the first factor once contributes. -/
theorem gaussian_moment_step (n : ℕ) :
    (∫ x, x ^ (n + 2) ∂gaussianReal 0 1) =
      (n + 1 : ℝ) * ∫ x, x ^ n ∂gaussianReal 0 1 := by
  have hd : deriv (fun t : ℝ ↦ Real.exp (t ^ 2 / 2)) =
      fun t ↦ t * Real.exp (t ^ 2 / 2) := by
    funext t
    rw [deriv_exp (by fun_prop), deriv_div_const, deriv_fun_pow (by fun_prop)]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, deriv_id'']
    ring
  rw [gaussian_moment_deriv, gaussian_moment_deriv, iteratedDeriv_succ', hd,
    iteratedDeriv_fun_mul (by fun_prop) (by fun_prop),
    Finset.sum_eq_single_of_mem 1 (by simp)]
  · simp [iteratedDeriv_fun_id_zero]
  · intro i _ hi
    simp [iteratedDeriv_fun_id_zero, hi]

/-- At j = 0 the natural subtraction yields 0 and the factor is 0‼ = 1. -/
theorem gaussian_even_moment (j : ℕ) :
    (∫ x, x ^ (2 * j) ∂gaussianReal 0 1) = (Nat.doubleFactorial (2 * j - 1) : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, gaussian_moment_step, ih, show 2 * j + 2 - 1 = 2 * j + 1 by omega,
      Nat.doubleFactorial_add_one]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]

theorem gaussian_odd_moment (j : ℕ) :
    (∫ x, x ^ (2 * j + 1) ∂gaussianReal 0 1) = 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * j.succ + 1 = 2 * j + 1 + 2 by omega, gaussian_moment_step, ih, mul_zero]

theorem gaussian_integrable_eval_sq (p : Polynomial ℝ) :
    Integrable (fun x ↦ p.eval (x ^ 2)) (gaussianReal 0 1) := by
  simp_rw [Polynomial.eval_eq_sum_range, ← pow_mul]
  exact integrable_finsetSum _ fun i _ ↦ (gaussian_integrable_pow (2 * i)).const_mul (p.coeff i)

theorem gaussian_integral_eval_sq (p : Polynomial ℝ) :
    (∫ x, p.eval (x ^ 2) ∂gaussianReal 0 1) =
      ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * (Nat.doubleFactorial (2 * i - 1) : ℝ) := by
  simp_rw [Polynomial.eval_eq_sum_range, ← pow_mul]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, gaussian_even_moment]
  · exact fun i _ ↦ (gaussian_integrable_pow (2 * i)).const_mul (p.coeff i)

theorem gaussian_integrable_eval_sq_pow (p : Polynomial ℝ) (k : ℕ) :
    Integrable (fun x ↦ p.eval (x ^ 2) ^ k) (gaussianReal 0 1) := by
  simpa only [Polynomial.eval_pow] using gaussian_integrable_eval_sq (p ^ k)

/-- Each moment of the perturbation is a finite sum. The entropy enclosure uses
k = 2 through 8, including the moment that controls its remainder. -/
theorem gaussian_integral_eval_sq_pow (p : Polynomial ℝ) (k : ℕ) :
    (∫ x, p.eval (x ^ 2) ^ k ∂gaussianReal 0 1) =
      ∑ i ∈ Finset.range ((p ^ k).natDegree + 1),
        (p ^ k).coeff i * (Nat.doubleFactorial (2 * i - 1) : ℝ) := by
  simpa only [Polynomial.eval_pow] using gaussian_integral_eval_sq (p ^ k)

end Noiseberg

end Moments

section EntropyIntegral

/-! Gaussian entropy bounds in terms of finite polynomial coefficient sums. -/
namespace Noiseberg

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The kth moment of a perturbation polynomial evaluated at the squared
standard normal observation, written as a finite sum. -/
def gaussianPolyMoment (p : Polynomial ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range ((p ^ k).natDegree + 1),
    (p ^ k).coeff i * (Nat.doubleFactorial (2 * i - 1) : ℝ)

theorem gaussianPolyMoment_eq_integral (p : Polynomial ℝ) (k : ℕ) :
    gaussianPolyMoment p k = ∫ x, p.eval (x ^ 2) ^ k ∂gaussianReal 0 1 :=
  (gaussian_integral_eval_sq_pow p k).symm

/-- The order-seven approximation after the linear term cancels. -/
def entropySum7 (M : ℕ → ℝ) : ℝ :=
  M 2 - M 3 / 3 + M 4 / 6 - M 5 / 10 + M 6 / 15 - M 7 / 21

/-- Twice the relative entropy in nats when the density ratio is
`1 + p.eval (x ^ 2)` with respect to the standard Gaussian law. -/
def gaussianEntropy2 (p : Polynomial ℝ) : ℝ :=
  ∫ x, 2 * (1 + p.eval (x ^ 2)) * Real.log (1 + p.eval (x ^ 2)) ∂gaussianReal 0 1

private theorem entropy_poly_integral (p : Polynomial ℝ) :
    Integrable (fun x => entropyPoly7 (p.eval (x ^ 2))) (gaussianReal 0 1) ∧
    (∫ x, entropyPoly7 (p.eval (x ^ 2)) ∂gaussianReal 0 1) =
      entropySum7 (gaussianPolyMoment p) := by
  have hp := gaussian_integrable_eval_sq_pow p
  have i₃ := (hp 3).div_const 3
  have i₄ := (hp 4).div_const 6
  have i₅ := (hp 5).div_const 10
  have i₆ := (hp 6).div_const 15
  have i₇ := (hp 7).div_const 21
  have s₃ := (hp 2).sub' i₃
  have s₄ := s₃.fun_add i₄
  have s₅ := s₄.sub' i₅
  have s₆ := s₅.fun_add i₆
  refine ⟨s₆.sub' i₇, ?_⟩
  unfold entropyPoly7 entropySum7
  rw [integral_sub s₆ i₇, integral_add s₅ i₆, integral_sub s₄ i₅, integral_add s₃ i₄,
    integral_sub (hp 2) i₃]
  simp only [integral_div, gaussianPolyMoment_eq_integral]

/-- A positive floor controls the error by an integrable eighth power.
This also proves integrability of the logarithmic expression itself. -/
theorem gaussian_entropy_integrable (p : Polynomial ℝ) {m : ℝ}
    (hm : 0 < m) (hm1 : m ≤ 1) (hf : ∀ x : ℝ, m ≤ 1 + p.eval (x ^ 2)) :
    Integrable (fun x => 2 * (1 + p.eval (x ^ 2)) * Real.log (1 + p.eval (x ^ 2)))
      (gaussianReal 0 1) := by
  have hp := gaussian_integrable_eval_sq p
  have ip := (entropy_poly_integral p).1
  have il := hp.const_mul 2
  have hr : AEMeasurable (fun x => 1 + p.eval (x ^ 2)) (gaussianReal 0 1) :=
    aemeasurable_const.add hp.aemeasurable
  have ht := fun x => entropyTaylor7 hm hm1 (hf x)
  have ir : Integrable (fun x => 2 * (1 + p.eval (x ^ 2)) * Real.log (1 + p.eval (x ^ 2)) -
      2 * p.eval (x ^ 2) - entropyPoly7 (p.eval (x ^ 2))) (gaussianReal 0 1) := by
    refine ((gaussian_integrable_eval_sq_pow p 8).div_const (28 * m)).mono_nonneg ?_
      (ae_of_all _ fun x => (ht x).1) (ae_of_all _ fun x => (ht x).2)
    exact ((((hr.const_mul 2).mul hr.log).sub il.aemeasurable).sub ip.aemeasurable).aestronglyMeasurable
  simpa only [sub_add_cancel] using (ir.fun_add ip).fun_add il

/-- The zero first moment is an explicit finite normalization test.
The two endpoints use only moments through degree eight. -/
theorem gaussian_entropy_bound (p : Polynomial ℝ) {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)
    (hf : ∀ x : ℝ, m ≤ 1 + p.eval (x ^ 2)) (hzero : gaussianPolyMoment p 1 = 0) :
    gaussianEntropy2 p ∈ Set.Icc (entropySum7 (gaussianPolyMoment p))
      (entropySum7 (gaussianPolyMoment p) + gaussianPolyMoment p 8 / (28 * m)) := by
  have he := gaussian_entropy_integrable p hm hm1 hf
  have il := (gaussian_integrable_eval_sq p).const_mul 2
  obtain ⟨ip, heq⟩ := entropy_poly_integral p
  have ie := (he.sub' il).sub' ip
  have it := (gaussian_integrable_eval_sq_pow p 8).div_const (28 * m)
  have ht := fun x => entropyTaylor7 hm hm1 (hf x)
  have hi := integral_mono ie it fun x => (ht x).2
  have lo := integral_mono (integrable_fun_zero _ _ _) ie fun x => (ht x).1
  rw [gaussianPolyMoment_eq_integral] at hzero
  simp only [pow_one] at hzero
  rw [integral_sub (he.sub' il) ip, integral_sub he il, integral_const_mul, hzero,
    mul_zero, sub_zero, heq, integral_div, ← gaussianPolyMoment_eq_integral] at hi
  rw [integral_zero, integral_sub (he.sub' il) ip, integral_sub he il,
    integral_const_mul, hzero, mul_zero, sub_zero, heq] at lo
  exact ⟨sub_nonneg.mp lo, sub_le_iff_le_add'.mp hi⟩

end
end Noiseberg

end EntropyIntegral

section RationalMoments

/-! Exact rational evaluation of moments of a polynomial in a squared standard normal. -/

namespace Noiseberg

open MeasureTheory ProbabilityTheory

/-- Apply the even standard normal moments to a finite coefficient table,
starting at the constant term. -/
def gaussianRatSum (n : ℕ) (c : ℕ → ℚ) : ℚ :=
  ∑ i ∈ Finset.range n, c i * (Nat.doubleFactorial (2 * i - 1) : ℚ)

/-- Rational coefficient formula for the kth moment of the perturbation. -/
noncomputable def gaussianRatMoment (p : Polynomial ℚ) (k : ℕ) : ℚ :=
  gaussianRatSum ((p ^ k).natDegree + 1) (p ^ k).coeff

/-- Casting the polynomial first or the resulting moment last gives the
same real coefficient sum. -/
theorem gaussian_rat_moment_cast (p : Polynomial ℚ) (k : ℕ) :
    (∑ i ∈ Finset.range (((p.map (Rat.castHom ℝ)) ^ k).natDegree + 1),
      ((p.map (Rat.castHom ℝ)) ^ k).coeff i * (Nat.doubleFactorial (2 * i - 1) : ℝ)) =
      (gaussianRatMoment p k : ℝ) := by
  rw [← Polynomial.map_pow, Polynomial.natDegree_map_eq_of_injective (Rat.castHom ℝ).injective]
  simp only [gaussianRatMoment, gaussianRatSum, Polynomial.coeff_map, Rat.coe_castHom,
    Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast]

/-- For rational input coefficients the entire finite calculation can take
place in ℚ, with just one final cast into ℝ. -/
theorem gaussian_integral_rat_eval_sq_pow (p : Polynomial ℚ) (k : ℕ) :
    (∫ x, (p.map (Rat.castHom ℝ)).eval (x ^ 2) ^ k ∂gaussianReal 0 1) =
      (gaussianRatMoment p k : ℝ) := by
  rw [gaussian_integral_eval_sq_pow, gaussian_rat_moment_cast]

/-- A certificate may pad the table with zeros up to any known degree bound. -/
theorem gaussianRatMoment_eq_sum (p : Polynomial ℚ) (k n : ℕ) (c : ℕ → ℚ)
    (hd : (p ^ k).natDegree < n)
    (hc : ∀ i < n, c i = (p ^ k).coeff i) :
    gaussianRatMoment p k = gaussianRatSum n c := by
  unfold gaussianRatMoment gaussianRatSum
  calc
    _ = ∑ i ∈ Finset.range n, (p ^ k).coeff i * (Nat.doubleFactorial (2 * i - 1) : ℚ) := by
      refine Finset.sum_subset (Finset.range_mono hd) ?_
      intro i _ hi
      have h : (p ^ k).natDegree < i := by
        simp only [Finset.mem_range] at hi
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt h, zero_mul]
    _ = _ := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hc i (Finset.mem_range.mp hi)]

end Noiseberg

end RationalMoments

section RationalEntropy

/-! Rational endpoints for twice the Gaussian relative entropy. -/

namespace Noiseberg

/-- The order-seven lower endpoint from a table of rational moments. -/
def entropyRatLo (M : ℕ → ℚ) : ℚ :=
  M 2 - M 3 / 3 + M 4 / 6 - M 5 / 10 + M 6 / 15 - M 7 / 21

/-- The upper endpoint uses the eighth moment and a positive density floor. -/
def entropyRatHi (M : ℕ → ℚ) (m : ℚ) : ℚ :=
  entropyRatLo M + M 8 / (28 * m)

/-- The table need only agree with the first eight moments. The first
moment checks normalization, and the density floor must hold globally. -/
theorem gaussian_rat_entropy_of_moments (p : Polynomial ℚ) (M : ℕ → ℚ) {m : ℚ}
    (hm : 0 < m) (hm1 : m ≤ 1)
    (hf : ∀ x : ℝ, (m : ℝ) ≤ 1 + (p.map (Rat.castHom ℝ)).eval (x ^ 2))
    (hM : ∀ k : ℕ, 1 ≤ k → k ≤ 8 → gaussianRatMoment p k = M k)
    (hzero : M 1 = 0) :
    gaussianEntropy2 (p.map (Rat.castHom ℝ)) ∈
      Set.Icc (entropyRatLo M : ℝ) (entropyRatHi M m : ℝ) := by
  have hcast (k : ℕ) (hl : 1 ≤ k) (hu : k ≤ 8) :
      gaussianPolyMoment (p.map (Rat.castHom ℝ)) k = (M k : ℝ) := by
    rw [gaussianPolyMoment_eq_integral, gaussian_integral_rat_eval_sq_pow, hM k hl hu]
  have h₀ : gaussianPolyMoment (p.map (Rat.castHom ℝ)) 1 = 0 := by
    rw [hcast 1 le_rfl (by decide), hzero, Rat.cast_zero]
  have hb := gaussian_entropy_bound _ (m := m) (by exact_mod_cast hm) (by exact_mod_cast hm1) hf h₀
  unfold entropyRatHi entropyRatLo
  push_cast
  simpa (disch := decide) only [entropySum7, hcast] using hb

/-- Apply the rational enclosure directly to the coefficients of p. -/
theorem gaussian_rat_entropy_bound (p : Polynomial ℚ) {m : ℚ}
    (hm : 0 < m) (hm1 : m ≤ 1)
    (hf : ∀ x : ℝ, (m : ℝ) ≤ 1 + (p.map (Rat.castHom ℝ)).eval (x ^ 2))
    (hzero : gaussianRatMoment p 1 = 0) :
    gaussianEntropy2 (p.map (Rat.castHom ℝ)) ∈
      Set.Icc (entropyRatLo (gaussianRatMoment p) : ℝ)
        (entropyRatHi (gaussianRatMoment p) m : ℝ) :=
  gaussian_rat_entropy_of_moments p _ hm hm1 hf (fun _ _ _ ↦ rfl) hzero

end Noiseberg

end RationalEntropy

section DenseMoments

/-! Correctness of dense integer convolution and Horner evaluation for
polynomials with a common rational denominator. -/

namespace Noiseberg.Dense

open Polynomial MeasureTheory ProbabilityTheory

theorem raw_add (p q : List ℤ) : raw (add p q) = raw p + raw q := by
  induction p generalizing q with
  | nil => simp [add, raw]
  | cons a p ih =>
    cases q with
    | nil => simp [add, raw]
    | cons b q =>
      simp only [add, raw, ih, Int.cast_add, map_add]
      ring

theorem raw_scale (a : ℤ) (p : List ℤ) :
    raw (p.map (a * ·)) = C (a : ℚ) * raw p := by
  induction p with
  | nil => simp [raw]
  | cons b p ih =>
    simp only [List.map_cons, raw, ih, Int.cast_mul, map_mul]
    ring

theorem raw_mul (p q : List ℤ) : raw (mul p q) = raw p * raw q := by
  induction p with
  | nil => simp [mul, raw]
  | cons a p ih =>
    rw [mul, raw_add, raw_scale, raw, ih, raw]
    simp only [Int.cast_zero, map_zero]
    ring

theorem raw_power (c : List ℤ) (k : ℕ) : raw (power c k) = raw c ^ k := by
  induction k with
  | zero => simp [power, raw]
  | succ k ih => rw [power, raw_mul, ih, pow_succ']

private theorem weighted_integral (c : List ℤ) (i : ℕ) :
    (∫ x, x ^ (2 * i) * ((raw c).map (Rat.castHom ℝ)).eval (x ^ 2) ∂gaussianReal 0 1) =
      (Nat.doubleFactorial (2 * i - 1) : ℝ) * (weighted c i : ℝ) := by
  induction c generalizing i with
  | nil => simp [raw, weighted]
  | cons a c ih =>
    let p := (raw c).map (Rat.castHom ℝ)
    have h : Integrable (fun x ↦ x ^ (2 * (i + 1)) * p.eval (x ^ 2)) (gaussianReal 0 1) := by
      convert gaussian_integrable_eval_sq (X ^ (i + 1) * p) using 1
      funext x
      rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, ← pow_mul]
    have he (x : ℝ) :
        x ^ (2 * i) * ((raw (a :: c)).map (Rat.castHom ℝ)).eval (x ^ 2) =
          a * x ^ (2 * i) + x ^ (2 * (i + 1)) * p.eval (x ^ 2) := by
      simp only [raw, Polynomial.map_add, Polynomial.map_mul, map_C, map_X, eval_add, eval_mul,
        eval_C, eval_X, Rat.coe_castHom, Rat.cast_intCast, p]
      ring
    simp_rw [he]
    rw [integral_add ((gaussian_integrable_pow (2 * i)).const_mul _) h,
      integral_const_mul, gaussian_even_moment, ih (i + 1), weighted, Nat.mul_succ,
      show 2 * i + 2 - 1 = 2 * i + 1 by omega, Nat.doubleFactorial_add_one]
    push_cast
    ring

theorem moment_eq (c : List ℤ) (d k : ℕ) :
    moment c d k = gaussianRatMoment (poly c d) k := by
  apply Rat.cast_injective (α := ℝ)
  rw [← gaussian_integral_rat_eval_sq_pow]
  have hw := weighted_integral (power c k) 0
  simp only [Nat.mul_zero, Nat.zero_sub, Nat.doubleFactorial, Nat.cast_one, pow_zero,
    one_mul, raw_power, Polynomial.map_pow, eval_pow] at hw
  simp only [poly, Polynomial.map_mul, map_C, eval_mul, eval_C, mul_pow, integral_const_mul,
    hw, moment, Rat.coe_castHom]
  push_cast
  ring

end Noiseberg.Dense

end DenseMoments

section DenseWitness

/-! E-state perturbations in ascending powers of x² from sprint71/bit71/audit.py.
Each row uses a single positive integer denominator. -/

namespace Noiseberg.Dense

open Noiseberg.States

def coeffs : Rx → ℕ → List ℤ
  | .one, 0 => [
      199659554307468607610562064464798745650912720057907697273855928795175133972880453680667134198480406124741986540427019748269091348746014992335352974655632958069728758742296438714051619575614508318512223161423774065817292099541575459009194155682980002410443193160381586099267126630494539510893534928079663977769979561442197446353638700075,
      -399319943294405054300919358823864445196004404406339447378187722360924744456175852489325765930574230259225216700743908306657226786872617772871897099185345411094506557324392579569751673636179848445261091070784245974085256420554489345017097200682265190910467018501904747065975757320859754823757486444257994899195787579197804836663886269850,
      66553880331679022588761945944273831938931298918723695630202063654924333495846008138827445526903803688829803503493261002800227298749552205765996302373656376510062002761238842943204491079709713001449318424284098858352373780960410875117088044600143919945982885688089802298232678396966294822635541283801962314949952647528578055054400234075,
      -111288375556225625506558798207428152208724615162833540170952491156979599533675352163587743513209107637431087379015708363976953828799674444768086073492571159737751553586543887806689840923363387335321154414904619953460025965502423227473208754843331866580382097103955025810965120680618320181332285946395577862966324831882842072733380,
      3974320561857323440808948517050430313208164081792320966687944090463155065402230757427748720400130705699337377043870180617711725649902553208870774716626190631056370849310599518695654484036916924207119181968752836754397666510810470722289620493541571006722501733949580842602875246073536863981786134023585787554984823078441286400925,
      17615435448933861633539356589297148437621358351249934450554445867600905051843827970497109936931389056255197958775909653764790455521445962293937715139128413163380711430712895193514169199749223866008450596616241132602528591651135826900951091059083775129215154166297777291746595849223166865955544212747673332193940757984243190,
      -266658594100559587854275920797677474123429285800300013171503734850857455490319928995526948550783231369371930714240942365069225681791819136320920164556033921568194933978718608588703273261210553147716327769491557348551805638911473242910953413762595691391754028328257877061055870981328690145635019489360738217164584332251995,
      -7976143005458958619952955369847725012500243971095694922677006715441053687668659736429237052795097840484781036966762073037742519073875772605886252962125044895027866192540972357519063191472206922663818096802371427627082658830465968445637238138091657022671476839539163694759422804931726445371092132799505425113982045760,
      66467858378824655166274628082064375104168699759130791022308389295342114063905497803576975439959148670706508641389683941981187658948964771715718774684375374125232218271174769645992193262268391022198484140019761896892355490253883070380310317817430475188928973662826364122995190041097720378092434439995878542616517048]
  | .one, 1 => [
      214220789192289850966345336209132103421614190786293833531343591217372312356586324725758759098091476061374750244396499019922207499509221219713177128317832955304632761896107002223498027680046513112060608886208322669118167129409179071660490154715,
      -427712723252464015198052671781430367794766834702507305978899852463381698985728659611599781721790055424776094200586609824650015617223886519370470557114189351755807721700025103228446776291155704640934724528311681276396937370356262908982548452540,
      70804429823727923402091263004638156061526151030722898490990932383922694545430498828817087392623526968934396892758229075421662703938663054610522455188426531053015428331841672008073271298606912136564604256584165173947635606269311747780227059950,
      94253062445464349313709205537786062971247019795561880952137823621106310662836039891662676766783574990729607548686679826830770880642573822497929392635934182849434612980466793054240431568137426638311700452678606780606536350813846406536780780,
      -3017654392501439224931176462850397865208120205180432626920854110204139706645421413110708318781637431527101355449316081225406893519193249420176381852758721100383894990010317678247065696063782960905489449343688163039949856481583621036535805,
      -23235093941485835751514915661845054155761081072642303329414067941405711611343429344197247240232683114216118085966260839331852052631340092221406430377833314377822745857566423960291885900836913649899990169179376703542715165070250041699472,
      352046877901300541689619934270379608420622440494580353475970726384935024414294384002988594548980047185092698272216073323209879585323334730627370157239898702694284028144945817580180089406619903786363487411808737932465381288943182449992]
  | .one, 2 => [
      5491496352884503552875535085727917546101857397596358472085770711829963360387,
      -10982992705769007105751070171455835092203714795192716944171541423659926720774,
      1830498784294834517625178361909305848700619132532119490695256903943321120129]
  | .two, 0 => [
      -268660919800525717205597852441682689179398085618710395311865534257064660200696739586037972299521684256974048976439642642568585565303974594346101772476938553126256985489605800023720885154214108137230072232677575835531655883581927313485605656320635472775944775543047709306391397270970792211842573381940350353879822698365665321454796830825,
      537295494959757983139523123542041689619190970108947760866366235521959336078118216580197088671641859624424555485202183740496646148970585513475482817303831357745010003038485857649729255323148533471147886226344137946232346582607904031821895221561586919865208190845936400563765652495713035190757297838284421913262725394204096807929208747100,
      -89531684164160379395635447380020925414034920795772641981924720798795579485598781484681638384979089622530366353781108247408332554712128397580229664287415825702901812540902526227015445743184723566338822514034096632836151749203774328562895871989431802635646438894899924390256420223940734817162212434625296599567282165429243815601094305450,
      -3513759820960931274925376571844702257414751362440880232647229972366918750383528458962165347379252915842254459125039587496011299170218727735042609050673347780174757521143179843410558188432222493044400016141828741322947592788212151517769056072086043188384284852416432648718820591285375262876856577072817093767392565742830493574244320,
      125627260129733710608482630146282581410896546968707023025877310575222373259030168929043224218476626347739632400621498082202107388248056773576606670779771723276952816996834102824462428423408022297133549330071587249718174261194571788825158958531862616870581176932481434490704996401007347683258708435474841991958800148298488915681700,
      -9056736567268461041531436593263510375750162930285660594827186285671448453929184102712336758686466044367206087727576816433137698885562153573520976592233816400893299064120169353467877773798431462216070520310969627419894549738466543458900243786494019275370747633802960346679733733470584561635990798059555889100912568072535952340,
      137289422491104302452159414104398834600672697320988611554505438071917235112560919322165762677733945148958112527478338714753553302933153012026847229838631292591787150097678513664863451441608618617881392868150617434765571398327663883097214296948575346825172278930226369734357478145509084537748961353451327679116436648874829570,
      -2180478094117342812729639174232121825292254195598285599486826710833698051866419855446342679307859872142527015980788581716692861151820789336134154403520934148178242920385888318236773899968714567483221272213348289027553721857778634123826079976000806738572814981009018875054857209298210717003322311804064795590534841759640,
      18170650784311190106080326451934348544102118296652379995723555923614150432220165462052855660898832267854391799839904847639107176265173244467784620029341117901485357669882402651973115833072621395693510601777902408562947682148155284365217333133340056154773458175075157292123810077485089308361019265033873296587790347997]
  | .two, 1 => [
      219329091238935206226487500646576497935415307800622343141440743709477419789182720060652376832662761101722339353625861866845371389022417243718745292736822062433555085,
      -438660142061002208550998796836881147158020917002837192721143173186901958963091528031677113345657205802328224920300672932336354953592476877882513533082731540946220340,
      73111330065588232157182329835298958717797020434867869745698319376448406083665979945527758677830656699643734962082744954486467275963841073277100887253180200877110170,
      -261277750906146403172739163753504958706853545667525101558102392949251296811721382981290710891146517806161739859893152748290073018985392669726347878322143881356,
      9331348246648085827597827276910891382387626630983039341360799748187546314704335106474668246112375635934347852139041169581788322106621166775940995654362281477]
  | .two, 2 => [
      16474489058653510658626605257183752638305572192789075416257312135489890081161,
      -32948978117307021317253210514367505276611144385578150832514624270979780162322,
      5491496352884503552875535085727917546101857397596358472085770711829963360387]
  | _, _ => []

def den : Rx → ℕ → ℕ
  | .one, 0 => 111433425289699772473335306920280599572018234314944970456261978908575834904782959663855001740351888271713955320093993005187931608922703628111321380709010514870994372949208146845232588780932779387635089241341130310809477821450780282806648625914306346787894248061966740495541554838859359236228530294579441711878491459813589771933593750000000000
  | .one, 1 => 1458100701874065312165307395271665919991141131151091269969839210618623869048216404723048844828923364943044895492336672115562183971310527614045493577456554940338388400691197952933172527421511517413789720311704386261017815236870371928412687500000000
  | .one, 2 => 12204751414589670116712507365764306943250027550214129937968379359622140800860000
  | .two, 0 => 143116190189169951901732015054757307913605311386019546193932797165795516758857320640827489997209190672226170701925254884318967496964856127222807064177761081058959536923872471187242575659976425198724881027989865971908510165868336864533084445199851094107473986022002061234046283428132814387829033957993582604965393969981476000625000000000000000
  | .two, 1 => 105731523079691383726020512130687395666594329893407086556995589660285541069907753146079725124767190642838392705407854583383629158931536021670640053958304400000000000000000
  | .two, 2 => 36618533051641330347771476956399724685487782650642389813905138078866422402580000
  | _, _ => 1

def floor : Rx → ℕ → ℚ
  | .one, 0 => (51484698238699885555650797 / 118475000000000000000000000 : ℚ)
  | .one, 1 => (51484871073412079 / 118475000000000000 : ℚ)
  | .one, 2 => (9991 / 10000 : ℚ)
  | .two, 0 => (51484698238699885555650797 / 118475000000000000000000000 : ℚ)
  | .two, 1 => (9990966460213 / 10000000000000 : ℚ)
  | .two, 2 => (9991 / 10000 : ℚ)
  | _, _ => 1

def outputMoment (r : Rx) (i k : ℕ) : ℚ := moment (coeffs r i) (den r i) k

end Noiseberg.Dense

end DenseWitness

section DenseEndpoints

/-! E-state enclosures for twice the relative entropy, rounded outwards at 35 places.
DenseBounds verifies these rational endpoints from the six coefficient tables. -/

namespace Noiseberg.Dense

open Noiseberg.States

def outputLo : Rx → ℕ → ℚ
  | .one, 0 => 856071277415895999101197 / 10^35
  | .one, 1 => 5769027666000973320868595540 / 10^35
  | .one, 2 => 53796062733888622609156487146 / 10^35
  | .two, 0 => 939829987513181545710116 / 10^35
  | .two, 1 => 1147469490305733441745518 / 10^35
  | .two, 2 => 53783513535335634839938289495 / 10^35
  | _, _ => 0

def outputHi : Rx → ℕ → ℚ
  | .one, 0 => 856071277415895999101203 / 10^35
  | .one, 1 => 5769027666009353997899724304 / 10^35
  | .one, 2 => 53796062769392247540994177114 / 10^35
  | .two, 0 => 939829987513181545710125 / 10^35
  | .two, 1 => 1147469490305733441745526 / 10^35
  | .two, 2 => 53783513570806085078198084240 / 10^35
  | _, _ => 0

end Noiseberg.Dense

end DenseEndpoints

section OutputFloor

/-! Direct global lower bounds for the six E-state output density ratios.
We bound a polynomial in t = x² by Horner evaluation on [0,T] and [T,∞).
The two quadratic cases use the exact square centered at t = 3. -/

namespace Noiseberg.Dense

open Polynomial Noiseberg.States

/-- On [0,T], multiplication by t sends a lower bound v to min(0,Tv). -/
private def near (T : ℕ) : List ℤ → ℤ
  | [] => 0
  | a :: p => a + min 0 ((T : ℤ) * near T p)

private def atCut (T : ℕ) : List ℤ → ℤ
  | [] => 0
  | a :: p => a + (T : ℤ) * atCut T p

/-- At T every proper suffix must be nonnegative. The constant term
of the full polynomial has no sign restriction. -/
private def safe (T : ℕ) : List ℤ → Bool
  | [] => true
  | _ :: p => decide (0 ≤ atCut T p) && safe T p

private noncomputable def value (p : List ℤ) (t : ℝ) : ℝ :=
  ((raw p).map (Rat.castHom ℝ)).eval t

private lemma value_cons (a : ℤ) (p : List ℤ) (t : ℝ) :
    value (a :: p) t = (a : ℝ) + t * value p t := by
  simp [value, raw]

private lemma near_le (T : ℕ) (p : List ℤ) {t : ℝ} (ht : 0 ≤ t) (hT : t ≤ T) :
    (near T p : ℝ) ≤ value p t := by
  induction p with
  | nil => simp [value, raw, near]
  | cons a p ih =>
    rw [value_cons, near, Int.cast_add, Int.cast_min, Int.cast_zero, Int.cast_mul, Int.cast_natCast]
    refine add_le_add le_rfl (le_trans ?_ (mul_le_mul_of_nonneg_left ih ht))
    rcases le_total 0 (near T p : ℝ) with h | h
    · exact (min_le_left _ _).trans (mul_nonneg ht h)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hT h)

private lemma atCut_le (T : ℕ) (p : List ℤ) (hp : safe T p = true)
    {t : ℝ} (hT : (T : ℝ) ≤ t) : (atCut T p : ℝ) ≤ value p t := by
  induction p with
  | nil => simp [value, raw, atCut]
  | cons a p ih =>
    simp only [safe, Bool.and_eq_true, decide_eq_true_eq] at hp
    rw [value_cons, atCut, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    have hn : (0 : ℝ) ≤ atCut T p := by exact_mod_cast hp.1
    exact add_le_add le_rfl (mul_le_mul hT (ih hp.2) hn ((Nat.cast_nonneg _).trans hT))

private lemma fromLower (p : List ℤ) (d : ℕ) (m : ℚ) (L : ℤ) (t : ℝ)
    (hL : (L : ℝ) ≤ value p t) (hm : m ≤ 1 + (L : ℚ) / d) :
    (m : ℝ) ≤ 1 + ((poly p d).map (Rat.castHom ℝ)).eval t := by
  have hm' := (Rat.cast_le (K := ℝ)).mpr hm
  push_cast at hm'
  refine hm'.trans (add_le_add le_rfl ?_)
  simpa [poly, value, div_eq_inv_mul] using div_le_div_of_nonneg_right hL (Nat.cast_nonneg d)

private lemma bySplit {p : List ℤ} {d : ℕ} {m : ℚ} (T : ℕ) (hs : safe T p = true)
    (hl : m ≤ 1 + (near T p : ℚ) / d) (hr : m ≤ 1 + (atCut T p : ℚ) / d) (x : ℝ) :
    (m : ℝ) ≤ 1 + ((poly p d).map (Rat.castHom ℝ)).eval (x ^ 2) := by
  rcases le_total (x ^ 2) (T : ℝ) with h | h
  · exact fromLower p d m _ _ (near_le T p (sq_nonneg x) h) hl
  · exact fromLower p d m _ _ (atCut_le T p hs h) hr

private lemma bySquare {p : List ℤ} {d : ℕ} {m : ℚ} (g : ℤ)
    (hp : p = [3*g, -6*g, g]) (hg : 0 ≤ g) (hm : m ≤ 1 + ((-6*g : ℤ) : ℚ) / d)
    (x : ℝ) : (m : ℝ) ≤ 1 + ((poly p d).map (Rat.castHom ℝ)).eval (x ^ 2) := by
  apply fromLower p d m _ _ _ hm
  rw [hp, value_cons, value_cons, value_cons]
  have h := mul_nonneg (show (0 : ℝ) ≤ g by exact_mod_cast hg) (sq_nonneg (x ^ 2 - 3))
  simp [value, raw]
  linarith only [h]

/-- Every distinct non-Gaussian output has the floor used in the original
rational receiver calculation. The proof holds for every real argument. -/
theorem outputFloor (r : Rx) (i : ℕ) (hi : i ≤ 2) (x : ℝ) :
    (floor r i : ℝ) ≤ 1 + ((poly (coeffs r i) (den r i)).map (Rat.castHom ℝ)).eval (x ^ 2) := by
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  cases r <;> rcases hi' with rfl | rfl | rfl
  · refine bySplit 3000 ?_ ?_ ?_ x <;> decide +kernel
  · refine bySplit 135 ?_ ?_ ?_ x <;> decide +kernel
  · refine bySquare (coeffs .one 2)[2]! ?_ ?_ ?_ x <;> decide +kernel
  · refine bySplit 800 ?_ ?_ ?_ x <;> decide +kernel
  · refine bySplit 100 ?_ ?_ ?_ x <;> decide +kernel
  · refine bySquare (coeffs .two 2)[2]! ?_ ?_ ?_ x <;> decide +kernel

end Noiseberg.Dense

end OutputFloor

section DenseBounds

/-! Kernel verification of the six E-state entropy enclosures. -/

namespace Noiseberg.Dense

open Noiseberg.States

private abbrev checkRow (r : Rx) (i : ℕ) : Prop :=
  0 < floor r i ∧ floor r i ≤ 1 ∧ outputMoment r i 1 = 0 ∧
  outputLo r i ≤ entropyRatLo (outputMoment r i) ∧
  entropyRatHi (outputMoment r i) (floor r i) ≤ outputHi r i

section

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checkOne0 : checkRow .one 0 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checkOne1 : checkRow .one 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checkOne2 : checkRow .one 2 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checkTwo0 : checkRow .two 0 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checkTwo1 : checkRow .two 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checkTwo2 : checkRow .two 2 := by decide +kernel
end

private theorem checkRows (r : Rx) (i : ℕ) (hi : i ≤ 2) : checkRow r i := by
  have hc : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  cases r <;> rcases hc with rfl | rfl | rfl
  · exact checkOne0
  · exact checkOne1
  · exact checkOne2
  · exact checkTwo0
  · exact checkTwo1
  · exact checkTwo2

theorem outputFloorPos (r : Rx) (i : ℕ) (hi : i ≤ 2) : 0 < (floor r i : ℝ) := by
  exact_mod_cast (checkRows r i hi).1

theorem outputFloorLeOne (r : Rx) (i : ℕ) (hi : i ≤ 2) : (floor r i : ℝ) ≤ 1 := by
  exact_mod_cast (checkRows r i hi).2.1

/-- Twice the relative entropy in nats, with the density perturbation
given by the dense table for the indicated receiver and decoding step. -/
theorem outputEntropyBound (r : Rx) (i : ℕ) (hi : i ≤ 2) :
    gaussianEntropy2 ((poly (coeffs r i) (den r i)).map (Rat.castHom ℝ)) ∈
      Set.Icc (outputLo r i : ℝ) (outputHi r i : ℝ) := by
  obtain ⟨hm, hm1, hz, hl, hu⟩ := checkRows r i hi
  have hb := gaussian_rat_entropy_of_moments (poly (coeffs r i) (den r i)) (outputMoment r i)
    hm hm1 (outputFloor r i hi) (fun k _ _ ↦ (moment_eq _ _ k).symm) hz
  exact ⟨le_trans (by exact_mod_cast hl) hb.1, le_trans hb.2 (by exact_mod_cast hu)⟩

end Noiseberg.Dense

end DenseBounds

section DenseNormalization

/-! The six standardized polynomial perturbations preserve mass, mean and
second moment. Prepending a zero multiplies a polynomial in x² by x². -/

namespace Noiseberg.Dense

open Polynomial MeasureTheory ProbabilityTheory Noiseberg.States

private theorem integral_of_zero_moment (c : List ℤ) (d : ℕ) (hz : moment c d 1 = 0) :
    (∫ x, ((poly c d).map (Rat.castHom ℝ)).eval (x ^ 2) ∂gaussianReal 0 1) = 0 := by
  rw [moment_eq] at hz
  simpa only [pow_one, hz, Rat.cast_zero] using gaussian_integral_rat_eval_sq_pow (poly c d) 1

private theorem zero_checks (r : Rx) (i : ℕ) (hi : i ≤ 2) :
    moment (coeffs r i) (den r i) 1 = 0 ∧ moment (0 :: coeffs r i) (den r i) 1 = 0 := by
  have hc : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  cases r <;> rcases hc with rfl | rfl | rfl <;> decide +kernel

theorem outputMass (r : Rx) (i : ℕ) (hi : i ≤ 2) :
    (∫ x, 1 + ((poly (coeffs r i) (den r i)).map (Rat.castHom ℝ)).eval (x ^ 2)
      ∂gaussianReal 0 1) = 1 := by
  rw [integral_add (integrable_const _) (gaussian_integrable_eval_sq _),
    integral_of_zero_moment _ _ (zero_checks r i hi).1]
  simp

private theorem firstMoment (p : Polynomial ℝ) :
    Integrable (fun x ↦ p.eval (x ^ 2) * x) (gaussianReal 0 1) ∧
    (∫ x, p.eval (x ^ 2) * x ∂gaussianReal 0 1) = 0 := by
  simp_rw [Polynomial.eval_eq_sum_range, Finset.sum_mul, mul_assoc, ← pow_mul, ← pow_succ]
  constructor
  · exact integrable_finsetSum _ fun i _ ↦
      (gaussian_integrable_pow (2 * i + 1)).const_mul (p.coeff i)
  · rw [integral_finsetSum]
    · simp [integral_const_mul, gaussian_odd_moment]
    · exact fun i _ ↦ (gaussian_integrable_pow (2 * i + 1)).const_mul (p.coeff i)

theorem outputMean (r : Rx) (i : ℕ) :
    (∫ x, (1 + ((poly (coeffs r i) (den r i)).map (Rat.castHom ℝ)).eval (x ^ 2)) * x
      ∂gaussianReal 0 1) = 0 := by
  simpa only [eval_add, eval_one] using
    (firstMoment (1 + (poly (coeffs r i) (den r i)).map (Rat.castHom ℝ))).2

theorem outputSecondMoment (r : Rx) (i : ℕ) (hi : i ≤ 2) :
    (∫ x, (1 + ((poly (coeffs r i) (den r i)).map (Rat.castHom ℝ)).eval (x ^ 2)) * x ^ 2
      ∂gaussianReal 0 1) = 1 := by
  have he (x : ℝ) :
      (1 + ((poly (coeffs r i) (den r i)).map (Rat.castHom ℝ)).eval (x ^ 2)) * x ^ 2 =
        x ^ 2 + ((poly (0 :: coeffs r i) (den r i)).map (Rat.castHom ℝ)).eval (x ^ 2) := by
    simp only [poly, raw, Int.cast_zero, map_zero, zero_add, Polynomial.map_mul, map_X,
      eval_mul, eval_X]
    ring
  simp_rw [he]
  rw [integral_add (gaussian_integrable_pow 2) (gaussian_integrable_eval_sq _),
    integral_of_zero_moment _ _ (zero_checks r i hi).2, add_zero]
  simpa using gaussian_even_moment 1

end Noiseberg.Dense

end DenseNormalization

section OutputPoly

namespace Noiseberg.States

/-- Receiver two sends no private signal during E. -/
def rowIndex (s : Phase) (r : Rx) (i : ℕ) : Option ℕ :=
  if s = .E then
    if i ≤ 2 then some i else if r = .two ∧ i = 3 then some 2 else none
  else none

theorem rowIndex_le {s : Phase} {r : Rx} {i j : ℕ} (h : rowIndex s r i = some j) : j ≤ 2 := by
  unfold rowIndex at h
  split_ifs at h <;> simp_all

noncomputable def outputPoly (s : Phase) (r : Rx) (i : ℕ) : Polynomial ℝ :=
  match rowIndex s r i with
  | none => 0
  | some j => (Dense.poly (Dense.coeffs r j) (Dense.den r j)).map (Rat.castHom ℝ)

theorem outputPoly_E (r : Rx) (i : ℕ) (hi : i ≤ 2) :
    outputPoly .E r i = (Dense.poly (Dense.coeffs r i) (Dense.den r i)).map (Rat.castHom ℝ) := by
  simp [outputPoly, rowIndex, hi]

end Noiseberg.States

end OutputPoly

section OutputLog

/-! Lower certificates for the logarithmic part of the receiver increments.
Reduce a variance ratio by powers of two and of 65/64, then round the
atanh argument down. Every omitted term is nonnegative. -/

namespace Noiseberg

noncomputable def logLowerSix (z : ℝ) : ℝ :=
  2 * (z + z^3/3 + z^5/5 + z^7/7 + z^9/9 + z^11/11)

theorem logLowerSix_bound {z : ℝ} (hz : 0 ≤ z) (hz' : z < 1) :
    logLowerSix z ≤ Real.log ((1 + z) / (1 - z)) := by
  have hl := Real.sum_range_le_log_div hz hz' 6
  norm_num [Finset.sum_range_succ] at hl
  unfold logLowerSix
  linarith only [hl]

theorem logLowerUnit : 15504186535965254150854045/10^27 ≤ Real.log (65/64) := by
  have h := logLowerSix_bound (z := 1/129) (by norm_num) (by norm_num)
  rw [show (1 + (1/129 : ℝ)) / (1 - 1/129) = 65/64 by norm_num] at h
  exact le_trans (by norm_num [logLowerSix]) h

private theorem logLowerUnitMul {z : ℝ} (j : ℕ) (hz : 0 ≤ z) (hz' : z < 1) :
    j * (15504186535965254150854045/10^27 : ℝ) + logLowerSix z ≤
      Real.log ((65/64)^j * ((1+z)/(1-z))) := by
  have hz1 := sub_pos.mpr hz'
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  exact add_le_add (mul_le_mul_of_nonneg_left logLowerUnit (by positivity))
    (logLowerSix_bound hz hz')

theorem logLowerTwo : 693147180559945309417232074/10^27 ≤ Real.log 2 := by
  have h := logLowerUnitMul (z := 5481431589214254956938153/10^27) 44 (by norm_num) (by norm_num)
  refine le_trans ?_ (h.trans (Real.log_le_log (by norm_num) ?_))
  · norm_num [logLowerSix]
  · norm_num

/-- The first two integers are exponents, the last two are downward-rounded
numerators for the residual atanh argument and the log ratio, respectively. -/
theorem outputLogRow {x y : ℝ} (i j m n : ℕ) (hx : 0 < x) (hy : 0 < y)
    (hm : (m : ℝ)/10^27 < 1)
    (harg : 2^i * (65/64)^j * (1 + (m : ℝ)/10^27) / (1 - (m : ℝ)/10^27) ≤ x / y)
    (hval : (n : ℝ)/10^27 ≤ i * (693147180559945309417232074/10^27 : ℝ) +
      j * (15504186535965254150854045/10^27 : ℝ) + logLowerSix ((m : ℝ)/10^27)) :
    (n : ℝ)/10^27 ≤ Real.log x - Real.log y := by
  have hz1 := sub_pos.mpr hm
  rw [mul_div_assoc, mul_assoc] at harg
  rw [← Real.log_div hx.ne' hy.ne']
  refine le_trans ?_ (Real.log_le_log (by positivity) harg)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  rw [add_assoc] at hval
  exact hval.trans (add_le_add (mul_le_mul_of_nonneg_left logLowerTwo (by positivity))
    (logLowerUnitMul j (by positivity) hm))

end Noiseberg

end OutputLog

section OutputLogRows

/-! Lower bounds on the logarithmic part of the 18 receiver increments.
Generated by `direct/gen_output_logs.py`. The table uses units of 10⁻²⁷.
A zero row corresponds to a silent decoded layer. -/

namespace Noiseberg.States

def outputLogNum : Phase → Rx → ℕ → ℕ
  | .base, .one, 0 => 0
  | .base, .one, 1 => 6144981631582288902665768
  | .base, .one, 2 => 13146290471493062133076856860
  | .base, .two, 0 => 24356512125158162814562822
  | .base, .two, 1 => 0
  | .base, .two, 2 => 0
  | .E, .one, 0 => 3192375695741317969451959071
  | .E, .one, 1 => 209962473408094326209826406
  | .E, .one, 2 => 9747694862221877716167527737
  | .E, .two, 0 => 30877605639850698040337027
  | .E, .two, 1 => 3394472442853199218735470485
  | .E, .two, 2 => 0
  | .R, .one, 0 => 4421111423937026612883982030
  | .R, .one, 1 => 1319010616139447712694989589
  | .R, .one, 2 => 0
  | .R, .two, 0 => 34591404161012873028431514
  | .R, .two, 1 => 4354964563090658232653206824
  | .R, .two, 2 => 8096667662377330102314358728
  | _, _, _ => 0

def outputLogFloor (s : Phase) (r : Rx) (k : ℕ) : ℚ :=
  outputLogNum s r k / 10^27

private lemma dropSilent (ts : List (ℚ × ℚ)) :
    ((ts.filter (fun t => t.1 != 0)).map Prod.fst).sum = (ts.map Prod.fst).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    by_cases h : t.1 = 0 <;> simp [h, ih]

private lemma variance (s : Phase) (r : Rx) (k : ℕ) :
    outputVar s r k = 1 + (((levels s r).drop k).map Prod.fst).sum := by
  unfold outputVar terms
  rw [dropSilent]

private theorem row_base_one_0 :
    (outputLogFloor .base .one 0 : ℝ) ≤
      Real.log (outputVar .base .one 0) - Real.log (outputVar .base .one 1) := by
  unfold outputLogFloor
  push_cast
  refine outputLogRow 0 0 0 0 ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [variance, levels, common, privateLayer, cross, other, p, q, w, z, y, e, f, l, m, logLowerSix]

private theorem row_base_one_1 :
    (outputLogFloor .base .one 1 : ℝ) ≤
      Real.log (outputVar .base .one 1) - Real.log (outputVar .base .one 2) := by
  unfold outputLogFloor
  push_cast
  refine outputLogRow 0 0 3072481147518577603862284 6144981631582288902665768 ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [variance, levels, common, privateLayer, cross, other, p, q, w, z, y, e, f, l, m, logLowerSix]

private theorem row_base_one_2 :
    (outputLogFloor .base .one 2 : ℝ) ≤
      Real.log (outputVar .base .one 2) - Real.log (outputVar .base .one 3) := by
  unfold outputLogFloor
  push_cast
  refine outputLogRow 18 43 1480599101858757174252777 13146290471493062133076856860 ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [variance, levels, common, privateLayer, cross, other, p, q, w, z, y, e, f, l, m, logLowerSix]

private theorem row_base_two_0 :
    (outputLogFloor .base .two 0 : ℝ) ≤
      Real.log (outputVar .base .two 0) - Real.log (outputVar .base .two 1) := by
  unfold outputLogFloor
  push_cast
  refine outputLogRow 0 1 4426133890626852946318634 24356512125158162814562822 ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [variance, levels, common, privateLayer, cross, other, p, q, w, z, y, e, f, l, m, logLowerSix]

private theorem row_base_two_1 :
    (outputLogFloor .base .two 1 : ℝ) ≤
      Real.log (outputVar .base .two 1) - Real.log (outputVar .base .two 2) := by
  unfold outputLogFloor
  push_cast
  refine outputLogRow 0 0 0 0 ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [variance, levels, common, privateLayer, cross, other, p, q, w, z, y, e, f, l, m, logLowerSix]

private theorem row_base_two_2 :
    (outputLogFloor .base .two 2 : ℝ) ≤
      Real.log (outputVar .base .two 2) - Real.log (outputVar .base .two 3) := by
  unfold outputLogFloor
  push_cast
  refine outputLogRow 0 0 0 0 ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [variance, levels, common, privateLayer, cross, other, p, q, w, z, y, e, f, l, m, logLowerSix]

private theorem row_E_one_0 :
    (outputLogFloor .E .one 0 : ℝ) ≤
      Real.log (outputVar .E .one 0) - Real.log (outputVar .E .one 1) := by
  unfold outputLogFloor
  push_cast
  refine outputLogRow 4 27 586968447827624569530145 3192375695741317969451959071 ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [variance, levels, common, privateLayer, cross, other, e, f, u, logLowerSix]

private theorem row_E_one_1 :
    (outputLogFloor .E .one 1 : ℝ) ≤
      Real.log (outputVar .E .one 1) - Real.log (outputVar .E .one 2) := by
  unfold outputLogFloor
  push_cast
  refine outputLogRow 0 13 4203999453392817654996931 209962473408094326209826406 ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [variance, levels, common, privateLayer, cross, other, e, f, u, logLowerSix]

private theorem row_E_one_2 :
    (outputLogFloor .E .one 2 : ℝ) ≤
      Real.log (outputVar .E .one 2) - Real.log (outputVar .E .one 3) := by
  unfold outputLogFloor
  push_cast
  refine outputLogRow 14 2 6312896791428879841957568 9747694862221877716167527737 ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [variance, levels, common, privateLayer, cross, other, e, f, u, logLowerSix]

private theorem row_E_two_0 :
    (outputLogFloor .E .two 0 : ℝ) ≤
      Real.log (outputVar .E .two 0) - Real.log (outputVar .E .two 1) := by
  unfold outputLogFloor
  push_cast
  refine outputLogRow 0 1 7686558164485326509481879 30877605639850698040337027 ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [variance, levels, common, privateLayer, cross, other, e, f, u, logLowerSix]

private theorem row_E_two_1 :
    (outputLogFloor .E .two 1 : ℝ) ≤
      Real.log (outputVar .E .two 1) - Real.log (outputVar .E .two 2) := by
  unfold outputLogFloor
  push_cast
  refine outputLogRow 4 40 858129376765653570007561 3394472442853199218735470485 ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [variance, levels, common, privateLayer, cross, other, e, f, u, logLowerSix]

private theorem row_E_two_2 :
    (outputLogFloor .E .two 2 : ℝ) ≤
      Real.log (outputVar .E .two 2) - Real.log (outputVar .E .two 3) := by
  unfold outputLogFloor
  push_cast
  refine outputLogRow 0 0 0 0 ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [variance, levels, common, privateLayer, cross, other, e, f, u, logLowerSix]

private theorem row_R_one_0 :
    (outputLogFloor .R .one 0 : ℝ) ≤
      Real.log (outputVar .R .one 0) - Real.log (outputVar .R .one 1) := by
  unfold outputLogFloor
  push_cast
  refine outputLogRow 6 16 7080559671035378245231210 4421111423937026612883982030 ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [variance, levels, common, privateLayer, cross, other, l, m, v, logLowerSix]

private theorem row_R_one_1 :
    (outputLogFloor .R .one 1 : ℝ) ≤
      Real.log (outputVar .R .one 1) - Real.log (outputVar .R .one 2) := by
  unfold outputLogFloor
  push_cast
  refine outputLogRow 1 40 2847979370434575778534364 1319010616139447712694989589 ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [variance, levels, common, privateLayer, cross, other, l, m, v, logLowerSix]

private theorem row_R_one_2 :
    (outputLogFloor .R .one 2 : ℝ) ≤
      Real.log (outputVar .R .one 2) - Real.log (outputVar .R .one 3) := by
  unfold outputLogFloor
  push_cast
  refine outputLogRow 0 0 0 0 ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [variance, levels, common, privateLayer, cross, other, l, m, v, logLowerSix]

private theorem row_R_two_0 :
    (outputLogFloor .R .two 0 : ℝ) ≤
      Real.log (outputVar .R .two 0) - Real.log (outputVar .R .two 1) := by
  unfold outputLogFloor
  push_cast
  refine outputLogRow 0 2 1791513627903907465566026 34591404161012873028431514 ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [variance, levels, common, privateLayer, cross, other, l, m, v, logLowerSix]

private theorem row_R_two_1 :
    (outputLogFloor .R .two 1 : ℝ) ≤
      Real.log (outputVar .R .two 1) - Real.log (outputVar .R .two 2) := by
  unfold outputLogFloor
  push_cast
  refine outputLogRow 6 12 5015578591720671728168022 4354964563090658232653206824 ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [variance, levels, common, privateLayer, cross, other, l, m, v, logLowerSix]

private theorem row_R_two_2 :
    (outputLogFloor .R .two 2 : ℝ) ≤
      Real.log (outputVar .R .two 2) - Real.log (outputVar .R .two 3) := by
  unfold outputLogFloor
  push_cast
  refine outputLogRow 11 30 3461526243862665085786612 8096667662377330102314358728 ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [variance, levels, common, privateLayer, cross, other, l, m, v, logLowerSix]

theorem outputLog_lower (s : Phase) (r : Rx) (k : ℕ) (hk : k < 3) :
    (outputLogFloor s r k : ℝ) ≤ Real.log (outputVar s r k) - Real.log (outputVar s r (k+1)) := by
  have h : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  cases s <;> cases r <;> rcases h with rfl | rfl | rfl
  · exact row_base_one_0
  · exact row_base_one_1
  · exact row_base_one_2
  · exact row_base_two_0
  · exact row_base_two_1
  · exact row_base_two_2
  · exact row_E_one_0
  · exact row_E_one_1
  · exact row_E_one_2
  · exact row_E_two_0
  · exact row_E_two_1
  · exact row_E_two_2
  · exact row_R_one_0
  · exact row_R_one_1
  · exact row_R_one_2
  · exact row_R_two_0
  · exact row_R_two_1
  · exact row_R_two_2

end Noiseberg.States

end OutputLogRows

section Increments

namespace Noiseberg.States

def endpoint (f : Rx → ℕ → ℚ) (s : Phase) (r : Rx) (i : ℕ) : ℚ :=
  match rowIndex s r i with
  | none => 0
  | some j => f r j

theorem entropy_rows (s : Phase) (r : Rx) (i : ℕ) :
    gaussianEntropy2 (outputPoly s r i) ∈ Set.Icc
      (endpoint Dense.outputLo s r i : ℝ) (endpoint Dense.outputHi s r i : ℝ) := by
  unfold outputPoly endpoint
  cases h : rowIndex s r i with
  | none => simp [gaussianEntropy2]
  | some j => exact Dense.outputEntropyBound r j (rowIndex_le h)

noncomputable def increment (s : Phase) (r : Rx) (i : ℕ) : ℝ :=
  (Real.log (outputVar s r i) - Real.log (outputVar s r (i+1)) -
    gaussianEntropy2 (outputPoly s r i) + gaussianEntropy2 (outputPoly s r (i+1))) / 2

noncomputable def averageIncrement (r : Rx) (i : ℕ) : ℝ :=
  ∑ s : Phase, (mass s : ℝ) * increment s r i

def incFloor (s : Phase) (r : Rx) (i : ℕ) : ℚ :=
  (outputLogFloor s r i - endpoint Dense.outputHi s r i +
    endpoint Dense.outputLo s r (i+1)) / 2

def avgFloor (r : Rx) (i : ℕ) : ℚ :=
  mass .base * incFloor .base r i + mass .E * incFloor .E r i + mass .R * incFloor .R r i

theorem avg_lower (r : Rx) (i : ℕ) (hi : i < 3) :
    (avgFloor r i : ℝ) ≤ averageIncrement r i := by
  have aux (s : Phase) : (mass s : ℝ) * (incFloor s r i : ℝ) ≤
      (mass s : ℝ) * increment s r i := by
    apply mul_le_mul_of_nonneg_left _ (mass_pos_real s).le
    unfold incFloor increment
    push_cast
    exact div_le_div_of_nonneg_right (add_le_add (sub_le_sub (outputLog_lower s r i hi)
      (entropy_rows s r i).2) (entropy_rows s r (i+1)).1) (by norm_num)
  rw [averageIncrement, sum_phase, avgFloor]
  push_cast
  exact add_le_add (add_le_add (aux .base) (aux .E)) (aux .R)

theorem certified_increments : ReceiverBounds
    (averageIncrement .one 0) (averageIncrement .one 1) (averageIncrement .one 2)
    (averageIncrement .two 0) (averageIncrement .two 1) (averageIncrement .two 2) := by
  constructor
  · have h : (36404127435019340165 / 10^21 : ℚ) ≤ avgFloor .one 0 := by decide +kernel
    exact le_trans (by simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr h) (avg_lower .one 0 (by decide))
  · have h : (12260636876075930292 / 10^21 : ℚ) ≤ avgFloor .one 1 := by decide +kernel
    exact le_trans (by simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr h) (avg_lower .one 1 (by decide))
  · have h : (6478180794313362498811 / 10^21 : ℚ) ≤ avgFloor .one 2 := by decide +kernel
    exact le_trans (by simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr h) (avg_lower .one 2 (by decide))
  · have h : (12260636876076141785 / 10^21 : ℚ) ≤ avgFloor .two 0 := by decide +kernel
    exact le_trans (by simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr h) (avg_lower .two 0 (by decide))
  · have h : (36404127435019128822 / 10^21 : ℚ) ≤ avgFloor .two 1 := by decide +kernel
    exact le_trans (by simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr h) (avg_lower .two 1 (by decide))
  · have h : (53924815539387716814 / 10^21 : ℚ) ≤ avgFloor .two 2 := by decide +kernel
    exact le_trans (by simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr h) (avg_lower .two 2 (by decide))

end Noiseberg.States

end Increments

section Packing

/-!
A single successive stage with true earlier decisions. The observation can
include arbitrary side information. The code need only supply the law of each
wrong word paired with the observation, plus a lower-tail estimate for the
transmitted score. The rival terms do not require mutual independence.
-/

open MeasureTheory ProbabilityTheory

namespace Noiseberg.Coding

variable {X Y Ω I : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω]

/-- At fixed observation y, averaging the conditional likelihood over an
independent input gives the output density. Units cancel in their ratio.
Both X and Y can be whole blocks. -/
structure Likelihood (π : Measure X) (Y : Type*) [MeasurableSpace Y] where
  conditional : Y × X → ℝ
  output : Y → ℝ
  conditional_pos : ∀ p, 0 < conditional p
  output_pos : ∀ y, 0 < output y
  conditional_meas : Measurable conditional
  output_meas : Measurable output
  integrable : ∀ y, Integrable (fun x => conditional (y, x)) π
  marginal : ∀ y, (∫ x, conditional (y, x) ∂π) = output y

namespace Likelihood

variable {π : Measure X} (L : Likelihood π Y)

noncomputable def score (p : Y × X) : ℝ :=
  Real.log (L.conditional p) - Real.log (L.output p.1)

theorem score_measurable : Measurable L.score :=
  L.conditional_meas.log.sub (L.output_meas.comp measurable_fst).log

theorem exp_score (p : Y × X) :
    Real.exp (L.score p) = L.conditional p / L.output p.1 := by
  rw [score, Real.exp_sub, Real.exp_log (L.conditional_pos p), Real.exp_log (L.output_pos _)]

/-- Pointwise in the observation, even if its distribution differs from
the one used to design the likelihood. -/
theorem conditional_mean (y : Y) :
    (∫ x, Real.exp (L.score (y, x)) ∂π) = 1 := by
  simp_rw [L.exp_score]
  rw [integral_div, L.marginal, div_self (L.output_pos y).ne']

/-- Exponential normalization and integrability under the wrong-word law. -/
theorem product_mean [IsProbabilityMeasure π] (ν : Measure Y) [IsProbabilityMeasure ν] :
    Integrable (fun p => Real.exp (L.score p)) (ν.prod π) ∧
    (∫ p, Real.exp (L.score p) ∂ν.prod π) = 1 := by
  have hint : Integrable (fun p => Real.exp (L.score p)) (ν.prod π) := by
    refine (integrable_prod_iff L.score_measurable.exp.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · refine Filter.Eventually.of_forall fun y => ?_
      simp_rw [L.exp_score]
      exact (L.integrable y).div_const _
    · simp_rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), L.conditional_mean]
      exact integrable_const _
  refine ⟨hint, ?_⟩
  rw [integral_prod _ hint]
  simp_rw [L.conditional_mean]
  simp

/-- Transport the product calculation to an arbitrary coding experiment. -/
theorem rival_mean [IsProbabilityMeasure π] (μ : Measure Ω)
    (ν : Measure Y) [IsProbabilityMeasure ν] (pair : Ω → Y × X)
    (hm : Measurable pair) (hlaw : μ.map pair = ν.prod π) :
    Integrable (fun w => Real.exp (L.score (pair w))) μ ∧
    (∫ w, Real.exp (L.score (pair w)) ∂μ) = 1 := by
  obtain ⟨hi, he⟩ := L.product_mean ν
  rw [← hlaw] at hi he
  exact ⟨hi.comp_measurable hm, (integral_map hm.aemeasurable hi.aestronglyMeasurable).symm.trans he⟩

section Additive

variable (π₀ : Measure X) [IsProbabilityMeasure π₀] (signal : X → ℝ)
  (f : ℝ → ℝ) (hs : Measurable signal) (hf : Measurable f)
  (hpos : ∀ z, 0 < f z) {B : ℝ} (hb : ∀ z, f z ≤ B)

/-- An additive observation metric with any bounded positive residual
density f and any measurable signal map, including a scaled layer.
The output likelihood is constructed by averaging over the input. -/
noncomputable def additive : Likelihood π₀ ℝ := by
  let F (u : ℝ × X) := f (u.1 - signal u.2)
  have hm : Measurable F := hf.comp (measurable_fst.sub (hs.comp measurable_snd))
  have hi (y : ℝ) : Integrable (fun x => F (y, x)) π₀ := by
    refine (integrable_const B).mono' (hm.comp measurable_prodMk_left).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (hpos _)]
      exact hb _
  refine ⟨F, fun y => ∫ x, F (y, x) ∂π₀, fun _ => hpos _, ?_, hm,
    hm.stronglyMeasurable.integral_prod_right'.measurable, hi, fun _ => rfl⟩
  intro y
  rw [integral_pos_iff_support_of_nonneg (fun _ => (hpos _).le) (hi y)]
  have he : Function.support (fun x => F (y, x)) = Set.univ :=
    Set.eq_univ_of_forall fun _ => (hpos _).ne'
  rw [show Function.support (fun x => f (y - signal x)) = Set.univ from he]
  simp

/-- The expected true score is the difference of the two expected log
densities. The same hypotheses give the square integrability needed for
the finite-block bound. Here y is the full stage observation, so its
residual is exactly y - signal x. -/
theorem additive_score_mean (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : Ω → X) (y : Ω → ℝ) (hx : Measurable x) (hy : Measurable y) :
    let A := additive π₀ signal f hs hf hpos hb
    let residual := fun w => y w - signal (x w)
    MemLp (fun z => Real.log (f z)) 2 (μ.map residual) →
    MemLp (fun z => Real.log (A.output z)) 2 (μ.map y) →
    MemLp (fun w => A.score (y w, x w)) 2 μ ∧
      (∫ w, A.score (y w, x w) ∂μ) =
        (∫ z, Real.log (f z) ∂μ.map residual) - (∫ z, Real.log (A.output z) ∂μ.map y) := by
  intro A residual h₁ h₂
  have hr : Measurable residual := hy.sub (hs.comp hx)
  have hu := h₁.comp_of_map hr.aemeasurable
  have hv := h₂.comp_of_map hy.aemeasurable
  refine ⟨hu.sub hv, ?_⟩
  rw [integral_map hr.aemeasurable h₁.aestronglyMeasurable,
    integral_map hy.aemeasurable h₂.aestronglyMeasurable]
  exact integral_sub (hu.integrable (by norm_num)) (hv.integrable (by norm_num))

end Additive

section Block

variable {T : Type*} [Fintype T] {p : T → Measure X} [∀ i, IsProbabilityMeasure (p i)]
variable (metrics : ∀ i, Likelihood (p i) Y)

/-- Combine the coordinate metrics of any finite, possibly nonstationary
schedule. The marginal of the product is proved by finite Fubini. -/
noncomputable def block : Likelihood (Measure.pi p) (T → Y) where
  conditional u := ∏ i, (metrics i).conditional (u.1 i, u.2 i)
  output y := ∏ i, (metrics i).output (y i)
  conditional_pos _ := Finset.prod_pos fun i _ => (metrics i).conditional_pos _
  output_pos _ := Finset.prod_pos fun i _ => (metrics i).output_pos _
  conditional_meas := by
    apply Finset.measurable_prod
    intro i _
    exact (metrics i).conditional_meas.comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))
  output_meas := by
    apply Finset.measurable_prod
    intro i _
    exact (metrics i).output_meas.comp (measurable_pi_apply i)
  integrable y := Integrable.fintype_prod
    (f := fun i x => (metrics i).conditional (y i, x)) (fun i => (metrics i).integrable _)
  marginal y := (integral_fintype_prod_eq_prod
    (fun i x => (metrics i).conditional (y i, x))).trans
      (Finset.prod_congr rfl fun i _ => (metrics i).marginal _)

theorem block_score (y : T → Y) (x : T → X) :
    (block metrics).score (y, x) = ∑ i, (metrics i).score (y i, x i) := by
  change Real.log (∏ i, (metrics i).conditional (y i, x i)) -
    Real.log (∏ i, (metrics i).output (y i)) = _
  rw [Real.log_prod (fun i _ => ((metrics i).conditional_pos _).ne'),
    Real.log_prod (fun i _ => ((metrics i).output_pos _).ne'), ← Finset.sum_sub_distrib]
  rfl

end Block
end Likelihood

/-- A deterministic rule for a finite acceptance table. Ties are harmless
because the analysis charges every competing candidate above threshold. -/
noncomputable def chooseAccepted (defaultMsg : I) (flags : I → Bool) : I := by
  classical
  exact if h : ∃ i, flags i = true then Classical.choose h else defaultMsg

theorem chooseAccepted_spec (defaultMsg : I) (flags : I → Bool) (h : ∃ i, flags i = true) :
    flags (chooseAccepted defaultMsg flags) = true := by
  classical
  rw [chooseAccepted, dif_pos h]
  exact Classical.choose_spec h

noncomputable def thresholdDecode (defaultMsg : I) (threshold : ℝ) (s : I → ℝ) : I :=
  chooseAccepted defaultMsg (fun i => if threshold < s i then true else false)

theorem thresholdDecode_measurable [Fintype I] [MeasurableSpace I]
    (defaultMsg : I) (threshold : ℝ) (s : Ω → I → ℝ)
    (hs : ∀ i, Measurable (fun w => s w i)) :
    Measurable (fun w => thresholdDecode defaultMsg threshold (s w)) := by
  classical
  let flags (w : Ω) (i : I) := if threshold < s w i then true else false
  have hm : Measurable flags := by
    apply measurable_pi_iff.mpr
    intro i
    exact Measurable.ite (measurableSet_lt measurable_const (hs i)) measurable_const measurable_const
  exact (measurable_of_countable (chooseAccepted defaultMsg)).comp hm

theorem thresholdDecode_failure (defaultMsg truth : I) (threshold : ℝ) (s : I → ℝ)
    (h : thresholdDecode defaultMsg threshold s ≠ truth) :
    s truth ≤ threshold ∨ ∃ k : {i : I // i ≠ truth}, threshold < s k.val := by
  by_cases ht : s truth ≤ threshold
  · exact Or.inl ht
  let flags (i : I) := if threshold < s i then true else false
  have good : ∃ i, flags i = true := ⟨truth, if_pos (lt_of_not_ge ht)⟩
  have hp := chooseAccepted_spec defaultMsg flags good
  refine Or.inr ⟨⟨chooseAccepted defaultMsg flags, h⟩, ?_⟩
  simpa [flags] using hp


/-- A one-sided tail estimate for the true word, centered at any value
above the threshold. In particular the center can be the mean score. -/
theorem trueWordTail (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Ω → ℝ)
    {threshold center : ℝ} (hg : threshold < center)
    (hi : Integrable (fun w => (center - S w) ^ 2) μ) :
    μ.real {w | S w ≤ threshold} ≤
      (∫ w, (center - S w) ^ 2 ∂μ) / (center - threshold) ^ 2 := by
  have hp := sub_pos.mpr hg
  have sub : {w | S w ≤ threshold} ⊆ {w | (center - threshold) ^ 2 ≤ (center - S w) ^ 2} :=
    fun _ hw => pow_le_pow_left₀ hp.le (sub_le_sub_left hw _) _
  refine (measureReal_mono sub).trans ?_
  rw [le_div_iff₀' (pow_pos hp _)]
  exact mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) hi _

/-- A true-word tail bound for a finite sum. Only pairwise independence of
the scores is needed. Their laws and means may differ between uses. -/
theorem sumLowerTail {T : Type*} [Fintype T] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : T → Ω → ℝ) (hS : ∀ i, MemLp (S i) 2 μ)
    (hind : Pairwise fun i j => IndepFun (S i) (S j) μ)
    {threshold : ℝ} (hg : threshold < ∑ i, ∫ w, S i w ∂μ) :
    μ.real {w | (∑ i, S i w) ≤ threshold} ≤
      (∑ i, variance (S i) μ) / ((∑ i, ∫ w, S i w ∂μ) - threshold) ^ 2 := by
  let Z : Ω → ℝ := ∑ i, S i
  have hZ : MemLp Z 2 μ := memLp_finsetSum' _ fun i _ => hS i
  have he : (∫ w, Z w ∂μ) = ∑ i, ∫ w, S i w ∂μ := by
    simp only [Z, Finset.sum_apply]
    exact integral_finsetSum _ fun i _ => (hS i).integrable (by norm_num)
  have hv : variance Z μ = ∑ i, variance (S i) μ :=
    IndepFun.variance_sum (fun i _ => hS i) (by intro i hi j hj hij; exact hind hij)
  have hi : Integrable (fun w => ((∫ v, Z v ∂μ) - Z w) ^ 2) μ :=
    ((memLp_const _).sub hZ).integrable_sq
  rw [← he] at hg
  have bound := trueWordTail μ Z hg hi
  have hv' : (∫ w, ((∫ v, Z v ∂μ) - Z w) ^ 2 ∂μ) = ∑ i, variance (S i) μ := by
    rw [← hv, variance_eq_integral hZ.aemeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => sub_sq_comm _ _)
  rw [hv', he] at bound
  simpa only [Z, Finset.sum_apply] using bound

/-- The corresponding overload estimate. Use the per-position word
energies for S and the total allowed energy for budget. -/
theorem sumOverload {T : Type*} [Fintype T] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : T → Ω → ℝ) (hS : ∀ i, MemLp (S i) 2 μ)
    (hind : Pairwise fun i j => IndepFun (S i) (S j) μ)
    {budget : ℝ} (hg : (∑ i, ∫ w, S i w ∂μ) < budget) :
    μ.real {w | budget < ∑ i, S i w} ≤
      (∑ i, variance (S i) μ) / (budget - (∑ i, ∫ w, S i w ∂μ)) ^ 2 := by
  let R (i : T) (w : Ω) := -S i w
  have hr : Pairwise fun i j => IndepFun (R i) (R j) μ :=
    fun _ _ hij => (hind hij).comp measurable_neg measurable_neg
  have he : (∑ i, ∫ w, R i w ∂μ) = -(∑ i, ∫ w, S i w ∂μ) := by
    simp only [R, integral_neg, Finset.sum_neg_distrib]
  have gap : -budget < ∑ i, ∫ w, R i w ∂μ := by rw [he]; exact neg_lt_neg hg
  have h := sumLowerTail μ R (fun i => (hS i).neg) hr gap
  have sub : {w | budget < ∑ i, S i w} ⊆ {w | (∑ i, R i w) ≤ -budget} := by
    intro w hw
    change (∑ i, -S i w) ≤ -budget
    rw [Finset.sum_neg_distrib]
    exact neg_le_neg (le_of_lt hw)
  rw [he, neg_sub_neg] at h
  exact (measureReal_mono sub).trans (by simpa only [R, variance_fun_neg] using h)

namespace Likelihood

variable {π : Measure X} (L : Likelihood π Y)

/-- The decoder uses only the book and its observation. -/
noncomputable def decode (defaultMsg : I) (threshold : ℝ) (book : I → X) (y : Y) : I :=
  thresholdDecode defaultMsg threshold (fun i => L.score (y, book i))

theorem decode_measurable [Fintype I] [MeasurableSpace I]
    (defaultMsg : I) (threshold : ℝ) (book : I → X) :
    Measurable (L.decode defaultMsg threshold book) :=
  thresholdDecode_measurable defaultMsg threshold (fun y i => L.score (y, book i))
    (fun _ => L.score_measurable.comp (measurable_id.prodMk measurable_const))

variable [IsProbabilityMeasure π] [Fintype I]
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
variable (defaultMsg truth : I) (book : Ω → I → X) (obs : Ω → Y)
variable (hobs : Measurable obs) (hbook : ∀ i, Measurable (fun w => book w i))
variable (hind : ∀ i, i ≠ truth → μ.map (fun w => (obs w, book w i)) = ν.prod π)
variable {r t : ℝ} (hc : ((Fintype.card I - 1 : ℕ) : ℝ) ≤ Real.exp r)

include hobs hbook hind hc in
/-- One step of random coding. At most exp(r) rivals and threshold r+t
give the true-word miss probability plus exp(-t), for each fixed message.
The true word and observation may be dependent. -/
theorem stageError :
    μ.real {w | L.decode defaultMsg (r + t) (book w) (obs w) ≠ truth} ≤
      μ.real {w | L.score (obs w, book w truth) ≤ r + t} + Real.exp (-t) := by
  classical
  let K := {i : I // i ≠ truth}
  let s (k : K) (w : Ω) := L.score (obs w, book w k.val)
  have size : (Fintype.card K : ℝ) ≤ Real.exp r := by
    have eq : Fintype.card K = Fintype.card I - 1 := by
      exact (Fintype.card_subtype_compl (fun i => i = truth)).trans
        (congrArg (Fintype.card I - ·) (Fintype.card_subtype_eq truth))
    rw [eq]
    exact hc
  have hm (k : K) : Integrable (fun w => Real.exp (s k w)) μ ∧
      (∫ w, Real.exp (s k w) ∂μ) = 1 :=
    L.rival_mean μ ν _ (hobs.prodMk (hbook k.val)) (hind k.val k.property)
  have hfalse := rivalBound μ s r t size (fun k => (hm k).1) (fun k => (hm k).2.le)
  have sub : {w | L.decode defaultMsg (r + t) (book w) (obs w) ≠ truth} ⊆
      {w | L.score (obs w, book w truth) ≤ r + t} ∪ {w | ∃ k : K, r + t < s k w} :=
    fun w hw => thresholdDecode_failure defaultMsg truth (r + t)
      (fun i => L.score (obs w, book w i)) hw
  exact (measureReal_mono sub).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl hfalse))

include hobs hbook hind hc in
/-- A numerical version for any bound V on the centered second moment. -/
theorem stageError_of_secondMoment {center V : ℝ} (hg : r + t < center)
    (hi : Integrable (fun w => (center - L.score (obs w, book w truth)) ^ 2) μ)
    (hV : (∫ w, (center - L.score (obs w, book w truth)) ^ 2 ∂μ) ≤ V) :
    μ.real {w | L.decode defaultMsg (r + t) (book w) (obs w) ≠ truth} ≤
      V / (center - (r + t)) ^ 2 + Real.exp (-t) := by
  apply (L.stageError μ ν defaultMsg truth book obs hobs hbook hind hc).trans
  exact add_le_add ((trueWordTail μ _ hg hi).trans (div_le_div_of_nonneg_right hV
    (sq_nonneg _))) le_rfl

end Likelihood

/-- Finite-block packing for nonidentical coordinates. The assumptions
concern the rival joint laws, second moments and pairwise independence of
the true scores. No probability of decoding failure occurs in the inputs. -/
theorem Likelihood.blockError {T : Type*} [Fintype T] [Fintype I] {p : T → Measure X}
    [∀ i, IsProbabilityMeasure (p i)] (metrics : ∀ i, Likelihood (p i) Y)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure (T → Y)) [IsProbabilityMeasure ν]
    (defaultMsg truth : I) (book : Ω → I → T → X) (obs : Ω → T → Y)
    (hobs : Measurable obs) (hbook : ∀ i, Measurable (fun w => book w i))
    (hind : ∀ i, i ≠ truth → μ.map (fun w => (obs w, book w i)) = ν.prod (Measure.pi p))
    {r t : ℝ} (hc : ((Fintype.card I - 1 : ℕ) : ℝ) ≤ Real.exp r) :
    let S := fun i w => (metrics i).score (obs w i, book w truth i)
    (∀ i, MemLp (S i) 2 μ) →
    (Pairwise fun i j => IndepFun (S i) (S j) μ) →
    r + t < (∑ i, ∫ w, S i w ∂μ) →
    μ.real {w | (Likelihood.block metrics).decode defaultMsg (r + t) (book w) (obs w) ≠ truth} ≤
      (∑ i, variance (S i) μ) / ((∑ i, ∫ w, S i w ∂μ) - (r + t)) ^ 2 + Real.exp (-t) := by
  intro S hS hpair hg
  have h := (Likelihood.block metrics).stageError (t := t) μ ν defaultMsg truth book obs
    hobs hbook hind hc
  simp_rw [Likelihood.block_score] at h
  exact h.trans (add_le_add (sumLowerTail μ S hS hpair hg) le_rfl)

end Noiseberg.Coding

end Packing

section Decoder

/-!
A fixed book determines one successive decoder per receiver. Each decoder
uses only the received word. The six tests with the correct earlier indices
are auxiliary events for the ensemble analysis, never additional inputs.
-/

open MeasureTheory

namespace Noiseberg.Coding

variable {n C D P Q M L : ℕ} {Ω : Type*}

/-- The two books at one sender. A message selects a grid point. -/
structure Layers (n C P : ℕ) where
  common : Fin C → Word n
  privateWord : Fin P → Word n

abbrev Grid (C P : ℕ) := Fin C × Fin P

noncomputable def Layers.raw (A : Layers n C P) (i : Grid C P) : Word n :=
  A.common i.1 + A.privateWord i.2

/-- At one receiver, decode its own common index, the other common index,
then its own private index. Each stage acts on its current residual. -/
structure Stages (n C D P : ℕ) where
  own : Word n → Fin C
  other : Word n → Fin D
  last : Word n → Fin P
  own_meas : Measurable own
  other_meas : Measurable other
  last_meas : Measurable last

namespace Stages

/-- Instantiate all three stages by the likelihood tests of Packing.lean.
The cross amplitude belongs inside the design of the second metric.
The book itself is passed to the test without scaling. -/
noncomputable def ofLikelihood (A : Layers n C P) (B : Layers n D Q)
    {p₁ p₂ p₃ : Measure (Word n)}
    (m₁ : Likelihood p₁ (Word n)) (m₂ : Likelihood p₂ (Word n)) (m₃ : Likelihood p₃ (Word n))
    (t₁ t₂ t₃ : ℝ) (i₀ : Fin C) (j₀ : Fin D) (k₀ : Fin P) : Stages n C D P where
  own := m₁.decode i₀ t₁ A.common
  other := m₂.decode j₀ t₂ B.common
  last := m₃.decode k₀ t₃ A.privateWord
  own_meas := m₁.decode_measurable _ _ _
  other_meas := m₂.decode_measurable _ _ _
  last_meas := m₃.decode_measurable _ _ _

variable (d : Stages n C D P) (a : ℝ) (A : Layers n C P) (B : Layers n D Q)

/-- The actual second-stage input, using the estimated first index. -/
noncomputable def afterOwn (y : Word n) : Word n := y - A.common (d.own y)

/-- The actual third-stage input, using both preceding estimates. -/
noncomputable def afterBoth (y : Word n) : Word n :=
  d.afterOwn A y - a • B.common (d.other (d.afterOwn A y))

theorem afterOwn_measurable : Measurable (d.afterOwn A) :=
  measurable_id.sub ((measurable_of_countable A.common).comp d.own_meas)

theorem afterBoth_measurable : Measurable (d.afterBoth a A B) :=
  (d.afterOwn_measurable A).sub (
    ((measurable_of_countable B.common).comp (d.other_meas.comp (d.afterOwn_measurable A))).const_smul a)

/-- Keep only this receiver's common and private estimates. -/
noncomputable def decodeGrid (y : Word n) : Grid C P :=
  (d.own y, d.last (d.afterBoth a A B y))

theorem decodeGrid_measurable : Measurable (d.decodeGrid a A B) :=
  d.own_meas.prodMk (d.last_meas.comp (d.afterBoth_measurable a A B))

variable [NeZero M] (φ : Fin M ↪ Grid C P)

/-- Recover the actual message. Any output outside the image of the
injection is assigned a fixed valid index by invFun. -/
noncomputable def decode (y : Word n) : Fin M :=
  Function.invFun φ (d.decodeGrid a A B y)

theorem decode_measurable : Measurable (d.decode a A B φ) :=
  (measurable_of_countable (Function.invFun φ)).comp (d.decodeGrid_measurable a A B)

/-- Genie tests indexed by 0,1,2. Their inputs are explicit sums of the
surviving true words and the physical noise. -/
def genie (i : Grid C P) (j : Grid D Q) (z : Word n) : Fin 3 → Prop
  | 0 => d.own (A.raw i + a • B.raw j + z) ≠ i.1
  | 1 => d.other (A.privateWord i.2 + a • B.raw j + z) ≠ j.1
  | 2 => d.last (A.privateWord i.2 + a • B.privateWord j.2 + z) ≠ i.2

/-- If all three tests with the true preceding indices pass, the actual
successive decoder is correct. The proof never conditions on past success. -/
theorem decodeGrid_correct (i : Grid C P) (j : Grid D Q) (z : Word n)
    (h : ∀ k, ¬ d.genie a A B i j z k) :
    d.decodeGrid a A B (A.raw i + a • B.raw j + z) = i := by
  have h₁ : d.own (A.raw i + a • B.raw j + z) = i.1 := not_ne_iff.mp (h 0)
  have h₂ : d.other (A.privateWord i.2 + a • B.raw j + z) = j.1 := not_ne_iff.mp (h 1)
  have h₃ : d.last (A.privateWord i.2 + a • B.privateWord j.2 + z) = i.2 :=
    not_ne_iff.mp (h 2)
  have r₁ : d.afterOwn A (A.raw i + a • B.raw j + z) =
      A.privateWord i.2 + a • B.raw j + z := by
    rw [afterOwn, h₁, Layers.raw]
    abel
  have r₂ : d.afterBoth a A B (A.raw i + a • B.raw j + z) =
      A.privateWord i.2 + a • B.privateWord j.2 + z := by
    rw [afterBoth, r₁, h₂, Layers.raw, smul_add]
    abel
  rw [decodeGrid, h₁, r₂, h₃]

theorem error_implies_genie (i : Fin M) (j : Grid D Q) (z : Word n)
    (h : d.decode a A B φ (A.raw (φ i) + a • B.raw j + z) ≠ i) :
    ∃ k, d.genie a A B (φ i) j z k := by
  by_contra! hpass
  apply h
  rw [decode, d.decodeGrid_correct a A B (φ i) j z hpass]
  exact Function.leftInverse_invFun φ.injective i

end Stages

/-- A single auxiliary event in the common book and noise experiment.
Use Prod.fst for receiver one and Prod.snd for receiver two. -/
def stageEvent (a : ℝ) (A : Ω → Layers n C P) (B : Ω → Layers n D Q)
    (d : Ω → Stages n C D P) (i : Grid C P) (j : Grid D Q)
    (noiseAt : Word n × Word n → Word n) (k : Fin 3) : Set (Ω × (Word n × Word n)) :=
  {s | (d s.1).genie a (A s.1) (B s.1) i j (noiseAt s.2) k}

variable [NeZero M] [NeZero L]

/-- Every joint raw-code error belongs to one of the six tests. Receiver
two has the opposite ordering of the two transmitters in its equation. -/
theorem joint_genie_cover (a b : ℝ) (A : Ω → Layers n C P) (B : Ω → Layers n D Q)
    (d : Ω → Stages n C D P) (e : Ω → Stages n D C Q)
    (φ : Fin M ↪ Grid C P) (ψ : Fin L ↪ Grid D Q)
    (w : Ω) (i : Fin M) (j : Fin L) (z : Word n × Word n)
    (h : z ∈ jointError a b ((A w).raw (φ i)) ((B w).raw (ψ j))
      ((d w).decode a (A w) (B w) φ) ((e w).decode b (B w) (A w) ψ) i j) :
    ∃ k : Fin 3 ⊕ Fin 3, (w, z) ∈ Sum.elim
      (stageEvent a A B d (φ i) (ψ j) Prod.fst)
      (stageEvent b B A e (ψ j) (φ i) Prod.snd) k := by
  rcases h with h | h
  · obtain ⟨k, hk⟩ := (d w).error_implies_genie a (A w) (B w) φ i (ψ j) z.1 h
    exact ⟨Sum.inl k, hk⟩
  · have h' : (e w).decode b (B w) (A w) ψ
        ((B w).raw (ψ j) + b • (A w).raw (φ i) + z.2) ≠ j := by
      rw [add_comm ((B w).raw (ψ j)) (b • (A w).raw (φ i))]
      exact h
    obtain ⟨k, hk⟩ := (e w).error_implies_genie b (B w) (A w) ψ j (φ i) z.2 h'
    exact ⟨Sum.inr k, hk⟩

/-- Turn six stage bounds and two energy bounds into a single physical
code. The result uses the exact message sets and normalization of the
operational definition. No extra shared randomness survives selection. -/
theorem selectSuccessive [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (noise : Measure (Word n × Word n)) [IsProbabilityMeasure noise]
    (a b : ℝ) {p q ε : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (A : Ω → Layers n C P) (B : Ω → Layers n D Q)
    (d : Ω → Stages n C D P) (e : Ω → Stages n D C Q)
    (φ : Fin M ↪ Grid C P) (ψ : Fin L ↪ Grid D Q)
    (budget : ∀ i j,
      μ.real {w | n * p < energy ((A w).raw (φ i))} +
      μ.real {w | n * q < energy ((B w).raw (ψ j))} +
      ((∑ k, (μ.prod noise).real (stageEvent a A B d (φ i) (ψ j) Prod.fst k)) +
       (∑ k, (μ.prod noise).real (stageEvent b B A e (ψ j) (φ i) Prod.snd k))) ≤ ε) :
    ∃ (x : Fin M → Word n) (y : Fin L → Word n)
      (d₁ : Word n → Fin M) (d₂ : Word n → Fin L),
      Measurable d₁ ∧ Measurable d₂ ∧
      (∀ i, energy (x i) ≤ n * p) ∧ (∀ j, energy (y j) ≤ n * q) ∧
      1 / ((M * L : ℕ) : ℝ) *
        (∑ i, ∑ j, noise.real (jointError a b (x i) (y j) d₁ d₂ i j)) ≤ ε := by
  refine selectClipped μ noise a b hp hq
    (fun w i => (A w).raw (φ i)) (fun w j => (B w).raw (ψ j))
    (fun w => (d w).decode a (A w) (B w) φ) (fun w => (e w).decode b (B w) (A w) ψ)
    (fun w => (d w).decode_measurable _ _ _ _) (fun w => (e w).decode_measurable _ _ _ _)
    (fun i j => Sum.elim (stageEvent a A B d (φ i) (ψ j) Prod.fst)
      (stageEvent b B A e (ψ j) (φ i) Prod.snd))
    (joint_genie_cover a b A B d e φ ψ) ?_
  intro i j
  rw [Fintype.sum_sum_type]
  exact budget i j

section Ensemble

variable [MeasurableSpace Ω]

/-- Joint measurability on books and observations, also when the book is a
function of a larger experiment with other layers and noise. -/
theorem Likelihood.decode_joint_measurable {X Y I : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace I] [Fintype I]
    {π : Measure X} (metric : Likelihood π Y) (defaultMsg : I) (threshold : ℝ)
    (book : Ω → I → X) (hm : ∀ i, Measurable (fun w => book w i)) :
    Measurable (fun u : Ω × Y => metric.decode defaultMsg threshold (book u.1) u.2) := by
  unfold Likelihood.decode
  refine thresholdDecode_measurable defaultMsg threshold
    (fun (u : Ω × Y) i => metric.score (u.2, book u.1 i)) ?_
  intro i
  have hp : Measurable (fun u : Ω × Y => (u.2, book u.1 i)) :=
    measurable_snd.prodMk ((hm i).comp measurable_fst)
  exact metric.score_measurable.comp hp

/-- Coordinate measurability suffices. No measurable space on structured
layers or on arbitrary decoder functions is needed. -/
structure MeasurableLayers (A : Ω → Layers n C P) : Prop where
  common : ∀ i, Measurable (fun w => (A w).common i)
  privateWord : ∀ i, Measurable (fun w => (A w).privateWord i)

theorem MeasurableLayers.raw {A : Ω → Layers n C P} (hA : MeasurableLayers A)
    (i : Grid C P) : Measurable (fun w => (A w).raw i) :=
  (hA.common i.1).add (hA.privateWord i.2)

structure MeasurableStages (d : Ω → Stages n C D P) : Prop where
  own : Measurable (fun u : Ω × Word n => (d u.1).own u.2)
  other : Measurable (fun u : Ω × Word n => (d u.1).other u.2)
  last : Measurable (fun u : Ω × Word n => (d u.1).last u.2)

theorem Stages.ofLikelihood_measurable {A : Ω → Layers n C P} {B : Ω → Layers n D Q}
    (hA : MeasurableLayers A) (hB : MeasurableLayers B)
    {p₁ p₂ p₃ : Measure (Word n)}
    (m₁ : Likelihood p₁ (Word n)) (m₂ : Likelihood p₂ (Word n)) (m₃ : Likelihood p₃ (Word n))
    (t₁ t₂ t₃ : ℝ) (i₀ : Fin C) (j₀ : Fin D) (k₀ : Fin P) :
    MeasurableStages (fun w => Stages.ofLikelihood (A w) (B w) m₁ m₂ m₃ t₁ t₂ t₃ i₀ j₀ k₀) :=
  ⟨m₁.decode_joint_measurable i₀ t₁ (fun w => (A w).common) hA.common,
   m₂.decode_joint_measurable j₀ t₂ (fun w => (B w).common) hB.common,
   m₃.decode_joint_measurable k₀ t₃ (fun w => (A w).privateWord) hA.privateWord⟩

theorem stageEvent_measurable (a : ℝ) {A : Ω → Layers n C P} {B : Ω → Layers n D Q}
    {d : Ω → Stages n C D P} (hA : MeasurableLayers A) (hB : MeasurableLayers B)
    (hd : MeasurableStages d) (i : Grid C P) (j : Grid D Q)
    {noiseAt : Word n × Word n → Word n} (hz : Measurable noiseAt) (k : Fin 3) :
    MeasurableSet (stageEvent a A B d i j noiseAt k) := by
  have hm (x y : Ω → Word n) (hx : Measurable x) (hy : Measurable y) :
      Measurable (fun u : Ω × (Word n × Word n) =>
        (u.1, x u.1 + a • y u.1 + noiseAt u.2)) :=
    measurable_fst.prodMk (((hx.add (hy.const_smul a)).comp measurable_fst).add
      (hz.comp measurable_snd))
  fin_cases k
  · exact (measurableSet_eq_fun
      (hd.own.comp (hm _ _ (hA.raw i) (hB.raw j))) (measurable_const (a := i.1))).compl
  · exact (measurableSet_eq_fun
      (hd.other.comp (hm _ _ (hA.privateWord i.2) (hB.raw j)))
      (measurable_const (a := j.1))).compl
  · exact (measurableSet_eq_fun
      (hd.last.comp (hm _ _ (hA.privateWord i.2) (hB.privateWord j.2)))
      (measurable_const (a := i.2))).compl

/-- A common probability allowance for two power and six decoding events
is sufficient. The bounds apply to every grid point, so arbitrary fixed
injections into the two grids are allowed. -/
theorem selectSuccessive_uniform (μ : Measure Ω) [IsProbabilityMeasure μ]
    (noise : Measure (Word n × Word n)) [IsProbabilityMeasure noise]
    (a b : ℝ) {p q ε : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (A : Ω → Layers n C P) (B : Ω → Layers n D Q)
    (d : Ω → Stages n C D P) (e : Ω → Stages n D C Q)
    (φ : Fin M ↪ Grid C P) (ψ : Fin L ↪ Grid D Q)
    (hA : ∀ i, μ.real {w | n * p < energy ((A w).raw i)} ≤ ε / 8)
    (hB : ∀ j, μ.real {w | n * q < energy ((B w).raw j)} ≤ ε / 8)
    (hd : ∀ i j k, (μ.prod noise).real (stageEvent a A B d i j Prod.fst k) ≤ ε / 8)
    (he : ∀ i j k, (μ.prod noise).real (stageEvent b B A e j i Prod.snd k) ≤ ε / 8) :
    ∃ (x : Fin M → Word n) (y : Fin L → Word n)
      (d₁ : Word n → Fin M) (d₂ : Word n → Fin L),
      Measurable d₁ ∧ Measurable d₂ ∧
      (∀ i, energy (x i) ≤ n * p) ∧ (∀ j, energy (y j) ≤ n * q) ∧
      1 / ((M * L : ℕ) : ℝ) *
        (∑ i, ∑ j, noise.real (jointError a b (x i) (y j) d₁ d₂ i j)) ≤ ε := by
  refine selectSuccessive μ noise a b hp hq A B d e φ ψ ?_
  intro i j
  refine (add_le_add (add_le_add (hA (φ i)) (hB (ψ j))) (add_le_add
    (Finset.sum_le_sum fun k _ => hd (φ i) (ψ j) k)
    (Finset.sum_le_sum fun k _ => he (φ i) (ψ j) k))).trans_eq ?_
  simp
  ring

end Ensemble
end Noiseberg.Coding

end Decoder

section WordNoise

/-! Independent standard Gaussian noise and the density used by the pinned
operational definition. The measure equality is proved on rectangles. -/

namespace Noiseberg.Coding

open MeasureTheory ProbabilityTheory OMA.S_itp_gaussian_interference_channel
open scoped ENNReal

noncomputable section

variable {n M L : ℕ}

abbrev wordNoise (n : ℕ) : Measure (Word n) :=
  Measure.pi (fun _ : Fin n => gaussianReal 0 1)

abbrev pairNoise (n : ℕ) : Measure (Word n × Word n) :=
  (wordNoise n).prod (wordNoise n)

def wordPdf (z : Word n) : ℝ := ∏ i, gaussianPdf1D 1 (z i)

def pairDensity (z : Word n × Word n) : ℝ≥0∞ :=
  ENNReal.ofReal (wordPdf z.1 * wordPdf z.2)

theorem gaussianPdf1D_one : gaussianPdf1D 1 = gaussianPDFReal 0 1 := by
  funext x
  simp [gaussianPdf1D, gaussianPDFReal, one_div]

theorem wordPdf_nonneg (z : Word n) : 0 ≤ wordPdf z := by
  unfold wordPdf
  rw [gaussianPdf1D_one]
  exact Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

theorem wordPdf_measurable : Measurable (wordPdf (n := n)) := by
  unfold wordPdf
  rw [gaussianPdf1D_one]
  exact Finset.measurable_prod _ fun i _ =>
    (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply i)

theorem pairDensity_measurable : Measurable (pairDensity (n := n)) :=
  ((wordPdf_measurable.comp measurable_fst).mul
    (wordPdf_measurable.comp measurable_snd)).ennreal_ofReal

theorem wordNoise_eq (n : ℕ) :
    wordNoise n = volume.withDensity (fun z : Word n => ENNReal.ofReal (wordPdf z)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (.univ_pi hs), volume_pi, Measure.restrict_pi_pi]
  unfold wordPdf
  rw [gaussianPdf1D_one]
  have hi : ∀ i, Integrable (gaussianPDFReal 0 1) (volume.restrict (s i)) :=
    fun _ => (integrable_gaussianPDFReal _ _).restrict
  rw [← ofReal_integral_eq_lintegral_ofReal
    (Integrable.fintype_prod (f := fun _ => gaussianPDFReal 0 1) hi)
    (ae_of_all _ fun _ => Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _),
    integral_fintype_prod_eq_prod (fun _ => gaussianPDFReal 0 1),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => integral_nonneg (gaussianPDFReal_nonneg _ _))]
  simp_rw [gaussianReal_apply_eq_integral 0 one_ne_zero]

theorem wordPdf_normalized (n : ℕ) :
    (∫⁻ z : Word n, ENNReal.ofReal (wordPdf z)) = 1 := by
  have h := measure_univ (μ := wordNoise n)
  rwa [wordNoise_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h

theorem pairNoise_eq (n : ℕ) :
    pairNoise n = volume.withDensity pairDensity := by
  unfold pairNoise
  rw [wordNoise_eq, prod_withDensity wordPdf_measurable.ennreal_ofReal
    wordPdf_measurable.ennreal_ofReal, Measure.volume_eq_prod]
  congr 1
  funext z
  exact (ENNReal.ofReal_mul (wordPdf_nonneg z.1)).symm

theorem pairDensity_normalized (n : ℕ) :
    (∫⁻ z : Word n × Word n, pairDensity z) = 1 := by
  have h := measure_univ (μ := pairNoise n)
  rwa [pairNoise_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h

theorem pairDensity_iterated_normalized (n : ℕ) :
    (∫⁻ z₁ : Word n, ∫⁻ z₂ : Word n, pairDensity (z₁, z₂)) = 1 := by
  have h := pairDensity_normalized n
  rwa [Measure.volume_eq_prod, lintegral_prod _ pairDensity_measurable.aemeasurable] at h

/-- Convert the independent two-receiver error probability directly to the
iterated integral of the operational definition. -/
theorem jointError_pairNoise (a b : ℝ) (x y : Word n)
    {d₁ : Word n → Fin M} {d₂ : Word n → Fin L}
    (h₁ : Measurable d₁) (h₂ : Measurable d₂) (i : Fin M) (j : Fin L) :
    (pairNoise n).real (jointError a b x y d₁ d₂ i j) =
    (∫⁻ z₁ : Word n, ∫⁻ z₂ : Word n,
      let g₁ := ∏ t, gaussianPdf1D 1 (z₁ t)
      let g₂ := ∏ t, gaussianPdf1D 1 (z₂ t)
      let y₁ := fun t => x t + a * y t + z₁ t
      let y₂ := fun t => b * x t + y t + z₂ t
      if d₁ y₁ ≠ i ∨ d₂ y₂ ≠ j then ENNReal.ofReal (g₁ * g₂) else 0).toReal := by
  rw [pairNoise_eq]
  exact jointError_integral pairDensity pairDensity_measurable a b x y h₁ h₂ i j

end
end Noiseberg.Coding

end WordNoise

section Asymptotic

/-! Common upper bound for the eight finite-block error events. -/
namespace Noiseberg.Coding

open MeasureTheory
noncomputable section

def layerSize (n : ℕ) (r : ℝ) : ℕ := ⌈Real.exp (n * r)⌉₊

theorem layerSize_pos (n : ℕ) (r : ℝ) : 0 < layerSize n r :=
  Nat.ceil_pos.mpr (Real.exp_pos _)

def trialBound (n : ℕ) (V : ℝ) : ℝ :=
  (n : ℝ) * V / (n * testMargin)^2 + Real.exp (-(n * testMargin))

/-- A single law on both users' books. The probability bound is uniform
over the full grids and each of the six stages. -/
def uniformTrial (n : ℕ) (a b p q δ : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ ∧
  ∃ (A : Ω → Layers n (layerSize n rateC1) (layerSize n rateP1))
    (B : Ω → Layers n (layerSize n rateC2) (layerSize n rateP2))
    (d : Ω → Stages n (layerSize n rateC1) (layerSize n rateC2) (layerSize n rateP1))
    (e : Ω → Stages n (layerSize n rateC2) (layerSize n rateC1) (layerSize n rateP2)),
    (∀ i, μ.real {w | n * p < energy ((A w).raw i)} ≤ δ) ∧
    (∀ j, μ.real {w | n * q < energy ((B w).raw j)} ≤ δ) ∧
    (∀ i j k, (μ.prod (pairNoise n)).real (stageEvent a A B d i j Prod.fst k) ≤ δ) ∧
    (∀ i j k, (μ.prod (pairNoise n)).real (stageEvent b B A e j i Prod.snd k) ≤ δ)

theorem trialBound_of_gap {n : ℕ} (hn : 0 < n) {v V gap : ℝ} (hv : 0 ≤ v)
    (hv' : v ≤ n * V) (hg : n * testMargin ≤ gap) :
    v / gap^2 + Real.exp (-(n * testMargin)) ≤ trialBound n V := by
  have ht := mul_pos (show (0 : ℝ) < n from Nat.cast_pos.mpr hn) testMargin_pos
  exact add_le_add (div_le_div₀ (hv.trans hv') hv' (sq_pos_of_pos ht) (pow_le_pow_left₀ ht.le hg 2)) le_rfl

theorem varianceBound_of_gap {n : ℕ} (hn : 0 < n) {v V gap : ℝ} (hv : 0 ≤ v)
    (hv' : v ≤ n * V) (hg : n * testMargin ≤ gap) :
    v / gap^2 ≤ trialBound n V :=
  (le_add_of_nonneg_right (Real.exp_pos _).le).trans (trialBound_of_gap hn hv hv' hg)

end
end Noiseberg.Coding

end Asymptotic

section AsymptoticAchievable

/-!
Pass from one common random-book experiment at each sufficiently large
blocklength to the pinned operational statement. The two complete decoding
grids may contain unused points. The pinned message sets embed in those grids.
-/

namespace Noiseberg.Coding

open Filter Topology MeasureTheory
open OMA.S_itp_gaussian_interference_channel

noncomputable section

/-- Linear variance and a linear gap give a term of order 1/n. The rival
term decays exponentially. The constant V is fixed across blocklengths. -/
theorem trialBound_tendsto (V : ℝ) :
    Tendsto (fun n => trialBound n V) atTop (𝓝 0) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hv : Tendsto (fun n : ℕ => V / testMargin^2 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn
  have he : Tendsto (fun n : ℕ => Real.exp (-(n * testMargin))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (hn.atTop_mul_const testMargin_pos)
  have h := hv.add he
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn'
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn'
  have ht := testMargin_pos
  unfold trialBound
  congr 1
  field_simp

theorem trialBound_eventually (V : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, trialBound n V ≤ ε / 8 :=
  (trialBound_tendsto V).eventually (Iic_mem_nhds (by positivity : 0 < ε / 8))

/-- The pinned definition takes the floor in bits after combining the two
rates of a sender. Each individual layer uses a ceiling in nats. -/
def messageCount (n : ℕ) (c p : ℝ) : ℕ :=
  Nat.max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * ((c + p) / Real.log 2))⌋₊

instance messageCount_neZero (n : ℕ) (c p : ℝ) : NeZero (messageCount n c p) :=
  ⟨(show 0 < messageCount n c p from Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)).ne'⟩

theorem messageGrid (n : ℕ) (c p : ℝ) :
    Nonempty (Fin (messageCount n c p) ↪ Grid (layerSize n c) (layerSize n p)) :=
  gridEmbedding n c p

/-- One deterministic code obtained from the two power bounds and the six
stage bounds. The choice of injections precedes the choice of a good book. -/
theorem selected_of_trial {n : ℕ} {a b p q δ ε : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ht : uniformTrial n a b p q δ) (hδ : δ ≤ ε / 8) :
    let M := messageCount n rateC1 rateP1
    let L := messageCount n rateC2 rateP2
    ∃ (x : Fin M → Word n) (y : Fin L → Word n)
      (d₁ : Word n → Fin M) (d₂ : Word n → Fin L),
      Measurable d₁ ∧ Measurable d₂ ∧
      (∀ i, energy (x i) ≤ n * p) ∧ (∀ j, energy (y j) ≤ n * q) ∧
      1 / ((M * L : ℕ) : ℝ) *
        (∑ i, ∑ j, (pairNoise n).real (jointError a b (x i) (y j) d₁ d₂ i j)) ≤ ε := by
  obtain ⟨φ⟩ := messageGrid n rateC1 rateP1
  obtain ⟨ψ⟩ := messageGrid n rateC2 rateP2
  obtain ⟨Ω, mΩ, μ, hμ, A, B, d, e, hA, hB, hd, he⟩ := ht
  exact selectSuccessive_uniform μ (pairNoise n) a b hp hq A B d e φ ψ
    (fun i => (hA i).trans hδ) (fun j => (hB j).trans hδ)
    (fun i j k => (hd i j k).trans hδ) (fun i j k => (he i j k).trans hδ)

/-- The premises concern finite-block ensemble probabilities. This theorem
supplies all operational quantifiers, per-word power after clipping, and the
iterated Gaussian integral for average joint error. -/
theorem achievable_of_trials {a b p q V : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : ∀ᶠ n in atTop, uniformTrial n a b p q (trialBound n V)) :
    InGaussianICAchievable a b p q ((rateC1 + rateP1) / Real.log 2)
      ((rateC2 + rateP2) / Real.log 2) := by
  obtain ⟨hc₁, hc₂, hp₁, hp₂⟩ := rates_pos
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  refine ⟨div_nonneg (add_pos hc₁ hp₁).le hlog.le,
    div_nonneg (add_pos hc₂ hp₂).le hlog.le, ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.and (trialBound_eventually V hε))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨ht, hδ⟩ := hN n hn
  obtain ⟨x, y, d₁, d₂, hd₁, hd₂, hx, hy, herr⟩ := selected_of_trial hp hq ht hδ
  refine ⟨x, y, d₁, d₂, hd₁, hd₂, hx, hy, ?_⟩
  have heq (i : Fin (messageCount n rateC1 rateP1)) (j : Fin (messageCount n rateC2 rateP2)) :=
    jointError_pairNoise a b (x i) (y j) hd₁ hd₂ i j
  simp_rw [heq] at herr
  exact herr

end
end Noiseberg.Coding

end AsymptoticAchievable

section Margins

namespace Noiseberg.Coding
open Noiseberg.States Filter
noncomputable section

def targetRate (r : Rx) (k : Fin 3) : ℝ :=
  match r, k with
  | .one, 0 => rateC1
  | .one, 1 => rateC2
  | .one, _ => rateP1
  | .two, 0 => rateC2
  | .two, 1 => rateC1
  | .two, _ => rateP2

def scoreMean (r : Rx) (k : Fin 3) (s : Option Phase) : ℝ :=
  phaseValue (fun t => increment t r k.val) s

def HasMargins (n : ℕ) : Prop :=
  0 < n ∧ ∀ (r : Rx) (k : Fin 3),
    (n : ℝ) * (targetRate r k + testMargin) + n * testMargin <
      ∑ i : Fin n, scoreMean r k (phaseAt i)

theorem eventually_margins : ∀ᶠ n in atTop, HasMargins n := by
  filter_upwards [schedule_eventually certified_increments] with n H
  refine ⟨H.1, fun r k => scheduled_score_gap (g := fun s => increment s r k.val) H.1 ?_⟩
  have hs := H.2.1
  cases r <;> fin_cases k
  · exact hs.own1
  · exact hs.other1
  · exact hs.private1
  · exact hs.own2
  · exact hs.other2
  · exact hs.private2

end
end Noiseberg.Coding

end Margins

section Idle

namespace Noiseberg.Coding
open MeasureTheory Noiseberg.States
noncomputable section

/-- At an idle position the joint and product likelihoods coincide. -/
def idleMetric (π : Measure ℝ) [IsProbabilityMeasure π] : Likelihood π ℝ where
  conditional := fun _ => 1
  output := fun _ => 1
  conditional_pos := fun _ => one_pos
  output_pos := fun _ => one_pos
  conditional_meas := measurable_const
  output_meas := measurable_const
  integrable := fun _ => integrable_const _
  marginal := fun _ => by simp

theorem idle_statistics {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (π : Measure ℝ) [IsProbabilityMeasure π] (y x : Ω → ℝ) (r : Rx) (k : Fin 3) :
    MemLp (fun w => (idleMetric π).score (y w, x w)) 2 μ ∧
    (∫ w, (idleMetric π).score (y w, x w) ∂μ) = scoreMean r k none := by
  simp [Likelihood.score, idleMetric, scoreMean, phaseValue]

end
end Noiseberg.Coding

end Idle

section LogDensity

/-! Log likelihoods for a scaled Gaussian with a polynomial density ratio.
The integrals first use the standard Gaussian as reference measure. -/

namespace Noiseberg

open MeasureTheory ProbabilityTheory Polynomial
noncomputable section

/-- Density at x when the standardized observation z = x / σ has density
ratio 1 + p(z²) relative to a standard Gaussian. -/
def scaledPolyPDF (p : Polynomial ℝ) (σ x : ℝ) : ℝ :=
  gaussianPDFReal 0 1 (x / σ) * (1 + p.eval ((x / σ) ^ 2)) / σ

private theorem measurable_ratio (p : Polynomial ℝ) :
    Measurable (fun z : ℝ => 1 + p.eval (z ^ 2)) :=
  measurable_const.add (p.continuous.measurable.comp (measurable_id.pow_const 2))

theorem measurable_scaledPolyPDF (p : Polynomial ℝ) (σ : ℝ) :
    Measurable (scaledPolyPDF p σ) :=
  (((measurable_gaussianPDFReal 0 1).mul (measurable_ratio p)).comp
    (measurable_id.div_const σ)).div_const σ

variable (p : Polynomial ℝ) {σ m : ℝ} (hσ : 0 < σ) (hm : 0 < m)
  (hf : ∀ z : ℝ, m ≤ 1 + p.eval (z ^ 2))

include hσ hm hf

theorem scaledPolyPDF_pos (x : ℝ) : 0 < scaledPolyPDF p σ x :=
  div_pos (mul_pos (gaussianPDFReal_pos _ _ _ one_ne_zero) (hm.trans_le (hf _))) hσ

omit hm hf in
/-- Uniform envelope for averaging a residual density over any independent
input law. Each monomial is bounded using a single term of the exponential series. -/
theorem bounded_scaledPolyPDF : ∃ B : ℝ, ∀ x, scaledPolyPDF p σ x ≤ B := by
  let q := 1 + p
  let M := ∑ i ∈ Finset.range (q.natDegree + 1), |q.coeff i| * (2 ^ i * (i.factorial : ℝ))
  have hb (t : ℝ) (ht : 0 ≤ t) : q.eval t * Real.exp (-t / 2) ≤ M := by
    rw [eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi : t ^ i * Real.exp (-t / 2) ≤ 2 ^ i * (i.factorial : ℝ) := by
      rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      have hx := (div_le_iff₀ (by positivity : 0 < (i.factorial : ℝ))).mp
        (Real.pow_div_factorial_le_exp (t / 2) (by positivity) i)
      calc
        t ^ i = 2 ^ i * (t / 2) ^ i := by rw [← mul_pow, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
        _ ≤ 2 ^ i * (Real.exp (t / 2) * (i.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hx (by positivity)
        _ = _ := by ring
    rw [mul_assoc]
    exact mul_le_mul (le_abs_self _) hi (by positivity) (abs_nonneg _)
  refine ⟨(Real.sqrt (2 * Real.pi))⁻¹ * M / σ, fun x => ?_⟩
  apply div_le_div_of_nonneg_right _ hσ.le
  rw [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, mul_one, mul_assoc,
    mul_comm (Real.exp _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := hb ((x / σ) ^ 2) (sq_nonneg _)
  simpa only [q, eval_add, eval_one] using h

theorem log_scaledPolyPDF_mul (z : ℝ) :
    Real.log (scaledPolyPDF p σ (σ * z)) =
      Real.log (1 + p.eval (z ^ 2)) - (Real.log (σ ^ 2) + Real.log (2 * Real.pi) + z ^ 2) / 2 := by
  have hw := hm.trans_le (hf z)
  have hg := gaussianPDFReal_pos 0 1 z one_ne_zero
  rw [scaledPolyPDF, mul_div_cancel_left₀ z hσ.ne', Real.log_div (mul_pos hg hw).ne' hσ.ne',
    Real.log_mul hg.ne' hw.ne', gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, mul_one,
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_inv,
    Real.log_sqrt (by positivity), Real.log_pow, Nat.cast_ofNat]
  ring

/-- A fixed positive floor controls the negative log ratio. The positive
log ratio grows at most as fast as the ratio itself. Both bounds are
polynomial in the squared observation, so every integer moment exists. -/
theorem weighted_log_scaledPolyPDF_pow_integrable (k : ℕ) :
    Integrable (fun z => (1 + p.eval (z ^ 2)) * Real.log (scaledPolyPDF p σ (σ * z)) ^ k)
      (gaussianReal 0 1) := by
  let c := Real.log (σ ^ 2) + Real.log (2 * Real.pi)
  let B : Polynomial ℝ := C (|Real.log m| + |c|) + (1 + p) + X
  have hb (z : ℝ) : |Real.log (scaledPolyPDF p σ (σ * z))| ≤ B.eval (z ^ 2) := by
    have hw := hm.trans_le (hf z)
    rw [log_scaledPolyPDF_mul p hσ hm hf z]
    simp only [B, eval_add, eval_C, eval_one, eval_X]
    change |Real.log (1 + p.eval (z ^ 2)) - (c + z ^ 2) / 2| ≤ _
    apply abs_le.mpr
    constructor
    · linarith only [Real.log_le_log hm (hf z), neg_le_abs (Real.log m), le_abs_self c,
        abs_nonneg c, hw, sq_nonneg z]
    · linarith only [Real.log_le_self hw.le, neg_le_abs c, abs_nonneg c,
        abs_nonneg (Real.log m), sq_nonneg z]
  refine (gaussian_integrable_eval_sq ((1 + p) * B ^ k)).mono' ?_ (ae_of_all _ fun z => ?_)
  · exact ((measurable_ratio p).mul (((measurable_scaledPolyPDF p σ).comp
      (measurable_const_mul σ)).log.pow_const k)).aestronglyMeasurable
  · have hw := (hm.trans_le (hf z)).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw, abs_pow, eval_mul, eval_add, eval_one,
      eval_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hb z) k) hw

theorem weighted_log_scaledPolyPDF_integrable :
    Integrable (fun z => (1 + p.eval (z ^ 2)) * Real.log (scaledPolyPDF p σ (σ * z)))
      (gaussianReal 0 1) := by
  simpa only [pow_one] using weighted_log_scaledPolyPDF_pow_integrable p hσ hm hf 1

theorem weighted_log_scaledPolyPDF_sq_integrable :
    Integrable (fun z => (1 + p.eval (z ^ 2)) * Real.log (scaledPolyPDF p σ (σ * z)) ^ 2)
      (gaussianReal 0 1) :=
  weighted_log_scaledPolyPDF_pow_integrable p hσ hm hf 2

/-- The expected log density is minus differential entropy in nats. The
correction gaussianEntropy2 is twice the divergence from the matching Gaussian. -/
theorem integral_weighted_log_scaledPolyPDF
    (h₀ : (∫ z, (1 + p.eval (z ^ 2)) ∂gaussianReal 0 1) = 1)
    (h₂ : (∫ z, (1 + p.eval (z ^ 2)) * z ^ 2 ∂gaussianReal 0 1) = 1) :
    (∫ z, (1 + p.eval (z ^ 2)) * Real.log (scaledPolyPDF p σ (σ * z)) ∂gaussianReal 0 1) =
      (gaussianEntropy2 p - Real.log (σ ^ 2) - Real.log (2 * Real.pi) - 1) / 2 := by
  let c := Real.log (σ ^ 2) + Real.log (2 * Real.pi)
  have he := gaussian_entropy_integrable p (lt_min hm zero_lt_one) (min_le_right _ _)
    (fun z => (min_le_left _ _).trans (hf z))
  have hi := ((integrable_const (1 : ℝ)).fun_add (gaussian_integrable_eval_sq p)).mul_const c
  have hj : Integrable (fun z => (1 + p.eval (z ^ 2)) * z ^ 2) (gaussianReal 0 1) := by
    convert gaussian_integrable_eval_sq ((1 + p) * X) using 1
    funext z
    rw [eval_mul, eval_add, eval_one, eval_X]
  calc
    _ = ∫ z, (2 * (1 + p.eval (z ^ 2)) * Real.log (1 + p.eval (z ^ 2)) -
          (1 + p.eval (z ^ 2)) * c - (1 + p.eval (z ^ 2)) * z ^ 2) / 2 ∂gaussianReal 0 1 := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only
      rw [log_scaledPolyPDF_mul p hσ hm hf]
      unfold c
      ring
    _ = _ := by
      rw [integral_div, integral_sub (he.sub' hi) hj, integral_sub he hi, integral_mul_const, h₀, h₂]
      unfold gaussianEntropy2 c
      ring

/-- The weighted standard Gaussian, pushed forward by z ↦ σ z. -/
def scaledPolyLaw (p : Polynomial ℝ) (σ : ℝ) : Measure ℝ :=
  ((gaussianReal 0 1).withDensity (fun z => ENNReal.ofReal (1 + p.eval (z ^ 2)))).map
    (fun z => σ * z)

omit hm hf in
/-- The logarithm used above is the logarithm of the Lebesgue density
of the scaled law. The factor 1 / σ comes from the change of variables. -/
theorem scaledPolyLaw_eq_withDensity :
    scaledPolyLaw p σ = volume.withDensity (fun x => ENNReal.ofReal (scaledPolyPDF p σ x)) := by
  let r (x : ℝ) := ENNReal.ofReal (1 + p.eval ((x / σ) ^ 2))
  have hr : Measurable r := (measurable_ratio p).ennreal_ofReal.comp (measurable_id.div_const σ)
  have he : scaledPolyLaw p σ = ((gaussianReal 0 1).map (fun z => σ * z)).withDensity r := by
    ext s hs
    rw [scaledPolyLaw, Measure.map_apply (measurable_const_mul σ) hs,
      withDensity_apply _ ((measurable_const_mul σ) hs), withDensity_apply _ hs,
      setLIntegral_map hs hr (measurable_const_mul σ)]
    simp only [r, mul_div_cancel_left₀ _ hσ.ne']
  have hv : NNReal.mk (σ ^ 2) (sq_nonneg _) * 1 ≠ 0 := by
    rw [ne_eq, ← NNReal.coe_inj]
    simp [hσ.ne']
  rw [he, gaussianReal_map_const_mul, gaussianReal_of_var_ne_zero _ hv,
    ← withDensity_mul volume (measurable_gaussianPDF _ _) hr]
  congr 1
  funext x
  unfold r
  rw [Pi.mul_apply, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    scaledPolyPDF, div_eq_inv_mul x, gaussianPDFReal_inv_mul hσ.ne', abs_of_pos hσ]
  congr 1
  field_simp

omit hσ in
theorem integral_scaledPolyLaw (σ : ℝ) (f : ℝ → ℝ) (hfm : Measurable f) :
    (∫ x, f x ∂scaledPolyLaw p σ) =
      ∫ z, (1 + p.eval (z ^ 2)) * f (σ * z) ∂gaussianReal 0 1 := by
  rw [scaledPolyLaw, integral_map (measurable_const_mul σ).aemeasurable hfm.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (measurable_ratio p).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hm.trans_le (hf _)).le, smul_eq_mul]

omit hσ in
theorem scaledPolyLaw_probability (σ : ℝ)
    (h₀ : (∫ z, (1 + p.eval (z ^ 2)) ∂gaussianReal 0 1) = 1) :
    IsProbabilityMeasure (scaledPolyLaw p σ) := by
  apply isProbabilityMeasure_iff_real.mpr
  simpa only [integral_const, smul_eq_mul, mul_one, h₀] using
    integral_scaledPolyLaw p hm hf σ (fun _ => 1) measurable_const

omit hσ hm hf in
/-- The two moment assumptions reduce to finite coefficient sums. -/
theorem weighted_gaussian_moments (h₀ : gaussianPolyMoment p 1 = 0)
    (h₂ : gaussianPolyMoment (p * X) 1 = 0) :
    (∫ z, (1 + p.eval (z ^ 2)) ∂gaussianReal 0 1) = 1 ∧
    (∫ z, (1 + p.eval (z ^ 2)) * z ^ 2 ∂gaussianReal 0 1) = 1 := by
  rw [gaussianPolyMoment_eq_integral] at h₀ h₂
  simp only [pow_one] at h₀ h₂
  constructor
  · rw [integral_add (integrable_const _) (gaussian_integrable_eval_sq p), h₀]
    simp
  · have hs : (∫ z, z ^ 2 ∂gaussianReal 0 1) = 1 := by
      simpa using gaussian_moment_step 0
    have e (z : ℝ) : (1 + p.eval (z ^ 2)) * z ^ 2 = z ^ 2 + (p * X).eval (z ^ 2) := by
      rw [eval_mul, eval_X, add_mul, one_mul]
    simp_rw [e]
    rw [integral_add (gaussian_integrable_pow 2) (gaussian_integrable_eval_sq (p * X)), hs, h₂,
      add_zero]

theorem memLp_log_scaledPolyPDF :
    MemLp (fun x => Real.log (scaledPolyPDF p σ x)) 2 (scaledPolyLaw p σ) := by
  have h := (measurable_scaledPolyPDF p σ).log
  rw [scaledPolyLaw, memLp_map_measure_iff h.aestronglyMeasurable
      (measurable_const_mul σ).aemeasurable,
    memLp_two_iff_integrable_sq (h.comp (measurable_const_mul σ)).aestronglyMeasurable,
    integrable_withDensity_iff_integrable_smul' (measurable_ratio p).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hm.trans_le (hf _)).le, smul_eq_mul, Function.comp_apply]
  exact weighted_log_scaledPolyPDF_sq_integrable p hσ hm hf

theorem integral_log_scaledPolyPDF
    (h₀ : (∫ z, (1 + p.eval (z ^ 2)) ∂gaussianReal 0 1) = 1)
    (h₂ : (∫ z, (1 + p.eval (z ^ 2)) * z ^ 2 ∂gaussianReal 0 1) = 1) :
    (∫ x, Real.log (scaledPolyPDF p σ x) ∂scaledPolyLaw p σ) =
      (gaussianEntropy2 p - Real.log (σ ^ 2) - Real.log (2 * Real.pi) - 1) / 2 := by
  rw [integral_scaledPolyLaw p hm hf σ _ (measurable_scaledPolyPDF p σ).log]
  exact integral_weighted_log_scaledPolyPDF p hσ hm hf h₀ h₂

end
end Noiseberg

end LogDensity

section ChannelLawDef

namespace Noiseberg.States

/-- Law in physical units, before the next layer is removed. -/
noncomputable def scaledOutputLaw (s : Phase) (r : Rx) (k : ℕ) : MeasureTheory.Measure ℝ :=
  scaledPolyLaw (outputPoly s r k) (Real.sqrt (outputVar s r k : ℝ))

end Noiseberg.States

end ChannelLawDef

section OutputStats

/-! Normalization, second moment and strict positivity for every standardized output. -/
namespace Noiseberg.States

open MeasureTheory ProbabilityTheory

variable (s : Phase) (r : Rx) (i : ℕ)

theorem outputPoly_mass :
    (∫ x, 1 + (outputPoly s r i).eval (x ^ 2) ∂gaussianReal 0 1) = 1 := by
  unfold outputPoly
  cases h : rowIndex s r i with
  | none => simp
  | some j => exact Dense.outputMass r j (rowIndex_le h)

theorem outputPoly_second :
    (∫ x, (1 + (outputPoly s r i).eval (x ^ 2)) * x ^ 2 ∂gaussianReal 0 1) = 1 := by
  unfold outputPoly
  cases h : rowIndex s r i with
  | none => simpa using gaussian_even_moment 1
  | some j => exact Dense.outputSecondMoment r j (rowIndex_le h)

theorem outputPoly_floor :
    ∃ m : ℝ, 0 < m ∧ ∀ z : ℝ, m ≤ 1 + (outputPoly s r i).eval (z ^ 2) := by
  unfold outputPoly
  cases h : rowIndex s r i with
  | none => exact ⟨1, zero_lt_one, by simp⟩
  | some j =>
    have hj := rowIndex_le h
    exact ⟨_, Dense.outputFloorPos r j hj, Dense.outputFloor r j hj⟩

/-- Raw standardized density. Scaling by σ gives scaledPolyLaw definitionally. -/
noncomputable def outputLaw : Measure ℝ :=
  (gaussianReal 0 1).withDensity (fun z => ENNReal.ofReal (1 + (outputPoly s r i).eval (z ^ 2)))

theorem outputLaw_eq_scaledPolyLaw : outputLaw s r i = scaledPolyLaw (outputPoly s r i) 1 := by
  simp [outputLaw, scaledPolyLaw]

theorem outputLaw_probability : IsProbabilityMeasure (outputLaw s r i) := by
  obtain ⟨_, hm, hf⟩ := outputPoly_floor s r i
  rw [outputLaw_eq_scaledPolyLaw]
  exact scaledPolyLaw_probability _ hm hf 1 (outputPoly_mass s r i)

theorem integral_outputLaw (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ x, f x ∂outputLaw s r i) =
      ∫ x, (1 + (outputPoly s r i).eval (x ^ 2)) * f x ∂gaussianReal 0 1 := by
  obtain ⟨_, hm, hfloor⟩ := outputPoly_floor s r i
  rw [outputLaw_eq_scaledPolyLaw, integral_scaledPolyLaw _ hm hfloor 1 f hf]
  simp only [one_mul]

end Noiseberg.States

end OutputStats

section StageDensityDefs

/-! The density and scalar likelihood used at each stage of the receiver. -/
namespace Noiseberg.States

open MeasureTheory ProbabilityTheory Coding
noncomputable section

variable (s : Phase) (r : Rx) (i : ℕ)

def stagePDF : ℝ → ℝ :=
  scaledPolyPDF (outputPoly s r i) (Real.sqrt (outputVar s r i : ℝ))

private theorem scale_pos : 0 < Real.sqrt (outputVar s r i : ℝ) :=
  Real.sqrt_pos.mpr (outputVar_pos_real s r i)

theorem measurable_stagePDF : Measurable (stagePDF s r i) := measurable_scaledPolyPDF _ _

theorem stagePDF_pos (x : ℝ) : 0 < stagePDF s r i x := by
  obtain ⟨_, hm, hf⟩ := outputPoly_floor s r i
  exact scaledPolyPDF_pos _ (scale_pos s r i) hm hf x

theorem bounded_stagePDF : ∃ B, ∀ x, stagePDF s r i x ≤ B :=
  bounded_scaledPolyPDF _ (scale_pos s r i)

theorem scaledOutputLaw_density :
    scaledOutputLaw s r i = volume.withDensity (fun x => ENNReal.ofReal (stagePDF s r i x)) :=
  scaledPolyLaw_eq_withDensity _ (scale_pos s r i)

theorem memLp_log_stagePDF :
    MemLp (fun x => Real.log (stagePDF s r i x)) 2 (scaledOutputLaw s r i) := by
  obtain ⟨_, hm, hf⟩ := outputPoly_floor s r i
  exact memLp_log_scaledPolyPDF _ (scale_pos s r i) hm hf

theorem integral_log_stagePDF :
    (∫ x, Real.log (stagePDF s r i x) ∂scaledOutputLaw s r i) =
      (gaussianEntropy2 (outputPoly s r i) - Real.log (outputVar s r i : ℝ) -
        Real.log (2 * Real.pi) - 1) / 2 := by
  obtain ⟨_, hm, hf⟩ := outputPoly_floor s r i
  have he := integral_log_scaledPolyPDF _ (scale_pos s r i) hm hf
    (outputPoly_mass s r i) (outputPoly_second s r i)
  rw [Real.sq_sqrt (outputVar_pos_real s r i).le] at he
  exact he

/-- Average the next residual density over the input. This makes the
wrong-word likelihood ratio integrate to one for every observation. -/
def stageMetric (π : Measure ℝ) [IsProbabilityMeasure π] (signal : ℝ → ℝ)
    (hs : Measurable signal) : Likelihood π ℝ :=
  Likelihood.additive π signal (stagePDF s r (i+1)) hs (measurable_stagePDF s r (i+1))
    (stagePDF_pos s r (i+1)) (bounded_stagePDF s r (i+1)).choose_spec

end
end Noiseberg.States

end StageDensityDefs

section StageDensityMarginal

/-! Marginalizing the translated residual density over the input. -/
namespace Noiseberg.Coding.Likelihood

open MeasureTheory ProbabilityTheory

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {x : Ω → X} {y : Ω → ℝ} {signal : X → ℝ} {f g : ℝ → ℝ}

/-- The output measure is the average of translated residual laws. This
works even if the input distribution has atoms or the signal is zero. -/
theorem additive_output_law (A : Likelihood π ℝ) (hs : Measurable signal)
    (hc : ∀ t u, A.conditional (t, u) = f (t - signal u))
    (hx : Measurable x) (hy : Measurable y) (hxlaw : HasLaw x π μ)
    (hrlaw : HasLaw (fun w => y w - signal (x w))
      (volume.withDensity (fun z => ENNReal.ofReal (f z))) μ)
    (hi : IndepFun x (fun w => y w - signal (x w)) μ) :
    μ.map y = volume.withDensity (fun t => ENNReal.ofReal (A.output t)) := by
  let R (w : Ω) := y w - signal (x w)
  let T (u : X × ℝ) := u.2 + signal u.1
  have hr : Measurable R := hy.sub (hs.comp hx)
  have ht : Measurable T := measurable_snd.add (hs.comp measurable_fst)
  have hmap : μ.map y = (π.prod (μ.map R)).map T := by
    rw [← hxlaw.map_eq, ← hi.map_prod_eq_prod_map_map hx.aemeasurable hr.aemeasurable,
      Measure.map_map ht (hx.prodMk hr)]
    simp only [Function.comp_def, T, R, sub_add_cancel]
  ext s h
  have hshift (u : X) : μ.map R (Prod.mk u ⁻¹' (T ⁻¹' s)) =
      ∫⁻ t in s, ENNReal.ofReal (A.conditional (t, u)) := by
    have htr : Measurable (fun z : ℝ => z + signal u) := measurable_id.add_const _
    change μ.map (fun w => y w - signal (x w)) ((fun z => z + signal u) ⁻¹' s) = _
    rw [hrlaw.map_eq, withDensity_apply _ (htr h)]
    have he := setLIntegral_map (μ := volume) h
      (A.conditional_meas.comp (measurable_id.prodMk (measurable_const (a := u)))).ennreal_ofReal htr
    rw [map_add_right_eq_self] at he
    simpa only [Function.comp_apply, id_eq, hc, add_sub_cancel_right] using he.symm
  have hout (t : ℝ) : ENNReal.ofReal (A.output t) =
      ∫⁻ u, ENNReal.ofReal (A.conditional (t, u)) ∂π := by
    rw [← A.marginal, ofReal_integral_eq_lintegral_ofReal (A.integrable t)
      (ae_of_all _ fun u => (A.conditional_pos (t, u)).le)]
  rw [hmap, Measure.map_apply ht h, Measure.prod_apply (ht h), withDensity_apply _ h]
  simp_rw [hshift, hout]
  exact lintegral_lintegral_swap (A.conditional_meas.ennreal_ofReal.comp
    (measurable_snd.prodMk measurable_fst)).aemeasurable

/-- Density uniqueness is needed only almost everywhere under the true
output law. The metric still uses the input average at every observation. -/
theorem additive_output_log_ae (A : Likelihood π ℝ) (hs : Measurable signal)
    (hc : ∀ t u, A.conditional (t, u) = f (t - signal u))
    (hx : Measurable x) (hy : Measurable y) (hxlaw : HasLaw x π μ)
    (hrlaw : HasLaw (fun w => y w - signal (x w))
      (volume.withDensity (fun z => ENNReal.ofReal (f z))) μ)
    (hi : IndepFun x (fun w => y w - signal (x w)) μ)
    (hg : Measurable g) (hgpos : ∀ t, 0 < g t)
    (hylaw : HasLaw y (volume.withDensity (fun t => ENNReal.ofReal (g t))) μ) :
    (fun t => Real.log (A.output t)) =ᵐ[μ.map y] (fun t => Real.log (g t)) := by
  have he := (withDensity_eq_iff_of_sigmaFinite A.output_meas.ennreal_ofReal.aemeasurable
    hg.ennreal_ofReal.aemeasurable).mp
    ((A.additive_output_law hs hc hx hy hxlaw hrlaw hi).symm.trans hylaw.map_eq)
  rw [hylaw.map_eq]
  filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le he] with t ht
  exact congrArg Real.log ((ENNReal.ofReal_eq_ofReal_iff (A.output_pos t).le (hgpos t).le).mp ht)

end Noiseberg.Coding.Likelihood

end StageDensityMarginal

section StageDensity

/-! The true scalar likelihood scores have the certified means in ordinary
nats and finite second moments under the actual output laws. -/
namespace Noiseberg.States

open MeasureTheory ProbabilityTheory Coding

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {x y : Ω → ℝ}

/-- The residual is what remains after removing the true input. Its
independence from that input identifies the output density used for scoring.
This applies to both signs of a cross gain and to silent inputs. -/
theorem stageMetric_score_mean (s : Phase) (r : Rx) (i : ℕ)
    (π : Measure ℝ) [IsProbabilityMeasure π] (signal : ℝ → ℝ) (hs : Measurable signal)
    (hx : Measurable x) (hy : Measurable y) (hxlaw : HasLaw x π μ)
    (hylaw : HasLaw y (scaledOutputLaw s r i) μ)
    (hrlaw : HasLaw (fun w => y w - signal (x w)) (scaledOutputLaw s r (i+1)) μ)
    (hi : IndepFun x (fun w => y w - signal (x w)) μ) :
    MemLp (fun w => (stageMetric s r i π signal hs).score (y w, x w)) 2 μ ∧
      (∫ w, (stageMetric s r i π signal hs).score (y w, x w) ∂μ) = increment s r i := by
  let A := stageMetric s r i π signal hs
  have he : (fun t => Real.log (A.output t)) =ᵐ[μ.map y]
      (fun t => Real.log (stagePDF s r i t)) := by
    rw [scaledOutputLaw_density] at hrlaw hylaw
    exact A.additive_output_log_ae hs (fun _ _ => rfl) hx hy hxlaw hrlaw hi
      (measurable_stagePDF s r i) (stagePDF_pos s r i) hylaw
  have hg : MemLp (fun t => Real.log (A.output t)) 2 (μ.map y) := by
    rw [memLp_congr_ae he, hylaw.map_eq]
    exact memLp_log_stagePDF s r i
  have hf : MemLp (fun t => Real.log (stagePDF s r (i+1) t)) 2
      (μ.map (fun w => y w - signal (x w))) := by
    rw [hrlaw.map_eq]
    exact memLp_log_stagePDF s r (i+1)
  obtain ⟨hl, hm⟩ := Likelihood.additive_score_mean π signal (stagePDF s r (i+1)) hs
    (measurable_stagePDF s r (i+1)) (stagePDF_pos s r (i+1))
    (bounded_stagePDF s r (i+1)).choose_spec μ x y hx hy hf hg
  refine ⟨hl, hm.trans ?_⟩
  change (∫ z, Real.log (stagePDF s r (i+1) z) ∂μ.map (fun w => y w - signal (x w))) -
    (∫ z, Real.log (A.output z) ∂μ.map y) = _
  rw [integral_congr_ae he, hylaw.map_eq, hrlaw.map_eq, integral_log_stagePDF,
    integral_log_stagePDF, increment]
  ring

end Noiseberg.States

end StageDensity

section Metric

namespace Noiseberg.Coding
open MeasureTheory States ProbabilityTheory
noncomputable section

def idx (k : Fin 3) : Fin 5 := ⟨k.val, by omega⟩

def MetricExists (a : ℝ) (r : Rx) (k : Fin 3) (s : Option Phase) : Prop :=
  ∃ m : Likelihood (physicalInputLaw s r (idx k)) ℝ,
    Measurable (fun x => m.score (physicalObs a r k.val x, physicalInput r (idx k) x)) ∧
    MemLp (fun x => m.score (physicalObs a r k.val x, physicalInput r (idx k) x)) 2 (physicalLaw s) ∧
    (∫ x, m.score (physicalObs a r k.val x, physicalInput r (idx k) x) ∂physicalLaw s) =
      scoreMean r k s

theorem idle_exists (a : ℝ) (r : Rx) (k : Fin 3) : MetricExists a r k none := by
  refine ⟨idleMetric _, ?_, idle_statistics _ _ _ _ _ _⟩
  simp only [Likelihood.score, idleMetric]
  exact measurable_const


end
end Noiseberg.Coding

end Metric

section ChannelTrial

/-!
The physical trial reduces to six likelihood estimates for the *transmitted*
layers and two energy estimates for pairs of individual words. No bounds
uniform over an exponentially large set of rival books are needed.
-/

open MeasureTheory ProbabilityTheory

namespace Noiseberg.Coding
noncomputable section

variable {n C P D Q : ℕ}

/-- An overload probability for two independent layers of one sender. -/
def EnergyTail (u v : Measure (Word n)) (power δ : ℝ) : Prop :=
  (u.prod v).real {w | n * power < energy (w.1 + w.2)} ≤ δ

/-- A fixed metric for the entire grid. Its true-word miss estimate and
the analytic rival term fit in the stage allowance. The layer rate r
is expressed in nats per channel use. -/
def StageTail (ν : Measure (Sent n)) (π : Measure (Word n))
    (obs input : Sent n → Word n) (r δ : ℝ) : Prop :=
  ∃ m : Likelihood π (Word n),
    ν.real {s | m.score (obs s, input s) ≤ n * r + n * testMargin} +
      Real.exp (-(n * testMargin)) ≤ δ

/-- Only the law of four transmitted words and two noises occurs in the
six tests. The two common rates must each work at both receivers. -/
structure TrialTails (c p d q : Measure (Word n)) (a b P₁ P₂ δ : ℝ) : Prop where
  power1 : EnergyTail c p P₁ δ
  power2 : EnergyTail d q P₂ δ
  own1 : StageTail (sentLaw c p d q (pairNoise n)) c (obsOwn1 a) (fun s => s.1.1.1) rateC1 δ
  other1 : StageTail (sentLaw c p d q (pairNoise n)) d (obsOther1 a) (fun s => s.1.2.1) rateC2 δ
  last1 : StageTail (sentLaw c p d q (pairNoise n)) p (obsLast1 a) (fun s => s.1.1.2) rateP1 δ
  own2 : StageTail (sentLaw c p d q (pairNoise n)) d (obsOwn2 b) (fun s => s.1.2.1) rateC2 δ
  other2 : StageTail (sentLaw c p d q (pairNoise n)) c (obsOther2 b) (fun s => s.1.1.1) rateC1 δ
  last2 : StageTail (sentLaw c p d q (pairNoise n)) q (obsLast2 b) (fun s => s.1.2.2) rateP2 δ

/-- Sufficient local hypotheses for each of the six tests. -/
theorem StageTail.of_coordinates {ν : Measure (Sent n)} [IsProbabilityMeasure ν]
    {π : Fin n → Measure ℝ} [∀ i, IsProbabilityMeasure (π i)]
    (hn : 0 < n) (obs input : Sent n → Word n)
    (m : ∀ i, Likelihood (π i) ℝ) {r V : ℝ} :
    let S := fun i s => (m i).score (obs s i, input s i)
    (∀ i, MemLp (S i) 2 ν) →
    (Pairwise fun i j => IndepFun (S i) (S j) ν) →
    n * (r + testMargin) + n * testMargin < (∑ i, ∫ s, S i s ∂ν) →
    (∑ i, variance (S i) ν) ≤ n * V →
    StageTail ν (Measure.pi π) obs input r (trialBound n V) := by
  intro S hS hind hgap hv
  refine ⟨Likelihood.block m, ?_⟩
  have ht := mul_pos (Nat.cast_pos.mpr hn : (0 : ℝ) < n) testMargin_pos
  rw [mul_add] at hgap
  have hg := lt_trans (lt_add_of_pos_right _ ht) hgap
  simp_rw [Likelihood.block_score]
  exact (add_le_add (sumLowerTail ν S hS hind hg) le_rfl).trans
    (trialBound_of_gap hn (Finset.sum_nonneg fun _ _ => variance_nonneg _ _) hv
      (le_sub_iff_add_le.mpr (by rw [add_comm]; exact hgap.le)))

/-- The same allowance controls an overload with the same linear gap. -/
theorem EnergyTail.of_coordinates {u v : Measure (Word n)}
    [IsProbabilityMeasure u] [IsProbabilityMeasure v]
    (hn : 0 < n) {power V : ℝ} :
    let S := fun i (w : Word n × Word n) => (w.1 i + w.2 i) ^ 2
    (∀ i, MemLp (S i) 2 (u.prod v)) →
    (Pairwise fun i j => IndepFun (S i) (S j) (u.prod v)) →
    (∑ i, ∫ w, S i w ∂u.prod v) + n * testMargin < n * power →
    (∑ i, variance (S i) (u.prod v)) ≤ n * V →
    EnergyTail u v power (trialBound n V) := by
  intro S hS hind hgap hv
  have ht := mul_pos (Nat.cast_pos.mpr hn : (0 : ℝ) < n) testMargin_pos
  have hg := lt_trans (lt_add_of_pos_right _ ht) hgap
  exact (sumOverload (u.prod v) S hS hind hg).trans
    (varianceBound_of_gap hn (Finset.sum_nonneg fun _ _ => variance_nonneg _ _) hv
      (le_sub_iff_add_le.mpr (by rw [add_comm]; exact hgap.le)))

theorem EnergyTail.mono {u v : Measure (Word n)} {power δ ε : ℝ}
    (h : EnergyTail u v power δ) (hδε : δ ≤ ε) : EnergyTail u v power ε :=
  le_trans h hδε

theorem StageTail.mono {ν : Measure (Sent n)} {π : Measure (Word n)}
    {obs input : Sent n → Word n} {r δ ε : ℝ}
    (h : StageTail ν π obs input r δ) (hδε : δ ≤ ε) : StageTail ν π obs input r ε := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m, hm.trans hδε⟩

end
end Noiseberg.Coding

end ChannelTrial

section ScoreLift

/-! Lift a single receiver's local likelihood test to an entire schedule.
The sum of the four phase variances covers every block length, including
the idle coordinates. -/
namespace Noiseberg.Coding

open MeasureTheory ProbabilityTheory Noiseberg.States
noncomputable section

abbrev scheduledLaw (n : ℕ) :=
  sentLaw (commonWordLaw .one n) (privateWordLaw .one n)
    (commonWordLaw .two n) (privateWordLaw .two n) (pairNoise n)

theorem scheduledCoord {n : ℕ} (i : Fin n) :
    MeasurePreserving (sentCoord i) (scheduledLaw n) (physicalLaw (phaseAt i)) :=
  sentCoord_measPreserving (fun t => commonLaw .one (phaseAt t))
    (fun t => privateLaw .one (phaseAt t)) (fun t => commonLaw .two (phaseAt t))
    (fun t => privateLaw .two (phaseAt t)) (fun _ => gaussianReal 0 1)
    (fun _ => gaussianReal 0 1) i

/-- Each phase may use a different metric. The variance allowance is
chosen before the block length and the transmitted messages. -/
theorem stageTail_lift (r : Rx) (k : Fin 3)
    (π : Option Phase → Measure ℝ) [∀ s, IsProbabilityMeasure (π s)]
    (obs input : SentScalar → ℝ)
    (hm : ∀ s, ∃ m : Likelihood (π s) ℝ,
      Measurable (fun x => m.score (obs x, input x)) ∧
      MemLp (fun x => m.score (obs x, input x)) 2 (physicalLaw s) ∧
      (∫ x, m.score (obs x, input x) ∂physicalLaw s) = scoreMean r k s) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ n, HasMargins n →
      StageTail (scheduledLaw n) (Measure.pi (fun i : Fin n => π (phaseAt i)))
        (fun w i => obs (sentCoord i w)) (fun w i => input (sentCoord i w))
        (targetRate r k) (trialBound n V) := by
  choose m hm using hm
  let F (s : Option Phase) (x : SentScalar) := (m s).score (obs x, input x)
  let v (s : Option Phase) := variance (F s) (physicalLaw s)
  have hv (s : Option Phase) : 0 ≤ v s := variance_nonneg _ _
  refine ⟨∑ s, v s, Finset.sum_nonneg (fun s _ => hv s), ?_⟩
  intro n hn
  refine StageTail.of_coordinates (π := fun i : Fin n => π (phaseAt i)) hn.1 _ _
    (fun i => m (phaseAt i)) ?_ ?_ ?_ ?_
  · intro i
    exact (hm (phaseAt i)).2.1.comp_measurePreserving (scheduledCoord i)
  · exact sentStat_indep (fun t => commonLaw .one (phaseAt t))
      (fun t => privateLaw .one (phaseAt t)) (fun t => commonLaw .two (phaseAt t))
      (fun t => privateLaw .two (phaseAt t)) (fun _ => gaussianReal 0 1)
      (fun _ => gaussianReal 0 1) (fun i => F (phaseAt i)) (fun i => (hm (phaseAt i)).1)
  · refine (hn.2 r k).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    have h := scheduledCoord i
    exact (hm (phaseAt i)).2.2.symm.trans (by
      rw [← h.map_eq, integral_map h.measurable.aemeasurable
        (hm (phaseAt i)).1.aestronglyMeasurable])
  · calc
      _ ≤ ∑ _i : Fin n, ∑ s, v s := by
        apply Finset.sum_le_sum
        intro i _
        exact ((scheduledCoord i).variance_fun_comp
          (hm (phaseAt i)).1.aemeasurable).trans_le
            (Finset.single_le_sum (f := v) (fun s _ => hv s) (Finset.mem_univ (phaseAt i)))
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end
end Noiseberg.Coding

end ScoreLift

section Combine

namespace Noiseberg.Coding
open MeasureTheory States
noncomputable section

theorem trial_mono {u v : ℝ} (n : ℕ) (h : u ≤ v) : trialBound n u ≤ trialBound n v :=
  add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
    (sq_nonneg _)) le_rfl

theorem combine_tests (a : ℝ)
    (hs : ∀ r k s, MetricExists a r k (some s))
    (U : Rx → ℝ)
    (he : ∀ r n, 0 < n → EnergyTail (commonWordLaw r n) (privateWordLaw r n)
      (budget r) (trialBound n (U r))) :
    ∃ V : ℝ, ∀ n, HasMargins n →
      TrialTails (commonWordLaw .one n) (privateWordLaw .one n)
        (commonWordLaw .two n) (privateWordLaw .two n) a a 512000 6400 (trialBound n V) := by
  have hm (r : Rx) (k : Fin 3) (s : Option Phase) : MetricExists a r k s := by
    cases s with
    | none => exact idle_exists a r k
    | some s => exact hs r k s
  have h (r : Rx) (k : Fin 3) := stageTail_lift r k
    (fun s => physicalInputLaw s r (idx k)) (physicalObs a r k.val)
    (physicalInput r (idx k)) (hm r k)
  choose W hw using h
  obtain ⟨V, hV⟩ := (Set.finite_range (fun j : Rx × Fin 3 => W j.1 j.2)).bddAbove
  refine ⟨max V (max (U .one) (U .two)), fun n hn => ?_⟩
  have H (r : Rx) (k : Fin 3) := ((hw r k).2 n hn).mono
    (trial_mono n ((show W r k ≤ V from hV ⟨(r,k), rfl⟩).trans
      (le_max_left V (max (U .one) (U .two)))))
  constructor
  · have hh := (he .one n hn.1).mono (trial_mono n ((le_max_left _ (U .two)).trans (le_max_right V _)))
    simpa only [budget, Rat.cast_ofNat] using hh
  · have hh := (he .two n hn.1).mono (trial_mono n ((le_max_right (U .one) _).trans (le_max_right V _)))
    simpa only [budget, Rat.cast_ofNat] using hh
  · exact H .one 0
  · exact H .one 1
  · exact H .one 2
  · exact H .two 0
  · exact H .two 1
  · exact H .two 2

end
end Noiseberg.Coding

end Combine

section ChannelLawStep

/-! Removing the current received layer leaves exactly the next residual. -/
namespace Noiseberg.States

open MeasureTheory ProbabilityTheory

theorem stage_sum_sub (u : Fin 5 → ℝ) (i : Fin 5) :
    (∑ j ∈ stageSlots i.val, u j) - u i = ∑ j ∈ stageSlots (i.val + 1), u j := by
  have he : stageSlots i.val = insert i (stageSlots (i.val + 1)) := by
    ext j
    simp only [stageSlots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]
    omega
  rw [he, Finset.sum_insert (by simp [stageSlots]), add_sub_cancel_left]

theorem stage_indep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Fin 5 → Ω → ℝ} (hi : iIndepFun X μ) (hm : ∀ i, AEMeasurable (X i) μ) (i : Fin 5) :
    IndepFun (X i) (fun ω => ∑ j ∈ stageSlots (i.val + 1), X j ω) μ := by
  have h : i ∉ stageSlots (i.val + 1) := by simp [stageSlots]
  rw [show (fun ω => ∑ j ∈ stageSlots (i.val + 1), X j ω) =
      ∑ j ∈ stageSlots (i.val + 1), X j from funext fun _ => (Finset.sum_apply ..).symm]
  exact (hi.indepFun_finsetSum_of_notMem₀ hm h).symm

end Noiseberg.States

end ChannelLawStep

section HeCoeffProduct

/-! Multiply the MGF factors in powers of t⁴. At each step we check both
coefficients above degree four, so no truncation enters the identity. -/
namespace Noiseberg.HeCoeff

open Noiseberg.States

private structure Row where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  ok : Bool

private def linear (V : ℚ) (s : ℚ × ℚ) := s.2 * (s.1 / V) ^ 2

private def quadratic (V : ℚ) (s : ℚ × ℚ) :=
  if s.2 < 0 then linear V s ^ 2 else 0

private def prepend (u v : ℚ) (q : Row) : Row :=
  ⟨q.a + u, q.b + u*q.a + v, q.c + u*q.b + v*q.a, q.d + u*q.c + v*q.b,
    q.ok && decide (u*q.d + v*q.c = 0 ∧ v*q.d = 0)⟩

private def product (V : ℚ) : List (ℚ × ℚ) → Row
  | [] => ⟨0, 0, 0, 0, true⟩
  | s :: ss => prepend (linear V s) (quadratic V s) (product V ss)

private def row (r : Rx) (i : ℕ) :=
  product (outputVar .E r i) (terms .E r i)

/-- Coefficient of t^(4k) in the standardized E-phase MGF after removing
the standard Gaussian factor. -/
def g (r : Rx) (i : ℕ) : ℕ → ℚ
  | 0 => 1
  | 1 => (row r i).a
  | 2 => (row r i).b
  | 3 => (row r i).c
  | 4 => (row r i).d
  | _ => 0

private noncomputable def value (q : Row) (t : ℝ) :=
  1 + (q.a : ℝ)*t^4 + (q.b : ℝ)*t^8 + (q.c : ℝ)*t^12 + (q.d : ℝ)*t^16

private lemma multiply (u v : ℚ) (q : Row) (h : (prepend u v q).ok = true) (t : ℝ) :
    (1 + (u : ℝ)*t^4 + (v : ℝ)*t^8) * value q t = value (prepend u v q) t := by
  simp only [prepend, Bool.and_eq_true, decide_eq_true_eq] at h
  have h₅ := congrArg (fun z : ℚ => (z : ℝ)) h.2.1
  have h₆ := congrArg (fun z : ℚ => (z : ℝ)) h.2.2
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_zero] at h₅ h₆
  simp only [value, prepend, Rat.cast_add, Rat.cast_mul]
  linear_combination t^20 * h₅ + t^24 * h₆

private lemma factor_eq (V : ℚ) (s : ℚ × ℚ) (t : ℝ) :
    inputFactor s.2 (((s.1 : ℝ) / (V : ℝ))^2 * t^4) =
      1 + (linear V s : ℝ)*t^4 + (quadratic V s : ℝ)*t^8 := by
  by_cases h : s.2 < 0 <;> simp only [inputFactor, quadratic, linear, h, ↓reduceIte,
    Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_zero] <;> ring

private lemma product_value (V : ℚ) (ss : List (ℚ × ℚ)) (h : (product V ss).ok = true)
    (t : ℝ) :
    (ss.map (fun s => inputFactor s.2 (((s.1 : ℝ) / (V : ℝ))^2 * t^4))).prod =
      value (product V ss) t := by
  induction ss with
  | nil => simp [product, value]
  | cons s ss ih =>
    have hh : (product V ss).ok = true := (Bool.and_eq_true _ _ |>.mp h).1
    rw [List.map_cons, List.prod_cons, factor_eq, ih hh, product, multiply _ _ _ h]

private lemma checked (r : Rx) (i : ℕ) (hi : i ≤ 2) : (row r i).ok = true := by
  have hc : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  cases r <;> rcases hc with rfl | rfl | rfl <;> decide +kernel

theorem product_eq (r : Rx) (i : ℕ) (hi : i ≤ 2) (t : ℝ) :
    ((terms .E r i).map (fun c =>
      inputFactor c.2 (((c.1 : ℝ) / (outputVar .E r i : ℝ))^2 * t^4))).prod =
    1 + (g r i 1 : ℝ) * t^4 + (g r i 2 : ℝ) * t^8 +
      (g r i 3 : ℝ) * t^12 + (g r i 4 : ℝ) * t^16 :=
  product_value _ _ (checked r i hi) t

/-- Receiver two's private layer is silent, so slots two and three agree. -/
theorem product_eq_three (t : ℝ) :
    ((terms .E .two 3).map (fun c =>
      inputFactor c.2 (((c.1 : ℝ) / (outputVar .E .two 3 : ℝ))^2 * t^4))).prod =
    1 + (g .two 2 1 : ℝ) * t^4 + (g .two 2 2 : ℝ) * t^8 +
      (g .two 2 3 : ℝ) * t^12 + (g .two 2 4 : ℝ) * t^16 := by
  have ht : terms .E .two 3 = terms .E .two 2 := by decide +kernel
  have hv : outputVar .E .two 3 = outputVar .E .two 2 := by decide +kernel
  rw [ht, hv, product_eq .two 2 le_rfl]

end Noiseberg.HeCoeff

end HeCoeffProduct

section HeCoeff

/-! Exact identification of the six dense perturbation tables with the
Hermite coefficients of the product MGF. All row checks reduce in the kernel. -/

namespace Noiseberg.HeCoeff

open Noiseberg.States Polynomial

private noncomputable def horner (x : ℝ) : List ℚ → ℝ
  | [] => 0
  | a :: as => (a : ℝ) + x * horner x as

private theorem horner_zeros (x : ℝ) (n : ℕ) :
    horner x (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, horner, ih]

private def normalized (c : List ℤ) (d n : ℕ) :=
  c.map (fun a => (a : ℚ) / d) ++ List.replicate n 0

private theorem eval_normalized (x : ℝ) (c : List ℤ) (d n : ℕ) :
    ((Dense.poly c d).map (Rat.castHom ℝ)).eval x = horner x (normalized c d n) := by
  induction c with
  | nil => simp [normalized, Dense.poly, Dense.raw, horner_zeros]
  | cons a c ih =>
    rw [show normalized (a :: c) d n = ((a : ℚ) / d) :: normalized c d n from rfl,
      horner, ← ih]
    simp only [Dense.poly, Dense.raw, Polynomial.map_add, Polynomial.map_mul, map_C, map_X,
      eval_add, eval_mul, eval_C, eval_X, Rat.coe_castHom, Rat.cast_div, Rat.cast_inv]
    ring

private theorem even_step (n : ℕ) (x : ℝ) :
    he (n+4) x = (x^2 - (2*(n : ℝ) + 5)) * he (n+2) x -
      ((n : ℝ)+1) * ((n : ℝ)+2) * he n x := by
  rw [he_step (n+2), he_step (n+1)]
  push_cast
  linear_combination ((n : ℝ) + 2) * he_step n x

private theorem h2 (x : ℝ) : he 2 x = x^2 - 1 := by
  rw [he_step 0, he_one, he_zero]
  norm_num
  ring

private theorem h4 (x : ℝ) :
    he 4 x = x^4 - 6 * x^2 + 3 := by
  rw [even_step 0, h2, he_zero]
  norm_num
  ring

private theorem h6 (x : ℝ) :
    he 6 x = x^6 - 15 * x^4 + 45 * x^2 - 15 := by
  rw [even_step 2, h4, h2]
  norm_num
  ring

private theorem h8 (x : ℝ) :
    he 8 x = x^8 - 28 * x^6 + 210 * x^4 - 420 * x^2 + 105 := by
  rw [even_step 4, h6, h4]
  norm_num
  ring

private theorem h10 (x : ℝ) :
    he 10 x = x^10 - 45 * x^8 + 630 * x^6 - 3150 * x^4 + 4725 * x^2 - 945 := by
  rw [even_step 6, h8, h6]
  norm_num
  ring

private theorem h12 (x : ℝ) :
    he 12 x = x^12 - 66 * x^10 + 1485 * x^8 - 13860 * x^6 + 51975 * x^4 - 62370 * x^2 + 10395 := by
  rw [even_step 8, h10, h8]
  norm_num
  ring

private theorem h14 (x : ℝ) :
    he 14 x = x^14 - 91 * x^12 + 3003 * x^10 - 45045 * x^8 + 315315 * x^6 - 945945 * x^4 + 945945 * x^2 - 135135 := by
  rw [even_step 10, h12, h10]
  norm_num
  ring

private theorem h16 (x : ℝ) :
    he 16 x = x^16 - 120 * x^14 + 5460 * x^12 - 120120 * x^10 + 1351350 * x^8 - 7567560 * x^6 + 18918900 * x^4 - 16216200 * x^2 + 2027025 := by
  rw [even_step 12, h14, h12]
  norm_num
  ring

/-- Ascending coefficients in x² of a He₄ + b He₈ + c He₁₂ + d He₁₆. -/
private def monomials (a b c d : ℚ) : List ℚ :=
  [3 * a + 105 * b + 10395 * c + 2027025 * d,
   -6 * a - 420 * b - 62370 * c - 16216200 * d,
   a + 210 * b + 51975 * c + 18918900 * d,
   -28 * b - 13860 * c - 7567560 * d,
   b + 1485 * c + 1351350 * d,
   -66 * c - 120120 * d,
   c + 5460 * d,
   -120 * d,
   d]

private theorem horner_monomials (a b c d : ℚ) (x : ℝ) :
    1 + horner (x^2) (monomials a b c d) =
      1 + (a : ℝ) * he 4 x + (b : ℝ) * he 8 x + (c : ℝ) * he 12 x + (d : ℝ) * he 16 x := by
  rw [h4, h8, h12, h16]
  simp only [monomials, horner]
  push_cast
  ring

private theorem table_eq (r : Rx) (i : ℕ) (hi : i ≤ 2) :
    normalized (Dense.coeffs r i) (Dense.den r i) (9 - (Dense.coeffs r i).length) =
      monomials (g r i 1) (g r i 2) (g r i 3) (g r i 4) := by
  have hc : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  cases r <;> rcases hc with rfl | rfl | rfl <;> decide +kernel

theorem dense_eq (r : Rx) (i : ℕ) (hi : i ≤ 2) (x : ℝ) :
    1 + ((Dense.poly (Dense.coeffs r i) (Dense.den r i)).map (Rat.castHom ℝ)).eval (x^2) =
      1 + (g r i 1 : ℝ) * he 4 x + (g r i 2 : ℝ) * he 8 x +
        (g r i 3 : ℝ) * he 12 x + (g r i 4 : ℝ) * he 16 x := by
  rw [eval_normalized _ _ _ (9 - (Dense.coeffs r i).length), table_eq r i hi, horner_monomials]

end Noiseberg.HeCoeff

end HeCoeff

section OutputMGF

/-! The standardized output density has exactly the product MGF of the
remaining layers, including the duplicate row and all Gaussian outputs. -/
namespace Noiseberg.States

open MeasureTheory ProbabilityTheory Real HeCoeff

private lemma exp_hermite_sum (a b c d t : ℝ) :
    (∫ x, (1 + a * he 4 x + b * he 8 x + c * he 12 x + d * he 16 x) *
      exp (t*x) ∂gaussianReal 0 1) =
      exp (t^2/2) * (1 + a*t^4 + b*t^8 + c*t^12 + d*t^16) := by
  have h₀ := he_mgf_integrable 0 t
  have h₄ := (he_mgf_integrable 4 t).const_mul a
  have h₈ := (he_mgf_integrable 8 t).const_mul b
  have h₁₂ := (he_mgf_integrable 12 t).const_mul c
  have h₁₆ := (he_mgf_integrable 16 t).const_mul d
  calc
    _ = ∫ x, exp (t*x) * he 0 x + a * (exp (t*x) * he 4 x) + b * (exp (t*x) * he 8 x) +
        c * (exp (t*x) * he 12 x) + d * (exp (t*x) * he 16 x) ∂gaussianReal 0 1 := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [he_zero]
      ring
    _ = _ := by
      rw [integral_add (((h₀.fun_add h₄).fun_add h₈).fun_add h₁₂) h₁₆,
        integral_add ((h₀.fun_add h₄).fun_add h₈) h₁₂, integral_add (h₀.fun_add h₄) h₈,
        integral_add h₀ h₄, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_const_mul, he_mgf, he_mgf, he_mgf, he_mgf, he_mgf]
      ring

private lemma dense_mgf (s : Phase) (r : Rx) (i j : ℕ) (h : rowIndex s r i = some j)
    (t : ℝ) : mgf id (outputLaw s r i) t =
      exp (t^2/2) * (1 + (g r j 1 : ℝ) * t^4 + (g r j 2 : ℝ) * t^8 +
        (g r j 3 : ℝ) * t^12 + (g r j 4 : ℝ) * t^16) := by
  change (∫ x, exp (t*x) ∂outputLaw s r i) = _
  rw [integral_outputLaw _ _ _ _ (measurable_const_mul t).exp]
  simp only [outputPoly, h, dense_eq r j (rowIndex_le h)]
  exact exp_hermite_sum _ _ _ _ t

private lemma gaussian_terms (s : Phase) (r : Rx) (i : ℕ) (hi : i ≤ 3)
    (h : rowIndex s r i = none) {c : ℚ × ℚ} (hc : c ∈ terms s r i) : c.2 = 0 := by
  have hm := List.mem_of_mem_drop (List.mem_filter.mp hc).1
  cases s with
  | base | R =>
    simp only [levels, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> cases r <;> rfl
  | E =>
    have h₃ : i = 3 := by
      by_contra hn
      have h₂ : i ≤ 2 := by omega
      simp [rowIndex, h₂] at h
    subst i
    have hr : r = .one := by cases r <;> simp [rowIndex] at h ⊢
    subst r
    rw [show terms .E .one 3 = [] by decide +kernel] at hc
    exact (List.not_mem_nil hc).elim

/-- At every decoding step the normalization uses the variance of the
remaining signal plus noise. Its nonlinear MGF factor is a finite product. -/
theorem outputLaw_mgf (s : Phase) (r : Rx) (i : ℕ) (hi : i ≤ 3) (t : ℝ) :
    mgf id (outputLaw s r i) t = exp (t^2/2) * ((terms s r i).map (fun c =>
      inputFactor c.2 (((c.1 : ℝ) / (outputVar s r i : ℝ))^2 * t^4))).prod := by
  cases h : rowIndex s r i with
  | none =>
    have hν : outputLaw s r i = gaussianReal 0 1 := by simp [outputLaw, outputPoly, h]
    rw [hν, mgf_id_gaussianReal, List.prod_eq_one]
    · simp
    · intro z hz
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hz
      rw [gaussian_terms s r i hi h hc, inputFactor_gaussian]
  | some j =>
    rw [dense_mgf s r i j h t]
    apply congrArg (exp (t^2/2) * ·)
    symm
    by_cases hs : s = .E
    · subst s
      by_cases hi' : i ≤ 2
      · simp [rowIndex, hi'] at h
        subst j
        exact product_eq r i hi' t
      · have : i = 3 := by omega
        subst i
        cases r <;> simp [rowIndex] at h
        subst j
        exact product_eq_three t
    · simp [rowIndex, hs] at h

end Noiseberg.States

end OutputMGF

section SumLaw

/-! Identification of independent sums by their real moment-generating functions. -/
namespace Noiseberg

open MeasureTheory ProbabilityTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Continuity at zero rules out the value assigned to a divergent integral
in a neighborhood of zero. The resulting strip contains the imaginary axis. -/
theorem hasLaw_of_mgf [IsProbabilityMeasure μ] {X : Ω → ℝ} {ν : Measure ℝ}
    [IsFiniteMeasure ν] (hX : AEMeasurable X μ) (hc : ContinuousAt (mgf X μ) 0)
    (heq : mgf X μ = mgf id ν) : HasLaw X ν μ := by
  have hzero : (0 : ℝ) ∈ interior (integrableExpSet X μ) := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hc.eventually_ne (show mgf X μ 0 ≠ 0 by simp)] with t ht
    exact of_not_not fun h => ht (mgf_undef h)
  refine ⟨hX, Measure.ext_of_charFun (funext fun t => ?_)⟩
  rw [← complexMGF_mul_I hX, ← complexMGF_id_mul_I]
  apply eqOn_complexMGF_of_mgf heq
  simpa using hzero

/-- Multiply arbitrary real MGF factors after scaling the independent
variables. The quadratic scales add, including when a coefficient vanishes. -/
theorem mgf_scaled_sum {X : ι → Ω → ℝ} (s : Finset ι) (c v : ι → ℝ)
    (P : ι → ℝ → ℝ) (hi : iIndepFun X μ) (hm : ∀ i, AEMeasurable (X i) μ)
    (hmgf : ∀ i ∈ s, ∀ t, mgf (X i) μ t = P i t * Real.exp (v i * t^2 / 2)) (t : ℝ) :
    mgf (fun ω => ∑ i ∈ s, c i * X i ω) μ t =
      (∏ i ∈ s, P i (c i * t)) * Real.exp ((∑ i ∈ s, c i^2 * v i) * t^2 / 2) := by
  have hi' : iIndepFun (fun i ω => c i * X i ω) μ :=
    hi.comp (fun i x => c i * x) (fun i => measurable_const_mul (c i))
  have hm' : ∀ i, AEMeasurable (fun ω => c i * X i ω) μ :=
    fun i => (hm i).const_mul _
  calc
    _ = ∏ i ∈ s, mgf (fun ω => c i * X i ω) μ t := by
      rw [← hi'.mgf_sum₀ (t := t) hm' s]
      congr 1
      funext ω
      simp only [Finset.sum_apply]
    _ = ∏ i ∈ s, P i (c i * t) * Real.exp (c i^2 * v i * t^2 / 2) := by
      refine Finset.prod_congr rfl fun i h => ?_
      rw [mgf_const_mul, hmgf i h]
      ring_nf
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_mul, Finset.sum_div]

/-- A candidate output measure with the product MGF is the actual sum law.
The factors only need continuity, so this applies to arbitrary polynomial
degrees, signed coefficients, and the constant factor of Gaussian noise. -/
theorem hasLaw_scaled_sum {X : ι → Ω → ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]
    (s : Finset ι) (c v : ι → ℝ) (P : ι → ℝ → ℝ)
    (hi : iIndepFun X μ) (hm : ∀ i, AEMeasurable (X i) μ)
    (hc : ∀ i ∈ s, Continuous (P i))
    (hmgf : ∀ i ∈ s, ∀ t, mgf (X i) μ t = P i t * Real.exp (v i * t^2 / 2))
    (hout : ∀ t, mgf id ν t =
      (∏ i ∈ s, P i (c i * t)) * Real.exp ((∑ i ∈ s, c i^2 * v i) * t^2 / 2)) :
    HasLaw (fun ω => ∑ i ∈ s, c i * X i ω) ν μ := by
  have := hi.isProbabilityMeasure
  have he := funext (mgf_scaled_sum s c v P hi hm hmgf)
  refine hasLaw_of_mgf (s.aemeasurable_fun_sum fun i _ => (hm i).const_mul _) ?_
    (he.trans (funext hout).symm)
  rw [he]
  apply Continuous.continuousAt
  refine Continuous.mul (continuous_finsetProd _ fun i h => (hc i h).comp ?_) ?_
  · exact continuous_const.mul continuous_id
  · fun_prop

/-- If the candidate law is given in standard coordinates, scale it back
to the original sum. No coefficient needs to be positive. If the total
scale is zero, every coefficient in the sum vanishes. -/
theorem hasLaw_scaled_sum_from_standard {X : ι → Ω → ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]
    (s : Finset ι) (c : ι → ℝ) (P : ι → ℝ → ℝ) {V : ℝ} (hV : V = ∑ i ∈ s, c i^2)
    (hi : iIndepFun X μ) (hm : ∀ i, AEMeasurable (X i) μ)
    (hc : ∀ i ∈ s, Continuous (P i))
    (hmgf : ∀ i ∈ s, ∀ t, mgf (X i) μ t = Real.exp (t^2 / 2) * P i t)
    (hout : ∀ t, mgf id ν t =
      Real.exp (t^2 / 2) * ∏ i ∈ s, P i (c i / Real.sqrt V * t)) :
    HasLaw (fun ω => ∑ i ∈ s, c i * X i ω) (ν.map (fun x => Real.sqrt V * x)) μ := by
  refine hasLaw_scaled_sum s c (fun _ => 1) P hi hm hc ?_ ?_
  · intro i h t
    rw [hmgf i h, one_mul, mul_comm]
  intro t
  have hv : 0 ≤ V := hV.symm ▸ Finset.sum_nonneg fun i _ => sq_nonneg (c i)
  have he (i : ι) (h : i ∈ s) : c i / Real.sqrt V * (Real.sqrt V * t) = c i * t := by
    rcases hv.eq_or_lt with hz | hp
    · have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (c j))).mp
        (hV.symm.trans hz.symm) i h
      simp [sq_eq_zero_iff.mp hzero]
    · rw [← mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hp).ne']
  have hm' : AEMeasurable (fun x : ℝ => Real.sqrt V * x) ν :=
    (measurable_const_mul _).aemeasurable
  have hscale : mgf (fun x => Real.sqrt V * x) ν t = mgf id ν (Real.sqrt V * t) :=
    mgf_const_mul (X := id) (Real.sqrt V)
  rw [mgf_id_map hm', hscale, hout, mul_pow, Real.sq_sqrt hv, mul_comm]
  simp only [mul_one, ← hV]
  exact congrArg (· * Real.exp (V * t^2 / 2))
    (Finset.prod_congr rfl fun i h => congrArg (P i) (he i h))

/-- For Hermite orders divisible by four, each factor depends only on
received power. The normalized variable in the factor is (pᵢ/V)² t⁴.
The index set may include noise (constant factor one) and silent layers. -/
theorem hasLaw_scaled_sum_quartic {X : ι → Ω → ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]
    (s : Finset ι) (c p : ι → ℝ) (F : ι → ℝ → ℝ) {V : ℝ}
    (hp : ∀ i ∈ s, c i^2 = p i) (hV : V = ∑ i ∈ s, p i)
    (hi : iIndepFun X μ) (hm : ∀ i, AEMeasurable (X i) μ)
    (hc : ∀ i ∈ s, Continuous (F i))
    (hmgf : ∀ i ∈ s, ∀ t, mgf (X i) μ t = Real.exp (t^2 / 2) * F i (t^4))
    (hout : ∀ t, mgf id ν t =
      Real.exp (t^2 / 2) * ∏ i ∈ s, F i ((p i / V)^2 * t^4)) :
    HasLaw (fun ω => ∑ i ∈ s, c i * X i ω) (ν.map (fun x => Real.sqrt V * x)) μ := by
  have hsum : V = ∑ i ∈ s, c i^2 := hV.trans (Finset.sum_congr rfl hp).symm
  have hv : 0 ≤ V := hsum.symm ▸ Finset.sum_nonneg fun i _ => sq_nonneg (c i)
  refine hasLaw_scaled_sum_from_standard s c (fun i t => F i (t^4)) hsum hi hm
    (fun i h => (hc i h).comp (continuous_id.pow 4)) hmgf ?_
  intro t
  rw [hout]
  refine congrArg (Real.exp (t^2 / 2) * ·) (Finset.prod_congr rfl fun i h => ?_)
  apply congrArg (F i)
  rw [mul_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul (c i / Real.sqrt V),
    div_pow (c i) (Real.sqrt V),
    Real.sq_sqrt hv, hp i h]

end Noiseberg

end SumLaw

section ChannelLaw

/-! Identification of the actual residual laws at all four receiver stages. -/
namespace Noiseberg.States

open MeasureTheory ProbabilityTheory

private theorem mul_hasLaw_map (c : ℝ) (μ : Measure ℝ) :
    HasLaw (fun x => c * x) (μ.map (fun x => c * x)) μ :=
  ⟨(measurable_const_mul c).aemeasurable, rfl⟩

theorem stageLayer_nonneg (s : Phase) (r : Rx) (i : Fin 5) :
    ∀ x, 0 ≤ inputDensityRatio (stageLayer s r i).2 x := by
  rcases stageLayer_mem s r i with h | h
  · exact input_layer_nonneg s r h
  · simp [h, inputDensityRatio]

theorem stageLayer_probability (s : Phase) (r : Rx) (i : Fin 5) :
    IsProbabilityMeasure (inputLaw (stageLayer s r i).2) :=
  inputLaw_probability _ (stageLayer_nonneg s r i)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Independent standardized layers, including unit Gaussian noise in slot four.
The coefficients include the channel gains and may be negative or zero. -/
theorem stage_hasLaw (s : Phase) (r : Rx) (k : ℕ) (hk : k ≤ 3) {X : Fin 5 → Ω → ℝ}
    (hi : iIndepFun X μ) (hl : ∀ i, HasLaw (X i) (inputLaw (stageLayer s r i).2) μ)
    (c : Fin 5 → ℝ) (hc : ∀ i, c i ^ 2 = ((stageLayer s r i).1 : ℝ)) :
    HasLaw (fun ω => ∑ i ∈ stageSlots k, c i * X i ω) (scaledOutputLaw s r k) μ := by
  have := outputLaw_probability s r k
  refine hasLaw_scaled_sum_quartic (ν := outputLaw s r k) (stageSlots k) c
    (fun i => ((stageLayer s r i).1 : ℝ)) (fun i => inputFactor (stageLayer s r i).2)
    (fun i _ => hc i) (stageVar_eq s r k hk) hi (fun i => (hl i).aemeasurable)
    (fun _ _ => inputFactor_continuous _) ?_ ?_
  · intro i _ t
    rw [← mgf_id_map (hl i).aemeasurable, (hl i).map_eq]
    exact inputLaw_mgf _ (stageLayer_nonneg s r i) t
  · intro t
    rw [outputLaw_mgf s r k hk t, stageProduct_eq s r k hk t]

/-- Already scaled layers need no inverse scaling. Transfer the sum from
the canonical product of standardized laws using independence on both sides. -/
theorem stage_hasLaw_scaled (s : Phase) (r : Rx) (k : ℕ) (hk : k ≤ 3) {X : Fin 5 → Ω → ℝ}
    (hi : iIndepFun X μ) (c : Fin 5 → ℝ) (hc : ∀ i, c i ^ 2 = ((stageLayer s r i).1 : ℝ))
    (hl : ∀ i, HasLaw (X i) ((inputLaw (stageLayer s r i).2).map (fun x => c i * x)) μ) :
    HasLaw (fun ω => ∑ i ∈ stageSlots k, X i ω) (scaledOutputLaw s r k) μ := by
  let π := fun i => inputLaw (stageLayer s r i).2
  have hπ : ∀ i, IsProbabilityMeasure (π i) := stageLayer_probability s r
  have h₁ : iIndepFun (fun i (ω : Fin 5 → ℝ) => ω i) (Measure.pi π) :=
    iIndepFun_pi (μ := π) (X := fun _ => @id ℝ) (fun _ => aemeasurable_id)
  have h₂ : iIndepFun (fun i (ω : Fin 5 → ℝ) => c i * ω i) (Measure.pi π) :=
    iIndepFun_pi (μ := π) (X := fun i x => c i * x)
      (fun i => (measurable_const_mul _).aemeasurable)
  have h₃ (i : Fin 5) : HasLaw (fun ω : Fin 5 → ℝ => c i * ω i)
      ((π i).map (fun x => c i * x)) (Measure.pi π) :=
    (mul_hasLaw_map (c i) (π i)).fun_comp
      (measurePreserving_eval π i).hasLaw
  refine HasLaw.comp_of_hasLaw_comp (f := fun x : Fin 5 → ℝ => ∑ i ∈ stageSlots k, x i)
    (by fun_prop) (h₂.hasLaw_pi h₃) (hi.hasLaw_pi hl) ?_
  exact stage_hasLaw s r k hk h₁ (fun i => (measurePreserving_eval π i).hasLaw) c hc

end Noiseberg.States

end ChannelLaw

section Physical

/-! Identification of the actual channel observations and the independent
residuals required for the likelihood scores. -/
namespace Noiseberg.Coding

open MeasureTheory ProbabilityTheory States
noncomputable section

/-- Each receiver omits the other receiver's noise and reorders the four
transmitted amplitudes. Both operations preserve the requisite product law. -/
theorem physicalInput_product (s : Option Phase) (r : Rx) :
    MeasurePreserving (fun w i => physicalInput r i w) (physicalLaw s)
      (Measure.pi (physicalInputLaw s r)) := by
  have hm : Measurable (fun w i => physicalInput r i w) :=
    measurable_pi_iff.mpr (fun i => physicalInput_measurable r i)
  refine ⟨hm, ?_⟩
  symm
  apply Measure.pi_eq
  intro S hS
  rw [Measure.map_apply hm
    (.univ_pi hS)]
  cases r
  · have he : (fun w i => physicalInput .one i w) ⁻¹' Set.univ.pi S =
        ((S 0 ×ˢ S 2) ×ˢ (S 1 ×ˢ S 3)) ×ˢ (S 4 ×ˢ Set.univ) := by
      ext w
      simp [Set.mem_pi, Fin.forall_fin_succ, physicalInput]
      tauto
    rw [he]
    simp [physicalLaw, Measure.prod_prod, Fin.prod_univ_succ, physicalInputLaw, other]
    ac_rfl
  · have he : (fun w i => physicalInput .two i w) ⁻¹' Set.univ.pi S =
        ((S 1 ×ˢ S 3) ×ˢ (S 0 ×ˢ S 2)) ×ˢ (Set.univ ×ˢ S 4) := by
      ext w
      simp [Set.mem_pi, Fin.forall_fin_succ, physicalInput]
      tauto
    rw [he]
    simp [physicalLaw, Measure.prod_prod, Fin.prod_univ_succ, physicalInputLaw, other]
    ac_rfl

theorem physicalInput_hasLaw (s : Option Phase) (r : Rx) (i : Fin 5) :
    HasLaw (physicalInput r i) (physicalInputLaw s r i) (physicalLaw s) :=
  ((measurePreserving_eval (physicalInputLaw s r) i).comp (physicalInput_product s r)).hasLaw

theorem physicalInput_indep (s : Option Phase) (r : Rx) :
    iIndepFun (physicalInput r) (physicalLaw s) :=
  (iIndepFun_iff_hasLaw_pi_pi (physicalInput_hasLaw s r)).mpr (physicalInput_product s r).hasLaw

theorem physicalObs_eq_sum (a : ℝ) (r : Rx) (k : ℕ) (hk : k ≤ 3) (w : SentScalar) :
    physicalObs a r k w =
      ∑ i ∈ stageSlots k, physicalGain a i * physicalInput r i w := by
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;>
    simp [physicalObs, stageSlots, Finset.sum_filter, Fin.sum_univ_succ, physicalGain] <;> ring

theorem physicalObs_sub (a : ℝ) (r : Rx) (i : Fin 5) (hi : i.val < 3) (w : SentScalar) :
    physicalObs a r i.val w - physicalGain a i * physicalInput r i w =
      physicalObs a r (i.val + 1) w := by
  fin_cases i <;> simp [physicalObs, physicalGain] at hi ⊢ <;> ring

/-- The transmitter scales do not include the cross gains. -/
private def txScale (s : Phase) (r : Rx) (i : Fin 5) : ℝ :=
  ![Real.sqrt (common s r).1, Real.sqrt (common s (other r)).1,
    Real.sqrt (privateLayer s r).1, Real.sqrt (privateLayer s (other r)).1, 1] i

private theorem txScale_law (s : Phase) (r : Rx) (i : Fin 5) :
    physicalInputLaw (some s) r i =
      (inputLaw (stageLayer s r i).2).map (fun x => txScale s r i * x) := by
  fin_cases i <;> simp [physicalInputLaw, commonLaw, privateLaw, layerLaw, txScale,
    stageLayer, cross, Measure.map_id']

private theorem rxScale_sq (s : Phase) (r : Rx) (a : ℝ) (ha : a ^ 2 = 1 / 2) (i : Fin 5) :
    (physicalGain a i * txScale s r i) ^ 2 = ((stageLayer s r i).1 : ℝ) := by
  have hc (j : Rx) : 0 ≤ ((common s j).1 : ℝ) := by exact_mod_cast (layer_nonneg s j).1
  have hp (j : Rx) : 0 ≤ ((privateLayer s j).1 : ℝ) := by exact_mod_cast (layer_nonneg s j).2
  fin_cases i <;> simp [physicalGain, txScale, stageLayer, cross, mul_pow, ha,
    Real.sq_sqrt (hc _), Real.sq_sqrt (hp _)] <;> ring

private theorem received_indep (s : Phase) (r : Rx) (a : ℝ) :
    iIndepFun (fun i w => physicalGain a i * physicalInput r i w) (physicalLaw (some s)) :=
  (physicalInput_indep (some s) r).comp (fun i x => physicalGain a i * x)
    (fun _ => measurable_const_mul _)

theorem physicalObs_hasLaw (s : Phase) (r : Rx) (a : ℝ) (ha : a ^ 2 = 1 / 2)
    (k : ℕ) (hk : k ≤ 3) :
    HasLaw (physicalObs a r k) (scaledOutputLaw s r k) (physicalLaw (some s)) := by
  rw [funext (physicalObs_eq_sum a r k hk)]
  apply stage_hasLaw_scaled s r k hk (received_indep s r a)
    (fun i => physicalGain a i * txScale s r i) (rxScale_sq s r a ha)
  intro i
  have h := (mul_hasLaw_map (physicalGain a i) (physicalInputLaw (some s) r i)).fun_comp
    (physicalInput_hasLaw (some s) r i)
  rw [txScale_law, Measure.map_map (measurable_const_mul _) (measurable_const_mul _)] at h
  simpa only [Function.comp_def, mul_assoc] using h

/-- The decoder tests the transmitted amplitude. To recover it from the
received slot we divide only by the channel gain, never by a layer power. -/
theorem physical_stage (s : Phase) (r : Rx) (a : ℝ) (ha : a ^ 2 = 1 / 2)
    (i : Fin 5) (hi : i.val < 3) :
    HasLaw (physicalInput r i) (physicalInputLaw (some s) r i) (physicalLaw (some s)) ∧
    HasLaw (physicalObs a r i.val) (scaledOutputLaw s r i.val) (physicalLaw (some s)) ∧
    HasLaw (fun w => physicalObs a r i.val w - physicalGain a i * physicalInput r i w)
      (scaledOutputLaw s r (i.val + 1)) (physicalLaw (some s)) ∧
    IndepFun (physicalInput r i)
      (fun w => physicalObs a r i.val w - physicalGain a i * physicalInput r i w)
      (physicalLaw (some s)) := by
  rw [funext (physicalObs_sub a r i hi)]
  refine ⟨physicalInput_hasLaw _ _ _, physicalObs_hasLaw s r a ha _ hi.le,
    physicalObs_hasLaw s r a ha _ hi, ?_⟩
  have hn : a ≠ 0 := by intro h; rw [h] at ha; norm_num at ha
  have hg : physicalGain a i ≠ 0 := by fin_cases i <;> simp [physicalGain, hn]
  have h := stage_indep (received_indep s r a) (fun j =>
    ((physicalInput_measurable r j).const_mul _).aemeasurable) i
  have h' := h.comp (measurable_id.div_const (physicalGain a i)) measurable_id
  rw [funext (physicalObs_eq_sum a r (i.val + 1) hi)]
  simpa only [Function.comp_def, id_eq, mul_div_cancel_left₀ _ hg] using h'

end
end Noiseberg.Coding

end Physical

section TrialAssembly

/-!
Sample both senders' common and private books independently. A metric
witnessing each transmitted-word tail bound is chosen once for the entire
grid. The rival laws supplied by Books hold for each fixed grid point.
-/

open MeasureTheory

namespace Noiseberg.Coding
noncomputable section

variable {n : ℕ}

private theorem pullBound {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {μ : Measure Ω} {ν : Measure X} [IsProbabilityMeasure ν] {F : Ω → X}
    (hF : MeasurePreserving F μ ν) (E : Set X) :
    μ.real (F ⁻¹' E) ≤ ν.real E :=
  ENNReal.toReal_mono (measure_ne_top _ _)
    ((Measure.le_map_apply hF.measurable.aemeasurable E).trans_eq
      (congrArg (fun m : Measure X => m E) hF.map_eq))

/-- Transport a true-word likelihood bound to a concrete random book.
The rival product law is an equality on the two word spaces. -/
private theorem testBook {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure (Sent n)} [IsProbabilityMeasure ν]
    {π : Measure (Word n)} [IsProbabilityMeasure π]
    {obs input : Sent n → Word n} (m : Likelihood π (Word n)) {r δ : ℝ}
    (h : ν.real {s | m.score (obs s, input s) ≤ n * r + n * testMargin} +
      Real.exp (-(n * testMargin)) ≤ δ)
    {F : Ω → Sent n} (hF : MeasurePreserving F μ ν)
    (ho : Measurable obs) (book : Ω → Fin (layerSize n r) → Word n)
    (defaultMsg truth : Fin (layerSize n r))
    (hm : ∀ i, Measurable (fun w => book w i))
    (hs : ∀ w, book w truth = input (F w))
    (hr : ∀ i, i ≠ truth →
      μ.map (fun w => (obs (F w), book w i)) = (ν.map obs).prod π) :
    μ.real {w | m.decode defaultMsg (n * r + n * testMargin) (book w) (obs (F w)) ≠ truth} ≤ δ := by
  have hc : ((Fintype.card (Fin (layerSize n r)) - 1 : ℕ) : ℝ) ≤ Real.exp (n * r) := by
    rw [Fintype.card_fin]
    exact rivalCount _
  have : IsProbabilityMeasure (ν.map obs) := Measure.isProbabilityMeasure_map ho.aemeasurable
  have bound := m.stageError (t := n * testMargin) μ (ν.map obs) defaultMsg truth book
    (fun w => obs (F w)) (ho.comp hF.measurable) hm hr hc
  simp_rw [hs] at bound
  exact bound.trans ((add_le_add
    (pullBound hF {s | m.score (obs s, input s) ≤ n * r + n * testMargin}) le_rfl).trans h)

private abbrev TrialBooks (n : ℕ) :=
  BookPair n (layerSize n rateC1) (layerSize n rateP1) (layerSize n rateC2) (layerSize n rateP2)

private def leftLayers (w : TrialBooks n) : Layers n (layerSize n rateC1) (layerSize n rateP1) :=
  ⟨w.1.1, w.1.2⟩

private def rightLayers (w : TrialBooks n) : Layers n (layerSize n rateC2) (layerSize n rateP2) :=
  ⟨w.2.1, w.2.2⟩

private def threshold (n : ℕ) (r : ℝ) : ℝ := n * r + n * testMargin

private def defaultIndex (n : ℕ) (r : ℝ) : Fin (layerSize n r) :=
  ⟨0, layerSize_pos n r⟩

/-- Both senders use one independent collection of four books. All six
metrics and thresholds are fixed before the transmitted indices are known.
The same common book occurs twice, at its own rate for both receivers. -/
theorem channelTrial {c p d q : Measure (Word n)} [IsProbabilityMeasure c]
    [IsProbabilityMeasure p] [IsProbabilityMeasure d] [IsProbabilityMeasure q]
    {a b P₁ P₂ δ : ℝ} (h : TrialTails c p d q a b P₁ P₂ δ) :
    uniformTrial n a b P₁ P₂ δ := by
  obtain ⟨m11, h11⟩ := h.own1
  obtain ⟨m21, h21⟩ := h.other1
  obtain ⟨m1, h1⟩ := h.last1
  obtain ⟨m22, h22⟩ := h.own2
  obtain ⟨m12, h12⟩ := h.other2
  obtain ⟨m2, h2⟩ := h.last2
  let μ : Measure (TrialBooks n) := bookLaw _ _ _ _ c p d q
  let rx1 (w : TrialBooks n) := Stages.ofLikelihood (leftLayers w) (rightLayers w)
    m11 m21 m1 (threshold n rateC1) (threshold n rateC2) (threshold n rateP1)
    (defaultIndex n rateC1) (defaultIndex n rateC2) (defaultIndex n rateP1)
  let rx2 (w : TrialBooks n) := Stages.ofLikelihood (rightLayers w) (leftLayers w)
    m22 m12 m2 (threshold n rateC2) (threshold n rateC1) (threshold n rateP2)
    (defaultIndex n rateC2) (defaultIndex n rateC1) (defaultIndex n rateP2)
  refine ⟨TrialBooks n, inferInstance, μ, inferInstance, leftLayers, rightLayers, rx1, rx2,
    ?_, ?_, ?_, ?_⟩
  · intro i
    exact (pullBound (bookSender1 c p d q (D := layerSize n rateC2) (Q := layerSize n rateP2) i)
      {w | n * P₁ < energy (w.1 + w.2)}).trans h.power1
  · intro j
    exact (pullBound (bookSender2 c p d q (C := layerSize n rateC1) (P := layerSize n rateP1) j)
      {w | n * P₂ < energy (w.1 + w.2)}).trans h.power2
  · intro i j k
    have hF := transmitted_law c p d q (pairNoise n) i j
    fin_cases k
    · exact testBook (obs := obsOwn1 a) (input := fun s => s.1.1.1)
        (r := rateC1) m11 h11 hF (obsOwn1_measurable a)
        (fun w => w.1.1.1) (defaultIndex n rateC1) i.1
        (fun _ => by fun_prop) (fun _ => rfl)
        (fun _ hr => rivalOwn1 c p d q (pairNoise n) i j a hr)
    · exact testBook (obs := obsOther1 a) (input := fun s => s.1.2.1)
        (r := rateC2) m21 h21 hF (obsOther1_measurable a)
        (fun w => w.1.2.1) (defaultIndex n rateC2) j.1
        (fun _ => by fun_prop) (fun _ => rfl)
        (fun _ hr => rivalOther1 c p d q (pairNoise n) i j a hr)
    · exact testBook (obs := obsLast1 a) (input := fun s => s.1.1.2)
        (r := rateP1) m1 h1 hF (obsLast1_measurable a)
        (fun w => w.1.1.2) (defaultIndex n rateP1) i.2
        (fun _ => by fun_prop) (fun _ => rfl)
        (fun _ hr => rivalLast1 c p d q (pairNoise n) i j a hr)
  · intro i j k
    have hF := transmitted_law c p d q (pairNoise n) i j
    fin_cases k
    · exact testBook (obs := obsOwn2 b) (input := fun s => s.1.2.1)
        (r := rateC2) m22 h22 hF (obsOwn2_measurable b)
        (fun w => w.1.2.1) (defaultIndex n rateC2) j.1
        (fun _ => by fun_prop) (fun _ => rfl)
        (fun _ hr => rivalOwn2 c p d q (pairNoise n) i j b hr)
    · exact testBook (obs := obsOther2 b) (input := fun s => s.1.1.1)
        (r := rateC1) m12 h12 hF (obsOther2_measurable b)
        (fun w => w.1.1.1) (defaultIndex n rateC1) i.1
        (fun _ => by fun_prop) (fun _ => rfl)
        (fun _ hr => rivalOther2 c p d q (pairNoise n) i j b hr)
    · exact testBook (obs := obsLast2 b) (input := fun s => s.1.2.2)
        (r := rateP2) m2 h2 hF (obsLast2_measurable b)
        (fun w => w.1.2.2) (defaultIndex n rateP2) j.2
        (fun _ => by fun_prop) (fun _ => rfl)
        (fun _ hr => rivalLast2 c p d q (pairNoise n) i j b hr)

end
end Noiseberg.Coding

end TrialAssembly

section LayerPowerBase

open MeasureTheory
open scoped ENNReal

namespace Noiseberg.Coding

/-- Energy is measured after superposing the two independent layers. -/
noncomputable def pairEnergy (x : ℝ × ℝ) : ℝ := (x.1 + x.2) ^ 2

theorem pairEnergy_measurable : Measurable pairEnergy :=
  (measurable_fst.add measurable_snd).pow_const 2

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem pairEnergy_memLp (hx : MemLp id 4 μ) (hy : MemLp id 4 ν) :
    MemLp pairEnergy 2 (μ.prod ν) := by
  have : ENNReal.HolderTriple 4 4 2 := by
    constructor
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  have h : MemLp (fun x : ℝ × ℝ => x.1 + x.2) 4 (μ.prod ν) :=
    (hx.comp_fst ν).add (hy.comp_snd μ)
  unfold pairEnergy
  simp only [sq]
  exact h.mul' h

theorem pairEnergy_integral (hx : MemLp id 4 μ) (hy : MemLp id 4 ν)
    (hz : (∫ x, x ∂μ) = 0) :
    (∫ t, pairEnergy t ∂μ.prod ν) = (∫ x, x ^ 2 ∂μ) + (∫ y, y ^ 2 ∂ν) := by
  have h1 : MemLp (fun t : ℝ × ℝ => t.1) 2 (μ.prod ν) :=
    (hx.comp_fst ν).mono_exponent (by norm_num)
  have h2 : MemLp (fun t : ℝ × ℝ => t.2) 2 (μ.prod ν) :=
    (hy.comp_snd μ).mono_exponent (by norm_num)
  have h12 : Integrable (fun t : ℝ × ℝ => t.1 * t.2) (μ.prod ν) := h1.integrable_mul h2
  have he : pairEnergy = fun t : ℝ × ℝ => (t.1 ^ 2 + t.2 ^ 2) + 2 * (t.1 * t.2) := by
    funext t
    unfold pairEnergy
    ring
  have hsq : Integrable (fun t : ℝ × ℝ => t.1 ^ 2 + t.2 ^ 2) (μ.prod ν) :=
    h1.integrable_sq.add h2.integrable_sq
  rw [he, integral_add hsq (h12.const_mul 2),
    integral_add h1.integrable_sq h2.integrable_sq, integral_const_mul,
    integral_prod_mul (fun x : ℝ => x) (fun y : ℝ => y), hz,
    integral_fun_fst (fun x : ℝ => x ^ 2), integral_fun_snd (fun y : ℝ => y ^ 2)]
  simp

end Noiseberg.Coding

end LayerPowerBase

section LayerPowerMoments

/-! Scale the standardized input moments, then superpose the independent layers. -/
open MeasureTheory Noiseberg.States

namespace Noiseberg.Coding
noncomputable section

theorem layerLaw_moments (s : Phase) (r : Rx) {t : ℚ × ℚ}
    (ht : t ∈ levels s r) (hp : 0 ≤ t.1) :
    MemLp id 4 (layerLaw t) ∧ (∫ x, x ∂layerLaw t) = 0 ∧
      (∫ x, x ^ 2 ∂layerLaw t) = (t.1 : ℝ) := by
  have h := input_layer_nonneg s r ht
  have hm : Measurable (fun x : ℝ => Real.sqrt t.1 * x) := measurable_const.mul measurable_id
  unfold layerLaw
  refine ⟨?_, ?_, ?_⟩
  · exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable hm.aemeasurable).mpr
      ((inputLaw_memLp_four t.2 h).const_mul _)
  · rw [integral_map (f := fun x : ℝ => x) hm.aemeasurable measurable_id.aestronglyMeasurable]
    rw [integral_const_mul, inputLaw_mean _ h, mul_zero]
  · rw [integral_map (f := fun x : ℝ => x ^ 2) hm.aemeasurable (measurable_id.pow_const 2).aestronglyMeasurable]
    simp only [mul_pow, integral_const_mul, inputLaw_secondMoment _ h, mul_one]
    exact Real.sq_sqrt (by exact_mod_cast hp)

abbrev layerPair (r : Rx) (s : Option Phase) := (commonLaw r s).prod (privateLaw r s)

theorem layerPair_moments (r : Rx) (s : Option Phase) :
    MemLp pairEnergy 2 (layerPair r s) ∧
      (∫ t, pairEnergy t ∂layerPair r s) = phaseValue (phasePower r) s := by
  have h : MemLp id 4 (commonLaw r s) ∧ MemLp id 4 (privateLaw r s) ∧
      (∫ x, x ∂commonLaw r s) = 0 ∧
      (∫ x, x ^ 2 ∂commonLaw r s) + (∫ x, x ^ 2 ∂privateLaw r s) =
        phaseValue (phasePower r) s := by
    cases s with
    | none =>
      have hd : MemLp id 4 (Measure.dirac (0 : ℝ)) :=
        (memLp_congr_ae (ae_eq_dirac (a := (0 : ℝ)) id)).mpr (memLp_const (0 : ℝ))
      exact ⟨hd, hd, by simp [commonLaw], by simp [commonLaw, privateLaw, phaseValue]⟩
    | some s =>
      obtain ⟨hc, hz, hc2⟩ := layerLaw_moments s r (t := common s r)
        (by simp [levels]) (layer_nonneg s r).1
      obtain ⟨hp, _, hp2⟩ := layerLaw_moments s r (t := privateLayer s r)
        (by simp [levels]) (layer_nonneg s r).2
      exact ⟨hc, hp, hz, by simp only [commonLaw, privateLaw, hc2, hp2,
        phaseValue, phasePower, power, Rat.cast_add]⟩
  obtain ⟨hx, hy, hz, hm⟩ := h
  exact ⟨pairEnergy_memLp hx hy, (pairEnergy_integral hx hy hz).trans hm⟩

end
end Noiseberg.Coding

end LayerPowerMoments

section LayerPowerTail

/-! A single variance bound covers all four coordinate types at every block length. -/
open MeasureTheory ProbabilityTheory Noiseberg.States

namespace Noiseberg.Coding
noncomputable section

def energyVarianceBound (r : Rx) : ℝ :=
  ∑ s : Option Phase, variance pairEnergy (layerPair r s)

theorem energyVarianceBound_nonneg (r : Rx) : 0 ≤ energyVarianceBound r :=
  Finset.sum_nonneg fun _ _ => variance_nonneg _ _

theorem layerCoord (r : Rx) {n : ℕ} (i : Fin n) :
    MeasurePreserving (pairCoord i) ((commonWordLaw r n).prod (privateWordLaw r n))
      (layerPair r (phaseAt i)) :=
  pairCoord_measPreserving (fun t => commonLaw r (phaseAt t))
    (fun t => privateLaw r (phaseAt t)) i

set_option maxHeartbeats 600000 in
theorem energyTail_layers (r : Rx) {n : ℕ} (hn : 0 < n) :
    EnergyTail (commonWordLaw r n) (privateWordLaw r n) (budget r)
      (trialBound n (energyVarianceBound r)) := by
  refine EnergyTail.of_coordinates (u := commonWordLaw r n) (v := privateWordLaw r n)
    (power := budget r) (V := energyVarianceBound r) hn ?_ ?_ ?_ ?_
  · intro i
    have h := (layerPair_moments r (phaseAt i)).1.comp_measurePreserving (layerCoord r i)
    exact h
  · have h := pairStat_indep (n := n) (fun t => commonLaw r (phaseAt t))
      (fun t => privateLaw r (phaseAt t)) (fun _ => pairEnergy) (fun _ => pairEnergy_measurable)
    exact h
  · refine lt_of_eq_of_lt (congrArg (· + (n : ℝ) * testMargin) ?_) (scheduled_power_gap r hn)
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := layerCoord r i
    refine Eq.trans ?_ (layerPair_moments r (phaseAt i)).2
    rw [← h.map_eq, integral_map h.aemeasurable pairEnergy_measurable.aestronglyMeasurable]
    rfl
  · calc
      _ ≤ ∑ _i : Fin n, energyVarianceBound r := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact ((layerCoord r i).variance_fun_comp pairEnergy_measurable.aemeasurable).trans_le
          (Finset.single_le_sum (f := fun s => variance pairEnergy (layerPair r s))
            (fun _ _ => variance_nonneg _ _) (Finset.mem_univ (phaseAt i)))
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end
end Noiseberg.Coding

end LayerPowerTail

section Trials

namespace Noiseberg.Coding
open MeasureTheory States
noncomputable section

theorem active_exists (a : ℝ) (ha : a ^ 2 = 1 / 2) (r : Rx) (k : Fin 3) (s : Phase) :
    MetricExists a r k (some s) := by
  obtain ⟨hx, hy, hr, hi⟩ := physical_stage s r a ha (idx k) k.isLt
  have mx := physicalInput_measurable r (idx k)
  have my := physicalObs_measurable a r k.val
  let f : ℝ → ℝ := fun x => physicalGain a (idx k) * x
  have mf : Measurable f := measurable_id.const_mul _
  refine ⟨stageMetric s r k.val _ f mf, ?_,
    stageMetric_score_mean s r k.val _ f mf mx my hx hy hr hi⟩
  exact (Likelihood.score_measurable _).comp (my.prodMk mx)

theorem trials (a : ℝ) (ha : a ^ 2 = 1 / 2) :
    ∃ V : ℝ, ∀ n, HasMargins n → uniformTrial n a a 512000 6400 (trialBound n V) := by
  obtain ⟨V, hV⟩ := combine_tests a (active_exists a ha) energyVarianceBound
    (fun r _ hn => energyTail_layers r hn)
  exact ⟨V, fun n hn => channelTrial (hV n hn)⟩

end
end Noiseberg.Coding

end Trials

open Noiseberg OMA.S_itp_gaussian_interference_channel

theorem OMA.disproof : ¬ (type_of% @OMA.S_itp_gaussian_interference_channel.main) := by
  intro heq
  let a : ℝ := Real.sqrt (1 / 2)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  let r := (rateC1 + rateP1) / Real.log 2
  let s := (rateC2 + rateP2) / Real.log 2
  obtain ⟨V, h⟩ := Noiseberg.Coding.trials a ha2
  have hcode : InGaussianICAchievable a a 512000 6400 r s :=
    Noiseberg.Coding.achievable_of_trials (V := V) (by norm_num) (by norm_num)
      (Noiseberg.Coding.eventually_margins.mono h)
  have hp : (r, s) ∈ closure {p : ℝ × ℝ | InGaussianICAchievable a a 512000 6400 p.1 p.2} :=
    subset_closure (show (r, s) ∈ {p : ℝ × ℝ | InGaussianICAchievable a a 512000 6400 p.1 p.2}
      from hcode)
  rw [heq a a 512000 6400 ha ha (by norm_num) (by norm_num)] at hp
  have hub : r + s ≤ gaussianCeiling / Real.log 2 := gaussian_upper ha2 ha2 hp
  exact sender_rates_bits.not_ge hub
