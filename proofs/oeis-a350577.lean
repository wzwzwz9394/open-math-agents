import OMAStatements.S_oeis_a350577
import Mathlib

/-!
# A350577

取 q = 2^(n+3)。固定足够大的 B，在 q^B 与 q^(3B²) 之间以 (log p)³/p 为权重。
下文将 Pollack 的筛法估计推广至任意可逆剩余类。二次矩界保证至多有一个
非主特征的归一化系数绝对值超过 3/4。这个特征若存在，必为实特征。
模 q 的非平凡实特征在 3 或 5 上取值 −1，因此可从 −1、−3、−5 中选取
一个剩余类，使该特征对三次矩的贡献非负。由此得到所选类的素数权重下界。

所选类中每个素数的最低 n+3 位满足后缀条件，且 1 的个数至少比 0 多 n。
若其高位 m 使后缀条件失效，则 cost t (Nat.digits 2 m) 至少为 t^n。
按奇偶递推估计加权和，选取略大于 1 的 t，使坏后缀的总权重小于上述下界。
相关证明见 selectResidue、abundant、totalCharge、chooseWidth 和 finish。
-/

/-!
The sieve, cubic identity and energy estimates below are adapted from
@Dub1n's proof of Erdos456.erdos_456.variants.linniks_theorem in
lefttosolve2/open-math-agents (blob aa6bb14810093e8f1f2dbdf3c2b5d220807f0a6b).
The residue is generalized to an arbitrary unit, and the conclusion is
a weighted lower bound. Original credits and license follow.
-/
/-
Submitted for Gabe (Dub1n), the campaign owner.
The campaign portions are licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0).
The two incorporated Mertens proof sections by Thomas Lince retain their
original MIT notices and source credits; the campaign's extensions are separate.

This formalizes the residue-one case of Yuri Linnik's theorem, following
Paul Pollack's The Missing Lin(ni)k and the determinant method of R. van Dijk.
The catalogue statement is from the Formal Conjectures authors; the proof
uses Mathlib, with thanks to its contributors.

Lean proof development, integration, and checker repair used substantial
AI-agent work, including OpenAI GPT-6.2-sol via ChatGPT subscription.
This is a known result, not a claim of first Lean formalization.
-/

section

/-! # AA weighted join offline replay -/

section

open Finset
open scoped BigOperators

namespace LaneAA

noncomputable section

def countPrefix (g : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, g i

theorem abelSigned (k g : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range (n + 1), k i * g i) =
      k n * countPrefix g (n + 1) +
      ∑ i ∈ range n, (k i - k (i + 1)) * countPrefix g (i + 1) := by
  have h := sum_range_by_parts k g (n + 1)
  simp only [Nat.add_sub_cancel, smul_eq_mul] at h
  rw [h, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  exact sum_congr rfl fun i _ ↦ by unfold countPrefix; ring

theorem abelBudget (k g E : ℕ → ℝ) (n : ℕ)
    (h : ∀ j ≤ n, |countPrefix g (j + 1)| ≤ E j) :
    |∑ i ∈ range (n + 1), k i * g i| ≤
      |k n| * E n + ∑ i ∈ range n, |k i - k (i + 1)| * E i := by
  rw [abelSigned]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h n le_rfl) (abs_nonneg _)
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h i (Nat.le_of_lt (mem_range.mp hi))) (abs_nonneg _)

/-- `i` indexes the positive integer `i+1`; `hit` is the unit-class indicator. -/
def centered (rough hit : ℕ → Bool) (φ : ℝ) (i : ℕ) : ℝ :=
  if rough (i + 1) then (if hit (i + 1) then 1 else 0) - 1 / φ else 0

theorem centeredPrefix (rough hit : ℕ → Bool) (φ : ℝ) (n : ℕ) :
    countPrefix (centered rough hit φ) n =
      ((range n).filter (fun i ↦ rough (i + 1) = true ∧ hit (i + 1) = true)).card -
      ((range n).filter (fun i ↦ rough (i + 1) = true)).card / φ := by
  classical
  simp only [countPrefix, card_eq_sum_ones, Nat.cast_sum, div_eq_mul_inv,
    sum_mul, sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  cases hr : rough (i + 1) <;> cases hh : hit (i + 1) <;> simp [centered, hr, hh]

def logSqWeight (i : ℕ) : ℝ :=
  Real.log (i + 1 : ℕ) ^ 2 / (i + 1 : ℕ)

theorem logSqWeight_nonneg (i : ℕ) : 0 ≤ logSqWeight i :=
  div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

def roughH (rough hit : ℕ → Bool) (φ : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range (n + 1), logSqWeight i * centered rough hit φ i

/-- N's `H_c(n+1)`, bounded by endpoint and gap costs from centered counts. -/
theorem roughH_le (rough hit : ℕ → Bool) (φ : ℝ) (n : ℕ) (E : ℕ → ℝ)
    (h : ∀ j ≤ n, |countPrefix (centered rough hit φ) (j + 1)| ≤ E j) :
    |roughH rough hit φ n| ≤ logSqWeight n * E n +
      ∑ i ∈ range n, |logSqWeight i - logSqWeight (i + 1)| * E i := by
  simpa only [roughH, abs_of_nonneg (logSqWeight_nonneg n)] using
    abelBudget logSqWeight (centered rough hit φ) E n h

/-- The coefficient `μ(d)/d` is signed: bound it in absolute value, never
multiply an upper bound on `H` by a potentially negative coefficient. -/
theorem roughM_le (D : Finset ℕ) (μ H : ℕ → ℝ) (C : ℝ)
    (hD : ∀ d ∈ D, |μ d| ≤ 1 ∧ |H d| ≤ C) :
    |∑ d ∈ D, (μ d / d) * H d| ≤ C * ∑ d ∈ D, (1 : ℝ) / d := by
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd ↦ ?_)
  rw [abs_mul, abs_div, show |(d : ℝ)| = d from abs_of_nonneg (Nat.cast_nonneg d),
    mul_comm C]
  exact mul_le_mul (div_le_div_of_nonneg_right (hD d hd).1 (Nat.cast_nonneg d))
    (hD d hd).2 (abs_nonneg _) (div_nonneg zero_le_one (Nat.cast_nonneg d))

/-- On a grid of positive, increasing log-coordinates, this is `J_c`
once the step cumulative `Q_c` has been split into cells and the smooth
main term integrated. `a` is the single-prime `log p / p` mass per node,
and `pair` the ordered-pair increment. -/
def finiteJ (ℓ a pair : ℕ → ℝ) (φ : ℝ) (n : ℕ) : ℝ :=
  let g := fun i ↦ ℓ i * a i + pair i
  countPrefix g (n + 1) / ℓ n +
    (∑ i ∈ range n, (1 / ℓ i - 1 / ℓ (i + 1)) * countPrefix g (i + 1)) -
    (2 * ℓ n - ℓ 0) / φ

theorem single_le_finiteJ (ℓ a pair : ℕ → ℝ) (φ : ℝ) (n : ℕ)
    (hℓ : ∀ i ≤ n, 0 < ℓ i) (hp : ∀ i ≤ n, 0 ≤ pair i) :
    (∑ i ∈ range (n + 1), a i) ≤ (2 * ℓ n - ℓ 0) / φ + finiteJ ℓ a pair φ n := by
  have h := abelSigned (fun i ↦ 1 / ℓ i) (fun i ↦ ℓ i * a i + pair i) n
  have he : (2 * ℓ n - ℓ 0) / φ + finiteJ ℓ a pair φ n =
      ∑ i ∈ range (n + 1), (1 / ℓ i) * (ℓ i * a i + pair i) := by
    rw [h]
    unfold finiteJ
    ring
  rw [he]
  refine sum_le_sum fun i hi ↦ ?_
  have hil : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [one_div, inv_mul_eq_div]
  apply (le_div_iff₀ (hℓ i hil)).2
  linarith only [hp i hil]

theorem aggregateEnergy {ι : Type*} (s : Finset ι) (w J : ι → ℝ)
    (φ L m ε : ℝ) (hφ : 0 < φ) (hL : 0 < L) (hm : 0 < m)
    (hw : ∀ c ∈ s, 0 ≤ w c) (hs : ∑ c ∈ s, w c = m)
    (hc : ∀ c ∈ s, L * w c ≤ (2 * L - ε) / φ + J c) :
    φ * (∑ c ∈ s, w c ^ 2) / m ^ 2 - 1 ≤
      ((2 - ε / L) + (φ / L) * ∑ c ∈ s, (w c / m) * J c) / m - 1 := by
  apply sub_le_sub_right
  have h := sum_le_sum (s := s) fun c hc' ↦
    mul_le_mul_of_nonneg_left (hc c hc') (hw c hc')
  simp_rw [mul_add, sum_add_distrib, ← sum_mul] at h
  have hl : (∑ c ∈ s, w c * (L * w c)) = L * ∑ c ∈ s, w c ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun c _ ↦ by ring
  rw [hl, hs] at h
  have hj : (∑ c ∈ s, w c / m * J c) = (∑ c ∈ s, w c * J c) / m := by
    rw [div_eq_mul_inv, sum_mul]
    exact sum_congr rfl fun c _ ↦ by rw [div_eq_mul_inv]; ring
  rw [hj]
  apply (le_div_iff₀ hm).2
  calc
    (φ * ∑ c ∈ s, w c ^ 2) / m ^ 2 * m =
        (φ / (L * m)) * (L * ∑ c ∈ s, w c ^ 2) := by field_simp
    _ ≤ (φ / (L * m)) * (m * ((2 * L - ε) / φ) + ∑ c ∈ s, w c * J c) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp

def energyKernel (ℓ : ℕ → ℝ) (i : ℕ) : ℝ := 1 / ℓ i - 1 / ℓ (i + 1)

theorem finiteJ_le (ℓ a pair B : ℕ → ℝ) (φ : ℝ) (n : ℕ)
    (hφ : 0 < φ) (hℓ : ∀ i ≤ n, 0 < ℓ i)
    (hmono : ∀ i < n, ℓ i ≤ ℓ (i + 1))
    (hQ : ∀ i ≤ n,
      countPrefix (fun j ↦ ℓ j * a j + pair j) (i + 1) - ℓ i ^ 2 / φ ≤ B i) :
    finiteJ ℓ a pair φ n ≤ B n / ℓ n + ∑ i ∈ range n, energyKernel ℓ i * B i := by
  have hend := hℓ n le_rfl
  have hend' : (ℓ n ^ 2 / φ) / ℓ n = ℓ n / φ := by field_simp
  have htop := div_le_div_of_nonneg_right (hQ n le_rfl) hend.le
  rw [sub_div, hend'] at htop
  have hcell : ∀ i < n,
      energyKernel ℓ i * countPrefix (fun j ↦ ℓ j * a j + pair j) (i + 1) ≤
        energyKernel ℓ i * B i + (ℓ (i + 1) - ℓ i) / φ := by
    intro i hi
    have hx := hℓ i hi.le
    have hy := hℓ (i + 1) (Nat.succ_le_of_lt hi)
    have hgap : 0 ≤ ℓ (i + 1) - ℓ i := sub_nonneg.mpr (hmono i hi)
    have hk : 0 ≤ energyKernel ℓ i :=
      sub_nonneg.mpr (one_div_le_one_div_of_le hx (hmono i hi))
    have hr : energyKernel ℓ i * (ℓ i ^ 2 / φ) =
        ((ℓ (i + 1) - ℓ i) / φ) * (ℓ i / ℓ (i + 1)) := by
      unfold energyKernel
      field_simp
    have hb := mul_le_mul_of_nonneg_left (hQ i hi.le) hk
    rw [mul_sub, hr] at hb
    have hm := mul_le_mul_of_nonneg_left ((div_le_one hy).2 (hmono i hi))
      (div_nonneg hgap hφ.le)
    rw [mul_one] at hm
    linarith only [hb, hm]
  have hsum := sum_le_sum (s := range n) fun i hi ↦ hcell i (mem_range.mp hi)
  rw [sum_add_distrib] at hsum
  have htel : ∀ m : ℕ, (∑ i ∈ range m, (ℓ (i + 1) - ℓ i) / φ) = (ℓ m - ℓ 0) / φ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; ring
  rw [htel, sub_div] at hsum
  unfold finiteJ
  change countPrefix (fun j ↦ ℓ j * a j + pair j) (n + 1) / ℓ n +
    (∑ i ∈ range n, energyKernel ℓ i * countPrefix (fun j ↦ ℓ j * a j + pair j) (i + 1)) -
      (2 * ℓ n - ℓ 0) / φ ≤ _
  rw [sub_div, mul_div_assoc]
  linarith only [htop, hsum]

/-- The residual comparison is an explicit input. It is not a Selberg identity. -/
theorem residual_le_of_roughM (D : Finset ℕ) (μ H : ℕ → ℝ) (C R err : ℝ)
    (hD : ∀ d ∈ D, |μ d| ≤ 1 ∧ |H d| ≤ C)
    (hR : R - (∑ d ∈ D, (μ d / d) * H d) ≤ err) :
    R ≤ C * ∑ d ∈ D, (1 : ℝ) / d + err := by
  have hm := (le_abs_self _).trans (roughM_le D μ H C hD)
  linarith only [hR, hm]

theorem energyThreshold (E A m b : ℝ) (hm : 127 / 128 ≤ m) (hb : 0 ≤ b)
    (hA : A ≤ 1 / 32) (hE : E ≤ (2 - b + A) / m - 1) : E ≤ 17 / 16 := by
  have hm' : 0 < m := by linarith
  refine hE.trans (sub_le_iff_le_add.mpr ((div_le_iff₀ hm').mpr ?_))
  linarith only [hm, hb, hA]

end
end LaneAA

-- Audit only
-- Replay after the existing RoughProjection.lean (see weighted-variation.md).
namespace LaneAA.WeightedVariation

open Real Finset

noncomputable section

def w (t : ℝ) : ℝ := t ^ 2 * exp (-t)

def moment (a t : ℝ) : ℝ :=
  -(t ^ 2 / a + (2 / a ^ 2 + 2 / a) * t + (2 / a ^ 3 + 2 / a ^ 2)) *
    exp (-(a * t))

def polynomial (t : ℝ) : ℝ := t ^ 3 / 3 + t ^ 2

private theorem dw (t : ℝ) :
    HasDerivAt w ((2 * t - t ^ 2) * exp (-t)) t := by
  unfold w
  have h := (hasDerivAt_pow 2 t).mul ((Real.hasDerivAt_exp (-t)).comp t
    (hasDerivAt_id t).neg)
  exact h.congr_deriv (by simp; ring)

private theorem dm {a : ℝ} (ha : a ≠ 0) (t : ℝ) :
    HasDerivAt (moment a) ((t ^ 2 + 2 * t) * exp (-(a * t))) t := by
  unfold moment
  have h := (((((hasDerivAt_pow 2 t).div_const a).add
    ((hasDerivAt_id t).const_mul (2 / a ^ 2 + 2 / a))).add_const
    (2 / a ^ 3 + 2 / a ^ 2)).neg.mul
    ((Real.hasDerivAt_exp (-(a * t))).comp t
      ((hasDerivAt_id t).const_mul a).neg))
  exact h.congr_deriv (by simp; field_simp; ring)

private theorem dp (t : ℝ) :
    HasDerivAt polynomial (t ^ 2 + 2 * t) t := by
  unfold polynomial
  exact (((hasDerivAt_pow 3 t).div_const 3).add (hasDerivAt_pow 2 t)).congr_deriv
    (by norm_num)

private theorem monoOn {f g : ℝ → ℝ} {b c : ℝ}
    (h : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t ∈ Set.Icc b c, 0 ≤ g t) :
    MonotoneOn f (Set.Icc b c) :=
  monotoneOn_of_deriv_nonneg (convex_Icc b c)
    (fun t _ ↦ (h t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (h t).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by rw [(h t).deriv]; exact hg t (interior_subset ht))

theorem cell {a b c : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (hbc : b ≤ c)
    {F : ℝ → ℝ} (hF : ∀ t, HasDerivAt F ((t ^ 2 + 2 * t) * exp (-(a * t))) t) :
    |w b - w c| * exp ((1 - a) * b) ≤ F c - F b := by
  let k := exp ((1 - a) * b)
  have hk : 0 ≤ k := (exp_pos _).le
  have hdom (t : ℝ) (ht : t ∈ Set.Icc b c) :
      k * |(2 * t - t ^ 2) * exp (-t)| ≤ (t ^ 2 + 2 * t) * exp (-(a * t)) := by
    have ht0 := hb.trans ht.1
    have hp : |2 * t - t ^ 2| ≤ t ^ 2 + 2 * t :=
      abs_le.mpr ⟨by nlinarith, by nlinarith [sq_nonneg t]⟩
    have he : k * exp (-t) ≤ exp (-(a * t)) := by
      dsimp [k]
      rw [← exp_add]
      apply exp_le_exp.mpr
      nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr ht.1)]
    rw [abs_mul, abs_of_pos (exp_pos _)]
    calc
      k * (|2 * t - t ^ 2| * exp (-t)) = |2 * t - t ^ 2| * (k * exp (-t)) := by ring
      _ ≤ _ := mul_le_mul hp he (by positivity) (by positivity)
  have hp := monoOn (b := b) (c := c) (fun t ↦ (hF t).add ((dw t).const_mul k))
    (fun t ht ↦ by
      have h := mul_le_mul_of_nonneg_left (neg_abs_le ((2*t-t^2)*exp (-t))) hk
      linarith only [hdom t ht, h])
  have hm := monoOn (b := b) (c := c) (fun t ↦ (hF t).sub ((dw t).const_mul k))
    (fun t ht ↦ by
      have h := mul_le_mul_of_nonneg_left (le_abs_self ((2*t-t^2)*exp (-t))) hk
      linarith only [hdom t ht, h])
  have p := hp (Set.left_mem_Icc.mpr hbc) (Set.right_mem_Icc.mpr hbc) hbc
  have m := hm (Set.left_mem_Icc.mpr hbc) (Set.right_mem_Icc.mpr hbc) hbc
  change F b + k * w b ≤ F c + k * w c at p
  change F b - k * w b ≤ F c - k * w c at m
  change |w b - w c| * k ≤ _
  rw [← abs_of_nonneg hk, ← abs_mul, abs_le]
  exact ⟨by linarith only [m], by linarith only [p]⟩

theorem momentCell {a b c : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (hb : 0 ≤ b) (hbc : b ≤ c) :
    |w b - w c| * exp ((1 - a) * b) ≤ moment a c - moment a b :=
  cell ha' hb hbc (dm ha.ne')

theorem momentBudget {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    moment a t - moment a 0 ≤ 2 / a ^ 3 + 2 / a ^ 2 := by
  have hm : moment a t ≤ 0 := by
    unfold moment
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (exp_pos _).le
  simp [moment] at hm ⊢
  linarith only [hm]

theorem largeEndpoint {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    w t * exp ((1 - a) * t) ≤ 2 / a ^ 2 := by
  have h := Real.pow_div_factorial_le_exp (x := a*t) (mul_nonneg ha.le ht) 2
  norm_num [Nat.factorial] at h
  have h' := mul_le_mul_of_nonneg_right h (exp_pos (-(a*t))).le
  rw [← exp_add, add_neg_cancel, exp_zero] at h'
  unfold w
  rw [mul_assoc, ← exp_add, show -t + (1-a)*t = -(a*t) by ring]
  apply (le_div_iff₀ (by positivity : 0 < a ^ 2)).2
  nlinarith only [h']

private theorem middleCell {b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) :
    |w b - w c| * exp b ≤ polynomial c - polynomial b := by
  simpa using cell (a := 0) zero_le_one hb hbc (F := polynomial)
    (fun t ↦ by simpa using dp t)

private theorem polyMono : MonotoneOn polynomial (Set.Ici 0) :=
  monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ ↦ (dp t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (dp t).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      have h : 0 ≤ t := interior_subset ht
      rw [(dp t).deriv]
      positivity)

private theorem momentMono {a : ℝ} (ha : 0 < a) :
    MonotoneOn (moment a) (Set.Ici 0) :=
  monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ ↦ (dm ha.ne' t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (dm ha.ne' t).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      have h : 0 ≤ t := interior_subset ht
      rw [(dm ha.ne' t).deriv]
      positivity)

def x (i : ℕ) : ℝ := (i : ℝ) + 1
def t (i : ℕ) : ℝ := log (x i)

private theorem x_pos (i : ℕ) : 0 < x i := by unfold x; positivity
private theorem t_nonneg (i : ℕ) : 0 ≤ t i := by
  apply log_nonneg
  unfold x
  linarith only [Nat.cast_nonneg (α := ℝ) i]

private theorem t_mono : Monotone t := by
  intro i j hij
  apply log_le_log (x_pos i)
  unfold x
  exact add_le_add_left (Nat.cast_le.mpr hij) 1

private theorem weight_eq (i : ℕ) : logSqWeight i = w (t i) := by
  simp [logSqWeight, w, t, x, exp_neg, exp_log (by positivity : 0 < (i : ℝ) + 1),
    div_eq_mul_inv]

private theorem exp_t (i : ℕ) : exp (t i) = x i := exp_log (x_pos i)

private theorem exp_power (a : ℝ) (i : ℕ) :
    exp ((1 - a) * t i) = x i ^ (1 - a) := by
  rw [Real.rpow_def_of_pos (x_pos i), mul_comm]
  rfl

private theorem telescope (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, (f (i+1) - f i)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

def envelope (z T a A B : ℝ) (i : ℕ) : ℝ :=
  if x i ≤ z then 0 else if x i < T then A * x i else B * x i ^ (1 - a)

/-- Separate checked bounds for the moving endpoint and the sum of gap costs. -/
theorem piecewiseCosts {z T a A B L : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hcut : ∀ i, x i < T → t (i+1) ≤ L) (n : ℕ) :
    logSqWeight n * envelope z T a A B n ≤ A * L^2 + B * (2 / a^2) ∧
    (∑ i ∈ range n, |logSqWeight i - logSqWeight (i+1)| *
      envelope z T a A B i) ≤ A * polynomial L + B * (2/a^3 + 2/a^2) := by
  constructor
  · rw [weight_eq, envelope]
    split_ifs with hz hT
    · simp; positivity
    · have hn := (t_mono (Nat.le_succ n)).trans (hcut n hT)
      rw [← exp_t, show w (t n) * (A * exp (t n)) = A * t n ^ 2 by
        unfold w
        rw [show t n ^ 2 * exp (-(t n)) * (A * exp (t n)) =
          A * (t n ^ 2 * (exp (-(t n)) * exp (t n))) by ring,
          ← exp_add, neg_add_cancel, exp_zero, mul_one]]
      have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (t_nonneg n) hn 2) hA
      linarith only [h, show 0 ≤ B * (2 / a^2) by positivity]
    · rw [← exp_power, show w (t n) * (B * exp ((1-a)*t n)) =
        B * (w (t n) * exp ((1-a)*t n)) by ring]
      have h := mul_le_mul_of_nonneg_left (largeEndpoint ha (t_nonneg n)) hB
      linarith only [h, show 0 ≤ A * L^2 by positivity]
  · let p := fun i ↦ polynomial (min (t i) L)
    let m := fun i ↦ moment a (t i)
    have hp (i : ℕ) : 0 ≤ p (i+1) - p i :=
      sub_nonneg.mpr (polyMono (le_min (t_nonneg i) hL)
        (le_min (t_nonneg (i+1)) hL) (min_le_min_right _ (t_mono (Nat.le_succ i))))
    have hm (i : ℕ) : 0 ≤ m (i+1) - m i :=
      sub_nonneg.mpr (momentMono ha (t_nonneg i) (t_nonneg (i+1)) (t_mono (Nat.le_succ i)))
    have hcell (i : ℕ) : |logSqWeight i - logSqWeight (i+1)| * envelope z T a A B i
        ≤ A * (p (i+1) - p i) + B * (m (i+1) - m i) := by
      rw [weight_eq, weight_eq, envelope]
      split_ifs with hz hT
      · simpa only [mul_zero] using add_nonneg (mul_nonneg hA (hp i)) (mul_nonneg hB (hm i))
      · have h := hcut i hT
        have hl := (t_mono (Nat.le_succ i)).trans h
        have hc := mul_le_mul_of_nonneg_left
          (middleCell (t_nonneg i) (t_mono (Nat.le_succ i))) hA
        have hcl : p (i+1) - p i = polynomial (t (i+1)) - polynomial (t i) := by
          simp [p, min_eq_left h, min_eq_left hl]
        rw [← exp_t, hcl]
        nlinarith only [hc, mul_nonneg hB (hm i)]
      · rw [← exp_power]
        have hc := mul_le_mul_of_nonneg_left
          (momentCell ha ha' (t_nonneg i) (t_mono (Nat.le_succ i))) hB
        change _ ≤ A * (p (i+1) - p i) + B * (moment a (t (i+1)) - moment a (t i))
        nlinarith only [hc, mul_nonneg hA (hp i)]
    refine (sum_le_sum fun i _ ↦ hcell i).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, telescope, telescope]
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ hA
      have h0 : 0 ≤ p 0 := by
        have h := le_min (t_nonneg 0) hL
        unfold p polynomial
        positivity
      have hn : p n ≤ polynomial L :=
        polyMono (le_min (t_nonneg n) hL) hL (min_le_right _ _)
      linarith only [h0, hn]
    · apply mul_le_mul_of_nonneg_left _ hB
      have h0 : moment a 0 ≤ m 0 := momentMono ha (by simp) (t_nonneg 0) (t_nonneg 0)
      have hn := momentBudget ha (t_nonneg n)
      change moment a (t n) - m 0 ≤ _
      linarith only [h0, hn]

/-- The only counting input is the already truncated, piecewise prefix budget. -/
theorem weightedBound (rough hit : ℕ → Bool) (n : ℕ) {z H φ C D : ℝ}
    (hℓ : 1 ≤ log z) (hz : 0 < z) (hH : 0 ≤ H) (hφ : 0 < φ)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hprefix : ∀ i ≤ n, |countPrefix (centered rough hit φ) (i+1)| ≤
      envelope z (z ^ (4*H)) (1/(4*log z)) (C/(φ*log z)) (D/(φ*log z)) i) :
    |roughH rough hit φ n| ≤
      (C * ((4*H+1)^3/3 + 2*(4*H+1)^2) + 192*D) * (log z)^2 / φ := by
  let ℓ := log z
  let M := 4*H+1
  let a := 1/(4*ℓ)
  let T := z ^ (4*H)
  let A := C/(φ*ℓ)
  let B := D/(φ*ℓ)
  have hℓ0 : 0 < ℓ := by dsimp [ℓ]; linarith
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have ha' : a ≤ 1 := (div_le_one (by positivity)).mpr (by change 1 ≤ 4 * ℓ; linarith)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have htcut (i : ℕ) (hi : x i < T) : t (i+1) ≤ M * ℓ := by
    have hlog := log_le_log (x_pos i) hi.le
    rw [Real.log_rpow hz] at hlog
    have h2 : log 2 ≤ ℓ := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))
      linarith
    have hx : x (i+1) ≤ 2 * x i := by
      unfold x
      push_cast
      linarith only [Nat.cast_nonneg (α := ℝ) i]
    have h := log_le_log (x_pos (i+1)) hx
    rw [log_mul (by norm_num) (x_pos i).ne'] at h
    change log (x (i+1)) ≤ (4*H+1) * ℓ
    change log (x i) ≤ 4*H * ℓ at hlog
    nlinarith only [h, hlog, h2]
  obtain ⟨he, hv⟩ := piecewiseCosts (z := z) ha ha' hA hB (mul_nonneg hM hℓ0.le) htcut n
  refine (roughH_le rough hit φ n (envelope z T a A B) hprefix).trans
    ((add_le_add he hv).trans ?_)
  change A * (M*ℓ)^2 + B * (2/a^2) +
    (A * polynomial (M*ℓ) + B * (2/a^3 + 2/a^2)) ≤
      (C * (M^3/3 + 2*M^2) + 192*D) * ℓ^2 / φ
  have hℓ1 : 1 ≤ ℓ := hℓ
  have hm := mul_le_mul_of_nonneg_left hℓ1 (show 0 ≤ 6 * C * M^2 by positivity)
  have hl := mul_le_mul_of_nonneg_left hℓ1 (show 0 ≤ 192*D by positivity)
  dsimp only [A, B, a, polynomial]
  field_simp
  ring_nf at hm hl ⊢
  linarith only [hm, hl]

end
end LaneAA.WeightedVariation


end

section

namespace LaneAA.WeightedScalar

open Real

theorem largeCutoff {z j H : ℝ} (hz : 1 < z) (hj : 0 < j)
    (hT : z ^ (4 * H) ≤ j) :
    H ≤ log j / (4 * log z) ∧
      (z ^ (log j / (4 * log z))) ^ (2 : ℕ) = √j ∧
      exp (-(log j / (4 * log z))) = j ^ (-(1 / (4 * log z))) := by
  have hl := log_pos hz
  have hd : 0 < 4 * log z := by positivity
  have ht := log_le_log (rpow_pos_of_pos (by linarith : 0 < z) _) hT
  rw [log_rpow (by linarith : 0 < z)] at ht
  refine ⟨(le_div_iff₀ hd).2 (by linarith), ?_, ?_⟩
  · rw [← rpow_mul_natCast (by linarith : 0 ≤ z), sqrt_eq_rpow,
      rpow_def_of_pos (by linarith : 0 < z), rpow_def_of_pos hj]
    congr 1
    push_cast
    field_simp; ring
  · rw [rpow_def_of_pos hj]
    congr 1
    ring

theorem largeAbsorb {z j H phi : ℝ} (hz : 1 < z) (hl : 1 ≤ log z)
    (hH : 4 ≤ H) (hT : z ^ (4 * H) ≤ j) (hp : 0 < phi)
    (hbudget : (z + 3) * (phi * log z) ≤ z ^ (4 : ℕ)) :
    (z + 3) * √j ≤ j ^ (1 - 1 / (4 * log z)) / (phi * log z) := by
  have hz0 : 0 ≤ z := by linarith
  have hj : 1 ≤ j := (one_le_rpow (by linarith) (by linarith)).trans hT
  have hj0 : 0 < j := by linarith
  have hd : 0 < phi * log z := mul_pos hp (by linarith)
  have ha : 1 / (4 * log z) ≤ 1 / 4 :=
    (div_le_iff₀ (by linarith : 0 < 4 * log z)).2 (by linarith)
  have ht := rpow_le_rpow (by positivity : 0 ≤ z ^ (4 * H)) hT
    (by norm_num : 0 ≤ (1 / 4 : ℝ))
  rw [← rpow_mul hz0, show 4 * H * (1 / 4) = H by ring] at ht
  have hpow : z ^ (4 : ℕ) ≤ j ^ ((1 / 2 : ℝ) - 1 / (4 * log z)) := by
    rw [← rpow_natCast]
    exact (rpow_le_rpow_of_exponent_le (by linarith) (by exact_mod_cast hH)).trans
      (ht.trans (rpow_le_rpow_of_exponent_le hj (by linarith)))
  apply (le_div_iff₀ hd).2
  calc
    (z + 3) * √j * (phi * log z) = ((z + 3) * (phi * log z)) * √j := by ring
    _ ≤ j ^ ((1 / 2 : ℝ) - 1 / (4 * log z)) * √j :=
      mul_le_mul_of_nonneg_right (hbudget.trans hpow) (sqrt_nonneg _)
    _ = j ^ (1 - 1 / (4 * log z)) := by
      rw [sqrt_eq_rpow, ← rpow_add hj0]
      congr 1
      ring

/-- The centered Z budget at the chosen cutoff, after a deletion of size at most one. -/
theorem largePrefix {z j H phi C K d D A s : ℝ}
    (hz : 1 < z) (hl : 1 ≤ log z) (hH : 4 ≤ H) (hT : z ^ (4 * H) ≤ j)
    (hp : 0 < phi) (hbudget : (z + 3) * (phi * log z) ≤ z ^ (4 : ℕ))
    (hC : 0 ≤ C) (hCH : C * exp (-H) ≤ 1 / 2) (hK : 0 ≤ K)
    (hdensity : d ≤ 1 / (phi * log z)) (hs : s ≤ z)
    (hcount : ∀ h : ℝ, 2 ≤ h → C * exp (-h) ≤ 1 / 2 →
      |D| ≤ 1 + j * (K + 2 * C) * d * exp (-h) + (s + 1) * (z ^ h) ^ (2 : ℕ))
    (hdelete : |A - D| ≤ 1) :
    |A| ≤ (K + 2 * C + 1) * j ^ (1 - 1 / (4 * log z)) / (phi * log z) := by
  have hj : 1 ≤ j := (one_le_rpow (by linarith) (by linarith)).trans hT
  have hj0 : 0 < j := by linarith
  have hsqrt : 1 ≤ √j := by simpa using sqrt_le_sqrt hj
  obtain ⟨hHh, hR, he⟩ := largeCutoff hz hj0 hT
  have hcount' := hcount (log j / (4 * log z)) (by linarith)
    ((mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hHh)) hC).trans hCH)
  rw [hR, he] at hcount'
  have hrel :
      j * (K + 2 * C) * d * j ^ (-(1 / (4 * log z))) ≤
        (K + 2 * C) * j ^ (1 - 1 / (4 * log z)) / (phi * log z) := by
    calc
      _ ≤ j * (K + 2 * C) * (1 / (phi * log z)) * j ^ (-(1 / (4 * log z))) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdensity (by positivity)) (by positivity)
      _ = _ := by
        rw [sub_eq_add_neg, rpow_add hj0, rpow_one]
        ring
  have hadd : 2 + (s + 1) * √j ≤ (z + 3) * √j := by
    have hm := mul_le_mul_of_nonneg_right hs (sqrt_nonneg j)
    linarith
  have ht : |A| ≤ |A - D| + |D| := by
    simpa only [sub_add_cancel] using abs_add_le (A - D) D
  have habs := largeAbsorb hz hl hH hT hp hbudget
  rw [add_mul, add_div, one_mul]
  linarith


private theorem middleIdentities {j H : ℝ} (hj : 0 < j) (hH : 0 < H) :
    log (j ^ (1 / (4 * H))) = log j / (4 * H) ∧
      ((j ^ (1 / (4 * H))) ^ H) ^ (2 : ℕ) = √j := by
  constructor
  · rw [log_rpow hj]
    ring
  · rw [← rpow_mul_natCast (by positivity : 0 ≤ j ^ (1 / (4 * H))),
      ← rpow_mul hj.le, sqrt_eq_rpow]
    congr 1
    push_cast
    field_simp; ring

/-- The smaller cutoff and its exact squared remainder, independently of counts. -/
theorem middleCutoff {q z j H : ℝ} (hq : 0 < q) (hz : 1 < z)
    (hH : 0 < H) (hj : z < j) (hT : j < z ^ (4 * H))
    (hqj : q ^ (4 * H) ≤ j) :
    let y := j ^ (1 / (4 * H))
    q ≤ y ∧ y < z ∧ log y = log j / (4 * H) ∧ (y ^ H) ^ (2 : ℕ) = √j := by
  dsimp
  have hj0 : 0 < j := by linarith
  have hz0 : 0 ≤ z := by linarith
  have he : 0 < 1 / (4 * H) := by positivity
  have hone : 4 * H * (1 / (4 * H)) = 1 := by field_simp
  have hq' := rpow_le_rpow (rpow_pos_of_pos hq _).le hqj he.le
  have hz' := rpow_lt_rpow hj0.le hT he
  rw [← rpow_mul hq.le, hone, rpow_one] at hq'
  rw [← rpow_mul hz0, hone, rpow_one] at hz'
  exact ⟨hq', hz', middleIdentities hj0 hH⟩

/-- The two nonnegative truncated counts have one common upper budget at `y`. -/
theorem middlePrefix {z j H phi C d A B : ℝ}
    (hz : 1 < z) (hH : 0 < H) (hj : z < j) (hp : 0 < phi)
    (hbudget : phi * log z ≤ √j) (hCH : C * exp (-H) ≤ 1 / 2)
    (hd : 0 ≤ d) (hdensity : d ≤ 1 / (phi * log (j ^ (1 / (4 * H)))))
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hcountA : A ≤ (1 + 2 * C * exp (-H)) * j * d +
      ((j ^ (1 / (4 * H))) ^ H) ^ (2 : ℕ))
    (hcountB : B ≤ (1 + 2 * C * exp (-H)) * j * d +
      ((j ^ (1 / (4 * H))) ^ H) ^ (2 : ℕ)) :
    |A - B| ≤ (8 * H + 1) * j / (phi * log z) := by
  have hj0 : 0 < j := by linarith
  have hl := log_pos hz
  have hlj := log_le_log (by linarith : 0 < z) hj.le
  have hden : 0 < phi * log z := mul_pos hp hl
  obtain ⟨hylog, hR⟩ := middleIdentities hj0 hH
  have hd' : d ≤ (4 * H) / (phi * log z) := by
    rw [hylog] at hdensity
    refine hdensity.trans ?_
    have hjlog : 0 < log j := hl.trans_le hlj
    have he : 0 < phi * (log j / (4 * H)) := by positivity
    apply (div_le_div_iff₀ he hden).2
    calc
      1 * (phi * log z) ≤ phi * log j := by
        simpa using mul_le_mul_of_nonneg_left hlj hp.le
      _ = (4 * H) * (phi * (log j / (4 * H))) := by field_simp
  have herr : √j ≤ j / (phi * log z) := by
    apply (le_div_iff₀ hden).2
    calc
      √j * (phi * log z) ≤ √j * √j := mul_le_mul_of_nonneg_left hbudget (sqrt_nonneg j)
      _ = j := mul_self_sqrt hj0.le
  have hrel : (1 + 2 * C * exp (-H)) * j * d ≤ 8 * H * j / (phi * log z) := by
    calc
      _ = (1 + 2 * (C * exp (-H))) * (j * d) := by ring
      _ ≤ 2 * (j * d) := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hj0.le hd)
      _ ≤ 2 * (j * ((4 * H) / (phi * log z))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd' hj0.le) (by norm_num)
      _ = _ := by ring
  rw [hR] at hcountA hcountB
  rw [abs_le, add_mul, add_div, one_mul]
  constructor <;> linarith


end LaneAA.WeightedScalar

end

section

/- # Rough AP lower bound -/

/-
MIT License

Copyright (c) 2026 Thomas Lince

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Authors: Thomas Lince
Source: https://raw.githubusercontent.com/teal-sea/zeta-lab/c892d73ef108c1d835b758a380de9c2651332f08/lean/ZetaLean/Mertensstheorems.lean
-/

namespace ZetaLean.Mertens

open Finset Real
open ArithmeticFunction hiding log id

/- ## The summatory identity -/

/-- `∑_{n ≤ N} log n = ∑_{d ≤ N} Λ(d) ⌊N/d⌋`: sum `vonMangoldt_sum` over
`n ≤ N` and count multiples of each `d`. -/
theorem sum_log_eq_sum_vonMangoldt_mul_div (N : ℕ) :
    ∑ n ∈ Ioc 0 N, log n = ∑ d ∈ Ioc 0 N, Λ d * ((N / d : ℕ) : ℝ) := by
  have h1 : ∀ n ∈ Ioc 0 N, log n = ∑ d ∈ Ioc 0 N with d ∣ n, Λ d := by
    intro n hn
    rw [mem_Ioc] at hn
    rw [← vonMangoldt_sum]
    refine (sum_congr ?_ fun _ _ => rfl).symm
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨hd0, _⟩, hd⟩
      exact ⟨hd, hn.1.ne'⟩
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn.1, (Nat.le_of_dvd hn.1 hd).trans hn.2⟩, hd⟩
  rw [sum_congr rfl h1]
  simp_rw [sum_filter]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul, mul_comm]

/- ## Bounds on the log-factorial sum -/

/-- Upper bound `∑_{n ≤ N} log n ≤ N log N`, termwise. -/
theorem sum_log_le (N : ℕ) : ∑ n ∈ Ioc 0 N, log n ≤ (N : ℝ) * log N := by
  calc ∑ n ∈ Ioc 0 N, log n ≤ ∑ _n ∈ Ioc 0 N, log N := by
        refine sum_le_sum fun n hn => ?_
        rw [mem_Ioc] at hn
        exact log_le_log (by exact_mod_cast hn.1) (by exact_mod_cast hn.2)
    _ = (N : ℝ) * log N := by
        rw [sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]

/-- Lower bound `N log N − N + 1 ≤ ∑_{n ≤ N} log n` for `N ≥ 1`, by
induction: the step needs only `M log(1 + 1/M) ≤ 1`, which is
`log x ≤ x − 1`.  This replaces the usual integral comparison. -/
theorem sum_log_ge (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) * log N - N + 1 ≤ ∑ n ∈ Ioc 0 N, log n := by
  induction N with
  | zero => exact absurd hN (by norm_num)
  | succ M ih =>
    rcases Nat.eq_zero_or_pos M with hM | hM
    · subst hM
      rw [Nat.Ioc_succ_singleton, sum_singleton]
      norm_num
    · have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
      rw [Finset.sum_Ioc_succ_top (Nat.zero_le M)]
      have key : (M : ℝ) * (log (M + 1) - log M) ≤ 1 := by
        have hlog : log (((M : ℝ) + 1) / M) ≤ ((M : ℝ) + 1) / M - 1 :=
          log_le_sub_one_of_pos (by positivity)
        rw [log_div (by positivity) (by positivity)] at hlog
        have hfrac : ((M : ℝ) + 1) / M - 1 = 1 / M := by field_simp; ring
        rw [hfrac] at hlog
        calc (M : ℝ) * (log (M + 1) - log M) ≤ (M : ℝ) * (1 / M) :=
              mul_le_mul_of_nonneg_left hlog (by linarith)
          _ = 1 := by field_simp
      have ihM := ih hM
      push_cast
      nlinarith [key, ihM]

/- ## The `log t ≤ t/e` majorant and a sharper Chebyshev constant -/

/-- `log t ≤ t / e` for `t > 0`: apply `log x ≤ x − 1` at `x = t/e` and use
`log e = 1`.  This is the sharp form of the crude `log x ≤ x − 1`, and it
is the majorant that replaces `log n ≤ 2 √n` below: composing it with
`log t = 2 log √t` gives `log t ≤ (2/e) √t`, whose constant `2/e` is the
best possible (it is attained at `t = e²`). -/
theorem log_le_div_exp_one {t : ℝ} (ht : 0 < t) : log t ≤ t / exp 1 := by
  have he0 : (0 : ℝ) < exp 1 := exp_pos 1
  have h := log_le_sub_one_of_pos (x := t / exp 1) (by positivity)
  rw [log_div ht.ne' he0.ne', log_exp] at h
  linarith

/-- A sharper Chebyshev constant than Mathlib's packaged
`Chebyshev.psi_le_const_mul_self` (`ψ x ≤ (log 4 + 4) x`): for `x ≥ 1`,
`ψ x ≤ (log 4 + 3/2) x`.

The main term `x log 4` is Mathlib's and untouched; only the remainder of
`Chebyshev.psi_le` is re-estimated.  Mathlib bounds `2 √x log x` by `4 x`;
writing `log x = 2 log √x` and applying `log_le_div_exp_one` to `√x` gives
`2 √x log x ≤ (4/e) x`, and `4/e < 3/2` because `3 e > 8`. -/
theorem psi_le_const_mul_self' {x : ℝ} (hx : 1 ≤ x) :
    Chebyshev.psi x ≤ (log 4 + 3 / 2) * x := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hs : (0 : ℝ) < √x := sqrt_pos.mpr hx0
  have hss : √x * √x = x := mul_self_sqrt hx0.le
  have he : (2.7182818283 : ℝ) < exp 1 := exp_one_gt_d9
  have he0 : (0 : ℝ) < exp 1 := exp_pos 1
  have hlogx : log x = 2 * log (√x) := by rw [log_sqrt hx0.le]; ring
  have hlogs : log (√x) ≤ √x / exp 1 := log_le_div_exp_one hs
  have h2 : √x * (√x / exp 1) = x / exp 1 := by rw [← mul_div_assoc, hss]
  have h3 : x / exp 1 ≤ (3 / 8) * x := by
    rw [div_le_iff₀ he0]
    nlinarith [mul_le_mul_of_nonneg_left he.le hx0.le, hx0]
  have hrem : 2 * √x * log x ≤ (3 / 2) * x := by
    have h1 : 4 * (√x * log (√x)) ≤ 4 * (√x * (√x / exp 1)) := by
      have := mul_le_mul_of_nonneg_left hlogs hs.le
      linarith
    calc 2 * √x * log x = 4 * (√x * log (√x)) := by rw [hlogx]; ring
      _ ≤ 4 * (√x * (√x / exp 1)) := h1
      _ = 4 * (x / exp 1) := by rw [h2]
      _ ≤ (3 / 2) * x := by linarith
  calc Chebyshev.psi x ≤ log 4 * x + 2 * √x * log x := Chebyshev.psi_le hx
    _ ≤ log 4 * x + (3 / 2) * x := by linarith
    _ = (log 4 + 3 / 2) * x := by ring

/- ## Mertens's first theorem, von Mangoldt form -/

/-- `Chebyshev.psi` at a natural argument is the plain finite sum. -/
theorem psi_natCast (N : ℕ) : Chebyshev.psi (N : ℝ) = ∑ n ∈ Ioc 0 N, Λ n := by
  rw [Chebyshev.psi, Nat.floor_natCast]

/-- The lower half of Mertens's first theorem in von Mangoldt form, stated
separately because its loss is only `1`, against the `log 4 + 3/2` the
upper half costs: for `N ≥ 1`, `log N − 1 ≤ ∑_{n ≤ N} Λ(n)/n`.

The prime form inherits this asymmetry, so keeping the halves apart is
what lets `mertens_first_theorem` carry `log 4 + 3` rather than the
`log 4 + 3/2 + 3` a symmetric band would force. -/
theorem log_sub_one_le_sum_vonMangoldt_div {N : ℕ} (hN : 1 ≤ N) :
    log N - 1 ≤ ∑ d ∈ Ioc 0 N, Λ d / d := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hTle : ∑ n ∈ Ioc 0 N, log n ≤ (N : ℝ) * ∑ d ∈ Ioc 0 N, Λ d / d := by
    rw [sum_log_eq_sum_vonMangoldt_mul_div, mul_sum]
    refine sum_le_sum fun d hd => ?_
    rw [mem_Ioc] at hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd.1
    calc Λ d * ((N / d : ℕ) : ℝ) ≤ Λ d * ((N : ℝ) / d) :=
          mul_le_mul_of_nonneg_left Nat.cast_div_le vonMangoldt_nonneg
      _ = (N : ℝ) * (Λ d / d) := by ring
  have hTlb := sum_log_ge N hN
  have h1 : (N : ℝ) * (log N - 1) ≤ (N : ℝ) * ∑ d ∈ Ioc 0 N, Λ d / d := by
    nlinarith [hTle, hTlb]
  exact le_of_mul_le_mul_left h1 hN0

/-- Mertens's first theorem, von Mangoldt form, with the explicit
constant `log 4 + 3/2`: for `N ≥ 1`,
`|∑_{n ≤ N} Λ(n)/n − log N| ≤ log 4 + 3/2`. -/
theorem abs_sum_vonMangoldt_div_sub_log_le {N : ℕ} (hN : 1 ≤ N) :
    |(∑ d ∈ Ioc 0 N, Λ d / d) - log N| ≤ log 4 + 3 / 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  -- upper bound for T := ∑ log n in terms of S := ∑ Λ d / d
  have hTle : ∑ n ∈ Ioc 0 N, log n ≤ (N : ℝ) * ∑ d ∈ Ioc 0 N, Λ d / d := by
    rw [sum_log_eq_sum_vonMangoldt_mul_div, mul_sum]
    refine sum_le_sum fun d hd => ?_
    rw [mem_Ioc] at hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd.1
    calc Λ d * ((N / d : ℕ) : ℝ) ≤ Λ d * ((N : ℝ) / d) :=
          mul_le_mul_of_nonneg_left Nat.cast_div_le vonMangoldt_nonneg
      _ = (N : ℝ) * (Λ d / d) := by ring
  -- lower bound: T ≥ N·S − ψ(N)
  have hTge : (N : ℝ) * (∑ d ∈ Ioc 0 N, Λ d / d) - Chebyshev.psi N
      ≤ ∑ n ∈ Ioc 0 N, log n := by
    rw [sum_log_eq_sum_vonMangoldt_mul_div, psi_natCast, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun d hd => ?_
    rw [mem_Ioc] at hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd.1
    have hfloor : (N : ℝ) / d - 1 < ((N / d : ℕ) : ℝ) := by
      have h := Nat.sub_one_lt_floor ((N : ℝ) / (d : ℝ))
      rwa [Nat.floor_div_natCast, Nat.floor_natCast] at h
    calc (N : ℝ) * (Λ d / d) - Λ d = Λ d * ((N : ℝ) / d - 1) := by ring
      _ ≤ Λ d * ((N / d : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hfloor.le vonMangoldt_nonneg
  have hpsi : Chebyshev.psi (N : ℝ) ≤ (log 4 + 3 / 2) * N :=
    psi_le_const_mul_self' hN1R
  have hTub := sum_log_le N
  rw [abs_le]
  constructor
  · -- S ≥ log N − 1 ≥ log N − (log 4 + 3/2)
    have h2 := log_sub_one_le_sum_vonMangoldt_div hN
    have h4 : (0 : ℝ) ≤ log 4 := log_nonneg (by norm_num)
    linarith
  · -- S ≤ log N + (log 4 + 3/2)
    have h1 : (N : ℝ) * (∑ d ∈ Ioc 0 N, Λ d / d)
        ≤ (N : ℝ) * (log N + (log 4 + 3 / 2)) := by nlinarith [hTge, hTub, hpsi]
    have h2 := le_of_mul_le_mul_left h1 hN0
    linarith

/- ## Elementary summation bounds for the prime-power correction -/

/-- Telescoping bound `∑_{n ≤ N} 1/(n √n) ≤ 3 − 2/√N` for `N ≥ 1`.  The
step is `1/((M+1)√(M+1)) ≤ 2/√M − 2/√(M+1)`. -/
theorem sum_inv_mul_sqrt_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Ioc 0 N, ((n : ℝ) * √(n : ℝ))⁻¹ ≤ 3 - 2 / √(N : ℝ) := by
  induction N with
  | zero => exact absurd hN (by norm_num)
  | succ M ih =>
    rcases Nat.eq_zero_or_pos M with hM | hM
    · subst hM
      rw [Nat.Ioc_succ_singleton, sum_singleton]
      norm_num
    · have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have ihM := ih hM
      rw [Finset.sum_Ioc_succ_top (Nat.zero_le M)]
      have ha : (0 : ℝ) < √(M : ℝ) := sqrt_pos.mpr (by linarith)
      have hb : (0 : ℝ) < √((M : ℝ) + 1) := sqrt_pos.mpr (by linarith)
      have hab : √(M : ℝ) ≤ √((M : ℝ) + 1) := sqrt_le_sqrt (by linarith)
      have ha2 : √(M : ℝ) ^ 2 = (M : ℝ) := sq_sqrt (by linarith)
      have hb2 : √((M : ℝ) + 1) ^ 2 = (M : ℝ) + 1 := sq_sqrt (by linarith)
      have hdiff : (√((M : ℝ) + 1) - √(M : ℝ)) * (√((M : ℝ) + 1) + √(M : ℝ)) = 1 := by
        nlinarith [ha2, hb2]
      have hsum_pos : (0 : ℝ) < √((M : ℝ) + 1) + √(M : ℝ) := by positivity
      have hba_eq : √((M : ℝ) + 1) - √(M : ℝ)
          = 1 / (√((M : ℝ) + 1) + √(M : ℝ)) := by
        rw [eq_div_iff hsum_pos.ne']
        exact hdiff
      have key : (((M : ℕ) + 1 : ℝ) * √((M : ℝ) + 1))⁻¹
          ≤ 2 / √(M : ℝ) - 2 / √((M : ℝ) + 1) := by
        have h1 : 2 / √(M : ℝ) - 2 / √((M : ℝ) + 1)
            = 2 / ((√((M : ℝ) + 1) + √(M : ℝ)) * (√(M : ℝ) * √((M : ℝ) + 1))) := by
          rw [div_sub_div _ _ ha.ne' hb.ne',
            div_eq_div_iff (by positivity) (by positivity)]
          linear_combination (2 * (√(M : ℝ) * √((M : ℝ) + 1))) * hdiff
        rw [h1, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        -- (b+a)·a·b ≤ 2·(M+1)·b with b² = M+1, a ≤ b
        nlinarith [hb2, ha, hb,
          mul_nonneg (mul_nonneg hb.le hb.le) (sub_nonneg.mpr hab),
          mul_nonneg (mul_nonneg hb.le ha.le) (sub_nonneg.mpr hab),
          mul_nonneg (mul_nonneg hb.le hsum_pos.le) (sub_nonneg.mpr hab)]
      have hcast : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := by push_cast; ring
      calc (∑ n ∈ Ioc 0 M, ((n : ℝ) * √(n : ℝ))⁻¹)
            + (((M + 1 : ℕ) : ℝ) * √((M + 1 : ℕ) : ℝ))⁻¹
          ≤ (3 - 2 / √(M : ℝ)) + (2 / √(M : ℝ) - 2 / √((M : ℝ) + 1)) := by
            rw [hcast]
            exact add_le_add ihM key
        _ = 3 - 2 / √(((M + 1 : ℕ) : ℝ)) := by rw [hcast]; ring

/-- `∑_{n ≤ N} (log n)/n² ≤ 3/2`.

Two independent tightenings of the same telescoping argument: the
majorant is `log n ≤ (2/e) √n` (`log_le_div_exp_one` composed with
`log n = 2 log √n`) rather than `log n ≤ 2 √n`, and the vanishing `n = 1`
term is dropped before the telescope is applied, which turns
`∑_{n ≤ N} n^{-3/2} ≤ 3` into `∑_{2 ≤ n ≤ N} n^{-3/2} ≤ 2`.  Together
they give `(2/e)·2 = 4/e < 3/2`, against the `2·3 = 6` of the crude
route.  For reference, the limit is `−ζ'(2) = 0.9375…`. -/
theorem sum_log_div_sq_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Ioc 0 N, log n / (n : ℝ) ^ 2 ≤ 3 / 2 := by
  have he0 : (0 : ℝ) < exp 1 := exp_pos 1
  have he : (2.7182818283 : ℝ) < exp 1 := exp_one_gt_d9
  have h01 : (Ioc 0 1 : Finset ℕ) = {1} := by
    ext x
    simp only [mem_Ioc, mem_singleton]
    omega
  -- the n = 1 term vanishes, so the sum starts at 2
  have hdrop : ∑ n ∈ Ioc 0 N, log n / (n : ℝ) ^ 2
      = ∑ n ∈ Ioc 1 N, log n / (n : ℝ) ^ 2 := by
    rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le 1) hN, h01, sum_singleton]
    norm_num
  -- likewise the telescoped sum loses its n = 1 term, which is 1
  have hsplit : ∑ n ∈ Ioc 0 N, ((n : ℝ) * √(n : ℝ))⁻¹
      = 1 + ∑ n ∈ Ioc 1 N, ((n : ℝ) * √(n : ℝ))⁻¹ := by
    rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le 1) hN, h01, sum_singleton]
    norm_num
  have htel : ∑ n ∈ Ioc 1 N, ((n : ℝ) * √(n : ℝ))⁻¹ ≤ 2 := by
    have h := sum_inv_mul_sqrt_le N hN
    rw [hsplit] at h
    have hsN : (0 : ℝ) < √(N : ℝ) := sqrt_pos.mpr (by exact_mod_cast hN)
    have : (0 : ℝ) < 2 / √(N : ℝ) := by positivity
    linarith
  have hstep : ∀ n ∈ Ioc 1 N,
      log n / (n : ℝ) ^ 2 ≤ 2 * ((n : ℝ) * √(n : ℝ))⁻¹ / exp 1 := by
    intro n hn
    rw [mem_Ioc] at hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1.le
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hs : (0 : ℝ) < √(n : ℝ) := sqrt_pos.mpr hn0
    have hss : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := mul_self_sqrt hn0.le
    have hEq : 2 * √(n : ℝ) / (n : ℝ) ^ 2 = 2 * ((n : ℝ) * √(n : ℝ))⁻¹ := by
      rw [eq_comm, mul_comm 2 _, inv_mul_eq_div, div_eq_div_iff (by positivity) (by positivity)]
      nlinarith [hss]
    have hlog : log n ≤ 2 * √(n : ℝ) / exp 1 := by
      have h1 : log ((n : ℝ)) = 2 * log (√(n : ℝ)) := by
        rw [log_sqrt hn0.le]; ring
      have h2 : log (√(n : ℝ)) ≤ √(n : ℝ) / exp 1 := log_le_div_exp_one hs
      rw [h1]
      calc 2 * log (√(n : ℝ)) ≤ 2 * (√(n : ℝ) / exp 1) := by linarith
        _ = 2 * √(n : ℝ) / exp 1 := by ring
    calc log n / (n : ℝ) ^ 2 ≤ (2 * √(n : ℝ) / exp 1) / (n : ℝ) ^ 2 := by gcongr
      _ = (2 * √(n : ℝ) / (n : ℝ) ^ 2) / exp 1 := by ring
      _ = 2 * ((n : ℝ) * √(n : ℝ))⁻¹ / exp 1 := by rw [hEq]
  have hSnn : (0 : ℝ) ≤ ∑ n ∈ Ioc 1 N, ((n : ℝ) * √(n : ℝ))⁻¹ :=
    sum_nonneg fun n _ => by positivity
  calc ∑ n ∈ Ioc 0 N, log n / (n : ℝ) ^ 2
      = ∑ n ∈ Ioc 1 N, log n / (n : ℝ) ^ 2 := hdrop
    _ ≤ ∑ n ∈ Ioc 1 N, 2 * ((n : ℝ) * √(n : ℝ))⁻¹ / exp 1 := sum_le_sum hstep
    _ = 2 * (∑ n ∈ Ioc 1 N, ((n : ℝ) * √(n : ℝ))⁻¹) / exp 1 := by
        rw [← sum_div, ← mul_sum]
    _ ≤ 2 * 2 / exp 1 := by gcongr
    _ ≤ 3 / 2 := by
        rw [div_le_iff₀ he0]
        linarith

/-- Geometric tail `∑_{k=2}^{K} 2⁻ᵏ ≤ 2⁻¹ − 2⁻ᴷ` for `K ≥ 1`. -/
theorem sum_geom_tail_le (K : ℕ) (hK : 1 ≤ K) :
    ∑ k ∈ Icc 2 K, ((2 : ℝ)⁻¹) ^ k ≤ 2⁻¹ - (2⁻¹ : ℝ) ^ K := by
  induction K, hK using Nat.le_induction with
  | base =>
    rw [show Icc 2 1 = (∅ : Finset ℕ) from Finset.Icc_eq_empty (by omega)]
    norm_num
  | succ M hM ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hpow : (0 : ℝ) < (2⁻¹ : ℝ) ^ M := by positivity
    have hstep : ((2 : ℝ)⁻¹) ^ (M + 1) = ((2 : ℝ)⁻¹) ^ M * 2⁻¹ := pow_succ _ _
    nlinarith [ih, hpow]

/- ## Mertens's first theorem, prime form -/

/-- Mertens's first theorem, prime form, as the **two-sided bracket the
proof actually gives**: for `N ≥ 1`,
`−4 ≤ ∑_{p ≤ N} (log p)/p − log N ≤ log 4 + 3/2`.

The sum runs over primes `p ≤ N`.  The distance to the von Mangoldt form
is the prime-power correction `∑_{p^k ≤ N, k ≥ 2} (log p)/p^k`, which is
nonnegative and at most `3`.  (Its limit is `0.7553…`.)

The two sides come by different routes, which is why they are not equal:
above, the prime sum is at most the von Mangoldt sum, so it inherits that
form's `log 4 + 3/2 ≈ 2.886`; below, it exceeds `log N − 1 − 3`, using the
one-sided `log_sub_one_le_sum_vonMangoldt_div` rather than the symmetric
band, so `−4`.  `mertens_first_theorem` is the symmetric `log 4 + 3`
weakening of this, and `sum_log_div_prime_sub_log_le` and
`neg_four_le_sum_log_div_prime_sub_log` are the two halves on their own.
A consumer that adds the two sides, as Mertens's second theorem does,
should take the halves and not the symmetric band. -/
theorem mertens_first_bracket {N : ℕ} (hN : 1 ≤ N) :
    -4 ≤ (∑ p ∈ Ioc 0 N with p.Prime, log p / p) - log N
      ∧ (∑ p ∈ Ioc 0 N with p.Prime, log p / p) - log N ≤ log 4 + 3 / 2 := by
  have h4 : (0 : ℝ) ≤ log 4 := log_nonneg (by norm_num)
  rcases eq_or_lt_of_le hN with hN1 | hN2
  · -- N = 1: both sums are empty or zero
    subst hN1
    have h0 : (∑ p ∈ (Ioc 0 1 : Finset ℕ) with p.Prime, log p / p)
        - log ((1 : ℕ) : ℝ) = 0 := by
      have hset : (Ioc 0 1 : Finset ℕ) = {1} := by
        ext x
        simp only [mem_Ioc, mem_singleton]
        omega
      rw [hset]
      simp [Finset.filter_singleton, Nat.not_prime_one]
    exact ⟨by linarith, by linarith⟩
  · have hN2 : 2 ≤ N := hN2
    have hN0 : (0 : ℝ) < N := by positivity
    have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    -- the von Mangoldt sum equals its restriction to prime powers
    have hfil : (∑ n ∈ Ioc 0 N with IsPrimePow n, Λ n / n) = ∑ d ∈ Ioc 0 N, Λ d / d := by
      refine sum_filter_of_ne fun n _ h => ?_
      have hΛ : Λ n ≠ 0 := by
        intro h0
        exact h (by rw [h0, zero_div])
      exact vonMangoldt_ne_zero_iff.mp hΛ
    -- decompose over exponents
    set K := ⌊log (N : ℝ) / log 2⌋₊ with hK
    have hK1 : 1 ≤ K := by
      rw [hK, Nat.one_le_floor_iff, le_div_iff₀ (log_pos (by norm_num)), one_mul]
      exact log_le_log (by norm_num) (by exact_mod_cast hN2)
    have hdec : (∑ n ∈ Ioc 0 N with IsPrimePow n, Λ n / n)
        = ∑ k ∈ Icc 1 K, ∑ p ∈ Ioc 0 ⌊(N : ℝ) ^ ((1 : ℝ) / k)⌋₊ with p.Prime,
            Λ (p ^ k) / ((p ^ k : ℕ) : ℝ) := by
      have h := Chebyshev.sum_PrimePow_eq_sum_sum (R := ℝ)
        (fun n => Λ n / n) (Nat.cast_nonneg N)
      rw [Nat.floor_natCast] at h
      exact h
    -- the k = 1 layer is the prime sum
    have hone : (∑ p ∈ Ioc 0 ⌊(N : ℝ) ^ ((1 : ℝ) / (1 : ℕ))⌋₊ with p.Prime,
        Λ (p ^ 1) / ((p ^ 1 : ℕ) : ℝ))
        = ∑ p ∈ Ioc 0 N with p.Prime, log p / p := by
      rw [show ((1 : ℝ) / (1 : ℕ)) = 1 by norm_num, rpow_one, Nat.floor_natCast]
      refine sum_congr rfl fun p hp => ?_
      rw [mem_filter] at hp
      rw [pow_one, vonMangoldt_apply_prime hp.2]
    -- split off k = 1
    rw [← add_sum_Ioc_eq_sum_Icc hK1] at hdec
    rw [hone] at hdec
    -- the tail is nonnegative
    have htail_nonneg : (0 : ℝ) ≤ ∑ k ∈ Ioc 1 K,
        ∑ p ∈ Ioc 0 ⌊(N : ℝ) ^ ((1 : ℝ) / k)⌋₊ with p.Prime,
          Λ (p ^ k) / ((p ^ k : ℕ) : ℝ) := by
      refine sum_nonneg fun k _ => sum_nonneg fun p _ => ?_
      exact div_nonneg vonMangoldt_nonneg (by positivity)
    -- per-layer bound for k ≥ 2
    have hlayer : ∀ k ∈ Ioc 1 K,
        (∑ p ∈ Ioc 0 ⌊(N : ℝ) ^ ((1 : ℝ) / k)⌋₊ with p.Prime,
          Λ (p ^ k) / ((p ^ k : ℕ) : ℝ))
        ≤ 4 * ((2 : ℝ)⁻¹) ^ k * ∑ n ∈ Ioc 0 N, log n / (n : ℝ) ^ 2 := by
      intro k hk
      rw [mem_Ioc] at hk
      obtain ⟨j, rfl⟩ : ∃ j, k = 2 + j := ⟨k - 2, by omega⟩
      -- the inner index set sits inside Ioc 0 N
      have hsub : (Ioc 0 ⌊(N : ℝ) ^ ((1 : ℝ) / (2 + j : ℕ))⌋₊).filter Nat.Prime
          ⊆ Ioc 0 N := by
        refine (filter_subset _ _).trans (Finset.Ioc_subset_Ioc_right ?_)
        have hfle : (N : ℝ) ^ ((1 : ℝ) / (2 + j : ℕ)) ≤ (N : ℝ) :=
          rpow_le_self_of_one_le hN1R (by
            rw [div_le_one (by positivity)]
            exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by omega))
        calc ⌊(N : ℝ) ^ ((1 : ℝ) / (2 + j : ℕ))⌋₊ ≤ ⌊(N : ℝ)⌋₊ :=
              Nat.floor_le_floor hfle
          _ = N := Nat.floor_natCast N
      -- termwise: log p / p^(2+j) ≤ (log p / p²) (2⁻¹)^j
      have hterm : ∀ p ∈ (Ioc 0 ⌊(N : ℝ) ^ ((1 : ℝ) / (2 + j : ℕ))⌋₊).filter Nat.Prime,
          Λ (p ^ (2 + j)) / ((p ^ (2 + j) : ℕ) : ℝ)
          ≤ (log p / (p : ℝ) ^ 2) * ((2 : ℝ)⁻¹) ^ j := by
        intro p hp
        rw [mem_filter] at hp
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2.two_le
        have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
        have hΛ : Λ (p ^ (2 + j)) = log p := by
          rw [vonMangoldt_apply_pow (by omega), vonMangoldt_apply_prime hp.2]
        have hcast : ((p ^ (2 + j) : ℕ) : ℝ) = (p : ℝ) ^ (2 + j) := by push_cast; rfl
        rw [hΛ, hcast]
        have hden : (p : ℝ) ^ 2 * (2 : ℝ) ^ j ≤ (p : ℝ) ^ (2 + j) := by
          rw [pow_add]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by norm_num) hp2 j) (by positivity)
        have hlogp : (0 : ℝ) ≤ log p := log_nonneg (by linarith)
        calc log p / (p : ℝ) ^ (2 + j) ≤ log p / ((p : ℝ) ^ 2 * (2 : ℝ) ^ j) := by
              gcongr
          _ = (log p / (p : ℝ) ^ 2) * ((2 : ℝ)⁻¹) ^ j := by
              rw [inv_pow, ← div_div, div_eq_mul_inv]
      calc (∑ p ∈ Ioc 0 ⌊(N : ℝ) ^ ((1 : ℝ) / (2 + j : ℕ))⌋₊ with p.Prime,
            Λ (p ^ (2 + j)) / ((p ^ (2 + j) : ℕ) : ℝ))
          ≤ ∑ p ∈ Ioc 0 ⌊(N : ℝ) ^ ((1 : ℝ) / (2 + j : ℕ))⌋₊ with p.Prime,
              (log p / (p : ℝ) ^ 2) * ((2 : ℝ)⁻¹) ^ j := sum_le_sum hterm
        _ = (∑ p ∈ Ioc 0 ⌊(N : ℝ) ^ ((1 : ℝ) / (2 + j : ℕ))⌋₊ with p.Prime,
              log p / (p : ℝ) ^ 2) * ((2 : ℝ)⁻¹) ^ j := by rw [sum_mul]
        _ ≤ (∑ n ∈ Ioc 0 N, log n / (n : ℝ) ^ 2) * ((2 : ℝ)⁻¹) ^ j := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            refine sum_le_sum_of_subset_of_nonneg hsub fun n hn _ => ?_
            rw [mem_Ioc] at hn
            have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
            exact div_nonneg (log_nonneg this) (by positivity)
        _ = 4 * ((2 : ℝ)⁻¹) ^ (2 + j) * ∑ n ∈ Ioc 0 N, log n / (n : ℝ) ^ 2 := by
            rw [pow_add]
            ring_nf
    -- sum the layers: tail ≤ 2 B ≤ 3
    have hB := sum_log_div_sq_le N hN
    have hBnn : (0 : ℝ) ≤ ∑ n ∈ Ioc 0 N, log n / (n : ℝ) ^ 2 := by
      refine sum_nonneg fun n hn => ?_
      rw [mem_Ioc] at hn
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
      exact div_nonneg (log_nonneg this) (by positivity)
    have htail_le : (∑ k ∈ Ioc 1 K,
        ∑ p ∈ Ioc 0 ⌊(N : ℝ) ^ ((1 : ℝ) / k)⌋₊ with p.Prime,
          Λ (p ^ k) / ((p ^ k : ℕ) : ℝ)) ≤ 3 := by
      have hIoc : (Ioc 1 K : Finset ℕ) = Icc 2 K := by
        ext x
        simp only [mem_Ioc, mem_Icc]
        omega
      calc (∑ k ∈ Ioc 1 K, ∑ p ∈ Ioc 0 ⌊(N : ℝ) ^ ((1 : ℝ) / k)⌋₊ with p.Prime,
            Λ (p ^ k) / ((p ^ k : ℕ) : ℝ))
          ≤ ∑ k ∈ Ioc 1 K,
              4 * ((2 : ℝ)⁻¹) ^ k * ∑ n ∈ Ioc 0 N, log n / (n : ℝ) ^ 2 :=
            sum_le_sum hlayer
        _ = 4 * (∑ n ∈ Ioc 0 N, log n / (n : ℝ) ^ 2) * ∑ k ∈ Ioc 1 K, ((2 : ℝ)⁻¹) ^ k := by
            rw [mul_sum]
            refine sum_congr rfl fun k _ => by ring
        _ ≤ 4 * (∑ n ∈ Ioc 0 N, log n / (n : ℝ) ^ 2) * (2 : ℝ)⁻¹ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [hIoc]
            have := sum_geom_tail_le K hK1
            have hpow : (0 : ℝ) < (2⁻¹ : ℝ) ^ K := by positivity
            linarith
        _ ≤ 4 * (3 / 2) * (2 : ℝ)⁻¹ := by
            have h6 : (0 : ℝ) < 3 / 2 := by norm_num
            nlinarith [hB, hBnn]
        _ = 3 := by norm_num
    -- assemble
    have hvM := abs_sum_vonMangoldt_div_sub_log_le hN
    have hlow := log_sub_one_le_sum_vonMangoldt_div hN
    rw [hfil] at hdec
    rw [abs_le] at hvM
    constructor
    · -- lower: prime sum ≥ Λ sum − 3 ≥ log N − 1 − 3 = log N − 4
      nlinarith [hdec, htail_le, hlow]
    · -- upper: prime sum ≤ Λ sum ≤ log N + log 4 + 3/2
      nlinarith [hdec, htail_nonneg, hvM.2]

/-- **Mertens's first theorem** with the explicit constant `log 4 + 3`:
for `N ≥ 1`, `|∑_{p ≤ N} (log p)/p − log N| ≤ log 4 + 3`.

This is the symmetric weakening of `mertens_first_bracket`, kept because
it is the statement the theorem is usually quoted in.  It is strictly
weaker on both sides (`log 4 + 3 ≈ 4.386` against `2.886` above and `4`
below), so a consumer that cares about the constant should take the two
halves instead.  `4 ≤ log 4 + 3` because `1 ≤ log 4`. -/
theorem mertens_first_theorem {N : ℕ} (hN : 1 ≤ N) :
    |(∑ p ∈ Ioc 0 N with p.Prime, log p / p) - log N| ≤ log 4 + 3 := by
  have h41 : (1 : ℝ) ≤ log 4 := by
    have hlt : exp 1 ≤ (4 : ℝ) := by linarith [exp_one_lt_d9]
    calc (1 : ℝ) = log (exp 1) := (log_exp 1).symm
      _ ≤ log 4 := log_le_log (exp_pos 1) hlt
  obtain ⟨hl, hu⟩ := mertens_first_bracket hN
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

end ZetaLean.Mertens


namespace ZetaLean.Mertens

open Finset Real

/-- Coefficient-one prime Mertens estimate at a real cutoff. -/
theorem mertens_first_real {y : ℝ} (hy : 2 ≤ y) :
    |(∑ p ∈ Nat.primesLE ⌊y⌋₊, log (p : ℝ) / p) - log y| ≤ log 4 + 3 + log 2 := by
  let n := ⌊y⌋₊
  have hn : 1 ≤ n := (Nat.one_le_floor_iff y).mpr (by linarith)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hny : (n : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hyn : y < (n : ℝ) + 1 := Nat.lt_floor_add_one y
  have hset : Nat.primesLE n = (Ioc 0 n).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primesLE, mem_filter, mem_Ioc]
    exact ⟨fun h => ⟨⟨h.2.pos, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  have h := mertens_first_theorem hn
  rw [← hset] at h
  have hl := log_le_log (show (0 : ℝ) < n by linarith) hny
  have hu : log y ≤ log 2 + log (n : ℝ) := by
    rw [← log_mul (by norm_num : (2 : ℝ) ≠ 0) (show (n : ℝ) ≠ 0 by positivity)]
    exact log_le_log (by linarith) (by linarith)
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2, log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]

end ZetaLean.Mertens


namespace ZetaLean.Mertens
open Finset Real MeasureTheory

private noncomputable def primeCoeff (k : ℕ) : ℝ :=
  if k.Prime then log (k : ℝ) / k else 0

/-- Abel step of the Euler ratio, before estimating the error integral. -/
theorem prime_reciprocal_abel {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊ with k.Prime, (1 : ℝ) / k) =
      (log b)⁻¹ * (∑ k ∈ Icc 0 ⌊b⌋₊, primeCoeff k) -
      (log a)⁻¹ * (∑ k ∈ Icc 0 ⌊a⌋₊, primeCoeff k) -
      ∫ t in Set.Ioc a b, deriv (fun x : ℝ => (log x)⁻¹) t *
        ∑ k ∈ Icc 0 ⌊t⌋₊, primeCoeff k := by
  have hd (t : ℝ) (ht : t ∈ Set.Icc a b) :
      HasDerivAt (fun x : ℝ => (log x)⁻¹) (-(t⁻¹) / (log t)^2) t := by
    have ht1 : 1 < t := by linarith [ht.1]
    exact (hasDerivAt_log (by linarith : t ≠ 0)).inv (log_pos ht1).ne'
  have hc : ContinuousOn (fun t : ℝ => -(t⁻¹) / (log t)^2) (Set.Icc a b) := by
    have ht1 (t : ℝ) (ht : t ∈ Set.Icc a b) : 1 < t := by linarith [ht.1]
    have hne (t : ℝ) (ht : t ∈ Set.Icc a b) : id t ≠ 0 := by
      change t ≠ 0
      linarith [ht1 t ht]
    exact (continuousOn_id.inv₀ hne).neg.div
      ((continuousOn_id.log hne).pow 2)
      (fun t ht => pow_ne_zero _ (log_pos (ht1 t ht)).ne')
  have hi : IntegrableOn (deriv (fun t : ℝ => (log t)⁻¹)) (Set.Icc a b) :=
    hc.integrableOn_Icc.congr_fun (fun t ht => (hd t ht).deriv.symm) measurableSet_Icc
  rw [sum_filter, ← sum_mul_eq_sub_sub_integral_mul primeCoeff (by linarith : 0 ≤ a) hab
    (fun t ht => (hd t ht).differentiableAt) hi]
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : k.Prime
  · have hlog : log (k : ℝ) ≠ 0 := (log_pos (by exact_mod_cast hk.one_lt)).ne'
    simp only [hk, if_true, primeCoeff]
    field_simp
  · simp [primeCoeff, hk]

end ZetaLean.Mertens

namespace ZetaLean.Mertens
open Finset Real MeasureTheory

private noncomputable def ratioK : ℝ := log 4 + 3 + log 2

private noncomputable def ratioF (t : ℝ) : ℝ :=
  ∑ k ∈ Icc 0 ⌊t⌋₊, primeCoeff k

private theorem ratioF_bound {t : ℝ} (ht : 2 ≤ t) :
    |ratioF t - log t| ≤ ratioK := by
  have hs : Nat.primesLE ⌊t⌋₊ = (Icc 0 ⌊t⌋₊).filter Nat.Prime := by
    ext k
    simp [Nat.mem_primesLE]
  simpa [ratioF, ratioK, hs, sum_filter, primeCoeff] using mertens_first_real ht

private theorem ratioLog_pos {t : ℝ} (ht : 2 ≤ t) : 0 < log t :=
  log_pos (by linarith)

/-- The main endpoint terms cancel, and the upper-end error cancels the
    negative upper-end contribution from integrating the error majorant. -/
theorem prime_reciprocal_ratio_bound {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊ with k.Prime, (1 : ℝ) / k) ≤
      log (log b) - log (log a) + 2 * ratioK / log a := by
  let D (t : ℝ) := t⁻¹ / (log t)^2
  let M (t : ℝ) := t⁻¹ / log t
  have ht (t : ℝ) (h : t ∈ Set.Icc a b) : 2 ≤ t := ha.trans h.1
  have hn (t : ℝ) (h : t ∈ Set.Icc a b) : id t ≠ 0 := by
    change t ≠ 0
    linarith [ht t h]
  have hl (t : ℝ) (h : t ∈ Set.Icc a b) : log t ≠ 0 :=
    (ratioLog_pos (ht t h)).ne'
  have hc := continuousOn_id.log hn
  have hD : IntegrableOn D (Set.Icc a b) :=
    ((continuousOn_id.inv₀ hn).div (hc.pow 2)
      (fun t h => pow_ne_zero _ (hl t h))).integrableOn_Icc
  have hM : IntegrableOn M (Set.Icc a b) :=
    ((continuousOn_id.inv₀ hn).div hc hl).integrableOn_Icc
  have hneg (t : ℝ) (h : t ∈ Set.Icc a b) :
      HasDerivAt (fun x : ℝ => (log x)⁻¹) (-D t) t := by
    rw [show -D t = -(t⁻¹) / (log t)^2 by simp [D, neg_div]]
    exact (hasDerivAt_log (show t ≠ 0 from hn t h)).inv (hl t h)
  have hFo : IntegrableOn (fun t => D t * ratioF t) (Set.Ioc a b) :=
    (integrableOn_mul_sum_Icc primeCoeff (by linarith : 0 ≤ a) hD).mono_set
      Set.Ioc_subset_Icc_self
  have hDo := hD.mono_set Set.Ioc_subset_Icc_self
  have hMo := hM.mono_set Set.Ioc_subset_Icc_self
  have iM : (∫ t in Set.Ioc a b, M t) = log (log b) - log (log a) := by
    rw [← intervalIntegral.integral_of_le hab]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => log (log t)) (fun t h => ?_)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hMo)
    rw [Set.uIcc_of_le hab] at h
    simpa [M, div_eq_mul_inv, mul_comm] using (hasDerivAt_log (hn t h)).log (hl t h)
  have iD : (∫ t in Set.Ioc a b, D t) = (log a)⁻¹ - (log b)⁻¹ := by
    rw [← intervalIntegral.integral_of_le hab]
    convert intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => -(log t)⁻¹) (fun t h => ?_)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hDo) using 1
    · ring
    · rw [Set.uIcc_of_le hab] at h
      change HasDerivAt (-(fun x : ℝ => (log x)⁻¹)) (D t) t
      simpa only [neg_neg] using (hneg t h).neg
  have hI := setIntegral_mono_on hFo (hMo.add (hDo.const_mul ratioK))
    measurableSet_Ioc (fun t h => show D t * ratioF t ≤ M t + ratioK * D t from by
      have h' := Set.Ioc_subset_Icc_self h
      have hm : D t * log t = M t := by dsimp [D, M]; field_simp [hl t h']
      have he := (abs_le.mp (ratioF_bound (ht t h'))).2
      have hd : 0 ≤ D t := by dsimp [D]; have := ht t h'; positivity
      nlinarith [mul_le_mul_of_nonneg_left he hd])
  change (∫ t in Set.Ioc a b, D t * ratioF t) ≤
    ∫ t in Set.Ioc a b, M t + ratioK * D t at hI
  rw [integral_add hMo (hDo.const_mul ratioK), integral_const_mul, iM, iD] at hI
  have hA := prime_reciprocal_abel ha hab
  change _ = (log b)⁻¹ * ratioF b - (log a)⁻¹ * ratioF a -
    (∫ t in Set.Ioc a b, deriv (fun x : ℝ => (log x)⁻¹) t * ratioF t) at hA
  have heq : (∫ t in Set.Ioc a b, deriv (fun x : ℝ => (log x)⁻¹) t *
      ratioF t) = -(∫ t in Set.Ioc a b, D t * ratioF t) := by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioc fun t h => by
      rw [(hneg t (Set.Ioc_subset_Icc_self h)).deriv, neg_mul]
  rw [heq] at hA
  rw [hA]
  have ea := (abs_le.mp (ratioF_bound ha)).1
  have eb := (abs_le.mp (ratioF_bound (ha.trans hab))).2
  have la := ratioLog_pos ha
  have lb := ratioLog_pos (ha.trans hab)
  have ca := mul_le_mul_of_nonneg_left ea (inv_nonneg.mpr la.le)
  have cb := mul_le_mul_of_nonneg_left eb (inv_nonneg.mpr lb.le)
  have ia := inv_mul_cancel₀ la.ne'
  have ib := inv_mul_cancel₀ lb.ne'
  rw [div_eq_mul_inv]
  nlinarith only [ca, cb, ia, ib, hI]

end ZetaLean.Mertens

namespace ZetaLean.Mertens
open Finset Real

private theorem reciprocal_correction {S : Finset ℕ} {n : ℕ} (hn : 2 ≤ n)
    (hS : S ⊆ Icc 2 n) :
    (∑ k ∈ S, ((1 : ℝ) / ((k : ℝ) - 1) - 1 / k)) ≤ 1 := by
  let f (k : ℕ) : ℝ := -(1 / ((k : ℝ) - 1))
  have hs : S ⊆ Ico 2 (n + 1) := by
    intro k hk
    have h := mem_Icc.mp (hS hk)
    exact mem_Ico.mpr ⟨h.1, by omega⟩
  calc
    _ ≤ ∑ k ∈ Ico 2 (n + 1), ((1 : ℝ) / ((k : ℝ) - 1) - 1 / k) := by
      refine sum_le_sum_of_subset_of_nonneg hs fun k hk _ => ?_
      have h : (2 : ℝ) ≤ k := by exact_mod_cast (mem_Ico.mp hk).1
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    _ = ∑ k ∈ Ico 2 (n + 1), (f (k + 1) - f k) := by
      refine sum_congr rfl fun k _ => ?_
      simp only [f, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      ring
    _ = f (n + 1) - f 2 := sum_Ico_sub f (by omega)
    _ ≤ 1 := by
      have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
      simp only [f, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Nat.cast_ofNat]
      norm_num

private theorem inverse_euler_pos {k : ℕ} (hk : 2 ≤ k) :
    0 < (1 - (k : ℝ)⁻¹)⁻¹ := by
  have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
  apply inv_pos.mpr
  rw [sub_pos, inv_eq_one_div]
  have h' : (0 : ℝ) < k := by linarith
  exact (div_lt_one h').2 (by linarith)

private theorem log_inverse_euler_le {k : ℕ} (hk : 2 ≤ k) :
    log ((1 - (k : ℝ)⁻¹)⁻¹) ≤ 1 / ((k : ℝ) - 1) := by
  have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
  calc
    _ ≤ (1 - (k : ℝ)⁻¹)⁻¹ - 1 := log_le_sub_one_of_pos (inverse_euler_pos hk)
    _ = _ := by
      have hk0 : (k : ℝ) ≠ 0 := by linarith
      have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
      have he : 1 - (k : ℝ)⁻¹ = ((k : ℝ) - 1) / k := by
        field_simp [hk0]
      rw [he, inv_div]
      field_simp [hk1]
      ring

/-- Uniform inclusive inverse Euler-product bound, also for any subset of
    the specified primes. Both cutoffs are real. -/
theorem inclusive_euler_ratio_subset {a z : ℝ} (ha : 2 ≤ a) (haz : a ≤ z)
    {S : Finset ℕ}
    (hS : ∀ k ∈ S, k.Prime ∧ a ≤ (k : ℝ) ∧ (k : ℝ) ≤ z) :
    (∏ k ∈ S, (1 - (k : ℝ)⁻¹)⁻¹) ≤
      exp (2 * (log 4 + 3 + log 2) / log 2 + 3/2) * (log z / log a) := by
  let m := ⌊a⌋₊
  let n := ⌊z⌋₊
  let T := (Ioc m n).filter Nat.Prime
  have hm : 2 ≤ m := Nat.le_floor (by exact_mod_cast ha)
  have hn : 2 ≤ n := Nat.le_floor (by exact_mod_cast ha.trans haz)
  have hsub : S ⊆ Icc 2 n := by
    intro k hk
    exact mem_Icc.mpr ⟨(hS k hk).1.two_le, Nat.le_floor (hS k hk).2.2⟩
  have hins : S ⊆ insert m T := by
    intro k hk
    obtain ⟨hkp, hka, hkz⟩ := hS k hk
    have hm' : (m : ℝ) ≤ a := Nat.floor_le (by linarith)
    have hmk : m ≤ k := by exact_mod_cast hm'.trans hka
    rcases hmk.eq_or_lt with he | hl
    · exact mem_insert.mpr (Or.inl he.symm)
    · exact mem_insert.mpr (Or.inr (mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨hl, Nat.le_floor hkz⟩, hkp⟩))
  have hmT : m ∉ T := by simp [T]
  have hhalf : (1 : ℝ) / m ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm)
  have hsum : (∑ k ∈ S, (1 : ℝ) / k) ≤
      log (log z) - log (log a) + 2 * ratioK / log a + 1 / 2 := by
    have h := sum_le_sum_of_subset_of_nonneg (f := fun k : ℕ => (1 : ℝ) / k)
      hins (fun k _ _ => by positivity)
    rw [sum_insert hmT] at h
    have hT : (∑ k ∈ T, (1 : ℝ) / k) ≤
        log (log z) - log (log a) + 2 * ratioK / log a :=
      prime_reciprocal_ratio_bound ha haz
    linarith
  have la := ratioLog_pos ha
  have lz := ratioLog_pos (ha.trans haz)
  have ltwo := ratioLog_pos (le_refl (2 : ℝ))
  have lk : 0 ≤ ratioK := by
    dsimp [ratioK]
    linarith [log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)]
  have hdiv : 2 * ratioK / log a ≤ 2 * ratioK / log 2 :=
    div_le_div_of_nonneg_left (by positivity) ltwo (log_le_log (by norm_num) ha)
  have hpos : 0 < ∏ k ∈ S, (1 - (k : ℝ)⁻¹)⁻¹ :=
    prod_pos fun k hk => inverse_euler_pos (hS k hk).1.two_le
  have hlog : log (∏ k ∈ S, (1 - (k : ℝ)⁻¹)⁻¹) ≤
      (2 * ratioK / log 2 + 3/2) + (log (log z) - log (log a)) := by
    rw [log_prod (fun k hk => (inverse_euler_pos (hS k hk).1.two_le).ne')]
    have h := sum_le_sum (s := S) (fun k hk => log_inverse_euler_le (hS k hk).1.two_le)
    have hc := reciprocal_correction hn hsub
    rw [sum_sub_distrib] at hc
    linarith
  have he := exp_le_exp.mpr hlog
  rw [exp_log hpos, exp_add, exp_sub, exp_log lz, exp_log la] at he
  exact he

/-- Inclusive Euler product over all primes in the real interval `[a,z]`. -/
theorem inclusive_euler_ratio {a z : ℝ} (ha : 2 ≤ a) (haz : a ≤ z) :
    (∏ k ∈ (Nat.primesLE ⌊z⌋₊).filter (fun k : ℕ => a ≤ (k : ℝ)),
      (1 - (k : ℝ)⁻¹)⁻¹) ≤
      exp (2 * (log 4 + 3 + log 2) / log 2 + 3/2) * (log z / log a) := by
  refine inclusive_euler_ratio_subset ha haz fun k hk => ?_
  obtain ⟨hk, ha'⟩ := mem_filter.mp hk
  obtain ⟨hn, hp⟩ := Nat.mem_primesLE.mp hk
  exact ⟨hp, ha', (show (k : ℝ) ≤ (⌊z⌋₊ : ℕ) by exact_mod_cast hn).trans
    (Nat.floor_le (by linarith))⟩

/-- Deleting the primes dividing any `q` preserves the uniform bound. -/
theorem inclusive_euler_ratio_coprime {a z : ℝ} (ha : 2 ≤ a) (haz : a ≤ z) (q : ℕ) :
    (∏ k ∈ (Nat.primesLE ⌊z⌋₊).filter (fun k : ℕ => a ≤ (k : ℝ) ∧ ¬ k ∣ q),
      (1 - (k : ℝ)⁻¹)⁻¹) ≤
      exp (2 * (log 4 + 3 + log 2) / log 2 + 3/2) * (log z / log a) := by
  refine inclusive_euler_ratio_subset ha haz fun k hk => ?_
  obtain ⟨hk, ha', _⟩ := mem_filter.mp hk
  obtain ⟨hn, hp⟩ := Nat.mem_primesLE.mp hk
  exact ⟨hp, ha', (show (k : ℝ) ≤ (⌊z⌋₊ : ℕ) by exact_mod_cast hn).trans
    (Nat.floor_le (by linarith))⟩

end ZetaLean.Mertens

/- Lane N normalized AP sieve. The complement inversion, diagonal calculation, and remainder rearrangement adapt checked local Lane F, PrimeWindow2.audit.lean, lines 11–243. -/

open scoped ArithmeticFunction.Moebius Classical
open Finset

namespace LaneNResume1


private theorem divisorComplement {P d : ℕ} (hP : P ≠ 0) (hd : d ∣ P) :
    P / (P / d) = d := by
  obtain ⟨a, rfl⟩ := hd
  have ha : 0 < a := Nat.pos_of_ne_zero (right_ne_zero_of_mul hP)
  have hd : 0 < d := Nat.pos_of_ne_zero (left_ne_zero_of_mul hP)
  rw [Nat.mul_div_cancel_left _ hd, Nat.mul_div_cancel _ ha]

private theorem sumOverMultiples {P l : ℕ} (hP : P ≠ 0) (hl : l ∣ P) (f : ℕ → ℝ) :
    (∑ d ∈ P.divisors, if l ∣ d then f (P / d) else 0) =
      ∑ d ∈ (P / l).divisors, f d := by
  calc
    _ = ∑ d ∈ P.divisors, (fun a => if l ∣ a then f (P / a) else 0) (P / d) :=
      (Nat.sum_div_divisors P _).symm
    _ = ∑ d ∈ P.divisors, if d ∣ P / l then f d else 0 := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd' := Nat.dvd_of_mem_divisors hd
      change (if l ∣ P / d then f (P / (P / d)) else 0) =
        (if d ∣ P / l then f d else 0)
      simp only [divisorComplement hP hd', Nat.dvd_div_iff_mul_dvd hd',
        Nat.dvd_div_iff_mul_dvd hl, mul_comm d l]
    _ = _ := by
      rw [← Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd hP (Nat.div_dvd_of_dvd hl)]

/-- Repack the numerator into disjoint products j*k, j | d and k | P/d. -/
private theorem normalizedNumerator (s : BoundingSieve) (Q d : ℕ)
    (hd : d ∣ s.prodPrimes) :
    (∑ k ∈ (s.prodPrimes / d).divisors with d * k ≤ Q, s.selbergTerms (d * k)) ≤
      s.nu d * (∑ b ∈ s.prodPrimes.divisors with b ≤ Q, s.selbergTerms b) := by
  let P := s.prodPrimes
  let U := P.divisors.filter (· ≤ Q)
  let K := (P / d).divisors.filter (fun k => d * k ≤ Q)
  have hP : P ≠ 0 := s.prodPrimes_ne_zero
  have hd0 := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP hd)
  have heq : d * (P / d) = P := Nat.mul_div_cancel' hd
  have hcop : d.Coprime (P / d) := by
    apply Nat.coprime_of_squarefree_mul
    rw [heq]
    exact s.prodPrimes_squarefree
  have hjk (j k : ℕ) (hj : j ∈ d.divisors) (hk : k ∈ K) :
      j * k ∈ U := by
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_filter.mp hk
    have hj₁ := Nat.dvd_of_mem_divisors hj
    have hj₂ := Nat.le_of_dvd hd0 hj₁
    apply Finset.mem_filter.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨?_, hP⟩, (Nat.mul_le_mul_right k hj₂).trans hk₂⟩
    rw [← heq]
    exact Nat.mul_dvd_mul hj₁ (Nat.dvd_of_mem_divisors hk₁)
  have hcopk (k : ℕ) (hk : k ∈ K) : k.Coprime d :=
    (hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hk).1)).symm
  have hprod : Set.InjOn (fun jk : ℕ × ℕ => jk.1 * jk.2) (↑(d.divisors ×ˢ K)) := by
    rintro ⟨j,k⟩ h₁ ⟨j',k'⟩ h₂ (he : j*k = j'*k')
    obtain ⟨hj,hk⟩ := Finset.mem_product.mp h₁
    obtain ⟨hj',hk'⟩ := Finset.mem_product.mp h₂
    have hjj : j = j' := by
      have a := Nat.gcd_mul_of_coprime_of_dvd (hcopk k hk) (Nat.dvd_of_mem_divisors hj)
      have b := Nat.gcd_mul_of_coprime_of_dvd (hcopk k' hk') (Nat.dvd_of_mem_divisors hj')
      rw [mul_comm k j, he, mul_comm j' k', b] at a
      exact a.symm
    subst j'
    congr 1
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors hj) he
  have hsum : (∑ j ∈ d.divisors, s.selbergTerms j) = s.selbergTerms d * (s.nu d)⁻¹ := by
    rw [← s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hd, ← Finset.sum_filter,
      Nat.divisors_filter_dvd_of_dvd hP hd]
  have hcompare : s.selbergTerms d * (s.nu d)⁻¹ * (∑ k ∈ K, s.selbergTerms k) ≤
      ∑ b ∈ U, s.selbergTerms b := by
    rw [← hsum, Finset.sum_mul]
    calc
      _ = ∑ j ∈ d.divisors, ∑ k ∈ K, s.selbergTerms (j*k) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        exact (s.selbergTerms_isMultiplicative.map_mul_of_coprime
          ((hcopk k hk).coprime_dvd_right (Nat.dvd_of_mem_divisors hj)).symm).symm
      _ = ∑ b ∈ (d.divisors ×ˢ K).image (fun jk => jk.1 * jk.2), s.selbergTerms b := by
        rw [Finset.sum_image hprod, Finset.sum_product]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (by
          intro b hb
          obtain ⟨⟨j,k⟩, hjk', rfl⟩ := Finset.mem_image.mp hb
          exact hjk j k (Finset.mem_product.mp hjk').1 (Finset.mem_product.mp hjk').2)
        (fun b hb _ => (s.selbergTerms_pos
          (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hb).1)).le)
  change (∑ k ∈ K, s.selbergTerms (d*k)) ≤ s.nu d * ∑ b ∈ U, s.selbergTerms b
  calc
    _ = s.nu d * (s.selbergTerms d * (s.nu d)⁻¹ * (∑ k ∈ K, s.selbergTerms k)) := by
      rw [← mul_assoc, show s.nu d * (s.selbergTerms d * (s.nu d)⁻¹) = s.selbergTerms d by
        field_simp [s.nu_ne_zero hd], Finset.mul_sum]
      exact Finset.sum_congr rfl fun k hk =>
        s.selbergTerms_isMultiplicative.map_mul_of_coprime (hcopk k hk).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hcompare (s.nu_pos_of_dvd_prodPrimes hd).le

theorem selbergCutoffWeights (s : BoundingSieve) (Q : ℕ) (hQ : 1 ≤ Q) :
    let G := ∑ d ∈ s.prodPrimes.divisors with d ≤ Q, s.selbergTerms d
    ∃ w : ℕ → ℝ, w 1 = 1 ∧ s.mainSum (BoundingSieve.lambdaSquared w) = 1 / G ∧
      (∀ d, d ∣ s.prodPrimes → |w d| ≤ 1) ∧
      (∀ d, d ∣ s.prodPrimes → Q < d → w d = 0) := by
  let P := s.prodPrimes
  let U := P.divisors.filter (· ≤ Q)
  let G := ∑ d ∈ U, s.selbergTerms d
  have hP : P ≠ 0 := s.prodPrimes_ne_zero
  have hpd : ∀ d ∈ P.divisors, 0 < s.selbergTerms d :=
    fun _ hd => s.selbergTerms_pos (Nat.dvd_of_mem_divisors hd)
  have hG : 0 < G :=
    (hpd 1 (by simpa using hP)).trans_le
      (Finset.single_le_sum (fun d hd => (hpd d (Finset.mem_filter.mp hd).1).le)
        (Finset.mem_filter.mpr ⟨by simpa using hP, hQ⟩))
  let y (d : ℕ) : ℝ := if d ≤ Q then (μ d : ℝ) * s.selbergTerms d / G else 0
  let F (x : ℕ) : ℝ := ∑ a ∈ x.divisors, (μ (x / a) : ℝ) * y (P / a)
  let w (d : ℕ) : ℝ := F (P / d) / s.nu d
  have hinv {x : ℕ} (hx : 0 < x) : ∑ t ∈ x.divisors, F t = y (P / x) := by
    apply (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
      (f := F) (g := fun t => y (P / t))).mpr _ x hx
    intro n _
    rw [Nat.sum_divisorsAntidiagonal' (fun a b => (μ a : ℝ) * y (P / b))]
  have hmul {d : ℕ} (hd : d ∣ P) : s.nu d * w d = F (P / d) := by
    change s.nu d * (F (P / d) / s.nu d) = F (P / d)
    field_simp [s.nu_ne_zero hd]
  have hdiag {l : ℕ} (hl : l ∣ P) :
      (∑ d ∈ P.divisors, if l ∣ d then s.nu d * w d else 0) = y l := by
    calc
      _ = ∑ d ∈ P.divisors, if l ∣ d then F (P / d) else 0 := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [hmul (Nat.dvd_of_mem_divisors hd)]
      _ = ∑ t ∈ (P / l).divisors, F t := sumOverMultiples hP hl F
      _ = y l := by
        rw [hinv (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP (Nat.div_dvd_of_dvd hl))),
          divisorComplement hP hl]
  have hμ {d : ℕ} (hd : d ∈ P.divisors) : |(μ d : ℝ)| = 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree
      (s.squarefree_of_mem_divisors_prodPrimes hd)
  have hyy {d : ℕ} (hd : d ∈ P.divisors) : |y d| =
      if d ≤ Q then s.selbergTerms d / G else 0 := by
    dsimp [y]
    split_ifs
    · rw [abs_div, abs_mul, hμ hd, abs_of_pos (hpd d hd), abs_of_pos hG, one_mul]
    · simp
  have hySum : ∑ d ∈ P.divisors, |y d| = 1 := by
    rw [Finset.sum_congr rfl (fun d hd => hyy hd), ← Finset.sum_filter,
      ← Finset.sum_div]
    exact div_self hG.ne'
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · have hν := s.nu_mult.map_one
    change F (P / 1) / s.nu 1 = 1
    rw [Nat.div_one, hν, div_one]
    change (∑ a ∈ P.divisors, (μ (P / a) : ℝ) * y (P / a)) = 1
    rw [Nat.sum_div_divisors P (fun a => (μ a : ℝ) * y a), ← hySum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [hyy hd]
    by_cases h : d ≤ Q
    · rw [if_pos h]
      simp only [y, if_pos h]
      have hsq : (μ d : ℝ) ^ 2 = 1 := by
        rw [← sq_abs, hμ hd, one_pow]
      calc
        _ = (μ d : ℝ) ^ 2 * (s.selbergTerms d / G) := by ring
        _ = _ := by rw [hsq, one_mul]
    · simp [y, h]
  · change s.mainSum (BoundingSieve.lambdaSquared w) = 1 / G
    rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
    calc
      _ = ∑ l ∈ P.divisors, if l ≤ Q then s.selbergTerms l / G ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun l hl => ?_
        rw [hdiag (Nat.dvd_of_mem_divisors hl)]
        by_cases h : l ≤ Q
        · simp only [y, if_pos h]
          have hsq : (μ l : ℝ) ^ 2 = 1 := by
            rw [← sq_abs, hμ hl, one_pow]
          rw [div_pow, mul_pow, hsq, one_mul]
          field_simp [(hpd l hl).ne', hG.ne']
        · simp [y, h]
      _ = _ := by
        rw [← Finset.sum_filter, ← Finset.sum_div]
        change G / G ^ 2 = _
        field_simp [hG.ne']
  · intro d hd
    have hdν := s.nu_pos_of_dvd_prodPrimes hd
    have hPdiv : d * (P / d) = P := Nat.mul_div_cancel' hd
    have hbound : |F (P / d)| ≤ s.nu d := by
      change |∑ a ∈ (P / d).divisors, (μ ((P / d) / a) : ℝ) * y (P / a)| ≤ _
      rw [← Nat.sum_div_divisors (P/d) (fun a => (μ ((P/d)/a) : ℝ) * y (P/a))]
      calc
        _ ≤ ∑ k ∈ (P/d).divisors, |(μ ((P/d)/((P/d)/k)) : ℝ) * y (P/((P/d)/k))| := by
          simpa only [Real.norm_eq_abs] using norm_sum_le (s := (P/d).divisors)
            (fun k => (μ ((P/d)/((P/d)/k)) : ℝ) * y (P/((P/d)/k)))
        _ ≤ ∑ k ∈ (P/d).divisors, if d*k ≤ Q then s.selbergTerms (d*k) / G else 0 := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk' := Nat.dvd_of_mem_divisors hk
          have hd' := Nat.div_dvd_of_dvd hd
          have hnd : P/d ≠ 0 := ne_zero_of_dvd_ne_zero hP hd'
          have hdk : d*k ∣ P := hPdiv ▸ Nat.mul_dvd_mul (dvd_refl d) hk'
          have heq : P / ((P/d)/k) = d*k := by
            calc
              _ = (d*(P/d))/((P/d)/k) := by rw [hPdiv]
              _ = _ := by rw [Nat.mul_div_assoc _ (Nat.div_dvd_of_dvd hk'), divisorComplement hnd hk']
          rw [heq, abs_mul, hyy (Nat.mem_divisors.mpr ⟨hdk,hP⟩)]
          have hw₀ : 0 ≤ (if d * k ≤ Q then s.selbergTerms (d * k) / G else 0) := by
            split_ifs
            · exact div_nonneg (s.selbergTerms_pos hdk).le hG.le
            · exact le_rfl
          apply mul_le_of_le_one_left hw₀
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := (P/d)/((P/d)/k))
        _ = (∑ k ∈ (P/d).divisors with d*k ≤ Q, s.selbergTerms (d*k)) / G := by
          rw [← Finset.sum_filter, ← Finset.sum_div]
        _ ≤ _ := (div_le_iff₀ hG).2 (normalizedNumerator s Q d hd)
    change |F (P / d) / s.nu d| ≤ 1
    rw [abs_div, abs_of_pos hdν]
    exact (div_le_one hdν).2 hbound
  · intro d hd hh
    change F (P / d) / s.nu d = 0
    have hzero : F (P / d) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      have hda : d ∣ P / a := by
        have ha' := Nat.dvd_of_mem_divisors ha
        rw [Nat.dvd_div_iff_mul_dvd hd] at ha'
        exact (Nat.dvd_div_iff_mul_dvd
          ((Nat.dvd_of_mem_divisors ha).trans (Nat.div_dvd_of_dvd hd))).mpr
            (by rwa [mul_comm])
      have hpos : 0 < P / a := Nat.pos_of_ne_zero
        (ne_zero_of_dvd_ne_zero hP (Nat.div_dvd_of_dvd
          ((Nat.dvd_of_mem_divisors ha).trans (Nat.div_dvd_of_dvd hd))))
      simp [y, not_le.mpr (hh.trans_le (Nat.le_of_dvd hpos hda))]
    rw [hzero, zero_div]

/-- With unit-scale discrepancy and local density `1/d`, the crude
bound on the optimized cutoff weights gives polynomial error. -/
theorem selbergNormalizedSieve (s : BoundingSieve) (Q : ℕ) (hQ : 1 ≤ Q)
    {E : ℝ} (hE : 0 ≤ E)
    (hrem : ∀ d ∈ s.prodPrimes.divisors, |s.rem d| ≤ E) :
    let G := ∑ d ∈ s.prodPrimes.divisors with d ≤ Q, s.selbergTerms d
    s.siftedSum ≤ s.totalMass / G + E * (Q : ℝ) ^ 2 := by
  obtain ⟨w, hw, hmain, hcoef, hsupport⟩ := selbergCutoffWeights s Q hQ
  let P := s.prodPrimes
  let U := P.divisors.filter (· ≤ Q)
  let G := ∑ d ∈ U, s.selbergTerms d
  have hP : P ≠ 0 := s.prodPrimes_ne_zero
  have hsum : ∑ a ∈ P.divisors, |w a| ≤ (Q : ℝ) := by
    calc
      _ = ∑ a ∈ U, |w a| := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun a ha => ?_
        by_cases h : a ≤ Q
        · simp [h]
        · simp [h, hsupport a (Nat.dvd_of_mem_divisors ha) (lt_of_not_ge h)]
      _ ≤ ∑ _a ∈ U, (1 : ℝ) :=
        Finset.sum_le_sum fun a ha => hcoef a (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ha).1)
      _ ≤ (Q : ℝ) := by
        have hs : U ⊆ Finset.Icc 1 Q := by
          intro a ha
          obtain ⟨haP, haQ⟩ := Finset.mem_filter.mp ha
          exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors haP, haQ⟩
        have hcard : U.card ≤ Q := (Finset.card_le_card hs).trans (by simp)
        simpa using (show (U.card : ℝ) ≤ (Q : ℝ) by exact_mod_cast hcard)
  have hlambda (d : ℕ) (hd : d ∈ P.divisors) :
      BoundingSieve.lambdaSquared w d =
      ∑ a ∈ P.divisors, ∑ b ∈ P.divisors,
        if d = a.lcm b then w a * w b else 0 := by
    rw [BoundingSieve.lambdaSquared,
      ← Nat.divisors_filter_dvd_of_dvd hP (Nat.dvd_of_mem_divisors hd)]
    simp_rw [Finset.sum_filter, Finset.ite_sum_zero, ← ite_and]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases h : d = a.lcm b
    · simp [h, Nat.dvd_lcm_left, Nat.dvd_lcm_right]
    · simp [h]
  have R (d : ℕ) :
      0 ≤ ∑ a ∈ P.divisors, ∑ b ∈ P.divisors,
        if d = a.lcm b then |w a| * |w b| else 0 := by
    refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
    split_ifs <;> positivity
  have habs (d : ℕ) (hd : d ∈ P.divisors) :
      |BoundingSieve.lambdaSquared w d| ≤
        ∑ a ∈ P.divisors, ∑ b ∈ P.divisors,
          if d = a.lcm b then |w a| * |w b| else 0 := by
    rw [hlambda d hd, ← Real.norm_eq_abs]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    split_ifs <;> simp [Real.norm_eq_abs]
  have herror : s.errSum (BoundingSieve.lambdaSquared w) ≤ E * (Q : ℝ) ^ 2 := by
    unfold BoundingSieve.errSum
    calc
      _ ≤ ∑ d ∈ P.divisors, E *
          ∑ a ∈ P.divisors, ∑ b ∈ P.divisors,
            if d = a.lcm b then |w a| * |w b| else 0 := by
        refine Finset.sum_le_sum fun d hd => ?_
        rw [mul_comm E]
        exact mul_le_mul (habs d hd) (hrem d hd) (abs_nonneg _) (R d)
      _ = E * (∑ a ∈ P.divisors, |w a|) ^ 2 := by
        rw [← Finset.mul_sum, sq, Finset.sum_mul]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hab : a.lcm b ∈ P.divisors :=
          Nat.mem_divisors.mpr ⟨Nat.lcm_dvd (Nat.dvd_of_mem_divisors ha)
            (Nat.dvd_of_mem_divisors hb), hP⟩
        exact Finset.sum_ite_eq_of_mem' _ _ _ hab
      _ ≤ _ := by
        gcongr
  change s.siftedSum ≤ s.totalMass / G + _
  calc
    _ ≤ s.totalMass * s.mainSum (BoundingSieve.lambdaSquared w) +
          s.errSum (BoundingSieve.lambdaSquared w) :=
      s.siftedSum_le_mainSum_errSum_of_upperMoebius _
        (BoundingSieve.upperMoebius_lambdaSquared w hw)
    _ ≤ _ := by
      rw [hmain, mul_one_div]
      exact add_le_add le_rfl herror

theorem reciprocalSelbergTerm (s : BoundingSieve) (d : ℕ)
    (hν : ∀ n, s.nu n = (n : ℝ)⁻¹) :
    s.selbergTerms d = (d.totient : ℝ)⁻¹ := by
  have hφ : (d.totient : ℝ) = d * ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have hr := congrArg (fun r : ℚ => (r : ℝ)) (Nat.totient_eq_mul_prod_factors d)
    push_cast at hr
    exact hr
  rw [s.selbergTerms_apply, hφ, mul_inv, Finset.prod_inv_distrib]
  simp_rw [hν]
/-- Count the positive progression through its first positive residue r.
The direct real floor bound keeps the discrepancy at exactly one. -/
theorem realResidueDiscrepancy {v : ℝ} (hv : 0 ≤ v) {d : ℕ} (hd : 0 < d) (a : ℕ) :
    |(((Finset.Ioc 0 ⌊v⌋₊).filter (· ≡ a [MOD d])).card : ℝ) - v / d| ≤ 1 := by
  let r := if a % d = 0 then d else a % d
  have hm := Nat.mod_lt a hd
  have hr : 0 < r := by dsimp [r]; split_ifs <;> omega
  have hrd : r ≤ d := by dsimp [r]; split_ifs <;> omega
  have hra : r ≡ a [MOD d] := by
    dsimp [r]; split_ifs with h
    · simp [Nat.ModEq, h]
    · exact Nat.mod_modEq a d
  let N := ⌊v⌋₊
  let C := (N + d - r) / d
  have hcount : (((Finset.Ioc 0 N).filter (· ≡ a [MOD d])).card) = C := by
    rw [← Finset.card_range C]
    symm
    apply Finset.card_bij (fun k _ => r + d*k)
    · intro k hk
      have hk' : k + 1 ≤ C := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
      have hle := (Nat.le_div_iff_mul_le hd).mp hk'
      rw [Nat.add_mul, Nat.one_mul, mul_comm k d] at hle
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [mul_comm d k, Nat.add_mul_modulus_modEq_iff]
      exact hra
    · intro i _ j _ h
      exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel h)
    · intro n hn
      obtain ⟨hnI,hna⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn0,hnN⟩ := Finset.mem_Ioc.mp hnI
      have hnr := hna.trans hra.symm
      have hrn : r ≤ n := by
        by_contra! hlt
        have hr' : n % d = r % d := hnr
        rw [Nat.mod_eq_of_lt (hlt.trans_le hrd)] at hr'
        rcases hrd.lt_or_eq with h | h
        · rw [Nat.mod_eq_of_lt h] at hr'; omega
        · rw [h, Nat.mod_self] at hr'; omega
      obtain ⟨k,hk⟩ := (Nat.modEq_iff_exists_eq_add hrn).mp hnr.symm
      have hle : (k+1)*d ≤ N+d-r := by
        rw [Nat.add_mul, Nat.one_mul, mul_comm k d]
        omega
      have hC := (Nat.le_div_iff_mul_le hd).mpr hle
      exact ⟨k, Finset.mem_range.mpr (Nat.lt_of_succ_le hC), hk.symm⟩
  have hnle : (N : ℝ) ≤ v := Nat.floor_le hv
  have hnlt : v < (N : ℝ) + 1 := Nat.lt_floor_add_one v
  have hCle : C * d ≤ N + d - r := Nat.div_mul_le_self _ _
  have hClt : N + d - r < (C + 1) * d := by
    have ha := Nat.mod_add_div (N + d - r) d
    have hb := Nat.mod_lt (N + d - r) hd
    change (N + d - r) % d + d*C = N + d - r at ha
    rw [Nat.add_mul, Nat.one_mul, mul_comm C d]
    omega
  have hnsub : r ≤ N + d := by omega
  have hCle' : (C : ℝ) * d ≤ (N : ℝ) + d - r := by
    have h : ((C*d+r : ℕ) : ℝ) ≤ ((N+d : ℕ) : ℝ) := by exact_mod_cast (by omega : C*d+r ≤ N+d)
    push_cast at h
    linarith only [h]
  have hClt' : (N : ℝ) + d + 1 ≤ ((C : ℝ) + 1) * d + r := by
    exact_mod_cast (by omega : N+d+1 ≤ (C+1)*d+r)
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hrd' : (r : ℝ) ≤ d := by exact_mod_cast hrd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  change |(((Finset.Ioc 0 N).filter (· ≡ a [MOD d])).card : ℝ) - v / d| ≤ 1
  rw [hcount, abs_sub_le_iff]
  constructor
  · have h : (C : ℝ) ≤ v / d + 1 := by
      rw [show v / (d : ℝ) + 1 = (v + d) / d by field_simp [hd'.ne'], le_div_iff₀ hd']
      linarith only [hCle', hnle, hr']
    linarith only [h]
  · have h : v / d ≤ (C : ℝ) + 1 := by
      rw [div_le_iff₀ hd']
      linarith only [hClt', hnlt, hrd']
    linarith only [h]

private theorem modEqDvdCRT {q d : ℕ} (hcop : q.Coprime d) (a : ℕ) :
    ∃ b : ℕ, ∀ n : ℕ, (n ≡ a [MOD q] ∧ d ∣ n) ↔ n ≡ b [MOD q*d] := by
  let b := Nat.chineseRemainder hcop a 0
  refine ⟨b, fun n => ?_⟩
  constructor
  · rintro ⟨hn, hd⟩
    exact Nat.chineseRemainder_modEq_unique hcop hn (by simpa [Nat.ModEq] using Nat.mod_eq_zero_of_dvd hd)
  · intro hn
    have h := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mpr hn
    exact ⟨h.1.trans b.prop.1, Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using h.2.trans b.prop.2)⟩

/-- Quantitative Selberg upper bound in a concrete AP, for every squarefree
sieving product coprime to q and the requested real endpoint and cutoff. -/
theorem progressionSelberg {q P : ℕ} (hq : 0 < q) (hP : Squarefree P) (hcop : q.Coprime P)
    (a : ℕ) {v R : ℝ} (hv : 0 ≤ v) (hR : 1 ≤ R) :
    let H := ∑ d ∈ P.divisors.filter (fun (d : ℕ) => (d : ℝ) ≤ R), (Nat.totient d : ℝ)⁻¹
    (((((Finset.Ioc 0 ⌊v⌋₊).filter (· ≡ a [MOD q])).filter (P.Coprime ·)).card : ℝ)) ≤
      v / ((q : ℝ) * H) + R ^ 2 := by
  let S := (Finset.Ioc 0 ⌊v⌋₊).filter (· ≡ a [MOD q])
  let ν : ArithmeticFunction ℝ := ⟨fun n => (n : ℝ)⁻¹, by simp⟩
  let s : BoundingSieve := {
    support := S
    prodPrimes := P
    prodPrimes_squarefree := hP
    weights := fun _ => 1
    weights_nonneg := fun _ => zero_le_one
    totalMass := v / q
    nu := ν
    nu_mult := ⟨by change ((1 : ℕ) : ℝ)⁻¹ = 1; simp,
      fun {b c} _ => by change ((↑(b * c) : ℝ))⁻¹ = (b : ℝ)⁻¹ * (c : ℝ)⁻¹
                        simp [Nat.cast_mul, mul_comm]⟩
    nu_pos_of_prime := fun p hp _ => inv_pos.mpr (by exact_mod_cast hp.pos)
    nu_lt_one_of_prime := fun p hp _ => inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  }
  have hν : ∀ d, s.nu d = (d : ℝ)⁻¹ := fun _ => rfl
  have hrem : ∀ d ∈ s.prodPrimes.divisors, |s.rem d| ≤ (1 : ℝ) := by
    intro d hd
    obtain ⟨b, hb⟩ := modEqDvdCRT (hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hd)) a
    have hdisc := realResidueDiscrepancy hv (Nat.mul_pos hq (Nat.pos_of_mem_divisors hd)) b
    have hsum : s.multSum d = (((Finset.Ioc 0 ⌊v⌋₊).filter (· ≡ b [MOD q*d])).card : ℝ) := by
      change (∑ n ∈ S, if d ∣ n then (1 : ℝ) else 0) = _
      dsimp only [S]
      rw [← Finset.sum_filter, Finset.filter_filter]
      simp_rw [hb, Finset.sum_const, nsmul_eq_mul, mul_one]
    unfold BoundingSieve.rem
    rw [hsum, hν, show s.totalMass = v / (q : ℝ) from rfl, mul_comm ((d : ℝ)⁻¹), ← div_eq_mul_inv, div_div]
    simpa only [Nat.cast_mul] using hdisc
  let Q := ⌊R⌋₊
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hQ : 1 ≤ Q := Nat.le_floor (by simpa using hR)
  have hbound := selbergNormalizedSieve s Q hQ zero_le_one hrem
  simp_rw [reciprocalSelbergTerm s _ hν] at hbound
  have hs : s.siftedSum = ((S.filter (P.Coprime ·)).card : ℝ) := by
    change (∑ n ∈ S, if P.Coprime n then (1 : ℝ) else 0) = _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hs, one_mul, div_div] at hbound
  have hfilters : ∀ d : ℕ, d ≤ Q ↔ (d : ℝ) ≤ R := fun d => Nat.le_floor_iff hR0
  simp_rw [hfilters] at hbound
  have hQR : (Q : ℝ) ≤ R := Nat.floor_le hR0
  exact hbound.trans (add_le_add_right (pow_le_pow_left₀ (Nat.cast_nonneg Q) hQR 2) _)

end LaneNResume1

/- Least-prime partition of an AP and telescoping of its sieve densities. -/

open Finset
open scoped Classical
noncomputable section
namespace LaneNResume1Lower

private def prodPrimes (S : Finset ℕ) : ℕ := ∏ p ∈ S, p
private def sievePrefix (S : Finset ℕ) (p : ℕ) : Finset ℕ := S.filter (· < p)
private def mass (S : Finset ℕ) : ℝ := ∏ p ∈ S, (1 - (p : ℝ)⁻¹)

private theorem prefixInsert {S : Finset ℕ} {p x : ℕ} (h : ∀ j ∈ S, j < p)
    (hx : x ∈ S) : sievePrefix (insert p S) x = sievePrefix S x := by
  ext j
  simp only [sievePrefix, mem_filter, mem_insert]
  have hxp := h x hx
  grind

private theorem prefixTop {S : Finset ℕ} {p : ℕ} (h : ∀ j ∈ S, j < p) :
    sievePrefix (insert p S) p = S := by
  ext j
  simp only [sievePrefix, mem_filter, mem_insert]
  grind

/-- Disjoint least-sieving-prime partition of rejected elements. -/
theorem leastPrimePartition (A S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (A.filter ((prodPrimes S).Coprime ·)).card +
      ∑ p ∈ S, (A.filter (fun n => (prodPrimes (sievePrefix S p)).Coprime n ∧ p ∣ n)).card =
      A.card := by
  revert hS
  induction S using Finset.induction_on_max with
  | empty => simp [prodPrimes]
  | insert p S h ih =>
    intro hs
    have hp : p.Prime := hs p (Finset.mem_insert_self p S)
    have hnot : p ∉ S := fun hm => (lt_irrefl p) (h p hm)
    have he := ih fun j hj => hs j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hnot, prefixTop h]
    have hsum : (∑ x ∈ S, (A.filter
        (fun n => (prodPrimes (sievePrefix (insert p S) x)).Coprime n ∧ x ∣ n)).card) = _ :=
      Finset.sum_congr rfl fun x hx => by rw [prefixInsert h hx]
    rw [hsum]
    let B := A.filter ((prodPrimes S).Coprime ·)
    have hsplit := Finset.card_filter_add_card_filter_not (s := B) (fun n => p ∣ n)
    have hs₁ : B.filter (fun n => p ∣ n) =
        A.filter (fun n => (prodPrimes S).Coprime n ∧ p ∣ n) := by
      simp [B, Finset.filter_filter]
    have hs₂ : B.filter (fun n => ¬p ∣ n) = A.filter ((prodPrimes (insert p S)).Coprime ·) := by
      ext n
      have hprod : prodPrimes (insert p S) = p * prodPrimes S := by
        exact Finset.prod_insert hnot
      have hc : (prodPrimes (insert p S)).Coprime n ↔
          ¬p ∣ n ∧ (prodPrimes S).Coprime n := by
        rw [hprod, Nat.coprime_mul_iff_left, hp.coprime_iff_not_dvd]
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, hc]
      tauto
    rw [hs₁, hs₂] at hsplit
    change _ = A.card
    change (B.card + _) = A.card at he
    omega

/-- Finite Euler product telescoping, in the same sievePrefix order. -/
theorem leastPrimeTelescope (S : Finset ℕ) :
    mass S + (∑ p ∈ S, mass (sievePrefix S p) / (p : ℝ)) = 1 := by
  induction S using Finset.induction_on_max with
  | empty => simp [mass]
  | insert p S h ih =>
    have hnot : p ∉ S := fun hm => (lt_irrefl p) (h p hm)
    rw [Finset.sum_insert hnot, prefixTop h]
    have hsum : (∑ x ∈ S, mass (sievePrefix (insert p S) x) / (x : ℝ)) = _ :=
      Finset.sum_congr rfl fun x hx => by rw [prefixInsert h hx]
    rw [hsum, show mass (insert p S) = (1 - (p : ℝ)⁻¹) * mass S by
      simp [mass, Finset.prod_insert hnot], div_eq_mul_inv]
    linarith only [ih, show (1 - (p : ℝ)⁻¹) * mass S + mass S * (p : ℝ)⁻¹ = mass S by ring]

private def AP (v : ℝ) (q a : ℕ) : Finset ℕ :=
  (Finset.Ioc 0 ⌊v⌋₊).filter (· ≡ a [MOD q])

private theorem memAP {v : ℝ} (hv : 0 ≤ v) {q a n : ℕ} :
    n ∈ AP v q a ↔ 0 < n ∧ (n : ℝ) ≤ v ∧ n ≡ a [MOD q] := by
  simp [AP, Finset.mem_Ioc, Nat.le_floor_iff hv, and_assoc]

private theorem rescalePiece {v : ℝ} (hv : 0 ≤ v) {p q a b : ℕ}
    (hp : p.Prime) (S : Finset ℕ) (hS : ∀ j ∈ S, j.Prime) 
    (hres : ∀ m : ℕ, p*m ≡ a [MOD q] ↔ m ≡ b [MOD q]) :
    ((AP v q a).filter (fun n => (prodPrimes (sievePrefix S p)).Coprime n ∧ p ∣ n)).card =
    ((AP (v / (p : ℝ)) q b).filter ((prodPrimes (sievePrefix S p)).Coprime ·)).card := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hcop : (prodPrimes (sievePrefix S p)).Coprime p := by
    apply Nat.coprime_prod_left_iff.mpr
    intro j hj
    obtain ⟨hjS, hjp⟩ := Finset.mem_filter.mp hj
    exact (hS j hjS).coprime_iff_not_dvd.mpr (fun hd =>
      ((Nat.dvd_prime hp).mp hd).elim (hS j hjS).ne_one (Nat.ne_of_lt hjp))
  symm
  apply Finset.card_bij (fun m _ => p*m)
  · intro m hm
    rw [Finset.mem_filter, memAP (div_nonneg hv hp'.le)] at hm
    rw [Finset.mem_filter, memAP hv]
    refine ⟨⟨Nat.mul_pos hp.pos hm.1.1, ?_, (hres m).mpr hm.1.2.2⟩,
      Nat.coprime_mul_iff_right.mpr ⟨hcop, hm.2⟩, dvd_mul_right p m⟩
    push_cast
    rw [mul_comm]
    exact (le_div_iff₀ hp').mp hm.1.2.1
  · intro m _ n _ h
    exact Nat.eq_of_mul_eq_mul_left hp.pos h
  · intro n hn
    rw [Finset.mem_filter, memAP hv] at hn
    obtain ⟨m, rfl⟩ := hn.2.2
    refine ⟨m, ?_, rfl⟩
    rw [Finset.mem_filter, memAP (div_nonneg hv hp'.le)]
    refine ⟨⟨by have hh := hn.1.1; exact Nat.pos_of_ne_zero (by intro hz; simp [hz] at hh), ?_, (hres m).mp hn.1.2.2⟩,
      (Nat.coprime_mul_iff_right.mp hn.2.1).2⟩
    apply (le_div_iff₀ hp').mpr
    simpa [Nat.cast_mul, mul_comm] using hn.1.2.1

/-- To get a lower bound, bound the rescaled least-prime pieces from above.
The pointwise and accumulated Rankin-tail errors remain explicit inputs. -/
theorem progressionLowerFromPieces (q a : ℕ) {v : ℝ} (hv : 0 ≤ v) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (b : ℕ → ℕ)
    (hres : ∀ p ∈ S, ∀ m : ℕ, p*m ≡ a [MOD q] ↔ m ≡ b p [MOD q])
    (err : ℕ → ℝ) {δ : ℝ}
    (hbase : v / (q : ℝ) - 1 ≤ ((AP v q a).card : ℝ))
    (hpiece : ∀ p ∈ S,
      (((AP (v/(p : ℝ)) q (b p)).filter ((prodPrimes (sievePrefix S p)).Coprime ·)).card : ℝ)
       ≤ (v / (q : ℝ)) * (mass (sievePrefix S p) / (p : ℝ)) + err p)
    (herr : (∑ p ∈ S, err p) ≤ δ) :
    v / (q : ℝ) * mass S - (1 + δ) ≤
      (((AP v q a).filter ((prodPrimes S).Coprime ·)).card : ℝ) := by
  have hpart := congrArg (fun n : ℕ => (n : ℝ)) (leastPrimePartition (AP v q a) S hS)
  push_cast at hpart
  have hpieces := Finset.sum_le_sum (fun p hp => hpiece p hp)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hpieces
  have hcongr : (∑ p ∈ S, (((AP v q a).filter
    (fun n => (prodPrimes (sievePrefix S p)).Coprime n ∧ p ∣ n)).card : ℝ)) =
    ∑ p ∈ S, (((AP (v/(p : ℝ)) q (b p)).filter ((prodPrimes (sievePrefix S p)).Coprime ·)).card : ℝ) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    exact congrArg (fun n : ℕ => (n : ℝ)) (rescalePiece hv (hS p hp) S hS (hres p hp))
  rw [hcongr] at hpart
  have ht := congrArg (fun x : ℝ => (v / (q : ℝ)) * x) (leastPrimeTelescope S)
  rw [mul_add, mul_one] at ht
  linarith only [hpart, hpieces, ht, hbase, herr]

end LaneNResume1Lower

/- Rankin's bound for the finite totient denominator. -/

open Finset
open scoped Classical
namespace LaneNResume3
noncomputable section

private def wt (t : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => (n : ℝ) ^ t / (n.totient : ℝ), by simp⟩

private theorem wt_mult (t : ℝ) : (wt t).IsMultiplicative := by
  refine ⟨by simp [wt], ?_⟩
  intro i j hij
  change ((i*j : ℕ) : ℝ)^t / ((i*j).totient : ℝ) = _
  rw [Nat.totient_mul hij, Nat.cast_mul, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
  exact mul_div_mul_comm _ _ _ _

/-- The full tilted totient denominator factors, relative to the untilted denominator. -/
theorem tiltedEuler {P : ℕ} (hP : Squarefree P) (t : ℝ) :
    (∑ d ∈ P.divisors, (d : ℝ)^t / (d.totient : ℝ)) =
      (∑ d ∈ P.divisors, (d.totient : ℝ)⁻¹) *
        ∏ p ∈ P.primeFactors, (1 + ((p : ℝ)^t - 1) / (p : ℝ)) := by
  have htilt := ((wt_mult t).prodPrimeFactors_one_add_of_squarefree hP).symm
  have hbase := ((wt_mult 0).prodPrimeFactors_one_add_of_squarefree hP).symm
  simp only [wt, ArithmeticFunction.coe_mk, Real.rpow_zero, one_div] at htilt hbase
  rw [htilt, hbase, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
  have htot : (p.totient : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.totient_prime hprime, Nat.cast_sub hprime.one_lt.le, Nat.cast_one]
  rw [htot]
  field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
  ring

/-- Relative Rankin tail, before bounding the finite Euler correction. -/
theorem rankinEuler {P : ℕ} (hP : Squarefree P) {R t : ℝ} (hR : 0 < R) (ht : 0 ≤ t) :
    (∑ d ∈ P.divisors.filter (fun (d : ℕ) => R < (d : ℝ)), (d.totient : ℝ)⁻¹) ≤
      R ^ (-t) * (∑ d ∈ P.divisors, (d.totient : ℝ)⁻¹) *
        ∏ p ∈ P.primeFactors, (1 + ((p : ℝ)^t - 1) / (p : ℝ)) := by
  calc
    _ ≤ ∑ d ∈ P.divisors.filter (fun (d : ℕ) => R < (d : ℝ)),
          R ^ (-t) * ((d : ℝ)^t / (d.totient : ℝ)) := by
      refine Finset.sum_le_sum fun d hd => ?_
      have hcut := (Finset.mem_filter.mp hd).2
      have hle : 1 ≤ R ^ (-t) * (d : ℝ)^t := by
        rw [Real.rpow_neg hR.le]
        exact one_le_inv_mul₀ (Real.rpow_pos_of_pos hR _) |>.2
          (Real.rpow_le_rpow hR.le hcut.le ht)
      rw [← mul_div_assoc, ← one_div]
      exact div_le_div_of_nonneg_right hle (by positivity)
    _ ≤ ∑ d ∈ P.divisors, R ^ (-t) * ((d : ℝ)^t / (d.totient : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    _ = _ := by rw [← Finset.mul_sum, tiltedEuler hP, mul_assoc]

/-- Uniform loss for an arbitrary subset of primes at most the prefix scale. -/
theorem eulerCorrection {P : ℕ} {y A : ℝ} (hy : 1 < y)
    (hyP : ∀ p ∈ P.primeFactors, (p : ℝ) ≤ y)
    (hM : (∑ p ∈ P.primeFactors, Real.log (p : ℝ) / (p : ℝ)) ≤ A * Real.log y) :
    (∏ p ∈ P.primeFactors, (1 + ((p : ℝ) ^ (1 / Real.log y) - 1) / (p : ℝ))) ≤
      Real.exp (Real.exp 1 * A) := by
  have hylog := Real.log_pos hy
  have hav : ∀ p ∈ P.primeFactors, 0 ≤ (Real.log (p : ℝ) / Real.log y) ∧
      Real.log (p : ℝ) / Real.log y ≤ 1 := by
    intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    refine ⟨div_nonneg (Real.log_pos hp1).le hylog.le, (div_le_one hylog).2 ?_⟩
    exact Real.log_le_log (by positivity) (hyP p hp)
  have chord (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) : Real.exp x - 1 ≤ Real.exp 1 * x := by
    have h := Real.add_one_le_exp (-x)
    have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos x).le
    rw [show Real.exp (-x) * Real.exp x = 1 by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]] at h'
    have h'' := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx') hx
    nlinarith only [h', h'']
  let f (p : ℕ) : ℝ := ((p : ℝ)^(1 / Real.log y) - 1) / (p : ℝ)
  have hpoint : ∀ p ∈ P.primeFactors, f p ≤
      (Real.exp 1 / Real.log y) * (Real.log (p : ℝ) / (p : ℝ)) := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    dsimp [f]
    rw [Real.rpow_def_of_pos hp0, mul_one_div]
    refine (div_le_div_of_nonneg_right (chord _ (hav p hp).1 (hav p hp).2) hp0.le).trans_eq ?_
    ring
  change (∏ p ∈ P.primeFactors, (1 + f p)) ≤ _
  calc
    _ ≤ Real.exp (∑ p ∈ P.primeFactors, f p) := by
      apply Real.prod_one_add_le_exp_sum
      intro p
      by_cases h : p = 0
      · simp [f, h]
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast Nat.pos_of_ne_zero h
      exact div_nonneg (sub_nonneg.mpr (Real.one_le_rpow hp1 (by positivity))) (by positivity)
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ ∑ p ∈ P.primeFactors, (Real.exp 1 / Real.log y) * (Real.log (p : ℝ) / (p : ℝ)) :=
          Finset.sum_le_sum hpoint
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          refine (mul_le_mul_of_nonneg_left hM (by positivity)).trans_eq ?_
          field_simp [hylog.ne']

/-- Prefix tail with the actual `R = z^h` and `exp(-h log z/log y)` decay. -/
theorem rankinPrefix {P : ℕ} (hP : Squarefree P) {z y h A : ℝ} (hz : 1 < z) (hy : 1 < y)
    (hyP : ∀ p ∈ P.primeFactors, (p : ℝ) ≤ y)
    (hM : (∑ p ∈ P.primeFactors, Real.log (p : ℝ) / (p : ℝ)) ≤ A * Real.log y) :
    (∑ d ∈ P.divisors.filter (fun (d : ℕ) => z^h < (d : ℝ)), (d.totient : ℝ)⁻¹) ≤
      (∑ d ∈ P.divisors, (d.totient : ℝ)⁻¹) * Real.exp (Real.exp 1 * A) *
        Real.exp (-(h * Real.log z / Real.log y)) := by
  have hz0 : 0 < z := by linarith
  have hylog := Real.log_pos hy
  have hpow : (z^h) ^ (-(1 / Real.log y)) = Real.exp (-(h * Real.log z / Real.log y)) := by
    rw [← Real.rpow_mul hz0.le, Real.rpow_def_of_pos hz0]
    congr 1
    ring
  have hb := rankinEuler hP (Real.rpow_pos_of_pos hz0 h) (one_div_nonneg.mpr hylog.le)
  rw [hpow] at hb
  refine hb.trans ((mul_le_mul_of_nonneg_left (eulerCorrection hy hyP hM) (by positivity)).trans_eq ?_)
  ring

end
end LaneNResume3

/- Summing the Rankin losses over the least-prime partition. -/

open Finset
open scoped Classical
namespace LaneNResume3

/-- Inverting the truncated denominator costs at most twice its relative deficit. -/
theorem inverseCutoff {H H₀ δ : ℝ} (h₀ : 0 < H₀) (hδ : δ ≤ 1/2)
    (hδ₀ : 0 ≤ δ) (hTail : H₀ - H ≤ δ * H₀) : H⁻¹ ≤ (1 + 2*δ) * H₀⁻¹ := by
  have hH : 0 < H := by nlinarith [mul_nonneg (sub_nonneg.mpr hδ) h₀.le]
  have hL : (1-δ)*H₀ ≤ H := by linarith
  have hf : 0 ≤ 1 + 2*δ := by linarith
  have hh := mul_le_mul_of_nonneg_left hL hf
  have ht : H₀ ≤ (1+2*δ)*((1-δ)*H₀) := by
    have he : 0 ≤ δ*(1-2*δ) := mul_nonneg hδ₀ (by linarith)
    nlinarith only [mul_nonneg he h₀.le]
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hH h₀]
  nlinarith only [hh, ht]

/-- For h≥2, replacing the prefix rate by e⁻ʰ only after paying the square of u is safe. -/
theorem prefixDecay {u h : ℝ} (hu : 1 ≤ u) (hh : 2 ≤ h) :
    u^2 * Real.exp (-(h*u)) ≤ Real.exp (-h) := by
  have hu0 : 0 < u := by linarith
  have hlog := Real.log_le_sub_one_of_pos hu0
  have hmul : 0 ≤ (h-2)*(u-1) := mul_nonneg (by linarith) (by linarith)
  have he : u^2 = Real.exp (2 * Real.log u) := by
    rw [show (2:ℝ) = (2:ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log hu0]
  rw [he, ← Real.exp_add, Real.exp_le_exp]
  nlinarith only [hlog, hmul]

/-- The sum needed by the least-prime partition; `weight p` is the
smaller-prefix Euler density and `mass` the full sieve density. -/
theorem sumPrefixErrors (S : Finset ℕ) (weight : ℕ → ℝ) {z h mass B A : ℝ}
    (hz : 1 < z) (hh : 2 ≤ h) (hB : 0 ≤ B) (hmass : 0 ≤ mass)
    (hp : ∀ p ∈ S, 1 < (p : ℝ) ∧ (p : ℝ) ≤ z)
    (hW : ∀ p ∈ S, weight p ≤ B * mass * (Real.log z / Real.log (p : ℝ)))
    (hM : (∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ)) ≤ A * Real.log z) :
    (∑ p ∈ S, weight p / (p : ℝ) * Real.exp (-(h * Real.log z / Real.log (p : ℝ)))) ≤
      B * mass * A * Real.exp (-h) := by
  have hzlog := Real.log_pos hz
  let K := B * mass * Real.exp (-h) / Real.log z
  have hK : 0 ≤ K := by positivity
  have hpoint : ∀ p ∈ S,
      weight p / (p : ℝ) * Real.exp (-(h * Real.log z / Real.log (p : ℝ))) ≤
        K * (Real.log (p : ℝ) / (p : ℝ)) := by
    intro p hpS
    obtain ⟨hp1, hpz⟩ := hp p hpS
    have hp0 : (0 : ℝ) < p := by linarith
    have hpLog := Real.log_pos hp1
    let u := Real.log z / Real.log (p : ℝ)
    have hu : 1 ≤ u := (one_le_div hpLog).mpr (Real.log_le_log hp0 hpz)
    have hu0 : 0 < u := by linarith
    have e := prefixDecay hu hh
    have he : u * Real.exp (-(h*u)) ≤ Real.exp (-h) / u := by
      apply (le_div_iff₀ hu0).mpr
      calc
        _ = u^2 * Real.exp (-(h*u)) := by ring
        _ ≤ _ := e
    rw [show h * Real.log z / Real.log (p : ℝ) = h*u by dsimp [u]; exact mul_div_assoc _ _ _]
    calc
      _ ≤ B * mass * u / (p : ℝ) * Real.exp (-(h*u)) := by
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hW p hpS) hp0.le)
          (Real.exp_pos _).le
      _ = (B * mass / (p : ℝ)) * (u * Real.exp (-(h*u))) := by ring
      _ ≤ (B * mass / (p : ℝ)) * (Real.exp (-h) / u) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by dsimp [u, K]; field_simp [hzlog.ne', hpLog.ne', hp0.ne']
  calc
    _ ≤ ∑ p ∈ S, K * (Real.log (p : ℝ) / (p : ℝ)) := Finset.sum_le_sum hpoint
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left hM hK).trans_eq ?_
      dsimp [K]
      field_simp [hzlog.ne']

/-- The actual least-prime error budget after the reciprocal step and
adding one R² error for each progression piece. -/
theorem partitionBudget (S : Finset ℕ) (W H H₀ : ℕ → ℝ) {z h C A B V v R : ℝ}
    {q : ℕ} (hz : 1 < z) (hh : 2 ≤ h) (hC : 0 ≤ C) (hB : 0 ≤ B) (hV : 0 ≤ V)
    (hv : 0 ≤ v) (hsmall : C * Real.exp (-h) ≤ 1/2)
    (hp : ∀ p ∈ S, 1 < (p : ℝ) ∧ (p : ℝ) ≤ z)
    (hW : ∀ p ∈ S, W p ≤ B * V * (Real.log z / Real.log (p : ℝ)))
    (hM : (∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ)) ≤ A * Real.log z)
    (h₀ : ∀ p ∈ S, 0 < H₀ p) (hident : ∀ p ∈ S, (H₀ p)⁻¹ = W p)
    (hTail : ∀ p ∈ S, H₀ p - H p ≤
      (C * Real.exp (-(h * Real.log z / Real.log (p : ℝ)))) * H₀ p) :
    (∑ p ∈ S, ((v / (q : ℝ)) / (p : ℝ) * (H p)⁻¹ + R^2)) ≤
      (v / (q : ℝ)) * (∑ p ∈ S, W p / (p : ℝ)) +
      ((v / (q : ℝ)) * (2*C) * (B*V*A*Real.exp (-h)) + (S.card : ℝ)*R^2) := by
  let K := v / (q : ℝ)
  let e (p : ℕ) := Real.exp (-(h * Real.log z / Real.log (p : ℝ)))
  have hK : 0 ≤ K := by positivity
  have hpt : ∀ p ∈ S, K / (p : ℝ) * (H p)⁻¹ + R^2 ≤
      K * (W p / (p : ℝ)) + (K * (2*C) * (W p / (p : ℝ) * e p) + R^2) := by
    intro p hpS
    obtain ⟨hp1, hpz⟩ := hp p hpS
    have hp0 : (0 : ℝ) < p := by linarith
    have hl := Real.log_pos hp1
    have hu : 1 ≤ Real.log z / Real.log (p : ℝ) :=
      (one_le_div hl).2 (Real.log_le_log hp0 hpz)
    have he : e p ≤ Real.exp (-h) := by
      apply Real.exp_le_exp.mpr
      rw [mul_div_assoc]
      nlinarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ h by linarith)]
    have hi := inverseCutoff (h₀ p hpS)
      ((mul_le_mul_of_nonneg_left he hC).trans hsmall)
      (mul_nonneg hC (Real.exp_pos _).le) (hTail p hpS)
    rw [hident p hpS] at hi
    refine (add_le_add_left (mul_le_mul_of_nonneg_left hi (div_nonneg hK hp0.le)) (R^2)).trans_eq ?_
    ring
  change (∑ p ∈ S, (K / (p : ℝ) * (H p)⁻¹ + R^2)) ≤ _
  calc
    _ ≤ ∑ p ∈ S, (K * (W p / (p : ℝ)) + (K * (2*C) * (W p / (p : ℝ) * e p) + R^2)) :=
      Finset.sum_le_sum hpt
    _ = K * (∑ p ∈ S, W p / (p : ℝ)) +
      (K * (2*C) * (∑ p ∈ S, W p / (p : ℝ) * e p) + (S.card : ℝ)*R^2) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      have hs := sumPrefixErrors S W hz hh hB hV hp hW hM
      have hm : 0 ≤ K * (2*C) := mul_nonneg hK (mul_nonneg (by norm_num) hC)
      exact add_le_add_right (add_le_add_left (mul_le_mul_of_nonneg_left hs hm) _) _

end LaneNResume3

open Finset MeasureTheory Real
open scoped Nat

namespace LaneNResume4

theorem primeHarmonic {y : ℝ} (hy : 2 ≤ y) :
    ∑ p ∈ Nat.primesLE ⌊y⌋₊, log (p : ℝ) / p ≤ (3 * log 4) * log y := by
  let c : ℕ → ℝ := fun n ↦ if n.Prime then log n else 0
  have hone : (1 : ℝ) ≤ y := by linarith
  have hc (t : ℝ) : (∑ k ∈ Icc 0 ⌊t⌋₊, c k) = Chebyshev.theta t := by
    rw [Chebyshev.theta_eq_sum_Icc, sum_filter]
  have hd (t : ℝ) (ht : t ∈ Set.Icc 1 y) :
      deriv (fun u : ℝ ↦ u⁻¹) t = -(t ^ 2)⁻¹ := by
    simp [deriv_inv]
  have hi : IntegrableOn (deriv (fun u : ℝ ↦ u⁻¹)) (Set.Icc 1 y) := by
    apply IntegrableOn.congr_fun _ (fun t ht ↦ (hd t ht).symm) measurableSet_Icc
    apply ContinuousOn.integrableOn_Icc
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have : t ^ 2 ≠ 0 := pow_ne_zero _ ht0
    fun_prop
  have hab := sum_mul_eq_sub_sub_integral_mul c (f := fun t : ℝ ↦ t⁻¹)
    (a := 1) (b := y) zero_le_one hone (fun t ht ↦ by
      have ht0 : t ≠ 0 := by linarith [ht.1]
      fun_prop) hi
  rw [hc, hc, Chebyshev.theta_one, mul_zero, sub_zero, Nat.floor_one] at hab
  simp only [hc] at hab
  rw [← intervalIntegral.integral_of_le hone] at hab
  have hs : (∑ p ∈ Nat.primesLE ⌊y⌋₊, log (p : ℝ) / p) =
      ∑ k ∈ Ioc 1 ⌊y⌋₊, (k : ℝ)⁻¹ * c k := by
    simp only [c, mul_ite, mul_zero, ← sum_filter]
    congr 1
    · ext k
      simp only [Nat.primesLE_eq_filter_Icc_zero, mem_filter, mem_Icc, mem_Ioc, Nat.zero_le,
        true_and]
      exact ⟨fun h ↦ ⟨⟨h.2.one_lt, h.1⟩, h.2⟩, fun h ↦ ⟨h.1.2, h.2⟩⟩
    · ext k
      rw [div_eq_mul_inv, mul_comm]
  have hj : IntervalIntegrable
      (fun t : ℝ ↦ deriv (fun u : ℝ ↦ u⁻¹) t * Chebyshev.theta t) volume 1 y := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hone]
    simpa only [hc] using integrableOn_mul_sum_Icc c (m := 0) zero_le_one hi
  have hj' : IntervalIntegrable (fun t : ℝ ↦ log 4 * t⁻¹) volume 1 y := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hone]
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    fun_prop
  have hb := intervalIntegral.integral_mono_on hone hj.neg hj' (fun t ht ↦ by
    change -(deriv (fun u : ℝ ↦ u⁻¹) t * Chebyshev.theta t) ≤ log 4 * t⁻¹
    have ht0 : 0 < t := by linarith [ht.1]
    rw [hd t ht, neg_mul, neg_neg]
    have h := mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x ht0.le)
      (inv_nonneg.mpr (sq_nonneg t))
    calc
      (t ^ 2)⁻¹ * Chebyshev.theta t ≤ (t ^ 2)⁻¹ * (log 4 * t) := h
      _ = log 4 * t⁻¹ := by field_simp)
  change (∫ t in 1..y, -(deriv (fun u : ℝ ↦ u⁻¹) t * Chebyshev.theta t)) ≤
    (∫ t in 1..y, log 4 * t⁻¹) at hb
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hb
  rw [integral_inv] at hb
  · simp only [div_one] at hb
    have htop : y⁻¹ * Chebyshev.theta y ≤ log 4 := by
      have h := mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x (by positivity : 0 ≤ y))
        (inv_nonneg.mpr (by positivity : 0 ≤ y))
      calc
        y⁻¹ * Chebyshev.theta y ≤ y⁻¹ * (log 4 * y) := h
        _ = log 4 := by field_simp
    have hlog2 : log 2 ≤ log y := Real.log_le_log (by norm_num) hy
    rw [hs, hab]
    -- Use a coefficient with room for the endpoint term.
    have hconst : 1 ≤ log y + log y := by
      have := Real.log_two_gt_d9
      linarith
    nlinarith [mul_nonneg (log_nonneg (by norm_num : (1 : ℝ) ≤ 4))
      (show 0 ≤ log y + log y - 1 by linarith)]
  · rw [Set.uIcc_of_le hone]
    simp



end LaneNResume4

namespace LaneYPollack
open LaneNResume1Lower
noncomputable section

private theorem rescaledResidue {p q : ℕ} (hc : q.Coprime p) (a : ℕ) :
    ∃ b : ℕ, ∀ m : ℕ, p*m ≡ a [MOD q] ↔ m ≡ b [MOD q] := by
  obtain ⟨c, hc'⟩ := LaneNResume1.modEqDvdCRT hc a
  obtain ⟨b, hb⟩ := ((hc' c).mpr Nat.ModEq.rfl).2
  have ha : p*b ≡ a [MOD q] := hb ▸ ((hc' c).mpr Nat.ModEq.rfl).1
  exact ⟨b, fun m => ⟨fun hm => (hm.trans ha.symm).cancel_left_of_coprime hc,
    fun hm => (hm.mul_left p).trans ha⟩⟩

private theorem primeProductSquarefree {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    Squarefree (prodPrimes T) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp r hr hne
    exact Nat.coprime_iff_isRelPrime.mp
      ((hT p hp).coprime_iff_not_dvd.mpr fun hd =>
        ((Nat.dvd_prime (hT r hr)).mp hd).elim (hT p hp).ne_one hne)
  · exact fun p hp => (hT p hp).squarefree

private theorem fullDenominator {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    (∑ d ∈ (prodPrimes T).divisors, (d.totient : ℝ)⁻¹)⁻¹ = mass T := by
  have he := ((LaneNResume3.wt_mult 0).prodPrimeFactors_one_add_of_squarefree
    (primeProductSquarefree hT)).symm
  simp only [LaneNResume3.wt, ArithmeticFunction.coe_mk, Real.rpow_zero, one_div] at he
  have hf : (prodPrimes T).primeFactors = T := Nat.primeFactors_prod hT
  rw [hf] at he
  rw [he, ← Finset.prod_inv_distrib, mass]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (hT p hp).one_lt
  rw [Nat.totient_prime (hT p hp), Nat.cast_sub (hT p hp).one_lt.le, Nat.cast_one]
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hm : (p : ℝ) - 1 ≠ 0 := by linarith
  rw [show 1 + ((p : ℝ) - 1)⁻¹ = (p : ℝ) / (p - 1) by field_simp; ring]
  rw [inv_div]
  field_simp

private theorem primeWeightBound {T : Finset ℕ} {y : ℝ} (hy : 2 ≤ y)
    (hT : ∀ p ∈ T, p.Prime ∧ (p : ℝ) ≤ y) :
    ∑ p ∈ T, Real.log (p : ℝ) / p ≤ (3 * Real.log 4) * Real.log y := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_).trans
    (LaneNResume4.primeHarmonic hy)
  · intro p hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (hT p hp).2, (hT p hp).1⟩
  · intro p hp _
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le
    exact div_nonneg (Real.log_nonneg hp1) (by positivity)

/-- Pollack lower bound with only the unrestricted prime Euler-ratio input.
The conclusion also holds for nonunit residues. -/
theorem progressionRoughLower {B : ℝ} (hB : 0 ≤ B)
    (ratio : ∀ (z : ℝ) (p : ℕ), p.Prime → (p : ℝ) ≤ z →
      (∏ r ∈ (Nat.primesLE ⌊z⌋₊).filter (p ≤ ·), (1 - (r : ℝ)⁻¹)⁻¹) ≤
        B * (Real.log z / Real.log (p : ℝ)))
    {v z h : ℝ} (hv : 0 ≤ v) (hz : 2 ≤ z) (hh : 2 ≤ h)
    (hsmall : Real.exp (Real.exp 1 * (3 * Real.log 4)) * Real.exp (-h) ≤ 1/2)
    {q : ℕ} (hq : 0 < q) (a : ℕ) :
    let S := (Nat.primesLE ⌊z⌋₊).filter (fun p => ¬p ∣ q)
    let V := ∏ p ∈ S, (1 - (p : ℝ)⁻¹)
    let K := 2 * Real.exp (Real.exp 1 * (3 * Real.log 4)) * B * (3 * Real.log 4)
    let R := z^h
    v / (q : ℝ) * V - 1 - v / (q : ℝ) * K * V * Real.exp (-h) - (S.card : ℝ)*R^2 ≤
      (((((Finset.Ioc 0 ⌊v⌋₊).filter (· ≡ a [MOD q])).filter
        (fun n => (∏ p ∈ S, p).Coprime n)).card : ℝ)) := by
  intro S V K R
  let A := 3 * Real.log 4
  let C := Real.exp (Real.exp 1 * A)
  let T := sievePrefix S
  let P := fun p => prodPrimes (T p)
  let W := fun p => mass (T p)
  let H₀ := fun p => ∑ d ∈ (P p).divisors, (d.totient : ℝ)⁻¹
  let H := fun p => ∑ d ∈ (P p).divisors.filter (fun (d : ℕ) => (d : ℝ) ≤ R),
    (d.totient : ℝ)⁻¹
  have hSall : ∀ p ∈ S, p ∈ Nat.primesLE ⌊z⌋₊ ∧ ¬p ∣ q :=
    fun _ hp => Finset.mem_filter.mp hp
  have hS : ∀ p ∈ S, p.Prime := fun p hp => (Nat.mem_primesLE.mp (hSall p hp).1).2
  have hpz : ∀ p ∈ S, (p : ℝ) ≤ z :=
    fun p hp => (Nat.le_floor_iff (by linarith : 0 ≤ z)).mp (Nat.mem_primesLE.mp (hSall p hp).1).1
  have hp1 : ∀ p ∈ S, (1 : ℝ) < p := fun p hp => by exact_mod_cast (hS p hp).one_lt
  have hp2 : ∀ p ∈ S, (2 : ℝ) ≤ p := fun p hp => by exact_mod_cast (hS p hp).two_le
  have hc : ∀ p ∈ S, q.Coprime p :=
    fun p hp => ((hS p hp).coprime_iff_not_dvd.mpr (hSall p hp).2).symm
  have hsub : ∀ p, T p ⊆ S := fun _ => Finset.filter_subset _ _
  have hTp : ∀ p r, r ∈ T p → r.Prime := fun p r hr => hS r (hsub p hr)
  have hsf : ∀ p, Squarefree (P p) := fun p => primeProductSquarefree (hTp p)
  have hfac : ∀ p, (P p).primeFactors = T p := fun p => Nat.primeFactors_prod (hTp p)
  have hR : 1 ≤ R := Real.one_le_rpow (by linarith) (by linarith)
  have hres : ∀ p ∈ S, ∃ b : ℕ, ∀ m : ℕ, p*m ≡ a [MOD q] ↔ m ≡ b [MOD q] :=
    fun p hp => rescaledResidue (hc p hp) a
  classical
  let b := fun p => if hp : p ∈ S then (hres p hp).choose else 0
  have hb : ∀ p ∈ S, ∀ m : ℕ, p*m ≡ a [MOD q] ↔ m ≡ b p [MOD q] := by
    intro p hp m
    simpa only [b, dif_pos hp] using (hres p hp).choose_spec m
  have hbase : v / (q : ℝ) - 1 ≤ ((AP v q a).card : ℝ) := by
    have hd := (abs_sub_le_iff.mp (LaneNResume1.realResidueDiscrepancy hv hq a)).2
    change v / (q : ℝ) - ((AP v q a).card : ℝ) ≤ 1 at hd
    linarith
  have he : ∀ r ∈ Nat.primesLE ⌊z⌋₊, 0 < 1 - ((r : ℝ)⁻¹) := by
    intro r hr
    apply sub_pos.mpr (inv_lt_one_of_one_lt₀ _)
    exact_mod_cast (Nat.mem_primesLE.mp hr).2.one_lt
  have hV : 0 ≤ V := Finset.prod_nonneg fun r hr => (he r (hSall r hr).1).le
  have hW : ∀ p ∈ S, W p ≤ B * V * (Real.log z / Real.log (p : ℝ)) := by
    intro p hp
    let E := S.filter (fun r => ¬ r < p)
    let f := fun r : ℕ => 1 - (r : ℝ)⁻¹
    have hsplit : W p * (∏ r ∈ E, f r) = V :=
      Finset.prod_filter_mul_prod_filter_not S (· < p) f
    have hE : 0 < ∏ r ∈ E, f r :=
      Finset.prod_pos fun r hr => he r (hSall r (Finset.mem_filter.mp hr).1).1
    have hle : (∏ r ∈ E, (f r)⁻¹) ≤ B * (Real.log z / Real.log (p : ℝ)) := by
      refine (Finset.prod_le_prod_of_subset_of_one_le ?_ ?_ ?_).trans (ratio z p (hS p hp) (hpz p hp))
      · intro r hr
        obtain ⟨hrs, hpr⟩ := Finset.mem_filter.mp hr
        exact Finset.mem_filter.mpr ⟨(hSall r hrs).1, Nat.le_of_not_gt hpr⟩
      · intro r hr
        exact (inv_pos.mpr (he r (hSall r (Finset.mem_filter.mp hr).1).1)).le
      · intro r hr _
        apply (one_le_inv₀ (he r (Finset.mem_filter.mp hr).1)).mpr
        exact sub_le_self _ (by positivity)
    rw [Finset.prod_inv_distrib] at hle
    have hw := mul_le_mul_of_nonneg_left hle hV
    nth_rw 1 [← hsplit] at hw
    rw [mul_assoc (W p), mul_inv_cancel₀ hE.ne', mul_one] at hw
    exact hw.trans_eq (by ring)
  have hpositive : ∀ p ∈ S, 0 < H₀ p := by
    intro p _
    have hone : 1 ∈ (P p).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, (hsf p).ne_zero⟩
    have hl := Finset.single_le_sum (f := fun d : ℕ => (d.totient : ℝ)⁻¹)
      (fun d _ => by positivity) hone
    simpa [H₀] using (lt_of_lt_of_le (show 0 < ((1 : ℕ).totient : ℝ)⁻¹ by simp) hl)
  have hident : ∀ p ∈ S, (H₀ p)⁻¹ = W p := fun p _ => fullDenominator (hTp p)
  have hTail : ∀ p ∈ S, H₀ p - H p ≤
      C * Real.exp (-(h * Real.log z / Real.log (p : ℝ))) * H₀ p := by
    intro p hp
    have hsum : H p + (∑ d ∈ (P p).divisors.filter (fun (d : ℕ) => R < (d : ℝ)),
        (d.totient : ℝ)⁻¹) = H₀ p := by
      simpa only [H, H₀, not_le] using
        Finset.sum_filter_add_sum_filter_not ((P p).divisors) (fun (d : ℕ) => (d : ℝ) ≤ R)
          (fun d => (d.totient : ℝ)⁻¹)
    have hM : (∑ r ∈ (P p).primeFactors, Real.log (r : ℝ) / r) ≤ A * Real.log (p : ℝ) := by
      rw [hfac]
      exact primeWeightBound (hp2 p hp) fun r hr =>
        ⟨hTp p r hr, by exact_mod_cast (Finset.mem_filter.mp hr).2.le⟩
    have ht := LaneNResume3.rankinPrefix (hsf p) (show 1 < z by linarith) (hp1 p hp)
      (fun r hr => by rw [hfac] at hr; exact_mod_cast (Finset.mem_filter.mp hr).2.le) hM (h := h)
    change _ ≤ H₀ p * C * Real.exp (-(h * Real.log z / Real.log (p : ℝ))) at ht
    linarith only [hsum, ht, show H₀ p * C * Real.exp (-(h * Real.log z / Real.log (p : ℝ))) =
      C * Real.exp (-(h * Real.log z / Real.log (p : ℝ))) * H₀ p by ring]
  have hbudget := LaneNResume3.partitionBudget S W H H₀ (q := q) (R := R)
    (show 1 < z by linarith) hh (Real.exp_pos _).le hB hV hv hsmall
    (fun p hp => ⟨hp1 p hp, hpz p hp⟩) hW
    (primeWeightBound hz fun p hp => ⟨hS p hp, hpz p hp⟩) hpositive hident hTail
  have hpiece : ∀ p ∈ S,
      (((AP (v / (p : ℝ)) q (b p)).filter ((P p).Coprime ·)).card : ℝ) ≤
        (v / (q : ℝ)) / (p : ℝ) * (H p)⁻¹ + R^2 := by
    intro p hp
    have hpc : q.Coprime (P p) :=
      Nat.coprime_prod_right_iff.mpr fun r hr => hc r (hsub p hr)
    have hu := LaneNResume1.progressionSelberg hq (hsf p) hpc (b p)
      (div_nonneg hv (Nat.cast_nonneg p)) hR
    change (((AP (v / (p : ℝ)) q (b p)).filter ((P p).Coprime ·)).card : ℝ) ≤
      (v / (p : ℝ)) / ((q : ℝ) * H p) + R^2 at hu
    refine hu.trans_eq (congrArg (· + R^2) ?_)
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  let err := fun p : ℕ => (v / (q : ℝ)) / (p : ℝ) * (H p)⁻¹ + R^2 -
    (v / (q : ℝ)) * (W p / (p : ℝ))
  let δ := v / (q : ℝ) * K * V * Real.exp (-h) + (S.card : ℝ)*R^2
  have herr : (∑ p ∈ S, err p) ≤ δ := by
    simp only [err, Finset.sum_sub_distrib, ← Finset.mul_sum (a := v / (q : ℝ))]
    dsimp [δ, K, A, C] at *
    linarith only [hbudget, show
      v / (q : ℝ) * (2 * Real.exp (Real.exp 1 * (3 * Real.log 4))) *
        (B * V * (3 * Real.log 4) * Real.exp (-h)) =
      v / (q : ℝ) * (2 * Real.exp (Real.exp 1 * (3 * Real.log 4)) * B * (3 * Real.log 4)) *
        V * Real.exp (-h) by ring]
  have hl := progressionLowerFromPieces q a hv S hS b hb err hbase
    (fun p hp => by have h := hpiece p hp; dsimp [err, W, P, T] at h ⊢; linarith only [h]) herr
  change v / (q : ℝ) * V - 1 - v / (q : ℝ) * K * V * Real.exp (-h) -
    (S.card : ℝ)*R^2 ≤ (((AP v q a).filter ((prodPrimes S).Coprime ·)).card : ℝ)
  exact (show _ = v / (q : ℝ) * V - (1 + δ) by dsimp [δ]; ring).le.trans hl

/-- For a unit residue, the filter can use all primes at most `z`. -/
theorem roughNumbersAPLower {B : ℝ} (hB : 0 ≤ B)
    (ratio : ∀ (z : ℝ) (p : ℕ), p.Prime → (p : ℝ) ≤ z →
      (∏ r ∈ (Nat.primesLE ⌊z⌋₊).filter (p ≤ ·), (1 - (r : ℝ)⁻¹)⁻¹) ≤
        B * (Real.log z / Real.log (p : ℝ)))
    {v z h : ℝ} (hv : 0 ≤ v) (hz : 2 ≤ z) (hh : 2 ≤ h)
    (hsmall : Real.exp (Real.exp 1 * (3 * Real.log 4)) * Real.exp (-h) ≤ 1/2)
    {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q) :
    let U := Nat.primesLE ⌊z⌋₊
    let S := U.filter (fun p => ¬p ∣ q)
    let V := ∏ p ∈ S, (1 - (p : ℝ)⁻¹)
    let K := 2 * Real.exp (Real.exp 1 * (3 * Real.log 4)) * B * (3 * Real.log 4)
    let R := z^h
    v / (q : ℝ) * V - 1 - v / (q : ℝ) * K * V * Real.exp (-h) - (S.card : ℝ)*R^2 ≤
      (((((Finset.Ioc 0 ⌊v⌋₊).filter (· ≡ a [MOD q])).filter
        (fun n => (∏ p ∈ U, p).Coprime n)).card : ℝ)) := by
  intro U S V K R
  have hf : ((AP v q a).filter ((prodPrimes U).Coprime ·)) =
      (AP v q a).filter ((prodPrimes S).Coprime ·) := by
    ext n
    simp only [Finset.mem_filter]
    refine and_congr_right fun hn => ?_
    have hna := (memAP hv |>.mp hn).2.2
    simp only [prodPrimes, Nat.coprime_prod_left_iff]
    constructor
    · exact fun hn' p hp => hn' p (Finset.mem_filter.mp hp).1
    · intro hn' p hp
      by_cases hpq : p ∣ q
      · have hprime := (Nat.mem_primesLE.mp hp).2
        apply hprime.coprime_iff_not_dvd.mpr
        intro hpn
        have hpa := Nat.modEq_zero_iff_dvd.mp ((hna.of_dvd hpq).symm.trans
          (Nat.modEq_zero_iff_dvd.mpr hpn))
        exact (hprime.coprime_iff_not_dvd.mp (ha.symm.coprime_dvd_left hpq)) hpa
      · exact hn' p (Finset.mem_filter.mpr ⟨hp, hpq⟩)
  change _ ≤ (((AP v q a).filter ((prodPrimes U).Coprime ·)).card : ℝ)
  rw [hf]
  exact progressionRoughLower hB ratio hv hz hh hsmall hq a

end
end LaneYPollack

namespace LaneZ
open Finset
open scoped Classical

private theorem unrestrictedRatio (z : ℝ) (p : ℕ) (hp : p.Prime) (hpz : (p : ℝ) ≤ z) :
    (∏ r ∈ (Nat.primesLE ⌊z⌋₊).filter (p ≤ ·), (1 - (r : ℝ)⁻¹)⁻¹) ≤
      Real.exp (2 * (Real.log 4 + 3 + Real.log 2) / Real.log 2 + 3/2) *
        (Real.log z / Real.log (p : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hf : (Nat.primesLE ⌊z⌋₊).filter (p ≤ ·) =
      (Nat.primesLE ⌊z⌋₊).filter (fun r : ℕ => (p : ℝ) ≤ (r : ℝ)) := by
    ext r
    simp only [Finset.mem_filter, Nat.cast_le]
  rw [hf]
  exact ZetaLean.Mertens.inclusive_euler_ratio hp2 hpz

/-- Rough AP lower bound with the unrestricted Euler ratio discharged. -/
theorem roughNumbersAPLower
    {v z h : ℝ} (hv : 0 ≤ v) (hz : 2 ≤ z) (hh : 2 ≤ h)
    (hsmall : Real.exp (Real.exp 1 * (3 * Real.log 4)) * Real.exp (-h) ≤ 1/2)
    {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q) :
    let U := Nat.primesLE ⌊z⌋₊
    let S := U.filter (fun p => ¬p ∣ q)
    let V := ∏ p ∈ S, (1 - (p : ℝ)⁻¹)
    let B := Real.exp (2 * (Real.log 4 + 3 + Real.log 2) / Real.log 2 + 3/2)
    let K := 2 * Real.exp (Real.exp 1 * (3 * Real.log 4)) * B * (3 * Real.log 4)
    let R := z^h
    v / (q : ℝ) * V - 1 - v / (q : ℝ) * K * V * Real.exp (-h) - (S.card : ℝ)*R^2 ≤
      (((((Finset.Ioc 0 ⌊v⌋₊).filter (· ≡ a [MOD q])).filter
        (fun n => (∏ p ∈ U, p).Coprime n)).card : ℝ)) := by
  exact LaneYPollack.roughNumbersAPLower (Real.exp_pos _).le unrestrictedRatio hv hz hh hsmall hq ha

end LaneZ

namespace LaneYPollack
open LaneNResume1Lower
noncomputable section

/-- Full-set Selberg upper bound; the unrestricted Euler ratio is not needed. -/
theorem progressionRoughUpper {v z h : ℝ} (hv : 0 ≤ v) (hz : 2 ≤ z) (hh : 2 ≤ h)
    (hsmall : Real.exp (Real.exp 1 * (3 * Real.log 4)) * Real.exp (-h) ≤ 1/2)
    {q : ℕ} (hq : 0 < q) (a : ℕ) :
    let S := (Nat.primesLE ⌊z⌋₊).filter (fun p => ¬p ∣ q)
    let V := ∏ p ∈ S, (1 - (p : ℝ)⁻¹)
    let C := Real.exp (Real.exp 1 * (3 * Real.log 4))
    let R := z^h
    (((((Finset.Ioc 0 ⌊v⌋₊).filter (· ≡ a [MOD q])).filter
      (fun n => (∏ p ∈ S, p).Coprime n)).card : ℝ)) ≤
      v / (q : ℝ) * V + v / (q : ℝ) * (2 * C) * V * Real.exp (-h) + R^2 := by
  intro S V C R
  let P := prodPrimes S
  let H₀ := ∑ d ∈ P.divisors, (d.totient : ℝ)⁻¹
  let H := ∑ d ∈ P.divisors.filter (fun (d : ℕ) => (d : ℝ) ≤ R), (d.totient : ℝ)⁻¹
  have hS : ∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ z := by
    intro p hp
    obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1
    exact ⟨hprime, (Nat.le_floor_iff (by linarith : 0 ≤ z)).mp hle⟩
  have hprime := fun p (hp : p ∈ S) => (hS p hp).1
  have hsf : Squarefree P := primeProductSquarefree hprime
  have hfac : P.primeFactors = S := Nat.primeFactors_prod hprime
  have hcop : q.Coprime P :=
    Nat.coprime_prod_right_iff.mpr fun p hp =>
      ((hprime p hp).coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hp).2).symm
  have hz1 : 1 < z := by linarith
  have hR : 1 ≤ R := Real.one_le_rpow hz1.le (by linarith)
  have hident : H₀⁻¹ = V := fullDenominator hprime
  have hV : 0 < V := by
    refine Finset.prod_pos fun p hp => sub_pos.mpr (inv_lt_one_of_one_lt₀ ?_)
    exact_mod_cast (hprime p hp).one_lt
  have hpos : 0 < H₀ := inv_pos.mp (hident ▸ hV)
  have htail : H₀ - H ≤ (C * Real.exp (-h)) * H₀ := by
    have hsplit : H + (∑ d ∈ P.divisors.filter (fun (d : ℕ) => R < (d : ℝ)),
        (d.totient : ℝ)⁻¹) = H₀ := by
      simpa only [H, H₀, not_le] using
        Finset.sum_filter_add_sum_filter_not P.divisors (fun (d : ℕ) => (d : ℝ) ≤ R)
          (fun d => (d.totient : ℝ)⁻¹)
    have hM : (∑ p ∈ P.primeFactors, Real.log (p : ℝ) / p) ≤
        (3 * Real.log 4) * Real.log z := by
      rw [hfac]
      exact primeWeightBound hz hS
    have ht := LaneNResume3.rankinPrefix hsf hz1 hz1
      (fun p hp => (hS p (hfac ▸ hp)).2) hM (h := h)
    rw [mul_div_cancel_right₀ _ (Real.log_pos hz1).ne'] at ht
    change _ ≤ H₀ * C * Real.exp (-h) at ht
    linarith only [hsplit, ht, show H₀ * C * Real.exp (-h) =
      (C * Real.exp (-h)) * H₀ by ring]
  have hi := LaneNResume3.inverseCutoff hpos hsmall
    (show 0 ≤ C * Real.exp (-h) from mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) htail
  rw [hident] at hi
  have hu := LaneNResume1.progressionSelberg hq hsf hcop a hv hR
  change (((AP v q a).filter (P.Coprime ·)).card : ℝ) ≤ v / ((q : ℝ) * H) + R^2 at hu
  change (((AP v q a).filter (P.Coprime ·)).card : ℝ) ≤ _
  rw [← div_div, div_eq_mul_inv (v / (q : ℝ)) H] at hu
  refine hu.trans ((add_le_add_left
    (mul_le_mul_of_nonneg_left hi (div_nonneg hv (Nat.cast_nonneg q))) _).trans_eq ?_)
  ring

/-- Asymmetric centered error for literal rough numbers in a unit residue. -/
theorem roughNumbersAPCentered {B : ℝ} (hB : 0 ≤ B)
    (ratio : ∀ (z : ℝ) (p : ℕ), p.Prime → (p : ℝ) ≤ z →
      (∏ r ∈ (Nat.primesLE ⌊z⌋₊).filter (p ≤ ·), (1 - (r : ℝ)⁻¹)⁻¹) ≤
        B * (Real.log z / Real.log (p : ℝ)))
    {v z h : ℝ} (hv : 0 ≤ v) (hz : 2 ≤ z) (hh : 2 ≤ h)
    (hsmall : Real.exp (Real.exp 1 * (3 * Real.log 4)) * Real.exp (-h) ≤ 1/2)
    {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q) :
    let U := Nat.primesLE ⌊z⌋₊
    let S := U.filter (fun p => ¬p ∣ q)
    let V := ∏ p ∈ S, (1 - (p : ℝ)⁻¹)
    let C := Real.exp (Real.exp 1 * (3 * Real.log 4))
    let K := 2 * C * B * (3 * Real.log 4)
    let R := z^h
    let count : ℝ := ((((Finset.Ioc 0 ⌊v⌋₊).filter (· ≡ a [MOD q])).filter
      (fun n => (∏ p ∈ U, p).Coprime n)).card : ℝ);
    -(1 + v / (q : ℝ) * K * V * Real.exp (-h) + (S.card : ℝ) * R^2) ≤
      count - v / (q : ℝ) * V ∧
    count - v / (q : ℝ) * V ≤ v / (q : ℝ) * (2 * C) * V * Real.exp (-h) + R^2 := by
  intro U S V C K R count
  have hl := roughNumbersAPLower hB ratio hv hz hh hsmall hq ha
  change v / (q : ℝ) * V - 1 - v / (q : ℝ) * K * V * Real.exp (-h) -
    (S.card : ℝ) * R^2 ≤ count at hl
  have hsub : count ≤ (((AP v q a).filter ((prodPrimes S).Coprime ·)).card : ℝ) := by
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro n hn
    simp only [AP, Finset.mem_filter, prodPrimes, Nat.coprime_prod_left_iff] at hn ⊢
    exact ⟨hn.1, fun p hp => hn.2 p (Finset.mem_filter.mp hp).1⟩
  have hu := progressionRoughUpper hv hz hh hsmall hq a
  change (((AP v q a).filter ((prodPrimes S).Coprime ·)).card : ℝ) ≤
    v / (q : ℝ) * V + v / (q : ℝ) * (2 * C) * V * Real.exp (-h) + R^2 at hu
  exact ⟨by linarith only [hl], by linarith only [hsub.trans hu]⟩

end
end LaneYPollack


namespace LaneZ
open Finset
open scoped Classical
noncomputable section

def roughPrefix (v z : ℝ) : Finset ℕ :=
  (Ioc 0 ⌊v⌋₊).filter fun n => (∏ p ∈ Nat.primesLE ⌊z⌋₊, p).Coprime n

def classCount (T : Finset ℕ) (q a : ℕ) : ℝ :=
  ((T.filter (· ≡ a [MOD q])).card : ℝ)

def unitReps (q : ℕ) : Finset ℕ := (range q).filter q.Coprime

theorem roughNumbersAPCentered {v z h : ℝ} (hv : 0 ≤ v) (hz : 2 ≤ z) (hh : 2 ≤ h)
    (hsmall : Real.exp (Real.exp 1 * (3 * Real.log 4)) * Real.exp (-h) ≤ 1/2)
    {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q) :
    let S := (Nat.primesLE ⌊z⌋₊).filter (fun p => ¬p ∣ q)
    let V := ∏ p ∈ S, (1 - (p : ℝ)⁻¹)
    let B := Real.exp (2 * (Real.log 4 + 3 + Real.log 2) / Real.log 2 + 3/2)
    let C := Real.exp (Real.exp 1 * (3 * Real.log 4))
    let K := 2 * C * B * (3 * Real.log 4)
    let R := z^h
    let M := v / (q : ℝ) * V
    let F := classCount (roughPrefix v z) q a;
    -(1 + v / (q : ℝ) * K * V * Real.exp (-h) + (S.card : ℝ) * R^2) ≤ F - M ∧
    F - M ≤ v / (q : ℝ) * (2 * C) * V * Real.exp (-h) + R^2 := by
  simpa only [classCount, roughPrefix, filter_comm] using
    LaneYPollack.roughNumbersAPCentered (Real.exp_pos _).le unrestrictedRatio
      hv hz hh hsmall hq ha

theorem sum_classCount (T : Finset ℕ) {q : ℕ} (hq : 0 < q) :
    (∑ a ∈ unitReps q, classCount T q a) = ((T.filter q.Coprime).card : ℝ) := by
  have h := sum_card_fiberwise_eq_card_filter T (unitReps q) (fun n => n % q)
  have htotal : T.filter (fun n => n % q ∈ unitReps q) = T.filter q.Coprime := by
    ext n
    simp [unitReps, Nat.mod_lt _ hq, Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm q]
  rw [htotal] at h
  unfold classCount
  rw [← Nat.cast_sum]
  apply congrArg (fun n : ℕ => (n : ℝ))
  rw [← h]
  apply sum_congr rfl
  intro a ha
  have halt := mem_range.mp (mem_filter.mp ha).1
  simp only [Nat.ModEq, Nat.mod_eq_of_lt halt]

theorem roughPrefix_filter_eq {v z : ℝ} {q : ℕ} (hz : 0 ≤ z)
    (cover : ∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) ≤ z) :
    (roughPrefix v z).filter q.Coprime = roughPrefix v z := by
  apply filter_eq_self.mpr
  intro n hn
  by_contra h
  obtain ⟨p, hp, hpq, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hpU : p ∈ Nat.primesLE ⌊z⌋₊ :=
    Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hz).mpr (cover p hp hpq), hp⟩
  have hr := (mem_filter.mp hn).2
  exact (hp.coprime_iff_not_dvd.mp (Nat.coprime_prod_left_iff.mp hr p hpU)) hpn

theorem sum_prefixDiscrepancy (T : Finset ℕ) {q : ℕ} (hq : 0 < q) :
    (∑ a ∈ unitReps q, (classCount T q a -
      ((T.filter q.Coprime).card : ℝ) / (q.totient : ℝ))) = 0 := by
  have hφ : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  have hc : (unitReps q).card = q.totient := rfl
  rw [sum_sub_distrib, sum_classCount T hq, sum_const, hc, nsmul_eq_mul]
  field_simp
  ring

/-- A pointwise AA envelope, using the coprime total unless the cutoff covers `q`. -/
theorem prefixDiscrepancy {v z h : ℝ} (hv : 0 ≤ v) (hz : 2 ≤ z) (hh : 2 ≤ h)
    (hsmall : Real.exp (Real.exp 1 * (3 * Real.log 4)) * Real.exp (-h) ≤ 1/2)
    {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q) :
    let S := (Nat.primesLE ⌊z⌋₊).filter (fun p => ¬p ∣ q)
    let V := ∏ p ∈ S, (1 - (p : ℝ)⁻¹)
    let B := Real.exp (2 * (Real.log 4 + 3 + Real.log 2) / Real.log 2 + 3/2)
    let C := Real.exp (Real.exp 1 * (3 * Real.log 4))
    let K := 2 * C * B * (3 * Real.log 4)
    let R := z^h
    let A : ℝ := ((roughPrefix v z).filter q.Coprime).card
    |classCount (roughPrefix v z) q a - A / (q.totient : ℝ)| ≤
      1 + v / (q : ℝ) * (K + 2 * C) * V * Real.exp (-h) + ((S.card : ℝ) + 1) * R^2 := by
  intro S V B C K R A
  let T := roughPrefix v z
  let M := v / (q : ℝ) * V
  let L := 1 + v / (q : ℝ) * K * V * Real.exp (-h) + (S.card : ℝ) * R^2
  let U := v / (q : ℝ) * (2 * C) * V * Real.exp (-h) + R^2
  have bounds (b : ℕ) (hb : b.Coprime q) :
      -L ≤ classCount T q b - M ∧ classCount T q b - M ≤ U :=
    roughNumbersAPCentered hv hz hh hsmall hq hb
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hc : (unitReps q).card = q.totient := rfl
  have unit (b : ℕ) (hb : b ∈ unitReps q) : b.Coprime q := (mem_filter.mp hb).2.symm
  have lo := sum_le_sum (s := unitReps q) fun b hb =>
    show M - L ≤ classCount T q b by linarith only [(bounds b (unit b hb)).1]
  have hi := sum_le_sum (s := unitReps q) fun b hb =>
    show classCount T q b ≤ M + U by linarith only [(bounds b (unit b hb)).2]
  rw [sum_const, hc, nsmul_eq_mul, sum_classCount T hq] at lo hi
  have lo' : M - L ≤ A / (q.totient : ℝ) :=
    (le_div_iff₀ hφ).mpr (by simpa only [mul_comm] using lo)
  have hi' : A / (q.totient : ℝ) ≤ M + U :=
    (div_le_iff₀ hφ).mpr (by simpa only [mul_comm] using hi)
  have he : L + U =
      1 + v / (q : ℝ) * (K + 2 * C) * V * Real.exp (-h) + ((S.card : ℝ) + 1) * R^2 := by
    dsimp only [L, U]
    ring
  rw [← he, abs_le]
  constructor <;> linarith only [(bounds a ha).1, (bounds a ha).2, lo', hi']

end
end LaneZ

end

namespace LaneAA.WeightedJoin

open Finset Real
noncomputable section

def rough (z : ℝ) (q : ℕ) (n : ℕ) : Bool :=
  decide (n ≠ 1 ∧ (∏ p ∈ Nat.primesLE ⌊z⌋₊, p).Coprime n ∧ q.Coprime n)

def hit (q a n : ℕ) : Bool := decide (n ≡ a [MOD q])

def deleted (v z : ℝ) : Finset ℕ := (LaneZ.roughPrefix v z).erase 1

def average (T : Finset ℕ) (q : ℕ) : ℝ :=
  ((T.filter q.Coprime).card : ℝ) / (q.totient : ℝ)

private theorem shiftCard (P : ℕ → Prop) [DecidablePred P] (j : ℕ) :
    ((range j).filter (fun i => P (i + 1))).card = ((Ioc 0 j).filter P).card := by
  apply card_bij (fun i _ => i + 1)
  · intro i hi
    simp only [mem_filter, mem_range] at hi
    simp only [mem_filter, mem_Ioc]
    exact ⟨⟨by omega, by omega⟩, hi.2⟩
  · intro i _ k _ h
    omega
  · intro n hn
    simp only [mem_filter, mem_Ioc] at hn
    refine ⟨n - 1, ?_, by omega⟩
    simp only [mem_filter, mem_range]
    exact ⟨by omega, (show P (n - 1 + 1) by
      convert hn.2 using 1; omega)⟩

theorem exactPrefix {q a : ℕ} (ha : a.Coprime q) (v z : ℝ) :
    countPrefix (centered (rough z q) (hit q a) q.totient) ⌊v⌋₊ =
      LaneZ.classCount (deleted v z) q a - average (deleted v z) q := by
  have unit (n : ℕ) (h : n ≡ a [MOD q]) : q.Coprime n := by
    change n % q = a % q at h
    change q.gcd n = 1
    rw [Nat.gcd_rec q n, h, ← Nat.gcd_rec q a]
    exact ha.symm
  rw [centeredPrefix]
  unfold LaneZ.classCount average
  congr 2
  · apply (shiftCard (fun n => rough z q n = true ∧ hit q a n = true) _).trans
    congr 1
    ext n
    simp only [mem_filter, rough, hit, decide_eq_true_eq, deleted, LaneZ.roughPrefix, mem_erase]
    constructor
    · rintro ⟨hj, ⟨hn, hr, _⟩, hm⟩
      exact ⟨⟨hn, hj, hr⟩, hm⟩
    · rintro ⟨⟨hn, hj, hr⟩, hm⟩
      exact ⟨hj, ⟨hn, hr, unit n hm⟩, hm⟩
  · congr 1
    apply (shiftCard (fun n => rough z q n = true) _).trans
    congr 1
    ext n
    simp only [mem_filter, rough, decide_eq_true_eq, deleted, LaneZ.roughPrefix, mem_erase]
    tauto

private theorem eraseLoss (T : Finset ℕ) :
    (T.card : ℝ) - 1 ≤ ((T.erase 1).card : ℝ) ∧
      ((T.erase 1).card : ℝ) ≤ T.card := by
  constructor
  · by_cases h : 1 ∈ T
    · have hc := card_erase_add_one h
      have hc' : ((T.erase 1).card : ℝ) + 1 = T.card := by exact_mod_cast hc
      linarith
    · simp [erase_eq_of_notMem h]
  · exact_mod_cast card_le_card (erase_subset 1 T)

theorem deletionLoss (v z : ℝ) {q : ℕ} (hq : 0 < q) (a : ℕ) :
    |(LaneZ.classCount (deleted v z) q a - average (deleted v z) q) -
      (LaneZ.classCount (LaneZ.roughPrefix v z) q a - average (LaneZ.roughPrefix v z) q)| ≤ 1 := by
  have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hp : 0 < (q.totient : ℝ) := by linarith
  unfold LaneZ.classCount average deleted
  rw [filter_erase, filter_erase]
  have ha := eraseLoss ((LaneZ.roughPrefix v z).filter (· ≡ a [MOD q]))
  have hb := eraseLoss ((LaneZ.roughPrefix v z).filter q.Coprime)
  have hb' : (0 : ℝ) ≤
      ((LaneZ.roughPrefix v z).filter q.Coprime).card / (q.totient : ℝ) -
      ((((LaneZ.roughPrefix v z).filter q.Coprime).erase 1).card : ℝ) / q.totient ∧
      ((LaneZ.roughPrefix v z).filter q.Coprime).card / (q.totient : ℝ) -
      ((((LaneZ.roughPrefix v z).filter q.Coprime).erase 1).card : ℝ) / q.totient ≤ 1 := by
    rw [← sub_div]
    exact ⟨div_nonneg (sub_nonneg.mpr hb.2) hp.le, (div_le_one hp).mpr (by linarith [hb.1])⟩
  rw [abs_le]
  constructor <;> linarith [ha.1, ha.2, hb'.1, hb'.2]

theorem deletedSubset {v y z : ℝ} (hyz : y ≤ z) :
    deleted v z ⊆ LaneZ.roughPrefix v y := by
  intro n hn
  have hz := mem_filter.mp (mem_erase.mp hn).2
  refine mem_filter.mpr ⟨hz.1, Nat.coprime_prod_left_iff.mpr ?_⟩
  intro p hp
  have hp' := Nat.mem_primesLE.mp hp
  exact Nat.coprime_prod_left_iff.mp hz.2 p
    (Nat.mem_primesLE.mpr ⟨hp'.1.trans (Nat.floor_mono hyz), hp'.2⟩)

theorem averageUpper {T U : Finset ℕ} {q : ℕ} {b : ℝ}
    (hq : 0 < q) (hTU : T ⊆ U)
    (h : ∀ a : ℕ, a.Coprime q → LaneZ.classCount U q a ≤ b) :
    average T q ≤ b := by
  have hp : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have H := sum_le_sum (s := LaneZ.unitReps q) fun a ha =>
    h a (mem_filter.mp ha).2.symm
  have hc : (LaneZ.unitReps q).card = q.totient := rfl
  rw [LaneZ.sum_classCount U hq, sum_const, hc, nsmul_eq_mul] at H
  apply (div_le_iff₀ hp).mpr
  rw [mul_comm]
  exact (show (((T.filter q.Coprime).card : ℕ) : ℝ) ≤ (U.filter q.Coprime).card by
    exact_mod_cast card_le_card (filter_subset_filter _ hTU)).trans H

theorem deletedEmpty {v z : ℝ} (hv : v ≤ z) : deleted v z = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro n hn
  obtain ⟨hne, hn⟩ := mem_erase.mp hn
  obtain ⟨hi, hr⟩ := mem_filter.mp hn
  obtain ⟨hn0, hnf⟩ := mem_Ioc.mp hi
  have hp := Nat.minFac_prime hne
  have hnz : n ≤ ⌊z⌋₊ := hnf.trans (Nat.floor_mono hv)
  have hpr : n.minFac ∈ Nat.primesLE ⌊z⌋₊ :=
    Nat.mem_primesLE.mpr ⟨(Nat.minFac_le (by omega : 0 < n)).trans hnz, hp⟩
  exact (hp.coprime_iff_not_dvd.mp (Nat.coprime_prod_left_iff.mp hr _ hpr))
    (Nat.minFac_dvd n)

def sievePrimes (q : ℕ) (y : ℝ) :=
  (Nat.primesLE ⌊y⌋₊).filter (fun p => ¬p ∣ q)

def density (q : ℕ) (y : ℝ) : ℝ :=
  (∏ p ∈ sievePrimes q y, (1 - (p : ℝ)⁻¹)) / q

def C : ℝ := exp (exp 1 * (3 * log 4))
def K : ℝ := 2 * C * exp (2 * (log 4 + 3 + log 2) / log 2 + 3 / 2) * (3 * log 4)

private theorem densityNonneg (q : ℕ) (y : ℝ) : 0 ≤ density q y := by
  unfold density
  refine div_nonneg (prod_nonneg fun p hp => sub_nonneg.mpr ?_) (Nat.cast_nonneg _)
  exact inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.one_lt.le)

private theorem cardPrimes {q : ℕ} {z : ℝ} (hz : 0 ≤ z) :
    ((sievePrimes q z).card : ℝ) ≤ z := by
  refine le_trans (Nat.cast_le.mpr (show (sievePrimes q z).card ≤ ⌊z⌋₊ from ?_))
    (Nat.floor_le hz)
  have H : sievePrimes q z ⊆ Ioc 0 ⌊z⌋₊ := by
    intro p hp
    obtain ⟨h, hprime⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
    exact mem_Ioc.mpr ⟨hprime.pos, h⟩
  simpa using card_le_card H

private theorem upperClass {j y H : ℝ} (hj : 0 ≤ j) (hy : 2 ≤ y) (hH : 2 ≤ H)
    (hs : C * exp (-H) ≤ 1 / 2) {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q) :
    LaneZ.classCount (LaneZ.roughPrefix j y) q a ≤
      (1 + 2 * C * exp (-H)) * j * density q y + (y ^ H) ^ 2 := by
  let V := ∏ p ∈ sievePrimes q y, (1 - (p : ℝ)⁻¹)
  have h : LaneZ.classCount (LaneZ.roughPrefix j y) q a - j / q * V ≤
      j / q * (2 * C) * V * exp (-H) + (y ^ H) ^ 2 :=
    (LaneZ.roughNumbersAPCentered hj hy hH hs hq ha).2
  calc
    _ ≤ j / q * V + (j / q * (2 * C) * V * exp (-H) + (y ^ H) ^ 2) := by
      linarith only [h]
    _ = _ := by change _ = (1 + 2 * C * exp (-H)) * j * (V / q) + (y ^ H) ^ 2; ring

theorem prefixEnvelope {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q) {z H : ℝ}
    (hz : 2 ≤ z) (hl : 1 ≤ log z) (hH : 4 ≤ H)
    (hs : C * exp (-H) ≤ 1 / 2)
    (hcut : (max 2 (q : ℝ)) ^ (4 * H) ≤ z)
    (hmid : (q.totient : ℝ) * log z ≤ √z)
    (hlarge : (z + 3) * ((q.totient : ℝ) * log z) ≤ z ^ (4 : ℕ))
    (hd : ∀ y : ℝ, max 2 (q : ℝ) ≤ y → y ≤ z →
      density q y ≤ 1 / ((q.totient : ℝ) * log y)) (i : ℕ) :
    |countPrefix (centered (rough z q) (hit q a) q.totient) (i + 1)| ≤
      WeightedVariation.envelope z (z ^ (4 * H)) (1 / (4 * log z))
        ((8 * H + 1) / ((q.totient : ℝ) * log z))
        ((K + 2 * C + 1) / ((q.totient : ℝ) * log z)) i := by
  let j : ℝ := WeightedVariation.x i
  have hj : 0 ≤ j := by unfold j WeightedVariation.x; positivity
  have hfloor : ⌊j⌋₊ = i + 1 := by
    change ⌊(i : ℝ) + 1⌋₊ = i + 1
    rw [← Nat.cast_add_one, Nat.floor_natCast]
  have hp : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [← hfloor, exactPrefix ha, WeightedVariation.envelope]
  change _ ≤ if j ≤ z then 0 else if j < z ^ (4 * H) then _ else _
  split_ifs with hjz hjT
  · simp [deletedEmpty hjz, LaneZ.classCount, average]
  · let y := j ^ (1 / (4 * H))
    obtain ⟨hyq, hyz, _, _⟩ := WeightedScalar.middleCutoff
      (show 0 < max 2 (q : ℝ) from lt_of_lt_of_le (by norm_num) (le_max_left ..))
      (by linarith : 1 < z) (by linarith : 0 < H) (lt_of_not_ge hjz) hjT
      (hcut.trans (le_of_not_ge hjz))
    have hU (b : ℕ) (hb : b.Coprime q) :=
      upperClass hj ((le_max_left 2 (q : ℝ)).trans hyq) (by linarith : 2 ≤ H) hs hq hb
    have sub := deletedSubset (v := j) hyz.le
    have hA : LaneZ.classCount (deleted j z) q a ≤
        LaneZ.classCount (LaneZ.roughPrefix j y) q a := by
      unfold LaneZ.classCount
      exact_mod_cast card_le_card (filter_subset_filter _ sub)
    have hb := averageUpper hq sub hU
    have hh := WeightedScalar.middlePrefix (by linarith : 1 < z) (by linarith : 0 < H)
      (lt_of_not_ge hjz) hp (hmid.trans (Real.sqrt_le_sqrt (le_of_not_ge hjz))) hs
      (densityNonneg q y) (hd y hyq hyz.le)
      (show 0 ≤ LaneZ.classCount (deleted j z) q a by unfold LaneZ.classCount; positivity)
      (show 0 ≤ average (deleted j z) q by unfold average; positivity)
      (hA.trans (hU a ha)) hb
    convert hh using 1; ring
  · have hqz : max 2 (q : ℝ) ≤ z := by
      by_contra! hh
      have hz' : z ≤ z ^ (4 * H) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
          (by linarith : 1 ≤ z) (by linarith : 1 ≤ 4 * H)
      have hstrict := Real.rpow_lt_rpow (by linarith : 0 ≤ z) hh (by positivity : 0 < 4 * H)
      exact (not_lt_of_ge (hcut.trans hz')) hstrict
    have hh := WeightedScalar.largePrefix (by linarith : 1 < z) hl hH
      (le_of_not_gt hjT) hp hlarge (show 0 ≤ C by unfold C; positivity) hs
      (show 0 ≤ K by unfold K C; positivity) (hd z hqz le_rfl) (cardPrimes (by linarith : 0 ≤ z))
      (D := LaneZ.classCount (LaneZ.roughPrefix j z) q a - average (LaneZ.roughPrefix j z) q)
      (fun h h₂ hsmall => by
        let V := ∏ p ∈ sievePrimes q z, (1 - (p : ℝ)⁻¹)
        have hh : |LaneZ.classCount (LaneZ.roughPrefix j z) q a -
            average (LaneZ.roughPrefix j z) q| ≤
            1 + j / q * (K + 2 * C) * V * exp (-h) +
              ((sievePrimes q z).card + (1 : ℝ)) * (z ^ h) ^ 2 :=
          LaneZ.prefixDiscrepancy hj hz h₂ hsmall hq ha
        apply hh.trans_eq
        change _ = 1 + j * (K + 2 * C) * (V / q) * exp (-h) +
          ((sievePrimes q z).card + (1 : ℝ)) * (z ^ h) ^ 2
        ring)
      (deletionLoss j z hq a)
    convert hh using 1; ring

/-- The original, undeleted positive-integer sum with a real endpoint. -/
def weighted (v z : ℝ) (q a : ℕ) : ℝ :=
  ∑ n ∈ Ioc 0 ⌊v⌋₊, (log (n : ℝ) ^ 2 / n) *
    (if (∏ p ∈ Nat.primesLE ⌊z⌋₊, p).Coprime n ∧ q.Coprime n then
      (if n ≡ a [MOD q] then 1 else 0) - 1 / (q.totient : ℝ) else 0)

theorem weightedAll {v z : ℝ} {q : ℕ} (a : ℕ) (hz : 0 ≤ z)
    (cover : ∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) ≤ z) :
    weighted v z q a =
      ∑ n ∈ Ioc 0 ⌊v⌋₊, (log (n : ℝ) ^ 2 / n) *
        (if (∏ p ∈ Nat.primesLE ⌊z⌋₊, p).Coprime n then
          (if n ≡ a [MOD q] then 1 else 0) - 1 / (q.totient : ℝ) else 0) := by
  unfold weighted
  apply sum_congr rfl
  intro n hn
  by_cases hr : (∏ p ∈ Nat.primesLE ⌊z⌋₊, p).Coprime n
  · have hp : n ∈ LaneZ.roughPrefix v z := mem_filter.mpr ⟨hn, hr⟩
    have hc : q.Coprime n := (mem_filter.mp
      ((LaneZ.roughPrefix_filter_eq hz cover).symm ▸ hp)).2
    rw [if_pos (And.intro hr hc), if_pos hr]
  · simp [hr]

theorem weightedEndpoint (v z : ℝ) (q a n : ℕ) (hv : ⌊v⌋₊ = n + 1) :
    weighted v z q a = roughH (rough z q) (hit q a) q.totient n := by
  unfold weighted roughH
  rw [hv]
  symm
  apply sum_bij (fun i _ => i + 1)
  · intro i hi
    have h := mem_range.mp hi
    exact mem_Ioc.mpr ⟨by omega, by omega⟩
  · intro i _ j _ h
    omega
  · intro m hm
    have h := mem_Ioc.mp hm
    exact ⟨m - 1, mem_range.mpr (by omega), by omega⟩
  · intro i _
    by_cases hi : i = 0
    · subst i
      simp [logSqWeight]
    · simp [centered, rough, hit, logSqWeight, hi]

theorem weightedReal {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q) {z H : ℝ}
    (hz : 2 ≤ z) (hl : 1 ≤ log z) (hH : 4 ≤ H)
    (hs : C * exp (-H) ≤ 1 / 2)
    (hcut : (max 2 (q : ℝ)) ^ (4 * H) ≤ z)
    (hmid : (q.totient : ℝ) * log z ≤ √z)
    (hlarge : (z + 3) * ((q.totient : ℝ) * log z) ≤ z ^ (4 : ℕ))
    (hd : ∀ y : ℝ, max 2 (q : ℝ) ≤ y → y ≤ z →
      density q y ≤ 1 / ((q.totient : ℝ) * log y)) (v : ℝ) :
    |weighted v z q a| ≤
      ((8 * H + 1) * ((4 * H + 1) ^ 3 / 3 + 2 * (4 * H + 1) ^ 2) +
        192 * (K + 2 * C + 1)) * log z ^ 2 / q.totient := by
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hH' : 0 ≤ H := by linarith
  have hD : 0 ≤ K + 2 * C + 1 := by unfold K C; positivity
  cases h : ⌊v⌋₊ with
  | zero =>
    simp [weighted, h]
    positivity
  | succ n =>
    rw [weightedEndpoint v z q a n h]
    exact WeightedVariation.weightedBound (rough z q) (hit q a) n hl
      (by linarith) hH' hφ (by positivity) hD
      (fun i _ => prefixEnvelope hq ha hz hl hH hs hcut hmid hlarge hd i)


end
end LaneAA.WeightedJoin

section
open Finset Real
open scoped BigOperators

namespace LaneAA.WeightedDensity

noncomputable section

def sievePrimes (q : ℕ) (y : ℝ) :=
  (Nat.primesLE ⌊y⌋₊).filter (fun p => ¬p ∣ q)

def density (q : ℕ) (y : ℝ) : ℝ :=
  (∏ p ∈ sievePrimes q y, (1 - (p : ℝ)⁻¹)) / q

def C : ℝ := exp (exp 1 * (3 * log 4))

private def recip : ℕ →* ℝ where
  toFun n := (n : ℝ)⁻¹
  map_one' := by simp
  map_mul' m n := by simp [mul_inv_rev, mul_comm]

theorem harmonic_le_euler (n : ℕ) :
    (harmonic n : ℝ) ≤ (∏ p ∈ Nat.primesLE n, (1 - (p : ℝ)⁻¹))⁻¹ := by
  have hg := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := recip) (fun {p} hp => by
      change ‖(p : ℝ)⁻¹‖ < 1
      rw [Real.norm_of_nonneg (by positivity)]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)) (n + 1)
  let e : (Icc 1 n : Finset ℕ) ↪ (n + 1).smoothNumbers :=
    ⟨fun m => ⟨m, Nat.mem_smoothNumbers_iff_forall_le.mpr
      ⟨by have := (mem_Icc.mp m.property).1; omega,
       fun p hp _ _ => by have := (mem_Icc.mp m.property).2; omega⟩⟩,
     fun a b h => Subtype.ext
       (congrArg (fun x : (n + 1).smoothNumbers => (x : ℕ)) h)⟩
  have h := hg.2.summable.sum_le_tsum ((Icc 1 n).attach.map e)
    (fun i _ => show 0 ≤ recip i by dsimp [recip]; positivity)
  rw [hg.2.tsum_eq, sum_map] at h
  change (∑ m ∈ (Icc 1 n).attach, ((m : ℕ) : ℝ)⁻¹) ≤ _ at h
  rw [sum_attach (Icc 1 n) (fun m : ℕ => (m : ℝ)⁻¹)] at h
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
    Nat.primesLE, ← prod_inv_distrib, recip, MonoidHom.coe_mk, OneHom.coe_mk] using h

theorem densityBound {q : ℕ} (hq : 0 < q) {y : ℝ} (hy : max 2 (q : ℝ) ≤ y) :
    density q y ≤ 1 / ((q.totient : ℝ) * log y) := by
  have hy2 : 2 ≤ y := (le_max_left _ _).trans hy
  have hqy : (q : ℝ) ≤ y := (le_max_right _ _).trans hy
  have hqfloor := (Nat.le_floor_iff (by positivity : 0 ≤ y)).2 hqy
  let S := Nat.primesLE ⌊y⌋₊
  let F := fun p : ℕ => 1 - (p : ℝ)⁻¹
  have hsplit : S.filter (fun p => p ∣ q) = q.primeFactors := by
    ext p
    simp only [S, mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
    exact ⟨fun ⟨⟨_, hp⟩, hd⟩ => ⟨hp, hd, hq.ne'⟩,
      fun ⟨hp, hd, _⟩ => ⟨⟨(Nat.le_of_dvd hq hd).trans hqfloor, hp⟩, hd⟩⟩
  have hp : 0 < ∏ p ∈ S, F p := prod_pos fun p hp => sub_pos.mpr
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt))
  have hφ : (q.totient : ℝ) = (q : ℝ) * ∏ p ∈ q.primeFactors, F p := by
    simpa only [F, Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
      Rat.cast_inv] using congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors q)
  have hlog : 0 < log y := log_pos (by linarith)
  have he := (log_le_harmonic_floor y (by positivity)).trans (harmonic_le_euler ⌊y⌋₊)
  change log y ≤ (∏ p ∈ S, F p)⁻¹ at he
  have hprod : (∏ p ∈ S, F p) * log y ≤ 1 := by
    rwa [inv_eq_one_div, le_div_iff₀ hp, mul_comm] at he
  have hfactor : (∏ p ∈ q.primeFactors, F p) * (∏ p ∈ sievePrimes q y, F p) =
      ∏ p ∈ S, F p := by
    rw [← hsplit]
    exact prod_filter_mul_prod_filter_not S (fun p => p ∣ q) F
  have hφpos : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast hq
  apply (le_div_iff₀ (mul_pos hφpos hlog)).2
  calc
    density q y * ((q.totient : ℝ) * log y) = (∏ p ∈ S, F p) * log y := by
      rw [hφ, ← hfactor, density]
      change (∏ p ∈ sievePrimes q y, F p) / q * (↑q * (∏ p ∈ q.primeFactors, F p) * log y) = _
      field_simp
    _ ≤ 1 := hprod

def H₀ : ℝ := max 4 (log (2 * C))

def B₀ : ℕ := ⌈max 12 (4 * H₀)⌉₊

theorem uniformPremises {B q : ℕ} (hB : B₀ ≤ B) (hq : 2 ≤ q) :
    let z : ℝ := (q : ℝ) ^ B
    2 ≤ z ∧ 1 ≤ log z ∧ 4 ≤ H₀ ∧ C * exp (-H₀) ≤ 1 / 2 ∧
    (max 2 (q : ℝ)) ^ (4 * H₀) ≤ z ∧
    (q.totient : ℝ) * log z ≤ √z ∧
    (z + 3) * ((q.totient : ℝ) * log z) ≤ z ^ (4 : ℕ) := by
  intro z
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by linarith
  have hq0 : (0 : ℝ) ≤ q := by positivity
  have hBc : max 12 (4 * H₀) ≤ (B : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hB)
  have hB12 : 12 ≤ B := by exact_mod_cast ((le_max_left _ _).trans hBc)
  have hpow : (q : ℝ) ^ (12 : ℕ) ≤ z := pow_le_pow_right₀ hq1 hB12
  have hz4 : (4 : ℝ) ≤ z := by
    calc
      4 = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      _ ≤ (q : ℝ) ^ (2 : ℕ) := by gcongr
      _ ≤ (q : ℝ) ^ (12 : ℕ) := pow_le_pow_right₀ hq1 (by decide)
      _ ≤ z := hpow
  have hz : 0 ≤ z := by linarith
  have hl : 1 ≤ log z := by
    have hl2 := one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    have hl4 : 1 ≤ log 4 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, log_pow]
      norm_num at hl2 ⊢
      linarith
    exact hl4.trans (log_le_log (by norm_num) hz4)
  have hH : 4 ≤ H₀ := le_max_left _ _
  have hC : 0 < 2 * C := by unfold C; positivity
  have hs : C * exp (-H₀) ≤ 1 / 2 := by
    have h : log (2 * C) + -H₀ ≤ 0 := by
      have : log (2 * C) ≤ H₀ := le_max_right _ _
      linarith
    have he := exp_le_exp.mpr h
    rw [exp_add, exp_log hC, exp_zero] at he
    linarith
  have hcut : (max 2 (q : ℝ)) ^ (4 * H₀) ≤ z := by
    rw [max_eq_right hq2]
    exact (rpow_le_rpow_of_exponent_le hq1 ((le_max_right _ _).trans hBc)).trans_eq
      (rpow_natCast _ _)
  let w := √(√z)
  have hw0 : 0 ≤ w := sqrt_nonneg _
  have hw2 : w ^ 2 = √z := sq_sqrt (sqrt_nonneg z)
  have hw4 : w ^ 4 = z := by
    rw [show w ^ 4 = (w ^ 2) ^ 2 by ring, hw2, sq_sqrt hz]
  have hwq : (q : ℝ) ^ (3 : ℕ) ≤ w := by
    have he : √(√((q : ℝ) ^ (12 : ℕ))) = (q : ℝ) ^ (3 : ℕ) := by
      rw [show (q : ℝ) ^ (12 : ℕ) = (((q : ℝ) ^ (3 : ℕ)) ^ 2) ^ 2 by ring,
        sqrt_sq (by positivity), sqrt_sq (by positivity)]
    exact he ▸ sqrt_le_sqrt (sqrt_le_sqrt hpow)
  have h4q : 4 * (q : ℝ) ≤ w := by
    have h4 : (4 : ℝ) ≤ (q : ℝ) ^ (2 : ℕ) := by nlinarith
    calc
      _ ≤ (q : ℝ) ^ (2 : ℕ) * q := mul_le_mul_of_nonneg_right h4 hq0
      _ = (q : ℝ) ^ (3 : ℕ) := by ring
      _ ≤ w := hwq
  have hlog : log z ≤ 4 * w := by
    rw [← hw4, log_pow]
    have h := log_le_sub_one_of_pos (show 0 < w by linarith)
    norm_num
    linarith
  have hφ : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hmid : (q.totient : ℝ) * log z ≤ √z := calc
    _ ≤ (q : ℝ) * log z := mul_le_mul_of_nonneg_right hφ (by linarith)
    _ ≤ (q : ℝ) * (4 * w) := mul_le_mul_of_nonneg_left hlog hq0
    _ = (4 * (q : ℝ)) * w := by ring
    _ ≤ w ^ 2 := by simpa only [pow_two] using mul_le_mul_of_nonneg_right h4q hw0
    _ = √z := hw2
  have hlarge : (z + 3) * ((q.totient : ℝ) * log z) ≤ z ^ (4 : ℕ) := calc
    _ ≤ (z + 3) * √z := mul_le_mul_of_nonneg_left hmid (by linarith)
    _ ≤ (z + 3) * z := mul_le_mul_of_nonneg_left
      ((sqrt_le_left hz).mpr (by nlinarith)) (by linarith)
    _ ≤ z ^ (2 : ℕ) * z := mul_le_mul_of_nonneg_right (by nlinarith) hz
    _ = z ^ (3 : ℕ) := by ring
    _ ≤ z ^ (4 : ℕ) := pow_le_pow_right₀ (by linarith) (by decide)
  exact ⟨by linarith, hl, hH, hs, hcut, hmid, hlarge⟩


end

end LaneAA.WeightedDensity

end

namespace LaneAA.WeightedJoin

open Real

/-- The weighted real-endpoint bound at the uniform cutoff `q ^ B`. -/
theorem weightedRealUniform {B q a : ℕ} (hB : WeightedDensity.B₀ ≤ B)
    (hq : 2 ≤ q) (ha : a.Coprime q) (v : ℝ) :
    let z : ℝ := (q : ℝ) ^ B
    let H : ℝ := WeightedDensity.H₀
    |weighted v z q a| ≤
      ((8 * H + 1) * ((4 * H + 1) ^ 3 / 3 + 2 * (4 * H + 1) ^ 2) +
        192 * (K + 2 * C + 1)) * log z ^ 2 / q.totient := by
  have hqpos : 0 < q := lt_of_lt_of_le (by decide : 0 < 2) hq
  obtain ⟨hz, hl, hH, hs, hcut, hmid, hlarge⟩ := WeightedDensity.uniformPremises hB hq
  exact weightedReal hqpos ha hz hl hH hs hcut hmid hlarge
    (fun _ hy _ => WeightedDensity.densityBound hqpos hy) v

end LaneAA.WeightedJoin

example : LaneAA.WeightedDensity.C = LaneAA.WeightedJoin.C := rfl
example : LaneAA.WeightedDensity.sievePrimes = LaneAA.WeightedJoin.sievePrimes := rfl
example : LaneAA.WeightedDensity.density = LaneAA.WeightedJoin.density := rfl


section
open Finset Real
open scoped Classical

namespace LaneAA.RoughHarmonic

noncomputable section

def rough (Y : ℝ) (d : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ d → Y < (p : ℝ)

def roughPrefix (Y t : ℝ) : Finset ℕ :=
  (Icc 1 ⌊t⌋₊).filter (rough Y)

def primeWindow (Y t : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊t⌋₊).filter (fun p : ℕ => Y < (p : ℝ))

theorem one_mem_roughPrefix {Y t : ℝ} (ht : 1 ≤ t) :
    1 ∈ roughPrefix Y t := by
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by exact_mod_cast ht)⟩, ?_⟩
  intro p hp hd
  exact (hp.ne_one (Nat.dvd_one.mp hd)).elim

private def recip : ℕ →* ℝ where
  toFun n := (n : ℝ)⁻¹
  map_one' := by simp
  map_mul' m n := by simp [mul_inv_rev, mul_comm]

theorem le_euler_product (Y t : ℝ) :
    (∑ d ∈ roughPrefix Y t, (d : ℝ)⁻¹) ≤
      ∏ p ∈ primeWindow Y t, (1 - (p : ℝ)⁻¹)⁻¹ := by
  have hg := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := recip) (fun {p} hp => by
      change ‖(p : ℝ)⁻¹‖ < 1
      rw [Real.norm_of_nonneg (by positivity)]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)) (primeWindow Y t)
  let e : (roughPrefix Y t : Finset ℕ) ↪ Nat.factoredNumbers (primeWindow Y t) :=
    ⟨fun d => ⟨d, Nat.mem_factoredNumbers_iff_forall_le.mpr (by
      obtain ⟨hd, hr⟩ := mem_filter.mp d.property
      obtain ⟨hlo, hhi⟩ := mem_Icc.mp hd
      exact ⟨by omega, fun p hpd hp hdiv =>
        mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpd.trans hhi, hp⟩, hr p hp hdiv⟩⟩)⟩,
      fun a b h => Subtype.ext (congrArg (fun x : Nat.factoredNumbers (primeWindow Y t) =>
        (x : ℕ)) h)⟩
  have h := hg.2.summable.sum_le_tsum ((roughPrefix Y t).attach.map e)
    (fun i _ => show 0 ≤ recip i by dsimp [recip]; positivity)
  rw [hg.2.tsum_eq, sum_map] at h
  change (∑ d ∈ (roughPrefix Y t).attach, ((d : ℕ) : ℝ)⁻¹) ≤ _ at h
  rw [sum_attach (roughPrefix Y t) (fun d : ℕ => (d : ℝ)⁻¹)] at h
  have hfilter : (primeWindow Y t).filter Nat.Prime = primeWindow Y t :=
    filter_eq_self.mpr fun _ hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  rw [hfilter] at h
  exact h

theorem le_log_ratio {Y t : ℝ} (hY : 2 ≤ Y) (hYt : Y ≤ t) :
    (∑ d ∈ roughPrefix Y t, (d : ℝ)⁻¹) ≤
      exp (2 * (log 4 + 3 + log 2) / log 2 + 3/2) * (log t / log Y) := by
  refine (le_euler_product Y t).trans
    (ZetaLean.Mertens.inclusive_euler_ratio_subset hY hYt fun p hp => ?_)
  obtain ⟨⟨hn, hprime⟩, hy⟩ := (mem_filter.mp hp).imp Nat.mem_primesLE.mp id
  exact ⟨hprime, hy.le, (Nat.cast_le.mpr hn).trans (Nat.floor_le (by linarith))⟩

end
end LaneAA.RoughHarmonic
end


section
open Finset ArithmeticFunction
open scoped ArithmeticFunction Moebius zeta

namespace LaneAA.SignedProduct

noncomputable def D (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => Real.log n * f n, by simp⟩

theorem D_mul (f g : ArithmeticFunction ℝ) :
    D (f * g) = D f * g + f * D g := by
  ext n
  change Real.log (n : ℝ) * (f * g) n = (D f * g) n + (f * D g) n
  simp only [ArithmeticFunction.mul_apply, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  have h := Nat.mem_divisorsAntidiagonal.mp hp
  have ha : (p.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
    (fun hz => h.2 (by rw [← h.1, hz, zero_mul]))
  have hb : (p.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
    (fun hz => h.2 (by rw [← h.1, hz, mul_zero]))
  rw [← h.1, Nat.cast_mul, Real.log_mul ha hb]
  change (Real.log (p.1 : ℝ) + Real.log (p.2 : ℝ)) * (f p.1 * g p.2) =
    (Real.log (p.1 : ℝ) * f p.1) * g p.2 + f p.1 * (Real.log (p.2 : ℝ) * g p.2)
  ring

theorem selberg :
    (μ : ArithmeticFunction ℝ) * D ArithmeticFunction.log = D Λ + Λ * Λ := by
  have hz : D (ζ : ArithmeticFunction ℝ) = ArithmeticFunction.log := by
    ext n
    cases n <;> simp [D]
  have h := D_mul Λ (ζ : ArithmeticFunction ℝ)
  rw [vonMangoldt_mul_zeta, hz] at h
  rw [h, mul_add, ← mul_assoc, mul_comm (μ : ArithmeticFunction ℝ) (D Λ),
    mul_assoc, coe_moebius_mul_coe_zeta, mul_one, ← mul_assoc,
    mul_comm (μ : ArithmeticFunction ℝ) Λ, mul_assoc, moebius_mul_log_eq_vonMangoldt]

noncomputable def center {G : Type*} [DecidableEq G] (φ : ℝ) (c x : G) : ℝ :=
  (if x = c then 1 else 0) - 1 / φ

theorem transport {G : Type*} [CommGroup G] [DecidableEq G] (φ : ℝ) (c x y : G) :
    center φ c (x * y) = center φ (c * x⁻¹) y := by
  have h : x * y = c ↔ y = c * x⁻¹ := by
    constructor
    · intro h; rw [← h]; simp [mul_assoc]
    · intro h; rw [h]; simp [mul_left_comm]
  simp only [center, h]

theorem finiteReindex (N : ℕ) (F : ℕ × ℕ → ℝ) :
    (∑ n ∈ Ioc 0 N, ∑ p ∈ n.divisorsAntidiagonal, F p) =
      ∑ p ∈ (Ioc 0 N ×ˢ Ioc 0 N).filter (fun p => p.1 * p.2 ≤ N), F p := by
  rw [← sum_fiberwise_of_maps_to
    (g := fun p : ℕ × ℕ => p.1 * p.2)
    (t := Ioc 0 N)
    (fun p hp => by
      simp only [mem_filter, mem_product, mem_Ioc] at hp
      exact mem_Ioc.mpr ⟨Nat.mul_pos hp.1.1.1 hp.1.2.1, hp.2⟩) F]
  apply sum_congr rfl
  intro n hn
  rw [Nat.divisorsAntidiagonal_eq_prod_filter_of_le
    (mem_Ioc.mp hn).1.ne' (mem_Ioc.mp hn).2, filter_filter]
  exact sum_congr (by ext p; simp only [mem_filter]; grind) (fun _ _ => rfl)

theorem weightedInversion {G : Type*} [CommGroup G] [DecidableEq G]
    (rough : ℕ → Prop) [DecidablePred rough] (cls : ℕ → G)
    (hr : ∀ a b : ℕ, 0 < a → 0 < b → (rough (a * b) ↔ rough a ∧ rough b))
    (hc : ∀ a b : ℕ, rough a → rough b → cls (a * b) = cls a * cls b)
    (φ : ℝ) (c : G) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, if rough n then
      (Λ n * Real.log n + (Λ * Λ) n) / n * center φ c (cls n) else 0) =
    ∑ p ∈ (Ioc 0 N ×ˢ Ioc 0 N).filter (fun p => p.1 * p.2 ≤ N),
      if rough p.1 ∧ rough p.2 then (μ p.1 : ℝ) / p.1 *
        (Real.log p.2 ^ 2 / p.2 * center φ (c * (cls p.1)⁻¹) (cls p.2)) else 0 := by
  rw [← finiteReindex]
  apply sum_congr rfl
  intro n hn
  have hs := congrArg (fun a : ArithmeticFunction ℝ => a n) selberg
  change ((μ : ArithmeticFunction ℝ) * D ArithmeticFunction.log) n =
    Real.log n * Λ n + (Λ * Λ) n at hs
  rw [mul_comm (Λ n), ← hs, ArithmeticFunction.mul_apply]
  by_cases h : rough n
  · simp only [if_pos h, div_eq_mul_inv, sum_mul]
    apply sum_congr rfl
    intro p hp
    have he := (Nat.mem_divisorsAntidiagonal.mp hp).1
    have ha := Nat.ne_zero_of_mem_divisorsAntidiagonal hp
    have hh := (hr p.1 p.2 (Nat.pos_of_ne_zero ha.1) (Nat.pos_of_ne_zero ha.2)).mp
      (he.symm ▸ h)
    rw [if_pos hh, ← he, hc _ _ hh.1 hh.2, transport, Nat.cast_mul]
    change ((μ p.1 : ℝ) * (Real.log p.2 * Real.log p.2)) * _ * _ = _
    ring
  · rw [if_neg h]
    symm
    apply sum_eq_zero
    intro p hp
    have ha := Nat.ne_zero_of_mem_divisorsAntidiagonal hp
    apply if_neg
    intro hh
    exact h ((Nat.mem_divisorsAntidiagonal.mp hp).1 ▸
      (hr p.1 p.2 (Nat.pos_of_ne_zero ha.1) (Nat.pos_of_ne_zero ha.2)).mpr hh)


end LaneAA.SignedProduct

end

namespace LaneAA.CenteredSpecialization

open Finset ArithmeticFunction
open scoped ArithmeticFunction Moebius Classical

noncomputable section

def rough (Y : ℝ) (n : ℕ) : Prop := 0 < n ∧ RoughHarmonic.rough Y n

theorem rough_mul (Y : ℝ) (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    rough Y (a * b) ↔ rough Y a ∧ rough Y b := by
  constructor
  · intro h
    exact ⟨⟨ha, fun p hp hp' => h.2 p hp (dvd_mul_of_dvd_left hp' b)⟩,
      ⟨hb, fun p hp hp' => h.2 p hp (dvd_mul_of_dvd_right hp' a)⟩⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨Nat.mul_pos ha hb, fun p hp hp' =>
      (hp.dvd_mul.mp hp').elim (h₁.2 p hp) (h₂.2 p hp)⟩

theorem rough_coprime {q n : ℕ} {Y : ℝ} (hq : 0 < q) (hqY : (q : ℝ) ≤ Y)
    (hn : rough Y n) : n.Coprime q := by
  by_contra h
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h
  have hpq := Nat.le_of_dvd hq (hd.trans (Nat.gcd_dvd_right n q))
  exact (not_lt_of_ge ((by exact_mod_cast hpq : (p : ℝ) ≤ q).trans hqY))
    (hn.2 p hp (hd.trans (Nat.gcd_dvd_left n q)))

def cls {q : ℕ} {Y : ℝ} (hq : 0 < q) (hqY : (q : ℝ) ≤ Y) (n : ℕ) :
    (ZMod q)ˣ :=
  if h : rough Y n then ZMod.unitOfCoprime n (rough_coprime hq hqY h) else 1

theorem coe_cls {q n : ℕ} {Y : ℝ} (hq : 0 < q) (hqY : (q : ℝ) ≤ Y)
    (h : rough Y n) : (cls hq hqY n : ZMod q) = n := by
  rw [cls, dif_pos h, ZMod.coe_unitOfCoprime]

theorem cls_mul {q : ℕ} {Y : ℝ} (hq : 0 < q) (hqY : (q : ℝ) ≤ Y)
    (a b : ℕ) (ha : rough Y a) (hb : rough Y b) :
    cls hq hqY (a * b) = cls hq hqY a * cls hq hqY b := by
  apply Units.ext
  rw [Units.val_mul, coe_cls hq hqY ((rough_mul Y a b ha.1 hb.1).2 ⟨ha, hb⟩),
    coe_cls hq hqY ha, coe_cls hq hqY hb, Nat.cast_mul]

theorem class_rep {q n : ℕ} {Y : ℝ} (hq : 0 < q) (hqY : (q : ℝ) ≤ Y)
    (hn : rough Y n) (c : (ZMod q)ˣ) :
    let a := (c : ZMod q).val
    a < q ∧ a.Coprime q ∧ (cls hq hqY n = c ↔ n ≡ a [MOD q]) := by
  have : NeZero q := ⟨hq.ne'⟩
  dsimp only
  refine ⟨ZMod.val_lt _, ZMod.val_coe_unit_coprime c, ?_⟩
  rw [Units.ext_iff, coe_cls hq hqY hn, ← ZMod.natCast_eq_natCast_iff,
    ZMod.natCast_zmod_val]

theorem pair_cutoff {t : ℝ} (ht : 0 ≤ t) {d m : ℕ} (hd : 0 < d) :
    m ∈ Ioc 0 ⌊t⌋₊ ∧ d * m ≤ ⌊t⌋₊ ↔ m ∈ Ioc 0 ⌊t / d⌋₊ := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have ht' : 0 ≤ t / (d : ℝ) := div_nonneg ht hd'.le
  simp only [mem_Ioc, Nat.le_floor_iff ht, Nat.le_floor_iff ht', Nat.cast_mul]
  rw [le_div_iff₀ hd', mul_comm (m : ℝ)]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by
    have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
    exact (le_mul_of_one_le_left (Nat.cast_nonneg m) hd₁).trans h.2⟩, h.2⟩⟩

theorem weightedInversionReal {q : ℕ} {Y t : ℝ} (hq : 0 < q)
    (hqY : (q : ℝ) ≤ Y) (ht : 0 ≤ t) (c : (ZMod q)ˣ) :
    (∑ n ∈ RoughHarmonic.roughPrefix Y t,
      (Λ n * Real.log n + (Λ * Λ) n) / n *
        SignedProduct.center (q.totient : ℝ) c (cls hq hqY n)) =
    ∑ d ∈ RoughHarmonic.roughPrefix Y t, (μ d : ℝ) / d *
      (∑ m ∈ RoughHarmonic.roughPrefix Y (t / d), Real.log m ^ 2 / m *
        SignedProduct.center (q.totient : ℝ) (c * (cls hq hqY d)⁻¹) (cls hq hqY m)) := by
  have prefix_eq (v : ℝ) :
      RoughHarmonic.roughPrefix Y v = (Ioc 0 ⌊v⌋₊).filter (rough Y) := by
    ext n
    simp only [RoughHarmonic.roughPrefix, mem_filter, mem_Icc, mem_Ioc, rough]
    exact ⟨fun ⟨⟨h₁, h₂⟩, h₃⟩ => ⟨⟨h₁, h₂⟩, h₁, h₃⟩,
      fun ⟨⟨h₁, h₂⟩, _, h₃⟩ => ⟨⟨h₁, h₂⟩, h₃⟩⟩
  simp only [prefix_eq, sum_filter]
  rw [SignedProduct.weightedInversion (rough Y) (cls hq hqY) (rough_mul Y)
    (cls_mul hq hqY)]
  rw [sum_filter, sum_product]
  apply sum_congr rfl
  intro d hd
  rw [← sum_filter]
  have hcut : (Ioc 0 ⌊t⌋₊).filter (fun m => d * m ≤ ⌊t⌋₊) =
      Ioc 0 ⌊t / d⌋₊ := by
    ext m
    exact mem_filter.trans (pair_cutoff ht (mem_Ioc.mp hd).1)
  rw [hcut]
  by_cases hr : rough Y d
  · simp only [hr, true_and, if_true, mul_sum, mul_ite, mul_zero]
  · simp [hr]

theorem moebiusHarmonicBound {Y t : ℝ} (hY : 2 ≤ Y) (hYt : Y ≤ t) :
    (∑ d ∈ RoughHarmonic.roughPrefix Y t, |(μ d : ℝ)| / d) ≤
      Real.exp (2 * (Real.log 4 + 3 + Real.log 2) / Real.log 2 + 3/2) *
        (Real.log t / Real.log Y) := by
  refine le_trans ?_ (RoughHarmonic.le_log_ratio hY hYt)
  apply sum_le_sum
  intro d _
  rw [← one_div]
  exact div_le_div_of_nonneg_right (by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))) (Nat.cast_nonneg d)


end
end LaneAA.CenteredSpecialization

namespace LaneAA.CenteredBound

open Finset ArithmeticFunction
open scoped ArithmeticFunction Moebius Classical
open CenteredSpecialization

noncomputable section

theorem inner_eq_weighted {q : ℕ} {Y : ℝ} (hq : 0 < q)
    (hqY : (q : ℝ) ≤ Y) (v : ℝ) (c : (ZMod q)ˣ) :
    (∑ m ∈ RoughHarmonic.roughPrefix Y v, Real.log m ^ 2 / m *
      SignedProduct.center (q.totient : ℝ) c (cls hq hqY m)) =
    WeightedJoin.weighted v Y q (c : ZMod q).val := by
  have hY : 0 ≤ Y := (Nat.cast_nonneg q).trans hqY
  have hpref : RoughHarmonic.roughPrefix Y v =
      (Ioc 0 ⌊v⌋₊).filter (RoughHarmonic.rough Y) := by
    ext m
    simp only [RoughHarmonic.roughPrefix, mem_filter, mem_Icc, mem_Ioc]
    rfl
  rw [hpref, sum_filter, WeightedJoin.weighted]
  apply sum_congr rfl
  intro m hm
  have hprod : (∏ p ∈ Nat.primesLE ⌊Y⌋₊, p).Coprime m ↔
      RoughHarmonic.rough Y m := by
    rw [Nat.coprime_prod_left_iff]
    constructor
    · intro h p hp hpm
      by_contra! hpY
      exact (hp.coprime_iff_not_dvd.mp
        (h p (Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hY).mpr hpY, hp⟩))) hpm
    · intro h p hp
      obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hp
      exact hprime.coprime_iff_not_dvd.mpr fun hpm =>
        (not_lt_of_ge ((Nat.le_floor_iff hY).mp hle)) (h p hprime hpm)
  by_cases hr : RoughHarmonic.rough Y m
  · have hr' : rough Y m := ⟨(mem_Ioc.mp hm).1, hr⟩
    have hc := (class_rep hq hqY hr' c).2.2
    rw [if_pos hr, if_pos ⟨hprod.mpr hr, (rough_coprime hq hqY hr').symm⟩]
    simp only [SignedProduct.center, hc]
  · simp [hr, hprod]

def A : ℝ :=
  let H := WeightedDensity.H₀
  (8 * H + 1) * ((4 * H + 1) ^ 3 / 3 + 2 * (4 * H + 1) ^ 2) +
    192 * (WeightedJoin.K + 2 * WeightedJoin.C + 1)

def D : ℝ :=
  Real.exp (2 * (Real.log 4 + 3 + Real.log 2) / Real.log 2 + 3/2)

theorem centeredMangoldtBound {B q : ℕ} {t : ℝ}
    (hB : WeightedDensity.B₀ ≤ B) (hq : 2 ≤ q) (ht : (q : ℝ) ^ B ≤ t)
    (c : (ZMod q)ˣ) :
    let Y : ℝ := (q : ℝ) ^ B
    let hqpos : 0 < q := by omega
    let hqY : (q : ℝ) ≤ Y := by
      have hB' : (12 : ℝ) ≤ B :=
        (le_max_left _ _).trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr hB))
      have hB₁ : 1 ≤ B := by exact_mod_cast (show (1 : ℝ) ≤ B by linarith)
      have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
      simpa only [pow_one] using pow_le_pow_right₀ hq₁ hB₁
    |∑ n ∈ RoughHarmonic.roughPrefix Y t,
      (Λ n * Real.log n + (Λ * Λ) n) / n *
        SignedProduct.center (q.totient : ℝ) c (cls hqpos hqY n)| ≤
      A * D * Real.log Y * Real.log t / q.totient := by
  intro Y hqpos hqY
  have hY : 2 ≤ Y := (WeightedDensity.uniformPremises hB hq).1
  have hYt : Y ≤ t := ht
  have ht₀ : 0 ≤ t := by linarith
  have : NeZero q := ⟨hqpos.ne'⟩
  have hlog : 0 < Real.log Y := Real.log_pos (by linarith)
  have hA : 0 ≤ A := by
    have hH : 0 ≤ WeightedDensity.H₀ := le_trans (by norm_num) (le_max_left _ _)
    unfold A WeightedJoin.K WeightedJoin.C
    dsimp only
    positivity
  let M : ℝ := A * Real.log Y ^ 2 / q.totient
  let f (d : ℕ) : ℝ :=
    (μ d : ℝ) / d * WeightedJoin.weighted (t / d) Y q
      (↑(c * (cls hqpos hqY d)⁻¹) : ZMod q).val
  rw [weightedInversionReal hqpos hqY ht₀ c]
  simp only [inner_eq_weighted hqpos hqY]
  change |∑ d ∈ RoughHarmonic.roughPrefix Y t, f d| ≤ _
  calc
    _ ≤ ∑ d ∈ RoughHarmonic.roughPrefix Y t, |f d| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ RoughHarmonic.roughPrefix Y t, (|(μ d : ℝ)| / d) * M := by
      apply sum_le_sum
      intro d _
      dsimp only [f]
      have hd : |(d : ℝ)| = (d : ℝ) := abs_of_nonneg (Nat.cast_nonneg d)
      rw [abs_mul, abs_div, hd]
      exact mul_le_mul_of_nonneg_left
        (WeightedJoin.weightedRealUniform hB hq
          (ZMod.val_coe_unit_coprime (c * (cls hqpos hqY d)⁻¹)) (t / d))
        (div_nonneg (abs_nonneg _) (Nat.cast_nonneg d))
    _ ≤ (D * (Real.log t / Real.log Y)) * M := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (moebiusHarmonicBound hY hYt)
        (div_nonneg (mul_nonneg hA (sq_nonneg _)) (Nat.cast_nonneg _))
    _ = _ := by
      dsimp only [M]
      field_simp [hlog.ne']


end
end LaneAA.CenteredBound

namespace LaneAA.SignedMain

open Finset Real

noncomputable section

def K : ℝ := log 4 + 3 + log 2
def C : ℝ := (1 + 2 * K / log 2) * (2 + K / log 2)

def a (p : ℕ) : ℝ := log (p : ℝ) / p
def primes (Y x : ℝ) : Finset ℕ := (Nat.primesLE ⌊x⌋₊).filter (fun p => Y < (p : ℝ))
def F (x : ℝ) : ℝ := ∑ p ∈ Nat.primesLE ⌊x⌋₊, a p
def mass (Y x : ℝ) : ℝ := ∑ p ∈ primes Y x, a p

def Q (Y t : ℝ) : ℝ :=
  (∑ p ∈ primes Y t, a p * log (p : ℝ)) +
    ∑ p ∈ primes Y t, ∑ r ∈ (primes Y t).filter (fun r : ℕ => (p : ℝ) * (r : ℝ) ≤ t), a p * a r

theorem mem_primes {Y x : ℝ} {p : ℕ} (hx : 0 ≤ x) :
    p ∈ primes Y x ↔ (p : ℝ) ≤ x ∧ p.Prime ∧ Y < (p : ℝ) := by
  simp [primes, Nat.mem_primesLE, Nat.le_floor_iff hx, and_assoc]

theorem a_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ a p := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  exact div_nonneg (log_nonneg hp') (by positivity)

theorem K_nonneg : 0 ≤ K := by
  unfold K
  have := log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
  have := log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  linarith

theorem mass_eq_sub {Y x : ℝ} (hY : 0 ≤ Y) (h : Y ≤ x) :
    mass Y x = F x - F Y := by
  have hsub : Nat.primesLE ⌊Y⌋₊ ⊆ Nat.primesLE ⌊x⌋₊ := by
    intro p hp
    rw [Nat.mem_primesLE] at hp ⊢
    exact ⟨hp.1.trans (Nat.floor_mono h), hp.2⟩
  have heq : primes Y x = Nat.primesLE ⌊x⌋₊ \ Nat.primesLE ⌊Y⌋₊ := by
    ext p
    simp only [mem_primes (hY.trans h), mem_sdiff, Nat.mem_primesLE, Nat.le_floor_iff hY,
      Nat.le_floor_iff (hY.trans h)]
    constructor
    · rintro ⟨hp, hprime, hYp⟩
      exact ⟨⟨hp, hprime⟩, fun h => (not_le_of_gt hYp) h.1⟩
    · rintro ⟨⟨hp, hprime⟩, hn⟩
      exact ⟨hp, hprime, lt_of_not_ge (fun h => hn ⟨h, hprime⟩)⟩
  unfold mass F
  rw [heq]
  linarith [sum_sdiff hsub (f := a)]

theorem mass_bound {Y x : ℝ} (hY : 2 ≤ Y) (hx : 1 ≤ x) :
    |mass Y x - log x| ≤ log Y + 2 * K := by
  have hY0 : 0 ≤ Y := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hlogY : 0 ≤ log Y := log_nonneg (by linarith)
  by_cases h : Y ≤ x
  · have h1 : |F x - log x| ≤ K := ZetaLean.Mertens.mertens_first_real (hY.trans h)
    have h2 : |F Y - log Y| ≤ K := ZetaLean.Mertens.mertens_first_real hY
    rw [mass_eq_sub hY0 h, abs_le] at *
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · have he : primes Y x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hpx, _, hYp⟩ := (mem_primes hx0).mp hp
      exact h (hYp.le.trans hpx)
    simp only [mass, he, sum_empty, zero_sub, abs_neg, abs_of_nonneg (log_nonneg hx)]
    linarith [log_le_log (by linarith : 0 < x) (le_of_not_ge h), K_nonneg]

/-- Exact ordered hyperbola: the row cutoff is `t/p`, including the boundary. -/
theorem hyperbola {Y t : ℝ} (hY : 2 ≤ Y) (ht : Y ≤ t) :
    Q Y t = ∑ p ∈ primes Y t, a p * (log (p : ℝ) + mass Y (t / p)) := by
  have ht0 : 0 ≤ t := by linarith
  unfold Q
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  obtain ⟨hpt, _, hYp⟩ := (mem_primes ht0).mp hp
  have hp0 : 0 < (p : ℝ) := by linarith
  have hp1 : 1 ≤ (p : ℝ) := by linarith
  have hdiv : t / (p : ℝ) ≤ t := (div_le_iff₀ hp0).mpr (by nlinarith)
  have hrow : (primes Y t).filter (fun r : ℕ => (p : ℝ) * (r : ℝ) ≤ t) = primes Y (t / p) := by
    ext r
    simp only [mem_filter, mem_primes ht0, mem_primes (div_nonneg ht0 hp0.le),
      le_div_iff₀ hp0]
    constructor
    · rintro ⟨⟨_, hr, hYr⟩, hpr⟩
      exact ⟨by rwa [mul_comm], hr, hYr⟩
    · rintro ⟨hrp, hr, hYr⟩
      exact ⟨⟨((le_div_iff₀ hp0).mpr hrp).trans hdiv, hr, hYr⟩, by rwa [mul_comm]⟩
  rw [hrow, ← mul_sum, ← mul_add]
  rfl

/-- An unconditional explicit bound for the total, uncentered quadratic term. -/
theorem main_bound {Y t : ℝ} (hY : 2 ≤ Y) (ht : Y ≤ t) :
    |Q Y t - (log t)^2| ≤ C * log Y * log t := by
  have ht2 := hY.trans ht
  have ht0 : 0 < t := by linarith
  have hL : 0 ≤ log t := log_nonneg (by linarith)
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have h2Y : log 2 ≤ log Y := log_le_log (by norm_num) hY
  have h2t : log 2 ≤ log t := log_le_log (by norm_num) ht2
  have hD : 0 ≤ log Y + 2 * K := by linarith [K_nonneg]
  have hm : mass Y t ≤ log t + K := by
    have hb : |F t - log t| ≤ K := ZetaLean.Mertens.mertens_first_real ht2
    have hf : 0 ≤ F Y := sum_nonneg fun p hp => a_nonneg (Nat.mem_primesLE.mp hp).2
    rw [mass_eq_sub (by linarith) ht]
    linarith [(abs_le.mp hb).2]
  have he : |Q Y t - log t * mass Y t| ≤ mass Y t * (log Y + 2 * K) := by
    rw [hyperbola hY ht, mass, mul_sum, ← sum_sub_distrib, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_)
    obtain ⟨hpt, hprime, hYp⟩ := (mem_primes ht0.le).mp hp
    have hp0 : 0 < (p : ℝ) := by linarith
    have hpdiv : 1 ≤ t / (p : ℝ) := (le_div_iff₀ hp0).mpr (by simpa)
    have hlog := log_div ht0.ne' hp0.ne'
    have heq : a p * (log (p : ℝ) + mass Y (t / p)) - log t * a p =
        a p * (mass Y (t / p) - log (t / p)) := by rw [hlog]; ring
    rw [heq, abs_mul, abs_of_nonneg (a_nonneg hprime)]
    exact mul_le_mul_of_nonneg_left (mass_bound hY hpdiv) (a_nonneg hprime)
  have hsplit : Q Y t - (log t)^2 =
      (Q Y t - log t * mass Y t) + log t * (mass Y t - log t) := by ring
  have hb := mass_bound hY (show 1 ≤ t by linarith)
  have hDY : log Y + 2 * K ≤ (1 + 2 * K / log 2) * log Y := by
    have := mul_le_mul_of_nonneg_left h2Y
      (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) K_nonneg) h2.le)
    have hcancel : 2 * K / log 2 * log 2 = 2 * K := div_mul_cancel₀ _ h2.ne'
    linarith
  have hLt : 2 * log t + K ≤ (2 + K / log 2) * log t := by
    have := mul_le_mul_of_nonneg_left h2t (div_nonneg K_nonneg h2.le)
    have hcancel : K / log 2 * log 2 = K := div_mul_cancel₀ _ h2.ne'
    linarith
  calc
    _ ≤ (log t + K) * (log Y + 2 * K) + log t * (log Y + 2 * K) := by
      rw [hsplit]
      refine (abs_add_le _ _).trans (add_le_add (he.trans (mul_le_mul_of_nonneg_right hm hD)) ?_)
      rw [abs_mul, abs_of_nonneg hL]
      exact mul_le_mul_of_nonneg_left hb hL
    _ = (log Y + 2 * K) * (2 * log t + K) := by ring
    _ ≤ ((1 + 2 * K / log 2) * log Y) * ((2 + K / log 2) * log t) := by
      exact mul_le_mul hDY hLt (by linarith [K_nonneg]) (hD.trans hDY)
    _ = C * log Y * log t := by unfold C; ring

end
end LaneAA.SignedMain



open Finset
open scoped BigOperators

namespace LaneAA.PrimePowerCleanup

noncomputable def weight (p j : ℕ) : ℝ :=
  Real.log p / (p : ℝ) ^ (j + 2)

private theorem row_le (p J : ℕ) (hp : 2 ≤ p) :
    ∑ j ∈ range J, weight p j ≤ 4 / (Real.sqrt p) ^ 3 := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  let x : ℝ := (p : ℝ)⁻¹
  have hx : 0 ≤ x := inv_nonneg.mpr hp0.le
  have hx' : x ≤ 1 / 2 := by
    dsimp [x]
    simpa only [one_div] using (inv_le_inv₀ hp0 (by norm_num)).mpr hp'
  let S : ℝ := ∑ j ∈ range J, x ^ j
  have hS : 0 ≤ S := sum_nonneg fun _ _ ↦ pow_nonneg hx _
  have hS' : S ≤ 2 := by
    have hg : S * (x - 1) = x ^ J - 1 := geom_sum_mul x J
    have hm := mul_nonneg hS (sub_nonneg.mpr hx')
    nlinarith [pow_nonneg hx J]
  have hs : 0 < Real.sqrt p := Real.sqrt_pos.2 hp0
  have hs2 := Real.sq_sqrt hp0.le
  have hl : Real.log p ≤ 2 * Real.sqrt p := by
    have h := Real.log_le_sub_one_of_pos hs
    rw [Real.log_sqrt hp0.le] at h
    linarith
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  calc
    ∑ j ∈ range J, weight p j = (Real.log p / (p : ℝ)^2) * S := by
      rw [show S = _ from rfl, mul_sum]
      apply sum_congr rfl
      intro j _
      simp [weight, pow_add, x, div_eq_mul_inv]
      ring
    _ ≤ (Real.log p / (p : ℝ)^2) * 2 :=
      mul_le_mul_of_nonneg_left hS' (by positivity)
    _ ≤ (2 * Real.sqrt p / (p : ℝ)^2) * 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hl (by positivity)) (by norm_num)
    _ = 4 / (Real.sqrt p)^3 := by
      let s := Real.sqrt p
      change (2 * s / (p : ℝ)^2) * 2 = 4 / s^3
      have he : s^2 = p := hs2
      rw [← he]
      field_simp [show s ≠ 0 from hs.ne']
      norm_num

private theorem step_le (n : ℕ) (hn : 1 ≤ n) :
    4 / (Real.sqrt ((n : ℝ) + 1))^3 ≤
      8 / Real.sqrt n - 8 / Real.sqrt ((n : ℝ) + 1) := by
  let a := Real.sqrt (n : ℝ)
  let b := Real.sqrt ((n : ℝ) + 1)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < a := Real.sqrt_pos.2 (by linarith)
  have hb : 0 < b := Real.sqrt_pos.2 (by linarith)
  have ha2 : a^2 = n := Real.sq_sqrt (by linarith)
  have hb2 : b^2 = (n : ℝ) + 1 := Real.sq_sqrt (by linarith)
  have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  change 4 / b^3 ≤ 8 / a - 8 / b
  have he : 8 / a - 8 / b = 8 / (a * b * (a + b)) := by
    have h : (b - a) * (a + b) = 1 := by nlinarith
    field_simp
    linear_combination h
  rw [he]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have h₁ := mul_le_mul_of_nonneg_right hab (show 0 ≤ a + b by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (show a + b ≤ b + b by linarith) hb.le
  have h₃ := mul_le_mul_of_nonneg_right (show a * (a + b) ≤ 2 * b^2 by nlinarith) hb.le
  linarith

/-- The prime restriction can be replaced by any selection of bases above `Y`. -/
theorem tail (Y N J : ℕ) (hY : 1 ≤ Y) (P : ℕ → Prop) [DecidablePred P] :
    ∑ p ∈ (range N).filter (fun p ↦ Y < p ∧ P p), ∑ j ∈ range J, weight p j
      ≤ 8 / Real.sqrt Y := by
  have h (N : ℕ) :
      ∑ p ∈ (range N).filter (fun p ↦ Y < p ∧ P p), ∑ j ∈ range J, weight p j
        ≤ 8 / Real.sqrt Y - 8 / Real.sqrt (max Y (N - 1) : ℕ) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_filter, sum_range_succ, ← sum_filter]
      by_cases hN : Y < N
      · have e₁ : max Y (N - 1) = N - 1 := by omega
        have e₂ : max Y (N + 1 - 1) = N := by omega
        rw [e₁] at ih
        rw [e₂]
        have hs := step_le (N - 1) (by omega)
        have hc : ((N - 1 : ℕ) : ℝ) + 1 = N := by
          rw [Nat.cast_sub (by omega : 1 ≤ N)]
          push_cast
          ring
        rw [hc] at hs
        have hr := row_le N J (by omega)
        by_cases hP : P N
        · simp only [hN, hP, and_self, if_true]
          linarith
        · simp only [hP, and_false, if_false, add_zero]
          linarith [show 0 ≤ 4 / (Real.sqrt N)^3 by positivity]
      · have e₁ : max Y (N - 1) = Y := by omega
        have e₂ : max Y (N + 1 - 1) = Y := by omega
        rw [e₁] at ih
        rw [e₂]
        simpa [hN] using ih
  exact (h N).trans (sub_le_self _ (by positivity))

/-- Arbitrary cutoffs may be imposed by setting the respective gate to zero.
The ordered-pair deletion charges the two possible higher-power coordinates. -/
theorem deletion {ι : Type*} (s : Finset ι) (w l : ι → ℝ) (g : ι → ι → ℝ)
    (H : ι → Prop) [DecidablePred H] (L S M : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hl : ∀ i ∈ s, l i ≤ L)
    (hg : ∀ i ∈ s, ∀ j ∈ s, g i j ≤ 1)
    (hL : 0 ≤ L)
    (hS : ∑ i ∈ s.filter H, w i ≤ S) (hm : ∑ i ∈ s, w i ≤ M) :
    (∑ i ∈ s.filter H, w i * l i) +
      (∑ i ∈ s, ∑ j ∈ s, if H i ∨ H j then w i * w j * g i j else 0)
      ≤ S * (L + 2 * M) := by
  let v : ι → ℝ := fun i ↦ if H i then w i else 0
  have hvsum : ∑ i ∈ s, v i = ∑ i ∈ s.filter H, w i := (sum_filter ..).symm
  have hv : ∀ i ∈ s, 0 ≤ v i := by
    intro i hi
    by_cases h : H i <;> simp [v, h, hw i hi]
  have hsum : 0 ≤ ∑ i ∈ s, v i := sum_nonneg hv
  have hS0 : 0 ≤ S := hsum.trans (hvsum ▸ hS)
  have h₁ : ∑ i ∈ s.filter H, w i * l i ≤ S * L := by
    calc
      _ ≤ ∑ i ∈ s.filter H, w i * L := by
        apply sum_le_sum
        intro i hi
        have his := (mem_filter.mp hi).1
        exact mul_le_mul_of_nonneg_left (hl i his) (hw i his)
      _ ≤ S * L := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right hS hL
  have h₂ : (∑ i ∈ s, ∑ j ∈ s, if H i ∨ H j then w i * w j * g i j else 0)
      ≤ 2 * (S * M) := by
    calc
      _ ≤ ∑ i ∈ s, ∑ j ∈ s, (v i * w j + w i * v j) := by
        apply sum_le_sum
        intro i hi
        apply sum_le_sum
        intro j hj
        have hwij := mul_nonneg (hw i hi) (hw j hj)
        have h := mul_le_mul_of_nonneg_left (hg i hi j hj) hwij
        by_cases hI : H i <;> by_cases hJ : H j <;>
          simp [v, hI, hJ] at * <;> linarith
      _ = (∑ i ∈ s, v i) * (∑ j ∈ s, w j) +
          (∑ i ∈ s, w i) * (∑ j ∈ s, v j) := by
        simp only [sum_add_distrib, ← mul_sum, ← sum_mul]
      _ = 2 * ((∑ i ∈ s, v i) * (∑ j ∈ s, w j)) := by ring
      _ ≤ 2 * (S * M) := by
        have h : ∑ i ∈ s, v i ≤ S := hvsum ▸ hS
        have hm0 : 0 ≤ ∑ i ∈ s, w i := sum_nonneg hw
        exact mul_le_mul_of_nonneg_left (mul_le_mul h hm hm0 hS0) (by norm_num)
  calc
    _ ≤ S * L + 2 * (S * M) := add_le_add h₁ h₂
    _ = S * (L + 2 * M) := by ring

/-- Compose the tail with deletion on actual base/exponent indices. The
`j = 0` index is the first power, and `j > 0` marks higher powers. -/
theorem power_deletion (Y N J : ℕ) (hY : 1 ≤ Y) (P : ℕ → Prop) [DecidablePred P]
    (a l : ℕ × ℕ → ℝ) (g : (ℕ × ℕ) → (ℕ × ℕ) → ℝ) (L M : ℝ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (hL : 0 ≤ L)
    (hl : ∀ i ∈ ((range N).filter (fun p ↦ Y < p ∧ P p)) ×ˢ range (J+1), l i ≤ L)
    (hg : ∀ i ∈ ((range N).filter (fun p ↦ Y < p ∧ P p)) ×ˢ range (J+1),
      ∀ j ∈ ((range N).filter (fun p ↦ Y < p ∧ P p)) ×ˢ range (J+1), g i j ≤ 1)
    (hm : ∑ i ∈ ((range N).filter (fun p ↦ Y < p ∧ P p)) ×ˢ range (J+1),
      (Real.log i.1 / (i.1 : ℝ) ^ (i.2+1)) * a i ≤ M) :
    let s := ((range N).filter (fun p ↦ Y < p ∧ P p)) ×ˢ range (J+1)
    let w := fun i : ℕ × ℕ ↦ (Real.log i.1 / (i.1 : ℝ) ^ (i.2+1)) * a i
    (∑ i ∈ s.filter (fun i ↦ 0 < i.2), w i * l i) +
      (∑ i ∈ s, ∑ j ∈ s,
        if 0 < i.2 ∨ 0 < j.2 then w i * w j * g i j else 0)
      ≤ (8 / Real.sqrt Y) * (L + 2 * M) := by
  dsimp only
  have hw (i : ℕ × ℕ) (hp : Y < i.1) :
      0 ≤ Real.log i.1 / (i.1 : ℝ) ^ (i.2+1) := by
    have hr : (1 : ℝ) ≤ i.1 := by exact_mod_cast (show 1 ≤ i.1 by omega)
    exact div_nonneg (Real.log_nonneg hr) (pow_nonneg (by linarith) _)
  apply deletion _ _ _ _ (fun i : ℕ × ℕ ↦ 0 < i.2) L _ M ?_ hl hg hL ?_ hm
  · intro i hi
    have hp := (mem_filter.mp (mem_product.mp hi).1).2.1
    exact mul_nonneg (hw i hp) (ha i).1
  · refine le_trans (sum_le_sum (g := fun i : ℕ × ℕ ↦
      Real.log i.1 / (i.1 : ℝ) ^ (i.2+1)) ?_) ?_
    · intro i hi
      have hp := (mem_filter.mp (mem_product.mp (mem_filter.mp hi).1).1).2.1
      exact mul_le_of_le_one_right (hw i hp) (ha i).2
    · rw [sum_filter, sum_product]
      convert! tail Y N J hY P using 1
      apply sum_congr rfl
      intro p _
      rw [sum_range_succ']
      simp [weight, Nat.add_assoc]


end LaneAA.PrimePowerCleanup

namespace LaneAA.CenteredResidual

open Finset ArithmeticFunction
open scoped ArithmeticFunction Classical
noncomputable section

def value (i : ℕ × ℕ) : ℕ := i.1 ^ (i.2 + 1)
def box (Y t : ℝ) : Finset (ℕ × ℕ) :=
  ((range (⌊t⌋₊ + 1)).filter (fun p => ⌊Y⌋₊ < p ∧ p.Prime)) ×ˢ range (⌊t⌋₊ + 1)
def mask (t : ℝ) (i : ℕ × ℕ) : ℝ := if (value i : ℝ) ≤ t then 1 else 0
def w (t : ℝ) (i : ℕ × ℕ) : ℝ := Λ (value i) / (value i : ℝ) * mask t i
def single (t : ℝ) (C : ℕ → Prop) (i : ℕ × ℕ) : ℝ :=
  if (value i : ℝ) ≤ t ∧ C (value i) then Real.log (value i : ℝ) else 0
def gate (t : ℝ) (C : ℕ → Prop) (i j : ℕ × ℕ) : ℝ :=
  if (value i * value j : ℕ) ≤ t ∧ C (value i * value j) then 1 else 0

theorem prime_of_mem {Y t : ℝ} {i : ℕ × ℕ} (hi : i ∈ box Y t) : i.1.Prime :=
  (mem_filter.mp (mem_product.mp hi).1).2.2

theorem weight_eq {i : ℕ × ℕ} (hp : i.1.Prime) (t : ℝ) :
    w t i = (Real.log i.1 / (i.1 : ℝ) ^ (i.2 + 1)) * mask t i := by
  simp [w, value, vonMangoldt_apply_pow (Nat.succ_ne_zero _), vonMangoldt_apply_prime hp]

theorem finite_unique {Y t : ℝ} (hY : 0 ≤ Y) (ht : 0 ≤ t) (n : ℕ) :
    (∃! i, i ∈ box Y t ∧ (value i : ℝ) ≤ t ∧ value i = n) ↔
      n ∈ RoughHarmonic.roughPrefix Y t ∧ Λ n ≠ 0 := by
  constructor
  · rintro ⟨i, ⟨hi, hcut, rfl⟩, _⟩
    have hp := prime_of_mem hi
    have hpY : Y < (i.1 : ℝ) := by
      exact lt_of_not_ge fun h => (not_le_of_gt (mem_filter.mp (mem_product.mp hi).1).2.1)
        ((Nat.le_floor_iff hY).2 h)
    refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, (Nat.le_floor_iff ht).2 hcut⟩, ?_⟩,
      vonMangoldt_ne_zero_iff.mpr ((isPrimePow_nat_iff _).mpr
        ⟨i.1, i.2 + 1, hp, by omega, rfl⟩)⟩
    · exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
    · intro p hprime hd
      -- Both bases are prime; divisibility of the base already forces equality.
      have hh : p = i.1 :=
        (Nat.dvd_prime hp).mp (hprime.dvd_of_dvd_pow hd) |>.resolve_left hprime.ne_one
      simpa [hh] using hpY
  · rintro ⟨hn, hΛ⟩
    obtain ⟨p, hpn, k, hkn, hp, hk, rfl⟩ :=
      (isPrimePow_nat_iff_bounded n).mp (vonMangoldt_ne_zero_iff.mp hΛ)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
    have hfloor := (mem_Icc.mp (mem_filter.mp hn).1).2
    have hpY := (mem_filter.mp hn).2 p hp (dvd_pow_self _ (Nat.succ_ne_zero _))
    have hi : (p,j) ∈ box Y t := by
      apply mem_product.mpr
      exact ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), lt_of_not_ge (fun h =>
        (not_le_of_gt hpY) ((Nat.le_floor_iff hY).mp h)), hp⟩, mem_range.mpr (by omega)⟩
    refine ⟨(p,j), ⟨hi, (Nat.le_floor_iff ht).mp hfloor, rfl⟩, ?_⟩
    rintro ⟨r,l⟩ ⟨hr, _, he⟩
    exact Prod.ext ((prime_of_mem hr).pow_inj hp he).1 ((prime_of_mem hr).pow_inj hp he).2

theorem product_masks {t : ℝ} {i j : ℕ × ℕ} (hi : i.1.Prime) (hj : j.1.Prime)
    (h : (((value i * value j : ℕ) : ℝ)) ≤ t) :
    mask t i = 1 ∧ mask t j = 1 := by
  have a : 1 ≤ value i := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hi.ne_zero)
  have b : 1 ≤ value j := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hj.ne_zero)
  have ha : value i ≤ value i * value j := by nlinarith
  have hb : value j ≤ value i * value j := by nlinarith
  simp [mask, (show (value i : ℝ) ≤ t from (by exact_mod_cast ha : (value i : ℝ) ≤ ↑(value i * value j)).trans h),
    (show (value j : ℝ) ≤ t from (by exact_mod_cast hb : (value j : ℝ) ≤ ↑(value i * value j)).trans h)]

def E (Y t : ℝ) (C : ℕ → Prop) : ℝ :=
  (∑ i ∈ (box Y t).filter (fun i => 0 < i.2), w t i * single t C i) +
  ∑ i ∈ box Y t, ∑ j ∈ box Y t,
    if 0 < i.2 ∨ 0 < j.2 then w t i * w t j * gate t C i j else 0

theorem mass_le {Y t : ℝ} (ht : 1 ≤ t) :
    ∑ i ∈ box Y t, w t i ≤ Real.log t + (Real.log 4 + 3/2) := by
  let s := (box Y t).filter (fun i => (value i : ℝ) ≤ t)
  have ht0 : 0 ≤ t := by linarith
  have hinj : Set.InjOn value ↑s := by
    intro i hi j hj h
    have he := (prime_of_mem (mem_filter.mp hi).1).pow_inj
      (prime_of_mem (mem_filter.mp hj).1) h
    exact Prod.ext he.1 he.2
  have hsub : s.image value ⊆ Ioc 0 ⌊t⌋₊ := by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
    exact mem_Ioc.mpr ⟨Nat.pos_of_ne_zero (pow_ne_zero _
      (prime_of_mem (mem_filter.mp hi).1).ne_zero), (Nat.le_floor_iff ht0).2 (mem_filter.mp hi).2⟩
  have hN : 1 ≤ ⌊t⌋₊ := (Nat.le_floor_iff ht0).2 (by simpa)
  have hlog : Real.log (⌊t⌋₊ : ℝ) ≤ Real.log t := Real.log_le_log (by positivity)
    (Nat.floor_le ht0)
  calc
    _ = ∑ n ∈ s.image value, Λ n / (n : ℝ) := by
      rw [sum_image hinj, show s = _ from rfl, sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases h : (value i : ℝ) ≤ t <;> simp [w, mask, h]
    _ ≤ ∑ n ∈ Ioc 0 ⌊t⌋₊, Λ n / (n : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ _ := by
      have hm := (abs_le.mp (ZetaLean.Mertens.abs_sum_vonMangoldt_div_sub_log_le hN)).2
      linarith

theorem deletion_bound {Y t : ℝ} (hY : 2 ≤ Y) (ht : Y ≤ t) (C : ℕ → Prop) :
    E Y t C ≤ (8 / Real.sqrt (⌊Y⌋₊ : ℝ)) * (3 * Real.log t + 2 * (Real.log 4 + 3/2)) := by
  have hY0 : 0 ≤ Y := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hw := fun i (hi : i ∈ box Y t) => weight_eq (prime_of_mem hi) t
  have hm := mass_le (Y := Y) ht1
  rw [sum_congr rfl hw] at hm
  have hh := PrimePowerCleanup.power_deletion ⌊Y⌋₊ (⌊t⌋₊+1) ⌊t⌋₊
    ((Nat.le_floor_iff hY0).2 (by norm_num; linarith)) Nat.Prime (mask t) (single t C)
    (gate t C) (Real.log t) (Real.log t + (Real.log 4 + 3/2))
    (fun i => by unfold mask; split <;> norm_num) (Real.log_nonneg ht1)
    (fun i hi => by
      unfold single
      split
      · rename_i h
        exact Real.log_le_log (by
          exact_mod_cast Nat.pos_of_ne_zero (pow_ne_zero (i.2+1) (prime_of_mem hi).ne_zero)) h.1
      · exact Real.log_nonneg ht1)
    (fun i _ j _ => by unfold gate; split <;> norm_num) hm
  calc
    E Y t C = _ := by
      unfold E
      congr 1
      · exact sum_congr rfl fun i hi => by rw [hw i (mem_filter.mp hi).1]
      · exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [hw i hi, hw j hj]
    _ ≤ _ := hh.trans_eq (by ring)

theorem scale {q B : ℕ} (hq : 2 ≤ q) (hB : 2 ≤ B) :
    8 / Real.sqrt (⌊(q : ℝ)^B⌋₊ : ℝ) ≤ 8 / (q.totient : ℝ) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hf : ⌊(q : ℝ)^B⌋₊ = q^B := by exact_mod_cast (Nat.floor_natCast (q^B))
  have hpow : (q : ℝ)^2 ≤ (q : ℝ)^B := pow_le_pow_right₀ hq1 hB
  have hs : (q : ℝ) ≤ Real.sqrt (⌊(q : ℝ)^B⌋₊ : ℝ) := by
    rw [hf, Nat.cast_pow]
    calc
      (q : ℝ) = Real.sqrt ((q : ℝ)^2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ _ := Real.sqrt_le_sqrt hpow
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (show 0 < q by omega)
  exact div_le_div_of_nonneg_left (by norm_num) hφ
    ((by exact_mod_cast q.totient_le : (q.totient : ℝ) ≤ q).trans hs)

theorem residual_identity (Uc U Qc Q L φ : ℝ) :
    let R := Qc - L / φ
    let M := Uc - U / φ
    let Ec := Uc - Qc
    let E := U - Q
    R - M = (Q - L) / φ - (Ec - E / φ) := by
  dsimp only
  ring

theorem centered_error {Ec E φ : ℝ} (hEc : 0 ≤ Ec) (h : Ec ≤ E) (hφ : 1 ≤ φ) :
    |Ec - E / φ| ≤ E := by
  have hE := hEc.trans h
  have hd : E / φ ≤ E := (div_le_iff₀ (by linarith)).2 (by nlinarith)
  rw [abs_le]
  constructor <;> linarith [div_nonneg hE (show 0 ≤ φ by linarith)]

theorem E_mono {Y t : ℝ} {C D : ℕ → Prop} (h : ∀ n, C n → D n) :
    E Y t C ≤ E Y t D := by
  have hw (i : ℕ × ℕ) : 0 ≤ w t i := by
    unfold w mask
    split <;> positivity
  apply add_le_add
  · apply sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (hw i)
    unfold single
    split
    · rename_i hc
      rw [if_pos ⟨hc.1, h _ hc.2⟩]
    · split
      · rename_i hd
        have hv : (1 : ℝ) ≤ (value i : ℝ) := by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr
            (pow_ne_zero (i.2 + 1) (prime_of_mem (mem_filter.mp hi).1).ne_zero)
        exact Real.log_nonneg hv
      · rfl
  · apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    split_ifs with hh
    · apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw i) (hw j))
      unfold gate
      split
      · rename_i hc
        rw [if_pos ⟨hc.1, h _ hc.2⟩]
      · split <;> norm_num
    · rfl

theorem E_nonneg {Y t : ℝ} (C : ℕ → Prop) : 0 ≤ E Y t C := by
  have h := E_mono (Y := Y) (t := t) (C := fun _ => False) (D := C) (by simp)
  simpa [E, single, gate] using h

theorem scaled_centered_error {q B : ℕ} {t : ℝ} (hq : 2 ≤ q) (hB : 2 ≤ B)
    (ht : (q : ℝ)^B ≤ t) (C : ℕ → Prop) :
    let Y : ℝ := (q : ℝ)^B
    |E Y t C - E Y t (fun _ => True) / q.totient| ≤
      (8 / (q.totient : ℝ)) * (3 * Real.log t + 2 * (Real.log 4 + 3/2)) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hY : (2 : ℝ) ≤ (q : ℝ)^B := hq2.trans (by
    simpa only [pow_one] using pow_le_pow_right₀ (show (1 : ℝ) ≤ q by linarith)
      (show 1 ≤ B by omega))
  have hφ : (1 : ℝ) ≤ q.totient := by
    exact_mod_cast (Nat.totient_pos.mpr (show 0 < q by omega))
  dsimp only
  exact (centered_error (E_nonneg C) (E_mono (by simp)) hφ).trans
    ((deletion_bound hY ht _).trans (mul_le_mul_of_nonneg_right (scale hq hB) (by
      have hl := Real.log_nonneg (show 1 ≤ t from le_trans (by norm_num) (hY.trans ht))
      have h4 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
      linarith)))

def Ubox (Y t : ℝ) (C : ℕ → Prop) : ℝ :=
  (∑ i ∈ box Y t, w t i * single t C i) +
  ∑ i ∈ box Y t, ∑ j ∈ box Y t, w t i * w t j * gate t C i j

def Qbox (Y t : ℝ) (C : ℕ → Prop) : ℝ :=
  (∑ i ∈ box Y t, if i.2 = 0 then w t i * single t C i else 0) +
  ∑ i ∈ box Y t, ∑ j ∈ box Y t,
    if i.2 = 0 ∧ j.2 = 0 then w t i * w t j * gate t C i j else 0

theorem exact_deletion (Y t : ℝ) (C : ℕ → Prop) :
    Ubox Y t C = Qbox Y t C + E Y t C := by
  unfold Ubox Qbox E
  rw [sum_filter]
  have h₁ :
      (∑ i ∈ box Y t, w t i * single t C i) =
        (∑ i ∈ box Y t, if i.2 = 0 then w t i * single t C i else 0) +
        (∑ i ∈ box Y t, if 0 < i.2 then w t i * single t C i else 0) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi : i.2 = 0 <;> simp [hi, show 0 < i.2 ↔ i.2 ≠ 0 by omega]
  have h₂ :
      (∑ i ∈ box Y t, ∑ j ∈ box Y t, w t i * w t j * gate t C i j) =
        (∑ i ∈ box Y t, ∑ j ∈ box Y t,
          if i.2 = 0 ∧ j.2 = 0 then w t i * w t j * gate t C i j else 0) +
        (∑ i ∈ box Y t, ∑ j ∈ box Y t,
          if 0 < i.2 ∨ 0 < j.2 then w t i * w t j * gate t C i j else 0) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    by_cases hi : i.2 = 0 <;> by_cases hj : j.2 = 0 <;>
      simp [hi, hj, show ∀ n : ℕ, 0 < n ↔ n ≠ 0 by omega]
  rw [h₁, h₂]
  ring

theorem indexed_residual (Y t φ : ℝ) (C : ℕ → Prop) :
    (Qbox Y t C - Real.log t ^ 2 / φ) -
        (Ubox Y t C - Ubox Y t (fun _ => True) / φ) =
      (Qbox Y t (fun _ => True) - Real.log t ^ 2) / φ -
        (E Y t C - E Y t (fun _ => True) / φ) := by
  rw [exact_deletion Y t C, exact_deletion Y t (fun _ => True)]
  ring

def a (n : ℕ) : ℝ := Λ n / (n : ℝ)
def roughWindow (Y t : ℝ) := RoughHarmonic.roughPrefix Y t
def first (b : Bool) (n : ℕ) : Prop := b = false ∨ n.Prime
def singleN (t : ℝ) (C : ℕ → Prop) (n : ℕ) : ℝ :=
  if (n : ℝ) ≤ t ∧ C n then Real.log (n : ℝ) else 0
def gateN (t : ℝ) (C : ℕ → Prop) (n m : ℕ) : ℝ :=
  if ((n * m : ℕ) : ℝ) ≤ t ∧ C (n * m) then 1 else 0

theorem prime_iff_first {i : ℕ × ℕ} (hp : i.1.Prime) :
    (value i).Prime ↔ i.2 = 0 := by
  constructor
  · intro h
    by_contra hn
    exact Nat.Prime.not_prime_pow (by omega : 2 ≤ i.2 + 1) h
  · intro h
    simpa [value, h] using hp

theorem transfer {Y t : ℝ} (hY : 0 ≤ Y) (ht : 0 ≤ t) (b : Bool) (F : ℕ → ℝ) :
    (∑ i ∈ box Y t, if b = false ∨ i.2 = 0 then w t i * F (value i) else 0) =
      ∑ n ∈ (roughWindow Y t).filter (first b), a n * F n := by
  let s := (box Y t).filter (fun i => (value i : ℝ) ≤ t ∧ (b = false ∨ i.2 = 0))
  have hinj : Set.InjOn value ↑s := by
    intro i hi j hj h
    have he := (prime_of_mem (mem_filter.mp hi).1).pow_inj
      (prime_of_mem (mem_filter.mp hj).1) h
    exact Prod.ext he.1 he.2
  have himage : s.image value = ((roughWindow Y t).filter (first b)).filter (fun n => Λ n ≠ 0) := by
    ext n
    simp only [s, mem_image, mem_filter, first]
    constructor
    · rintro ⟨i, ⟨hi, hcut, hb⟩, rfl⟩
      have h := (finite_unique hY ht (value i)).mp
        ⟨i, ⟨hi, hcut, rfl⟩, fun j hj => by
          have he := (prime_of_mem hj.1).pow_inj (prime_of_mem hi) hj.2.2
          exact Prod.ext he.1 he.2⟩
      exact ⟨⟨h.1, hb.imp_right (prime_iff_first (prime_of_mem hi)).2⟩, h.2⟩
    · rintro ⟨⟨hn, hb⟩, hΛ⟩
      obtain ⟨i, ⟨hi, hcut, rfl⟩, _⟩ := (finite_unique hY ht n).mpr ⟨hn, hΛ⟩
      exact ⟨i, ⟨hi, hcut, hb.imp_right (prime_iff_first (prime_of_mem hi)).1⟩, rfl⟩
  calc
    _ = ∑ n ∈ s.image value, a n * F n := by
      rw [sum_image hinj, show s = _ from rfl, sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases hc : (value i : ℝ) ≤ t <;> by_cases hb : b = false ∨ i.2 = 0 <;>
        simp [w, mask, a, hc, hb]
    _ = _ := by
      rw [himage, sum_filter]
      apply sum_congr rfl
      intro n _
      by_cases hΛ : Λ n = 0 <;> simp [a, hΛ]

def naturalSum (Y t : ℝ) (C : ℕ → Prop) (b : Bool) : ℝ :=
  (∑ n ∈ (roughWindow Y t).filter (first b), a n * singleN t C n) +
    ∑ n ∈ (roughWindow Y t).filter (first b), ∑ m ∈ (roughWindow Y t).filter (first b),
      a n * a m * gateN t C n m

theorem transfer_total {Y t : ℝ} (hY : 0 ≤ Y) (ht : 0 ≤ t) (C : ℕ → Prop) (b : Bool) :
    (if b then Qbox Y t C else Ubox Y t C) = naturalSum Y t C b := by
  let H (i : ℕ × ℕ) := b = false ∨ i.2 = 0
  have row (n : ℕ) :
      (∑ j ∈ box Y t, if H j then w t j * gateN t C n (value j) else 0) =
        ∑ m ∈ (roughWindow Y t).filter (first b), a m * gateN t C n m :=
    transfer hY ht b _
  have hpair :
      (∑ i ∈ box Y t, ∑ j ∈ box Y t,
        if H i ∧ H j then w t i * w t j * gate t C i j else 0) =
        ∑ n ∈ (roughWindow Y t).filter (first b), ∑ m ∈ (roughWindow Y t).filter (first b),
          a n * a m * gateN t C n m := by
    calc
      _ = ∑ i ∈ box Y t, if H i then
          w t i * (∑ j ∈ box Y t, if H j then w t j * gateN t C (value i) (value j) else 0)
          else 0 := by
        apply sum_congr rfl
        intro i _
        by_cases hi : H i
        · simp only [hi, true_and, if_true, mul_sum]
          apply sum_congr rfl
          intro j _
          by_cases hj : H j <;> simp [hj, gate, gateN]
        · simp [hi]
      _ = _ := by
        simp only [row]
        dsimp only [H]
        rw [transfer hY ht b (fun n => ∑ m ∈ (roughWindow Y t).filter (first b),
          a m * gateN t C n m)]
        apply sum_congr rfl
        intro n _
        rw [mul_sum]
        exact sum_congr rfl fun m _ => (mul_assoc _ _ _).symm
  have hsingle := transfer hY ht b (singleN t C)
  cases b <;> simp only [H, Bool.false_eq_true, Bool.true_eq_false, eq_self,
    false_or, true_or, true_and, if_true, if_false, Qbox, Ubox, naturalSum] at hpair hsingle ⊢ <;>
    exact congrArg₂ (· + ·) hsingle hpair

theorem prime_prefix {Y t : ℝ} (ht : 0 ≤ t) :
    (roughWindow Y t).filter (first true) = SignedMain.primes Y t := by
  ext n
  rw [mem_filter, SignedMain.mem_primes ht]
  simp only [roughWindow, RoughHarmonic.roughPrefix, mem_filter, mem_Icc,
    Nat.le_floor_iff ht, first, Bool.true_eq_false, false_or]
  constructor
  · rintro ⟨⟨⟨_, hn⟩, hr⟩, hp⟩
    exact ⟨hn, hp, hr n hp (dvd_refl _)⟩
  · rintro ⟨hn, hp, hY⟩
    refine ⟨⟨⟨hp.one_lt.le, hn⟩, ?_⟩, hp⟩
    intro p hp' hd
    have he := (Nat.dvd_prime hp).mp hd |>.resolve_left hp'.ne_one
    simpa [he] using hY

theorem Q_bridge {Y t : ℝ} (hY : 0 ≤ Y) (ht : 0 ≤ t) :
    Qbox Y t (fun _ => True) = SignedMain.Q Y t := by
  rw [show Qbox Y t (fun _ => True) = naturalSum Y t (fun _ => True) true from
    transfer_total hY ht _ true]
  unfold naturalSum SignedMain.Q
  rw [prime_prefix ht]
  congr 1
  · apply sum_congr rfl
    intro n hn
    have h := (SignedMain.mem_primes ht).mp hn
    simp [a, SignedMain.a, singleN, h.1, vonMangoldt_apply_prime h.2.1]
  · apply sum_congr rfl
    intro n hn
    rw [sum_filter]
    apply sum_congr rfl
    intro m hm
    have h : ((n * m : ℕ) : ℝ) = (n : ℝ) * (m : ℝ) := Nat.cast_mul _ _
    simp [gateN, h, a, SignedMain.a,
      vonMangoldt_apply_prime ((SignedMain.mem_primes ht).mp hn).2.1,
      vonMangoldt_apply_prime ((SignedMain.mem_primes ht).mp hm).2.1, mul_ite]

def U (Y t : ℝ) (C : ℕ → Prop) : ℝ :=
  ∑ n ∈ roughWindow Y t, ((Λ n * Real.log n + (Λ * Λ) n) / (n : ℝ)) *
    (if C n then 1 else 0)

theorem U_bridge {Y t : ℝ} (hY : 0 ≤ Y) (ht : 0 ≤ t) (C : ℕ → Prop) :
    Ubox Y t C = U Y t C := by
  let s := Ioc 0 ⌊t⌋₊
  have hs : roughWindow Y t = s.filter (CenteredSpecialization.rough Y) := by
    ext n
    simp only [roughWindow, RoughHarmonic.roughPrefix, s,
      CenteredSpecialization.rough, mem_filter, mem_Icc, mem_Ioc]
    exact ⟨fun ⟨⟨hn, hc⟩, hr⟩ => ⟨⟨hn, hc⟩, hn, hr⟩,
      fun ⟨⟨hn, hc⟩, _, hr⟩ => ⟨⟨hn, hc⟩, hr⟩⟩
  rw [show Ubox Y t C = naturalSum Y t C false from transfer_total hY ht C false]
  unfold naturalSum U
  have hf : (roughWindow Y t).filter (first false) = roughWindow Y t := by
    ext n
    simp [first]
  rw [hf]
  rw [show (∑ n ∈ roughWindow Y t, (Λ n * Real.log n + (Λ * Λ) n) / (n : ℝ) *
      (if C n then 1 else 0)) =
      (∑ n ∈ roughWindow Y t, Λ n * Real.log n / (n : ℝ) * (if C n then 1 else 0)) +
      ∑ n ∈ roughWindow Y t, (Λ * Λ) n / (n : ℝ) * (if C n then 1 else 0) by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun n _ => by ring]
  congr 1
  · apply sum_congr rfl
    intro n hn
    have hcut := (Nat.le_floor_iff ht).mp (mem_Icc.mp (mem_filter.mp hn).1).2
    by_cases hC : C n
    · simp [a, singleN, hcut, hC, div_mul_eq_mul_div]
    · simp [singleN, hC]
  · let F (p : ℕ × ℕ) : ℝ :=
      if CenteredSpecialization.rough Y p.1 ∧ CenteredSpecialization.rough Y p.2 ∧
        C (p.1 * p.2) then a p.1 * a p.2 else 0
    calc
      _ = ∑ p ∈ (s ×ˢ s).filter (fun p => p.1 * p.2 ≤ ⌊t⌋₊), F p := by
        rw [sum_filter, sum_product, hs, sum_filter]
        apply sum_congr rfl
        intro n _
        by_cases hn : CenteredSpecialization.rough Y n
        · rw [if_pos hn]
          rw [sum_filter]
          apply sum_congr rfl
          intro m _
          change (if CenteredSpecialization.rough Y m then a n * a m * gateN t C n m else 0) =
            (if n * m ≤ ⌊t⌋₊ then F (n, m) else 0)
          simp only [Nat.le_floor_iff ht]
          by_cases hm : CenteredSpecialization.rough Y m
          · by_cases hC : C (n * m)
            · simp [gateN, F, hn, hm, hC, mul_ite]
            · simp [gateN, F, hm, hC]
          · simp [F, hm]
        · simp [F, hn]
      _ = _ := by
        rw [show s = _ from rfl, ← SignedProduct.finiteReindex, hs, sum_filter]
        apply sum_congr rfl
        intro n _
        rw [ArithmeticFunction.mul_apply, div_eq_mul_inv, sum_mul, sum_mul]
        by_cases hn : CenteredSpecialization.rough Y n
        · rw [if_pos hn]
          apply sum_congr rfl
          intro p hp
          have he := (Nat.mem_divisorsAntidiagonal.mp hp).1
          have hne := Nat.ne_zero_of_mem_divisorsAntidiagonal hp
          have hr := (CenteredSpecialization.rough_mul Y p.1 p.2
            (Nat.pos_of_ne_zero hne.1) (Nat.pos_of_ne_zero hne.2)).mp (he.symm ▸ hn)
          by_cases hC : C n
          · simp [F, hr.1, hr.2, he, hC, a]
            rw [← he, Nat.cast_mul]
            ring
          · simp [F, hr.1, hr.2, he, hC]
        · rw [if_neg hn]
          apply sum_eq_zero
          intro p hp
          have he := (Nat.mem_divisorsAntidiagonal.mp hp).1
          have hne := Nat.ne_zero_of_mem_divisorsAntidiagonal hp
          have hnot : ¬(CenteredSpecialization.rough Y p.1 ∧
              CenteredSpecialization.rough Y p.2) := fun h => hn (he ▸
            (CenteredSpecialization.rough_mul Y p.1 p.2
              (Nat.pos_of_ne_zero hne.1) (Nat.pos_of_ne_zero hne.2)).mpr h)
          exact if_neg (fun h => hnot ⟨h.1, h.2.1⟩)

def classHit {q : ℕ} {Y : ℝ} (hq : 0 < q) (hqY : (q : ℝ) ≤ Y) (c : (ZMod q)ˣ) (n : ℕ) :
    Prop := CenteredSpecialization.cls hq hqY n = c

def M {q : ℕ} {Y : ℝ} (hq : 0 < q) (hqY : (q : ℝ) ≤ Y) (t : ℝ) (c : (ZMod q)ˣ) : ℝ :=
  ∑ n ∈ roughWindow Y t, (Λ n * Real.log n + (Λ * Λ) n) / (n : ℝ) *
    SignedProduct.center (q.totient : ℝ) c (CenteredSpecialization.cls hq hqY n)

theorem M_eq {q : ℕ} {Y : ℝ} (hq : 0 < q) (hqY : (q : ℝ) ≤ Y) (t : ℝ) (c : (ZMod q)ˣ) :
    M hq hqY t c = U Y t (classHit hq hqY c) - U Y t (fun _ => True) / q.totient := by
  unfold M U
  rw [div_eq_mul_inv, sum_mul, ← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  simp only [SignedProduct.center, classHit, if_true, mul_one, one_div]
  by_cases h : CenteredSpecialization.cls hq hqY n = c <;> simp [h, mul_sub]

theorem concrete_residual {q : ℕ} {Y t : ℝ} (ht : 0 ≤ t) (hq : 0 < q)
    (hqY : (q : ℝ) ≤ Y) (c : (ZMod q)ˣ) :
    let C := classHit hq hqY c
    (Qbox Y t C - Real.log t ^ 2 / q.totient) - M hq hqY t c =
      (SignedMain.Q Y t - Real.log t ^ 2) / q.totient -
        (E Y t C - E Y t (fun _ => True) / q.totient) := by
  have hY : 0 ≤ Y := (Nat.cast_nonneg q).trans hqY
  dsimp only
  rw [M_eq, ← U_bridge hY ht, ← U_bridge hY ht, ← Q_bridge hY ht]
  exact indexed_residual Y t _ _

private theorem B_two {B : ℕ} (hB : WeightedDensity.B₀ ≤ B) : 2 ≤ B := by
  have hb : (12 : ℝ) ≤ B :=
    (le_max_left _ _).trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr hB))
  exact_mod_cast (show (2 : ℝ) ≤ B by linarith)

private theorem q_le_cut {q B : ℕ} (hq : 2 ≤ q) (hB : WeightedDensity.B₀ ≤ B) :
    (q : ℝ) ≤ (q : ℝ)^B := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  simpa only [pow_one] using pow_le_pow_right₀ hq1 (show 1 ≤ B from le_trans (by decide) (B_two hB))

theorem combined {q B : ℕ} {t : ℝ} (hq : 2 ≤ q) (hB : WeightedDensity.B₀ ≤ B)
    (ht : (q : ℝ)^B ≤ t) (c : (ZMod q)ˣ) (hqY : (q : ℝ) ≤ (q : ℝ)^B) :
    let Y : ℝ := (q : ℝ)^B
    let C := classHit (show 0 < q by omega) hqY c
    |Qbox Y t C - Real.log t ^ 2 / q.totient| ≤
      (CenteredBound.A * CenteredBound.D + SignedMain.C) * Real.log Y * Real.log t / q.totient +
      (8 / (q.totient : ℝ)) * (3 * Real.log t + 2 * (Real.log 4 + 3/2)) := by
  dsimp only
  let Y := (q : ℝ)^B
  have hY : 2 ≤ Y := (WeightedDensity.uniformPremises hB hq).1
  have ht0 : 0 ≤ t := by linarith
  have hq0 : 0 < q := by omega
  let C := classHit hq0 hqY c
  have hm : |M hq0 hqY t c| ≤
      CenteredBound.A * CenteredBound.D * Real.log Y * Real.log t / q.totient :=
    CenteredBound.centeredMangoldtBound hB hq ht c
  have he := scaled_centered_error hq (B_two hB) ht C
  dsimp only at he
  have hi := concrete_residual ht0 hq0 hqY c
  dsimp only at hi
  have hqmain := SignedMain.main_bound hY ht
  let R := Qbox Y t C - Real.log t ^ 2 / q.totient
  change |R| ≤ _
  have hsplit : R = M hq0 hqY t c +
      ((SignedMain.Q Y t - Real.log t ^ 2) / q.totient -
        (E Y t C - E Y t (fun _ => True) / q.totient)) := by
    dsimp only [R, C]
    linarith only [hi]
  rw [hsplit]
  have hsub (x y : ℝ) : |x - y| ≤ |x| + |y| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)
  have hmain : |(SignedMain.Q Y t - Real.log t ^ 2) / (q.totient : ℝ)| ≤
      SignedMain.C * Real.log Y * Real.log t / q.totient := by
    rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (q.totient : ℝ) from Nat.cast_nonneg _)]
    exact div_le_div_of_nonneg_right hqmain (Nat.cast_nonneg _)
  exact ((abs_add_le _ _).trans
    (add_le_add hm ((hsub _ _).trans (add_le_add hmain he)))).trans_eq (by ring)

theorem uniform_residual {q B : ℕ} {t : ℝ} (hq : 2 ≤ q) (hB : WeightedDensity.B₀ ≤ B)
    (ht : (q : ℝ)^B ≤ t) (c : (ZMod q)ˣ) :
    let Y : ℝ := (q : ℝ)^B
    let C := classHit (show 0 < q by omega) (q_le_cut hq hB) c
    |Qbox Y t C - Real.log t ^ 2 / q.totient| ≤
      (CenteredBound.A * CenteredBound.D + SignedMain.C) * Real.log Y * Real.log t / q.totient +
      (8 / (q.totient : ℝ)) * (3 * Real.log t + 2 * (Real.log 4 + 3/2)) :=
  combined hq hB ht c (q_le_cut hq hB)


end
end LaneAA.CenteredResidual


open scoped BigOperators
open Finset MeasureTheory

namespace LaneAA.CubicEndpoint

noncomputable def prefixSum (c : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ n ∈ Icc 0 ⌊t⌋₊, c n

theorem weighted (c : ℕ → ℝ) {Y X : ℝ} (hY : 0 < Y) (hYX : Y ≤ X)
    (hzero : prefixSum c Y = 0) :
    ∑ n ∈ Ioc ⌊Y⌋₊ ⌊X⌋₊, Real.log (n : ℝ) * c n =
      Real.log X * prefixSum c X - ∫ t in Y..X, prefixSum c t / t := by
  have hc : ContinuousOn (fun t : ℝ => 1 / t) (Set.Icc Y X) :=
    continuousOn_const.div continuousOn_id fun t ht => ne_of_gt (hY.trans_le ht.1)
  have hd : ∀ t ∈ Set.Icc Y X, deriv Real.log t = 1 / t :=
    fun t ht => by rw [Real.deriv_log, one_div]
  have hi : IntegrableOn (deriv Real.log) (Set.Icc Y X) :=
    hc.integrableOn_Icc.congr_fun (fun t ht => (hd t ht).symm) measurableSet_Icc
  have h := sum_mul_eq_sub_sub_integral_mul c hY.le hYX
    (fun t ht => Real.differentiableAt_log (ne_of_gt (hY.trans_le ht.1))) hi
  change _ = Real.log X * prefixSum c X - Real.log Y * prefixSum c Y -
    (∫ t in Set.Ioc Y X, deriv Real.log t * prefixSum c t) at h
  rw [hzero, mul_zero, sub_zero, ← intervalIntegral.integral_of_le hYX] at h
  rw [h]
  congr 1
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le hYX]
  intro t ht
  change deriv Real.log t * prefixSum c t = prefixSum c t / t
  rw [hd t ht]
  ring

theorem integral_split (c : ℕ → ℝ) (φ : ℝ) {Y X : ℝ}
    (hy : 0 < Y) (hYX : Y ≤ X) :
    IntervalIntegrable (fun t => (prefixSum c t - Real.log t ^ 2 / φ) / t) volume Y X ∧
    (∫ t in Y..X, prefixSum c t / t) =
      (∫ t in Y..X, (prefixSum c t - Real.log t ^ 2 / φ) / t) +
      (∫ t in Y..X, (Real.log t ^ 2 / φ) / t) := by
  have hc : ContinuousOn (fun t : ℝ => 1 / t) (Set.Icc Y X) :=
    continuousOn_const.div continuousOn_id fun t ht => ne_of_gt (hy.trans_le ht.1)
  have hq : IntervalIntegrable (fun t => prefixSum c t / t) volume Y X := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hYX).mpr
    refine (integrableOn_mul_sum_Icc c (m := 0) hy.le hc.integrableOn_Icc).congr_fun
      (fun t _ => ?_) measurableSet_Icc
    change (1 / t) * prefixSum c t = prefixSum c t / t
    ring
  have hm : IntervalIntegrable (fun t => (Real.log t ^ 2 / φ) / t) volume Y X := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hYX).mpr
    exact (((continuousOn_id.log fun t ht => ne_of_gt (hy.trans_le ht.1)).pow 2).div_const φ
      |>.div continuousOn_id fun t ht => ne_of_gt (hy.trans_le ht.1)).integrableOn_Icc
  simp only [sub_div]
  refine ⟨hq.sub hm, ?_⟩
  rw [intervalIntegral.integral_sub hq hm, sub_add_cancel]

theorem split {ι : Type*} (s : Finset ι) (a Q R M : ι → ℝ)
    (S P T Qx Rx Mx IQ IR IM x : ℝ)
    (hshift : 2 * ∑ i ∈ s, a i * Q i = P + 2 * T)
    (habel : S + P = x * Qx - IQ)
    (hq : ∀ i ∈ s, Q i = R i + M i)
    (hx : Qx = Rx + Mx) (hi : IQ = IR + IM) :
    2 * T - S =
      (2 * ∑ i ∈ s, a i * R i) - x * Rx + IR +
      ((2 * ∑ i ∈ s, a i * M i) - x * Mx + IM) := by
  have hs : (∑ i ∈ s, a i * Q i) =
      (∑ i ∈ s, a i * R i) + ∑ i ∈ s, a i * M i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i hi' => by rw [hq i hi', mul_add]
  rw [hs] at hshift
  rw [hx, hi, mul_add] at habel
  linarith

theorem residual_le {ι : Type*} (s : Finset ι) (a r : ι → ℝ)
    (R : ℝ → ℝ) {Y Z A B : ℝ}
    (hY : 1 ≤ Y) (hYX : Y ≤ Z ^ 3) (hA : 0 ≤ A)
    (ha : ∀ i ∈ s, 0 ≤ a i)
    (hr : ∀ i ∈ s, r i ≤ A * Real.log (Z ^ 3) + B)
    (hR : ∀ t ∈ Set.Icc Y (Z ^ 3), |R t| ≤ A * Real.log t + B)
    (hi : IntervalIntegrable (fun t => R t / t) volume Y (Z ^ 3)) :
    2 * (∑ i ∈ s, a i * r i) - Real.log (Z ^ 3) * R (Z ^ 3) +
      (∫ t in Y..Z ^ 3, R t / t) ≤
      (A * Real.log (Z ^ 3) + B) *
        (2 * (∑ i ∈ s, a i) + Real.log (Z ^ 3) + Real.log (Z ^ 3 / Y)) := by
  let X := Z ^ 3
  let K := A * Real.log X + B
  have hy : 0 < Y := zero_lt_one.trans_le hY
  have hx : 0 < X := hy.trans_le hYX
  have hl : 0 ≤ Real.log X := Real.log_nonneg (hY.trans hYX)
  have hsum : (∑ i ∈ s, a i * r i) ≤ (∑ i ∈ s, a i) * K := by
    rw [sum_mul]
    exact sum_le_sum fun i his => mul_le_mul_of_nonneg_left (hr i his) (ha i his)
  have hend : -(Real.log X * R X) ≤ Real.log X * K := by
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left
      ((neg_le_abs (R X)).trans (hR X ⟨hYX, le_rfl⟩)) hl
  have hcont : ContinuousOn (fun t : ℝ => K * (1 / t)) (Set.uIcc Y X) := by
    rw [Set.uIcc_of_le hYX]
    exact continuousOn_const.mul
      (continuousOn_const.div continuousOn_id fun t ht => ne_of_gt (hy.trans_le ht.1))
  have hint : (∫ t in Y..X, R t / t) ≤ K * Real.log (X / Y) := by
    rw [← integral_one_div_of_pos hy hx, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hYX hi hcont.intervalIntegrable
    intro t ht
    have htpos := hy.trans_le ht.1
    have hRt : R t ≤ K := (le_abs_self _).trans ((hR t ht).trans
      (add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_log htpos ht.2) hA) le_rfl))
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right hRt htpos.le
  change 2 * (∑ i ∈ s, a i * r i) - Real.log X * R X +
      (∫ t in Y..X, R t / t) ≤ _
  calc
    _ ≤ 2 * ((∑ i ∈ s, a i) * K) + Real.log X * K + K * Real.log (X / Y) := by
      linarith only [hsum, hend, hint]
    _ = _ := by change _ = K * _; ring

end LaneAA.CubicEndpoint


open Finset MeasureTheory
open scoped BigOperators

namespace LaneAA.CubicRegroup

noncomputable section
open Classical in
def primes (Y t : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊t⌋₊).filter (fun p => Y < (p : ℝ))

theorem mem_primes {Y t : ℝ} (ht : 0 ≤ t) {p : ℕ} :
    p ∈ primes Y t ↔ p.Prime ∧ Y < (p : ℝ) ∧ (p : ℝ) ≤ t := by
  rw [primes, mem_filter, Nat.mem_primesLE, Nat.le_floor_iff ht]
  tauto

def a (p : ℕ) : ℝ := Real.log p / p

open Classical in
def Q {q : ℕ} (Y t : ℝ) (c : ZMod q) : ℝ :=
  (∑ r ∈ primes Y t, if (r : ZMod q) = c then a r * Real.log r else 0) +
  ∑ r ∈ primes Y t, ∑ s ∈ primes Y t,
    if (r : ℝ) * s ≤ t ∧ (r : ZMod q) * s = c then a r * a s else 0

open Classical in
def pairTerm (q : ℕ) (res : (ZMod q)ˣ) (X : ℝ) (p r : ℕ) : ℝ :=
  if (p : ℝ) * r ≤ X ∧ (p : ZMod q) * r = (res : ZMod q) then a p * a r * Real.log r else 0

open Classical in
def tripleTerm (q : ℕ) (res : (ZMod q)ˣ) (X : ℝ) (p r s : ℕ) : ℝ :=
  if (p : ℝ) * r * s ≤ X ∧ (p : ZMod q) * r * s = (res : ZMod q) then a p * a r * a s else 0

open Classical in
def P₁ (q : ℕ) (res : (ZMod q)ˣ) (Y X : ℝ) : ℝ :=
  ∑ p ∈ primes Y X, ∑ r ∈ primes Y X,
    if (p : ℝ) * r ≤ X ∧ (p : ZMod q) * r = (res : ZMod q) then
      a p * a r * Real.log ((p : ℝ) * r) else 0

def T₁ (q : ℕ) (res : (ZMod q)ˣ) (Y X : ℝ) : ℝ :=
  ∑ p ∈ primes Y X, ∑ r ∈ primes Y X, ∑ s ∈ primes Y X, tripleTerm q res X p r s

private theorem extend {Y t X : ℝ} (ht : 0 ≤ t) (htX : t ≤ X) (f : ℕ → ℝ)
    (hz : ∀ p ∈ primes Y X, t < (p : ℝ) → f p = 0) :
    ∑ p ∈ primes Y t, f p = ∑ p ∈ primes Y X, f p := by
  apply sum_subset
  · intro p hp
    obtain ⟨h, hy, hp⟩ := (mem_primes ht).mp hp
    exact (mem_primes (ht.trans htX)).mpr ⟨h, hy, hp.trans htX⟩
  · intro p hp hn
    obtain ⟨h, hy, _⟩ := (mem_primes (ht.trans htX)).mp hp
    exact hz p hp (lt_of_not_ge fun hp' => hn ((mem_primes ht).mpr ⟨h, hy, hp'⟩))


private theorem inv_iff {q : ℕ} {p v : ZMod q} (h : IsUnit p) (res : (ZMod q)ˣ) :
    v = p⁻¹ * (res : ZMod q) ↔ p * v = (res : ZMod q) := by
  constructor
  · rintro rfl
    rw [← mul_assoc, ZMod.mul_inv_of_unit p h, one_mul]
  · intro hv
    rw [← hv, ← mul_assoc, mul_comm p⁻¹, ZMod.mul_inv_of_unit p h, one_mul]
private theorem shifted {q p : ℕ} (res : (ZMod q)ˣ) {Y X : ℝ} (hX : 0 ≤ X) (hq0 : 0 < q) (hqY : (q : ℝ) ≤ Y)
    (hp : p ∈ primes Y X) :
    a p * Q Y (X / p) ((p : ZMod q)⁻¹ * (res : ZMod q)) =
      (∑ r ∈ primes Y X, pairTerm q res X p r) +
      ∑ r ∈ primes Y X, ∑ s ∈ primes Y X, tripleTerm q res X p r s := by
  classical
  obtain ⟨hprime, hYp, _⟩ := (mem_primes hX).mp hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hprime.one_lt.le
  have hq : q < p := by exact_mod_cast hqY.trans_lt hYp
  have hu : IsUnit (p : ZMod q) := ZMod.isUnit_prime_of_not_dvd hprime fun hd => by
    exact (Nat.not_le_of_gt hq) (Nat.le_of_dvd hq0 hd)
  have ht : 0 ≤ X / (p : ℝ) := div_nonneg hX hp0.le
  have htX : X / (p : ℝ) ≤ X := div_le_self hX hp1
  have one {r : ℕ} (hr : r ∈ primes Y X) : (1 : ℝ) ≤ r := by
    exact_mod_cast ((mem_primes hX).mp hr).1.one_lt.le
  unfold Q
  rw [mul_add, mul_sum, mul_sum]
  congr 1
  · calc
      _ = ∑ r ∈ primes Y (X / p), pairTerm q res X p r := by
        apply sum_congr rfl
        intro r hr
        have hc : (p : ℝ) * r ≤ X :=
          mul_comm (r : ℝ) p ▸ (le_div_iff₀ hp0).mp ((mem_primes ht).mp hr).2.2
        simp only [pairTerm, inv_iff hu res, and_iff_right hc]
        split <;> ring
      _ = _ := extend ht htX _ fun r _ hr => by
        have hh := (div_lt_iff₀ hp0).mp hr
        simp [pairTerm, not_le.mpr (by rwa [mul_comm] : X < (p : ℝ) * r)]
  · calc
      _ = ∑ r ∈ primes Y (X / p), ∑ s ∈ primes Y (X / p), tripleTerm q res X p r s := by
        apply sum_congr rfl
        intro r _
        rw [mul_sum]
        apply sum_congr rfl
        intro s _
        have hc : (r : ℝ) * s ≤ X / p ↔ (p : ℝ) * r * s ≤ X := by
          rw [le_div_iff₀ hp0]
          ring_nf
        simp only [tripleTerm, inv_iff hu res, ← mul_assoc (p : ZMod q), hc]
        split <;> ring
      _ = ∑ r ∈ primes Y (X / p), ∑ s ∈ primes Y X, tripleTerm q res X p r s := by
        apply sum_congr rfl
        intro r hr
        have hr' : r ∈ primes Y X := by
          obtain ⟨hp', hy', hc⟩ := (mem_primes ht).mp hr
          exact (mem_primes hX).mpr ⟨hp', hy', hc.trans htX⟩
        apply extend ht htX
        intro s _ hs
        have h := (div_lt_iff₀ hp0).mp hs
        have hle := le_mul_of_one_le_left hp0.le (one hr')
        have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
        have h' : X < (p : ℝ) * r * s := by
          calc
            X < (s : ℝ) * p := h
            _ ≤ (s : ℝ) * (r * (p : ℝ)) := mul_le_mul_of_nonneg_left hle hs0
            _ = _ := by ring
        simp [tripleTerm, not_le.mpr h']
      _ = _ := by
        apply extend ht htX
        intro r _ hr
        apply sum_eq_zero
        intro s hs
        have h := (div_lt_iff₀ hp0).mp hr
        have hh : X < (p : ℝ) * r := by rwa [mul_comm]
        have h' := hh.trans_le (le_mul_of_one_le_right (by positivity) (one hs))
        simp [tripleTerm, not_le.mpr h']

theorem regroup {q : ℕ} (res : (ZMod q)ˣ) {Y X : ℝ} (hq : 2 ≤ q) (hqY : (q : ℝ) ≤ Y) (hYX : Y ≤ X) :
    2 * (∑ p ∈ primes Y (X / Y), a p * Q Y (X / p) ((p : ZMod q)⁻¹ * (res : ZMod q))) =
      P₁ q res Y X + 2 * T₁ q res Y X := by
  classical
  have hy : 1 ≤ Y := le_trans (by exact_mod_cast (show 1 ≤ q by omega)) hqY
  have hy0 : 0 < Y := by linarith
  have hx : 0 ≤ X := by linarith
  have ht : 0 ≤ X / Y := div_nonneg hx hy0.le
  have htX : X / Y ≤ X := div_le_self hx hy
  let s := primes Y X
  have hs : (∑ p ∈ primes Y (X / Y), a p * Q Y (X / p) ((p : ZMod q)⁻¹ * (res : ZMod q))) =
      (∑ p ∈ s, ∑ r ∈ s, pairTerm q res X p r) + T₁ q res Y X := by
    change _ = (∑ p ∈ s, ∑ r ∈ s, pairTerm q res X p r) +
      ∑ p ∈ s, ∑ r ∈ s, ∑ j ∈ s, tripleTerm q res X p r j
    rw [← sum_add_distrib]
    calc
      _ = ∑ p ∈ primes Y (X / Y), ((∑ r ∈ s, pairTerm q res X p r) +
          ∑ r ∈ s, ∑ j ∈ s, tripleTerm q res X p r j) := by
        apply sum_congr rfl
        intro p hp
        obtain ⟨h, hy', hp'⟩ := (mem_primes ht).mp hp
        exact shifted res hx (by omega) hqY ((mem_primes hx).mpr ⟨h, hy', hp'.trans htX⟩)
      _ = _ := by
        apply extend ht htX
        intro p hp hcut
        have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
        have hbase := (div_lt_iff₀ hy0).mp hcut
        have noPair : ∀ r ∈ s, X < (p : ℝ) * r := by
          intro r hr
          exact hbase.trans_le (mul_le_mul_of_nonneg_left ((mem_primes hx).mp hr).2.1.le hp0)
        have hpair : (∑ r ∈ s, pairTerm q res X p r) = 0 :=
          sum_eq_zero fun r hr => by simp [pairTerm, not_le.mpr (noPair r hr)]
        have htriple : (∑ r ∈ s, ∑ j ∈ s, tripleTerm q res X p r j) = 0 := by
          apply sum_eq_zero
          intro r hr
          apply sum_eq_zero
          intro j hj
          have hj1 : (1 : ℝ) ≤ j := hy.trans ((mem_primes hx).mp hj).2.1.le
          have h := (noPair r hr).trans_le (le_mul_of_one_le_right (by positivity) hj1)
          simp [tripleTerm, not_le.mpr h]
        rw [hpair, htriple, add_zero]
  have hswap : (∑ p ∈ s, ∑ r ∈ s, pairTerm q res X p r) =
      ∑ p ∈ s, ∑ r ∈ s, pairTerm q res X r p := sum_comm
  have hpair : P₁ q res Y X = (∑ p ∈ s, ∑ r ∈ s, pairTerm q res X p r) +
      ∑ p ∈ s, ∑ r ∈ s, pairTerm q res X r p := by
    unfold P₁
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro r hr
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast ((mem_primes hx).mp hp).1.ne_zero
    have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast ((mem_primes hx).mp hr).1.ne_zero
    unfold pairTerm
    simp only [mul_comm (r : ℝ) p, mul_comm (r : ZMod q) p, Real.log_mul hp0 hr0]
    split <;> ring
  rw [hs, hpair, ← hswap]
  ring


open Classical in
def S₁ (q : ℕ) (res : (ZMod q)ˣ) (Y X : ℝ) : ℝ :=
  ∑ p ∈ primes Y X, if (p : ZMod q) = (res : ZMod q) then a p * Real.log p ^ 2 else 0

def R {q : ℕ} (Y φ t : ℝ) (c : ZMod q) : ℝ :=
  Q Y t c - Real.log t ^ 2 / φ

def mass (Y t : ℝ) : ℝ := ∑ p ∈ primes Y t, a p

def H (Y X φ : ℝ) : ℝ :=
  (2 * (∑ p ∈ primes Y (X / Y), a p * Real.log (X / p) ^ 2) -
    Real.log X ^ 3 + ∫ t in Y..X, Real.log t ^ 2 / t) / φ

def K (C Y X φ : ℝ) : ℝ :=
  ((|C| * Real.log Y + 24) * Real.log X + 16 * (Real.log 4 + 3/2)) / φ

theorem signed_endpoint {q : ℕ} (res : (ZMod q)ˣ) {C Y Z φ : ℝ} (hq : 2 ≤ q) (hqY : (q : ℝ) ≤ Y)
    (hYX : Y ≤ Z ^ 3)
    (habel : S₁ q res Y (Z ^ 3) + P₁ q res Y (Z ^ 3) =
      Real.log (Z ^ 3) * Q Y (Z ^ 3) (res : ZMod q) -
        ∫ t in Y..Z ^ 3, Q Y t (res : ZMod q) / t)
    (hint : (∫ t in Y..Z ^ 3, Q Y t (res : ZMod q) / t) =
      (∫ t in Y..Z ^ 3, R Y φ t (res : ZMod q) / t) +
        (∫ t in Y..Z ^ 3, Real.log t ^ 2 / t) / φ)
    (hres :
      2 * (∑ p ∈ primes Y (Z ^ 3 / Y),
        a p * R Y φ (Z ^ 3 / p) ((p : ZMod q)⁻¹ * (res : ZMod q))) -
        Real.log (Z ^ 3) * R Y φ (Z ^ 3) (res : ZMod q) +
        (∫ t in Y..Z ^ 3, R Y φ t (res : ZMod q) / t) ≤
      K C Y (Z ^ 3) φ * (2 * mass Y (Z ^ 3 / Y) + Real.log (Z ^ 3) +
        Real.log (Z ^ 3 / Y)))
    (hnum : H Y (Z ^ 3) φ + K C Y (Z ^ 3) φ *
        (2 * mass Y (Z ^ 3 / Y) + Real.log (Z ^ 3) + Real.log (Z ^ 3 / Y)) ≤
      (mass Y Z / Real.log Z) ^ 3 * (Real.log Z) ^ 3 / (8 * φ)) :
    2 * T₁ q res Y (Z ^ 3) - S₁ q res Y (Z ^ 3) ≤
      (mass Y Z / Real.log Z) ^ 3 * (Real.log Z) ^ 3 / (8 * φ) := by
  let X := Z ^ 3
  have hs := regroup (X := X) res hq hqY hYX
  have hsum :
      (∑ p ∈ primes Y (X / Y), a p * Q Y (X / p) ((p : ZMod q)⁻¹ * (res : ZMod q))) =
        (∑ p ∈ primes Y (X / Y), a p * R Y φ (X / p) ((p : ZMod q)⁻¹ * (res : ZMod q))) +
        (∑ p ∈ primes Y (X / Y), a p * Real.log (X / p) ^ 2) / φ := by
    rw [sum_div, ← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    unfold R
    ring
  rw [hsum] at hs
  rw [hint] at habel
  have hQ : Q Y X (res : ZMod q) = R Y φ X (res : ZMod q) + Real.log X ^ 2 / φ := by
    unfold R
    ring
  change S₁ q res Y X + P₁ q res Y X = _ at habel
  change _ = Real.log X * Q Y X (res : ZMod q) - _ at habel
  rw [hQ, mul_add] at habel
  have hmain : H Y X φ =
      2 * ((∑ p ∈ primes Y (X / Y), a p * Real.log (X / p) ^ 2) / φ) -
      Real.log X * (Real.log X ^ 2 / φ) +
      (∫ t in Y..X, Real.log t ^ 2 / t) / φ := by
    unfold H
    ring
  change H Y X φ + _ ≤ _ at hnum
  rw [hmain] at hnum
  change 2 * T₁ q res Y X - S₁ q res Y X ≤ _
  change 2 * (∑ p ∈ primes Y (X / Y), a p * R Y φ (X / p) ((p : ZMod q)⁻¹ * (res : ZMod q))) -
        Real.log X * R Y φ X (res : ZMod q) +
        (∫ t in Y..X, R Y φ t (res : ZMod q) / t) ≤ _ at hres
  linarith only [hs, habel, hres, hnum]

end
end LaneAA.CubicRegroup

namespace LaneAA.CubicAtoms

open Finset MeasureTheory CubicRegroup
open scoped BigOperators

noncomputable section
open Classical

def atoms {q : ℕ} (Y X : ℝ) (c : ZMod q) (n : ℕ) : ℝ :=
  (∑ p ∈ primes Y X, if p = n ∧ (p : ZMod q) = c then a p * Real.log p else 0) +
  ∑ p ∈ primes Y X, ∑ r ∈ primes Y X,
    if p * r = n ∧ (p : ZMod q) * r = c then a p * a r else 0

private theorem bucket (s : Finset ℕ) (k : ℕ) (b : Prop) [Decidable b]
    (w : ℝ) (g : ℕ → ℝ) :
    (∑ n ∈ s, g n * (if k = n ∧ b then w else 0)) =
      if k ∈ s ∧ b then g k * w else 0 := by
  by_cases hb : b
  · simp only [hb, and_true, mul_ite, mul_zero, eq_comm (a := k)]
    simp
  · simp [hb]

private theorem window {q : ℕ} (Y X : ℝ) (c : ZMod q) (s : Finset ℕ) (g : ℕ → ℝ) :
    (∑ n ∈ s, g n * atoms Y X c n) =
      (∑ p ∈ primes Y X, if p ∈ s ∧ (p : ZMod q) = c then g p * (a p * Real.log p) else 0) +
      ∑ p ∈ primes Y X, ∑ r ∈ primes Y X,
        if p * r ∈ s ∧ (p : ZMod q) * r = c then g (p * r) * (a p * a r) else 0 := by
  simp only [atoms, mul_add, mul_sum, sum_add_distrib]
  congr 1
  · rw [sum_comm]
    exact sum_congr rfl fun p _ => bucket s p ((p : ZMod q) = c) _ g
  · rw [sum_comm]
    apply sum_congr rfl
    intro p _
    rw [sum_comm]
    exact sum_congr rfl fun r _ => bucket s (p * r) ((p : ZMod q) * r = c) _ g

private theorem extend {Y t X : ℝ} (ht : 0 ≤ t) (htX : t ≤ X) (f : ℕ → ℝ)
    (hz : ∀ p ∈ primes Y X, t < (p : ℝ) → f p = 0) :
    ∑ p ∈ primes Y t, f p = ∑ p ∈ primes Y X, f p := by
  apply sum_subset
  · intro p hp
    obtain ⟨h, hy, hp⟩ := (mem_primes ht).mp hp
    exact (mem_primes (ht.trans htX)).mpr ⟨h, hy, hp.trans htX⟩
  · intro p hp hn
    obtain ⟨h, hy, _⟩ := (mem_primes (ht.trans htX)).mp hp
    exact hz p hp (lt_of_not_ge fun hp' => hn ((mem_primes ht).mpr ⟨h, hy, hp'⟩))

theorem prefix_eq {q : ℕ} {Y X t : ℝ} (ht : 0 ≤ t) (htX : t ≤ X) (c : ZMod q) :
    CubicEndpoint.prefixSum (atoms Y X c) t = Q Y t c := by
  unfold CubicEndpoint.prefixSum
  rw [show (∑ n ∈ Icc 0 ⌊t⌋₊, atoms Y X c n) =
    ∑ n ∈ Icc 0 ⌊t⌋₊, (fun _ : ℕ => (1 : ℝ)) n * atoms Y X c n by simp]
  rw [window]
  simp only [mem_Icc, Nat.zero_le, true_and, Nat.le_floor_iff ht, Nat.cast_mul, one_mul]
  have one {u : ℝ} (hu : 0 ≤ u) {p : ℕ} (hp : p ∈ primes Y u) : (1 : ℝ) ≤ p := by
    exact_mod_cast ((mem_primes hu).mp hp).1.one_lt.le
  unfold Q
  congr 1
  · symm
    trans ∑ p ∈ primes Y t, if (p : ℝ) ≤ t ∧ (p : ZMod q) = c then a p * Real.log p else 0
    · exact sum_congr rfl fun p hp => by simp [((mem_primes ht).mp hp).2.2]
    · exact extend ht htX _ fun p _ hp => by simp [not_le.mpr hp]
  · symm
    trans ∑ p ∈ primes Y t, ∑ r ∈ primes Y X,
      if (p : ℝ) * r ≤ t ∧ (p : ZMod q) * r = c then a p * a r else 0
    · apply sum_congr rfl
      intro p hp
      apply extend ht htX
      intro r _ hr
      have h := hr.trans_le (le_mul_of_one_le_left (Nat.cast_nonneg r) (one ht hp))
      simp [not_le.mpr h]
    · apply extend ht htX
      intro p _ hp
      apply sum_eq_zero
      intro r hr
      have h := hp.trans_le (le_mul_of_one_le_right (Nat.cast_nonneg p) (one (ht.trans htX) hr))
      simp [not_le.mpr h]

theorem prefix_zero {q : ℕ} {Y X : ℝ} (hY : 0 ≤ Y) (hYX : Y ≤ X) (c : ZMod q) :
    CubicEndpoint.prefixSum (atoms Y X c) Y = 0 := by
  rw [prefix_eq hY hYX]
  have hempty : primes Y Y = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp => by
    obtain ⟨_, h₁, h₂⟩ := (mem_primes hY).mp hp
    exact (not_lt_of_ge h₂) h₁
  simp [Q, hempty]

theorem weighted_sum (q : ℕ) (res : (ZMod q)ˣ) {Y X : ℝ} (hY : 0 ≤ Y) (hYX : Y ≤ X) :
    (∑ n ∈ Ioc ⌊Y⌋₊ ⌊X⌋₊, Real.log (n : ℝ) * atoms Y X (res : ZMod q) n) =
      S₁ q res Y X + P₁ q res Y X := by
  rw [window]
  have hx := hY.trans hYX
  simp only [mem_Ioc, Nat.floor_lt hY, Nat.le_floor_iff hx, Nat.cast_mul]
  unfold S₁ P₁
  congr 1
  · apply sum_congr rfl
    intro p hp
    obtain ⟨_, hy, hpx⟩ := (mem_primes hx).mp hp
    simp only [hy, hpx, true_and]
    split <;> ring
  · apply sum_congr rfl
    intro p hp
    apply sum_congr rfl
    intro r hr
    have hr1 : (1 : ℝ) ≤ r := by
      exact_mod_cast ((mem_primes hx).mp hr).1.one_lt.le
    have h := ((mem_primes hx).mp hp).2.1.trans_le
      (le_mul_of_one_le_right (Nat.cast_nonneg p) hr1)
    simp only [h, true_and]
    split <;> ring

theorem abel (q : ℕ) (res : (ZMod q)ˣ) {Y X : ℝ} (hY : 0 < Y) (hYX : Y ≤ X) :
    S₁ q res Y X + P₁ q res Y X =
      Real.log X * Q Y X (res : ZMod q) - ∫ t in Y..X, Q Y t (res : ZMod q) / t := by
  have h := CubicEndpoint.weighted (atoms Y X (res : ZMod q)) hY hYX
    (prefix_zero hY.le hYX _)
  rw [weighted_sum q res hY.le hYX, prefix_eq (hY.le.trans hYX) le_rfl] at h
  rw [h]
  congr 1
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le hYX]
  exact fun t ht => by simp only [prefix_eq (hY.le.trans ht.1) ht.2 (res : ZMod q)]

theorem integral_split (q : ℕ) (res : (ZMod q)ˣ) (φ : ℝ) {Y X : ℝ} (hY : 0 < Y) (hYX : Y ≤ X) :
    IntervalIntegrable (fun t => R Y φ t (res : ZMod q) / t) volume Y X ∧
    (∫ t in Y..X, Q Y t (res : ZMod q) / t) =
      (∫ t in Y..X, R Y φ t (res : ZMod q) / t) +
        (∫ t in Y..X, Real.log t ^ 2 / t) / φ := by
  have ⟨hi, h⟩ := CubicEndpoint.integral_split (atoms Y X (res : ZMod q)) φ hY hYX
  have hp (t : ℝ) (ht : t ∈ Set.uIcc Y X) :
      CubicEndpoint.prefixSum (atoms Y X (res : ZMod q)) t = Q Y t (res : ZMod q) := by
    rw [Set.uIcc_of_le hYX] at ht
    exact prefix_eq (hY.le.trans ht.1) ht.2 _
  constructor
  · apply hi.congr
    exact fun t ht => by simp only [R, hp t (Set.uIoc_subset_uIcc ht)]
  · calc
      _ = ∫ t in Y..X, CubicEndpoint.prefixSum (atoms Y X (res : ZMod q)) t / t :=
        intervalIntegral.integral_congr fun t ht => by rw [hp t ht]
      _ = _ := by
        rw [h, ← intervalIntegral.integral_div]
        congr 1
        · exact intervalIntegral.integral_congr fun t ht => by simp only [R, hp t ht]
        · exact intervalIntegral.integral_congr fun t _ => by ring

open CenteredResidual in
private theorem zero_slice {Y t : ℝ} (hY : 0 ≤ Y) (ht : 0 ≤ t) (f : ℕ × ℕ → ℝ) :
    (∑ i ∈ CenteredResidual.box Y t, if i.2 = 0 then f i else 0) =
      ∑ p ∈ primes Y t, f (p, 0) := by
  unfold CenteredResidual.box
  rw [sum_product]
  have hs : (range (⌊t⌋₊ + 1)).filter (fun p => ⌊Y⌋₊ < p ∧ p.Prime) = primes Y t := by
    ext p
    rw [mem_filter, mem_range, mem_primes ht, ← Nat.floor_lt hY, ← Nat.le_floor_iff ht]
    rw [Nat.lt_succ_iff]
    tauto
  rw [hs]
  exact sum_congr rfl fun p _ => by simp

open CenteredResidual CenteredSpecialization in
theorem qbox_eq {q : ℕ} {Y t : ℝ} (hq : 0 < q) (hqY : (q : ℝ) ≤ Y) (ht : 0 ≤ t)
    (c : (ZMod q)ˣ) : Qbox Y t (classHit hq hqY c) = Q Y t (c : ZMod q) := by
  let C := classHit hq hqY c
  have hY := (Nat.cast_nonneg q).trans hqY
  have hp {p : ℕ} (h : p ∈ primes Y t) := (mem_primes ht).mp h
  have hr {p : ℕ} (h : p ∈ primes Y t) : rough Y p := by
    refine ⟨(hp h).1.pos, ?_⟩
    intro r hr hd
    rcases (Nat.dvd_prime (hp h).1).mp hd with he | he
    · exact (hr.ne_one he).elim
    · exact he ▸ (hp h).2.1
  have hc {n : ℕ} (hn : rough Y n) : C n ↔ (n : ZMod q) = (c : ZMod q) := by
    change cls hq hqY n = c ↔ _
    rw [← Units.val_inj, coe_cls hq hqY hn]
  have hw {p : ℕ} (h : p ∈ primes Y t) : w t (p, 0) = CubicRegroup.a p := by
    rw [weight_eq (hp h).1]
    simp [CubicRegroup.a, mask, value, (hp h).2.2]
  change Qbox Y t C = _
  unfold Qbox Q
  congr 1
  · rw [zero_slice hY ht]
    exact sum_congr rfl fun p h => by
      simp only [hw h, single, value, zero_add, pow_one, (hp h).2.2, true_and, hc (hr h)]
      split <;> simp
  · have hfactor :
        (∑ i ∈ CenteredResidual.box Y t, ∑ j ∈ CenteredResidual.box Y t,
          if i.2 = 0 ∧ j.2 = 0 then w t i * w t j * gate t C i j else 0) =
        ∑ i ∈ CenteredResidual.box Y t, if i.2 = 0 then
          ∑ j ∈ CenteredResidual.box Y t,
            if j.2 = 0 then w t i * w t j * gate t C i j else 0 else 0 := by
      exact sum_congr rfl fun i _ => by by_cases hi : i.2 = 0 <;> simp [hi]
    rw [hfactor, zero_slice hY ht]
    apply sum_congr rfl
    intro p h
    rw [zero_slice hY ht]
    apply sum_congr rfl
    intro r h'
    have hrough := (rough_mul Y p r (hr h).1 (hr h').1).mpr ⟨hr h, hr h'⟩
    simp only [hw h, hw h', gate, value, zero_add, pow_one, hc hrough, Nat.cast_mul]
    split <;> simp

theorem residual_eq {q : ℕ} {Y t : ℝ} (hq : 0 < q) (hqY : (q : ℝ) ≤ Y) (ht : 0 ≤ t)
    (c : (ZMod q)ˣ) :
    CenteredResidual.Qbox Y t (CenteredResidual.classHit hq hqY c) -
      Real.log t ^ 2 / q.totient = R Y q.totient t (c : ZMod q) := by
  rw [qbox_eq hq hqY ht]
  rfl

end

end LaneAA.CubicAtoms


namespace LaneAA.CubicMain

open Real Finset MeasureTheory SignedMain

noncomputable section

def coeff (Y : ℝ) (n : ℕ) : ℝ := if n.Prime ∧ Y < (n : ℝ) then a n else 0

theorem coeff_prefix {Y t : ℝ} :
    (∑ n ∈ Icc 0 ⌊t⌋₊, coeff Y n) = mass Y t := by
  simp only [coeff, ← sum_filter, mass, primes, Nat.primesLE_eq_filter_Icc_zero,
    filter_filter]

theorem band {Y t : ℝ} (hY : 2 ≤ Y) (ht : Y ≤ t) :
    |mass Y t - (log t - log Y)| ≤ 2 * SignedMain.K := by
  have ht' : |F t - log t| ≤ SignedMain.K :=
    ZetaLean.Mertens.mertens_first_real (hY.trans ht)
  have hy' : |F Y - log Y| ≤ SignedMain.K :=
    ZetaLean.Mertens.mertens_first_real hY
  rw [mass_eq_sub (by linarith) ht, abs_le]
  constructor <;> linarith [(abs_le.mp ht').1, (abs_le.mp ht').2,
    (abs_le.mp hy').1, (abs_le.mp hy').2]

def g (x t : ℝ) : ℝ := (x - log t)^2
def k (x t : ℝ) : ℝ := 2 * (x - log t) / t
def weighted (Y X : ℝ) : ℝ :=
  ∑ p ∈ primes Y (X / Y), a p * log (X / (p : ℝ))^2

theorem g_deriv (x : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (g x) (-k x t) t := by
  unfold g k
  convert ((hasDerivAt_const t x).sub (hasDerivAt_log ht)).pow 2 using 1 <;>
    first | rfl | (simp only [Pi.sub_apply]; ring)

theorem abel {Y X : ℝ} (hY : 2 ≤ Y) (hU : Y ≤ X / Y) :
    weighted Y X = g (log X) (X / Y) * mass Y (X / Y) +
      ∫ t in Y..(X / Y), k (log X) t * mass Y t := by
  let U := X / Y
  have hy : 0 < Y := by linarith
  have hx : 0 < X := (div_pos_iff.mp (hy.trans_le hU)).elim And.left
    (fun h => (not_lt_of_ge hy.le h.2).elim)
  have hd : ∀ t ∈ Set.Icc Y U, HasDerivAt (g (log X)) (-k (log X) t) t :=
    fun t ht => g_deriv _ (hy.trans_le ht.1).ne'
  have hk : ContinuousOn (k (log X)) (Set.Icc Y U) :=
    (continuousOn_const.mul (continuousOn_const.sub
      (continuousOn_id.log fun t ht => (hy.trans_le ht.1).ne'))).div
      continuousOn_id fun t ht => (hy.trans_le ht.1).ne'
  have hi : IntegrableOn (deriv (g (log X))) (Set.Icc Y U) :=
    hk.neg.integrableOn_Icc.congr_fun (fun t ht => (hd t ht).deriv.symm)
      measurableSet_Icc
  have hab := sum_mul_eq_sub_sub_integral_mul (coeff Y) hy.le hU
    (fun t ht => (hd t ht).differentiableAt) hi
  have hz : mass Y Y = 0 := by rw [mass_eq_sub hy.le le_rfl, sub_self]
  simp only [coeff_prefix, hz, mul_zero, sub_zero, ← intervalIntegral.integral_of_le hU] at hab
  have hs : weighted Y X = ∑ n ∈ Ioc ⌊Y⌋₊ ⌊U⌋₊, g (log X) n * coeff Y n := by
    unfold weighted
    have hset : (Ioc ⌊Y⌋₊ ⌊U⌋₊).filter (fun n : ℕ => n.Prime ∧ Y < (n : ℝ)) =
        primes Y U := by
      ext n
      have hu : 0 ≤ U := hy.le.trans hU
      simp only [mem_filter, mem_Ioc, mem_primes hu, Nat.le_floor_iff hu, Nat.floor_lt hy.le]
      tauto
    simp only [coeff, mul_ite, mul_zero, ← sum_filter, hset]
    apply sum_congr rfl
    intro n hn
    have hn0 : (0 : ℝ) < n := hy.trans ((mem_primes (hy.le.trans hU)).mp hn).2.2
    rw [log_div hx.ne' hn0.ne']
    unfold g
    ring
  rw [hs, hab]
  have he : (∫ t in Y..U, deriv (g (log X)) t * mass Y t) =
      ∫ t in Y..U, -(k (log X) t * mass Y t) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hU]
    intro t ht
    change deriv (g (log X)) t * mass Y t = _
    rw [(hd t ht).deriv, neg_mul]
  rw [he, intervalIntegral.integral_neg, sub_neg_eq_add]

theorem quadratic {Y X : ℝ} (hY : 0 < Y) (hYX : Y ≤ X) :
    (∫ t in Y..X, log t ^ 2 / t) = (log X ^ 3 - log Y ^ 3) / 3 := by
  have hd : ∀ t ∈ Set.uIcc Y X,
      HasDerivAt (fun s => log s ^ 3 / 3) (log t ^ 2 / t) t := by
    rw [Set.uIcc_of_le hYX]
    intro t ht
    convert ((hasDerivAt_log (hY.trans_le ht.1).ne').pow 3).div_const 3 using 1 <;>
      first | rfl | ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · ring
  · apply (intervalIntegrable_iff_integrableOn_Icc_of_le hYX).mpr
    exact (((continuousOn_id.log fun t ht => (hY.trans_le ht.1).ne').pow 2).div
      continuousOn_id fun t ht => (hY.trans_le ht.1).ne').integrableOn_Icc

theorem weighted_le {Y X : ℝ} (hY : 2 ≤ Y) (hU : Y ≤ X / Y) :
    weighted Y X ≤ ((log X - log Y)^3 - log Y^3) / 3 +
      (2 * SignedMain.K) * (log X - log Y)^2 := by
  let U := X / Y
  let x := log X
  let e := 2 * SignedMain.K - log Y
  have hy : 0 < Y := by linarith
  have hu : 0 < U := hy.trans_le hU
  have hux : U ≤ X := by
    have heq : U * Y = X := div_mul_cancel₀ X hy.ne'
    nlinarith [mul_nonneg hu.le (show 0 ≤ Y - 1 by linarith)]
  have hx : 0 < X := hu.trans_le hux
  have huLog : log U = x - log Y := log_div hx.ne' hy.ne'
  have hc : ContinuousOn (k x) (Set.Icc Y U) :=
    (continuousOn_const.mul (continuousOn_const.sub
      (continuousOn_id.log fun t ht => (hy.trans_le ht.1).ne'))).div
      continuousOn_id fun t ht => (hy.trans_le ht.1).ne'
  have hmass : ∀ t ∈ Set.Icc Y U, mass Y t ≤ log t + e := by
    intro t ht
    have := (abs_le.mp (band hY ht.1)).2
    dsimp [e]
    linarith
  have hi : IntervalIntegrable (fun t => k x t * mass Y t) volume Y U := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hU).mpr
    simpa only [coeff_prefix] using
      (integrableOn_mul_sum_Icc (coeff Y) (m := 0) hy.le hc.integrableOn_Icc)
  have hj : IntervalIntegrable (fun t => k x t * (log t + e)) volume Y U := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hU).mpr
    exact (hc.mul ((continuousOn_id.log fun t ht => (hy.trans_le ht.1).ne').add
      continuousOn_const)).integrableOn_Icc
  have hmono := intervalIntegral.integral_mono_on hU hi hj (fun t ht =>
    mul_le_mul_of_nonneg_left (hmass t ht) (div_nonneg (mul_nonneg (by norm_num)
      (sub_nonneg.mpr (log_le_log (hy.trans_le ht.1) (ht.2.trans hux))))
      (hy.trans_le ht.1).le))
  let P := fun t => -(g x t * (log t + e) + (x - log t)^3 / 3)
  have hd : ∀ t ∈ Set.uIcc Y U, HasDerivAt P (k x t * (log t + e)) t := by
    rw [Set.uIcc_of_le hU]
    intro t ht
    have hn := (hy.trans_le ht.1).ne'
    have hl := hasDerivAt_log hn
    convert (((g_deriv x hn).mul (hl.add_const e)).add
      ((((hasDerivAt_const t x).sub hl).pow 3).div_const 3)).neg using 1 <;>
      first | rfl | (simp only [g, k, Pi.sub_apply]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hj] at hmono
  rw [abel hY hU]
  calc
    _ ≤ g x U * (log U + e) + (P U - P Y) :=
      add_le_add (mul_le_mul_of_nonneg_left (hmass U ⟨hU, le_rfl⟩) (sq_nonneg _)) hmono
    _ = _ := by dsimp [P, g]; rw [huLog]; dsimp [x, e]; ring

def H (Y X φ : ℝ) : ℝ :=
    (2 * weighted Y X - log X ^ 3 + ∫ t in Y..X, log t ^ 2 / t) / φ

theorem main_le {Y X φ : ℝ} (hY : 2 ≤ Y) (hU : Y ≤ X / Y) (hφ : 0 < φ) :
    H Y X φ ≤ 4 * SignedMain.K * (log X)^2 / φ := by
  have hy : 0 < Y := by linarith
  have hu : 0 < X / Y := hy.trans_le hU
  have hux : X / Y ≤ X := by
    have heq := div_mul_cancel₀ X hy.ne'
    nlinarith [mul_nonneg hu.le (show 0 ≤ Y - 1 by linarith)]
  have hYX := hU.trans hux
  have hylog : 0 ≤ log Y := log_nonneg (by linarith)
  have hlogs := log_le_log hy hYX
  have hsq : (log X - log Y)^2 ≤ log X ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hlogs) (sub_le_self _ hylog) 2
  have hc := pow_le_pow_left₀ (sub_nonneg.mpr hlogs) (sub_le_self _ hylog) 3
  unfold H
  rw [quadratic hy hYX]
  apply (div_le_div_iff_of_pos_right hφ).mpr
  nlinarith [weighted_le hY hU, mul_le_mul_of_nonneg_left hsq K_nonneg,
    pow_nonneg hylog 3]

theorem logTwo : (1 / 2 : ℝ) ≤ log 2 ∧ log 2 ≤ 1 := by
  have h := log_le_sub_one_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ by norm_num)
  rw [log_inv] at h
  constructor
  · linarith
  · linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

theorem kBounds : SignedMain.K ≤ 6 ∧ 0 ≤ log 4 + 3/2 ∧ log 4 + 3/2 ≤ 4 := by
  have h : log 4 = 2 * log 2 := by
    calc
      log 4 = log ((2 : ℝ)^2) := congrArg log (by norm_num)
      _ = _ := by rw [log_pow]; norm_num
  unfold SignedMain.K
  refine ⟨?_, ?_, ?_⟩ <;> linarith [logTwo.1, logTwo.2]

theorem main_log_le {Y X φ : ℝ} (hY : 2 ≤ Y) (hU : Y ≤ X / Y) (hφ : 0 < φ) :
    H Y X φ ≤ 48 * log Y * (log X)^2 / φ := by
  apply (main_le hY hU hφ).trans
  apply (div_le_div_iff_of_pos_right hφ).mpr
  have hy := logTwo.1.trans (log_le_log (by norm_num) hY)
  exact mul_le_mul_of_nonneg_right (by linarith [kBounds.1]) (sq_nonneg _)

def κ : ℝ := log 4 + 3/2
def total (C : ℝ) : ℝ := 432 + 72 * (|C| + 36)
def residualK (C Y X φ : ℝ) : ℝ := ((|C| * log Y + 24) * log X + 16 * κ) / φ

theorem threshold {q B : ℕ} {C φ : ℝ} (hq : 2 ≤ q)
    (hB : 256 ≤ B) (hlarge : 16 * total C ≤ (B : ℝ)) (hφ : 0 < φ) :
    let Y : ℝ := (q : ℝ)^B
    let Z : ℝ := (q : ℝ)^(B^2)
    let X := Z^3
    let L := log Z
    let m := mass Y Z / L
    127/128 ≤ m ∧
      H Y X φ + residualK C Y X φ * (2 * mass Y (X/Y) + log X + log (X/Y)) ≤
        m^3 * L^3 / (8 * φ) := by
  intro Y Z X L m
  let x := log X
  let y := log Y
  let b : ℝ := B
  have hb : 256 ≤ b := by dsimp [b]; exact_mod_cast hB
  have hb0 : 0 < b := by linarith
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqlog : 1/2 ≤ log (q : ℝ) := logTwo.1.trans (log_le_log (by norm_num) hq2)
  have hy2 : 2 ≤ Y := by
    dsimp [Y]
    calc
      2 ≤ (q : ℝ)^1 := by simpa
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  have hyz : Y ≤ Z := pow_le_pow_right₀ (by linarith) (by nlinarith [show 2 ≤ B by omega])
  have hy0 : 0 < Y := by linarith
  have hz2 := hy2.trans hyz
  have hu : Y ≤ X/Y := by
    apply (le_div_iff₀ hy0).mpr
    calc
      Y * Y ≤ Z * Z := mul_le_mul hyz hyz hy0.le (by linarith)
      _ ≤ X := by
        change Z * Z ≤ Z^3
        nlinarith [mul_nonneg (sq_nonneg Z) (show 0 ≤ Z - 1 by linarith)]
  have hux : X/Y ≤ X := by
    apply (div_le_iff₀ hy0).mpr
    have hx0 : 0 ≤ X := (le_div_iff₀ hy0).mp hu |>.trans' (mul_nonneg hy0.le hy0.le)
    nlinarith [mul_nonneg hx0 (show 0 ≤ Y - 1 by linarith)]
  have hlogu : log (X/Y) ≤ x := log_le_log (hy0.trans_le hu) hux
  have hxL : x = 3 * L := by dsimp [x, X, L]; rw [log_pow]; norm_num
  have hyL : b * y = L := by dsimp [b, y, Y, L, Z]; rw [log_pow, log_pow]; push_cast; ring
  have hL : b^2 / 2 ≤ L := by
    dsimp [b, L, Z]
    rw [log_pow]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hqlog (sq_nonneg (B : ℝ))]
  have hL0 : 0 < L := by nlinarith
  have hy1 : 1 ≤ y := by
    dsimp [y, Y]
    rw [log_pow]
    nlinarith [mul_le_mul_of_nonneg_left hqlog hb0.le]
  have hx6 : 6 ≤ x := by nlinarith
  have hfloor : 127/128 ≤ m := by
    change _ ≤ mass Y Z / L
    apply (le_div_iff₀ hL0).mpr
    have hm := (abs_le.mp (band hy2 hyz)).1
    change -(2 * SignedMain.K) ≤ mass Y Z - (L - y) at hm
    have hy' : 256 * y ≤ L := by
      rw [← hyL]
      gcongr
    have hL' : 3072 ≤ L := by nlinarith
    linarith [kBounds.1]
  refine ⟨hfloor, ?_⟩
  have hW : mass Y (X/Y) ≤ x + 12 := by
    have hw := (abs_le.mp (band hy2 hu)).2
    change mass Y (X/Y) - (log (X/Y) - y) ≤ 2 * SignedMain.K at hw
    linarith [kBounds.1]
  have hbr : 2 * mass Y (X/Y) + log X + log (X/Y) ≤ 8 * x := by
    change 2 * mass Y (X/Y) + x + log (X/Y) ≤ _
    linarith
  have hK0 : 0 ≤ residualK C Y X φ := by
    apply div_nonneg _ hφ.le
    change 0 ≤ (|C| * y + 24) * x + 16 * κ
    exact add_nonneg (mul_nonneg (by positivity) (by linarith))
      (mul_nonneg (by norm_num) kBounds.2.1)
  have hK : residualK C Y X φ ≤ (|C| + 36) * y * x / φ := by
    apply (div_le_div_iff_of_pos_right hφ).mpr
    change (|C| * y + 24) * x + 16 * κ ≤ _
    have hxy := mul_le_mul_of_nonneg_right hy1 (show 0 ≤ x by linarith)
    have hh : 6 ≤ y * x := by linarith
    have hk : κ ≤ 4 := kBounds.2.2
    linarith only [hh, hk, hxy]
  have hH : H Y X φ ≤ 48 * y * x^2 / φ := main_log_le hy2 hu hφ
  have hcube : (1/2 : ℝ) ≤ m^3 := by
    have := pow_le_pow_left₀ (by norm_num : 0 ≤ (127/128 : ℝ)) hfloor 3
    norm_num at this
    linarith
  calc
    _ ≤ 48 * y * x^2 / φ + ((|C| + 36) * y * x / φ) * (8*x) :=
      add_le_add hH ((mul_le_mul_of_nonneg_left hbr hK0).trans
        (mul_le_mul_of_nonneg_right hK (by linarith)))
    _ = total C * L^3 / (b * φ) := by
      rw [hxL, ← hyL]
      unfold total
      field_simp
      ring
    _ ≤ m^3 * L^3 / (8 * φ) := by
      rw [div_le_div_iff₀ (mul_pos hb0 hφ) (by positivity)]
      have h1 : 8 * total C ≤ m^3 * b := by
        have hh := mul_le_mul_of_nonneg_right hcube hb0.le
        change 16 * total C ≤ b at hlarge
        linarith
      have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ L^3 * φ by positivity)
      nlinarith

end
end LaneAA.CubicMain


namespace LaneAA.CubicJoin

open Finset MeasureTheory CubicRegroup
open scoped BigOperators

noncomputable section

def C : ℝ := CenteredBound.A * CenteredBound.D + SignedMain.C

def threshold : ℕ :=
  max WeightedDensity.B₀ (max 256 ⌈16 * CubicMain.total C⌉₊)

private theorem shifted {q p : ℕ} {Y X : ℝ} (hq : 0 < q)
    (hqY : (q : ℝ) ≤ Y) (hy : 0 < Y) (hx : 0 ≤ X)
    (hp : p ∈ primes Y (X / Y)) :
    0 ≤ a p ∧ X / (p : ℝ) ∈ Set.Icc Y X ∧
      ∃ c : (ZMod q)ˣ, (c : ZMod q) = (p : ZMod q)⁻¹ := by
  obtain ⟨hp', hyp, hpu⟩ := (mem_primes (div_nonneg hx hy.le)).mp hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp'.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp'.one_lt.le
  have hqp : q < p := by exact_mod_cast hqY.trans_lt hyp
  obtain ⟨u, hu⟩ := ZMod.isUnit_prime_of_not_dvd hp'
    (fun hd : p ∣ q => (Nat.not_le_of_gt hqp) (Nat.le_of_dvd hq hd))
  refine ⟨div_nonneg (Real.log_nonneg hp1) hp0.le,
    ⟨(le_div_iff₀ hp0).mpr ?_, div_le_self hx hp1⟩, u⁻¹, ?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ hy).mp hpu
  · rw [← hu]
    symm
    apply ZMod.inv_eq_of_mul_eq_one q
    exact u.mul_inv

private theorem bound {q B : ℕ} {t : ℝ} (hq : 2 ≤ q)
    (hB : WeightedDensity.B₀ ≤ B) (ht : (q : ℝ)^B ≤ t) (c : (ZMod q)ˣ) :
    let Y := (q : ℝ)^B
    let φ := (q.totient : ℝ)
    |R Y φ t (c : ZMod q)| ≤ ((|C| * Real.log Y + 24) / φ) * Real.log t +
      16 * (Real.log 4 + 3/2) / φ := by
  let Y := (q : ℝ)^B
  let φ := (q.totient : ℝ)
  have hqY := CenteredResidual.q_le_cut hq hB
  have hY : (1 : ℝ) ≤ Y := (by exact_mod_cast (show 1 ≤ q by omega) : (1 : ℝ) ≤ q).trans hqY
  have hφ : 0 ≤ φ := Nat.cast_nonneg _
  have h := CenteredResidual.uniform_residual hq hB ht c
  dsimp only at h
  rw [CubicAtoms.residual_eq (by omega) hqY (zero_le_one.trans (hY.trans ht)) c] at h
  refine h.trans ?_
  have hC := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.log_nonneg hY))
    (Real.log_nonneg (hY.trans ht))
  change _ ≤ ((|C| * Real.log Y + 24) / φ) * Real.log t + 16 * _ / φ
  calc
    _ ≤ (|C| * Real.log Y * Real.log t) / φ +
        (8 / φ) * (3 * Real.log t + 2 * (Real.log 4 + 3/2)) :=
      add_le_add (div_le_div_of_nonneg_right hC hφ) le_rfl
    _ = _ := by ring

theorem signed {q B : ℕ} (res : (ZMod q)ˣ) (hq : 2 ≤ q) (hB : threshold ≤ B) :
    let Y := (q : ℝ)^B
    let Z := (q : ℝ)^(B^2)
    let X := Z^3
    let φ := (q.totient : ℝ)
    let m := mass Y Z / Real.log Z
    2 * T₁ q res Y X - S₁ q res Y X ≤ m^3 * (Real.log Z)^3 / (8 * φ) := by
  intro Y Z X φ m
  have hB₀ : WeightedDensity.B₀ ≤ B := (le_max_left ..).trans hB
  have h256 : 256 ≤ B := (le_max_left ..).trans ((le_max_right ..).trans hB)
  have hlarge : 16 * CubicMain.total C ≤ (B : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast
      (show ⌈16 * CubicMain.total C⌉₊ ≤ B from (le_max_right ..).trans ((le_max_right ..).trans hB)))
  have hq0 : 0 < q := by omega
  have hqY : (q : ℝ) ≤ Y := CenteredResidual.q_le_cut hq hB₀
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hY : 1 ≤ Y := hq1.trans hqY
  have hy : 0 < Y := zero_lt_one.trans_le hY
  have hyz : Y ≤ Z := pow_le_pow_right₀ hq1 (by nlinarith [show 2 ≤ B by omega])
  have hYX : Y ≤ X := hyz.trans (by
    change Z ≤ Z^3
    simpa using pow_le_pow_right₀ (hY.trans hyz) (show 1 ≤ (3 : ℕ) by decide))
  have hx : 0 ≤ X := hy.le.trans hYX
  have hφ : 0 < φ := by
    change (0 : ℝ) < (q.totient : ℝ)
    exact_mod_cast Nat.totient_pos.mpr hq0
  let α := (|C| * Real.log Y + 24) / φ
  let b := 16 * (Real.log 4 + 3/2) / φ
  have hα : 0 ≤ α := div_nonneg
    (add_nonneg (mul_nonneg (abs_nonneg _) (Real.log_nonneg hY)) (by norm_num)) hφ.le
  have hK : α * Real.log X + b = K C Y X φ := by unfold α b K; ring
  have hi := CubicAtoms.integral_split q res φ hy hYX
  have hp (p : ℕ) (hp : p ∈ primes Y (X / Y)) := shifted hq0 hqY hy hx hp
  have hr (p : ℕ) (hp' : p ∈ primes Y (X / Y)) :
      R Y φ (X / p) ((p : ZMod q)⁻¹ * (res : ZMod q)) ≤ α * Real.log X + b := by
    obtain ⟨_, ht, c, hc⟩ := hp p hp'
    rw [← hc]
    exact (le_abs_self _).trans ((bound hq hB₀ ht.1 (c * res)).trans
      (add_le_add (mul_le_mul_of_nonneg_left
        (Real.log_le_log (hy.trans_le ht.1) ht.2) hα) le_rfl))
  have hR (t : ℝ) (ht : t ∈ Set.Icc Y X) :
      |R Y φ t (res : ZMod q)| ≤ α * Real.log t + b :=
    bound hq hB₀ ht.1 res
  have hres := CubicEndpoint.residual_le (primes Y (X / Y)) a
    (fun p => R Y φ (X / p) ((p : ZMod q)⁻¹ * (res : ZMod q))) (fun t => R Y φ t (res : ZMod q))
    hY hYX hα (fun p hp' => (hp p hp').1) hr hR hi.1
  rw [hK] at hres
  have hnum := (CubicMain.threshold hq h256 hlarge hφ).2
  change H Y X φ + K C Y X φ *
    (2 * mass Y (X / Y) + Real.log X + Real.log (X / Y)) ≤
      m^3 * (Real.log Z)^3 / (8 * φ) at hnum
  exact signed_endpoint res hq hqY hYX (CubicAtoms.abel q res hy hYX) hi.2 hres hnum

end
end LaneAA.CubicJoin


end

section
namespace LaneACBoxNormalized

open scoped BigOperators

def box (q B : ℕ) : Finset ℕ :=
  (Nat.primesLE (q ^ (B ^ 2))).filter (fun p => q ^ B ≤ p)

noncomputable def mass (q B : ℕ) : ℝ :=
  ∑ p ∈ box q B, Real.log (p : ℝ) / p

noncomputable def m (q B : ℕ) : ℝ :=
  mass q B / Real.log ((q : ℝ) ^ (B ^ 2))

noncomputable def negativeMass {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (B : ℕ) : ℝ := by
  classical
  exact ∑ p ∈ (box q B).filter (fun p : ℕ => χ (p : ZMod q) = -1), Real.log (p : ℝ) / p

private theorem mem_box {q B p : ℕ} :
    p ∈ box q B ↔ p.Prime ∧ q ^ B ≤ p ∧ p ≤ q ^ (B ^ 2) := by
  simp only [box, Finset.mem_filter, Nat.mem_primesLE]
  tauto

private theorem above_modulus {q B p : ℕ} (hq : 3 ≤ q) (hB : 4096 ≤ B) (hp : p ∈ box q B) :
    q < p := by
  obtain ⟨hprime, hlo, _⟩ := mem_box.mp hp
  have hlt := lt_of_le_of_ne hlo (fun he => Nat.Prime.not_prime_pow (by omega : 2 ≤ B)
    (he ▸ hprime))
  exact (le_self_pow (by omega : 1 ≤ q) (by omega : B ≠ 0)).trans_lt hlt

private theorem log_modulus {q : ℕ} (hq : 3 ≤ q) : (1 / 2 : ℝ) ≤ Real.log q :=
  (le_of_lt (show (1 / 2 : ℝ) < Real.log 2 by linarith [Real.log_two_gt_d9])).trans
    (Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ q by omega)))

theorem principal_denominator {q B : ℕ} [NeZero q] (hq : 3 ≤ q) (hB : 4096 ≤ B) :
    (∑ p ∈ (box q B).filter (fun p : ℕ => (1 : DirichletCharacter ℂ q) (p : ZMod q) = 1),
      Real.log (p : ℝ) / p) = mass q B ∧
    mass q B = m q B * Real.log ((q : ℝ) ^ (B ^ 2)) := by
  classical
  have hs : (box q B).filter (fun p : ℕ => (1 : DirichletCharacter ℂ q) (p : ZMod q) = 1)
      = box q B := by
    apply Finset.filter_eq_self.mpr
    intro p hp
    have hc := (mem_box.mp hp).1.coprime_iff_not_dvd.mpr
      (fun hd => (not_le_of_gt (above_modulus hq hB hp)) (Nat.le_of_dvd (by omega : 0 < q) hd))
    exact MulChar.one_apply ((ZMod.isUnit_iff_coprime p q).mpr hc)
  have hlog : 0 < Real.log ((q : ℝ) ^ (B ^ 2)) := by
    rw [Real.log_pow]
    exact mul_pos (by exact_mod_cast (show 0 < B ^ 2 by positivity))
      (by linarith [log_modulus hq])
  exact ⟨by rw [hs, mass], (div_mul_cancel₀ _ hlog.ne').symm⟩

theorem mass_factor_lower {q B : ℕ} (hq : 3 ≤ q) (hB : 4096 ≤ B) :
    (999 / 1000 : ℝ) ≤ m q B := by
  let Y := q ^ B
  let Z := q ^ (B ^ 2)
  have hq1 : 1 ≤ q := by omega
  have hB1 : B ≠ 0 := by omega
  have hYZ : Y ≤ Z := Nat.pow_le_pow_right hq1 (by nlinarith)
  have hY : 2 ≤ Y := (show 2 ≤ q by omega).trans (le_self_pow hq1 hB1)
  have hZ : 2 ≤ Z := hY.trans hYZ
  have hs : box q B = Nat.primesLE Z \ Nat.primesLE Y := by
    ext p
    simp only [mem_box, Finset.mem_sdiff, Nat.mem_primesLE]
    have hnp : ¬Y.Prime := Nat.Prime.not_prime_pow (by omega : 2 ≤ B)
    grind
  have hsub : Nat.primesLE Y ⊆ Nat.primesLE Z := by
    intro p hp
    simp only [Nat.mem_primesLE] at hp ⊢
    exact ⟨hp.1.trans hYZ, hp.2⟩
  have hsplit := Finset.sum_sdiff hsub (f := fun p : ℕ => Real.log (p : ℝ) / p)
  rw [← hs] at hsplit
  have hlow := ZetaLean.Mertens.mertens_first_real (y := (Y : ℝ)) (by exact_mod_cast hY)
  have hupp := ZetaLean.Mertens.mertens_first_real (y := (Z : ℝ)) (by exact_mod_cast hZ)
  rw [Nat.floor_natCast, abs_le] at hlow hupp
  have hK : Real.log 4 + 3 + Real.log 2 ≤ 6 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hmass : Real.log (Z : ℝ) - Real.log (Y : ℝ) - 12 ≤ mass q B := by
    unfold mass
    linarith [hlow.2, hupp.1]
  have hYr : Real.log (Y : ℝ) = (B : ℝ) * Real.log q := by
    simp [Y, Real.log_pow]
  have hZr : Real.log (Z : ℝ) = (B : ℝ)^2 * Real.log q := by
    simp [Z, Real.log_pow]
  have hBr : (4096 : ℝ) ≤ B := by exact_mod_cast hB
  have hL := log_modulus hq
  have hL0 : 0 ≤ Real.log q := by linarith
  have hsq : (4096 : ℝ)^2 ≤ (B : ℝ)^2 := by nlinarith
  have hbig : 24000 ≤ Real.log (Z : ℝ) := by
    rw [hZr]
    nlinarith [mul_le_mul_of_nonneg_left hL (sq_nonneg (B : ℝ))]
  have hyz : 2000 * Real.log (Y : ℝ) ≤ Real.log (Z : ℝ) := by
    rw [hYr, hZr]
    nlinarith [mul_le_mul_of_nonneg_right
      (show 2000 * (B : ℝ) ≤ (B : ℝ)^2 by nlinarith) hL0]
  have hz : 0 < Real.log (Z : ℝ) := by linarith
  unfold m
  rw [← Nat.cast_pow]
  exact (le_div_iff₀ hz).mpr (by linarith)

end LaneACBoxNormalized

end

section

open scoped BigOperators

namespace ResidueOneMoment

variable {q : ℕ} [NeZero q]

noncomputable def coeff (S : Finset ℕ) (w : ℕ → ℝ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ a ∈ S, (w a : ℂ) * χ (a : ZMod q)

noncomputable def tripleMass (q : ℕ) (res : (ZMod q)ˣ) (S : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S,
    if (a : ZMod q) * (b : ZMod q) * (c : ZMod q) = (res : ZMod q) then w a * w b * w c else 0

set_option maxHeartbeats 120000 in
theorem cubic_identity (res : (ZMod q)ˣ) (S : Finset ℕ) (w : ℕ → ℝ) :
    ∑ χ : DirichletCharacter ℂ q, (coeff S w χ)^3 * χ (↑(res⁻¹) : ZMod q) =
      (q.totient : ℂ) * (tripleMass q res S w : ℂ) := by
  classical
  have expand (χ : DirichletCharacter ℂ q) :
      (coeff S w χ)^3 * χ (↑(res⁻¹) : ZMod q) = ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S,
        ((w a : ℂ) * w b * w c) * χ ((a : ZMod q) * (b : ZMod q) * (c : ZMod q) * (↑(res⁻¹) : ZMod q)) := by
    rw [coeff, pow_succ, pow_two]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    simp only [map_mul]
    ring
  simp only [expand]
  rw [Finset.sum_comm]
  unfold tripleMass
  push_cast
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.mul_sum, DirichletCharacter.sum_characters_eq]
  have he (v : ZMod q) : v * (↑(res⁻¹) : ZMod q) = 1 ↔ v = (res : ZMod q) := by
    constructor
    · intro h
      simpa [mul_assoc] using congrArg (· * (res : ZMod q)) h
    · rintro rfl
      exact res.mul_inv
  simp only [he]
  split_ifs <;> push_cast <;> ring
end ResidueOneMoment


end

namespace LaneAG

open scoped BigOperators
open LaneAA.CubicRegroup

noncomputable section

def Y (q B : ℕ) : ℝ := (q : ℝ) ^ B
def Z (q B : ℕ) : ℝ := (q : ℝ) ^ (B ^ 2)

abbrev box := LaneACBoxNormalized.box
abbrev M := LaneACBoxNormalized.mass

def u {q : ℕ} [NeZero q] (B : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ResidueOneMoment.coeff (box q B) (fun p => a p / M q B) χ

private theorem box_eq {q B : ℕ} (hB : 4096 ≤ B) : box q B = primes (Y q B) (Z q B) := by
  ext p
  rw [mem_primes (by unfold Z; positivity)]
  simp only [LaneACBoxNormalized.box, Finset.mem_filter, Nat.mem_primesLE, Y, Z,
    ← Nat.cast_pow, Nat.cast_lt, Nat.cast_le]
  have hnp : ¬ (q ^ B).Prime := Nat.Prime.not_prime_pow (by omega : 2 ≤ B)
  grind

private theorem mass_eq {q B : ℕ} (hB : 4096 ≤ B) :
    M q B = mass (Y q B) (Z q B) := by
  change (∑ p ∈ box q B, a p) = ∑ p ∈ primes (Y q B) (Z q B), a p
  exact Finset.sum_congr (box_eq hB) fun _ _ => rfl

private theorem logZ_pos {q B : ℕ} (hq : 3 ≤ q) (hB : 4096 ≤ B) :
    0 < Real.log (Z q B) := by
  rw [Z, Real.log_pow]
  exact mul_pos (Nat.cast_pos.mpr (by positivity : 0 < B ^ 2))
    (Real.log_pos (by exact_mod_cast (show 1 < q by omega)))

private theorem mass_pos {q B : ℕ} [NeZero q] (hq : 3 ≤ q) (hB : 4096 ≤ B) :
    0 < M q B := by
  change 0 < LaneACBoxNormalized.mass q B
  rw [(LaneACBoxNormalized.principal_denominator hq hB).2]
  exact mul_pos (lt_of_lt_of_le (by norm_num) (LaneACBoxNormalized.mass_factor_lower hq hB))
    (logZ_pos hq hB)

private theorem box_unit {q B p : ℕ} (hq : 3 ≤ q) (hB : 4096 ≤ B)
    (hp : p ∈ box q B) : IsUnit (p : ZMod q) := by
  rw [box_eq hB, mem_primes (by unfold Z; positivity)] at hp
  have hqY : q ≤ q ^ B := le_self_pow (by omega) (by omega : B ≠ 0)
  have hqp : q < p := by
    have := hp.2.1
    rw [Y, ← Nat.cast_pow, Nat.cast_lt] at this
    exact hqY.trans_lt this
  exact ZMod.isUnit_prime_of_not_dvd hp.1
    (fun hd => (not_le_of_gt hqp) (Nat.le_of_dvd (by omega) hd))

private theorem a_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ a p :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_lt.le)) (Nat.cast_nonneg _)

def triple (q : ℕ) (res : (ZMod q)ˣ) (B : ℕ) : ℝ := ResidueOneMoment.tripleMass q res (box q B) a

theorem triple_bounds {q B : ℕ} (res : (ZMod q)ˣ) (hB : 4096 ≤ B) :

      0 ≤ triple q res B ∧ triple q res B ≤ T₁ q res (Y q B) (Z q B ^ 3) := by
  classical
  let X := Z q B ^ 3
  have hz : 0 ≤ Z q B := by unfold Z; positivity
  have hx : 0 ≤ X := pow_nonneg hz _
  have hbox {p : ℕ} (hp : p ∈ box q B) :=
    (mem_primes hz).mp (box_eq hB ▸ hp)
  constructor
  · unfold triple ResidueOneMoment.tripleMass
    refine Finset.sum_nonneg fun p hp => Finset.sum_nonneg fun r hr =>
      Finset.sum_nonneg fun s hs => ?_
    split_ifs
    · exact mul_nonneg (mul_nonneg (a_nonneg (hbox hp).1) (a_nonneg (hbox hr).1))
        (a_nonneg (hbox hs).1)
    · exact le_rfl
  · have sub : box q B ⊆ primes (Y q B) X := by
      intro p hp
      obtain ⟨hpr, hy, hpz⟩ := hbox hp
      have hz1 : 1 ≤ Z q B :=
        (by exact_mod_cast hpr.one_lt.le : (1 : ℝ) ≤ p).trans hpz
      have hzx : Z q B ≤ X := by
        simpa [X] using pow_le_pow_right₀ hz1 (show 1 ≤ (3 : ℕ) by decide)
      exact (mem_primes hx).mpr ⟨hpr, hy, hpz.trans hzx⟩
    have hterm (p r s : ℕ) (hp : p ∈ primes (Y q B) X) (hr : r ∈ primes (Y q B) X)
        (hs : s ∈ primes (Y q B) X) : 0 ≤ tripleTerm q res X p r s := by
      unfold tripleTerm
      split_ifs
      · exact mul_nonneg (mul_nonneg (a_nonneg ((mem_primes hx).mp hp).1)
          (a_nonneg ((mem_primes hx).mp hr).1)) (a_nonneg ((mem_primes hx).mp hs).1)
      · exact le_rfl
    calc
      triple q res B = ∑ p ∈ box q B, ∑ r ∈ box q B, ∑ s ∈ box q B, tripleTerm q res X p r s := by
        unfold triple ResidueOneMoment.tripleMass
        refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun r hr =>
          Finset.sum_congr rfl fun s hs => ?_
        have hpr := mul_le_mul (hbox hp).2.2 (hbox hr).2.2 (Nat.cast_nonneg r) hz
        have hc : (p : ℝ) * r * s ≤ X := calc
          _ ≤ Z q B * Z q B * Z q B :=
            mul_le_mul hpr (hbox hs).2.2 (Nat.cast_nonneg s) (mul_nonneg hz hz)
          _ = X := by dsimp [X]; ring
        simp [tripleTerm, hc]
      _ ≤ T₁ q res (Y q B) X := by
        unfold T₁
        calc
          _ ≤ ∑ p ∈ box q B, ∑ r ∈ box q B, ∑ s ∈ primes (Y q B) X, tripleTerm q res X p r s :=
            Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun r hr =>
              Finset.sum_le_sum_of_subset_of_nonneg sub fun s hs _ =>
                hterm p r s (sub hp) (sub hr) hs
          _ ≤ ∑ p ∈ box q B, ∑ r ∈ primes (Y q B) X, ∑ s ∈ primes (Y q B) X,
              tripleTerm q res X p r s :=
            Finset.sum_le_sum fun p hp => Finset.sum_le_sum_of_subset_of_nonneg sub fun r hr _ =>
              Finset.sum_nonneg fun s hs => hterm p r s (sub hp) hr hs
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub fun p hp _ =>
            Finset.sum_nonneg fun r hr => Finset.sum_nonneg fun s hs => hterm p r s hp hr hs

private theorem principal {q B : ℕ} [NeZero q] (hq : 3 ≤ q) (hB : 4096 ≤ B) :
    u B (1 : DirichletCharacter ℂ q) = 1 := by
  unfold u ResidueOneMoment.coeff
  calc
    _ = (↑(∑ p ∈ box q B, a p / M q B) : ℂ) := by
      push_cast
      exact Finset.sum_congr rfl fun p hp => by rw [MulChar.one_apply (box_unit hq hB hp), mul_one]
    _ = 1 := by
      rw [← Finset.sum_div]
      change (↑(M q B / M q B) : ℂ) = 1
      simp [(mass_pos hq hB).ne']

private theorem normalized_triple {q B : ℕ} (res : (ZMod q)ˣ) :
    ResidueOneMoment.tripleMass q res (box q B) (fun p => a p / M q B) =
      triple q res B / M q B ^ 3 := by
  classical
  unfold triple ResidueOneMoment.tripleMass
  simp only [Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ =>
    Finset.sum_congr rfl fun s _ => ?_
  split_ifs
  · ring
  · simp

open Classical in
theorem cubic_upper {q B : ℕ} (res : (ZMod q)ˣ) [NeZero q] (hq : 3 ≤ q) (hB : 4096 ≤ B)
    (hAA : LaneAA.CubicJoin.threshold ≤ B)
    (hS : (q.totient : ℝ) * S₁ q res (Y q B) (Z q B ^ 3) ≤ M q B ^ 3 / 8) :
    ((1 : ℂ)^3 + ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), (u B χ)^3 * χ (↑(res⁻¹) : ZMod q)).re
      ≤ 1/8 := by
  classical
  obtain ⟨hnonneg, hT⟩ := triple_bounds res hB
  have h := LaneAA.CubicJoin.signed res (by omega : 2 ≤ q) hAA
  change 2 * T₁ q res (Y q B) (Z q B ^ 3) - S₁ q res (Y q B) (Z q B ^ 3) ≤
    (mass (Y q B) (Z q B) / Real.log (Z q B)) ^ 3 * Real.log (Z q B) ^ 3 /
      (8 * (q.totient : ℝ)) at h
  rw [← mass_eq hB, ← mul_pow, div_mul_cancel₀ _ (logZ_pos hq hB).ne'] at h
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hh := (le_div_iff₀ (show 0 < 8 * (q.totient : ℝ) by positivity)).mp h
  have hp := mul_le_mul_of_nonneg_left hT hφ.le
  have hM := pow_pos (mass_pos hq hB) 3
  have hsplit := Finset.sum_erase_add Finset.univ
    (fun χ : DirichletCharacter ℂ q => (u B χ)^3 * χ (↑(res⁻¹) : ZMod q)) (Finset.mem_univ 1)
  rw [principal hq hB, MulChar.one_apply (Units.isUnit res⁻¹), mul_one] at hsplit
  rw [add_comm, hsplit]
  change (∑ χ : DirichletCharacter ℂ q,
    (ResidueOneMoment.coeff (box q B) (fun p => a p / M q B) χ)^3 * χ (↑(res⁻¹) : ZMod q)).re ≤ _
  rw [ResidueOneMoment.cubic_identity, normalized_triple, Complex.mul_re]
  simp only [Complex.natCast_re, Complex.natCast_im, Complex.ofReal_re, zero_mul, sub_zero]
  rw [← mul_div_assoc, div_le_iff₀ hM]
  exact hp.trans (by nlinarith only [hh, hM, hS])

private theorem star_replay {q : ℕ} [NeZero q] (B : ℕ) (χ : DirichletCharacter ℂ q) :
    u B (star χ) = star (u B χ) := by
  unfold u ResidueOneMoment.coeff
  change _ = (starRingEnd ℂ) _
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_mul, MulChar.star_apply]
  simp

end
end LaneAG


section
namespace LaneAA.EnergyJoin

open Finset Real CenteredResidual
open scoped Classical
noncomputable section

def D : ℝ := |CenteredBound.A * CenteredBound.D + SignedMain.C| + 88
def T : ℝ := 64 * D
def threshold : ℕ := max WeightedDensity.B₀ (max 256 ⌈T * (1 + log T)⌉₊)

theorem kernel {ℓ a p : ℕ → ℝ} {φ d : ℝ} {n : ℕ} (hφ : 0 < φ)
    (hd : 0 ≤ d) (hℓ : ∀ i ≤ n, 0 < ℓ i)
    (hm : ∀ i < n, ℓ i ≤ ℓ (i+1))
    (h : ∀ i ≤ n, countPrefix (fun j => ℓ j * a j + p j) (i+1) -
      ℓ i ^ 2 / φ ≤ d * ℓ i / φ) :
    finiteJ ℓ a p φ n ≤ d / φ * (1 + (log (ℓ n) - log (ℓ 0))) := by
  have hc : ∀ i < n, energyKernel ℓ i * (d * ℓ i / φ) ≤
      d / φ * (log (ℓ (i+1)) - log (ℓ i)) := by
    intro i hi
    have hx := hℓ i hi.le
    have hy := hℓ (i+1) (by omega)
    have hl := log_le_sub_one_of_pos (div_pos hx hy)
    rw [log_div hx.ne' hy.ne'] at hl
    have he : energyKernel ℓ i * (d * ℓ i / φ) = d / φ * (1 - ℓ i / ℓ (i+1)) := by
      unfold energyKernel
      field_simp
    rw [he]
    exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hd hφ.le)
  have hs := sum_le_sum (s := range n) fun i hi => hc i (mem_range.mp hi)
  rw [← mul_sum] at hs
  have ht : ∀ k : ℕ, (∑ i ∈ range k, (log (ℓ (i+1)) - log (ℓ i))) =
      log (ℓ k) - log (ℓ 0) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; ring
  rw [ht] at hs
  have he : d * ℓ n / φ / ℓ n = d / φ := by
    field_simp [(hℓ n le_rfl).ne']
  have hj := finiteJ_le ℓ a p (fun i => d * ℓ i / φ) φ n hφ hℓ hm h
  rw [he] at hj
  linarith only [hs, hj]

theorem scales {q B : ℕ} (hq : 2 ≤ q) (hb : 256 ≤ B) :
    let Y := (q : ℝ)^B
    let Z := (q : ℝ)^(B^2)
    2 ≤ Y ∧ Y ≤ Z ∧ 1 ≤ log Y ∧ log Z = (B : ℝ) * log Y ∧
      (B : ℝ)^2 / 2 ≤ log Z := by
  intro Y Z
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hB : (256 : ℝ) ≤ B := by exact_mod_cast hb
  have hhalf : (1/2 : ℝ) ≤ log (q : ℝ) := by
    have h := log_le_sub_one_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ by norm_num)
    rw [log_inv] at h
    exact (show (1/2 : ℝ) ≤ log 2 by linarith).trans (log_le_log (by norm_num) hq')
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hp := pow_le_pow_right₀ (show (1 : ℝ) ≤ q by linarith) (show 1 ≤ B by omega)
    exact hq'.trans (by simpa only [pow_one] using hp)
  · exact pow_le_pow_right₀ (by linarith) (by nlinarith [show 2 ≤ B by omega])
  · dsimp [Y]; rw [log_pow]
    nlinarith [mul_le_mul_of_nonneg_left hhalf (show (0 : ℝ) ≤ B by positivity)]
  · dsimp [Y, Z]; rw [log_pow, log_pow]; push_cast; ring
  · dsimp [Z]; rw [log_pow]; push_cast
    nlinarith [mul_le_mul_of_nonneg_left hhalf (sq_nonneg (B : ℝ))]

theorem principal {q B : ℕ} (hq : 2 ≤ q) (hb : 256 ≤ B) :
    127/128 ≤ SignedMain.mass ((q : ℝ)^B) ((q : ℝ)^(B^2)) / log ((q : ℝ)^(B^2)) := by
  obtain ⟨hy, hyz, hylog, hL, hLmin⟩ := scales hq hb
  have hB : (256 : ℝ) ≤ B := by exact_mod_cast hb
  have hlog4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, log_pow]; norm_num
  have hK : SignedMain.K ≤ 6 := by
    unfold SignedMain.K
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  apply (le_div_iff₀ (show 0 < log ((q : ℝ)^(B^2)) by nlinarith)).mpr
  have h := (abs_le.mp (SignedMain.mass_bound hy (show 1 ≤ (q : ℝ)^(B^2) by linarith))).1
  have hy' := mul_le_mul_of_nonneg_right hB (show 0 ≤ log ((q : ℝ)^B) by linarith)
  nlinarith

theorem cutoff {q B : ℕ} (hq : 2 ≤ q) (hb : 256 ≤ B) :
    (q : ℝ) ≤ (q : ℝ)^B := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  simpa using pow_le_pow_right₀ hq' (show 1 ≤ B by omega)

theorem finite_bound {q B n : ℕ} (hq : 2 ≤ q) (hb : 256 ≤ B)
    (h0 : WeightedDensity.B₀ ≤ B) (c : (ZMod q)ˣ) (x : ℕ → ℝ) (a p : ℕ → ℝ)
    (hx : ∀ i ≤ n, (q : ℝ)^B ≤ x i) (hmono : ∀ i < n, x i ≤ x (i+1))
    (hfirst : x 0 = (q : ℝ)^B) (hlast : x n = (q : ℝ)^(B^2))
    (hcut : ∀ i ≤ n, countPrefix (fun j => log (x j) * a j + p j) (i+1) =
      Qbox ((q : ℝ)^B) (x i) (classHit (show 0 < q by omega) (cutoff hq hb) c)) :
    finiteJ (fun i => log (x i)) a p q.totient n ≤
      D * log ((q : ℝ)^B) / q.totient * (1 + log (B : ℝ)) := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (show 0 < q by omega)
  obtain ⟨hy, _, hylog, hL, _⟩ := scales hq hb
  have hxp : ∀ i ≤ n, 0 < x i := fun i hi => by linarith [hx i hi]
  have hl : ∀ i ≤ n, 1 ≤ log (x i) := fun i hi =>
    hylog.trans (log_le_log (by linarith) (hx i hi))
  have hd : 0 ≤ D * log ((q : ℝ)^B) := by unfold D; positivity
  have hlog4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, log_pow]; norm_num
  have hk : log 4 + 3/2 ≤ 4 := by
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hj := kernel (ℓ := fun i => log (x i)) (a := a) (p := p) hφ hd
    (fun i hi => by linarith [hl i hi]) (fun i hi => log_le_log (hxp i hi.le) (hmono i hi))
    (n := n) ?_
  · have hb' : (B : ℝ) ≠ 0 := by exact_mod_cast (show B ≠ 0 by omega)
    have he := log_mul hb' (show log ((q : ℝ)^B) ≠ 0 by linarith)
    rwa [hfirst, hlast, hL, he, add_sub_cancel_right] at hj
  · intro i hi
    rw [hcut i hi]
    have hr := uniform_residual hq h0 (hx i hi) c
    refine (le_abs_self _).trans (hr.trans ?_)
    have hc := mul_le_mul_of_nonneg_right
      (le_abs_self (CenteredBound.A * CenteredBound.D + SignedMain.C))
      (mul_nonneg (show 0 ≤ log ((q : ℝ)^B) by linarith)
        (show 0 ≤ log (x i) by linarith [hl i hi]))
    have hmul := mul_le_mul_of_nonneg_right hylog (show 0 ≤ log (x i) by linarith [hl i hi])
    rw [div_mul_eq_mul_div, ← add_div]
    apply (div_le_div_iff_of_pos_right hφ).2
    unfold D
    nlinarith [hl i hi]

theorem numerical {B : ℕ} (hb : threshold ≤ B) :
    D * (1 + log (B : ℝ)) ≤ (B : ℝ) / 32 := by
  have hd : 0 < D := by unfold D; positivity
  have ht : 0 < T := by unfold T; positivity
  have hb' : (T * (1 + log T)) ≤ (B : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans
      ((le_max_right _ _).trans hb)))
  have hbp : (0 : ℝ) < B := by
    have : 256 ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans hb)
    exact_mod_cast (show 0 < B by omega)
  have h := log_le_sub_one_of_pos (div_pos hbp ht)
  rw [log_div hbp.ne' ht.ne'] at h
  have ha := (le_div_iff₀ ht).2 (mul_comm T (1 + log T) ▸ hb')
  have hh : 1 + log (B : ℝ) ≤ 2 * ((B : ℝ) / T) := by linarith
  have hm := mul_le_mul_of_nonneg_left hh hd.le
  have he : D * (2 * ((B : ℝ) / T)) = (B : ℝ) / 32 := by
    unfold T
    field_simp
    ring
  rwa [he] at hm

theorem class_energy {ι : Type*} (s : Finset ι) (w J : ι → ℝ)
    {B : ℕ} (hb : threshold ≤ B) {φ L y m : ℝ} (hφ : 0 < φ)
    (hy : 0 < y) (hL : L = (B : ℝ) * y) (hm : 127/128 ≤ m)
    (hw : ∀ c ∈ s, 0 ≤ w c) (hs : ∑ c ∈ s, w c = m)
    (hc : ∀ c ∈ s, L * w c ≤ (2 * L - y) / φ + J c)
    (hj : ∀ c ∈ s, J c ≤ D * y / φ * (1 + log (B : ℝ))) :
    φ * (∑ c ∈ s, w c ^ 2) / m ^ 2 - 1 ≤ 17/16 := by
  have hB : 256 ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans hb)
  have hbp : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hl : 0 < L := hL ▸ mul_pos hbp hy
  have hm' : 0 < m := by linarith
  have hnum := mul_le_mul_of_nonneg_right (numerical hb) (div_nonneg hy.le hφ.le)
  have he : (B : ℝ) / 32 * (y / φ) = L / (32 * φ) := by rw [hL]; ring
  rw [he] at hnum
  have hnum' : D * y / φ * (1 + log (B : ℝ)) ≤ L / (32 * φ) := by
    rwa [show D * y / φ * (1 + log (B : ℝ)) =
      D * (1 + log (B : ℝ)) * (y / φ) by ring]
  have hsum := sum_le_sum (s := s) fun c hc' => mul_le_mul_of_nonneg_left
    ((hj c hc').trans hnum') (div_nonneg (hw c hc') hm'.le)
  rw [← sum_mul, ← sum_div, hs, div_self hm'.ne', one_mul] at hsum
  refine energyThreshold _ _ _ _ hm (div_nonneg hy.le hl.le) ?_
    (aggregateEnergy s w J φ L m y hφ hl hm' hw hs hc)
  calc
    _ ≤ (φ / L) * (L / (32 * φ)) :=
      mul_le_mul_of_nonneg_left hsum (div_nonneg hφ.le hl.le)
    _ = _ := by field_simp

def tally {ι : Type*} (s : Finset ι) (loc : ι → ℕ) (v : ι → ℝ) (k : ℕ) : ℝ :=
  ∑ z ∈ s, if loc z = k then v z else 0

theorem tally_prefix {ι : Type*} (s : Finset ι) (loc : ι → ℕ) (v : ι → ℝ)
    (N i : ℕ) (hlo : ∀ z ∈ s, N ≤ loc z) :
    countPrefix (fun j => tally s loc v (N+j)) (i+1) =
      ∑ z ∈ s, if loc z ≤ N+i then v z else 0 := by
  induction i with
  | zero =>
    simp only [countPrefix, Nat.zero_add, Nat.add_zero, sum_range_one, tally]
    exact sum_congr rfl fun z hz => by
      have he : (loc z ≤ N) ↔ loc z = N := by have := hlo z hz; omega
      simp only [he]
  | succ i ih =>
    unfold countPrefix at ih ⊢
    rw [sum_range_succ, ih, tally, ← sum_add_distrib]
    apply sum_congr rfl
    intro z _
    split_ifs <;> first | omega | simp

def picked (C : ℕ → Prop) (v : ℕ → ℝ) (k : ℕ) : ℝ := if C k then v k else 0

theorem natural_cut {Y t Z : ℝ} (hy : 0 ≤ Y) (ht : 0 ≤ t) (htz : t ≤ Z)
    (C : ℕ → Prop) :
    Qbox Y t C =
      (∑ p ∈ SignedMain.primes Y Z, if (p : ℝ) ≤ t then
          picked C (fun k => SignedMain.a k * log k) p else 0) +
      ∑ r ∈ SignedMain.primes Y Z ×ˢ SignedMain.primes Y Z,
        if ((r.1 * r.2 : ℕ) : ℝ) ≤ t then
          (if C (r.1 * r.2) then SignedMain.a r.1 * SignedMain.a r.2 else 0) else 0 := by
  have hz := ht.trans htz
  have hs : SignedMain.primes Y t ⊆ SignedMain.primes Y Z := by
    intro p hp
    obtain ⟨hc, hp, hy⟩ := (SignedMain.mem_primes ht).mp hp
    exact (SignedMain.mem_primes hz).2 ⟨hc.trans htz, hp, hy⟩
  rw [show Qbox Y t C = naturalSum Y t C true from transfer_total hy ht C true,
    naturalSum, prime_prefix ht, sum_product]
  congr 1
  · calc
      _ = ∑ p ∈ SignedMain.primes Y t, if (p : ℝ) ≤ t then
          picked C (fun k => SignedMain.a k * log k) p else 0 := by
        apply sum_congr rfl
        intro p hp
        obtain ⟨hc, hp, _⟩ := (SignedMain.mem_primes ht).mp hp
        by_cases h : C p <;>
          simp [singleN, picked, hc, h, CenteredResidual.a, SignedMain.a,
            ArithmeticFunction.vonMangoldt_apply_prime hp]
      _ = _ := by
        apply sum_subset hs
        intro p hp hnot
        have hh := (SignedMain.mem_primes hz).mp hp
        exact if_neg (fun hc => hnot ((SignedMain.mem_primes ht).2 ⟨hc, hh.2⟩))
  · have hcut (p r : ℕ) (hp : p.Prime) (hr : r.Prime)
        (hc : ((p*r : ℕ) : ℝ) ≤ t) : (p : ℝ) ≤ t ∧ (r : ℝ) ≤ t := by
      constructor
      · exact (Nat.cast_le.mpr (by nlinarith [hr.one_lt] : p ≤ p*r)).trans hc
      · exact (Nat.cast_le.mpr (by nlinarith [hp.one_lt] : r ≤ p*r)).trans hc
    let f (p r : ℕ) := if ((p*r : ℕ) : ℝ) ≤ t then
      (if C (p*r) then SignedMain.a p * SignedMain.a r else 0) else 0
    calc
      _ = ∑ p ∈ SignedMain.primes Y t, ∑ r ∈ SignedMain.primes Y t, f p r := by
        apply sum_congr rfl
        intro p hp
        apply sum_congr rfl
        intro r hr
        have hp' := ((SignedMain.mem_primes ht).mp hp).2.1
        have hr' := ((SignedMain.mem_primes ht).mp hr).2.1
        by_cases h : C (p*r) <;> by_cases hh : ((p*r : ℕ) : ℝ) ≤ t <;>
          simp [gateN, f, h, CenteredResidual.a, SignedMain.a,
            ArithmeticFunction.vonMangoldt_apply_prime hp',
            ArithmeticFunction.vonMangoldt_apply_prime hr']
      _ = ∑ p ∈ SignedMain.primes Y t, ∑ r ∈ SignedMain.primes Y Z, f p r := by
        apply sum_congr rfl
        intro p hp
        apply sum_subset hs
        intro r hr hnot
        have hh := (SignedMain.mem_primes hz).mp hr
        exact if_neg (fun hc => hnot ((SignedMain.mem_primes ht).2
          ⟨(hcut p r ((SignedMain.mem_primes ht).mp hp).2.1 hh.2.1 hc).2, hh.2⟩))
      _ = _ := by
        apply sum_subset hs
        intro p hp hnot
        apply sum_eq_zero
        intro r hr
        have hh := (SignedMain.mem_primes hz).mp hp
        exact if_neg (fun hc => hnot ((SignedMain.mem_primes ht).2
          ⟨(hcut p r hh.2.1 ((SignedMain.mem_primes hz).mp hr).2.1 hc).1, hh.2⟩))

def singleAt (N U : ℕ) (C : ℕ → Prop) (i : ℕ) : ℝ :=
  tally (SignedMain.primes N U) id (picked C SignedMain.a) (N+i)

def pairAt (N U : ℕ) (C : ℕ → Prop) (i : ℕ) : ℝ :=
  tally (SignedMain.primes N U ×ˢ SignedMain.primes N U)
    (fun r => r.1 * r.2)
    (fun r => if C (r.1 * r.2) then SignedMain.a r.1 * SignedMain.a r.2 else 0) (N+i)

theorem grid_prefix {N U : ℕ} {i : ℕ} (hi : N+i ≤ U) (C : ℕ → Prop) :
    countPrefix (fun j => log ((N+j : ℕ) : ℝ) * singleAt N U C j + pairAt N U C j) (i+1) =
      Qbox N (↑(N+i : ℕ)) C := by
  let s := SignedMain.primes (N : ℝ) U
  have hlo (p : ℕ) (hp : p ∈ s) : N ≤ p :=
    (Nat.cast_lt.mp ((SignedMain.mem_primes (Nat.cast_nonneg U)).mp hp).2.2).le
  have hpair (r : ℕ × ℕ) (hr : r ∈ s ×ˢ s) : N ≤ r.1*r.2 := by
    obtain ⟨hp, hr⟩ := mem_product.mp hr
    have hh := ((SignedMain.mem_primes (Nat.cast_nonneg U)).mp hr).2.1.one_lt
    exact (hlo _ hp).trans (by nlinarith)
  have hlog (j : ℕ) : log ((N+j : ℕ) : ℝ) * singleAt N U C j =
      tally s id (picked C (fun k => SignedMain.a k * log k)) (N+j) := by
    unfold singleAt tally
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    by_cases he : p = N+j
    · subst p
      by_cases hc : C (N+j) <;> simp [picked, hc, mul_comm]
    · simp [he]
  simp_rw [hlog]
  unfold countPrefix
  rw [sum_add_distrib]
  change countPrefix _ _ + countPrefix _ _ = _
  rw [tally_prefix s id _ N i (fun z hz => hlo z hz)]
  unfold pairAt
  rw [tally_prefix (_ ×ˢ _) (fun r : ℕ × ℕ => r.1 * r.2) _ N i hpair, natural_cut (Nat.cast_nonneg N)
    (Nat.cast_nonneg (N+i)) (Nat.cast_le.mpr hi) C]
  simp only [id_eq, Nat.cast_le, s]

theorem qbox_cut_congr {q : ℕ} {Y Y' t : ℝ} (e : Y = Y') (hq : 0 < q)
    (h : (q : ℝ) ≤ Y) (h' : (q : ℝ) ≤ Y') (c : (ZMod q)ˣ) :
    Qbox Y t (classHit hq h c) = Qbox Y' t (classHit hq h' c) := by
  subst Y'
  rfl

theorem concrete {q B : ℕ} (hq : 2 ≤ q) (hb : threshold ≤ B) :
    letI : NeZero q := ⟨by omega⟩
    let N := q^B
    let U := q^(B^2)
    let y := log (N : ℝ)
    let L := log (U : ℝ)
    let m := SignedMain.mass N U / L
    let C := fun c : (ZMod q)ˣ => classHit (show 0 < q by omega)
      (show (q : ℝ) ≤ (N : ℝ) by
        simpa only [N, Nat.cast_pow] using
          cutoff hq ((le_max_left _ _).trans ((le_max_right _ _).trans hb))) c
    let w := fun c => (∑ i ∈ range (U-N+1), singleAt N U (C c) i) / L
    (∀ c, finiteJ (fun i => log ((N+i : ℕ) : ℝ)) (singleAt N U (C c))
       (pairAt N U (C c)) q.totient (U-N) ≤ D*y/q.totient*(1+log (B : ℝ))) ∧
    127/128 ≤ m ∧
    (q.totient : ℝ) * (∑ c, w c ^ 2) / m ^ 2 - 1 ≤ 17/16 := by
  let : NeZero q := ⟨by omega⟩
  intro N U y L m C w
  have hB : 256 ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans hb)
  obtain ⟨hy, hyz, hylog, hL, _⟩ := scales hq hB
  have hN : (N : ℝ) = (q : ℝ)^B := Nat.cast_pow q B
  have hU : (U : ℝ) = (q : ℝ)^(B^2) := Nat.cast_pow q (B^2)
  have hNU : N ≤ U := Nat.cast_le.mp (by rwa [hN, hU])
  have hL0 : 0 < L := by
    change 0 < log (U : ℝ)
    exact log_pos (by rw [hU]; linarith)
  let n := U-N
  let x := fun i : ℕ => ((N+i : ℕ) : ℝ)
  let J := fun c => finiteJ (fun i => log (x i)) (singleAt N U (C c))
       (pairAt N U (C c)) q.totient n
  have hj (c : (ZMod q)ˣ) : J c ≤ D*y/q.totient*(1+log (B : ℝ)) := by
    change J c ≤ D * log (N : ℝ) / _ * _
    rw [hN]
    apply finite_bound hq hB (le_max_left _ _ |>.trans hb) c x
    · intro i _
      rw [← hN]
      exact Nat.cast_le.mpr (by omega)
    · intro i _
      exact Nat.cast_le.mpr (by omega)
    · simpa [x] using hN
    · rw [← hU]
      exact congrArg (fun k : ℕ => (k : ℝ)) (by dsimp [n]; omega)
    · intro i hi
      have hh := grid_prefix (show N+i ≤ U by dsimp [n] at hi; omega) (C c)
      refine hh.trans (qbox_cut_congr hN (show 0 < q by omega) ?_ (cutoff hq hB) c)
      rw [hN]
      exact cutoff hq hB
  have hm : 127/128 ≤ m := by
    change 127/128 ≤ SignedMain.mass (N : ℝ) U / log (U : ℝ)
    rw [hN, hU]
    exact principal hq hB
  have hweight (c : (ZMod q)ˣ) : w c =
      (∑ p ∈ SignedMain.primes (N : ℝ) U, picked (C c) SignedMain.a p) / L := by
    change countPrefix _ (n+1) / L = _
    unfold singleAt
    rw [tally_prefix]
    · congr 1
      apply sum_congr rfl
      intro p hp
      have hh := ((SignedMain.mem_primes (Nat.cast_nonneg U)).mp hp).1
      exact if_pos (show id p ≤ N+n by dsimp [n]; have := Nat.cast_le.mp hh; omega)
    · intro p hp
      exact (Nat.cast_lt.mp ((SignedMain.mem_primes (Nat.cast_nonneg U)).mp hp).2.2).le
  refine ⟨hj, hm, class_energy univ w J hb (φ := (q.totient : ℝ))
    (L := L) (y := y) (m := m) ?_ ?_ ?_ hm ?_ ?_ ?_ (fun c _ => hj c)⟩
  · exact_mod_cast Nat.totient_pos.mpr (show 0 < q by omega)
  · change 0 < log (N : ℝ)
    rw [hN]; linarith
  · change log (U : ℝ) = (B : ℝ) * log (N : ℝ)
    rwa [hN, hU]
  · intro c _
    rw [hweight]
    apply div_nonneg _ hL0.le
    exact sum_nonneg fun p hp => by
      unfold picked
      split_ifs <;> first | exact SignedMain.a_nonneg ((SignedMain.mem_primes (Nat.cast_nonneg U)).mp hp).2.1 | norm_num
  · simp_rw [hweight, ← sum_div]
    congr 1
    rw [sum_comm]
    unfold SignedMain.mass
    apply sum_congr rfl
    intro p _
    simp [picked, C, classHit]
  · intro c _
    have hh := single_le_finiteJ (fun i => log (x i)) (singleAt N U (C c))
      (pairAt N U (C c)) (q.totient : ℝ) n
      (fun i _ => log_pos (by
        have hn : (N : ℝ) ≤ x i := Nat.cast_le.mpr (by omega)
        rw [hN] at hn
        linarith))
      (fun i _ => sum_nonneg fun r hr => by
        have ht := mem_product.mp hr
        have hp := ((SignedMain.mem_primes (Nat.cast_nonneg U)).mp ht.1).2.1
        have hr' := ((SignedMain.mem_primes (Nat.cast_nonneg U)).mp ht.2).2.1
        split
        · change 0 ≤ if C c (r.1*r.2) then SignedMain.a r.1 * SignedMain.a r.2 else 0
          by_cases hc : C c (r.1*r.2)
          · rw [if_pos hc]
            exact mul_nonneg (SignedMain.a_nonneg hp) (SignedMain.a_nonneg hr')
          · rw [if_neg hc]
        · exact le_rfl)
    have hx : x n = (U : ℝ) := congrArg (fun k : ℕ => (k : ℝ)) (by dsimp [n]; omega)
    change L * ((_ : ℝ) / L) ≤ _
    rw [mul_div_cancel₀ _ hL0.ne']
    simpa only [hx, x, Nat.add_zero] using hh

end
end LaneAA.EnergyJoin

end

namespace LaneAG

open Finset
open scoped Classical BigOperators
open LaneAA LaneAA.EnergyJoin LaneAA.CubicRegroup
open LaneAA.CenteredResidual (classHit)

noncomputable section

set_option maxHeartbeats 180000 in
private theorem units_parseval {q : ℕ} [NeZero q] (v : (ZMod q)ˣ → ℝ) :
    ∑ χ : DirichletCharacter ℂ q, ‖∑ c : (ZMod q)ˣ, (v c : ℂ) * χ c‖ ^ 2 =
      (q.totient : ℝ) * ∑ c, v c ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast]
  have expand (χ : DirichletCharacter ℂ q) :
      (↑(‖∑ c : (ZMod q)ˣ, (v c : ℂ) * χ c‖ ^ 2) : ℂ) =
        ∑ c : (ZMod q)ˣ, ∑ d : (ZMod q)ˣ,
          ((v c : ℂ) * v d) * (χ⁻¹ (c : ZMod q) * χ d) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, map_sum]
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
    simp only [map_mul, Complex.conj_ofReal, ← RCLike.star_def, MulChar.star_apply']
    ring
  simp only [expand]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  have orth (d : (ZMod q)ˣ) :
      (∑ χ : DirichletCharacter ℂ q, χ⁻¹ (c : ZMod q) * χ d) =
        if (c : ZMod q) = d then (q.totient : ℂ) else 0 := by
    convert DirichletCharacter.sum_char_inv_mul_char_eq ℂ c.isUnit (d : ZMod q) using 1
    refine sum_congr rfl fun χ _ => congrArg (· * χ d) ?_
    exact (MulChar.inv_apply χ (c : ZMod q)).trans
      (congrArg χ (Ring.inverse_unit c |>.trans (ZMod.inv_coe_unit c).symm))
  have eq_iff (d : (ZMod q)ˣ) : (c : ZMod q) = d ↔ c = d :=
    ⟨Units.ext, congrArg Units.val⟩
  calc
    _ = ∑ d : (ZMod q)ˣ, if c = d then
        ((v c : ℂ) * v d) * (q.totient : ℂ) else 0 := by
      refine sum_congr rfl fun d _ => ?_
      rw [← mul_sum, orth]
      simp only [eq_iff, mul_ite, mul_zero]
    _ = _ := by
      simp only [sum_ite_eq, mem_univ, if_true, Complex.ofReal_pow]
      ring

private theorem signed_box {q B : ℕ} (hB : 4096 ≤ B) :
    SignedMain.primes (↑(q^B : ℕ)) (↑(q^(B^2) : ℕ)) = box q B := by
  rw [box_eq hB]
  ext p
  rw [SignedMain.mem_primes (Nat.cast_nonneg _), mem_primes (by unfold Z; positivity)]
  simp only [Y, Z, Nat.cast_pow]
  tauto

set_option maxHeartbeats 300000 in
theorem energy_parseval {q B : ℕ} [NeZero q] (hq : 3 ≤ q) (hB : 4096 ≤ B) :
    let N := q^B
    let U := q^(B^2)
    let L := Real.log (U : ℝ)
    let m := SignedMain.mass N U / L
    let C := fun c : (ZMod q)ˣ => classHit (show 0 < q by omega)
      (show (q : ℝ) ≤ (N : ℝ) by
        simpa only [N, Nat.cast_pow] using
          cutoff (show 2 ≤ q by omega) (show 256 ≤ B by omega)) c
    let w := fun c => (∑ i ∈ range (U-N+1), singleAt N U (C c) i) / L
    (∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), ‖u B χ‖ ^ 2) =
      (q.totient : ℝ) * (∑ c, w c ^ 2) / m ^ 2 - 1 := by
  intro N U L m C w
  let cls := CenteredSpecialization.cls (show 0 < q by omega)
    (show (q : ℝ) ≤ (N : ℝ) by
      simpa only [N, Nat.cast_pow] using
        cutoff (show 2 ≤ q by omega) (show 256 ≤ B by omega))
  have hcls (p : ℕ) (hp : p ∈ box q B) : (cls p : ZMod q) = p := by
    obtain ⟨hp', hy, _⟩ := (mem_primes (by unfold Z; positivity)).mp (box_eq hB ▸ hp)
    apply CenteredSpecialization.coe_cls
    refine ⟨hp'.pos, fun r hr hd => ?_⟩
    have he := (hp'.dvd_iff_eq hr.ne_one).mp hd
    subst r
    simpa only [N, Nat.cast_pow, Y] using hy
  have hbox : SignedMain.primes (N : ℝ) U = box q B := signed_box hB
  have hM : SignedMain.mass (N : ℝ) U = M q B := by
    unfold SignedMain.mass
    rw [hbox]
    rfl
  have hL : L ≠ 0 := by
    change Real.log (↑(q^(B^2) : ℕ)) ≠ 0
    rw [Nat.cast_pow]
    exact (logZ_pos hq hB).ne'
  have hm : m = M q B / L := by dsimp [m]; rw [hM]
  let v : (ZMod q)ˣ → ℝ := fun c =>
    ∑ p ∈ box q B, if cls p = c then a p / M q B else 0
  have hv (c : (ZMod q)ˣ) : v c = w c / m := by
    have hlo (p : ℕ) (hp : p ∈ SignedMain.primes (N : ℝ) U) : N ≤ p :=
      (Nat.cast_lt.mp ((SignedMain.mem_primes (Nat.cast_nonneg U)).mp hp).2.2).le
    have hw : w c = (∑ p ∈ SignedMain.primes (N : ℝ) U,
        picked (C c) SignedMain.a p) / L := by
      change countPrefix _ (U-N+1) / L = _
      unfold singleAt
      rw [tally_prefix _ id _ _ _ hlo]
      congr 1
      refine sum_congr rfl fun p hp => if_pos ?_
      have := Nat.cast_le.mp ((SignedMain.mem_primes (Nat.cast_nonneg U)).mp hp).1
      change p ≤ N + (U-N)
      omega
    rw [hw, hm, hbox, div_div_div_cancel_right₀ hL, sum_div]
    exact sum_congr rfl fun p _ => by
      by_cases hc : cls p = c
      · have hc' : C c p := hc
        rw [if_pos hc, picked, if_pos hc']
        rfl
      · have hc' : ¬ C c p := hc
        simp only [if_neg hc, picked, if_neg hc', zero_div]
  have hFourier (χ : DirichletCharacter ℂ q) :
      (∑ c : (ZMod q)ˣ, (v c : ℂ) * χ c) = u B χ := by
    change (∑ c : (ZMod q)ˣ, (↑(∑ p ∈ box q B,
      if cls p = c then a p / M q B else 0) : ℂ) * χ c) = _
    push_cast
    simp only [sum_mul]
    rw [sum_comm]
    unfold u ResidueOneMoment.coeff
    refine sum_congr rfl fun p hp => ?_
    rw [← hcls p hp]
    simp only [apply_ite Complex.ofReal, Complex.ofReal_zero, ite_mul, zero_mul,
      sum_ite_eq, mem_univ, if_true]
  have hh := units_parseval v
  simp_rw [hFourier, hv, div_pow, ← sum_div, ← mul_div_assoc] at hh
  have hs := sum_erase_add univ (fun χ : DirichletCharacter ℂ q => ‖u B χ‖ ^ 2) (mem_univ 1)
  rw [principal hq hB, norm_one, one_pow, hh] at hs
  linarith

def rootThreshold : ℕ := max 4096 (max LaneAA.CubicJoin.threshold LaneAA.EnergyJoin.threshold)

theorem energy {q B : ℕ} [NeZero q] (hq : 3 ≤ q) (hb : rootThreshold ≤ B) :
    ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), ‖u B χ‖ ^ 2 ≤ (17/16 : ℝ) := by
  have hB : 4096 ≤ B := (le_max_left ..).trans hb
  have hE : LaneAA.EnergyJoin.threshold ≤ B :=
    (le_max_right ..).trans ((le_max_right ..).trans hb)
  rw [energy_parseval hq hB]
  exact (concrete (show 2 ≤ q by omega) hE).2.2
end
end LaneAG

namespace BalancedPrimes
open Finset
open scoped Classical
noncomputable section

/-- Lift a square root of an integer congruent to one modulo eight. -/
private lemma liftSquare (x : ℤ) (hx : x % 8 = 1) (n : ℕ) :
    ∃ y z : ℤ, y % 2 = 1 ∧ y^2 = x + 2^(n+3) * z := by
  induction n with
  | zero =>
    refine ⟨1, -(x/8), by decide, ?_⟩
    norm_num
    omega
  | succ n ih =>
    obtain ⟨y,z,hy,h⟩ := ih
    by_cases hz : z % 2 = 0
    · refine ⟨y,z/2,hy,?_⟩
      rw [h, show n+1+3 = (n+3)+1 by omega, pow_succ 2 (n+3), mul_assoc, show 2*(z/2) = z by omega]
    · refine ⟨y+2^(n+2), (z+y)/2 + 2^n, ?_, ?_⟩
      · rw [pow_succ]; omega
      · have he : z + y = 2*((z+y)/2) := by omega
        have he' := congrArg (fun a : ℤ => (2:ℤ)^(n+3)*a) he
        simp only [pow_succ] at he' h ⊢
        linarith only [he', h]

private lemma signs {q : ℕ} {χ : DirichletCharacter ℂ q} (h : star χ = χ) :
    χ.IsQuadratic := by
  apply MulChar.isQuadratic_iff_sq_eq_one.mpr
  have hi : χ⁻¹ = χ := (MulChar.star_eq_inv χ).symm.trans h
  rw [pow_two, ← inv_mul_cancel χ, hi]

private lemma quadratic_three_five {n : ℕ} {χ : DirichletCharacter ℂ (2^(n+3))}
    (h : star χ = χ) (hn : χ ≠ 1) : χ 3 = -1 ∨ χ 5 = -1 := by
  let q := 2^(n+3)
  have hs := signs h
  by_contra! hh
  have h3 : χ 3 = 1 := by
    have hu : IsUnit (3 : ZMod (2^(n+3))) := by
      simpa using (ZMod.isUnit_iff_coprime 3 (2^(n+3))).mpr
        ((show Nat.Coprime 3 2 by decide).pow_right _)
    exact ((hs 3).resolve_left (MulChar.apply_ne_zero_iff.mpr hu)).resolve_right hh.1
  have h5 : χ 5 = 1 := by
    have hu : IsUnit (5 : ZMod (2^(n+3))) := by
      simpa using (ZMod.isUnit_iff_coprime 5 (2^(n+3))).mpr
        ((show Nat.Coprime 5 2 by decide).pow_right _)
    exact ((hs 5).resolve_left (MulChar.apply_ne_zero_iff.mpr hu)).resolve_right hh.2
  apply hn
  apply MulChar.ext
  intro a
  rw [MulChar.one_apply_coe]
  let x := (a : ZMod q).val
  have hx : (x : ZMod q) = a := ZMod.natCast_zmod_val _
  have ho : x % 2 = 1 := by
    have hc : x.Coprime (2^(n+3)) := (ZMod.isUnit_iff_coprime ..).mp (hx.symm ▸ a.isUnit)
    have ht : x.Coprime 2 := hc.of_dvd_right (dvd_pow_self 2 (by omega : n+3 ≠ 0))
    exact Nat.odd_iff.mp ht.odd_of_right
  obtain ⟨d,hd,hmod⟩ : ∃ d : ℕ, (d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 3*5) ∧
      ((x:ℤ) * d) % 8 = 1 := by
    have hr : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
    rcases hr with hr|hr|hr|hr
    · exact ⟨1, by decide, by push_cast; omega⟩
    · exact ⟨3, by decide, by push_cast; omega⟩
    · exact ⟨5, by decide, by push_cast; omega⟩
    · exact ⟨3*5, by decide, by push_cast; omega⟩
  have hd' : χ (d : ZMod q) = 1 := by
    rcases hd with rfl|rfl|rfl|rfl <;> simp only [Nat.cast_one, Nat.cast_mul,
      Nat.cast_ofNat, map_one, map_mul, h3, h5, one_mul]
  obtain ⟨y,z,_,hy⟩ := liftSquare _ hmod n
  have hcast := congrArg (fun u : ℤ => (u : ZMod q)) hy
  push_cast at hcast
  have hq : (2 : ZMod q) ^ (n+3) = 0 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (2^(n+3))
  rw [hq, zero_mul, add_zero, hx] at hcast
  have he := congrArg χ hcast
  rw [map_mul, hd', mul_one, map_pow] at he
  have hne : χ (a : ZMod q) ≠ 0 := MulChar.apply_ne_zero_iff.mpr a.isUnit
  rcases hs (y : ZMod q) with h0|h1|h2 <;> simp_all only [zero_pow (by decide : 2 ≠ 0),
    one_pow, neg_sq, ne_eq]; grind

def tailUnit (n d : ℕ) (h : Odd d) : (ZMod (2^(n+3)))ˣ :=
  -ZMod.unitOfCoprime d (h.coprime_two_right.pow_right _)

lemma tailVal (n d : ℕ) (h : Odd d) :
    (tailUnit n d h : ZMod (2^(n+3))) = -(d : ZMod (2^(n+3))) := rfl

private lemma choose_sign {n : ℕ} {χ : DirichletCharacter ℂ (2^(n+3))}
    (h : star χ = χ) (hn : χ ≠ 1) (w : ℂ) :
    ∃ d : ℕ, ∃ hd : Odd d, d ≤ 5 ∧
      0 ≤ (w * χ (↑((tailUnit n d hd)⁻¹) : ZMod (2^(n+3)))).re := by
  obtain ⟨e,ho,he,hs⟩ : ∃ e : ℕ, Odd e ∧ e ≤ 5 ∧ χ e = -1 := by
    rcases quadratic_three_five h hn with h3|h5
    · exact ⟨3, by decide, by decide, by simpa⟩
    · exact ⟨5, by decide, by decide, by simpa⟩
  let a := tailUnit n 1 (by decide)
  let b := tailUnit n e ho
  have hval : (↑(a⁻¹) : ZMod (2^(n+3))) = ↑(b⁻¹) * (e : ZMod (2^(n+3))) := by
    apply a.isUnit.mul_left_cancel
    rw [a.mul_inv, mul_left_comm]
    have heq : (a : ZMod (2^(n+3))) * (e : ZMod (2^(n+3))) = b := by
      simp [a, b, tailVal]
    rw [heq, b.inv_mul]
  by_cases hp : 0 ≤ (w * χ (↑(a⁻¹) : ZMod (2^(n+3)))).re
  · exact ⟨1, by decide, by decide, hp⟩
  · refine ⟨e,ho,he,?_⟩
    rw [hval, map_mul, hs, mul_neg_one, mul_neg, Complex.neg_re] at hp
    linarith

end
end BalancedPrimes

namespace BalancedPrimes
open Finset LaneAG LaneAA.CubicRegroup
open scoped Classical
noncomputable section

/-- At most one character can have large coefficient. If it exists,
it is real and its contribution can be made nonnegative. -/
private theorem selectResidue (n : ℕ) (f : DirichletCharacter ℂ (2^(n+3)) → ℂ)
    (hs : ∀ χ, f (star χ) = star (f χ))
    (he : ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ (2^(n+3))), ‖f χ‖ ^ 2 ≤ (17/16 : ℝ)) :
    ∃ d : ℕ, ∃ hd : Odd d, d ≤ 5 ∧
      (1/8 : ℝ) < ((1 : ℂ)^3 + ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ (2^(n+3))),
        (f χ)^3 * χ (↑((tailUnit n d hd)⁻¹) : ZMod (2^(n+3)))).re := by
  let S := univ.erase (1 : DirichletCharacter ℂ (2^(n+3)))
  have uniq : ∀ i ∈ S, ∀ j ∈ S, 3/4 < ‖f i‖ → 3/4 < ‖f j‖ → i = j := by
    intro i hi j hj h1 h2
    by_contra hne
    have hsub : ({i,j} : Finset _) ⊆ S := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact hi
      · exact hj
    have hl := (sum_le_sum_of_subset_of_nonneg hsub
      (f := fun k => ‖f k‖^2) (fun k _ _ => sq_nonneg _)).trans he
    simp only [sum_insert (by simpa using hne : i ∉ ({j} : Finset _)), sum_singleton] at hl
    nlinarith
  obtain ⟨d, hd, hsmall, hbig⟩ : ∃ d : ℕ, ∃ hd : Odd d, d ≤ 5 ∧
      ∀ i ∈ S, 3/4 < ‖f i‖ →
        0 ≤ ((f i)^3 * i (↑((tailUnit n d hd)⁻¹) : ZMod (2^(n+3)))).re := by
    by_cases ex : ∃ i ∈ S, 3/4 < ‖f i‖
    · obtain ⟨i, hi, hif⟩ := ex
      have hn := (mem_erase.mp hi).1
      have hstar : star i ∈ S := by
        refine mem_erase.mpr ⟨?_, mem_univ _⟩
        intro h
        exact hn (by simpa using congrArg star h)
      have hfix : star i = i := uniq _ hstar _ hi (by simpa [hs] using hif) hif
      obtain ⟨d,hd,hle,hpos⟩ := choose_sign hfix hn ((f i)^3)
      refine ⟨d,hd,hle,fun j hj hjf => ?_⟩
      rw [uniq _ hj _ hi hjf hif]
      exact hpos
    · exact ⟨1, by decide, by decide, fun i hi hif => (ex ⟨i,hi,hif⟩).elim⟩
  refine ⟨d, hd, hsmall, ?_⟩
  let r := (tailUnit n d hd)⁻¹
  have point : ∀ i ∈ S, -(3/4 : ℝ) * ‖f i‖^2 ≤ ((f i)^3 * i r).re := by
    intro i hi
    rcases le_or_gt ‖f i‖ (3/4) with hl|hl
    · have ha := (neg_le_abs (((f i)^3 * i r).re)).trans (Complex.abs_re_le_norm _)
      have hn : ‖i r‖ = 1 := Complex.norm_eq_one_of_mem_rootsOfUnity (i.apply_mem_rootsOfUnity r)
      rw [norm_mul, norm_pow, hn,
        mul_one] at ha
      nlinarith only [ha, mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg ‖f i‖)]
    · exact (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)).trans (hbig i hi hl)
  have hsum := sum_le_sum point
  rw [← Finset.mul_sum] at hsum
  rw [Complex.add_re, one_pow, Complex.one_re]
  change 1/8 < 1 + Complex.reAddGroupHom (∑ i ∈ S, (f i)^3 * i r)
  rw [map_sum]
  change 1/8 < 1 + ∑ i ∈ S, ((f i)^3 * i r).re
  change ∑ i ∈ S, ‖f i‖ ^ 2 ≤ (17/16 : ℝ) at he
  linarith only [hsum, he]

theorem abundant (n B : ℕ) (hb : rootThreshold ≤ B) :
    let q := 2^(n+3)
    ∃ d : ℕ, ∃ hd : Odd d, d ≤ 5 ∧
      (Real.log (Z q B))^3 / 64 <
        (q.totient : ℝ) * S₁ q (tailUnit n d hd) (Y q B) (Z q B ^ 3) := by
  intro q
  have hq : 3 ≤ q := le_trans (show 3 ≤ 2^3 by decide)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hB : 4096 ≤ B := (le_max_left ..).trans hb
  have hC : LaneAA.CubicJoin.threshold ≤ B :=
    (le_max_left ..).trans ((le_max_right ..).trans hb)
  obtain ⟨d,hd,hle,hl⟩ := selectResidue n (u B) (star_replay B) (energy hq hb)
  refine ⟨d,hd,hle,lt_of_le_of_lt ?_ (lt_of_not_ge (fun h =>
    hl.not_ge (cubic_upper (tailUnit n d hd) hq hB hC h)))⟩
  have hz := logZ_pos hq hB
  have hm : Real.log (Z q B) / 2 ≤ M q B := by
    unfold M
    rw [(LaneACBoxNormalized.principal_denominator hq hB).2]
    have hml := LaneACBoxNormalized.mass_factor_lower hq hB
    unfold Z at *
    nlinarith only [hz, mul_le_mul_of_nonneg_right hml hz.le]
  have hh := pow_le_pow_left₀ (by positivity) hm 3
  linarith only [hh]
end
end BalancedPrimes
namespace BalancedPrimes
open Finset OMA.S_oeis_a350577
open scoped Classical
noncomputable section

def Safe (s : ℕ) (l : List ℕ) : Prop :=
  ∀ k : ℕ, (l.take k).count 0 ≤ s + (l.take k).count 1

lemma safeOne {s : ℕ} {l : List ℕ} (h : Safe (s+1) l) : Safe s (1 :: l) := by
  rintro (_|k)
  · simp
  · simp only [List.take_succ_cons]
    have := h k
    simp
    omega

lemma safeZero {s : ℕ} {l : List ℕ} (h : Safe s l) : Safe (s+1) (0 :: l) := by
  rintro (_|k)
  · simp
  · simp only [List.take_succ_cons]
    have := h k
    simp
    omega

lemma safeMore {s : ℕ} {l : List ℕ} (h : Safe s l) : Safe (s+1) l :=
  fun k => (h k).trans (by omega)

lemma onesStep (m : ℕ) : ∀ (j s : ℕ), Safe (s+j) (Nat.digits 2 m) →
    Safe s (Nat.digits 2 (2^j*m + (2^j-1))) := by
      intro j
      induction j with
      | zero => intro s hs; simpa using hs
      | succ j hj =>
        intro s hs
        have hp : 0 < 2^j := by positivity
        rw [show 2^(j+1)*m + (2^(j+1)-1) = 1 + 2 * (2^j*m + (2^j-1)) by
              rw [pow_succ', mul_assoc, mul_add]; omega,
            Nat.digits_add 2 (by decide) 1 _ (by decide) (Or.inl (by decide))]
        exact safeOne (hj (s+1) (by rwa [show s+1+j=s+(j+1) by omega]))
lemma safeLow (n m d : ℕ) (ho : Odd d) (hd : d ≤ 5) (h : Safe n (Nat.digits 2 m)) :
    HasBalancedBinarySuffixes (2^(n+3)*m + (2^(n+3)-d)) := by
  let x := 2^n*m + (2^n-1)
  have hx : Safe 0 (Nat.digits 2 x) := onesStep m n 0 (by simpa using h)
  have hu : 0 < 2^n := by positivity
  have hv : d = 1 ∨ d = 3 ∨ d = 5 := by rcases ho with ⟨i,hi⟩; omega
  have he : 2^(n+3)*m + (2^(n+3)-d) = (8-d) + 8*x := by
    dsimp [x]
    rw [pow_add, mul_comm (2^n), mul_assoc]
    norm_num
    omega
  rw [he]
  intro k _
  suffices Safe 0 (Nat.digits 2 (8-d + 8*x)) from by simpa using this k
  rcases hv with rfl|rfl|rfl
  · rw [show 8-1+8*x = 1+2*(1+2*(1+2*x)) by omega]
    rw [Nat.digits_add 2 (by decide) 1 _ (by decide) (Or.inl (by decide)),
        Nat.digits_add 2 (by decide) 1 _ (by decide) (Or.inl (by decide)),
        Nat.digits_add 2 (by decide) 1 _ (by decide) (Or.inl (by decide))]
    exact safeOne (safeOne (safeOne (safeMore (safeMore (safeMore hx)))))
  · rw [show 8-3+8*x = 1+2*(0+2*(1+2*x)) by omega,
        Nat.digits_add 2 (by decide) 1 _ (by decide) (Or.inl (by decide)),
        Nat.digits_add 2 (by decide) 0 _ (by decide) (Or.inr (by omega)),
        Nat.digits_add 2 (by decide) 1 _ (by decide) (Or.inl (by decide))]
    exact safeOne (safeZero (safeOne (safeMore hx)))
  · have h0 : Safe 1 (Nat.digits 2 (0+2*x)) := by
      by_cases h : x = 0
      · rw [h]; simp [Safe]
      · rw [Nat.digits_add 2 (by decide) 0 _ (by decide) (Or.inr h)]
        exact safeZero hx
    rw [show 8-5+8*x = 1+2*(1+2*(0+2*x)) by omega,
        Nat.digits_add 2 (by decide) 1 _ (by decide) (Or.inl (by decide)),
        Nat.digits_add 2 (by decide) 1 _ (by decide) (Or.inl (by decide))]
    exact safeOne (safeOne (safeMore h0))

/-- The potential is at least t raised to every prefix deficit. -/
def cost (t : ℝ) : List ℕ → ℝ
  | [] => 1
  | b :: l => 1 + (if b = 0 then t else t⁻¹) * cost t l

lemma cost_one {t : ℝ} (ht : 0 < t) (l : List ℕ) : 1 ≤ cost t l := by
  induction l with
  | nil => exact le_rfl
  | cons b l ih =>
    rw [cost]
    exact le_add_of_nonneg_right (mul_nonneg (by split <;> positivity) (by linarith))

lemma safe_of_cost {t : ℝ} (ht : 1 < t) (l : List ℕ) (hl : ∀ b ∈ l, b < 2)
    (s : ℕ) (h : cost t l < t^s) : Safe s l := by
  have ht0 : 0 < t := by linarith
  induction l generalizing s with
  | nil => simp [Safe]
  | cons b l ih =>
    have hb : b < 2 := hl b (by simp)
    have hl' : ∀ a ∈ l, a < 2 := fun a ha => hl a (by simp [ha])
    interval_cases b
    · cases s with
      | zero => exact ((cost_one ht0 _).not_gt (by simpa using h)).elim
      | succ s =>
        apply safeZero
        apply ih hl'
        simp only [cost, if_true, pow_succ'] at h
        exact lt_of_mul_lt_mul_left (by linarith : t * cost t l < t * t^s) ht0.le
    · apply safeOne
      apply ih hl'
      simp only [cost, one_ne_zero, if_false] at h
      rw [pow_succ', ← inv_mul_lt_iff₀ ht0]
      linarith

-- Binary splitting adapted from @YizhiJiao, reductions/oeis-a350577.R1.
private lemma sum_range_binary_split (w : ℕ) (f : ℕ → ℝ) :
    (∑ m ∈ Finset.range (2 ^ (w + 1)), f m) =
      ∑ m ∈ Finset.range (2 ^ w), (f (0 + 2 * m) + f (1 + 2 * m)) := by
  have split :
      (∑ m ∈ Finset.range (2 ^ (w + 1)), f m) =
        ∑ p ∈ Finset.range (2 ^ w) ×ˢ Finset.range 2, f (p.2 + 2 * p.1) := by
    refine Finset.sum_bij (fun m _ => (m / 2, m % 2)) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      rw [Finset.mem_range, pow_succ] at hm
      omega
    · intro a _ b _ hab
      have hq := congrArg Prod.fst hab
      have hr := congrArg Prod.snd hab
      omega
    · intro p hp
      rcases p with ⟨a, b⟩
      simp only [Finset.mem_product, Finset.mem_range] at hp
      refine ⟨b + 2 * a, Finset.mem_range.mpr ?_, Prod.ext ?_ ?_⟩
      · rw [pow_succ]
        omega
      · simpa using (show (b + 2 * a) / 2 = a by omega)
      · simpa using (show (b + 2 * a) % 2 = b by omega)
    · intro m _
      congr 1
      omega
  rw [split, Finset.sum_product]
  simp [Finset.sum_range_succ]

def charge (t K : ℝ) (m : ℕ) := (cost t (Nat.digits 2 m) + K) / m

lemma charge_pos {t K : ℝ} (ht : 0 < t) (hk : 0 ≤ K) (m : ℕ) :
    0 ≤ charge t K m :=
  div_nonneg (add_nonneg (zero_le_one.trans (cost_one ht _)) hk) (Nat.cast_nonneg _)

lemma splitCharge {t K r : ℝ} (ht : 1 < t) (hk : 0 ≤ K)
    (hr : t + t⁻¹ = 2*r) (hkr : 1+K = r*K) (m : ℕ) :
    charge t K (0+2*m) + charge t K (1+2*m) ≤
      r * charge t K m + if m = 0 then 2+K else 0 := by
  have ht0 : 0 < t := by linarith
  by_cases hm : m = 0
  · subst m
    norm_num [charge, cost, Nat.digits_of_lt, show (1:ℕ) < 2 by decide]
    linarith [inv_le_one_of_one_le₀ ht.le]
  rw [if_neg hm, add_zero]
  unfold charge
  rw [Nat.digits_add 2 (by decide) 0 _ (by decide) (Or.inr hm),
      Nat.digits_add 2 (by decide) 1 _ (by decide) (Or.inl (by decide))]
  simp only [cost, if_true, one_ne_zero, if_false, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, zero_add, Nat.cast_one]
  let w := cost t (Nat.digits 2 m)
  have hw : 0 ≤ w := zero_le_one.trans (cost_one ht0 _)
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  refine (add_le_add (le_refl _) (div_le_div_of_nonneg_left
    (by positivity : 0 ≤ 1 + t⁻¹*w + K) (by positivity : 0 < 2*(m:ℝ))
    (le_add_of_nonneg_left zero_le_one))).trans ?_
  rw [← add_div]
  apply le_of_eq
  rw [← mul_div_assoc, div_eq_div_iff (by positivity) (by positivity)]
  simp only [mul_assoc]
  
  linear_combination 2 * (m:ℝ) * hkr + (m:ℝ) * cost t (Nat.digits 2 m) * hr

lemma totalCharge {t K r : ℝ} (ht : 1 < t) (hk : 0 ≤ K)
    (hr : t + t⁻¹ = 2*r) (hkr : 1+K = r*K) (hr1 : 1 ≤ r) (L : ℕ) :
    (∑ m ∈ range (2^L), charge t K m) ≤ (2+K) * L * r^L := by
  have hr0 := zero_le_one.trans hr1
  induction L with
  | zero => simp [charge]
  | succ L ih =>
    rw [sum_range_binary_split]
    refine (sum_le_sum fun i _ => splitCharge ht hk hr hkr i).trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_ite_eq', if_pos (mem_range.mpr (by positivity)),
      pow_succ, Nat.cast_succ]
    have hl := one_le_pow₀ hr1 (n := L+1)
    rw [pow_succ] at hl
    linarith only [mul_le_mul_of_nonneg_left ih hr0,
      mul_le_mul_of_nonneg_left hl (show 0 ≤ 2+K by positivity)]

/-- Choose the tilt so the growth per block of D bits is smaller than t. -/
lemma tilt (D : ℕ) (hd : 0 < D) :
    ∃ t K r : ℝ, 1 < t ∧ 0 ≤ K ∧ t + t⁻¹ = 2*r ∧ 1+K = r*K ∧ 1 ≤ r ∧ r^D < t := by
  let x := (D : ℝ)
  let t := 1 + 1/x
  let K := 2*x*(x+1)
  let r := 1 + 1/K
  have hx : 0 < x := Nat.cast_pos.mpr hd
  have hk : 0 < K := by unfold K; positivity
  have ht : 1 < t := lt_add_of_pos_right _ (by positivity)
  have ht0 := zero_lt_one.trans ht
  have hr : 1 < r := lt_add_of_pos_right _ (by positivity)
  have hr0 := zero_lt_one.trans hr
  refine ⟨t,K,r,ht,hk.le,?_,?_,hr.le,?_⟩
  · unfold t r K
    field_simp
    ring
  · unfold r
    field_simp
    ring
  have hl : 1 + x * (r⁻¹ - 1) ≤ (r^D)⁻¹ := by
    have h := one_add_mul_le_pow (show -2 ≤ r⁻¹ - 1 by linarith [inv_pos.mpr hr0]) D
    rw [add_sub_cancel, inv_pow] at h
    exact h
  have ha : t⁻¹ < 1 + x * (r⁻¹ - 1) := by
    have he : (1 + x * (r⁻¹ - 1) - t⁻¹) * (r*t) = (r - 1/2) / x := by
      unfold r K t
      field_simp
      ring
    have hp : 0 < (1 + x * (r⁻¹ - 1) - t⁻¹) * (r*t) := he.symm ▸
      div_pos (by linarith) hx
    exact sub_pos.mp (pos_of_mul_pos_left hp (by positivity))
  exact (inv_lt_inv₀ ht0 (by positivity)).mp (ha.trans_le hl)

lemma chooseWidth (D N : ℕ) (hd : 0 < D) :
    ∃ n : ℕ, N < n ∧ ∃ t K : ℝ, 1 < t ∧ 0 ≤ K ∧
      (∑ m ∈ range (2^(D*n)), charge t K m) < t^n / 4096 := by
  obtain ⟨t,K,r,ht,hk,hr,hkr,hr1,hrt⟩ := tilt D hd
  have ht0 := zero_lt_one.trans ht
  have hr0 := zero_lt_one.trans_le hr1
  have hlim := tendsto_self_mul_const_pow_of_lt_one (by positivity : 0 ≤ r^D/t)
    ((div_lt_one ht0).mpr hrt)
  have hlim' := hlim.const_mul ((2+K)*D)
  rw [mul_zero] at hlim'
  obtain ⟨n, hn, hsmall⟩ := ((Filter.eventually_gt_atTop N).and
    (hlim'.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4096)))).exists
  refine ⟨n,hn,t,K,ht,hk,lt_of_le_of_lt (totalCharge ht hk hr hkr hr1 _) ?_⟩
  change (2+K)*D * ((n:ℝ) * (r^D/t)^n) < 1/4096 at hsmall
  rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, div_lt_iff₀ (by positivity)] at hsmall
  rw [Nat.cast_mul, pow_mul]
  linarith only [hsmall]

def highPart (q d p : ℕ) := (p+d)/q - 1

lemma high_spec {q d p : ℕ} (hq : d < q) (hd : 0 < d) (hp : q < p)
    (hm : (p : ZMod q) = -(d : ZMod q)) :
    0 < highPart q d p ∧ highPart q d p < p ∧
    p = q * highPart q d p + (q-d) := by
  have hdv : q ∣ p+d := (ZMod.natCast_eq_zero_iff _ _).mp (by rw [Nat.cast_add, hm, neg_add_cancel])
  have hqp : 0 < q := by omega
  have he : q * ((p+d)/q) = p+d := Nat.mul_div_cancel' hdv
  have ha : 0 < (p+d)/q := Nat.div_pos (by omega) hqp
  have hb : p = q * highPart q d p + (q-d) := by
    unfold highPart
    rw [Nat.mul_sub, he, mul_one]
    omega
  have hl : highPart q d p ≤ q * highPart q d p := Nat.le_mul_of_pos_left _ hqp
  refine ⟨?_, by omega, hb⟩
  by_contra! h
  rw [show highPart q d p = 0 by omega, mul_zero] at hb
  omega

open LaneAG LaneAA.CubicRegroup

private lemma termBound {q p m n : ℕ} {t K z : ℝ}
    (hp : p.Prime) (hm : 0 < m) (hqm : q*m ≤ p)
    (hz : 0 < z) (hl : Real.log p ≤ 3*z)
    (ht : 1 < t) (hk : 0 ≤ K) (hbad : ¬ Safe n (Nat.digits 2 m)) :
    t^n * ((q.totient : ℝ) * (a p * Real.log p ^ 2)) ≤
      (3*z)^3 * charge t K m := by
  have ht0 := zero_lt_one.trans ht
  have hw : t^n ≤ cost t (Nat.digits 2 m) + K := by
    refine le_add_of_le_of_nonneg (le_of_not_gt fun he => hbad ?_) hk
    exact safe_of_cost ht _ (fun b hb => Nat.digits_lt_base (by decide) hb) n he
  have hl0 := Real.log_nonneg (by exact_mod_cast hp.one_lt.le : (1:ℝ) ≤ p)
  have hr : (q.totient : ℝ) / p ≤ 1 / (m : ℝ) := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hp.pos) (Nat.cast_pos.mpr hm), one_mul]
    exact_mod_cast (Nat.mul_le_mul_right m (Nat.totient_le q)).trans hqm
  calc
    _ = (Real.log p)^3 * (t^n * ((q.totient : ℝ) / p)) := by unfold a; ring
    _ ≤ (3*z)^3 * ((cost t (Nat.digits 2 m) + K) * (1 / m)) :=
      mul_le_mul (pow_le_pow_left₀ hl0 hl _)
        (mul_le_mul hw hr (by positivity) ((by positivity : (0:ℝ) ≤ t^n).trans hw))
        (by positivity) (by positivity)
    _ = _ := by unfold charge; ring

theorem finish (B : ℕ) (hB : 4096 ≤ B)
    (ha : ∀ n : ℕ, let q := 2^(n+3)
      ∃ d : ℕ, ∃ hd : Odd d, d ≤ 5 ∧
        (Real.log (Z q B))^3 / 64 <
          (q.totient : ℝ) * S₁ q (tailUnit n d hd) (Y q B) (Z q B ^ 3)) :
    type_of% @OMA.S_oeis_a350577.main := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  let D := 12*B^2
  obtain ⟨n,hn,t,K,ht,hk,hsum⟩ := chooseWidth D N (by unfold D; positivity)
  let q := 2^(n+3)
  have hq : 8 ≤ q := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ n+3)
  have hN : N < q := lt_trans (show N < n+3 by omega) (Nat.lt_two_pow_self)
  have hqY : (q : ℝ) ≤ Y q B := by
    unfold Y
    exact le_self_pow₀ (by exact_mod_cast (show 1 ≤ q by omega)) (by omega)
  have hx : Z q B ^ 3 ≤ ((2^(D*n) : ℕ) : ℝ) := by
    have hpow : (n+3)*B^2*3 ≤ D*n := by
      calc
        _ ≤ (4*n)*B^2*3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        _ = D*n := by unfold D; ring
    unfold Z q
    push_cast
    rw [← pow_mul, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by rwa [← Nat.mul_assoc])
  let z := Real.log (Z q B)
  have hz : 0 < z := by
    apply Real.log_pos
    exact one_lt_pow₀ (by exact_mod_cast (show 1 < q by omega)) (by positivity)
  have hx0 : 0 ≤ Z q B ^ 3 := by unfold Z; positivity
  obtain ⟨d,ho,hd,hmass⟩ := ha n
  have hd0 : 0 < d := by rcases ho with ⟨i,hi⟩; omega
  let S := (primes (Y q B) (Z q B ^ 3)).filter (fun p : ℕ => (p : ZMod q) = -(d : ZMod q))
  have hs : z^3/64 < (q.totient : ℝ) * (∑ p ∈ S, a p * Real.log p ^ 2) := by
    unfold S
    rw [sum_filter]
    simp only [S₁, tailVal] at hmass
    exact hmass
  have spec (p : ℕ) (hp : p ∈ S) :
      p.Prime ∧ q < p ∧ p ≤ 2^(D*n) ∧ Real.log p ≤ 3*z ∧
      0 < highPart q d p ∧ highPart q d p < p ∧
      p = q * highPart q d p + (q-d) := by
    obtain ⟨h,hm⟩ := mem_filter.mp hp
    obtain ⟨hp',hlo,hhi⟩ := (mem_primes hx0).mp h
    have hqp : q < p := by exact_mod_cast hqY.trans_lt hlo
    have hlog := Real.log_le_log (Nat.cast_pos.mpr hp'.pos) hhi
    rw [Real.log_pow, Nat.cast_ofNat] at hlog
    exact ⟨hp',hqp,by exact_mod_cast hhi.trans hx,hlog,high_spec (by omega) hd0 hqp hm⟩
  let f := highPart q d
  have hinj : Set.InjOn f (S : Set ℕ) := by
    intro p hp r hr h
    have h1 : p = q*f p+(q-d) := (spec p hp).2.2.2.2.2.2
    have h2 : r = q*f r+(q-d) := (spec r hr).2.2.2.2.2.2
    exact h1.trans (by rw [h]; exact h2.symm)
  have hsub : S.image f ⊆ range (2^(D*n)) := by
    intro m h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    obtain ⟨_,_,hpmax,_,_,hml,_⟩ := spec p hp
    exact mem_range.mpr (hml.trans_le hpmax)
  by_contra hnex
  have ht0 := zero_lt_one.trans ht
  have hupper : t^n * ((q.totient : ℝ) * (∑ p ∈ S, a p * Real.log p ^ 2)) ≤
      (3*z)^3 * (∑ m ∈ range (2^(D*n)), charge t K m) := by
    have hc := sum_le_sum_of_subset_of_nonneg hsub
      (f := charge t K) (fun i _ _ => charge_pos ht0 hk i)
    rw [sum_image hinj] at hc
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (by positivity))
    rw [mul_sum, mul_sum, mul_sum]
    apply sum_le_sum
    intro p hp
    obtain ⟨hpr,hqp,_,hl,hm,_,he⟩ := spec p hp
    refine termBound hpr hm (by unfold f; omega) hz hl ht hk ?_
    intro hsafe
    apply hnex
    refine ⟨p,⟨hpr,?_⟩,hN.trans hqp⟩
    rw [he]
    exact safeLow n _ d ho hd hsafe
  have hlo := mul_lt_mul_of_pos_left hs (pow_pos ht0 n)
  have hhi := mul_lt_mul_of_pos_left hsum (show 0 < (3*z)^3 by positivity)
  linarith only [hlo,hupper,hhi,mul_pos (pow_pos ht0 n) (pow_pos hz 3)]
end
end BalancedPrimes

theorem OMA.solution : type_of% @OMA.S_oeis_a350577.main := by
  have hb : 4096 ≤ LaneAG.rootThreshold := le_max_left _ _
  exact BalancedPrimes.finish LaneAG.rootThreshold hb
    (fun n => BalancedPrimes.abundant n LaneAG.rootThreshold le_rfl)
