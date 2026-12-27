import FormalConjectures.ErdosProblems.«838»
import Mathlib

/-!
# Erdős 838 (i) · 有限三元染色的单色团计数公式

记 L = log₂ n，m = ⌈n / 2^⌊√L⌋⌉（n ≥ 1）。对 m 个有序顶点的每个可实现三元染色 c，
分别统计两种颜色的非空单色团数 A(c)、B(c)，其中单点和两点在两边都计入。
取有限表中 A(c) B(c) 的最小值 T(m)。本文件证明 log f(n) ∼ log T(m)。

* `table_eq` 把 T(m) 对应到上、下凸链计数的乘积最小值 g(m)。
* `log2_g_sub_log2_f_div_sq_tendsto_zero` 通过拼接凸链和收缩点集控制
  log₂ g(n) − log₂ f(n)，其量级为 o(L²)。
* `scale_error` 通过倍增控制 log₂ g(n) − log₂ g(m)，其量级为 O(L^(3/2))。
* `log2_f_lower_bound` 的双计数下界使上述两个误差相对于 log₂ f(n) 都趋于零。


下面的几何、拼接、收缩和双计数引理改编自 Qin Zhao 的 JSP694
(Defs, Geometry, Comparison, ComparisonMain, ComparisonEnd 及 Main 的第 2 节)。
https://github.com/Drag0ndddd1118/jsp-000694-formalization/tree/1c3a5374356c07bbdb8499d75fa7e12dd324e2fb
改动包括使用上游定义、合并依赖、调整命名空间、删去无关章节并适配本题的 Lean 环境。
下文另证有限染色公式和相对误差估计。原项目的 NOTICE 如下。

JSP-000694 / Erdős Problem #838 — Lean 4 Formalization

Copyright 2026 Qin Zhao (Drag0ndddd1118)
Licensed under the Apache License, Version 2.0 (see LICENSE).

Mathematical solution reference:
- Will Howe (H0W4RD-dev), Grant Huffman (Ghuffy1), Jensen Kohlmeyer (JENW1N),
  and Liam Kruer (lkruer),
  "The minimum number of convex subsets of a planar point set",
  Version 1, 12 December 2026.
  Source: https://github.com/Ghuffy1/erdos-838
  Pinned commit: 8021edaff518f9d24e28f163fb4a5e6ed8c9c44e
  TheJustinSunPrize/awards PR: https://github.com/TheJustinSunPrize/awards/pull/5771

Prior results cited in the mathematical manuscript:
- C. Davis, "Counting chains improves the lower bound in the Erdős–Hammer problem",
  Theorem 1, 11 December 2026.
- Y. Hu, G. Shao, and G. Shen, "A new upper bound for the Erdős–Szekeres conjecture",
  arXiv:2611.29344v4 (2026).
- I. Csiszár, J. Körner, L. Lovász, K. Marton, and G. Simonyi,
  "Entropy splitting for antiblocking corners and perfect graphs",
  Combinatorica 10 (1990), 27–40.

Third-party statement definitions:
- FormalConjectures/ErdosProblems/838.lean
- FormalConjecturesForMathlib/Geometry/2d.lean
- FormalConjecturesForMathlib/Data/Set/Triplewise.lean
  Source: https://github.com/google-deepmind/formal-conjectures
  Authors: The Formal Conjectures Authors
  License: Apache License, Version 2.0
-/

open scoped EuclideanGeometry
open Filter Asymptotics EuclideanGeometry

namespace Chain838

theorem numConvexSubsets_eq_card_filter (P : Finset ℝ²) :
    Erdos838.numConvexSubsets P =
      open scoped Classical in
      (P.powerset.filter (fun S : Finset ℝ² ↦ ConvexIndep (S : Set ℝ²))).card := by
  classical
  unfold Erdos838.numConvexSubsets
  have hEq :
      {S : Finset ℝ² | S ⊆ P ∧ ConvexIndep (S : Set ℝ²)} =
        ((P.powerset.filter (fun S ↦ ConvexIndep (S : Set ℝ²)) : Finset (Finset ℝ²)) :
          Set (Finset ℝ²)) := by
    ext S
    simp [Finset.mem_powerset]
  rw [hEq, Set.ncard_coe_finset]

/- The 2D orientation determinant of `(p, q, r)`. -/
def orient (p q r : ℝ²) : ℝ :=
  (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)

theorem orient_eq_zero_of_collinear {p q r : ℝ²} (h : Collinear ℝ ({p, q, r} : Set ℝ²)) :
    orient p q r = 0 := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at h
  obtain ⟨p0, v, hv⟩ := h
  obtain ⟨tp, htp⟩ := hv p (by simp)
  obtain ⟨tq, htq⟩ := hv q (by simp)
  obtain ⟨tr, htr⟩ := hv r (by simp)
  have hp0 : p 0 = tp * v 0 + p0 0 := by simpa [vadd_eq_add] using congrArg (fun w : ℝ² ↦ w 0) htp
  have hp1 : p 1 = tp * v 1 + p0 1 := by simpa [vadd_eq_add] using congrArg (fun w : ℝ² ↦ w 1) htp
  have hq0 : q 0 = tq * v 0 + p0 0 := by simpa [vadd_eq_add] using congrArg (fun w : ℝ² ↦ w 0) htq
  have hq1 : q 1 = tq * v 1 + p0 1 := by simpa [vadd_eq_add] using congrArg (fun w : ℝ² ↦ w 1) htq
  have hr0 : r 0 = tr * v 0 + p0 0 := by simpa [vadd_eq_add] using congrArg (fun w : ℝ² ↦ w 0) htr
  have hr1 : r 1 = tr * v 1 + p0 1 := by simpa [vadd_eq_add] using congrArg (fun w : ℝ² ↦ w 1) htr
  unfold orient
  rw [hp0, hp1, hq0, hq1, hr0, hr1]
  ring

theorem not_collinear_of_orient_ne_zero {p q r : ℝ²} (h : orient p q r ≠ 0) :
    ¬ Collinear ℝ ({p, q, r} : Set ℝ²) :=
  fun hc ↦ h (orient_eq_zero_of_collinear hc)

/- A point on the standard parabola `t ↦ (t, t²)`. -/
noncomputable def parabolaPt (t : ℝ) : ℝ² :=
  WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![t, t ^ 2]

@[simp] theorem parabolaPt_zero (t : ℝ) : parabolaPt t 0 = t := rfl
@[simp] theorem parabolaPt_one (t : ℝ) : parabolaPt t 1 = t ^ 2 := rfl

theorem parabolaPt_injective : Function.Injective parabolaPt := by
  intro a b h
  have := congrArg (fun p : ℝ² ↦ p 0) h
  simpa using this

theorem orient_parabolaPt (a b c : ℝ) :
    orient (parabolaPt a) (parabolaPt b) (parabolaPt c) =
      (b - a) * (c - a) * (c - b) := by
  unfold orient
  simp only [parabolaPt_zero, parabolaPt_one]
  ring

/- `n` distinct points on the parabola `y = x²`. -/
noncomputable def parabolaSet (n : ℕ) : Finset ℝ² :=
  (Finset.range n).image (fun i : ℕ ↦ parabolaPt (i : ℝ))

theorem parabolaSet_card (n : ℕ) : (parabolaSet n).card = n := by
  unfold parabolaSet
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b h
    exact Nat.cast_injective (parabolaPt_injective h)

theorem parabolaSet_nonTrilinear (n : ℕ) : NonTrilinear (parabolaSet n : Set ℝ²) := by
  intro x hx y hy z hz hxy hyz hxz
  simp only [parabolaSet, Finset.mem_coe, Finset.mem_image, Finset.mem_range] at hx hy hz
  obtain ⟨a, _, rfl⟩ := hx
  obtain ⟨b, _, rfl⟩ := hy
  obtain ⟨c, _, rfl⟩ := hz
  have hab : (a : ℝ) ≠ (b : ℝ) := fun h ↦ hxy (by rw [h])
  have hbc : (b : ℝ) ≠ (c : ℝ) := fun h ↦ hyz (by rw [h])
  have hac : (a : ℝ) ≠ (c : ℝ) := fun h ↦ hxz (by rw [h])
  apply not_collinear_of_orient_ne_zero
  rw [orient_parabolaPt]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hac.symm))
    (sub_ne_zero.mpr hbc.symm)

/- The set minimized in `Erdos838.f n` is nonempty for every `n`. -/
theorem f_adm_nonempty (n : ℕ) :
    {m : ℕ | ∃ P : Finset ℝ², P.card = n ∧ NonTrilinear (P : Set ℝ²) ∧
      Erdos838.numConvexSubsets P = m}.Nonempty :=
  ⟨Erdos838.numConvexSubsets (parabolaSet n), parabolaSet n, parabolaSet_card n,
    parabolaSet_nonTrilinear n, rfl⟩

/- Every subset of size at most `2` is in convex position. -/
theorem convexIndep_of_card_le_two {S : Finset ℝ²} (hcard : S.card ≤ 2) :
    ConvexIndep (S : Set ℝ²) := by
  intro a ha hmem
  have hdiff : (S.erase a).card ≤ 1 := by
    have := Finset.card_erase_of_mem ha
    omega
  have hcoe : (S : Set ℝ²) \ {a} = ((S.erase a : Finset ℝ²) : Set ℝ²) := by
    ext x; simp [and_comm]
  rw [hcoe] at hmem
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdiff with h0 | h1
  · rw [Finset.card_eq_zero.mp h0] at hmem
    simp [convexHull_empty] at hmem
  · obtain ⟨b, hb⟩ := Finset.card_eq_one.mp h1
    rw [hb] at hmem
    simp only [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hmem
    have : b ∈ S.erase a := by rw [hb]; simp
    exact (Finset.mem_erase.mp this).1 hmem.symm

/- Any non-trilinear set of at least `2` points determines at least `4` convex subsets
(`∅`, two singletons, and one pair). -/
theorem four_le_numConvexSubsets {P : Finset ℝ²} (hcard : 2 ≤ P.card) :
    4 ≤ Erdos838.numConvexSubsets P := by
  classical
  rw [numConvexSubsets_eq_card_filter]
  obtain ⟨Q, hQP, hQcard⟩ := Finset.exists_subset_card_eq hcard
  have hsub : Q.powerset ⊆ P.powerset.filter (fun S ↦ ConvexIndep (S : Set ℝ²)) := by
    intro S hS
    rw [Finset.mem_powerset] at hS
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hS.trans hQP, convexIndep_of_card_le_two ((Finset.card_le_card hS).trans_eq hQcard)⟩
  calc 4 = 2 ^ 2 := by norm_num
    _ = Q.powerset.card := by simp [hQcard]
    _ ≤ (P.powerset.filter (fun S : Finset ℝ² ↦ ConvexIndep (S : Set ℝ²))).card :=
      Finset.card_le_card hsub

/- Sanity lower bound: `4 ≤ Erdos838.f n` for every `n ≥ 2` (rules out vacuous `sInf = 0`). -/
theorem four_le_f {n : ℕ} (hn : 2 ≤ n) : 4 ≤ Erdos838.f n := by
  obtain ⟨P, hcard, _, hm⟩ := Nat.sInf_mem (f_adm_nonempty n)
  rw [Erdos838.f, ← hm]
  exact four_le_numConvexSubsets (hcard ▸ hn)

theorem one_le_f (n : ℕ) : 1 ≤ Erdos838.f n := by
  classical
  obtain ⟨P, _, _, hm⟩ := Nat.sInf_mem (f_adm_nonempty n)
  rw [Erdos838.f, ← hm, numConvexSubsets_eq_card_filter]
  refine Finset.card_pos.mpr ⟨∅, ?_⟩
  simp [ConvexIndep]

end Chain838

section
open scoped EuclideanGeometry Finset
open EuclideanGeometry Finset

namespace Chain838

/- ### Orientation and collinearity -/

theorem orient_swap_23 (p q r : ℝ²) : orient p r q = -orient p q r := by
  unfold orient; ring

theorem orient_cycle (p q r : ℝ²) : orient q r p = orient p q r := by
  unfold orient; ring

theorem orient_self_12 (p r : ℝ²) : orient p p r = 0 := by
  unfold orient; ring

theorem orient_self_23 (p q : ℝ²) : orient p q q = 0 := by
  unfold orient; ring

theorem orient_self_13 (p q : ℝ²) : orient p q p = 0 := by
  unfold orient; ring

theorem orient_affine_comb {p q : ℝ²} {ι : Type*} (s : Finset ι) (w : ι → ℝ) (z : ι → ℝ²)
    (hsum : ∑ i ∈ s, w i = 1) :
    orient p q (∑ i ∈ s, w i • z i) = ∑ i ∈ s, w i * orient p q (z i) := by
  unfold orient
  have h0 : (∑ i ∈ s, w i • z i) 0 = ∑ i ∈ s, w i * z i 0 := by
    change (WithLp.ofLp (∑ i ∈ s, w i • z i)) 0 = ∑ i ∈ s, w i * z i 0
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp [PiLp.smul_apply]
  have h1 : (∑ i ∈ s, w i • z i) 1 = ∑ i ∈ s, w i * z i 1 := by
    change (WithLp.ofLp (∑ i ∈ s, w i • z i)) 1 = ∑ i ∈ s, w i * z i 1
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp [PiLp.smul_apply]
  rw [h0, h1]
  have hp0 : p 0 = ∑ i ∈ s, w i * p 0 := by rw [← Finset.sum_mul, hsum, one_mul]
  have hp1 : p 1 = ∑ i ∈ s, w i * p 1 := by rw [← Finset.sum_mul, hsum, one_mul]
  conv_lhs =>
    arg 1; arg 2; arg 2; rw [hp1]
  conv_lhs =>
    arg 2; arg 2; arg 2; rw [hp0]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

theorem orient_pos_of_mem_convexHull {p q a : ℝ²} {S : Set ℝ²}
    (h : ∀ z ∈ S, 0 < orient p q z) (ha : a ∈ convexHull ℝ S) :
    0 < orient p q a := by
  rw [_root_.convexHull_eq] at ha
  obtain ⟨ι, t, w, z, hw_nn, hw_sum, hz_mem, rfl⟩ := ha
  rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum, orient_affine_comb t w z hw_sum]
  have hne : t.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    simp [h0] at hw_sum
  have hpos_ex : ∃ i ∈ t, 0 < w i := by
    by_contra hall
    push Not at hall
    have : ∑ i ∈ t, w i ≤ 0 := Finset.sum_nonpos hall
    linarith
  obtain ⟨i0, hi0, hwi0⟩ := hpos_ex
  exact Finset.sum_pos' (fun i hi ↦ mul_nonneg (hw_nn i hi) (h (z i) (hz_mem i hi)).le)
    ⟨i0, hi0, mul_pos hwi0 (h (z i0) (hz_mem i0 hi0))⟩

theorem orient_neg_of_mem_convexHull {p q a : ℝ²} {S : Set ℝ²}
    (h : ∀ z ∈ S, orient p q z < 0) (ha : a ∈ convexHull ℝ S) :
    orient p q a < 0 := by
  have h' : ∀ z ∈ S, 0 < orient q p z := fun z hz ↦ by
    have : orient q p z = -orient p q z := by unfold orient; ring
    linarith [h z hz]
  have := orient_pos_of_mem_convexHull h' ha
  have hswap : orient q p a = -orient p q a := by unfold orient; ring
  linarith

theorem orient_nonneg_of_mem_convexHull {p q a : ℝ²} {S : Set ℝ²}
    (h : ∀ z ∈ S, 0 ≤ orient p q z) (ha : a ∈ convexHull ℝ S) :
    0 ≤ orient p q a := by
  rw [_root_.convexHull_eq] at ha
  obtain ⟨ι, t, w, z, hw_nn, hw_sum, hz_mem, rfl⟩ := ha
  rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum, orient_affine_comb t w z hw_sum]
  exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw_nn i hi) (h (z i) (hz_mem i hi))

theorem orient_nonpos_of_mem_convexHull {p q a : ℝ²} {S : Set ℝ²}
    (h : ∀ z ∈ S, orient p q z ≤ 0) (ha : a ∈ convexHull ℝ S) :
    orient p q a ≤ 0 := by
  have h' : ∀ z ∈ S, 0 ≤ orient q p z := fun z hz ↦ by
    have : orient q p z = -orient p q z := by unfold orient; ring
    linarith [h z hz]
  have := orient_nonneg_of_mem_convexHull h' ha
  have hswap : orient q p a = -orient p q a := by unfold orient; ring
  linarith

/- Helper to construct a point in `ℝ²` from coordinates. -/
noncomputable def mkPt (x y : ℝ) : ℝ² :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

@[simp] theorem mkPt_zero (x y : ℝ) : mkPt x y 0 = x := rfl
@[simp] theorem mkPt_one (x y : ℝ) : mkPt x y 1 = y := rfl

theorem pt_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/- Converse of `orient_eq_zero_of_collinear`. -/
theorem collinear_of_orient_eq_zero {p q r : ℝ²} (h : orient p q r = 0) :
    Collinear ℝ ({p, q, r} : Set ℝ²) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  by_cases hpq : p = q
  · subst hpq
    refine ⟨p, r - p, ?_⟩
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp [vadd_eq_add]⟩
  · refine ⟨p, q - p, ?_⟩
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | hx
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp [vadd_eq_add]⟩
    · subst hx
      by_cases hdx : q 0 - p 0 ≠ 0
      · refine ⟨(x 0 - p 0) / (q 0 - p 0), ?_⟩
        apply pt_ext
        · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          field_simp [hdx]; ring
        · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          unfold orient at h
          field_simp [hdx]; linarith
      · push Not at hdx
        have hdy : q 1 - p 1 ≠ 0 := by
          intro h0; apply hpq; apply pt_ext <;> linarith
        refine ⟨(x 1 - p 1) / (q 1 - p 1), ?_⟩
        apply pt_ext
        · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          unfold orient at h
          field_simp [hdy]; linarith
        · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          field_simp [hdy]; ring

/- ### Slope and distinct x-coordinates -/

/- All points of `P` have distinct x-coordinates. -/
def IsDistinctX (P : Finset ℝ²) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, p 0 = q 0 → p = q

/- Slope of the segment joining `p` and `q`. -/
noncomputable def slope (p q : ℝ²) : ℝ :=
  (q 1 - p 1) / (q 0 - p 0)

theorem orient_eq_mul_slope_sub {p q r : ℝ²} (hpq : p 0 < q 0) (hqr : q 0 < r 0) :
    orient p q r = (q 0 - p 0) * (r 0 - q 0) * (slope q r - slope p q) := by
  unfold orient slope
  have h1 : q 0 - p 0 ≠ 0 := by linarith
  have h2 : r 0 - q 0 ≠ 0 := by linarith
  field_simp [h1, h2]
  ring

theorem orient_lt_zero_iff_slope_lt {p q r : ℝ²} (hpq : p 0 < q 0) (hqr : q 0 < r 0) :
    orient p q r < 0 ↔ slope q r < slope p q := by
  rw [orient_eq_mul_slope_sub hpq hqr]
  have hpos : 0 < (q 0 - p 0) * (r 0 - q 0) := mul_pos (sub_pos.mpr hpq) (sub_pos.mpr hqr)
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

theorem orient_pos_iff_slope_lt {p q r : ℝ²} (hpq : p 0 < q 0) (hqr : q 0 < r 0) :
    0 < orient p q r ↔ slope p q < slope q r := by
  rw [orient_eq_mul_slope_sub hpq hqr]
  have hpos : 0 < (q 0 - p 0) * (r 0 - q 0) := mul_pos (sub_pos.mpr hpq) (sub_pos.mpr hqr)
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/- Slope of a chord `p, r` lies strictly between slopes of `p, q` and `q, r`. -/
theorem slope_between_of_orient_lt_zero {p q r : ℝ²} (hpq : p 0 < q 0) (hqr : q 0 < r 0)
    (h : orient p q r < 0) :
    slope q r < slope p r ∧ slope p r < slope p q := by
  have h1 : slope q r < slope p q := (orient_lt_zero_iff_slope_lt hpq hqr).mp h
  have hd1 : 0 < q 0 - p 0 := sub_pos.mpr hpq
  have hd2 : 0 < r 0 - q 0 := sub_pos.mpr hqr
  have hd : 0 < r 0 - p 0 := by linarith
  have havg : slope p r =
      ((q 0 - p 0) * slope p q + (r 0 - q 0) * slope q r) / (r 0 - p 0) := by
    unfold slope
    field_simp [hd1.ne', hd2.ne', hd.ne']
    ring
  rw [havg]
  constructor
  · rw [lt_div_iff₀ hd]; nlinarith
  · rw [div_lt_iff₀ hd]; nlinarith

theorem slope_between_of_orient_pos {p q r : ℝ²} (hpq : p 0 < q 0) (hqr : q 0 < r 0)
    (h : 0 < orient p q r) :
    slope p q < slope p r ∧ slope p r < slope q r := by
  have h1 : slope p q < slope q r := (orient_pos_iff_slope_lt hpq hqr).mp h
  have hd1 : 0 < q 0 - p 0 := sub_pos.mpr hpq
  have hd2 : 0 < r 0 - q 0 := sub_pos.mpr hqr
  have hd : 0 < r 0 - p 0 := by linarith
  have havg : slope p r =
      ((q 0 - p 0) * slope p q + (r 0 - q 0) * slope q r) / (r 0 - p 0) := by
    unfold slope
    field_simp [hd1.ne', hd2.ne', hd.ne']
    ring
  rw [havg]
  constructor
  · rw [lt_div_iff₀ hd]; nlinarith
  · rw [div_lt_iff₀ hd]; nlinarith

/- Linear shear `(x, y) ↦ (x + t * y, y)` as an `ℝ`-linear equivalence. -/
noncomputable def shearEquiv (t : ℝ) : ℝ² ≃ₗ[ℝ] ℝ² where
  toFun p := mkPt (p 0 + t * p 1) (p 1)
  invFun p := mkPt (p 0 - t * p 1) (p 1)
  left_inv p := by apply pt_ext <;> simp
  right_inv p := by apply pt_ext <;> simp
  map_add' p q := by apply pt_ext <;> simp <;> ring
  map_smul' c p := by apply pt_ext <;> simp <;> ring

theorem shearEquiv_orient (t : ℝ) (p q r : ℝ²) :
    orient (shearEquiv t p) (shearEquiv t q) (shearEquiv t r) = orient p q r := by
  unfold orient shearEquiv
  simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, mkPt_zero, mkPt_one]
  ring

theorem shearEquiv_convexIndep (t : ℝ) (S : Set ℝ²) :
    ConvexIndep (shearEquiv t '' S) ↔ ConvexIndep S := by
  let L : ℝ² →ₗ[ℝ] ℝ² := (shearEquiv t).toLinearMap
  have hinj : Function.Injective L := (shearEquiv t).injective
  have hcoe_eq : (shearEquiv t : ℝ² → ℝ²) = (L : ℝ² → ℝ²) := rfl
  constructor
  · intro h a ha hmem
    apply h (L a) ⟨a, ha, rfl⟩
    have hdiff : L '' (S \ {a}) = (L '' S) \ {L a} := by
      ext x; constructor
      · rintro ⟨y, ⟨hyS, hya⟩, rfl⟩
        exact ⟨⟨y, hyS, rfl⟩, fun hEq ↦ hya (hinj hEq)⟩
      · rintro ⟨⟨y, hyS, rfl⟩, hne⟩
        exact ⟨y, ⟨hyS, fun hEq ↦ hne (by simp [Set.mem_singleton_iff.mp hEq])⟩, rfl⟩
    change L a ∈ convexHull ℝ ((L '' S) \ {L a})
    rw [← hdiff, ← LinearMap.image_convexHull]
    exact ⟨a, hmem, rfl⟩
  · intro h x hx hmem
    obtain ⟨a, ha, rfl⟩ := hx
    apply h a ha
    have hdiff : L '' (S \ {a}) = (L '' S) \ {L a} := by
      ext y; constructor
      · rintro ⟨z, ⟨hzS, hza⟩, rfl⟩
        exact ⟨⟨z, hzS, rfl⟩, fun hEq ↦ hza (hinj hEq)⟩
      · rintro ⟨⟨z, hzS, rfl⟩, hne⟩
        exact ⟨z, ⟨hzS, fun hEq ↦ hne (by simp [Set.mem_singleton_iff.mp hEq])⟩, rfl⟩
    change L a ∈ convexHull ℝ ((L '' S) \ {L a}) at hmem
    rw [← hdiff, ← LinearMap.image_convexHull] at hmem
    obtain ⟨b, hb, hba⟩ := hmem
    have : b = a := hinj hba
    exact this ▸ hb

theorem shearEquiv_nonTrilinear (t : ℝ) (A : Set ℝ²) :
    NonTrilinear (shearEquiv t '' A) ↔ NonTrilinear A := by
  have hinj : Function.Injective (shearEquiv t) := (shearEquiv t).injective
  constructor
  · intro h x hx y hy z hz hxy hyz hxz hc
    apply h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
      (fun e ↦ hxy (hinj e)) (fun e ↦ hyz (hinj e)) (fun e ↦ hxz (hinj e))
    exact collinear_of_orient_eq_zero (by rw [shearEquiv_orient]; exact orient_eq_zero_of_collinear hc)
  · intro h x hx y hy z hz hxy hyz hxz hc
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    obtain ⟨z', hz', rfl⟩ := hz
    apply h hx' hy' hz' (fun e ↦ hxy (by rw [e])) (fun e ↦ hyz (by rw [e]))
      (fun e ↦ hxz (by rw [e]))
    exact collinear_of_orient_eq_zero (by rw [← shearEquiv_orient t]; exact orient_eq_zero_of_collinear hc)

/- For any finite set `P ⊆ ℝ²`, there is a linear shear making all x-coordinates distinct. -/
theorem exists_distinct_x_shear (P : Finset ℝ²) :
    ∃ t : ℝ, IsDistinctX (P.image (shearEquiv t)) := by
  classical
  let bad : Finset ℝ := (P.offDiag).image fun pq ↦
    if pq.1 1 = pq.2 1 then 0 else -(pq.1 0 - pq.2 0) / (pq.1 1 - pq.2 1)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨t, ?_⟩
  intro a ha b hb hab
  simp only [Finset.mem_image] at ha hb
  obtain ⟨p, hp, rfl⟩ := ha
  obtain ⟨q, hq, rfl⟩ := hb
  by_contra hne
  have hpq : p ≠ q := fun e ↦ hne (by rw [e])
  simp only [shearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, mkPt_zero] at hab
  by_cases hy : p 1 = q 1
  · have hx : p 0 = q 0 := by rw [hy] at hab; linarith
    exact hpq (pt_ext hx hy)
  · have hdy : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr hy
    have hteq : t = -(p 0 - q 0) / (p 1 - q 1) := by
      field_simp [hdy]; linarith
    apply ht
    rw [hteq]
    exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩, by simp [hy]⟩

theorem shearEquiv_numConvexSubsets (t : ℝ) (P : Finset ℝ²) :
    Erdos838.numConvexSubsets (P.image (shearEquiv t)) = Erdos838.numConvexSubsets P := by
  classical
  rw [numConvexSubsets_eq_card_filter, numConvexSubsets_eq_card_filter]
  let φ : Finset ℝ² → Finset ℝ² := fun S ↦ S.image (shearEquiv t)
  have hφ_inj : Function.Injective φ := Finset.image_injective (shearEquiv t).injective
  refine Finset.card_bij (fun S _ ↦ S.image (shearEquiv t).symm) ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (hS.1 hy)
      simpa using hz
    · have hcoe : ((S.image (shearEquiv t).symm : Finset ℝ²) : Set ℝ²) =
          (shearEquiv t).symm '' (S : Set ℝ²) := by simp
      rw [hcoe]
      have hconv := (shearEquiv_convexIndep t ((shearEquiv t).symm '' (S : Set ℝ²))).mp
      apply hconv
      have himg : (shearEquiv t) '' ((shearEquiv t).symm '' (S : Set ℝ²)) = (S : Set ℝ²) := by
        ext x; simp
      rw [himg]; exact hS.2
  · intro S1 _ S2 _ hEq
    exact Finset.image_injective (shearEquiv t).symm.injective hEq
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powerset] at hT
    refine ⟨T.image (shearEquiv t), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.image_subset_image hT.1, ?_⟩
      have hcoe : ((T.image (shearEquiv t) : Finset ℝ²) : Set ℝ²) =
          (shearEquiv t) '' (T : Set ℝ²) := by simp
      rw [hcoe]
      exact (shearEquiv_convexIndep t (T : Set ℝ²)).mpr hT.2
    · ext x; simp

/- ### Caps, cups, and the directional product minimum `g(n)` -/

/- `S` is a cap (strictly decreasing successive slopes in increasing `x` order).
Empty sets, singletons, and pairs are trivially caps. -/
def IsCap (S : Finset ℝ²) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p 0 < q 0 → q 0 < r 0 → orient p q r < 0

/- `S` is a cup (strictly increasing successive slopes in increasing `x` order).
Empty sets, singletons, and pairs are trivially cups. -/
def IsCup (S : Finset ℝ²) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p 0 < q 0 → q 0 < r 0 → 0 < orient p q r

/- Number of nonempty caps contained in `P`. -/
noncomputable def capCount (P : Finset ℝ²) : ℕ :=
  open scoped Classical in
  (P.powerset.filter (fun S : Finset ℝ² ↦ S.Nonempty ∧ IsCap S)).card

/- Number of nonempty cups contained in `P`. -/
noncomputable def cupCount (P : Finset ℝ²) : ℕ :=
  open scoped Classical in
  (P.powerset.filter (fun S : Finset ℝ² ↦ S.Nonempty ∧ IsCup S)).card

theorem one_le_capCount {P : Finset ℝ²} (hP : P.Nonempty) : 1 ≤ capCount P := by
  classical
  obtain ⟨p, hp⟩ := hP
  unfold capCount
  refine Finset.card_pos.mpr ⟨{p}, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff]
  refine ⟨hp, Finset.singleton_nonempty p, ?_⟩
  intro a ha b hb _ _ hab _
  simp only [Finset.mem_singleton] at ha hb
  subst ha; subst hb; exact absurd hab (lt_irrefl _)

theorem one_le_cupCount {P : Finset ℝ²} (hP : P.Nonempty) : 1 ≤ cupCount P := by
  classical
  obtain ⟨p, hp⟩ := hP
  unfold cupCount
  refine Finset.card_pos.mpr ⟨{p}, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff]
  refine ⟨hp, Finset.singleton_nonempty p, ?_⟩
  intro a ha b hb _ _ hab _
  simp only [Finset.mem_singleton] at ha hb
  subst ha; subst hb; exact absurd hab (lt_irrefl _)

theorem capCount_mono {Q P : Finset ℝ²} (h : Q ⊆ P) : capCount Q ≤ capCount P := by
  classical
  unfold capCount
  refine Finset.card_le_card fun S hS ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
  exact ⟨hS.1.trans h, hS.2⟩

theorem cupCount_mono {Q P : Finset ℝ²} (h : Q ⊆ P) : cupCount Q ≤ cupCount P := by
  classical
  unfold cupCount
  refine Finset.card_le_card fun S hS ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
  exact ⟨hS.1.trans h, hS.2⟩


/- `f_plus n = Erdos838.f n - 1`, counting nonempty convex subsets. -/
noncomputable def f_plus (n : ℕ) : ℕ := Erdos838.f n - 1

/- `g n = min_{|P| = n} capCount P * cupCount P` over non-trilinear distinct-x sets. -/
noncomputable def g (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ P : Finset ℝ², P.card = n ∧ NonTrilinear (P : Set ℝ²) ∧
    IsDistinctX P ∧ capCount P * cupCount P = m}

theorem parabolaSet_isDistinctX (n : ℕ) : IsDistinctX (parabolaSet n) := by
  intro p hp q hq h0
  simp only [parabolaSet, Finset.mem_image, Finset.mem_range] at hp hq
  obtain ⟨a, _, rfl⟩ := hp
  obtain ⟨b, _, rfl⟩ := hq
  simp only [parabolaPt_zero] at h0
  rw [h0]

theorem g_adm_nonempty (n : ℕ) :
    {m : ℕ | ∃ P : Finset ℝ², P.card = n ∧ NonTrilinear (P : Set ℝ²) ∧
      IsDistinctX P ∧ capCount P * cupCount P = m}.Nonempty :=
  ⟨capCount (parabolaSet n) * cupCount (parabolaSet n),
    parabolaSet n, parabolaSet_card n, parabolaSet_nonTrilinear n,
    parabolaSet_isDistinctX n, rfl⟩

theorem g_le {n : ℕ} {P : Finset ℝ²} (hcard : P.card = n)
    (hP : NonTrilinear (P : Set ℝ²)) (hdx : IsDistinctX P) :
    g n ≤ capCount P * cupCount P :=
  Nat.sInf_le ⟨P, hcard, hP, hdx, rfl⟩

theorem one_le_g {n : ℕ} (hn : 1 ≤ n) : 1 ≤ g n := by
  obtain ⟨P, hcard, _, _, hm⟩ := Nat.sInf_mem (g_adm_nonempty n)
  rw [g, ← hm]
  have hne : P.Nonempty := Finset.card_pos.mp (by omega)
  exact Nat.mul_le_mul (one_le_capCount hne) (one_le_cupCount hne)

theorem g_mono : Monotone g := by
  intro m n hmn
  obtain ⟨P, hcard, hnt, hdx, hm⟩ := Nat.sInf_mem (g_adm_nonempty n)
  obtain ⟨Q, hQP, hQcard⟩ := Finset.exists_subset_card_eq (hcard ▸ hmn)
  have hQnt : NonTrilinear (Q : Set ℝ²) := fun x hx y hy z hz ↦
    hnt (Finset.mem_coe.mpr (hQP (Finset.mem_coe.mp hx)))
        (Finset.mem_coe.mpr (hQP (Finset.mem_coe.mp hy)))
        (Finset.mem_coe.mpr (hQP (Finset.mem_coe.mp hz)))
  have hQdx : IsDistinctX Q := fun p hp q hq ↦ hdx p (hQP hp) q (hQP hq)
  calc g m ≤ capCount Q * cupCount Q := g_le hQcard hQnt hQdx
    _ ≤ capCount P * cupCount P := Nat.mul_le_mul (capCount_mono hQP) (cupCount_mono hQP)
    _ = g n := hm

/- ### Convex independence of caps, cups, and cap–cup unions -/

/- Any cap with distinct x-coordinates is in convex position. -/
theorem cap_convexIndep {S : Finset ℝ²} (hdx : IsDistinctX S) (hcap : IsCap S) :
    ConvexIndep (S : Set ℝ²) := by
  intro a ha hmem
  by_cases hcard : S.card ≤ 2
  · exact convexIndep_of_card_le_two hcard a ha hmem
  -- Split S \ {a} into left (x < a 0) and right (x > a 0).
  let L := S.filter (fun z ↦ z 0 < a 0)
  let R := S.filter (fun z ↦ a 0 < z 0)
  have hdisj : ∀ z ∈ (S : Set ℝ²) \ {a}, z 0 < a 0 ∨ a 0 < z 0 := by
    intro z ⟨hzS, hza⟩
    rcases lt_trichotomy (z 0) (a 0) with h | h | h
    · exact Or.inl h
    · exact absurd (hdx z hzS a ha h) hza
    · exact Or.inr h
  by_cases hL : L.Nonempty
  · by_cases hR : R.Nonempty
    · obtain ⟨p, hp, hp_max⟩ := Finset.exists_max_image L (fun z ↦ z 0) hL
      obtain ⟨q, hq, hq_min⟩ := Finset.exists_min_image R (fun z ↦ z 0) hR
      have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
      have hqS : q ∈ S := (Finset.mem_filter.mp hq).1
      have hpa : p 0 < a 0 := (Finset.mem_filter.mp hp).2
      have haq : a 0 < q 0 := (Finset.mem_filter.mp hq).2
      -- p, a, q gives orient p a q < 0, hence orient p q a > 0.
      have ha_pos : 0 < orient p q a := by
        have := hcap p hpS a ha q hqS hpa haq
        have hswap : orient p q a = -orient p a q := by unfold orient; ring
        linarith
      -- Every other point z ∈ S \ {a} satisfies orient p q z ≤ 0.
      have hother : ∀ z ∈ (S : Set ℝ²) \ {a}, orient p q z ≤ 0 := by
        intro z hz
        rcases hdisj z hz with hzl | hzr
        · have hzL : z ∈ L := Finset.mem_filter.mpr ⟨hz.1, hzl⟩
          rcases eq_or_lt_of_le (hp_max z hzL) with hzx | hzx
          · have hzp : z = p := hdx z hz.1 p hpS hzx
            rw [hzp, orient_self_13]
          · have := hcap z hz.1 p hpS q hqS hzx (hpa.trans haq)
            have hcyc : orient p q z = orient z p q := by unfold orient; ring
            linarith
        · have hzR : z ∈ R := Finset.mem_filter.mpr ⟨hz.1, hzr⟩
          rcases eq_or_lt_of_le (hq_min z hzR) with hzx | hzx
          · have hzq : z = q := hdx z hz.1 q hqS hzx.symm
            rw [hzq, orient_self_23]
          · exact (hcap p hpS q hqS z hz.1 (hpa.trans haq) hzx).le
      have := orient_nonpos_of_mem_convexHull hother hmem
      linarith
    · -- No point to the right of a: a has strictly largest x-coord.
      rw [Finset.not_nonempty_iff_eq_empty] at hR
      have hle : ∀ z ∈ (S : Set ℝ²) \ {a}, z 0 < a 0 := by
        intro z hz
        rcases hdisj z hz with h | h
        · exact h
        · have : z ∈ R := Finset.mem_filter.mpr ⟨hz.1, h⟩
          simp [hR] at this
      have haff : ∀ z ∈ convexHull ℝ ((S : Set ℝ²) \ {a}), z 0 < a 0 := by
        intro z hz
        rw [_root_.convexHull_eq] at hz
        obtain ⟨ι, t, w, u, hw_nn, hw_sum, hu_mem, rfl⟩ := hz
        rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum]
        have h0 : (∑ i ∈ t, w i • u i) 0 = ∑ i ∈ t, w i * u i 0 := by
          change (WithLp.ofLp (∑ i ∈ t, w i • u i)) 0 = ∑ i ∈ t, w i * u i 0
          rw [WithLp.ofLp_sum, Finset.sum_apply]
          simp [PiLp.smul_apply]
        rw [h0]
        have hpos_ex : ∃ i ∈ t, 0 < w i := by
          by_contra hall; push Not at hall
          linarith [Finset.sum_nonpos hall]
        obtain ⟨i0, hi0, hwi0⟩ := hpos_ex
        calc ∑ i ∈ t, w i * u i 0
            < ∑ i ∈ t, w i * a 0 :=
              Finset.sum_lt_sum (fun i hi ↦ mul_le_mul_of_nonneg_left (hle (u i) (hu_mem i hi)).le (hw_nn i hi))
                ⟨i0, hi0, mul_lt_mul_of_pos_left (hle (u i0) (hu_mem i0 hi0)) hwi0⟩
          _ = a 0 := by rw [← Finset.sum_mul, hw_sum, one_mul]
      exact (lt_irrefl (a 0)) (haff a hmem)
  · -- No point to the left of a: a has strictly smallest x-coord.
    rw [Finset.not_nonempty_iff_eq_empty] at hL
    have hgt : ∀ z ∈ (S : Set ℝ²) \ {a}, a 0 < z 0 := by
      intro z hz
      rcases hdisj z hz with h | h
      · have : z ∈ L := Finset.mem_filter.mpr ⟨hz.1, h⟩
        simp [hL] at this
      · exact h
    have haff : ∀ z ∈ convexHull ℝ ((S : Set ℝ²) \ {a}), a 0 < z 0 := by
      intro z hz
      rw [_root_.convexHull_eq] at hz
      obtain ⟨ι, t, w, u, hw_nn, hw_sum, hu_mem, rfl⟩ := hz
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum]
      have h0 : (∑ i ∈ t, w i • u i) 0 = ∑ i ∈ t, w i * u i 0 := by
        change (WithLp.ofLp (∑ i ∈ t, w i • u i)) 0 = ∑ i ∈ t, w i * u i 0
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        simp [PiLp.smul_apply]
      rw [h0]
      have hpos_ex : ∃ i ∈ t, 0 < w i := by
        by_contra hall; push Not at hall
        linarith [Finset.sum_nonpos hall]
      obtain ⟨i0, hi0, hwi0⟩ := hpos_ex
      calc a 0 = ∑ i ∈ t, w i * a 0 := by rw [← Finset.sum_mul, hw_sum, one_mul]
        _ < ∑ i ∈ t, w i * u i 0 :=
            Finset.sum_lt_sum (fun i hi ↦ mul_le_mul_of_nonneg_left (hgt (u i) (hu_mem i hi)).le (hw_nn i hi))
              ⟨i0, hi0, mul_lt_mul_of_pos_left (hgt (u i0) (hu_mem i0 hi0)) hwi0⟩
    exact (lt_irrefl (a 0)) (haff a hmem)

/- Vertical reflection `(x, y) ↦ (x, -y)`. -/
noncomputable def vflip : ℝ² ≃ₗ[ℝ] ℝ² where
  toFun p := mkPt (p 0) (-p 1)
  invFun p := mkPt (p 0) (-p 1)
  left_inv p := by apply pt_ext <;> simp
  right_inv p := by apply pt_ext <;> simp
  map_add' p q := by apply pt_ext <;> simp <;> ring
  map_smul' c p := by apply pt_ext <;> simp

theorem vflip_orient (p q r : ℝ²) :
    orient (vflip p) (vflip q) (vflip r) = -orient p q r := by
  unfold orient vflip
  simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, mkPt_zero, mkPt_one]
  ring

theorem vflip_isCap_of_isCup {S : Finset ℝ²} (hcup : IsCup S) :
    IsCap (S.image vflip) := by
  intro p hp q hq r hr hpq hqr
  obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hr
  rw [vflip_orient]
  linarith [hcup p' hp' q' hq' r' hr' hpq hqr]

theorem vflip_isCup_of_isCap {S : Finset ℝ²} (hcap : IsCap S) :
    IsCup (S.image vflip) := by
  intro p hp q hq r hr hpq hqr
  obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hr
  rw [vflip_orient]
  linarith [hcap p' hp' q' hq' r' hr' hpq hqr]

theorem vflip_convexIndep (S : Set ℝ²) :
    ConvexIndep (vflip '' S) ↔ ConvexIndep S := by
  let L : ℝ² →ₗ[ℝ] ℝ² := vflip.toLinearMap
  have hinj : Function.Injective L := vflip.injective
  constructor
  · intro h a ha hmem
    apply h (L a) ⟨a, ha, rfl⟩
    have hdiff : L '' (S \ {a}) = (L '' S) \ {L a} := by
      ext x; constructor
      · rintro ⟨y, ⟨hyS, hya⟩, rfl⟩; exact ⟨⟨y, hyS, rfl⟩, fun e ↦ hya (hinj e)⟩
      · rintro ⟨⟨y, hyS, rfl⟩, hne⟩; exact ⟨y, ⟨hyS, fun e ↦ hne (by simp [Set.mem_singleton_iff.mp e])⟩, rfl⟩
    change L a ∈ convexHull ℝ ((L '' S) \ {L a})
    rw [← hdiff, ← LinearMap.image_convexHull]
    exact ⟨a, hmem, rfl⟩
  · intro h x hx hmem
    obtain ⟨a, ha, rfl⟩ := hx
    apply h a ha
    have hdiff : L '' (S \ {a}) = (L '' S) \ {L a} := by
      ext y; constructor
      · rintro ⟨z, ⟨hzS, hza⟩, rfl⟩; exact ⟨⟨z, hzS, rfl⟩, fun e ↦ hza (hinj e)⟩
      · rintro ⟨⟨z, hzS, rfl⟩, hne⟩; exact ⟨z, ⟨hzS, fun e ↦ hne (by simp [Set.mem_singleton_iff.mp e])⟩, rfl⟩
    change L a ∈ convexHull ℝ ((L '' S) \ {L a}) at hmem
    rw [← hdiff, ← LinearMap.image_convexHull] at hmem
    obtain ⟨b, hb, hba⟩ := hmem
    exact (hinj hba) ▸ hb

theorem cup_convexIndep {S : Finset ℝ²} (hdx : IsDistinctX S) (hcup : IsCup S) :
    ConvexIndep (S : Set ℝ²) := by
  have hdx' : IsDistinctX (S.image vflip) := by
    intro a ha b hb hab
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
    have : p = q := hdx p hp q hq hab
    rw [this]
  have hcap' : IsCap (S.image vflip) := vflip_isCap_of_isCup hcup
  have := cap_convexIndep hdx' hcap'
  have hcoe : ((S.image vflip : Finset ℝ²) : Set ℝ²) = vflip '' (S : Set ℝ²) := by simp
  rw [hcoe] at this
  exact (vflip_convexIndep (S : Set ℝ²)).mp this

/- ### Decomposition of a nonempty convex-independent set into (upper cap, lower cup) -/

/- Any nonempty convex-independent subset `S` of a non-trilinear distinct-x set `P`
splits into an upper cap and lower cup sharing the leftmost and rightmost vertices. -/
theorem convexIndep_upper_isCap {S : Finset ℝ²} (hdx : IsDistinctX S)
    (hnt : NonTrilinear (S : Set ℝ²)) (hconv : ConvexIndep (S : Set ℝ²))
    {p q : ℝ²} (hp : p ∈ S) (hq : q ∈ S)
    (hp_min : ∀ z ∈ S, p 0 ≤ z 0) (hq_max : ∀ z ∈ S, z 0 ≤ q 0) :
    IsCap (S.filter (fun z ↦ 0 ≤ orient p q z)) := by
  intro a ha b hb c hc hab hbc
  have haS : a ∈ S := (Finset.mem_filter.mp ha).1
  have hbS : b ∈ S := (Finset.mem_filter.mp hb).1
  have hcS : c ∈ S := (Finset.mem_filter.mp hc).1
  have hao : 0 ≤ orient p q a := (Finset.mem_filter.mp ha).2
  have hbo : 0 ≤ orient p q b := (Finset.mem_filter.mp hb).2
  have hco : 0 ≤ orient p q c := (Finset.mem_filter.mp hc).2
  have hne_ab : a ≠ b := fun e ↦ (lt_irrefl _) (e ▸ hab)
  have hne_bc : b ≠ c := fun e ↦ (lt_irrefl _) (e ▸ hbc)
  have hne_ac : a ≠ c := fun e ↦ (lt_irrefl _) (e ▸ (hab.trans hbc))
  have hor_ne : orient a b c ≠ 0 :=
    fun hz ↦ hnt haS hbS hcS hne_ab hne_bc hne_ac (collinear_of_orient_eq_zero hz)
  rcases lt_or_gt_of_ne hor_ne with hlt | hgt
  · exact hlt
  · exfalso
    -- If orient a b c > 0, then b lies strictly below segment ac, hence inside triangle/quad with p, q?
    -- Actually in the upper hull above line pq, b is strictly below line ac while above line pq!
    -- Explicitly b is a convex combination of {a, c, p, q} (in fact of {a, c, p} or {a, c, q}).
    have hpa : p 0 ≤ a 0 := hp_min a haS
    have hcq : c 0 ≤ q 0 := hq_max c hcS
    have hpq_lt : p 0 < q 0 := by linarith
    -- Compute height of b above line ac: d = orient a c b < 0.
    -- And height of b above line pq: orient p q b ≥ 0.
    -- Express b in the convex hull of {p, q, a, c} \ {b} directly!
    -- Pick u := (c 0 - b 0) / (c 0 - a 0) ∈ (0, 1); m := u • a + (1 - u) • c has m 0 = b 0 and m 1 > b 1.
    let u : ℝ := (c 0 - b 0) / (c 0 - a 0)
    have hca_pos : 0 < c 0 - a 0 := by linarith
    have hu0 : 0 < u := div_pos (by linarith) hca_pos
    have hu1 : u < 1 := (div_lt_one hca_pos).mpr (by linarith)
    let m : ℝ² := u • a + (1 - u) • c
    have hm0 : m 0 = b 0 := by
      simp only [m, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u]
      field_simp [hca_pos.ne']; ring
    have hm1_gt : b 1 < m 1 := by
      have : (m 1 - b 1) * (c 0 - a 0) = orient a b c := by
        simp only [m, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u, orient]
        field_simp [hca_pos.ne']; ring
      nlinarith
    -- Also take point r on segment pq with r 0 = b 0: v := (q 0 - b 0) / (q 0 - p 0) ∈ (0, 1).
    let v : ℝ := (q 0 - b 0) / (q 0 - p 0)
    have hqp_pos : 0 < q 0 - p 0 := by linarith
    have hv0 : 0 < v := div_pos (by linarith) hqp_pos
    have hv1 : v < 1 := (div_lt_one hqp_pos).mpr (by linarith)
    let r : ℝ² := v • p + (1 - v) • q
    have hr0 : r 0 = b 0 := by
      simp only [r, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v]
      field_simp [hqp_pos.ne']; ring
    have hr1_le : r 1 ≤ b 1 := by
      have : (b 1 - r 1) * (q 0 - p 0) = orient p q b := by
        simp only [r, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v, orient]
        field_simp [hqp_pos.ne']; ring
      nlinarith
    -- Since r 1 ≤ b 1 < m 1, b is a convex combination of r and m!
    let w : ℝ := (m 1 - b 1) / (m 1 - r 1)
    have hmr_pos : 0 < m 1 - r 1 := by linarith
    have hw0 : 0 ≤ w := div_nonneg (by linarith) hmr_pos.le
    have hw1 : w ≤ 1 := (div_le_one hmr_pos).mpr (by linarith)
    have hb_eq : b = w • r + (1 - w) • m := by
      apply pt_ext
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hr0, hm0]; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, w]
        field_simp [hmr_pos.ne']; ring
    have hmem_m : m ∈ convexHull ℝ ((S : Set ℝ²) \ {b}) := by
      have hconv' := convex_convexHull ℝ ((S : Set ℝ²) \ {b})
      exact hconv' (subset_convexHull ℝ _ ⟨haS, hne_ab⟩)
                   (subset_convexHull ℝ _ ⟨hcS, hne_bc.symm⟩)
                   hu0.le (by linarith) (by ring)
    have hmem_r : r ∈ convexHull ℝ ((S : Set ℝ²) \ {b}) := by
      have hne_pb : p ≠ b := fun e ↦ by linarith [congrArg (fun z : ℝ² ↦ z 0) e]
      have hne_qb : q ≠ b := fun e ↦ by linarith [congrArg (fun z : ℝ² ↦ z 0) e]
      have hconv' := convex_convexHull ℝ ((S : Set ℝ²) \ {b})
      exact hconv' (subset_convexHull ℝ _ ⟨hp, hne_pb⟩)
                   (subset_convexHull ℝ _ ⟨hq, hne_qb⟩)
                   hv0.le (by linarith) (by ring)
    have hb_mem : b ∈ convexHull ℝ ((S : Set ℝ²) \ {b}) := by
      have h := (convex_convexHull ℝ ((S : Set ℝ²) \ {b})) hmem_r hmem_m hw0 (sub_nonneg.mpr hw1) (by ring)
      rwa [← hb_eq] at h
    exact hconv b hbS hb_mem

theorem convexIndep_lower_isCup {S : Finset ℝ²} (hdx : IsDistinctX S)
    (hnt : NonTrilinear (S : Set ℝ²)) (hconv : ConvexIndep (S : Set ℝ²))
    {p q : ℝ²} (hp : p ∈ S) (hq : q ∈ S)
    (hp_min : ∀ z ∈ S, p 0 ≤ z 0) (hq_max : ∀ z ∈ S, z 0 ≤ q 0) :
    IsCup (S.filter (fun z ↦ orient p q z ≤ 0)) := by
  have hdx' : IsDistinctX (S.image vflip) := by
    intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    rw [hdx x hx y hy hab]
  have hnt' : NonTrilinear ((S.image vflip : Finset ℝ²) : Set ℝ²) := by
    intro x hx y hy z hz hxy hyz hxz hc
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    apply hnt hx' hy' hz' (fun e ↦ hxy (by rw [e])) (fun e ↦ hyz (by rw [e]))
      (fun e ↦ hxz (by rw [e]))
    exact collinear_of_orient_eq_zero (by have := orient_eq_zero_of_collinear hc; rw [vflip_orient] at this; linarith)
  have hconv' : ConvexIndep ((S.image vflip : Finset ℝ²) : Set ℝ²) := by
    have hcoe : ((S.image vflip : Finset ℝ²) : Set ℝ²) = vflip '' (S : Set ℝ²) := by simp
    rw [hcoe]
    exact (vflip_convexIndep (S : Set ℝ²)).mpr hconv
  have hcap := convexIndep_upper_isCap hdx' hnt' hconv'
    (Finset.mem_image_of_mem vflip hp) (Finset.mem_image_of_mem vflip hq)
    (fun z hz ↦ by obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz; exact hp_min w hw)
    (fun z hz ↦ by obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz; exact hq_max w hw)
  intro a ha b hb c hc hab hbc
  have ha' : vflip a ∈ (S.image vflip).filter (fun z ↦ 0 ≤ orient (vflip p) (vflip q) z) := by
    simp only [Finset.mem_filter] at ha ⊢
    exact ⟨Finset.mem_image_of_mem vflip ha.1, by rw [vflip_orient]; linarith [ha.2]⟩
  have hb' : vflip b ∈ (S.image vflip).filter (fun z ↦ 0 ≤ orient (vflip p) (vflip q) z) := by
    simp only [Finset.mem_filter] at hb ⊢
    exact ⟨Finset.mem_image_of_mem vflip hb.1, by rw [vflip_orient]; linarith [hb.2]⟩
  have hc' : vflip c ∈ (S.image vflip).filter (fun z ↦ 0 ≤ orient (vflip p) (vflip q) z) := by
    simp only [Finset.mem_filter] at hc ⊢
    exact ⟨Finset.mem_image_of_mem vflip hc.1, by rw [vflip_orient]; linarith [hc.2]⟩
  have hres := hcap (vflip a) ha' (vflip b) hb' (vflip c) hc' hab hbc
  rw [vflip_orient] at hres
  linarith

/- For any non-trilinear distinct-x set `P`, the number of nonempty convex subsets
is at most `capCount P * cupCount P`. -/
theorem numConvexSubsets_sub_one_le_mul {P : Finset ℝ²}
    (hnt : NonTrilinear (P : Set ℝ²)) (hdx : IsDistinctX P) :
    Erdos838.numConvexSubsets P - 1 ≤ capCount P * cupCount P := by
  classical
  rw [numConvexSubsets_eq_card_filter]
  let allConv := P.powerset.filter (fun S : Finset ℝ² ↦ ConvexIndep (S : Set ℝ²))
  let neConv := allConv.filter (fun S : Finset ℝ² ↦ S.Nonempty)
  have hcard_ne : allConv.card - 1 ≤ neConv.card := by
    have hsplit : allConv.card = neConv.card + (allConv.filter (fun S ↦ ¬S.Nonempty)).card :=
      (Finset.card_filter_add_card_filter_not (s := allConv) (p := fun S ↦ S.Nonempty)).symm
    have hempty : (allConv.filter (fun S ↦ ¬S.Nonempty)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun S1 h1 S2 h2 ↦ ?_
      have e1 : S1 = ∅ := Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp h1).2
      have e2 : S2 = ∅ := Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp h2).2
      rw [e1, e2]
    omega
  refine hcard_ne.trans ?_
  let caps := P.powerset.filter (fun S : Finset ℝ² ↦ S.Nonempty ∧ IsCap S)
  let cups := P.powerset.filter (fun S : Finset ℝ² ↦ S.Nonempty ∧ IsCup S)
  change neConv.card ≤ caps.card * cups.card
  rw [← Finset.card_product]
  -- Map each nonempty convex-independent S to (upper cap, lower cup) relative to its extreme x-points.
  let split : Finset ℝ² → Finset ℝ² × Finset ℝ² := fun S ↦
    if hS : S.Nonempty then
      let p := (Finset.exists_min_image S (fun z ↦ z 0) hS).choose
      let q := (Finset.exists_max_image S (fun z ↦ z 0) hS).choose
      (S.filter (fun z ↦ 0 ≤ orient p q z), S.filter (fun z ↦ orient p q z ≤ 0))
    else (∅, ∅)
  refine Finset.card_le_card_of_injOn split ?_ ?_
  · intro S hS
    simp only [neConv, allConv, Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hS
    obtain ⟨⟨hSP, hconv⟩, hne⟩ := hS
    simp only [split, hne, dite_true, Finset.mem_coe, Finset.mem_product, caps, cups,
      Finset.mem_filter, Finset.mem_powerset]
    have hp_spec := (Finset.exists_min_image S (fun z ↦ z 0) hne).choose_spec
    have hq_spec := (Finset.exists_max_image S (fun z ↦ z 0) hne).choose_spec
    set p := (Finset.exists_min_image S (fun z ↦ z 0) hne).choose
    set q := (Finset.exists_max_image S (fun z ↦ z 0) hne).choose
    have hSdx : IsDistinctX S := fun a ha b hb ↦ hdx a (hSP ha) b (hSP hb)
    have hSnt : NonTrilinear (S : Set ℝ²) := fun x hx y hy z hz ↦
      hnt (Finset.mem_coe.mpr (hSP (Finset.mem_coe.mp hx)))
          (Finset.mem_coe.mpr (hSP (Finset.mem_coe.mp hy)))
          (Finset.mem_coe.mpr (hSP (Finset.mem_coe.mp hz)))
    refine ⟨⟨(Finset.filter_subset _ _).trans hSP,
        ⟨p, Finset.mem_filter.mpr ⟨hp_spec.1, by simp [orient_self_13]⟩⟩,
        convexIndep_upper_isCap hSdx hSnt hconv hp_spec.1 hq_spec.1 hp_spec.2 hq_spec.2⟩,
      ⟨(Finset.filter_subset _ _).trans hSP,
        ⟨p, Finset.mem_filter.mpr ⟨hp_spec.1, by simp [orient_self_13]⟩⟩,
        convexIndep_lower_isCup hSdx hSnt hconv hp_spec.1 hq_spec.1 hp_spec.2 hq_spec.2⟩⟩
  · intro S1 h1 S2 h2 hEq
    have hne1 : S1.Nonempty := (Finset.mem_filter.mp h1).2
    have hne2 : S2.Nonempty := (Finset.mem_filter.mp h2).2
    have hrecover : ∀ S : Finset ℝ², S.Nonempty → (split S).1 ∪ (split S).2 = S := by
      intro S hne
      simp only [split, hne, dite_true]
      ext z
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
      · intro hz
        rcases le_total 0 (orient (Finset.exists_min_image S (fun w ↦ w 0) hne).choose
          (Finset.exists_max_image S (fun w ↦ w 0) hne).choose z) with h | h
        · exact Or.inl ⟨hz, h⟩
        · exact Or.inr ⟨hz, h⟩
    calc S1 = (split S1).1 ∪ (split S1).2 := (hrecover S1 hne1).symm
      _ = (split S2).1 ∪ (split S2).2 := by rw [hEq]
      _ = S2 := hrecover S2 hne2

/- `f_plus n ≤ g n` for every `n : ℕ`. -/
theorem f_plus_le_g (n : ℕ) : f_plus n ≤ g n := by
  obtain ⟨P, hcard, hnt, hdx, hm⟩ := Nat.sInf_mem (g_adm_nonempty n)
  rw [f_plus, g, ← hm]
  calc Erdos838.f n - 1 ≤ Erdos838.numConvexSubsets P - 1 := Nat.sub_le_sub_right (Erdos838.f_le hcard hnt) 1
    _ ≤ capCount P * cupCount P := numConvexSubsets_sub_one_le_mul hnt hdx

/- `Erdos838.f n ≤ g n` for every `n ≥ 2` (the empty set embeds as an unused ordered pair of
distinct singleton chains). -/
theorem f_le_g {n : ℕ} (hn : 2 ≤ n) : Erdos838.f n ≤ g n := by
  classical
  obtain ⟨P, hcard, hnt, hdx, hm⟩ := Nat.sInf_mem (g_adm_nonempty n)
  rw [g, ← hm]
  calc Erdos838.f n ≤ Erdos838.numConvexSubsets P := Erdos838.f_le hcard hnt
    _ ≤ capCount P * cupCount P := by
      rw [numConvexSubsets_eq_card_filter]
      let allConv := P.powerset.filter (fun S : Finset ℝ² ↦ ConvexIndep (S : Set ℝ²))
      let caps := P.powerset.filter (fun S : Finset ℝ² ↦ S.Nonempty ∧ IsCap S)
      let cups := P.powerset.filter (fun S : Finset ℝ² ↦ S.Nonempty ∧ IsCup S)
      obtain ⟨Q, hQP, hQcard⟩ := Finset.exists_subset_card_eq (hcard ▸ hn)
      obtain ⟨a, b, hab, hQeq⟩ := Finset.card_eq_two.mp hQcard
      have haP : a ∈ P := hQP (hQeq ▸ by simp)
      have hbP : b ∈ P := hQP (hQeq ▸ by simp)
      -- Embed S = ∅ to ({a}, {b}), and nonempty S to its (upper cap, lower cup).
      let split : Finset ℝ² → Finset ℝ² × Finset ℝ² := fun S ↦
        if hS : S.Nonempty then
          let p := (Finset.exists_min_image S (fun z ↦ z 0) hS).choose
          let q := (Finset.exists_max_image S (fun z ↦ z 0) hS).choose
          (S.filter (fun z ↦ 0 ≤ orient p q z), S.filter (fun z ↦ orient p q z ≤ 0))
        else ({a}, {b})
      change allConv.card ≤ caps.card * cups.card
      rw [← Finset.card_product]
      refine Finset.card_le_card_of_injOn split ?_ ?_
      · intro S hS
        simp only [allConv, Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hS
        by_cases hne : S.Nonempty
        · simp only [split, hne, dite_true, Finset.mem_coe, Finset.mem_product, caps, cups,
            Finset.mem_filter, Finset.mem_powerset]
          have hp_spec := (Finset.exists_min_image S (fun z ↦ z 0) hne).choose_spec
          have hq_spec := (Finset.exists_max_image S (fun z ↦ z 0) hne).choose_spec
          set p := (Finset.exists_min_image S (fun z ↦ z 0) hne).choose
          set q := (Finset.exists_max_image S (fun z ↦ z 0) hne).choose
          have hSdx : IsDistinctX S := fun u hu v hv ↦ hdx u (hS.1 hu) v (hS.1 hv)
          have hSnt : NonTrilinear (S : Set ℝ²) := fun x hx y hy z hz ↦
            hnt (Finset.mem_coe.mpr (hS.1 (Finset.mem_coe.mp hx)))
                (Finset.mem_coe.mpr (hS.1 (Finset.mem_coe.mp hy)))
                (Finset.mem_coe.mpr (hS.1 (Finset.mem_coe.mp hz)))
          refine ⟨⟨(Finset.filter_subset _ _).trans hS.1,
              ⟨p, Finset.mem_filter.mpr ⟨hp_spec.1, by simp [orient_self_13]⟩⟩,
              convexIndep_upper_isCap hSdx hSnt hS.2 hp_spec.1 hq_spec.1 hp_spec.2 hq_spec.2⟩,
            ⟨(Finset.filter_subset _ _).trans hS.1,
              ⟨p, Finset.mem_filter.mpr ⟨hp_spec.1, by simp [orient_self_13]⟩⟩,
              convexIndep_lower_isCup hSdx hSnt hS.2 hp_spec.1 hq_spec.1 hp_spec.2 hq_spec.2⟩⟩
        · simp only [split, hne, dite_false, Finset.mem_coe, Finset.mem_product, caps, cups,
            Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff]
          refine ⟨⟨haP, Finset.singleton_nonempty a, fun u hu v hv _ _ huv _ ↦ by
            simp only [Finset.mem_singleton] at hu hv; subst hu; subst hv; exact absurd huv (lt_irrefl _)⟩,
            ⟨hbP, Finset.singleton_nonempty b, fun u hu v hv _ _ huv _ ↦ by
              simp only [Finset.mem_singleton] at hu hv; subst hu; subst hv; exact absurd huv (lt_irrefl _)⟩⟩
      · intro S1 _ S2 _ hEq
        have hunion_ne : ∀ S : Finset ℝ², S.Nonempty → (split S).1 ∪ (split S).2 = S := by
          intro S hne
          simp only [split, hne, dite_true]
          ext z; simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
          · intro hz
            rcases le_total 0 (orient (Finset.exists_min_image S (fun w ↦ w 0) hne).choose
              (Finset.exists_max_image S (fun w ↦ w 0) hne).choose z) with h | h
            · exact Or.inl ⟨hz, h⟩
            · exact Or.inr ⟨hz, h⟩
        by_cases h1 : S1.Nonempty <;> by_cases h2 : S2.Nonempty
        · rw [← hunion_ne S1 h1, hEq, hunion_ne S2 h2]
        · exfalso
          have hpair : split S2 = ({a}, {b}) := by simp [split, h2]
          rw [hpair] at hEq
          have hleft : (split S1).1 = {a} := congrArg Prod.fst hEq
          have hright : (split S1).2 = {b} := congrArg Prod.snd hEq
          have hp_spec := (Finset.exists_min_image S1 (fun z ↦ z 0) h1).choose_spec
          have hp1 : (Finset.exists_min_image S1 (fun z ↦ z 0) h1).choose ∈ (split S1).1 := by
            simp only [split, h1, dite_true, Finset.mem_filter]
            exact ⟨hp_spec.1, by simp [orient_self_13]⟩
          have hp2 : (Finset.exists_min_image S1 (fun z ↦ z 0) h1).choose ∈ (split S1).2 := by
            simp only [split, h1, dite_true, Finset.mem_filter]
            exact ⟨hp_spec.1, by simp [orient_self_13]⟩
          rw [hleft, Finset.mem_singleton] at hp1
          rw [hright, Finset.mem_singleton] at hp2
          exact hab (hp1.symm.trans hp2)
        · exfalso
          have hpair : split S1 = ({a}, {b}) := by simp [split, h1]
          rw [hpair] at hEq
          have hleft : (split S2).1 = {a} := (congrArg Prod.fst hEq).symm
          have hright : (split S2).2 = {b} := (congrArg Prod.snd hEq).symm
          have hp_spec := (Finset.exists_min_image S2 (fun z ↦ z 0) h2).choose_spec
          have hp1 : (Finset.exists_min_image S2 (fun z ↦ z 0) h2).choose ∈ (split S2).1 := by
            simp only [split, h2, dite_true, Finset.mem_filter]
            exact ⟨hp_spec.1, by simp [orient_self_13]⟩
          have hp2 : (Finset.exists_min_image S2 (fun z ↦ z 0) h2).choose ∈ (split S2).2 := by
            simp only [split, h2, dite_true, Finset.mem_filter]
            exact ⟨hp_spec.1, by simp [orient_self_13]⟩
          rw [hleft, Finset.mem_singleton] at hp1
          rw [hright, Finset.mem_singleton] at hp2
          exact hab (hp1.symm.trans hp2)
        · rw [Finset.not_nonempty_iff_eq_empty.mp h1, Finset.not_nonempty_iff_eq_empty.mp h2]

/- ### Upper and lower bridges between separated caps/cups -/

/- Height of the line through `e, f` at horizontal coordinate `x`. -/
noncomputable def lineHeight (e f : ℝ²) (x : ℝ) : ℝ :=
  e 1 + (x - e 0) * slope e f

theorem lineHeight_sub_eq_orient {e f z : ℝ²} (hef : e 0 < f 0) :
    (z 1 - lineHeight e f (z 0)) * (f 0 - e 0) = orient e f z := by
  unfold lineHeight slope orient
  have hne : f 0 - e 0 ≠ 0 := by linarith
  field_simp [hne]; ring

/- For any two nonempty finite sets separated vertically by `x = x_mid` with no three
collinear, there is a unique upper bridge `(e, f) ∈ C₁ × C₂` whose line strictly supports
all other points of `C₁ ∪ C₂` from above. -/
theorem exists_upper_bridge {C₁ C₂ : Finset ℝ²}
    (h1 : C₁.Nonempty) (h2 : C₂.Nonempty)
    (hsep : ∀ u ∈ C₁, ∀ v ∈ C₂, u 0 < v 0)
    (hnt : NonTrilinear ((C₁ ∪ C₂ : Finset ℝ²) : Set ℝ²))
    (hdx : IsDistinctX (C₁ ∪ C₂)) :
    ∃ (e : ℝ²) (f : ℝ²), e ∈ C₁ ∧ f ∈ C₂ ∧
      ∀ z ∈ C₁ ∪ C₂, z ≠ e → z ≠ f → orient e f z < 0 := by
  classical
  -- Choose x_mid strictly between max_{C₁} x and min_{C₂} x.
  obtain ⟨u0, hu0, hu0_max⟩ := Finset.exists_max_image C₁ (fun z ↦ z 0) h1
  obtain ⟨v0, hv0, hv0_min⟩ := Finset.exists_min_image C₂ (fun z ↦ z 0) h2
  let xmid : ℝ := (u0 0 + v0 0) / 2
  have hx1 : ∀ u ∈ C₁, u 0 < xmid := fun u hu ↦ by
    have := hu0_max u hu; have := hsep u0 hu0 v0 hv0; dsimp only [xmid]; linarith
  have hx2 : ∀ v ∈ C₂, xmid < v 0 := fun v hv ↦ by
    have := hv0_min v hv; have := hsep u0 hu0 v0 hv0; dsimp only [xmid]; linarith
  -- Maximize lineHeight p.1 p.2 xmid over C₁ × C₂.
  obtain ⟨⟨e, f⟩, hef_mem, hef_max⟩ :=
    Finset.exists_max_image (C₁ ×ˢ C₂) (fun p : ℝ² × ℝ² ↦ lineHeight p.1 p.2 xmid)
      (h1.product h2)
  have he : e ∈ C₁ := (Finset.mem_product.mp hef_mem).1
  have hf : f ∈ C₂ := (Finset.mem_product.mp hef_mem).2
  have hef_lt : e 0 < f 0 := hsep e he f hf
  refine ⟨e, f, he, hf, ?_⟩
  intro z hz hze hzf
  have hne : orient e f z ≠ 0 := by
    intro h0
    apply hnt (Finset.mem_coe.mpr (Finset.mem_union_left _ he))
              (Finset.mem_coe.mpr (Finset.mem_union_right _ hf))
              (Finset.mem_coe.mpr hz)
              (fun eEq ↦ (lt_irrefl _) (eEq ▸ hef_lt))
              hzf.symm hze.symm
    exact collinear_of_orient_eq_zero h0
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt
  · exfalso
    -- z lies strictly above line ef. Replace whichever side z is in; line height at xmid strictly rises!
    have hz_above : lineHeight e f (z 0) < z 1 := by
      have := lineHeight_sub_eq_orient hef_lt (z := z)
      have hpos : 0 < f 0 - e 0 := by linarith
      nlinarith
    rcases Finset.mem_union.mp hz with hz1 | hz2
    · -- z ∈ C₁: compare lineHeight z f xmid with lineHeight e f xmid.
      have hzf_lt : z 0 < f 0 := hsep z hz1 f hf
      have hle := hef_max (z, f) (Finset.mem_product.mpr ⟨hz1, hf⟩)
      have hdiff : lineHeight z f xmid - lineHeight e f xmid =
          (f 0 - xmid) * (z 1 - lineHeight e f (z 0)) / (f 0 - z 0) := by
        unfold lineHeight slope
        have h1' : f 0 - e 0 ≠ 0 := by linarith
        have h2' : f 0 - z 0 ≠ 0 := by linarith
        field_simp [h1', h2']; ring
      have hpos : 0 < lineHeight z f xmid - lineHeight e f xmid := by
        rw [hdiff]
        exact div_pos (mul_pos (sub_pos.mpr (hx2 f hf)) (sub_pos.mpr hz_above)) (sub_pos.mpr hzf_lt)
      linarith
    · -- z ∈ C₂: compare lineHeight e z xmid with lineHeight e f xmid.
      have hez_lt : e 0 < z 0 := hsep e he z hz2
      have hle := hef_max (e, z) (Finset.mem_product.mpr ⟨he, hz2⟩)
      have hdiff : lineHeight e z xmid - lineHeight e f xmid =
          (xmid - e 0) * (z 1 - lineHeight e f (z 0)) / (z 0 - e 0) := by
        unfold lineHeight slope
        have h1' : f 0 - e 0 ≠ 0 := by linarith
        have h2' : z 0 - e 0 ≠ 0 := by linarith
        field_simp [h1', h2']; ring
      have hpos : 0 < lineHeight e z xmid - lineHeight e f xmid := by
        rw [hdiff]
        exact div_pos (mul_pos (sub_pos.mpr (hx1 e he)) (sub_pos.mpr hz_above)) (sub_pos.mpr hez_lt)
      linarith

/- Symmetric lower bridge lemma by vertical reflection. -/
theorem exists_lower_bridge {C₁ C₂ : Finset ℝ²}
    (h1 : C₁.Nonempty) (h2 : C₂.Nonempty)
    (hsep : ∀ u ∈ C₁, ∀ v ∈ C₂, u 0 < v 0)
    (hnt : NonTrilinear ((C₁ ∪ C₂ : Finset ℝ²) : Set ℝ²))
    (hdx : IsDistinctX (C₁ ∪ C₂)) :
    ∃ (e : ℝ²) (f : ℝ²), e ∈ C₁ ∧ f ∈ C₂ ∧
      ∀ z ∈ C₁ ∪ C₂, z ≠ e → z ≠ f → 0 < orient e f z := by
  have h1' : (C₁.image vflip).Nonempty := h1.image vflip
  have h2' : (C₂.image vflip).Nonempty := h2.image vflip
  have hsep' : ∀ u ∈ C₁.image vflip, ∀ v ∈ C₂.image vflip, u 0 < v 0 := by
    intro u hu v hv
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
    exact hsep u' hu' v' hv'
  have hnt' : NonTrilinear (((C₁.image vflip ∪ C₂.image vflip : Finset ℝ²)) : Set ℝ²) := by
    rw [← Finset.image_union]
    intro x hx y hy z hz hxy hyz hxz hc
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    apply hnt hx' hy' hz' (fun e ↦ hxy (by rw [e])) (fun e ↦ hyz (by rw [e]))
      (fun e ↦ hxz (by rw [e]))
    exact collinear_of_orient_eq_zero (by have := orient_eq_zero_of_collinear hc; rw [vflip_orient] at this; linarith)
  have hdx' : IsDistinctX (C₁.image vflip ∪ C₂.image vflip) := by
    rw [← Finset.image_union]
    intro x hx y hy hxy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
    rw [hdx x' hx' y' hy' hxy]
  obtain ⟨e', f', he', hf', hsup⟩ := exists_upper_bridge h1' h2' hsep' hnt' hdx'
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he'
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hf'
  refine ⟨e, f, he, hf, ?_⟩
  intro z hz hze hzf
  have hz' : vflip z ∈ C₁.image vflip ∪ C₂.image vflip := by
    rw [← Finset.image_union]; exact Finset.mem_image_of_mem vflip hz
  have := hsup (vflip z) hz' (fun h ↦ hze (vflip.injective h)) (fun h ↦ hzf (vflip.injective h))
  rw [vflip_orient] at this
  linarith

/- ### Erdős–Szekeres monotone integer-grid rank-path bound -/

/- Exact Erdős–Szekeres theorem for caps and cups:
if `S` is a finite non-trilinear distinct-x set with every cap having `≤ kCap + 1` points
and every cup having `≤ kCup + 1` points, then `S.card ≤ (kCap + kCup).choose kCap`. -/
set_option maxHeartbeats 2400000 in
theorem erdos_szekeres_choose (kCap kCup : ℕ) :
    ∀ {S : Finset ℝ²},
      IsDistinctX S →
      NonTrilinear (S : Set ℝ²) →
      (∀ C ⊆ S, IsCap C → C.card ≤ kCap + 1) →
      (∀ C ⊆ S, IsCup C → C.card ≤ kCup + 1) →
      S.card ≤ (kCap + kCup).choose kCap := by
  classical
  induction hsum : kCap + kCup generalizing kCap kCup with
  | zero =>
      have h0 : kCap = 0 := by omega
      have h1 : kCup = 0 := by omega
      subst h0; subst h1
      intro S hdx _ hcap _
      simp only [Nat.choose_zero_right]
      refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
      by_contra hab
      have hsub : ({a, b} : Finset ℝ²) ⊆ S := by intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx <;> simp_all
      have hisCap : IsCap ({a, b} : Finset ℝ²) := by
        intro u hu v hv w hw huv hvw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hw
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> linarith
      have := hcap {a, b} hsub hisCap
      rw [Finset.card_pair hab] at this
      omega
  | succ m ih =>
      intro S hdx hnt hcap hcup
      by_cases hC0 : kCap = 0
      · subst hC0
        simp only [zero_add, Nat.choose_zero_right]
        have hle := hcap S Subset.rfl ?_
        · omega
        · intro u hu v hv w hw huv hvw
          exfalso
          have hsub : ({u, v} : Finset ℝ²) ⊆ S := by intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx <;> simp_all
          have hisCap : IsCap ({u, v} : Finset ℝ²) := fun a ha b hb c hc hab hbc ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> linarith
          have := hcap {u, v} hsub hisCap
          rw [Finset.card_pair (fun e ↦ (lt_irrefl _) (e ▸ huv))] at this
          omega
      by_cases hU0 : kCup = 0
      · rw [show m + 1 = kCap by omega, Nat.choose_self]
        have hle := hcup S Subset.rfl ?_
        · omega
        · intro u hu v hv w hw huv hvw
          exfalso
          have hsub : ({u, v} : Finset ℝ²) ⊆ S := by intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx <;> simp_all
          have hisCup : IsCup ({u, v} : Finset ℝ²) := fun a ha b hb c hc hab hbc ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> linarith
          have := hcup {u, v} hsub hisCup
          rw [Finset.card_pair (fun e ↦ (lt_irrefl _) (e ▸ huv))] at this
          omega
      -- Both kCap ≥ 1 and kCup ≥ 1!
      let T : Finset ℝ² := S.filter fun p ↦
        ∃ C ⊆ S, p ∈ C ∧ (∀ z ∈ C, z 0 ≤ p 0) ∧ IsCap C ∧ C.card = kCap + 1
      let U : Finset ℝ² := S.filter fun p ↦
        ∃ C ⊆ S, p ∈ C ∧ (∀ z ∈ C, z 0 ≤ p 0) ∧ IsCup C ∧ C.card = kCup + 1
      -- Helper: deleting T drops max cap size to kCap!
      have hT_bound : (S \ T).card ≤ ((kCap - 1) + kCup).choose (kCap - 1) := by
        rw [show (kCap - 1) + kCup = m by omega]
        refine ih (kCap - 1) kCup (by omega)
          (fun a ha b hb ↦ hdx a (Finset.sdiff_subset ha) b (Finset.sdiff_subset hb))
          (fun x hx y hy z hz ↦ hnt (Finset.sdiff_subset hx) (Finset.sdiff_subset hy) (Finset.sdiff_subset hz))
          ?_ (fun C hC ↦ hcup C (hC.trans Finset.sdiff_subset))
        intro C hC hisCap
        by_contra hgt
        push Not at hgt
        have hC_ge : kCap + 1 ≤ C.card := by omega
        obtain ⟨C', hC'C, hC'card⟩ := Finset.exists_subset_card_eq hC_ge
        have hC'ne : C'.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨p, hp, hp_max⟩ := Finset.exists_max_image C' (fun z ↦ z 0) hC'ne
        have hpS' : p ∈ S \ T := hC (hC'C hp)
        have hpT : p ∈ T := Finset.mem_filter.mpr
          ⟨(Finset.mem_sdiff.mp hpS').1, C', hC'C.trans (hC.trans Finset.sdiff_subset),
            hp, hp_max, fun u hu v hv w hw ↦ hisCap u (hC'C hu) v (hC'C hv) w (hC'C hw), hC'card⟩
        exact (Finset.mem_sdiff.mp hpS').2 hpT
      -- Symmetric: deleting U drops max cup size to kCup!
      have hU_bound : (S \ U).card ≤ (kCap + (kCup - 1)).choose kCap := by
        rw [show kCap + (kCup - 1) = m by omega]
        refine ih kCap (kCup - 1) (by omega)
          (fun a ha b hb ↦ hdx a (Finset.sdiff_subset ha) b (Finset.sdiff_subset hb))
          (fun x hx y hy z hz ↦ hnt (Finset.sdiff_subset hx) (Finset.sdiff_subset hy) (Finset.sdiff_subset hz))
          (fun C hC ↦ hcap C (hC.trans Finset.sdiff_subset)) ?_
        intro C hC hisCup
        by_contra hgt
        push Not at hgt
        have hC_ge : kCup + 1 ≤ C.card := by omega
        obtain ⟨C', hC'C, hC'card⟩ := Finset.exists_subset_card_eq hC_ge
        have hC'ne : C'.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨p, hp, hp_max⟩ := Finset.exists_max_image C' (fun z ↦ z 0) hC'ne
        have hpS' : p ∈ S \ U := hC (hC'C hp)
        have hpU : p ∈ U := Finset.mem_filter.mpr
          ⟨(Finset.mem_sdiff.mp hpS').1, C', hC'C.trans (hC.trans Finset.sdiff_subset),
            hp, hp_max, fun u hu v hv w hw ↦ hisCup u (hC'C hu) v (hC'C hv) w (hC'C hw), hC'card⟩
        exact (Finset.mem_sdiff.mp hpS').2 hpU
      -- Actually S \ T might miss T, so we need |T| ≤ C(kCap + kCup - 1, kCap)!
      -- Standard proof: every cap of size kCap + 1 ending at a point p ∈ T has a *different*
      -- property: T has NO cup of size kCup + 1? NO, T has NO cap of size kCap + 1?
      -- Wait: the classic ES proof says: let T be the rightmost endpoints of kCap-caps.
      -- Then S \ T has no kCap-cap (size ≤ C(m, kCap-1)), AND T has no kCup-cup starting at
      -- a point of T! Let's check: if p < q both in T and C₁ is a (kCap+1)-cap ending at p,
      -- and C₂ is a (kCup+1)-cup starting at p, wait:
      -- take r ∈ C₁ penultimate (r < p) and s ∈ C₂ second (p < s).
      -- Either slope(r,p) > slope(p,s) (so C₁ ∪ {s} is a (kCap+2)-cap)
      -- OR slope(r,p) < slope(p,s) (so {r} ∪ C₂ is a (kCup+2)-cup)!
      have hT_no_long_cup : ∀ C ⊆ T, IsCup C → C.card ≤ kCup := by
        intro C hCT hisCup
        by_contra hgt
        push Not at hgt
        have hC_ge : kCup + 1 ≤ C.card := by omega
        obtain ⟨C2, hC2C, hC2card⟩ := Finset.exists_subset_card_eq hC_ge
        have hC2ne : C2.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨p, hp, hp_min⟩ := Finset.exists_min_image C2 (fun z ↦ z 0) hC2ne
        have hpT : p ∈ T := hCT (hC2C hp)
        obtain ⟨_, C1, hC1S, hpC1, hpC1_max, hC1_cap, hC1_card⟩ := Finset.mem_filter.mp hpT
        have hC1e_ne : (C1.erase p).Nonempty :=
          Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hpC1]; omega)
        have hC2e_ne : (C2.erase p).Nonempty :=
          Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hp]; omega)
        obtain ⟨r, hr, hr_max⟩ := Finset.exists_max_image (C1.erase p) (fun z ↦ z 0) hC1e_ne
        obtain ⟨s, hs, hs_min⟩ := Finset.exists_min_image (C2.erase p) (fun z ↦ z 0) hC2e_ne
        have hrC1 : r ∈ C1 := (Finset.mem_erase.mp hr).2
        have hr_ne_p : r ≠ p := (Finset.mem_erase.mp hr).1
        have hsC2 : s ∈ C2 := (Finset.mem_erase.mp hs).2
        have hs_ne_p : s ≠ p := (Finset.mem_erase.mp hs).1
        have hsS : s ∈ S := (Finset.mem_filter.mp (hCT (hC2C hsC2))).1
        have hrp : r 0 < p 0 :=
          lt_of_le_of_ne (hpC1_max r hrC1) (fun e ↦ hr_ne_p (hdx r (hC1S hrC1) p (hC1S hpC1) e))
        have hps : p 0 < s 0 :=
          lt_of_le_of_ne (hp_min s hsC2) (fun e ↦ hs_ne_p (hdx s hsS p (hC1S hpC1) e.symm))
        have hne_rs : r ≠ s := fun e ↦ by linarith [congrArg (fun z : ℝ² ↦ z 0) e]
        have hor_ne : orient r p s ≠ 0 :=
          fun hz ↦ hnt (hC1S hrC1) (hC1S hpC1) hsS hr_ne_p hs_ne_p.symm hne_rs
            (collinear_of_orient_eq_zero hz)
        rcases lt_or_gt_of_ne hor_ne with hlt | hgt
        · -- orient r p s < 0 ⇒ insert s C1 is a cap of size kCap + 2!
          have hs_not : s ∉ C1 := fun hm ↦ by have := hpC1_max s hm; linarith
          have hsub_s : insert s C1 ⊆ S := Finset.insert_subset hsS hC1S
          have hcap_ins : IsCap (insert s C1) := by
            intro u hu v hv w hw huv hvw
            have hs_max_ins : ∀ z ∈ C1, z 0 < s 0 := fun z hz ↦ (hpC1_max z hz).trans_lt hps
            rcases Finset.mem_insert.mp hu with hu_eq | hu <;>
            rcases Finset.mem_insert.mp hv with hv_eq | hv <;>
            rcases Finset.mem_insert.mp hw with hw_eq | hw
            · rw [hu_eq, hv_eq] at huv; linarith
            · rw [hu_eq, hv_eq] at huv; linarith
            · rw [hu_eq] at huv; linarith [hs_max_ins v hv]
            · rw [hu_eq] at huv; linarith [hs_max_ins v hv]
            · rw [hv_eq, hw_eq] at hvw; linarith
            · rw [hv_eq] at hvw; linarith [hs_max_ins w hw]
            · -- u, v ∈ C1, w = s
              rw [hw_eq] at hvw ⊢
              have hvs : slope v s < slope u v := by
                rcases eq_or_lt_of_le (hpC1_max v hv) with hvx | hvx
                · have hvp : v = p := hdx v (hC1S hv) p (hC1S hpC1) hvx
                  rw [hvp] at huv hvw ⊢
                  have hslope_ps : slope p s < slope r p :=
                    (orient_lt_zero_iff_slope_lt hrp hps).mp hlt
                  rcases eq_or_lt_of_le (hr_max u (Finset.mem_erase.mpr ⟨fun e ↦ (lt_irrefl _) (e ▸ huv), hu⟩)) with hux | hux
                  · have hur : u = r := hdx u (hC1S hu) r (hC1S hrC1) hux
                    rw [hur]; exact hslope_ps
                  · have hbt := slope_between_of_orient_lt_zero hux hrp
                      (hC1_cap u hu r hrC1 p hpC1 hux hrp)
                    linarith
                · have hslope_vp : slope v p < slope u v :=
                    (orient_lt_zero_iff_slope_lt huv hvx).mp (hC1_cap u hu v hv p hpC1 huv hvx)
                  have hslope_ps : slope p s < slope r p :=
                    (orient_lt_zero_iff_slope_lt hrp hps).mp hlt
                  have hslope_rp : slope r p ≤ slope v p := by
                    rcases eq_or_lt_of_le (hr_max v (Finset.mem_erase.mpr ⟨fun e ↦ (lt_irrefl _) (e ▸ hvx), hv⟩)) with hvrx | hvrx
                    · have hvr : v = r := hdx v (hC1S hv) r (hC1S hrC1) hvrx
                      rw [hvr]
                    · have hbt := slope_between_of_orient_lt_zero hvrx hrp
                        (hC1_cap v hv r hrC1 p hpC1 hvrx hrp)
                      linarith
                  have hps_lt_vp : slope p s < slope v p := lt_of_lt_of_le hslope_ps hslope_rp
                  have hbt := slope_between_of_orient_lt_zero hvx hps
                    ((orient_lt_zero_iff_slope_lt hvx hps).mpr hps_lt_vp)
                  linarith
              exact (orient_lt_zero_iff_slope_lt huv hvw).mpr hvs
            · exact hC1_cap u hu v hv w hw huv hvw
          have := hcap (insert s C1) hsub_s hcap_ins
          rw [Finset.card_insert_of_notMem hs_not, hC1_card] at this
          omega
        · -- orient r p s > 0 ⇒ insert r C2 is a cup of size kCup + 2!
          have hr_not : r ∉ C2 := fun hm ↦ by have := hp_min r hm; linarith
          have hsub_r : insert r C2 ⊆ S := Finset.insert_subset (hC1S hrC1) (hC2C.trans (hCT.trans (Finset.filter_subset _ _)))
          have hcup_ins : IsCup (insert r C2) := by
            intro u hu v hv w hw huv hvw
            have hr_min_ins : ∀ z ∈ C2, r 0 < z 0 := fun z hz ↦ hrp.trans_le (hp_min z hz)
            rcases Finset.mem_insert.mp hu with hu_eq | hu <;>
            rcases Finset.mem_insert.mp hv with hv_eq | hv <;>
            rcases Finset.mem_insert.mp hw with hw_eq | hw
            · rw [hu_eq, hv_eq] at huv; linarith
            · rw [hu_eq, hv_eq] at huv; linarith
            · rw [hu_eq] at huv; rw [hw_eq] at hvw; linarith
            · -- u = r, v, w ∈ C2
              rw [hu_eq] at huv ⊢
              have hvw_gt : slope r v < slope v w := by
                rcases eq_or_lt_of_le (hp_min v hv) with hvx | hvx
                · have hvp : v = p := hdx v (Finset.mem_filter.mp (hCT (hC2C hv))).1 p (hC1S hpC1) hvx.symm
                  rw [hvp] at huv hvw ⊢
                  have hslope_rp : slope r p < slope p s :=
                    (orient_pos_iff_slope_lt hrp hps).mp hgt
                  rcases eq_or_lt_of_le (hs_min w (Finset.mem_erase.mpr ⟨fun e ↦ (lt_irrefl _) (e ▸ hvw), hw⟩)) with hwx | hwx
                  · have hws : w = s := hdx w (Finset.mem_filter.mp (hCT (hC2C hw))).1 s hsS hwx.symm
                    rw [hws]; exact hslope_rp
                  · have hbt := slope_between_of_orient_pos hps hwx
                      (hisCup p (hC2C hp) s (hC2C hsC2) w (hC2C hw) hps hwx)
                    linarith
                · have hslope_pv : slope p v < slope v w :=
                    (orient_pos_iff_slope_lt hvx hvw).mp (hisCup p (hC2C hp) v (hC2C hv) w (hC2C hw) hvx hvw)
                  have hslope_rp : slope r p < slope p s :=
                    (orient_pos_iff_slope_lt hrp hps).mp hgt
                  have hslope_ps : slope p s ≤ slope p v := by
                    rcases eq_or_lt_of_le (hs_min v (Finset.mem_erase.mpr ⟨fun e ↦ (lt_irrefl _) (e ▸ hvx), hv⟩)) with hvx' | hvx'
                    · have hvs : v = s := hdx v (Finset.mem_filter.mp (hCT (hC2C hv))).1 s hsS hvx'.symm
                      rw [hvs]
                    · have hbt := slope_between_of_orient_pos hps hvx'
                        (hisCup p (hC2C hp) s (hC2C hsC2) v (hC2C hv) hps hvx')
                      exact hbt.1.le
                  have hbt := slope_between_of_orient_pos hrp hvx
                    ((orient_pos_iff_slope_lt hrp hvx).mpr (lt_of_lt_of_le hslope_rp hslope_ps))
                  linarith
              exact (orient_pos_iff_slope_lt huv hvw).mpr hvw_gt
            · rw [hv_eq] at huv; linarith [hr_min_ins u hu]
            · rw [hv_eq] at huv; linarith [hr_min_ins u hu]
            · rw [hw_eq] at hvw; linarith [hr_min_ins v hv]
            · exact hisCup u (hC2C hu) v (hC2C hv) w (hC2C hw) huv hvw
          have := hcup (insert r C2) hsub_r hcup_ins
          rw [Finset.card_insert_of_notMem hr_not, hC2card] at this
          omega
      have hT_card : T.card ≤ (kCap + (kCup - 1)).choose kCap := by
        rw [show kCap + (kCup - 1) = m by omega]
        exact ih kCap (kCup - 1) (by omega)
          (fun a ha b hb ↦ hdx a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1)
          (fun x hx y hy z hz ↦ hnt (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hz).1)
          (fun C hC ↦ hcap C (hC.trans (Finset.filter_subset _ _)))
          (fun C hC hc ↦ by have := hT_no_long_cup C hC hc; omega)
      have hsplit : S.card = T.card + (S \ T).card := by
        have := Finset.card_sdiff_add_card_eq_card (s := T) (t := S) (Finset.filter_subset _ S)
        linarith
      have hchoose_eq : (kCap + kCup).choose kCap =
          (kCap + (kCup - 1)).choose kCap + ((kCap - 1) + kCup).choose (kCap - 1) := by
        have h1 : kCap + kCup = m + 1 := hsum
        have h2 : kCap + (kCup - 1) = m := by omega
        have h3 : (kCap - 1) + kCup = m := by omega
        rw [h1, h2, h3]
        conv_lhs => arg 2; rw [show kCap = (kCap - 1) + 1 by omega]
        rw [Nat.choose_succ_succ, add_comm]
        rw [Nat.succ_eq_add_one, show (kCap - 1) + 1 = kCap by omega]
      calc S.card = T.card + (S \ T).card := hsplit
        _ ≤ (kCap + (kCup - 1)).choose kCap + ((kCap - 1) + kCup).choose (kCap - 1) :=
            Nat.add_le_add hT_card hT_bound
        _ = (kCap + kCup).choose kCap := hchoose_eq.symm
        _ = (m + 1).choose kCap := by rw [hsum]

/- Binary exponential corollary: `S.card ≤ 2 ^ (kCap + kCup)`. -/
theorem erdos_szekeres_two_pow (kCap kCup : ℕ) {S : Finset ℝ²}
    (hdx : IsDistinctX S) (hnt : NonTrilinear (S : Set ℝ²))
    (hcap : ∀ C ⊆ S, IsCap C → C.card ≤ kCap + 1)
    (hcup : ∀ C ⊆ S, IsCup C → C.card ≤ kCup + 1) :
    S.card ≤ 2 ^ (kCap + kCup) :=
  (erdos_szekeres_choose kCap kCup hdx hnt hcap hcup).trans (Nat.choose_le_two_pow _ _)

/- Clean exact version of the lower bound corollary for Section 8.1:
every non-trilinear distinct-x set `S` with `S.card ≥ 1` contains a cap or cup of size at least
`(Nat.log 2 S.card + 1) / 2 + 1`? No: if `S.card ≥ 2^(2*r - 1)`, then `r + 1` is forced. -/
theorem exists_cap_or_cup_of_two_pow {S : Finset ℝ²} {r : ℕ}
    (hdx : IsDistinctX S) (hnt : NonTrilinear (S : Set ℝ²))
    (hsize : 2 ^ (2 * r) < S.card) :
    ∃ C ⊆ S, (IsCap C ∨ IsCup C) ∧ r + 2 ≤ C.card := by
  by_contra hno
  push Not at hno
  have hcap : ∀ C ⊆ S, IsCap C → C.card ≤ r + 1 := fun C hC hc ↦ by
    have := hno C hC (Or.inl hc); omega
  have hcup : ∀ C ⊆ S, IsCup C → C.card ≤ r + 1 := fun C hC hc ↦ by
    have := hno C hC (Or.inr hc); omega
  have hle := erdos_szekeres_two_pow r r hdx hnt hcap hcup
  rw [show r + r = 2 * r by omega] at hle
  omega

/- ### Doubling bound `g (2 * j) ≤ (j + 2) ^ 2 * g j` -/

/- Upper bound `g (2 * j) ≤ (j + 2) ^ 2 * g j` for `j ≥ 1`.
Place two copies of a minimizer `P` of size `j` horizontally separated with cross slopes
strictly steeper than every internal slope. -/
set_option maxHeartbeats 2400000 in
theorem g_double_le {j : ℕ} (hj : 1 ≤ j) : g (2 * j) ≤ (j + 2) ^ 2 * g j := by
  classical
  by_cases hj1 : j = 1
  · subst hj1
    have h1 : 1 ≤ g 1 := one_le_g (by norm_num)
    have h2 : g 2 ≤ capCount (parabolaSet 2) * cupCount (parabolaSet 2) :=
      g_le (parabolaSet_card 2) (parabolaSet_nonTrilinear 2) (parabolaSet_isDistinctX 2)
    have hcc : capCount (parabolaSet 2) ≤ 3 := by
      unfold capCount
      have hne_emp : (∅ : Finset ℝ²) ∈ (parabolaSet 2).powerset := by simp
      have hnot : (∅ : Finset ℝ²) ∉ (parabolaSet 2).powerset.filter (fun S : Finset ℝ² ↦ S.Nonempty ∧ IsCap S) := by
        simp
      have hlt : ((parabolaSet 2).powerset.filter (fun S : Finset ℝ² ↦ S.Nonempty ∧ IsCap S)).card <
          (parabolaSet 2).powerset.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset _ _, fun e ↦ hnot (by rw [e]; exact hne_emp)⟩)
      simp [parabolaSet_card] at hlt; omega
    have huc : cupCount (parabolaSet 2) ≤ 3 := by
      unfold cupCount
      have hne_emp : (∅ : Finset ℝ²) ∈ (parabolaSet 2).powerset := by simp
      have hnot : (∅ : Finset ℝ²) ∉ (parabolaSet 2).powerset.filter (fun S : Finset ℝ² ↦ S.Nonempty ∧ IsCup S) := by
        simp
      have hlt : ((parabolaSet 2).powerset.filter (fun S : Finset ℝ² ↦ S.Nonempty ∧ IsCup S)).card <
          (parabolaSet 2).powerset.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset _ _, fun e ↦ hnot (by rw [e]; exact hne_emp)⟩)
      simp [parabolaSet_card] at hlt; omega
    have : g 2 ≤ 9 := h2.trans (by nlinarith)
    nlinarith
  have hj2 : 2 ≤ j := by omega
  obtain ⟨P, hcard, hnt, hdx, hm⟩ := Nat.sInf_mem (g_adm_nonempty j)
  have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨pmin, hpmin, hpmin_le⟩ := Finset.exists_min_image P (fun z ↦ z 0) hPne
  obtain ⟨pmax, hpmax, hpmax_ge⟩ := Finset.exists_max_image P (fun z ↦ z 0) hPne
  obtain ⟨pymin, hpymin, hpymin_le⟩ := Finset.exists_min_image P (fun z ↦ z 1) hPne
  obtain ⟨pymax, hpymax, hpymax_ge⟩ := Finset.exists_max_image P (fun z ↦ z 1) hPne
  have hoff_ne : P.offDiag.Nonempty := by
    obtain ⟨Q, hQP, hQ2⟩ := Finset.exists_subset_card_eq (hcard ▸ hj2)
    obtain ⟨a, b, hab, hQeq⟩ := Finset.card_eq_two.mp hQ2
    have ha : a ∈ P := hQP (hQeq ▸ by simp)
    have hb : b ∈ P := hQP (hQeq ▸ by simp)
    exact ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩⟩
  let Mslope : ℝ := P.offDiag.sup' hoff_ne (fun pq ↦ |slope pq.1 pq.2|)
  have hM_nn : 0 ≤ Mslope := by
    obtain ⟨pq, hpq⟩ := hoff_ne
    exact (abs_nonneg _).trans (Finset.le_sup' (fun pq : ℝ² × ℝ² ↦ |slope pq.1 pq.2|) hpq)
  let W : ℝ := pmax 0 - pmin 0 + 1
  have hW_pos : 0 < W := by linarith [hpmax_ge pmin hpmin]
  let H : ℝ := (pymax 1 - pymin 1) + 2 * W * (Mslope + 1) + 1
  let shift (z : ℝ²) : ℝ² := mkPt (z 0 + W) (z 1 + H)
  let P2 : Finset ℝ² := P.image shift
  let Q : Finset ℝ² := P ∪ P2
  have hshift_inj : Function.Injective shift := by
    intro a b h
    have h0 := congrArg (fun z : ℝ² ↦ z 0) h
    have h1 := congrArg (fun z : ℝ² ↦ z 1) h
    simp only [shift, mkPt_zero, mkPt_one] at h0 h1
    exact pt_ext (by linarith) (by linarith)
  have hsep : ∀ u ∈ P, ∀ v ∈ P2, u 0 < v 0 := by
    intro u hu v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    simp only [shift, mkPt_zero, W]
    linarith [hpmax_ge u hu, hpmin_le w hw]
  have hdisj : Disjoint P P2 := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    exact (lt_irrefl _) (hsep u hu1 u hu2)
  have hQcard : Q.card = 2 * j := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hshift_inj, hcard]
    omega
  have hQdx : IsDistinctX Q := by
    intro a ha b hb hab
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    · exact hdx a ha b hb hab
    · linarith [hsep a ha b hb]
    · linarith [hsep b hb a ha]
    · obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
      simp only [shift, mkPt_zero] at hab
      rw [hdx a' ha' b' hb' (by linarith)]
  have hcross_slope : ∀ u ∈ P, ∀ v ∈ P2, Mslope < slope u v := by
    intro u hu v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    have hdx_pos : 0 < w 0 + W - u 0 := by linarith [hpmax_ge u hu, hpmin_le w hw]
    have hdx_le : w 0 + W - u 0 ≤ 2 * W := by linarith [hpmax_ge w hw, hpmin_le u hu]
    have hdy_ge : 2 * W * (Mslope + 1) + 1 ≤ w 1 + H - u 1 := by
      dsimp [H]; linarith [hpymax_ge u hu, hpymin_le w hw]
    unfold slope
    simp only [shift, mkPt_zero, mkPt_one]
    rw [lt_div_iff₀ hdx_pos]
    nlinarith
  have hshift_slope : ∀ a b : ℝ², slope (shift a) (shift b) = slope a b := by
    intro a b; unfold slope shift; simp only [mkPt_zero, mkPt_one]; ring_nf
  have hQnt : NonTrilinear (Q : Set ℝ²) := by
    intro x hx y hy z hz hxy hyz hxz hc
    have hmem_x := Finset.mem_coe.mp hx
    have hmem_y := Finset.mem_coe.mp hy
    have hmem_z := Finset.mem_coe.mp hz
    have hor := orient_eq_zero_of_collinear hc
    have hsorted : ∃ a b c : ℝ², a ∈ Q ∧ b ∈ Q ∧ c ∈ Q ∧
        a 0 < b 0 ∧ b 0 < c 0 ∧ orient a b c = 0 := by
      have hne1 : x 0 ≠ y 0 := fun e ↦ hxy (hQdx x hmem_x y hmem_y e)
      have hne2 : y 0 ≠ z 0 := fun e ↦ hyz (hQdx y hmem_y z hmem_z e)
      have hne3 : x 0 ≠ z 0 := fun e ↦ hxz (hQdx x hmem_x z hmem_z e)
      rcases lt_or_gt_of_ne hne1 with hxy0 | hyx0 <;>
      rcases lt_or_gt_of_ne hne2 with hyz0 | hzy0 <;>
      rcases lt_or_gt_of_ne hne3 with hxz0 | hzx0
      · exact ⟨x, y, z, hmem_x, hmem_y, hmem_z, hxy0, hyz0, hor⟩
      · linarith
      · exact ⟨x, z, y, hmem_x, hmem_z, hmem_y, hxz0, hzy0,
          orient_eq_zero_of_collinear (by rwa [show ({x, z, y} : Set ℝ²) = {x, y, z} by ext w; simp [or_comm, or_left_comm]])⟩
      · exact ⟨z, x, y, hmem_z, hmem_x, hmem_y, hzx0, hxy0,
          orient_eq_zero_of_collinear (by rwa [show ({z, x, y} : Set ℝ²) = {x, y, z} by ext w; simp [or_comm, or_left_comm]])⟩
      · exact ⟨y, x, z, hmem_y, hmem_x, hmem_z, hyx0, hxz0,
          orient_eq_zero_of_collinear (by rwa [show ({y, x, z} : Set ℝ²) = {x, y, z} by ext w; simp [or_comm, or_left_comm]])⟩
      · exact ⟨y, z, x, hmem_y, hmem_z, hmem_x, hyz0, hzx0,
          orient_eq_zero_of_collinear (by rwa [show ({y, z, x} : Set ℝ²) = {x, y, z} by ext w; simp [or_comm, or_left_comm]])⟩
      · linarith
      · exact ⟨z, y, x, hmem_z, hmem_y, hmem_x, hzy0, hyx0,
          orient_eq_zero_of_collinear (by rwa [show ({z, y, x} : Set ℝ²) = {x, y, z} by ext w; simp [or_comm, or_left_comm]])⟩
    obtain ⟨a, b, c, haQ, hbQ, hcQ, hab, hbc, hor'⟩ := hsorted
    have hneq_slope : slope a b = slope b c := by
      rw [orient_eq_mul_slope_sub hab hbc] at hor'
      have hpos : (b 0 - a 0) * (c 0 - b 0) ≠ 0 :=
        mul_ne_zero (sub_ne_zero.mpr hab.ne') (sub_ne_zero.mpr hbc.ne')
      linarith [eq_zero_of_ne_zero_of_mul_left_eq_zero hpos hor']
    rcases Finset.mem_union.mp haQ with ha1 | ha2 <;>
    rcases Finset.mem_union.mp hbQ with hb1 | hb2 <;>
    rcases Finset.mem_union.mp hcQ with hc1 | hc2
    · exact hnt ha1 hb1 hc1 (fun e ↦ (lt_irrefl _) (e ▸ hab))
        (fun e ↦ (lt_irrefl _) (e ▸ hbc)) (fun e ↦ (lt_irrefl _) (e ▸ (hab.trans hbc)))
        (collinear_of_orient_eq_zero hor')
    · have h1 : |slope a b| ≤ Mslope := Finset.le_sup' (f := fun pq : ℝ² × ℝ² ↦ |slope pq.1 pq.2|)
        (b := (a, b)) (Finset.mem_offDiag.mpr ⟨ha1, hb1, fun e ↦ hab.ne (congrArg (fun z : ℝ² ↦ z 0) e)⟩)
      linarith [hcross_slope b hb1 c hc2, le_abs_self (slope a b)]
    · linarith [hsep c hc1 b hb2]
    · obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb2
      obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hc2
      have hbc_s : slope (shift b') (shift c') = slope b' c' := hshift_slope b' c'
      have h1 : |slope b' c'| ≤ Mslope := Finset.le_sup' (f := fun pq : ℝ² × ℝ² ↦ |slope pq.1 pq.2|)
        (b := (b', c')) (Finset.mem_offDiag.mpr ⟨hb', hc', fun e ↦ hbc.ne (congrArg (fun z : ℝ² ↦ (shift z) 0) e)⟩)
      linarith [hcross_slope a ha1 (shift b') (Finset.mem_image_of_mem shift hb'), le_abs_self (slope b' c')]
    · linarith [hsep b hb1 a ha2]
    · linarith [hsep b hb1 a ha2]
    · linarith [hsep c hc1 a ha2]
    · obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha2
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb2
      obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hc2
      have hor_p : orient a' b' c' = 0 := by
        dsimp only [shift] at hor'
        unfold orient at hor' ⊢
        simp only [mkPt_zero, mkPt_one] at hor'
        linarith
      exact hnt ha' hb' hc' (fun e ↦ (lt_irrefl _) (e ▸ hab))
        (fun e ↦ (lt_irrefl _) (e ▸ hbc)) (fun e ↦ (lt_irrefl _) (e ▸ (hab.trans hbc)))
        (collinear_of_orient_eq_zero hor_p)
  have hcapQ : capCount Q ≤ (j + 2) * capCount P := by
    let capsQ := Q.powerset.filter (fun S : Finset ℝ² ↦ S.Nonempty ∧ IsCap S)
    let capsP := P.powerset.filter (fun S : Finset ℝ² ↦ S.Nonempty ∧ IsCap S)
    let optP := insert (none : Option ℝ²) (P.image some)
    have hoptP_card : optP.card ≤ j + 1 := by
      calc (insert none (P.image some)).card ≤ (P.image some).card + 1 := Finset.card_insert_le _ _
        _ ≤ P.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ = j + 1 := by rw [hcard]
    let pureP := capsQ.filter (fun S ↦ ¬(S ∩ P2).Nonempty)
    let hitP2 := capsQ.filter (fun S ↦ (S ∩ P2).Nonempty)
    have hsplit : capsQ.card = pureP.card + hitP2.card := by
      have h := Finset.card_filter_add_card_filter_not (s := capsQ) (p := fun S ↦ (S ∩ P2).Nonempty)
      change hitP2.card + pureP.card = capsQ.card at h
      omega
    have hpure_le : pureP.card ≤ capsP.card := by
      refine Finset.card_le_card fun S hS ↦ ?_
      simp only [pureP, capsQ, capsP, Finset.mem_filter, Finset.mem_powerset] at hS ⊢
      refine ⟨?_, hS.1.2⟩
      intro z hz
      rcases Finset.mem_union.mp (hS.1.1 hz) with hz1 | hz2
      · exact hz1
      · exact absurd ⟨z, Finset.mem_inter.mpr ⟨hz, hz2⟩⟩ hS.2
    let enc : Finset ℝ² → Finset ℝ² × Option ℝ² := fun S ↦
      let sp1 := S ∩ P
      (P.filter (fun z ↦ shift z ∈ S), if h1 : sp1.Nonempty then some h1.choose else none)
    have hhit_le : hitP2.card ≤ (capsP ×ˢ optP).card := by
      refine Finset.card_le_card_of_injOn enc ?_ ?_
      · intro S hS
        simp only [hitP2, capsQ, Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hS
        obtain ⟨⟨_, _, hScap⟩, hne2⟩ := hS
        simp only [enc, Finset.mem_coe, Finset.mem_product, capsP, optP,
          Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_image]
        refine ⟨⟨Finset.filter_subset _ _, ?_, ?_⟩, ?_⟩
        · obtain ⟨v, hv⟩ := hne2
          obtain ⟨w, hwP, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hv).2
          exact ⟨w, Finset.mem_filter.mpr ⟨hwP, (Finset.mem_inter.mp hv).1⟩⟩
        · intro a ha b hb c hc hab hbc
          have h := hScap (shift a) (Finset.mem_filter.mp ha).2 (shift b) (Finset.mem_filter.mp hb).2
            (shift c) (Finset.mem_filter.mp hc).2 (by simp [shift]; linarith) (by simp [shift]; linarith)
          dsimp only [shift] at h
          unfold orient at h ⊢
          simp only [mkPt_zero, mkPt_one] at h; linarith
        · split_ifs with h1
          · right; exact ⟨h1.choose, (Finset.mem_inter.mp h1.choose_spec).2, rfl⟩
          · left; rfl
      · intro S1 hS1 S2 hS2 hEq
        simp only [hitP2, capsQ, Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hS1 hS2
        obtain ⟨⟨hS1Q, _, hS1cap⟩, hne1⟩ := hS1
        obtain ⟨⟨hS2Q, _, hS2cap⟩, hne2⟩ := hS2
        simp only [enc, Prod.mk.injEq] at hEq
        have hcard_inter_le_one : ∀ S : Finset ℝ², (S ∩ P2).Nonempty → IsCap S → (S ∩ P).card ≤ 1 := by
          intro S ⟨v, hv⟩ hScap
          refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
          by_contra hab
          have haS : a ∈ S := (Finset.mem_inter.mp ha).1
          have haP : a ∈ P := (Finset.mem_inter.mp ha).2
          have hbS : b ∈ S := (Finset.mem_inter.mp hb).1
          have hbP : b ∈ P := (Finset.mem_inter.mp hb).2
          have hvS : v ∈ S := (Finset.mem_inter.mp hv).1
          have hvP2 : v ∈ P2 := (Finset.mem_inter.mp hv).2
          have habx : a 0 ≠ b 0 := fun e ↦ hab (hdx a haP b hbP e)
          rcases lt_or_gt_of_ne habx with hlt | hgt
          · have h1 := (orient_lt_zero_iff_slope_lt hlt (hsep b hbP v hvP2)).mp
              (hScap a haS b hbS v hvS hlt (hsep b hbP v hvP2))
            have h2 : |slope a b| ≤ Mslope :=
              Finset.le_sup' (f := fun pq : ℝ² × ℝ² ↦ |slope pq.1 pq.2|)
                (b := (a, b)) (Finset.mem_offDiag.mpr ⟨haP, hbP, hab⟩)
            linarith [hcross_slope b hbP v hvP2, le_abs_self (slope a b)]
          · have h1 := (orient_lt_zero_iff_slope_lt hgt (hsep a haP v hvP2)).mp
              (hScap b hbS a haS v hvS hgt (hsep a haP v hvP2))
            have h2 : |slope b a| ≤ Mslope :=
              Finset.le_sup' (f := fun pq : ℝ² × ℝ² ↦ |slope pq.1 pq.2|)
                (b := (b, a)) (Finset.mem_offDiag.mpr ⟨hbP, haP, Ne.symm hab⟩)
            linarith [hcross_slope a haP v hvP2, le_abs_self (slope b a)]
        have hinter1 : S1 ∩ P = S2 ∩ P := by
          by_cases h1 : (S1 ∩ P).Nonempty <;> by_cases h2 : (S2 ∩ P).Nonempty
          · simp only [h1, h2, dite_true, Option.some.injEq] at hEq
            have e1 : S1 ∩ P = {h1.choose} :=
              Finset.eq_singleton_iff_unique_mem.mpr ⟨h1.choose_spec, fun z hz ↦
                Finset.card_le_one.mp (hcard_inter_le_one S1 hne1 hS1cap) z hz h1.choose h1.choose_spec⟩
            have e2 : S2 ∩ P = {h2.choose} :=
              Finset.eq_singleton_iff_unique_mem.mpr ⟨h2.choose_spec, fun z hz ↦
                Finset.card_le_one.mp (hcard_inter_le_one S2 hne2 hS2cap) z hz h2.choose h2.choose_spec⟩
            rw [e1, e2, hEq.2]
          · simp [h1, h2] at hEq
          · simp [h1, h2] at hEq
          · rw [Finset.not_nonempty_iff_eq_empty.mp h1, Finset.not_nonempty_iff_eq_empty.mp h2]
        have hinter2 : S1 ∩ P2 = S2 ∩ P2 := by
          ext z; constructor
          · intro hz
            obtain ⟨w, hwP, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hz).2
            have hw : w ∈ P.filter (fun u ↦ shift u ∈ S1) := Finset.mem_filter.mpr ⟨hwP, (Finset.mem_inter.mp hz).1⟩
            rw [hEq.1] at hw
            exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hw).2, Finset.mem_image_of_mem shift hwP⟩
          · intro hz
            obtain ⟨w, hwP, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hz).2
            have hw : w ∈ P.filter (fun u ↦ shift u ∈ S2) := Finset.mem_filter.mpr ⟨hwP, (Finset.mem_inter.mp hz).1⟩
            rw [← hEq.1] at hw
            exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hw).2, Finset.mem_image_of_mem shift hwP⟩
        calc S1 = (S1 ∩ P) ∪ (S1 ∩ P2) := by
              rw [← Finset.inter_union_distrib_left]; exact (Finset.inter_eq_left.mpr hS1Q).symm
          _ = (S2 ∩ P) ∪ (S2 ∩ P2) := by rw [hinter1, hinter2]
          _ = S2 := by
              rw [← Finset.inter_union_distrib_left]; exact Finset.inter_eq_left.mpr hS2Q
    calc capCount Q = pureP.card + hitP2.card := hsplit
      _ ≤ capsP.card + (capsP ×ˢ optP).card := Nat.add_le_add hpure_le hhit_le
      _ = capsP.card + capsP.card * optP.card := by rw [Finset.card_product]
      _ ≤ capsP.card + capsP.card * (j + 1) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hoptP_card) _
      _ = (j + 2) * capCount P := by change capsP.card + capsP.card * (j + 1) = (j + 2) * capsP.card; ring
  have hcupQ : cupCount Q ≤ (j + 2) * cupCount P := by
    let cupsQ := Q.powerset.filter (fun S : Finset ℝ² ↦ S.Nonempty ∧ IsCup S)
    let cupsP := P.powerset.filter (fun S : Finset ℝ² ↦ S.Nonempty ∧ IsCup S)
    let optP := insert (none : Option ℝ²) (P.image some)
    have hoptP_card : optP.card ≤ j + 1 := by
      calc (insert none (P.image some)).card ≤ (P.image some).card + 1 := Finset.card_insert_le _ _
        _ ≤ P.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ = j + 1 := by rw [hcard]
    let pureP2 := cupsQ.filter (fun S ↦ ¬(S ∩ P).Nonempty)
    let hitP := cupsQ.filter (fun S ↦ (S ∩ P).Nonempty)
    have hsplit : cupsQ.card = pureP2.card + hitP.card := by
      have h := Finset.card_filter_add_card_filter_not (s := cupsQ) (p := fun S ↦ (S ∩ P).Nonempty)
      change hitP.card + pureP2.card = cupsQ.card at h
      omega
    have hpure2_le : pureP2.card ≤ cupsP.card := by
      refine Finset.card_le_card_of_injOn (fun S ↦ P.filter (fun z ↦ shift z ∈ S)) ?_ ?_
      · intro S hS
        simp only [pureP2, cupsQ, cupsP, Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hS ⊢
        obtain ⟨⟨hSQ, ⟨v, hv⟩, hScup⟩, hno1⟩ := hS
        have hv2 : v ∈ P2 := by
          rcases Finset.mem_union.mp (hSQ hv) with h1 | h2
          · exact absurd ⟨v, Finset.mem_inter.mpr ⟨hv, h1⟩⟩ hno1
          · exact h2
        obtain ⟨w, hwP, rfl⟩ := Finset.mem_image.mp hv2
        refine ⟨Finset.filter_subset _ _, ⟨w, Finset.mem_filter.mpr ⟨hwP, hv⟩⟩, ?_⟩
        intro a ha b hb c hc hab hbc
        have h := hScup (shift a) (Finset.mem_filter.mp ha).2 (shift b) (Finset.mem_filter.mp hb).2
          (shift c) (Finset.mem_filter.mp hc).2 (by simp [shift]; linarith) (by simp [shift]; linarith)
        dsimp only [shift] at h
        unfold orient at h ⊢
        simp only [mkPt_zero, mkPt_one] at h; linarith
      · intro S1 hS1 S2 hS2 hEq
        simp only [pureP2, cupsQ, Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hS1 hS2
        ext z; constructor
        · intro hz
          have hz2 : z ∈ P2 := by
            rcases Finset.mem_union.mp (hS1.1.1 hz) with h1 | h2
            · exact absurd ⟨z, Finset.mem_inter.mpr ⟨hz, h1⟩⟩ hS1.2
            · exact h2
          obtain ⟨w, hwP, rfl⟩ := Finset.mem_image.mp hz2
          have hw : w ∈ P.filter (fun u ↦ shift u ∈ S1) := Finset.mem_filter.mpr ⟨hwP, hz⟩
          dsimp only at hEq
          rw [hEq] at hw
          exact (Finset.mem_filter.mp hw).2
        · intro hz
          have hz2 : z ∈ P2 := by
            rcases Finset.mem_union.mp (hS2.1.1 hz) with h1 | h2
            · exact absurd ⟨z, Finset.mem_inter.mpr ⟨hz, h1⟩⟩ hS2.2
            · exact h2
          obtain ⟨w, hwP, rfl⟩ := Finset.mem_image.mp hz2
          have hw : w ∈ P.filter (fun u ↦ shift u ∈ S2) := Finset.mem_filter.mpr ⟨hwP, hz⟩
          dsimp only at hEq
          rw [← hEq] at hw
          exact (Finset.mem_filter.mp hw).2
    let enc2 : Finset ℝ² → Finset ℝ² × Option ℝ² := fun S ↦
      let sp2 := P.filter (fun z ↦ shift z ∈ S)
      (S ∩ P, if h2 : sp2.Nonempty then some h2.choose else none)
    have hhit_le : hitP.card ≤ (cupsP ×ˢ optP).card := by
      refine Finset.card_le_card_of_injOn enc2 ?_ ?_
      · intro S hS
        simp only [hitP, cupsQ, Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hS
        obtain ⟨⟨_, _, hScup⟩, hne1⟩ := hS
        simp only [enc2, Finset.mem_coe, Finset.mem_product, cupsP, optP, Finset.mem_filter,
          Finset.mem_powerset, Finset.mem_insert, Finset.mem_image]
        refine ⟨⟨Finset.inter_subset_right, hne1,
          fun a ha b hb c hc ↦ hScup a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1 c (Finset.mem_inter.mp hc).1⟩, ?_⟩
        split_ifs with h2
        · right; exact ⟨h2.choose, (Finset.mem_filter.mp h2.choose_spec).1, rfl⟩
        · left; rfl
      · intro S1 hS1 S2 hS2 hEq
        simp only [hitP, cupsQ, Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hS1 hS2
        obtain ⟨⟨hS1Q, _, hS1cup⟩, hne1⟩ := hS1
        obtain ⟨⟨hS2Q, _, hS2cup⟩, hne2⟩ := hS2
        simp only [enc2, Prod.mk.injEq] at hEq
        have hcard_inter2_le_one : ∀ S : Finset ℝ², (S ∩ P).Nonempty → IsCup S →
            (P.filter (fun z ↦ shift z ∈ S)).card ≤ 1 := by
          intro S ⟨u, hu⟩ hScup
          refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
          by_contra hab
          have haP : a ∈ P := (Finset.mem_filter.mp ha).1
          have haS : shift a ∈ S := (Finset.mem_filter.mp ha).2
          have hbP : b ∈ P := (Finset.mem_filter.mp hb).1
          have hbS : shift b ∈ S := (Finset.mem_filter.mp hb).2
          have huS : u ∈ S := (Finset.mem_inter.mp hu).1
          have huP : u ∈ P := (Finset.mem_inter.mp hu).2
          have habx : a 0 ≠ b 0 := fun e ↦ hab (hdx a haP b hbP e)
          rcases lt_or_gt_of_ne habx with hlt | hgt
          · have h1 := (orient_pos_iff_slope_lt (hsep u huP (shift a) (Finset.mem_image_of_mem shift haP))
              (by simp [shift]; linarith)).mp
              (hScup u huS (shift a) haS (shift b) hbS (hsep u huP (shift a) (Finset.mem_image_of_mem shift haP))
                (by simp [shift]; linarith))
            rw [hshift_slope] at h1
            have h2 : |slope a b| ≤ Mslope :=
              Finset.le_sup' (f := fun pq : ℝ² × ℝ² ↦ |slope pq.1 pq.2|)
                (b := (a, b)) (Finset.mem_offDiag.mpr ⟨haP, hbP, hab⟩)
            linarith [hcross_slope u huP (shift a) (Finset.mem_image_of_mem shift haP), le_abs_self (slope a b)]
          · have h1 := (orient_pos_iff_slope_lt (hsep u huP (shift b) (Finset.mem_image_of_mem shift hbP))
              (by simp [shift]; linarith)).mp
              (hScup u huS (shift b) hbS (shift a) haS (hsep u huP (shift b) (Finset.mem_image_of_mem shift hbP))
                (by simp [shift]; linarith))
            rw [hshift_slope] at h1
            have h2 : |slope b a| ≤ Mslope :=
              Finset.le_sup' (f := fun pq : ℝ² × ℝ² ↦ |slope pq.1 pq.2|)
                (b := (b, a)) (Finset.mem_offDiag.mpr ⟨hbP, haP, Ne.symm hab⟩)
            linarith [hcross_slope u huP (shift b) (Finset.mem_image_of_mem shift hbP), le_abs_self (slope b a)]
        have hinter2 : S1 ∩ P2 = S2 ∩ P2 := by
          have hf12 : P.filter (fun z ↦ shift z ∈ S1) = P.filter (fun z ↦ shift z ∈ S2) := by
            by_cases h1 : (P.filter (fun z ↦ shift z ∈ S1)).Nonempty <;>
            by_cases h2 : (P.filter (fun z ↦ shift z ∈ S2)).Nonempty
            · simp only [h1, h2, dite_true, Option.some.injEq] at hEq
              have e1 : P.filter (fun z ↦ shift z ∈ S1) = {h1.choose} :=
                Finset.eq_singleton_iff_unique_mem.mpr ⟨h1.choose_spec, fun z hz ↦
                  Finset.card_le_one.mp (hcard_inter2_le_one S1 hne1 hS1cup) z hz h1.choose h1.choose_spec⟩
              have e2 : P.filter (fun z ↦ shift z ∈ S2) = {h2.choose} :=
                Finset.eq_singleton_iff_unique_mem.mpr ⟨h2.choose_spec, fun z hz ↦
                  Finset.card_le_one.mp (hcard_inter2_le_one S2 hne2 hS2cup) z hz h2.choose h2.choose_spec⟩
              rw [e1, e2, hEq.2]
            · simp [h1, h2] at hEq
            · simp [h1, h2] at hEq
            · rw [Finset.not_nonempty_iff_eq_empty.mp h1, Finset.not_nonempty_iff_eq_empty.mp h2]
          ext z; constructor
          · intro hz
            obtain ⟨w, hwP, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hz).2
            have hw : w ∈ P.filter (fun u ↦ shift u ∈ S1) := Finset.mem_filter.mpr ⟨hwP, (Finset.mem_inter.mp hz).1⟩
            rw [hf12] at hw
            exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hw).2, Finset.mem_image_of_mem shift hwP⟩
          · intro hz
            obtain ⟨w, hwP, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hz).2
            have hw : w ∈ P.filter (fun u ↦ shift u ∈ S2) := Finset.mem_filter.mpr ⟨hwP, (Finset.mem_inter.mp hz).1⟩
            rw [← hf12] at hw
            exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hw).2, Finset.mem_image_of_mem shift hwP⟩
        calc S1 = (S1 ∩ P) ∪ (S1 ∩ P2) := by
              rw [← Finset.inter_union_distrib_left]; exact (Finset.inter_eq_left.mpr hS1Q).symm
          _ = (S2 ∩ P) ∪ (S2 ∩ P2) := by rw [hEq.1, hinter2]
          _ = S2 := by
              rw [← Finset.inter_union_distrib_left]; exact Finset.inter_eq_left.mpr hS2Q
    calc cupCount Q = pureP2.card + hitP.card := hsplit
      _ ≤ cupsP.card + (cupsP ×ˢ optP).card := Nat.add_le_add hpure2_le hhit_le
      _ = cupsP.card + cupsP.card * optP.card := by rw [Finset.card_product]
      _ ≤ cupsP.card + cupsP.card * (j + 1) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hoptP_card) _
      _ = (j + 2) * cupCount P := by change cupsP.card + cupsP.card * (j + 1) = (j + 2) * cupsP.card; ring
  calc g (2 * j) ≤ capCount Q * cupCount Q := g_le hQcard hQnt hQdx
    _ ≤ ((j + 2) * capCount P) * ((j + 2) * cupCount P) := Nat.mul_le_mul hcapQ hcupQ
    _ = (j + 2) ^ 2 * (capCount P * cupCount P) := by ring
    _ = (j + 2) ^ 2 * g j := by rw [g, ← hm]

end Chain838

end

section
open scoped BigOperators EuclideanGeometry
open Filter Asymptotics EuclideanGeometry

namespace Chain838

/- ### Base value and doubling upper bound -/

theorem g_one : g 1 = 1 := by
  classical
  have hlo : 1 ≤ g 1 := one_le_g (by norm_num)
  have hhi : g 1 ≤ capCount (parabolaSet 1) * cupCount (parabolaSet 1) :=
    g_le (parabolaSet_card 1) (parabolaSet_nonTrilinear 1) (parabolaSet_isDistinctX 1)
  have hcap : capCount (parabolaSet 1) ≤ 1 := by
    unfold capCount
    have hcard : (parabolaSet 1).powerset.card = 2 := by simp [parabolaSet_card]
    have hne : (∅ : Finset ℝ²) ∈ (parabolaSet 1).powerset := by simp
    have hnot : (∅ : Finset ℝ²) ∉ (parabolaSet 1).powerset.filter
        (fun S : Finset ℝ² ↦ S.Nonempty ∧ IsCap S) := by simp
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ _, fun e ↦ hnot (by rw [e]; exact hne)⟩)
    omega
  have hcup : cupCount (parabolaSet 1) ≤ 1 := by
    unfold cupCount
    have hcard : (parabolaSet 1).powerset.card = 2 := by simp [parabolaSet_card]
    have hne : (∅ : Finset ℝ²) ∈ (parabolaSet 1).powerset := by simp
    have hnot : (∅ : Finset ℝ²) ∉ (parabolaSet 1).powerset.filter
        (fun S : Finset ℝ² ↦ S.Nonempty ∧ IsCup S) := by simp
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ _, fun e ↦ hnot (by rw [e]; exact hne)⟩)
    omega
  have : g 1 ≤ 1 := hhi.trans (by nlinarith)
  omega

/- Clean all-`k` doubling bound: `log₂ g(2^k) ≤ k² + 3k` for all `k : ℕ`. -/
theorem log2_g_two_pow_le_quad (k : ℕ) :
    Real.logb 2 (g (2 ^ k) : ℝ) ≤ (k : ℝ) ^ 2 + 3 * (k : ℝ) := by
  have h1 : g 2 ≤ 9 := by
    have := g_double_le (j := 1) le_rfl
    rw [g_one] at this; norm_num at this; exact this
  have hlog2_9 : Real.logb 2 (9 : ℝ) ≤ 4 := by
    calc Real.logb 2 (9 : ℝ)
        ≤ Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
      _ = 4 := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
  induction k with
  | zero => simp [g_one]
  | succ k ih =>
      by_cases hk : k = 0
      · subst hk
        have hpos2 : (0 : ℝ) < (g 2 : ℝ) := Nat.cast_pos.mpr (one_le_g (by norm_num))
        calc Real.logb 2 (g (2 ^ (0 + 1)) : ℝ)
            = Real.logb 2 (g 2 : ℝ) := by norm_num
          _ ≤ Real.logb 2 (9 : ℝ) := Real.logb_le_logb_of_le (by norm_num) hpos2 (by exact_mod_cast h1)
          _ ≤ 4 := hlog2_9
          _ = ((0 + 1 : ℕ) : ℝ) ^ 2 + 3 * ((0 + 1 : ℕ) : ℝ) := by norm_num
      · have hpos_j : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have hstep : g (2 ^ (k + 1)) ≤ (2 ^ k + 2) ^ 2 * g (2 ^ k) := by
          rw [show 2 ^ (k + 1) = 2 * 2 ^ k by ring]
          exact g_double_le hpos_j
        have h2k_le : (2 ^ k + 2 : ℕ) ≤ 2 ^ (k + 1) := by
          have : 2 ≤ 2 ^ k := by
            have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 1 ≤ k)
            simpa using this
          rw [show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by ring]; omega
        have hstep' : g (2 ^ (k + 1)) ≤ (2 ^ (k + 1)) ^ 2 * g (2 ^ k) :=
          hstep.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2k_le 2))
        have hg_pos : (0 : ℝ) < (g (2 ^ k) : ℝ) := Nat.cast_pos.mpr (one_le_g hpos_j)
        have hgn_pos : (0 : ℝ) < (g (2 ^ (k + 1)) : ℝ) := Nat.cast_pos.mpr (one_le_g Nat.one_le_two_pow)
        have hlog_step : Real.logb 2 (g (2 ^ (k + 1)) : ℝ) ≤
            2 * ((k : ℝ) + 1) + Real.logb 2 (g (2 ^ k) : ℝ) := by
          calc Real.logb 2 (g (2 ^ (k + 1)) : ℝ)
              ≤ Real.logb 2 (((2 ^ (k + 1) : ℕ) ^ 2 * g (2 ^ k) : ℕ) : ℝ) :=
                Real.logb_le_logb_of_le (by norm_num) hgn_pos (Nat.cast_le.mpr hstep')
            _ = Real.logb 2 ((2 : ℝ) ^ (2 * (k + 1)) * (g (2 ^ k) : ℝ)) := by
                congr 1; push_cast; ring
            _ = Real.logb 2 ((2 : ℝ) ^ (2 * (k + 1))) + Real.logb 2 (g (2 ^ k) : ℝ) :=
                Real.logb_mul (by positivity) hg_pos.ne'
            _ = 2 * ((k : ℝ) + 1) + Real.logb 2 (g (2 ^ k) : ℝ) := by
                rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; push_cast; ring
        have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := Nat.cast_succ k
        rw [hcast]; nlinarith

/- For every `n ≥ 1`, `log₂ g(n) ≤ (log₂ n)² + 5 log₂ n + 4`. -/
theorem log2_g_le_quad {n : ℕ} (hn : 1 ≤ n) :
    Real.logb 2 (g n : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ 2 + 5 * Real.logb 2 (n : ℝ) + 4 := by
  let k : ℕ := Nat.log 2 n + 1
  have hn_le : n ≤ 2 ^ k := (Nat.lt_pow_succ_log_self (by norm_num) n).le
  have hk_le : (k : ℝ) ≤ Real.logb 2 (n : ℝ) + 1 := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog : (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
    have hk_eq : (k : ℝ) = (Nat.log 2 n : ℝ) + 1 := Nat.cast_succ _
    linarith
  have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have hgn_pos : (0 : ℝ) < (g n : ℝ) := Nat.cast_pos.mpr (one_le_g hn)
  calc Real.logb 2 (g n : ℝ)
      ≤ Real.logb 2 (g (2 ^ k) : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) hgn_pos (Nat.cast_le.mpr (g_mono hn_le))
    _ ≤ (k : ℝ) ^ 2 + 3 * (k : ℝ) := log2_g_two_pow_le_quad k
    _ ≤ (Real.logb 2 (n : ℝ) + 1) ^ 2 + 3 * (Real.logb 2 (n : ℝ) + 1) := by
        have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith
    _ = (Real.logb 2 (n : ℝ)) ^ 2 + 5 * Real.logb 2 (n : ℝ) + 4 := by ring

/- Upper bound for `c_bin ≤ 1` in Section 8.1: eventually `log₂ g(n) / (log₂ n)² ≤ 1 + ε`. -/
theorem log2_g_div_sq_eventually_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Real.logb 2 (g n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2 ≤ 1 + ε := by
  have hL_lim : Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) atTop atTop :=
    Real.tendsto_logb_atTop (by norm_num) |>.comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ), hL_lim.eventually_ge_atTop (10 / ε)] with n hn hL
  have hL_pos : 0 < Real.logb 2 (n : ℝ) := lt_of_lt_of_le (div_pos (by norm_num) hε) hL
  have hquad := log2_g_le_quad (by omega : 1 ≤ n)
  rw [div_le_iff₀ (sq_pos_of_pos hL_pos)]
  have h1 : 5 * Real.logb 2 (n : ℝ) + 4 ≤ 9 * Real.logb 2 (n : ℝ) := by
    have : 1 ≤ Real.logb 2 (n : ℝ) := by
      calc (1 : ℝ) = Real.logb 2 (2 : ℝ) := (Real.logb_self_eq_one (by norm_num)).symm
        _ ≤ Real.logb 2 (n : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
    linarith
  have h2 : 10 ≤ Real.logb 2 (n : ℝ) * ε := (div_le_iff₀ hε).mp hL
  nlinarith

/- ### Ending caps and cups with slope threshold (§2.1) -/

/- Caps in `X` ending at `v` with all earlier points having chord slope to `v` at least `t`.
For a cap, slopes strictly decrease from left to right, so this is equivalent to last slope ≥ `t`. -/
noncomputable def endingCapsAt (X : Finset ℝ²) (v : ℝ²) (t : ℝ) : Finset (Finset ℝ²) :=
  open scoped Classical in
  X.powerset.filter fun S ↦
    IsCap S ∧ v ∈ S ∧ (∀ w ∈ S, w 0 ≤ v 0) ∧ (∀ w ∈ S, w ≠ v → t ≤ slope w v)

/- Cups in `X` ending at `v` with all earlier points having chord slope to `v` at most `t`. -/
noncomputable def endingCupsAt (X : Finset ℝ²) (v : ℝ²) (t : ℝ) : Finset (Finset ℝ²) :=
  open scoped Classical in
  X.powerset.filter fun S ↦
    IsCup S ∧ v ∈ S ∧ (∀ w ∈ S, w 0 ≤ v 0) ∧ (∀ w ∈ S, w ≠ v → slope w v ≤ t)

theorem singleton_mem_endingCapsAt {X : Finset ℝ²} {v : ℝ²} (hv : v ∈ X) (t : ℝ) :
    ({v} : Finset ℝ²) ∈ endingCapsAt X v t := by
  classical
  unfold endingCapsAt
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff]
  refine ⟨hv, ?_, Finset.mem_singleton_self v, fun w hw ↦ by rw [Finset.mem_singleton.mp hw],
    fun w hw hne ↦ absurd (Finset.mem_singleton.mp hw) hne⟩
  intro a ha b hb c hc hab _
  simp only [Finset.mem_singleton] at ha hb hc
  subst ha; subst hb; exact absurd hab (lt_irrefl _)

theorem singleton_mem_endingCupsAt {X : Finset ℝ²} {v : ℝ²} (hv : v ∈ X) (t : ℝ) :
    ({v} : Finset ℝ²) ∈ endingCupsAt X v t := by
  classical
  unfold endingCupsAt
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff]
  refine ⟨hv, ?_, Finset.mem_singleton_self v, fun w hw ↦ by rw [Finset.mem_singleton.mp hw],
    fun w hw hne ↦ absurd (Finset.mem_singleton.mp hw) hne⟩
  intro a ha b hb c hc hab _
  simp only [Finset.mem_singleton] at ha hb hc
  subst ha; subst hb; exact absurd hab (lt_irrefl _)

theorem one_le_endingCapsAt_card {X : Finset ℝ²} {v : ℝ²} (hv : v ∈ X) (t : ℝ) :
    1 ≤ (endingCapsAt X v t).card :=
  Finset.card_pos.mpr ⟨{v}, singleton_mem_endingCapsAt hv t⟩

theorem one_le_endingCupsAt_card {X : Finset ℝ²} {v : ℝ²} (hv : v ∈ X) (t : ℝ) :
    1 ≤ (endingCupsAt X v t).card :=
  Finset.card_pos.mpr ⟨{v}, singleton_mem_endingCupsAt hv t⟩

theorem endingCapsAt_card_le_capCount (X : Finset ℝ²) (v : ℝ²) (t : ℝ) :
    (endingCapsAt X v t).card ≤ capCount X := by
  classical
  unfold endingCapsAt capCount
  refine Finset.card_le_card fun S hS ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
  exact ⟨hS.1, ⟨v, hS.2.2.1⟩, hS.2.1⟩

theorem endingCupsAt_card_le_cupCount (X : Finset ℝ²) (v : ℝ²) (t : ℝ) :
    (endingCupsAt X v t).card ≤ cupCount X := by
  classical
  unfold endingCupsAt cupCount
  refine Finset.card_le_card fun S hS ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
  exact ⟨hS.1, ⟨v, hS.2.2.1⟩, hS.2.1⟩

theorem endingCapsAt_antitone (X : Finset ℝ²) (v : ℝ²) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    endingCapsAt X v t₂ ⊆ endingCapsAt X v t₁ := by
  classical
  intro S hS
  simp only [endingCapsAt, Finset.mem_filter] at hS ⊢
  exact ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, fun w hw hne ↦ h.trans (hS.2.2.2.2 w hw hne)⟩

theorem endingCupsAt_mono (X : Finset ℝ²) (v : ℝ²) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    endingCupsAt X v t₁ ⊆ endingCupsAt X v t₂ := by
  classical
  intro S hS
  simp only [endingCupsAt, Finset.mem_filter] at hS ⊢
  exact ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, fun w hw hne ↦ (hS.2.2.2.2 w hw hne).trans h⟩

/- `x_v(t) = log₂ |endingCapsAt X v t|`. -/
noncomputable def xLog (X : Finset ℝ²) (v : ℝ²) (t : ℝ) : ℝ :=
  Real.logb 2 ((endingCapsAt X v t).card : ℝ)

/- `y_v(t) = log₂ |endingCupsAt X v t|`. -/
noncomputable def yLog (X : Finset ℝ²) (v : ℝ²) (t : ℝ) : ℝ :=
  Real.logb 2 ((endingCupsAt X v t).card : ℝ)

theorem xLog_nonneg {X : Finset ℝ²} {v : ℝ²} (hv : v ∈ X) (t : ℝ) : 0 ≤ xLog X v t :=
  Real.logb_nonneg (by norm_num) (by exact_mod_cast one_le_endingCapsAt_card hv t)

theorem yLog_nonneg {X : Finset ℝ²} {v : ℝ²} (hv : v ∈ X) (t : ℝ) : 0 ≤ yLog X v t :=
  Real.logb_nonneg (by norm_num) (by exact_mod_cast one_le_endingCupsAt_card hv t)

theorem xLog_le_log_capCount {X : Finset ℝ²} {v : ℝ²} (hv : v ∈ X) (t : ℝ) :
    xLog X v t ≤ Real.logb 2 (capCount X : ℝ) :=
  Real.logb_le_logb_of_le (by norm_num)
    (Nat.cast_pos.mpr (one_le_endingCapsAt_card hv t))
    (Nat.cast_le.mpr (endingCapsAt_card_le_capCount X v t))

theorem yLog_le_log_cupCount {X : Finset ℝ²} {v : ℝ²} (hv : v ∈ X) (t : ℝ) :
    yLog X v t ≤ Real.logb 2 (cupCount X : ℝ) :=
  Real.logb_le_logb_of_le (by norm_num)
    (Nat.cast_pos.mpr (one_le_endingCupsAt_card hv t))
    (Nat.cast_le.mpr (endingCupsAt_card_le_cupCount X v t))

theorem xLog_antitone {X : Finset ℝ²} {v : ℝ²} (hv : v ∈ X) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    xLog X v t₂ ≤ xLog X v t₁ :=
  Real.logb_le_logb_of_le (by norm_num)
    (Nat.cast_pos.mpr (one_le_endingCapsAt_card hv t₂))
    (Nat.cast_le.mpr (Finset.card_le_card (endingCapsAt_antitone X v h)))

theorem yLog_mono {X : Finset ℝ²} {v : ℝ²} (hv : v ∈ X) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    yLog X v t₁ ≤ yLog X v t₂ :=
  Real.logb_le_logb_of_le (by norm_num)
    (Nat.cast_pos.mpr (one_le_endingCupsAt_card hv t₁))
    (Nat.cast_le.mpr (Finset.card_le_card (endingCupsAt_mono X v h)))

/- Doubling step for `endingCapsAt`: for `e, f ∈ X` with `e 0 < f 0` and `θ = slope e f`,
appending `f` (with or without keeping `e`) injects two disjoint copies of
`endingCapsAt X e θ` into `endingCapsAt X f θ`. -/
theorem two_mul_endingCapsAt_le {X : Finset ℝ²} (hdx : IsDistinctX X)
    (hnt : NonTrilinear (X : Set ℝ²))
    {e f : ℝ²} (he : e ∈ X) (hf : f ∈ X) (hef : e 0 < f 0) :
    2 * (endingCapsAt X e (slope e f)).card ≤ (endingCapsAt X f (slope e f)).card := by
  classical
  set θ := slope e f
  let src := endingCapsAt X e θ
  let dst := endingCapsAt X f θ
  let keep (S : Finset ℝ²) : Finset ℝ² := insert f S
  let drop (S : Finset ℝ²) : Finset ℝ² := insert f (S.erase e)
  have hstrict : ∀ w ∈ X, w 0 < e 0 → θ ≤ slope w e → θ < slope w e := by
    intro w hw hwe hle
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hor : orient w e f = 0 := by
      rw [orient_eq_mul_slope_sub hwe hef]
      change (e 0 - w 0) * (f 0 - e 0) * (θ - slope w e) = 0
      rw [heq]; ring
    exact hnt hw he hf
      (fun e1 ↦ hwe.ne (congrArg (fun z : ℝ² ↦ z 0) e1))
      (fun e2 ↦ hef.ne (congrArg (fun z : ℝ² ↦ z 0) e2))
      (fun e3 ↦ (hwe.trans hef).ne (congrArg (fun z : ℝ² ↦ z 0) e3))
      (collinear_of_orient_eq_zero hor)
  have hkeep_mem : ∀ S ∈ src, keep S ∈ dst := by
    intro S hS
    simp only [src, dst, keep, endingCapsAt, Finset.mem_filter, Finset.mem_powerset] at hS ⊢
    obtain ⟨hSX, hScap, heS, hS_le, hS_sl⟩ := hS
    have hlt_f : ∀ w ∈ S, w 0 < f 0 := fun w hw ↦ (hS_le w hw).trans_lt hef
    refine ⟨Finset.insert_subset hf hSX, ?_, Finset.mem_insert_self f S, ?_, ?_⟩
    · intro a ha b hb c hc hab hbc
      rcases Finset.mem_insert.mp ha with ha_eq | ha <;>
      rcases Finset.mem_insert.mp hb with hb_eq | hb <;>
      rcases Finset.mem_insert.mp hc with hc_eq | hc
      · rw [ha_eq, hb_eq] at hab; linarith
      · rw [ha_eq, hb_eq] at hab; linarith
      · rw [ha_eq] at hab; rw [hc_eq] at hbc; linarith
      · rw [ha_eq] at hab; linarith [hlt_f b hb]
      · rw [hb_eq, hc_eq] at hbc; linarith
      · rw [hb_eq] at hbc; linarith [hlt_f c hc]
      · rw [hc_eq] at hbc ⊢
        apply (orient_lt_zero_iff_slope_lt hab hbc).mpr
        rcases eq_or_lt_of_le (hS_le b hb) with hbx | hbx
        · have hbe : b = e := hdx b (hSX hb) e he hbx
          subst hbe
          exact hstrict a (hSX ha) hab (hS_sl a ha (fun e1 ↦ hab.ne (congrArg (fun z : ℝ² ↦ z 0) e1)))
        · have hb_gt : θ < slope b e := hstrict b (hSX hb) hbx
            (hS_sl b hb (fun e1 ↦ hbx.ne (congrArg (fun z : ℝ² ↦ z 0) e1)))
          have hbt := slope_between_of_orient_lt_zero hbx hef
            ((orient_lt_zero_iff_slope_lt hbx hef).mpr hb_gt)
          have hcap_abe := (orient_lt_zero_iff_slope_lt hab hbx).mp (hScap a ha b hb e heS hab hbx)
          linarith
      · exact hScap a ha b hb c hc hab hbc
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact le_rfl
      · exact (hlt_f w hw).le
    · intro w hw hne
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact absurd rfl hne
      · rcases eq_or_lt_of_le (hS_le w hw) with hwx | hwx
        · rw [hdx w (hSX hw) e he hwx]
        · have hw_gt := hstrict w (hSX hw) hwx
            (hS_sl w hw (fun e1 ↦ hwx.ne (congrArg (fun z : ℝ² ↦ z 0) e1)))
          have hbt := slope_between_of_orient_lt_zero hwx hef
            ((orient_lt_zero_iff_slope_lt hwx hef).mpr hw_gt)
          exact hbt.1.le
  have hdrop_mem : ∀ S ∈ src, drop S ∈ dst := by
    intro S hS
    have hk := hkeep_mem S hS
    simp only [dst, keep, drop, endingCapsAt, Finset.mem_filter, Finset.mem_powerset] at hk ⊢
    have hsub : insert f (S.erase e) ⊆ insert f S :=
      Finset.insert_subset_insert f (Finset.erase_subset e S)
    exact ⟨hsub.trans hk.1,
      fun a ha b hb c hc ↦ hk.2.1 a (hsub ha) b (hsub hb) c (hsub hc),
      Finset.mem_insert_self f _,
      fun w hw ↦ hk.2.2.2.1 w (hsub hw),
      fun w hw hne ↦ hk.2.2.2.2 w (hsub hw) hne⟩
  have hkeep_inj : Set.InjOn keep (src : Set (Finset ℝ²)) := by
    intro S1 h1 S2 h2 hEq
    have hf1 : f ∉ S1 := fun hm ↦ by
      have := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2.2.2.1 f hm; linarith
    have hf2 : f ∉ S2 := fun hm ↦ by
      have := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2.2.2.1 f hm; linarith
    have := congrArg (fun T : Finset ℝ² ↦ T.erase f) hEq
    simpa [keep, hf1, hf2] using this
  have hdrop_inj : Set.InjOn drop (src : Set (Finset ℝ²)) := by
    intro S1 h1 S2 h2 hEq
    have h1' := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
    have h2' := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
    have hf1 : f ∉ S1.erase e := fun hm ↦ by
      have := h1'.2.2.1 f (Finset.mem_erase.mp hm).2; linarith
    have hf2 : f ∉ S2.erase e := fun hm ↦ by
      have := h2'.2.2.1 f (Finset.mem_erase.mp hm).2; linarith
    have her : S1.erase e = S2.erase e := by
      have := congrArg (fun T : Finset ℝ² ↦ T.erase f) hEq
      simpa [drop, hf1, hf2] using this
    calc S1 = insert e (S1.erase e) := (Finset.insert_erase h1'.2.1).symm
      _ = insert e (S2.erase e) := by rw [her]
      _ = S2 := Finset.insert_erase h2'.2.1
  have hdisj : Disjoint (src.image keep) (src.image drop) := by
    rw [Finset.disjoint_left]
    intro T hT1 hT2
    obtain ⟨S1, hS1, rfl⟩ := Finset.mem_image.mp hT1
    obtain ⟨S2, _, hEq⟩ := Finset.mem_image.mp hT2
    have he1 : e ∈ keep S1 := Finset.mem_insert_of_mem (Finset.mem_filter.mp hS1).2.2.1
    rw [← hEq] at he1
    have hne_ef : e ≠ f := fun eq ↦ hef.ne (congrArg (fun z : ℝ² ↦ z 0) eq)
    rcases Finset.mem_insert.mp he1 with h | h
    · exact hne_ef h
    · exact (Finset.mem_erase.mp h).1 rfl
  have hsub_u : src.image keep ∪ src.image drop ⊆ dst := by
    intro T hT
    rcases Finset.mem_union.mp hT with h1 | h2
    · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp h1; exact hkeep_mem S hS
    · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp h2; exact hdrop_mem S hS
  calc 2 * src.card = src.card + src.card := by omega
    _ = (src.image keep).card + (src.image drop).card := by
        rw [Finset.card_image_of_injOn hkeep_inj, Finset.card_image_of_injOn hdrop_inj]
    _ = (src.image keep ∪ src.image drop).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ dst.card := Finset.card_le_card hsub_u

theorem xLog_sub_ge_one {X : Finset ℝ²} (hdx : IsDistinctX X) (hnt : NonTrilinear (X : Set ℝ²))
    {e f : ℝ²} (he : e ∈ X) (hf : f ∈ X) (hef : e 0 < f 0) :
    1 ≤ xLog X f (slope e f) - xLog X e (slope e f) := by
  have h2 := two_mul_endingCapsAt_le hdx hnt he hf hef
  have he_pos : (0 : ℝ) < (endingCapsAt X e (slope e f)).card :=
    Nat.cast_pos.mpr (one_le_endingCapsAt_card he _)
  have hf_pos : (0 : ℝ) < (endingCapsAt X f (slope e f)).card :=
    Nat.cast_pos.mpr (one_le_endingCapsAt_card hf _)
  unfold xLog
  have h2_cast : (2 : ℝ) * ((endingCapsAt X e (slope e f)).card : ℝ) ≤
      ((endingCapsAt X f (slope e f)).card : ℝ) := by
    exact_mod_cast h2
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (mul_pos (by norm_num) he_pos) h2_cast
  rw [Real.logb_mul (by norm_num) he_pos.ne', Real.logb_self_eq_one (by norm_num)] at hlog
  linarith

/- Symmetric doubling step for `endingCupsAt` via vertical reflection `vflip`. -/
theorem two_mul_endingCupsAt_le {X : Finset ℝ²} (hdx : IsDistinctX X)
    (hnt : NonTrilinear (X : Set ℝ²))
    {e f : ℝ²} (he : e ∈ X) (hf : f ∈ X) (hef : e 0 < f 0) :
    2 * (endingCupsAt X e (slope e f)).card ≤ (endingCupsAt X f (slope e f)).card := by
  classical
  have hslope_vf : ∀ p q : ℝ², slope (vflip p) (vflip q) = -slope p q := by
    intro p q
    unfold slope vflip
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, mkPt_zero, mkPt_one]
    ring
  have hcard_eq : ∀ v t, (endingCupsAt X v t).card =
      (endingCapsAt (X.image vflip) (vflip v) (-t)).card := by
    intro v t
    refine Finset.card_bij (fun S _ ↦ S.image vflip) ?_ ?_ ?_
    · intro S hS
      simp only [endingCupsAt, endingCapsAt, Finset.mem_filter, Finset.mem_powerset] at hS ⊢
      refine ⟨Finset.image_subset_image hS.1, vflip_isCap_of_isCup hS.2.1,
        Finset.mem_image_of_mem vflip hS.2.2.1, ?_, ?_⟩
      · intro w hw; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
        exact hS.2.2.2.1 u hu
      · intro w hw hne; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
        rw [hslope_vf]
        have hne' : u ≠ v := fun eq ↦ hne (by rw [eq])
        linarith [hS.2.2.2.2 u hu hne']
    · intro S1 _ S2 _ hEq
      exact Finset.image_injective vflip.injective hEq
    · intro T hT
      simp only [endingCapsAt, Finset.mem_filter, Finset.mem_powerset] at hT
      refine ⟨T.image vflip, ?_, ?_⟩
      · simp only [endingCupsAt, Finset.mem_filter, Finset.mem_powerset]
        have hsub : T.image vflip ⊆ X := by
          intro u hu; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hT.1 hw)
          have : vflip (vflip x) = x := vflip.left_inv x
          rw [this]; exact hx
        refine ⟨hsub, vflip_isCup_of_isCap hT.2.1, ?_, ?_, ?_⟩
        · have hv := Finset.mem_image_of_mem vflip hT.2.2.1
          have hvf_inv : ∀ p : ℝ², vflip (vflip p) = p := fun p ↦ by apply pt_ext <;> simp [vflip]
          change vflip (vflip v) ∈ T.image vflip at hv
          rwa [hvf_inv v] at hv
        · intro u hu; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
          have := hT.2.2.2.1 w hw
          have hv0 : (vflip v) 0 = v 0 := rfl
          have hw0 : (vflip w) 0 = w 0 := rfl
          linarith
        · intro u hu hne; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
          have hvf_inv : ∀ p : ℝ², vflip (vflip p) = p := fun p ↦ by apply pt_ext <;> simp [vflip]
          have hne' : w ≠ vflip v := fun eq ↦ hne (by rw [eq, hvf_inv v])
          have hsl := hT.2.2.2.2 w hw hne'
          have : slope (vflip w) v = -slope w (vflip v) := by
            have := hslope_vf w (vflip v)
            rwa [hvf_inv v] at this
          linarith
      · have hvf_inv : ∀ p : ℝ², vflip (vflip p) = p := fun p ↦ by apply pt_ext <;> simp [vflip]
        ext z; constructor
        · intro hz; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
          rwa [hvf_inv w]
        · intro hz
          exact Finset.mem_image.mpr ⟨vflip z, Finset.mem_image_of_mem vflip hz, hvf_inv z⟩
  have hdx' : IsDistinctX (X.image vflip) := by
    intro a ha b hb hab
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
    rw [hdx p hp q hq hab]
  have hnt' : NonTrilinear ((X.image vflip : Finset ℝ²) : Set ℝ²) := by
    intro x hx y hy z hz hxy hyz hxz hc
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    apply hnt hx' hy' hz' (fun e1 ↦ hxy (by rw [e1])) (fun e2 ↦ hyz (by rw [e2]))
      (fun e3 ↦ hxz (by rw [e3]))
    exact collinear_of_orient_eq_zero (by
      have := orient_eq_zero_of_collinear hc; rw [vflip_orient] at this; linarith)
  rw [hcard_eq e (slope e f), hcard_eq f (slope e f), ← hslope_vf e f]
  exact two_mul_endingCapsAt_le hdx' hnt' (Finset.mem_image_of_mem vflip he)
    (Finset.mem_image_of_mem vflip hf) hef

theorem yLog_sub_ge_one {X : Finset ℝ²} (hdx : IsDistinctX X) (hnt : NonTrilinear (X : Set ℝ²))
    {e f : ℝ²} (he : e ∈ X) (hf : f ∈ X) (hef : e 0 < f 0) :
    1 ≤ yLog X f (slope e f) - yLog X e (slope e f) := by
  have h2 := two_mul_endingCupsAt_le hdx hnt he hf hef
  have he_pos : (0 : ℝ) < (endingCupsAt X e (slope e f)).card :=
    Nat.cast_pos.mpr (one_le_endingCupsAt_card he _)
  unfold yLog
  have h2_cast : (2 : ℝ) * ((endingCupsAt X e (slope e f)).card : ℝ) ≤
      ((endingCupsAt X f (slope e f)).card : ℝ) := by
    exact_mod_cast h2
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (mul_pos (by norm_num) he_pos) h2_cast
  rw [Real.logb_mul (by norm_num) he_pos.ne', Real.logb_self_eq_one (by norm_num)] at hlog
  linarith

/- ### Finite monotone-path encoding `(2.3)` -/

/- Coarse path encoding `φ₁(v, i) = min { ⌊B⌋₊ - ⌊yLog X v t⌋₊ | ⌊xLog X v t / s⌋₊ ≥ i + 1 }`
(defaulting to `⌊B⌋₊` when no such `t` exists). -/
private noncomputable def pathCode1 (X : Finset ℝ²) (s : ℝ) (mA mB : ℕ) (v : ℝ²) :
    Fin mA → Fin (mB + 1) :=
  open scoped Classical in
  fun i ↦
    let P (b : ℕ) : Prop :=
      b = mB ∨ ∃ t : ℝ, (i : ℕ) + 1 ≤ ⌊xLog X v t / s⌋₊ ∧ mB - ⌊yLog X v t⌋₊ = b
    have hex : ∃ b : ℕ, P b := ⟨mB, Or.inl rfl⟩
    let bmin := Nat.find hex
    have hle : bmin ≤ mB := Nat.find_min' hex (Or.inl rfl)
    ⟨bmin, Nat.lt_succ_of_le hle⟩

/- Existence of a large joint path class `T ⊆ X` satisfying `(2.3)`. -/
set_option maxHeartbeats 2400000 in
theorem exists_path_class {X : Finset ℝ²} (hdx : IsDistinctX X) (hnt : NonTrilinear (X : Set ℝ²))
    {s : ℝ} (hs : 1 ≤ s) :
    let A := Real.logb 2 (capCount X : ℝ)
    let B := Real.logb 2 (cupCount X : ℝ)
    let Z := A + B
    ∃ T : Finset ℝ², T ⊆ X ∧
      (X.card : ℝ) ≤ (T.card : ℝ) * (2 + Z) ^ (Z / s) ∧
      ∀ e ∈ T, ∀ f ∈ T, e 0 < f 0 →
        1 ≤ xLog X f (slope e f) - xLog X e (slope e f) ∧
        xLog X f (slope e f) - xLog X e (slope e f) < s ∧
        1 ≤ yLog X f (slope e f) - yLog X e (slope e f) ∧
        yLog X f (slope e f) - yLog X e (slope e f) < s := by
  classical
  intro A B Z
  by_cases hXe : X = ∅
  · subst hXe; exact ⟨∅, Finset.Subset.refl _, by simp, fun e he ↦ by simp at he⟩
  have hXne : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr hXe
  have hA_nn : 0 ≤ A := by
    obtain ⟨v, hv⟩ := hXne
    exact (xLog_nonneg hv 0).trans (xLog_le_log_capCount hv 0)
  have hB_nn : 0 ≤ B := by
    obtain ⟨v, hv⟩ := hXne
    exact (yLog_nonneg hv 0).trans (yLog_le_log_cupCount hv 0)
  let mA : ℕ := ⌊A / s⌋₊
  let mB : ℕ := ⌊B⌋₊
  let mA' : ℕ := ⌊A⌋₊
  let mB' : ℕ := ⌊B / s⌋₊
  -- Second path code via vflip (swapping x and y roles)
  let Xf := X.image vflip
  have hcap_Xf : capCount Xf = cupCount X := by
    unfold capCount cupCount
    refine Finset.card_bij (fun S _ ↦ S.image vflip) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
      have hvf_inv : ∀ p : ℝ², vflip (vflip p) = p := fun p ↦ by apply pt_ext <;> simp [vflip]
      refine ⟨fun x hx ↦ ?_, hS.2.1.image vflip, vflip_isCup_of_isCap hS.2.2⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (hS.1 hw)
      rwa [hvf_inv z]
    · intro S1 _ S2 _ hEq; exact Finset.image_injective vflip.injective hEq
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_powerset] at hT
      have hvf_inv : ∀ p : ℝ², vflip (vflip p) = p := fun p ↦ by apply pt_ext <;> simp [vflip]
      refine ⟨T.image vflip, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.image_subset_image hT.1, hT.2.1.image vflip, vflip_isCap_of_isCup hT.2.2⟩
      · ext z; constructor
        · intro hz; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu; rwa [hvf_inv w]
        · intro hz; exact Finset.mem_image.mpr ⟨vflip z, Finset.mem_image_of_mem vflip hz, hvf_inv z⟩
  have hcup_Xf : cupCount Xf = capCount X := by
    unfold capCount cupCount
    refine Finset.card_bij (fun S _ ↦ S.image vflip) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
      have hvf_inv : ∀ p : ℝ², vflip (vflip p) = p := fun p ↦ by apply pt_ext <;> simp [vflip]
      refine ⟨fun x hx ↦ ?_, hS.2.1.image vflip, vflip_isCap_of_isCup hS.2.2⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (hS.1 hw)
      rwa [hvf_inv z]
    · intro S1 _ S2 _ hEq; exact Finset.image_injective vflip.injective hEq
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_powerset] at hT
      have hvf_inv : ∀ p : ℝ², vflip (vflip p) = p := fun p ↦ by apply pt_ext <;> simp [vflip]
      refine ⟨T.image vflip, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.image_subset_image hT.1, hT.2.1.image vflip, vflip_isCup_of_isCap hT.2.2⟩
      · ext z; constructor
        · intro hz; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu; rwa [hvf_inv w]
        · intro hz; exact Finset.mem_image.mpr ⟨vflip z, Finset.mem_image_of_mem vflip hz, hvf_inv z⟩
  let code (v : ℝ²) : (Fin mA → Fin (mB + 1)) × (Fin mB' → Fin (mA' + 1)) :=
    (pathCode1 X s mA mB v, pathCode1 Xf s mB' mA' (vflip v))
  let codes := X.image code
  have hcodes_ne : codes.Nonempty := hXne.image code
  obtain ⟨c, _, hc_max⟩ := Finset.exists_max_image codes
    (fun c' ↦ (X.filter fun v ↦ code v = c').card) hcodes_ne
  let T := X.filter fun v ↦ code v = c
  -- Cardinality bound via pigeonhole
  have hsum_card : X.card = ∑ c' ∈ codes, (X.filter fun v ↦ code v = c').card := by
    have := Finset.card_eq_sum_card_fiberwise (f := code) (s := X) (t := codes)
      (fun v hv ↦ Finset.mem_image_of_mem code hv)
    exact this
  have hle_mul : X.card ≤ codes.card * T.card := by
    rw [hsum_card]
    calc ∑ c' ∈ codes, (X.filter fun v ↦ code v = c').card
        ≤ ∑ _c' ∈ codes, T.card := Finset.sum_le_sum fun c' hc' ↦ hc_max c' hc'
      _ = codes.card * T.card := by rw [Finset.sum_const, smul_eq_mul]
  have hcodes_le : codes.card ≤ (mB + 1) ^ mA * (mA' + 1) ^ mB' := by
    calc codes.card
        ≤ Fintype.card ((Fin mA → Fin (mB + 1)) × (Fin mB' → Fin (mA' + 1))) :=
          Finset.card_le_univ _
      _ = (mB + 1) ^ mA * (mA' + 1) ^ mB' := by
          simp [Fintype.card_prod, Fintype.card_fin]
  have hcodes_real : (codes.card : ℝ) ≤ (2 + Z) ^ (Z / s) := by
    have h1 : (mB + 1 : ℝ) ≤ 2 + Z := by
      have hmB : (mB : ℝ) ≤ B := Nat.floor_le hB_nn
      linarith
    have h2 : (mA' + 1 : ℝ) ≤ 2 + Z := by
      have hmA' : (mA' : ℝ) ≤ A := Nat.floor_le hA_nn
      linarith
    have h2Z_ge1 : (1 : ℝ) ≤ 2 + Z := by linarith
    have hm_sum : (mA : ℝ) + (mB' : ℝ) ≤ Z / s := by
      have hmA : (mA : ℝ) ≤ A / s := Nat.floor_le (div_nonneg hA_nn (by linarith))
      have hmB' : (mB' : ℝ) ≤ B / s := Nat.floor_le (div_nonneg hB_nn (by linarith))
      rw [show Z / s = A / s + B / s by ring]; linarith
    calc (codes.card : ℝ)
        ≤ ((mB + 1) ^ mA * (mA' + 1) ^ mB' : ℝ) := by exact_mod_cast hcodes_le
      _ ≤ (2 + Z) ^ mA * (2 + Z) ^ mB' := by
          gcongr
      _ = (2 + Z) ^ ((mA : ℝ) + (mB' : ℝ)) := by
          rw [← Real.rpow_natCast (2 + Z) mA, ← Real.rpow_natCast (2 + Z) mB',
            ← Real.rpow_add (by linarith)]
      _ ≤ (2 + Z) ^ (Z / s) := Real.rpow_le_rpow_of_exponent_le h2Z_ge1 hm_sum
  have hX_le_T : (X.card : ℝ) ≤ (T.card : ℝ) * (2 + Z) ^ (Z / s) := by
    calc (X.card : ℝ)
        ≤ (codes.card : ℝ) * (T.card : ℝ) := by exact_mod_cast hle_mul
      _ ≤ (2 + Z) ^ (Z / s) * (T.card : ℝ) := mul_le_mul_of_nonneg_right hcodes_real (Nat.cast_nonneg _)
      _ = (T.card : ℝ) * (2 + Z) ^ (Z / s) := mul_comm _ _
  -- Helper: same pathCode1 implies xLog gap < s
  have hpath_gap : ∀ (Y : Finset ℝ²) (hYdx : IsDistinctX Y) (hYnt : NonTrilinear (Y : Set ℝ²))
      {e f : ℝ²} (he : e ∈ Y) (hf : f ∈ Y) (hef : e 0 < f 0),
      let AY := Real.logb 2 (capCount Y : ℝ)
      let BY := Real.logb 2 (cupCount Y : ℝ)
      pathCode1 Y s ⌊AY / s⌋₊ ⌊BY⌋₊ e = pathCode1 Y s ⌊AY / s⌋₊ ⌊BY⌋₊ f →
      xLog Y f (slope e f) - xLog Y e (slope e f) < s := by
    intro Y hYdx hYnt e f he hf hef AY BY hcode_eq
    by_contra hge; push Not at hge
    set θ := slope e f
    have hxe_nn : 0 ≤ xLog Y e θ := xLog_nonneg he θ
    have hxf_le : xLog Y f θ ≤ AY := xLog_le_log_capCount hf θ
    have hxe_div_nn : 0 ≤ xLog Y e θ / s := div_nonneg hxe_nn (by linarith)
    set iNat := ⌊xLog Y e θ / s⌋₊
    have hi_add_le_xf : (iNat + 1 : ℝ) ≤ xLog Y f θ / s := by
      have hi_le : (iNat : ℝ) ≤ xLog Y e θ / s := Nat.floor_le hxe_div_nn
      have hdiv : 1 ≤ xLog Y f θ / s - xLog Y e θ / s := by
        rw [← sub_div]; exact (one_le_div (by linarith)).mpr hge
      linarith
    have hi_lt_mA : iNat < ⌊AY / s⌋₊ := by
      have h1 : (iNat + 1 : ℕ) ≤ ⌊AY / s⌋₊ :=
        Nat.le_floor (by push_cast; linarith [div_le_div_of_nonneg_right hxf_le (by linarith : 0 ≤ s)])
      omega
    let i : Fin ⌊AY / s⌋₊ := ⟨iNat, hi_lt_mA⟩
    have hy_step : 1 ≤ yLog Y f θ - yLog Y e θ := yLog_sub_ge_one hYdx hYnt he hf hef
    have hye_nn : 0 ≤ yLog Y e θ := yLog_nonneg he θ
    have hyf_le : yLog Y f θ ≤ BY := yLog_le_log_cupCount hf θ
    have hy_floor_lt : ⌊yLog Y e θ⌋₊ < ⌊yLog Y f θ⌋₊ := by
      have h1 : ⌊yLog Y e θ⌋₊ + 1 ≤ ⌊yLog Y f θ⌋₊ := by
        apply Nat.le_floor; push_cast
        linarith [Nat.floor_le hye_nn]
      omega
    have hyf_le_mB : ⌊yLog Y f θ⌋₊ ≤ ⌊BY⌋₊ := Nat.floor_mono hyf_le
    -- At f, t = θ achieves b_f = ⌊BY⌋₊ - ⌊yLog Y f θ⌋₊ < ⌊BY⌋₊ - ⌊yLog Y e θ⌋₊.
    have hf_val : (pathCode1 Y s ⌊AY / s⌋₊ ⌊BY⌋₊ f i).val ≤ ⌊BY⌋₊ - ⌊yLog Y f θ⌋₊ := by
      unfold pathCode1
      simp only
      apply Nat.find_min'
      right
      refine ⟨θ, ?_, rfl⟩
      apply Nat.le_floor; push_cast; exact hi_add_le_xf
    -- At e, every feasible t has t < θ, hence ⌊yLog Y e t⌋₊ ≤ ⌊yLog Y e θ⌋₊, so value ≥ ⌊BY⌋₊ - ⌊yLog Y e θ⌋₊.
    have he_val : ⌊BY⌋₊ - ⌊yLog Y e θ⌋₊ ≤ (pathCode1 Y s ⌊AY / s⌋₊ ⌊BY⌋₊ e i).val := by
      unfold pathCode1
      simp only
      have hex : ∃ b : ℕ, b = ⌊BY⌋₊ ∨ ∃ t : ℝ, (i : ℕ) + 1 ≤ ⌊xLog Y e t / s⌋₊ ∧
          ⌊BY⌋₊ - ⌊yLog Y e t⌋₊ = b := ⟨⌊BY⌋₊, Or.inl rfl⟩
      rcases Nat.find_spec hex with hb_eq | ⟨t, ht_x, ht_b⟩
      · rw [hb_eq]; omega
      · rw [← ht_b]
        have ht_lt : t < θ := by
          by_contra hge_t; push Not at hge_t
          have hx_le : xLog Y e t ≤ xLog Y e θ := xLog_antitone he hge_t
          have hfl_le : ⌊xLog Y e t / s⌋₊ ≤ iNat :=
            Nat.floor_mono (div_le_div_of_nonneg_right hx_le (by linarith))
          change iNat + 1 ≤ ⌊xLog Y e t / s⌋₊ at ht_x
          omega
        have hy_le : yLog Y e t ≤ yLog Y e θ := yLog_mono he ht_lt.le
        have hfl_y : ⌊yLog Y e t⌋₊ ≤ ⌊yLog Y e θ⌋₊ := Nat.floor_mono hy_le
        omega
    have hval_eq : (pathCode1 Y s ⌊AY / s⌋₊ ⌊BY⌋₊ e i).val =
        (pathCode1 Y s ⌊AY / s⌋₊ ⌊BY⌋₊ f i).val :=
      congrArg (fun g ↦ (g i).val) hcode_eq
    omega
  refine ⟨T, Finset.filter_subset _ _, hX_le_T, fun e he f hf hef ↦ ?_⟩
  have heX : e ∈ X := (Finset.mem_filter.mp he).1
  have hfX : f ∈ X := (Finset.mem_filter.mp hf).1
  have heq_code : code e = code f :=
    (Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm
  have h1 : xLog X f (slope e f) - xLog X e (slope e f) < s :=
    hpath_gap X hdx hnt heX hfX hef (congrArg Prod.fst heq_code)
  have h2 : yLog X f (slope e f) - yLog X e (slope e f) < s := by
    have hdx_f : IsDistinctX Xf := by
      intro a ha b hb hab
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
      rw [hdx p hp q hq hab]
    have hnt_f : NonTrilinear ((Xf : Finset ℝ²) : Set ℝ²) := by
      intro x hx y hy z hz hxy hyz hxz hc
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
      exact hnt hx' hy' hz' (fun e1 ↦ hxy (by rw [e1])) (fun e2 ↦ hyz (by rw [e2]))
        (fun e3 ↦ hxz (by rw [e3]))
        (collinear_of_orient_eq_zero (by have := orient_eq_zero_of_collinear hc; rw [vflip_orient] at this; linarith))
    have hcode2 : pathCode1 Xf s ⌊Real.logb 2 (capCount Xf : ℝ) / s⌋₊
        ⌊Real.logb 2 (cupCount Xf : ℝ)⌋₊ (vflip e) =
        pathCode1 Xf s ⌊Real.logb 2 (capCount Xf : ℝ) / s⌋₊
        ⌊Real.logb 2 (cupCount Xf : ℝ)⌋₊ (vflip f) := by
      have hraw := congrArg Prod.snd heq_code
      rw [hcap_Xf, hcup_Xf]
      exact hraw
    have hx_vf := hpath_gap Xf hdx_f hnt_f
      (Finset.mem_image_of_mem vflip heX) (Finset.mem_image_of_mem vflip hfX) hef hcode2
    have hslope_vf : ∀ p q : ℝ², slope (vflip p) (vflip q) = -slope p q := by
      intro p q; unfold slope vflip
      simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, mkPt_zero, mkPt_one]; ring
    have hcard_eq : ∀ v t, (endingCupsAt X v t).card = (endingCapsAt Xf (vflip v) (-t)).card := by
      intro v t
      have hvf_inv : ∀ p : ℝ², vflip (vflip p) = p := fun p ↦ by apply pt_ext <;> simp [vflip]
      refine Finset.card_bij (fun S _ ↦ S.image vflip) ?_ ?_ ?_
      · intro S hS
        simp only [endingCupsAt, endingCapsAt, Finset.mem_filter, Finset.mem_powerset] at hS ⊢
        refine ⟨Finset.image_subset_image hS.1, vflip_isCap_of_isCup hS.2.1,
          Finset.mem_image_of_mem vflip hS.2.2.1, ?_, ?_⟩
        · intro w hw; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw; exact hS.2.2.2.1 u hu
        · intro w hw hne; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
          rw [hslope_vf]
          linarith [hS.2.2.2.2 u hu (fun eq ↦ hne (by rw [eq]))]
      · intro S1 _ S2 _ hEq; exact Finset.image_injective vflip.injective hEq
      · intro T' hT'
        simp only [endingCapsAt, Finset.mem_filter, Finset.mem_powerset] at hT'
        refine ⟨T'.image vflip, ?_, ?_⟩
        · simp only [endingCupsAt, Finset.mem_filter, Finset.mem_powerset]
          refine ⟨fun u hu ↦ by
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hT'.1 hw)
            rwa [hvf_inv x],
            vflip_isCup_of_isCap hT'.2.1,
            by have hv := Finset.mem_image_of_mem vflip hT'.2.2.1
               change vflip (vflip v) ∈ T'.image vflip at hv; rwa [hvf_inv v] at hv,
            fun u hu ↦ by
              obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
              exact hT'.2.2.2.1 w hw,
            fun u hu hne ↦ by
              obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
              have hne' : w ≠ vflip v := fun eq ↦ hne (by rw [eq, hvf_inv v])
              have hsl := hT'.2.2.2.2 w hw hne'
              have : slope (vflip w) v = -slope w (vflip v) := by
                have := hslope_vf w (vflip v); rwa [hvf_inv v] at this
              linarith⟩
        · ext z; constructor
          · intro hz; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu; rwa [hvf_inv w]
          · intro hz; exact Finset.mem_image.mpr ⟨vflip z, Finset.mem_image_of_mem vflip hz, hvf_inv z⟩
    have hy_eq : ∀ v, yLog X v (slope e f) = xLog Xf (vflip v) (slope (vflip e) (vflip f)) := by
      intro v; unfold yLog xLog; rw [hslope_vf e f, hcard_eq v (slope e f)]
    rwa [hy_eq f, hy_eq e]
  exact ⟨xLog_sub_ge_one hdx hnt heX hfX hef, h1, yLog_sub_ge_one hdx hnt heX hfX hef, h2⟩

/- ### Bridge splicing `(2.4)` and contraction `(2.5)` -/

/- Helper: no interior vertex `a ∈ C \ {p, q}` of a cap lies in the convex hull of
`(C ∪ U) \ {a}` when `U` is a cup sharing endpoints `p, q`. -/
private theorem cap_vertex_not_mem_hull {C U : Finset ℝ²} {p q a : ℝ²}
    (hpC : p ∈ C) (hqC : q ∈ C) (hpU : p ∈ U) (hqU : q ∈ U) (hpq : p 0 < q 0)
    (hC_cap : IsCap C) (hU_cup : IsCup U)
    (hC_rng : ∀ z ∈ C, p 0 ≤ z 0 ∧ z 0 ≤ q 0)
    (hU_rng : ∀ z ∈ U, p 0 ≤ z 0 ∧ z 0 ≤ q 0)
    (hdx : IsDistinctX (C ∪ U))
    (ha : a ∈ C) (hap : a ≠ p) (haq : a ≠ q) :
    a ∉ convexHull ℝ (((C ∪ U : Finset ℝ²) : Set ℝ²) \ {a}) := by
  classical
  have hU_below : ∀ u ∈ U, u ≠ p → u ≠ q → orient p q u < 0 := by
    intro u hu hup huq
    have hpu : p 0 < u 0 := lt_of_le_of_ne (hU_rng u hu).1 fun e ↦
      hup (hdx u (Finset.mem_union_right _ hu) p (Finset.mem_union_right _ hpU) e.symm)
    have huq_x : u 0 < q 0 := lt_of_le_of_ne (hU_rng u hu).2 fun e ↦
      huq (hdx u (Finset.mem_union_right _ hu) q (Finset.mem_union_right _ hqU) e)
    have hor := hU_cup p hpU u hu q hqU hpu huq_x
    have h_lt := (orient_pos_iff_slope_lt hpu huq_x).mp hor
    have hsp : slope p q * (q 0 - p 0) = slope p u * (u 0 - p 0) + slope u q * (q 0 - u 0) := by
      unfold slope
      have h1 : q 0 - p 0 ≠ 0 := by linarith
      have h2 : u 0 - p 0 ≠ 0 := by linarith
      have h3 : q 0 - u 0 ≠ 0 := by linarith
      field_simp [h1, h2, h3]; ring
    have hbt : slope p u < slope p q := by nlinarith
    have hline : orient p q u = (q 0 - p 0) * (u 1 - p 1) - (q 1 - p 1) * (u 0 - p 0) := by
      unfold orient; ring
    have hsl_pq : slope p q * (q 0 - p 0) = q 1 - p 1 := by
      unfold slope; field_simp [show q 0 - p 0 ≠ 0 by linarith]
    have hsl_pu : slope p u * (u 0 - p 0) = u 1 - p 1 := by
      unfold slope; field_simp [show u 0 - p 0 ≠ 0 by linarith]
    have : orient p q u = (q 0 - p 0) * (u 0 - p 0) * (slope p u - slope p q) := by
      rw [hline, ← hsl_pq, ← hsl_pu]; ring
    have hmul_pos : 0 < (q 0 - p 0) * (u 0 - p 0) := mul_pos (by linarith) (by linarith)
    nlinarith
  have hpa : p 0 < a 0 := lt_of_le_of_ne (hC_rng a ha).1 fun e ↦
    hap (hdx a (Finset.mem_union_left _ ha) p (Finset.mem_union_left _ hpC) e.symm)
  have haq_x : a 0 < q 0 := lt_of_le_of_ne (hC_rng a ha).2 fun e ↦
    haq (hdx a (Finset.mem_union_left _ ha) q (Finset.mem_union_left _ hqC) e)
  let Cl := C.filter fun z ↦ z 0 < a 0
  let Cr := C.filter fun z ↦ a 0 < z 0
  obtain ⟨b, hb_mem, hb_max⟩ := Finset.exists_max_image Cl (fun z ↦ z 0) ⟨p, Finset.mem_filter.mpr ⟨hpC, hpa⟩⟩
  obtain ⟨d, hd_mem, hd_min⟩ := Finset.exists_min_image Cr (fun z ↦ z 0) ⟨q, Finset.mem_filter.mpr ⟨hqC, haq_x⟩⟩
  have hbC : b ∈ C := (Finset.mem_filter.mp hb_mem).1
  have hba : b 0 < a 0 := (Finset.mem_filter.mp hb_mem).2
  have hdC : d ∈ C := (Finset.mem_filter.mp hd_mem).1
  have had : a 0 < d 0 := (Finset.mem_filter.mp hd_mem).2
  have hbd : b 0 < d 0 := hba.trans had
  let Laf : ℝ² →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ (d 0 - b 0) * z 1 - (d 1 - b 1) * z 0
      map_add' := fun x y ↦ by simp; ring
      map_smul' := fun r x ↦ by simp; ring }
  let c0 : ℝ := (d 0 - b 0) * b 1 - (d 1 - b 1) * b 0
  have hLaf_eq : ∀ z : ℝ², Laf z - c0 = orient b d z := fun z ↦ by
    change ((d 0 - b 0) * z 1 - (d 1 - b 1) * z 0) - ((d 0 - b 0) * b 1 - (d 1 - b 1) * b 0) = orient b d z
    unfold orient; ring
  have hC_le : ∀ z ∈ C, z ≠ a → orient b d z ≤ 0 := by
    intro z hz hza
    rcases lt_trichotomy (z 0) (a 0) with hzlt | hzeq | hzgt
    · have hzb : z 0 ≤ b 0 := hb_max z (Finset.mem_filter.mpr ⟨hz, hzlt⟩)
      rcases eq_or_lt_of_le hzb with hzb_eq | hzb_lt
      · have heq : z = b := hdx z (Finset.mem_union_left _ hz) b (Finset.mem_union_left _ hbC) hzb_eq
        rw [heq]; unfold orient; linarith
      · have hor := hC_cap z hz b hbC d hdC hzb_lt hbd
        have : orient b d z = orient z b d := by unfold orient; ring
        linarith
    · exact absurd (hdx z (Finset.mem_union_left _ hz) a (Finset.mem_union_left _ ha) hzeq) hza
    · have hdz : d 0 ≤ z 0 := hd_min z (Finset.mem_filter.mpr ⟨hz, hzgt⟩)
      rcases eq_or_lt_of_le hdz with hdz_eq | hdz_lt
      · have heq : z = d := hdx z (Finset.mem_union_left _ hz) d (Finset.mem_union_left _ hdC) hdz_eq.symm
        rw [heq]; unfold orient; linarith
      · have hor := hC_cap b hbC d hdC z hz hbd hdz_lt
        linarith
  have hpos_a : 0 < orient b d a := by
    have hor := hC_cap b hbC a ha d hdC hba had
    have : orient b d a = -orient b a d := by unfold orient; ring
    linarith
  intro hmem
  have hconv : Convex ℝ {z : ℝ² | Laf z ≤ c0} := by
    intro x hx y hy u v hu hv huv
    change Laf (u • x + v • y) ≤ c0
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    change Laf x ≤ c0 at hx; change Laf y ≤ c0 at hy
    calc u * Laf x + v * Laf y ≤ u * c0 + v * c0 :=
          add_le_add (mul_le_mul_of_nonneg_left hx hu) (mul_le_mul_of_nonneg_left hy hv)
      _ = (u + v) * c0 := by ring
      _ = c0 := by rw [huv, one_mul]
  have hsub : (((C ∪ U : Finset ℝ²) : Set ℝ²) \ {a}) ⊆ {z : ℝ² | Laf z ≤ c0} := by
    intro z ⟨hzCU, hza⟩
    have hz_or : orient b d z ≤ 0 := by
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hzCU) with hzC | hzU
      · exact hC_le z hzC hza
      · by_cases hzp : z = p
        · rw [hzp]; exact hC_le p hpC (Ne.symm hap)
        by_cases hzq : z = q
        · rw [hzq]; exact hC_le q hqC (Ne.symm haq)
        have hp_le : orient b d p ≤ 0 := hC_le p hpC (Ne.symm hap)
        have hq_le : orient b d q ≤ 0 := hC_le q hqC (Ne.symm haq)
        have hbel := hU_below z hzU hzp hzq
        let α := (q 0 - z 0) / (q 0 - p 0)
        have hα0 : 0 ≤ α := div_nonneg (by linarith [(hU_rng z hzU).2]) (by linarith)
        have hα1 : 0 ≤ 1 - α := by
          have : α ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [(hU_rng z hzU).1])
          linarith
        have hqp_ne : q 0 - p 0 ≠ 0 := by linarith
        have hx_comb : z 0 = α * p 0 + (1 - α) * q 0 := by
          simp only [α]; field_simp [hqp_ne]; ring
        have hy_lt : z 1 < α * p 1 + (1 - α) * q 1 := by
          have h1 : (q 0 - p 0) * (z 1 - p 1) - (q 1 - p 1) * (z 0 - p 0) < 0 := by
            unfold orient at hbel; linarith
          have h2 : z 1 - p 1 < (q 1 - p 1) * (z 0 - p 0) / (q 0 - p 0) :=
            (lt_div_iff₀ (by linarith)).mpr (by linarith)
          have h3 : α * p 1 + (1 - α) * q 1 - p 1 = (q 1 - p 1) * (z 0 - p 0) / (q 0 - p 0) := by
            simp only [α]; field_simp [hqp_ne]; ring
          linarith
        have hlin : orient b d z < α * orient b d p + (1 - α) * orient b d q := by
          have hpos : 0 < d 0 - b 0 := by linarith
          rw [← hLaf_eq z, ← hLaf_eq p, ← hLaf_eq q]
          change ((d 0 - b 0) * z 1 - (d 1 - b 1) * z 0) - c0 <
            α * (((d 0 - b 0) * p 1 - (d 1 - b 1) * p 0) - c0) +
            (1 - α) * (((d 0 - b 0) * q 1 - (d 1 - b 1) * q 0) - c0)
          rw [hx_comb]; nlinarith
        nlinarith
    change Laf z ≤ c0
    linarith [hLaf_eq z]
  have : Laf a ≤ c0 := convexHull_min hsub hconv hmem
  linarith [hLaf_eq a]

/- A cap `C` and cup `U` sharing endpoints `p` (leftmost) and `q` (rightmost) form a
convexly independent set `C ∪ U`. -/
theorem cap_cup_union_convexIndep {C U : Finset ℝ²} {p q : ℝ²}
    (hpC : p ∈ C) (hqC : q ∈ C) (hpU : p ∈ U) (hqU : q ∈ U) (hpq : p 0 < q 0)
    (hC_cap : IsCap C) (hU_cup : IsCup U)
    (hC_rng : ∀ z ∈ C, p 0 ≤ z 0 ∧ z 0 ≤ q 0)
    (hU_rng : ∀ z ∈ U, p 0 ≤ z 0 ∧ z 0 ≤ q 0)
    (hdx : IsDistinctX (C ∪ U)) :
    ConvexIndep ((C ∪ U : Finset ℝ²) : Set ℝ²) := by
  classical
  have hsep_not_hull : ∀ (a : ℝ²) (S : Set ℝ²) (L : ℝ² →ₗ[ℝ] ℝ) (c : ℝ),
      L a > c → (∀ z ∈ S, L z ≤ c) → a ∉ convexHull ℝ S := by
    intro a S L c ha hS hmem
    have hconv : Convex ℝ {z : ℝ² | L z ≤ c} := by
      intro x hx y hy u v hu hv huv
      change L (u • x + v • y) ≤ c
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      change L x ≤ c at hx; change L y ≤ c at hy
      calc u * L x + v * L y ≤ u * c + v * c :=
          add_le_add (mul_le_mul_of_nonneg_left hx hu) (mul_le_mul_of_nonneg_left hy hv)
      _ = (u + v) * c := by ring
      _ = c := by rw [huv, one_mul]
    have : L a ≤ c := convexHull_min hS hconv hmem
    linarith
  intro a ha hmem
  have haCU : a ∈ C ∪ U := Finset.mem_coe.mp ha
  by_cases hap : a = p
  · rw [hap] at hmem
    let S := (C ∪ U).erase p
    by_cases hSe : S = ∅
    · have hcoe : ((C ∪ U : Finset ℝ²) : Set ℝ²) \ {p} = ∅ := by
        ext z; simp only [Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false, not_and, not_not]
        intro hz
        by_contra hne
        have : z ∈ S := Finset.mem_erase.mpr ⟨hne, hz⟩
        rw [hSe] at this; exact absurd this (Finset.notMem_empty z)
      rw [hcoe, convexHull_empty] at hmem; exact hmem
    · obtain ⟨m, hm, hm_min⟩ := Finset.exists_min_image S (fun z ↦ z 0)
        (Finset.nonempty_iff_ne_empty.mpr hSe)
      obtain ⟨hne_m, hmCU⟩ := Finset.mem_erase.mp hm
      have hpm : p 0 < m 0 := lt_of_le_of_ne
        ((Finset.mem_union.mp hmCU).elim (fun h ↦ (hC_rng m h).1) (fun h ↦ (hU_rng m h).1))
        (fun e ↦ hne_m (hdx m hmCU p (Finset.mem_union_left _ hpC) e.symm))
      let Lx : ℝ² →ₗ[ℝ] ℝ :=
        { toFun := fun z ↦ -z 0
          map_add' := fun x y ↦ by simp; ring
          map_smul' := fun r x ↦ by simp }
      exact hsep_not_hull p _ Lx (-m 0) (by change -p 0 > -m 0; linarith)
        (fun z hz_s ↦ by
          have := hm_min z (Finset.mem_erase.mpr ⟨hz_s.2, Finset.mem_coe.mp hz_s.1⟩)
          change -z 0 ≤ -m 0; linarith) hmem
  by_cases haq : a = q
  · rw [haq] at hmem
    let S := (C ∪ U).erase q
    by_cases hSe : S = ∅
    · have hcoe : ((C ∪ U : Finset ℝ²) : Set ℝ²) \ {q} = ∅ := by
        ext z; simp only [Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false, not_and, not_not]
        intro hz
        by_contra hne
        have : z ∈ S := Finset.mem_erase.mpr ⟨hne, hz⟩
        rw [hSe] at this; exact absurd this (Finset.notMem_empty z)
      rw [hcoe, convexHull_empty] at hmem; exact hmem
    · obtain ⟨m, hm, hm_max⟩ := Finset.exists_max_image S (fun z ↦ z 0)
        (Finset.nonempty_iff_ne_empty.mpr hSe)
      obtain ⟨hne_m, hmCU⟩ := Finset.mem_erase.mp hm
      have hmq : m 0 < q 0 := lt_of_le_of_ne
        ((Finset.mem_union.mp hmCU).elim (fun h ↦ (hC_rng m h).2) (fun h ↦ (hU_rng m h).2))
        (fun e ↦ hne_m (hdx m hmCU q (Finset.mem_union_left _ hqC) e))
      let Lx : ℝ² →ₗ[ℝ] ℝ :=
        { toFun := fun z ↦ z 0
          map_add' := fun x y ↦ by simp
          map_smul' := fun r x ↦ by simp }
      exact hsep_not_hull q _ Lx (m 0) hmq
        (fun z hz_s ↦ hm_max z (Finset.mem_erase.mpr ⟨hz_s.2, Finset.mem_coe.mp hz_s.1⟩)) hmem
  rcases Finset.mem_union.mp haCU with haC | haU
  · exact cap_vertex_not_mem_hull hpC hqC hpU hqU hpq hC_cap hU_cup hC_rng hU_rng hdx haC hap haq hmem
  · have hvf_inv : ∀ x : ℝ², vflip (vflip x) = x := fun x ↦ by apply pt_ext <;> simp [vflip]
    have hC_vf : IsCap (U.image vflip) := vflip_isCap_of_isCup hU_cup
    have hU_vf : IsCup (C.image vflip) := vflip_isCup_of_isCap hC_cap
    have hdx_vf : IsDistinctX (U.image vflip ∪ C.image vflip) := by
      intro x hx y hy hxy
      have hmem' : ∀ z ∈ U.image vflip ∪ C.image vflip, vflip z ∈ C ∪ U := by
        intro z hz
        rcases Finset.mem_union.mp hz with h | h
        · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
          rw [hvf_inv w]; exact Finset.mem_union_right _ hw
        · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
          rw [hvf_inv w]; exact Finset.mem_union_left _ hw
      have := hdx (vflip x) (hmem' x hx) (vflip y) (hmem' y hy) hxy
      have := congrArg vflip this; simpa [hvf_inv] using this
    have hrng_vf : ∀ (T : Finset ℝ²), (∀ z ∈ T, p 0 ≤ z 0 ∧ z 0 ≤ q 0) →
        ∀ z ∈ T.image vflip, (vflip p) 0 ≤ z 0 ∧ z 0 ≤ (vflip q) 0 := by
      intro T hT z hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      exact hT w hw
    have hmem_vf : vflip a ∈
        convexHull ℝ (((U.image vflip ∪ C.image vflip : Finset ℝ²) : Set ℝ²) \ {vflip a}) := by
      have himg : vflip '' (((C ∪ U : Finset ℝ²) : Set ℝ²) \ {a}) =
          (((U.image vflip ∪ C.image vflip : Finset ℝ²) : Set ℝ²) \ {vflip a}) := by
        ext z; constructor
        · rintro ⟨w, ⟨hw, hwa⟩, rfl⟩
          refine ⟨?_, fun eq ↦ hwa (vflip.injective eq)⟩
          rcases Finset.mem_union.mp (Finset.mem_coe.mp hw) with h | h
          · exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem vflip h))
          · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem vflip h))
        · intro ⟨hz, hza⟩
          refine ⟨vflip z, ⟨?_, fun eq ↦ hza (by
            have eq' : vflip z = a := eq
            rw [Set.mem_singleton_iff, ← eq', hvf_inv z])⟩, hvf_inv z⟩
          rcases Finset.mem_union.mp (Finset.mem_coe.mp hz) with h | h
          · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
            rw [hvf_inv w]; exact Finset.mem_coe.mpr (Finset.mem_union_right _ hw)
          · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
            rw [hvf_inv w]; exact Finset.mem_coe.mpr (Finset.mem_union_left _ hw)
      rw [← himg]
      have hconv_img := vflip.toLinearMap.image_convexHull (((C ∪ U : Finset ℝ²) : Set ℝ²) \ {a})
      rw [show (vflip : ℝ² → ℝ²) = vflip.toLinearMap from rfl, ← hconv_img]
      exact ⟨a, hmem, rfl⟩
    exact cap_vertex_not_mem_hull
      (Finset.mem_image_of_mem vflip hpU) (Finset.mem_image_of_mem vflip hqU)
      (Finset.mem_image_of_mem vflip hpC) (Finset.mem_image_of_mem vflip hqC)
      hpq hC_vf hU_vf (hrng_vf U hU_rng) (hrng_vf C hC_rng) hdx_vf
      (Finset.mem_image_of_mem vflip haU)
      (fun eq ↦ hap (vflip.injective eq))
      (fun eq ↦ haq (vflip.injective eq))
      hmem_vf

end Chain838

end

section
open scoped BigOperators EuclideanGeometry
open Filter Asymptotics EuclideanGeometry

namespace Chain838

/- ### Starting and ending caps/cups -/

noncomputable def startCapsFrom (X : Finset ℝ²) (p : ℝ²) : Finset (Finset ℝ²) :=
  open scoped Classical in
  X.powerset.filter fun S ↦ IsCap S ∧ p ∈ S ∧ ∀ w ∈ S, p 0 ≤ w 0

noncomputable def startCupsFrom (X : Finset ℝ²) (p : ℝ²) : Finset (Finset ℝ²) :=
  open scoped Classical in
  X.powerset.filter fun S ↦ IsCup S ∧ p ∈ S ∧ ∀ w ∈ S, p 0 ≤ w 0

noncomputable def endingCapsTo (X : Finset ℝ²) (q : ℝ²) : Finset (Finset ℝ²) :=
  open scoped Classical in
  X.powerset.filter fun S ↦ IsCap S ∧ q ∈ S ∧ ∀ w ∈ S, w 0 ≤ q 0

noncomputable def endingCupsTo (X : Finset ℝ²) (q : ℝ²) : Finset (Finset ℝ²) :=
  open scoped Classical in
  X.powerset.filter fun S ↦ IsCup S ∧ q ∈ S ∧ ∀ w ∈ S, w 0 ≤ q 0

theorem one_le_startCapsFrom_card {X : Finset ℝ²} {p : ℝ²} (hp : p ∈ X) :
    1 ≤ (startCapsFrom X p).card := by
  classical
  refine Finset.card_pos.mpr ⟨{p}, ?_⟩
  simp only [startCapsFrom, Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff]
  refine ⟨hp, ?_, Finset.mem_singleton_self p, fun w hw ↦ by rw [Finset.mem_singleton.mp hw]⟩
  intro a ha b hb _ hab _
  simp only [Finset.mem_singleton] at ha hb; subst ha; subst hb; linarith

theorem one_le_startCupsFrom_card {X : Finset ℝ²} {p : ℝ²} (hp : p ∈ X) :
    1 ≤ (startCupsFrom X p).card := by
  classical
  refine Finset.card_pos.mpr ⟨{p}, ?_⟩
  simp only [startCupsFrom, Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff]
  refine ⟨hp, ?_, Finset.mem_singleton_self p, fun w hw ↦ by rw [Finset.mem_singleton.mp hw]⟩
  intro a ha b hb _ hab _
  simp only [Finset.mem_singleton] at ha hb; subst ha; subst hb; linarith

theorem one_le_endingCapsTo_card {X : Finset ℝ²} {q : ℝ²} (hq : q ∈ X) :
    1 ≤ (endingCapsTo X q).card := by
  classical
  refine Finset.card_pos.mpr ⟨{q}, ?_⟩
  simp only [endingCapsTo, Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff]
  refine ⟨hq, ?_, Finset.mem_singleton_self q, fun w hw ↦ by rw [Finset.mem_singleton.mp hw]⟩
  intro a ha b hb _ hab _
  simp only [Finset.mem_singleton] at ha hb; subst ha; subst hb; linarith

theorem one_le_endingCupsTo_card {X : Finset ℝ²} {q : ℝ²} (hq : q ∈ X) :
    1 ≤ (endingCupsTo X q).card := by
  classical
  refine Finset.card_pos.mpr ⟨{q}, ?_⟩
  simp only [endingCupsTo, Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff]
  refine ⟨hq, ?_, Finset.mem_singleton_self q, fun w hw ↦ by rw [Finset.mem_singleton.mp hw]⟩
  intro a ha b hb _ hab _
  simp only [Finset.mem_singleton] at ha hb; subst ha; subst hb; linarith

/- ### Concatenation bound for lost left tails -/

/- Caps in `X` starting at `e` with all later points having chord slope to `e` strictly `< θ`. -/
private noncomputable def startCapsLt (X : Finset ℝ²) (e : ℝ²) (θ : ℝ) : Finset (Finset ℝ²) :=
  open scoped Classical in
  X.powerset.filter fun S ↦
    IsCap S ∧ e ∈ S ∧ (∀ w ∈ S, e 0 ≤ w 0) ∧ (∀ w ∈ S, w ≠ e → slope e w < θ)

/- Injecting `endingCapsAt X e θ × startCapsLt X e θ` into the caps of `X` via union. -/
private theorem endingCapsAt_mul_startCapsLt_le {X : Finset ℝ²} (hdx : IsDistinctX X)
    (e : ℝ²) (θ : ℝ) :
    (endingCapsAt X e θ).card * (startCapsLt X e θ).card ≤ capCount X := by
  classical
  let dom := endingCapsAt X e θ ×ˢ startCapsLt X e θ
  let dst := X.powerset.filter fun S : Finset ℝ² ↦ S.Nonempty ∧ IsCap S
  have hmaps : ∀ p ∈ dom, p.1 ∪ p.2 ∈ dst := by
    intro ⟨S₁, S₂⟩ hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    simp only [endingCapsAt, startCapsLt, Finset.mem_filter, Finset.mem_powerset] at h1 h2
    obtain ⟨hS1X, hS1cap, heS1, hS1le, hS1sl⟩ := h1
    obtain ⟨hS2X, hS2cap, heS2, hS2ge, hS2sl⟩ := h2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset hS1X hS2X),
      ⟨e, Finset.mem_union_left _ heS1⟩, ?_⟩
    intro a ha b hb c hc hab hbc
    rcases Finset.mem_union.mp ha with ha1 | ha2 <;>
    rcases Finset.mem_union.mp hb with hb1 | hb2 <;>
    rcases Finset.mem_union.mp hc with hc1 | hc2
    · exact hS1cap a ha1 b hb1 c hc1 hab hbc
    · -- a, b ∈ S₁, c ∈ S₂
      have hbc_e : b 0 ≤ e 0 ∧ e 0 ≤ c 0 := ⟨hS1le b hb1, hS2ge c hc2⟩
      apply (orient_lt_zero_iff_slope_lt hab hbc).mpr
      by_cases hce : c = e
      · rw [hce] at hbc ⊢; exact (orient_lt_zero_iff_slope_lt hab hbc).mp (hS1cap a ha1 b hb1 e heS1 hab hbc)
      have hsc : slope e c < θ := hS2sl c hc2 hce
      rcases eq_or_lt_of_le hbc_e.1 with hbx | hbx
      · rw [hdx b (hS1X hb1) e (hS1X heS1) hbx]
        have hae_ne : a ≠ e := fun eq ↦ by rw [eq] at hab; linarith
        linarith [hS1sl a ha1 hae_ne]
      · have hbe_sl : θ ≤ slope b e := hS1sl b hb1 (fun eq ↦ by rw [eq] at hbx; linarith)
        have hba_sl : slope b e < slope a b := (orient_lt_zero_iff_slope_lt hab hbx).mp
          (hS1cap a ha1 b hb1 e heS1 hab hbx)
        have hec_gt : e 0 < c 0 := lt_of_le_of_ne hbc_e.2 (fun eq ↦ hce (hdx c (hS2X hc2) e (hS2X heS2) eq.symm))
        have hsp : slope b c * (c 0 - b 0) = slope b e * (e 0 - b 0) + slope e c * (c 0 - e 0) := by
          unfold slope
          field_simp [show c 0 - b 0 ≠ 0 by linarith, show e 0 - b 0 ≠ 0 by linarith,
            show c 0 - e 0 ≠ 0 by linarith]
          ring
        have hbc_lt : slope b c < slope b e := by nlinarith
        linarith
    · exfalso; linarith [hS2ge b hb2, hS1le c hc1]
    · -- a ∈ S₁, b, c ∈ S₂
      have hab_e : a 0 ≤ e 0 ∧ e 0 ≤ b 0 := ⟨hS1le a ha1, hS2ge b hb2⟩
      apply (orient_lt_zero_iff_slope_lt hab hbc).mpr
      by_cases hae : a = e
      · rw [hae] at hab ⊢; exact (orient_lt_zero_iff_slope_lt hab hbc).mp (hS2cap e heS2 b hb2 c hc2 hab hbc)
      have hsa : θ ≤ slope a e := hS1sl a ha1 hae
      rcases eq_or_lt_of_le hab_e.2 with hex | hex
      · rw [hdx b (hS2X hb2) e (hS2X heS2) hex.symm]
        have hce_ne : c ≠ e := fun eq ↦ by rw [eq] at hbc; linarith
        linarith [hS2sl c hc2 hce_ne]
      · have hbe_sl : slope e b < θ := hS2sl b hb2 (fun eq ↦ by rw [eq] at hex; linarith)
        have hbc_sl : slope b c < slope e b := (orient_lt_zero_iff_slope_lt hex hbc).mp
          (hS2cap e heS2 b hb2 c hc2 hex hbc)
        have hae_lt : a 0 < e 0 := lt_of_le_of_ne hab_e.1 (fun eq ↦ hae (hdx a (hS1X ha1) e (hS1X heS1) eq))
        have hsp : slope a b * (b 0 - a 0) = slope a e * (e 0 - a 0) + slope e b * (b 0 - e 0) := by
          unfold slope
          field_simp [show b 0 - a 0 ≠ 0 by linarith, show e 0 - a 0 ≠ 0 by linarith,
            show b 0 - e 0 ≠ 0 by linarith]
          ring
        have hab_gt : slope e b < slope a b := by nlinarith
        linarith
    · exfalso; linarith [hS2ge a ha2, hS1le b hb1]
    · exfalso; linarith [hS2ge a ha2, hS1le b hb1]
    · exfalso; linarith [hS2ge b hb2, hS1le c hc1]
    · exact hS2cap a ha2 b hb2 c hc2 hab hbc
  have hinj : Set.InjOn (fun p : Finset ℝ² × Finset ℝ² ↦ p.1 ∪ p.2) (dom : Set (Finset ℝ² × Finset ℝ²)) := by
    intro ⟨S1, S2⟩ h1 ⟨T1, T2⟩ h2 hEq
    have h1' := Finset.mem_product.mp (Finset.mem_coe.mp h1)
    have h2' := Finset.mem_product.mp (Finset.mem_coe.mp h2)
    have hle1 : ∀ w ∈ S1, w 0 ≤ e 0 := (Finset.mem_filter.mp h1'.1).2.2.2.1
    have hge2 : ∀ w ∈ S2, e 0 ≤ w 0 := (Finset.mem_filter.mp h1'.2).2.2.2.1
    have hle1' : ∀ w ∈ T1, w 0 ≤ e 0 := (Finset.mem_filter.mp h2'.1).2.2.2.1
    have hge2' : ∀ w ∈ T2, e 0 ≤ w 0 := (Finset.mem_filter.mp h2'.2).2.2.2.1
    have he1 : e ∈ S1 := (Finset.mem_filter.mp h1'.1).2.2.1
    have he2 : e ∈ S2 := (Finset.mem_filter.mp h1'.2).2.2.1
    have he1' : e ∈ T1 := (Finset.mem_filter.mp h2'.1).2.2.1
    have he2' : e ∈ T2 := (Finset.mem_filter.mp h2'.2).2.2.1
    have hS1X : S1 ⊆ X := Finset.mem_powerset.mp (Finset.mem_filter.mp h1'.1).1
    have hS2X : S2 ⊆ X := Finset.mem_powerset.mp (Finset.mem_filter.mp h1'.2).1
    have hT1X : T1 ⊆ X := Finset.mem_powerset.mp (Finset.mem_filter.mp h2'.1).1
    have hT2X : T2 ⊆ X := Finset.mem_powerset.mp (Finset.mem_filter.mp h2'.2).1
    have hfilt_le : ∀ (A B : Finset ℝ²), A ⊆ X → B ⊆ X → e ∈ A →
        (∀ w ∈ A, w 0 ≤ e 0) → (∀ w ∈ B, e 0 ≤ w 0) → (A ∪ B).filter (fun w ↦ w 0 ≤ e 0) = A := by
      intro A B hAX hBX heA hA hB
      ext w; simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hwA | hwB, hwle⟩
        · exact hwA
        · have : w = e := hdx w (hBX hwB) e (hAX heA) (le_antisymm hwle (hB w hwB))
          rwa [this]
      · intro hwA; exact ⟨Or.inl hwA, hA w hwA⟩
    have hfilt_ge : ∀ (A B : Finset ℝ²), A ⊆ X → B ⊆ X → e ∈ B →
        (∀ w ∈ A, w 0 ≤ e 0) → (∀ w ∈ B, e 0 ≤ w 0) → (A ∪ B).filter (fun w ↦ e 0 ≤ w 0) = B := by
      intro A B hAX hBX heB hA hB
      ext w; simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hwA | hwB, hwge⟩
        · have : w = e := hdx w (hAX hwA) e (hBX heB) (le_antisymm (hA w hwA) hwge)
          rwa [this]
        · exact hwB
      · intro hwB; exact ⟨Or.inr hwB, hB w hwB⟩
    ext w
    · have := congrArg (fun S : Finset ℝ² ↦ S.filter fun z ↦ z 0 ≤ e 0) hEq
      rw [hfilt_le S1 S2 hS1X hS2X he1 hle1 hge2, hfilt_le T1 T2 hT1X hT2X he1' hle1' hge2'] at this
      exact iff_of_eq (congrArg (w ∈ ·) this)
    · have := congrArg (fun S : Finset ℝ² ↦ S.filter fun z ↦ e 0 ≤ z 0) hEq
      rw [hfilt_ge S1 S2 hS1X hS2X he2 hle1 hge2, hfilt_ge T1 T2 hT1X hT2X he2' hle1' hge2'] at this
      exact iff_of_eq (congrArg (w ∈ ·) this)
  calc (endingCapsAt X e θ).card * (startCapsLt X e θ).card
      = dom.card := (Finset.card_product _ _).symm
    _ = (dom.image fun p ↦ p.1 ∪ p.2).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ dst.card := Finset.card_le_card fun S hS ↦ by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hS
        exact hmaps p hp

/- ### Bridge splicing bound `(2.4)` -/

/- Helper: given a cap `C₁` in `L` and a cap `C₂` in `R` (`L` strictly left of `R`),
returns the unique bridge `(e, f)` and the spliced cap `C_out = C₁.filter (· 0 ≤ e 0) ∪ C₂.filter (f 0 ≤ · 0)`. -/
set_option maxHeartbeats 2400000 in
private theorem splice_cap_exists {X L R : Finset ℝ²}
    (hLX : L ⊆ X) (hRX : R ⊆ X)
    (hsep : ∀ u ∈ L, ∀ v ∈ R, u 0 < v 0)
    (hdx : IsDistinctX X) (hnt : NonTrilinear (X : Set ℝ²))
    {p q : ℝ²} (hpL : p ∈ L) (hqR : q ∈ R)
    {C₁ C₂ : Finset ℝ²} (h1 : C₁ ∈ startCapsFrom L p) (h2 : C₂ ∈ endingCapsTo R q) :
    ∃ (e f : ℝ²),
      e ∈ C₁ ∧ f ∈ C₂ ∧
      let C_out := C₁.filter (fun z ↦ z 0 ≤ e 0) ∪ C₂.filter (fun z ↦ f 0 ≤ z 0)
      IsCap C_out ∧ p ∈ C_out ∧ q ∈ C_out ∧
      (∀ z ∈ C_out, p 0 ≤ z 0 ∧ z 0 ≤ q 0) ∧
      C_out ⊆ X ∧
      C₁.filter (fun z ↦ e 0 ≤ z 0) ∈ startCapsLt X e (slope e f) ∧
      C₂.filter (fun z ↦ z 0 ≤ f 0) ∈ endingCapsAt X f (slope e f) ∧
      C₁ = C_out.filter (fun z ↦ z 0 ≤ e 0) ∪ C₁.filter (fun z ↦ e 0 ≤ z 0) ∧
      C₂ = C_out.filter (fun z ↦ f 0 ≤ z 0) ∪ C₂.filter (fun z ↦ z 0 ≤ f 0) ∧
      (∀ z ∈ C_out, z ∈ L ↔ z 0 ≤ e 0) ∧
      (∀ z ∈ C_out, z ∈ R ↔ f 0 ≤ z 0) := by
  classical
  simp only [startCapsFrom, endingCapsTo, Finset.mem_filter, Finset.mem_powerset] at h1 h2
  obtain ⟨hC1L, hC1cap, hpC1, hC1ge⟩ := h1
  obtain ⟨hC2R, hC2cap, hqC2, hC2le⟩ := h2
  have hsep12 : ∀ u ∈ C₁, ∀ v ∈ C₂, u 0 < v 0 := fun u hu v hv ↦ hsep u (hC1L hu) v (hC2R hv)
  have hU_sub : C₁ ∪ C₂ ⊆ X := Finset.union_subset (hC1L.trans hLX) (hC2R.trans hRX)
  have hnt12 : NonTrilinear ((C₁ ∪ C₂ : Finset ℝ²) : Set ℝ²) :=
    fun x hx y hy z hz ↦ hnt (Finset.mem_coe.mpr (hU_sub (Finset.mem_coe.mp hx)))
      (Finset.mem_coe.mpr (hU_sub (Finset.mem_coe.mp hy)))
      (Finset.mem_coe.mpr (hU_sub (Finset.mem_coe.mp hz)))
  have hdx12 : IsDistinctX (C₁ ∪ C₂) := fun a ha b hb ↦ hdx a (hU_sub ha) b (hU_sub hb)
  obtain ⟨e, f, heC1, hfC2, hbr⟩ := exists_upper_bridge ⟨p, hpC1⟩ ⟨q, hqC2⟩ hsep12 hnt12 hdx12
  have hef : e 0 < f 0 := hsep12 e heC1 f hfC2
  let C_out := C₁.filter (fun z ↦ z 0 ≤ e 0) ∪ C₂.filter (fun z ↦ f 0 ≤ z 0)
  have hC1_l_sub : C₁.filter (fun z ↦ z 0 ≤ e 0) ⊆ C₁ := Finset.filter_subset _ _
  have hC2_r_sub : C₂.filter (fun z ↦ f 0 ≤ z 0) ⊆ C₂ := Finset.filter_subset _ _
  have hCout_sub : C_out ⊆ X :=
    Finset.union_subset (hC1_l_sub.trans (hC1L.trans hLX)) (hC2_r_sub.trans (hC2R.trans hRX))
  have hCout_cap : IsCap C_out := by
    intro a ha b hb c hc hab hbc
    rcases Finset.mem_union.mp ha with ha1 | ha2 <;>
    rcases Finset.mem_union.mp hb with hb1 | hb2 <;>
    rcases Finset.mem_union.mp hc with hc1 | hc2
    · exact hC1cap a (hC1_l_sub ha1) b (hC1_l_sub hb1) c (hC1_l_sub hc1) hab hbc
    · -- a, b ∈ left, c ∈ right
      have hbc_e : b 0 ≤ e 0 ∧ f 0 ≤ c 0 := ⟨(Finset.mem_filter.mp hb1).2, (Finset.mem_filter.mp hc2).2⟩
      apply (orient_lt_zero_iff_slope_lt hab hbc).mpr
      rcases eq_or_lt_of_le hbc_e.1 with hbx | hbx
      · have hbe : b = e := hdx b (hC1L.trans hLX (hC1_l_sub hb1)) e (hC1L.trans hLX heC1) hbx
        rw [hbe] at hab ⊢
        have hor_a := hbr a (Finset.mem_union_left _ (hC1_l_sub ha1))
          (fun eq ↦ by rw [eq] at hab; linarith)
          (fun eq ↦ by rw [eq] at hab; linarith)
        have h_ae_lt : slope e f < slope a e := by
          have := (orient_lt_zero_iff_slope_lt hab hef).mp (by
            have : orient a e f = orient e f a := by unfold orient; ring
            linarith)
          exact this
        rcases eq_or_lt_of_le hbc_e.2 with hfx | hfx
        · rw [hdx c (hC2R.trans hRX (hC2_r_sub hc2)) f (hC2R.trans hRX hfC2) hfx.symm]; exact h_ae_lt
        · have hor_c := hbr c (Finset.mem_union_right _ (hC2_r_sub hc2))
            (fun eq ↦ by rw [eq] at hfx; linarith)
            (fun eq ↦ by rw [eq] at hfx; linarith)
          have h_fc_lt : slope f c < slope e f := (orient_lt_zero_iff_slope_lt hef hfx).mp hor_c
          have h_ec_lt : slope e c < slope e f := by
            have hsp : slope e c * (c 0 - e 0) = slope e f * (f 0 - e 0) + slope f c * (c 0 - f 0) := by
              unfold slope
              field_simp [show c 0 - e 0 ≠ 0 by linarith, show f 0 - e 0 ≠ 0 by linarith,
                show c 0 - f 0 ≠ 0 by linarith]; ring
            nlinarith
          linarith
      · have hor_b := hbr b (Finset.mem_union_left _ (hC1_l_sub hb1))
          (fun eq ↦ by rw [eq] at hbx; linarith)
          (fun eq ↦ by rw [eq] at hbx; linarith)
        have h_be_lt : slope e f < slope b e :=
          (orient_lt_zero_iff_slope_lt hbx hef).mp (by
            have : orient b e f = orient e f b := by unfold orient; ring
            linarith)
        have h_ab_gt : slope b e < slope a b :=
          (orient_lt_zero_iff_slope_lt hab hbx).mp (hC1cap a (hC1_l_sub ha1) b (hC1_l_sub hb1) e heC1 hab hbx)
        have h_bf_lt : slope b f < slope b e := by
          have hsp : slope b f * (f 0 - b 0) = slope b e * (e 0 - b 0) + slope e f * (f 0 - e 0) := by
            unfold slope
            field_simp [show f 0 - b 0 ≠ 0 by linarith, show e 0 - b 0 ≠ 0 by linarith,
              show f 0 - e 0 ≠ 0 by linarith]; ring
          nlinarith
        rcases eq_or_lt_of_le hbc_e.2 with hfx | hfx
        · rw [hdx c (hC2R.trans hRX (hC2_r_sub hc2)) f (hC2R.trans hRX hfC2) hfx.symm]; linarith
        · have hor_c := hbr c (Finset.mem_union_right _ (hC2_r_sub hc2))
            (fun eq ↦ by rw [eq] at hfx; linarith)
            (fun eq ↦ by rw [eq] at hfx; linarith)
          have h_fc_lt : slope f c < slope e f := (orient_lt_zero_iff_slope_lt hef hfx).mp hor_c
          have h_bc_lt : slope b c < slope b f := by
            have hsp : slope b c * (c 0 - b 0) = slope b f * (f 0 - b 0) + slope f c * (c 0 - f 0) := by
              unfold slope
              field_simp [show c 0 - b 0 ≠ 0 by linarith, show f 0 - b 0 ≠ 0 by linarith,
                show c 0 - f 0 ≠ 0 by linarith]; ring
            have h_fc_lt_bf : slope f c < slope b f := by
              have hsp2 : slope b f * (f 0 - b 0) = slope b e * (e 0 - b 0) + slope e f * (f 0 - e 0) := by
                unfold slope
                field_simp [show f 0 - b 0 ≠ 0 by linarith, show e 0 - b 0 ≠ 0 by linarith,
                  show f 0 - e 0 ≠ 0 by linarith]; ring
              nlinarith
            nlinarith
          linarith
    · exfalso; linarith [(Finset.mem_filter.mp hb2).2, (Finset.mem_filter.mp hc1).2, hef]
    · -- a ∈ left, b, c ∈ right
      have hab_e : a 0 ≤ e 0 ∧ f 0 ≤ b 0 := ⟨(Finset.mem_filter.mp ha1).2, (Finset.mem_filter.mp hb2).2⟩
      apply (orient_lt_zero_iff_slope_lt hab hbc).mpr
      rcases eq_or_lt_of_le hab_e.2 with hfx | hfx
      · have hbf : b = f := hdx b (hC2R.trans hRX (hC2_r_sub hb2)) f (hC2R.trans hRX hfC2) hfx.symm
        rw [hbf] at hbc ⊢
        have hor_c := hbr c (Finset.mem_union_right _ (hC2_r_sub hc2))
          (fun eq ↦ by rw [eq] at hbc; linarith)
          (fun eq ↦ by rw [eq] at hbc; linarith)
        have h_fc_lt : slope f c < slope e f := (orient_lt_zero_iff_slope_lt hef hbc).mp hor_c
        rcases eq_or_lt_of_le hab_e.1 with hex | hex
        · rw [hdx a (hC1L.trans hLX (hC1_l_sub ha1)) e (hC1L.trans hLX heC1) hex]; exact h_fc_lt
        · have hor_a := hbr a (Finset.mem_union_left _ (hC1_l_sub ha1))
            (fun eq ↦ by rw [eq] at hex; linarith)
            (fun eq ↦ by rw [eq] at hex; linarith)
          have h_ae_gt : slope e f < slope a e :=
            (orient_lt_zero_iff_slope_lt hex hef).mp (by
              have : orient a e f = orient e f a := by unfold orient; ring
              linarith)
          have h_af_gt : slope e f < slope a f := by
            have hsp : slope a f * (f 0 - a 0) = slope a e * (e 0 - a 0) + slope e f * (f 0 - e 0) := by
              unfold slope
              field_simp [show f 0 - a 0 ≠ 0 by linarith, show e 0 - a 0 ≠ 0 by linarith,
                show f 0 - e 0 ≠ 0 by linarith]; ring
            nlinarith
          linarith
      · have hor_b := hbr b (Finset.mem_union_right _ (hC2_r_sub hb2))
          (fun eq ↦ by rw [eq] at hfx; linarith)
          (fun eq ↦ by rw [eq] at hfx; linarith)
        have h_fb_lt : slope f b < slope e f := (orient_lt_zero_iff_slope_lt hef hfx).mp hor_b
        have h_bc_lt : slope b c < slope f b :=
          (orient_lt_zero_iff_slope_lt hfx hbc).mp (hC2cap f hfC2 b (hC2_r_sub hb2) c (hC2_r_sub hc2) hfx hbc)
        have h_eb_gt : slope f b < slope e b := by
          have hsp : slope e b * (b 0 - e 0) = slope e f * (f 0 - e 0) + slope f b * (b 0 - f 0) := by
            unfold slope
            field_simp [show b 0 - e 0 ≠ 0 by linarith, show f 0 - e 0 ≠ 0 by linarith,
              show b 0 - f 0 ≠ 0 by linarith]; ring
          nlinarith
        rcases eq_or_lt_of_le hab_e.1 with hex | hex
        · rw [hdx a (hC1L.trans hLX (hC1_l_sub ha1)) e (hC1L.trans hLX heC1) hex]; linarith
        · have hor_a := hbr a (Finset.mem_union_left _ (hC1_l_sub ha1))
            (fun eq ↦ by rw [eq] at hex; linarith)
            (fun eq ↦ by rw [eq] at hex; linarith)
          have h_ae_gt : slope e f < slope a e :=
            (orient_lt_zero_iff_slope_lt hex hef).mp (by
              have : orient a e f = orient e f a := by unfold orient; ring
              linarith)
          have h_ab_gt : slope e b < slope a b := by
            have hsp : slope a b * (b 0 - a 0) = slope a e * (e 0 - a 0) + slope e b * (b 0 - e 0) := by
              unfold slope
              field_simp [show b 0 - a 0 ≠ 0 by linarith, show e 0 - a 0 ≠ 0 by linarith,
                show b 0 - e 0 ≠ 0 by linarith]; ring
            have h_eb_lt_ae : slope e b < slope a e := by
              have hsp2 : slope e b * (b 0 - e 0) = slope e f * (f 0 - e 0) + slope f b * (b 0 - f 0) := by
                unfold slope
                field_simp [show b 0 - e 0 ≠ 0 by linarith, show f 0 - e 0 ≠ 0 by linarith,
                  show b 0 - f 0 ≠ 0 by linarith]; ring
              nlinarith
            nlinarith
          linarith
    · exfalso; linarith [(Finset.mem_filter.mp ha2).2, (Finset.mem_filter.mp hb1).2, hef]
    · exfalso; linarith [(Finset.mem_filter.mp ha2).2, (Finset.mem_filter.mp hb1).2, hef]
    · exfalso; linarith [(Finset.mem_filter.mp hb2).2, (Finset.mem_filter.mp hc1).2, hef]
    · exact hC2cap a (hC2_r_sub ha2) b (hC2_r_sub hb2) c (hC2_r_sub hc2) hab hbc
  have hp_out : p ∈ C_out := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpC1, hC1ge e heC1⟩)
  have hq_out : q ∈ C_out := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqC2, hC2le f hfC2⟩)
  have hCout_rng : ∀ z ∈ C_out, p 0 ≤ z 0 ∧ z 0 ≤ q 0 := fun z hz ↦ by
    rcases Finset.mem_union.mp hz with h | h
    · have hz1 := hC1_l_sub h
      exact ⟨hC1ge z hz1, (hsep12 z hz1 q hqC2).le⟩
    · have hz2 := hC2_r_sub h
      exact ⟨(hsep12 p hpC1 z hz2).le, hC2le z hz2⟩
  have htail_mem : C₁.filter (fun z ↦ e 0 ≤ z 0) ∈ startCapsLt X e (slope e f) := by
    rw [startCapsLt, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨(Finset.filter_subset _ C₁).trans (hC1L.trans hLX),
      fun a ha b hb c hc ↦ hC1cap a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
        c (Finset.mem_filter.mp hc).1,
      Finset.mem_filter.mpr ⟨heC1, le_rfl⟩,
      fun w hw ↦ (Finset.mem_filter.mp hw).2,
      fun w hw hne ↦ ?_⟩
    have hew : e 0 < w 0 := lt_of_le_of_ne (Finset.mem_filter.mp hw).2 fun eq ↦
      hne (hdx w (hC1L.trans hLX (Finset.mem_filter.mp hw).1) e (hC1L.trans hLX heC1) eq.symm)
    have hor := hbr w (Finset.mem_union_left _ (Finset.mem_filter.mp hw).1) hne
      (fun eq ↦ by
        have := hsep12 w (Finset.mem_filter.mp hw).1 f hfC2
        rw [eq] at this; exact lt_irrefl _ this)
    have : orient e w f = -orient e f w := by unfold orient; ring
    have hwf : w 0 < f 0 := hsep12 w (Finset.mem_filter.mp hw).1 f hfC2
    have hbt := slope_between_of_orient_pos hew hwf (by linarith)
    exact hbt.1
  have hhead_mem : C₂.filter (fun z ↦ z 0 ≤ f 0) ∈ endingCapsAt X f (slope e f) := by
    rw [endingCapsAt, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨(Finset.filter_subset _ C₂).trans (hC2R.trans hRX),
      fun a ha b hb c hc ↦ hC2cap a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
        c (Finset.mem_filter.mp hc).1,
      Finset.mem_filter.mpr ⟨hfC2, le_rfl⟩,
      fun w hw ↦ (Finset.mem_filter.mp hw).2,
      fun w hw hne ↦ ?_⟩
    have hwf : w 0 < f 0 := lt_of_le_of_ne (Finset.mem_filter.mp hw).2 fun eq ↦
      hne (hdx w (hC2R.trans hRX (Finset.mem_filter.mp hw).1) f (hC2R.trans hRX hfC2) eq)
    have hor := hbr w (Finset.mem_union_right _ (Finset.mem_filter.mp hw).1)
      (fun eq ↦ by
        have := hsep12 e heC1 w (Finset.mem_filter.mp hw).1
        rw [eq] at this; exact lt_irrefl _ this) hne
    have hew : e 0 < w 0 := hsep12 e heC1 w (Finset.mem_filter.mp hw).1
    have h_ew_lt : slope e w < slope w f := (orient_pos_iff_slope_lt hew hwf).mp (by
      have : orient e w f = -orient e f w := by unfold orient; ring
      linarith)
    have hsp : slope e f * (f 0 - e 0) = slope e w * (w 0 - e 0) + slope w f * (f 0 - w 0) := by
      unfold slope
      field_simp [show f 0 - e 0 ≠ 0 by linarith, show w 0 - e 0 ≠ 0 by linarith,
        show f 0 - w 0 ≠ 0 by linarith]
      ring
    nlinarith
  refine ⟨e, f, heC1, hfC2, hCout_cap, hp_out, hq_out, hCout_rng, hCout_sub,
    htail_mem, hhead_mem, ?_, ?_, ?_, ?_⟩
  · ext z; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hz; rcases le_total (z 0) (e 0) with h | h
      · exact Or.inl ⟨Or.inl ⟨hz, h⟩, h⟩
      · exact Or.inr ⟨hz, h⟩
    · rintro (⟨⟨hz, _⟩ | ⟨hz, hfz⟩, hze⟩ | ⟨hz, _⟩)
      · exact hz
      · exfalso; linarith
      · exact hz
  · ext z; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hz; rcases le_total (f 0) (z 0) with h | h
      · exact Or.inl ⟨Or.inr ⟨hz, h⟩, h⟩
      · exact Or.inr ⟨hz, h⟩
    · rintro (⟨⟨hz, hze⟩ | ⟨hz, _⟩, hfz⟩ | ⟨hz, _⟩)
      · exfalso; linarith
      · exact hz
      · exact hz
  · intro z hz; constructor
    · intro hzL; rcases Finset.mem_union.mp hz with h | h
      · exact (Finset.mem_filter.mp h).2
      · exfalso; exact absurd (hsep z hzL z (hC2R (hC2_r_sub h))) (lt_irrefl _)
    · intro hze; rcases Finset.mem_union.mp hz with h | h
      · exact hC1L (hC1_l_sub h)
      · exfalso; linarith [(Finset.mem_filter.mp h).2]
  · intro z hz; constructor
    · intro hzR; rcases Finset.mem_union.mp hz with h | h
      · exfalso; exact absurd (hsep z (hC1L (hC1_l_sub h)) z hzR) (lt_irrefl _)
      · exact (Finset.mem_filter.mp h).2
    · intro hfz; rcases Finset.mem_union.mp hz with h | h
      · exfalso; linarith [(Finset.mem_filter.mp h).2]
      · exact hC2R (hC2_r_sub h)

/- ### Fiber bounds and `(2.4)` -/

/- Caps in `X` starting at `p` and ending at `q`. -/
noncomputable def capsBetween (X : Finset ℝ²) (p q : ℝ²) : Finset (Finset ℝ²) :=
  open scoped Classical in
  X.powerset.filter fun S ↦ IsCap S ∧ p ∈ S ∧ q ∈ S ∧ ∀ w ∈ S, p 0 ≤ w 0 ∧ w 0 ≤ q 0

/- Cups in `X` starting at `p` and ending at `q`. -/
noncomputable def cupsBetween (X : Finset ℝ²) (p q : ℝ²) : Finset (Finset ℝ²) :=
  open scoped Classical in
  X.powerset.filter fun S ↦ IsCup S ∧ p ∈ S ∧ q ∈ S ∧ ∀ w ∈ S, p 0 ≤ w 0 ∧ w 0 ≤ q 0

/- Cap splicing cardinality bound (paper §2.1, line 114):
`|startCapsFrom L p| * |endingCapsTo R q| ≤ |capsBetween X p q| * capCount X * 2^s`. -/
set_option maxHeartbeats 2400000 in
theorem splice_cap_card_le {X L R : Finset ℝ²}
    (hLX : L ⊆ X) (hRX : R ⊆ X)
    (hsep : ∀ u ∈ L, ∀ v ∈ R, u 0 < v 0)
    (hdx : IsDistinctX X) (hnt : NonTrilinear (X : Set ℝ²))
    {p q : ℝ²} (hpL : p ∈ L) (hqR : q ∈ R)
    {s : ℝ}
    (hgap : ∀ e ∈ L, ∀ f ∈ R, xLog X f (slope e f) - xLog X e (slope e f) < s) :
    ((startCapsFrom L p).card : ℝ) * ((endingCapsTo R q).card : ℝ) ≤
      ((capsBetween X p q).card : ℝ) * (capCount X : ℝ) * (2 : ℝ) ^ s := by
  classical
  let dom := startCapsFrom L p ×ˢ endingCapsTo R q
  let dst := capsBetween X p q
  -- Opaque choice of bridge pair (e, f) for each (C₁, C₂) ∈ dom to prevent whnf unfolding.
  let hasBridge (pr : Finset ℝ² × Finset ℝ²) : Prop :=
    pr ∈ dom →
    ∃ ef : ℝ² × ℝ²,
      ef.1 ∈ pr.1 ∧ ef.2 ∈ pr.2 ∧
      let C_out := pr.1.filter (fun z ↦ z 0 ≤ ef.1 0) ∪ pr.2.filter (fun z ↦ ef.2 0 ≤ z 0)
      IsCap C_out ∧ p ∈ C_out ∧ q ∈ C_out ∧
      (∀ z ∈ C_out, p 0 ≤ z 0 ∧ z 0 ≤ q 0) ∧
      C_out ⊆ X ∧
      pr.1.filter (fun z ↦ ef.1 0 ≤ z 0) ∈ startCapsLt X ef.1 (slope ef.1 ef.2) ∧
      pr.2.filter (fun z ↦ z 0 ≤ ef.2 0) ∈ endingCapsAt X ef.2 (slope ef.1 ef.2) ∧
      pr.1 = C_out.filter (fun z ↦ z 0 ≤ ef.1 0) ∪ pr.1.filter (fun z ↦ ef.1 0 ≤ z 0) ∧
      pr.2 = C_out.filter (fun z ↦ ef.2 0 ≤ z 0) ∪ pr.2.filter (fun z ↦ z 0 ≤ ef.2 0) ∧
      (∀ z ∈ C_out, z ∈ L ↔ z 0 ≤ ef.1 0) ∧
      (∀ z ∈ C_out, z ∈ R ↔ ef.2 0 ≤ z 0)
  have hbr_all : ∀ pr, ∃ ef : ℝ² × ℝ², hasBridge pr → True := fun _ ↦ ⟨(p, q), fun _ ↦ trivial⟩
  have hbr_ex : ∀ pr, ∃ ef : ℝ² × ℝ²,
      pr ∈ dom →
      ef.1 ∈ pr.1 ∧ ef.2 ∈ pr.2 ∧
      let C_out := pr.1.filter (fun z ↦ z 0 ≤ ef.1 0) ∪ pr.2.filter (fun z ↦ ef.2 0 ≤ z 0)
      IsCap C_out ∧ p ∈ C_out ∧ q ∈ C_out ∧
      (∀ z ∈ C_out, p 0 ≤ z 0 ∧ z 0 ≤ q 0) ∧
      C_out ⊆ X ∧
      pr.1.filter (fun z ↦ ef.1 0 ≤ z 0) ∈ startCapsLt X ef.1 (slope ef.1 ef.2) ∧
      pr.2.filter (fun z ↦ z 0 ≤ ef.2 0) ∈ endingCapsAt X ef.2 (slope ef.1 ef.2) ∧
      pr.1 = C_out.filter (fun z ↦ z 0 ≤ ef.1 0) ∪ pr.1.filter (fun z ↦ ef.1 0 ≤ z 0) ∧
      pr.2 = C_out.filter (fun z ↦ ef.2 0 ≤ z 0) ∪ pr.2.filter (fun z ↦ z 0 ≤ ef.2 0) ∧
      (∀ z ∈ C_out, z ∈ L ↔ z 0 ≤ ef.1 0) ∧
      (∀ z ∈ C_out, z ∈ R ↔ ef.2 0 ≤ z 0) := by
    intro pr
    by_cases hpr : pr ∈ dom
    · obtain ⟨e, f, hspec⟩ := splice_cap_exists hLX hRX hsep hdx hnt hpL hqR
        (Finset.mem_product.mp hpr).1 (Finset.mem_product.mp hpr).2
      exact ⟨(e, f), fun _ ↦ hspec⟩
    · exact ⟨(p, q), fun h ↦ absurd h hpr⟩
  choose bridgeOf hbridgeOf using hbr_ex
  let φ (pr : Finset ℝ² × Finset ℝ²) : Finset ℝ² :=
    let ef := bridgeOf pr
    pr.1.filter (fun z ↦ z 0 ≤ ef.1 0) ∪ pr.2.filter (fun z ↦ ef.2 0 ≤ z 0)
  have hφ_mem : ∀ pr ∈ dom, φ pr ∈ dst := by
    intro pr hpr
    have hspec := hbridgeOf pr hpr
    simp only [dst, capsBetween, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hspec.2.2.2.2.2.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2.1⟩
  have hfiber_le : ∀ C_out ∈ dst,
      ((dom.filter fun pr ↦ φ pr = C_out).card : ℝ) ≤ (capCount X : ℝ) * (2 : ℝ) ^ s := by
    intro C_out _
    let fib := dom.filter fun pr ↦ φ pr = C_out
    by_cases hfe : fib.Nonempty
    · obtain ⟨pr0, hpr0⟩ := hfe
      have hpr0_dom : pr0 ∈ dom := (Finset.mem_filter.mp hpr0).1
      have hpr0_eq : φ pr0 = C_out := (Finset.mem_filter.mp hpr0).2
      set e := (bridgeOf pr0).1
      set f := (bridgeOf pr0).2
      have hspec0 := hbridgeOf pr0 hpr0_dom
      have heL : e ∈ L :=
        Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hpr0_dom).1).1 hspec0.1
      have hfR : f ∈ R :=
        Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hpr0_dom).2).1 hspec0.2.1
      have hsame_br : ∀ pr ∈ fib, bridgeOf pr = (e, f) := by
        intro pr hpr
        have hpr_dom : pr ∈ dom := (Finset.mem_filter.mp hpr).1
        have hpr_eq : φ pr = C_out := (Finset.mem_filter.mp hpr).2
        obtain ⟨he0_m, hf0_m, _, _, _, _, _, _, _, _, _, hL0_iff, hR0_iff⟩ := hbridgeOf pr0 hpr0_dom
        obtain ⟨he_m, hf_m, _, _, _, _, _, _, _, _, _, hL_iff, hR_iff⟩ := hbridgeOf pr hpr_dom
        set e' := (bridgeOf pr).1
        set f' := (bridgeOf pr).2
        have he_in_C : e ∈ C_out := by
          rw [← hpr0_eq]; exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he0_m, le_rfl⟩)
        have he'_in_C : e' ∈ C_out := by
          rw [← hpr_eq]; exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he_m, le_rfl⟩)
        have hf_in_C : f ∈ C_out := by
          rw [← hpr0_eq]; exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf0_m, le_rfl⟩)
        have hf'_in_C : f' ∈ C_out := by
          rw [← hpr_eq]; exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf_m, le_rfl⟩)
        have he'_L : e' ∈ L :=
          Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hpr_dom).1).1 he_m
        have hf'_R : f' ∈ R :=
          Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hpr_dom).2).1 hf_m
        have h_ee' : e' = e := by
          have h1 : e' 0 ≤ e 0 := (hL0_iff e' (by change e' ∈ φ pr0; rwa [hpr0_eq])).mp he'_L
          have h2 : e 0 ≤ e' 0 := (hL_iff e (by change e ∈ φ pr; rwa [hpr_eq])).mp heL
          exact hdx e' (hLX he'_L) e (hLX heL) (le_antisymm h1 h2)
        have h_ff' : f' = f := by
          have h1 : f 0 ≤ f' 0 := (hR0_iff f' (by change f' ∈ φ pr0; rwa [hpr0_eq])).mp hf'_R
          have h2 : f' 0 ≤ f 0 := (hR_iff f (by change f ∈ φ pr; rwa [hpr_eq])).mp hfR
          exact hdx f' (hRX hf'_R) f (hRX hfR) (le_antisymm h2 h1)
        exact Prod.ext h_ee' h_ff'
      let θ := slope e f
      let lostMap (pr : Finset ℝ² × Finset ℝ²) : Finset ℝ² × Finset ℝ² :=
        (pr.1.filter fun z ↦ e 0 ≤ z 0, pr.2.filter fun z ↦ z 0 ≤ f 0)
      have hmaps_lost : ∀ pr ∈ fib, lostMap pr ∈ startCapsLt X e θ ×ˢ endingCapsAt X f θ := by
        intro pr hpr
        have hpr_dom := (Finset.mem_filter.mp hpr).1
        have hbr := hsame_br pr hpr
        have hspec := hbridgeOf pr hpr_dom
        rw [hbr] at hspec
        obtain ⟨_, _, _, _, _, _, _, htail, hhead, _, _, _, _⟩ := hspec
        exact Finset.mem_product.mpr ⟨htail, hhead⟩
      have hinj_lost : Set.InjOn lostMap (fib : Set (Finset ℝ² × Finset ℝ²)) := by
        intro pr1 h1 pr2 h2 hEq
        have h1_m := Finset.mem_coe.mp h1
        have h2_m := Finset.mem_coe.mp h2
        have h1_d := (Finset.mem_filter.mp h1_m).1
        have h2_d := (Finset.mem_filter.mp h2_m).1
        have hs1 := hbridgeOf pr1 h1_d; rw [hsame_br pr1 h1_m] at hs1
        have hs2 := hbridgeOf pr2 h2_d; rw [hsame_br pr2 h2_m] at hs2
        obtain ⟨_, _, _, _, _, _, _, _, _, hrec1_0, hrec1_1, _, _⟩ := hs1
        obtain ⟨_, _, _, _, _, _, _, _, _, hrec2_0, hrec2_1, _, _⟩ := hs2
        have hφ1 : pr1.1.filter (fun z ↦ z 0 ≤ e 0) ∪ pr1.2.filter (fun z ↦ f 0 ≤ z 0) = C_out := by
          have h := (Finset.mem_filter.mp h1_m).2; simpa [φ, hsame_br pr1 h1_m] using h
        have hφ2 : pr2.1.filter (fun z ↦ z 0 ≤ e 0) ∪ pr2.2.filter (fun z ↦ f 0 ≤ z 0) = C_out := by
          have h := (Finset.mem_filter.mp h2_m).2; simpa [φ, hsame_br pr2 h2_m] using h
        rw [hφ1] at hrec1_0 hrec1_1
        rw [hφ2] at hrec2_0 hrec2_1
        exact Prod.ext (by rw [hrec1_0, hrec2_0]; congr 1; exact congrArg Prod.fst hEq)
                       (by rw [hrec1_1, hrec2_1]; congr 1; exact congrArg Prod.snd hEq)
      have hfib_nat : fib.card ≤ (startCapsLt X e θ).card * (endingCapsAt X f θ).card := by
        calc fib.card
            = (fib.image lostMap).card := (Finset.card_image_of_injOn hinj_lost).symm
          _ ≤ (startCapsLt X e θ ×ˢ endingCapsAt X f θ).card :=
              Finset.card_le_card fun x hx ↦ by
                obtain ⟨pr, hpr, rfl⟩ := Finset.mem_image.mp hx
                exact hmaps_lost pr hpr
          _ = _ := Finset.card_product _ _
      have he_pos : (0 : ℝ) < (endingCapsAt X e θ).card :=
        Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_endingCapsAt_card (hLX heL) θ))
      have hf_pos : (0 : ℝ) < (endingCapsAt X f θ).card :=
        Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_endingCapsAt_card (hRX hfR) θ))
      have hconcat : ((endingCapsAt X e θ).card : ℝ) * ((startCapsLt X e θ).card : ℝ) ≤ (capCount X : ℝ) := by
        exact_mod_cast endingCapsAt_mul_startCapsLt_le hdx e θ
      have hf_le : ((endingCapsAt X f θ).card : ℝ) ≤ (2 : ℝ) ^ s * ((endingCapsAt X e θ).card : ℝ) := by
        have hg := hgap e heL f hfR
        unfold xLog at hg
        have hdiv : Real.logb 2 (((endingCapsAt X f θ).card : ℝ) / ((endingCapsAt X e θ).card : ℝ)) < s := by
          rw [Real.logb_div hf_pos.ne' he_pos.ne']; linarith
        have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hdiv.le
        rw [Real.rpow_logb (by norm_num) (by norm_num) (div_pos hf_pos he_pos)] at hpow
        exact (div_le_iff₀ he_pos).mp hpow
      have hmul : (fib.card : ℝ) * ((endingCapsAt X e θ).card : ℝ) ≤
          (capCount X : ℝ) * (2 : ℝ) ^ s * ((endingCapsAt X e θ).card : ℝ) := by
        calc (fib.card : ℝ) * ((endingCapsAt X e θ).card : ℝ)
            ≤ ((startCapsLt X e θ).card : ℝ) * ((endingCapsAt X f θ).card : ℝ) *
                ((endingCapsAt X e θ).card : ℝ) := by
              exact_mod_cast Nat.mul_le_mul_right _ hfib_nat
          _ = (((endingCapsAt X e θ).card : ℝ) * ((startCapsLt X e θ).card : ℝ)) *
                ((endingCapsAt X f θ).card : ℝ) := by ring
          _ ≤ (capCount X : ℝ) * ((2 : ℝ) ^ s * ((endingCapsAt X e θ).card : ℝ)) :=
              mul_le_mul hconcat hf_le hf_pos.le (Nat.cast_nonneg _)
          _ = (capCount X : ℝ) * (2 : ℝ) ^ s * ((endingCapsAt X e θ).card : ℝ) := by ring
      exact le_of_mul_le_mul_right hmul he_pos
    · have hzero : fib.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hfe)
      rw [hzero]; simp only [Nat.cast_zero]; positivity
  have hsum := Finset.card_eq_sum_card_fiberwise (f := φ) (s := dom) (t := dst) hφ_mem
  calc ((startCapsFrom L p).card : ℝ) * ((endingCapsTo R q).card : ℝ)
      = (dom.card : ℝ) := by
          rw [show dom.card = (startCapsFrom L p).card * (endingCapsTo R q).card from
            Finset.card_product _ _]; push_cast; rfl
    _ = ∑ C_out ∈ dst, ((dom.filter fun pr ↦ φ pr = C_out).card : ℝ) := by exact_mod_cast hsum
    _ ≤ ∑ _C_out ∈ dst, (capCount X : ℝ) * (2 : ℝ) ^ s := Finset.sum_le_sum hfiber_le
    _ = (dst.card : ℝ) * (capCount X : ℝ) * (2 : ℝ) ^ s := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

/- Symmetric cup splicing cardinality bound via `vflip`. -/
set_option maxHeartbeats 2400000 in
theorem splice_cup_card_le {X L R : Finset ℝ²}
    (hLX : L ⊆ X) (hRX : R ⊆ X)
    (hsep : ∀ u ∈ L, ∀ v ∈ R, u 0 < v 0)
    (hdx : IsDistinctX X) (hnt : NonTrilinear (X : Set ℝ²))
    {p q : ℝ²} (hpL : p ∈ L) (hqR : q ∈ R)
    {s : ℝ}
    (hgap : ∀ e ∈ L, ∀ f ∈ R, yLog X f (slope e f) - yLog X e (slope e f) < s) :
    ((startCupsFrom L p).card : ℝ) * ((endingCupsTo R q).card : ℝ) ≤
      ((cupsBetween X p q).card : ℝ) * (cupCount X : ℝ) * (2 : ℝ) ^ s := by
  classical
  have hvf_inv : ∀ x : ℝ², vflip (vflip x) = x := fun x ↦ by apply pt_ext <;> simp [vflip]
  have hslope_vf : ∀ a b : ℝ², slope (vflip a) (vflip b) = -slope a b := by
    intro a b; unfold slope vflip
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, mkPt_zero, mkPt_one]; ring
  let Xf := X.image vflip
  let Lf := L.image vflip
  let Rf := R.image vflip
  have hdx_f : IsDistinctX Xf := by
    intro a ha b hb hab
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
    rw [hdx u hu v hv hab]
  have hnt_f : NonTrilinear ((Xf : Finset ℝ²) : Set ℝ²) := by
    intro x hx y hy z hz hxy hyz hxz hc
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    exact hnt hx' hy' hz' (fun e1 ↦ hxy (by rw [e1])) (fun e2 ↦ hyz (by rw [e2]))
      (fun e3 ↦ hxz (by rw [e3]))
      (collinear_of_orient_eq_zero (by have := orient_eq_zero_of_collinear hc; rw [vflip_orient] at this; linarith))
  have hsep_f : ∀ u ∈ Lf, ∀ v ∈ Rf, u 0 < v 0 := by
    intro u hu v hv
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
    exact hsep u' hu' v' hv'
  have hcard_end : ∀ v t, (endingCupsAt X v t).card = (endingCapsAt Xf (vflip v) (-t)).card := by
    intro v t
    refine Finset.card_bij (fun S _ ↦ S.image vflip) ?_ ?_ ?_
    · intro S hS
      simp only [endingCupsAt, endingCapsAt, Finset.mem_filter, Finset.mem_powerset] at hS ⊢
      refine ⟨Finset.image_subset_image hS.1, vflip_isCap_of_isCup hS.2.1,
        Finset.mem_image_of_mem vflip hS.2.2.1,
        fun w hw ↦ by obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw; exact hS.2.2.2.1 u hu,
        fun w hw hne ↦ by
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
          rw [hslope_vf]; linarith [hS.2.2.2.2 u hu (fun eq ↦ hne (by rw [eq]))]⟩
    · intro S1 _ S2 _ hEq; exact Finset.image_injective vflip.injective hEq
    · intro T hT
      simp only [endingCapsAt, Finset.mem_filter, Finset.mem_powerset] at hT
      refine ⟨T.image vflip, ?_, ?_⟩
      · simp only [endingCupsAt, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨fun u hu ↦ by
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hT.1 hw); rwa [hvf_inv x],
          vflip_isCup_of_isCap hT.2.1,
          by have hv := Finset.mem_image_of_mem vflip hT.2.2.1
             change vflip (vflip v) ∈ T.image vflip at hv; rwa [hvf_inv v] at hv,
          fun u hu ↦ by obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu; exact hT.2.2.2.1 w hw,
          fun u hu hne ↦ by
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
            have hne' : w ≠ vflip v := fun eq ↦ hne (by rw [eq, hvf_inv v])
            have hsl := hT.2.2.2.2 w hw hne'
            have : slope (vflip w) v = -slope w (vflip v) := by
              have := hslope_vf w (vflip v); rwa [hvf_inv v] at this
            linarith⟩
      · ext z; constructor
        · intro hz; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu; rwa [hvf_inv w]
        · intro hz; exact Finset.mem_image.mpr ⟨vflip z, Finset.mem_image_of_mem vflip hz, hvf_inv z⟩
  have hgap_f : ∀ e ∈ Lf, ∀ f ∈ Rf, xLog Xf f (slope e f) - xLog Xf e (slope e f) < s := by
    intro e he f hf
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    obtain ⟨f', hf', rfl⟩ := Finset.mem_image.mp hf
    have := hgap e' he' f' hf'
    unfold yLog xLog at *
    rwa [hslope_vf e' f', ← hcard_end f' (slope e' f'), ← hcard_end e' (slope e' f')]
  have hmain := splice_cap_card_le (Finset.image_subset_image hLX) (Finset.image_subset_image hRX)
    hsep_f hdx_f hnt_f (Finset.mem_image_of_mem vflip hpL) (Finset.mem_image_of_mem vflip hqR) hgap_f
  have hstart_eq : (startCupsFrom L p).card = (startCapsFrom Lf (vflip p)).card := by
    refine Finset.card_bij (fun S _ ↦ S.image vflip) ?_ ?_ ?_
    · intro S hS; simp only [startCupsFrom, startCapsFrom, Finset.mem_filter, Finset.mem_powerset] at hS ⊢
      exact ⟨Finset.image_subset_image hS.1, vflip_isCap_of_isCup hS.2.1,
        Finset.mem_image_of_mem vflip hS.2.2.1,
        fun w hw ↦ by obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw; exact hS.2.2.2 u hu⟩
    · intro _ _ _ _ hEq; exact Finset.image_injective vflip.injective hEq
    · intro T hT; simp only [startCapsFrom, Finset.mem_filter, Finset.mem_powerset] at hT
      refine ⟨T.image vflip, ?_, ?_⟩
      · simp only [startCupsFrom, Finset.mem_filter, Finset.mem_powerset]
        exact ⟨fun u hu ↦ by
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hT.1 hw); rwa [hvf_inv x],
          vflip_isCup_of_isCap hT.2.1,
          by have hv := Finset.mem_image_of_mem vflip hT.2.2.1
             change vflip (vflip p) ∈ T.image vflip at hv; rwa [hvf_inv p] at hv,
          fun u hu ↦ by obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu; exact hT.2.2.2 w hw⟩
      · ext z; constructor
        · intro hz; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu; rwa [hvf_inv w]
        · intro hz; exact Finset.mem_image.mpr ⟨vflip z, Finset.mem_image_of_mem vflip hz, hvf_inv z⟩
  have hend_eq : (endingCupsTo R q).card = (endingCapsTo Rf (vflip q)).card := by
    refine Finset.card_bij (fun S _ ↦ S.image vflip) ?_ ?_ ?_
    · intro S hS; simp only [endingCupsTo, endingCapsTo, Finset.mem_filter, Finset.mem_powerset] at hS ⊢
      exact ⟨Finset.image_subset_image hS.1, vflip_isCap_of_isCup hS.2.1,
        Finset.mem_image_of_mem vflip hS.2.2.1,
        fun w hw ↦ by obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw; exact hS.2.2.2 u hu⟩
    · intro _ _ _ _ hEq; exact Finset.image_injective vflip.injective hEq
    · intro T hT; simp only [endingCapsTo, Finset.mem_filter, Finset.mem_powerset] at hT
      refine ⟨T.image vflip, ?_, ?_⟩
      · simp only [endingCupsTo, Finset.mem_filter, Finset.mem_powerset]
        exact ⟨fun u hu ↦ by
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hT.1 hw); rwa [hvf_inv x],
          vflip_isCup_of_isCap hT.2.1,
          by have hv := Finset.mem_image_of_mem vflip hT.2.2.1
             change vflip (vflip q) ∈ T.image vflip at hv; rwa [hvf_inv q] at hv,
          fun u hu ↦ by obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu; exact hT.2.2.2 w hw⟩
      · ext z; constructor
        · intro hz; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu; rwa [hvf_inv w]
        · intro hz; exact Finset.mem_image.mpr ⟨vflip z, Finset.mem_image_of_mem vflip hz, hvf_inv z⟩
  have hbet_eq : (cupsBetween X p q).card = (capsBetween Xf (vflip p) (vflip q)).card := by
    refine Finset.card_bij (fun S _ ↦ S.image vflip) ?_ ?_ ?_
    · intro S hS; simp only [cupsBetween, capsBetween, Finset.mem_filter, Finset.mem_powerset] at hS ⊢
      exact ⟨Finset.image_subset_image hS.1, vflip_isCap_of_isCup hS.2.1,
        Finset.mem_image_of_mem vflip hS.2.2.1, Finset.mem_image_of_mem vflip hS.2.2.2.1,
        fun w hw ↦ by obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw; exact hS.2.2.2.2 u hu⟩
    · intro _ _ _ _ hEq; exact Finset.image_injective vflip.injective hEq
    · intro T hT; simp only [capsBetween, Finset.mem_filter, Finset.mem_powerset] at hT
      refine ⟨T.image vflip, ?_, ?_⟩
      · simp only [cupsBetween, Finset.mem_filter, Finset.mem_powerset]
        exact ⟨fun u hu ↦ by
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hT.1 hw); rwa [hvf_inv x],
          vflip_isCup_of_isCap hT.2.1,
          by have hv := Finset.mem_image_of_mem vflip hT.2.2.1
             change vflip (vflip p) ∈ T.image vflip at hv; rwa [hvf_inv p] at hv,
          by have hv := Finset.mem_image_of_mem vflip hT.2.2.2.1
             change vflip (vflip q) ∈ T.image vflip at hv; rwa [hvf_inv q] at hv,
          fun u hu ↦ by obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu; exact hT.2.2.2.2 w hw⟩
      · ext z; constructor
        · intro hz; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu; rwa [hvf_inv w]
        · intro hz; exact Finset.mem_image.mpr ⟨vflip z, Finset.mem_image_of_mem vflip hz, hvf_inv z⟩
  have hcap_eq : cupCount X = capCount Xf := by
    unfold cupCount capCount
    refine Finset.card_bij (fun S _ ↦ S.image vflip) ?_ ?_ ?_
    · intro S hS; simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
      exact ⟨Finset.image_subset_image hS.1, hS.2.1.image vflip, vflip_isCap_of_isCup hS.2.2⟩
    · intro _ _ _ _ hEq; exact Finset.image_injective vflip.injective hEq
    · intro T hT; simp only [Finset.mem_filter, Finset.mem_powerset] at hT
      refine ⟨T.image vflip, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨fun u hu ↦ by
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hT.1 hw); rwa [hvf_inv x],
          hT.2.1.image vflip, vflip_isCup_of_isCap hT.2.2⟩
      · ext z; constructor
        · intro hz; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu; rwa [hvf_inv w]
        · intro hz; exact Finset.mem_image.mpr ⟨vflip z, Finset.mem_image_of_mem vflip hz, hvf_inv z⟩
  rw [hstart_eq, hend_eq, hbet_eq, hcap_eq]
  exact hmain

/- Paper `(2.4)`: `|capsBetween X p q| * |cupsBetween X p q| ≤ Erdos838.numConvexSubsets X`. -/
theorem capsBetween_mul_cupsBetween_le_numConvex {X : Finset ℝ²}
    (hdx : IsDistinctX X) {p q : ℝ²} (hpq : p 0 < q 0) :
    (capsBetween X p q).card * (cupsBetween X p q).card ≤ Erdos838.numConvexSubsets X := by
  classical
  have hC_above : ∀ C ∈ capsBetween X p q, ∀ c ∈ C, c ≠ p → c ≠ q → 0 < orient p q c := by
    intro C hC c hc hcp hcq
    simp only [capsBetween, Finset.mem_filter, Finset.mem_powerset] at hC
    have hpc : p 0 < c 0 := lt_of_le_of_ne (hC.2.2.2.2 c hc).1 fun e ↦
      hcp (hdx c (hC.1 hc) p (hC.1 hC.2.2.1) e.symm)
    have hcq_x : c 0 < q 0 := lt_of_le_of_ne (hC.2.2.2.2 c hc).2 fun e ↦
      hcq (hdx c (hC.1 hc) q (hC.1 hC.2.2.2.1) e)
    have hor := hC.2.1 p hC.2.2.1 c hc q hC.2.2.2.1 hpc hcq_x
    have hlt := (orient_lt_zero_iff_slope_lt hpc hcq_x).mp hor
    have hsp : slope p q * (q 0 - p 0) = slope p c * (c 0 - p 0) + slope c q * (q 0 - c 0) := by
      unfold slope
      field_simp [show q 0 - p 0 ≠ 0 by linarith, show c 0 - p 0 ≠ 0 by linarith,
        show q 0 - c 0 ≠ 0 by linarith]; ring
    have hbt : slope p q < slope p c := by nlinarith
    have hline : orient p q c = (q 0 - p 0) * (c 1 - p 1) - (q 1 - p 1) * (c 0 - p 0) := by
      unfold orient; ring
    have hsl_pq : slope p q * (q 0 - p 0) = q 1 - p 1 := by
      unfold slope; field_simp [show q 0 - p 0 ≠ 0 by linarith]
    have hsl_pc : slope p c * (c 0 - p 0) = c 1 - p 1 := by
      unfold slope; field_simp [show c 0 - p 0 ≠ 0 by linarith]
    have : orient p q c = (q 0 - p 0) * (c 0 - p 0) * (slope p c - slope p q) := by
      rw [hline, ← hsl_pq, ← hsl_pc]; ring
    have hmul_pos : 0 < (q 0 - p 0) * (c 0 - p 0) := mul_pos (by linarith) (by linarith)
    nlinarith
  have hU_below : ∀ U ∈ cupsBetween X p q, ∀ u ∈ U, u ≠ p → u ≠ q → orient p q u < 0 := by
    intro U hU u hu hup huq
    simp only [cupsBetween, Finset.mem_filter, Finset.mem_powerset] at hU
    have hpu : p 0 < u 0 := lt_of_le_of_ne (hU.2.2.2.2 u hu).1 fun e ↦
      hup (hdx u (hU.1 hu) p (hU.1 hU.2.2.1) e.symm)
    have huq_x : u 0 < q 0 := lt_of_le_of_ne (hU.2.2.2.2 u hu).2 fun e ↦
      huq (hdx u (hU.1 hu) q (hU.1 hU.2.2.2.1) e)
    have hor := hU.2.1 p hU.2.2.1 u hu q hU.2.2.2.1 hpu huq_x
    have hlt := (orient_pos_iff_slope_lt hpu huq_x).mp hor
    have hsp : slope p q * (q 0 - p 0) = slope p u * (u 0 - p 0) + slope u q * (q 0 - u 0) := by
      unfold slope
      field_simp [show q 0 - p 0 ≠ 0 by linarith, show u 0 - p 0 ≠ 0 by linarith,
        show q 0 - u 0 ≠ 0 by linarith]; ring
    have hbt : slope p u < slope p q := by nlinarith
    have hline : orient p q u = (q 0 - p 0) * (u 1 - p 1) - (q 1 - p 1) * (u 0 - p 0) := by
      unfold orient; ring
    have hsl_pq : slope p q * (q 0 - p 0) = q 1 - p 1 := by
      unfold slope; field_simp [show q 0 - p 0 ≠ 0 by linarith]
    have hsl_pu : slope p u * (u 0 - p 0) = u 1 - p 1 := by
      unfold slope; field_simp [show u 0 - p 0 ≠ 0 by linarith]
    have : orient p q u = (q 0 - p 0) * (u 0 - p 0) * (slope p u - slope p q) := by
      rw [hline, ← hsl_pq, ← hsl_pu]; ring
    have hmul_pos : 0 < (q 0 - p 0) * (u 0 - p 0) := mul_pos (by linarith) (by linarith)
    nlinarith
  let dom := capsBetween X p q ×ˢ cupsBetween X p q
  let convs := X.powerset.filter fun S : Finset ℝ² ↦ ConvexIndep (S : Set ℝ²)
  have hmaps : ∀ pr ∈ dom, pr.1 ∪ pr.2 ∈ convs := by
    intro ⟨C, U⟩ hpr
    obtain ⟨hC, hU⟩ := Finset.mem_product.mp hpr
    have hC' := Finset.mem_filter.mp hC
    have hU' := Finset.mem_filter.mp hU
    have hsub : C ∪ U ⊆ X := Finset.union_subset (Finset.mem_powerset.mp hC'.1) (Finset.mem_powerset.mp hU'.1)
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub,
      cap_cup_union_convexIndep hC'.2.2.1 hC'.2.2.2.1 hU'.2.2.1 hU'.2.2.2.1 hpq
        hC'.2.1 hU'.2.1 hC'.2.2.2.2 hU'.2.2.2.2 (fun a ha b hb ↦ hdx a (hsub ha) b (hsub hb))⟩
  have hinj : Set.InjOn (fun pr : Finset ℝ² × Finset ℝ² ↦ pr.1 ∪ pr.2) (dom : Set _) := by
    intro ⟨C1, U1⟩ h1 ⟨C2, U2⟩ h2 hEq
    obtain ⟨hC1, hU1⟩ := Finset.mem_product.mp (Finset.mem_coe.mp h1)
    obtain ⟨hC2, hU2⟩ := Finset.mem_product.mp (Finset.mem_coe.mp h2)
    have hC_rec : ∀ C U, C ∈ capsBetween X p q → U ∈ cupsBetween X p q →
        (C ∪ U).filter (fun z ↦ 0 ≤ orient p q z) = C := by
      intro C U hC hU
      have hpC := (Finset.mem_filter.mp hC).2.2.1
      have hqC := (Finset.mem_filter.mp hC).2.2.2.1
      ext z; simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hzC | hzU, hge⟩
        · exact hzC
        · by_cases hzp : z = p; · rwa [hzp]
          by_cases hzq : z = q; · rwa [hzq]
          linarith [hU_below U hU z hzU hzp hzq]
      · intro hzC; refine ⟨Or.inl hzC, ?_⟩
        by_cases hzp : z = p; · rw [hzp]; unfold orient; ring_nf; linarith
        by_cases hzq : z = q; · rw [hzq]; unfold orient; ring_nf; linarith
        exact (hC_above C hC z hzC hzp hzq).le
    have hU_rec : ∀ C U, C ∈ capsBetween X p q → U ∈ cupsBetween X p q →
        (C ∪ U).filter (fun z ↦ orient p q z ≤ 0) = U := by
      intro C U hC hU
      have hpU := (Finset.mem_filter.mp hU).2.2.1
      have hqU := (Finset.mem_filter.mp hU).2.2.2.1
      ext z; simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hzC | hzU, hle⟩
        · by_cases hzp : z = p; · rwa [hzp]
          by_cases hzq : z = q; · rwa [hzq]
          linarith [hC_above C hC z hzC hzp hzq]
        · exact hzU
      · intro hzU; refine ⟨Or.inr hzU, ?_⟩
        by_cases hzp : z = p; · rw [hzp]; unfold orient; ring_nf; linarith
        by_cases hzq : z = q; · rw [hzq]; unfold orient; ring_nf; linarith
        exact (hU_below U hU z hzU hzp hzq).le
    have hCeq : C1 = C2 := by
      have := congrArg (fun S : Finset ℝ² ↦ S.filter fun z ↦ 0 ≤ orient p q z) hEq
      rwa [hC_rec C1 U1 hC1 hU1, hC_rec C2 U2 hC2 hU2] at this
    have hUeq : U1 = U2 := by
      have := congrArg (fun S : Finset ℝ² ↦ S.filter fun z ↦ orient p q z ≤ 0) hEq
      rwa [hU_rec C1 U1 hC1 hU1, hU_rec C2 U2 hC2 hU2] at this
    exact Prod.ext hCeq hUeq
  have hcard_le : dom.card ≤ convs.card :=
    calc dom.card = (dom.image fun pr ↦ pr.1 ∪ pr.2).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ convs.card := Finset.card_le_card fun S hS ↦ by
          obtain ⟨pr, hpr, rfl⟩ := Finset.mem_image.mp hS; exact hmaps pr hpr
  have hconvs_eq : convs.card = Erdos838.numConvexSubsets X := (numConvexSubsets_eq_card_filter X).symm
  rw [← hconvs_eq, ← Finset.card_product]; exact hcard_le

/- Paper `(2.4)` in logarithmic form. -/
set_option maxHeartbeats 2400000 in
theorem splice_bound {X L R : Finset ℝ²}
    (hLX : L ⊆ X) (hRX : R ⊆ X)
    (hsep : ∀ u ∈ L, ∀ v ∈ R, u 0 < v 0)
    (hdx : IsDistinctX X) (hnt : NonTrilinear (X : Set ℝ²))
    {p q : ℝ²} (hpL : p ∈ L) (hqR : q ∈ R)
    {s : ℝ}
    (hgap : ∀ e ∈ L, ∀ f ∈ R,
      xLog X f (slope e f) - xLog X e (slope e f) < s ∧
      yLog X f (slope e f) - yLog X e (slope e f) < s) :
    Real.logb 2 ((startCapsFrom L p).card : ℝ) +
    Real.logb 2 ((startCupsFrom L p).card : ℝ) +
    Real.logb 2 ((endingCapsTo R q).card : ℝ) +
    Real.logb 2 ((endingCupsTo R q).card : ℝ) ≤
      Real.logb 2 (Erdos838.numConvexSubsets X : ℝ) +
      (Real.logb 2 (capCount X : ℝ) + Real.logb 2 (cupCount X : ℝ)) + 2 * s := by
  have h1 := splice_cap_card_le hLX hRX hsep hdx hnt hpL hqR (fun e he f hf ↦ (hgap e he f hf).1)
  have h2 := splice_cup_card_le hLX hRX hsep hdx hnt hpL hqR (fun e he f hf ↦ (hgap e he f hf).2)
  have hpq_lt : p 0 < q 0 := hsep p hpL q hqR
  have h3 : ((capsBetween X p q).card : ℝ) * ((cupsBetween X p q).card : ℝ) ≤
      (Erdos838.numConvexSubsets X : ℝ) := by
    exact_mod_cast capsBetween_mul_cupsBetween_le_numConvex hdx hpq_lt
  have hp1 : (0 : ℝ) < (startCapsFrom L p).card := Nat.cast_pos.mpr (one_le_startCapsFrom_card hpL)
  have hp2 : (0 : ℝ) < (startCupsFrom L p).card := Nat.cast_pos.mpr (one_le_startCupsFrom_card hpL)
  have hq1 : (0 : ℝ) < (endingCapsTo R q).card := Nat.cast_pos.mpr (one_le_endingCapsTo_card hqR)
  have hq2 : (0 : ℝ) < (endingCupsTo R q).card := Nat.cast_pos.mpr (one_le_endingCupsTo_card hqR)
  have hcap_pos : (0 : ℝ) < (capCount X : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one
      ((one_le_endingCapsAt_card (hLX hpL) 0).trans (endingCapsAt_card_le_capCount X p 0)))
  have hcup_pos : (0 : ℝ) < (cupCount X : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one
      ((one_le_endingCupsAt_card (hLX hpL) 0).trans (endingCupsAt_card_le_cupCount X p 0)))
  have hF_pos : (0 : ℝ) < (Erdos838.numConvexSubsets X : ℝ) :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < 1)
      (by
        have hc : 1 ≤ (capsBetween X p q).card := by
          classical
          refine Finset.card_pos.mpr ⟨{p, q}, ?_⟩
          simp only [capsBetween, Finset.mem_filter, Finset.mem_powerset]
          refine ⟨fun z hz ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact hLX hpL
            · exact hRX hqR, ?_, by simp, by simp, fun w hw ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact ⟨le_rfl, hpq_lt.le⟩
            · exact ⟨hpq_lt.le, le_rfl⟩⟩
          intro a ha b hb c hc hab hbc
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
          rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
            simp only [ha, hb, hc] at hab hbc <;> linarith
        have hu : 1 ≤ (cupsBetween X p q).card := by
          classical
          refine Finset.card_pos.mpr ⟨{p, q}, ?_⟩
          simp only [cupsBetween, Finset.mem_filter, Finset.mem_powerset]
          refine ⟨fun z hz ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact hLX hpL
            · exact hRX hqR, ?_, by simp, by simp, fun w hw ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact ⟨le_rfl, hpq_lt.le⟩
            · exact ⟨hpq_lt.le, le_rfl⟩⟩
          intro a ha b hb c hc hab hbc
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
          rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
            simp only [ha, hb, hc] at hab hbc <;> linarith
        exact (show (1 : ℝ) ≤ ((capsBetween X p q).card : ℝ) * ((cupsBetween X p q).card : ℝ) by
          exact_mod_cast (show 1 ≤ (capsBetween X p q).card * (cupsBetween X p q).card by nlinarith)).trans h3)
  have hprod :
      ((startCapsFrom L p).card : ℝ) * ((startCupsFrom L p).card : ℝ) *
      ((endingCapsTo R q).card : ℝ) * ((endingCupsTo R q).card : ℝ) ≤
      (Erdos838.numConvexSubsets X : ℝ) * ((capCount X : ℝ) * (cupCount X : ℝ)) *
      (2 : ℝ) ^ (2 * s) := by
    calc ((startCapsFrom L p).card : ℝ) * ((startCupsFrom L p).card : ℝ) *
          ((endingCapsTo R q).card : ℝ) * ((endingCupsTo R q).card : ℝ)
        = (((startCapsFrom L p).card : ℝ) * ((endingCapsTo R q).card : ℝ)) *
          (((startCupsFrom L p).card : ℝ) * ((endingCupsTo R q).card : ℝ)) := by ring
      _ ≤ (((capsBetween X p q).card : ℝ) * (capCount X : ℝ) * (2 : ℝ) ^ s) *
          (((cupsBetween X p q).card : ℝ) * (cupCount X : ℝ) * (2 : ℝ) ^ s) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (((capsBetween X p q).card : ℝ) * ((cupsBetween X p q).card : ℝ)) *
          ((capCount X : ℝ) * (cupCount X : ℝ)) * ((2 : ℝ) ^ s * (2 : ℝ) ^ s) := by ring
      _ ≤ (Erdos838.numConvexSubsets X : ℝ) * ((capCount X : ℝ) * (cupCount X : ℝ)) *
          (2 : ℝ) ^ (2 * s) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show s + s = 2 * s by ring]
          gcongr
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hprod
  rw [Real.logb_mul (by positivity) hq2.ne',
      Real.logb_mul (by positivity) hq1.ne',
      Real.logb_mul hp1.ne' hp2.ne',
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul hF_pos.ne' (by positivity),
      Real.logb_mul hcap_pos.ne' hcup_pos.ne',
      Real.logb_rpow (by norm_num) (by norm_num)] at hlog
  linarith

end Chain838
end

section
open scoped BigOperators EuclideanGeometry
open Filter Asymptotics EuclideanGeometry

namespace Chain838

/- ### Basic count comparisons -/

theorem capCount_le_numConvexSubsets {P : Finset ℝ²} (hdx : IsDistinctX P) :
    capCount P ≤ Erdos838.numConvexSubsets P := by
  classical
  rw [numConvexSubsets_eq_card_filter]
  unfold capCount
  refine Finset.card_le_card fun S hS ↦ ?_
  obtain ⟨hSP, _, hcap⟩ := Finset.mem_filter.mp hS
  have hSP' : S ⊆ P := Finset.mem_powerset.mp hSP
  have hdxS : IsDistinctX S := fun a ha b hb ↦ hdx a (hSP' ha) b (hSP' hb)
  exact Finset.mem_filter.mpr ⟨hSP, cap_convexIndep hdxS hcap⟩

theorem cupCount_le_numConvexSubsets {P : Finset ℝ²} (hdx : IsDistinctX P) :
    cupCount P ≤ Erdos838.numConvexSubsets P := by
  classical
  rw [numConvexSubsets_eq_card_filter]
  unfold cupCount
  refine Finset.card_le_card fun S hS ↦ ?_
  obtain ⟨hSP, _, hcup⟩ := Finset.mem_filter.mp hS
  have hSP' : S ⊆ P := Finset.mem_powerset.mp hSP
  have hdxS : IsDistinctX S := fun a ha b hb ↦ hdx a (hSP' ha) b (hSP' hb)
  exact Finset.mem_filter.mpr ⟨hSP, cup_convexIndep hdxS hcup⟩

theorem numConvexSubsets_mono {Q P : Finset ℝ²} (hQP : Q ⊆ P) :
    Erdos838.numConvexSubsets Q ≤ Erdos838.numConvexSubsets P := by
  classical
  rw [numConvexSubsets_eq_card_filter, numConvexSubsets_eq_card_filter]
  refine Finset.card_le_card fun S hS ↦ ?_
  obtain ⟨hSQ, hci⟩ := Finset.mem_filter.mp hS
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hSQ).trans hQP), hci⟩

theorem numConvexSubsets_image_shearEquiv (t : ℝ) (P : Finset ℝ²) :
    Erdos838.numConvexSubsets (P.image (shearEquiv t)) = Erdos838.numConvexSubsets P := by
  classical
  rw [numConvexSubsets_eq_card_filter, numConvexSubsets_eq_card_filter]
  refine Finset.card_bij (fun S _ ↦ S.image (shearEquiv (-t))) ?_ ?_ ?_
  · intro S hS
    obtain ⟨hSP, hci⟩ := Finset.mem_filter.mp hS
    have hinv : ∀ p : ℝ², shearEquiv (-t) (shearEquiv t p) = p := fun p ↦ by
      apply pt_ext <;> simp [shearEquiv]
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_powerset.mp hSP hq)
      rwa [hinv x]
    · have hcoe : ((S.image (shearEquiv (-t)) : Finset ℝ²) : Set ℝ²) =
          shearEquiv (-t) '' (S : Set ℝ²) := by
        ext p; simp
      rw [hcoe]
      exact (shearEquiv_convexIndep (-t) (S : Set ℝ²)).mpr hci
  · intro S₁ _ S₂ _ hEq
    exact Finset.image_injective (shearEquiv (-t)).injective hEq
  · intro T hT
    obtain ⟨hTP, hci⟩ := Finset.mem_filter.mp hT
    have hinv : ∀ p : ℝ², shearEquiv (-t) (shearEquiv t p) = p := fun p ↦ by
      apply pt_ext <;> simp [shearEquiv]
    refine ⟨T.image (shearEquiv t), Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.mem_powerset.mp hTP)), ?_⟩, ?_⟩
    · have hcoe : ((T.image (shearEquiv t) : Finset ℝ²) : Set ℝ²) =
          shearEquiv t '' (T : Set ℝ²) := by ext p; simp
      rw [hcoe]
      exact (shearEquiv_convexIndep t (T : Set ℝ²)).mpr hci
    · ext p; simp only [Finset.mem_image]
      constructor
      · rintro ⟨q, ⟨x, hx, rfl⟩, rfl⟩; rwa [hinv x]
      · intro hp; exact ⟨shearEquiv t p, ⟨p, hp, rfl⟩, hinv p⟩

/- `capCount X' ≤ ∑_{p ∈ X'} (startCapsFrom L p).card` whenever `X' ⊆ L`. -/
private theorem capCount_le_sum_startCapsFrom {X' L : Finset ℝ²} (hXL : X' ⊆ L) :
    capCount X' ≤ ∑ p ∈ X', (startCapsFrom L p).card := by
  classical
  unfold capCount
  have hsub : X'.powerset.filter (fun S : Finset ℝ² ↦ S.Nonempty ∧ IsCap S) ⊆
      X'.biUnion (startCapsFrom L) := by
    intro S hS
    obtain ⟨hSX, hSne, hScap⟩ := Finset.mem_filter.mp hS
    obtain ⟨p, hpS, hp_min⟩ := Finset.exists_min_image S (fun z ↦ z 0) hSne
    refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_powerset.mp hSX hpS, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hSX).trans hXL),
      hScap, hpS, hp_min⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

private theorem cupCount_le_sum_startCupsFrom {X' L : Finset ℝ²} (hXL : X' ⊆ L) :
    cupCount X' ≤ ∑ p ∈ X', (startCupsFrom L p).card := by
  classical
  unfold cupCount
  have hsub : X'.powerset.filter (fun S : Finset ℝ² ↦ S.Nonempty ∧ IsCup S) ⊆
      X'.biUnion (startCupsFrom L) := by
    intro S hS
    obtain ⟨hSX, hSne, hScup⟩ := Finset.mem_filter.mp hS
    obtain ⟨p, hpS, hp_min⟩ := Finset.exists_min_image S (fun z ↦ z 0) hSne
    refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_powerset.mp hSX hpS, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hSX).trans hXL),
      hScup, hpS, hp_min⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

private theorem capCount_le_sum_endingCapsTo {X' R : Finset ℝ²} (hXR : X' ⊆ R) :
    capCount X' ≤ ∑ q ∈ X', (endingCapsTo R q).card := by
  classical
  unfold capCount
  have hsub : X'.powerset.filter (fun S : Finset ℝ² ↦ S.Nonempty ∧ IsCap S) ⊆
      X'.biUnion (endingCapsTo R) := by
    intro S hS
    obtain ⟨hSX, hSne, hScap⟩ := Finset.mem_filter.mp hS
    obtain ⟨q, hqS, hq_max⟩ := Finset.exists_max_image S (fun z ↦ z 0) hSne
    refine Finset.mem_biUnion.mpr ⟨q, Finset.mem_powerset.mp hSX hqS, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hSX).trans hXR),
      hScap, hqS, hq_max⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

private theorem cupCount_le_sum_endingCupsTo {X' R : Finset ℝ²} (hXR : X' ⊆ R) :
    cupCount X' ≤ ∑ q ∈ X', (endingCupsTo R q).card := by
  classical
  unfold cupCount
  have hsub : X'.powerset.filter (fun S : Finset ℝ² ↦ S.Nonempty ∧ IsCup S) ⊆
      X'.biUnion (endingCupsTo R) := by
    intro S hS
    obtain ⟨hSX, hSne, hScup⟩ := Finset.mem_filter.mp hS
    obtain ⟨q, hqS, hq_max⟩ := Finset.exists_max_image S (fun z ↦ z 0) hSne
    refine Finset.mem_biUnion.mpr ⟨q, Finset.mem_powerset.mp hSX hqS, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hSX).trans hXR),
      hScup, hqS, hq_max⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

/- ### Contraction step (paper `(2.5)`) -/

/- Helper: given a finite nonempty set `H` with `capFn`/`cupFn` positive and bounded by
`capCount X`/`cupCount X`, and `log₂(capFn p) + log₂(cupFn p) ≤ K` for all `p ∈ H`,
pigeonhole on `⌊log₂(cupFn p)⌋₊` produces a subset `X' ⊆ H` with
`|H| ≤ (1 + log₂(cupCount X)) * |X'|` and
`∑ log₂(capFn) ≤ ...`, giving `Z(X') ≤ K + 1 + 2 * log₂ |X'|`. -/
private theorem bucket_half {H X : Finset ℝ²} (hHne : H.Nonempty) (hHX : H ⊆ X)
    (capFn cupFn : ℝ² → ℕ)
    (hcap_pos : ∀ p ∈ H, 1 ≤ capFn p) (hcup_pos : ∀ p ∈ H, 1 ≤ cupFn p)
    (hcup_le : ∀ p ∈ H, cupFn p ≤ cupCount X)
    {K : ℝ} (hsum_le : ∀ p ∈ H, Real.logb 2 (capFn p : ℝ) + Real.logb 2 (cupFn p : ℝ) ≤ K)
    (hcap_bd : ∀ X' : Finset ℝ², X' ⊆ H → capCount X' ≤ ∑ p ∈ X', capFn p)
    (hcup_bd : ∀ X' : Finset ℝ², X' ⊆ H → cupCount X' ≤ ∑ p ∈ X', cupFn p) :
    ∃ X' : Finset ℝ², X' ⊆ H ∧ X'.Nonempty ∧
      (H.card : ℝ) ≤ (1 + Real.logb 2 (cupCount X : ℝ)) * (X'.card : ℝ) ∧
      Real.logb 2 (capCount X' : ℝ) + Real.logb 2 (cupCount X' : ℝ) ≤
        K + 1 + 2 * Real.logb 2 (X'.card : ℝ) := by
  classical
  let B := Real.logb 2 (cupCount X : ℝ)
  have hB_nn : 0 ≤ B := by
    have h1 : 1 ≤ cupCount X :=
      (hcup_pos hHne.choose hHne.choose_spec).trans (hcup_le hHne.choose hHne.choose_spec)
    exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h1)
  let bkt (p : ℝ²) : ℕ := ⌊Real.logb 2 (cupFn p : ℝ)⌋₊
  let bkts := H.image bkt
  obtain ⟨j, _, hj_max⟩ := Finset.exists_max_image bkts
    (fun j' ↦ (H.filter fun p ↦ bkt p = j').card) (hHne.image bkt)
  let X' := H.filter fun p ↦ bkt p = j
  have hX'_sub : X' ⊆ H := Finset.filter_subset _ _
  have hsum_card : H.card = ∑ j' ∈ bkts, (H.filter fun p ↦ bkt p = j').card :=
    Finset.card_eq_sum_card_fiberwise fun p hp ↦ Finset.mem_image_of_mem bkt hp
  have hbkts_le : bkts.card ≤ ⌊B⌋₊ + 1 := by
    have hsub : bkts ⊆ Finset.range (⌊B⌋₊ + 1) := by
      intro j' hj'
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj'
      rw [Finset.mem_range]
      have hlog_le : Real.logb 2 (cupFn p : ℝ) ≤ B :=
        Real.logb_le_logb_of_le (by norm_num)
          (Nat.cast_pos.mpr (hcup_pos p hp)) (Nat.cast_le.mpr (hcup_le p hp))
      have hfl_lt := Nat.floor_mono hlog_le
      exact Nat.lt_succ_of_le hfl_lt
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
  have hH_le : (H.card : ℝ) ≤ (1 + B) * (X'.card : ℝ) := by
    have hnat : H.card ≤ bkts.card * X'.card := by
      rw [hsum_card]
      calc ∑ j' ∈ bkts, (H.filter fun p ↦ bkt p = j').card
          ≤ ∑ _j' ∈ bkts, X'.card := Finset.sum_le_sum fun j' hj' ↦ hj_max j' hj'
        _ = bkts.card * X'.card := by rw [Finset.sum_const, smul_eq_mul]
    have hfl : (⌊B⌋₊ : ℝ) + 1 ≤ 1 + B := by linarith [Nat.floor_le hB_nn]
    calc (H.card : ℝ) ≤ (bkts.card : ℝ) * (X'.card : ℝ) := by exact_mod_cast hnat
      _ ≤ ((⌊B⌋₊ + 1 : ℕ) : ℝ) * (X'.card : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hbkts_le) (Nat.cast_nonneg _)
      _ ≤ (1 + B) * (X'.card : ℝ) := by
          push_cast; exact mul_le_mul_of_nonneg_right hfl (Nat.cast_nonneg _)
  have hX'_ne : X'.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty] at he
    have : (H.card : ℝ) ≤ 0 := by simpa [he] using hH_le
    have : 0 < H.card := hHne.card_pos
    linarith [Nat.cast_pos (α := ℝ).mpr this]
  have hcap_le : (capCount X' : ℝ) ≤ (X'.card : ℝ) * (2 : ℝ) ^ (K - (j : ℝ)) := by
    calc (capCount X' : ℝ)
        ≤ ∑ p ∈ X', (capFn p : ℝ) := by exact_mod_cast hcap_bd X' hX'_sub
      _ ≤ ∑ _p ∈ X', (2 : ℝ) ^ (K - (j : ℝ)) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hpH : p ∈ H := hX'_sub hp
          have hj_eq : ⌊Real.logb 2 (cupFn p : ℝ)⌋₊ = j := (Finset.mem_filter.mp hp).2
          have hj_le : (j : ℝ) ≤ Real.logb 2 (cupFn p : ℝ) := by
            rw [← hj_eq]
            exact Nat.floor_le (Real.logb_nonneg (by norm_num) (by exact_mod_cast hcup_pos p hpH))
          have hlog_cap : Real.logb 2 (capFn p : ℝ) ≤ K - (j : ℝ) := by linarith [hsum_le p hpH]
          have hpos : (0 : ℝ) < (capFn p : ℝ) := Nat.cast_pos.mpr (hcap_pos p hpH)
          calc (capFn p : ℝ) = (2 : ℝ) ^ (Real.logb 2 (capFn p : ℝ)) :=
                (Real.rpow_logb (by norm_num) (by norm_num) hpos).symm
            _ ≤ (2 : ℝ) ^ (K - (j : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_cap
      _ = (X'.card : ℝ) * (2 : ℝ) ^ (K - (j : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcup_le_r : (cupCount X' : ℝ) ≤ (X'.card : ℝ) * (2 : ℝ) ^ ((j : ℝ) + 1) := by
    calc (cupCount X' : ℝ)
        ≤ ∑ p ∈ X', (cupFn p : ℝ) := by exact_mod_cast hcup_bd X' hX'_sub
      _ ≤ ∑ _p ∈ X', (2 : ℝ) ^ ((j : ℝ) + 1) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hpH : p ∈ H := hX'_sub hp
          have hj_eq : ⌊Real.logb 2 (cupFn p : ℝ)⌋₊ = j := (Finset.mem_filter.mp hp).2
          have hlog_cup : Real.logb 2 (cupFn p : ℝ) ≤ (j : ℝ) + 1 := by
            have := Nat.lt_floor_add_one (Real.logb 2 (cupFn p : ℝ))
            rw [hj_eq] at this; exact this.le
          have hpos : (0 : ℝ) < (cupFn p : ℝ) := Nat.cast_pos.mpr (hcup_pos p hpH)
          calc (cupFn p : ℝ) = (2 : ℝ) ^ (Real.logb 2 (cupFn p : ℝ)) :=
                (Real.rpow_logb (by norm_num) (by norm_num) hpos).symm
            _ ≤ (2 : ℝ) ^ ((j : ℝ) + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_cup
      _ = (X'.card : ℝ) * (2 : ℝ) ^ ((j : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hc_pos : (0 : ℝ) < (capCount X' : ℝ) := Nat.cast_pos.mpr (one_le_capCount hX'_ne)
  have hu_pos : (0 : ℝ) < (cupCount X' : ℝ) := Nat.cast_pos.mpr (one_le_cupCount hX'_ne)
  have hx_pos : (0 : ℝ) < (X'.card : ℝ) := Nat.cast_pos.mpr hX'_ne.card_pos
  have hl1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hc_pos hcap_le
  have hl2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hu_pos hcup_le_r
  rw [Real.logb_mul hx_pos.ne' (by positivity), Real.logb_rpow (by norm_num) (by norm_num)] at hl1 hl2
  refine ⟨X', hX'_sub, hX'_ne, hH_le, by linarith⟩

/- Contraction step (paper `(2.5)`). -/
set_option maxHeartbeats 2400000 in
theorem contraction_step {X : Finset ℝ²} (hdx : IsDistinctX X) (hnt : NonTrilinear (X : Set ℝ²))
    (hXne : X.Nonempty) {s : ℝ} (hs : 1 ≤ s)
    (hT_ge2 : (2 : ℝ) * (2 + (Real.logb 2 (capCount X : ℝ) + Real.logb 2 (cupCount X : ℝ))) ^
      ((Real.logb 2 (capCount X : ℝ) + Real.logb 2 (cupCount X : ℝ)) / s) ≤ (X.card : ℝ)) :
    let A := Real.logb 2 (capCount X : ℝ)
    let B := Real.logb 2 (cupCount X : ℝ)
    let Z := A + B
    ∃ X' : Finset ℝ², X' ⊆ X ∧ X'.Nonempty ∧
      Real.logb 2 (capCount X' : ℝ) + Real.logb 2 (cupCount X' : ℝ) ≤
        (Real.logb 2 (Erdos838.numConvexSubsets X : ℝ) + Z) / 2 + s + 1 + 2 * Real.logb 2 (X.card : ℝ) ∧
      Real.logb 2 (X.card : ℝ) - Real.logb 2 (X'.card : ℝ) ≤
        (Z / s) * Real.logb 2 (2 + Z) + Real.logb 2 (3 * (1 + B)) := by
  classical
  intro A B Z
  obtain ⟨T, hTX, hT_card, hT_gap⟩ := exists_path_class hdx hnt hs
  have hA_nn : 0 ≤ A := Real.logb_nonneg (by norm_num) (by exact_mod_cast one_le_capCount hXne)
  have hB_nn : 0 ≤ B := Real.logb_nonneg (by norm_num) (by exact_mod_cast one_le_cupCount hXne)
  have hZ_nn : 0 ≤ Z := add_nonneg hA_nn hB_nn
  have hden_pos : 0 < (2 + Z) ^ (Z / s) := Real.rpow_pos_of_pos (by linarith) _
  have hT_ge_two : 2 ≤ T.card := by
    have : (2 : ℝ) ≤ (T.card : ℝ) := by
      have h1 := hT_ge2.trans hT_card
      exact (le_of_mul_le_mul_right (by linarith : (2 : ℝ) * (2 + Z) ^ (Z / s) ≤ (T.card : ℝ) * (2 + Z) ^ (Z / s)) hden_pos)
    exact_mod_cast this
  -- Split T into left and right halves by x-coordinate.
  let xs := T.image (fun p : ℝ² ↦ p 0)
  have hxs_card : xs.card = T.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hEq
    exact hdx a (hTX (Finset.mem_coe.mp ha)) b (hTX (Finset.mem_coe.mp hb)) hEq
  let e := xs.orderEmbOfFin hxs_card
  let mid := T.card / 2
  have hmid_lt : mid < T.card := by omega
  let piv := e ⟨mid, hmid_lt⟩
  let L := T.filter fun p ↦ p 0 < piv
  let R := T.filter fun p ↦ piv ≤ p 0
  have hLT : L ⊆ T := Finset.filter_subset _ _
  have hRT : R ⊆ T := Finset.filter_subset _ _
  have hLX : L ⊆ X := hLT.trans hTX
  have hRX : R ⊆ X := hRT.trans hTX
  have hsep : ∀ u ∈ L, ∀ v ∈ R, u 0 < v 0 := fun u hu v hv ↦
    lt_of_lt_of_le (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
  have hL_card : L.card = mid := by
    have hbij : L.card = (Finset.univ.filter fun i : Fin T.card ↦ i.val < mid).card := by
      refine Finset.card_bij (fun p hp ↦ (show ∃ i : Fin T.card, e i = p 0 from by
        have : p 0 ∈ Set.range e := by
          rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem _ (hLT hp)
        exact this).choose) ?_ ?_ ?_
      · intro p hp
        have hspec := (show ∃ i : Fin T.card, e i = p 0 from by
          have : p 0 ∈ Set.range e := by
            rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem _ (hLT hp)
          exact this).choose_spec
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hlt_piv : e (show ∃ i : Fin T.card, e i = p 0 from by
          have : p 0 ∈ Set.range e := by
            rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem _ (hLT hp)
          exact this).choose < e ⟨mid, hmid_lt⟩ := by rw [hspec]; exact (Finset.mem_filter.mp hp).2
        exact e.lt_iff_lt.mp hlt_piv
      · intro p1 h1 p2 h2 hEq
        have hs1 := (show ∃ i : Fin T.card, e i = p1 0 from by
          have : p1 0 ∈ Set.range e := by
            rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem _ (hLT h1)
          exact this).choose_spec
        have hs2 := (show ∃ i : Fin T.card, e i = p2 0 from by
          have : p2 0 ∈ Set.range e := by
            rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem _ (hLT h2)
          exact this).choose_spec
        have : p1 0 = p2 0 := by rw [← hs1, ← hs2, hEq]
        exact hdx p1 (hLX h1) p2 (hLX h2) this
      · intro i hi
        have hmem : e i ∈ xs := Finset.orderEmbOfFin_mem xs hxs_card i
        obtain ⟨p, hpT, hp0⟩ := Finset.mem_image.mp hmem
        have hpL : p ∈ L := Finset.mem_filter.mpr ⟨hpT, by
          rw [hp0]; exact e.strictMono (show i < ⟨mid, hmid_lt⟩ from (Finset.mem_filter.mp hi).2)⟩
        refine ⟨p, hpL, e.injective ?_⟩
        have hs := (show ∃ j : Fin T.card, e j = p 0 from by
          have : p 0 ∈ Set.range e := by
            rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem _ hpT
          exact this).choose_spec
        rw [hs, hp0]
    rw [hbij]
    have hcard_lt : (Finset.univ.filter fun i : Fin T.card ↦ i.val < mid).card = mid := by
      calc (Finset.univ.filter fun i : Fin T.card ↦ i.val < mid).card
          = (Finset.range mid).card := by
            refine Finset.card_bij (fun i _ ↦ i.val)
              (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
              (fun _ _ _ _ h ↦ Fin.ext h)
              (fun k hk ↦ ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
        _ = mid := Finset.card_range mid
    exact hcard_lt
  have hR_card : R.card = T.card - mid := by
    have hpart := Finset.card_filter_add_card_filter_not (s := T) (p := fun p ↦ p 0 < piv)
    have heq : R = T.filter (fun p ↦ ¬ p 0 < piv) := by
      ext p; simp only [R, Finset.mem_filter, not_lt]
    change L.card + (T.filter (fun p ↦ ¬ p 0 < piv)).card = T.card at hpart
    rw [heq]; omega
  have hL_ge : T.card ≤ 3 * L.card := by omega
  have hR_ge : T.card ≤ 3 * R.card := by omega
  have hLne : L.Nonempty := Finset.card_pos.mp (by omega)
  have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
  -- Define left/right sums and apply splice_bound to their maximizers.
  let sumL (p : ℝ²) : ℝ :=
    Real.logb 2 ((startCapsFrom L p).card : ℝ) + Real.logb 2 ((startCupsFrom L p).card : ℝ)
  let sumR (q : ℝ²) : ℝ :=
    Real.logb 2 ((endingCapsTo R q).card : ℝ) + Real.logb 2 ((endingCupsTo R q).card : ℝ)
  obtain ⟨pmax, hpmax, hp_ge⟩ := Finset.exists_max_image L sumL hLne
  obtain ⟨qmax, hqmax, hq_ge⟩ := Finset.exists_max_image R sumR hRne
  have hsplice := splice_bound hLX hRX hsep hdx hnt hpmax hqmax
    (fun e he f hf ↦ let h := hT_gap e (hLT he) f (hRT hf) (hsep e he f hf); ⟨h.2.1, h.2.2.2⟩)
  set K := (Real.logb 2 (Erdos838.numConvexSubsets X : ℝ) + Z) / 2 + s
  have hhalf_choice : (∀ p ∈ L, sumL p ≤ K) ∨ (∀ q ∈ R, sumR q ≤ K) := by
    by_cases hle : sumL pmax ≤ K
    · exact Or.inl fun p hp ↦ (hp_ge p hp).trans hle
    · exact Or.inr fun q hq ↦ (hq_ge q hq).trans (by dsimp only [sumL, sumR, K, Z, A, B] at hsplice hle ⊢; linarith)
  have hcup_sub_le : ∀ {Y : Finset ℝ²}, Y ⊆ X → ∀ (f : ℝ² → Finset (Finset ℝ²)),
      (∀ p ∈ Y, ∀ S ∈ f p, S ⊆ Y ∧ S.Nonempty ∧ IsCup S) →
      ∀ p ∈ Y, (f p).card ≤ cupCount X := by
    intro Y hYX f hf p hp
    unfold cupCount
    refine Finset.card_le_card fun S hS ↦ ?_
    obtain ⟨hSY, hSne, hScup⟩ := hf p hp S hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hSY.trans hYX), hSne, hScup⟩
  have hcap_sub_le : ∀ {Y : Finset ℝ²}, Y ⊆ X → ∀ (f : ℝ² → Finset (Finset ℝ²)),
      (∀ p ∈ Y, ∀ S ∈ f p, S ⊆ Y ∧ S.Nonempty ∧ IsCap S) →
      ∀ p ∈ Y, (f p).card ≤ capCount X := by
    intro Y hYX f hf p hp
    unfold capCount
    refine Finset.card_le_card fun S hS ↦ ?_
    obtain ⟨hSY, hSne, hScap⟩ := hf p hp S hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hSY.trans hYX), hSne, hScap⟩
  have finish : ∀ {H : Finset ℝ²} (hHX : H ⊆ X) (hH_ge : T.card ≤ 3 * H.card)
      (X' : Finset ℝ²) (hX'H : X' ⊆ H) (hX'ne : X'.Nonempty)
      (hH_le : (H.card : ℝ) ≤ (1 + B) * (X'.card : ℝ))
      (hZ' : Real.logb 2 (capCount X' : ℝ) + Real.logb 2 (cupCount X' : ℝ) ≤
        K + 1 + 2 * Real.logb 2 (X'.card : ℝ)),
      ∃ X'' : Finset ℝ², X'' ⊆ X ∧ X''.Nonempty ∧
        Real.logb 2 (capCount X'' : ℝ) + Real.logb 2 (cupCount X'' : ℝ) ≤
          K + 1 + 2 * Real.logb 2 (X.card : ℝ) ∧
        Real.logb 2 (X.card : ℝ) - Real.logb 2 (X''.card : ℝ) ≤
          (Z / s) * Real.logb 2 (2 + Z) + Real.logb 2 (3 * (1 + B)) := by
    intro H hHX hH_ge X' hX'H hX'ne hH_le hZ'
    have hX'X : X' ⊆ X := hX'H.trans hHX
    have hcard_le : Real.logb 2 (X'.card : ℝ) ≤ Real.logb 2 (X.card : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr hX'ne.card_pos)
        (Nat.cast_le.mpr (Finset.card_le_card hX'X))
    have hX_mul : (X.card : ℝ) ≤ (X'.card : ℝ) * ((2 + Z) ^ (Z / s) * (3 * (1 + B))) := by
      have hT3 : (T.card : ℝ) ≤ 3 * (H.card : ℝ) := by exact_mod_cast hH_ge
      calc (X.card : ℝ) ≤ (T.card : ℝ) * (2 + Z) ^ (Z / s) := hT_card
        _ ≤ (3 * (H.card : ℝ)) * (2 + Z) ^ (Z / s) :=
            mul_le_mul_of_nonneg_right hT3 hden_pos.le
        _ ≤ (3 * ((1 + B) * (X'.card : ℝ))) * (2 + Z) ^ (Z / s) :=
            mul_le_mul_of_nonneg_right (by linarith) hden_pos.le
        _ = (X'.card : ℝ) * ((2 + Z) ^ (Z / s) * (3 * (1 + B))) := by ring
    have hposX : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr hXne.card_pos
    have hposX' : (0 : ℝ) < (X'.card : ℝ) := Nat.cast_pos.mpr hX'ne.card_pos
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hposX hX_mul
    rw [Real.logb_mul hposX'.ne' (by positivity),
        Real.logb_mul hden_pos.ne' (by positivity),
        Real.logb_rpow_eq_mul_logb_of_pos (by linarith)] at hlog
    exact ⟨X', hX'X, hX'ne, by linarith, by linarith⟩
  rcases hhalf_choice with hL_ok | hR_ok
  · obtain ⟨X', hX'L, hX'ne, hL_le, hZ'⟩ := bucket_half hLne hLX
      (fun p ↦ (startCapsFrom L p).card) (fun p ↦ (startCupsFrom L p).card)
      (fun p hp ↦ one_le_startCapsFrom_card hp)
      (fun p hp ↦ one_le_startCupsFrom_card hp)
      (hcup_sub_le hLX (startCupsFrom L) fun p _ S hS ↦ by
        obtain ⟨hSL, hScup, hpS, _⟩ := Finset.mem_filter.mp hS
        exact ⟨Finset.mem_powerset.mp hSL, ⟨p, hpS⟩, hScup⟩)
      hL_ok
      (fun X' hX' ↦ capCount_le_sum_startCapsFrom hX')
      (fun X' hX' ↦ cupCount_le_sum_startCupsFrom hX')
    exact finish hLX hL_ge X' hX'L hX'ne hL_le hZ'
  · obtain ⟨X', hX'R, hX'ne, hR_le, hZ'⟩ := bucket_half hRne hRX
      (fun q ↦ (endingCapsTo R q).card) (fun q ↦ (endingCupsTo R q).card)
      (fun q hq ↦ one_le_endingCapsTo_card hq)
      (fun q hq ↦ one_le_endingCupsTo_card hq)
      (hcup_sub_le hRX (endingCupsTo R) fun q _ S hS ↦ by
        obtain ⟨hSR, hScup, hqS, _⟩ := Finset.mem_filter.mp hS
        exact ⟨Finset.mem_powerset.mp hSR, ⟨q, hqS⟩, hScup⟩)
      hR_ok
      (fun X' hX' ↦ capCount_le_sum_endingCapsTo hX')
      (fun X' hX' ↦ cupCount_le_sum_endingCupsTo hX')
    exact finish hRX hR_ge X' hX'R hX'ne hR_le hZ'

/- ### Iteration `(2.1)` and transfer to `f` `(2.2)` -/

set_option maxHeartbeats 2400000 in
private theorem splice_fuel_helper {M L F : ℝ} (hM : 1 ≤ M)
    (hL_ge_256 : 256 ≤ L) (hsqrt_L_ge : 4000 * M ≤ Real.sqrt L)
    (hsqrt_logL_ge2 : 2 ≤ Real.sqrt (Real.logb 2 L))
    (hlogL_pos : 0 < Real.logb 2 L) (hF_nn : 0 ≤ F) :
    let T0 := L * Real.sqrt L * Real.sqrt (Real.logb 2 L)
    let Z0 := 2 * M * L ^ 2
    let k : ℕ := ⌈10 * Real.logb 2 L⌉₊
    Z0 - F ≤ (4 / 3 : ℝ) ^ k * T0 := by
  intro T0 Z0 k
  have hL_pos : 0 < L := by linarith only [hL_ge_256]
  have hT0_pos : 0 < T0 := by dsimp only [T0]; positivity
  have h1 : Z0 / T0 ≤ L := by
    rw [div_le_iff₀ hT0_pos]
    dsimp only [Z0, T0]
    have h2M : 2 * M ≤ Real.sqrt L * Real.sqrt (Real.logb 2 L) := by
      have hm := mul_le_mul hsqrt_L_ge hsqrt_logL_ge2 (by norm_num) (Real.sqrt_nonneg L)
      linarith only [hm, hM]
    have hmul : 2 * M * L ^ 2 ≤ (Real.sqrt L * Real.sqrt (Real.logb 2 L)) * L ^ 2 :=
      mul_le_mul_of_nonneg_right h2M (sq_nonneg L)
    linarith only [hmul]
  have h2 : L ≤ (4 / 3 : ℝ) ^ k := by
    have h43 : (1 / 4 : ℝ) ≤ Real.logb 2 (4 / 3 : ℝ) := by
      have : (2 : ℝ) ≤ (4 / 3 : ℝ) ^ (4 : ℕ) := by norm_num
      have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) this
      rw [Real.logb_self_eq_one (by norm_num), Real.logb_pow] at hl
      push_cast at hl; linarith only [hl]
    have hlog : Real.logb 2 L ≤ (k : ℝ) * Real.logb 2 (4 / 3 : ℝ) := by
      have hk_ge : 10 * Real.logb 2 L ≤ (k : ℝ) := Nat.le_ceil _
      have hm := mul_le_mul_of_nonneg_right h43 (Nat.cast_nonneg k)
      have hcomm : Real.logb 2 (4 / 3 : ℝ) * (k : ℝ) = (k : ℝ) * Real.logb 2 (4 / 3 : ℝ) := mul_comm _ _
      linarith only [hm, hcomm, hk_ge, hlogL_pos]
    calc L = (2 : ℝ) ^ (Real.logb 2 L) := (Real.rpow_logb (by norm_num) (by norm_num) hL_pos).symm
      _ ≤ (2 : ℝ) ^ ((k : ℝ) * Real.logb 2 (4 / 3 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
      _ = (4 / 3 : ℝ) ^ k := by
          rw [mul_comm, Real.rpow_mul (by norm_num),
              Real.rpow_logb (by norm_num) (by norm_num) (by norm_num),
              Real.rpow_natCast]
  have hZ0_le := (div_le_iff₀ hT0_pos).mp (h1.trans h2)
  linarith only [hZ0_le, hF_nn]

set_option maxHeartbeats 2400000 in
private theorem splice_bud_helper {M L : ℝ} (hM : 1 ≤ M)
    (hL_ge_256 : 256 ≤ L) (hlogL_ge8 : 8 ≤ Real.logb 2 L)
    (hlog_le6 : Real.logb 2 L ≤ 6 * Real.sqrt (Real.sqrt L))
    (hfourth_L_ge : 4000 * M ≤ Real.sqrt (Real.sqrt L))
    (hlogL_le_sqrtL : Real.logb 2 L ≤ Real.sqrt L) :
    let T0 := L * Real.sqrt L * Real.sqrt (Real.logb 2 L)
    let Z0 := 2 * M * L ^ 2
    let k : ℕ := ⌈10 * Real.logb 2 L⌉₊
    128 * Z0 * Real.logb 2 L * (4 / T0) + 5 * (k : ℝ) * Real.logb 2 L ≤
      1400 * M * Real.sqrt (L * Real.logb 2 L) := by
  intro T0 Z0 k
  have hL_pos : 0 < L := by linarith only [hL_ge_256]
  have hlogL_pos : 0 < Real.logb 2 L := by linarith only [hlogL_ge8]
  have h1 : 128 * Z0 * Real.logb 2 L * (4 / T0) =
      1024 * M * Real.sqrt (L * Real.logb 2 L) := by
    rw [Real.sqrt_mul hL_pos.le]; dsimp only [Z0, T0]
    have hsqL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
    have hsqlog : Real.sqrt (Real.logb 2 L) * Real.sqrt (Real.logb 2 L) = Real.logb 2 L :=
      Real.mul_self_sqrt hlogL_pos.le
    field_simp [hL_pos.ne', (Real.sqrt_pos.mpr hL_pos).ne',
      (Real.sqrt_pos.mpr hlogL_pos).ne']
    nlinarith only [hsqL, hsqlog]
  have hk_le : (k : ℝ) ≤ 10 * Real.logb 2 L + 1 :=
    (Nat.ceil_lt_add_one (by linarith only [hlogL_pos])).le
  have hlog3 : (Real.logb 2 L) ^ 3 ≤ L := by
    have hsq4 := Real.mul_self_sqrt (Real.sqrt_nonneg L)
    have hsqL := Real.mul_self_sqrt hL_pos.le
    have hm1 := mul_le_mul hlog_le6 hlog_le6 hlogL_pos.le (by positivity)
    have h36 : (Real.logb 2 L) ^ 2 ≤ 36 * Real.sqrt L := by nlinarith only [hm1, hsq4]
    have h3 : (Real.logb 2 L) ^ 3 ≤ 36 * Real.sqrt L * (6 * Real.sqrt (Real.sqrt L)) := by
      have hm := mul_le_mul h36 hlog_le6 hlogL_pos.le (by positivity)
      linarith only [hm]
    have h216 : 216 ≤ Real.sqrt (Real.sqrt L) := by linarith only [hfourth_L_ge, hM]
    have h216s : 216 * Real.sqrt (Real.sqrt L) ≤ Real.sqrt L := by
      have hm := mul_le_mul_of_nonneg_right h216 (Real.sqrt_nonneg (Real.sqrt L))
      linarith only [hm, hsq4]
    have h216L : 36 * Real.sqrt L * (6 * Real.sqrt (Real.sqrt L)) ≤ L := by
      have hm := mul_le_mul_of_nonneg_left h216s (Real.sqrt_nonneg L)
      linarith only [hm, hsqL]
    linarith only [h3, h216L]
  have hsq_le : (Real.logb 2 L) ^ 2 ≤ Real.sqrt (L * Real.logb 2 L) := by
    have hm := mul_le_mul_of_nonneg_right hlog3 hlogL_pos.le
    exact (Real.le_sqrt (sq_nonneg _) (mul_nonneg hL_pos.le hlogL_pos.le)).mpr (by linarith only [hm])
  have h1s : Real.logb 2 L ≤ Real.sqrt (L * Real.logb 2 L) :=
    (show Real.logb 2 L ≤ (Real.logb 2 L) ^ 2 by nlinarith only [hlogL_ge8]).trans hsq_le
  have hk_mul : 5 * (k : ℝ) * Real.logb 2 L ≤ 50 * (Real.logb 2 L) ^ 2 + 5 * Real.logb 2 L := by
    have hm := mul_le_mul_of_nonneg_right hk_le hlogL_pos.le
    linarith only [hm]
  have hM_nn := mul_le_mul_of_nonneg_right hM (Real.sqrt_nonneg (L * Real.logb 2 L))
  rw [h1]; linarith only [hk_mul, hsq_le, h1s, hM_nn, Real.sqrt_nonneg (L * Real.logb 2 L)]

set_option maxHeartbeats 2400000 in
private theorem splice_bud_init_helper {M L Z F : ℝ} (hM : 1 ≤ M)
    (hL_ge_256 : 256 ≤ L) (hlogL_ge8 : 8 ≤ Real.logb 2 L)
    (hlog_le6 : Real.logb 2 L ≤ 6 * Real.sqrt (Real.sqrt L))
    (hfourth_L_ge : 4000 * M ≤ Real.sqrt (Real.sqrt L))
    (hlogL_le_sqrtL : Real.logb 2 L ≤ Real.sqrt L) :
    let T0 := L * Real.sqrt L * Real.sqrt (Real.logb 2 L)
    let Z0 := 2 * M * L ^ 2
    let k : ℕ := ⌈10 * Real.logb 2 L⌉₊
    128 * Z0 * Real.logb 2 L * (if Z - F ≤ T0 then 0 else 4 / T0 - 4 / (Z - F) + 1 / (4 * T0)) +
      5 * (k : ℝ) * Real.logb 2 L ≤ 1400 * M * Real.sqrt (L * Real.logb 2 L) ∧
    1400 * M * Real.sqrt (L * Real.logb 2 L) ≤ L / 2 := by
  intro T0 Z0 k
  have hL_pos : 0 < L := by linarith only [hL_ge_256]
  have hlogL_pos : 0 < Real.logb 2 L := by linarith only [hlogL_ge8]
  have hT0_pos : 0 < T0 := by dsimp only [T0]; positivity
  have h1 : (if Z - F ≤ T0 then 0 else 4 / T0 - 4 / (Z - F) + 1 / (4 * T0)) ≤ 5 / T0 := by
    split_ifs with h
    · exact div_nonneg (by norm_num) hT0_pos.le
    · have hd_pos : 0 < Z - F := by linarith only [h, hT0_pos]
      have hpos4 : 0 < 4 / (Z - F) := by positivity
      have hsum : 4 / T0 + 1 / (4 * T0) ≤ 5 / T0 := by
        rw [show 4 / T0 + 1 / (4 * T0) = 17 / (4 * T0) by field_simp [hT0_pos.ne']; ring,
            div_le_div_iff₀ (by positivity) hT0_pos]
        linarith only [hT0_pos]
      linarith only [hpos4, hsum]
  have hcoeff : 0 ≤ 128 * Z0 * Real.logb 2 L :=
    mul_nonneg (mul_nonneg (by norm_num) (by dsimp only [Z0]; positivity)) hlogL_pos.le
  have hmul : 128 * Z0 * Real.logb 2 L * (5 / T0) = 1280 * M * Real.sqrt (L * Real.logb 2 L) := by
    rw [Real.sqrt_mul hL_pos.le]; dsimp only [Z0, T0]
    have hsqL := Real.mul_self_sqrt hL_pos.le
    have hsqlog := Real.mul_self_sqrt hlogL_pos.le
    field_simp [hL_pos.ne', (Real.sqrt_pos.mpr hL_pos).ne', (Real.sqrt_pos.mpr hlogL_pos).ne']
    nlinarith only [hsqL, hsqlog]
  have h2 : 5 * (k : ℝ) * Real.logb 2 L ≤ 100 * Real.sqrt (L * Real.logb 2 L) := by
    have hk_le : (k : ℝ) ≤ 10 * Real.logb 2 L + 1 := (Nat.ceil_lt_add_one (by linarith only [hlogL_pos])).le
    have hlog3 : (Real.logb 2 L) ^ 3 ≤ L := by
      have hsq4 := Real.mul_self_sqrt (Real.sqrt_nonneg L)
      have hsqL := Real.mul_self_sqrt hL_pos.le
      have hm1 := mul_le_mul hlog_le6 hlog_le6 hlogL_pos.le (by positivity)
      have h36 : (Real.logb 2 L) ^ 2 ≤ 36 * Real.sqrt L := by nlinarith only [hm1, hsq4]
      have h3 : (Real.logb 2 L) ^ 3 ≤ 36 * Real.sqrt L * (6 * Real.sqrt (Real.sqrt L)) := by
        have hm := mul_le_mul h36 hlog_le6 hlogL_pos.le (by positivity)
        linarith only [hm]
      have h216 : 216 ≤ Real.sqrt (Real.sqrt L) := by linarith only [hfourth_L_ge, hM]
      have h216s : 216 * Real.sqrt (Real.sqrt L) ≤ Real.sqrt L := by
        have hm := mul_le_mul_of_nonneg_right h216 (Real.sqrt_nonneg (Real.sqrt L))
        linarith only [hm, hsq4]
      have h216L : 36 * Real.sqrt L * (6 * Real.sqrt (Real.sqrt L)) ≤ L := by
        have hm := mul_le_mul_of_nonneg_left h216s (Real.sqrt_nonneg L)
        linarith only [hm, hsqL]
      linarith only [h3, h216L]
    have hsq_le : (Real.logb 2 L) ^ 2 ≤ Real.sqrt (L * Real.logb 2 L) := by
      have hm := mul_le_mul_of_nonneg_right hlog3 hlogL_pos.le
      exact (Real.le_sqrt (sq_nonneg _) (mul_nonneg hL_pos.le hlogL_pos.le)).mpr (by linarith only [hm])
    have h1s : Real.logb 2 L ≤ Real.sqrt (L * Real.logb 2 L) :=
      (show Real.logb 2 L ≤ (Real.logb 2 L) ^ 2 by nlinarith only [hlogL_ge8]).trans hsq_le
    have hk_mul : 5 * (k : ℝ) * Real.logb 2 L ≤ 50 * (Real.logb 2 L) ^ 2 + 5 * Real.logb 2 L := by
      have hm := mul_le_mul_of_nonneg_right hk_le hlogL_pos.le
      linarith only [hm]
    linarith only [hk_mul, hsq_le, h1s, Real.sqrt_nonneg (L * Real.logb 2 L)]
  have h1400 : 1280 * M * Real.sqrt (L * Real.logb 2 L) + 100 * Real.sqrt (L * Real.logb 2 L) ≤
      1400 * M * Real.sqrt (L * Real.logb 2 L) := by
    have hm := mul_le_mul_of_nonneg_right hM (Real.sqrt_nonneg (L * Real.logb 2 L))
    linarith only [hm, Real.sqrt_nonneg (L * Real.logb 2 L)]
  have hhalf : 1400 * M * Real.sqrt (L * Real.logb 2 L) ≤ L / 2 := by
    have hsq_r : Real.sqrt (L * Real.logb 2 L) ≤ Real.sqrt (L * Real.sqrt L) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlogL_le_sqrtL hL_pos.le)
    have h2800 : 2800 * M * Real.sqrt (L * Real.sqrt L) ≤ L := by
      have hsq_eq : (2800 * M * Real.sqrt (L * Real.sqrt L)) ^ 2 = (2800 * M) ^ 2 * (L * Real.sqrt L) := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hL_pos.le (Real.sqrt_nonneg L))]
      have hM2 : (2800 * M) ^ 2 ≤ Real.sqrt L := by
        have h1' : 2800 * M ≤ Real.sqrt (Real.sqrt L) := by linarith only [hfourth_L_ge, hM]
        have hm := mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ 2800 * M) h1'
        linarith only [hm, Real.mul_self_sqrt (Real.sqrt_nonneg L)]
      have hL2 : (2800 * M) ^ 2 * (L * Real.sqrt L) ≤ L ^ 2 := by
        have hm := mul_le_mul_of_nonneg_right hM2 (mul_nonneg hL_pos.le (Real.sqrt_nonneg L))
        have hsqL := Real.mul_self_sqrt hL_pos.le
        nlinarith only [hm, hsqL]
      calc 2800 * M * Real.sqrt (L * Real.sqrt L)
          = Real.sqrt ((2800 * M * Real.sqrt (L * Real.sqrt L)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (L ^ 2) := Real.sqrt_le_sqrt (by linarith only [hsq_eq, hL2])
        _ = L := Real.sqrt_sq hL_pos.le
    have hm := mul_le_mul_of_nonneg_left hsq_r (by positivity : (0 : ℝ) ≤ 2800 * M)
    linarith only [hm, h2800]
  have hstep := mul_le_mul_of_nonneg_left h1 hcoeff
  exact ⟨by linarith only [hstep, hmul, h2, h1400], hhalf⟩

/- Extracted induction loop for `splice_proposition` (avoids cumulative kernel `whnf` timeout). -/
set_option maxHeartbeats 2400000 in
private theorem splice_loop_helper {M L F T0 Z0 : ℝ} {P : Finset ℝ²}
    (hM : 1 ≤ M) (hdx : IsDistinctX P) (hnt : NonTrilinear (P : Set ℝ²))
    (hPne : P.Nonempty) (hL_ge_256 : 256 ≤ L) (hL_pos : 0 < L)
    (hlogL_pos : 0 < Real.logb 2 L) (hfourth_L_ge : 4000 * M ≤ Real.sqrt (Real.sqrt L))
    (hT0_eq : T0 = L * Real.sqrt L * Real.sqrt (Real.logb 2 L))
    (hT0_ge_L : 16 * L + 8 ≤ T0) (hT0_pos : 0 < T0)
    (hlog_le6 : Real.logb 2 L ≤ 6 * Real.sqrt (Real.sqrt L))
    (hZ0_eq : Z0 = 2 * M * L ^ 2)
    (hlog_2Z0 : Real.logb 2 (2 + Z0) ≤ 4 * Real.logb 2 L)
    (hlog_3Z0 : Real.logb 2 (3 * (1 + Z0)) ≤ 5 * Real.logb 2 L)
    (hL_eq : L = Real.logb 2 (P.card : ℝ))
    (hF_eq : F = Real.logb 2 (Erdos838.numConvexSubsets P : ℝ))
    (hstep_cost : ∀ (d : ℝ), T0 < d → d ≤ Z0 →
      (Z0 / (d / 8)) * Real.logb 2 (2 + Z0) + Real.logb 2 (3 * (1 + Z0)) ≤
        128 * Z0 * Real.logb 2 L * (1 / d - 1 / (d * (3 / 4)⁻¹)) + 5 * Real.logb 2 L)
    (k : ℕ) (X : Finset ℝ²) (hXP : X ⊆ P) (hXne : X.Nonempty) :
    let Z := Real.logb 2 (capCount X : ℝ) + Real.logb 2 (cupCount X : ℝ)
    let d := Z - F
    Z ≤ Z0 →
    d ≤ (4 / 3 : ℝ) ^ k * T0 →
    (L - Real.logb 2 (X.card : ℝ)) +
      (128 * Z0 * Real.logb 2 L * (if d ≤ T0 then 0 else 4 / T0 - 4 / d + 1 / (4 * T0)) +
        5 * (k : ℝ) * Real.logb 2 L) ≤ L / 2 →
    ∃ Q : Finset ℝ², Q ⊆ X ∧ Q.Nonempty ∧
      Real.logb 2 (capCount Q : ℝ) + Real.logb 2 (cupCount Q : ℝ) ≤ F + T0 ∧
      Real.logb 2 (X.card : ℝ) - Real.logb 2 (Q.card : ℝ) ≤
        128 * Z0 * Real.logb 2 L * (if d ≤ T0 then 0 else 4 / T0 - 4 / d + 1 / (4 * T0)) +
        5 * (k : ℝ) * Real.logb 2 L := by
  induction k generalizing X with
  | zero =>
      intro Z d _ hd _
      simp only [pow_zero, one_mul] at hd
      exact ⟨X, Finset.Subset.rfl, hXne, by linarith, by
        rw [if_pos hd]; simp [mul_zero]⟩
  | succ k ih =>
      intro Z d hZ_bd hd hbud
      by_cases hdone : d ≤ T0
      · exact ⟨X, Finset.Subset.rfl, hXne, by linarith only [hdone], by
          rw [if_pos hdone]; simp only [mul_zero, zero_add, sub_self]
          exact mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) (Nat.cast_nonneg _)) hlogL_pos.le⟩
      · push Not at hdone
        set s := d / 8
        have hs_ge1 : 1 ≤ s := by dsimp only [s]; linarith
        have hdxX : IsDistinctX X := fun a ha b hb ↦ hdx a (hXP ha) b (hXP hb)
        have hntX : NonTrilinear (X : Set ℝ²) := fun x hx y hy z hz ↦
          hnt (Finset.mem_coe.mpr (hXP (Finset.mem_coe.mp hx)))
              (Finset.mem_coe.mpr (hXP (Finset.mem_coe.mp hy)))
              (Finset.mem_coe.mpr (hXP (Finset.mem_coe.mp hz)))
        have hZ0_pos : 0 < Z0 := by rw [hZ0_eq]; positivity
        have hloss_this : (Z / s) * Real.logb 2 (2 + Z) + Real.logb 2 (3 * (1 + Real.logb 2 (cupCount X : ℝ))) ≤
            128 * Z0 * Real.logb 2 L * (1 / (4 * d)) + 5 * Real.logb 2 L := by
          have hA_nn : 0 ≤ Real.logb 2 (capCount X : ℝ) :=
            Real.logb_nonneg (by norm_num) (by exact_mod_cast one_le_capCount hXne)
          have hB_le : Real.logb 2 (cupCount X : ℝ) ≤ Z0 := by linarith
          have hB_nn : 0 ≤ Real.logb 2 (cupCount X : ℝ) :=
            Real.logb_nonneg (by norm_num) (by exact_mod_cast one_le_cupCount hXne)
          have h1 : (Z / s) * Real.logb 2 (2 + Z) ≤ (Z0 / s) * Real.logb 2 (2 + Z0) :=
            mul_le_mul (div_le_div_of_nonneg_right hZ_bd (by linarith only [hs_ge1]))
              (Real.logb_le_logb_of_le (by norm_num) (by
                have hZ_nn : 0 ≤ Z := add_nonneg hA_nn hB_nn
                linarith only [hZ_nn]) (by linarith only [hZ_bd]))
              (Real.logb_nonneg (by norm_num) (by
                have hZ_nn : 0 ≤ Z := add_nonneg hA_nn hB_nn
                linarith only [hZ_nn]))
              (div_nonneg hZ0_pos.le (by linarith only [hs_ge1]))
          have h2 : Real.logb 2 (3 * (1 + Real.logb 2 (cupCount X : ℝ))) ≤ Real.logb 2 (3 * (1 + Z0)) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
          have h3 := hstep_cost d hdone (by
            have hF_nn : 0 ≤ F := by
              rw [hF_eq]
              have h1F : 1 ≤ Erdos838.numConvexSubsets P :=
                (one_le_capCount hPne).trans (capCount_le_numConvexSubsets hdx)
              exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h1F)
            linarith only [hZ_bd, hF_nn])
          have hinv : 1 / d - 1 / (d * (3 / 4)⁻¹) = 1 / (4 * d) := by
            have hd_ne : d ≠ 0 := by linarith only [hdone, hT0_pos]
            field_simp [hd_ne]; ring
          rw [hinv] at h3
          dsimp only [s] at h1 ⊢
          linarith only [h1, h2, h3]
        have hT_pre : 2 * (2 + Z) ^ (Z / s) ≤ (X.card : ℝ) := by
          have hX_log_ge : L / 2 ≤ Real.logb 2 (X.card : ℝ) := by
            have hnn : 0 ≤ 128 * Z0 * Real.logb 2 L * (if d ≤ T0 then 0 else 4 / T0 - 4 / d + 1 / (4 * T0)) +
                5 * ((k + 1 : ℕ) : ℝ) * Real.logb 2 L := by
              rw [if_neg (not_le.mpr hdone)]
              have h4_le : 4 / d ≤ 4 / T0 := div_le_div_of_nonneg_left (by norm_num) hT0_pos hdone.le
              have h1n : 0 ≤ 128 * Z0 * Real.logb 2 L * (4 / T0 - 4 / d + 1 / (4 * T0)) :=
                mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hZ0_pos.le) hlogL_pos.le)
                  (by linarith only [h4_le, show (0 : ℝ) < 1 / (4 * T0) by positivity])
              have h2n : 0 ≤ 5 * ((k + 1 : ℕ) : ℝ) * Real.logb 2 L :=
                mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hlogL_pos.le
              linarith only [h1n, h2n]
            linarith only [hbud, hnn]
          have hlog_need : 1 + (Z / s) * Real.logb 2 (2 + Z) ≤ Real.logb 2 (X.card : ℝ) := by
            have h1_le : 1 ≤ L / 4 := by linarith only [hL_ge_256]
            have hZ_s_le : (Z / s) * Real.logb 2 (2 + Z) ≤ L / 4 := by
              have h1 : Z / s ≤ 8 * Z0 / T0 := by
                dsimp only [s]
                have : Z / (d / 8) = 8 * Z / d := by ring
                rw [this]
                exact div_le_div₀ (by positivity) (by linarith only [hZ_bd]) hT0_pos hdone.le
              have h2 : Real.logb 2 (2 + Z) ≤ 4 * Real.logb 2 L := by
                have hZ_nn : 0 ≤ Z := add_nonneg
                  (Real.logb_nonneg (by norm_num) (by exact_mod_cast one_le_capCount hXne))
                  (Real.logb_nonneg (by norm_num) (by exact_mod_cast one_le_cupCount hXne))
                exact (Real.logb_le_logb_of_le (by norm_num) (by linarith only [hZ_nn])
                  (by linarith only [hZ_bd])).trans hlog_2Z0
              have h3 : (8 * Z0 / T0) * (4 * Real.logb 2 L) ≤ L / 4 := by
                rw [hT0_eq, hZ0_eq]
                have hsimp : (8 * (2 * M * L ^ 2) / (L * Real.sqrt L * Real.sqrt (Real.logb 2 L))) *
                    (4 * Real.logb 2 L) =
                    64 * M * Real.sqrt L * Real.sqrt (Real.logb 2 L) := by
                  have hsqL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
                  have hsqlog : Real.sqrt (Real.logb 2 L) * Real.sqrt (Real.logb 2 L) = Real.logb 2 L :=
                    Real.mul_self_sqrt hlogL_pos.le
                  field_simp [hL_pos.ne', (Real.sqrt_pos.mpr hL_pos).ne',
                    (Real.sqrt_pos.mpr hlogL_pos).ne']
                  nlinarith only [hsqL, hsqlog]
                rw [hsimp]
                have hsq4 : Real.sqrt (Real.sqrt L) * Real.sqrt (Real.sqrt L) = Real.sqrt L :=
                  Real.mul_self_sqrt (Real.sqrt_nonneg L)
                have hsqL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
                have hsq_in : (256 * M) ^ 2 * Real.logb 2 L ≤ L := by
                  have h1' : (256 * M) ^ 2 * (6 * Real.sqrt (Real.sqrt L)) ≤
                      (4000 * M) ^ 2 * Real.sqrt L := by
                    have h6 : 6 ≤ Real.sqrt (Real.sqrt L) := by linarith only [hfourth_L_ge, hM]
                    have hcoef : (256 * M) ^ 2 ≤ (4000 * M) ^ 2 := by nlinarith only [hM]
                    have hmul1 := mul_le_mul hcoef h6 (by norm_num) (sq_nonneg _)
                    have hmul2 := mul_le_mul_of_nonneg_right hmul1 (Real.sqrt_nonneg (Real.sqrt L))
                    nlinarith only [hmul2, hsq4]
                  have h2' : (4000 * M) ^ 2 * Real.sqrt L ≤ L := by
                    have hsqM : (4000 * M) ^ 2 ≤ Real.sqrt L := by
                      have := mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ 4000 * M) hfourth_L_ge
                      linarith only [this, hsq4]
                    nlinarith only [hsqM, hsqL]
                  have hmul_log := mul_le_mul_of_nonneg_left hlog_le6 (sq_nonneg (256 * M))
                  linarith only [hmul_log, h1', h2']
                have hsqlog_le' : Real.sqrt (Real.logb 2 L) ≤ Real.sqrt L / (256 * M) := by
                  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 256 * M)]
                  have hmul_sq : (Real.sqrt (Real.logb 2 L) * (256 * M)) ^ 2 ≤ L := by
                    rw [mul_pow, Real.sq_sqrt hlogL_pos.le]; linarith only [hsq_in]
                  calc Real.sqrt (Real.logb 2 L) * (256 * M)
                      = Real.sqrt ((Real.sqrt (Real.logb 2 L) * (256 * M)) ^ 2) :=
                        (Real.sqrt_sq (by positivity)).symm
                    _ ≤ Real.sqrt L := Real.sqrt_le_sqrt hmul_sq
                have hmul : 64 * M * Real.sqrt L * (Real.sqrt L / (256 * M)) = L / 4 := by
                  field_simp [show (256 * M : ℝ) ≠ 0 by positivity]
                  nlinarith only [hsqL]
                have := mul_le_mul_of_nonneg_left hsqlog_le' (by positivity : 0 ≤ 64 * M * Real.sqrt L)
                linarith only [this, hmul]
              have hZ_nn : 0 ≤ Z := add_nonneg
                (Real.logb_nonneg (by norm_num) (by exact_mod_cast one_le_capCount hXne))
                (Real.logb_nonneg (by norm_num) (by exact_mod_cast one_le_cupCount hXne))
              calc (Z / s) * Real.logb 2 (2 + Z)
                  ≤ (8 * Z0 / T0) * (4 * Real.logb 2 L) :=
                    mul_le_mul h1 h2 (Real.logb_nonneg (by norm_num) (by linarith only [hZ_nn]))
                      (div_nonneg (by positivity) hT0_pos.le)
                _ ≤ L / 4 := h3
            linarith only [h1_le, hZ_s_le, hX_log_ge]
          have hposX : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr hXne.card_pos
          have hZ_nn : 0 ≤ Z := add_nonneg
            (Real.logb_nonneg (by norm_num) (by exact_mod_cast one_le_capCount hXne))
            (Real.logb_nonneg (by norm_num) (by exact_mod_cast one_le_cupCount hXne))
          calc 2 * (2 + Z) ^ (Z / s)
              = (2 : ℝ) ^ (1 + (Z / s) * Real.logb 2 (2 + Z)) := by
                rw [Real.rpow_add (by norm_num), Real.rpow_one,
                    ← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num)
                      (Real.rpow_pos_of_pos (by linarith) _),
                    Real.logb_rpow_eq_mul_logb_of_pos (by linarith)]
            _ ≤ (2 : ℝ) ^ (Real.logb 2 (X.card : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_need
            _ = (X.card : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) hposX
        obtain ⟨X', hX'X, hX'ne, hZ'_bd, hloss'⟩ := contraction_step hdxX hntX hXne hs_ge1 hT_pre
        have hFX_le : Real.logb 2 (Erdos838.numConvexSubsets X : ℝ) ≤ F := by
          rw [hF_eq]
          exact Real.logb_le_logb_of_le (by norm_num)
            (Nat.cast_pos.mpr ((one_le_capCount hXne).trans (capCount_le_numConvexSubsets hdxX)))
            (Nat.cast_le.mpr (numConvexSubsets_mono hXP))
        have hX_le_L : Real.logb 2 (X.card : ℝ) ≤ L := by
          rw [hL_eq]
          exact Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr hXne.card_pos)
            (Nat.cast_le.mpr (Finset.card_le_card hXP))
        set Z' := Real.logb 2 (capCount X' : ℝ) + Real.logb 2 (cupCount X' : ℝ)
        set d' := Z' - F
        have hd'_le : d' ≤ 3 / 4 * d := by
          have h1 : Z' ≤ (F + Z) / 2 + s + 1 + 2 * L := by linarith
          dsimp only [d', d, s] at h1 ⊢
          linarith
        have hZ'_le_Z0 : Z' ≤ Z0 := by linarith
        have hd'_fuel : d' ≤ (4 / 3 : ℝ) ^ k * T0 := by
          rw [pow_succ] at hd; nlinarith
        have htel_step : (if d' ≤ T0 then 0 else 4 / T0 - 4 / d' + 1 / (4 * T0)) + 1 / (4 * d) ≤
            4 / T0 - 4 / d + 1 / (4 * T0) := by
          split_ifs with h1
          · have h4 : 4 / d ≤ 4 / T0 := div_le_div_of_nonneg_left (by norm_num) hT0_pos hdone.le
            have h14 : 1 / (4 * d) ≤ 1 / (4 * T0) :=
              div_le_div_of_nonneg_left (by norm_num) (by linarith only [hT0_pos]) (by linarith only [hdone])
            linarith only [h4, h14]
          · have hd'_pos : 0 < d' := by linarith only [h1, hT0_pos]
            have hinv_le : 4 / (3 / 4 * d) ≤ 4 / d' :=
              div_le_div_of_nonneg_left (by norm_num) hd'_pos hd'_le
            have heq : 4 / (3 / 4 * d) - 4 / d = 4 / (3 * d) := by
              have : d ≠ 0 := by linarith only [hdone, hT0_pos]
              field_simp [this]; ring
            have hcmp : 1 / (4 * d) ≤ 4 / (3 * d) :=
              div_le_div₀ (by norm_num) (by norm_num) (by linarith only [hdone, hT0_pos]) (by linarith only [hdone, hT0_pos])
            linarith only [hinv_le, heq, hcmp]
        have hstep_le' : Real.logb 2 (X.card : ℝ) - Real.logb 2 (X'.card : ℝ) ≤
            128 * Z0 * Real.logb 2 L * (1 / (4 * d)) + 5 * Real.logb 2 L :=
          hloss'.trans hloss_this
        have hbud' : (L - Real.logb 2 (X'.card : ℝ)) +
            (128 * Z0 * Real.logb 2 L * (if d' ≤ T0 then 0 else 4 / T0 - 4 / d' + 1 / (4 * T0)) +
              5 * (k : ℝ) * Real.logb 2 L) ≤ L / 2 := by
          rw [if_neg (not_le.mpr hdone)] at hbud
          have hk_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := Nat.cast_succ k
          rw [hk_cast] at hbud
          have hcoeff : 0 ≤ 128 * Z0 * Real.logb 2 L :=
            mul_nonneg (mul_nonneg (by norm_num) hZ0_pos.le) hlogL_pos.le
          linarith only [hbud, hstep_le', mul_le_mul_of_nonneg_left htel_step hcoeff]
        obtain ⟨Q, hQX', hQne, hQ_Z, hQ_loss⟩ := ih X' (hX'X.trans hXP) hX'ne hZ'_le_Z0 hd'_fuel hbud'
        refine ⟨Q, hQX'.trans hX'X, hQne, hQ_Z, ?_⟩
        rw [if_neg (not_le.mpr hdone)]
        have hk_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := Nat.cast_succ k
        rw [hk_cast]
        have hcoeff : 0 ≤ 128 * Z0 * Real.logb 2 L :=
          mul_nonneg (mul_nonneg (by norm_num) hZ0_pos.le) hlogL_pos.le
        linarith only [hstep_le', hQ_loss, mul_le_mul_of_nonneg_left htel_step hcoeff]

/- Proposition 2(a) (`(2.1)`): for fixed `M ≥ 1` and sufficiently large `L = log₂ |P|`,
if `log₂ F(P) ≤ M L²`, there is `Q ⊆ P` with `log₂(C(Q)U(Q)) ≤ log₂ F(P) + L^{3/2} √(log₂ L)`
and `L - log₂ |Q| ≤ C_M √(L log₂ L)`. -/
set_option maxHeartbeats 2400000 in
theorem splice_proposition {M : ℝ} (hM : 1 ≤ M) :
    ∃ (L0 C : ℝ), 16 ≤ L0 ∧ 0 ≤ C ∧
    ∀ {P : Finset ℝ²}, IsDistinctX P → NonTrilinear (P : Set ℝ²) →
      L0 ≤ Real.logb 2 (P.card : ℝ) →
      Real.logb 2 (Erdos838.numConvexSubsets P : ℝ) ≤ M * (Real.logb 2 (P.card : ℝ)) ^ 2 →
      ∃ Q : Finset ℝ², Q ⊆ P ∧ Q.Nonempty ∧
        Real.logb 2 (P.card : ℝ) - Real.logb 2 (Q.card : ℝ) ≤
          C * Real.sqrt (Real.logb 2 (P.card : ℝ) * Real.logb 2 (Real.logb 2 (P.card : ℝ))) ∧
        Real.logb 2 (capCount Q : ℝ) + Real.logb 2 (cupCount Q : ℝ) ≤
          Real.logb 2 (Erdos838.numConvexSubsets P : ℝ) +
          (Real.logb 2 (P.card : ℝ)) ^ ((3 : ℝ) / 2) *
            Real.sqrt (Real.logb 2 (Real.logb 2 (P.card : ℝ))) := by
  -- Choose C = 200 * M and L0 large enough that all elementary inequalities hold.
  let C : ℝ := 200 * M
  -- For L ≥ L0:
  -- 1. 1 + 2L ≤ T0 / 8 (since T0 = L^(3/2) √(log₂ L))
  -- 2. log₂(2 + 2 M L²) ≤ 4 log₂ L
  -- 3. log₂(3 * (1 + 2 M L²)) ≤ 5 log₂ L
  -- 4. 200 M √(L log₂ L) ≤ L / 2
  -- 5. Z0 / T0 * 32 * 4 log₂ L ≤ 128 * 2 * M * √(L log₂ L)
  -- Wait: 32 * 2 * M * 4 = 256 * M! Use C = 400 * M to leave huge slack.
  let C' : ℝ := 1400 * M
  -- Pick L0 explicitly in terms of M so every bound is trivial `nlinarith`/`rpow`.
  let L0 : ℝ := max 256 ((4000 * M) ^ 4)
  refine ⟨L0, C', le_max_of_le_left (by norm_num), by positivity, ?_⟩
  intro P hdx hnt hL_ge hF_le
  set L := Real.logb 2 (P.card : ℝ)
  set F := Real.logb 2 (Erdos838.numConvexSubsets P : ℝ)
  set T0 := L ^ ((3 : ℝ) / 2) * Real.sqrt (Real.logb 2 L)
  set Z0 := 2 * M * L ^ 2
  have hL_ge_256 : 256 ≤ L := (le_max_left _ _).trans hL_ge
  have hL_ge_M4 : (4000 * M) ^ 4 ≤ L := (le_max_right _ _).trans hL_ge
  have hL_pos : 0 < L := by linarith
  have hlogL_ge8 : 8 ≤ Real.logb 2 L := by
    calc (8 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (8 : ℕ)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
      _ ≤ Real.logb 2 L := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num; linarith)
  have hlogL_pos : 0 < Real.logb 2 L := by linarith
  have hsqrt_logL_ge2 : 2 ≤ Real.sqrt (Real.logb 2 L) := by
    calc (2 : ℝ) = Real.sqrt 4 := by norm_num
      _ ≤ Real.sqrt (Real.logb 2 L) := Real.sqrt_le_sqrt (by linarith)
  have hsqrt_L_ge : 4000 * M ≤ Real.sqrt L := by
    have : (4000 * M) ^ 2 ≤ L := by nlinarith [sq_nonneg (4000 * M), hM]
    calc 4000 * M = Real.sqrt ((4000 * M) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt L := Real.sqrt_le_sqrt this
  have hfourth_L_ge : 4000 * M ≤ Real.sqrt (Real.sqrt L) := by
    have : (4000 * M) ^ 2 ≤ Real.sqrt L := by
      have hsq : ((4000 * M) ^ 2) ^ 2 ≤ L := by linarith
      calc (4000 * M) ^ 2 = Real.sqrt (((4000 * M) ^ 2) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt L := Real.sqrt_le_sqrt hsq
    calc 4000 * M = Real.sqrt ((4000 * M) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (Real.sqrt L) := Real.sqrt_le_sqrt this
  have hT0_eq : T0 = L * Real.sqrt L * Real.sqrt (Real.logb 2 L) := by
    dsimp only [T0]
    congr 1
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hL_pos, Real.rpow_one,
        Real.sqrt_eq_rpow]
  have hT0_ge_L : 16 * L + 8 ≤ T0 := by
    rw [hT0_eq]
    have h1 : 2000 ≤ Real.sqrt L := by linarith only [hsqrt_L_ge, hM]
    have h2 : 2000 * L ≤ L * Real.sqrt L := by
      have := mul_le_mul_of_nonneg_left h1 hL_pos.le
      linarith only [this]
    have h3 : 4000 * L ≤ L * Real.sqrt L * Real.sqrt (Real.logb 2 L) := by
      have : (2000 * L) * 2 ≤ (L * Real.sqrt L) * Real.sqrt (Real.logb 2 L) :=
        mul_le_mul h2 hsqrt_logL_ge2 (by norm_num) (mul_nonneg hL_pos.le (Real.sqrt_nonneg L))
      linarith only [this]
    linarith only [h3, hL_ge_256]
  have hT0_pos : 0 < T0 := by linarith
  have hlog_le6 : Real.logb 2 L ≤ 6 * Real.sqrt (Real.sqrt L) := by
    have h1 : Real.log (Real.sqrt (Real.sqrt L)) ≤ Real.sqrt (Real.sqrt L) - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hL_pos))
    have h2 : Real.log L = 4 * Real.log (Real.sqrt (Real.sqrt L)) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
          Real.log_rpow (Real.rpow_pos_of_pos hL_pos _),
          Real.log_rpow hL_pos]; ring
    have hln2 : (0.69 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    change Real.log L / Real.log 2 ≤ _
    rw [div_le_iff₀ (Real.log_pos (by norm_num))]
    nlinarith
  have hlogL_le_sqrtL : Real.logb 2 L ≤ Real.sqrt L := by
    have hsq4 : Real.sqrt (Real.sqrt L) * Real.sqrt (Real.sqrt L) = Real.sqrt L :=
      Real.mul_self_sqrt (Real.sqrt_nonneg L)
    have h14 : 6 ≤ Real.sqrt (Real.sqrt L) := by linarith only [hfourth_L_ge, hM]
    have h6 := mul_le_mul_of_nonneg_right h14 (Real.sqrt_nonneg (Real.sqrt L))
    linarith only [hlog_le6, h6, hsq4]
  have hlogL_le_L4 : Real.logb 2 L ≤ L / 4 := by
    have h1 := hlogL_le_sqrtL
    have h2 : 4 * Real.sqrt L ≤ L := by nlinarith [Real.sq_sqrt hL_pos.le]
    linarith
  -- Bound log₂(2 + Z0) ≤ 4 * log₂ L and log₂(3 * (1 + Z0)) ≤ 5 * log₂ L
  have h2Z0_le_L4 : 2 + Z0 ≤ L ^ (4 : ℕ) := by
    have hM_le_L : M ≤ L / 2000 := by
      have h1 : (2000 * M : ℝ) ≤ (4000 * M) ^ 4 := by
        have h1' : (1 : ℝ) ≤ 4000 * M := by linarith only [hM]
        have hsq : 4000 * M ≤ (4000 * M) ^ 2 := by nlinarith only [h1']
        have h4 : (4000 * M) ^ 2 ≤ (4000 * M) ^ 4 := by nlinarith only [hsq, h1']
        linarith only [hsq, h4, hM]
      linarith only [h1, hL_ge_M4]
    dsimp only [Z0]
    have hML : 2 * M * L ^ 2 ≤ L ^ 3 := by
      have hsq : 0 ≤ L ^ 2 := sq_nonneg L
      have : 2 * M ≤ L := by linarith only [hM_le_L, hL_pos]
      nlinarith only [this, hsq]
    have hL3 : 2 + L ^ 3 ≤ L ^ 4 := by
      have h3 : 0 ≤ L ^ 3 := pow_nonneg hL_pos.le 3
      have hL3_ge : 2 ≤ L ^ 3 := by
        have hsq : 1 ≤ L ^ 2 := by nlinarith only [hL_ge_256]
        nlinarith only [hL_ge_256, hsq]
      have : L ^ 4 = L * L ^ 3 := by ring
      rw [this]; nlinarith only [h3, hL3_ge, hL_ge_256]
    linarith only [hML, hL3]
  have hlog_2Z0 : Real.logb 2 (2 + Z0) ≤ 4 * Real.logb 2 L := by
    calc Real.logb 2 (2 + Z0) ≤ Real.logb 2 (L ^ (4 : ℕ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) h2Z0_le_L4
      _ = 4 * Real.logb 2 L := by rw [Real.logb_pow]; push_cast; ring
  have hlog_3Z0 : Real.logb 2 (3 * (1 + Z0)) ≤ 5 * Real.logb 2 L := by
    have hle : 3 * (1 + Z0) ≤ L ^ (5 : ℕ) := by
      have h1 : 3 * (1 + Z0) ≤ 3 * (2 + Z0) := by linarith only [h2Z0_le_L4]
      have h2 : 3 * L ^ (4 : ℕ) ≤ L ^ (5 : ℕ) := by
        have h4nn : 0 ≤ L ^ (4 : ℕ) := pow_nonneg hL_pos.le 4
        have : L ^ (5 : ℕ) = L * L ^ (4 : ℕ) := by ring
        rw [this]; nlinarith only [h4nn, hL_ge_256]
      linarith only [h1, h2, h2Z0_le_L4]
    calc Real.logb 2 (3 * (1 + Z0)) ≤ Real.logb 2 (L ^ (5 : ℕ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hle
      _ = 5 * Real.logb 2 L := by rw [Real.logb_pow]; push_cast; ring
  have hPne : P.Nonempty := by
    apply Finset.card_pos.mp
    by_contra h0; push Not at h0
    have : P.card = 0 := by omega
    rw [show L = 0 by simp [L, this]] at hL_ge_256
    linarith only [hL_ge_256]
  -- Initial excess bound: Z(P) ≤ 2 * F ≤ Z0.
  have hZ_init : Real.logb 2 (capCount P : ℝ) + Real.logb 2 (cupCount P : ℝ) ≤ Z0 := by
    have h1 : Real.logb 2 (capCount P : ℝ) ≤ F :=
      Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr (one_le_capCount hPne))
        (Nat.cast_le.mpr (capCount_le_numConvexSubsets hdx))
    have h2 : Real.logb 2 (cupCount P : ℝ) ≤ F :=
      Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr (one_le_cupCount hPne))
        (Nat.cast_le.mpr (cupCount_le_numConvexSubsets hdx))
    dsimp only [Z0]; linarith
  -- Per-step loss helper: when d > T0 and s = d / 8, log loss ≤ 32 * Z0 * log₂ L / d + 5 * log₂ L.
  -- Telescoping invariant with fuel `k : ℕ`:
  --   if d ≤ T0 * (4/3)^k, then we can finish with extra loss ≤ (128 * Z0 / d_rem + 5 * k) * log₂ L.
  -- Actually simpler: invariant gives extra loss ≤ 128 * Z0 * log₂ L * (4/T0 - 4/d_start) + 5 * k * log₂ L
  -- where we just track remaining steps k such that (3/4)^k * Z0 ≤ T0!
  have hstep_cost : ∀ (d : ℝ), T0 < d → d ≤ Z0 →
      (Z0 / (d / 8)) * Real.logb 2 (2 + Z0) + Real.logb 2 (3 * (1 + Z0)) ≤
        128 * Z0 * Real.logb 2 L * (1 / d - 1 / (d * (3 / 4)⁻¹)) + 5 * Real.logb 2 L := by
    intro d hd _
    have hinv : 1 / d - 1 / (d * (3 / 4)⁻¹) = 1 / (4 * d) := by
      have hd_ne : d ≠ 0 := by linarith only [hd, hT0_pos]
      field_simp [hd_ne]; ring
    rw [hinv]
    have h1 : (Z0 / (d / 8)) * Real.logb 2 (2 + Z0) ≤ 32 * Z0 * Real.logb 2 L / d := by
      have hd_pos : 0 < d := hT0_pos.trans hd
      have hZ0_pos : 0 < Z0 := by dsimp only [Z0]; positivity
      have hpos : 0 < Z0 / (d / 8) := div_pos hZ0_pos (by linarith only [hd_pos])
      calc (Z0 / (d / 8)) * Real.logb 2 (2 + Z0)
          ≤ (Z0 / (d / 8)) * (4 * Real.logb 2 L) := mul_le_mul_of_nonneg_left hlog_2Z0 hpos.le
        _ = 32 * Z0 * Real.logb 2 L / d := by ring
    have h2 : 32 * Z0 * Real.logb 2 L / d = 128 * Z0 * Real.logb 2 L * (1 / (4 * d)) := by ring
    linarith only [h1, h2, hlog_3Z0]
  -- Run the extracted induction loop `splice_loop_helper`.
  let k : ℕ := ⌈10 * Real.logb 2 L⌉₊
  have hfuel : Z0 - F ≤ (4 / 3 : ℝ) ^ k * T0 := by
    have hF_nn : 0 ≤ F := by
      have h1F : 1 ≤ Erdos838.numConvexSubsets P :=
        (one_le_capCount hPne).trans (capCount_le_numConvexSubsets hdx)
      exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h1F)
    rw [hT0_eq]
    exact splice_fuel_helper hM hL_ge_256 hsqrt_L_ge hsqrt_logL_ge2 hlogL_pos hF_nn
  have ⟨hbud_bound_init, hhalf_init⟩ :=
    splice_bud_init_helper (Z := Real.logb 2 (capCount P : ℝ) + Real.logb 2 (cupCount P : ℝ)) (F := F)
      hM hL_ge_256 hlogL_ge8 hlog_le6 hfourth_L_ge hlogL_le_sqrtL
  have hbud_init : (L - Real.logb 2 (P.card : ℝ)) +
      (128 * Z0 * Real.logb 2 L *
        (if (Real.logb 2 (capCount P : ℝ) + Real.logb 2 (cupCount P : ℝ)) - F ≤ T0 then 0
         else 4 / T0 - 4 / ((Real.logb 2 (capCount P : ℝ) + Real.logb 2 (cupCount P : ℝ)) - F) + 1 / (4 * T0)) +
        5 * (k : ℝ) * Real.logb 2 L) ≤ L / 2 := by
    rw [sub_self, zero_add, hT0_eq]
    exact hbud_bound_init.trans hhalf_init
  obtain ⟨Q, hQP, hQne, hQ_Z, hQ_loss⟩ :=
    splice_loop_helper hM hdx hnt hPne hL_ge_256 hL_pos hlogL_pos hfourth_L_ge hT0_eq hT0_ge_L
      hT0_pos hlog_le6 rfl hlog_2Z0 hlog_3Z0 rfl rfl hstep_cost k P Finset.Subset.rfl hPne
      hZ_init (by linarith only [hZ_init, hfuel]) hbud_init
  refine ⟨Q, hQP, hQne, ?_, hQ_Z⟩
  rw [hT0_eq] at hQ_loss
  exact hQ_loss.trans hbud_bound_init

theorem double_iter : ∀ (s m : ℕ), 1 ≤ m →
    Real.logb 2 (g (2 ^ s * m) : ℝ) ≤
      Real.logb 2 (g m : ℝ) + 2 * (s : ℝ) * (Real.logb 2 (m : ℝ) + (s : ℝ) + 2) := by
  intro s
  induction s with
  | zero => intro m _; simp
  | succ s ih =>
      intro m hm
      have hj : 1 ≤ 2 ^ s * m := Nat.mul_pos Nat.one_le_two_pow hm
      have hst : g (2 ^ (s + 1) * m) ≤ (2 ^ s * m + 2) ^ 2 * g (2 ^ s * m) := by
        rw [show 2 ^ (s + 1) * m = 2 * (2 ^ s * m) by ring]
        exact g_double_le hj
      have h2le : ((2 ^ s * m + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (s + 2) * (m : ℝ) := by
        push_cast
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hs1 : (1 : ℝ) ≤ (2 : ℝ) ^ s := one_le_pow₀ (by norm_num)
        have : (2 : ℝ) ^ (s + 2) = 4 * (2 : ℝ) ^ s := by ring
        rw [this]; nlinarith
      have hpos_cur : (0 : ℝ) < (g (2 ^ s * m) : ℝ) := Nat.cast_pos.mpr (one_le_g hj)
      have hpos_nxt : (0 : ℝ) < (g (2 ^ (s + 1) * m) : ℝ) :=
        Nat.cast_pos.mpr (one_le_g (Nat.mul_pos Nat.one_le_two_pow hm))
      have hlog_st := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos_nxt
        (show (g (2 ^ (s + 1) * m) : ℝ) ≤ (((2 : ℝ) ^ (s + 2) * (m : ℝ)) ^ 2) * (g (2 ^ s * m) : ℝ) by
          have h1 : (g (2 ^ (s + 1) * m) : ℝ) ≤ ((2 ^ s * m + 2 : ℕ) : ℝ) ^ 2 * (g (2 ^ s * m) : ℝ) := by
            exact_mod_cast hst
          exact h1.trans (mul_le_mul_of_nonneg_right (by nlinarith) hpos_cur.le))
      rw [Real.logb_mul (by positivity) hpos_cur.ne', Real.logb_pow,
          Real.logb_mul (by positivity) (Nat.cast_pos.mpr hm).ne',
          Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog_st
      have ih' := ih m hm
      push_cast at hlog_st ⊢
      nlinarith

/- Transfer of `g` to `f` via doubling (paper `(2.2)`):
`(log₂ g(n) - log₂ f(n)) / (log₂ n)² → 0`. -/
set_option maxHeartbeats 2400000 in
theorem log2_g_sub_log2_f_div_sq_tendsto_zero :
    Tendsto (fun n : ℕ ↦
      (Real.logb 2 (g n : ℝ) - Real.logb 2 (Erdos838.f n : ℝ)) / (Real.logb 2 (n : ℝ)) ^ 2)
      atTop (nhds 0) := by
  -- Use `splice_proposition` with M = 2 (since Erdos838.f n ≤ g n and log₂ g(n) ≤ (log₂ n)² + 3 log₂ n ≤ 2 (log₂ n)²).
  obtain ⟨L0, C, hL0, hC, hsplice⟩ := splice_proposition (M := 2) (by norm_num)
  have hnonneg : ∀ᶠ n : ℕ in atTop,
      0 ≤ (Real.logb 2 (g n : ℝ) - Real.logb 2 (Erdos838.f n : ℝ)) / (Real.logb 2 (n : ℝ)) ^ 2 := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    apply div_nonneg _ (sq_nonneg _)
    have h1 : (1 : ℝ) ≤ (Erdos838.f n : ℝ) := by exact_mod_cast one_le_f n
    have h2 : (Erdos838.f n : ℝ) ≤ (g n : ℝ) := by exact_mod_cast f_le_g (n := n) (by omega)
    linarith [Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by linarith) h2]
  have hupper : ∀ᶠ n : ℕ in atTop,
      (Real.logb 2 (g n : ℝ) - Real.logb 2 (Erdos838.f n : ℝ)) / (Real.logb 2 (n : ℝ)) ^ 2 ≤
        (1 + 6 * (C + 1)) *
          Real.sqrt (Real.logb 2 (Real.logb 2 (n : ℝ)) / Real.logb 2 (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop ⌈(2 : ℝ) ^ L0⌉₊, eventually_ge_atTop 16,
      (log2_g_div_sq_eventually_le (ε := 1) (by norm_num))] with n hnL hn16 hgn_le
    set L := Real.logb 2 (n : ℝ)
    have hL_ge : L0 ≤ L := by
      have : (2 : ℝ) ^ L0 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hnL)
      have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) this
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
    have hL_pos : 0 < L := by linarith
    obtain ⟨P0, hcard0, hnt0, hm0⟩ := Nat.sInf_mem (f_adm_nonempty n)
    obtain ⟨t, hdx⟩ := exists_distinct_x_shear P0
    let P := P0.image (shearEquiv t)
    have hcard : P.card = n := by
      rw [Finset.card_image_of_injective _ (shearEquiv t).injective, hcard0]
    have hnt : NonTrilinear (P : Set ℝ²) := by
      have hcoe : (P : Set ℝ²) = shearEquiv t '' (P0 : Set ℝ²) := by ext p; simp [P]
      rw [hcoe]; exact (shearEquiv_nonTrilinear t _).mpr hnt0
    have hF_eq : Erdos838.numConvexSubsets P = Erdos838.f n := by
      rw [numConvexSubsets_image_shearEquiv, hm0]; rfl
    have hF_le : Real.logb 2 (Erdos838.numConvexSubsets P : ℝ) ≤ 2 * L ^ 2 := by
      rw [hF_eq]
      have hf_pos : (0 : ℝ) < (Erdos838.f n : ℝ) := Nat.cast_pos.mpr (one_le_f n)
      have hf_le_g : (Erdos838.f n : ℝ) ≤ (g n : ℝ) := by exact_mod_cast f_le_g (n := n) (by omega)
      have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hf_pos hf_le_g
      have h2 := (div_le_iff₀ (sq_pos_of_pos hL_pos)).mp hgn_le
      linarith
    have hsplice_P := hsplice hdx hnt (by rwa [hcard]) (by rwa [hcard])
    rw [hcard, hF_eq] at hsplice_P
    obtain ⟨Q, hQP, hQne, hQ_loss, hQ_prod⟩ := hsplice_P
    have hQdx : IsDistinctX Q := fun a ha b hb ↦ hdx a (hQP ha) b (hQP hb)
    have hQnt : NonTrilinear (Q : Set ℝ²) := fun x hx y hy z hz ↦
      hnt (Finset.mem_coe.mpr (hQP (Finset.mem_coe.mp hx)))
          (Finset.mem_coe.mpr (hQP (Finset.mem_coe.mp hy)))
          (Finset.mem_coe.mpr (hQP (Finset.mem_coe.mp hz)))
    have hgQ_le : g Q.card ≤ capCount Q * cupCount Q := g_le rfl hQnt hQdx
    -- Double Q.card repeatedly until ≥ n.
    let dsteps := ⌈L - Real.logb 2 (Q.card : ℝ)⌉₊
    have hn_le_dbl : n ≤ 2 ^ dsteps * Q.card := by
      have hQpos : (0 : ℝ) < (Q.card : ℝ) := Nat.cast_pos.mpr hQne.card_pos
      have h1 : L - Real.logb 2 (Q.card : ℝ) ≤ (dsteps : ℝ) := Nat.le_ceil _
      have h2 : (n : ℝ) ≤ (2 : ℝ) ^ (dsteps : ℝ) * (Q.card : ℝ) := by
        calc (n : ℝ) = (2 : ℝ) ^ L := (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
          _ ≤ (2 : ℝ) ^ ((dsteps : ℝ) + Real.logb 2 (Q.card : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = (2 : ℝ) ^ (dsteps : ℝ) * (Q.card : ℝ) := by
              rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hQpos]
      rw [Real.rpow_natCast] at h2
      exact_mod_cast h2
    have hg_n_le : Real.logb 2 (g n : ℝ) ≤
        Real.logb 2 (g Q.card : ℝ) + 2 * (dsteps : ℝ) * (L + (dsteps : ℝ) + 2) := by
      have h1 : Real.logb 2 (g n : ℝ) ≤ Real.logb 2 (g (2 ^ dsteps * Q.card) : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr (one_le_g (by omega)))
          (Nat.cast_le.mpr (g_mono hn_le_dbl))
      have h2 := double_iter dsteps Q.card hQne.card_pos
      have hQle : Real.logb 2 (Q.card : ℝ) ≤ L :=
        Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr hQne.card_pos)
          (Nat.cast_le.mpr (hcard ▸ Finset.card_le_card hQP))
      nlinarith
    have hlog_prod : Real.logb 2 (g Q.card : ℝ) ≤
        Real.logb 2 (capCount Q : ℝ) + Real.logb 2 (cupCount Q : ℝ) := by
      have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (Nat.cast_pos.mpr (one_le_g hQne.card_pos)) (Nat.cast_le.mpr hgQ_le)
      rwa [Nat.cast_mul, Real.logb_mul (Nat.cast_pos.mpr (one_le_capCount hQne)).ne'
        (Nat.cast_pos.mpr (one_le_cupCount hQne)).ne'] at h1
    have hdsteps_le : (dsteps : ℝ) ≤ C * Real.sqrt (L * Real.logb 2 L) + 1 := by
      have hQle : Real.logb 2 (Q.card : ℝ) ≤ L :=
        Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr hQne.card_pos)
          (Nat.cast_le.mpr (hcard ▸ Finset.card_le_card hQP))
      have := Nat.ceil_lt_add_one (show 0 ≤ L - Real.logb 2 (Q.card : ℝ) by linarith)
      linarith
    have hlogL_pos : 0 < Real.logb 2 L := Real.logb_pos (by norm_num) (by linarith)
    have hratio_eq : L ^ ((3 : ℝ) / 2) * Real.sqrt (Real.logb 2 L) / L ^ 2 =
        Real.sqrt (Real.logb 2 L / L) := by
      rw [Real.sqrt_div hlogL_pos.le,
          show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hL_pos, Real.rpow_one,
          ← Real.sqrt_eq_rpow]
      have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
      field_simp [hL_pos.ne', (Real.sqrt_pos.mpr hL_pos).ne']
      nlinarith [hsq]
    have hsq_le : Real.sqrt (L * Real.logb 2 L) / L = Real.sqrt (Real.logb 2 L / L) := by
      rw [Real.sqrt_mul hL_pos.le, Real.sqrt_div hlogL_pos.le]
      field_simp [hL_pos.ne', (Real.sqrt_pos.mpr hL_pos).ne']
      nlinarith [Real.mul_self_sqrt hL_pos.le]
    have h1_le_sq : 1 ≤ Real.sqrt (L * Real.logb 2 L) := by
      have hlogL_ge1 : 1 ≤ Real.logb 2 L := by
        calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
          _ ≤ Real.logb 2 L := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
      have hmul1 : 1 ≤ L * Real.logb 2 L := by nlinarith
      calc (1 : ℝ) = Real.sqrt 1 := by norm_num
        _ ≤ Real.sqrt (L * Real.logb 2 L) := Real.sqrt_le_sqrt hmul1
    have hdsteps_le' : (dsteps : ℝ) ≤ (C + 1) * Real.sqrt (L * Real.logb 2 L) := by linarith
    have hstep_le_L : (dsteps : ℝ) + 2 ≤ 2 * L := by
      have hQloss_le : L - Real.logb 2 (Q.card : ℝ) ≤ L := by
        have : 0 ≤ Real.logb 2 (Q.card : ℝ) :=
          Real.logb_nonneg (by norm_num) (by exact_mod_cast hQne.card_pos)
        linarith
      have : (dsteps : ℝ) ≤ L + 1 := (Nat.ceil_lt_add_one (by
        have hQle : Real.logb 2 (Q.card : ℝ) ≤ L :=
          Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr hQne.card_pos)
            (Nat.cast_le.mpr (hcard ▸ Finset.card_le_card hQP))
        linarith)).le.trans (by linarith)
      linarith
    have hnum_le : Real.logb 2 (g n : ℝ) - Real.logb 2 (Erdos838.f n : ℝ) ≤
        L ^ ((3 : ℝ) / 2) * Real.sqrt (Real.logb 2 L) +
        6 * (C + 1) * L * Real.sqrt (L * Real.logb 2 L) := by
      have hmul : 2 * (dsteps : ℝ) * (L + (dsteps : ℝ) + 2) ≤
          6 * (C + 1) * L * Real.sqrt (L * Real.logb 2 L) := by
        have hLsum : L + (dsteps : ℝ) + 2 ≤ 3 * L := by linarith
        nlinarith [hdsteps_le', hLsum, (Nat.cast_nonneg dsteps : (0 : ℝ) ≤ dsteps)]
      linarith
    rw [div_le_iff₀ (sq_pos_of_pos hL_pos)]
    have hterm1 : L ^ ((3 : ℝ) / 2) * Real.sqrt (Real.logb 2 L) ≤
        Real.sqrt (Real.logb 2 L / L) * L ^ 2 := by
      rw [← hratio_eq, div_mul_cancel₀ _ (sq_pos_of_pos hL_pos).ne']
    have hterm2 : 6 * (C + 1) * (L * Real.sqrt (L * Real.logb 2 L)) ≤
        6 * (C + 1) * (Real.sqrt (Real.logb 2 L / L) * L ^ 2) := by
      have heq : L * Real.sqrt (L * Real.logb 2 L) = Real.sqrt (Real.logb 2 L / L) * L ^ 2 := by
        rw [← hsq_le]; field_simp [hL_pos.ne']
      rw [heq]
    linarith only [hnum_le, hterm1, hterm2]
  -- Show √(log₂ (log₂ n) / log₂ n) → 0.
  have hlog2_tendsto : Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) atTop atTop := by
    refine Filter.tendsto_atTop.mpr fun b ↦ ?_
    filter_upwards [eventually_ge_atTop (⌈(2 : ℝ) ^ b⌉₊ + 1)] with n hn
    have : (2 : ℝ) ^ b ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈(2 : ℝ) ^ b⌉₊ ≤ n by omega))
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) this
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
  have hratio_zero : Tendsto (fun x : ℝ ↦ Real.logb 2 x / x) atTop (nhds 0) := by
    have hnat : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) := by
      simpa [Real.rpow_one] using isLittleO_log_rpow_atTop (r := (1 : ℝ)) one_pos |>.tendsto_div_nhds_zero
    have : (fun x : ℝ ↦ Real.logb 2 x / x) = fun x : ℝ ↦ (Real.log 2)⁻¹ * (Real.log x / x) := by
      ext x; rw [Real.logb]; ring
    rw [this]
    simpa using hnat.const_mul (Real.log 2)⁻¹
  have hrhs_zero : Tendsto (fun n : ℕ ↦
      (1 + 6 * (C + 1)) * Real.sqrt (Real.logb 2 (Real.logb 2 (n : ℝ)) / Real.logb 2 (n : ℝ)))
      atTop (nhds 0) := by
    have h1 := (hratio_zero.comp hlog2_tendsto)
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    simpa using h2.const_mul (1 + 6 * (C + 1))
  exact squeeze_zero' hnonneg hupper hrhs_zero

end Chain838

end

namespace Chain838


private theorem isCap_subset {C S : Finset ℝ²} (hCS : C ⊆ S) (hS : Chain838.IsCap S) :
    Chain838.IsCap C :=
  fun p hp q hq r hr hpq hqr ↦ hS p (hCS hp) q (hCS hq) r (hCS hr) hpq hqr

private theorem isCup_subset {C S : Finset ℝ²} (hCS : C ⊆ S) (hS : Chain838.IsCup S) :
    Chain838.IsCup C :=
  fun p hp q hq r hr hpq hqr ↦ hS p (hCS hp) q (hCS hq) r (hCS hr) hpq hqr

/- Pure-`ℕ` binomial inequality: for `k ≤ t ≤ n`,
`n ^ k * (n - k).choose (t - k) ≤ t ^ k * n.choose t`. -/
private theorem pow_mul_choose_le : ∀ {k t n : ℕ}, k ≤ t → t ≤ n →
    n ^ k * (n - k).choose (t - k) ≤ t ^ k * n.choose t
  | 0, _, _, _, _ => by simp
  | k + 1, t, n, hk, ht => by
    have hkt : k ≤ t := by omega
    have hih : n ^ k * (n - k).choose (t - k) ≤ t ^ k * n.choose t := pow_mul_choose_le hkt ht
    have hstep_id : (n - k) * (n - (k + 1)).choose (t - (k + 1)) =
        (t - k) * (n - k).choose (t - k) := by
      have h1 : n - k = (n - (k + 1)) + 1 := by omega
      have h2 : t - k = (t - (k + 1)) + 1 := by omega
      rw [h1, h2]
      have h := Nat.add_one_mul_choose_eq (n - (k + 1)) (t - (k + 1))
      linarith [h]
    have hineq : n * (t - k) ≤ t * (n - k) := by
      have h1 : n * (t - k) + n * k = n * t := by rw [← mul_add, Nat.sub_add_cancel hkt]
      have h2 : t * (n - k) + t * k = t * n := by rw [← mul_add, Nat.sub_add_cancel (hkt.trans ht)]
      nlinarith
    have hstep : n * (n - (k + 1)).choose (t - (k + 1)) ≤ t * (n - k).choose (t - k) := by
      have hpos : 0 < n - k := by omega
      have hmul : (n - k) * (n * (n - (k + 1)).choose (t - (k + 1))) ≤
          (n - k) * (t * (n - k).choose (t - k)) := by
        calc (n - k) * (n * (n - (k + 1)).choose (t - (k + 1)))
            = n * ((n - k) * (n - (k + 1)).choose (t - (k + 1))) := by ring
          _ = n * ((t - k) * (n - k).choose (t - k)) := by rw [hstep_id]
          _ = (n * (t - k)) * (n - k).choose (t - k) := by ring
          _ ≤ (t * (n - k)) * (n - k).choose (t - k) := Nat.mul_le_mul_right _ hineq
          _ = (n - k) * (t * (n - k).choose (t - k)) := by ring
      exact Nat.le_of_mul_le_mul_left hmul hpos
    calc n ^ (k + 1) * (n - (k + 1)).choose (t - (k + 1))
        = n ^ k * (n * (n - (k + 1)).choose (t - (k + 1))) := by rw [pow_succ]; ring
      _ ≤ n ^ k * (t * (n - k).choose (t - k)) := Nat.mul_le_mul_left _ hstep
      _ = t * (n ^ k * (n - k).choose (t - k)) := by ring
      _ ≤ t * (t ^ k * n.choose t) := Nat.mul_le_mul_left _ hih
      _ = t ^ (k + 1) * n.choose t := by rw [pow_succ]; ring

/- Double-counting lower bound: for `n ≥ 16`, with `t = √n`, `m = ⌊log₂ t⌋`,
`r = (m - 1) / 2`, `k = r + 2`, we have `t ^ k ≤ Erdos838.f n`. -/
private theorem sqrt_pow_le_f {n : ℕ} (hn : 16 ≤ n) :
    let t := Nat.sqrt n
    let m := Nat.log 2 t
    let k := (m - 1) / 2 + 2
    t ^ k ≤ Erdos838.f n := by
  classical
  intro t m k
  have ht4 : 4 ≤ t := Nat.le_sqrt.mpr (by omega)
  have ht_le_n : t ≤ n := Nat.sqrt_le_self n
  have hm2 : 2 ≤ m := Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 2 ≤ t)
  set r : ℕ := (m - 1) / 2
  have h2r_lt : 2 ^ (2 * r) < t := by
    have h2r_lt_m : 2 * r < m := by omega
    calc 2 ^ (2 * r) < 2 ^ m := Nat.pow_lt_pow_right (by norm_num) h2r_lt_m
      _ ≤ t := Nat.pow_log_le_self 2 (by omega)
  have hk_le_t : k ≤ t := by
    have h1 : 2 ^ (2 * r) < t := h2r_lt
    have h2 : 2 * r + 1 ≤ 2 ^ (2 * r) := by
      have : ∀ x : ℕ, x + 1 ≤ 2 ^ x := fun x ↦ Nat.succ_le_of_lt Nat.lt_two_pow_self
      exact this (2 * r)
    omega
  obtain ⟨P, hPcard, hPnt, hPm⟩ := Nat.sInf_mem (Chain838.f_adm_nonempty n)
  obtain ⟨s, hdx⟩ := Chain838.exists_distinct_x_shear P
  let Q : Finset ℝ² := P.image (Chain838.shearEquiv s)
  have hQcard : Q.card = n := by
    rw [Finset.card_image_of_injective _ (Chain838.shearEquiv s).injective, hPcard]
  have hQnt : NonTrilinear (Q : Set ℝ²) := by
    have hcoe : (Q : Set ℝ²) = Chain838.shearEquiv s '' (P : Set ℝ²) := by ext p; simp [Q]
    rw [hcoe]; exact (Chain838.shearEquiv_nonTrilinear s _).mpr hPnt
  have hQf : Erdos838.numConvexSubsets Q = Erdos838.f n := by
    rw [Chain838.numConvexSubsets_image_shearEquiv, hPm]; rfl
  let convexK : Finset (Finset ℝ²) :=
    Q.powerset.filter fun C ↦ C.card = k ∧ ConvexIndep (C : Set ℝ²)
  have hconvK_le : convexK.card ≤ Erdos838.f n := by
    rw [← hQf, Chain838.numConvexSubsets_eq_card_filter]
    exact Finset.card_le_card fun C hC ↦ by
      simp only [convexK, Finset.mem_filter] at hC ⊢
      exact ⟨hC.1, hC.2.2⟩
  -- For each `t`-subset `S ⊆ Q`, pick a convex `k`-subset `C ⊆ S`.
  have hpick : ∀ S ∈ Q.powersetCard t, ∃ C ∈ convexK, C ⊆ S := by
    intro S hS
    have hSQ : S ⊆ Q := (Finset.mem_powersetCard.mp hS).1
    have hScard : S.card = t := (Finset.mem_powersetCard.mp hS).2
    have hSdx : Chain838.IsDistinctX S := fun a ha b hb ↦ hdx a (hSQ ha) b (hSQ hb)
    have hSnt : NonTrilinear (S : Set ℝ²) := fun x hx y hy z hz ↦
      hQnt (Finset.mem_coe.mpr (hSQ (Finset.mem_coe.mp hx)))
           (Finset.mem_coe.mpr (hSQ (Finset.mem_coe.mp hy)))
           (Finset.mem_coe.mpr (hSQ (Finset.mem_coe.mp hz)))
    obtain ⟨C₀, hC₀S, hcap_or_cup, hC₀card⟩ :=
      Chain838.exists_cap_or_cup_of_two_pow hSdx hSnt (by rwa [hScard])
    obtain ⟨C, hCC₀, hCcard⟩ := Finset.exists_subset_card_eq hC₀card
    have hCS : C ⊆ S := hCC₀.trans hC₀S
    have hCdx : Chain838.IsDistinctX C := fun a ha b hb ↦ hSdx a (hCS ha) b (hCS hb)
    have hCci : ConvexIndep (C : Set ℝ²) := by
      rcases hcap_or_cup with hcap | hcup
      · exact Chain838.cap_convexIndep hCdx (isCap_subset hCC₀ hcap)
      · exact Chain838.cup_convexIndep hCdx (isCup_subset hCC₀ hcup)
    exact ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hCS.trans hSQ), hCcard, hCci⟩, hCS⟩
  have hdc : n.choose t ≤ convexK.card * (n - k).choose (t - k) := by
    have hleft : (Q.powersetCard t).card ≤
        ∑ C ∈ convexK, ((Q.powersetCard t).filter fun S ↦ C ⊆ S).card := by
      calc (Q.powersetCard t).card
          ≤ (convexK.biUnion fun C ↦ (Q.powersetCard t).filter fun S ↦ C ⊆ S).card := by
            refine Finset.card_le_card fun S hS ↦ ?_
            obtain ⟨C, hC, hCS⟩ := hpick S hS
            exact Finset.mem_biUnion.mpr ⟨C, hC, Finset.mem_filter.mpr ⟨hS, hCS⟩⟩
        _ ≤ ∑ C ∈ convexK, ((Q.powersetCard t).filter fun S ↦ C ⊆ S).card :=
            Finset.card_biUnion_le
    have hfiber : ∀ C ∈ convexK, ((Q.powersetCard t).filter fun S ↦ C ⊆ S).card ≤
        (n - k).choose (t - k) := by
      intro C hC
      have hCQ : C ⊆ Q := Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1
      have hCcard : C.card = k := (Finset.mem_filter.mp hC).2.1
      have hinj : ((Q.powersetCard t).filter fun S ↦ C ⊆ S).card ≤
          ((Q \ C).powersetCard (t - k)).card := by
        refine Finset.card_le_card_of_injOn (fun S ↦ S \ C) ?_ ?_
        · intro S hS
          have hS' := Finset.mem_filter.mp (Finset.mem_coe.mp hS)
          have hSQ := (Finset.mem_powersetCard.mp hS'.1).1
          have hSc := (Finset.mem_powersetCard.mp hS'.1).2
          have hcard_sdiff : (S \ C).card = t - k := by
            have := Finset.card_sdiff_add_card_eq_card hS'.2
            omega
          exact Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr
            ⟨Finset.sdiff_subset_sdiff hSQ Finset.Subset.rfl, hcard_sdiff⟩)
        · intro S₁ hS₁ S₂ hS₂ heq
          have hCS₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hS₁)).2
          have hCS₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hS₂)).2
          calc S₁ = (S₁ \ C) ∪ C := (Finset.sdiff_union_of_subset hCS₁).symm
            _ = (S₂ \ C) ∪ C := by dsimp only at heq; rw [heq]
            _ = S₂ := Finset.sdiff_union_of_subset hCS₂
      have hQC_card : (Q \ C).card = n - k := by
        have := Finset.card_sdiff_add_card_eq_card hCQ
        omega
      rw [Finset.card_powersetCard, hQC_card] at hinj
      exact hinj
    have hsum_le : ∑ C ∈ convexK, ((Q.powersetCard t).filter fun S ↦ C ⊆ S).card ≤
        convexK.card * (n - k).choose (t - k) := by
      calc ∑ C ∈ convexK, ((Q.powersetCard t).filter fun S ↦ C ⊆ S).card
          ≤ ∑ _C ∈ convexK, (n - k).choose (t - k) := Finset.sum_le_sum hfiber
        _ = convexK.card * (n - k).choose (t - k) := by rw [Finset.sum_const, smul_eq_mul]
    rw [Finset.card_powersetCard, hQcard] at hleft
    exact hleft.trans hsum_le
  have hratio : n ^ k ≤ t ^ k * Erdos838.f n := by
    have hpos : 0 < (n - k).choose (t - k) := Nat.choose_pos (by omega)
    have h1 : n ^ k * (n - k).choose (t - k) ≤
        (t ^ k * Erdos838.f n) * (n - k).choose (t - k) := by
      calc n ^ k * (n - k).choose (t - k)
          ≤ t ^ k * n.choose t := pow_mul_choose_le hk_le_t ht_le_n
        _ ≤ t ^ k * (convexK.card * (n - k).choose (t - k)) := Nat.mul_le_mul_left _ hdc
        _ ≤ t ^ k * (Erdos838.f n * (n - k).choose (t - k)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hconvK_le)
        _ = (t ^ k * Erdos838.f n) * (n - k).choose (t - k) := by ring
    exact Nat.le_of_mul_le_mul_right h1 hpos
  have ht_sq_le_n : t ^ 2 ≤ n := by rw [sq]; exact Nat.sqrt_le n
  have htk_mul : t ^ k * t ^ k ≤ t ^ k * Erdos838.f n := by
    calc t ^ k * t ^ k = (t ^ k) ^ 2 := (sq _).symm
      _ = (t ^ 2) ^ k := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ n ^ k := Nat.pow_le_pow_left ht_sq_le_n k
      _ ≤ t ^ k * Erdos838.f n := hratio
  exact Nat.le_of_mul_le_mul_left htk_mul (by positivity)

private theorem log2_f_lower_bound {n : ℕ} (hn : 16 ≤ n) :
    (Real.logb 2 (n : ℝ)) ^ 2 / 8 - Real.logb 2 (n : ℝ) / 4 ≤ Real.logb 2 (Erdos838.f n : ℝ) := by
  set t := Nat.sqrt n
  set m := Nat.log 2 t
  set k := (m - 1) / 2 + 2
  have ht4 : 4 ≤ t := Nat.le_sqrt.mpr (by omega)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hL_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
  have hlog_t : Real.logb 2 (n : ℝ) / 2 - 1 ≤ Real.logb 2 (t : ℝ) := by
    have hlt : n < (t + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt n
    have h2t : (n : ℝ) ≤ (2 * (t : ℝ)) ^ 2 := by
      have : n ≤ (2 * t) ^ 2 := hlt.le.trans (Nat.pow_le_pow_left (by omega) 2)
      exact_mod_cast this
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by exact_mod_cast (by omega : 0 < n)) h2t
    rw [Real.logb_pow, Real.logb_mul (by norm_num) ht_pos.ne',
        Real.logb_self_eq_one (by norm_num)] at h1
    push_cast at h1; linarith
  have hk_ge : Real.logb 2 (n : ℝ) / 4 ≤ (k : ℝ) := by
    have ht_lt : (t : ℝ) < (2 : ℝ) ^ (m + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) t
    have hlog_m : Real.logb 2 (t : ℝ) ≤ (m : ℝ) + 1 := by
      have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) ht_pos ht_lt.le
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h1
      push_cast at h1; linarith
    have h2k : m + 2 ≤ 2 * k := by dsimp only [k]; omega
    have h2k' : (m : ℝ) + 2 ≤ 2 * (k : ℝ) := by exact_mod_cast h2k
    linarith
  have hlog_t_nn : 0 ≤ Real.logb 2 (t : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ t))
  have htk : Real.logb 2 ((t ^ k : ℕ) : ℝ) ≤ Real.logb 2 (Erdos838.f n : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (by positivity : 0 < t ^ k))
      (by exact_mod_cast sqrt_pow_le_f hn)
  rw [Nat.cast_pow, Real.logb_pow] at htk
  have hL_ge4 : 4 ≤ Real.logb 2 (n : ℝ) := by
    calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ 4) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
      _ ≤ Real.logb 2 (n : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  have hprod : (Real.logb 2 (n : ℝ) / 4) * (Real.logb 2 (n : ℝ) / 2 - 1) ≤
      (k : ℝ) * Real.logb 2 (t : ℝ) := by
    have h1 : (Real.logb 2 (n : ℝ) / 4) * (Real.logb 2 (n : ℝ) / 2 - 1) ≤
        (k : ℝ) * (Real.logb 2 (n : ℝ) / 2 - 1) :=
      mul_le_mul_of_nonneg_right hk_ge (by linarith)
    have h2 : (k : ℝ) * (Real.logb 2 (n : ℝ) / 2 - 1) ≤ (k : ℝ) * Real.logb 2 (t : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_t (Nat.cast_nonneg k)
    linarith
  linarith [htk, hprod]


end Chain838

/- ## 有限公式

只需考虑按横坐标排序的三元染色。每个染色的可实现性是一个有限的实多项式
不等式系统的可行性问题。目标函数只用单色团数，两种颜色的团可以自由配对，
无需检查它们的并集是否构成凸多边形。-/

namespace Chain838

abbrev Painting (m : ℕ) := Fin m → Fin m → Fin m → Bool

variable {m : ℕ}

/-- 横坐标严格递增，三点行列式非零。-/
def Regular (p : Fin m → ℝ²) : Prop :=
  StrictMono (fun i ↦ p i 0) ∧
  ∀ i j k, i ≠ j → j ≠ k → i ≠ k → orient (p i) (p j) (p k) ≠ 0

noncomputable def paint (p : Fin m → ℝ²) : Painting m :=
  fun i j k ↦ decide (0 < orient (p i) (p j) (p k))

def MonoTriple (c : Painting m) (b : Bool) (S : Finset (Fin m)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i < j → j < k → c i j k = b

noncomputable def cliques (c : Painting m) (b : Bool) : ℕ :=
  open scoped Classical in
  (Finset.univ.powerset.filter fun S : Finset (Fin m) ↦ S.Nonempty ∧ MonoTriple c b S).card

noncomputable def scores (m : ℕ) : Finset ℕ :=
  open scoped Classical in
  (Finset.univ.filter fun c : Painting m ↦ ∃ p, Regular p ∧ paint p = c).image
    fun c ↦ cliques c false * cliques c true

theorem mem_scores {a : ℕ} : a ∈ scores m ↔
    ∃ p : Fin m → ℝ², Regular p ∧ cliques (paint p) false * cliques (paint p) true = a := by
  classical
  simp only [scores, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨p, hr, rfl⟩, ha⟩
    exact ⟨p, hr, ha⟩
  · rintro ⟨p, hr, ha⟩
    exact ⟨_, ⟨p, hr, rfl⟩, ha⟩

theorem scores_nonempty (m : ℕ) : (scores m).Nonempty := by
  let p : Fin m → ℝ² := fun i ↦ parabolaPt (i.val : ℝ)
  refine ⟨_, mem_scores.mpr ⟨p, ⟨?_, ?_⟩, rfl⟩⟩
  · intro i j hij
    exact Nat.cast_lt.mpr (Fin.lt_def.mp hij)
  · intro i j k hij hjk hik
    have hn : Function.Injective (fun t : Fin m ↦ (t.val : ℝ)) :=
      Nat.cast_injective.comp Fin.val_injective
    dsimp only [p]
    rw [orient_parabolaPt]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hn.ne hij.symm))
      (sub_ne_zero.mpr (hn.ne hik.symm))) (sub_ne_zero.mpr (hn.ne hjk.symm))

noncomputable def table (m : ℕ) : ℕ := (scores m).min' (scores_nonempty m)

theorem Regular.inj {p : Fin m → ℝ²} (hp : Regular p) : Function.Injective p :=
  fun _ _ h ↦ hp.1.injective (congrArg (fun z : ℝ² ↦ z 0) h)

theorem Regular.geometry {p : Fin m → ℝ²} (hp : Regular p) :
    NonTrilinear (↑(Finset.univ.image p) : Set ℝ²) ∧ IsDistinctX (Finset.univ.image p) := by
  constructor
  · intro a ha b hb c hc hab hbc hac
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hc
    exact not_collinear_of_orient_ne_zero (hp.2 i j k
      (fun h ↦ hab (congrArg p h)) (fun h ↦ hbc (congrArg p h)) (fun h ↦ hac (congrArg p h)))
  · intro a ha b hb h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    exact congrArg p (hp.1.injective h)

theorem sorted_points {P : Finset ℝ²} (hc : P.card = m)
    (ht : NonTrilinear (P : Set ℝ²)) (hx : IsDistinctX P) :
    ∃ p : Fin m → ℝ², Regular p ∧ Finset.univ.image p = P := by
  let X := P.image (fun z ↦ z 0)
  have hX : X.card = m :=
    (Finset.card_image_of_injOn (f := fun z : ℝ² ↦ z 0)
      (s := P) (fun a ha b hb ↦ hx a ha b hb)).trans hc
  have hpre (i : Fin m) : ∃ z ∈ P, z 0 = X.orderEmbOfFin hX i :=
    Finset.mem_image.mp (X.orderEmbOfFin_mem hX i)
  choose p hp he using hpre
  have hm : StrictMono (fun i ↦ p i 0) := by
    intro i j hij
    change p i 0 < p j 0
    rw [he, he]
    exact (X.orderEmbOfFin hX).strictMono hij
  have hi : Function.Injective p :=
    fun _ _ h ↦ hm.injective (congrArg (fun z : ℝ² ↦ z 0) h)
  refine ⟨p, ⟨hm, ?_⟩, ?_⟩
  · intro i j k hij hjk hik h
    exact ht (hp i) (hp j) (hp k) (hi.ne hij) (hi.ne hjk) (hi.ne hik)
      (collinear_of_orient_eq_zero h)
  · apply Finset.eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      exact hp i
    · simp [Finset.card_image_of_injective _ hi, hc]

theorem score_eq {p : Fin m → ℝ²} (hp : Regular p) :
    cliques (paint p) false * cliques (paint p) true =
    capCount (Finset.univ.image p) * cupCount (Finset.univ.image p) := by
  classical
  have step (b : Bool) (R : ℝ² → ℝ² → ℝ² → Prop)
      (hr : ∀ i j k, i < j → j < k → (paint p i j k = b ↔ R (p i) (p j) (p k))) :
      cliques (paint p) b =
        ((Finset.univ.image p).powerset.filter fun T ↦ T.Nonempty ∧
          ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x 0 < y 0 → y 0 < z 0 → R x y z).card := by
    rw [Finset.powerset_image, Finset.filter_image,
      Finset.card_image_of_injective _ (Finset.image_injective hp.inj)]
    unfold cliques
    congr 1
    apply Finset.filter_congr
    intro S _
    rw [Finset.image_nonempty]
    apply and_congr_right
    intro _
    constructor
    · intro h x hx y hy z hz hxy hyz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
      have hij := hp.1.lt_iff_lt.mp hxy
      have hjk := hp.1.lt_iff_lt.mp hyz
      exact (hr i j k hij hjk).mp (h i hi j hj k hk hij hjk)
    · intro h i hi j hj k hk hij hjk
      exact (hr i j k hij hjk).mpr (h _ (Finset.mem_image_of_mem p hi)
        _ (Finset.mem_image_of_mem p hj) _ (Finset.mem_image_of_mem p hk)
        (hp.1 hij) (hp.1 hjk))
  apply congrArg₂ Nat.mul
  · refine (step false (fun x y z ↦ orient x y z < 0) ?_).trans ?_
    · intro i j k hij hjk
      have hne := hp.2 i j k hij.ne hjk.ne (hij.trans hjk).ne
      simp [paint, le_iff_lt_or_eq, hne]
    · unfold capCount
      congr 1
      apply Finset.filter_congr
      intro S _
      rfl
  · refine (step true (fun x y z ↦ 0 < orient x y z) ?_).trans ?_
    · intro i j k _ _
      simp [paint]
    · unfold cupCount
      congr 1
      apply Finset.filter_congr
      intro S _
      rfl

theorem table_eq (m : ℕ) : table m = g m := by
  apply le_antisymm
  · obtain ⟨P, hc, ht, hx, he⟩ := Nat.sInf_mem (g_adm_nonempty m)
    obtain ⟨p, hp, rfl⟩ := sorted_points hc ht hx
    apply Finset.min'_le
    exact mem_scores.mpr ⟨p, hp, (score_eq hp).trans he⟩
  · obtain ⟨p, hp, he⟩ := mem_scores.mp (Finset.min'_mem (scores m) (scores_nonempty m))
    unfold table
    rw [← he, score_eq hp]
    exact g_le (by simp [Finset.card_image_of_injective _ hp.inj]) hp.geometry.1 hp.geometry.2

end Chain838

namespace Chain838

/- 用次线性个顶点计算主项。将规模恢复到 n 时至多倍增 √(log₂ n) 次，
   对数误差不超过 6 (log₂ n)^(3/2)。-/
noncomputable def sampleSize (n : ℕ) : ℕ :=
  (n - 1) / 2 ^ ⌊Real.sqrt (Real.logb 2 n)⌋₊ + 1

private theorem scale_limit :
    Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) atTop atTop :=
  (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop

private theorem scale_error :
    Tendsto (fun n : ℕ ↦
      (Real.logb 2 (g n : ℝ) - Real.logb 2 (g (sampleSize n) : ℝ)) /
        (Real.logb 2 (n : ℝ)) ^ 2) atTop (nhds 0) := by
  have lim : Tendsto (fun n : ℕ ↦ 6 / Real.sqrt (Real.logb 2 (n : ℝ))) atTop (nhds 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp scale_limit)).const_mul (6 : ℝ)
  have hb : ∀ᶠ n : ℕ in atTop,
      (Real.logb 2 (g n : ℝ) - Real.logb 2 (g (sampleSize n) : ℝ)) /
        (Real.logb 2 (n : ℝ)) ^ 2 ∈ Set.Icc 0 (6 / Real.sqrt (Real.logb 2 n)) := by
    filter_upwards [eventually_ge_atTop 1, scale_limit.eventually_ge_atTop 4] with n hn hL
    let L := Real.logb 2 (n : ℝ)
    let s := ⌊Real.sqrt L⌋₊
    let m := sampleSize n
    change 4 ≤ L at hL
    have hpos : 0 < L := by linarith
    have hm : 1 ≤ m := Nat.succ_pos _
    have hmn : m ≤ n := by
      change (n - 1) / 2 ^ s + 1 ≤ n
      have := Nat.div_le_self (n - 1) (2 ^ s)
      omega
    have hnm : n ≤ 2 ^ s * m := by
      have hh : n - 1 < 2 ^ s * ((n - 1) / 2 ^ s + 1) :=
        Nat.lt_mul_div_succ _ (by positivity)
      change n ≤ 2 ^ s * ((n - 1) / 2 ^ s + 1)
      omega
    have mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
        Real.logb 2 (g a : ℝ) ≤ Real.logb 2 (g b : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr (one_le_g ha))
        (Nat.cast_le.mpr (g_mono hab))
    refine ⟨div_nonneg (sub_nonneg.mpr (mono hm hmn)) (sq_nonneg _), ?_⟩
    have hs : (s : ℝ) ≤ Real.sqrt L := Nat.floor_le (Real.sqrt_nonneg _)
    have hsl : (s : ℝ) ≤ L := hs.trans (Real.sqrt_le_self_iff.mpr (.inr (by linarith)))
    have hml : Real.logb 2 (m : ℝ) ≤ L :=
      Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr hmn)
    have htot := (mono hn hnm).trans (double_iter s m hm)
    have hu : Real.logb 2 (g n : ℝ) - Real.logb 2 (g m : ℝ) ≤
        6 * Real.sqrt L * L := by
      calc
        _ ≤ 2 * (s : ℝ) * (Real.logb 2 (m : ℝ) + s + 2) := by linarith
        _ ≤ 2 * (s : ℝ) * (3 * L) := by
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ 2 * Real.sqrt L * (3 * L) := by gcongr
        _ = _ := by ring
    calc
      _ ≤ 6 * Real.sqrt L * L / L ^ 2 := div_le_div_of_nonneg_right hu (sq_nonneg L)
      _ = 6 / Real.sqrt L := by
        rw [div_eq_div_iff (by positivity) (by positivity)]
        linear_combination 6 * L * Real.sq_sqrt hpos.le
  exact squeeze_zero' (hb.mono fun _ h ↦ h.1) (hb.mono fun _ h ↦ h.2) lim

private theorem asymptotic :
    (fun n : ℕ ↦ Real.log (Erdos838.f n)) ~[atTop]
      (fun n ↦ Real.log (table (sampleSize n))) := by
  let F := fun n : ℕ ↦ Real.logb 2 (Erdos838.f n)
  let G := fun n : ℕ ↦ Real.logb 2 (g (sampleSize n))
  let B := fun n : ℕ ↦ (Real.logb 2 n) ^ 2
  have err : (G - F) =o[atTop] B := by
    apply isLittleO_of_tendsto'
    · filter_upwards [scale_limit.eventually_ge_atTop 4] with n h
      have hn : 0 < Real.logb 2 n := by linarith
      exact fun h0 ↦ ((sq_pos_of_pos hn).ne' h0).elim
    · have ht := log2_g_sub_log2_f_div_sq_tendsto_zero.sub scale_error
      rw [sub_zero] at ht
      refine ht.congr' (Eventually.of_forall fun n ↦ ?_)
      dsimp [F, G, B]
      ring
  have hlower : B =O[atTop] F := by
    refine isBigO_iff.mpr ⟨16, ?_⟩
    filter_upwards [eventually_ge_atTop 16, scale_limit.eventually_ge_atTop 4] with n hn hL
    have hf := log2_f_lower_bound hn
    have hb : B n ≤ 16 * F n := by
      dsimp [B, F]
      nlinarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ B n from sq_nonneg _)]
    exact hb.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  have he : G ~[atTop] F := err.trans_isBigO hlower
  have he' := he.symm.mul (IsEquivalent.refl (u := fun _ : ℕ ↦ Real.log 2))
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have conv (u : ℕ → ℕ) :
      (fun n ↦ Real.logb 2 (u n : ℝ)) * (fun _ ↦ Real.log 2) = fun n ↦ Real.log (u n) := by
    funext n
    exact div_mul_cancel₀ _ h2
  dsimp only [F, G] at he'
  rw [conv Erdos838.f, conv (fun n ↦ g (sampleSize n))] at he'
  simpa only [table_eq] using he'

end Chain838

/-- 对较小规模的可实现三元染色，取两色非空单色团数乘积的最小值，再取自然对数。-/
noncomputable def OMA.answer : ℕ → ℝ :=
  fun n ↦ Real.log (Chain838.table (Chain838.sampleSize n))

theorem OMA.solution : Erdos838.erdos_838.parts.i.answer = OMA.answer → type_of% @Erdos838.erdos_838.parts.i := by
  intro h
  rw [h]
  exact Chain838.asymptotic
