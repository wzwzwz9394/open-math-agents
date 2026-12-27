import OMAStatements.S_metric_tsp_subtour_lp_integrality_gap

/-!
# A unit-LP upper bound and cut certificates for the lower bound

Positive rescaling removes the denominator on the upper side. On the lower
side, an example only needs a feasible fractional point, a positive floor
across one proper cut, and a tour lower bound beating the desired multiple
of the point's cost. In particular no LP optimality or dual certificate is
required for the examples. The witnesses can depend on the target ratio.

This separates the two directions of the 4/3 conjecture in constant 75a
of teorth/optimizationproblems. The normalization is elementary homogeneity.
-/

namespace OMA.R_metric_tsp_subtour_lp_integrality_gap_R1

open OMA.S_metric_tsp_subtour_lp_integrality_gap

/-- Both infima scale even without assumptions on feasibility or attainment. -/
def H1 : Prop :=
  ∀ (n : ℕ) (c : Sym2 (Fin n) → ℝ) (a : ℝ), 0 ≤ a →
    sep n (fun e => a * c e) = a * sep n c ∧
    tsp n (fun e => a * c e) = a * tsp n c

/-- The outstanding upper estimate on the unit slice. -/
def H2 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ c : Sym2 (Fin n) → ℝ, IsMetricCost n c →
    sep n c = 1 → tsp n c ≤ 4 / 3

/-- Lower witnesses. The fractional point need not minimize the LP.
Only the edges of one nontrivial cut need a strictly positive floor. -/
def H3 : Prop :=
  ∀ b : ℝ, 1 < b → b < 4 / 3 →
    ∃ (n : ℕ), 3 ≤ n ∧ ∃ (c x : Sym2 (Fin n) → ℝ),
      IsMetricCost n c ∧ IsSubtourFeasible n x ∧
      (∃ (S : Finset (Fin n)) (δ : ℝ), S.Nonempty ∧ S ≠ Finset.univ ∧
        0 < δ ∧ ∀ e ∈ cut n S, δ ≤ c e) ∧
      b * (∑ e ∈ completeEdges n, c e * x e) < tsp n c

/-- Recover exactly the same set of ratios using only unit-LP costs. -/
theorem normalize (h : H1) :
    gapRatios = {r : ℝ | ∃ n : ℕ, 3 ≤ n ∧ ∃ c : Sym2 (Fin n) → ℝ,
      IsMetricCost n c ∧ sep n c = 1 ∧ r = tsp n c} := by
  ext r
  constructor
  · rintro ⟨n, hn, c, hc, hp, rfl⟩
    obtain ⟨hs, ht⟩ := h n c (sep n c)⁻¹ (inv_pos.mpr hp).le
    refine ⟨n, hn, fun e => (sep n c)⁻¹ * c e, ⟨?_, ?_⟩, ?_, ?_⟩
    · exact fun e he => mul_nonneg (inv_pos.mpr hp).le (hc.1 e he)
    · intro u v w huv hvw huw
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hc.2 u v w huv hvw huw) (inv_pos.mpr hp).le
    · exact hs.trans (inv_mul_cancel₀ hp.ne')
    · rw [ht, div_eq_mul_inv, mul_comm]
  · rintro ⟨n, hn, c, hc, hs, rfl⟩
    exact ⟨n, hn, c, hc, hs.symm ▸ zero_lt_one, by rw [hs, div_one]⟩

/-- Every feasible point spends at least twice the floor across the cut. -/
theorem cut_floor {n : ℕ} {c : Sym2 (Fin n) → ℝ} (hc : IsMetricCost n c)
    {S : Finset (Fin n)} {δ : ℝ} (hs : S.Nonempty) (hp : S ≠ Finset.univ)
    (hd : 0 < δ) (hf : ∀ e ∈ cut n S, δ ≤ c e)
    {y : Sym2 (Fin n) → ℝ} (hy : IsSubtourFeasible n y) :
    2 * δ ≤ ∑ e ∈ completeEdges n, c e * y e := by
  have sub : cut n S ⊆ completeEdges n := Finset.filter_subset _ _
  calc
    2 * δ ≤ (∑ e ∈ cut n S, y e) * δ :=
      mul_le_mul_of_nonneg_right (hy.2.1 S hs hp) hd.le
    _ = ∑ e ∈ cut n S, δ * y e := by rw [mul_comm, Finset.mul_sum]
    _ ≤ ∑ e ∈ cut n S, c e * y e :=
      Finset.sum_le_sum fun e he =>
        mul_le_mul_of_nonneg_right (hf e he) (hy.2.2 e (sub he))
    _ ≤ ∑ e ∈ completeEdges n, c e * y e :=
      Finset.sum_le_sum_of_subset_of_nonneg sub fun e he _ =>
        mul_nonneg (hc.1 e he) (hy.2.2 e he)

/-- Turn a feasible fractional witness into a ratio strictly above b. -/
theorem beat (h : H3) {b : ℝ} (hb : 1 < b) (hu : b < 4 / 3) :
    ∃ r ∈ gapRatios, b < r := by
  obtain ⟨n, hn, c, x, hc, hx, ⟨S, δ, hs, hp, hd, hf⟩, ht⟩ := h b hb hu
  let V : Set ℝ := {s | ∃ y : Sym2 (Fin n) → ℝ, IsSubtourFeasible n y ∧
    s = ∑ e ∈ completeEdges n, c e * y e}
  have hxV : (∑ e ∈ completeEdges n, c e * x e) ∈ V := ⟨x, hx, rfl⟩
  have floorV : 2 * δ ∈ lowerBounds V := by
    rintro _ ⟨y, hy, rfl⟩
    exact cut_floor hc hs hp hd hf hy
  have pos : 0 < sep n c :=
    lt_of_lt_of_le (mul_pos two_pos hd) (le_csInf ⟨_, hxV⟩ floorV)
  have ub : sep n c ≤ ∑ e ∈ completeEdges n, c e * x e :=
    csInf_le ⟨_, floorV⟩ hxV
  refine ⟨_, ⟨n, hn, c, hc, pos, rfl⟩, (lt_div_iff₀ pos).mpr ?_⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ub (zero_le_one.trans hb.le)) ht

theorem main : H1 → H2 → H3 → type_of% @OMA.S_metric_tsp_subtour_lp_integrality_gap.main := by
  intro h1 h2 h3
  constructor
  · intro r hr
    rw [normalize h1] at hr
    obtain ⟨n, hn, c, hc, hs, rfl⟩ := hr
    exact h2 n hn c hc hs
  · intro u hu
    by_contra! h
    obtain ⟨b, hb, htop⟩ := exists_between (max_lt (by norm_num : (1 : ℝ) < 4 / 3) h)
    obtain ⟨r, hr, hbr⟩ := beat h3 (lt_of_le_of_lt (le_max_left _ _) hb) htop
    exact (not_lt_of_ge (hu hr)) (lt_trans (lt_of_le_of_lt (le_max_right _ _) hb) hbr)

end OMA.R_metric_tsp_subtour_lp_integrality_gap_R1
