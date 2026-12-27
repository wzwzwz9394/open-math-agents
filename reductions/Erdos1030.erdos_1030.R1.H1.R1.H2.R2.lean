import OMAReductions.R_Erdos1030_erdos_1030_R1_H1_R1

-- Reduction Erdos1030.erdos_1030.R1.H1.R1.H2.R2 of step Erdos1030.erdos_1030.R1.H1.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos1030_erdos_1030_R1_H1_R1_H2_R2

open SimpleGraph Finset
open OMA.R_Erdos1030_erdos_1030_R1 (forcesClique_choose_offdiag le_classicalRamsey_diag)
/-
# A reciprocal Cesàro criterion for the adjacent Ramsey ratios

Write u(n) = R(n,n) / R(n+1,n). The two hypotheses ask separately about
prefix averages and about the comparison of a single value with two nearby
averages. Neither asks for the value of a limit of individual ratios.

Inverting a convergence assertion for u would be invalid if its limit were zero.
We rule this out unconditionally. The diagonal Ramsey bounds and the tangent
inequality for log give 4 ∑ i < n, u(i) ≥ n - 1 - log 4 for every positive n.
Consequently every Cesàro limit here is at least 1/4.
-/

/-- Linear asymptotics of prefix sums of the bounded reciprocals. -/
def H1 : Prop :=
  let u := fun i : ℕ => (classicalRamsey i i : ℝ) / (classicalRamsey (i+1) i : ℝ)
  ∃ L : ℝ, ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ n : ℕ, K ≤ n →
    |(∑ i ∈ range n, u i) - n * L| ≤ ε * n

/-- One-sided local comparisons. The two windows can be chosen separately
at each index, with lengths at least a fixed positive fraction of that index.
No bound on any individual difference inside the windows is required. -/
def H2 : Prop :=
  let u := fun i : ℕ => (classicalRamsey i i : ℝ) / (classicalRamsey (i+1) i : ℝ)
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ n : ℕ, K ≤ n →
    ∃ a b : ℕ, a + a ≥ n ∧ a ≤ n ∧ n ≤ b ∧ b ≤ n + n ∧
      c * n ≤ (n : ℝ) - a ∧ c * n ≤ (b : ℝ) - n ∧
      (∑ i ∈ Ico a n, u i) ≤ ((n : ℝ) - a) * (u n + ε) ∧
      ((b : ℝ) - n) * (u n - ε) ≤ ∑ i ∈ Ico n b, u i

lemma force_at (k l : ℕ) :
    ∀ G : SimpleGraph (Fin (classicalRamsey k l)), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree l) := by
  have heq : classicalRamsey k l = sInf {m | ∀ G : SimpleGraph (Fin m),
      ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree l)} := by
    simp only [classicalRamsey, graphRamsey, not_and_or, not_cliqueFree_iff_top_isContained]
  rw [heq]
  exact Nat.sInf_mem (s := {m | ∀ G : SimpleGraph (Fin m),
    ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree l)}) ⟨_, forcesClique_choose_offdiag k l⟩

lemma ramsey_le {k l n : ℕ}
    (h : ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree l)) :
    classicalRamsey k l ≤ n := by
  simp only [not_and_or, not_cliqueFree_iff_top_isContained] at h
  exact Nat.sInf_le (s := {m | ∀ C : SimpleGraph (Fin m),
    (completeGraph (Fin k)).IsContained C ∨ (completeGraph (Fin l)).IsContained Cᶜ}) h

lemma sandwich (k : ℕ) : classicalRamsey k k ≤ classicalRamsey (k+1) k ∧
    classicalRamsey (k+1) k ≤ classicalRamsey (k+1) (k+1) := by
  constructor
  · apply ramsey_le
    intro G h
    exact force_at (k+1) k G ⟨h.1.mono (Nat.le_succ k), h.2⟩
  · apply ramsey_le
    intro G h
    exact force_at (k+1) (k+1) G ⟨h.1, h.2.mono (Nat.le_succ k)⟩

lemma diag_upper (k : ℕ) : classicalRamsey k k ≤ 4 ^ k := by
  calc
    _ ≤ (k+k).choose k := ramsey_le (forcesClique_choose_offdiag k k)
    _ ≤ 2 ^ (k+k) := Nat.choose_le_two_pow _ _
    _ = 4 ^ k := by rw [← two_mul, pow_mul]; rfl

lemma log_step (k : ℕ) (hk : 1 ≤ k) :
    1 + Real.log 4 + Real.log (classicalRamsey k k : ℝ) -
      Real.log (classicalRamsey (k+1) (k+1) : ℝ) ≤
    4 * ((classicalRamsey k k : ℝ) / (classicalRamsey (k+1) k : ℝ)) := by
  have hd : 0 < (classicalRamsey k k : ℝ) := by
    exact Nat.cast_pos.mpr (hk.trans (le_classicalRamsey_diag hk) : 1 ≤ classicalRamsey k k)
  have hab : (classicalRamsey k k : ℝ) ≤ (classicalRamsey (k+1) k : ℝ) := by
    exact_mod_cast (sandwich k).1
  have hb := hd.trans_le hab
  have hinc : (classicalRamsey (k+1) k : ℝ) ≤ (classicalRamsey (k+1) (k+1) : ℝ) := by
    exact_mod_cast (sandwich k).2
  have h := Real.log_le_sub_one_of_pos
    (show 0 < 4 * ((classicalRamsey k k : ℝ) / (classicalRamsey (k+1) k : ℝ)) by positivity)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_div hd.ne' hb.ne'] at h
  linarith only [h, Real.log_le_log hb hinc]

lemma prefix_lower (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) - 1 - Real.log 4 ≤
      4 * ∑ i ∈ range n, (classicalRamsey i i : ℝ) / (classicalRamsey (i+1) i : ℝ) := by
  have ht : (n : ℝ) - 1 + (n - 1 : ℝ) * Real.log 4 - Real.log (classicalRamsey n n : ℝ) ≤
      4 * ∑ i ∈ range n, (classicalRamsey i i : ℝ) / (classicalRamsey (i+1) i : ℝ) := by
    induction n, hn using Nat.le_induction with
    | base =>
      have h : 1 ≤ (classicalRamsey 1 1 : ℝ) := by
        exact_mod_cast le_classicalRamsey_diag (k := 1) le_rfl
      have hp := Real.log_nonneg h
      simp only [Nat.cast_one, sub_self, zero_mul, add_zero, zero_sub]
      exact (neg_nonpos.mpr hp).trans (by positivity)
    | succ k hk ih =>
      rw [sum_range_succ, Nat.cast_succ]
      linarith only [ih, log_step k hk]
  have hp : 0 < (classicalRamsey n n : ℝ) := by
    exact Nat.cast_pos.mpr (hn.trans (le_classicalRamsey_diag hn) : 1 ≤ classicalRamsey n n)
  have hu := Real.log_le_log hp (show (classicalRamsey n n : ℝ) ≤ 4 ^ n by
    exact_mod_cast diag_upper n)
  rw [Real.log_pow] at hu
  linarith only [ht, hu]

lemma avg_positive (u : ℕ → ℝ) (L : ℝ)
    (hlower : ∀ n : ℕ, 1 ≤ n → (n : ℝ) - 1 - Real.log 4 ≤ 4 * ∑ i ∈ range n, u i)
    (hmean : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ n : ℕ, K ≤ n →
      |(∑ i ∈ range n, u i) - n * L| ≤ ε * n) :
    1 / 4 ≤ L := by
  by_contra! h
  let e := (1 / 4 - L) / 2
  have he : 0 < e := by unfold e; linarith
  obtain ⟨K, hK⟩ := hmean e he
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 + Real.log 4) / (4 * e))
  let n := K + N + 1
  have hn : (1 + Real.log 4) / (4 * e) < n := by
    exact hN.trans_le (Nat.cast_le.mpr (show N ≤ n by unfold n; omega))
  have hbig := (div_lt_iff₀ (by positivity : 0 < 4 * e)).mp hn
  have hupper := (abs_le.mp (hK n (by unfold n; omega))).2
  unfold e at hbig hupper
  linarith only [hbig, hupper, hlower n (by unfold n; omega)]

lemma window_estimate (u : ℕ → ℝ) (L ε c : ℝ) (he : 0 < ε) (hc : 0 < c)
    (n a b : ℕ) (hn : 0 < n) (ha : a ≤ n) (hb : n ≤ b) (hbn : b ≤ n + n)
    (hleft : c * n ≤ (n : ℝ) - a) (hright : c * n ≤ (b : ℝ) - n)
    (hl : (∑ i ∈ Ico a n, u i) ≤ ((n : ℝ) - a) * (u n + ε / 2))
    (hr : ((b : ℝ) - n) * (u n - ε / 2) ≤ ∑ i ∈ Ico n b, u i)
    (hmean : ∀ j : ℕ, a ≤ j → |(∑ i ∈ range j, u i) - j * L| ≤ ε * c / 8 * j) :
    |u n - L| ≤ ε := by
  have hmn := abs_le.mp (hmean n ha)
  have hma := abs_le.mp (hmean a le_rfl)
  have hmb := abs_le.mp (hmean b (ha.trans hb))
  have hcn : 0 < c * n := by positivity
  have h1 : ε * c / 8 * a ≤ ε * c / 8 * n :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ha) (by positivity)
  have h2 : ε * c / 8 * b ≤ ε * c / 8 * (n + n : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hbn) (by positivity)
  rw [sum_Ico_eq_sub u ha] at hl
  rw [sum_Ico_eq_sub u hb] at hr
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_left _ (hcn.trans_le hleft)
    linarith only [hl, hma.2, hmn.1, h1, mul_le_mul_of_nonneg_left hleft he.le,
      mul_pos he hcn]
  · apply le_of_mul_le_mul_left _ (hcn.trans_le hright)
    linarith only [hr, hmb.2, hmn.1, h2, mul_le_mul_of_nonneg_left hright he.le,
      mul_pos he hcn]

lemma inverse_compare {x y L δ : ℝ} (hL : 1/4 ≤ L) (hd : 0 < δ)
    (hx : |x - L| ≤ min (1/8) (δ/128)) (hy : |y - L| ≤ min (1/8) (δ/128)) :
    1 / y ≤ 1 / x + δ := by
  have hx' : 1/8 ≤ x := by linarith [(abs_le.mp (le_min_iff.mp hx).1).1]
  have hy' : 1/8 ≤ y := by linarith [(abs_le.mp (le_min_iff.mp hy).1).1]
  have hxy : 1/8 * (1/8 : ℝ) ≤ x * y :=
    mul_le_mul hx' hy' (by norm_num) (by linarith)
  apply le_of_mul_le_mul_left _ (show 0 < x * y from lt_of_lt_of_le (by norm_num) hxy)
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  rw [mul_add, show x*y * (1/y) = x by field_simp,
    show x*y * (1/x) = y by field_simp]
  linarith only [mul_le_mul_of_nonneg_right hxy hd.le, (abs_le.mp (le_min_iff.mp hx).2).2,
    (abs_le.mp (le_min_iff.mp hy).2).1]

theorem main : H1 → H2 → OMA.R_Erdos1030_erdos_1030_R1_H1_R1.H2 := by
  intro h1 h2 δ hd
  let u := fun i : ℕ => (classicalRamsey i i : ℝ) / (classicalRamsey (i+1) i : ℝ)
  obtain ⟨L, hmean⟩ := h1
  have hL := avg_positive u L prefix_lower hmean
  let ε : ℝ := min (1/8) (δ/128)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨c, hc, K, hK⟩ := h2 (ε / 2) (half_pos he)
  obtain ⟨M, hM⟩ := hmean (ε * c / 8) (by positivity)
  have close (n : ℕ) (hn : K + M + M + 1 ≤ n) : |u n - L| ≤ ε := by
    obtain ⟨a, b, ha2, ha, hb, hb2, hw, hv, hl, hr⟩ := hK n (by omega)
    exact window_estimate u L ε c he hc n a b (by omega) ha hb hb2 hw hv hl hr
      (fun j hj => hM j (by omega))
  refine ⟨K + M + M + 1, ?_⟩
  intro k m hk hkm
  have hf := inverse_compare hL hd (close k hk) (close m (hk.trans hkm))
  simpa only [u, one_div, inv_div] using hf

end OMA.R_Erdos1030_erdos_1030_R1_H1_R1_H2_R2
