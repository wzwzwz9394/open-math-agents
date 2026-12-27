import OMAReductions.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1
import Mathlib

/-!
Fejer means of the centered indicator function of a short arc. The sup bound uses the monotone primitive
of the Fejer kernel, and the square sum bound is a telescoping estimate.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4

open scoped InnerProductSpace ComplexOrder BigOperators
open Complex ContinuousLinearMap

noncomputable section

private lemma fejer_nonneg (m : ℕ) (t : ℝ) :
    (m : ℝ) + ∑ l ∈ Finset.range m, 2 * ((m : ℝ) - ((l : ℝ) + 1)) * Real.cos (((l : ℝ) + 1) * t) =
      (∑ j ∈ Finset.range m, Real.cos ((j : ℝ) * t)) ^ 2 +
        (∑ j ∈ Finset.range m, Real.sin ((j : ℝ) * t)) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : ∑ l ∈ Finset.range m, Real.cos (((l : ℝ) + 1) * t) =
        ∑ j ∈ Finset.range m, (Real.cos ((j : ℝ) * t) * Real.cos ((m : ℝ) * t) +
          Real.sin ((j : ℝ) * t) * Real.sin ((m : ℝ) * t)) := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      have e1 : ((m - 1 - j : ℕ) : ℝ) = (m : ℝ) - 1 - j := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
      rw [e1, show ((m : ℝ) - 1 - j + 1) * t = (m : ℝ) * t - (j : ℝ) * t by ring, Real.cos_sub]
      ring
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at h1
    have h2 := Real.sin_sq_add_cos_sq ((m : ℝ) * t)
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun j : ℕ => Real.cos ((j : ℝ) * t)),
      Finset.sum_range_succ (fun j : ℕ => Real.sin ((j : ℝ) * t))]
    have h3 : ∑ l ∈ Finset.range m,
        2 * (((m + 1 : ℕ) : ℝ) - ((l : ℝ) + 1)) * Real.cos (((l : ℝ) + 1) * t) =
        ∑ l ∈ Finset.range m, 2 * ((m : ℝ) - ((l : ℝ) + 1)) * Real.cos (((l : ℝ) + 1) * t) +
          2 * ∑ l ∈ Finset.range m, Real.cos (((l : ℝ) + 1) * t) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      push_cast; ring
    rw [h3, h1]
    push_cast
    linear_combination ih + (-1 : ℝ) * h2

private lemma fejer_sup (m : ℕ) (hm : 0 < m) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (θ : ℝ) :
    |∑ l ∈ Finset.range m, 2 * ((1 - ((l : ℝ) + 1) / m) *
      (Real.sin (((l : ℝ) + 1) * a) / (Real.pi * ((l : ℝ) + 1)))) *
        Real.cos (((l : ℝ) + 1) * θ)| ≤ 1 := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set S := ∑ l ∈ Finset.range m, 2 * ((1 - ((l : ℝ) + 1) / m) *
      (Real.sin (((l : ℝ) + 1) * a) / (Real.pi * ((l : ℝ) + 1)))) *
        Real.cos (((l : ℝ) + 1) * θ) with hS
  let Φ : ℝ → ℝ := fun t => t + ∑ l ∈ Finset.range m,
    2 * (1 - ((l : ℝ) + 1) / m) * (Real.sin (((l : ℝ) + 1) * t) / ((l : ℝ) + 1))
  have hder : ∀ t, HasDerivAt Φ (1 + ∑ l ∈ Finset.range m,
      2 * (1 - ((l : ℝ) + 1) / m) * Real.cos (((l : ℝ) + 1) * t)) t := by
    intro t
    refine (hasDerivAt_id t).add (HasDerivAt.fun_sum fun l _ => ?_)
    refine HasDerivAt.const_mul _ ?_
    have hl : ((l : ℝ) + 1) ≠ 0 := by positivity
    have h1 := (((hasDerivAt_id t).const_mul ((l : ℝ) + 1)).sin).div_const ((l : ℝ) + 1)
    convert h1 using 1
    simp only [id, mul_one]
    field_simp
    try rfl
  have hmono : Monotone Φ := by
    refine monotone_of_deriv_nonneg (fun t => (hder t).differentiableAt) fun t => ?_
    rw [(hder t).deriv]
    have h1 := fejer_nonneg m t
    have h2 : 1 + ∑ l ∈ Finset.range m,
        2 * (1 - ((l : ℝ) + 1) / m) * Real.cos (((l : ℝ) + 1) * t) =
        ((m : ℝ) + ∑ l ∈ Finset.range m,
          2 * ((m : ℝ) - ((l : ℝ) + 1)) * Real.cos (((l : ℝ) + 1) * t)) / m := by
      rw [add_div, div_self hmR.ne', Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      field_simp
    rw [h2, h1]; positivity
  have hper : ∀ t, Φ (t + 2 * Real.pi) = Φ t + 2 * Real.pi := by
    intro t
    have h1 : ∀ l : ℕ, Real.sin (((l : ℝ) + 1) * (t + 2 * Real.pi)) =
        Real.sin (((l : ℝ) + 1) * t) := by
      intro l
      have := Real.sin_add_nat_mul_two_pi (((l : ℝ) + 1) * t) (l + 1)
      rw [← this]; congr 1; push_cast; ring
    simp only [Φ, h1]; ring
  have hdiff : Φ (θ + a) - Φ (θ - a) = 2 * a + 2 * Real.pi * S := by
    have h1 : ∀ l : ℕ, Real.sin (((l : ℝ) + 1) * (θ + a)) - Real.sin (((l : ℝ) + 1) * (θ - a)) =
        2 * Real.sin (((l : ℝ) + 1) * a) * Real.cos (((l : ℝ) + 1) * θ) := by
      intro l
      rw [mul_add, mul_sub, Real.sin_add, Real.sin_sub]; ring
    have h2 : Φ (θ + a) - Φ (θ - a) = 2 * a + ∑ l ∈ Finset.range m,
        2 * (1 - ((l : ℝ) + 1) / m) * ((Real.sin (((l : ℝ) + 1) * (θ + a)) -
          Real.sin (((l : ℝ) + 1) * (θ - a))) / ((l : ℝ) + 1)) := by
      have : ∀ l : ℕ, 2 * (1 - ((l : ℝ) + 1) / m) * ((Real.sin (((l : ℝ) + 1) * (θ + a)) -
          Real.sin (((l : ℝ) + 1) * (θ - a))) / ((l : ℝ) + 1)) =
          2 * (1 - ((l : ℝ) + 1) / m) * (Real.sin (((l : ℝ) + 1) * (θ + a)) / ((l : ℝ) + 1)) -
          2 * (1 - ((l : ℝ) + 1) / m) * (Real.sin (((l : ℝ) + 1) * (θ - a)) / ((l : ℝ) + 1)) := by
        intro l; ring
      simp_rw [this]
      rw [Finset.sum_sub_distrib]
      simp only [Φ]; ring
    rw [h2, hS, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [h1]
    have hl : ((l : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  have hlow : 0 ≤ Φ (θ + a) - Φ (θ - a) := sub_nonneg.mpr (hmono (by linarith))
  have hup : Φ (θ + a) - Φ (θ - a) ≤ 2 * Real.pi := by
    have h1 := hmono (show θ + a ≤ (θ - a) + 2 * Real.pi by linarith)
    rw [hper] at h1; linarith
  rw [hdiff] at hlow hup
  rw [abs_le]
  constructor
  · by_contra hc
    push_neg at hc
    nlinarith
  · by_contra hc
    push_neg at hc
    nlinarith

private lemma l2_bound (N : ℕ) (hN : 2 ≤ N) (m : ℕ) (c : ℕ → ℝ)
    (hc : ∀ l, |c l| ≤ |Real.sin (((l : ℝ) + 1) / (2 * N)) / (Real.pi * ((l : ℝ) + 1))|) :
    ∑ l ∈ Finset.range m, 2 * c l ^ 2 ≤ 2 / (N : ℝ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hpi3 := Real.pi_gt_three
  have hterm : ∀ l : ℕ, 2 * c l ^ 2 ≤
      (2 / ((l : ℝ) + 2 * N) - 2 / (((l + 1 : ℕ) : ℝ) + 2 * N)) := by
    intro l
    have hl : (0 : ℝ) < (l : ℝ) + 1 := by positivity
    set x := (l : ℝ) + 1 with hx
    set b := (2 : ℝ) * N with hb
    have hb0 : 0 < b := by positivity
    have h1 : c l ^ 2 ≤ (Real.sin (x / b) / (Real.pi * x)) ^ 2 := sq_le_sq.mpr (hc l)
    have hs1 : Real.sin (x / b) ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq (x / b), sq_nonneg (Real.cos (x / b))]
    have hs2 : Real.sin (x / b) ^ 2 ≤ (x / b) ^ 2 := by
      have h5 := Real.abs_sin_le_abs (x := x / b)
      exact sq_le_sq.mpr h5
    have h2 : Real.sin (x / b) ^ 2 * (x + b) ^ 2 ≤ 4 * x ^ 2 := by
      rcases le_total x b with h | h
      · calc Real.sin (x / b) ^ 2 * (x + b) ^ 2 ≤ (x / b) ^ 2 * (2 * b) ^ 2 := by
              gcongr; linarith
          _ = 4 * x ^ 2 := by field_simp; ring
      · calc Real.sin (x / b) ^ 2 * (x + b) ^ 2 ≤ 1 * (2 * x) ^ 2 := by
              gcongr; linarith
          _ = 4 * x ^ 2 := by ring
    have h3 : (Real.sin (x / b) / (Real.pi * x)) ^ 2 ≤ 1 / (x + b) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_pow]
      have : 4 * x ^ 2 ≤ Real.pi ^ 2 * x ^ 2 := by gcongr; nlinarith
      linarith
    have h4 : 2 / ((l : ℝ) + b) - 2 / (((l + 1 : ℕ) : ℝ) + b) =
        2 / (((l : ℝ) + b) * (x + b)) := by
      rw [hx]; push_cast; field_simp; ring
    rw [h4]
    calc 2 * c l ^ 2 ≤ 2 * (1 / (x + b) ^ 2) := by linarith [h1.trans h3]
      _ = 2 / ((x + b) * (x + b)) := by ring
      _ ≤ 2 / (((l : ℝ) + b) * (x + b)) := by gcongr; linarith
  refine (Finset.sum_le_sum fun l _ => hterm l).trans ?_
  have := Finset.sum_range_sub' (fun l : ℕ => 2 / ((l : ℝ) + 2 * N)) m
  rw [this]
  have h6 : 0 ≤ 2 / ((m : ℝ) + 2 * N) := by positivity
  have h7 : 2 / (((0 : ℕ) : ℝ) + 2 * N) ≤ 2 / (N : ℝ) := by
    push_cast; rw [zero_add]; gcongr; linarith
  linarith

private theorem fejer_main : ∀ (N : ℕ), 2 ≤ N → ∀ (M : ℕ) (ε : ℝ), 0 < ε →
    ∃ (m : ℕ) (c : ℕ → ℝ), M ≤ m ∧
    (∀ θ : ℝ, |∑ l ∈ Finset.range m, 2 * c l * Real.cos (((l : ℝ) + 1) * θ)| ≤ 1) ∧
    ∑ l ∈ Finset.range m, 2 * c l ^ 2 ≤ 2 / (N : ℝ) ∧
    ∀ l < M, |c l - Real.sin (((l : ℝ) + 1) / (2 * N)) / (Real.pi * ((l : ℝ) + 1))| ≤ ε := by
  intro N hN M ε hε
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hpi3 := Real.pi_gt_three
  obtain ⟨n, hn⟩ := exists_nat_gt (M / ε)
  set m := M + n + 1 with hm
  have hmR : (0 : ℝ) < m := by rw [hm]; positivity
  have hmε : (M : ℝ) ≤ ε * m := by
    rw [div_lt_iff₀ hε] at hn
    have : (n : ℝ) ≤ m := by rw [hm]; push_cast; linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
    nlinarith
  set g : ℕ → ℝ := fun l => Real.sin (((l : ℝ) + 1) / (2 * N)) / (Real.pi * ((l : ℝ) + 1)) with hg
  have hg1 : ∀ l, |g l| ≤ 1 := by
    intro l
    have hl : (1 : ℝ) ≤ (l : ℝ) + 1 := by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
    rw [hg]
    simp only
    rw [abs_div, div_le_one (by positivity)]
    refine (Real.abs_sin_le_one _).trans ?_
    rw [abs_of_pos (by positivity)]
    nlinarith
  refine ⟨m, fun l => if l < m then (1 - ((l : ℝ) + 1) / m) * g l else 0, by omega, ?_, ?_, ?_⟩
  · intro θ
    have h1 := fejer_sup m (by omega) (1 / (2 * N)) (by positivity)
      (by rw [div_le_one (by positivity)]; linarith) θ
    refine le_of_eq_of_le ?_ h1
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    simp only [if_pos (Finset.mem_range.mp hl), hg, mul_one_div]
  · refine l2_bound N hN m _ fun l => ?_
    split_ifs with hl
    · rw [abs_mul]
      have h2 : ((l : ℝ) + 1) / m ≤ 1 := by
        rw [div_le_one hmR]; exact_mod_cast hl
      have h3 : 0 ≤ ((l : ℝ) + 1) / m := by positivity
      refine mul_le_of_le_one_left (abs_nonneg _) ?_
      rw [abs_le]; constructor <;> linarith
    · rw [abs_zero]; exact abs_nonneg _
  · intro l hl
    change |(if l < m then (1 - ((l : ℝ) + 1) / m) * g l else 0) - g l| ≤ ε
    rw [if_pos (by omega)]
    have h1 : (1 - ((l : ℝ) + 1) / m) * g l - g l = -(((l : ℝ) + 1) / m * g l) := by ring
    rw [h1, abs_neg, abs_mul, abs_of_nonneg (by positivity)]
    have h2 : ((l : ℝ) + 1) / m ≤ ε := by
      rw [div_le_iff₀ hmR]
      have : (l : ℝ) + 1 ≤ M := by exact_mod_cast hl
      linarith
    calc _ ≤ ((l : ℝ) + 1) / m * 1 := by gcongr; exact hg1 l
      _ ≤ ε := by linarith


end

end OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4

open scoped InnerProductSpace ComplexOrder BigOperators in
theorem OMA.solution : OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1.H4 := by
  unfold OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1.H4
  exact OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4.fejer_main
