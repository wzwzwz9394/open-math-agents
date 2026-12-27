import OMAReductions.R_mo_454107_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Markov-Lukacs SOS and Even-Odd Laguerre Eigenfunction Reduction of
mo-454107.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3

We decouple OMA.R_mo_454107_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 into three clean pieces:
- H1: Markov-Lukacs half-line sum-of-squares theorem for univariate real polynomials.
- H2: Exact algebraic Laguerre-to-monomial binomial inversion and dual transform.
- H3: Existence of uniformly (k+1)^4-bounded finite-degree even/odd Laguerre Fourier
      eigenfunction pairs (a, b) satisfying the planar Cohn-Elkies sign constraints
      at threshold 4 * pi / sqrt(3).
-/

namespace OMA.R_mo_454107_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

open Real

private lemma laguerre_zero (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * (0 : ℝ) ^ j / (Nat.factorial j : ℝ)) = 1 := by
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [zero_pow hj]
  · simp

private lemma sum_monomial_zero (N : ℕ) (p : ℕ → ℝ) :
    (∑ m ∈ Finset.range (N + 1), p m * (0 : ℝ) ^ m) = p 0 := by
  rw [Finset.sum_eq_single 0]
  · simp
  · intro m _ hm
    simp [zero_pow hm]
  · simp

private lemma sum_range_two_mul (f : ℕ → ℝ) :
    ∀ m : ℕ, (∑ k ∈ Finset.range (2 * m), f k) =
      ∑ j ∈ Finset.range m, (f (2 * j) + f (2 * j + 1))
  | 0 => by simp
  | m + 1 => by
      have h2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
      rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        sum_range_two_mul f m]
      ring

private noncomputable def laguerreHalfPoly (m : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (m + 1),
    Polynomial.C
      ((-1 : ℝ) ^ j * (Nat.choose m j : ℝ) / ((Nat.factorial j : ℝ) * (2 : ℝ) ^ j)) *
      Polynomial.X ^ j

private lemma eval_laguerreHalfPoly (m : ℕ) (u : ℝ) :
    (laguerreHalfPoly m).eval u =
      ∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ j * (Nat.choose m j : ℝ) * (u / 2) ^ j / (Nat.factorial j : ℝ) := by
  unfold laguerreHalfPoly
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [div_pow]
  have h2ne : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
  have hfne : (Nat.factorial j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  field_simp [h2ne, hfne]

/-- H1: Markov-Lukacs half-line sum-of-squares theorem for univariate real polynomials. -/
def H1 : Prop :=
  ∀ (a : ℝ) (R : Polynomial ℝ),
    (∀ u : ℝ, a ≤ u → 0 ≤ R.eval u) →
    ∃ A1 A2 B1 B2 : Polynomial ℝ,
      ∀ u : ℝ, R.eval u =
        (A1.eval u) ^ 2 + (A2.eval u) ^ 2 +
          (u - a) * ((B1.eval u) ^ 2 + (B2.eval u) ^ 2)

/-- H2: Exact Laguerre-to-monomial binomial inversion and dual Laguerre identity. -/
def H2 : Prop :=
  let L : ℕ → ℝ → ℝ := fun k u =>
    ∑ j ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * u ^ j / (Nat.factorial j : ℝ)
  ∀ (N : ℕ) (c : ℕ → ℝ),
    let p : ℕ → ℝ := fun m =>
      (-1 : ℝ) ^ m / (Nat.factorial m : ℝ) *
        ∑ k ∈ Finset.Icc m N, (Nat.choose k m : ℝ) * c k
    (∀ k ∈ Finset.range (N + 1),
      (∑ m ∈ Finset.Icc k N, (Nat.factorial m : ℝ) * (Nat.choose m k : ℝ) * p m) =
        (-1 : ℝ) ^ k * c k) ∧
    (∀ u : ℝ,
      (∑ m ∈ Finset.range (N + 1), p m * u ^ m) =
        ∑ k ∈ Finset.range (N + 1), c k * L k u) ∧
    (∀ u : ℝ,
      (∑ m ∈ Finset.range (N + 1),
        p m * (Nat.factorial m : ℝ) * (2 : ℝ) ^ m * L m (u / 2)) =
        ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * c k * L k u)

/-- H3: Uniformly (k+1)^4-bounded finite-degree even/odd Laguerre Fourier eigenfunction family. -/
def H3 : Prop :=
  let L : ℕ → ℝ → ℝ := fun k u =>
    ∑ j ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * u ^ j / (Nat.factorial j : ℝ)
  ∃ B : ℝ, 0 < B ∧ ∀ δ : ℝ, 0 < δ →
    ∃ (M : ℕ) (a b : ℕ → ℝ),
      (∑ j ∈ Finset.range (M + 1),
        (((2 * j : ℝ) + 1) ^ 4 * |a j| + ((2 * j : ℝ) + 2) ^ 4 * |b j|)) ≤ B ∧
      (∑ j ∈ Finset.range (M + 1), a j) = 1 ∧
      |∑ j ∈ Finset.range (M + 1), b j| ≤ δ ∧
      (∀ u : ℝ, 4 * Real.pi / Real.sqrt 3 ≤ u →
        (∑ j ∈ Finset.range (M + 1), a j * L (2 * j) u) +
        (∑ j ∈ Finset.range (M + 1), b j * L (2 * j + 1) u) ≤ 0) ∧
      (∀ u : ℝ, 0 ≤ u →
        (∑ j ∈ Finset.range (M + 1), b j * L (2 * j + 1) u) ≤
        (∑ j ∈ Finset.range (M + 1), a j * L (2 * j) u))

theorem main : H1 → H2 → H3 → OMA.R_mo_454107_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro hH1 hH2 hH3
  obtain ⟨B, hB, hfam⟩ := hH3
  refine ⟨2 * B, by positivity, fun δ hδ => ?_⟩
  let δ' : ℝ := min (1 / 2) (δ / 4)
  have hδ' : 0 < δ' := lt_min (by norm_num) (by positivity)
  obtain ⟨M, a, b, hnorm, ha_sum, hb_sum, hprimal, hdual⟩ := hfam δ' hδ'
  let L : ℕ → ℝ → ℝ := fun k u =>
    ∑ j ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * u ^ j / (Nat.factorial j : ℝ)
  let sb : ℝ := ∑ j ∈ Finset.range (M + 1), b j
  have hsb_le_half : |sb| ≤ 1 / 2 := hb_sum.trans (min_le_left _ _)
  have hsb_le_d4 : |sb| ≤ δ / 4 := hb_sum.trans (min_le_right _ _)
  let s : ℝ := 1 - sb
  have hs_ge : 1 / 2 ≤ s := by
    have h1 := (abs_le.mp hsb_le_half).2
    dsimp [s]
    linarith
  have hs_pos : 0 < s := by linarith
  let N : ℕ := 2 * M + 1
  have hN1 : N + 1 = 2 * (M + 1) := by omega
  let c : ℕ → ℝ := fun k => if k % 2 = 0 then a (k / 2) / s else b (k / 2) / s
  have hc_even : ∀ j : ℕ, c (2 * j) = a j / s := fun j => by
    dsimp [c]
    have hmod : (2 * j) % 2 = 0 := by omega
    have hdiv : (2 * j) / 2 = j := by omega
    rw [if_pos hmod, hdiv]
  have hc_odd : ∀ j : ℕ, c (2 * j + 1) = b j / s := fun j => by
    dsimp [c]
    have hmod : ¬ ((2 * j + 1) % 2 = 0) := by omega
    have hdiv : (2 * j + 1) / 2 = j := by omega
    rw [if_neg hmod, hdiv]
  have hc_norm : (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) ^ 4 * |c k|) ≤ 2 * B := by
    rw [hN1, sum_range_two_mul]
    have hrew :
        (∑ j ∈ Finset.range (M + 1),
          ((((2 * j : ℕ) : ℝ) + 1) ^ 4 * |c (2 * j)| +
            (((2 * j + 1 : ℕ) : ℝ) + 1) ^ 4 * |c (2 * j + 1)|)) =
        (∑ j ∈ Finset.range (M + 1),
          (((2 * j : ℝ) + 1) ^ 4 * |a j| + ((2 * j : ℝ) + 2) ^ 4 * |b j|)) / s := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hc_even j, hc_odd j, abs_div, abs_div, abs_of_pos hs_pos]
      push_cast
      ring
    rw [hrew, div_le_iff₀ hs_pos]
    nlinarith
  have hc_primal_eval : ∀ u : ℝ,
      (∑ k ∈ Finset.range (N + 1), c k * L k u) =
        ((∑ j ∈ Finset.range (M + 1), a j * L (2 * j) u) +
          (∑ j ∈ Finset.range (M + 1), b j * L (2 * j + 1) u)) / s := by
    intro u
    rw [hN1, sum_range_two_mul, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hc_even j, hc_odd j]
    ring
  have hc_dual_eval : ∀ u : ℝ,
      (∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * c k * L k u) =
        ((∑ j ∈ Finset.range (M + 1), a j * L (2 * j) u) -
          (∑ j ∈ Finset.range (M + 1), b j * L (2 * j + 1) u)) / s := by
    intro u
    rw [hN1, sum_range_two_mul, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hc_even j, hc_odd j]
    have hev : (-1 : ℝ) ^ (2 * j) = 1 := by simp [pow_mul]
    have hod : (-1 : ℝ) ^ (2 * j + 1) = -1 := by simp [pow_add, pow_mul]
    rw [hev, hod]
    ring
  let p : ℕ → ℝ := fun m =>
    (-1 : ℝ) ^ m / (Nat.factorial m : ℝ) *
      ∑ k ∈ Finset.Icc m N, (Nat.choose k m : ℝ) * c k
  obtain ⟨hinv, hP_eq, hQ_eq⟩ := hH2 N c
  let P_poly : Polynomial ℝ := ∑ m ∈ Finset.range (N + 1), Polynomial.C (p m) * Polynomial.X ^ m
  have hP_eval : ∀ u : ℝ, P_poly.eval u = ∑ m ∈ Finset.range (N + 1), p m * u ^ m := by
    intro u
    dsimp [P_poly]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp
  have hnegP_nonneg : ∀ u : ℝ, 4 * Real.pi / Real.sqrt 3 ≤ u → 0 ≤ (-P_poly).eval u := by
    intro u hu
    rw [Polynomial.eval_neg, hP_eval u, hP_eq u, hc_primal_eval u]
    have hnum : (∑ j ∈ Finset.range (M + 1), a j * L (2 * j) u) +
        (∑ j ∈ Finset.range (M + 1), b j * L (2 * j + 1) u) ≤ 0 := hprimal u hu
    have hdiv : ((∑ j ∈ Finset.range (M + 1), a j * L (2 * j) u) +
        (∑ j ∈ Finset.range (M + 1), b j * L (2 * j + 1) u)) / s ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hnum hs_pos.le
    linarith
  obtain ⟨A1, A2, B1, B2, hSOS_P⟩ := hH1 (4 * Real.pi / Real.sqrt 3) (-P_poly) hnegP_nonneg
  let Q_poly : Polynomial ℝ :=
    ∑ m ∈ Finset.range (N + 1),
      Polynomial.C (p m * (Nat.factorial m : ℝ) * (2 : ℝ) ^ m) * laguerreHalfPoly m
  have hQ_eval : ∀ u : ℝ,
      Q_poly.eval u =
        ∑ m ∈ Finset.range (N + 1), p m * (Nat.factorial m : ℝ) * (2 : ℝ) ^ m * L m (u / 2) := by
    intro u
    dsimp [Q_poly]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, eval_laguerreHalfPoly m u]
  have hQ_nonneg : ∀ u : ℝ, 0 ≤ u → 0 ≤ Q_poly.eval u := by
    intro u hu
    rw [hQ_eval u, hQ_eq u, hc_dual_eval u]
    have hnum : 0 ≤ (∑ j ∈ Finset.range (M + 1), a j * L (2 * j) u) -
        (∑ j ∈ Finset.range (M + 1), b j * L (2 * j + 1) u) := by
      linarith [hdual u hu]
    exact div_nonneg hnum hs_pos.le
  obtain ⟨C1, C2, D1, D2, hSOS_Q⟩ := hH1 0 Q_poly hQ_nonneg
  refine ⟨N, p, A1, A2, B1, B2, C1, C2, D1, D2, ?_, ?_, ?_, ?_, ?_⟩
  · have hrew :
        (∑ k ∈ Finset.range (N + 1),
          ((k : ℝ) + 1) ^ 4 *
            |∑ m ∈ Finset.Icc k N, (Nat.factorial m : ℝ) * (Nat.choose m k : ℝ) * p m|) =
        ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) ^ 4 * |c k| := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hinv k hk, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [hrew]
    exact hc_norm
  · have hp0 : p 0 = (1 + sb) / s := by
      have h0 := hP_eq 0
      rw [sum_monomial_zero N p, hc_primal_eval 0] at h0
      have ha0 : (∑ j ∈ Finset.range (M + 1), a j * L (2 * j) 0) = 1 := by
        calc
          (∑ j ∈ Finset.range (M + 1), a j * L (2 * j) 0)
              = ∑ j ∈ Finset.range (M + 1), a j := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  simp only [L, laguerre_zero, mul_one]
          _ = 1 := ha_sum
      have hb0 : (∑ j ∈ Finset.range (M + 1), b j * L (2 * j + 1) 0) = sb := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [L, laguerre_zero, mul_one]
      rw [ha0, hb0] at h0
      exact h0
    rw [hp0]
    have hdiff : (1 + sb) / s - 1 = 2 * sb / s := by
      have hsne : s ≠ 0 := hs_pos.ne'
      field_simp [hsne]
      dsimp [s]
      ring
    rw [hdiff, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hs_pos,
      div_le_iff₀ hs_pos]
    nlinarith
  · have hq0 := hQ_eq 0
    have hlhs :
        (∑ m ∈ Finset.range (N + 1),
          p m * (Nat.factorial m : ℝ) * (2 : ℝ) ^ m * L m ((0 : ℝ) / 2)) =
        ∑ m ∈ Finset.range (N + 1), p m * (Nat.factorial m : ℝ) * (2 : ℝ) ^ m := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [zero_div]
      simp only [L, laguerre_zero, mul_one]
    have hrhs : (∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * c k * L k 0) = 1 := by
      rw [hc_dual_eval 0]
      have ha0 : (∑ j ∈ Finset.range (M + 1), a j * L (2 * j) 0) = 1 := by
        calc
          (∑ j ∈ Finset.range (M + 1), a j * L (2 * j) 0)
              = ∑ j ∈ Finset.range (M + 1), a j := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  simp only [L, laguerre_zero, mul_one]
          _ = 1 := ha_sum
      have hb0 : (∑ j ∈ Finset.range (M + 1), b j * L (2 * j + 1) 0) = sb := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [L, laguerre_zero, mul_one]
      rw [ha0, hb0]
      exact div_self hs_pos.ne'
    dsimp only [L] at hq0 hlhs hrhs ⊢
    linarith
  · intro u
    have h := hSOS_P u
    rw [Polynomial.eval_neg, hP_eval u] at h
    exact h
  · intro u
    have h := hSOS_Q u
    rw [hQ_eval u, sub_zero] at h
    exact h

end OMA.R_mo_454107_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
