import OMAReductions.R_oeis_a346308_R1_H3_R1

/-!
# Reduction of `oeis-a346308.R1.H3.R1.H1`: Return-weighted Cesàro bridge via cohomological involution

We reduce the sparse simultaneous-return discrepancy hypothesis
`OMA.R_oeis_a346308_R1_H3_R1.H1` to two clean, independent components:

1. `H1`: 2D Weyl equidistribution along the Kronecker orbit `(t/√2, t/√3)` for continuous
   `1`-periodic weights multiplied by the Beatty intersection discrepancy increment.
2. `H2`: One-sided Cesàro upper recurrence of the counting discrepancy `D n = C n - n / √6`
   (strictly weaker than the two-sided Cesàro recurrence `oeis-a346308.R2.H3`).

## Theorems proved in this reduction

1. **Effective degree-4 biquadratic Diophantine lower bound** in `ℚ(√2, √3)`:
   for all `(h, k) ∈ ℤ² \ {(0, 0)}` and `p ∈ ℤ`,
   `1 ≤ 2000 * (|h| + |k|)^3 * |p + h / √2 + k / √3|`,
   together with sharper degree-2 axis bounds `1 ≤ 20 * |h| * |p + h / √2|` and
   `1 ≤ 20 * |k| * |p + k / √3|`, yielding quantitative lower bounds on
   `‖exp(2πi (h/√2 + k/√3)) - 1‖`.
2. **Smooth even compactly-supported return kernel** at every scale `M ≥ 1`:
   using the `C^5` polynomial bump `(1 - (x/R)^2)^6` on `[-R, R]` with `R = 1/(12M)`,
   5-fold integration by parts yields `O(|n|^{-5})` Fourier decay on `AddCircle 1`,
   exact evenness `c(-n) = c(n)`, and pointwise Fourier series representation.
3. **2D cohomological potential and exact involution cancellation**:
   the tensor-product return kernel `W_M(x, y) = w_M(x) w_M(y)` solves
   `Ψ_M(x + 1/√2, y + 1/√3) - Ψ_M(x, y) = W_M(x, y) - 1` via an absolutely convergent
   Fourier series `Ψ_M` that is continuous, `1`-periodic, and satisfies the exact
   involution anti-symmetry `Ψ_M(-x, -y) = -Ψ_M(x + 1/√2, y + 1/√3)`.
   Combined with the Beatty rectangle involution `f(-1/√2 - x, -1/√3 - y) = f(x, y)` a.e.,
   the limiting Abel-summation integral vanishes identically:
   `∫_0^1 ∫_0^1 Ψ_M(x + 1/√2, y + 1/√3) f(x, y) dy dx = 0`.
4. **Exact finite-`L` Abel summation bridge and witness extraction**:
   summing by parts proves
   `(1/L) ∑_{t < L} W_M(t/√2, t/√3) D t - (1/L) ∑_{t < L} D t → 0`
   and `(1/L) ∑_{t ∈ [M+1, L)} W_M(t/√2, t/√3) → 1`.
   Together with `H2` and the unconditional prefix-width growth lemma
   `OMA.R_oeis_a346308_R1_H3_R1.width`, averaging extracts a simultaneous return `t > M`
   at accuracy `< 1/(10M)` satisfying `2 * D t ≤ D j - D i`.
-/

-- Credit: @justinehler (cohomological return-weighted Cesàro bridge and degree-4 norm bound)
-- Source: https://oeis.org/A346308

namespace OMA.R_oeis_a346308_R1_H3_R1_H1_R1

open OMA.S_oeis_a346308 Real Finset Filter MeasureTheory
open scoped Classical Topology

/-- 2D Weyl equidistribution along the Kronecker orbit `(t/√2, t/√3)` for continuous
`1`-periodic weights multiplied by the Beatty intersection discrepancy increment. -/
def H1 : Prop :=
  let f (x y : ℝ) : ℝ :=
    (if 1 - 1 / √2 ≤ Int.fract x ∧ 1 - 1 / √3 ≤ Int.fract y then 1 else 0) - 1 / √6
  ∀ g : ℝ → ℝ → ℝ,
    Continuous (fun p : ℝ × ℝ => g p.1 p.2) →
    (∀ x y : ℝ, g (x + 1) y = g x y) →
    (∀ x y : ℝ, g x (y + 1) = g x y) →
    Tendsto
      (fun L : ℕ =>
        (1 / (L : ℝ)) * ∑ t ∈ Finset.range L,
          g ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) *
            f ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)))
      atTop
      (nhds (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, g x y * f x y))

/-- One-sided Cesàro upper recurrence for the Beatty intersection counting discrepancy:
the Cesàro mean `(1/L) ∑_{t < L} D t` does not diverge to `+∞`. -/
def H2 : Prop :=
  let C := Nat.count (fun m => InBeatty (√2) m ∧ InBeatty (√3) m)
  let D (n : ℕ) : ℝ := C n - n * (1 / √6)
  ∃ K : ℝ, ∀ N : ℕ, ∃ L > N, ∑ t ∈ Finset.range L, D t ≤ (L : ℝ) * K

/-! ## Section 1: Degree-4 algebraic Diophantine bounds in `ℚ(√2, √3)` -/

lemma irrSix : Irrational (√6) := by
  have h : ¬ IsSquare (6 : ℕ) := by
    rintro ⟨r, hr⟩
    have h1 : r ≤ 2 ∨ 3 ≤ r := by omega
    rcases h1 with h1 | h1 <;> nlinarith
  simpa using (irrational_sqrt_natCast_iff.mpr h)

lemma sq_ne_two_mul_sq (a b : ℤ) (hb : b ≠ 0) : a ^ 2 ≠ 2 * b ^ 2 := by
  intro h
  have hr : (a : ℝ) ^ 2 = ((b : ℝ) * √2) ^ 2 := by
    have h2 : (√2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
    have h' : (a : ℝ) ^ 2 = 2 * (b : ℝ) ^ 2 := by exact_mod_cast h
    rw [mul_pow, h2]
    linarith
  have hba : ((b : ℝ) * √2) = a ∨ ((b : ℝ) * √2) = -(a : ℝ) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr with he | he
    · exact Or.inl he.symm
    · exact Or.inr (by linarith)
  have hirr : Irrational ((b : ℝ) * √2) := by
    simpa [mul_comm] using irrational_sqrt_two.intCast_mul hb
  rcases hba with he | he
  · exact hirr.ne_int a he
  · exact hirr.ne_int (-a) (by rw [Int.cast_neg]; exact he)

lemma sq_ne_three_mul_sq (a b : ℤ) (hb : b ≠ 0) : a ^ 2 ≠ 3 * b ^ 2 := by
  intro h
  have hr : (a : ℝ) ^ 2 = ((b : ℝ) * √3) ^ 2 := by
    have h3 : (√3 : ℝ) ^ 2 = 3 := sq_sqrt (by norm_num)
    have h' : (a : ℝ) ^ 2 = 3 * (b : ℝ) ^ 2 := by exact_mod_cast h
    rw [mul_pow, h3]
    linarith
  have hba : ((b : ℝ) * √3) = a ∨ ((b : ℝ) * √3) = -(a : ℝ) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr with he | he
    · exact Or.inl he.symm
    · exact Or.inr (by linarith)
  have hirr : Irrational ((b : ℝ) * √3) := by
    simpa [mul_comm] using OMA.R_oeis_a346308_R1_H3_R1.irrThree.intCast_mul hb
  rcases hba with he | he
  · exact hirr.ne_int a he
  · exact hirr.ne_int (-a) (by rw [Int.cast_neg]; exact he)

lemma sq_ne_twentyfour_mul_sq (a b : ℤ) (hb : b ≠ 0) : a ^ 2 ≠ 24 * b ^ 2 := by
  intro h
  have hr : (a : ℝ) ^ 2 = (((2 * b : ℤ) : ℝ) * √6) ^ 2 := by
    have h6 : (√6 : ℝ) ^ 2 = 6 := sq_sqrt (by norm_num)
    have h' : (a : ℝ) ^ 2 = 24 * (b : ℝ) ^ 2 := by exact_mod_cast h
    push_cast
    linear_combination h' - 4 * (b : ℝ) ^ 2 * h6
  have hba : (((2 * b : ℤ) : ℝ) * √6) = a ∨ (((2 * b : ℤ) : ℝ) * √6) = -(a : ℝ) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr with he | he
    · exact Or.inl he.symm
    · exact Or.inr (by linarith)
  have hb2 : (2 * b : ℤ) ≠ 0 := by omega
  have hirr : Irrational (((2 * b : ℤ) : ℝ) * √6) := by
    simpa [mul_comm] using irrSix.intCast_mul hb2
  rcases hba with he | he
  · exact hirr.ne_int a he
  · exact hirr.ne_int (-a) (by rw [Int.cast_neg]; exact he)

lemma dioph_axis_two (h p : ℤ) (hh : h ≠ 0) :
    1 ≤ (20 : ℝ) * |(h : ℝ)| * |(p : ℝ) + (h : ℝ) * (1 / √2)| := by
  have h1 : (1 : ℝ) ≤ |(h : ℝ)| := by
    exact_mod_cast (show (1 : ℤ) ≤ |h| by have := abs_pos.mpr hh; omega)
  by_cases hbig : 1 ≤ |(p : ℝ) + (h : ℝ) * (1 / √2)|
  · nlinarith
  · push Not at hbig
    obtain ⟨h2l, h2u, _, _, _, _⟩ := OMA.R_oeis_a346308_R1_H3_R1.roots_bounds
    have hp2 : (0 : ℝ) < √2 := by linarith
    have hsq2 : (√2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
    have hp_bdd : |(p : ℝ)| ≤ 2 * |(h : ℝ)| := by
      have htri : |(p : ℝ)| ≤ |(p : ℝ) + (h : ℝ) * (1 / √2)| + |(h : ℝ) * (1 / √2)| := by
        simpa [add_sub_cancel_right] using
          abs_sub_le ((p : ℝ) + (h : ℝ) * (1 / √2)) 0 ((h : ℝ) * (1 / √2))
      have hdiv : |(h : ℝ) * (1 / √2)| ≤ |(h : ℝ)| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / √2)]
        have : 1 / √2 ≤ 1 := (div_le_iff₀ hp2).mpr (by linarith)
        nlinarith [abs_nonneg (h : ℝ)]
      linarith
    have hne : (h : ℤ) ^ 2 - 2 * p ^ 2 ≠ 0 := by
      intro heq
      by_cases hp0 : p = 0
      · subst hp0; simp at heq; exact hh heq
      · exact sq_ne_two_mul_sq h p hp0 (sub_eq_zero.mp heq)
    have hgap : (1 : ℝ) ≤ |(h : ℝ) ^ 2 - 2 * (p : ℝ) ^ 2| := by
      exact_mod_cast (show (1 : ℤ) ≤ |h ^ 2 - 2 * p ^ 2| by
        have := abs_pos.mpr hne; omega)
    have hfac : (h : ℝ) ^ 2 - 2 * (p : ℝ) ^ 2 =
        -(√2 * ((p : ℝ) + (h : ℝ) * (1 / √2)) * ((p : ℝ) * √2 - (h : ℝ))) := by
      have h1 : √2 * ((p : ℝ) + (h : ℝ) * (1 / √2)) = (p : ℝ) * √2 + (h : ℝ) := by
        calc √2 * ((p : ℝ) + (h : ℝ) * (1 / √2))
            = (p : ℝ) * √2 + (h : ℝ) * (√2 * (1 / √2)) := by ring
          _ = (p : ℝ) * √2 + (h : ℝ) := by rw [mul_one_div_cancel hp2.ne', mul_one]
      rw [h1]
      linear_combination (p : ℝ) ^ 2 * hsq2
    have hother : |(p : ℝ) * √2 - (h : ℝ)| ≤ 5 * |(h : ℝ)| := by
      calc |(p : ℝ) * √2 - (h : ℝ)|
          ≤ |(p : ℝ) * √2| + |(h : ℝ)| := abs_sub _ _
        _ = |(p : ℝ)| * √2 + |(h : ℝ)| := by rw [abs_mul, abs_of_pos hp2]
        _ ≤ (2 * |(h : ℝ)|) * 2 + |(h : ℝ)| := by nlinarith [abs_nonneg (p : ℝ)]
        _ = 5 * |(h : ℝ)| := by ring
    have hprod : |(h : ℝ) ^ 2 - 2 * (p : ℝ) ^ 2| =
        √2 * |(p : ℝ) + (h : ℝ) * (1 / √2)| * |(p : ℝ) * √2 - (h : ℝ)| := by
      rw [hfac, abs_neg, abs_mul, abs_mul, abs_of_pos hp2]
    calc (1 : ℝ) ≤ |(h : ℝ) ^ 2 - 2 * (p : ℝ) ^ 2| := hgap
      _ = √2 * |(p : ℝ) + (h : ℝ) * (1 / √2)| * |(p : ℝ) * √2 - (h : ℝ)| := hprod
      _ ≤ 2 * |(p : ℝ) + (h : ℝ) * (1 / √2)| * (5 * |(h : ℝ)|) := by
          have h1' : √2 * |(p : ℝ) + (h : ℝ) * (1 / √2)| ≤ 2 * |(p : ℝ) + (h : ℝ) * (1 / √2)| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          exact mul_le_mul h1' hother (abs_nonneg _) (by positivity)
      _ ≤ 20 * |(h : ℝ)| * |(p : ℝ) + (h : ℝ) * (1 / √2)| := by
          nlinarith [abs_nonneg ((p : ℝ) + (h : ℝ) * (1 / √2))]

lemma dioph_axis_three (k p : ℤ) (hk : k ≠ 0) :
    1 ≤ (20 : ℝ) * |(k : ℝ)| * |(p : ℝ) + (k : ℝ) * (1 / √3)| := by
  have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    exact_mod_cast (show (1 : ℤ) ≤ |k| by have := abs_pos.mpr hk; omega)
  by_cases hbig : 1 ≤ |(p : ℝ) + (k : ℝ) * (1 / √3)|
  · nlinarith
  · push Not at hbig
    obtain ⟨_, _, h3l, h3u, _, _⟩ := OMA.R_oeis_a346308_R1_H3_R1.roots_bounds
    have hp3 : (0 : ℝ) < √3 := by linarith
    have hsq3 : (√3 : ℝ) ^ 2 = 3 := sq_sqrt (by norm_num)
    have hp_bdd : |(p : ℝ)| ≤ 2 * |(k : ℝ)| := by
      have htri : |(p : ℝ)| ≤ |(p : ℝ) + (k : ℝ) * (1 / √3)| + |(k : ℝ) * (1 / √3)| := by
        simpa [add_sub_cancel_right] using
          abs_sub_le ((p : ℝ) + (k : ℝ) * (1 / √3)) 0 ((k : ℝ) * (1 / √3))
      have hdiv : |(k : ℝ) * (1 / √3)| ≤ |(k : ℝ)| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / √3)]
        have : 1 / √3 ≤ 1 := (div_le_iff₀ hp3).mpr (by linarith)
        nlinarith [abs_nonneg (k : ℝ)]
      linarith
    have hne : (k : ℤ) ^ 2 - 3 * p ^ 2 ≠ 0 := by
      intro heq
      by_cases hp0 : p = 0
      · subst hp0; simp at heq; exact hk heq
      · exact sq_ne_three_mul_sq k p hp0 (sub_eq_zero.mp heq)
    have hgap : (1 : ℝ) ≤ |(k : ℝ) ^ 2 - 3 * (p : ℝ) ^ 2| := by
      exact_mod_cast (show (1 : ℤ) ≤ |k ^ 2 - 3 * p ^ 2| by
        have := abs_pos.mpr hne; omega)
    have hfac : (k : ℝ) ^ 2 - 3 * (p : ℝ) ^ 2 =
        -(√3 * ((p : ℝ) + (k : ℝ) * (1 / √3)) * ((p : ℝ) * √3 - (k : ℝ))) := by
      have h1 : √3 * ((p : ℝ) + (k : ℝ) * (1 / √3)) = (p : ℝ) * √3 + (k : ℝ) := by
        calc √3 * ((p : ℝ) + (k : ℝ) * (1 / √3))
            = (p : ℝ) * √3 + (k : ℝ) * (√3 * (1 / √3)) := by ring
          _ = (p : ℝ) * √3 + (k : ℝ) := by rw [mul_one_div_cancel hp3.ne', mul_one]
      rw [h1]
      linear_combination (p : ℝ) ^ 2 * hsq3
    have hother : |(p : ℝ) * √3 - (k : ℝ)| ≤ 5 * |(k : ℝ)| := by
      calc |(p : ℝ) * √3 - (k : ℝ)|
          ≤ |(p : ℝ) * √3| + |(k : ℝ)| := abs_sub _ _
        _ = |(p : ℝ)| * √3 + |(k : ℝ)| := by rw [abs_mul, abs_of_pos hp3]
        _ ≤ (2 * |(k : ℝ)|) * 2 + |(k : ℝ)| := by nlinarith [abs_nonneg (p : ℝ)]
        _ = 5 * |(k : ℝ)| := by ring
    have hprod : |(k : ℝ) ^ 2 - 3 * (p : ℝ) ^ 2| =
        √3 * |(p : ℝ) + (k : ℝ) * (1 / √3)| * |(p : ℝ) * √3 - (k : ℝ)| := by
      rw [hfac, abs_neg, abs_mul, abs_mul, abs_of_pos hp3]
    calc (1 : ℝ) ≤ |(k : ℝ) ^ 2 - 3 * (p : ℝ) ^ 2| := hgap
      _ = √3 * |(p : ℝ) + (k : ℝ) * (1 / √3)| * |(p : ℝ) * √3 - (k : ℝ)| := hprod
      _ ≤ 2 * |(p : ℝ) + (k : ℝ) * (1 / √3)| * (5 * |(k : ℝ)|) := by
          have h1' : √3 * |(p : ℝ) + (k : ℝ) * (1 / √3)| ≤ 2 * |(p : ℝ) + (k : ℝ) * (1 / √3)| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          exact mul_le_mul h1' hother (abs_nonneg _) (by positivity)
      _ ≤ 20 * |(k : ℝ)| * |(p : ℝ) + (k : ℝ) * (1 / √3)| := by
          nlinarith [abs_nonneg ((p : ℝ) + (k : ℝ) * (1 / √3))]

/-- Effective degree-4 Diophantine lower bound for linear forms in `1, 1/√2, 1/√3`
via the Galois norm on `ℚ(√2, √3)`. -/
lemma biquadratic_linear_form_lower_bound (h k p : ℤ) (hh : h ≠ 0) (hk : k ≠ 0) :
    1 ≤ (2000 : ℝ) * (|(h : ℝ)| + |(k : ℝ)|) ^ 3 *
      |(p : ℝ) + (h : ℝ) * (1 / √2) + (k : ℝ) * (1 / √3)| := by
  let M : ℝ := |(h : ℝ)| + |(k : ℝ)|
  have hM1 : 1 ≤ M := by
    have h1 : (1 : ℝ) ≤ |(h : ℝ)| := by
      exact_mod_cast (show (1 : ℤ) ≤ |h| by have := abs_pos.mpr hh; omega)
    linarith [abs_nonneg (k : ℝ)]
  let δ : ℝ := (p : ℝ) + (h : ℝ) * (1 / √2) + (k : ℝ) * (1 / √3)
  by_cases hbig : 1 ≤ |δ|
  · have hM3 : 1 ≤ M ^ 3 := one_le_pow₀ hM1
    have hprod : 1 ≤ M ^ 3 * |δ| := one_le_mul_of_one_le_of_one_le hM3 hbig
    change 1 ≤ (2000 : ℝ) * M ^ 3 * |δ|
    linarith
  · push Not at hbig
    obtain ⟨h2l, h2u, h3l, h3u, h6l, h6u⟩ := OMA.R_oeis_a346308_R1_H3_R1.roots_bounds
    have hp2 : (0 : ℝ) < √2 := by linarith
    have hp3 : (0 : ℝ) < √3 := by linarith
    have hp6 : (0 : ℝ) < √6 := by linarith
    have hsq2 : (√2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
    have hsq3 : (√3 : ℝ) ^ 2 = 3 := sq_sqrt (by norm_num)
    have hsq6 : (√6 : ℝ) ^ 2 = 6 := sq_sqrt (by norm_num)
    have h23 : √2 * √3 = √6 := OMA.R_oeis_a346308_R1_H3_R1.sqrt_mul_eq
    have hp_bdd : |(p : ℝ)| ≤ 2 * M := by
      have h1 : |(h : ℝ) * (1 / √2)| ≤ |(h : ℝ)| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / √2)]
        have hinv : 1 / √2 ≤ 1 := (div_le_iff₀ hp2).mpr (by linarith)
        simpa [mul_one] using mul_le_mul_of_nonneg_left hinv (abs_nonneg (h : ℝ))
      have h2 : |(k : ℝ) * (1 / √3)| ≤ |(k : ℝ)| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / √3)]
        have hinv : 1 / √3 ≤ 1 := (div_le_iff₀ hp3).mpr (by linarith)
        simpa [mul_one] using mul_le_mul_of_nonneg_left hinv (abs_nonneg (k : ℝ))
      have h3 : |(p : ℝ)| ≤ |δ| + |(h : ℝ) * (1 / √2) + (k : ℝ) * (1 / √3)| := by
        have : (p : ℝ) = δ - ((h : ℝ) * (1 / √2) + (k : ℝ) * (1 / √3)) := by unfold δ; ring
        rw [this]
        exact abs_sub _ _
      have h4 : |(h : ℝ) * (1 / √2) + (k : ℝ) * (1 / √3)| ≤ M :=
        (abs_add_le _ _).trans (by linarith)
      linarith
    have hne : (6 * p ^ 2 - 3 * h ^ 2 - 2 * k ^ 2) ^ 2 - 24 * (h * k) ^ 2 ≠ 0 := by
      intro heq
      exact sq_ne_twentyfour_mul_sq (6 * p ^ 2 - 3 * h ^ 2 - 2 * k ^ 2) (h * k)
        (mul_ne_zero hh hk) (sub_eq_zero.mp heq)
    have hgap : (1 : ℝ) ≤ |((6 * (p : ℝ) ^ 2 - 3 * (h : ℝ) ^ 2 - 2 * (k : ℝ) ^ 2) ^ 2 -
        24 * ((h : ℝ) * (k : ℝ)) ^ 2)| := by
      exact_mod_cast (show (1 : ℤ) ≤ |(6 * p ^ 2 - 3 * h ^ 2 - 2 * k ^ 2) ^ 2 - 24 * (h * k) ^ 2| by
        have := abs_pos.mpr hne; omega)
    let ξ1 : ℝ := (p : ℝ) * √6 + (h : ℝ) * √3 + (k : ℝ) * √2
    let ξ2 : ℝ := -(p : ℝ) * √6 + (h : ℝ) * √3 - (k : ℝ) * √2
    let ξ3 : ℝ := -(p : ℝ) * √6 - (h : ℝ) * √3 + (k : ℝ) * √2
    let ξ4 : ℝ := (p : ℝ) * √6 - (h : ℝ) * √3 - (k : ℝ) * √2
    have hξ1 : ξ1 = √6 * δ := by
      unfold ξ1 δ
      rw [← h23]
      have h1 : √2 * √3 * ((h : ℝ) * (1 / √2)) = (h : ℝ) * √3 := by
        calc √2 * √3 * ((h : ℝ) * (1 / √2))
            = (√2 * (1 / √2)) * ((h : ℝ) * √3) := by ring
          _ = (h : ℝ) * √3 := by rw [mul_one_div_cancel hp2.ne', one_mul]
      have h2 : √2 * √3 * ((k : ℝ) * (1 / √3)) = (k : ℝ) * √2 := by
        calc √2 * √3 * ((k : ℝ) * (1 / √3))
            = (√3 * (1 / √3)) * ((k : ℝ) * √2) := by ring
          _ = (k : ℝ) * √2 := by rw [mul_one_div_cancel hp3.ne', one_mul]
      rw [mul_add, mul_add, h1, h2]
      ring
    have hnorm : ξ1 * ξ2 * ξ3 * ξ4 =
        (6 * (p : ℝ) ^ 2 - 3 * (h : ℝ) ^ 2 - 2 * (k : ℝ) ^ 2) ^ 2 -
        24 * ((h : ℝ) * (k : ℝ)) ^ 2 := by
      have h14 : ξ1 * ξ4 =
          6 * (p : ℝ) ^ 2 - 3 * (h : ℝ) ^ 2 - 2 * (k : ℝ) ^ 2 - 2 * (h : ℝ) * (k : ℝ) * √6 := by
        unfold ξ1 ξ4
        linear_combination (p : ℝ) ^ 2 * hsq6 - (h : ℝ) ^ 2 * hsq3 - (k : ℝ) ^ 2 * hsq2
          - 2 * (h : ℝ) * (k : ℝ) * h23
      have h23' : ξ2 * ξ3 =
          6 * (p : ℝ) ^ 2 - 3 * (h : ℝ) ^ 2 - 2 * (k : ℝ) ^ 2 + 2 * (h : ℝ) * (k : ℝ) * √6 := by
        unfold ξ2 ξ3
        linear_combination (p : ℝ) ^ 2 * hsq6 - (h : ℝ) ^ 2 * hsq3 - (k : ℝ) ^ 2 * hsq2
          + 2 * (h : ℝ) * (k : ℝ) * h23
      calc ξ1 * ξ2 * ξ3 * ξ4 = (ξ1 * ξ4) * (ξ2 * ξ3) := by ring
        _ = (6 * (p : ℝ) ^ 2 - 3 * (h : ℝ) ^ 2 - 2 * (k : ℝ) ^ 2) ^ 2 -
            4 * ((h : ℝ) * (k : ℝ)) ^ 2 * (√6) ^ 2 := by rw [h14, h23']; ring
        _ = (6 * (p : ℝ) ^ 2 - 3 * (h : ℝ) ^ 2 - 2 * (k : ℝ) ^ 2) ^ 2 -
            24 * ((h : ℝ) * (k : ℝ)) ^ 2 := by rw [hsq6]; ring
    have hbdd : ∀ s1 s2 s3 : ℝ, |s1| = 1 → |s2| = 1 → |s3| = 1 →
        |s1 * (p : ℝ) * √6 + s2 * (h : ℝ) * √3 + s3 * (k : ℝ) * √2| ≤ 8 * M := by
      intro s1 s2 s3 hs1 hs2 hs3
      have h_a : |s1 * (p : ℝ) * √6| ≤ 6 * M := by
        rw [abs_mul, abs_mul, hs1, one_mul, abs_of_pos hp6]
        have h6le : √6 ≤ 3 := by linarith
        have hm := mul_le_mul hp_bdd h6le hp6.le (by linarith)
        linarith
      have h_b : |s2 * (h : ℝ) * √3| ≤ 2 * |(h : ℝ)| := by
        rw [abs_mul, abs_mul, hs2, one_mul, abs_of_pos hp3]
        have h3le : √3 ≤ 2 := by linarith
        have hm := mul_le_mul_of_nonneg_left h3le (abs_nonneg (h : ℝ))
        linarith
      have h_c : |s3 * (k : ℝ) * √2| ≤ 2 * |(k : ℝ)| := by
        rw [abs_mul, abs_mul, hs3, one_mul, abs_of_pos hp2]
        have h2le : √2 ≤ 2 := by linarith
        have hm := mul_le_mul_of_nonneg_left h2le (abs_nonneg (k : ℝ))
        linarith
      calc |s1 * (p : ℝ) * √6 + s2 * (h : ℝ) * √3 + s3 * (k : ℝ) * √2|
          ≤ |s1 * (p : ℝ) * √6 + s2 * (h : ℝ) * √3| + |s3 * (k : ℝ) * √2| := abs_add_le _ _
        _ ≤ |s1 * (p : ℝ) * √6| + |s2 * (h : ℝ) * √3| + |s3 * (k : ℝ) * √2| := by
            linarith [abs_add_le (s1 * (p : ℝ) * √6) (s2 * (h : ℝ) * √3)]
        _ ≤ 6 * M + 2 * |(h : ℝ)| + 2 * |(k : ℝ)| := by linarith
        _ = 8 * M := by unfold M; ring
    have h1p : |(1 : ℝ)| = 1 := abs_one
    have h1m : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
    have hb2 : |ξ2| ≤ 8 * M := by
      have h0 := hbdd (-1) 1 (-1) h1m h1p h1m
      rwa [show (-1 : ℝ) * (p : ℝ) * √6 + 1 * (h : ℝ) * √3 + (-1) * (k : ℝ) * √2 = ξ2 by
        unfold ξ2; ring] at h0
    have hb3 : |ξ3| ≤ 8 * M := by
      have h0 := hbdd (-1) (-1) 1 h1m h1m h1p
      rwa [show (-1 : ℝ) * (p : ℝ) * √6 + (-1) * (h : ℝ) * √3 + 1 * (k : ℝ) * √2 = ξ3 by
        unfold ξ3; ring] at h0
    have hb4 : |ξ4| ≤ 8 * M := by
      have h0 := hbdd 1 (-1) (-1) h1p h1m h1m
      rwa [show (1 : ℝ) * (p : ℝ) * √6 + (-1) * (h : ℝ) * √3 + (-1) * (k : ℝ) * √2 = ξ4 by
        unfold ξ4; ring] at h0
    have hb1 : |ξ1| ≤ 3 * |δ| := by
      rw [hξ1, abs_mul, abs_of_pos hp6]
      have h6le : √6 ≤ 3 := by linarith
      exact mul_le_mul_of_nonneg_right h6le (abs_nonneg δ)
    have hprod_le : |ξ1| * |ξ2| * |ξ3| * |ξ4| ≤ (3 * |δ|) * (8 * M) * (8 * M) * (8 * M) := by
      have h12 : |ξ1| * |ξ2| ≤ (3 * |δ|) * (8 * M) :=
        mul_le_mul hb1 hb2 (abs_nonneg _) (by positivity)
      have h123 : |ξ1| * |ξ2| * |ξ3| ≤ (3 * |δ|) * (8 * M) * (8 * M) :=
        mul_le_mul h12 hb3 (abs_nonneg _) (by positivity)
      exact mul_le_mul h123 hb4 (abs_nonneg _) (by positivity)
    rw [← hnorm, abs_mul, abs_mul, abs_mul] at hgap
    have hcalc : (3 * |δ|) * (8 * M) * (8 * M) * (8 * M) = 1536 * M ^ 3 * |δ| := by ring
    have hM3 : 0 ≤ M ^ 3 * |δ| := mul_nonneg (pow_nonneg (by linarith) 3) (abs_nonneg δ)
    change 1 ≤ (2000 : ℝ) * M ^ 3 * |δ|
    linarith

lemma norm_exp_sub_one_ge (θ : ℝ) :
    ∃ p : ℤ, 4 * |θ + p| ≤ ‖Complex.exp (2 * ↑Real.pi * Complex.I * (θ : ℂ)) - 1‖ := by
  let p : ℤ := -⌊θ + 1 / 2⌋
  refine ⟨p, ?_⟩
  let u : ℝ := θ + (p : ℝ)
  have hu_le : |u| ≤ 1 / 2 := by
    have h1 := Int.floor_le (θ + 1 / 2)
    have h2 := Int.lt_floor_add_one (θ + 1 / 2)
    unfold u p
    push_cast
    rw [abs_le]
    constructor <;> linarith
  have hexp : Complex.exp (2 * ↑Real.pi * Complex.I * (θ : ℂ)) =
      Complex.exp (2 * ↑Real.pi * Complex.I * (u : ℂ)) := by
    have hθ : (θ : ℂ) = (u : ℂ) - (p : ℂ) := by unfold u; push_cast; ring
    rw [hθ, mul_sub, Complex.exp_sub]
    have hper : Complex.exp (2 * ↑Real.pi * Complex.I * (p : ℂ)) = 1 := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using Complex.exp_int_mul_two_pi_mul_I p
    rw [hper, div_one]
  rw [hexp]
  have hnorm_eq : ‖Complex.exp (2 * ↑Real.pi * Complex.I * (u : ℂ)) - 1‖ =
      2 * |Real.sin (Real.pi * u)| := by
    have harg : (2 * ↑Real.pi * Complex.I * (u : ℂ)) = ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I]
    have hre : ((Complex.cos ((2 * Real.pi * u : ℝ) : ℂ) +
        Complex.sin ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I) - 1).re =
        Real.cos (2 * Real.pi * u) - 1 := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re]
      ring
    have him : ((Complex.cos ((2 * Real.pi * u : ℝ) : ℂ) +
        Complex.sin ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I) - 1).im =
        Real.sin (2 * Real.pi * u) := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im]
      ring
    have hsq : ‖Complex.cos ((2 * Real.pi * u : ℝ) : ℂ) +
        Complex.sin ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I - 1‖ ^ 2 =
        (2 * |Real.sin (Real.pi * u)|) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him, mul_pow, sq_abs]
      have hc : Real.cos (2 * Real.pi * u) = 1 - 2 * Real.sin (Real.pi * u) ^ 2 := by
        have := Real.cos_two_mul' (Real.pi * u)
        rw [show 2 * (Real.pi * u) = 2 * Real.pi * u by ring] at this
        linarith [Real.sin_sq_add_cos_sq (Real.pi * u)]
      have hs : Real.sin (2 * Real.pi * u) = 2 * Real.sin (Real.pi * u) * Real.cos (Real.pi * u) := by
        simpa [show 2 * (Real.pi * u) = 2 * Real.pi * u by ring] using Real.sin_two_mul (Real.pi * u)
      rw [hc, hs]
      have hsc := Real.sin_sq_add_cos_sq (Real.pi * u)
      linear_combination 4 * Real.sin (Real.pi * u) ^ 2 * hsc
    have hlhs : 0 ≤ ‖Complex.cos ((2 * Real.pi * u : ℝ) : ℂ) +
        Complex.sin ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I - 1‖ := norm_nonneg _
    have hrhs : 0 ≤ 2 * |Real.sin (Real.pi * u)| := by positivity
    nlinarith [sq_nonneg (‖Complex.cos ((2 * Real.pi * u : ℝ) : ℂ) +
        Complex.sin ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I - 1‖ - 2 * |Real.sin (Real.pi * u)|)]
  rw [hnorm_eq]
  have hsin : 2 / Real.pi * (Real.pi * |u|) ≤ |Real.sin (Real.pi * u)| := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have h1 : 0 ≤ Real.pi * |u| := by positivity
    have h2 : Real.pi * |u| ≤ Real.pi / 2 := by nlinarith
    have h3 := Real.mul_le_sin h1 h2
    have h4 : |Real.sin (Real.pi * u)| = Real.sin (Real.pi * |u|) := by
      rcases le_total 0 u with hu | hu
      · have hu1 : u ≤ 1 / 2 := by rwa [abs_of_nonneg hu] at hu_le
        rw [abs_of_nonneg hu, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith))]
      · have hu1 : -u ≤ 1 / 2 := by rwa [abs_of_nonpos hu] at hu_le
        have hsn : 0 ≤ Real.sin (Real.pi * (-u)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith)
        rw [abs_of_nonpos hu]
        have hsin_neg : Real.sin (Real.pi * u) = -Real.sin (Real.pi * (-u)) := by
          rw [mul_neg, Real.sin_neg, neg_neg]
        rw [hsin_neg, abs_neg, abs_of_nonneg hsn]
    rw [h4]
    exact h3
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hsimp : 2 * (2 / Real.pi * (Real.pi * |u|)) = 4 * |u| := by
    calc 2 * (2 / Real.pi * (Real.pi * |u|))
        = 4 * (Real.pi / Real.pi) * |u| := by ring
      _ = 4 * |u| := by rw [div_self hpi_ne, mul_one]
  linarith

lemma denom_lower_axis_two (h : ℤ) (hh : h ≠ 0) :
    1 / ((5 : ℝ) * |(h : ℝ)|) ≤
      ‖Complex.exp (2 * ↑Real.pi * Complex.I * ((h : ℝ) * (1 / √2) : ℂ)) - 1‖ := by
  obtain ⟨p, hp⟩ := norm_exp_sub_one_ge ((h : ℝ) * (1 / √2))
  have hd := dioph_axis_two h p hh
  have hhpos : (0 : ℝ) < |(h : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hh)
  rw [div_le_iff₀ (by positivity)]
  rw [add_comm ((h : ℝ) * (1 / √2)) (p : ℝ)] at hp
  have hcast : ((h : ℝ) * (1 / √2) : ℂ) = (((h : ℝ) * (1 / √2) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast]
  nlinarith

lemma denom_lower_axis_three (k : ℤ) (hk : k ≠ 0) :
    1 / ((5 : ℝ) * |(k : ℝ)|) ≤
      ‖Complex.exp (2 * ↑Real.pi * Complex.I * ((k : ℝ) * (1 / √3) : ℂ)) - 1‖ := by
  obtain ⟨p, hp⟩ := norm_exp_sub_one_ge ((k : ℝ) * (1 / √3))
  have hd := dioph_axis_three k p hk
  have hkpos : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
  rw [div_le_iff₀ (by positivity)]
  rw [add_comm ((k : ℝ) * (1 / √3)) (p : ℝ)] at hp
  have hcast : ((k : ℝ) * (1 / √3) : ℂ) = (((k : ℝ) * (1 / √3) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast]
  nlinarith

lemma denom_lower_biquadratic (h k : ℤ) (hh : h ≠ 0) (hk : k ≠ 0) :
    1 / ((500 : ℝ) * (|(h : ℝ)| + |(k : ℝ)|) ^ 3) ≤
      ‖Complex.exp (2 * ↑Real.pi * Complex.I *
        (((h : ℝ) * (1 / √2) + (k : ℝ) * (1 / √3) : ℝ) : ℂ)) - 1‖ := by
  obtain ⟨p, hp⟩ := norm_exp_sub_one_ge ((h : ℝ) * (1 / √2) + (k : ℝ) * (1 / √3))
  have hd := biquadratic_linear_form_lower_bound h k p hh hk
  have hMpos : (0 : ℝ) < |(h : ℝ)| + |(k : ℝ)| := by
    have : (0 : ℝ) < |(h : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hh)
    linarith [abs_nonneg (k : ℝ)]
  have hMpos3 : (0 : ℝ) < (|(h : ℝ)| + |(k : ℝ)|) ^ 3 := by positivity
  rw [div_le_iff₀ (by positivity)]
  have heq : (h : ℝ) * (1 / √2) + (k : ℝ) * (1 / √3) + (p : ℝ) =
      (p : ℝ) + (h : ℝ) * (1 / √2) + (k : ℝ) * (1 / √3) := by ring
  rw [heq] at hp
  nlinarith

lemma denom_ne_zero (h k : ℤ) (hzero : (h, k) ≠ (0, 0)) :
    Complex.exp (2 * ↑Real.pi * Complex.I *
      (((h : ℝ) * (1 / √2) + (k : ℝ) * (1 / √3) : ℝ) : ℂ)) - 1 ≠ 0 := by
  intro heq
  by_cases hh : h = 0
  · subst hh
    have hk : k ≠ 0 := fun h0 => hzero (by simp [h0])
    have hlow := denom_lower_axis_three k hk
    have hkpos : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
    simp only [Int.cast_zero, zero_mul, zero_add] at heq
    have hcast : ((k : ℝ) * (1 / √3) : ℂ) = (((k : ℝ) * (1 / √3) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, heq, norm_zero] at hlow
    have : (0 : ℝ) < 1 / (5 * |(k : ℝ)|) := by positivity
    linarith
  · by_cases hk : k = 0
    · subst hk
      have hlow := denom_lower_axis_two h hh
      have hhpos : (0 : ℝ) < |(h : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hh)
      simp only [Int.cast_zero, zero_mul, add_zero] at heq
      have hcast : ((h : ℝ) * (1 / √2) : ℂ) = (((h : ℝ) * (1 / √2) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, heq, norm_zero] at hlow
      have : (0 : ℝ) < 1 / (5 * |(h : ℝ)|) := by positivity
      linarith
    · have hlow := denom_lower_biquadratic h k hh hk
      have hhpos : (0 : ℝ) < |(h : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hh)
      have hMpos : (0 : ℝ) < |(h : ℝ)| + |(k : ℝ)| := by linarith [abs_nonneg (k : ℝ)]
      rw [heq, norm_zero] at hlow
      have : (0 : ℝ) < 1 / (500 * (|(h : ℝ)| + |(k : ℝ)|) ^ 3) := by positivity
      linarith

/-! ## Section 2: Smooth even return kernel on `AddCircle 1` and `O(|n|^{-5})` Fourier decay -/

lemma hasDerivAt_bump_poly {R : ℝ} (hR : 0 < R) (d : ℕ) (hd : 2 ≤ d)
    (F F' : ℝ → ℝ) (hF : ∀ x, HasDerivAt F (F' x) x) (x : ℝ) :
    HasDerivAt
      (fun y : ℝ => if |y| ≤ R then F y * (1 - (y / R) ^ 2) ^ d else 0)
      (if |x| ≤ R then
        (F' x * (1 - (x / R) ^ 2) - (2 * (d : ℝ) / R ^ 2) * x * F x) *
          (1 - (x / R) ^ 2) ^ (d - 1)
       else 0)
      x := by
  let g (y : ℝ) : ℝ := F y * (1 - (y / R) ^ 2) ^ d
  have hdg (y : ℝ) : HasDerivAt g
      ((F' y * (1 - (y / R) ^ 2) - (2 * (d : ℝ) / R ^ 2) * y * F y) *
        (1 - (y / R) ^ 2) ^ (d - 1)) y := by
    have hq : HasDerivAt (fun z : ℝ => 1 - (z / R) ^ 2) (-(2 * y / R ^ 2)) y := by
      have h1 : HasDerivAt (fun z : ℝ => z / R) (1 / R) y := (hasDerivAt_id y).div_const R
      have h2 : HasDerivAt (fun z : ℝ => (z / R) ^ 2) (2 * (y / R) ^ (2 - 1) * (1 / R)) y :=
        h1.pow 2
      have h3 : HasDerivAt (fun z : ℝ => 1 - (z / R) ^ 2)
          (0 - 2 * (y / R) ^ (2 - 1) * (1 / R)) y := (hasDerivAt_const y 1).sub h2
      convert h3 using 1
      simp only [Nat.reduceSub, pow_one]
      field_simp [hR.ne']; ring
    have hp : HasDerivAt (fun z : ℝ => (1 - (z / R) ^ 2) ^ d)
        ((d : ℝ) * (1 - (y / R) ^ 2) ^ (d - 1) * (-(2 * y / R ^ 2))) y := hq.pow d
    have hm := (hF y).mul hp
    refine hm.congr_deriv ?_
    have hd1 : d = (d - 1) + 1 := by omega
    have hpow : (1 - (y / R) ^ 2) ^ d = (1 - (y / R) ^ 2) ^ (d - 1) * (1 - (y / R) ^ 2) := by
      nth_rw 1 [hd1]; rw [pow_succ]
    rw [hpow]
    field_simp [hR.ne']; ring
  rcases lt_trichotomy |x| R with hlt | heq | hgt
  · rw [if_pos hlt.le]
    have hmem : {y : ℝ | |y| < R} ∈ 𝓝 x :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds hlt
    exact (hdg x).congr_of_eventuallyEq (Filter.eventually_of_mem hmem fun y hy => if_pos hy.le)
  · rw [if_pos heq.le]
    have hbase : 1 - (x / R) ^ 2 = 0 := by
      have hsq : x ^ 2 = R ^ 2 := by rw [← sq_abs, heq]
      rw [div_pow, hsq, div_self (pow_ne_zero 2 hR.ne'), sub_self]
    have hzero : ((F' x * (1 - (x / R) ^ 2) - (2 * (d : ℝ) / R ^ 2) * x * F x) *
        (1 - (x / R) ^ 2) ^ (d - 1)) = 0 := by
      rw [hbase, zero_pow (by omega : d - 1 ≠ 0), mul_zero]
    rw [hzero]
    rw [hasDerivAt_iff_isLittleO]
    have hval : (if |x| ≤ R then F x * (1 - (x / R) ^ 2) ^ d else 0) = 0 := by
      rw [if_pos heq.le, hbase, zero_pow (by omega : d ≠ 0), mul_zero]
    simp only [hval, sub_zero, smul_eq_mul, mul_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hFcont : ContinuousAt F x := (hF x).continuousAt
    obtain ⟨δ₁, hδ₁, hFbdd⟩ := Metric.continuousAt_iff.mp hFcont 1 zero_lt_one
    let Mf : ℝ := |F x| + 1
    have hMf : 0 < Mf := by unfold Mf; positivity
    let δ : ℝ := min δ₁ (min R (c * R ^ 2 / (9 * Mf)))
    have hδ : 0 < δ := lt_min hδ₁ (lt_min hR (by positivity))
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds x hδ) fun y hy => ?_
    rw [Metric.mem_ball, Real.dist_eq] at hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hyR : |y| ≤ R
    · rw [if_pos hyR]
      have hy1 : |y - x| < δ₁ := hy.trans_le (min_le_left _ _)
      have hFy : |F y| ≤ Mf := by
        have h1 : |F y - F x| < 1 := by simpa [Real.dist_eq] using hFbdd hy1
        have h2 : |F y| - |F x| ≤ |F y - F x| := abs_sub_abs_le_abs_sub _ _
        unfold Mf; linarith
      have hfac_nonneg : 0 ≤ 1 - (y / R) ^ 2 := by
        have : (y / R) ^ 2 ≤ 1 := by
          rw [div_pow, div_le_one (by positivity), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg y) hyR 2
        linarith
      have hfac_le1 : 1 - (y / R) ^ 2 ≤ 1 := by
        have : 0 ≤ (y / R) ^ 2 := sq_nonneg _
        linarith
      have hfac_bound : 1 - (y / R) ^ 2 ≤ (3 / R) * |y - x| := by
        have hdiff : 1 - (y / R) ^ 2 = ((x - y) * (x + y)) / R ^ 2 := by
          have hsq : x ^ 2 = R ^ 2 := by rw [← sq_abs, heq]
          rw [div_pow, one_sub_div (pow_ne_zero 2 hR.ne'), ← hsq]
          ring
        rw [hdiff]
        have hsum : |x + y| ≤ 2 * R := by
          calc |x + y| ≤ |x| + |y| := abs_add_le x y
            _ ≤ R + R := by linarith
            _ = 2 * R := by ring
        have hnum : |(x - y) * (x + y)| ≤ 2 * R * |y - x| := by
          rw [abs_mul, abs_sub_comm]
          nlinarith [abs_nonneg (y - x)]
        have hle : ((x - y) * (x + y)) / R ^ 2 ≤ |(x - y) * (x + y)| / R ^ 2 :=
          div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
        have h2 : |(x - y) * (x + y)| / R ^ 2 ≤ (2 * R * |y - x|) / R ^ 2 :=
          div_le_div_of_nonneg_right hnum (by positivity)
        have h3 : (2 * R * |y - x|) / R ^ 2 = (2 / R) * |y - x| := by
          field_simp [hR.ne']
        have h4 : (2 / R) * |y - x| ≤ (3 / R) * |y - x| :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hR.le) (abs_nonneg _)
        linarith
      have hpow_le : (1 - (y / R) ^ 2) ^ d ≤ (1 - (y / R) ^ 2) ^ 2 := by
        have h1 := pow_le_pow_of_le_one hfac_nonneg hfac_le1 hd
        exact h1
      have hsq_le : (1 - (y / R) ^ 2) ^ 2 ≤ (9 / R ^ 2) * |y - x| ^ 2 := by
        have h0 := pow_le_pow_left₀ hfac_nonneg hfac_bound 2
        calc (1 - (y / R) ^ 2) ^ 2 ≤ ((3 / R) * |y - x|) ^ 2 := h0
          _ = (9 / R ^ 2) * |y - x| ^ 2 := by ring
      have hy_small : |y - x| ≤ c * R ^ 2 / (9 * Mf) :=
        hy.le.trans ((min_le_right _ _).trans (min_le_right _ _))
      rw [abs_mul, abs_of_nonneg (pow_nonneg hfac_nonneg d)]
      calc |F y| * (1 - (y / R) ^ 2) ^ d
          ≤ Mf * ((9 / R ^ 2) * |y - x| ^ 2) := by
            exact mul_le_mul hFy (hpow_le.trans hsq_le) (pow_nonneg hfac_nonneg d) hMf.le
        _ = (9 * Mf / R ^ 2) * |y - x| * |y - x| := by ring
        _ ≤ c * |y - x| := by
            have hcoeff : (9 * Mf / R ^ 2) * |y - x| ≤ c := by
              have h1 := mul_le_mul_of_nonneg_left hy_small (show 0 ≤ 9 * Mf / R ^ 2 by positivity)
              have h2 : (9 * Mf / R ^ 2) * (c * R ^ 2 / (9 * Mf)) = c := by
                field_simp [hR.ne', hMf.ne']
              linarith
            exact mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)
    · rw [if_neg hyR, abs_zero]
      positivity
  · rw [if_neg (not_le.mpr hgt)]
    have hmem : {y : ℝ | R < |y|} ∈ 𝓝 x :=
      (isOpen_lt continuous_const continuous_abs).mem_nhds hgt
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem hmem fun y hy => if_neg (not_le.mpr hy))

lemma continuous_bump_poly {R : ℝ} (hR : 0 < R) (d : ℕ) (hd : 1 ≤ d)
    (F : ℝ → ℝ) (hF : Continuous F) :
    Continuous (fun y : ℝ => if |y| ≤ R then F y * (1 - (y / R) ^ 2) ^ d else 0) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy |x| R with hlt | heq | hgt
  · have hmem : {y : ℝ | |y| < R} ∈ 𝓝 x :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds hlt
    have hc : ContinuousAt (fun y : ℝ => F y * (1 - (y / R) ^ 2) ^ d) x :=
      (hF.continuousAt).mul (((continuousAt_const.sub ((continuousAt_id.div_const R).pow 2))).pow d)
    exact hc.congr (Filter.eventually_of_mem hmem fun y hy => (if_pos hy.le).symm)
  · have hbase : 1 - (x / R) ^ 2 = 0 := by
      have hsq : x ^ 2 = R ^ 2 := by rw [← sq_abs, heq]
      rw [div_pow, hsq, div_self (pow_ne_zero 2 hR.ne'), sub_self]
    have hc : ContinuousAt (fun y : ℝ => F y * (1 - (y / R) ^ 2) ^ d) x :=
      (hF.continuousAt).mul (((continuousAt_const.sub ((continuousAt_id.div_const R).pow 2))).pow d)
    rw [Metric.continuousAt_iff] at hc ⊢
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := hc ε hε
    refine ⟨δ, hδ, fun y hy => ?_⟩
    have hvalx : (if |x| ≤ R then F x * (1 - (x / R) ^ 2) ^ d else 0) = 0 := by
      rw [if_pos heq.le, hbase, zero_pow (by omega : d ≠ 0), mul_zero]
    rw [hvalx]
    by_cases hyR : |y| ≤ R
    · rw [if_pos hyR]
      simpa [hbase, zero_pow (by omega : d ≠ 0)] using hball hy
    · rw [if_neg hyR, dist_self]
      exact hε
  · have hmem : {y : ℝ | R < |y|} ∈ 𝓝 x :=
      (isOpen_lt continuous_const continuous_abs).mem_nhds hgt
    exact continuousAt_const.congr (Filter.eventually_of_mem hmem fun y hy => (if_neg (not_le.mpr hy)).symm)

lemma fourier_integral_ibp {f f' : ℝ → ℂ} {n : ℤ} (hn : n ≠ 0)
    (hf : ∀ x ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2 : ℝ), HasDerivAt f (f' x) x)
    (hf' : IntervalIntegrable f' volume (-1 / 2 : ℝ) (1 / 2 : ℝ))
    (hend : f (1 / 2) = f (-1 / 2)) :
    (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      fourier (T := (1 : ℝ)) (-n) (x : AddCircle (1 : ℝ)) * f x) =
    (1 / (2 * ↑Real.pi * Complex.I * ↑n)) *
      (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        fourier (T := (1 : ℝ)) (-n) (x : AddCircle (1 : ℝ)) * f' x) := by
  have hT : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  let F : ℝ → ℂ := fun y =>
    ((1 : ℝ) : ℂ) / (-2 * ↑Real.pi * Complex.I * ↑n) *
      fourier (T := (1 : ℝ)) (-n) (y : AddCircle (1 : ℝ))
  have hF : ∀ x ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2 : ℝ),
      HasDerivAt F (fourier (T := (1 : ℝ)) (-n) (x : AddCircle (1 : ℝ))) x :=
    fun x _ => has_antideriv_at_fourier_neg hT hn x
  have hF'_int : IntervalIntegrable
      (fun x : ℝ => fourier (T := (1 : ℝ)) (-n) (x : AddCircle (1 : ℝ)))
      volume (-1 / 2 : ℝ) (1 / 2 : ℝ) :=
    ((map_continuous (fourier (T := (1 : ℝ)) (-n))).comp
      (AddCircle.continuous_mk' (1 : ℝ))).intervalIntegrable _ _
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hF x hx).continuousAt.continuousWithinAt)
    (fun x hx => hf x (Set.mem_Icc_of_Ioo hx))
    (fun x hx => hF x (Set.mem_Icc_of_Ioo hx))
    hf' hF'_int
  have hper : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = ((-1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
    have : (1 / 2 : ℝ) = (-1 / 2 : ℝ) + (1 : ℝ) := by norm_num
    rw [this]
    exact AddCircle.coe_add_period (1 : ℝ) (-1 / 2 : ℝ)
  have hbdry : f (1 / 2) * F (1 / 2) - f (-1 / 2) * F (-1 / 2) = 0 := by
    simp only [F, hper, hend, sub_self]
  have hEq : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      fourier (T := (1 : ℝ)) (-n) (x : AddCircle (1 : ℝ)) * f x) =
      -(∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), F x * f' x) := by
    have hcomm1 : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        fourier (T := (1 : ℝ)) (-n) (x : AddCircle (1 : ℝ)) * f x) =
        ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          f x * fourier (T := (1 : ℝ)) (-n) (x : AddCircle (1 : ℝ)) := by
      refine intervalIntegral.integral_congr fun x _ => mul_comm _ _
    have hcomm2 : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), F x * f' x) =
        ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f' x * F x := by
      refine intervalIntegral.integral_congr fun x _ => mul_comm _ _
    rw [hcomm1, hcomm2, hibp, hbdry, zero_sub]
  rw [hEq]
  have hpull : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), F x * f' x) =
      (((1 : ℝ) : ℂ) / (-2 * ↑Real.pi * Complex.I * ↑n)) *
        (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          fourier (T := (1 : ℝ)) (-n) (x : AddCircle (1 : ℝ)) * f' x) := by
    simp only [F, mul_assoc]
    exact intervalIntegral.integral_const_mul _ _
  rw [hpull]
  have hcoeff : -(((1 : ℝ) : ℂ) / (-2 * ↑Real.pi * Complex.I * ↑n)) =
      1 / (2 * ↑Real.pi * Complex.I * ↑n) := by
    push_cast
    rw [show (-2 : ℂ) * ↑Real.pi * Complex.I * ↑n = -(2 * ↑Real.pi * Complex.I * ↑n) by ring,
        div_neg, neg_neg]
  rw [← neg_mul, hcoeff]

set_option maxHeartbeats 800000 in
/-- Existence of a smooth even return kernel `w : ℝ → ℝ` supported inside `(-1/(10M), 1/(10M))`
mod `1`, with real even Fourier coefficients decaying as `O(|n|^{-5})` and `c 0 = 1`. -/
lemma smooth_even_return_kernel (M : ℕ) (hM : 0 < M) :
    ∃ (w : ℝ → ℝ) (c : ℤ → ℂ) (C : ℝ),
      0 < C ∧
      (∀ x : ℝ, 0 ≤ w x) ∧
      (∀ x : ℝ, w (x + 1) = w x) ∧
      (∀ x : ℝ, 0 < w x → ∃ u : ℤ, 10 * (M : ℝ) * |x - u| < 1) ∧
      c 0 = 1 ∧
      (∀ n : ℤ, c (-n) = c n) ∧
      (∀ n : ℤ, n ≠ 0 → ‖c n‖ ≤ C / |(n : ℝ)| ^ 5) ∧
      (∀ x : ℝ, HasSum
        (fun n : ℤ => c n * Complex.exp (2 * ↑Real.pi * Complex.I * (n : ℂ) * (x : ℂ)))
        (w x : ℂ)) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  let R : ℝ := 1 / (12 * (M : ℝ))
  have hR : 0 < R := by unfold R; positivity
  have hRlt : R < 1 / 4 := by
    unfold R
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hR10 : 10 * (M : ℝ) * R < 1 := by
    unfold R
    have h1 : 10 * (M : ℝ) * (1 / (12 * (M : ℝ))) = 10 / 12 := by
      field_simp [hMpos.ne']
    rw [h1]
    norm_num
  -- Define the 5 iterated derivatives' polynomial factors F0..F5
  let F0 : ℝ → ℝ := fun _ => 1
  let F1 : ℝ → ℝ := fun x => -(12 / R ^ 2) * x
  let F2 : ℝ → ℝ := fun x => -(12 / R ^ 2) * (1 - (x / R) ^ 2) + (120 / R ^ 4) * x ^ 2
  let F3 : ℝ → ℝ := fun x =>
    (264 / R ^ 4) * x * (1 - (x / R) ^ 2) - (8 / R ^ 2) * x * F2 x
  let F4 : ℝ → ℝ := fun x =>
    ((264 / R ^ 4) * (1 - 3 * (x / R) ^ 2) - (8 / R ^ 2) * F2 x -
      (8 / R ^ 2) * x * ((264 / R ^ 4) * x)) * (1 - (x / R) ^ 2) - (6 / R ^ 2) * x * F3 x
  -- Actually build derivatives systematically via HasDerivAt step-by-step!
  have hF0 : ∀ x, HasDerivAt F0 0 x := fun x => hasDerivAt_const x 1
  have hF1 : ∀ x, HasDerivAt F1 (-(12 / R ^ 2)) x := by
    intro x
    simpa [F1] using (hasDerivAt_id x).const_mul (-(12 / R ^ 2))
  have hF2 : ∀ x, HasDerivAt F2 ((264 / R ^ 4) * x) x := by
    intro x
    have h1 : HasDerivAt (fun z : ℝ => 1 - (z / R) ^ 2) (-(2 * x / R ^ 2)) x := by
      have ha : HasDerivAt (fun z : ℝ => z / R) (1 / R) x := (hasDerivAt_id' x).div_const R
      have hb := (hasDerivAt_const x 1).sub (ha.pow 2)
      refine hb.congr_deriv ?_
      simp only [Nat.reduceSub, pow_one]; field_simp [hR.ne']; ring
    have h2 : HasDerivAt (fun z : ℝ => z ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have h3 := (h1.const_mul (-(12 / R ^ 2))).add (h2.const_mul (120 / R ^ 4))
    refine h3.congr_deriv ?_
    field_simp [hR.ne']; ring
  have hF3 : ∀ x, HasDerivAt F3
      ((264 / R ^ 4) * (1 - 3 * (x / R) ^ 2) - (8 / R ^ 2) * F2 x -
        (8 / R ^ 2) * x * ((264 / R ^ 4) * x)) x := by
    intro x
    have h1 : HasDerivAt (fun z : ℝ => 1 - (z / R) ^ 2) (-(2 * x / R ^ 2)) x := by
      have ha : HasDerivAt (fun z : ℝ => z / R) (1 / R) x := (hasDerivAt_id' x).div_const R
      have hb := (hasDerivAt_const x 1).sub (ha.pow 2)
      refine hb.congr_deriv ?_
      simp only [Nat.reduceSub, pow_one]; field_simp [hR.ne']; ring
    have ha := ((hasDerivAt_id' x).const_mul (264 / R ^ 4)).mul h1
    have hb := ((hasDerivAt_id' x).const_mul (8 / R ^ 2)).mul (hF2 x)
    have hc := ha.sub hb
    refine hc.congr_deriv ?_
    field_simp [hR.ne']; ring
  -- For F4, we only need existence of a continuous derivative F4'!
  let F4' : ℝ → ℝ := fun x =>
    ((-1584 / R ^ 6) * x - (8 / R ^ 2) * ((264 / R ^ 4) * x) -
      (4224 / R ^ 6) * x) * (1 - (x / R) ^ 2) +
    ((264 / R ^ 4) * (1 - 3 * (x / R) ^ 2) - (8 / R ^ 2) * F2 x -
      (8 / R ^ 2) * x * ((264 / R ^ 4) * x)) * (-(2 * x / R ^ 2)) -
    (6 / R ^ 2) * F3 x -
    (6 / R ^ 2) * x * ((264 / R ^ 4) * (1 - 3 * (x / R) ^ 2) - (8 / R ^ 2) * F2 x -
      (8 / R ^ 2) * x * ((264 / R ^ 4) * x))
  have hF4 : ∀ x, HasDerivAt F4 (F4' x) x := by
    intro x
    have h1 : HasDerivAt (fun z : ℝ => 1 - (z / R) ^ 2) (-(2 * x / R ^ 2)) x := by
      have ha : HasDerivAt (fun z : ℝ => z / R) (1 / R) x := (hasDerivAt_id' x).div_const R
      have hb := (hasDerivAt_const x 1).sub (ha.pow 2)
      refine hb.congr_deriv ?_
      simp only [Nat.reduceSub, pow_one]; field_simp [hR.ne']; ring
    have h3s : HasDerivAt (fun z : ℝ => 1 - 3 * (z / R) ^ 2) (-(6 * x / R ^ 2)) x := by
      have ha : HasDerivAt (fun z : ℝ => z / R) (1 / R) x := (hasDerivAt_id' x).div_const R
      have hb := (hasDerivAt_const x 1).sub ((ha.pow 2).const_mul 3)
      refine hb.congr_deriv ?_
      simp only [Nat.reduceSub, pow_one]; field_simp [hR.ne']; ring
    have hq1 := h3s.const_mul (264 / R ^ 4)
    have hq2 := (hF2 x).const_mul (8 / R ^ 2)
    have hq3 : HasDerivAt (fun z : ℝ => (8 / R ^ 2) * z * ((264 / R ^ 4) * z))
        ((4224 / R ^ 6) * x) x := by
      have hsq : HasDerivAt (fun z : ℝ => z ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      have hmul := hsq.const_mul ((8 / R ^ 2) * (264 / R ^ 4))
      have heq : (fun z : ℝ => (8 / R ^ 2) * z * ((264 / R ^ 4) * z)) =ᶠ[𝓝 x]
          (fun y : ℝ => (8 / R ^ 2) * (264 / R ^ 4) * y ^ 2) :=
        Filter.Eventually.of_forall fun z => by ring
      refine (hmul.congr_of_eventuallyEq heq).congr_deriv ?_
      field_simp [hR.ne']; ring
    have hA := (hq1.sub hq2).sub hq3
    have hB := hA.mul h1
    have hC := ((hasDerivAt_id' x).const_mul (6 / R ^ 2)).mul (hF3 x)
    have hD := hB.sub hC
    refine hD.congr_deriv ?_
    unfold F4'
    simp only [Pi.sub_apply]
    field_simp [hR.ne']; ring
  let g0 (x : ℝ) : ℝ := if |x| ≤ R then F0 x * (1 - (x / R) ^ 2) ^ 6 else 0
  let g1 (x : ℝ) : ℝ := if |x| ≤ R then F1 x * (1 - (x / R) ^ 2) ^ 5 else 0
  let g2 (x : ℝ) : ℝ := if |x| ≤ R then F2 x * (1 - (x / R) ^ 2) ^ 4 else 0
  let g3 (x : ℝ) : ℝ := if |x| ≤ R then F3 x * (1 - (x / R) ^ 2) ^ 3 else 0
  let g4 (x : ℝ) : ℝ := if |x| ≤ R then F4 x * (1 - (x / R) ^ 2) ^ 2 else 0
  let F5 (x : ℝ) : ℝ := F4' x * (1 - (x / R) ^ 2) - (4 / R ^ 2) * x * F4 x
  let g5 (x : ℝ) : ℝ := if |x| ≤ R then F5 x * (1 - (x / R) ^ 2) ^ 1 else 0
  have hdg0 : ∀ x, HasDerivAt g0 (g1 x) x := by
    intro x
    convert hasDerivAt_bump_poly hR 6 (by decide) F0 (fun _ => 0) hF0 x using 1
    dsimp only [g1]
    split_ifs
    · congr 1; dsimp only [F0, F1]; simp only [Nat.cast_ofNat]; field_simp [hR.ne']; ring
    · rfl
  have hdg1 : ∀ x, HasDerivAt g1 (g2 x) x := by
    intro x
    convert hasDerivAt_bump_poly hR 5 (by decide) F1 (fun _ => -(12 / R ^ 2)) hF1 x using 1
    dsimp only [g2]
    split_ifs
    · congr 1; dsimp only [F1, F2]; simp only [Nat.cast_ofNat]; field_simp [hR.ne']; ring
    · rfl
  have hdg2 : ∀ x, HasDerivAt g2 (g3 x) x := by
    intro x
    convert hasDerivAt_bump_poly hR 4 (by decide) F2 (fun x => (264 / R ^ 4) * x) hF2 x using 1
    dsimp only [g3]
    split_ifs
    · congr 1; dsimp only [F3]; simp only [Nat.cast_ofNat]; field_simp [hR.ne']; ring
    · rfl
  have hdg3 : ∀ x, HasDerivAt g3 (g4 x) x := by
    intro x
    convert hasDerivAt_bump_poly hR 3 (by decide) F3 _ hF3 x using 1
    dsimp only [g4]
    split_ifs
    · congr 1; dsimp only [F4]; simp only [Nat.cast_ofNat]; field_simp [hR.ne']; ring
    · rfl
  have hdg4 : ∀ x, HasDerivAt g4 (g5 x) x := by
    intro x
    convert hasDerivAt_bump_poly hR 2 (by decide) F4 F4' hF4 x using 1
    dsimp only [g5]
    split_ifs
    · congr 1; dsimp only [F5]; simp only [Nat.cast_ofNat]; field_simp [hR.ne']; ring
    · rfl
  have hF5_cont : Continuous F5 := by
    unfold F5 F4' F4 F3 F2
    fun_prop
  have hg5_cont : Continuous g5 := continuous_bump_poly hR 1 (by decide) F5 hF5_cont
  have hg0_cont : Continuous g0 := continuous_bump_poly hR 6 (by decide) F0 continuous_const
  -- Positivity of integral I0 := ∫_{-1/2}^{1/2} g0 x dx
  let I0 : ℝ := ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), g0 x
  have hg0_nonneg : ∀ x, 0 ≤ g0 x := by
    intro x
    unfold g0 F0
    split_ifs with hx
    · have : 0 ≤ 1 - (x / R) ^ 2 := by
        have : (x / R) ^ 2 ≤ 1 := by
          rw [div_pow, div_le_one (by positivity), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg x) hx 2
        linarith
      positivity
    · exact le_rfl
  have hI0_pos : 0 < I0 := by
    have hsplit1 : I0 = (∫ x in (-1 / 2 : ℝ)..0, g0 x) +
        (∫ x in (0 : ℝ)..(R / 2), g0 x) + (∫ x in (R / 2)..(1 / 2 : ℝ), g0 x) := by
      have hi1 : IntervalIntegrable g0 volume (-1 / 2 : ℝ) 0 := hg0_cont.intervalIntegrable _ _
      have hi2 : IntervalIntegrable g0 volume (0 : ℝ) (R / 2) := hg0_cont.intervalIntegrable _ _
      have hi3 : IntervalIntegrable g0 volume (R / 2) (1 / 2 : ℝ) := hg0_cont.intervalIntegrable _ _
      unfold I0
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
          ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have h1 : 0 ≤ ∫ x in (-1 / 2 : ℝ)..0, g0 x :=
      intervalIntegral.integral_nonneg (by norm_num) (fun x _ => hg0_nonneg x)
    have h3 : 0 ≤ ∫ x in (R / 2)..(1 / 2 : ℝ), g0 x :=
      intervalIntegral.integral_nonneg (by linarith) (fun x _ => hg0_nonneg x)
    have h2 : (R / 2) * (3 / 4 : ℝ) ^ 6 ≤ ∫ x in (0 : ℝ)..(R / 2), g0 x := by
      have hconst : (∫ x in (0 : ℝ)..(R / 2), ((3 / 4 : ℝ) ^ 6)) = (R / 2) * (3 / 4 : ℝ) ^ 6 := by
        simp [intervalIntegral.integral_const]
      rw [← hconst]
      apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hg0_cont.intervalIntegrable _ _)
      intro x hx
      have hxR : |x| ≤ R := by rw [abs_of_nonneg hx.1]; linarith [hx.2]
      unfold g0 F0
      rw [if_pos hxR, one_mul]
      have hsq : (x / R) ^ 2 ≤ 1 / 4 := by
        have h1' : x / R ≤ 1 / 2 := (div_le_iff₀ hR).mpr (by linarith [hx.2])
        have h0' : 0 ≤ x / R := div_nonneg hx.1 hR.le
        nlinarith
      exact pow_le_pow_left₀ (by norm_num) (by linarith) 6
    have hpos : 0 < (R / 2) * (3 / 4 : ℝ) ^ 6 := by positivity
    linarith
  -- Lift normalized g0 / I0 to AddCircle (1 : ℝ)
  have hT1 : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  let g0_norm (x : ℝ) : ℝ := g0 x / I0
  have hg0_ends : ∀ (F : ℝ → ℝ) (d : ℕ),
      (if |(-1 / 2 : ℝ)| ≤ R then F (-1 / 2) * (1 - ((-1 / 2) / R) ^ 2) ^ d else 0) = 0 ∧
      (if |(1 / 2 : ℝ)| ≤ R then F (1 / 2) * (1 - ((1 / 2) / R) ^ 2) ^ d else 0) = 0 := by
    intro F d
    have h1 : ¬ |(-1 / 2 : ℝ)| ≤ R := by norm_num; linarith
    have h2 : ¬ |(1 / 2 : ℝ)| ≤ R := by norm_num; linarith
    exact ⟨if_neg h1, if_neg h2⟩
  let φ_real : AddCircle (1 : ℝ) → ℝ := AddCircle.liftIoc (1 : ℝ) (-1 / 2) g0_norm
  have hφ_real_cont : Continuous φ_real := by
    apply AddCircle.liftIoc_continuous
    · have ⟨h1, h2⟩ := hg0_ends F0 6
      have heq : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
      simp only [g0_norm, g0, heq, h1, h2]
    · exact (hg0_cont.div_const I0).continuousOn
  let φ : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨fun z => (φ_real z : ℂ), Complex.continuous_ofReal.comp hφ_real_cont⟩
  let w (x : ℝ) : ℝ := φ_real (x : AddCircle (1 : ℝ))
  let c (n : ℤ) : ℂ := fourierCoeff φ n
  -- Relate c n to integral over [-1/2, 1/2] of g0
  have hc_eq (n : ℤ) : c n = (1 / (I0 : ℂ)) *
      ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        fourier (T := (1 : ℝ)) (-n) (x : AddCircle (1 : ℝ)) * (g0 x : ℂ) := by
    unfold c
    rw [fourierCoeff_eq_intervalIntegral φ n (-1 / 2), div_one, one_smul,
        show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
    simp only [smul_eq_mul]
    rw [← intervalIntegral.integral_const_mul]
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    have hφx : φ (x : AddCircle (1 : ℝ)) = (g0_norm x : ℂ) := by
      change ((AddCircle.liftIoc (1 : ℝ) (-1 / 2) g0_norm (x : AddCircle (1 : ℝ)) : ℝ) : ℂ) = _
      rw [AddCircle.liftIoc_coe_apply (by rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]; exact hx)]
    rw [hφx]
    unfold g0_norm
    push_cast
    ring
  -- Bound ‖g5 x‖ on [-1/2, 1/2]
  obtain ⟨B5, hB5⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg5_cont.continuousOn : ContinuousOn g5 (Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ)))
  let C : ℝ := (max B5 1) / I0
  have hC_pos : 0 < C := by unfold C; positivity
  -- 5-fold integration by parts bound on ‖c n‖
  have hc_decay (n : ℤ) (hn : n ≠ 0) : ‖c n‖ ≤ C / |(n : ℝ)| ^ 5 := by
    have liftC (f f' : ℝ → ℝ) (hd : ∀ x, HasDerivAt f (f' x) x) :
        ∀ x ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2 : ℝ),
          HasDerivAt (fun y : ℝ => (f y : ℂ)) (f' x : ℂ) x :=
      fun x _ => (hd x).ofReal_comp
    have h01 := fourier_integral_ibp hn (liftC g0 g1 hdg0)
      ((Complex.continuous_ofReal.comp (continuous_bump_poly hR 5 (by decide) F1
        (by unfold F1; fun_prop))).intervalIntegrable _ _)
      (by have ⟨a, b⟩ := hg0_ends F0 6; dsimp only [g0]; rw [a, b])
    have h12 := fourier_integral_ibp hn (liftC g1 g2 hdg1)
      ((Complex.continuous_ofReal.comp (continuous_bump_poly hR 4 (by decide) F2
        (by unfold F2; fun_prop))).intervalIntegrable _ _)
      (by have ⟨a, b⟩ := hg0_ends F1 5; dsimp only [g1]; rw [a, b])
    have h23 := fourier_integral_ibp hn (liftC g2 g3 hdg2)
      ((Complex.continuous_ofReal.comp (continuous_bump_poly hR 3 (by decide) F3
        (by unfold F3 F2; fun_prop))).intervalIntegrable _ _)
      (by have ⟨a, b⟩ := hg0_ends F2 4; dsimp only [g2]; rw [a, b])
    have h34 := fourier_integral_ibp hn (liftC g3 g4 hdg3)
      ((Complex.continuous_ofReal.comp (continuous_bump_poly hR 2 (by decide) F4
        (by unfold F4 F3 F2; fun_prop))).intervalIntegrable _ _)
      (by have ⟨a, b⟩ := hg0_ends F3 3; dsimp only [g3]; rw [a, b])
    have h45 := fourier_integral_ibp hn (liftC g4 g5 hdg4)
      ((Complex.continuous_ofReal.comp hg5_cont).intervalIntegrable _ _)
      (by have ⟨a, b⟩ := hg0_ends F4 2; dsimp only [g4]; rw [a, b])
    rw [hc_eq n, h01, h12, h23, h34, h45]
    have hnorm_int : ‖∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        fourier (T := (1 : ℝ)) (-n) (x : AddCircle (1 : ℝ)) * (g5 x : ℂ)‖ ≤ max B5 1 := by
      calc ‖∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
            fourier (T := (1 : ℝ)) (-n) (x : AddCircle (1 : ℝ)) * (g5 x : ℂ)‖
          ≤ (max B5 1) * |(1 / 2 : ℝ) - (-1 / 2 : ℝ)| := by
            apply intervalIntegral.norm_integral_le_of_norm_le_const
            intro x hx
            rw [Set.uIoc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hx
            rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul, Complex.norm_real]
            exact (hB5 x ⟨hx.1.le, hx.2⟩).trans (le_max_left _ _)
        _ = max B5 1 := by norm_num
    have hnorm_fac : ‖(1 : ℂ) / (2 * ↑Real.pi * Complex.I * ↑n)‖ ≤ 1 / |(n : ℝ)| := by
      rw [norm_div, norm_one, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_I, Complex.norm_intCast, Complex.norm_two, mul_one, abs_of_pos Real.pi_pos]
      have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      have hn_pos : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
      exact div_le_div_of_nonneg_left (by norm_num) hn_pos (by nlinarith)
    have hI0_norm : ‖(1 : ℂ) / (I0 : ℂ)‖ = 1 / I0 := by
      rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hI0_pos]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, hI0_norm]
    have h5 : ‖(1 : ℂ) / (2 * ↑Real.pi * Complex.I * ↑n)‖ ^ 5 ≤ (1 / |(n : ℝ)|) ^ 5 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_fac 5
    have h5' : (1 / |(n : ℝ)|) ^ 5 = 1 / |(n : ℝ)| ^ 5 := by rw [one_div_pow]
    have hprod : ‖(1 : ℂ) / (2 * ↑Real.pi * Complex.I * ↑n)‖ *
        (‖(1 : ℂ) / (2 * ↑Real.pi * Complex.I * ↑n)‖ *
          (‖(1 : ℂ) / (2 * ↑Real.pi * Complex.I * ↑n)‖ *
            (‖(1 : ℂ) / (2 * ↑Real.pi * Complex.I * ↑n)‖ *
              (‖(1 : ℂ) / (2 * ↑Real.pi * Complex.I * ↑n)‖ *
                ‖∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
                  fourier (T := (1 : ℝ)) (-n) (x : AddCircle (1 : ℝ)) * (g5 x : ℂ)‖))))
        ≤ (1 / |(n : ℝ)| ^ 5) * (max B5 1) := by
      have hpow_eq : ‖(1 : ℂ) / (2 * ↑Real.pi * Complex.I * ↑n)‖ *
          (‖(1 : ℂ) / (2 * ↑Real.pi * Complex.I * ↑n)‖ *
            (‖(1 : ℂ) / (2 * ↑Real.pi * Complex.I * ↑n)‖ *
              (‖(1 : ℂ) / (2 * ↑Real.pi * Complex.I * ↑n)‖ *
                ‖(1 : ℂ) / (2 * ↑Real.pi * Complex.I * ↑n)‖))) =
          ‖(1 : ℂ) / (2 * ↑Real.pi * Complex.I * ↑n)‖ ^ 5 := by ring
      calc _ = ‖(1 : ℂ) / (2 * ↑Real.pi * Complex.I * ↑n)‖ ^ 5 *
              ‖∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
                fourier (T := (1 : ℝ)) (-n) (x : AddCircle (1 : ℝ)) * (g5 x : ℂ)‖ := by
            rw [← hpow_eq]; ring
        _ ≤ (1 / |(n : ℝ)| ^ 5) * (max B5 1) := by
            exact mul_le_mul (h5.trans_eq h5') hnorm_int (norm_nonneg _) (by positivity)
    calc (1 / I0) * _ ≤ (1 / I0) * ((1 / |(n : ℝ)| ^ 5) * (max B5 1)) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = C / |(n : ℝ)| ^ 5 := by unfold C; ring
  -- Summability of c
  have hc_summable : Summable c := by
    apply Summable.of_norm
    have hdom : Summable (fun n : ℤ => if n = 0 then ‖c 0‖ else C / |(n : ℝ)| ^ 5) := by
      have hp : Summable (fun n : ℤ => 1 / (n : ℝ) ^ 5) :=
        Real.summable_one_div_int_pow.mpr (by norm_num)
      have hp_abs : Summable (fun n : ℤ => C / |(n : ℝ)| ^ 5) := by
        have h1 : Summable (fun n : ℤ => 1 / |(n : ℝ)| ^ 5) := by
          have := hp.abs
          refine this.congr fun n => ?_
          rw [abs_div, abs_one, abs_pow]
        simpa [div_eq_mul_inv] using h1.mul_left C
      refine hp_abs.congr_cofinite ?_
      have h0 : ({(0 : ℤ)}ᶜ : Set ℤ) ∈ Filter.cofinite := by
        rw [Filter.mem_cofinite, compl_compl]
        exact Set.finite_singleton 0
      filter_upwards [h0] with n hn
      have hn0 : n ≠ 0 := by simpa using hn
      simp [hn0]
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hdom
    by_cases hn : n = 0
    · simp [hn]
    · simp [hn, hc_decay n hn]
  refine ⟨w, c, C, hC_pos, ?_, ?_, ?_, ?_, ?_, hc_decay, ?_⟩
  · -- 0 ≤ w x
    intro x
    let u : ℤ := ⌈x - 1 / 2⌉
    have hmem : x - (u : ℝ) ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) := by
      have h1 := Int.le_ceil (x - 1 / 2)
      have h2 := Int.ceil_lt_add_one (x - 1 / 2)
      refine ⟨by linarith, by linarith⟩
    have hcoe : (x : AddCircle (1 : ℝ)) = ((x - (u : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
      have : x = (x - (u : ℝ)) + u • (1 : ℝ) := by simp [zsmul_eq_mul]
      conv_lhs => rw [this]
      rw [AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
    change 0 ≤ AddCircle.liftIoc (1 : ℝ) (-1 / 2) g0_norm (x : AddCircle (1 : ℝ))
    rw [hcoe, AddCircle.liftIoc_coe_apply hmem]
    exact div_nonneg (hg0_nonneg _) hI0_pos.le
  · -- w (x + 1) = w x
    intro x
    change φ_real ((x + 1 : ℝ) : AddCircle (1 : ℝ)) = φ_real (x : AddCircle (1 : ℝ))
    rw [AddCircle.coe_add_period (1 : ℝ) x]
  · -- support property
    intro x hpos
    let u : ℤ := ⌈x - 1 / 2⌉
    have hmem : x - (u : ℝ) ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) := by
      have h1 := Int.le_ceil (x - 1 / 2)
      have h2 := Int.ceil_lt_add_one (x - 1 / 2)
      refine ⟨by linarith, by linarith⟩
    have hcoe : (x : AddCircle (1 : ℝ)) = ((x - (u : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
      have : x = (x - (u : ℝ)) + u • (1 : ℝ) := by simp [zsmul_eq_mul]
      conv_lhs => rw [this]
      rw [AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
    change 0 < AddCircle.liftIoc (1 : ℝ) (-1 / 2) g0_norm (x : AddCircle (1 : ℝ)) at hpos
    rw [hcoe, AddCircle.liftIoc_coe_apply hmem] at hpos
    have hgpos : 0 < g0 (x - u) := (div_pos_iff_of_pos_right hI0_pos).mp hpos
    have hleR : |x - u| ≤ R := by
      by_contra hgt
      simp [g0, hgt] at hgpos
    exact ⟨u, (mul_le_mul_of_nonneg_left hleR (by positivity)).trans_lt hR10⟩
  · -- c 0 = 1
    rw [hc_eq 0]
    simp only [neg_zero, fourier_zero, one_mul]
    rw [intervalIntegral.integral_ofReal]
    exact one_div_mul_cancel (Complex.ofReal_ne_zero.mpr hI0_pos.ne')
  · -- c (-n) = c n
    intro n
    rw [hc_eq (-n), hc_eq n]
    congr 1
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun x : ℝ => fourier (T := (1 : ℝ)) (-n) (x : AddCircle (1 : ℝ)) * (g0 x : ℂ))
      (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    rw [show -(1 / 2 : ℝ) = -1 / 2 by norm_num, show -(-1 / 2 : ℝ) = 1 / 2 by norm_num] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have hg_even : g0 (-x) = g0 x := by
      unfold g0 F0
      simp only [abs_neg, neg_div, neg_sq]
    have hf_neg : fourier (T := (1 : ℝ)) (-n) ((-x : ℝ) : AddCircle (1 : ℝ)) =
        fourier (T := (1 : ℝ)) (- -n) (x : AddCircle (1 : ℝ)) := by
      simp only [fourier_coe_apply, neg_neg, Complex.ofReal_neg, Complex.ofReal_one, div_one]
      congr 1; push_cast; ring
    rw [hg_even, hf_neg]
  · -- Pointwise Fourier series
    intro x
    have hsum := has_pointwise_sum_fourier_series_of_summable (f := φ) hc_summable (x : AddCircle (1 : ℝ))
    refine hsum.congr_fun fun n => ?_
    simp only [c, smul_eq_mul, fourier_coe_apply, Complex.ofReal_one, div_one]

/-! ## Section 3: 2D cohomological potential, involution anti-symmetry, and exact integral vanishing -/

lemma summable_biquadratic_series {c : ℤ → ℂ} {C : ℝ} (hC : 0 < C)
    (hc_decay : ∀ n : ℤ, n ≠ 0 → ‖c n‖ ≤ C / |(n : ℝ)| ^ 5) :
    Summable (fun p : ℤ × ℤ =>
      if p = (0, 0) then (0 : ℝ)
      else ‖c p.1 * c p.2 /
        (Complex.exp (2 * ↑Real.pi * Complex.I *
          (((p.1 : ℝ) * (1 / √2) + (p.2 : ℝ) * (1 / √3) : ℝ) : ℂ)) - 1)‖) := by
  let a2 : ℤ → ℝ := fun n => if n = 0 then 1 else 1 / |(n : ℝ)| ^ 2
  have ha2 : Summable a2 := by
    have h1 : Summable (fun n : ℤ => 1 / |(n : ℝ)| ^ 2) := by
      have := (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 2)).abs
      refine this.congr fun n => ?_
      rw [abs_div, abs_one, abs_pow]
    refine h1.congr_cofinite ?_
    have h0 : ({(0 : ℤ)}ᶜ : Set ℤ) ∈ Filter.cofinite := by
      rw [Filter.mem_cofinite, compl_compl]
      exact Set.finite_singleton 0
    filter_upwards [h0] with n hn
    have hn0 : n ≠ 0 := by simpa using hn
    simp [a2, hn0]
  have hprod : Summable (fun p : ℤ × ℤ => a2 p.1 * a2 p.2) :=
    ha2.mul_of_nonneg ha2 (fun n => by unfold a2; split_ifs <;> positivity)
      (fun n => by unfold a2; split_ifs <;> positivity)
  let K : ℝ := 5 * ‖c 0‖ * C + 4000 * C ^ 2
  have hK : 0 ≤ K := by unfold K; positivity
  refine Summable.of_nonneg_of_le (fun p => by split_ifs <;> positivity) (fun p => ?_)
    (hprod.mul_left K)
  rcases p with ⟨h, k⟩
  by_cases hp0 : (h, k) = (0, 0)
  · rw [if_pos hp0]
    have : 0 ≤ a2 h * a2 k := mul_nonneg (by unfold a2; split_ifs <;> positivity)
      (by unfold a2; split_ifs <;> positivity)
    exact mul_nonneg hK this
  · rw [if_neg hp0, norm_div, norm_mul]
    by_cases hh : h = 0
    · subst hh
      have hk : k ≠ 0 := fun h0 => hp0 (by simp [h0])
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        exact_mod_cast (show (1 : ℤ) ≤ |k| by have := abs_pos.mpr hk; omega)
      have hden := denom_lower_axis_three k hk
      have hnum := hc_decay k hk
      simp only [Int.cast_zero, zero_mul, zero_add] at hden ⊢
      have hdiv : ‖c 0‖ * ‖c k‖ /
          ‖Complex.exp (2 * ↑Real.pi * Complex.I * ((k : ℝ) * (1 / √3) : ℂ)) - 1‖ ≤
          5 * ‖c 0‖ * C / |(k : ℝ)| ^ 4 := by
        have hpos : 0 < 1 / (5 * |(k : ℝ)|) := by positivity
        have hk_ne : |(k : ℝ)| ≠ 0 := by linarith
        calc ‖c 0‖ * ‖c k‖ / _ ≤ (‖c 0‖ * (C / |(k : ℝ)| ^ 5)) / (1 / (5 * |(k : ℝ)|)) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (norm_nonneg _)) hpos hden
          _ = 5 * ‖c 0‖ * C / |(k : ℝ)| ^ 4 := by field_simp [hk_ne]
      have h42 : 1 / |(k : ℝ)| ^ 4 ≤ 1 / |(k : ℝ)| ^ 2 := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        have hsq : (1 : ℝ) ≤ |(k : ℝ)| ^ 2 := by nlinarith
        nlinarith
      have hK1 : 5 * ‖c 0‖ * C ≤ K := by unfold K; linarith [sq_nonneg C]
      simp only [a2, ↓reduceIte, hk, one_mul]
      calc _ ≤ 5 * ‖c 0‖ * C * (1 / |(k : ℝ)| ^ 4) := by simpa [div_eq_mul_inv] using hdiv
        _ ≤ K * (1 / |(k : ℝ)| ^ 2) :=
            mul_le_mul hK1 h42 (by positivity) hK
    · by_cases hk : k = 0
      · subst hk
        have hh1 : (1 : ℝ) ≤ |(h : ℝ)| := by
          exact_mod_cast (show (1 : ℤ) ≤ |h| by have := abs_pos.mpr hh; omega)
        have hden := denom_lower_axis_two h hh
        have hnum := hc_decay h hh
        simp only [Int.cast_zero, zero_mul, add_zero] at hden ⊢
        have hdiv : ‖c h‖ * ‖c 0‖ /
            ‖Complex.exp (2 * ↑Real.pi * Complex.I * ((h : ℝ) * (1 / √2) : ℂ)) - 1‖ ≤
            5 * ‖c 0‖ * C / |(h : ℝ)| ^ 4 := by
          have hpos : 0 < 1 / (5 * |(h : ℝ)|) := by positivity
          have hh_ne : |(h : ℝ)| ≠ 0 := by linarith
          calc ‖c h‖ * ‖c 0‖ / _ ≤ ((C / |(h : ℝ)| ^ 5) * ‖c 0‖) / (1 / (5 * |(h : ℝ)|)) :=
                div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hnum (norm_nonneg _)) hpos hden
            _ = 5 * ‖c 0‖ * C / |(h : ℝ)| ^ 4 := by field_simp [hh_ne]
        have h42 : 1 / |(h : ℝ)| ^ 4 ≤ 1 / |(h : ℝ)| ^ 2 := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          have hsq : (1 : ℝ) ≤ |(h : ℝ)| ^ 2 := by nlinarith
          nlinarith
        have hK1 : 5 * ‖c 0‖ * C ≤ K := by unfold K; linarith [sq_nonneg C]
        simp only [a2, hh, ↓reduceIte, mul_one]
        calc _ ≤ 5 * ‖c 0‖ * C * (1 / |(h : ℝ)| ^ 4) := by simpa [div_eq_mul_inv] using hdiv
          _ ≤ K * (1 / |(h : ℝ)| ^ 2) :=
              mul_le_mul hK1 h42 (by positivity) hK
      · have hh1 : (1 : ℝ) ≤ |(h : ℝ)| := by
          exact_mod_cast (show (1 : ℤ) ≤ |h| by have := abs_pos.mpr hh; omega)
        have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
          exact_mod_cast (show (1 : ℤ) ≤ |k| by have := abs_pos.mpr hk; omega)
        have hden := denom_lower_biquadratic h k hh hk
        have hnum1 := hc_decay h hh
        have hnum2 := hc_decay k hk
        have hMpos : 0 < |(h : ℝ)| + |(k : ℝ)| := by linarith
        have hpos : 0 < 1 / (500 * (|(h : ℝ)| + |(k : ℝ)|) ^ 3) := by positivity
        have hcube : (|(h : ℝ)| + |(k : ℝ)|) ^ 3 ≤ 8 * |(h : ℝ)| ^ 3 * |(k : ℝ)| ^ 3 := by
          have : |(h : ℝ)| + |(k : ℝ)| ≤ 2 * (|(h : ℝ)| * |(k : ℝ)|) := by nlinarith
          calc (|(h : ℝ)| + |(k : ℝ)|) ^ 3 ≤ (2 * (|(h : ℝ)| * |(k : ℝ)|)) ^ 3 :=
                pow_le_pow_left₀ hMpos.le this 3
            _ = 8 * |(h : ℝ)| ^ 3 * |(k : ℝ)| ^ 3 := by ring
        have hdiv : ‖c h‖ * ‖c k‖ /
            ‖Complex.exp (2 * ↑Real.pi * Complex.I *
              (((h : ℝ) * (1 / √2) + (k : ℝ) * (1 / √3) : ℝ) : ℂ)) - 1‖ ≤
            4000 * C ^ 2 * (1 / |(h : ℝ)| ^ 2 * (1 / |(k : ℝ)| ^ 2)) := by
          have hh_ne : |(h : ℝ)| ≠ 0 := by linarith
          have hk_ne : |(k : ℝ)| ≠ 0 := by linarith
          calc ‖c h‖ * ‖c k‖ / _
              ≤ ((C / |(h : ℝ)| ^ 5) * (C / |(k : ℝ)| ^ 5)) /
                  (1 / (500 * (|(h : ℝ)| + |(k : ℝ)|) ^ 3)) :=
                div_le_div₀ (by positivity)
                  (mul_le_mul hnum1 hnum2 (norm_nonneg _) (by positivity)) hpos hden
            _ = 500 * C ^ 2 * (|(h : ℝ)| + |(k : ℝ)|) ^ 3 / (|(h : ℝ)| ^ 5 * |(k : ℝ)| ^ 5) := by
                field_simp [hh_ne, hk_ne]
            _ ≤ 500 * C ^ 2 * (8 * |(h : ℝ)| ^ 3 * |(k : ℝ)| ^ 3) /
                  (|(h : ℝ)| ^ 5 * |(k : ℝ)| ^ 5) := by
                exact div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hcube (by positivity)) (by positivity)
            _ = 4000 * C ^ 2 * (1 / |(h : ℝ)| ^ 2 * (1 / |(k : ℝ)| ^ 2)) := by
                field_simp [hh_ne, hk_ne]; ring
        have hK2 : 4000 * C ^ 2 ≤ K := by unfold K; linarith [mul_nonneg (norm_nonneg (c 0)) hC.le]
        simp only [a2, hh, hk, ↓reduceIte]
        exact hdiv.trans (mul_le_mul_of_nonneg_right hK2 (by positivity))

lemma fract_involution_iff {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hx0 : Int.fract x ≠ 0) (hx1 : Int.fract x ≠ 1 - α) :
    1 - α ≤ Int.fract (-α - x) ↔ 1 - α ≤ Int.fract x := by
  have hfl : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hfu : Int.fract x < 1 := Int.fract_lt_one x
  have hfl' : 0 < Int.fract x := lt_of_le_of_ne hfl (Ne.symm hx0)
  have hsplit : x = (⌊x⌋ : ℝ) + Int.fract x := (Int.floor_add_fract x).symm
  by_cases hlt : Int.fract x < 1 - α
  · have hfloor : ⌊-α - x⌋ = -⌊x⌋ - 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hfr : Int.fract (-α - x) = 1 - α - Int.fract x := by
      unfold Int.fract
      rw [hfloor]
      push_cast
      linarith
    rw [hfr]
    constructor <;> intro h <;> linarith
  · have hgt : 1 - α < Int.fract x := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hx1)
    have hfloor : ⌊-α - x⌋ = -⌊x⌋ - 2 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hfr : Int.fract (-α - x) = 2 - α - Int.fract x := by
      unfold Int.fract
      rw [hfloor]
      push_cast
      linarith
    rw [hfr]
    constructor <;> intro h <;> linarith

set_option maxHeartbeats 1200000 in
/-- Exact cohomological solution and involution integral vanishing for the 2D return kernel
at any scale `M ≥ 1`. -/
lemma cohomological_return_kernel (M : ℕ) (hM : 0 < M) :
    let f (x y : ℝ) : ℝ :=
      (if 1 - 1 / √2 ≤ Int.fract x ∧ 1 - 1 / √3 ≤ Int.fract y then 1 else 0) - 1 / √6
    ∃ (W Ψ : ℝ → ℝ → ℝ) (B : ℝ),
      0 ≤ B ∧
      (∀ x y : ℝ, 0 ≤ W x y) ∧
      (∀ x y : ℝ, 0 < W x y →
        (∃ u : ℤ, 10 * (M : ℝ) * |x - u| < 1) ∧
        (∃ v : ℤ, 10 * (M : ℝ) * |y - v| < 1)) ∧
      Continuous (fun p : ℝ × ℝ => Ψ p.1 p.2) ∧
      (∀ x y : ℝ, Ψ (x + 1) y = Ψ x y) ∧
      (∀ x y : ℝ, Ψ x (y + 1) = Ψ x y) ∧
      (∀ x y : ℝ, |Ψ x y| ≤ B) ∧
      (∀ x y : ℝ, Ψ (x + 1 / √2) (y + 1 / √3) - Ψ x y = W x y - 1) ∧
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, Ψ (x + 1 / √2) (y + 1 / √3) * f x y) = 0 := by
  intro f
  obtain ⟨w, c, C, hC, hw_nonneg, hw_per, hw_supp, hc0, hc_even, hc_decay, hw_sum⟩ :=
    smooth_even_return_kernel M hM
  let α : ℝ := 1 / √2
  let β : ℝ := 1 / √3
  let W (x y : ℝ) : ℝ := w x * w y
  let e (θ : ℝ) : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I * (θ : ℂ))
  have he_norm (θ : ℝ) : ‖e θ‖ = 1 := by
    unfold e
    rw [show 2 * ↑Real.pi * Complex.I * (θ : ℂ) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have he_add (a b : ℝ) : e (a + b) = e a * e b := by
    unfold e; push_cast; rw [mul_add, Complex.exp_add]
  have he_int (k : ℤ) : e (k : ℝ) = 1 := by
    unfold e
    simpa [mul_comm, mul_left_comm, mul_assoc] using Complex.exp_int_mul_two_pi_mul_I k
  have hc_norm_sum : Summable (fun n : ℤ => ‖c n‖) := by
    have hp : Summable (fun n : ℤ => C / |(n : ℝ)| ^ 5) := by
      have h1 : Summable (fun n : ℤ => 1 / |(n : ℝ)| ^ 5) := by
        have := (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 5)).abs
        refine this.congr fun n => ?_
        rw [abs_div, abs_one, abs_pow]
      simpa [div_eq_mul_inv] using h1.mul_left C
    have hdom : Summable (fun n : ℤ => if n = 0 then ‖c 0‖ else C / |(n : ℝ)| ^ 5) := by
      refine hp.congr_cofinite ?_
      have h0 : ({(0 : ℤ)}ᶜ : Set ℤ) ∈ Filter.cofinite := by
        rw [Filter.mem_cofinite, compl_compl]
        exact Set.finite_singleton 0
      filter_upwards [h0] with n hn
      have hn0 : n ≠ 0 := by simpa using hn
      simp [hn0]
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hdom
    by_cases hn : n = 0
    · simp [hn]
    · simp [hn, hc_decay n hn]
  -- 2D Fourier expansion of W x y - 1
  have hW_sub_one (x y : ℝ) :
      ((W x y - 1 : ℝ) : ℂ) =
      ∑' p : ℤ × ℤ,
        if p = (0, 0) then (0 : ℂ)
        else c p.1 * c p.2 * e ((p.1 : ℝ) * x + (p.2 : ℝ) * y) := by
    have hx_sum : Summable (fun n : ℤ => ‖c n * e ((n : ℝ) * x)‖) := by
      refine hc_norm_sum.congr fun n => ?_
      rw [norm_mul, he_norm, mul_one]
    have hy_sum : Summable (fun n : ℤ => ‖c n * e ((n : ℝ) * y)‖) := by
      refine hc_norm_sum.congr fun n => ?_
      rw [norm_mul, he_norm, mul_one]
    have hwx : (w x : ℂ) = ∑' n : ℤ, c n * e ((n : ℝ) * x) := by
      rw [← (hw_sum x).tsum_eq]
      congr 1; funext n; unfold e; congr 2; push_cast; ring
    have hwy : (w y : ℂ) = ∑' n : ℤ, c n * e ((n : ℝ) * y) := by
      rw [← (hw_sum y).tsum_eq]
      congr 1; funext n; unfold e; congr 2; push_cast; ring
    have hprod_eq : (W x y : ℂ) =
        ∑' p : ℤ × ℤ, c p.1 * c p.2 * e ((p.1 : ℝ) * x + (p.2 : ℝ) * y) := by
      unfold W
      rw [Complex.ofReal_mul, hwx, hwy, tsum_mul_tsum_of_summable_norm hx_sum hy_sum]
      congr 1; funext p
      rw [he_add]; ring
    have hfull_sum : Summable (fun p : ℤ × ℤ =>
        c p.1 * c p.2 * e ((p.1 : ℝ) * x + (p.2 : ℝ) * y)) := by
      apply Summable.of_norm
      have h1 := hx_sum.mul_of_nonneg hy_sum (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      refine h1.congr fun p => ?_
      simp only [norm_mul, he_norm, mul_one]
    have h0term : (c 0 * c 0 * e ((0 : ℤ) * x + (0 : ℤ) * y)) = 1 := by
      simp [hc0, e]
    rw [Complex.ofReal_sub, Complex.ofReal_one, hprod_eq]
    have hsplit := hfull_sum.tsum_eq_add_tsum_ite (0, 0)
    rw [hsplit, h0term]
    ring
  -- Define the 2D cohomological potential ΨC : ℝ → ℝ → ℂ and Ψ = (ΨC).re
  let u_dom (p : ℤ × ℤ) : ℝ :=
    if p = (0, 0) then 0
    else ‖c p.1 * c p.2 / (e ((p.1 : ℝ) * α + (p.2 : ℝ) * β) - 1)‖
  have hu_sum : Summable u_dom := summable_biquadratic_series hC hc_decay
  let term (p : ℤ × ℤ) (q : ℝ × ℝ) : ℂ :=
    if p = (0, 0) then 0
    else (c p.1 * c p.2 / (e ((p.1 : ℝ) * α + (p.2 : ℝ) * β) - 1)) *
      e ((p.1 : ℝ) * q.1 + (p.2 : ℝ) * q.2)
  have hterm_norm (p : ℤ × ℤ) (q : ℝ × ℝ) : ‖term p q‖ ≤ u_dom p := by
    unfold term u_dom
    split_ifs
    · simp
    · rw [norm_mul, he_norm, mul_one]
  have hterm_sum (q : ℝ × ℝ) : Summable (fun p : ℤ × ℤ => term p q) :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => hterm_norm p q) hu_sum)
  let ΨC (x y : ℝ) : ℂ := ∑' p : ℤ × ℤ, term p (x, y)
  let Ψ (x y : ℝ) : ℝ := (ΨC x y).re
  let B : ℝ := ∑' p : ℤ × ℤ, u_dom p
  have hB_nonneg : 0 ≤ B := tsum_nonneg fun p => by unfold u_dom; split_ifs <;> positivity
  have hΨ_cont : Continuous (fun q : ℝ × ℝ => Ψ q.1 q.2) := by
    have hC_cont : Continuous (fun q : ℝ × ℝ => ΨC q.1 q.2) := by
      refine continuous_tsum (fun p => ?_) hu_sum hterm_norm
      unfold term
      split_ifs
      · exact continuous_const
      · unfold e
        fun_prop
    exact Complex.continuous_re.comp hC_cont
  have hΨ_per1 (x y : ℝ) : Ψ (x + 1) y = Ψ x y := by
    have : ΨC (x + 1) y = ΨC x y := by
      unfold ΨC
      congr 1; funext p
      unfold term
      split_ifs
      · rfl
      · congr 1
        rw [show (p.1 : ℝ) * (x + 1) + (p.2 : ℝ) * y =
            ((p.1 : ℝ) * x + (p.2 : ℝ) * y) + (p.1 : ℝ) by ring,
            he_add, he_int p.1, mul_one]
    exact congrArg Complex.re this
  have hΨ_per2 (x y : ℝ) : Ψ x (y + 1) = Ψ x y := by
    have : ΨC x (y + 1) = ΨC x y := by
      unfold ΨC
      congr 1; funext p
      unfold term
      split_ifs
      · rfl
      · congr 1
        rw [show (p.1 : ℝ) * x + (p.2 : ℝ) * (y + 1) =
            ((p.1 : ℝ) * x + (p.2 : ℝ) * y) + (p.2 : ℝ) by ring,
            he_add, he_int p.2, mul_one]
    exact congrArg Complex.re this
  have hΨ_bdd (x y : ℝ) : |Ψ x y| ≤ B := by
    calc |Ψ x y| ≤ ‖ΨC x y‖ := Complex.abs_re_le_norm _
      _ ≤ ∑' p : ℤ × ℤ, ‖term p (x, y)‖ := norm_tsum_le_tsum_norm (hterm_sum (x, y)).norm
      _ ≤ B := Summable.tsum_le_tsum (fun p => hterm_norm p (x, y)) (hterm_sum (x, y)).norm hu_sum
  have hΨ_cohom (x y : ℝ) : Ψ (x + α) (y + β) - Ψ x y = W x y - 1 := by
    have hC_eq : ΨC (x + α) (y + β) - ΨC x y = ((W x y - 1 : ℝ) : ℂ) := by
      unfold ΨC
      rw [← (hterm_sum (x + α, y + β)).tsum_sub (hterm_sum (x, y)), hW_sub_one x y]
      congr 1; funext p
      unfold term
      split_ifs with hp0
      · simp
      · have hne := denom_ne_zero p.1 p.2 hp0
        have hexp : e ((p.1 : ℝ) * (x + α) + (p.2 : ℝ) * (y + β)) =
            e ((p.1 : ℝ) * x + (p.2 : ℝ) * y) * e ((p.1 : ℝ) * α + (p.2 : ℝ) * β) := by
          rw [← he_add]; congr 1; ring
        rw [hexp]
        have hfac :
            c p.1 * c p.2 / (e ((p.1 : ℝ) * α + (p.2 : ℝ) * β) - 1) *
              (e ((p.1 : ℝ) * x + (p.2 : ℝ) * y) * e ((p.1 : ℝ) * α + (p.2 : ℝ) * β)) -
            c p.1 * c p.2 / (e ((p.1 : ℝ) * α + (p.2 : ℝ) * β) - 1) *
              e ((p.1 : ℝ) * x + (p.2 : ℝ) * y) =
            (c p.1 * c p.2 * e ((p.1 : ℝ) * x + (p.2 : ℝ) * y)) *
              ((e ((p.1 : ℝ) * α + (p.2 : ℝ) * β) - 1) /
                (e ((p.1 : ℝ) * α + (p.2 : ℝ) * β) - 1)) := by ring
        rw [hfac, div_self hne, mul_one]
    have hre := congrArg Complex.re hC_eq
    simpa [Ψ] using hre
  -- Exact involution anti-symmetry: Ψ (-x) (-y) = - Ψ (x + α) (y + β)
  have hΨ_anti (x y : ℝ) : Ψ (-x) (-y) = -Ψ (x + α) (y + β) := by
    have hC_anti : ΨC (-x) (-y) = -ΨC (x + α) (y + β) := by
      unfold ΨC
      rw [← tsum_neg, ← (Equiv.neg (ℤ × ℤ)).tsum_eq]
      congr 1; funext p
      simp only [Equiv.neg_apply]
      unfold term
      have hneg0 : (-p = (0, 0)) ↔ (p = (0, 0)) := by
        rcases p with ⟨h, k⟩; simp
      by_cases hp0 : p = (0, 0)
      · simp [hp0]
      · rw [if_neg (hneg0.not.mpr hp0), if_neg hp0]
        rcases p with ⟨h, k⟩
        simp only [Prod.fst_neg, Prod.snd_neg, hc_even h, hc_even k, Int.cast_neg]
        have hne : e ((h : ℝ) * α + (k : ℝ) * β) - 1 ≠ 0 := denom_ne_zero h k hp0
        have hmul1 : e (-((h : ℝ) * α + (k : ℝ) * β)) * e ((h : ℝ) * α + (k : ℝ) * β) = 1 := by
          rw [← he_add]; simp [e]
        have hden : e (-(h : ℝ) * α + -(k : ℝ) * β) - 1 =
            -(e ((h : ℝ) * α + (k : ℝ) * β) - 1) / e ((h : ℝ) * α + (k : ℝ) * β) := by
          have he_ne : e ((h : ℝ) * α + (k : ℝ) * β) ≠ 0 := Complex.exp_ne_zero _
          rw [eq_div_iff he_ne]
          have h1 : -(h : ℝ) * α + -(k : ℝ) * β = -((h : ℝ) * α + (k : ℝ) * β) := by ring
          rw [h1, sub_mul, one_mul, hmul1]
          ring
        have harg1 : -(h : ℝ) * (-x) + -(k : ℝ) * (-y) = (h : ℝ) * x + (k : ℝ) * y := by ring
        have harg2 : (h : ℝ) * (x + α) + (k : ℝ) * (y + β) =
            ((h : ℝ) * x + (k : ℝ) * y) + ((h : ℝ) * α + (k : ℝ) * β) := by ring
        rw [hden, harg1, harg2,
            he_add ((h : ℝ) * x + (k : ℝ) * y) ((h : ℝ) * α + (k : ℝ) * β),
            div_div_eq_mul_div, div_neg]
        ring
    have hre := congrArg Complex.re hC_anti
    simpa [Ψ] using hre
  -- Exact integral vanishing via involution change of variables
  have hInt_zero :
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, Ψ (x + α) (y + β) * f x y) = 0 := by
    obtain ⟨h2l, _, h3l, _, _, _⟩ := OMA.R_oeis_a346308_R1_H3_R1.roots_bounds
    have hα0 : 0 < α := by unfold α; positivity
    have hα1 : α < 1 := by unfold α; rw [div_lt_iff₀ (by linarith)]; linarith
    have hβ0 : 0 < β := by unfold β; positivity
    have hβ1 : β < 1 := by unfold β; rw [div_lt_iff₀ (by linarith)]; linarith
    have hf_per1 (x y : ℝ) : f (x + 1) y = f x y := by simp [f, Int.fract_add_one]
    have hf_per2 (x y : ℝ) : f x (y + 1) = f x y := by simp [f, Int.fract_add_one]
    let I_in (x : ℝ) : ℝ := ∫ y in (0 : ℝ)..1, Ψ (x + α) (y + β) * f x y
    have hI_in_per : Function.Periodic I_in 1 := by
      intro x
      unfold I_in
      congr 1; funext y
      rw [show x + 1 + α = (x + α) + 1 by ring, hΨ_per1, hf_per1]
    have hI_in_anti (x : ℝ) (hx0 : Int.fract x ≠ 0) (hx1 : Int.fract x ≠ 1 - α) :
        I_in (-α - x) = -I_in x := by
      let hy_fn (y : ℝ) : ℝ := Ψ ((-α - x) + α) (y + β) * f (-α - x) y
      have hhy_per : Function.Periodic hy_fn 1 := by
        intro y; unfold hy_fn
        rw [show y + 1 + β = (y + β) + 1 by ring, hΨ_per2, hf_per2]
      have h1 : I_in (-α - x) = ∫ y in (-β - 1)..(-β), hy_fn y := by
        have := hhy_per.intervalIntegral_add_eq (-β - 1) 0
        simpa [I_in, hy_fn, show (-β - 1) + 1 = -β by ring, zero_add] using this.symm
      have h2 : (∫ y in (-β - 1)..(-β), hy_fn y) = ∫ y in (0 : ℝ)..1, hy_fn (-β - y) := by
        have h := intervalIntegral.integral_comp_sub_left hy_fn (-β) (a := (0 : ℝ)) (b := 1)
        rw [sub_zero] at h
        exact h.symm
      rw [h1, h2, ← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr_ae
      have hfin : ({(0 : ℝ), 1 - β, 1} : Set ℝ).Countable := by
        exact (Set.countable_singleton _).union ((Set.countable_singleton _).union (Set.countable_singleton _))
      filter_upwards [compl_mem_ae_iff.mpr (hfin.measure_zero volume)] with y hy hyI
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hyI
      have hy0 : y ≠ 0 := fun h => hy (by simp [h])
      have hy1 : y ≠ 1 - β := fun h => hy (by simp [h])
      have hy2 : y ≠ 1 := fun h => hy (by simp [h])
      have hfry : Int.fract y = y := Int.fract_eq_self.mpr ⟨hyI.1.le, lt_of_le_of_ne hyI.2 hy2⟩
      have hinv_x := fract_involution_iff hα0 hα1 hx0 hx1
      have hinv_y := fract_involution_iff hβ0 hβ1 (by rw [hfry]; exact hy0) (by rw [hfry]; exact hy1)
      have hf_eq : f (-α - x) (-β - y) = f x y := by
        have hix : 1 - 1 / √2 ≤ Int.fract (-α - x) ↔ 1 - 1 / √2 ≤ Int.fract x := hinv_x
        have hiy : 1 - 1 / √3 ≤ Int.fract (-β - y) ↔ 1 - 1 / √3 ≤ Int.fract y := hinv_y
        unfold f
        simp only [hix, hiy]
      have hΨ_eq : Ψ ((-α - x) + α) ((-β - y) + β) = -Ψ (x + α) (y + β) := by
        have h1' : (-α - x) + α = -x := by ring
        have h2' : (-β - y) + β = -y := by ring
        rw [h1', h2', hΨ_anti]
      unfold hy_fn
      rw [hΨ_eq, hf_eq]
      ring
    have hI_eq : (∫ x in (0 : ℝ)..1, I_in x) = -(∫ x in (0 : ℝ)..1, I_in x) := by
      have h1 : (∫ x in (0 : ℝ)..1, I_in x) = ∫ x in (-α - 1)..(-α), I_in x := by
        have := hI_in_per.intervalIntegral_add_eq (-α - 1) 0
        simpa [show (-α - 1) + 1 = -α by ring, zero_add] using this.symm
      have h2 : (∫ x in (-α - 1)..(-α), I_in x) = ∫ x in (0 : ℝ)..1, I_in (-α - x) := by
        have h := intervalIntegral.integral_comp_sub_left I_in (-α) (a := (0 : ℝ)) (b := 1)
        rw [sub_zero] at h
        exact h.symm
      conv_lhs => rw [h1, h2]
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr_ae
      have hfin : ({(0 : ℝ), 1 - α, 1} : Set ℝ).Countable := by
        exact (Set.countable_singleton _).union ((Set.countable_singleton _).union (Set.countable_singleton _))
      filter_upwards [compl_mem_ae_iff.mpr (hfin.measure_zero volume)] with x hx hxI
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hxI
      have hx0 : x ≠ 0 := fun h => hx (by simp [h])
      have hx1 : x ≠ 1 - α := fun h => hx (by simp [h])
      have hx2 : x ≠ 1 := fun h => hx (by simp [h])
      have hfrx : Int.fract x = x := Int.fract_eq_self.mpr ⟨hxI.1.le, lt_of_le_of_ne hxI.2 hx2⟩
      exact hI_in_anti x (by rw [hfrx]; exact hx0) (by rw [hfrx]; exact hx1)
    linarith
  refine ⟨W, Ψ, B, hB_nonneg, fun x y => mul_nonneg (hw_nonneg x) (hw_nonneg y), ?_,
    hΨ_cont, hΨ_per1, hΨ_per2, hΨ_bdd, hΨ_cohom, hInt_zero⟩
  intro x y hpos
  have hwx : 0 < w x := by
    by_contra h
    have h0 : w x = 0 := le_antisymm (not_lt.mp h) (hw_nonneg x)
    simp [W, h0] at hpos
  have hwy : 0 < w y := by
    by_contra h
    have h0 : w y = 0 := le_antisymm (not_lt.mp h) (hw_nonneg y)
    simp [W, h0] at hpos
  exact ⟨hw_supp x hwx, hw_supp y hwy⟩

/-! ## Section 4: Exact discrepancy increment, Abel summation bridge, and `main` -/

lemma inBeatty_iff_fract {x : ℝ} (hx : 1 < x) (hirr : Irrational x) (n : ℕ) :
    InBeatty x n ↔ 1 - 1 / x ≤ Int.fract ((n : ℝ) * (1 / x)) := by
  have hx0 : 0 < x := by linarith
  rw [OMA.R_oeis_a346308_R1_H3_R1.event_iff hx0 hirr]
  have hinv_pos : 0 < 1 / x := by positivity
  have hinv_lt : 1 / x < 1 := (div_lt_iff₀ hx0).mpr (by linarith)
  have hadd : ((n : ℝ) + 1) * (1 / x) =
      (⌊(n : ℝ) * (1 / x)⌋ : ℝ) + (Int.fract ((n : ℝ) * (1 / x)) + 1 / x) := by
    have := Int.floor_add_fract ((n : ℝ) * (1 / x))
    linarith
  have hfr_lo : 0 ≤ Int.fract ((n : ℝ) * (1 / x)) := Int.fract_nonneg _
  have hfr_hi : Int.fract ((n : ℝ) * (1 / x)) < 1 := Int.fract_lt_one _
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hle : ⌊((n : ℝ) + 1) * (1 / x)⌋ = ⌊(n : ℝ) * (1 / x)⌋ := by
      rw [Int.floor_eq_iff, hadd]
      constructor <;> linarith
    omega
  · intro hge
    have hge1 : ⌊(n : ℝ) * (1 / x)⌋ + 1 ≤ ⌊((n : ℝ) + 1) * (1 / x)⌋ := by
      rw [Int.le_floor, hadd]
      push_cast
      linarith
    omega

lemma disc_step (t : ℕ) :
    let C := Nat.count (fun m => InBeatty (√2) m ∧ InBeatty (√3) m)
    let D (n : ℕ) : ℝ := C n - n * (1 / √6)
    let f (x y : ℝ) : ℝ :=
      (if 1 - 1 / √2 ≤ Int.fract x ∧ 1 - 1 / √3 ≤ Int.fract y then 1 else 0) - 1 / √6
    D (t + 1) - D t = f ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) := by
  intro C D f
  obtain ⟨h2l, _, h3l, _, _, _⟩ := OMA.R_oeis_a346308_R1_H3_R1.roots_bounds
  have h2 := inBeatty_iff_fract (by linarith) irrational_sqrt_two t
  have h3 := inBeatty_iff_fract (by linarith) OMA.R_oeis_a346308_R1_H3_R1.irrThree t
  unfold D f C
  rw [Nat.count_succ, Nat.cast_add, Nat.cast_add, Nat.cast_one]
  simp only [h2, h3]
  split_ifs <;> push_cast <;> ring

lemma abel_summation (S b : ℕ → ℝ) (hb0 : b 0 = 0) (L : ℕ) (hL : 0 < L) :
    ∑ t ∈ Finset.range L, (S (t + 1) - S t) * b t =
      S L * b (L - 1) - ∑ t ∈ Finset.range (L - 1), S (t + 1) * (b (t + 1) - b t) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  clear hL
  induction m with
  | zero =>
    simp [hb0]
  | succ m ih =>
    have h1 : (m + 1).succ = (m + 1) + 1 := rfl
    rw [h1, Finset.sum_range_succ (fun t => (S (t + 1) - S t) * b t) (m + 1), ih]
    simp only [Nat.succ_sub_one]
    rw [Finset.sum_range_succ (fun t => S (t + 1) * (b (t + 1) - b t)) m]
    ring

lemma f_integral_zero :
    let f (x y : ℝ) : ℝ :=
      (if 1 - 1 / √2 ≤ Int.fract x ∧ 1 - 1 / √3 ≤ Int.fract y then 1 else 0) - 1 / √6
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (1 : ℝ) * f x y) = 0 := by
  intro f
  obtain ⟨h2l, _, h3l, _, _, _⟩ := OMA.R_oeis_a346308_R1_H3_R1.roots_bounds
  let α : ℝ := 1 / √2
  let β : ℝ := 1 / √3
  have hα0 : 0 < α := by unfold α; positivity
  have hα1 : α < 1 := by unfold α; rw [div_lt_iff₀ (by linarith)]; linarith
  have hβ0 : 0 < β := by unfold β; positivity
  have hβ1 : β < 1 := by unfold β; rw [div_lt_iff₀ (by linarith)]; linarith
  have hαβ : α * β = 1 / √6 := by
    unfold α β
    rw [← OMA.R_oeis_a346308_R1_H3_R1.sqrt_mul_eq]
    ring
  have hinner (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
      (∫ y in (0 : ℝ)..1, (1 : ℝ) * f x y) =
      (if 1 - α ≤ x then β else 0) - 1 / √6 := by
    have hfrx : Int.fract x = x := Int.fract_eq_self.mpr ⟨hx0, hx1⟩
    have hcongr : (∫ y in (0 : ℝ)..1, (1 : ℝ) * f x y) =
        ∫ y in (0 : ℝ)..1, ((if 1 - α ≤ x ∧ 1 - β ≤ y then (1 : ℝ) else 0) - 1 / √6) := by
      apply intervalIntegral.integral_congr_ae
      have hfin : ({(1 : ℝ)} : Set ℝ).Countable := Set.countable_singleton 1
      filter_upwards [compl_mem_ae_iff.mpr (hfin.measure_zero volume)] with y hy hyI
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hyI
      have hy1 : y < 1 := lt_of_le_of_ne hyI.2 (by simpa using hy)
      have hfry : Int.fract y = y := Int.fract_eq_self.mpr ⟨hyI.1.le, hy1⟩
      simp [f, hfrx, hfry, α, β]
    rw [hcongr]
    by_cases hx : 1 - α ≤ x
    · simp only [hx, true_and, ↓reduceIte]
      have hsplit : (∫ y in (0 : ℝ)..1, ((if 1 - β ≤ y then (1 : ℝ) else 0) - 1 / √6)) =
          (∫ y in (0 : ℝ)..(1 - β), ((if 1 - β ≤ y then (1 : ℝ) else 0) - 1 / √6)) +
          (∫ y in (1 - β)..1, ((if 1 - β ≤ y then (1 : ℝ) else 0) - 1 / √6)) := by
        have hi1 : IntervalIntegrable (fun y : ℝ => (if 1 - β ≤ y then (1 : ℝ) else 0) - 1 / √6)
            volume 0 (1 - β) := by
          refine IntervalIntegrable.congr_uIoo
            (intervalIntegrable_const (c := -(1 / √6))) fun y hy => ?_
          rw [Set.uIoo_of_le (by linarith)] at hy
          simp [not_le.mpr hy.2]
        have hi2 : IntervalIntegrable (fun y : ℝ => (if 1 - β ≤ y then (1 : ℝ) else 0) - 1 / √6)
            volume (1 - β) 1 := by
          refine IntervalIntegrable.congr_uIoo
            (intervalIntegrable_const (c := 1 - 1 / √6)) fun y hy => ?_
          rw [Set.uIoo_of_le (by linarith)] at hy
          simp [hy.1.le]
        exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
      rw [hsplit]
      have hleft : (∫ y in (0 : ℝ)..(1 - β), ((if 1 - β ≤ y then (1 : ℝ) else 0) - 1 / √6)) =
          (1 - β) * (-(1 / √6)) := by
        have : (∫ y in (0 : ℝ)..(1 - β), ((if 1 - β ≤ y then (1 : ℝ) else 0) - 1 / √6)) =
            ∫ _y in (0 : ℝ)..(1 - β), (-(1 / √6)) := by
          apply intervalIntegral.integral_congr_ae
          have hfin : ({1 - β} : Set ℝ).Countable := Set.countable_singleton _
          filter_upwards [compl_mem_ae_iff.mpr (hfin.measure_zero volume)] with y hy hyI
          rw [Set.uIoc_of_le (by linarith)] at hyI
          have hlt : y < 1 - β := lt_of_le_of_ne hyI.2 (by simpa using hy)
          simp [not_le.mpr hlt]
        rw [this, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      have hright : (∫ y in (1 - β)..1, ((if 1 - β ≤ y then (1 : ℝ) else 0) - 1 / √6)) =
          β * (1 - 1 / √6) := by
        have : (∫ y in (1 - β)..1, ((if 1 - β ≤ y then (1 : ℝ) else 0) - 1 / √6)) =
            ∫ _y in (1 - β)..1, (1 - 1 / √6) := by
          apply intervalIntegral.integral_congr_ae
          filter_upwards with y hyI
          rw [Set.uIoc_of_le (by linarith)] at hyI
          simp [hyI.1.le]
        rw [this, intervalIntegral.integral_const, smul_eq_mul]
        ring
      rw [hleft, hright]; ring
    · simp only [hx, false_and, ↓reduceIte, zero_sub, intervalIntegral.integral_const,
        smul_eq_mul, sub_zero, one_mul]
  have houter : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (1 : ℝ) * f x y) =
      ∫ x in (0 : ℝ)..1, ((if 1 - α ≤ x then β else 0) - 1 / √6) := by
    apply intervalIntegral.integral_congr_ae
    have hfin : ({(1 : ℝ)} : Set ℝ).Countable := Set.countable_singleton 1
    filter_upwards [compl_mem_ae_iff.mpr (hfin.measure_zero volume)] with x hx hxI
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hxI
    exact hinner x hxI.1.le (lt_of_le_of_ne hxI.2 (by simpa using hx))
  rw [houter]
  have hi1 : IntervalIntegrable (fun x : ℝ => (if 1 - α ≤ x then β else 0) - 1 / √6)
      volume 0 (1 - α) := by
    refine IntervalIntegrable.congr_uIoo (intervalIntegrable_const (c := -(1 / √6))) fun x hx => ?_
    rw [Set.uIoo_of_le (by linarith)] at hx
    simp [not_le.mpr hx.2]
  have hi2 : IntervalIntegrable (fun x : ℝ => (if 1 - α ≤ x then β else 0) - 1 / √6)
      volume (1 - α) 1 := by
    refine IntervalIntegrable.congr_uIoo (intervalIntegrable_const (c := β - 1 / √6)) fun x hx => ?_
    rw [Set.uIoo_of_le (by linarith)] at hx
    simp [hx.1.le]
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hleft : (∫ x in (0 : ℝ)..(1 - α), ((if 1 - α ≤ x then β else 0) - 1 / √6)) =
      (1 - α) * (-(1 / √6)) := by
    have : (∫ x in (0 : ℝ)..(1 - α), ((if 1 - α ≤ x then β else 0) - 1 / √6)) =
        ∫ _x in (0 : ℝ)..(1 - α), (-(1 / √6)) := by
      apply intervalIntegral.integral_congr_ae
      have hfin : ({1 - α} : Set ℝ).Countable := Set.countable_singleton _
      filter_upwards [compl_mem_ae_iff.mpr (hfin.measure_zero volume)] with x hx hxI
      rw [Set.uIoc_of_le (by linarith)] at hxI
      have hlt : x < 1 - α := lt_of_le_of_ne hxI.2 (by simpa using hx)
      simp [not_le.mpr hlt]
    rw [this, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hright : (∫ x in (1 - α)..1, ((if 1 - α ≤ x then β else 0) - 1 / √6)) =
      α * (β - 1 / √6) := by
    have : (∫ x in (1 - α)..1, ((if 1 - α ≤ x then β else 0) - 1 / √6)) =
        ∫ _x in (1 - α)..1, (β - 1 / √6) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards with x hxI
      rw [Set.uIoc_of_le (by linarith)] at hxI
      simp [hxI.1.le]
    rw [this, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hleft, hright]
  linarith [hαβ]

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_oeis_a346308_R1_H3_R1.H1 := by
  intro hweyl hces
  change ∀ N : ℕ, ∃ M > N, ∃ t > M, ∃ u v : ℤ,
    10 * (M : ℝ) * |(t : ℝ) * (1 / √2) - u| < 1 ∧
    10 * (M : ℝ) * |(t : ℝ) * (1 / √3) - v| < 1 ∧
    ∃ i j : ℕ, 0 < i ∧ i ≤ M ∧ 0 < j ∧ j ≤ M ∧
      2 * ((Nat.count (fun m => InBeatty (√2) m ∧ InBeatty (√3) m) t : ℝ) - t * (1 / √6)) ≤
        ((Nat.count (fun m => InBeatty (√2) m ∧ InBeatty (√3) m) j : ℝ) - j * (1 / √6)) -
        ((Nat.count (fun m => InBeatty (√2) m ∧ InBeatty (√3) m) i : ℝ) - i * (1 / √6))
  let C := Nat.count (fun m => InBeatty (√2) m ∧ InBeatty (√3) m)
  let D (n : ℕ) : ℝ := C n - n * (1 / √6)
  let f (x y : ℝ) : ℝ :=
    (if 1 - 1 / √2 ≤ Int.fract x ∧ 1 - 1 / √3 ≤ Int.fract y then 1 else 0) - 1 / √6
  have hD0 : D 0 = 0 := by simp [D, C]
  have hD_div_zero : Tendsto (fun L : ℕ => D L / (L : ℝ)) atTop (nhds 0) := by
    have h1 := hweyl (fun _ _ => (1 : ℝ)) continuous_const (fun _ _ => rfl) (fun _ _ => rfl)
    rw [f_integral_zero] at h1
    refine h1.congr' ?_
    filter_upwards with L
    have hsum : ∑ t ∈ Finset.range L, (1 : ℝ) * f ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) = D L := by
      have hstep : ∀ t : ℕ, (1 : ℝ) * f ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) = D (t + 1) - D t := by
        intro t; rw [one_mul]; exact (disc_step t).symm
      simp_rw [hstep, Finset.sum_range_sub, hD0, sub_zero]
    rw [hsum, one_div_mul_eq_div]
  obtain ⟨K, hK⟩ := hces
  let K' : ℝ := max K 0
  have hK'_nonneg : 0 ≤ K' := le_max_right K 0
  have hK_le : K ≤ K' := le_max_left K 0
  intro N
  obtain ⟨k, hk⟩ := exists_nat_gt (8 * (K' + 2))
  obtain ⟨i, j, hi, hj, hspan⟩ := OMA.R_oeis_a346308_R1_H3_R1.width k
  change D i + (k : ℝ) / 4 ≤ D j at hspan
  let M : ℕ := max (N + 1) (max i j)
  have hMN : M > N := lt_of_lt_of_le (Nat.lt_succ_self N) (le_max_left _ _)
  have hMpos : 0 < M := by omega
  have hiM : i ≤ M := (le_max_left i j).trans (le_max_right _ _)
  have hjM : j ≤ M := (le_max_right i j).trans (le_max_right _ _)
  have hwidth : 2 * (K' + 2) ≤ D j - D i := by linarith
  obtain ⟨W, Ψ, B, hB_nonneg, hW_nonneg, hW_supp, hΨ_cont, hΨ_per1, hΨ_per2,
      hΨ_bdd, hΨ_cohom, hInt_zero⟩ := cohomological_return_kernel M hMpos
  -- W vanishes on [1, M] by distance_to_integer
  have hW_vanish (t : ℕ) (ht0 : 0 < t) (htM : t ≤ M) :
      W ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) = 0 := by
    by_contra hne
    have hpos : 0 < W ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) :=
      lt_of_le_of_ne (hW_nonneg _ _) (Ne.symm hne)
    obtain ⟨⟨u, hu⟩, _⟩ := hW_supp _ _ hpos
    obtain ⟨h2l, _, _, _, _, _⟩ := OMA.R_oeis_a346308_R1_H3_R1.roots_bounds
    have hsq : (2 : ℝ) * (1 / √2) ^ 2 = 1 := by
      have h2 := sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      field_simp [(by linarith : (0 : ℝ) < √2).ne']
      linarith
    have hdist := OMA.R_oeis_a346308_R1_H3_R1.distance_to_integer
      (by rw [one_div]; exact irrational_sqrt_two.inv)
      (by positivity)
      ((div_le_iff₀ (by linarith)).mpr (by linarith))
      2 (by decide) (by decide) hsq M t ht0 htM u
    linarith
  -- (1/L) ∑_{t ∈ Ico (M+1) L} W(tα, tβ) → 1
  have hW_avg : Tendsto
      (fun L : ℕ => (1 / (L : ℝ)) *
        ∑ t ∈ Finset.Ico (M + 1) L, W ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)))
      atTop (nhds 1) := by
    have htele (L : ℕ) (hL : M + 1 ≤ L) :
        ∑ t ∈ Finset.Ico (M + 1) L, W ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) =
          (L : ℝ) + (Ψ ((L : ℝ) * (1 / √2)) ((L : ℝ) * (1 / √3)) - Ψ 0 0) - W 0 0 := by
      have hsplit : ∑ t ∈ Finset.range L, W ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) =
          (∑ t ∈ Finset.range (M + 1), W ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3))) +
          (∑ t ∈ Finset.Ico (M + 1) L, W ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3))) :=
        (Finset.sum_range_add_sum_Ico _ hL).symm
      have hpref : ∑ t ∈ Finset.range (M + 1), W ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) = W 0 0 := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro t ht ht0
          exact hW_vanish t (Nat.pos_of_ne_zero ht0) (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))
        · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos M)) h0
      have hfull : ∑ t ∈ Finset.range L, (W ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) - 1) =
          Ψ ((L : ℝ) * (1 / √2)) ((L : ℝ) * (1 / √3)) - Ψ 0 0 := by
        have hstep : ∀ t : ℕ, W ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) - 1 =
            Ψ (((t + 1 : ℕ) : ℝ) * (1 / √2)) (((t + 1 : ℕ) : ℝ) * (1 / √3)) -
            Ψ ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) := by
          intro t
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_mul, one_mul]
          exact (hΨ_cohom _ _).symm
        simp_rw [hstep]
        simpa using Finset.sum_range_sub (fun t : ℕ => Ψ ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3))) L
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hfull
      linarith
    have hrem : Tendsto
        (fun L : ℕ => (Ψ ((L : ℝ) * (1 / √2)) ((L : ℝ) * (1 / √3)) - Ψ 0 0 - W 0 0) / (L : ℝ))
        atTop (nhds 0) := by
      refine squeeze_zero_norm (a := fun L : ℕ => (2 * B + W 0 0) / (L : ℝ)) (fun L => ?_) ?_
      · rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg L)
        have h1 := hΨ_bdd ((L : ℝ) * (1 / √2)) ((L : ℝ) * (1 / √3))
        have h2 := hΨ_bdd 0 0
        have h3 := hW_nonneg 0 0
        rw [abs_le] at h1 h2 ⊢
        constructor <;> linarith
      · simpa using (tendsto_const_div_atTop_nhds_zero_nat (2 * B + W 0 0))
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add hrem
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (M + 1)] with L hL
    have hLpos : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [htele L hL]
    field_simp [hLpos]
    ring
  -- (1/L) ∑_{t < L} (W(tα, tβ) - 1) * D t → 0 via Abel summation + H1 + exact integral vanishing
  have hWD_diff : Tendsto
      (fun L : ℕ => (1 / (L : ℝ)) *
        ∑ t ∈ Finset.range L, (W ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) - 1) * D t)
      atTop (nhds 0) := by
    have hg_cont : Continuous (fun p : ℝ × ℝ => Ψ (p.1 + 1 / √2) (p.2 + 1 / √3)) :=
      hΨ_cont.comp ((continuous_fst.add continuous_const).prodMk (continuous_snd.add continuous_const))
    have hg_per1 : ∀ x y : ℝ, Ψ ((x + 1) + 1 / √2) (y + 1 / √3) = Ψ (x + 1 / √2) (y + 1 / √3) := by
      intro x y; rw [show (x + 1) + 1 / √2 = (x + 1 / √2) + 1 by ring, hΨ_per1]
    have hg_per2 : ∀ x y : ℝ, Ψ (x + 1 / √2) ((y + 1) + 1 / √3) = Ψ (x + 1 / √2) (y + 1 / √3) := by
      intro x y; rw [show (y + 1) + 1 / √3 = (y + 1 / √3) + 1 by ring, hΨ_per2]
    have hweylΨ := hweyl (fun x y => Ψ (x + 1 / √2) (y + 1 / √3)) hg_cont hg_per1 hg_per2
    rw [hInt_zero] at hweylΨ
    -- Shift L ↦ L - 1 and rescale by (L - 1) / L → 1
    have hshift : Tendsto
        (fun L : ℕ => (1 / (L : ℝ)) *
          ∑ t ∈ Finset.range (L - 1),
            Ψ (((t + 1 : ℕ) : ℝ) * (1 / √2)) (((t + 1 : ℕ) : ℝ) * (1 / √3)) * (D (t + 1) - D t))
        atTop (nhds 0) := by
      have hsub1 : Tendsto (fun L : ℕ => L - 1) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b => ⟨b + 1, fun a ha => by omega⟩
      have h1 := hweylΨ.comp hsub1
      have hratio : Tendsto (fun L : ℕ => ((L - 1 : ℕ) : ℝ) / (L : ℝ)) atTop (nhds 1) := by
        have hinv : Tendsto (fun L : ℕ => (1 : ℝ) - 1 / (L : ℝ)) atTop (nhds 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
        refine hinv.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with L hL
        have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [Nat.cast_sub hL, Nat.cast_one]
        field_simp [hLne]
      have hmul := hratio.mul h1
      rw [mul_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 2] with L hL
      have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hLm1 : ((L - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsum_eq : ∑ t ∈ Finset.range (L - 1),
          Ψ ((t : ℝ) * (1 / √2) + 1 / √2) ((t : ℝ) * (1 / √3) + 1 / √3) *
            f ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) =
          ∑ t ∈ Finset.range (L - 1),
            Ψ (((t + 1 : ℕ) : ℝ) * (1 / √2)) (((t + 1 : ℕ) : ℝ) * (1 / √3)) * (D (t + 1) - D t) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_mul, one_mul, disc_step t]
      change (((L - 1 : ℕ) : ℝ) / (L : ℝ)) * ((1 / ((L - 1 : ℕ) : ℝ)) * _) = _
      rw [hsum_eq]
      field_simp [hLne, hLm1]
    -- Boundary term Ψ(Lα, Lβ) * D(L - 1) / L → 0
    have hbdry : Tendsto
        (fun L : ℕ => Ψ ((L : ℝ) * (1 / √2)) ((L : ℝ) * (1 / √3)) * D (L - 1) / (L : ℝ))
        atTop (nhds 0) := by
      have hsub1 : Tendsto (fun L : ℕ => L - 1) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b => ⟨b + 1, fun a ha => by omega⟩
      have hD_shift : Tendsto (fun L : ℕ => |D (L - 1) / (L : ℝ)|) atTop (nhds 0) := by
        have h1 := (hD_div_zero.comp hsub1).abs
        have hratio : Tendsto (fun L : ℕ => ((L - 1 : ℕ) : ℝ) / (L : ℝ)) atTop (nhds 1) := by
          have hinv : Tendsto (fun L : ℕ => (1 : ℝ) - 1 / (L : ℝ)) atTop (nhds 1) := by
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
          refine hinv.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop 1] with L hL
          have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [Nat.cast_sub hL, Nat.cast_one]
          field_simp [hLne]
        have h2 := hratio.mul h1
        rw [abs_zero, mul_zero] at h2
        refine h2.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 2] with L hL
        have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
        have hLm1 : (0 : ℝ) < ((L - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        change (((L - 1 : ℕ) : ℝ) / (L : ℝ)) * |D (L - 1) / ((L - 1 : ℕ) : ℝ)| = |D (L - 1) / (L : ℝ)|
        rw [abs_div, abs_div, abs_of_pos hLm1, abs_of_pos hLpos]
        field_simp [hLpos.ne', hLm1.ne']
      refine squeeze_zero_norm (a := fun L : ℕ => B * |D (L - 1) / (L : ℝ)|) (fun L => ?_) ?_
      · rw [Real.norm_eq_abs, mul_div_assoc, abs_mul]
        exact mul_le_mul_of_nonneg_right (hΨ_bdd _ _) (abs_nonneg _)
      · simpa using hD_shift.const_mul B
    have hcomb := hbdry.sub hshift
    rw [sub_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    have habel := abel_summation
      (fun t : ℕ => Ψ ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3))) D hD0 L (by omega)
    have hterm_eq : ∑ t ∈ Finset.range L, (W ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) - 1) * D t =
        ∑ t ∈ Finset.range L,
          (Ψ (((t + 1 : ℕ) : ℝ) * (1 / √2)) (((t + 1 : ℕ) : ℝ) * (1 / √3)) -
            Ψ ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3))) * D t := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_mul, one_mul, hΨ_cohom]
    rw [hterm_eq, habel]
    ring
  -- Extract L > M with both limits tight and ∑_{t < L} D t ≤ L * K'
  have hratio_lt : (K' + 1) / (K' + 2) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hev1 : ∀ᶠ (L : ℕ) in atTop,
      (K' + 1) / (K' + 2) <
        (1 / (L : ℝ)) * ∑ t ∈ Finset.Ico (M + 1) L, W ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) :=
    hW_avg.eventually (lt_mem_nhds hratio_lt)
  have hev2 : ∀ᶠ (L : ℕ) in atTop,
      (1 / (L : ℝ)) * ∑ t ∈ Finset.range L,
        (W ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) - 1) * D t < 1 :=
    hWD_diff.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨L1, hL1⟩ := (Filter.eventually_atTop.mp (hev1.and hev2))
  obtain ⟨L, hLgt, hLces⟩ := hK (max L1 (M + 1))
  have hL_ge1 : L1 ≤ L := (le_max_left _ _).trans hLgt.le
  have hL_geM : M + 1 ≤ L := (le_max_right _ _).trans hLgt.le
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  obtain ⟨hW_big, hWD_small⟩ := hL1 L hL_ge1
  have hsumWD_eq :
      ∑ t ∈ Finset.Ico (M + 1) L, W ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) * D t =
      ∑ t ∈ Finset.range L, W ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) * D t := by
    rw [← Finset.sum_range_add_sum_Ico _ hL_geM]
    have hpref0 : ∑ t ∈ Finset.range (M + 1),
        W ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) * D t = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      by_cases ht0 : t = 0
      · subst ht0; simp [hD0]
      · rw [hW_vanish t (Nat.pos_of_ne_zero ht0) (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)), zero_mul]
    rw [hpref0, zero_add]
  have hsumWD_le :
      ∑ t ∈ Finset.Ico (M + 1) L, W ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) * D t <
      (K' + 2) * ∑ t ∈ Finset.Ico (M + 1) L, W ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) := by
    have h1 : ∑ t ∈ Finset.range L,
        (W ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) - 1) * D t < (L : ℝ) := by
      have hm := mul_lt_mul_of_pos_right hWD_small hLpos
      rw [one_mul] at hm
      have hl : (1 / (L : ℝ)) *
          (∑ t ∈ Finset.range L, (W ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) - 1) * D t) *
          (L : ℝ) =
          ∑ t ∈ Finset.range L, (W ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) - 1) * D t := by
        rw [one_div, mul_right_comm, inv_mul_cancel₀ hLpos.ne', one_mul]
      linarith
    have h2 : ∑ t ∈ Finset.range L, W ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) * D t -
        ∑ t ∈ Finset.range L, D t < (L : ℝ) := by
      simpa [sub_mul, one_mul, Finset.sum_sub_distrib] using h1
    have h3 : ∑ t ∈ Finset.range L, D t ≤ (L : ℝ) * K' :=
      hLces.trans (mul_le_mul_of_nonneg_left hK_le hLpos.le)
    have h4 : ∑ t ∈ Finset.Ico (M + 1) L, W ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) * D t <
        (K' + 1) * (L : ℝ) := by
      rw [hsumWD_eq]; linarith
    have h5 : (K' + 1) * (L : ℝ) <
        (K' + 2) * ∑ t ∈ Finset.Ico (M + 1) L, W ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) := by
      have hmul := mul_lt_mul_of_pos_right hW_big (show 0 < (K' + 2) * (L : ℝ) by positivity)
      have hlhs : (K' + 1) / (K' + 2) * ((K' + 2) * (L : ℝ)) = (K' + 1) * (L : ℝ) := by
        rw [← mul_assoc, div_mul_cancel₀ _ (by linarith)]
      have hrhs : (1 / (L : ℝ)) *
          (∑ t ∈ Finset.Ico (M + 1) L, W ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3))) *
          ((K' + 2) * (L : ℝ)) =
          (K' + 2) * ∑ t ∈ Finset.Ico (M + 1) L, W ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) := by
        calc (1 / (L : ℝ)) *
              (∑ t ∈ Finset.Ico (M + 1) L, W ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3))) *
              ((K' + 2) * (L : ℝ))
            = ((1 / (L : ℝ)) * (L : ℝ)) *
              ((K' + 2) * ∑ t ∈ Finset.Ico (M + 1) L, W ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3))) := by ring
          _ = (K' + 2) * ∑ t ∈ Finset.Ico (M + 1) L, W ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) := by
              rw [one_div_mul_cancel hLpos.ne', one_mul]
      linarith
    exact h4.trans h5
  -- By averaging, some t ∈ Ico (M + 1) L has W(tα, tβ) > 0 and D t ≤ K' + 2
  have hex : ∃ t ∈ Finset.Ico (M + 1) L,
      0 < W ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) ∧ D t ≤ K' + 2 := by
    by_contra hnone
    push Not at hnone
    have hge : (K' + 2) * ∑ t ∈ Finset.Ico (M + 1) L, W ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) ≤
        ∑ t ∈ Finset.Ico (M + 1) L, W ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) * D t := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t ht => ?_
      by_cases hw0 : W ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) = 0
      · rw [hw0]; simp
      · have hwpos : 0 < W ((t : ℝ) * (1 / √2)) ((t : ℝ) * (1 / √3)) :=
          lt_of_le_of_ne (hW_nonneg _ _) (Ne.symm hw0)
        have hdt := hnone t ht hwpos
        nlinarith
    linarith
  obtain ⟨t, ht_mem, ht_Wpos, ht_Dle⟩ := hex
  have htM : t > M := by
    have := (Finset.mem_Ico.mp ht_mem).1
    omega
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := hW_supp _ _ ht_Wpos
  exact ⟨M, hMN, t, htM, u, v, hu, hv, i, j, hi, hiM, hj, hjM, by linarith⟩

end OMA.R_oeis_a346308_R1_H3_R1_H1_R1
