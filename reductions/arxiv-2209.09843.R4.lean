import OMAStatements.S_arxiv_2209_09843
import Mathlib

-- Reduction arxiv-2209.09843.R4 of Ghidelli's unfair 0-1-polynomials conjecture.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- THE NORMALISATION IS ELEMENTARY AND THE GLUE PROVES IT. When neither factor has a vanishing
-- constant term, the following is forced, with no analysis and no algebraic number theory:
--   * `(P*Q).coeff 0 = P.coeff 0 * Q.coeff 0` is nonzero, hence equal to 1;
--   * every coefficient of `P*Q` dominates a single product, since all the terms of
--     `coeff_mul` are nonnegative: `P.coeff k * Q.coeff 0 ≤ (P*Q).coeff k ≤ 1`;
--   * taking `k` to be the degree of `P`, where monicity gives `P.coeff k = 1`, yields
--     `Q.coeff 0 ≤ 1`, and symmetrically `P.coeff 0 ≤ 1`;
--   * with `P.coeff 0 * Q.coeff 0 = 1` and both factors in `(0,1]`, BOTH constant terms are
--     exactly 1, and then `P.coeff k ≤ 1` and `Q.coeff k ≤ 1` for every `k`.
-- So the hard part of the conjecture is never "the coefficients are at most one" - that is three
-- lines of positivity - it is the gap between `[0,1]` and `{0,1}`. My glue proves the whole
-- normalisation and hands the steps coefficients already known to be normalised and bounded.
--
-- THE DICHOTOMY THAT REMAINS IS ABOUT COLLISIONS, and it is the real structure of the problem.
-- Since the coefficients are nonnegative there is no cancellation: `(P*Q).coeff k` is a SUM of
-- products over the pairs with `i + j = k`. If every `k` is hit by at most one pair of support
-- indices, each such product is itself `0` or `1`, and the conclusion is within reach of
-- elementary induction - that is H2. A fractional coefficient can only survive where two or more
-- products share a `k` and add to one, for instance `(1/2) * 1 + (1/2) * 1 = 1`; that is H3, and
-- it is where every known counterexample attempt and every hard case of the paper lives.
--
-- THE VANISHING CASE IS BOOKKEEPING, DELIBERATELY LEFT AS ITS OWN STEP. If `P.coeff 0 = 0` then
-- `X` divides `P`, and writing `P = X^a * P'`, `Q = X^b * Q'` with `P'`, `Q'` of nonzero constant
-- term leaves both the hypothesis and the conclusion unchanged, since multiplying by a power of
-- `X` only shifts coefficients and inserts zeros. H1 is that reduction. It is routine rather than
-- deep, and separating it keeps the other two steps free of the shift algebra.

namespace OMA.R_arxiv_2209_09843_R4

open Polynomial
open OMA.S_arxiv_2209_09843

/-- **The vanishing constant term case.** The conjecture when `P` or `Q` has no constant term.

Routine, and a prover should treat it as such: `X` divides the factor whose constant term vanishes,
so write `P = X^a * P'` and `Q = X^b * Q'` with `P'.coeff 0 ≠ 0 ≠ Q'.coeff 0`. Then
`P * Q = X^(a+b) * (P' * Q')`, and since multiplying by a power of `X` shifts coefficients and pads
with zeros, `P*Q` has coefficients in `{0,1}` exactly when `P'*Q'` does, while `P` has coefficients
in `{0,1}` exactly when `P'` does. The case therefore collapses onto the nonvanishing case, which
is what the other two steps cover. Note monicity and nonnegativity are inherited by `P'` and `Q'`.
-/
def H1 : Prop :=
  ∀ P Q : ℝ[X], P.Monic → Q.Monic → (∀ i, 0 ≤ P.coeff i) → (∀ i, 0 ≤ Q.coeff i) →
    ZeroOne (P * Q) → (P.coeff 0 = 0 ∨ Q.coeff 0 = 0) → ZeroOne P ∧ ZeroOne Q

/-- **The collision-free case.** Normalised and bounded coefficients, and no index of the product is
reached by two different pairs of support indices.

Here each coefficient of the product IS a single product `P.coeff i * Q.coeff j`, so it is `0` or
`1` on the nose, and the information propagates: with `P.coeff 0 = Q.coeff 0 = 1`, the index `(i,0)`
gives `P.coeff i ∈ {0,1}` directly. The step is stated with the collision-freeness as a hypothesis
rather than derived, so that a prover may argue by induction on the support without worrying about
how the two cases divide. -/
def H2 : Prop :=
  ∀ P Q : ℝ[X], P.Monic → Q.Monic → (∀ i, 0 ≤ P.coeff i) → (∀ i, 0 ≤ Q.coeff i) →
    ZeroOne (P * Q) → P.coeff 0 = 1 → Q.coeff 0 = 1 →
    (∀ i, P.coeff i ≤ 1) → (∀ i, Q.coeff i ≤ 1) →
    (¬ ∃ i₁ j₁ i₂ j₂ : ℕ, i₁ + j₁ = i₂ + j₂ ∧ (i₁, j₁) ≠ (i₂, j₂) ∧
        P.coeff i₁ ≠ 0 ∧ Q.coeff j₁ ≠ 0 ∧ P.coeff i₂ ≠ 0 ∧ Q.coeff j₂ ≠ 0) →
    ZeroOne P ∧ ZeroOne Q

/-- **The colliding case.** The same, when some index of the product is reached by two different
pairs of support indices.

This is the heart of the conjecture. Two or more products sharing an index can sum to `1` without
any of them being `0` or `1` - `(1/2)*1 + (1/2)*1 = 1` is the shape to beat - so a fractional
coefficient can only hide here, and this is the case the linear-recurrence and numerical arguments
of the paper are built for. The normalisation `P.coeff 0 = Q.coeff 0 = 1` and the bounds are given,
which is exactly the setting in which the recurrence for the coefficients has bounded data. -/
def H3 : Prop :=
  ∀ P Q : ℝ[X], P.Monic → Q.Monic → (∀ i, 0 ≤ P.coeff i) → (∀ i, 0 ≤ Q.coeff i) →
    ZeroOne (P * Q) → P.coeff 0 = 1 → Q.coeff 0 = 1 →
    (∀ i, P.coeff i ≤ 1) → (∀ i, Q.coeff i ≤ 1) →
    (∃ i₁ j₁ i₂ j₂ : ℕ, i₁ + j₁ = i₂ + j₂ ∧ (i₁, j₁) ≠ (i₂, j₂) ∧
        P.coeff i₁ ≠ 0 ∧ Q.coeff j₁ ≠ 0 ∧ P.coeff i₂ ≠ 0 ∧ Q.coeff j₂ ≠ 0) →
    ZeroOne P ∧ ZeroOne Q

/-- Each coefficient of a nonnegative product dominates the single term `P.coeff k * Q.coeff 0`. -/
private lemma coeff_ge (P Q : ℝ[X]) (hPn : ∀ i, 0 ≤ P.coeff i) (hQn : ∀ i, 0 ≤ Q.coeff i)
    (k : ℕ) : P.coeff k * Q.coeff 0 ≤ (P * Q).coeff k := by
  rw [Polynomial.coeff_mul]
  have hmem : ((k, 0) : ℕ × ℕ) ∈ Finset.HasAntidiagonal.antidiagonal k := by simp
  have := Finset.single_le_sum (f := fun x : ℕ × ℕ => P.coeff x.1 * Q.coeff x.2)
    (fun x _ => mul_nonneg (hPn x.1) (hQn x.2)) hmem
  simpa using this

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2209_09843.main := by
  intro h1 h2 h3 P Q hP hQ hPn hQn hz
  by_cases hzero : P.coeff 0 = 0 ∨ Q.coeff 0 = 0
  · exact h1 P Q hP hQ hPn hQn hz hzero
  push_neg at hzero
  obtain ⟨hP0, hQ0⟩ := hzero
  -- the constant term of the product is nonzero, hence 1
  have hprod0 : P.coeff 0 * Q.coeff 0 = 1 := by
    have h := hz 0
    rw [Polynomial.mul_coeff_zero] at h
    rcases h with h | h
    · exact absurd h (mul_ne_zero hP0 hQ0)
    · exact h
  have hP0pos : 0 < P.coeff 0 := lt_of_le_of_ne (hPn 0) (Ne.symm hP0)
  have hQ0pos : 0 < Q.coeff 0 := lt_of_le_of_ne (hQn 0) (Ne.symm hQ0)
  -- every coefficient times the other constant term is at most one
  have key : ∀ k, P.coeff k * Q.coeff 0 ≤ 1 := by
    intro k
    refine (coeff_ge P Q hPn hQn k).trans ?_
    rcases hz k with h | h
    · rw [h]; norm_num
    · rw [h]
  have key' : ∀ k, Q.coeff k * P.coeff 0 ≤ 1 := by
    intro k
    have hzc : ZeroOne (Q * P) := by rwa [mul_comm]
    refine (coeff_ge Q P hQn hPn k).trans ?_
    rcases hzc k with h | h
    · rw [h]; norm_num
    · rw [h]
  -- monicity at the top degree forces each constant term to be at most one
  have hQle : Q.coeff 0 ≤ 1 := by
    have := key P.natDegree
    rwa [hP.coeff_natDegree, one_mul] at this
  have hPle : P.coeff 0 ≤ 1 := by
    have := key' Q.natDegree
    rwa [hQ.coeff_natDegree, one_mul] at this
  have hP0eq : P.coeff 0 = 1 := by nlinarith
  have hQ0eq : Q.coeff 0 = 1 := by nlinarith
  have hPb : ∀ i, P.coeff i ≤ 1 := by
    intro i; have := key i; rwa [hQ0eq, mul_one] at this
  have hQb : ∀ i, Q.coeff i ≤ 1 := by
    intro i; have := key' i; rwa [hP0eq, mul_one] at this
  by_cases hcol : ∃ i₁ j₁ i₂ j₂ : ℕ, i₁ + j₁ = i₂ + j₂ ∧ (i₁, j₁) ≠ (i₂, j₂) ∧
      P.coeff i₁ ≠ 0 ∧ Q.coeff j₁ ≠ 0 ∧ P.coeff i₂ ≠ 0 ∧ Q.coeff j₂ ≠ 0
  · exact h3 P Q hP hQ hPn hQn hz hP0eq hQ0eq hPb hQb hcol
  · exact h2 P Q hP hQ hPn hQn hz hP0eq hQ0eq hPb hQb hcol

end OMA.R_arxiv_2209_09843_R4
