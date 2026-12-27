import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Factor the one-sided positive-determinant unit-ball equilibrium count H3 into
three components:
1. H1: Exact Cayley-Hamilton spectral conditioning and Frobenius bounds for
   the 3x3 symmetric traceless Hessian matrix M at each equilibrium x in U,
   yielding an explicit rational-algebraic conditioning number kappa(x) >= 3/2.
2. H2: Quantitative algebraic Taylor separation and pairwise-disjoint isolation
   balls B(x, rho(x)) of radius rho(x) = r(x) / (320 * kappa(x)) around every
   equilibrium x in U, with explicit linear and boundary lower bounds on ||F||.
3. H3: Polynomial bound on U equipped with the explicit spectral conditioning
   invariants and pairwise-disjoint quantitative isolation balls.
-/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1

open scoped RealInnerProductSpace BigOperators

/-- Exact Cayley-Hamilton spectral conditioning and Frobenius bounds for the
3x3 symmetric traceless Hessian M with det M > 0. -/
def H1 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  ∀ (n : ℕ), 4 ≤ n →
    ∀ (q : Fin n → ℝ) (a : Fin n → E) (x : E),
      (∀ j, 1 < ⟪a j, a j⟫) →
      (∀ j, q j ≠ 0) →
      ⟪x, x⟫ < 1 →
      let u : Fin n → ℝ := fun j => ‖x - a j‖⁻¹
      let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun r c =>
        (if r = c then ∑ j, q j * u j ^ 3 else 0) -
        3 * ∑ j, q j * u j ^ 5 * (x r - a j r) * (x c - a j c))
      M.transpose = M → M.trace = 0 → 0 < M.det →
      let A : ℝ := ∑ j, |q j| * u j ^ 2
      let S : ℝ := ∑ r : Fin 3, ∑ c : Fin 3, M r c ^ 2
      ∃ r : ℝ,
        0 < r ∧ (∀ j, r ≤ ‖x - a j‖) ∧ (∃ j, r = ‖x - a j‖) ∧
        0 < A ∧ 0 < S ∧
        S ≤ 6 * (A / r) ^ 2 ∧
        54 * M.det ^ 2 ≤ S ^ 3 ∧
        (let κ : ℝ := A * S / (2 * r * M.det)
         3 / 2 ≤ κ ∧
         ∀ (v : E),
           2 * M.det * ‖v‖ ≤ S * ‖WithLp.toLp 2 (fun i : Fin 3 => ∑ c : Fin 3, M i c * v c)‖ ∧
           A * ‖v‖ ≤ κ * r * ‖WithLp.toLp 2 (fun i : Fin 3 => ∑ c : Fin 3, M i c * v c)‖)

/-- Quantitative algebraic Taylor remainder bound, boundary field lower bound,
and pairwise-disjoint isolation balls of radius r(x) / (320 * kappa(x)). -/
def H2 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  ∀ (n : ℕ), 4 ≤ n →
    ∀ (q : Fin n → ℝ) (a : Fin n → E) (U : Finset E) (r κ : E → ℝ),
      (∀ j, 1 < ⟪a j, a j⟫) →
      (∀ j, q j ≠ 0) →
      (∀ x ∈ U,
        let u : Fin n → ℝ := fun j => ‖x - a j‖⁻¹
        let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun r c =>
          (if r = c then ∑ j, q j * u j ^ 3 else 0) -
          3 * ∑ j, q j * u j ^ 5 * (x r - a j r) * (x c - a j c))
        let A : ℝ := ∑ j, |q j| * u j ^ 2
        ⟪x, x⟫ < 1 ∧
        (∑ j, (q j * u j ^ 3) • (x - a j)) = 0 ∧
        0 < r x ∧ (∀ j, r x ≤ ‖x - a j‖) ∧
        3 / 2 ≤ κ x ∧
        ∀ (v : E), A * ‖v‖ ≤ κ x * r x *
          ‖WithLp.toLp 2 (fun i : Fin 3 => ∑ c : Fin 3, M i c * v c)‖) →
      let F : E → E := fun y => ∑ j, (q j * ‖y - a j‖⁻¹ ^ 3) • (y - a j)
      let ρ : E → ℝ := fun x => r x / (320 * κ x)
      (∀ x ∈ U,
        let A : ℝ := ∑ j, |q j| * ‖x - a j‖⁻¹ ^ 2
        0 < ρ x ∧
        (∀ y : E, ‖y - x‖ ≤ 2 * ρ x →
          (∀ j, 3 / 4 * ‖x - a j‖ ≤ ‖y - a j‖ ∧ ‖y - a j‖ ≤ 5 / 4 * ‖x - a j‖) ∧
          A / (2 * κ x * r x) * ‖y - x‖ ≤ ‖F y‖) ∧
        (∀ y : E, ‖y - x‖ = ρ x →
          A / (640 * κ x ^ 2) ≤ ‖F y‖)) ∧
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → ρ x + ρ y < ‖x - y‖)

/-- Polynomial bound for isolated positive-determinant unit-ball equilibria
equipped with explicit spectral conditioning and pairwise-disjoint isolation balls. -/
def H3 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  ∃ C d : ℕ, ∀ (n : ℕ), 4 ≤ n →
    ∀ (q : Fin n → ℝ) (a : Fin n → E) (U : Finset E) (r κ : E → ℝ),
      Function.Injective a →
      ¬ (∃ (z e : E) (b : Fin n → ℝ), ‖e‖ = 1 ∧ ∀ j, a j = z + b j • e) →
      (∀ j, 1 < ⟪a j, a j⟫) →
      (∀ j, q j ≠ 0) → (∑ j, |q j|) = 1 → (∑ j, q j) ≠ 0 →
      (let F : E → E := fun y => ∑ j, (q j * ‖y - a j‖⁻¹ ^ 3) • (y - a j)
       let ρ : E → ℝ := fun x => r x / (320 * κ x)
       (∀ x ∈ U,
         let A : ℝ := ∑ j, |q j| * ‖x - a j‖⁻¹ ^ 2
         ⟪x, x⟫ < 1 ∧ F x = 0 ∧
         0 < r x ∧ (∀ j, r x ≤ ‖x - a j‖) ∧ (∃ j, r x = ‖x - a j‖) ∧
         0 < A ∧ 3 / 2 ≤ κ x ∧ 0 < ρ x ∧
         (∀ y : E, ‖y - x‖ ≤ 2 * ρ x →
           (∀ j, 3 / 4 * ‖x - a j‖ ≤ ‖y - a j‖ ∧ ‖y - a j‖ ≤ 5 / 4 * ‖x - a j‖) ∧
           A / (2 * κ x * r x) * ‖y - x‖ ≤ ‖F y‖) ∧
         (∀ y : E, ‖y - x‖ = ρ x → A / (640 * κ x ^ 2) ≤ ‖F y‖)) ∧
       (∀ x ∈ U, ∀ y ∈ U, x ≠ y → ρ x + ρ y < ‖x - y‖)) →
      U.card ≤ C * n ^ d

theorem main : H1 → H2 → H3 →
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
  classical
  rintro hSpec hIso ⟨C, d, hCount⟩
  refine ⟨C, d, ?_⟩
  intro n hn q a U ha hnoncol ha_gt hq_ne hq_abs hq_sum _h0 _hRec hU
  let E := EuclideanSpace ℝ (Fin 3)
  let rFn : E → ℝ := fun x =>
    if hx : x ∈ U then
      (hSpec n hn q a x ha_gt hq_ne (hU x hx).1 (hU x hx).2.2.1 (hU x hx).2.2.2.1 (hU x hx).2.2.2.2).choose
    else 1
  let κFn : E → ℝ := fun x =>
    let u : Fin n → ℝ := fun j => ‖x - a j‖⁻¹
    let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun r c =>
      (if r = c then ∑ j, q j * u j ^ 3 else 0) -
      3 * ∑ j, q j * u j ^ 5 * (x r - a j r) * (x c - a j c))
    let A : ℝ := ∑ j, |q j| * u j ^ 2
    let S : ℝ := ∑ r : Fin 3, ∑ c : Fin 3, M r c ^ 2
    A * S / (2 * rFn x * M.det)
  have hSpecU : ∀ x ∈ U,
      let u : Fin n → ℝ := fun j => ‖x - a j‖⁻¹
      let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun r c =>
        (if r = c then ∑ j, q j * u j ^ 3 else 0) -
        3 * ∑ j, q j * u j ^ 5 * (x r - a j r) * (x c - a j c))
      let A : ℝ := ∑ j, |q j| * u j ^ 2
      0 < rFn x ∧ (∀ j, rFn x ≤ ‖x - a j‖) ∧ (∃ j, rFn x = ‖x - a j‖) ∧
      0 < A ∧ 3 / 2 ≤ κFn x ∧
      ∀ v : E, A * ‖v‖ ≤ κFn x * rFn x *
        ‖WithLp.toLp 2 (fun i : Fin 3 => ∑ c : Fin 3, M i c * v c)‖ := by
    intro x hx
    have hspec :=
      (hSpec n hn q a x ha_gt hq_ne (hU x hx).1 (hU x hx).2.2.1 (hU x hx).2.2.2.1 (hU x hx).2.2.2.2).choose_spec
    have hr_eq : rFn x =
        (hSpec n hn q a x ha_gt hq_ne (hU x hx).1 (hU x hx).2.2.1 (hU x hx).2.2.2.1 (hU x hx).2.2.2.2).choose := by
      simp [rFn, hx]
    rw [hr_eq]
    dsimp only [κFn]
    rw [hr_eq]
    refine ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.2.2.2.1, ?_⟩
    intro v
    exact (hspec.2.2.2.2.2.2.2.2 v).2
  have hIsoU := hIso n hn q a U rFn κFn ha_gt hq_ne (by
    intro x hx
    have hu := hU x hx
    have hs := hSpecU x hx
    exact ⟨hu.1, hu.2.1, hs.1, hs.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩)
  refine hCount n hn q a U rFn κFn ha hnoncol ha_gt hq_ne hq_abs hq_sum ?_
  refine ⟨?_, hIsoU.2⟩
  intro x hx
  have hu := hU x hx
  have hs := hSpecU x hx
  have hi := hIsoU.1 x hx
  exact ⟨hu.1, hu.2.1, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hi.1, hi.2.1, hi.2.2⟩

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
