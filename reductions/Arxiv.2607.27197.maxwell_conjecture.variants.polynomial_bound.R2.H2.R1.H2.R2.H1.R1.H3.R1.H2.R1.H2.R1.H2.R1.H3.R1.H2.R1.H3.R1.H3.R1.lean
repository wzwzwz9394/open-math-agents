import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Factor the isolated unit-ball equilibrium polynomial bound H3 into three components:
1. H1: Nearest-site distance-prefix chart decomposition (at most n^2 charts indexed by
   nearest site i and farthest near-site j0) together with recovery of the canonical
   3x3 symmetric traceless Hessian M(x), its non-singularity from the local linear lower
   bound on F, and the exact Cayley-Hamilton spectral bound 2 |det M| ||v|| <= S_M ||M v||.
   This eliminates the arbitrary input functions r, kappa, rho from the downstream targets.
2. H2: Single prefix-chart well-conditioned equilibrium bound: at most C0 * (L + 1)^3
   equilibria in one chart with canonical inverse conditioning at most 2^L.
3. H3: Single prefix-chart exponentially ill-conditioned equilibrium bound: polynomial
   bound in n for equilibria in one chart whose canonical inverse conditioning exceeds
   2^(B * n^d).
-/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1

open scoped RealInnerProductSpace BigOperators

/-- Nearest-site distance-prefix chart decomposition and canonical Hessian spectral
conditioning recovery. -/
def H1 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  ∀ (n : ℕ), 4 ≤ n →
    ∀ (q : Fin n → ℝ) (a : Fin n → E) (U : Finset E) (r κ : E → ℝ),
      Function.Injective a →
      (∀ j, 1 < ⟪a j, a j⟫) →
      (∀ j, q j ≠ 0) →
      (let F : E → E := fun y => ∑ j, (q j * ‖y - a j‖⁻¹ ^ 3) • (y - a j)
       let ρ : E → ℝ := fun x => r x / (320 * κ x)
       ∀ x ∈ U,
         let A : ℝ := ∑ j, |q j| * ‖x - a j‖⁻¹ ^ 2
         ⟪x, x⟫ < 1 ∧ F x = 0 ∧
         0 < r x ∧ (∀ j, r x ≤ ‖x - a j‖) ∧ (∃ j, r x = ‖x - a j‖) ∧
         0 < A ∧ 3 / 2 ≤ κ x ∧ 0 < ρ x ∧
         (∀ y : E, ‖y - x‖ ≤ 2 * ρ x →
           (∀ j, 3 / 4 * ‖x - a j‖ ≤ ‖y - a j‖ ∧ ‖y - a j‖ ≤ 5 / 4 * ‖x - a j‖) ∧
           A / (2 * κ x * r x) * ‖y - x‖ ≤ ‖F y‖)) →
      ∃ W : Fin n × Fin n → Finset E,
        U.card ≤ ∑ p : Fin n × Fin n, (W p).card ∧
        ∀ p : Fin n × Fin n,
          let i := p.1
          let j₀ := p.2
          let S : Finset (Fin n) := Finset.univ.filter (fun j => ‖a j - a i‖ ≤ ‖a j₀ - a i‖)
          ∀ x ∈ W p,
            let u : Fin n → ℝ := fun j => ‖x - a j‖⁻¹
            let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun r c =>
              (if r = c then ∑ j, q j * u j ^ 3 else 0) -
              3 * ∑ j, q j * u j ^ 5 * (x r - a j r) * (x c - a j c))
            let SM : ℝ := ∑ r : Fin 3, ∑ c : Fin 3, M r c ^ 2
            ⟪x, x⟫ < 1 ∧
            (∑ j, (q j * u j ^ 3) • (x - a j)) = 0 ∧
            0 < ‖x - a i‖ ∧
            (∀ j, ‖x - a i‖ ≤ ‖x - a j‖) ∧
            (∀ j ∈ S, ‖a j - a i‖ ≤ ‖x - a i‖) ∧
            (∀ j ∉ S, ‖x - a i‖ < ‖a j - a i‖) ∧
            M.transpose = M ∧ M.trace = 0 ∧ M.det ≠ 0 ∧
            ∀ (v : E), 2 * |M.det| * ‖v‖ ≤
              SM * ‖WithLp.toLp 2 (fun r : Fin 3 => ∑ c : Fin 3, M r c * v c)‖

/-- Single prefix-chart well-conditioned equilibrium bound: at most C0 * (L + 1)^3
equilibria in one nearest-site prefix chart with inverse conditioning at most 2^L. -/
def H2 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  ∃ C₀ : ℕ, ∀ (n : ℕ), 4 ≤ n →
    ∀ (q : Fin n → ℝ) (a : Fin n → E) (i j₀ : Fin n) (W : Finset E) (L : ℕ),
      Function.Injective a →
      (∀ j, 1 < ⟪a j, a j⟫) →
      (∀ j, q j ≠ 0) →
      (let S : Finset (Fin n) := Finset.univ.filter (fun j => ‖a j - a i‖ ≤ ‖a j₀ - a i‖)
       ∀ x ∈ W,
         let u : Fin n → ℝ := fun j => ‖x - a j‖⁻¹
         let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun r c =>
           (if r = c then ∑ j, q j * u j ^ 3 else 0) -
           3 * ∑ j, q j * u j ^ 5 * (x r - a j r) * (x c - a j c))
         let A : ℝ := ∑ j, |q j| * u j ^ 2
         ⟪x, x⟫ < 1 ∧
         (∑ j, (q j * u j ^ 3) • (x - a j)) = 0 ∧
         (∀ j, ‖x - a i‖ ≤ ‖x - a j‖) ∧
         (∀ j ∈ S, ‖a j - a i‖ ≤ ‖x - a i‖) ∧
         (∀ j ∉ S, ‖x - a i‖ < ‖a j - a i‖) ∧
         ∀ (v : E), A * ‖v‖ ≤ (2 : ℝ) ^ L * ‖x - a i‖ *
           ‖WithLp.toLp 2 (fun r : Fin 3 => ∑ c : Fin 3, M r c * v c)‖) →
      W.card ≤ C₀ * (L + 1) ^ 3

/-- Single prefix-chart exponentially ill-conditioned equilibrium bound: polynomial
bound in n for equilibria in one nearest-site prefix chart whose canonical inverse
conditioning exceeds 2^(B * n^d). -/
def H3 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  ∃ B d C₁ d₁ : ℕ, ∀ (n : ℕ), 4 ≤ n →
    ∀ (q : Fin n → ℝ) (a : Fin n → E) (i j₀ : Fin n) (W : Finset E),
      Function.Injective a →
      ¬ (∃ (z e : E) (b : Fin n → ℝ), ‖e‖ = 1 ∧ ∀ j, a j = z + b j • e) →
      (∀ j, 1 < ⟪a j, a j⟫) →
      (∀ j, q j ≠ 0) → (∑ j, |q j|) = 1 → (∑ j, q j) ≠ 0 →
      (let S : Finset (Fin n) := Finset.univ.filter (fun j => ‖a j - a i‖ ≤ ‖a j₀ - a i‖)
       ∀ x ∈ W,
         let u : Fin n → ℝ := fun j => ‖x - a j‖⁻¹
         let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun r c =>
           (if r = c then ∑ j, q j * u j ^ 3 else 0) -
           3 * ∑ j, q j * u j ^ 5 * (x r - a j r) * (x c - a j c))
         let A : ℝ := ∑ j, |q j| * u j ^ 2
         let SM : ℝ := ∑ r : Fin 3, ∑ c : Fin 3, M r c ^ 2
         ⟪x, x⟫ < 1 ∧
         (∑ j, (q j * u j ^ 3) • (x - a j)) = 0 ∧
         (∀ j, ‖x - a i‖ ≤ ‖x - a j‖) ∧
         (∀ j ∈ S, ‖a j - a i‖ ≤ ‖x - a i‖) ∧
         (∀ j ∉ S, ‖x - a i‖ < ‖a j - a i‖) ∧
         M.transpose = M ∧ M.trace = 0 ∧ M.det ≠ 0 ∧
         (2 : ℝ) ^ (B * n ^ d) * (2 * ‖x - a i‖ * |M.det|) < A * SM) →
      W.card ≤ C₁ * n ^ d₁

theorem main : H1 → H2 → H3 →
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H3 := by
  classical
  rintro hCharts ⟨C₀, hWell⟩ ⟨B, d, C₁, d₁, hIll⟩
  let D : ℕ := max (3 * d) d₁
  let C : ℕ := C₀ * (B + 1) ^ 3 + C₁
  refine ⟨C, 2 + D, ?_⟩
  intro n hn q a U r κ ha hnoncol ha_gt hq_ne hq_abs hq_sum hU
  have hn_pos : 0 < n := by omega
  obtain ⟨W, hUcard, hW⟩ := hCharts n hn q a U r κ ha ha_gt hq_ne (by
    dsimp only
    intro x hx
    have h := hU.1 x hx
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩)
  let L : ℕ := B * n ^ d
  have hChartBound : ∀ p : Fin n × Fin n, (W p).card ≤ C * n ^ D := by
    intro p
    let i := p.1
    let j₀ := p.2
    let Wwell : Finset (EuclideanSpace ℝ (Fin 3)) := (W p).filter (fun x =>
      let u : Fin n → ℝ := fun j => ‖x - a j‖⁻¹
      let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun r c =>
        (if r = c then ∑ j, q j * u j ^ 3 else 0) -
        3 * ∑ j, q j * u j ^ 5 * (x r - a j r) * (x c - a j c))
      let A : ℝ := ∑ j, |q j| * u j ^ 2
      let SM : ℝ := ∑ r : Fin 3, ∑ c : Fin 3, M r c ^ 2
      A * SM ≤ (2 : ℝ) ^ L * (2 * ‖x - a i‖ * |M.det|))
    let Will : Finset (EuclideanSpace ℝ (Fin 3)) := (W p).filter (fun x =>
      let u : Fin n → ℝ := fun j => ‖x - a j‖⁻¹
      let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun r c =>
        (if r = c then ∑ j, q j * u j ^ 3 else 0) -
        3 * ∑ j, q j * u j ^ 5 * (x r - a j r) * (x c - a j c))
      let A : ℝ := ∑ j, |q j| * u j ^ 2
      let SM : ℝ := ∑ r : Fin 3, ∑ c : Fin 3, M r c ^ 2
      (2 : ℝ) ^ L * (2 * ‖x - a i‖ * |M.det|) < A * SM)
    have hsub : W p ⊆ Wwell ∪ Will := by
      intro x hx
      by_cases hle :
          (∑ j, |q j| * ‖x - a j‖⁻¹ ^ 2) *
            (∑ r : Fin 3, ∑ c : Fin 3,
              (Matrix.of (fun r c =>
                (if r = c then ∑ j, q j * ‖x - a j‖⁻¹ ^ 3 else 0) -
                3 * ∑ j, q j * ‖x - a j‖⁻¹ ^ 5 * (x r - a j r) * (x c - a j c)) r c) ^ 2) ≤
          (2 : ℝ) ^ L * (2 * ‖x - a i‖ *
            |(Matrix.of (fun r c =>
              (if r = c then ∑ j, q j * ‖x - a j‖⁻¹ ^ 3 else 0) -
              3 * ∑ j, q j * ‖x - a j‖⁻¹ ^ 5 * (x r - a j r) * (x c - a j c))).det|)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hle⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, lt_of_not_ge hle⟩)
    have hwell_card : Wwell.card ≤ C₀ * (L + 1) ^ 3 := by
      refine hWell n hn q a i j₀ Wwell L ha ha_gt hq_ne ?_
      dsimp only
      intro x hx
      have hxW : x ∈ W p := (Finset.mem_filter.mp hx).1
      have hcond_le := (Finset.mem_filter.mp hx).2
      have hwp := hW p x hxW
      refine ⟨hwp.1, hwp.2.1, hwp.2.2.2.1, hwp.2.2.2.2.1, hwp.2.2.2.2.2.1, ?_⟩
      intro v
      dsimp only at hcond_le ⊢
      set u : Fin n → ℝ := fun j => ‖x - a j‖⁻¹
      set M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun r c =>
        (if r = c then ∑ j, q j * u j ^ 3 else 0) -
        3 * ∑ j, q j * u j ^ 5 * (x r - a j r) * (x c - a j c))
      set A : ℝ := ∑ j, |q j| * u j ^ 2
      set SM : ℝ := ∑ r : Fin 3, ∑ c : Fin 3, M r c ^ 2
      set Mv : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun r : Fin 3 => ∑ c : Fin 3, M r c * v c)
      have hA_nonneg : 0 ≤ A := Finset.sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
      have hdet_pos : 0 < |M.det| := abs_pos.mpr hwp.2.2.2.2.2.2.2.2.1
      have hspec : 2 * |M.det| * ‖v‖ ≤ SM * ‖Mv‖ := hwp.2.2.2.2.2.2.2.2.2 v
      have hmul : (2 * |M.det|) * (A * ‖v‖) ≤
          (2 * |M.det|) * ((2 : ℝ) ^ L * ‖x - a i‖ * ‖Mv‖) := by
        calc (2 * |M.det|) * (A * ‖v‖)
            = A * (2 * |M.det| * ‖v‖) := by ring
          _ ≤ A * (SM * ‖Mv‖) := mul_le_mul_of_nonneg_left hspec hA_nonneg
          _ = (A * SM) * ‖Mv‖ := by ring
          _ ≤ ((2 : ℝ) ^ L * (2 * ‖x - a i‖ * |M.det|)) * ‖Mv‖ :=
                mul_le_mul_of_nonneg_right hcond_le (norm_nonneg _)
          _ = (2 * |M.det|) * ((2 : ℝ) ^ L * ‖x - a i‖ * ‖Mv‖) := by ring
      exact le_of_mul_le_mul_left hmul (by positivity)
    have hill_card : Will.card ≤ C₁ * n ^ d₁ := by
      refine hIll n hn q a i j₀ Will ha hnoncol ha_gt hq_ne hq_abs hq_sum ?_
      dsimp only
      intro x hx
      have hxW : x ∈ W p := (Finset.mem_filter.mp hx).1
      have hcond_lt := (Finset.mem_filter.mp hx).2
      have hwp := hW p x hxW
      exact ⟨hwp.1, hwp.2.1, hwp.2.2.2.1, hwp.2.2.2.2.1, hwp.2.2.2.2.2.1,
        hwp.2.2.2.2.2.2.1, hwp.2.2.2.2.2.2.2.1, hwp.2.2.2.2.2.2.2.2.1, hcond_lt⟩
    have hL1 : L + 1 ≤ (B + 1) * n ^ d := by
      dsimp only [L]
      rw [Nat.succ_mul]
      exact Nat.add_le_add_left (Nat.one_le_pow d n hn_pos) _
    have hwell_poly : C₀ * (L + 1) ^ 3 ≤ C₀ * (B + 1) ^ 3 * n ^ D := by
      have h1 : (L + 1) ^ 3 ≤ ((B + 1) * n ^ d) ^ 3 := Nat.pow_le_pow_left hL1 3
      have h2 : (n ^ d) ^ 3 = n ^ (3 * d) := by rw [← pow_mul, mul_comm]
      have h3 : n ^ (3 * d) ≤ n ^ D := Nat.pow_le_pow_right hn_pos (le_max_left (3 * d) d₁)
      calc C₀ * (L + 1) ^ 3
          ≤ C₀ * ((B + 1) * n ^ d) ^ 3 := Nat.mul_le_mul_left C₀ h1
        _ = C₀ * (B + 1) ^ 3 * n ^ (3 * d) := by rw [mul_pow, h2, mul_assoc]
        _ ≤ C₀ * (B + 1) ^ 3 * n ^ D := Nat.mul_le_mul_left _ h3
    have hill_poly : C₁ * n ^ d₁ ≤ C₁ * n ^ D :=
      Nat.mul_le_mul_left C₁ (Nat.pow_le_pow_right hn_pos (le_max_right (3 * d) d₁))
    calc (W p).card
        ≤ (Wwell ∪ Will).card := Finset.card_le_card hsub
      _ ≤ Wwell.card + Will.card := Finset.card_union_le Wwell Will
      _ ≤ C₀ * (B + 1) ^ 3 * n ^ D + C₁ * n ^ D :=
            Nat.add_le_add (hwell_card.trans hwell_poly) (hill_card.trans hill_poly)
      _ = C * n ^ D := by dsimp only [C]; ring
  calc U.card
      ≤ ∑ p : Fin n × Fin n, (W p).card := hUcard
    _ ≤ ∑ _p : Fin n × Fin n, C * n ^ D := Finset.sum_le_sum (fun p _ => hChartBound p)
    _ = (n * n) * (C * n ^ D) := by simp
    _ = C * n ^ (2 + D) := by rw [pow_add, pow_two]; ring

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1
