import OMAReductions.R_arxiv_2306_09268_R1

/-!
# Reduction of arxiv-2306.09268.R1.H2 via algebraic dilation parameter `t = 1 - exp (-r) ∈ (0, 1)`

Under `t = 1 - Real.exp (-r)`, `r > 0` maps into `0 < t < 1`, `(0 + t • (y - 0))` simplifies to
`t • y`, and `2 * Real.exp r - 1` becomes the rational function `(1 + t) / (1 - t)`.
-/

namespace OMA.R_arxiv_2306_09268_R1_H2_R1

open MeasureTheory
open scoped BigOperators

/-- Exact reparameterization identities for `t = 1 - Real.exp (-r)` on `r > 0`. -/
def H1 : Prop :=
  ∀ r : ℝ, 0 < r →
    let t := 1 - Real.exp (-r)
    0 < t ∧ t < 1 ∧ 2 * Real.exp r - 1 = (1 + t) / (1 - t) ∧
    ∀ (n : ℕ) (K : Set (Fin n → ℝ)),
      (fun y : Fin n → ℝ => (0 : Fin n → ℝ) + t • (y - 0)) '' K = (fun y : Fin n → ℝ => t • y) '' K

/-- Faifman–Vernicos–Walsh Funk volume bounds in dimension `n ≥ 2` for linear dilations `t ∈ (0, 1)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ (K : Set (Fin n → ℝ)), Convex ℝ K → IsCompact K →
    (0 : Fin n → ℝ) ∈ interior K → ∀ t : ℝ, 0 < t → t < 1 →
      (∫ x in (fun y : Fin n → ℝ =>
          (fun _ : Fin n => 1 / ((n : ℝ) + 1)) +
            t • (y - fun _ : Fin n => 1 / ((n : ℝ) + 1))) ''
          {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ 1},
        (volume {y : Fin n → ℝ | ∀ z ∈ {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ 1},
          (∑ i, y i * (z - x) i) ≤ 1}).toReal) ≤
      (∫ x in (fun y : Fin n → ℝ => t • y) '' K,
        (volume {y : Fin n → ℝ | ∀ z ∈ K, (∑ i, y i * (z - x) i) ≤ 1}).toReal) ∧
      ((∀ x : Fin n → ℝ, x ∈ K ↔ -x ∈ K) →
        (∀ L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ),
          K ≠ L '' Set.pi Set.univ (fun _ : Fin n => Set.Icc (-1 : ℝ) 1)) →
        (2 : ℝ) ^ n / (n.factorial : ℝ) * (Real.log ((1 + t) / (1 - t))) ^ n ≤
        (∫ x in (fun y : Fin n → ℝ => t • y) '' K,
          (volume {y : Fin n → ℝ | ∀ z ∈ K, (∑ i, y i * (z - x) i) ≤ 1}).toReal))

theorem main : H1 → H2 → OMA.R_arxiv_2306_09268_R1.H2 := by
  intro h1 h2 n hn K hconv hcomp hint r hr
  obtain ⟨ht0, ht1, hrat, himg⟩ := h1 r hr
  obtain ⟨hsimp, hhan⟩ := h2 n hn K hconv hcomp hint (1 - Real.exp (-r)) ht0 ht1
  rw [himg n K]
  refine ⟨hsimp, fun hsym hnotL => ?_⟩
  rw [hrat]
  exact hhan hsym hnotL

end OMA.R_arxiv_2306_09268_R1_H2_R1
