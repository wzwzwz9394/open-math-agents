import OMAReductions.R_arxiv_2403_05364_R1

/-!
# Reduction of arxiv-2403.05364.R1.H2 to vertex counts `n ≥ d + 1` with integer constants `M : ℕ`

For `n ≤ d`, no subset of `Fin n` has cardinality `d + 1`, so `(X.filter (·.card = d + 1)).card = 0`,
and any real constant `C > 0` may be rounded up to a positive natural integer `M ≥ 1`.
-/

namespace OMA.R_arxiv_2403_05364_R1_H2_R1

open scoped BigOperators

/-- Vanishing of `(d + 1)`-face counts for `n ≤ d` and nonnegativity of `(M : ℝ) * (n : ℝ) ^ e`. -/
def H1 : Prop :=
  (∀ (d n : ℕ) (X : Finset (Finset (Fin n))), n ≤ d →
    (X.filter fun A => A.card = d + 1).card = 0) ∧
  (∀ (M n : ℕ) (e : ℝ), 1 ≤ M → 0 ≤ (M : ℝ) * (n : ℝ) ^ e)

/-- Newman–Pavelka upper bound for `d ≥ 3` restricted to `n ≥ max N (d + 1)` and integer constants `M ≥ 1`. -/
def H2 : Prop :=
  ∀ d : ℕ, 3 ≤ d →
    ∃ (M N : ℕ), 1 ≤ M ∧
      ∀ n : ℕ, max N (d + 1) ≤ n → ∀ X : Finset (Finset (Fin n)),
        (∀ A ∈ X, ∀ B ⊆ A, B ∈ X) →
        (∀ v : Fin n, {v} ∈ X) →
        (∀ A ∈ X, ∃ F ∈ X, A ⊆ F ∧ F.card = d + 1) →
        (¬ ∃ Y : Finset (Finset (Fin n)), Y ⊆ X ∧ (∀ A ∈ Y, ∀ B ⊆ A, B ∈ Y) ∧
          Nonempty (↥{p : Fin n → ℝ | (∀ v, 0 ≤ p v) ∧ (∑ v, p v) = 1 ∧
            ∃ A ∈ Y, ∀ v ∉ A, p v = 0} ≃ₜ
            ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))) →
        ((X.filter fun A => A.card = d + 1).card : ℝ) ≤
          (M : ℝ) * (n : ℝ) ^ ((d : ℝ) + 1 - ((d : ℝ) + 1) / ((2 : ℝ) ^ (d + 1) - 2))

theorem main : H1 → H2 → OMA.R_arxiv_2403_05364_R1.H2 := by
  rintro ⟨hzero, hnn⟩ h2 d hd3
  obtain ⟨M, N, hM1, hbound⟩ := h2 d hd3
  refine ⟨(M : ℝ), N, by exact_mod_cast hM1, fun n hnN X hdc hv hpure hns => ?_⟩
  by_cases hle : n ≤ d
  · rw [hzero d n X hle, Nat.cast_zero]
    exact hnn M n _ hM1
  · exact hbound n (max_le hnN (by omega)) X hdc hv hpure hns

end OMA.R_arxiv_2403_05364_R1_H2_R1
