import OMAReductions.R_oeis_a087790_R1

namespace OMA.R_oeis_a087790_R1_H2_R1

/-- Exact closed-form evaluation of the `3 ∣ k` stopping layer (`n / 3 + O(√n)`) and level-2 stopping classes `9m + 2, 9m + 4`. -/
def H1 : Prop :=
  ∀ f : ℕ → ℤ, (∀ n : ℕ, -1 ≤ f n) → (∀ n : ℕ, 3 ∣ n → f n = 1) →
    (∀ n : ℕ, ¬ 3 ∣ n →
      f n = if f ((4 * n + 2) / 3) = -1 then -1 else 1 + f ((4 * n + 2) / 3)) →
    ((fun n : ℕ =>
        (∑ k ∈ (Finset.range (n + 1)).filter (fun k => 3 ∣ k), (f k : ℝ)) - (n : ℝ) / 3)
      =O[Filter.atTop] (fun n : ℕ => Real.sqrt (n : ℝ))) ∧
    (∀ m : ℕ, f (9 * m + 2) = 2 ∧ f (9 * m + 4) = 2)

/-- Remaining `O(√n)` partial-sum asymptotic on the complementary `¬ 3 ∣ k` domain with main slope `8 / 3`. -/
def H2 : Prop :=
  ∀ f : ℕ → ℤ, (∀ n : ℕ, -1 ≤ f n) → (∀ n : ℕ, 3 ∣ n → f n = 1) →
    (∀ n : ℕ, ¬ 3 ∣ n →
      f n = if f ((4 * n + 2) / 3) = -1 then -1 else 1 + f ((4 * n + 2) / 3)) →
    (∀ m : ℕ, f (9 * m + 2) = 2 ∧ f (9 * m + 4) = 2) →
    ((fun n : ℕ =>
        (∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ 3 ∣ k), (f k : ℝ)) - 8 / 3 * (n : ℝ))
      =O[Filter.atTop] (fun n : ℕ => Real.sqrt (n : ℝ)))

theorem main : H1 → H2 → OMA.R_oeis_a087790_R1.H2 := by
  intro h1 h2 f hlo hdiv hrec
  obtain ⟨ho1, hlev2⟩ := h1 f hlo hdiv hrec
  have ho2 := h2 f hlo hdiv hrec hlev2
  have hsum := ho1.add ho2
  refine hsum.congr' ?_ Filter.EventuallyEq.rfl
  refine Filter.Eventually.of_forall fun n => ?_
  classical
  have hsplit :=
    Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun k : ℕ => 3 ∣ k)
      (fun k : ℕ => (f k : ℝ))
  dsimp
  linarith

end OMA.R_oeis_a087790_R1_H2_R1
