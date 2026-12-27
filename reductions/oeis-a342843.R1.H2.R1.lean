import OMAReductions.R_oeis_a342843_R1

/-!
# Reduction of oeis-a342843.R1.H2 via closed-form areas, unit-disk center bounds, and `r ≤ 1`

Evaluating `containerArea 3 = 3 * √3 / 4` and `containerArea 6 = 3 * √3 / 2`, proving positivity
`0 < containerArea m` for all `m = 0 ∨ 3 ≤ m`, and establishing by convexity of the unit disk that
every packing of `n ≥ 2` disks in `container m` satisfies `r ≤ 1` and `∀ i, distSq (c i) (0, 0) ≤ 1`
eliminates `π`, `sin`, and division from `density n m r ≤ density n k s`.
-/

namespace OMA.R_oeis_a342843_R1_H2_R1

open OMA.S_oeis_a342843

/-- Explicit areas of the triangle and hexagon, positivity of `containerArea m`, and unit-disk packing bounds. -/
def H1 : Prop :=
  containerArea 3 = 3 * Real.sqrt 3 / 4 ∧
  containerArea 6 = 3 * Real.sqrt 3 / 2 ∧
  (∀ m : ℕ, (m = 0 ∨ 3 ≤ m) → 0 < containerArea m) ∧
  (∀ n : ℕ, 2 ≤ n → ∀ m : ℕ, (m = 0 ∨ 3 ≤ m) →
    ∀ (r : ℝ) (c : Fin n → Point), IsPacking m r c →
      r ≤ 1 ∧ ∀ i : Fin n, distSq (c i) (0, 0) ≤ 1)

/-- `π`-free quadratic area-radius comparison for unit-disk-bounded packings of `n ≥ max N 2` disks. -/
def H2 : Prop :=
  ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, ∀ m : ℕ, (m = 0 ∨ 3 ≤ m) → m ≠ 3 → m ≠ 6 →
    ∀ (r : ℝ) (c : Fin n → Point), IsPacking m r c →
      r ≤ 1 → (∀ i : Fin n, distSq (c i) (0, 0) ≤ 1) →
      ∃ (k : ℕ) (s : ℝ) (b : Fin n → Point), (k = 3 ∨ k = 6) ∧
        IsPacking k s b ∧
        (if k = 3 then 3 * Real.sqrt 3 / 4 else 3 * Real.sqrt 3 / 2) * r ^ 2 ≤
          containerArea m * s ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a342843_R1.H2 := by
  rintro ⟨ha3, ha6, hapos, hunit⟩ ⟨N, hN2, hcomp⟩
  refine ⟨N, fun n hn m hm h3 h6 r c hc => ?_⟩
  have hn2 : 2 ≤ n := hN2.trans hn
  obtain ⟨hr1, hcenters⟩ := hunit n hn2 m hm r c hc
  obtain ⟨k, s, b, hk, hb, hineq⟩ := hcomp n hn m hm h3 h6 r c hc hr1 hcenters
  refine ⟨k, s, b, hk, hb, ?_⟩
  unfold density
  have hAm : 0 < containerArea m := hapos m hm
  have hAk : 0 < containerArea k := hapos k (hk.elim (fun e => Or.inr (by omega)) (fun e => Or.inr (by omega)))
  have hAk_eq : containerArea k = if k = 3 then 3 * Real.sqrt 3 / 4 else 3 * Real.sqrt 3 / 2 := by
    rcases hk with rfl | rfl
    · simp [ha3]
    · simp [ha6]
  rw [div_le_div_iff₀ hAm hAk, hAk_eq]
  have hnpi : 0 ≤ (n : ℝ) * Real.pi := mul_nonneg (Nat.cast_nonneg n) Real.pi_pos.le
  nlinarith

end OMA.R_oeis_a342843_R1_H2_R1
