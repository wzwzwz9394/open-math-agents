import OMAReductions.R_oeis_a317190_R1

/-!
Split H2 at a 0 0 = 300.
-/

namespace OMA.R_oeis_a317190_R1_H2_R1

def H1 : Prop :=
  ∀ a : ℕ → ℕ → ℕ, a 0 0 ≤ 300 → (∀ r c, IsLeast {v : ℕ | ¬ OMA.S_oeis_a317190.Forbidden a r c v} (a r c)) →
    ∀ v : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ T : ℕ, ∀ t ≥ T,
      c * (t : ℝ) +
        (((Finset.Icc 1 t).filter (fun n =>
          (∃ r < n, a r n = v) ∨ (∃ k < n, a n k = v) ∨ (∃ k < n, a (2 * n - k) k = v))).card : ℝ) ≤
        (((Finset.Icc 1 t).filter (fun n => ∃ r < n, a r n = v)).card : ℝ) +
        (((Finset.Icc 1 t).filter (fun n => ∃ k < n, a n k = v)).card : ℝ) +
        (((Finset.Icc 1 t).filter (fun n => ∃ k < n, a (2 * n - k) k = v)).card : ℝ)

def H2 : Prop :=
  ∀ a : ℕ → ℕ → ℕ, 300 < a 0 0 → (∀ r c, IsLeast {v : ℕ | ¬ OMA.S_oeis_a317190.Forbidden a r c v} (a r c)) →
    ∀ v : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ T : ℕ, ∀ t ≥ T,
      c * (t : ℝ) +
        (((Finset.Icc 1 t).filter (fun n =>
          (∃ r < n, a r n = v) ∨ (∃ k < n, a n k = v) ∨ (∃ k < n, a (2 * n - k) k = v))).card : ℝ) ≤
        (((Finset.Icc 1 t).filter (fun n => ∃ r < n, a r n = v)).card : ℝ) +
        (((Finset.Icc 1 t).filter (fun n => ∃ k < n, a n k = v)).card : ℝ) +
        (((Finset.Icc 1 t).filter (fun n => ∃ k < n, a (2 * n - k) k = v)).card : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a317190_R1.H2 := by
  intro h1 h2 a
  by_cases h : a 0 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a317190_R1_H2_R1
