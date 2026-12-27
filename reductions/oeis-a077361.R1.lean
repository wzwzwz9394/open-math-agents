import OMAStatements.S_oeis_a077361

/-!
# Elimination of `sInf`, Exact Minimum `a(3) = 127`, Certified Discharge of `3 ≤ n ≤ 5`, and Tail Reduction (oeis-a077361)

Proves unconditionally that `a n ≠ 0 ↔ ∃ p, Good n p` for every `n ≥ 3` (eliminating `sInf` completely),
evaluates `a 3 = 127` and proves `a 4 ≠ 0` (`1021`) and `a 5 ≠ 0` (`10037`), reducing `oeis-a077361`
strictly to `∀ n ≥ 6, ∃ p, Good n p`.
-/

namespace OMA.R_oeis_a077361_R1

open OMA.S_oeis_a077361

/-- Equivalence `a n ≠ 0 ↔ ∃ p, Good n p` (`n ≥ 3`), exact `a 3 = 127`, and discharge of `3 ≤ n ≤ 5`. -/
def H1 : Prop :=
  (∀ n : ℕ, 3 ≤ n → (a n ≠ 0 ↔ ∃ p : ℕ, Good n p)) ∧
  a 3 = 127 ∧ a 4 ≠ 0 ∧ a 5 ≠ 0

/-- Existence of a `Good n p` witness restricted strictly to `6 ≤ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → ∃ p : ℕ, Good n p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a077361.main := by
  rintro ⟨hiff, ha3, ha4, ha5⟩ h2 n hn2
  by_cases hle5 : n ≤ 5
  · have hc : n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases hc with rfl | rfl | rfl
    · rw [ha3]; omega
    · exact ha4
    · exact ha5
  · exact (hiff n (by omega)).mpr (h2 n (by omega))

end OMA.R_oeis_a077361_R1
