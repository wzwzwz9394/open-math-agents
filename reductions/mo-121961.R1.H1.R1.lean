import OMAReductions.R_mo_121961_R1

/-!
# Reduction of mo-121961.R1.H1 to denominator-free natural-number covering inequalities

Discretizing `ε > 0` via unit fractions `1 / (k + 1)` and clearing the positive central binomial
denominator `(4m).choose (2m)` transforms the real ratio inequality into a purely natural-number
covering bound for `m ≥ 1`.
-/

namespace OMA.R_mo_121961_R1_H1_R1

open OMA.S_mo_121961

/-- Rational tolerance discretization and binomial denominator clearing for `4m`-element covers. -/
def H1 : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 1 / ((k : ℝ) + 1) ≤ ε) ∧
  (∀ k m c : ℕ, 1 ≤ m →
    (k + 1) * c * (2 * m) < (k + 2) * (4 * m).choose (2 * m) →
    (c : ℝ) * ((2 * m : ℕ) : ℝ) / ((4 * m).choose (2 * m) : ℝ) < 1 + 1 / ((k : ℝ) + 1))

/-- Existence of `4m`-set covers satisfying the cleared natural-number upper bound. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, 1 ≤ N ∧ ∀ m : ℕ, N ≤ m →
    ∃ C : Finset (Finset (Fin (4 * m))), IsCover (4 * m) C ∧
      (k + 1) * C.card * (2 * m) < (k + 2) * (4 * m).choose (2 * m)

theorem main : H1 → H2 → OMA.R_mo_121961_R1.H1 := by
  rintro ⟨hdisc, hclear⟩ h2 ε hε
  obtain ⟨k, hkε⟩ := hdisc ε hε
  obtain ⟨N, hN1, hN⟩ := h2 k
  refine ⟨N, fun m hm => ?_⟩
  obtain ⟨C, hcov, hlt⟩ := hN m hm
  have hm1 : 1 ≤ m := le_trans hN1 hm
  have hreal := hclear k m C.card hm1 hlt
  exact ⟨C, hcov, lt_of_lt_of_le hreal (by linarith)⟩

end OMA.R_mo_121961_R1_H1_R1
