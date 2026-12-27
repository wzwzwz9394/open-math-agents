import OMAReductions.R_mo_152929_R1

/-!
# Reduction of mo-152929.R1.H1 via unit-interval bounds on `proportion` and sequential `O(κ)` witnesses

For every `κ` and `N`, `0 ≤ proportion κ N ≤ 1`, hence any limiting `density κ` satisfies
`0 ≤ density κ ≤ 1`. Moreover, exhibiting a constant `C ≥ 0` and a sequence `κ_m ∈ (0, 1/(m + 2))`
with `density κ_m ≤ C * κ_m` forces `liminf_{κ → 0⁺} ENNReal.ofReal (density κ / κ) ≤ C < ⊤`.
-/

namespace OMA.R_mo_152929_R1_H1_R1

open OMA.S_mo_152929 Filter

/-- Pointwise `[0, 1]` bounds on `proportion` and sequential linear-bound criterion for finite `liminf`. -/
def H1 : Prop :=
  (∀ κ : ℝ, ∀ N : ℕ, 0 ≤ proportion κ N ∧ proportion κ N ≤ 1) ∧
  (∀ f : ℝ → ℝ,
    (∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, ∃ κ ∈ Set.Ioo (0 : ℝ) (1 / ((m : ℝ) + 2)), f κ ≤ C * κ) →
    Filter.liminf (fun κ => ENNReal.ofReal (f κ / κ)) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) < ⊤)

/-- Existence of a sequence of small thresholds `κ_m → 0⁺` where `density κ_m ≤ C * κ_m`. -/
def H2 : Prop :=
  ∀ density : ℝ → ℝ,
    (∀ κ ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ density κ ∧ density κ ≤ 1) →
    (∀ κ ∈ Set.Ioo (0 : ℝ) 1, Tendsto (proportion κ) atTop (nhds (density κ))) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, ∃ κ ∈ Set.Ioo (0 : ℝ) (1 / ((m : ℝ) + 2)), density κ ≤ C * κ

theorem main : H1 → H2 → OMA.R_mo_152929_R1.H1 := by
  rintro ⟨hprop, hliminf⟩ h2 density htd
  have hdens01 : ∀ κ ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ density κ ∧ density κ ≤ 1 := by
    intro κ hκ
    refine ⟨ge_of_tendsto (htd κ hκ) (Eventually.of_forall fun N => (hprop κ N).1),
            le_of_tendsto (htd κ hκ) (Eventually.of_forall fun N => (hprop κ N).2)⟩
  exact hliminf density (h2 density hdens01 htd)

end OMA.R_mo_152929_R1_H1_R1
