import OMAStatements.S_arxiv_1809_10759

-- Credit: @dynamicwebpaige

/-!
# Reduction of the two hyperplane conjecture (Jerison Conjecture 6.4(b))

Reduction of `OMA.S_arxiv_1809_10759.main` (David Jerison, Conjecture 6.4(b),
arXiv:1809.10759) into two regimes:

* `H1`: sharp resolution with constant `c = 1 / 2` for every minimizing bisection `E` of a
  symmetric bounded open convex nonempty set `Ω ⊆ Space n` (`0 < n`) whenever either:
  (a) `n = 1` (unconditional classification of one-dimensional perimeter minimizers under the
      lower Minkowski content `relativePerimeter`), or
  (b) `E` agrees almost everywhere with an open half-space cut of `Ω` by a hyperplane through
      the origin in any dimension `n ≥ 1`.
* `H2`: the remaining higher-dimensional non-hyperplane regime, where `n ≥ 2` and `E` is not
  almost everywhere a half-space bisection through the origin.

Combining `H1` and `H2` yields the full conjecture with constant `min c (1 / 2) > 0`.
-/

namespace OMA.R_arxiv_1809_10759_R1

open OMA.S_arxiv_1809_10759 MeasureTheory
open scoped ENNReal

/-- Sharp `c = 1 / 2` resolution for all `n = 1` minimizers and all a.e. hyperplane bisections
through the origin in any dimension `n ≥ 1`. -/
def H1 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ Ω E : Set (Space n),
    Ω.Nonempty → IsOpen Ω → Bornology.IsBounded Ω → Convex ℝ Ω →
    (∀ x, x ∈ Ω ↔ -x ∈ Ω) → IsMinimizing Ω E →
    (n = 1 ∨ ∃ a : Space n, a ≠ 0 ∧
      volume ((Ω ∩ {x | 0 < inner ℝ a x}) \ E) = 0 ∧
      volume ((Ω ∩ {x | inner ℝ a x < 0}) ∩ E) = 0) →
    ∃ (a : Space n) (t : ℝ), a ≠ 0 ∧ 0 ≤ t ∧
      (Ω ∩ {x | t < inner ℝ a x}) ⊆ openPhase Ω E ∧
      (Ω ∩ {x | inner ℝ a x < -t}) ⊆ openPhase Ω (Ω \ E) ∧
      ENNReal.ofReal ((1 : ℝ) / 2) * volume Ω ≤ volume (Ω ∩ {x | t < inner ℝ a x})

/-- The remaining open regime: `n ≥ 2` and minimizing bisections `E` that are not almost
everywhere a half-space cut through the origin. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (n : ℕ), 0 < n → ∀ Ω E : Set (Space n),
      Ω.Nonempty → IsOpen Ω → Bornology.IsBounded Ω → Convex ℝ Ω →
      (∀ x, x ∈ Ω ↔ -x ∈ Ω) → IsMinimizing Ω E →
      ¬ (n = 1 ∨ ∃ a : Space n, a ≠ 0 ∧
        volume ((Ω ∩ {x | 0 < inner ℝ a x}) \ E) = 0 ∧
        volume ((Ω ∩ {x | inner ℝ a x < 0}) ∩ E) = 0) →
      ∃ (a : Space n) (t : ℝ), a ≠ 0 ∧ 0 ≤ t ∧
        (Ω ∩ {x | t < inner ℝ a x}) ⊆ openPhase Ω E ∧
        (Ω ∩ {x | inner ℝ a x < -t}) ⊆ openPhase Ω (Ω \ E) ∧
        ENNReal.ofReal c * volume Ω ≤ volume (Ω ∩ {x | t < inner ℝ a x})

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1809_10759.main := by
  intro h1 h2
  rcases h2 with ⟨c, hc, h2⟩
  refine ⟨min c ((1 : ℝ) / 2), lt_min hc (by norm_num), ?_⟩
  intro n hn Ω E hne hopen hbdd hconv hsym hmin
  by_cases hcase :
      n = 1 ∨ ∃ a : Space n, a ≠ 0 ∧
        volume ((Ω ∩ {x | 0 < inner ℝ a x}) \ E) = 0 ∧
        volume ((Ω ∩ {x | inner ℝ a x < 0}) ∩ E) = 0
  · rcases h1 n hn Ω E hne hopen hbdd hconv hsym hmin hcase with
      ⟨a, t, ha, ht, hpos, hneg, hvol⟩
    refine ⟨a, t, ha, ht, hpos, hneg, ?_⟩
    calc
      ENNReal.ofReal (min c ((1 : ℝ) / 2)) * volume Ω
          ≤ ENNReal.ofReal ((1 : ℝ) / 2) * volume Ω := by
        gcongr
        exact min_le_right c ((1 : ℝ) / 2)
      _ ≤ volume (Ω ∩ {x | t < inner ℝ a x}) := hvol
  · rcases h2 n hn Ω E hne hopen hbdd hconv hsym hmin hcase with
      ⟨a, t, ha, ht, hpos, hneg, hvol⟩
    refine ⟨a, t, ha, ht, hpos, hneg, ?_⟩
    calc
      ENNReal.ofReal (min c ((1 : ℝ) / 2)) * volume Ω
          ≤ ENNReal.ofReal c * volume Ω := by
        gcongr
        exact min_le_left c ((1 : ℝ) / 2)
      _ ≤ volume (Ω ∩ {x | t < inner ℝ a x}) := hvol

end OMA.R_arxiv_1809_10759_R1
