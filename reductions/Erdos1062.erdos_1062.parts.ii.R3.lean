import FormalConjectures.ErdosProblems.«1062»

/-!
# Limit Existence vs. Irrationality Split for Erdős Problem 1062(ii) (`R3`)

Splits `Erdos1062.erdos_1062.parts.ii` (`∃ l, Tendsto (fun n => (f n : ℝ) / n) atTop (𝓝 l) ∧ Irrational l`)
into:
- `H1`: existence of the limiting density `l = lim_{n → ∞} f(n) / n`,
- `H2`: irrationality of any limiting density `l` of `f(n) / n`.
-/

namespace OMA.R_Erdos1062_erdos_1062_parts_ii_R3

open Filter Topology Erdos1062

/-- Existence of the limiting density `lim f(n) / n` in Erdős Problem 1062. -/
def H1 : Prop :=
  ∃ l : ℝ, Tendsto (fun n : ℕ => (f n : ℝ) / (n : ℝ)) atTop (𝓝 l)

/-- Irrationality of any limiting density `l = lim f(n) / n` in Erdős Problem 1062. -/
def H2 : Prop :=
  ∀ l : ℝ, Tendsto (fun n : ℕ => (f n : ℝ) / (n : ℝ)) atTop (𝓝 l) → Irrational l

theorem main : H1 → H2 → type_of% @Erdos1062.erdos_1062.parts.ii := by
  rintro ⟨l, hl⟩ h2
  exact ⟨l, hl, h2 l hl⟩

end OMA.R_Erdos1062_erdos_1062_parts_ii_R3
