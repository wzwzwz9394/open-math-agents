import OMAStatements.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees

/-!
# Prime vs. Composite Split for the Azarija–Škrekovski Spanning-Tree Conjecture (`R3`)

Splits `opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees`
(`(fun n => (α n : ℝ)) =o[Filter.atTop] (fun n => Real.log n)`) into:
- `H1`: prime integers `n` (`n.Prime`),
- `H2`: non-prime integers `n` (`¬ n.Prime`).

Recombines both regimes cleanly via `Asymptotics.isLittleO_iff`.
-/

namespace OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R3

open Filter OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees

/-- Prime-value regime of `α(n) = o(log n)`. -/
def H1 : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop, n.Prime → (α n : ℝ) ≤ c * Real.log (n : ℝ)

/-- Non-prime regime of `α(n) = o(log n)`. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop, ¬ n.Prime → (α n : ℝ) ≤ c * Real.log (n : ℝ)

theorem main : H1 → H2 →
    type_of% @OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees.main := by
  intro h1 h2
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [h1 c hc, h2 c hc, Filter.eventually_ge_atTop 2] with n hn1 hn2 hn2ge
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlog]
  by_cases hp : n.Prime
  · exact hn1 hp
  · exact hn2 hp

end OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R3
