import OMAStatements.S_wp_do_the_ulam_numbers_have_a_positive_density

/-!
# Positive Liminf Density vs. Limit Existence Split for the Ulam-Number Density Conjecture (`R1`)

Splits `wp-do-the-ulam-numbers-have-a-positive-density` into:
- `H1`: eventual strictly positive lower density (`∃ c > 0, ∀ᶠ N, c ≤ count(N) / N`),
- `H2`: existence of a limiting asymptotic density `d : ℝ`,
recombining via `ge_of_tendsto` to deduce `0 < c ≤ d`.
-/

open Filter Topology OMA.S_wp_do_the_ulam_numbers_have_a_positive_density

namespace OMA.R_wp_do_the_ulam_numbers_have_a_positive_density_R1

/-- Strictly positive eventual lower density for the Ulam sequence. -/
def H1 : Prop :=
  ∀ u : ℕ → ℕ, IsUlamSeq u →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      c ≤ ({n : ℕ | u n ≤ N}.ncard : ℝ) / N

/-- Existence of a limiting asymptotic density for the Ulam sequence. -/
def H2 : Prop :=
  ∀ u : ℕ → ℕ, IsUlamSeq u →
    ∃ d : ℝ, Tendsto (fun N : ℕ => ({n : ℕ | u n ≤ N}.ncard : ℝ) / N) atTop (𝓝 d)

theorem main : H1 → H2 → type_of% @OMA.S_wp_do_the_ulam_numbers_have_a_positive_density.main := by
  intro h1 h2 u hu
  obtain ⟨c, hc, hev⟩ := h1 u hu
  obtain ⟨d, hd⟩ := h2 u hu
  have hcd : c ≤ d := ge_of_tendsto hd hev
  exact ⟨d, lt_of_lt_of_le hc hcd, hd⟩

end OMA.R_wp_do_the_ulam_numbers_have_a_positive_density_R1
