import OMAReductions.R_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr_R1

/-!
# Zero-Vertex / Identical-Coloring Discharge and Threshold Degeneracy Split (`d = 3` vs. `4 ≤ d`) for `wp-cereceda-s-conjecture-on-the-diameter-of-the-space-of-colorings-of-degenerate-gr.R1.H2`

Unconditionally discharges:
1. identical colorings `a = b` (`edist a a = 0 ≤ C * n ^ 2`);
2. empty graphs `n = 0` (where every two colorings are equal via `Fin.elim0`).

Splits the open degeneracy regime `3 ≤ d` cleanly at the first open case `d = 3` (5-colorings of
3-degenerate graphs) versus higher degeneracies `4 ≤ d`:
- `H1`: degeneracy `d = 3` (`1 ≤ n`, `a ≠ b`);
- `H2`: degeneracy `4 ≤ d` (`1 ≤ n`, `a ≠ b`).
-/

namespace OMA.R_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr_R1_H2_R1

open OMA.S_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr

/-- First open degeneracy `d = 3` (5-colorings of 3-degenerate graphs on `Fin n`, `1 ≤ n`, `a ≠ b`). -/
def H1 : Prop :=
  ∃ C : ℕ, 0 < C ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 1 ≤ n → IsDegenerate G 3 →
      ∀ a b : G.Coloring (Fin 5), a ≠ b →
        (recoloringGraph G 5).edist a b ≤ (C * n ^ 2 : ℕ)

/-- Higher degeneracies `4 ≤ d` on `Fin n` (`1 ≤ n`, `a ≠ b`). -/
def H2 : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∃ C : ℕ, 0 < C ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 1 ≤ n → IsDegenerate G d →
      ∀ a b : G.Coloring (Fin (d + 2)), a ≠ b →
        (recoloringGraph G (d + 2)).edist a b ≤ (C * n ^ 2 : ℕ)

theorem main :
    H1 → H2 →
      OMA.R_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr_R1.H2 := by
  intro h1 h2 d hd
  by_cases hd3 : d = 3
  · subst hd3
    obtain ⟨C, hC, hbound⟩ := h1
    refine ⟨C, hC, fun n G hdeg a b => ?_⟩
    by_cases hab : a = b
    · subst hab
      simp
    · have hn1 : 1 ≤ n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        subst hn0
        apply hab
        ext x
        exact Fin.elim0 x
      exact hbound n G hn1 hdeg a b hab
  · obtain ⟨C, hC, hbound⟩ := h2 d (by omega)
    refine ⟨C, hC, fun n G hdeg a b => ?_⟩
    by_cases hab : a = b
    · subst hab
      simp
    · have hn1 : 1 ≤ n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        subst hn0
        apply hab
        ext x
        exact Fin.elim0 x
      exact hbound n G hn1 hdeg a b hab

end OMA.R_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr_R1_H2_R1
