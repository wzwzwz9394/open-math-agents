import Mathlib

/-!
# Bounds for the density in the quadratic 12-edge Brown-Erdos-Sos problem

Source: https://arxiv.org/abs/2609.38115 (Question 5.1, case l = 6)

f n is the largest size of a family of three-element subsets of an n-element set in which any twelve
distinct members have a union of size at least fifteen. The question asks for the limit of f n / n^2.

Main is a partial answer: explicit quadratic lower and upper bounds for f n, valid for every n (at least
14 for the lower bound), and the resulting enclosure of the limit between 1/125 and 11/46.
-/

namespace OMA.S_bes_quadratic_12_edge_density

/-- F consists of triples and any twelve distinct members have a union with at least fifteen points. -/
def Allowed {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  (∀ e ∈ F, e.card = 3) ∧ ∀ S ⊆ F, S.card = 12 → 15 ≤ (S.biUnion id).card

/-- The largest size of an allowed family on n points. -/
noncomputable def f (n : ℕ) : ℕ := sSup {k | ∃ F : Finset (Finset (Fin n)), Allowed F ∧ F.card = k}

theorem main :
    (∀ n : ℕ, 14 ≤ n → (n : ℝ) ^ 2 / 125 ≤ f n) ∧
    (∀ n : ℕ, (f n : ℝ) ≤ 11 / 46 * (n : ℝ) ^ 2 + 11 * n) ∧
    (∀ L : ℝ, Filter.Tendsto (fun n : ℕ => (f n : ℝ) / (n : ℝ) ^ 2) Filter.atTop (nhds L) →
      1 / 125 ≤ L ∧ L ≤ 11 / 46) := by
  sorry

end OMA.S_bes_quadratic_12_edge_density
