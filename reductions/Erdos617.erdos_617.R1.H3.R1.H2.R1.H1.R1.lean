import OMAReductions.R_Erdos617_erdos_617_R1_H3_R1_H2_R1

/-!
Split H1 at r = 300.
-/

namespace OMA.R_Erdos617_erdos_617_R1_H3_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (r : ℕ), r ≤ 300 → ∀ (_ : r ≥ 7) (_ : r ≤ 10) (coloring : Sym2 (Fin (r ^ 2 + 1)) → Fin r),
    ((Finset.univ : Finset (Fin (r ^ 2 + 1) × Fin (r ^ 2 + 1))).filter
      (fun p => p.1 ≠ p.2 ∧ coloring s(p.1, p.2) = ⟨0, by omega⟩)).card ≤ r * (r ^ 2 + 1) →
    ∃ (S : Finset (Fin (r ^ 2 + 1))) (k : Fin r),
      S.card = r + 1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u, v) ≠ k

def H2 : Prop :=
  ∀ (r : ℕ), 300 < r → ∀ (_ : r ≥ 7) (_ : r ≤ 10) (coloring : Sym2 (Fin (r ^ 2 + 1)) → Fin r),
    ((Finset.univ : Finset (Fin (r ^ 2 + 1) × Fin (r ^ 2 + 1))).filter
      (fun p => p.1 ≠ p.2 ∧ coloring s(p.1, p.2) = ⟨0, by omega⟩)).card ≤ r * (r ^ 2 + 1) →
    ∃ (S : Finset (Fin (r ^ 2 + 1))) (k : Fin r),
      S.card = r + 1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u, v) ≠ k

theorem main : H1 → H2 → OMA.R_Erdos617_erdos_617_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 r
  by_cases h : r ≤ 300
  · exact h1 r h
  · exact h2 r (Nat.lt_of_not_ge h)

end OMA.R_Erdos617_erdos_617_R1_H3_R1_H2_R1_H1_R1
