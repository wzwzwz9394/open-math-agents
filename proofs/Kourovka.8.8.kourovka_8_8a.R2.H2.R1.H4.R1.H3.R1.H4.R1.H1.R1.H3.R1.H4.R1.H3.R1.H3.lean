import OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1
import Mathlib

/-! The residual perimeter bound from the marked polygon estimate. -/

open private relDist from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1
open private nextVertex from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1
open private Polygon Polygon.m Polygon.v Polygon.color Polygon.originalLength Polygon.length
  Polygon.Admissible Polygon.unbound from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1

open scoped BigOperators

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1.H3 := by
  classical
  intro A G inst X ε C T a hpoly haT haε P hgood
  obtain ⟨hshort, hquasi, hnone⟩ := hgood
  have hmarked : Polygon.length P 0 ≤ a * (Polygon.m P) := by
    by_cases hm : (Polygon.m P) = 0
    · letI : IsEmpty (Fin (Polygon.m P)) := by rw [hm]; infer_instance
      simp [Polygon.length]
    · apply le_of_not_gt
      intro hlarge
      have hbad : 4000 * Polygon.length P 2 < a * (Polygon.m P) := by
        calc
          _ ≤ 4000 * (ε * (Polygon.m P)) := Nat.mul_le_mul_left _ hshort
          _ = (4000 * ε) * (Polygon.m P) := by ring
          _ < _ := Nat.mul_lt_mul_of_pos_right haε (Nat.pos_of_ne_zero hm)
      exact hnone (hpoly P a haT hlarge hbad)
  let I := Finset.univ.filter fun i : Fin (Polygon.m P) => Polygon.color P i = 0
  let d (i : Fin (Polygon.m P)) := relDist X (Polygon.v P i) (Polygon.v P (nextVertex i))
  have hi : I.card ≤ Polygon.m P := by
    simpa using Finset.card_le_card (Finset.subset_univ I)
  calc
    Polygon.unbound P ≤ ∑ i ∈ I, (3 * (d i + 2)) :=
      Finset.sum_le_sum fun i hi => hquasi i (Finset.mem_filter.mp hi).2
    _ = 3 * Polygon.length P 0 + 6 * I.card := by
      change (∑ i ∈ I, 3 * (d i + 2)) = 3 * (∑ i ∈ I, d i) + 6 * I.card
      have hconst : (∑ _i ∈ I, (6 : ℕ)) = 6 * I.card :=
        (Finset.sum_const_nat (fun _ _ => rfl)).trans (Nat.mul_comm _ _)
      simp only [Nat.mul_add, Nat.reduceMul, Finset.sum_add_distrib, Finset.mul_sum, hconst]
    _ ≤ 3 * (a * Polygon.m P) + 6 * Polygon.m P :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hmarked) (Nat.mul_le_mul_left _ hi)
    _ = (3 * a + 6) * Polygon.m P := by ring
