import OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
import Mathlib

/-! Transfer a match to the paths before straightening the polygon sides. -/

-- Credit: @bigdegenenergy

open private evalG relDist
  from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1
open private nextVertex
  from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1
open private Polygon.v Polygon.q Polygon.geod Polygon.originalLength gap
  from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1
open private SidePaths.path SidePaths.lipschitz SidePaths.near
  from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
open OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1 (transfer_match)

namespace OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4

private theorem gap_eq_sub {i j : ℕ} (h : i ≤ j) : gap i j = j - i := by
  unfold gap
  rw [show (i : ℤ) - (j : ℤ) = -(↑(j - i) : ℤ) by omega, Int.natAbs_neg]
  rfl

private theorem gap_comm (i j : ℕ) : gap i j = gap j i := by
  unfold gap
  rw [show (i : ℤ) - (j : ℤ) = -((j : ℤ) - (i : ℤ)) by omega, Int.natAbs_neg]

end OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4

open OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4

theorem OMA.solution : OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H4 := by
  intro A G inst X hs ε C a K hε ha P Q hmatch
  obtain ⟨i, j, hne, hzero, hother, i₀, i₁, j₀, j₁, hi, hj, hilen, hjlen, hclose⟩ := hmatch
  refine ⟨i, j, hne, hzero, hother, ?_⟩
  have lift
      {s t : Fin (relDist X (Polygon.v P i) (Polygon.v P (nextVertex i)) + 1)}
      {u v : Fin (relDist X (Polygon.v P j) (Polygon.v P (nextVertex j)) + 1)}
      (hl : a ≤ 4000 * gap s.val t.val) (hr : a ≤ 4000 * gap u.val v.val)
      (hstart : relDist X (Polygon.q P i s) (Polygon.q P j u) ≤ C)
      (hend : relDist X (Polygon.q P i t) (Polygon.q P j v) ≤ C) :
      ∃ x₀ x₁ y₀ y₁ : ℕ,
        x₀ ≤ Polygon.originalLength P i ∧ x₁ ≤ Polygon.originalLength P i ∧
        y₀ ≤ Polygon.originalLength P j ∧ y₁ ≤ Polygon.originalLength P j ∧
        ε < gap x₀ x₁ ∧ ε < gap y₀ y₁ ∧
        relDist X (SidePaths.path Q i x₀) (SidePaths.path Q j y₀) ≤ ε ∧
        relDist X (SidePaths.path Q i x₁) (SidePaths.path Q j y₁) ≤ ε := by
    obtain ⟨x₀, x₁, y₀, y₁, hx₀, hx₁, hy₀, hy₁, hleft, hright, hgapX, hgapY⟩ :=
      transfer_match X hs (Polygon.q P i) (Polygon.q P j)
        (Polygon.geod P i) (Polygon.geod P j)
        (SidePaths.path Q i) (SidePaths.path Q j)
        (SidePaths.lipschitz Q i) (SidePaths.lipschitz Q j)
        (SidePaths.near Q i) (SidePaths.near Q j) hstart hend
    exact ⟨x₀, x₁, y₀, y₁, hx₀, hx₁, hy₀, hy₁, by omega, by omega,
      hleft.trans hε, hright.trans hε⟩
  have hleft : a ≤ 4000 * gap i₀.val i₁.val := by rwa [gap_eq_sub hi]
  have hright : a ≤ 4000 * gap j₀.val j₁.val := by rwa [gap_eq_sub hj]
  rcases hclose with ⟨hstart, hend⟩ | ⟨hstart, hend⟩
  · exact lift hleft hright hstart hend
  · exact lift hleft (by rwa [gap_comm j₁.val j₀.val]) hstart hend

