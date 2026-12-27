import OMAReductions.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

open SimpleGraph

theorem OMA.solution : OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1.H3 := by
  classical
  intro V G _ rotation orbit label invariant different
  have label_eq {d e : G.Dart} (h : rotation.SameCycle d e) : label d = label e := by
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    have label_pow (k : ℕ) : label ((rotation ^ k) d) = label d := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, invariant, ih]
    rw [← hn, label_pow]
  let color (v : V) : Fin 4 :=
    if h : ∃ d : G.Dart, d.fst = v then label h.choose else 0
  have color_tail (d : G.Dart) : color d.fst = label d := by
    have h : ∃ e : G.Dart, e.fst = d.fst := ⟨d, rfl⟩
    simp only [color, dif_pos h]
    exact label_eq (orbit _ _ h.choose_spec)
  refine ⟨Coloring.mk color ?_⟩
  intro u v huv
  let d : G.Dart := ⟨(u, v), huv⟩
  change color d.fst ≠ color d.symm.fst
  rw [color_tail d, color_tail d.symm]
  exact different d
