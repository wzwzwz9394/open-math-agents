import OMAReductions.R_mo_198749_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_mo_198749_R1_H2_R1_H3_R1.H2 := by
  intro n hn a b ⟨d, _, hstep⟩
  rw [MulAction.isPretransitive_iff_base (⟨0, hn⟩ : Fin n)]
  intro i
  induction i using (measure d).wf.induction with
  | h i ih =>
    by_cases hi : i.val = 0
    · exact ⟨1, by rw [one_smul]; exact Fin.ext hi.symm⟩
    obtain ⟨j, hlt, h⟩ := hstep i hi
    obtain ⟨g, hg⟩ := ih j hlt
    rcases h with ha | hb
    · exact ⟨⟨a, Subgroup.subset_closure (by simp)⟩ * g, by rw [mul_smul, hg]; exact ha⟩
    · exact ⟨⟨b, Subgroup.subset_closure (by simp)⟩ * g, by rw [mul_smul, hg]; exact hb⟩
