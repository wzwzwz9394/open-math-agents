import OMAReductions.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

-- Credit: @bigdegenenergy

open FreeGroup

theorem OMA.solution : OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro K A hshort q
  let L := A.toWord
  let C := reduceCyclically.conjugator L
  let R := reduceCyclically L
  have hL : C ++ R ++ invRev C = L :=
    reduceCyclically.conj_conjugator_reduceCyclically L
  have hA : mk C * mk R * (mk C)⁻¹ = A := by
    rw [inv_mk, mul_mk, mul_mk, hL, mk_toWord]
  have hR : IsCyclicallyReduced R :=
    reduceCyclically.isCyclicallyReduced isReduced_toWord
  have hC : C = [] := by
    by_contra hne
    have hpos : 0 < C.length := List.length_pos_iff.mpr hne
    have hlen := congrArg List.length hL
    simp only [List.length_append, invRev_length] at hlen
    have hlt : (mk R).norm < A.norm :=
      lt_of_le_of_lt norm_mk_le (by change R.length < L.length; omega)
    apply hshort (mk R) hlt 1
    refine ⟨(mk C)⁻¹, ?_⟩
    rw [zpow_one, ← hA]
    convert K.one_mem using 1; group
  have hRL : R = L := by simpa [hC, invRev] using hL
  have hcyc : IsCyclicallyReduced A.toWord := by simpa only [hRL] using hR
  simp [FreeGroup.norm, toWord_pow, (hcyc.flatten_replicate q).isReduced.reduce_eq,
    List.length_flatten]
