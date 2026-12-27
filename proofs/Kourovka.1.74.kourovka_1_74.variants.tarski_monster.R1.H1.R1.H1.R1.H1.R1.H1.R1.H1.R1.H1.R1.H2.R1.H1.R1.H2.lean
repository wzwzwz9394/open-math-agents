import OMAReductions.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-! Finite-stage membership in the closure of the power relators. -/
-- Credit: @bigdegenenergy

open FreeGroup

theorem OMA.solution : OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro p S x hx
  let F := FreeGroup (Fin 2)
  let K (i : ℕ) : Subgroup F :=
    Subgroup.normalClosure ({w | ∃ A : F, A.norm ≤ i ∧ w = A ^ p} ∪ S)
  letI : ∀ i, (K i).Normal := fun _ => Subgroup.normalClosure_normal
  have hmono : Monotone K := by
    intro i j hij
    apply Subgroup.normalClosure_mono
    rintro w (⟨A, hA, rfl⟩ | hw)
    · exact Or.inl ⟨A, le_trans hA hij, rfl⟩
    · exact Or.inr hw
  have hle : Subgroup.normalClosure (Set.range (fun A : F => A ^ p) ∪ S) ≤ iSup K := by
    apply Subgroup.normalClosure_le_normal
    rintro w (⟨A, rfl⟩ | hw)
    · exact Subgroup.mem_iSup_of_mem A.norm
        (show A ^ p ∈ K A.norm from Subgroup.subset_normalClosure (Or.inl ⟨A, le_rfl, rfl⟩))
    · exact Subgroup.mem_iSup_of_mem 0
        (show w ∈ K 0 from Subgroup.subset_normalClosure (Or.inr hw))
  exact (Subgroup.mem_iSup_of_directed hmono.directed_le).mp (hle hx)
