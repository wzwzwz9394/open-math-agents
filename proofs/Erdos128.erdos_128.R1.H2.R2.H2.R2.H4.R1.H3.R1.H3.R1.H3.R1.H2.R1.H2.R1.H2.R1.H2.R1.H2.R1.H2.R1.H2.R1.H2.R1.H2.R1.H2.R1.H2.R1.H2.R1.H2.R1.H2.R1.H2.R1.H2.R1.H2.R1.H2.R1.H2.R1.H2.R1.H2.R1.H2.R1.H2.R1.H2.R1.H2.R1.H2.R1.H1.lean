import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Keep a full independent side or remove one endpoint of each induced edge. -/

open Set

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G X Y hX hY
  let U := X ∪ Y
  have member (e : Sym2 U) : ∃ x : U, x ∈ e := by
    induction e using Sym2.ind with
    | h x y => exact ⟨x, Sym2.mem_mk_left x y⟩
  choose endpoint hEndpoint using member
  let F := (G.induce U).edgeSet
  let removed : Set V := (fun e => (endpoint e).val) '' F
  have hSub : removed ⊆ U := by
    rintro _ ⟨e, _, rfl⟩
    exact (endpoint e).property
  have hIndependent : G.IsIndepSet (U \ removed) := by
    intro x hx y hy _ hxy
    let x' : U := ⟨x, hx.1⟩
    let y' : U := ⟨y, hy.1⟩
    have he : s(x', y') ∈ F := ((G.induce U).mem_edgeSet).mpr hxy
    rcases Sym2.mem_iff.mp (hEndpoint s(x', y')) with heq | heq
    · exact hx.2 ⟨s(x', y'), he, congrArg Subtype.val heq⟩
    · exact hy.2 ⟨s(x', y'), he, congrArg Subtype.val heq⟩
  have hRemoved : removed.ncard ≤ F.ncard := Set.ncard_image_le
  have hSplit := Set.ncard_sdiff_add_ncard_of_subset hSub
  have hRemaining : U.ncard - F.ncard ≤ (U \ removed).ncard := by omega
  have pick (P Q : Set V) (hP : P ⊆ U) (hQ : Q ⊆ U)
      (hPI : G.IsIndepSet P) (hQI : G.IsIndepSet Q) :
      ∃ I ⊆ U, G.IsIndepSet I ∧ P.ncard ⊔ Q.ncard ≤ I.ncard := by
    rcases le_total P.ncard Q.ncard with hpq | hqp
    · exact ⟨Q, hQ, hQI, sup_le hpq le_rfl⟩
    · exact ⟨P, hP, hPI, sup_le le_rfl hqp⟩
  obtain ⟨K, hKU, hKI, hK⟩ := pick (U \ removed) X sdiff_subset
    subset_union_left hIndependent hX
  obtain ⟨I, hIU, hII, hI⟩ := pick K Y hKU subset_union_right hKI hY
  exact ⟨I, hIU, hII, sup_le
    ((sup_le_sup_right hRemaining X.ncard).trans (hK.trans (le_sup_left.trans hI)))
    (le_sup_right.trans hI)⟩
