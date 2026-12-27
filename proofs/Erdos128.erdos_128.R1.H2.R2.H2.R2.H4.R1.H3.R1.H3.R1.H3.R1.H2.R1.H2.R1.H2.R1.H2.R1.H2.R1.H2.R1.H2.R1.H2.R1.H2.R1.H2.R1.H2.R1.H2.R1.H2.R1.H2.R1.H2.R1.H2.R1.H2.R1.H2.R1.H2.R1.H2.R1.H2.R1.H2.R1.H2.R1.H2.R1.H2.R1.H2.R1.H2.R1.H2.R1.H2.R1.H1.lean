import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Compare the edge deletion bound with an independent neighborhood extension. -/

open Set

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G P hTF
  dsimp only
  intro hAlpha hCore a t
  let F (X Y : Set V) := X ∪ {z ∈ Y | Disjoint (G.neighborSet z) X}
  have extended (X Y : Set V) (hX : G.IsIndepSet X) (hY : G.IsIndepSet Y) :
      F X Y ⊆ X ∪ Y ∧ G.IsIndepSet (F X Y) := by
    refine ⟨union_subset_union_right _ (fun _ hz => hz.1), ?_⟩
    intro x hx y hy hne hadj
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hX hx hy hne hadj
    · exact Set.disjoint_left.mp hy.2 hadj.symm hx
    · exact Set.disjoint_left.mp hx.2 hadj hy
    · exact hY hx.1 hy.1 hne hadj
  have independentSubset (X Y : Set V) (hX : G.IsIndepSet X) (hY : G.IsIndepSet Y) :
      ∃ I ⊆ X ∪ Y, G.IsIndepSet I ∧
        ((X ∪ Y).ncard - (G.induce (X ∪ Y)).edgeSet.ncard) ⊔ (F X Y).ncard ⊔ Y.ncard ≤ I.ncard := by
    let U := X ∪ Y
    have member (e : Sym2 U) : ∃ x : U, x ∈ e := by
      induction e using Sym2.ind with
      | h x y => exact ⟨x, Sym2.mem_mk_left x y⟩
    choose endpoint hEndpoint using member
    let edges := (G.induce U).edgeSet
    let removed : Set V := (fun e => (endpoint e).val) '' edges
    have hSub : removed ⊆ U := by
      rintro _ ⟨e, _, rfl⟩
      exact (endpoint e).property
    have hIndependent : G.IsIndepSet (U \ removed) := by
      intro x hx y hy _ hxy
      let x' : U := ⟨x, hx.1⟩
      let y' : U := ⟨y, hy.1⟩
      have he : s(x', y') ∈ edges := ((G.induce U).mem_edgeSet).mpr hxy
      rcases Sym2.mem_iff.mp (hEndpoint s(x', y')) with heq | heq
      · exact hx.2 ⟨s(x', y'), he, congrArg Subtype.val heq⟩
      · exact hy.2 ⟨s(x', y'), he, congrArg Subtype.val heq⟩
    have hRemoved : removed.ncard ≤ edges.ncard := Set.ncard_image_le
    have hSplit := Set.ncard_sdiff_add_ncard_of_subset hSub
    have hRemaining : U.ncard - edges.ncard ≤ (U \ removed).ncard := by omega
    have pick (P Q : Set V) (hP : P ⊆ U) (hQ : Q ⊆ U)
        (hPI : G.IsIndepSet P) (hQI : G.IsIndepSet Q) :
        ∃ I ⊆ U, G.IsIndepSet I ∧ P.ncard ⊔ Q.ncard ≤ I.ncard := by
      rcases le_total P.ncard Q.ncard with hpq | hqp
      · exact ⟨Q, hQ, hQI, sup_le hpq le_rfl⟩
      · exact ⟨P, hP, hPI, sup_le le_rfl hqp⟩
    obtain ⟨hFX, hFXI⟩ := extended X Y hX hY
    obtain ⟨K, hKU, hKI, hK⟩ := pick (U \ removed) (F X Y) sdiff_subset
      hFX hIndependent hFXI
    obtain ⟨I, hIU, hII, hI⟩ := pick K Y hKU subset_union_right hKI hY
    exact ⟨I, hIU, hII, sup_le
      ((sup_le_sup_right hRemaining (F X Y).ncard).trans (hK.trans (le_sup_left.trans hI)))
      (le_sup_right.trans hI)⟩
  have neighbors (x : V) := G.isIndepSet_neighborSet_of_triangleFree hTF x
  have restricted (x : V) (D : Set V) : G.IsIndepSet (G.neighborSet x ∩ D) :=
    (neighbors x).mono inter_subset_left
  obtain ⟨I, _, hIndI, hSizeI⟩ :=
    independentSubset _ _ (restricted a univ) (restricted t univ)
  refine ⟨lt_of_le_of_lt (Nat.mul_le_mul_left 5 hSizeI) (hAlpha I hIndI), ?_⟩
  intro j l D
  obtain ⟨K, hK, hIndK, hSizeK⟩ :=
    independentSubset _ _ (restricted a D) (restricted t D)
  obtain ⟨L, hL, hIndL, hSizeL⟩ :=
    independentSubset _ _ (restricted j Dᶜ) (restricted l Dᶜ)
  have hKD : K ⊆ D := hK.trans (union_subset inter_subset_right inter_subset_right)
  have hLD : L ⊆ Dᶜ := hL.trans (union_subset inter_subset_right inter_subset_right)
  exact (Nat.add_le_add hSizeK hSizeL).trans
    (hCore K L hIndK hIndL (disjoint_compl_right.mono hKD hLD))
