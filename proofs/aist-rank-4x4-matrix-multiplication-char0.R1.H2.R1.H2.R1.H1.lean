import OMAReductions.R_aist_rank_4x4_matrix_multiplication_char0_R1_H2_R1_H2_R1
-- Credit: @nobody519

open Submodule Module Finset

theorem OMA.solution : OMA.R_aist_rank_4x4_matrix_multiplication_char0_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V X Y _ _ _ P T dimT
  constructor
  · rintro ⟨u,v,cover⟩
    let x := fun i ↦ P (u i) (v i)
    let L := span ℚ (Set.range x)
    change T ≤ L at cover
    have upper : finrank ℚ L ≤ 47 := finrank_range_le_card x
    have qdim : finrank ℚ (span ℚ (Set.range (T.mkQ ∘ x))) ≤ 31 := by
      have rn := (T.mkQ.comp L.subtype).finrank_range_add_finrank_ker
      rw [← finrank_map_subtype_eq L, LinearMap.ker_comp, map_comap_eq,
        range_subtype, LinearMap.range_comp, range_subtype,
        T.ker_mkQ, inf_eq_right.mpr cover] at rn
      rw [Set.range_comp, ← map_span]
      change finrank ℚ (L.map T.mkQ) ≤ 31
      omega
    obtain ⟨f,hf,sp,_⟩ := exists_fun_fin_finrank_span_eq ℚ (Set.range (T.mkQ ∘ x))
    choose idx hidx using hf
    obtain ⟨J,sub,_,size⟩ := exists_subsuperset_card_eq (n := 31)
      (subset_univ (univ.image idx)) (card_image_le.trans (by simpa using qdim)) (by decide)
    let e := (equivFinOfCardEq size).symm
    let d := (equivFinOfCardEq (show Jᶜ.card = 16 by simp [card_compl,size])).symm
    let a := fun i ↦ u (e i)
    let b := fun i ↦ v (e i)
    let l := fun j ↦ u (d j)
    let G := Set.range fun i ↦ P (a i) (b i)
    let S := span ℚ G
    have subG (j) (hj : j ∈ J) : x j ∈ G := by
      obtain ⟨i,hi⟩ := e.surjective ⟨j,hj⟩
      exact ⟨i, by simp [a,b,x,hi]⟩
    have lift : L ≤ S ⊔ T := by
      rw [← T.ker_mkQ, ← comap_map_eq, ← map_le_iff_le_comap]
      unfold L
      rw [map_span, ← Set.range_comp, ← sp]
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact ⟨x (idx i),subset_span (subG _ (sub (mem_image_of_mem idx (mem_univ i)))),hidx i⟩
    refine ⟨a,b,l,sup_le (span_mono Set.subset_union_left) (cover.trans ?_)⟩
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply subset_span
    by_cases hj : j ∈ J
    · exact Or.inl (subG j hj)
    · obtain ⟨i,hi⟩ := d.surjective ⟨j,mem_compl.mpr hj⟩
      exact Or.inr ⟨lift (subset_span ⟨j,rfl⟩),i,v j,by simp [l,hi,x]⟩
  · rintro ⟨a,b,l,cover⟩
    let G := Set.range fun i ↦ P (a i) (b i)
    let S := span ℚ G
    let bank := G ∪ {m | m ∈ S ⊔ T ∧ ∃ j y, m = P (l j) y}
    let L := span ℚ bank
    have le : L ≤ S ⊔ T := span_le.mpr fun _ h ↦
      Or.elim h (fun h ↦ (show S ≤ S ⊔ T from le_sup_left) (subset_span h)) And.left
    have small : finrank ℚ L ≤ 47 := (finrank_mono le).trans
      ((finrank_add_le_finrank_add_finrank S T).trans
      (Nat.add_le_add (finrank_range_le_card (fun i ↦ P (a i) (b i))) dimT.le))
    obtain ⟨f,hf,sp,_⟩ := exists_fun_fin_finrank_span_eq ℚ bank
    have rep (i : Fin 47) : ∃ p q, ∀ h : i.val < finrank ℚ L, P p q = f ⟨i,h⟩ := by
      by_cases h : i.val < finrank ℚ L
      · rcases hf ⟨i,h⟩ with ⟨j,hj⟩ | ⟨_,j,v,hj⟩
        · exact ⟨a j,b j,fun _ ↦ hj⟩
        · exact ⟨l j,v,fun _ ↦ hj.symm⟩
      · exact ⟨a 0,b 0,fun h' ↦ (h h').elim⟩
    choose u v huv using rep
    refine ⟨u,v,le_trans (le_sup_right.trans cover) (sp.ge.trans (span_mono ?_))⟩
    rintro _ ⟨i,rfl⟩
    exact ⟨Fin.castLE small i,huv _ i.isLt⟩
