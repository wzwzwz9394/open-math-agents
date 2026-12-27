import OMAReductions.R_Erdos59_erdos_59_variants_big_o_R3_H2_R1

open SimpleGraph

theorem OMA.solution : OMA.R_Erdos59_erdos_59_variants_big_o_R3_H2_R1.H2 := by
  classical
  intro k n H F hfree
  let M := {G : SimpleGraph (Fin n) | Maximal (· ∈ F) G}
  let subsets := fun G : SimpleGraph (Fin n) => G.edgeFinset.powerset
  have bound : F.ncard ≤ M.ncard * 2 ^ extremalNumber n H := by
    rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
    refine le_trans ?_ (Finset.card_biUnion_le_card_mul M.toFinset subsets
      (2 ^ extremalNumber n H) ?_)
    · refine Finset.card_le_card_of_injOn (fun G => G.edgeFinset) ?_ ?_
      · intro G hG
        obtain ⟨J, hle, hmax⟩ := F.toFinite.exists_le_maximal (Set.mem_toFinset.mp hG)
        exact Finset.mem_biUnion.mpr ⟨J, Set.mem_toFinset.mpr hmax,
          Finset.mem_powerset.mpr (edgeFinset_mono hle)⟩
      · intro G _ J _ heq
        exact edgeFinset_inj.mp heq
    · intro J hJ
      have hm : J ∈ M := Set.mem_toFinset.mp hJ
      have he := card_edgeFinset_le_extremalNumber (hfree J hm.1)
      rw [Fintype.card_fin] at he
      unfold subsets
      rw [Finset.card_powerset]
      exact Nat.pow_le_pow_right (by decide) he
  rw [Real.rpow_natCast]
  exact_mod_cast bound
