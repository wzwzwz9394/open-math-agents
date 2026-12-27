import OMAReductions.R_fullerene_saturation_number_constant_R1
import Mathlib

open OMA.S_fullerene_saturation_number_constant

private def IsMatching {n : ℕ} (G : SimpleGraph (Fin n)) (M : Finset (Sym2 (Fin n))) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧
  (∀ e ∈ M, ∀ e' ∈ M, e ≠ e' → ∀ v, v ∈ e → v ∉ e')

private lemma exists_maximal_matching {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∃ M : Finset (Sym2 (Fin n)), IsMaximalMatching G M := by
  classical
  let S : Finset (Finset (Sym2 (Fin n))) :=
    G.edgeFinset.powerset.filter (IsMatching G)
  have hne : S.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, ?_⟩⟩
    exact ⟨fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩
  obtain ⟨M, hMS, hmax⟩ := Finset.exists_max_image S Finset.card hne
  have hMsub : M ⊆ G.edgeFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp hMS).1
  have hM : IsMatching G M := (Finset.mem_filter.mp hMS).2
  refine ⟨M, hM.1, hM.2, ?_⟩
  intro e he
  by_contra hnone
  push_neg at hnone
  have he_ne : e ∉ M := by
    intro hmem
    induction e using Sym2.ind with
    | _ u v => exact hnone (s(u, v)) hmem u (by simp) (by simp)
  have hins_sub : insert e M ⊆ G.edgeFinset :=
    Finset.insert_subset_iff.mpr ⟨G.mem_edgeFinset.mpr he, hMsub⟩
  have hins_match : IsMatching G (insert e M) := by
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxM
      · exact he
      · exact hM.1 x hxM
    · intro x hx y hy hxy v hvx hvy
      rcases Finset.mem_insert.mp hx with rfl | hxM
      · rcases Finset.mem_insert.mp hy with rfl | hyM
        · exact hxy rfl
        · exact hnone y hyM v hvx hvy
      · rcases Finset.mem_insert.mp hy with rfl | hyM
        · exact hnone x hxM v hvy hvx
        · exact hM.2 x hxM y hyM hxy v hvx hvy
  have hins_mem : insert e M ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hins_sub, hins_match⟩
  have hle := hmax (insert e M) hins_mem
  rw [Finset.card_insert_of_notMem he_ne] at hle
  omega

private lemma matching_two_mul_card_le {n : ℕ} (G : SimpleGraph (Fin n))
    (M : Finset (Sym2 (Fin n))) (hM : IsMaximalMatching G M) :
    2 * M.card ≤ n := by
  classical
  have hdisj : Set.PairwiseDisjoint (M : Set (Sym2 (Fin n))) Sym2.toFinset := by
    intro e he e' he' hne
    change Disjoint e.toFinset e'.toFinset
    rw [Finset.disjoint_left]
    intro v hve hve'
    exact hM.2.1 e he e' he' hne v (Sym2.mem_toFinset.mp hve) (Sym2.mem_toFinset.mp hve')
  have hcard_each : ∀ e ∈ M, e.toFinset.card = 2 := by
    intro e he
    have hnd : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet (hM.1 e he)
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by simpa [Sym2.isDiag_iff_proj_eq] using hnd
      rw [Sym2.toFinset_mk_eq]
      simp [huv]
  calc 2 * M.card = ∑ _ ∈ M, 2 := by simp [mul_comm]
    _ = ∑ e ∈ M, e.toFinset.card := (Finset.sum_congr rfl hcard_each).symm
    _ = (M.biUnion Sym2.toFinset).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = n := by simp

theorem OMA.solution : OMA.R_fullerene_saturation_number_constant_R1.H1 := by
  refine ⟨10, fun n G _ _ _ _ _ hn60 => ?_⟩
  obtain ⟨M, hM⟩ := exists_maximal_matching G
  refine ⟨M, hM, ?_⟩
  have h2M : 2 * M.card ≤ n := matching_two_mul_card_le G M hM
  have h2M_r : (2 : ℝ) * (M.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2M
  have hn60_r : (n : ℝ) ≤ 60 := by exact_mod_cast hn60
  linarith
