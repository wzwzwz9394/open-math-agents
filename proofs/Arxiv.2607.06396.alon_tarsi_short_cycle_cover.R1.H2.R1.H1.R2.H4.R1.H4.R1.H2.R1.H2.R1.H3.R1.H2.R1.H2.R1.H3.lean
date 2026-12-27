import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib
/-! Restrict a cover to local parity profiles and glue matching profiles. -/

-- Credit: @bigdegenenergy

open Finset SimpleGraph
open scoped Classical

open private Split SideProfile BudgetFamily Matched from OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
open private EvenAt from OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1

namespace OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem glue {E A D : Finset (Sym2 V)} {k : ℕ} {P : Fin k → Finset V}
    {a d : ℕ} (hdis : Disjoint A D) (hE : A ∪ D = E)
    (hA : SideProfile A P a) (hD : SideProfile D P d)
    (hcost : 5 * (a + d) ≤ 7 * E.card) : BudgetFamily E := by
  obtain ⟨J, hJ, hcovJ, ha⟩ := hA
  obtain ⟨K, hK, hcovK, hd⟩ := hD
  have hAE : A ⊆ E := hE ▸ subset_union_left
  have hDE : D ⊆ E := hE ▸ subset_union_right
  let S (i : Fin k) := J i ∪ K i
  have hJK (i) : Disjoint (J i) (K i) :=
    hdis.mono (hJ i).1 (hK i).1
  have hS (i) : S i ⊆ E ∧ EvenAt (S i) := by
    refine ⟨union_subset ((hJ i).1.trans hAE) ((hK i).1.trans hDE), ?_⟩
    intro v
    change Even (((J i ∪ K i).filter (v ∈ ·)).card)
    rw [filter_union, card_union_of_disjoint ((hJK i).mono (filter_subset _ _) (filter_subset _ _)),
      Nat.even_add', ← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd, (hJ i).2 v, (hK i).2 v]
  refine ⟨List.ofFn S, ?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hT
    exact hS i
  · intro e he
    rw [← hE] at he
    rcases mem_union.mp he with he | he
    · obtain ⟨i, hi⟩ := hcovJ e he
      exact ⟨S i, List.mem_ofFn.mpr ⟨i, rfl⟩, mem_union_left _ hi⟩
    · obtain ⟨i, hi⟩ := hcovK e he
      exact ⟨S i, List.mem_ofFn.mpr ⟨i, rfl⟩, mem_union_right _ hi⟩
  · simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply]
    have hsum : (∑ i, (S i).card) = (∑ i, (J i).card) + ∑ i, (K i).card := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => card_union_of_disjoint (hJK i)
    rw [hsum]
    omega

private def oddVertices (W : Finset (Sym2 V)) : Finset V :=
  univ.filter fun v => Odd (W.filter (v ∈ ·)).card

private theorem evenOddVertices (G : SimpleGraph V) [DecidableRel G.Adj]
    {W : Finset (Sym2 V)} (hW : W ⊆ G.edgeFinset) : Even (oddVertices W).card := by
  let J := SimpleGraph.fromEdgeSet (W : Set (Sym2 V))
  have hJ : J.edgeFinset = W := by
    ext e
    rw [mem_edgeFinset, show J.edgeSet = _ from edgeSet_fromEdgeSet _]
    simp only [Set.mem_sdiff, mem_coe]
    exact ⟨And.left, fun he => ⟨he, G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (hW he))⟩⟩
  have hdeg (v : V) : J.degree v = (W.filter (v ∈ ·)).card := by
    rw [← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter, hJ]
  simpa only [oddVertices, hdeg] using J.even_card_odd_degree_vertices

private theorem project (G : SimpleGraph V) [DecidableRel G.Adj]
    (A D : Finset (Sym2 V)) (X : Finset V) (hs : Split G.edgeFinset A D X)
    (hb : BudgetFamily G.edgeFinset) : Matched G.edgeFinset A D X := by
  obtain ⟨L, hL, hcov, hcost⟩ := hb
  let U (i : Fin L.length) := L.get i
  let J i := U i ∩ A
  let K i := U i ∩ D
  let P i := oddVertices (J i)
  have hU i := hL (U i) (L.get_mem i)
  have hJK i : Disjoint (J i) (K i) :=
    hs.1.mono inter_subset_right inter_subset_right
  have hunion i : J i ∪ K i = U i := by
    rw [show J i ∪ K i = U i ∩ (A ∪ D) from (inter_union_distrib_left ..).symm, hs.2.1,
      inter_eq_left.mpr (hU i).1]
  have hodd i (v : V) :
      Odd (((J i).filter (v ∈ ·)).card) ↔ Odd (((K i).filter (v ∈ ·)).card) := by
    apply Nat.even_add'.mp
    rw [← card_union_of_disjoint ((hJK i).mono (filter_subset _ _) (filter_subset _ _)),
      ← filter_union, hunion]
    exact (hU i).2 v
  have hP i (v : V) : v ∈ P i ↔ Odd (((J i).filter (v ∈ ·)).card) := by
    simp [P, oddVertices]
  have hX i : P i ⊆ X := by
    intro v hv
    have hj := (hP i v).mp hv
    have hk := (hodd i v).mp hj
    have hne {n : ℕ} (h : Odd n) : n ≠ 0 := by
      rintro rfl
      simp at h
    obtain ⟨e, he⟩ := card_pos.mp (Nat.pos_of_ne_zero (hne hj))
    obtain ⟨f, hf⟩ := card_pos.mp (Nat.pos_of_ne_zero (hne hk))
    exact (hs.2.2.2.2.1 v).mpr
      ⟨⟨e, inter_subset_right (mem_filter.mp he).1, (mem_filter.mp he).2⟩,
        ⟨f, inter_subset_right (mem_filter.mp hf).1, (mem_filter.mp hf).2⟩⟩
  have hcovU (e : Sym2 V) (he : e ∈ G.edgeFinset) : ∃ i, e ∈ U i := by
    obtain ⟨S, hS, heS⟩ := hcov e he
    have hList : List.ofFn U = L := List.ofFn_getElem
    rw [← hList] at hS
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hS
    exact ⟨i, heS⟩
  have hAE : A ⊆ G.edgeFinset := hs.2.1 ▸ subset_union_left
  have hDE : D ⊆ G.edgeFinset := hs.2.1 ▸ subset_union_right
  have hcostEq : (∑ i, (J i).card) + (∑ i, (K i).card) = (L.map Finset.card).sum := by
    have hList : List.ofFn U = L := List.ofFn_getElem
    calc
      _ = ∑ i, (U i).card := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun i _ => by rw [← card_union_of_disjoint (hJK i), hunion]
      _ = ((List.ofFn U).map Finset.card).sum := by
        simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply]
      _ = _ := by rw [hList]
  refine ⟨L.length, P, ∑ i, (J i).card, ∑ i, (K i).card, fun i => ⟨hX i, evenOddVertices G (W := J i)
    (inter_subset_left.trans (hU i).1)⟩, ?_, ?_, ?_⟩
  · refine ⟨J, ?_, ?_, le_rfl⟩
    · intro i
      exact ⟨inter_subset_right, fun v => by rw [hP i, Nat.not_odd_iff_even]⟩
    · intro e he
      obtain ⟨i, hi⟩ := hcovU e (hAE he)
      exact ⟨i, mem_inter.mpr ⟨hi, he⟩⟩
  · refine ⟨K, ?_, ?_, le_rfl⟩
    · intro i
      exact ⟨inter_subset_right, fun v => by rw [hP i, hodd i, Nat.not_odd_iff_even]⟩
    · intro e he
      obtain ⟨i, hi⟩ := hcovU e (hDE he)
      exact ⟨i, mem_inter.mpr ⟨hi, he⟩⟩
  · rwa [hcostEq]

theorem exactProfiles (G : SimpleGraph V) [DecidableRel G.Adj]
    (A D : Finset (Sym2 V)) (X : Finset V) (hs : Split G.edgeFinset A D X) :
    BudgetFamily G.edgeFinset ↔ Matched G.edgeFinset A D X := by
  refine ⟨project G A D X hs, ?_⟩
  intro h
  obtain ⟨k, P, a, d, _, hA, hD, hcost⟩ := h
  exact glue hs.1 hs.2.1 hA hD hcost

end OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro V _ _ G _ A D X hs
  exact OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3.exactProfiles G A D X hs
