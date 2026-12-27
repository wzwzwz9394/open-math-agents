import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1

-- Credit: @bigdegenenergy

open Finset SimpleGraph Arxiv.«2607.06396»
open OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1
open scoped Classical

namespace OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1

variable {V : Type} [Fintype V] [DecidableEq V]

private def EvenAt (S : Finset (Sym2 V)) : Prop :=
  ∀ v, Even (S.filter (v ∈ ·)).card

private def Basis (E T : Finset (Sym2 V)) (B : Sym2 V → Finset (Sym2 V)) : Prop :=
  T ⊆ E ∧ T.card + 1 = Fintype.card V ∧
  (∀ S ⊆ T, EvenAt S → S = ∅) ∧
  (∀ d ∈ E \ T, B d ⊆ E ∧ EvenAt (B d) ∧ B d \ T = {d})

private theorem closedTrailEven {G : SimpleGraph V} {u : V} (w : G.Walk u u)
    (hw : w.IsTrail) : EvenAt w.edges.toFinset := by
  intro v
  have hcount := (hw.even_countP_edges_iff v).mpr (fun h => absurd rfl h)
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hw.edges_nodup.filter _),
    List.toFinset_filter] at hcount
  simpa using hcount

theorem basisExists (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (evenCover : ∀ (T : SimpleGraph V) [DecidableRel T.Adj] (S : Finset (Sym2 V)),
      S ⊆ T.edgeFinset → EvenAt S →
        ∃ C : Multiset (Cycle T), (∀ e ∈ S, ∃ c ∈ C, e ∈ c.edges)) :
    ∃ T B, Basis G.edgeFinset T B := by
  obtain ⟨T, hTG, ht⟩ := hconn.exists_isTree_le
  classical
  have hsub : T.edgeFinset ⊆ G.edgeFinset := by
    intro e he
    exact mem_edgeFinset.mpr (edgeSet_mono hTG (mem_edgeFinset.mp he))
  have hacyc (S : Finset (Sym2 V)) (hS : S ⊆ T.edgeFinset) (hSe : EvenAt S) :
      S = ∅ := by
    obtain ⟨C, hC⟩ := evenCover T S hS hSe
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨c, _, _⟩ := hC e he
    exact ht.isAcyclic c.walk c.isCycle
  have hfund : ∀ d ∈ G.edgeFinset \ T.edgeFinset,
      ∃ S : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ EvenAt S ∧ S \ T.edgeFinset = {d} := by
    intro d
    induction d using Sym2.inductionOn with
    | _ u v =>
      intro hd
      have hGuv : G.Adj u v := mem_edgeFinset.mp (mem_sdiff.mp hd).1
      have hnot : s(u, v) ∉ T.edgeFinset := (mem_sdiff.mp hd).2
      obtain ⟨p, hp, _⟩ := ht.existsUnique_path v u
      have hpT : ∀ e ∈ p.edges, e ∈ T.edgeFinset :=
        fun e he => mem_edgeFinset.mpr (p.edges_subset_edgeSet he)
      let w := Walk.cons hGuv (p.mapLe hTG)
      have hwEdges : w.edges = s(u, v) :: p.edges := by
        simp [w, Walk.edges_mapLe_eq_edges]
      have hw : w.IsTrail := by
        rw [Walk.isTrail_def, hwEdges]
        exact List.nodup_cons.mpr ⟨fun he => hnot (hpT _ he), hp.isTrail.edges_nodup⟩
      refine ⟨w.edges.toFinset, ?_, closedTrailEven w hw, ?_⟩
      · intro e he
        exact mem_edgeFinset.mpr (w.edges_subset_edgeSet (List.mem_toFinset.mp he))
      · ext e
        simp only [mem_sdiff, List.mem_toFinset, hwEdges, List.mem_cons, mem_singleton]
        constructor
        · rintro ⟨rfl | hep, hn⟩
          · rfl
          · exact (hn (hpT _ hep)).elim
        · rintro rfl
          exact ⟨Or.inl rfl, hnot⟩
  let B (d : Sym2 V) : Finset (Sym2 V) :=
    if hd : d ∈ G.edgeFinset \ T.edgeFinset then (hfund d hd).choose else ∅
  refine ⟨T.edgeFinset, B, hsub, ht.card_edgeFinset, hacyc, ?_⟩
  intro d hd
  simpa only [B, dif_pos hd] using (hfund d hd).choose_spec

end OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro V _ _ G _ hconn
  apply OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1.basisExists G hconn
  intro T _ S hsub hev
  obtain ⟨C, hC, _⟩ :=
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1.even_set_cover
      T S hsub hev
  exact ⟨C, hC⟩
