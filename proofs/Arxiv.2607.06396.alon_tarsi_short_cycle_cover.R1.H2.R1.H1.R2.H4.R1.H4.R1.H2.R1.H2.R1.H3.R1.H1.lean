import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-! Transport cycle covers along homomorphisms by retaining edges of odd multiplicity. -/

-- Credit: @bigdegenenergy

open Finset SimpleGraph Arxiv.«2607.06396»

namespace OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1

open OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1

variable {V : Type} [DecidableEq V]

private def oddEdges : List (Sym2 V) → Finset (Sym2 V)
  | [] => ∅
  | e :: l => if e ∈ oddEdges l then (oddEdges l).erase e else insert e (oddEdges l)

private theorem oddEdges_spec (e : Sym2 V) (l : List (Sym2 V)) :
    e ∈ oddEdges l ↔ l.count e % 2 = 1 := by
  induction l with
  | nil => simp [oddEdges]
  | cons a l ih =>
    by_cases hea : e = a
    · subst a
      by_cases h : e ∈ oddEdges l
      · have hodd := ih.mp h
        simp only [oddEdges, if_pos h, mem_erase, ne_self_iff_false, false_and,
          false_iff, List.count_cons_self]
        omega
      · have hnot : List.count e l % 2 ≠ 1 := fun hh => h (ih.mpr hh)
        simp only [oddEdges, if_neg h, mem_insert, true_or, true_iff,
          List.count_cons_self]
        omega
    · by_cases h : a ∈ oddEdges l <;>
        simp [oddEdges, h, hea, Ne.symm hea, ih]

private theorem oddEdges_subset (l : List (Sym2 V)) : oddEdges l ⊆ l.toFinset := by
  intro e he
  rw [oddEdges_spec] at he
  exact List.mem_toFinset.mpr (List.count_pos_iff.mp (by omega))

private theorem oddEdges_card (l : List (Sym2 V)) : (oddEdges l).card ≤ l.length :=
  (card_le_card (oddEdges_subset l)).trans (List.toFinset_card_le l)

private theorem oddEdges_degree {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (x : V) :
    ((oddEdges p.edges).filter (x ∈ ·)).card % 2 =
      ((if x = u then 1 else 0) + (if x = v then 1 else 0)) % 2 := by
  induction p with
  | nil =>
    simp only [Walk.edges_nil, oddEdges, filter_empty, card_empty, Nat.zero_mod]
    split <;> decide
  | @cons u w v h p ih =>
    let S := oddEdges p.edges
    let e : Sym2 V := s(u,w)
    let F := fun (T : Finset (Sym2 V)) => T.filter (x ∈ ·)
    change (F S).card % 2 = _ at ih
    change (F (if e ∈ S then S.erase e else insert e S)).card % 2 = _
    have he : x ∈ e ↔ x = u ∨ x = w := Sym2.mem_iff
    have hn := h.ne
    have hpar : (F (if e ∈ S then S.erase e else insert e S)).card % 2 =
        ((F S).card + (if x ∈ e then 1 else 0)) % 2 := by
      by_cases hx : x ∈ e
      · by_cases hm : e ∈ S
        · have hm' : e ∈ F S := mem_filter.mpr ⟨hm, hx⟩
          have hf : F (S.erase e) = (F S).erase e := by
            ext d
            simp only [F, mem_filter, mem_erase]
            tauto
          rw [if_pos hm, if_pos hx, hf, card_erase_of_mem hm']
          have := card_pos.mpr ⟨e, hm'⟩
          omega
        · have hm' : e ∉ F S := fun h => hm (mem_filter.mp h).1
          rw [if_neg hm, if_pos hx]
          change ((insert e S).filter (x ∈ ·)).card % 2 = _
          rw [filter_insert, if_pos hx, card_insert_of_notMem hm']
      · have hf : F (S.erase e) = F S := by
          ext d
          by_cases hd : d = e
          · subst d
            simp [F, hx]
          · simp [F, hd]
        have hf' : F (insert e S) = F S := by simp [F, filter_insert, hx]
        by_cases hm : e ∈ S <;> simp [hm, hx, hf, hf']
    have htoggles : (if x ∈ e then 1 else 0 : ℕ) =
        (if x = u then 1 else 0) + (if x = w then 1 else 0) := by
      simp only [he]
      by_cases hu : x = u
      · have hw : x ≠ w := fun hw => hn (hu.symm.trans hw)
        rw [if_pos (Or.inl hu), if_pos hu, if_neg hw]
      · by_cases hw : x = w
        · rw [if_pos (Or.inr hw), if_neg hu, if_pos hw]
        · rw [if_neg (not_or.mpr ⟨hu, hw⟩), if_neg hu, if_neg hw]
    rw [hpar, htoggles]
    generalize (if x = u then 1 else 0 : ℕ) = a
    generalize (if x = w then 1 else 0 : ℕ) = b at ih ⊢
    generalize (if x = v then 1 else 0 : ℕ) = c at ih ⊢
    omega


private theorem mappedCycleCover {V W : Type} [Fintype V] [DecidableEq V]
    [DecidableEq W] {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W}
    (f : H →g G) (c : Cycle H) :
    ∃ D : Multiset (Cycle G),
      (∀ d ∈ c.edges, ∀ e, Sym2.map f d = e →
        (∀ d' ∈ H.edgeSet, Sym2.map f d' = e → d' = d) →
        ∃ k ∈ D, e ∈ k.edges) ∧ totalLength D ≤ c.length := by
  let p := c.walk.map f
  let S := oddEdges p.edges
  have hsub : S ⊆ G.edgeFinset := by
    intro e he
    exact mem_edgeFinset.mpr (p.edges_subset_edgeSet
      (List.mem_toFinset.mp (oddEdges_subset p.edges he)))
  have hev (x : V) : Even (S.filter (x ∈ ·)).card := by
    rw [Nat.even_iff]
    have h := oddEdges_degree p x
    change (S.filter (x ∈ ·)).card % 2 = _ at h
    rw [h]
    split <;> decide
  obtain ⟨D, hD, hlen⟩ :=
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1.even_set_cover
      G S hsub hev
  refine ⟨D, ?_, hlen.trans (oddEdges_card p.edges |>.trans_eq ?_)⟩
  · intro d hd e hde hsingle
    apply hD
    change e ∈ oddEdges p.edges
    rw [oddEdges_spec]
    have hcount : p.edges.count e = c.walk.edges.count d := by
      change ((c.walk.map f).edges).count e = _
      rw [Walk.edges_map]
      simp only [List.count_eq_countP, List.countP_map]
      apply List.countP_congr
      intro d' hd'
      simp only [Function.comp_apply, beq_iff_eq]
      exact ⟨hsingle d' (c.walk.edges_subset_edgeSet hd'), fun heq => heq ▸ hde⟩
    rw [hcount, List.count_eq_one_of_mem c.isCycle.isTrail.edges_nodup hd]
  · rw [Walk.length_edges, Walk.length_map]
    rfl

private theorem mapFamily {V W : Type} [Fintype V] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W}
    (f : H →g G) (C : Multiset (Cycle H)) :
    ∃ D : Multiset (Cycle G),
      (∀ c ∈ C, ∀ d ∈ c.edges, ∀ e, Sym2.map f d = e →
        (∀ d' ∈ H.edgeSet, Sym2.map f d' = e → d' = d) →
        ∃ k ∈ D, e ∈ k.edges) ∧ totalLength D ≤ totalLength C := by
  induction C using Multiset.induction_on with
  | empty => exact ⟨0, by simp, le_rfl⟩
  | cons c C ih =>
    obtain ⟨A, hA, hAlen⟩ := mappedCycleCover f c
    obtain ⟨B, hB, hBlen⟩ := ih
    refine ⟨A + B, ?_, ?_⟩
    · intro k hk d hd e hde hsingle
      rcases Multiset.mem_cons.mp hk with rfl | hk
      · obtain ⟨l, hl, hle⟩ := hA d hd e hde hsingle
        exact ⟨l, Multiset.mem_add.mpr (Or.inl hl), hle⟩
      · obtain ⟨l, hl, hle⟩ := hB k hk d hd e hde hsingle
        exact ⟨l, Multiset.mem_add.mpr (Or.inr hl), hle⟩
    · rw [totalLength_add]
      simp only [totalLength, Multiset.map_cons, Multiset.sum_cons]
      exact Nat.add_le_add hAlen hBlen

theorem transport : H1 := by
  intro V W _ _ _ _ G _ H _ f C hC
  obtain ⟨D, hD, hlen⟩ := mapFamily f C
  refine ⟨D, ?_, hlen⟩
  rintro e ⟨d, hd, hde, hsingle⟩
  obtain ⟨c, hc, hcd⟩ := hC d (mem_edgeFinset.mpr hd)
  exact hD c hc d hcd e hde hsingle

end OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 :=
  OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1.transport
