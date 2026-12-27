import OMAReductions.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R2_H2_R1_H1_R1

-- Credit: @kumagi

/-! For each pair, use the parent's uniform partition bound to count missing
triples disjoint from that pair. In the reverse direction, deleting a missing
triple gives a smaller shifted pair family; the parent's matching-cap bound
applies to this ordered subset. Double counting these incidences closes the
whole first-side cap-three branch with an exact integer inequality.

The partition bound and shifted graph matching bound are those credited to
@pRizz and @aptimass in the existing ancestors. The selected-pair proof below
strengthens the existing selectedPairMissingTriples lemma to count only
triples disjoint from that pair. Writing k = j+5, all sizes are explicit.
-/

namespace E1020Cap3
open Finset OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R2_H2_R1 E1020SmallPairDraft

theorem weightCapRestricted (j h:ℕ)(hh:2*h≤j+4):h*(9*j+27)≤(3*j+11).choose 2:=by
 rw [Nat.choose_two_right,Nat.le_div_iff_mul_le two_pos,Nat.add_succ_sub_one]
 nlinarith [Nat.zero_le j]

theorem selectedPairDisjointMissing {N j:ℕ}(B:Finset (Fin N))(G:Finset (Finset (Fin N)))
 (hB:B.card=3*(j+5)-1)(hsub:∀ t∈G,t⊆B)(hno:¬G.HasHypergraphMatching (j+5))
 (e:Finset (Fin N))(he:e∈G.filter fun e=>e.card=2):
 (3*j+11).choose 2≤((B.powersetCard 3\G).filter fun d=>Disjoint e d).card:=by
 obtain ⟨he,he2⟩:=mem_filter.1 he
 have hC:(B\e).card=3*(j+4):=by rw [card_sdiff_of_subset (hsub e he),hB,he2];omega
 let f:=((B\e).orderEmbOfFin hC).toEmbedding
 have hf(a:Finset (Fin (3*(j+4)))):a.map f⊆B\e:=fun x hx=>by
   obtain ⟨i,-,rfl⟩:=mem_map.1 hx
   exact orderEmbOfFin_mem _ hC i
 let F:=(powersetCard 3 univ).filter fun t=>t.map f∈G
 have hF:=PartitionSupport.matching_boundary_family_bound (by decide) (by omega) F (filter_subset _ _) ?_
 · have hp:(3*(j+4)).choose 3=(3*j+11).choose 2+(3*(j+4)-1).choose 3:=by
     rw [show 3*(j+4)=3*j+11+1 by omega];rfl
   have:=le_card_sdiff F (powersetCard 3 univ)
   rw [card_powersetCard,card_fin,hp] at this
   exact le_trans (by omega) (this.trans (card_le_card_of_injOn (map f) (fun a ha=>by
     obtain ⟨ha,haF⟩:=mem_sdiff.1 ha
     exact mem_filter.2 ⟨mem_sdiff.2 ⟨mem_powersetCard.2 ⟨(hf a).trans sdiff_subset,(card_map f).trans
       (mem_powersetCard.1 ha).2⟩,fun h=>haF (mem_filter.2 ⟨ha,h⟩)⟩,disjoint_of_subset_right (hf a) disjoint_sdiff⟩)
     (map_injective f).injOn))
 rintro ⟨M,hM,hc,hd⟩
 refine hno ⟨insert e (M.map (mapEmbedding f).toEmbedding),insert_subset he fun t ht=>?_,?_,?_⟩
 · obtain ⟨a,ha,rfl⟩:=mem_map.1 ht
   exact (mem_filter.1 (hM ha)).2
 · rw [card_insert_of_notMem,card_map,hc]
   intro h
   obtain ⟨a,ha,h⟩:=mem_map.1 h
   rw [←h] at he2
   simp [(mem_powersetCard.1 (mem_filter.1 (hM ha)).1).2] at he2
 intro t ht s hs hts
 simp only [coe_insert,Set.mem_insert_iff,mem_coe,mem_map] at ht hs
 rcases ht with rfl|⟨a,ha,rfl⟩<;>rcases hs with rfl|⟨b,hb,rfl⟩
 exacts [(hts rfl).elim,disjoint_of_subset_right (hf b) disjoint_sdiff,
   disjoint_of_subset_left (hf a) sdiff_disjoint,(disjoint_map f).2 (hd ha hb fun h=>hts (congrArg _ h))]

theorem restrictedPairUpper {N j:ℕ}(B:Finset (Fin N))(G:Finset (Finset (Fin N)))
 (hB:B.card=3*(j+5)-1)(hsub:∀ e∈G,e⊆B)
 (hshift:∀ e∈G,∀ i j:Fin N,i∈B→i<j→j∈e→i∉e→insert i (e.erase j)∈G)
 (hno:¬(G.filter fun e=>e.card=2).HasHypergraphMatching 4)
 (d:Finset (Fin N))(hd:d∈B.powersetCard 3\G):
 ((G.filter fun e=>e.card=2).filter fun e=>Disjoint e d).card≤9*j+27:=by
 obtain ⟨hdB,hd⟩:=mem_powersetCard.1 (mem_sdiff.1 hd).1
 have H:=pairBoundMatching (k:=j+4) (s:=3) (by omega) (B\d) (by rw [card_sdiff_of_subset hdB,hB,hd];omega)
   (G.filter fun e=>Disjoint e d) (fun e he=>subset_sdiff.2 ⟨hsub e (mem_filter.1 he).1,(mem_filter.1 he).2⟩)
   (fun e he i j hi hij hj hin=>mem_filter.2 ⟨hshift e (mem_filter.1 he).1 i j (mem_sdiff.1 hi).1 hij hj hin,
     disjoint_insert_left.2 ⟨(mem_sdiff.1 hi).2,disjoint_of_subset_left (erase_subset _ _) (mem_filter.1 he).2⟩⟩)
   fun ⟨M,hM,h⟩=>hno ⟨M,hM.trans (filter_subset_filter _ (filter_subset _ _)),h⟩
 rw [filter_comm,show 3*(j+4)-1=3*j+8+3 by omega,Nat.add_sub_cancel] at H
 simp only [Nat.choose_succ_succ',Nat.choose_zero_right,Nat.choose_one_right,zero_add] at H
 omega

theorem exactCap3 : OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R2_H2_R1_H1_R1.H1:=by
 intro N k t _ _ _ _ _ _ B G hB hsize hshift _ hno _ h4 _
 obtain ⟨j,rfl⟩:∃ j,k=j+5:=⟨k-5,by omega⟩
 rw [TraceRankThree.weight_affine G fun e he=>(hsize e he).2]
 have H:=card_mul_le_card_mul Disjoint (fun e he=>(weightCapRestricted j (t-1-B.card) (by omega)).trans
   (selectedPairDisjointMissing B G hB (fun e he=>(hsize e he).1) hno e he))
   (restrictedPairUpper B G hB (fun e he=>(hsize e he).1) hshift h4)
 have:=card_sdiff_add_card_inter (B.powersetCard 3) G
 rw [card_powersetCard,hB] at this
 have:=card_le_card (show G.filter (·.card=3)⊆B.powersetCard 3∩G from fun e he=>by
   obtain ⟨h1,h2⟩:=mem_filter.1 he
   exact mem_inter.2 ⟨mem_powersetCard.2 ⟨(hsize e h1).1,h2⟩,h1⟩)
 exact le_trans (Nat.add_le_add_left (Nat.le_of_mul_le_mul_right (H.trans_eq' (by ring)) (by omega)) _) (by omega)

end E1020Cap3

theorem OMA.solution : OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R2_H2_R1_H1_R1.H1 := E1020Cap3.exactCap3
