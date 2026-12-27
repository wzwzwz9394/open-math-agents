import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Arxiv.«2607.06396»

-- Proof of Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2.R1.H1.R2.H4.R1.H2
-- Credit: @bigdegenenergy

/-
Generalized Steffen 4-T-join cover theorem: four T-joins covering every edge between once and
three times with total size at most `7/5 |E|` yield four even subgraphs `M i ∆ E2` of the same
total size covering every edge, hence a short cycle cover via Veblen's theorem.
-/

open Finset SimpleGraph
open OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2

namespace OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H2

private lemma card_filter_add_not {α : Type*} [DecidableEq α]
    (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext x; simp only [mem_union, mem_filter]; tauto
  · rw [Finset.disjoint_left]; intro x h1 h2
    simp only [mem_filter] at h1 h2; exact h2.2 h1.2

private lemma even_sum_iff_even_odd_count {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℕ) :
    Even (∑ x ∈ s, f x) ↔ Even (s.filter (fun x => Odd (f x))).card := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.filter_insert]
    by_cases ho : Odd (f a)
    · simp only [ho, ite_true, Finset.card_insert_of_notMem (fun h => ha (Finset.mem_filter.mp h).1)]
      rw [Nat.even_add, Nat.even_add]
      have hna : ¬ Even (f a) := Nat.not_even_iff_odd.mpr ho
      have hn1 : ¬ Even (1 : ℕ) := by decide
      tauto
    · simp only [ho, ite_false]
      have hea : Even (f a) := Nat.not_odd_iff_even.mp ho
      rw [Nat.even_add]
      tauto

private lemma even_symmDiff_of_iff {V : Type} [DecidableEq V]
    (A B : Finset (Sym2 V)) (v : V)
    (h : Even (A.filter (v ∈ ·)).card ↔ Even (B.filter (v ∈ ·)).card) :
    Even (((A \ B) ∪ (B \ A)).filter (v ∈ ·)).card := by
  have h1 : (((A \ B) ∪ (B \ A)).filter (v ∈ ·)).card +
      2 * ((A ∩ B).filter (v ∈ ·)).card =
      (A.filter (v ∈ ·)).card + (B.filter (v ∈ ·)).card := by
    have a1 : (A.filter (v ∈ ·)).card =
        ((A \ B).filter (v ∈ ·)).card + ((A ∩ B).filter (v ∈ ·)).card := by
      rw [← card_union_of_disjoint]
      · congr 1; ext e; simp only [mem_filter, mem_union, mem_sdiff, mem_inter]; tauto
      · rw [Finset.disjoint_left]; intro e h1 h2
        simp only [mem_filter, mem_sdiff, mem_inter] at h1 h2; tauto
    have a2 : (B.filter (v ∈ ·)).card =
        ((B \ A).filter (v ∈ ·)).card + ((A ∩ B).filter (v ∈ ·)).card := by
      rw [← card_union_of_disjoint]
      · congr 1; ext e; simp only [mem_filter, mem_union, mem_sdiff, mem_inter]; tauto
      · rw [Finset.disjoint_left]; intro e h1 h2
        simp only [mem_filter, mem_sdiff, mem_inter] at h1 h2; tauto
    have a3 : (((A \ B) ∪ (B \ A)).filter (v ∈ ·)).card =
        ((A \ B).filter (v ∈ ·)).card + ((B \ A).filter (v ∈ ·)).card := by
      rw [filter_union, card_union_of_disjoint]
      rw [Finset.disjoint_left]; intro e h1 h2
      simp only [mem_filter, mem_sdiff] at h1 h2; tauto
    omega
  have hev : Even ((A.filter (v ∈ ·)).card + (B.filter (v ∈ ·)).card) := by
    rw [Nat.even_add]; exact h
  obtain ⟨r, hr⟩ := hev
  exact ⟨r - ((A ∩ B).filter (v ∈ ·)).card, by omega⟩

theorem proof : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1.H2 := by
  intro V _ _ G _ h4t
  classical
  obtain ⟨M, hMsub, hMpar, hMcov, hMlt4, hMsum⟩ := h4t
  let cnt : Sym2 V → ℕ := fun e => (Finset.univ.filter fun i : Fin 4 => e ∈ M i).card
  have hcnt_bounds : ∀ e ∈ G.edgeFinset, 1 ≤ cnt e ∧ cnt e ≤ 3 := by
    intro e he
    constructor
    · obtain ⟨i, hi⟩ := hMcov e he
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    · obtain ⟨i, hi⟩ := hMlt4 e he
      have hsub : (Finset.univ.filter fun j : Fin 4 => e ∈ M j) ⊆ Finset.univ.erase i := by
        intro j hj
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ j⟩
        rintro rfl
        exact hi (Finset.mem_filter.mp hj).2
      have hle : cnt e ≤ (Finset.univ.erase i).card := Finset.card_le_card hsub
      have her : (Finset.univ.erase i).card = 3 := by simp
      omega
  let E2 : Finset (Sym2 V) := G.edgeFinset.filter fun e => cnt e = 2
  have hE2sub : E2 ⊆ G.edgeFinset := Finset.filter_subset _ _
  have hE2par : ∀ v, Even (E2.filter (v ∈ ·)).card ↔ Even (G.degree v) := by
    intro v
    have hsum_eq : ∑ e ∈ G.incidenceFinset v, cnt e =
        ∑ i : Fin 4, ((M i).filter (v ∈ ·)).card := by
      calc ∑ e ∈ G.incidenceFinset v, cnt e
          = ∑ e ∈ G.incidenceFinset v, ∑ i : Fin 4, if e ∈ M i then 1 else 0 := by
              congr 1; ext e; dsimp only [cnt]; rw [Finset.card_filter]
        _ = ∑ i : Fin 4, ∑ e ∈ G.incidenceFinset v, if e ∈ M i then 1 else 0 :=
              Finset.sum_comm
        _ = ∑ i : Fin 4, ((M i).filter (v ∈ ·)).card := by
              congr 1; ext i
              rw [← Finset.card_filter]
              congr 1; ext e
              simp only [mem_filter, incidenceFinset_eq_filter]
              exact ⟨fun ⟨⟨_, hv⟩, hm⟩ => ⟨hm, hv⟩, fun ⟨hm, hv⟩ => ⟨⟨hMsub i hm, hv⟩, hm⟩⟩
    have hsum_even : Even (∑ e ∈ G.incidenceFinset v, cnt e) := by
      rw [hsum_eq, Fin.sum_univ_four]
      have h0 := hMpar 0 v
      have h1 := hMpar 1 v
      have h2 := hMpar 2 v
      have h3 := hMpar 3 v
      rw [Nat.even_add, Nat.even_add, Nat.even_add]
      tauto
    have hodd_even : Even ((G.incidenceFinset v).filter (fun e => Odd (cnt e))).card :=
      (even_sum_iff_even_odd_count (G.incidenceFinset v) cnt).mp hsum_even
    have hcomp : ((G.incidenceFinset v).filter (fun e => Odd (cnt e))).card +
        (E2.filter (v ∈ ·)).card = G.degree v := by
      rw [← card_incidenceFinset_eq_degree]
      have hE2eq : E2.filter (v ∈ ·) =
          (G.incidenceFinset v).filter (fun e => ¬ Odd (cnt e)) := by
        ext e
        simp only [E2, mem_filter, incidenceFinset_eq_filter]
        constructor
        · rintro ⟨⟨he, h2⟩, hv⟩
          refine ⟨⟨he, hv⟩, ?_⟩
          rw [h2]; decide
        · rintro ⟨⟨he, hv⟩, hno⟩
          have hb := hcnt_bounds e he
          have hev : Even (cnt e) := Nat.not_odd_iff_even.mp hno
          obtain ⟨k, hk⟩ := hev
          exact ⟨⟨he, by omega⟩, hv⟩
      rw [hE2eq]
      exact card_filter_add_not (G.incidenceFinset v) (fun e => Odd (cnt e))
    rw [← hcomp, Nat.even_add]
    tauto
  let S : Fin 4 → Finset (Sym2 V) := fun i => (M i \ E2) ∪ (E2 \ M i)
  have hSsub : ∀ i, S i ⊆ G.edgeFinset := by
    intro i e he
    rcases Finset.mem_union.mp he with h | h
    · exact hMsub i (Finset.mem_sdiff.mp h).1
    · exact hE2sub (Finset.mem_sdiff.mp h).1
  have hSeven : ∀ i v, Even ((S i).filter (v ∈ ·)).card := by
    intro i v
    exact even_symmDiff_of_iff (M i) E2 v ((hMpar i v).trans (hE2par v).symm)
  have hScnt : ∀ e ∈ G.edgeFinset,
      (Finset.univ.filter fun i : Fin 4 => e ∈ S i).card = cnt e := by
    intro e he
    by_cases h2 : cnt e = 2
    · have heE2 : e ∈ E2 := Finset.mem_filter.mpr ⟨he, h2⟩
      have hfilt : (Finset.univ.filter fun i : Fin 4 => e ∈ S i) =
          (Finset.univ.filter fun i : Fin 4 => e ∉ M i) := by
        ext i
        simp only [S, mem_filter, mem_univ, true_and, mem_union, mem_sdiff]
        tauto
      rw [hfilt]
      have hsum4 : (Finset.univ.filter fun i : Fin 4 => e ∈ M i).card +
          (Finset.univ.filter fun i : Fin 4 => e ∉ M i).card = 4 := by
        rw [card_filter_add_not, Finset.card_univ, Fintype.card_fin]
      change cnt e + (Finset.univ.filter fun i : Fin 4 => e ∉ M i).card = 4 at hsum4
      omega
    · have heE2 : e ∉ E2 := fun h => h2 (Finset.mem_filter.mp h).2
      have hfilt : (Finset.univ.filter fun i : Fin 4 => e ∈ S i) =
          (Finset.univ.filter fun i : Fin 4 => e ∈ M i) := by
        ext i
        simp only [S, mem_filter, mem_univ, true_and, mem_union, mem_sdiff]
        tauto
      rw [hfilt]
  have hSsum : ∑ i : Fin 4, #(S i) = ∑ i : Fin 4, #(M i) := by
    have h1 : ∀ (F : Fin 4 → Finset (Sym2 V)), (∀ i, F i ⊆ G.edgeFinset) →
        ∑ i : Fin 4, #(F i) =
          ∑ e ∈ G.edgeFinset, (Finset.univ.filter fun i : Fin 4 => e ∈ F i).card := by
      intro F hF
      calc ∑ i : Fin 4, #(F i)
          = ∑ i : Fin 4, ∑ e ∈ G.edgeFinset, if e ∈ F i then 1 else 0 := by
              congr 1; ext i
              rw [← Finset.card_filter]
              congr 1; ext e
              simp only [mem_filter]
              exact ⟨fun h => ⟨hF i h, h⟩, fun h => h.2⟩
        _ = ∑ e ∈ G.edgeFinset, ∑ i : Fin 4, if e ∈ F i then 1 else 0 := Finset.sum_comm
        _ = ∑ e ∈ G.edgeFinset, (Finset.univ.filter fun i : Fin 4 => e ∈ F i).card := by
              congr 1; ext e; rw [Finset.card_filter]
    rw [h1 S hSsub, h1 M hMsub]
    exact Finset.sum_congr rfl hScnt
  obtain ⟨C0, hC0, hl0⟩ :=
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1.even_set_cover
      G (S 0) (hSsub 0) (hSeven 0)
  obtain ⟨C1, hC1, hl1⟩ :=
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1.even_set_cover
      G (S 1) (hSsub 1) (hSeven 1)
  obtain ⟨C2, hC2, hl2⟩ :=
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1.even_set_cover
      G (S 2) (hSsub 2) (hSeven 2)
  obtain ⟨C3, hC3, hl3⟩ :=
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1.even_set_cover
      G (S 3) (hSsub 3) (hSeven 3)
  refine ⟨C0 + C1 + C2 + C3, ?_, ?_⟩
  · intro e he
    have hpos : 0 < (Finset.univ.filter fun i : Fin 4 => e ∈ S i).card := by
      rw [hScnt e he]; exact (hcnt_bounds e he).1
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    have hei : e ∈ S i := (Finset.mem_filter.mp hi).2
    fin_cases i
    · obtain ⟨c, hc, hce⟩ := hC0 e hei
      exact ⟨c, by simp [hc], hce⟩
    · obtain ⟨c, hc, hce⟩ := hC1 e hei
      exact ⟨c, by simp [hc], hce⟩
    · obtain ⟨c, hc, hce⟩ := hC2 e hei
      exact ⟨c, by simp [hc], hce⟩
    · obtain ⟨c, hc, hce⟩ := hC3 e hei
      exact ⟨c, by simp [hc], hce⟩
  · rw [Arxiv.«2607.06396».totalLength_le_seven_fifths_iff]
    simp only [Arxiv.«2607.06396».totalLength_add]
    rw [Fin.sum_univ_four, Fin.sum_univ_four] at hSsum
    rw [Fin.sum_univ_four] at hMsum
    omega

end OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H2

private theorem joinCase :
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1.H2 :=
  OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H2.proof

-- Proof of Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2.R1.H1.R2.H4.R1.H3
-- Credit: @bigdegenenergy

open Finset SimpleGraph
open OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2

namespace OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H3

theorem proof : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1.H3 := by
  intro V _ _ G _ hnear
  classical
  obtain ⟨S, T, c, hS, hT, hSe, hTe, hcov, hlen⟩ := hnear
  set Z := (S \ T) ∪ (T \ S) with hZdef
  have hZ : Z ⊆ G.edgeFinset := by
    intro e he
    rcases mem_union.mp he with h | h
    · exact hS (mem_sdiff.mp h).1
    · exact hT (mem_sdiff.mp h).1
  have hZe : ∀ v, Even (Z.filter (v ∈ ·)).card := by
    intro v
    have h1 : (Z.filter (v ∈ ·)).card + 2 * ((S ∩ T).filter (v ∈ ·)).card =
        (S.filter (v ∈ ·)).card + (T.filter (v ∈ ·)).card := by
      have a1 : (S.filter (v ∈ ·)).card =
          ((S \ T).filter (v ∈ ·)).card + ((S ∩ T).filter (v ∈ ·)).card := by
        rw [← card_union_of_disjoint]
        · congr 1; ext e; simp only [mem_filter, mem_union, mem_sdiff, mem_inter]; tauto
        · rw [Finset.disjoint_left]; intro e h1 h2
          simp only [mem_filter, mem_sdiff, mem_inter] at h1 h2; tauto
      have a2 : (T.filter (v ∈ ·)).card =
          ((T \ S).filter (v ∈ ·)).card + ((S ∩ T).filter (v ∈ ·)).card := by
        rw [← card_union_of_disjoint]
        · congr 1; ext e; simp only [mem_filter, mem_union, mem_sdiff, mem_inter]; tauto
        · rw [Finset.disjoint_left]; intro e h1 h2
          simp only [mem_filter, mem_sdiff, mem_inter] at h1 h2; tauto
      have a3 : (Z.filter (v ∈ ·)).card =
          ((S \ T).filter (v ∈ ·)).card + ((T \ S).filter (v ∈ ·)).card := by
        rw [hZdef, filter_union, card_union_of_disjoint]
        rw [Finset.disjoint_left]; intro e h1 h2
        simp only [mem_filter, mem_sdiff] at h1 h2; tauto
      omega
    rcases hSe v with ⟨a, ha⟩
    rcases hTe v with ⟨b, hb⟩
    exact ⟨a + b - ((S ∩ T).filter (v ∈ ·)).card, by omega⟩
  have hsum : #S + #T + #Z = 2 * #(S ∪ T) := by
    have b1 := Finset.card_sdiff_add_card_inter S T
    have b2 := Finset.card_sdiff_add_card_inter T S
    rw [Finset.inter_comm] at b2
    have b3 : #Z = #(S \ T) + #(T \ S) := by
      rw [hZdef, card_union_of_disjoint]
      rw [Finset.disjoint_left]; intro e h1 h2; simp only [mem_sdiff] at h1 h2; tauto
    have b4 := Finset.card_union_add_card_inter S T
    omega
  have hSTsub : S ∪ T ⊆ G.edgeFinset := Finset.union_subset hS hT
  have hsplit : #(G.edgeFinset \ (S ∪ T)) + #(S ∪ T) = #G.edgeFinset := by
    rw [Finset.card_sdiff_of_subset hSTsub]
    have := Finset.card_le_card hSTsub
    omega
  have finish (X Y : Finset (Sym2 V)) (hX : X ⊆ G.edgeFinset) (hY : Y ⊆ G.edgeFinset)
      (hXe : ∀ v, Even (X.filter (v ∈ ·)).card) (hYe : ∀ v, Even (Y.filter (v ∈ ·)).card)
      (hXY : ∀ e ∈ S ∪ T, e ∈ X ∨ e ∈ Y) (hsz : 3 * (#X + #Y) ≤ 4 * #(S ∪ T)) :
      ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
        (Arxiv.«2607.06396».totalLength C : ℚ) ≤ 7 / 5 * #G.edgeFinset := by
    obtain ⟨C1, h1, l1⟩ :=
      OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1.even_set_cover G X hX hXe
    obtain ⟨C2, h2, l2⟩ :=
      OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1.even_set_cover G Y hY hYe
    refine ⟨c ::ₘ (C1 + C2), ?_, ?_⟩
    · intro e he
      by_cases hst : e ∈ S ∪ T
      · rcases hXY e hst with hx | hy
        · obtain ⟨d, hd, hde⟩ := h1 e hx
          exact ⟨d, Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hd)), hde⟩
        · obtain ⟨d, hd, hde⟩ := h2 e hy
          exact ⟨d, Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hd)), hde⟩
      · exact ⟨c, Multiset.mem_cons_self c _, hcov e he hst⟩
    · rw [Arxiv.«2607.06396».totalLength_le_seven_fifths_iff]
      have hcons : Arxiv.«2607.06396».totalLength (c ::ₘ (C1 + C2)) =
          c.length + Arxiv.«2607.06396».totalLength C1 + Arxiv.«2607.06396».totalLength C2 := by
        simp only [Arxiv.«2607.06396».totalLength, Multiset.map_cons, Multiset.sum_cons,
          Multiset.map_add, Multiset.sum_add]
        omega
      rw [hcons]
      omega
  have memZ : ∀ e, e ∈ Z ↔ (e ∈ S ∧ e ∉ T) ∨ (e ∈ T ∧ e ∉ S) := by
    intro e; simp [hZdef, mem_union, mem_sdiff]
  by_cases c1 : 3 * (#S + #T) ≤ 4 * #(S ∪ T)
  · exact finish S T hS hT hSe hTe (fun e he => mem_union.mp he) c1
  by_cases c2 : 3 * (#S + #Z) ≤ 4 * #(S ∪ T)
  · refine finish S Z hS hZ hSe hZe ?_ c2
    intro e he
    rcases mem_union.mp he with hs | ht
    · exact Or.inl hs
    · by_cases hs : e ∈ S
      · exact Or.inl hs
      · exact Or.inr ((memZ e).mpr (Or.inr ⟨ht, hs⟩))
  · refine finish T Z hT hZ hTe hZe ?_ (by omega)
    intro e he
    rcases mem_union.mp he with hs | ht
    · by_cases ht : e ∈ T
      · exact Or.inl ht
      · exact Or.inr ((memZ e).mpr (Or.inl ⟨hs, ht⟩))
    · exact Or.inl ht

end OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H3

private theorem oneCycleCase :
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1.H3 :=
  OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H3.proof

/- Apply the even-set cycle decomposition to each of the five covering edge sets. -/

-- Credit: @bigdegenenergy

open Finset SimpleGraph Arxiv.«2607.06396»
open OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1

private theorem fiveEvenSetsCase : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1.H1 := by
  intro V _ _ G _ h
  classical
  obtain ⟨S, hS, hev, hcov, hbudget⟩ := h
  have combine (I : Finset (Fin 5)) :
      ∃ C : Multiset (Cycle G), (∀ i ∈ I, ∀ e ∈ S i, ∃ c ∈ C, e ∈ c.edges) ∧
        totalLength C ≤ ∑ i ∈ I, (S i).card := by
    induction I using Finset.induction_on with
    | empty => exact ⟨0, by simp, by simp⟩
    | @insert i I hi ih =>
      obtain ⟨D, hD, hDlen⟩ := ih
      obtain ⟨A, hA, hAlen⟩ := even_set_cover G (S i) (hS i) (hev i)
      refine ⟨A + D, ?_, ?_⟩
      · intro j hj e he
        rcases Finset.mem_insert.mp hj with rfl | hj
        · obtain ⟨c, hc, hce⟩ := hA e he
          exact ⟨c, Multiset.mem_add.mpr (Or.inl hc), hce⟩
        · obtain ⟨c, hc, hce⟩ := hD j hj e he
          exact ⟨c, Multiset.mem_add.mpr (Or.inr hc), hce⟩
      · rw [totalLength_add, Finset.sum_insert hi]
        exact Nat.add_le_add hAlen hDlen
  obtain ⟨C, hC, hlen⟩ := combine Finset.univ
  refine ⟨C, ?_, (totalLength_le_seven_fifths_iff G C).mpr (by omega)⟩
  intro e he
  obtain ⟨i, hi⟩ := hcov e he
  exact hC i (Finset.mem_univ i) e hi

theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro V _ _ G _
  dsimp only
  intro h
  rcases h with ht | hn | hfive
  · exact joinCase V G ht
  · exact oneCycleCase V G hn
  · exact fiveEvenSetsCase V G hfive
