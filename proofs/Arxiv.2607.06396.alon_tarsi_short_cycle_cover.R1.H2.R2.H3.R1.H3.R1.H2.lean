import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
The symmetric differences of the first matching with the other two are even.
The complement of the three-way symmetric difference is also even in a cubic
graph. These sets cover every edge outside the triple intersection. The repair
family covers that intersection, and the cardinality identity gives the bound.
-/

open Finset SimpleGraph Arxiv.«2607.06396»
open OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1_H3_R1

namespace OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1_H3_R1_H2

private def delta {α : Type*} [DecidableEq α] (A B : Finset α) : Finset α :=
  (A \ B) ∪ (B \ A)

private theorem delta_subset {α : Type*} [DecidableEq α] {A B E : Finset α}
    (ha : A ⊆ E) (hb : B ⊆ E) : delta A B ⊆ E :=
  union_subset (sdiff_subset.trans ha) (sdiff_subset.trans hb)

private theorem card_delta {α : Type*} [DecidableEq α] (A B : Finset α) :
    #(delta A B) + 2 * #(A ∩ B) = #A + #B := by
  have hd : Disjoint (A \ B) (B \ A) := by
    rw [Finset.disjoint_left]
    intro e he hf
    simp only [mem_sdiff] at he hf
    exact he.2 hf.1
  rw [delta, card_union_of_disjoint hd]
  have ha := card_sdiff_add_card_inter A B
  have hb := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at hb
  omega

private theorem filter_delta {α : Type*} [DecidableEq α] (A B : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (delta A B).filter p = delta (A.filter p) (B.filter p) := by
  ext e
  simp only [delta, mem_filter, mem_union, mem_sdiff]
  tauto

private theorem filter_difference {α : Type*} [DecidableEq α] (A B : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (A \ B).filter p = A.filter p \ B.filter p := by
  ext e
  simp only [mem_filter, mem_sdiff]
  tauto

private theorem delta_cover {α : Type*} [DecidableEq α] (A B C : Finset α) (e : α) :
    e ∈ delta A B ∨ e ∈ delta A C ∨ e ∉ delta (delta A B) C ∨ e ∈ (A ∩ B) ∩ C := by
  simp only [delta, mem_union, mem_sdiff, mem_inter]
  tauto

private theorem card_delta_inter {α : Type*} [DecidableEq α] (A B C : Finset α) :
    #(delta A B ∩ C) + 2 * #((A ∩ B) ∩ C) = #(A ∩ C) + #(B ∩ C) := by
  have h1 : delta A B ∩ C = delta (A ∩ C) (B ∩ C) := by
    ext e
    simp only [delta, mem_inter, mem_union, mem_sdiff]
    tauto
  have h2 : (A ∩ B) ∩ C = (A ∩ C) ∩ (B ∩ C) := by
    ext e
    simp only [mem_inter]
    tauto
  rw [h1, h2]
  exact card_delta _ _

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem cover_of_matching_repair
    (even_set_cover : ∀ S : Finset (Sym2 V), S ⊆ G.edgeFinset →
      (∀ v, Even (S.filter (v ∈ ·)).card) →
      ∃ D : Multiset (Cycle G), (∀ e ∈ S, ∃ c ∈ D, e ∈ c.edges) ∧ totalLength D ≤ #S)
    (sum_filter_mem : ∀ X : Finset (Sym2 V), X ⊆ G.edgeFinset →
      ∑ v, (X.filter (v ∈ ·)).card = 2 * #X)
    (hcub : ∀ v, G.degree v = 3)
    (A B C : Finset (Sym2 V)) (ha : A ⊆ G.edgeFinset) (hb : B ⊆ G.edgeFinset)
    (hc : C ⊆ G.edgeFinset) (hpa : ∀ v, (A.filter (v ∈ ·)).card = 1)
    (hpb : ∀ v, (B.filter (v ∈ ·)).card = 1) (hpc : ∀ v, (C.filter (v ∈ ·)).card = 1)
    (R : Multiset (Cycle G)) (hR : ∀ e ∈ (A ∩ B) ∩ C, ∃ c ∈ R, e ∈ c.edges)
    (hbudget : 30 * #(B ∩ C) + 15 * totalLength R ≤ #G.edgeFinset + 60 * #((A ∩ B) ∩ C)) :
    ∃ D : Multiset (Cycle G), IsCycleCover G D ∧
      (totalLength D : ℚ) ≤ 7 / 5 * #G.edgeFinset := by
  let X := delta A B
  let Y := delta A C
  let W := delta X C
  let Z := G.edgeFinset \ W
  have hx : X ⊆ G.edgeFinset := delta_subset ha hb
  have hy : Y ⊆ G.edgeFinset := delta_subset ha hc
  have hw : W ⊆ G.edgeFinset := delta_subset hx hc
  have hz : Z ⊆ G.edgeFinset := sdiff_subset
  have evens (P Q : Finset (Sym2 V)) (hp : ∀ v, (P.filter (v ∈ ·)).card = 1)
      (hq : ∀ v, (Q.filter (v ∈ ·)).card = 1) (v : V) :
      Even (((delta P Q).filter (v ∈ ·)).card) := by
    rw [filter_delta, Nat.even_iff]
    have h := card_delta (P.filter (v ∈ ·)) (Q.filter (v ∈ ·))
    rw [hp, hq] at h
    omega
  have hez (v : V) : Even ((Z.filter (v ∈ ·)).card) := by
    have h1 := card_delta (X.filter (v ∈ ·)) (C.filter (v ∈ ·))
    rw [hpc] at h1
    rw [← filter_delta] at h1
    change (W.filter (v ∈ ·)).card + _ = _ at h1
    have h2 := card_sdiff_add_card_eq_card (filter_subset_filter (v ∈ ·) hw)
    rw [← filter_difference] at h2
    change (Z.filter (v ∈ ·)).card + _ = _ at h2
    have h3 : (G.edgeFinset.filter (v ∈ ·)).card = 3 := by
      rw [← incidenceFinset_eq_filter, card_incidenceFinset_eq_degree, hcub]
    have h4 := Nat.even_iff.mp (evens A B hpa hpb v)
    rw [Nat.even_iff]
    change (X.filter (v ∈ ·)).card % 2 = 0 at h4
    omega
  obtain ⟨Dx, hDx, hlx⟩ := even_set_cover X hx (evens A B hpa hpb)
  obtain ⟨Dy, hDy, hly⟩ := even_set_cover Y hy (evens A C hpa hpc)
  obtain ⟨Dz, hDz, hlz⟩ := even_set_cover Z hz hez
  refine ⟨Dx + Dy + Dz + R, ?_, (totalLength_le_seven_fifths_iff G _).mpr ?_⟩
  · intro e he
    rcases delta_cover A B C e with hxmem | hymem | hzmem | hRmem
    · obtain ⟨c, hmem, hec⟩ := hDx e hxmem
      exact ⟨c, by simp [hmem], hec⟩
    · obtain ⟨c, hmem, hec⟩ := hDy e hymem
      exact ⟨c, by simp [hmem], hec⟩
    · obtain ⟨c, hmem, hec⟩ := hDz e (mem_sdiff.mpr ⟨he, hzmem⟩)
      exact ⟨c, by simp [hmem], hec⟩
    · obtain ⟨c, hmem, hec⟩ := hR e hRmem
      exact ⟨c, by simp [hmem], hec⟩
  · have h1 : #W + 2 * #(X ∩ C) = #X + #C := card_delta X C
    have h2 : #Y + 2 * #(A ∩ C) = #A + #C := card_delta A C
    have h3 : #Z + #W = #G.edgeFinset := card_sdiff_add_card_eq_card hw
    have h4 := card_delta_inter A B C
    change #(X ∩ C) + _ = _ at h4
    have h5 := sum_filter_mem A ha
    have h6 := G.sum_degrees_eq_twice_card_edges
    simp only [hpa, hcub, sum_const, card_univ, smul_eq_mul, mul_one] at h5 h6
    simp only [totalLength_add]
    omega

end OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1_H3_R1_H2

open OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1_H3_R1_H2 in
theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1_H3_R1.H2 := by
  intro V _ _ G _ hcub ⟨A, B, C, R, hA, hB, hC, hpa, hpb, hpc, hR, hl⟩
  exact cover_of_matching_repair G (OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1.even_set_cover G)
    (OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1.sum_filter_mem G) hcub A B C hA hB hC hpa hpb hpc R hR hl
