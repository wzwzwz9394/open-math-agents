import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
A balanced table of ten Petersen covers gives a short pullback for any Petersen
coloring. An even-subgraph double cover also suffices when deleting one member
leaves at most seven fifths of the edge count.
-/

open Finset SimpleGraph Arxiv.«2607.06396»
open OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1_H3_R1

namespace OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1_H3_R1_H1

private def petersenStar : Fin 10 → Finset (Fin 15) :=
  ![{0, 1, 2}, {3, 4, 5}, {6, 7, 8}, {9, 10, 11}, {6, 9, 12}, {3, 10, 13}, {4, 7, 14}, {0, 11, 14}, {1, 8, 13}, {2, 5, 12}]

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem combine_even_sets
    (even_set_cover : ∀ S : Finset (Sym2 V), S ⊆ G.edgeFinset →
      (∀ v, Even (S.filter (v ∈ ·)).card) →
      ∃ D : Multiset (Cycle G), (∀ e ∈ S, ∃ c ∈ D, e ∈ c.edges) ∧ totalLength D ≤ #S)
    {ι : Type} [DecidableEq ι] (indices : Finset ι) (S : ι → Finset (Sym2 V))
    (hsub : ∀ i, S i ⊆ G.edgeFinset) (heven : ∀ i v, Even ((S i).filter (v ∈ ·)).card) :
    ∃ C : Multiset (Cycle G),
      (∀ e, (∃ i ∈ indices, e ∈ S i) → ∃ c ∈ C, e ∈ c.edges) ∧
      totalLength C ≤ ∑ i ∈ indices, #(S i) := by
  induction indices using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, by simp⟩
    rintro e ⟨i, hi, _⟩
    exact (Finset.notMem_empty i hi).elim
  | @insert i indices hi ih =>
    obtain ⟨C, hC, hlC⟩ := ih
    obtain ⟨D, hD, hlD⟩ := even_set_cover (S i) (hsub i) (heven i)
    refine ⟨C + D, ?_, ?_⟩
    · rintro e ⟨j, hj, he⟩
      rcases mem_insert.mp hj with rfl | hj
      · obtain ⟨c, hc, hce⟩ := hD e he
        exact ⟨c, Multiset.mem_add.mpr (Or.inr hc), hce⟩
      · obtain ⟨c, hc, hce⟩ := hC e ⟨j, hj, he⟩
        exact ⟨c, Multiset.mem_add.mpr (Or.inl hc), hce⟩
    · rw [totalLength_add, sum_insert hi]
      omega

private theorem cover_even_family
    (even_set_cover : ∀ S : Finset (Sym2 V), S ⊆ G.edgeFinset →
      (∀ v, Even (S.filter (v ∈ ·)).card) →
      ∃ D : Multiset (Cycle G), (∀ e ∈ S, ∃ c ∈ D, e ∈ c.edges) ∧ totalLength D ≤ #S)
    {n : ℕ} (S : Fin n → Finset (Sym2 V)) (hsub : ∀ i, S i ⊆ G.edgeFinset)
    (heven : ∀ i v, Even ((S i).filter (v ∈ ·)).card)
    (hcover : ∀ e ∈ G.edgeFinset, ∃ i, e ∈ S i)
    (hlen : 5 * (∑ i, #(S i)) ≤ 7 * #G.edgeFinset) :
    ∃ C : Multiset (Cycle G), IsCycleCover G C ∧
      (totalLength C : ℚ) ≤ 7 / 5 * #G.edgeFinset := by
  obtain ⟨C, hC, hlC⟩ := combine_even_sets G even_set_cover univ S hsub heven
  refine ⟨C, ?_, (totalLength_le_seven_fifths_iff G C).mpr (by omega)⟩
  intro e he
  obtain ⟨i, hi⟩ := hcover e he
  exact hC e ⟨i, mem_univ i, hi⟩

private lemma card_eq_indicator {α : Type*} [DecidableEq α] {X E : Finset α}
    (h : X ⊆ E) : #X = ∑ x ∈ E, if x ∈ X then 1 else 0 := by
  rw [← Finset.card_filter]
  congr 1
  ext x
  exact ⟨fun hx => mem_filter.mpr ⟨h hx, hx⟩, fun hx => (mem_filter.mp hx).2⟩

theorem long_double_cover
    (even_set_cover : ∀ S : Finset (Sym2 V), S ⊆ G.edgeFinset →
      (∀ v, Even (S.filter (v ∈ ·)).card) →
      ∃ D : Multiset (Cycle G), (∀ e ∈ S, ∃ c ∈ D, e ∈ c.edges) ∧ totalLength D ≤ #S)
    {n : ℕ} (D : Fin (n + 1) → Finset (Sym2 V)) (hsub : ∀ i, D i ⊆ G.edgeFinset)
    (heven : ∀ i v, Even ((D i).filter (v ∈ ·)).card)
    (hdbl : ∀ e ∈ G.edgeFinset, #(univ.filter (fun i => e ∈ D i)) = 2)
    (hlong : 3 * #G.edgeFinset ≤ 5 * #(D 0)) :
    ∃ C : Multiset (Cycle G), IsCycleCover G C ∧
      (totalLength C : ℚ) ≤ 7 / 5 * #G.edgeFinset := by
  have htotal : (∑ i, #(D i)) = 2 * #G.edgeFinset := by
    simp_rw [card_eq_indicator (hsub _)]
    rw [sum_comm]
    simp_rw [← card_filter]
    rw [sum_congr rfl hdbl, sum_const, smul_eq_mul, mul_comm]
  refine cover_even_family G even_set_cover (fun i => D i.succ)
    (fun i => hsub i.succ) (fun i => heven i.succ) ?_ ?_
  · intro e he
    by_contra! hn
    have honly : (univ.filter (fun i => e ∈ D i)) ⊆ {0} := by
      intro i hi
      cases i using Fin.cases with
      | zero => exact mem_singleton_self _
      | succ j => exact (hn j (mem_filter.mp hi).2).elim
    have hcard := card_le_card honly
    rw [hdbl e he, card_singleton] at hcard
    omega
  · rw [Fin.sum_univ_succ] at htotal
    omega

/-- Ten covers of length twenty-one, with each Petersen edge used fourteen times in all. -/
private def petCover : Fin 10 → Fin 4 → Finset (Fin 15) :=
  ![
    ![{1, 2, 4, 5, 7, 8}, {3, 5, 9, 10, 12}, {0, 1, 10, 11, 13}, {6, 7, 9, 11, 14}],
    ![{3, 4, 6, 7, 9, 10}, {1, 2, 6, 8, 12}, {0, 1, 10, 11, 13}, {0, 2, 4, 5, 14}],
    ![{0, 1, 6, 8, 9, 11}, {3, 5, 9, 10, 12}, {3, 4, 7, 8, 13}, {0, 2, 4, 5, 14}],
    ![{0, 2, 3, 5, 10, 11}, {1, 2, 6, 8, 12}, {3, 4, 7, 8, 13}, {6, 7, 9, 11, 14}],
    ![{1, 2, 6, 8, 12}, {3, 5, 9, 10, 12}, {0, 2, 4, 5, 14}, {7, 8, 10, 11, 13, 14}],
    ![{1, 2, 6, 8, 12}, {3, 5, 9, 10, 12}, {6, 7, 9, 11, 14}, {0, 1, 3, 4, 13, 14}],
    ![{1, 2, 6, 8, 12}, {3, 4, 7, 8, 13}, {0, 1, 10, 11, 13}, {4, 5, 9, 11, 12, 14}],
    ![{3, 5, 9, 10, 12}, {3, 4, 7, 8, 13}, {0, 1, 10, 11, 13}, {0, 2, 6, 7, 12, 14}],
    ![{3, 4, 7, 8, 13}, {1, 2, 9, 10, 12, 13}, {0, 2, 4, 5, 14}, {6, 7, 9, 11, 14}],
    ![{0, 1, 10, 11, 13}, {3, 5, 6, 8, 12, 13}, {0, 2, 4, 5, 14}, {6, 7, 9, 11, 14}]
  ]

private theorem petersenStar_card (u : Fin 10) : #(petersenStar u) = 3 := by
  fin_cases u <;> decide +kernel

private theorem petCover_even (k : Fin 10) :
    ∀ (j : Fin 4) (u : Fin 10), ((petersenStar u).filter (fun i => i ∈ petCover k j)).card % 2 = 0 := by
  fin_cases k <;> decide +kernel

private theorem petCover_covers (k : Fin 10) : ∀ i : Fin 15, ∃ j : Fin 4, i ∈ petCover k j := by
  fin_cases k <;> decide +kernel

private theorem petCover_multiplicity (i : Fin 15) :
    (∑ k : Fin 10, ∑ j : Fin 4, if i ∈ petCover k j then 1 else 0) = 14 := by
  fin_cases i <;> decide +kernel

private theorem pullback_even (hcub : ∀ v, G.degree v = 3) (φ : Sym2 V → Fin 15)
    (hφ : ∀ v, ∃ u : Fin 10, (G.incidenceFinset v).image φ = petersenStar u)
    (A : Finset (Fin 15))
    (hA : ∀ u : Fin 10, ((petersenStar u).filter (fun i => i ∈ A)).card % 2 = 0) (v : V) :
    Even (((G.edgeFinset.filter (fun e => φ e ∈ A)).filter (v ∈ ·)).card) := by
  obtain ⟨u, hu⟩ := hφ v
  have hinj : Set.InjOn φ (G.incidenceFinset v : Set (Sym2 V)) := by
    apply Finset.injOn_of_card_image_eq
    rw [hu, petersenStar_card, card_incidenceFinset_eq_degree, hcub]
  have hfilt : (G.edgeFinset.filter (fun e => φ e ∈ A)).filter (v ∈ ·) =
      (G.incidenceFinset v).filter (fun e => φ e ∈ A) := by
    ext e
    simp only [incidenceFinset_eq_filter, mem_filter]
    tauto
  have himage : ((G.incidenceFinset v).filter (fun e => φ e ∈ A)).image φ =
      (petersenStar u).filter (fun i => i ∈ A) := by
    rw [← hu]
    ext i
    simp only [mem_image, mem_filter]
    constructor
    · rintro ⟨e, ⟨he, hA⟩, rfl⟩
      exact ⟨⟨e, he, rfl⟩, hA⟩
    · rintro ⟨⟨e, he, rfl⟩, hA⟩
      exact ⟨e, ⟨he, hA⟩, rfl⟩
  have hcard := card_image_of_injOn (hinj.mono (show
    ↑((G.incidenceFinset v).filter (fun e => φ e ∈ A)) ⊆
      (G.incidenceFinset v : Set (Sym2 V)) from filter_subset _ _))
  rw [hfilt, ← hcard, himage, Nat.even_iff]
  exact hA u

theorem petersen_cover
    (even_set_cover : ∀ S : Finset (Sym2 V), S ⊆ G.edgeFinset →
      (∀ v, Even (S.filter (v ∈ ·)).card) →
      ∃ D : Multiset (Cycle G), (∀ e ∈ S, ∃ c ∈ D, e ∈ c.edges) ∧ totalLength D ≤ #S)
    (hcub : ∀ v, G.degree v = 3)
    (h : ∃ φ : Sym2 V → Fin 15, ∀ v, ∃ u : Fin 10,
      (G.incidenceFinset v).image φ = petersenStar u) :
    ∃ C : Multiset (Cycle G), IsCycleCover G C ∧
      (totalLength C : ℚ) ≤ 7 / 5 * #G.edgeFinset := by
  obtain ⟨φ, hφ⟩ := h
  let S (k : Fin 10) (j : Fin 4) := G.edgeFinset.filter (fun e => φ e ∈ petCover k j)
  have hsum : ∑ k : Fin 10, ∑ j : Fin 4, #(S k j) = 14 * #G.edgeFinset := by
    have hswap (k : Fin 10) : ∑ j : Fin 4, #(S k j) =
        ∑ e ∈ G.edgeFinset, ∑ j : Fin 4, if φ e ∈ petCover k j then 1 else 0 := by
      simp only [S, card_filter]
      exact Finset.sum_comm
    simp_rw [hswap]
    rw [Finset.sum_comm]
    simp_rw [petCover_multiplicity]
    rw [sum_const, smul_eq_mul, mul_comm]
  obtain ⟨k, _, hk⟩ := exists_min_image (univ : Finset (Fin 10))
    (fun k => ∑ j : Fin 4, #(S k j)) univ_nonempty
  have hmin : 10 * (∑ j : Fin 4, #(S k j)) ≤ 14 * #G.edgeFinset := by
    rw [← hsum]
    calc
      10 * (∑ j : Fin 4, #(S k j)) = ∑ _i : Fin 10, ∑ j : Fin 4, #(S k j) := by
        rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ i : Fin 10, ∑ j : Fin 4, #(S i j) := sum_le_sum hk
  apply cover_even_family G even_set_cover (S k) (fun _ => filter_subset _ _)
  · intro j v
    exact pullback_even G hcub φ hφ (petCover k j) (petCover_even k j) v
  · intro e he
    obtain ⟨j, hj⟩ := petCover_covers k (φ e)
    exact ⟨j, mem_filter.mpr ⟨he, hj⟩⟩
  · omega

end OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1_H3_R1_H1

open OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1_H3_R1_H1 in
theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1_H3_R1.H1 := by
  intro V _ _ G _ hcub h
  rcases h with hp | ⟨n, D, hD, hev, hmult, hlen⟩
  · exact petersen_cover G (OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1.even_set_cover G) hcub hp
  · exact long_double_cover G (OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1.even_set_cover G) D hD hev hmult hlen
