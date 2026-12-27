import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1
import Mathlib

-- Step Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2.R1.H1.R2.H4.R1.H4.R1.H2.R1.H1: hypothesis H1 of reduction Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2.R1.H1.R2.H4.R1.H4.R1.H2.R1
-- Credit: @benfavre

open Finset SimpleGraph Arxiv.«2607.06396»
open scoped Classical

namespace OMA_Arxiv_2607_06396_H1_Helper

private lemma even_list_decomp {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ L : List (Finset (Sym2 V)),
      (∀ S ∈ L, S ⊆ G.edgeFinset) →
      (∀ S ∈ L, ∀ v, Even (S.filter (v ∈ ·)).card) →
      ∃ C : Multiset (Cycle G),
        (∀ S ∈ L, ∀ e ∈ S, ∃ c ∈ C, e ∈ c.edges) ∧
        totalLength C ≤ (L.map Finset.card).sum
  | [], _, _ => ⟨0, by simp, by simp⟩
  | S :: L, hsub, hev => by
    obtain ⟨C₁, hC₁cov, hC₁len⟩ :=
      OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1.even_set_cover G S
        (hsub S List.mem_cons_self) (hev S List.mem_cons_self)
    obtain ⟨C₂, hC₂cov, hC₂len⟩ :=
      even_list_decomp G L
        (fun T hT => hsub T (List.mem_cons_of_mem S hT))
        (fun T hT => hev T (List.mem_cons_of_mem S hT))
    refine ⟨C₁ + C₂, ?_, ?_⟩
    · intro T hT e he
      rcases List.mem_cons.mp hT with rfl | hT'
      · obtain ⟨c, hc, hec⟩ := hC₁cov e he
        exact ⟨c, Multiset.mem_add.mpr (Or.inl hc), hec⟩
      · obtain ⟨c, hc, hec⟩ := hC₂cov T hT' e he
        exact ⟨c, Multiset.mem_add.mpr (Or.inr hc), hec⟩
    · rw [totalLength_add, List.map_cons, List.sum_cons]
      exact Nat.add_le_add hC₁len hC₂len

private lemma cover_of_even_list {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : List (Finset (Sym2 V)))
    (hsub : ∀ S ∈ L, S ⊆ G.edgeFinset)
    (hev : ∀ S ∈ L, ∀ v, Even (S.filter (v ∈ ·)).card)
    (hcov : ∀ e ∈ G.edgeFinset, ∃ S ∈ L, e ∈ S)
    (hcard : 5 * (L.map Finset.card).sum ≤ 7 * G.edgeFinset.card) :
    ∃ C : Multiset (Cycle G), IsCycleCover G C ∧
      (totalLength C : ℚ) ≤ 7 / 5 * #G.edgeFinset := by
  obtain ⟨C, hCcov, hClen⟩ := even_list_decomp G L hsub hev
  refine ⟨C, ?_, (totalLength_le_seven_fifths_iff G C).mpr (by omega)⟩
  intro e he
  obtain ⟨S, hSL, heS⟩ := hcov e he
  exact hCcov S hSL e heS

private lemma even_symmDiff {α : Type*} [DecidableEq α] (A B : Finset α)
    (hA : Even A.card) (hB : Even B.card) :
    Even (symmDiff A B).card := by
  have hsd : symmDiff A B = (A \ B) ∪ (B \ A) := Finset.symmDiff_def A B
  have hdisj : Disjoint (A \ B) (B \ A) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
  have h1 : (A \ B).card + (A ∩ B).card = A.card := Finset.card_sdiff_add_card_inter A B
  have h2 : (B \ A).card + (B ∩ A).card = B.card := Finset.card_sdiff_add_card_inter B A
  have h3 : (symmDiff A B).card = (A \ B).card + (B \ A).card := by
    rw [hsd, Finset.card_union_of_disjoint hdisj]
  have h4 : (B ∩ A).card = (A ∩ B).card := by rw [Finset.inter_comm]
  rcases hA with ⟨a, ha⟩
  rcases hB with ⟨b, hb⟩
  refine ⟨a + b - (A ∩ B).card, ?_⟩
  omega

private lemma card_filter_odd_mod_two {α : Type*} (A : Finset α) (f : α → ℕ) :
    (A.filter (fun x => Odd (f x))).card % 2 = (∑ x ∈ A, f x) % 2 := by
  induction A using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.filter_insert, Finset.sum_insert ha]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp [ha])]
      rcases h with ⟨k, hk⟩
      omega
    · rw [Nat.not_odd_iff_even] at h
      rcases h with ⟨k, hk⟩
      omega

private lemma edgeFinset_filter_eq_incidenceFinset {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.edgeFinset.filter (v ∈ ·) = G.incidenceFinset v := by
  ext e
  simp [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet, and_comm]

private lemma card_edgeFinset_filter_eq_degree {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.edgeFinset.filter (v ∈ ·)).card = G.degree v := by
  rw [edgeFinset_filter_eq_incidenceFinset, SimpleGraph.card_incidenceFinset_eq_degree]

private def petEdges : Finset (Sym2 (Fin 10)) :=
  {s(0,1), s(1,2), s(2,3), s(3,4), s(0,4), s(0,5), s(1,6), s(2,7), s(3,8), s(4,9),
   s(5,7), s(7,9), s(6,9), s(6,8), s(5,8)}

private def petCovers : List (List (List (Sym2 (Fin 10)))) := [
  [[s(0,1), s(0,5), s(1,2), s(2,7), s(5,7)],
   [s(0,4), s(0,5), s(3,4), s(3,8), s(5,8)],
   [s(0,1), s(0,4), s(1,6), s(4,9), s(6,9)],
   [s(2,3), s(2,7), s(3,8), s(6,8), s(6,9), s(7,9)]],
  [[s(0,1), s(0,4), s(1,6), s(4,9), s(6,9)],
   [s(1,2), s(1,6), s(2,3), s(3,8), s(6,8)],
   [s(0,1), s(0,5), s(1,2), s(2,7), s(5,7)],
   [s(3,4), s(3,8), s(4,9), s(5,7), s(5,8), s(7,9)]],
  [[s(0,1), s(0,5), s(1,2), s(2,7), s(5,7)],
   [s(2,3), s(2,7), s(3,4), s(4,9), s(7,9)],
   [s(1,2), s(1,6), s(2,3), s(3,8), s(6,8)],
   [s(0,4), s(0,5), s(4,9), s(5,8), s(6,8), s(6,9)]],
  [[s(1,2), s(1,6), s(2,3), s(3,8), s(6,8)],
   [s(0,4), s(0,5), s(3,4), s(3,8), s(5,8)],
   [s(2,3), s(2,7), s(3,4), s(4,9), s(7,9)],
   [s(0,1), s(0,5), s(1,6), s(5,7), s(6,9), s(7,9)]],
  [[s(0,1), s(0,4), s(1,6), s(4,9), s(6,9)],
   [s(2,3), s(2,7), s(3,4), s(4,9), s(7,9)],
   [s(0,4), s(0,5), s(3,4), s(3,8), s(5,8)],
   [s(1,2), s(1,6), s(2,7), s(5,7), s(5,8), s(6,8)]],
  [[s(0,1), s(0,5), s(1,2), s(2,7), s(5,7)],
   [s(5,7), s(5,8), s(6,8), s(6,9), s(7,9)],
   [s(0,4), s(0,5), s(3,4), s(3,8), s(5,8)],
   [s(1,2), s(1,6), s(2,3), s(3,4), s(4,9), s(6,9)]],
  [[s(0,1), s(0,4), s(1,6), s(4,9), s(6,9)],
   [s(5,7), s(5,8), s(6,8), s(6,9), s(7,9)],
   [s(1,2), s(1,6), s(2,3), s(3,8), s(6,8)],
   [s(0,4), s(0,5), s(2,3), s(2,7), s(3,4), s(5,7)]],
  [[s(0,1), s(0,5), s(1,2), s(2,7), s(5,7)],
   [s(5,7), s(5,8), s(6,8), s(6,9), s(7,9)],
   [s(2,3), s(2,7), s(3,4), s(4,9), s(7,9)],
   [s(0,1), s(0,4), s(1,6), s(3,4), s(3,8), s(6,8)]],
  [[s(1,2), s(1,6), s(2,3), s(3,8), s(6,8)],
   [s(5,7), s(5,8), s(6,8), s(6,9), s(7,9)],
   [s(0,4), s(0,5), s(3,4), s(3,8), s(5,8)],
   [s(0,1), s(0,4), s(1,2), s(2,7), s(4,9), s(7,9)]],
  [[s(0,1), s(0,4), s(1,6), s(4,9), s(6,9)],
   [s(5,7), s(5,8), s(6,8), s(6,9), s(7,9)],
   [s(2,3), s(2,7), s(3,4), s(4,9), s(7,9)],
   [s(0,1), s(0,5), s(1,2), s(2,3), s(3,8), s(5,8)]]
]

private lemma petEdges_deg (w : Fin 10) : (petEdges.filter (w ∈ ·)).card = 3 := by
  revert w
  decide +kernel

private lemma petCovers_len : petCovers.length = 10 := by
  decide

private lemma petCovers_even :
    ∀ F ∈ petCovers, ∀ C ∈ F, ∀ w : Fin 10,
      ((petEdges.filter (w ∈ ·)).filter (· ∈ C)).card % 2 = 0 := by
  decide +kernel

private lemma petCovers_cov :
    ∀ F ∈ petCovers, ∀ e ∈ petEdges, ∃ C ∈ F, e ∈ C := by
  decide +kernel

private lemma petCovers_hits :
    ∀ e ∈ petEdges,
      (petCovers.map (fun F => (F.map (fun C => if e ∈ C then 1 else 0)).sum)).sum = 14 := by
  decide +kernel

private lemma exists_mul_le_of_sum_le {α : Type*} (L : List α) (f : α → ℕ) (T : ℕ)
    (hne : L ≠ []) (hsum : (L.map f).sum ≤ T) :
    ∃ x ∈ L, L.length * f x ≤ T := by
  by_contra hall
  push Not at hall
  have hfactor : ∀ (k : ℕ) (M : List α), (M.map (fun x => k * f x)).sum = k * (M.map f).sum := by
    intro k M
    induction M with
    | nil => simp
    | cons a t ih => simp [ih, Nat.mul_add]
  have h1 : ∀ x ∈ L, T + 1 ≤ L.length * f x := fun x hx => hall x hx
  have h2 : L.length * (T + 1) ≤ (L.map (fun x => L.length * f x)).sum := by
    have hgen : ∀ (M : List α), (∀ x ∈ M, T + 1 ≤ L.length * f x) →
        M.length * (T + 1) ≤ (M.map (fun x => L.length * f x)).sum := by
      intro M hM
      induction M with
      | nil => simp
      | cons a t ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have ha := hM a List.mem_cons_self
        have iht := ih (fun x hx => hM x (List.mem_cons_of_mem a hx))
        have hlen : (t.length + 1) * (T + 1) = t.length * (T + 1) + (T + 1) := by ring
        omega
    exact hgen L h1
  rw [hfactor L.length L] at h2
  have hle : L.length * (L.map f).sum ≤ L.length * T := Nat.mul_le_mul_left L.length hsum
  have hpos : 0 < L.length := List.length_pos_of_ne_nil hne
  have hlt : L.length * T < L.length * (T + 1) :=
    Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self T) hpos
  omega

private lemma list_sum_card_filter_mem {α β : Type*} [DecidableEq β]
    (E : Finset α) (φ : α → β) (L : List (List β)) :
    (L.map (fun C => (E.filter (fun e => φ e ∈ C)).card)).sum =
      ∑ e ∈ E, (L.map (fun C => if φ e ∈ C then 1 else 0)).sum := by
  induction L with
  | nil => simp
  | cons C t ih =>
    simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]
    congr 1
    rw [Finset.card_filter]

private lemma list_list_sum_card_filter_mem {α β : Type*} [DecidableEq β]
    (E : Finset α) (φ : α → β) (LL : List (List (List β))) :
    (LL.map (fun F => (F.map (fun C => (E.filter (fun e => φ e ∈ C)).card)).sum)).sum =
      ∑ e ∈ E, (LL.map (fun F => (F.map (fun C => if φ e ∈ C then 1 else 0)).sum)).sum := by
  induction LL with
  | nil => simp
  | cons F t ih =>
    simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]
    congr 1
    exact list_sum_card_filter_mem E φ F

private lemma case1_petersen {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 2 ∨ G.degree v = 3)
    (φ : Sym2 V → Sym2 (Fin 10))
    (hφE : ∀ e ∈ G.edgeFinset, φ e ∈ petEdges)
    (hφ2 : ∀ v, G.degree v = 2 →
      ∀ e₁ ∈ G.incidenceFinset v, ∀ e₂ ∈ G.incidenceFinset v, φ e₁ = φ e₂)
    (hφ3 : ∀ v, G.degree v = 3 →
      ∃ w : Fin 10, (G.incidenceFinset v).image φ = petEdges.filter (w ∈ ·)) :
    ∃ C : Multiset (Cycle G), IsCycleCover G C ∧
      (totalLength C : ℚ) ≤ 7 / 5 * #G.edgeFinset := by
  let E := G.edgeFinset
  have hsum : (petCovers.map (fun F =>
      (F.map (fun C => (E.filter (fun e => φ e ∈ C)).card)).sum)).sum = 14 * E.card := by
    rw [list_list_sum_card_filter_mem E φ petCovers]
    have hpt : ∀ e ∈ E,
        (petCovers.map (fun F => (F.map (fun C => if φ e ∈ C then 1 else 0)).sum)).sum = 14 :=
      fun e he => petCovers_hits (φ e) (hφE e he)
    rw [Finset.sum_congr rfl hpt]
    simp [mul_comm]
  have hne : petCovers ≠ [] := by decide
  obtain ⟨F, hFmem, hFbound⟩ := exists_mul_le_of_sum_le petCovers
    (fun F => (F.map (fun C => (E.filter (fun e => φ e ∈ C)).card)).sum)
    (14 * E.card) hne hsum.le
  rw [petCovers_len] at hFbound
  apply cover_of_even_list G (F.map (fun C => E.filter (fun e => φ e ∈ C)))
  · intro S hS
    rcases List.mem_map.mp hS with ⟨C, _, rfl⟩
    exact Finset.filter_subset _ E
  · intro S hS v
    rcases List.mem_map.mp hS with ⟨C, hCF, rfl⟩
    have hfilt : (E.filter (fun e => φ e ∈ C)).filter (v ∈ ·) =
        (G.incidenceFinset v).filter (fun e => φ e ∈ C) := by
      rw [← edgeFinset_filter_eq_incidenceFinset G v, Finset.filter_comm]
    rw [hfilt]
    rcases hdeg v with hd2 | hd3
    · by_cases hne_f : ((G.incidenceFinset v).filter (fun e => φ e ∈ C)).Nonempty
      · obtain ⟨e₀, he₀⟩ := hne_f
        have he₀_inc : e₀ ∈ G.incidenceFinset v := (Finset.mem_filter.mp he₀).1
        have he₀_C : φ e₀ ∈ C := (Finset.mem_filter.mp he₀).2
        have hall : (G.incidenceFinset v).filter (fun e => φ e ∈ C) = G.incidenceFinset v := by
          ext e
          simp only [Finset.mem_filter, and_iff_left_iff_imp]
          intro he_inc
          rw [hφ2 v hd2 e he_inc e₀ he₀_inc]
          exact he₀_C
        rw [hall, SimpleGraph.card_incidenceFinset_eq_degree, hd2]
        exact ⟨1, rfl⟩
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne_f, Finset.card_empty]
        exact ⟨0, rfl⟩
    · obtain ⟨w, hw⟩ := hφ3 v hd3
      have hcard_eq : ((G.incidenceFinset v).image φ).card = (G.incidenceFinset v).card := by
        rw [hw, petEdges_deg w, SimpleGraph.card_incidenceFinset_eq_degree, hd3]
      have hinj : Set.InjOn φ (G.incidenceFinset v) :=
        Finset.injOn_of_card_image_eq hcard_eq
      have himg_filt : ((G.incidenceFinset v).filter (fun e => φ e ∈ C)).image φ =
          (petEdges.filter (w ∈ ·)).filter (· ∈ C) := by
        rw [← hw]
        ext y
        simp only [Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨e, ⟨he, hφe⟩, rfl⟩
          exact ⟨⟨e, he, rfl⟩, hφe⟩
        · rintro ⟨⟨e, he, rfl⟩, hφe⟩
          exact ⟨e, ⟨he, hφe⟩, rfl⟩
      have hcard_filt : ((G.incidenceFinset v).filter (fun e => φ e ∈ C)).card =
          ((petEdges.filter (w ∈ ·)).filter (· ∈ C)).card := by
        rw [← himg_filt]
        exact (Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))).symm
      rw [hcard_filt, Nat.even_iff]
      exact petCovers_even F hFmem C hCF w
  · intro e he
    obtain ⟨C, hCF, heC⟩ := petCovers_cov F hFmem (φ e) (hφE e he)
    exact ⟨E.filter (fun e' => φ e' ∈ C), List.mem_map.mpr ⟨C, hCF, rfl⟩,
      Finset.mem_filter.mpr ⟨he, heC⟩⟩
  · rw [List.map_map]
    change 5 * (F.map (fun C => (E.filter (fun e => φ e ∈ C)).card)).sum ≤ 7 * E.card
    omega

private lemma case2_four_tjoins {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Fin 4 → Finset (Sym2 V))
    (hMsub : ∀ i, M i ⊆ G.edgeFinset)
    (hMpar : ∀ i v, Even ((M i).filter (v ∈ ·)).card ↔ Even (G.degree v))
    (hMhit : ∀ e ∈ G.edgeFinset, ∃ i, e ∈ M i)
    (hMmiss : ∀ e ∈ G.edgeFinset, ∃ i, e ∉ M i)
    (hMcard : 5 * (∑ i, (M i).card) ≤ 7 * G.edgeFinset.card) :
    ∃ C : Multiset (Cycle G), IsCycleCover G C ∧
      (totalLength C : ℚ) ≤ 7 / 5 * #G.edgeFinset := by
  let E := G.edgeFinset
  let S : Fin 4 → Finset (Sym2 V) := fun i =>
    E.filter (fun e => Odd (1 + ∑ j ∈ Finset.univ.erase i, if e ∈ M j then 1 else 0))
  have hSsub : ∀ i, S i ⊆ E := fun i => Finset.filter_subset _ E
  have hSeven : ∀ i v, Even ((S i).filter (v ∈ ·)).card := by
    intro i v
    have hfilt : (S i).filter (v ∈ ·) =
        (E.filter (v ∈ ·)).filter (fun e =>
          Odd (1 + ∑ j ∈ Finset.univ.erase i, if e ∈ M j then 1 else 0)) := by
      dsimp only [S]
      rw [Finset.filter_comm]
    rw [hfilt, Nat.even_iff, card_filter_odd_mod_two]
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.sum_comm]
    have hterm : ∀ j : Fin 4,
        (∑ e ∈ E.filter (v ∈ ·), if e ∈ M j then 1 else 0) = ((M j).filter (v ∈ ·)).card := by
      intro j
      rw [← Finset.card_filter]
      congr 1
      ext e
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨_, hv⟩, heM⟩; exact ⟨heM, hv⟩
      · rintro ⟨heM, hv⟩; exact ⟨⟨hMsub j heM, hv⟩, heM⟩
    simp_rw [hterm]
    have hmod_eq : ∀ j : Fin 4, ((M j).filter (v ∈ ·)).card % 2 = G.degree v % 2 := by
      intro j
      have hp := hMpar j v
      rw [Nat.even_iff, Nat.even_iff] at hp
      omega
    have hsum_mod : (∑ j ∈ Finset.univ.erase i, ((M j).filter (v ∈ ·)).card) % 2 =
        (∑ _j ∈ Finset.univ.erase i, (G.degree v % 2)) % 2 := by
      rw [Finset.sum_nat_mod, Finset.sum_nat_mod]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hmod_eq j, Nat.mod_mod]
    have herase_card : (Finset.univ.erase i).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    have hdeg_eq : (E.filter (v ∈ ·)).card = G.degree v := card_edgeFinset_filter_eq_degree G v
    rw [hdeg_eq, Nat.add_mod, hsum_mod, Finset.sum_const, smul_eq_mul, herase_card]
    omega
  have hcount_eq : ∀ e ∈ E,
      (Finset.univ.filter (fun i : Fin 4 => e ∈ S i)).card =
      (Finset.univ.filter (fun i : Fin 4 => e ∈ M i)).card := by
    intro e he
    set k := (Finset.univ.filter (fun i : Fin 4 => e ∈ M i)).card
    have hk_pos : 1 ≤ k := by
      obtain ⟨i, hi⟩ := hMhit e he
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    have hk_le : k ≤ 3 := by
      obtain ⟨i, hi⟩ := hMmiss e he
      have hsub_u : Finset.univ.filter (fun j : Fin 4 => e ∈ M j) ⊆ Finset.univ.erase i := by
        intro j hj
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ j⟩
        rintro rfl
        exact hi (Finset.mem_filter.mp hj).2
      have := Finset.card_le_card hsub_u
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin] at this
      exact this
    have herase_sum : ∀ i : Fin 4,
        (∑ j ∈ Finset.univ.erase i, if e ∈ M j then 1 else 0) + (if e ∈ M i then 1 else 0) = k := by
      intro i
      rw [Finset.sum_erase_add _ _ (Finset.mem_univ i), ← Finset.card_filter]
    have hSmem : ∀ i : Fin 4, e ∈ S i ↔
        Odd (1 + (k - if e ∈ M i then 1 else 0)) := by
      intro i
      have h1 : (∑ j ∈ Finset.univ.erase i, if e ∈ M j then 1 else 0) =
          k - if e ∈ M i then 1 else 0 := by
        have := herase_sum i; omega
      dsimp only [S]
      rw [Finset.mem_filter, h1]
      simp [he]
    have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk_cases with hk1 | hk2 | hk3
    · have hfilt_eq : Finset.univ.filter (fun i : Fin 4 => e ∈ S i) =
          Finset.univ.filter (fun i : Fin 4 => e ∈ M i) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hSmem i, hk1]
        by_cases h : e ∈ M i <;> simp [h]
      rw [hfilt_eq]
    · have hfilt_eq : Finset.univ.filter (fun i : Fin 4 => e ∈ S i) =
          Finset.univ.filter (fun i : Fin 4 => e ∉ M i) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hSmem i, hk2]
        by_cases h : e ∈ M i
        · simp [h]
        · simp [h]; decide
      rw [hfilt_eq]
      have htot : (Finset.univ.filter (fun i : Fin 4 => e ∈ M i)).card +
          (Finset.univ.filter (fun i : Fin 4 => e ∉ M i)).card = 4 := by
        rw [← Finset.card_union_of_disjoint
            (Finset.disjoint_filter_filter_not Finset.univ Finset.univ (fun i : Fin 4 => e ∈ M i)),
          Finset.filter_union_filter_not_eq, Finset.card_fin]
      change (Finset.univ.filter (fun i : Fin 4 => e ∉ M i)).card = k
      omega
    · have hfilt_eq : Finset.univ.filter (fun i : Fin 4 => e ∈ S i) =
          Finset.univ.filter (fun i : Fin 4 => e ∈ M i) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hSmem i, hk3]
        by_cases h : e ∈ M i
        · simp [h]; decide
        · simp [h]; decide
      rw [hfilt_eq]
  have hsum_eq : ∑ i : Fin 4, (S i).card = ∑ i : Fin 4, (M i).card := by
    have hdc : ∀ (F : Fin 4 → Finset (Sym2 V)), (∀ i, F i ⊆ E) →
        ∑ i : Fin 4, (F i).card =
        ∑ e ∈ E, (Finset.univ.filter (fun i : Fin 4 => e ∈ F i)).card := by
      intro F hF
      calc ∑ i : Fin 4, (F i).card
          = ∑ i : Fin 4, ∑ e ∈ E, if e ∈ F i then 1 else 0 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr (hF i)]
        _ = ∑ e ∈ E, ∑ i : Fin 4, if e ∈ F i then 1 else 0 := Finset.sum_comm
        _ = ∑ e ∈ E, (Finset.univ.filter (fun i : Fin 4 => e ∈ F i)).card := by
              refine Finset.sum_congr rfl fun e _ => ?_
              rw [← Finset.card_filter]
    rw [hdc S hSsub, hdc M hMsub]
    exact Finset.sum_congr rfl hcount_eq
  apply cover_of_even_list G ((List.finRange 4).map S)
  · intro A hA
    rcases List.mem_map.mp hA with ⟨i, _, rfl⟩
    exact hSsub i
  · intro A hA v
    rcases List.mem_map.mp hA with ⟨i, _, rfl⟩
    exact hSeven i v
  · intro e he
    have hpos : 0 < (Finset.univ.filter (fun i : Fin 4 => e ∈ S i)).card := by
      rw [hcount_eq e he]
      obtain ⟨i, hi⟩ := hMhit e he
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    exact ⟨S i, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, (Finset.mem_filter.mp hi).2⟩
  · have hlist_sum : (((List.finRange 4).map S).map Finset.card).sum = ∑ i : Fin 4, (S i).card := by
      rw [List.map_map]
      simp [List.finRange, Fin.sum_univ_four]
      ring
    rw [hlist_sum, hsum_eq]
    exact hMcard

private lemma case3_two_even_cycle {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset (Sym2 V)) (c : Cycle G)
    (hS : S ⊆ G.edgeFinset) (hT : T ⊆ G.edgeFinset)
    (hevS : ∀ v, Even (S.filter (v ∈ ·)).card)
    (hevT : ∀ v, Even (T.filter (v ∈ ·)).card)
    (hc_cov : ∀ e ∈ G.edgeFinset, e ∉ S ∪ T → e ∈ c.edges)
    (hc_len : 15 * c.length ≤ G.edgeFinset.card + 20 * (G.edgeFinset \ (S ∪ T)).card) :
    ∃ C : Multiset (Cycle G), IsCycleCover G C ∧
      (totalLength C : ℚ) ≤ 7 / 5 * #G.edgeFinset := by
  let E := G.edgeFinset
  let D := symmDiff S T
  have hDsub : D ⊆ E := by
    intro e he
    rcases Finset.mem_symmDiff.mp he with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact hS h1
    · exact hT h2
  have hevD : ∀ v, Even (D.filter (v ∈ ·)).card := by
    intro v
    have hfilt : D.filter (v ∈ ·) = symmDiff (S.filter (v ∈ ·)) (T.filter (v ∈ ·)) := by
      ext e
      simp only [D, Finset.mem_filter, Finset.mem_symmDiff]
      tauto
    rw [hfilt]
    exact even_symmDiff _ _ (hevS v) (hevT v)
  have hSD : S ∪ D = S ∪ T := by
    ext e
    simp only [D, Finset.mem_union, Finset.mem_symmDiff]
    tauto
  have hTD : T ∪ D = S ∪ T := by
    ext e
    simp only [D, Finset.mem_union, Finset.mem_symmDiff]
    tauto
  have h1 : (S \ T).card + (S ∩ T).card = S.card := Finset.card_sdiff_add_card_inter S T
  have h2 : (T \ S).card + (T ∩ S).card = T.card := Finset.card_sdiff_add_card_inter T S
  have h3 : (T ∩ S).card = (S ∩ T).card := by rw [Finset.inter_comm]
  have h4 : D.card = (S \ T).card + (T \ S).card := by
    have hdisj : Disjoint (S \ T) (T \ S) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
    rw [show D = (S \ T) ∪ (T \ S) from Finset.symmDiff_def S T,
      Finset.card_union_of_disjoint hdisj]
  have h5 : (S ∪ T).card + (S ∩ T).card = S.card + T.card := Finset.card_union_add_card_inter S T
  have hsum3 : (S.card + T.card) + (S.card + D.card) + (T.card + D.card) = 4 * (S ∪ T).card := by
    omega
  have hpick : ∃ A B : Finset (Sym2 V), A ⊆ E ∧ B ⊆ E ∧
      (∀ v, Even (A.filter (v ∈ ·)).card) ∧ (∀ v, Even (B.filter (v ∈ ·)).card) ∧
      S ∪ T ⊆ A ∪ B ∧ 3 * (A.card + B.card) ≤ 4 * (S ∪ T).card := by
    by_cases hST : 3 * (S.card + T.card) ≤ 4 * (S ∪ T).card
    · exact ⟨S, T, hS, hT, hevS, hevT, subset_rfl, hST⟩
    · by_cases hSD_le : 3 * (S.card + D.card) ≤ 4 * (S ∪ T).card
      · exact ⟨S, D, hS, hDsub, hevS, hevD, hSD.symm.subset, hSD_le⟩
      · exact ⟨T, D, hT, hDsub, hevT, hevD, hTD.symm.subset, by omega⟩
  obtain ⟨A, B, hAsub, hBsub, hevA, hevB, hABcov, hABcard⟩ := hpick
  obtain ⟨CA, hCAcov, hCAlen⟩ :=
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1.even_set_cover G A hAsub hevA
  obtain ⟨CB, hCBcov, hCBlen⟩ :=
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1.even_set_cover G B hBsub hevB
  have hST_sub : S ∪ T ⊆ E := Finset.union_subset hS hT
  have hE_split : (E \ (S ∪ T)).card + (S ∪ T).card = E.card :=
    Finset.card_sdiff_add_card_eq_card hST_sub
  refine ⟨CA + CB + {c}, ?_, ?_⟩
  · intro e he
    by_cases heST : e ∈ S ∪ T
    · rcases Finset.mem_union.mp (hABcov heST) with heA | heB
      · obtain ⟨c', hc', hec'⟩ := hCAcov e heA
        exact ⟨c', Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl hc'))), hec'⟩
      · obtain ⟨c', hc', hec'⟩ := hCBcov e heB
        exact ⟨c', Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr hc'))), hec'⟩
    · exact ⟨c, Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self c)), hc_cov e he heST⟩
  · rw [totalLength_le_seven_fifths_iff]
    have htl : totalLength (CA + CB + {c}) = totalLength CA + totalLength CB + c.length := by
      rw [totalLength_add, totalLength_add]
      simp [totalLength]
    rw [htl]
    change 15 * c.length ≤ E.card + 20 * (E \ (S ∪ T)).card at hc_len
    change 5 * (totalLength CA + totalLength CB + c.length) ≤ 7 * E.card
    omega

end OMA_Arxiv_2607_06396_H1_Helper

open OMA_Arxiv_2607_06396_H1_Helper in
theorem OMA.solution :
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1.H1 := by
  unfold OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1.H1
  intro V _ _ G _
  dsimp only
  intro hdisj
  rcases hdisj with h1 | h2 | h3 | h4
  · obtain ⟨hdeg, φ, hφE, hφ2, hφ3⟩ := h1
    exact case1_petersen G hdeg φ hφE hφ2 hφ3
  · obtain ⟨M, hMsub, hMpar, hMhit, hMmiss, hMcard⟩ := h2
    exact case2_four_tjoins G M hMsub hMpar hMhit hMmiss hMcard
  · obtain ⟨S, T, c, hS, hT, hevS, hevT, hc_cov, hc_len⟩ := h3
    exact case3_two_even_cycle G S T c hS hT hevS hevT hc_cov hc_len
  · obtain ⟨S, hSsub, hSev, hScov, hScard⟩ := h4
    apply cover_of_even_list G ((List.finRange 5).map S)
    · intro A hA
      rcases List.mem_map.mp hA with ⟨i, _, rfl⟩
      exact hSsub i
    · intro A hA v
      rcases List.mem_map.mp hA with ⟨i, _, rfl⟩
      exact hSev i v
    · intro e he
      obtain ⟨i, hi⟩ := hScov e he
      exact ⟨S i, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, hi⟩
    · have hlist_sum : (((List.finRange 5).map S).map Finset.card).sum = ∑ i : Fin 5, (S i).card := by
        rw [List.map_map]
        simp [List.finRange, Fin.sum_univ_five]
        ring
      rw [hlist_sum]
      exact hScard
