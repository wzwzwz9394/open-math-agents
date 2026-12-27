import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1

/-! Decompose a cover budget across a patch and several smaller embedded cores. -/

-- Credit: @bigdegenenergy

open Finset SimpleGraph Arxiv.«2607.06396»
open scoped Classical

namespace OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1_H2_R1

/-- Pull back balanced short covers through a Petersen colouring. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v = 2 ∨ G.degree v = 3) →
    (let PE : Finset (Sym2 (Fin 10)) :=
      {s(0,1), s(1,2), s(2,3), s(3,4), s(0,4), s(0,5), s(1,6), s(2,7), s(3,8), s(4,9),
       s(5,7), s(7,9), s(6,9), s(6,8), s(5,8)}
    ∃ φ : Sym2 V → Sym2 (Fin 10),
      (∀ e ∈ G.edgeFinset, φ e ∈ PE) ∧
      (∀ v, G.degree v = 2 →
        ∀ e₁ ∈ G.incidenceFinset v, ∀ e₂ ∈ G.incidenceFinset v, φ e₁ = φ e₂) ∧
      (∀ v, G.degree v = 3 →
        ∃ w : Fin 10, (G.incidenceFinset v).image φ = PE.filter (w ∈ ·))) →
    ∃ C : Multiset (Cycle G), IsCycleCover G C ∧
      (totalLength C : ℚ) ≤ 7 / 5 * G.edgeFinset.card


def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    let E := G.edgeFinset
    let evenAt (S : Finset (Sym2 V)) := ∀ v, Even (S.filter (v ∈ ·)).card
    (∃ M : Fin 4 → Finset (Sym2 V),
      (∀ i, M i ⊆ E) ∧
      (∀ i v, Even ((M i).filter (v ∈ ·)).card ↔ Even (G.degree v)) ∧
      (∀ e ∈ E, ∃ i, e ∈ M i) ∧ (∀ e ∈ E, ∃ i, e ∉ M i) ∧
      5 * (∑ i, (M i).card) ≤ 7 * E.card) ∨
    (∃ (S T : Finset (Sym2 V)) (c : Cycle G),
      S ⊆ E ∧ T ⊆ E ∧ evenAt S ∧ evenAt T ∧
      (∀ e ∈ E, e ∉ S ∪ T → e ∈ c.edges) ∧
      15 * c.length ≤ E.card + 20 * (E \ (S ∪ T)).card) ∨
    (∃ S : Fin 5 → Finset (Sym2 V),
      (∀ i, S i ⊆ E) ∧ (∀ i, evenAt (S i)) ∧
      (∀ e ∈ E, ∃ i, e ∈ S i) ∧ 5 * (∑ i, (S i).card) ≤ 7 * E.card) →
    ∃ C : Multiset (Cycle G), IsCycleCover G C ∧
      (totalLength C : ℚ) ≤ 7 / 5 * E.card

/-- The core after all constructive cases and simultaneous smaller-piece patches. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    let E := G.edgeFinset
    let ev := fun (S : Finset (Sym2 V)) => ∀ v, Even (S.filter (v ∈ ·)).card
    let K := Σ W : Set V, Σ H : SimpleGraph W, H →g G
    let m := fun (a : K) => a.2.1.edgeFinset.card
    let short := fun {n : ℕ} (S : Fin n → Finset (Sym2 V)) =>
      (∀ i, S i ⊆ E) ∧ (∀ e ∈ E, ∃ i, e ∈ S i) ∧ 5 * (∑ i, (S i).card) ≤ 7 * E.card
    G.Connected → G.IsBridgeless → (∀ v, G.degree v = 2 ∨ G.degree v = 3) →
    (¬ ∃ S : Fin 5 → Finset (Sym2 V), short S ∧ ∀ i, ev (S i)) →
    (¬ ∃ M : Fin 4 → Finset (Sym2 V), short M ∧
      (∀ i v, Even ((M i).filter (v ∈ ·)).card ↔ Even (G.degree v)) ∧
      (∀ e ∈ E, ∃ i, e ∉ M i)) →
    (¬ ∃ (S T : Finset (Sym2 V)) (c : Cycle G), S ⊆ E ∧ T ⊆ E ∧ ev S ∧ ev T ∧
      (∀ e ∈ E, e ∉ S ∪ T → e ∈ c.edges) ∧
      15 * c.length ≤ E.card + 20 * (E \ (S ∪ T)).card) →
    (¬ let P : Finset (Sym2 (Fin 10)) :=
      {s(0,1),s(1,2),s(2,3),s(3,4),s(0,4),s(0,5),s(1,6),s(2,7),s(3,8),s(4,9),
       s(5,7),s(7,9),s(6,9),s(6,8),s(5,8)}
      ∃ f : Sym2 V → Sym2 (Fin 10), (∀ e ∈ E, f e ∈ P) ∧
        (∀ v, G.degree v = 2 → ∀ a ∈ G.incidenceFinset v, ∀ b ∈ G.incidenceFinset v, f a = f b) ∧
        (∀ v, G.degree v = 3 → ∃ w : Fin 10, (G.incidenceFinset v).image f = P.filter (w ∈ ·))) →
    (¬ ∃ (L : List K) (P : Multiset (Cycle G)), L ≠ [] ∧
      (∀ a ∈ L, m a < E.card ∧ Function.Injective a.2.2 ∧ a.2.1.Connected ∧
        a.2.1.IsBridgeless ∧ ∀ w, a.2.1.degree w = 2 ∨ a.2.1.degree w = 3) ∧
      (∀ e ∈ E, (¬ ∃ a ∈ L, ∃ d ∈ a.2.1.edgeSet, Sym2.map a.2.2 d = e) →
        ∃ c ∈ P, e ∈ c.edges) ∧ 5 * totalLength P + 7 * (L.map m).sum ≤ 7 * E.card) →
    ∃ C : Multiset (Cycle G), IsCycleCover G C ∧ (totalLength C : ℚ) ≤ 7 / 5 * E.card

section Induction

private theorem liftPieceCover {V W : Type} [Fintype W] {G : SimpleGraph V}
    (H : SimpleGraph W) [DecidableRel H.Adj] (f : H →g G) (hf : Function.Injective f)
    (C : Multiset (Cycle H)) (hC : IsCycleCover H C) :
    ∃ D : Multiset (Cycle G),
      (∀ e, (∃ d ∈ H.edgeSet, Sym2.map f d = e) → ∃ c ∈ D, e ∈ c.edges) ∧
      totalLength D = totalLength C := by
  let liftCycle : Cycle H → Cycle G := fun d =>
    ⟨f d.base, d.walk.map f, d.isCycle.map hf⟩
  refine ⟨C.map liftCycle, ?_, ?_⟩
  · rintro e ⟨d, hd, rfl⟩
    obtain ⟨c, hc, hcd⟩ := hC d (mem_edgeFinset.mpr hd)
    refine ⟨liftCycle c, Multiset.mem_map_of_mem _ hc, ?_⟩
    show Sym2.map f d ∈ (c.walk.map f).edges
    rw [Walk.edges_map]
    exact List.mem_map.mpr ⟨d, hcd, rfl⟩
  · simp only [totalLength, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro d _
    exact Walk.length_map f d.walk

private theorem combinePieces {V : Type} [Fintype V] (G : SimpleGraph V)
    (L : List (Σ W : Set V, Σ H : SimpleGraph W, H →g G))
    (hL : ∀ a ∈ L, Function.Injective a.2.2 ∧
      ∃ C : Multiset (Cycle a.2.1), IsCycleCover a.2.1 C ∧
        5 * totalLength C ≤ 7 * a.2.1.edgeFinset.card) :
    ∃ D : Multiset (Cycle G),
      (∀ a ∈ L, ∀ e, (∃ d ∈ a.2.1.edgeSet, Sym2.map a.2.2 d = e) →
        ∃ c ∈ D, e ∈ c.edges) ∧
      5 * totalLength D ≤ 7 * (L.map fun a => a.2.1.edgeFinset.card).sum := by
  induction L with
  | nil => exact ⟨0, by simp, by simp [totalLength]⟩
  | cons a L ih =>
    obtain ⟨hf, C, hC, hClen⟩ := hL a (by simp)
    obtain ⟨A, hA, hAlen⟩ := liftPieceCover a.2.1 a.2.2 hf C hC
    obtain ⟨B, hB, hBlen⟩ := ih (fun b hb => hL b (List.mem_cons_of_mem a hb))
    refine ⟨A + B, ?_, ?_⟩
    · intro b hb e he
      rcases List.mem_cons.mp hb with rfl | hb
      · obtain ⟨c, hc, hed⟩ := hA e he
        exact ⟨c, Multiset.mem_add.mpr (Or.inl hc), hed⟩
      · obtain ⟨c, hc, hed⟩ := hB b hb e he
        exact ⟨c, Multiset.mem_add.mpr (Or.inr hc), hed⟩
    · rw [totalLength_add, List.map_cons, List.sum_cons, hAlen]
      omega

private theorem coverByInduction (hpetersen : H1) (hknown : H2) (hrest : H3) :
    ∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], G.edgeFinset.card = n →
      G.Connected → G.IsBridgeless → (∀ v, G.degree v = 2 ∨ G.degree v = 3) →
      ∃ C : Multiset (Cycle G), IsCycleCover G C ∧
        (totalLength C : ℚ) ≤ 7 / 5 * G.edgeFinset.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ G _ hcard hconn hbr hdeg
    classical
    let E := G.edgeFinset
    let K := Σ W : Set V, Σ H : SimpleGraph W, H →g G
    let m := fun (a : K) => a.2.1.edgeFinset.card
    by_cases hsmall : ∃ (L : List K) (P : Multiset (Cycle G)), L ≠ [] ∧
        (∀ a ∈ L, m a < E.card ∧ Function.Injective a.2.2 ∧ a.2.1.Connected ∧
          a.2.1.IsBridgeless ∧ ∀ w, a.2.1.degree w = 2 ∨ a.2.1.degree w = 3) ∧
        (∀ e ∈ E, (¬ ∃ a ∈ L, ∃ d ∈ a.2.1.edgeSet, Sym2.map a.2.2 d = e) →
          ∃ c ∈ P, e ∈ c.edges) ∧ 5 * totalLength P + 7 * (L.map m).sum ≤ 7 * E.card
    · obtain ⟨L, P, _, hsmaller, hpatch, hbudget⟩ := hsmall
      have hL (a : K) (ha : a ∈ L) :
          Function.Injective a.2.2 ∧ ∃ C : Multiset (Cycle a.2.1), IsCycleCover a.2.1 C ∧
            5 * totalLength C ≤ 7 * a.2.1.edgeFinset.card := by
        obtain ⟨hlt, hf, hc, hb, hd⟩ := hsmaller a ha
        obtain ⟨C, hC, hlen⟩ := ih (m a) (hlt.trans_eq hcard) a.1 a.2.1 rfl hc hb hd
        exact ⟨hf, C, hC, (totalLength_le_seven_fifths_iff a.2.1 C).mp hlen⟩
      obtain ⟨A, hA, hAlen⟩ := combinePieces G L hL
      refine ⟨P + A, ?_, (totalLength_le_seven_fifths_iff G _).mpr ?_⟩
      · intro e he
        by_cases himage : ∃ a ∈ L, ∃ d ∈ a.2.1.edgeSet, Sym2.map a.2.2 d = e
        · obtain ⟨a, ha, heA⟩ := himage
          obtain ⟨c, hc, hed⟩ := hA a ha e heA
          exact ⟨c, Multiset.mem_add.mpr (Or.inr hc), hed⟩
        · obtain ⟨c, hc, hed⟩ := hpatch e he himage
          exact ⟨c, Multiset.mem_add.mpr (Or.inl hc), hed⟩
      · rw [totalLength_add, Nat.mul_add]
        exact (Nat.add_le_add_left hAlen _).trans hbudget
    by_cases hflow :
        ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧ S ∪ T = G.edgeFinset ∧
          (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card)
    · obtain ⟨S, T, hS, hT, hU, hSe, hTe⟩ := hflow
      obtain ⟨C, hC, hlen⟩ :=
        OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1.cover_of_two_even
          G S T hS hT hU hSe hTe
      exact ⟨C, hC, (totalLength_le_seven_fifths_iff G C).mpr (by omega)⟩
    by_cases h3v : ∃ v, G.degree v = 3
    · by_cases hp :
        let PE : Finset (Sym2 (Fin 10)) :=
          {s(0,1), s(1,2), s(2,3), s(3,4), s(0,4), s(0,5), s(1,6), s(2,7), s(3,8), s(4,9),
           s(5,7), s(7,9), s(6,9), s(6,8), s(5,8)}
        ∃ φ : Sym2 V → Sym2 (Fin 10),
          (∀ e ∈ G.edgeFinset, φ e ∈ PE) ∧
          (∀ v, G.degree v = 2 →
            ∀ e₁ ∈ G.incidenceFinset v, ∀ e₂ ∈ G.incidenceFinset v, φ e₁ = φ e₂) ∧
          (∀ v, G.degree v = 3 →
            ∃ w : Fin 10, (G.incidenceFinset v).image φ = PE.filter (w ∈ ·))
      · exact hpetersen V G hdeg hp
      by_cases ht :
        ∃ M : Fin 4 → Finset (Sym2 V),
          (∀ i, M i ⊆ G.edgeFinset) ∧
          (∀ i v, Even ((M i).filter (v ∈ ·)).card ↔ Even (G.degree v)) ∧
          (∀ e ∈ G.edgeFinset, ∃ i, e ∈ M i) ∧
          (∀ e ∈ G.edgeFinset, ∃ i, e ∉ M i) ∧
          5 * (∑ i : Fin 4, #(M i)) ≤ 7 * #G.edgeFinset
      · exact hknown V G (Or.inl ht)
      by_cases hn :
        ∃ (S T : Finset (Sym2 V)) (c : Cycle G),
          S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
          (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) ∧
          (∀ e ∈ G.edgeFinset, e ∉ S ∪ T → e ∈ c.edges) ∧
          15 * c.length ≤ #G.edgeFinset + 20 * #(G.edgeFinset \ (S ∪ T))
      · exact hknown V G (Or.inr (Or.inl hn))
      by_cases hfive :
          ∃ S : Fin 5 → Finset (Sym2 V),
            (∀ i, S i ⊆ G.edgeFinset) ∧
            (∀ i v, Even ((S i).filter (v ∈ ·)).card) ∧
            (∀ e ∈ G.edgeFinset, ∃ i, e ∈ S i) ∧
            5 * (∑ i, (S i).card) ≤ 7 * G.edgeFinset.card
      · exact hknown V G (Or.inr (Or.inr hfive))
      refine hrest V G hconn hbr hdeg ?_ ?_ hn hp hsmall
      · rintro ⟨S, ⟨hsub, hcov, hlen⟩, hev⟩
        exact hfive ⟨S, hsub, hev, hcov, hlen⟩
      · rintro ⟨M, ⟨hsub, hcov, hlen⟩, hev, hmiss⟩
        exact ht ⟨M, hsub, hev, hcov, hmiss, hlen⟩
    · have hev : ∀ v, Even (G.edgeFinset.filter (v ∈ ·)).card := by
        intro v
        rw [← incidenceFinset_eq_filter, card_incidenceFinset_eq_degree]
        have h2 : G.degree v = 2 := (hdeg v).resolve_right (fun h => h3v ⟨v, h⟩)
        exact h2 ▸ ⟨1, rfl⟩
      obtain ⟨C, hC, hlen⟩ :=
        OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1.even_set_cover
          G G.edgeFinset Subset.rfl hev
      exact ⟨C, hC, (totalLength_le_seven_fifths_iff G C).mpr (by omega)⟩

end Induction

theorem main : H1 → H2 → H3 → OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1.H2 := by
  intro hpetersen hknown hrest V _ _ G _
  dsimp only
  intro hconn hbr hdeg _ _ _ _ _ _ _
  exact coverByInduction hpetersen hknown hrest G.edgeFinset.card V G rfl hconn hbr hdeg

end OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1_H2_R1
