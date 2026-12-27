import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1

-- Credit: @bigdegenenergy

/-! Remove a smaller core when a short family of cycles covers all remaining edges. -/

open Finset SimpleGraph Arxiv.«2607.06396»
open scoped Classical

namespace OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1

/-- The constructive cases that may arise in a smaller core. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    let E := G.edgeFinset
    let evenAt (S : Finset (Sym2 V)) := ∀ v, Even (S.filter (v ∈ ·)).card
    ((∀ v, G.degree v = 2 ∨ G.degree v = 3) ∧
      (let PE : Finset (Sym2 (Fin 10)) :=
        {s(0,1), s(1,2), s(2,3), s(3,4), s(0,4), s(0,5), s(1,6), s(2,7), s(3,8), s(4,9),
         s(5,7), s(7,9), s(6,9), s(6,8), s(5,8)}
       ∃ φ : Sym2 V → Sym2 (Fin 10),
         (∀ e ∈ E, φ e ∈ PE) ∧
         (∀ v, G.degree v = 2 →
           ∀ e₁ ∈ G.incidenceFinset v, ∀ e₂ ∈ G.incidenceFinset v, φ e₁ = φ e₂) ∧
         (∀ v, G.degree v = 3 →
           ∃ w : Fin 10, (G.incidenceFinset v).image φ = PE.filter (w ∈ ·)))) ∨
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

/-- The remaining core has no short multicycle patch from a smaller core. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    let E := G.edgeFinset
    let evenAtVertices (S : Finset (Sym2 V)) := ∀ v, Even (S.filter (v ∈ ·)).card
    G.Connected → G.IsBridgeless → (∀ v, G.degree v = 2 ∨ G.degree v = 3) →
    (∃ v, G.degree v = 3) →
    (¬ ∃ S T : Finset (Sym2 V), S ⊆ E ∧ T ⊆ E ∧ S ∪ T = E ∧
      evenAtVertices S ∧ evenAtVertices T) →
    (¬ let PE : Finset (Sym2 (Fin 10)) :=
      {s(0,1), s(1,2), s(2,3), s(3,4), s(0,4), s(0,5), s(1,6), s(2,7), s(3,8), s(4,9),
       s(5,7), s(7,9), s(6,9), s(6,8), s(5,8)}
    ∃ φ : Sym2 V → Sym2 (Fin 10),
      (∀ e ∈ E, φ e ∈ PE) ∧
      (∀ v, G.degree v = 2 →
        ∀ e₁ ∈ G.incidenceFinset v, ∀ e₂ ∈ G.incidenceFinset v, φ e₁ = φ e₂) ∧
      (∀ v, G.degree v = 3 →
        ∃ w : Fin 10, (G.incidenceFinset v).image φ = PE.filter (w ∈ ·))) →
    (¬ ∃ M : Fin 4 → Finset (Sym2 V),
      (∀ i, M i ⊆ E) ∧
      (∀ i v, Even ((M i).filter (v ∈ ·)).card ↔ Even (G.degree v)) ∧
      (∀ e ∈ E, ∃ i, e ∈ M i) ∧
      (∀ e ∈ E, ∃ i, e ∉ M i) ∧
      5 * (∑ i : Fin 4, (M i).card) ≤ 7 * E.card) →
    (¬ ∃ (S T : Finset (Sym2 V)) (c : Cycle G),
      S ⊆ E ∧ T ⊆ E ∧
      evenAtVertices S ∧ evenAtVertices T ∧
      (∀ e ∈ E, e ∉ S ∪ T → e ∈ c.edges) ∧
      15 * c.length ≤ E.card + 20 * (E \ (S ∪ T)).card) →
    (¬ ∃ (W : Set V) (H : SimpleGraph W) (f : H →g G) (P : Multiset (Cycle G)),
      Function.Injective f ∧ H.edgeFinset.card < G.edgeFinset.card ∧
      H.Connected ∧ H.IsBridgeless ∧ (∀ w, H.degree w = 2 ∨ H.degree w = 3) ∧
      (∀ e ∈ G.edgeFinset, (¬ ∃ d ∈ H.edgeFinset, Sym2.map f d = e) →
        ∃ c ∈ P, e ∈ c.edges) ∧
      5 * totalLength P + 7 * H.edgeFinset.card ≤ 7 * G.edgeFinset.card) →
    (¬ ∃ S : Fin 5 → Finset (Sym2 V),
      (∀ i, S i ⊆ E) ∧
      (∀ i, evenAtVertices (S i)) ∧
      (∀ e ∈ E, ∃ i, e ∈ S i) ∧
      5 * (∑ i, (S i).card) ≤ 7 * E.card) →
    ∃ C : Multiset (Cycle G), IsCycleCover G C ∧
      (totalLength C : ℚ) ≤ 7 / 5 * E.card

section Induction

private theorem extendCoverWithPatch {V W : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj] (f : H →g G) (hf : Function.Injective f)
    (P : Multiset (Cycle G))
    (hpatch : ∀ e ∈ G.edgeFinset, (¬ ∃ d ∈ H.edgeFinset, Sym2.map f d = e) →
      ∃ c ∈ P, e ∈ c.edges)
    (hbudget : 5 * totalLength P + 7 * H.edgeFinset.card ≤ 7 * G.edgeFinset.card)
    (C : Multiset (Cycle H)) (hC : IsCycleCover H C)
    (hlen : (totalLength C : ℚ) ≤ 7 / 5 * H.edgeFinset.card) :
    ∃ D : Multiset (Cycle G), IsCycleCover G D ∧
      (totalLength D : ℚ) ≤ 7 / 5 * G.edgeFinset.card := by
  classical
  let liftCycle : Cycle H → Cycle G := fun d =>
    ⟨f d.base, d.walk.map f, d.isCycle.map hf⟩
  refine ⟨P + C.map liftCycle, ?_, ?_⟩
  · intro e he
    by_cases himage : ∃ d ∈ H.edgeFinset, Sym2.map f d = e
    · obtain ⟨d, hd, rfl⟩ := himage
      obtain ⟨c, hc, hcd⟩ := hC d hd
      refine ⟨liftCycle c, Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ hc)), ?_⟩
      show Sym2.map f d ∈ (c.walk.map f).edges
      rw [Walk.edges_map]
      exact List.mem_map.mpr ⟨d, hcd, rfl⟩
    · obtain ⟨c, hc, hce⟩ := hpatch e he himage
      exact ⟨c, Multiset.mem_add.mpr (Or.inl hc), hce⟩
  · have hmap : totalLength (C.map liftCycle) = totalLength C := by
      simp only [totalLength, Multiset.map_map]
      congr 1
      apply Multiset.map_congr rfl
      intro d _
      exact Walk.length_map f d.walk
    have hlen' := (totalLength_le_seven_fifths_iff H C).mp hlen
    rw [totalLength_le_seven_fifths_iff, totalLength_add, hmap]
    omega

private theorem coverByInduction (hknown : H1) (hrest : H2) :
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
    by_cases hsmall :
        ∃ (W : Set V) (H : SimpleGraph W) (f : H →g G) (P : Multiset (Cycle G)),
          Function.Injective f ∧ H.edgeFinset.card < G.edgeFinset.card ∧
          H.Connected ∧ H.IsBridgeless ∧ (∀ w, H.degree w = 2 ∨ H.degree w = 3) ∧
          (∀ e ∈ G.edgeFinset, (¬ ∃ d ∈ H.edgeFinset, Sym2.map f d = e) →
            ∃ c ∈ P, e ∈ c.edges) ∧
          5 * totalLength P + 7 * H.edgeFinset.card ≤ 7 * G.edgeFinset.card
    · obtain ⟨W, H, f, P, hf, hsize, hc, hb, hd, hpatch, hbudget⟩ := hsmall
      obtain ⟨C, hC, hlen⟩ := ih H.edgeFinset.card (hsize.trans_eq hcard) W H rfl hc hb hd
      exact extendCoverWithPatch G H f hf P hpatch hbudget C hC hlen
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
      · exact hknown V G (Or.inl ⟨hdeg, hp⟩)
      by_cases ht :
        ∃ M : Fin 4 → Finset (Sym2 V),
          (∀ i, M i ⊆ G.edgeFinset) ∧
          (∀ i v, Even ((M i).filter (v ∈ ·)).card ↔ Even (G.degree v)) ∧
          (∀ e ∈ G.edgeFinset, ∃ i, e ∈ M i) ∧
          (∀ e ∈ G.edgeFinset, ∃ i, e ∉ M i) ∧
          5 * (∑ i : Fin 4, #(M i)) ≤ 7 * #G.edgeFinset
      · exact hknown V G (Or.inr (Or.inl ht))
      by_cases hn :
        ∃ (S T : Finset (Sym2 V)) (c : Cycle G),
          S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
          (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) ∧
          (∀ e ∈ G.edgeFinset, e ∉ S ∪ T → e ∈ c.edges) ∧
          15 * c.length ≤ #G.edgeFinset + 20 * #(G.edgeFinset \ (S ∪ T))
      · exact hknown V G (Or.inr (Or.inr (Or.inl hn)))
      by_cases hfive :
          ∃ S : Fin 5 → Finset (Sym2 V),
            (∀ i, S i ⊆ G.edgeFinset) ∧
            (∀ i v, Even ((S i).filter (v ∈ ·)).card) ∧
            (∀ e ∈ G.edgeFinset, ∃ i, e ∈ S i) ∧
            5 * (∑ i, (S i).card) ≤ 7 * G.edgeFinset.card
      · exact hknown V G (Or.inr (Or.inr (Or.inr hfive)))
      exact hrest V G hconn hbr hdeg h3v hflow hp ht hn hsmall hfive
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

theorem main : H1 → H2 → OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1.H2 := by
  intro hknown hrest V _ _ G _
  dsimp only
  intro hconn hbr hdeg _ _ _ _ _ _ _
  exact coverByInduction hknown hrest G.edgeFinset.card V G rfl hconn hbr hdeg

end OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1
