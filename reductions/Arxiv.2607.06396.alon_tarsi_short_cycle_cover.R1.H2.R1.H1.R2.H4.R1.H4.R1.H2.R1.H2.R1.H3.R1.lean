import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1_H2_R1

-- Credit: @bigdegenenergy

open Finset SimpleGraph Arxiv.«2607.06396»
open scoped Classical

namespace OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1

private def Eligible {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
    let E := G.edgeFinset
    let ev := fun (S : Finset (Sym2 V)) => ∀ v, Even (S.filter (v ∈ ·)).card
    let K := Σ W : Set V, Σ H : SimpleGraph W, H →g G
    let m := fun (a : K) => a.2.1.edgeFinset.card
    let short := fun {n : ℕ} (S : Fin n → Finset (Sym2 V)) =>
      (∀ i, S i ⊆ E) ∧ (∀ e ∈ E, ∃ i, e ∈ S i) ∧ 5 * (∑ i, (S i).card) ≤ 7 * E.card
    G.Connected ∧ G.IsBridgeless ∧ (∀ v, G.degree v = 2 ∨ G.degree v = 3) ∧
    (¬ ∃ S : Fin 5 → Finset (Sym2 V), short S ∧ ∀ i, ev (S i)) ∧
    (¬ ∃ M : Fin 4 → Finset (Sym2 V), short M ∧
      (∀ i v, Even ((M i).filter (v ∈ ·)).card ↔ Even (G.degree v)) ∧
      (∀ e ∈ E, ∃ i, e ∉ M i)) ∧
    (¬ ∃ (S T : Finset (Sym2 V)) (c : Cycle G), S ⊆ E ∧ T ⊆ E ∧ ev S ∧ ev T ∧
      (∀ e ∈ E, e ∉ S ∪ T → e ∈ c.edges) ∧
      15 * c.length ≤ E.card + 20 * (E \ (S ∪ T)).card) ∧
    (¬ let P : Finset (Sym2 (Fin 10)) :=
      {s(0,1),s(1,2),s(2,3),s(3,4),s(0,4),s(0,5),s(1,6),s(2,7),s(3,8),s(4,9),
       s(5,7),s(7,9),s(6,9),s(6,8),s(5,8)}
      ∃ f : Sym2 V → Sym2 (Fin 10), (∀ e ∈ E, f e ∈ P) ∧
        (∀ v, G.degree v = 2 → ∀ a ∈ G.incidenceFinset v, ∀ b ∈ G.incidenceFinset v, f a = f b) ∧
        (∀ v, G.degree v = 3 → ∃ w : Fin 10, (G.incidenceFinset v).image f = P.filter (w ∈ ·))) ∧
    (¬ ∃ (L : List K) (P : Multiset (Cycle G)), L ≠ [] ∧
      (∀ a ∈ L, m a < E.card ∧ Function.Injective a.2.2 ∧ a.2.1.Connected ∧
        a.2.1.IsBridgeless ∧ ∀ w, a.2.1.degree w = 2 ∨ a.2.1.degree w = 3) ∧
      (∀ e ∈ E, (¬ ∃ a ∈ L, ∃ d ∈ a.2.1.edgeSet, Sym2.map a.2.2 d = e) →
        ∃ c ∈ P, e ∈ c.edges) ∧ 5 * totalLength P + 7 * (L.map m).sum ≤ 7 * E.card)

private def ShortCover {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ C : Multiset (Cycle G), IsCycleCover G C ∧
    5 * totalLength C ≤ 7 * G.edgeFinset.card

private def SingleImage {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : H →g G) (e : Sym2 V) : Prop :=
  ∃ d ∈ H.edgeSet, Sym2.map f d = e ∧
    ∀ d' ∈ H.edgeSet, Sym2.map f d' = e → d' = d

/-- A map can identify vertices or edges. A short cover in the domain transports to
cycles covering the edges with exactly one preimage, within the same length budget. -/
def H1 : Prop :=
  ∀ (V W : Type) [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]
    (f : H →g G) (C : Multiset (Cycle H)), IsCycleCover H C →
    ∃ D : Multiset (Cycle G), (∀ e, (∃ d ∈ H.edgeSet, Sym2.map f d = e ∧
      ∀ d' ∈ H.edgeSet, Sym2.map f d' = e → d' = d) → ∃ c ∈ D, e ∈ c.edges) ∧
      totalLength D ≤ totalLength C

/-- A smaller eligible graph may cover part of the target by a homomorphism.
The patch pays for all edges that do not have exactly one preimage. -/
private def HasFold {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (f : H →g G) (P : Multiset (Cycle G)),
    H.edgeFinset.card < G.edgeFinset.card ∧ Eligible H ∧
    (∀ e ∈ G.edgeFinset, ¬ SingleImage f e → ∃ c ∈ P, e ∈ c.edges) ∧
    5 * totalLength P + 7 * H.edgeFinset.card ≤ 7 * G.edgeFinset.card

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Eligible G → ¬ HasFold G → ShortCover G

theorem byEdgeInduction (transport : H1) (residual : H2) :
    ∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card = n → Eligible G → ShortCover G := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ G _ hcard heligible
    by_cases hfold : HasFold G
    · obtain ⟨k, H, f, P, hlt, hH, hpatch, hbudget⟩ := hfold
      have hshort : ShortCover H :=
        ih H.edgeFinset.card (hlt.trans_eq hcard) (Fin k) H rfl hH
      obtain ⟨C, hC, hClen⟩ := hshort
      obtain ⟨D, hD, hDlen⟩ := transport V (Fin k) G H f C hC
      refine ⟨P + D, ?_, ?_⟩
      · intro e he
        by_cases hsingle : SingleImage f e
        · obtain ⟨c, hc, hed⟩ := hD e hsingle
          exact ⟨c, Multiset.mem_add.mpr (Or.inr hc), hed⟩
        · obtain ⟨c, hc, hed⟩ := hpatch e he hsingle
          exact ⟨c, Multiset.mem_add.mpr (Or.inl hc), hed⟩
      · rw [totalLength_add]
        omega
    · exact residual V G heligible hfold

theorem main : H1 → H2 → OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro transport residual V _ _ G _
  dsimp only
  intro hconn hbr hdeg hfive hjoin hnear hpetersen hpieces
  obtain ⟨C, hC, hlen⟩ := byEdgeInduction transport residual G.edgeFinset.card V G rfl
    ⟨hconn, hbr, hdeg, hfive, hjoin, hnear, hpetersen, hpieces⟩
  refine ⟨C, hC, ?_⟩
  have hcast : (5 : ℚ) * totalLength C ≤ 7 * G.edgeFinset.card := by exact_mod_cast hlen
  linarith

end OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1
