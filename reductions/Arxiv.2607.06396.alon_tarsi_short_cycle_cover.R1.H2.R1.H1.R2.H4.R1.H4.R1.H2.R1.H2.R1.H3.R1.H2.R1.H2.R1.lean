import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Finset SimpleGraph Arxiv.«2607.06396»
open scoped Classical

open private Eligible HasFold EvenAt from OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1

namespace OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

variable {V : Type} [Fintype V] [DecidableEq V]


/-- A proper edge partition with two or three shared terminals. -/
private def Split (E A D : Finset (Sym2 V)) (X : Finset V) : Prop :=
  Disjoint A D ∧ A ∪ D = E ∧ 2 ≤ X.card ∧ X.card ≤ 3 ∧
  (∀ v, v ∈ X ↔ (∃ e ∈ A, v ∈ e) ∧ (∃ e ∈ D, v ∈ e)) ∧
  ((∃ e ∈ A, ∀ v ∈ X, v ∉ e) ∨ ∃ W ⊆ A, W.Nonempty ∧ EvenAt W) ∧
  ((∃ e ∈ D, ∀ v ∈ X, v ∉ e) ∨ ∃ W ⊆ D, W.Nonempty ∧ EvenAt W)

/-- Each local layer prescribes the terminals at which it has odd degree. -/
private def SideProfile (A : Finset (Sym2 V)) {k : ℕ} (P : Fin k → Finset V) (cost : ℕ) : Prop :=
  ∃ S : Fin k → Finset (Sym2 V),
    (∀ i, S i ⊆ A ∧ ∀ v, Even (((S i).filter (v ∈ ·)).card) ↔ v ∉ P i) ∧
    (∀ e ∈ A, ∃ i, e ∈ S i) ∧ (∑ i, (S i).card) ≤ cost

/-- An indexed family of even sets within the target budget. -/
private def BudgetFamily (E : Finset (Sym2 V)) : Prop :=
  ∃ L : List (Finset (Sym2 V)),
    (∀ S ∈ L, S ⊆ E ∧ EvenAt S) ∧
    (∀ e ∈ E, ∃ S ∈ L, e ∈ S) ∧ 5 * (L.map Finset.card).sum ≤ 7 * E.card

private def Matched (E A D : Finset (Sym2 V)) (X : Finset V) : Prop :=
  ∃ (k : ℕ) (P : Fin k → Finset V) (a d : ℕ),
    (∀ i, P i ⊆ X ∧ Even (P i).card) ∧
    SideProfile A P a ∧ SideProfile D P d ∧ 5 * (a + d) ≤ 7 * E.card

/-- After fixing the counts of the even terminal subsets, each side is a separate search. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Eligible G → ¬ HasFold G →
    ∀ A D X, Split G.edgeFinset A D X →
      Matched G.edgeFinset A D X

/-- Only the graphs with no such split need a global search. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Eligible G → ¬ HasFold G →
    (¬ ∃ A D X, Split G.edgeFinset A D X) → BudgetFamily G.edgeFinset

/-- Matching terminal sets give an exact factorization of the global cover search. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ∀ A D X, Split G.edgeFinset A D X →
      (BudgetFamily G.edgeFinset ↔ Matched G.edgeFinset A D X)

private theorem cycleList (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : List (Finset (Sym2 V)))
    (hL : ∀ S ∈ L, S ⊆ G.edgeFinset ∧ EvenAt S) :
    ∃ C : Multiset (Cycle G),
      (∀ S ∈ L, ∀ e ∈ S, ∃ c ∈ C, e ∈ c.edges) ∧
      totalLength C ≤ (L.map Finset.card).sum := by
  induction L with
  | nil => exact ⟨0, by simp, by simp [totalLength]⟩
  | cons S L ih =>
    have hs := hL S List.mem_cons_self
    obtain ⟨C, hC, lc⟩ :=
      OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1.even_set_cover
        G S hs.1 hs.2
    obtain ⟨D, hD, ld⟩ := ih (fun T hT => hL T (List.mem_cons_of_mem _ hT))
    refine ⟨C + D, ?_, ?_⟩
    · intro T hT e he
      rcases List.mem_cons.mp hT with rfl | hT
      · obtain ⟨c, hc, hce⟩ := hC e he
        exact ⟨c, Multiset.mem_add.mpr (Or.inl hc), hce⟩
      · obtain ⟨c, hc, hce⟩ := hD T hT e he
        exact ⟨c, Multiset.mem_add.mpr (Or.inr hc), hce⟩
    · simpa only [totalLength_add, List.map_cons, List.sum_cons] using Nat.add_le_add lc ld

theorem main : H1 → H2 → H3 → OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro hsplit hremain hcombine V _ _ G _ hg hf T B hB
  have hfamily : BudgetFamily G.edgeFinset := by
    by_cases h : ∃ A D X, Split G.edgeFinset A D X
    · obtain ⟨A, D, X, hs⟩ := h
      exact (hcombine V G A D X hs).mpr (hsplit V G hg hf A D X hs)
    · exact hremain V G hg hf h
  obtain ⟨L, hL, hcov, hcost⟩ := hfamily
  obtain ⟨C, hC, hlen⟩ := cycleList G L hL
  apply OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1.necessaryForEligible G hg T B hB
  refine ⟨C, ?_, (Nat.mul_le_mul_left 5 hlen).trans hcost⟩
  intro e he
  obtain ⟨S, hS, heS⟩ := hcov e he
  exact hC S hS e heS

end OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
