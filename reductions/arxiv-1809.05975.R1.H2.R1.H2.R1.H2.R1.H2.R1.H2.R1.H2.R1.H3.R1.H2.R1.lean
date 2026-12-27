import OMAReductions.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

open SimpleGraph
open OMA.S_arxiv_1809_05975

private def HasBipartiteMinor {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (A B : Fin 3 → Set V),
    (∀ i, (A i).Nonempty ∧ (G.induce (A i)).Connected) ∧
    (∀ j, (B j).Nonempty ∧ (G.induce (B j)).Connected) ∧
    (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ i j, Disjoint (A i) (B j)) ∧
    (∀ i j, ∃ u ∈ A i, ∃ v ∈ B j, G.Adj u v)

private def Admissible {V : Type} (G : SimpleGraph V) : Prop :=
  ¬ HasCompleteMinor G 5 ∧ ¬ HasBipartiteMinor G

private def FiveConnected {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ S : Finset V, S.card ≤ 4 → (G.induce (S : Set V)ᶜ).Preconnected

private def NoNontrivialFiveCut {V : Type} (G : SimpleGraph V) : Prop :=
  ¬ ∃ (S : Finset V) (A B : Set V), S.card = 5 ∧ A.Nontrivial ∧ B.Nontrivial ∧ Disjoint A B ∧
    (∀ v, v ∉ S ↔ v ∈ A ∨ v ∈ B) ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b

private def TwoTriangles {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ v x, G.Adj v x → (Finset.univ.filter (fun u => G.Adj v u ∧ G.Adj x u)).card = 2

private def NoDiamond {V : Type} (G : SimpleGraph V) : Prop :=
  ¬ ∃ (r : Fin 6 → V) (a b x y : V), Function.Injective r ∧
      (∀ i, r i ≠ a ∧ r i ≠ b ∧ r i ≠ x ∧ r i ≠ y) ∧ a ≠ b ∧ (∀ i, G.Adj (r i) (r (i + 1))) ∧
      (∀ u, G.Adj a u ↔ u = x ∨ u = y ∨ u = r 0 ∨ u = r 1 ∨ u = r 2) ∧
      (∀ u, G.Adj b u ↔ u = x ∨ u = y ∨ u = r 3 ∨ u = r 4 ∨ u = r 5) ∧
      (∀ u, G.Adj x u ↔ u = a ∨ u = b ∨ u = y ∨ u = r 5 ∨ u = r 0) ∧
      (∀ u, G.Adj y u ↔ u = a ∨ u = b ∨ u = x ∨ u = r 2 ∨ u = r 3)

private abbrev Away {V : Type} (v : V) := {u : V // u ≠ v}

private abbrev Exterior {V : Type} (G : SimpleGraph V) (v : V) :=
  G.induce {u | u ≠ v}

private def Kempe {V : Type} {G : SimpleGraph V} {v : V}
    (c : (Exterior G v).Coloring (Fin 4)) (i j : Fin 4) : SimpleGraph (Away v) where
  Adj a b := (Exterior G v).Adj a b ∧ (c a = i ∨ c a = j) ∧ (c b = i ∨ c b = j)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private abbrev LinkGraph {V : Type} (G : SimpleGraph V) (v : V) := G.induce (G.neighborSet v)

private abbrev Interior {V : Type} (G : SimpleGraph V) (v : V) :=
  G.induce {u | u ≠ v ∧ ¬ G.Adj v u}

private def Boundary {V : Type} {G : SimpleGraph V} {v : V}
    (c : (Exterior G v).Coloring (Fin 4)) : Prop :=
  (∃ i, ∀ u : Away v, G.Adj v u.val → c u ≠ i) ∨
  ∃ a b : Away v,
    G.Adj v a.val ∧ G.Adj v b.val ∧ c a ≠ c b ∧
    (∀ u : Away v, G.Adj v u.val → c u = c a → u = a) ∧
    (∀ u : Away v, G.Adj v u.val → c u = c b → u = b) ∧
    ¬ (Kempe c (c a) (c b)).Reachable a b

private def pairLabel (a b : Fin 4) : Fin 3 :=
  if a.val + b.val = 3 then 0 else if a.val % 2 = b.val % 2 then 1 else 2

private theorem pairLabel_symm : ∀ a b, pairLabel a b = pairLabel b a := by decide +kernel

private theorem pairLabel_triangle : ∀ a b c : Fin 4, a ≠ b → b ≠ c → c ≠ a →
    pairLabel a b ≠ pairLabel b c ∧ pairLabel b c ≠ pairLabel c a ∧
    pairLabel c a ≠ pairLabel a b := by decide +kernel

private def IdentifiesPairs {V : Type} (G : SimpleGraph V) (v : V) : Prop :=
  ∀ (a b : Away v), G.Adj v a.val → G.Adj v b.val → a ≠ b → ¬ G.Adj a.val b.val →
    ∃ c : (Exterior G v).Coloring (Fin 4), c a = c b

/-- Deleting a degree-five vertex leaves a pentagonal boundary and a connected interior. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    TwoTriangles G → NoNontrivialFiveCut G → 12 ≤ Fintype.card V →
    ∀ v, G.degree v = 5 →
      Nonempty (cycleGraph 5 ≃g LinkGraph G v) ∧ (Interior G v).Preconnected

/-- Smaller admissible graphs provide each prescribed repeat on the boundary. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Admissible G →
    (∀ (W : Type) [Fintype W] (F : SimpleGraph W),
      Fintype.card W < Fintype.card V → Admissible F → F.Colorable 4) →
    ∀ v, IdentifiesPairs G v

/-- A missing boundary color or a disconnected singleton pair extends the coloring. -/
def H3 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (v : V) (c : (Exterior G v).Coloring (Fin 4)),
    Boundary c → G.Colorable 4

/-- Find a coloring of a punctured triangulation with a free boundary color
or a pair of singleton boundary colors in different Kempe components. -/
def H4 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Maximal Admissible G →
    (∀ (W : Type) [Fintype W] (F : SimpleGraph W),
      Fintype.card W < Fintype.card V → Admissible F → F.Colorable 4) →
    FiveConnected G → NoNontrivialFiveCut G →
    (∀ x, 5 ≤ G.degree x) →
    12 ≤ (Finset.univ.filter (fun x => G.degree x = 5)).card →
    TwoTriangles G → NoDiamond G →
    (∀ v, G.degree v = 5 →
      Nonempty (cycleGraph 5 ≃g LinkGraph G v) ∧
      (Interior G v).Preconnected ∧ IdentifiesPairs G v) →
    ∃ (v : V) (c : (Exterior G v).Coloring (Fin 4)), G.degree v = 5 ∧ Boundary c

private theorem labels_of_colorable {V : Type} {G : SimpleGraph V} (h : G.Colorable 4) :
    ∃ label : V → V → Fin 3,
      (∀ u v, G.Adj u v → label u v = label v u) ∧
      (∀ u v w, G.Adj u v → G.Adj v w → G.Adj w u →
        label u v ≠ label v w ∧ label v w ≠ label w u ∧ label w u ≠ label u v) := by
  obtain ⟨c⟩ := h
  exact ⟨fun a b => pairLabel (c a) (c b), fun a b _ => pairLabel_symm _ _,
    fun a b c' e₁ e₂ e₃ => pairLabel_triangle _ _ _ (c.valid e₁) (c.valid e₂) (c.valid e₃)⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 V _ G _ hmax hsmall h5 hcut hdeg hcount htri hdia
  have hcard : 12 ≤ Fintype.card V := hcount.trans (Finset.card_le_univ _)
  obtain ⟨v, c, _, hc⟩ := h4 V G hmax hsmall h5 hcut hdeg hcount htri hdia
    (fun v hv => by
      obtain ⟨ring, interior⟩ := h1 V G htri hcut hcard v hv
      exact ⟨ring, interior, h2 V G hmax.prop hsmall v⟩)
  exact labels_of_colorable (h3 V G v c hc)

end OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
