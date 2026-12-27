import OMAReductions.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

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

private abbrev Bits := ZMod 2 × ZMod 2

private def bitLabel (i : Fin 3) : Bits :=
  if i = 0 then (1, 0) else if i = 1 then (0, 1) else (1, 1)

private theorem bitLabel_ne_zero : ∀ i : Fin 3, bitLabel i ≠ 0 := by decide +kernel

private theorem bitLabel_triangle : ∀ i j k : Fin 3, i ≠ j → j ≠ k → k ≠ i →
    bitLabel i + bitLabel j + bitLabel k = 0 := by decide +kernel

private theorem walkSum_pair {V : Type} {G : SimpleGraph V} (weight : V → V → Bits)
    {u v : V} (p : G.Walk u v) :
    (p.darts.map (fun d => weight d.fst d.snd)).sum =
      ((p.darts.map (fun d => (weight d.fst d.snd).1)).sum,
       (p.darts.map (fun d => (weight d.fst d.snd).2)).sum) := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    simp only [Walk.darts_cons, List.map_cons, List.sum_cons, ih]
    rfl

/-- Triangle boundaries generate the cycle space over the field with two elements. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Maximal Admissible G → FiveConnected G → TwoTriangles G →
    ∀ (weight : V → V → ZMod 2),
      (∀ u v, G.Adj u v → weight u v = weight v u) →
      (∀ u v w, G.Adj u v → G.Adj v w → G.Adj w u →
        weight u v + weight v w + weight w u = 0) →
      ∀ u (p : G.Walk u u), (p.darts.map (fun d => weight d.fst d.snd)).sum = 0

/-- The triangle dual has an edge coloring with three colors.
Each primal edge records the color of the corresponding dual edge. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Maximal Admissible G →
    (∀ (W : Type) [Fintype W] (F : SimpleGraph W),
      Fintype.card W < Fintype.card V → Admissible F → F.Colorable 4) →
    FiveConnected G → NoNontrivialFiveCut G →
    (∀ x, 5 ≤ G.degree x) →
    12 ≤ (Finset.univ.filter (fun x => G.degree x = 5)).card →
    TwoTriangles G → NoDiamond G →
    ∃ label : V → V → Fin 3,
      (∀ u v, G.Adj u v → label u v = label v u) ∧
      (∀ u v w, G.Adj u v → G.Adj v w → G.Adj w u →
        label u v ≠ label v w ∧ label v w ≠ label w u ∧ label w u ≠ label u v)

/-- Nonzero edge differences with zero sum on closed walks give a four-coloring. -/
def H3 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V), G.Preconnected →
    ∀ (weight : V → V → ZMod 2 × ZMod 2),
      (∀ u v, G.Adj u v → weight u v ≠ 0) →
      (∀ u (p : G.Walk u u), (p.darts.map (fun d => weight d.fst d.snd)).sum = 0) →
      G.Colorable 4

theorem main : H1 → H2 → H3 → OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro cycles labelExists integrate V _ G _ hmax hsmall h5 hcut hdeg hcount htri hdia
  obtain ⟨label, hsym, hface⟩ := labelExists V G hmax hsmall h5 hcut hdeg hcount htri hdia
  let weight (u v : V) : Bits := bitLabel (label u v)
  have symm (u v : V) (e : G.Adj u v) : weight u v = weight v u :=
    congrArg bitLabel (hsym u v e)
  have face (u v w : V) (e₁ : G.Adj u v) (e₂ : G.Adj v w) (e₃ : G.Adj w u) :
      weight u v + weight v w + weight w u = 0 := by
    obtain ⟨h₁, h₂, h₃⟩ := hface u v w e₁ e₂ e₃
    exact bitLabel_triangle _ _ _ h₁ h₂ h₃
  have connected : G.Preconnected := by
    apply G.induceUnivIso.preconnected_iff.mp
    have hEmpty : (G.induce ((↑(∅ : Finset V) : Set V)ᶜ)).Preconnected := h5 ∅ (by simp)
    rw [Finset.coe_empty, Set.compl_empty] at hEmpty
    exact hEmpty
  refine integrate V G connected weight (fun u v _ => bitLabel_ne_zero (label u v)) ?_
  intro u p
  rw [walkSum_pair]
  have fst := cycles V G hmax h5 htri (fun a b => (weight a b).1)
    (fun a b e => congrArg Prod.fst (symm a b e))
    (fun a b c e₁ e₂ e₃ => congrArg Prod.fst (face a b c e₁ e₂ e₃)) u p
  have snd := cycles V G hmax h5 htri (fun a b => (weight a b).2)
    (fun a b e => congrArg Prod.snd (symm a b e))
    (fun a b c e₁ e₂ e₃ => congrArg Prod.snd (face a b c e₁ e₂ e₃)) u p
  rw [fst, snd]
  rfl

end OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
