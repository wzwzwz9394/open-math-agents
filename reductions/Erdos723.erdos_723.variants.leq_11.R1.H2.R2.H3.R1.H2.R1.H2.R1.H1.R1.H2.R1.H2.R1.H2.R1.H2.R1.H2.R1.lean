import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/- Split the three `group2` matching blocks for `Refined {11, 15}` into individual singleton cases. -/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset

private abbrev Pt := Fin 111
private abbrev Coord := Fin 16
private abbrev Heavy := Fin 8
private abbrev Foot := Finset Coord
private abbrev Block := Finset Foot

private def labels : List (Heavy × Heavy) :=
  [(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(2,3),(2,5),(2,6),
   (3,4),(3,7),(4,6),(5,7),(6,7)]

private def atCoord (i : Coord) : Finset Heavy := {labels[i.val]!.1, labels[i.val]!.2}
private def star (a : Heavy) : Foot := univ.filter fun i => a ∈ atCoord i
private def edge (e : Coord × Coord) : Foot := {e.1, e.2}
private def good (e : Coord × Coord) : Prop :=
  e.1 < e.2 ∧ Disjoint (atCoord e.1) (atCoord e.2)

private instance (e : Coord × Coord) : Decidable (good e) := by
  unfold good
  infer_instance

private def rows : Block :=
  (univ.image star) ∪ ((univ.filter good).image edge)

private def shape (hs : Finset Heavy) (ms : Finset (Coord × Coord)) : Block :=
  hs.image star ∪ ms.image edge

private def Cover (P : Finset Pt) (K : Pt → Block) : Prop :=
  P.card = 95 ∧
  (∀ p ∈ P, K p ⊆ rows ∧ ∀ i : Coord, ∃ v ∈ K p, i ∈ v) ∧
  ∀ v w : Foot, v ≠ w →
    (v ∈ rows → w ∈ rows → Disjoint v w → ∃! p, p ∈ P ∧ v ∈ K p ∧ w ∈ K p) ∧
    (∀ p ∈ P, v ∈ K p → w ∈ K p → Disjoint v w)

private def Has (P : Finset Pt) (K : Pt → Block) (b : Block) : Prop :=
  ∃ p ∈ P, K p = b

private def triple1 : Block := shape {2,4,7} {(1,5),(2,7)}
private def triple2 : Block := shape {3,5,6} {(0,4),(3,6)}
private def qShape (ms : Finset (Coord × Coord)) : Block := shape {0,1} ms
private def pinnedQ : Block := qShape {(8,13),(9,15),(10,12),(11,14)}

private def atPair (P : Finset Pt) (K : Pt → Block) (a b : Heavy) (opts : Block) : Prop :=
  ∃ p ∈ P, star a ∈ K p ∧ star b ∈ K p ∧ ∃ v ∈ K p, v ∈ opts

private def CaseBlock (b : Block) : Prop :=
  ¬ ∃ (P : Finset Pt) (K : Pt → Block),
    Cover P K ∧ Has P K triple1 ∧ Has P K triple2 ∧ Has P K pinnedQ ∧
    Has P K ({star 4, star 5} ∪ b) ∧
    atPair P K 0 2 {{11,15}} ∧ atPair P K 0 3 {{6,9},{9,13}} ∧
    atPair P K 1 6 {{0,14},{8,14}} ∧ atPair P K 1 7 {{1,13},{9,13}}

def H1 : Prop := CaseBlock {{2,4},{3,8},{5,15},{10,12}}

def H2 : Prop := CaseBlock {{2,5},{3,8},{4,15},{10,12}}

def H3 : Prop := CaseBlock {{2,8},{3,5},{4,15},{10,12}}

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3
  rintro ⟨P, K, hcover, ht1, ht2, hpQ, ⟨b, hb, h45⟩, h02, h03, h16, h17⟩
  change b ∈ ({{{2,4},{3,8},{5,15},{10,12}},{{2,5},{3,8},{4,15},{10,12}},{{2,8},{3,5},{4,15},{10,12}}} : Finset Block) at hb
  simp only [mem_insert, mem_singleton] at hb
  rcases hb with rfl | rfl | rfl
  · exact h1 ⟨P, K, hcover, ht1, ht2, hpQ, h45, h02, h03, h16, h17⟩
  · exact h2 ⟨P, K, hcover, ht1, ht2, hpQ, h45, h02, h03, h16, h17⟩
  · exact h3 ⟨P, K, hcover, ht1, ht2, hpQ, h45, h02, h03, h16, h17⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
