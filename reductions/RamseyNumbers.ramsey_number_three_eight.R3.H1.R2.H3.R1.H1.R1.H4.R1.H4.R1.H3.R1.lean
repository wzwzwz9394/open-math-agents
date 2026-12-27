import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.Sublists
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.SplitIfs

-- Credit: @lfzax
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a8ea7b1ad51853f1dadfb8a090b6324e4ce1f151/proofs/RamseyNumbers.ramsey_number_three_eight.R3.H2.R1.H2.lean
/- Use the four doubletons to choose coordinates on the six
incident labels. Every shape is a three-edge star and an edge, a path
with three edges and an edge, or two disjoint paths with two edges
each. The alternatives have different groups of symmetries.
Adjoining one isolated vertex and relabeling reduces each branch to
a finite Hall obstruction on the remaining nine triples. -/
open Finset SimpleGraph
open scoped Classical
namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1

def H1 : Prop :=
  ∀ (T : Finset (Finset (Fin 7))),
    let P : Finset (Finset (Fin 7)) := {{0,1},{0,2},{0,3},{4,5}}
    T.card = 9 → (∀ t ∈ T, t.card = 3) →
    (∀ a, (P.filter (fun p => a ∈ p)).card + (T.filter (fun t => a ∈ t)).card = 5) →
    (∀ t ∈ T, (P.filter (fun p => p ⊆ t)).card ≤ 1) →
    (∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
      (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      (∀ r ∈ insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        P ∪ T), ∃ i, L i = r)) → False

def H2 : Prop :=
  ∀ (T : Finset (Finset (Fin 7))),
    let P : Finset (Finset (Fin 7)) := {{0,1},{0,2},{1,3},{4,5}}
    T.card = 9 → (∀ t ∈ T, t.card = 3) →
    (∀ a, (P.filter (fun p => a ∈ p)).card + (T.filter (fun t => a ∈ t)).card = 5) →
    (∀ t ∈ T, (P.filter (fun p => p ⊆ t)).card ≤ 1) →
    (∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
      (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      (∀ r ∈ insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        P ∪ T), ∃ i, L i = r)) → False

def H3 : Prop :=
  ∀ (T : Finset (Finset (Fin 7))),
    let P : Finset (Finset (Fin 7)) := {{0,1},{0,2},{3,4},{3,5}}
    T.card = 9 → (∀ t ∈ T, t.card = 3) →
    (∀ a, (P.filter (fun p => a ∈ p)).card + (T.filter (fun t => a ∈ t)).card = 5) →
    (∀ t ∈ T, (P.filter (fun p => p ⊆ t)).card ≤ 1) →
    (∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
      (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      (∀ r ∈ insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        P ∪ T), ∃ i, L i = r)) → False

section
open Finset
namespace CountFive

theorem transport (T : Finset (Finset (Fin 7))) (σ : Equiv.Perm (Fin 7)) (a : Fin 7) :
    ((T.image fun t => t.map σ.toEmbedding).filter (fun t => a ∈ t)).card =
      (T.filter (fun t => σ.symm a ∈ t)).card := by
  rw [filter_image,card_image_of_injective _ (Finset.map_injective σ.toEmbedding)]
  simp only [mem_map_equiv]

theorem support (P : Finset (Finset (Fin 7))) (σ : Equiv.Perm (Fin 7)) :
    (P.image fun t => t.map σ.toEmbedding).biUnion (fun t => t) =
      (P.biUnion fun t => t).map σ.toEmbedding := by
  ext a
  rw [mem_map_equiv]
  constructor
  · intro h
    obtain ⟨p,hp,ap⟩ := mem_biUnion.mp h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
    exact mem_biUnion.mpr ⟨t,ht,mem_map_equiv.mp ap⟩
  · intro h
    obtain ⟨t,ht,at'⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨t.map σ.toEmbedding,mem_image.mpr ⟨t,ht,rfl⟩,mem_map_equiv.mpr at'⟩

end CountFive
end

section
open Finset SimpleGraph
namespace LocalLift

/-- Add an isolated vertex carrying all seven labels. An independent
set containing that vertex has at most six other vertices. -/
theorem lift (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7))
    (tri : F.CliqueFree 3) (noSeven : Fᶜ.CliqueFree 7)
    (apart : ∀ i j, F.Adj i j → Disjoint (A i) (A j))
    (hall : ∀ I : Finset (Fin 20), Fᶜ.IsClique I → I.card ≤ (I.biUnion A).card) :
    ∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)),
      G.CliqueFree 3 ∧ (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      L 0 = univ ∧ (∀ i : Fin 20, L i.succ = A i) := by
  let G : SimpleGraph (Fin 21) :=
    { Adj := Fin.cases (fun _ => False) (fun i => Fin.cases False (F.Adj i))
      symm := ⟨by
        intro i j h
        cases i using Fin.cases with
        | zero => exact False.elim h
        | succ i =>
          cases j using Fin.cases with
          | zero => exact h
          | succ j => exact (show F.Adj i j from h).symm⟩
      loopless := ⟨by
        intro i
        cases i using Fin.cases with
        | zero => exact fun h => h
        | succ i => exact F.loopless.irrefl i⟩ }
  let L : Fin 21 → Finset (Fin 7) := Fin.cases univ A
  refine ⟨G,L,?_,?_,?_,rfl,fun _ => rfl⟩
  · intro C hc
    obtain ⟨x,y,z,xy,xz,yz,_⟩ := is3Clique_iff.mp hc
    cases x using Fin.cases with
    | zero => exact xy
    | succ x =>
      cases y using Fin.cases with
      | zero => exact xy
      | succ y =>
        cases z using Fin.cases with
        | zero => exact xz
        | succ z => exact tri {x,y,z} (is3Clique_triple_iff.mpr ⟨xy,xz,yz⟩)
  · intro i j e
    cases i using Fin.cases with
    | zero => exact False.elim e
    | succ i =>
      cases j using Fin.cases with
      | zero => exact False.elim e
      | succ j => exact apart i j e
  intro I free
  let J := univ.filter (fun j : Fin 20 => j.succ ∈ I)
  have memJ (j : Fin 20) : j ∈ J ↔ j.succ ∈ I := by simp [J]
  have independent : Fᶜ.IsClique J := by
    intro x hx y hy ne
    exact ⟨ne,(free ((memJ x).mp hx) ((memJ y).mp hy) (fun e => ne (Fin.succ_inj.mp e))).2⟩
  let s : Fin 20 ↪ Fin 21 := ⟨Fin.succ,fun _ _ eq => Fin.succ_inj.mp eq⟩
  have memMap (j : Fin 20) : j.succ ∈ J.map s ↔ j.succ ∈ I := by
    change s j ∈ J.map s ↔ _
    rw [mem_map']
    exact memJ j
  have missing : (0 : Fin 21) ∉ J.map s := by
    intro h
    obtain ⟨j,_,eq⟩ := mem_map.mp h
    exact Fin.succ_ne_zero j eq
  by_cases hzero : (0 : Fin 21) ∈ I
  · have eq : I = insert 0 (J.map s) := by
      ext i
      refine Fin.cases (by simp [hzero]) (fun j => ?_) i
      simpa only [mem_insert,Fin.succ_ne_zero,false_or] using (memMap j).symm
    have big : (univ : Finset (Fin 7)) ⊆ I.biUnion L := by
      intro y _
      exact mem_biUnion.mpr ⟨0,hzero,show y ∈ (univ : Finset (Fin 7)) from mem_univ y⟩
    have le := (hall J independent).trans (card_le_univ _)
    rw [Fintype.card_fin] at le
    have ne : J.card ≠ 7 := fun h => noSeven J ⟨independent,h⟩
    apply le_trans _ (card_le_card big)
    rw [eq,card_insert_of_notMem missing,card_map,card_univ,Fintype.card_fin]
    omega
  · have eq : I = J.map s := by
      ext i
      exact Fin.cases (iff_of_false hzero missing) (fun j => (memMap j).symm) i
    have sub : J.biUnion A ⊆ I.biUnion L := by
      intro y hy
      obtain ⟨j,hj,hy⟩ := mem_biUnion.mp hy
      exact mem_biUnion.mpr ⟨j.succ,(memJ j).mp hj,hy⟩
    have count : I.card = J.card := by rw [eq,card_map]
    exact count.trans_le ((hall J independent).trans (card_le_card sub))

end LocalLift
end

section
open Finset
namespace SixShape

/- Four doubletons using all six designated labels. The exhaustive
table either identifies a missing label or supplies a relabeling.
The possible graphs are a claw and an edge, a four-vertex path
and an edge, and two three-vertex paths. -/
set_option maxRecDepth 72000 in
set_option maxHeartbeats 80000000 in
private theorem good :
  let U : Finset (Fin 7) := {0,1,2,3,4,5}
  let edges : List (Finset (Fin 7)) :=
    [{0,1},{0,2},{0,3},{0,4},{0,5},{1,2},{1,3},{1,4},{1,5},{2,3},{2,4},{2,5},{3,4},{3,5},{4,5}]
  let ws : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,1591891,0,1590099,1587530,0,1579347,0,1591114,0,1592010,0,0,0,0,1589931,1587306,0,
    1585962,1704605,0,1579354,1589994,1704661,1590890,1705557,0,0,0,0,0,1587530,0,0,0,1579179,
    0,1590890,1579242,1590106,1704605,1587306,1578794,0,1708189,0,1716309,0,0,0,0,1591114,0,0,
    0,0,1591898,1705613,1716365,0,1578283,1578794,1585962,0,0,1591898,0,1589994,1705053,0,1579242,0,
    1712221,0,1709085,0,0,1592010,0,0,0,0,1590106,1705165,0,0,1717261,0,1579354,0,
    1712333,0,1713677,0,0,1709253,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,1589917,1587285,0,1585941,1704619,0,
    1579347,1589973,1704682,1590869,1705578,0,0,0,0,1585829,1704787,0,1706579,0,0,1608019,1705802,0,
    1706698,0,0,0,0,0,0,1673546,0,0,0,1579179,1589917,1704794,1607851,1705578,0,1673322,
    1607466,1622173,0,1687637,0,0,0,0,1590925,1706586,1687693,0,0,0,1705802,0,0,0,
    1578283,1606955,1671978,0,1590365,1704682,0,1706586,0,0,1607914,1654877,0,1623069,0,0,1590477,1704794,
    0,0,1688589,0,1706698,0,0,0,0,0,1608026,1654989,0,1656333,0,0,1623237,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,1587537,0,0,0,0,0,1673553,0,0,0,0,1587369,1673385,1724499,0,0,
    0,1586473,1672489,0,0,1724947,0,0,1725059,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,1579165,0,1590869,1579221,
    1590099,1704619,1587285,1578773,0,1708203,0,1716330,0,0,0,1579165,1589931,1704787,1607837,1705557,0,1673301,
    1607445,1622187,0,1687658,0,0,0,0,1587341,1673357,1724506,0,0,0,1578661,0,1708371,1607333,
    1622355,0,1724618,1724499,0,0,0,0,0,0,0,0,1687882,0,0,0,0,1716554,
    0,0,0,1581867,1639211,1614123,1583197,0,1708266,1640541,1622250,0,1615901,1724506,0,0,0,0,
    1583309,0,1708378,0,1681421,0,1640653,1622362,0,1652749,0,0,1616069,1724618,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,1591121,0,0,0,0,1590953,1706579,1687721,0,0,0,0,0,1687889,
    0,0,0,1582889,0,1679657,0,1710611,0,0,1710723,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,1591891,1705641,1716393,0,0,0,
    1705809,0,0,0,0,0,0,1716561,0,0,0,0,1640233,1650985,0,1624595,0,0,
    1624707,0,0,0,0,0,0,0,0,0,0,0,1615656,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1578269,1578773,1585941,
    0,0,1591891,0,1589973,1705067,0,1579221,0,1712235,0,1709099,1578269,1606941,1671957,0,1590379,1704661,
    0,1706579,0,0,1607893,1654891,0,1623083,0,0,1586445,1672461,0,0,1724954,1581853,1639197,1614109,
    1583211,0,1708245,1640555,1622229,0,1615915,1724499,0,0,0,0,1582861,0,1679629,0,1710618,0,
    1640205,1650957,0,1624602,0,0,1615621,1578213,1606885,1614053,0,0,1624595,0,1710611,0,0,1724947,
    0,0,0,0,0,0,1690122,0,0,0,0,1718794,0,0,0,0,0,1725962,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,1592017,0,0,0,0,1590505,1704787,0,0,1688617,0,1583337,
    0,1708371,0,1681449,0,0,1709379,0,0,1690129,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,1590099,1705193,0,0,
    1717289,0,1706705,0,0,0,0,0,1640681,1622355,0,1652777,0,0,1623363,0,0,1718801,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1616104,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,1579347,0,1712361,0,
    1713705,0,1608019,1655017,0,1656361,0,0,1616195,1724625,0,0,0,0,0,0,0,1725969,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1623272,0,0,
    0,0,0,0,0,0,1709288,0,0,0,0,0,1578213,1578661,1585829,1578213,1606885,1671845,
    0,1586277,1672293,1581797,1639141,1614053,1582693,0,1679461,1640037,1650789,0,1615397,0,0,0,0,0,
    1591947,0,1590603,1704605,0,1583435,0,1708189,0,1709085,0,0,0,0,1589917,1705291,0,1706635,
    0,0,1640779,1622173,0,1623069,0,0,0,0,0,0,1616195,0,0,0,1579165,0,
    1712459,1607837,1655115,0,1615901,1724555,0,0,0,0,0,0,0,0,1623363,0,0,0,
    0,1709379,0,0,0,1578269,1606941,1614109,0,0,1657355,0,1714699,0,0,1725451,0,0,
    0,0,0,0,1624707,0,0,0,0,1710723,0,0,0,0,0,1725059,0,0,
    0,0,0,0,0,0,0,0,0,0,1591961,0,1590617,1704619,0,1583449,0,1708203,
    0,1709099,0,0,0,0,0,0,0,0,0,0,0,1681729,0,0,0,0,
    0,1688897,0,0,0,0,0,1690241,0,0,0,0,0,0,0,0,0,0,
    1589931,1705305,0,1706649,0,0,1640793,1622187,0,1623083,0,0,0,0,0,0,1653057,0,
    0,0,0,0,0,0,0,0,0,1717569,0,0,0,0,0,1718913,0,0,
    0,0,0,0,0,0,0,0,0,0,1616216,0,0,0,0,0,0,0,
    1579179,0,1712473,1607851,1655129,0,1615915,1724569,0,0,0,0,0,0,0,0,1656641,0,
    0,0,0,1713985,0,0,0,0,0,0,0,0,0,0,0,1726081,0,0,
    0,0,0,0,0,0,0,0,0,0,1623384,0,0,0,0,0,0,0,
    0,1709400,0,0,0,0,0,0,0,1578283,1606955,1614123,0,0,1657369,0,1714713,0,
    0,1725465,0,0,0,0,0,0,1657537,0,0,0,0,1714881,0,0,0,0,
    0,1725633,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,1624728,0,0,0,0,0,0,0,0,1710744,0,0,0,0,0,0,
    0,0,0,1725080,0,0,0,0,0,0,0,0,0,0,0 ]
  let table := (edges.sublistsLen 4).zip ws
  let decode (w : ℕ) (i : Fin 7) : Fin 7 :=
    ⟨((w >>> (3*i.val)) % 8) % 7,Nat.mod_lt _ (by decide)⟩
  let check (Q : Finset (Finset (Fin 7))) (w : ℕ) : Bool :=
    if w = 0 then decide (Q.biUnion (fun p => p) ≠ U)
    else decide (((univ : Finset (Fin 7)).image (decode w)).card =
        (univ : Finset (Fin 7)).card ∧
      (Q.image (fun p => p.image (decode w)) = ({{0,1},{0,2},{0,3},{4,5}} : Finset (Finset (Fin 7))) ∨
       Q.image (fun p => p.image (decode w)) = ({{0,1},{0,2},{1,3},{4,5}} : Finset (Finset (Fin 7))) ∨
       Q.image (fun p => p.image (decode w)) = ({{0,1},{0,2},{3,4},{3,5}} : Finset (Finset (Fin 7)))))
  table.all (fun r => check r.1.toFinset r.2) = true := by
  decide +kernel

set_option maxRecDepth 72000 in
set_option maxHeartbeats 80000000 in
theorem fixed (P : Finset (Finset (Fin 7))) :
    let U : Finset (Fin 7) := {0,1,2,3,4,5}
    P ∈ (U.powersetCard 2).powersetCard 4 →
    P.biUnion (fun p => p) = U →
    ∃ σ : Equiv.Perm (Fin 7),
      let R := P.image (fun p => p.map σ.toEmbedding)
      R = {{0,1},{0,2},{0,3},{4,5}} ∨
      R = {{0,1},{0,2},{1,3},{4,5}} ∨
      R = {{0,1},{0,2},{3,4},{3,5}} := by
  intro U inside span
  let edges : List (Finset (Fin 7)) :=
    [{0,1},{0,2},{0,3},{0,4},{0,5},{1,2},{1,3},{1,4},{1,5},{2,3},{2,4},{2,5},{3,4},{3,5},{4,5}]
  let ws : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,1591891,0,1590099,1587530,0,1579347,0,1591114,0,1592010,0,0,0,0,1589931,1587306,0,
    1585962,1704605,0,1579354,1589994,1704661,1590890,1705557,0,0,0,0,0,1587530,0,0,0,1579179,
    0,1590890,1579242,1590106,1704605,1587306,1578794,0,1708189,0,1716309,0,0,0,0,1591114,0,0,
    0,0,1591898,1705613,1716365,0,1578283,1578794,1585962,0,0,1591898,0,1589994,1705053,0,1579242,0,
    1712221,0,1709085,0,0,1592010,0,0,0,0,1590106,1705165,0,0,1717261,0,1579354,0,
    1712333,0,1713677,0,0,1709253,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,1589917,1587285,0,1585941,1704619,0,
    1579347,1589973,1704682,1590869,1705578,0,0,0,0,1585829,1704787,0,1706579,0,0,1608019,1705802,0,
    1706698,0,0,0,0,0,0,1673546,0,0,0,1579179,1589917,1704794,1607851,1705578,0,1673322,
    1607466,1622173,0,1687637,0,0,0,0,1590925,1706586,1687693,0,0,0,1705802,0,0,0,
    1578283,1606955,1671978,0,1590365,1704682,0,1706586,0,0,1607914,1654877,0,1623069,0,0,1590477,1704794,
    0,0,1688589,0,1706698,0,0,0,0,0,1608026,1654989,0,1656333,0,0,1623237,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,1587537,0,0,0,0,0,1673553,0,0,0,0,1587369,1673385,1724499,0,0,
    0,1586473,1672489,0,0,1724947,0,0,1725059,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,1579165,0,1590869,1579221,
    1590099,1704619,1587285,1578773,0,1708203,0,1716330,0,0,0,1579165,1589931,1704787,1607837,1705557,0,1673301,
    1607445,1622187,0,1687658,0,0,0,0,1587341,1673357,1724506,0,0,0,1578661,0,1708371,1607333,
    1622355,0,1724618,1724499,0,0,0,0,0,0,0,0,1687882,0,0,0,0,1716554,
    0,0,0,1581867,1639211,1614123,1583197,0,1708266,1640541,1622250,0,1615901,1724506,0,0,0,0,
    1583309,0,1708378,0,1681421,0,1640653,1622362,0,1652749,0,0,1616069,1724618,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,1591121,0,0,0,0,1590953,1706579,1687721,0,0,0,0,0,1687889,
    0,0,0,1582889,0,1679657,0,1710611,0,0,1710723,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,1591891,1705641,1716393,0,0,0,
    1705809,0,0,0,0,0,0,1716561,0,0,0,0,1640233,1650985,0,1624595,0,0,
    1624707,0,0,0,0,0,0,0,0,0,0,0,1615656,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1578269,1578773,1585941,
    0,0,1591891,0,1589973,1705067,0,1579221,0,1712235,0,1709099,1578269,1606941,1671957,0,1590379,1704661,
    0,1706579,0,0,1607893,1654891,0,1623083,0,0,1586445,1672461,0,0,1724954,1581853,1639197,1614109,
    1583211,0,1708245,1640555,1622229,0,1615915,1724499,0,0,0,0,1582861,0,1679629,0,1710618,0,
    1640205,1650957,0,1624602,0,0,1615621,1578213,1606885,1614053,0,0,1624595,0,1710611,0,0,1724947,
    0,0,0,0,0,0,1690122,0,0,0,0,1718794,0,0,0,0,0,1725962,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,1592017,0,0,0,0,1590505,1704787,0,0,1688617,0,1583337,
    0,1708371,0,1681449,0,0,1709379,0,0,1690129,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,1590099,1705193,0,0,
    1717289,0,1706705,0,0,0,0,0,1640681,1622355,0,1652777,0,0,1623363,0,0,1718801,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1616104,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,1579347,0,1712361,0,
    1713705,0,1608019,1655017,0,1656361,0,0,1616195,1724625,0,0,0,0,0,0,0,1725969,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1623272,0,0,
    0,0,0,0,0,0,1709288,0,0,0,0,0,1578213,1578661,1585829,1578213,1606885,1671845,
    0,1586277,1672293,1581797,1639141,1614053,1582693,0,1679461,1640037,1650789,0,1615397,0,0,0,0,0,
    1591947,0,1590603,1704605,0,1583435,0,1708189,0,1709085,0,0,0,0,1589917,1705291,0,1706635,
    0,0,1640779,1622173,0,1623069,0,0,0,0,0,0,1616195,0,0,0,1579165,0,
    1712459,1607837,1655115,0,1615901,1724555,0,0,0,0,0,0,0,0,1623363,0,0,0,
    0,1709379,0,0,0,1578269,1606941,1614109,0,0,1657355,0,1714699,0,0,1725451,0,0,
    0,0,0,0,1624707,0,0,0,0,1710723,0,0,0,0,0,1725059,0,0,
    0,0,0,0,0,0,0,0,0,0,1591961,0,1590617,1704619,0,1583449,0,1708203,
    0,1709099,0,0,0,0,0,0,0,0,0,0,0,1681729,0,0,0,0,
    0,1688897,0,0,0,0,0,1690241,0,0,0,0,0,0,0,0,0,0,
    1589931,1705305,0,1706649,0,0,1640793,1622187,0,1623083,0,0,0,0,0,0,1653057,0,
    0,0,0,0,0,0,0,0,0,1717569,0,0,0,0,0,1718913,0,0,
    0,0,0,0,0,0,0,0,0,0,1616216,0,0,0,0,0,0,0,
    1579179,0,1712473,1607851,1655129,0,1615915,1724569,0,0,0,0,0,0,0,0,1656641,0,
    0,0,0,1713985,0,0,0,0,0,0,0,0,0,0,0,1726081,0,0,
    0,0,0,0,0,0,0,0,0,0,1623384,0,0,0,0,0,0,0,
    0,1709400,0,0,0,0,0,0,0,1578283,1606955,1614123,0,0,1657369,0,1714713,0,
    0,1725465,0,0,0,0,0,0,1657537,0,0,0,0,1714881,0,0,0,0,
    0,1725633,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,1624728,0,0,0,0,0,0,0,0,1710744,0,0,0,0,0,0,
    0,0,0,1725080,0,0,0,0,0,0,0,0,0,0,0 ]
  let table := (edges.sublistsLen 4).zip ws
  let decode (w : ℕ) (i : Fin 7) : Fin 7 :=
    ⟨((w >>> (3*i.val)) % 8) % 7,Nat.mod_lt _ (by decide)⟩
  let check (Q : Finset (Finset (Fin 7))) (w : ℕ) : Bool :=
    if w = 0 then decide (Q.biUnion (fun p => p) ≠ U)
    else decide (((univ : Finset (Fin 7)).image (decode w)).card =
        (univ : Finset (Fin 7)).card ∧
      (Q.image (fun p => p.image (decode w)) = ({{0,1},{0,2},{0,3},{4,5}} : Finset (Finset (Fin 7))) ∨
       Q.image (fun p => p.image (decode w)) = ({{0,1},{0,2},{1,3},{4,5}} : Finset (Finset (Fin 7))) ∨
       Q.image (fun p => p.image (decode w)) = ({{0,1},{0,2},{3,4},{3,5}} : Finset (Finset (Fin 7)))))
  have allEdges : edges.toFinset = U.powersetCard 2 := by
    dsimp only [edges,U]
    decide +kernel
  obtain ⟨sub,four⟩ := mem_powersetCard.mp inside
  rw [← allEdges] at sub
  let xs := edges.filter fun e => decide (e ∈ P)
  have selected : xs.toFinset = P := by
    ext e
    simp only [xs,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨List.mem_toFinset.mp (sub h),h⟩⟩
  have nd : edges.Nodup := by dsimp only [edges]; decide +kernel
  have unique : xs.Nodup := nd.filter _
  have len : xs.length = 4 := by
    rw [← List.toFinset_card_of_nodup unique,selected,four]
  have found : xs ∈ edges.sublistsLen 4 := List.mem_sublistsLen.mpr ⟨List.filter_sublist,len⟩
  have cover : table.map Prod.fst = edges.sublistsLen 4 := by
    apply List.map_fst_zip
    rw [List.length_sublistsLen]
    dsimp only [edges,ws]
    decide +kernel
  have valid : table.all (fun r => check r.1.toFinset r.2) = true := good
  rw [← cover] at found
  obtain ⟨⟨ys,w⟩,mem,eq⟩ := List.mem_map.mp found
  change ys = xs at eq
  subst ys
  have ok : check xs.toFinset w = true := List.all_eq_true.mp valid (xs,w) mem
  rw [selected] at ok
  unfold check at ok
  split at ok
  · exact False.elim ((of_decide_eq_true ok) span)
  obtain ⟨inj,hit⟩ := of_decide_eq_true ok
  rw [card_image_iff] at inj
  have f : Function.Injective (decode w) := fun {i j} eq =>
    inj (mem_univ i) (mem_univ j) eq
  let σ := Equiv.ofBijective (decode w)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨f,rfl⟩)
  refine ⟨σ,?_⟩
  simp only [map_eq_image]
  exact hit

end SixShape
end

section
open Finset SimpleGraph CountFive
namespace LocalTransfer

theorem lift_family (F : SimpleGraph (Fin 20)) (B : Fin 20 → Finset (Fin 7)) (x : Fin 7 → Fin 20)
    (tri : F.CliqueFree 3) (noSeven : Fᶜ.CliqueFree 7)
    (apart : ∀ i j, F.Adj i j → Disjoint (B i) (B j))
    (hall : ∀ I : Finset (Fin 20), Fᶜ.IsClique I → I.card ≤ (I.biUnion B).card)
    (single : ∀ a, B (x a) = {a}) (σ : Equiv.Perm (Fin 7)) :
    let P := (univ.filter fun i => (B i).card = 2).image B
    let T := (univ.filter fun i => (B i).card = 3).image B
    ∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
    (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
    (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
    (∀ r ∈ insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪ (P.image fun p => p.map σ.toEmbedding) ∪
      (T.image fun t => t.map σ.toEmbedding)), ∃ i, L i = r) := by
  intro P T
  obtain ⟨G,M,gtri,dis,ih,zero,row⟩ := LocalLift.lift F B tri noSeven apart hall
  let L : Fin 21 → Finset (Fin 7) := fun i => (M i).map σ.toEmbedding
  refine ⟨G,L,gtri,?_,?_,?_⟩
  · exact fun i j e => (disjoint_map _).mpr (dis i j e)
  · intro I hi
    have inclusion : (I.biUnion M).map σ.toEmbedding ⊆ I.biUnion L := by
      intro b hb
      obtain ⟨a,ha,ab⟩ := mem_map.mp hb
      obtain ⟨i,hI,hit⟩ := mem_biUnion.mp ha
      exact mem_biUnion.mpr ⟨i,hI,mem_map.mpr ⟨a,hit,ab⟩⟩
    have h := card_le_card inclusion
    rw [card_map] at h
    exact (ih I hi).trans h
  · intro r hr
    rcases mem_insert.mp hr with rfl|rest
    · refine ⟨0,?_⟩
      change (M 0).map σ.toEmbedding = univ
      rw [zero]
      exact eq_of_subset_of_card_le (subset_univ _) (le_of_eq (by rw [card_map]))
    rcases mem_union.mp rest with left|right
    · rcases mem_union.mp left with sing|pair
      · obtain ⟨a,_,rfl⟩ := mem_image.mp sing
        refine ⟨(x (σ.symm a)).succ,?_⟩
        change (M (x (σ.symm a)).succ).map σ.toEmbedding = {a}
        simp [row,single]
      · obtain ⟨p,hp,rfl⟩ := mem_image.mp pair
        obtain ⟨i,_,rfl⟩ := mem_image.mp hp
        exact ⟨i.succ,by dsimp only [L]; rw [row]⟩
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp right
      obtain ⟨i,_,rfl⟩ := mem_image.mp ht
      exact ⟨i.succ,by dsimp only [L]; rw [row]⟩

theorem convert_family (F : SimpleGraph (Fin 20)) (B : Fin 20 → Finset (Fin 7)) (x : Fin 7 → Fin 20)
    (tri : F.CliqueFree 3) (noSeven : Fᶜ.CliqueFree 7)
    (apart : ∀ i j, F.Adj i j → Disjoint (B i) (B j))
    (hall : ∀ I : Finset (Fin 20), Fᶜ.IsClique I → I.card ≤ (I.biUnion B).card)
    (single : ∀ a, B (x a) = {a})
    (few : ∀ z, (B z).card = 3 → (univ.filter (fun i => (B i).card = 2 ∧ B i ⊆ B z)).card ≤ 1)
    (σ : Equiv.Perm (Fin 7)) (Q : Finset (Finset (Fin 7))) :
    let P := (univ.filter fun i => (B i).card = 2).image B
    let T := (univ.filter fun i => (B i).card = 3).image B
    P.image (fun p => p.map σ.toEmbedding) = Q → T.card = 9 →
    (∀ a, (P.filter (fun p => a ∈ p)).card + (T.filter (fun t => a ∈ t)).card = 5) →
    ∃ V : Finset (Finset (Fin 7)), V.card = 9 ∧ (∀ t ∈ V, t.card = 3) ∧
      (∀ a, (Q.filter (fun p => a ∈ p)).card + (V.filter (fun t => a ∈ t)).card = 5) ∧
      (∀ t ∈ V, (Q.filter (fun p => p ⊆ t)).card ≤ 1) ∧
      (∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
    (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
    (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
    (∀ r ∈ insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪ Q ∪ V), ∃ i, L i = r)) := by
  intro P T base nine balance
  subst Q
  let V := T.image fun t => t.map σ.toEmbedding
  have cover := lift_family F B x tri noSeven apart hall single σ
  refine ⟨V,(card_image_of_injective _ (Finset.map_injective σ.toEmbedding)).trans nine,
    ?_,?_,?_,cover⟩
  · intro t ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    rw [card_map]
    exact (mem_filter.mp hi).2
  · intro a
    unfold V
    rw [transport P,transport T]
    exact balance (σ.symm a)
  · intro t ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    rw [filter_image,card_image_of_injective _ (Finset.map_injective σ.toEmbedding)]
    simp only [map_subset_map]
    change (((univ.filter (fun i => (B i).card = 2)).image B).filter (fun p => p ⊆ B i)).card ≤ 1
    rw [filter_image,filter_filter]
    exact card_image_le.trans (few i (mem_filter.mp hi).2)

end LocalTransfer
end

open CountFive LocalTransfer

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → H3 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1.H3 := by
  intro first second third F B x tri noSeven _sz apart hall _degree _inj
    single _links few P T four nine balance span
  have pairs (p) (hp : p ∈ P) : p.card = 2 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp hi).2
  let U : Finset (Fin 7) := {0,1,2,3,4,5}
  obtain ⟨σ,labels⟩ := Equiv.Perm.exists_map_finset_eq (P.biUnion fun p => p) U
    (span.trans (by decide +kernel))
  let Q := P.image (fun p => p.map σ.toEmbedding)
  have same : Q.biUnion (fun p => p) = U := (CountFive.support P σ).trans labels
  have sub : Q ⊆ U.powersetCard 2 := by
    intro q hq
    have inside : q ⊆ U := by
      rw [← same]
      exact fun _ hit => mem_biUnion.mpr ⟨q,hq,hit⟩
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    exact mem_powersetCard.mpr ⟨inside,(card_map _).trans (pairs p hp)⟩
  have count : Q.card = 4 :=
    (card_image_of_injective _ (Finset.map_injective σ.toEmbedding)).trans four
  obtain ⟨τ,shape⟩ := SixShape.fixed Q (mem_powersetCard.mpr ⟨sub,count⟩) same
  have composed : P.image (fun p => p.map (σ.trans τ).toEmbedding) =
      Q.image (fun p => p.map τ.toEmbedding) := by
    unfold Q
    conv_rhs => rw [image_image]
    apply image_congr
    intro p _
    simp only [Function.comp_apply,Finset.map_map]
    rfl
  obtain ⟨V,card,size,col,fewT,witness⟩ := convert_family F B x tri noSeven apart hall
    single few (σ.trans τ) _ composed nine balance
  rcases shape with a | b | c
  · rw [a] at col fewT witness
    exact first V card size col fewT witness
  · rw [b] at col fewT witness
    exact second V card size col fewT witness
  · rw [c] at col fewT witness
    exact third V card size col fewT witness

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1
