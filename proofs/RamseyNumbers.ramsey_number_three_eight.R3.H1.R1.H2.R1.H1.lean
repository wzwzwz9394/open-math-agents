import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H2_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Bits
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Option
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

-- Credit: @lfzax
/- The bound R(3,7) ≤ 23 suffices for this step.
A counterexample has minimum degree five or six. In the first case a
17-vertex census and a neighbourhood search give a contradiction.
In a regular graph, distinguish maximum codegree ≤ 2, = 3 and ≥ 4.
The middle case reduces to 31 graphs on sixteen vertices. Both finite
searches start from the same checked census on twelve vertices.
All graph data and exclusion checks are certified within Lean. -/


/- Follow the six-label construction of @kimihiro64, #294906. After deleting T
there are at least seventeen original vertices. The other six vertices
represent the available labels. Any independent seven-set gives a deficit.
The lower bound on the minimum degree uses the elementary R(3,6) proof from
#372602, following M. Kejriwal, Small Ramsey numbers in Lean, section 4.2
(arXiv:2612.04412), a variant of Cariolaro's argument. -/
namespace RamseyBound23
open SimpleGraph Finset
open scoped Classical

namespace RamseyBridge23
open SimpleGraph Finset
open scoped Classical

-- Keep exactly the vertices outside T and the six labels other than d.
-- An independent seven-set can use only labels missed by its left part.
theorem bridge
    (bound : ∀ (V : Type) [Fintype V], 23 ≤ Fintype.card V →
      ∀ G : SimpleGraph V, G.CliqueFree 3 → ∃ I, Gᶜ.IsNClique 7 I) :
    ∀ (F : SimpleGraph (Fin 20)) (C : Fin 20 → Finset (Fin 7))
    (d : Fin 7) (T : Finset (Fin 20)),
    F.CliqueFree 3 → T.card ≤ 3 → (∀ i, d ∉ C i) →
    (∀ i j, F.Adj i j → Disjoint (C i) (C j)) →
    ∃ J : Finset (Fin 20), Fᶜ.IsClique J ∧ Disjoint J T ∧
      (J.biUnion C).card < J.card := by
  intro F C d T tri size miss sep
  let A := Tᶜ
  let B := ({d} : Finset (Fin 7))ᶜ
  let e : ↥A ↪ Fin 20 := ⟨Subtype.val, Subtype.val_injective⟩
  let f : ↥B ↪ Fin 7 := ⟨Subtype.val, Subtype.val_injective⟩
  let R : (↥A ⊕ ↥B) → (↥A ⊕ ↥B) → Prop
    | .inl i, .inl j => F.Adj (e i) (e j)
    | .inl i, .inr b => f b ∈ C (e i)
    | .inr a, .inl j => f a ∈ C (e j)
    | .inr _, .inr _ => False
  let G : SimpleGraph (↥A ⊕ ↥B) :=
    { Adj := R
      symm := ⟨by
        rintro (i | a) (j | b) h
        · exact F.adj_symm h
        · exact h
        · exact h
        · exact h⟩
      loopless := ⟨by
        rintro (i | a) h
        · exact F.loopless.irrefl (e i) h
        · exact h⟩ }
  have enough : 23 ≤ Fintype.card (↥A ⊕ ↥B) := by
    simp [Fintype.card_sum, A, B]
    omega
  have free : G.CliqueFree 3 := by
    intro S h
    obtain ⟨x, y, z, xy, xz, yz, _⟩ := is3Clique_iff.mp h
    rcases x with i | a <;> rcases y with j | b <;> rcases z with k | c
    · exact tri {e i, e j, e k} (is3Clique_triple_iff.mpr ⟨xy, xz, yz⟩)
    · exact Finset.disjoint_left.mp (sep (e i) (e j) xy) (show f c ∈ C (e i) from xz) yz
    · exact Finset.disjoint_left.mp (sep (e i) (e k) xz) (show f b ∈ C (e i) from xy) yz
    · exact yz
    · exact Finset.disjoint_left.mp (sep (e j) (e k) yz) (show f a ∈ C (e j) from xy) xz
    · exact xz
    · exact xy
    · exact xy
  obtain ⟨s, hs⟩ := bound _ enough G free
  have absent {x y} (hx : x ∈ s) (hy : y ∈ s) (ne : x ≠ y) : ¬ G.Adj x y :=
    ((G.compl_adj _ _).mp (hs.isClique hx hy ne)).2
  refine ⟨s.toLeft.map e, ?_, ?_, ?_⟩
  · intro x hx y hy ne
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
    refine (F.compl_adj _ _).mpr ⟨ne, ?_⟩
    exact absent (mem_toLeft.mp hi) (mem_toLeft.mp hj)
      (fun eq => ne (congrArg e (Sum.inl.inj eq)))
  · apply Finset.disjoint_left.mpr
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact mem_compl.mp i.property
  · let U := (s.toLeft.map e).biUnion C
    have dis : Disjoint U (s.toRight.map f) := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      obtain ⟨x, hx, hax⟩ := mem_biUnion.mp ha
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hb
      exact absent (mem_toLeft.mp hi) (mem_toRight.mp hj) (by simp) hax
    have omitted : d ∉ U ∪ s.toRight.map f := by
      intro hd
      rcases mem_union.mp hd with h | h
      · obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
        exact miss i hi
      · obtain ⟨j, _, hj⟩ := mem_map.mp h
        exact mem_compl.mp j.property (mem_singleton.mpr hj)
    have cap := (insert d (U ∪ s.toRight.map f)).card_le_univ
    rw [card_insert_of_notMem omitted, card_union_of_disjoint dis, card_map, Fintype.card_fin] at cap
    have total : s.toLeft.card + s.toRight.card = 7 :=
      card_toLeft_add_card_toRight.trans hs.card_eq
    change U.card < (s.toLeft.map e).card
    rw [card_map]
    omega

end RamseyBridge23

section

/- Elementary upper bounds R(3,3) ≤ 6, R(3,4) ≤ 9 and R(3,5) ≤ 14. -/

namespace RamseySmall

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {k : ℕ}

-- An independent k-set among the non-neighbours extends by the deleted vertex.
theorem peel (G : SimpleGraph V) (h3 : G.CliqueFree 3)
    (hk : Gᶜ.CliqueFree (k + 1)) (v : V) :
    (G.induce (Gᶜ.neighborSet v)).CliqueFree 3 ∧
    (G.induce (Gᶜ.neighborSet v))ᶜ.CliqueFree k := by
  have eq : (G.induce (Gᶜ.neighborSet v))ᶜ = Gᶜ.induce (Gᶜ.neighborSet v) := by
    ext x y
    change (x ≠ y ∧ ¬G.Adj x.val y.val) ↔ (x.val ≠ y.val ∧ ¬G.Adj x.val y.val)
    exact ⟨fun h => ⟨fun e => h.1 (Subtype.ext e), h.2⟩,
      fun h => ⟨fun e => h.1 (congrArg Subtype.val e), h.2⟩⟩
  rw [eq, cliqueFree_induce_iff, cliqueFree_induce_iff]
  refine ⟨h3.cliqueFreeOn, ?_⟩
  intro t ht hc
  exact hk (insert v t) (hc.insert (fun _ hb => ht hb))

variable [Fintype V]

-- In a triangle-free graph every open neighbourhood is independent.
theorem degree_lt (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : G.CliqueFree 3) (hk : Gᶜ.CliqueFree k) (v : V) : G.degree v < k := by
  have independent : Gᶜ.IsClique (G.neighborFinset v) := by
    rw [G.coe_neighborFinset, G.isClique_compl]
    exact G.isIndepSet_neighborSet_of_triangleFree h3 v
  exact lt_of_not_ge fun h => hk.mono h (G.neighborFinset v) ⟨independent, rfl⟩

theorem r33_card (G : SimpleGraph V) (h3 : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 3) :
    Fintype.card V ≤ 5 := by
  by_contra! many
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  have lo := degree_lt G h3 hc v
  have hi := degree_lt Gᶜ hc (by simpa using h3 : Gᶜᶜ.CliqueFree 3) v
  rw [G.degree_compl] at hi
  omega

theorem r34_card (G : SimpleGraph V) (h3 : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 4) :
    Fintype.card V ≤ 8 := by
  by_contra! many
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  -- Equality would force a cubic graph on nine vertices.
  have forced (w : V) : G.degree w = 3 ∧ Fintype.card V = 9 := by
    have up := degree_lt G h3 hc w
    obtain ⟨ht, hi⟩ := peel G h3 hc w
    have rem := r33_card _ ht hi
    rw [Gᶜ.card_neighborSet_eq_degree, G.degree_compl] at rem
    omega
  have deg (w : V) : G.degree w = 3 := (forced w).1
  have handshake := G.sum_degrees_eq_twice_card_edges
  simp only [deg, sum_const, card_univ, nsmul_eq_mul, (forced v).2] at handshake
  omega

theorem r35_card (G : SimpleGraph V) (h3 : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 5) :
    Fintype.card V ≤ 13 := by
  by_contra! many
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  have up := degree_lt G h3 hc v
  obtain ⟨ht, hi⟩ := peel G h3 hc v
  have rem := r34_card _ ht hi
  rw [Gᶜ.card_neighborSet_eq_degree, G.degree_compl] at rem
  omega

theorem r35_of_card (G : SimpleGraph V) (card : 14 ≤ Fintype.card V)
    (h3 : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 5) : False :=
  (Nat.not_lt_of_ge (r35_card G h3 hc)) card

theorem r35 : ∀ G : SimpleGraph (Fin 14), G.CliqueFree 3 → Gᶜ.CliqueFree 5 → False :=
  fun G => r35_of_card G (by simp)

end RamseySmall

/- Constraints on a hypothetical (3,6)-graph of order 18.
    Mathematical reference: Mayank Kejriwal, Small Ramsey numbers in Lean,
    §4.2, steps 1–3, https://arxiv.org/abs/2612.04412. -/

namespace RamseySix
open SimpleGraph Finset
open scoped Classical

private theorem no_triangle (G : SimpleGraph (Fin 18)) (tri : G.CliqueFree 3)
    {u x y : Fin 18} (ux : G.Adj u x) (uy : G.Adj u y) :
    ¬ G.Adj x y :=
  fun xy => tri {u, x, y} (is3Clique_triple_iff.mpr ⟨ux, uy, xy⟩)

private theorem adjacent_disjoint (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) {x y : Fin 18} (xy : G.Adj x y) :
    Disjoint (G.neighborFinset x) (G.neighborFinset y) := by
  apply Finset.disjoint_left.mpr
  intro z hx hy
  exact no_triangle G tri xy ((G.mem_neighborFinset x z).mp hx)
    ((G.mem_neighborFinset y z).mp hy)


theorem degree_bounds (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (small : Gᶜ.CliqueFree 6) (v : Fin 18) : 4 ≤ G.degree v ∧ G.degree v ≤ 5 := by
  have up := RamseySmall.degree_lt G tri small v
  obtain ⟨ht, hi⟩ := RamseySmall.peel G tri small v
  have rem := RamseySmall.r35_card _ ht hi
  rw [Gᶜ.card_neighborSet_eq_degree, G.degree_compl, Fintype.card_fin] at rem
  omega

-- The vertices outside both closed neighbourhoods cannot contain an independent
-- four-set. Its union with the two centres would be an independent six-set.
theorem union_ge (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (small : Gᶜ.CliqueFree 6) {x y : Fin 18} (hne : x ≠ y) (hxy : ¬ G.Adj x y) :
    8 ≤ (G.neighborFinset x ∪ G.neighborFinset y).card := by
  let D := (({x, y} : Finset (Fin 18)) ∪ (G.neighborFinset x ∪ G.neighborFinset y))ᶜ
  let H := G.induce (D : Set (Fin 18))
  have ht : H.CliqueFree 3 := by
    unfold H
    rw [cliqueFree_induce_iff]
    exact tri.cliqueFreeOn
  have hi : Hᶜ.CliqueFree 4 := by
    have eq : Hᶜ = Gᶜ.induce (D : Set (Fin 18)) := by
      ext a b
      change (a ≠ b ∧ ¬G.Adj a.val b.val) ↔ (a.val ≠ b.val ∧ ¬G.Adj a.val b.val)
      exact ⟨fun h => ⟨fun e => h.1 (Subtype.ext e), h.2⟩,
        fun h => ⟨fun e => h.1 (congrArg Subtype.val e), h.2⟩⟩
    rw [eq, cliqueFree_induce_iff]
    intro S hS ind
    have outside (z : Fin 18) (hz : z ∈ S) : Gᶜ.Adj x z ∧ Gᶜ.Adj y z := by
      have hz' : z ∈ D := hS hz
      simp only [D, mem_compl, mem_union, mem_insert, mem_singleton,
        mem_neighborFinset, not_or] at hz'
      exact ⟨⟨Ne.symm hz'.1.1, hz'.2.1⟩, ⟨Ne.symm hz'.1.2, hz'.2.2⟩⟩
    have first := ind.insert (a := y) (fun z hz => (outside z hz).2)
    apply small (insert x (insert y S))
    apply first.insert
    intro z hz
    rcases mem_insert.mp hz with rfl | h
    · exact ⟨hne, hxy⟩
    · exact (outside z h).1
  have bound : D.card ≤ 8 := by
    rw [← Fintype.card_coe D]
    exact RamseySmall.r34_card H ht hi
  unfold D at bound
  rw [Finset.card_compl, Fintype.card_fin] at bound
  have cap := Finset.card_union_le ({x, y} : Finset (Fin 18))
    (G.neighborFinset x ∪ G.neighborFinset y)
  rw [show ({x, y} : Finset (Fin 18)).card = 2 by simp [hne]] at cap
  omega

private theorem overlap_bound (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (small : Gᶜ.CliqueFree 6) {x y : Fin 18} (hne : x ≠ y) (hxy : ¬ G.Adj x y) :
    (G.neighborFinset x ∩ G.neighborFinset y).card + 8 ≤ G.degree x + G.degree y := by
  have bound := union_ge G tri small hne hxy
  have eq := Finset.card_union_add_card_inter (G.neighborFinset x) (G.neighborFinset y)
  rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at eq
  omega

theorem common_le (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (small : Gᶜ.CliqueFree 6) {x y : Fin 18} (hne : x ≠ y) :
    (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 2 := by
  by_cases hxy : G.Adj x y
  · rw [Finset.disjoint_iff_inter_eq_empty.mp (adjacent_disjoint G tri hxy)]
    simp
  have bound := overlap_bound G tri small hne hxy
  have left := (degree_bounds G tri small x).2
  have right := (degree_bounds G tri small y).2
  omega

-- If v had degree four, the two open neighbourhoods of any incident edge,
-- after removing the endpoints, would be disjoint and have no cross edge.
theorem regular (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (small : Gᶜ.CliqueFree 6) : G.IsRegularOfDegree 5 := by
  intro v
  obtain ⟨lo, up⟩ := degree_bounds G tri small v
  by_contra bad
  have four : G.degree v = 4 := by omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp
    (show 0 < (G.neighborFinset v).card by rw [card_neighborFinset_eq_degree]; omega)
  have vu := (G.mem_neighborFinset v u).mp hu
  have hv := (G.mem_neighborFinset u v).mpr vu.symm
  let P := (G.neighborFinset v).erase u
  let Q := (G.neighborFinset u).erase v
  have cross (x : Fin 18) (hx : x ∈ P) (y : Fin 18) (hy : y ∈ Q) : ¬ G.Adj x y := by
    intro xy
    obtain ⟨xu, xv⟩ := Finset.mem_erase.mp hx
    obtain ⟨yv, yu⟩ := Finset.mem_erase.mp hy
    have uy := (G.mem_neighborFinset u y).mp yu
    have nonedge := no_triangle G tri vu.symm uy
    have bound := overlap_bound G tri small yv.symm nonedge
    have both : ({x, u} : Finset (Fin 18)) ⊆ G.neighborFinset v ∩ G.neighborFinset y := by
      apply insert_subset (mem_inter.mpr ⟨xv, (G.mem_neighborFinset y x).mpr xy.symm⟩)
      exact singleton_subset_iff.mpr (mem_inter.mpr ⟨hu, (G.mem_neighborFinset y u).mpr uy.symm⟩)
    have lower := Finset.card_le_card both
    rw [show ({x, u} : Finset (Fin 18)).card = 2 by simp [xu]] at lower
    have upper := (degree_bounds G tri small y).2
    omega
  have ind : Gᶜ.IsClique (P ∪ Q : Finset (Fin 18)) := by
    intro x hx y hy hne
    refine ⟨hne, ?_⟩
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact no_triangle G tri ((G.mem_neighborFinset v x).mp (mem_erase.mp hx).2)
        ((G.mem_neighborFinset v y).mp (mem_erase.mp hy).2)
    · exact cross x hx y hy
    · exact fun xy => cross y hy x hx xy.symm
    · exact no_triangle G tri ((G.mem_neighborFinset u x).mp (mem_erase.mp hx).2)
        ((G.mem_neighborFinset u y).mp (mem_erase.mp hy).2)
  have apart : Disjoint P Q := Finset.disjoint_of_subset_left (erase_subset _ _)
    (Finset.disjoint_of_subset_right (erase_subset _ _) (adjacent_disjoint G tri vu))
  have size : 6 ≤ (P ∪ Q).card := by
    rw [card_union_of_disjoint apart]
    unfold P Q
    rw [card_erase_of_mem hu, card_erase_of_mem hv, card_neighborFinset_eq_degree,
      card_neighborFinset_eq_degree]
    have minU := (degree_bounds G tri small u).1
    omega
  exact small.mono size (P ∪ Q) ⟨ind, rfl⟩

theorem common_pos (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (small : Gᶜ.CliqueFree 6) {x y : Fin 18} (hne : x ≠ y) (hxy : ¬ G.Adj x y) :
    1 ≤ (G.neighborFinset x ∩ G.neighborFinset y).card := by
  by_contra! h
  have apart : Disjoint (G.neighborFinset x) (G.neighborFinset y) :=
    Finset.disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  have ind : Gᶜ.IsNClique 5 (G.neighborFinset x) := by
    refine ⟨?_, regular G tri small x⟩
    rw [G.coe_neighborFinset, G.isClique_compl]
    exact G.isIndepSet_neighborSet_of_triangleFree tri x
  apply small (insert y (G.neighborFinset x))
  apply ind.insert
  intro z hz
  refine ⟨?_, fun yz => Finset.disjoint_left.mp apart hz ((G.mem_neighborFinset y z).mpr yz)⟩
  intro e
  have miss : Gᶜ.Adj x y := ⟨hne, hxy⟩
  exact miss.2 (e.symm ▸ (G.mem_neighborFinset x z).mp hz)

end RamseySix

/- Finite incidence argument for Step 4 on p. 6 of Kejriwal, arXiv:2612.04412. -/

namespace RamseySix
open Finset

theorem owners (P Q : Finset (Fin 18)) (B L : Fin 18 → Finset (Fin 18))
    (hp : P.card = 5) (hq : Q.card = 12)
    (hb : ∀ u ∈ P, B u ⊆ Q ∧ (B u).card = 4)
    (hl : ∀ x ∈ Q, L x ⊆ P ∧ (L x).card ≤ 2)
    (adj : ∀ u ∈ P, ∀ x ∈ Q, x ∈ B u ↔ u ∈ L x)
    (hne : ∀ x ∈ Q, (L x).Nonempty)
    (hall : ∀ u ∈ P, ∀ T ⊆ P, ((B u).filter (fun x => L x ⊆ T)).card ≤ T.card) :
    ∃ u ∈ P, ∃ w ∈ P, u ≠ w ∧ Disjoint (B u) (B w) ∧
      (∃ a ∈ B u, L a = {u}) ∧ (∃ b ∈ B w, L b = {w}) := by
  classical
  let own (u : Fin 18) := ∃ a ∈ B u, L a = {u}
  let owners := P.filter own
  let privatePts := Q.filter fun x => (L x).card = 1
  -- Count the same incidences by points and by blocks.
  have total : ∑ x ∈ Q, (L x).card = 20 := by
    have left (x : Fin 18) (hx : x ∈ Q) : L x = P.filter (fun u => x ∈ B u) := by
      ext u
      rw [mem_filter]
      exact ⟨fun h => ⟨(hl x hx).1 h, (adj u ((hl x hx).1 h) x hx).mpr h⟩,
        fun h => (adj u h.1 x hx).mp h.2⟩
    have right (u : Fin 18) (hu : u ∈ P) : Q.filter (fun x => x ∈ B u) = B u := by
      ext x
      rw [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨(hb u hu).1 h, h⟩⟩
    calc
      _ = ∑ x ∈ Q, (P.filter fun u => x ∈ B u).card :=
        sum_congr rfl fun x hx => congrArg Finset.card (left x hx)
      _ = ∑ u ∈ P, (Q.filter fun x => x ∈ B u).card := by
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
      _ = ∑ _u ∈ P, 4 := sum_congr rfl fun u hu => by rw [right u hu, (hb u hu).2]
      _ = 20 := by simp [hp]
  have four : 4 ≤ privatePts.card := by
    have bound : (∑ _x ∈ Q, 2) ≤
        ∑ x ∈ Q, ((L x).card + if (L x).card = 1 then 1 else 0) := by
      apply Finset.sum_le_sum
      intro x hx
      have pos := (hne x hx).card_pos
      split <;> omega
    rw [Finset.sum_add_distrib, total, ← Finset.card_filter, Finset.sum_const, hq] at bound
    change 24 ≤ 20 + privatePts.card at bound
    omega
  -- The singleton case of Hall gives at most one private point per owner.
  have many : 4 ≤ owners.card := by
    let single (u : Fin 18) := (B u).filter fun x => L x ⊆ {u}
    have sub : privatePts ⊆ owners.biUnion single := by
      intro x hx
      obtain ⟨hxQ, hcard⟩ := mem_filter.mp hx
      obtain ⟨u, hu⟩ := card_eq_one.mp hcard
      have hit : u ∈ L x := by simp [hu]
      have huP := (hl x hxQ).1 hit
      have hxB := (adj u huP x hxQ).mpr hit
      exact mem_biUnion.mpr ⟨u, mem_filter.mpr ⟨huP, x, hxB, hu⟩,
        mem_filter.mpr ⟨hxB, by simp [hu]⟩⟩
    have cap : ∀ u ∈ owners, (single u).card ≤ 1 := by
      intro u hu
      have h := (mem_filter.mp hu).1
      simpa only [single, card_singleton] using hall u h {u} (singleton_subset_iff.mpr h)
    simpa only [Nat.mul_one] using
      (four.trans (card_le_card sub)).trans (card_biUnion_le_card_mul owners single 1 cap)
  obtain ⟨u, hu⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) many)
  obtain ⟨huP, huOwn⟩ := mem_filter.mp hu
  obtain ⟨a, ha, haL⟩ := huOwn
  -- Each nonprivate point in this block can reach at most one other index.
  let others := (B u).erase a
  let reach := others.biUnion fun x => (L x).erase u
  have few : reach.card ≤ 3 := by
    have cap : ∀ x ∈ others, ((L x).erase u).card ≤ 1 := by
      intro x hx
      have hxB := (mem_erase.mp hx).2
      have hxQ := (hb u huP).1 hxB
      rw [card_erase_of_mem ((adj u huP x hxQ).mp hxB)]
      have := (hl x hxQ).2
      omega
    have count : others.card = 3 := by
      unfold others
      rw [card_erase_of_mem ha, (hb u huP).2]
    simpa only [reach, count, Nat.mul_one] using
      card_biUnion_le_card_mul others (fun x => (L x).erase u) 1 cap
  have less : reach.card < (P.erase u).card := by
    rw [card_erase_of_mem huP, hp]
    omega
  obtain ⟨w, hw, hfar⟩ := exists_mem_notMem_of_card_lt_card less
  obtain ⟨hwu, hwP⟩ := mem_erase.mp hw
  have apart : Disjoint (B u) (B w) := by
    apply Finset.disjoint_left.mpr
    intro x hx hwx
    have hit := (adj w hwP x ((hb u huP).1 hx)).mp hwx
    have hxa : x ≠ a := by
      intro e
      rw [e, haL, mem_singleton] at hit
      exact hwu hit
    exact hfar (mem_biUnion.mpr ⟨x, mem_erase.mpr ⟨hxa, hx⟩, mem_erase.mpr ⟨hwu, hit⟩⟩)
  refine ⟨u, huP, w, hwP, hwu.symm, apart, ⟨a, ha, haL⟩, ?_⟩
  -- If w has no private point, every other index owns one. The three
  -- remaining owners can each share at most one point with w by Hall.
  by_contra hn
  have eq : owners = P.erase w := by
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨hvP, hvOwn⟩ := mem_filter.mp hv
      exact mem_erase.mpr ⟨fun e => hn (e ▸ hvOwn), hvP⟩
    · rw [card_erase_of_mem hwP, hp]
      exact many
  let I := (P.erase w).erase u
  have cap : ∀ v ∈ I, (B v ∩ B w).card ≤ 1 := by
    intro v hv
    have hvE := (mem_erase.mp hv).2
    obtain ⟨hvw, hvP⟩ := mem_erase.mp hvE
    have hvO : v ∈ owners := eq.symm ▸ hvE
    obtain ⟨b, hbv, hbl⟩ := (mem_filter.mp hvO).2
    have fresh : b ∉ B v ∩ B w := by
      intro h
      have hit := (adj w hwP b ((hb v hvP).1 hbv)).mp (mem_inter.mp h).2
      rw [hbl, mem_singleton] at hit
      exact hvw hit.symm
    have subset : insert b (B v ∩ B w) ⊆ (B v).filter (fun x => L x ⊆ {v, w}) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | h
      · exact mem_filter.mpr ⟨hbv, by simp [hbl]⟩
      obtain ⟨hxv, hxw⟩ := mem_inter.mp h
      have hxQ := (hb v hvP).1 hxv
      have pair : ({v, w} : Finset (Fin 18)) ⊆ L x := by
        exact insert_subset ((adj v hvP x hxQ).mp hxv)
          (singleton_subset_iff.mpr ((adj w hwP x hxQ).mp hxw))
      have he := eq_of_subset_of_card_le pair (by simpa [hvw] using (hl x hxQ).2)
      exact mem_filter.mpr ⟨hxv, he.symm.subset⟩
    have bound := (card_le_card subset).trans (hall v hvP {v, w} (insert_subset hvP (singleton_subset_iff.mpr hwP)))
    rw [card_insert_of_notMem fresh] at bound
    have size : ({v, w} : Finset (Fin 18)).card = 2 := by simp [hvw]
    rw [size] at bound
    omega
  have sub : B w ⊆ I.biUnion fun v => B v ∩ B w := by
    intro x hx
    have hxQ := (hb w hwP).1 hx
    have hnot : ¬ L x ⊆ {w} := by
      intro h
      exact hn ⟨x, hx, Finset.Subset.antisymm h
        (singleton_subset_iff.mpr ((adj w hwP x hxQ).mp hx))⟩
    obtain ⟨v, hv, hvw⟩ := Finset.not_subset.mp hnot
    have hvP := (hl x hxQ).1 hv
    have hxv := (adj v hvP x hxQ).mpr hv
    have hvu : v ≠ u := fun e => Finset.disjoint_left.mp apart (e ▸ hxv) hx
    exact mem_biUnion.mpr ⟨v, mem_erase.mpr ⟨hvu, mem_erase.mpr
      ⟨fun h => hvw (mem_singleton.mpr h), hvP⟩⟩, mem_inter.mpr ⟨hxv, hx⟩⟩
  have bound := (card_le_card sub).trans
    (card_biUnion_le_card_mul I (fun v => B v ∩ B w) 1 cap)
  have hI : I.card = 3 := by
    unfold I
    rw [card_erase_of_mem (mem_erase.mpr ⟨hwu.symm, huP⟩ : u ∈ P.erase w),
      card_erase_of_mem hwP, hp]
  rw [(hb w hwP).2, hI] at bound
  exact (by decide : ¬ (4 : ℕ) ≤ 3 * 1) bound

end RamseySix

namespace RamseySix
open Finset

/-- Each link has at most one element besides u. The two filters therefore cover S,
and the link of a places it in both. Their cardinal bounds leave no room for overlap. -/
theorem force (P S : Finset (Fin 18)) (L : Fin 18 → Finset (Fin 18)) (u w a : Fin 18)
    (hp : P.card = 5) (hs : S.card = 4) (hu : u ∈ P) (hw : w ∈ P) (ne : u ≠ w)
    (ha : a ∈ S) (pa : L a = {u})
    (links : ∀ x ∈ S, L x ⊆ P ∧ u ∈ L x ∧ w ∉ L x ∧ (L x).card ≤ 2)
    (hall : ∀ T ⊆ P, (S.filter (fun x => L x ⊆ T)).card ≤ T.card)
    (D : Finset (Fin 18)) (hd : D ⊆ P) (du : u ∉ D) (dw : w ∉ D)
    (contradiction : (S.filter (fun x => L x ⊆ insert u D)).card + 1 ≤ (insert u D).card) :
    False := by
  let A := S.filter fun x => L x ⊆ insert u D
  let B := S.filter fun x => L x ⊆ P \ insert w D
  have cover : S ⊆ A ∪ B := by
    intro x hx
    obtain ⟨sub, hux, hwx, size⟩ := links x hx
    by_cases h : Disjoint (L x) D
    · refine mem_union.mpr (.inr (mem_filter.mpr ⟨hx, ?_⟩))
      intro y hy
      refine mem_sdiff.mpr ⟨sub hy, ?_⟩
      intro hin
      rcases mem_insert.mp hin with rfl | hyD
      · exact hwx hy
      · exact disjoint_left.mp h hy hyD
    · obtain ⟨y, hy, hyD⟩ := not_disjoint_iff.mp h
      have uy : u ≠ y := fun e => du (e.symm ▸ hyD)
      have pair : ({u, y} : Finset (Fin 18)) ⊆ L x :=
        insert_subset_iff.mpr ⟨hux, singleton_subset_iff.mpr hy⟩
      have eq := eq_of_subset_of_card_le pair (by rw [card_pair_eq_two_iff.mpr uy]; exact size)
      refine mem_union.mpr (.inl (mem_filter.mpr ⟨hx, ?_⟩))
      rw [← eq]
      exact insert_subset_insert u (singleton_subset_iff.mpr hyD)
  have overlap : 0 < (A ∩ B).card := by
    refine card_pos.mpr ⟨a, mem_inter.mpr ⟨mem_filter.mpr ⟨ha, ?_⟩, mem_filter.mpr ⟨ha, ?_⟩⟩⟩
    · rw [pa]
      exact singleton_subset_iff.mpr (mem_insert_self _ _)
    · rw [pa]
      exact singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hu, by simp [ne, du]⟩)
  have bound : B.card ≤ (P \ insert w D).card := hall (P \ insert w D) sdiff_subset
  have cap := card_sdiff_add_card_eq_card (insert_subset_iff.mpr ⟨hw, hd⟩)
  rw [card_insert_of_notMem dw] at cap
  change A.card + 1 ≤ (insert u D).card at contradiction
  rw [card_insert_of_notMem du] at contradiction
  have union_bound := card_le_card cover
  have total := card_union_add_card_inter A B
  omega

theorem share (S' : Finset (Fin 18)) (L : Fin 18 → Finset (Fin 18)) (u a : Fin 18)
    (ha : a ∈ S') (pa : L a = {u})
    (one : (S'.filter (fun x => L x ⊆ ({u} : Finset (Fin 18)))).card ≤ 1)
    (D : Finset (Fin 18)) (x : Fin 18) (hx : x ∈ S') (hsub : L x ⊆ insert u D) :
    x = a ∨ ∃ z ∈ D, z ∈ L x := by
  by_cases h : Disjoint D (L x)
  · left
    refine card_le_one.mp one x (mem_filter.mpr ⟨hx, ?_⟩) a (mem_filter.mpr ⟨ha, ?_⟩)
    · intro y hy
      exact mem_singleton.mpr ((mem_insert.mp (hsub hy)).resolve_right
        (fun hyD => disjoint_left.mp h hyD hy))
    · simp [pa]
  · exact .inr (not_disjoint_iff.mp h)

end RamseySix

/- An elementary 18-point bound following M. Kejriwal, Small Ramsey numbers
in Lean (arXiv:2612.04412), §4.2, a variant of D. Cariolaro's argument. -/
namespace RamseySix
open SimpleGraph Finset
open scoped Classical

variable (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj]

theorem linked_count (tri : G.CliqueFree 3) (small : Gᶜ.CliqueFree 6)
    (v : Fin 18) (I T : Finset (Fin 18)) (ti : T ⊆ G.neighborFinset v)
    (outside : I ⊆ Gᶜ.neighborFinset v) (ind : Gᶜ.IsClique I)
    (links : ∀ x ∈ I, G.neighborFinset x ∩ G.neighborFinset v ⊆ T) :
    I.card ≤ T.card := by
  let U := G.neighborFinset v \ T
  have hu : Gᶜ.IsClique (G.neighborFinset v) := by
    rw [G.coe_neighborFinset, G.isClique_compl]
    exact G.isIndepSet_neighborSet_of_triangleFree tri v
  have apart : Disjoint I U := by
    refine Finset.disjoint_left.mpr fun x hx h => ?_
    exact ((Gᶜ.mem_neighborFinset v x).mp (outside hx)).2
      ((G.mem_neighborFinset v x).mp (mem_sdiff.mp h).1)
  have cross (x) (hx : x ∈ I) (y) (hy : y ∈ U) : ¬ G.Adj x y := fun edge =>
    (mem_sdiff.mp hy).2 (links x hx (mem_inter.mpr
      ⟨(G.mem_neighborFinset x y).mpr edge, (mem_sdiff.mp hy).1⟩))
  have both : Gᶜ.IsClique (I ∪ U : Finset (Fin 18)) := by
    intro x hx y hy ne
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact ind hx hy ne
    · exact ⟨ne, cross x hx y hy⟩
    · exact ⟨ne, fun e => cross y hy x hx e.symm⟩
    · exact hu (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 ne
  have bound : (I ∪ U).card < 6 := by
    by_contra! ge
    exact small.mono ge _ ⟨both, rfl⟩
  have size : U.card = 5 - T.card := by
    rw [show U = G.neighborFinset v \ T from rfl, card_sdiff_of_subset ti,
      card_neighborFinset_eq_degree, regular G tri small v]
  rw [card_union_of_disjoint apart] at bound
  omega

theorem r36 (tri : G.CliqueFree 3) (small : Gᶜ.CliqueFree 6) : False := by
  let v : Fin 18 := 0
  let P := G.neighborFinset v
  let Q := Gᶜ.neighborFinset v
  let B := fun u => G.neighborFinset u ∩ Q
  let L := fun x => G.neighborFinset x ∩ P
  have reg := regular G tri small
  have hp : P.card = 5 := reg v
  have hq : Q.card = 12 := by
    change Gᶜ.degree v = 12
    rw [G.degree_compl, Fintype.card_fin, reg v]
  have bn (u x) : x ∈ B u ↔ G.Adj u x ∧ x ∈ Q := by simp [B]
  have ln (x u) : u ∈ L x ↔ G.Adj x u ∧ u ∈ P := by simp [L]
  have adj (u) (hu : u ∈ P) (x) (hx : x ∈ Q) : x ∈ B u ↔ u ∈ L x := by
    rw [bn, ln, G.adj_comm u x]
    simp [hu, hx]
  have noTriangle {u x y : Fin 18} (a : G.Adj u x) (b : G.Adj u y) : ¬ G.Adj x y :=
    fun c => tri _ (is3Clique_triple_iff.mpr ⟨a, b, c⟩)
  have hb (u) (hu : u ∈ P) : B u ⊆ Q ∧ (B u).card = 4 := by
    have vu := (G.mem_neighborFinset v u).mp hu
    have eq : B u = (G.neighborFinset u).erase v := by
      ext x
      rw [bn, mem_erase, G.mem_neighborFinset u x]
      constructor
      · rintro ⟨a,h⟩
        exact ⟨((Gᶜ.mem_neighborFinset v x).mp h).1.symm,a⟩
      · rintro ⟨ne,a⟩
        exact ⟨a, (Gᶜ.mem_neighborFinset v x).mpr ⟨ne.symm, noTriangle vu.symm a⟩⟩
    refine ⟨fun x h => ((bn u x).mp h).2, ?_⟩
    rw [eq, card_erase_of_mem ((G.mem_neighborFinset u v).mpr vu.symm),
      card_neighborFinset_eq_degree, reg u]
  have hl (x) (hx : x ∈ Q) : L x ⊆ P ∧ (L x).card ≤ 2 :=
    ⟨fun _ h => (mem_inter.mp h).2,
      common_le G tri small ((Gᶜ.mem_neighborFinset v x).mp hx).1.symm⟩
  have nonempty (x) (hx : x ∈ Q) : (L x).Nonempty := by
    by_contra hn
    have cnt := linked_count G tri small v {x} ∅ (empty_subset _)
      (singleton_subset_iff.mpr hx) (by simp) (by
        intro y hy z hz
        rw [mem_singleton] at hy
        subst y
        exact (hn ⟨z,hz⟩).elim)
    simp at cnt
  have hall (u) (hu : u ∈ P) (T : Finset (Fin 18)) (ht : T ⊆ P) :
      ((B u).filter fun x => L x ⊆ T).card ≤ T.card := by
    apply linked_count G tri small v _ T ht
    · exact (filter_subset _ _).trans (hb u hu).1
    · intro x hx y hy ne
      exact ⟨ne, noTriangle ((bn u x).mp (mem_filter.mp hx).1).1
        ((bn u y).mp (mem_filter.mp hy).1).1⟩
    · exact fun x hx => (mem_filter.mp hx).2
  obtain ⟨u,hu,w,hw,ne,dis,⟨a,ha,pa⟩,⟨b,hb',pb⟩⟩ :=
    owners P Q B L hp hq hb hl adj nonempty hall
  have all_adj (r s t : Fin 18) (hr : r ∈ P) (hs : s ∈ P) (rs : r ≠ s)
      (part : Disjoint (B r) (B s)) (ht : t ∈ B r) (pt : L t = {r})
      (d : Fin 18) (hd : d ∈ Q) (dr : d ∉ B r) (ds : d ∉ B s) : G.Adj t d := by
    by_contra no
    have lnk (x) (hx : x ∈ B r) :
        L x ⊆ P ∧ r ∈ L x ∧ s ∉ L x ∧ (L x).card ≤ 2 := by
      have hq' := (hb r hr).1 hx
      exact ⟨(hl x hq').1, (adj r hr x hq').mp hx,
        fun h => Finset.disjoint_left.mp part hx ((adj s hs x hq').mpr h), (hl x hq').2⟩
    let T := insert r (L d)
    let C := (B r).filter fun x => L x ⊆ T
    have dn : d ∉ C := fun h => dr (mem_filter.mp h).1
    have one : ((B r).filter fun x => L x ⊆ ({r} : Finset (Fin 18))).card ≤ 1 := by
      simpa using hall r hr {r} (singleton_subset_iff.mpr hr)
    have avoid (x) (hx : x ∈ C) : ¬ G.Adj x d := by
      obtain ⟨hx, sub⟩ := mem_filter.mp hx
      rcases share (B r) L r t ht pt one (L d) x hx sub with eq | ⟨z,hz,hit⟩
      · exact eq.symm ▸ no
      · exact noTriangle ((ln x z).mp hit).1.symm ((ln d z).mp hz).1.symm
    have ct : (insert d C).card ≤ T.card := by
      refine linked_count G tri small v _ _ (insert_subset hr (hl d hd).1)
        (insert_subset hd ((filter_subset _ _).trans (hb r hr).1)) ?_ ?_
      · intro x hx y hy diff
        rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
        · exact (diff rfl).elim
        · exact ⟨diff, fun e => avoid y hy e.symm⟩
        · exact ⟨diff, avoid x hx⟩
        · exact ⟨diff, noTriangle ((bn r x).mp (mem_filter.mp hx).1).1
            ((bn r y).mp (mem_filter.mp hy).1).1⟩
      · intro x hx
        rcases mem_insert.mp hx with eq | h
        · subst x
          exact subset_insert _ _
        · exact (mem_filter.mp h).2
    rw [card_insert_of_notMem dn] at ct
    exact force P (B r) L r s t hp (hb r hr).2 hr hs rs ht pt lnk (hall r hr)
      (L d) (hl d hd).1 (mt (adj r hr d hd).mpr dr) (mt (adj s hs d hd).mpr ds) ct
  let D := Q \ (B u ∪ B w)
  have size : D.card = 4 := by
    unfold D
    rw [card_sdiff_of_subset (union_subset (hb u hu).1 (hb w hw).1), hq,
      card_union_of_disjoint dis, (hb u hu).2, (hb w hw).2]
  have sub : D ⊆ G.neighborFinset a ∩ G.neighborFinset b := by
    intro d hd
    obtain ⟨q,notin⟩ := mem_sdiff.mp hd
    have dr : d ∉ B u := fun h => notin (mem_union_left _ h)
    have ds : d ∉ B w := fun h => notin (mem_union_right _ h)
    exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
      (all_adj u w a hu hw ne dis ha pa d q dr ds), (G.mem_neighborFinset _ _).mpr
      (all_adj w u b hw hu ne.symm dis.symm hb' pb d q ds dr)⟩
  have diff : a ≠ b := fun eq => Finset.disjoint_left.mp dis ha (eq.symm ▸ hb')
  have few := (card_le_card sub).trans (common_le G tri small diff)
  omega

end RamseySix

end

def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj],
    G.CliqueFree 3 → Gᶜ.CliqueFree 7 →
    ∀ v, G.degree v = 5 → (∀ w, 5 ≤ G.degree w) → False

def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj],
    G.CliqueFree 3 → Gᶜ.CliqueFree 7 → G.IsRegularOfDegree 6 →
    (∀ u v, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 2) → False

def H3 : Prop :=
  ∀ (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj],
    G.CliqueFree 3 → Gᶜ.CliqueFree 7 → G.IsRegularOfDegree 6 →
    (∀ u v, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 3) →
    ∀ x y, x ≠ y → (G.neighborFinset x ∩ G.neighborFinset y).card = 3 → False

def H4 : Prop :=
  ∀ (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj],
    G.CliqueFree 3 → Gᶜ.CliqueFree 7 → G.IsRegularOfDegree 6 →
    ∀ x y, x ≠ y → 4 ≤ (G.neighborFinset x ∩ G.neighborFinset y).card → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H2_R1.H1 := by
  intro five two three high
  apply RamseyBridge23.bridge
  intro V _ size F tf
  by_contra h
  have sf : Fᶜ.CliqueFree 7 := fun s hs => h ⟨s,hs⟩
  obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 23) (β := V)
    (by simpa only [Fintype.card_fin] using size)
  let G := F.comap p
  let e : G ↪g F := SimpleGraph.Embedding.comap p F
  let c : Gᶜ ↪g Fᶜ := SimpleGraph.Embedding.complEquiv e
  have tri : G.CliqueFree 3 := CliqueFree.comap e.isContained tf
  have small : Gᶜ.CliqueFree 7 := CliqueFree.comap c.isContained sf
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  have least (w) : G.degree v ≤ G.degree w := hv ▸ G.minDegree_le_degree w
  have upper (w) : G.degree w ≤ 6 := Nat.le_of_lt_succ (RamseySmall.degree_lt G tri small w)
  have lower : 5 ≤ G.degree v := by
    by_contra! low
    have many : Fintype.card (Fin 18) ≤ Fintype.card (Gᶜ.neighborSet v) := by
      rw [Gᶜ.card_neighborSet_eq_degree, G.degree_compl]
      simp only [Fintype.card_fin]
      omega
    obtain ⟨q⟩ := Function.Embedding.nonempty_of_card_le many
    obtain ⟨t,s⟩ := RamseySmall.peel G tri small v
    let A := G.induce (Gᶜ.neighborSet v)
    let f : A.comap q ↪g A := SimpleGraph.Embedding.comap q A
    let b : (A.comap q)ᶜ ↪g Aᶜ := SimpleGraph.Embedding.complEquiv f
    exact RamseySix.r36 (A.comap q) (CliqueFree.comap f.isContained t)
      (CliqueFree.comap b.isContained s)
  by_cases eq : G.degree v = 5
  · exact five G tri small v eq (fun w => lower.trans (least w))
  have reg : G.IsRegularOfDegree 6 :=
    fun w => le_antisymm (upper w) (le_trans (by omega : 6 ≤ G.degree v) (least w))
  have cap (x y) (ne : x ≠ y) : (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 3 :=
    Nat.le_of_lt_succ (lt_of_not_ge (high G tri small reg x y ne))
  apply two G tri small reg
  intro x y ne
  have bound := cap x y ne
  exact Nat.le_of_lt_succ (lt_of_le_of_ne bound (three G tri small reg cap x y ne))

end RamseyBound23

namespace Census23

/-
Remove a degree-five vertex and its neighbours. The remaining graph is
triangle-free and has no independent six-set. We verify its seven possible
isomorphism types by extending smaller graphs, starting from the empty graph.
The order and labels of the representatives follow Brendan McKay's catalogue
https://users.cecs.anu.edu.au/~bdm/data/ramsey.html
The five neighbours have independent neighbourhoods in this core.
Two cannot both avoid the same independent five-set. We extend these
neighbourhoods to covering rows, sort their indices with ties allowed,
and check in the kernel that no five pairwise compatible rows exist.
-/

/- Sound Boolean checks for a graph encoded by lists of adjacency masks. -/

namespace RamseyMask

open Finset SimpleGraph

def graph (n : Nat) (adj : List Nat) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (adj[i.val]?.getD 0).testBit j.val = true ∧
    (adj[j.val]?.getD 0).testBit i.val = true
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n : Nat) (adj : List Nat) : DecidableRel (graph n adj).Adj :=
  fun i j => inferInstanceAs (Decidable (i ≠ j ∧ (adj[i.val]?.getD 0).testBit j.val = true ∧
    (adj[j.val]?.getD 0).testBit i.val = true))

-- A directed edge requires its reverse, and the two rows must have no common bit.
def graphOK (n : Nat) (adj : List Nat) : Bool :=
  adj.length == n && (List.range n).all fun i =>
    let a := adj[i]?.getD 0
    decide (a < 1 <<< n) && !a.testBit i && (List.range n).all fun j =>
      let b := adj[j]?.getD 0
      !a.testBit j || (b.testBit i && (a &&& b == 0))

def maskSet (n mask : Nat) : Finset (Fin n) :=
  univ.filter fun i => mask.testBit i.val

-- Peel one set bit per step. The zero case also rules out surplus bits.
def independentOK (n : Nat) (adj : List Nat) : Nat → Nat → Bool
  | 0, mask => mask == 0
  | k + 1, mask =>
    let i := mask.log2
    let rest := mask % (1 <<< i)
    mask != 0 && decide (i < n) && ((adj[i]?.getD 0) &&& rest == 0) &&
      independentOK n adj k rest

variable {n k mask : Nat} {adj : List Nat}

private theorem edge_check (h : graphOK n adj = true) (i j : Fin n)
    (hit : (adj[i.val]?.getD 0).testBit j.val = true) :
    i ≠ j ∧ (adj[j.val]?.getD 0).testBit i.val = true ∧
      ((adj[i.val]?.getD 0) &&& (adj[j.val]?.getD 0)) = 0 := by
  simp only [graphOK, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨_, noLoop⟩, row⟩ := h.2 i.val i.isLt
  constructor
  · rintro rfl
    simp [hit] at noLoop
  · exact (row j.val j.isLt).resolve_left (by simp [hit])

theorem adj_iff (h : graphOK n adj = true) (i j : Fin n) :
    (graph n adj).Adj i j ↔ (adj[i.val]?.getD 0).testBit j.val = true := by
  refine ⟨fun e => e.2.1, fun hit => ?_⟩
  obtain ⟨hne, reverse, _⟩ := edge_check h i j hit
  exact ⟨hne, hit, reverse⟩

private theorem no_common {a b : Nat} (zero : a &&& b = 0) {i : Nat}
    (ha : a.testBit i = true) (hb : b.testBit i = true) : False := by
  have heq := congrArg (fun x : Nat => x.testBit i) zero
  simp [ha, hb] at heq

theorem triangleFree (h : graphOK n adj = true) : (graph n adj).CliqueFree 3 := by
  intro s hs
  obtain ⟨i, j, v, ij, iv, jv, _⟩ := is3Clique_iff.mp hs
  exact no_common (edge_check h i j ij.2.1).2.2 iv.2.1 jv.2.1

@[simp] theorem mem_maskSet {i : Fin n} :
    i ∈ maskSet n mask ↔ mask.testBit i.val = true := by
  simp [maskSet]

theorem maskSet_insert (h : mask ≠ 0) (hi : mask.log2 < n) :
    maskSet n mask =
      insert (⟨mask.log2, hi⟩ : Fin n) (maskSet n (mask % (1 <<< mask.log2))) := by
  ext x
  rw [mem_maskSet, mem_insert, mem_maskSet, Nat.one_shiftLeft, Nat.testBit_mod_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro hit
    have le := (Nat.le_log2 h).mpr (Nat.ge_two_pow_of_testBit hit)
    rcases le.eq_or_lt with e | lt
    · exact Or.inl (Fin.ext e)
    · exact Or.inr ⟨lt, hit⟩
  · rintro (rfl | ⟨_, hit⟩)
    · exact Nat.testBit_log2 h
    · exact hit

theorem independent (h : independentOK n adj k mask = true) :
    (graph n adj)ᶜ.IsNClique k (maskSet n mask) := by
  induction k generalizing mask with
  | zero =>
    simp only [independentOK, beq_iff_eq] at h
    subst mask
    simp [maskSet]
  | succ k ih =>
    simp only [independentOK, Bool.and_eq_true, bne_iff_ne, beq_iff_eq,
      decide_eq_true_eq] at h
    obtain ⟨⟨⟨hne, hi⟩, zero⟩, rest⟩ := h
    rw [maskSet_insert hne hi]
    apply (ih rest).insert
    intro x hx
    have hit := mem_maskSet.mp hx
    refine ⟨?_, fun adjx => no_common zero adjx.2.1 hit⟩
    rintro rfl
    simp [Nat.one_shiftLeft] at hit

end RamseyMask

namespace Ramsey17
def a0 : List ℕ := [115200, 75904, 38144, 106816, 86176, 11792, 23560, 34322, 18956, 4513, 65764, 33122, 8788, 20522, 8529, 2189, 1051]
def a1 : List ℕ := [99840, 86144, 43264, 75920, 53512, 90688, 39968, 33546, 66708, 6305, 24897, 16972, 8786, 5164, 3122, 213, 299]
def a2 : List ℕ := [66320, 33936, 83976, 45060, 99, 43536, 87056, 94210, 59393, 21537, 10818, 5412, 2760, 1448, 964, 65834, 32965]
def a3 : List ℕ := [1920, 83972, 45058, 115232, 106816, 11528, 22032, 30721, 20529, 10313, 98401, 33442, 65988, 692, 458, 3100, 5146]
def a4 : List ℕ := [122880, 8740, 69890, 34960, 17480, 17794, 9104, 69736, 34916, 100418, 77872, 25352, 50308, 3139, 6193, 4873, 1669]
def a5 : List ℕ := [30, 24673, 88065, 99841, 41345, 68226, 70914, 21552, 19024, 12584, 10440, 34084, 33476, 67090, 33158, 22552, 8300]
def a6 : List ℕ := [30, 24673, 84993, 98945, 45313, 71938, 71170, 15368, 17968, 10568, 33220, 33444, 16624, 66194, 37126, 19480, 8300]
end Ramsey17

namespace Ramsey17
open RamseyMask SimpleGraph Finset

def representatives (i : Fin 7) : SimpleGraph (Fin 17) :=
  match i.val with
  | 0 => graph 17 a0
  | 1 => graph 17 a1
  | 2 => graph 17 a2
  | 3 => graph 17 a3
  | 4 => graph 17 a4
  | 5 => graph 17 a5
  | _ => graph 17 a6

end Ramsey17

/- Extend a census by one vertex. A neighbourhood must be independent and hit
every independent k-set of the old graph. Vertex n is the newly added vertex. -/
namespace RamseyGrow

open SimpleGraph Finset
open scoped Classical

variable {n k : ℕ} {I J : Type}

def Covers (k : ℕ) (A : I → SimpleGraph (Fin n)) : Prop :=
  ∀ D : SimpleGraph (Fin n), D.CliqueFree 3 → Dᶜ.CliqueFree (k+1) →
    ∃ i, Nonempty (A i ≃g D)

def Allowed (k : ℕ) (A : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  Aᶜ.IsClique S ∧ ∀ T, Aᶜ.IsNClique k T → ¬ Disjoint T S

def add (A : SimpleGraph (Fin n)) (S : Finset (Fin n)) : SimpleGraph (Option (Fin n)) where
  Adj
    | none, none => False
    | none, some j => j ∈ S
    | some i, none => i ∈ S
    | some i, some j => A.Adj i j
  symm := by
    constructor
    rintro (_ | x) (_ | y) h
    · exact h
    · exact h
    · exact h
    · exact SimpleGraph.Adj.symm h
  loopless := by
    constructor
    rintro (_ | x) h
    · exact h
    · exact A.loopless.irrefl x h

def grow (A : SimpleGraph (Fin n)) (S : Finset (Fin n)) : SimpleGraph (Fin (n+1)) :=
  (add A S).comap finSuccEquivLast

theorem lift_cover {A : I → SimpleGraph (Fin n)} {B : J → SimpleGraph (Fin (n+1))}
    (base : Covers k A)
    (step : ∀ i S, Allowed k (A i) S → ∃ j, Nonempty (B j ≃g grow (A i) S)) :
    Covers k B := by
  intro D h3 hk
  let p : Fin n ↪ Fin (n+1) := ⟨Fin.castSucc, fun _ _ h => Fin.ext (congrArg (@Fin.val (n+1)) h)⟩
  let G := D.comap p
  let inc : G ↪g D := SimpleGraph.Embedding.comap p D
  let inc' : Gᶜ ↪g Dᶜ := SimpleGraph.Embedding.complEquiv inc
  obtain ⟨i, ⟨e⟩⟩ := base G (CliqueFree.comap inc.isContained h3)
    (CliqueFree.comap inc'.isContained hk)
  let f := e.toEquiv.toEmbedding.trans p
  have adj {x y : Fin n} : D.Adj (f x) (f y) ↔ (A i).Adj x y := e.map_adj_iff
  let r := Fin.last n
  let S := univ.filter fun x => D.Adj r (f x)
  have memS (x : Fin n) : x ∈ S ↔ D.Adj r (f x) := by simp [S]
  have ok : Allowed k (A i) S := by
    constructor
    · intro x hx y hy hxy
      refine ⟨hxy, fun a => ?_⟩
      exact h3 _ (is3Clique_triple_iff.mpr
        ⟨(memS x).mp hx, (memS y).mp hy, adj.mpr a⟩)
    · intro T ht dis
      have lifted : Dᶜ.IsNClique k (T.map f) := by
        refine ⟨?_, (card_map f).trans ht.card_eq⟩
        intro x hx y hy hxy
        obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
        obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
        exact ⟨hxy, fun edge =>
          (ht.isClique ha hb (fun eq => hxy (congrArg f eq))).2 (adj.mp edge)⟩
      apply hk (insert r (T.map f))
      apply lifted.insert
      intro x hx
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
      exact ⟨(Fin.castSucc_ne_last (e a)).symm, fun edge =>
        Finset.disjoint_left.mp dis ha ((memS a).mpr edge)⟩
  obtain ⟨j, ⟨u⟩⟩ := step i S ok
  let q := (Equiv.optionCongr e.toEquiv).trans finSuccEquivLast.symm
  have root : q none = r := finSuccEquivLast_symm_none
  have old (x : Fin n) : q (some x) = f x := finSuccEquivLast_symm_some (e x)
  have iso : add (A i) S ≃g D := by
    refine ⟨q, ?_⟩
    rintro (_ | x) (_ | y)
    · exact ⟨fun h => D.loopless.irrefl _ h, False.elim⟩
    · rw [root, old]
      exact (memS y).symm
    · rw [root, old, D.adj_comm]
      exact (memS x).symm
    · rw [old, old]
      exact adj
  exact ⟨j, ⟨(u.trans (SimpleGraph.Iso.comap finSuccEquivLast (add (A i) S))).trans iso⟩⟩

end RamseyGrow

/- Verify a permutation from a one-vertex extension to a graph encoded by masks.
    The new vertex is the last vertex. No separate symmetry assumptions are needed. -/
namespace RamseyGrow
open RamseyMask SimpleGraph

private def edgeBit (a : List Nat) (i j : Nat) : Bool :=
  i != j && (a[i]?.getD 0).testBit j && (a[j]?.getD 0).testBit i

private theorem edgeBit_iff {n : Nat} (a : List Nat) (i j : Fin n) :
    (graph n a).Adj i j ↔ edgeBit a i.val j.val = true := by
  have ne : i ≠ j ↔ i.val ≠ j.val := ⟨Fin.val_ne_of_ne, Fin.ne_of_val_ne⟩
  simp only [graph, edgeBit, ne, Bool.and_eq_true, bne_iff_ne, and_assoc]

private def extendedBit (n : Nat) (a : List Nat) (m i j : Nat) : Bool :=
  if i = n then j != n && m.testBit j
  else if j = n then m.testBit i
  else edgeBit a i j

private theorem extendedBit_iff {n : Nat} (a : List Nat) (m : Nat) (i j : Fin (n+1)) :
    (grow (graph n a) (maskSet n m)).Adj i j ↔ extendedBit n a m i.val j.val = true := by
  change (add (graph n a) (maskSet n m)).Adj (finSuccEquivLast i) (finSuccEquivLast j) ↔ _
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases with
    | last => simp [add, extendedBit]
    | cast j => simp [add, extendedBit, j.isLt.ne]
  | cast i =>
    cases j using Fin.lastCases with
    | last => simp [add, extendedBit, i.isLt.ne]
    | cast j => simpa [add, extendedBit, i.isLt.ne, j.isLt.ne] using edgeBit_iff a i j

-- A missing permutation entry evaluates to n+1 and fails the range check.
def checkGrowth (n : Nat) (a : List Nat) (m : Nat) (b p : List Nat) : Bool :=
  (List.range (n + 1)).all fun i =>
    let x := p[i]?.getD (n + 1)
    decide (x < n + 1) && (List.range (n + 1)).all fun j =>
      let y := p[j]?.getD (n + 1)
      (i == j || x != y) && (edgeBit b x y == extendedBit n a m i j)

theorem iso_of_checkGrowth {n m : Nat} {a b p : List Nat}
    (ok : checkGrowth n a m b p = true) :
    Nonempty (graph (n + 1) b ≃g grow (graph n a) (maskSet n m)) := by
  simp only [checkGrowth, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at ok
  let f : Fin (n + 1) → Fin (n + 1) := fun i => ⟨p[i.val]?.getD (n + 1), (ok _ i.isLt).1⟩
  have injective : Function.Injective f := by
    intro i j hij
    exact Fin.ext (((ok _ i.isLt).2 _ j.isLt).1.resolve_right
      (fun h => h (congrArg Fin.val hij)))
  let e := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨injective, rfl⟩)
  have forward : grow (graph n a) (maskSet n m) ≃g graph (n + 1) b := by
    refine ⟨e, ?_⟩
    intro i j
    change (graph (n + 1) b).Adj (f i) (f j) ↔ _
    rw [edgeBit_iff, extendedBit_iff]
    exact iff_of_eq (congrArg (fun z : Bool => z = true) (((ok _ i.isLt).2 _ j.isLt).2))
  exact ⟨forward.symm⟩

end RamseyGrow

/- Enumerate possible neighbourhoods by hitting a small list of independent
three-sets. The final search also checks proper subsets of maximal sets. -/
namespace RamseyTiny
open RamseyGrow RamseyMask Finset SimpleGraph

def finish (a out : List Nat) : Nat → Nat → Nat → Bool
  | 0, p, _ => out.contains p
  | k+1, p, b =>
    finish a out k p b &&
      (b.testBit k || p.testBit k ||
        finish a out k (p ||| (1 <<< k)) (b ||| a[k]?.getD 0))

def scan (n : Nat) (a out : List Nat) : List Nat → Nat → Nat → Bool
  | [], p, b => !out.isEmpty && finish a out n p b
  | m :: ms, p, b =>
    if m &&& p != 0 then scan n a out ms p b
    else if m &&& b == m then true
    else (List.range n).all fun k =>
      if m.testBit k && !b.testBit k then
        scan n a out ms (p ||| (1 <<< k)) (b ||| a[k]?.getD 0)
      else true

def screen (n : Nat) (a ms out : List Nat) : Bool :=
  graphOK n a && ms.all (independentOK n a 3) && scan n a out ms 0 0

variable {n : Nat} {a out : List Nat} {S : Finset (Fin n)} {p b : Nat}

private theorem add_bit {x : Fin n} (hx : x ∈ S) (sub : maskSet n p ⊆ S) :
    maskSet n (p ||| (1 <<< x.val)) ⊆ S := by
  intro y hy
  simp only [mem_maskSet, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
    Bool.or_eq_true, decide_eq_true_eq] at hy
  rcases hy with h | h
  · exact sub (mem_maskSet.mpr h)
  · exact (Fin.ext h : x = y) ▸ hx

private theorem more_blocked (g : graphOK n a = true) (ind : (graph n a)ᶜ.IsClique S)
    (free : ∀ y ∈ S, b.testBit y.val = false) {x : Fin n} (hx : x ∈ S) :
    ∀ y ∈ S, (b ||| a[x.val]?.getD 0).testBit y.val = false := by
  intro y hy
  have ne : ¬ (graph n a).Adj x y := by
    by_cases e : x = y
    · exact e ▸ (graph n a).loopless.irrefl x
    · exact (ind hx hy e).2
  have no := Bool.eq_false_iff.mpr (mt (adj_iff g x y).mpr ne)
  simp [Nat.testBit_or, free y hy, no]

private theorem finish_sound (g : graphOK n a = true) (ind : (graph n a)ᶜ.IsClique S)
    (k : Nat) (le : k ≤ n) (sub : maskSet n p ⊆ S)
    (free : ∀ y ∈ S, b.testBit y.val = false)
    (done : ∀ y ∈ S, k ≤ y.val → y ∈ maskSet n p)
    (ok : finish a out k p b = true) :
    ∃ m ∈ out, S = maskSet n m := by
  induction k generalizing p b with
  | zero =>
    refine ⟨p, ?_, Finset.Subset.antisymm (fun y hy => done y hy (Nat.zero_le _)) sub⟩
    simpa [finish] using ok
  | succ k ih =>
    rw [finish, Bool.and_eq_true] at ok
    let x : Fin n := ⟨k, le⟩
    by_cases hm : x ∈ S ∧ x ∉ maskSet n p
    · have fr : b.testBit k = false := free x hm.1
      have zero : p.testBit k = false := Bool.eq_false_iff.mpr (fun h => hm.2 (mem_maskSet.mpr h))
      have inc := ok.2
      simp only [fr, zero, Bool.false_or] at inc
      apply ih (by omega) (add_bit hm.1 sub) (more_blocked g ind free hm.1) _ inc
      intro y hy h
      rcases h.eq_or_lt with e | lt
      · have eq : x = y := Fin.ext e
        subst y
        simp [mem_maskSet]
      · have hit := mem_maskSet.mp (done y hy lt)
        simp [mem_maskSet, hit]
    · apply ih (by omega) sub free _ ok.1
      intro y hy h
      rcases h.eq_or_lt with e | lt
      · have eq : x = y := Fin.ext e
        subst y
        exact of_not_not fun ne => hm ⟨hy, ne⟩
      · exact done y hy lt

private theorem scan_sound (g : graphOK n a = true) (allowed : Allowed 3 (graph n a) S)
    (ms : List Nat) (valid : ms.all (independentOK n a 3) = true)
    (sub : maskSet n p ⊆ S) (free : ∀ y ∈ S, b.testBit y.val = false)
    (ok : scan n a out ms p b = true) :
    ∃ m ∈ out, S = maskSet n m := by
  induction ms generalizing p b with
  | nil =>
    rw [scan, Bool.and_eq_true] at ok
    exact finish_sound g allowed.1 n le_rfl sub free
      (fun y _ hy => (Nat.not_le_of_lt y.isLt hy).elim) ok.2
  | cons m ms ih =>
    rw [List.all_cons, Bool.and_eq_true] at valid
    rw [scan] at ok
    split at ok
    · exact ih valid.2 sub free ok
    obtain ⟨x, hxm, hx⟩ := Finset.not_disjoint_iff.mp (allowed.2 _ (independent valid.1))
    have hit := mem_maskSet.mp hxm
    have fr := free x hx
    split at ok
    · rename_i he
      have eq := congrArg (fun t : Nat => t.testBit x.val) (beq_iff_eq.mp he)
      simp [hit, fr] at eq
    · have next := List.all_eq_true.mp ok x.val (List.mem_range.mpr x.isLt)
      simp only [hit, fr, Bool.not_false, Bool.and_self, if_true] at next
      exact ih valid.2 (add_bit hx sub) (more_blocked g allowed.1 free hx) next

theorem screen_sound {ms : List Nat} (ok : screen n a ms out = true)
    (allowed : Allowed 3 (graph n a) S) : ∃ m ∈ out, S = maskSet n m := by
  simp only [screen, Bool.and_eq_true] at ok
  exact scan_sound ok.1.1 allowed ms ok.1.2 (by simp [maskSet])
    (fun y _ => Nat.zero_testBit y.val) ok.2

abbrev Wit := Nat × Nat × List Nat
abbrev Item := List Nat × List Nat × List Wit

def nextOK (n : Nat) (targets : List (List Nat)) (e : Item) : Bool :=
  screen n e.1 e.2.1 (e.2.2.map Prod.fst) && e.2.2.all fun w =>
    decide (w.2.1 < targets.length) &&
      checkGrowth n e.1 w.1 (targets[w.2.1]?.getD []) w.2.2

abbrev Catalog (n : Nat) (xs : List (List Nat)) (a : {l // l ∈ xs}) :=
  graph n a.val

theorem step {xs : List Item} {targets : List (List Nat)}
    (base : Covers 3 (Catalog n (xs.map Prod.fst)))
    (ok : xs.all (nextOK n targets) = true) :
    Covers 3 (Catalog (n+1) targets) := by
  apply lift_cover base
  rintro ⟨a, ha⟩ S hs
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
  have check := List.all_eq_true.mp ok e he
  rw [nextOK, Bool.and_eq_true] at check
  obtain ⟨m, hm, rfl⟩ := screen_sound check.1 hs
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
  have h := List.all_eq_true.mp check.2 w hw
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨lt, perm⟩ := h
  rw [List.getElem?_eq_getElem lt] at perm
  exact ⟨⟨targets[w.2.1], List.getElem_mem lt⟩, iso_of_checkGrowth perm⟩

theorem start {xs : List (List Nat)} (h : [] ∈ xs) : Covers 3 (Catalog 0 xs) := by
  intro D _ _
  have eq : Catalog 0 xs ⟨[], h⟩ = D := by
    ext i
    exact Fin.elim0 i
  exact ⟨⟨[], h⟩, eq ▸ ⟨SimpleGraph.Iso.refl⟩⟩

theorem append_ok {xs ys : List Item} {targets : List (List Nat)}
    (h : xs.all (nextOK n targets) = true) (g : ys.all (nextOK n targets) = true) :
    (xs ++ ys).all (nextOK n targets) = true := by rw [List.all_append, h, g]; rfl

end RamseyTiny

namespace RamseyTiny
open RamseyGrow
def v0 : List (List Nat) := [[]]
def v1 : List (List Nat) := [[0]]
def v2 : List (List Nat) := [[0, 0], [2, 1]]
def v3 : List (List Nat) := [[0, 0, 0], [4, 0, 1], [4, 4, 3]]
def v4 : List (List Nat) := [[8, 0, 0, 1], [8, 8, 0, 3], [8, 8, 8, 7], [4, 8, 1, 2], [12, 8, 1, 3], [12, 12, 3, 3]]
def v5 : List (List Nat) := [[8, 16, 0, 1, 2], [24, 16, 0, 1, 3], [8, 16, 16, 1, 6], [24, 16, 16, 1, 7], [24, 24, 0, 3, 3], [24, 8, 16, 3, 5], [24, 24, 16, 3, 7], [24, 24, 24, 7, 7], [12, 24, 17, 3, 6]]
def v6 : List (List Nat) := [[8, 16, 32, 1, 2, 4], [40, 16, 32, 1, 2, 5], [40, 48, 32, 1, 2, 7], [24, 48, 32, 1, 3, 6], [56, 48, 32, 1, 3, 7], [24, 48, 0, 33, 3, 10], [24, 48, 32, 33, 3, 14], [8, 48, 48, 1, 6, 6], [40, 48, 48, 1, 6, 7], [56, 48, 48, 1, 7, 7], [24, 48, 48, 33, 7, 14], [24, 40, 48, 3, 5, 6], [56, 40, 48, 3, 5, 7], [56, 56, 48, 3, 7, 7], [56, 56, 56, 7, 7, 7]]
def v7 : List (List Nat) := [[40, 16, 96, 65, 2, 5, 12], [40, 80, 96, 65, 2, 5, 14], [40, 112, 96, 65, 2, 7, 14], [40, 48, 96, 65, 66, 7, 28], [24, 48, 96, 65, 3, 6, 12], [24, 112, 96, 65, 3, 6, 14], [56, 112, 96, 65, 3, 7, 14], [24, 112, 96, 97, 3, 14, 14], [56, 112, 112, 65, 7, 7, 14]]
def v8 : List (List Nat) := [[40, 80, 224, 193, 130, 5, 14, 28], [168, 112, 224, 65, 130, 7, 14, 21], [56, 112, 224, 193, 131, 7, 14, 28]]
theorem base0 : Covers 3 (Catalog 0 v0) := start (by decide +kernel)

def t0 : List Item := [
  ([], [], [(0,0,[0])])]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem ok0 : t0.all (nextOK 0 v1) = true := by decide +kernel
theorem base1 : Covers 3 (Catalog 1 v1) := step (xs := t0) base0 ok0

def t1 : List Item := [
  ([0], [], [(0,0,[0, 1]), (1,1,[0, 1])])]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem ok1 : t1.all (nextOK 1 v2) = true := by decide +kernel
theorem base2 : Covers 3 (Catalog 2 v2) := step (xs := t1) base1 ok1

def t2 : List Item := [
  ([0, 0], [], [(0,0,[0, 1, 2]), (1,1,[0, 1, 2]), (2,1,[1, 0, 2]), (3,2,[0, 1, 2])]),
  ([2, 1], [], [(0,1,[0, 2, 1]), (1,2,[2, 0, 1]), (2,2,[0, 2, 1])])]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem ok2 : t2.all (nextOK 2 v3) = true := by decide +kernel
theorem base3 : Covers 3 (Catalog 3 v3) := step (xs := t2) base2 ok2

def t3 : List Item := [
  ([0, 0, 0], [7], [(1,0,[0, 1, 2, 3]), (2,0,[1, 0, 2, 3]), (3,1,[0, 1, 2, 3]), (4,0,[1, 2, 0, 3]), (5,1,[0, 2, 1, 3]), (6,1,[2, 0, 1, 3]), (7,2,[0, 1, 2, 3])]),
  ([4, 0, 1], [], [(0,0,[0, 1, 3, 2]), (1,1,[3, 2, 0, 1]), (2,3,[0, 1, 2, 3]), (3,4,[0, 1, 2, 3]), (4,1,[0, 2, 3, 1]), (6,4,[1, 2, 3, 0])]),
  ([4, 4, 3], [], [(0,1,[0, 1, 3, 2]), (1,4,[0, 1, 3, 2]), (2,4,[1, 0, 3, 2]), (3,5,[0, 1, 2, 3]), (4,2,[0, 1, 3, 2])])]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem ok3 : t3.all (nextOK 3 v4) = true := by decide +kernel
theorem base4 : Covers 3 (Catalog 4 v4) := step (xs := t3) base3 ok3

def t4 : List Item := [
  ([8, 0, 0, 1], [7, 14], [(2,0,[0, 1, 2, 3, 4]), (3,1,[0, 1, 2, 3, 4]), (4,0,[0, 2, 1, 3, 4]), (5,1,[0, 2, 1, 3, 4]), (6,2,[0, 1, 2, 3, 4]), (7,3,[0, 1, 2, 3, 4]), (10,1,[1, 3, 2, 4, 0]), (12,1,[1, 2, 3, 4, 0]), (14,3,[3, 1, 2, 0, 4])]),
  ([8, 8, 0, 3], [7], [(1,1,[0, 1, 2, 4, 3]), (2,1,[1, 0, 2, 4, 3]), (3,4,[0, 1, 2, 3, 4]), (4,2,[1, 2, 0, 4, 3]), (5,5,[0, 1, 2, 3, 4]), (6,5,[1, 0, 2, 3, 4]), (7,6,[0, 1, 2, 3, 4]), (12,3,[1, 2, 3, 4, 0])]),
  ([8, 8, 8, 7], [7], [(1,3,[0, 1, 2, 4, 3]), (2,3,[1, 0, 2, 4, 3]), (3,6,[0, 1, 2, 4, 3]), (4,3,[1, 2, 0, 4, 3]), (5,6,[0, 2, 1, 4, 3]), (6,6,[2, 0, 1, 4, 3]), (7,7,[0, 1, 2, 3, 4])]),
  ([4, 8, 1, 2], [], [(0,0,[0, 1, 3, 4, 2]), (1,2,[4, 0, 1, 3, 2]), (2,2,[0, 4, 3, 1, 2]), (3,5,[3, 4, 1, 2, 0]), (4,2,[1, 0, 4, 3, 2]), (6,5,[1, 4, 3, 2, 0]), (8,2,[0, 1, 3, 4, 2]), (9,5,[3, 2, 1, 4, 0]), (12,5,[1, 2, 3, 4, 0])]),
  ([12, 8, 1, 3], [], [(0,1,[0, 1, 3, 4, 2]), (1,3,[4, 3, 1, 0, 2]), (2,5,[3, 4, 1, 0, 2]), (3,6,[4, 3, 2, 0, 1]), (4,5,[0, 1, 4, 3, 2]), (6,8,[0, 1, 2, 3, 4]), (8,3,[0, 1, 3, 4, 2]), (12,6,[0, 2, 3, 4, 1])]),
  ([12, 12, 3, 3], [], [(0,4,[0, 1, 3, 4, 2]), (1,6,[4, 3, 0, 1, 2]), (2,6,[3, 4, 0, 1, 2]), (3,7,[3, 4, 0, 1, 2]), (4,6,[0, 1, 4, 3, 2]), (8,6,[0, 1, 3, 4, 2]), (12,7,[0, 1, 3, 4, 2])])]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem ok4 : t4.all (nextOK 4 v5) = true := by decide +kernel
theorem base5 : Covers 3 (Catalog 5 v5) := step (xs := t4) base4 ok4

def t5 : List Item := [
  ([8, 16, 0, 1, 2], [7, 14, 21, 28], [(4,0,[0, 1, 2, 3, 4, 5]), (5,1,[0, 1, 2, 3, 4, 5]), (6,1,[1, 0, 2, 4, 3, 5]), (7,2,[0, 1, 2, 3, 4, 5]), (12,1,[2, 1, 3, 5, 4, 0]), (14,2,[3, 1, 2, 0, 4, 5]), (20,1,[1, 2, 3, 4, 5, 0]), (21,2,[0, 4, 2, 3, 1, 5]), (28,2,[3, 4, 2, 0, 1, 5])]),
  ([24, 16, 0, 1, 3], [7, 14, 28], [(4,1,[0, 2, 1, 3, 5, 4]), (5,2,[5, 3, 4, 2, 0, 1]), (6,3,[0, 1, 2, 3, 4, 5]), (7,4,[0, 1, 2, 3, 4, 5]), (10,5,[0, 1, 2, 3, 4, 5]), (12,3,[1, 2, 3, 4, 5, 0]), (14,6,[0, 1, 2, 3, 4, 5]), (20,2,[0, 2, 4, 3, 5, 1]), (28,4,[1, 2, 3, 4, 5, 0])]),
  ([8, 16, 16, 1, 6], [7, 14], [(2,1,[1, 0, 2, 4, 5, 3]), (3,3,[0, 1, 2, 3, 5, 4]), (4,1,[1, 2, 0, 4, 5, 3]), (5,3,[0, 2, 1, 3, 5, 4]), (6,7,[0, 1, 2, 3, 4, 5]), (7,8,[0, 1, 2, 3, 4, 5]), (10,3,[2, 4, 3, 5, 0, 1]), (12,3,[2, 3, 4, 5, 0, 1]), (14,8,[3, 1, 2, 0, 4, 5])]),
  ([24, 16, 16, 1, 7], [7, 14], [(2,2,[0, 1, 2, 3, 5, 4]), (3,4,[0, 1, 2, 3, 5, 4]), (4,2,[0, 2, 1, 3, 5, 4]), (5,4,[0, 2, 1, 3, 5, 4]), (6,8,[0, 1, 2, 3, 5, 4]), (7,9,[0, 1, 2, 3, 4, 5]), (10,6,[1, 3, 2, 4, 5, 0]), (12,6,[1, 2, 3, 4, 5, 0]), (14,10,[0, 1, 2, 3, 4, 5])]),
  ([24, 24, 0, 3, 3], [7, 28], [(4,7,[1, 2, 0, 4, 5, 3]), (5,8,[5, 4, 3, 1, 2, 0]), (6,8,[4, 5, 3, 1, 2, 0]), (7,9,[4, 5, 3, 1, 2, 0]), (12,8,[1, 2, 3, 5, 4, 0]), (20,8,[1, 2, 3, 4, 5, 0]), (28,9,[1, 2, 3, 4, 5, 0])]),
  ([24, 8, 16, 3, 5], [7], [(1,2,[5, 3, 4, 0, 1, 2]), (2,3,[1, 0, 2, 4, 5, 3]), (3,8,[5, 4, 3, 1, 0, 2]), (4,3,[1, 2, 0, 5, 4, 3]), (5,8,[5, 3, 4, 0, 1, 2]), (6,11,[0, 1, 2, 3, 4, 5]), (7,12,[0, 1, 2, 3, 4, 5]), (12,6,[1, 2, 0, 5, 4, 3]), (18,6,[1, 0, 2, 4, 5, 3])]),
  ([24, 24, 16, 3, 7], [7], [(1,4,[0, 1, 2, 4, 5, 3]), (2,4,[1, 0, 2, 4, 5, 3]), (3,9,[4, 5, 3, 1, 0, 2]), (4,8,[1, 2, 0, 4, 5, 3]), (5,12,[0, 1, 2, 3, 5, 4]), (6,12,[1, 0, 2, 3, 5, 4]), (7,13,[0, 1, 2, 3, 4, 5]), (12,10,[1, 2, 0, 5, 4, 3])]),
  ([24, 24, 24, 7, 7], [7], [(1,9,[0, 1, 2, 4, 5, 3]), (2,9,[1, 0, 2, 4, 5, 3]), (3,13,[0, 1, 2, 4, 5, 3]), (4,9,[1, 2, 0, 4, 5, 3]), (5,13,[0, 2, 1, 4, 5, 3]), (6,13,[2, 0, 1, 4, 5, 3]), (7,14,[0, 1, 2, 3, 4, 5])]),
  ([12, 24, 17, 3, 6], [], [(0,5,[0, 1, 3, 4, 5, 2]), (1,6,[5, 0, 1, 3, 4, 2]), (2,6,[0, 5, 4, 3, 1, 2]), (3,10,[4, 5, 0, 1, 3, 2]), (4,6,[1, 0, 5, 4, 3, 2]), (6,10,[0, 5, 4, 3, 1, 2]), (8,6,[1, 3, 4, 5, 0, 2]), (12,10,[1, 0, 5, 4, 3, 2]), (16,6,[0, 1, 3, 4, 5, 2]), (17,10,[4, 3, 1, 0, 5, 2]), (24,10,[0, 1, 3, 4, 5, 2])])]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem ok5 : t5.all (nextOK 5 v6) = true := by decide +kernel
theorem base6 : Covers 3 (Catalog 6 v6) := step (xs := t5) base5 ok5

def t6 : List Item := [
  ([8, 16, 32, 1, 2, 4], [7, 14, 21, 28, 35, 42, 49, 56], []),
  ([40, 16, 32, 1, 2, 5], [7, 14, 21, 28, 42, 56], [(12,0,[0, 1, 2, 3, 4, 5, 6]), (14,1,[0, 1, 2, 3, 4, 5, 6]), (28,1,[0, 4, 2, 3, 1, 5, 6])]),
  ([40, 48, 32, 1, 2, 7], [7, 14, 21, 28, 56], [(12,1,[2, 1, 3, 5, 4, 6, 0]), (14,2,[0, 1, 2, 3, 4, 5, 6]), (20,1,[1, 2, 3, 4, 5, 6, 0]), (21,2,[1, 0, 2, 4, 3, 5, 6]), (28,3,[0, 1, 2, 3, 4, 5, 6])]),
  ([24, 48, 32, 1, 3, 6], [7, 14, 28, 56], [(10,1,[0, 6, 4, 5, 3, 1, 2]), (12,4,[0, 1, 2, 3, 4, 5, 6]), (14,5,[0, 1, 2, 3, 4, 5, 6]), (20,1,[1, 2, 0, 4, 6, 5, 3]), (28,5,[2, 3, 4, 5, 6, 0, 1])]),
  ([56, 48, 32, 1, 3, 7], [7, 14, 28, 56], [(10,2,[5, 6, 4, 0, 2, 1, 3]), (12,5,[1, 2, 3, 4, 5, 6, 0]), (14,6,[0, 1, 2, 3, 4, 5, 6]), (20,2,[1, 2, 0, 4, 6, 5, 3]), (28,6,[1, 2, 3, 4, 5, 6, 0])]),
  ([24, 48, 0, 33, 3, 10], [7, 14, 28, 37, 52], [(4,0,[0, 2, 1, 3, 5, 6, 4]), (5,1,[6, 0, 4, 2, 3, 5, 1]), (6,1,[0, 6, 4, 5, 3, 2, 1]), (7,2,[5, 6, 4, 0, 2, 3, 1]), (12,1,[2, 0, 4, 6, 5, 3, 1]), (14,2,[0, 6, 4, 5, 3, 2, 1]), (20,1,[2, 3, 4, 5, 6, 0, 1]), (28,2,[2, 0, 4, 6, 5, 3, 1]), (36,1,[0, 2, 4, 3, 5, 6, 1]), (37,2,[5, 3, 4, 2, 0, 6, 1]), (52,2,[0, 2, 4, 3, 5, 6, 1])]),
  ([24, 48, 32, 33, 3, 14], [7, 14, 28], [(4,1,[0, 2, 1, 3, 5, 6, 4]), (5,3,[5, 3, 4, 2, 0, 6, 1]), (6,5,[0, 1, 2, 3, 4, 6, 5]), (7,6,[0, 1, 2, 3, 4, 6, 5]), (10,2,[0, 6, 4, 5, 3, 1, 2]), (12,5,[3, 4, 5, 6, 0, 1, 2]), (14,7,[0, 1, 2, 3, 4, 5, 6]), (20,3,[0, 2, 4, 3, 5, 6, 1]), (28,6,[2, 3, 4, 5, 6, 0, 1])]),
  ([8, 48, 48, 1, 6, 6], [7, 14, 49, 56], []),
  ([40, 48, 48, 1, 6, 7], [7, 14, 56], [(10,5,[3, 1, 2, 0, 5, 6, 4]), (12,5,[3, 2, 1, 0, 5, 6, 4]), (14,7,[0, 5, 6, 4, 2, 3, 1])]),
  ([56, 48, 48, 1, 7, 7], [7, 14, 56], [(10,7,[1, 3, 2, 4, 5, 6, 0]), (12,7,[1, 2, 3, 4, 5, 6, 0]), (14,8,[0, 1, 2, 3, 4, 5, 6])]),
  ([24, 48, 48, 33, 7, 14], [7, 14], [(2,2,[0, 1, 2, 3, 5, 6, 4]), (3,6,[0, 1, 2, 3, 5, 6, 4]), (4,2,[0, 2, 1, 3, 5, 6, 4]), (5,6,[0, 2, 1, 3, 5, 6, 4]), (6,7,[0, 5, 6, 4, 3, 1, 2]), (7,8,[0, 1, 2, 3, 4, 6, 5]), (10,6,[3, 1, 2, 0, 6, 5, 4]), (12,6,[3, 2, 1, 0, 6, 5, 4]), (14,8,[3, 1, 2, 0, 6, 4, 5])]),
  ([24, 40, 48, 3, 5, 6], [7, 56], [(12,3,[3, 4, 5, 6, 0, 1, 2]), (18,3,[3, 5, 4, 0, 6, 1, 2]), (33,3,[5, 3, 4, 0, 1, 6, 2])]),
  ([56, 40, 48, 3, 5, 7], [7, 56], [(12,6,[1, 2, 0, 6, 4, 5, 3]), (18,6,[1, 0, 2, 4, 6, 5, 3])]),
  ([56, 56, 48, 3, 7, 7], [7, 56], [(12,8,[1, 2, 0, 6, 4, 5, 3])]),
  ([56, 56, 56, 7, 7, 7], [7, 56], [])]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem ok6 : t6.all (nextOK 6 v7) = true := by decide +kernel
theorem base7 : Covers 3 (Catalog 7 v7) := step (xs := t6) base6 ok6

def t7 : List Item := [
  ([40, 16, 96, 65, 2, 5, 12], [7, 14, 21, 28, 42, 56, 67, 81, 98, 112], []),
  ([40, 80, 96, 65, 2, 5, 14], [7, 14, 21, 28, 42, 56, 81, 112], [(28,0,[0, 1, 2, 3, 4, 5, 6, 7])]),
  ([40, 112, 96, 65, 2, 7, 14], [7, 14, 21, 28, 56, 81, 112], [(20,0,[0, 6, 7, 5, 1, 3, 2, 4]), (21,1,[0, 1, 2, 3, 4, 5, 6, 7]), (28,1,[3, 1, 2, 0, 4, 6, 5, 7])]),
  ([40, 48, 96, 65, 66, 7, 28], [7, 14, 21, 28, 56, 67], [(14,1,[3, 1, 2, 0, 4, 6, 7, 5]), (21,1,[1, 3, 2, 4, 0, 6, 7, 5])]),
  ([24, 48, 96, 65, 3, 6, 12], [7, 14, 28, 56, 67, 97, 112], []),
  ([24, 112, 96, 65, 3, 6, 14], [7, 14, 28, 56, 97, 112], []),
  ([56, 112, 96, 65, 3, 7, 14], [7, 14, 28, 56, 112], [(20,1,[0, 2, 1, 3, 7, 5, 6, 4]), (28,2,[0, 1, 2, 3, 4, 5, 6, 7])]),
  ([24, 112, 96, 97, 3, 14, 14], [7, 14, 28, 97, 112], []),
  ([56, 112, 112, 65, 7, 7, 14], [7, 14, 56, 112], [])]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem ok7 : t7.all (nextOK 7 v8) = true := by decide +kernel
theorem base8 : Covers 3 (Catalog 8 v8) := step (xs := t7) base7 ok7

end RamseyTiny

namespace RamseyDirect12
open SimpleGraph RamseyMask

-- In the exact order of the final seed layer in opt17_small.json.
def v8 : List (List Nat) :=
  [[40,80,224,193,130,5,14,28],
   [168,112,224,65,130,7,14,21],
   [56,112,224,193,131,7,14,28]]

-- Check the three degree sums directly, without computing edge finsets.
set_option maxHeartbeats 2000000 in
private theorem totals : ∀ i : Fin 3,
    (∑ x : Fin 8, (graph 8 (v8[i.val]?.getD [])).degree x) = 20 + 2 * i.val := by
  decide +kernel

theorem h8 (h : RamseyGrow.Covers 3 (fun i : Fin 3 => graph 8 (v8[i.val]?.getD [])))
    (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (small : Gᶜ.CliqueFree 4) : 10 ≤ G.edgeFinset.card := by
  obtain ⟨i, ⟨e⟩⟩ := h G tri small
  have count := totals i
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges, e.card_edgeFinset_eq] at count
  omega

end RamseyDirect12

/- Elementary upper bounds R(3,3) ≤ 6, R(3,4) ≤ 9 and R(3,5) ≤ 14. -/

namespace RamseySmall

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {k : ℕ}

-- An independent k-set among the non-neighbours extends by the deleted vertex.
theorem peel (G : SimpleGraph V) (h3 : G.CliqueFree 3)
    (hk : Gᶜ.CliqueFree (k + 1)) (v : V) :
    (G.induce (Gᶜ.neighborSet v)).CliqueFree 3 ∧
    (G.induce (Gᶜ.neighborSet v))ᶜ.CliqueFree k := by
  have eq : (G.induce (Gᶜ.neighborSet v))ᶜ = Gᶜ.induce (Gᶜ.neighborSet v) := by
    ext x y
    change (x ≠ y ∧ ¬G.Adj x.val y.val) ↔ (x.val ≠ y.val ∧ ¬G.Adj x.val y.val)
    exact ⟨fun h => ⟨fun e => h.1 (Subtype.ext e), h.2⟩,
      fun h => ⟨fun e => h.1 (congrArg Subtype.val e), h.2⟩⟩
  rw [eq, cliqueFree_induce_iff, cliqueFree_induce_iff]
  refine ⟨h3.cliqueFreeOn, ?_⟩
  intro t ht hc
  exact hk (insert v t) (hc.insert (fun _ hb => ht hb))

variable [Fintype V]

-- In a triangle-free graph every open neighbourhood is independent.
theorem degree_lt (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : G.CliqueFree 3) (hk : Gᶜ.CliqueFree k) (v : V) : G.degree v < k := by
  have independent : Gᶜ.IsClique (G.neighborFinset v) := by
    rw [G.coe_neighborFinset, G.isClique_compl]
    exact G.isIndepSet_neighborSet_of_triangleFree h3 v
  exact lt_of_not_ge fun h => hk.mono h (G.neighborFinset v) ⟨independent, rfl⟩

theorem r33_card (G : SimpleGraph V) (h3 : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 3) :
    Fintype.card V ≤ 5 := by
  by_contra! many
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  have lo := degree_lt G h3 hc v
  have hi := degree_lt Gᶜ hc (by simpa using h3 : Gᶜᶜ.CliqueFree 3) v
  rw [G.degree_compl] at hi
  omega

theorem r34_card (G : SimpleGraph V) (h3 : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 4) :
    Fintype.card V ≤ 8 := by
  by_contra! many
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  -- Equality would force a cubic graph on nine vertices.
  have forced (w : V) : G.degree w = 3 ∧ Fintype.card V = 9 := by
    have up := degree_lt G h3 hc w
    obtain ⟨ht, hi⟩ := peel G h3 hc w
    have rem := r33_card _ ht hi
    rw [Gᶜ.card_neighborSet_eq_degree, G.degree_compl] at rem
    omega
  have deg (w : V) : G.degree w = 3 := (forced w).1
  have handshake := G.sum_degrees_eq_twice_card_edges
  simp only [deg, sum_const, card_univ, nsmul_eq_mul, (forced v).2] at handshake
  omega

theorem r35_card (G : SimpleGraph V) (h3 : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 5) :
    Fintype.card V ≤ 13 := by
  by_contra! many
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  have up := degree_lt G h3 hc v
  obtain ⟨ht, hi⟩ := peel G h3 hc v
  have rem := r34_card _ ht hi
  rw [Gᶜ.card_neighborSet_eq_degree, G.degree_compl] at rem
  omega

theorem r35_of_card (G : SimpleGraph V) (card : 14 ≤ Fintype.card V)
    (h3 : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 5) : False :=
  (Nat.not_lt_of_ge (r35_card G h3 hc)) card

theorem r35 : ∀ G : SimpleGraph (Fin 14), G.CliqueFree 3 → Gᶜ.CliqueFree 5 → False :=
  fun G => r35_of_card G (by simp)

end RamseySmall

/- Removing a vertex and its neighbourhood leaves a smaller Ramsey graph.
This also reconstructs the entire labelled extension, including repeated rows. -/
namespace RamseyRoot
open SimpleGraph Finset
open scoped Classical

variable {V I : Type} [Fintype V] {n d k : ℕ}

abbrev Nodes (n d : ℕ) := Option (Fin n ⊕ Fin d)

def build (A : SimpleGraph (Fin n)) (R : Fin d → Finset (Fin n)) : SimpleGraph (Nodes n d) where
  Adj
    | some (.inl x), some (.inl y) => A.Adj x y
    | some (.inl x), some (.inr i) => x ∈ R i
    | some (.inr i), some (.inl x) => x ∈ R i
    | none, some (.inr _) => True
    | some (.inr _), none => True
    | _, _ => False
  symm := by
    constructor
    rintro (_ | (x | i)) (_ | (y | j)) h <;> first | exact h | exact SimpleGraph.Adj.symm h
  loopless := by
    constructor
    rintro (_ | (x | i)) h
    · exact h
    · exact A.loopless.irrefl x h
    · exact h

def admissible (A : SimpleGraph (Fin n)) (R : Fin d → Finset (Fin n)) (k : ℕ) : Prop :=
  (∀ i, Aᶜ.IsClique (R i)) ∧
  ∀ (S : Finset (Fin n)) (T : Finset (Fin d)), Aᶜ.IsClique S →
    (∀ i ∈ T, Disjoint S (R i)) → S.card + T.card ≤ k

theorem necessary (A : SimpleGraph (Fin n)) (R : Fin d → Finset (Fin n))
    (tri : (build A R).CliqueFree 3) (small : (build A R)ᶜ.CliqueFree (k+1)) :
    admissible A R k := by
  let p : Fin n ↪ Nodes n d := ⟨fun x => some (.inl x), by intro x y; simp⟩
  let q : Fin d ↪ Nodes n d := ⟨fun i => some (.inr i), by intro x y; simp⟩
  constructor
  · intro i x hx y hy hxy
    exact ⟨hxy, fun edge => tri {q i, p x, p y} (is3Clique_triple_iff.mpr ⟨hx, hy, edge⟩)⟩
  intro S T hS misses
  have apart : Disjoint (S.map p) (T.map q) := by
    apply Finset.disjoint_left.mpr
    intro z hz ht
    obtain ⟨x, _, rfl⟩ := mem_map.mp hz
    obtain ⟨i, _, hi⟩ := mem_map.mp ht
    change some (Sum.inr i : Fin n ⊕ Fin d) = some (.inl x) at hi
    simp at hi
  have ind : (build A R)ᶜ.IsClique (S.map p ∪ T.map q : Finset (Nodes n d)) := by
    intro x hx y hy hxy
    refine ⟨hxy, ?_⟩
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
      exact (hS hu hv (fun h => hxy (congrArg p h))).2
    · obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hy
      exact Finset.disjoint_left.mp (misses i hi) hu
    · obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hy
      exact Finset.disjoint_left.mp (misses i hi) hu
    · obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      obtain ⟨j, _, rfl⟩ := mem_map.mp hy
      exact id
  have size : (S.map p ∪ T.map q).card = S.card + T.card := by
    rw [Finset.card_union_of_disjoint apart, card_map, card_map]
  by_contra! lt
  exact small.mono (show k+1 ≤ (S.map p ∪ T.map q).card by omega) _ ⟨ind, rfl⟩

theorem reconstruct (A : I → SimpleGraph (Fin n))
    (cover : ∀ H : SimpleGraph (Fin n), H.CliqueFree 3 → Hᶜ.CliqueFree k →
      ∃ i, Nonempty (A i ≃g H))
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (card : Fintype.card V = n+d+1)
    (deg : G.degree v = d) (tri : G.CliqueFree 3) (small : Gᶜ.CliqueFree (k+1)) :
    ∃ (i : I) (R : Fin d → Finset (Fin n)), admissible (A i) R k ∧ Nonempty (build (A i) R ≃g G) := by
  let H := G.induce (Gᶜ.neighborSet v)
  have triH : H.CliqueFree 3 := by
    unfold H
    rw [cliqueFree_induce_iff]
    exact tri.cliqueFreeOn
  have smallH : Hᶜ.CliqueFree k := by
    have eq : Hᶜ = Gᶜ.induce (Gᶜ.neighborSet v) := by
      ext x y
      change (x ≠ y ∧ ¬G.Adj x.val y.val) ↔ (x.val ≠ y.val ∧ ¬G.Adj x.val y.val)
      exact ⟨fun h => ⟨fun e => h.1 (Subtype.ext e), h.2⟩,
        fun h => ⟨fun e => h.1 (congrArg Subtype.val e), h.2⟩⟩
    rw [eq, cliqueFree_induce_iff]
    intro s hs hc
    exact small _ (hc.insert (fun _ h => hs h))
  let a : Fin n ≃ Gᶜ.neighborSet v := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Gᶜ.card_neighborSet_eq_degree v, G.degree_compl v, card, deg]
    omega)
  let q : Fin d ≃ G.neighborSet v := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, G.card_neighborSet_eq_degree v, deg])
  let iso := SimpleGraph.Iso.comap a H
  let emb : (H.comap a)ᶜ ↪g Hᶜ := SimpleGraph.Embedding.complEquiv iso.toEmbedding
  obtain ⟨i, ⟨e⟩⟩ := cover (H.comap a) (CliqueFree.comap iso.toEmbedding.isContained triH)
    (CliqueFree.comap emb.isContained smallH)
  let p := (e.trans iso).toEquiv
  have old (x y : Fin n) : G.Adj (p x) (p y) ↔ (A i).Adj x y := (e.trans iso).map_rel_iff
  have out (x : Fin n) : Gᶜ.Adj v (p x) := (p x).property
  have hit (j : Fin d) : G.Adj v (q j) := (q j).property
  have sep (x : Fin n) (j : Fin d) : (p x).val ≠ (q j).val := by
    intro eq
    exact (out x).2 (eq.symm ▸ hit j)
  let f : Nodes n d → V
    | none => v
    | some (.inl x) => p x
    | some (.inr j) => q j
  have inj : Function.Injective f := by
    rintro (_ | (x | r)) (_ | (y | s)) h
    · rfl
    · exact ((out y).1 h).elim
    · exact ((hit s).ne h).elim
    · exact ((out x).1 h.symm).elim
    · rw [p.injective (Subtype.ext h)]
    · exact (sep x s h).elim
    · exact ((hit r).ne h.symm).elim
    · exact (sep y r h.symm).elim
    · rw [q.injective (Subtype.ext h)]
  let b := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj, by simp [Nodes, card]⟩)
  let R := fun j : Fin d => univ.filter fun x : Fin n => G.Adj (p x) (q j)
  have memR (x : Fin n) (j : Fin d) : x ∈ R j ↔ G.Adj (p x) (q j) := by simp [R]
  have u : build (A i) R ≃g G := by
    refine ⟨b, ?_⟩
    rintro (_ | (x | r)) (_ | (y | s))
    · exact iff_false_intro (G.loopless.irrefl v)
    · exact iff_false_intro (out y).2
    · exact iff_true_intro (hit s)
    · exact iff_false_intro (fun h => (out x).2 (SimpleGraph.Adj.symm h))
    · exact old x y
    · exact (memR x s).symm
    · exact iff_true_intro (hit r).symm
    · exact (G.adj_comm _ _).trans (memR y r).symm
    · exact iff_false_intro fun h => tri {v, (q r).val, (q s).val}
        (is3Clique_triple_iff.mpr ⟨hit r, hit s, h⟩)
  have c : (build (A i) R)ᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv u.toEmbedding
  exact ⟨i, R, necessary _ _ (CliqueFree.comap u.toEmbedding.isContained tri)
    (CliqueFree.comap c.isContained small), ⟨u⟩⟩

end RamseyRoot

namespace RamseyRoot
open SimpleGraph Finset
open scoped Classical

variable {n d : ℕ} (A : SimpleGraph (Fin n)) (R : Fin d → Finset (Fin n))

def old : Fin n ↪ Nodes n d := ⟨fun x => some (.inl x), by intro x y; simp⟩
def row : Fin d ↪ Nodes n d := ⟨fun i => some (.inr i), by intro x y; simp⟩

theorem row_degree [DecidableRel (build A R).Adj] (i : Fin d) :
    (build A R).degree (row i) = (R i).card + 1 := by
  have eq : (build A R).neighborFinset (row i) = insert none ((R i).map old) := by
    ext x
    rw [mem_neighborFinset, mem_insert, mem_map]
    rcases x with _ | (x | j)
    · exact iff_of_true trivial (Or.inl rfl)
    · change x ∈ R i ↔ some (Sum.inl x : Fin n ⊕ Fin d) = none ∨
        ∃ y ∈ R i, some (Sum.inl y : Fin n ⊕ Fin d) = some (.inl x)
      simp
    · change False ↔ some (Sum.inr j : Fin n ⊕ Fin d) = none ∨
        ∃ y ∈ R i, some (Sum.inl y : Fin n ⊕ Fin d) = some (.inr j)
      simp
  have fresh : (none : Nodes n d) ∉ (R i).map old := by
    intro h
    obtain ⟨x, _, hx⟩ := mem_map.mp h
    change some (Sum.inl x : Fin n ⊕ Fin d) = none at hx
    simp at hx
  rw [← card_neighborFinset_eq_degree, eq, card_insert_of_notMem fresh, card_map]

def hits (x : Fin n) := univ.filter fun j => x ∈ R j

theorem old_degree [DecidableRel (build A R).Adj] [DecidableRel A.Adj] (x : Fin n) :
    (build A R).degree (old x) = A.degree x + (hits R x).card := by
  have eq : (build A R).neighborFinset (old x) =
      (A.neighborFinset x).map old ∪ (hits R x).map row := by
    ext y
    rw [mem_neighborFinset, mem_union, mem_map, mem_map]
    rcases y with _ | (y | j)
    · change False ↔ (∃ z ∈ A.neighborFinset x, some (Sum.inl z : Fin n ⊕ Fin d) = none) ∨
        ∃ r ∈ hits R x, some (Sum.inr r : Fin n ⊕ Fin d) = none
      simp
    · change A.Adj x y ↔ (∃ z ∈ A.neighborFinset x, some (Sum.inl z : Fin n ⊕ Fin d) = some (.inl y)) ∨
        ∃ r ∈ hits R x, some (Sum.inr r : Fin n ⊕ Fin d) = some (.inl y)
      simp
    · change x ∈ R j ↔ (∃ z ∈ A.neighborFinset x, some (Sum.inl z : Fin n ⊕ Fin d) = some (.inr j)) ∨
        ∃ r ∈ hits R x, some (Sum.inr r : Fin n ⊕ Fin d) = some (.inr j)
      simp [hits]
  have apart : Disjoint ((A.neighborFinset x).map old) ((hits R x).map row : Finset (Nodes n d)) := by
    apply Finset.disjoint_left.mpr
    intro z hz ht
    obtain ⟨y, _, rfl⟩ := mem_map.mp hz
    obtain ⟨j, _, hj⟩ := mem_map.mp ht
    change some (Sum.inr j : Fin n ⊕ Fin d) = some (.inl y) at hj
    simp at hj
  rw [← card_neighborFinset_eq_degree, eq, card_union_of_disjoint apart, card_map, card_map,
    card_neighborFinset_eq_degree]

theorem total_hits : ∑ x, (hits R x).card = ∑ i, (R i).card := by
  simp only [hits, Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.card_filter]
  simp

theorem regular_core {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : SimpleGraph (Fin 15)) [DecidableRel B.Adj] (S : Fin 6 → Finset (Fin 15))
    (iso : build B S ≃g G) (reg : G.IsRegularOfDegree 6) :
    (∀ j, (S j).card = 5) ∧ (∀ x, B.degree x + (hits S x).card = 6) ∧
    B.edgeFinset.card = 30 := by
  have r (j : Fin 6) : (S j).card = 5 := by
    have h := reg (iso (row j))
    rw [iso.degree_eq, row_degree] at h
    omega
  have s (x : Fin 15) : B.degree x + (hits S x).card = 6 := by
    rw [← old_degree, ← iso.degree_eq]
    exact reg _
  refine ⟨r, s, ?_⟩
  have sum : (∑ x, (B.degree x + (hits S x).card)) = ∑ _x : Fin 15, 6 :=
    Finset.sum_congr rfl (fun x _ => s x)
  rw [Finset.sum_add_distrib, total_hits, B.sum_degrees_eq_twice_card_edges] at sum
  simp [r] at sum
  omega

end RamseyRoot

namespace RamseyDirect12
open SimpleGraph Finset RamseyRoot
open scoped Classical

-- If all twelve degrees were three, removing a vertex and its neighbours
-- would leave a triangle-free eight-vertex core with only nine edges.
theorem degree_four
    (h8 : ∀ (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj],
      G.CliqueFree 3 → Gᶜ.CliqueFree 4 → 10 ≤ G.edgeFinset.card)
    (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (small : Gᶜ.CliqueFree 5) : ∃ v, G.degree v = 4 := by
  by_contra! never
  have cubic (v : Fin 12) : G.degree v = 3 := by
    have hi := RamseySmall.degree_lt G tri small v
    obtain ⟨ht, hs⟩ := RamseySmall.peel G tri small v
    have low := RamseySmall.r34_card _ ht hs
    rw [Gᶜ.card_neighborSet_eq_degree, G.degree_compl, Fintype.card_fin] at low
    have miss := never v
    omega
  let Core := {H : SimpleGraph (Fin 8) // H.CliqueFree 3 ∧ Hᶜ.CliqueFree 4}
  let core : Core → SimpleGraph (Fin 8) := Subtype.val
  have all (H : SimpleGraph (Fin 8)) (ht : H.CliqueFree 3) (hs : Hᶜ.CliqueFree 4) :
      ∃ i, Nonempty (core i ≃g H) := ⟨⟨H, ht, hs⟩, ⟨SimpleGraph.Iso.refl⟩⟩
  obtain ⟨i, R, _, ⟨e⟩⟩ := reconstruct (k := 4) (d := 3) core all G 0
    (Fintype.card_fin _) (cubic 0) tri small
  have sizes (j : Fin 3) : (R j).card = 2 := by
    have h := cubic (e (row j))
    rw [e.degree_eq, row_degree] at h
    omega
  have oldSum : (∑ x, ((core i).degree x + (hits R x).card)) = ∑ _x : Fin 8, 3 := by
    apply Finset.sum_congr rfl
    intro x _
    rw [← old_degree, ← e.degree_eq]
    exact cubic _
  rw [Finset.sum_add_distrib, total_hits, (core i).sum_degrees_eq_twice_card_edges] at oldSum
  simp [sizes] at oldSum
  have bound := h8 (core i) i.property.1 i.property.2
  omega

theorem direct {I J : Type}
    (h8 : ∀ (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj],
      G.CliqueFree 3 → Gᶜ.CliqueFree 4 → 10 ≤ G.edgeFinset.card)
    (A : I → SimpleGraph (Fin 7)) (B : J → SimpleGraph (Fin 12))
    (base : ∀ H : SimpleGraph (Fin 7), H.CliqueFree 3 → Hᶜ.CliqueFree 4 →
      ∃ i, Nonempty (A i ≃g H))
    (extend : ∀ i (R : Fin 4 → Finset (Fin 7)), admissible (A i) R 4 →
      ∃ j, Nonempty (B j ≃g build (A i) R))
    (G : SimpleGraph (Fin 12)) (tri : G.CliqueFree 3) (small : Gᶜ.CliqueFree 5) :
    ∃ j, Nonempty (B j ≃g G) := by
  obtain ⟨v, dv⟩ := degree_four h8 G tri small
  obtain ⟨i, R, ok, ⟨iso⟩⟩ := reconstruct (k := 4) A base G v (Fintype.card_fin _) dv tri small
  obtain ⟨j, ⟨e⟩⟩ := extend i R ok
  exact ⟨j, ⟨e.trans iso⟩⟩

end RamseyDirect12

/- Check a relabelling from a rooted extension to a graph given by masks.
    The permutation lists core vertices, then neighbours, then the root. -/
namespace RamseyFour
open SimpleGraph RamseyRoot RamseyMask

variable {n d : Nat}

private def nodes (n d : Nat) : List (Nodes n d) :=
  none :: ((List.finRange n).map (fun x => some (.inl x)) ++
           (List.finRange d).map (fun i => some (.inr i)))

private theorem mem_nodes (x : Nodes n d) : x ∈ nodes n d := by
  rcases x with _ | (x | i) <;> simp [nodes]

private def idx : Nodes n d → Nat
  | none => n + d
  | some (.inl x) => x.val
  | some (.inr i) => n + i.val

private def edgeBit (a : List Nat) (i j : Nat) : Bool :=
  i != j && (a[i]?.getD 0).testBit j && (a[j]?.getD 0).testBit i

private theorem edgeBit_iff (a : List Nat) (i j : Fin n) :
    (graph n a).Adj i j ↔ edgeBit a i.val j.val = true := by
  have ne : i ≠ j ↔ i.val ≠ j.val := ⟨Fin.val_ne_of_ne, Fin.ne_of_val_ne⟩
  simp only [graph, edgeBit, ne, Bool.and_eq_true, bne_iff_ne, and_assoc]

private def buildBit (a r : List Nat) : Nodes n d → Nodes n d → Bool
  | some (.inl x), some (.inl y) => edgeBit a x.val y.val
  | some (.inl x), some (.inr i) => (r[i.val]?.getD 0).testBit x.val
  | some (.inr i), some (.inl x) => (r[i.val]?.getD 0).testBit x.val
  | none, some (.inr _) => true
  | some (.inr _), none => true
  | _, _ => false

private theorem buildBit_iff (a r : List Nat) (i j : Nodes n d) :
    (build (graph n a) (fun k : Fin d => maskSet n (r[k.val]?.getD 0))).Adj i j ↔
      buildBit a r i j = true := by
  rcases i with _ | (x | u) <;> rcases j with _ | (y | v) <;>
    simp [build, buildBit, edgeBit_iff]

def checkRoot (n d : Nat) (a r b p : List Nat) : Bool :=
  (nodes n d).all fun i =>
    let u := p[idx i]?.getD (n + d + 1)
    decide (u < n + d + 1) && (nodes n d).all fun j =>
      let v := p[idx j]?.getD (n + d + 1)
      (decide (i = j) || u != v) && (edgeBit b u v == buildBit a r i j)

theorem iso_of_checkRoot {a r b p : List Nat} (ok : checkRoot n d a r b p = true) :
    Nonempty (graph (n + d + 1) b ≃g
      build (graph n a) (fun j : Fin d => maskSet n (r[j.val]?.getD 0))) := by
  simp only [checkRoot, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at ok
  let f : Nodes n d → Fin (n + d + 1) := fun i =>
    ⟨p[idx i]?.getD (n + d + 1), (ok i (mem_nodes i)).1⟩
  have injective : Function.Injective f := by
    intro i j hij
    exact ((ok i (mem_nodes i)).2 j (mem_nodes j)).1.resolve_right
      (fun h => h (congrArg Fin.val hij))
  let e := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨injective, by simp [Nodes]⟩)
  have forward : build (graph n a) (fun j : Fin d => maskSet n (r[j.val]?.getD 0)) ≃g
      graph (n + d + 1) b := by
    refine ⟨e, ?_⟩
    intro i j
    change (graph (n + d + 1) b).Adj (f i) (f j) ↔ _
    rw [edgeBit_iff, buildBit_iff]
    exact iff_of_eq (congrArg (fun z : Bool => z = true)
      (((ok i (mem_nodes i)).2 j (mem_nodes j)).2))
  exact ⟨forward.symm⟩

end RamseyFour

namespace RamseyDirect
open SimpleGraph RamseyMask RamseyRoot

def a0 : List Nat := [1094, 2089, 177, 210, 2316, 262, 521, 1548, 1584, 2496, 385, 530]
def a1 : List Nat := [198, 2089, 305, 82, 140, 1542, 1289, 529, 2628, 416, 2144, 1282]
def a2 : List Nat := [198, 2089, 305, 82, 1164, 1542, 1289, 529, 2628, 416, 2160, 1282]
def a3 : List Nat := [198, 1065, 2097, 82, 140, 774, 265, 529, 1120, 2208, 2306, 1540]
def a4 : List Nat := [198, 2089, 561, 594, 1164, 262, 1289, 273, 224, 2060, 2128, 1538]
def a5 : List Nat := [198, 553, 1073, 1106, 652, 262, 777, 2321, 224, 2130, 2060, 1664]
def a6 : List Nat := [198, 553, 2097, 1106, 652, 1286, 777, 1297, 224, 2130, 2216, 1540]
def a7 : List Nat := [198, 553, 2097, 1106, 652, 1286, 777, 1297, 2272, 2130, 2216, 1796]
def a8 : List Nat := [198, 2089, 1073, 1106, 652, 774, 777, 273, 224, 2160, 2060, 1538]
def a9 : List Nat := [198, 2089, 1073, 1106, 652, 774, 777, 273, 1248, 2160, 2316, 1538]
def a10 : List Nat := [198, 2089, 1073, 1106, 652, 774, 777, 2321, 1248, 2160, 2316, 1666]
def a11 : List Nat := [70, 41, 305, 338, 2188, 646, 649, 1136, 1548, 2400, 2432, 1552]

def A (i : Fin 12) : SimpleGraph (Fin 12) :=
  match i.val with
  | 0 => graph 12 a0
  | 1 => graph 12 a1
  | 2 => graph 12 a2
  | 3 => graph 12 a3
  | 4 => graph 12 a4
  | 5 => graph 12 a5
  | 6 => graph 12 a6
  | 7 => graph 12 a7
  | 8 => graph 12 a8
  | 9 => graph 12 a9
  | 10 => graph 12 a10
  | _ => graph 12 a11

def records : List (Nat × List Nat) := [
  (1, [1164, 1298, 2272, 2577]),
  (1, [1410, 1553, 2160, 2188]),
  (3, [396, 1248, 1553, 2322]),
  (3, [594, 1548, 2272, 2313]),
  (3, [777, 1604, 2130, 2216]),
  (3, [785, 1136, 1164, 2434]),
  (4, [1696, 2316, 784, 2272]),
  (4, [1696, 2316, 785, 2272]),
  (4, [1696, 2316, 786, 2272]),
  (4, [1696, 2321, 1794, 2180]),
  (4, [1696, 2321, 1794, 2188]),
  (4, [1696, 2321, 1794, 2244]),
  (4, [1696, 770, 2272, 2313]),
  (4, [1696, 786, 2272, 2312]),
  (4, [1696, 786, 2272, 2313]),
  (4, [1696, 1794, 2240, 2313]),
  (4, [1696, 1794, 2244, 2305]),
  (4, [1696, 1794, 2244, 2313]),
  (4, [1696, 1794, 2272, 2313]),
  (4, [2316, 785, 1664, 2272]),
  (4, [2316, 785, 1666, 2272]),
  (4, [2321, 672, 1794, 2188]),
  (4, [2321, 736, 1794, 2188]),
  (8, [1184, 1794, 2188, 2320]),
  (8, [1184, 1794, 2188, 2321]),
  (8, [1248, 1794, 2188, 2320]),
  (8, [1248, 1794, 2188, 2321]),
  (8, [1297, 1664, 2272, 2308]),
  (8, [1297, 1664, 2272, 2316]),
  (8, [1297, 1666, 2272, 2308]),
  (8, [1297, 1666, 2272, 2316]),
  (11, [1065, 1554, 2118, 2433]),
  (11, [1094, 1553, 2089, 2434])]

private def Hit (i : Fin 12) (r : List Nat) : Prop :=
  ∃ t, Nonempty (Ramsey17.representatives t ≃g build (A i)
      (fun j : Fin 4 => maskSet 12 (r[j.val]?.getD 0)))

set_option maxHeartbeats 4000000 in
private theorem hit0 : Hit 1 [1164, 1298, 2272, 2577] := by
  refine ⟨1, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a1)
    (r := [1164, 1298, 2272, 2577]) (b := Ramsey17.a1) (p := [3, 13, 4, 2, 8, 12, 11, 7, 14, 1, 6, 5, 15, 10, 9, 16, 0]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1 : Hit 1 [1410, 1553, 2160, 2188] := by
  refine ⟨1, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a1)
    (r := [1410, 1553, 2160, 2188]) (b := Ramsey17.a1) (p := [3, 11, 4, 2, 8, 14, 13, 7, 12, 1, 5, 6, 9, 16, 10, 15, 0]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit2 : Hit 3 [396, 1248, 1553, 2322] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a3)
    (r := [396, 1248, 1553, 2322]) (b := Ramsey17.a4) (p := [5, 8, 7, 2, 12, 6, 1, 10, 9, 4, 11, 3, 16, 13, 14, 15, 0]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit3 : Hit 3 [594, 1548, 2272, 2313] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a3)
    (r := [594, 1548, 2272, 2313]) (b := Ramsey17.a4) (p := [5, 7, 8, 12, 2, 6, 10, 1, 4, 9, 3, 11, 16, 15, 13, 14, 0]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit4 : Hit 3 [777, 1604, 2130, 2216] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a3)
    (r := [777, 1604, 2130, 2216]) (b := Ramsey17.a4) (p := [6, 8, 7, 11, 3, 5, 9, 4, 1, 10, 2, 12, 13, 16, 15, 14, 0]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit5 : Hit 3 [785, 1136, 1164, 2434] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a3)
    (r := [785, 1136, 1164, 2434]) (b := Ramsey17.a4) (p := [6, 7, 8, 3, 11, 5, 4, 9, 10, 1, 12, 2, 13, 14, 15, 16, 0]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit6 : Hit 4 [1696, 2316, 784, 2272] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a4)
    (r := [1696, 2316, 784, 2272]) (b := Ramsey17.a4) (p := [2, 1, 8, 9, 15, 5, 16, 12, 7, 11, 0, 13, 14, 6, 3, 10, 4]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit7 : Hit 4 [1696, 2316, 785, 2272] := by
  refine ⟨0, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a4)
    (r := [1696, 2316, 785, 2272]) (b := Ramsey17.a0) (p := [12, 2, 6, 8, 14, 10, 9, 4, 5, 3, 0, 15, 16, 11, 13, 7, 1]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit8 : Hit 4 [1696, 2316, 786, 2272] := by
  refine ⟨1, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a4)
    (r := [1696, 2316, 786, 2272]) (b := Ramsey17.a1) (p := [1, 14, 12, 5, 9, 4, 16, 7, 3, 6, 0, 10, 15, 13, 11, 8, 2]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit9 : Hit 4 [1696, 2321, 1794, 2180] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a4)
    (r := [1696, 2321, 1794, 2180]) (b := Ramsey17.a4) (p := [9, 16, 15, 2, 8, 0, 1, 11, 13, 12, 5, 7, 14, 6, 10, 3, 4]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit10 : Hit 4 [1696, 2321, 1794, 2188] := by
  refine ⟨0, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a4)
    (r := [1696, 2321, 1794, 2188]) (b := Ramsey17.a0) (p := [8, 9, 14, 12, 6, 0, 2, 3, 15, 4, 10, 5, 16, 11, 7, 13, 1]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit11 : Hit 4 [1696, 2321, 1794, 2244] := by
  refine ⟨1, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a4)
    (r := [1696, 2321, 1794, 2244]) (b := Ramsey17.a1) (p := [5, 16, 9, 1, 12, 0, 14, 6, 10, 7, 4, 3, 15, 13, 8, 11, 2]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit12 : Hit 4 [1696, 770, 2272, 2313] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a4)
    (r := [1696, 770, 2272, 2313]) (b := Ramsey17.a2) (p := [9, 14, 0, 6, 4, 8, 10, 5, 11, 16, 1, 7, 15, 2, 13, 12, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit13 : Hit 4 [1696, 786, 2272, 2312] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a4)
    (r := [1696, 786, 2272, 2312]) (b := Ramsey17.a4) (p := [1, 5, 2, 10, 16, 8, 13, 9, 6, 12, 0, 14, 15, 7, 11, 4, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit14 : Hit 4 [1696, 786, 2272, 2313] := by
  refine ⟨0, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a4)
    (r := [1696, 786, 2272, 2313]) (b := Ramsey17.a0) (p := [13, 5, 1, 4, 16, 11, 14, 3, 6, 7, 0, 9, 15, 10, 8, 12, 2]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit15 : Hit 4 [1696, 1794, 2240, 2313] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a4)
    (r := [1696, 1794, 2240, 2313]) (b := Ramsey17.a2) (p := [5, 9, 4, 10, 1, 0, 13, 15, 8, 6, 7, 12, 16, 14, 3, 11, 2]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit16 : Hit 4 [1696, 1794, 2244, 2305] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a4)
    (r := [1696, 1794, 2244, 2305]) (b := Ramsey17.a4) (p := [10, 13, 16, 1, 2, 0, 5, 12, 14, 9, 8, 6, 15, 11, 7, 4, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit17 : Hit 4 [1696, 1794, 2244, 2313] := by
  refine ⟨0, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a4)
    (r := [1696, 1794, 2244, 2313]) (b := Ramsey17.a0) (p := [4, 14, 16, 13, 1, 0, 5, 7, 9, 3, 11, 6, 15, 8, 10, 12, 2]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit18 : Hit 4 [1696, 1794, 2272, 2313] := by
  refine ⟨3, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a4)
    (r := [1696, 1794, 2272, 2313]) (b := Ramsey17.a3) (p := [15, 4, 2, 16, 1, 13, 3, 11, 5, 12, 14, 6, 7, 8, 9, 10, 0]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit19 : Hit 4 [2316, 785, 1664, 2272] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a4)
    (r := [2316, 785, 1664, 2272]) (b := Ramsey17.a2) (p := [11, 2, 12, 14, 9, 3, 8, 5, 13, 6, 0, 16, 7, 10, 4, 15, 1]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit20 : Hit 4 [2316, 785, 1666, 2272] := by
  refine ⟨0, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a4)
    (r := [2316, 785, 1666, 2272]) (b := Ramsey17.a0) (p := [6, 10, 12, 5, 13, 2, 11, 3, 8, 4, 1, 7, 9, 14, 16, 15, 0]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit21 : Hit 4 [2321, 672, 1794, 2188] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a4)
    (r := [2321, 672, 1794, 2188]) (b := Ramsey17.a2) (p := [13, 7, 10, 12, 11, 1, 3, 5, 15, 6, 2, 14, 8, 4, 16, 9, 0]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit22 : Hit 4 [2321, 736, 1794, 2188] := by
  refine ⟨0, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a4)
    (r := [2321, 736, 1794, 2188]) (b := Ramsey17.a0) (p := [5, 11, 13, 6, 12, 1, 10, 4, 7, 3, 2, 8, 9, 16, 15, 14, 0]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit23 : Hit 8 [1184, 1794, 2188, 2320] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a8)
    (r := [1184, 1794, 2188, 2320]) (b := Ramsey17.a2) (p := [2, 11, 14, 12, 7, 8, 3, 16, 15, 13, 9, 10, 0, 5, 6, 1, 4]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit24 : Hit 8 [1184, 1794, 2188, 2321] := by
  refine ⟨3, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a8)
    (r := [1184, 1794, 2188, 2321]) (b := Ramsey17.a3) (p := [8, 5, 4, 10, 6, 13, 0, 12, 7, 9, 15, 3, 2, 11, 16, 14, 1]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit25 : Hit 8 [1248, 1794, 2188, 2320] := by
  refine ⟨3, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a8)
    (r := [1248, 1794, 2188, 2320]) (b := Ramsey17.a3) (p := [0, 10, 8, 6, 14, 5, 9, 7, 11, 3, 4, 16, 13, 15, 12, 1, 2]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit26 : Hit 8 [1248, 1794, 2188, 2321] := by
  refine ⟨6, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a8)
    (r := [1248, 1794, 2188, 2321]) (b := Ramsey17.a6) (p := [10, 6, 7, 9, 11, 12, 8, 15, 14, 5, 13, 16, 4, 1, 3, 2, 0]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit27 : Hit 8 [1297, 1664, 2272, 2308] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a8)
    (r := [1297, 1664, 2272, 2308]) (b := Ramsey17.a2) (p := [11, 2, 8, 3, 13, 14, 12, 10, 9, 7, 15, 16, 5, 1, 6, 0, 4]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit28 : Hit 8 [1297, 1664, 2272, 2316] := by
  refine ⟨3, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a8)
    (r := [1297, 1664, 2272, 2316]) (b := Ramsey17.a3) (p := [10, 0, 5, 9, 3, 8, 6, 16, 4, 14, 11, 7, 15, 1, 12, 13, 2]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit29 : Hit 8 [1297, 1666, 2272, 2308] := by
  refine ⟨3, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a8)
    (r := [1297, 1666, 2272, 2308]) (b := Ramsey17.a3) (p := [5, 8, 13, 0, 9, 4, 10, 3, 15, 6, 7, 12, 11, 14, 16, 2, 1]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit30 : Hit 8 [1297, 1666, 2272, 2316] := by
  refine ⟨6, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a8)
    (r := [1297, 1666, 2272, 2316]) (b := Ramsey17.a6) (p := [6, 10, 12, 8, 5, 7, 9, 16, 13, 11, 14, 15, 1, 2, 3, 4, 0]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit31 : Hit 11 [1065, 1554, 2118, 2433] := by
  refine ⟨5, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a11)
    (r := [1065, 1554, 2118, 2433]) (b := Ramsey17.a5) (p := [13, 16, 9, 6, 12, 5, 10, 7, 8, 11, 14, 15, 1, 2, 3, 4, 0]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit32 : Hit 11 [1094, 1553, 2089, 2434] := by
  refine ⟨5, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 12) (d := 4) (a := a11)
    (r := [1094, 1553, 2089, 2434]) (b := Ramsey17.a5) (p := [13, 16, 9, 6, 8, 5, 10, 11, 12, 7, 15, 14, 3, 4, 1, 2, 0]) (by decide +kernel)

set_option maxHeartbeats 3000000 in
theorem record_sound (i : Fin 12) (r : List Nat) (h : (i.val, r) ∈ records) :
    ∃ t, Nonempty (Ramsey17.representatives t ≃g build (A i)
      (fun j : Fin 4 => maskSet 12 (r[j.val]?.getD 0))) := by
  simp only [records, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩
  · have he : i = (1 : Fin 12) := Fin.ext hi
    subst i
    exact hit0
  · have he : i = (1 : Fin 12) := Fin.ext hi
    subst i
    exact hit1
  · have he : i = (3 : Fin 12) := Fin.ext hi
    subst i
    exact hit2
  · have he : i = (3 : Fin 12) := Fin.ext hi
    subst i
    exact hit3
  · have he : i = (3 : Fin 12) := Fin.ext hi
    subst i
    exact hit4
  · have he : i = (3 : Fin 12) := Fin.ext hi
    subst i
    exact hit5
  · have he : i = (4 : Fin 12) := Fin.ext hi
    subst i
    exact hit6
  · have he : i = (4 : Fin 12) := Fin.ext hi
    subst i
    exact hit7
  · have he : i = (4 : Fin 12) := Fin.ext hi
    subst i
    exact hit8
  · have he : i = (4 : Fin 12) := Fin.ext hi
    subst i
    exact hit9
  · have he : i = (4 : Fin 12) := Fin.ext hi
    subst i
    exact hit10
  · have he : i = (4 : Fin 12) := Fin.ext hi
    subst i
    exact hit11
  · have he : i = (4 : Fin 12) := Fin.ext hi
    subst i
    exact hit12
  · have he : i = (4 : Fin 12) := Fin.ext hi
    subst i
    exact hit13
  · have he : i = (4 : Fin 12) := Fin.ext hi
    subst i
    exact hit14
  · have he : i = (4 : Fin 12) := Fin.ext hi
    subst i
    exact hit15
  · have he : i = (4 : Fin 12) := Fin.ext hi
    subst i
    exact hit16
  · have he : i = (4 : Fin 12) := Fin.ext hi
    subst i
    exact hit17
  · have he : i = (4 : Fin 12) := Fin.ext hi
    subst i
    exact hit18
  · have he : i = (4 : Fin 12) := Fin.ext hi
    subst i
    exact hit19
  · have he : i = (4 : Fin 12) := Fin.ext hi
    subst i
    exact hit20
  · have he : i = (4 : Fin 12) := Fin.ext hi
    subst i
    exact hit21
  · have he : i = (4 : Fin 12) := Fin.ext hi
    subst i
    exact hit22
  · have he : i = (8 : Fin 12) := Fin.ext hi
    subst i
    exact hit23
  · have he : i = (8 : Fin 12) := Fin.ext hi
    subst i
    exact hit24
  · have he : i = (8 : Fin 12) := Fin.ext hi
    subst i
    exact hit25
  · have he : i = (8 : Fin 12) := Fin.ext hi
    subst i
    exact hit26
  · have he : i = (8 : Fin 12) := Fin.ext hi
    subst i
    exact hit27
  · have he : i = (8 : Fin 12) := Fin.ext hi
    subst i
    exact hit28
  · have he : i = (8 : Fin 12) := Fin.ext hi
    subst i
    exact hit29
  · have he : i = (8 : Fin 12) := Fin.ext hi
    subst i
    exact hit30
  · have he : i = (11 : Fin 12) := Fin.ext hi
    subst i
    exact hit31
  · have he : i = (11 : Fin 12) := Fin.ext hi
    subst i
    exact hit32


end RamseyDirect

namespace RamseyDirect12
open SimpleGraph RamseyMask RamseyRoot

def a7_0 : List Nat := [40, 16, 96, 65, 2, 5, 12]
def a7_1 : List Nat := [40, 80, 96, 65, 2, 5, 14]
def a7_2 : List Nat := [40, 112, 96, 65, 2, 7, 14]
def a7_3 : List Nat := [40, 48, 96, 65, 66, 7, 28]
def a7_4 : List Nat := [24, 48, 96, 65, 3, 6, 12]
def a7_5 : List Nat := [24, 112, 96, 65, 3, 6, 14]
def a7_6 : List Nat := [56, 112, 96, 65, 3, 7, 14]
def a7_7 : List Nat := [24, 112, 96, 97, 3, 14, 14]
def a7_8 : List Nat := [56, 112, 112, 65, 7, 7, 14]

def A7 (i : Fin 9) : SimpleGraph (Fin 7) :=
  match i.val with
  | 0 => graph 7 a7_0
  | 1 => graph 7 a7_1
  | 2 => graph 7 a7_2
  | 3 => graph 7 a7_3
  | 4 => graph 7 a7_4
  | 5 => graph 7 a7_5
  | 6 => graph 7 a7_6
  | 7 => graph 7 a7_7
  | _ => graph 7 a7_8

private def Hit (i : Fin 9) (r : List Nat) : Prop :=
  ∃ t, Nonempty (RamseyDirect.A t ≃g build (A7 i)
    (fun j : Fin 4 => maskSet 7 (r[j.val]?.getD 0)))

private def Sound (xs : List (Nat × List Nat)) : Prop :=
  ∀ (i : Fin 9) (r : List Nat), (i.val, r) ∈ xs → Hit i r

private theorem soundNil : Sound [] := by
  intro i r h
  exact (List.not_mem_nil h).elim

private theorem soundCons {i : Fin 9} {r : List Nat} {xs : List (Nat × List Nat)}
    (ok : Hit i r) (rest : Sound xs) : Sound ((i.val, r) :: xs) := by
  intro j s h
  rcases List.mem_cons.mp h with eq | mem
  · obtain ⟨hi, rfl⟩ := Prod.mk.inj eq
    have he : j = i := Fin.ext hi
    subst j
    exact ok
  · exact rest j s mem

private theorem soundAppend {xs ys : List (Nat × List Nat)}
    (hx : Sound xs) (hy : Sound ys) : Sound (xs ++ ys) := by
  intro i r h
  exact (List.mem_append.mp h).elim (hx i r) (hy i r)

private def data0 : List (Nat × List Nat) := [
  (0, [3, 20, 42, 112]),
  (0, [3, 21, 42, 112]),
  (0, [3, 28, 42, 80]),
  (0, [3, 28, 42, 81]),
  (0, [3, 28, 42, 112]),
  (0, [6, 17, 56, 98]),
  (0, [6, 21, 56, 98]),
  (0, [6, 24, 81, 98]),
  (0, [6, 28, 81, 98]),
  (0, [6, 56, 81, 98]),
  (0, [7, 17, 56, 98]),
  (0, [7, 20, 42, 112]),
  (0, [7, 21, 42, 112]),
  (0, [7, 21, 56, 98]),
  (0, [7, 24, 34, 81]),
  (0, [7, 24, 42, 81]),
  (0, [7, 24, 81, 98]),
  (0, [7, 28, 34, 80]),
  (0, [7, 28, 34, 81]),
  (0, [7, 28, 34, 112]),
  (0, [7, 28, 42, 80]),
  (0, [7, 28, 42, 81]),
  (0, [7, 28, 42, 112]),
  (0, [7, 28, 80, 98]),
  (0, [7, 28, 81, 98]),
  (0, [7, 28, 98, 112]),
  (0, [7, 34, 56, 81]),
  (0, [7, 42, 56, 81]),
  (0, [7, 56, 81, 98]),
  (0, [10, 20, 67, 112]),
  (0, [10, 21, 48, 67]),
  (0, [10, 21, 56, 67]),
  (0, [10, 21, 67, 112]),
  (0, [10, 28, 67, 112]),
  (0, [14, 17, 56, 66]),
  (0, [14, 17, 56, 67]),
  (0, [14, 17, 56, 98]),
  (0, [14, 20, 67, 112]),
  (0, [14, 21, 48, 66]),
  (0, [14, 21, 48, 67]),
  (0, [14, 21, 48, 98]),
  (0, [14, 21, 56, 66]),
  (0, [14, 21, 56, 67]),
  (0, [14, 21, 56, 98]),
  (0, [14, 21, 66, 112]),
  (0, [14, 21, 67, 112]),
  (0, [14, 21, 98, 112]),
  (0, [14, 24, 81, 98]),
  (0, [14, 28, 67, 112]),
  (0, [14, 28, 81, 98]),
  (0, [14, 56, 66, 81]),
  (0, [14, 56, 67, 81]),
  (0, [14, 56, 81, 98]),
  (0, [20, 42, 67, 112]),
  (0, [21, 42, 48, 67]),
  (0, [21, 42, 56, 67]),
  (0, [21, 42, 67, 112]),
  (0, [28, 42, 67, 80]),
  (0, [28, 42, 67, 81]),
  (0, [28, 42, 67, 112])]

set_option maxHeartbeats 4000000 in
private theorem hit0_0 : Hit 0 [3, 20, 42, 112] := by
  refine ⟨3, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [3, 20, 42, 112]) (b := RamseyDirect.a3) (p := [6, 10, 7, 3, 11, 0, 4, 8, 9, 1, 2, 5]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_1 : Hit 0 [3, 21, 42, 112] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [3, 21, 42, 112]) (b := RamseyDirect.a4) (p := [2, 11, 7, 5, 10, 0, 8, 9, 4, 1, 6, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_2 : Hit 0 [3, 28, 42, 80] := by
  refine ⟨3, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [3, 28, 42, 80]) (b := RamseyDirect.a3) (p := [6, 10, 4, 0, 11, 3, 7, 8, 2, 1, 9, 5]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_3 : Hit 0 [3, 28, 42, 81] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [3, 28, 42, 81]) (b := RamseyDirect.a4) (p := [2, 11, 8, 0, 10, 5, 7, 9, 6, 1, 4, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_4 : Hit 0 [3, 28, 42, 112] := by
  refine ⟨1, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [3, 28, 42, 112]) (b := RamseyDirect.a1) (p := [3, 7, 10, 1, 9, 6, 11, 4, 5, 0, 8, 2]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_5 : Hit 0 [6, 17, 56, 98] := by
  refine ⟨3, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [6, 17, 56, 98]) (b := RamseyDirect.a3) (p := [6, 11, 7, 3, 10, 0, 4, 9, 8, 1, 2, 5]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_6 : Hit 0 [6, 21, 56, 98] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [6, 21, 56, 98]) (b := RamseyDirect.a4) (p := [7, 11, 2, 8, 10, 0, 5, 9, 4, 6, 1, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_7 : Hit 0 [6, 24, 81, 98] := by
  refine ⟨3, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [6, 24, 81, 98]) (b := RamseyDirect.a3) (p := [4, 10, 6, 7, 11, 3, 0, 8, 9, 2, 1, 5]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_8 : Hit 0 [6, 28, 81, 98] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [6, 28, 81, 98]) (b := RamseyDirect.a4) (p := [8, 11, 2, 7, 10, 5, 0, 9, 4, 6, 1, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_9 : Hit 0 [6, 56, 81, 98] := by
  refine ⟨1, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [6, 56, 81, 98]) (b := RamseyDirect.a1) (p := [10, 4, 9, 11, 3, 5, 8, 7, 1, 6, 2, 0]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_10 : Hit 0 [7, 17, 56, 98] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [7, 17, 56, 98]) (b := RamseyDirect.a4) (p := [2, 10, 7, 5, 11, 0, 8, 4, 9, 1, 6, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_11 : Hit 0 [7, 20, 42, 112] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [7, 20, 42, 112]) (b := RamseyDirect.a4) (p := [7, 10, 2, 8, 11, 0, 5, 4, 9, 6, 1, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_12 : Hit 0 [7, 21, 42, 112] := by
  refine ⟨5, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [7, 21, 42, 112]) (b := RamseyDirect.a5) (p := [1, 10, 6, 5, 11, 0, 8, 3, 9, 2, 7, 4]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_13 : Hit 0 [7, 21, 56, 98] := by
  refine ⟨5, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [7, 21, 56, 98]) (b := RamseyDirect.a5) (p := [1, 11, 6, 5, 10, 0, 8, 9, 3, 2, 7, 4]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_14 : Hit 0 [7, 24, 34, 81] := by
  refine ⟨3, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [7, 24, 34, 81]) (b := RamseyDirect.a3) (p := [0, 11, 4, 6, 10, 7, 3, 2, 8, 9, 1, 5]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_15 : Hit 0 [7, 24, 42, 81] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [7, 24, 42, 81]) (b := RamseyDirect.a4) (p := [0, 10, 8, 2, 11, 7, 5, 6, 9, 4, 1, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_16 : Hit 0 [7, 24, 81, 98] := by
  refine ⟨1, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [7, 24, 81, 98]) (b := RamseyDirect.a1) (p := [5, 3, 11, 9, 4, 10, 8, 1, 7, 2, 6, 0]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_17 : Hit 0 [7, 28, 34, 80] := by
  refine ⟨3, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [7, 28, 34, 80]) (b := RamseyDirect.a3) (p := [3, 10, 0, 4, 11, 6, 7, 1, 2, 8, 9, 5]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_18 : Hit 0 [7, 28, 34, 81] := by
  refine ⟨1, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [7, 28, 34, 81]) (b := RamseyDirect.a1) (p := [5, 4, 8, 10, 3, 9, 11, 2, 6, 7, 1, 0]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_19 : Hit 0 [7, 28, 34, 112] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [7, 28, 34, 112]) (b := RamseyDirect.a4) (p := [5, 11, 0, 8, 10, 2, 7, 1, 6, 9, 4, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_20 : Hit 0 [7, 28, 42, 80] := by
  refine ⟨1, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [7, 28, 42, 80]) (b := RamseyDirect.a1) (p := [10, 3, 8, 5, 4, 11, 9, 6, 2, 1, 7, 0]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_21 : Hit 0 [7, 28, 42, 81] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [7, 28, 42, 81]) (b := RamseyDirect.a2) (p := [6, 7, 1, 10, 9, 3, 11, 0, 5, 4, 8, 2]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_22 : Hit 0 [7, 28, 42, 112] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [7, 28, 42, 112]) (b := RamseyDirect.a2) (p := [3, 7, 10, 1, 9, 6, 11, 4, 5, 0, 8, 2]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_23 : Hit 0 [7, 28, 80, 98] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [7, 28, 80, 98]) (b := RamseyDirect.a4) (p := [8, 10, 0, 5, 11, 7, 2, 6, 1, 9, 4, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_24 : Hit 0 [7, 28, 81, 98] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [7, 28, 81, 98]) (b := RamseyDirect.a2) (p := [1, 7, 6, 11, 9, 3, 10, 0, 8, 5, 4, 2]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_25 : Hit 0 [7, 28, 98, 112] := by
  refine ⟨5, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [7, 28, 98, 112]) (b := RamseyDirect.a5) (p := [5, 10, 0, 8, 11, 1, 6, 2, 7, 3, 9, 4]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_26 : Hit 0 [7, 34, 56, 81] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [7, 34, 56, 81]) (b := RamseyDirect.a4) (p := [0, 11, 5, 7, 10, 2, 8, 1, 9, 4, 6, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_27 : Hit 0 [7, 42, 56, 81] := by
  refine ⟨5, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [7, 42, 56, 81]) (b := RamseyDirect.a5) (p := [0, 11, 8, 1, 10, 6, 5, 7, 9, 3, 2, 4]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_28 : Hit 0 [7, 56, 81, 98] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [7, 56, 81, 98]) (b := RamseyDirect.a2) (p := [6, 9, 11, 3, 7, 10, 1, 8, 4, 0, 5, 2]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_29 : Hit 0 [10, 20, 67, 112] := by
  refine ⟨3, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [10, 20, 67, 112]) (b := RamseyDirect.a3) (p := [4, 11, 6, 7, 10, 3, 0, 9, 8, 2, 1, 5]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_30 : Hit 0 [10, 21, 48, 67] := by
  refine ⟨3, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [10, 21, 48, 67]) (b := RamseyDirect.a3) (p := [0, 10, 4, 6, 11, 7, 3, 8, 2, 9, 1, 5]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_31 : Hit 0 [10, 21, 56, 67] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [10, 21, 56, 67]) (b := RamseyDirect.a4) (p := [0, 11, 8, 2, 10, 7, 5, 9, 6, 4, 1, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_32 : Hit 0 [10, 21, 67, 112] := by
  refine ⟨1, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [10, 21, 67, 112]) (b := RamseyDirect.a1) (p := [5, 4, 11, 9, 3, 10, 8, 7, 1, 2, 6, 0]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_33 : Hit 0 [10, 28, 67, 112] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [10, 28, 67, 112]) (b := RamseyDirect.a4) (p := [5, 11, 7, 2, 10, 8, 0, 9, 4, 1, 6, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_34 : Hit 0 [14, 17, 56, 66] := by
  refine ⟨3, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [14, 17, 56, 66]) (b := RamseyDirect.a3) (p := [6, 11, 4, 0, 10, 3, 7, 2, 8, 1, 9, 5]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_35 : Hit 0 [14, 17, 56, 67] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [14, 17, 56, 67]) (b := RamseyDirect.a4) (p := [2, 10, 8, 0, 11, 5, 7, 6, 9, 1, 4, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_36 : Hit 0 [14, 17, 56, 98] := by
  refine ⟨1, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [14, 17, 56, 98]) (b := RamseyDirect.a1) (p := [3, 9, 10, 1, 7, 6, 11, 5, 4, 0, 8, 2]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_37 : Hit 0 [14, 20, 67, 112] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [14, 20, 67, 112]) (b := RamseyDirect.a4) (p := [8, 10, 2, 7, 11, 5, 0, 4, 9, 6, 1, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_38 : Hit 0 [14, 21, 48, 66] := by
  refine ⟨3, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [14, 21, 48, 66]) (b := RamseyDirect.a3) (p := [3, 11, 0, 4, 10, 6, 7, 2, 1, 8, 9, 5]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_39 : Hit 0 [14, 21, 48, 67] := by
  refine ⟨1, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [14, 21, 48, 67]) (b := RamseyDirect.a1) (p := [5, 3, 8, 10, 4, 9, 11, 6, 2, 7, 1, 0]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_40 : Hit 0 [14, 21, 48, 98] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [14, 21, 48, 98]) (b := RamseyDirect.a4) (p := [5, 10, 0, 8, 11, 2, 7, 6, 1, 9, 4, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_41 : Hit 0 [14, 21, 56, 66] := by
  refine ⟨1, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [14, 21, 56, 66]) (b := RamseyDirect.a1) (p := [10, 4, 8, 5, 3, 11, 9, 2, 6, 1, 7, 0]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_42 : Hit 0 [14, 21, 56, 67] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [14, 21, 56, 67]) (b := RamseyDirect.a2) (p := [6, 9, 1, 10, 7, 3, 11, 5, 0, 4, 8, 2]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_43 : Hit 0 [14, 21, 56, 98] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [14, 21, 56, 98]) (b := RamseyDirect.a2) (p := [3, 9, 10, 1, 7, 6, 11, 5, 4, 0, 8, 2]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_44 : Hit 0 [14, 21, 66, 112] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [14, 21, 66, 112]) (b := RamseyDirect.a4) (p := [8, 11, 0, 5, 10, 7, 2, 1, 6, 9, 4, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_45 : Hit 0 [14, 21, 67, 112] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [14, 21, 67, 112]) (b := RamseyDirect.a2) (p := [1, 7, 10, 3, 9, 11, 6, 4, 5, 0, 8, 2]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_46 : Hit 0 [14, 21, 98, 112] := by
  refine ⟨5, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [14, 21, 98, 112]) (b := RamseyDirect.a5) (p := [5, 11, 0, 8, 10, 1, 6, 7, 2, 9, 3, 4]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_47 : Hit 0 [14, 24, 81, 98] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [14, 24, 81, 98]) (b := RamseyDirect.a4) (p := [5, 10, 7, 2, 11, 8, 0, 4, 9, 1, 6, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_48 : Hit 0 [14, 28, 67, 112] := by
  refine ⟨5, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [14, 28, 67, 112]) (b := RamseyDirect.a5) (p := [8, 11, 1, 6, 10, 5, 0, 9, 3, 7, 2, 4]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_49 : Hit 0 [14, 28, 81, 98] := by
  refine ⟨5, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [14, 28, 81, 98]) (b := RamseyDirect.a5) (p := [8, 10, 1, 6, 11, 5, 0, 3, 9, 7, 2, 4]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_50 : Hit 0 [14, 56, 66, 81] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [14, 56, 66, 81]) (b := RamseyDirect.a4) (p := [7, 11, 5, 0, 10, 8, 2, 1, 6, 9, 4, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_51 : Hit 0 [14, 56, 67, 81] := by
  refine ⟨5, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [14, 56, 67, 81]) (b := RamseyDirect.a5) (p := [1, 11, 8, 0, 10, 5, 6, 7, 2, 9, 3, 4]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_52 : Hit 0 [14, 56, 81, 98] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [14, 56, 81, 98]) (b := RamseyDirect.a2) (p := [3, 9, 11, 6, 7, 1, 10, 8, 0, 4, 5, 2]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_53 : Hit 0 [20, 42, 67, 112] := by
  refine ⟨1, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [20, 42, 67, 112]) (b := RamseyDirect.a1) (p := [10, 3, 9, 11, 4, 5, 8, 7, 1, 6, 2, 0]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_54 : Hit 0 [21, 42, 48, 67] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [21, 42, 48, 67]) (b := RamseyDirect.a4) (p := [0, 10, 5, 7, 11, 2, 8, 1, 4, 9, 6, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_55 : Hit 0 [21, 42, 56, 67] := by
  refine ⟨5, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [21, 42, 56, 67]) (b := RamseyDirect.a5) (p := [0, 10, 8, 1, 11, 6, 5, 7, 3, 9, 2, 4]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_56 : Hit 0 [21, 42, 67, 112] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [21, 42, 67, 112]) (b := RamseyDirect.a2) (p := [6, 7, 11, 3, 9, 10, 1, 8, 4, 0, 5, 2]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_57 : Hit 0 [28, 42, 67, 80] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [28, 42, 67, 80]) (b := RamseyDirect.a4) (p := [7, 10, 5, 0, 11, 8, 2, 1, 6, 4, 9, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_58 : Hit 0 [28, 42, 67, 81] := by
  refine ⟨5, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [28, 42, 67, 81]) (b := RamseyDirect.a5) (p := [1, 10, 8, 0, 11, 5, 6, 7, 2, 3, 9, 4]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit0_59 : Hit 0 [28, 42, 67, 112] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_0)
    (r := [28, 42, 67, 112]) (b := RamseyDirect.a2) (p := [3, 7, 11, 6, 9, 1, 10, 8, 0, 4, 5, 2]) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem sound0 : Sound data0 :=
  soundCons hit0_0 (
  soundCons hit0_1 (
  soundCons hit0_2 (
  soundCons hit0_3 (
  soundCons hit0_4 (
  soundCons hit0_5 (
  soundCons hit0_6 (
  soundCons hit0_7 (
  soundCons hit0_8 (
  soundCons hit0_9 (
  soundCons hit0_10 (
  soundCons hit0_11 (
  soundCons hit0_12 (
  soundCons hit0_13 (
  soundCons hit0_14 (
  soundCons hit0_15 (
  soundCons hit0_16 (
  soundCons hit0_17 (
  soundCons hit0_18 (
  soundCons hit0_19 (
  soundCons hit0_20 (
  soundCons hit0_21 (
  soundCons hit0_22 (
  soundCons hit0_23 (
  soundCons hit0_24 (
  soundCons hit0_25 (
  soundCons hit0_26 (
  soundCons hit0_27 (
  soundCons hit0_28 (
  soundCons hit0_29 (
  soundCons hit0_30 (
  soundCons hit0_31 (
  soundCons hit0_32 (
  soundCons hit0_33 (
  soundCons hit0_34 (
  soundCons hit0_35 (
  soundCons hit0_36 (
  soundCons hit0_37 (
  soundCons hit0_38 (
  soundCons hit0_39 (
  soundCons hit0_40 (
  soundCons hit0_41 (
  soundCons hit0_42 (
  soundCons hit0_43 (
  soundCons hit0_44 (
  soundCons hit0_45 (
  soundCons hit0_46 (
  soundCons hit0_47 (
  soundCons hit0_48 (
  soundCons hit0_49 (
  soundCons hit0_50 (
  soundCons hit0_51 (
  soundCons hit0_52 (
  soundCons hit0_53 (
  soundCons hit0_54 (
  soundCons hit0_55 (
  soundCons hit0_56 (
  soundCons hit0_57 (
  soundCons hit0_58 (
  soundCons hit0_59 (
  soundNil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private def data1 : List (Nat × List Nat) := [
  (1, [3, 20, 42, 112]),
  (1, [3, 21, 42, 112]),
  (1, [3, 28, 42, 80]),
  (1, [3, 28, 42, 81]),
  (1, [3, 28, 42, 112]),
  (1, [3, 28, 56, 81]),
  (1, [3, 28, 40, 81]),
  (1, [7, 20, 42, 112]),
  (1, [7, 21, 42, 112]),
  (1, [7, 24, 34, 81]),
  (1, [7, 24, 42, 81]),
  (1, [7, 28, 34, 80]),
  (1, [7, 28, 34, 81]),
  (1, [7, 28, 34, 112]),
  (1, [7, 28, 42, 80]),
  (1, [7, 28, 42, 81]),
  (1, [7, 28, 42, 112]),
  (1, [7, 28, 56, 81]),
  (1, [7, 28, 40, 81]),
  (1, [7, 34, 56, 81]),
  (1, [7, 42, 56, 81]),
  (1, [21, 28, 34, 112]),
  (1, [21, 28, 42, 112]),
  (1, [28, 34, 5, 112]),
  (1, [28, 42, 5, 112])]

set_option maxHeartbeats 4000000 in
private theorem hit1_0 : Hit 1 [3, 20, 42, 112] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [3, 20, 42, 112]) (b := RamseyDirect.a4) (p := [8, 2, 10, 7, 9, 6, 4, 5, 11, 0, 3, 1]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1_1 : Hit 1 [3, 21, 42, 112] := by
  refine ⟨0, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [3, 21, 42, 112]) (b := RamseyDirect.a0) (p := [0, 9, 5, 10, 11, 2, 8, 6, 1, 7, 4, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1_2 : Hit 1 [3, 28, 42, 80] := by
  refine ⟨1, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [3, 28, 42, 80]) (b := RamseyDirect.a1) (p := [4, 1, 9, 2, 11, 7, 5, 3, 8, 0, 10, 6]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1_3 : Hit 1 [3, 28, 42, 81] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [3, 28, 42, 81]) (b := RamseyDirect.a2) (p := [4, 1, 9, 2, 11, 7, 5, 3, 8, 0, 10, 6]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1_4 : Hit 1 [3, 28, 42, 112] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [3, 28, 42, 112]) (b := RamseyDirect.a2) (p := [7, 8, 3, 0, 11, 4, 6, 9, 1, 2, 10, 5]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1_5 : Hit 1 [3, 28, 56, 81] := by
  refine ⟨5, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [3, 28, 56, 81]) (b := RamseyDirect.a5) (p := [2, 8, 11, 4, 6, 10, 7, 5, 9, 3, 0, 1]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1_6 : Hit 1 [3, 28, 40, 81] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [3, 28, 40, 81]) (b := RamseyDirect.a4) (p := [1, 8, 10, 3, 7, 11, 6, 5, 4, 9, 0, 2]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1_7 : Hit 1 [7, 20, 42, 112] := by
  refine ⟨8, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [7, 20, 42, 112]) (b := RamseyDirect.a8) (p := [7, 9, 2, 8, 11, 0, 5, 4, 10, 6, 1, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1_8 : Hit 1 [7, 21, 42, 112] := by
  refine ⟨6, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [7, 21, 42, 112]) (b := RamseyDirect.a6) (p := [6, 10, 1, 8, 11, 0, 5, 3, 9, 7, 2, 4]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1_9 : Hit 1 [7, 24, 34, 81] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [7, 24, 34, 81]) (b := RamseyDirect.a4) (p := [1, 4, 9, 5, 7, 11, 2, 3, 8, 10, 0, 6]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1_10 : Hit 1 [7, 24, 42, 81] := by
  refine ⟨8, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [7, 24, 42, 81]) (b := RamseyDirect.a8) (p := [0, 9, 8, 2, 11, 7, 5, 6, 10, 4, 1, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1_11 : Hit 1 [7, 28, 34, 80] := by
  refine ⟨1, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [7, 28, 34, 80]) (b := RamseyDirect.a1) (p := [4, 5, 0, 3, 10, 7, 1, 2, 6, 9, 11, 8]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1_12 : Hit 1 [7, 28, 34, 81] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [7, 28, 34, 81]) (b := RamseyDirect.a2) (p := [4, 8, 0, 3, 11, 7, 6, 2, 1, 9, 10, 5]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1_13 : Hit 1 [7, 28, 34, 112] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [7, 28, 34, 112]) (b := RamseyDirect.a2) (p := [7, 1, 2, 9, 11, 4, 5, 0, 8, 3, 10, 6]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1_14 : Hit 1 [7, 28, 42, 80] := by
  refine ⟨11, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [7, 28, 42, 80]) (b := RamseyDirect.a11) (p := [0, 7, 3, 2, 10, 1, 4, 6, 8, 5, 11, 9]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1_15 : Hit 1 [7, 28, 42, 81] := by
  refine ⟨9, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [7, 28, 42, 81]) (b := RamseyDirect.a9) (p := [0, 9, 8, 2, 11, 7, 5, 6, 10, 4, 1, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1_16 : Hit 1 [7, 28, 42, 112] := by
  refine ⟨9, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [7, 28, 42, 112]) (b := RamseyDirect.a9) (p := [7, 9, 2, 8, 11, 0, 5, 4, 10, 6, 1, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1_17 : Hit 1 [7, 28, 56, 81] := by
  refine ⟨6, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [7, 28, 56, 81]) (b := RamseyDirect.a6) (p := [2, 8, 10, 4, 6, 11, 7, 5, 3, 9, 0, 1]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1_18 : Hit 1 [7, 28, 40, 81] := by
  refine ⟨8, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [7, 28, 40, 81]) (b := RamseyDirect.a8) (p := [0, 10, 4, 6, 11, 7, 3, 2, 9, 8, 1, 5]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1_19 : Hit 1 [7, 34, 56, 81] := by
  refine ⟨0, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [7, 34, 56, 81]) (b := RamseyDirect.a0) (p := [2, 9, 10, 5, 11, 0, 8, 7, 6, 1, 4, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1_20 : Hit 1 [7, 42, 56, 81] := by
  refine ⟨6, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [7, 42, 56, 81]) (b := RamseyDirect.a6) (p := [0, 10, 8, 1, 11, 6, 5, 7, 3, 9, 2, 4]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1_21 : Hit 1 [21, 28, 34, 112] := by
  refine ⟨5, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [21, 28, 34, 112]) (b := RamseyDirect.a5) (p := [8, 10, 0, 5, 3, 7, 2, 6, 1, 11, 4, 9]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1_22 : Hit 1 [21, 28, 42, 112] := by
  refine ⟨6, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [21, 28, 42, 112]) (b := RamseyDirect.a6) (p := [8, 11, 0, 5, 9, 7, 2, 6, 1, 10, 4, 3]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1_23 : Hit 1 [28, 34, 5, 112] := by
  refine ⟨4, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [28, 34, 5, 112]) (b := RamseyDirect.a4) (p := [8, 11, 0, 5, 9, 6, 1, 2, 10, 7, 3, 4]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit1_24 : Hit 1 [28, 42, 5, 112] := by
  refine ⟨8, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_1)
    (r := [28, 42, 5, 112]) (b := RamseyDirect.a8) (p := [7, 10, 6, 4, 11, 0, 3, 9, 2, 8, 1, 5]) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem sound1 : Sound data1 :=
  soundCons hit1_0 (
  soundCons hit1_1 (
  soundCons hit1_2 (
  soundCons hit1_3 (
  soundCons hit1_4 (
  soundCons hit1_5 (
  soundCons hit1_6 (
  soundCons hit1_7 (
  soundCons hit1_8 (
  soundCons hit1_9 (
  soundCons hit1_10 (
  soundCons hit1_11 (
  soundCons hit1_12 (
  soundCons hit1_13 (
  soundCons hit1_14 (
  soundCons hit1_15 (
  soundCons hit1_16 (
  soundCons hit1_17 (
  soundCons hit1_18 (
  soundCons hit1_19 (
  soundCons hit1_20 (
  soundCons hit1_21 (
  soundCons hit1_22 (
  soundCons hit1_23 (
  soundCons hit1_24 (
  soundNil)))))))))))))))))))))))))

private def data2 : List (Nat × List Nat) := [
  (2, [3, 28, 56, 81]),
  (2, [3, 28, 81, 40]),
  (2, [7, 28, 56, 81]),
  (2, [7, 28, 81, 40]),
  (2, [10, 21, 56, 81]),
  (2, [10, 21, 56, 65]),
  (2, [14, 21, 56, 81]),
  (2, [14, 21, 56, 65])]

set_option maxHeartbeats 4000000 in
private theorem hit2_0 : Hit 2 [3, 28, 56, 81] := by
  refine ⟨6, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_2)
    (r := [3, 28, 56, 81]) (b := RamseyDirect.a6) (p := [2, 10, 8, 0, 3, 5, 7, 11, 6, 1, 4, 9]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit2_1 : Hit 2 [3, 28, 81, 40] := by
  refine ⟨0, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_2)
    (r := [3, 28, 81, 40]) (b := RamseyDirect.a0) (p := [2, 1, 6, 7, 11, 0, 3, 5, 9, 4, 10, 8]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit2_2 : Hit 2 [7, 28, 56, 81] := by
  refine ⟨7, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_2)
    (r := [7, 28, 56, 81]) (b := RamseyDirect.a7) (p := [0, 3, 9, 2, 10, 1, 4, 6, 11, 5, 7, 8]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit2_3 : Hit 2 [7, 28, 81, 40] := by
  refine ⟨6, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_2)
    (r := [7, 28, 81, 40]) (b := RamseyDirect.a6) (p := [0, 9, 3, 7, 11, 6, 4, 1, 10, 2, 8, 5]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit2_4 : Hit 2 [10, 21, 56, 81] := by
  refine ⟨6, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_2)
    (r := [10, 21, 56, 81]) (b := RamseyDirect.a6) (p := [0, 10, 8, 2, 3, 7, 5, 11, 6, 4, 1, 9]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit2_5 : Hit 2 [10, 21, 56, 65] := by
  refine ⟨0, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_2)
    (r := [10, 21, 56, 65]) (b := RamseyDirect.a0) (p := [2, 9, 10, 4, 6, 7, 8, 11, 0, 3, 5, 1]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit2_6 : Hit 2 [14, 21, 56, 81] := by
  refine ⟨7, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_2)
    (r := [14, 21, 56, 81]) (b := RamseyDirect.a7) (p := [0, 10, 8, 2, 3, 7, 5, 11, 6, 4, 1, 9]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit2_7 : Hit 2 [14, 21, 56, 65] := by
  refine ⟨6, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_2)
    (r := [14, 21, 56, 65]) (b := RamseyDirect.a6) (p := [2, 6, 1, 4, 8, 0, 9, 3, 5, 7, 11, 10]) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem sound2 : Sound data2 :=
  soundCons hit2_0 (
  soundCons hit2_1 (
  soundCons hit2_2 (
  soundCons hit2_3 (
  soundCons hit2_4 (
  soundCons hit2_5 (
  soundCons hit2_6 (
  soundCons hit2_7 (
  soundNil))))))))

private def data3 : List (Nat × List Nat) := [
  (3, [10, 21, 48, 67]),
  (3, [10, 21, 56, 65]),
  (3, [10, 21, 56, 67]),
  (3, [14, 17, 40, 67]),
  (3, [14, 17, 56, 66]),
  (3, [14, 17, 56, 67]),
  (3, [14, 21, 40, 65]),
  (3, [14, 21, 40, 67]),
  (3, [14, 21, 48, 66]),
  (3, [14, 21, 48, 67]),
  (3, [14, 21, 56, 65]),
  (3, [14, 21, 56, 66]),
  (3, [14, 21, 56, 67])]

set_option maxHeartbeats 4000000 in
private theorem hit3_0 : Hit 3 [10, 21, 48, 67] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_3)
    (r := [10, 21, 48, 67]) (b := RamseyDirect.a2) (p := [0, 5, 3, 7, 10, 1, 4, 9, 6, 11, 2, 8]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit3_1 : Hit 3 [10, 21, 56, 65] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_3)
    (r := [10, 21, 56, 65]) (b := RamseyDirect.a2) (p := [6, 9, 11, 0, 5, 8, 1, 7, 10, 2, 3, 4]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit3_2 : Hit 3 [10, 21, 56, 67] := by
  refine ⟨9, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_3)
    (r := [10, 21, 56, 67]) (b := RamseyDirect.a9) (p := [2, 9, 7, 10, 6, 4, 8, 11, 0, 3, 5, 1]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit3_3 : Hit 3 [14, 17, 40, 67] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_3)
    (r := [14, 17, 40, 67]) (b := RamseyDirect.a2) (p := [0, 5, 11, 6, 9, 1, 8, 10, 7, 3, 2, 4]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit3_4 : Hit 3 [14, 17, 56, 66] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_3)
    (r := [14, 17, 56, 66]) (b := RamseyDirect.a2) (p := [7, 10, 3, 0, 5, 4, 1, 6, 9, 2, 11, 8]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit3_5 : Hit 3 [14, 17, 56, 67] := by
  refine ⟨9, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_3)
    (r := [14, 17, 56, 67]) (b := RamseyDirect.a9) (p := [9, 2, 7, 6, 10, 4, 8, 0, 11, 3, 5, 1]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit3_6 : Hit 3 [14, 21, 40, 65] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_3)
    (r := [14, 21, 40, 65]) (b := RamseyDirect.a2) (p := [6, 9, 2, 10, 7, 8, 4, 5, 0, 11, 3, 1]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit3_7 : Hit 3 [14, 21, 40, 67] := by
  refine ⟨9, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_3)
    (r := [14, 21, 40, 67]) (b := RamseyDirect.a9) (p := [2, 9, 3, 0, 11, 4, 1, 6, 10, 7, 5, 8]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit3_8 : Hit 3 [14, 21, 48, 66] := by
  refine ⟨2, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_3)
    (r := [14, 21, 48, 66]) (b := RamseyDirect.a2) (p := [7, 10, 2, 9, 6, 4, 8, 5, 0, 3, 11, 1]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit3_9 : Hit 3 [14, 21, 48, 67] := by
  refine ⟨9, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_3)
    (r := [14, 21, 48, 67]) (b := RamseyDirect.a9) (p := [4, 5, 6, 7, 1, 9, 0, 8, 3, 11, 2, 10]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit3_10 : Hit 3 [14, 21, 56, 65] := by
  refine ⟨9, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_3)
    (r := [14, 21, 56, 65]) (b := RamseyDirect.a9) (p := [0, 11, 3, 2, 9, 1, 4, 10, 6, 5, 7, 8]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit3_11 : Hit 3 [14, 21, 56, 66] := by
  refine ⟨9, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_3)
    (r := [14, 21, 56, 66]) (b := RamseyDirect.a9) (p := [7, 1, 2, 8, 3, 0, 10, 5, 4, 6, 11, 9]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit3_12 : Hit 3 [14, 21, 56, 67] := by
  refine ⟨10, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_3)
    (r := [14, 21, 56, 67]) (b := RamseyDirect.a10) (p := [0, 11, 3, 2, 9, 1, 4, 10, 6, 5, 7, 8]) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem sound3 : Sound data3 :=
  soundCons hit3_0 (
  soundCons hit3_1 (
  soundCons hit3_2 (
  soundCons hit3_3 (
  soundCons hit3_4 (
  soundCons hit3_5 (
  soundCons hit3_6 (
  soundCons hit3_7 (
  soundCons hit3_8 (
  soundCons hit3_9 (
  soundCons hit3_10 (
  soundCons hit3_11 (
  soundCons hit3_12 (
  soundNil)))))))))))))

private def data5 : List (Nat × List Nat) := [
  (5, [7, 20, 40, 97]),
  (5, [7, 20, 56, 97]),
  (5, [7, 28, 40, 97]),
  (5, [7, 28, 56, 97])]

set_option maxHeartbeats 4000000 in
private theorem hit5_0 : Hit 5 [7, 20, 40, 97] := by
  refine ⟨5, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_5)
    (r := [7, 20, 40, 97]) (b := RamseyDirect.a5) (p := [2, 3, 9, 5, 10, 6, 1, 4, 11, 8, 0, 7]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit5_1 : Hit 5 [7, 20, 56, 97] := by
  refine ⟨6, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_5)
    (r := [7, 20, 56, 97]) (b := RamseyDirect.a6) (p := [2, 1, 6, 11, 5, 3, 9, 0, 8, 10, 4, 7]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit5_2 : Hit 5 [7, 28, 40, 97] := by
  refine ⟨6, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_5)
    (r := [7, 28, 40, 97]) (b := RamseyDirect.a6) (p := [2, 9, 3, 5, 11, 6, 1, 4, 10, 8, 0, 7]) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem hit5_3 : Hit 5 [7, 28, 56, 97] := by
  refine ⟨7, ?_⟩
  exact RamseyFour.iso_of_checkRoot (n := 7) (d := 4) (a := a7_5)
    (r := [7, 28, 56, 97]) (b := RamseyDirect.a7) (p := [0, 8, 10, 1, 6, 11, 5, 7, 3, 9, 2, 4]) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem sound5 : Sound data5 :=
  soundCons hit5_0 (
  soundCons hit5_1 (
  soundCons hit5_2 (
  soundCons hit5_3 (
  soundNil))))

def records : List (Nat × List Nat) := data0 ++ (data1 ++ (data2 ++ (data3 ++ (data5 ++ ([])))))

theorem record_sound (i : Fin 9) (r : List Nat) (h : (i.val, r) ∈ records) :
    ∃ t, Nonempty (RamseyDirect.A t ≃g build (A7 i)
      (fun j : Fin 4 => maskSet 7 (r[j.val]?.getD 0))) :=
  (soundAppend sound0 (soundAppend sound1 (soundAppend sound2 (soundAppend sound3 (soundAppend sound5 (soundNil)))))) i r h


end RamseyDirect12

namespace RamseyMask

open SimpleGraph Finset

def setOfMask (n mask : Nat) : Finset (Fin n) :=
  univ.filter fun i => mask.testBit i.val

-- Bit t of a column records membership in row t.
def column (i : Nat) : List Nat → Nat
  | [] => 0
  | r :: rs => Nat.bit (r.testBit i) (column i rs)

theorem column_bit (i : Nat) (rows : List Nat) (t : Nat) (ht : t < rows.length) :
    (column i rows).testBit t = rows[t].testBit i := by
  induction rows generalizing t with
  | nil => simp at ht
  | cons r rs ih =>
    cases t with
    | zero => exact Nat.testBit_bit_zero _ _
    | succ t =>
      rw [column, Nat.testBit_bit_succ]
      exact ih t (Nat.lt_of_succ_lt_succ ht)

-- Process vertices k-1 down to 0. The two masks record forbidden vertices
-- and the rows still containing every selected vertex, respectively.
def coverDFS (adj columns : List Nat) : Nat → Nat → Nat → Bool
  | 0, _, possible => possible != 0
  | k + 1, blocked, possible =>
    coverDFS adj columns k blocked possible &&
      (blocked.testBit k || coverDFS adj columns k (blocked ||| adj[k]?.getD 0)
        (possible &&& columns[k]?.getD 0))

def checkCover (n : Nat) (adj rows columns : List Nat) : Bool :=
  (List.range n).all (fun i => columns[i]?.getD 0 == column i rows) &&
    coverDFS adj columns n 0 (2 ^ rows.length - 1)

private theorem dfs_sound {n : Nat} (G : SimpleGraph (Fin n)) (adj columns : List Nat)
    (hAdj : ∀ i j : Fin n, G.Adj i j ↔ (adj[i.val]?.getD 0).testBit j.val = true)
    (S : Finset (Fin n)) (hS : Gᶜ.IsClique S)
    (k blocked possible : Nat) (hk : k ≤ n)
    (free : ∀ i ∈ S, i.val < k → blocked.testBit i.val = false)
    (ok : coverDFS adj columns k blocked possible = true) :
    ∃ t, possible.testBit t = true ∧
      ∀ i ∈ S, i.val < k → (columns[i.val]?.getD 0).testBit t = true := by
  induction k generalizing blocked possible with
  | zero =>
    have h : possible ≠ 0 := by simpa [coverDFS] using ok
    have hex : ∃ t, possible.testBit t = true := by
      by_contra hnone
      apply h
      apply Nat.eq_of_testBit_eq
      intro t
      cases he : possible.testBit t with
      | false => exact (Nat.zero_testBit t).symm
      | true => exact (hnone ⟨t, he⟩).elim
    obtain ⟨t, ht⟩ := hex
    exact ⟨t, ht, fun i _ hi => (Nat.not_lt_zero i.val hi).elim⟩
  | succ k ih =>
    rw [coverDFS, Bool.and_eq_true] at ok
    let v : Fin n := ⟨k, hk⟩
    have lower : k ≤ n := Nat.le_of_succ_le hk
    by_cases hv : v ∈ S
    · have hz : blocked.testBit k = false := free v hv (Nat.lt_succ_self _)
      have take := ok.2
      rw [hz, Bool.false_or] at take
      have next : ∀ i ∈ S, i.val < k → (blocked ||| adj[k]?.getD 0).testBit i.val = false := by
        intro i hi hik
        have hne : v ≠ i := fun h => (Nat.ne_of_lt hik) (congrArg Fin.val h.symm)
        have hn : ¬ (adj[k]?.getD 0).testBit i.val = true :=
          fun h => (hS hv hi hne).2 ((hAdj v i).mpr h)
        rw [Nat.testBit_or, free i hi (Nat.lt_succ_of_lt hik), Bool.false_or]
        exact Bool.eq_false_iff.mpr hn
      obtain ⟨t, ht, hrest⟩ := ih _ _ lower next take
      rw [Nat.testBit_and, Bool.and_eq_true] at ht
      refine ⟨t, ht.1, ?_⟩
      intro i hi hik
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hik) with h | h
      · exact hrest i hi h
      · rw [h]
        exact ht.2
    · have rest : ∀ i ∈ S, i.val < k → blocked.testBit i.val = false :=
        fun i hi hik => free i hi (Nat.lt_succ_of_lt hik)
      obtain ⟨t, ht, hrest⟩ := ih _ _ lower rest ok.1
      refine ⟨t, ht, ?_⟩
      intro i hi hik
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hik) with h | h
      · exact hrest i hi h
      · have he : i = v := Fin.ext h
        exact (hv (he ▸ hi)).elim

theorem cover_of_check {n : Nat} (G : SimpleGraph (Fin n)) (adj rows columns : List Nat)
    (hAdj : ∀ i j : Fin n, G.Adj i j ↔ (adj[i.val]?.getD 0).testBit j.val = true)
    (ok : checkCover n adj rows columns = true) :
    ∀ S : Finset (Fin n), Gᶜ.IsClique S → ∃ r ∈ rows, S ⊆ setOfMask n r := by
  intro S hS
  rw [checkCover, Bool.and_eq_true, List.all_eq_true] at ok
  obtain ⟨t, ht, hcol⟩ := dfs_sound G adj columns hAdj S hS n 0 _ le_rfl
    (fun i _ _ => Nat.zero_testBit i.val) ok.2
  have hlt : t < rows.length := by simpa using ht
  refine ⟨rows[t], List.getElem_mem hlt, ?_⟩
  intro i hi
  have hc : columns[i.val]?.getD 0 = column i.val rows :=
    eq_of_beq (ok.1 i.val (List.mem_range.mpr i.isLt))
  have h := hcol i hi i.isLt
  rw [hc, column_bit _ _ _ hlt] at h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩

-- Remove the highest bit six times. Zero remains zero, so rows may be shorter.
def smallOK : Nat → Nat → Bool
  | 0, mask => mask == 0
  | k + 1, mask => smallOK k (mask % (1 <<< mask.log2))

theorem small_of_check (n k mask : Nat) (ok : smallOK k mask = true) :
    (setOfMask n mask).card ≤ k := by
  induction k generalizing mask with
  | zero =>
    have hz : mask = 0 := eq_of_beq ok
    simp [hz, setOfMask]
  | succ k ih =>
    let rest := mask % (1 <<< mask.log2)
    have top (x : Fin n) (hx : x ∈ setOfMask n mask \ setOfMask n rest) :
        x.val = mask.log2 := by
      obtain ⟨hmem, hout⟩ := Finset.mem_sdiff.mp hx
      have hit := (Finset.mem_filter.mp hmem).2
      have hne : mask ≠ 0 := by
        intro hz
        simp [hz] at hit
      apply le_antisymm ((Nat.le_log2 hne).mpr (Nat.ge_two_pow_of_testBit hit))
      by_contra! lt
      apply hout
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [rest, Nat.one_shiftLeft, Nat.testBit_mod_two_pow, hit, lt,
        decide_true, Bool.and_self]
    have hone : (setOfMask n mask \ setOfMask n rest).card ≤ 1 :=
      Finset.card_le_one.mpr fun x hx y hy => Fin.ext ((top x hx).trans (top y hy).symm)
    exact Finset.card_le_card_sdiff_add_card.trans
      ((Nat.add_le_add hone (ih rest ok)).trans_eq (Nat.add_comm 1 k))

def coverOK (n : Nat) (adj rows columns : List Nat) : Bool :=
  checkCover n adj rows columns && rows.all (smallOK 6)

theorem coverIndex {n : Nat} (G : SimpleGraph (Fin n)) (adj rows columns : List Nat)
    (hAdj : ∀ i j : Fin n, G.Adj i j ↔ (adj[i.val]?.getD 0).testBit j.val = true)
    (ok : coverOK n adj rows columns = true) :
    ∀ S : Finset (Fin n), Gᶜ.IsClique S →
      ∃ a : Fin rows.length, S ⊆ setOfMask n (rows.get a) := by
  intro S hS
  rw [coverOK, Bool.and_eq_true] at ok
  obtain ⟨r, hr, hsub⟩ := cover_of_check G adj rows columns hAdj ok.1 S hS
  obtain ⟨a, rfl⟩ := List.mem_iff_get.mp hr
  exact ⟨a, hsub⟩

theorem noSeven {n : Nat} (G : SimpleGraph (Fin n)) (adj rows columns : List Nat)
    (hAdj : ∀ i j : Fin n, G.Adj i j ↔ (adj[i.val]?.getD 0).testBit j.val = true)
    (ok : coverOK n adj rows columns = true) : Gᶜ.CliqueFree 7 := by
  intro S hS
  rw [coverOK, Bool.and_eq_true, List.all_eq_true] at ok
  obtain ⟨r, hr, hsub⟩ := cover_of_check G adj rows columns hAdj ok.1 S hS.isClique
  have hle := (Finset.card_le_card hsub).trans (small_of_check n 6 r (ok.2 r hr))
  rw [hS.card_eq] at hle
  exact (by decide : ¬ (7 : ℕ) ≤ 6) hle

end RamseyMask

namespace RamseyDirect12
open RamseyMask SimpleGraph Finset

def finish (a out : List Nat) : Nat → Nat → Nat → Bool
  | 0, p, _ => out.contains p
  | k+1, p, b =>
    finish a out k p b &&
      (b.testBit k || p.testBit k ||
        finish a out k (p ||| (1 <<< k)) (b ||| a[k]?.getD 0))

variable {a out : List Nat} {S : Finset (Fin 7)} {p b : Nat}

private theorem add_bit {x : Fin 7} (hx : x ∈ S) (sub : maskSet 7 p ⊆ S) :
    maskSet 7 (p ||| (1 <<< x.val)) ⊆ S := by
  intro y hy
  simp only [mem_maskSet, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
    Bool.or_eq_true, decide_eq_true_eq] at hy
  rcases hy with h | h
  · exact sub (mem_maskSet.mpr h)
  · exact (Fin.ext h : x = y) ▸ hx

private theorem more_blocked (g : graphOK 7 a = true) (ind : (graph 7 a)ᶜ.IsClique S)
    (free : ∀ y ∈ S, b.testBit y.val = false) {x : Fin 7} (hx : x ∈ S) :
    ∀ y ∈ S, (b ||| a[x.val]?.getD 0).testBit y.val = false := by
  intro y hy
  have ne : ¬ (graph 7 a).Adj x y := by
    by_cases e : x = y
    · exact e ▸ (graph 7 a).loopless.irrefl x
    · exact (ind hx hy e).2
  have no := Bool.eq_false_iff.mpr (mt (adj_iff g x y).mpr ne)
  simp [Nat.testBit_or, free y hy, no]

private theorem finish_sound (g : graphOK 7 a = true) (ind : (graph 7 a)ᶜ.IsClique S)
    (k : Nat) (le : k ≤ 7) (sub : maskSet 7 p ⊆ S)
    (free : ∀ y ∈ S, b.testBit y.val = false)
    (done : ∀ y ∈ S, k ≤ y.val → y ∈ maskSet 7 p)
    (ok : finish a out k p b = true) :
    ∃ m ∈ out, S = maskSet 7 m := by
  induction k generalizing p b with
  | zero =>
    have eq := Finset.Subset.antisymm (fun y hy => done y hy (Nat.zero_le _)) sub
    rw [finish] at ok
    exact ⟨p, by simpa using ok, eq⟩
  | succ k ih =>
    rw [finish, Bool.and_eq_true] at ok
    let x : Fin 7 := ⟨k, le⟩
    by_cases hm : x ∈ S ∧ x ∉ maskSet 7 p
    · have fr : b.testBit k = false := free x hm.1
      have zero : p.testBit k = false := Bool.eq_false_iff.mpr (fun h => hm.2 (mem_maskSet.mpr h))
      have inc := ok.2
      simp only [fr, zero, Bool.false_or] at inc
      apply ih (by omega) (add_bit hm.1 sub) (more_blocked g ind free hm.1) _ inc
      intro y hy h
      rcases h.eq_or_lt with e | lt
      · have eq : x = y := Fin.ext e
        subst y
        simp [mem_maskSet]
      · have hit := mem_maskSet.mp (done y hy lt)
        simp [mem_maskSet, hit]
    · apply ih (by omega) sub free _ ok.1
      intro y hy h
      rcases h.eq_or_lt with e | lt
      · have eq : x = y := Fin.ext e
        subst y
        exact of_not_not fun ne => hm ⟨hy, ne⟩
      · exact done y hy lt


theorem complete_rows (g : graphOK 7 a = true) (ok : finish a out 7 0 0 = true)
    (S : Finset (Fin 7)) (ind : (graph 7 a)ᶜ.IsClique S) :
    ∃ i : Fin out.length, maskSet 7 (out.get i) = S := by
  obtain ⟨m, hm, eq⟩ := finish_sound g ind 7 le_rfl
    (by simp [maskSet]) (fun y _ => Nat.zero_testBit y.val)
    (fun y _ hy => (Nat.not_le_of_lt y.isLt hy).elim) ok
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
  exact ⟨i, by rw [hi, eq]⟩

end RamseyDirect12

namespace RamseyRoot

variable {n d k : ℕ}

-- Reorder neighbourhood indices only. The root and all old vertices stay fixed.
def permuteIso (A : SimpleGraph (Fin n)) (R : Fin d → Finset (Fin n))
    (π : Equiv.Perm (Fin d)) : build A (R ∘ π) ≃g build A R := by
  refine ⟨Equiv.optionCongr (Equiv.sumCongr (Equiv.refl (Fin n)) π), ?_⟩
  rintro (_ | (x | i)) (_ | (y | j)) <;> exact Iff.rfl

theorem admissible_permute {A : SimpleGraph (Fin n)} {R : Fin d → Finset (Fin n)}
    (h : admissible A R k) (π : Equiv.Perm (Fin d)) : admissible A (R ∘ π) k := by
  refine ⟨fun i => h.1 (π i), ?_⟩
  intro S T hS misses
  rw [← Finset.card_map (s := T) π.toEmbedding]
  apply h.2 S _ hS
  intro i hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
  exact misses j hj

-- Tied codes need no tie-breaking assumption, including literally repeated rows.
theorem sorted_build (A : SimpleGraph (Fin n)) (R : Fin d → Finset (Fin n))
    (code : Finset (Fin n) → ℕ) :
    ∃ π : Equiv.Perm (Fin d), Monotone (fun i => code (R (π i))) ∧
      Nonempty (build A (R ∘ π) ≃g build A R) :=
  ⟨Tuple.sort (code ∘ R), Tuple.monotone_sort (code ∘ R), ⟨permuteIso A R _⟩⟩

end RamseyRoot

namespace RamseyDirect12

open SimpleGraph Finset RamseyMask RamseyRoot

variable {n d : ℕ} {A : SimpleGraph (Fin n)} {R : Fin d → Finset (Fin n)}

theorem no_pair_miss (ok : admissible A R 4) {i j : Fin d} (hij : i ≠ j)
    {S : Finset (Fin n)} (hS : Aᶜ.IsNClique 3 S) :
    ¬ (Disjoint S (R i) ∧ Disjoint S (R j)) := by
  rintro ⟨hi, hj⟩
  have bound := ok.2 S {i, j} hS.isClique (by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl <;> assumption)
  have count : ({i, j} : Finset (Fin d)).card = 2 := by simp [hij]
  rw [hS.card_eq, count] at bound
  omega

theorem no_triple_miss (ok : admissible A R 4) {i j k : Fin d}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {S : Finset (Fin n)} (hS : Aᶜ.IsNClique 2 S) :
    ¬ (Disjoint S (R i) ∧ Disjoint S (R j) ∧ Disjoint S (R k)) := by
  rintro ⟨hi, hj, hk⟩
  have bound := ok.2 S {i, j, k} hS.isClique (by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption)
  have count : ({i, j, k} : Finset (Fin d)).card = 3 := by simp [hij, hik, hjk]
  rw [hS.card_eq, count] at bound
  omega

theorem no_quad_miss (A : SimpleGraph (Fin 7)) (R : Fin 4 → Finset (Fin 7))
    (ok : admissible A R 4) {S : Finset (Fin 7)} (hS : Aᶜ.IsNClique 1 S)
    (h : ∀ j, Disjoint S (R j)) : False := by
  have bound := ok.2 S univ hS.isClique (fun i _ => h i)
  rw [hS.card_eq, card_univ, Fintype.card_fin] at bound
  omega

-- F and H may be partial lists. The row catalogue needs exact matches, so that
-- sorting chosen row indices only permutes the new vertices of the extension.
theorem reduce_four {m : ℕ} {J V : Type} (A : SimpleGraph (Fin 7))
    (B : J → SimpleGraph V) (C : Fin m → Finset (Fin 7))
    (cover : ∀ S : Finset (Fin 7), Aᶜ.IsClique S → ∃ u, C u = S)
    (F H : List Nat)
    (five : ∀ z ∈ F, Aᶜ.IsNClique 3 (maskSet 7 z))
    (four : ∀ z ∈ H, Aᶜ.IsNClique 2 (maskSet 7 z))
    (p : Fin m → Fin m → Prop) (q : Fin m → Fin m → Fin m → Prop)
    (pair : ∀ u v, (∀ z ∈ F, ¬ (Disjoint (maskSet 7 z) (C u) ∧
      Disjoint (maskSet 7 z) (C v))) → p u v)
    (triple : ∀ u v w, (∀ z ∈ H, ¬ (Disjoint (maskSet 7 z) (C u) ∧
      Disjoint (maskSet 7 z) (C v) ∧ Disjoint (maskSet 7 z) (C w))) → q u v w)
    (finish : ∀ f : Fin 4 → Fin m, Monotone f →
      p (f 0) (f 1) → p (f 0) (f 2) → p (f 0) (f 3) →
      p (f 1) (f 2) → p (f 1) (f 3) → p (f 2) (f 3) →
      q (f 0) (f 1) (f 2) → admissible A (C ∘ f) 4 → ∃ t, Nonempty (B t ≃g build A (C ∘ f)))
    (R : Fin 4 → Finset (Fin 7)) (ok : admissible A R 4) :
    ∃ t, Nonempty (B t ≃g build A R) := by
  choose g hg using fun i => cover (R i) (ok.1 i)
  let π := Tuple.sort g
  let f := g ∘ π
  have sorted : Monotone f := Tuple.monotone_sort g
  have rows : C ∘ f = R ∘ π := funext fun i => hg (π i)
  have perm : admissible A (C ∘ f) 4 := by
    rw [rows]
    exact admissible_permute ok π
  have hp (i j : Fin 4) (hne : i ≠ j) : p (f i) (f j) :=
    pair _ _ fun z hz => no_pair_miss perm hne (five z hz)
  have hq : q (f 0) (f 1) (f 2) :=
    triple _ _ _ fun z hz => no_triple_miss perm (i := 0) (j := 1) (k := 2)
      (by decide) (by decide) (by decide) (four z hz)
  obtain ⟨t, ⟨iso⟩⟩ := finish f sorted
    (hp 0 1 (by decide)) (hp 0 2 (by decide)) (hp 0 3 (by decide))
    (hp 1 2 (by decide)) (hp 1 3 (by decide)) (hp 2 3 (by decide)) hq perm
  rw [rows] at iso
  exact ⟨t, ⟨iso.trans (permuteIso A R π)⟩⟩

end RamseyDirect12

namespace RamseyMask

-- A row is marked if it contains at least one selected vertex below n.
def combined (cols : List Nat) (s : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let rest := combined cols s k
    if s.testBit k then cols[k]?.getD 0 ||| rest else rest

def avoid (n m : Nat) (cols : List Nat) (s : Nat) : Nat :=
  (2 ^ m - 1) ^^^ combined cols s n

private theorem combined_hit (cols : List Nat) (s t i n : Nat) (hi : i < n)
    (hs : s.testBit i = true) (hc : (cols[i]?.getD 0).testBit t = true) :
    (combined cols s n).testBit t = true := by
  induction n with
  | zero => exact (Nat.not_lt_zero i hi).elim
  | succ n ih =>
    rw [combined]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | h
    · by_cases hb : s.testBit n = true <;> simp [hb, ih h]
    · subst n
      simp [hs, hc]

theorem avoid_sound {n : Nat} {adj rows cols : List Nat}
    (ok : checkCover n adj rows cols = true) (s : Nat) (t : Fin rows.length)
    (hit : (avoid n rows.length cols s).testBit t.val = true) :
    Disjoint (setOfMask n s) (setOfMask n (rows.get t)) := by
  rw [checkCover, Bool.and_eq_true, List.all_eq_true] at ok
  apply Finset.disjoint_left.mpr
  intro i hi hr
  have hc : cols[i.val]?.getD 0 = column i.val rows :=
    eq_of_beq (ok.1 i.val (List.mem_range.mpr i.isLt))
  have hcol : (cols[i.val]?.getD 0).testBit t.val = true := by
    rw [hc, column_bit _ _ _ t.isLt]
    exact (Finset.mem_filter.mp hr).2
  have h := combined_hit cols s t.val i.val n i.isLt (Finset.mem_filter.mp hi).2 hcol
  simp [avoid, t.isLt, h] at hit

-- Out-of-range reads return zero, so a set bit certifies a valid index as well.
theorem avoid_get_sound {n : Nat} {adj rows cols : List Nat}
    (ok : checkCover n adj rows cols = true) (six : List Nat) (idx : Nat)
    (t : Fin rows.length)
    (hit : ((six.map (avoid n rows.length cols))[idx]?.getD 0).testBit t.val = true) :
    ∃ s, six[idx]? = some s ∧ Disjoint (setOfMask n s) (setOfMask n (rows.get t)) := by
  rw [List.getElem?_map] at hit
  cases hs : six[idx]? with
  | none => simp [hs] at hit
  | some s =>
    rw [hs] at hit
    exact ⟨s, rfl, avoid_sound ok s t hit⟩

end RamseyMask

/- Reduce the degree-four branch to sorted row indices, six pair tests and one
    triple test. Only the positions are distinct. Their rows may be equal. -/
namespace RamseyRoot

open SimpleGraph Finset RamseyMask

variable {n d : ℕ} {A : SimpleGraph (Fin n)} {R : Fin d → Finset (Fin n)}

theorem no_pair_miss (ok : admissible A R 6) {i j : Fin d} (hij : i ≠ j)
    {S : Finset (Fin n)} (hS : Aᶜ.IsNClique 5 S) :
    ¬ (Disjoint S (R i) ∧ Disjoint S (R j)) := by
  rintro ⟨hi, hj⟩
  have bound := ok.2 S {i, j} hS.isClique (by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl <;> assumption)
  have count : ({i, j} : Finset (Fin d)).card = 2 := by simp [hij]
  rw [hS.card_eq, count] at bound
  omega

end RamseyRoot

namespace RamseyFour
open RamseyMask RamseyRoot SimpleGraph Finset

-- Masks in L index rows disjoint from each particular witness.
def bad (i : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => if m.testBit i then m ||| bad i ms else bad i ms

def after (n i : Nat) (L : List Nat) : Nat :=
  (2^n - 1) ^^^ ((2^i - 1) ||| bad i L)

theorem allowed {n i j : Nat} {L : List Nat} (lt : j < n) (le : i ≤ j)
    (ok : ∀ m ∈ L, ¬ (m.testBit i = true ∧ m.testBit j = true)) :
    (after n i L).testBit j = true := by
  have zero : (bad i L).testBit j = false := by
    induction L with
    | nil => exact Nat.zero_testBit j
    | cons m ms ih =>
      have rest := ih (fun u hu => ok u (List.mem_cons_of_mem _ hu))
      by_cases b : m.testBit i = true
      · have no := Bool.eq_false_iff.mpr fun h => ok m List.mem_cons_self ⟨b, h⟩
        simp [bad, b, no, rest]
      · simp [bad, b, rest]
  simp [after, lt, Nat.not_lt_of_ge le, zero]

-- Recursion takes the highest set bit and keeps the lower part.
def each (accept : Nat → Bool) : Nat → Nat → Bool
  | 0, m => m == 0
  | k+1, m => m == 0 || (accept m.log2 && each accept k (m % (1 <<< m.log2)))

theorem each_sound {accept : Nat → Bool} {k m x : Nat}
    (ok : each accept k m = true) (hit : m.testBit x = true) : accept x = true := by
  have ne : m ≠ 0 := by rintro rfl; simp at hit
  induction k generalizing m with
  | zero => simp [each, ne] at ok
  | succ k ih =>
    simp only [each, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at ok
    obtain ⟨top, rest⟩ := ok.resolve_left ne
    have le := (Nat.le_log2 ne).mpr (Nat.ge_two_pow_of_testBit hit)
    rcases le.eq_or_lt with eq | smaller
    · exact eq.symm ▸ top
    · have low : (m % (1 <<< m.log2)).testBit x = true := by
        simp [Nat.one_shiftLeft, Nat.testBit_mod_two_pow, smaller, hit]
      exact ih rest low (by rintro h; simp [h] at low)

def admits (short : List Nat) (i j k : Nat) : Bool :=
  short.all fun m => !(m.testBit i && m.testBit j && m.testBit k)

def findFour (size : Nat) (next : Nat → Nat) (short : List Nat)
    (leaf : Nat → Nat → Nat → Nat → Bool) : Bool :=
  (List.range size).all fun i =>
    each (fun j =>
      let common := next i &&& next j
      each (fun k =>
        let last := common &&& next k
        last == 0 || !admits short i j k || each (leaf i j k) size last) size common)
      size (next i)

theorem findFour_sound {size : Nat} {next : Nat → Nat} {short : List Nat}
    {leaf : Nat → Nat → Nat → Nat → Bool} (ok : findFour size next short leaf = true)
    {i j k l : Nat} (hi : i < size)
    (ij : (next i).testBit j = true) (ik : (next i).testBit k = true)
    (il : (next i).testBit l = true) (jk : (next j).testBit k = true)
    (jl : (next j).testBit l = true) (kl : (next k).testBit l = true)
    (pass : admits short i j k = true) : leaf i j k l = true := by
  have first := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
  have second := each_sound first ij
  have hk : (next i &&& next j).testBit k = true := by simp [ik,jk]
  have third := each_sound second hk
  have hl : (next i &&& next j &&& next k).testBit l = true := by simp [il,jl,kl]
  have ne : next i &&& next j &&& next k ≠ 0 := by
    intro e
    simp [e] at hl
  simp [ne, pass] at third
  exact each_sound third hl

end RamseyFour

namespace RamseyFour
open RamseyRoot RamseyMask SimpleGraph Finset

def links (size : Nat) (L : List Nat) (i : Nat) : Nat :=
  (((List.range size).map (fun j => after size j L))[i]?).getD 0

theorem links_eq {n i : Nat} (hi : i < n) (L : List Nat) :
    links n L i = after n i L := by
  have h : i < (List.range n).length := by simpa using hi
  simp [links, List.getElem?_map, List.getElem?_eq_getElem h]

def rowAt (rs : List Nat) (j : Nat) := rs[j]?.getD 0

theorem avoid3 (a b c : Bool) (h : ¬ (a = true ∧ b = true ∧ c = true)) :
    (!(a && b && c)) = true := by
  cases a <;> cases b <;> cases c <;> simp_all

end RamseyFour

namespace RamseyDirect12
open RamseyRoot RamseyMask SimpleGraph Finset
open RamseyFour (links links_eq rowAt avoid3 after allowed admits findFour findFour_sound)

def accept (seed : Nat) (rs short cuts : List Nat) (u v w z : Nat) : Bool :=
  (!admits short u v z) || ((cuts.any fun m => m.testBit u && m.testBit v && m.testBit w && m.testBit z) ||
  records.contains (seed, [rowAt rs u, rowAt rs v, rowAt rs w, rowAt rs z]))

def test (i : Nat) (a rs cols F H K : List Nat) : Bool :=
  graphOK 7 a && (checkCover 7 a rs cols &&
    (finish a rs 7 0 0 && (F.all (independentOK 7 a 3) &&
    (H.all (independentOK 7 a 2) && (K.all (independentOK 7 a 1) &&
    findFour rs.length (links rs.length (F.map (avoid 7 rs.length cols)))
      (H.map (avoid 7 rs.length cols)) (accept i rs (H.map (avoid 7 rs.length cols)) (K.map (avoid 7 rs.length cols))))))))

theorem certified (i : Fin 9) (a rs cols F H K : List Nat)
    (eq : A7 i = graph 7 a)
    (ok : test i.val a rs cols F H K = true) (R : Fin 4 → Finset (Fin 7))
    (valid : admissible (A7 i) R 4) :
    ∃ t, Nonempty (RamseyDirect.A t ≃g build (A7 i) R) := by
  simp only [test, Bool.and_eq_true] at ok
  obtain ⟨gr, co, cv, sf, sh, sk, check⟩ := ok
  let C := fun u : Fin rs.length => maskSet 7 (rs.get u)
  let D := avoid 7 rs.length cols
  let N := links rs.length (F.map D)
  let P := fun u v : Fin rs.length => u ≤ v → (N u.val).testBit v.val = true
  let Q := fun u v w : Fin rs.length => admits (H.map D) u.val v.val w.val = true
  refine reduce_four _ RamseyDirect.A C ?_ F H ?_ ?_ P Q ?_ ?_ ?_ R valid
  · rw [eq]
    exact complete_rows gr cv
  · rw [eq]
    exact fun z hz => independent (List.all_eq_true.mp sf z hz)
  · rw [eq]
    exact fun z hz => independent (List.all_eq_true.mp sh z hz)
  · intro u v safe le
    unfold N
    rw [links_eq u.isLt]
    apply allowed v.isLt le
    intro m hm badPair
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hm
    exact safe z hz ⟨avoid_sound co z u badPair.1, avoid_sound co z v badPair.2⟩
  · intro u v w safe
    apply List.all_eq_true.mpr
    intro m hm
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hm
    apply avoid3
    rintro ⟨hu, hv, hw⟩
    exact safe z hz ⟨avoid_sound co z u hu, avoid_sound co z v hv, avoid_sound co z w hw⟩
  · intro f mono p01 p02 p03 p12 p13 p23 pass perm
    have hit := findFour_sound check (f 0).isLt (p01 (mono (by decide)))
      (p02 (mono (by decide))) (p03 (mono (by decide))) (p12 (mono (by decide)))
      (p13 (mono (by decide))) (p23 (mono (by decide))) pass
    let r := [rowAt rs (f 0).val, rowAt rs (f 1).val, rowAt rs (f 2).val, rowAt rs (f 3).val]
    rw [accept, Bool.or_eq_true] at hit
    have extra : admits (H.map D) (f 0).val (f 1).val (f 3).val = true := by
      apply List.all_eq_true.mpr
      intro m hm
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hm
      apply avoid3
      rintro ⟨hx, hy, hz'⟩
      have ind : (A7 i)ᶜ.IsNClique 2 (maskSet 7 z) := by
        rw [eq]
        exact independent (List.all_eq_true.mp sh z hz)
      exact no_triple_miss perm (i := 0) (j := 1) (k := 3)
        (by decide) (by decide) (by decide) ind
        ⟨avoid_sound co z (f 0) hx, avoid_sound co z (f 1) hy, avoid_sound co z (f 3) hz'⟩
    have left := hit.resolve_left (by rw [extra]; decide)
    rw [Bool.or_eq_true] at left
    rcases left with bad | good
    · obtain ⟨m, hm, bits⟩ := List.any_eq_true.mp bad
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hm
      simp only [Bool.and_eq_true] at bits
      have pair : (A7 i)ᶜ.IsNClique 1 (maskSet 7 z) := by
        rw [eq]
        exact independent (List.all_eq_true.mp sk z hz)
      exfalso
      apply no_quad_miss _ _ perm pair
      intro j
      fin_cases j
      · exact avoid_sound co z (f 0) bits.1.1.1
      · exact avoid_sound co z (f 1) bits.1.1.2
      · exact avoid_sound co z (f 2) bits.1.2
      · exact avoid_sound co z (f 3) bits.2
    have mem : (i.val, r) ∈ records := by simpa only [List.contains_iff_mem] using good
    have he : C ∘ f = fun j : Fin 4 => maskSet 7 (r[j.val]?.getD 0) := by
      have aux (u : Fin rs.length) : maskSet 7 (rs.get u) = maskSet 7 (rowAt rs u.val) := by
        simp [rowAt]
      funext j
      fin_cases j <;> exact aux _
    rw [he]
    exact record_sound i r mem

end RamseyDirect12

namespace RamseyDirect12
open SimpleGraph RamseyMask RamseyRoot

private def rs0 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 16, 17, 20, 21, 24, 28, 32, 34, 40, 42, 48, 56, 64, 65, 66, 67, 80, 81, 96, 98, 112]
private def cols0 : List Nat := [704684202, 2351434444, 183536, 11734784, 5113114624, 7532707840, 8573157376]
private def F0 : List Nat := [7, 14, 21, 28, 42, 56, 67, 81, 98, 112]
private def H0 : List Nat := []
private def K0 : List Nat := [1, 4, 8, 32, 64]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 35000000 in
private theorem pass0 : test 0 a7_0 rs0 cols0 F0 H0 K0 = true := by decide +kernel

theorem ext0 (R : Fin 4 → Finset (Fin 7)) (ok : admissible (A7 0) R 4) :
    ∃ t, Nonempty (RamseyDirect.A t ≃g build (A7 0) R) :=
  certified 0 a7_0 rs0 cols0 F0 H0 K0 rfl pass0 R ok

private def rs1 : List Nat := [2, 3, 6, 7, 10, 14, 20, 21, 24, 28, 34, 42, 56, 0, 1, 4, 5, 8, 12, 16, 17, 32, 40, 48, 64, 65, 80, 81, 96, 112]
private def cols1 : List Nat := [168902794, 3135, 361196, 4594480, 748164032, 819993600, 1056964608]
private def F1 : List Nat := [7, 14, 21, 28, 42, 56, 81, 112]
private def H1 : List Nat := [65, 96]
private def K1 : List Nat := [64, 4, 8]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 35000000 in
private theorem pass1 : test 1 a7_1 rs1 cols1 F1 H1 K1 = true := by decide +kernel

theorem ext1 (R : Fin 4 → Finset (Fin 7)) (ok : admissible (A7 1) R 4) :
    ∃ t, Nonempty (RamseyDirect.A t ≃g build (A7 1) R) :=
  certified 1 a7_1 rs1 cols1 F1 H1 K1 rfl pass1 R ok

private def rs2 : List Nat := [2, 3, 6, 7, 10, 14, 20, 21, 28, 56, 81, 0, 1, 4, 5, 8, 12, 16, 17, 24, 32, 40, 48, 64, 65, 80, 96, 112]
private def cols2 : List Nat := [17061002, 63, 90604, 2720560, 172885952, 208667136, 260047872]
private def F2 : List Nat := [7, 14, 21, 28, 56, 81, 112]
private def H2 : List Nat := [40, 65, 96]
private def K2 : List Nat := [2, 32, 64]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 35000000 in
private theorem pass2 : test 2 a7_2 rs2 cols2 F2 H2 K2 = true := by decide +kernel

theorem ext2 (R : Fin 4 → Finset (Fin 7)) (ok : admissible (A7 2) R 4) :
    ∃ t, Nonempty (RamseyDirect.A t ≃g build (A7 2) R) :=
  certified 2 a7_2 rs2 cols2 F2 H2 K2 rfl pass2 R ok

private def rs3 : List Nat := [4, 5, 6, 7, 10, 12, 14, 17, 20, 21, 28, 0, 1, 2, 3, 8, 16, 24, 32, 40, 48, 56, 64, 65, 66, 67, 96]
private def cols3 : List Nat := [41964170, 50356316, 1903, 2786416, 3344256, 71041024, 130023424]
private def F3 : List Nat := [7, 14, 21, 28, 56, 67]
private def H3 : List Nat := [65, 66, 96]
private def K3 : List Nat := [4]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 35000000 in
private theorem pass3 : test 3 a7_3 rs3 cols3 F3 H3 K3 = true := by decide +kernel

theorem ext3 (R : Fin 4 → Finset (Fin 7)) (ok : admissible (A7 3) R 4) :
    ∃ t, Nonempty (RamseyDirect.A t ≃g build (A7 3) R) :=
  certified 3 a7_3 rs3 cols3 F3 H3 K3 rfl pass3 R ok

private def rs4 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 16, 20, 24, 28, 32, 33, 40, 48, 56, 64, 65, 66, 67, 80, 96, 97, 112]
private def cols4 : List Nat := [155320490, 25168588, 44272, 1363712, 303624192, 471793664, 534773760]
private def F4 : List Nat := [7, 14, 28, 56, 67, 97, 112]
private def H4 : List Nat := []
private def K4 : List Nat := []

set_option maxRecDepth 12000 in
set_option maxHeartbeats 35000000 in
private theorem pass4 : test 4 a7_4 rs4 cols4 F4 H4 K4 = true := by decide +kernel

theorem ext4 (R : Fin 4 → Finset (Fin 7)) (ok : admissible (A7 4) R 4) :
    ∃ t, Nonempty (RamseyDirect.A t ≃g build (A7 4) R) :=
  certified 4 a7_4 rs4 cols4 F4 H4 K4 rfl pass4 R ok

private def rs5 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 16, 20, 24, 28, 32, 33, 40, 48, 56, 64, 65, 80, 96, 97, 112]
private def cols5 : List Nat := [37879978, 2764, 44272, 1363712, 77131776, 119472128, 132120576]
private def F5 : List Nat := [7, 14, 28, 56, 97, 112]
private def H5 : List Nat := []
private def K5 : List Nat := [2, 64]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 35000000 in
private theorem pass5 : test 5 a7_5 rs5 cols5 F5 H5 K5 = true := by decide +kernel

theorem ext5 (R : Fin 4 → Finset (Fin 7)) (ok : admissible (A7 5) R 4) :
    ∃ t, Nonempty (RamseyDirect.A t ≃g build (A7 5) R) :=
  certified 5 a7_5 rs5 cols5 F5 H5 K5 rfl pass5 R ok

private def rs6 : List Nat := [10, 14, 20, 28, 40, 56, 0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 16, 24, 32, 48, 64, 65, 80, 96, 112]
private def cols6 : List Nat := [2108032, 13059, 48142, 180283, 21692460, 25952304, 32505856]
private def F6 : List Nat := [7, 14, 28, 56, 112]
private def H6 : List Nat := [65, 96]
private def K6 : List Nat := []

set_option maxRecDepth 12000 in
set_option maxHeartbeats 35000000 in
private theorem pass6 : test 6 a7_6 rs6 cols6 F6 H6 K6 = true := by decide +kernel

theorem ext6 (R : Fin 4 → Finset (Fin 7)) (ok : admissible (A7 6) R 4) :
    ∃ t, Nonempty (RamseyDirect.A t ≃g build (A7 6) R) :=
  certified 6 a7_6 rs6 cols6 F6 H6 K6 rfl pass6 R ok

private def rs7 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 16, 20, 24, 28, 32, 33, 48, 64, 65, 80, 96, 97, 112]
private def cols7 : List Nat := [9568426, 2764, 44272, 52992, 19197952, 29818880, 33030144]
private def F7 : List Nat := [7, 14, 28, 97, 112]
private def H7 : List Nat := []
private def K7 : List Nat := []

set_option maxRecDepth 12000 in
set_option maxHeartbeats 35000000 in
private theorem pass7 : test 7 a7_7 rs7 cols7 F7 H7 K7 = true := by decide +kernel

theorem ext7 (R : Fin 4 → Finset (Fin 7)) (ok : admissible (A7 7) R 4) :
    ∃ t, Nonempty (RamseyDirect.A t ≃g build (A7 7) R) :=
  certified 7 a7_7 rs7 cols7 F7 H7 K7 rfl pass7 R ok

private def rs8 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 16, 24, 32, 40, 48, 56, 64, 65, 80, 96, 112]
private def cols8 : List Nat := [524458, 2764, 3312, 175872, 5451776, 6537216, 8126464]
private def F8 : List Nat := [7, 14, 56, 112]
private def H8 : List Nat := []
private def K8 : List Nat := []

set_option maxRecDepth 12000 in
set_option maxHeartbeats 35000000 in
private theorem pass8 : test 8 a7_8 rs8 cols8 F8 H8 K8 = true := by decide +kernel

theorem ext8 (R : Fin 4 → Finset (Fin 7)) (ok : admissible (A7 8) R 4) :
    ∃ t, Nonempty (RamseyDirect.A t ≃g build (A7 8) R) :=
  certified 8 a7_8 rs8 cols8 F8 H8 K8 rfl pass8 R ok

theorem extensions (i : Fin 9) (R : Fin 4 → Finset (Fin 7)) (ok : admissible (A7 i) R 4) :
    ∃ t, Nonempty (RamseyDirect.A t ≃g build (A7 i) R) := by
  fin_cases i
  · exact ext0 R ok
  · exact ext1 R ok
  · exact ext2 R ok
  · exact ext3 R ok
  · exact ext4 R ok
  · exact ext5 R ok
  · exact ext6 R ok
  · exact ext7 R ok
  · exact ext8 R ok


end RamseyDirect12

namespace RamseyDirect
open SimpleGraph Finset RamseyRoot
open scoped Classical

theorem degree_four (G : SimpleGraph (Fin 17)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (small : Gᶜ.CliqueFree 6) : ∃ v, G.degree v = 4 := by
  by_contra! never
  have odd (v : Fin 17) : Odd (G.degree v) := by
    have hi := RamseySmall.degree_lt G tri small v
    obtain ⟨ht, hs⟩ := RamseySmall.peel G tri small v
    have low := RamseySmall.r35_card _ ht hs
    rw [Gᶜ.card_neighborSet_eq_degree, G.degree_compl, Fintype.card_fin] at low
    have missed := never v
    rw [Nat.odd_iff]
    omega
  have par := G.even_card_odd_degree_vertices
  simp only [odd, filter_true, card_univ, Fintype.card_fin] at par
  obtain ⟨k, hk⟩ := par
  omega

theorem direct {I J : Type} (A : I → SimpleGraph (Fin 12)) (B : J → SimpleGraph (Fin 17))
    (base : ∀ H : SimpleGraph (Fin 12), H.CliqueFree 3 → Hᶜ.CliqueFree 5 →
      ∃ i, Nonempty (A i ≃g H))
    (extend : ∀ i (R : Fin 4 → Finset (Fin 12)), admissible (A i) R 5 →
      ∃ j, Nonempty (B j ≃g build (A i) R))
    (G : SimpleGraph (Fin 17)) (tri : G.CliqueFree 3) (small : Gᶜ.CliqueFree 6) :
    ∃ j, Nonempty (B j ≃g G) := by
  obtain ⟨v, dv⟩ := degree_four G tri small
  obtain ⟨i, R, ok, ⟨iso⟩⟩ := reconstruct A base G v (Fintype.card_fin _) dv tri small
  obtain ⟨j, ⟨e⟩⟩ := extend i R ok
  exact ⟨j, ⟨e.trans iso⟩⟩

end RamseyDirect

namespace RamseyDirect
open RamseyMask SimpleGraph Finset

def finish (a out : List Nat) : Nat → Nat → Nat → Bool
  | 0, p, _ => out.contains p
  | k+1, p, b =>
    finish a out k p b &&
      (b.testBit k || p.testBit k ||
        finish a out k (p ||| (1 <<< k)) (b ||| a[k]?.getD 0))

variable {a out : List Nat} {S : Finset (Fin 12)} {p b : Nat}

private theorem add_bit {x : Fin 12} (hx : x ∈ S) (sub : maskSet 12 p ⊆ S) :
    maskSet 12 (p ||| (1 <<< x.val)) ⊆ S := by
  intro y hy
  simp only [mem_maskSet, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
    Bool.or_eq_true, decide_eq_true_eq] at hy
  rcases hy with h | h
  · exact sub (mem_maskSet.mpr h)
  · exact (Fin.ext h : x = y) ▸ hx

private theorem more_blocked (g : graphOK 12 a = true) (ind : (graph 12 a)ᶜ.IsClique S)
    (free : ∀ y ∈ S, b.testBit y.val = false) {x : Fin 12} (hx : x ∈ S) :
    ∀ y ∈ S, (b ||| a[x.val]?.getD 0).testBit y.val = false := by
  intro y hy
  have ne : ¬ (graph 12 a).Adj x y := by
    by_cases e : x = y
    · exact e ▸ (graph 12 a).loopless.irrefl x
    · exact (ind hx hy e).2
  have no := Bool.eq_false_iff.mpr (mt (adj_iff g x y).mpr ne)
  simp [Nat.testBit_or, free y hy, no]

private theorem finish_sound (g : graphOK 12 a = true) (ind : (graph 12 a)ᶜ.IsClique S)
    (k : Nat) (le : k ≤ 12) (sub : maskSet 12 p ⊆ S)
    (free : ∀ y ∈ S, b.testBit y.val = false)
    (done : ∀ y ∈ S, k ≤ y.val → y ∈ maskSet 12 p)
    (ok : finish a out k p b = true) :
    ∃ m ∈ out, S = maskSet 12 m := by
  induction k generalizing p b with
  | zero =>
    have eq := Finset.Subset.antisymm (fun y hy => done y hy (Nat.zero_le _)) sub
    rw [finish] at ok
    exact ⟨p, by simpa using ok, eq⟩
  | succ k ih =>
    rw [finish, Bool.and_eq_true] at ok
    let x : Fin 12 := ⟨k, le⟩
    by_cases hm : x ∈ S ∧ x ∉ maskSet 12 p
    · have fr : b.testBit k = false := free x hm.1
      have zero : p.testBit k = false := Bool.eq_false_iff.mpr (fun h => hm.2 (mem_maskSet.mpr h))
      have inc := ok.2
      simp only [fr, zero, Bool.false_or] at inc
      apply ih (by omega) (add_bit hm.1 sub) (more_blocked g ind free hm.1) _ inc
      intro y hy h
      rcases h.eq_or_lt with e | lt
      · have eq : x = y := Fin.ext e
        subst y
        simp [mem_maskSet]
      · have hit := mem_maskSet.mp (done y hy lt)
        simp [mem_maskSet, hit]
    · apply ih (by omega) sub free _ ok.1
      intro y hy h
      rcases h.eq_or_lt with e | lt
      · have eq : x = y := Fin.ext e
        subst y
        exact of_not_not fun ne => hm ⟨hy, ne⟩
      · exact done y hy lt


theorem complete_rows (g : graphOK 12 a = true) (ok : finish a out 12 0 0 = true)
    (S : Finset (Fin 12)) (ind : (graph 12 a)ᶜ.IsClique S) :
    ∃ i : Fin out.length, maskSet 12 (out.get i) = S := by
  obtain ⟨m, hm, eq⟩ := finish_sound g ind 12 le_rfl
    (by simp [maskSet]) (fun y _ => Nat.zero_testBit y.val)
    (fun y _ hy => (Nat.not_le_of_lt y.isLt hy).elim) ok
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
  exact ⟨i, by rw [hi, eq]⟩

end RamseyDirect

namespace RamseyDirect

open SimpleGraph Finset RamseyMask RamseyRoot

variable {n d : ℕ} {A : SimpleGraph (Fin n)} {R : Fin d → Finset (Fin n)}

theorem no_pair_miss (ok : admissible A R 5) {i j : Fin d} (hij : i ≠ j)
    {S : Finset (Fin n)} (hS : Aᶜ.IsNClique 4 S) :
    ¬ (Disjoint S (R i) ∧ Disjoint S (R j)) := by
  rintro ⟨hi, hj⟩
  have bound := ok.2 S {i, j} hS.isClique (by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl <;> assumption)
  have count : ({i, j} : Finset (Fin d)).card = 2 := by simp [hij]
  rw [hS.card_eq, count] at bound
  omega

theorem no_triple_miss (ok : admissible A R 5) {i j k : Fin d}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {S : Finset (Fin n)} (hS : Aᶜ.IsNClique 3 S) :
    ¬ (Disjoint S (R i) ∧ Disjoint S (R j) ∧ Disjoint S (R k)) := by
  rintro ⟨hi, hj, hk⟩
  have bound := ok.2 S {i, j, k} hS.isClique (by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption)
  have count : ({i, j, k} : Finset (Fin d)).card = 3 := by simp [hij, hik, hjk]
  rw [hS.card_eq, count] at bound
  omega

theorem no_quad_miss (A : SimpleGraph (Fin 12)) (R : Fin 4 → Finset (Fin 12))
    (ok : admissible A R 5) {S : Finset (Fin 12)} (hS : Aᶜ.IsNClique 2 S)
    (h : ∀ j, Disjoint S (R j)) : False := by
  have bound := ok.2 S univ hS.isClique (fun i _ => h i)
  rw [hS.card_eq, card_univ, Fintype.card_fin] at bound
  omega

-- F and H may be partial lists. The row catalogue needs exact matches, so that
-- sorting chosen row indices only permutes the new vertices of the extension.
theorem reduce_four {m : ℕ} {J V : Type} (A : SimpleGraph (Fin 12))
    (B : J → SimpleGraph V) (C : Fin m → Finset (Fin 12))
    (cover : ∀ S : Finset (Fin 12), Aᶜ.IsClique S → ∃ u, C u = S)
    (F H : List Nat)
    (five : ∀ z ∈ F, Aᶜ.IsNClique 4 (maskSet 12 z))
    (four : ∀ z ∈ H, Aᶜ.IsNClique 3 (maskSet 12 z))
    (p : Fin m → Fin m → Prop) (q : Fin m → Fin m → Fin m → Prop)
    (pair : ∀ u v, (∀ z ∈ F, ¬ (Disjoint (maskSet 12 z) (C u) ∧
      Disjoint (maskSet 12 z) (C v))) → p u v)
    (triple : ∀ u v w, (∀ z ∈ H, ¬ (Disjoint (maskSet 12 z) (C u) ∧
      Disjoint (maskSet 12 z) (C v) ∧ Disjoint (maskSet 12 z) (C w))) → q u v w)
    (finish : ∀ f : Fin 4 → Fin m, Monotone f →
      p (f 0) (f 1) → p (f 0) (f 2) → p (f 0) (f 3) →
      p (f 1) (f 2) → p (f 1) (f 3) → p (f 2) (f 3) →
      q (f 0) (f 1) (f 2) → admissible A (C ∘ f) 5 → ∃ t, Nonempty (B t ≃g build A (C ∘ f)))
    (R : Fin 4 → Finset (Fin 12)) (ok : admissible A R 5) :
    ∃ t, Nonempty (B t ≃g build A R) := by
  choose g hg using fun i => cover (R i) (ok.1 i)
  let π := Tuple.sort g
  let f := g ∘ π
  have sorted : Monotone f := Tuple.monotone_sort g
  have rows : C ∘ f = R ∘ π := funext fun i => hg (π i)
  have perm : admissible A (C ∘ f) 5 := by
    rw [rows]
    exact admissible_permute ok π
  have hp (i j : Fin 4) (hne : i ≠ j) : p (f i) (f j) :=
    pair _ _ fun z hz => no_pair_miss perm hne (five z hz)
  have hq : q (f 0) (f 1) (f 2) :=
    triple _ _ _ fun z hz => no_triple_miss perm (i := 0) (j := 1) (k := 2)
      (by decide) (by decide) (by decide) (four z hz)
  obtain ⟨t, ⟨iso⟩⟩ := finish f sorted
    (hp 0 1 (by decide)) (hp 0 2 (by decide)) (hp 0 3 (by decide))
    (hp 1 2 (by decide)) (hp 1 3 (by decide)) (hp 2 3 (by decide)) hq perm
  rw [rows] at iso
  exact ⟨t, ⟨iso.trans (permuteIso A R π)⟩⟩

end RamseyDirect

namespace RamseyDirect
open RamseyRoot RamseyMask SimpleGraph Finset
open RamseyFour (links links_eq rowAt avoid3 after allowed admits findFour findFour_sound)

def accept (seed : Nat) (rs cuts : List Nat) (u v w z : Nat) : Bool :=
  (cuts.any fun m => m.testBit u && m.testBit v && m.testBit w && m.testBit z) ||
  records.contains (seed, [rowAt rs u, rowAt rs v, rowAt rs w, rowAt rs z])

def test (i : Nat) (a rs cols F H K : List Nat) : Bool :=
  graphOK 12 a && (checkCover 12 a rs cols &&
    (finish a rs 12 0 0 && (F.all (independentOK 12 a 4) &&
    (H.all (independentOK 12 a 3) && (K.all (independentOK 12 a 2) &&
    findFour rs.length (links rs.length (F.map (avoid 12 rs.length cols)))
      (H.map (avoid 12 rs.length cols)) (accept i rs (K.map (avoid 12 rs.length cols))))))))

theorem certified (i : Fin 12) (a rs cols F H K : List Nat)
    (eq : A i = graph 12 a)
    (ok : test i.val a rs cols F H K = true) (R : Fin 4 → Finset (Fin 12))
    (valid : admissible (A i) R 5) :
    ∃ t, Nonempty (Ramsey17.representatives t ≃g build (A i) R) := by
  simp only [test, Bool.and_eq_true] at ok
  obtain ⟨gr, co, cv, sf, sh, sk, check⟩ := ok
  let C := fun u : Fin rs.length => maskSet 12 (rs.get u)
  let D := avoid 12 rs.length cols
  let N := links rs.length (F.map D)
  let P := fun u v : Fin rs.length => u ≤ v → (N u.val).testBit v.val = true
  let Q := fun u v w : Fin rs.length => admits (H.map D) u.val v.val w.val = true
  refine reduce_four _ Ramsey17.representatives C ?_ F H ?_ ?_ P Q ?_ ?_ ?_ R valid
  · rw [eq]
    exact complete_rows gr cv
  · rw [eq]
    exact fun z hz => independent (List.all_eq_true.mp sf z hz)
  · rw [eq]
    exact fun z hz => independent (List.all_eq_true.mp sh z hz)
  · intro u v safe le
    unfold N
    rw [links_eq u.isLt]
    apply allowed v.isLt le
    intro m hm badPair
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hm
    exact safe z hz ⟨avoid_sound co z u badPair.1, avoid_sound co z v badPair.2⟩
  · intro u v w safe
    apply List.all_eq_true.mpr
    intro m hm
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hm
    apply avoid3
    rintro ⟨hu, hv, hw⟩
    exact safe z hz ⟨avoid_sound co z u hu, avoid_sound co z v hv, avoid_sound co z w hw⟩
  · intro f mono p01 p02 p03 p12 p13 p23 pass perm
    have hit := findFour_sound check (f 0).isLt (p01 (mono (by decide)))
      (p02 (mono (by decide))) (p03 (mono (by decide))) (p12 (mono (by decide)))
      (p13 (mono (by decide))) (p23 (mono (by decide))) pass
    let r := [rowAt rs (f 0).val, rowAt rs (f 1).val, rowAt rs (f 2).val, rowAt rs (f 3).val]
    rw [accept, Bool.or_eq_true] at hit
    rcases hit with bad | good
    · obtain ⟨m, hm, bits⟩ := List.any_eq_true.mp bad
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hm
      simp only [Bool.and_eq_true] at bits
      have pair : (A i)ᶜ.IsNClique 2 (maskSet 12 z) := by
        rw [eq]
        exact independent (List.all_eq_true.mp sk z hz)
      exfalso
      apply no_quad_miss _ _ perm pair
      intro j
      fin_cases j
      · exact avoid_sound co z (f 0) bits.1.1.1
      · exact avoid_sound co z (f 1) bits.1.1.2
      · exact avoid_sound co z (f 2) bits.1.2
      · exact avoid_sound co z (f 3) bits.2
    have mem : (i.val, r) ∈ records := by simpa only [List.contains_iff_mem] using good
    have he : C ∘ f = fun j : Fin 4 => maskSet 12 (r[j.val]?.getD 0) := by
      have aux (u : Fin rs.length) : maskSet 12 (rs.get u) = maskSet 12 (rowAt rs u.val) := by
        simp [rowAt]
      funext j
      fin_cases j <;> exact aux _
    rw [he]
    exact record_sound i r mem

end RamseyDirect

namespace RamseyDirect
open SimpleGraph RamseyMask RamseyRoot

private def rs0 : List Nat := [3168, 96, 112, 224, 240, 1120, 1136, 2144, 2272, 3072, 3076, 3080, 3084, 3104, 3112, 3136, 3140, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 32, 33, 40, 41, 48, 49, 64, 66, 68, 70, 80, 82, 128, 129, 130, 144, 145, 146, 160, 161, 176, 177, 192, 194, 208, 210, 256, 257, 258, 260, 262, 264, 265, 268, 320, 322, 324, 326, 384, 385, 386, 448, 450, 512, 513, 514, 516, 518, 520, 521, 524, 528, 529, 530, 544, 545, 552, 553, 560, 561, 1024, 1026, 1028, 1030, 1032, 1036, 1040, 1042, 1056, 1064, 1072, 1088, 1090, 1092, 1094, 1104, 1106, 1536, 1538, 1540, 1542, 1544, 1548, 1552, 1554, 1568, 1576, 1584, 2048, 2049, 2052, 2056, 2057, 2060, 2080, 2081, 2088, 2089, 2112, 2116, 2176, 2177, 2208, 2209, 2240, 2304, 2305, 2308, 2312, 2313, 2316, 2368, 2372, 2432, 2433, 2496]
private def cols0 : List Nat := [5774646431149652584103190629615870698323968, 5624608424610606732091665349607424, 1785974995340007607970342104689977095951360, 609854479480576775946541093449610414807040, 49357620340603280481356843210244180, 4163214775509277788427917445001556025855, 13246767191313414203458873554817526374957567, 19523700802088844341213405515676140114542872, 22289856162789153110707251450437581236338688, 83036185226832587353743680667123712, 83076749427072232235142872542871137, 22300745115453873404978476216160420238589825]
private def F0 : List Nat := [177, 210, 240, 326, 450, 553, 561, 1094, 1106, 1136, 1542, 1548, 1554, 1576, 1584, 2089, 2209, 2272, 2313, 2316, 2372, 2433, 2496, 3084, 3112, 3140, 3168]
private def H0 : List Nat := [385, 521, 262, 530]
private def K0 : List Nat := []

set_option maxRecDepth 12000 in
set_option maxHeartbeats 35000000 in
private theorem pass0 : test 0 a0 rs0 cols0 F0 H0 K0 = true := by decide +kernel

theorem ext0 (R : Fin 4 → Finset (Fin 12)) (ok : admissible (A 0) R 5) :
    ∃ t, Nonempty (Ramsey17.representatives t ≃g build (A 0) R) :=
  certified 0 a0 rs0 cols0 F0 H0 K0 rfl pass0 R ok

private def rs1 : List Nat := [1545, 1548, 2569, 2572, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 32, 33, 40, 41, 48, 49, 64, 66, 68, 70, 80, 82, 96, 112, 128, 130, 132, 134, 136, 140, 160, 168, 192, 194, 196, 198, 224, 256, 257, 258, 264, 265, 272, 273, 274, 288, 289, 296, 297, 304, 305, 384, 386, 392, 416, 424, 512, 513, 514, 516, 518, 520, 521, 524, 528, 529, 530, 576, 578, 580, 582, 592, 594, 1024, 1025, 1026, 1028, 1030, 1032, 1033, 1036, 1040, 1041, 1042, 1152, 1154, 1156, 1158, 1160, 1164, 1280, 1281, 1282, 1288, 1289, 1296, 1297, 1298, 1408, 1410, 1416, 1536, 1537, 1538, 1540, 1542, 1544, 1552, 1553, 1554, 2048, 2049, 2052, 2056, 2057, 2060, 2064, 2065, 2080, 2081, 2088, 2089, 2096, 2097, 2112, 2116, 2128, 2144, 2160, 2176, 2180, 2184, 2188, 2208, 2216, 2240, 2244, 2272, 2560, 2561, 2564, 2568, 2576, 2577, 2624, 2628, 2640]
private def cols1 : List Nat := [379113121070780009429772243655329695460041765, 22417298176191619448141729922826560, 1474855919594463173465177765713196307808520586, 90161345874046137019468507370573935382236687, 3389727399906604863274933108821358162694664192, 6637537215335859388989603662423842038448128, 5005144598001965829513455008131602453918384128, 11128594527853398937830223731200834974777344, 81090024333351855365603400351744, 5697840398266031457892542262157265194486595599, 41538374867976389573340313340084227, 5708990770782301149364865256769736574897225740]
private def F1 : List Nat := [198, 297, 305, 424, 582, 594, 1158, 1164, 1289, 1297, 1298, 1410, 1416, 1542, 1545, 1548, 1553, 1554, 2089, 2097, 2160, 2188, 2216, 2244, 2272, 2569, 2572, 2577, 2628, 2640]
private def H1 : List Nat := [82, 416]
private def K1 : List Nat := []

set_option maxRecDepth 12000 in
set_option maxHeartbeats 35000000 in
private theorem pass1 : test 1 a1 rs1 cols1 F1 H1 K1 = true := by decide +kernel

theorem ext1 (R : Fin 4 → Finset (Fin 12)) (ok : admissible (A 1) R 5) :
    ∃ t, Nonempty (Ramsey17.representatives t ≃g build (A 1) R) :=
  certified 1 a1 rs1 cols1 F1 H1 K1 rfl pass1 R ok

private def rs2 : List Nat := [1545, 1548, 2188, 2216, 2244, 2272, 2569, 2572, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 32, 33, 40, 41, 48, 49, 64, 66, 68, 70, 80, 82, 96, 112, 128, 130, 132, 134, 136, 140, 160, 168, 192, 194, 196, 198, 224, 256, 257, 258, 264, 265, 272, 273, 274, 288, 289, 296, 297, 304, 305, 384, 386, 392, 416, 424, 512, 513, 514, 516, 518, 520, 521, 524, 528, 529, 530, 576, 578, 580, 582, 592, 594, 1024, 1025, 1026, 1028, 1030, 1032, 1033, 1036, 1152, 1154, 1156, 1158, 1160, 1164, 1280, 1281, 1282, 1288, 1289, 1408, 1410, 1416, 1536, 1537, 1538, 1540, 1542, 1544, 2048, 2049, 2052, 2056, 2057, 2060, 2064, 2065, 2080, 2081, 2088, 2089, 2096, 2097, 2112, 2116, 2128, 2144, 2160, 2176, 2180, 2184, 2208, 2240, 2560, 2561, 2564, 2568, 2576, 2577, 2624, 2628, 2640]
private def cols2 : List Nat := [740468576874744419944478752819639689036353, 411048186450411199676457096057856, 2876109147729141773102392908151214894520470, 176950891836171667582889430192373161320655, 6620975283738628550577838065658114838298624, 5975876762050035535636095651312135831592, 9768124357184526978285810434824154445250608, 21097506766923283360435156876045085311036, 20203181441174299504132382261248, 11128594529060163318971924783127593698197699, 1298074209798003628674107383480323, 11150372597967237356134152229191556670685436]
private def F2 : List Nat := [198, 297, 305, 424, 582, 594, 1158, 1164, 1289, 1410, 1416, 1542, 1545, 1548, 2089, 2097, 2160, 2188, 2216, 2244, 2272, 2569, 2572, 2577, 2628, 2640]
private def H2 : List Nat := [82, 1282, 416, 529]
private def K2 : List Nat := []

set_option maxRecDepth 12000 in
set_option maxHeartbeats 35000000 in
private theorem pass2 : test 2 a2 rs2 cols2 F2 H2 K2 = true := by decide +kernel

theorem ext2 (R : Fin 4 → Finset (Fin 12)) (ok : admissible (A 2) R 5) :
    ∃ t, Nonempty (Ramsey17.representatives t ≃g build (A 2) R) :=
  certified 2 a2 rs2 cols2 F2 H2 K2 rfl pass2 R ok

private def rs3 : List Nat := [0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 32, 33, 40, 41, 48, 49, 64, 66, 68, 70, 80, 82, 96, 112, 128, 130, 132, 134, 136, 140, 160, 168, 192, 194, 196, 198, 224, 256, 257, 258, 260, 262, 264, 265, 268, 272, 273, 274, 384, 386, 388, 390, 392, 396, 512, 513, 514, 516, 518, 520, 521, 524, 528, 529, 530, 576, 578, 580, 582, 592, 594, 768, 769, 770, 772, 774, 776, 777, 780, 784, 785, 786, 1024, 1025, 1028, 1032, 1033, 1036, 1040, 1041, 1056, 1057, 1064, 1065, 1072, 1073, 1088, 1092, 1104, 1120, 1136, 1152, 1156, 1160, 1164, 1184, 1192, 1216, 1220, 1248, 1536, 1537, 1540, 1544, 1545, 1548, 1552, 1553, 1600, 1604, 1616, 2048, 2049, 2050, 2056, 2057, 2064, 2065, 2066, 2080, 2081, 2088, 2089, 2096, 2097, 2112, 2114, 2128, 2130, 2144, 2160, 2176, 2178, 2184, 2208, 2216, 2240, 2242, 2272, 2304, 2305, 2306, 2312, 2313, 2320, 2321, 2322, 2432, 2434, 2440]
private def cols3 : List Nat := [117034368405692173357968478277057823903339074114, 919516348223105618060278484096459819888896377876, 1423389399631408136603646305829912728, 1495867102143143715713987377485380473542362030304, 319707382635075663631201411384121658605815564032, 851695458426897669772311173536171373002618880, 1254329809785990318733632604156212246027829248, 2559049537835489025159548225794308742827149885440, 2921576026969099876526321046147343006861375832064, 5314315834720067484321851229335453696, 5316911983129992085058311207723728896, 2923003274656488924424230001940950811070743707648]
private def F3 : List Nat := [198, 390, 396, 582, 594, 774, 777, 780, 785, 786, 1065, 1073, 1136, 1164, 1192, 1220, 1248, 1545, 1548, 1553, 1604, 1616, 2089, 2097, 2130, 2160, 2216, 2242, 2272, 2313, 2321, 2322, 2434, 2440]
private def H3 : List Nat := []
private def K3 : List Nat := []

set_option maxRecDepth 12000 in
set_option maxHeartbeats 35000000 in
private theorem pass3 : test 3 a3 rs3 cols3 F3 H3 K3 = true := by decide +kernel

theorem ext3 (R : Fin 4 → Finset (Fin 12)) (ok : admissible (A 3) R 5) :
    ∃ t, Nonempty (Ramsey17.representatives t ≃g build (A 3) R) :=
  certified 3 a3 rs3 cols3 F3 H3 K3 rfl pass3 R ok

private def rs4 : List Nat := [768, 769, 1065, 1192, 1569, 1696, 1792, 1793, 2176, 2184, 2208, 2216, 2308, 2316, 2320, 2321, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 32, 33, 40, 41, 48, 49, 64, 66, 68, 70, 80, 82, 96, 112, 128, 130, 132, 134, 136, 140, 160, 168, 192, 194, 196, 198, 224, 256, 257, 258, 260, 262, 264, 265, 268, 272, 273, 274, 512, 513, 514, 528, 529, 530, 544, 545, 560, 561, 576, 578, 592, 594, 608, 624, 640, 642, 672, 704, 706, 736, 770, 784, 785, 786, 1024, 1025, 1026, 1028, 1030, 1032, 1033, 1036, 1056, 1057, 1064, 1152, 1154, 1156, 1158, 1160, 1164, 1184, 1280, 1281, 1282, 1284, 1286, 1288, 1289, 1292, 1536, 1537, 1538, 1568, 1664, 1666, 1794, 2048, 2049, 2052, 2056, 2057, 2060, 2064, 2065, 2080, 2081, 2088, 2089, 2096, 2097, 2112, 2116, 2128, 2144, 2160, 2180, 2188, 2240, 2244, 2272, 2304, 2305, 2312, 2313]
private def cols4 : List Nat := [3568351006967213606563462430684364430628782230, 16628381446435979190959251591187922944, 123351762613575204514736073105840223406272512, 4304110348664774100638557770345606389629463052, 7234403120739153901319118421422109085450240, 187111746993107225986099286070944540854848572, 323012356234966994703461183877049518932361216, 345661558553236600060539464474307765752303400, 5352178858446677984934834609861034578517487811, 21101494435561419524025209484329615603, 21267647930082773887890152414687265020, 5708990749556191591674489911337067581045538560]
private def F4 : List Nat := [198, 561, 594, 624, 706, 736, 785, 786, 1065, 1158, 1164, 1192, 1286, 1289, 1292, 1569, 1666, 1696, 1793, 1794, 2089, 2097, 2160, 2188, 2216, 2244, 2272, 2313, 2316, 2321]
private def H4 : List Nat := [70, 82, 2128]
private def K4 : List Nat := [12, 17]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 35000000 in
private theorem pass4 : test 4 a4 rs4 cols4 F4 H4 K4 = true := by decide +kernel

theorem ext4 (R : Fin 4 → Finset (Fin 12)) (ok : admissible (A 4) R 5) :
    ∃ t, Nonempty (Ramsey17.representatives t ≃g build (A 4) R) :=
  certified 4 a4 rs4 cols4 F4 H4 K4 rfl pass4 R ok

private def rs5 : List Nat := [1298, 1793, 2089, 2160, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 32, 33, 40, 41, 48, 49, 64, 66, 68, 70, 80, 82, 96, 112, 128, 130, 132, 134, 136, 140, 160, 168, 192, 194, 196, 198, 224, 256, 257, 258, 260, 262, 264, 265, 268, 272, 273, 274, 512, 513, 516, 520, 521, 524, 544, 545, 552, 553, 640, 644, 648, 652, 672, 680, 768, 769, 772, 776, 777, 780, 1024, 1025, 1026, 1040, 1041, 1042, 1056, 1057, 1072, 1073, 1088, 1090, 1104, 1106, 1120, 1136, 1152, 1154, 1184, 1216, 1218, 1248, 1280, 1281, 1282, 1296, 1297, 1536, 1537, 1568, 1569, 1664, 1696, 1792, 2048, 2049, 2050, 2052, 2054, 2056, 2057, 2060, 2064, 2065, 2066, 2080, 2081, 2088, 2096, 2097, 2112, 2114, 2116, 2118, 2128, 2130, 2144, 2304, 2305, 2306, 2308, 2310, 2312, 2313, 2316, 2320, 2321, 2322]
private def cols5 : List Nat := [3146955630585769330465107911289122573329446, 5685863817069109838778229899190422802022721, 828077238555744063021190257087269304273280, 1219577465340938631724869623784747550772740, 9758650783108873090083074042689242304901129, 2763465226434370601048822202179015114764, 5401982575010984586333377580445372252168, 243544895689351075444723665600512, 11144928081724007255123944903374627871391747, 643966504953719458816083135299586, 649037107279074521703354879442947, 11150372598616274463451005682757868711837708]
private def F5 : List Nat := [198, 553, 652, 680, 777, 780, 1073, 1106, 1136, 1218, 1248, 1297, 1298, 1569, 1696, 1793, 2089, 2097, 2118, 2130, 2160, 2310, 2313, 2316, 2321, 2322]
private def H5 : List Nat := [262, 1664, 2060]
private def K5 : List Nat := []

set_option maxRecDepth 12000 in
set_option maxHeartbeats 35000000 in
private theorem pass5 : test 5 a5 rs5 cols5 F5 H5 K5 = true := by decide +kernel

theorem ext5 (R : Fin 4 → Finset (Fin 12)) (ok : admissible (A 5) R 5) :
    ∃ t, Nonempty (Ramsey17.representatives t ≃g build (A 5) R) :=
  certified 5 a5 rs5 cols5 F5 H5 K5 rfl pass5 R ok

private def rs6 : List Nat := [2306, 2312, 2313, 2322, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 32, 33, 40, 41, 48, 49, 64, 66, 68, 70, 80, 82, 96, 112, 128, 130, 132, 134, 136, 140, 160, 168, 192, 194, 196, 198, 224, 256, 257, 258, 260, 262, 264, 265, 268, 272, 273, 274, 512, 513, 516, 520, 521, 524, 544, 545, 552, 553, 640, 644, 648, 652, 672, 680, 768, 769, 772, 776, 777, 780, 1024, 1025, 1026, 1028, 1030, 1040, 1041, 1042, 1088, 1090, 1092, 1094, 1104, 1106, 1280, 1281, 1282, 1284, 1286, 1296, 1297, 1298, 1536, 1537, 1540, 1792, 1793, 1796, 2048, 2049, 2050, 2056, 2057, 2064, 2065, 2066, 2080, 2081, 2088, 2089, 2096, 2097, 2112, 2114, 2128, 2130, 2144, 2160, 2176, 2178, 2184, 2208, 2216, 2240, 2242, 2272, 2304, 2305, 2320, 2321]
private def cols6 : List Nat := [27222699226380968434019345640050805515300, 703495255500219920009016833517530661193, 5719399966414712408037713250688, 212707876495653025920242067141787258374, 32674544865280511949030545258381066137608, 1624480168200211044210119709653039284224, 2392444238913984755355825509987279437824, 2711625111401228381304838845691263451136, 40833884039544007209400089742738410438671, 9982748514576229392544444710912, 10141204764046903349016463933440, 43556142955738918521486114539292705423375]
private def F6 : List Nat := [198, 553, 652, 680, 777, 780, 1094, 1106, 1286, 1297, 1298, 1793, 1796, 2089, 2097, 2130, 2160, 2216, 2242, 2272, 2313, 2321, 2322]
private def H6 : List Nat := [224, 1540]
private def K6 : List Nat := []

set_option maxRecDepth 12000 in
set_option maxHeartbeats 35000000 in
private theorem pass6 : test 6 a6 rs6 cols6 F6 H6 K6 = true := by decide +kernel

theorem ext6 (R : Fin 4 → Finset (Fin 12)) (ok : admissible (A 6) R 5) :
    ∃ t, Nonempty (Ramsey17.representatives t ≃g build (A 6) R) :=
  certified 6 a6 rs6 cols6 F6 H6 K6 rfl pass6 R ok

private def rs7 : List Nat := [0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 32, 33, 40, 41, 48, 49, 64, 66, 68, 70, 80, 82, 96, 112, 128, 130, 132, 134, 136, 140, 160, 168, 192, 194, 196, 198, 224, 256, 257, 258, 260, 262, 264, 265, 268, 272, 273, 274, 512, 513, 516, 520, 521, 524, 544, 545, 552, 553, 640, 644, 648, 652, 672, 680, 768, 769, 772, 776, 777, 780, 1024, 1025, 1026, 1028, 1030, 1040, 1041, 1042, 1088, 1090, 1092, 1094, 1104, 1106, 1280, 1281, 1282, 1284, 1286, 1296, 1297, 1298, 1536, 1537, 1540, 1792, 1793, 1796, 2048, 2049, 2050, 2056, 2057, 2064, 2065, 2066, 2080, 2081, 2088, 2089, 2096, 2097, 2112, 2114, 2128, 2130, 2144, 2160, 2176, 2178, 2184, 2208, 2216, 2240, 2242, 2272]
private def cols7 : List Nat := [6867044118209809336065344334287426, 43968453468763745000563552094845666324, 357462497900919525502357078168, 13294242280978314120015129196361703648, 464852554401216034161434058207364864, 101530010512513190263132481853314955264, 149527764932124047209739094374204964864, 169476569462576773831552427855703965696, 564461974612196053182889066496, 623921782161014337034027794432, 633825297752931459313528995840, 170141182826643931617572602967532503040]
private def F7 : List Nat := [198, 553, 652, 680, 777, 780, 1094, 1106, 1286, 1297, 1298, 1793, 1796, 2089, 2097, 2130, 2160, 2216, 2242, 2272]
private def H7 : List Nat := []
private def K7 : List Nat := []

set_option maxRecDepth 12000 in
set_option maxHeartbeats 35000000 in
private theorem pass7 : test 7 a7 rs7 cols7 F7 H7 K7 = true := by decide +kernel

theorem ext7 (R : Fin 4 → Finset (Fin 12)) (ok : admissible (A 7) R 5) :
    ∃ t, Nonempty (Ramsey17.representatives t ≃g build (A 7) R) :=
  certified 7 a7 rs7 cols7 F7 H7 K7 rfl pass7 R ok

private def rs8 : List Nat := [0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 32, 33, 40, 41, 48, 49, 64, 66, 68, 70, 80, 82, 96, 112, 128, 130, 132, 134, 136, 140, 160, 168, 192, 194, 196, 198, 224, 256, 257, 258, 260, 262, 264, 265, 268, 272, 273, 274, 512, 513, 514, 516, 518, 520, 521, 524, 640, 642, 644, 646, 648, 652, 768, 769, 770, 772, 774, 776, 777, 780, 1024, 1025, 1026, 1040, 1041, 1042, 1056, 1057, 1072, 1073, 1088, 1090, 1104, 1106, 1120, 1136, 1152, 1154, 1184, 1216, 1218, 1248, 1280, 1281, 1282, 1296, 1297, 1298, 1536, 1537, 1538, 1664, 1666, 1792, 1793, 1794, 2048, 2049, 2052, 2056, 2057, 2060, 2064, 2065, 2080, 2081, 2088, 2089, 2096, 2097, 2112, 2116, 2128, 2144, 2160, 2176, 2180, 2184, 2188, 2208, 2216, 2240, 2244, 2272, 2304, 2305, 2308, 2312, 2313, 2316, 2320, 2321]
private def cols8 : List Nat := [6359198641362107624698234922843139181990466, 94165480776996466458458313720852, 1579766211183773922145297691555189596094616, 2442887619672435150985040074636331405304032, 8362834643565144608762272599304512416614144, 25927879747411389792032011267069194663936, 38194037230892590596946261175562049290240, 43471072389371444688003310544157281353728, 11106816456442032236452260671631167382880256, 161625451531460431369314527870976, 162259276826852180150143187681280, 11150372599103052293938645772932602742702080]
private def F8 : List Nat := [198, 646, 652, 774, 777, 780, 1073, 1106, 1136, 1218, 1248, 1297, 1298, 1666, 1793, 1794, 2089, 2097, 2160, 2188, 2216, 2244, 2272, 2313, 2316, 2321]
private def H8 : List Nat := []
private def K8 : List Nat := []

set_option maxRecDepth 12000 in
set_option maxHeartbeats 35000000 in
private theorem pass8 : test 8 a8 rs8 cols8 F8 H8 K8 = true := by decide +kernel

theorem ext8 (R : Fin 4 → Finset (Fin 12)) (ok : admissible (A 8) R 5) :
    ∃ t, Nonempty (Ramsey17.representatives t ≃g build (A 8) R) :=
  certified 8 a8 rs8 cols8 F8 H8 K8 rfl pass8 R ok

private def rs9 : List Nat := [2188, 2216, 2244, 2272, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 32, 33, 40, 41, 48, 49, 64, 66, 68, 70, 80, 82, 96, 112, 128, 130, 132, 134, 136, 140, 160, 168, 192, 194, 196, 198, 224, 256, 257, 258, 260, 262, 264, 265, 268, 272, 273, 274, 512, 513, 514, 516, 518, 520, 521, 524, 640, 642, 644, 646, 648, 652, 768, 769, 770, 772, 774, 776, 777, 780, 1024, 1025, 1026, 1040, 1041, 1042, 1056, 1057, 1072, 1073, 1088, 1090, 1104, 1106, 1120, 1136, 1152, 1154, 1184, 1216, 1218, 1248, 1536, 1537, 1538, 1664, 1666, 2048, 2049, 2052, 2056, 2057, 2060, 2064, 2065, 2080, 2081, 2088, 2089, 2096, 2097, 2112, 2116, 2128, 2144, 2160, 2176, 2180, 2184, 2208, 2240, 2304, 2305, 2308, 2312, 2313, 2316, 2320, 2321]
private def cols9 : List Nat := [12420361652356156583723944279872590128160, 3214080561263393160243017957696, 3068024550312745404545201137033754446213, 4774602821703727904246010929697247333891, 16335278428319474081688713986853190529024, 23343268692782811973029870254925250570, 45110675248037061288978639574316089356, 82412139697597029899950270842752991247, 21693000891209827083421498136943917006848, 4912146113663311786557631889408, 5070602363133985743029651111936, 21778071477869459260743057269646352711695]
private def F9 : List Nat := [198, 646, 652, 774, 777, 780, 1073, 1106, 1136, 1218, 1248, 1666, 2089, 2097, 2160, 2188, 2216, 2244, 2272, 2313, 2316, 2321]
private def H9 : List Nat := [273, 1538]
private def K9 : List Nat := []

set_option maxRecDepth 12000 in
set_option maxHeartbeats 35000000 in
private theorem pass9 : test 9 a9 rs9 cols9 F9 H9 K9 = true := by decide +kernel

theorem ext9 (R : Fin 4 → Finset (Fin 12)) (ok : admissible (A 9) R 5) :
    ∃ t, Nonempty (Ramsey17.representatives t ≃g build (A 9) R) :=
  certified 9 a9 rs9 cols9 F9 H9 K9 rfl pass9 R ok

private def rs10 : List Nat := [0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 32, 33, 40, 41, 48, 49, 64, 66, 68, 70, 80, 82, 96, 112, 128, 130, 132, 134, 136, 140, 160, 168, 192, 194, 196, 198, 224, 256, 257, 258, 260, 262, 264, 265, 268, 272, 273, 274, 512, 513, 514, 516, 518, 520, 521, 524, 640, 642, 644, 646, 648, 652, 768, 769, 770, 772, 774, 776, 777, 780, 1024, 1025, 1026, 1040, 1041, 1042, 1056, 1057, 1072, 1073, 1088, 1090, 1104, 1106, 1120, 1136, 1152, 1154, 1184, 1216, 1218, 1248, 1536, 1537, 1538, 1664, 1666, 2048, 2049, 2052, 2056, 2057, 2060, 2064, 2065, 2080, 2081, 2088, 2089, 2096, 2097, 2112, 2116, 2128, 2144, 2160, 2304, 2305, 2308, 2312, 2313, 2316, 2320, 2321]
private def cols10 : List Nat := [24261864656943631387417673138431939138, 200880035078962072515188622356, 5991921983604594545768034390431498392, 9305587273263791658797647495103013088, 32009272905989720665112171329748043520, 129726297514009875410559830652483584, 160961211432484584753550852834066432, 247433265361244639569085726720, 42369142365644195800769282119479328768, 307009132103956986659851993088, 316912647695874108939353194496, 42535295548204657875864475554795225088]
private def F10 : List Nat := [198, 646, 652, 774, 777, 780, 1073, 1106, 1136, 1218, 1248, 1666, 2089, 2097, 2160, 2313, 2316, 2321]
private def H10 : List Nat := [2116]
private def K10 : List Nat := []

set_option maxRecDepth 12000 in
set_option maxHeartbeats 35000000 in
private theorem pass10 : test 10 a10 rs10 cols10 F10 H10 K10 = true := by decide +kernel

theorem ext10 (R : Fin 4 → Finset (Fin 12)) (ok : admissible (A 10) R 5) :
    ∃ t, Nonempty (Ramsey17.representatives t ≃g build (A 10) R) :=
  certified 10 a10 rs10 cols10 F10 H10 K10 rfl pass10 R ok

private def rs11 : List Nat := [0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 32, 33, 40, 41, 48, 49, 64, 66, 68, 70, 80, 82, 96, 112, 128, 129, 130, 132, 134, 136, 137, 140, 256, 257, 258, 272, 273, 274, 288, 289, 304, 305, 320, 322, 336, 338, 352, 368, 384, 385, 386, 512, 513, 514, 516, 518, 520, 521, 524, 528, 529, 530, 640, 641, 642, 644, 646, 648, 649, 652, 1024, 1025, 1026, 1028, 1030, 1032, 1033, 1036, 1040, 1041, 1042, 1056, 1057, 1064, 1065, 1072, 1073, 1088, 1090, 1092, 1094, 1104, 1106, 1120, 1136, 1536, 1537, 1538, 1540, 1542, 1544, 1545, 1548, 1552, 1553, 1554, 2048, 2049, 2050, 2052, 2054, 2056, 2057, 2060, 2080, 2081, 2088, 2089, 2112, 2114, 2116, 2118, 2144, 2176, 2177, 2178, 2180, 2182, 2184, 2185, 2188, 2304, 2305, 2306, 2336, 2337, 2368, 2370, 2400, 2432, 2433, 2434]
private def cols11 : List Nat := [2886998562391762077243653100263574048166466, 5945845517269179670375611086711325363274772, 3240682529180097821159242382707846021272, 4764487961216734538339626492300676325600, 142031572932296055204368445703936, 827577973251371372420417940960308050917376, 1219592606078657037926269045591570328190976, 9761999274579950081185676240899658162896896, 11144928081394576555352445147108863499042816, 162180048669060277791819661574144, 162259276826852180150143187681280, 11150372599103052293938645772932602742702080]
private def F11 : List Nat := [305, 338, 368, 646, 649, 652, 1065, 1073, 1094, 1106, 1136, 1542, 1545, 1548, 1553, 1554, 2089, 2118, 2182, 2185, 2188, 2337, 2370, 2400, 2433, 2434]
private def H11 : List Nat := []
private def K11 : List Nat := []

set_option maxRecDepth 12000 in
set_option maxHeartbeats 35000000 in
private theorem pass11 : test 11 a11 rs11 cols11 F11 H11 K11 = true := by decide +kernel

theorem ext11 (R : Fin 4 → Finset (Fin 12)) (ok : admissible (A 11) R 5) :
    ∃ t, Nonempty (Ramsey17.representatives t ≃g build (A 11) R) :=
  certified 11 a11 rs11 cols11 F11 H11 K11 rfl pass11 R ok


theorem extensions (i : Fin 12) (R : Fin 4 → Finset (Fin 12)) (ok : admissible (A i) R 5) :
    ∃ t, Nonempty (Ramsey17.representatives t ≃g build (A i) R) := by
  fin_cases i
  · exact ext0 R ok
  · exact ext1 R ok
  · exact ext2 R ok
  · exact ext3 R ok
  · exact ext4 R ok
  · exact ext5 R ok
  · exact ext6 R ok
  · exact ext7 R ok
  · exact ext8 R ok
  · exact ext9 R ok
  · exact ext10 R ok
  · exact ext11 R ok


end RamseyDirect

namespace RamseyDirect12
open RamseyGrow RamseyMask SimpleGraph

theorem cover7 : Covers 3 A7 := by
  intro G tri small
  obtain ⟨⟨a, ha⟩, iso⟩ := RamseyTiny.base7 G tri small
  change Nonempty (graph 7 a ≃g G) at iso
  simp only [RamseyTiny.v7, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, iso⟩
  · exact ⟨1, iso⟩
  · exact ⟨2, iso⟩
  · exact ⟨3, iso⟩
  · exact ⟨4, iso⟩
  · exact ⟨5, iso⟩
  · exact ⟨6, iso⟩
  · exact ⟨7, iso⟩
  · exact ⟨8, iso⟩

theorem cover8 : Covers 3 (fun i : Fin 3 => graph 8 (v8[i.val]?.getD [])) := by
  intro G tri small
  obtain ⟨⟨a, ha⟩, iso⟩ := RamseyTiny.base8 G tri small
  change Nonempty (graph 8 a ≃g G) at iso
  simp only [RamseyTiny.v8, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact ⟨0, iso⟩
  · exact ⟨1, iso⟩
  · exact ⟨2, iso⟩

theorem cover12 : Covers 4 RamseyDirect.A :=
  direct (h8 cover8) A7 RamseyDirect.A cover7 extensions

theorem cover17 : Covers 5 Ramsey17.representatives :=
  RamseyDirect.direct RamseyDirect.A Ramsey17.representatives cover12 RamseyDirect.extensions

end RamseyDirect12

namespace RamseyOuter
open RamseyFour

-- Retain the common successors of all selected rows. Only the full
-- five-row tuple is passed to the certificate checker.
def findFive (size : Nat) (next : Nat → Nat)
    (leaf : Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  (List.range size).all fun i =>
    each (fun j =>
      let pair := next i &&& next j
      each (fun k =>
        let triple := pair &&& next k
        each (fun l =>
          each (leaf i j k l) size (triple &&& next l)) size triple) size pair)
      size (next i)

theorem findFive_sound {size : Nat} {next : Nat → Nat}
    {leaf : Nat → Nat → Nat → Nat → Nat → Bool} (ok : findFive size next leaf = true)
    {i j k l m : Nat} (hi : i < size)
    (ij : (next i).testBit j = true) (ik : (next i).testBit k = true)
    (il : (next i).testBit l = true) (im : (next i).testBit m = true)
    (jk : (next j).testBit k = true) (jl : (next j).testBit l = true)
    (jm : (next j).testBit m = true) (kl : (next k).testBit l = true)
    (km : (next k).testBit m = true) (lm : (next l).testBit m = true) :
    leaf i j k l m = true := by
  have first := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
  have second := each_sound first ij
  have hk : (next i &&& next j).testBit k = true := by simp [ik, jk]
  have third := each_sound second hk
  have hl : (next i &&& next j &&& next k).testBit l = true := by simp [il, jl, kl]
  have fourth := each_sound third hl
  have hm : (next i &&& next j &&& next k &&& next l).testBit m = true := by
    simp [im, jm, km, lm]
  exact each_sound fourth hm

end RamseyOuter

namespace RamseyFive23
open SimpleGraph RamseyRoot RamseyMask RamseyFour RamseyOuter

-- The five neighbours of the root are independent. Two of their rows
-- cannot miss the same independent five-set in the 17-vertex core.
def test (a rs cols F : List ℕ) : Bool :=
  graphOK 17 a && (checkCover 17 a rs cols &&
    (F.all (independentOK 17 a 5) &&
      findFive rs.length (links rs.length (F.map (avoid 17 rs.length cols)))
        (fun _ _ _ _ _ => false)))

-- Enlarge each row independently. Sorting the chosen indices permits ties,
-- and an obstruction for the enlarged rows is still one for the originals.
theorem certified {a rs cols F : List ℕ} (ok : test a rs cols F = true)
    (R : Fin 5 → Finset (Fin 17)) (valid : admissible (graph 17 a) R 6) : False := by
  simp only [test, Bool.and_eq_true] at ok
  obtain ⟨gr, co, sf, check⟩ := ok
  have cover (i : Fin 5) : ∃ u : Fin rs.length, R i ⊆ setOfMask 17 (rs.get u) := by
    obtain ⟨r, hr, sub⟩ := cover_of_check _ a rs cols (adj_iff gr) co (R i) (valid.1 i)
    obtain ⟨u, rfl⟩ := List.mem_iff_get.mp hr
    exact ⟨u, sub⟩
  choose g hg using cover
  let π := Tuple.sort g
  let f := g ∘ π
  have mono : Monotone f := Tuple.monotone_sort g
  let L := F.map (avoid 17 rs.length cols)
  have pair (i j : Fin 5) (lt : i < j) :
      (links rs.length L (f i).val).testBit (f j).val = true := by
    rw [links_eq (f i).isLt]
    apply allowed (f j).isLt (mono lt.le)
    intro m hm both
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hm
    have ind := independent (List.all_eq_true.mp sf z hz)
    exact no_pair_miss valid (π.injective.ne lt.ne) ind
      ⟨Finset.disjoint_of_subset_right (hg (π i)) (avoid_sound co z (f i) both.1),
       Finset.disjoint_of_subset_right (hg (π j)) (avoid_sound co z (f j) both.2)⟩
  exact Bool.false_ne_true (findFive_sound check (f 0).isLt
    (pair 0 1 (by decide)) (pair 0 2 (by decide)) (pair 0 3 (by decide))
    (pair 0 4 (by decide)) (pair 1 2 (by decide)) (pair 1 3 (by decide))
    (pair 1 4 (by decide)) (pair 2 3 (by decide)) (pair 2 4 (by decide))
    (pair 3 4 (by decide)))

end RamseyFive23

namespace RamseyFive23
open RamseyRoot

private def rows0 : List ℕ := [31, 47, 87, 103, 173, 229, 339, 355, 481, 542, 598, 1051, 1299, 1562, 2077, 2189, 2588, 3097, 3608, 4139, 4265, 4387, 4513, 5131, 5379, 6281, 7177, 8277, 8389, 8529, 8641, 8788, 9489, 10261, 10373, 10772, 11281, 11792, 16430, 16556, 16910, 17930, 18572, 18956, 19976, 20522, 20648, 21514, 22664, 23560, 33106, 33122, 33362, 34066, 34322, 37154, 38146, 41296, 41552, 42256, 42512, 50690, 53282, 54274, 65764, 66016, 70048, 73924, 74176, 74308, 75908, 76292, 82084, 84100, 84484, 86176, 88192, 98656, 102688, 106816, 107072, 115200, 118816]
private def cols0 : List ℕ := [100931394047, 16284069847965908687, 37354656764442806699583, 1125625140079123, 2194379174658408005, 5331685536441338431013306, 1965593255000989008659948, 129256336081292912263472, 1058216761579658478096832, 3648622173369908502799872, 13358400183978047488, 107433838360762073464832, 5251359260162502323339264, 1817965683680319612387328, 7399964420683423574654976, 9520309275083378553520128, 9671388110172959688097792]
private def five0 : List ℕ := [31, 47, 87, 103, 173, 229, 339, 355, 481, 542, 598, 1051, 1299, 1562, 2077, 2189, 2588, 3097, 3608, 4139, 4265, 4387, 4513, 5131, 5379, 6281, 7177, 8277, 8389, 8529, 8641, 8788, 9489, 10261, 10373, 10772, 11281, 11792, 16430, 16556, 16910, 17930, 18572, 18956, 19976, 20522, 20648, 21514, 22664, 23560, 33106, 33122, 33362, 34066, 34322, 37154, 38146, 41296, 41552, 42256, 42512, 50690, 53282, 54274, 65764, 66016, 70048, 73924, 74176, 74308, 75908, 76292, 82084, 84100, 84484, 86176, 88192, 98656, 102688, 106816, 107072, 118816]
set_option maxRecDepth 14000 in
set_option maxHeartbeats 35000000 in
private theorem pass0 : test Ramsey17.a0 rows0 cols0 five0 = true := by
  decide +kernel

private def rows1 : List ℕ := [47, 55, 79, 87, 181, 213, 299, 331, 590, 598, 842, 1070, 1078, 1204, 1550, 1558, 2099, 2225, 2339, 3122, 3248, 4141, 4261, 4393, 5164, 5284, 6305, 6433, 7328, 8275, 8401, 8515, 8786, 9026, 10259, 10385, 10499, 16461, 16581, 16713, 16972, 17224, 20493, 20613, 20745, 24769, 24897, 25408, 33066, 33546, 33834, 34314, 35106, 35874, 37160, 37928, 39200, 39968, 41730, 43266, 49928, 53512, 58112, 65748, 66132, 66708, 67092, 68752, 70788, 72832, 73936, 74320, 75920, 82116, 82500, 86148, 90304, 90688, 99840, 105472, 108544, 118784, 123392]
private def cols1 : List ℕ := [137425748164863, 882424153457418191, 66546629260613232163647, 3517055809989135813, 8550065878221824176698, 285134151944714323, 258577235303791494956972, 129763621230800991821872, 9030793204605387968, 5310399399503982451803904, 907838255372426263721984, 1818849771812215819534336, 3060981500704841873227776, 6279572307219485112139776, 7546349710357562837172224, 9369184325103937982038016, 9671397333544996542873600]
private def five1 : List ℕ := [47, 55, 79, 87, 181, 213, 299, 331, 590, 598, 842, 1070, 1078, 1204, 1550, 1558, 2099, 2225, 2339, 3122, 3248, 4141, 4261, 4393, 5164, 5284, 6305, 6433, 7328, 8275, 8401, 8515, 8786, 9026, 10259, 10385, 10499, 16461, 16581, 16713, 16972, 17224, 20493, 20613, 20745, 24769, 24897, 25408, 33066, 33546, 33834, 34314, 35106, 35874, 37160, 37928, 39200, 39968, 41730, 43266, 49928, 53512, 58112, 65748, 66132, 66708, 67092, 68752, 70788, 72832, 73936, 74320, 75920, 82116, 82500, 86148, 90304, 90688, 105472, 123392]
set_option maxRecDepth 14000 in
set_option maxHeartbeats 35000000 in
private theorem pass1 : test Ramsey17.a1 rows1 cols1 five1 = true := by
  decide +kernel

private def rows2 : List ℕ := [103, 107, 229, 233, 358, 362, 484, 488, 838, 842, 916, 920, 964, 968, 1189, 1193, 1428, 1432, 1444, 1448, 2123, 2249, 2634, 2712, 2760, 4135, 4390, 5157, 5396, 5412, 8263, 8774, 10307, 10818, 12295, 16427, 17449, 18443, 20515, 21537, 26627, 28675, 32965, 33428, 33476, 33925, 33940, 35009, 35472, 35520, 37893, 37908, 41029, 41492, 41540, 43073, 43536, 43584, 45061, 45076, 54273, 54288, 59393, 59408, 61441, 61456, 65834, 66314, 66328, 66840, 66856, 68106, 68120, 69922, 70928, 70944, 76290, 76304, 81962, 82968, 82984, 83978, 83992, 86050, 87056, 87072, 92162, 92176, 94210, 94224]
private def cols2 : List ℕ := [24541424975761948687, 399335337068597036501173043, 899730386450732373, 9378546048003061107567274, 798671165941885463813098496, 49916668102530090643800319, 203387677036262399, 1121501888642252, 68400527025315890806768, 234200106825020321316608, 59900270818398042080657408, 239601083512844670731288576, 996221048160283219992772608, 1160795530744933263899361280, 1237637880464535771523579904, 73786971896791695360, 1237939965498403980060917760]
private def five2 : List ℕ := [103, 107, 229, 233, 358, 362, 484, 488, 838, 842, 916, 920, 964, 968, 1189, 1193, 1428, 1432, 1444, 1448, 2123, 2249, 2634, 2712, 2760, 4135, 4390, 5157, 5396, 5412, 8263, 8774, 10307, 10818, 12295, 16427, 17449, 18443, 20515, 21537, 26627, 28675, 32965, 33428, 33476, 33925, 33940, 35009, 35472, 35520, 37893, 37908, 41029, 41492, 41540, 43073, 43536, 43584, 45061, 45076, 54273, 54288, 59393, 59408, 61441, 61456, 65834, 66314, 66328, 66840, 66856, 68106, 68120, 69922, 70928, 70944, 76290, 76304, 81962, 82968, 82984, 83978, 83992, 86050, 87056, 87072, 92162, 92176, 94210, 94224]
set_option maxRecDepth 14000 in
set_option maxHeartbeats 35000000 in
private theorem pass2 : test Ramsey17.a2 rows2 cols2 five2 = true := by
  decide +kernel

private def rows3 : List ℕ := [458, 460, 690, 692, 1178, 1180, 1418, 1420, 1682, 1684, 1922, 1924, 2077, 2125, 2380, 3100, 3340, 4123, 4147, 4658, 5146, 5650, 6169, 7192, 8267, 8522, 9482, 10313, 10568, 11528, 12299, 13322, 14345, 15368, 16437, 16948, 17940, 18453, 19476, 20529, 21040, 22032, 22545, 23568, 30721, 31744, 32867, 32994, 33218, 33442, 33666, 36899, 37410, 41027, 41282, 45059, 53281, 53792, 61441, 65637, 65764, 65988, 66212, 66436, 67653, 67908, 75841, 76096, 81957, 82468, 83973, 92161, 98401, 98528, 98752, 98976, 99200, 106561, 106816, 114721, 115232, 122881]
private def cols3 : List ℕ := [3182082783588558819438592, 71987228636480853, 2139245852330580638378, 17176981747, 17575022859068, 1866226769221261804175372, 486684511636124650725379, 141688290419720784449535, 396874800638607661026499, 1322866896382953827864332, 46534438785008, 3818476089654728847360, 547257189836652544, 2873781717088628283277312, 4235668091702402233663488, 4830981488366030612856832, 4835702701997764395401216]
private def five3 : List ℕ := [458, 460, 690, 692, 1178, 1180, 1418, 1420, 1682, 1684, 1922, 1924, 2077, 2125, 2380, 3100, 3340, 4123, 4147, 4658, 5146, 5650, 6169, 7192, 8267, 8522, 9482, 10313, 10568, 11528, 12299, 13322, 14345, 15368, 16437, 16948, 17940, 18453, 19476, 20529, 21040, 22032, 22545, 23568, 30721, 31744, 32867, 32994, 33218, 33442, 33666, 36899, 37410, 41027, 41282, 45059, 53281, 53792, 61441, 65637, 65764, 65988, 66212, 66436, 67653, 67908, 75841, 76096, 81957, 82468, 83973, 92161, 98401, 98528, 98752, 98976, 99200, 106561, 106816, 114721, 115232, 122881]
set_option maxRecDepth 14000 in
set_option maxHeartbeats 35000000 in
private theorem pass3 : test Ramsey17.a3 rows3 cols3 five3 = true := by
  decide +kernel

private def rows4 : List ℕ := [109, 403, 557, 565, 661, 913, 1099, 1101, 1291, 1411, 1549, 1669, 1801, 1921, 2101, 2149, 2195, 2197, 3139, 3141, 3203, 3205, 4171, 4201, 4363, 4371, 4649, 4657, 4873, 4881, 6163, 6193, 6211, 6241, 8748, 8756, 8852, 9104, 12840, 12848, 13064, 13072, 17482, 17484, 17674, 17794, 17932, 18052, 18184, 18304, 25100, 25220, 25352, 25472, 34868, 34916, 34962, 34964, 35906, 35908, 35970, 35972, 41012, 41108, 50242, 50244, 50306, 50308, 57476, 69706, 69736, 69898, 69906, 71698, 71728, 71746, 71776, 77864, 77872, 78088, 78096, 81994, 82186, 90376, 100370, 100400, 100418, 100448, 106544, 114754, 122880]
private def cols4 : List ℕ := [17179869183, 722992631386898629473403714, 496534463839159897245, 17684672188549984134632901, 369057677071993872224305210, 503462120729049434010206221, 853616792571913498585235649, 529419141473700620850, 16327582128933235526218530, 17948411638594620, 281025738249783230400, 290283872295668727314104320, 2417261343423039988039680, 1559363500575275920828399616, 1873835592269751506253643776, 2456537855734722443199119360, 2475879488274950191092596736]
private def five4 : List ℕ := [109, 403, 557, 565, 661, 913, 1099, 1101, 1291, 1411, 1549, 1669, 1801, 1921, 2101, 2149, 2195, 2197, 3139, 3141, 3203, 3205, 4171, 4201, 4363, 4371, 4649, 4657, 4873, 4881, 6163, 6193, 6211, 6241, 8748, 8756, 8852, 9104, 12840, 12848, 13064, 13072, 17482, 17484, 17674, 17794, 17932, 18052, 18184, 18304, 25100, 25220, 25352, 25472, 34868, 34916, 34962, 34964, 35906, 35908, 35970, 35972, 41012, 41108, 50242, 50244, 50306, 50308, 57476, 69706, 69736, 69898, 69906, 71698, 71728, 71746, 71776, 77864, 77872, 78088, 78096, 81994, 82186, 90376, 100370, 100400, 100418, 100448, 106544, 114754]
set_option maxRecDepth 14000 in
set_option maxHeartbeats 35000000 in
private theorem pass4 : test Ramsey17.a4 rows4 cols4 five4 = true := by
  decide +kernel

private def rows5 : List ℕ := [30, 124, 398, 596, 1076, 1558, 2186, 2753, 4362, 5409, 6170, 8300, 8396, 8492, 8588, 10433, 10440, 12577, 12584, 16504, 18520, 19009, 19024, 20536, 21537, 21552, 22552, 24673, 24680, 26689, 26696, 28705, 28712, 30721, 30728, 33158, 33414, 33473, 33476, 34054, 34081, 34084, 34310, 41057, 41060, 41153, 41156, 41249, 41252, 41345, 41348, 67090, 68114, 68225, 68226, 70674, 70913, 70914, 71698, 83457, 83472, 84481, 84496, 87041, 87056, 88065, 88080, 98689, 98690, 98945, 98946, 99585, 99586, 99841, 99842]
private def cols5 : List ℕ := [12592866947777863778944, 25088065089455068808549, 1502860596508735, 22894443847, 98329342464308544571, 451906183768594, 132355733428362, 2213638105361283141828, 7526489869800587027204, 30113767021454834008232, 35447402581515147674160, 117917749070896661696, 138891012540444575488, 2243037946705920, 146997491871732203520, 37631360162132939243520, 37778929611157348024320]
private def five5 : List ℕ := [124, 398, 1558, 2753, 5409, 6170, 8300, 8396, 8492, 8588, 10433, 10440, 12577, 12584, 16504, 18520, 19009, 19024, 20536, 21537, 21552, 22552, 24673, 24680, 26689, 26696, 28705, 28712, 30721, 30728, 33158, 33414, 33473, 33476, 34054, 34081, 34084, 34310, 41057, 41060, 41153, 41156, 41249, 41252, 41345, 41348, 67090, 68114, 68225, 68226, 70674, 70913, 70914, 71698, 83457, 83472, 84481, 84496, 87041, 87056, 88065, 88080, 98689, 98690, 98945, 98946, 99585, 99586, 99841, 99842]
set_option maxRecDepth 14000 in
set_option maxHeartbeats 35000000 in
private theorem pass5 : test Ramsey17.a5 rows5 cols5 five5 = true := by
  decide +kernel

private def rows6 : List ℕ := [30, 124, 244, 662, 692, 3098, 4366, 6410, 7178, 8300, 8524, 10561, 10568, 12556, 14593, 14600, 15361, 15368, 16504, 16609, 16624, 17057, 17072, 17464, 17953, 17968, 18520, 19480, 24673, 24680, 25633, 25640, 26689, 26696, 27649, 27656, 32993, 32996, 33158, 33217, 33220, 33414, 33441, 33444, 37126, 37382, 41057, 41060, 41281, 41284, 45313, 45316, 66194, 67090, 68626, 71169, 71170, 71937, 71938, 72705, 72706, 82561, 82576, 83457, 83472, 84993, 85008, 98689, 98690, 98945, 98946, 102657, 102658, 102913, 102914]
private def cols6 : List ℕ := [12592966760836366944256, 25089116730167637574121, 3020770758370911, 45844183011, 96876931584615514175, 224510623875606, 1057400347696646, 2220531338995889078300, 7526708169278706744512, 30139795621199724150808, 140215070853506990368, 112860206726530718112, 35420021866210812748224, 4433299334495744, 145268109649181933568, 37631362413898393190400, 37778927359357534339072]
private def five6 : List ℕ := [124, 244, 662, 692, 3098, 4366, 6410, 7178, 8300, 8524, 10561, 10568, 12556, 14593, 14600, 15361, 15368, 16504, 16609, 16624, 17057, 17072, 17464, 17953, 17968, 18520, 19480, 24673, 24680, 25633, 25640, 26689, 26696, 27649, 27656, 32993, 32996, 33158, 33217, 33220, 33414, 33441, 33444, 37126, 37382, 41057, 41060, 41281, 41284, 45313, 45316, 66194, 67090, 68626, 71169, 71170, 71937, 71938, 72705, 72706, 82561, 82576, 83457, 83472, 84993, 85008, 98689, 98690, 98945, 98946, 102657, 102658, 102913, 102914]
set_option maxRecDepth 14000 in
set_option maxHeartbeats 35000000 in
private theorem pass6 : test Ramsey17.a6 rows6 cols6 five6 = true := by
  decide +kernel

theorem impossible (i : Fin 7) (R : Fin 5 → Finset (Fin 17))
    (valid : admissible (Ramsey17.representatives i) R 6) : False := by
  fin_cases i
  · exact certified pass0 R valid
  · exact certified pass1 R valid
  · exact certified pass2 R valid
  · exact certified pass3 R valid
  · exact certified pass4 R valid
  · exact certified pass5 R valid
  · exact certified pass6 R valid

end RamseyFive23

namespace RamseyFive23
open SimpleGraph RamseyRoot

-- Removing v and its five neighbours leaves a (3,6)-graph on 17 vertices.
-- Only the degree of v matters here, even when v is not a minimum.
theorem reject (cover : RamseyGrow.Covers 5 Ramsey17.representatives)
    (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (small : Gᶜ.CliqueFree 7)
    (v : Fin 23) (degree : G.degree v = 5) : False := by
  obtain ⟨i, R, valid, _⟩ := reconstruct (k := 6) Ramsey17.representatives cover
    G v (Fintype.card_fin _) degree tri small
  exact impossible i R valid

theorem not_five (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (small : Gᶜ.CliqueFree 7) (v : Fin 23)
    (degree : G.degree v = 5) (least : ∀ w, 5 ≤ G.degree w) : False :=
  reject RamseyDirect12.cover17 G tri small v (Nat.le_antisymm degree.le (least v))

end RamseyFive23

/- Thirty length-two paths leave a vertex for sixteen non-neighbours.
A non-neighbour reached just once yields two independent five-sets.
Their cross edges, constrained by the common-neighbour bound, are
incompatible with independence number six. -/
namespace RamseyPair23
open SimpleGraph Finset
open scoped Classical

variable {G : SimpleGraph (Fin 23)} [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
private theorem mixed (small : Gᶜ.CliqueFree 7) {X Y : Finset (Fin 23)}
    (l : Gᶜ.IsClique X) (r : Gᶜ.IsClique Y)
    (cross : ∀ i ∈ X, ∀ j ∈ Y, Gᶜ.Adj i j) : X.card + Y.card ≤ 6 := by
  have dis : Disjoint X Y := disjoint_left.mpr fun i hi hj => (cross i hi i hj).ne rfl
  have ind : Gᶜ.IsClique (X ∪ Y : Finset (Fin 23)) := by
    intro i hi j hj ne
    rcases mem_union.mp hi with hi | hi <;> rcases mem_union.mp hj with hj | hj
    · exact l hi hj ne
    · exact cross i hi j hj
    · exact (cross j hj i hi).symm
    · exact r hi hj ne
  rw [← card_union_of_disjoint dis]
  exact Nat.le_of_lt_succ (lt_of_not_ge fun ge => small.mono ge _ ⟨ind, rfl⟩)

private theorem nb (tri : G.CliqueFree 3) (v : Fin 23) :
    Gᶜ.IsClique (G.neighborFinset v) := by
  rw [G.coe_neighborFinset, G.isClique_compl]
  exact G.isIndepSet_neighborSet_of_triangleFree tri v

-- The sixteen non-neighbours of x receive just thirty edges from N(x).
-- Every one receives an edge, since adjoining it to N(x) would give seven.
private theorem single (tri : G.CliqueFree 3) (small : Gᶜ.CliqueFree 7)
    (reg : G.IsRegularOfDegree 6) (x : Fin 23) :
    ∃ u a, G.Adj x u ∧ G.Adj u a ∧ a ≠ x ∧
      ∀ p ∈ (G.neighborFinset x).erase u, ¬ G.Adj a p := by
  let P := G.neighborFinset x
  let Q := Gᶜ.neighborFinset x
  have hp : P.card = 6 := reg x
  have hq : Q.card = 16 := by
    change Gᶜ.degree x = 16
    rw [G.degree_compl,Fintype.card_fin,reg x]
  have few : ∃ a ∈ Q, (P.filter (G.Adj a)).card ≤ 1 := by
    by_contra! many
    have lt : (∑ _a ∈ Q, 2) ≤ ∑ a ∈ Q, (P.filter (G.Adj a)).card :=
      sum_le_sum fun a ha => many a ha
    have eq : (∑ a ∈ Q, (P.filter (G.Adj a)).card) =
        ∑ u ∈ P, (Q.filter fun a => G.Adj a u).card := by
      simp only [card_filter]
      rw [sum_comm]
    have le : (∑ u ∈ P, (Q.filter fun a => G.Adj a u).card) ≤ ∑ _u ∈ P, 5 := by
      apply sum_le_sum
      intro u hu
      have ux := ((G.mem_neighborFinset x u).mp hu).symm
      have sub : (Q.filter fun a => G.Adj a u) ⊆ (G.neighborFinset u).erase x := by
        intro a ha
        obtain ⟨qa,au⟩ := mem_filter.mp ha
        exact mem_erase.mpr ⟨((Gᶜ.mem_neighborFinset x a).mp qa).ne.symm,
          (G.mem_neighborFinset u a).mpr au.symm⟩
      apply (card_le_card sub).trans
      rw [card_erase_of_mem ((G.mem_neighborFinset u x).mpr ux),
        card_neighborFinset_eq_degree,reg u]
    have bad := lt.trans (eq.le.trans le)
    simp [hp,hq] at bad
  obtain ⟨a,ha,one⟩ := few
  have non : (P.filter (G.Adj a)).Nonempty := by
    by_contra empty
    have dis : a ∉ P := fun h => ((Gᶜ.mem_neighborFinset x a).mp ha).2
      ((G.mem_neighborFinset x a).mp h)
    have ind : Gᶜ.IsClique (insert a P : Finset (Fin 23)) := by
      rw [coe_insert]
      exact (nb tri x).insert fun b hb ne =>
        ⟨ne,fun edge => empty ⟨b,mem_filter.mpr ⟨hb,edge⟩⟩⟩
    exact small _ ⟨ind,by rw [card_insert_of_notMem dis,hp]⟩
  obtain ⟨u,hu⟩ := non
  obtain ⟨up,au⟩ := mem_filter.mp hu
  refine ⟨u,a,(G.mem_neighborFinset x u).mp up,au.symm,
    ((Gᶜ.mem_neighborFinset x a).mp ha).ne.symm,?_⟩
  intro p h ap
  obtain ⟨ne,hp'⟩ := mem_erase.mp h
  exact ne (card_le_one.mp one p (mem_filter.mpr ⟨hp',ap⟩) u hu)

-- Across the two open neighbourhoods of the edge xu (endpoints removed),
-- the common-neighbour cap leaves only a matching. The unmatched vertex a
-- lets us extend a choice of one endpoint of each matched edge to seven.
theorem not_two (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (small : Gᶜ.CliqueFree 7) (reg : G.IsRegularOfDegree 6)
    (cap : ∀ u v, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 2) :
    False := by
  let x : Fin 23 := 0
  obtain ⟨u,a,xu,ua,ax,free⟩ := single tri small reg x
  let P := (G.neighborFinset x).erase u
  let B := (G.neighborFinset u).erase x
  have hp : P.card = 5 := by
    unfold P
    rw [card_erase_of_mem ((G.mem_neighborFinset x u).mpr xu),
      card_neighborFinset_eq_degree,reg x]
  have hb : B.card = 5 := by
    unfold B
    rw [card_erase_of_mem ((G.mem_neighborFinset u x).mpr xu.symm),
      card_neighborFinset_eq_degree,reg u]
  have ha : a ∈ B := mem_erase.mpr ⟨ax,(G.mem_neighborFinset u a).mpr ua⟩
  have part {b p} (bh : b ∈ B) (ph : p ∈ P) : b ≠ p := by
    rintro rfl
    exact tri _ (is3Clique_triple_iff.mpr ⟨xu,
      (G.mem_neighborFinset x b).mp (mem_erase.mp ph).2,
      (G.mem_neighborFinset u b).mp (mem_erase.mp bh).2⟩)
  let L (b : Fin 23) := P.filter (G.Adj b)
  have matching (b) (bh : b ∈ B) : (L b).card ≤ 1 := by
    obtain ⟨ne,ub⟩ := mem_erase.mp bh
    have both : u ∈ G.neighborFinset x ∩ G.neighborFinset b :=
      mem_inter.mpr ⟨(G.mem_neighborFinset x u).mpr xu,
        (G.mem_neighborFinset b u).mpr ((G.mem_neighborFinset u b).mp ub).symm⟩
    have sub : L b ⊆ (G.neighborFinset x ∩ G.neighborFinset b).erase u := by
      intro p ph
      obtain ⟨h,hit⟩ := mem_filter.mp ph
      obtain ⟨diff,xp⟩ := mem_erase.mp h
      exact mem_erase.mpr ⟨diff,mem_inter.mpr ⟨xp,(G.mem_neighborFinset b p).mpr hit⟩⟩
    apply (card_le_card sub).trans
    rw [card_erase_of_mem both]
    have := cap x b ne.symm
    omega
  let F := P.filter fun p => ∀ b ∈ B, ¬ G.Adj b p
  have few : F.card ≤ 1 := by
    have indB : Gᶜ.IsClique B := fun _ h _ k => nb tri u (mem_erase.mp h).2 (mem_erase.mp k).2
    have indF : Gᶜ.IsClique F := by
      intro i hi j hj ne
      exact nb tri x (mem_erase.mp (mem_filter.mp hi).1).2
        (mem_erase.mp (mem_filter.mp hj).1).2 ne
    have le := mixed small indB indF (fun b bh p ph =>
      ⟨part bh (mem_filter.mp ph).1,(mem_filter.mp ph).2 b bh⟩)
    omega
  -- At most 6+6+5+5 vertices are ruled out.
  let W := F.biUnion fun p => (G.neighborFinset p).erase x
  have hw : W.card ≤ 5 := by
    have lim (p) (ph : p ∈ F) : ((G.neighborFinset p).erase x).card ≤ 5 := by
      have xp := (G.mem_neighborFinset x p).mp (mem_erase.mp (mem_filter.mp ph).1).2
      rw [card_erase_of_mem ((G.mem_neighborFinset p x).mpr xp.symm),
        card_neighborFinset_eq_degree,reg p]
    exact (card_biUnion_le_card_mul F _ 5 lim).trans (by omega)
  let Z := (G.neighborFinset x ∪ G.neighborFinset u) ∪ ((G.neighborFinset a).erase u ∪ W)
  have hz : Z.card < (univ : Finset (Fin 23)).card := by
    have h1 := card_union_le (G.neighborFinset x) (G.neighborFinset u)
    have h2 := card_union_le ((G.neighborFinset a).erase u) W
    rw [card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,reg x,reg u] at h1
    rw [card_erase_of_mem ((G.mem_neighborFinset a u).mpr ua.symm),
      card_neighborFinset_eq_degree,reg a] at h2
    rw [card_univ,Fintype.card_fin]
    exact lt_of_le_of_lt (card_union_le _ _) (by omega)
  obtain ⟨d,_,out⟩ := exists_mem_notMem_of_card_lt_card hz
  simp only [Z,mem_union,not_or] at out
  obtain ⟨⟨dx,du⟩,da,dw⟩ := out
  have miss : ¬ G.Adj d a := by
    intro e
    exact da (mem_erase.mpr ⟨fun eq => dx (eq.symm ▸ (G.mem_neighborFinset x u).mpr xu),
      (G.mem_neighborFinset a d).mpr e.symm⟩)
  let T := P.filter (G.Adj d)
  let C := B.filter fun b => ∃ p ∈ T, G.Adj b p
  have sub : T ⊆ C.biUnion L := by
    intro p ph
    obtain ⟨pp,dp⟩ := mem_filter.mp ph
    have hit : ∃ b ∈ B, G.Adj b p := by
      by_contra! none
      exact dw (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨pp,none⟩,
        mem_erase.mpr ⟨fun eq => du (eq.symm ▸ (G.mem_neighborFinset u x).mpr xu.symm),
          (G.mem_neighborFinset p d).mpr dp.symm⟩⟩)
    obtain ⟨b,bh,bp⟩ := hit
    exact mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨bh,p,ph,bp⟩,mem_filter.mpr ⟨pp,bp⟩⟩
  have count : T.card ≤ C.card := by
    simpa using (card_le_card sub).trans (card_biUnion_le_card_mul C L 1
      (fun b h => matching b (mem_filter.mp h).1))
  have an : a ∉ C := by
    intro h
    obtain ⟨p,ph,ap⟩ := (mem_filter.mp h).2
    exact free p (mem_filter.mp ph).1 ap
  have inside : insert a C ⊆ G.neighborFinset u := by
    intro b h
    rcases mem_insert.mp h with rfl | h
    · exact (mem_erase.mp ha).2
    · exact (mem_erase.mp (mem_filter.mp h).1).2
  have left : Gᶜ.IsClique (insert d (insert a C) : Finset (Fin 23)) := by
    have base : Gᶜ.IsClique (insert a C : Finset (Fin 23)) := by
      intro i hi j hj ne
      exact nb tri u (inside hi) (inside hj) ne
    rw [coe_insert]
    apply base.insert
    intro b h ne
    refine ⟨ne,?_⟩
    rcases mem_insert.mp h with rfl | h
    · exact miss
    obtain ⟨p,ph,bp⟩ := (mem_filter.mp h).2
    exact fun db => tri _ (is3Clique_triple_iff.mpr ⟨db,(mem_filter.mp ph).2,bp⟩)
  have right : Gᶜ.IsClique (P \ T : Finset (Fin 23)) := by
    intro i hi j hj ne
    exact nb tri x (mem_erase.mp (mem_sdiff.mp hi).1).2
      (mem_erase.mp (mem_sdiff.mp hj).1).2 ne
  have bad := mixed small left right (by
    intro b h p ph
    obtain ⟨pp,pt⟩ := mem_sdiff.mp ph
    rcases mem_insert.mp h with rfl | h
    · exact ⟨fun eq => dx (eq.symm ▸ (mem_erase.mp pp).2),
        fun dp => pt (mem_filter.mpr ⟨pp,dp⟩)⟩
    rcases mem_insert.mp h with rfl | h
    · exact ⟨part ha pp,free p pp⟩
    obtain ⟨bh,q,qh,bq⟩ := mem_filter.mp h
    refine ⟨part bh pp,fun bp => pt ?_⟩
    have eq : p = q := card_le_one.mp (matching b bh)
      p (mem_filter.mpr ⟨pp,bp⟩) q (mem_filter.mpr ⟨(mem_filter.mp qh).1,bq⟩)
    exact eq.symm ▸ qh)
  rw [card_insert_of_notMem (fun h => du (inside h)),card_insert_of_notMem an,
    card_sdiff_of_subset (show T ⊆ P from filter_subset _ _)] at bad
  omega

end RamseyPair23

namespace RamseyHigh23
open SimpleGraph Finset
open scoped Classical

private theorem restrict_free (G : SimpleGraph (Fin 23)) (tri : G.CliqueFree 3)
    (S : Finset (Fin 23)) {k : ℕ} (small : Gᶜ.CliqueFreeOn S k) :
    (G.induce (S : Set (Fin 23))).CliqueFree 3 ∧
    (G.induce (S : Set (Fin 23)))ᶜ.CliqueFree k := by
  have eq : (G.induce (S : Set (Fin 23)))ᶜ = Gᶜ.induce (S : Set (Fin 23)) := by
    ext x y
    change (x ≠ y ∧ ¬ G.Adj x.val y.val) ↔ (x.val ≠ y.val ∧ ¬ G.Adj x.val y.val)
    exact ⟨fun h => ⟨fun e => h.1 (Subtype.ext e), h.2⟩,
      fun h => ⟨fun e => h.1 (congrArg Subtype.val e), h.2⟩⟩
  rw [eq, cliqueFree_induce_iff, cliqueFree_induce_iff]
  exact ⟨tri.cliqueFreeOn, small⟩

private theorem count_cross (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj]
    (S T : Finset (Fin 23)) :
    ∑ v ∈ S, (G.neighborFinset v ∩ T).card = ∑ w ∈ T, (G.neighborFinset w ∩ S).card := by
  have row (v : Fin 23) (A : Finset (Fin 23)) :
      (G.neighborFinset v ∩ A).card = ∑ w ∈ A, if G.Adj v w then 1 else 0 := by
    rw [sum_boole, Nat.cast_id]
    apply congrArg Finset.card
    ext w
    simp [and_comm]
  simp_rw [row]
  rw [sum_comm]
  exact sum_congr rfl fun w _ => sum_congr rfl fun v _ => by simp only [G.adj_comm v w]

theorem not_high (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (small : Gᶜ.CliqueFree 7) (reg : G.IsRegularOfDegree 6)
    (x y : Fin 23) (ne : x ≠ y)
    (many : 4 ≤ (G.neighborFinset x ∩ G.neighborFinset y).card) : False := by
  let N := fun v => G.neighborFinset v
  let P := N x ∩ N y
  let U := N x ∪ N y
  let D := (insert x (insert y U))ᶜ
  change 4 ≤ P.card at many
  have deg (v : Fin 23) : (N v).card = 6 :=
    (G.card_neighborFinset_eq_degree v).trans (reg v)
  have no_tri {v w z : Fin 23} (h : w ∈ N v) (g : z ∈ N w) : z ∉ N v := by
    intro f
    exact tri {v,w,z} (is3Clique_triple_iff.mpr
      ⟨(G.mem_neighborFinset _ _).mp h, (G.mem_neighborFinset _ _).mp f,
        (G.mem_neighborFinset _ _).mp g⟩)
  have nonadj : ¬ G.Adj x y := by
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < P.card by omega)
    obtain ⟨hx, hy⟩ := mem_inter.mp hz
    exact fun xy => no_tri ((G.mem_neighborFinset _ _).mpr xy) hy hx
  have inD (v : Fin 23) :
      v ∈ D ↔ v ≠ x ∧ v ≠ y ∧ ¬ G.Adj x v ∧ ¬ G.Adj y v := by
    simp [D, U, N]
  -- An independent five-set in D extends by both roots.
  have freeD : Gᶜ.CliqueFreeOn D 5 := by
    intro s hs h
    have hy : ∀ v ∈ s, Gᶜ.Adj y v := by
      intro v hv
      have f := (inD v).mp (hs hv)
      exact ⟨f.2.1.symm, f.2.2.2⟩
    have hx : ∀ v ∈ insert y s, Gᶜ.Adj x v := by
      intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact ⟨ne, nonadj⟩
      · have f := (inD v).mp (hs hv)
        exact ⟨f.1.symm, f.2.2.1⟩
    exact small _ ((h.insert hy).insert hx)
  obtain ⟨td, sd⟩ := restrict_free G tri D freeD
  have upper : D.card ≤ 13 := (Fintype.card_coe D).symm.trans_le (RamseyBound23.RamseySmall.r35_card _ td sd)
  have add : U.card + P.card = 12 := by
    unfold U P
    rw [card_union_add_card_inter, deg, deg]
  have sizes : D.card = 13 ∧ U.card = 8 ∧ P.card = 4 := by
    have h1 := card_insert_le x (insert y U)
    have h2 := card_insert_le y U
    have h3 : D.card = 23 - (insert x (insert y U)).card := by
      rw [show D = (insert x (insert y U))ᶜ from rfl, card_compl, Fintype.card_fin]
    omega
  obtain ⟨ds, us, ps⟩ := sizes
  -- Every vertex of D has at least four neighbours in D by R(3,4) ≤ 9.
  have inside (v : Fin 23) (hv : v ∈ D) : (N v ∩ U).card ≤ 2 := by
    let E := (D \ N v).erase v
    have freeE : Gᶜ.CliqueFreeOn E 4 := by
      intro s hs h
      have sub : ∀ w ∈ s, w ≠ v ∧ w ∈ D ∧ w ∉ N v :=
        fun w hw => (mem_erase.mp (hs hw)).imp_right mem_sdiff.mp
      have adj : ∀ w ∈ s, Gᶜ.Adj v w := fun w hw =>
        ⟨(sub w hw).1.symm, fun a => (sub w hw).2.2 ((G.mem_neighborFinset _ _).mpr a)⟩
      refine freeD ?_ (h.insert adj)
      intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · exact hv
      · exact (sub w hw).2.1
    obtain ⟨te, se⟩ := restrict_free G tri E freeE
    have b : E.card ≤ 8 := (Fintype.card_coe E).symm.trans_le (RamseyBound23.RamseySmall.r34_card _ te se)
    have er : E.card + 1 = (D \ N v).card :=
      card_erase_add_one (mem_sdiff.mpr ⟨hv, G.notMem_neighborFinset_self v⟩)
    have cnt := card_sdiff_add_card_inter D (N v)
    rw [inter_comm] at cnt
    have cut := card_sdiff_add_card_inter (N v) D
    rw [deg] at cut
    have sub : N v ∩ U ⊆ N v \ D := by
      intro w hw
      obtain ⟨a, c⟩ := mem_inter.mp hw
      exact mem_sdiff.mpr ⟨a, fun hd => mem_compl.mp hd (mem_insert_of_mem (mem_insert_of_mem c))⟩
    exact (card_le_card sub).trans (by omega)
  -- In U the four common neighbours lose only x,y. Each private neighbour
  -- can also meet the two private neighbours on the opposite side.
  have outside (v : Fin 23) (hv : v ∈ U) :
      3 + (if v ∈ P then 1 else 0) ≤ (N v ∩ D).card := by
    have cut := card_sdiff_add_card_inter (N v) D
    rw [deg] at cut
    have rest {w} (hw : w ∈ N v \ D) : w = x ∨ w = y ∨ w ∈ N x ∨ w ∈ N y := by
      have h := (mem_sdiff.mp hw).2
      simp only [D, U, mem_compl, mem_insert, mem_union, not_not] at h
      exact h
    by_cases common : v ∈ P
    · rw [if_pos common]
      obtain ⟨a, b⟩ := mem_inter.mp common
      have sub : N v \ D ⊆ ({x,y} : Finset (Fin 23)) := by
        intro w hw
        have vw := (mem_sdiff.mp hw).1
        rw [mem_insert, mem_singleton]
        exact (rest hw).imp_right (fun h =>
          h.resolve_right (not_or.mpr ⟨no_tri a vw, no_tri b vw⟩))
      have le := (card_le_card sub).trans (card_insert_le x {y})
      rw [card_singleton] at le
      omega
    · rw [if_neg common]
      have side (a b : Fin 23) (av : v ∈ N a) (bv : v ∉ N b)
          (inter : N b ∩ N a = P)
          (out : ∀ w ∈ N v \ D, w = a ∨ w = b ∨ w ∈ N a ∨ w ∈ N b) :
          3 ≤ (N v ∩ D).card := by
        have sub : N v \ D ⊆ insert a (N b \ N a) := by
          intro w hw
          have vw := (mem_sdiff.mp hw).1
          rw [mem_insert, mem_sdiff]
          rcases out w hw with eq | rfl | aw | bw
          · exact Or.inl eq
          · exact (bv ((G.mem_neighborFinset _ _).mpr
              ((G.mem_neighborFinset _ _).mp vw).symm)).elim
          · exact (no_tri av vw aw).elim
          · exact Or.inr ⟨bw, no_tri av vw⟩
        have le := (card_le_card sub).trans (card_insert_le a (N b \ N a))
        have card := card_sdiff_add_card_inter (N b) (N a)
        rw [inter, ps, deg] at card
        omega
      rcases mem_union.mp hv with a | b
      · exact side x y a (fun b => common (mem_inter.mpr ⟨a,b⟩))
          (inter_comm _ _) (fun _ h => rest h)
      · refine side y x b (fun a => common (mem_inter.mpr ⟨a,b⟩)) rfl ?_
        intro w hw
        rcases rest hw with h | h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inr (Or.inr (Or.inl h))
  have le := Finset.sum_le_sum inside
  have ge := Finset.sum_le_sum outside
  have filt : U.filter (fun v => v ∈ P) = P := by
    ext v
    exact ⟨fun h => (mem_filter.mp h).2,
      fun h => mem_filter.mpr ⟨mem_union.mpr (Or.inl (mem_inter.mp h).1),h⟩⟩
  rw [sum_const, ds, smul_eq_mul] at le
  rw [sum_add_distrib, sum_const, us, smul_eq_mul, sum_boole, Nat.cast_id, filt, ps] at ge
  rw [show (∑ v ∈ D, (N v ∩ U).card) = ∑ v ∈ U, (N v ∩ D).card from count_cross G D U] at le
  omega

end RamseyHigh23

/- A pair with three common neighbours yields a non-neighbour subgraph
on sixteen vertices with 33 edges, minimum degree three and no independent
six-set. The first certificate bounds the number of isomorphism types
by 31. The second gives 31 distinct types for which no extension exists.
An injection between finite sets of the same cardinality is onto. -/
namespace RamseyPool
open RamseyMask Finset SimpleGraph

-- Branch on the highest remaining vertex, omitting the inclusion branch
-- only when a larger vertex already selected is adjacent to it.
def grow (a : List ℕ) : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, p, _, w => [(w,p)]
  | k+1, p, b, w =>
    let skip := grow a k p b w
    if b.testBit k then skip else
      skip ++ grow a k (p ||| (1 <<< k)) (b ||| a[k]?.getD 0) (w+1)

def pool (n : ℕ) (a : List ℕ) (lo hi : ℕ) : List (ℕ × ℕ) :=
  (grow a n 0 0 0).filter fun t => decide (lo ≤ t.1 ∧ t.1 ≤ hi)

variable {n : ℕ} {a : List ℕ}

private theorem complete_aux (ok : graphOK n a = true) (S : Finset (Fin n))
    (ind : (graph n a)ᶜ.IsClique S) (k p b w : ℕ) (le : k ≤ n)
    (mark : ∀ y : Fin n, y ∈ maskSet n p ↔ y ∈ S ∧ k ≤ y.val)
    (free : ∀ y ∈ S, b.testBit y.val = false) (wt : (maskSet n p).card = w) :
    ∃ m, (S.card,m) ∈ grow a k p b w ∧ S = maskSet n m := by
  induction k generalizing p b w with
  | zero =>
    have eq : maskSet n p = S := by ext y; simp [mark y]
    refine ⟨p,?_,eq.symm⟩
    rw [eq] at wt
    simp [grow,wt]
  | succ k ih =>
    let x : Fin n := ⟨k,le⟩
    have smaller : k ≤ n := by omega
    rw [grow]
    by_cases hx : x ∈ S
    · have bit : b.testBit k = false := free x hx
      rw [bit, if_neg Bool.false_ne_true]
      let q := p ||| (1 <<< k)
      have add : maskSet n q = insert x (maskSet n p) := by
        ext y
        simp only [q, mem_maskSet, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
          Bool.or_eq_true, decide_eq_true_eq, mem_insert]
        have hy : k = y.val ↔ y = x := by
          change x.val = y.val ↔ y = x
          rw [Fin.val_inj, eq_comm]
        rw [hy, or_comm]
      have fresh : x ∉ maskSet n p := by
        rw [mark x]
        exact fun h => (Nat.lt_irrefl k) h.2
      have mark' (y : Fin n) : y ∈ maskSet n q ↔ y ∈ S ∧ k ≤ y.val := by
        rw [add, mem_insert, mark y]
        constructor
        · rintro (rfl | ⟨hy,h⟩)
          · exact ⟨hx,le_rfl⟩
          · exact ⟨hy,by omega⟩
        · rintro ⟨hy,h⟩
          rcases h.eq_or_lt with eq | lt
          · exact .inl (Fin.ext eq.symm)
          · exact .inr ⟨hy,lt⟩
      have free' (y : Fin n) (hy : y ∈ S) :
          (b ||| a[k]?.getD 0).testBit y.val = false := by
        have no : ¬ (graph n a).Adj x y := by
          by_cases e : x = y
          · exact e ▸ (graph n a).loopless.irrefl x
          · exact (ind hx hy e).2
        have bit' : (a[k]?.getD 0).testBit y.val = false :=
          Bool.eq_false_iff.mpr (mt (adj_iff ok x y).mpr no)
        simp [Nat.testBit_or,free y hy,bit']
      obtain ⟨m,hm,eq⟩ := ih q _ (w+1) smaller mark' free'
        (by rw [add, card_insert_of_notMem fresh, wt])
      exact ⟨m, List.mem_append_right _ hm, eq⟩
    · have mark' (y : Fin n) : y ∈ maskSet n p ↔ y ∈ S ∧ k ≤ y.val := by
        rw [mark y]
        refine ⟨fun h => ⟨h.1,by omega⟩,fun h => ⟨h.1,?_⟩⟩
        have ne : y.val ≠ k := fun he => hx ((show y = x from Fin.ext he) ▸ h.1)
        omega
      obtain ⟨m,hm,eq⟩ := ih p b w smaller mark' free wt
      refine ⟨m,?_,eq⟩
      split
      · exact hm
      · exact List.mem_append_left _ hm

theorem complete {lo hi : ℕ} (ok : graphOK n a = true)
    {S : Finset (Fin n)} (ind : (graph n a)ᶜ.IsClique S) (l : lo ≤ S.card) (h : S.card ≤ hi) :
    ∃ m, (S.card,m) ∈ pool n a lo hi ∧ S = maskSet n m := by
  obtain ⟨m,hm,e⟩ := complete_aux ok S ind n 0 0 0 le_rfl
    (fun y => by simp [y.isLt]) (fun y _ => Nat.zero_testBit y.val) (by simp [maskSet])
  exact ⟨m, List.mem_filter.mpr ⟨hm,decide_eq_true ⟨l,h⟩⟩,e⟩

end RamseyPool

namespace RamseyWalks

-- Sum over natural indices below n without constructing Finset or Fintype values.
def total (n : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 0 (fun i s => s + f i) n

open SimpleGraph Finset

theorem total_eq_sum (n : ℕ) (f : ℕ → ℕ) : total n f = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [total]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, ← show total k f = ∑ i : Fin k, f i.castSucc.val from ih]
    rfl

end RamseyWalks

namespace RamseyMiddle
open SimpleGraph Finset

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

def walk2 (G : SimpleGraph V) [DecidableRel G.Adj] (y : V) : ℕ :=
  ∑ v, if G.Adj y v then G.degree v else 0

def walkSquare (G : SimpleGraph V) [DecidableRel G.Adj] (y : V) : ℕ :=
  ∑ v, if G.Adj y v then (walk2 G v) ^ 2 else 0

def q (G : SimpleGraph V) [DecidableRel G.Adj] (y : V) : ℕ → V → ℕ
  | 0, v => if v = y then 2 else 1
  | t + 1, v => (∑ w, if G.Adj v w then q G y t w else 0) ^ 2

def score (G : SimpleGraph V) [DecidableRel G.Adj] (y : V) : ℕ :=
  ∑ v, q G y 3 v

-- Each comparison after the first is required only on the previous tie.
def Preferred (G : SimpleGraph V) [DecidableRel G.Adj] (y : V) : Prop :=
  (∀ v, G.degree y ≤ G.degree v) ∧
  ∀ v, G.degree v = G.degree y →
    walk2 G v ≤ walk2 G y ∧
    (walk2 G v = walk2 G y →
      walkSquare G v ≤ walkSquare G y ∧
      (walkSquare G v = walkSquare G y → score G v ≤ score G y))

theorem exists_preferred (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] :
    ∃ y, Preferred G y := by
  obtain ⟨x, hx⟩ := G.exists_minimal_degree_vertex
  let S := univ.filter fun v => G.degree v = G.minDegree
  have mem : x ∈ S := mem_filter.mpr ⟨mem_univ _, hx.symm⟩
  obtain ⟨u, hu, first⟩ := S.exists_max_image (walk2 G) ⟨x, mem⟩
  let A := S.filter fun v => walk2 G v = walk2 G u
  have inA : u ∈ A := mem_filter.mpr ⟨hu, rfl⟩
  obtain ⟨w, hw, second⟩ := A.exists_max_image (walkSquare G) ⟨u, inA⟩
  let B := A.filter fun v => walkSquare G v = walkSquare G w
  have inB : w ∈ B := mem_filter.mpr ⟨hw, rfl⟩
  obtain ⟨y, hy, last⟩ := B.exists_max_image (score G) ⟨w, inB⟩
  obtain ⟨ya, ty⟩ := mem_filter.mp hy
  obtain ⟨ys, wy⟩ := mem_filter.mp ya
  have deg : G.degree y = G.minDegree := (mem_filter.mp ys).2
  refine ⟨y, fun v => deg ▸ G.minDegree_le_degree v, ?_⟩
  intro v dv
  have vs : v ∈ S := mem_filter.mpr ⟨mem_univ _, dv.trans deg⟩
  refine ⟨(first v vs).trans wy.ge, ?_⟩
  intro eq
  have va : v ∈ A := mem_filter.mpr ⟨vs, eq.trans wy⟩
  exact ⟨(second v va).trans ty.ge, fun tie => last v (mem_filter.mpr ⟨va, tie.trans ty⟩)⟩

variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

omit [DecidableEq V] [DecidableEq W] in
theorem walk2_iso (e : G ≃g H) (y : V) : walk2 H (e y) = walk2 G y := by
  symm
  unfold walk2
  refine Fintype.sum_equiv e.toEquiv _ _ fun v => ?_
  change (if G.Adj y v then G.degree v else 0) =
    (if H.Adj (e y) (e v) then H.degree (e v) else 0)
  simp only [e.map_adj_iff, e.degree_eq]

omit [DecidableEq V] [DecidableEq W] in
theorem walkSquare_iso (e : G ≃g H) (y : V) :
    walkSquare H (e y) = walkSquare G y := by
  symm
  unfold walkSquare
  refine Fintype.sum_equiv e.toEquiv _ _ fun v => ?_
  change (if G.Adj y v then (walk2 G v) ^ 2 else 0) =
    (if H.Adj (e y) (e v) then (walk2 H (e v)) ^ 2 else 0)
  simp only [e.map_adj_iff, walk2_iso]

theorem q_iso (e : G ≃g H) (y : V) (t : ℕ) (v : V) :
    q H (e y) t (e v) = q G y t v := by
  induction t generalizing v with
  | zero => simp only [q, e.injective.eq_iff]
  | succ t ih =>
    rw [q, q]
    congr 1
    symm
    apply Fintype.sum_equiv e.toEquiv
    intro w
    change (if G.Adj v w then q G y t w else 0) =
      (if H.Adj (e v) (e w) then q H (e y) t (e w) else 0)
    simp only [e.map_adj_iff, ih]

theorem score_iso (e : G ≃g H) (y : V) : score H (e y) = score G y := by
  symm
  exact Fintype.sum_equiv e.toEquiv _ _ fun v => (q_iso e y 3 v).symm

theorem preferred_of_iso (e : G ≃g H) {y : V} (h : Preferred H (e y)) :
    Preferred G y := by
  constructor
  · intro v
    simpa only [e.degree_eq] using h.1 (e v)
  · intro v eq
    have d : H.degree (e v) = H.degree (e y) := by rw [e.degree_eq, e.degree_eq, eq]
    simpa only [walk2_iso, walkSquare_iso, score_iso] using h.2 (e v) d

end RamseyMiddle

namespace RamseySmallCheck
def v12 : List (List Nat) := [
  [1094,2089,177,210,2316,262,521,1548,1584,2496,385,530],
  [198,2089,305,82,140,1542,1289,529,2628,416,2144,1282],
  [198,2089,305,82,1164,1542,1289,529,2628,416,2160,1282],
  [198,1065,2097,82,140,774,265,529,1120,2208,2306,1540],
  [198,2089,561,594,1164,262,1289,273,224,2060,2128,1538],
  [198,553,1073,1106,652,262,777,2321,224,2130,2060,1664],
  [198,553,2097,1106,652,1286,777,1297,224,2130,2216,1540],
  [198,553,2097,1106,652,1286,777,1297,2272,2130,2216,1796],
  [198,2089,1073,1106,652,774,777,273,224,2160,2060,1538],
  [198,2089,1073,1106,652,774,777,273,1248,2160,2316,1538],
  [198,2089,1073,1106,652,774,777,2321,1248,2160,2316,1666],
  [70,41,305,338,2188,646,649,1136,1548,2400,2432,1552]]
end RamseySmallCheck

namespace RamseyPool
open RamseyMask RamseySmallCheck

def check (n : ℕ) (a : List ℕ) : Bool :=
  graphOK n a && (pool n a 0 4).all fun t => independentOK n a t.1 t.2

def total (n : ℕ) (cores : List (List ℕ)) : ℕ :=
  (cores.map fun a => (pool n a 0 4).length).sum


set_option maxRecDepth 9000 in
set_option maxHeartbeats 30000000 in
theorem core12 : v12.all (check 12) = true ∧ total 12 v12 = 1702 := by decide +kernel
set_option maxRecDepth 9000 in
set_option maxHeartbeats 30000000 in
theorem sound {n : ℕ} {a : List ℕ} (ok : check n a = true)
    {k m : ℕ} (mem : (k,m) ∈ pool n a 0 4) :
    (graph n a)ᶜ.IsNClique k (maskSet n m) := by
  rw [check, Bool.and_eq_true] at ok
  exact independent (List.all_eq_true.mp ok.2 _ mem)

end RamseyPool

namespace RamseyDouble
open SimpleGraph Finset
open scoped Classical

variable {n a b d : ℕ}

/-- Count edges of the single-root construction by summing its vertex degrees. -/
theorem single_edges (D : SimpleGraph (Fin n)) [DecidableRel D.Adj]
    (S : Fin d → Finset (Fin n)) [DecidableRel (RamseyRoot.build D S).Adj] :
    (RamseyRoot.build D S).edgeFinset.card = D.edgeFinset.card + d + ∑ j, (S j).card := by
  have center : (RamseyRoot.build D S).degree none = d := by
    have eq : (RamseyRoot.build D S).neighborFinset none = univ.map RamseyRoot.row := by
      ext z
      rw [mem_neighborFinset, mem_map]
      rcases z with _ | (i | j)
      · exact ⟨False.elim, by rintro ⟨v,_,h⟩; cases h⟩
      · exact ⟨False.elim, by rintro ⟨v,_,h⟩; cases h⟩
      · exact ⟨fun _ => ⟨j,mem_univ _,rfl⟩, fun _ => trivial⟩
    rw [← card_neighborFinset_eq_degree, eq, card_map, card_univ, Fintype.card_fin]
  have core (v : Fin n) : (RamseyRoot.build D S).degree (some (.inl v)) =
      D.degree v + (RamseyRoot.hits S v).card := RamseyRoot.old_degree D S v
  have right (j : Fin d) : (RamseyRoot.build D S).degree (some (.inr j)) =
      (S j).card + 1 := RamseyRoot.row_degree D S j
  have count := (RamseyRoot.build D S).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_option, center, Fintype.sum_sum_type] at count
  simp only [core, right, sum_add_distrib, RamseyRoot.total_hits,
    D.sum_degrees_eq_twice_card_edges, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at count
  omega

end RamseyDouble

namespace RamseyDouble
open Finset SimpleGraph RamseyPool RamseyMask
open scoped Classical

variable {n a b d : ℕ} {xs : List ℕ}

def Increasing {r : ℕ} (P : List (ℕ × ℕ)) (U : Fin r → Finset (Fin n)) : Prop :=
  ∃ f : Fin r → Fin P.length, Monotone f ∧ ∀ i,
    (U i).card = (P.get (f i)).1 ∧ U i = maskSet n (P.get (f i)).2

end RamseyDouble

namespace RamseyMiddle
open SimpleGraph Finset RamseyRoot RamseyMask RamseySmallCheck
open scoped Classical

variable {n d : ℕ}

/-- Keep the image of the root explicit, so that the tie-breaking score
survives relabelling the core and sorting the rows. -/
theorem reconstruct_at {I : Type} (A : I → SimpleGraph (Fin n))
    (base : RamseyGrow.Covers 4 A) (G : SimpleGraph (Fin 16)) [DecidableRel G.Adj]
    (size : 16 = n + d + 1) (tri : G.CliqueFree 3) (small : Gᶜ.CliqueFree 6)
    (v : Fin 16) (deg : G.degree v = d) :
    ∃ (i : I) (R : Fin d → Finset (Fin n)) (f : build (A i) R ≃g G),
      f none = v ∧ admissible (A i) R 5 := by
  let H := G.induce (Gᶜ.neighborSet v)
  obtain ⟨ht, hi⟩ := RamseySmall.peel (k := 5) G tri small v
  let a : Fin n ≃ Gᶜ.neighborSet v := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Gᶜ.card_neighborSet_eq_degree, G.degree_compl, Fintype.card_fin]
    omega)
  let iso := SimpleGraph.Iso.comap a H
  let emb : (H.comap a)ᶜ ↪g Hᶜ := SimpleGraph.Embedding.complEquiv iso.toEmbedding
  obtain ⟨i, ⟨e⟩⟩ := base (H.comap a) (CliqueFree.comap iso.toEmbedding.isContained ht)
    (CliqueFree.comap emb.isContained hi)
  let p := (e.trans iso).toEquiv
  let b : Fin d ≃ G.neighborSet v := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, G.card_neighborSet_eq_degree, deg])
  have core (x y : Fin n) : G.Adj (p x) (p y) ↔ (A i).Adj x y := (e.trans iso).map_rel_iff
  have out (x : Fin n) : Gᶜ.Adj v (p x) := (p x).property
  have hit (j : Fin d) : G.Adj v (b j) := (b j).property
  have sep (x : Fin n) (j : Fin d) : (p x).val ≠ (b j).val := by
    intro eq
    exact (out x).2 (eq.symm ▸ hit j)
  let g : Nodes n d → Fin 16
    | none => v
    | some (.inl x) => p x
    | some (.inr j) => b j
  have inj : Function.Injective g := by
    rintro (_ | (x | r)) (_ | (y | s)) h
    · rfl
    · exact ((out y).1 h).elim
    · exact ((hit s).ne h).elim
    · exact ((out x).1 h.symm).elim
    · rw [p.injective (Subtype.ext h)]
    · exact (sep x s h).elim
    · exact ((hit r).ne h.symm).elim
    · exact (sep y r h.symm).elim
    · rw [b.injective (Subtype.ext h)]
  let u := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨inj, by simp [Nodes, size]⟩)
  let R := fun j : Fin d => univ.filter fun x : Fin n => G.Adj (p x) (b j)
  have memR (x : Fin n) (j : Fin d) : x ∈ R j ↔ G.Adj (p x) (b j) := by simp [R]
  let f : build (A i) R ≃g G := by
    refine ⟨u, ?_⟩
    rintro (_ | (x | r)) (_ | (y | s))
    · exact iff_false_intro (G.loopless.irrefl v)
    · exact iff_false_intro (out y).2
    · exact iff_true_intro (hit s)
    · exact iff_false_intro (fun h => (out x).2 (SimpleGraph.Adj.symm h))
    · exact core x y
    · exact (memR x s).symm
    · exact iff_true_intro (hit r).symm
    · exact (G.adj_comm _ _).trans (memR y r).symm
    · exact iff_false_intro fun h => tri {v, (b r).val, (b s).val}
        (is3Clique_triple_iff.mpr ⟨hit r, hit s, h⟩)
  let c : (build (A i) R)ᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv f.toEmbedding
  exact ⟨i, R, f, rfl, necessary _ _ (CliqueFree.comap f.toEmbedding.isContained tri)
    (CliqueFree.comap c.isContained small)⟩

structure UpperRows (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (R : Fin d → Finset (Fin n)) : Prop where
  valid : admissible H R 5
  sizes : ∀ j, d - 1 ≤ (R j).card ∧ (R j).card ≤ 4
  degrees : ∀ x, d ≤ H.degree x + (hits R x).card ∧ H.degree x + (hits R x).card ≤ 5
  budget : H.edgeFinset.card + d + (∑ j, (R j).card) = 33
  best : Preferred (build H R) none

theorem UpperRows.misses {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    {R : Fin d → Finset (Fin n)} (h : UpperRows H R)
    (S : Finset (Fin n)) (ind : Hᶜ.IsClique S) :
    S.card + (univ.filter fun i => Disjoint S (R i)).card ≤ 5 :=
  h.valid.2 S _ ind (fun _ hi => (mem_filter.mp hi).2)

theorem upper_rows {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    {R : Fin d → Finset (Fin n)} {G : SimpleGraph (Fin 16)} [DecidableRel G.Adj]
    (f : build H R ≃g G) (ok : admissible H R 5)
    (tri : G.CliqueFree 3) (small : Gᶜ.CliqueFree 6) (budget : G.edgeFinset.card = 33)
    (deg : G.degree (f none) = d) (best : Preferred G (f none)) : UpperRows H R := by
  have hd (x : Nodes n d) : d ≤ (build H R).degree x ∧ (build H R).degree x ≤ 5 := by
    rw [← f.degree_eq]
    exact ⟨deg.ge.trans (best.1 _), Nat.le_of_lt_succ (RamseySmall.degree_lt G tri small _)⟩
  refine ⟨ok, ?_, ?_, ?_, preferred_of_iso f best⟩
  · intro j
    have h := hd (row j)
    rw [row_degree] at h
    omega
  · intro x
    rw [← old_degree]
    exact hd _
  · rw [← RamseyDouble.single_edges H R, f.card_edgeFinset_eq]
    exact budget

theorem sort_upper {xs : List ℕ} {R : Fin d → Finset (Fin n)}
    (ok : graphOK n xs = true) (h : UpperRows (graph n xs) R) :
    ∃ π : Equiv.Perm (Fin d), RamseyDouble.Increasing (RamseyPool.pool n xs (d-1) 4) (R ∘ π) := by
  let P := RamseyPool.pool n xs (d-1) 4
  have located (i : Fin d) : ∃ j : Fin P.length,
      (R i).card = (P.get j).1 ∧ R i = maskSet n (P.get j).2 := by
    obtain ⟨m, mem, eq⟩ := RamseyPool.complete ok (h.valid.1 i) (h.sizes i).1 (h.sizes i).2
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp mem
    refine ⟨j, ?_⟩
    unfold P
    rw [hj]
    exact ⟨rfl, eq⟩
  choose g hg using located
  exact ⟨Tuple.sort g, g ∘ Tuple.sort g, Tuple.monotone_sort g, fun i => hg _⟩

end RamseyMiddle

namespace RamseyOrbit
open SimpleGraph RamseyRoot RamseyMask

private def edgeBit (xs : List Nat) (i j : Nat) : Bool :=
  i != j && (xs[i]?.getD 0).testBit j && (xs[j]?.getD 0).testBit i

/-- Check a core automorphism once, independently of the pairs it acts on. -/
def checkPerm (n : Nat) (xs P : List Nat) : Bool :=
  P.length == n && (List.finRange n).all fun i =>
    let u := P[i.val]?.getD n
    decide (u < n) && (List.finRange n).all fun j =>
      let v := P[j.val]?.getD n
      (decide (i = j) || u != v) && (edgeBit xs u v == edgeBit xs i.val j.val)

end RamseyOrbit

namespace RamseyMiddle
open SimpleGraph RamseyRoot RamseyMask RamseyOrbit
open scoped Classical

variable {n d : ℕ} {xs r s : List ℕ}

abbrev flatGraph (n d : ℕ) (xs r : List ℕ) :=
  build (graph n xs) (fun j : Fin d => maskSet n (r[j.val]?.getD 0))

def BetterSound (n d : ℕ) (xs : List ℕ) (better : List ℕ → ℕ → Bool) : Prop :=
  ∀ r v, better r v = true → ¬ Preferred (flatGraph n d xs r) none

-- The row tags match itertools.permutations. Soundness only needs each
-- displayed permutation to be a bijection, checked on the empty graph.
def rowTags : ℕ → List (List ℕ)
  | 2 => [[0,1],[1,0]]
  | 3 => [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]
  | 4 => [[0,1,2,3],[0,1,3,2],[0,2,1,3],[0,2,3,1],[0,3,1,2],[0,3,2,1],
          [1,0,2,3],[1,0,3,2],[1,2,0,3],[1,2,3,0],[1,3,0,2],[1,3,2,0],
          [2,0,1,3],[2,0,3,1],[2,1,0,3],[2,1,3,0],[2,3,0,1],[2,3,1,0],
          [3,0,1,2],[3,0,2,1],[3,1,0,2],[3,1,2,0],[3,2,0,1],[3,2,1,0]]
  | _ => []

private theorem flat_adj (xs : List ℕ) (x y : Fin n) :
    (graph n xs).Adj x y ↔
      (x.val != y.val && (xs[x.val]?.getD 0).testBit y.val &&
        (xs[y.val]?.getD 0).testBit x.val) = true := by
  have ne : x ≠ y ↔ x.val ≠ y.val := ⟨Fin.val_ne_of_ne, Fin.ne_of_val_ne⟩
  simp only [graph, ne, Bool.and_eq_true, bne_iff_ne, and_assoc]

private theorem perm_equiv {p : List ℕ} (ok : checkPerm n xs p = true) :
    ∃ f : Equiv.Perm (Fin n), (∀ i, (f i).val = p[i.val]?.getD n) ∧
      ∀ i j, (graph n xs).Adj (f i) (f j) ↔ (graph n xs).Adj i j := by
  simp only [checkPerm, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at ok
  let f : Fin n → Fin n := fun i => ⟨p[i.val]?.getD n, (ok.2 i (by simp)).1⟩
  have inj : Function.Injective f := by
    intro i j eq
    exact ((ok.2 i (by simp)).2 j (by simp)).1.resolve_right
      (fun h => h (congrArg Fin.val eq))
  let e := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, rfl⟩)
  refine ⟨e, fun _ => rfl, ?_⟩
  intro i j
  rw [flat_adj, flat_adj]
  exact iff_of_eq (congrArg (fun z : Bool => z = true) ((ok.2 i (by simp)).2 j (by simp)).2)

def rowMove (n d : ℕ) (r s p t : List ℕ) : Bool :=
  (List.finRange d).all fun j =>
    let src := r[j.val]?.getD 0
    let dst := s[t[j.val]?.getD d]?.getD 0
    (List.finRange n).all fun i => dst.testBit (p[i.val]?.getD n) == src.testBit i.val

theorem rooted_move {p t : List ℕ} (core : checkPerm n xs p = true)
    (row : checkPerm d [] t = true) (ok : rowMove n d r s p t = true) :
    ∃ e : flatGraph n d xs r ≃g flatGraph n d xs s, e none = none := by
  obtain ⟨f, hf, adj⟩ := perm_equiv core
  obtain ⟨π, hp, _⟩ := perm_equiv row
  simp only [rowMove, List.all_eq_true, beq_iff_eq] at ok
  have cross (i : Fin n) (j : Fin d) :
      f i ∈ maskSet n (s[(π j).val]?.getD 0) ↔ i ∈ maskSet n (r[j.val]?.getD 0) := by
    rw [mem_maskSet, mem_maskSet, hf, hp]
    exact iff_of_eq (congrArg (fun z : Bool => z = true) (ok j (by simp) i (by simp)))
  refine ⟨⟨Equiv.optionCongr (Equiv.sumCongr f π), ?_⟩, rfl⟩
  rintro (_ | (x | i)) (_ | (y | j))
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl
  · exact adj x y
  · exact cross x j
  · exact Iff.rfl
  · exact cross y i
  · exact Iff.rfl

abbrev FlatEntry := List ℕ × ℕ

private def jumpOK (n d : ℕ) (perms : List (List ℕ)) (table : List FlatEntry)
    (r : List ℕ) (u a b : ℕ) : Bool :=
  decide (u < table.length) && decide (a < perms.length) && decide (b < (rowTags d).length) &&
  decide ((table[u]?.getD ([], 16)).2 < 16) &&
  rowMove n d r (table[u]?.getD ([], 16)).1 (perms[a]?.getD []) ((rowTags d)[b]?.getD [])

-- Codes 0 and 1..15 are terminal. All other codes must point directly at
-- a terminal row, so correctness does not rely on the order of the jumps.
def flatEntry (n d : ℕ) (perms : List (List ℕ)) (table : List FlatEntry)
    (better : List ℕ → ℕ → Bool) (entry : FlatEntry) : Bool :=
  let c := entry.2
  if c < 16 then c == 0 || better entry.1 (c - 1)
  else
    let m := (c - 16) / (rowTags d).length
    jumpOK n d perms table entry.1 (m / perms.length) (m % perms.length)
      ((c - 16) % (rowTags d).length)

def flatOK (n d : ℕ) (xs : List ℕ) (rs perms : List (List ℕ)) (codes : List ℕ)
    (better : List ℕ → ℕ → Bool) : Bool :=
  let table := rs.zip codes
  decide (rs.length = codes.length) && perms.all (checkPerm n xs) &&
    (rowTags d).all (checkPerm d []) && table.all (flatEntry n d perms table better)

def flatKeep (rs : List (List ℕ)) (codes : List ℕ) : List (List ℕ) :=
  ((rs.zip codes).filter fun t => t.2 == 0).map Prod.fst

variable {rs perms : List (List ℕ)} {codes : List ℕ} {table : List FlatEntry}
  {better : List ℕ → ℕ → Bool}

private theorem jump_sound {u a b : ℕ} (ha : perms.all (checkPerm n xs) = true)
    (hb : (rowTags d).all (checkPerm d []) = true)
    (ok : jumpOK n d perms table r u a b = true) :
    ∃ s c, (s, c) ∈ table ∧ c < 16 ∧
      ∃ e : flatGraph n d xs r ≃g flatGraph n d xs s, e none = none := by
  simp only [jumpOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hu, hi⟩, hj⟩, lt⟩, move⟩ := ok
  rw [List.getElem?_eq_getElem hu] at lt
  rw [List.getElem?_eq_getElem hu, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj] at move
  have p := List.all_eq_true.mp ha _ (List.getElem_mem hi)
  have t := List.all_eq_true.mp hb _ (List.getElem_mem hj)
  exact ⟨table[u].1, table[u].2, List.getElem_mem hu, lt, rooted_move p t move⟩

private theorem paired (len : rs.length = codes.length) (mem : r ∈ rs) :
    ∃ c, (r, c) ∈ rs.zip codes := by
  induction rs generalizing codes with
  | nil => simp at mem
  | cons s rest ih =>
    cases codes with
    | nil => simp at len
    | cons c tail =>
      rcases List.mem_cons.mp mem with rfl | later
      · exact ⟨c, List.mem_cons_self ..⟩
      obtain ⟨k, hk⟩ := ih (codes := tail) (by simpa using len) later
      exact ⟨k, List.mem_cons_of_mem _ hk⟩

theorem flat_cover (sound : BetterSound n d xs better)
    (ok : flatOK n d xs rs perms codes better = true) (mem : r ∈ rs)
    (best : Preferred (flatGraph n d xs r) none) :
    ∃ s ∈ flatKeep rs codes, ∃ e : flatGraph n d xs s ≃g flatGraph n d xs r, e none = none := by
  simp only [flatOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨len, hp⟩, ht⟩, checked⟩ := ok
  obtain ⟨c, hc⟩ := paired len mem
  have reach : ∃ s k, (s, k) ∈ rs.zip codes ∧ k < 16 ∧
      ∃ e : flatGraph n d xs r ≃g flatGraph n d xs s, e none = none := by
    by_cases short : c < 16
    · exact ⟨r, c, hc, short, SimpleGraph.Iso.refl, rfl⟩
    have hit := List.all_eq_true.mp checked _ hc
    simp only [flatEntry, if_neg short] at hit
    exact jump_sound hp ht hit
  obtain ⟨s, k, hk, lt, e, root⟩ := reach
  have back : e.symm none = none :=
    (congrArg e.toEquiv.symm root).symm.trans (e.toEquiv.symm_apply_apply none)
  have top : Preferred (flatGraph n d xs s) none :=
    preferred_of_iso e.symm (by rw [back]; exact best)
  have good := List.all_eq_true.mp checked _ hk
  simp only [flatEntry, if_pos lt, Bool.or_eq_true, beq_iff_eq] at good
  have zero : k = 0 := good.resolve_right (fun bad => sound s (k - 1) bad top)
  refine ⟨s, ?_, e.symm, back⟩
  exact List.mem_map.mpr ⟨(s, k), List.mem_filter.mpr ⟨hk, beq_iff_eq.mpr zero⟩, rfl⟩

theorem flat_upper {R : Fin d → Finset (Fin n)}
    (sound : BetterSound n d xs better)
    (ok : flatOK n d xs rs perms codes better = true)
    (upper : UpperRows (graph n xs) R)
    (fit : ∃ r ∈ rs, ∀ j, R j = maskSet n (r[j.val]?.getD 0)) :
    ∃ s ∈ flatKeep rs codes, Nonempty (flatGraph n d xs s ≃g build (graph n xs) R) := by
  obtain ⟨r, mem, eq⟩ := fit
  have same : R = fun j : Fin d => maskSet n (r[j.val]?.getD 0) := funext eq
  subst R
  obtain ⟨s, hs, e, _⟩ := flat_cover sound ok mem upper.best
  exact ⟨s, hs, ⟨e⟩⟩

end RamseyMiddle

namespace RamseyMiddle
open SimpleGraph Finset RamseyMask RamseyRoot
open scoped Classical

-- The low 16 bits of each row are the neighbours. Iterate over set bits only.
private def bitsTotal (f : ℕ → ℕ) (fuel : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ go m => if m = 0 then 0 else f m.log2 + go (m % (1 <<< m.log2))) fuel

private theorem bitsTotal_eq (f : ℕ → ℕ) (k m : ℕ) (hk : k ≤ 16) (hm : m < 2 ^ k) :
    bitsTotal f k m = ∑ j ∈ maskSet 16 m, f j.val := by
  induction k generalizing m with
  | zero =>
    have h : m = 0 := by simpa using hm
    subst m
    simp [bitsTotal, maskSet]
  | succ k ih =>
    change (if m = 0 then 0 else f m.log2 + bitsTotal f k (m % (1 <<< m.log2))) = _
    by_cases h : m = 0
    · subst m
      simp [maskSet]
    have log : m.log2 < k + 1 := (Nat.log2_lt h).mpr hm
    have lt : m.log2 < 16 := lt_of_lt_of_le log hk
    have smaller : m % (1 <<< m.log2) < 2 ^ k := by
      rw [Nat.one_shiftLeft]
      exact lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide)))
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ log))
    have fresh : (⟨m.log2, lt⟩ : Fin 16) ∉ maskSet 16 (m % (1 <<< m.log2)) := by
      simp [Nat.one_shiftLeft, Nat.testBit_mod_two_pow]
    rw [if_neg h, maskSet_insert h lt, sum_insert fresh, ih _ (by omega) smaller]

private def rowSum (f : ℕ → ℕ) (m : ℕ) : ℕ := bitsTotal f 16 (m % (1 <<< 16))

private def table16 (f : ℕ → ℕ) : ℕ → ℕ :=
  let xs := (List.range 16).map f
  fun i => xs[i]?.getD 0

private theorem table16_eq (f : ℕ → ℕ) (i : Fin 16) : table16 f i.val = f i.val := by
  simp [table16, List.getElem?_map]

def rankQ (a : ℕ → ℕ) (y : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun v => if v = y then 2 else 1)
    (fun _ prev => table16 fun v => (rowSum prev (a v)) ^ 2)

def rankScore (a : ℕ → ℕ) (y : ℕ) : ℕ := RamseyWalks.total 16 (rankQ a y 3)

def rankDegree (a : ℕ → ℕ) (y : ℕ) : ℕ := rowSum (fun _ => 1) (a y)

def rankWalk2 (a : ℕ → ℕ) (y : ℕ) : ℕ :=
  rowSum (rankDegree a) (a y)

def rankWalkSquare (a : ℕ → ℕ) (y : ℕ) : ℕ :=
  rowSum (fun v => (rankWalk2 a v) ^ 2) (a y)

-- Keep both later computations inside the corresponding tie branches.
def checkBetterBy (a : ℕ → ℕ) (y x : ℕ) : Bool :=
  decide (x < 16) && rankDegree a x == rankDegree a y &&
    (let wx := rankWalk2 a x
     let wy := rankWalk2 a y
     if wx = wy then
       let tx := rankWalkSquare a x
       let ty := rankWalkSquare a y
       if tx = ty then decide (rankScore a y < rankScore a x) else decide (ty < tx)
     else decide (wy < wx))

section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {e : V ≃ Fin 16} {a : ℕ → ℕ}
    (edge : ∀ i j : V, G.Adj i j ↔ (a (e i).val).testBit (e j).val = true)
include edge

omit [DecidableEq V] in
private theorem rowSum_eq (f : ℕ → ℕ) (i : V) :
    rowSum f (a (e i).val) = ∑ j, if G.Adj i j then f (e j).val else 0 := by
  rw [rowSum, Nat.one_shiftLeft, bitsTotal_eq _ 16 _ le_rfl (Nat.mod_lt _ (Nat.pow_pos (by decide))),
    maskSet, sum_filter]
  symm
  refine Fintype.sum_equiv e _ _ fun j => ?_
  simp only [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq, (e j).isLt,
    true_and, edge]

theorem rankQ_eq (y : V) (t : ℕ) (v : V) :
    rankQ a (e y).val t (e v).val = q G y t v := by
  induction t generalizing v with
  | zero =>
    have eq : (e v).val = (e y).val ↔ v = y := Fin.ext_iff.symm.trans e.injective.eq_iff
    change (if (e v).val = (e y).val then 2 else 1) = q G y 0 v
    simp only [q, eq]
  | succ t ih =>
    change table16 (fun i => (rowSum (rankQ a (e y).val t) (a i)) ^ 2) (e v).val = _
    rw [table16_eq]
    simp only [rowSum_eq edge, ih, q]

theorem rankScore_eq (y : V) : rankScore a (e y).val = score G y := by
  rw [rankScore, RamseyWalks.total_eq_sum, score]
  symm
  exact Fintype.sum_equiv e _ _ fun v => (rankQ_eq edge y 3 v).symm

omit [DecidableEq V] in
theorem rankDegree_eq (y : V) : rankDegree a (e y).val = G.degree y := by
  rw [rankDegree, rowSum_eq edge, ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter,
    Finset.sum_boole, Nat.cast_id]

omit [DecidableEq V] in
theorem rankWalk2_eq (y : V) : rankWalk2 a (e y).val = walk2 G y := by
  simp only [rankWalk2, rowSum_eq edge, rankDegree_eq edge, walk2]

omit [DecidableEq V] in
theorem rankWalkSquare_eq (y : V) : rankWalkSquare a (e y).val = walkSquare G y := by
  simp only [rankWalkSquare, rowSum_eq edge, rankWalk2_eq edge, walkSquare]

theorem not_preferred_of_better {y : V} {x : ℕ}
    (ok : checkBetterBy a (e y).val x = true) : ¬ Preferred G y := by
  simp only [checkBetterBy, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨hx, deg⟩, high⟩ := ok
  obtain ⟨v, hv⟩ := e.surjective ⟨x, hx⟩
  have ev : (e v).val = x := congrArg Fin.val hv
  rw [← ev, rankDegree_eq edge, rankDegree_eq edge] at deg
  rw [← ev] at high
  simp only [rankWalk2_eq edge, rankWalkSquare_eq edge, rankScore_eq edge] at high
  intro pref
  have first := pref.2 v deg
  by_cases eq : walk2 G v = walk2 G y
  · rw [if_pos eq] at high
    have second := first.2 eq
    by_cases tie : walkSquare G v = walkSquare G y
    · rw [if_pos tie, decide_eq_true_eq] at high
      exact (second.2 tie).not_gt high
    · rw [if_neg tie, decide_eq_true_eq] at high
      exact second.1.not_gt high
  · rw [if_neg eq, decide_eq_true_eq] at high
    exact first.1.not_gt high
end

-- Root order: core vertices, the d rows, then the root. Only the core
-- requires a graph check. The cross edges are read from the same row masks.
private def upperBits (n d : ℕ) (f : ℕ → Bool) : ℕ :=
  Nat.rec 0 (fun j p => if f j then p ||| (1 <<< (n+j)) else p) d

private theorem upperBits_iff (n d : ℕ) (f : ℕ → Bool) (u : ℕ) :
    (upperBits n d f).testBit u = true ↔ n ≤ u ∧ u < n+d ∧ f (u-n) = true := by
  induction d with
  | zero =>
    have no : ¬ (n ≤ u ∧ u < n+0 ∧ f (u-n) = true) := by omega
    exact iff_of_false (by simp [upperBits]) no
  | succ d ih =>
    change (if f d then upperBits n d f ||| (1 <<< (n+d)) else upperBits n d f).testBit u =
      true ↔ _
    by_cases h : f d = true
    · rw [if_pos h, Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft,
        Nat.testBit_two_pow, decide_eq_true_eq, ih]
      constructor
      · rintro (⟨lo, hi, bit⟩ | rfl)
        · exact ⟨lo, by omega, bit⟩
        · exact ⟨by omega, by omega, by rwa [Nat.add_sub_cancel_left]⟩
      · rintro ⟨lo, hi, bit⟩
        by_cases eq : n+d = u
        · exact Or.inr eq
        · exact Or.inl ⟨lo, by omega, bit⟩
    · rw [if_neg h, ih]
      constructor
      · exact fun ⟨lo, hi, bit⟩ => ⟨lo, by omega, bit⟩
      · rintro ⟨lo, hi, bit⟩
        have ne : u - n ≠ d := fun eq => h (eq ▸ bit)
        exact ⟨lo, by omega, bit⟩

def rootRankingRows (n d : ℕ) (xs r : List ℕ) (i : ℕ) : ℕ :=
  if i < n then
    (xs[i]?.getD 0 % (1 <<< n)) ||| upperBits n d (fun j => (r[j]?.getD 0).testBit i)
  else if i < n+d then (r[i-n]?.getD 0 % (1 <<< n)) ||| (1 <<< (n+d))
  else upperBits n d (fun _ => true)

def checkBetterRoot (n d : ℕ) (xs r : List ℕ) (x : ℕ) : Bool :=
  checkBetterBy (table16 (rootRankingRows n d xs r)) 15 x

variable {n d : ℕ}

private def position : Nodes n d → ℕ
  | none => n+d
  | some (.inl x) => x.val
  | some (.inr j) => n+j.val

private noncomputable def order16 (size : n+d = 15) : Nodes n d ≃ Fin 16 := by
  let f : Nodes n d → Fin 16 := fun i => ⟨position i, by
    rcases i with _ | (x | j) <;> simp only [position] <;> omega⟩
  have inj : Function.Injective f := by
    intro i j h
    have eq : position i = position j := congrArg Fin.val h
    rcases i with _ | (x | k) <;> rcases j with _ | (y | l) <;> simp only [position] at eq
    · rfl
    · omega
    · omega
    · omega
    · rw [show x = y from Fin.ext eq]
    · omega
    · omega
    · omega
    · rw [show k = l from Fin.ext (by omega)]
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj, by simp [Nodes, size]⟩)

private theorem rootRanking_edge {xs : List ℕ} (r : List ℕ) (ok : graphOK n xs = true)
    (i j : Nodes n d) :
    (build (graph n xs) (fun k : Fin d => maskSet n (r[k.val]?.getD 0))).Adj i j ↔
      (rootRankingRows n d xs r (position i)).testBit (position j) = true := by
  have rootRow : rootRankingRows n d xs r (n+d) = upperBits n d (fun _ => true) := by
    rw [rootRankingRows, if_neg (by omega), if_neg (by omega)]
  have oldRow (x : Fin n) : rootRankingRows n d xs r x.val =
      (xs[x.val]?.getD 0 % (1 <<< n)) ||| upperBits n d (fun j => (r[j]?.getD 0).testBit x.val) := by
    rw [rootRankingRows, if_pos x.isLt]
  have newRow (k : Fin d) : rootRankingRows n d xs r (n+k.val) =
      (r[k.val]?.getD 0 % (1 <<< n)) ||| (1 <<< (n+d)) := by
    rw [rootRankingRows, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  have low (x : Fin n) : ¬ n ≤ x.val := by omega
  have lowNe (x : Fin n) : n+d ≠ x.val := by omega
  have high (k : Fin d) : n+k.val < n+d := by omega
  have highNe (k : Fin d) : d ≠ k.val := by omega
  have notLow (j : ℕ) : ¬ n+j < n := by omega
  rcases i with _ | (x | k) <;> rcases j with _ | (y | l) <;>
    simp [build, position, rootRow, oldRow, newRow, adj_iff ok, mem_maskSet,
      Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft,
      Nat.testBit_mod_two_pow,
      upperBits_iff, low, lowNe, high, highNe, notLow]

theorem not_preferred_of_checkBetterRoot {xs r : List ℕ} {x : ℕ}
    (size : n+d = 15) (ok : graphOK n xs = true)
    (better : checkBetterRoot n d xs r x = true) :
    ¬ Preferred (build (graph n xs) (fun k : Fin d => maskSet n (r[k.val]?.getD 0))) none := by
  let e := order16 size
  let a := table16 (rootRankingRows n d xs r)
  have edges (i j : Nodes n d) :
      (build (graph n xs) (fun k : Fin d => maskSet n (r[k.val]?.getD 0))).Adj i j ↔
        (a (e i).val).testBit (e j).val = true := by
    unfold a
    rw [table16_eq]
    exact rootRanking_edge r ok i j
  apply not_preferred_of_better (e := e) (a := a) (x := x) edges
  change checkBetterBy a (n+d) x = true
  rw [size]
  exact better

end RamseyMiddle

namespace RamseyDouble
abbrev Slot (a b c : ℕ) := Fin a ⊕ Fin b ⊕ Fin c
abbrev Rows (n a b c : ℕ) := Slot a b c → Finset (Fin n)

end RamseyDouble

namespace RamseyDouble

variable {n a b : ℕ}

def wt (P : List (ℕ × ℕ)) (i : ℕ) : ℕ := (P[i]?.getD (0, 0)).1
def bits (P : List (ℕ × ℕ)) (i : ℕ) : ℕ := (P[i]?.getD (0, 0)).2

theorem wt_get (P : List (ℕ × ℕ)) (i : Fin P.length) :
    wt P i.val = (P.get i).1 := by
  rw [wt, List.getElem?_eq_getElem i.isLt]
  rfl

theorem bits_get (P : List (ℕ × ℕ)) (i : Fin P.length) :
    bits P i.val = (P.get i).2 := by
  rw [bits, List.getElem?_eq_getElem i.isLt]
  rfl

theorem weight_two (R : Rows n a b 2) (P : List (ℕ × ℕ)) (f : Fin 2 → Fin P.length)
    (h : ∀ j, (R (.inr (.inr j))).card = (P.get (f j)).1) :
    (∑ j : Fin 2, (R (.inr (.inr j))).card) =
      wt P (f 0).val + wt P (f 1).val := by
  simp only [Fin.sum_univ_two, h, wt_get]

theorem weight_three (R : Rows n a b 3) (P : List (ℕ × ℕ)) (f : Fin 3 → Fin P.length)
    (h : ∀ j, (R (.inr (.inr j))).card = (P.get (f j)).1) :
    (∑ j : Fin 3, (R (.inr (.inr j))).card) =
      wt P (f 0).val + wt P (f 1).val + wt P (f 2).val := by
  simp only [Fin.sum_univ_three, h, wt_get, Nat.add_assoc]

theorem weight_four (R : Rows n a b 4) (P : List (ℕ × ℕ)) (f : Fin 4 → Fin P.length)
    (h : ∀ j, (R (.inr (.inr j))).card = (P.get (f j)).1) :
    (∑ j : Fin 4, (R (.inr (.inr j))).card) =
      wt P (f 0).val + wt P (f 1).val + wt P (f 2).val + wt P (f 3).val := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_three]
  simp only [h, wt_get, Nat.add_assoc]
  rfl

end RamseyDouble

namespace RamseyDouble
open RamseyMask RamseyPool SimpleGraph Finset

def tests (n : ℕ) (xs : List ℕ) (k : ℕ) :=
  ((pool n xs 0 4).filter fun p => p.1 == k).map Prod.snd

def absent (r : ℕ) : List ℕ → ℕ
  | [] => 0
  | s::ss => Nat.bit (s &&& r == 0) (absent r ss)

def misses (P : List (ℕ × ℕ)) (ts : List ℕ) (i : ℕ) :=
  ((P.map (fun p => absent p.2 ts))[i]?).getD 0

variable {n a b d j k : ℕ} {xs : List ℕ} {P : List (ℕ × ℕ)} {R : Rows n a b d}

theorem test_sound (ok : check n xs = true) {s : ℕ} (mem : s ∈ tests n xs k) :
    (graph n xs)ᶜ.IsNClique k (maskSet n s) := by
  obtain ⟨⟨l,m⟩,h,rfl⟩ := List.mem_map.mp mem
  obtain ⟨hm,he⟩ := List.mem_filter.mp h
  have eq : l = k := eq_of_beq he
  subst l
  exact sound ok hm

theorem absent_hit {r : ℕ} {ts : List ℕ} (hit : (absent r ts).testBit j = true) :
    ∃ s, ts[j]? = some s ∧ (s &&& r) = 0 := by
  induction ts generalizing j with
  | nil => simp [absent] at hit
  | cons s ts ih =>
    cases j with
    | zero =>
      rw [absent, Nat.testBit_bit_zero] at hit
      exact ⟨s,rfl,eq_of_beq hit⟩
    | succ j =>
      rw [absent, Nat.testBit_bit_succ] at hit
      exact ih hit

theorem miss_hit {ts : List ℕ} {i : Fin P.length} (hit : (misses P ts i.val).testBit j = true) :
    ∃ s, ts[j]? = some s ∧ Disjoint (maskSet n s) (maskSet n (P.get i).2) := by
  simp only [misses, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
    Option.map_some, Option.getD_some] at hit
  obtain ⟨s,hs,zero⟩ := absent_hit hit
  refine ⟨s,hs,disjoint_left.mpr ?_⟩
  intro x hx hy
  have h := congrArg (fun z : ℕ => z.testBit x.val) zero
  simp [Nat.testBit_and, mem_maskSet.mp hx, show P[i.val].2.testBit x.val = true from mem_maskSet.mp hy] at h

end RamseyDouble

namespace RamseyDouble
open RamseyMask RamseyPool

private theorem bit_absent (r : ℕ) (ts : List ℕ) (i : ℕ) (h : i < ts.length) :
    (absent r ts).testBit i = (ts[i] &&& r == 0) := by
  induction ts generalizing i with
  | nil => simp at h
  | cons t ts ih =>
    cases i with
    | zero => exact Nat.testBit_bit_zero _ _
    | succ i =>
      rw [absent,Nat.testBit_bit_succ]
      exact ih i (Nat.lt_of_succ_lt_succ h)

private theorem transpose_hit (P : List (ℕ × ℕ)) (T : List ℕ) (i : Fin P.length)
    (t : Fin T.length) (hit : (absent (T.get t) (P.map Prod.snd)).testBit i.val = true) :
    (misses P T i.val).testBit t.val = true := by
  rw [bit_absent _ _ _ (by simp),List.getElem_map] at hit
  simp only [misses,List.getElem?_map,List.getElem?_eq_getElem i.isLt,Option.map_some,
    Option.getD_some,bit_absent _ _ _ t.isLt]
  rw [Nat.and_comm]
  exact hit

-- One bitset per independent four-set, reused for every initial row.
def follow (P : List (ℕ × ℕ)) (T : List ℕ) (i : ℕ) : ℕ :=
  RamseyFour.after P.length i (T.map fun s => absent s (P.map Prod.snd)) % (2 ^ P.length)

def nextRow (P : List (ℕ × ℕ)) (T : List ℕ) (i : ℕ) : ℕ :=
  (((List.range P.length).map (follow P T))[i]?).getD 0

theorem next_bit {P : List (ℕ × ℕ)} {T : List ℕ} {i j : Fin P.length}
    (le : i ≤ j) (gap : misses P T i.val &&& misses P T j.val = 0) :
    (nextRow P T i.val).testBit j.val = true := by
  have h : nextRow P T i.val = follow P T i.val := by simp [nextRow]
  rw [h,follow,Nat.testBit_mod_two_pow,Bool.and_eq_true]
  refine ⟨decide_eq_true j.isLt,RamseyFour.allowed j.isLt le ?_⟩
  intro m hm both
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hm
  obtain ⟨t,rfl⟩ := List.mem_iff_get.mp hs
  have hi := transpose_hit P T i t both.1
  have hj := transpose_hit P T j t both.2
  have e := congrArg (fun v : ℕ => v.testBit t.val) gap
  simp [hi,hj] at e

def eachRow (fn : ℕ → List (List ℕ)) : ℕ → ℕ → List (List ℕ)
  | 0, _ => []
  | m+1, u =>
    if u = 0 then [] else
    fn u.log2 ++ eachRow fn m (u % (1 <<< u.log2))

theorem chosenRow {fn : ℕ → List (List ℕ)} {m u i : ℕ} {r : List ℕ}
    (lim : u < 2^m) (hit : u.testBit i = true) (mem : r ∈ fn i) :
    r ∈ eachRow fn m u := by
  have ne : u ≠ 0 := by rintro rfl; simp at hit
  induction m generalizing u with
  | zero => simp at lim; omega
  | succ m ih =>
    rw [eachRow, if_neg ne]
    have le := (Nat.le_log2 ne).mpr (Nat.ge_two_pow_of_testBit hit)
    rcases le.eq_or_lt with eq | lt
    · rw [← eq]
      exact List.mem_append_left _ mem
    · have low : (u % (1 <<< u.log2)).testBit i = true := by
        simp [Nat.one_shiftLeft,Nat.testBit_mod_two_pow,lt,hit]
      have sm : u % (1 <<< u.log2) < 2^m := by
        rw [Nat.one_shiftLeft]
        have h := (Nat.log2_lt ne).mpr lim
        exact (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      exact List.mem_append_right _ (ih sm low (by intro eq; simp [eq] at low))

theorem next_bound (P : List (ℕ × ℕ)) (T : List ℕ) (i : Fin P.length) :
    nextRow P T i.val < 2^P.length := by
  have h : nextRow P T i.val = follow P T i.val := by simp [nextRow]
  rw [h,follow]
  exact Nat.mod_lt _ (by positivity)

end RamseyDouble

namespace RamseyDouble
open RamseyMask RamseyPool

def options2 (n : ℕ) (xs : List ℕ) (accept : ℕ → Bool) : List (List ℕ) :=
  let P := pool n xs 1 4
  let A := nextRow P (tests n xs 4)
  (List.range P.length).flatMap fun i =>
    eachRow (fun j =>
      if accept (wt P i + wt P j) then
        [[bits P i, bits P j]] else []) P.length (A i)

def options3 (n : ℕ) (xs : List ℕ) (accept : ℕ → Bool) : List (List ℕ) :=
  let P := pool n xs 2 4
  let A := nextRow P (tests n xs 4)
  (List.range P.length).flatMap fun i =>
    eachRow (fun j =>
      eachRow (fun k =>
        if accept (wt P i + wt P j + wt P k) &&
          (misses P (tests n xs 3) i &&& misses P (tests n xs 3) j &&& misses P (tests n xs 3) k == 0) then
          [[bits P i, bits P j, bits P k]] else []) P.length (A i &&& A j)) P.length (A i)

def options4 (n : ℕ) (xs : List ℕ) (accept : ℕ → Bool) : List (List ℕ) :=
  let P := pool n xs 3 4
  let A := nextRow P (tests n xs 4)
  (List.range P.length).flatMap fun i =>
    eachRow (fun j =>
      eachRow (fun k =>
        eachRow (fun l =>
          if accept (wt P i + wt P j + wt P k + wt P l) &&
          (misses P (tests n xs 3) i &&& misses P (tests n xs 3) j &&& misses P (tests n xs 3) k == 0) &&
          (misses P (tests n xs 3) i &&& misses P (tests n xs 3) j &&& misses P (tests n xs 3) l == 0) &&
          (misses P (tests n xs 3) i &&& misses P (tests n xs 3) k &&& misses P (tests n xs 3) l == 0) &&
          (misses P (tests n xs 3) j &&& misses P (tests n xs 3) k &&& misses P (tests n xs 3) l == 0) &&
          (misses P (tests n xs 2) i &&& misses P (tests n xs 2) j &&& misses P (tests n xs 2) k &&& misses P (tests n xs 2) l == 0) then
            [[bits P i, bits P j, bits P k, bits P l]] else []) P.length (A i &&& A j &&& A k)) P.length (A i &&& A j)) P.length (A i)

end RamseyDouble

namespace RamseyDouble
open RamseyMask RamseyPool SimpleGraph

def coreCount (n : ℕ) (xs : List ℕ) := (∑ i, (graph n xs).degree i) / 2

theorem coreCount_eq (n : ℕ) (xs : List ℕ) :
    coreCount n xs = (graph n xs).edgeFinset.card := by
  rw [coreCount,SimpleGraph.sum_degrees_eq_twice_card_edges]
  omega

def choices (n d : ℕ) (xs : List ℕ) (allow : ℕ → Bool) : List (List ℕ) :=
  let ok := fun s => allow (coreCount n xs + d + s)
  match d with
  | 2 => options2 n xs ok
  | 3 => options3 n xs ok
  | 4 => options4 n xs ok
  | _ => []

def choices5 (n d : ℕ) (xs : List ℕ) := choices n d xs fun m => decide (m = 33)

end RamseyDouble

namespace RamseyDouble
open RamseyMask RamseyPool SimpleGraph Finset

-- Only deficient vertices need to be tested. Missing row positions count as empty.
def gaps (n d : ℕ) (xs : List ℕ) : List (Fin n) :=
  (List.finRange n).filter fun i => decide ((graph n xs).degree i < d)

def meets (n d : ℕ) (xs r : List ℕ) : Bool :=
  (gaps n d xs).all fun i =>
    decide (d ≤ (graph n xs).degree i +
      (univ.filter fun j : Fin d => (r[j.val]?.getD 0).testBit i.val).card)

def sides5 (n d : ℕ) (xs : List ℕ) := (choices5 n d xs).filter (meets n d xs)

end RamseyDouble

/- The right-row enumeration only needs the independence and edge-count
bounds for this single rooted graph. Reuse its bitset tests, ordering,
fixed-arity scans and final degree filter with UpperRows as the premise. -/
namespace RamseyMiddle
open RamseyMask RamseyDouble RamseyPool SimpleGraph
open scoped Classical

variable {n d : ℕ} {xs : List ℕ} {R : Fin d → Finset (Fin n)}

private theorem none_set (m : ℕ) (h : ∀ j, m.testBit j = true → False) : m = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  exact (Bool.eq_false_iff.mpr (h j)).trans (Nat.zero_testBit j).symm

section
variable {P : List (ℕ × ℕ)} {f : Fin d → Fin P.length}
  (ok : check n xs = true) (upper : UpperRows (graph n xs) R)
  (placed : ∀ i, R i = maskSet n (P.get (f i)).2)

include ok upper placed

-- A set of k independent core vertices and t disjoint rows gives k+t
-- independent vertices. The rows are counted by position, even when equal.
private theorem forbidden {k j : ℕ} (u : Fin d)
    (hit : (misses P (tests n xs k) (f u).val).testBit j = true)
    (T : Finset (Fin d)) (large : 5 < k + T.card)
    (allHit : ∀ i ∈ T, (misses P (tests n xs k) (f i).val).testBit j = true) : False := by
  obtain ⟨s, hs, _⟩ := miss_hit (n := n) (i := f u) hit
  have ind := test_sound ok (List.mem_of_getElem? hs)
  have avoid (i : Fin d) (hi : i ∈ T) : Disjoint (maskSet n s) (R i) := by
    obtain ⟨t, ht, ht'⟩ := miss_hit (n := n) (i := f i) (allHit i hi)
    have eq : t = s := Option.some.inj (ht.symm.trans hs)
    rw [placed, ← eq]
    exact ht'
  have bound := upper.valid.2 _ T ind.isClique avoid
  rw [ind.card_eq] at bound
  exact large.not_ge bound

private theorem upper2 {u v : Fin d} (uv : u ≠ v) :
    misses P (tests n xs 4) (f u).val &&&
      misses P (tests n xs 4) (f v).val = 0 := by
  apply none_set
  intro j h
  simp only [Nat.testBit_and, Bool.and_eq_true] at h
  exact forbidden ok upper placed u h.1 {u,v}
    (by rw [show ({u,v} : Finset (Fin d)).card = 2 by simp [uv]]; decide) (by simp [h.1, h.2])

private theorem upper3 {u v y : Fin d} (uv : u ≠ v) (uy : u ≠ y) (vy : v ≠ y) :
    misses P (tests n xs 3) (f u).val &&&
      misses P (tests n xs 3) (f v).val &&&
      misses P (tests n xs 3) (f y).val = 0 := by
  apply none_set
  intro j h
  simp only [Nat.testBit_and, Bool.and_eq_true] at h
  exact forbidden ok upper placed u h.1.1 {u,v,y}
    (by rw [show ({u,v,y} : Finset (Fin d)).card = 3 by simp [uv, uy, vy]]; decide)
    (by simp [h.1.1, h.1.2, h.2])

private theorem upper4 {u v y z : Fin d} (uv : u ≠ v) (uy : u ≠ y) (uz : u ≠ z)
    (vy : v ≠ y) (vz : v ≠ z) (yz : y ≠ z) :
    misses P (tests n xs 2) (f u).val &&&
      misses P (tests n xs 2) (f v).val &&&
      misses P (tests n xs 2) (f y).val &&&
      misses P (tests n xs 2) (f z).val = 0 := by
  apply none_set
  intro j h
  simp only [Nat.testBit_and, Bool.and_eq_true] at h
  exact forbidden ok upper placed u h.1.1.1 {u,v,y,z}
    (by rw [show ({u,v,y,z} : Finset (Fin d)).card = 4 by simp [uv, uy, uz, vy, vz, yz]]; decide)
    (by simp [h.1.1.1, h.1.1.2, h.1.2, h.2])
end

private theorem joint_bit {u v j : ℕ} (hu : u.testBit j = true) (hv : v.testBit j = true) :
    (u &&& v).testBit j = true := by simp [hu,hv]

-- Embed just the right array to use RowWeight's finite-sum identities.
private def slots (R : Fin d → Finset (Fin n)) : Rows n 0 0 d :=
  Sum.elim (fun _ => ∅) (Sum.elim (fun _ => ∅) R)

private theorem fit2 {R : Fin 2 → Finset (Fin n)}
    (ok : check n xs = true) (sorted : Increasing (pool n xs 1 4) R)
    (w : UpperRows (graph n xs) R) {accept : ℕ → Bool}
    (sum : accept (∑ j : Fin 2, (R j).card) = true) :
    ∃ r ∈ options2 n xs accept, ∀ j : Fin 2, R j = maskSet n (r[j.val]?.getD 0) := by
  let P := pool n xs 1 4
  let A := nextRow P (tests n xs 4)
  obtain ⟨f,mono,h⟩ := sorted
  have placed (i) : R i = maskSet n (P.get (f i)).2 := (h i).2
  have entry (i) : R i = maskSet n (bits P (f i).val) := by rw [bits_get,placed]
  change accept (∑ j : Fin 2, ((slots R) (.inr (.inr j))).card) = true at sum
  rw [weight_two (slots R) P f (fun i => (h i).1)] at sum
  have hit (u v : Fin 2) (lt : u < v) : (A (f u).val).testBit (f v).val = true :=
    next_bit (mono lt.le) (upper2 ok w placed lt.ne)
  refine ⟨[bits P (f 0).val, bits P (f 1).val],?_,?_⟩
  · refine List.mem_flatMap.mpr ⟨(f 0).val,List.mem_range.mpr (f 0).isLt,?_⟩
    refine chosenRow (next_bound P (tests n xs 4) (f 0)) (hit 0 1 (by decide)) ?_
    dsimp only [P] at *
    simp only [sum,if_true,List.mem_singleton]
  · intro j
    fin_cases j <;> exact entry _

private theorem fit3 {R : Fin 3 → Finset (Fin n)}
    (ok : check n xs = true) (sorted : Increasing (pool n xs 2 4) R)
    (w : UpperRows (graph n xs) R) {accept : ℕ → Bool}
    (sum : accept (∑ j : Fin 3, (R j).card) = true) :
    ∃ r ∈ options3 n xs accept, ∀ j : Fin 3, R j = maskSet n (r[j.val]?.getD 0) := by
  let P := pool n xs 2 4
  let A := nextRow P (tests n xs 4)
  obtain ⟨f,mono,h⟩ := sorted
  have placed (i) : R i = maskSet n (P.get (f i)).2 := (h i).2
  have entry (i) : R i = maskSet n (bits P (f i).val) := by rw [bits_get,placed]
  change accept (∑ j : Fin 3, ((slots R) (.inr (.inr j))).card) = true at sum
  rw [weight_three (slots R) P f (fun i => (h i).1)] at sum
  have hit (u v : Fin 3) (lt : u < v) : (A (f u).val).testBit (f v).val = true :=
    next_bit (mono lt.le) (upper2 ok w placed lt.ne)
  have h012 := upper3 ok w placed (show (0 : Fin 3) ≠ 1 by decide) (show (0 : Fin 3) ≠ 2 by decide) (show (1 : Fin 3) ≠ 2 by decide)
  refine ⟨[bits P (f 0).val, bits P (f 1).val, bits P (f 2).val],?_,?_⟩
  · refine List.mem_flatMap.mpr ⟨(f 0).val,List.mem_range.mpr (f 0).isLt,?_⟩
    refine chosenRow (next_bound P (tests n xs 4) (f 0)) (hit 0 1 (by decide)) ?_
    refine chosenRow (lt_of_le_of_lt Nat.and_le_left (next_bound P (tests n xs 4) (f 0))) (joint_bit (hit 0 2 (by decide)) (hit 1 2 (by decide))) ?_
    dsimp only [P] at *
    simp only [sum,h012,beq_self_eq_true,Bool.and_true,if_true,List.mem_singleton]
  · intro j
    fin_cases j <;> exact entry _

private theorem fit4 {R : Fin 4 → Finset (Fin n)}
    (ok : check n xs = true) (sorted : Increasing (pool n xs 3 4) R)
    (w : UpperRows (graph n xs) R) {accept : ℕ → Bool}
    (sum : accept (∑ j : Fin 4, (R j).card) = true) :
    ∃ r ∈ options4 n xs accept, ∀ j : Fin 4, R j = maskSet n (r[j.val]?.getD 0) := by
  let P := pool n xs 3 4
  let A := nextRow P (tests n xs 4)
  obtain ⟨f,mono,h⟩ := sorted
  have placed (i) : R i = maskSet n (P.get (f i)).2 := (h i).2
  have entry (i) : R i = maskSet n (bits P (f i).val) := by rw [bits_get,placed]
  change accept (∑ j : Fin 4, ((slots R) (.inr (.inr j))).card) = true at sum
  rw [weight_four (slots R) P f (fun i => (h i).1)] at sum
  have hit (u v : Fin 4) (lt : u < v) : (A (f u).val).testBit (f v).val = true :=
    next_bit (mono lt.le) (upper2 ok w placed lt.ne)
  have h012 := upper3 ok w placed (show (0 : Fin 4) ≠ 1 by decide) (show (0 : Fin 4) ≠ 2 by decide) (show (1 : Fin 4) ≠ 2 by decide)
  have h013 := upper3 ok w placed (show (0 : Fin 4) ≠ 1 by decide) (show (0 : Fin 4) ≠ 3 by decide) (show (1 : Fin 4) ≠ 3 by decide)
  have h023 := upper3 ok w placed (show (0 : Fin 4) ≠ 2 by decide) (show (0 : Fin 4) ≠ 3 by decide) (show (2 : Fin 4) ≠ 3 by decide)
  have h123 := upper3 ok w placed (show (1 : Fin 4) ≠ 2 by decide) (show (1 : Fin 4) ≠ 3 by decide) (show (2 : Fin 4) ≠ 3 by decide)
  have h0123 := upper4 ok w placed (show (0 : Fin 4) ≠ 1 by decide) (show (0 : Fin 4) ≠ 2 by decide) (show (0 : Fin 4) ≠ 3 by decide) (show (1 : Fin 4) ≠ 2 by decide) (show (1 : Fin 4) ≠ 3 by decide) (show (2 : Fin 4) ≠ 3 by decide)
  refine ⟨[bits P (f 0).val, bits P (f 1).val, bits P (f 2).val, bits P (f 3).val],?_,?_⟩
  · refine List.mem_flatMap.mpr ⟨(f 0).val,List.mem_range.mpr (f 0).isLt,?_⟩
    refine chosenRow (next_bound P (tests n xs 4) (f 0)) (hit 0 1 (by decide)) ?_
    refine chosenRow (lt_of_le_of_lt Nat.and_le_left (next_bound P (tests n xs 4) (f 0))) (joint_bit (hit 0 2 (by decide)) (hit 1 2 (by decide))) ?_
    refine chosenRow (lt_of_le_of_lt Nat.and_le_left (lt_of_le_of_lt Nat.and_le_left (next_bound P (tests n xs 4) (f 0)))) (joint_bit (joint_bit (hit 0 3 (by decide)) (hit 1 3 (by decide))) (hit 2 3 (by decide))) ?_
    dsimp only [P] at *
    simp only [sum,h012,h013,h023,h123,h0123,beq_self_eq_true,Bool.and_true,if_true,List.mem_singleton]
  · intro j
    fin_cases j <;> exact entry _

-- Sides5 checks the minimum degree at the old vertices after the independent
-- row search. In particular this is the step that removes the excess quads.
theorem upper_meets {r : List ℕ} (upper : UpperRows (graph n xs) R)
    (fit : ∀ j, R j = maskSet n (r[j.val]?.getD 0)) :
    meets n d xs r = true := by
  apply List.all_eq_true.mpr
  intro x _
  apply decide_eq_true
  have h := (upper.degrees x).1
  simp only [RamseyRoot.hits, fit, mem_maskSet] at h
  exact h

theorem upper_fit (size : d = 2 ∨ d = 3 ∨ d = 4) (ok : check n xs = true)
    (sorted : Increasing (pool n xs (d-1) 4) R) (upper : UpperRows (graph n xs) R) :
    ∃ r ∈ sides5 n d xs, ∀ j, R j = maskSet n (r[j.val]?.getD 0) := by
  have budget := upper.budget
  rw [← coreCount_eq] at budget
  have found : ∃ r ∈ choices5 n d xs, ∀ j, R j = maskSet n (r[j.val]?.getD 0) := by
    rcases size with rfl | rfl | rfl
    · exact fit2 ok sorted upper (accept := fun s => decide (coreCount n xs + 2 + s = 33))
        (decide_eq_true budget)
    · exact fit3 ok sorted upper (accept := fun s => decide (coreCount n xs + 3 + s = 33))
        (decide_eq_true budget)
    · exact fit4 ok sorted upper (accept := fun s => decide (coreCount n xs + 4 + s = 33))
        (decide_eq_true budget)
  obtain ⟨r, hr, fit⟩ := found
  exact ⟨r, List.mem_filter.mpr ⟨hr, upper_meets upper fit⟩, fit⟩

variable {rs perms : List (List ℕ)} {codes : List ℕ}

theorem upper_orbit (size : d = 2 ∨ d = 3 ∨ d = 4) (total : n+d = 15)
    (ok : check n xs = true) (domain : sides5 n d xs = rs)
    (cert : flatOK n d xs rs perms codes (checkBetterRoot n d xs) = true)
    (sorted : Increasing (pool n xs (d-1) 4) R) (upper : UpperRows (graph n xs) R) :
    ∃ s ∈ flatKeep rs codes, Nonempty (flatGraph n d xs s ≃g RamseyRoot.build (graph n xs) R) := by
  have fit := upper_fit size ok sorted upper
  rw [domain] at fit
  have g : graphOK n xs = true := by
    rw [check, Bool.and_eq_true] at ok
    exact ok.1
  have sound : BetterSound n d xs (checkBetterRoot n d xs) :=
    fun _ _ => not_preferred_of_checkBetterRoot total g
  exact flat_upper sound cert upper fit

end RamseyMiddle

namespace RamseyMiddle
open SimpleGraph RamseyDouble RamseyPool RamseyMask RamseySmallCheck
open scoped Classical

/-- A piece carries only a length and the existence of a family covering its
cores. Its parent never has to unfold its concrete rows or recheck scores. -/
def FamilyCovers (n d : ℕ) (seeds : List (List ℕ)) (L : List (SimpleGraph (Fin 16))) : Prop :=
  ∀ xs ∈ seeds, check n xs = true → ∀ R : Fin d → Finset (Fin n),
    Increasing (pool n xs (d-1) 4) R → UpperRows (graph n xs) R →
    ∃ G ∈ L, Nonempty (G ≃g RamseyRoot.build (graph n xs) R)

def UpperPiece (n d : ℕ) (seeds : List (List ℕ)) (m : ℕ) : Prop :=
  ∃ L : List (SimpleGraph (Fin 16)), L.length = m ∧ FamilyCovers n d seeds L

theorem all_take_drop {α : Type} {L : List α} {p : α → Bool} {k : ℕ}
    (first : (L.take k).all p = true) (rest : (L.drop k).all p = true) : L.all p = true := by
  have ok : (L.take k ++ L.drop k).all p = true := by
    rw [List.all_append, first, rest, Bool.and_true]
  simpa only [List.take_append_drop] using ok

variable {n d m k : ℕ} {xs codes : List ℕ} {rs perms X Y : List (List ℕ)}

theorem piece_from_flat (size : d = 2 ∨ d = 3 ∨ d = 4) (total : n + d = 15)
    (domain : sides5 n d xs = rs)
    (cert : flatOK n d xs rs perms codes (checkBetterRoot n d xs) = true)
    (count : (flatKeep rs codes).length = m) : UpperPiece n d [xs] m := by
  let e : Fin 16 ≃ RamseyRoot.Nodes n d := Fintype.equivOfCardEq (by
    simp [RamseyRoot.Nodes, total])
  let F := fun s => (flatGraph n d xs s).comap e
  refine ⟨(flatKeep rs codes).map F, by rw [List.length_map, count], ?_⟩
  intro a mem ok R sorted upper
  have eq : a = xs := List.mem_singleton.mp mem
  subst a
  obtain ⟨s, hs, ⟨p⟩⟩ := upper_orbit size total ok domain cert sorted upper
  exact ⟨F s, List.mem_map.mpr ⟨s, hs, rfl⟩, ⟨(SimpleGraph.Iso.comap e _).trans p⟩⟩

theorem piece_append (left : UpperPiece n d X m) (right : UpperPiece n d Y k) :
    UpperPiece n d (X ++ Y) (m + k) := by
  obtain ⟨A, ha, a⟩ := left
  obtain ⟨B, hb, b⟩ := right
  refine ⟨A ++ B, by rw [List.length_append, ha, hb], ?_⟩
  intro g mem ok R sorted upper
  rcases List.mem_append.mp mem with hm | hm
  · obtain ⟨G, hg, iso⟩ := a g hm ok R sorted upper
    exact ⟨G, List.mem_append_left _ hg, iso⟩
  · obtain ⟨G, hg, iso⟩ := b g hm ok R sorted upper
    exact ⟨G, List.mem_append_right _ hg, iso⟩

end RamseyMiddle

namespace RamseyMiddle
open RamseyDouble RamseyOrbit RamseySmallCheck


def ux12_0 := v12[0]?.getD []
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
def ur12_0 : List (List ℕ) := []
def up12_0 : List (List ℕ) := []
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
def uc12_0 : List ℕ := []

open RamseyPool

private def batch0 (ids : List ℕ) : List (List ℕ) :=
  let n := 12
  let xs := ux12_0
  let accept := fun s => decide (coreCount n xs + 3 + s = 33)
  let P := pool n xs 2 4
  let A := nextRow P (tests n xs 4)
  (ids.flatMap fun i =>
    eachRow (fun j =>
      eachRow (fun k =>
        if accept (wt P i + wt P j + wt P k) &&
          (misses P (tests n xs 3) i &&& misses P (tests n xs 3) j &&& misses P (tests n xs 3) k == 0) then
          [[bits P i, bits P j, bits P k]] else []) P.length (A i &&& A j)) P.length (A i)).filter (meets n 3 xs)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
private theorem batch0_join {L : List ℕ} (k : ℕ)
    (first : batch0 (L.take k) = []) (rest : batch0 (L.drop k) = []) : batch0 L = [] := by
  have add (x y : List ℕ) : batch0 (x ++ y) = batch0 x ++ batch0 y := by
    simp only [batch0, List.flatMap_append, List.filter_append]
  rw [← List.take_append_drop k L, add, first, rest, List.nil_append]

private def ids0 := List.range (pool 12 ux12_0 2 4).length
private def ids1 := ids0.drop 34
private def ids2 := ids1.drop 19
private def ids3 := ids2.drop 27
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
private theorem empty0 : batch0 (ids0.take 34) = [] := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
private theorem empty1 : batch0 (ids1.take 19) = [] := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
private theorem empty2 : batch0 (ids2.take 27) = [] := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
private theorem empty3 : batch0 ids3 = [] := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem domain12_0 : sides5 12 3 ux12_0 = ur12_0 :=
  batch0_join (L := ids0) 34 empty0
    (batch0_join (L := ids1) 19 empty1 (batch0_join (L := ids2) 27 empty2 empty3))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem cert12_0 :
    flatOK 12 3 ux12_0 ur12_0 up12_0 uc12_0 (checkBetterRoot 12 3 ux12_0) = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem piece12_0 : UpperPiece 12 3 [ux12_0] 0 :=
  piece_from_flat (by decide) (by decide) domain12_0 cert12_0 (by decide +kernel)

def ux12_1 := v12[1]?.getD []
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
def ur12_1 : List (List ℕ) := [[40,82,1548],[82,424,520],[82,392,2568],[82,296,524],[82,264,2572],[82,168,1544],[140,1298,2064],[140,1296,2128],[140,1042,2096],[140,1040,2160],[168,592,1544],[392,530,2568],[416,592,1544],[416,576,1545],[416,530,2568],[416,521,578],[416,520,594],[416,514,2569],[529,1410,2176],[529,1408,2240],[529,1154,2208],[529,1152,2272],[1040,1164,2144],[1041,1156,2144],[1152,1553,2144],[1160,1552,2144],[1282,2184,2576],[1282,2176,2577],[1282,2065,2180],[1282,2064,2188]]
def up12_1 : List (List ℕ) := [[0,1,2,3,4,5,6,7,8,9,10,11],[0,6,2,3,4,8,1,7,5,9,11,10],[2,5,0,9,7,1,8,4,6,3,11,10],[2,8,0,9,7,6,5,4,1,3,10,11]]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
def uc12_1 : List ℕ := [12,11,142,11,24,12,239,215,10,10,0,262,154,36,148,101,53,30,245,226,221,250,10,4,562,0,626,560,578,554]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem domain12_1 : sides5 12 3 ux12_1 = ur12_1 := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem cert12_1 :
    flatOK 12 3 ux12_1 ur12_1 up12_1 uc12_1 (checkBetterRoot 12 3 ux12_1) = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem piece12_1 : UpperPiece 12 3 [ux12_1] 2 :=
  piece_from_flat (by decide) (by decide) domain12_1 cert12_1 (by decide +kernel)

def ux12_2 := v12[2]?.getD []
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
def ur12_2 : List (List ℕ) := []
def up12_2 : List (List ℕ) := []
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
def uc12_2 : List ℕ := []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem domain12_2 : sides5 12 3 ux12_2 = ur12_2 := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem cert12_2 :
    flatOK 12 3 ux12_2 ur12_2 up12_2 uc12_2 (checkBetterRoot 12 3 ux12_2) = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem piece12_2 : UpperPiece 12 3 [ux12_2] 0 :=
  piece_from_flat (by decide) (by decide) domain12_2 cert12_2 (by decide +kernel)

def ux12_3 := v12[3]?.getD []
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
def ur12_3 : List (List ℕ) := [[82,1548,2312],[82,1548,2184],[82,1548,2088],[82,1548,2057],[82,1545,2184],[82,1544,2440],[82,1544,2216],[82,780,2088],[82,776,2216],[82,524,2216],[82,524,2089],[82,521,2216],[140,1616,2320],[140,1552,2322],[140,1136,2320],[140,1104,2322],[140,1104,2321],[140,1072,2322],[140,1041,2322],[140,786,1072],[140,784,1136],[140,274,1136],[140,274,1073],[140,273,1136],[265,1616,2240],[265,1604,2240],[265,1604,2144],[265,1604,2128],[265,1604,2114],[265,1600,2272],[265,1600,2242],[265,592,2272],[265,582,2144],[265,580,2272],[265,580,2160],[265,578,2272],[272,1136,1164],[272,396,1248],[272,396,1136],[273,396,1120],[273,390,1120],[273,388,1248],[273,388,1136],[274,1072,1164],[274,396,1120],[274,396,1072],[384,1248,1553],[384,785,1248],[384,785,1136],[386,1184,1553],[386,785,1184],[386,785,1120],[386,529,1248],[386,529,1192],[388,1120,2321],[388,785,1120],[388,529,1248],[390,529,1184],[392,786,1120],[392,785,1120],[392,784,1248],[392,784,1136],[392,529,1248],[396,1120,2320]] ++
  [[396,1104,2320],[396,1040,2322],[396,784,1120],[520,2130,2216],[520,594,2272],[520,594,2216],[521,594,2208],[521,582,2208],[521,578,2272],[521,578,2216],[524,2088,2130],[524,594,2208],[524,594,2088],[529,1248,2432],[529,1220,2432],[529,1216,2440],[529,1216,2434],[529,1184,2434],[529,1160,2434],[529,1156,2434],[576,2272,2313],[576,777,2272],[576,777,2216],[578,1545,2208],[578,777,2208],[580,2144,2313],[580,777,2208],[580,777,2144],[592,780,2208],[592,777,2208],[592,776,2272],[592,776,2216],[594,1548,2056],[594,1544,2208],[594,1544,2184],[594,776,2208],[776,1616,2208],[777,1604,2112],[777,1600,2240],[777,1600,2208],[784,1120,2440],[785,1216,2432],[785,1152,2434],[785,1120,2432],[1040,1164,2434],[1040,1164,2322],[1041,1220,2306],[1041,1164,2306],[1041,1156,2434],[1041,1156,2322],[1072,1164,2306],[1073,1156,2306],[1104,1164,2320],[1104,1164,2306],[1152,1553,2434],[1152,1553,2322],[1156,1553,2306],[1160,1616,2306],[1160,1553,2306],[1160,1552,2434],[1160,1552,2322],[1164,1552,2306],[1184,1553,2306],[1192,1552,2306]] ++
  [[1216,1553,2432],[1216,1553,2306],[1540,2240,2313],[1540,2160,2312],[1540,2144,2313],[1540,2130,2312],[1540,2130,2184],[1540,2128,2440],[1540,2128,2313],[1540,2114,2313],[1540,2089,2114],[1540,2088,2130],[1540,2057,2242],[1540,2057,2130],[1544,2130,2184],[1548,2128,2312],[1548,2112,2313],[1548,2057,2114],[1548,2056,2130],[1600,2240,2313],[1604,2128,2312],[1604,2112,2313],[1604,2057,2114],[1604,2056,2130]]
def up12_3 : List (List ℕ) := [[0,1,2,3,4,5,6,7,8,9,10,11],[0,2,1,4,3,5,7,6,9,8,11,10],[1,0,5,6,8,2,3,10,4,11,7,9],[1,5,0,8,6,2,10,3,11,4,9,7],[2,0,5,7,9,1,4,11,3,10,6,8],[2,5,0,9,7,1,11,4,10,3,8,6],[5,1,2,10,11,0,8,9,6,7,3,4],[5,2,1,11,10,0,9,8,7,6,4,3]]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
def uc12_3 : List ℕ := [0,0,0,8,0,0,0,0,0,0,0,0,263,23,311,71,215,119,167,358,406,454,502,550,269,317,461,413,557,77,221,29,509,125,365,173,1804,0,0,475,523,10,0,1996,571,2045,2362,0,0,2076,2029,189,134,374,380,141,182,518,237,93,0,0,38,428] ++
  [2960,2336,333,1811,1798,1846,481,529,1990,2038,2002,577,2051,82,226,274,322,466,418,562,2356,2278,2326,387,147,2070,195,2023,243,99,2902,2950,2343,435,2967,339,289,1833,2936,49,282,2943,1838,42,2350,2285,393,153,2064,2016,201,537,2909,57,1870,1822,487,295,343,2976,2928,103,583,247] ++
  [2989,439,442,250,586,106,58,298,346,490,539,203,395,155,2917,2925,1820,2013,2292,2980,2973,1868,2061,2348]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem domain12_3 : sides5 12 3 ux12_3 = ur12_3 := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem cert12_3 :
    flatOK 12 3 ux12_3 ur12_3 up12_3 uc12_3 (checkBetterRoot 12 3 ux12_3) = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem piece12_3 : UpperPiece 12 3 [ux12_3] 18 :=
  piece_from_flat (by decide) (by decide) domain12_3 cert12_3 (by decide +kernel)

def ux12_4 := v12[4]?.getD []
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
def ur12_4 : List (List ℕ) := [[48,262,1192],[112,262,1064],[160,1794,2320],[224,1794,2304],[224,1792,2308],[224,770,2312],[224,768,2316],[257,1696,2240],[258,1696,2208],[258,1696,2088],[260,1568,2272],[262,1696,2080],[262,1568,2208],[262,1568,2144],[262,1184,2096],[262,1056,2160],[273,1666,2176],[273,1664,2240],[273,1664,2180],[273,642,2184],[273,640,2188],[640,785,2060],[672,1794,2304],[672,784,2060],[672,770,2312],[672,770,2060],[704,769,2060],[736,768,2060],[770,1696,2056],[1028,1569,2128],[1030,1057,2128],[1056,1286,2128],[1184,1794,2064],[1184,1792,2128],[1184,1282,2128],[1184,1282,2096],[1280,1696,2144],[1280,1696,2128],[1281,1696,2112],[1282,1696,2080],[1284,1568,2144],[1284,1568,2128],[1536,2272,2308],[1538,2272,2304],[1538,2240,2305],[1538,2208,2320],[1538,2176,2321],[1664,2272,2304],[1664,2240,2305],[1696,1792,2112]]
def up12_4 : List (List ℕ) := [[0,1,2,3,4,5,6,7,8,9,10,11],[3,6,4,0,2,10,1,9,11,7,5,8]]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
def uc12_4 : List ℕ := [10,8,0,0,0,11,11,13,0,13,0,15,0,8,10,8,6,0,6,6,6,265,0,241,0,229,253,217,111,23,35,205,145,169,181,0,0,159,135,459,446,195,46,58,82,70,94,286,310,121]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem domain12_4 : sides5 12 3 ux12_4 = ur12_4 := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem cert12_4 :
    flatOK 12 3 ux12_4 ur12_4 up12_4 uc12_4 (checkBetterRoot 12 3 ux12_4) = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem piece12_4 : UpperPiece 12 3 [ux12_4] 11 :=
  piece_from_flat (by decide) (by decide) domain12_4 cert12_4 (by decide +kernel)

def ux12_5 := v12[5]?.getD []
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
def ur12_5 : List (List ℕ) := [[96,1792,2308],[258,1184,2088],[1184,1282,2056],[1536,2144,2308]]
def up12_5 : List (List ℕ) := [[0,1,2,3,4,5,6,7,8,9,10,11],[0,6,7,9,4,8,1,2,5,3,11,10],[4,3,2,1,0,10,9,7,11,6,5,8],[4,9,7,6,0,11,3,2,10,1,8,5]]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
def uc12_5 : List ℕ := [13,23,39,28]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem domain12_5 : sides5 12 3 ux12_5 = ur12_5 := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem cert12_5 :
    flatOK 12 3 ux12_5 ur12_5 up12_5 uc12_5 (checkBetterRoot 12 3 ux12_5) = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem piece12_5 : UpperPiece 12 3 [ux12_5] 0 :=
  piece_from_flat (by decide) (by decide) domain12_5 cert12_5 (by decide +kernel)

def ux12_6 := v12[6]?.getD []
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
def ur12_6 : List (List ℕ) := []
def up12_6 : List (List ℕ) := []
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
def uc12_6 : List ℕ := []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem domain12_6 : sides5 12 3 ux12_6 = ur12_6 := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem cert12_6 :
    flatOK 12 3 ux12_6 ur12_6 up12_6 uc12_6 (checkBetterRoot 12 3 ux12_6) = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem piece12_6 : UpperPiece 12 3 [ux12_6] 0 :=
  piece_from_flat (by decide) (by decide) domain12_6 cert12_6 (by decide +kernel)

def ux12_7 := v12[7]?.getD []
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
def ur12_7 : List (List ℕ) := []
def up12_7 : List (List ℕ) := []
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
def uc12_7 : List ℕ := []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem domain12_7 : sides5 12 3 ux12_7 = ur12_7 := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem cert12_7 :
    flatOK 12 3 ux12_7 ur12_7 up12_7 uc12_7 (checkBetterRoot 12 3 ux12_7) = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem piece12_7 : UpperPiece 12 3 [ux12_7] 0 :=
  piece_from_flat (by decide) (by decide) domain12_7 cert12_7 (by decide +kernel)

def ux12_8 := v12[8]?.getD []
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
def ur12_8 : List (List ℕ) := []
def up12_8 : List (List ℕ) := []
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
def uc12_8 : List ℕ := []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem domain12_8 : sides5 12 3 ux12_8 = ur12_8 := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem cert12_8 :
    flatOK 12 3 ux12_8 ur12_8 up12_8 uc12_8 (checkBetterRoot 12 3 ux12_8) = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem piece12_8 : UpperPiece 12 3 [ux12_8] 0 :=
  piece_from_flat (by decide) (by decide) domain12_8 cert12_8 (by decide +kernel)

def ux12_9 := v12[9]?.getD []
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
def ur12_9 : List (List ℕ) := []
def up12_9 : List (List ℕ) := []
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
def uc12_9 : List ℕ := []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem domain12_9 : sides5 12 3 ux12_9 = ur12_9 := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem cert12_9 :
    flatOK 12 3 ux12_9 ur12_9 up12_9 uc12_9 (checkBetterRoot 12 3 ux12_9) = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem piece12_9 : UpperPiece 12 3 [ux12_9] 0 :=
  piece_from_flat (by decide) (by decide) domain12_9 cert12_9 (by decide +kernel)

def ux12_10 := v12[10]?.getD []
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
def ur12_10 : List (List ℕ) := []
def up12_10 : List (List ℕ) := []
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
def uc12_10 : List ℕ := []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem domain12_10 : sides5 12 3 ux12_10 = ur12_10 := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem cert12_10 :
    flatOK 12 3 ux12_10 ur12_10 up12_10 uc12_10 (checkBetterRoot 12 3 ux12_10) = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem piece12_10 : UpperPiece 12 3 [ux12_10] 0 :=
  piece_from_flat (by decide) (by decide) domain12_10 cert12_10 (by decide +kernel)

def ux12_11 := v12[11]?.getD []
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
def ur12_11 : List (List ℕ) := []
def up12_11 : List (List ℕ) := []
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
def uc12_11 : List ℕ := []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem domain12_11 : sides5 12 3 ux12_11 = ur12_11 := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem cert12_11 :
    flatOK 12 3 ux12_11 ur12_11 up12_11 uc12_11 (checkBetterRoot 12 3 ux12_11) = true := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem piece12_11 : UpperPiece 12 3 [ux12_11] 0 :=
  piece_from_flat (by decide) (by decide) domain12_11 cert12_11 (by decide +kernel)

end RamseyMiddle

namespace RamseyMiddle
open RamseyDouble RamseyOrbit RamseySmallCheck


set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem upper12 : UpperPiece 12 3 v12 31 := by
  rw [show v12 = [ux12_0,ux12_1,ux12_2,ux12_3,ux12_4,ux12_5,ux12_6,ux12_7,ux12_8,ux12_9,ux12_10,ux12_11] by decide +kernel]
  exact (piece_append (piece_append (piece_append piece12_0
      (piece_append piece12_1
      piece12_2))
      (piece_append piece12_3
      (piece_append piece12_4
      piece12_5)))
      (piece_append (piece_append piece12_6
      (piece_append piece12_7
      piece12_8))
      (piece_append piece12_9
      (piece_append piece12_10
      piece12_11))))

end RamseyMiddle

namespace RamseyUpper23
open SimpleGraph Finset RamseyRoot RamseyMask RamseyMiddle RamseySmallCheck
open scoped Classical

private theorem found (i : Fin 12) :
    ∃ xs ∈ v12, RamseyDirect.A i = graph 12 xs := by
  have eq : RamseyDirect.A i = graph 12 (v12[i.val]?.getD []) := by
    fin_cases i <;> rfl
  have h : i.val < v12.length := i.isLt
  rw [List.getElem?_eq_getElem h] at eq
  exact ⟨_, List.getElem_mem h, eq⟩

theorem upper :
    ∃ A : Fin 31 → SimpleGraph (Fin 16),
      ∀ (G : SimpleGraph (Fin 16)) [DecidableRel G.Adj],
        G.CliqueFree 3 → Gᶜ.CliqueFree 6 → G.edgeFinset.card = 33 → G.minDegree = 3 →
        ∃ i, Nonempty (A i ≃g G) := by
  obtain ⟨L, len, cover⟩ := upper12
  let A := fun i : Fin 31 => L.get (i.cast len.symm)
  refine ⟨A, ?_⟩
  intro G _ tri small edges low
  obtain ⟨v, best⟩ := exists_preferred G
  have deg : G.degree v = 3 := by
    obtain ⟨w, hw⟩ := G.exists_minimal_degree_vertex
    exact le_antisymm ((best.1 w).trans (hw.symm.trans low).le)
      (low.ge.trans (G.minDegree_le_degree v))
  obtain ⟨i, hi⟩ := reconstruct_at (d := 3) RamseyDirect.A RamseyDirect12.cover12
    G rfl tri small v deg
  obtain ⟨xs, hx, eq⟩ := found i
  rw [eq] at hi
  obtain ⟨R, e, root, valid⟩ := hi
  have ok := List.all_eq_true.mp RamseyPool.core12.1 xs hx
  have gr : graphOK 12 xs = true := by
    have h := ok
    rw [RamseyPool.check, Bool.and_eq_true] at h
    exact h.1
  have rows := upper_rows e valid tri small edges (by rw [root, deg]) (by rwa [root])
  obtain ⟨π, sorted⟩ := sort_upper gr rows
  let f := (permuteIso (graph 12 xs) R π).trans e
  have center : f none = v := root
  have sortedRows := upper_rows f (admissible_permute valid π) tri small edges
    (by rw [center, deg]) (by rwa [center])
  obtain ⟨D, mem, ⟨g⟩⟩ := cover xs hx ok (R ∘ π) sorted sortedRows
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp mem
  refine ⟨j.cast len, ?_⟩
  change Nonempty (L.get j ≃g G)
  rw [hj]
  exact ⟨g.trans f⟩

end RamseyUpper23

end Census23

namespace Blocked23
namespace Claim
open SimpleGraph
open scoped Classical

def H1 : Prop :=
  let tag := fun G : SimpleGraph (Fin 16) =>
    let A := fun u v => if G.Adj u v then (1 : ℕ) else 0
    let B := fun u v => ∑ x, A u x * A x v
    ∑ u, (∑ v, (2 : ℕ) ^ (B u v + (∑ x, B u x * A x v))) ^ 2
  ∃ B : Fin 31 → SimpleGraph (Fin 16),
    (∀ i, (500626440 ≤ tag (B i) ∧ tag (B i) < 9935073857) ∧
      ((B i).CliqueFree 3 ∧ (B i)ᶜ.CliqueFree 6 ∧
        (B i).edgeFinset.card = 33 ∧ (B i).minDegree = 3) ∧
      ∀ (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj],
        G.CliqueFree 3 → Gᶜ.CliqueFree 7 → G.IsRegularOfDegree 6 →
        ∀ x, (∀ u v, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 3) →
          ¬ Nonempty ((B i) ≃g G.induce (Gᶜ.neighborSet x))) ∧
    ∀ i j, i ≠ j → ¬ Nonempty (B i ≃g B j)

end Claim

/- Construct an ordered family of nonisomorphic 16-vertex graphs.
For each core, verify the graph constraints and its walk invariant.
Rule out extensions by a pair or path violating a capacity constraint,
or by a complete search of the six independent rows with a checked
obstruction at every terminal. Graph data from Brendan McKay,
https://users.cecs.anu.edu.au/~bdm/data/ramsey.html. -/

/- Removing a vertex and its neighbourhood leaves a smaller Ramsey graph.
This also reconstructs the entire labelled extension, including repeated rows. -/
namespace RamseyRoot
open SimpleGraph Finset
open scoped Classical

variable {V I : Type} [Fintype V] {n d k : ℕ}

abbrev Nodes (n d : ℕ) := Option (Fin n ⊕ Fin d)

def build (A : SimpleGraph (Fin n)) (R : Fin d → Finset (Fin n)) : SimpleGraph (Nodes n d) where
  Adj
    | some (.inl x), some (.inl y) => A.Adj x y
    | some (.inl x), some (.inr i) => x ∈ R i
    | some (.inr i), some (.inl x) => x ∈ R i
    | none, some (.inr _) => True
    | some (.inr _), none => True
    | _, _ => False
  symm := by
    constructor
    rintro (_ | (x | i)) (_ | (y | j)) h <;> first | exact h | exact SimpleGraph.Adj.symm h
  loopless := by
    constructor
    rintro (_ | (x | i)) h
    · exact h
    · exact A.loopless.irrefl x h
    · exact h

def admissible (A : SimpleGraph (Fin n)) (R : Fin d → Finset (Fin n)) (k : ℕ) : Prop :=
  (∀ i, Aᶜ.IsClique (R i)) ∧
  ∀ (S : Finset (Fin n)) (T : Finset (Fin d)), Aᶜ.IsClique S →
    (∀ i ∈ T, Disjoint S (R i)) → S.card + T.card ≤ k

theorem necessary (A : SimpleGraph (Fin n)) (R : Fin d → Finset (Fin n))
    (tri : (build A R).CliqueFree 3) (small : (build A R)ᶜ.CliqueFree (k+1)) :
    admissible A R k := by
  let p : Fin n ↪ Nodes n d := ⟨fun x => some (.inl x), by intro x y; simp⟩
  let q : Fin d ↪ Nodes n d := ⟨fun i => some (.inr i), by intro x y; simp⟩
  constructor
  · intro i x hx y hy hxy
    exact ⟨hxy, fun edge => tri {q i, p x, p y} (is3Clique_triple_iff.mpr ⟨hx, hy, edge⟩)⟩
  intro S T hS misses
  have apart : Disjoint (S.map p) (T.map q) := by
    apply Finset.disjoint_left.mpr
    intro z hz ht
    obtain ⟨x, _, rfl⟩ := mem_map.mp hz
    obtain ⟨i, _, hi⟩ := mem_map.mp ht
    change some (Sum.inr i : Fin n ⊕ Fin d) = some (.inl x) at hi
    simp at hi
  have ind : (build A R)ᶜ.IsClique (S.map p ∪ T.map q : Finset (Nodes n d)) := by
    intro x hx y hy hxy
    refine ⟨hxy, ?_⟩
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
      exact (hS hu hv (fun h => hxy (congrArg p h))).2
    · obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hy
      exact Finset.disjoint_left.mp (misses i hi) hu
    · obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hy
      exact Finset.disjoint_left.mp (misses i hi) hu
    · obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      obtain ⟨j, _, rfl⟩ := mem_map.mp hy
      exact id
  have size : (S.map p ∪ T.map q).card = S.card + T.card := by
    rw [Finset.card_union_of_disjoint apart, card_map, card_map]
  by_contra! lt
  exact small.mono (show k+1 ≤ (S.map p ∪ T.map q).card by omega) _ ⟨ind, rfl⟩
end RamseyRoot

namespace RamseyRoot
open SimpleGraph Finset
open scoped Classical

variable {n d : ℕ} (A : SimpleGraph (Fin n)) (R : Fin d → Finset (Fin n))

def old : Fin n ↪ Nodes n d := ⟨fun x => some (.inl x), by intro x y; simp⟩
def row : Fin d ↪ Nodes n d := ⟨fun i => some (.inr i), by intro x y; simp⟩

theorem row_degree [DecidableRel (build A R).Adj] (i : Fin d) :
    (build A R).degree (row i) = (R i).card + 1 := by
  have eq : (build A R).neighborFinset (row i) = insert none ((R i).map old) := by
    ext x
    rw [mem_neighborFinset, mem_insert, mem_map]
    rcases x with _ | (x | j)
    · exact iff_of_true trivial (Or.inl rfl)
    · change x ∈ R i ↔ some (Sum.inl x : Fin n ⊕ Fin d) = none ∨
        ∃ y ∈ R i, some (Sum.inl y : Fin n ⊕ Fin d) = some (.inl x)
      simp
    · change False ↔ some (Sum.inr j : Fin n ⊕ Fin d) = none ∨
        ∃ y ∈ R i, some (Sum.inl y : Fin n ⊕ Fin d) = some (.inr j)
      simp
  have fresh : (none : Nodes n d) ∉ (R i).map old := by
    intro h
    obtain ⟨x, _, hx⟩ := mem_map.mp h
    change some (Sum.inl x : Fin n ⊕ Fin d) = none at hx
    simp at hx
  rw [← card_neighborFinset_eq_degree, eq, card_insert_of_notMem fresh, card_map]

def hits (x : Fin n) := univ.filter fun j => x ∈ R j

theorem old_degree [DecidableRel (build A R).Adj] [DecidableRel A.Adj] (x : Fin n) :
    (build A R).degree (old x) = A.degree x + (hits R x).card := by
  have eq : (build A R).neighborFinset (old x) =
      (A.neighborFinset x).map old ∪ (hits R x).map row := by
    ext y
    rw [mem_neighborFinset, mem_union, mem_map, mem_map]
    rcases y with _ | (y | j)
    · change False ↔ (∃ z ∈ A.neighborFinset x, some (Sum.inl z : Fin n ⊕ Fin d) = none) ∨
        ∃ r ∈ hits R x, some (Sum.inr r : Fin n ⊕ Fin d) = none
      simp
    · change A.Adj x y ↔ (∃ z ∈ A.neighborFinset x, some (Sum.inl z : Fin n ⊕ Fin d) = some (.inl y)) ∨
        ∃ r ∈ hits R x, some (Sum.inr r : Fin n ⊕ Fin d) = some (.inl y)
      simp
    · change x ∈ R j ↔ (∃ z ∈ A.neighborFinset x, some (Sum.inl z : Fin n ⊕ Fin d) = some (.inr j)) ∨
        ∃ r ∈ hits R x, some (Sum.inr r : Fin n ⊕ Fin d) = some (.inr j)
      simp [hits]
  have apart : Disjoint ((A.neighborFinset x).map old) ((hits R x).map row : Finset (Nodes n d)) := by
    apply Finset.disjoint_left.mpr
    intro z hz ht
    obtain ⟨y, _, rfl⟩ := mem_map.mp hz
    obtain ⟨j, _, hj⟩ := mem_map.mp ht
    change some (Sum.inr j : Fin n ⊕ Fin d) = some (.inl y) at hj
    simp at hj
  rw [← card_neighborFinset_eq_degree, eq, card_union_of_disjoint apart, card_map, card_map,
    card_neighborFinset_eq_degree]
end RamseyRoot

namespace RamseySix
open SimpleGraph Finset RamseyRoot

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {a : ℕ}

def Cap (G : SimpleGraph V) [DecidableRel G.Adj] (a : ℕ) : Prop :=
  ∀ x y, x ≠ y → (G.neighborFinset x ∩ G.neighborFinset y).card ≤ a

theorem cap_transfer {G : SimpleGraph V} {F : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel F.Adj] (e : G ≃g F) (cap : Cap G a) : Cap F a := by
  intro x y ne
  let S := F.neighborFinset x ∩ F.neighborFinset y
  have sub : S.map e.symm.toEquiv.toEmbedding ⊆
      G.neighborFinset (e.symm x) ∩ G.neighborFinset (e.symm y) := by
    intro z hz
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hz
    simp only [S, mem_inter, mem_neighborFinset] at hv ⊢
    exact ⟨e.symm.map_adj_iff.mpr hv.1, e.symm.map_adj_iff.mpr hv.2⟩
  have le := (card_le_card sub).trans
    (cap _ _ (fun eq => ne (e.symm.injective eq)))
  rw [card_map] at le
  exact le

variable {H : SimpleGraph (Fin 16)} {U : Fin 6 → Finset (Fin 16)}
    [DecidableRel (build H U).Adj]

-- S counts core witnesses. T adds any witnesses among the six rows and root.
private theorem count_common (cap : Cap (build H U) a) (x y : Nodes 16 6) (ne : x ≠ y)
    (S : Finset (Fin 16)) (T : Finset (Nodes 16 6))
    (hs : ∀ v ∈ S, (build H U).Adj x (old v) ∧ (build H U).Adj y (old v))
    (off : ∀ v : Fin 16, old v ∉ T)
    (ht : ∀ z ∈ T, (build H U).Adj x z ∧ (build H U).Adj y z) :
    S.card + T.card ≤ a := by
  have apart : Disjoint (S.map old) T := by
    apply Finset.disjoint_left.mpr
    intro z hz
    obtain ⟨v, _, rfl⟩ := mem_map.mp hz
    exact off v
  have sub : S.map old ∪ T ⊆
      (build H U).neighborFinset x ∩ (build H U).neighborFinset y := by
    intro z hz
    rw [mem_inter, mem_neighborFinset, mem_neighborFinset]
    rcases mem_union.mp hz with hz | hz
    · obtain ⟨v, hv, rfl⟩ := mem_map.mp hz
      exact hs v hv
    · exact ht z hz
  have le := (card_le_card sub).trans (cap x y ne)
  rwa [card_union_of_disjoint apart, card_map] at le

theorem row_overlap (cap : Cap (build H U) a) (i j : Fin 6) (ne : i ≠ j) :
    (U i ∩ U j).card < a := by
  have h := count_common cap (row i) (row j) (by simpa [row] using ne)
    (U i ∩ U j) {none} (fun _ hv => mem_inter.mp hv) (by simp [old])
    (by intro z hz; obtain rfl := mem_singleton.mp hz; exact ⟨True.intro, True.intro⟩)
  rw [card_singleton] at h
  exact h

theorem row_neighbor [DecidableRel H.Adj] (cap : Cap (build H U) a)
    (i : Fin 6) (v : Fin 16) : (U i ∩ H.neighborFinset v).card ≤ a := by
  have h := count_common cap (row i) (old v) (by change some (Sum.inr i : Fin 16 ⊕ Fin 6) ≠ some (Sum.inl v); simp)
    (U i ∩ H.neighborFinset v) ∅ (fun z hz =>
      ⟨(mem_inter.mp hz).1, (H.mem_neighborFinset v z).mp (mem_inter.mp hz).2⟩)
    (by simp) (by simp)
  simpa only [card_empty, Nat.add_zero] using h

theorem within_row [DecidableRel H.Adj] (cap : Cap (build H U) a)
    (i : Fin 6) (u v : Fin 16) (ne : u ≠ v) (hu : u ∈ U i) (hv : v ∈ U i) :
    (H.neighborFinset u ∩ H.neighborFinset v).card < a := by
  have h := count_common cap (old u) (old v) (by simpa [old] using ne)
    (H.neighborFinset u ∩ H.neighborFinset v) {row i}
    (fun z hz => ⟨(H.mem_neighborFinset u z).mp (mem_inter.mp hz).1,
      (H.mem_neighborFinset v z).mp (mem_inter.mp hz).2⟩)
    (by intro w; change some (Sum.inl w : Fin 16 ⊕ Fin 6) ∉ ({some (.inr i)} : Finset (Nodes 16 6)); simp) (by
      intro z hz
      obtain rfl := mem_singleton.mp hz
      exact ⟨hu, hv⟩)
  rw [card_singleton] at h
  exact h

theorem rows_injective (cap : Cap (build H U) a) (sizes : ∀ i, (U i).card = 5)
    (ha : a ≤ 4) : Function.Injective U := by
  intro i j eq
  by_contra ne
  have h := row_overlap cap i j ne
  rw [eq, inter_self, sizes] at h
  omega

end RamseySix

namespace RamseySix
open SimpleGraph Finset RamseyRoot

/-- Conditions on the fifteen vertices alone. Each violation has a witness
consisting of a pair or a two-step walk in H. -/
structure Capacity (H : SimpleGraph (Fin 16)) [DecidableRel H.Adj] (a : ℕ) : Prop where
  common : Cap H a
  edge : ∀ {u v}, H.Adj u v → (6 - H.degree u) + (6 - H.degree v) ≤ 6
  two_step : ∀ {u z v}, u ≠ v → H.Adj u z → H.Adj z v →
    (6 - H.degree u) + (6 - H.degree v) + (6 - H.degree z) +
      (H.neighborFinset u ∩ H.neighborFinset v).card ≤ 6 + a

variable {H : SimpleGraph (Fin 16)} [DecidableRel H.Adj]
    {U : Fin 6 → Finset (Fin 16)} {a : ℕ} {u v z : Fin 16}

/-- Common neighbours in H and common rows are disjoint witnesses in the full graph. -/
theorem common_capacity [DecidableRel (build H U).Adj] (cap : Cap (build H U) a)
    (ne : u ≠ v) :
    (H.neighborFinset u ∩ H.neighborFinset v).card + (hits U u ∩ hits U v).card ≤ a := by
  let S := H.neighborFinset u ∩ H.neighborFinset v
  let T := hits U u ∩ hits U v
  have apart : Disjoint (S.map old) (T.map row : Finset (Nodes 16 6)) := by
    apply Finset.disjoint_left.mpr
    intro w hw ht
    obtain ⟨x, _, rfl⟩ := mem_map.mp hw
    obtain ⟨i, _, hi⟩ := mem_map.mp ht
    change some (Sum.inr i : Fin 16 ⊕ Fin 6) = some (.inl x) at hi
    simp at hi
  have sub : S.map old ∪ T.map row ⊆
      (build H U).neighborFinset (old u) ∩ (build H U).neighborFinset (old v) := by
    intro w hw
    rw [mem_inter, mem_neighborFinset, mem_neighborFinset]
    rcases mem_union.mp hw with hs | ht
    · obtain ⟨x, hx, rfl⟩ := mem_map.mp hs
      exact ⟨(H.mem_neighborFinset u x).mp (mem_inter.mp hx).1,
        (H.mem_neighborFinset v x).mp (mem_inter.mp hx).2⟩
    · obtain ⟨i, hi, rfl⟩ := mem_map.mp ht
      simp only [T, hits, mem_inter, mem_filter, mem_univ, true_and] at hi
      exact ⟨hi.1,hi.2⟩
  have le := (card_le_card sub).trans (cap (old u) (old v) (by simpa [old] using ne))
  rwa [card_union_of_disjoint apart, card_map, card_map] at le

omit [DecidableRel H.Adj] in
theorem disjoint_hits (free : ∀ i, Hᶜ.IsClique (U i)) (uv : H.Adj u v) :
    Disjoint (hits U u) (hits U v) := by
  apply Finset.disjoint_left.mpr
  intro i hu hv
  unfold hits at hu hv
  exact (free i (mem_filter.mp hu).2 (mem_filter.mp hv).2 uv.ne).2 uv

theorem edge_capacity (free : ∀ i, Hᶜ.IsClique (U i))
    (cols : ∀ x, H.degree x + (hits U x).card = 6) (uv : H.Adj u v) :
    (6 - H.degree u) + (6 - H.degree v) ≤ 6 := by
  have bound := Finset.card_le_univ (hits U u ∪ hits U v)
  rw [card_union_of_disjoint (disjoint_hits free uv), Fintype.card_fin] at bound
  have du := cols u
  have dv := cols v
  omega

/-- In the equality case each row contains exactly one endpoint,
with uniqueness supplied by disjoint_hits. -/
theorem tight_edge (free : ∀ i, Hᶜ.IsClique (U i))
    (cols : ∀ x, H.degree x + (hits U x).card = 6) (uv : H.Adj u v)
    (tight : (6 - H.degree u) + (6 - H.degree v) = 6) (i : Fin 6) :
    u ∈ U i ∨ v ∈ U i := by
  have full : hits U u ∪ hits U v = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ, Fintype.card_fin, card_union_of_disjoint (disjoint_hits free uv)]
    have du := cols u
    have dv := cols v
    omega
  have hi : i ∈ hits U u ∪ hits U v := full.symm ▸ mem_univ i
  simpa [hits] using hi

theorem two_step_capacity [DecidableRel (build H U).Adj] (cap : Cap (build H U) a)
    (free : ∀ i, Hᶜ.IsClique (U i)) (cols : ∀ x, H.degree x + (hits U x).card = 6)
    (ne : u ≠ v) (uz : H.Adj u z) (zv : H.Adj z v) :
    (6 - H.degree u) + (6 - H.degree v) + (6 - H.degree z) +
      (H.neighborFinset u ∩ H.neighborFinset v).card ≤ 6 + a := by
  have apart : Disjoint (hits U u ∪ hits U v) (hits U z) :=
    Finset.disjoint_union_left.mpr ⟨disjoint_hits free uz,disjoint_hits free zv.symm⟩
  have bound := Finset.card_le_univ ((hits U u ∪ hits U v) ∪ hits U z)
  rw [card_union_of_disjoint apart, Fintype.card_fin] at bound
  have total := card_union_add_card_inter (hits U u) (hits U v)
  have shared := common_capacity cap ne
  have du := cols u
  have dv := cols v
  have dz := cols z
  omega

theorem capacity [DecidableRel (build H U).Adj] (cap : Cap (build H U) a)
    (free : ∀ i, Hᶜ.IsClique (U i)) (cols : ∀ x, H.degree x + (hits U x).card = 6) :
    Capacity H a := by
  refine ⟨?_,?_,?_⟩
  · intro u v ne
    have bound := common_capacity cap ne
    omega
  · intro u v uv
    exact edge_capacity free cols uv
  · intro u z v ne uz zv
    exact two_step_capacity cap free cols ne uz zv

theorem regular_capacity [DecidableRel (build H U).Adj] (cap : Cap (build H U) a)
    (valid : admissible H U 6) (reg : (build H U).IsRegularOfDegree 6) :
    Capacity H a := by
  apply capacity cap valid.1
  intro x
  rw [← old_degree]
  exact reg _

end RamseySix

namespace RamseyRoot

variable {n d k : ℕ}

-- Reorder neighbourhood indices only. The root and all old vertices stay fixed.
def permuteIso (A : SimpleGraph (Fin n)) (R : Fin d → Finset (Fin n))
    (π : Equiv.Perm (Fin d)) : build A (R ∘ π) ≃g build A R := by
  refine ⟨Equiv.optionCongr (Equiv.sumCongr (Equiv.refl (Fin n)) π), ?_⟩
  rintro (_ | (x | i)) (_ | (y | j)) <;> exact Iff.rfl
end RamseyRoot

/- Sound Boolean checks for a graph encoded by lists of adjacency masks. -/

namespace RamseyMask

open Finset SimpleGraph

def graph (n : Nat) (adj : List Nat) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (adj[i.val]?.getD 0).testBit j.val = true ∧
    (adj[j.val]?.getD 0).testBit i.val = true
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n : Nat) (adj : List Nat) : DecidableRel (graph n adj).Adj :=
  fun i j => inferInstanceAs (Decidable (i ≠ j ∧ (adj[i.val]?.getD 0).testBit j.val = true ∧
    (adj[j.val]?.getD 0).testBit i.val = true))

-- A directed edge requires its reverse, and the two rows must have no common bit.
def graphOK (n : Nat) (adj : List Nat) : Bool :=
  adj.length == n && (List.range n).all fun i =>
    let a := adj[i]?.getD 0
    decide (a < 1 <<< n) && !a.testBit i && (List.range n).all fun j =>
      let b := adj[j]?.getD 0
      !a.testBit j || (b.testBit i && (a &&& b == 0))

def maskSet (n mask : Nat) : Finset (Fin n) :=
  univ.filter fun i => mask.testBit i.val

-- Peel one set bit per step. The zero case also rules out surplus bits.
def independentOK (n : Nat) (adj : List Nat) : Nat → Nat → Bool
  | 0, mask => mask == 0
  | k + 1, mask =>
    let i := mask.log2
    let rest := mask % (1 <<< i)
    mask != 0 && decide (i < n) && ((adj[i]?.getD 0) &&& rest == 0) &&
      independentOK n adj k rest

variable {n k mask : Nat} {adj : List Nat}

private theorem edge_check (h : graphOK n adj = true) (i j : Fin n)
    (hit : (adj[i.val]?.getD 0).testBit j.val = true) :
    i ≠ j ∧ (adj[j.val]?.getD 0).testBit i.val = true ∧
      ((adj[i.val]?.getD 0) &&& (adj[j.val]?.getD 0)) = 0 := by
  simp only [graphOK, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨_, noLoop⟩, row⟩ := h.2 i.val i.isLt
  constructor
  · rintro rfl
    simp [hit] at noLoop
  · exact (row j.val j.isLt).resolve_left (by simp [hit])

theorem adj_iff (h : graphOK n adj = true) (i j : Fin n) :
    (graph n adj).Adj i j ↔ (adj[i.val]?.getD 0).testBit j.val = true := by
  refine ⟨fun e => e.2.1, fun hit => ?_⟩
  obtain ⟨hne, reverse, _⟩ := edge_check h i j hit
  exact ⟨hne, hit, reverse⟩

private theorem no_common {a b : Nat} (zero : a &&& b = 0) {i : Nat}
    (ha : a.testBit i = true) (hb : b.testBit i = true) : False := by
  have heq := congrArg (fun x : Nat => x.testBit i) zero
  simp [ha, hb] at heq

theorem triangleFree (h : graphOK n adj = true) : (graph n adj).CliqueFree 3 := by
  intro s hs
  obtain ⟨i, j, v, ij, iv, jv, _⟩ := is3Clique_iff.mp hs
  exact no_common (edge_check h i j ij.2.1).2.2 iv.2.1 jv.2.1

@[simp] theorem mem_maskSet {i : Fin n} :
    i ∈ maskSet n mask ↔ mask.testBit i.val = true := by
  simp [maskSet]

theorem maskSet_insert (h : mask ≠ 0) (hi : mask.log2 < n) :
    maskSet n mask =
      insert (⟨mask.log2, hi⟩ : Fin n) (maskSet n (mask % (1 <<< mask.log2))) := by
  ext x
  rw [mem_maskSet, mem_insert, mem_maskSet, Nat.one_shiftLeft, Nat.testBit_mod_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro hit
    have le := (Nat.le_log2 h).mpr (Nat.ge_two_pow_of_testBit hit)
    rcases le.eq_or_lt with e | lt
    · exact Or.inl (Fin.ext e)
    · exact Or.inr ⟨lt, hit⟩
  · rintro (rfl | ⟨_, hit⟩)
    · exact Nat.testBit_log2 h
    · exact hit

theorem independent (h : independentOK n adj k mask = true) :
    (graph n adj)ᶜ.IsNClique k (maskSet n mask) := by
  induction k generalizing mask with
  | zero =>
    simp only [independentOK, beq_iff_eq] at h
    subst mask
    simp [maskSet]
  | succ k ih =>
    simp only [independentOK, Bool.and_eq_true, bne_iff_ne, beq_iff_eq,
      decide_eq_true_eq] at h
    obtain ⟨⟨⟨hne, hi⟩, zero⟩, rest⟩ := h
    rw [maskSet_insert hne hi]
    apply (ih rest).insert
    intro x hx
    have hit := mem_maskSet.mp hx
    refine ⟨?_, fun adjx => no_common zero adjx.2.1 hit⟩
    rintro rfl
    simp [Nat.one_shiftLeft] at hit

end RamseyMask

/- Reduce the degree-four branch to sorted row indices, six pair tests and one
    triple test. Only the positions are distinct. Their rows may be equal. -/
namespace RamseyRoot

open SimpleGraph Finset RamseyMask

variable {n d : ℕ} {A : SimpleGraph (Fin n)} {R : Fin d → Finset (Fin n)}

theorem no_pair_miss (ok : admissible A R 6) {i j : Fin d} (hij : i ≠ j)
    {S : Finset (Fin n)} (hS : Aᶜ.IsNClique 5 S) :
    ¬ (Disjoint S (R i) ∧ Disjoint S (R j)) := by
  rintro ⟨hi, hj⟩
  have bound := ok.2 S {i, j} hS.isClique (by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl <;> assumption)
  have count : ({i, j} : Finset (Fin d)).card = 2 := by simp [hij]
  rw [hS.card_eq, count] at bound
  omega
end RamseyRoot

namespace RamseySix
open SimpleGraph Finset RamseyRoot

/-- The four tests defining the candidate rows of a fifteen-vertex core. -/
def Allowed (H : SimpleGraph (Fin 16)) [DecidableRel H.Adj] (a : ℕ)
    (r : Finset (Fin 16)) : Prop :=
  Hᶜ.IsNClique 5 r ∧
  (∀ u v, H.Adj u v → (6 - H.degree u) + (6 - H.degree v) = 6 → u ∈ r ∨ v ∈ r) ∧
  (∀ v, (r ∩ H.neighborFinset v).card ≤ a) ∧
  ∀ u v, u ≠ v → u ∈ r → v ∈ r → (H.neighborFinset u ∩ H.neighborFinset v).card < a

/-- Test misses against every independent five-set, including those that
cannot themselves be selected as rows. -/
def Compatible (H : SimpleGraph (Fin 16)) (a : ℕ) (r s : Finset (Fin 16)) : Prop :=
  (r ∩ s).card < a ∧
  ∀ t : Finset (Fin 16), Hᶜ.IsNClique 5 t → ¬ (Disjoint t r ∧ Disjoint t s)

def exactCols (H : SimpleGraph (Fin 16)) [DecidableRel H.Adj]
    (S : Finset (Finset (Fin 16))) : Prop :=
  ∀ v : Fin 16, (S.filter (fun r => v ∈ r)).card = 6 - H.degree v

def selected (U : Fin 6 → Finset (Fin 16)) : Finset (Finset (Fin 16)) :=
  univ.image U

variable {U : Fin 6 → Finset (Fin 16)} {H : SimpleGraph (Fin 16)} {a : ℕ}

theorem allowed_row [DecidableRel H.Adj] [DecidableRel (build H U).Adj]
    (cap : Cap (build H U) a) (valid : admissible H U 6)
    (sizes : ∀ i, (U i).card = 5) (cols : ∀ v, H.degree v + (hits U v).card = 6)
    (i : Fin 6) : Allowed H a (U i) :=
  ⟨⟨valid.1 i,sizes i⟩,fun _ _ uv tight => tight_edge valid.1 cols uv tight i,
    row_neighbor cap i,within_row cap i⟩

theorem compatible_rows [DecidableRel (build H U).Adj]
    (cap : Cap (build H U) a) (valid : admissible H U 6)
    (i j : Fin 6) (ne : i ≠ j) : Compatible H a (U i) (U j) :=
  ⟨row_overlap cap i j ne,fun _ ht => no_pair_miss valid ne ht⟩

theorem mem_selected {r : Finset (Fin 16)} :
    r ∈ selected U ↔ ∃ i, U i = r := by
  simp [selected]

theorem selected_card (inj : Function.Injective U) : (selected U).card = 6 := by
  rw [selected,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

theorem selected_hits (inj : Function.Injective U) (v : Fin 16) :
    ((selected U).filter (fun r => v ∈ r)).card = (hits U v).card := by
  have eq : (selected U).filter (fun r => v ∈ r) = (hits U v).image U := by
    ext r
    rw [mem_filter,mem_selected,mem_image]
    constructor
    · rintro ⟨⟨i,rfl⟩,hv⟩
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,hv⟩,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      unfold hits at hi
      exact ⟨⟨i,rfl⟩,(mem_filter.mp hi).2⟩
  rw [eq,card_image_of_injective _ inj]

theorem selected_pairwise (inj : Function.Injective U)
    {C : Finset (Fin 16) → Finset (Fin 16) → Prop} :
    (∀ r ∈ selected U, ∀ s ∈ selected U, r ≠ s → C r s) ↔
    (∀ i j, i ≠ j → C (U i) (U j)) := by
  constructor
  · intro h i j ne
    exact h (U i) (mem_selected.mpr ⟨i,rfl⟩) (U j) (mem_selected.mpr ⟨j,rfl⟩)
      (fun eq => ne (inj eq))
  · intro h r hr s hs ne
    obtain ⟨i,rfl⟩ := mem_selected.mp hr
    obtain ⟨j,rfl⟩ := mem_selected.mp hs
    exact h i j (fun eq => ne (congrArg U eq))

/-- The final conjunction is the exact residual-demand problem with
touch v r := v ∈ r and need v := 6 - H.degree v. -/
theorem selected_pool [DecidableRel H.Adj] [DecidableRel (build H U).Adj]
    (cap : Cap (build H U) a) (valid : admissible H U 6)
    (sizes : ∀ i, (U i).card = 5) (cols : ∀ v, H.degree v + (hits U v).card = 6)
    (ha : a ≤ 4) (Pool : Finset (Finset (Fin 16)))
    (cover : ∀ r, Allowed H a r → r ∈ Pool) :
    Function.Injective U ∧ selected U ⊆ Pool ∧ (selected U).card = 6 ∧
    exactCols H (selected U) ∧
    ∀ r ∈ selected U, ∀ s ∈ selected U, r ≠ s → Compatible H a r s := by
  have inj := rows_injective cap sizes ha
  refine ⟨inj,?_,selected_card inj,?_,
    (selected_pairwise inj (C := Compatible H a)).mpr (compatible_rows cap valid)⟩
  · intro r hr
    obtain ⟨i,rfl⟩ := mem_selected.mp hr
    exact cover _ (allowed_row cap valid sizes cols i)
  · intro v
    rw [selected_hits inj]
    have degree := cols v
    omega

theorem pool_columns [DecidableRel H.Adj] {S Pool : Finset (Finset (Fin 16))}
    (sub : S ⊆ Pool) (cols : exactCols H S) (v : Fin 16) :
    6 - H.degree v ≤ (Pool.filter (fun r => v ∈ r)).card := by
  rw [← cols v]
  apply card_le_card
  intro r hr
  exact mem_filter.mpr ⟨sub (mem_filter.mp hr).1,(mem_filter.mp hr).2⟩

end RamseySix

namespace RamseyMask

open SimpleGraph Finset

def setOfMask (n mask : Nat) : Finset (Fin n) :=
  univ.filter fun i => mask.testBit i.val

-- Bit t of a column records membership in row t.
def column (i : Nat) : List Nat → Nat
  | [] => 0
  | r :: rs => Nat.bit (r.testBit i) (column i rs)

theorem column_bit (i : Nat) (rows : List Nat) (t : Nat) (ht : t < rows.length) :
    (column i rows).testBit t = rows[t].testBit i := by
  induction rows generalizing t with
  | nil => simp at ht
  | cons r rs ih =>
    cases t with
    | zero => exact Nat.testBit_bit_zero _ _
    | succ t =>
      rw [column, Nat.testBit_bit_succ]
      exact ih t (Nat.lt_of_succ_lt_succ ht)

-- Process vertices k-1 down to 0. The two masks record forbidden vertices
-- and the rows still containing every selected vertex, respectively.
def coverDFS (adj columns : List Nat) : Nat → Nat → Nat → Bool
  | 0, _, possible => possible != 0
  | k + 1, blocked, possible =>
    coverDFS adj columns k blocked possible &&
      (blocked.testBit k || coverDFS adj columns k (blocked ||| adj[k]?.getD 0)
        (possible &&& columns[k]?.getD 0))

def checkCover (n : Nat) (adj rows columns : List Nat) : Bool :=
  (List.range n).all (fun i => columns[i]?.getD 0 == column i rows) &&
    coverDFS adj columns n 0 (2 ^ rows.length - 1)

private theorem dfs_sound {n : Nat} (G : SimpleGraph (Fin n)) (adj columns : List Nat)
    (hAdj : ∀ i j : Fin n, G.Adj i j ↔ (adj[i.val]?.getD 0).testBit j.val = true)
    (S : Finset (Fin n)) (hS : Gᶜ.IsClique S)
    (k blocked possible : Nat) (hk : k ≤ n)
    (free : ∀ i ∈ S, i.val < k → blocked.testBit i.val = false)
    (ok : coverDFS adj columns k blocked possible = true) :
    ∃ t, possible.testBit t = true ∧
      ∀ i ∈ S, i.val < k → (columns[i.val]?.getD 0).testBit t = true := by
  induction k generalizing blocked possible with
  | zero =>
    have h : possible ≠ 0 := by simpa [coverDFS] using ok
    have hex : ∃ t, possible.testBit t = true := by
      by_contra hnone
      apply h
      apply Nat.eq_of_testBit_eq
      intro t
      cases he : possible.testBit t with
      | false => exact (Nat.zero_testBit t).symm
      | true => exact (hnone ⟨t, he⟩).elim
    obtain ⟨t, ht⟩ := hex
    exact ⟨t, ht, fun i _ hi => (Nat.not_lt_zero i.val hi).elim⟩
  | succ k ih =>
    rw [coverDFS, Bool.and_eq_true] at ok
    let v : Fin n := ⟨k, hk⟩
    have lower : k ≤ n := Nat.le_of_succ_le hk
    by_cases hv : v ∈ S
    · have hz : blocked.testBit k = false := free v hv (Nat.lt_succ_self _)
      have take := ok.2
      rw [hz, Bool.false_or] at take
      have next : ∀ i ∈ S, i.val < k → (blocked ||| adj[k]?.getD 0).testBit i.val = false := by
        intro i hi hik
        have hne : v ≠ i := fun h => (Nat.ne_of_lt hik) (congrArg Fin.val h.symm)
        have hn : ¬ (adj[k]?.getD 0).testBit i.val = true :=
          fun h => (hS hv hi hne).2 ((hAdj v i).mpr h)
        rw [Nat.testBit_or, free i hi (Nat.lt_succ_of_lt hik), Bool.false_or]
        exact Bool.eq_false_iff.mpr hn
      obtain ⟨t, ht, hrest⟩ := ih _ _ lower next take
      rw [Nat.testBit_and, Bool.and_eq_true] at ht
      refine ⟨t, ht.1, ?_⟩
      intro i hi hik
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hik) with h | h
      · exact hrest i hi h
      · rw [h]
        exact ht.2
    · have rest : ∀ i ∈ S, i.val < k → blocked.testBit i.val = false :=
        fun i hi hik => free i hi (Nat.lt_succ_of_lt hik)
      obtain ⟨t, ht, hrest⟩ := ih _ _ lower rest ok.1
      refine ⟨t, ht, ?_⟩
      intro i hi hik
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hik) with h | h
      · exact hrest i hi h
      · have he : i = v := Fin.ext h
        exact (hv (he ▸ hi)).elim

theorem cover_of_check {n : Nat} (G : SimpleGraph (Fin n)) (adj rows columns : List Nat)
    (hAdj : ∀ i j : Fin n, G.Adj i j ↔ (adj[i.val]?.getD 0).testBit j.val = true)
    (ok : checkCover n adj rows columns = true) :
    ∀ S : Finset (Fin n), Gᶜ.IsClique S → ∃ r ∈ rows, S ⊆ setOfMask n r := by
  intro S hS
  rw [checkCover, Bool.and_eq_true, List.all_eq_true] at ok
  obtain ⟨t, ht, hcol⟩ := dfs_sound G adj columns hAdj S hS n 0 _ le_rfl
    (fun i _ _ => Nat.zero_testBit i.val) ok.2
  have hlt : t < rows.length := by simpa using ht
  refine ⟨rows[t], List.getElem_mem hlt, ?_⟩
  intro i hi
  have hc : columns[i.val]?.getD 0 = column i.val rows :=
    eq_of_beq (ok.1 i.val (List.mem_range.mpr i.isLt))
  have h := hcol i hi i.isLt
  rw [hc, column_bit _ _ _ hlt] at h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩

-- Remove the highest bit six times. Zero remains zero, so rows may be shorter.
def smallOK : Nat → Nat → Bool
  | 0, mask => mask == 0
  | k + 1, mask => smallOK k (mask % (1 <<< mask.log2))

theorem small_of_check (n k mask : Nat) (ok : smallOK k mask = true) :
    (setOfMask n mask).card ≤ k := by
  induction k generalizing mask with
  | zero =>
    have hz : mask = 0 := eq_of_beq ok
    simp [hz, setOfMask]
  | succ k ih =>
    let rest := mask % (1 <<< mask.log2)
    have top (x : Fin n) (hx : x ∈ setOfMask n mask \ setOfMask n rest) :
        x.val = mask.log2 := by
      obtain ⟨hmem, hout⟩ := Finset.mem_sdiff.mp hx
      have hit := (Finset.mem_filter.mp hmem).2
      have hne : mask ≠ 0 := by
        intro hz
        simp [hz] at hit
      apply le_antisymm ((Nat.le_log2 hne).mpr (Nat.ge_two_pow_of_testBit hit))
      by_contra! lt
      apply hout
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [rest, Nat.one_shiftLeft, Nat.testBit_mod_two_pow, hit, lt,
        decide_true, Bool.and_self]
    have hone : (setOfMask n mask \ setOfMask n rest).card ≤ 1 :=
      Finset.card_le_one.mpr fun x hx y hy => Fin.ext ((top x hx).trans (top y hy).symm)
    exact Finset.card_le_card_sdiff_add_card.trans
      ((Nat.add_le_add hone (ih rest ok)).trans_eq (Nat.add_comm 1 k))

def coverOK (n : Nat) (adj rows columns : List Nat) : Bool :=
  checkCover n adj rows columns && rows.all (smallOK 6)

theorem coverIndex {n : Nat} (G : SimpleGraph (Fin n)) (adj rows columns : List Nat)
    (hAdj : ∀ i j : Fin n, G.Adj i j ↔ (adj[i.val]?.getD 0).testBit j.val = true)
    (ok : coverOK n adj rows columns = true) :
    ∀ S : Finset (Fin n), Gᶜ.IsClique S →
      ∃ a : Fin rows.length, S ⊆ setOfMask n (rows.get a) := by
  intro S hS
  rw [coverOK, Bool.and_eq_true] at ok
  obtain ⟨r, hr, hsub⟩ := cover_of_check G adj rows columns hAdj ok.1 S hS
  obtain ⟨a, rfl⟩ := List.mem_iff_get.mp hr
  exact ⟨a, hsub⟩

theorem noSeven {n : Nat} (G : SimpleGraph (Fin n)) (adj rows columns : List Nat)
    (hAdj : ∀ i j : Fin n, G.Adj i j ↔ (adj[i.val]?.getD 0).testBit j.val = true)
    (ok : coverOK n adj rows columns = true) : Gᶜ.CliqueFree 7 := by
  intro S hS
  rw [coverOK, Bool.and_eq_true, List.all_eq_true] at ok
  obtain ⟨r, hr, hsub⟩ := cover_of_check G adj rows columns hAdj ok.1 S hS.isClique
  have hle := (Finset.card_le_card hsub).trans (small_of_check n 6 r (ok.2 r hr))
  rw [hS.card_eq] at hle
  exact (by decide : ¬ (7 : ℕ) ≤ 6) hle

end RamseyMask

namespace RamseyWalks

open SimpleGraph Finset

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

-- Count walks with fixed endpoints by choosing the first step.
def walks (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ → V → V → ℕ
  | 0, x, y => if x = y then 1 else 0
  | k + 1, x, y => ∑ z ∈ G.neighborFinset x, walks G k z y

-- Keep multiplicities, since different vertices can have equal diagonal counts.
def closed5 (G : SimpleGraph V) [DecidableRel G.Adj] : Multiset ℕ :=
  (univ : Finset V).val.map fun x => walks G 5 x x

variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem walks_iso (e : G ≃g H) (k : ℕ) (x y : V) :
    walks G k x y = walks H k (e x) (e y) := by
  induction k generalizing x with
  | zero =>
    have he : e x = e y ↔ x = y := e.injective.eq_iff
    simp only [walks, he]
  | succ k ih =>
    simp only [walks]
    refine Finset.sum_equiv e.toEquiv ?_ ?_
    · intro z
      rw [G.mem_neighborFinset, H.mem_neighborFinset]
      exact e.map_adj_iff.symm
    · intro z _
      exact ih z

theorem closed5_iso (e : G ≃g H) : closed5 G = closed5 H := by
  have diag : (fun x => walks G 5 x x) = (fun y => walks H 5 y y) ∘ e.toEquiv :=
    funext fun x => walks_iso e 5 x x
  unfold closed5
  rw [diag, ← Multiset.map_map, Multiset.map_univ_val_equiv]

theorem not_iso_of_closed5_ne (h : closed5 G ≠ closed5 H) : ¬Nonempty (G ≃g H) := by
  rintro ⟨e⟩
  exact h (closed5_iso e)

theorem census_nonisomorphic (A : Fin 191 → SimpleGraph V) [∀ i, DecidableRel (A i).Adj]
    (h : Function.Injective (fun i => closed5 (A i))) :
    ∀ i j, i ≠ j → ¬Nonempty (A i ≃g A j) := by
  intro i j hij
  exact not_iso_of_closed5_ne (fun eq => hij (h eq))


end RamseyWalks

namespace RamseyWalks

-- Sum over natural indices below n without constructing Finset or Fintype values.
def total (n : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 0 (fun i s => s + f i) n

def common (n : ℕ) (adj : List ℕ) (v i : ℕ) : ℕ :=
  let both := adj[v]?.getD 0 &&& adj[i]?.getD 0
  total n fun z => if both.testBit z then 1 else 0

def diagonal5 (n : ℕ) (adj : List ℕ) (v : ℕ) : ℕ :=
  total n fun i => common n adj v i *
    total n fun j => if (adj[i]?.getD 0).testBit j then common n adj v j else 0

def score (n : ℕ) (adj : List ℕ) : ℕ :=
  total n fun v => diagonal5 n adj v ^ 3

open SimpleGraph Finset

theorem total_eq_sum (n : ℕ) (f : ℕ → ℕ) : total n f = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [total]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, ← show total k f = ∑ i : Fin k, f i.castSucc.val from ih]
    rfl
end RamseyWalks

namespace RamseyWalks

-- Primitive arithmetic only. There is no dependency on a graph representation.
def fastTotal (n : Nat) (f : Nat → Nat) : Nat := Nat.rec 0 (fun i s => s + f i) n

-- Discard one maximal set bit per iteration, stopping on the empty mask.
def pop (fuel : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun _ go m => if m = 0 then 0 else go (m % (1 <<< m.log2)) + 1) fuel

def fastCommon (n : Nat) (adj : List Nat) (v i : Nat) : Nat :=
  pop n ((adj[v]?.getD 0 &&& adj[i]?.getD 0) % (1 <<< n))

def fastDiagonal (n : Nat) (adj : List Nat) (v : Nat) : Nat :=
  fastTotal n fun i =>
    let w := fastCommon n adj v i
    if w = 0 then 0 else w *
      fastTotal n fun j => if (adj[i]?.getD 0).testBit j then fastCommon n adj v j else 0

def fastScore (n : Nat) (adj : List Nat) : Nat :=
  fastTotal n fun v => fastDiagonal n adj v ^ 3

end RamseyWalks

namespace RamseyWalks

open RamseyMask Finset

private theorem pop_card (n k m : ℕ) (hk : k ≤ n) (bound : m < 2 ^ k) :
    pop k m = (maskSet n m).card := by
  induction k generalizing m with
  | zero =>
    have hz : m = 0 := by simpa using bound
    subst m
    simp [pop, maskSet]
  | succ k ih =>
    change (if m = 0 then 0 else pop k (m % (1 <<< m.log2)) + 1) = _
    by_cases h : m = 0
    · subst m
      simp [maskSet]
    rw [if_neg h]
    have log : m.log2 < k + 1 := (Nat.log2_lt h).mpr bound
    have lt : m.log2 < n := lt_of_lt_of_le log hk
    have smaller : m % (1 <<< m.log2) < 2 ^ k := by
      rw [Nat.one_shiftLeft]
      exact lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide)))
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ log))
    rw [maskSet_insert h lt, Finset.card_insert_of_notMem, ih _ (by omega) smaller]
    simp [Nat.one_shiftLeft]

theorem fastCommon_eq (n : ℕ) (adj : List ℕ) (v i : ℕ) :
    fastCommon n adj v i = common n adj v i := by
  let m := adj[v]?.getD 0 &&& adj[i]?.getD 0
  change pop n (m % (1 <<< n)) = total n (fun z => if m.testBit z then 1 else 0)
  rw [Nat.one_shiftLeft, pop_card n n _ le_rfl (Nat.mod_lt _ (Nat.pow_pos (by decide))),
    total_eq_sum, Finset.sum_boole, Nat.cast_id, maskSet]
  apply congrArg Finset.card
  ext j
  simp [Nat.testBit_mod_two_pow]

theorem fastScore_eq (n : ℕ) (adj : List ℕ) : fastScore n adj = score n adj := by
  have sums (k : ℕ) (f : ℕ → ℕ) : fastTotal k f = total k f := rfl
  have hz (x y : ℕ) : (if x = 0 then 0 else x * y) = x * y := by
    by_cases h : x = 0 <;> simp [h]
  simp only [fastScore, score, fastDiagonal, diagonal5, fastCommon_eq, sums, hz]

end RamseyWalks

namespace RamseySix
open RamseyMask RamseyWalks Finset SimpleGraph

-- Cover every independent set by a listed mask. A mask of size at most four
-- is useful for the cover, but cannot be selected as a row of the extension.
def cover15 (g rs cs : List ℕ) : Bool :=
  graphOK 16 g && checkCover 16 g rs cs &&
    rs.all (fun r => decide (r < 2^16) && (smallOK 4 r || independentOK 16 g 5 r))

def fiveRows (rs : List ℕ) : List ℕ := rs.filter (fun r => !(smallOK 4 r))

def overlap (r s : ℕ) : ℕ := fastCommon 16 [r,s] 0 1

theorem overlap_eq (r s : ℕ) :
    overlap r s = (maskSet 16 r ∩ maskSet 16 s).card := by
  rw [overlap, fastCommon_eq, common, total_eq_sum, sum_boole, Nat.cast_id]
  apply congrArg Finset.card
  ext i
  simp [maskSet, Nat.testBit_and]

variable {g rs cs : List ℕ} {a r s : ℕ}

theorem fiveRows_valid (ok : cover15 g rs cs = true) (hr : r ∈ fiveRows rs) :
    r < 2^16 ∧ (graph 16 g)ᶜ.IsNClique 5 (maskSet 16 r) := by
  simp only [cover15, Bool.and_eq_true] at ok
  obtain ⟨mem, notSmall⟩ := List.mem_filter.mp hr
  have test := List.all_eq_true.mp ok.2 r mem
  rw [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at test
  exact ⟨test.1, independent (test.2.resolve_left (by simpa using notSmall))⟩

theorem fiveRows_cover (ok : cover15 g rs cs = true)
    {R : Finset (Fin 16)} (h : (graph 16 g)ᶜ.IsNClique 5 R) :
    ∃ r ∈ fiveRows rs, maskSet 16 r = R := by
  simp only [cover15, Bool.and_eq_true] at ok
  obtain ⟨r, hr, sub⟩ := cover_of_check _ _ _ _ (adj_iff ok.1.1) ok.1.2 R h.isClique
  have notSmall : smallOK 4 r ≠ true := by
    intro yes
    have bad := (card_le_card sub).trans (small_of_check 16 4 r yes)
    rw [h.card_eq] at bad
    omega
  refine ⟨r, List.mem_filter.mpr ⟨hr, by simpa using notSmall⟩, ?_⟩
  have test := List.all_eq_true.mp ok.2 r hr
  rw [Bool.and_eq_true, Bool.or_eq_true] at test
  exact (eq_of_subset_of_card_le sub
    ((independent (test.2.resolve_left notSmall)).card_eq.trans h.card_eq.symm).le).symm

-- Every independent five-set must meet the union of the two selected rows.
def safePair (F : List ℕ) (a r s : ℕ) : Bool :=
  decide (overlap r s < a) && F.all fun f => (f &&& (r ||| s)) != 0

theorem safePair_ok (ok : cover15 g rs cs = true)
    (comp : Compatible (graph 16 g) a (maskSet 16 r) (maskSet 16 s)) :
    safePair (fiveRows rs) a r s = true := by
  rw [safePair, Bool.and_eq_true, decide_eq_true_eq, overlap_eq]
  refine ⟨comp.1, List.all_eq_true.mpr ?_⟩
  intro f hf
  simp only [bne_iff_ne]
  intro eq
  have miss (i : Fin 16) (hi : i ∈ maskSet 16 f) : i ∉ maskSet 16 r ∧ i ∉ maskSet 16 s := by
    have h := congrArg (fun m : ℕ => m.testBit i.val) eq
    have hf' : f.testBit i.val = true := (mem_filter.mp hi).2
    simp [Nat.testBit_and, Nat.testBit_or, hf'] at h
    simp [maskSet, h]
  exact comp.2 _ (fiveRows_valid ok hf).2
    ⟨Finset.disjoint_left.mpr fun i hi => (miss i hi).1,
     Finset.disjoint_left.mpr fun i hi => (miss i hi).2⟩

end RamseySix

namespace RamseySix
open RamseyMask RamseyWalks Finset SimpleGraph

abbrev Pair15 := Fin 16 × Fin 16
def neighbours (g : List ℕ) (v : Fin 16) := g[v.val]?.getD 0
def demand (g : List ℕ) (v : Fin 16) := 6 - fastCommon 16 g v.val v.val

variable {g rs cs : List ℕ} {a : ℕ} {tight blocked : List Pair15}

theorem neighbours_eq (gr : graphOK 16 g = true) (v : Fin 16) :
    maskSet 16 (neighbours g v) = (graph 16 g).neighborFinset v := by
  apply Finset.ext
  intro i
  rw [maskSet, mem_filter, mem_neighborFinset, adj_iff gr]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _,h⟩⟩

theorem demand_eq (gr : graphOK 16 g = true) :
    demand g = fun v => 6 - (graph 16 g).degree v := by
  funext v
  have h : fastCommon 16 g v.val v.val = (graph 16 g).degree v := by
    rw [fastCommon_eq, common, total_eq_sum, Finset.sum_boole, Nat.cast_id,
      ← card_neighborFinset_eq_degree]
    apply congrArg Finset.card
    ext j
    simp [adj_iff gr]
  exact congrArg (fun m : ℕ => 6 - m) h

-- Only supplied certificates are used. Omitting a tight edge or a blocked
-- pair increases the search space and cannot remove a legal solution.
def filtersOK (g : List ℕ) (a : ℕ) (tight blocked : List Pair15) : Bool :=
  (tight.all fun p => (neighbours g p.1).testBit p.2.val &&
    (demand g p.1 + demand g p.2 == 6)) &&
  (blocked.all fun p => decide (p.1 ≠ p.2) &&
    decide (a ≤ overlap (neighbours g p.1) (neighbours g p.2)))

def keepRow (g : List ℕ) (a : ℕ) (tight blocked : List Pair15) (r : ℕ) : Bool :=
  ((tight.all fun p => r.testBit p.1.val || r.testBit p.2.val) &&
   (blocked.all fun p => !(r.testBit p.1.val && r.testBit p.2.val))) &&
  (List.finRange 16).all (fun v => decide (overlap r (neighbours g v) ≤ a))

def candidates (g rs : List ℕ) (a : ℕ) (tight blocked : List Pair15) :=
  (fiveRows rs).filter (keepRow g a tight blocked)

theorem keepRow_ok {r : ℕ} (gr : graphOK 16 g = true)
    (filters : filtersOK g a tight blocked = true)
    (allowed : Allowed (graph 16 g) a (maskSet 16 r)) :
    keepRow g a tight blocked r = true := by
  simp only [filtersOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    beq_iff_eq, overlap_eq, neighbours_eq gr, demand_eq gr] at filters
  simp only [keepRow, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, overlap_eq, neighbours_eq gr]
  refine ⟨⟨?_, ?_⟩, fun v _ => allowed.2.2.1 v⟩
  · intro p hp
    obtain ⟨hit,total⟩ := filters.1 p hp
    have adj := (adj_iff gr p.1 p.2).mpr hit
    simpa [maskSet] using allowed.2.1 p.1 p.2 adj total
  · intro p hp
    obtain ⟨ne,full⟩ := filters.2 p hp
    rw [Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro both
    rw [Bool.and_eq_true] at both
    obtain ⟨h,k⟩ := both
    exact Nat.not_lt_of_le full (allowed.2.2.2 p.1 p.2 ne
      (mem_filter.mpr ⟨mem_univ _,h⟩) (mem_filter.mpr ⟨mem_univ _,k⟩))

theorem candidates_cover (ok : cover15 g rs cs = true)
    (filters : filtersOK g a tight blocked = true)
    (R : Finset (Fin 16)) (allowed : Allowed (graph 16 g) a R) :
    ∃ r ∈ candidates g rs a tight blocked, maskSet 16 r = R := by
  obtain ⟨r,hr,rfl⟩ := fiveRows_cover ok allowed.1
  simp only [cover15, Bool.and_eq_true] at ok
  have gr := ok.1.1
  exact ⟨r,List.mem_filter.mpr ⟨hr,keepRow_ok gr filters allowed⟩,rfl⟩

end RamseySix

namespace RamseySix
open SimpleGraph

-- Squaring after each inner sum distinguishes 16-vertex cores that tie in the total.
def tag (G : SimpleGraph (Fin 16)) [DecidableRel G.Adj] : ℕ :=
  let A := fun u v => if G.Adj u v then (1 : ℕ) else 0
  let B := fun u v => ∑ x, A u x * A x v
  ∑ u, (∑ v, (2 : ℕ) ^ (B u v + (∑ x, B u x * A x v))) ^ 2

theorem tag_iso {G H : SimpleGraph (Fin 16)} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : tag G = tag H := by
  have edge (u v : Fin 16) : (if G.Adj u v then (1 : ℕ) else 0) =
      (if H.Adj (e u) (e v) then (1 : ℕ) else 0) := by simp only [e.map_adj_iff]
  have combine (f : ℕ → ℕ → ℕ) {a b c d : ℕ} (ab : a = b) (cd : c = d) :
      f a c = f b d := by rw [ab, cd]
  dsimp only [tag]
  refine Fintype.sum_equiv e.toEquiv _ _ fun u => ?_
  refine congrArg (fun k : ℕ => k ^ 2) ?_
  refine Fintype.sum_equiv e.toEquiv _ _ fun v => ?_
  refine congrArg (fun k : ℕ => (2 : ℕ) ^ k) (combine Nat.add ?_ ?_)
  · refine Fintype.sum_equiv e.toEquiv _ _ fun x => ?_
    exact combine Nat.mul (edge u x) (edge x v)
  · refine Fintype.sum_equiv e.toEquiv _ _ fun x => ?_
    refine combine Nat.mul ?_ (edge x v)
    refine Fintype.sum_equiv e.toEquiv _ _ fun y => ?_
    exact combine Nat.mul (edge u y) (edge y x)

end RamseySix

namespace RamseySix
open RamseyMask RamseyWalks Finset

-- Sum only over set bits, peeling the highest bit at each step.
private def onBits (f : ℕ → ℕ) (fuel : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ go m => if m = 0 then 0 else f m.log2 + go (m % (1 <<< m.log2))) fuel

private theorem onBits_eq (f : ℕ → ℕ) (k m : ℕ) (hk : k ≤ 16) (hm : m < 2 ^ k) :
    onBits f k m = ∑ x ∈ maskSet 16 m, f x.val := by
  induction k generalizing m with
  | zero =>
    have h : m = 0 := by simpa using hm
    subst m
    simp [onBits, maskSet]
  | succ k ih =>
    change (if m = 0 then 0 else f m.log2 + onBits f k (m % (1 <<< m.log2))) = _
    by_cases h : m = 0
    · subst m
      simp [maskSet]
    have log : m.log2 < k + 1 := (Nat.log2_lt h).mpr hm
    have lt : m.log2 < 16 := lt_of_lt_of_le log hk
    have smaller : m % (1 <<< m.log2) < 2 ^ k := by
      rw [Nat.one_shiftLeft]
      exact lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide)))
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ log))
    have fresh : (⟨m.log2, lt⟩ : Fin 16) ∉ maskSet 16 (m % (1 <<< m.log2)) := by
      simp [Nat.one_shiftLeft, Nat.testBit_mod_two_pow]
    rw [if_neg h, maskSet_insert h lt, sum_insert fresh, ih _ (by omega) smaller]

def fastTag (a : List ℕ) : ℕ :=
  fastTotal 16 fun u =>
    let two := fastCommon 16 a u
    (fastTotal 16 fun v => 1 <<< (two v + onBits two 16 (a[v]?.getD 0))) ^ 2

theorem tag_eq_fast {a : List ℕ} (ok : graphOK 16 a = true) : tag (graph 16 a) = fastTag a := by
  let G := graph 16 a
  let A (u v : Fin 16) : ℕ := if G.Adj u v then 1 else 0
  let B (u v : Fin 16) := ∑ x, A u x * A x v
  have edge (u v : Fin 16) : G.Adj u v ↔ (a[u.val]?.getD 0).testBit v.val = true :=
    adj_iff ok u v
  have bound (v : Fin 16) : a[v.val]?.getD 0 < 2 ^ 16 := by
    simp only [graphOK, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      decide_eq_true_eq, Nat.one_shiftLeft] at ok
    exact (ok.2 v.val v.isLt).1.1
  have two (u v : Fin 16) : B u v = fastCommon 16 a u.val v.val := by
    unfold B
    rw [fastCommon_eq, common, total_eq_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp only [A, Nat.testBit_and, Bool.and_eq_true, ← edge, G.adj_comm v x]
    by_cases p : G.Adj u x <;> by_cases q : G.Adj x v <;> simp [p, q]
  have three (u v : Fin 16) :
      (∑ x, B u x * A x v) = onBits (fastCommon 16 a u.val) 16 (a[v.val]?.getD 0) := by
    rw [onBits_eq _ 16 _ le_rfl (bound v), maskSet, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    rw [two u x]
    simp only [A, ← edge v x, G.adj_comm v x]
    by_cases h : G.Adj x v <;> simp [h]
  have total15 (f : ℕ → ℕ) : fastTotal 16 f = ∑ x : Fin 16, f x.val :=
    total_eq_sum 16 f
  change (∑ u, (∑ v, (2 : ℕ) ^ (B u v + (∑ x, B u x * A x v))) ^ 2) = fastTag a
  simp only [fastTag, total15, Nat.one_shiftLeft]
  refine Finset.sum_congr rfl fun u _ => congrArg (fun k : ℕ => k ^ 2) ?_
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [three u v, two u v]

end RamseySix

namespace RamseySix
open RamseyMask RamseyWalks Finset SimpleGraph

def Core (a : ℕ) (g : List ℕ) (value : ℕ) : Prop :=
  (graph 16 g).CliqueFree 3 ∧ (graph 16 g)ᶜ.CliqueFree 6 ∧
  (graph 16 g).edgeFinset.card = 33 ∧ (graph 16 g).minDegree = 6 - a ∧
  tag (graph 16 g) = value

private def coreDegree (g : List ℕ) (i : ℕ) : ℕ :=
  fastCommon 16 g i i

-- The handshake identity and a lower bound with a witness avoid constructing
-- Finsets of edges or computing graph minima during certificate evaluation.
def coreOK (g rs cs : List ℕ) (a value : ℕ) : Bool :=
  cover15 g rs cs && (fastTotal 16 (coreDegree g) == 66) &&
    (List.finRange 16).all (fun i => decide (6 - a ≤ coreDegree g i.val)) &&
    (List.finRange 16).any (fun i => coreDegree g i.val == 6 - a) &&
    (fastTag g == value)

variable {g rs cs : List ℕ} {a value : ℕ}

private theorem coreDegree_eq (gr : graphOK 16 g = true) (i : Fin 16) :
    coreDegree g i.val = (graph 16 g).degree i := by
  change overlap (neighbours g i) (neighbours g i) = _
  rw [overlap_eq, inter_self, neighbours_eq gr, card_neighborFinset_eq_degree]

theorem cover15_small (ok : cover15 g rs cs = true) :
    (graph 16 g)ᶜ.CliqueFree 6 := by
  intro S h
  simp only [cover15, Bool.and_eq_true] at ok
  obtain ⟨r, mem, sub⟩ := cover_of_check _ _ _ _ (adj_iff ok.1.1) ok.1.2 S h.isClique
  have test := List.all_eq_true.mp ok.2 r mem
  rw [Bool.and_eq_true, Bool.or_eq_true] at test
  have bound : (setOfMask 16 r).card ≤ 5 := by
    rcases test.2 with small | five
    · exact (small_of_check 16 4 r small).trans (by decide)
    · exact (independent five).card_eq.le
  have bad := (card_le_card sub).trans bound
  rw [h.card_eq] at bad
  exact (by decide : ¬ (6 : ℕ) ≤ 5) bad

theorem core_sound (ok : coreOK g rs cs a value = true) :
    Core a g value ∧ cover15 g rs cs = true := by
  simp only [coreOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨cov, edges⟩, lower⟩, ⟨v, _, hv⟩⟩, score⟩ := ok
  have gr : graphOK 16 g = true := by
    simp only [cover15, Bool.and_eq_true] at cov
    exact cov.1.1
  refine ⟨⟨RamseyMask.triangleFree gr, cover15_small cov, ?_, ?_,
    (tag_eq_fast gr).trans score⟩, cov⟩
  · change total 16 (coreDegree g) = 66 at edges
    rw [total_eq_sum] at edges
    simp only [coreDegree_eq gr, SimpleGraph.sum_degrees_eq_twice_card_edges] at edges
    omega
  · rw [coreDegree_eq gr] at hv
    obtain ⟨w, hw⟩ := (graph 16 g).exists_minimal_degree_vertex
    refine le_antisymm (((graph 16 g).minDegree_le_degree v).trans hv.le) ?_
    rw [hw, ← coreDegree_eq gr]
    exact lower w (by simp)

end RamseySix

namespace RamseySix
open SimpleGraph RamseyMask
open scoped Classical

abbrev Record := List ℕ × ℕ

def Verified (a : ℕ) (P : SimpleGraph (Fin 16) → Prop) (r : Record) : Prop :=
  Core a r.1 r.2 ∧ P (graph 16 r.1)

def Group (a : ℕ) (P : SimpleGraph (Fin 16) → Prop) (records : List Record) : Prop :=
  ∀ r ∈ records, Verified a P r

variable {a n : ℕ} {P : SimpleGraph (Fin 16) → Prop} {records : List Record}

theorem append_groups {xs ys : List Record}
    (left : Group a P xs) (right : Group a P ys) : Group a P (xs ++ ys) :=
  fun r h => (List.mem_append.mp h).elim (left r) (right r)

def diagram (size : records.length = n) (i : Fin n) : SimpleGraph (Fin 16) :=
  graph 16 (records.get (i.cast size.symm)).1

private theorem change_decision (G : SimpleGraph (Fin 16))
    {d e : DecidableRel G.Adj}
    (count : letI := d; G.edgeFinset.card = 33)
    (low : letI := d; G.minDegree = 6-a) :
    letI := e
    G.edgeFinset.card = 33 ∧ G.minDegree = 6-a := by
  cases Subsingleton.elim d e
  exact ⟨count,low⟩

theorem classify (size : records.length = n) (ok : Group a P records)
    (sorted : (records.map Prod.snd).IsChain (· < ·)) :
    (∀ i, (diagram size i).CliqueFree 3 ∧ (diagram size i)ᶜ.CliqueFree 6 ∧
       (diagram size i).edgeFinset.card = 33 ∧ (diagram size i).minDegree = 6-a) ∧
    (∀ i j, i ≠ j → ¬ Nonempty (diagram size i ≃g diagram size j)) ∧
    ∀ i, P (diagram size i) := by
  have facts (i : Fin n) := ok _ (List.get_mem records (i.cast size.symm))
  refine ⟨?_,?_,fun i => (facts i).2⟩
  · intro i
    obtain ⟨tri,small,count,low,_⟩ := (facts i).1
    exact ⟨tri,small,change_decision _ count low⟩
  · rintro i j ne ⟨e⟩
    unfold diagram at e
    have eq := tag_iso e
    rw [(facts i).1.2.2.2.2,(facts j).1.2.2.2.2] at eq
    have order : (records.map Prod.snd).Pairwise (· < ·) := List.isChain_iff_pairwise.mp sorted
    have sep : (records.map Prod.snd).Nodup := order.imp (fun h => ne_of_lt h)
    have len : (records.map Prod.snd).length = n := by rw [List.length_map,size]
    have he : (records.map Prod.snd).get (i.cast len.symm) =
        (records.map Prod.snd).get (j.cast len.symm) := by
      simpa only [List.get_eq_getElem, List.getElem_map, Fin.val_cast] using eq
    exact ne (Fin.ext (congrArg (@Fin.val (records.map Prod.snd).length) (sep.get_inj_iff.mp he)))

end RamseySix

namespace RamseyPivot
open Finset
variable {V R : Type}
    (touch : V → R → Prop) [∀ v, DecidablePred (touch v)]
    (C : R → R → Prop) (order : R → ℕ) (need : V → ℕ)

/-- The residual demand is exact at every column. -/
def Solves (S : Finset R) : Prop :=
  (∀ v, (S.filter (touch v)).card = need v) ∧
  ∀ r ∈ S, ∀ s ∈ S, r ≠ s → C r s

def Eligible (left : ℕ) (r : R) : Prop :=
  ∀ v, (need v = 0 → ¬touch v r) ∧ (need v = left → touch v r)

def rest (r : R) (v : V) := need v - if touch v r then 1 else 0

/-- Only rows meeting the pivot have to come after the chosen row.
Rows missing it can still be selected, whatever their index. -/
def Following (v : V) (r s : R) : Prop :=
  s ≠ r ∧ C r s ∧ (touch v s → order r ≤ order s)

variable {touch C order need} {S P : Finset R} {left : ℕ}

theorem eligible_of_solution (sol : Solves touch C need S) (size : S.card = left)
    {r : R} (hr : r ∈ S) : Eligible touch need left r := by
  intro v
  constructor
  · intro z h
    have pos := Finset.card_pos.mpr (show (S.filter (touch v)).Nonempty from
      ⟨r,mem_filter.mpr ⟨hr,h⟩⟩)
    rw [sol.1, z] at pos
    exact (Nat.lt_irrefl _ pos)
  · intro eq
    have all : S.filter (touch v) = S := Finset.eq_of_subset_of_card_le
      (filter_subset _ _) (by rw [size, sol.1, eq])
    have hit : r ∈ S.filter (touch v) := by rw [all]; exact hr
    exact (mem_filter.mp hit).2

theorem prune (sol : Solves touch C need S) (size : S.card = left)
    (sub : S ⊆ P) (Q : Finset R) (keep : ∀ r ∈ P, Eligible touch need left r → r ∈ Q) :
    S ⊆ Q ∧ left ≤ Q.card ∧ ∀ v, need v ≤ (Q.filter (touch v)).card := by
  have inside : S ⊆ Q := fun r h => keep r (sub h) (eligible_of_solution sol size h)
  refine ⟨inside, size ▸ card_le_card inside, ?_⟩
  intro v
  rw [← sol.1 v]
  exact card_le_card fun r h => mem_filter.mpr ⟨inside (mem_filter.mp h).1, (mem_filter.mp h).2⟩

theorem pivot [DecidableEq R] (sol : Solves touch C need S) (size : S.card = left+1)
    (sub : S ⊆ P) (order : R → ℕ) (v : V) (pos : 0 < need v) :
    ∃ r ∈ P, touch v r ∧ ∃ T : Finset R, insert r T = S ∧ T.card = left ∧
      (∀ s ∈ T, s ∈ P ∧ Following touch C order v r s) ∧
      Solves touch C (rest touch need r) T := by
  have pos' : (S.filter (touch v)).Nonempty := card_pos.mp ((sol.1 v).symm ▸ pos)
  obtain ⟨r, hr, first⟩ := (S.filter (touch v)).exists_min_image order pos'
  obtain ⟨mem,hv⟩ := mem_filter.mp hr
  refine ⟨r, sub mem, hv, S.erase r, insert_erase mem, ?_, ?_, ?_, ?_⟩
  · rw [card_erase_of_mem mem, size, Nat.add_sub_cancel]
  · intro s hs
    obtain ⟨ne,hs⟩ := mem_erase.mp hs
    exact ⟨sub hs, ne, sol.2 r mem s hs ne.symm, fun h => first s (mem_filter.mpr ⟨hs,h⟩)⟩
  · intro w
    have eq := sol.1 w
    rw [← insert_erase mem, filter_insert] at eq
    unfold rest
    by_cases hit : touch w r
    · rw [if_pos hit, card_insert_of_notMem (by simp)] at eq
      rw [if_pos hit, ← eq, Nat.add_sub_cancel]
    · rw [if_neg hit] at eq
      rw [if_neg hit, Nat.sub_zero, eq]
  · intro s hs t ht
    exact sol.2 s (mem_of_mem_erase hs) t (mem_of_mem_erase ht)

end RamseyPivot

namespace RamseyPivot
open Finset

/-- The executable part sees only row keys and machine states, which can
both be natural numbers. Keys are accumulated in reverse selection order. -/
def run {I X : Type} (next : ℕ → X → List (I × X)) (leaf : List I → Bool) :
    ℕ → X → List I → Bool
  | 0, _, picked => leaf picked
  | n+1, x, picked => (next (n+1) x).all fun b => run next leaf n b.2 (b.1 :: picked)

/-- Interpretation of a state. The invariant may depend on the number
of rows still to be chosen. None of these fields is evaluated by run. -/
structure Model (V R I X : Type) where
  pool : X → Finset R
  need : X → V → ℕ
  row : I → R
  order : R → ℕ
  valid : ℕ → X → Prop

variable {V R I X : Type} (touch : V → R → Prop) [∀ v, DecidablePred (touch v)]
    (C : R → R → Prop) (M : Model V R I X)

/-- Only residual rows of a genuine solution must hit a column. The
candidate pool may contain extra rows, including the empty set. -/
def Fit (left : ℕ) (x : X) (S : Finset R) : Prop :=
  M.valid left x ∧ S ⊆ M.pool x ∧ S.card = left ∧ Solves touch C (M.need x) S ∧
  ∀ r ∈ S, ∃ v, touch v r

/-- A single transition with n+1 rows left. Q is the pool after removing
rows forbidden by empty or full columns. Lack of capacity can close the
node before a pivot is supplied. Any positive column works, in particular
the one with least slack. The order test concerns its hitting rows only. -/
def Step (next : ℕ → X → List (I × X)) (n : ℕ) (x : X) : Prop :=
  ∃ Q : Finset R,
    (∀ r ∈ M.pool x, Eligible touch (M.need x) (n+1) r → r ∈ Q) ∧
    (n+1 ≤ (M.pool x).card → n+1 ≤ Q.card →
      (∀ v, M.need x v ≤ (Q.filter (touch v)).card) →
      (∃ v, 0 < M.need x v) →
      ∃ v, 0 < M.need x v ∧ ∀ r ∈ Q, touch v r →
        ∃ b ∈ next (n+1) x, M.row b.1 = r ∧ M.valid n b.2 ∧
          M.need b.2 = rest touch (M.need x) r ∧
          ∀ s ∈ Q, Following touch C M.order v r s → s ∈ M.pool b.2)

variable [DecidableEq R]

def readRows (row : I → R) : List I → Finset R
  | [] => ∅
  | i :: tail => insert (row i) (readRows row tail)

/-- A subtree proves the terminal predicate for every completion of acc. -/
def Covers (goal : Finset R → Prop) (left : ℕ) (x : X) (acc : Finset R) : Prop :=
  ∀ S, Fit touch C M left x S → goal (S ∪ acc)

variable {touch C M} {next : ℕ → X → List (I × X)} {leaf : List I → Bool}
    {goal : Finset R → Prop} {n : ℕ} {x : X} {S acc : Finset R} {picked : List I}

theorem step_fit (cert : Step touch C M next n x) (fit : Fit touch C M (n+1) x S) :
    ∃ b ∈ next (n+1) x, ∃ T, insert (M.row b.1) T = S ∧ Fit touch C M n b.2 T := by
  obtain ⟨_,sub,size,sol,hit⟩ := fit
  obtain ⟨Q,keep,branch⟩ := cert
  obtain ⟨inside,enough,room⟩ := prune sol size sub Q keep
  have initialRoom : n+1 ≤ (M.pool x).card := by rw [← size]; exact card_le_card sub
  have positive : ∃ v, 0 < M.need x v := by
    have pos : 0 < S.card := by rw [size]; exact Nat.zero_lt_succ n
    obtain ⟨r,hr⟩ := card_pos.mp pos
    obtain ⟨v,hv⟩ := hit r hr
    refine ⟨v,?_⟩
    rw [← sol.1 v]
    exact card_pos.mpr ⟨r, mem_filter.mpr ⟨hr,hv⟩⟩
  obtain ⟨v,pos,fork⟩ := branch initialRoom enough room positive
  obtain ⟨r,hr,hv,T,eq,sz,follow,remaining⟩ := pivot sol size inside M.order v pos
  obtain ⟨b,hb,key,good,demand,retain⟩ := fork r hr hv
  refine ⟨b,hb,T,?_,good,?_,sz,?_,?_⟩
  · rw [key,eq]
  · intro s hs
    exact retain s (follow s hs).1 (follow s hs).2
  · rw [demand]
    exact remaining
  · intro s hs
    apply hit s
    rw [← eq]
    exact mem_insert.mpr (Or.inr hs)

/-- Use this rule at a batch boundary. Each child can come from a separate
kernel check without computing any other subtree again. -/
theorem covers_step (cert : M.valid (n+1) x → Step touch C M next n x)
    (children : ∀ b ∈ next (n+1) x, Covers touch C M goal n b.2 (insert (M.row b.1) acc)) :
    Covers touch C M goal (n+1) x acc := by
  intro S fit
  obtain ⟨b,hb,T,eq,fit'⟩ := step_fit (cert fit.1) fit
  have rearrange : S ∪ acc = T ∪ insert (M.row b.1) acc := by
    rw [← eq]
    ext r
    simp [or_assoc, or_comm]
  rw [rearrange]
  exact children b hb T fit'

theorem run_sound (steps : ∀ k y, M.valid (k+1) y → Step touch C M next k y)
    (finish : ∀ keys, leaf keys = true → goal (readRows M.row keys))
    (ok : run next leaf n x picked = true) :
    Covers touch C M goal n x (readRows M.row picked) := by
  induction n generalizing x picked with
  | zero =>
    intro S fit
    have empty := Finset.card_eq_zero.mp fit.2.2.1
    rw [empty,empty_union]
    exact finish picked ok
  | succ n ih =>
    refine covers_step (steps n x) ?_
    intro b hb
    rw [run] at ok
    exact ih (x := b.2) (picked := b.1 :: picked) (List.all_eq_true.mp ok _ hb)

end RamseyPivot

namespace RamseySix
open SimpleGraph Finset RamseyRoot RamseyPivot

variable {I X : Type} {M : RamseyPivot.Model (Fin 16) (Finset (Fin 16)) I X} {x : X}
    {H : SimpleGraph (Fin 16)} [DecidableRel H.Adj] {U : Fin 6 → Finset (Fin 16)}
    [DecidableRel (build H U).Adj] {a : ℕ}

theorem selected_fit (cap : Cap (build H U) a) (valid : admissible H U 6)
    (sizes : ∀ i, (U i).card = 5) (cols : ∀ v, H.degree v + (hits U v).card = 6)
    (ha : a ≤ 4) (init : M.valid 6 x) (need : M.need x = fun v => 6 - H.degree v)
    (cover : ∀ r, Allowed H a r → r ∈ M.pool x) :
    Fit (fun (v : Fin 16) (r : Finset (Fin 16)) => v ∈ r) (Compatible H a) M 6 x (selected U) := by
  obtain ⟨_,sub,size,sol⟩ := selected_pool cap valid sizes cols ha (M.pool x) cover
  refine ⟨init,sub,size,?_,?_⟩
  · rw [need]
    exact sol
  · intro r hr
    obtain ⟨i,rfl⟩ := mem_selected.mp hr
    have pos : 0 < (U i).card := by rw [sizes i]; decide
    exact card_pos.mp pos

theorem solve_selected {goal : Finset (Finset (Fin 16)) → Prop}
    (cap : Cap (build H U) a) (valid : admissible H U 6)
    (sizes : ∀ i, (U i).card = 5) (cols : ∀ v, H.degree v + (hits U v).card = 6)
    (ha : a ≤ 4) (init : M.valid 6 x) (need : M.need x = fun v => 6 - H.degree v)
    (cover : ∀ r, Allowed H a r → r ∈ M.pool x)
    (cert : Covers (fun (v : Fin 16) (r : Finset (Fin 16)) => v ∈ r)
      (Compatible H a) M goal 6 x ∅) :
    goal (selected U) := by
  have fit := selected_fit cap valid sizes cols ha init need cover
  simpa only [union_empty] using cert _ fit

end RamseySix

namespace RamseyNext
open SimpleGraph RamseyPivot RamseyMask RamseySix

structure State where
  need : Fin 16 → ℕ
  rows : List ℕ

/-- Remove rows on empty columns and require them on full columns.
Other columns cost no scan of the candidate list. -/
def trim (left : ℕ) (need : Fin 16 → ℕ) (rows : List ℕ) : List (Fin 16) → List ℕ
  | [] => rows
  | v :: vs =>
    if need v = 0 then (trim left need rows vs).filter fun r => !r.testBit v.val
    else if need v = left then (trim left need rows vs).filter fun r => r.testBit v.val
    else trim left need rows vs

def column (rows : List ℕ) (v : Fin 16) : List ℕ :=
  rows.filter fun r => r.testBit v.val

/-- A positive value is one plus the slack. Zero means a deficient column,
which closes the branch even if another column has exactly enough hits. -/
def cost (need : Fin 16 → ℕ) (rows : List ℕ) (v : Fin 16) : ℕ :=
  (column rows v).length + 1 - need v

def prefer (v : Fin 16) (d : ℕ) : Option (Fin 16 × ℕ) → Option (Fin 16 × ℕ)
  | none => some (v,d)
  | some p => if d ≤ p.2 then some (v,d) else some p

def selectColumn (need : Fin 16 → ℕ) (rows : List ℕ) :
    List (Fin 16) → Option (Fin 16 × ℕ)
  | [] => none
  | v :: vs =>
    if need v = 0 then selectColumn need rows vs
    else if cost need rows v = 0 then some (v,0)
    else prefer v (cost need rows v) (selectColumn need rows vs)

def child (safe : ℕ → ℕ → Bool) (need : Fin 16 → ℕ) (rows : List ℕ)
    (v : Fin 16) (r : ℕ) : State where
  need w := need w - if r.testBit w.val then 1 else 0
  rows := rows.filter fun s =>
    s != r && (!s.testBit v.val || decide (r ≤ s)) && safe r s

def branches (safe : ℕ → ℕ → Bool) (need : Fin 16 → ℕ) (rows : List ℕ) :
    Option (Fin 16 × ℕ) → List (ℕ × State)
  | none => []
  | some (v,d) =>
    if d = 0 then []
    else (column rows v).map fun r => (r,child safe need rows v r)

def afterTrim (safe : ℕ → ℕ → Bool) (left : ℕ) (need : Fin 16 → ℕ) (rows : List ℕ) :=
  if left ≤ rows.length then branches safe need rows (selectColumn need rows (List.finRange 16))
  else []

def next (safe : ℕ → ℕ → Bool) (left : ℕ) (x : State) : List (ℕ × State) :=
  if left ≤ x.rows.length then
    afterTrim safe left x.need (trim left x.need x.rows (List.finRange 16))
  else []

/- The set interpretation and numerical order are used only in the proof. -/

def pool (rows : List ℕ) := (rows.map (maskSet 16)).toFinset

theorem mem_pool {rows : List ℕ} {r : Finset (Fin 16)} :
    r ∈ pool rows ↔ ∃ m ∈ rows, maskSet 16 m = r := by
  simp only [pool,List.mem_toFinset,List.mem_map]

theorem pool_le (rows : List ℕ) : (pool rows).card ≤ rows.length := by
  simpa only [pool,List.length_map] using List.toFinset_card_le (rows.map (maskSet 16))

theorem column_le (rows : List ℕ) (v : Fin 16) :
    ((pool rows).filter (fun r => v ∈ r)).card ≤ (column rows v).length := by
  refine (Finset.card_le_card ?_).trans (pool_le (column rows v))
  intro r hr
  obtain ⟨h,hv⟩ := Finset.mem_filter.mp hr
  obtain ⟨m,hm,rfl⟩ := mem_pool.mp h
  exact mem_pool.mpr ⟨m,List.mem_filter.mpr ⟨hm,mem_maskSet.mp hv⟩,rfl⟩

private theorem mask_eq {r s : ℕ} (hr : r < 2^16) (hs : s < 2^16)
    (e : maskSet 16 r = maskSet 16 s) : r = s := by
  have eq : r % 2^16 = s % 2^16 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
    by_cases hj : j < 16
    · let v : Fin 16 := ⟨j,hj⟩
      have same : r.testBit j = true ↔ s.testBit j = true := by
        change r.testBit v.val = true ↔ s.testBit v.val = true
        rw [← mem_maskSet (i := v),← mem_maskSet (i := v),e]
      have bits : r.testBit j = s.testBit j := by
        by_cases h : r.testBit j = true
        · exact h.trans (same.mp h).symm
        · exact (Bool.eq_false_iff.mpr h).trans
            (Bool.eq_false_iff.mpr (fun k => h (same.mpr k))).symm
      rw [bits]
    · simp [hj]
  exact (Nat.mod_eq_of_lt hr).symm.trans (eq.trans (Nat.mod_eq_of_lt hs))

open scoped Classical in
noncomputable def code (r : Finset (Fin 16)) : ℕ :=
  if h : ∃ m : ℕ, m < 2^16 ∧ maskSet 16 m = r then Classical.choose h else 0

theorem code_mask {r : ℕ} (hr : r < 2^16) : code (maskSet 16 r) = r := by
  have h : ∃ m : ℕ, m < 2^16 ∧ maskSet 16 m = maskSet 16 r := ⟨r,hr,rfl⟩
  rw [code,dif_pos h]
  exact mask_eq (Classical.choose_spec h).1 hr (Classical.choose_spec h).2

noncomputable def model (base : List ℕ) :
    RamseyPivot.Model (Fin 16) (Finset (Fin 16)) ℕ State where
  pool x := pool x.rows
  need := State.need
  row := maskSet 16
  order := code
  valid _ x := ∀ m ∈ x.rows, m ∈ base

theorem initial (base : List ℕ) (need : Fin 16 → ℕ) :
    (model base).valid 6 ⟨need,base⟩ := fun _ h => h

variable {left : ℕ} {need : Fin 16 → ℕ} {rows : List ℕ} {r : ℕ}

private theorem trim_subset (vs : List (Fin 16)) (hr : r ∈ trim left need rows vs) :
    r ∈ rows := by
  induction vs with
  | nil => exact hr
  | cons v vs ih =>
    rw [trim] at hr
    split at hr
    · exact ih (List.mem_filter.mp hr).1
    · split at hr
      · exact ih (List.mem_filter.mp hr).1
      · exact ih hr

private theorem trim_keeps (vs : List (Fin 16)) (hr : r ∈ rows)
    (ok : Eligible (fun (v : Fin 16) (s : Finset (Fin 16)) => v ∈ s)
      need left (maskSet 16 r)) : r ∈ trim left need rows vs := by
  induction vs with
  | nil => exact hr
  | cons v vs ih =>
    rw [trim]
    split
    · rename_i hz
      have miss : r.testBit v.val = false :=
        Bool.eq_false_iff.mpr (fun bit => (ok v).1 hz (mem_maskSet.mpr bit))
      exact List.mem_filter.mpr ⟨ih,by simp [miss]⟩
    · split
      · rename_i full
        exact List.mem_filter.mpr ⟨ih,mem_maskSet.mp ((ok v).2 full)⟩
      · exact ih

/-- Soundness needs a positive demand and a nonzero cost, independently
of how the ties are broken. -/
private theorem select_spec (room : ∀ v, need v ≤ (column rows v).length)
    (vs : List (Fin 16)) :
    (selectColumn need rows vs = none ∧ ∀ v ∈ vs, need v = 0) ∨
    ∃ v d, selectColumn need rows vs = some (v,d) ∧ 0 < need v ∧ 0 < d := by
  induction vs with
  | nil => exact Or.inl ⟨rfl,by simp⟩
  | cons v vs ih =>
    rw [selectColumn]
    by_cases zero : need v = 0
    · rw [if_pos zero]
      rcases ih with ⟨absent,all⟩ | picked
      · exact Or.inl ⟨absent,by simpa [zero] using all⟩
      · exact Or.inr picked
    · have pos : 0 < need v := Nat.pos_of_ne_zero zero
      have good : 0 < cost need rows v := by
        unfold cost
        have bound := room v
        omega
      rw [if_neg zero,if_neg (Nat.ne_of_gt good)]
      right
      rcases ih with ⟨absent,_⟩ | ⟨w,d,picked,pw,pd⟩
      · rw [absent,prefer]
        exact ⟨v,_,rfl,pos,good⟩
      · rw [picked,prefer]
        split
        · exact ⟨v,_,rfl,pos,good⟩
        · exact ⟨w,d,rfl,pw,pd⟩

variable {H : SimpleGraph (Fin 16)} {a : ℕ} {base : List ℕ} {safe : ℕ → ℕ → Bool}

set_option maxRecDepth 6000 in
/-- Only compatibility on the initial table is required. Every recursive
candidate still belongs to that table. Duplicated entries can only make
the two length-based capacity tests weaker. -/
theorem steps (bounded : ∀ m ∈ base, m < 2^16)
    (safeOK : ∀ r ∈ base, ∀ s ∈ base,
      Compatible H a (maskSet 16 r) (maskSet 16 s) → safe r s = true)
    (n : ℕ) (x : State) (valid : (model base).valid (n+1) x) :
    Step (fun (v : Fin 16) (s : Finset (Fin 16)) => v ∈ s)
      (Compatible H a) (model base) (next safe) n x := by
  let q := trim (n+1) x.need x.rows (List.finRange 16)
  have prior (m : ℕ) (h : m ∈ q) : m ∈ base :=
    valid m (trim_subset (List.finRange 16) h)
  refine ⟨pool q,?_,?_⟩
  · intro r hr ok
    change r ∈ pool x.rows at hr
    obtain ⟨m,hm,rfl⟩ := mem_pool.mp hr
    exact mem_pool.mpr ⟨m,trim_keeps (List.finRange 16) hm ok,rfl⟩
  intro raw enough room positive
  have beforeTrim : n+1 ≤ x.rows.length := raw.trans (pool_le x.rows)
  have enoughRows : n+1 ≤ q.length := enough.trans (pool_le q)
  have bounds (v : Fin 16) : x.need v ≤ (column q v).length :=
    (room v).trans (column_le q v)
  obtain ⟨v,d,chosen,pos,nonzero⟩ :
      ∃ v d, selectColumn x.need q (List.finRange 16) = some (v,d) ∧
        0 < x.need v ∧ 0 < d := by
    rcases select_spec bounds (List.finRange 16) with ⟨_,all⟩ | found
    · obtain ⟨w,hw⟩ := positive
      exact (Nat.ne_of_gt hw (all w (by simp))).elim
    · exact found
  have expand : next safe (n+1) x =
      (column q v).map (fun m => (m,child safe x.need q v m)) := by
    rw [next,if_pos beforeTrim,afterTrim,if_pos enoughRows,chosen,branches,
      if_neg (Nat.ne_of_gt nonzero)]
  refine ⟨v,pos,?_⟩
  intro r hr hv
  obtain ⟨m,hm,rfl⟩ := mem_pool.mp hr
  refine ⟨(m,child safe x.need q v m),?_,rfl,?_,?_,?_⟩
  · rw [expand]
    exact List.mem_map.mpr ⟨m,List.mem_filter.mpr ⟨hm,mem_maskSet.mp hv⟩,rfl⟩
  · intro t ht
    change t ∈ (child safe x.need q v m).rows at ht
    exact prior t (List.mem_filter.mp ht).1
  · change (child safe x.need q v m).need =
      rest (fun (w : Fin 16) (s : Finset (Fin 16)) => w ∈ s) x.need (maskSet 16 m)
    funext w
    simp [child,rest]
  · intro s hs follow
    obtain ⟨t,ht,rfl⟩ := mem_pool.mp hs
    obtain ⟨ne,compat,order⟩ := follow
    have diff : t ≠ m := fun eq => ne (congrArg (maskSet 16) eq)
    have accept := safeOK m (prior m hm) t (prior t ht) compat
    have later (bit : t.testBit v.val = true) : m ≤ t := by
      have le := order (mem_maskSet.mpr bit)
      simp only [model] at le
      exact Nat.le_trans (code_mask (bounded m (prior m hm))).ge
        (Nat.le_trans le (code_mask (bounded t (prior t ht))).le)
    change maskSet 16 t ∈ pool (child safe x.need q v m).rows
    refine mem_pool.mpr ⟨t,List.mem_filter.mpr ⟨ht,?_⟩,rfl⟩
    simp only [Bool.and_eq_true,bne_iff_ne,Bool.or_eq_true,decide_eq_true_eq]
    refine ⟨⟨diff,?_⟩,accept⟩
    by_cases bit : t.testBit v.val = true
    · exact Or.inr (later bit)
    · exact Or.inl (by simp [Bool.eq_false_iff.mpr bit])

end RamseyNext

namespace RamseySix
open SimpleGraph RamseyRoot RamseyMask RamseyPivot

def search (g rs : List ℕ) (a : ℕ) (tight blocked : List Pair15)
    (leaf : List ℕ → Bool) : Bool :=
  run (RamseyNext.next (safePair (fiveRows rs) a)) leaf 6
    ⟨demand g, candidates g rs a tight blocked⟩ []

variable {g rs cs : List ℕ} {a : ℕ} {tight blocked : List Pair15}

theorem search_sound {U : Fin 6 → Finset (Fin 16)}
    [DecidableRel (build (graph 16 g) U).Adj]
    {goal : Finset (Finset (Fin 16)) → Prop} {leaf : List ℕ → Bool}
    (cap : Cap (build (graph 16 g) U) a) (valid : admissible (graph 16 g) U 6)
    (sizes : ∀ i, (U i).card = 5)
    (cols : ∀ v, (graph 16 g).degree v + (hits U v).card = 6)
    (ha : a ≤ 4)
    (ok : cover15 g rs cs = true) (filters : filtersOK g a tight blocked = true)
    (finish : ∀ keys, leaf keys = true → goal (readRows (maskSet 16) keys))
    (tested : search g rs a tight blocked leaf = true) :
    goal (selected U) := by
  let base := candidates g rs a tight blocked
  have bound (m : ℕ) (h : m ∈ base) : m < 2^16 :=
    (fiveRows_valid ok (List.mem_filter.mp h).1).1
  have gr : graphOK 16 g = true := by
    simp only [cover15, Bool.and_eq_true] at ok
    exact ok.1.1
  refine solve_selected (M := RamseyNext.model base) (x := ⟨demand g,base⟩)
    cap valid sizes cols ha (RamseyNext.initial _ _) (demand_eq gr)
    (fun R h => RamseyNext.mem_pool.mpr (candidates_cover ok filters R h)) ?_
  exact run_sound (picked := []) (M := RamseyNext.model base) (n := 6)
    (x := ⟨demand g,base⟩)
    (RamseyNext.steps (safe := safePair (fiveRows rs) a) bound
      (fun _ _ _ _ h => safePair_ok ok h)) finish tested

end RamseySix

namespace RamseySix
open SimpleGraph Finset RamseyRoot
open scoped Classical

theorem from_middle {n d : ℕ} {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph (V)) [DecidableRel G.Adj] (x : V)
    (deg : G.degree x = d) (tri : G.CliqueFree 3) (small : Gᶜ.CliqueFree 7)
    (H : SimpleGraph (Fin n)) (e : H ≃g G.induce (Gᶜ.neighborSet x)) :
    ∃ U : Fin d → Finset (Fin n), admissible H U 6 ∧ Nonempty (build H U ≃g G) := by
  let p := e.toEquiv
  let q : Fin d ≃ G.neighborSet x := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, G.card_neighborSet_eq_degree x, deg])
  have core (u v : Fin n) : G.Adj (p u) (p v) ↔ H.Adj u v := e.map_rel_iff
  have out (u : Fin n) : Gᶜ.Adj x (p u) := (p u).property
  have hit (i : Fin d) : G.Adj x (q i) := (q i).property
  have sep (u : Fin n) (i : Fin d) : (p u).val ≠ (q i).val := by
    intro eq
    exact (out u).2 (eq.symm ▸ hit i)
  let f : Nodes n d → V
    | none => x
    | some (.inl u) => p u
    | some (.inr i) => q i
  have inj : Function.Injective f := by
    rintro (_ | (u | i)) (_ | (v | j)) h
    · rfl
    · exact ((out v).1 h).elim
    · exact ((hit j).ne h).elim
    · exact ((out u).1 h.symm).elim
    · rw [p.injective (Subtype.ext h)]
    · exact (sep u j h).elim
    · exact ((hit i).ne h.symm).elim
    · exact (sep v i h.symm).elim
    · rw [q.injective (Subtype.ext h)]
  have onto : Function.Surjective f := by
    intro y
    by_cases eq : x = y
    · exact ⟨none, eq⟩
    by_cases adj : G.Adj x y
    · obtain ⟨i, hi⟩ := q.surjective ⟨y, adj⟩
      exact ⟨some (.inr i), congrArg Subtype.val hi⟩
    · obtain ⟨u, hu⟩ := p.surjective ⟨y, show Gᶜ.Adj x y from ⟨eq, adj⟩⟩
      exact ⟨some (.inl u), congrArg Subtype.val hu⟩
  let U := fun i : Fin d => univ.filter fun u : Fin n => G.Adj (p u) (q i)
  have memU (u : Fin n) (i : Fin d) : u ∈ U i ↔ G.Adj (p u) (q i) := by simp [U]
  have iso : build H U ≃g G := by
    refine ⟨Equiv.ofBijective f ⟨inj, onto⟩, ?_⟩
    rintro (_ | (u | i)) (_ | (v | j))
    · exact iff_false_intro (G.loopless.irrefl x)
    · exact iff_false_intro (out v).2
    · exact iff_true_intro (hit j)
    · exact iff_false_intro (fun h => (out u).2 (SimpleGraph.Adj.symm h))
    · exact core u v
    · exact (memU u j).symm
    · exact iff_true_intro (hit i).symm
    · exact (G.adj_comm _ _).trans (memU v i).symm
    · exact iff_false_intro fun edge => tri {x, (q i).val, (q j).val}
        (is3Clique_triple_iff.mpr ⟨hit i, hit j, edge⟩)
  have c : (build H U)ᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv iso.toEmbedding
  exact ⟨U, necessary _ _ (CliqueFree.comap iso.toEmbedding.isContained tri)
    (CliqueFree.comap c.isContained small), ⟨iso⟩⟩

theorem six_rebuild {H : SimpleGraph (Fin 16)} [DecidableRel H.Adj] {a : ℕ}
    (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj] (x : Fin 23)
    (tri : G.CliqueFree 3) (small : Gᶜ.CliqueFree 7) (reg : G.IsRegularOfDegree 6)
    (cap : Cap G a) (e : H ≃g G.induce (Gᶜ.neighborSet x)) :
    ∃ U : Fin 6 → Finset (Fin 16), admissible H U 6 ∧
      (∀ i, (U i).card = 5) ∧ (∀ v, H.degree v + (hits U v).card = 6) ∧
      Cap (build H U) a ∧ Nonempty (build H U ≃g G) := by
  obtain ⟨U,valid,⟨p⟩⟩ := from_middle G x (reg x) tri small H e
  have regular (v : Nodes 16 6) : (build H U).degree v = 6 := by
    rw [← p.degree_eq]
    exact reg _
  refine ⟨U,valid,?_,?_,cap_transfer p.symm cap,⟨p⟩⟩
  · intro i
    have h := regular (row i)
    rw [row_degree] at h
    omega
  · intro v
    rw [← old_degree]
    exact regular _

end RamseySix

namespace RamseySix
open RamseyPivot RamseyMask Finset

def listed (sets : List (List ℕ)) (keys : List ℕ) : Bool :=
  sets.any fun q => keys.all (fun i => q.contains i) && q.all (fun i => keys.contains i)

theorem reads (r : Finset (Fin 16)) (keys : List ℕ) :
    r ∈ readRows (maskSet 16) keys ↔ ∃ i ∈ keys, maskSet 16 i = r := by
  induction keys with
  | nil => simp [readRows]
  | cons i keys ih =>
    rw [readRows, mem_insert, ih]
    constructor
    · rintro (rfl | ⟨k,h,e⟩)
      · exact ⟨i,List.mem_cons_self,rfl⟩
      · exact ⟨k,List.mem_cons_of_mem _ h,e⟩
    · rintro ⟨k,h,e⟩
      rcases List.mem_cons.mp h with rfl | hk
      · exact .inl e.symm
      · exact .inr ⟨_,hk,e⟩

theorem listed_sound {sets : List (List ℕ)}
    (keys : List ℕ) (hit : listed sets keys = true) :
    ∃ q ∈ sets, readRows (maskSet 16) q = readRows (maskSet 16) keys := by
  simp only [listed,List.any_eq_true,Bool.and_eq_true,List.all_eq_true,
    List.contains_iff_mem] at hit
  obtain ⟨q,hq,sub,sup⟩ := hit
  refine ⟨q,hq,Finset.ext fun r => ?_⟩
  rw [reads,reads]
  exact ⟨fun ⟨i,h,e⟩ => ⟨i,sup _ h,e⟩,fun ⟨i,h,e⟩ => ⟨i,sub _ h,e⟩⟩

end RamseySix

namespace RamseySix
open SimpleGraph Finset RamseyRoot RamseyMask RamseyPivot
open scoped Classical

def decoded (q : List ℕ) (i : Fin 6) : Finset (Fin 16) :=
  maskSet 16 (q[i.val]?.getD 0)

theorem relabel {q : List ℕ} {U : Fin 6 → Finset (Fin 16)}
    (length : q.length = 6) (inj : Function.Injective U)
    (eq : readRows (maskSet 16) q = selected U) :
    ∃ p : Equiv.Perm (Fin 6), U = decoded q ∘ p := by
  have occurs (i : Fin 6) : ∃ j : Fin 6, decoded q j = U i := by
    have mem : U i ∈ readRows (maskSet 16) q := by
      rw [eq]
      exact mem_selected.mpr ⟨i,rfl⟩
    obtain ⟨r, hr, value⟩ := (reads _ q).mp mem
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hr
    refine ⟨⟨j.val, by rw [← length]; exact j.isLt⟩, ?_⟩
    change maskSet 16 (q[j.val]?.getD 0) = _
    rw [List.getElem?_eq_getElem j.isLt]
    exact value
  choose p hp using occurs
  have pinj : Function.Injective p := by
    intro i j same
    exact inj ((hp i).symm.trans ((congrArg (decoded q) same).trans (hp j)))
  exact ⟨Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card p).mpr ⟨pinj,rfl⟩), funext fun i => (hp i).symm⟩

theorem extension_cover {g rs cs : List ℕ} {a : ℕ} {tight blocked : List Pair15}
    {sets : List (List ℕ)} (ha : a ≤ 4)
    (ok : cover15 g rs cs = true) (filters : filtersOK g a tight blocked = true)
    (length : ∀ q ∈ sets, q.length = 6)
    (tested : search g rs a tight blocked (listed sets) = true)
    (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj] (x : Fin 23)
    (tri : G.CliqueFree 3) (small : Gᶜ.CliqueFree 7) (reg : G.IsRegularOfDegree 6)
    (cap : Cap G a) (e : graph 16 g ≃g G.induce (Gᶜ.neighborSet x)) :
    ∃ q ∈ sets, Nonempty (build (graph 16 g) (decoded q) ≃g G) := by
  obtain ⟨U,valid,sizes,cols,bound,⟨iso⟩⟩ := six_rebuild G x tri small reg cap e
  obtain ⟨q,mem,h⟩ := search_sound
    (goal := fun S => ∃ q ∈ sets, readRows (maskSet 16) q = S)
    bound valid sizes cols ha ok filters (listed_sound (sets := sets)) tested
  obtain ⟨p,rfl⟩ := relabel (length _ mem) (rows_injective bound sizes ha) h
  exact ⟨q,mem,⟨(permuteIso _ _ p).symm.trans iso⟩⟩

end RamseySix

/- Check a relabelling from a rooted extension to a graph given by masks.
    The permutation lists core vertices, then neighbours, then the root. -/
namespace RamseyFour
open SimpleGraph RamseyRoot RamseyMask

variable {n d : Nat}

private def nodes (n d : Nat) : List (Nodes n d) :=
  none :: ((List.finRange n).map (fun x => some (.inl x)) ++
           (List.finRange d).map (fun i => some (.inr i)))

private theorem mem_nodes (x : Nodes n d) : x ∈ nodes n d := by
  rcases x with _ | (x | i) <;> simp [nodes]

private def idx : Nodes n d → Nat
  | none => n + d
  | some (.inl x) => x.val
  | some (.inr i) => n + i.val

private def edgeBit (a : List Nat) (i j : Nat) : Bool :=
  i != j && (a[i]?.getD 0).testBit j && (a[j]?.getD 0).testBit i

private theorem edgeBit_iff (a : List Nat) (i j : Fin n) :
    (graph n a).Adj i j ↔ edgeBit a i.val j.val = true := by
  have ne : i ≠ j ↔ i.val ≠ j.val := ⟨Fin.val_ne_of_ne, Fin.ne_of_val_ne⟩
  simp only [graph, edgeBit, ne, Bool.and_eq_true, bne_iff_ne, and_assoc]

private def buildBit (a r : List Nat) : Nodes n d → Nodes n d → Bool
  | some (.inl x), some (.inl y) => edgeBit a x.val y.val
  | some (.inl x), some (.inr i) => (r[i.val]?.getD 0).testBit x.val
  | some (.inr i), some (.inl x) => (r[i.val]?.getD 0).testBit x.val
  | none, some (.inr _) => true
  | some (.inr _), none => true
  | _, _ => false

private theorem buildBit_iff (a r : List Nat) (i j : Nodes n d) :
    (build (graph n a) (fun k : Fin d => maskSet n (r[k.val]?.getD 0))).Adj i j ↔
      buildBit a r i j = true := by
  rcases i with _ | (x | u) <;> rcases j with _ | (y | v) <;>
    simp [build, buildBit, edgeBit_iff]

def checkRoot (n d : Nat) (a r b p : List Nat) : Bool :=
  (nodes n d).all fun i =>
    let u := p[idx i]?.getD (n + d + 1)
    decide (u < n + d + 1) && (nodes n d).all fun j =>
      let v := p[idx j]?.getD (n + d + 1)
      (decide (i = j) || u != v) && (edgeBit b u v == buildBit a r i j)

theorem iso_of_checkRoot {a r b p : List Nat} (ok : checkRoot n d a r b p = true) :
    Nonempty (graph (n + d + 1) b ≃g
      build (graph n a) (fun j : Fin d => maskSet n (r[j.val]?.getD 0))) := by
  simp only [checkRoot, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at ok
  let f : Nodes n d → Fin (n + d + 1) := fun i =>
    ⟨p[idx i]?.getD (n + d + 1), (ok i (mem_nodes i)).1⟩
  have injective : Function.Injective f := by
    intro i j hij
    exact ((ok i (mem_nodes i)).2 j (mem_nodes j)).1.resolve_right
      (fun h => h (congrArg Fin.val hij))
  let e := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨injective, by simp [Nodes]⟩)
  have forward : build (graph n a) (fun j : Fin d => maskSet n (r[j.val]?.getD 0)) ≃g
      graph (n + d + 1) b := by
    refine ⟨e, ?_⟩
    intro i j
    change (graph (n + d + 1) b).Adj (f i) (f j) ↔ _
    rw [edgeBit_iff, buildBit_iff]
    exact iff_of_eq (congrArg (fun z : Bool => z = true)
      (((ok i (mem_nodes i)).2 j (mem_nodes j)).2))
  exact ⟨forward.symm⟩

end RamseyFour

namespace RamseySix
open SimpleGraph RamseyRoot RamseyFour RamseyMask
open scoped Classical

abbrev Obstruction := List ℕ × List ℕ × ℕ

def blockedLeaf (g : List ℕ) (entry : Obstruction) : Bool :=
  checkRoot 16 6 g entry.1 entry.2.1 (List.range 23) && independentOK 23 entry.2.1 7 entry.2.2

def noExtension (g : List ℕ) (a : ℕ) : Prop :=
  ∀ (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj],
    G.CliqueFree 3 → Gᶜ.CliqueFree 7 → G.IsRegularOfDegree 6 →
    ∀ x, Cap G a → ¬ Nonempty (graph 16 g ≃g G.induce (Gᶜ.neighborSet x))

theorem reject {g rs cs : List ℕ} {a : ℕ} {tight blocked : List Pair15}
    (entries : List Obstruction) (ha : a ≤ 4)
    (ok : cover15 g rs cs = true) (filters : filtersOK g a tight blocked = true)
    (facts : entries.all (fun e => (e.1.length == 6) && blockedLeaf g e) = true)
    (tested : search g rs a tight blocked (listed (entries.map Prod.fst)) = true) :
    noExtension g a := by
  intro G _ tri small reg x cap h
  obtain ⟨e⟩ := h
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq, blockedLeaf] at facts
  have len : ∀ q ∈ entries.map Prod.fst, q.length = 6 := by
    intro q h
    obtain ⟨entry, mem, rfl⟩ := List.mem_map.mp h
    exact (facts entry mem).1
  obtain ⟨q,mem,⟨f⟩⟩ := extension_cover ha ok filters len tested G x tri small reg cap e
  obtain ⟨⟨q,b,m⟩,hit,rfl⟩ := List.mem_map.mp mem
  obtain ⟨_,hroot,bad⟩ := facts _ hit
  obtain ⟨p⟩ := iso_of_checkRoot hroot
  let iso : graph 23 b ≃g G := p.trans f
  let t : (graph 23 b)ᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv iso.toEmbedding
  exact CliqueFree.comap t.isContained small _ (independent bad)

end RamseySix

namespace RamseySix
open RamseyMask SimpleGraph
open scoped Classical

-- The endpoints are u and v. The middle vertex z is ignored for the
-- common-neighbour and edge tests, so a single triple covers all three cases.
def failOK (g : List ℕ) (a : ℕ) (u v z : Fin 16) : Bool :=
  let c := overlap (neighbours g u) (neighbours g v)
  let need := demand g u + demand g v
  decide (u ≠ v) && (
    decide (a < c) ||
    ((neighbours g u).testBit v.val && decide (6 < need)) ||
    ((neighbours g u).testBit z.val && (neighbours g z).testBit v.val &&
      decide (6 + a < need + demand g z + c)))

variable {g rs cs : List ℕ} {a : ℕ} {u v z : Fin 16}

theorem fail_capacity (gr : graphOK 16 g = true) (bad : failOK g a u v z = true) :
    ¬ Capacity (graph 16 g) a := by
  intro cap
  have edge (i j : Fin 16) :
      (neighbours g i).testBit j.val = true ↔ (graph 16 g).Adj i j :=
    (adj_iff gr i j).symm
  simp only [failOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    edge, demand_eq gr, overlap_eq, neighbours_eq gr] at bad
  obtain ⟨ne, hit⟩ := bad
  rcases hit with (common | ⟨uv, excessive⟩) | ⟨⟨uz, zv⟩, excessive⟩
  · exact common.not_ge (cap.common u v ne)
  · exact excessive.not_ge (cap.edge uv)
  · exact excessive.not_ge (cap.two_step ne uz zv)

theorem fail_sound (ok : cover15 g rs cs = true) (bad : failOK g a u v z = true) :
    noExtension g a := by
  rintro G _ tri small reg x cap ⟨e⟩
  obtain ⟨U, valid, _, cols, bound, _⟩ := six_rebuild G x tri small reg cap e
  simp only [cover15, Bool.and_eq_true] at ok
  exact fail_capacity ok.1.1 bad (capacity bound valid.1 cols)

end RamseySix

namespace RamseySix
open SimpleGraph RamseyRoot RamseyFour RamseyMask

/-- In the two obstruction cases b uses the core, six rows and root in that
order. In the hit case p sends those same positions to vertices of bank[i]. -/
inductive Outcome where
  | indep (b : List ℕ) (m : ℕ)
  | over (b : List ℕ) (u v : Fin 23)
  | hit (i : ℕ) (p : List ℕ)

abbrev Ending := List ℕ × Outcome

def outcomeOK (bank : List (List ℕ)) (g : List ℕ) (a : ℕ) (q : List ℕ) : Outcome → Bool
  | .indep b m =>
    checkRoot 16 6 g q b (List.range 23) && independentOK 23 b 7 m
  | .over b u v =>
    checkRoot 16 6 g q b (List.range 23) &&
      decide (u ≠ v ∧ a < ((graph 23 b).neighborFinset u ∩ (graph 23 b).neighborFinset v).card)
  | .hit i p =>
    decide (i < bank.length) && checkRoot 16 6 g q (bank[i]?.getD []) p

def endsOK (bank : List (List ℕ)) (g rs cs : List ℕ) (a : ℕ)
    (tight blocked : List Pair15) (entries : List Ending) : Bool :=
  decide (a ≤ 4) && cover15 g rs cs && filtersOK g a tight blocked &&
  entries.all (fun e => (e.1.length == 6) && outcomeOK bank g a e.1 e.2) &&
  search g rs a tight blocked (listed (entries.map Prod.fst))

def Accepts (bank : List (List ℕ)) (a : ℕ) (D : SimpleGraph (Fin 16)) : Prop :=
  ∀ (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj],
    G.CliqueFree 3 → Gᶜ.CliqueFree 7 → G.IsRegularOfDegree 6 →
    ∀ x, Cap G a → Nonempty (D ≃g G.induce (Gᶜ.neighborSet x)) →
      ∃ i : Fin bank.length, Nonempty (graph 23 (bank.get i) ≃g G)

variable {bank : List (List ℕ)} {g rs cs : List ℕ} {a : ℕ}
    {tight blocked : List Pair15} {entries : List Ending}

theorem outcome_sound {q : List ℕ} {reason : Outcome}
    (ok : outcomeOK bank g a q reason = true)
    {G : SimpleGraph (Fin 23)} [DecidableRel G.Adj] (small : Gᶜ.CliqueFree 7)
    (cap : Cap G a) (f : build (graph 16 g) (decoded q) ≃g G) :
    ∃ i : Fin bank.length, Nonempty (graph 23 (bank.get i) ≃g G) := by
  cases reason with
  | indep b m =>
    rw [outcomeOK,Bool.and_eq_true] at ok
    obtain ⟨p⟩ := iso_of_checkRoot ok.1
    let iso : graph 23 b ≃g G := p.trans f
    let t : (graph 23 b)ᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv iso.toEmbedding
    exact (CliqueFree.comap t.isContained small _ (independent ok.2)).elim
  | «over» b u v =>
    rw [outcomeOK,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨test,ne,large⟩ := ok
    obtain ⟨p⟩ := iso_of_checkRoot test
    let iso : graph 23 b ≃g G := p.trans f
    exact (Nat.not_lt_of_ge (cap_transfer iso.symm cap u v ne) large).elim
  | hit i p =>
    rw [outcomeOK,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨hi,test⟩ := ok
    rw [List.getElem?_eq_getElem hi] at test
    obtain ⟨iso⟩ := iso_of_checkRoot test
    exact ⟨⟨i,hi⟩,⟨iso.trans f⟩⟩

/-- Separate hypotheses allow the search and terminal table to be checked
in distinct kernel calls. The leaf list can be empty. -/
theorem accepts_of (ha : a ≤ 4)
    (ok : cover15 g rs cs = true) (filters : filtersOK g a tight blocked = true)
    (facts : entries.all (fun e => (e.1.length == 6) && outcomeOK bank g a e.1 e.2) = true)
    (tested : search g rs a tight blocked (listed (entries.map Prod.fst)) = true) :
    Accepts bank a (graph 16 g) := by
  intro G _ tri small reg x cap h
  obtain ⟨e⟩ := h
  simp only [List.all_eq_true,Bool.and_eq_true,beq_iff_eq] at facts
  have len : ∀ q ∈ entries.map Prod.fst, q.length = 6 := by
    intro q hq
    obtain ⟨entry,mem,rfl⟩ := List.mem_map.mp hq
    exact (facts entry mem).1
  obtain ⟨q,mem,⟨f⟩⟩ := extension_cover ha ok filters len tested G x tri small reg cap e
  obtain ⟨entry,hit,rfl⟩ := List.mem_map.mp mem
  exact outcome_sound (facts entry hit).2 small cap f

theorem ends_sound (ok : endsOK bank g rs cs a tight blocked entries = true) :
    Accepts bank a (graph 16 g) := by
  simp only [endsOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨ha,cover⟩,filters⟩,facts⟩,tested⟩ := ok
  exact accepts_of ha cover filters facts tested

end RamseySix

namespace RamseySix
open SimpleGraph
open scoped Classical

theorem dead_fast {g rs cs : List ℕ} {a t : ℕ} {u v z : Fin 16}
    (ok : coreOK g rs cs a t = true) (bad : failOK g a u v z = true) :
    Verified a (Accepts [] a) (g,t) := by
  obtain ⟨core,cover⟩ := core_sound ok
  refine ⟨core,?_⟩
  intro G _ tri small reg x cap iso
  exact (fail_sound cover bad G tri small reg x cap iso).elim

-- coreOK certifies the cover, so the extension test need only verify
-- the remaining filters, terminal obstructions and exhaustive search.
def rejectOK (g rs : List ℕ) (a : ℕ) (tight blocked : List Pair15)
    (entries : List Ending) : Bool :=
  decide (a ≤ 4) && filtersOK g a tight blocked &&
  entries.all (fun e => (e.1.length == 6) && outcomeOK [] g a e.1 e.2) &&
  search g rs a tight blocked (listed (entries.map Prod.fst))

theorem dead_full {g rs cs : List ℕ} {a t : ℕ}
    {tight blocked : List Pair15} {entries : List Ending}
    (ok : coreOK g rs cs a t = true)
    (ends : rejectOK g rs a tight blocked entries = true) :
    Verified a (Accepts [] a) (g,t) :=
  by
    simp only [rejectOK,Bool.and_eq_true,decide_eq_true_eq] at ends
    obtain ⟨⟨⟨ha,filters⟩,facts⟩,tested⟩ := ends
    obtain ⟨core,cover⟩ := core_sound ok
    exact ⟨core,accepts_of ha cover filters facts tested⟩

-- The concrete mask and the abstract family may use different decisions.
private theorem tag_bounds {G : SimpleGraph (Fin 16)} {d e : DecidableRel G.Adj}
    {t lo hi : ℕ} (score : @tag G d = t) (bounds : lo ≤ t ∧ t < hi) :
    lo ≤ @tag G e ∧ @tag G e < hi := by
  rw [Subsingleton.elim e d, score]
  exact bounds

theorem dead_leaf {a n lo hi : ℕ} {records : List Record}
    (size : records.length = n) (checked : Group a (Accepts [] a) records)
    (order : (records.map Prod.snd).IsChain (· < ·))
    (rangeOK : records.all (fun r => decide (lo ≤ r.2 ∧ r.2 < hi)) = true) :
    ∃ B : Fin n → SimpleGraph (Fin 16),
      (∀ i, (lo ≤ tag (B i) ∧ tag (B i) < hi) ∧
        ((B i).CliqueFree 3 ∧ (B i)ᶜ.CliqueFree 6 ∧
          (B i).edgeFinset.card = 33 ∧ (B i).minDegree = 6-a) ∧
        ∀ (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj],
          G.CliqueFree 3 → Gᶜ.CliqueFree 7 → G.IsRegularOfDegree 6 →
          ∀ x, (∀ u v, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ a) →
            ¬ Nonempty (B i ≃g G.induce (Gᶜ.neighborSet x))) ∧
      ∀ i j, i ≠ j → ¬ Nonempty (B i ≃g B j) := by
  obtain ⟨good,distinct,blocked⟩ := classify size checked order
  refine ⟨diagram size,?_,distinct⟩
  intro i
  refine ⟨?_,good i,?_⟩
  · have mem := List.get_mem records (i.cast size.symm)
    exact tag_bounds (checked _ mem).1.2.2.2.2
      (of_decide_eq_true (List.all_eq_true.mp rangeOK _ mem))
  · intro G _ tri small reg x cap iso
    obtain ⟨j,_⟩ := blocked i G tri small reg x cap iso
    exact Fin.elim0 j

end RamseySix

namespace RamseySix

inductive Barrier where
  | localFail (u v z : Fin 16)
  | searchFail (tight blocked : List Pair15) (entries : List Ending)

structure BlockedInput where
  masks : List ℕ
  score : ℕ
  rows : List ℕ
  barrier : Barrier

def entry (p : BlockedInput) : Record := (p.masks,p.score)

-- Compute the columns from the rows. The same cover checker still verifies
-- every column bit and all independent sets of the core.
def columns15 (rs : List ℕ) := (List.range 16).map (fun i => RamseyMask.column i rs)

def blockedOK (a : ℕ) (p : BlockedInput) : Bool :=
  coreOK p.masks p.rows (columns15 p.rows) a p.score &&
  match p.barrier with
  | .localFail u v z => failOK p.masks a u v z
  | .searchFail tight blocked entries => rejectOK p.masks p.rows a tight blocked entries

theorem blocked_sound {a : ℕ} {p : BlockedInput} (h : blockedOK a p = true) :
    Verified a (Accepts [] a) (entry p) := by
  obtain ⟨g,t,rs,b⟩ := p
  cases b with
  | localFail u v z =>
    rw [blockedOK,Bool.and_eq_true] at h
    exact dead_fast (u := u) (v := v) (z := z) h.1 h.2
  | searchFail tight blocked entries =>
    rw [blockedOK,Bool.and_eq_true] at h
    exact dead_full (tight := tight) (blocked := blocked) (entries := entries) h.1 h.2

theorem batch_sound {a : ℕ} {ps : List BlockedInput}
    (checked : ps.all (blockedOK a) = true) : Group a (Accepts [] a) (ps.map entry) := by
  intro r mem
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
  exact blocked_sound (List.all_eq_true.mp checked p hp)

end RamseySix

namespace RamseySix

def q0 : List BlockedInput := [
  ⟨[2368,1664,16664,34852,4644,9240,49281,12354,12293,40978,49186,20489,35216,17312,11332,5704],500626440,[346,677,1177,1368,1432,1669,1673,1864,1928,2150,2386,2402,2660,2724,2912,2976,3408,3472,3652,3716,3904,3968,4135,4198,4645,4708,5637,5641,5700,5704,8219,8282,9241,9304,10310,10322,11332,11344,12295,12299,12358,12362,13317,13321,13380,13384,16411,16537,16666,16792,17033,17057,17288,17312,20491,20515,21001,21025,32807,32933,34854,34980,35090,35106,35216,35232,40967,40979,43014,43026,49171,49187,49297,49313,49426,49442,49552,49568],.searchFail [] [] []⟩,
  ⟨[1408,2624,16664,34852,5156,8728,41090,20545,12293,49186,49169,12298,35216,18784,9860,5704],506536328,[410,601,856,920,1190,1418,1442,1864,1928,2149,2629,2641,2896,2960,3172,3236,3424,3488,3652,3716,3904,3968,4135,4197,4677,4681,5158,5220,5700,5704,8219,8346,8729,8856,9350,9354,9860,9864,12295,12299,12805,12809,13318,13322,13828,13832,16411,16473,16666,16728,18513,18529,18768,18784,20491,20515,20553,20577,32807,32934,33170,33186,34853,34980,35216,35232,40967,40979,41094,41106,49171,49187,49426,49442,51217,51233,51472,51488],.searchFail [] [] []⟩]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem h0 : Group 3 (Accepts [] 3) (q0.map entry) :=
  batch_sound (by decide +kernel)

def q2 : List BlockedInput := [
  ⟨[33794,18433,8400,4320,4388,8728,33036,16908,17488,34976,12545,12802,35864,19492,41346,21057],537094272,[781,782,1234,1250,1550,1562,1618,2257,2273,2317,2341,2465,3280,3296,4321,4322,4389,4390,4513,4514,4869,4870,8401,8402,8729,8730,8785,8786,8969,8970,12481,12482,12673,12674,12865,12866,13057,13058,16909,16921,16977,17932,17944,18000,18445,18457,18469,18513,18529,19468,19480,19492,19536,19552,20517,20577,20997,21057,33038,33062,33186,33806,33818,33830,33938,33954,35084,35108,35232,35852,35864,35876,35984,36000,40986,41106,41226,41346],.searchFail [(0,1)] [] []⟩,
  ⟨[14,51201,37889,8961,21056,25216,9360,2400,49288,32824,18500,5250,10260,36968,1330,8966],590969312,[62,110,158,310,358,838,1082,1178,1329,1330,2108,2156,2353,2356,2401,2404,2881,2884,4202,4449,4450,4929,4930,5162,5258,5409,5410,5761,5762,5889,5890,8342,8470,8838,8966,9361,9362,9489,9490,9857,9858,9985,9986,10513,10516,11009,11012,16524,18508,19009,19012,21057,21121,25217,25220,27137,27140,33841,33848,33937,33944,34865,34872,34913,34920,36961,36968,37921,37928,38017,38024,51265,51272,53313,53320,53377,53384],.searchFail [] [(3,15),(9,13)] []⟩]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem h2 : Group 3 (Accepts [] 3) (q2.map entry) :=
  batch_sound (by decide +kernel)

def q4 : List BlockedInput := [
  ⟨[33794,2561,49344,32944,18696,20552,8484,5132,4688,24834,24705,12306,35232,36416,1588,12301],781795776,[565,689,721,1078,1294,1318,1588,2317,2341,2465,2573,2597,2633,2721,2753,3340,3364,3596,3620,3656,4621,4629,4681,4689,5134,5142,5194,5202,5644,5652,5704,5712,8245,8246,8369,8370,8461,8462,8485,8486,8609,8610,12301,12302,12309,12310,18505,18625,18697,18817,20553,20554,24841,24842,24961,24962,28681,28682,32946,32978,33186,33456,33488,33842,33874,34082,34352,34384,35232,35488,35520,36128,36384,36416,49346,49538,51392,51584],.searchFail [(0,1)] [(3,12),(7,15)] []⟩,
  ⟨[8198,38913,17921,1328,16968,20616,13328,10784,14344,32916,32844,16770,354,33217,34868,26114],794865184,[206,310,358,406,454,865,866,1329,1330,1425,1426,1825,1826,2633,2657,3121,3617,5265,6665,7185,7681,8206,8246,9266,9762,10292,11312,11808,14348,14356,14856,15376,15872,16585,16586,16833,16834,16969,16970,17217,17218,17793,17794,18177,18178,20617,21001,21633,22017,25098,26114,29192,30208,32969,32972,33073,33076,33121,33124,33169,33172,33217,33220,34865,34868,34889,34892,34913,34916,37001,37004,37009,37012,38921,38924,38929,38932],.searchFail [] [(2,15),(9,14)] []⟩]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem h4 : Group 3 (Accepts [] 3) (q4.map entry) :=
  batch_sound (by decide +kernel)

def q6 : List BlockedInput := [
  ⟨[14,37377,35841,24833,2496,19072,25104,9264,33304,354,20612,4148,11266,37064,33896,24838],1029930176,[62,110,206,358,454,1082,1130,1377,1378,2250,2497,2498,3146,3393,3394,4156,4204,4300,4449,4452,4545,4548,4636,4748,8246,8486,9265,9266,9505,9506,9745,11521,11522,11777,16774,18817,18818,19073,20865,20868,21009,21012,21121,21124,24598,24838,25105,25108,26881,26882,27137,33841,33848,33889,33896,34321,34328,35009,35016,35457,35464,35905,35912,36353,36360,36913,36920,36961,36968,37057,37064,37393,37400,37505,37512],.searchFail [] [(3,15),(13,14)] []⟩,
  ⟨[2688,1344,35872,50192,10280,16916,57346,24833,36994,36897,8206,4117,27392,5328,4328,844],1084114104,[333,341,361,654,662,716,724,844,852,1361,1377,1744,1872,2218,2280,2408,2698,2760,2888,3296,3424,3776,3904,4111,4119,4139,4173,4181,4201,4238,4246,4266,4300,4308,4328,5201,5217,5328,5344,8207,8235,8461,8489,8718,8972,10282,10536,10762,11016,16407,16661,16918,17172,17681,18192,20224,24583,24837,25094,25348,27138,27392,34978,36000,36883,36899,37010,37026,37905,37921,38032,38048,40995,43042,49171,50193,52224,57347,59394],.searchFail [] [(7,12),(13,14)] []⟩]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem h6 : Group 3 (Accepts [] 3) (q6.map entry) :=
  batch_sound (by decide +kernel)

def q8 : List BlockedInput := [
  ⟨[33794,18433,8248,4676,33540,20612,16776,34912,5200,17432,8961,12418,35112,52228,8802,12433],1093121504,[901,902,1082,1138,1178,2105,2161,2345,2629,2657,2821,2849,3128,3184,4677,4678,4741,4742,5190,5202,5254,5266,8249,8250,8305,8306,8345,8346,8489,8490,8585,8586,8801,8802,8993,8994,9089,9090,12369,12370,12433,12434,12865,12866,12929,12930,16537,16773,16777,17560,18457,18693,18697,19480,20613,20625,21636,21648,33066,33350,33378,33542,33570,33834,33862,33890,35112,35396,35424,35588,35616,35880,35908,35936,51460,51464,52228,52232],.searchFail [(0,1)] [(7,12),(11,15)] []⟩,
  ⟨[14,35841,37377,24833,18816,12608,17056,9296,32824,3140,4738,8722,17444,34984,36952,24838],1134008736,[62,94,174,570,682,1084,1116,2220,3116,3148,3393,3396,4186,4634,4746,4993,4994,6465,6529,8278,8518,9297,9300,9537,9540,12369,12370,12609,12610,12817,12818,13057,13058,16550,16774,17057,17058,17281,17282,18593,18596,18817,18820,19489,19492,19713,19716,24838,25345,25346,25857,25860,33329,33336,33441,33448,33841,33848,33873,33880,34977,34984,35873,35880,35905,35912,36945,36952,37393,37400,37505,37512,38977,38984,39041,39048],.searchFail [] [(3,15),(8,13),(8,14)] []⟩]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem h8 : Group 3 (Accepts [] 3) (q8.map entry) :=
  batch_sound (by decide +kernel)

def q10 : List BlockedInput := [
  ⟨[33794,18433,12336,8416,33348,780,4376,38920,34912,17456,12801,8578,17604,19468,45570,16785],1164730016,[709,710,781,782,901,902,1202,1222,1250,1294,1306,1414,1426,2573,2629,4377,4378,4873,4874,6169,6193,6665,8369,8370,8417,8418,8593,8594,8897,8898,9089,9090,12337,12338,12561,12562,13057,13058,16561,16581,16609,16653,16665,16773,16785,17584,17604,17632,17676,17688,17796,17808,18445,18457,18481,18501,18529,19468,19480,19504,19524,19552,33294,33350,33806,33862,33890,35340,35396,35852,35908,35936,37386,38944,39432,41058,41538,45090,45570],.searchFail [(0,1)] [(10,14),(12,13)] []⟩,
  ⟨[33794,18433,8360,4180,41480,33348,16680,17156,35008,1200,12801,12546,52232,19476,12482,4401],1179214304,[1110,1194,1202,1234,1302,1322,1330,2133,2217,2225,2257,2629,3156,3240,3248,3280,4181,4182,4273,4274,4305,4306,4373,4374,4401,4402,4677,4678,4869,4870,8361,8362,8489,8490,8969,8970,12449,12450,12481,12482,12577,12578,12865,12866,13057,13058,16661,16681,16689,17157,17161,17684,17704,17712,18453,18473,18481,18949,18953,19476,19496,19504,33350,33862,33930,33986,35396,35908,35976,36032,41098,41154,41482,41538,51716,51720,52228,52232],.searchFail [(0,1)] [(11,14),(12,13)] []⟩]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem h10 : Group 3 (Accepts [] 3) (q10.map entry) :=
  batch_sound (by decide +kernel)

def q12 : List BlockedInput := [
  ⟨[33794,18433,12384,12432,360,660,17428,34856,43024,21536,8769,4482,35340,17676,41538,20865],1183233984,[361,362,661,662,781,782,841,842,901,902,961,962,1174,1294,1322,1414,2153,2573,2581,2633,4449,4450,4545,4546,5266,5410,5506,8849,8850,8897,8898,10337,10769,10817,12385,12386,12433,12434,12481,12482,16533,16653,16681,16773,17556,17676,17704,17796,18445,18453,18473,19468,19476,19496,20625,20769,20865,21648,21792,21888,32874,33294,33302,33354,33806,33814,33834,34920,35340,35348,35400,35852,35860,35880,41058,41490,41538,43104,43536,43584],.searchFail [(0,1)] [(6,13),(7,12),(10,14),(11,15)] []⟩,
  ⟨[33536,3200,49232,10816,10276,4304,300,49186,24641,17417,12802,4122,52256,34072,4996,12421],1216073600,[47,302,806,1069,1165,1177,1233,1324,1420,1432,2852,2948,3109,3205,3265,3364,3460,4111,4123,4179,4237,4249,4305,4366,4378,4492,4504,4690,4816,4870,4882,4996,5008,8231,8742,10277,10373,10433,10788,10884,10944,12295,12355,12421,12481,12806,12866,12932,12992,16411,16427,16467,17433,17449,17489,19489,19521,24611,24643,26657,26689,33050,33066,33362,33554,33570,34072,34088,35392,35616,36128,49178,49194,49234,50200,50216,50256,52256,52288],.searchFail [] [(7,12),(14,15)] []⟩]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem h12 : Group 3 (Accepts [] 3) (q12.map entry) :=
  batch_sound (by decide +kernel)

def q14 : List BlockedInput := [
  ⟨[33536,3200,49232,10816,8740,4304,1068,49186,26625,16409,12354,4362,52256,34072,4996,12421],1220300480,[47,302,806,1069,1165,1177,1324,1420,1432,1828,1924,2257,3109,3205,3217,3620,3716,4111,4123,4179,4237,4249,4305,4366,4378,4434,4492,4504,4560,4870,4930,4996,5056,8231,8742,10277,10373,10433,10788,10884,10944,12295,12355,12421,12481,12806,12866,12932,12992,16411,16427,16467,17433,17449,18513,19473,19489,24611,24643,26657,26689,33050,33066,33106,33570,33602,34072,34088,34592,35392,36384,49178,49194,49234,50200,50216,51280,52240,52256],.searchFail [] [(7,12),(14,15)] []⟩,
  ⟨[35328,1408,49200,24736,10372,2124,4896,32794,24642,17473,12802,4145,52288,34072,4876,12421],1295593216,[79,91,1101,1113,1221,1293,1305,1329,1413,1441,2126,2574,2828,2948,3148,3268,3340,3460,4111,4123,4147,4365,4377,4401,4485,4513,4622,4634,4658,4876,4888,4912,4996,5024,8263,8389,10310,10436,10758,10884,12295,12323,12421,12449,12806,12834,12932,12960,16435,16467,17457,17489,17569,17601,19648,24611,24643,24737,24769,26690,26816,32858,33306,33330,33560,33584,33880,34072,34096,34890,35338,35592,35912,36104,49202,49234,50224,50256,51266,52288],.searchFail [] [(4,15),(6,14),(7,13),(9,12)] []⟩]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem h14 : Group 3 (Accepts [] 3) (q14.map entry) :=
  batch_sound (by decide +kernel)

def q16 : List BlockedInput := [
  ⟨[35328,1408,33120,25664,12864,10372,2076,49186,24582,17425,4618,4193,52240,33080,5000,12421],1306852032,[31,59,157,313,409,1173,1329,1377,1425,1473,2078,2204,2456,2574,2700,2952,3220,3472,4111,4139,4195,4237,4393,4449,4489,4545,4622,4650,4706,4748,4904,4960,5000,5056,9349,9409,10758,10884,11396,12295,12355,12421,12481,12806,12866,12932,12992,16407,16435,16483,17429,17457,17505,18454,19476,24583,24643,25605,25665,26630,27652,32826,33080,33322,33378,33576,33632,34096,34144,34842,35096,35338,35592,36112,49202,49250,50224,50272,51218,52240],.searchFail [] [(2,13),(5,15),(9,12),(10,14)] []⟩,
  ⟨[34304,18688,32856,16548,8740,4376,5380,10760,32866,16529,10305,5250,51296,50320,12810,12549],1540061632,[91,167,211,227,1190,1574,2137,2329,4123,4231,4243,4377,4485,4497,5146,5254,5266,5400,5508,5520,5638,5642,5892,5896,8231,8267,8291,8742,8778,8802,10277,10313,10337,10501,10505,10788,10824,10848,11012,11016,12295,12299,12549,12553,12806,12810,13060,13064,16549,16593,16609,16773,16785,17572,17796,17808,18469,18513,18529,18693,18705,32858,32978,32994,33354,33378,33818,33938,33954,34314,34338,34904,35400,35424,49360,49376,50320,50336,51280,51296],.searchFail [] [(6,15),(7,14),(8,12),(9,13)] []⟩]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem h16 : Group 3 (Accepts [] 3) (q16.map entry) :=
  batch_sound (by decide +kernel)

def q18 : List BlockedInput := [
  ⟨[8576,33284,17410,37904,8296,6288,17168,33825,6209,12354,2188,42272,17192,18961,45124,18570],2064454816,[107,109,557,812,908,916,1123,2123,2125,2250,2252,2573,2581,2700,2708,5139,5187,6163,6165,6211,6213,6290,6292,6338,6340,8298,8300,8394,8396,8490,8492,8586,8588,9314,9506,12482,12484,13378,16427,16682,16778,16786,16937,17192,17288,17296,17427,17443,17682,17698,17937,17953,18192,18208,18443,18451,18570,18578,18953,18961,19080,19088,32869,33301,33317,33556,33572,33889,34321,34337,34576,34592,36885,36933,37905,37953,41060,41252,42080,42272,45124,46144],.searchFail [(1,2)] [(6,12),(6,13),(7,11),(9,14),(10,15)] []⟩,
  ⟨[34304,18688,32992,16592,33064,16916,6156,9228,4626,8481,6273,9282,25920,39552,36906,24597],2081155584,[211,227,481,722,1550,1558,1618,2317,2345,2465,4111,4119,4139,4243,4259,4622,4630,4754,6157,6165,6185,6289,6305,6668,6676,6800,8207,8215,8235,8275,8291,8461,8489,8545,9230,9238,9258,9298,9314,9484,9512,9568,16593,16833,17104,17940,18000,18453,18577,18693,18817,18964,19088,24597,24657,24837,24897,25620,25680,25860,25920,32994,33248,33474,33834,33890,34088,34144,34314,34370,35112,35232,36906,37026,37386,37506,38952,39072,39432,39552],.searchFail [] [(4,14),(5,15),(10,13),(11,12)] []⟩]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem h18 : Group 3 (Accepts [] 3) (q18.map entry) :=
  batch_sound (by decide +kernel)

def q20 : List BlockedInput := [
  ⟨[336,4256,8712,49156,35329,3330,7169,25602,24609,5140,33504,24688,49730,35204,6536,13336],2316197760,[244,248,342,346,468,472,681,744,842,968,1302,1306,2571,2697,2826,2952,3079,3083,3334,3338,4261,4265,4276,4280,4500,4504,5396,5400,6277,6281,6532,6536,7173,7177,7428,7432,8282,8312,8715,8745,8778,8808,9227,9242,12329,12344,13321,13336,16470,16500,17415,17430,24658,24688,25091,25121,25154,25184,25603,25618,32933,32996,33094,33220,33441,33504,33602,33728,34823,34949,35078,35204,35331,35457,35586,35712,49159,49189,49222,49252,49667,49697,49730,49760],.searchFail [(2,3)] [(8,11),(9,15),(10,12),(13,14)] []⟩,
  ⟨[608,400,36872,24580,20994,41217,22529,41986,3106,3089,21376,41792,9300,6312,33880,18596],2371341600,[244,248,405,409,468,472,614,618,740,744,964,968,1126,1130,1140,1144,2197,2201,2228,2232,3079,3083,3093,3097,3110,3114,3124,3128,4489,4650,4776,5000,6155,6186,6281,6312,8469,8532,8774,9028,9223,9237,9286,9300,16773,16934,17060,17284,18439,18470,18565,18596,20865,21026,21152,21376,22531,22562,22657,22688,24583,24837,25094,25348,33049,33112,33354,33608,33803,33817,33866,33880,36875,37129,37386,37640,41233,41296,41538,41792,41987,42001,42050,42064],.searchFail [(2,3)] [(4,10),(5,11),(12,14),(13,15)] []⟩]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem h20 : Group 3 (Accepts [] 3) (q20.map entry) :=
  batch_sound (by decide +kernel)

def q22 : List BlockedInput := [
  ⟨[10244,5128,33025,16898,41056,20624,2448,1632,20548,41096,57474,53313,10530,5649,3368,3604],2426782560,[403,409,611,614,787,803,1129,1132,1305,1321,1633,1636,1809,1825,2198,2204,2450,2456,2582,2598,2834,2850,3100,3116,3352,3368,3604,3620,3856,3872,4249,4252,5145,5148,5193,5196,5649,5652,5697,5700,8294,8300,10278,10284,10374,10380,10530,10536,10626,10632,16531,16534,16915,16918,16963,16966,20625,20628,21009,21012,21057,21060,24646,24710,32867,32873,33059,33065,33155,33161,36937,37001,41058,41064,41250,41256,41346,41352,49219,49283,53313,53377,57410,57474],.searchFail [(0,2),(1,3)] [(8,11),(9,10),(12,14),(13,15)] []⟩,
  ⟨[400,33344,17440,2160,49161,36876,24586,7169,10753,5378,8836,49544,25248,38208,6228,10290],2675596192,[398,406,434,468,496,724,752,1330,1392,2629,2644,2657,2672,3107,3122,3169,3184,4111,4366,4374,4436,5131,5386,5394,5456,6151,6166,6213,6228,7171,7186,7233,7248,8207,8334,8342,8370,8717,8844,8852,8880,10247,10262,10275,10290,10757,10772,10785,10800,16778,16802,17419,17443,17674,17698,24587,24611,24714,24738,25097,25121,25224,25248,33164,33220,33293,33349,33420,33476,36877,36933,37132,37188,37897,37953,38152,38208,49544,49673,49800,50185,50440],.searchFail [] [(3,14),(3,15),(4,11),(9,13),(10,12)] []⟩]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem h22 : Group 3 (Accepts [] 3) (q22.map entry) :=
  batch_sound (by decide +kernel)

def q24 : List BlockedInput := [
  ⟨[4176,8352,33032,16900,11265,7170,17665,35330,10308,5256,33392,16816,41505,20754,43080,21636],2697772672,[244,248,425,440,598,628,1291,1417,2567,2630,3079,3083,4182,4186,4308,4312,4378,4504,5386,5512,6214,6218,7174,7178,8357,8361,8420,8424,8741,8804,9349,9353,10757,10820,11269,11273,16549,16564,16801,16816,16903,16918,16933,16948,17155,17170,17185,17200,17415,17541,17667,17793,20502,20628,20754,20880,21510,21636,21762,21888,32858,32888,33035,33050,33065,33080,33362,33392,33539,33554,33569,33584,34827,34890,35331,35394,41001,41064,41505,41568,43017,43080,43521,43584],.searchFail [(2,3)] [(8,14),(9,15),(10,12),(11,13)] []⟩,
  ⟨[2368,1664,51216,50208,1316,2584,41089,20546,20497,40994,8218,4133,43392,22080,8588,4684],2710143624,[334,358,653,665,844,908,1189,1380,1444,1669,1860,1924,2138,2378,2648,2712,2888,2952,3904,3968,4111,4123,4135,4174,4186,4198,4621,4633,4684,4696,5157,5220,5637,5700,8207,8219,8231,8333,8345,8357,8462,8486,8588,8612,10266,10392,10506,10632,18514,19024,20032,20499,20515,20562,20578,21009,21072,21537,21600,22017,22080,33953,34208,36224,40979,40995,41105,41121,41250,41376,43026,43152,43266,43392,49171,49187,50209,51218,52224],.searchFail [] [(6,12),(7,13),(12,14),(13,15)] []⟩]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem h24 : Group 3 (Accepts [] 3) (q24.map entry) :=
  batch_sound (by decide +kernel)

def q26 : List BlockedInput := [
  ⟨[8576,33284,17410,12384,21056,17160,2200,33857,6177,8242,6276,42304,34072,18953,41012,22658],2837012672,[410,412,908,1051,1075,1123,1306,2075,2077,2099,2101,2202,2204,2226,2228,2573,2700,4195,4197,4677,6179,6181,6306,6308,6661,6788,8370,8372,8594,8596,9266,9314,9490,9538,12386,12388,12450,12452,16778,17288,17419,17475,17674,17730,17929,17985,18184,18240,18443,18570,18953,19080,20547,21057,22531,22658,23041,23168,32797,32821,32869,33052,33293,33349,33548,33604,33817,33841,33889,34072,34313,34369,34568,34624,41012,41060,41236,41284,42032,42080,42256,42304],.searchFail [(1,2)] [(5,13),(7,11),(9,14),(10,15),(11,12)] []⟩,
  ⟨[36866,24577,1544,2308,20640,41040,1440,2640,20552,41092,22596,42120,9489,6690,34066,18977],2868518400,[421,422,601,602,1193,1194,1441,1442,1561,1562,1577,1578,1809,1810,1825,1826,2133,2134,2325,2326,2341,2342,2641,2642,2833,2834,2849,2850,4262,4266,4650,4682,6182,6214,6690,6722,8277,8281,8469,8581,9241,9353,9489,9601,16549,16553,16937,16969,18469,18501,18977,19009,20644,20648,21032,21064,22564,22596,23072,23104,24645,24649,24709,24713,32854,32858,33046,33158,33818,33930,34066,34178,36934,36938,36998,37002,41044,41048,41236,41348,42008,42120,42256,42368],.searchFail [(0,1),(2,3)] [(8,10),(9,11),(12,14),(13,15)] []⟩]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem h26 : Group 3 (Accepts [] 3) (q26.map entry) :=
  batch_sound (by decide +kernel)

def q28 : List BlockedInput := [
  ⟨[32960,1552,16672,2160,40970,33804,20489,8961,6276,20610,10274,50440,41792,21648,10820,6193],2883022112,[817,880,1236,1549,1557,1620,1801,1809,1872,2246,2260,2274,2288,2581,2609,2644,2672,4111,4238,5133,5141,5260,5268,6151,6165,6179,6193,6278,6292,6306,6320,8207,8459,8483,8546,8717,8969,8993,9056,10247,10275,10310,10338,10757,10785,10820,10848,16651,16675,16689,17673,17681,20491,20515,20529,20618,20642,20656,21513,21521,21640,21648,32910,32966,33932,33988,34316,34372,34568,34624,40974,41030,41226,41282,41484,41540,41736,41792,49290,49418,50312,50440],.searchFail [] [(3,15),(5,11),(7,12),(9,13),(12,14)] []⟩,
  ⟨[35328,1408,33048,10308,2212,8528,4648,49170,16422,17473,12802,4121,52288,50216,13184,12421],3901488000,[1189,1193,1221,1305,1361,1417,1473,2598,2724,3236,3268,3520,4123,4135,4139,4261,4265,4377,4489,4634,4646,4650,4772,4776,4888,5000,8263,8275,8389,8529,8641,10310,10436,10688,10758,10884,11136,12295,12307,12421,12561,12673,12806,12818,12932,13072,13184,16411,16423,16427,16455,16467,17433,17445,17449,17477,17489,18470,18502,19492,19524,33306,33322,33560,34072,34128,35362,35584,36160,49178,49194,49234,50200,50216,50256,51234,51266,52256,52288],.searchFail [] [(9,12),(10,14),(12,13),(14,15)] []⟩]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem h28 : Group 3 (Accepts [] 3) (q28.map entry) :=
  batch_sound (by decide +kernel)

def q30 : List BlockedInput := [
  ⟨[4192,8336,33032,16900,3138,3201,16657,33314,10308,5256,41520,20784,43521,21762,43080,21636],9935073856,[409,614,1291,1417,2567,2630,3079,3083,3142,3146,3205,3209,3268,3272,4198,4202,4394,4408,4504,5190,5194,5316,5320,5386,5512,8341,8345,8725,8756,8804,10373,10377,10436,10440,10757,10820,16533,16785,16903,16917,16934,16948,17155,17169,17186,17200,17415,17541,17667,17793,20518,20532,20628,20770,20784,20880,21510,21636,21762,21888,32874,33035,33049,33066,33080,33378,33539,33553,33570,33584,34827,34890,35331,35394,40985,41016,41064,41489,41520,41568,43017,43080,43521,43584],.searchFail [(2,3)] [(6,11),(7,10),(8,14),(9,15),(10,12),(11,13),(12,14),(13,15)] []⟩]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem h30 : Group 3 (Accepts [] 3) (q30.map entry) :=
  batch_sound (by decide +kernel)

def completeList := (((((q0.map entry) ++ (q2.map entry)) ++ ((q4.map entry) ++ (q6.map entry))) ++ (((q8.map entry) ++ (q10.map entry)) ++ ((q12.map entry) ++ (q14.map entry)))) ++ ((((q16.map entry) ++ (q18.map entry)) ++ ((q20.map entry) ++ (q22.map entry))) ++ (((q24.map entry) ++ (q26.map entry)) ++ ((q28.map entry) ++ (q30.map entry)))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem completeGroup : Group 3 (Accepts [] 3) completeList :=
  (append_groups (append_groups (append_groups (append_groups h0 h2) (append_groups h4 h6)) (append_groups (append_groups h8 h10) (append_groups h12 h14))) (append_groups (append_groups (append_groups h16 h18) (append_groups h20 h22)) (append_groups (append_groups h24 h26) (append_groups h28 h30))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem completeBlock : Claim.H1 :=
  dead_leaf (a := 3) (records := completeList) (n := 31) (lo := 500626440) (hi := 9935073857)
    (by decide +kernel) completeGroup (by decide +kernel) (by decide +kernel)
end RamseySix

end Blocked23

namespace Assemble23
open SimpleGraph Finset
open scoped Classical

namespace RamseySmall

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {k : ℕ}

-- An independent k-set among the non-neighbours extends by the deleted vertex.
theorem peel (G : SimpleGraph V) (h3 : G.CliqueFree 3)
    (hk : Gᶜ.CliqueFree (k + 1)) (v : V) :
    (G.induce (Gᶜ.neighborSet v)).CliqueFree 3 ∧
    (G.induce (Gᶜ.neighborSet v))ᶜ.CliqueFree k := by
  have eq : (G.induce (Gᶜ.neighborSet v))ᶜ = Gᶜ.induce (Gᶜ.neighborSet v) := by
    ext x y
    change (x ≠ y ∧ ¬G.Adj x.val y.val) ↔ (x.val ≠ y.val ∧ ¬G.Adj x.val y.val)
    exact ⟨fun h => ⟨fun e => h.1 (Subtype.ext e), h.2⟩,
      fun h => ⟨fun e => h.1 (congrArg Subtype.val e), h.2⟩⟩
  rw [eq, cliqueFree_induce_iff, cliqueFree_induce_iff]
  refine ⟨h3.cliqueFreeOn, ?_⟩
  intro t ht hc
  exact hk (insert v t) (hc.insert (fun _ hb => ht hb))

end RamseySmall

section
variable (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj]

private theorem adjacent_zero (tri : G.CliqueFree 3) {x y : Fin 23} (xy : G.Adj x y) :
    (G.neighborFinset x ∩ G.neighborFinset y).card = 0 := by
  rw [Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty]
  apply Finset.disjoint_left.mpr
  intro z xz yz
  exact tri {x, y, z} (is3Clique_triple_iff.mpr
    ⟨xy, (G.mem_neighborFinset x z).mp xz, (G.mem_neighborFinset y z).mp yz⟩)

-- From x choose one of six first edges and any of five non-returning
-- second edges. The endpoint is a non-neighbour since there are no triangles.
theorem two_step_sum (reg : G.IsRegularOfDegree 6) (tri : G.CliqueFree 3) (x : Fin 23) :
    (∑ y ∈ Gᶜ.neighborFinset x, (G.neighborFinset x ∩ G.neighborFinset y).card) = 30 := by
  have by_end (y : Fin 23) : G.neighborFinset x ∩ G.neighborFinset y =
      (G.neighborFinset x).filter (fun u => G.Adj u y) := by
    ext u
    rw [mem_inter, mem_filter, G.mem_neighborFinset y u, G.adj_comm y u]
  have by_middle (u : Fin 23) (hu : u ∈ G.neighborFinset x) :
      (Gᶜ.neighborFinset x).filter (fun y => G.Adj u y) = (G.neighborFinset u).erase x := by
    have xu := (G.mem_neighborFinset x u).mp hu
    ext y
    rw [mem_filter, Gᶜ.mem_neighborFinset x y, G.compl_adj x y, mem_erase,
      G.mem_neighborFinset u y]
    constructor
    · exact fun h => ⟨Ne.symm h.1.1, h.2⟩
    · rintro ⟨ne, uy⟩
      exact ⟨⟨ne.symm, fun xy => tri {x, u, y}
        (is3Clique_triple_iff.mpr ⟨xu, xy, uy⟩)⟩, uy⟩
  calc
    _ = ∑ y ∈ Gᶜ.neighborFinset x,
        ((G.neighborFinset x).filter fun u => G.Adj u y).card :=
      sum_congr rfl fun y _ => congrArg Finset.card (by_end y)
    _ = ∑ u ∈ G.neighborFinset x,
        ((Gᶜ.neighborFinset x).filter fun y => G.Adj u y).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
    _ = ∑ _u ∈ G.neighborFinset x, (5 : ℕ) := by
      apply Finset.sum_congr rfl
      intro u hu
      have hx := (G.mem_neighborFinset u x).mpr ((G.mem_neighborFinset x u).mp hu).symm
      rw [by_middle u hu, card_erase_of_mem hx, card_neighborFinset_eq_degree, reg u]
    _ = 30 := by rw [sum_const, card_neighborFinset_eq_degree, reg x, smul_eq_mul]

end

def Cover : Prop :=
  ∃ A : Fin 31 → SimpleGraph (Fin 16),
    ∀ (D : SimpleGraph (Fin 16)) [DecidableRel D.Adj],
      D.CliqueFree 3 → Dᶜ.CliqueFree 6 → D.edgeFinset.card = 33 → D.minDegree = 3 →
      ∃ i, Nonempty (A i ≃g D)

theorem middle_sixteen (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (small : Gᶜ.CliqueFree 7) (reg : G.IsRegularOfDegree 6)
    {a : ℕ} {x y : Fin 23} (ne : x ≠ y) (no : ¬ G.Adj x y)
    (attain : (G.neighborFinset x ∩ G.neighborFinset y).card = a)
    (cap : ∀ u v, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ a) :
    let H := G.induce (Gᶜ.neighborSet x)
    let r : Gᶜ.neighborSet x := ⟨y, show Gᶜ.Adj x y from ⟨ne, no⟩⟩
    Fintype.card (Gᶜ.neighborSet x) = 16 ∧ H.CliqueFree 3 ∧ Hᶜ.CliqueFree 6 ∧
    H.edgeFinset.card = 33 ∧ H.degree r = 6-a ∧ ∀ w, H.degree r ≤ H.degree w := by
  let H := G.induce (Gᶜ.neighborSet x)
  let r : Gᶜ.neighborSet x := ⟨y, show Gᶜ.Adj x y from ⟨ne, no⟩⟩
  let p : Gᶜ.neighborSet x ↪ Fin 23 := ⟨Subtype.val, Subtype.val_injective⟩
  have size : Fintype.card (Gᶜ.neighborSet x) = 16 := by
    rw [Gᶜ.card_neighborSet_eq_degree, G.degree_compl, Fintype.card_fin, reg x]
  obtain ⟨ht, hs⟩ := RamseySmall.peel (k := 6) G tri small x
  have out (u : Gᶜ.neighborSet x) : Gᶜ.Adj x u.val := u.property
  have degree (u : Gᶜ.neighborSet x) :
      H.degree u = 6 - (G.neighborFinset x ∩ G.neighborFinset u.val).card := by
    have cut : (H.neighborFinset u).map p = G.neighborFinset u.val \ G.neighborFinset x := by
      ext z
      rw [mem_map, mem_sdiff, mem_neighborFinset, mem_neighborFinset]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨(H.mem_neighborFinset u v).mp hv, (out v).2⟩
      · rintro ⟨uz, xz⟩
        have diff : x ≠ z := fun h => (out u).2 (h.symm ▸ uz.symm)
        let v : Gᶜ.neighborSet x := ⟨z, show Gᶜ.Adj x z from ⟨diff, xz⟩⟩
        exact ⟨v, (H.mem_neighborFinset u v).mpr uz, rfl⟩
    rw [← H.card_neighborFinset_eq_degree, ← Finset.card_map (s := H.neighborFinset u) p,
      cut, Finset.card_sdiff, card_neighborFinset_eq_degree, reg u.val, inter_comm]
  have dr : H.degree r = 6-a := by rw [degree r, show r.val = y from rfl, attain]
  refine ⟨size, ht, hs, ?_, dr, ?_⟩
  · have all : univ.map p = Gᶜ.neighborFinset x := by
      ext z
      rw [mem_map, mem_neighborFinset]
      constructor
      · rintro ⟨v, _, rfl⟩
        exact out v
      · exact fun h => ⟨⟨z, h⟩, mem_univ _, rfl⟩
    have total := two_step_sum G reg tri x
    rw [← all, sum_map] at total
    have sum : (∑ u : Gᶜ.neighborSet x, (H.degree u +
        (G.neighborFinset x ∩ G.neighborFinset (p u)).card)) =
        ∑ _u : Gᶜ.neighborSet x, (6 : ℕ) := by
      refine sum_congr rfl fun u _ => ?_
      change H.degree u + (G.neighborFinset x ∩ G.neighborFinset u.val).card = 6
      rw [degree]
      apply Nat.sub_add_cancel
      exact (card_le_card inter_subset_left).trans (by rw [card_neighborFinset_eq_degree, reg x])
    rw [sum_add_distrib, H.sum_degrees_eq_twice_card_edges, total, sum_const,
      card_univ, size, smul_eq_mul] at sum
    have count : H.edgeFinset.card = 33 := by omega
    exact count
  · intro w
    rw [dr, degree]
    exact Nat.sub_le_sub_left (cap x w.val (out w).1) 6

private theorem selected {a : ℕ} (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (small : Gᶜ.CliqueFree 7) (reg : G.IsRegularOfDegree 6)
    {x y : Fin 23} (ne : x ≠ y) (no : ¬ G.Adj x y)
    (attain : (G.neighborFinset x ∩ G.neighborFinset y).card = a)
    (cap : ∀ u v, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ a) :
    ∃ D : SimpleGraph (Fin 16), D.CliqueFree 3 ∧ Dᶜ.CliqueFree 6 ∧
      D.edgeFinset.card = 33 ∧ D.minDegree = 6 - a ∧
      Nonempty (D ≃g G.induce (Gᶜ.neighborSet x)) := by
  obtain ⟨size, ht, hs, count, dr, least⟩ :=
    middle_sixteen G tri small reg ne no attain cap
  let H := G.induce (Gᶜ.neighborSet x)
  let r : Gᶜ.neighborSet x := ⟨y, show Gᶜ.Adj x y from ⟨ne, no⟩⟩
  let p : Fin 16 ≃ Gᶜ.neighborSet x := Fintype.equivOfCardEq ((Fintype.card_fin _).trans size.symm)
  obtain ⟨D, ⟨e⟩⟩ : ∃ D : SimpleGraph (Fin 16), Nonempty (D ≃g H) :=
    ⟨H.comap p, ⟨SimpleGraph.Iso.comap p H⟩⟩
  let c : Dᶜ ↪g Hᶜ := SimpleGraph.Embedding.complEquiv e.toEmbedding
  refine ⟨D, CliqueFree.comap e.toEmbedding.isContained ht, CliqueFree.comap c.isContained hs,
    e.card_edgeFinset_eq.trans count, ?_, ⟨e⟩⟩
  obtain ⟨v, hv⟩ := D.exists_minimal_degree_vertex
  obtain ⟨z, hz⟩ := e.surjective r
  have dz : D.degree z = 6 - a := by
    rw [← e.degree_eq, hz]
    exact dr
  refine le_antisymm ((D.minDegree_le_degree z).trans dz.le) ?_
  rw [hv, ← e.degree_eq]
  exact (show H.degree r = 6 - a from dr).ge.trans (least _)

theorem finish : Cover → Blocked23.Claim.H1 → RamseyBound23.H3 := by
  rintro ⟨A,cover⟩ ⟨B,blocked,distinct⟩ G _ tri small reg cap x y ne attain
  have no : ¬ G.Adj x y := by
    intro xy
    have empty := adjacent_zero G tri xy
    omega
  obtain ⟨D, ht, hs, count, mindeg, ⟨iso⟩⟩ := selected G tri small reg ne no attain cap
  obtain ⟨k, ⟨e⟩⟩ := cover D ht hs count mindeg
  have mapped (i : Fin 31) : ∃ j, Nonempty (A j ≃g B i) := by
    obtain ⟨t,s,m,d⟩ := (blocked i).2.1
    exact cover (B i) t s m d
  choose f hf using mapped
  have inj : Function.Injective f := by
    intro i j eq
    obtain ⟨p⟩ := hf i
    have h := hf j
    rw [← eq] at h
    obtain ⟨q⟩ := h
    exact Classical.byContradiction fun diff => distinct i j diff ⟨p.symm.trans q⟩
  obtain ⟨i, rfl⟩ := (Finite.surjective_of_injective inj) k
  obtain ⟨p⟩ := hf i
  exact (blocked i).2.2 G tri small reg x cap ⟨(p.symm.trans e).trans iso⟩

end Assemble23

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H2_R1.H1 :=
  RamseyBound23.main Census23.RamseyFive23.not_five Census23.RamseyPair23.not_two
    (Assemble23.finish Census23.RamseyUpper23.upper Blocked23.RamseySix.completeBlock)
    Census23.RamseyHigh23.not_high
