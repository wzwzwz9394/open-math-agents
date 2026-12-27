import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset

-- Credit: @lfzax
/- Below 49 edges, rows need not all have six vertices. Let δ count
missing incidences relative to that upper bound. A counterexample
would have s singleton, 18+δ-2s pair, and s+2-δ triple supports.
For any label set L, charge outside-label incidences to the columns
at actual cost, charging once more for points with only one outside
label. This keeps track of the local losses, even for short columns.
Use four ranges of s, retaining the degree lower bound throughout. -/
open Finset SimpleGraph
open scoped Classical

namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H2_R1

def H1 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)),
    F.CliqueFree 3 → Fᶜ.CliqueFree 7 →
    (∀ i, 1 ≤ (A i).card ∧ (A i).card ≤ 3) →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ y, (univ.filter (fun i => y ∈ A i)).card ≤ 6) →
    (∀ S : Finset (Fin 20), Fᶜ.IsClique S → S.card ≤ (S.biUnion A).card) →
    (∀ i, 4 ≤ F.degree i ∧ F.degree i + (A i).card ≤ 7) →
    (∀ L : Finset (Fin 7),
      40 ≤ (∑ y ∈ univ \ L, (univ.filter (fun i => y ∈ A i)).card) +
        (7 - L.card) * (L.card + 1) + 2 * (univ.filter (fun i => A i ⊆ L)).card) →
    (∀ q : Finset (Fin 7), q.Nonempty → (univ.filter (fun i => A i = q)).card ≤ q.card) →
    let m := fun k : ℕ => (univ.filter (fun i => (A i).card = k)).card
    let δ := 42 - ∑ y : Fin 7, (univ.filter (fun i => y ∈ A i)).card
    2 * m 1 + m 2 = 18 + δ → m 3 + δ = m 1 + 2 → m 1 = 0 → False

def H2 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)),
    F.CliqueFree 3 → Fᶜ.CliqueFree 7 →
    (∀ i, 1 ≤ (A i).card ∧ (A i).card ≤ 3) →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ y, (univ.filter (fun i => y ∈ A i)).card ≤ 6) →
    (∀ S : Finset (Fin 20), Fᶜ.IsClique S → S.card ≤ (S.biUnion A).card) →
    (∀ i, 4 ≤ F.degree i ∧ F.degree i + (A i).card ≤ 7) →
    (∀ L : Finset (Fin 7),
      40 ≤ (∑ y ∈ univ \ L, (univ.filter (fun i => y ∈ A i)).card) +
        (7 - L.card) * (L.card + 1) + 2 * (univ.filter (fun i => A i ⊆ L)).card) →
    (∀ q : Finset (Fin 7), q.Nonempty → (univ.filter (fun i => A i = q)).card ≤ q.card) →
    let m := fun k : ℕ => (univ.filter (fun i => (A i).card = k)).card
    let δ := 42 - ∑ y : Fin 7, (univ.filter (fun i => y ∈ A i)).card
    2 * m 1 + m 2 = 18 + δ → m 3 + δ = m 1 + 2 → m 1 = 1 → False

def H3 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)),
    F.CliqueFree 3 → Fᶜ.CliqueFree 7 →
    (∀ i, 1 ≤ (A i).card ∧ (A i).card ≤ 3) →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ y, (univ.filter (fun i => y ∈ A i)).card ≤ 6) →
    (∀ S : Finset (Fin 20), Fᶜ.IsClique S → S.card ≤ (S.biUnion A).card) →
    (∀ i, 4 ≤ F.degree i ∧ F.degree i + (A i).card ≤ 7) →
    (∀ L : Finset (Fin 7),
      40 ≤ (∑ y ∈ univ \ L, (univ.filter (fun i => y ∈ A i)).card) +
        (7 - L.card) * (L.card + 1) + 2 * (univ.filter (fun i => A i ⊆ L)).card) →
    (∀ q : Finset (Fin 7), q.Nonempty → (univ.filter (fun i => A i = q)).card ≤ q.card) →
    let m := fun k : ℕ => (univ.filter (fun i => (A i).card = k)).card
    let δ := 42 - ∑ y : Fin 7, (univ.filter (fun i => y ∈ A i)).card
    2 * m 1 + m 2 = 18 + δ → m 3 + δ = m 1 + 2 → 2 ≤ m 1 ∧ m 1 ≤ 3 → False

def H4 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)),
    F.CliqueFree 3 → Fᶜ.CliqueFree 7 →
    (∀ i, 1 ≤ (A i).card ∧ (A i).card ≤ 3) →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ y, (univ.filter (fun i => y ∈ A i)).card ≤ 6) →
    (∀ S : Finset (Fin 20), Fᶜ.IsClique S → S.card ≤ (S.biUnion A).card) →
    (∀ i, 4 ≤ F.degree i ∧ F.degree i + (A i).card ≤ 7) →
    (∀ L : Finset (Fin 7),
      40 ≤ (∑ y ∈ univ \ L, (univ.filter (fun i => y ∈ A i)).card) +
        (7 - L.card) * (L.card + 1) + 2 * (univ.filter (fun i => A i ⊆ L)).card) →
    (∀ q : Finset (Fin 7), q.Nonempty → (univ.filter (fun i => A i = q)).card ≤ q.card) →
    let m := fun k : ℕ => (univ.filter (fun i => (A i).card = k)).card
    let δ := 42 - ∑ y : Fin 7, (univ.filter (fun i => y ∈ A i)).card
    2 * m 1 + m 2 = 18 + δ → m 3 + δ = m 1 + 2 → 4 ≤ m 1 ∧ m 1 ≤ 7 → False

namespace Degree48

/-- Relabel the vertices and turn the seven independent rows into vertex
supports. If a set violates Hall, its unused labels give the disjoint rows. -/
theorem transpose (V I : Type) [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (D : SimpleGraph V) [DecidableRel D.Adj] (M : I → Finset V)
    (hV : Fintype.card V = 20) (hI : Fintype.card I = 7)
    (tri : D.CliqueFree 3) (noSeven : Dᶜ.CliqueFree 7)
    (maximal : ∀ a, Maximal (fun U : Finset V => Dᶜ.IsClique U) (M a))
    (cols : ∀ x, 1 ≤ (univ.filter fun a => x ∈ M a).card ∧
      (univ.filter fun a => x ∈ M a).card + D.degree x ≤ 7)
    (bounds : ∀ u, 4 ≤ D.degree u ∧ D.degree u ≤ 6)
    (absent : ¬ ∃ (J : Finset I) (S : Finset V), Dᶜ.IsClique S ∧
      (∀ a ∈ J, Disjoint (M a) S) ∧ 8 ≤ J.card + S.card) :
    ∃ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)),
      F.CliqueFree 3 ∧ Fᶜ.CliqueFree 7 ∧
      (∀ i, 1 ≤ (A i).card ∧ (A i).card ≤ 3) ∧
      (∀ i j, F.Adj i j → Disjoint (A i) (A j)) ∧
      (∀ y, (univ.filter (fun i => y ∈ A i)).card ≤ 6) ∧
      (∀ S : Finset (Fin 20), Fᶜ.IsClique S → S.card ≤ (S.biUnion A).card) ∧
      (∀ i, 4 ≤ F.degree i ∧ F.degree i + (A i).card ≤ 7) := by
  let v : Fin 20 ≃ V := Fintype.equivOfCardEq ((Fintype.card_fin 20).trans hV.symm)
  let t : Fin 7 ≃ I := Fintype.equivOfCardEq ((Fintype.card_fin 7).trans hI.symm)
  let F := D.comap v
  let A (i : Fin 20) := univ.filter (fun y : Fin 7 => v i ∈ M (t y))
  have memA (i : Fin 20) (y : Fin 7) : y ∈ A i ↔ v i ∈ M (t y) := by simp [A]
  have size (i : Fin 20) :
      (A i).card = (univ.filter fun a => v i ∈ M a).card := by
    apply Finset.card_equiv t
    intro y
    simp only [mem_filter, mem_univ, true_and, memA]
  let emb : F ↪g D := SimpleGraph.Embedding.comap v.toEmbedding D
  let comp : Fᶜ ↪g Dᶜ := SimpleGraph.Embedding.complEquiv emb
  refine ⟨F, A, CliqueFree.comap emb.isContained tri,
    CliqueFree.comap comp.isContained noSeven, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [size i]
    have b := bounds (v i)
    have c := cols (v i)
    omega
  · intro i j edge
    apply Finset.disjoint_left.mpr
    intro y hy hj
    have e : D.Adj (v i) (v j) := edge
    have ind : Dᶜ.IsClique (M (t y)) := (maximal (t y)).1
    exact (ind ((memA i y).mp hy) ((memA j y).mp hj) e.ne).2 e
  · intro y
    have row : (M (t y)).card ≤ 6 := by
      by_contra bad
      have h : 7 ≤ (M (t y)).card := by omega
      exact (noSeven.mono h) _ ⟨(maximal (t y)).1, rfl⟩
    refine le_trans (le_of_eq ?_) row
    apply Finset.card_equiv v
    intro i
    simp only [mem_filter, mem_univ, true_and, memA]
  · intro S free
    by_contra small
    let J := univ \ S.biUnion A
    apply absent
    refine ⟨J.map t.toEmbedding, S.map v.toEmbedding, ?_, ?_, ?_⟩
    · intro x hx z hz ne
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hz
      exact ⟨ne, (free hi hj (fun eq => ne (congrArg v eq))).2⟩
    · intro a ha
      obtain ⟨y, hy, rfl⟩ := mem_map.mp ha
      apply Finset.disjoint_left.mpr
      intro x hx hs
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hs
      exact (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨i, hi, (memA i y).mpr hx⟩)
    · have count : J.card = 7 - (S.biUnion A).card := by
        unfold J
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      rw [card_map, card_map, count]
      omega
  · intro i
    have deg (K : SimpleGraph (Fin 20)) (f : K ≃g D) (j : Fin 20) :
        K.degree j = D.degree (f j) := (f.degree_eq j).symm
    rw [deg F (SimpleGraph.Iso.comap v D) i, size i]
    exact ⟨(bounds (v i)).1, by rw [Nat.add_comm]; exact (cols (v i)).2⟩

end Degree48

namespace Degree48

theorem profile (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7))
    (sz : ∀ i, 1 ≤ (A i).card ∧ (A i).card ≤ 3)
    (apart : ∀ i j, F.Adj i j → Disjoint (A i) (A j))
    (cols : ∀ y, (univ.filter (fun i => y ∈ A i)).card ≤ 6)
    (hall : ∀ I : Finset (Fin 20), Fᶜ.IsClique I → I.card ≤ (I.biUnion A).card) :
    let s := (univ.filter (fun i => (A i).card = 1)).card
    let p := (univ.filter (fun i => (A i).card = 2)).card
    let t := (univ.filter (fun i => (A i).card = 3)).card
    let δ := 42 - ∑ y : Fin 7, (univ.filter (fun i => y ∈ A i)).card
    s ≤ 7 ∧ 2 * s + p = 18 + δ ∧ t + δ = s + 2 ∧
    (∀ q : Finset (Fin 7), q.Nonempty → (univ.filter (fun i => A i = q)).card ≤ q.card) := by
  have copies (q : Finset (Fin 7)) (hq : q.Nonempty) :
      (univ.filter (fun i => A i = q)).card ≤ q.card := by
    let J := univ.filter fun i => A i = q
    have fixed {i} (hi : i ∈ J) : A i = q := (mem_filter.mp hi).2
    have ind : Fᶜ.IsClique J := by
      intro i hi j hj ne
      refine ⟨ne, fun e => ?_⟩
      obtain ⟨x,hx⟩ := hq
      exact Finset.disjoint_left.mp (apart i j e) (by rwa [fixed hi] : x ∈ A i) (by rwa [fixed hj])
    have sub : J.biUnion A ⊆ q := by
      intro x hx
      obtain ⟨i,hi,h⟩ := mem_biUnion.mp hx
      rwa [fixed hi] at h
    exact (hall J ind).trans (card_le_card sub)
  have single : (univ.filter (fun i => (A i).card = 1)).card ≤ 7 := by
    let B := fun y : Fin 7 => univ.filter fun i => A i = {y}
    have cov : univ.filter (fun i => (A i).card = 1) ⊆ univ.biUnion B := by
      intro i hi
      obtain ⟨y,hy⟩ := card_eq_one.mp (mem_filter.mp hi).2
      exact mem_biUnion.mpr ⟨y,mem_univ _,mem_filter.mpr ⟨mem_univ _,hy⟩⟩
    calc
      _ ≤ (univ.biUnion B).card := card_le_card cov
      _ ≤ ∑ y, (B y).card := card_biUnion_le
      _ ≤ ∑ _y : Fin 7, (1 : ℕ) := by
        apply sum_le_sum
        intro y _
        exact (copies {y} (singleton_nonempty _)).trans (le_of_eq (card_singleton _))
      _ = 7 := by simp
  have bound : (∑ y : Fin 7, (univ.filter (fun i => y ∈ A i)).card) ≤ 42 := by
    calc
      _ ≤ ∑ _ : Fin 7, (6 : ℕ) := sum_le_sum (fun y _ => cols y)
      _ = 42 := by simp
  have weight : (∑ i, (A i).card) =
      ∑ y : Fin 7, (univ.filter (fun i => y ∈ A i)).card := by
    calc
      _ = ∑ i : Fin 20, ∑ y : Fin 7, if y ∈ A i then (1 : ℕ) else 0 := by
        simp only [sum_boole, Nat.cast_id, filter_mem_eq_inter, univ_inter]
      _ = ∑ y : Fin 7, ∑ i : Fin 20, if y ∈ A i then (1 : ℕ) else 0 := sum_comm
      _ = _ := by simp only [sum_boole, Nat.cast_id]
  have counts : (∑ _ : Fin 20, (1 : ℕ)) =
      ∑ i, ((if (A i).card = 1 then 1 else 0) + (if (A i).card = 2 then 1 else 0)
        + (if (A i).card = 3 then 1 else 0)) := by
    apply sum_congr rfl
    intro i _
    have := sz i
    split_ifs <;> omega
  have diff : (∑ i, ((A i).card + if (A i).card = 1 then 1 else 0)) =
      ∑ i, ((2 : ℕ) + if (A i).card = 3 then 1 else 0) := by
    apply sum_congr rfl
    intro i _
    have := sz i
    split_ifs <;> omega
  simp only [sum_add_distrib, sum_boole, Nat.cast_id, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul, weight] at counts diff
  exact ⟨single, by omega, by omega, copies⟩

end Degree48

namespace Degree48

set_option maxHeartbeats 900000 in
/-- For each label outside L charge once for incidence and once more if it
is the vertex's only label outside L. Each vertex outside L pays at least two.
The second charges at a fixed label come from an independent set. -/
theorem local_bound (G : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7))
    (apart : ∀ i j, G.Adj i j → Disjoint (A i) (A j))
    (hall : ∀ I : Finset (Fin 20), Gᶜ.IsClique I → I.card ≤ (I.biUnion A).card)
    (L : Finset (Fin 7)) :
    40 ≤ (∑ y ∈ univ \ L, (univ.filter (fun i => y ∈ A i)).card) +
      (7 - L.card) * (L.card + 1) + 2 * (univ.filter (fun i => A i ⊆ L)).card := by
  classical
  let U := univ \ L
  let c (y : Fin 7) (i : Fin 20) : ℕ :=
    (if y ∈ A i then 1 else 0) + (if y ∈ A i ∧ A i ⊆ insert y L then 1 else 0)
  have total (y : Fin 7) (_ : y ∈ U) :
      (∑ i, c y i) ≤ (univ.filter (fun i => y ∈ A i)).card + (L.card + 1) := by
    let I := univ.filter (fun i => y ∈ A i ∧ A i ⊆ insert y L)
    have all (i) (hi : i ∈ I) := (mem_filter.mp hi).2
    have ind : Gᶜ.IsClique I := by
      intro i hi j hj ne
      exact ⟨ne, fun adj => Finset.disjoint_left.mp (apart i j adj) (all i hi).1 (all j hj).1⟩
    have incl : I.biUnion A ⊆ insert y L := by
      intro z hz
      obtain ⟨i, hi, h⟩ := mem_biUnion.mp hz
      exact (all i hi).2 h
    have small := (hall I ind).trans ((card_le_card incl).trans (card_insert_le y L))
    simp only [c, sum_add_distrib, sum_boole, Nat.cast_id]
    exact Nat.add_le_add_left small _
  have charge (i : Fin 20) (_ : i ∈ univ) :
      2 ≤ (∑ y ∈ U, c y i) + (if A i ⊆ L then 2 else 0) := by
    by_cases sub : A i ⊆ L
    · simp [sub]
    obtain ⟨y, hy, hn⟩ := not_subset.mp sub
    have yu : y ∈ U := mem_sdiff.mpr ⟨mem_univ _, hn⟩
    by_cases single : A i ⊆ insert y L
    · have h := single_le_sum (f := fun z => c z i) (fun _ _ => Nat.zero_le _) yu
      have two : 2 ≤ c y i := by simp [c, hy, single]
      omega
    obtain ⟨z, hz, hout⟩ := not_subset.mp single
    simp only [mem_insert, not_or] at hout
    have zu : z ∈ U := mem_sdiff.mpr ⟨mem_univ _, hout.2⟩
    have small : ({z,y} : Finset (Fin 7)) ⊆ U := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h := sum_le_sum_of_subset_of_nonneg (f := fun w => c w i) small
      (fun _ _ _ => Nat.zero_le _)
    rw [sum_pair hout.1] at h
    have a : 1 ≤ c y i := by simp [c,hy]
    have b : 1 ≤ c z i := by simp [c,hz]
    omega
  have cost := sum_le_sum total
  have paid := sum_le_sum charge
  have u : U.card = 7 - L.card := by simp [U, card_sdiff_of_subset (subset_univ L)]
  rw [sum_add_distrib, sum_const, u, smul_eq_mul] at cost
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, sum_add_distrib, sum_comm,
      ← sum_filter, sum_const, smul_eq_mul] at paid
  change 40 ≤ (∑ y ∈ U, (univ.filter (fun i => y ∈ A i)).card) +
    (7 - L.card) * (L.card + 1) + 2 * (univ.filter (fun i => A i ⊆ L)).card
  omega

end Degree48

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1.H2 := by
  intro zero one few many V I _ _ _ _ D _ _y M hV hI tri noSeven _minEdges _maxEdges _dy bounds
    _pick _lower _sum _core maximal cols
  by_contra absent
  obtain ⟨F,A,t,n,sz,a,c,h,d⟩ := Degree48.transpose V I D M hV hI tri noSeven
    maximal cols bounds absent
  obtain ⟨le,pairs,triples,copies⟩ := Degree48.profile F A sz a c h
  have cover := Degree48.local_bound F A a h
  let s := (univ.filter (fun i => (A i).card = 1)).card
  have top : s ≤ 7 := le
  rcases show s = 0 ∨ s = 1 ∨ (2 ≤ s ∧ s ≤ 3) ∨ (4 ≤ s ∧ s ≤ 7) by omega with e | e | e | e
  · exact zero F A t n sz a c h d cover copies pairs triples e
  · exact one F A t n sz a c h d cover copies pairs triples e
  · exact few F A t n sz a c h d cover copies pairs triples e
  · exact many F A t n sz a c h d cover copies pairs triples e

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H2_R1
