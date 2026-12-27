import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-!
# Split graphs: pass to the best split, and remove acyclic sides in the cubic case

A split of the edges along two or three terminals is called cyclic if both sides contain a nonempty
even edge set. Proved below:
* `project` and `glue`: a cover within the budget gives matched profiles for every split, and matched
  profiles for one split give a cover. So it is enough to treat one chosen split of each graph.
* `cyclicSide`: if no vertex has degree two, every split is cyclic. A side without an even set is a
  forest; a forest with at most three terminals and all other degrees at least three has no edge
  that avoids the terminals.

What is left (both parts are open):
* `H1`: a cyclic split whose first side has the least number of edges among all cyclic splits.
* `H2`: graphs with a vertex of degree two and no cyclic split.
-/

-- Credit: @bigdegenenergy

open Finset SimpleGraph
open scoped Classical

open private Split SideProfile BudgetFamily Matched from OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
open private Eligible HasFold EvenAt from OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1

namespace OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A split with a nonempty even edge set on both sides. -/
private def CyclicSplit (E A D : Finset (Sym2 V)) (X : Finset V) : Prop :=
  Split E A D X ∧ (∃ W ⊆ A, W.Nonempty ∧ EvenAt W) ∧ (∃ W ⊆ D, W.Nonempty ∧ EvenAt W)

private theorem glue {E A D : Finset (Sym2 V)} {k : ℕ} {P : Fin k → Finset V}
    {a d : ℕ} (hdis : Disjoint A D) (hE : A ∪ D = E)
    (hA : SideProfile A P a) (hD : SideProfile D P d)
    (hcost : 5 * (a + d) ≤ 7 * E.card) : BudgetFamily E := by
  obtain ⟨J, hJ, hcovJ, ha⟩ := hA
  obtain ⟨K, hK, hcovK, hd⟩ := hD
  have hAE : A ⊆ E := hE ▸ subset_union_left
  have hDE : D ⊆ E := hE ▸ subset_union_right
  let S (i : Fin k) := J i ∪ K i
  have hJK (i) : Disjoint (J i) (K i) :=
    hdis.mono (hJ i).1 (hK i).1
  have hS (i) : S i ⊆ E ∧ EvenAt (S i) := by
    refine ⟨union_subset ((hJ i).1.trans hAE) ((hK i).1.trans hDE), ?_⟩
    intro v
    change Even (((J i ∪ K i).filter (v ∈ ·)).card)
    rw [filter_union, card_union_of_disjoint ((hJK i).mono (filter_subset _ _) (filter_subset _ _)),
      Nat.even_add', ← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd, (hJ i).2 v, (hK i).2 v]
  refine ⟨List.ofFn S, ?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hT
    exact hS i
  · intro e he
    rw [← hE] at he
    rcases mem_union.mp he with he | he
    · obtain ⟨i, hi⟩ := hcovJ e he
      exact ⟨S i, List.mem_ofFn.mpr ⟨i, rfl⟩, mem_union_left _ hi⟩
    · obtain ⟨i, hi⟩ := hcovK e he
      exact ⟨S i, List.mem_ofFn.mpr ⟨i, rfl⟩, mem_union_right _ hi⟩
  · simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply]
    have hsum : (∑ i, (S i).card) = (∑ i, (J i).card) + ∑ i, (K i).card := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => card_union_of_disjoint (hJK i)
    rw [hsum]
    omega

private def oddVertices (W : Finset (Sym2 V)) : Finset V :=
  univ.filter fun v => Odd (W.filter (v ∈ ·)).card

private theorem evenOddVertices (G : SimpleGraph V) [DecidableRel G.Adj]
    {W : Finset (Sym2 V)} (hW : W ⊆ G.edgeFinset) : Even (oddVertices W).card := by
  let J := SimpleGraph.fromEdgeSet (W : Set (Sym2 V))
  have hJ : J.edgeFinset = W := by
    ext e
    rw [mem_edgeFinset, show J.edgeSet = _ from edgeSet_fromEdgeSet _]
    simp only [Set.mem_sdiff, mem_coe]
    exact ⟨And.left, fun he => ⟨he, G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (hW he))⟩⟩
  have hdeg (v : V) : J.degree v = (W.filter (v ∈ ·)).card := by
    rw [← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter, hJ]
  simpa only [oddVertices, hdeg] using J.even_card_odd_degree_vertices

private theorem project (G : SimpleGraph V) [DecidableRel G.Adj]
    (A D : Finset (Sym2 V)) (X : Finset V) (hs : Split G.edgeFinset A D X)
    (hb : BudgetFamily G.edgeFinset) : Matched G.edgeFinset A D X := by
  obtain ⟨L, hL, hcov, hcost⟩ := hb
  let U (i : Fin L.length) := L.get i
  let J i := U i ∩ A
  let K i := U i ∩ D
  let P i := oddVertices (J i)
  have hU i := hL (U i) (L.get_mem i)
  have hJK i : Disjoint (J i) (K i) :=
    hs.1.mono inter_subset_right inter_subset_right
  have hunion i : J i ∪ K i = U i := by
    rw [show J i ∪ K i = U i ∩ (A ∪ D) from (inter_union_distrib_left ..).symm, hs.2.1,
      inter_eq_left.mpr (hU i).1]
  have hodd i (v : V) :
      Odd (((J i).filter (v ∈ ·)).card) ↔ Odd (((K i).filter (v ∈ ·)).card) := by
    apply Nat.even_add'.mp
    rw [← card_union_of_disjoint ((hJK i).mono (filter_subset _ _) (filter_subset _ _)),
      ← filter_union, hunion]
    exact (hU i).2 v
  have hP i (v : V) : v ∈ P i ↔ Odd (((J i).filter (v ∈ ·)).card) := by
    simp [P, oddVertices]
  have hX i : P i ⊆ X := by
    intro v hv
    have hj := (hP i v).mp hv
    have hk := (hodd i v).mp hj
    have hne {n : ℕ} (h : Odd n) : n ≠ 0 := by
      rintro rfl
      simp at h
    obtain ⟨e, he⟩ := card_pos.mp (Nat.pos_of_ne_zero (hne hj))
    obtain ⟨f, hf⟩ := card_pos.mp (Nat.pos_of_ne_zero (hne hk))
    exact (hs.2.2.2.2.1 v).mpr
      ⟨⟨e, inter_subset_right (mem_filter.mp he).1, (mem_filter.mp he).2⟩,
        ⟨f, inter_subset_right (mem_filter.mp hf).1, (mem_filter.mp hf).2⟩⟩
  have hcovU (e : Sym2 V) (he : e ∈ G.edgeFinset) : ∃ i, e ∈ U i := by
    obtain ⟨S, hS, heS⟩ := hcov e he
    have hList : List.ofFn U = L := List.ofFn_getElem
    rw [← hList] at hS
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hS
    exact ⟨i, heS⟩
  have hAE : A ⊆ G.edgeFinset := hs.2.1 ▸ subset_union_left
  have hDE : D ⊆ G.edgeFinset := hs.2.1 ▸ subset_union_right
  have hcostEq : (∑ i, (J i).card) + (∑ i, (K i).card) = (L.map Finset.card).sum := by
    have hList : List.ofFn U = L := List.ofFn_getElem
    calc
      _ = ∑ i, (U i).card := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun i _ => by rw [← card_union_of_disjoint (hJK i), hunion]
      _ = ((List.ofFn U).map Finset.card).sum := by
        simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply]
      _ = _ := by rw [hList]
  refine ⟨L.length, P, ∑ i, (J i).card, ∑ i, (K i).card, fun i => ⟨hX i, evenOddVertices G (W := J i)
    (inter_subset_left.trans (hU i).1)⟩, ?_, ?_, ?_⟩
  · refine ⟨J, ?_, ?_, le_rfl⟩
    · intro i
      exact ⟨inter_subset_right, fun v => by rw [hP i, Nat.not_odd_iff_even]⟩
    · intro e he
      obtain ⟨i, hi⟩ := hcovU e (hAE he)
      exact ⟨i, mem_inter.mpr ⟨hi, he⟩⟩
  · refine ⟨K, ?_, ?_, le_rfl⟩
    · intro i
      exact ⟨inter_subset_right, fun v => by rw [hP i, hodd i, Nat.not_odd_iff_even]⟩
    · intro e he
      obtain ⟨i, hi⟩ := hcovU e (hDE he)
      exact ⟨i, mem_inter.mpr ⟨hi, he⟩⟩
  · rwa [hcostEq]

/-- A forest with at most three terminals, all other touched vertices having degree at least
three, has no edge that avoids the terminals. -/
private theorem forestCount (J : SimpleGraph V) (hac : J.IsAcyclic) (X : Finset V)
    (hX : X.card ≤ 3) (hin : ∀ v ∈ X, 0 < J.degree v)
    (hout : ∀ v, v ∉ X → 0 < J.degree v → 3 ≤ J.degree v)
    {a b : V} (hab : J.Adj a b) (ha : a ∉ X) (hb : b ∉ X) : False := by
  let U : Finset V := univ.filter fun v => 0 < J.degree v
  have hU (v : V) : v ∈ U ↔ 0 < J.degree v := by simp [U]
  have haU : a ∈ U := (hU a).mpr ((J.degree_pos_iff_exists_adj a).mpr ⟨b, hab⟩)
  have hbU : b ∈ U := (hU b).mpr ((J.degree_pos_iff_exists_adj b).mpr ⟨a, hab.symm⟩)
  let K : SimpleGraph U := J.comap (Subtype.val : U → V)
  have hKac : K.IsAcyclic := hac.comap ⟨Subtype.val, fun h => h⟩ Subtype.val_injective
  have : Nonempty U := ⟨⟨a, haU⟩⟩
  obtain ⟨T, hKT, _, hT⟩ :=
    (connected_top (V := U)).exists_isTree_le_of_le_of_isAcyclic (le_top : K ≤ ⊤) hKac
  have hedge : K.edgeFinset.card + 1 ≤ U.card := by
    have h1 := hT.card_edgeFinset
    have h2 : K.edgeFinset.card ≤ T.edgeFinset.card := card_le_card (edgeFinset_mono hKT)
    have h3 : Fintype.card U = U.card := Fintype.card_coe U
    omega
  have hdeg (u : U) : K.degree u = J.degree u := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine card_bij (fun x _ => x.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro x hx
      have hx' : K.Adj u x := (mem_neighborFinset _ _ _).mp hx
      exact (mem_neighborFinset _ _ _).mpr (show J.Adj u x from hx')
    · intro x hx
      have hx' := (mem_neighborFinset _ _ _).mp hx
      have hxU : x ∈ U := (hU x).mpr ((J.degree_pos_iff_exists_adj x).mpr ⟨u, hx'.symm⟩)
      exact ⟨⟨x, hxU⟩, (mem_neighborFinset _ _ _).mpr (show K.Adj u ⟨x, hxU⟩ from hx'), rfl⟩
  have hsum : ∑ u ∈ U, J.degree u = 2 * K.edgeFinset.card := by
    rw [← K.sum_degrees_eq_twice_card_edges, ← sum_coe_sort U]
    exact sum_congr rfl fun u _ => (hdeg u).symm
  have hXU : X ⊆ U := fun v hv => (hU v).mpr (hin v hv)
  have hsplit := sum_sdiff (f := fun v => J.degree v) hXU
  have h1 : 3 * (U \ X).card ≤ ∑ v ∈ U \ X, J.degree v := by
    rw [mul_comm, ← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun v hv =>
      hout v (mem_sdiff.mp hv).2 ((hU v).mp (mem_sdiff.mp hv).1)
  have h2 : X.card ≤ ∑ v ∈ X, J.degree v := by
    simpa using card_nsmul_le_sum X (fun v => J.degree v) 1 hin
  have h3 := card_sdiff_add_card_eq_card hXU
  have h4 : 2 ≤ (U \ X).card := by
    have : ({a, b} : Finset V) ⊆ U \ X := by
      intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact mem_sdiff.mpr ⟨haU, ha⟩
      · rw [mem_singleton.mp hv]; exact mem_sdiff.mpr ⟨hbU, hb⟩
    simpa [card_pair hab.ne] using card_le_card this
  omega

private theorem closedTrailEven {G : SimpleGraph V} {u : V} (w : G.Walk u u)
    (hw : w.IsTrail) : EvenAt w.edges.toFinset := by
  intro v
  have hcount := (hw.even_countP_edges_iff v).mpr (fun h => absurd rfl h)
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hw.edges_nodup.filter _),
    List.toFinset_filter] at hcount
  simpa using hcount

/-- In a graph with all degrees at least three, a side of a split with an edge avoiding the
terminals contains a nonempty even set. -/
private theorem cyclicSide (G : SimpleGraph V) [DecidableRel G.Adj] (hG : ∀ v, 3 ≤ G.degree v)
    {D : Finset (Sym2 V)} {X : Finset V} (hD : D ⊆ G.edgeFinset) (hX : X.card ≤ 3)
    (hin : ∀ v ∈ X, ∃ e ∈ D, v ∈ e)
    (hfull : ∀ v, v ∉ X → (∃ e ∈ D, v ∈ e) → ∀ e ∈ G.edgeFinset, v ∈ e → e ∈ D)
    (he : ∃ e ∈ D, ∀ v ∈ X, v ∉ e) : ∃ W ⊆ D, W.Nonempty ∧ EvenAt W := by
  by_contra hno
  obtain ⟨J, hJset⟩ : ∃ J : SimpleGraph V, J.edgeSet = (D : Set (Sym2 V)) := by
    refine ⟨SimpleGraph.fromEdgeSet (D : Set (Sym2 V)), ?_⟩
    ext e
    rw [edgeSet_fromEdgeSet]
    simp only [Set.mem_sdiff, mem_coe]
    exact ⟨And.left, fun he => ⟨he, G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (hD he))⟩⟩
  have hJ : J.edgeFinset = D := by
    ext e
    rw [mem_edgeFinset, hJset, mem_coe]
  have hdeg (v : V) : J.degree v = (D.filter (v ∈ ·)).card := by
    rw [← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter, hJ]
  have hGdeg (v : V) : G.degree v = (G.edgeFinset.filter (v ∈ ·)).card := by
    rw [← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter]
  have hpos (v : V) : 0 < J.degree v ↔ ∃ e ∈ D, v ∈ e := by
    rw [hdeg, card_pos]
    exact ⟨fun ⟨e, h⟩ => ⟨e, mem_filter.mp h⟩, fun ⟨e, h⟩ => ⟨e, mem_filter.mpr h⟩⟩
  have hac : J.IsAcyclic := by
    intro u c hc
    refine hno ⟨c.edges.toFinset, ?_, ?_, closedTrailEven c hc.isTrail⟩
    · intro e he
      rw [← hJ, mem_edgeFinset]
      exact c.edges_subset_edgeSet (List.mem_toFinset.mp he)
    · rw [List.toFinset_nonempty_iff, ← List.length_pos_iff, Walk.length_edges]
      have := hc.three_le_length
      omega
  obtain ⟨e, heD, heX⟩ := he
  induction e using Sym2.inductionOn with
  | _ a b =>
    have hab : J.Adj a b := by
      rw [← mem_edgeSet, ← mem_edgeFinset, hJ]; exact heD
    refine forestCount J hac X hX (fun v hv => (hpos v).mpr (hin v hv)) ?_ hab
      (fun h => heX a h (Sym2.mem_mk_left a b)) (fun h => heX b h (Sym2.mem_mk_right a b))
    intro v hv hv0
    refine (hG v).trans ?_
    rw [hdeg, hGdeg]
    refine card_le_card fun e he => ?_
    obtain ⟨he, hve⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨hfull v hv ((hpos v).mp hv0) e he hve, hve⟩

/-- Without vertices of degree two every split is cyclic. -/
private theorem cyclicOfCubic (G : SimpleGraph V) [DecidableRel G.Adj] (hG : ∀ v, 3 ≤ G.degree v)
    {A D : Finset (Sym2 V)} {X : Finset V} (hs : Split G.edgeFinset A D X) :
    CyclicSplit G.edgeFinset A D X := by
  obtain ⟨hdis, hE, h2, h3, hX, hA, hD⟩ := id hs
  refine ⟨hs, ?_, ?_⟩
  · rcases hA with hA | hA
    · refine cyclicSide G hG (hE ▸ subset_union_left) h3 (fun v hv => ((hX v).mp hv).1) ?_ hA
      intro v hv hvA e he hve
      rw [← hE] at he
      exact (mem_union.mp he).resolve_right fun h => hv ((hX v).mpr ⟨hvA, e, h, hve⟩)
    · exact hA
  · rcases hD with hD | hD
    · refine cyclicSide G hG (hE ▸ subset_union_right) h3 (fun v hv => ((hX v).mp hv).2) ?_ hD
      intro v hv hvD e he hve
      rw [← hE] at he
      exact (mem_union.mp he).resolve_left fun h => hv ((hX v).mpr ⟨⟨e, h, hve⟩, hvD⟩)
    · exact hD

/-- Open: matched profiles for a cyclic split with a smallest first side. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Eligible G → ¬ HasFold G →
    ∀ A D X, CyclicSplit G.edgeFinset A D X →
      (∀ A' D' X', CyclicSplit G.edgeFinset A' D' X' → A.card ≤ A'.card) →
      Matched G.edgeFinset A D X

/-- Open: graphs with a vertex of degree two in which every split has an acyclic side. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Eligible G → ¬ HasFold G →
    (¬ ∃ A D X, CyclicSplit G.edgeFinset A D X) → (∃ v, G.degree v = 2) →
    ∀ A D X, Split G.edgeFinset A D X → Matched G.edgeFinset A D X

theorem main : H1 → H2 → OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro hcyc hthread V _ _ G _ hg hf A D X hs
  by_cases h : ∃ n, ∃ A D X, CyclicSplit G.edgeFinset A D X ∧ A.card = n
  · obtain ⟨A₀, D₀, X₀, h₀, hn⟩ := Nat.find_spec h
    have hm := hcyc V G hg hf A₀ D₀ X₀ h₀ fun A' D' X' h' =>
      hn.trans_le (Nat.find_min' h ⟨A', D', X', h', rfl⟩)
    obtain ⟨k, P, a, d, _, hA, hD, hcost⟩ := hm
    exact project G A D X hs (glue h₀.1.1 h₀.1.2.1 hA hD hcost)
  · have hno : ¬ ∃ A D X, CyclicSplit G.edgeFinset A D X :=
      fun ⟨A, D, X, hc⟩ => h ⟨_, A, D, X, hc, rfl⟩
    refine hthread V G hg hf hno ?_ A D X hs
    by_contra htwo
    push Not at htwo
    refine hno ⟨A, D, X, cyclicOfCubic G (fun v => ?_) hs⟩
    rcases hg.2.2.1 v with h2 | h3
    · exact absurd h2 (htwo v)
    · exact h3.ge

end OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
