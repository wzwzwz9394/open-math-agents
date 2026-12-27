import OMAReductions.R_opg_list_colorings_of_edge_critical_graphs_R2

-- Reduction opg-list-colorings-of-edge-critical-graphs.R2.H1.R1 of step opg-list-colorings-of-edge-critical-graphs.R2.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_opg_list_colorings_of_edge_critical_graphs_R2_H1_R1

open OMA.S_opg_list_colorings_of_edge_critical_graphs SimpleGraph Finset
open scoped Classical

/- Mohar's list edge coloring conjecture, one-change case.
   Source: https://www.openproblemgarden.org/op/list_colorings_of_edge_critical_graphs
   Compression and the two-label degree idea are from desk note
   #2879839 by @GTXFerrari. The matching estimates are @Deldor14's
   oneChange and matchBound from the parent reduction.

   After compression each edge forbids one member of a palette of k+1
   colors. For a deletion e, give e any allowed spare a. Randomly
   relabel a k-coloring of G-e by the remaining colors. Move every
   edge hitting its forbidden label to a. Only two events can spoil
   this repair. A neighbor of e hits its label (probability 1/k per
   eligible edge), or two touching edges away from e hit different
   labels (probability 1/(k(k-1)) per eligible unordered pair).
   If neither event occurs the repair succeeds. Counting permutations
   gives the inequality in H2, with B counting ordered pairs.

   With only two labels, reserve the other label. No eligible pair
   remains. Every edge must have k or more neighbors with its own
   label, which forces k ≥ 4. H1 and H2 below are both open. -/

section Counting

variable {A : Type} [Fintype A] [DecidableEq A]

private theorem single_count (i x : A) :
    (∑ σ : Equiv.Perm A, if σ i = x then 1 else 0 : ℕ) * Fintype.card A =
      Fintype.card (Equiv.Perm A) := by
  let h := fun (y : A) (σ : Equiv.Perm A) => if σ i = y then 1 else 0
  have same (y : A) : (∑ σ, h x σ) = ∑ σ, h y σ := by
    let τ := Equiv.swap x y
    apply Fintype.sum_equiv (Equiv.mulLeft τ)
    intro σ
    have iff : (Equiv.mulLeft τ σ) i = y ↔ σ i = x := by
      change τ (σ i) = y ↔ _
      conv_lhs => rhs; rw [← show τ x = y from Equiv.swap_apply_left x y]
      exact τ.injective.eq_iff
    simp only [h, iff]
  calc
    _ = ∑ y : A, ∑ σ, h x σ := by simp [h, mul_comm]
    _ = ∑ y : A, ∑ σ, h y σ := sum_congr rfl (fun y _ => same y)
    _ = _ := by rw [sum_comm]; simp [h]

private theorem double_count (i j x y : A) (hxy : x ≠ y) :
    (∑ σ : Equiv.Perm A, if σ i = x ∧ σ j = y then 1 else 0 : ℕ) *
      (Fintype.card A * (Fintype.card A - 1)) ≤ Fintype.card (Equiv.Perm A) := by
  let h := fun (z : A) (σ : Equiv.Perm A) => if σ i = x ∧ σ j = z then 1 else 0
  let S := univ.erase x
  have same (z : A) (hz : z ∈ S) : (∑ σ, h y σ) = ∑ σ, h z σ := by
    let τ := Equiv.swap y z
    have ht : τ x = x := Equiv.swap_apply_of_ne_of_ne hxy (mem_erase.mp hz).1.symm
    apply Fintype.sum_equiv (Equiv.mulLeft τ)
    intro σ
    have eq (a b : A) (hab : τ a = b) (l : A) :
        (Equiv.mulLeft τ σ) l = b ↔ σ l = a := by
      change τ (σ l) = b ↔ _
      rw [← hab, τ.injective.eq_iff]
    simp only [h, eq x x ht, eq y z (Equiv.swap_apply_left y z)]
  have bound : (∑ σ, h y σ) * (Fintype.card A - 1) ≤
      ∑ σ : Equiv.Perm A, if σ i = x then 1 else 0 := calc
    _ = ∑ z ∈ S, ∑ σ, h y σ := by
      rw [sum_const, smul_eq_mul, mul_comm, show S.card = Fintype.card A - 1 by
        simp [S, card_erase_of_mem]]
    _ = ∑ z ∈ S, ∑ σ, h z σ := sum_congr rfl same
    _ ≤ ∑ z : A, ∑ σ, h z σ := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro σ _
      by_cases hx : σ i = x <;> simp [h, hx]
  rw [mul_comm (Fintype.card A), ← mul_assoc]
  exact (Nat.mul_le_mul_right _ bound).trans_eq (single_count i x)

end Counting

-- N lists the single-edge events. B counts each conflicting pair twice.
private theorem cover_bound {A E : Type} [Fintype A] [DecidableEq A]
    (c b : E → A) (N : Finset E) (B : Finset (E × E))
    (distinct : ∀ ef ∈ B, b ef.1 ≠ b ef.2)
    (cover : ∀ σ : Equiv.Perm A,
      (∃ e ∈ N, σ (c e) = b e) ∨
      ∃ e f, (e, f) ∈ B ∧ (f, e) ∈ B ∧ σ (c e) = b e ∧ σ (c f) = b f) :
    2 * (Fintype.card A * (Fintype.card A - 1)) ≤
      2 * N.card * (Fintype.card A - 1) + B.card := by
  let k := Fintype.card A
  let M := Fintype.card (Equiv.Perm A)
  let D := k * (k - 1)
  let U := fun (σ : Equiv.Perm A) (e : E) => if σ (c e) = b e then 1 else 0
  let W := fun (σ : Equiv.Perm A) (ef : E × E) =>
    if σ (c ef.1) = b ef.1 ∧ σ (c ef.2) = b ef.2 then 1 else 0
  have low (σ : Equiv.Perm A) : 2 ≤ 2 * (∑ e ∈ N, U σ e) + ∑ ef ∈ B, W σ ef := by
    simp only [U, W, sum_boole, Nat.cast_id]
    rcases cover σ with ⟨e, he, h⟩ | ⟨e, f, he, hf, h, h'⟩
    · have ht : 0 < (N.filter (fun e => σ (c e) = b e)).card :=
        card_pos.mpr ⟨e, mem_filter.mpr ⟨he,h⟩⟩
      omega
    · apply Nat.le_add_left_of_le
      have ne : e ≠ f := fun eq => distinct _ he (congrArg b eq)
      exact one_lt_card.mpr ⟨(e, f), mem_filter.mpr ⟨he,h,h'⟩, (f, e),
        mem_filter.mpr ⟨hf,h',h⟩, fun eq => ne (congrArg Prod.fst eq)⟩
  have upperN : (∑ σ, ∑ e ∈ N, U σ e) * D = N.card * (M * (k - 1)) := by
    rw [sum_comm, sum_mul]
    have t (e : E) : (∑ σ, U σ e) * D = M * (k - 1) := by
      rw [show D = k * (k - 1) from rfl, ← mul_assoc]
      exact congrArg (· * (k - 1)) (single_count (c e) (b e))
    simp only [t, sum_const, smul_eq_mul]
  have upperB : (∑ σ, ∑ ef ∈ B, W σ ef) * D ≤ B.card * M := by
    rw [sum_comm, sum_mul, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    exact fun ef he => double_count _ _ _ _ (distinct ef he)
  have bound := Nat.mul_le_mul_right D (sum_le_sum (s := univ) (fun σ _ => low σ))
  rw [sum_const, smul_eq_mul, card_univ, sum_add_distrib, ← mul_sum,
    add_mul, mul_assoc 2, upperN] at bound
  apply Nat.le_of_mul_le_mul_right _ (show M > 0 from Fintype.card_pos)
  change 2 * D * M ≤ (2 * N.card * (k - 1) + B.card) * M
  calc
    _ = M * 2 * D := by ring
    _ ≤ 2 * (N.card * (M * (k - 1))) + B.card * M :=
      bound.trans (Nat.add_le_add_left upperB _)
    _ = _ := by ring

section Graph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

-- Fix the edge e and reserve color a for it. Start with a relabeled
-- coloring of G-e. Move every forbidden hit onto color a simultaneously.
private theorem necessary {P : Finset ℕ} {b : Sym2 V → ℕ}
    (size : P.card = G.maxDegree + 1) (labels : ∀ f ∈ G.edgeSet, b f ∈ P)
    (bad : ¬ ∃ r : Sym2 V → ℕ, IsProperEdgeColoring G r ∧
      ∀ f ∈ G.edgeSet, r f ∈ P ∧ r f ≠ b f)
    (e : Sym2 V) (_he : e ∈ G.edgeSet) (del : EdgeColorable (G.deleteEdges {e}) G.maxDegree)
    (a : ℕ) (ha : a ∈ P) (hab : a ≠ b e) :
    let N := G.edgeFinset.filter (fun f => f ≠ e ∧ b f ≠ a ∧ ∃ v, v ∈ e ∧ v ∈ f)
    let U := G.edgeFinset.filter (fun f => f ≠ e ∧ b f ≠ a ∧ ¬ ∃ v, v ∈ e ∧ v ∈ f)
    let B := (U ×ˢ U).filter (fun z => b z.1 ≠ b z.2 ∧ ∃ v, v ∈ z.1 ∧ v ∈ z.2)
    2 * (G.maxDegree * (G.maxDegree - 1)) ≤
      2 * N.card * (G.maxDegree - 1) + B.card := by
  intro N U B
  let Q := P.erase a
  have qcard : Fintype.card Q = G.maxDegree := by
    rw [Fintype.card_coe, card_erase_of_mem ha, size, Nat.add_sub_cancel]
  obtain ⟨d, hd⟩ := del
  let l := (Fintype.equivFinOfCardEq qcard).symm
  let c : Sym2 V → Q := fun f => l (d f)
  let t : Sym2 V → Q := fun f => if h : b f ∈ Q then ⟨b f, h⟩ else c f
  have val (f) (hf : f ∈ G.edgeSet) (hna : b f ≠ a) : (t f).val = b f := by
    have h : b f ∈ Q := mem_erase.mpr ⟨hna, labels f hf⟩
    simp only [t, dif_pos h]
  have vu (f) (hf : f ∈ U) : (t f).val = b f := by
    obtain ⟨hg, _, hna, _⟩ := mem_filter.mp hf
    exact val _ (mem_edgeFinset.mp hg) hna
  have distinct (z) (hz : z ∈ B) : t z.1 ≠ t z.2 := by
    obtain ⟨hu, hne, _⟩ := mem_filter.mp hz
    obtain ⟨h₁,h₂⟩ := mem_product.mp hu
    intro ht
    exact hne ((vu _ h₁).symm.trans ((congrArg Subtype.val ht).trans (vu _ h₂)))
  suffices h : 2 * (Fintype.card Q * (Fintype.card Q - 1)) ≤
      2 * N.card * (Fintype.card Q - 1) + B.card by rwa [qcard] at h
  apply cover_bound c t N B distinct
  intro σ
  by_contra miss
  have near := fun h => miss (Or.inl h)
  have far := fun h => miss (Or.inr h)
  let x := fun f => (σ (c f)).val
  have xv (f) : x f ≠ a ∧ x f ∈ P := mem_erase.mp (σ (c f)).property
  have clash (f) (hf : f ∈ G.edgeSet) (hc : x f = b f) : σ (c f) = t f := by
    apply Subtype.ext
    exact hc.trans (val f hf (hc ▸ (xv f).1)).symm
  have away (f) (hf : f ∈ G.edgeSet) (hne : f ≠ e) (hc : x f = b f) : f ∈ U := by
    have hna : b f ≠ a := hc ▸ (xv f).1
    refine mem_filter.mpr ⟨mem_edgeFinset.mpr hf, hne, hna, ?_⟩
    intro hv
    exact near ⟨f, mem_filter.mpr ⟨mem_edgeFinset.mpr hf, hne, hna, hv⟩, clash f hf hc⟩
  let r := fun f => if f = e ∨ x f = b f then a else x f
  apply bad
  refine ⟨r, ?_, ?_⟩
  · intro u v w uv uw vw
    let f := s(u,v)
    let g := s(u,w)
    have hf : f ∈ G.edgeSet := (G.mem_edgeSet).mpr uv
    have hg : g ∈ G.edgeSet := (G.mem_edgeSet).mpr uw
    have hfg : f ≠ g := by
      intro eq
      rcases Sym2.eq_iff.mp eq with h | h
      · exact vw h.2
      · exact uw.ne h.1
    have touch : ∃ z, z ∈ f ∧ z ∈ g :=
      ⟨u, Sym2.mem_mk_left u v, Sym2.mem_mk_left u w⟩
    have rev : ∃ z, z ∈ g ∧ z ∈ f :=
      ⟨u, Sym2.mem_mk_left u w, Sym2.mem_mk_left u v⟩
    have sep (hfe : f ≠ e) (hge : g ≠ e) : x f ≠ x g := by
      intro eq
      have hf' : (G.deleteEdges {e}).Adj u v :=
        deleteEdges_adj.mpr ⟨uv, fun h => hfe (Set.mem_singleton_iff.mp h)⟩
      have hg' : (G.deleteEdges {e}).Adj u w :=
        deleteEdges_adj.mpr ⟨uw, fun h => hge (Set.mem_singleton_iff.mp h)⟩
      exact hd u v w hf' hg' vw (l.injective (σ.injective (Subtype.ext eq)))
    change r f ≠ r g
    unfold r
    split <;> split
    · next sf sg =>
      exfalso
      by_cases hfe : f = e
      · have hge : g ≠ e := hfe ▸ hfg.symm
        exact (mem_filter.mp (away g hg hge (sg.resolve_left hge))).2.2.2 (hfe ▸ touch)
      by_cases hge : g = e
      · exact (mem_filter.mp (away f hf hfe (sf.resolve_left hfe))).2.2.2 (hge ▸ rev)
      have cf := sf.resolve_left hfe
      have cg := sg.resolve_left hge
      have uf := away f hf hfe cf
      have ug := away g hg hge cg
      have diff : b f ≠ b g := by rw [← cf, ← cg]; exact sep hfe hge
      exact far ⟨f, g, mem_filter.mpr ⟨mem_product.mpr ⟨uf,ug⟩,diff,touch⟩,
        mem_filter.mpr ⟨mem_product.mpr ⟨ug,uf⟩,diff.symm,rev⟩, clash f hf cf, clash g hg cg⟩
    · exact (xv g).1.symm
    · exact (xv f).1
    · next sf sg => exact sep (not_or.mp sf).1 (not_or.mp sg).1
  · intro f hf
    unfold r
    split
    · next h =>
      refine ⟨ha, ?_⟩
      rcases h with h | h
      · rw [h]; exact hab
      · rw [← h]; exact (xv f).1.symm
    · next h => exact ⟨(xv f).2, (not_or.mp h).2⟩

end Graph

section Compression

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

-- Replace the unique possible color outside F by a common fresh color.
-- A coloring with this smaller palette lifts independently on each edge
-- assigned the fresh color, because those edges already form a matching.
private theorem compress (L : Sym2 V → Finset ℕ)
    (size : ∀ e ∈ G.edgeSet, (L e).card = G.maxDegree)
    (p : Sym2 V) (hp : p ∈ G.edgeSet) (near : ∀ e ∈ G.edgeSet, (L e \ L p).card ≤ 1)
    (diff : ∃ f ∈ G.edgeSet, L f ≠ L p)
    (bad : ¬ ∃ c : Sym2 V → ℕ, IsProperEdgeColoring G c ∧ ∀ e ∈ G.edgeSet, c e ∈ L e) :
    ∃ (P : Finset ℕ) (b : Sym2 V → ℕ), P.card = G.maxDegree + 1 ∧
      (∀ f ∈ G.edgeSet, b f ∈ P) ∧
      (∃ f ∈ G.edgeSet, b f ≠ b p) ∧
      ¬ ∃ r : Sym2 V → ℕ, IsProperEdgeColoring G r ∧
        ∀ f ∈ G.edgeSet, r f ∈ P ∧ r f ≠ b f := by
  obtain ⟨a, ha⟩ := (L p).exists_notMem
  let P := insert a (L p)
  have hcard : P.card = G.maxDegree + 1 := by
    unfold P
    rw [card_insert_of_notMem ha, size p hp]
  have chooseLabel (f : Sym2 V) :
      ∃ y z : ℕ, f ∈ G.edgeSet →
        y ∈ P ∧ (y = a ↔ L f = L p) ∧
        (∀ i ∈ P, i ≠ y → i ≠ a → i ∈ L f) ∧
        (a ≠ y → z ∈ L f ∧ z ∉ L p) := by
    by_cases hf : f ∈ G.edgeSet
    · by_cases same : L f = L p
      · refine ⟨a, 0, fun _ => ⟨mem_insert_self _ _, iff_of_true rfl same, ?_, ?_⟩⟩
        · intro i hi _ h
          rw [same]
          exact (mem_insert.mp hi).resolve_left h
        · exact fun h => (h rfl).elim
      have ext : (L f \ L p).Nonempty := by
        by_contra no
        apply same
        refine eq_of_subset_of_card_le ?_ (by rw [size p hp, size f hf])
        intro x hx
        by_contra h
        exact no ⟨x, mem_sdiff.mpr ⟨hx,h⟩⟩
      have one : (L p \ L f).card = 1 := by
        rw [card_sdiff_comm ((size p hp).trans (size f hf).symm)]
        exact Nat.le_antisymm (near f hf) (card_pos.mpr ext)
      obtain ⟨y, hy⟩ := card_eq_one.mp one
      have hy' : y ∈ L p := (mem_sdiff.mp (hy.symm ▸ mem_singleton_self y :
        y ∈ L p \ L f)).1
      obtain ⟨z,hz⟩ := ext
      refine ⟨y, z, fun _ => ⟨mem_insert_of_mem hy', iff_of_false
        (fun eq => ha (eq ▸ hy')) same, ?_, fun _ => mem_sdiff.mp hz⟩⟩
      intro i hi hn h
      by_contra n
      have : i ∈ L p \ L f := mem_sdiff.mpr ⟨(mem_insert.mp hi).resolve_left h,n⟩
      rw [hy, mem_singleton] at this
      exact hn this
    · exact ⟨0,0, fun h => (hf h).elim⟩
  choose b z hb using chooseLabel
  obtain ⟨f,hf,hd⟩ := diff
  refine ⟨P, b, hcard, fun g hg => (hb g hg).1,
    ⟨f,hf, fun eq => hd ((hb f hf).2.1.mp (eq.trans ((hb p hp).2.1.mpr rfl)))⟩, ?_⟩
  rintro ⟨r,proper,valid⟩
  let c := fun g => if r g = a then z g else r g
  have info (g) (hg : g ∈ G.edgeSet) : c g ∈ L g ∧ (c g ∈ L p ↔ r g ≠ a) := by
    obtain ⟨qr, ne⟩ := valid g hg
    obtain ⟨_, _, inside, outside⟩ := hb g hg
    unfold c
    split
    · next eq =>
      obtain ⟨hz,hn⟩ := outside (eq ▸ ne)
      exact ⟨hz, iff_of_false hn (not_not.mpr eq)⟩
    · next hn => exact ⟨inside _ qr ne hn, iff_of_true ((mem_insert.mp qr).resolve_left hn) hn⟩
  apply bad
  refine ⟨c, ?_, fun g hg => (info _ hg).1⟩
  intro u v w uv uw vw h
  have h₁ := (info _ ((G.mem_edgeSet).mpr uv)).2
  have h₂ := (info _ ((G.mem_edgeSet).mpr uw)).2
  rw [h, h₂] at h₁
  apply proper u v w uv uw vw
  by_cases ht : r s(u,v) = a
  · exact ht.trans (not_not.mp (fun ne => h₁.mp ne ht)).symm
  · simpa only [c, if_neg ht, if_neg (h₁.mpr ht)] using h

end Compression

section Structure

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
private theorem degree_two (no : ¬ EdgeColorable G G.maxDegree)
    (p : Sym2 V) (hp : p ∈ G.edgeSet) : 2 ≤ G.maxDegree := by
  have pos : 0 < G.maxDegree := by
    induction p using Sym2.inductionOn with
    | _ u v =>
      apply lt_of_lt_of_le _ (G.degree_le_maxDegree u)
      rw [← G.card_neighborFinset_eq_degree]
      exact card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr ((G.mem_edgeSet).mp hp)⟩
  by_contra! small
  apply no
  refine ⟨fun _ => ⟨0,pos⟩, ?_⟩
  intro u v w uv uw vw
  have h : 1 < (G.neighborFinset u).card :=
    one_lt_card.mpr ⟨v,(G.mem_neighborFinset u v).mpr uv,w,(G.mem_neighborFinset u w).mpr uw,vw⟩
  rw [G.card_neighborFinset_eq_degree] at h
  have := G.degree_le_maxDegree u
  omega

omit [DecidableEq V] in
private theorem mixed (no : ¬ EdgeColorable G G.maxDegree)
    (del : ∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) G.maxDegree)
    (b : Sym2 V → ℕ) (p q : Sym2 V) (hp : p ∈ G.edgeSet) (hq : q ∈ G.edgeSet)
    (diff : b q ≠ b p) : ∃ u v w, G.Adj u v ∧ G.Adj u w ∧ b s(u,v) ≠ b s(u,w) := by
  by_contra! same
  obtain ⟨c,hc⟩ := del p hp
  obtain ⟨d,hd⟩ := del q hq
  apply no
  refine ⟨fun f => if b f = b p then d f else c f, ?_⟩
  intro u v w uv uw vw
  simp only [same u v w uv uw]
  split
  · next h =>
    apply hd u v w _ _ vw
    · exact deleteEdges_adj.mpr ⟨uv, fun eq =>
        diff ((congrArg b (Set.mem_singleton_iff.mp eq).symm).trans ((same u v w uv uw).trans h))⟩
    · exact deleteEdges_adj.mpr ⟨uw, fun eq =>
        diff ((congrArg b (Set.mem_singleton_iff.mp eq).symm).trans h)⟩
  · next h =>
    apply hc u v w _ _ vw
    · exact deleteEdges_adj.mpr ⟨uv, fun eq =>
        h ((same u v w uv uw).symm.trans (congrArg b (Set.mem_singleton_iff.mp eq)))⟩
    · exact deleteEdges_adj.mpr ⟨uw, fun eq => h (congrArg b (Set.mem_singleton_iff.mp eq))⟩

private theorem degree_four (b : Sym2 V → ℕ)
    (mix : ∃ u v w, G.Adj u v ∧ G.Adj u w ∧ b s(u,v) ≠ b s(u,w))
    (many : ∀ e ∈ G.edgeSet, G.maxDegree ≤
      (G.edgeFinset.filter (fun f => f ≠ e ∧ b f = b e ∧ ∃ v, v ∈ e ∧ v ∈ f)).card) :
    4 ≤ G.maxDegree := by
  obtain ⟨u,v,w,huv,huw,diff⟩ := mix
  let S := fun i => (G.incidenceFinset u).filter (fun f => b f = i)
  have two (z) (huz : G.Adj u z) : 1 < (S (b s(u,z))).card := by
    let e := s(u,z)
    have he : e ∈ G.edgeSet := (G.mem_edgeSet).mpr huz
    have hi : e ∈ G.incidenceFinset z :=
      (G.mem_incidenceFinset z e).mpr ⟨he, Sym2.mem_mk_right u z⟩
    have hmem : e ∈ S (b e) := mem_filter.mpr
      ⟨(G.mem_incidenceFinset u e).mpr ⟨he, Sym2.mem_mk_left u z⟩,rfl⟩
    by_contra h
    have un : ∀ f ∈ S (b e), f = e := by
      intro f hf
      by_contra ne
      exact h (one_lt_card.mpr ⟨f,hf,e,hmem,ne⟩)
    have low := many e he
    have high : G.maxDegree ≤ ((G.incidenceFinset z).erase e).card := by
      apply low.trans
      apply card_le_card
      intro f hf
      obtain ⟨hg,ne,hb,t,hte,htf⟩ := mem_filter.mp hf
      have hm := mem_edgeFinset.mp hg
      refine mem_erase.mpr ⟨ne, (G.mem_incidenceFinset z f).mpr ⟨hm,?_⟩⟩
      rcases Sym2.mem_iff.mp hte with htu | htz
      · exact (ne (un f (mem_filter.mpr
          ⟨(G.mem_incidenceFinset u f).mpr ⟨hm,htu ▸ htf⟩,hb⟩))).elim
      · exact htz ▸ htf
    have ht : 0 < (G.incidenceFinset z).card := card_pos.mpr ⟨e,hi⟩
    rw [card_erase_of_mem hi] at high
    have hl : (G.incidenceFinset z).card ≤ G.maxDegree := by
      rw [G.card_incidenceFinset_eq_degree]; exact G.degree_le_maxDegree z
    omega
  have dis : Disjoint (S (b s(u,v))) (S (b s(u,w))) := by
    apply Finset.disjoint_left.mpr
    intro f hf hg
    exact diff ((mem_filter.mp hf).2.symm.trans (mem_filter.mp hg).2)
  have sub : S (b s(u,v)) ∪ S (b s(u,w)) ⊆ G.incidenceFinset u :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have h := card_le_card sub
  rw [card_union_of_disjoint dis, G.card_incidenceFinset_eq_degree] at h
  have := G.degree_le_maxDegree u
  have hv := two v huv
  have hw := two w huw
  omega

end Structure

section Bounds

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

-- The parent estimates apply again after compression. Two distinct
-- original lists may have become equal, so this is not just reindexing.
private theorem matching (P : Finset ℕ) (b : Sym2 V → ℕ)
    (del : ∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) G.maxDegree)
    (size : P.card = G.maxDegree + 1) (labels : ∀ f ∈ G.edgeSet, b f ∈ P)
    (bad : ¬ ∃ r : Sym2 V → ℕ, IsProperEdgeColoring G r ∧
      ∀ f ∈ G.edgeSet, r f ∈ P ∧ r f ≠ b f)
    (p q : Sym2 V) (hp : p ∈ G.edgeSet) (hq : q ∈ G.edgeSet) (diff : b q ≠ b p) :
    ∀ g ∈ G.edgeSet, let T := G.edgeFinset.filter (fun f => b f ≠ b g)
    G.maxDegree < T.card ∧ ∀ M : Finset (Sym2 V), M ⊆ T →
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → ¬ ∃ v, v ∈ e ∧ v ∈ f) →
      G.maxDegree + M.card ≤ T.card := by
  let L := fun f => P.erase (b f)
  have sz (f) (hf : f ∈ G.edgeSet) : (L f).card = G.maxDegree := by
    unfold L
    rw [card_erase_of_mem (labels f hf), size, Nat.add_sub_cancel]
  have no : ¬ ∃ r : Sym2 V → ℕ, IsProperEdgeColoring G r ∧
      ∀ f ∈ G.edgeSet, r f ∈ L f := by
    rintro ⟨r,hr,h⟩
    exact bad ⟨r,hr, fun f hf => And.symm (mem_erase.mp (h f hf))⟩
  have eq (f g) (hf : f ∈ G.edgeSet) : L f = L g ↔ b f = b g := by
    refine ⟨?_, fun h => by simp only [L,h]⟩
    intro h
    by_contra hn
    have hfg : b f ∈ L g := mem_erase.mpr ⟨hn, labels f hf⟩
    rw [← h] at hfg
    exact (mem_erase.mp hfg).1 rfl
  have ne : ¬ ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, L e = L f :=
    fun same => diff ((eq q p hq).mp (same q hq p hp))
  intro g hg T
  have near (f) (_hf : f ∈ G.edgeSet) : (L f \ L g).card ≤ 1 := by
    have h : L f \ L g ⊆ {b g} := by
      intro z hz
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hz
      apply mem_singleton.mpr
      by_contra hn
      exact h₂ (mem_erase.mpr ⟨hn, (mem_erase.mp h₁).2⟩)
    exact (card_le_card h).trans_eq (card_singleton _)
  have t : T = G.edgeFinset.filter (fun f => L f ≠ L g) := by
    apply filter_congr
    intro f hf
    exact not_congr (eq f g (mem_edgeFinset.mp hf)).symm
  rw [t]
  exact ⟨OMA.R_opg_list_colorings_of_edge_critical_graphs_R2.oneChange G L del sz no ne g hg near,
    OMA.R_opg_list_colorings_of_edge_critical_graphs_R2.matchBound G L del sz no ne g hg near⟩

end Bounds

-- Two forbidden labels, both present, with at least Δ neighbors of
-- the same label at every edge.
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ¬ EdgeColorable G G.maxDegree →
    (∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) G.maxDegree) →
    ∀ (P : Finset ℕ) (b : Sym2 V → ℕ), P.card = G.maxDegree + 1 →
    (∀ f ∈ G.edgeSet, b f ∈ P) →
    (∃ p ∈ G.edgeSet, ∃ q ∈ G.edgeSet, b q ≠ b p ∧
      ∀ f ∈ G.edgeSet, b f = b p ∨ b f = b q) →
    (∀ g ∈ G.edgeSet, let T := G.edgeFinset.filter (fun f => b f ≠ b g)
      G.maxDegree < T.card ∧ ∀ M : Finset (Sym2 V), M ⊆ T →
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → ¬ ∃ v, v ∈ e ∧ v ∈ f) →
      G.maxDegree + M.card ≤ T.card) →
    4 ≤ G.maxDegree →
    (∀ e ∈ G.edgeSet, G.maxDegree ≤
      (G.edgeFinset.filter (fun f => f ≠ e ∧ b f = b e ∧ ∃ v, v ∈ e ∧ v ∈ f)).card) →
    ∃ r : Sym2 V → ℕ, IsProperEdgeColoring G r ∧ ∀ f ∈ G.edgeSet, r f ∈ P ∧ r f ≠ b f

-- At least three forbidden labels. Every choice of deleted edge and
-- spare color meets the lower bound on single and paired conflicts.
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ¬ EdgeColorable G G.maxDegree →
    (∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) G.maxDegree) →
    ∀ (P : Finset ℕ) (b : Sym2 V → ℕ), P.card = G.maxDegree + 1 →
    (∀ f ∈ G.edgeSet, b f ∈ P) →
    (∃ p ∈ G.edgeSet, ∃ q ∈ G.edgeSet, ∃ r ∈ G.edgeSet,
      b q ≠ b p ∧ b r ≠ b p ∧ b r ≠ b q) →
    (∀ g ∈ G.edgeSet, let T := G.edgeFinset.filter (fun f => b f ≠ b g)
      G.maxDegree < T.card ∧ ∀ M : Finset (Sym2 V), M ⊆ T →
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → ¬ ∃ v, v ∈ e ∧ v ∈ f) →
      G.maxDegree + M.card ≤ T.card) →
    (∀ e ∈ G.edgeSet, ∀ a ∈ P, a ≠ b e →
      let N := G.edgeFinset.filter (fun f => f ≠ e ∧ b f ≠ a ∧ ∃ v, v ∈ e ∧ v ∈ f)
      let U := G.edgeFinset.filter (fun f => f ≠ e ∧ b f ≠ a ∧ ¬ ∃ v, v ∈ e ∧ v ∈ f)
      let B := (U ×ˢ U).filter (fun z => b z.1 ≠ b z.2 ∧ ∃ v, v ∈ z.1 ∧ v ∈ z.2)
      2 * (G.maxDegree * (G.maxDegree - 1)) ≤
        2 * N.card * (G.maxDegree - 1) + B.card) →
    ∃ r : Sym2 V → ℕ, IsProperEdgeColoring G r ∧ ∀ f ∈ G.edgeSet, r f ∈ P ∧ r f ≠ b f

theorem main : H1 → H2 → OMA.R_opg_list_colorings_of_edge_critical_graphs_R2.H1 := by
  intro h₁ h₂ V _ _ G _ no del L size ref large
  obtain ⟨p,hp,near⟩ := ref
  have diff : ∃ f ∈ G.edgeSet, L f ≠ L p := by
    obtain ⟨f,hf⟩ := card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) (large p hp near).1)
    exact ⟨f,mem_edgeFinset.mp (mem_filter.mp hf).1,(mem_filter.mp hf).2⟩
  by_contra bad
  obtain ⟨P,b,hP,labels,⟨q,hq,hd⟩,fail⟩ := compress G L size p hp near diff bad
  have mb := matching G P b del hP labels fail p q hp hq hd
  have bound (e) (he : e ∈ G.edgeSet) := necessary G hP labels fail e he (del e he)
  apply fail
  by_cases two : ∀ f ∈ G.edgeSet, b f = b p ∨ b f = b q
  · have many : ∀ e ∈ G.edgeSet, G.maxDegree ≤
        (G.edgeFinset.filter (fun f => f ≠ e ∧ b f = b e ∧ ∃ v, v ∈ e ∧ v ∈ f)).card := by
      intro e he
      have aux : ∃ a ∈ P, a ≠ b e ∧
          ∀ f ∈ G.edgeSet, (b f ≠ a ↔ b f = b e) := by
        rcases two e he with h | h
        · refine ⟨b q, labels q hq, h.symm ▸ hd, ?_⟩
          intro f hf
          rw [h]
          rcases two f hf with h' | h' <;> simp [h', hd, hd.symm]
        · refine ⟨b p, labels p hp, h.symm ▸ hd.symm, ?_⟩
          intro f hf
          rw [h]
          rcases two f hf with h' | h' <;> simp [h', hd, hd.symm]
      obtain ⟨a,ha,hne,eq⟩ := aux
      let N := G.edgeFinset.filter (fun f => f ≠ e ∧ b f ≠ a ∧ ∃ v, v ∈ e ∧ v ∈ f)
      let U := G.edgeFinset.filter (fun f => f ≠ e ∧ b f ≠ a ∧ ¬ ∃ v, v ∈ e ∧ v ∈ f)
      let B := (U ×ˢ U).filter (fun z => b z.1 ≠ b z.2 ∧ ∃ v, v ∈ z.1 ∧ v ∈ z.2)
      have single (f) (hf : f ∈ U) : b f = b e :=
        (eq f (mem_edgeFinset.mp (mem_filter.mp hf).1)).mp (mem_filter.mp hf).2.2.1
      have empty : B = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro z hz
        obtain ⟨hu,hb,_⟩ := mem_filter.mp hz
        obtain ⟨hf,hg⟩ := mem_product.mp hu
        exact hb ((single _ hf).trans (single _ hg).symm)
      have same : G.edgeFinset.filter (fun f => f ≠ e ∧ b f = b e ∧ ∃ v, v ∈ e ∧ v ∈ f) =
          N := by
        apply filter_congr
        intro f hf
        rw [eq f (mem_edgeFinset.mp hf)]
      have low : 2 * (G.maxDegree * (G.maxDegree - 1)) ≤
          2 * N.card * (G.maxDegree - 1) + B.card := bound e he a ha hne
      rw [empty, card_empty, add_zero, ← mul_assoc] at low
      rw [same]
      have := degree_two G no p hp
      have := Nat.le_of_mul_le_mul_right low (by omega)
      omega
    have four := degree_four G b (mixed G no del b p q hp hq hd) many
    exact h₁ V G no del P b hP labels ⟨p,hp,q,hq,hd,two⟩ mb four many
  · push Not at two
    obtain ⟨r,hr,h₁',h₂'⟩ := two
    exact h₂ V G no del P b hP labels ⟨p,hp,q,hq,r,hr,hd,h₁',h₂'⟩ mb bound

end OMA.R_opg_list_colorings_of_edge_critical_graphs_R2_H1_R1
