import OMAReductions.R_opg_behzads_conjecture_R1

-- Reduction opg-behzads-conjecture.R1.H2.R2 of step opg-behzads-conjecture.R1.H2
-- Credit: @zainhash

/-!
Split the edge set into two nonempty parts whose incident vertex sets intersect in at
most one vertex. Use the same palette on the two smaller spanning subgraphs. A colour
permutation aligns the colour of the shared vertex and separates the colours of the
edges incident to it, using at most d incident colours in total. Induction on edge count
reduces to graphs without such a split, with separate bipartite and non-bipartite cases.
-/

namespace OMA.R_opg_behzads_conjecture_R1_H2_R2

open OMA.S_opg_behzads_conjecture

private theorem recolor {α : Type} [Fintype α] [DecidableEq α]
    {A B : Finset α} {a b : α} (ha : a ∉ A) (hb : b ∉ B)
    (hcard : A.card + B.card + 1 ≤ Fintype.card α) :
    ∃ σ : α ≃ α, σ b = a ∧ ∀ x ∈ B, σ x ∉ A := by
  classical
  let available : Finset α := Finset.univ \ insert a A
  have havail : B.card ≤ available.card := by
    dsimp [available]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_insert_of_notMem ha]
    omega
  obtain ⟨C, hC, hCcard⟩ := Finset.exists_subset_card_eq havail
  have haC : a ∉ C := fun hm => (Finset.mem_sdiff.mp (hC hm)).2 (Finset.mem_insert_self _ _)
  let f : (↑B : Type) ≃ (↑C : Type) := Fintype.equivOfCardEq (by simpa using hCcard.symm)
  let e : (↑(insert b B) : Type) ≃ (↑(insert a C) : Type) :=
    (Finset.subtypeInsertEquivOption hb).trans
      ((Equiv.optionCongr f).trans (Finset.subtypeInsertEquivOption haC).symm)
  have he : e.extendSubtype b = a := by
    rw [Equiv.extendSubtype_apply_of_mem e b (Finset.mem_insert_self _ _)]
    simp [e, Finset.subtypeInsertEquivOption, Equiv.optionCongr]
  refine ⟨e.extendSubtype, he, fun x hx hxA => ?_⟩
  have hxTarget : e.extendSubtype x ∈ insert a C := e.extendSubtype_mem x (Finset.mem_insert_of_mem hx)
  rcases Finset.mem_insert.mp hxTarget with hxa | hxC
  · exact hb (e.extendSubtype.injective (hxa.trans he.symm) ▸ hx)
  · exact (Finset.mem_sdiff.mp (hC hxC)).2 (Finset.mem_insert_of_mem hxA)

private theorem has_neighbor {V : Type} {G : SimpleGraph V} (e : G.edgeSet)
    {v : V} (hv : v ∈ (e : Sym2 V)) : ∃ w, G.Adj v w := by
  obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hv
  refine ⟨w, G.mem_edgeSet.mp ?_⟩
  exact hw ▸ e.property

private theorem color_incidence {V α : Type} [Fintype V] [DecidableEq V] [DecidableEq α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (cv : V → α) (ce : G.edgeSet → α)
    (h : IsTotalColoring G cv ce) :
    ∃ s : Finset α, s.card = G.degree v ∧ cv v ∉ s ∧
      ∀ e : G.edgeSet, v ∈ (e : Sym2 V) → ce e ∈ s := by
  classical
  let asEdge (e : G.incidenceSet v) : G.edgeSet := ⟨e.val, e.property.1⟩
  let f (e : G.incidenceSet v) := ce (asEdge e)
  have hf : Function.Injective f := by
    intro e e' he
    by_contra hne
    exact h.2.1 _ _ (fun eq => hne (Subtype.ext (congrArg (fun e : G.edgeSet => e.val) eq)))
      ⟨v, e.property.2, e'.property.2⟩ he
  refine ⟨Finset.univ.image f, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hf, Finset.card_univ, G.card_incidenceSet_eq_degree]
  · intro hx
    obtain ⟨e, _, he⟩ := Finset.mem_image.mp hx
    exact h.2.2 (asEdge e) v e.property.2 he
  · intro e hv
    exact Finset.mem_image.mpr ⟨⟨e.val, e.property, hv⟩, Finset.mem_univ _, rfl⟩

/-- Total colourings can be glued across a split whose two sides share at most one
incident vertex. The permutation aligns its vertex colour and separates its incident
edge palettes. -/
private theorem glue {V : Type} [Fintype V] [DecidableEq V] (L R : SimpleGraph V)
    [DecidableRel L.Adj] [DecidableRel R.Adj] (c : V) (d : ℕ)
    (hdisj : Disjoint L.edgeSet R.edgeSet)
    (hcut : ∀ v u w, L.Adj v u → R.Adj v w → v = c)
    (hd : L.degree c + R.degree c ≤ d)
    (hl : ∃ (cv : V → Fin (d + 2)) (ce : L.edgeSet → Fin (d + 2)), IsTotalColoring L cv ce)
    (hr : ∃ (cv : V → Fin (d + 2)) (ce : R.edgeSet → Fin (d + 2)), IsTotalColoring R cv ce) :
    ∃ (cv : V → Fin (d + 2)) (ce : (L ⊔ R).edgeSet → Fin (d + 2)),
      IsTotalColoring (L ⊔ R) cv ce := by
  classical
  obtain ⟨lv, le, hL⟩ := hl
  obtain ⟨rv, re, hR⟩ := hr
  obtain ⟨A, hAcard, ha, hA⟩ := color_incidence L c lv le hL
  obtain ⟨B, hBcard, hb, hB⟩ := color_incidence R c rv re hR
  obtain ⟨σ, hσc, hσ⟩ := recolor ha hb (by rw [hAcard, hBcard, Fintype.card_fin]; omega)
  let cv (v : V) := if v = c ∨ ∃ w, L.Adj v w then lv v else σ (rv v)
  have leftVertex {v w : V} (h : L.Adj v w) : cv v = lv v := if_pos (Or.inr ⟨w, h⟩)
  have rightVertex {v w : V} (h : R.Adj v w) : cv v = σ (rv v) := by
    by_cases hvc : v = c
    · subst v
      exact (if_pos (Or.inl rfl)).trans hσc.symm
    · refine if_neg (fun he => he.elim hvc ?_)
      rintro ⟨u, hu⟩
      exact hvc (hcut v u w hu h)
  let iL (e : L.edgeSet) : (L ⊔ R).edgeSet := ⟨e.val, SimpleGraph.edgeSet_mono le_sup_left e.property⟩
  let iR (e : R.edgeSet) : (L ⊔ R).edgeSet := ⟨e.val, SimpleGraph.edgeSet_mono le_sup_right e.property⟩
  have memEither (e : (L ⊔ R).edgeSet) : e.val ∈ L.edgeSet ∪ R.edgeSet :=
    SimpleGraph.edgeSet_sup L R ▸ e.property
  let ce (e : (L ⊔ R).edgeSet) := if h : e.val ∈ L.edgeSet then le ⟨e.val, h⟩
    else σ (re ⟨e.val, (memEither e).resolve_left h⟩)
  have leftEdge (e : L.edgeSet) : ce (iL e) = le e := by simp [ce, iL, e.property]
  have rightEdge (e : R.edgeSet) : ce (iR e) = σ (re e) := by
    have hn : e.val ∉ L.edgeSet := fun h => Set.disjoint_left.mp hdisj h e.property
    simp [ce, iR, hn]
  have classify (e : (L ⊔ R).edgeSet) : (∃ f, iL f = e) ∨ (∃ f, iR f = e) := by
    rcases memEither e with hl | hr
    · exact Or.inl ⟨⟨e.val, hl⟩, rfl⟩
    · exact Or.inr ⟨⟨e.val, hr⟩, rfl⟩
  have cross {e : L.edgeSet} {f : R.edgeSet} {v : V} (he : v ∈ (e : Sym2 V))
      (hf : v ∈ (f : Sym2 V)) : le e ≠ σ (re f) := by
    obtain ⟨u, hu⟩ := has_neighbor e he
    obtain ⟨w, hw⟩ := has_neighbor f hf
    have hv := hcut v u w hu hw
    subst v
    exact fun hei => hσ (re f) (hB f hf) (hei ▸ hA e he)
  refine ⟨cv, ce, ?_, ?_, ?_⟩
  · intro u v huv
    rcases huv with h | h
    · rw [leftVertex h, leftVertex h.symm]
      exact hL.1 u v h
    · rw [rightVertex h, rightVertex h.symm]
      exact fun eq => hR.1 u v h (σ.injective eq)
  · rintro e f hne ⟨v, he, hf⟩
    rcases classify e with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> rcases classify f with ⟨f, rfl⟩ | ⟨f, rfl⟩
    · rw [leftEdge, leftEdge]
      exact hL.2.1 e f (fun h => hne (congrArg iL h)) ⟨v, he, hf⟩
    · rw [leftEdge, rightEdge]
      exact cross he hf
    · rw [rightEdge, leftEdge]
      exact (cross hf he).symm
    · rw [rightEdge, rightEdge]
      exact fun h => hR.2.1 e f (fun h' => hne (congrArg iR h')) ⟨v, he, hf⟩ (σ.injective h)
  · intro e v hv
    rcases classify e with ⟨e, rfl⟩ | ⟨e, rfl⟩
    · obtain ⟨w, hw⟩ := has_neighbor e hv
      rw [leftEdge, leftVertex hw]
      exact hL.2.2 e v hv
    · obtain ⟨w, hw⟩ := has_neighbor e hv
      rw [rightEdge, rightVertex hw]
      exact fun h => hR.2.2 e v hv (σ.injective h)

private theorem smaller_side {V : Type} [Finite V] {L R G : SimpleGraph V}
    (hUnion : L ⊔ R = G) (hR : R ≠ ⊥) (hDisj : Disjoint L.edgeSet R.edgeSet) :
    L.edgeSet.ncard < G.edgeSet.ncard := by
  have hs : L.edgeSet ⊆ G.edgeSet := SimpleGraph.edgeSet_mono (hUnion ▸ le_sup_left)
  have ht : R.edgeSet ⊆ G.edgeSet := SimpleGraph.edgeSet_mono (hUnion ▸ le_sup_right)
  refine Set.ncard_lt_ncard (lt_of_le_of_ne hs fun heq => ?_)
  obtain ⟨e, he⟩ := SimpleGraph.edgeSet_nonempty.mpr hR
  exact Set.disjoint_left.mp hDisj (heq.symm ▸ ht he) he

private theorem degree_split {V : Type} [Fintype V] [DecidableEq V] {L R G : SimpleGraph V}
    [DecidableRel L.Adj] [DecidableRel R.Adj] [DecidableRel G.Adj]
    (hUnion : L ⊔ R = G) (hDisj : Disjoint L.edgeSet R.edgeSet) (v : V) :
    L.degree v + R.degree v = G.degree v := by
  classical
  have hd : Disjoint (L.neighborFinset v) (R.neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro w hl hr
    exact Set.disjoint_left.mp hDisj (L.mem_edgeSet.mpr ((L.mem_neighborFinset v w).mp hl))
      (R.mem_edgeSet.mpr ((R.mem_neighborFinset v w).mp hr))
  have he : G.neighborFinset v = L.neighborFinset v ∪ R.neighborFinset v := by
    ext w
    rw [Finset.mem_union, L.mem_neighborFinset, R.mem_neighborFinset, G.mem_neighborFinset, ← hUnion]
    rfl
  rw [← L.card_neighborFinset_eq_degree, ← R.card_neighborFinset_eq_degree,
    ← G.card_neighborFinset_eq_degree, he, Finset.card_union_of_disjoint hd]

private theorem color_from_blocks {V : Type} [Fintype V] (d : ℕ)
    (hBlock : ∀ (G : SimpleGraph V) [DecidableRel G.Adj], (∀ v, G.degree v ≤ d) →
      (¬ ∃ (L R : SimpleGraph V) (c : V), L ⊔ R = G ∧ L ≠ ⊥ ∧ R ≠ ⊥ ∧
        Disjoint L.edgeSet R.edgeSet ∧ (∀ v u w, L.Adj v u → R.Adj v w → v = c)) →
      ∃ (cv : V → Fin (d + 2)) (ce : G.edgeSet → Fin (d + 2)), IsTotalColoring G cv ce)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d) :
    ∃ (cv : V → Fin (d + 2)) (ce : G.edgeSet → Fin (d + 2)), IsTotalColoring G cv ce := by
  classical
  induction hn : G.edgeSet.ncard using Nat.strong_induction_on generalizing G with
  | h n ih =>
    by_cases hs : ∃ (L R : SimpleGraph V) (c : V), L ⊔ R = G ∧ L ≠ ⊥ ∧ R ≠ ⊥ ∧
        Disjoint L.edgeSet R.edgeSet ∧ (∀ v u w, L.Adj v u → R.Adj v w → v = c)
    · obtain ⟨L, R, c, hUnion, hL, hR, hDisj, hCut⟩ := hs
      let _ : DecidableRel L.Adj := Classical.decRel _
      let _ : DecidableRel R.Adj := Classical.decRel _
      have hld (v : V) : L.degree v ≤ d :=
        (SimpleGraph.degree_le_of_le (v := v) (hUnion ▸ le_sup_left)).trans (hdeg v)
      have hrd (v : V) : R.degree v ≤ d :=
        (SimpleGraph.degree_le_of_le (v := v) (hUnion ▸ le_sup_right)).trans (hdeg v)
      have hln : L.edgeSet.ncard < n := hn ▸ smaller_side hUnion hR hDisj
      have hrn : R.edgeSet.ncard < n :=
        hn ▸ smaller_side (L := R) (R := L) (by rw [sup_comm, hUnion]) hL hDisj.symm
      have hcd : L.degree c + R.degree c ≤ d := (degree_split hUnion hDisj c).trans_le (hdeg c)
      rw [← hUnion]
      exact glue L R c d hDisj hCut hcd (ih _ hln L hld rfl) (ih _ hrn R hrd rfl)
    · exact hBlock G hdeg hs

-- The total-colouring to missing-colour transfer is from R1.H2.R1, by @galkatz373.
private theorem forces_stays_false {V : Type} {G : SimpleGraph V} {d : ℕ}
    {a : V → Bool → Fin (d + 2)}
    (hproper : ∀ u v : V, G.Adj u v → a u false ≠ a v false) :
    ∀ {p q : V × Bool},
      Relation.ReflTransGen (fun x y : V × Bool => G.Adj x.1 y.1 ∧ a x.1 x.2 = a y.1 (!y.2)) p q →
      p.2 = false → q.2 = false := by
  intro p q hrt
  induction hrt with
  | refl => exact id
  | @tail y z _ hstep ih =>
    intro hp
    have hy : y.2 = false := ih hp
    rcases hstep with ⟨hadj, heq⟩
    rw [hy] at heq
    cases hz : z.2 with
    | false => rfl
    | true =>
      rw [hz] at heq
      exact absurd heq (hproper y.1 z.1 hadj)

private theorem of_total_coloring {V : Type} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d)
    {cv : V → Fin (d + 2)} {ce : G.edgeSet → Fin (d + 2)}
    (htot : IsTotalColoring G cv ce) :
    ∃ (ce' : G.edgeSet → Fin (d + 2)) (a : V → Bool → Fin (d + 2)),
      (∀ (e f : G.edgeSet), e ≠ f → (∃ v : V, v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V)) → ce' e ≠ ce' f) ∧
      (∀ v, a v false ≠ a v true) ∧
      (∀ (e : G.edgeSet) (v : V), v ∈ (e : Sym2 V) → ∀ b, ce' e ≠ a v b) ∧
      (let forces := fun (x y : V × Bool) ↦ G.Adj x.1 y.1 ∧ a x.1 x.2 = a y.1 (!y.2)
       ∀ v : V, ¬ (Relation.ReflTransGen forces (v, false) (v, true) ∧
         Relation.ReflTransGen forces (v, true) (v, false))) := by
  classical
  have hex_spare : ∀ v : V, ∃ c : Fin (d + 2),
      c ≠ cv v ∧ ∀ (e : G.edgeSet), v ∈ (e : Sym2 V) → c ≠ ce e := by
    intro v
    let incCols : Finset (Fin (d + 2)) :=
      (G.neighborFinset v).attach.image fun w =>
        ce ⟨s(v, w.1), G.mem_edgeSet.mpr ((SimpleGraph.mem_neighborFinset G v w.1).mp w.2)⟩
    let used : Finset (Fin (d + 2)) := insert (cv v) incCols
    have hcard : used.card ≤ d + 1 := by
      calc used.card ≤ incCols.card + 1 := Finset.card_insert_le _ _
        _ ≤ (G.neighborFinset v).attach.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ = (G.neighborFinset v).card + 1 := by rw [Finset.card_attach]
        _ = d + 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hreg v]
    have hnonempty : (Finset.univ \ used).Nonempty := by
      rw [← Finset.card_pos]
      have hsub : Finset.univ.card - used.card ≤ (Finset.univ \ used).card :=
        Finset.le_card_sdiff used Finset.univ
      rw [Finset.card_univ, Fintype.card_fin] at hsub
      omega
    obtain ⟨c, hc⟩ := hnonempty
    rw [Finset.mem_sdiff] at hc
    refine ⟨c, ?_, ?_⟩
    · intro hcv; exact hc.2 (by simp [used, hcv])
    · intro e hve hce
      obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hve
      have hvw : G.Adj v w := by
        have := e.2
        rw [hw] at this
        exact G.mem_edgeSet.mp this
      have he_eq : e = ⟨s(v, w), hvw⟩ := Subtype.ext hw
      apply hc.2
      simp only [used, Finset.mem_insert, incCols, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists]
      right
      refine ⟨w, (SimpleGraph.mem_neighborFinset G v w).mpr hvw, ?_⟩
      rw [← he_eq, hce]
  choose spare hspare_v hspare_e using hex_spare
  let a : V → Bool → Fin (d + 2) := fun v b => match b with
    | false => cv v
    | true => spare v
  refine ⟨ce, a, htot.2.1, ?_, ?_, ?_⟩
  · intro v; exact (hspare_v v).symm
  · intro e v hv b
    cases b with
    | false => exact htot.2.2 e v hv
    | true => exact (hspare_e v e hv).symm
  · dsimp only
    intro v ⟨hft, _⟩
    have hfalse := forces_stays_false (a := a) (fun u w hadj => htot.1 u w hadj) hft rfl
    exact Bool.noConfusion hfalse

/-- Bipartite graphs with no nontrivial edge partition meeting in at most one vertex. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
    (∀ v, G.degree v ≤ d) → G.IsBipartite →
    (¬ ∃ (L R : SimpleGraph V) (c : V), L ⊔ R = G ∧ L ≠ ⊥ ∧ R ≠ ⊥ ∧
      Disjoint L.edgeSet R.edgeSet ∧ (∀ v u w, L.Adj v u → R.Adj v w → v = c)) →
    ∃ (cv : V → Fin (d + 2)) (ce : G.edgeSet → Fin (d + 2)), IsTotalColoring G cv ce

/-- Non-bipartite graphs with no nontrivial edge partition meeting in at most one vertex. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
    (∀ v, G.degree v ≤ d) → ¬ G.IsBipartite →
    (¬ ∃ (L R : SimpleGraph V) (c : V), L ⊔ R = G ∧ L ≠ ⊥ ∧ R ≠ ⊥ ∧
      Disjoint L.edgeSet R.edgeSet ∧ (∀ v u w, L.Adj v u → R.Adj v w → v = c)) →
    ∃ (cv : V → Fin (d + 2)) (ce : G.edgeSet → Fin (d + 2)), IsTotalColoring G cv ce

theorem main : H1 → H2 → OMA.R_opg_behzads_conjecture_R1.H2 := by
  intro h1 h2 V _ _ G _ d hreg _
  classical
  have hBlock := fun (K : SimpleGraph V) [DecidableRel K.Adj] hdeg hs =>
    if h : K.IsBipartite then h1 V K d hdeg h hs else h2 V K d hdeg h hs
  obtain ⟨cv, ce, hColor⟩ := color_from_blocks d hBlock G (fun v => le_of_eq (hreg v))
  exact of_total_coloring G hreg hColor

end OMA.R_opg_behzads_conjecture_R1_H2_R2
