import OMAReductions.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1

open Function Equiv

/-- A connected locally finite simple graph has a countable vertex set. -/
lemma countable_of_connected_locally_finite {V : Type} {T : SimpleGraph V}
    (hConn : T.Connected) (hLocFin : ∀ v : V, (T.neighborSet v).Finite) :
    Countable V := by
  classical
  obtain ⟨v0⟩ := hConn.nonempty
  let ball : ℕ → Finset V := fun n =>
    Nat.rec {v0} (fun _ B => B ∪ B.biUnion (fun u => (hLocFin u).toFinset)) n
  have hstep : ∀ (n : ℕ) {a b : V}, a ∈ ball n → T.Adj a b → b ∈ ball (n + 1) := by
    intro n a b ha hab
    change b ∈ ball n ∪ (ball n).biUnion (fun u => (hLocFin u).toFinset)
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, ha, ?_⟩)
    exact (Set.Finite.mem_toFinset _).mpr hab
  have hwalk_gen : ∀ {a b : V} (p : T.Walk a b) (n : ℕ), a ∈ ball n → b ∈ ball (n + p.length) := by
    intro a b p
    induction p with
    | nil => intro n ha; simpa using ha
    | @cons x y z hxy q ih =>
      intro n hx
      have hz := ih (n + 1) (hstep n hx hxy)
      simpa [SimpleGraph.Walk.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hz
  have huniv : (Set.univ : Set V) ⊆ ⋃ n : ℕ, {x : V | x ∈ ball n} := by
    intro u _
    obtain ⟨p⟩ := hConn v0 u
    refine Set.mem_iUnion.mpr ⟨p.length, ?_⟩
    have h0 : v0 ∈ ball 0 := Finset.mem_singleton_self v0
    simpa using hwalk_gen p 0 h0
  have hcnt : (Set.univ : Set V).Countable :=
    (Set.countable_iUnion fun n => (ball n).finite_toSet.countable).mono huniv
  exact (Set.countable_univ_iff).mp hcnt

/-- Type synonym with discrete topology for pointwise convergence on `V`. -/
structure Disc (V : Type) where
  val : V

instance instTopologicalSpaceDisc (V : Type) : TopologicalSpace (Disc V) := ⊥

instance instDiscreteTopologyDisc (V : Type) : DiscreteTopology (Disc V) := ⟨rfl⟩

instance instT2SpaceDisc (V : Type) : T2Space (Disc V) := inferInstance

lemma countable_disc {V : Type} [Countable V] : Countable (Disc V) :=
  Function.Injective.countable (f := Disc.val) fun a b h => by cases a; cases b; cases h; rfl

lemma secondCountableTopology_disc {V : Type} [Countable V] :
    SecondCountableTopology (Disc V) := by
  have _ : Countable (Disc V) := countable_disc
  refine ⟨⟨Set.range (fun v : Disc V => ({v} : Set (Disc V))), Set.countable_range _, ?_⟩⟩
  refine TopologicalSpace.ext_iff.mpr fun s => ?_
  simp only [isOpen_discrete, true_iff]
  have hs : s = ⋃ x ∈ s, ({x} : Set (Disc V)) := by ext y; simp
  rw [hs]
  let _ : TopologicalSpace (Disc V) :=
    TopologicalSpace.generateFrom (Set.range (fun v : Disc V => ({v} : Set (Disc V))))
  exact isOpen_biUnion fun x _ => TopologicalSpace.isOpen_generateFrom_of_mem ⟨x, rfl⟩

/-- Color-preserving graph automorphisms of `(T, c)` as a standalone type. -/
structure TreeAut {V : Type} (T : SimpleGraph V) (c : V → Bool) where
  toPerm : Perm V
  map_adj' : ∀ u v, T.Adj (toPerm u) (toPerm v) ↔ T.Adj u v
  map_col' : ∀ u, c (toPerm u) = c u

lemma TreeAut.ext {V : Type} {T : SimpleGraph V} {c : V → Bool}
    {f g : TreeAut T c} (h : f.toPerm = g.toPerm) : f = g := by
  cases f; cases g; cases h; rfl

instance instGroupTreeAut {V : Type} (T : SimpleGraph V) (c : V → Bool) :
    Group (TreeAut T c) where
  one := ⟨1, fun _ _ => Iff.rfl, fun _ => rfl⟩
  mul f g := ⟨f.toPerm * g.toPerm,
    fun u v => (f.map_adj' (g.toPerm u) (g.toPerm v)).trans (g.map_adj' u v),
    fun u => (f.map_col' (g.toPerm u)).trans (g.map_col' u)⟩
  inv f := ⟨f.toPerm⁻¹,
    fun u v => by have h := f.map_adj' (f.toPerm⁻¹ u) (f.toPerm⁻¹ v); simpa using h.symm,
    fun u => by have h := f.map_col' (f.toPerm⁻¹ u); simpa using h.symm⟩
  mul_assoc a b d := TreeAut.ext (mul_assoc _ _ _)
  one_mul a := TreeAut.ext (one_mul _)
  mul_one a := TreeAut.ext (mul_one _)
  inv_mul_cancel a := TreeAut.ext (inv_mul_cancel _)

def embAut {V : Type} {T : SimpleGraph V} {c : V → Bool} :
    TreeAut T c → (V → Disc V) × (V → Disc V) :=
  fun f => (fun v => ⟨f.toPerm v⟩, fun v => ⟨f.toPerm.symm v⟩)

lemma embAut_injective {V : Type} {T : SimpleGraph V} {c : V → Bool} :
    Injective (@embAut V T c) := by
  intro f g h
  apply TreeAut.ext
  ext v
  exact congrArg Disc.val (congrFun (congrArg Prod.fst h) v)

instance instTopologicalSpaceTreeAut {V : Type} (T : SimpleGraph V) (c : V → Bool) :
    TopologicalSpace (TreeAut T c) :=
  TopologicalSpace.induced (@embAut V T c) inferInstance

lemma isInducing_embAut {V : Type} {T : SimpleGraph V} {c : V → Bool} :
    Topology.IsInducing (@embAut V T c) := ⟨rfl⟩

lemma isEmbedding_embAut {V : Type} {T : SimpleGraph V} {c : V → Bool} :
    Topology.IsEmbedding (@embAut V T c) := ⟨isInducing_embAut, embAut_injective⟩

instance instT2SpaceTreeAut {V : Type} (T : SimpleGraph V) (c : V → Bool) :
    T2Space (TreeAut T c) :=
  isEmbedding_embAut.t2Space

lemma continuous_embAut {V : Type} {T : SimpleGraph V} {c : V → Bool} :
    Continuous (@embAut V T c) :=
  isInducing_embAut.continuous

lemma continuous_eval_treeAut {V : Type} {T : SimpleGraph V} {c : V → Bool} (v : V) :
    Continuous (fun f : TreeAut T c => (⟨f.toPerm v⟩ : Disc V)) :=
  (continuous_apply v).comp (continuous_fst.comp continuous_embAut)

lemma continuous_comp_disc {V : Type} (v : V) :
    Continuous (fun p : (V → Disc V) × (V → Disc V) => p.1 (p.2 v).val) := by
  rw [continuous_discrete_rng]
  intro w
  rw [isOpen_iff_forall_mem_open]
  intro p hp
  let U : Set ((V → Disc V) × (V → Disc V)) :=
    ((fun q : (V → Disc V) × (V → Disc V) => q.1 (p.2 v).val) ⁻¹' {w}) ∩
    ((fun q : (V → Disc V) × (V → Disc V) => q.2 v) ⁻¹' {p.2 v})
  refine ⟨U, ?_, ?_, ?_⟩
  · intro q hq
    change q.1 (q.2 v).val = w
    have h2 : q.2 v = p.2 v := hq.2
    rw [h2]
    exact hq.1
  · refine IsOpen.inter ?_ ?_
    · exact (isOpen_discrete ({w} : Set (Disc V))).preimage
        ((continuous_apply (p.2 v).val).comp continuous_fst)
    · exact (isOpen_discrete ({p.2 v} : Set (Disc V))).preimage
        ((continuous_apply v).comp continuous_snd)
  · exact ⟨hp, rfl⟩

instance instIsTopologicalGroupTreeAut {V : Type} (T : SimpleGraph V) (c : V → Bool) :
    IsTopologicalGroup (TreeAut T c) where
  continuous_mul := by
    rw [isInducing_embAut.continuous_iff]
    refine Continuous.prodMk ?_ ?_
    · refine continuous_pi fun v => ?_
      have hc : Continuous (fun p : TreeAut T c × TreeAut T c =>
          ((embAut p.1).1, (embAut p.2).1)) :=
        Continuous.prodMk
          ((continuous_fst.comp continuous_embAut).comp continuous_fst)
          ((continuous_fst.comp continuous_embAut).comp continuous_snd)
      exact (continuous_comp_disc v).comp hc
    · refine continuous_pi fun v => ?_
      have hc : Continuous (fun p : TreeAut T c × TreeAut T c =>
          ((embAut p.2).2, (embAut p.1).2)) :=
        Continuous.prodMk
          ((continuous_snd.comp continuous_embAut).comp continuous_snd)
          ((continuous_snd.comp continuous_embAut).comp continuous_fst)
      exact (continuous_comp_disc v).comp hc
  continuous_inv := by
    rw [isInducing_embAut.continuous_iff]
    exact Continuous.prodMk
      (continuous_snd.comp continuous_embAut)
      (continuous_fst.comp continuous_embAut)

lemma isCompact_stab_treeAut {V : Type} {T : SimpleGraph V} {c : V → Bool}
    (hTree : T.IsTree) (hLocFin : ∀ v : V, (T.neighborSet v).Finite) (v0 : V) :
    IsCompact {f : TreeAut T c | f.toPerm v0 = v0} := by
  classical
  let ball : ℕ → Finset V := fun n =>
    Nat.rec {v0} (fun _ B => B ∪ B.biUnion (fun u => (hLocFin u).toFinset)) n
  have hstep : ∀ (n : ℕ) {a b : V}, a ∈ ball n → T.Adj a b → b ∈ ball (n + 1) := by
    intro n a b ha hab
    change b ∈ ball n ∪ (ball n).biUnion (fun u => (hLocFin u).toFinset)
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, ha, ?_⟩)
    exact (Set.Finite.mem_toFinset _).mpr hab
  have hwalk_ball : ∀ {a b : V} (p : T.Walk a b) (n : ℕ), a ∈ ball n → b ∈ ball (n + p.length) := by
    intro a b p
    induction p with
    | nil => intro n ha; simpa using ha
    | @cons x y z hxy q ih =>
      intro n hx
      have hz := ih (n + 1) (hstep n hx hxy)
      simpa [SimpleGraph.Walk.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hz
  let distV : V → ℕ := fun u => (hTree.connected v0 u).some.length
  have hball_pres : ∀ (f : TreeAut T c), f.toPerm v0 = v0 → ∀ u : V, f.toPerm u ∈ ball (distV u) := by
    intro f hf u
    let p : T.Walk v0 u := (hTree.connected v0 u).some
    let fp : T.Walk v0 (f.toPerm u) :=
      (p.map ⟨f.toPerm, fun {a b} hab => (f.map_adj' a b).mpr hab⟩).copy hf rfl
    have h0 : v0 ∈ ball 0 := Finset.mem_singleton_self v0
    have hlen : fp.length = distV u := by simp [fp, distV, p]
    have hm := hwalk_ball fp 0 h0
    simpa [hlen] using hm
  let box1 : Set (V → Disc V) :=
    Set.pi Set.univ (fun u => Disc.mk '' {x : V | x ∈ ball (distV u)})
  have hbox1_comp : IsCompact box1 :=
    isCompact_univ_pi fun u => ((ball (distV u)).finite_toSet.image Disc.mk).isCompact
  let box : Set ((V → Disc V) × (V → Disc V)) := box1 ×ˢ box1
  have hbox_comp : IsCompact box := hbox1_comp.prod hbox1_comp
  let S : Set (TreeAut T c) := {f | f.toPerm v0 = v0}
  have hsub_box : embAut '' S ⊆ box := by
    rintro _ ⟨f, hf, rfl⟩
    refine ⟨fun u _ => ⟨f.toPerm u, hball_pres f hf u, rfl⟩, fun u _ => ?_⟩
    have hfinv : f⁻¹.toPerm v0 = v0 := by
      change f.toPerm.symm v0 = v0
      exact f.toPerm.symm_apply_eq.mpr hf.symm
    exact ⟨f.toPerm.symm u, hball_pres f⁻¹ hfinv u, rfl⟩
  have himg_eq :
      embAut '' S =
        (⋂ u : V, {p : (V → Disc V) × (V → Disc V) | p.1 (p.2 u).val = ⟨u⟩}) ∩
        (⋂ u : V, {p : (V → Disc V) × (V → Disc V) | p.2 (p.1 u).val = ⟨u⟩}) ∩
        (⋂ u : V, ⋂ v : V, {p : (V → Disc V) × (V → Disc V) | T.Adj u v → T.Adj (p.1 u).val (p.1 v).val}) ∩
        (⋂ u : V, ⋂ v : V, {p : (V → Disc V) × (V → Disc V) | T.Adj u v → T.Adj (p.2 u).val (p.2 v).val}) ∩
        (⋂ u : V, {p : (V → Disc V) × (V → Disc V) | c (p.1 u).val = c u}) ∩
        {p : (V → Disc V) × (V → Disc V) | p.1 v0 = ⟨v0⟩} := by
    ext p
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · rintro ⟨f, hf, rfl⟩
      refine ⟨⟨⟨⟨⟨fun u => by simp [embAut], fun u => by simp [embAut]⟩,
        fun u v huv => (f.map_adj' u v).mpr huv⟩,
        fun u v huv => (f⁻¹.map_adj' u v).mpr huv⟩,
        fun u => f.map_col' u⟩, by change (⟨f.toPerm v0⟩ : Disc V) = ⟨v0⟩; exact congrArg Disc.mk hf⟩
    · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
      let e : Perm V :=
        ⟨fun u => (p.1 u).val, fun u => (p.2 u).val,
         fun u => congrArg Disc.val (h2 u), fun u => congrArg Disc.val (h1 u)⟩
      have he_adj : ∀ u v, T.Adj (e u) (e v) ↔ T.Adj u v := by
        intro u v
        constructor
        · intro huv
          have := h4 (p.1 u).val (p.1 v).val huv
          rw [congrArg Disc.val (h2 u), congrArg Disc.val (h2 v)] at this
          exact this
        · exact h3 u v
      refine ⟨⟨e, he_adj, h5⟩, congrArg Disc.val h6, ?_⟩
      ext u <;> rfl
  have himg_closed : IsClosed (embAut '' S) := by
    rw [himg_eq]
    refine (((((isClosed_iInter fun u => ?_).inter
      (isClosed_iInter fun u => ?_)).inter
      (isClosed_iInter fun u => isClosed_iInter fun v => ?_)).inter
      (isClosed_iInter fun u => isClosed_iInter fun v => ?_)).inter
      (isClosed_iInter fun u => ?_)).inter ?_
    · exact isClosed_eq (continuous_comp_disc u) continuous_const
    · exact isClosed_eq ((continuous_comp_disc u).comp continuous_swap) continuous_const
    · by_cases huv : T.Adj u v
      · have hcont : Continuous (fun p : (V → Disc V) × (V → Disc V) => (p.1 u, p.1 v)) :=
          ((continuous_apply u).comp continuous_fst).prodMk ((continuous_apply v).comp continuous_fst)
        have : {p : (V → Disc V) × (V → Disc V) | T.Adj u v → T.Adj (p.1 u).val (p.1 v).val} =
            (fun p : (V → Disc V) × (V → Disc V) => (p.1 u, p.1 v)) ⁻¹'
              {q : Disc V × Disc V | T.Adj q.1.val q.2.val} := by
          ext p; simp [huv]
        rw [this]
        exact (isClosed_discrete _).preimage hcont
      · have : {p : (V → Disc V) × (V → Disc V) | T.Adj u v → T.Adj (p.1 u).val (p.1 v).val} = Set.univ := by
          ext p; simp [huv]
        rw [this]; exact isClosed_univ
    · by_cases huv : T.Adj u v
      · have hcont : Continuous (fun p : (V → Disc V) × (V → Disc V) => (p.2 u, p.2 v)) :=
          ((continuous_apply u).comp continuous_snd).prodMk ((continuous_apply v).comp continuous_snd)
        have : {p : (V → Disc V) × (V → Disc V) | T.Adj u v → T.Adj (p.2 u).val (p.2 v).val} =
            (fun p : (V → Disc V) × (V → Disc V) => (p.2 u, p.2 v)) ⁻¹'
              {q : Disc V × Disc V | T.Adj q.1.val q.2.val} := by
          ext p; simp [huv]
        rw [this]
        exact (isClosed_discrete _).preimage hcont
      · have : {p : (V → Disc V) × (V → Disc V) | T.Adj u v → T.Adj (p.2 u).val (p.2 v).val} = Set.univ := by
          ext p; simp [huv]
        rw [this]; exact isClosed_univ
    · have hcont : Continuous (fun p : (V → Disc V) × (V → Disc V) => p.1 u) :=
        (continuous_apply u).comp continuous_fst
      exact (isClosed_discrete {w : Disc V | c w.val = c u}).preimage hcont
    · exact isClosed_eq ((continuous_apply v0).comp continuous_fst) continuous_const
  exact isInducing_embAut.isCompact_iff.mpr (hbox_comp.of_isClosed_subset himg_closed hsub_box)

lemma locallyCompactSpace_treeAut {V : Type} {T : SimpleGraph V} {c : V → Bool}
    (hTree : T.IsTree) (hLocFin : ∀ v : V, (T.neighborSet v).Finite) :
    LocallyCompactSpace (TreeAut T c) := by
  obtain ⟨v0⟩ := hTree.connected.nonempty
  let S : Set (TreeAut T c) := {f : TreeAut T c | f.toPerm v0 = v0}
  have hS_comp : IsCompact S := isCompact_stab_treeAut hTree hLocFin v0
  have hS_open : IsOpen S := by
    have heq : S = (fun f : TreeAut T c => (⟨f.toPerm v0⟩ : Disc V)) ⁻¹' ({⟨v0⟩} : Set (Disc V)) := by
      ext f; simp [S]
    rw [heq]
    exact (isOpen_discrete ({⟨v0⟩} : Set (Disc V))).preimage (continuous_eval_treeAut v0)
  have hWLC : WeaklyLocallyCompactSpace (TreeAut T c) := by
    refine ⟨fun x => ?_⟩
    refine ⟨(x * ·) '' S, hS_comp.image (continuous_const_mul x), ?_⟩
    have hopen : IsOpen ((x * ·) '' S) := (isOpenMap_mul_left x) S hS_open
    exact hopen.mem_nhds ⟨1, rfl, mul_one x⟩
  exact WeaklyLocallyCompactSpace.locallyCompactSpace

end OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1

open OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1 Function Equiv

theorem OMA.solution : OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
  classical
  intro G hG hFG V T c ρ hTrees hFaith hFinStab hCoc N hN_norm hN_ne hN_global
  let Aut : Fin 2 → Type := fun i => TreeAut (T i) (c i)
  have hCountV : ∀ i, Countable (V i) := fun i =>
    countable_of_connected_locally_finite (hTrees i).1.connected (fun v => ((hTrees i).2.2.2.2.1 v).1)
  have hAutSC : ∀ i, SecondCountableTopology (Aut i) := by
    intro i
    have _ : Countable (V i) := hCountV i
    have _ : SecondCountableTopology (Disc (V i)) := secondCountableTopology_disc
    exact isInducing_embAut.secondCountableTopology
  have hAutLC : ∀ i, LocallyCompactSpace (Aut i) := fun i =>
    locallyCompactSpace_treeAut (hTrees i).1 (fun v => ((hTrees i).2.2.2.2.1 v).1)
  let ρAut : ∀ i, G →* Aut i := fun i =>
    { toFun := fun g =>
        ⟨ρ i g,
          fun u v => ⟨fun h => by
              have := (hTrees i).2.2.1 g⁻¹ (ρ i g u) (ρ i g v) h
              simpa [map_inv] using this,
            (hTrees i).2.2.1 g u v⟩,
          (hTrees i).2.2.2.1 g⟩
      map_one' := TreeAut.ext (map_one (ρ i))
      map_mul' := fun a b => TreeAut.ext (map_mul (ρ i) a b) }
  let Hsub : ∀ i, Subgroup (Aut i) := fun i => (ρAut i).range.topologicalClosure
  let H : Fin 2 → Type := fun i => Hsub i
  have hHsc : ∀ i, SecondCountableTopology (H i) := fun i => by
    have _ : SecondCountableTopology (Aut i) := hAutSC i
    exact Topology.IsInducing.subtypeVal.secondCountableTopology
  have hHlc : ∀ i, LocallyCompactSpace (H i) := fun i => by
    have _ : LocallyCompactSpace (Aut i) := hAutLC i
    exact (Subgroup.isClosed_topologicalClosure (ρAut i).range).locallyCompactSpace
  let ι : ∀ i, G →* H i := fun i =>
    { toFun := fun g => ⟨ρAut i g, Subgroup.le_topologicalClosure (ρAut i).range ⟨g, rfl⟩⟩
      map_one' := Subtype.ext (map_one (ρAut i))
      map_mul' := fun a b => Subtype.ext (map_mul (ρAut i) a b) }
  have hDense : ∀ i, DenseRange (ι i) := by
    intro i
    rw [denseRange_iff_closure_range]
    ext x
    simp only [Set.mem_univ, iff_true]
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    have himg : Subtype.val '' Set.range (ι i) = ((ρAut i).range : Set (Aut i)) := by
      ext y
      simp [ι]
    change x.1 ∈ closure (Subtype.val '' Set.range (ι i))
    rw [himg]
    exact x.2
  let M : ∀ i, Subgroup (H i) := fun i => (N.map (ι i)).topologicalClosure
  have hStabComp : ∀ (i : Fin 2) (v0 : V i), IsCompact {h : H i | h.1.toPerm v0 = v0} := by
    intro i v0
    have hcompA : IsCompact {f : Aut i | f.toPerm v0 = v0} :=
      isCompact_stab_treeAut (hTrees i).1 (fun v => ((hTrees i).2.2.2.2.1 v).1) v0
    have hclH : IsClosed (Hsub i : Set (Aut i)) := Subgroup.isClosed_topologicalClosure _
    have himg : Subtype.val '' {h : H i | h.1.toPerm v0 = v0} =
        {f : Aut i | f.toPerm v0 = v0} ∩ (Hsub i : Set (Aut i)) := by
      ext f
      simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_inter_iff]
      constructor
      · rintro ⟨⟨x, hx⟩, hxv, rfl⟩; exact ⟨hxv, hx⟩
      · rintro ⟨hfv, hfH⟩; exact ⟨⟨f, hfH⟩, hfv, rfl⟩
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    change IsCompact (Subtype.val '' {h : H i | h.1.toPerm v0 = v0})
    rw [himg]
    exact hcompA.inter_right hclH
  have hM : ∀ i, (M i).Normal ∧ IsClosed (M i : Set (H i)) ∧
      closure (ι i '' (N : Set G)) = (M i : Set (H i)) ∧ CompactSpace (H i ⧸ M i) := by
    intro i
    have hM_cl : IsClosed (M i : Set (H i)) := Subgroup.isClosed_topologicalClosure _
    have hM_eq : closure (ι i '' (N : Set G)) = (M i : Set (H i)) := rfl
    have hM_norm : (M i).Normal := by
      refine ⟨fun x hx h => ?_⟩
      have hconj_range : ∀ g : G, ι i g * x * (ι i g)⁻¹ ∈ M i := by
        intro g
        have hcont : Continuous (fun y : H i => ι i g * y * (ι i g)⁻¹) :=
          (continuous_const_mul (ι i g)).mul continuous_const
        have hsubN : ι i '' (N : Set G) ⊆ (fun y : H i => ι i g * y * (ι i g)⁻¹) ⁻¹' (M i : Set (H i)) := by
          rintro _ ⟨n, hn, rfl⟩
          change ι i g * ι i n * (ι i g)⁻¹ ∈ M i
          rw [← map_inv, ← map_mul, ← map_mul]
          exact Subgroup.le_topologicalClosure _ ⟨g * n * g⁻¹, hN_norm.conj_mem n hn g, rfl⟩
        exact closure_minimal hsubN (hM_cl.preimage hcont) hx
      have hset_cl : IsClosed {y : H i | y * x * y⁻¹ ∈ M i} := by
        have hcont : Continuous (fun y : H i => y * x * y⁻¹) :=
          (continuous_id.mul continuous_const).mul continuous_inv
        exact hM_cl.preimage hcont
      have hsub : Set.range (ι i) ⊆ {y : H i | y * x * y⁻¹ ∈ M i} := by
        rintro _ ⟨g, rfl⟩; exact hconj_range g
      have huniv : (Set.univ : Set (H i)) ⊆ {y : H i | y * x * y⁻¹ ∈ M i} := by
        rw [← (hDense i).closure_eq]
        exact closure_minimal hsub hset_cl
      exact huniv (Set.mem_univ h)
    have hM_comp : CompactSpace (H i ⧸ M i) := by
      obtain ⟨b, hb⟩ := (hN_global i).1
      obtain ⟨u0⟩ := (hTrees i).1.connected.nonempty
      have hdeg_pos : 0 < Nat.card ((T i).neighborSet u0) := by
        have := ((hTrees i).2.2.2.2.1 u0).2; omega
      have hne_nb : ((T i).neighborSet u0).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        rw [hempty] at hdeg_pos; simp at hdeg_pos
      obtain ⟨u1, hu1⟩ := hne_nb
      have hv0_ex : ∃ v0 : V i, c i v0 = b := by
        have hne : c i u0 ≠ c i u1 := (hTrees i).2.1 u0 u1 hu1
        cases hc0 : c i u0 <;> cases hc1 : c i u1 <;> cases b <;> simp_all
        · exact ⟨u0, hc0⟩
        · exact ⟨u1, hc1⟩
        · exact ⟨u1, hc1⟩
        · exact ⟨u0, hc0⟩
      obtain ⟨v0, hv0⟩ := hv0_ex
      let Ki : Set (H i) := {h : H i | h.1.toPerm v0 = v0}
      have hKi_comp : IsCompact Ki := hStabComp i v0
      have hsurj : (QuotientGroup.mk : H i → H i ⧸ M i) '' Ki = Set.univ := by
        ext q
        simp only [Set.mem_image, Set.mem_univ, iff_true]
        obtain ⟨h, rfl⟩ := Quotient.exists_rep q
        have hch : c i (h.1.toPerm v0) = b := (h.1.map_col' v0).trans hv0
        obtain ⟨n, hn, hnv⟩ := hb (h.1.toPerm v0) v0 hch hv0
        let k : H i := ι i n * h
        refine ⟨k, ?_, ?_⟩
        · change ρ i n (h.1.toPerm v0) = v0; exact hnv
        · refine QuotientGroup.eq.mpr ?_
          have hmem : (ι i n)⁻¹ ∈ M i :=
            (M i).inv_mem (Subgroup.le_topologicalClosure _ ⟨n, hn, rfl⟩)
          have hconj := hM_norm.conj_mem (ι i n)⁻¹ hmem h⁻¹
          rw [inv_inv] at hconj
          have heq : k⁻¹ * h = h⁻¹ * (ι i n)⁻¹ * h := by dsimp [k]; rw [mul_inv_rev]
          rw [heq]
          exact hconj
      rw [← isCompact_univ_iff, ← hsurj]
      exact hKi_comp.image continuous_quot_mk
    exact ⟨hM_norm, hM_cl, hM_eq, hM_comp⟩
  let Δ : G →* H 0 × H 1 := MonoidHom.prod (ι 0) (ι 1)
  have hInj : Injective Δ := by
    intro g1 g2 hEq
    have h1 : Δ (g1 * g2⁻¹) = 1 := by rw [map_mul, map_inv, hEq, mul_inv_cancel]
    have h0 : ∀ i : Fin 2, ρ i (g1 * g2⁻¹) = 1 := by
      intro i
      fin_cases i
      · exact congrArg (fun p : H 0 × H 1 => p.1.1.toPerm) h1
      · exact congrArg (fun p : H 0 × H 1 => p.2.1.toPerm) h1
    exact mul_inv_eq_one.mp (hFaith (g1 * g2⁻¹) h0)
  obtain ⟨v0⟩ := (hTrees 0).1.connected.nonempty
  obtain ⟨v1⟩ := (hTrees 1).1.connected.nonempty
  let U0 : Set (H 0) := {h : H 0 | h.1.toPerm v0 = v0}
  let U1 : Set (H 1) := {h : H 1 | h.1.toPerm v1 = v1}
  let U : Set (H 0 × H 1) := U0 ×ˢ U1
  have hU0_open : IsOpen U0 := by
    have hcont : Continuous (fun h : H 0 => (⟨h.1.toPerm v0⟩ : Disc (V 0))) :=
      (continuous_eval_treeAut v0).comp continuous_subtype_val
    have heq : U0 = (fun h : H 0 => (⟨h.1.toPerm v0⟩ : Disc (V 0))) ⁻¹' ({⟨v0⟩} : Set (Disc (V 0))) := by
      ext h; simp [U0]
    rw [heq]
    exact (isOpen_discrete ({⟨v0⟩} : Set (Disc (V 0)))).preimage hcont
  have hU1_open : IsOpen U1 := by
    have hcont : Continuous (fun h : H 1 => (⟨h.1.toPerm v1⟩ : Disc (V 1))) :=
      (continuous_eval_treeAut v1).comp continuous_subtype_val
    have heq : U1 = (fun h : H 1 => (⟨h.1.toPerm v1⟩ : Disc (V 1))) ⁻¹' ({⟨v1⟩} : Set (Disc (V 1))) := by
      ext h; simp [U1]
    rw [heq]
    exact (isOpen_discrete ({⟨v1⟩} : Set (Disc (V 1)))).preimage hcont
  have hU_open : IsOpen U := hU0_open.prod hU1_open
  have hU_mul : ∀ a ∈ U, ∀ b ∈ U, a * b ∈ U := by
    intro a ha b hb
    refine ⟨?_, ?_⟩
    · change a.1.1.toPerm (b.1.1.toPerm v0) = v0; rw [hb.1, ha.1]
    · change a.2.1.toPerm (b.2.1.toPerm v1) = v1; rw [hb.2, ha.2]
  have hU_inv : ∀ a ∈ U, a⁻¹ ∈ U := by
    intro a ha
    refine ⟨?_, ?_⟩
    · change a.1.1.toPerm.symm v0 = v0; exact a.1.1.toPerm.symm_apply_eq.mpr ha.1.symm
    · change a.2.1.toPerm.symm v1 = v1; exact a.2.1.toPerm.symm_apply_eq.mpr ha.2.symm
  have hU_one : (1 : H 0 × H 1) ∈ U := ⟨rfl, rfl⟩
  have hU_inter_fin : ((Δ.range : Set (H 0 × H 1)) ∩ U).Finite := by
    have heq : (Δ.range : Set (H 0 × H 1)) ∩ U =
        Δ '' {g : G | ρ 0 g v0 = v0 ∧ ρ 1 g v1 = v1} := by
      ext p
      simp only [Set.mem_inter_iff, SetLike.mem_coe, MonoidHom.mem_range, Set.mem_image,
        Set.mem_setOf_eq]
      constructor
      · rintro ⟨⟨g, rfl⟩, hU⟩; exact ⟨g, ⟨hU.1, hU.2⟩, rfl⟩
      · rintro ⟨g, ⟨h0, h1⟩, rfl⟩; exact ⟨⟨g, rfl⟩, ⟨h0, h1⟩⟩
    rw [heq]
    have _ : Finite {g : G | ρ 0 g v0 = v0 ∧ ρ 1 g v1 = v1} := hFinStab v0 v1
    exact (Set.toFinite _).image Δ
  have hShift_fin : ∀ x : H 0 × H 1,
      ((Δ.range : Set (H 0 × H 1)) ∩ ((fun p => x⁻¹ * p) ⁻¹' U)).Finite := by
    intro x
    by_cases hne : ((Δ.range : Set (H 0 × H 1)) ∩ ((fun p => x⁻¹ * p) ⁻¹' U)).Nonempty
    · obtain ⟨y, hyΔ, hyU⟩ := hne
      have hsub : ((Δ.range : Set (H 0 × H 1)) ∩ ((fun p => x⁻¹ * p) ⁻¹' U)) ⊆
          (y * ·) '' ((Δ.range : Set (H 0 × H 1)) ∩ U) := by
        intro z ⟨hzΔ, hzU⟩
        refine ⟨y⁻¹ * z, ⟨Δ.range.mul_mem (Δ.range.inv_mem hyΔ) hzΔ, ?_⟩, mul_inv_cancel_left y z⟩
        have heq : y⁻¹ * z = (x⁻¹ * y)⁻¹ * (x⁻¹ * z) := by
          rw [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
        rw [heq]
        exact hU_mul _ (hU_inv _ hyU) _ hzU
      exact (hU_inter_fin.image (y * ·)).subset hsub
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne]
      exact Set.finite_empty
  have hClosed : IsClosed (Δ.range : Set (H 0 × H 1)) := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx
    let W : Set (H 0 × H 1) := (fun p => x⁻¹ * p) ⁻¹' U
    let Fset : Set (H 0 × H 1) := (Δ.range : Set (H 0 × H 1)) ∩ W
    have hW_open : IsOpen W := hU_open.preimage (continuous_const_mul x⁻¹)
    have hF_closed : IsClosed Fset := (hShift_fin x).isClosed
    refine ⟨W \ Fset, ?_, hW_open.sdiff hF_closed, ?_⟩
    · intro p ⟨hpW, hpnotF⟩ hpΔ; exact hpnotF ⟨hpΔ, hpW⟩
    · refine ⟨?_, fun h => hx h.1⟩
      change x⁻¹ * x ∈ U
      rw [inv_mul_cancel]
      exact hU_one
  have hDisc : DiscreteTopology Δ.range := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    let W : Set (H 0 × H 1) := (fun p => x.1⁻¹ * p) ⁻¹' U
    let Fset : Set (H 0 × H 1) := ((Δ.range : Set (H 0 × H 1)) ∩ W) \ {x.1}
    have hW_open : IsOpen W := hU_open.preimage (continuous_const_mul x.1⁻¹)
    have hF_closed : IsClosed Fset := ((hShift_fin x.1).diff).isClosed
    have hpre : (Subtype.val : Δ.range → H 0 × H 1) ⁻¹' (W \ Fset) = {x} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_diff, Set.mem_singleton_iff, Fset]
      constructor
      · rintro ⟨hyW, hnotF⟩
        by_contra hne
        exact hnotF ⟨⟨y.2, hyW⟩, fun h => hne (Subtype.ext h)⟩
      · rintro rfl
        refine ⟨?_, fun h => h.2 rfl⟩
        change y.1⁻¹ * y.1 ∈ U
        rw [inv_mul_cancel]
        exact hU_one
    rw [← hpre]
    exact (hW_open.sdiff hF_closed).preimage continuous_subtype_val
  have hComp : CompactSpace ((H 0 × H 1) ⧸ Δ.range) := by
    obtain ⟨F, hF⟩ := hCoc
    have hK0_comp : IsCompact U0 := hStabComp 0 v0
    have hK1_comp : IsCompact U1 := hStabComp 1 v1
    let piece : V 0 × V 1 → Set (H 0 × H 1) :=
      fun w => {p : H 0 × H 1 | p.1.1.toPerm v0 = w.1 ∧ p.2.1.toPerm v1 = w.2}
    have hpiece_comp : ∀ w : V 0 × V 1, IsCompact (piece w) := by
      intro w
      by_cases hne : (piece w).Nonempty
      · obtain ⟨p0, hp0⟩ := hne
        have heq : piece w = (p0 * ·) '' U := by
          ext p
          simp only [piece, Set.mem_setOf_eq, Set.mem_image, U, Set.mem_prod, U0, U1]
          constructor
          · intro hp
            refine ⟨p0⁻¹ * p, ⟨?_, ?_⟩, mul_inv_cancel_left p0 p⟩
            · change p0.1.1.toPerm.symm (p.1.1.toPerm v0) = v0
              rw [hp.1, ← hp0.1]; exact p0.1.1.toPerm.symm_apply_apply v0
            · change p0.2.1.toPerm.symm (p.2.1.toPerm v1) = v1
              rw [hp.2, ← hp0.2]; exact p0.2.1.toPerm.symm_apply_apply v1
          · rintro ⟨q, ⟨hq0, hq1⟩, rfl⟩
            refine ⟨?_, ?_⟩
            · change p0.1.1.toPerm (q.1.1.toPerm v0) = w.1; rw [hq0, hp0.1]
            · change p0.2.1.toPerm (q.2.1.toPerm v1) = w.2; rw [hq1, hp0.2]
        rw [heq]
        exact (hK0_comp.prod hK1_comp).image (continuous_const_mul p0)
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        rw [hne]; exact isCompact_empty
    let Kpair : Set (H 0 × H 1) := ⋃ w ∈ (F : Set (V 0 × V 1)), piece w
    have hKpair_comp : IsCompact Kpair :=
      F.finite_toSet.isCompact_biUnion fun w _ => hpiece_comp w
    let Kinv : Set (H 0 × H 1) := Inv.inv '' Kpair
    have hKinv_comp : IsCompact Kinv := hKpair_comp.image continuous_inv
    have hsurj : (QuotientGroup.mk : H 0 × H 1 → (H 0 × H 1) ⧸ Δ.range) '' Kinv = Set.univ := by
      ext q
      simp only [Set.mem_image, Set.mem_univ, iff_true]
      obtain ⟨p, rfl⟩ := Quotient.exists_rep q
      obtain ⟨g, hg⟩ := hF (p.1⁻¹.1.toPerm v0, p.2⁻¹.1.toPerm v1)
      let r : H 0 × H 1 := Δ g * p⁻¹
      have hr : r ∈ Kpair := by
        refine Set.mem_biUnion hg ⟨?_, ?_⟩
        · change ρ 0 g (p.1⁻¹.1.toPerm v0) = _; rfl
        · change ρ 1 g (p.2⁻¹.1.toPerm v1) = _; rfl
      refine ⟨r⁻¹, ⟨r, hr, rfl⟩, ?_⟩
      refine QuotientGroup.eq.mpr ?_
      refine ⟨g, ?_⟩
      dsimp [r]
      rw [inv_inv, inv_mul_cancel_right]
    rw [← isCompact_univ_iff, ← hsurj]
    exact hKinv_comp.image continuous_quot_mk
  exact ⟨H, inferInstance, inferInstance, inferInstance, hHlc, hHsc, inferInstance,
    ι, M, hDense, hM, hInj, hClosed, hDisc, hComp⟩

