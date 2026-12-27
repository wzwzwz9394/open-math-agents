import OMAReductions.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2


open Function Equiv Subgroup Topology

private def permPair {W : Type} (s : Perm W) : (W → W) × (W → W) :=
  (s, s.symm)

private theorem continuous_discrete_eval {W Z : Type} [TopologicalSpace W]
    [DiscreteTopology W] [TopologicalSpace Z] {f : Z → W → W} {x : Z → W}
    (hf : Continuous f) (hx : Continuous x) : Continuous (fun z => f z (x z)) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  have he : ∀ᶠ y in nhds z, x y = x z :=
    hx.continuousAt ((isOpen_discrete {x z}).mem_nhds (Set.mem_singleton _))
  apply ((continuous_apply (x z)).comp hf).continuousAt.congr_of_eventuallyEq
  exact he.mono fun y hy => by change f y (x y) = f y (x z); rw [hy]

section GraphBalls

variable {W : Type}

private def graphBall (T : SimpleGraph W) (w : W) : ℕ → Set W
  | 0 => {w}
  | n + 1 => graphBall T w n ∪ ⋃ v ∈ graphBall T w n, T.neighborSet v

private theorem graphBall_finite (T : SimpleGraph W) (w : W)
    (hfin : ∀ v, (T.neighborSet v).Finite) (n : ℕ) : (graphBall T w n).Finite := by
  induction n with
  | zero => exact Set.finite_singleton _
  | succ n ih => exact ih.union (ih.biUnion fun v _ => hfin v)

private theorem graphBall_step {T : SimpleGraph W} {w v : W} (h : T.Adj w v)
    (n : ℕ) : graphBall T v n ⊆ graphBall T w (n + 1) := by
  induction n with
  | zero =>
    intro x hx
    have he : x = v := hx
    subst x
    exact Or.inr (Set.mem_biUnion (Set.mem_singleton w) h)
  | succ n ih =>
    rintro x (hx | hx)
    · exact Or.inl (ih hx)
    · obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp hx
      exact Or.inr (Set.mem_biUnion (ih hy) hxy)

private theorem walk_mem_graphBall (T : SimpleGraph W) {w v : W} (p : T.Walk w v) :
    v ∈ graphBall T w p.length := by
  induction p with
  | nil => exact Set.mem_singleton _
  | cons h p ih => exact graphBall_step h p.length ih

private theorem graphBall_mapsTo (T : SimpleGraph W) {s : Perm W}
    (h : ∀ u v, T.Adj u v → T.Adj (s u) (s v)) (w : W) (n : ℕ) :
    Set.MapsTo s (graphBall T w n) (graphBall T (s w) n) := by
  induction n with
  | zero => exact Set.mapsTo_singleton.mpr (Set.mem_singleton _)
  | succ n ih =>
    rintro x (hx | hx)
    · exact Or.inl (ih hx)
    · obtain ⟨v, hv, hadj⟩ := Set.mem_iUnion₂.mp hx
      exact Or.inr (Set.mem_biUnion (ih hv) (h v x hadj))

private theorem graphBall_covers (T : SimpleGraph W) (hc : T.Connected) (w : W) :
    (⋃ n, graphBall T w n) = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨p⟩ := hc.preconnected w x
  exact Set.mem_iUnion.mpr ⟨p.length, walk_mem_graphBall T p⟩

end GraphBalls

section PermTopology

variable {W : Type} [TopologicalSpace W] [DiscreteTopology W]

local instance permTopology : TopologicalSpace (Perm W) :=
  TopologicalSpace.induced permPair inferInstance

omit [DiscreteTopology W] in
private theorem permPair_inducing : IsInducing (permPair : Perm W → _) := ⟨rfl⟩

omit [DiscreteTopology W] in
private theorem permPair_embedding : IsEmbedding (permPair : Perm W → _) :=
  ⟨permPair_inducing, fun _ _ h => Equiv.ext (congrFun (congrArg Prod.fst h))⟩

private theorem permPair_closed : IsClosedEmbedding (permPair : Perm W → _) := by
  refine ⟨permPair_embedding, ?_⟩
  have heq : Set.range (permPair : Perm W → _) =
      {f : (W → W) × (W → W) | (∀ x, f.1 (f.2 x) = x) ∧ (∀ x, f.2 (f.1 x) = x)} := by
    ext f
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨s.apply_symm_apply, s.symm_apply_apply⟩
    · intro hf
      exact ⟨⟨f.1, f.2, hf.2, hf.1⟩, rfl⟩
  rw [heq, Set.ofPred_and, Set.ofPred_forall, Set.ofPred_forall]
  exact (isClosed_iInter fun x =>
    isClosed_eq (continuous_discrete_eval continuous_fst ((continuous_apply x).comp continuous_snd))
      continuous_const).inter
    (isClosed_iInter fun x =>
      isClosed_eq (continuous_discrete_eval continuous_snd ((continuous_apply x).comp continuous_fst))
        continuous_const)

local instance permTopologicalGroup : IsTopologicalGroup (Perm W) where
  continuous_mul := permPair_inducing.continuous_iff.mpr (by
    have h : Continuous (permPair : Perm W → _) := permPair_inducing.continuous
    change Continuous (fun r : Perm W × Perm W =>
      ((fun x : W => r.1 (r.2 x)), (fun x : W => r.2.symm (r.1.symm x))))
    refine (continuous_pi fun x => ?_).prodMk (continuous_pi fun x => ?_)
    · exact continuous_discrete_eval (h.fst.comp continuous_fst)
        ((continuous_apply x).comp (h.fst.comp continuous_snd))
    · exact continuous_discrete_eval (h.snd.comp continuous_snd)
        ((continuous_apply x).comp (h.snd.comp continuous_fst)))
  continuous_inv := permPair_inducing.continuous_iff.mpr (by
    have h : Continuous (permPair : Perm W → _) := permPair_inducing.continuous
    exact h.snd.prodMk h.fst)

omit [DiscreteTopology W] in
private theorem perm_eval_continuous (w : W) : Continuous (fun s : Perm W => s w) :=
  (continuous_apply w).comp permPair_inducing.continuous.fst

private theorem closed_stabilizer (w : W) : IsClosed {s : Perm W | s w = w} :=
  isClosed_singleton.preimage (perm_eval_continuous w)

private theorem open_stabilizer (w : W) : IsOpen {s : Perm W | s w = w} :=
  (isOpen_discrete {w}).preimage (perm_eval_continuous w)

private theorem compact_perm_stabilizer {G : Type} [Group G] (T : SimpleGraph W)
    (hc : T.Connected) (hloc : ∀ v, (T.neighborSet v).Finite)
    (ρ : G →* Perm W) (hρ : ∀ g u v, T.Adj u v → T.Adj (ρ g u) (ρ g v))
    (w : W) :
    IsCompact ({s : Perm W | s w = w} ∩ (ρ.range.topologicalClosure : Set (Perm W))) := by
  classical
  have hex (v : W) : ∃ n, v ∈ graphBall T w n := by
    apply Set.mem_iUnion.mp
    rw [graphBall_covers T hc w]
    trivial
  choose n hn using hex
  let C : Set (W → W) := Set.pi Set.univ (fun v => graphBall T w (n v))
  have hC : IsCompact C :=
    isCompact_univ_pi fun v => (graphBall_finite T w hloc (n v)).isCompact
  have hAdj {s : Perm W} (hs : s ∈ ρ.range.topologicalClosure) (u v : W)
      (huv : T.Adj u v) : T.Adj (s u) (s v) := by
    have hclosed : IsClosed {t : Perm W | T.Adj (t u) (t v)} :=
      (isClosed_discrete {p : W × W | T.Adj p.1 p.2}).preimage
        ((perm_eval_continuous u).prodMk (perm_eval_continuous v))
    exact closure_minimal (by rintro _ ⟨g, rfl⟩; exact hρ g u v huv) hclosed hs
  apply (permPair_closed.isCompact_preimage (hC.prod hC)).of_isClosed_subset
    ((closed_stabilizer w).inter ρ.range.isClosed_topologicalClosure)
  intro s hs
  have hsw : s w = w := hs.1
  have hinvw : s⁻¹ w = w := by
    change s.symm w = w
    exact (congrArg s.symm hsw).symm.trans (s.symm_apply_apply w)
  constructor
  · intro v _
    change s v ∈ graphBall T w (n v)
    have hm := graphBall_mapsTo T (hAdj hs.2) w (n v) (hn v)
    simpa only [hsw] using hm
  · intro v _
    change s⁻¹ v ∈ graphBall T w (n v)
    have hm := graphBall_mapsTo T (hAdj (ρ.range.topologicalClosure.inv_mem hs.2)) w (n v) (hn v)
    simpa only [hinvw] using hm

theorem completion_of_graph_action : OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
  classical
  intro G W hG T ρ hc hfin hρ
  let : TopologicalSpace W := ⊥
  let : DiscreteTopology W := ⟨rfl⟩
  obtain ⟨w⟩ := hc.nonempty
  have : Countable W := by
    apply Set.countable_univ_iff.mp
    rw [← graphBall_covers T hc w]
    exact Set.countable_iUnion fun n => (graphBall_finite T w hfin n).countable
  have : T2Space (Perm W) := permPair_embedding.t2Space
  have : SecondCountableTopology (Perm W) := permPair_embedding.secondCountableTopology
  let L := ρ.range.topologicalClosure
  let inc : ρ.range →* L := ρ.range.inclusion ρ.range.le_topologicalClosure
  let p : G →* L := inc.comp ρ.rangeRestrict
  have hdense : DenseRange inc :=
    (denseRange_inclusion_iff (ρ.range.le_topologicalClosure)).mpr subset_rfl
  have hp : DenseRange p :=
    hdense.comp (MonoidHom.rangeRestrict_surjective ρ).denseRange
      (continuous_subtype_val.subtype_mk _)
  have hCount : SecondCountableTopology L :=
    (show IsEmbedding (fun s : L => (s : Perm W)) from .subtypeVal).secondCountableTopology
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, hCount,
    p, L.subtype, hp, Subtype.val_injective, rfl, ?_⟩
  intro v
  refine ⟨(open_stabilizer v).preimage continuous_subtype_val, ?_⟩
  have hcompact := compact_perm_stabilizer T hc hfin ρ hρ v
  have hpre := ρ.range.isClosed_topologicalClosure.isClosedEmbedding_subtypeVal.isCompact_preimage hcompact
  exact hpre.of_isClosed_subset ((closed_stabilizer v).preimage continuous_subtype_val)
    (fun s hs => ⟨hs, s.2⟩)

end PermTopology

end OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 :=
  OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2.completion_of_graph_action
