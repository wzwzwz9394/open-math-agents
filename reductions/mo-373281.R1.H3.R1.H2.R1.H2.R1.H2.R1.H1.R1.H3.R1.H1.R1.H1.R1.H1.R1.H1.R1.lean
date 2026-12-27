import OMAReductions.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

noncomputable section

namespace OMA.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1

open scoped ContDiff Manifold Topology BigOperators
open TopologicalSpace ContinuousMap Set CategoryTheory AlgebraicTopology TopCat

open private S H I Cylinder middle CompactManifoldSpace CoreModel CoreModel.space Collar
  Collar.base Collar.neighborhood SupportedSmoothing SupportedSmoothing.mk from OMAReductions.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1

private abbrev Homology3 : TopCat.{0} ⥤ ModuleCat.{0} (ZMod 2) :=
  (singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 3).obj
    (ModuleCat.of (ZMod 2) (ZMod 2))

private def proj {M : Type} [TopologicalSpace M] (K : Set (Cylinder M)) : C(K, M) :=
  ⟨fun z => z.1.1, continuous_fst.comp continuous_subtype_val⟩

private structure Exterior (M N : Type) [TopologicalSpace M] [ChartedSpace (S 6) M]
    [TopologicalSpace N] [ChartedSpace (S 6) N] (h : M ≃ₜ N)
    (K : Set (Cylinder M)) where
  X : Type
  [top : TopologicalSpace X]
  [charts : ChartedSpace (H 7) X]
  smooth : IsManifold I ∞ X
  hausdorff : T2Space X
  secondCountable : SecondCountableTopology X
  toExterior : X ≃ₜ ↥(Kᶜ)
  left : Collar M X
  right : Collar N X
  leftBase : ∀ x, (toExterior (Collar.base left x)).1 = (x, 0)
  rightBase : ∀ y, (toExterior (Collar.base right y)).1 = (h.symm y, 1)
  interiorToMiddle : ∀ x ∈ I.interior X, (toExterior x).1 ∈ middle M
  endsDisjoint : (Collar.neighborhood left : Set X) ∩ Collar.neighborhood right = ∅
  boundaryCover : range (Collar.base left) ∪ range (Collar.base right) = I.boundary X

private structure Supports (M : Type) [TopologicalSpace M] {n : ℕ}
    (models : Fin n → CoreModel) (f : ∀ i, C((CoreModel.space (models i)), M)) where
  K : Set (Cylinder M)
  closed : IsClosed K
  neighborhoods : Fin n → Opens (Cylinder M)
  covered : K ⊆ ⋃ i, (neighborhoods i : Set (Cylinder M))
  disjoint : ∀ i j, i ≠ j → Disjoint (neighborhoods i : Set (Cylinder M)) (neighborhoods j)
  inMiddle : ∀ i, (neighborhoods i : Set (Cylinder M)) ⊆ middle M
  place : ∀ i, C((CoreModel.space (models i)), K)
  placeHomotopic : ∀ i, ((proj K).comp (place i)).Homotopic (f i)
  collapse : ∀ i, C(neighborhoods i, (CoreModel.space (models i)))
  factor : ∀ i, (proj (neighborhoods i : Set (Cylinder M))).Homotopic ((f i).comp (collapse i))

set_option maxHeartbeats 1200000 in
private theorem supported_class {M : Type} [TopologicalSpace M] {n : ℕ}
    {models : Fin n → CoreModel} {f : ∀ i, C((CoreModel.space (models i)), M)}
    (s : Supports M models f) (b : ∀ i, Homology3.obj (CoreModel.space (models i))) :
    ∃ c : Homology3.obj (TopCat.of s.K),
      Homology3.map (ofHom (proj s.K)) c = ∑ i, Homology3.map (ofHom (f i)) (b i) := by
  refine ⟨∑ i, Homology3.map (ofHom (s.place i)) (b i), ?_⟩
  change (Homology3.map (ofHom (proj s.K))).hom
    (∑ i, Homology3.map (ofHom (s.place i)) (b i)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨hh⟩ := s.placeHomotopic i
  have he : Homology3.map (ofHom ((proj s.K).comp (s.place i))) =
      Homology3.map (ofHom (f i)) :=
    (show TopCat.Homotopy (ofHom ((proj s.K).comp (s.place i))) (ofHom (f i)) from hh)
      |>.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of (ZMod 2) (ZMod 2)) 3
  rw [ofHom_comp, Functor.map_comp] at he
  change Homology3.map (ofHom (proj s.K))
    (Homology3.map (ofHom (s.place i)) (b i)) = _
  rw [← ModuleCat.comp_apply, he]

/-- The dual of the relative Kirby–Siebenmann obstruction is a mod-two homology
class of the base. If it comes from a closed interior support, the complement
has a smooth structure extending both prescribed boundary smooth structures. -/
def H1 : Prop :=
  ∀ (M N : Type) [TopologicalSpace M] [ChartedSpace (S 6) M]
    [TopologicalSpace N] [ChartedSpace (S 6) N] (h : M ≃ₜ N),
    IsManifold (𝓡 6) ∞ M → CompactManifoldSpace M →
    IsManifold (𝓡 6) ∞ N → CompactManifoldSpace N →
    ∃ a : Homology3.obj (TopCat.of M), ∀ K : Set (Cylinder M),
      IsClosed K → K ⊆ middle M →
      (∃ b : Homology3.obj (TopCat.of K), Homology3.map (ofHom (proj K)) b = a) →
      Nonempty (Exterior M N h K)

/-- Integral third homology is spherical by the simply connected Whitehead
exact sequence. The mod-two Bockstein lands in the two-torsion of integral
second homology. Hurewicz and extension across the degree-two attaching map
give the Moore representatives of this torsion. -/
def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (S 6) M],
    IsManifold (𝓡 6) ∞ M → CompactManifoldSpace M → SimplyConnectedSpace M →
    ∀ a : Homology3.obj (TopCat.of M),
      ∃ (n : ℕ) (models : Fin n → CoreModel) (f : ∀ i, C((CoreModel.space (models i)), M))
        (b : ∀ i, Homology3.obj (CoreModel.space (models i))),
        (∑ i, Homology3.map (ofHom (f i)) (b i)) = a

/-- Place a finite family of maps from the model spaces into the middle of the
cylinder, up to homotopy. One can use finite polyhedral models, PL general
position in dimension seven, and open regular neighborhoods. For a continuous
attaching map, transport the maps through a homotopy equivalence to a PL model. -/
def H3 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (S 6) M],
    IsManifold (𝓡 6) ∞ M → CompactManifoldSpace M →
    ∀ (n : ℕ) (models : Fin n → CoreModel) (f : ∀ i, C((CoreModel.space (models i)), M)),
      Nonempty (Supports M models f)

section MainProof

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → OMA.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro localize represent place M N tM cM tN cN h hM hcM hscM hN hcN _
  let _ := tM
  let _ := cM
  let _ := tN
  let _ := cN
  obtain ⟨a, ha⟩ := localize M N h hM hcM hN hcN
  obtain ⟨n, models, f, b, hb⟩ := represent M hM hcM hscM a
  obtain ⟨s⟩ := place M hM hcM n models f
  have hin : s.K ⊆ middle M := by
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp (s.covered hz)
    exact s.inMiddle i hi
  obtain ⟨c, hc⟩ := supported_class s b
  obtain ⟨e⟩ := ha s.K s.closed hin ⟨c, hc.trans hb⟩
  exact ⟨SupportedSmoothing.mk (X := e.X) (top := e.top) (charts := e.charts)
    n s.K s.closed s.neighborhoods s.covered s.disjoint s.inMiddle models s.collapse
    f s.factor e.smooth e.hausdorff e.secondCountable e.toExterior e.left e.right
    e.leftBase e.rightBase e.interiorToMiddle e.endsDisjoint e.boundaryCover⟩

end MainProof

end OMA.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
