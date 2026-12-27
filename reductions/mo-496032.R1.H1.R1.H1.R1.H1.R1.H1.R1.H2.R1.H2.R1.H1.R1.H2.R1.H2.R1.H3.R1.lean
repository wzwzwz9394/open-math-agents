import OMAReductions.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
open scoped Manifold ContDiff Topology
open OMA.S_mo_496032
open Set Filter CategoryTheory AlgebraicTopology

namespace OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1

private abbrev Coeff := ModuleCat.{0} (ZMod 2)

private noncomputable def coeff : Coeff := ModuleCat.of (ZMod 2) (ZMod 2)

private noncomputable def chains : TopCat.{0} ⥤ ChainComplex Coeff ℕ :=
  (singularChainComplexFunctor Coeff).obj coeff

private noncomputable def hom (n : ℕ) : TopCat.{0} ⥤ Coeff :=
  (singularHomologyFunctor Coeff n).obj coeff

/-- Relative singular homology from the quotient of singular chains. -/
private noncomputable def relHom (n : ℕ) {X : Type} [TopologicalSpace X] (A : Set X) : Coeff :=
  (Limits.cokernel (chains.map
    (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of A ⟶ TopCat.of X))).homology n

private def boundedSide (A : Set E3) : Set E3 :=
  {p | p ∉ A ∧ Bornology.IsBounded (connectedComponentIn Aᶜ p)}

theorem openSide {A : Set E3} (hA : IsClosed A) : IsOpen (boundedSide A) := by
  refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
  refine mem_of_superset (hA.isOpen_compl.connectedComponentIn.mem_nhds
    (mem_connectedComponentIn hp.1)) ?_
  intro q hq
  exact ⟨connectedComponentIn_subset Aᶜ p hq, by
    rw [← connectedComponentIn_eq hq]
    exact hp.2⟩

private def exterior (A : Set E3) : Set (OnePoint E3) :=
  (((↑) : E3 → OnePoint E3) '' boundedSide A)ᶜ

/-- A neighborhood that deformation retracts onto a set, fixing the set throughout. -/
private def HasNeighborhoodRetract {X : Type} [TopologicalSpace X] (A : Set X) : Prop :=
  ∃ V : Set X, IsOpen V ∧ A ⊆ V ∧
    ∃ R : C(unitInterval × V, V),
      (∀ x : V, R (0, x) = x) ∧
      (∀ x : V, ↑(R (1, x)) ∈ A) ∧
      ∀ (t : unitInterval) (x : V), ↑x ∈ A → R (t, x) = x

private noncomputable def collapse {X : Type} (A : Set X) (x : X) : OnePoint (Aᶜ : Set X) := by
  classical
  exact if hx : x ∈ A then OnePoint.infty else OnePoint.some ⟨x, hx⟩

private abbrev Collapsed {X : Type} (A : Set X) := Quotient (Setoid.ker (collapse A))

private theorem preimageAway {X : Type} {A : Set X} {W : Set (OnePoint (Aᶜ : Set X))}
    (h : OnePoint.infty ∉ W) :
    collapse A ⁻¹' W = (Subtype.val : (Aᶜ : Set X) → X) ''
      (((↑) : (Aᶜ : Set X) → OnePoint (Aᶜ : Set X)) ⁻¹' W) := by
  classical
  ext x
  constructor
  · intro hx
    by_cases ha : x ∈ A
    · exact (h (by simpa [collapse, ha] using hx)).elim
    · exact ⟨⟨x, ha⟩, by simpa [collapse, ha] using hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    simpa [collapse, show (y : X) ∉ A from y.property] using hy

private theorem collapseContinuous {X : Type} [TopologicalSpace X] [T2Space X]
    {A : Set X} (hA : IsClosed A) : Continuous (collapse A) := by
  refine continuous_def.2 fun W hW => ?_
  by_cases h : OnePoint.infty ∈ W
  · rw [← isClosed_compl_iff, ← preimage_compl, preimageAway (not_not_intro h)]
    exact (((OnePoint.isOpen_iff_of_mem h).mp hW).2.image continuous_subtype_val).isClosed
  · rw [preimageAway h]
    exact hA.isOpen_compl.isOpenEmbedding_subtypeVal.isOpenMap _ (hW.preimage OnePoint.continuous_coe)

private theorem compactification {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {A : Set X} (hA : IsClosed A) (hn : A.Nonempty) :
    Nonempty (Collapsed A ≃ₜ OnePoint (Aᶜ : Set X)) := by
  have surj : Function.Surjective (collapse A) := by
    classical
    intro p
    induction p using OnePoint.rec with
    | infty =>
      obtain ⟨x, hx⟩ := hn
      exact ⟨x, by simp [collapse, hx]⟩
    | coe x => exact ⟨x, by simp [collapse, show (x : X) ∉ A from x.property]⟩
  let e := Setoid.quotientKerEquivOfSurjective (collapse A) surj
  have hc : Continuous e := isQuotientMap_quotient_mk'.continuous_iff.mpr (collapseContinuous hA)
  let : LocallyCompactSpace (Aᶜ : Set X) := hA.isOpen_compl.locallyCompactSpace
  exact ⟨e.toHomeomorphOfContinuousClosed hc hc.isClosedMap⟩

private theorem homCollapsed {A : Set E3} (hOpen : IsOpen (boundedSide A)) :
    Nonempty ((hom 3).obj (TopCat.of (Collapsed (exterior A))) ≅
      (hom 3).obj (TopCat.of (OnePoint (boundedSide A)))) := by
  let U := boundedSide A
  let e : E3 → OnePoint E3 := (↑)
  have hClosed : IsClosed (exterior A) :=
    (OnePoint.isOpenMap_coe _ hOpen).isClosed_compl
  have hn : (exterior A).Nonempty := ⟨OnePoint.infty, OnePoint.infty_notMem_image_coe⟩
  obtain ⟨hc⟩ := compactification hClosed hn
  have hEq : (exterior A)ᶜ = e '' U := compl_compl _
  let hU := OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage U
  let h := hc.trans ((Homeomorph.setCongr hEq).trans hU.symm).onePointCongr
  exact ⟨(hom 3).mapIso (TopCat.isoOfHomeo h)⟩

/-- Extend the positive conormal deformation by GKS, arXiv:1005.1517,
Proposition A.5. Theorem 3.7 and Corollary 1.7 transport the inward closed-side
sheaf and preserve global cohomology. The immersed front preserves the microlocal
degree, so the outward endpoint gives compactly supported cohomology shifted
by one. Use the relative pair in the ambient compactification and dualize
over ZMod 2 to state the comparison in singular homology. -/
def H1 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace E2 S] [IsManifold (𝓘(ℝ, E2)) ∞ S]
    (F ν : ℝ → S → E3),
    ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, E2))) (𝓘(ℝ, E3)) ∞ (fun p : ℝ × S => F p.1 p.2) →
    ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, E2))) (𝓘(ℝ, E3)) ∞ (fun p : ℝ × S => ν p.1 p.2) →
    (∀ t ≤ 0, F t = F 0 ∧ ν t = ν 0) → (∀ t ≥ 1, F t = F 1 ∧ ν t = ν 1) →
    (∀ t, IsImmersion (F t)) →
    (∀ t, ∀ x, ‖ν t x‖ = 1 ∧ ∀ v : TangentSpace (𝓘(ℝ, E2)) x,
      inner ℝ (ν t x) (mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) (F t) x v) = 0) →
    Topology.IsClosedEmbedding (fun p : ℝ × S => (p.1, F p.1 p.2, ν p.1 p.2)) →
    Function.Injective (F 0) → Function.Injective (F 1) →
    (∃ a : S, ∀ x, inner ℝ (ν 0 a) (F 0 a) ≤ inner ℝ (ν 0 a) (F 0 x)) →
    (∃ b : S, ∀ x, inner ℝ (ν 1 b) (F 1 x) ≤ inner ℝ (ν 1 b) (F 1 b)) →
    IsCompact (closure (boundedSide (range (F 0)))) →
    IsOpen (boundedSide (range (F 1))) →
    Nonempty ((hom 2).obj (TopCat.of (closure (boundedSide (range (F 0))))) ≅
      relHom 3 (exterior (range (F 1))))

/-- An exterior with a smooth embedded boundary has a neighborhood that retracts onto it.
A collar of the boundary supplies the deformation by moving its inner half to the boundary. -/
def H2 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace E2 S] [IsManifold (𝓘(ℝ, E2)) ∞ S]
    (f ν : S → E3), IsImmersion f → Function.Injective f →
    ContMDiff (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) ∞ ν →
    (∀ x, ‖ν x‖ = 1 ∧ ∀ v : TangentSpace (𝓘(ℝ, E2)) x,
      inner ℝ (ν x) (mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) f x v) = 0) →
    IsCompact (closure (boundedSide (range f))) → HasNeighborhoodRetract (exterior (range f))

/-- The quotient theorem for a good pair in degree three, as in
Hatcher, Algebraic Topology, Proposition 2.22. -/
def H3 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (A : Set X),
    IsClosed A → A.Nonempty → HasNeighborhoodRetract A →
      Nonempty (relHom 3 A ≅ (hom 3).obj (TopCat.of (Collapsed A)))

/-- Bounded complementary components stay inside a sufficiently large closed ball. -/
def H4 : Prop :=
  ∀ A : Set E3, Bornology.IsBounded A → IsCompact (closure (boundedSide A))

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro continuation collar quotient geometry S _ _ _ _ _ _ _ F ν sF sν left right imm unit
    lift inj₀ inj₁ inward outward f g hf hg
  subst f
  subst g
  have range₀ := isCompact_range (imm 0).1.continuous
  have range₁ := isCompact_range (imm 1).1.continuous
  have compact₀ := geometry (range (F 0)) range₀.isBounded
  have compact₁ := geometry (range (F 1)) range₁.isBounded
  have open₁ := openSide range₁.isClosed
  obtain ⟨i⟩ := continuation S F ν sF sν left right imm unit lift inj₀ inj₁ inward outward
    compact₀ open₁
  have hc : IsClosed (exterior (range (F 1))) :=
    (OnePoint.isOpenMap_coe _ open₁).isClosed_compl
  have hn : (exterior (range (F 1))).Nonempty :=
    ⟨OnePoint.infty, OnePoint.infty_notMem_image_coe⟩
  have nslice : ContMDiff (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) ∞ (ν 1) :=
    sν.comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨j⟩ := quotient (OnePoint E3) _ hc hn
    (collar S (F 1) (ν 1) (imm 1) inj₁ nslice (unit 1) compact₁)
  obtain ⟨k⟩ := homCollapsed open₁
  exact ⟨i.trans (j.trans k)⟩

end OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
