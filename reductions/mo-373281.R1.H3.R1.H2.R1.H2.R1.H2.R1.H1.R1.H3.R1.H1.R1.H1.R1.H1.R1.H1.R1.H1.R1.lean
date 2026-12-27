import OMAReductions.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

noncomputable section

namespace OMA.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open scoped ContDiff Manifold Topology
open Set CategoryTheory CategoryTheory.Limits AlgebraicTopology TopCat

open private S H I Cylinder middle CompactManifoldSpace Collar Collar.base
  Collar.neighborhood from OMAReductions.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
open private Homology3 proj Exterior Exterior.mk from OMAReductions.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1

private abbrev F := ZMod 2

private abbrev Chains : TopCat.{0} ⥤ ChainComplex (ModuleCat.{0} F) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{0} F)).obj (ModuleCat.of F F)

private def inclus {X : Type} [TopologicalSpace X] (A : Set X) : TopCat.of A ⟶ TopCat.of X :=
  ofHom ⟨Subtype.val, continuous_subtype_val⟩

private def relativeChains {X : Type} [TopologicalSpace X] (A : Set X) :=
  cokernel (Chains.map (inclus A))

private abbrev relativeHomology {X : Type} [TopologicalSpace X] (A : Set X) (n : ℕ) :=
  (relativeChains A).homology n

private def relativeMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : MapsTo f A B) :
    relativeChains A ⟶ relativeChains B :=
  cokernel.map (Chains.map (inclus A)) (Chains.map (inclus B))
    (Chains.map (ofHom ⟨fun a : A => ⟨f a, hf a.property⟩,
      (f.continuous.comp continuous_subtype_val).subtype_mk _⟩))
    (Chains.map (ofHom f)) (by simp only [inclus, ← Functor.map_comp]; rfl)

private def ends (M : Type) : Set (M × unitInterval) :=
  {z | z.2 = 0 ∨ z.2 = 1}

private def endsIn {M : Type} (K : Set (M × unitInterval)) : Set ↥(Kᶜ) :=
  Subtype.val ⁻¹' ends M

private abbrev EndRelativeHomology {M : Type} [TopologicalSpace M] (K : Set (M × unitInterval)) :=
  relativeHomology (endsIn K) 4

private def fromExterior {M : Type} [TopologicalSpace M] (K : Set (M × unitInterval)) :
    EndRelativeHomology K ⟶ relativeHomology (ends M) 4 :=
  HomologicalComplex.homologyMap
    (relativeMap (A := endsIn K) (B := ends M)
      ⟨Subtype.val, continuous_subtype_val⟩ (fun _ hz => hz)) 4

private abbrev HomologyPairing (M : Type) [TopologicalSpace M] : Type :=
  Homology3.obj (TopCat.of M) ≃ₗ[F] Module.Dual F (relativeHomology (ends M) 4)

private def toRelative {X : Type} [TopologicalSpace X] (K : Set X) :
    Homology3.obj (TopCat.of X) ⟶ relativeHomology K 3 :=
  HomologicalComplex.homologyMap (cokernel.π (Chains.map (inclus K))) 3

private theorem support_killed {X : Type} [TopologicalSpace X] (K : Set X) :
    Homology3.map (inclus K) ≫ toRelative K = 0 := by
  change HomologicalComplex.homologyMap (Chains.map (inclus K)) 3 ≫
    HomologicalComplex.homologyMap (cokernel.π (Chains.map (inclus K))) 3 = 0
  rw [← HomologicalComplex.homologyMap_comp, cokernel.condition,
    HomologicalComplex.homologyMap_zero]

private abbrev projection3 (M : Type) [TopologicalSpace M] :
    Homology3.obj (TopCat.of (Cylinder M)) ⟶ Homology3.obj (TopCat.of M) :=
  Homology3.map (ofHom ContinuousMap.fst)

private theorem project_support {M : Type} [TopologicalSpace M] (K : Set (Cylinder M)) :
    Homology3.map (inclus K) ≫ projection3 M = Homology3.map (ofHom (proj K)) := by
  rw [← Functor.map_comp]; rfl

private theorem exists_closed_middle_strip {M : Type} [TopologicalSpace M] [CompactSpace M]
    (K : Set (M × unitInterval)) (hK : IsClosed K)
    (hMiddle : ∀ z ∈ K, 0 < (z.2 : ℝ) ∧ (z.2 : ℝ) < 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 / 2 ∧ ∀ z ∈ K, r ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ 1 - r := by
  let D : Set unitInterval := Prod.snd '' K
  have hOpen : IsOpen Dᶜ := (hK.isCompact.image continuous_snd).isClosed.isOpen_compl
  have h0 : (0 : unitInterval) ∈ Dᶜ := by
    rintro ⟨z, hz, he⟩
    have hp := (hMiddle z hz).1
    rw [he] at hp
    exact (lt_irrefl 0) hp
  have h1 : (1 : unitInterval) ∈ Dᶜ := by
    rintro ⟨z, hz, he⟩
    have hp := (hMiddle z hz).2
    rw [he] at hp
    exact (lt_irrefl 1) hp
  obtain ⟨r0, hr0, hleft⟩ := Metric.isOpen_iff.mp hOpen 0 h0
  obtain ⟨r1, hr1, hright⟩ := Metric.isOpen_iff.mp hOpen 1 h1
  let r := min (1 / 4 : ℝ) (min r0 r1)
  have hr : 0 < r := lt_min (by norm_num) (lt_min hr0 hr1)
  have hr4 : r ≤ 1 / 4 := min_le_left _ _
  have hr0' : r ≤ r0 := (min_le_right _ _).trans (min_le_left _ _)
  have hr1' : r ≤ r1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r, hr, by linarith, fun z hz => ⟨?_, ?_⟩⟩
  · by_contra! ht
    have hball : z.2 ∈ Metric.ball (0 : unitInterval) r0 := by
      change dist (z.2 : ℝ) 0 < r0
      rw [Real.dist_eq, sub_zero, abs_of_nonneg z.2.2.1]
      exact ht.trans_le hr0'
    exact hleft hball ⟨z, hz, rfl⟩
  · by_contra! ht
    have hball : z.2 ∈ Metric.ball (1 : unitInterval) r1 := by
      change dist (z.2 : ℝ) 1 < r1
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr z.2.2.2)]
      linarith
    exact hright hball ⟨z, hz, rfl⟩

private def PrescribedSmoothing {M N : Type} [TopologicalSpace M] [ChartedSpace (S 6) M]
    [TopologicalSpace N] [ChartedSpace (S 6) N] (h : M ≃ₜ N)
    (K : Set (Cylinder M)) (r : ℝ) : Prop :=
  ∃ charts : ChartedSpace (H 7) ↥(Kᶜ),
    letI := charts
    IsManifold I ∞ ↥(Kᶜ) ∧
    ∃ (left : Collar M ↥(Kᶜ)) (right : Collar N ↥(Kᶜ)),
      (∀ x, (Collar.base left x).1 = (x, 0)) ∧
      (∀ y, (Collar.base right y).1 = (h.symm y, 1)) ∧
      (∀ z ∈ (Collar.neighborhood left : Set ↥(Kᶜ)), (z.1.2 : ℝ) < r) ∧
      (∀ z ∈ (Collar.neighborhood right : Set ↥(Kᶜ)), 1 - r < (z.1.2 : ℝ)) ∧
      (range (Collar.base left) ∪ range (Collar.base right) = I.boundary ↥(Kᶜ))

private theorem toExterior {M N : Type} [TopologicalSpace M] [ChartedSpace (S 6) M]
    [TopologicalSpace N] [ChartedSpace (S 6) N] (h : M ≃ₜ N)
    (K : Set (Cylinder M)) (hcM : CompactManifoldSpace M)
    {r : ℝ} (hr : r < 1 / 2) (hs : PrescribedSmoothing h K r) : Nonempty (Exterior M N h K) := by
  have := hcM.2.1
  have := hcM.2.2
  unfold PrescribedSmoothing at hs
  obtain ⟨charts, hs⟩ := hs
  let _ := charts
  obtain ⟨smooth, left, right, hLeft, hRight, hLeftStrip, hRightStrip, hBoundary⟩ := hs
  have hDisjoint : (Collar.neighborhood left : Set ↥(Kᶜ)) ∩ Collar.neighborhood right = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    linarith [hLeftStrip z hz.1, hRightStrip z hz.2]
  refine ⟨Exterior.mk (X := ↥(Kᶜ)) (top := inferInstance) (charts := charts)
    smooth inferInstance inferInstance (Homeomorph.refl _) left right
    hLeft hRight ?_ hDisjoint hBoundary⟩
  intro z hz
  change 0 < (z.1.2 : ℝ) ∧ (z.1.2 : ℝ) < 1
  have hn : z ∉ I.boundary ↥(Kᶜ) := by
    change z ∈ I.interior ↥(Kᶜ) at hz
    rw [← I.compl_boundary] at hz
    exact hz
  refine ⟨lt_of_le_of_ne z.1.2.2.1 ?_, lt_of_le_of_ne z.1.2.2.2 ?_⟩
  · intro hzero
    have ht : z.1.2 = 0 := Subtype.ext hzero.symm
    have he : Collar.base left z.1.1 = z := Subtype.ext <|
      (hLeft z.1.1).trans (Prod.ext rfl ht.symm)
    apply hn
    rw [← hBoundary]
    exact Or.inl ⟨z.1.1, he⟩
  · intro hone
    have ht : z.1.2 = 1 := Subtype.ext hone
    have he : Collar.base right (h z.1.1) = z := Subtype.ext <|
      (hRight (h z.1.1)).trans (Prod.ext (h.symm_apply_apply _) ht.symm)
    apply hn
    rw [← hBoundary]
    exact Or.inr ⟨h z.1.1, he⟩

/-- Poincaré–Lefschetz duality over the field with two elements pairs third
homology of the base with fourth homology of the cylinder relative to its ends.
A class carried by a closed interior support has zero intersection number
with every relative class from its complement. A relative singular cycle
uses finitely many simplices. A regular level separates their images and the
cylinder ends from the closed support. Excision and duality for the resulting
compact manifold with split boundary identify restriction of cohomology with
the homology map that kills classes carried by the support. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (S 6) M],
    IsManifold (𝓡 6) ∞ M → CompactManifoldSpace M →
    ∃ D : HomologyPairing M, ∀ (K : Set (Cylinder M)),
      IsClosed K → K ⊆ middle M →
      ∀ d : Homology3.obj (TopCat.of (Cylinder M)), toRelative K d = 0 →
      ∀ x : EndRelativeHomology K, D (projection3 M d) (fromExterior K x) = 0

/-- The relative Kirby–Siebenmann class for the two prescribed end smoothings,
expressed as a functional on fourth relative homology. Its pullback to the
complement of a closed interior set is the relative obstruction there.
In dimension seven, a zero obstruction permits a smoothing with the
prescribed collars. -/
def H2 : Prop :=
  ∀ (M N : Type) [TopologicalSpace M] [ChartedSpace (S 6) M]
    [TopologicalSpace N] [ChartedSpace (S 6) N] (h : M ≃ₜ N),
    IsManifold (𝓡 6) ∞ M → CompactManifoldSpace M →
    IsManifold (𝓡 6) ∞ N → CompactManifoldSpace N →
    ∃ c : Module.Dual F (relativeHomology (ends M) 4),
      ∀ (K : Set (Cylinder M)) (r : ℝ), IsClosed K → 0 < r → r < 1 / 2 →
        (∀ z ∈ K, r ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ 1 - r) →
        c.comp (fromExterior K).hom = 0 → PrescribedSmoothing h K r

theorem main : H1 → H2 → OMA.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro duality smooth M N tM cM tN cN h hM hcM hN hcN
  let _ := tM
  let _ := cM
  let _ := tN
  let _ := cN
  obtain ⟨D, hD⟩ := duality M hM hcM
  obtain ⟨c, hc⟩ := smooth M N h hM hcM hN hcN
  refine ⟨D.symm c, fun K hClosed hMiddle ha => ?_⟩
  obtain ⟨b, hb⟩ := ha
  have := hcM.1
  obtain ⟨r, hr, hrHalf, hStrip⟩ := exists_closed_middle_strip K hClosed hMiddle
  refine toExterior h K hcM hrHalf (hc K r hClosed hr hrHalf hStrip ?_)
  let d := Homology3.map (inclus K) b
  have hRelative : toRelative K d = 0 := by
    change ((Homology3.map (inclus K) ≫ toRelative K) b) = 0
    rw [support_killed]; rfl
  have hProject : projection3 M d = D.symm c := by
    change ((Homology3.map (inclus K) ≫ projection3 M) b) = D.symm c
    rwa [project_support]
  apply LinearMap.ext
  intro x
  change c (fromExterior K x) = 0
  simpa only [hProject, LinearEquiv.apply_symm_apply] using
    hD K hClosed hMiddle d hRelative x

end OMA.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
