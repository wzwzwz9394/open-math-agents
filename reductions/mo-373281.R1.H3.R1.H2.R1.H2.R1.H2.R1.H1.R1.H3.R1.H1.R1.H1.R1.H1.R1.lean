import OMAReductions.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
A relative smoothing on the complement of finitely many supports gives an open
exterior. Compact trimming in that exterior produces the correction collars.
The embedding of the trimmed interior into the cylinder supplies the spin step.
-/

noncomputable section

namespace OMA.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1

open scoped ContDiff Manifold Topology
open TopologicalSpace ContinuousMap Function Set Metric CategoryTheory AlgebraicTopology TopCat
open CategoryTheory.Limits Filter

open private Label Label.sphere Label.moore Family.mk Ends.mk Piece.mk from
  OMAReductions.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1

private abbrev S (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev E := S 7
private abbrev R := S 8
private abbrev H := EuclideanHalfSpace
private abbrev J := (𝓡 6).prod (𝓡∂ 1)
private abbrev I := 𝓡∂ 7
private abbrev S2 := sphere (0 : S 3) 1
private abbrev S3 := sphere (0 : S 4) 1
private abbrev D3 := closedBall (0 : S 3) 1

private def CompactManifoldSpace (P : Type) [TopologicalSpace P] : Prop :=
  CompactSpace P ∧ T2Space P ∧ SecondCountableTopology P

private def μ (v : E) (x : R) : R :=
  WithLp.toLp 2 (Fin.cons (-∑ k, v k * x k.succ) fun k =>
    let s := Pi.single k (1 : ℝ)
    let y j := x j.succ
    let d i j l := v i * (y j * s l - y l * s j) -
      v j * (y i * s l - y l * s i) + v l * (y i * s j - y j * s i)
    v k * x 0 + (d 0 1 6 + d 2 3 6 + d 4 5 6 + d 0 2 4 -
      d 0 3 5 - d 1 2 5 - d 1 3 4))

private def SpinData (W : Type) [TopologicalSpace W] [ChartedSpace (H 7) W] : Prop :=
  let c := extChartAt I
  let t p q u := c q ((c p).symm u)
  ∃ (U : W → Set E) (F : W → E → E →L[ℝ] E) (G : W → W → E → R →L[ℝ] R),
    let V p q := {z | z ∈ U p ∧ (c p).symm z ∈ (c q).source ∧ t p q z ∈ U q}
    (∀ p, IsOpen (I ⁻¹' U p) ∧ c p p ∈ U p ∧ U p ⊆ (c p).target ∧
      ContDiffOn ℝ ∞ (F p) (U p) ∧ ∀ z ∈ U p, Bijective (F p z)) ∧
    ∀ p q, ContDiffOn ℝ ∞ (G p q) (V p q) ∧ ∀ z ∈ V p q,
      let g := G p q z
      (∀ x, ‖g x‖ = ‖x‖) ∧
      (∀ w x, g (μ (F p z w) x) =
        μ (F q (t p q z) (fderivWithin ℝ (t p q) (range I) z w)) (g x)) ∧
      ∀ r, z ∈ V p r → ∀ x, G q r (t p q z) (g x) = G p r z x

private def SpinCollared (P : Type) [TopologicalSpace P] [ChartedSpace (S 6) P] : Prop :=
  ∃ (Q : Type) (_ : TopologicalSpace Q) (_ : ChartedSpace (H 7) Q)
    (_ : (P × H 1) ≃ₘ⟮J, I⟯ Q), IsManifold I ∞ Q ∧ SpinData Q

private abbrev Homology2 : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)

private def inclusion : TopCat.of S2 ⟶ TopCat.of D3 :=
  ofHom ⟨fun z => ⟨z.1, sphere_subset_closedBall z.2⟩, by fun_prop⟩

private def DegreeTwo (δ : C(S2, S2)) : Prop :=
  Homology2.map (ofHom δ) = (2 : ℕ) • 𝟙 (Homology2.obj (TopCat.of S2))

private inductive CoreModel
  | sphere
  | moore (δ : C(S2, S2)) (degree : DegreeTwo δ)

private abbrev CoreModel.space : CoreModel → TopCat
  | .sphere => TopCat.of S3
  | .moore δ _ => pushout (ofHom δ) inclusion

private abbrev Cylinder (M : Type) := M × unitInterval

private def middle (M : Type) : Set (Cylinder M) := {z | (0 : ℝ) < z.2.1 ∧ z.2.1 < 1}

private def atZero {B W : Type} [TopologicalSpace B] [TopologicalSpace W]
    {U : Opens W} (c : (B × H 1) ≃ₜ U) : C(B, W) :=
  ⟨fun x => (c (x, 0)).1, by fun_prop⟩

private structure Collar (B W : Type) [TopologicalSpace B] [ChartedSpace (S 6) B]
    [TopologicalSpace W] [ChartedSpace (H 7) W] where
  neighborhood : Opens W
  charts : (B × H 1) ≃ₘ⟮J, I⟯ neighborhood

private def Collar.base {B W : Type} [TopologicalSpace B] [ChartedSpace (S 6) B]
    [TopologicalSpace W] [ChartedSpace (H 7) W] (c : Collar B W) : C(B, W) :=
  atZero c.charts.toHomeomorph

private structure SupportedSmoothing (M N : Type) [TopologicalSpace M] [ChartedSpace (S 6) M]
    [TopologicalSpace N] [ChartedSpace (S 6) N] (h : M ≃ₜ N) where
  n : ℕ
  supports : Set (Cylinder M)
  supportsClosed : IsClosed supports
  neighborhoods : Fin n → Opens (Cylinder M)
  supportsCovered : supports ⊆ ⋃ i, (neighborhoods i : Set (Cylinder M))
  disjoint : ∀ i j, i ≠ j → Disjoint (neighborhoods i : Set (Cylinder M)) (neighborhoods j)
  inMiddle : ∀ i, (neighborhoods i : Set (Cylinder M)) ⊆ middle M
  models : Fin n → CoreModel
  collapse : ∀ i, C(neighborhoods i, (models i).space)
  toBase : ∀ i, C((models i).space, M)
  factor : ∀ i, (⟨fun z => z.1.1, continuous_fst.comp continuous_subtype_val⟩ :
    C(neighborhoods i, M)).Homotopic ((toBase i).comp (collapse i))
  X : Type
  [top : TopologicalSpace X]
  [charts : ChartedSpace (H 7) X]
  smooth : IsManifold I ∞ X
  hausdorff : T2Space X
  secondCountable : SecondCountableTopology X
  toExterior : X ≃ₜ ↥(supportsᶜ)
  left : Collar M X
  right : Collar N X
  leftBase : ∀ x, (toExterior (left.base x)).1 = (x, 0)
  rightBase : ∀ y, (toExterior (right.base y)).1 = (h.symm y, 1)
  interiorToMiddle : ∀ x ∈ I.interior X, (toExterior x).1 ∈ middle M
  endsDisjoint : (left.neighborhood : Set X) ∩ right.neighborhood = ∅
  boundaryCover : range left.base ∪ range right.base = I.boundary X

private instance {M N : Type} [TopologicalSpace M] [ChartedSpace (S 6) M]
    [TopologicalSpace N] [ChartedSpace (S 6) N] {h : M ≃ₜ N}
    (s : SupportedSmoothing M N h) : TopologicalSpace s.X := s.top

private instance {M N : Type} [TopologicalSpace M] [ChartedSpace (S 6) M]
    [TopologicalSpace N] [ChartedSpace (S 6) N] {h : M ≃ₜ N}
    (s : SupportedSmoothing M N h) : ChartedSpace (H 7) s.X := s.charts

private structure Trimmed (M N X : Type) [TopologicalSpace M] [ChartedSpace (S 6) M]
    [TopologicalSpace N] [ChartedSpace (S 6) N] [TopologicalSpace X]
    [ChartedSpace (H 7) X] (left : Collar M X) (right : Collar N X)
    {n : ℕ} (region : Fin n → Opens X) where
  W : Type
  [top : TopologicalSpace W]
  [charts : ChartedSpace (H 7) W]
  smooth : IsManifold I ∞ W
  compact : CompactManifoldSpace W
  embed : C(W, X)
  embedding : Topology.IsEmbedding embed
  interiorOpen : IsOpen (embed '' I.interior W)
  interiorInto : MapsTo embed (I.interior W) (I.interior X)
  newLeft : Collar M W
  newRight : Collar N W
  leftBase : ∀ x, embed (newLeft.base x) = left.base x
  rightBase : ∀ y, embed (newRight.base y) = right.base y
  B : Fin n → Type
  [bTop : ∀ i, TopologicalSpace (B i)]
  [bCharts : ∀ i, ChartedSpace (S 6) (B i)]
  cuts : ∀ i, Collar (B i) W
  cutSmooth : ∀ i, IsManifold (𝓡 6) ∞ (B i)
  cutCompact : ∀ i, CompactManifoldSpace (B i)
  cutInto : ∀ i x, embed ((cuts i).base x) ∈ (region i : Set X)
  disjointEnds : (newLeft.neighborhood : Set W) ∩ newRight.neighborhood = ∅
  cutsAvoidEnds : ∀ i, ((newLeft.neighborhood : Set W) ∪ newRight.neighborhood) ∩
    (cuts i).neighborhood = ∅
  disjointCuts : ∀ i j, i ≠ j → ((cuts i).neighborhood : Set W) ∩
    (cuts j).neighborhood = ∅
  boundaryCover : range newLeft.base ∪ range newRight.base ∪
    (⋃ i, range (cuts i).base) = I.boundary W

section TrimmedInstances

variable {M N X : Type} [TopologicalSpace M] [ChartedSpace (S 6) M]
  [TopologicalSpace N] [ChartedSpace (S 6) N] [TopologicalSpace X] [ChartedSpace (H 7) X]
  {left : Collar M X} {right : Collar N X} {n : ℕ} {region : Fin n → Opens X}

private instance (t : Trimmed M N X left right region) : TopologicalSpace t.W := t.top
private instance (t : Trimmed M N X left right region) : ChartedSpace (H 7) t.W := t.charts
private instance (t : Trimmed M N X left right region) (i : Fin n) : TopologicalSpace (t.B i) :=
  t.bTop i
private instance (t : Trimmed M N X left right region) (i : Fin n) : ChartedSpace (S 6) (t.B i) :=
  t.bCharts i

end TrimmedInstances


private def trimWithoutCuts (M N X : Type) [TopologicalSpace M] [ChartedSpace (S 6) M]
    [TopologicalSpace N] [ChartedSpace (S 6) N] [TopologicalSpace X]
    [ChartedSpace (H 7) X] (left : Collar M X) (right : Collar N X)
    (n : ℕ) [IsEmpty (Fin n)] (region : Fin n → Opens X)
    (smooth : IsManifold I ∞ X) (compact : CompactManifoldSpace X)
    (disjoint : (left.neighborhood : Set X) ∩ right.neighborhood = ∅)
    (cover : range left.base ∪ range right.base = I.boundary X) :
    Trimmed M N X left right region where
  W := X
  smooth := smooth
  compact := compact
  embed := .id X
  embedding := Topology.IsEmbedding.id
  interiorOpen := by
    let _ := smooth
    simpa using I.isOpen_interior (M := X) (n := ∞) (by decide)
  interiorInto := fun _ hx => hx
  newLeft := left
  newRight := right
  leftBase := fun _ => rfl
  rightBase := fun _ => rfl
  B := fun i => isEmptyElim i
  bTop := fun i => isEmptyElim i
  bCharts := fun i => isEmptyElim i
  cuts := fun i => isEmptyElim i
  cutSmooth := fun i => isEmptyElim i
  cutCompact := fun i => isEmptyElim i
  cutInto := fun i => isEmptyElim i
  disjointEnds := disjoint
  cutsAvoidEnds := fun i => isEmptyElim i
  disjointCuts := fun i => isEmptyElim i
  boundaryCover := by simpa using cover

/-- Find disjoint neighborhoods of supports of the relative smoothing obstruction.
On the open complement of the supports, smooth the cylinder relative to both ends.
Each support neighborhood has a projection factoring up to homotopy through its model.
The models account for integral cycles and for the Bockstein of a mod-two cycle. -/
def H1 : Prop :=
  ∀ (M N : Type) [TopologicalSpace M] [ChartedSpace (S 6) M]
    [TopologicalSpace N] [ChartedSpace (S 6) N] (h : M ≃ₜ N),
    IsManifold (𝓡 6) ∞ M → CompactManifoldSpace M → SimplyConnectedSpace M →
    IsManifold (𝓡 6) ∞ N → CompactManifoldSpace N → SimplyConnectedSpace N →
    Nonempty (SupportedSmoothing M N h)

/-- Trim a smooth exterior with compact boundary ends inside the given pairwise
disjoint open regions. A regular level of a compactly supported smooth cutoff gives
the new boundaries. The cutoff is one near the compact complement of the regions. -/
def H2 : Prop :=
  ∀ (M N X : Type) [TopologicalSpace M] [ChartedSpace (S 6) M]
    [TopologicalSpace N] [ChartedSpace (S 6) N] [TopologicalSpace X]
    [ChartedSpace (H 7) X] (left : Collar M X) (right : Collar N X)
    (n : ℕ) (region : Fin n → Opens X),
    IsManifold I ∞ X → T2Space X → SecondCountableTopology X →
    (range left.base ∪ range right.base = I.boundary X) →
    Disjoint (range left.base) (range right.base) →
    (∀ i, (region i : Set X) ⊆ I.interior X) →
    (∀ i j, i ≠ j → Disjoint (region i : Set X) (region j)) →
    0 < n → ∀ f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯,
    HasCompactSupport (f : X → ℝ) →
    (∀ᶠ x in 𝓝ˢ (⋃ i, (region i : Set X))ᶜ, f x = 1) →
    (∀ x, f x ∈ Icc 0 1) →
    ∃ (r : ℝ) (_ : r ∈ Ioo 0 1) (t : Trimmed M N X left right region),
      range t.embed = {x | r ≤ f x}

/-- Spin data on a collar gives spin data on a compact smooth submanifold
whose interior is topologically embedded as an open subset of the cylinder interior.
The first two Stiefel–Whitney classes restrict to the open interior. A boundary
collar transfers their vanishing to the entire trimmed manifold. -/
def H3 : Prop :=
  ∀ (M W : Type) [TopologicalSpace M] [ChartedSpace (S 6) M]
    [TopologicalSpace W] [ChartedSpace (H 7) W] (e : C(W, Cylinder M)),
    IsManifold (𝓡 6) ∞ M → CompactManifoldSpace M → SpinCollared M →
    IsManifold I ∞ W → CompactManifoldSpace W →
    Topology.IsEmbedding e → IsOpen (e '' I.interior W) →
    MapsTo e (I.interior W) (middle M) → SpinData W

theorem main : H1 → H2 → H3 →
    OMA.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 M N tM cM tN cN h hM hN
  let _ := tM
  let _ := cM
  let _ := tN
  let _ := cN
  have hM' : IsManifold (𝓡 6) ∞ M ∧ CompactManifoldSpace M ∧
      SimplyConnectedSpace M ∧ SpinCollared M := hM
  have hN' : IsManifold (𝓡 6) ∞ N ∧ CompactManifoldSpace N ∧
      SimplyConnectedSpace N ∧ SpinCollared N := hN
  let _ := hM'.2.1.1
  obtain ⟨s⟩ := h1 M N h hM'.1 hM'.2.1 hM'.2.2.1 hN'.1 hN'.2.1 hN'.2.2.1
  let g : C(s.X, Cylinder M) := ⟨fun x => (s.toExterior x).1,
    continuous_subtype_val.comp s.toExterior.continuous⟩
  have hg : Topology.IsOpenEmbedding g :=
    (s.supportsClosed.isOpen_compl.isOpenEmbedding_subtypeVal).comp
      s.toExterior.isOpenEmbedding
  let region (i : Fin s.n) : Opens s.X :=
    ⟨g ⁻¹' (s.neighborhoods i : Set (Cylinder M)),
      (s.neighborhoods i).2.preimage g.continuous⟩
  have hdisj : Disjoint (range s.left.base) (range s.right.base) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    have he : (h.symm y, (1 : unitInterval)) = (x, (0 : unitInterval)) :=
      (s.rightBase y).symm.trans ((congrArg g hy).trans (s.leftBase x))
    have he' := congrArg (fun z : Cylinder M => z.2.1) he
    norm_num at he'
  have hregion (i : Fin s.n) : (region i : Set s.X) ⊆ I.interior s.X := by
    intro x hx
    rw [← I.compl_boundary]
    intro hb
    have hx' := s.inMiddle i hx
    change g x ∈ middle M at hx'
    rw [← s.boundaryCover] at hb
    rcases hb with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · change (s.toExterior (s.left.base a)).1 ∈ middle M at hx'
      rw [s.leftBase] at hx'
      exact (lt_irrefl (0 : ℝ)) hx'.1
    · change (s.toExterior (s.right.base b)).1 ∈ middle M at hx'
      rw [s.rightBase] at hx'
      exact (lt_irrefl (1 : ℝ)) hx'.2
  have hregionDisjoint (i j : Fin s.n) (hij : i ≠ j) :
      Disjoint (region i : Set s.X) (region j) :=
    Disjoint.preimage g (s.disjoint i j hij)
  have hcompact : IsCompact (⋃ i, (region i : Set s.X))ᶜ := by
    let D := (⋃ i, (s.neighborhoods i : Set (Cylinder M)))ᶜ
    have hD : IsCompact D :=
      (isOpen_iUnion fun i => (s.neighborhoods i).2).isClosed_compl.isCompact
    have hDg : D ⊆ range g := by
      intro z hz
      have hn : z ∈ s.supportsᶜ := fun hs => hz (s.supportsCovered hs)
      exact ⟨s.toExterior.symm ⟨z, hn⟩, congrArg Subtype.val
        (s.toExterior.apply_symm_apply ⟨z, hn⟩)⟩
    rw [show (⋃ i, (region i : Set s.X))ᶜ = g ⁻¹' D by
      simp only [D, region, preimage_compl, preimage_iUnion, Opens.coe_mk]]
    exact hg.isEmbedding.isInducing.isCompact_preimage' hD hDg
  have htrim : Nonempty (Trimmed M N s.X s.left s.right region) := by
    by_cases hn : s.n = 0
    · let _ : IsEmpty (Fin s.n) := by rw [hn]; infer_instance
      have hc : CompactSpace s.X := ⟨by simpa using hcompact⟩
      exact ⟨trimWithoutCuts M N s.X s.left s.right s.n region s.smooth
        ⟨hc, s.hausdorff, s.secondCountable⟩ s.endsDisjoint s.boundaryCover⟩
    · let _ := s.smooth
      let _ := s.hausdorff
      let _ := s.secondCountable
      let _ : LocallyCompactSpace (H 7) :=
        (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 7 => ℝ) 0)
          : IsClosed {x : E | 0 ≤ x 0}).locallyCompactSpace
      let _ : LocallyCompactSpace s.X := ChartedSpace.locallyCompactSpace (H 7) s.X
      obtain ⟨K, hK, hsub⟩ := exists_compact_superset hcompact
      have hClosed : IsClosed (⋃ i, (region i : Set s.X))ᶜ :=
        (isOpen_iUnion fun i => (region i).2).isClosed_compl
      obtain ⟨f, hfOne, hfZero, hfRange⟩ :=
        exists_contMDiffMap_one_nhds_of_subset_interior I (n := ⊤) hClosed hsub
      have hfCompact : HasCompactSupport (f : s.X → ℝ) :=
        hK.of_isClosed_subset isClosed_closure <|
          closure_minimal (by
            intro x hx
            by_contra hxK
            exact hx (hfZero x hxK)) hK.isClosed
      obtain ⟨_, _, t, _⟩ := h2 M N s.X s.left s.right s.n region s.smooth s.hausdorff
        s.secondCountable s.boundaryCover hdisj hregion hregionDisjoint
        (Nat.pos_of_ne_zero hn) f hfCompact hfOne hfRange
      exact ⟨t⟩
  obtain ⟨t⟩ := htrim
  let e := g.comp t.embed
  have he : Topology.IsEmbedding e := hg.isEmbedding.comp t.embedding
  have hOpen : IsOpen (e '' I.interior t.W) := by
    change IsOpen ((g ∘ t.embed) '' I.interior t.W)
    rw [image_comp]
    exact hg.isOpenMap _ t.interiorOpen
  have hMid : MapsTo e (I.interior t.W) (middle M) :=
    fun x hx => s.interiorToMiddle _ (t.interiorInto hx)
  have hSpin := h3 M t.W e hM'.1 hM'.2.1 hM'.2.2.2 t.smooth t.compact he hOpen hMid
  let F : C(t.W, M) := ContinuousMap.fst.comp e
  let q (i : Fin s.n) : C(t.B i, s.neighborhoods i) :=
    ⟨fun z => ⟨e ((t.cuts i).base z), t.cutInto i z⟩,
      (e.continuous.comp ((t.cuts i).base).continuous).subtype_mk _⟩
  have hfactor (i : Fin s.n) :
      (F.comp (t.cuts i).base).Homotopic
        (((s.toBase i).comp (s.collapse i)).comp (q i)) := by
    exact (s.factor i).comp (.refl (q i))
  have hleft : F.comp t.newLeft.base = .id M := by
    ext x
    change (g (t.embed (t.newLeft.base x))).1 = x
    rw [t.leftBase]
    exact congrArg Prod.fst (s.leftBase x)
  have hright : F.comp t.newRight.base = ⟨h.symm, h.symm.continuous⟩ := by
    ext y
    change (g (t.embed (t.newRight.base y))).1 = h.symm y
    rw [t.rightBase]
    exact congrArg Prod.fst (s.rightBase y)
  let labels (i : Fin s.n) : Label := match s.models i with
    | .sphere => Label.sphere
    | .moore _ _ => Label.moore
  refine ⟨s.n, labels, ?_, ⟨?_⟩⟩
  · intro i
    cases hm : s.models i <;> simp [labels, hm]
  · refine Family.mk ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact Ends.mk (W := t.W) (top := t.top) (charts := t.charts)
        t.newLeft.neighborhood t.newRight.neighborhood t.newLeft.charts t.newRight.charts F
        t.smooth t.compact hSpin t.disjointEnds
    · intro i
      exact Piece.mk (B := t.B i) (top := t.bTop i) (charts := t.bCharts i)
        (t.cuts i).neighborhood (t.cuts i).charts (t.cutSmooth i) (t.cutCompact i)
        (t.cutsAvoidEnds i)
    · exact t.disjointCuts
    · exact t.boundaryCover
    · change (F.comp t.newLeft.base).Homotopic _
      rw [hleft]
    · change (F.comp t.newRight.base).Homotopic _
      rw [hright]
    · intro i
      let c := (s.collapse i).comp (q i)
      let f := s.toBase i
      have hf : (F.comp (t.cuts i).base).Homotopic (f.comp c) := hfactor i
      clear_value c f
      revert c f
      dsimp only [labels]
      generalize s.models i = model
      intro c f hf
      cases model with
      | sphere => exact ⟨c, f, hf⟩
      | moore δ hδ => exact ⟨δ, c, f, hδ, hf⟩

end OMA.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
