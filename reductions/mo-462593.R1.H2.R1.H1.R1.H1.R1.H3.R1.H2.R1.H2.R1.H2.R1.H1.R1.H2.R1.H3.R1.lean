import OMAReductions.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1

open MeasureTheory ProbabilityTheory Set Filter
open scoped BoundedContinuousFunction ENNReal ProbabilityTheory

private theorem measurable_param_map {P U V : Type} [MeasurableSpace P]
    [MeasurableSpace U] [MeasurableSpace V] (κ : Kernel P U) [IsSFiniteKernel κ]
    {f : P × U → V} (hf : Measurable f) :
    Measurable (fun p : P => (κ p).map (fun u => f (p, u))) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have hm : Measurable ((f ⁻¹' s).indicator (fun _ : P × U => (1 : ℝ≥0∞))) :=
    measurable_const.indicator (hs.preimage hf)
  convert hm.lintegral_kernel_prod_right' (κ := κ) using 1
  funext p
  have hfP : Measurable (fun u => f (p, u)) := hf.comp measurable_prodMk_left
  rw [Measure.map_apply hfP hs, ← lintegral_indicator_one (hs.preimage hfP)]
  rfl

private noncomputable def graphLaw {Y X W : Type} [MeasurableSpace Y]
    [MeasurableSpace X] [MeasurableSpace W] (ρ : ProbabilityMeasure X)
    (ψ : Y × X → W) (hψ : Measurable ψ) (y : Y) : ProbabilityMeasure (X × W) :=
  ρ.map ((measurable_id.prodMk (hψ.comp (measurable_prodMk_left (x := y)))).aemeasurable)

private theorem measurable_graphLaw {Y X W : Type} [MeasurableSpace Y]
    [MeasurableSpace X] [MeasurableSpace W] (ρ : ProbabilityMeasure X)
    (ψ : Y × X → W) (hψ : Measurable ψ) : Measurable (graphLaw ρ ψ hψ) :=
  Measurable.subtype_mk (measurable_param_map (Kernel.const Y (ρ : Measure X))
    (measurable_snd.prodMk hψ))

private noncomputable def identityKernel (U : Type) [MeasurableSpace U] :
    Kernel (ProbabilityMeasure U) U :=
  ⟨fun m => (m : Measure U), measurable_subtype_coe⟩

private instance (U : Type) [MeasurableSpace U] : IsMarkovKernel (identityKernel U) :=
  ⟨fun m => inferInstanceAs (IsProbabilityMeasure (m : Measure U))⟩

private noncomputable abbrev probabilityAction (A U : Type)
    [Group A] [MeasurableSpace A] [MeasurableSpace U]
    [MulAction A U] [MeasurableSMul₂ A U] : MulAction A (ProbabilityMeasure U) where
  smul a m := m.map (measurable_const_smul a).aemeasurable
  one_smul m := by
    apply Subtype.ext
    change (m : Measure U).map (fun u => (1 : A) • u) = m
    simp
  mul_smul a b m := by
    apply Subtype.ext
    change (m : Measure U).map (fun u => (a * b) • u) =
      ((m : Measure U).map (fun u => b • u)).map (fun u => a • u)
    rw [Measure.map_map (measurable_const_smul a) (measurable_const_smul b)]
    simp only [Function.comp_def, mul_smul]

private theorem measurable_probabilityAction (A U : Type)
    [Group A] [MeasurableSpace A] [MeasurableSpace U]
    [MulAction A U] [MeasurableSMul₂ A U] :
    letI := probabilityAction A U
    MeasurableSMul₂ A (ProbabilityMeasure U) := by
  letI := probabilityAction A U
  exact ⟨Measurable.subtype_mk (measurable_param_map
    ((identityKernel U).comap Prod.snd measurable_snd)
    (measurable_fst.fst.smul measurable_snd))⟩

private theorem graphLaw_equivariant {A X Y W : Type}
    [Group A] [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace W]
    [MulAction A X] [MulAction A Y] [MulAction A W]
    [MeasurableSMul₂ A X] [MeasurableSMul₂ A (X × W)]
    (ρ : ProbabilityMeasure X) [SMulInvariantMeasure A X (ρ : Measure X)]
    (ψ : Y × X → W) (hψ : Measurable ψ)
    (heq : ∀ (a : A) b x, ψ (a • b, a • x) = a • ψ (b, x))
    (a : A) (b : Y) :
    letI := probabilityAction A (X × W)
    graphLaw ρ ψ hψ (a • b) = a • graphLaw ρ ψ hψ b := by
  letI := probabilityAction A (X × W)
  apply Subtype.ext
  change (ρ : Measure X).map (fun x => (x, ψ (a • b, x))) =
    ((ρ : Measure X).map (fun x => (x, ψ (b, x)))).map (fun p => a • p)
  have hm (y : Y) : Measurable (fun x => (x, ψ (y, x))) :=
    measurable_id.prodMk (hψ.comp measurable_prodMk_left)
  rw [Measure.map_map (measurable_const_smul a) (hm b)]
  have hcomp :
      (fun p : X × W => a • p) ∘ (fun x => (x, ψ (b, x))) =
      (fun x => (x, ψ (a • b, x))) ∘ (fun x => a • x) := by
    funext x
    simp [heq]
  rw [hcomp, ← Measure.map_map (hm (a • b)) (measurable_const_smul a), (measurePreserving_smul a (ρ : Measure X)).map_eq]

private theorem graphLaw_decoder {Y X W : Type} [MeasurableSpace Y]
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace W] [StandardBorelSpace W]
    [Nonempty W] (ρ : ProbabilityMeasure X) (ψ : Y × X → W) (hψ : Measurable ψ) :
    ∃ d : ProbabilityMeasure (X × W) × X → W, Measurable d ∧
      ∀ y, ∀ᵐ x ∂(ρ : Measure X), d (graphLaw ρ ψ hψ y, x) = ψ (y, x) := by
  -- Disintegrate each input measure over its first coordinate. On a graph the
  -- conditional measures are point masses. A measurable real embedding recovers their points.
  let κ := identityKernel (X × W)
  let τ := κ.condKernel
  let e := embeddingReal W
  have he : MeasurableEmbedding e := measurableEmbedding_embeddingReal W
  obtain ⟨u, hu, heu⟩ := he.exists_measurable_extend measurable_id (fun _ => ‹Nonempty W›)
  let f (w : W) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (e w))
  have hf : Measurable f := (Real.continuous_exp.measurable.comp he.measurable).ennreal_ofReal
  let d (p : ProbabilityMeasure (X × W) × X) : W :=
    u (Real.log ((∫⁻ w, f w ∂τ p).toReal))
  have hm : Measurable (fun p => ∫⁻ w, f w ∂τ p) :=
    (hf.comp measurable_snd).lintegral_kernel_prod_right' (κ := τ)
  refine ⟨d, hu.comp (Real.measurable_log.comp hm.ennreal_toReal), ?_⟩
  intro y
  let lawY := graphLaw ρ ψ hψ y
  let g (x : X) := ψ (y, x)
  have hg : Measurable g := hψ.comp measurable_prodMk_left
  have hLawY : κ lawY = (ρ : Measure X).map (fun x => (x, g x)) := rfl
  have hmG : Measurable (fun x => (x, g x)) := measurable_id.prodMk hg
  have hfst : (κ lawY).fst = (ρ : Measure X) := by
    rw [Measure.fst, hLawY, Measure.map_map measurable_fst hmG]
    simp [Function.comp_def]
  have hdirac : ∀ᵐ x ∂(κ lawY).fst,
      Kernel.deterministic g hg x = (κ lawY).condKernel x := by
    apply eq_condKernel_of_measure_eq_compProd
    rw [hfst, Measure.compProd_deterministic hg]
    exact hLawY
  have hcond : (fun x => κ.condKernel (lawY, x)) =ᵐ[(κ lawY).fst] (κ lawY).condKernel :=
    κ.condKernel_apply_eq_condKernel lawY
  rw [hfst] at hcond
  rw [hfst] at hdirac
  filter_upwards [hcond, hdirac] with x hx hx'
  have hτ : τ (lawY, x) = Measure.dirac (ψ (y, x)) :=
    hx.trans (hx'.symm.trans (Kernel.deterministic_apply hg x))
  change u (Real.log ((∫⁻ w, f w ∂τ (lawY, x)).toReal)) = ψ (y, x)
  rw [hτ, lintegral_dirac' _ hf]
  simp only [f, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  exact congrFun heu (ψ (y, x))

private def HaarClass {A : Type} [Group A] [TopologicalSpace A] [MeasurableSpace A]
    (μ : ProbabilityMeasure A) : Prop :=
  ∃ ξ : Measure A, ξ.IsHaarMeasure ∧ (μ : Measure A) ≪ ξ ∧ ξ ≪ (μ : Measure A)

private def PoissonModel {A Y : Type} [Group A] [MeasurableSpace A] [TopologicalSpace A]
    [MeasurableSpace Y] [MulAction A Y] (η : Measure A) (β : ProbabilityMeasure Y) : Prop :=
  let T (f : Y → ℝ) (x : A) := ∫ b, f (x • b) ∂(β : Measure Y)
  let bounded (f : Y → ℝ) := ∃ K : ℝ, ∀ b, |f b| ≤ K
  let harmonic (u : A → ℝ) := ∀ x, (∫ z, u (x * z) ∂η) = u x
  (∀ f : Y → ℝ, Measurable f → bounded f →
    ∃ u : A →ᵇ ℝ, (∀ x, T f x = u x) ∧ harmonic u) ∧
  (∀ u : A →ᵇ ℝ, harmonic u →
    ∃ f : Y → ℝ, Measurable f ∧ bounded f ∧ ∀ x, T f x = u x) ∧
  (∀ f : Y → ℝ, Measurable f → bounded f → ∀ K : ℝ,
    (∀ x, |T f x| ≤ K) → ∀ᵐ b ∂(β : Measure Y), |f b| ≤ K)

private def FactorErgodic (L R X : Type) [Group L] [Group R] [MulAction (L × R) X]
    [MeasurableSpace X] (ρ : Measure X) : Prop :=
  letI : MulAction L X := MulAction.compHom X (MonoidHom.inl L R)
  letI : MulAction R X := MulAction.compHom X (MonoidHom.inr L R)
  ErgodicSMul L X ρ ∧ ErgodicSMul R X ρ

-- Irreducibility of the quotient action follows from the two dense projections.
def H1 : Prop :=
  ∀ (G L R : Type) [Group G] [Group L] [Group R]
    [TopologicalSpace L] [TopologicalSpace R] [IsTopologicalGroup L] [IsTopologicalGroup R]
    [LocallyCompactSpace L] [LocallyCompactSpace R] [SecondCountableTopology L]
    [SecondCountableTopology R] [T2Space L] [T2Space R]
    [MeasurableSpace L] [MeasurableSpace R] [BorelSpace L] [BorelSpace R]
    (l : G →* L) (r : G →* R), DenseRange l → DenseRange r →
    let X := (L × R) ⧸ (l.prod r).range
    ∀ [MeasurableSpace X] [BorelSpace X],
    ∀ (ρ : ProbabilityMeasure X), SMulInvariantMeasure (L × R) X (ρ : Measure X) →
    FactorErgodic L R X (ρ : Measure X)

-- Recover the distribution of the graph over X from the observed intermediate point.
-- Houdayer's Theorem 5.12 gives a product splitting of the intermediate space.
-- For an observed point w, keep its boundary coordinate in that splitting.
-- Push rho forward by the inverse splitting with that coordinate held fixed.
def H2 : Prop :=
  ∀ (L R : Type) [Group L] [Group R]
    [TopologicalSpace L] [TopologicalSpace R] [IsTopologicalGroup L] [IsTopologicalGroup R]
    [LocallyCompactSpace L] [LocallyCompactSpace R] [SecondCountableTopology L]
    [SecondCountableTopology R] [T2Space L] [T2Space R]
    [MeasurableSpace L] [MeasurableSpace R] [BorelSpace L] [BorelSpace R]
    (X Y W : Type) [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace W] [StandardBorelSpace W]
    [MulAction (L × R) X] [MulAction (L × R) Y] [MulAction (L × R) W]
    [MeasurableSMul₂ (L × R) X] [MeasurableSMul₂ (L × R) Y] [MeasurableSMul₂ (L × R) W]
    (ρ : ProbabilityMeasure X) (β : ProbabilityMeasure Y),
    SMulInvariantMeasure (L × R) X (ρ : Measure X) →
    FactorErgodic L R X (ρ : Measure X) →
    ∀ (μ : ProbabilityMeasure L) (ν : ProbabilityMeasure R),
    HaarClass μ → HaarClass ν →
    (∀ p : L × R, Measure.QuasiMeasurePreserving (p • ·) (β : Measure Y) (β : Measure Y)) →
    PoissonModel ((μ : Measure L).prod (ν : Measure R)) β →
    (((μ : Measure L).prod (ν : Measure R)).prod (β : Measure Y)).map
      (fun p : (L × R) × Y => p.1 • p.2) = β →
    ∀ π : W → X, Measurable π →
      (∀ (a : L × R) w, π (a • w) = a • π w) →
    ∀ (ψ : Y × X → W) (hψ : Measurable ψ),
      (∀ b x, π (ψ (b, x)) = x) →
      (∀ (a : L × R) b x, ψ (a • b, a • x) = a • ψ (b, x)) →
    ∃ encode : W → ProbabilityMeasure (X × W), Measurable encode ∧
      ∀ᵐ p ∂(ρ : Measure X).prod (β : Measure Y),
        encode (ψ (p.2, p.1)) = graphLaw ρ ψ hψ p.2

theorem main : H1 → H2 → OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 G L R gG countG gL gR tL tR tgL tgR lcL lcR scL scR t2L t2R
    mL mR bL bR l r hl hr hi hc hd hco
  let X := (L × R) ⧸ (l.prod r).range
  change ∀ [MeasurableSpace X] [BorelSpace X], _
  intro mX bX ρ hρ μ ν hμ hν Y mY sbY actY mActY β hNS hModel hStat
  let W := (G → ℝ) × X
  change ∀ [MulAction (L × R) W] [MeasurableSMul₂ (L × R) W], _
  intro actW mActW hπ ψ hψ hψπ hψEq
  letI : IsClosed ((l.prod r).range : Set (L × R)) := hc
  letI : CompactSpace X := hco
  letI : T2Space X := QuotientGroup.instT2Space
  letI : SecondCountableTopology X := QuotientGroup.instSecondCountableTopology (l.prod r).range
  letI : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  letI : StandardBorelSpace X := inferInstance
  letI : MeasurableSMul₂ (L × R) X := ⟨continuous_smul.measurable⟩
  letI : SMulInvariantMeasure (L × R) X (ρ : Measure X) := hρ
  letI : MeasurableSMul₂ (L × R) (X × W) :=
    ⟨(measurable_fst.smul measurable_snd.fst).prodMk
      (measurable_fst.smul measurable_snd.snd)⟩
  obtain ⟨encode, he, hRec⟩ :=
    h2 L R X Y W ρ β hρ (h1 G L R l r hl hr ρ hρ)
      μ ν hμ hν hNS hModel hStat Prod.snd measurable_snd hπ ψ hψ hψπ hψEq
  let Z := ProbabilityMeasure (X × W)
  letI : MulAction (L × R) Z := probabilityAction (L × R) (X × W)
  letI : MeasurableSMul₂ (L × R) Z := measurable_probabilityAction (L × R) (X × W)
  letI : Nonempty W := ⟨(fun _ => 0, QuotientGroup.mk (1 : L × R))⟩
  let k : Y → Z := graphLaw ρ ψ hψ
  have hk : Measurable k := measurable_graphLaw ρ ψ hψ
  obtain ⟨decode, hd, hDec⟩ := graphLaw_decoder ρ ψ hψ
  have hDK : Measurable (fun p : X × Y => decode (k p.2, p.1)) :=
    hd.comp ((hk.comp measurable_snd).prodMk measurable_fst)
  have hSet : MeasurableSet {p : X × Y | decode (k p.2, p.1) = ψ (p.2, p.1)} :=
    measurableSet_eq_fun hDK (hψ.comp measurable_swap)
  have hDec' : ∀ᵐ x ∂(ρ : Measure X), ∀ᵐ b ∂(β : Measure Y), decode (k b, x) = ψ (b, x) :=
    (Measure.ae_ae_comm hSet).mpr (Eventually.of_forall hDec)
  refine ⟨Z, inferInstance, inferInstance, inferInstance, k, encode, decode, hk, he, hd,
    fun a => Eventually.of_forall (graphLaw_equivariant ρ ψ hψ hψEq a), ?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hRec, hDec'] with x he' hd'
  exact ⟨he', hd'⟩

end OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
