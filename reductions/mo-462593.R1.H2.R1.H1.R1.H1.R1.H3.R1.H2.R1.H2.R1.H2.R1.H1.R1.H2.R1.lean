import OMAReductions.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
A measurable section and invariant quotient probability define the setting for induction.
The intermediate factor theorem splits the induced orbit action over the quotient.
One quotient fiber then recovers each ambient translate from the lattice orbit.
-/

namespace OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

open MeasureTheory Set
open scoped BoundedContinuousFunction

private def ModelsPoisson {A Y : Type} [Group A] [MeasurableSpace A] [TopologicalSpace A]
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

private def IntermediateFactorConclusion {A X Y W : Type} [Group A] [MeasurableSpace A]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace W] [MulAction A Y]
    (β : ProbabilityMeasure Y) (ρ : ProbabilityMeasure X) (ψ : Y × X → W) : Prop :=
  ∃ (Z : Type) (mZ : MeasurableSpace Z) (actZ : MulAction A Z),
    letI := mZ
    letI := actZ
    ∃ (_ : MeasurableSMul₂ A Z) (k : Y → Z)
      (encode : W → Z) (decode : Z × X → W),
      Measurable k ∧ Measurable encode ∧ Measurable decode ∧
      (∀ a : A, ∀ᵐ b ∂(β : Measure Y), k (a • b) = a • k b) ∧
      ∀ᵐ x ∂(ρ : Measure X),
        (∀ᵐ b ∂(β : Measure Y), encode (ψ (b, x)) = k b) ∧
        (∀ᵐ b ∂(β : Measure Y), decode (k b, x) = ψ (b, x))

private theorem fromFiber {G A Y Z : Type} [Group G] [Group A]
    [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z]
    [MulAction A Y] [MulAction A Z] [MeasurableSMul₂ A Z]
    (j : G →* A) (β : Measure Y) (f : Y → ℝ) (k : Y → Z)
    (nonsing : ∀ a : A, Measure.QuasiMeasurePreserving (a • ·) β β)
    (equiv : ∀ a : A, ∀ᵐ b ∂β, k (a • b) = a • k b)
    (e : A) (encode : (G → ℝ) → Z) (decode : Z → G → ℝ)
    (hmEncode : Measurable encode) (hmDecode : Measurable decode)
    (hEncode : ∀ᵐ b ∂β, encode (fun g => f (j g • (e⁻¹ • b))) = k b)
    (hDecode : ∀ᵐ b ∂β, decode (k b) = fun g => f (j g • (e⁻¹ • b)))
    (a : A) :
    ∃ F : (G → ℝ) → ℝ, Measurable F ∧
      (∀ᵐ b ∂β, f (a • b) = F (fun g => f (j g • b))) := by
  let c := e * a * e⁻¹
  refine ⟨fun v => decode (c • encode v) 1,
    (measurable_pi_apply 1).comp (hmDecode.comp ((measurable_const_smul c).comp hmEncode)), ?_⟩
  have hE := (nonsing e).ae_eq_comp hEncode
  have hD := (nonsing (e * a)).ae_eq_comp hDecode
  have hC := (nonsing e).ae_eq_comp (equiv c)
  filter_upwards [hE, hD, hC] with b hbE hbD hbC
  have he : encode (fun g => f (j g • b)) = k (e • b) := by
    simpa only [Function.comp_apply, inv_smul_smul] using hbE
  have hd : decode (k ((e * a) • b)) 1 = f (a • b) := by
    simpa only [Function.comp_apply, mul_smul, inv_smul_smul, map_one, one_smul]
      using congrFun hbD 1
  have hc : k ((e * a) • b) = c • k (e • b) := by
    simpa only [Function.comp_apply, ← mul_smul, c, mul_assoc, inv_mul_cancel, mul_one] using hbC
  rw [he, ← hc, hd]

private theorem exists_cocycle {G A : Type} [Group G] [Countable G] [Group A]
    [TopologicalSpace A] [IsTopologicalGroup A] [SecondCountableTopology A] [T2Space A]
    [MeasurableSpace A] [BorelSpace A] (j : G →* A) (hj : Function.Injective j)
    [MeasurableSpace (A ⧸ j.range)] [BorelSpace (A ⧸ j.range)]
    (s : (A ⧸ j.range) → A) (hs : Measurable s)
    (hsq : Function.RightInverse s (QuotientGroup.mk : A → A ⧸ j.range)) :
    ∃ t : A → (A ⧸ j.range) → G,
      (∀ a x, j (t a x) = (s (a • x))⁻¹ * a * s x) ∧
      (∀ x, t 1 x = 1) ∧
      (∀ a b x, t (a * b) x = t a (b • x) * t b x) ∧
      (∀ g, MeasurableSet {p : A × (A ⧸ j.range) | t p.1 p.2 = g}) := by
  classical
  let X := A ⧸ j.range
  let q : A → X := QuotientGroup.mk
  let k (a : A) (x : X) := (s (a • x))⁻¹ * a * s x
  have hk (a : A) (x : X) : k a x ∈ j.range := by
    have h : q (s (a • x)) = q (a * s x) := calc
      q (s (a • x)) = a • x := hsq (a • x)
      _ = a • q (s x) := congrArg (a • ·) (hsq x).symm
      _ = q (a * s x) := rfl
    simpa only [k, mul_assoc] using QuotientGroup.eq.mp h
  let t (a : A) (x : X) := (hk a x).choose
  have ht (a : A) (x : X) : j (t a x) = k a x := (hk a x).choose_spec
  refine ⟨t, ht, ?_, ?_, ?_⟩
  · intro x
    apply hj
    simp [ht, k]
  · intro a b x
    apply hj
    rw [map_mul, ht, ht, ht]
    change (s ((a * b) • x))⁻¹ * (a * b) * s x =
      ((s (a • (b • x)))⁻¹ * a * s (b • x)) * ((s (b • x))⁻¹ * b * s x)
    simp [mul_smul, mul_assoc]
  · intro g
    have hmk : Measurable (fun p : A × X => k p.1 p.2) := by
      have ha : Measurable (fun p : A × X => p.1 • p.2) := continuous_smul.measurable
      exact ((hs.comp ha).inv.mul measurable_fst).mul (hs.comp measurable_snd)
    have hset : {p : A × X | t p.1 p.2 = g} = {p : A × X | k p.1 p.2 = j g} := by
      ext p
      change t p.1 p.2 = g ↔ k p.1 p.2 = j g
      rw [← ht, hj.eq_iff]
    rw [hset]
    exact measurableSet_eq_fun hmk measurable_const

private theorem induceOrbit {G A B : Type} [Group G] [Countable G] [Group A]
    [TopologicalSpace A] [IsTopologicalGroup A] [SecondCountableTopology A] [T2Space A]
    [MeasurableSpace A] [BorelSpace A] [MeasurableSpace B]
    [MulAction A B] [MeasurableSMul₂ A B] (j : G →* A) (hj : Function.Injective j)
    [MeasurableSpace (A ⧸ j.range)] [BorelSpace (A ⧸ j.range)]
    (s : (A ⧸ j.range) → A) (hs : Measurable s)
    (hsq : Function.RightInverse s (QuotientGroup.mk : A → A ⧸ j.range))
    (f : B → ℝ) (hf : Measurable f) :
    let X := A ⧸ j.range
    let W := (G → ℝ) × X
    let ψ : B × X → W := fun p => (fun g => f (j g • ((s p.2)⁻¹ • p.1)), p.2)
    ∃ action : MulAction A W,
      letI := action
      MeasurableSMul₂ A W ∧ Measurable ψ ∧
      (∀ (a : A) (w : W), (a • w).2 = a • w.2) ∧
      (∀ (a : A) b x, ψ (a • b, a • x) = a • ψ (b, x)) := by
  classical
  dsimp only
  let X := A ⧸ j.range
  let W := (G → ℝ) × X
  obtain ⟨t, ht, h1, hmul, hm⟩ := exists_cocycle j hj s hs hsq
  let action : MulAction A W :=
    { smul := fun a w => (fun g => w.1 (g * t a w.2), a • w.2)
      one_smul := fun ⟨w, x⟩ => by
        change (fun g => w (g * t 1 x), (1 : A) • x) = (w, x)
        simp [h1]
      mul_smul := fun a b ⟨w, x⟩ => by
        change (fun g => w (g * t (a * b) x), (a * b) • x) =
          (fun g => w ((g * t a (b • x)) * t b x), a • (b • x))
        simp [hmul, mul_smul, mul_assoc] }
  letI := action
  refine ⟨action, ⟨?_⟩, ?_, fun _ _ => rfl, ?_⟩
  · change Measurable (fun p : A × W => (fun g => p.2.1 (g * t p.1 p.2.2), p.1 • p.2.2))
    refine (measurable_pi_lambda _ fun g => ?_).prodMk
      (continuous_smul.measurable.comp (measurable_fst.prodMk (measurable_snd.snd)))
    intro S hS
    have hparts :
        (fun p : A × W => p.2.1 (g * t p.1 p.2.2)) ⁻¹' S =
          ⋃ d : G, ((fun p : A × W => (p.1, p.2.2)) ⁻¹' {z : A × X | t z.1 z.2 = d}) ∩
            (fun p : A × W => p.2.1 (g * d)) ⁻¹' S := by
      ext p
      simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_ofPred_eq]
      constructor
      · exact fun hp => ⟨t p.1 p.2.2, rfl, hp⟩
      · rintro ⟨d, hd, hp⟩
        simpa only [hd] using hp
    rw [hparts]
    exact MeasurableSet.iUnion fun d =>
      ((hm d).preimage (measurable_fst.prodMk measurable_snd.snd)).inter
        (hS.preimage ((measurable_pi_apply (g * d)).comp measurable_snd.fst))
  · exact (measurable_pi_lambda _ fun g =>
      hf.comp ((measurable_const_smul _).comp
        ((hs.comp measurable_snd).inv.smul measurable_fst))).prodMk measurable_snd
  · intro a b x
    apply Prod.ext
    · funext g
      change f (j g • ((s (a • x))⁻¹ • (a • b))) =
        f (j (g * t a x) • ((s x)⁻¹ • b))
      simp [map_mul, ht, ← mul_smul, mul_assoc]
    · rfl

private theorem stationary_of_harmonic_moments {A Y : Type} [Group A] [TopologicalSpace A]
    [MeasurableSpace A] [MeasurableSpace Y] [MulAction A Y] [MeasurableSMul₂ A Y]
    (η : Measure A) [IsProbabilityMeasure η] (β : ProbabilityMeasure Y)
    (h : ∀ f : Y → ℝ, Measurable f → (∃ K : ℝ, ∀ b, |f b| ≤ K) →
      ∃ u : A →ᵇ ℝ, (∀ x, (∫ b, f (x • b) ∂(β : Measure Y)) = u x) ∧
        ∀ x, (∫ z, u (x * z) ∂η) = u x) :
    (η.prod (β : Measure Y)).map (fun p : A × Y => p.1 • p.2) = β := by
  classical
  let act : A × Y → Y := fun p => p.1 • p.2
  have hm : Measurable act := measurable_fst.smul measurable_snd
  ext E hE
  rw [Measure.map_apply hm hE]
  let f : Y → ℝ := E.indicator 1
  have hf : Measurable f := measurable_const.indicator hE
  have hB (b : Y) : |f b| ≤ 1 := by
    by_cases hb : b ∈ E <;> simp [f, hb]
  obtain ⟨u, hu, huH⟩ := h f hf ⟨1, hB⟩
  have hi : Integrable (f ∘ act) (η.prod (β : Measure Y)) :=
    (integrable_const (1 : ℝ)).mono' (hf.comp hm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by simpa only [Function.comp_apply, Real.norm_eq_abs] using hB (act p))
  have hInd : f ∘ act = (act ⁻¹' E).indicator (1 : A × Y → ℝ) := by
    funext p
    by_cases hp : act p ∈ E <;> simp [f, hp]
  have hInt := integral_prod (f ∘ act) hi
  have hAtOne := huH 1
  simp only [one_mul] at hAtOne
  change (∫ p, (f ∘ act) p ∂(η.prod (β : Measure Y))) =
    ∫ a, (∫ b, f (a • b) ∂(β : Measure Y)) ∂η at hInt
  rw [hInd, integral_indicator_one (hE.preimage hm)] at hInt
  simp_rw [hu] at hInt
  rw [hAtOne, ← hu 1] at hInt
  simp only [one_smul] at hInt
  have hβ : (∫ b, f b ∂(β : Measure Y)) = (β : Measure Y).real E :=
    integral_indicator_one hE
  rw [hβ] at hInt
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hInt

/-- A compact quotient by a discrete subgroup has a measurable section
with range contained in a compact set. -/
def H1 : Prop :=
  ∀ (A : Type) [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [LocallyCompactSpace A] [SecondCountableTopology A] [T2Space A]
    [MeasurableSpace A] [BorelSpace A] (Γ : Subgroup A)
    [DiscreteTopology Γ] [CompactSpace (A ⧸ Γ)]
    [MeasurableSpace (A ⧸ Γ)] [BorelSpace (A ⧸ Γ)],
    ∃ s : (A ⧸ Γ) → A, Measurable s ∧
      Function.RightInverse s (QuotientGroup.mk : A → A ⧸ Γ) ∧
      ∃ K : Set A, IsCompact K ∧ Set.range s ⊆ K

/-- A measurable section with relatively compact range gives an invariant
probability measure on the quotient. -/
def H2 : Prop :=
  ∀ (A : Type) [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [LocallyCompactSpace A] [SecondCountableTopology A] [T2Space A]
    [MeasurableSpace A] [BorelSpace A] (Γ : Subgroup A) [Countable Γ]
    [MeasurableSpace (A ⧸ Γ)] [BorelSpace (A ⧸ Γ)],
    ∀ s : (A ⧸ Γ) → A, Measurable s →
      Function.RightInverse s (QuotientGroup.mk : A → A ⧸ Γ) →
      (∃ K : Set A, IsCompact K ∧ Set.range s ⊆ K) →
      ∃ ρ : ProbabilityMeasure (A ⧸ Γ), SMulInvariantMeasure A (A ⧸ Γ) (ρ : Measure (A ⧸ Γ))

/-- The intermediate factor theorem on a uniform irreducible lattice quotient.
The intermediate action is presented on the product of the orbit coordinates and
the quotient. The isomorphism with a product boundary factor gives the encoder
and decoder relative to the quotient coordinate. See Theorem 5.12 in Houdayer,
Ergodic Theory of Groups. -/
def H3 : Prop :=
  ∀ (G L R : Type) [Group G] [Countable G] [Group L] [Group R]
    [TopologicalSpace L] [TopologicalSpace R] [IsTopologicalGroup L] [IsTopologicalGroup R]
    [LocallyCompactSpace L] [LocallyCompactSpace R] [SecondCountableTopology L]
    [SecondCountableTopology R] [T2Space L] [T2Space R]
    [MeasurableSpace L] [MeasurableSpace R] [BorelSpace L] [BorelSpace R]
    (l : G →* L) (r : G →* R),
    DenseRange l → DenseRange r → Function.Injective (l.prod r) →
    IsClosed ((l.prod r).range : Set (L × R)) → DiscreteTopology (l.prod r).range →
    CompactSpace ((L × R) ⧸ (l.prod r).range) →
    let X := (L × R) ⧸ (l.prod r).range
    ∀ [MeasurableSpace X] [BorelSpace X],
    ∀ (ρ : ProbabilityMeasure X), SMulInvariantMeasure (L × R) X (ρ : Measure X) →
    ∀ (μ : ProbabilityMeasure L) (ν : ProbabilityMeasure R),
    (∃ ξ : Measure L, ξ.IsHaarMeasure ∧ (μ : Measure L) ≪ ξ ∧ ξ ≪ (μ : Measure L)) →
    (∃ ξ : Measure R, ξ.IsHaarMeasure ∧ (ν : Measure R) ≪ ξ ∧ ξ ≪ (ν : Measure R)) →
    ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] [MulAction (L × R) Y]
      [MeasurableSMul₂ (L × R) Y] (β : ProbabilityMeasure Y),
    (∀ p : L × R, Measure.QuasiMeasurePreserving (p • ·) (β : Measure Y) (β : Measure Y)) →
    ModelsPoisson ((μ : Measure L).prod (ν : Measure R)) β →
    (((μ : Measure L).prod (ν : Measure R)).prod (β : Measure Y)).map
      (fun p : (L × R) × Y => p.1 • p.2) = β →
    let W := (G → ℝ) × X
    ∀ [MulAction (L × R) W] [MeasurableSMul₂ (L × R) W],
      (∀ (a : L × R) (w : W), (a • w).2 = a • w.2) →
      ∀ ψ : Y × X → W, Measurable ψ →
        (∀ b x, (ψ (b, x)).2 = x) →
        (∀ (a : L × R) b x, ψ (a • b, a • x) = a • ψ (b, x)) →
    IntermediateFactorConclusion (A := L × R) β ρ ψ

theorem main : H1 → H2 → H3 → OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 G L R gG countG gL gR tL tR tgL tgR lcL lcR scL scR t2L t2R
    mL mR bL bR l r hl hr hi hc hd hco μ ν hμ hν B hModel f hf _hfbd a
  let A := L × R
  let Γ := (l.prod r).range
  let X := A ⧸ Γ
  letI : DiscreteTopology Γ := hd
  letI : CompactSpace X := hco
  letI : IsClosed (Γ : Set A) := hc
  letI : MeasurableSpace X := borel X
  letI : BorelSpace X := ⟨rfl⟩
  obtain ⟨s, hs, hsright, hK⟩ := h1 A Γ
  letI : Countable Γ := (MonoidHom.rangeRestrict_surjective (l.prod r)).countable
  obtain ⟨ρ, hρ⟩ := h2 A Γ s hs hsright hK
  rcases B with ⟨Y, mY, sbY, actY, mActY, β, hNS⟩
  letI := mY
  letI := sbY
  letI := actY
  letI := mActY
  have hMP : ModelsPoisson ((μ : Measure L).prod (ν : Measure R)) β := by
    rcases hModel with ⟨harmonic, represent, reflect⟩
    exact ⟨harmonic, represent, reflect⟩
  have hStat := stationary_of_harmonic_moments
    ((μ : Measure L).prod (ν : Measure R)) β hMP.1
  let W := (G → ℝ) × X
  let ψ : Y × X → W := fun p => (fun g => f ((l.prod r) g • ((s p.2)⁻¹ • p.1)), p.2)
  obtain ⟨actW, mActW, hψ, hπ, hψEquiv⟩ := induceOrbit (l.prod r) hi s hs hsright f hf
  letI : MulAction A W := actW
  letI : MeasurableSMul₂ A W := mActW
  obtain ⟨Z, mZ, actZ, mActZ, k, encode, decode, -, hmE, hmD, hk, hSlices⟩ :=
    h3 G L R l r hl hr hi hc hd hco ρ hρ μ ν hμ hν Y β hNS hMP hStat
      hπ ψ hψ (fun _ _ => rfl) hψEquiv
  obtain ⟨x, hE, hD⟩ := hSlices.exists
  letI := mZ
  letI := actZ
  letI := mActZ
  refine fromFiber (l.prod r) β f k hNS hk (s x)
    (fun w => encode (w, x)) (fun z => (decode (z, x)).1)
    (hmE.comp (measurable_id.prodMk measurable_const))
    (hmD.fst.comp (measurable_id.prodMk measurable_const)) hE ?_ a
  filter_upwards [hD] with b hb
  exact congrArg Prod.fst hb

end OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
