import OMAReductions.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1

open MeasureTheory TopologicalSpace
open scoped BoundedContinuousFunction

/-- Harmonic smoothing of an equivariant Borel map into a compact space.
The resulting probability kernel has bounded continuous harmonic moments. -/
def H1 : Prop :=
  ∀ (G L R : Type) [Group G] [Countable G] [Group L] [Group R]
    [TopologicalSpace L] [TopologicalSpace R] [IsTopologicalGroup L] [IsTopologicalGroup R]
    [LocallyCompactSpace L] [LocallyCompactSpace R] [SecondCountableTopology L]
    [SecondCountableTopology R] [T2Space L] [T2Space R]
    [MeasurableSpace L] [MeasurableSpace R] [BorelSpace L] [BorelSpace R]
    (ρ : G →* L × R) (μ : ProbabilityMeasure L) (ν : ProbabilityMeasure R),
    (μ : Measure L) ≪ Measure.haar → Measure.haar ≪ (μ : Measure L) →
    (ν : Measure R) ≪ Measure.haar → Measure.haar ≪ (ν : Measure R) →
    ∀ (N : Subgroup G) [N.Normal] (K : Type) [TopologicalSpace K] [CompactSpace K]
    [MetrizableSpace K] [Nonempty K] [MeasurableSpace K] [BorelSpace K]
    [MulAction (G ⧸ N) K] [ContinuousConstSMul (G ⧸ N) K],
    ∀ ψ : L × R → K, Measurable ψ →
    (∀ g p, ψ (ρ g * p) = QuotientGroup.mk' N g • ψ p) →
    ∃ F : L × R → ProbabilityMeasure K,
      (∀ g p, (F (ρ g * p) : Measure K) =
        (F p : Measure K).map (QuotientGroup.mk' N g • ·)) ∧
      ∀ f : K →ᵇ ℝ, ∃ u : L × R →ᵇ ℝ,
        (∀ p, u p = ∫ x, f x ∂(F p : Measure K)) ∧
        ∀ p, (∫ z, u (p * z) ∂((μ : Measure L).prod (ν : Measure R))) = u p

/-- The Bader–Shalom factor theorem in harmonic-function form. When the projected
laws on the compact quotients are Haar, the normal subgroup has a trivial invariant
sigma-algebra on the product Poisson boundary. -/
def H2 : Prop :=
  ∀ (G L R : Type) [Group G] [Countable G] [Group L] [Group R]
    [TopologicalSpace L] [TopologicalSpace R] [IsTopologicalGroup L] [IsTopologicalGroup R]
    [LocallyCompactSpace L] [LocallyCompactSpace R] [SecondCountableTopology L]
    [SecondCountableTopology R] [T2Space L] [T2Space R]
    [MeasurableSpace L] [MeasurableSpace R] [BorelSpace L] [BorelSpace R]
    (l : G →* L) (r : G →* R),
    DenseRange l → DenseRange r → Function.Injective (l.prod r) →
    IsClosed ((l.prod r).range : Set (L × R)) → DiscreteTopology (l.prod r).range →
    CompactSpace ((L × R) ⧸ (l.prod r).range) →
    ∀ (N : Subgroup G) [N.Normal] (P : Subgroup L) (Q : Subgroup R) [P.Normal] [Q.Normal]
    [MeasurableSpace (L ⧸ P)] [BorelSpace (L ⧸ P)] [MeasurableSpace (R ⧸ Q)] [BorelSpace (R ⧸ Q)],
    closure (l '' (N : Set G)) = (P : Set L) → CompactSpace (L ⧸ P) →
    closure (r '' (N : Set G)) = (Q : Set R) → CompactSpace (R ⧸ Q) →
    ∀ (μ : ProbabilityMeasure L) (ν : ProbabilityMeasure R),
    (μ : Measure L) ≪ Measure.haar → Measure.haar ≪ (μ : Measure L) →
    (ν : Measure R) ≪ Measure.haar → Measure.haar ≪ (ν : Measure R) →
    ((μ : Measure L).map (QuotientGroup.mk' P)).IsMulLeftInvariant →
    ((ν : Measure R).map (QuotientGroup.mk' Q)).IsMulLeftInvariant →
    ∀ u : L × R →ᵇ ℝ,
      (∀ n : N, ∀ p, u ((l.prod r) n * p) = u p) →
      (∀ p, (∫ z, u (p * z) ∂((μ : Measure L).prod (ν : Measure R))) = u p) →
      ∀ p, u p = u 1

/-- Lift quotient Haar probability to a law equivalent to Haar upstairs. -/
def H3 : Prop :=
  ∀ (L : Type) [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    [LocallyCompactSpace L] [SecondCountableTopology L] [T2Space L]
    [MeasurableSpace L] [BorelSpace L] (M : Subgroup L) [M.Normal]
    [MeasurableSpace (L ⧸ M)] [BorelSpace (L ⧸ M)],
    IsClosed (M : Set L) → CompactSpace (L ⧸ M) →
    ∃ μ : ProbabilityMeasure L,
      (μ : Measure L) ≪ Measure.haar ∧ Measure.haar ≪ (μ : Measure L) ∧
      ((μ : Measure L).map (QuotientGroup.mk' M)).IsMulLeftInvariant

/-- A discrete countable subgroup has a Borel orbit selector, yielding a measurable
equivariant map into every nonempty action of its quotient. -/
def H4 : Prop :=
  ∀ (G C K : Type) [Group G] [Countable G] [Group C] [TopologicalSpace C]
    [IsTopologicalGroup C] [SecondCountableTopology C] [MeasurableSpace C] [BorelSpace C]
    [Nonempty K] [MeasurableSpace K] (N : Subgroup G) [N.Normal] [MulAction (G ⧸ N) K]
    (ρ : G →* C), Function.Injective ρ → DiscreteTopology ρ.range →
    ∃ ψ : C → K, Measurable ψ ∧ ∀ g x, ψ (ρ g * x) = QuotientGroup.mk' N g • ψ x

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 G hG hCount N hN H hGrp hTop hTG hLC hSC hT2 ι M hDense hM hInj hClosed hDisc hComp
  intro K hKT hKC hKM hKNE hKMS hKB hKAct hKCont
  let L := H 0
  let R := H 1
  letI : MeasurableSpace L := borel L
  letI : MeasurableSpace R := borel R
  have : BorelSpace L := ⟨rfl⟩
  have : BorelSpace R := ⟨rfl⟩
  have : (M 0).Normal := (hM 0).1
  have : (M 1).Normal := (hM 1).1
  letI : MeasurableSpace (L ⧸ M 0) := borel (L ⧸ M 0)
  letI : MeasurableSpace (R ⧸ M 1) := borel (R ⧸ M 1)
  have : BorelSpace (L ⧸ M 0) := ⟨rfl⟩
  have : BorelSpace (R ⧸ M 1) := ⟨rfl⟩
  obtain ⟨μ, hμ, hμ', hμinv⟩ := h3 L (M 0) (hM 0).2.1 (hM 0).2.2.2
  obtain ⟨ν, hν, hν', hνinv⟩ := h3 R (M 1) (hM 1).2.1 (hM 1).2.2.2
  obtain ⟨ψ, hψ, hψEquiv⟩ := h4 G (L × R) K N ((ι 0).prod (ι 1)) hInj hDisc
  obtain ⟨F, hEquiv, hMoments⟩ :=
    h1 G L R ((ι 0).prod (ι 1)) μ ν hμ hμ' hν hν' N K ψ hψ hψEquiv
  have hConst : ∀ p, (F p : Measure K) = (F 1 : Measure K) := by
    intro p
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    obtain ⟨u, hu, hHarm⟩ := hMoments f
    have hInv (n : N) (v : L × R) : u (((ι 0).prod (ι 1)) n * v) = u v := by
      rw [hu, hu]
      have hn : QuotientGroup.mk' N (n : G) = 1 :=
        (QuotientGroup.eq_one_iff (n : G)).mpr n.property
      rw [hEquiv, hn]
      simp only [one_smul]
      change (∫ x, f x ∂Measure.map id (F v : Measure K)) = ∫ x, f x ∂(F v : Measure K)
      rw [Measure.map_id]
    have heq := h2 G L R (ι 0) (ι 1) (hDense 0) (hDense 1) hInj hClosed hDisc hComp
      N (M 0) (M 1) (hM 0).2.2.1 (hM 0).2.2.2 (hM 1).2.2.1 (hM 1).2.2.2
      μ ν hμ hμ' hν hν' hμinv hνinv u hInv hHarm p
    simpa only [hu] using heq
  refine ⟨F 1, fun q => ?_⟩
  obtain ⟨g, rfl⟩ := (QuotientGroup.mk'_surjective N) q
  exact (hEquiv g 1).symm.trans (hConst _)

end OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
