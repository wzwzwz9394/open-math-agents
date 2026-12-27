import OMAReductions.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1

open MeasureTheory Topology
open scoped BoundedContinuousFunction

/-- The lattice factor theorem splits the two projected normal subgroup actions.

Use the equivariant Poisson transform to represent a harmonic function on the product
boundary. The N-invariant functions give a lattice factor since N is normal.
Theorem 5.11 and Corollary 5.10 of Houdayer's Ergodic Theory of Groups notes identify
this factor with a product of two boundary factors. The trivial N action on the product
restricts to the trivial projected N action on each factor. Transport these two
invariances back through the Poisson transform. -/
def H1 : Prop :=
  ∀ (G L R : Type) [Group G] [Countable G] [Group L] [Group R]
    [TopologicalSpace L] [TopologicalSpace R] [IsTopologicalGroup L] [IsTopologicalGroup R]
    [LocallyCompactSpace L] [LocallyCompactSpace R] [SecondCountableTopology L]
    [SecondCountableTopology R] [T2Space L] [T2Space R]
    [MeasurableSpace L] [MeasurableSpace R] [BorelSpace L] [BorelSpace R]
    (l : G →* L) (r : G →* R),
    DenseRange l → DenseRange r → Function.Injective (l.prod r) →
    IsClosed ((l.prod r).range : Set (L × R)) → DiscreteTopology (l.prod r).range →
    CompactSpace ((L × R) ⧸ (l.prod r).range) →
    ∀ (N : Subgroup G) [N.Normal] (μ : ProbabilityMeasure L) (ν : ProbabilityMeasure R),
    (μ : Measure L) ≪ Measure.haar → Measure.haar ≪ (μ : Measure L) →
    (ν : Measure R) ≪ Measure.haar → Measure.haar ≪ (ν : Measure R) →
    ∀ u : L × R →ᵇ ℝ,
      (∀ n : N, ∀ p, u ((l.prod r) n * p) = u p) →
      (∀ p, (∫ z, u (p * z) ∂((μ : Measure L).prod (ν : Measure R))) = u p) →
      (∀ n : N, ∀ p, u ((l n, 1) * p) = u p) ∧
      (∀ n : N, ∀ p, u ((1, r n) * p) = u p)

/-- A harmonic function that factors through a left invariant law is constant. -/
def H2 : Prop :=
  ∀ (A B : Type) [Group A] [Group B] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableMul B] (π : A →* B) (law : Measure A) (v : B → ℝ),
    Measurable π → Measurable v → (law.map π).IsMulLeftInvariant →
    (∀ p, (∫ z, v (π (p * z)) ∂law) = v (π p)) →
    ∀ p, v (π p) = v (π 1)

theorem main : H1 → H2 → OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 G L R gG cG gL gR tL tR tgL tgR lcL lcR scL scR t2L t2R
    mL mR bL bR l r hl hr hi hc hd hco N hn P Q hp hq mP bP mQ bQ
    hP _ hQ _ μ ν hμ hμ' hν hν' hμP hνQ u huN huH
  obtain ⟨hL, hR⟩ := h1 G L R l r hl hr hi hc hd hco N μ ν hμ hμ' hν hν' u huN huH
  have hleft (p : L × R) (x : L) (hx : x ∈ P) : u ((x, 1) * p) = u p := by
    have hclosed : IsClosed {a : L | u ((a, 1) * p) = u p} :=
      isClosed_eq (by fun_prop) continuous_const
    have hsub : l '' (N : Set G) ⊆ {a : L | u ((a, 1) * p) = u p} := by
      rintro a ⟨n, hn', rfl⟩
      exact hL ⟨n, hn'⟩ p
    have hmem : x ∈ closure (l '' (N : Set G)) := by rwa [hP]
    exact closure_minimal hsub hclosed hmem
  have hright (p : L × R) (y : R) (hy : y ∈ Q) : u ((1, y) * p) = u p := by
    have hclosed : IsClosed {b : R | u ((1, b) * p) = u p} :=
      isClosed_eq (by fun_prop) continuous_const
    have hsub : r '' (N : Set G) ⊆ {b : R | u ((1, b) * p) = u p} := by
      rintro b ⟨n, hn', rfl⟩
      exact hR ⟨n, hn'⟩ p
    have hmem : y ∈ closure (r '' (N : Set G)) := by rwa [hQ]
    exact closure_minimal hsub hclosed hmem
  let π : L × R →* (L ⧸ P) × (R ⧸ Q) :=
    (QuotientGroup.mk' P).prodMap (QuotientGroup.mk' Q)
  have hπopen : IsOpenQuotientMap π :=
    QuotientGroup.isOpenQuotientMap_mk.prodMap QuotientGroup.isOpenQuotientMap_mk
  have hπfib (a b : L × R) (hab : π a = π b) : u a = u b := by
    let x := a * b⁻¹
    have hx : π x = 1 := by simp [x, hab]
    have hxL : x.1 ∈ P :=
      (QuotientGroup.eq_one_iff x.1).mp (congrArg Prod.fst hx)
    have hxR : x.2 ∈ Q :=
      (QuotientGroup.eq_one_iff x.2).mp (congrArg Prod.snd hx)
    calc
      u a = u (x * b) := by simp [x, mul_assoc]
      _ = u ((x.1, 1) * ((1, x.2) * b)) := by
        rw [← mul_assoc]
        congr 2 <;> simp
      _ = u b := (hleft _ _ hxL).trans (hright _ _ hxR)
  let v : (L ⧸ P) × (R ⧸ Q) → ℝ := fun q => u (hπopen.surjective q).choose
  have hv (p : L × R) : v (π p) = u p :=
    hπfib _ p (hπopen.surjective (π p)).choose_spec
  have hvcont : Continuous v := hπopen.continuous_comp_iff.mp <| by
    simpa only [Function.comp_def, hv] using u.continuous
  have hπL : Measurable (QuotientGroup.mk' P) := QuotientGroup.continuous_mk.measurable
  have hπR : Measurable (QuotientGroup.mk' Q) := QuotientGroup.continuous_mk.measurable
  have hmap : (((μ : Measure L).prod (ν : Measure R)).map π).IsMulLeftInvariant := by
    change (Measure.map (Prod.map (QuotientGroup.mk' P) (QuotientGroup.mk' Q))
      ((μ : Measure L).prod (ν : Measure R))).IsMulLeftInvariant
    rw [← Measure.map_prod_map (μ : Measure L) (ν : Measure R) hπL hπR]
    haveI : IsProbabilityMeasure ((μ : Measure L).map (QuotientGroup.mk' P)) :=
      Measure.isProbabilityMeasure_map hπL.aemeasurable
    haveI : IsProbabilityMeasure ((ν : Measure R).map (QuotientGroup.mk' Q)) :=
      Measure.isProbabilityMeasure_map hπR.aemeasurable
    infer_instance
  have hvH (p : L × R) :
      (∫ z, v (π (p * z)) ∂((μ : Measure L).prod (ν : Measure R))) = v (π p) := by
    simpa only [hv] using huH p
  simpa only [hv] using
    (h2 (L × R) ((L ⧸ P) × (R ⧸ Q)) π _ v hπopen.continuous.measurable
      hvcont.measurable hmap hvH)

end OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
