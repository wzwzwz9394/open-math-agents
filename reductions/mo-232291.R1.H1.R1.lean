import OMAReductions.R_mo_232291_R1
import Mathlib

namespace OMA.R_mo_232291_R1_H1_R1

open Filter Topology

/-- Renorming step (Lin–Lei–Sheng, `CoolRmal/norm-attainment`, Apache-2.0): any
infinite-dimensional separable reflexive real Banach space with the scalar-plus-compact property,
a scalar trace in the projective tensor product, and equivalent weakly UKK / weak-star UKK norms
admits an equivalent norm where every bounded operator attains its norm. -/
def H1 : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X],
    ¬ FiniteDimensional ℝ X →
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) →
    (∀ T : X →L[ℝ] X, ∃ (c : ℝ) (K : X →L[ℝ] X),
      IsCompactOperator K ∧ T = c • ContinuousLinearMap.id ℝ X + K) →
    (∃ z ∈ (Submodule.span ℝ (Set.range fun p : X × StrongDual ℝ X =>
        p.2.comp (ContinuousLinearMap.apply ℝ X p.1))).topologicalClosure,
      z (ContinuousLinearMap.id ℝ X) = 1 ∧ ∀ K : X →L[ℝ] X, IsCompactOperator K → z K = 0) →
    (∃ ν : Seminorm ℝ X, (∃ C : ℝ, ∀ x, ‖x‖ ≤ ν x ∧ ν x ≤ C * ‖x‖) ∧
      ∀ s > 0, ∃ ρ > 0, ∀ (u : ℕ → X) u₀,
        (∀ f : StrongDual ℝ X, Tendsto (fun n => f (u n)) atTop (𝓝 (f u₀))) →
        (∀ n, ν (u n) ≤ 1) → (∀ n, s ≤ ν (u n - u₀)) → ν u₀ ≤ 1 - ρ) →
    (∃ ν : Seminorm ℝ (StrongDual ℝ X), (∃ C : ℝ, ∀ x, ‖x‖ ≤ ν x ∧ ν x ≤ C * ‖x‖) ∧
      ∀ s > 0, ∃ ρ > 0, ∀ (u : ℕ → StrongDual ℝ X) u₀,
        (∀ x : X, Tendsto (fun n => u n x) atTop (𝓝 (u₀ x))) →
        (∀ n, ν (u n) ≤ 1) → (∀ n, s ≤ ν (u n - u₀)) → ν u₀ ≤ 1 - ρ) →
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : X ≃L[ℝ] Y),
      ∀ T : Y →L[ℝ] Y, ∃ y : Y, ‖y‖ = 1 ∧ ‖T y‖ = ‖T‖

/-- Construction step: given the Walsh row-correlation data and the countable norming reflexivity
criterion, there exists an infinite-dimensional separable real Banach space satisfying the
hypotheses of `H1`. -/
def H2 : Prop :=
  (∃ T:ℕ, ∀ t₀≥T, ∃ (p:∀ t, Fin (8*4^t)→Fin (4^t)→ℝ) (q:∀ t, Fin (8*4^t)→Fin (4^(t+1))→ℝ),
    (∀ t i c, p t i c^2=1/4^t) ∧ (∀ t i c, q t i c^2=1/4^(t+1)) ∧
    (∀ t c c', ∑ i, p t i c*p t i c'=if c=c' then 8 else 0) ∧
    (∀ t c c', ∑ i, q t i c*q t i c'=if c=c' then 2 else 0) ∧
    (∀ t c c', ∑ i, p t i c*q t i c'=0) ∧
    (∀ t≥t₀, ∀ i i', i≠i'→|∑ c, p t i c*p t i' c|≤((4:ℝ)^t)^(-(1/4:ℝ))) ∧
    (∀ t≥t₀, ∀ i i', i≠i'→|∑ c, q t i c*q t i' c|≤((4:ℝ)^(t+1))^(-(1/4:ℝ))) ∧
    (∀ t≥t₀, ∀ i i', |∑ c, p (t+1) i c*q t i' c|≤((4:ℝ)^(t+1))^(-(1/4:ℝ)))) →
  (∀ (X:Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] (V:Set (StrongDual ℝ X)),
    V.Countable → (∀ v∈V, ‖v‖≤1) → (∀ x ε, 0<ε→∃ v∈V, ‖x‖-ε≤‖v x‖) →
    (∀ u:ℕ→StrongDual ℝ X, (∀ n, u n∈V)→∃ (φ:ℕ→ℕ) (f:StrongDual ℝ X), StrictMono φ ∧
      ∀ Φ:StrongDual ℝ (StrongDual ℝ X), Tendsto (fun n=>Φ (u (φ n))) atTop (𝓝 (Φ f))) →
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) →
  ∃ (X:Type) (_:NormedAddCommGroup X) (_:NormedSpace ℝ X),
    CompleteSpace X ∧ TopologicalSpace.SeparableSpace X ∧ ¬FiniteDimensional ℝ X ∧
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) ∧
    (∀ T:X→L[ℝ] X, ∃ (c:ℝ) (K:X→L[ℝ] X), IsCompactOperator K ∧ T=c•ContinuousLinearMap.id ℝ X+K) ∧
    (∃ z∈(Submodule.span ℝ (Set.range fun p:X×StrongDual ℝ X=>
        p.2.comp (ContinuousLinearMap.apply ℝ X p.1))).topologicalClosure,
      z (ContinuousLinearMap.id ℝ X)=1 ∧ ∀ K:X→L[ℝ] X, IsCompactOperator K→z K=0) ∧
    (∃ ν:Seminorm ℝ X, (∃ C:ℝ, ∀ x, ‖x‖≤ν x∧ν x≤C*‖x‖) ∧
      ∀ s>0, ∃ ρ>0, ∀ (u:ℕ→X) u₀, (∀ f:StrongDual ℝ X, Tendsto (fun n=>f (u n)) atTop (𝓝 (f u₀)))→
        (∀ n, ν (u n)≤1)→(∀ n, s≤ν (u n-u₀))→ν u₀≤1-ρ) ∧
    (∃ ν:Seminorm ℝ (StrongDual ℝ X), (∃ C:ℝ, ∀ x, ‖x‖≤ν x∧ν x≤C*‖x‖) ∧
      ∀ s>0, ∃ ρ>0, ∀ (u:ℕ→StrongDual ℝ X) u₀, (∀ x:X, Tendsto (fun n=>u n x) atTop (𝓝 (u₀ x)))→
        (∀ n, ν (u n)≤1)→(∀ n, s≤ν (u n-u₀))→ν u₀≤1-ρ)

/-- Existence of Walsh row-correlation data on all sufficiently high levels. -/
def H3 : Prop :=
  ∃ T : ℕ, ∀ t₀ ≥ T,
    ∃ (p : ∀ t, Fin (8*4^t) → Fin (4^t) → ℝ) (q : ∀ t, Fin (8*4^t) → Fin (4^(t+1)) → ℝ),
    (∀ t i c, p t i c^2 = 1/4^t) ∧ (∀ t i c, q t i c^2 = 1/4^(t+1)) ∧
    (∀ t c c', ∑ i, p t i c * p t i c' = if c = c' then 8 else 0) ∧
    (∀ t c c', ∑ i, q t i c * q t i c' = if c = c' then 2 else 0) ∧
    (∀ t c c', ∑ i, p t i c * q t i c' = 0) ∧
    (∀ t ≥ t₀, ∀ i i', i ≠ i' → |∑ c, p t i c * p t i' c| ≤ ((4:ℝ)^t)^(-(1/4:ℝ))) ∧
    (∀ t ≥ t₀, ∀ i i', i ≠ i' → |∑ c, q t i c * q t i' c| ≤ ((4:ℝ)^(t+1))^(-(1/4:ℝ))) ∧
    (∀ t ≥ t₀, ∀ i i', |∑ c, p (t+1) i c * q t i' c| ≤ ((4:ℝ)^(t+1))^(-(1/4:ℝ)))

/-- Reflexivity criterion: a separable real Banach space normed by a countable set of norm-at-most-
one functionals whose sequences have weakly convergent subsequences in the dual is reflexive. -/
def H4 : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] (V : Set (StrongDual ℝ X)),
    V.Countable → (∀ v ∈ V, ‖v‖ ≤ 1) → (∀ x ε, 0 < ε → ∃ v ∈ V, ‖x‖ - ε ≤ ‖v x‖) →
    (∀ u : ℕ → StrongDual ℝ X, (∀ n, u n ∈ V) →
      ∃ (φ : ℕ → ℕ) (f : StrongDual ℝ X), StrictMono φ ∧
      ∀ Φ : StrongDual ℝ (StrongDual ℝ X), Tendsto (fun n => Φ (u (φ n))) atTop (𝓝 (Φ f))) →
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_232291_R1.H1 := by
  intro h1 h2 h3 h4
  obtain ⟨X, normX, spaceX, hcompX, hsepX, hinfX, hrefl, hsc, htr, huk1, huk2⟩ := h2 h3 h4
  let : NormedAddCommGroup X := normX
  let : NormedSpace ℝ X := spaceX
  have : CompleteSpace X := hcompX
  have : TopologicalSpace.SeparableSpace X := hsepX
  obtain ⟨Y, normY, spaceY, e, hY⟩ := h1 X hinfX hrefl hsc htr huk1 huk2
  let : NormedAddCommGroup Y := normY
  let : NormedSpace ℝ Y := spaceY
  have hcompY : CompleteSpace Y := by
    refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
    have hcu : CauchySeq (fun n => e.symm (u n)) :=
      e.symm.lipschitz.uniformContinuous.comp_cauchySeq hu
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcu
    refine ⟨e x, ?_⟩
    have := (e.continuous.tendsto x).comp hx
    simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using this
  have hinfY : ¬ FiniteDimensional ℝ Y := fun h => by
    have := h
    exact hinfX e.symm.toLinearEquiv.finiteDimensional
  obtain ⟨u, hu, _⟩ := hY 0
  have : Nontrivial Y := ⟨⟨u, 0, fun h => by simp [h] at hu⟩⟩
  refine Or.inl ⟨Y, normY, spaceY, hcompY, hinfY, ?_, fun T _ => ?_⟩
  · exact OMA.R_mo_232291_R1.scalar_attainment_of_endomorphisms hY
  · obtain ⟨y, hy, he⟩ := hY T
    exact OMA.R_mo_232291_R1.normingFunctional_of_attains T hy he

end OMA.R_mo_232291_R1_H1_R1
