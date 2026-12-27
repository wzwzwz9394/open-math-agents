import OMAReductions.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1
import Mathlib

/-!
Reduction of the free compression and Hankel form lemma to four parts (Section 5 of the preprint
`Kadison's similarity theorem through uniform derivation estimates`, OpenAI, 23 September 2026).

`main` takes trigonometric polynomials `f_n` that approximate the centered indicator function of an arc,
bounds the corner elements `e f_n(d s) e`, computes their entries and passes to a weak limit.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1

open scoped InnerProductSpace ComplexOrder BigOperators
open Complex ContinuousLinearMap

/-- A projection of trace `1 / N` in `D` lies under a projection of trace `1 / 2`; `d` is the symmetry of
that projection. -/
def H1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (L D A : StarSubalgebra ℂ (E →L[ℂ] E)) (F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E)
    (N : ℕ) (e : E →L[ℂ] E),
    ‖Ω‖ = 1 → (∀ x ∈ L, ∀ y ∈ L, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) →
    Dense {ξ : E | ∃ x ∈ L, ξ = x Ω} →
    Set.centralizer (Set.centralizer ((D : Set (E →L[ℂ] E)) ∪ A)) = L →
    Monotone F → (∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) →
    Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = D →
    Set.centralizer (Set.centralizer (A : Set (E →L[ℂ] E))) = A →
    (∀ l : List (Bool × (E →L[ℂ] E)), l ≠ [] → l.IsChain (fun a b => a.1 ≠ b.1) →
      (∀ a ∈ l, (a.1 = true → a.2 ∈ D) ∧ (a.1 = false → a.2 ∈ A) ∧ ⟪a.2 Ω, Ω⟫_ℂ = 0) →
      ⟪(l.map Prod.snd).prod Ω, Ω⟫_ℂ = 0) →
    2 ≤ N → e ∈ D → IsStarProjection e → ⟪e Ω, Ω⟫_ℂ = 1 / (N : ℂ) →
    ∃ d ∈ D, star d = d ∧ d * d = 1 ∧ ⟪d Ω, Ω⟫_ℂ = 0 ∧ d * e = e

/-- Free compression: norm bound for `e f(d s) e` with `f` an even real trigonometric polynomial without
constant term, by the sup norm and the `L^2` norm of `f`. -/
def H2 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (L D A : StarSubalgebra ℂ (E →L[ℂ] E)) (F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E)
    (N : ℕ) (e s d : E →L[ℂ] E),
    ‖Ω‖ = 1 → (∀ x ∈ L, ∀ y ∈ L, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) →
    Dense {ξ : E | ∃ x ∈ L, ξ = x Ω} →
    Set.centralizer (Set.centralizer ((D : Set (E →L[ℂ] E)) ∪ A)) = L →
    Monotone F → (∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) →
    Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = D →
    Set.centralizer (Set.centralizer (A : Set (E →L[ℂ] E))) = A →
    (∀ l : List (Bool × (E →L[ℂ] E)), l ≠ [] → l.IsChain (fun a b => a.1 ≠ b.1) →
      (∀ a ∈ l, (a.1 = true → a.2 ∈ D) ∧ (a.1 = false → a.2 ∈ A) ∧ ⟪a.2 Ω, Ω⟫_ℂ = 0) →
      ⟪(l.map Prod.snd).prod Ω, Ω⟫_ℂ = 0) →
    2 ≤ N → e ∈ D → IsStarProjection e → ⟪e Ω, Ω⟫_ℂ = 1 / (N : ℂ) →
    s ∈ A → star s = s → s * s = 1 → ⟪s Ω, Ω⟫_ℂ = 0 →
    d ∈ D → star d = d → d * d = 1 → ⟪d Ω, Ω⟫_ℂ = 0 → d * e = e →
    ∀ (m : ℕ) (c : ℕ → ℝ) (B : ℝ),
      (∀ θ : ℝ, |∑ l ∈ Finset.range m, 2 * c l * Real.cos (((l : ℝ) + 1) * θ)| ≤ B) →
      ‖∑ l ∈ Finset.range m, ((2 * c l : ℝ) : ℂ) • (e * (d * s) ^ (l + 1) * e)‖ ≤
        2 * Real.sqrt (2 / N) * Real.sqrt (∑ l ∈ Finset.range m, 2 * c l ^ 2) + 2 / N * B

/-- Matrix entries of `e (d s)^(l+1) e` on the words `e (s d)^k`, and orthogonality of those words. -/
def H3 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (L D A : StarSubalgebra ℂ (E →L[ℂ] E)) (F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E)
    (N : ℕ) (e s d : E →L[ℂ] E),
    ‖Ω‖ = 1 → (∀ x ∈ L, ∀ y ∈ L, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) →
    Dense {ξ : E | ∃ x ∈ L, ξ = x Ω} →
    Set.centralizer (Set.centralizer ((D : Set (E →L[ℂ] E)) ∪ A)) = L →
    Monotone F → (∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) →
    Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = D →
    Set.centralizer (Set.centralizer (A : Set (E →L[ℂ] E))) = A →
    (∀ l : List (Bool × (E →L[ℂ] E)), l ≠ [] → l.IsChain (fun a b => a.1 ≠ b.1) →
      (∀ a ∈ l, (a.1 = true → a.2 ∈ D) ∧ (a.1 = false → a.2 ∈ A) ∧ ⟪a.2 Ω, Ω⟫_ℂ = 0) →
      ⟪(l.map Prod.snd).prod Ω, Ω⟫_ℂ = 0) →
    2 ≤ N → e ∈ D → IsStarProjection e → ⟪e Ω, Ω⟫_ℂ = 1 / (N : ℂ) →
    s ∈ A → star s = s → s * s = 1 → ⟪s Ω, Ω⟫_ℂ = 0 →
    d ∈ D → star d = d → d * d = 1 → ⟪d Ω, Ω⟫_ℂ = 0 → d * e = e →
    (∀ a ∈ A, ‖(∑ k ∈ Finset.range N, e * (s * d) ^ k) (a Ω)‖ ≤ ‖a Ω‖) ∧
      ∀ (l j k : ℕ), ∀ a ∈ A, ∀ b ∈ A,
        ⟪(e * (d * s) ^ (l + 1) * e) ((e * (s * d) ^ k) (a Ω)), (e * (s * d) ^ j) (b Ω)⟫_ℂ =
          1 / (N : ℂ) ^ 2 * ((if j = k + (l + 1) ∨ k = j + (l + 1) then 1 else 0) * ⟪a Ω, b Ω⟫_ℂ +
            (if l = j + k then 1 else 0) * ⟪(s * a) Ω, b Ω⟫_ℂ)

/-- Fejer means of the centered indicator function of the arc `|α| ≤ 1 / (2 N)`. -/
def H4 : Prop :=
  ∀ (N : ℕ), 2 ≤ N → ∀ (M : ℕ) (ε : ℝ), 0 < ε → ∃ (m : ℕ) (c : ℕ → ℝ), M ≤ m ∧
    (∀ θ : ℝ, |∑ l ∈ Finset.range m, 2 * c l * Real.cos (((l : ℝ) + 1) * θ)| ≤ 1) ∧
    ∑ l ∈ Finset.range m, 2 * c l ^ 2 ≤ 2 / (N : ℝ) ∧
    ∀ l < M, |c l - Real.sin (((l : ℝ) + 1) / (2 * N)) / (Real.pi * ((l : ℝ) + 1))| ≤ ε

section Helpers

noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isCompact_closedBall_wot (T : H →L[ℂ] H) {r : ℝ} (hr : 0 ≤ r) :
    IsCompact (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall T r : Set (H →WOT[ℂ] H)) := by
  have hshift : (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall T r : Set (H →WOT[ℂ] H)) =
      (fun A : H →WOT[ℂ] H => ContinuousLinearMapWOT.ofCLM T + A) ''
        (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall (0 : H →L[ℂ] H) r) := by
    ext A
    simp only [Set.mem_image, Metric.mem_closedBall, dist_eq_norm, sub_zero]
    constructor
    · rintro ⟨X, hX, rfl⟩
      refine ⟨ContinuousLinearMapWOT.ofCLM (X - T), ⟨X - T, hX, rfl⟩, ?_⟩
      apply ContinuousLinearMapWOT.toCLM_injective
      change T + (X - T) = X
      abel
    · rintro ⟨_, ⟨Z, hZ, rfl⟩, rfl⟩
      refine ⟨T + Z, ?_, ?_⟩
      · simpa using hZ
      · rfl
  rw [hshift]
  apply IsCompact.image _ (continuous_const.add continuous_id)
  set K : Set (H →WOT[ℂ] H) := ContinuousLinearMapWOT.ofCLM '' Metric.closedBall (0 : H →L[ℂ] H) r
  set ind := ContinuousLinearMapWOT.inducingFn (RingHom.id ℂ) H H
  rw [(ContinuousLinearMapWOT.isInducing_inducingFn (σ := RingHom.id ℂ) (E := H) (F := H)).isCompact_iff]
  set B : Set ((H × StrongDual ℂ H) → ℂ) :=
    Set.univ.pi (fun p => Metric.closedBall (0 : ℂ) (r * ‖p.1‖ * ‖p.2‖))
  have hB_cpct : IsCompact B := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hsub : ind '' K ⊆ B := by
    rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩ p _
    simp only [Metric.mem_closedBall, dist_zero_right] at hA ⊢
    change ‖p.2 (A p.1)‖ ≤ r * ‖p.1‖ * ‖p.2‖
    calc ‖p.2 (A p.1)‖ ≤ ‖p.2‖ * ‖A p.1‖ := p.2.le_opNorm _
      _ ≤ ‖p.2‖ * (‖A‖ * ‖p.1‖) := mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
      _ ≤ ‖p.2‖ * (r * ‖p.1‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA (norm_nonneg _)) (norm_nonneg _)
      _ = r * ‖p.1‖ * ‖p.2‖ := by ring
  have hclosed : IsClosed (ind '' K) := by
    rw [← closure_subset_iff_isClosed]
    intro φ hφ
    have hpt : ∀ (F : ((H × StrongDual ℂ H) → ℂ) → ℂ), Continuous F →
        (∀ A : H →L[ℂ] H, ‖A‖ ≤ r → F (ind (ContinuousLinearMapWOT.ofCLM A)) = 0) →
        F φ = 0 := by
      intro F hF hzero
      have hmem : φ ∈ closure (F ⁻¹' {0}) := by
        apply closure_mono _ hφ
        rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
        simp only [Metric.mem_closedBall, dist_zero_right] at hA
        exact hzero A hA
      have hcl : IsClosed (F ⁻¹' {0}) := isClosed_singleton.preimage hF
      rw [hcl.closure_eq] at hmem
      exact hmem
    have hbound : ∀ x y, ‖φ (x, y)‖ ≤ r * ‖x‖ * ‖y‖ := by
      intro x y
      have hcl : IsClosed {ψ : (H × StrongDual ℂ H) → ℂ | ‖ψ (x, y)‖ ≤ r * ‖x‖ * ‖y‖} :=
        isClosed_le (continuous_norm.comp (continuous_apply (x, y))) continuous_const
      have hmem : φ ∈ closure {ψ : (H × StrongDual ℂ H) → ℂ | ‖ψ (x, y)‖ ≤ r * ‖x‖ * ‖y‖} := by
        apply closure_mono _ hφ
        rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
        have hb := hsub ⟨ContinuousLinearMapWOT.ofCLM A, ⟨A, hA, rfl⟩, rfl⟩ (x, y) trivial
        simpa [Metric.mem_closedBall, dist_zero_right] using hb
      rw [hcl.closure_eq] at hmem
      exact hmem
    have hadd_x : ∀ x₁ x₂ y, φ (x₁ + x₂, y) = φ (x₁, y) + φ (x₂, y) := fun x₁ x₂ y =>
      sub_eq_zero.mp <| hpt (fun ψ => ψ (x₁ + x₂, y) - (ψ (x₁, y) + ψ (x₂, y)))
        ((continuous_apply _).sub ((continuous_apply _).add (continuous_apply _)))
        (fun A _ => by simp [ind, ContinuousLinearMapWOT.inducingFn, map_add])
    have hsmul_x : ∀ (c : ℂ) x y, φ (c • x, y) = c * φ (x, y) := fun c x y =>
      sub_eq_zero.mp <| hpt (fun ψ => ψ (c • x, y) - c * ψ (x, y))
        ((continuous_apply _).sub (continuous_const.mul (continuous_apply _)))
        (fun A _ => by simp [ind, ContinuousLinearMapWOT.inducingFn, map_smul])
    have hadd_y : ∀ x y₁ y₂, φ (x, y₁ + y₂) = φ (x, y₁) + φ (x, y₂) := fun x y₁ y₂ =>
      sub_eq_zero.mp <| hpt (fun ψ => ψ (x, y₁ + y₂) - (ψ (x, y₁) + ψ (x, y₂)))
        ((continuous_apply _).sub ((continuous_apply _).add (continuous_apply _)))
        (fun A _ => by simp [ind, ContinuousLinearMapWOT.inducingFn])
    have hsmul_y : ∀ (c : ℂ) x y, φ (x, c • y) = c * φ (x, y) := fun c x y =>
      sub_eq_zero.mp <| hpt (fun ψ => ψ (x, c • y) - c * ψ (x, y))
        ((continuous_apply _).sub (continuous_const.mul (continuous_apply _)))
        (fun A _ => by simp [ind, ContinuousLinearMapWOT.inducingFn])
    let lfun : H → StrongDual ℂ H := fun x =>
      LinearMap.mkContinuous
        { toFun := fun z => star (φ (x, innerSL ℂ z))
          map_add' := fun z₁ z₂ => by simp [map_add, hadd_y]
          map_smul' := fun c z => by
            simp only [map_smulₛₗ, RingHom.id_apply, starRingEnd_apply, hsmul_y, star_mul',
              star_star, smul_eq_mul] }
        (r * ‖x‖)
        (fun z => by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_star]
          have := hbound x (innerSL ℂ z)
          rwa [innerSL_apply_norm] at this)
    let Af : H → H := fun x => (InnerProductSpace.toDual ℂ H).symm (lfun x)
    have hAf_inner : ∀ x z : H, ⟪z, Af x⟫_ℂ = φ (x, innerSL ℂ z) := by
      intro x z
      have h1 : ⟪Af x, z⟫_ℂ = lfun x z := InnerProductSpace.toDual_symm_apply
      have h2 : ⟪z, Af x⟫_ℂ = star (⟪Af x, z⟫_ℂ) := (inner_conj_symm z (Af x)).symm
      rw [h2, h1]
      change star (star (φ (x, innerSL ℂ z))) = φ (x, innerSL ℂ z)
      exact star_star _
    let A : H →L[ℂ] H := LinearMap.mkContinuous
      { toFun := Af
        map_add' := fun x₁ x₂ => by
          apply ext_inner_left ℂ
          intro z
          rw [inner_add_right, hAf_inner, hAf_inner, hAf_inner, hadd_x]
        map_smul' := fun c x => by
          apply ext_inner_left ℂ
          intro z
          rw [inner_smul_right, hAf_inner, hAf_inner, hsmul_x]; rfl }
      r
      (fun x => by
        change ‖Af x‖ ≤ r * ‖x‖
        have h1 : ‖Af x‖ = ‖lfun x‖ := (InnerProductSpace.toDual ℂ H).symm.norm_map _
        rw [h1]
        exact LinearMap.mkContinuous_norm_le _ (mul_nonneg hr (norm_nonneg x)) _)
    have hAn : ‖A‖ ≤ r := LinearMap.mkContinuous_norm_le _ hr _
    refine ⟨ContinuousLinearMapWOT.ofCLM A, ⟨A, by simpa [Metric.mem_closedBall] using hAn, rfl⟩, ?_⟩
    funext ⟨x, y⟩
    set z : H := (InnerProductSpace.toDual ℂ H).symm y
    have hy_eq : y = innerSL ℂ z := by
      ext w
      change y w = ⟪z, w⟫_ℂ
      exact (InnerProductSpace.toDual_symm_apply).symm
    rw [hy_eq]
    exact hAf_inner x z
  exact hB_cpct.of_isClosed_subset hclosed hsub

private lemma exists_weak_limit (h : ℕ → H →L[ℂ] H) {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ‖h n‖ ≤ r) :
    ∃ K : H →L[ℂ] H, ‖K‖ ≤ r ∧ ∀ ξ η, Filter.Tendsto (fun n => ⟪h n ξ, η⟫_ℂ)
      (Filter.hyperfilter ℕ : Filter ℕ) (nhds ⟪K ξ, η⟫_ℂ) := by
  have hc := isCompact_closedBall_wot (0 : H →L[ℂ] H) hr
  obtain ⟨_, ⟨K, hK, rfl⟩, hle⟩ := hc.ultrafilter_le_nhds
    ((Filter.hyperfilter ℕ).map fun n => ContinuousLinearMapWOT.ofCLM (h n)) (by
      rw [Filter.le_principal_iff]
      refine Filter.mem_map.mpr (Filter.univ_mem' fun n => ?_)
      exact ⟨h n, by simpa [Metric.mem_closedBall] using hb n, rfl⟩)
  refine ⟨K, by simpa [Metric.mem_closedBall] using hK, fun ξ η => ?_⟩
  have h1 : Filter.Tendsto (fun n => ContinuousLinearMapWOT.ofCLM (h n))
      (Filter.hyperfilter ℕ : Filter ℕ) (nhds (ContinuousLinearMapWOT.ofCLM K)) := hle
  have h2 := ((ContinuousLinearMapWOT.continuous_dual_apply ξ (innerSL ℂ η)).tendsto
    (ContinuousLinearMapWOT.ofCLM K)).comp h1
  have h3 := (Complex.continuous_conj.tendsto _).comp h2
  have e1 : ∀ T : H →L[ℂ] H, (starRingEnd ℂ) ⟪η, T ξ⟫_ℂ = ⟪T ξ, η⟫_ℂ := fun T => inner_conj_symm _ _
  have e2 : (fun n => ⟪h n ξ, η⟫_ℂ) = fun n => (starRingEnd ℂ) ⟪η, h n ξ⟫_ℂ := by
    funext n; exact (e1 _).symm
  rw [e2, ← e1 K]
  exact h3

private lemma limit_identity {h : ℕ → H →L[ℂ] H} {K : H →L[ℂ] H}
    (hK : ∀ ξ η, Filter.Tendsto (fun n => ⟪h n ξ, η⟫_ℂ)
      (Filter.hyperfilter ℕ : Filter ℕ) (nhds ⟪K ξ, η⟫_ℂ))
    (P Q P' Q' : H →L[ℂ] H) (hn : ∀ n, P * h n * Q = P' * h n * Q') : P * K * Q = P' * K * Q' := by
  ext ξ
  refine ext_inner_right ℂ fun η => ?_
  have e : ∀ P Q T : H →L[ℂ] H, ⟪(P * T * Q) ξ, η⟫_ℂ = ⟪T (Q ξ), (star P) η⟫_ℂ := by
    intro P Q T
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]; rfl
  rw [e, e]
  have h1 := hK (Q ξ) ((star P) η)
  have h2 := hK (Q' ξ) ((star P') η)
  have h3 : (fun n => ⟪h n (Q ξ), (star P) η⟫_ℂ) = fun n => ⟪h n (Q' ξ), (star P') η⟫_ℂ := by
    funext n; rw [← e, ← e, hn]
  rw [h3] at h1
  exact tendsto_nhds_unique h1 h2

private lemma sum_pick (m : ℕ) (c : ℕ → ℝ) (p : ℕ) (hp : p < m) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ l, P l ↔ l = p) (z : ℂ) :
    ∑ l ∈ Finset.range m, ((2 * c l : ℝ) : ℂ) * ((if P l then 1 else 0) * z) =
      ((2 * c p : ℝ) : ℂ) * z := by
  rw [Finset.sum_eq_single p]
  · rw [if_pos ((hP p).mpr rfl), one_mul]
  · intro l _ hl
    rw [if_neg fun h => hl ((hP l).mp h)]; simp
  · intro h; exact absurd (Finset.mem_range.mpr hp) h

end

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4
  unfold OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1.H4
  intro E _ _ _ L D A F Ω N e s hΩ htr hcyc hL hF hFm hD hA hfree hN heD hep heτ hsA hss hs2 hs0
  obtain ⟨d, hdD, hds, hd2, hd0, hde⟩ :=
    h1 E L D A F Ω N e hΩ htr hcyc hL hF hFm hD hA hfree hN heD hep heτ
  obtain ⟨g1, g2⟩ := h3 E L D A F Ω N e s d hΩ htr hcyc hL hF hFm hD hA hfree hN heD hep heτ
    hsA hss hs2 hs0 hdD hds hd2 hd0 hde
  have hnorm := h2 E L D A F Ω N e s d hΩ htr hcyc hL hF hFm hD hA hfree hN heD hep heτ
    hsA hss hs2 hs0 hdD hds hd2 hd0 hde
  refine ⟨d, hdD, hds, hd2, hd0, hde, g1, ?_⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  choose m c hm hsup hl2 hcf using fun n : ℕ => h4 N hN n (1 / ((n : ℝ) + 1)) (by positivity)
  set h : ℕ → E →L[ℂ] E := fun n =>
    ∑ l ∈ Finset.range (m n), ((2 * c n l : ℝ) : ℂ) • (e * (d * s) ^ (l + 1) * e) with hh
  have hee : e * e = e := hep.isIdempotentElem.eq
  have hb : ∀ n, ‖h n‖ ≤ 6 / (N : ℝ) := by
    intro n
    refine (hnorm (m n) (c n) 1 (hsup n)).trans ?_
    have h5 : Real.sqrt (∑ l ∈ Finset.range (m n), 2 * c n l ^ 2) ≤ Real.sqrt (2 / N) :=
      Real.sqrt_le_sqrt (hl2 n)
    have h6 : Real.sqrt (2 / (N : ℝ)) * Real.sqrt (2 / N) = 2 / N :=
      Real.mul_self_sqrt (by positivity)
    calc _ ≤ 2 * Real.sqrt (2 / (N : ℝ)) * Real.sqrt (2 / N) + 2 / N * 1 := by gcongr
      _ = 2 * (2 / (N : ℝ)) + 2 / N * 1 := by rw [mul_assoc, h6]
      _ = _ := by ring
  obtain ⟨K, hKn, hK⟩ := exists_weak_limit h (by positivity : 0 ≤ 6 / (N : ℝ)) hb
  have hsub : ((D : Set (E →L[ℂ] E)) ∪ A) ⊆ L := by
    rw [← hL]; exact Set.subset_centralizer_centralizer
  have heL : e ∈ L := hsub (Or.inl heD)
  have hhL : ∀ n, h n ∈ L := by
    intro n
    refine sum_mem fun l _ => L.smul_mem ?_ _
    exact mul_mem (mul_mem heL (pow_mem (mul_mem (hsub (Or.inl hdD)) (hsub (Or.inr hsA))) _)) heL
  have hKL : K ∈ L := by
    rw [← SetLike.mem_coe, ← hL]
    intro g hg
    have h5 := limit_identity hK g 1 1 g fun n => by
      rw [mul_one, one_mul]
      have h6 : h n ∈ Set.centralizer (Set.centralizer ((D : Set (E →L[ℂ] E)) ∪ A)) := by
        rw [hL]; exact hhL n
      exact h6 g hg
    rwa [mul_one, one_mul] at h5
  have heh : ∀ n, e * h n = h n := by
    intro n
    rw [hh, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, hee]
  have hhe : ∀ n, h n * e = h n := by
    intro n
    rw [hh, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_mul_assoc, mul_assoc, hee]
  refine ⟨K, hKL, ?_, ?_, hKn, ?_⟩
  · have h5 := limit_identity hK e 1 1 1 fun n => by rw [heh, one_mul]
    rwa [mul_one, one_mul, mul_one] at h5
  · have h5 := limit_identity hK 1 e 1 1 fun n => by rw [one_mul, hhe, mul_one]
    rwa [one_mul, mul_one] at h5
  intro j k a ha b hb'
  -- convergence of the coefficients
  set γ : ℕ → ℝ := fun l => Real.sin (((l : ℝ) + 1) / (2 * N)) / (Real.pi * ((l : ℝ) + 1)) with hγ
  have hU : (Filter.hyperfilter ℕ : Filter ℕ) ≤ Filter.atTop := Nat.hyperfilter_le_atTop
  have hcl : ∀ l, Filter.Tendsto (fun n => c n l) (Filter.hyperfilter ℕ : Filter ℕ) (nhds (γ l)) := by
    intro l
    refine Filter.Tendsto.mono_left ?_ hU
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun n => norm_nonneg _) ?_
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    filter_upwards [Filter.eventually_gt_atTop l] with n hn
    exact hcf n l hn
  set α := ⟪a Ω, b Ω⟫_ℂ with hα
  set β := ⟪(s * a) Ω, b Ω⟫_ℂ with hβ
  set X : E := (e * (s * d) ^ k) (a Ω) with hX
  set Z : E := (e * (s * d) ^ j) (b Ω) with hZ
  have hform : ∀ n, ⟪h n X, Z⟫_ℂ = 1 / (N : ℂ) ^ 2 *
      (∑ l ∈ Finset.range (m n), ((2 * c n l : ℝ) : ℂ) *
          ((if j = k + (l + 1) ∨ k = j + (l + 1) then 1 else 0) * α) +
        ∑ l ∈ Finset.range (m n), ((2 * c n l : ℝ) : ℂ) * ((if l = j + k then 1 else 0) * β)) := by
    intro n
    rw [hh, ContinuousLinearMap.sum_apply, sum_inner, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ContinuousLinearMap.smul_apply, inner_smul_left, Complex.conj_ofReal, hX, hZ,
      g2 l j k a ha b hb']
    ring
  have hsecond : ∀ n, j + k < n → ∑ l ∈ Finset.range (m n), ((2 * c n l : ℝ) : ℂ) *
      ((if l = j + k then 1 else 0) * β) = ((2 * c n (j + k) : ℝ) : ℂ) * β := fun n hn =>
    sum_pick (m n) (c n) (j + k) (lt_of_lt_of_le hn (hm n)) (fun l => l = j + k) (fun l => Iff.rfl) β
  have hlimc : ∀ (l : ℕ) (z : ℂ), Filter.Tendsto (fun n => ((2 * c n l : ℝ) : ℂ) * z)
      (Filter.hyperfilter ℕ : Filter ℕ) (nhds (((2 * γ l : ℝ) : ℂ) * z)) := by
    intro l z
    exact ((Complex.continuous_ofReal.tendsto _).comp ((hcl l).const_mul 2)).mul_const z
  -- the first sum
  obtain ⟨G, hG, hfirst⟩ : ∃ G : ℝ,
      G = Real.sin (((j : ℝ) - k) / (2 * N)) / (Real.pi * ((j : ℝ) - k)) ∧
      Filter.Tendsto (fun n => ∑ l ∈ Finset.range (m n), ((2 * c n l : ℝ) : ℂ) *
          ((if j = k + (l + 1) ∨ k = j + (l + 1) then 1 else 0) * α))
        (Filter.hyperfilter ℕ : Filter ℕ) (nhds (((2 * G : ℝ) : ℂ) * α)) := by
    have hev : ∀ p : ℕ, p ≤ j + k → (∀ l, (j = k + (l + 1) ∨ k = j + (l + 1)) ↔ l = p) →
        Filter.Tendsto (fun n => ∑ l ∈ Finset.range (m n), ((2 * c n l : ℝ) : ℂ) *
          ((if j = k + (l + 1) ∨ k = j + (l + 1) then 1 else 0) * α))
        (Filter.hyperfilter ℕ : Filter ℕ) (nhds (((2 * γ p : ℝ) : ℂ) * α)) := by
      intro p hp hP
      refine (hlimc p α).congr' (Filter.Eventually.filter_mono hU ?_)
      filter_upwards [Filter.eventually_gt_atTop (j + k)] with n hn
      exact (sum_pick (m n) (c n) p (by have := hm n; omega) _ hP α).symm
    rcases lt_trichotomy j k with hjk | hjk | hjk
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt hjk
      refine ⟨γ p, ?_, hev p (by omega) fun l => by omega⟩
      have e1 : ((j : ℝ) - ((j + p + 1 : ℕ) : ℝ)) = -((p : ℝ) + 1) := by push_cast; ring
      rw [e1, neg_div, Real.sin_neg, mul_neg, neg_div_neg_eq]
    · refine ⟨0, by rw [hjk]; simp, ?_⟩
      have e1 : ∀ n, ∑ l ∈ Finset.range (m n), ((2 * c n l : ℝ) : ℂ) *
          ((if j = k + (l + 1) ∨ k = j + (l + 1) then 1 else 0) * α) = 0 := by
        intro n
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [if_neg (by omega)]; simp
      simp_rw [e1]
      simp
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt hjk
      refine ⟨γ p, ?_, hev p (by omega) fun l => by omega⟩
      have e1 : (((k + p + 1 : ℕ) : ℝ) - (k : ℝ)) = (p : ℝ) + 1 := by push_cast; ring
      rw [e1]
  have hsec : Filter.Tendsto (fun n => ∑ l ∈ Finset.range (m n), ((2 * c n l : ℝ) : ℂ) *
      ((if l = j + k then 1 else 0) * β)) (Filter.hyperfilter ℕ : Filter ℕ)
      (nhds (((2 * γ (j + k) : ℝ) : ℂ) * β)) := by
    refine (hlimc (j + k) β).congr' (Filter.Eventually.filter_mono hU ?_)
    filter_upwards [Filter.eventually_gt_atTop (j + k)] with n hn
    exact (hsecond n hn).symm
  have hlim := (hfirst.add hsec).const_mul (1 / (N : ℂ) ^ 2)
  have huniq := tendsto_nhds_unique (hK X Z) (hlim.congr fun n => (hform n).symm)
  change ⟪K X, Z⟫_ℂ = _
  rw [huniq, ← hG]
  have e3 : Real.sin (((j : ℝ) + k + 1) / (2 * N)) / (Real.pi * ((j : ℝ) + k + 1)) = γ (j + k) := by
    rw [hγ]; push_cast; rfl
  rw [e3]
  push_cast
  ring

end OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1
