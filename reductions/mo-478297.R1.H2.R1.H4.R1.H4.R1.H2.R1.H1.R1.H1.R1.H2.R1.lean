import OMAReductions.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1

open scoped InnerProductSpace Topology ComplexOrder
open ContinuousLinearMap Filter

private def PreservesProjectionLimits {A : Type*} [Mul A] [Star A] (φ : A → ℂ) : Prop :=
  ∀ (p : ℕ → A) (q : A), (∀ n, IsStarProjection (p n)) → IsStarProjection q →
    (∀ m n, m ≤ n → p m * p n = p m) →
    (∀ n, p n * q = p n) →
    (∀ r, IsStarProjection r → (∀ n, p n * r = p n) → q * r = q) →
    Tendsto (fun n => φ (p n)) atTop (𝓝 (φ q))

def H1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P : StarSubalgebra ℂ (E →L[ℂ] E)),
    Set.centralizer (Set.centralizer (P : Set (E →L[ℂ] E))) = P →
    ∀ v : E, PreservesProjectionLimits (fun a : P => ⟪v, (a : E →L[ℂ] E) v⟫_ℂ)

-- Approximation of a positive functional by increasing bounded tracial densities.
def H2 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E],
    letI : PartialOrder (E →L[ℂ] E) := CStarAlgebra.spectralOrder _
    ∀ (P : StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E),
    Set.centralizer (Set.centralizer (P : Set (E →L[ℂ] E))) = P →
    ‖Ω‖ = 1 →
    (∀ x ∈ P, ∀ y ∈ P, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) →
    Dense {ξ : E | ∃ x ∈ P, ξ = x Ω} →
    ∀ φ : P →ₗ[ℂ] ℂ, (∀ a : P, 0 ≤ φ (star a * a)) →
      PreservesProjectionLimits φ →
      ∃ d : ℕ → P,
        (∀ n, (0 : E →L[ℂ] E) ≤ (d n : E →L[ℂ] E)) ∧
        Monotone (fun n => (d n : E →L[ℂ] E)) ∧
        ∀ a : P, Tendsto (fun n => ⟪Ω, ((a * d n : P) : E →L[ℂ] E) Ω⟫_ℂ)
          atTop (𝓝 (φ a))

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private theorem transfer_projection_limits {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {P : StarSubalgebra ℂ (E →L[ℂ] E)} {Q : StarSubalgebra ℂ (F →L[ℂ] F)}
    (e : P ≃⋆ₐ[ℂ] Q) {φ : P → ℂ} (hφ : PreservesProjectionLimits φ) :
    PreservesProjectionLimits (fun a => φ (e.symm a)) := by
  intro p q hp hq hmon hupper hleast
  refine hφ (fun n => e.symm (p n)) (e.symm q)
    (fun n => (hp n).map e.symm) (hq.map e.symm) ?_ ?_ ?_
  · intro m n hmn
    rw [← map_mul, hmon m n hmn]
  · intro n
    rw [← map_mul, hupper n]
  · intro r hr hpr
    apply e.injective
    change e (e.symm q * r) = e (e.symm q)
    rw [map_mul, e.apply_symm_apply]
    apply hleast (e r) (hr.map e)
    intro n
    have hn := congrArg (fun x => e x) (hpr n)
    change e (e.symm (p n) * r) = e (e.symm (p n)) at hn
    rwa [map_mul, e.apply_symm_apply] at hn

private theorem state_limit {P : StarSubalgebra ℂ (E →L[ℂ] E)} (Ω : E)
    (hclosed : IsClosed (P : Set (E →L[ℂ] E)))
    (htrace : ∀ x ∈ P, ∀ y ∈ P, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (b : ℕ → P) (φ : P → ℂ)
    (hlim : ∀ a : P, Tendsto (fun n => ⟪(b n : E →L[ℂ] E) Ω, (a : E →L[ℂ] E)
      ((b n : E →L[ℂ] E) Ω)⟫_ℂ) atTop (𝓝 (φ a))) :
    letI : PartialOrder (E →L[ℂ] E) := CStarAlgebra.spectralOrder _
    (∀ n, (0 : E →L[ℂ] E) ≤ (b n : E →L[ℂ] E)) →
    Monotone (fun n => (b n : E →L[ℂ] E)) →
    ∃ u : E, ∀ a : P, ⟪u, (a : E →L[ℂ] E) u⟫_ℂ = φ a := by
  letI : PartialOrder (E →L[ℂ] E) := CStarAlgebra.spectralOrder _
  letI : StarOrderedRing (E →L[ℂ] E) := CStarAlgebra.spectralOrderedRing _
  intro hb hmon
  letI := hclosed
  let V := fun n => (b n : E →L[ℂ] E) Ω
  have hnorm : Tendsto (fun n => ‖V n‖ ^ 2) atTop (𝓝 (φ 1).re) := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp (hlim 1)
    change Tendsto (fun n => RCLike.re ⟪V n, V n⟫_ℂ) atTop (𝓝 (φ 1).re) at h
    simpa only [← norm_sq_eq_re_inner] using h
  have hbound (m n : ℕ) (hmn : m ≤ n) :
      ‖V n - V m‖ ^ 2 ≤ ‖V n‖ ^ 2 - ‖V m‖ ^ 2 := by
    let a : E →L[ℂ] E := b m
    let d : E →L[ℂ] E := (b n : E →L[ℂ] E) - a
    have ha : 0 ≤ a := hb m
    have hd : 0 ≤ d := sub_nonneg.mpr (hmon hmn)
    let k := CFC.sqrt d
    have hkm : k ∈ P := by
      change CFC.sqrt d ∈ P
      rw [CFC.sqrt_eq_real_sqrt d hd]
      exact cfcₙ_mem (𝕜' := ℂ) Real.sqrt (P.sub_mem (b n).property (b m).property)
    have hkk : k * k = d := CFC.sqrt_mul_sqrt_self d hd
    have hk' : k.adjoint = k := (CFC.sqrt_nonneg d).isSelfAdjoint.star_eq
    have ha' : a.adjoint = a := ha.isSelfAdjoint.star_eq
    have hcross : 0 ≤ (⟪d Ω, a Ω⟫_ℂ).re := by
      have hpair : ⟪d Ω, a Ω⟫_ℂ = ⟪a (k Ω), k Ω⟫_ℂ :=
        calc
          _ = ⟪(a * d) Ω, Ω⟫_ℂ := by rw [← adjoint_inner_left, ha', mul_apply_eq_comp]
          _ = ⟪(k * (a * k)) Ω, Ω⟫_ℂ := by
            rw [← hkk, ← mul_assoc]
            exact htrace _ (P.mul_mem (b m).property hkm) _ hkm
          _ = _ := by
            change ⟪k (a (k Ω)), Ω⟫_ℂ = _
            rw [← adjoint_inner_left k Ω (a (k Ω)), hk']
      let l := CFC.sqrt a
      have hll : l * l = a := CFC.sqrt_mul_sqrt_self a ha
      have hl' : l.adjoint = l := (CFC.sqrt_nonneg a).isSelfAdjoint.star_eq
      have hinner := adjoint_inner_left l (k Ω) (l (k Ω))
      rw [hl'] at hinner
      rw [hpair, ← hll, mul_apply_eq_comp, hinner]
      exact inner_self_nonneg (𝕜 := ℂ) (x := l (k Ω))
    have hsv : V n = d Ω + a Ω := by simp [V, d, a]
    have hdiff : V n - V m = d Ω := by rw [hsv]; simp [V, a]
    rw [hdiff, hsv, norm_add_sq (𝕜 := ℂ)]
    change ‖d Ω‖ ^ 2 ≤ ‖d Ω‖ ^ 2 + 2 * (⟪d Ω, a Ω⟫_ℂ).re + ‖a Ω‖ ^ 2 - ‖a Ω‖ ^ 2
    linarith
  have hc : CauchySeq V := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hnorm (ε ^ 2 / 2) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hdist (i j : ℕ) (hi : N ≤ i) (hj : N ≤ j) (hij : i ≤ j) :
        dist (V j) (V i) < ε := by
      have hbudget := dist_triangle (‖V j‖ ^ 2) (φ 1).re (‖V i‖ ^ 2)
      rw [dist_comm (φ 1).re] at hbudget
      have hdif : dist (‖V j‖ ^ 2) (‖V i‖ ^ 2) < ε ^ 2 := by
        linarith [hN i hi, hN j hj]
      rw [Real.dist_eq, abs_lt] at hdif
      rw [dist_eq_norm]
      nlinarith [hbound i j hij, hdif.2, norm_nonneg (V j - V i)]
    rcases le_total m n with h | h
    · rw [dist_comm]
      exact hdist m n hm hn h
    · exact hdist n m hn hm h
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨u, fun a => ?_⟩
  have hleft : Tendsto (fun n => (a : E →L[ℂ] E) (V n)) atTop (𝓝 ((a : E →L[ℂ] E) u)) :=
    (a : E →L[ℂ] E).continuous.continuousAt.tendsto.comp hu
  exact tendsto_nhds_unique (hu.inner hleft) (hlim a)

theorem realize_vector {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] [TopologicalSpace.SeparableSpace F]
    (h₁ : H1) (h₂ : H2) (P : StarSubalgebra ℂ (E →L[ℂ] E))
    (Q : StarSubalgebra ℂ (F →L[ℂ] F)) (Ω : F) (e : P ≃⋆ₐ[ℂ] Q)
    (hP : Set.centralizer (Set.centralizer (P : Set (E →L[ℂ] E))) = P)
    (hQ : Set.centralizer (Set.centralizer (Q : Set (F →L[ℂ] F))) = Q)
    (hΩ : ‖Ω‖ = 1)
    (htrace : ∀ x ∈ Q, ∀ y ∈ Q, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (hdense : Dense {ξ : F | ∃ x ∈ Q, ξ = x Ω}) (v : E) :
    ∃ u : F, ∀ a : P, ⟪(a : E →L[ℂ] E) v, v⟫_ℂ = ⟪(e a : F →L[ℂ] F) u, u⟫_ℂ := by
  let φ : Q →ₗ[ℂ] ℂ :=
    { toFun := fun a => ⟪v, (e.symm a : E →L[ℂ] E) v⟫_ℂ
      map_add' := by intro a b; simp [inner_add_right]
      map_smul' := by intro c a; simp [inner_smul_right] }
  have hφ (a : Q) : 0 ≤ φ (star a * a) := by
    change 0 ≤ ⟪v, (e.symm (star a * a) : E →L[ℂ] E) v⟫_ℂ
    rw [map_mul, map_star]
    change 0 ≤ ⟪v, (star (e.symm a : E →L[ℂ] E)) ((e.symm a : E →L[ℂ] E) v)⟫_ℂ
    rw [star_eq_adjoint, adjoint_inner_right]
    exact RCLike.nonneg_iff.mpr
      ⟨inner_self_nonneg (𝕜 := ℂ), inner_self_im (𝕜 := ℂ) _⟩
  have hnormal : PreservesProjectionLimits φ :=
    transfer_projection_limits e (h₁ E P hP v)
  obtain ⟨d, hd, hmon, hlim⟩ := h₂ F Q Ω hQ hΩ htrace hdense φ hφ hnormal
  letI : IsClosed (Q : Set (F →L[ℂ] F)) := hQ ▸ Set.isClosed_centralizer _
  letI : PartialOrder (F →L[ℂ] F) := CStarAlgebra.spectralOrder _
  letI : StarOrderedRing (F →L[ℂ] F) := CStarAlgebra.spectralOrderedRing _
  let b (n : ℕ) : Q := ⟨CFC.sqrt (d n : F →L[ℂ] F), by
    rw [CFC.sqrt_eq_real_sqrt _ (hd n)]
    exact cfcₙ_mem (𝕜' := ℂ) Real.sqrt (d n).property⟩
  have hblim (a : Q) : Tendsto (fun n => ⟪(b n : F →L[ℂ] F) Ω, (a : F →L[ℂ] F)
      ((b n : F →L[ℂ] F) Ω)⟫_ℂ) atTop (𝓝 (φ a)) := by
    have hp (n : ℕ) :
        ⟪(b n : F →L[ℂ] F) Ω, (a : F →L[ℂ] F) ((b n : F →L[ℂ] F) Ω)⟫_ℂ =
        ⟪Ω, ((a * d n : Q) : F →L[ℂ] F) Ω⟫_ℂ := by
      let k : F →L[ℂ] F := b n
      let x : F →L[ℂ] F := a
      have hk' : k.adjoint = k := (CFC.sqrt_nonneg (d n : F →L[ℂ] F)).isSelfAdjoint.star_eq
      have hkk : k * k = (d n : F →L[ℂ] F) := CFC.sqrt_mul_sqrt_self _ (hd n)
      change ⟪k Ω, x (k Ω)⟫_ℂ = ⟪Ω, (x * (d n : F →L[ℂ] F)) Ω⟫_ℂ
      calc
        _ = ⟪Ω, (k * (x * k)) Ω⟫_ℂ := by
          rw [← adjoint_inner_right, hk', mul_apply_eq_comp, mul_apply_eq_comp]
        _ = ⟪Ω, ((x * k) * k) Ω⟫_ℂ := by
          simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ)
            (htrace k (b n).property (x * k) (Q.mul_mem a.property (b n).property))
        _ = _ := by rw [mul_assoc, hkk]
    simpa only [hp] using hlim a
  obtain ⟨u, hu⟩ := state_limit Ω inferInstance htrace b φ hblim
    (fun n => CFC.sqrt_nonneg (d n : F →L[ℂ] F))
    (fun _ _ hmn => CFC.sqrt_le_sqrt _ _ (hmon hmn))
  refine ⟨u, fun a => ?_⟩
  have h := congrArg (starRingEnd ℂ) (hu (e a)).symm
  simpa only [φ, LinearMap.coe_mk, AddHom.coe_mk, StarAlgEquiv.symm_apply_apply,
    inner_conj_symm] using h

end

theorem main : H1 → H2 → OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h₁ h₂ K L _ _ _ _ _ _ _ _ _ M N Ω ρ hM hN v
  exact realize_vector h₁ h₂ M N Ω ρ hM.1 hN.2.2.2.1 hN.1 hN.2.1 hN.2.2.1 v

end OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
