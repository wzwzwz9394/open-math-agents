import OMAReductions.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1
import Mathlib

/-!
A projection of trace one half above `e` in a hyperfinite tracial algebra. Zorn's lemma gives a maximal
projection above `e` of trace at most one half. If its trace were smaller, the right support of a small
diagonal matrix unit times the complement could be added.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1

open scoped InnerProductSpace ComplexOrder BigOperators
open Complex ContinuousLinearMap

noncomputable section

section Kit

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma adjL (x : E →L[ℂ] E) (ξ η : E) : ⟪x ξ, η⟫_ℂ = ⟪ξ, (star x) η⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

private lemma adjR (x : E →L[ℂ] E) (ξ η : E) : ⟪ξ, x η⟫_ℂ = ⟪(star x) ξ, η⟫_ℂ := by
  rw [adjL, star_star]

/-- A closed subspace that is invariant under `g` and `star g` has a projection that commutes with `g`. -/
private lemma proj_commute (Z : Submodule ℂ E) [Z.HasOrthogonalProjection] (g : E →L[ℂ] E)
    (h1 : ∀ z ∈ Z, g z ∈ Z) (h2 : ∀ z ∈ Z, (star g) z ∈ Z) :
    g * Z.starProjection = Z.starProjection * g := by
  ext ξ
  change g (Z.starProjection ξ) = Z.starProjection (g ξ)
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact h1 _ (Submodule.starProjection_apply_mem _ _)
  · intro w hw
    rw [← map_sub, adjL]
    exact Submodule.starProjection_inner_eq_zero ξ _ (h2 w hw)

private lemma insq (ξ : E) : ⟪ξ, ξ⟫_ℂ = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl

/-- The right support of `c = q c` has trace at most the trace of `q`. -/
private lemma right_support {L : StarSubalgebra ℂ (E →L[ℂ] E)} {S : Set (E →L[ℂ] E)} {Ω : E}
    (hS : ∀ g ∈ S, star g ∈ S) (hL : Set.centralizer S = L)
    (htr : ∀ x ∈ L, ∀ y ∈ L, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    {c q : E →L[ℂ] E} (hc : c ∈ L) (hqp : IsStarProjection q) (hqc : q * c = c) :
    ∃ r ∈ L, IsStarProjection r ∧ c * r = c ∧ (∀ g : E →L[ℂ] E, c * g = 0 → r * g = 0) ∧
      (⟪r Ω, Ω⟫_ℂ).re ≤ (⟪q Ω, Ω⟫_ℂ).re := by
  have hcomm : ∀ x ∈ L, ∀ g ∈ S, g * x = x * g := by
    intro x hx g hg
    have hx' : x ∈ Set.centralizer S := by rw [hL]; exact hx
    exact hx' g hg
  set B : E →L[ℂ] E := star c * c with hB
  have hBL : B ∈ L := mul_mem (star_mem hc) hc
  have hBc : ∀ ξ η, ⟪B ξ, η⟫_ℂ = ⟪c ξ, c η⟫_ℂ := by
    intro ξ η; rw [hB, mul_apply_eq_comp, adjL, star_star]
  have hBs : ∀ ξ η, ⟪B ξ, η⟫_ℂ = ⟪ξ, B η⟫_ℂ := by
    intro ξ η; rw [hBc, hB, mul_apply_eq_comp, adjL c, ]
  set Z : Submodule ℂ E := (LinearMap.ker (B : E →ₗ[ℂ] E))ᗮ with hZ
  set r := Z.starProjection with hr
  have hker : ∀ ξ, B ξ = 0 → c ξ = 0 := by
    intro ξ h
    have := hBc ξ ξ
    rw [h, inner_zero_left] at this
    exact inner_self_eq_zero.mp this.symm
  have hkc : IsClosed ((LinearMap.ker (B : E →ₗ[ℂ] E) : Submodule ℂ E) : Set E) :=
    B.isClosed_ker
  haveI : CompleteSpace (LinearMap.ker (B : E →ₗ[ℂ] E)) := hkc.completeSpace_coe
  have hBr : ∀ ξ, B (r ξ) = B ξ := by
    intro ξ
    have h1 : ξ - r ξ ∈ Zᗮ := Submodule.sub_starProjection_mem_orthogonal ξ
    rw [hZ, Submodule.orthogonal_orthogonal] at h1
    have h2 : B (ξ - r ξ) = 0 := h1
    rw [map_sub, sub_eq_zero] at h2
    exact h2.symm
  have hcr : c * r = c := by
    ext ξ
    have h1 : c (ξ - r ξ) = 0 := hker _ (by rw [map_sub, hBr, sub_self])
    rw [map_sub, sub_eq_zero] at h1
    exact h1.symm
  have hrL : r ∈ L := by
    rw [← SetLike.mem_coe, ← hL]
    intro g hg
    refine proj_commute Z g ?_ ?_
    · intro z hz
      refine (Submodule.mem_orthogonal _ _).mpr fun u hu => ?_
      rw [adjR]
      refine (Submodule.mem_orthogonal _ _).mp hz _ ?_
      change B ((star g) u) = 0
      have h1 := hcomm B hBL (star g) (hS g hg)
      rw [← mul_apply_eq_comp, ← h1, mul_apply_eq_comp, show B u = 0 from hu, map_zero]
    · intro z hz
      refine (Submodule.mem_orthogonal _ _).mpr fun u hu => ?_
      rw [adjR, star_star]
      refine (Submodule.mem_orthogonal _ _).mp hz _ ?_
      change B (g u) = 0
      have h1 := hcomm B hBL g hg
      rw [← mul_apply_eq_comp, ← h1, mul_apply_eq_comp, show B u = 0 from hu, map_zero]
  have hrg : ∀ g : E →L[ℂ] E, c * g = 0 → r * g = 0 := by
    intro g hg
    ext ξ
    have h1 : c (g ξ) = 0 := by
      have := congrArg (fun f : E →L[ℂ] E => f ξ) hg
      simpa using this
    have h2 : g ξ ∈ Zᗮ := by
      rw [hZ, Submodule.orthogonal_orthogonal]
      change B (g ξ) = 0
      rw [hB, mul_apply_eq_comp, h1, map_zero]
    change Z.starProjection (g ξ) = 0
    exact (Submodule.starProjection_apply_eq_zero_iff Z).mpr h2
  refine ⟨r, hrL, isStarProjection_starProjection, hcr, hrg, ?_⟩
  -- the resolvent estimate
  have hpos : ∀ ξ, 0 ≤ (⟪B ξ, ξ⟫_ℂ).re := by
    intro ξ; rw [hBc]; exact inner_self_nonneg (𝕜 := ℂ)
  have hres : ∀ ε : ℝ, 0 < ε → ∃ R ∈ L, (∀ ξ, B (R ξ) + (ε : ℂ) • R ξ = ξ) ∧
      (∀ ξ, R (B ξ) = B (R ξ)) := by
    intro ε hε
    have hBp : (0 : E →L[ℂ] E) ≤ B := star_mul_self_nonneg c
    have hu : IsUnit (B + (ε : ℂ) • (1 : E →L[ℂ] E)) := by
      have h1 : ((ε : ℝ) • (1 : E →L[ℂ] E)) ≤ B + (ε : ℂ) • (1 : E →L[ℂ] E) := by
        have : ((ε : ℂ) • (1 : E →L[ℂ] E)) = ((ε : ℝ) • (1 : E →L[ℂ] E)) := by
          ext; simp
        rw [this]; exact le_add_of_nonneg_left hBp
      refine CStarAlgebra.isUnit_of_le _ h1 ?_
      exact IsStrictlyPositive.smul hε isStrictlyPositive_one
    obtain ⟨u, hu⟩ := hu
    have huL : ∀ g ∈ S, g * (u : E →L[ℂ] E) = u * g := by
      intro g hg
      rw [hu, mul_add, add_mul, hcomm B hBL g hg]
      simp
    have huB : B * (u : E →L[ℂ] E) = u * B := by
      rw [hu, mul_add, add_mul]; simp
    have hinv : ∀ g : E →L[ℂ] E, g * (u : E →L[ℂ] E) = u * g →
        g * ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) = (u⁻¹ : (E →L[ℂ] E)ˣ) * g := by
      intro g hg
      exact (Commute.units_inv_right (show Commute g (u : E →L[ℂ] E) from hg)).eq
    refine ⟨((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E), ?_, ?_, ?_⟩
    · rw [← SetLike.mem_coe, ← hL]
      intro g hg
      exact hinv g (huL g hg)
    · intro ξ
      have h1 := congrArg (fun f : E →L[ℂ] E => f ξ) u.mul_inv
      rw [hu] at h1
      simpa using h1
    · intro ξ
      have h1 := congrArg (fun f : E →L[ℂ] E => f ξ) (hinv B huB)
      simpa using h1.symm
  have hcontr : ∀ ε : ℝ, 0 < ε → ∀ w : E, ‖B w‖ ≤ ‖B w + (ε : ℂ) • w‖ := by
    intro ε hε w
    have h1 := norm_add_sq (𝕜 := ℂ) (B w) ((ε : ℂ) • w)
    rw [inner_smul_right] at h1
    have h2 : 0 ≤ RCLike.re ((ε : ℂ) * ⟪B w, w⟫_ℂ) := by
      change 0 ≤ ((ε : ℂ) * ⟪B w, w⟫_ℂ).re
      rw [Complex.re_ofReal_mul]; exact mul_nonneg hε.le (hpos w)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [sq_nonneg ‖(ε : ℂ) • w‖])
  have htrace : ∀ ε : ℝ, 0 < ε → ∀ R ∈ L, (∀ ξ, B (R ξ) + (ε : ℂ) • R ξ = ξ) →
      (⟪(B * R) Ω, Ω⟫_ℂ).re ≤ (⟪q Ω, Ω⟫_ℂ).re := by
    intro ε hε R hR hRe
    have h1 : ⟪(B * R) Ω, Ω⟫_ℂ = ⟪(c * R * star c) Ω, Ω⟫_ℂ := by
      rw [hB, mul_assoc, htr _ (star_mem hc) _ (mul_mem hc hR)]
    set ζ := R ((star c) Ω) with hζ
    have h2 := hRe ((star c) Ω)
    rw [← hζ] at h2
    have h3 : ⟪(c * R * star c) Ω, Ω⟫_ℂ = ⟪c ζ, Ω⟫_ℂ := rfl
    have h4 : c ζ = q (c ζ) := by
      conv_lhs => rw [← hqc]
      rfl
    have h5 : ⟪c ζ, Ω⟫_ℂ = ⟪c ζ, q Ω⟫_ℂ := by
      conv_lhs => rw [h4, adjL, hqp.isSelfAdjoint.star_eq]
    have h6 : ⟪c ζ, Ω⟫_ℂ = ⟪ζ, B ζ⟫_ℂ + (ε : ℂ) * ⟪ζ, ζ⟫_ℂ := by
      rw [adjL, ← h2, inner_add_right, inner_smul_right]
    have h7 : ‖c ζ‖ ^ 2 ≤ (⟪c ζ, Ω⟫_ℂ).re := by
      rw [h6, ← hBs, hBc, insq, insq]
      have : (((‖c ζ‖ ^ 2 : ℝ) : ℂ) + (ε : ℂ) * ((‖ζ‖ ^ 2 : ℝ) : ℂ)) =
        ((‖c ζ‖ ^ 2 + ε * ‖ζ‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      refine le_of_le_of_eq ?_ (congrArg Complex.re this).symm
      rw [Complex.ofReal_re]
      nlinarith [sq_nonneg ‖ζ‖]
    have h8 : (⟪c ζ, Ω⟫_ℂ).re ≤ ‖c ζ‖ * ‖q Ω‖ := by
      rw [h5]; exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have h9 : (⟪q Ω, Ω⟫_ℂ).re = ‖q Ω‖ ^ 2 := by
      have : ⟪q Ω, Ω⟫_ℂ = ⟪q Ω, q Ω⟫_ℂ := by
        conv_rhs => rw [adjL, hqp.isSelfAdjoint.star_eq, ← mul_apply_eq_comp,
          hqp.isIdempotentElem.eq]
        rw [adjL, hqp.isSelfAdjoint.star_eq]
      rw [this, insq, Complex.ofReal_re]
    rw [h1, h3, h9]
    nlinarith [sq_nonneg (‖c ζ‖ - ‖q Ω‖), norm_nonneg (c ζ), norm_nonneg (q Ω)]
  -- the resolvents converge to the support
  have hrZ : r Ω ∈ closure (Set.range B) := by
    have h1 : r Ω ∈ Z := Submodule.starProjection_apply_mem _ _
    have h2 : Zᗮ = LinearMap.ker (B : E →ₗ[ℂ] E) := Submodule.orthogonal_orthogonal _
    have h3 : (LinearMap.range (B : E →ₗ[ℂ] E))ᗮ ≤ Zᗮ := by
      rw [h2]
      intro w hw
      change B w = 0
      have := (Submodule.mem_orthogonal _ _).mp hw (B (B w)) ⟨B w, rfl⟩
      rw [hBs] at this
      exact inner_self_eq_zero.mp this
    have h4 := Submodule.orthogonal_le h3
    have h5 := h4 (Submodule.le_orthogonal_orthogonal Z h1)
    rw [Submodule.orthogonal_orthogonal_eq_closure] at h5
    exact h5
  apply le_of_forall_pos_le_add
  intro η hη
  set M := ‖Ω‖ + 1
  have hM : 0 < M := by positivity
  obtain ⟨_, ⟨ζ, rfl⟩, hζ⟩ := Metric.mem_closure_iff.mp hrZ (η / (4 * M)) (by positivity)
  rw [dist_eq_norm] at hζ
  set ε := η / (4 * M * (‖ζ‖ + 1)) with hεd
  have hε : 0 < ε := by positivity
  obtain ⟨R, hR, hRe, hRB⟩ := hres ε hε
  have hBR : ∀ ξ, ‖B (R ξ)‖ ≤ ‖ξ‖ := fun ξ => by
    have := hcontr ε hε (R ξ); rwa [hRe] at this
  have e1 : B (R Ω) = B (R (r Ω)) := by rw [← hRB, ← hRB, hBr]
  have e2 : B (R (B ζ)) - B ζ = -((ε : ℂ) • B (R ζ)) := by
    have h1 := hRe (B ζ)
    rw [hRB ζ] at h1 ⊢
    rw [eq_neg_iff_add_eq_zero]
    rw [← sub_eq_zero] at h1
    rw [← h1]; abel
  have e3 : ‖r Ω - B (R Ω)‖ ≤ 3 * η / (4 * M) := by
    have h1 : r Ω - B (R Ω) = (r Ω - B ζ) - B (R (r Ω - B ζ)) - (B (R (B ζ)) - B ζ) := by
      rw [e1, map_sub, map_sub]; abel
    rw [h1, e2, sub_neg_eq_add]
    have h2 : ‖(ε : ℂ) • B (R ζ)‖ ≤ η / (4 * M) := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hε.le]
      calc ε * ‖B (R ζ)‖ ≤ ε * (‖ζ‖ + 1) := by
            gcongr; linarith [hBR ζ]
        _ = _ := by rw [hεd]; field_simp
    calc _ ≤ ‖r Ω - B ζ‖ + ‖B (R (r Ω - B ζ))‖ + ‖(ε : ℂ) • B (R ζ)‖ :=
          (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ ≤ η / (4 * M) + η / (4 * M) + η / (4 * M) :=
          add_le_add (add_le_add hζ.le ((hBR _).trans hζ.le)) h2
      _ = _ := by ring
  have e4 : (⟪r Ω, Ω⟫_ℂ).re = (⟪(B * R) Ω, Ω⟫_ℂ).re + (⟪r Ω - B (R Ω), Ω⟫_ℂ).re := by
    rw [inner_sub_left, Complex.sub_re, mul_apply_eq_comp]; ring
  have e5 : (⟪r Ω - B (R Ω), Ω⟫_ℂ).re ≤ η := by
    refine ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)).trans ?_
    calc _ ≤ 3 * η / (4 * M) * M := by
            gcongr; simp [M]
      _ ≤ η := by
            have : 3 * η / (4 * M) * M = 3 * η / 4 := by field_simp
            rw [this]; linarith
  rw [e4]
  exact add_le_add (htrace ε hε R hR hRe) e5

/-- Diagonal matrices of arbitrarily large size inside `D`, with the normalized trace. -/
private lemma exists_diag {D : StarSubalgebra ℂ (E →L[ℂ] E)} {F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)}
    {Ω : E} (hΩ : ‖Ω‖ = 1)
    (htr : ∀ x ∈ D, ∀ y ∈ D, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (hFm : ∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ))
    (hD : Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = D) (n₀ : ℕ) :
    ∃ n, n₀ ≤ n ∧ 0 < n ∧ ∃ Δ : (Fin n → ℂ) → (E →L[ℂ] E), (∀ g, Δ g ∈ D) ∧
      (∀ g h, Δ (g * h) = Δ g * Δ h) ∧ (∀ g, Δ (star g) = star (Δ g)) ∧ (∀ (a : ℂ) g, Δ (a • g) = a • Δ g) ∧
      (∀ g, ⟪(Δ g) Ω, Ω⟫_ℂ = starRingEnd ℂ ((∑ i, g i) / n)) ∧
      ∀ x : E →L[ℂ] E, (∀ i, Δ (Pi.single i 1) * x = 0) → x = 0 := by
  obtain ⟨n, hn, ⟨φ⟩⟩ := hFm (n₀ + 1)
  have hn0 : 0 < n := by omega
  have hFD : ∀ x ∈ F (n₀ + 1), x ∈ D := by
    intro x hx
    rw [← SetLike.mem_coe, ← hD]
    exact Set.subset_centralizer_centralizer (Set.mem_iUnion.mpr ⟨_, hx⟩)
  let ψ : Matrix (Fin n) (Fin n) ℂ → (E →L[ℂ] E) := fun X => (φ.symm X : E →L[ℂ] E)
  have hψD : ∀ X, ψ X ∈ D := fun X => hFD _ (φ.symm X).2
  have hψm : ∀ X Y, ψ (X * Y) = ψ X * ψ Y := by intro X Y; simp [ψ]
  have hψa : ∀ X Y, ψ (X + Y) = ψ X + ψ Y := by intro X Y; simp [ψ]
  have hψs : ∀ (a : ℂ) X, ψ (a • X) = a • ψ X := by intro a X; simp [ψ]
  have hψst : ∀ X, ψ (star X) = star (ψ X) := by
    intro X; change ((φ.symm (star X) : F (n₀ + 1)) : E →L[ℂ] E) = _; rw [map_star]; rfl
  have hψ1 : ψ 1 = 1 := by simp [ψ]
  let f : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun X => ⟪Ω, (ψ X) Ω⟫_ℂ
      map_add' := by intro X Y; rw [hψa, ContinuousLinearMap.add_apply, inner_add_right]
      map_smul' := by
        intro a X; rw [hψs, ContinuousLinearMap.smul_apply, inner_smul_right]; rfl }
  have hfc : ∀ X, ⟪(ψ X) Ω, Ω⟫_ℂ = starRingEnd ℂ (f X) := by
    intro X; exact (inner_conj_symm _ _).symm
  have hft : ∀ X Y, f (X * Y) = f (Y * X) := by
    intro X Y
    have h1 := htr _ (hψD X) _ (hψD Y)
    rw [← hψm, ← hψm, hfc, hfc] at h1
    exact (starRingEnd ℂ).injective h1
  have hf1 : f 1 = 1 := by
    change ⟪Ω, (ψ 1) Ω⟫_ℂ = 1
    rw [hψ1, one_apply_eq_self, inner_self_eq_norm_sq_to_K, hΩ]; simp
  have hdd : ∀ a b : Fin n, f (Matrix.single a a 1) = f (Matrix.single b b 1) := by
    intro a b
    have h1 := hft (Matrix.single a b 1) (Matrix.single b a 1)
    simpa using h1
  have hdiag : ∀ g : Fin n → ℂ, Matrix.diagonal g = ∑ i, g i • Matrix.single i i (1 : ℂ) := by
    intro g
    rw [← Matrix.sum_single_eq_diagonal]
    simp
  let a₀ : Fin n := ⟨0, hn0⟩
  have hfd : ∀ g : Fin n → ℂ, f (Matrix.diagonal g) = (∑ i, g i) * f (Matrix.single a₀ a₀ 1) := by
    intro g
    rw [hdiag, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, hdd i a₀]
  have hval : f (Matrix.single a₀ a₀ 1) = 1 / n := by
    have h1 := hfd (fun _ => 1)
    rw [show (Matrix.diagonal (fun _ : Fin n => (1 : ℂ))) = 1 from Matrix.diagonal_one, hf1] at h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
    have : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
    rw [eq_div_iff this, mul_comm]; exact h1.symm
  refine ⟨n, by omega, hn0, fun g => ψ (Matrix.diagonal g), fun g => hψD _, ?_, ?_, ?_, ?_, ?_⟩
  · intro g h
    rw [← hψm, Matrix.diagonal_mul_diagonal]; rfl
  · intro g
    rw [← hψst, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  · intro a g
    rw [← hψs, ← Matrix.diagonal_smul]
  · intro g
    rw [hfc, hfd, hval, mul_one_div]
  · intro x hx
    have h1 : ψ (∑ i : Fin n, Matrix.diagonal (Pi.single i (1 : ℂ))) = 1 := by
      rw [← hψ1]; congr 1
      ext a b
      rw [Matrix.sum_apply]
      by_cases hab : a = b
      · subst hab; simp [Matrix.diagonal_apply_eq, Pi.single_apply]
      · simp [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]
    have h2 : ∀ s : Finset (Fin n), ψ (∑ i ∈ s, Matrix.diagonal (Pi.single i (1 : ℂ))) * x = 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [ψ]
      | insert a s ha ih => rw [Finset.sum_insert ha, hψa, add_mul, ih, add_zero]; exact hx a
    have h3 := h2 Finset.univ
    rwa [h1, one_mul] at h3


private lemma tr_proj {p : E →L[ℂ] E} (hp : IsStarProjection p) (Ω : E) :
    ⟪p Ω, Ω⟫_ℂ = ((‖p Ω‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : p (p Ω) = p Ω := by
    rw [← mul_apply_eq_comp, hp.isIdempotentElem.eq]
  rw [← insq]
  conv_rhs => rw [adjR, hp.isSelfAdjoint.star_eq, h1]

/-- Upper bounds of chains of projections: the projection onto the closed union of the ranges. -/
private lemma chain_sup {D : StarSubalgebra ℂ (E →L[ℂ] E)} {S : Set (E →L[ℂ] E)} {Ω : E}
    (hS : ∀ g ∈ S, star g ∈ S) (hD : Set.centralizer S = D)
    (c : Set (E →L[ℂ] E)) (hne : c.Nonempty) (hcD : ∀ p ∈ c, p ∈ D)
    (hdir : ∀ p ∈ c, ∀ q ∈ c, q * p = p ∨ p * q = q) (K : ℝ) (hK : ∀ p ∈ c, IsStarProjection p ∧ ‖p Ω‖ ≤ K) :
    ∃ P ∈ D, IsStarProjection P ∧ (∀ p ∈ c, P * p = p) ∧ ‖P Ω‖ ≤ K := by
  have hcomm : ∀ x ∈ D, ∀ g ∈ S, g * x = x * g := by
    intro x hx g hg
    have hx' : x ∈ Set.centralizer S := by rw [hD]; exact hx
    exact hx' g hg
  let Y : Submodule ℂ E :=
    { carrier := {ξ | ∃ p ∈ c, p ξ = ξ}
      zero_mem' := by obtain ⟨p, hp⟩ := hne; exact ⟨p, hp, map_zero p⟩
      add_mem' := by
        rintro a b ⟨p, hp, ha⟩ ⟨q, hq, hb⟩
        rcases hdir p hp q hq with h | h
        · refine ⟨q, hq, ?_⟩
          have : q a = a := by rw [← ha, ← mul_apply_eq_comp, h]
          rw [map_add, this, hb]
        · refine ⟨p, hp, ?_⟩
          have : p b = b := by rw [← hb, ← mul_apply_eq_comp, h]
          rw [map_add, this, ha]
      smul_mem' := by
        rintro a b ⟨p, hp, hb⟩
        exact ⟨p, hp, by rw [map_smul, hb]⟩ }
  set Z := Y.topologicalClosure with hZ
  haveI : CompleteSpace Z := Y.isClosed_topologicalClosure.completeSpace_coe
  have hinv : ∀ g ∈ S, ∀ z ∈ Z, g z ∈ Z := by
    intro g hg z hz
    have h1 : Set.MapsTo g (Y : Set E) (Y : Set E) := by
      rintro ξ ⟨p, hp, h⟩
      refine ⟨p, hp, ?_⟩
      rw [← mul_apply_eq_comp, ← hcomm p (hcD p hp) g hg, mul_apply_eq_comp, h]
    exact h1.closure g.continuous hz
  have hYZ : ∀ p ∈ c, ∀ ξ, p ξ ∈ Z := by
    intro p hp ξ
    refine Y.le_topologicalClosure ⟨p, hp, ?_⟩
    rw [← mul_apply_eq_comp, (hK p hp).1.isIdempotentElem.eq]
  refine ⟨Z.starProjection, ?_, isStarProjection_starProjection, ?_, ?_⟩
  · rw [← SetLike.mem_coe, ← hD]
    intro g hg
    exact proj_commute Z g (hinv g hg) (hinv _ (hS g hg))
  · intro p hp
    ext ξ
    change Z.starProjection (p ξ) = p ξ
    exact Submodule.starProjection_eq_self_iff.mpr (hYZ p hp ξ)
  · refine le_of_forall_pos_le_add fun δ hδ => ?_
    have h1 : Z.starProjection Ω ∈ closure (Y : Set E) := Submodule.starProjection_apply_mem Z Ω
    obtain ⟨ζ, ⟨p, hp, hζp⟩, hζ⟩ := Metric.mem_closure_iff.mp h1 δ hδ
    rw [dist_eq_norm] at hζ
    have hpp := (hK p hp).1
    -- the inner product with vectors in the range of `p` only sees `p Ω`
    have hsub : Ω - Z.starProjection Ω ∈ Zᗮ := Submodule.sub_starProjection_mem_orthogonal Ω
    have hpP : p (Z.starProjection Ω) = p Ω := by
      have h2 : p (Ω - Z.starProjection Ω) = 0 := by
        rw [← inner_self_eq_zero (𝕜 := ℂ), adjR, hpp.isSelfAdjoint.star_eq, ← mul_apply_eq_comp,
          hpp.isIdempotentElem.eq]
        exact (Submodule.mem_orthogonal _ _).mp hsub _ (hYZ p hp _)
      rw [map_sub, sub_eq_zero] at h2
      exact h2.symm
    set v := Z.starProjection Ω with hv
    have hort : ⟪p v, v - p v⟫_ℂ = 0 := by
      rw [adjL, hpp.isSelfAdjoint.star_eq, map_sub, ← mul_apply_eq_comp p p,
        hpp.isIdempotentElem.eq, sub_self, inner_zero_right]
    have hdist : ‖v - p v‖ ≤ ‖v - ζ‖ := by
      have h3 : v - ζ = (v - p v) + p (v - ζ) := by rw [map_sub, hζp]; abel
      have h4 : ⟪v - p v, p (v - ζ)⟫_ℂ = 0 := by
        rw [adjR, hpp.isSelfAdjoint.star_eq, map_sub, ← mul_apply_eq_comp p p,
          hpp.isIdempotentElem.eq, sub_self, inner_zero_left]
      have h5 := norm_add_sq (𝕜 := ℂ) (v - p v) (p (v - ζ))
      rw [h4, ← h3] at h5
      simp only [map_zero, mul_zero, add_zero] at h5
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [sq_nonneg ‖p (v - ζ)‖])
    calc ‖v‖ = ‖p v + (v - p v)‖ := by congr 1; abel
      _ ≤ ‖p v‖ + ‖v - p v‖ := norm_add_le _ _
      _ ≤ K + δ := add_le_add (by rw [hpP]; exact (hK p hp).2) (hdist.trans hζ.le)

private theorem half_trace {D : StarSubalgebra ℂ (E →L[ℂ] E)} {F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)}
    {S : Set (E →L[ℂ] E)} {Ω : E} (hΩ : ‖Ω‖ = 1)
    (hS : ∀ g ∈ S, star g ∈ S) (hDS : Set.centralizer S = D)
    (htr : ∀ x ∈ D, ∀ y ∈ D, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (hFm : ∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ))
    (hD : Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = D)
    {N : ℕ} (hN : 2 ≤ N) {e : E →L[ℂ] E} (heD : e ∈ D) (hep : IsStarProjection e)
    (heτ : ⟪e Ω, Ω⟫_ℂ = 1 / (N : ℂ)) :
    ∃ d ∈ D, star d = d ∧ d * d = 1 ∧ ⟪d Ω, Ω⟫_ℂ = 0 ∧ d * e = e := by
  set K : ℝ := Real.sqrt (1 / 2) with hKd
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  have hK2 : K ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have heK : ‖e Ω‖ ≤ K := by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 := tr_proj hep Ω
    rw [heτ] at h1
    have h2 : (1 / (N : ℝ)) = ‖e Ω‖ ^ 2 := by
      apply Complex.ofReal_injective
      rw [← h1]; push_cast; rfl
    rw [← h2]
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    exact one_div_le_one_div_of_le (by norm_num) this
  let T := {p : E →L[ℂ] E // p ∈ D ∧ IsStarProjection p ∧ p * e = e ∧ ‖p Ω‖ ≤ K}
  let r : T → T → Prop := fun p q => q.1 * p.1 = p.1
  have hzorn : ∃ m : T, ∀ a, r m a → r a m := by
    refine exists_maximal_of_chains_bounded (r := r) ?_ ?_
    · intro c hc
      by_cases hne : c.Nonempty
      · have hdir : ∀ p ∈ Subtype.val '' c, ∀ q ∈ Subtype.val '' c, q * p = p ∨ p * q = q := by
          rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
          by_cases hpq : p = q
          · subst hpq; exact Or.inl p.2.2.1.isIdempotentElem.eq
          · exact hc hp hq hpq
        obtain ⟨P, hPD, hPp, hPc, hPK⟩ := chain_sup (Ω := Ω) hS hDS (Subtype.val '' c) (hne.image _)
          (by rintro _ ⟨p, _, rfl⟩; exact p.2.1) hdir K
          (by rintro _ ⟨p, _, rfl⟩; exact ⟨p.2.2.1, p.2.2.2.2⟩)
        obtain ⟨p₀, hp₀⟩ := hne
        refine ⟨⟨P, hPD, hPp, ?_, hPK⟩, fun a ha => hPc _ ⟨a, ha, rfl⟩⟩
        rw [← p₀.2.2.2.1, ← mul_assoc, hPc _ ⟨p₀, hp₀, rfl⟩]
      · exact ⟨⟨e, heD, hep, hep.isIdempotentElem.eq, heK⟩, fun a ha => (hne ⟨a, ha⟩).elim⟩
    · intro a b c hab hbc
      change c.1 * a.1 = a.1
      have hab' : b.1 * a.1 = a.1 := hab
      have hbc' : c.1 * b.1 = b.1 := hbc
      rw [← hab', ← mul_assoc, hbc']
  obtain ⟨⟨m, hmD, hmp, hme, hmK⟩, hmax⟩ := hzorn
  have hmm : m * m = m := hmp.isIdempotentElem.eq
  have hms : star m = m := hmp.isSelfAdjoint.star_eq
  have hmeq : ‖m Ω‖ ^ 2 = 1 / 2 := by
    by_contra hne
    have hlt : ‖m Ω‖ ^ 2 < 1 / 2 := by
      refine lt_of_le_of_ne ?_ hne
      rw [← hK2]; exact pow_le_pow_left₀ (norm_nonneg _) hmK 2
    obtain ⟨n₀, hn₀⟩ := exists_nat_gt (1 / (1 / 2 - ‖m Ω‖ ^ 2))
    obtain ⟨n, hn, hn0, Δ, hΔD, hΔm, hΔs, hΔsm, hΔt, hΔ0⟩ := exists_diag hΩ htr hFm hD n₀
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have hnl : 1 / (n : ℝ) ≤ 1 / 2 - ‖m Ω‖ ^ 2 := by
      have h1 : 1 / (1 / 2 - ‖m Ω‖ ^ 2) < n := hn₀.trans_le (by exact_mod_cast hn)
      have h0 : 0 < 1 / 2 - ‖m Ω‖ ^ 2 := by linarith
      rw [div_lt_iff₀ h0] at h1
      rw [div_le_iff₀ hnR]; nlinarith
    have h1m : (1 : E →L[ℂ] E) - m ≠ 0 := by
      intro h
      have h2 : m = 1 := (sub_eq_zero.mp h).symm
      rw [h2, one_apply_eq_self, hΩ] at hlt
      norm_num at hlt
    obtain ⟨i, hi⟩ : ∃ i, Δ (Pi.single i 1) * (1 - m) ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact h1m (hΔ0 _ hcon)
    have hfp : IsStarProjection (Δ (Pi.single i 1)) := by
      refine ⟨?_, ?_⟩
      · change Δ _ * Δ _ = Δ _
        rw [← hΔm]; congr 1; ext l; by_cases hl : l = i
        · subst hl; simp
        · simp [hl]
      · change star (Δ _) = Δ _
        rw [← hΔs]; congr 1; ext l; by_cases hl : l = i
        · subst hl; simp
        · simp [hl]
    obtain ⟨g, hgD, hgp, hcg, hg0, hgt⟩ := right_support hS hDS htr
      (mul_mem (hΔD (Pi.single i 1)) (sub_mem (one_mem D) hmD)) hfp
      (by rw [← mul_assoc, hfp.isIdempotentElem.eq])
    have hgm : g * m = 0 := by
      apply hg0
      rw [mul_assoc, sub_mul, one_mul, hmm, sub_self, mul_zero]
    have hgs : star g = g := hgp.isSelfAdjoint.star_eq
    have hgg : g * g = g := hgp.isIdempotentElem.eq
    have hmg : m * g = 0 := by
      have := congrArg star hgm
      rwa [star_mul, hms, hgs, star_zero] at this
    have hsp : IsStarProjection (m + g) := by
      refine ⟨?_, ?_⟩
      · change (m + g) * (m + g) = m + g
        rw [mul_add, add_mul, add_mul, hmm, hgm, hmg, hgg]; simp
      · change star (m + g) = m + g
        rw [star_add, hms, hgs]
    have hgn : ‖g Ω‖ ^ 2 ≤ 1 / n := by
      rw [tr_proj hgp, Complex.ofReal_re, hΔt] at hgt
      have h5 : (∑ l, (Pi.single i (1 : ℂ) : Fin n → ℂ) l) = 1 := by simp
      rw [h5] at hgt
      have h6 : starRingEnd ℂ ((1 : ℂ) / n) = ((1 / n : ℝ) : ℂ) := by
        have : ((1 : ℂ) / n) = ((1 / n : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.conj_ofReal]
      rwa [h6, Complex.ofReal_re] at hgt
    have hsum : ‖(m + g) Ω‖ ^ 2 = ‖m Ω‖ ^ 2 + ‖g Ω‖ ^ 2 := by
      have h7 := tr_proj hsp Ω
      rw [ContinuousLinearMap.add_apply, inner_add_left, tr_proj hmp, tr_proj hgp] at h7
      exact_mod_cast h7.symm
    have hsK : ‖(m + g) Ω‖ ≤ K := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [hsum]; linarith
    have hge : g * e = 0 := by rw [← hme, ← mul_assoc, hgm, zero_mul]
    have h8 := hmax ⟨m + g, add_mem hmD hgD, hsp, by rw [add_mul, hme, hge, add_zero], hsK⟩
      (show (m + g) * m = m by rw [add_mul, hmm, hgm, add_zero])
    have h9 : m * (m + g) = m + g := h8
    rw [mul_add, hmm, hmg, add_zero] at h9
    have h10 : g = 0 := by simpa using h9
    rw [h10, mul_zero] at hcg
    exact hi hcg.symm
  refine ⟨(2 : ℂ) • m - 1, sub_mem (D.smul_mem hmD 2) (one_mem D), ?_, ?_, ?_, ?_⟩
  · rw [star_sub, star_smul, hms, star_one]; simp
  · rw [mul_sub, sub_mul, smul_mul_smul_comm, hmm, mul_one, one_mul]
    module
  · rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, inner_sub_left, inner_smul_left,
      tr_proj hmp, hmeq, one_apply_eq_self, insq, hΩ]
    have h2 : (starRingEnd ℂ) 2 = 2 := map_ofNat _ 2
    rw [h2]
    norm_num
  · rw [sub_mul, smul_mul_assoc, hme, one_mul]
    module

end Kit

end

end OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1

open scoped InnerProductSpace ComplexOrder BigOperators in
theorem OMA.solution : OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1.H1 := by
  unfold OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1.H1
  intro E _ _ _ L D A F Ω N e hΩ htr _ hL _ hFm hD _ _ hN heD hep heτ
  have hDL : ∀ x ∈ D, x ∈ L := by
    intro x hx
    rw [← SetLike.mem_coe, ← hL]
    exact Set.subset_centralizer_centralizer (Or.inl hx)
  refine OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1.half_trace (S := Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) hΩ ?_ hD
    (fun x hx y hy => htr x (hDL x hx) y (hDL y hy)) hFm hD hN heD hep heτ
  intro g hg x hx
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
  have h1 := hg (star x) (Set.mem_iUnion.mpr ⟨j, star_mem (show x ∈ F j from hj)⟩)
  have h2 := congrArg star h1
  rw [star_mul, star_mul, star_star] at h2
  exact h2.symm
