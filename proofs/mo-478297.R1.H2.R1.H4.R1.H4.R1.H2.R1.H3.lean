import OMAReductions.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3

open scoped InnerProductSpace
open ContinuousLinearMap MeasureTheory

noncomputable section

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [CompleteSpace K] in
private lemma norm_one_le_one : ‖(1 : K →L[ℂ] K)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp)

private lemma norm_le_one_of_star_mul_eq_one {u : K →L[ℂ] K} (hu : star u * u = 1) :
    ‖u‖ ≤ 1 := by
  have hsq : ‖u‖ * ‖u‖ ≤ 1 := by
    calc ‖u‖ * ‖u‖ = ‖star u * u‖ := (CStarRing.norm_star_mul_self (x := u)).symm
      _ = ‖(1 : K →L[ℂ] K)‖ := by rw [hu]
      _ ≤ 1 := norm_one_le_one
  nlinarith [norm_nonneg u]

private lemma isClosed_centralizer_wot (S : Set (K →L[ℂ] K)) :
    IsClosed (ContinuousLinearMapWOT.ofCLM '' Set.centralizer S : Set (K →WOT[ℂ] K)) := by
  have heq : (ContinuousLinearMapWOT.ofCLM '' Set.centralizer S : Set (K →WOT[ℂ] K)) =
      ⋂ Y ∈ S, ⋂ a : K, ⋂ b : K,
        {A : K →WOT[ℂ] K |
          (innerSL ℂ b) (A (Y a)) = (innerSL ℂ (ContinuousLinearMap.adjoint Y b)) (A a)} := by
    ext A
    simp only [Set.mem_image, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨X, hX, rfl⟩ Y hY a b
      have hYX : Y * X = X * Y := hX Y hY
      change ⟪b, X (Y a)⟫_ℂ = ⟪ContinuousLinearMap.adjoint Y b, X a⟫_ℂ
      rw [adjoint_inner_left]
      exact congrArg (fun f : K →L[ℂ] K => ⟪b, f a⟫_ℂ) hYX.symm
    · intro h
      refine ⟨A.toCLM, ?_, rfl⟩
      intro Y hY
      ext a
      apply ext_inner_left ℂ
      intro b
      have hab := h Y hY a b
      change ⟪b, A.toCLM (Y a)⟫_ℂ = ⟪ContinuousLinearMap.adjoint Y b, A.toCLM a⟫_ℂ at hab
      rw [adjoint_inner_left] at hab
      exact hab.symm
  rw [heq]
  apply isClosed_biInter
  intro Y _
  apply isClosed_iInter
  intro a
  apply isClosed_iInter
  intro b
  exact isClosed_eq
    (ContinuousLinearMapWOT.continuous_dual_apply (Y a) (innerSL ℂ b))
    (ContinuousLinearMapWOT.continuous_dual_apply a (innerSL ℂ (ContinuousLinearMap.adjoint Y b)))

private lemma isCompact_closedBall_wot (T : K →L[ℂ] K) {r : ℝ} (hr : 0 ≤ r) :
    IsCompact (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall T r : Set (K →WOT[ℂ] K)) := by
  have hshift : (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall T r : Set (K →WOT[ℂ] K)) =
      (fun A : K →WOT[ℂ] K => ContinuousLinearMapWOT.ofCLM T + A) ''
        (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall (0 : K →L[ℂ] K) r) := by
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
  set K0 : Set (K →WOT[ℂ] K) := ContinuousLinearMapWOT.ofCLM '' Metric.closedBall (0 : K →L[ℂ] K) r
  set ind := ContinuousLinearMapWOT.inducingFn (RingHom.id ℂ) K K
  rw [(ContinuousLinearMapWOT.isInducing_inducingFn (σ := RingHom.id ℂ) (E := K) (F := K)).isCompact_iff]
  set B : Set ((K × StrongDual ℂ K) → ℂ) :=
    Set.univ.pi (fun p => Metric.closedBall (0 : ℂ) (r * ‖p.1‖ * ‖p.2‖))
  have hB_cpct : IsCompact B := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hsub : ind '' K0 ⊆ B := by
    rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩ p _
    simp only [Metric.mem_closedBall, dist_zero_right] at hA ⊢
    change ‖p.2 (A p.1)‖ ≤ r * ‖p.1‖ * ‖p.2‖
    calc ‖p.2 (A p.1)‖ ≤ ‖p.2‖ * ‖A p.1‖ := p.2.le_opNorm _
      _ ≤ ‖p.2‖ * (‖A‖ * ‖p.1‖) := mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
      _ ≤ ‖p.2‖ * (r * ‖p.1‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA (norm_nonneg _)) (norm_nonneg _)
      _ = r * ‖p.1‖ * ‖p.2‖ := by ring
  have hclosed : IsClosed (ind '' K0) := by
    rw [← closure_subset_iff_isClosed]
    intro φ hφ
    have hpt : ∀ (F : ((K × StrongDual ℂ K) → ℂ) → ℂ), Continuous F →
        (∀ A : K →L[ℂ] K, ‖A‖ ≤ r → F (ind (ContinuousLinearMapWOT.ofCLM A)) = 0) →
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
      have hcl : IsClosed {ψ : (K × StrongDual ℂ K) → ℂ | ‖ψ (x, y)‖ ≤ r * ‖x‖ * ‖y‖} :=
        isClosed_le (continuous_norm.comp (continuous_apply (x, y))) continuous_const
      have hmem : φ ∈ closure {ψ : (K × StrongDual ℂ K) → ℂ | ‖ψ (x, y)‖ ≤ r * ‖x‖ * ‖y‖} := by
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
    let lfun : K → StrongDual ℂ K := fun x =>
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
    let Af : K → K := fun x => (InnerProductSpace.toDual ℂ K).symm (lfun x)
    have hAf_inner : ∀ x z : K, ⟪z, Af x⟫_ℂ = φ (x, innerSL ℂ z) := by
      intro x z
      have h1 : ⟪Af x, z⟫_ℂ = lfun x z := InnerProductSpace.toDual_symm_apply
      have h2 : ⟪z, Af x⟫_ℂ = star (⟪Af x, z⟫_ℂ) := (inner_conj_symm z (Af x)).symm
      rw [h2, h1]
      change star (star (φ (x, innerSL ℂ z))) = φ (x, innerSL ℂ z)
      exact star_star _
    let A : K →L[ℂ] K := LinearMap.mkContinuous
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
        have h1 : ‖Af x‖ = ‖lfun x‖ := (InnerProductSpace.toDual ℂ K).symm.norm_map _
        rw [h1]
        exact LinearMap.mkContinuous_norm_le _ (mul_nonneg hr (norm_nonneg x)) _)
    have hAn : ‖A‖ ≤ r := LinearMap.mkContinuous_norm_le _ hr _
    refine ⟨ContinuousLinearMapWOT.ofCLM A, ⟨A, by simpa [Metric.mem_closedBall] using hAn, rfl⟩, ?_⟩
    funext ⟨x, y⟩
    set z : K := (InnerProductSpace.toDual ℂ K).symm y
    have hy_eq : y = innerSL ℂ z := by
      ext w
      change y w = ⟪z, w⟫_ℂ
      exact (InnerProductSpace.toDual_symm_apply).symm
    rw [hy_eq]
    exact hAf_inner x z
  exact hB_cpct.of_isClosed_subset hclosed hsub

private lemma commute_units (F : StarSubalgebra ℂ (K →L[ℂ] K))
    [FiniteDimensional ℂ F] (X : K →L[ℂ] K)
    (hX : ∀ u : unitary F, X * (u.1 : K →L[ℂ] K) = (u.1 : K →L[ℂ] K) * X) :
    X ∈ Set.centralizer (F : Set (K →L[ℂ] K)) := by
  letI : CStarAlgebra F := StarSubalgebra.cstarAlgebra F
    (h_closed := F.toSubalgebra.toSubmodule.closed_of_finiteDimensional)
  let comm : F →ₗ[ℂ] (K →L[ℂ] K) :=
    { toFun := fun y => (y : K →L[ℂ] K) * X - X * (y : K →L[ℂ] K)
      map_add' := fun y z => by
        change ((y : K →L[ℂ] K) + z) * X - X * ((y : K →L[ℂ] K) + z) =
          ((y : K →L[ℂ] K) * X - X * y) + ((z : K →L[ℂ] K) * X - X * z)
        rw [add_mul, mul_add]; abel
      map_smul' := fun c y => by
        change (c • (y : K →L[ℂ] K)) * X - X * (c • (y : K →L[ℂ] K)) =
          c • ((y : K →L[ℂ] K) * X - X * y)
        rw [smul_mul_assoc, mul_smul_comm, smul_sub] }
  have hspan : Submodule.span ℂ (unitary F : Set F) ≤ LinearMap.ker comm := by
    apply Submodule.span_le.mpr
    intro u hu
    exact sub_eq_zero.mpr (hX ⟨u, hu⟩).symm
  rw [CStarAlgebra.span_unitary F] at hspan
  intro y hy
  exact sub_eq_zero.mp (hspan (show (⟨y, hy⟩ : F) ∈ ⊤ from trivial))

private lemma average_stage (F U : StarSubalgebra ℂ (K →L[ℂ] K))
    [FiniteDimensional ℂ F]
    (hFU : (F : Set (K →L[ℂ] K)) ⊆ Set.centralizer (U : Set (K →L[ℂ] K)))
    (T : K →L[ℂ] K) (r : ℝ) (hr : 0 ≤ r)
    (hT : T ∈ Set.centralizer (U : Set (K →L[ℂ] K)))
    (hbound : ∀ x ∈ F, ‖T * x - x * T‖ ≤ r * ‖x‖) :
    ∃ X ∈ Set.centralizer (F : Set (K →L[ℂ] K)),
      X ∈ Set.centralizer (U : Set (K →L[ℂ] K)) ∧ ‖T - X‖ ≤ r := by
  have : ProperSpace F := ProperSpace.of_locallyCompactSpace ℂ
  have hU_closed : IsClosed (unitary F : Set F) := by
    have heq : (unitary F : Set F) =
        {u : F | star u * u = 1} ∩ {u : F | u * star u = 1} := by
      ext u; exact Unitary.mem_iff
    rw [heq]
    exact (isClosed_eq (continuous_star.mul continuous_id) continuous_const).inter
      (isClosed_eq (continuous_id.mul continuous_star) continuous_const)
  have hU_sub : (unitary F : Set F) ⊆ Metric.closedBall (0 : F) 1 := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsu : star (u : K →L[ℂ] K) * (u : K →L[ℂ] K) = 1 :=
      congrArg Subtype.val (Unitary.mem_iff.mp hu).1
    exact norm_le_one_of_star_mul_eq_one hsu
  have hU_compact : IsCompact (unitary F : Set F) :=
    (isCompact_closedBall (0 : F) 1).of_isClosed_subset hU_closed hU_sub
  have : CompactSpace (unitary F) := isCompact_iff_compactSpace.mp hU_compact
  have : IsTopologicalGroup (unitary F) :=
    { continuous_mul := continuous_induced_rng.mpr
        ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp continuous_snd))
      continuous_inv := continuous_induced_rng.mpr
        (continuous_star.comp continuous_subtype_val) }
  let : MeasurableSpace (unitary F) := borel (unitary F)
  have : BorelSpace (unitary F) := ⟨rfl⟩
  let K0 : TopologicalSpace.PositiveCompacts (unitary F) :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μ : Measure (unitary F) := Measure.haarMeasure K0
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  let f : unitary F → (K →L[ℂ] K) := fun u => (u.1 : K →L[ℂ] K) * T * star (u.1 : K →L[ℂ] K)
  have hval_cont : Continuous (fun u : unitary F => (u.1 : K →L[ℂ] K)) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hf_cont : Continuous f :=
    (hval_cont.mul continuous_const).mul (continuous_star.comp hval_cont)
  have hf_int : Integrable f μ :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let X : K →L[ℂ] K := ∫ u, f u ∂μ
  have hX_unitary : ∀ v : unitary F, X * (v.1 : K →L[ℂ] K) = (v.1 : K →L[ℂ] K) * X := by
    intro v
    let v₀ : K →L[ℂ] K := v.1
    let conj := ContinuousLinearMap.mulLeftRight ℂ (K →L[ℂ] K) v₀ (star v₀)
    have hconj : (v.1 : K →L[ℂ] K) * X * star (v.1 : K →L[ℂ] K) = X := by
      calc (v.1 : K →L[ℂ] K) * X * star (v.1 : K →L[ℂ] K)
          = conj (∫ u, f u ∂μ) := rfl
        _ = ∫ u, conj (f u) ∂μ :=
            (conj.integral_comp_comm hf_int).symm
        _ = ∫ u, f (v * u) ∂μ := by
            congr 1
            funext u
            change (v.1 : K →L[ℂ] K) * ((u.1 : K →L[ℂ] K) * T * star (u.1 : K →L[ℂ] K)) *
                star (v.1 : K →L[ℂ] K) =
              ((v.1 : K →L[ℂ] K) * (u.1 : K →L[ℂ] K)) * T *
                star ((v.1 : K →L[ℂ] K) * (u.1 : K →L[ℂ] K))
            rw [star_mul]
            simp only [mul_assoc]
        _ = ∫ u, f u ∂μ := MeasureTheory.integral_mul_left_eq_self f v
        _ = X := rfl
    have hv_star : star (v.1 : K →L[ℂ] K) * (v.1 : K →L[ℂ] K) = 1 :=
      congrArg Subtype.val (Unitary.mem_iff.mp v.2).1
    calc X * (v.1 : K →L[ℂ] K)
        = ((v.1 : K →L[ℂ] K) * X * star (v.1 : K →L[ℂ] K)) * (v.1 : K →L[ℂ] K) := by rw [hconj]
      _ = (v.1 : K →L[ℂ] K) * X * (star (v.1 : K →L[ℂ] K) * (v.1 : K →L[ℂ] K)) := by
          simp only [mul_assoc]
      _ = (v.1 : K →L[ℂ] K) * X := by rw [hv_star, mul_one]

  refine ⟨X, commute_units F X hX_unitary, ?_, ?_⟩
  · intro y hy
    let L := ContinuousLinearMap.mul ℂ (K →L[ℂ] K) y
    let R := (ContinuousLinearMap.mul ℂ (K →L[ℂ] K)).flip y
    change L (∫ u, f u ∂μ) = R (∫ u, f u ∂μ)
    rw [← L.integral_comp_comm hf_int, ← R.integral_comp_comm hf_int]
    congr 1
    funext u
    let a : K →L[ℂ] K := u.1
    have hya : y * a = a * y := hFU u.1.2 y hy
    have hyas : y * star a = star a * y := hFU (star_mem u.1.2) y hy
    change y * (a * T * star a) = (a * T * star a) * y
    calc
      _ = (y * a) * T * star a := by simp only [mul_assoc]
      _ = a * (y * T) * star a := by rw [hya, mul_assoc a y T]
      _ = a * T * (y * star a) := by simp only [hT y hy, mul_assoc]
      _ = _ := by rw [hyas, ← mul_assoc]
  · have hT_int : ∫ _ : unitary F, T ∂μ = T := by simp
    have hdiff_eq : T - X = ∫ u, (T - f u) ∂μ := by
      rw [MeasureTheory.integral_sub (MeasureTheory.integrable_const T) hf_int, hT_int]
    have hpt_le : ∀ u : unitary F, ‖T - f u‖ ≤ r := by
      intro u
      let a : K →L[ℂ] K := u.1
      have hu_left : a * star a = 1 :=
        congrArg Subtype.val (Unitary.mem_iff.mp u.2).2
      have hu_right : star a * a = 1 :=
        congrArg Subtype.val (Unitary.mem_iff.mp u.2).1
      have haU : a ∈ unitary (K →L[ℂ] K) := Unitary.mem_iff.mpr ⟨hu_right, hu_left⟩
      have hrew : T - f u = (T * a - a * T) * star a := by
        change T - a * T * star a = _
        rw [sub_mul, mul_assoc T, hu_left, mul_one]
      rw [hrew, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem haU)]
      exact (hbound a u.1.2).trans (by
        simpa using mul_le_mul_of_nonneg_left (norm_le_one_of_star_mul_eq_one hu_right) hr)
    have hint_norm : Integrable (fun u : unitary F => ‖T - f u‖) μ :=
      ((continuous_const.sub hf_cont).norm).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hdiff_eq]
    exact (norm_integral_le_integral_norm _).trans
      ((integral_mono hint_norm (integrable_const r) hpt_le).trans (by simp))

end

end OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3

open OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3 in
theorem OMA.solution : OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1.H3 := by
  intro K _ _ _ U C T r hr hmono hfd hCU hT hbound
  have happrox : ∀ j, ∃ X ∈ Set.centralizer (C j : Set (K →L[ℂ] K)),
      X ∈ Set.centralizer (U : Set (K →L[ℂ] K)) ∧ ‖T - X‖ ≤ r := by
    intro j
    let _ := hfd j
    exact average_stage (C j) U (hCU j) T r hr hT (hbound j)
  choose X hXC hXU hXnorm using happrox
  let seq : ℕ → (K →WOT[ℂ] K) := fun j => ContinuousLinearMapWOT.ofCLM (X j)
  let ball : Set (K →WOT[ℂ] K) := ContinuousLinearMapWOT.ofCLM '' Metric.closedBall T r
  have hseq : Filter.map seq Filter.atTop ≤ Filter.principal ball := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    filter_upwards with j
    refine ⟨X j, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    exact hXnorm j
  obtain ⟨A, ⟨S, hSball, rfl⟩, hclust⟩ :=
    (isCompact_closedBall_wot T hr).exists_mapClusterPt hseq
  have closed_of_eventual (D : Set (K →L[ℂ] K))
      (hD : ∀ᶠ j in Filter.atTop, X j ∈ Set.centralizer D) : S ∈ Set.centralizer D := by
    let Z : Set (K →WOT[ℂ] K) := ContinuousLinearMapWOT.ofCLM '' Set.centralizer D
    have hZ : Z ∈ Filter.map seq Filter.atTop := by
      rw [Filter.mem_map]
      filter_upwards [hD] with j hj
      exact ⟨X j, hj, rfl⟩
    have hmem : ContinuousLinearMapWOT.ofCLM S ∈ closure Z := by
      rw [mem_closure_iff_clusterPt]
      exact ClusterPt.mono hclust (Filter.le_principal_iff.mpr hZ)
    rw [(isClosed_centralizer_wot D).closure_eq] at hmem
    obtain ⟨Y, hY, hYS⟩ := hmem
    have heq : Y = S := congrArg ContinuousLinearMapWOT.toCLM hYS
    simpa only [heq] using hY
  refine ⟨S, closed_of_eventual U (Filter.Eventually.of_forall hXU), ?_, ?_⟩
  · intro k
    apply closed_of_eventual (C k)
    filter_upwards [Filter.eventually_ge_atTop k] with j hj
    intro y hy
    exact hXC j y (hmono hj hy)
  · rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hSball
    exact hSball
