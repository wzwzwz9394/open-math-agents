import OMAReductions.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2

open scoped InnerProductSpace ComplexOrder Topology
open ContinuousLinearMap

noncomputable section

variable {E B : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]

private def orbit (S : StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) : S →ₗ[ℂ] E where
  toFun x := x.1 Ω
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem orbit_invariant (S : StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E)
    (x : S) (ξ : (orbit S Ω).range.topologicalClosure) :
    x.1 ξ.1 ∈ (orbit S Ω).range.topologicalClosure := by
  refine (isClosed_closure.preimage x.1.continuous).closure_subset_iff.mpr ?_ ξ.2
  rintro _ ⟨y, rfl⟩
  exact subset_closure ⟨x * y, rfl⟩

private def restriction (S : StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) :
    S →⋆ₐ[ℂ] ((orbit S Ω).range.topologicalClosure →L[ℂ] (orbit S Ω).range.topologicalClosure) where
  toFun x := x.1.restrict (fun ξ hξ => orbit_invariant S Ω x ⟨ξ, hξ⟩)
  map_one' := by ext ξ; rfl
  map_mul' _ _ := by ext ξ; rfl
  map_zero' := by ext ξ; rfl
  map_add' _ _ := by ext ξ; rfl
  commutes' c := by ext ξ; rfl
  map_star' x := by
    apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
    intro ξ η
    change ⟪star x.1 ξ.1, η.1⟫_ℂ = ⟪ξ.1, x.1 η.1⟫_ℂ
    rw [star_eq_adjoint, adjoint_inner_left]

private def compression (W : B →ₗᵢ[ℂ] E) (X : E →L[ℂ] E) : B →L[ℂ] B :=
  W.toContinuousLinearMap.adjoint.comp (X.comp W.toContinuousLinearMap)

private theorem adjoint_action (W : B →ₗᵢ[ℂ] E) (x : E →L[ℂ] E) (y : B →L[ℂ] B)
    (h : ∀ ξ, star x (W ξ) = W (star y ξ)) (ξ : E) :
    W.toContinuousLinearMap.adjoint (x ξ) = y (W.toContinuousLinearMap.adjoint ξ) := by
  let I := W.toContinuousLinearMap
  have he : (star x).comp I = I.comp (star y) := by ext z; exact h z
  have he' : I.adjoint.comp x = y.comp I.adjoint := by
    simpa only [adjoint_comp, star_eq_adjoint, adjoint_adjoint] using congrArg adjoint he
  exact DFunLike.congr_fun he' ξ

private theorem compress_comm (W : B →ₗᵢ[ℂ] E) (x X : E →L[ℂ] E) (y : B →L[ℂ] B)
    (h : ∀ ξ, x (W ξ) = W (y ξ))
    (hs : ∀ ξ, star x (W ξ) = W (star y ξ))
    (hx : x * X = X * x) : y * compression W X = compression W X * y := by
  ext ξ
  change y (W.toContinuousLinearMap.adjoint (X (W ξ))) =
    W.toContinuousLinearMap.adjoint (X (W (y ξ)))
  rw [← adjoint_action W x y hs, ← h]
  exact congrArg W.toContinuousLinearMap.adjoint (DFunLike.congr_fun hx (W ξ))

private theorem norm_commuting_action (W : B →ₗᵢ[ℂ] E) (X : E →L[ℂ] E) (T : B →L[ℂ] B)
    (h : Commute (compression W (star X * X)) T) (ξ : B) :
    ‖X (W (T ξ))‖ ≤ ‖T‖ * ‖X (W ξ)‖ := by
  let V := X.comp W.toContinuousLinearMap
  let A := V.adjoint.comp V
  have hA : A = compression W (star X * X) := by
    simp only [A, V, compression, adjoint_comp, star_eq_adjoint, mul_def, comp_assoc]
  have hpos : 0 ≤ A := (ContinuousLinearMap.nonneg_iff_isPositive A).mpr
    (ContinuousLinearMap.isPositive_adjoint_comp_self V)
  let R := CFC.sqrt A
  have hR : R * R = A := by simpa only [pow_two] using CFC.sq_sqrt A hpos
  have hRs : star R = R := (CFC.sqrt_nonneg A).star_eq
  have hRT : Commute R T := by
    have hh : Commute A T := hA ▸ h
    change Commute (CFC.sqrt A) T
    rw [CFC.sqrt_eq_cfc]
    exact hh.cfc_nnreal _
  have hnorm (z : B) : ‖X (W z)‖ = ‖R z‖ := by
    have he : ⟪A z, z⟫_ℂ = ⟪V z, V z⟫_ℂ := adjoint_inner_left V z (V z)
    have he' : ⟪A z, z⟫_ℂ = ⟪R z, R z⟫_ℂ := by
      rw [← hR]
      change ⟪R (R z), z⟫_ℂ = ⟪R z, R z⟫_ℂ
      have ha : R.adjoint = R := hRs
      simpa only [ha] using adjoint_inner_left R z (R z)
    have hsq : ‖V z‖ ^ 2 = ‖R z‖ ^ 2 := by
      have heq := he.symm.trans he'
      simp only [inner_self_eq_norm_sq_to_K] at heq
      exact_mod_cast heq
    change ‖V z‖ = ‖R z‖
    nlinarith [norm_nonneg (V z), norm_nonneg (R z)]
  have hRTξ : R (T ξ) = T (R ξ) := DFunLike.congr_fun hRT.eq ξ
  rw [hnorm (T ξ), hnorm ξ, hRTξ]
  exact T.le_opNorm _

private theorem separating (M : StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E)
    (htr : ∀ x ∈ M, ∀ y ∈ M, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (hden : DenseRange (orbit M Ω)) {x : E →L[ℂ] E} (hx : x ∈ M) (h : x Ω = 0) : x = 0 := by
  have ht {z : E →L[ℂ] E} (hz : z ∈ M) : ‖star z Ω‖ = ‖z Ω‖ := by
    have he := htr (star z) (star_mem hz) z hz
    have hv (a : E →L[ℂ] E) : ⟪(star a * a) Ω, Ω⟫_ℂ = ⟪a Ω, a Ω⟫_ℂ := by
      change ⟪star a (a Ω), Ω⟫_ℂ = _
      rw [star_eq_adjoint, adjoint_inner_left]
    have he' : ⟪star z Ω, star z Ω⟫_ℂ = ⟪z Ω, z Ω⟫_ℂ := by
      calc
        _ = ⟪(star (star z) * star z) Ω, Ω⟫_ℂ := (hv (star z)).symm
        _ = ⟪(star z * z) Ω, Ω⟫_ℂ := by rw [star_star]; exact he.symm
        _ = _ := hv z
    have hh : ‖star z Ω‖ ^ 2 = ‖z Ω‖ ^ 2 := by
      simp only [inner_self_eq_norm_sq_to_K] at he'
      exact_mod_cast he'
    nlinarith [norm_nonneg (star z Ω), norm_nonneg (z Ω)]
  have hs : star x Ω = 0 := by
    apply norm_eq_zero.mp
    rw [ht hx, h, norm_zero]
  ext ξ
  change x ξ = 0
  refine hden.induction_on ξ (isClosed_eq x.continuous continuous_const) fun y => ?_
  change (x * y.1) Ω = 0
  apply norm_eq_zero.mp
  rw [← ht (M.mul_mem hx y.2), star_mul]
  change ‖star y.1 (star x Ω)‖ = 0
  rw [hs, map_zero, norm_zero]

private theorem commutant_cyclic (M : StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E)
    (h : ∀ x ∈ M, x Ω = 0 → x = 0)
    (hM : Set.centralizer (Set.centralizer (M : Set (E →L[ℂ] E))) = M) :
    DenseRange (orbit (StarSubalgebra.centralizer ℂ (M : Set (E →L[ℂ] E))) Ω) := by
  let N := StarSubalgebra.centralizer ℂ (M : Set (E →L[ℂ] E))
  have hN : (N : Set (E →L[ℂ] E)) = Set.centralizer (M : Set (E →L[ℂ] E)) := by
    rw [StarSubalgebra.coe_centralizer, StarMemClass.star_coe_eq, Set.union_self]
  let K := (orbit N Ω).range.topologicalClosure
  letI : CompleteSpace K := (orbit N Ω).range.isClosed_topologicalClosure.completeSpace_coe
  let W : K →ₗᵢ[ℂ] E := K.subtypeₗᵢ
  let Wc := W.toContinuousLinearMap
  let p := Wc.comp Wc.adjoint
  have hW (ζ : K) : Wc.adjoint (W ζ) = ζ := DFunLike.congr_fun W.adjoint_comp_self ζ
  have hpN : p ∈ M := by
    change p ∈ (M : Set (E →L[ℂ] E))
    rw [← hM, ← hN]
    intro x hx
    let y := restriction N Ω ⟨x, hx⟩
    have hx₁ (ζ : K) : x (W ζ) = W (y ζ) := rfl
    have hx₂ (ζ : K) : star x (W ζ) = W (star y ζ) := by
      rw [← map_star]
      rfl
    ext ξ
    change x (W (Wc.adjoint ξ)) = W (Wc.adjoint (x ξ))
    rw [adjoint_action W x y hx₂, hx₁]
  have hΩ : Ω ∈ K := subset_closure ⟨1, rfl⟩
  have hpΩ : p Ω = Ω := congrArg W (hW ⟨Ω, hΩ⟩)
  have he := h (1 - p) (M.sub_mem M.one_mem hpN) (by change Ω - p Ω = 0; rw [hpΩ, sub_self])
  have hp : p = 1 := (sub_eq_zero.mp he).symm
  intro ξ
  have hx : p ξ = ξ := DFunLike.congr_fun hp ξ
  have hmem : p ξ ∈ K := (Wc.adjoint ξ).2
  rwa [hx] at hmem

private theorem dense_from_commutant {M N : StarSubalgebra ℂ (E →L[ℂ] E)} (hNM : N ≤ M) (Ω : E)
    (hM : DenseRange (orbit (StarSubalgebra.centralizer ℂ (M : Set (E →L[ℂ] E))) Ω)) :
    DenseRange (orbit (StarSubalgebra.centralizer ℂ (N : Set (E →L[ℂ] E))) Ω) := by
  refine hM.mono ?_
  rintro ξ ⟨x, rfl⟩
  exact ⟨⟨x.1, StarSubalgebra.centralizer_le ℂ _ _ hNM x.2⟩, rfl⟩

theorem restrict_tracial : OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro E _ _ _
  dsimp only
  intro M L Ω _hΩ htr hcyc hM hL hLM
  let O := E →L[ℂ] E
  let B := (orbit L Ω).range.topologicalClosure
  letI : CompleteSpace B := (orbit L Ω).range.isClosed_topologicalClosure.completeSpace_coe
  let W : B →ₗᵢ[ℂ] E := B.subtypeₗᵢ
  let ζ : B := ⟨Ω, subset_closure ⟨1, rfl⟩⟩
  let g := restriction L Ω
  have hcyc' : DenseRange (orbit M Ω) := hcyc.mono (by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩)
  have hMd : DenseRange (orbit (StarSubalgebra.centralizer ℂ (M : Set O)) Ω) :=
    commutant_cyclic M Ω (fun x hx => separating M Ω htr hcyc' hx) hM
  have hξ (x : L) (ξ : B) : x.1 (W ξ) = W (g x ξ) := rfl
  have hξs (x : L) (ξ : B) : star x.1 (W ξ) = W (star (g x) ξ) := by rw [← map_star]; rfl
  refine ⟨B, inferInstance, inferInstance, inferInstance, W, ζ, g, rfl, ?_, hξ, ?_, ?_⟩
  · intro x
    change ‖g x‖ = ‖x.1‖
    apply le_antisymm
    · exact opNorm_le_bound (g x) (M := ‖x.1‖) (by positivity) fun ξ => by
        rw [← W.norm_map (g x ξ), ← hξ]
        simpa only [W.norm_map] using x.1.le_opNorm (W ξ)
    · change ‖x.1‖ ≤ ‖g x‖
      apply opNorm_le_bound x.1 (M := ‖g x‖) (by positivity)
      intro ξ
      refine hMd.induction_on ξ (isClosed_le x.1.continuous.norm (continuous_const.mul continuous_norm)) fun X => ?_
      have hC' : ((StarSubalgebra.centralizer ℂ (M : Set O)) : Set O) = Set.centralizer (M : Set O) := by
        rw [StarSubalgebra.coe_centralizer, StarMemClass.star_coe_eq, Set.union_self]
      have hX : X.1 ∈ Set.centralizer (M : Set O) := hC' ▸ X.2
      have hXs : (star X.1) ∈ Set.centralizer (M : Set O) := hC' ▸ (star X).2
      have hc : Commute (compression W (star X.1 * X.1)) (g x) := by
        apply Commute.symm
        exact compress_comm W x.1 (star X.1 * X.1) (g x) (hξ x) (hξs x)
          ((show Commute x.1 (star X.1) from hXs _ (hLM x.2)).mul_right (hX _ (hLM x.2)))
      have hh := norm_commuting_action W X.1 (g x) hc ζ
      rw [← hξ, show W ζ = Ω from rfl] at hh
      change ‖x.1 (X.1 Ω)‖ ≤ _
      have he : x.1 (X.1 Ω) = X.1 (x.1 Ω) := DFunLike.congr_fun (hX _ (hLM x.2)) Ω
      rwa [he]
  · apply Subtype.dense_iff.mpr
    have he : Subtype.val '' Set.range (fun a : L => g a ζ) = Set.range (orbit L Ω) := by
      ext ξ
      constructor
      · rintro ⟨η, ⟨a, rfl⟩, rfl⟩
        exact ⟨a, rfl⟩
      · rintro ⟨a, rfl⟩
        exact ⟨g a ζ, ⟨a, rfl⟩, rfl⟩
    intro ξ hξ
    have hξ' : ξ ∈ closure (Set.range (orbit L Ω)) := hξ
    exact he.symm ▸ hξ'
  · intro N hNL s hs
    let C := StarSubalgebra.centralizer ℂ (N : Set O)
    have hC : (C : Set O) = Set.centralizer (N : Set O) := by
      rw [StarSubalgebra.coe_centralizer, StarMemClass.star_coe_eq, Set.union_self]
    have hCd : DenseRange (orbit C Ω) := dense_from_commutant (hNL.trans hLM) Ω hMd
    let r : N →⋆ₐ[ℂ] (B →L[ℂ] B) := g.comp (N.subtype.codRestrict L fun x => hNL x.2)
    have hr (x : N) (ξ : B) : x.1 (W ξ) = W (r x ξ) := rfl
    have hrs (x : N) (ξ : B) : star x.1 (W ξ) = W (star (r x) ξ) := hξs ⟨x.1, hNL x.2⟩ ξ
    have hcomm {X : O} (hx : X ∈ C) (x : N) :
        r x * compression W X = compression W X * r x :=
      compress_comm W x.1 X (r x) (hr x) (hrs x) ((show X ∈ Set.centralizer (N : Set O) from hC ▸ hx) x.1 x.2)
    have hW (ξ : B) : W.toContinuousLinearMap.adjoint (W ξ) = ξ :=
      DFunLike.congr_fun W.adjoint_comp_self ξ
    have hback {Y : B →L[ℂ] B} (hY : Y ∈ Set.centralizer (r '' s)) (x : N) :
        r x * Y = Y * r x := by
      let Z := W.toContinuousLinearMap.comp (Y.comp W.toContinuousLinearMap.adjoint)
      have hZ : Z ∈ Set.centralizer (Subtype.val '' s : Set O) := by
        rintro _ ⟨z, hz, rfl⟩
        ext ξ
        have he := DFunLike.congr_fun (hY _ ⟨z, hz, rfl⟩) (W.toContinuousLinearMap.adjoint ξ)
        change z.1 (W (Y (W.toContinuousLinearMap.adjoint ξ))) =
          W (Y (W.toContinuousLinearMap.adjoint (z.1 ξ)))
        rw [hr, adjoint_action W z.1 (r z) (hrs z)]
        exact congrArg W he
      have hx : x.1 ∈ Set.centralizer (Set.centralizer (Subtype.val '' s : Set O)) := by
        rw [hs]
        exact x.2
      apply ContinuousLinearMap.ext
      intro ξ
      apply W.injective
      have hh := DFunLike.congr_fun (hx Z hZ) (W ξ)
      change W (Y (W.toContinuousLinearMap.adjoint (x.1 (W ξ)))) =
        x.1 (W (Y (W.toContinuousLinearMap.adjoint (W ξ)))) at hh
      simp only [hr, hW] at hh
      exact hh.symm
    change Set.centralizer (Set.centralizer (r '' s)) = Set.range r
    ext T
    constructor
    · intro hT
      have hbound (X : C) : ‖X.1 (W (T ζ))‖ ≤ ‖T‖ * ‖X.1 Ω‖ := by
        apply norm_commuting_action W X.1 T _ ζ
        apply hT
        rintro _ ⟨x, hx, rfl⟩
        have hx' : star X.1 ∈ C := (star X).2
        exact hcomm (C.mul_mem hx' X.2) x
      let F := (orbit C (W (T ζ))).extendOfNorm (orbit C Ω)
      have hF (X : C) : F (X.1 Ω) = X.1 (W (T ζ)) :=
        LinearMap.extendOfNorm_eq hCd ⟨‖T‖, hbound⟩ X
      have hFN : F ∈ N := by
        change F ∈ (N : Set O)
        rw [← hs]
        intro X hX
        have hX' : X ∈ C := by
          change X ∈ (C : Set O)
          rw [hC, ← hs, Set.centralizer_centralizer_centralizer]
          exact hX
        ext ξ
        refine hCd.induction_on ξ (isClosed_eq (by fun_prop) (by fun_prop)) fun a => ?_
        change X (F (a.1 Ω)) = F ((X * a.1) Ω)
        rw [hF a, hF (⟨X * a.1, C.mul_mem hX' a.2⟩ : C)]
        rfl
      refine ⟨⟨F, hFN⟩, ?_⟩
      have hζ : r ⟨F, hFN⟩ ζ = T ζ := W.injective (by
        rw [← hr]
        exact hF (1 : C))
      have hd : DenseRange (fun X : C => compression W X.1 ζ) := by
        have hsurj : Function.Surjective W.toContinuousLinearMap.adjoint :=
          fun ξ => ⟨W ξ, hW ξ⟩
        exact (hsurj.denseRange.comp hCd W.toContinuousLinearMap.adjoint.continuous)
      apply ContinuousLinearMap.ext
      intro ξ
      refine hd.induction_on ξ (isClosed_eq (r ⟨F, hFN⟩).continuous T.continuous) fun X => ?_
      have ha := DFunLike.congr_fun (hcomm X.2 ⟨F, hFN⟩) ζ
      have hb := DFunLike.congr_fun (hT _ (by
        rintro _ ⟨x, hx, rfl⟩
        exact hcomm X.2 x)) ζ
      change r ⟨F, hFN⟩ (compression W X.1 ζ) = T (compression W X.1 ζ)
      exact ha.trans ((congrArg (compression W X.1) hζ).trans hb)
    · rintro ⟨x, rfl⟩ Y hY
      exact (hback hY x).symm

end

end OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1.H2 :=
  OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2.restrict_tracial
