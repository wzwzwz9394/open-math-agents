import OMAReductions.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1

open scoped InnerProductSpace ENNReal ComplexOrder Topology
open ContinuousLinearMap Filter

noncomputable section

variable {E B U : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]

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

private theorem coe_cent (S : StarSubalgebra ℂ (E →L[ℂ] E)) :
    ((StarSubalgebra.centralizer ℂ (S : Set (E →L[ℂ] E)) : StarSubalgebra ℂ (E →L[ℂ] E)) :
      Set (E →L[ℂ] E)) = Set.centralizer (S : Set (E →L[ℂ] E)) := by
  rw [StarSubalgebra.coe_centralizer, StarMemClass.star_coe_eq, Set.union_self]

private theorem inner_star (a : E →L[ℂ] E) (ξ η : E) : ⟪star a ξ, η⟫_ℂ = ⟪ξ, a η⟫_ℂ := by
  rw [star_eq_adjoint, adjoint_inner_left]

private theorem inner_star' (a : E →L[ℂ] E) (ξ η : E) : ⟪ξ, star a η⟫_ℂ = ⟪a ξ, η⟫_ℂ := by
  rw [star_eq_adjoint, adjoint_inner_right]

section Density
open Complex

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private def diagOp (n : ℕ) (X : K →L[ℂ] K) :
    PiLp 2 (fun _ : Fin n => K) →L[ℂ] PiLp 2 (fun _ : Fin n => K) :=
  LinearMap.mkContinuous
    { toFun := fun w => WithLp.toLp 2 (fun i => X (w i))
      map_add' := fun w₁ w₂ => by ext i; simp
      map_smul' := fun c w => by ext i; simp }
    ‖X‖
    (fun w => by
      have hsq : ‖WithLp.toLp 2 (fun i : Fin n => X (w i))‖ ^ 2 ≤ (‖X‖ * ‖w‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        have hle := X.le_opNorm (w i)
        rw [← mul_pow]
        exact sq_le_sq' (by linarith [norm_nonneg (X (w i)), mul_nonneg (norm_nonneg X) (norm_nonneg (w i))]) hle
      have hnn1 : 0 ≤ ‖WithLp.toLp 2 (fun i : Fin n => X (w i))‖ := norm_nonneg _
      have hnn2 : 0 ≤ ‖X‖ * ‖w‖ := mul_nonneg (norm_nonneg X) (norm_nonneg w)
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      nlinarith)

private lemma diagOp_mul (n : ℕ) (X Y : K →L[ℂ] K) :
    diagOp n (X * Y) = diagOp n X * diagOp n Y := by
  ext w i; rfl

private lemma diagOp_one (n : ℕ) : diagOp n (1 : K →L[ℂ] K) = 1 := by
  ext w i; rfl

private lemma diagOp_adjoint (n : ℕ) (X : K →L[ℂ] K) :
    ContinuousLinearMap.adjoint (diagOp n X) = diagOp n (ContinuousLinearMap.adjoint X) := by
  apply ContinuousLinearMap.ext
  intro w₁
  apply ext_inner_right ℂ
  intro w₂
  rw [adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact (adjoint_inner_left X (w₂ i) (w₁ i)).symm

private lemma von_neumann_sot_dense
    (M : StarSubalgebra ℂ (K →L[ℂ] K))
    {Q : K →L[ℂ] K} (hQ : Q ∈ Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))))
    {m : ℕ} (v : Fin m → K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Z ∈ M, ∀ i : Fin m, ‖Z (v i) - Q (v i)‖ < δ := by
  set v_vec : PiLp 2 (fun _ : Fin m => K) := WithLp.toLp 2 v
  let L_gen : Set (PiLp 2 (fun _ : Fin m => K)) := {w | ∃ X ∈ M, w = diagOp m X v_vec}
  let L_sub : Submodule ℂ (PiLp 2 (fun _ : Fin m => K)) := (Submodule.span ℂ L_gen).topologicalClosure
  haveI : CompleteSpace L_sub := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  haveI : L_sub.HasOrthogonalProjection := inferInstance
  let P_L : PiLp 2 (fun _ : Fin m => K) →L[ℂ] PiLp 2 (fun _ : Fin m => K) := L_sub.starProjection
  have hL_inv : ∀ X ∈ M, ∀ z ∈ L_sub, diagOp m X z ∈ L_sub := by
    intro X hX z hz
    have hpre : (Submodule.span ℂ L_gen : Set _) ⊆ (diagOp m X) ⁻¹' (L_sub : Set _) := by
      intro w hw
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb => by simp only [Set.mem_preimage, map_add]; exact L_sub.add_mem ha hb)
        (fun c a _ ha => by simp only [Set.mem_preimage, map_smul]; exact L_sub.smul_mem c ha) hw
      rintro _ ⟨Y, hY, rfl⟩
      show diagOp m X (diagOp m Y v_vec) ∈ L_sub
      have hmul : diagOp m X (diagOp m Y v_vec) = diagOp m (X * Y) v_vec := by
        rw [diagOp_mul]; rfl
      rw [hmul]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨X * Y, M.mul_mem hX hY, rfl⟩)
    have hcl : IsClosed ((diagOp m X) ⁻¹' (L_sub : Set _)) :=
      (Submodule.isClosed_topologicalClosure _).preimage (diagOp m X).continuous
    have := closure_mono hpre hz
    rwa [hcl.closure_eq] at this
  have hP_comm : ∀ X ∈ M, Commute P_L (diagOp m X) := by
    intro X hX
    have hL_orth_inv : ∀ z ∈ L_subᗮ, diagOp m X z ∈ L_subᗮ := by
      intro z hz w hw
      have hXw : diagOp m (star X) w ∈ L_sub := hL_inv (star X) (star_mem hX) w hw
      have hadj : ContinuousLinearMap.adjoint (diagOp m X) w = diagOp m (star X) w := by
        rw [diagOp_adjoint]; rfl
      calc ⟪w, diagOp m X z⟫_ℂ = ⟪ContinuousLinearMap.adjoint (diagOp m X) w, z⟫_ℂ :=
            (adjoint_inner_left _ _ _).symm
        _ = ⟪diagOp m (star X) w, z⟫_ℂ := by rw [hadj]
        _ = 0 := hz _ hXw
    apply ContinuousLinearMap.ext
    intro w
    set p := P_L w
    set q := w - p
    have hp : p ∈ L_sub := Submodule.starProjection_apply_mem L_sub w
    have hq : q ∈ L_subᗮ := Submodule.sub_starProjection_mem_orthogonal w
    have hw : w = p + q := (add_sub_cancel p w).symm
    have hXq0 : P_L (diagOp m X q) = 0 := L_sub.starProjection_apply_eq_zero_iff.mpr (hL_orth_inv q hq)
    have hPq0 : P_L q = 0 := L_sub.starProjection_apply_eq_zero_iff.mpr hq
    have hPp : P_L p = p := Submodule.starProjection_eq_self_iff.mpr hp
    have hPXp : P_L (diagOp m X p) = diagOp m X p := Submodule.starProjection_eq_self_iff.mpr (hL_inv X hX p hp)
    change P_L (diagOp m X w) = diagOp m X (P_L w)
    rw [hw, map_add, map_add, map_add, hPXp, hXq0, add_zero, hPp, hPq0, add_zero]
  let incl : Fin m → (K →L[ℂ] PiLp 2 (fun _ : Fin m => K)) := fun j =>
    LinearMap.mkContinuous
      { toFun := fun x => WithLp.toLp 2 (Pi.single (M := fun _ => K) j x)
        map_add' := fun x y => by
          ext i; simp only [PiLp.add_apply, PiLp.toLp_apply, Pi.single_apply]; split_ifs <;> simp
        map_smul' := fun c x => by
          ext i; simp only [PiLp.smul_apply, PiLp.toLp_apply, Pi.single_apply]; split_ifs <;> simp }
      1
      (fun x => by
        rw [one_mul]
        have hsq : ‖WithLp.toLp 2 (Pi.single (M := fun _ => K) j x)‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [Pi.single_eq_of_ne hij]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        have h1 : 0 ≤ ‖WithLp.toLp 2 (Pi.single (M := fun _ => K) j x)‖ := norm_nonneg _
        have h2 : 0 ≤ ‖x‖ := norm_nonneg x
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        nlinarith)
  let proj : Fin m → (PiLp 2 (fun _ : Fin m => K) →L[ℂ] K) := fun i =>
    LinearMap.mkContinuous
      { toFun := fun w => w i
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1
      (fun w => by
        rw [one_mul]
        have hsq : ‖w i‖ ^ 2 ≤ ‖w‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          exact Finset.single_le_sum (f := fun k => ‖w k‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
        have h1 : 0 ≤ ‖w i‖ := norm_nonneg _
        have h2 : 0 ≤ ‖w‖ := norm_nonneg w
        change ‖w i‖ ≤ ‖w‖
        nlinarith)
  let P_ij : Fin m → Fin m → (K →L[ℂ] K) := fun i j => (proj i).comp (P_L.comp (incl j))
  have hP_ij_cent : ∀ i j, P_ij i j ∈ Set.centralizer (M : Set (K →L[ℂ] K)) := by
    intro i j X hX
    ext x
    have h1 : diagOp m X (incl j x) = incl j (X x) := by
      ext k; simp only [diagOp, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
        incl, PiLp.toLp_apply, Pi.single_apply]; split_ifs <;> simp
    have h2 : proj i (diagOp m X (P_L (incl j x))) = X (proj i (P_L (incl j x))) := rfl
    have hcomm := congrArg (fun f : PiLp 2 (fun _ : Fin m => K) →L[ℂ] PiLp 2 (fun _ : Fin m => K) =>
      f (incl j x)) (hP_comm X hX).eq
    change X (proj i (P_L (incl j x))) = proj i (P_L (incl j (X x)))
    rw [← h2, ← h1]
    exact congrArg (proj i) hcomm.symm
  have hP_entry : ∀ w i, P_L w i = ∑ j : Fin m, P_ij i j (w j) := by
    intro w i
    have hw_sum : w = ∑ j : Fin m, incl j (w j) := by
      ext k
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single k]
      · simp [incl]
      · intro j _ hjk
        change (WithLp.toLp 2 (Pi.single (M := fun _ => K) j (w j))).ofLp k = 0
        simp [Pi.single_eq_of_ne (Ne.symm hjk)]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    conv_lhs => rw [hw_sum, map_sum]
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    rfl
  have hPQ_comm : P_L (diagOp m Q v_vec) = diagOp m Q (P_L v_vec) := by
    ext i
    rw [hP_entry (diagOp m Q v_vec) i]
    change ∑ j : Fin m, P_ij i j (Q (v j)) = Q (P_L v_vec i)
    rw [hP_entry v_vec i, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hcomm := hQ (P_ij i j) (hP_ij_cent i j)
    exact congrArg (fun f : K →L[ℂ] K => f (v j)) hcomm
  have hv_mem : v_vec ∈ L_sub :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, M.one_mem, by simp [diagOp_one]⟩)
  have hQv_mem : diagOp m Q v_vec ∈ L_sub := by
    rw [← Submodule.starProjection_eq_self_iff]
    rw [hPQ_comm, Submodule.starProjection_eq_self_iff.mpr hv_mem]
  -- Since diagOp m Q v_vec ∈ closure (span L_gen) and span L_gen = L_gen
  have hspan_eq : (Submodule.span ℂ L_gen : Set (PiLp 2 (fun _ : Fin m => K))) = L_gen := by
    apply le_antisymm
    · intro w hw
      refine Submodule.span_induction (fun z hz => hz) ⟨0, M.zero_mem, by ext i; simp [diagOp]⟩ ?_ ?_ hw
      · rintro _ _ _ _ ⟨X, hX, rfl⟩ ⟨Y, hY, rfl⟩
        exact ⟨X + Y, M.add_mem hX hY, by ext i; simp [diagOp]⟩
      · rintro c _ _ ⟨X, hX, rfl⟩
        exact ⟨c • X, M.smul_mem hX c, by ext i; simp [diagOp]⟩
    · exact Submodule.subset_span
  have hQv_cl : diagOp m Q v_vec ∈ closure L_gen := by
    change diagOp m Q v_vec ∈ closure (Submodule.span ℂ L_gen : Set _) at hQv_mem
    rwa [hspan_eq] at hQv_mem
  rw [Metric.mem_closure_iff] at hQv_cl
  obtain ⟨_, ⟨Z, hZ, rfl⟩, hdist⟩ := hQv_cl δ hδ
  refine ⟨Z, hZ, fun i => ?_⟩
  have hle : ‖Z (v i) - Q (v i)‖ ≤ dist (diagOp m Q v_vec) (diagOp m Z v_vec) := by
    rw [dist_comm, dist_eq_norm]
    have hsq : ‖Z (v i) - Q (v i)‖ ^ 2 ≤ ‖diagOp m Z v_vec - diagOp m Q v_vec‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.single_le_sum (f := fun k => ‖(diagOp m Z v_vec - diagOp m Q v_vec) k‖ ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ i)
    have h1 : 0 ≤ ‖Z (v i) - Q (v i)‖ := norm_nonneg _
    have h2 : 0 ≤ ‖diagOp m Z v_vec - diagOp m Q v_vec‖ := norm_nonneg _
    nlinarith
  exact lt_of_le_of_lt hle hdist

private lemma selfAdjoint_sot_dense
    (M : StarSubalgebra ℂ (K →L[ℂ] K))
    {Q : K →L[ℂ] K} (hQ : Q ∈ Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))))
    (hQsa : IsSelfAdjoint Q)
    {m : ℕ} (v : Fin m → K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ X ∈ M, IsSelfAdjoint X ∧ ∀ i : Fin m, ‖X (v i) - Q (v i)‖ < δ := by
  set v_vec : PiLp 2 (fun _ : Fin m => K) := WithLp.toLp 2 v
  let L_sa : Set (PiLp 2 (fun _ : Fin m => K)) :=
    {w | ∃ X ∈ M, IsSelfAdjoint X ∧ w = diagOp m X v_vec}
  have hL_conv : Convex ℝ (closure L_sa) := by
    have hc : Convex ℝ L_sa := by
      rintro _ ⟨X, hX, hXsa, rfl⟩ _ ⟨Y, hY, hYsa, rfl⟩ a b _ _ _
      refine ⟨(a : ℂ) • X + (b : ℂ) • Y, M.add_mem (M.smul_mem hX _) (M.smul_mem hY _), ?_, ?_⟩
      · change star ((a : ℂ) • X + (b : ℂ) • Y) = (a : ℂ) • X + (b : ℂ) • Y
        rw [star_add, star_smul, star_smul, hXsa.star_eq, hYsa.star_eq]; simp
      · ext i; simp [diagOp, Complex.real_smul]
    exact hc.closure
  have hQv_mem : diagOp m Q v_vec ∈ closure L_sa := by
    by_contra hnot
    obtain ⟨f, u, hfu, hfQ⟩ :=
      geometric_hahn_banach_closed_point hL_conv isClosed_closure hnot
    have hf0 : ∀ z ∈ L_sa, f z = 0 := by
      intro z hz
      by_contra hfz
      have hscale : ∀ t : ℝ, t • z ∈ L_sa := by
        intro t
        rcases hz with ⟨X, hX, hXsa, rfl⟩
        refine ⟨(t : ℂ) • X, M.smul_mem hX _, ?_, by ext i; simp [diagOp, Complex.real_smul]⟩
        change star ((t : ℂ) • X) = (t : ℂ) • X
        rw [star_smul, hXsa.star_eq]; simp
      set t : ℝ := (u + 1) / f z
      have h1 := hfu (t • z) (subset_closure (hscale t))
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hfz] at h1
      linarith
    have h0_mem : (0 : PiLp 2 (fun _ : Fin m => K)) ∈ L_sa :=
      ⟨0, M.zero_mem, IsSelfAdjoint.zero _, by ext i; simp [diagOp]⟩
    have hu_pos : 0 < u := by have := hfu 0 (subset_closure h0_mem); rwa [map_zero] at this
    have hfQ_pos : 0 < f (diagOp m Q v_vec) := lt_trans hu_pos hfQ
    -- Represent real functional f as z ↦ re ⟪w, z⟫_ℂ
    let fC : StrongDual ℂ (PiLp 2 (fun _ : Fin m => K)) :=
      LinearMap.mkContinuous
        { toFun := fun z => ((f z : ℝ) : ℂ) - Complex.I * ((f (Complex.I • z) : ℝ) : ℂ)
          map_add' := fun z₁ z₂ => by simp [map_add]; ring
          map_smul' := fun c z => by
            have hI : Complex.I • (Complex.I • z) = -z := by
              rw [smul_smul, Complex.I_mul_I, neg_one_smul]
            have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
            have hreal : ∀ (r : ℝ) (x : PiLp 2 (fun _ : Fin m => K)), (r : ℂ) • x = r • x :=
              fun r x => by rw [← Complex.coe_algebraMap, algebraMap_smul]
            have hcz : c • z = c.re • z + c.im • (Complex.I • z) := by
              conv_lhs => rw [hc]
              rw [add_smul, mul_smul, hreal, hreal]
            have hIcz : Complex.I • (c • z) = c.re • (Complex.I • z) - c.im • z := by
              rw [hcz, smul_add, smul_comm Complex.I c.re, smul_comm Complex.I c.im, hI, smul_neg,
                sub_eq_add_neg]
            change ((f (c • z) : ℝ) : ℂ) - Complex.I * ((f (Complex.I • (c • z)) : ℝ) : ℂ) =
              c * (((f z : ℝ) : ℂ) - Complex.I * ((f (Complex.I • z) : ℝ) : ℂ))
            rw [hIcz, hcz, map_add, map_sub,
              f.map_smul c.re z, f.map_smul c.im (Complex.I • z),
              f.map_smul c.re (Complex.I • z), f.map_smul c.im z]
            simp only [smul_eq_mul]
            apply Complex.ext <;> simp <;> ring }
        (2 * ‖f‖)
        (fun z => by
          simp only [LinearMap.coe_mk, AddHom.coe_mk]
          have h1 : ‖((f z : ℝ) : ℂ)‖ ≤ ‖f‖ * ‖z‖ := by
            simpa using f.le_opNorm z
          have h2 : ‖Complex.I * ((f (Complex.I • z) : ℝ) : ℂ)‖ ≤ ‖f‖ * ‖z‖ := by
            rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
            have := f.le_opNorm (Complex.I • z)
            simpa [norm_smul] using this
          calc ‖((f z : ℝ) : ℂ) - Complex.I * ((f (Complex.I • z) : ℝ) : ℂ)‖
              ≤ ‖((f z : ℝ) : ℂ)‖ + ‖Complex.I * ((f (Complex.I • z) : ℝ) : ℂ)‖ := norm_sub_le _ _
            _ ≤ ‖f‖ * ‖z‖ + ‖f‖ * ‖z‖ := add_le_add h1 h2
            _ = 2 * ‖f‖ * ‖z‖ := by ring)
    set w : PiLp 2 (fun _ : Fin m => K) := (InnerProductSpace.toDual ℂ _).symm fC
    have hf_re : ∀ z, f z = (⟪w, z⟫_ℂ).re := by
      intro z
      have h1 : ⟪w, z⟫_ℂ = fC z := InnerProductSpace.toDual_symm_apply
      rw [h1]
      simp [fC]
    -- For every Z ∈ M, re ∑ i, (⟪w i, Z (v i)⟫ + ⟪Z (w i), v i⟫) = 0
    have hZ_zero : ∀ Z ∈ M,
        (∑ i : Fin m, (⟪w i, Z (v i)⟫_ℂ + ⟪Z (w i), v i⟫_ℂ)).re = 0 := by
      intro Z hZ
      have hZsa : IsSelfAdjoint (Z + star Z) := by
        change star (Z + star Z) = Z + star Z
        rw [star_add, star_star, add_comm]
      have hZstar : star Z ∈ M := star_mem (s := M) hZ
      have h0 := hf0 (diagOp m (Z + star Z) v_vec) ⟨Z + star Z, M.add_mem hZ hZstar, hZsa, rfl⟩
      rw [hf_re, PiLp.inner_apply] at h0
      have hsum : ∑ i : Fin m, ⟪w i, (Z + star Z) (v i)⟫_ℂ =
          ∑ i : Fin m, (⟪w i, Z (v i)⟫_ℂ + ⟪Z (w i), v i⟫_ℂ) := by
        apply Finset.sum_congr rfl; intro i _
        rw [add_apply, inner_add_right]
        congr 1
        exact adjoint_inner_right Z (w i) (v i)
      rw [← hsum]; exact h0
    -- Apply von_neumann_sot_dense to the 2m-tuple (v, w)
    let vw : Fin (m + m) → K := fun j =>
      if hj : j.val < m then v ⟨j.val, hj⟩ else w ⟨j.val - m, by omega⟩
    have hQ_zero : (∑ i : Fin m, (⟪w i, Q (v i)⟫_ℂ + ⟪Q (w i), v i⟫_ℂ)).re = 0 := by
      by_contra hne
      set ε : ℝ := |(∑ i : Fin m, (⟪w i, Q (v i)⟫_ℂ + ⟪Q (w i), v i⟫_ℂ)).re|
      have hε : 0 < ε := abs_pos.mpr hne
      set M_norm : ℝ := 1 + ∑ i : Fin m, (‖w i‖ + ‖v i‖)
      have hMn : 0 < M_norm := by
        have : 0 ≤ ∑ i : Fin m, (‖w i‖ + ‖v i‖) :=
          Finset.sum_nonneg fun i _ => add_nonneg (norm_nonneg _) (norm_nonneg _)
        linarith
      obtain ⟨Z, hZ, hZapprox⟩ := von_neumann_sot_dense M hQ vw (div_pos hε hMn)
      have hZv : ∀ i : Fin m, ‖Z (v i) - Q (v i)‖ < ε / M_norm := fun i => by
        have := hZapprox ⟨i.val, by omega⟩
        simpa [vw, i.isLt] using this
      have hZw : ∀ i : Fin m, ‖Z (w i) - Q (w i)‖ < ε / M_norm := fun i => by
        have := hZapprox ⟨m + i.val, by omega⟩
        have hnotlt : ¬ (m + i.val < m) := by omega
        simpa [vw, hnotlt] using this
      have hdiff : |(∑ i : Fin m, (⟪w i, Z (v i)⟫_ℂ + ⟪Z (w i), v i⟫_ℂ)).re -
          (∑ i : Fin m, (⟪w i, Q (v i)⟫_ℂ + ⟪Q (w i), v i⟫_ℂ)).re| < ε := by
        have hsub : (∑ i : Fin m, (⟪w i, Z (v i)⟫_ℂ + ⟪Z (w i), v i⟫_ℂ)) -
            (∑ i : Fin m, (⟪w i, Q (v i)⟫_ℂ + ⟪Q (w i), v i⟫_ℂ)) =
            ∑ i : Fin m, (⟪w i, Z (v i) - Q (v i)⟫_ℂ + ⟪Z (w i) - Q (w i), v i⟫_ℂ) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro i _
          rw [inner_sub_right, inner_sub_left]; ring
        rw [← Complex.sub_re, hsub]
        have hle1 : |(∑ i : Fin m, (⟪w i, Z (v i) - Q (v i)⟫_ℂ + ⟪Z (w i) - Q (w i), v i⟫_ℂ)).re| ≤
            ‖∑ i : Fin m, (⟪w i, Z (v i) - Q (v i)⟫_ℂ + ⟪Z (w i) - Q (w i), v i⟫_ℂ)‖ :=
          Complex.abs_re_le_norm _
        have hle2 : ‖∑ i : Fin m, (⟪w i, Z (v i) - Q (v i)⟫_ℂ + ⟪Z (w i) - Q (w i), v i⟫_ℂ)‖ ≤
            (∑ i : Fin m, (‖w i‖ + ‖v i‖)) * (ε / M_norm) := by
          rw [Finset.sum_mul]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          have ha : ‖⟪w i, Z (v i) - Q (v i)⟫_ℂ‖ ≤ ‖w i‖ * (ε / M_norm) :=
            (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hZv i).le (norm_nonneg _))
          have hb : ‖⟪Z (w i) - Q (w i), v i⟫_ℂ‖ ≤ ‖v i‖ * (ε / M_norm) := by
            have := (norm_inner_le_norm (𝕜 := ℂ) (Z (w i) - Q (w i)) (v i)).trans
              (mul_le_mul_of_nonneg_right (hZw i).le (norm_nonneg _))
            linarith
          exact (norm_add_le _ _).trans (by linarith)
        have hlt3 : (∑ i : Fin m, (‖w i‖ + ‖v i‖)) * (ε / M_norm) < ε := by
          rw [mul_div_assoc', div_lt_iff₀ hMn]
          have : ∑ i : Fin m, (‖w i‖ + ‖v i‖) < M_norm := by dsimp only [M_norm]; linarith
          nlinarith
        linarith
      rw [hZ_zero Z hZ, zero_sub, abs_neg] at hdiff
      exact lt_irrefl ε hdiff
    have hQ_double : (∑ i : Fin m, (⟪w i, Q (v i)⟫_ℂ + ⟪Q (w i), v i⟫_ℂ)).re =
        2 * f (diagOp m Q v_vec) := by
      rw [hf_re, PiLp.inner_apply]
      have hsum : ∑ i : Fin m, (⟪w i, Q (v i)⟫_ℂ + ⟪Q (w i), v i⟫_ℂ) =
          (2 : ℂ) * ∑ i : Fin m, ⟪w i, Q (v i)⟫_ℂ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        have hsym : ⟪Q (w i), v i⟫_ℂ = ⟪w i, Q (v i)⟫_ℂ := by
          have hsa : ContinuousLinearMap.adjoint Q = Q := hQsa
          rw [← adjoint_inner_right, hsa]
        rw [hsym]; ring
      rw [hsum]
      change (((2 : ℝ) : ℂ) * ∑ i : Fin m, ⟪w i, Q (v i)⟫_ℂ).re = _
      rw [Complex.re_ofReal_mul]
      rfl
    linarith
  rw [Metric.mem_closure_iff] at hQv_mem
  obtain ⟨_, ⟨X, hX, hXsa, rfl⟩, hdist⟩ := hQv_mem δ hδ
  refine ⟨X, hX, hXsa, fun i => ?_⟩
  have hle : ‖X (v i) - Q (v i)‖ ≤ dist (diagOp m Q v_vec) (diagOp m X v_vec) := by
    rw [dist_comm, dist_eq_norm]
    have hsq : ‖X (v i) - Q (v i)‖ ^ 2 ≤ ‖diagOp m X v_vec - diagOp m Q v_vec‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.single_le_sum (f := fun k => ‖(diagOp m X v_vec - diagOp m Q v_vec) k‖ ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ i)
    have h1 : 0 ≤ ‖X (v i) - Q (v i)‖ := norm_nonneg _
    have h2 : 0 ≤ ‖diagOp m X v_vec - diagOp m Q v_vec‖ := norm_nonneg _
    nlinarith
  exact lt_of_le_of_lt hle hdist


end Density

private theorem unit_one_add (a : E →L[ℂ] E) : IsUnit (1 + star a * a) := by
  have h : (1 : E →L[ℂ] E) ≤ 1 + star a * a := le_add_of_nonneg_right (star_mul_self_nonneg a)
  exact CStarAlgebra.isUnit_of_le 1 h

private theorem two_norm_le (a : E →L[ℂ] E) (ζ : E) :
    2 * ‖a ζ‖ ≤ ‖(1 + star a * a) ζ‖ := by
  change 2 * ‖a ζ‖ ≤ ‖ζ + star a (a ζ)‖
  have h1 := norm_add_sq (𝕜 := ℂ) ζ (star a (a ζ))
  have h2 := norm_sub_sq (𝕜 := ℂ) ζ (star a (a ζ))
  rw [inner_star', inner_self_eq_norm_sq] at h1 h2
  apply le_of_sq_le_sq _ (norm_nonneg _)
  nlinarith [sq_nonneg ‖ζ - star a (a ζ)‖]

private theorem double_norm_le (a : E →L[ℂ] E) (ζ : E) :
    ‖star a (a ζ)‖ ≤ ‖(1 + star a * a) ζ‖ := by
  change _ ≤ ‖ζ + star a (a ζ)‖
  have h1 := norm_add_sq (𝕜 := ℂ) ζ (star a (a ζ))
  rw [inner_star', inner_self_eq_norm_sq] at h1
  apply le_of_sq_le_sq _ (norm_nonneg _)
  nlinarith [sq_nonneg ‖ζ‖, sq_nonneg ‖a ζ‖]

private theorem surj_unit {x : E →L[ℂ] E} (h : IsUnit x) (ξ : E) : ∃ ζ, x ζ = ξ := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨u⁻¹.1 ξ, DFunLike.congr_fun u.mul_inv ξ⟩

private theorem contr_of_rel {a c : E →L[ℂ] E} (h : c * (1 + star a * a) = (2 : ℂ) • a) :
    ‖c‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro ξ
  obtain ⟨ζ, rfl⟩ := surj_unit (unit_one_add a) ξ
  have h' : c ((1 + star a * a) ζ) = (2 : ℂ) • a ζ := DFunLike.congr_fun h ζ
  rw [h', one_mul, norm_smul]
  simpa using two_norm_le a ζ

private theorem cb_bound {a c : E →L[ℂ] E} (h : c * (1 + star a * a) = (2 : ℂ) • a) (η : E) :
    ‖c (star a η)‖ ≤ 2 * ‖η‖ := by
  obtain ⟨ζ, rfl⟩ := surj_unit (unit_one_add (star a)) η
  have h' : c ((1 + star a * a) (star a ζ)) = (2 : ℂ) • a (star a ζ) :=
    DFunLike.congr_fun h (star a ζ)
  have he : star a ((1 + star (star a) * star a) ζ) = (1 + star a * a) (star a ζ) := by
    rw [star_star]
    change star a (ζ + a (star a ζ)) = star a ζ + star a (a (star a ζ))
    rw [map_add]
  rw [he, h', norm_smul]
  have := double_norm_le (star a) ζ
  rw [star_star] at this ⊢
  simpa using this

private theorem inv_mem (N : StarSubalgebra ℂ (E →L[ℂ] E))
    (hN : Set.centralizer (Set.centralizer (N : Set (E →L[ℂ] E))) = N)
    (u : (E →L[ℂ] E)ˣ) (hu : u.1 ∈ N) : (u⁻¹).1 ∈ N := by
  change (u⁻¹).1 ∈ (N : Set (E →L[ℂ] E))
  rw [← hN]
  intro z hz
  have h : Commute z u.1 := (hz _ hu).symm
  exact h.units_inv_right

private theorem exists_rational (N : StarSubalgebra ℂ (E →L[ℂ] E))
    (hN : Set.centralizer (Set.centralizer (N : Set (E →L[ℂ] E))) = N)
    {a : E →L[ℂ] E} (ha : a ∈ N) : ∃ c ∈ N, c * (1 + star a * a) = (2 : ℂ) • a := by
  obtain ⟨u, hu⟩ := unit_one_add a
  have hm : u.1 ∈ N := hu ▸ add_mem (one_mem N) (mul_mem (star_mem ha) ha)
  refine ⟨(2 : ℂ) • (a * (u⁻¹).1), N.smul_mem (N.mul_mem ha (inv_mem N hN u hm)) _, ?_⟩
  rw [← hu, smul_mul_assoc, mul_assoc, Units.inv_mul, mul_one]

private theorem rational_diff {b c y x : E →L[ℂ] E}
    (h : c * (1 + star b * b) = (2 : ℂ) • b) (hx : x * (1 + star y * y) = (2 : ℂ) • y) (ζ : E) :
    ‖c ((1 + star y * y) ζ) - x ((1 + star y * y) ζ)‖ ≤
      4 * ‖b ζ - y ζ‖ + ‖star b (y ζ) - star y (y ζ)‖ := by
  have h' : c (ζ + star b (b ζ)) = (2 : ℂ) • b ζ := DFunLike.congr_fun h ζ
  have hx' : x ((1 + star y * y) ζ) = (2 : ℂ) • y ζ := DFunLike.congr_fun hx ζ
  have he : c ((1 + star y * y) ζ) - x ((1 + star y * y) ζ) =
      (2 : ℂ) • (b ζ - y ζ) - c (star b (y ζ) - star y (y ζ)) - c (star b (b ζ - y ζ)) := by
    rw [hx']
    change c (ζ + star y (y ζ)) - _ = _
    rw [smul_sub, ← h']
    simp only [map_add, map_sub]
    abel
  rw [he]
  have h1 : ‖(2 : ℂ) • (b ζ - y ζ)‖ = 2 * ‖b ζ - y ζ‖ := by rw [norm_smul]; simp
  have h2 : ‖c (star b (y ζ) - star y (y ζ))‖ ≤ ‖star b (y ζ) - star y (y ζ)‖ := by
    simpa using c.le_of_opNorm_le (contr_of_rel h) (star b (y ζ) - star y (y ζ))
  have h3 := cb_bound h (b ζ - y ζ)
  have h4 := norm_sub_le ((2 : ℂ) • (b ζ - y ζ) - c (star b (y ζ) - star y (y ζ)))
    (c (star b (b ζ - y ζ)))
  have h5 := norm_sub_le ((2 : ℂ) • (b ζ - y ζ)) (c (star b (y ζ) - star y (y ζ)))
  linarith

private theorem exists_inverse_rational (N : StarSubalgebra ℂ (E →L[ℂ] E))
    (hN : Set.centralizer (Set.centralizer (N : Set (E →L[ℂ] E))) = N)
    {x : E →L[ℂ] E} (hx : x ∈ N) (hn : ‖x‖ ≤ 1) :
    ∃ y ∈ N, x * (1 + star y * y) = (2 : ℂ) • y := by
  let q := 1 - star x * x
  have hq : 0 ≤ q := by
    have h1 : star x * x ≤ algebraMap ℝ (E →L[ℂ] E) (‖x‖ ^ 2) :=
      CStarAlgebra.star_mul_le_algebraMap_norm_sq
    have h2 : algebraMap ℝ (E →L[ℂ] E) (‖x‖ ^ 2) ≤ algebraMap ℝ (E →L[ℂ] E) 1 :=
      algebraMap_mono _ (by nlinarith [norm_nonneg x])
    rw [map_one] at h2
    exact sub_nonneg.mpr (h1.trans h2)
  let r := CFC.sqrt q
  have hr : r * r = q := by simpa only [pow_two] using CFC.sq_sqrt q hq
  have hr0 : 0 ≤ r := CFC.sqrt_nonneg q
  have hrs : star r = r := hr0.star_eq
  have hqN : q ∈ N := sub_mem (one_mem N) (mul_mem (star_mem hx) hx)
  have hrN : r ∈ N := by
    change r ∈ (N : Set (E →L[ℂ] E))
    rw [← hN]
    intro z hz
    have hh : Commute q z := hz _ hqN
    have : Commute (CFC.sqrt q) z := by
      rw [CFC.sqrt_eq_cfc]
      exact hh.cfc_nnreal _
    exact this.symm
  have hu : IsUnit (1 + r) := CStarAlgebra.isUnit_of_le 1 (le_add_of_nonneg_right hr0)
  obtain ⟨u, hu⟩ := hu
  have huN : u.1 ∈ N := hu ▸ N.add_mem N.one_mem hrN
  have hus : star (u⁻¹).1 = (u⁻¹).1 := by
    have : star u = u := Units.ext (by rw [Units.coe_star, hu, star_add, star_one, hrs])
    rw [← Units.coe_star, star_inv, this]
  let t := (u⁻¹).1
  have ht1 : t * (1 + r) = 1 := hu ▸ u.inv_mul
  have ht2 : (1 + r) * t = 1 := hu ▸ u.mul_inv
  refine ⟨x * t, N.mul_mem hx (inv_mem N hN u huN), ?_⟩
  have hxx : star x * x = (1 + r) * (1 - r) := by
    have : star x * x = 1 - r * r := by rw [hr]; simp only [q]; abel
    rw [this]; noncomm_ring
  have hxx' : star x * x = (1 - r) * (1 + r) := by rw [hxx]; noncomm_ring
  have hyy : star (x * t) * (x * t) = t * (1 - r) := by
    rw [star_mul, show star t = t from hus]
    calc t * star x * (x * t) = t * (star x * x) * t := by noncomm_ring
      _ = t * (1 - r) * ((1 + r) * t) := by rw [hxx']; noncomm_ring
      _ = _ := by rw [ht2, mul_one]
  have : 1 + t * (1 - r) = (2 : ℂ) • t := by
    calc 1 + t * (1 - r) = t * (1 + r) + t * (1 - r) := by rw [ht1]
      _ = _ := by rw [two_smul]; noncomm_ring
  rw [hyy, this, mul_smul_comm]

private theorem strong_star_approx (M : StarSubalgebra ℂ (E →L[ℂ] E)) {y : E →L[ℂ] E}
    (hy : y ∈ Set.centralizer (Set.centralizer (M : Set (E →L[ℂ] E)))) (ζ ξ : E)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ b ∈ M, ‖b ζ - y ζ‖ < δ ∧ ‖star b ξ - star y ξ‖ < δ := by
  let N := StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ (M : Set (E →L[ℂ] E)) : Set (E →L[ℂ] E))
  have hN : (N : Set (E →L[ℂ] E)) = Set.centralizer (Set.centralizer (M : Set (E →L[ℂ] E))) := by
    rw [coe_cent, coe_cent]
  have hyN : y ∈ N := by change y ∈ (N : Set _); rwa [hN]
  let h := (2⁻¹ : ℂ) • (y + star y)
  let g := (2⁻¹ * Complex.I : ℂ) • (star y - y)
  have hhN : h ∈ N := N.smul_mem (add_mem hyN (star_mem hyN)) _
  have hgN : g ∈ N := N.smul_mem (sub_mem (star_mem hyN) hyN) _
  have hhs : IsSelfAdjoint h := by
    change star h = h
    simp only [h, star_smul, star_add, star_star]
    rw [add_comm]; simp
  have hgs : IsSelfAdjoint g := by
    change star g = g
    simp only [g, star_smul, star_sub, star_star, star_mul]
    rw [← neg_sub (star y) y, smul_neg, ← neg_smul]
    congr 1; simp [mul_comm]
  have hyd : y = h + Complex.I • g := by
    simp only [h, g, smul_smul]
    rw [show Complex.I * (2⁻¹ * Complex.I) = -2⁻¹ by
      rw [mul_left_comm, Complex.I_mul_I]; ring]
    module
  have hysd : star y = h - Complex.I • g := by
    have h1 : star (Complex.I • g) = -(Complex.I • g) := by
      rw [star_smul, hgs.star_eq]; simp
    have h2 := congrArg star hyd
    rwa [star_add, h1, hhs.star_eq, ← sub_eq_add_neg] at h2
  obtain ⟨h', hh'M, hh's, hh'⟩ := selfAdjoint_sot_dense M (hN ▸ (show h ∈ (N : Set _) from hhN)) hhs ![ζ, ξ] (half_pos hδ)
  obtain ⟨g', hg'M, hg's, hg'⟩ := selfAdjoint_sot_dense M (hN ▸ (show g ∈ (N : Set _) from hgN)) hgs ![ζ, ξ] (half_pos hδ)
  have h0 := hh' 0; have h1 := hh' 1; have g0 := hg' 0; have g1 := hg' 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 g0 g1
  have hbs : star (h' + Complex.I • g') = h' - Complex.I • g' := by
    rw [star_add, star_smul, hh's.star_eq, hg's.star_eq]; simp [sub_eq_add_neg]
  refine ⟨h' + Complex.I • g', M.add_mem hh'M (M.smul_mem hg'M _), ?_, ?_⟩
  · have : (h' + Complex.I • g') ζ - y ζ = (h' ζ - h ζ) + Complex.I • (g' ζ - g ζ) := by
      rw [hyd]
      change h' ζ + Complex.I • g' ζ - (h ζ + Complex.I • g ζ) = _
      module
    rw [this]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, Complex.norm_I, one_mul]; linarith
  · have : star (h' + Complex.I • g') ξ - star y ξ = (h' ξ - h ξ) - Complex.I • (g' ξ - g ξ) := by
      rw [hbs, hysd]
      change h' ξ - Complex.I • g' ξ - (h ξ - Complex.I • g ξ) = _
      module
    rw [this]
    refine (norm_sub_le _ _).trans_lt ?_
    rw [norm_smul, Complex.norm_I, one_mul]; linarith

/-- Strong approximation of a contraction by rational transforms. -/
private theorem rational_approx (M : StarSubalgebra ℂ (E →L[ℂ] E)) {x : E →L[ℂ] E}
    (hx : x ∈ Set.centralizer (Set.centralizer (M : Set (E →L[ℂ] E)))) (hn : ‖x‖ ≤ 1) (Ω : E)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ b ∈ M, ∀ c : E →L[ℂ] E, c * (1 + star b * b) = (2 : ℂ) • b → ‖c Ω - x Ω‖ < δ := by
  let N := StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ (M : Set (E →L[ℂ] E)) : Set (E →L[ℂ] E))
  have hN : (N : Set (E →L[ℂ] E)) = Set.centralizer (Set.centralizer (M : Set (E →L[ℂ] E))) := by
    rw [coe_cent, coe_cent]
  have hNN : Set.centralizer (Set.centralizer (N : Set (E →L[ℂ] E))) = N := by
    rw [hN, Set.centralizer_centralizer_centralizer]
  obtain ⟨y, hyN, hxy⟩ := exists_inverse_rational N hNN (by change x ∈ (N : Set _); rwa [hN]) hn
  obtain ⟨ζ, rfl⟩ := surj_unit (unit_one_add y) Ω
  obtain ⟨b, hb, h1, h2⟩ := strong_star_approx M (hN ▸ (show y ∈ (N : Set _) from hyN)) ζ (y ζ)
    (show 0 < δ / 5 by positivity)
  refine ⟨b, hb, fun c hc => ?_⟩
  have := rational_diff hc hxy ζ
  linarith

private theorem trace_bicommutant (M : StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E)
    (htr : ∀ x ∈ M, ∀ y ∈ M, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    {x y : E →L[ℂ] E}
    (hx : x ∈ Set.centralizer (Set.centralizer (M : Set (E →L[ℂ] E))))
    (hy : y ∈ Set.centralizer (Set.centralizer (M : Set (E →L[ℂ] E)))) :
    ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ := by
  have key {y : E →L[ℂ] E} (hy : y ∈ Set.centralizer (Set.centralizer (M : Set (E →L[ℂ] E))))
      (x : E →L[ℂ] E) (h : ∀ z ∈ M, ⟪(x * z) Ω, Ω⟫_ℂ = ⟪(z * x) Ω, Ω⟫_ℂ) :
      ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ := by
    have hz (n : ℕ) : ∃ z ∈ M, ∀ i : Fin 2, ‖z ((![Ω, x Ω] : Fin 2 → E) i) - y ((![Ω, x Ω] : Fin 2 → E) i)‖ < 1 / ((n : ℝ) + 1) :=
      von_neumann_sot_dense M hy _ (by positivity)
    choose z hzM hz using hz
    have hl (i : Fin 2) : Tendsto (fun n => z n ((![Ω, x Ω] : Fin 2 → E) i)) atTop (𝓝 (y ((![Ω, x Ω] : Fin 2 → E) i))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (hz n i).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    have h0 : Tendsto (fun n => z n Ω) atTop (𝓝 (y Ω)) := hl 0
    have h1 : Tendsto (fun n => z n (x Ω)) atTop (𝓝 (y (x Ω))) := hl 1
    have a0 : Tendsto (fun n => ⟪x (z n Ω), Ω⟫_ℂ) atTop (𝓝 ⟪x (y Ω), Ω⟫_ℂ) :=
      ((x.continuous.tendsto _).comp h0).inner tendsto_const_nhds
    have a1 : Tendsto (fun n => ⟪z n (x Ω), Ω⟫_ℂ) atTop (𝓝 ⟪y (x Ω), Ω⟫_ℂ) :=
      h1.inner tendsto_const_nhds
    exact tendsto_nhds_unique (a0.congr fun n => h (z n) (hzM n)) a1
  exact key hy x fun z hz => (key hx z fun w hw => htr z hz w hw).symm

private theorem norm_commuting (V : B →L[ℂ] E) (T : B →L[ℂ] B)
    (h : Commute (V.adjoint.comp V) T) (ξ : B) : ‖V (T ξ)‖ ≤ ‖T‖ * ‖V ξ‖ := by
  let A := V.adjoint.comp V
  have hpos : 0 ≤ A := (ContinuousLinearMap.nonneg_iff_isPositive A).mpr
    (ContinuousLinearMap.isPositive_adjoint_comp_self V)
  let R := CFC.sqrt A
  have hR : R * R = A := by simpa only [pow_two] using CFC.sq_sqrt A hpos
  have hRs : star R = R := (CFC.sqrt_nonneg A).star_eq
  have hRT : Commute R T := by
    have hh : Commute A T := h
    change Commute (CFC.sqrt A) T
    rw [CFC.sqrt_eq_cfc]
    exact hh.cfc_nnreal _
  have hnorm (z : B) : ‖V z‖ = ‖R z‖ := by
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
    nlinarith [norm_nonneg (V z), norm_nonneg (R z)]
  have hRTξ : R (T ξ) = T (R ξ) := DFunLike.congr_fun hRT.eq ξ
  rw [hnorm (T ξ), hnorm ξ, hRTξ]
  exact T.le_opNorm _

/-- A spatially intertwined star homomorphism carries generating sets to generating sets. -/
private theorem normal_transport (R : StarSubalgebra ℂ (E →L[ℂ] E)) (σ : R →⋆ₐ[ℂ] (B →L[ℂ] B))
    (T₀ : E →L[ℂ] B) (hT : ∀ (x : R) ξ, T₀ (x.1 ξ) = σ x (T₀ ξ)) (Ω : E)
    (hΩ : T₀.adjoint (T₀ Ω) = Ω)
    (hE : DenseRange (orbit (StarSubalgebra.centralizer ℂ (R : Set (E →L[ℂ] E))) Ω))
    (C : Set (B →L[ℂ] B)) (hC : ∀ y ∈ C, ∀ x : R, σ x * y = y * σ x)
    (hB : Dense {ξ | ∃ y ∈ C, ξ = y (T₀ Ω)}) (s : Set R)
    (hs : Set.centralizer (Set.centralizer (Subtype.val '' s : Set (E →L[ℂ] E))) = R) :
    Set.centralizer (Set.centralizer ((fun x => σ x) '' s)) = Set.range (fun x : R => σ x) := by
  let N := StarSubalgebra.centralizer ℂ (R : Set (E →L[ℂ] E))
  have hN : (N : Set (E →L[ℂ] E)) = Set.centralizer (R : Set (E →L[ℂ] E)) := by
    rw [StarSubalgebra.coe_centralizer, StarMemClass.star_coe_eq, Set.union_self]
  have hN' : (N : Set (E →L[ℂ] E)) = Set.centralizer (Subtype.val '' s : Set (E →L[ℂ] E)) := by
    rw [hN, ← hs, Set.centralizer_centralizer_centralizer]
  have hTa (x : R) (η : B) : T₀.adjoint (σ x η) = x.1 (T₀.adjoint η) := by
    apply ext_inner_right ℂ
    intro ξ
    rw [adjoint_inner_left, ← inner_star', ← map_star, ← hT, ← adjoint_inner_left]
    exact (inner_star' x.1 (T₀.adjoint η) ξ)
  ext S
  constructor
  · intro hS
    have hcom (Z : N) : Commute ((Z.1.comp T₀.adjoint).adjoint.comp (Z.1.comp T₀.adjoint)) S := by
      refine hS _ ?_
      rintro _ ⟨x, _, rfl⟩
      have hZ := fun ξ => DFunLike.congr_fun
        ((hN ▸ (show star Z.1 * Z.1 ∈ (N : Set (E →L[ℂ] E)) from mul_mem (star_mem Z.2) Z.2) :
          star Z.1 * Z.1 ∈ Set.centralizer (R : Set (E →L[ℂ] E))) x.1 x.2) ξ
      rw [adjoint_comp, adjoint_adjoint]
      ext η
      change σ x (T₀ (star Z.1 (Z.1 (T₀.adjoint η)))) = T₀ (star Z.1 (Z.1 (T₀.adjoint (σ x η))))
      rw [hTa, ← hT]
      exact congrArg T₀ (hZ (T₀.adjoint η))
    let F := (orbit N (T₀.adjoint (S (T₀ Ω)))).extendOfNorm (orbit N Ω)
    have hbound (Z : N) : ‖Z.1 (T₀.adjoint (S (T₀ Ω)))‖ ≤ ‖S‖ * ‖Z.1 Ω‖ := by
      have := norm_commuting (Z.1.comp T₀.adjoint) S (hcom Z) (T₀ Ω)
      change _ ≤ ‖S‖ * ‖Z.1 (T₀.adjoint (T₀ Ω))‖ at this
      rwa [hΩ] at this
    have hF (X : N) : F (X.1 Ω) = X.1 (T₀.adjoint (S (T₀ Ω))) :=
      LinearMap.extendOfNorm_eq hE ⟨‖S‖, hbound⟩ X
    have hFR : F ∈ R := by
      change F ∈ (R : Set _)
      rw [← hs, ← hN']
      intro X hX
      ext ξ
      refine hE.induction_on ξ (isClosed_eq (by fun_prop) (by fun_prop)) fun a => ?_
      change X (F (a.1 Ω)) = F ((X * a.1) Ω)
      rw [hF a, hF (⟨X * a.1, N.mul_mem hX a.2⟩ : N)]
      rfl
    refine ⟨⟨F, hFR⟩, ?_⟩
    have h1 : σ ⟨F, hFR⟩ (T₀ Ω) = S (T₀ Ω) := by
      rw [← hT]
      change T₀ (F ((1 : N).1 Ω)) = _
      rw [hF]
      have := DFunLike.congr_fun (hcom 1).eq (T₀ Ω)
      rw [adjoint_comp, adjoint_adjoint] at this
      change T₀ (star (1 : N).1 ((1 : N).1 (T₀.adjoint (S (T₀ Ω))))) =
        S (T₀ (star (1 : N).1 ((1 : N).1 (T₀.adjoint (T₀ Ω))))) at this
      rw [hΩ] at this
      simpa using this
    apply ContinuousLinearMap.ext
    intro ξ
    have hcl : IsClosed {ξ | σ ⟨F, hFR⟩ ξ = S ξ} :=
      isClosed_eq (σ ⟨F, hFR⟩).continuous S.continuous
    refine hcl.closure_subset_iff.mpr ?_ (hB ξ)
    rintro _ ⟨y, hy, rfl⟩
    have a := DFunLike.congr_fun (hC y hy ⟨F, hFR⟩) (T₀ Ω)
    have b := DFunLike.congr_fun (hS y (by rintro _ ⟨x, _, rfl⟩; exact hC y hy x)) (T₀ Ω)
    change σ ⟨F, hFR⟩ (y (T₀ Ω)) = S (y (T₀ Ω))
    change σ ⟨F, hFR⟩ (y (T₀ Ω)) = y (σ ⟨F, hFR⟩ (T₀ Ω)) at a
    change y (S (T₀ Ω)) = S (y (T₀ Ω)) at b
    rw [a, h1, b]
  · rintro ⟨x, rfl⟩ Y hY
    have key (y z : B →L[ℂ] B) (hy : y ∈ C) (hz : z ∈ C) :
        ⟪(Y * σ x - σ x * Y) (y (T₀ Ω)), z (T₀ Ω)⟫_ℂ = 0 := by
      let G : E →L[ℂ] E := (z.comp T₀).adjoint.comp (Y.comp (y.comp T₀))
      have hza (r : R) (η : B) : (z.comp T₀).adjoint (σ r η) = r.1 ((z.comp T₀).adjoint η) := by
        apply ext_inner_right ℂ
        intro ξ
        rw [adjoint_inner_left, ← inner_star' (E := B), ← map_star]
        have hh : σ (star r) (z (T₀ ξ)) = z (T₀ ((star r).1 ξ)) := by
          rw [hT]; exact DFunLike.congr_fun (hC z hz (star r)) (T₀ ξ)
        change ⟪η, σ (star r) (z (T₀ ξ))⟫_ℂ = _
        rw [hh]
        change ⟪η, (z.comp T₀) ((star r).1 ξ)⟫_ℂ = _
        rw [← adjoint_inner_left]
        exact inner_star' r.1 _ ξ
      have hyT (r : R) (ξ : E) : y (T₀ (r.1 ξ)) = σ r (y (T₀ ξ)) := by
        rw [hT]; exact (DFunLike.congr_fun (hC y hy r) (T₀ ξ)).symm
      have hG : G ∈ Set.centralizer (Subtype.val '' s : Set (E →L[ℂ] E)) := by
        rintro _ ⟨r, hr, rfl⟩
        ext ξ
        change r.1 ((z.comp T₀).adjoint (Y (y (T₀ ξ)))) = (z.comp T₀).adjoint (Y (y (T₀ (r.1 ξ))))
        rw [hyT, ← hza]
        exact congrArg _ (DFunLike.congr_fun (hY _ ⟨r, hr, rfl⟩) (y (T₀ ξ)))
      have hx : x.1 ∈ Set.centralizer (Set.centralizer (Subtype.val '' s : Set (E →L[ℂ] E))) := by
        rw [hs]; exact x.2
      have hh := DFunLike.congr_fun (hx G hG) Ω
      change (z.comp T₀).adjoint (Y (y (T₀ (x.1 Ω)))) = x.1 ((z.comp T₀).adjoint (Y (y (T₀ Ω)))) at hh
      rw [hyT, ← hza] at hh
      have h2 := congrArg (fun v => ⟪v, Ω⟫_ℂ) hh
      simp only [adjoint_inner_left] at h2
      change ⟪Y (σ x (y (T₀ Ω))) - σ x (Y (y (T₀ Ω))), z (T₀ Ω)⟫_ℂ = 0
      rw [inner_sub_left]
      exact sub_eq_zero.mpr h2
    have h0 : Y * σ x - σ x * Y = 0 := by
      ext ξ
      change (Y * σ x - σ x * Y) ξ = 0
      have hcl : IsClosed {ξ | (Y * σ x - σ x * Y) ξ = 0} :=
        isClosed_eq (Y * σ x - σ x * Y).continuous continuous_const
      refine hcl.closure_subset_iff.mpr ?_ (hB ξ)
      rintro _ ⟨y, hy, rfl⟩
      apply hB.eq_zero_of_inner_left (𝕜 := ℂ)
      rintro _ ⟨z, hz, rfl⟩
      exact key y z hy hz
    exact sub_eq_zero.mp h0

private instance opBounded : IsBoundedSMul ℂ (E →L[ℂ] E) := NormedSpace.toIsBoundedSMul

set_option synthInstance.maxHeartbeats 400000 in
private instance seqAction : DistribMulAction ℂ (lp (fun _ : ℕ => E →L[ℂ] E) ∞) := inferInstance

private instance seqSMul : SMul ℂ (lp (fun _ : ℕ => E →L[ℂ] E) ∞) := seqAction.toSMul

private theorem act_star (W : B →ₗᵢ[ℂ] U) (T : U →L[ℂ] U) :
    compression W (star T) = star (compression W T) := by
  simp only [compression, star_eq_adjoint, adjoint_comp, adjoint_adjoint, comp_assoc]

private theorem limit_action (ω : Ultrafilter ℕ)
    (ρ : lp (fun _ : ℕ => E →L[ℂ] E) ∞ →⋆ₙₐ[ℂ] (U →L[ℂ] U)) (J : E →ₗᵢ[ℂ] U)
    (hlim : ∀ (a : lp (fun _ : ℕ => E →L[ℂ] E) ∞) ξ η,
      Tendsto (fun n => ⟪a n ξ, η⟫_ℂ) (ω : Filter ℕ) (nhds ⟪ρ a (J ξ), J η⟫_ℂ))
    (a : lp (fun _ : ℕ => E →L[ℂ] E) ∞) (x : E →L[ℂ] E) (ha : ∀ n, a n = x) (ξ : E) :
    ρ a (J ξ) = J (x ξ) := by
  have h1 (b : lp (fun _ : ℕ => E →L[ℂ] E) ∞) (y : E →L[ℂ] E) (hb : ∀ n, b n = y) (η : E) :
      ⟪ρ b (J ξ), J η⟫_ℂ = ⟪y ξ, η⟫_ℂ :=
    tendsto_nhds_unique ((hlim b ξ η).congr fun n => by rw [hb]) tendsto_const_nhds
  have h2 := h1 a x ha (x ξ)
  have h3 := h1 (star a * a) (star x * x) (fun n => by
    change star (a n) * a n = _; rw [ha]) ξ
  rw [map_mul, map_star] at h3
  change ⟪star (ρ a) (ρ a (J ξ)), J ξ⟫_ℂ = ⟪star x (x ξ), ξ⟫_ℂ at h3
  rw [inner_star, inner_star] at h3
  have h4 := norm_sub_sq (𝕜 := ℂ) (ρ a (J ξ)) (J (x ξ))
  rw [h2, J.norm_map, inner_self_eq_norm_sq] at h4
  have h5 := congrArg Complex.re h3
  have h6 : ‖ρ a (J ξ)‖ ^ 2 = ‖x ξ‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact h5
  have h7 : ‖ρ a (J ξ) - J (x ξ)‖ ^ 2 = 0 := by rw [h4, h6]; ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff (two_ne_zero)|>.mp h7))

/-- The cyclic model data for sequences with coordinates in `P`. -/
private structure Model (ω : Ultrafilter ℕ)
    (ρ : lp (fun _ : ℕ => E →L[ℂ] E) ∞ →⋆ₙₐ[ℂ] (U →L[ℂ] U)) (J : E →ₗᵢ[ℂ] U)
    (P : StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) (W : B →ₗᵢ[ℂ] U) (w : B) : Prop where
  hω : (ω : Filter ℕ) ≤ cofinite
  hlim : ∀ (a : lp (fun _ : ℕ => E →L[ℂ] E) ∞) ξ η,
      Tendsto (fun n => ⟪a n ξ, η⟫_ℂ) (ω : Filter ℕ) (nhds ⟪ρ a (J ξ), J η⟫_ℂ)
  htr : ∀ x ∈ P, ∀ y ∈ P, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ
  hP : Set.centralizer (Set.centralizer (P : Set (E →L[ℂ] E))) = P
  hw : W w = J Ω
  hact : ∀ a, (∀ n, a n ∈ P) → ∀ ξ, ρ a (W ξ) = W (compression W (ρ a) ξ)
  hd : Dense {ξ | ∃ a : lp (fun _ : ℕ => E →L[ℂ] E) ∞, (∀ n, a n ∈ P) ∧ ξ = compression W (ρ a) w}

section ModelLemmas

variable {ω : Ultrafilter ℕ}
    {ρ : lp (fun _ : ℕ => E →L[ℂ] E) ∞ →⋆ₙₐ[ℂ] (U →L[ℂ] U)} {J : E →ₗᵢ[ℂ] U}
    {P : StarSubalgebra ℂ (E →L[ℂ] E)} {Ω : E} {W : B →ₗᵢ[ℂ] U} {w : B}

private theorem act_mul (m : Model ω ρ J P Ω W w) {a b : lp (fun _ : ℕ => E →L[ℂ] E) ∞}
    (ha : ∀ n, a n ∈ P) (hb : ∀ n, b n ∈ P) :
    compression W (ρ (a * b)) = compression W (ρ a) * compression W (ρ b) := by
  ext ξ
  apply W.injective
  rw [← m.hact (a * b) (fun n => mul_mem (ha n) (hb n)), map_mul]
  change ρ a (ρ b (W ξ)) = W (compression W (ρ a) (compression W (ρ b) ξ))
  rw [m.hact b hb, m.hact a ha]

private theorem act_add (a b : lp (fun _ : ℕ => E →L[ℂ] E) ∞) :
    compression W (ρ (a + b)) = compression W (ρ a) + compression W (ρ b) := by
  rw [map_add]; ext ξ
  exact map_add W.toContinuousLinearMap.adjoint _ _

private theorem act_smul (z : ℂ) (a : lp (fun _ : ℕ => E →L[ℂ] E) ∞) :
    compression W (ρ (z • a)) = z • compression W (ρ a) := by
  rw [map_smul]; ext ξ
  exact map_smul W.toContinuousLinearMap.adjoint _ _

private theorem act_one (m : Model ω ρ J P Ω W w) (e : lp (fun _ : ℕ => E →L[ℂ] E) ∞)
    (he : ∀ n, e n = 1) : compression W (ρ e) = 1 := by
  apply ContinuousLinearMap.ext
  intro ξ
  have hcl : IsClosed {ξ | compression W (ρ e) ξ = ξ} :=
    isClosed_eq (compression W (ρ e)).continuous continuous_id
  refine hcl.closure_subset_iff.mpr ?_ (m.hd ξ)
  rintro _ ⟨a, ha, rfl⟩
  change (compression W (ρ e) * compression W (ρ a)) w = _
  rw [← act_mul m (fun n => (he n).symm ▸ one_mem P) ha]
  congr 3
  apply lp.ext; funext n
  change e n * a n = a n
  rw [he, one_mul]

private def seqAlg (m : Model ω ρ J P Ω W w) (e : lp (fun _ : ℕ => E →L[ℂ] E) ∞)
    (he : ∀ n, e n = 1) : StarSubalgebra ℂ (B →L[ℂ] B) where
  carrier := {y | ∃ a : lp (fun _ : ℕ => E →L[ℂ] E) ∞, (∀ n, a n ∈ P) ∧ compression W (ρ a) = y}
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, fun n => mul_mem (ha n) (hb n), act_mul m ha hb⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, fun n => add_mem (ha n) (hb n), act_add a b⟩
  algebraMap_mem' z := ⟨z • e, fun n => P.smul_mem ((he n).symm ▸ one_mem P) z, by
    rw [act_smul, act_one m e he, Algebra.algebraMap_eq_smul_one]⟩
  star_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨star a, fun n => star_mem (ha n), by rw [map_star, act_star]⟩

private theorem mem_seqAlg (m : Model ω ρ J P Ω W w) (e : lp (fun _ : ℕ => E →L[ℂ] E) ∞)
    (he : ∀ n, e n = 1) {y : B →L[ℂ] B} : y ∈ seqAlg m e he ↔
      ∃ a : lp (fun _ : ℕ => E →L[ℂ] E) ∞, (∀ n, a n ∈ P) ∧ compression W (ρ a) = y := Iff.rfl

private theorem norm_limit (m : Model ω ρ J P Ω W w) (a : lp (fun _ : ℕ => E →L[ℂ] E) ∞)
    (ha : ∀ n, a n ∈ P) :
    Tendsto (fun n => ‖a n Ω‖) (ω : Filter ℕ) (𝓝 ‖compression W (ρ a) w‖) := by
  have h := (Complex.continuous_re.tendsto _).comp (m.hlim (star a * a) Ω Ω)
  rw [map_mul, map_star] at h
  have h1 : (⟪(star (ρ a) * ρ a) (J Ω), J Ω⟫_ℂ).re = ‖compression W (ρ a) w‖ ^ 2 := by
    change (⟪star (ρ a) (ρ a (J Ω)), J Ω⟫_ℂ).re = _
    rw [inner_star, ← m.hw, m.hact a ha, W.inner_map_map]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [h1] at h
  have h2 := h.sqrt
  rw [Real.sqrt_sq (norm_nonneg _)] at h2
  refine h2.congr fun n => ?_
  have h3 : (⟪(star a * a : lp (fun _ : ℕ => E →L[ℂ] E) ∞) n Ω, Ω⟫_ℂ).re = ‖a n Ω‖ ^ 2 := by
    change (⟪star (a n) (a n Ω), Ω⟫_ℂ).re = _
    rw [inner_star]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  change √((⟪(star a * a : lp (fun _ : ℕ => E →L[ℂ] E) ∞) n Ω, Ω⟫_ℂ).re) = _
  rw [h3, Real.sqrt_sq (norm_nonneg _)]

private theorem act_sub (a b : lp (fun _ : ℕ => E →L[ℂ] E) ∞) :
    compression W (ρ (a - b)) = compression W (ρ a) - compression W (ρ b) := by
  rw [map_sub]; ext ξ
  exact map_sub W.toContinuousLinearMap.adjoint _ _

/-- Countable saturation of the unit ball in the trace norm. -/
private theorem diagonal (m : Model ω ρ J P Ω W w) (a : ℕ → lp (fun _ : ℕ => E →L[ℂ] E) ∞)
    (ha : ∀ k n, a k n ∈ P) (hr : ∀ k n, ‖a k n‖ ≤ 1) (y : B)
    (hy : ∀ k : ℕ, ‖compression W (ρ (a k)) w - y‖ < 1 / ((k : ℝ) + 1)) :
    ∃ b : lp (fun _ : ℕ => E →L[ℂ] E) ∞, (∀ n, b n ∈ P) ∧ (∀ n, ‖b n‖ ≤ 1) ∧
      compression W (ρ b) w = y := by
  classical
  let G (n k : ℕ) : Prop := ∀ i ≤ k, ∀ j ≤ k,
    ‖a i n Ω - a j n Ω‖ ≤ 1 / ((i : ℝ) + 1) + 1 / ((j : ℝ) + 1)
  let d (n : ℕ) : ℕ := Nat.findGreatest (G n) n
  let b : lp (fun _ : ℕ => E →L[ℂ] E) ∞ := ⟨fun n => a (d n) n, memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩; exact hr _ _⟩⟩
  have hb : ∀ n, b n ∈ P := fun n => ha _ _
  have hpair (i j : ℕ) : ∀ᶠ n in (ω : Filter ℕ),
      ‖a i n Ω - a j n Ω‖ ≤ 1 / ((i : ℝ) + 1) + 1 / ((j : ℝ) + 1) := by
    have h := norm_limit m (a i - a j) (fun n => sub_mem (ha i n) (ha j n))
    have hlt : ‖compression W (ρ (a i - a j)) w‖ < 1 / ((i : ℝ) + 1) + 1 / ((j : ℝ) + 1) := by
      rw [act_sub]
      change ‖compression W (ρ (a i)) w - compression W (ρ (a j)) w‖ < _
      calc _ = ‖(compression W (ρ (a i)) w - y) - (compression W (ρ (a j)) w - y)‖ := by
            congr 1; abel
        _ ≤ _ := norm_sub_le _ _
        _ < _ := add_lt_add (hy i) (hy j)
    exact (h.eventually (gt_mem_nhds hlt)).mono fun n hn => hn.le
  have hG (k : ℕ) : ∀ᶠ n in (ω : Filter ℕ), G n k := by
    have : ∀ᶠ n in (ω : Filter ℕ), ∀ i ∈ Finset.range (k + 1), ∀ j ∈ Finset.range (k + 1),
        ‖a i n Ω - a j n Ω‖ ≤ 1 / ((i : ℝ) + 1) + 1 / ((j : ℝ) + 1) := by
      rw [Filter.eventually_all_finset]
      intro i _
      rw [Filter.eventually_all_finset]
      intro j _
      exact hpair i j
    exact this.mono fun n hn i hi j hj => hn i (by simp; omega) j (by simp; omega)
  have hge (k : ℕ) : ∀ᶠ n in (ω : Filter ℕ), k ≤ n :=
    m.hω (by rw [Nat.cofinite_eq_atTop]; exact eventually_ge_atTop k)
  have hnear (k : ℕ) : ‖compression W (ρ b) w - y‖ ≤ 3 * (1 / ((k : ℝ) + 1)) := by
    have h := norm_limit m (a k - b) (fun n => sub_mem (ha k n) (hb n))
    have hle : ‖compression W (ρ (a k - b)) w‖ ≤ 2 * (1 / ((k : ℝ) + 1)) := by
      refine le_of_tendsto h ?_
      filter_upwards [hG k, hge k] with n hn hkn
      have hs : G n (d n) := Nat.findGreatest_spec hkn hn
      have hkd : k ≤ d n := Nat.le_findGreatest hkn hn
      have h1 := hs k hkd (d n) le_rfl
      have h2 : 1 / ((d n : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by gcongr
      change ‖a k n Ω - a (d n) n Ω‖ ≤ _
      linarith
    rw [act_sub] at hle
    change ‖compression W (ρ (a k)) w - compression W (ρ b) w‖ ≤ _ at hle
    calc _ = ‖(compression W (ρ (a k)) w - y) -
          (compression W (ρ (a k)) w - compression W (ρ b) w)‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := by linarith [hy k]
  refine ⟨b, hb, fun n => hr _ _, ?_⟩
  have h0 : Tendsto (fun k : ℕ => 3 * (1 / ((k : ℝ) + 1))) atTop (𝓝 (3 * 0)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 3
  rw [mul_zero] at h0
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (ge_of_tendsto' h0 hnear))

private theorem kaplansky_lift (m : Model ω ρ J P Ω W w) (e : lp (fun _ : ℕ => E →L[ℂ] E) ∞)
    (he : ∀ n, e n = 1) {x : B →L[ℂ] B}
    (hx : x ∈ Set.centralizer (Set.centralizer (seqAlg m e he : Set (B →L[ℂ] B)))) (hn : ‖x‖ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : lp (fun _ : ℕ => E →L[ℂ] E) ∞, (∀ n, a n ∈ P) ∧ (∀ n, ‖a n‖ ≤ 1) ∧
      ‖compression W (ρ a) w - x w‖ < δ := by
  obtain ⟨b, hb, h⟩ := rational_approx (seqAlg m e he) hx hn w hδ
  obtain ⟨a, ha, rfl⟩ := (mem_seqAlg m e he).mp hb
  choose c hcP hc using fun n => exists_rational P m.hP (ha n)
  let c' : lp (fun _ : ℕ => E →L[ℂ] E) ∞ := ⟨c, memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩; exact contr_of_rel (hc n)⟩⟩
  refine ⟨c', hcP, fun n => contr_of_rel (hc n), h _ ?_⟩
  have h1 : c' + c' * (star a * a) = (2 : ℂ) • a := by
    apply lp.ext; funext n
    have := hc n
    rw [mul_add, mul_one] at this
    exact this
  have h2 := congrArg (fun q => compression W (ρ q)) h1
  rw [act_add, act_smul, act_mul m hcP (fun n => mul_mem (star_mem (ha n)) (ha n)),
    act_mul m (fun n => star_mem (ha n)) ha, map_star, act_star] at h2
  rw [mul_add, mul_one]
  exact h2

private theorem seqAlg_dense (m : Model ω ρ J P Ω W w) (e : lp (fun _ : ℕ => E →L[ℂ] E) ∞)
    (he : ∀ n, e n = 1) : DenseRange (orbit (seqAlg m e he) w) := by
  refine m.hd.mono ?_
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨⟨_, (mem_seqAlg m e he).mpr ⟨a, ha, rfl⟩⟩, rfl⟩

private theorem seqAlg_trace (m : Model ω ρ J P Ω W w) (e : lp (fun _ : ℕ => E →L[ℂ] E) ∞)
    (he : ∀ n, e n = 1) : ∀ x ∈ seqAlg m e he, ∀ y ∈ seqAlg m e he,
      ⟪(x * y) w, w⟫_ℂ = ⟪(y * x) w, w⟫_ℂ := by
  have key (a b : lp (fun _ : ℕ => E →L[ℂ] E) ∞) (ha : ∀ n, a n ∈ P) (hb : ∀ n, b n ∈ P) :
      Tendsto (fun n => ⟪(a n * b n) Ω, Ω⟫_ℂ) (ω : Filter ℕ)
        (𝓝 ⟪(compression W (ρ a) * compression W (ρ b)) w, w⟫_ℂ) := by
    have h := m.hlim (a * b) Ω Ω
    rw [← m.hw, m.hact (a * b) (fun n => mul_mem (ha n) (hb n)), W.inner_map_map,
      act_mul m ha hb] at h
    exact h
  intro x hx y hy
  obtain ⟨a, ha, rfl⟩ := (mem_seqAlg m e he).mp hx
  obtain ⟨b, hb, rfl⟩ := (mem_seqAlg m e he).mp hy
  exact tendsto_nhds_unique (key a b ha hb)
    ((key b a hb ha).congr fun n => m.htr _ (hb n) _ (ha n))

private theorem seqAlg_lift (m : Model ω ρ J P Ω W w) (e : lp (fun _ : ℕ => E →L[ℂ] E) ∞)
    (he : ∀ n, e n = 1) {x : B →L[ℂ] B}
    (hx : x ∈ Set.centralizer (Set.centralizer (seqAlg m e he : Set (B →L[ℂ] B))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : lp (fun _ : ℕ => E →L[ℂ] E) ∞, (∀ n, a n ∈ P) ∧ (∀ n, ‖a n‖ ≤ ‖x‖ + ε) ∧
      compression W (ρ a) = x := by
  let M := seqAlg m e he
  let N := StarSubalgebra.centralizer ℂ
    (StarSubalgebra.centralizer ℂ (M : Set (B →L[ℂ] B)) : Set (B →L[ℂ] B))
  have hN : (N : Set (B →L[ℂ] B)) = Set.centralizer (Set.centralizer (M : Set (B →L[ℂ] B))) := by
    rw [coe_cent, coe_cent]
  have hMN : ∀ y ∈ M, y ∈ N := by
    intro y hy
    change y ∈ (N : Set (B →L[ℂ] B))
    rw [hN]
    exact Set.subset_centralizer_centralizer hy
  have hxN : x ∈ N := by change x ∈ (N : Set (B →L[ℂ] B)); rwa [hN]
  let r := ‖x‖ + ε
  have hr : 0 < r := by positivity
  let x' := ((r : ℂ)⁻¹) • x
  have hx'N : x' ∈ N := N.smul_mem hxN _
  have hx'n : ‖x'‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr]
    simp only [r]; linarith
  have hx' : x' ∈ Set.centralizer (Set.centralizer (M : Set (B →L[ℂ] B))) := by
    rw [← hN]; exact hx'N
  choose a ha hn hclose using fun k : ℕ => kaplansky_lift m e he hx' hx'n
    (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity)
  obtain ⟨b, hb, hbn, hbw⟩ := diagonal m a ha hn (x' w) hclose
  have hsep : compression W (ρ b) = x' := by
    apply sub_eq_zero.mp
    apply separating N w (fun p hp q hq => trace_bicommutant M w (seqAlg_trace m e he)
      (hN ▸ (show p ∈ (N : Set (B →L[ℂ] B)) from hp))
      (hN ▸ (show q ∈ (N : Set (B →L[ℂ] B)) from hq)))
      ((seqAlg_dense m e he).mono (by
        rintro _ ⟨y, rfl⟩
        exact ⟨⟨y.1, hMN y.1 y.2⟩, rfl⟩))
      (sub_mem (hMN _ ((mem_seqAlg m e he).mpr ⟨b, hb, rfl⟩)) hx'N)
    change compression W (ρ b) w - x' w = 0
    rw [hbw, sub_self]
  refine ⟨(r : ℂ) • b, fun n => P.smul_mem (hb n) _, fun n => ?_, ?_⟩
  · change ‖(r : ℂ) • b n‖ ≤ r
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le (hbn n)
  · rw [act_smul, hsep]
    exact smul_inv_smul₀ (by exact_mod_cast hr.ne') x

private theorem seqAlg_bicomm (m : Model ω ρ J P Ω W w) (e : lp (fun _ : ℕ => E →L[ℂ] E) ∞)
    (he : ∀ n, e n = 1) :
    Set.centralizer (Set.centralizer (seqAlg m e he : Set (B →L[ℂ] B))) = seqAlg m e he := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨a, ha, -, h⟩ := seqAlg_lift m e he hx one_pos
    exact (mem_seqAlg m e he).mpr ⟨a, ha, h⟩
  · exact Set.subset_centralizer_centralizer

end ModelLemmas

private def seqOrbit (ρ : lp (fun _ : ℕ => E →L[ℂ] E) ∞ →⋆ₙₐ[ℂ] (U →L[ℂ] U))
    (P : StarSubalgebra ℂ (E →L[ℂ] E)) (v : U) : Submodule ℂ U where
  carrier := {η | ∃ a : lp (fun _ : ℕ => E →L[ℂ] E) ∞, (∀ n, a n ∈ P) ∧ ρ a v = η}
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, fun n => add_mem (ha n) (hb n), by rw [map_add]; rfl⟩
  zero_mem' := ⟨0, fun _ => zero_mem P, by rw [map_zero]; rfl⟩
  smul_mem' := by
    rintro z _ ⟨a, ha, rfl⟩
    exact ⟨z • a, fun n => P.smul_mem (ha n) z, by rw [map_smul]; rfl⟩

private theorem exists_model (ω : Ultrafilter ℕ) (hω : (ω : Filter ℕ) ≤ cofinite)
    (ρ : lp (fun _ : ℕ => E →L[ℂ] E) ∞ →⋆ₙₐ[ℂ] (U →L[ℂ] U)) (J : E →ₗᵢ[ℂ] U)
    (hlim : ∀ (a : lp (fun _ : ℕ => E →L[ℂ] E) ∞) ξ η,
      Tendsto (fun n => ⟪a n ξ, η⟫_ℂ) (ω : Filter ℕ) (nhds ⟪ρ a (J ξ), J η⟫_ℂ))
    (P : StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E)
    (htr : ∀ x ∈ P, ∀ y ∈ P, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (hP : Set.centralizer (Set.centralizer (P : Set (E →L[ℂ] E))) = P)
    (e : lp (fun _ : ℕ => E →L[ℂ] E) ∞) (he : ∀ n, e n = 1) :
    ∃ (B : Type) (_ : NormedAddCommGroup B) (_ : InnerProductSpace ℂ B) (_ : CompleteSpace B)
      (W : B →ₗᵢ[ℂ] U) (w : B), Model ω ρ J P Ω W w := by
  let S := seqOrbit ρ P (J Ω)
  let K := S.topologicalClosure
  have : CompleteSpace K := S.isClosed_topologicalClosure.completeSpace_coe
  let W : K →ₗᵢ[ℂ] U := K.subtypeₗᵢ
  have hΩ : J Ω ∈ K := subset_closure ⟨e, fun n => (he n).symm ▸ one_mem P,
    limit_action ω ρ J hlim e 1 he Ω⟩
  let w : K := ⟨J Ω, hΩ⟩
  have hinv (a : lp (fun _ : ℕ => E →L[ℂ] E) ∞) (ha : ∀ n, a n ∈ P) (ξ : K) :
      ρ a ξ.1 ∈ K := by
    refine (isClosed_closure.preimage (ρ a).continuous).closure_subset_iff.mpr ?_ ξ.2
    rintro _ ⟨b, hb, rfl⟩
    exact subset_closure ⟨a * b, fun n => mul_mem (ha n) (hb n), by rw [map_mul]; rfl⟩
  have hact (a : lp (fun _ : ℕ => E →L[ℂ] E) ∞) (ha : ∀ n, a n ∈ P) (ξ : K) :
      ρ a (W ξ) = W (compression W (ρ a) ξ) := by
    have h1 : W.toContinuousLinearMap.adjoint (W ⟨ρ a ξ.1, hinv a ha ξ⟩) =
        ⟨ρ a ξ.1, hinv a ha ξ⟩ := DFunLike.congr_fun W.adjoint_comp_self _
    exact (congrArg W h1).symm
  refine ⟨K, inferInstance, inferInstance, inferInstance, W, w, hω, hlim, htr, hP, rfl, hact, ?_⟩
  apply Subtype.dense_iff.mpr
  intro ξ hξ
  refine closure_mono ?_ (show ξ ∈ closure (S : Set U) from hξ)
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨compression W (ρ a) w, ⟨a, ha, rfl⟩, (hact a ha w).symm⟩

theorem ambient : OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1.H1 := by
  intro E U _ _ _ _ _ _ ω hω
  dsimp only
  intro ρ J c hc hlim P R Ω u _hΩ htr hcyc hRP hP hR hu
  obtain ⟨B, _, _, _, W, w, m⟩ := exists_model ω hω ρ J hlim P Ω htr hP (c 1) (hc 1)
  let M := seqAlg m (c 1) (hc 1)
  have hM : Set.centralizer (Set.centralizer (M : Set (B →L[ℂ] B))) = M := seqAlg_bicomm m _ _
  have hcP (x : P) : ∀ n, c x.1 n ∈ P := fun n => (hc x.1 n).symm ▸ x.2
  have huP : ∀ n, u n ∈ P := fun n => hRP (hu n).1
  let act := fun a => compression W (ρ a)
  -- the constant copy
  let π₀ : P →⋆ₐ[ℂ] (B →L[ℂ] B) :=
    { toFun := fun x => act (c x.1)
      map_one' := act_one m _ (hc 1)
      map_mul' := fun x y => by
        rw [← act_mul m (hcP x) (hcP y)]
        congr 2
        apply lp.ext; funext n
        change c (x.1 * y.1) n = c x.1 n * c y.1 n
        rw [hc, hc, hc]
      map_zero' := by
        have h : c (0 : P).1 = (0 : ℂ) • c 1 := by
          apply lp.ext; funext n
          change c 0 n = (0 : ℂ) • c 1 n
          rw [hc, zero_smul]
        change compression W (ρ (c (0 : P).1)) = 0
        rw [h, act_smul, zero_smul]
      map_add' := fun x y => by
        rw [← act_add]
        congr 2
        apply lp.ext; funext n
        change c (x.1 + y.1) n = c x.1 n + c y.1 n
        rw [hc, hc, hc]
      commutes' := fun z => by
        have h : c (algebraMap ℂ P z).1 = z • c 1 := by
          apply lp.ext; funext n
          change c (algebraMap ℂ (E →L[ℂ] E) z) n = z • c 1 n
          rw [hc, hc, Algebra.algebraMap_eq_smul_one]
        change compression W (ρ (c (algebraMap ℂ P z).1)) = _
        rw [h, act_smul, act_one m _ (hc 1), Algebra.algebraMap_eq_smul_one]
      map_star' := fun x => by
        change compression W (ρ (c (star x.1))) = star (compression W (ρ (c x.1)))
        rw [← act_star, ← map_star]
        congr 2
        apply lp.ext; funext n
        change c (star x.1) n = star (c x.1 n)
        rw [hc, hc] }
  have hJc (x : E →L[ℂ] E) (ξ : E) : ρ (c x) (J ξ) = J (x ξ) :=
    limit_action ω ρ J hlim (c x) x (hc x) ξ
  have hπW (x : P) (ξ : B) : ρ (c x.1) (W ξ) = W (π₀ x ξ) := m.hact _ (hcP x) ξ
  have hJr (ξ : E) : ∃ b, W b = J ξ := by
    have hclosed : IsClosed (Set.range W) := W.isometry.isUniformInducing.isComplete_range.isClosed
    have hclosed' : IsClosed (J ⁻¹' Set.range W) := hclosed.preimage J.isometry.continuous
    refine hclosed'.closure_subset_iff.mpr ?_ (hcyc ξ)
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨π₀ ⟨x, hx⟩ w, ?_⟩
    rw [← hπW, m.hw, hJc]
  choose V₀ hV₀ using hJr
  let V : E →ₗᵢ[ℂ] B :=
    { toFun := V₀
      map_add' := fun x y => W.injective (by rw [map_add, hV₀, hV₀, hV₀, map_add])
      map_smul' := fun z x => W.injective (by rw [hV₀, map_smul, RingHom.id_apply, map_smul, hV₀])
      norm_map' := fun x => by
        change ‖V₀ x‖ = ‖x‖
        rw [← W.norm_map, hV₀, J.norm_map] }
  have hV (ξ : E) : W (V ξ) = J ξ := hV₀ ξ
  have hVw : V Ω = w := W.injective ((hV Ω).trans m.hw.symm)
  have hπV (x : P) (ξ : E) : π₀ x (V ξ) = V (x.1 ξ) :=
    W.injective (by rw [← hπW, hV, hJc, hV])
  have hπinj : Function.Injective π₀ := by
    intro x y h
    apply Subtype.ext
    ext ξ
    exact V.injective (by rw [← hπV, ← hπV, h])
  -- the unitary
  let v : B →L[ℂ] B := act u
  have hvs : star v = act (star u) := by
    change star (compression W (ρ u)) = compression W (ρ (star u))
    rw [map_star, act_star]
  have husP : ∀ n, (star u) n ∈ P := fun n => star_mem (huP n)
  have hv1 : star v * v = 1 := by
    rw [hvs]
    change compression W (ρ (star u)) * compression W (ρ u) = 1
    rw [← act_mul m husP huP]
    exact act_one m _ fun n => (hu n).2.1
  have hv2 : v * star v = 1 := by
    rw [hvs]
    change compression W (ρ u) * compression W (ρ (star u)) = 1
    rw [← act_mul m huP husP]
    exact act_one m _ fun n => (hu n).2.2
  have hvM : v ∈ M := (mem_seqAlg m _ _).mpr ⟨u, huP, rfl⟩
  let ι : R →⋆ₐ[ℂ] P := R.subtype.codRestrict P (fun x => hRP x.2)
  have hcR (x : R) : ∀ n, c x.1 n ∈ P := hcP (ι x)
  let σ₀ : R →⋆ₐ[ℂ] (B →L[ℂ] B) :=
    { toFun := fun x => v * π₀ (ι x) * star v
      map_one' := by rw [map_one, map_one, mul_one, hv2]
      map_mul' := fun x y => by
        rw [map_mul, map_mul]
        calc v * (π₀ (ι x) * π₀ (ι y)) * star v =
            v * π₀ (ι x) * 1 * (π₀ (ι y) * star v) := by noncomm_ring
          _ = _ := by rw [← hv1]; noncomm_ring
      map_zero' := by rw [map_zero, map_zero, mul_zero, zero_mul]
      map_add' := fun x y => by rw [map_add, map_add, mul_add, add_mul]
      commutes' := fun z => by
        rw [AlgHomClass.commutes, AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one,
          mul_smul_comm, mul_one, smul_mul_assoc, hv2]
      map_star' := fun x => by
        rw [map_star, map_star, star_mul, star_mul, star_star, mul_assoc] }
  have hσ (x : R) : σ₀ x = v * π₀ (ι x) * star v := rfl
  have hσinj : Function.Injective σ₀ := by
    intro x y h
    have h' : star v * σ₀ x * v = star v * σ₀ y * v := by rw [h]
    have hh (z : R) : star v * σ₀ z * v = π₀ (ι z) := by
      rw [hσ]
      calc star v * (v * π₀ (ι z) * star v) * v =
          (star v * v) * π₀ (ι z) * (star v * v) := by noncomm_ring
        _ = _ := by rw [hv1, one_mul, mul_one]
    rw [hh, hh] at h'
    exact Subtype.ext (congrArg (fun z : P => z.1) (hπinj h'))
  have hπM (x : P) : π₀ x ∈ M := (mem_seqAlg m _ _).mpr ⟨c x.1, hcP x, rfl⟩
  have hσM (x : R) : σ₀ x ∈ M := mul_mem (mul_mem hvM (hπM _)) (star_mem hvM)
  -- cyclic vectors for the commutants
  have hMtr := seqAlg_trace m (c 1) (hc 1)
  have hMd : DenseRange (orbit (StarSubalgebra.centralizer ℂ (M : Set (B →L[ℂ] B))) w) :=
    commutant_cyclic M w (fun x hx => separating M w hMtr (seqAlg_dense m _ _) hx) hM
  have hcyc' : DenseRange (orbit P Ω) := hcyc.mono (by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩)
  have hPd : DenseRange (orbit (StarSubalgebra.centralizer ℂ (P : Set (E →L[ℂ] E))) Ω) :=
    commutant_cyclic P Ω (fun x hx => separating P Ω htr hcyc' hx) hP
  have hRd := dense_from_commutant hRP Ω hPd
  let C : Set (B →L[ℂ] B) := Set.centralizer (M : Set (B →L[ℂ] B))
  have hCd : Dense {ξ | ∃ y ∈ C, ξ = y w} := hMd.mono (by
    rintro _ ⟨y, rfl⟩
    refine ⟨y.1, ?_, rfl⟩
    have := y.2
    change y.1 ∈ Set.centralizer (M : Set (B →L[ℂ] B))
    rw [← coe_cent]
    exact this)
  have hVV (ξ : E) : V.toContinuousLinearMap.adjoint (V ξ) = ξ :=
    DFunLike.congr_fun V.adjoint_comp_self ξ
  have hnA := normal_transport P π₀ V.toContinuousLinearMap (fun x ξ => (hπV x ξ).symm) Ω (hVV Ω)
    hPd C (fun y hy x => hy _ (hπM x)) (by
      change Dense {ξ | ∃ y ∈ C, ξ = y (V Ω)}
      rwa [hVw]) Set.univ (by
      rw [Set.image_univ, show Set.range (Subtype.val : P → _) = (P : Set (E →L[ℂ] E)) from
        Subtype.range_coe_subtype, hP])
  have hvv (ξ : B) : star v (v ξ) = ξ := DFunLike.congr_fun hv1 ξ
  have hvv' (ξ : B) : v (star v ξ) = ξ := DFunLike.congr_fun hv2 ξ
  have hnD (s : Set R)
      (hs : Set.centralizer (Set.centralizer (Subtype.val '' s : Set (E →L[ℂ] E))) = R) :
      Set.centralizer (Set.centralizer ((fun x => σ₀ x) '' s)) = Set.range fun x : R => σ₀ x := by
    apply normal_transport R σ₀ (v.comp V.toContinuousLinearMap) ?_ Ω ?_ hRd C
      (fun y hy x => hy _ (hσM x)) ?_ s hs
    · intro x ξ
      change v (V (x.1 ξ)) = v (π₀ (ι x) (star v (v (V ξ))))
      rw [hvv, hπV]
      rfl
    · rw [adjoint_comp]
      change V.toContinuousLinearMap.adjoint (star v (v (V Ω))) = Ω
      rw [hvv, hVV]
    · have hsurj : Function.Surjective v := fun ξ => ⟨star v ξ, hvv' ξ⟩
      have := hsurj.denseRange.dense_image v.continuous hCd
      refine this.mono ?_
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨y, hy, ?_⟩
      change v (y w) = y (v (V Ω))
      rw [hVw]
      exact DFunLike.congr_fun (hy v hvM) w
  refine ⟨B, inferInstance, inferInstance, inferInstance, M, σ₀.range, π₀.range, V, W,
    StarAlgEquiv.ofInjective π₀ hπinj, StarAlgEquiv.ofInjective σ₀ hσinj, ?_, ?_, hM, ?_, ?_, ?_,
    hV, hπV, hπW, ?_, ?_, ?_⟩
  · rw [hVw]; exact hMtr
  · rw [hVw]
    refine m.hd.mono ?_
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨_, (mem_seqAlg m _ _).mpr ⟨a, ha, rfl⟩, rfl⟩
  · rintro _ ⟨x, rfl⟩; exact hπM x
  · rintro _ ⟨x, rfl⟩; exact hσM x
  · rw [Set.image_univ] at hnA
    exact hnA
  · intro x ξ
    have h1 : ∀ n, (u * c x.1 * star u) n ∈ P := fun n =>
      mul_mem (mul_mem (huP n) (hcR x n)) (husP n)
    rw [m.hact _ h1]
    have h2 : compression W (ρ (u * c x.1 * star u)) = σ₀ x := by
      rw [act_mul m (fun n => mul_mem (huP n) (hcR x n)) husP, act_mul m huP (hcR x), hσ,
        hvs]
      rfl
    rw [h2]
    rfl
  · intro s hs
    exact hnD s hs
  · intro x hx ε hε
    obtain ⟨a, ha, han, hax⟩ := seqAlg_lift m (c 1) (hc 1) (show x ∈ Set.centralizer (Set.centralizer (M : Set (B →L[ℂ] B))) by
      rw [hM]; exact hx) hε
    refine ⟨a, fun n => ⟨ha n, han n⟩, fun ξ => ?_, fun ξ => ?_⟩
    · rw [m.hact a ha, hax]
    · rw [m.hact (star a) (fun n => star_mem (ha n)), map_star, act_star, hax]

end

end OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1.H1 :=
  OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1.ambient
