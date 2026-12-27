import OMAReductions.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1

open scoped InnerProductSpace BigOperators
open ContinuousLinearMap

noncomputable section

private abbrev Rows (n : ℕ) := Bool × Bool × Option (Fin n)

private abbrev Vectors (ι L : Type) := PiLp 2 (fun _ : ι => L)

section

variable {ι K L : Type} [Fintype ι] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]

private def liftCLM (J : K →L[ℂ] L) : Vectors ι K →L[ℂ] Vectors ι L :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i =>
      J.comp (PiLp.proj 2 (fun _ : ι => K) i))

omit [Fintype ι] in
private lemma lift_apply (J : K →L[ℂ] L) (w : Vectors ι K) (i : ι) :
    liftCLM J w i = J (w i) := rfl

end

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private def DiffuseFiniteFactor (P : StarSubalgebra ℂ (E →L[ℂ] E)) : Prop :=
  Set.centralizer (Set.centralizer (P : Set (E →L[ℂ] E))) = P ∧
  (∀ x ∈ P, x ∈ Set.centralizer (P : Set (E →L[ℂ] E)) →
    ∃ c : ℂ, x = c • (1 : E →L[ℂ] E)) ∧
  (¬ ∃ p ∈ P, IsStarProjection p ∧ p ≠ 0 ∧
    ∀ q ∈ P, IsStarProjection q → q * p = q → q = 0 ∨ q = p) ∧
  (∀ v ∈ P, star v * v = 1 → v * star v = 1)

private def TracialModel (P : StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) : Prop :=
  ‖Ω‖ = 1 ∧
  (∀ x ∈ P, ∀ y ∈ P, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) ∧
  Dense {ξ : E | ∃ x ∈ P, ξ = x Ω} ∧
  DiffuseFiniteFactor P


end

section
variable {ι A K L : Type} [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

private def pack (B : ι → K →L[ℂ] L) : K →L[ℂ] Vectors ι L :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi B)

omit [Fintype ι] [DecidableEq ι] [CompleteSpace K] [CompleteSpace L] in
private lemma pack_apply (B : ι → K →L[ℂ] L) (k : K) (i : ι) :
    pack B k i = B i k := rfl

omit [DecidableEq ι] in
private lemma pack_adjoint_self (B : ι → K →L[ℂ] L) :
    (pack B).adjoint.comp (pack B) = ∑ i, (B i).adjoint.comp (B i) := by
  ext k : 1
  apply ext_inner_right ℂ
  intro t
  simp only [comp_apply, adjoint_inner_left, PiLp.inner_apply, pack_apply, sum_apply, sum_inner]

private def SingleTransfer (f : A → K →L[ℂ] K) (g : A → L →L[ℂ] L) : Prop :=
  ∀ (p : K →L[ℂ] K), IsStarProjection p → (∀ a, Commute p (f a)) →
    ∀ v : K, p v = 0 →
    ∃ (B : K →L[ℂ] L) (q : K →L[ℂ] K),
      IsStarProjection q ∧ p * q = 0 ∧ q * p = 0 ∧ (∀ a, Commute q (f a)) ∧
      B.adjoint.comp B = q ∧ q v = v ∧ (∀ a k, g a (B k) = B (f a k))

-- Add one cyclic space orthogonal to the support already used.
private lemma finite_transfer (f : A → K →L[ℂ] K) (g : A → L →L[ℂ] L)
    (h : SingleTransfer f g) (v : ι → K) :
    ∃ (J : K →L[ℂ] Vectors ι L), ‖J‖ ≤ 1 ∧
      (∀ a k i, J (f a k) i = g a (J k i)) ∧
      (∀ i, J.adjoint (J (v i)) = v i) := by
  have build (s : Finset ι) :
      ∃ (B : ι → K →L[ℂ] L) (p : K →L[ℂ] K),
        IsStarProjection p ∧ (∀ a, Commute p (f a)) ∧
        (∑ i, (B i).adjoint.comp (B i)) = p ∧
        (∀ i ∈ s, p (v i) = v i) ∧ (∀ i ∉ s, B i = 0) ∧
        (∀ i a k, g a (B i k) = B i (f a k)) := by
    induction s using Finset.induction_on with
    | empty =>
        refine ⟨fun _ => 0, 0, by simp, fun a => Commute.zero_left _, by simp,
          by simp, by simp, ?_⟩
        simp
    | @insert i s hi ih =>
        obtain ⟨B, p, hp, hpc, hsum, hfix, hB0, hB⟩ := ih
        have hBi : B i = 0 := hB0 i hi
        have hpid : p * p = p := hp.isIdempotentElem
        have hv : p (v i - p (v i)) = 0 := by
          rw [map_sub, ← mul_apply_eq_comp, hpid, sub_self]
        obtain ⟨C, q, hq, hpq, hqp, hqc, hCq, hqv, hC⟩ := h p hp hpc _ hv
        let D := Function.update B i C
        have hDsum : (∑ j, (D j).adjoint.comp (D j)) = p + q := by
          have eqF (j : ι) : (D j).adjoint.comp (D j) =
              (B j).adjoint.comp (B j) + (if j = i then q else 0) := by
            by_cases hj : j = i
            · subst j
              simp [D, hBi, hCq]
            · simp [D, hj]
          simp [eqF, Finset.sum_add_distrib, hsum]
        refine ⟨D, p + q, hp.add hq hpq, fun a => (hpc a).add_left (hqc a), hDsum, ?_, ?_, ?_⟩
        · intro j hj
          have hqp_apply (x : K) : q (p x) = 0 := by
            rw [← mul_apply_eq_comp, hqp, zero_apply]
          rcases Finset.mem_insert.mp hj with hji | hj
          · subst j
            have hqr : q (v i) = v i - p (v i) := by
              rwa [map_sub, hqp_apply, sub_zero] at hqv
            rw [add_apply, hqr]
            abel
          · have hqj : q (v j) = 0 := (congrArg q (hfix j hj).symm).trans (hqp_apply _)
            rw [add_apply, hqj, add_zero, hfix j hj]
        · intro j hj
          have hji : j ≠ i := fun he => hj (he ▸ Finset.mem_insert_self i s)
          exact (Function.update_of_ne hji C B).trans
            (hB0 j fun hjs => hj (Finset.mem_insert_of_mem hjs))
        · intro j a k
          by_cases hji : j = i
          · subst j
            simpa [D] using hC a k
          · simpa [D, Function.update_of_ne hji] using hB j a k
  obtain ⟨B, p, hp, _, hsum, hfix, _, hB⟩ := build Finset.univ
  let J := pack B
  have hJp : J.adjoint.comp J = p := (pack_adjoint_self B).trans hsum
  refine ⟨J, ?_, fun a k i => (hB i a k).symm, ?_⟩
  · apply opNorm_le_bound _ zero_le_one
    intro k
    rw [one_mul]
    have hinner : ⟪J k, J k⟫_ℂ = ⟪p k, k⟫_ℂ := by
      rw [← adjoint_inner_left, ← comp_apply, hJp]
    have hpbound : ‖p k‖ ≤ ‖k‖ := (p.le_opNorm k).trans (by nlinarith [IsStarProjection.norm_le p hp, norm_nonneg k])
    have hs : ‖J k‖ ^ 2 ≤ ‖k‖ ^ 2 := calc
      _ = ‖⟪J k, J k⟫_ℂ‖ := by simp [inner_self_eq_norm_sq_to_K]
      _ = ‖⟪p k, k⟫_ℂ‖ := congrArg norm hinner
      _ ≤ ‖p k‖ * ‖k‖ := norm_inner_le_norm _ _
      _ ≤ _ := by simpa [pow_two] using mul_le_mul_of_nonneg_right hpbound (norm_nonneg k)
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hs
  · intro i
    rw [← comp_apply, hJp]
    exact hfix i (Finset.mem_univ _)
end
section
variable {ι E : Type} [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private def blockOp (X : Matrix ι ι (E →L[ℂ] E)) : Vectors ι E →L[ℂ] Vectors ι E :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i =>
      ∑ j, (X i j).comp (PiLp.proj 2 (fun _ : ι => E) j))

omit [DecidableEq ι] [CompleteSpace E] in
private lemma block_apply (X : Matrix ι ι (E →L[ℂ] E)) (w : Vectors ι E) (i : ι) :
    blockOp X w i = ∑ j, X i j (w j) := by
  change (∑ j, (X i j).comp (PiLp.proj 2 (fun _ : ι => E) j)) w = _
  simp

omit [DecidableEq ι] in
private lemma block_star (X : Matrix ι ι (E →L[ℂ] E)) :
    blockOp (star X) = (blockOp X).adjoint := by
  apply (eq_adjoint_iff _ _).mpr
  intro w z
  simp only [PiLp.inner_apply, block_apply, sum_inner, inner_sum,
    Matrix.star_apply, star_eq_adjoint, adjoint_inner_left]
  exact Finset.sum_comm

private def blockMat {A : Type} [Semiring A] [StarRing A] [Algebra ℂ A]
    (f : A →⋆ₐ[ℂ] (E →L[ℂ] E)) (X : CStarMatrix ι ι A) :
    Matrix ι ι (E →L[ℂ] E) :=
  (CStarMatrix.ofMatrix.symm X).map f

-- Faithful representations preserve the matrix norm through this action.
private def blockRep {A : Type} [Semiring A] [StarRing A] [Algebra ℂ A]
    (f : A →⋆ₐ[ℂ] (E →L[ℂ] E)) : CStarMatrix ι ι A →⋆ₐ[ℂ] (Vectors ι E →L[ℂ] Vectors ι E) where
  toFun X := blockOp (blockMat f X)
  map_zero' := by
    ext w i
    change blockOp (blockMat f 0) w i = 0
    rw [block_apply]
    simp [blockMat]
  map_add' X Y := by
    ext w i
    change blockOp (blockMat f (X + Y)) w i =
      blockOp (blockMat f X) w i + blockOp (blockMat f Y) w i
    simp [block_apply, blockMat, Finset.sum_add_distrib]
  map_one' := by
    ext w i
    change blockOp (blockMat f 1) w i = w i
    rw [block_apply]
    rw [Finset.sum_eq_single i]
    · simp [blockMat]
    · intro j _ hji
      simp [blockMat, Ne.symm hji]
    · simp
  map_mul' X Y := by
    ext w i
    change blockOp (blockMat f (X * Y)) w i =
      blockOp (blockMat f X) (blockOp (blockMat f Y) w) i
    simp only [block_apply, blockMat, Matrix.map_apply, CStarMatrix.ofMatrix_symm_apply,
      CStarMatrix.mul_apply, map_sum, map_mul, mul_apply_eq_comp, sum_apply]
    rw [Finset.sum_comm]
  commutes' c := by
    ext w i
    change blockOp (blockMat f (algebraMap ℂ (CStarMatrix ι ι A) c)) w i = c • w i
    rw [block_apply]
    simp only [blockMat, Matrix.map_apply, CStarMatrix.ofMatrix_symm_apply, CStarMatrix.algebraMap_apply]
    rw [Finset.sum_eq_single i]
    · simp [Algebra.algebraMap_eq_smul_one]
    · intro j _ hji
      simp [Ne.symm hji]
    · simp
  map_star' X := by
    change blockOp (blockMat f (star X)) = (blockOp (blockMat f X)).adjoint
    rw [← block_star]
    congr 1
    apply Matrix.ext
    intro i j
    exact map_star f (X j i)

private lemma blockRep_injective {A : Type} [Semiring A] [StarRing A] [Algebra ℂ A]
    (f : A →⋆ₐ[ℂ] (E →L[ℂ] E)) (hf : Function.Injective f) :
    Function.Injective (blockRep (ι := ι) f) := by
  intro X Y h
  apply CStarMatrix.ext
  intro i j
  apply hf
  ext z
  have hz := congrArg (fun T : Vectors ι E →L[ℂ] Vectors ι E => T (PiLp.single 2 j z) i) h
  change blockOp (blockMat f X) (PiLp.single 2 j z) i =
    blockOp (blockMat f Y) (PiLp.single 2 j z) i at hz
  simpa [block_apply, PiLp.single_apply, apply_ite, blockMat] using hz

end

section

variable {A K L : Type} [Ring A] [StarRing A] [Algebra ℂ A]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

private def orbit (f : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (v : K) : A →ₗ[ℂ] K where
  toFun a := f a v
  map_add' a b := by simp
  map_smul' c a := by simp

private lemma orbit_norm (f : A →⋆ₐ[ℂ] (K →L[ℂ] K))
    (g : A →⋆ₐ[ℂ] (L →L[ℂ] L)) (v : K) (u : L)
    (h : ∀ a, ⟪f a v, v⟫_ℂ = ⟪g a u, u⟫_ℂ) (a : A) :
    ‖orbit g u a‖ = ‖orbit f v a‖ := by
  have hsq := h (star a * a)
  simp only [map_mul, map_star, mul_apply_eq_comp, star_eq_adjoint, adjoint_inner_left] at hsq
  have hr := congrArg (RCLike.re : ℂ → ℝ) hsq
  simp only [← norm_sq_eq_re_inner] at hr
  change ‖g a u‖ = ‖f a v‖
  nlinarith [norm_nonneg (f a v), norm_nonneg (g a u)]

-- Equal vector functionals identify the cyclic representations by an isometry.
private lemma vector_state_transfer (f : A →⋆ₐ[ℂ] (K →L[ℂ] K))
    (g : A →⋆ₐ[ℂ] (L →L[ℂ] L))
    (h : ∀ v : K, ∃ u : L, ∀ a, ⟪f a v, v⟫_ℂ = ⟪g a u, u⟫_ℂ) :
    SingleTransfer f g := by
  intro p hp hpc v hpv
  obtain ⟨u, hu⟩ := h v
  let F := orbit f v
  let G := orbit g u
  let V := (LinearMap.range F).topologicalClosure
  let e : A →ₗ[ℂ] V := F.codRestrict V fun a =>
    Submodule.le_topologicalClosure _ (LinearMap.mem_range_self F a)
  have he : DenseRange e := by
    apply Subtype.dense_iff.mpr
    rw [← Set.range_comp]
    exact fun _ hx => hx
  have hnorm (a : A) : ‖G a‖ = ‖e a‖ := orbit_norm f g v u hu a
  let D := G.extendOfNorm e
  have hD (a : A) : D (e a) = G a :=
    LinearMap.extendOfNorm_eq he ⟨1, fun a => by rw [one_mul, hnorm]⟩ a
  have hDn (x : V) : ‖D x‖ = ‖x‖ :=
    he.induction_on x (isClosed_eq (by fun_prop) (by fun_prop))
      (fun a => (congrArg norm (hD a)).trans (hnorm a))
  let Dlin : V →ₗᵢ[ℂ] L := ⟨D.toLinearMap, hDn⟩
  let q := V.starProjection
  have hq : IsStarProjection q :=
    ⟨V.isIdempotentElem_starProjection, isSelfAdjoint_iff_isSymmetric.mpr V.starProjection_isSymmetric⟩
  have hpf (x : V) : p x = 0 := by
    refine he.induction_on x (isClosed_eq (by fun_prop) continuous_const) ?_
    intro a
    change p (f a v) = 0
    have hc := DFunLike.congr_fun (hpc a).eq v
    simpa [mul_apply_eq_comp, hpv] using hc
  have hpq : p * q = 0 := by
    ext x
    exact hpf (V.orthogonalProjectionOnto x)
  have hqp : q * p = 0 := by
    simpa [star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq] using congrArg star hpq
  have hv : v ∈ V := by
    have hv' : (e 1 : K) ∈ V := (e 1).property
    change f 1 v ∈ V at hv'
    simpa using hv'
  have hinv (a : A) (x : V) : f a x ∈ V := by
    refine he.induction_on x ((LinearMap.range F).isClosed_topologicalClosure.preimage (by fun_prop)) ?_
    intro b
    have hx := (e (a * b)).property
    change f (a * b) v ∈ V at hx
    change f a (f b v) ∈ V
    simpa only [map_mul, mul_apply_eq_comp] using hx
  let fV (a : A) : V →L[ℂ] V :=
    ((f a).comp V.subtypeL).codRestrict V (hinv a)
  have hDint (a : A) (x : V) : g a (D x) = D (fV a x) := by
    refine he.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro b
    have hfV : fV a (e b) = e (a * b) := by
      apply Subtype.ext
      change f a (f b v) = f (a * b) v
      rw [map_mul, mul_apply_eq_comp]
    rw [hfV, hD, hD]
    change g a (g b u) = g (a * b) u
    rw [map_mul, mul_apply_eq_comp]
  have hqcomm (a : A) : Commute q (f a) := by
    ext x : 1
    change q (f a x) = f a (q x)
    apply V.eq_starProjection_of_mem_of_inner_eq_zero (hinv a (V.orthogonalProjectionOnto x))
    intro y hy
    have hya := hinv (star a) ⟨y, hy⟩
    change f (star a) y ∈ V at hya
    rw [← map_sub, ← adjoint_inner_right]
    change ⟪x - V.starProjection x, (f a).adjoint y⟫_ℂ = 0
    simpa only [map_star, star_eq_adjoint] using V.starProjection_inner_eq_zero x _ hya
  let B := D.comp V.orthogonalProjectionOnto
  refine ⟨B, q, hq, hpq, hqp, hqcomm, ?_, V.starProjection_eq_self_iff.mpr hv, ?_⟩
  · ext x : 1
    apply ext_inner_right ℂ
    intro y
    rw [comp_apply, adjoint_inner_left]
    change ⟪Dlin (V.orthogonalProjectionOnto x), Dlin (V.orthogonalProjectionOnto y)⟫_ℂ =
      ⟪q x, y⟫_ℂ
    rw [Dlin.inner_map_map]
    exact V.inner_orthogonalProjectionOnto_eq_of_mem_left _ _
  · intro a x
    change g a (D (V.orthogonalProjectionOnto x)) = D (V.orthogonalProjectionOnto (f a x))
    rw [hDint]
    congr 1
    apply Subtype.ext
    exact (DFunLike.congr_fun (hqcomm a).eq x).symm
end

private lemma factor_transport
    {K L : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (M : StarSubalgebra ℂ (K →L[ℂ] K)) (N : StarSubalgebra ℂ (L →L[ℂ] L))
    (ρ : M ≃⋆ₐ[ℂ] N) (hM : DiffuseFiniteFactor M)
    (hN : Set.centralizer (Set.centralizer (N : Set (L →L[ℂ] L))) = N) :
    DiffuseFiniteFactor N := by
  obtain ⟨_, hfactor, hdiffuse, hfinite⟩ := hM
  let e := ρ.symm
  have coe_proj {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [CompleteSpace F] (S : StarSubalgebra ℂ (F →L[ℂ] F)) (x : S) :
      IsStarProjection (x : F →L[ℂ] F) ↔ IsStarProjection x := by
    rw [isStarProjection_iff', isStarProjection_iff']
    constructor
    · rintro ⟨hm, hs⟩
      exact ⟨Subtype.ext hm, Subtype.ext hs⟩
    · rintro ⟨hm, hs⟩
      exact ⟨congrArg Subtype.val hm, congrArg Subtype.val hs⟩
  refine ⟨hN, ?_, ?_, ?_⟩
  · intro x hx hxc
    let a : N := ⟨x, hx⟩
    have ha : (e a : K →L[ℂ] K) ∈ Set.centralizer (M : Set (K →L[ℂ] K)) := by
      intro y hy
      let b : M := ⟨y, hy⟩
      have hab : ρ b * a = a * ρ b := Subtype.ext (hxc (ρ b) (ρ b).property)
      have hab' := congrArg e hab
      simp only [map_mul, e, StarAlgEquiv.symm_apply_apply] at hab'
      exact congrArg Subtype.val hab'
    obtain ⟨c, hc⟩ := hfactor _ (e a).property ha
    have hc' : e a = c • (1 : M) := Subtype.ext hc
    have hz := congrArg ρ hc'
    simp only [e, StarAlgEquiv.apply_symm_apply, map_smul, map_one] at hz
    exact ⟨c, congrArg Subtype.val hz⟩
  · rintro ⟨p, hpN, hp, hpn, hmin⟩
    let a : N := ⟨p, hpN⟩
    have hp' : IsStarProjection (e a) := ((coe_proj N a).mp hp).map e
    have hpa : (e a : K →L[ℂ] K) ≠ 0 := by
      intro hz
      have hz' : e a = 0 := Subtype.ext hz
      have h := e.injective (hz'.trans (map_zero e).symm)
      exact hpn (congrArg Subtype.val h)
    refine hdiffuse ⟨e a, (e a).property, (coe_proj M (e a)).mpr hp', hpa, ?_⟩
    intro q hqM hq hqp
    let b : M := ⟨q, hqM⟩
    have hprod : b * e a = b := Subtype.ext hqp
    have hprod' := congrArg ρ hprod
    simp only [map_mul, e, StarAlgEquiv.apply_symm_apply] at hprod'
    have hq' : IsStarProjection (ρ b : L →L[ℂ] L) :=
      (coe_proj N (ρ b)).mpr (((coe_proj M b).mp hq).map ρ)
    rcases hmin _ (ρ b).property hq' (congrArg Subtype.val hprod') with hz | heq
    · left
      have hz' : ρ b = ρ 0 := Subtype.ext (by simpa using hz)
      exact congrArg Subtype.val (ρ.injective hz')
    · right
      have heq' : ρ b = ρ (e a) := Subtype.ext (by simpa [e, a] using heq)
      exact congrArg Subtype.val (ρ.injective heq')
  · intro v hv hvv
    let x : N := ⟨v, hv⟩
    have hx : star x * x = 1 := Subtype.ext hvv
    have hx' : star (e x) * e x = 1 := by
      simpa only [map_mul, map_star, map_one] using congrArg e hx
    have hy : e x * star (e x) = 1 :=
      Subtype.ext (hfinite _ (e x).property (congrArg Subtype.val hx'))
    have hz : x * star x = 1 := by
      simpa only [e, map_mul, map_star, map_one, StarAlgEquiv.apply_symm_apply] using congrArg ρ hy
    exact congrArg Subtype.val hz

-- Existence of a separable cyclic tracial representation of a diffuse finite factor.
def H1 : Prop :=
  ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K] [Nontrivial K] (M : StarSubalgebra ℂ (K →L[ℂ] K)),
    DiffuseFiniteFactor M →
    ∃ (L : Type) (_ : NormedAddCommGroup L) (_ : InnerProductSpace ℂ L)
      (_ : CompleteSpace L) (_ : TopologicalSpace.SeparableSpace L)
      (N : StarSubalgebra ℂ (L →L[ℂ] L)) (Ω : L) (_ρ : M ≃⋆ₐ[ℂ] N),
      ‖Ω‖ = 1 ∧
      (∀ x ∈ N, ∀ y ∈ N, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) ∧
      Dense {ξ : L | ∃ x ∈ N, ξ = x Ω} ∧
      Set.centralizer (Set.centralizer (N : Set (L →L[ℂ] L))) = N

-- Realize each vector functional in the cyclic tracial representation.
def H2 : Prop :=
  ∀ (K L : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K] [Nontrivial K]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    [TopologicalSpace.SeparableSpace L]
    (M : StarSubalgebra ℂ (K →L[ℂ] K)) (N : StarSubalgebra ℂ (L →L[ℂ] L))
    (Ω : L) (ρ : M ≃⋆ₐ[ℂ] N),
    DiffuseFiniteFactor M → TracialModel N Ω →
    ∀ v : K, ∃ u : L, ∀ a : M,
      ⟪(a : K →L[ℂ] K) v, v⟫_ℂ = ⟪(ρ a : L →L[ℂ] L) u, u⟫_ℂ

section
variable {ι K L A : Type} [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
variable [Semiring A] [StarRing A] [Algebra ℂ A]

private lemma block_intertwine
    (f : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (g : A →⋆ₐ[ℂ] (L →L[ℂ] L))
    (J : K →L[ℂ] L) (hJ : ∀ a k, g a (J k) = J (f a k))
    (Y : CStarMatrix ι ι A) :
    (blockRep g Y).comp (liftCLM J) = (liftCLM J).comp (blockRep f Y) := by
  ext w i
  change blockOp (blockMat g Y) (liftCLM J w) i =
    J (blockOp (blockMat f Y) w i)
  rw [block_apply, block_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact hJ _ _

end

private def diagonalRep {ι L : Type} [Fintype ι]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L] :
    (L →L[ℂ] L) →⋆ₐ[ℂ] (Vectors ι L →L[ℂ] Vectors ι L) where
  toFun := liftCLM
  map_one' := by ext w i; rfl
  map_mul' _ _ := by ext w i; rfl
  map_zero' := by ext w i; rfl
  map_add' _ _ := by ext w i; rfl
  commutes' _ := by ext w i; rfl
  map_star' A := by
    change liftCLM (ι := ι) (star A) = (liftCLM (ι := ι) A).adjoint
    apply (eq_adjoint_iff _ _).mpr
    intro w z
    simp only [PiLp.inner_apply, lift_apply, star_eq_adjoint, adjoint_inner_left]

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro h₁ h₂ K _ _ _ _ _ M hM n X Q hX hQ w z
  classical
  obtain ⟨L, iL, iI, iC, iS, N, Ω, ρ, hΩ, htrace, hcyc, hN'⟩ := h₁ K M hM
  have hN : TracialModel N Ω := ⟨hΩ, htrace, hcyc, factor_transport M N ρ hM hN'⟩
  letI : IsClosed (M : Set (K →L[ℂ] K)) := hM.1 ▸ Set.isClosed_centralizer _
  letI : PartialOrder M := CStarAlgebra.spectralOrder M
  letI : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M
  let f := M.subtype
  let r := N.subtype.comp ρ.toStarAlgHom
  have hf : Function.Injective f := Subtype.val_injective
  have hr : Function.Injective r := Subtype.val_injective.comp ρ.injective
  let v : Rows n → K := fun i => match i.1, i.2.2 with
    | false, some j => w j
    | true, some j => z j
    | _, none => 0
  have hcycle := vector_state_transfer f r (h₂ K L M N Ω ρ hM hN)
  obtain ⟨J, hJn, hJ, hfix⟩ := finite_transfer f r hcycle v
  let g : M →⋆ₐ[ℂ] (Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L) := diagonalRep.comp r
  have hJg : ∀ a k, g a (J k) = J (f a k) := by
    intro a k
    ext i
    exact (hJ a k i).symm
  let Y : CStarMatrix (Fin n) (Fin n) M := CStarMatrix.ofMatrix fun i j => ⟨X i j, hX i j⟩
  have hY : ∀ i j, (Y i j : K →L[ℂ] K) = X i j := fun _ _ => rfl
  have hQY : blockRep f Y = Q := by
    ext u i
    change blockOp (blockMat f Y) u i = Q u i
    rw [block_apply]
    exact (hQ u i).symm
  let Q' := blockRep g Y
  have hQnorm : ‖Q'‖ ≤ ‖Q‖ := by
    change ‖blockRep g Y‖ ≤ ‖Q‖
    rw [← hQY, NonUnitalStarAlgHom.norm_map (blockRep (ι := Fin n) f) (blockRep_injective f hf)]
    exact (NonUnitalStarAlgHom.norm_map (blockRep (ι := Fin n) g) (blockRep_injective g (by
      intro a b hab
      apply hr
      ext k
      let e : Rows n := (false, false, none)
      exact congrArg (fun T : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L =>
        T (WithLp.toLp 2 (fun _ => k)) e) hab)) Y).le
  have hQint := block_intertwine f g J hJg Y
  have hQaint := block_intertwine f g J hJg (star Y)
  rw [hQY] at hQint
  simp only [map_star, star_eq_adjoint, hQY] at hQaint
  refine ⟨L, iL, iI, iC, iS, N, Ω, ρ, J, Q', fun i j => Y i j, hN, ?_, hY,
    ?_, hQnorm, hJn, hJg, ?_, ?_, hQint, hQaint⟩
  · exact NonUnitalStarAlgHom.norm_map r hr
  · exact block_apply _
  · intro i
    exact hfix (false, false, some i)
  · intro i
    exact hfix (true, false, some i)

end

end OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
