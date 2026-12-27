import OMAStatements.S_mo_223829

namespace OMA.P_mo_223829

open OMA.S_mo_223829
open scoped TensorProduct Matrix

universe u

variable {K : Type u} [Field K]

lemma slEval_equivariant (n : ℕ) (g : (Matrix (Fin n) (Fin n) K)ˣ)
    (x : (Fin n → K) ⊗[K] slSubmodule K n) :
    slEval K n (TensorProduct.map (glActVec K g) (glConjSl K g) x) =
    glActVec K g (slEval K n x) := by
  induction x using TensorProduct.induction_on
  · simp
  · simp [slEval, glConjSl, glActVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  · simp [*]

lemma slEval_comp_slEmbed [CharZero K] (n : ℕ) (hn : n ≠ 0) (v : Fin n → K) :
    slEval K n (slEmbed K n hn v) = ((((n : K) ^ 2 - 1) / (n : K)) • v) := by
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn
  ext a
  simp [slEmbed, slEval, slCompMat, Finset.sum_sub_distrib, Matrix.one_apply]
  field_simp

lemma twoTorsion {V : Type*} [AddCommGroup V] [Module K V] (h2 : (2 : K) ≠ 0) {y : V}
    (h : y = -y) : y = 0 := by
  rw [← inv_smul_smul₀ h2 y, two_smul, eq_neg_iff_add_eq_zero.1 h, smul_zero]

end OMA.P_mo_223829

open OMA.S_mo_223829 OMA.P_mo_223829 in
open scoped TensorProduct Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_223829.main :=
  ⟨fun r m B β hr hrm hB hβ hineq => by
    obtain ⟨a, ha, rfl⟩ : ∃ a, 0 < a ∧ a ^ 2 = r := ⟨_, Real.sqrt_pos.2 hr, Real.sq_sqrt hr.le⟩
    obtain ⟨b, hb, rfl⟩ : ∃ b, 0 < b ∧ b ^ 2 = m :=
      ⟨_, Real.sqrt_pos.2 (hr.trans hrm), Real.sq_sqrt (hr.trans hrm).le⟩
    have hd : 0 < b - a := by nlinarith
    obtain ⟨t, ht, e⟩ : ∃ t, 0 < t ∧ 1 - β = t * (b - a) :=
      ⟨(1 - β) / (b - a), div_pos (sub_pos.2 hβ) hd, (div_mul_cancel₀ _ hd.ne').symm⟩
    have := hineq (1 + a * t) (lt_add_of_pos_right _ (mul_pos ha ht))
    rw [add_sub_cancel_left, show 1 + a * t - β = b * t by linear_combination e, sq, sq,
      mul_div_mul_left _ _ ha.ne', mul_div_mul_left _ _ hb.ne', div_sub_div_same,
      div_add' _ _ _ ht.ne', le_div_iff₀ ht, zero_mul] at this
    rw [Real.sqrt_sq ha.le, Real.sqrt_sq hb.le, div_le_iff₀ hB, e]
    nlinarith [mul_nonneg hd.le this],
   fun r m B β hm hmr hB hβ σ hσ => by
    have : m / (σ - β) ≤ r / (σ - 1) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    linarith,
   fun N α => by
    rw [← Finset.sum_mul_sum, ← star_sum, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
    exact ⟨rfl, by positivity⟩,
   ⟨by norm_num; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)],
    pow_pos (sub_pos.2 (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))) 2⟩,
   two_mul_le_add_sq,
   fun K _ _ n hn => ⟨slEval_equivariant n, fun g v => by
      have hgei (i : Fin n) : glActVec K g (Pi.single i 1) = ∑ j, g.1 j i • Pi.single j 1 := by
        ext a; simp [glActVec, Pi.single_apply]
      have hB (j : Fin n) : ∑ i, g.1 j i • glConjSl K g (slCompMat K n hn i v) =
          slCompMat K n hn j (glActVec K g v) := by
        refine Subtype.ext ((Units.mul_left_inj g).1 ?_)
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, glConjSl, LinearMap.coe_mk,
          AddHom.coe_mk, Finset.sum_mul, Matrix.smul_mul, Matrix.mul_assoc, Units.inv_mul,
          Matrix.mul_one]
        ext a b
        simp [slCompMat, glActVec, Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply,
          Matrix.mulVec, dotProduct, mul_sub, sub_mul, Finset.sum_sub_distrib, mul_ite, ite_mul]
        simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
      simp only [slEmbed, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
        TensorProduct.mk_apply, map_sum, TensorProduct.map_tmul, hgei, TensorProduct.sum_tmul,
        TensorProduct.smul_tmul, ← hB]
      exact Finset.sum_comm,
    slEval_comp_slEmbed n hn, fun h => by
      have hc : ((n : K) ^ 2 - 1) / n ≠ 0 := div_ne_zero
        (sub_ne_zero.2 (by exact_mod_cast (Nat.one_lt_pow two_ne_zero h).ne')) (by exact_mod_cast hn)
      exact ⟨(((n : K) ^ 2 - 1) / n)⁻¹ • slEval K n,
        fun g x => by simp only [LinearMap.smul_apply, slEval_equivariant, map_smul],
        fun v => by rw [LinearMap.smul_apply, slEval_comp_slEmbed, inv_smul_smul₀ hc]⟩⟩,
   fun K _ => by
    have h (A : slSubmodule K 1) : A = 0 := Subtype.ext <| Matrix.ext fun i j => by
      fin_cases i; fin_cases j; simpa [slSubmodule, Matrix.trace_fin_one] using A.2
    have := subsingleton_of_forall_eq 0 h
    exact ⟨h, fun f => Subsingleton.elim f 0⟩,
   fun K _ => ⟨fun g hO hdet x => by
      have e : g.adjugateᵀ = g := by
        rw [← left_inv_eq_right_inv hO (show g * g.adjugate = 1 by
          rw [Matrix.mul_adjugate, hdet, one_smul]), Matrix.transpose_transpose]
      induction x using TensorProduct.induction_on
      · simp
      · simp [crossProdTensor]
        conv_rhs => rw [← e]
        ext i
        fin_cases i <;> simp [crossProd, Matrix.adjugate_fin_three, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three] <;> ring
      · simp [*, Matrix.mulVec_add],
    fun _ h => by
      simpa [crossProdTensor, crossProd] using
        congrFun (LinearMap.congr_fun h (Pi.single 0 1 ⊗ₜ Pi.single 1 1)) 2⟩,
   fun K _ h2 k => by
    intro M
    have hv (v : Fin (2 * k) → K) : M.mulVecLin v = -v := by simp [M]
    have ht (x : (Fin (2 * k) → K) ⊗[K] (Fin (2 * k) → K)) :
        TensorProduct.map M.mulVecLin M.mulVecLin x = x := by
      induction x using TensorProduct.induction_on <;>
        simp_all [TensorProduct.neg_tmul, TensorProduct.tmul_neg]
    exact ⟨by simp [M], by simp [M, Matrix.det_neg, pow_mul],
      fun T hT => LinearMap.ext fun x => twoTorsion h2 (by have := hT x; rwa [ht, hv] at this),
      fun S hS => LinearMap.ext fun v =>
        twoTorsion h2 (by have := hS v; rwa [ht, hv, map_neg] at this)⟩⟩
