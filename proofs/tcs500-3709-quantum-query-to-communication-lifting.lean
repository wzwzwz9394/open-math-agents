import OMAStatements.S_tcs500_3709_quantum_query_to_communication_lifting

namespace OMA.S_tcs500_3709_quantum_query_to_communication_lifting

private lemma chi_xorVec {n : ℕ} (S : Finset (Fin n)) (x y : Fin n → Bool) :
    chi S (xorVec x y) = chi S x * chi S y := by
  unfold chi xorVec
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by cases x i <;> cases y i <;> norm_num

private lemma chi_sq {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    chi S x * chi S x = 1 := by
  rw [← chi_xorVec]
  simp [chi, xorVec]

private lemma sum_xor {n : ℕ} (g : (Fin n → Bool) → ℝ) (y : Fin n → Bool) :
    ∑ x, g (xorVec x y) = ∑ x, g x :=
  Equiv.sum_comp (Function.Involutive.toPerm (xorVec · y) fun x => by funext i; simp [xorVec]) g

private lemma sum_chi_mul_chi {n : ℕ} (S T : Finset (Fin n)) :
    ∑ x : Fin n → Bool, chi S x * chi T x = if S = T then (2 : ℝ) ^ n else 0 := by
  split_ifs with hST
  · subst hST
    simp [chi_sq]
  obtain ⟨i, hi⟩ : ∃ i, ¬(i ∈ S ↔ i ∈ T) := by simpa [Finset.ext_iff] using hST
  have e : ∀ U, chi U (fun j => decide (j = i)) = if i ∈ U then -1 else 1 := fun U => by
    simp [chi]
  have h := sum_xor (fun x => chi S x * chi T x) fun j => decide (j = i)
  simp only [chi_xorVec, e] at h
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;>
    simp [hS, hT, Finset.sum_neg_distrib] at h hi ⊢ <;> linarith

private lemma parseval {n : ℕ} (𝒮 : Finset (Finset (Fin n))) (d : Finset (Fin n) → ℝ) :
    ∑ y, (∑ S ∈ 𝒮, d S * chi S y) ^ 2 = 2 ^ n * ∑ S ∈ 𝒮, d S ^ 2 := by
  have h : ∀ S T, ∑ y, d S * chi S y * (d T * chi T y) = d S * d T * if S = T then 2 ^ n else 0 :=
    fun S T => by
      rw [← sum_chi_mul_chi, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.sum_comm]
  simp_rw [h, mul_ite, mul_zero, Finset.sum_ite_eq, if_pos hS]
  ring

private lemma chi_eigenvec {n : ℕ} (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n))
    (y : Fin n → Bool) :
    ∑ x, f (xorVec x y) * chi S x = (2 : ℝ) ^ n * fourierCoeff f S * chi S y := by
  have h := sum_xor (fun z => f z * chi S (xorVec z y)) y
  simp only [show ∀ x, xorVec (xorVec x y) y = x from fun x => by funext i; simp [xorVec],
    chi_xorVec, ← mul_assoc, ← Finset.sum_mul] at h
  rw [h, fourierCoeff, mul_div_cancel₀ _ (by positivity : (2 : ℝ) ^ n ≠ 0)]

private noncomputable def toE {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    EuclideanSpace ℝ (Fin n → Bool) :=
  WithLp.toLp 2 g

private lemma toE_apply {n : ℕ} (g : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    (toE g).ofLp x = g x := rfl

private lemma inner_eq_sum {n : ℕ} (u v : EuclideanSpace ℝ (Fin n → Bool)) :
    inner ℝ u v = ∑ x, u.ofLp x * v.ofLp x := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl ?_
  intro x _
  simp [mul_comm]

private lemma inner_toE {n : ℕ} (u v : (Fin n → Bool) → ℝ) :
    inner ℝ (toE u) (toE v) = ∑ x, u x * v x := inner_eq_sum _ _

private lemma linearIndependent_chi {n : ℕ} (𝒮 : Finset (Finset (Fin n))) :
    LinearIndependent ℝ (fun S : 𝒮 => toE (chi S.1)) := by
  refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun S h => ?_) fun S T h => ?_
  · have := inner_toE (chi S.1) (chi S.1)
    rw [h, inner_zero_left, sum_chi_mul_chi, if_pos rfl] at this
    exact (by positivity : (2 : ℝ) ^ n ≠ 0) this.symm
  · simp [inner_toE, sum_chi_mul_chi, Subtype.coe_ne_coe.2 h]

end OMA.S_tcs500_3709_quantum_query_to_communication_lifting

open OMA.S_tcs500_3709_quantum_query_to_communication_lifting in
theorem OMA.solution :
    type_of% @OMA.S_tcs500_3709_quantum_query_to_communication_lifting.main := by
  intro n r f 𝒮 δ ε a b hδ hε hspec happrox
  let U := Submodule.span ℝ ((fun S => toE (chi S)) '' (𝒮 : Set (Finset (Fin n))))
  let V := Submodule.span ℝ (Set.range fun k => toE (a k))
  have hU_eq : U = Submodule.span ℝ (Set.range (fun S : 𝒮 => toE (chi S.1))) :=
    congrArg (Submodule.span ℝ) (Set.image_eq_range _ _)
  have hdimU : Module.finrank ℝ U = 𝒮.card := by
    rw [hU_eq, finrank_span_eq_card (linearIndependent_chi 𝒮), Fintype.card_coe]
  have hdimV : Module.finrank ℝ V ≤ r :=
    (finrank_range_le_card (R := ℝ) fun k : Fin r => toE (a k)).trans_eq (Fintype.card_fin r)
  have := Submodule.finrank_add_finrank_orthogonal V
  have := Submodule.finrank_sup_add_finrank_inf_eq U V.orthogonal
  have := Submodule.finrank_le (U ⊔ V.orthogonal)
  set K := U ⊓ V.orthogonal
  set t := Module.finrank ℝ K
  have hcard_le : 𝒮.card ≤ t + r := by omega
  let basis := stdOrthonormalBasis ℝ K
  let w : Fin t → _ := K.subtypeₗᵢ ∘ basis
  have hw : Orthonormal ℝ w := basis.orthonormal.comp_linearIsometry _
  have hw_memU : ∀ j : Fin t, w j ∈ U := fun j => (basis j).2.1
  have hw_memV : ∀ j : Fin t, w j ∈ V.orthogonal := fun j => (basis j).2.2
  let z := fun y => toE fun x => f (xorVec x y) - ∑ k, a k x * b k y
  -- Upper bound via Bessel's inequality summed over y
  have hupper : ∑ j : Fin t, ∑ y, inner ℝ (w j) (z y) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 * ε ^ 2 := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ y : Fin n → Bool, ∑ x : Fin n → Bool, ε ^ 2 := by
            refine Finset.sum_le_sum fun y _ => ?_
            have h := hw.sum_inner_products_le (z y) (s := Finset.univ)
            simp only [Real.norm_eq_abs, sq_abs, EuclideanSpace.real_norm_sq_eq] at h
            exact h.trans (Finset.sum_le_sum fun x _ =>
              (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (happrox x y) 2))
      _ = ((2 : ℝ) ^ n) ^ 2 * ε ^ 2 := by
            simp
            ring
  -- Lower bound via orthogonality to V and Fourier expansion in U
  have hlower : (t : ℝ) * (((2 : ℝ) ^ n) ^ 2 * δ ^ 2) ≤ ∑ j : Fin t, ∑ y, inner ℝ (w j) (z y) ^ 2 := by
    have hterm : ∀ j : Fin t, ((2 : ℝ) ^ n) ^ 2 * δ ^ 2 ≤ ∑ y, inner ℝ (w j) (z y) ^ 2 := by
      intro j
      have ha0 : ∀ k, ∑ x, (w j).ofLp x * a k x = 0 := fun k => by
        have hmem : toE (a k) ∈ V := Submodule.subset_span ⟨k, rfl⟩
        simpa [inner_eq_sum, toE_apply] using Submodule.inner_left_of_mem_orthogonal hmem (hw_memV j)
      have hG0 : ∀ y, inner ℝ (w j) (z y) = ∑ x, (w j).ofLp x * f (xorVec x y) := fun y => by
        rw [inner_eq_sum]
        simp only [z, toE_apply, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
        rw [Finset.sum_comm]
        simp [← mul_assoc, ← Finset.sum_mul, ha0]
      obtain ⟨c, hcw⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℝ).1 (hw_memU j)
      have hcoord : ∀ x, (w j).ofLp x = ∑ S ∈ 𝒮, c S * chi S x := fun x => by
        rw [← hcw]
        simp [toE_apply]
      have hcsq := EuclideanSpace.real_norm_sq_eq (w j)
      rw [hw.1 j, one_pow] at hcsq
      simp only [hcoord, parseval] at hcsq
      have hproj : ∀ y, inner ℝ (w j) (z y) = ∑ S ∈ 𝒮, c S * (2 ^ n * fourierCoeff f S) * chi S y :=
        fun y => by
          rw [hG0 y]
          simp_rw [hcoord, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun S _ => by
            rw [mul_assoc, ← chi_eigenvec, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
      simp only [hproj, parseval]
      calc _ = ((2 : ℝ) ^ n) ^ 2 * δ ^ 2 * (2 ^ n * ∑ S ∈ 𝒮, c S ^ 2) := by rw [← hcsq, mul_one]
        _ ≤ _ := by
          rw [mul_left_comm, Finset.mul_sum]
          gcongr with S hS
          nlinarith [mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hδ (hspec S hS) 2).trans_eq (sq_abs _))
            (sq_nonneg (c S * 2 ^ n))]
    calc
      _ = ∑ _j : Fin t, ((2 : ℝ) ^ n) ^ 2 * δ ^ 2 := by simp
      _ ≤ _ := Finset.sum_le_sum fun j _ => hterm j
  have ht_bound : (t : ℝ) * δ ^ 2 ≤ ε ^ 2 :=
    le_of_mul_le_mul_left (by linarith [hlower.trans hupper]) (by positivity : (0 : ℝ) < ((2 : ℝ) ^ n) ^ 2)
  have hcard_leR : (𝒮.card : ℝ) ≤ t + r := by exact_mod_cast hcard_le
  nlinarith [sq_nonneg δ]
