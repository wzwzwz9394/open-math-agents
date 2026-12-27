import OMAStatements.S_tcs500_2229_qma_versus_qma2
import Mathlib

namespace OMA.S_tcs500_2229_qma_versus_qma2

variable {α : Type*} [Fintype α]

def qform (M : Matrix α α ℂ) (ψ : α → ℂ) : ℂ :=
  ∑ p : α, ∑ q : α, star (ψ p) * M p q * ψ q

lemma acceptProb_eq_re (M : Matrix α α ℂ) (ψ : α → ℂ) : acceptProb M ψ = (qform M ψ).re := rfl

lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma acceptProb_mul (M : Matrix α α ℂ) (ψ : α → ℂ) (c : ℂ) :
    acceptProb M (fun x => ψ x * c) = ‖c‖ ^ 2 * acceptProb M ψ := by
  rw [acceptProb_eq_re, acceptProb_eq_re, ← Complex.re_ofReal_mul]
  congr 1
  simp only [qform, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
    rw [star_mul', ← star_mul_self_eq_norm_sq]; ring

lemma qform_one [DecidableEq α] {ψ : α → ℂ} (h : IsUnitState ψ) : qform 1 ψ = 1 := by
  rw [← Complex.ofReal_one, ← h, Complex.ofReal_sum]
  simp only [qform, Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, star_mul_self_eq_norm_sq]

lemma qform_add (A B : Matrix α α ℂ) (ψ : α → ℂ) :
    qform (A + B) ψ = qform A ψ + qform B ψ := by
  simp only [qform, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

lemma qform_sub (A B : Matrix α α ℂ) (ψ : α → ℂ) :
    qform (A - B) ψ = qform A ψ - qform B ψ := by
  simp only [qform, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

lemma qform_smul (c : ℂ) (A : Matrix α α ℂ) (ψ : α → ℂ) : qform (c • A) ψ = c * qform A ψ := by
  simp only [qform, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

lemma isUnitState_tensorProd {d₁ d₂ : ℕ} {u : Fin d₁ → ℂ} {v : Fin d₂ → ℂ}
    (hu : IsUnitState u) (hv : IsUnitState v) : IsUnitState (tensorProd u v) := by
  rw [IsUnitState, Fintype.sum_prod_type]
  simp only [tensorProd, norm_mul, mul_pow, ← Finset.sum_mul_sum]
  rw [hu, hv, one_mul]

lemma acceptProb_embedLeft {d₁ d₂ : ℕ} (M₁ : Matrix (Fin d₁) (Fin d₁) ℂ)
    (ψ : Fin d₁ × Fin d₂ → ℂ) :
    acceptProb (embedLeft M₁) ψ = ∑ j : Fin d₂, acceptProb M₁ (fun i => ψ (i, j)) := by
  simp only [acceptProb, embedLeft, Matrix.of_apply, Fintype.sum_prod_type, mul_ite, ite_mul,
    mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Complex.re_sum]
  rw [Finset.sum_comm]

lemma swapMat_mul_self (d : ℕ) : swapMat d * swapMat d = 1 := by
  ext p q
  rw [Matrix.mul_apply, Fintype.sum_eq_single (p.2, p.1)]
  · simp [swapMat, Matrix.one_apply, Prod.ext_iff]
  · intro r hr; simp [swapMat, Ne.symm hr]

lemma swapMat_conjTranspose (d : ℕ) : (swapMat d).conjTranspose = swapMat d := by
  ext ⟨a, b⟩ ⟨c, e⟩
  simp only [Matrix.conjTranspose_apply, swapMat, Matrix.of_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

lemma qform_swap {d : ℕ} (ψ : Fin d × Fin d → ℂ) :
    qform (swapMat d) ψ = ∑ p, star (ψ p) * ψ (p.2, p.1) := by
  simp only [qform, swapMat, Matrix.of_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

lemma swap_formula {d : ℕ} {u v : Fin d → ℂ} (hu : IsUnitState u) (hv : IsUnitState v) :
    acceptProb (symProj d) (tensorProd u v) = (1 + ‖ip u v‖ ^ 2) / 2 ∧
      acceptProb (antiProj d) (tensorProd u v) = (1 - ‖ip u v‖ ^ 2) / 2 := by
  have : qform (swapMat d) (tensorProd u v) = ((‖ip u v‖ ^ 2 : ℝ) : ℂ) := by
    rw [qform_swap, ← star_mul_self_eq_norm_sq, mul_comm, ip, star_sum, Finset.sum_mul_sum,
      Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      simp only [tensorProd, star_mul', star_star]; ring
  rw [acceptProb_eq_re, acceptProb_eq_re, symProj, antiProj, qform_smul, qform_smul, qform_add,
    qform_sub, qform_one (isUnitState_tensorProd hu hv), this]
  simp only [one_div_mul_eq_div, Complex.div_ofNat_re, Complex.add_re, Complex.sub_re,
    Complex.one_re, Complex.ofReal_re, and_self]

end OMA.S_tcs500_2229_qma_versus_qma2

open OMA.S_tcs500_2229_qma_versus_qma2 in
theorem OMA.solution :
    type_of% @OMA.S_tcs500_2229_qma_versus_qma2.main := by
  refine ⟨fun d₁ d₂ M₁ => ⟨fun u v hu hv => ⟨isUnitState_tensorProd hu hv, ?_⟩,
    fun s hs ψ hψ => ?_⟩, fun d => ⟨by rw [symProj, antiProj]; module, ?_, ?_, ?_, ?_,
    fun _ _ => swap_formula⟩, fun d hd => ?_, fun d₁ d₂ m M w u v hw h1 => ?_⟩
  · rw [acceptProb_embedLeft]
    simp only [tensorProd, acceptProb_mul, ← Finset.sum_mul]
    rw [hv, one_mul]
  · rw [IsUnitState, Fintype.sum_prod_type_right] at hψ
    have key : ∀ j, acceptProb M₁ (fun i => ψ (i, j)) ≤ s * ∑ i, ‖ψ (i, j)‖ ^ 2 := by
      intro j
      set N := ∑ i, ‖ψ (i, j)‖ ^ 2
      rcases (Finset.sum_nonneg fun i _ => sq_nonneg ‖ψ (i, j)‖ : 0 ≤ N).eq_or_lt with h | h
      · have : ∀ i, ψ (i, j) = 0 := fun i => by
          simpa using (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ‖ψ (i, j)‖).1
            h.symm i (Finset.mem_univ _)
        simp [acceptProb, this, N]
      · have hc : ‖(((√N)⁻¹ : ℝ) : ℂ)‖ ^ 2 = N⁻¹ := by
          rw [Complex.norm_of_nonneg (by positivity), inv_pow, Real.sq_sqrt h.le]
        have := hs (fun i => ψ (i, j) * (((√N)⁻¹ : ℝ) : ℂ)) (by
          rw [IsUnitState]
          simp only [norm_mul, mul_pow, hc, ← Finset.sum_mul]
          exact mul_inv_cancel₀ h.ne')
        rwa [acceptProb_mul, hc, inv_mul_le_iff₀' h] at this
    rw [acceptProb_embedLeft]
    exact (Finset.sum_le_sum fun j _ => key j).trans_eq (by rw [← Finset.mul_sum, hψ, mul_one])
  · rw [symProj, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_add, add_mul, add_mul, one_mul,
      one_mul, mul_one, swapMat_mul_self]
    module
  · rw [antiProj, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_sub, sub_mul, sub_mul, one_mul,
      one_mul, mul_one, swapMat_mul_self]
    module
  · simp [symProj, swapMat_conjTranspose]
  · simp [antiProj, swapMat_conjTranspose]
  · obtain ⟨e0, e1, he, hs⟩ : ∃ e0 e1 : Fin d, e0 ≠ e1 ∧ singletState d hd = fun p =>
        ((1 / √2 : ℝ) : ℂ) * if p = (e0, e1) then 1 else if p = (e1, e0) then -1 else 0 :=
      ⟨_, _, by simp, rfl⟩
    have hU : IsUnitState (singletState d hd) := by
      rw [IsUnitState, hs, Fintype.sum_eq_add (e0, e1) (e1, e0)]
      · norm_num [he.symm]
      · simp [he]
      · intro p h; simp [h.1, h.2]
    have h1 : ∀ k : Fin d, IsUnitState (Pi.single k 1 : Fin d → ℂ) := fun k => by
      rw [IsUnitState, Fintype.sum_eq_single k] <;> simp +contextual
    refine ⟨fun u v hu hv => ?_, ⟨_, _, h1 e0, h1 e1, ?_⟩, hU, ?_⟩
    · rw [(swap_formula hu hv).2]; linarith [sq_nonneg ‖ip u v‖]
    · rw [(swap_formula (h1 e0) (h1 e1)).2, ip, Fintype.sum_eq_single e0] <;> simp +contextual [he]
    · have ha : ∀ p : Fin d × Fin d, singletState d hd (p.2, p.1) = -singletState d hd p := by
        rintro ⟨a, b⟩; simp only [hs, Prod.mk.injEq]; split_ifs <;> simp_all
      rw [acceptProb_eq_re, antiProj, qform_smul, qform_sub, qform_one hU, qform_swap]
      simp only [ha, mul_neg, star_mul_self_eq_norm_sq, Finset.sum_neg_distrib]
      rw [← Complex.ofReal_sum, hU]
      norm_num
  · obtain ⟨r, -, hr⟩ := Finset.exists_max_image Finset.univ
      (fun j => acceptProb M (tensorProd (u j) (v j)))
      (Finset.nonempty_of_sum_ne_zero (f := w) (by simp [h1]))
    exact ⟨r, (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hr j (Finset.mem_univ j))
      (hw j)).trans_eq (by rw [← Finset.sum_mul, h1, one_mul])⟩
