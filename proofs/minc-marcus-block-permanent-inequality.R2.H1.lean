import OMAReductions.R_minc_marcus_block_permanent_inequality_R2

-- Credit: @bigdegenenergy

open Matrix
open OMA.S_minc_marcus_block_permanent_inequality (IsHermitianPSD IsHermitianPD block blockPermanentMatrix)
open scoped BigOperators ComplexOrder Kronecker

private abbrev I := Fin 2 × Fin 2

private lemma flat_perm {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (A : Matrix β β ℂ) :
    (A.submatrix e e).permanent = A.permanent := by
  unfold Matrix.permanent
  refine Fintype.sum_equiv (e.permCongr) _ _ (fun σ => ?_)
  exact Fintype.prod_equiv e _ _ (by intro i; simp [Equiv.permCongr_apply, Matrix.submatrix_apply])

private lemma perm_succ {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    M.permanent = ∑ p : Fin (n+1), ∑ σ : Equiv.Perm (Fin n),
      ∏ i, M (Equiv.Perm.decomposeFin.symm (p, σ) i) i := by
  rw [Matrix.permanent, Finset.univ_perm_fin_succ, Finset.sum_map,
    ← Finset.univ_product_univ, Finset.sum_product]
  rfl

private lemma perm_two (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M.permanent = M 0 0 * M 1 1 + M 1 0 * M 0 1 := by
  rw [perm_succ]
  simp [Fin.sum_univ_two, Fin.prod_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero,
    Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_apply_def]

private lemma toPSD {n : Type*} [Fintype n] (A : Matrix n n ℂ) (h : IsHermitianPSD A) :
    A.PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨h.1, fun x => ?_⟩
  refine Complex.nonneg_iff.mpr ⟨?_, ?_⟩
  · exact h.2 x
  · have he := h.1 -- the quadratic form of a Hermitian matrix is self-adjoint
    have hs : star (dotProduct (star x) (A *ᵥ x)) = dotProduct (star x) (A *ᵥ x) := by
      conv_lhs => rw [← star_dotProduct, star_mulVec, ← dotProduct_mulVec, he.eq]
    have hi := congrArg Complex.im hs
    change -(dotProduct (star x) (A *ᵥ x)).im = (dotProduct (star x) (A *ᵥ x)).im at hi
    linarith

private lemma toPD {n : Type*} [Fintype n] (A : Matrix n n ℂ) (h : IsHermitianPD A) :
    A.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨h.1, fun x hx => ?_⟩
  have hs : IsHermitianPSD A := ⟨h.1, fun y => by
    by_cases hy : y = 0
    · simp [hy]
    · exact (h.2 y hy).le⟩
  exact Complex.pos_iff.mpr ⟨h.2 x hx,
    (Complex.nonneg_iff.mp ((toPSD A hs).dotProduct_mulVec_nonneg x)).2⟩

private def flipTwo : Equiv.Perm (Fin 2) := Equiv.swap 0 1

private def mixed (A : Matrix I I ℂ) : Matrix I I ℂ :=
  ((block A 0 0).submatrix flipTwo flipTwo)ᵀ ⊗ₖ ((block A 1 1).submatrix flipTwo flipTwo)

private def cross (A : Matrix I I ℂ) : I → ℂ := fun p => A (0, p.1) (1, p.2)

private lemma perm_expand {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    M.permanent = ∑ p : Fin (n+1), M p 0 *
      (M.submatrix (fun i : Fin n => Equiv.swap 0 p i.succ) Fin.succ).permanent := by
  rw [perm_succ]
  simp only [Matrix.permanent, Fin.prod_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero,
    Equiv.Perm.decomposeFin_symm_apply_succ, Finset.mul_sum, Matrix.submatrix_apply]

private abbrev flatten : I ≃ Fin 4 := finProdFinEquiv

set_option maxHeartbeats 2000000 in
private lemma expand_four (A : Matrix I I ℂ) :
    A.permanent = (blockPermanentMatrix A).permanent +
      ∑ p : I, ∑ q : I,
        A (1, p.2) (0, p.1) * mixed A p q * cross A q := by
  rw [← flat_perm flatten.symm A]
  simp only [perm_expand, Matrix.permanent_isEmpty, Fin.sum_univ_succ, Fin.sum_univ_zero,
    mul_one, add_zero, Matrix.submatrix_apply]
  simp only [perm_two, blockPermanentMatrix, mixed, cross, Matrix.kronecker_apply,
    Matrix.transpose_apply, Matrix.submatrix_apply, block, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num [Equiv.swap_apply_def, flipTwo, finProdFinEquiv, Fin.succ, Fin.ext_iff,
    Fin.divNat, Fin.modNat]
  ring

private lemma mixedPSD (A : Matrix I I ℂ) (h : IsHermitianPSD A) : (mixed A).PosSemidef := by
  have hh := toPSD A h
  have hblock (i : Fin 2) : (block A i i).PosSemidef := hh.submatrix (fun r => (i,r))
  exact ((hblock 0).submatrix flipTwo).transpose.kronecker ((hblock 1).submatrix flipTwo)

private lemma mixedPD (A : Matrix I I ℂ) (h : ∀ i, IsHermitianPD (block A i i)) :
    (mixed A).PosDef := by
  exact (((toPD _ (h 0)).submatrix flipTwo.injective).transpose).kronecker
    ((toPD _ (h 1)).submatrix flipTwo.injective)

private lemma difference (A : Matrix I I ℂ) (h : A.IsHermitian) :
    A.permanent = (blockPermanentMatrix A).permanent + dotProduct (star (cross A)) (mixed A *ᵥ cross A) := by
  rw [expand_four]
  congr 1
  simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]
  apply Finset.sum_congr rfl
  intro p _
  have hh : star (cross A p) = A (1, p.2) (0, p.1) := h.apply _ _
  rw [hh]

private lemma cross_iff (A : Matrix I I ℂ) (h : A.IsHermitian) :
    cross A = 0 ↔ ∀ i j : Fin 2, i ≠ j → block A i j = 0 := by
  constructor
  · intro hb i j hij
    have hz (r s : Fin 2) : A (0, r) (1, s) = 0 := congrFun hb (r,s)
    fin_cases i <;> fin_cases j <;> try contradiction
    · ext r s
      exact hz r s
    · ext r s
      change A (1, r) (0, s) = 0
      rw [← h.apply (1,r) (0,s), hz, star_zero]
  · intro hb
    ext p
    exact congrFun (congrFun (hb 0 1 (by decide)) p.1) p.2

theorem OMA.solution : OMA.R_minc_marcus_block_permanent_inequality_R2.H1 := by
  intro A hA
  have hd := congrArg Complex.re (difference A hA.1)
  rw [Complex.add_re] at hd
  refine ⟨?_, fun hPD => ?_⟩
  · have hn := (Complex.nonneg_iff.mp ((mixedPSD A hA).dotProduct_mulVec_nonneg (cross A))).1
    linarith
  · rw [← cross_iff A hA.1]
    constructor
    · intro he
      by_contra hn
      have hp := (Complex.pos_iff.mp ((mixedPD A hPD).dotProduct_mulVec_pos hn)).1
      linarith
    · intro hz
      simpa [hz] using hd
