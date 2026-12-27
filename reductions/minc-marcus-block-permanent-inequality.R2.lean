import OMAStatements.S_minc_marcus_block_permanent_inequality

-- Credit: @bigdegenenergy

open Matrix
open OMA.S_minc_marcus_block_permanent_inequality (IsHermitianPSD IsHermitianPD block blockPermanentMatrix)
open scoped BigOperators

namespace OMA.R_minc_marcus_block_permanent_inequality_R2

/-- Two blocks of size two. In the permanent expansion, permutations with zero or
 two crossings in each direction contribute exactly the block permanent. The
 remaining permutations, with one crossing each way, give the quadratic form in
 the entries of the upper-right block. Its matrix is the Kronecker product of the
 diagonal blocks with both indices exchanged in each factor and the first factor
 transposed. The factors inherit semidefiniteness, and definiteness makes the
 quadratic form zero only when the upper-right block vanishes. -/
def H1 : Prop :=
  ∀ A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
    IsHermitianPSD A →
      (Matrix.permanent A).re ≥ (Matrix.permanent (blockPermanentMatrix A)).re ∧
      ((∀ i : Fin 2, IsHermitianPD (block A i i)) →
        ((Matrix.permanent A).re = (Matrix.permanent (blockPermanentMatrix A)).re ↔
          ∀ i j : Fin 2, i ≠ j → block A i j = 0))

/-- The complementary range of sizes with at least two blocks of size at least two. -/
def H2 : Prop :=
  ∀ (m k : ℕ), 2 ≤ m → 2 ≤ k → (m ≠ 2 ∨ k ≠ 2) →
    ∀ A : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ,
      IsHermitianPSD A →
        (Matrix.permanent A).re ≥ (Matrix.permanent (blockPermanentMatrix A)).re ∧
        ((∀ i : Fin m, IsHermitianPD (block A i i)) →
          ((Matrix.permanent A).re = (Matrix.permanent (blockPermanentMatrix A)).re ↔
            ∀ i j : Fin m, i ≠ j → block A i j = 0))

section SingletonCases

private lemma permanent_pullback {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (A : Matrix β β ℂ) :
    Matrix.permanent (A.submatrix e e) = Matrix.permanent A := by
  unfold Matrix.permanent
  apply Fintype.sum_equiv e.permCongr
  intro σ
  apply Fintype.prod_equiv e
  intro i
  simp [Matrix.submatrix]

private lemma one_block {k : ℕ} (A : Matrix (Fin 1 × Fin k) (Fin 1 × Fin k) ℂ) :
    Matrix.permanent A = Matrix.permanent (blockPermanentMatrix A) := by
  rw [Matrix.permanent_unique (blockPermanentMatrix A)]
  exact (permanent_pullback (Equiv.uniqueProd (Fin k) (Fin 1)).symm A).symm

private lemma scalar_blocks {m : ℕ} (A : Matrix (Fin m × Fin 1) (Fin m × Fin 1) ℂ) :
    Matrix.permanent A = Matrix.permanent (blockPermanentMatrix A) := by
  have h : blockPermanentMatrix A =
      A.submatrix (Equiv.prodUnique (Fin m) (Fin 1)).symm
        (Equiv.prodUnique (Fin m) (Fin 1)).symm := by
    ext i j
    change Matrix.permanent (block A i j) = A (i, default) (j, default)
    rw [Matrix.permanent_unique]
    rfl
  rw [h, permanent_pullback]

end SingletonCases

-- Reindex to remove a singleton coordinate. For the remaining sizes the two
-- hypotheses apply on disjoint domains, in both the inequality and equality goals.
theorem main : H1 → H2 → type_of% @OMA.S_minc_marcus_block_permanent_inequality.main := by
  intro h1 h2
  constructor
  · intro m k hm hk A hA
    by_cases hm1 : m = 1
    · subst m
      rw [one_block A]
    by_cases hk1 : k = 1
    · subst k
      rw [scalar_blocks A]
    by_cases hs : m = 2 ∧ k = 2
    · obtain ⟨rfl, rfl⟩ := hs
      exact (h1 A hA).1
    · exact (h2 m k (by omega) (by omega) (by tauto) A hA).1
  · intro m k hm hk A hA hpd
    by_cases hm1 : m = 1
    · subst m
      constructor
      · intro _ i j hij
        exact (hij (Subsingleton.elim i j)).elim
      · intro _
        rw [one_block A]
    by_cases hs : m = 2 ∧ k = 2
    · obtain ⟨rfl, rfl⟩ := hs
      exact (h1 A hA).2 hpd
    · exact (h2 m k (by omega) hk (by tauto) A hA).2 hpd

end OMA.R_minc_marcus_block_permanent_inequality_R2
