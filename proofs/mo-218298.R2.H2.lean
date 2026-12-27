import OMAReductions.R_mo_218298_R2

-- Step mo-218298.R2.H2: hypothesis H2 of reduction mo-218298.R2
-- Credit: @benfavre

namespace OMA.M218

theorem alg_enum : ∃ e : ℕ → AlgebraicClosure ℚ, Function.Surjective e := by
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  have h := Algebra.IsAlgebraic.cardinalMk_le_max ℚ (AlgebraicClosure ℚ)
  have hq : Cardinal.mk ℚ = Cardinal.aleph0 := Cardinal.mk_eq_aleph0 ℚ
  rw [hq, max_self] at h
  have : Countable (AlgebraicClosure ℚ) := Cardinal.mk_le_aleph0_iff.mp (by simpa using h)
  exact exists_surjective_nat _

end OMA.M218

theorem OMA.solution : OMA.R_mo_218298_R2.H2 := by
  unfold OMA.R_mo_218298_R2.H2
  exact OMA.M218.alg_enum
