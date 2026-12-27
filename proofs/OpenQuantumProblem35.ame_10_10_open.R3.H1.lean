import OMAReductions.R_OpenQuantumProblem35_ame_10_10_open_R3

-- Step OpenQuantumProblem35.ame_10_10_open.R3.H1
-- Credit: @ordinarybob

/-!
# Normalization Sufficiency for Unnormalized Perfect Tensors (`AME(10, 10) R3.H1`)

Proves `OMA.R_OpenQuantumProblem35_ame_10_10_open_R3.H1`: for any `1 ≤ N` and `1 ≤ D`,
given an unnormalized tensor `T : Config N D → ℂ` whose every `⌊N / 2⌋`-party bipartition
unfolding has orthonormal rows, scaling `T` by `uniformCoeff (Fintype.card (Config (N / 2) D))`
produces a normalized `AME(N, D)` state vector.
-/

namespace OMA.P_OpenQuantumProblem35_ame_10_10_open_R3_H1

open OpenQuantumProblem35
open scoped BigOperators

private def combineFirstEquiv {n d : ℕ} (m : ℕ) (hm : m ≤ n) :
    Config m d × Config (n - m) d ≃ Config n d where
  toFun p := combineFirst (n := n) (d := d) m hm p.1 p.2
  invFun f := (fun i => f (leftIndex hm i), fun j => f (rightIndex hm j))
  left_inv p :=
    Prod.ext (funext fun i => combineFirst_leftIndex hm p.1 p.2 i)
      (funext fun j => combineFirst_rightIndex hm p.1 p.2 j)
  right_inv f := by
    funext i
    dsimp [combineFirst, leftIndex, rightIndex]
    split_ifs with h
    · rfl
    · congr 1
      apply Fin.ext
      dsimp
      omega

theorem main : OMA.R_OpenQuantumProblem35_ame_10_10_open_R3.H1 := by
  intro N D _ hD ⟨T, hT⟩
  set M : ℕ := Fintype.card (Config (N / 2) D) with hM_def
  let c : ℂ := uniformCoeff M
  let ψ : StateVector N D := mkStateVector fun cfg => c * T cfg
  have hM_pos : 0 < M := by
    rw [hM_def, card_config]
    exact pow_pos (by omega) _
  have hnorm : IsNormalized ψ := by
    rw [isNormalized_iff_norm_sq_eq_one]
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : (∑ cfg : Config N D, ‖ψ cfg‖ ^ 2) =
        ∑ p : Config (N / 2) D × Config (N - N / 2) D,
          ‖ψ (combineFirst (n := N) (d := D) (N / 2) (Nat.div_le_self N 2) p.1 p.2)‖ ^ 2 :=
      (Equiv.sum_comp (combineFirstEquiv (n := N) (d := D) (N / 2) (Nat.div_le_self N 2))
        (fun cfg => ‖ψ cfg‖ ^ 2)).symm
    rw [hsum, Fintype.sum_prod_type]
    have hinner : ∀ x : Config (N / 2) D,
        (∑ z : Config (N - N / 2) D,
          ‖ψ (combineFirst (n := N) (d := D) (N / 2) (Nat.div_le_self N 2) x z)‖ ^ 2) =
          (M : ℝ)⁻¹ := by
      intro x
      apply Complex.ofReal_injective
      push_cast
      have hdiag := hT (Equiv.refl (Fin N)) x x
      simp only [if_true, permuteConfig_refl] at hdiag
      have hterm : ∀ z : Config (N - N / 2) D,
          ((‖ψ (combineFirst (n := N) (d := D) (N / 2) (Nat.div_le_self N 2) x z)‖ : ℂ) ^ 2) =
            (c * star c) *
              (T (combineFirst (n := N) (d := D) (N / 2) (Nat.div_le_self N 2) x z) *
                star (T (combineFirst (n := N) (d := D) (N / 2) (Nat.div_le_self N 2) x z))) := by
        intro z
        have h1 : ψ (combineFirst (n := N) (d := D) (N / 2) (Nat.div_le_self N 2) x z) *
            star (ψ (combineFirst (n := N) (d := D) (N / 2) (Nat.div_le_self N 2) x z)) =
            ((‖ψ (combineFirst (n := N) (d := D) (N / 2) (Nat.div_le_self N 2) x z)‖ : ℂ) ^ 2) := by
          simpa [RCLike.star_def, Complex.ofReal_pow] using
            (RCLike.mul_conj
              (ψ (combineFirst (n := N) (d := D) (N / 2) (Nat.div_le_self N 2) x z)))
        rw [← h1]
        simp only [ψ, star_mul]
        ring
      simp_rw [hterm, ← Finset.mul_sum, hdiag, mul_one]
      exact uniformCoeff_mul_star M
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hM_def]
    have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM_pos.ne'
    exact mul_inv_cancel₀ hMr
  refine ⟨ψ, hnorm, fun π => ?_⟩
  ext x y
  rw [reducedDensityFirst, maximallyMixed_apply]
  have hterm : ∀ z : Config (N - N / 2) D,
      permuteState π ψ (combineFirst (n := N) (d := D) (N / 2) (Nat.div_le_self N 2) x z) *
        star (permuteState π ψ (combineFirst (n := N) (d := D) (N / 2) (Nat.div_le_self N 2) y z)) =
        (c * star c) *
          (T (permuteConfig π (combineFirst (n := N) (d := D) (N / 2) (Nat.div_le_self N 2) x z)) *
            star (T (permuteConfig π (combineFirst (n := N) (d := D) (N / 2) (Nat.div_le_self N 2) y z)))) := by
    intro z
    simp only [permuteState_apply, ψ, star_mul]
    ring
  simp_rw [hterm, ← Finset.mul_sum, hT π x y]
  rw [uniformCoeff_mul_star M, hM_def]
  split_ifs <;> simp

end OMA.P_OpenQuantumProblem35_ame_10_10_open_R3_H1

theorem OMA.solution : OMA.R_OpenQuantumProblem35_ame_10_10_open_R3.H1 :=
  OMA.P_OpenQuantumProblem35_ame_10_10_open_R3_H1.main
