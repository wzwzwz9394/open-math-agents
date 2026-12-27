import OMAReductions.R_oeis_a281370_R1_H2_R1
open Filter

theorem oma_leaf_oeis_a281370_R1_H2_R1_H1 : ∀ (f : ℕ → ℕ) (z k : ℕ), 0 < k → f^[k] z = z →
    ∃ b : ℕ → ℕ, b 0 = z ∧ (∀ i, f (b (i+1)) = b i) ∧
      ∃ᶠ n : ℕ in atTop, b n = z := by
  intro f z k hk hz
  have hp : Function.IsPeriodicPt f k z := hz
  refine ⟨fun i => f^[(k-1)*i] z, by simp, fun i => ?_, ?_⟩
  · show f (f^[(k-1)*(i+1)] z) = f^[(k-1)*i] z
    rw [← Function.iterate_succ_apply' f, show ((k-1)*(i+1)).succ = (k-1)*i + k by
      rw [Nat.succ_eq_add_one, Nat.mul_succ]; omega, Function.iterate_add_apply, hz]
  · rw [frequently_atTop]
    intro a
    refine ⟨k * a, Nat.le_mul_of_pos_left a hk, ?_⟩
    show f^[(k-1)*(k*a)] z = z
    rw [show (k-1)*(k*a) = k * ((k-1)*a) by ring]
    exact (hp.mul_const _)

theorem OMA.solution : OMA.R_oeis_a281370_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a281370_R1_H2_R1.H1
  exact oma_leaf_oeis_a281370_R1_H2_R1_H1
