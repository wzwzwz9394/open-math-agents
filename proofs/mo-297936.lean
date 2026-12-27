import OMAStatements.S_mo_297936

-- The obstruction is read off from annihilators: ann (O/ϖ^m) must be the intersection of the ann (O/ϖ^(e * a i)).
open Ideal Nat in
theorem OMA.solution : type_of% @OMA.S_mo_297936.main := by
  classical
  intro W O _ _ _ _ p x u e l h c d
  refine have g := ?_; have q := ?_; have k := ?_; ⟨g, q, k, fun q r s _ _ a => ⟨fun f => by have := le_of_dvd r.pos (k _ a q ⟨f⟩); nlinarith⟩⟩
  use fun a => ⟨(Algebra.TensorProduct.quotIdealMapEquivTensorQuot O (.span {p ^ a})).symm.toLinearEquiv.trans (Submodule.quotEquivOfEq _ _ (by
      simp [map_span, h, mul_pow, pow_mul, span_singleton_mul_left_unit, l.pow]))⟩
  use fun _ _ a => ⟨(TensorProduct.piRight W O O _).trans (.piCongrRight fun i => (g (a i)).some)⟩
  rintro _ _ a m ⟨f⟩
  have t k := congr(x ^ k ∈ $((f.trans (q _ a).some).annihilator_eq))
  simp [Module.annihilator_pi, annihilator_quotient, mem_span_singleton, pow_dvd_pow_iff c d] at t
  use m / e, ((t _).2 fun i => ?_).antisymm (m.mul_div_le e)
  grw [← (t m).1 le_rfl i, Nat.mul_div_cancel_left' ⟨_, rfl⟩]
