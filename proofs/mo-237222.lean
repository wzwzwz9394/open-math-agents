import OMAStatements.S_mo_237222
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_237222.main := by
  intro n k f V
  refine ⟨?_, ?_⟩
  · have : V = ⋂ i : Fin k, (fun x => MvPolynomial.eval x (f i)) ⁻¹' Set.Ici 0 := by
      ext x; simp [V]
    rw [this]
    exact isClosed_iInter fun i => isClosed_Ici.preimage (MvPolynomial.continuous_eval _)
  · intro hf
    have : V = ⋂ i : Fin k, {x : Fin n → ℝ | 0 ≤ MvPolynomial.eval x (f i)} := by
      ext x; simp [V]
    rw [this]
    refine convex_iInter fun i => ?_
    obtain ⟨c, a, h⟩ := hf i
    intro x hx y hy s t hs ht hst
    simp only [Set.mem_setOf_eq, h, map_add, map_sum, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X] at hx hy ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have e : ∑ j, a j * (s * x j + t * y j) = s * ∑ j, a j * x j + t * ∑ j, a j * y j := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [e]
    have h1 := mul_nonneg hs hx
    have h2 := mul_nonneg ht hy
    have h3 : c = s * c + t * c := by rw [← add_mul, hst, one_mul]
    nlinarith
