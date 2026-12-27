import OMAStatements.S_choi_problem_quantum_circuit_complexity

open OMA.S_choi_problem_quantum_circuit_complexity

namespace OMA.P_choi_problem_quantum_circuit_complexity

lemma cx_self {W : ℕ} (a : Fin W) (ψ : (Fin W → Bool) → ℂ) (f : Fin W → Bool) :
    step (G.cx a a) ψ f = ψ (Function.update f a false) := by
  simp only [step]
  cases h : f a
  · have e := Function.update_eq_self a f
    rw [h] at e
    simp [e]
  · simp

lemma ph_apply {W : ℕ} (a : Fin W) (ψ : (Fin W → Bool) → ℂ) (f : Fin W → Bool) :
    step (G.ph a) ψ f = (if f a then Complex.I else 1) * ψ f := by
  simp only [step, ap1, Fintype.sum_bool]
  have e := Function.update_eq_self a f
  cases h : f a <;> rw [h] at e <;> simp [pmat, e]

lemma hd_apply_false {W : ℕ} (a : Fin W) (ψ : (Fin W → Bool) → ℂ) (f : Fin W → Bool)
    (h : f a = false) :
    step (G.hd a) ψ f = ((1 / Real.sqrt 2 : ℝ) : ℂ) *
      (ψ (Function.update f a true) + ψ (Function.update f a false)) := by
  simp only [step, ap1, Fintype.sum_bool, hmat, h]
  simp
  ring

lemma kill {W : ℕ} (a : Fin W) (ψ : (Fin W → Bool) → ℂ) :
    runC [G.cx a a, G.ph a, G.ph a, G.hd a, G.cx a a] ψ = 0 := by
  funext f
  simp only [runC, Pi.zero_apply]
  rw [cx_self, hd_apply_false _ _ _ (by simp)]
  rw [ph_apply, ph_apply, ph_apply, ph_apply, cx_self, cx_self]
  simp [Function.update_idem]
  rw [← mul_assoc, Complex.I_mul_I]
  ring

end OMA.P_choi_problem_quantum_circuit_complexity

open OMA.P_choi_problem_quantum_circuit_complexity in
theorem OMA.solution : type_of% @OMA.S_choi_problem_quantum_circuit_complexity.main := by
  refine ⟨5, 0, by norm_num, ?_⟩
  intro n m k V rs C _ _
  refine ⟨m + 1, fun i => Fin.natAdd n (Fin.castAdd 1 i),
    [G.cx (aw n (m + 1) 0) (aw n (m + 1) 0), G.ph (aw n (m + 1) 0), G.ph (aw n (m + 1) 0),
      G.hd (aw n (m + 1) 0), G.cx (aw n (m + 1) 0) (aw n (m + 1) 0)], ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i j hij
    have := congrArg Fin.val hij
    simp at this
    exact Fin.ext this
  · rw [kill]
    intro M _ hM
    have hred : red (fun i : Fin m => Fin.natAdd n (Fin.castAdd 1 i))
        (0 : (Fin (n + (n + (m + 1))) → Bool) → ℂ) = fun _ _ _ _ => 0 := by
      funext x y x2 y2
      simp [red]
    rw [hred]
    have h0 := (hM (chi V)).1
    have heq : (∑ x, ∑ y, ∑ x2, ∑ y2,
        M x y x2 y2 * ((0 : ℂ) - chi V x2 y2 * (starRingEnd ℂ) (chi V x y))) =
        -(∑ x, ∑ y, ∑ x2, ∑ y2,
          (starRingEnd ℂ) (chi V x y) * M x y x2 y2 * chi V x2 y2) := by
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun y2 _ => ?_
      ring
    rw [heq, Complex.neg_re]
    linarith
  · intro g hg j hj
    have key : (lw n (m + 1) j : ℕ) ≠ (aw n (m + 1) 0 : ℕ) := by
      simp [lw, aw]
      omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp only [touches, or_self] at hj <;>
      exact key (congrArg Fin.val hj)
  · simp
