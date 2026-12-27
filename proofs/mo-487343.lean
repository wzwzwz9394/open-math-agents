import OMAStatements.S_mo_487343
import Mathlib

open OMA.S_mo_487343 TrivSqZeroExt Nat Real in
theorem OMA.solution : type_of% @OMA.S_mo_487343.main := by
  intro d t₀ t₁ ħ hħ
  have P : ∀ a b : ℝ, (inl a + inr b : DualNumber ℝ) = ⟨a, b⟩ := fun a b => by ext <;> simp
  have hH : ∀ n, harm (n + 1) = harm n + 1 / (n + 1) := by
    simp [harm, Finset.sum_Icc_succ_top]
  have hP : ∀ n, p1Prod n ħ = ⟨n ! * ħ ^ n, n ! * ħ ^ (n - 1) * harm n⟩ := by
    intro n
    induction n with
    | zero => ext <;> simp [p1Prod, harm]
    | succ n ih =>
      rw [p1Prod, Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1), ← p1Prod, ih, hH]
      rcases n with _ | n <;> ext <;> simp [hClass, harm, factorial_succ, ← P] <;> field
  have hI : p1Prod d ħ ^ 2 * p1InvSq d ħ = 1 := by
    rw [hP]
    rcases d with _ | d <;> ext <;> simp [p1InvSq, harm, ← P] <;> field
  have hT : ∀ n t, p1Term n t₀ t ħ = ⟨exp (t₀ / ħ) * exp (n * t) / (n ! ^ 2 * ħ ^ (2 * n)),
      exp (t₀ / ħ) * exp (n * t) * (t - 2 * harm n) / (n ! ^ 2 * ħ ^ (2 * n + 1))⟩ := by
    intro n t
    ext <;> simp [p1Term, expLinear, p1InvSq, ← P] <;> field
  have G : ∀ n : ℕ, hasDerivT1 (fun t => p1Term n t₀ t ħ) t₁
      (inl ħ⁻¹ * (hClass + inl (n * ħ)) * p1Term n t₀ t₁ ħ) := by
    intro n
    have e := ((hasDerivAt_id' t₁).const_mul (n : ℝ)).exp.const_mul (exp (t₀ / ħ))
    simp only [hasDerivT1, hT, fst_mk, snd_mk]
    refine ⟨(e.div_const _).congr_deriv ?_,
      ((e.mul ((hasDerivAt_id' t₁).sub_const _)).div_const _).congr_deriv ?_⟩ <;>
      simp [hClass, ← P] <;> field
  have L : ∀ (c : DualNumber ℝ) f f', hasDerivT1 f t₁ f' →
      hasDerivT1 (fun t => c * f t) t₁ (c * f') := fun c f f' h =>
    ⟨h.1.const_mul c.fst, (h.2.const_mul c.fst).add (h.1.const_mul c.snd)⟩
  refine ⟨by ext <;> simp [hClass, ← P], hP d, hI, by rwa [mul_comm], hT d t₁,
    by ext <;> simp [p1InvSq, harm], G d, ?_⟩
  convert L _ _ _ (L _ _ _ (G (d + 1))) using 1
  ext <;> simp [hT, hClass, hH, factorial_succ, exp_add, add_mul, ← P] <;> field
