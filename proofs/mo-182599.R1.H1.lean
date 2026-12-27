import OMAReductions.R_mo_182599_R1

open scoped BigOperators
open Polynomial OMA.S_mo_182599

private lemma addChar_sum_eq_zero {p : ℕ} [Fact p.Prime]
    (ψ : AddChar (ZMod p) ℂ) (hψ : ψ ≠ 1) :
    (∑ y : ZMod p, ψ y) = 0 := by
  have hex : ∃ a : ZMod p, ψ a ≠ 1 := by
    by_contra hall
    push_neg at hall
    apply hψ
    ext a
    exact hall a
  obtain ⟨a, ha⟩ := hex
  have hmul : ψ a * (∑ y : ZMod p, ψ y) = ∑ y : ZMod p, ψ y := by
    rw [Finset.mul_sum]
    have hstep : (∑ y : ZMod p, ψ a * ψ y) = ∑ y : ZMod p, ψ (a + y) := by
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [AddChar.map_add_eq_mul]
    rw [hstep]
    exact Fintype.sum_equiv (Equiv.addLeft a) (fun y => ψ (a + y)) (fun z => ψ z) (fun _ => rfl)
  have hsub : (ψ a - 1) * (∑ y : ZMod p, ψ y) = 0 := by
    linear_combination hmul
  rcases mul_eq_zero.mp hsub with h1 | h2
  · exact absurd (sub_eq_zero.mp h1) ha
  · exact h2

theorem OMA.solution : OMA.R_mo_182599_R1.H1 := by
  intro p _ _ ψ f hψ hdeg
  have hc1_ne : f.coeff 1 ≠ 0 := by
    have hlc : f.coeff 1 = f.leadingCoeff := by rw [← hdeg]; rfl
    rw [hlc]
    intro h0
    have hf0 : f = 0 := Polynomial.leadingCoeff_eq_zero.mp h0
    simp [hf0] at hdeg
  have heval : ∀ x : ZMod p, f.eval x = f.coeff 1 * x + f.coeff 0 := by
    intro x
    rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ, Finset.sum_range_one]
    simp
    ring
  let e : ZMod p ≃ ZMod p :=
    { toFun := fun x => f.coeff 1 * x + f.coeff 0
      invFun := fun y => (f.coeff 1)⁻¹ * (y - f.coeff 0)
      left_inv := fun x => by
        have : f.coeff 1 * (f.coeff 1)⁻¹ = 1 := mul_inv_cancel₀ hc1_ne
        calc (f.coeff 1)⁻¹ * (f.coeff 1 * x + f.coeff 0 - f.coeff 0)
            = ((f.coeff 1)⁻¹ * f.coeff 1) * x := by ring
          _ = 1 * x := by rw [mul_comm (f.coeff 1)⁻¹, this]
          _ = x := one_mul x
      right_inv := fun y => by
        have : f.coeff 1 * (f.coeff 1)⁻¹ = 1 := mul_inv_cancel₀ hc1_ne
        calc f.coeff 1 * ((f.coeff 1)⁻¹ * (y - f.coeff 0)) + f.coeff 0
            = (f.coeff 1 * (f.coeff 1)⁻¹) * (y - f.coeff 0) + f.coeff 0 := by ring
          _ = 1 * (y - f.coeff 0) + f.coeff 0 := by rw [this]
          _ = y := by ring }
  have hsum : (∑ x : ZMod p, ψ (f.eval x)) = 0 := by
    have h1 : (∑ x : ZMod p, ψ (f.eval x)) = ∑ x : ZMod p, ψ (e x) :=
      Finset.sum_congr rfl (fun x _ => by simp [e, heval x])
    rw [h1, Fintype.sum_equiv e (fun x => ψ (e x)) (fun y => ψ y) (fun _ => rfl)]
    exact addChar_sum_eq_zero ψ hψ
  unfold sumNorm
  rw [hsum, norm_zero]
  simp
