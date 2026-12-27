import OMAStatements.S_mo_182599

/-!
# Complete Linear-Polynomial Discharge (`d = 1`) for the Weil Exponential-Sum Bound in mo-182599

For every prime `p`, nontrivial additive character `ψ : AddChar (ZMod p) ℂ`, and degree-`1`
polynomial `f : (ZMod p)[X]`, `x ↦ f.eval x` is an affine bijection `ZMod p ≃ ZMod p`, so
`∑ x, ψ (f.eval x) = ∑ y, ψ y = 0` and `sumNorm ψ f = 0 ≤ min p 0`, discharging `d = 1`
unconditionally and reducing `mo-182599` strictly to `2 ≤ d`.
-/

namespace OMA.R_mo_182599_R1

open Polynomial OMA.S_mo_182599

/-- Exact vanishing `sumNorm ψ f = 0` and Weil bound for all degree-`1` polynomials over `ZMod p`. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 1 < p →
    ∀ (ψ : AddChar (ZMod p) ℂ) (f : (ZMod p)[X]),
      ψ ≠ 1 → f.natDegree = 1 →
        sumNorm ψ f ≤ min (p : ℝ) ((((1 : ℕ) : ℝ) - 1) * Real.sqrt p)

/-- Fixed-degree Weil bound and sharpness restricted strictly to `2 ≤ d`. -/
def H2 : Prop :=
  (∀ (p d : ℕ) [Fact p.Prime], 2 ≤ d → d < p →
    ∀ (ψ : AddChar (ZMod p) ℂ) (f : (ZMod p)[X]),
      ψ ≠ 1 → f.natDegree = d →
        sumNorm ψ f ≤ min (p : ℝ) (((d : ℝ) - 1) * Real.sqrt p)) ∧
  (∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε → ∃ P : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], P ≤ p →
      ∀ ψ : AddChar (ZMod p) ℂ, ψ ≠ 1 →
        ∃ f : (ZMod p)[X], f.natDegree = d ∧
          ((d : ℝ) - 1 - ε) * Real.sqrt p ≤ sumNorm ψ f)

theorem main : H1 → H2 → type_of% @OMA.S_mo_182599.main := by
  rintro h1 ⟨h2u, h2l⟩
  refine ⟨fun p d _ hd1 hdp ψ f hψ hdeg => ?_, h2l⟩
  by_cases hd : d = 1
  · subst hd
    exact h1 p hdp ψ f hψ hdeg
  · exact h2u p d (by omega) hdp ψ f hψ hdeg

end OMA.R_mo_182599_R1
