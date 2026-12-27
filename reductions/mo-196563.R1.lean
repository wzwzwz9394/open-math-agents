import OMAStatements.S_mo_196563

/-!
# Periodic Endomorphism Discharge and Trivial-Kernel Reduction for Hopfian `Gal(ℚ̄/ℚ)` (mo-196563)

Every finite-order / periodic endomorphism `f : G →* G` (`∃ k ≥ 1, (f : G → G)^[k] = id`) has a left
inverse `(f : G → G)^[k - 1]` and is therefore injective; for aperiodic continuous surjective
endomorphisms, `Function.Injective f` reduces to `f.ker = ⊥`.
-/

namespace OMA.R_mo_196563_R1

open OMA.S_mo_196563

/-- Injectivity of periodic endomorphisms and kernel criterion `f.ker = ⊥ → Function.Injective f`. -/
def H1 : Prop :=
  ∀ f : G →* G,
    ((∃ k : ℕ, 1 ≤ k ∧ (f : G → G)^[k] = id) → Function.Injective f) ∧
    (f.ker = ⊥ → Function.Injective f)

/-- Triviality of `f.ker` for aperiodic continuous surjective endomorphisms of `G`. -/
def H2 : Prop :=
  ∀ f : G →* G,
    (∀ k : ℕ, 1 ≤ k → (f : G → G)^[k] ≠ id) →
    Continuous f → Function.Surjective f → f.ker = ⊥

theorem main : H1 → H2 → type_of% @OMA.S_mo_196563.main := by
  intro h1 h2 f hcont hsurj
  by_cases hper : ∃ k : ℕ, 1 ≤ k ∧ (f : G → G)^[k] = id
  · exact (h1 f).1 hper
  · push_neg at hper
    exact (h1 f).2 (h2 f hper hcont hsurj)

end OMA.R_mo_196563_R1
