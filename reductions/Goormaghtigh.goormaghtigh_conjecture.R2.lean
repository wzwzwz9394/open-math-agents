import FormalConjectures.Wikipedia.Goormaghtigh

-- Reduction Goormaghtigh.goormaghtigh_conjecture.R2 of the Goormaghtigh conjecture:
-- Eliminates repunit / Finset.sum into the canonical exponential Diophantine system
-- (b₁ - 1) * N + 1 = b₁ ^ d₁, (b₂ - 1) * N + 1 = b₂ ^ d₂ with strict symmetry breaking
-- 2 ≤ b₁ < b₂, 3 ≤ d₂ < d₁, sharp lower bound 31 ≤ N, parity obstructions, and base congruences.

namespace OMA.R_Goormaghtigh_goormaghtigh_conjecture_R2

open Goormaghtigh

/-- **Canonical exponential Diophantine form, sharp lower bound, and parity/modular obstructions.**
Every Goormaghtigh number `N` admits bases and digit counts `b₁, b₂, d₁, d₂ : ℕ` satisfying:
1. Strict canonical ordering: `2 ≤ b₁ < b₂` and `3 ≤ d₂ < d₁` (from strict monotonicity of `repunit`
   in both arguments and symmetry of the definition).
2. Sharp lower bound: `31 ≤ N` (ruling out all smaller integers, including `15 = repunit 2 4`).
3. Exponential Diophantine identities: `(b₁ - 1) * N + 1 = b₁ ^ d₁` and
   `(b₂ - 1) * N + 1 = b₂ ^ d₂`.
4. Parity obstructions: `Even N` forces `Odd b₁ ∧ Odd b₂ ∧ Even d₁ ∧ Even d₂`, while `Odd N`
   forces each odd base to have an odd digit count.
5. Base-minus-one congruences: `N ≡ d₁ [MOD (b₁ - 1)]` and `N ≡ d₂ [MOD (b₂ - 1)]`. -/
def H1 : Prop :=
  ∀ N : ℕ, IsGoormaghtighNumber N →
    ∃ b₁ b₂ d₁ d₂ : ℕ,
      2 ≤ b₁ ∧ b₁ < b₂ ∧ 3 ≤ d₂ ∧ d₂ < d₁ ∧ 31 ≤ N ∧
      (b₁ - 1) * N + 1 = b₁ ^ d₁ ∧
      (b₂ - 1) * N + 1 = b₂ ^ d₂ ∧
      (Even N → Odd b₁ ∧ Odd b₂ ∧ Even d₁ ∧ Even d₂) ∧
      (Odd N → (Odd b₁ → Odd d₁) ∧ (Odd b₂ → Odd d₂)) ∧
      N ≡ d₁ [MOD (b₁ - 1)] ∧
      N ≡ d₂ [MOD (b₂ - 1)]

/-- **Open exponential Diophantine core of the Goormaghtigh conjecture.**
The only solutions `(N, b₁, b₂, d₁, d₂)` to the canonical exponential system
`(b₁ - 1) * N + 1 = b₁ ^ d₁` and `(b₂ - 1) * N + 1 = b₂ ^ d₂` with `2 ≤ b₁ < b₂`, `3 ≤ d₂ < d₁`,
`31 ≤ N`, and the parity and modular constraints are `N = 31` and `N = 8191`.

Because `(b - 1) * repunit b d + 1 = b ^ d` with `b - 1 ≥ 1` uniquely pins down `N = repunit b d`,
this hypothesis is logically equivalent to the full Goormaghtigh conjecture while eliminating
`repunit` and `Finset.sum` completely. -/
def H2 : Prop :=
  ∀ N b₁ b₂ d₁ d₂ : ℕ,
    2 ≤ b₁ → b₁ < b₂ → 3 ≤ d₂ → d₂ < d₁ → 31 ≤ N →
    (b₁ - 1) * N + 1 = b₁ ^ d₁ →
    (b₂ - 1) * N + 1 = b₂ ^ d₂ →
    (Even N → Odd b₁ ∧ Odd b₂ ∧ Even d₁ ∧ Even d₂) →
    (Odd N → (Odd b₁ → Odd d₁) ∧ (Odd b₂ → Odd d₂)) →
    N ≡ d₁ [MOD (b₁ - 1)] →
    N ≡ d₂ [MOD (b₂ - 1)] →
    N = 31 ∨ N = 8191

theorem main : H1 → H2 → type_of% @Goormaghtigh.goormaghtigh_conjecture := by
  intro h1 h2 N hN
  obtain ⟨b₁, b₂, d₁, d₂, hb₁, hb₁₂, hd₂, hd₂₁, h31, heq₁, heq₂, heven, hodd, hmod₁, hmod₂⟩ :=
    h1 N hN
  exact h2 N b₁ b₂ d₁ d₂ hb₁ hb₁₂ hd₂ hd₂₁ h31 heq₁ heq₂ heven hodd hmod₁ hmod₂

end OMA.R_Goormaghtigh_goormaghtigh_conjecture_R2
