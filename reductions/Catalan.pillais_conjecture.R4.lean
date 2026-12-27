import FormalConjectures.Wikipedia.Catalan

/-!
# Exponent-2 vs. Higher-Exponent (`3 ≤ m ∧ 3 ≤ n`) Split for Pillai's Conjecture (`R4`)

Splits the solution set `{(x, y, m, n) | 1 < x ∧ 1 < y ∧ 1 < m ∧ 1 < n ∧ (m, n) ≠ (2, 2) ∧ a * x^n - b * y^m = c}`
into:
- `H1`: finiteness of solutions with `m = 2 ∨ n = 2` (superelliptic / quadratic-power regime),
- `H2`: finiteness of solutions with `3 ≤ m ∧ 3 ≤ n` (higher-exponent regime),
recombining via `Set.Finite.union`.
-/

namespace OMA.R_Catalan_pillais_conjecture_R4

/-- Finiteness of Pillai solutions with `m = 2` or `n = 2`. -/
def H1 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    { p : ℕ × ℕ × ℕ × ℕ |
      1 < p.1 ∧ 1 < p.2.1 ∧ 1 < p.2.2.1 ∧ 1 < p.2.2.2 ∧ (p.2.2.1, p.2.2.2) ≠ (2, 2) ∧
      (p.2.2.1 = 2 ∨ p.2.2.2 = 2) ∧
      a * p.1 ^ p.2.2.2 - b * p.2.1 ^ p.2.2.1 = c }.Finite

/-- Finiteness of Pillai solutions with `3 ≤ m` and `3 ≤ n`. -/
def H2 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    { p : ℕ × ℕ × ℕ × ℕ |
      1 < p.1 ∧ 1 < p.2.1 ∧ 3 ≤ p.2.2.1 ∧ 3 ≤ p.2.2.2 ∧
      a * p.1 ^ p.2.2.2 - b * p.2.1 ^ p.2.2.1 = c }.Finite

theorem main : H1 → H2 → type_of% @Catalan.pillais_conjecture := by
  intro h1 h2 a b c ha hb hc
  refine ((h1 a b c ha hb hc).union (h2 a b c ha hb hc)).subset ?_
  rintro ⟨x, y, m, n⟩ ⟨hx, hy, hm, hn, hne, heq⟩
  by_cases h2m : m = 2 ∨ n = 2
  · exact Or.inl ⟨hx, hy, hm, hn, hne, h2m, heq⟩
  · push Not at h2m
    have hm3 : 3 ≤ m := by omega
    have hn3 : 3 ≤ n := by omega
    exact Or.inr ⟨hx, hy, hm3, hn3, heq⟩

end OMA.R_Catalan_pillais_conjecture_R4
