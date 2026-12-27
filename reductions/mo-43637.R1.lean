import OMAStatements.S_mo_43637

/-!
# Squarefree-Sum (`rad c = c`) Discharge for the ABC Conjecture (mo-43637)

For every `0 < ε`, `2 ≤ κ`, and positive triple `a + b = c` with `rad c = c`, divisibility `c ∣ a * b * c`
yields `c = rad c ≤ rad (a * b * c)` and hence `(c : ℝ) < κ * (rad (a * b * c) : ℝ) ^ (1 + ε)`
unconditionally, reducing the ABC conjecture strictly to non-squarefree sums `rad c ≠ c`.
-/

namespace OMA.R_mo_43637_R1

open OMA.S_mo_43637

/-- Unconditional ABC inequality for `2 ≤ κ` on all positive triples `a + b = c` with `rad c = c`. -/
def H1 : Prop :=
  ∀ (ε κ : ℝ), 0 < ε → 2 ≤ κ → ∀ a b c : ℕ,
    0 < a → 0 < b → a + b = c → rad c = c →
      (c : ℝ) < κ * (rad (a * b * c) : ℝ) ^ (1 + ε)

/-- The ABC conjecture restricted strictly to non-squarefree sums `rad c ≠ c`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ κ : ℝ, 0 < κ ∧ ∀ a b c : ℕ,
    0 < a → 0 < b → a + b = c → Nat.Coprime a b → rad c ≠ c →
      (c : ℝ) < κ * (rad (a * b * c) : ℝ) ^ (1 + ε)

theorem main : H1 → H2 → type_of% @OMA.S_mo_43637.main := by
  intro h1 h2 ε hε
  obtain ⟨κ₀, hκ₀, hrest⟩ := h2 ε hε
  refine ⟨max κ₀ 2, by positivity, fun a b c ha hb hsum hcop => ?_⟩
  by_cases hsqf : rad c = c
  · exact h1 ε (max κ₀ 2) hε (le_max_right κ₀ 2) a b c ha hb hsum hsqf
  · have hlt := hrest a b c ha hb hsum hcop hsqf
    have hle : κ₀ ≤ max κ₀ 2 := le_max_left κ₀ 2
    have hpow_nn : (0 : ℝ) ≤ (rad (a * b * c) : ℝ) ^ (1 + ε) := Real.rpow_nonneg (by positivity) _
    exact lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_right hle hpow_nn)

end OMA.R_mo_43637_R1
