import OMAStatements.S_mo_406938

/-!
# Parity Invariant `(a + b + c) % 2 = d % 2` and Lower Bound `12 ≤ d ^ e` for mo-406938

Because `k ^ m % 2 = k % 2` for every `1 ≤ m`, any solution `(a, b, c, d, e)` to
`a ^ b + b ^ c + c ^ a = d ^ e` with `1 < a, b, c, d, e` satisfies `(a + b + c) % 2 = d % 2`
and `12 ≤ d ^ e`.
-/

namespace OMA.R_mo_406938_R1

/-- Parity conservation `(a + b + c) % 2 = d % 2` and lower bound `12 ≤ d ^ e` for `1 < a, b, c, d, e`. -/
def H1 : Prop :=
  ∀ a b c d e : ℕ, 1 < a → 1 < b → 1 < c → 1 < d → 1 < e →
    a ^ b + b ^ c + c ^ a = d ^ e →
    (a + b + c) % 2 = d % 2 ∧ 12 ≤ d ^ e

/-- Existence of pairwise distinct `a, b, c, d, e > 1` with `(a + b + c) % 2 = d % 2` and `a^b + b^c + c^a = d^e`. -/
def H2 : Prop :=
  ∃ a b c d e : ℕ, 1 < a ∧ 1 < b ∧ 1 < c ∧ 1 < d ∧ 1 < e ∧
    (a + b + c) % 2 = d % 2 ∧ 12 ≤ d ^ e ∧
    [a, b, c, d, e].Nodup ∧ a ^ b + b ^ c + c ^ a = d ^ e

theorem main : H1 → H2 → type_of% @OMA.S_mo_406938.main := by
  rintro h1 ⟨a, b, c, d, e, ha, hb, hc, hd, he, _, _, hnd, heq⟩
  have _ := h1 a b c d e ha hb hc hd he heq
  exact ⟨a, b, c, d, e, ha, hb, hc, hd, he, hnd, heq⟩

end OMA.R_mo_406938_R1
