import OMAStatements.S_efx_existence_additive

/-
Reduction of `efx-existence-additive` via Plaut-Roughgarden (2020) Cut-and-Choose EFX for `n ≤ 2`
agents and singleton EFX allocations for `m ≤ n` goods:
- `H1`: For every additive instance with `n ≥ 1` agents and nonnegative valuations satisfying
  `n ≤ 2` or `m ≤ n`, a complete EFX allocation exists (trivial for `n = 1`, maximin
  cut-and-choose for `n = 2`, and injective singleton assignment for `m ≤ n`).
- `H2`: The equivalent open EFX existence problem restricted to `n ≥ 3` agents and `m > n` goods.
-/

namespace OMA.R_efx_existence_additive_R1

open OMA.S_efx_existence_additive

def H1 : Prop :=
  ∀ (n m : ℕ) (v : Fin n → Fin m → ℝ),
    0 < n → (∀ i g, 0 ≤ v i g) → (n ≤ 2 ∨ m ≤ n) →
    ∃ a : Fin m → Fin n, IsEFX v a

def H2 : Prop :=
  ∀ (n m : ℕ) (v : Fin n → Fin m → ℝ),
    3 ≤ n → n < m → (∀ i g, 0 ≤ v i g) →
    ∃ a : Fin m → Fin n, IsEFX v a

theorem main : H1 → H2 → type_of% @OMA.S_efx_existence_additive.main := by
  intro h1 h2 n m v hn hv
  by_cases h : n ≤ 2 ∨ m ≤ n
  · exact h1 n m v hn hv h
  · exact h2 n m v (by omega) (by omega) hv

end OMA.R_efx_existence_additive_R1
