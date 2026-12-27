import FormalConjectures.ErdosProblems.«11»

/-!
# Residue-Class Split (`n ≡ 1 mod 4` vs. `n ≡ 3 mod 4`) for Erdős Problem 11 (`R2`)

Splits `Erdos11.erdos_11` across the two odd residue classes modulo `4`:
- `H1`: Eventually all `n ≡ 1 (mod 4)` are a sum of a squarefree number and a power of `2`.
- `H2`: Eventually all `n ≡ 3 (mod 4)` are a sum of a squarefree number and a power of `2`.
-/

namespace OMA.R_Erdos11_erdos_11_R2

open Filter

/-- Odd integers `n ≡ 1 (mod 4)` eventually equal `k + 2^l` with `Squarefree k`. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, n % 4 = 1 → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

/-- Odd integers `n ≡ 3 (mod 4)` eventually equal `k + 2^l` with `Squarefree k`. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, n % 4 = 3 → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

theorem main : H1 → H2 → type_of% @Erdos11.erdos_11 := by
  intro h1 h2
  filter_upwards [h1, h2] with n hn1 hn2 hodd
  rcases hodd with ⟨m, rfl⟩
  have hmod : (2 * m + 1) % 4 = 1 ∨ (2 * m + 1) % 4 = 3 := by omega
  rcases hmod with h | h
  · exact hn1 h
  · exact hn2 h

end OMA.R_Erdos11_erdos_11_R2
