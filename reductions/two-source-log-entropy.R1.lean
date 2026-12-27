import OMAStatements.S_two_source_log_entropy

/-
Reduction of `two-source-log-entropy` via the Chor-Goldreich (1988) flat-source reduction:
- `H1`: Any Boolean function `E` on `n`-bit pairs whose bias on every `K × K` combinatorial
  rectangle (`K = n * 2 ^ C`) is within `1 / 100` of `1 / 2` automatically extracts from all pairs
  of independent min-entropy distributions `X, Y` with pointwise upper bound `1 / (n * 2 ^ C)`.
- `H2`: The equivalent open problem stated directly for `K × K` flat-source rectangles.
-/

namespace OMA.R_two_source_log_entropy_R1

open OMA.S_two_source_log_entropy

def H1 : Prop :=
  ∀ (C n : ℕ) (E : (Fin n → Bool) → (Fin n → Bool) → Bool), 1 ≤ n →
    (∀ A B : Finset (Fin n → Bool), A.card = n * 2 ^ C → B.card = n * 2 ^ C →
      |((∑ x ∈ A, ∑ y ∈ B, if E x y then (1 : ℝ) else 0) / (((n : ℝ) * 2 ^ C) ^ 2)) - 1 / 2| ≤
        1 / 100) →
    ∀ X Y : (Fin n → Bool) → ℝ, IsLaw X → IsLaw Y →
      (∀ x, X x ≤ 1 / ((n : ℝ) * 2 ^ C)) → (∀ y, Y y ≤ 1 / ((n : ℝ) * 2 ^ C)) →
        |(∑ x, ∑ y, if E x y then X x * Y y else 0) - 1 / 2| ≤ 1 / 100

def H2 : Prop :=
  ∃ (C : ℕ) (E : (n : ℕ) → (Fin n → Bool) → (Fin n → Bool) → Bool),
    PolyTime (induced E) ∧ ∀ n : ℕ, 1 ≤ n →
      ∀ A B : Finset (Fin n → Bool), A.card = n * 2 ^ C → B.card = n * 2 ^ C →
        |((∑ x ∈ A, ∑ y ∈ B, if E n x y then (1 : ℝ) else 0) / (((n : ℝ) * 2 ^ C) ^ 2)) - 1 / 2| ≤
          1 / 100

theorem main : H1 → H2 → type_of% @OMA.S_two_source_log_entropy.main := by
  intro h1 h2
  rcases h2 with ⟨C, E, hpoly, hrect⟩
  exact ⟨C, E, hpoly, fun n hn X Y hX hY hbX hbY =>
    h1 C n (E n) hn (hrect n hn) X Y hX hY hbX hbY⟩

end OMA.R_two_source_log_entropy_R1
