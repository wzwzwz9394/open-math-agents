import OMAReductions.R_oeis_a271724_R1

namespace OMA.R_oeis_a271724_R1_H2_R1

/-- Initial non-exceptional `7 mod 8` integers `n ≤ 167`, each certified by two distinct valid quaternary parameter tuples. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 167 → n % 8 = 7 → n ∉ ({7, 15, 23, 47, 71, 151} : Finset ℕ) →
    let C : (ℕ × ℕ × ℕ × ℤ) → Prop := fun (w, L, z, u) =>
      (w ∈ ({1, 2, 3, 5, 6, 7, 9} : Finset ℕ) ∧
        ∃ r : ℕ, L = (if w = 9 then 1 else w) * r ^ 2) ∧
      (14 * (z : ℤ) - 3 * (L : ℤ)) ^ 2 + 14 * u ^ 2 + 5 * (L : ℤ) ^ 2 + 70 * (w : ℤ) ^ 2 = 70 * (n : ℤ) ∧
      0 < (L : ℤ) - 3 * (z : ℤ) + 2 * u ∧ 0 ≤ 2 * ((L : ℤ) - 3 * (z : ℤ)) - u ∧
      (5 : ℤ) ∣ (L : ℤ) - 3 * (z : ℤ) + 2 * u ∧ (5 : ℤ) ∣ 2 * ((L : ℤ) - 3 * (z : ℤ)) - u
    ∃ v v', C v ∧ C v' ∧ v ≠ v'

/-- Remaining `7 mod 8` integers `167 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 167 < n → n % 8 = 7 → n ∉ ({7, 15, 23, 47, 71, 151} : Finset ℕ) →
    let C : (ℕ × ℕ × ℕ × ℤ) → Prop := fun (w, L, z, u) =>
      (w ∈ ({1, 2, 3, 5, 6, 7, 9} : Finset ℕ) ∧
        ∃ r : ℕ, L = (if w = 9 then 1 else w) * r ^ 2) ∧
      (14 * (z : ℤ) - 3 * (L : ℤ)) ^ 2 + 14 * u ^ 2 + 5 * (L : ℤ) ^ 2 + 70 * (w : ℤ) ^ 2 = 70 * (n : ℤ) ∧
      0 < (L : ℤ) - 3 * (z : ℤ) + 2 * u ∧ 0 ≤ 2 * ((L : ℤ) - 3 * (z : ℤ)) - u ∧
      (5 : ℤ) ∣ (L : ℤ) - 3 * (z : ℤ) + 2 * u ∧ (5 : ℤ) ∣ 2 * ((L : ℤ) - 3 * (z : ℤ)) - u
    ∃ v v', C v ∧ C v' ∧ v ≠ v'

theorem main : H1 → H2 → OMA.R_oeis_a271724_R1.H2 := by
  intro h1 h2 n hmod hnot
  by_cases hle : n ≤ 167
  · exact h1 n hle hmod hnot
  · exact h2 n (by omega) hmod hnot

end OMA.R_oeis_a271724_R1_H2_R1
