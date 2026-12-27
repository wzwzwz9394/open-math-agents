import OMAStatements.S_oeis_a227249

/- Normalize a nonsquare power by minimizing its base, retaining
the full exponent of a primitive base. -/
namespace OMA.R_oeis_a227249_R2

open OMA.S_oeis_a227249

private lemma smaller {x y d : ℕ} (hx : 2 ≤ x) (hd : 2 ≤ d) (h : y ^ d = x) :
    y < x := by
  have hy : 2 ≤ y := by
    by_contra! small
    have cases01 : y = 0 ∨ y = 1 := by omega
    rcases cases01 with rfl | rfl
    · rw [zero_pow (by omega : d ≠ 0)] at h
      omega
    · rw [one_pow] at h
      omega
  have hsq : y * y ≤ x := by
    calc
      y * y = y ^ 2 * 1 := by rw [pow_two, mul_one]
      _ ≤ y ^ 2 * y ^ (d - 2) := Nat.mul_le_mul_left _ (show 1 ≤ y ^ (d - 2) from pow_pos (by omega : 0 < y) _)
      _ = x := by rw [← pow_add, show 2 + (d - 2) = d by omega, h]
  have htwo := Nat.mul_le_mul_left y hy
  omega

def H1 : Prop :=
  ∀ k a b : ℕ, 1 ≤ k → ¬ IsSquare (S k) → a.Prime →
    3 ≤ b → b % 2 = 1 → a ^ b = S k → S k = 3 ^ 3

def H2 : Prop :=
  ∀ k a b : ℕ, 1 ≤ k → ¬ IsSquare (S k) → 2 ≤ a → ¬ a.Prime →
    (∀ y d : ℕ, 2 ≤ d → y ^ d ≠ a) →
    3 ≤ b → b % 2 = 1 → a ^ b = S k → S k = 6 ^ 9

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a227249.main := by
  classical
  intro primeCase compositeCase k hk hp hn
  let P := fun a : ℕ => ∃ b : ℕ, 2 ≤ b ∧ a ^ b = S k
  have hex : ∃ a, P a := hp
  let a := Nat.find hex
  obtain ⟨b, hb, he⟩ := (show P a from Nat.find_spec hex)
  have ha : 2 ≤ a := by
    by_contra! small
    have cases01 : a = 0 ∨ a = 1 := by omega
    apply hn
    rw [← he]
    rcases cases01 with h | h
    · rw [h, zero_pow (by omega : b ≠ 0)]
      exact ⟨0, rfl⟩
    · rw [h, one_pow]
      exact ⟨1, rfl⟩
  have oddB : b % 2 = 1 := by
    by_contra bad
    apply hn
    refine ⟨a ^ (b / 2), ?_⟩
    rw [← he, ← pow_add]
    exact congrArg (fun z : ℕ => a ^ z) (by omega : b = b / 2 + b / 2)
  have hb3 : 3 ≤ b := by omega
  by_cases h : a.Prime
  · exact Or.inl (primeCase k a b hk hn h hb3 oddB he)
  refine Or.inr (compositeCase k a b hk hn ha h ?_ hb3 oddB he)
  intro y d hd eq
  have py : P y := by
    refine ⟨d * b, le_trans (by decide : 2 ≤ 2 * 2) (Nat.mul_le_mul hd hb), ?_⟩
    rw [pow_mul, eq, he]
  have le : a ≤ y := Nat.find_min' hex py
  exact (not_lt_of_ge le) (smaller ha hd eq)

end OMA.R_oeis_a227249_R2
