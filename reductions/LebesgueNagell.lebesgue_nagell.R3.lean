import FormalConjectures.Wikipedia.Catalan

/-!
# Unconditional Converse Discharge and Mod-4 Prime Split for the Lebesgue–Nagell Equation (`R3`)

Unconditionally proves the reverse implication `(x = 1 ∨ x = -1) ∧ y = -1 → x ^ 2 - 2 = y ^ p`
for every odd `p` (via `Odd.neg_one_pow`), and splits the forward implication for odd primes `p`
into `p % 4 = 1` (`H1`) and `p % 4 = 3` (`H2`).
-/

namespace OMA.R_LebesgueNagell_lebesgue_nagell_R3

/-- Forward Lebesgue–Nagell uniqueness for primes `p ≡ 1 (mod 4)`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → ∀ x y : ℤ,
    x ^ 2 - 2 = y ^ p → (x = 1 ∨ x = -1) ∧ y = -1

/-- Forward Lebesgue–Nagell uniqueness for primes `p ≡ 3 (mod 4)`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 3 → ∀ x y : ℤ,
    x ^ 2 - 2 = y ^ p → (x = 1 ∨ x = -1) ∧ y = -1

theorem main : H1 → H2 → type_of% @LebesgueNagell.lebesgue_nagell := by
  intro h1 h2 p hp hodd x y
  constructor
  · intro heq
    obtain ⟨k, hk⟩ := hodd
    have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hmod4 with hm1 | hm3
    · exact h1 p hp hm1 x y heq
    · exact h2 p hp hm3 x y heq
  · rintro ⟨rfl | rfl, rfl⟩ <;> simp [hodd.neg_one_pow]

end OMA.R_LebesgueNagell_lebesgue_nagell_R3
