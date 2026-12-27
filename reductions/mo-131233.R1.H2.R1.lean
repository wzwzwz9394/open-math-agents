import OMAReductions.R_mo_131233_R1

/-!
# Reduction of mo-131233.R1.H2 to odd primes `p ≥ 3` and distinct non-identity residues

For `p = 2` the unit group `(ZMod 2)ˣ` is a subsingleton so all permutations commute, and for any
prime `p` the normalized permutations `a i * (a 1)⁻¹` and `a j * (a 1)⁻¹` commute whenever
`i = j`, `i = 1`, or `j = 1`.
-/

namespace OMA.R_mo_131233_R1_H2_R1

/-- Commutativity at `p = 2` and on all degenerate unit pairs `i = j ∨ i = 1 ∨ j = 1`. -/
def H1 : Prop :=
  (∀ [Fact (Nat.Prime 2)] (a : (ZMod 2)ˣ → Equiv.Perm ((ZMod 2)ˣ)) (i j : (ZMod 2)ˣ),
    (a i * (a 1)⁻¹) * (a j * (a 1)⁻¹) = (a j * (a 1)⁻¹) * (a i * (a 1)⁻¹)) ∧
  (∀ (p : ℕ) [Fact p.Prime] (a : (ZMod p)ˣ → Equiv.Perm ((ZMod p)ˣ)) (i j : (ZMod p)ˣ),
    (i = j ∨ i = 1 ∨ j = 1) →
    (a i * (a 1)⁻¹) * (a j * (a 1)⁻¹) = (a j * (a 1)⁻¹) * (a i * (a 1)⁻¹))

/-- Pairwise commutativity of normalized permutations for odd primes `3 ≤ p` and distinct non-unit indices. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p →
    ∀ (a : (ZMod p)ˣ → Equiv.Perm ((ZMod p)ˣ)),
      (∀ i j : (ZMod p)ˣ, i ≠ j →
        ∃ d : Equiv.Perm ((ZMod p)ˣ), ∀ k : (ZMod p)ˣ,
          (d k : ZMod p) = (a i k : ZMod p) - (a j k : ZMod p)) →
      ∀ i j : (ZMod p)ˣ, i ≠ j → i ≠ 1 → j ≠ 1 →
        (a i * (a 1)⁻¹) * (a j * (a 1)⁻¹) = (a j * (a 1)⁻¹) * (a i * (a 1)⁻¹)

theorem main : H1 → H2 → OMA.R_mo_131233_R1.H2 := by
  rintro ⟨hp2, hdeg⟩ h2 p hfp a hdiff i j
  have hp_ge2 : 2 ≤ p := hfp.out.two_le
  rcases eq_or_lt_of_le hp_ge2 with rfl | hp3
  · exact hp2 a i j
  · by_cases hij : i = j
    · exact hdeg p a i j (Or.inl hij)
    · by_cases hi1 : i = 1
      · exact hdeg p a i j (Or.inr (Or.inl hi1))
      · by_cases hj1 : j = 1
        · exact hdeg p a i j (Or.inr (Or.inr hj1))
        · exact h2 p (by omega) a hdiff i j hij hi1 hj1

end OMA.R_mo_131233_R1_H2_R1
