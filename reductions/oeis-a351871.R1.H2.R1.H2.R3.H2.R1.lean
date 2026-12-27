import OMAReductions.R_oeis_a351871_R1_H2_R1_H2_R3

-- Reduction oeis-a351871.R1.H2.R1.H2.R3.H2.R1 of step oeis-a351871.R1.H2.R1.H2.R3.H2
-- Credit: @LiamQuatrevaux

/-!
# Split of the unit-gcd ray case

Under the hypotheses of the unit case H2 of reduction R3, some phase gcd equals one.
The odd phase gcds are either all equal to one, or at least one of them is at least three.
The two cases are stated separately.
-/

namespace OMA.R_oeis_a351871_R1_H2_R1_H2_R3_H2_R1

def H1 : Prop :=
  ∀ (P : ℕ) (b v : ℕ → ℕ), 3 ≤ P → 0 < P →
    (∀ i ≤ P + 1, 0 < b i) → ¬ (Odd (b 0) ∧ Odd (b 1)) →
    b P = b 0 + v 0 → b (P + 1) = b 1 + v 1 → v P = v 0 → v (P + 1) = v 1 →
    (∀ i ≤ P + 1, Even (v i)) →
    (∃ i < P, (b i).gcd (b (i + 1)) = 1) →
    (∃ i < P, Odd ((b i).gcd (b (i + 1))) ∧ (b i).gcd (b (i + 1)) ≠ 1) →
    (∀ i < P, let g := (b i).gcd (b (i + 1))
      g * b (i + 2) = g^2 + b i + b (i + 1) ∧
      g * v (i + 2) = v i + v (i + 1) ∧
      ∀ k ≤ 1 + ((b i : ℤ) * v (i + 1) - (b (i + 1) : ℤ) * v i).natAbs,
        (b i + k * v i).gcd (b (i + 1) + k * v (i + 1)) = g) →
    v 0 = 0

def H2 : Prop :=
  ∀ (P : ℕ) (b v : ℕ → ℕ), 3 ≤ P → 0 < P →
    (∀ i ≤ P + 1, 0 < b i) → ¬ (Odd (b 0) ∧ Odd (b 1)) →
    b P = b 0 + v 0 → b (P + 1) = b 1 + v 1 → v P = v 0 → v (P + 1) = v 1 →
    (∀ i ≤ P + 1, Even (v i)) →
    (∃ i < P, (b i).gcd (b (i + 1)) = 1) →
    (∀ i < P, (b i).gcd (b (i + 1)) = 1 ∨ Even ((b i).gcd (b (i + 1)))) →
    (∀ i < P, let g := (b i).gcd (b (i + 1))
      g * b (i + 2) = g^2 + b i + b (i + 1) ∧
      g * v (i + 2) = v i + v (i + 1) ∧
      ∀ k ≤ 1 + ((b i : ℤ) * v (i + 1) - (b (i + 1) : ℤ) * v i).natAbs,
        (b i + k * v i).gcd (b (i + 1) + k * v (i + 1)) = g) →
    v 0 = 0

theorem main : H1 → H2 →
    OMA.R_oeis_a351871_R1_H2_R1_H2_R3.H2 := by
  intro h1 h2 P b v hP3 hP hpos hmix hbP hbP1 hvP hvP1 heven hunit hrec
  by_cases hodd : ∃ i, i < P ∧ Odd ((b i).gcd (b (i + 1))) ∧ (b i).gcd (b (i + 1)) ≠ 1
  · obtain ⟨i, hiP, hio, hine⟩ := hodd
    exact h1 P b v hP3 hP hpos hmix hbP hbP1 hvP hvP1 heven hunit
      ⟨i, hiP, hio, hine⟩ hrec
  · apply h2 P b v hP3 hP hpos hmix hbP hbP1 hvP hvP1 heven hunit
    · intro i hiP
      by_cases hev : Even ((b i).gcd (b (i + 1)))
      · exact Or.inr hev
      · have hio : Odd ((b i).gcd (b (i + 1))) := Nat.not_even_iff_odd.mp hev
        by_cases hone : (b i).gcd (b (i + 1)) = 1
        · exact Or.inl hone
        · exact False.elim (hodd ⟨i, hiP, hio, hone⟩)
    · exact hrec

end OMA.R_oeis_a351871_R1_H2_R1_H2_R3_H2_R1
