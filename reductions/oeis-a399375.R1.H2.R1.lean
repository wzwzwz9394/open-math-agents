import OMAReductions.R_oeis_a399375_R1

-- Reduction oeis-a399375.R1.H2.R1 of step oeis-a399375.R1.H2
-- Credit: @para1lel

namespace OMA.R_oeis_a399375_R1_H2_R1

open OMA.S_oeis_a399375

/-- Odd powers of odd primes with exponent at least three cannot lie in the tree orbit. -/
def H1 : Prop := ∀ p e : ℕ, p.Prime → Odd p → 3 ≤ e → Odd e →
  (∀ i, A003961^[i] (p^e) ≠ A163511 (p^e)) ∧ (∀ i, A003961^[i] (A163511 (p^e)) ≠ p^e)

/-- The remaining nonsquare composites with more than one distinct prime factor. -/
def H2 : Prop := ∀ k : ℕ, Odd k → ¬ IsPrimePow k → ¬ IsSquare k →
  k.primeFactorsList.length = k.bits.count false + 1 →
  (∀ i, A003961^[i] k ≠ A163511 k) ∧ (∀ i, A003961^[i] (A163511 k) ≠ k)

theorem main : H1 → H2 → OMA.R_oeis_a399375_R1.H2 := by
  intro hpowers hrest k hk hnp hns hcount
  by_cases hpow : IsPrimePow k
  · obtain ⟨p,e,hp,he,rfl⟩ := (isPrimePow_nat_iff k).mp hpow
    have heo : Odd e := Nat.not_even_iff_odd.mp (fun h => hns (h.isSquare_pow p))
    have hpo : Odd p := by
      rcases hp.eq_two_or_odd with rfl | ho
      · obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
        obtain ⟨t,ht⟩ := hk; rw [pow_succ] at ht; omega
      · exact Nat.odd_iff.mpr ho
    have he1 : e ≠ 1 := fun h => hnp (by simpa only [h,pow_one] using hp)
    obtain ⟨t,ht⟩ := heo
    exact hpowers p e hp hpo (by omega) ⟨t,ht⟩
  · exact hrest k hk hpow hns hcount

end OMA.R_oeis_a399375_R1_H2_R1
