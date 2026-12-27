import OMAReductions.R_oeis_a030700_R2

namespace OMA.R_oeis_a030700_R2_H2_R1

/-- A zero in the last `n / 3` positions is a displayed decimal digit. -/
def H1 : Prop :=
  ∀ n : ℕ, 30000 < n → (∃ i : Fin (n / 3), 3 ^ n / 10 ^ i.val % 10 = 0) →
    0 ∈ Nat.digits 10 (3 ^ n)

/-- It remains to rule out exponents with no zero among their last `n / 3` positions
and no zero elsewhere. The exponents in this remaining branch have natural density zero. -/
def H2 : Prop :=
  ∀ n : ℕ, 30000 < n → (∀ i : Fin (n / 3), 3 ^ n / 10 ^ i.val % 10 ≠ 0) →
    0 ∈ Nat.digits 10 (3 ^ n)

theorem main : H1 → H2 → OMA.R_oeis_a030700_R2.H2 := by
  intro found remaining n hn
  by_cases h : ∃ i : Fin (n / 3), 3 ^ n / 10 ^ i.val % 10 = 0
  · exact found n hn h
  · exact remaining n hn (fun i hi => h ⟨i, hi⟩)

end OMA.R_oeis_a030700_R2_H2_R1
