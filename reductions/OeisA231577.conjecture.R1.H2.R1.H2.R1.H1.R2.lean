import OMAReductions.R_OeisA231577_conjecture_R1_H2_R1_H2_R1

/-!
Credit: @ddanila
Split the 39,992 assigned inputs into two parts for the primality certificates.
The long chain at 40012 ends the first part. The four omitted inputs belong
to H3 of the parent reduction.
-/

namespace OMA.R_OeisA231577_conjecture_R1_H2_R1_H2_R1_H1_R2

def H1 : Prop :=
  ∀ n : ℕ, 20004 < n → n ≤ 40012 →
    n ∉ ([25291, 28348, 38891] : List ℕ) → 0 < OeisA231577.a n

def H2 : Prop :=
  ∀ n : ℕ, 40012 < n → n ≤ 60000 → n ≠ 48568 → 0 < OeisA231577.a n

theorem main : H1 → H2 → OMA.R_OeisA231577_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro h₁ h₂ n lo hi ne
  by_cases cut : n ≤ 40012
  · apply h₁ n lo cut
    intro bad
    exact ne (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at bad ⊢; tauto)
  exact h₂ n (by omega) hi (fun eq => ne (by simp [eq]))

end OMA.R_OeisA231577_conjecture_R1_H2_R1_H2_R1_H1_R2
