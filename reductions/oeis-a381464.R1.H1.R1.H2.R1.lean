import OMAReductions.R_oeis_a381464_R1_H1_R1

/-!
Split H2 at q = 300.
-/

namespace OMA.R_oeis_a381464_R1_H1_R1_H2_R1

open OMA.S_oeis_a381464
open OMA.S_oeis_a381464

def H1 : Prop :=
  ∀ q r t : ℕ, q ≤ 300 → 2 ≤ q → q < r → r < t → a q = r → a r = q*r →
    st (t-2) t = 0 → q.Prime → q+3 ≤ r →
    ¬ ((a t = t+1 ∧ t+1 < q*r ∧ (2*t+1)^2 = q*(2*r)^2+1) ∨
       (a t = t+2 ∧ t+2 < q*r ∧ (t+1)^2 = q*r^2+1))

def H2 : Prop :=
  ∀ q r t : ℕ, 300 < q → 2 ≤ q → q < r → r < t → a q = r → a r = q*r →
    st (t-2) t = 0 → q.Prime → q+3 ≤ r →
    ¬ ((a t = t+1 ∧ t+1 < q*r ∧ (2*t+1)^2 = q*(2*r)^2+1) ∨
       (a t = t+2 ∧ t+2 < q*r ∧ (t+1)^2 = q*r^2+1))

theorem main : H1 → H2 → OMA.R_oeis_a381464_R1_H1_R1.H2 := by
  intro h1 h2 q r t
  by_cases h : q ≤ 300
  · exact h1 q r t h
  · exact h2 q r t (Nat.lt_of_not_ge h)

end OMA.R_oeis_a381464_R1_H1_R1_H2_R1
