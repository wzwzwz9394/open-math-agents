import OMAReductions.R_oeis_a381464_R2_H2_R1

/-!
Split H2 at v = 300.
-/

namespace OMA.R_oeis_a381464_R2_H2_R1_H2_R1

open OMA.S_oeis_a381464
open OMA.R_oeis_a381464_R2

def H1 : Prop :=
  ∀ v q r t d : ℕ, v ≤ 300 → 2 ≤ q → q < r → r < t → 2 ≤ v → v < t →
    a q = r → a r = q*r → a v = t → a t = v*t → v*t < q*r → 0 < d →
    q = d*(t/r.gcd t)^2 →
    (st (v-2) v = 0 → a v < v + 3) →
    st (v-2) v ≠ 0 → st (q-2) q ≠ 0 →
    v ≠ d*(r/r.gcd t)^2

/-! ## The free-`v` case, discharged here -/

def H2 : Prop :=
  ∀ v q r t d : ℕ, 300 < v → 2 ≤ q → q < r → r < t → 2 ≤ v → v < t →
    a q = r → a r = q*r → a v = t → a t = v*t → v*t < q*r → 0 < d →
    q = d*(t/r.gcd t)^2 →
    (st (v-2) v = 0 → a v < v + 3) →
    st (v-2) v ≠ 0 → st (q-2) q ≠ 0 →
    v ≠ d*(r/r.gcd t)^2

/-! ## The free-`v` case, discharged here -/

theorem main : H1 → H2 → OMA.R_oeis_a381464_R2_H2_R1.H2 := by
  intro h1 h2 v q r t d
  by_cases h : v ≤ 300
  · exact h1 v q r t d h
  · exact h2 v q r t d (Nat.lt_of_not_ge h)

end OMA.R_oeis_a381464_R2_H2_R1_H2_R1
