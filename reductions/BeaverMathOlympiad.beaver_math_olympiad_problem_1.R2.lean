import FormalConjectures.Other.BeaverMathOlympiad

/-!
# BMO 1 via a positive two-register computation with an additive score

Pull the terminal equality backwards as p a + L = q b + R.
The two possible substitutions have NO comparison guards:

* replace p by 2p+q, add the old p to L,
* replace q by p+4q, add twice the old q to R.

The inequalities L < p and R < q survive. They force the correct
forward branch when the relation holds, unless equality is already
present. The score s = 1+p+L-2q-R is initially zero, increases by the
new p or decreases by twice the new q, and must equal one to match
the required initial pair (1,2).

H1 is an arithmetic search over blocks of arbitrary positive lengths.
The register equations use only positive coefficients. H2 is the
general block expansion rule, independent of the initial data and
desired score. It can be approached by iterating each substitution
and summing the changes in the active register. The proof below
handles the guards, natural subtractions and transfer to all orbits.
-/

namespace OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_1_R2

def H1 : Prop :=
  ∃ (m : ℕ) (p q : ℕ → ℕ) (s : ℕ → ℤ),
    p 0 = 1 ∧ q 0 = 1 ∧ s 0 = 0 ∧ s m = 1 ∧
    ∀ i < m, ∃ k : ℕ, 0 < k ∧
      ((p (i+1) + q i = 2^k * (p i + q i) ∧ q (i+1) = q i ∧
        s (i+1) + k * (q i : ℤ) + 2 * p i = s i + 2 * p (i+1)) ∨
       (p (i+1) = p i ∧ p i + 3 * q (i+1) = 4^k * (p i + 3 * q i) ∧
        3 * s (i+1) + 8 * q (i+1) = 3 * s i + 8 * q i + 2 * (k : ℤ) * p i))

def H2 : Prop :=
  ∀ P : ℕ → ℕ → ℤ → Prop,
    (∀ p q s, P p q s → P (2*p+q) q (s + (2 * (p : ℤ) + q))) →
    (∀ p q s, P p q s → P p (p+4*q) (s - 2 * ((p : ℤ) + 4*q))) →
    ∀ (p q : ℕ) (s : ℤ) (u v : ℕ) (t : ℤ) (k : ℕ), 0 < k → P p q s →
      ((u + q = 2^k * (p + q) ∧ v = q ∧
        t + k * (q : ℤ) + 2 * p = s + 2 * u) ∨
       (u = p ∧ p + 3 * v = 4^k * (p + 3 * q) ∧
        3 * t + 8 * v = 3 * s + 8 * q + 2 * (k : ℤ) * p)) → P u v t

theorem main : H1 → H2 → type_of% @BeaverMathOlympiad.beaver_math_olympiad_problem_1 := by
  rintro ⟨m, p, q, s, p0, q0, s0, sm, walk⟩ blocks a b a0 ar b0 br
  let P := fun (x y : ℕ) (z : ℤ) =>
    ∃ L R : ℕ, L < x ∧ R < y ∧
      1 + (x : ℤ) + L = 2 * (y : ℤ) + R + z ∧
      ∀ i, x * a i + L = y * b i + R → ∃ j, a j = b j
  have leftStep : ∀ x y z, P x y z → P (2*x+y) y (z + (2 * (x : ℤ) + y)) := by
    rintro x y z ⟨L, R, hL, hR, score, decode⟩
    refine ⟨L+x, R, by omega, hR, by omega, ?_⟩
    intro i eq
    rcases lt_trichotomy (a i) (b i) with lt | same | gt
    · apply decode (i+1)
      rw [ar, br, if_neg (not_le.mpr lt), if_neg (not_le.mpr lt)]
      have sub : y * (b i - a i) + y * a i = y * b i := by
        rw [← Nat.mul_add, Nat.sub_add_cancel lt.le]
      rw [Nat.add_mul, Nat.mul_assoc] at eq
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm x 2]
      omega
    · exact ⟨i, same⟩
    · have gap := Nat.mul_le_mul_left y (show b i + 1 ≤ a i from gt)
      rw [Nat.mul_add, Nat.mul_one] at gap
      rw [Nat.add_mul, Nat.mul_assoc] at eq
      omega
  have rightStep : ∀ x y z, P x y z → P x (x+4*y) (z - 2 * ((x : ℤ) + 4*y)) := by
    rintro x y z ⟨L, R, hL, hR, score, decode⟩
    refine ⟨L, R+2*y, hL, by omega, by omega, ?_⟩
    intro i eq
    rw [Nat.add_mul, Nat.mul_assoc] at eq
    by_cases le : b i ≤ a i
    · apply decode (i+1)
      rw [ar, br, if_pos le, if_pos le]
      have sub : x * (a i - b i) + x * b i = x * a i := by
        rw [← Nat.mul_add, Nat.sub_add_cancel le]
      rw [Nat.mul_add, Nat.mul_left_comm y 4, Nat.mul_comm y 2]
      omega
    · have gap := Nat.mul_le_mul_left x (show a i + 1 ≤ b i from Nat.lt_of_not_ge le)
      rw [Nat.mul_add, Nat.mul_one] at gap
      omega
  have invariant : ∀ i ≤ m, P (p i) (q i) (s i) := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [p0, q0, s0]
      refine ⟨0, 0, by decide, by decide, by decide, ?_⟩
      intro j h
      exact ⟨j, by simpa using h⟩
    | succ i ih =>
      intro hi
      obtain ⟨k, hk, step⟩ := walk i hi
      exact blocks P leftStep rightStep _ _ _ _ _ _ k hk (ih (by omega)) step
  obtain ⟨L, R, _, _, score, decode⟩ := invariant m le_rfl
  apply decode 0
  rw [a0, b0, Nat.mul_one, Nat.mul_comm (q m) 2]
  omega

end OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_1_R2
