import OMAReductions.R_oeis_a347228_R1_H2_R2_H2_R1

-- Reduction oeis-a347228.R1.H2.R2.H2.R1.H1.R1
-- Credit: @Falcury

namespace OMA.R_oeis_a347228_R1_H2_R2_H2_R1_H1_R1

open Finset OMA.S_oeis_a347228

/- All products of arithmetic functions below are Dirichlet convolutions.
P is the unique binary inverse modulo 2. At odd arguments it indicates
squares of squarefree numbers (see the merged A347228Parity proof).
The kth test uses just P and the first k-1 powers of the even defect.
No integer inverse values are needed. At precision two the test is
2P - I*P*P modulo 4. In particular at p^3 q^4 r^4 for distinct odd
primes, p = 1 mod 4, only the p^3 term survives modulo 4:
terms still containing q or r have both sigma and psi divisible by 4.
Thus this whole family is discarded before the higher tests.
For square inputs the gcds on the fourth-power stencil are odd,
so their residues mod 4 matter even for the first lift. -/

/-- Higher precision on nonsquare indices surviving four layers. -/
def H1 : Prop :=
  let I : ArithmeticFunction ℤ :=
    ⟨fun n => if n = 0 then 0 else (a344695 n : ℤ), by simp⟩
  ∀ P : ArithmeticFunction ℤ, (∀ d, P d = 0 ∨ P d = 1) →
    (∀ d, (2:ℤ) ∣ (1 - I*P) d) →
    ∀ n : ℕ, 1 ≤ n → Odd n → (¬ ∃ r : ℕ, Squarefree r ∧ n = r ^ 2) →
    n.primeFactors.card = 3 → (∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n) →
    ¬ IsSquare n →
    let T := fun k : ℕ => P * ∑ j ∈ range k, (1 - I*P)^j
    (16:ℤ) ∣ T 4 n → ∃ k : ℕ, ¬ (2:ℤ)^k ∣ T k n

/-- Higher precision on square indices surviving four layers. -/
def H2 : Prop :=
  let I : ArithmeticFunction ℤ :=
    ⟨fun n => if n = 0 then 0 else (a344695 n : ℤ), by simp⟩
  ∀ P : ArithmeticFunction ℤ, (∀ d, P d = 0 ∨ P d = 1) →
    (∀ d, (2:ℤ) ∣ (1 - I*P) d) →
    ∀ n : ℕ, 1 ≤ n → Odd n → (¬ ∃ r : ℕ, Squarefree r ∧ n = r ^ 2) →
    n.primeFactors.card = 3 → (∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n) →
    IsSquare n →
    let T := fun k : ℕ => P * ∑ j ∈ range k, (1 - I*P)^j
    (16:ℤ) ∣ T 4 n → ∃ k : ℕ, ¬ (2:ℤ)^k ∣ T k n

lemma lifting (I P A : ArithmeticFunction ℤ) (h : I * A = 1)
    (hp : ∀ d, (2:ℤ) ∣ A d - P d) :
    (∀ d, (2:ℤ) ∣ (1 - I*P) d) ∧
    ∀ k n : ℕ, (2:ℤ)^k ∣ A n - (P * ∑ j ∈ range k, (1 - I*P)^j) n := by
  let E := 1 - I*P
  have evenE (d : ℕ) : (2:ℤ) ∣ E d := by
    have eq : E = I * (A - P) := by unfold E; rw [mul_sub,h]
    rw [eq, ArithmeticFunction.mul_apply]
    apply Finset.dvd_sum
    intro z _
    exact dvd_mul_of_dvd_right (hp z.2) _
  refine ⟨evenE,?_⟩
  let T := fun k : ℕ => P * ∑ j ∈ range k, E^j
  change ∀ k n : ℕ, (2:ℤ)^k ∣ A n - T k n
  intro k n
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have step : A - T (k+1) = E * (A - T k) := by
      have ha : E*A = A-P := by
        unfold E
        rw [sub_mul, one_mul, mul_right_comm I P A, h, one_mul]
      have ht : T (k+1) = E*T k + P := by
        unfold T
        rw [sum_range_succ']
        simp only [pow_succ', ← mul_sum, pow_zero]
        ring
      rw [mul_sub,ha,ht]
      abel
    change (2:ℤ)^(k+1) ∣ (A - T (k+1)) n
    rw [step, pow_succ', ArithmeticFunction.mul_apply]
    apply Finset.dvd_sum
    intro z _
    exact mul_dvd_mul (evenE _) (ih _)

lemma binary (A : ArithmeticFunction ℤ) :
    ∃ P : ArithmeticFunction ℤ, (∀ d, P d = 0 ∨ P d = 1) ∧ ∀ d, (2:ℤ) ∣ A d - P d := by
  refine ⟨⟨fun n => A n % 2, by simp⟩,?_,?_⟩
  · intro d
    change A d % 2 = 0 ∨ A d % 2 = 1
    omega
  · intro d
    change (2:ℤ) ∣ A d - A d % 2
    omega

theorem main : H1 → H2 → OMA.R_oeis_a347228_R1_H2_R2_H2_R1.H1 := by
  intro nonsq sq a ha n hn ho hns hc hpow he
  let I : ArithmeticFunction ℤ :=
    ⟨fun n => if n = 0 then 0 else (a344695 n : ℤ), by simp⟩
  let A : ArithmeticFunction ℤ := ⟨fun n => if n = 0 then 0 else a n, by simp⟩
  have h : I * A = 1 := by
    ext d
    by_cases hd : d = 0
    · subst d; simp
    by_cases hd1 : d = 1
    · subst d
      rw [ArithmeticFunction.mul_apply_one]
      simp [I,A,a344695,psi,sigma,ha.1]
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' (fun u v => I u * A v),
      ArithmeticFunction.one_apply_ne hd1, ← ha.2 d (by omega)]
    apply sum_congr rfl
    intro b hb
    have hb0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hb)
    have hdiv := Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hb).1
    have ht := (Nat.pos_of_dvd_of_pos hdiv (Nat.pos_of_ne_zero hd)).ne'
    simp [I,A,hb0,ht]
  obtain ⟨P,hP,hpa⟩ := binary A
  obtain ⟨hE,hT⟩ := lifting I P A h hpa
  have hz : A n = 0 := by simp [A,he]
  have hits (k : ℕ) : (2:ℤ)^k ∣ (P * ∑ j ∈ range k, (1 - I*P)^j) n := by
    simpa only [hz, zero_sub, dvd_neg] using hT k n
  by_cases hs : IsSquare n
  · obtain ⟨k,hk⟩ := sq P hP hE n hn ho hns hc hpow hs (hits 4)
    exact hk (hits k)
  · obtain ⟨k,hk⟩ := nonsq P hP hE n hn ho hns hc hpow hs (hits 4)
    exact hk (hits k)

end OMA.R_oeis_a347228_R1_H2_R2_H2_R1_H1_R1
