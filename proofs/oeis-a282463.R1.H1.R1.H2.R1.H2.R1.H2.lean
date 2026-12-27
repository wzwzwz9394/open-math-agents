import OMAReductions.R_oeis_a282463_R1_H1_R1_H2_R1_H2_R1

-- Step oeis-a282463.R1.H1.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a282463.R1.H1.R1.H2.R1.H2.R1
-- Credit: @mattdax
-- H2 := ∀ m : ℕ, m % 4 = 1 →     0 < (∑ d ∈ m.divisors,       (if d < m/d then (2 : ℤ) else if d = m/d then 1 else 0) *       (if d % 4 = 1 then 1 else -1)) →     ∀ p ∈ m.primeFactors, p % 4 = 3 → Even (padicValNat p m)

-- Source: https://oeis.org/A282463
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379736
-- Complementary-divisor pairing and the multiplicative mod-four character.

open scoped BigOperators ArithmeticFunction.zeta
open Nat Finset ArithmeticFunction

private def sgn (d : ℕ) : ℤ := if d % 4 = 1 then 1 else -1
private def wt (d e : ℕ) : ℤ := if d < e then 2 else if d = e then 1 else 0

private lemma same_sign {m a b : ℕ} (hm : m % 4 = 1) (hab : a*b=m) :
    sgn a = sgn b := by
  have hmo : Odd m := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one hm)
  have hp : Odd (a*b) := hab.symm ▸ hmo
  have ha := Nat.odd_iff.mp (Nat.odd_mul.mp hp).1
  have hb := Nat.odd_iff.mp (Nat.odd_mul.mp hp).2
  have hmod : (a%4 * (b%4)) % 4 = 1 := by rw [← Nat.mul_mod, hab, hm]
  by_cases h : a % 4 = 1
  · have hb' : b % 4 = 1 := by simpa [h] using hmod
    simp [sgn,h,hb']
  · have ha' : a % 4 = 3 := by omega
    have hb' : b % 4 ≠ 1 := by
      intro h'
      simp [ha', h'] at hmod
    simp [sgn,h,hb']

private lemma weighted_eq_full (m : ℕ) (hm : m % 4 = 1) :
    (∑ d ∈ m.divisors, wt d (m/d) * sgn d) = ∑ d ∈ m.divisors, sgn d := by
  let W : ℤ := ∑ d ∈ m.divisors, wt d (m/d) * sgn d
  let S : ℤ := ∑ d ∈ m.divisors, sgn d
  have h₁ : (∑ x ∈ m.divisorsAntidiagonal, wt x.1 x.2 * sgn x.1) = W := by
    exact Nat.sum_divisorsAntidiagonal (fun d e => wt d e * sgn d)
  have h₂ : (∑ x ∈ m.divisorsAntidiagonal, wt x.2 x.1 * sgn x.2) = W := by
    simpa [W] using (Nat.sum_divisorsAntidiagonal' (n:=m) (fun d e => wt e d * sgn e))
  have h₃ : (∑ x ∈ m.divisorsAntidiagonal, sgn x.1) = S := by
    exact Nat.sum_divisorsAntidiagonal (fun d _ => sgn d)
  have heq : (∑ x ∈ m.divisorsAntidiagonal,
      (wt x.1 x.2 * sgn x.1 + wt x.2 x.1 * sgn x.2)) =
      ∑ x ∈ m.divisorsAntidiagonal, 2 * sgn x.1 := by
    apply sum_congr rfl
    intro x hx
    have hs := same_sign hm (mem_divisorsAntidiagonal.mp hx).1
    rw [← hs, ← add_mul]
    congr 1
    rcases lt_trichotomy x.1 x.2 with h | h | h
    · simp [wt, h, not_lt_of_ge h.le, (Nat.ne_of_lt h).symm]
    · simp [wt, h]
    · simp [wt, h, not_lt_of_ge h.le, (Nat.ne_of_lt h).symm]
  rw [sum_add_distrib, h₁, h₂, ← mul_sum, h₃] at heq
  show W = S
  omega

private def ac : ArithmeticFunction ℤ :=
  ⟨fun n => ZMod.χ₄ (n : ZMod 4), by simp⟩

private lemma ac_mult : ac.IsMultiplicative := by
  constructor
  · simp [ac]
  · intro m n h
    change ZMod.χ₄ ((m*n : ℕ) : ZMod 4) =
      ZMod.χ₄ (m : ZMod 4) * ZMod.χ₄ (n : ZMod 4)
    rw [Nat.cast_mul, map_mul]

private lemma sum_char_zero (m p : ℕ) (hm : m % 4 = 1)
    (hp : p ∈ m.primeFactors) (hp3 : p % 4 = 3) (hodd : ¬ Even (padicValNat p m)) :
    (∑ d ∈ m.divisors, sgn d) = 0 := by
  have hm0 : m ≠ 0 := by omega
  have hmo : Odd m := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one hm)
  have hpprime := Nat.prime_of_mem_primeFactors hp
  have hc : (∑ d ∈ m.divisors, sgn d) = (∑ d ∈ m.divisors, ac d) := by
    apply sum_congr rfl
    intro d hd
    obtain ⟨k, hk⟩ := (Nat.mem_divisors.mp hd).1
    have hodd' : Odd (d*k) := hk ▸ hmo
    have hdodd := Nat.odd_iff.mp (Nat.odd_mul.mp hodd').1
    change sgn d = ZMod.χ₄ (d : ZMod 4)
    rw [ZMod.χ₄_nat_eq_if_mod_four, if_neg (by omega : ¬ d%2=0)]
    rfl
  let f : ArithmeticFunction ℤ := ac * (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ)
  have hf : f.IsMultiplicative := ac_mult.mul isMultiplicative_zeta.natCast
  have hfapply (n : ℕ) : f n = ∑ d ∈ n.divisors, ac d := by
    exact coe_mul_zeta_apply
  rw [hc, ← hfapply, hf.multiplicative_factorization f hm0]
  rw [Finsupp.prod]
  apply Finset.prod_eq_zero hp
  have hexp : m.factorization p = padicValNat p m := Nat.factorization_def m hpprime
  rw [hfapply, Nat.sum_divisors_prime_pow hpprime]
  have hpow (i : ℕ) : ac (p^i) = (-1 : ℤ)^i := by
    change ZMod.χ₄ ((p^i : ℕ) : ZMod 4) = (-1 : ℤ)^i
    rw [Nat.cast_pow, map_pow, ZMod.χ₄_nat_three_mod_four hp3]
  simp_rw [hpow]
  rw [neg_one_geom_sum, hexp]
  simp [Nat.even_add_one, hodd]


theorem OMA.solution : OMA.R_oeis_a282463_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro m hm h p hp hp3
  change 0 < (∑ d ∈ m.divisors, wt d (m/d) * sgn d) at h
  by_contra hodd
  rw [weighted_eq_full m hm, sum_char_zero m p hm hp hp3 hodd] at h
  omega
