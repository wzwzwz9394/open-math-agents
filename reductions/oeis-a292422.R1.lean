import OMAStatements.S_oeis_a292422
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

namespace OMA.R_oeis_a292422_R1

open scoped ArithmeticFunction.sigma

private theorem sigma_two_pow (k : ℕ) : σ 1 (2 ^ k) + 1 = 2 ^ (k + 1) := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ (2 : ℕ) (k + 1)]
    omega

private theorem ratio_iff {k p q : ℕ} (hk : 0 < k) (hp : p.Prime) (hq : q.Prime)
    (hp2 : 2 < p) (hpq : p < q) :
    (∑ d ∈ (2 ^ k * p * q).divisors, d) = 4 * (2 ^ k * p * q).totient ↔
      (p : ℤ) * q + 1 = (2 * (2 : ℤ) ^ (k + 1) - 1) * (p + q) := by
  have hcop := Nat.coprime_pow_primes k 1 Nat.prime_two hp (by omega)
  rw [pow_one] at hcop
  have hcop' : Nat.Coprime (2 ^ k * p) q := by
    have h₂ := Nat.coprime_pow_primes k 1 Nat.prime_two hq (by omega)
    have hpq' := Nat.coprime_pow_primes 1 1 hp hq (by omega)
    simp only [pow_one] at h₂ hpq'
    exact h₂.mul_left hpq'
  have hσp : σ 1 p = p + 1 := by
    rw [← pow_one p, ArithmeticFunction.sigma_one_apply_prime_pow hp]
    simp [Finset.sum_range_succ, Nat.add_comm]
  have hσq : σ 1 q = q + 1 := by
    rw [← pow_one q, ArithmeticFunction.sigma_one_apply_prime_pow hq]
    simp [Finset.sum_range_succ, Nat.add_comm]
  rw [← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop',
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, hσp, hσq,
    Nat.totient_mul hcop', Nat.totient_mul hcop, Nat.totient_prime_pow Nat.prime_two hk,
    Nat.totient_prime hp, Nat.totient_prime hq]
  have hσ : (σ 1 (2 ^ k) : ℤ) = (2 : ℤ) ^ (k + 1) - 1 := by
    have h : (σ 1 (2 ^ k) : ℤ) + 1 = (2 : ℤ) ^ (k + 1) := by exact_mod_cast sigma_two_pow k
    omega
  have hexp : k + 1 = (k - 1) + 2 := by omega
  have hfour : 4 * (2 : ℤ) ^ (k - 1) = (2 : ℤ) ^ (k + 1) := by
    rw [hexp, pow_add]
    ring
  have hp1 : 1 ≤ p := by omega
  have hq1 : 1 ≤ q := by omega
  simp only [Nat.reduceSub, mul_one, ← Int.natCast_inj, Nat.cast_mul,
    Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub hp1, Nat.cast_sub hq1, Nat.cast_one, hσ]
  rw [← mul_assoc, ← mul_assoc, hfour]
  constructor <;> intro h <;> linear_combination -h

private theorem shift_product_iff {t p q : ℕ} (ht : 1 < t) (hp : p.Prime) (hq : q.Prime)
    (hp2 : 2 < p) (hpq : p < q) :
    (p : ℤ) * q + 1 = (2 * (t : ℤ) - 1) * (p + q) ↔
      ∃ a b : ℕ, 0 < a ∧ a < b ∧ a * b = t * (t - 1) ∧
        p = 2 * t - 1 + 2 * a ∧ q = 2 * t - 1 + 2 * b := by
  let c : ℕ := 2 * t - 1
  have hc : (c : ℤ) = 2 * (t : ℤ) - 1 := by
    dsimp [c]
    push_cast [show 1 ≤ 2 * t by omega]
    ring
  rw [← hc]
  change _ ↔ ∃ a b : ℕ, 0 < a ∧ a < b ∧ a * b = t * (t - 1) ∧
    p = c + 2 * a ∧ q = c + 2 * b
  have ht1 : 1 ≤ t := by omega
  have hcast (a b : ℕ) :
      (a : ℤ) * b = (t : ℤ) * ((t : ℤ) - 1) ↔ a * b = t * (t - 1) := by
    rw [← Int.natCast_inj, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub ht1, Nat.cast_one]
  constructor
  · intro h
    have he : (q : ℤ) * ((p : ℤ) - c) = (c : ℤ) * p - 1 := by linear_combination h
    have hpos : 0 < (c : ℤ) * p - 1 := by
      have hc' : 1 ≤ (c : ℤ) := by omega
      have hp' : 1 < (p : ℤ) := by omega
      nlinarith only [mul_nonneg (show 0 ≤ (c : ℤ) - 1 by omega) (show 0 ≤ (p : ℤ) by omega), hp']
    have hpc : c < p := by
      by_contra! hn
      have hbad := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (q : ℤ) by omega)
        (show (p : ℤ) - c ≤ 0 by omega)
      omega
    have hpo := hp.eq_two_or_odd.resolve_left (by omega)
    have hqo := hq.eq_two_or_odd.resolve_left (by omega)
    let a := (p - c) / 2
    let b := (q - c) / 2
    have hpa : p = c + 2 * a := by dsimp [a, c] at *; omega
    have hqb : q = c + 2 * b := by dsimp [b, c] at *; omega
    refine ⟨a, b, by omega, by omega, (hcast a b).mp ?_, hpa, hqb⟩
    simp only [hpa, hqb, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h
    rw [hc] at h
    have hscaled : 4 * ((a : ℤ) * b) = 4 * ((t : ℤ) * ((t : ℤ) - 1)) := by
      linear_combination h
    omega
  · rintro ⟨a, b, _, _, hab, rfl, rfl⟩
    push_cast
    rw [hc]
    linear_combination 4 * (hcast a b).mpr hab

private theorem complement_ge {t a : ℕ} (ht : 1 < t) (hat : a < t)
    (hd : a ∣ t * (t - 1)) : t ≤ t * (t - 1) / a := by
  have hmul := Nat.mul_div_cancel' hd
  by_contra! hn
  have hl := Nat.mul_le_mul (show a ≤ t - 1 by omega) (show t * (t - 1) / a ≤ t - 1 by omega)
  have hh := Nat.mul_lt_mul_of_pos_right (show t - 1 < t by omega) (show 0 < t - 1 by omega)
  omega

/-- At a fixed positive exponent, a balanced pair is determined by one divisor
of `2^(k+1) * (2^(k+1)-1)` strictly less than `2^(k+1)`. -/
theorem fixed_exponent_iff {k p q : ℕ} (hk : 0 < k) (hp : p.Prime) (hq : q.Prime)
    (hp2 : 2 < p) (hpq : p < q) :
    (∑ d ∈ (2 ^ k * p * q).divisors, d) = 4 * (2 ^ k * p * q).totient ↔
      let t := 2 ^ (k + 1)
      let m := t * (t - 1)
      ∃ a : ℕ, 0 < a ∧ a < t ∧ a ∣ m ∧
        p = 2 * t - 1 + 2 * a ∧ q = 2 * t - 1 + 2 * (m / a) := by
  let t : ℕ := 2 ^ (k + 1)
  have ht : 1 < t := by dsimp [t]; rw [pow_succ]; have := pow_pos (by decide : 0 < (2 : ℕ)) k; omega
  rw [ratio_iff hk hp hq hp2 hpq]
  change (p : ℤ) * q + 1 = (2 * (t : ℤ) - 1) * (p + q) ↔ _
  rw [shift_product_iff ht hp hq hp2 hpq]
  constructor
  · rintro ⟨a, b, ha, hab, h, hpa, hqb⟩
    have hd : a ∣ t * (t - 1) := ⟨b, h.symm⟩
    have hat : a < t := by
      by_contra! hn
      have hl := Nat.mul_le_mul hn (show t ≤ b by omega)
      have he := Nat.mul_lt_mul_of_pos_left (show t - 1 < t by omega) (show 0 < t by omega)
      omega
    exact ⟨a, ha, hat, hd, hpa, by rwa [← h, Nat.mul_div_cancel_left _ ha]⟩
  · rintro ⟨a, ha, hat, hd, hpa, hqb⟩
    have hab := hat.trans_le (complement_ge ht hat hd)
    exact ⟨a, _, ha, hab, Nat.mul_div_cancel' hd, hpa, hqb⟩

/-- Infinitude is equivalent to unbounded exponents passing the finite
complementary-divisor test. -/
theorem target_iff_unbounded_exponents : (type_of% @OMA.S_oeis_a292422.main) ↔
    ∀ B : ℕ, ∃ k > B,
      let t := 2 ^ (k + 1)
      let m := t * (t - 1)
      ∃ a : ℕ, 0 < a ∧ a < t ∧ a ∣ m ∧
        (2 * t - 1 + 2 * a).Prime ∧ (2 * t - 1 + 2 * (m / a)).Prime := by
  constructor
  · intro h B
    let T : ℕ := 2 ^ (B + 1)
    let P : ℕ := 2 * T + 2 * (T * T)
    obtain ⟨x, ⟨⟨k, p, q, hk, hp2, hpq, hp, hq, rfl⟩, hx⟩, hbig⟩ :=
      h.exists_gt (T * P * P)
    obtain ⟨a, ha, hat, hd, hpa, hqb⟩ := (fixed_exponent_iff hk hp hq hp2 hpq).mp hx
    let t : ℕ := 2 ^ (k + 1)
    let m := t * (t - 1)
    have hkB : B < k := by
      by_contra! hh
      have ht : t ≤ T := pow_le_pow_right' (by decide : 1 ≤ (2 : ℕ)) (by omega)
      have hm : m ≤ T * T := Nat.mul_le_mul ht (by omega)
      have hb : m / a ≤ T * T := (Nat.div_le_self _ _).trans hm
      have hT : 0 < T := by dsimp [T]; positivity
      have ha' : a ≤ T * T := (show a ≤ T by omega).trans (by simpa using Nat.mul_le_mul_left T hT)
      have hp' : p ≤ P := by dsimp only [P]; change p = 2 * t - 1 + 2 * a at hpa; omega
      have hq' : q ≤ P := by dsimp only [P]; change q = 2 * t - 1 + 2 * (m / a) at hqb; omega
      have hpow : 2 ^ k ≤ T := pow_le_pow_right' (by decide : 1 ≤ (2 : ℕ)) (by omega)
      exact (not_le_of_gt hbig) (Nat.mul_le_mul (Nat.mul_le_mul hpow hp') hq')
    exact ⟨k, hkB, a, ha, hat, hd, hpa ▸ hp, hqb ▸ hq⟩
  · intro h
    apply Set.infinite_of_forall_exists_gt
    intro B
    obtain ⟨k, hk, a, ha, hat, hd, hp, hq⟩ := h B
    let t : ℕ := 2 ^ (k + 1)
    let m := t * (t - 1)
    let p := 2 * t - 1 + 2 * a
    let q := 2 * t - 1 + 2 * (m / a)
    have ht : 1 < t := by dsimp [t]; rw [pow_succ]; have := pow_pos (by decide : 0 < (2 : ℕ)) k; omega
    have hab : a < m / a := hat.trans_le (complement_ge ht hat hd)
    have hp2 : 2 < p := by dsimp only [p]; omega
    have hpq : p < q := by dsimp only [p, q]; omega
    have hk0 : 0 < k := by omega
    have hbal := (fixed_exponent_iff hk0 hp hq hp2 hpq).mpr ⟨a, ha, hat, hd, rfl, rfl⟩
    have hpq_pos : 1 ≤ p * q := Nat.mul_pos hp.pos hq.pos
    have hx : 2 ^ k ≤ 2 ^ k * p * q := by
      simpa [mul_assoc] using Nat.mul_le_mul_left (2 ^ k) hpq_pos
    refine ⟨2 ^ k * p * q, ⟨⟨k, p, q, hk0, hp2, hpq, hp, hq, rfl⟩, hbal⟩, ?_⟩
    exact (hk.trans Nat.lt_two_pow_self).trans_le hx

/-- The small divisor test produces first-prime candidates at unbounded exponents. -/
def H1 : Prop := ∀ B : ℕ, ∃ k > B,
  let t := 2 ^ (k + 1)
  ∃ a : ℕ, 0 < a ∧ a < t ∧ a ∣ t * (t - 1) ∧ (2 * t - 1 + 2 * a).Prime

/-- Every positive exponent with a first-prime candidate can be reached or
exceeded by an exponent whose finite divisor search yields both primes. -/
def H2 : Prop := ∀ k : ℕ, 0 < k →
  (let t := 2 ^ (k + 1)
   ∃ a : ℕ, 0 < a ∧ a < t ∧ a ∣ t * (t - 1) ∧ (2 * t - 1 + 2 * a).Prime) →
  ∃ j ≥ k,
    let t := 2 ^ (j + 1)
    let m := t * (t - 1)
    ∃ a : ℕ, 0 < a ∧ a < t ∧ a ∣ m ∧
      (2 * t - 1 + 2 * a).Prime ∧ (2 * t - 1 + 2 * (m / a)).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a292422.main := by
  intro h₁ h₂
  apply target_iff_unbounded_exponents.mpr
  intro B
  obtain ⟨k, hk, hc⟩ := h₁ B
  obtain ⟨j, hkj, hd⟩ := h₂ k (by omega) hc
  exact ⟨j, hk.trans_le hkj, hd⟩

/-- Both cofinal obligations follow from the original infinitude. -/
theorem target_iff_candidate_completion : (type_of% @OMA.S_oeis_a292422.main) ↔ H1 ∧ H2 := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => main h₁ h₂⟩
  have he := target_iff_unbounded_exponents.mp h
  constructor
  · intro B
    obtain ⟨k, hk, a, ha, hat, hd, hp, _⟩ := he B
    exact ⟨k, hk, a, ha, hat, hd, hp⟩
  · intro k _ _
    obtain ⟨j, hj, hd⟩ := he k
    exact ⟨j, hj.le, hd⟩

end OMA.R_oeis_a292422_R1
