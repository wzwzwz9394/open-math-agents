import OMAReductions.R_Selfridge_selfridge_conjecture_R1_H2_R1

-- Reduction Selfridge.selfridge_conjecture.R1.H2.R1.H2.R2 of step Selfridge.selfridge_conjecture.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_Selfridge_selfridge_conjecture_R1_H2_R1_H2_R2

/- The two field sums arise from the positive even terms of the
binomial expansion. Cassini controls the square, so no choice of sign
for a square root modulo a prime square is needed. The binomial input
is proved here. The assertion about simultaneous vanishing is open. -/
open Finset

/-- The even terms of the binomial expansions at 1 and at the square
root of 5. The second closed form uses the Lucas number at index p. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 →
    (1 + ∑ k ∈ (Ico 1 p).filter Even, p.choose k * 1 ^ (k / 2) = 2 ^ (p - 1)) ∧
    (1 + ∑ k ∈ (Ico 1 p).filter Even, p.choose k * 5 ^ (k / 2) =
      2 ^ (p - 1) * ((p - 1).fib + (p + 1).fib))

/-- Nonvanishing problem solely over the prime field. Neither Fibonacci
numbers nor divisibility by prime squares occurs in this input. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 →
    (∑ k ∈ (Ico 1 p).filter Even, (k : ZMod p)⁻¹) ≠ 0 ∨
    (∑ k ∈ (Ico 1 p).filter Even, (k : ZMod p)⁻¹ * 5 ^ (k / 2)) ≠ 0

theorem choose_prev {p : ℕ} (hp : p.Prime) (k : ℕ) (h : k < p) :
    ((p - 1).choose k : ZMod p) = (-1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := hp.dvd_choose_self (Nat.succ_ne_zero k) h
    have h2 := (ZMod.natCast_eq_zero_iff _ _).mpr h1
    have hc := Nat.choose_succ_succ (p - 1) k
    rw [show (p - 1).succ = p from Nat.sub_add_cancel hp.pos] at hc
    rw [hc, Nat.cast_add, ih (by omega)] at h2
    rw [pow_succ]
    linear_combination h2

private theorem coeff {p k : ℕ} (hp : p.Prime)
    (hk : k ∈ (Ico 1 p).filter Even) :
    (↑(p.choose k / p) : ZMod p) = -(k : ZMod p)⁻¹ := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨h, he⟩ := mem_filter.mp hk
  obtain ⟨h1, h2⟩ := mem_Ico.mp h
  have hk0 : (k : ZMod p) ≠ 0 := by
    exact fun hz => (not_le.mpr h2) (Nat.le_of_dvd h1 ((ZMod.natCast_eq_zero_iff _ _).mp hz))
  have hdiv := hp.dvd_choose_self (by omega : k ≠ 0) h2
  have heq : p.choose k / p * k = (p - 1).choose (k - 1) := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [← mul_assoc, Nat.mul_div_cancel' hdiv]
    have h3 := Nat.add_one_mul_choose_eq (p - 1) (k - 1)
    rw [Nat.sub_add_cancel hp.pos, Nat.sub_add_cancel h1] at h3
    exact h3.symm
  have heq' := congrArg (Nat.cast : ℕ → ZMod p) heq
  rw [Nat.cast_mul, choose_prev hp _ (by omega)] at heq'
  have odd : Odd (k - 1) := by
    obtain ⟨m, hm⟩ := he
    exact ⟨m - 1, by omega⟩
  apply mul_right_cancel₀ hk0
  rw [heq', odd.neg_one_pow, neg_mul, inv_mul_cancel₀ hk0]

private theorem sum_zero {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (a : ℕ)
    (hs : (↑(1 + ∑ k ∈ (Ico 1 p).filter Even, p.choose k * a ^ (k / 2)) :
      ZMod (p ^ 2)) ^ 2 = 1) :
    (∑ k ∈ (Ico 1 p).filter Even, (k : ZMod p)⁻¹ * (a : ZMod p) ^ (k / 2)) = 0 := by
  let s := (Ico 1 p).filter Even
  let t := ∑ k ∈ s, p.choose k / p * a ^ (k / 2)
  have ht : ∑ k ∈ s, p.choose k * a ^ (k / 2) = p * t := by
    dsimp only [t]
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro k hk
    obtain ⟨hk1, hk2⟩ := mem_Ico.mp (mem_filter.mp hk).1
    rw [← mul_assoc, Nat.mul_div_cancel' (hp.dvd_choose_self (by omega) hk2)]
  rw [ht] at hs
  have hdiv : p ^ 2 ∣ p * (t * (2 + p * t)) := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast at hs ⊢
    linear_combination hs
  rw [sq] at hdiv
  have hpt : p ∣ t := by
    rcases hp.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left hp.pos hdiv) with ht' | hsum
    · exact ht'
    · have hd : p ∣ 2 := (Nat.dvd_add_left (dvd_mul_right p t)).mp hsum
      exact False.elim (h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd))
  have ht0 : (t : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpt
  dsimp only [t] at ht0
  rw [Nat.cast_sum] at ht0
  apply neg_eq_zero.mp
  rw [← Finset.sum_neg_distrib, ← ht0]
  apply sum_congr rfl
  intro k hk
  rw [Nat.cast_mul, Nat.cast_pow, coeff hp hk, neg_mul]

private theorem even_expansion {p : ℕ} (ho : Odd p) (a : ℕ) (x : ℝ)
    (hx : x ^ 2 = a) :
    (1 + x) ^ p + (1 - x) ^ p =
      2 * (↑(1 + ∑ k ∈ (Ico 1 p).filter Even, p.choose k * a ^ (k / 2)) : ℝ) := by
  have hp : 1 ≤ p := by obtain ⟨m, hm⟩ := ho; omega
  rw [add_comm (1 : ℝ) x, sub_eq_add_neg, add_comm (1 : ℝ) (-x),
    add_pow, add_pow, ← sum_add_distrib]
  let f := fun k => if Even k then (p.choose k : ℝ) * (a : ℝ) ^ (k / 2) else 0
  trans 2 * ∑ k ∈ range (p + 1), f k
  · rw [Finset.mul_sum]
    apply sum_congr rfl
    intro k _
    by_cases he : Even k
    · have h : x ^ k = (a : ℝ) ^ (k / 2) := by
        rw [← hx, ← pow_mul, Nat.mul_div_cancel' (even_iff_two_dvd.mp he)]
      simp only [f, if_pos he, he.neg_pow, one_pow, h]
      ring
    · have h := Nat.not_even_iff_odd.mp he
      simp only [f, if_neg he, h.neg_pow, one_pow]
      ring
  · rw [sum_range_succ]
    have hf : f p = 0 := if_neg (Nat.not_even_iff_odd.mpr ho)
    have h0 : f 0 = 1 := by simp [f]
    rw [hf, add_zero]
    push_cast
    rw [Finset.sum_filter]
    change 2 * ∑ k ∈ range p, f k = 2 * (1 + ∑ k ∈ Ico 1 p, f k)
    rw [sum_Ico_eq_sub f hp, sum_range_one, h0]
    ring

private theorem lucas_expansion (x : ℝ) (hx : x ^ 2 = 5) (m : ℕ) :
    (1 + x) ^ (m + 1) + (1 - x) ^ (m + 1) =
      2 ^ (m + 1) * ((m.fib : ℝ) + ((m + 2).fib : ℝ)) := by
  induction m using Nat.twoStepInduction with
  | zero => norm_num [Nat.fib]
  | one => norm_num [Nat.fib]; linear_combination 2 * hx
  | more m h h' =>
    have plus : (1 + x) ^ 2 = 2 * (1 + x) + 4 := by linear_combination hx
    have minus : (1 - x) ^ 2 = 2 * (1 - x) + 4 := by linear_combination hx
    rw [show m + 2 + 1 = m + 1 + 2 by omega, pow_add (1 + x) (m+1) 2,
      pow_add (1 - x) (m+1) 2, plus, minus]
    simp only [Nat.fib_add_two, Nat.cast_add] at h h' ⊢
    linear_combination 4 * h + 2 * h'

/-- Discharge the binomial input unconditionally. -/
theorem expansions : H1 := by
  intro p hp h2
  have ho := hp.odd_of_ne_two h2
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
  have he : (2 : ℝ) ^ p = 2 ^ (p - 1) * 2 := by rw [← pow_succ, hp1]
  constructor
  · have h := even_expansion ho 1 1 (by norm_num)
    rw [show (1 : ℝ) + 1 = 2 by norm_num, sub_self, zero_pow hp.ne_zero, add_zero, he] at h
    apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_pow, Nat.cast_ofNat]
    linarith only [h]
  · let x := Real.sqrt 5
    have hx : x ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have h := even_expansion ho 5 x (by simpa using hx)
    have e := lucas_expansion x hx (p - 1)
    rw [show p - 1 + 2 = p + 1 by omega, hp1, he] at e
    apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add (p - 1).fib (p + 1).fib]
    linarith only [h, e]

private theorem lucas_square {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (hd : p ^ 2 ∣ (p - 1).fib ∨ p ^ 2 ∣ (p + 1).fib) :
    (↑((p - 1).fib + (p + 1).fib) : ZMod (p ^ 2)) ^ 2 = 1 := by
  have h := Int.fib_succ_mul_fib_pred_sub_fib_sq (p : ℤ)
  rw [← Nat.cast_one (R := ℤ), ← Nat.cast_add, ← Nat.cast_sub hp.pos,
    Int.fib_natCast, Int.fib_natCast, Int.fib_natCast, Int.natAbs_natCast, Nat.cast_one,
    (hp.odd_of_ne_two h2).neg_one_pow] at h
  have hc := congrArg (Int.cast : ℤ → ZMod (p ^ 2)) h
  push_cast at hc ⊢
  have hf : (p + 1).fib = (p - 1).fib + p.fib := by
    have e := Nat.fib_add_two (n := p - 1)
    rw [show p - 1 + 2 = p + 1 by have := hp.pos; omega,
      Nat.sub_add_cancel hp.pos] at e
    exact e
  have hfc := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) hf
  rw [Nat.cast_add] at hfc
  rcases hd with h0 | h0
  · have h0' := (ZMod.natCast_eq_zero_iff _ _).mpr h0
    rw [h0', mul_zero, zero_sub, neg_inj] at hc
    rw [hfc, h0', zero_add, zero_add, hc]
  · have h0' := (ZMod.natCast_eq_zero_iff _ _).mpr h0
    rw [h0', zero_mul, zero_sub, neg_inj] at hc
    rw [h0'] at hfc
    rw [h0', add_zero, eq_neg_of_add_eq_zero_left hfc.symm, neg_sq, hc]

theorem main : H1 → H2 → OMA.R_Selfridge_selfridge_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 p hp htwo hfive ht hd
  have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr ht
  rw [Nat.cast_one] at he
  obtain ⟨ha, hb⟩ := h1 p hp htwo
  rcases h2 p hp htwo hfive with h | h
  · apply h
    simpa only [Nat.cast_one, one_pow, mul_one] using
      sum_zero hp htwo 1 (by rw [ha, he, one_pow])
  · apply h
    simpa only [Nat.cast_ofNat] using
      sum_zero hp htwo 5 (by rw [hb, Nat.cast_mul, he, one_mul, lucas_square hp htwo hd])


end OMA.R_Selfridge_selfridge_conjecture_R1_H2_R1_H2_R2
