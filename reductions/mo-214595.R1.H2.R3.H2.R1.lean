import OMAReductions.R_mo_214595_R1_H2_R3

import Mathlib

-- Credit: @bigdegenenergy

/-! Extend the periodic divisor sieve to divisors above the parent cap. -/

namespace OMA.R_mo_214595_R1_H2_R3_H2_R1

/-- The modular witness used by the parent sieve. -/
private def oldWitness (t : ℕ) : Prop :=
  ∃ p k a s m e : ℕ, 1 < p ∧ p < 10 ^ 9 ∧ p < 10 ^ 2 ^ (3 + min a 1) ∧
    k ∈ ({1, 3, 7, 9} : Finset ℕ) ∧
    a ≤ t ∧ s ∣ t - a ∧ a ≤ s + 5 ∧ s ≤ 10 ^ 9 ∧ e < m ∧ m < p ∧
    (10 ^ m ≡ 1 [MOD p]) ∧ (2 ^ (3 + 6 * a) ≡ e [MOD m]) ∧
    (e * 2 ^ (6 * s) ≡ e [MOD m]) ∧ (10 ^ e + k ≡ 0 [MOD p])

/-- A progression with a proper divisor at or above the old cap. -/
private def wideWitness (t : ℕ) : Prop :=
  ∃ p k a s m e : ℕ, 1000000000 ≤ p ∧ p < 2 ^ (3 + 6 * a) ∧
    k ∈ ({1, 3, 7, 9} : Finset ℕ) ∧
    a ≤ t ∧ s ∣ t - a ∧ 0 < s ∧ s ≤ m ∧ e < m ∧ m < p ∧
    (10 ^ m ≡ 1 [MOD p]) ∧ (2 ^ (3 + 6 * a) ≡ e [MOD m]) ∧
    (e * 2 ^ (6 * s) ≡ e [MOD m]) ∧ (10 ^ e + k ≡ 0 [MOD p])

private structure Row where
  divisor : ℕ
  offset : ℕ
  start : ℕ
  period : ℕ
  modulus : ℕ
  exponent : ℕ
private def modPowAux (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, b =>
    let v := modPowAux a m fuel (b / 2)
    (v * v * (if b % 2 = 0 then 1 else a)) % m

private theorem modPowAux_eq (a m fuel b : ℕ) (hb : b < 2 ^ fuel) :
    modPowAux a m fuel b = a ^ b % m := by
  induction fuel generalizing b with
  | zero =>
    have hb' : b = 0 := by simpa using hb
    subst b
    rfl
  | succ fuel ih =>
    have hd : b / 2 < 2 ^ fuel := by
      rw [pow_succ] at hb
      omega
    simp only [modPowAux, ih _ hd]
    have hdiv := Nat.mod_add_div b 2
    by_cases he : b % 2 = 0
    · have hB : b = b / 2 + b / 2 := by omega
      rw [if_pos he, mul_one, ← Nat.mul_mod, ← pow_add, ← hB]
    · have hB : b = b / 2 + b / 2 + 1 := by omega
      rw [if_neg he, Nat.mul_mod ((a ^ (b / 2) % m) * (a ^ (b / 2) % m)) a,
        ← Nat.mul_mod (a ^ (b / 2)) (a ^ (b / 2)),
        ← Nat.mul_mod, ← pow_add, ← pow_succ, ← hB]

private def modPow (a m b : ℕ) : ℕ :=
  modPowAux a m (b.log2 + 1) b

private theorem modPow_eq (a m b : ℕ) : modPow a m b = a ^ b % m :=
  modPowAux_eq a m _ b Nat.lt_log2_self

private def validRow (w : Row) : Prop :=
  1000000000 ≤ w.divisor ∧ w.divisor < 2 ^ (3 + 6 * w.start) ∧
  w.offset ∈ ({1, 3, 7, 9} : Finset ℕ) ∧
  0 < w.period ∧ w.period ≤ w.modulus ∧ w.exponent < w.modulus ∧ w.modulus < w.divisor ∧
  modPow 10 w.divisor w.modulus = 1 ∧
  modPow 2 w.modulus (3 + 6 * w.start) = w.exponent ∧
  (w.exponent * modPow 2 w.modulus (6 * w.period)) % w.modulus = w.exponent ∧
  (modPow 10 w.divisor w.exponent + w.offset) % w.divisor = 0

private theorem rowWitness {w : Row} {t : ℕ} (valid : validRow w)
    (first : w.start ≤ t) (period : w.period ∣ t - w.start) : wideWitness t := by
  obtain ⟨lower, upper, offset, periodPos, periodLe, expLt, modLt, order, seed, cycle, hit⟩ := valid
  have oneLt : 1 < w.divisor := by omega
  have expMod := Nat.mod_eq_of_lt expLt
  rw [modPow_eq] at order seed
  rw [modPow_eq, Nat.mul_mod_mod] at cycle
  rw [modPow_eq, Nat.mod_add_mod] at hit
  refine ⟨w.divisor, w.offset, w.start, w.period, w.modulus, w.exponent,
    lower, upper, offset, first, period, periodPos, periodLe, expLt, modLt, ?_, ?_, ?_, ?_⟩
  · simpa only [Nat.ModEq, Nat.mod_eq_of_lt oneLt] using order
  · simpa only [Nat.ModEq, expMod] using seed
  · simpa only [Nat.ModEq, expMod] using cycle
  · simpa only [Nat.ModEq, Nat.zero_mod] using hit

private theorem row278_valid : validRow ⟨2594828209, 9, 278, 12635, 432471368, 180008256⟩ := by
  unfold validRow
  decide +kernel

/-- A computed progression with a divisor above the parent bound. -/
theorem wideWitness_at_278 {t : ℕ} (start : 278 ≤ t) (step : 12635 ∣ t - 278) :
    wideWitness t :=
  rowWitness row278_valid start step

private theorem row410_valid : validRow ⟨2691878473, 9, 410, 1038189, 2691878472, 901948760⟩ := by
  unfold validRow
  decide +kernel

/-- A computed progression with a divisor above the parent bound. -/
theorem wideWitness_at_410 {t : ℕ} (start : 410 ≤ t) (step : 1038189 ∣ t - 410) :
    wideWitness t :=
  rowWitness row410_valid start step

private theorem row4100_valid : validRow ⟨1168663541, 9, 4100, 8853510, 1168663540, 645184988⟩ := by
  unfold validRow
  decide +kernel

/-- A computed progression with a divisor above the parent bound. -/
theorem wideWitness_at_4100 {t : ℕ} (start : 4100 ≤ t) (step : 8853510 ∣ t - 4100) :
    wideWitness t :=
  rowWitness row4100_valid start step

private theorem row4366_valid : validRow ⟨1459876549, 3, 4366, 1039798, 1459876548, 763517204⟩ := by
  unfold validRow
  decide +kernel

/-- A computed progression with a divisor above the parent bound. -/
theorem wideWitness_at_4366 {t : ℕ} (start : 4366 ≤ t) (step : 1039798 ∣ t - 4366) :
    wideWitness t :=
  rowWitness row4366_valid start step

private theorem row5198_valid : validRow ⟨1490431781, 9, 5198, 1510572, 1490431780, 289975128⟩ := by
  unfold validRow
  decide +kernel

/-- A computed progression with a divisor above the parent bound. -/
theorem wideWitness_at_5198 {t : ℕ} (start : 5198 ≤ t) (step : 1510572 ∣ t - 5198) :
    wideWitness t :=
  rowWitness row5198_valid start step

private theorem row5506_valid : validRow ⟨1247936167, 3, 5506, 2870322, 1247936166, 525211694⟩ := by
  unfold validRow
  decide +kernel

/-- A computed progression with a divisor above the parent bound. -/
theorem wideWitness_at_5506 {t : ℕ} (start : 5506 ≤ t) (step : 2870322 ∣ t - 5506) :
    wideWitness t :=
  rowWitness row5506_valid start step

private theorem row6175_valid : validRow ⟨1089104333, 9, 6175, 15126449, 272276083, 41550187⟩ := by
  unfold validRow
  decide +kernel

/-- A computed progression with a divisor above the parent bound. -/
theorem wideWitness_at_6175 {t : ℕ} (start : 6175 ≤ t) (step : 15126449 ∣ t - 6175) :
    wideWitness t :=
  rowWitness row6175_valid start step

private theorem row7435_valid : validRow ⟨1960461961, 9, 7435, 1356494, 245057745, 7242587⟩ := by
  unfold validRow
  decide +kernel

/-- A computed progression with a divisor above the parent bound. -/
theorem wideWitness_at_7435 {t : ℕ} (start : 7435 ≤ t) (step : 1356494 ∣ t - 7435) :
    wideWitness t :=
  rowWitness row7435_valid start step

/-- A prime divisor found by a search at a single index. -/
private def widePrimeDivisor (t : ℕ) : Prop :=
  ∃ p k : ℕ, 1000000000 ≤ p ∧ p < 2 ^ (3 + 6 * t) ∧ p.Prime ∧
    k ∈ ({1, 3, 7, 9} : Finset ℕ) ∧ p ∣ 10 ^ 2 ^ (3 + 6 * t) + k

/-- Prime divisor hits give periodic witnesses, and each witness excludes primality. -/
def H1 : Prop :=
  ∀ t : ℕ, (widePrimeDivisor t → wideWitness t) ∧
    (wideWitness t →
      ∃ k ∈ ({1, 3, 7, 9} : Finset ℕ), ¬ (10 ^ 2 ^ (3 + 6 * t) + k).Prime)

/-- Finiteness of simultaneous primes that escape both witness searches. -/
def H2 : Prop :=
  Set.Finite {t : ℕ | ¬ oldWitness t ∧ ¬ wideWitness t ∧
    ∀ k ∈ ({1, 3, 7, 9} : Finset ℕ), (10 ^ 2 ^ (3 + 6 * t) + k).Prime}

theorem main : H1 → H2 → OMA.R_mo_214595_R1_H2_R3.H2 := by
  intro hs finite
  refine finite.subset ?_
  intro t ht
  change ¬ oldWitness t ∧
    (∀ k ∈ ({1, 3, 7, 9} : Finset ℕ), (10 ^ 2 ^ (3 + 6 * t) + k).Prime) at ht
  refine ⟨ht.1, ?_, ht.2⟩
  intro witness
  obtain ⟨k, hk, composite⟩ := (hs t).2 witness
  exact composite (ht.2 k hk)

end OMA.R_mo_214595_R1_H2_R3_H2_R1
