import OMAReductions.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @Pampasgras

/-!
# Proof of oeis-a246133.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H3.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H3

Exact base-7 `{0, 1, 2, 3}` digit supercongruence modulo 49:
for every `m : ℕ` with all base-7 digits `≤ 3`,
`(centralBinom m : ZMod 49) = 2 ^ w1 * (-1) ^ (w2 + w3) * (1 + 7 * (6 * w2 + 4 * w3 + s))`,
where `w_k = (digits 7 m).count k` and `s = ∑ i ∈ range (digits 7 m).length, (m / 7^i % 7 % 2) * (m / 7^(i+1) % 7)`.
Reducing `centralBinom m ≡ 2 [MOD 49]` modulo 7 gives `w1 % 3 = 1` and `Even (w2 + w3)`, and
expanding `2 ^ w1 = 2 * (1 + 7) ^ ((w1 - 1) / 3) = 2 * (1 + 7 * ((w1 - 1) / 3))` in `ZMod 49`
yields `7 ∣ (w1 - 1) / 3 + 6 * w2 + 4 * w3 + s`.
-/

open Nat Finset

private lemma cb_seven_mul_mod49 (q : ℕ) :
    (centralBinom (7 * q) : ZMod 49) = (centralBinom q : ZMod 49) := by
  have h := OMA.R_oeis_a246133_R1_H2_R1_H2_R1.cb_pow_modEq_p3 7 (by norm_num) (by decide) 1 q
  rw [pow_one] at h
  exact (ZMod.natCast_eq_natCast_iff _ _ 49).mpr (h.of_dvd (by decide : 49 ∣ 7 ^ 3))

private lemma cb_seven_step1 (q : ℕ) :
    (centralBinom (7 * q + 1) : ZMod 49) =
      2 * (1 + 7 * (q : ZMod 49)) * (centralBinom q : ZMod 49) := by
  have h49 : (49 : ZMod 49) = 0 := by decide
  have hrec : ((7 * q + 1 : ℕ) : ZMod 49) * (centralBinom (7 * q + 1) : ZMod 49) =
      ((2 * (2 * (7 * q) + 1) : ℕ) : ZMod 49) * (centralBinom (7 * q) : ZMod 49) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.succ_mul_centralBinom_succ (7 * q)]
  rw [cb_seven_mul_mod49 q] at hrec
  push_cast at hrec
  linear_combination (1 - 7 * (q : ZMod 49)) * hrec +
    ((q : ZMod 49) ^ 2 * (centralBinom (7 * q + 1) : ZMod 49) -
      4 * (q : ZMod 49) ^ 2 * (centralBinom q : ZMod 49)) * h49

private lemma cb_seven_step2 (q : ℕ) :
    (centralBinom (7 * q + 2) : ZMod 49) =
      (-1 : ZMod 49) * (1 + 7 * 6) * (centralBinom q : ZMod 49) := by
  have h49 : (49 : ZMod 49) = 0 := by decide
  have hrec : ((7 * q + 2 : ℕ) : ZMod 49) * (centralBinom (7 * q + 2) : ZMod 49) =
      ((2 * (2 * (7 * q + 1) + 1) : ℕ) : ZMod 49) * (centralBinom (7 * q + 1) : ZMod 49) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.succ_mul_centralBinom_succ (7 * q + 1)]
  rw [cb_seven_step1 q] at hrec
  push_cast at hrec
  linear_combination (25 - 14 * (q : ZMod 49)) * hrec +
    ((-1 - 3 * (q : ZMod 49) + 2 * (q : ZMod 49) ^ 2) * (centralBinom (7 * q + 2) : ZMod 49) +
      (7 + 68 * (q : ZMod 49) + 160 * (q : ZMod 49) ^ 2 - 112 * (q : ZMod 49) ^ 3) *
        (centralBinom q : ZMod 49)) * h49

private lemma cb_seven_step3 (q : ℕ) :
    (centralBinom (7 * q + 3) : ZMod 49) =
      (-1 : ZMod 49) * (1 + 7 * (4 + (q : ZMod 49))) * (centralBinom q : ZMod 49) := by
  have h49 : (49 : ZMod 49) = 0 := by decide
  have hrec : ((7 * q + 3 : ℕ) : ZMod 49) * (centralBinom (7 * q + 3) : ZMod 49) =
      ((2 * (2 * (7 * q + 2) + 1) : ℕ) : ZMod 49) * (centralBinom (7 * q + 2) : ZMod 49) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.succ_mul_centralBinom_succ (7 * q + 2)]
  rw [cb_seven_step2 q] at hrec
  push_cast at hrec
  linear_combination (33 + 21 * (q : ZMod 49)) * hrec +
    ((-2 - 6 * (q : ZMod 49) - 3 * (q : ZMod 49) ^ 2) * (centralBinom (7 * q + 3) : ZMod 49) +
      (-289 - 995 * (q : ZMod 49) - 516 * (q : ZMod 49) ^ 2) * (centralBinom q : ZMod 49)) * h49

private lemma pow_eight_mod49 (k : ℕ) :
    (8 : ZMod 49) ^ k = 1 + 7 * (k : ZMod 49) := by
  have h49 : (49 : ZMod 49) = 0 := by decide
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    push_cast
    linear_combination (n : ZMod 49) * h49

private lemma seven_mul_mod_eq (q : ℕ) :
    (7 : ZMod 49) * ((q % 7 : ℕ) : ZMod 49) = 7 * (q : ZMod 49) := by
  have h49 : (49 : ZMod 49) = 0 := by decide
  have hdm : 7 * (q / 7) + q % 7 = q := Nat.div_add_mod q 7
  have hc : ((7 * (q / 7) + q % 7 : ℕ) : ZMod 49) = (q : ZMod 49) := by rw [hdm]
  push_cast at hc
  linear_combination 7 * hc - ((q / 7 : ℕ) : ZMod 49) * h49

private lemma cb_base7_mod49 : ∀ m : ℕ, (∀ d ∈ digits 7 m, d ≤ 3) →
    (centralBinom m : ZMod 49) =
      (2 : ZMod 49) ^ ((digits 7 m).count 1) *
        (-1 : ZMod 49) ^ ((digits 7 m).count 2 + (digits 7 m).count 3) *
        (1 + 7 * ((6 * (digits 7 m).count 2 + 4 * (digits 7 m).count 3 +
          ∑ i ∈ range (digits 7 m).length, m / 7 ^ i % 7 % 2 * (m / 7 ^ (i + 1) % 7) : ℕ) : ZMod 49)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hdig
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    set q := m / 7
    set d := m % 7
    have hqlt : q < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm0) (by decide)
    have hmeq : m = 7 * q + d := (Nat.div_add_mod m 7).symm
    have hdigits : digits 7 m = d :: digits 7 q := Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hm0)
    have hd_le : d ≤ 3 := hdig d (by rw [hdigits]; simp)
    have hqdig : ∀ x ∈ digits 7 q, x ≤ 3 := fun x hx => hdig x (by rw [hdigits]; simp [hx])
    have ihq := ih q hqlt hqdig
    have hsum_shift :
        ∑ i ∈ range (digits 7 m).length, m / 7 ^ i % 7 % 2 * (m / 7 ^ (i + 1) % 7) =
          d % 2 * (q % 7) +
            ∑ i ∈ range (digits 7 q).length, q / 7 ^ i % 7 % 2 * (q / 7 ^ (i + 1) % 7) := by
      rw [hdigits, List.length_cons, Finset.sum_range_succ']
      rw [add_comm]
      congr 1
      · simp [q, d]
      · refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : m / 7 ^ (i + 1) = q / 7 ^ i := by
          rw [pow_succ', ← Nat.div_div_eq_div_mul]
        have h2 : m / 7 ^ (i + 1 + 1) = q / 7 ^ (i + 1) := by
          rw [pow_succ', ← Nat.div_div_eq_div_mul]
        rw [h1, h2]
    have h49 : (49 : ZMod 49) = 0 := by decide
    have h7q := seven_mul_mod_eq q
    rw [hsum_shift, hdigits]
    set w1 := (digits 7 q).count 1
    set w2 := (digits 7 q).count 2
    set w3 := (digits 7 q).count 3
    set s := ∑ i ∈ range (digits 7 q).length, q / 7 ^ i % 7 % 2 * (q / 7 ^ (i + 1) % 7)
    set T : ZMod 49 := ((6 * w2 + 4 * w3 + s : ℕ) : ZMod 49)
    set P : ZMod 49 := (2 : ZMod 49) ^ w1 * (-1 : ZMod 49) ^ (w2 + w3)
    have ihq' : (centralBinom q : ZMod 49) = P * (1 + 7 * T) := ihq
    interval_cases d
    · rw [hmeq, add_zero, cb_seven_mul_mod49 q, ihq']
      simp [w1, w2, w3, s, T, P]
    · rw [hmeq, cb_seven_step1 q, ihq']
      simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, beq_iff_eq,
        show (1 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 3 by decide, pow_succ]
      push_cast
      have hT : (6 * (w2 : ZMod 49) + 4 * (w3 : ZMod 49) + (s : ZMod 49)) = T := by
        dsimp only [T]; push_cast; ring
      linear_combination -(2 * P * h7q) + (2 * P * (q : ZMod 49) * T) * h49 - 14 * P * hT
    · rw [hmeq, cb_seven_step2 q, ihq']
      simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, beq_iff_eq,
        show (2 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 3 by decide, pow_add, pow_one, pow_zero, mul_one]
      push_cast
      have hT : (6 * (w2 : ZMod 49) + 4 * (w3 : ZMod 49) + (s : ZMod 49)) = T := by
        dsimp only [T]; push_cast; ring
      have hP : (2 : ZMod 49) ^ w1 * ((-1 : ZMod 49) ^ w2 * (-1 : ZMod 49) * (-1 : ZMod 49) ^ w3) = -P := by
        dsimp only [P]; rw [pow_add]; ring
      change -1 * (1 + 7 * 6) * (P * (1 + 7 * T)) =
        (2 : ZMod 49) ^ w1 * ((-1 : ZMod 49) ^ w2 * -1 * (-1 : ZMod 49) ^ w3) *
          (1 + 7 * (6 * ((w2 : ZMod 49) + 1) + 4 * ((w3 : ZMod 49) + 0) + (0 * ((q % 7 : ℕ) : ZMod 49) + (s : ZMod 49))))
      rw [hP]
      linear_combination (-6 * P * T) * h49 + 7 * P * hT
    · rw [hmeq, cb_seven_step3 q, ihq']
      simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, beq_iff_eq,
        show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ← Nat.add_assoc, pow_succ]
      push_cast
      have hT : (6 * (w2 : ZMod 49) + 4 * (w3 : ZMod 49) + (s : ZMod 49)) = T := by
        dsimp only [T]; push_cast; ring
      linear_combination P * h7q + (-P * (4 + (q : ZMod 49)) * T) * h49 + 7 * P * hT

theorem OMA.solution :
    OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro m hdig hcb
  dsimp only
  set D := digits 7 m
  set w1 := D.count 1
  set w2 := D.count 2
  set w3 := D.count 3
  set s := ∑ i ∈ range D.length, m / 7 ^ i % 7 % 2 * (m / 7 ^ (i + 1) % 7)
  have hcb49 : (centralBinom m : ZMod 49) = 2 := by
    have := (ZMod.natCast_eq_natCast_iff _ _ 49).mpr hcb
    simpa using this
  have hform := cb_base7_mod49 m hdig
  rw [hcb49] at hform
  -- Step 1: reduce modulo 7 to get w1 % 3 = 1 and Even (w2 + w3)
  have hmod7 : (2 : ZMod 7) ^ (w1 % 3) * (-1 : ZMod 7) ^ ((w2 + w3) % 2) = 2 := by
    have hmap := congrArg (ZMod.castHom (by decide : 7 ∣ 49) (ZMod 7)) hform
    simp only [map_mul, map_add, map_pow, map_one, map_neg, map_ofNat, map_natCast,
      show (7 : ZMod 7) = 0 by decide, zero_mul, add_zero, mul_one] at hmap
    have h2pow : (2 : ZMod 7) ^ w1 = (2 : ZMod 7) ^ (w1 % 3) := by
      conv_lhs => rw [← Nat.div_add_mod w1 3, pow_add, pow_mul, show (2 : ZMod 7) ^ 3 = 1 by decide,
        one_pow, one_mul]
    have hm1pow : (-1 : ZMod 7) ^ (w2 + w3) = (-1 : ZMod 7) ^ ((w2 + w3) % 2) := by
      conv_lhs => rw [← Nat.div_add_mod (w2 + w3) 2, pow_add, pow_mul,
        show (-1 : ZMod 7) ^ 2 = 1 by decide, one_pow, one_mul]
    rw [h2pow, hm1pow] at hmap
    exact hmap.symm
  have hw_both : w1 % 3 = 1 ∧ (w2 + w3) % 2 = 0 := by
    have ha : w1 % 3 < 3 := Nat.mod_lt _ (by decide)
    have hb : (w2 + w3) % 2 < 2 := Nat.mod_lt _ (by decide)
    interval_cases h1 : w1 % 3 <;> interval_cases h2 : (w2 + w3) % 2 <;>
      first | exact ⟨rfl, rfl⟩ | exact absurd hmod7 (by decide)
  obtain ⟨hw1_mod, hw23_mod⟩ := hw_both
  have heven : Even (w2 + w3) := Nat.even_iff.mpr hw23_mod
  -- Step 2: deduce 7 ∣ (w1 - 1) / 3 + 6 * w2 + 4 * w3 + s in ZMod 49
  have hdvd7 : 7 ∣ (w1 - 1) / 3 + 6 * w2 + 4 * w3 + s := by
    have h49 : (49 : ZMod 49) = 0 := by decide
    have hw1_eq : w1 = 3 * ((w1 - 1) / 3) + 1 := by omega
    have h2w1 : (2 : ZMod 49) ^ w1 = 2 * (1 + 7 * (((w1 - 1) / 3 : ℕ) : ZMod 49)) := by
      conv_lhs => rw [hw1_eq]
      rw [pow_succ, pow_mul, show (2 : ZMod 49) ^ 3 = 8 by decide, pow_eight_mod49]
      ring
    rw [h2w1, heven.neg_one_pow, mul_one] at hform
    set T : ℕ := (w1 - 1) / 3 + 6 * w2 + 4 * w3 + s
    have h14 : ((14 * T : ℕ) : ZMod 49) = 0 := by
      have hT : (T : ZMod 49) = (((w1 - 1) / 3 : ℕ) : ZMod 49) + ((6 * w2 + 4 * w3 + s : ℕ) : ZMod 49) := by
        simp [T, add_assoc]
      push_cast
      rw [hT]
      linear_combination -hform -
        (2 * (((w1 - 1) / 3 : ℕ) : ZMod 49) * ((6 * w2 + 4 * w3 + s : ℕ) : ZMod 49)) * h49
    have hd49 : 49 ∣ 14 * T := (ZMod.natCast_eq_zero_iff _ 49).mp h14
    have hd7 : 7 ∣ 2 * T := by
      obtain ⟨k, hk⟩ := hd49
      exact ⟨k, by omega⟩
    exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 7 2) hd7)
  exact ⟨hw1_mod, heven, hdvd7⟩
