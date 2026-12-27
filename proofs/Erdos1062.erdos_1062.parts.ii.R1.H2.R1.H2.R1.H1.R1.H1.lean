import OMAReductions.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Proof of OMA.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H1_R1.H1 (Erdős Problem 1062, Part ii)
-- Credit: @wojcik-kacper
-- Proof architecture: Liam Kruer and Jensen Kohlmeyer, hexagon:2611.00774v1 (CC BY 4.0)
-- Lean 4 formalization source: miraleung/formal-conjectures-proofs/erdos-1062 (Apache-2.0)

/-
# Conditional Lower Bound (Lemma 4.2) for Erdős Problem 1062 (Part ii)

Copyright 2025 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Adapted from Erdos1062/Ws43/Erdos1062Lower.lean (lines 36-1843) in
miraleung/formal-conjectures-proofs/erdos-1062 (ported from Lean v4.35.0-rc2 to v4.33.1;
module/public/expose/Elab.async syntax removed; double quotes removed; legacy rw lemmas
updated; upgraded lemma_4_2 to top-window Set.Ioc (n / 8) n; bridged cutoffState and U_val
to the reduction's st and pure Nat.log U formulas).
-/

namespace Erdos1062Lower
/-- A set `A` of positive integers is fork-free if no element divides two distinct
other elements of `A`. -/
def ForkFree (A : Set ℕ) : Prop :=
  ∀ a ∈ A, ({b | b ∈ A \ {a} ∧ a ∣ b} : Set ℕ).Subsingleton

/-- The extremal function from Erdős problem 1062: the largest size of a fork-free subset of
`{1,...,n}`. -/
noncomputable def f (n : ℕ) : ℕ :=
  open scoped Classical in
  Nat.findGreatest (fun k => ∃ A ⊆ Set.Icc 1 n, ForkFree A ∧ A.ncard = k) n

/-- A natural number `s` is a `{2, 3}`-smooth positive integer (`s ∈ ⟨2, 3⟩`). -/
def isSmooth23 (s : ℕ) : Bool :=
  s ≠ 0 && s == 2 ^ s.factorization 2 * 3 ^ s.factorization 3

/-- The parity of `s = 2^a 3^b` is `a % 2` (`false` for even, `true` for odd). -/
def smoothParity (s : ℕ) : Bool :=
  (s.factorization 2 % 2 == 1)

/-- The finite set `W_p(z)` of `{2, 3}`-smooth integers in `(z/6, z]` with parity rule `p`. -/
def W_set (p : Bool) (z : ℚ) : Finset ℕ :=
  if z ≤ 0 then ∅
  else
    (Finset.Icc 1 ⌊z⌋₊).filter fun s =>
      isSmooth23 s = true ∧
        ((smoothParity s = p ∧ z / 4 < s) ∨
         (smoothParity s = !p ∧ z / 6 < s ∧ (s : ℚ) ≤ z / 2))

/-- `h0 z = ⌊log_4 z⌋ + ⌊log_3 z⌋ + 1` for `z ≥ 1`, and `0` for `z < 1`. -/
def h0 (z : ℚ) : ℕ :=
  if z < 1 then 0 else Nat.log 4 ⌊z⌋₊ + Nat.log 3 ⌊z⌋₊ + 1

/-- `h1 z = ⌊log_4 (z/2)⌋ + ⌊log_3 (z/2)⌋ + 2` for `z ≥ 2`, and `0` for `z < 2`. -/
def h1 (z : ℚ) : ℕ :=
  if z < 2 then 0 else Nat.log 4 ⌊z / 2⌋₊ + Nat.log 3 ⌊z / 2⌋₊ + 2

/-- `h_p(z)` dispatching on `p : Bool`. -/
def hp (p : Bool) (z : ℚ) : ℕ :=
  if p then h1 z else h0 z

/-- Predicate for `x ∈ E`. -/
def inE (x : ℚ) : Bool :=
  if x < 1 then false
  else
    let j := Nat.log 4 ⌊x⌋₊
    let b := Nat.log 3 ⌊x⌋₊
    decide (2 * (4 ^ j : ℚ) ≤ x ∧ 2 * (3 ^ b : ℚ) ≤ x)

/-- Predicate for `x ∈ B`. -/
def inB (x : ℚ) : Bool :=
  if x < 10 then false
  else
    let b := Nat.log 3 ⌊x / 10⌋₊
    let j := Nat.log 4 ⌊x⌋₊
    decide (10 * (3 ^ b : ℚ) ≤ x ∧ x < 12 * (3 ^ b : ℚ) ∧
      (4 ^ j : ℚ) ≤ x ∧ x < (5 / 4 : ℚ) * (4 ^ j : ℚ))

/-- Exact two-prime grid bound `R(x)`. -/
def R_val (x : ℚ) : ℕ :=
  if x < 1 then 0
  else 1 + Nat.log 4 ⌊x⌋₊ + Nat.log 3 ⌊x⌋₊ + if inE x then 1 else 0

/-- Exact formula `U(n) = ∑_{1 ≤ m ≤ n, (m, 6) = 1} (R(n/m) - 1_B(n/m))`. -/
def U_val (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun m => Nat.Coprime m 6)).sum fun m =>
    R_val ((n : ℚ) / m) - if inB ((n : ℚ) / m) then 1 else 0

lemma W_set_subset_Ioc (p : Bool) (z : ℚ) :
    ∀ s ∈ W_set p z, z / 6 < (s : ℚ) ∧ (s : ℚ) ≤ z := by
  intro s hs
  rw [W_set] at hs
  split_ifs at hs with hz
  · simp at hs
  · simp only [Finset.mem_filter, Finset.mem_Icc] at hs
    rcases hs with ⟨⟨_, hs_le⟩, _, hcond⟩
    have hz_pos : 0 ≤ z := le_of_not_ge hz
    have hs_z : (s : ℚ) ≤ z := (Nat.le_floor_iff hz_pos).mp hs_le
    refine ⟨?_, hs_z⟩
    rcases hcond with ⟨_, h4⟩ | ⟨_, h6, _⟩
    · linarith
    · exact h6

lemma isSmooth23_iff (s : ℕ) :
    isSmooth23 s = true ↔ s ≠ 0 ∧ s = 2 ^ s.factorization 2 * 3 ^ s.factorization 3 := by
  simp [isSmooth23]

lemma smoothParity_mul_two {s : ℕ} (hs : s ≠ 0) :
    smoothParity (2 * s) = !smoothParity s := by
  simp only [smoothParity, Nat.factorization_mul (by norm_num : 2 ≠ 0) hs,
    Finsupp.coe_add, Pi.add_apply, Nat.Prime.factorization_self Nat.prime_two]
  rcases Nat.mod_two_eq_zero_or_one (s.factorization 2) with h | h <;>
    simp [Nat.add_mod, h]

lemma smoothParity_mul_three {s : ℕ} (hs : s ≠ 0) :
    smoothParity (3 * s) = smoothParity s := by
  have h3 : (3 : ℕ).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  simp only [smoothParity, Nat.factorization_mul (by norm_num : 3 ≠ 0) hs,
    Finsupp.coe_add, Pi.add_apply, h3, zero_add]

lemma smoothParity_mul_four {s : ℕ} (hs : s ≠ 0) :
    smoothParity (4 * s) = smoothParity s := by
  have h4 : (4 : ℕ) = 2 * 2 := rfl
  rw [h4, mul_assoc, smoothParity_mul_two (mul_ne_zero (by norm_num) hs),
    smoothParity_mul_two hs, Bool.not_not]

lemma isSmooth23_not_five_dvd {s : ℕ} (hs : isSmooth23 s = true) : ¬ 5 ∣ s := by
  rw [isSmooth23_iff] at hs
  rcases hs with ⟨_, hfac⟩
  intro hdvd
  rw [hfac] at hdvd
  have h5 : Nat.Prime 5 := by norm_num
  rcases h5.dvd_mul.mp hdvd with h2 | h3
  · exact absurd (h5.dvd_of_dvd_pow h2) (by norm_num)
  · exact absurd (h5.dvd_of_dvd_pow h3) (by norm_num)

lemma W_set_forkFree (p : Bool) (z : ℚ) : ForkFree (W_set p z : Set ℕ) := by
  intro a ha
  rw [Finset.mem_coe] at ha
  have ha_mem := ha
  rw [W_set] at ha_mem
  split_ifs at ha_mem with hz
  · simp at ha_mem
  · simp only [Finset.mem_filter, Finset.mem_Icc] at ha_mem
    rcases ha_mem with ⟨⟨ha_pos, _⟩, _, ha_cond⟩
    have ha_ne : a ≠ 0 := by omega
    have ha_gt6 : z / 6 < (a : ℚ) := (W_set_subset_Ioc p z a ha).1
    rcases ha_cond with ⟨hp_a, ha4⟩ | ⟨hp_a, _, ha2⟩
    · refine Set.subsingleton_of_forall_eq (3 * a) ?_
      rintro b ⟨⟨hb_mem, hb_ne⟩, ⟨k, rfl⟩⟩
      rw [Finset.mem_coe] at hb_mem
      have hb_le : ((a * k : ℕ) : ℚ) ≤ z := (W_set_subset_Ioc p z (a * k) hb_mem).2
      have hk_lt6 : k < 6 := by
        push_cast at hb_le
        have hk_q : (k : ℚ) < 6 := by nlinarith
        exact_mod_cast hk_q
      have hb_sm : isSmooth23 (a * k) = true := by
        rw [W_set, if_neg hz] at hb_mem
        exact (Finset.mem_filter.mp hb_mem).2.1
      have hk_ne5 : k ≠ 5 := by
        rintro rfl
        exact isSmooth23_not_five_dvd hb_sm ⟨a, by ring⟩
      have hk_ge2 : 2 ≤ k := by
        rcases k with _ | _ | k
        · rw [W_set, if_neg hz] at hb_mem
          have := (Finset.mem_filter.mp hb_mem).1; simp at this
        · simp at hb_ne
        · omega
      interval_cases k
      · exfalso
        rw [W_set, if_neg hz] at hb_mem
        have hcond_b := (Finset.mem_filter.mp hb_mem).2.2
        have hpar : smoothParity (a * 2) = !p := by
          rw [mul_comm, smoothParity_mul_two ha_ne, hp_a]
        rcases hcond_b with ⟨hp_b, _⟩ | ⟨_, _, hb2⟩
        · rw [hpar] at hp_b; revert hp_b; cases p <;> decide
        · push_cast at hb2; linarith
      · ring
      · exfalso
        push_cast at hb_le; linarith
      · exact absurd rfl hk_ne5
    · refine Set.subsingleton_of_forall_eq (2 * a) ?_
      rintro b ⟨⟨hb_mem, hb_ne⟩, ⟨k, rfl⟩⟩
      rw [Finset.mem_coe] at hb_mem
      have hb_le : ((a * k : ℕ) : ℚ) ≤ z := (W_set_subset_Ioc p z (a * k) hb_mem).2
      have hk_lt6 : k < 6 := by
        push_cast at hb_le
        have hk_q : (k : ℚ) < 6 := by nlinarith
        exact_mod_cast hk_q
      have hb_sm : isSmooth23 (a * k) = true := by
        rw [W_set, if_neg hz] at hb_mem
        exact (Finset.mem_filter.mp hb_mem).2.1
      have hk_ne5 : k ≠ 5 := by
        rintro rfl
        exact isSmooth23_not_five_dvd hb_sm ⟨a, by ring⟩
      have hk_ge2 : 2 ≤ k := by
        rcases k with _ | _ | k
        · rw [W_set, if_neg hz] at hb_mem
          have := (Finset.mem_filter.mp hb_mem).1; simp at this
        · simp at hb_ne
        · omega
      interval_cases k
      · ring
      · exfalso
        rw [W_set, if_neg hz] at hb_mem
        have hcond_b := (Finset.mem_filter.mp hb_mem).2.2
        have hpar : smoothParity (a * 3) = !p := by
          rw [mul_comm, smoothParity_mul_three ha_ne, hp_a]
        rcases hcond_b with ⟨hp_b, _⟩ | ⟨_, _, hb2⟩
        · rw [hpar] at hp_b; revert hp_b; cases p <;> decide
        · push_cast at hb2; linarith
      · exfalso
        rw [W_set, if_neg hz] at hb_mem
        have hcond_b := (Finset.mem_filter.mp hb_mem).2.2
        have hpar : smoothParity (a * 4) = !p := by
          rw [mul_comm, smoothParity_mul_four ha_ne, hp_a]
        rcases hcond_b with ⟨hp_b, _⟩ | ⟨_, _, hb2⟩
        · rw [hpar] at hp_b; revert hp_b; cases p <;> decide
        · push_cast at hb2; linarith
      · exact absurd rfl hk_ne5

lemma isSmooth23_pow2_pow3 (a b : ℕ) : isSmooth23 (2 ^ a * 3 ^ b) = true := by
  rw [isSmooth23_iff]
  have hne : 2 ^ a * 3 ^ b ≠ 0 := by positivity
  refine ⟨hne, ?_⟩
  have hf2 : (2 ^ a * 3 ^ b).factorization 2 = a := by
    rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.coe_add, Pi.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three]
    simp
  have hf3 : (2 ^ a * 3 ^ b).factorization 3 = b := by
    rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.coe_add, Pi.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three]
    simp
  rw [hf2, hf3]

lemma smoothParity_pow2_pow3 (a b : ℕ) :
    smoothParity (2 ^ a * 3 ^ b) = decide (a % 2 = 1) := by
  have hf2 : (2 ^ a * 3 ^ b).factorization 2 = a := by
    rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.coe_add, Pi.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three]
    simp
  rw [smoothParity, hf2]
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h]

lemma four_pow_mul_three_pow_inj {i1 b1 i2 b2 : ℕ}
    (h : 4 ^ i1 * 3 ^ b1 = 4 ^ i2 * 3 ^ b2) : i1 = i2 ∧ b1 = b2 := by
  have h1 : 4 ^ i1 * 3 ^ b1 = 2 ^ (2 * i1) * 3 ^ b1 := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
  have h2 : 4 ^ i2 * 3 ^ b2 = 2 ^ (2 * i2) * 3 ^ b2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
  rw [h1, h2] at h
  have hf2 : (2 ^ (2 * i1) * 3 ^ b1).factorization 2 = (2 ^ (2 * i2) * 3 ^ b2).factorization 2 :=
    congr_arg (fun x => Nat.factorization x 2) h
  have hf3 : (2 ^ (2 * i1) * 3 ^ b1).factorization 3 = (2 ^ (2 * i2) * 3 ^ b2).factorization 3 :=
    congr_arg (fun x => Nat.factorization x 3) h
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.coe_add, Finsupp.coe_add,
    Pi.add_apply, Pi.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
    Nat.Prime.factorization_pow Nat.prime_three] at hf2 hf3
  have h23 : (2 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  have h32 : (3 : ℕ).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  simp [h23, h32, Nat.Prime.factorization_self Nat.prime_two,
    Nat.Prime.factorization_self Nat.prime_three] at hf2 hf3
  omega

lemma W_set_card (p : Bool) (z : ℚ) : (W_set p z).card = hp p z := by
  cases p
  · -- p = false: h0 z
    simp only [hp, Bool.false_eq_true, ↓reduceIte, h0]
    by_cases hz1 : z < 1
    · rw [if_pos hz1]
      rw [W_set]
      split_ifs with hz0
      · simp
      · have hfl : ⌊z⌋₊ = 0 := Nat.floor_eq_zero.mpr hz1
        simp [hfl]
    · rw [if_neg hz1]
      have hz_ge1 : 1 ≤ z := le_of_not_gt hz1
      have hz_pos : 0 < z := by linarith
      have hz_not_le0 : ¬ z ≤ 0 := not_le.mpr hz_pos
      rw [W_set, if_neg hz_not_le0]
      let hi := (Finset.Icc 1 ⌊z⌋₊).filter fun s =>
        isSmooth23 s = true ∧ smoothParity s = false ∧ z / 4 < s
      let lo := (Finset.Icc 1 ⌊z⌋₊).filter fun s =>
        isSmooth23 s = true ∧ smoothParity s = true ∧ z / 6 < s ∧ (s : ℚ) ≤ z / 2
      have hunion : (Finset.Icc 1 ⌊z⌋₊).filter (fun s =>
          isSmooth23 s = true ∧
            ((smoothParity s = false ∧ z / 4 < s) ∨
             (smoothParity s = !false ∧ z / 6 < s ∧ (s : ℚ) ≤ z / 2))) = hi ∪ lo := by
        ext s
        simp only [hi, lo, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Bool.not_false]
        tauto
      have hdisj : Disjoint hi lo := by
        rw [Finset.disjoint_left]
        intro s hs1 hs2
        simp only [hi, lo, Finset.mem_filter] at hs1 hs2
        rw [hs1.2.2.1] at hs2
        simp at hs2
      rw [hunion, Finset.card_union_of_disjoint hdisj]
      have hhi_card : hi.card = Nat.log 3 ⌊z⌋₊ + 1 := by
        have hbij : (Finset.Icc 0 (Nat.log 3 ⌊z⌋₊)).card = hi.card :=
          Finset.card_bij (fun b _ => 4 ^ Nat.log 4 ⌊z / (3 ^ b : ℚ)⌋₊ * 3 ^ b)
            (by
              intro b hb
              simp only [Finset.mem_Icc, zero_le, true_and] at hb
              have h3_le : 3 ^ b ≤ ⌊z⌋₊ :=
                (Nat.le_log_iff_pow_le (by norm_num) (Nat.floor_pos.mpr hz_ge1).ne').mp hb
              have h3q : (3 ^ b : ℚ) ≤ z := by
                exact_mod_cast (Nat.le_floor_iff hz_pos.le).mp h3_le
              have h3_pos : (0 : ℚ) < 3 ^ b := by positivity
              have hdiv_ge1 : 1 ≤ z / (3 ^ b : ℚ) := (one_le_div h3_pos).mpr h3q
              have hfl_ne : ⌊z / (3 ^ b : ℚ)⌋₊ ≠ 0 := (Nat.floor_pos.mpr hdiv_ge1).ne'
              set i := Nat.log 4 ⌊z / (3 ^ b : ℚ)⌋₊
              have hi_le : 4 ^ i ≤ ⌊z / (3 ^ b : ℚ)⌋₊ := Nat.pow_log_le_self 4 hfl_ne
              have hi_lt : ⌊z / (3 ^ b : ℚ)⌋₊ < 4 ^ (i + 1) :=
                Nat.lt_pow_succ_log_self (by norm_num) _
              have hi_q_le : (4 ^ i : ℚ) ≤ z / (3 ^ b : ℚ) := by
                exact_mod_cast (Nat.le_floor_iff (by positivity)).mp hi_le
              have hi_q_lt : z / (3 ^ b : ℚ) < (4 ^ (i + 1) : ℚ) := by
                exact_mod_cast Nat.lt_of_floor_lt hi_lt
              have hs_le : ((4 ^ i * 3 ^ b : ℕ) : ℚ) ≤ z := by
                push_cast; exact (le_div_iff₀ h3_pos).mp hi_q_le
              have hs_gt : z / 4 < ((4 ^ i * 3 ^ b : ℕ) : ℚ) := by
                push_cast
                have h1 := (div_lt_iff₀ h3_pos).mp hi_q_lt
                have h4p : (4 ^ (i + 1) : ℚ) = 4 * (4 ^ i : ℚ) := pow_succ' 4 i
                nlinarith
              simp only [hi, Finset.mem_filter, Finset.mem_Icc]
              refine ⟨⟨Nat.mul_pos (by positivity) (by positivity),
                (Nat.le_floor_iff hz_pos.le).mpr hs_le⟩, ?_, ?_, hs_gt⟩
              · rw [show 4 ^ i * 3 ^ b = 2 ^ (2 * i) * 3 ^ b by
                  rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]]
                exact isSmooth23_pow2_pow3 (2 * i) b
              · rw [show 4 ^ i * 3 ^ b = 2 ^ (2 * i) * 3 ^ b by
                  rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul], smoothParity_pow2_pow3]
                simp)
            (by
              intro b1 _ b2 _ heq
              exact (four_pow_mul_three_pow_inj heq).2)
            (by
              intro s hs
              simp only [hi, Finset.mem_filter, Finset.mem_Icc] at hs
              rcases hs with ⟨⟨hs_pos, hs_le⟩, hs_sm, hs_par, hs_gt⟩
              rw [isSmooth23_iff] at hs_sm
              rcases hs_sm with ⟨_, hfac⟩
              set a := s.factorization 2
              set b := s.factorization 3
              have ha_even : a % 2 = 0 := by
                simp [smoothParity] at hs_par; omega
              obtain ⟨i, hi_eq⟩ := Nat.dvd_of_mod_eq_zero ha_even
              have hs_eq : s = 4 ^ i * 3 ^ b := by
                rw [hfac, hi_eq, pow_mul, show 2 ^ 2 = 4 by rfl]
              have hs_q_le : (s : ℚ) ≤ z := (Nat.le_floor_iff hz_pos.le).mp hs_le
              have h3_le_s : 3 ^ b ≤ s := by
                rw [hs_eq]; exact Nat.le_mul_of_pos_left _ (by positivity)
              have hb_mem : b ∈ Finset.Icc 0 (Nat.log 3 ⌊z⌋₊) := by
                simp only [Finset.mem_Icc, zero_le, true_and]
                exact (Nat.le_log_iff_pow_le (by norm_num) (Nat.floor_pos.mpr hz_ge1).ne').mpr
                  (h3_le_s.trans hs_le)
              refine ⟨b, hb_mem, ?_⟩
              have h3_pos : (0 : ℚ) < 3 ^ b := by positivity
              have hi_le_q : (4 ^ i : ℚ) ≤ z / (3 ^ b : ℚ) := by
                rw [le_div_iff₀ h3_pos]; rw [hs_eq] at hs_q_le
                push_cast at hs_q_le; exact hs_q_le
              have hi_lt_q : z / (3 ^ b : ℚ) < (4 ^ (i + 1) : ℚ) := by
                rw [div_lt_iff₀ h3_pos]
                rw [hs_eq] at hs_gt; push_cast at hs_gt
                have : (4 ^ (i + 1) : ℚ) = 4 * (4 ^ i : ℚ) := pow_succ' 4 i
                nlinarith
              have hi_eq_log : i = Nat.log 4 ⌊z / (3 ^ b : ℚ)⌋₊ := by
                symm; rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, (Nat.floor_pos.mpr
                  (by exact_mod_cast (one_le_div h3_pos).mpr (by
                    rw [hs_eq] at hs_q_le; push_cast at hs_q_le
                    have : (1 : ℚ) ≤ 4 ^ i := by exact_mod_cast Nat.one_le_pow i 4 (by norm_num)
                    nlinarith))).ne'⟩)]
                exact ⟨(Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast hi_le_q),
                  Nat.floor_lt (by positivity) |>.mpr (by exact_mod_cast hi_lt_q)⟩
              rw [← hi_eq_log, ← hs_eq])
        rw [← hbij]
        simp
      have hlo_card : lo.card = Nat.log 4 ⌊z⌋₊ := by
        have hbij : (Finset.range (Nat.log 4 ⌊z⌋₊)).card = lo.card :=
          Finset.card_bij
            (fun i _ => 2 * 4 ^ i * 3 ^ Nat.log 3 ⌊z / (4 * 4 ^ i : ℚ)⌋₊)
            (by
              intro i hi_mem
              rw [Finset.mem_range] at hi_mem
              have hi1_le : 4 ^ (i + 1) ≤ ⌊z⌋₊ :=
                (Nat.le_log_iff_pow_le (by norm_num) (Nat.floor_pos.mpr hz_ge1).ne').mp hi_mem
              have h4_le : ((4 * 4 ^ i : ℕ) : ℚ) ≤ z := by
                rw [← pow_succ']; exact (Nat.le_floor_iff hz_pos.le).mp hi1_le
              have h4_pos : (0 : ℚ) < 4 * 4 ^ i := by positivity
              have hdiv_ge1 : 1 ≤ z / (4 * 4 ^ i : ℚ) :=
                (one_le_div h4_pos).mpr (by push_cast at h4_le ⊢; exact h4_le)
              have hfl_ne : ⌊z / (4 * 4 ^ i : ℚ)⌋₊ ≠ 0 := (Nat.floor_pos.mpr hdiv_ge1).ne'
              set b := Nat.log 3 ⌊z / (4 * 4 ^ i : ℚ)⌋₊
              have hb_le : 3 ^ b ≤ ⌊z / (4 * 4 ^ i : ℚ)⌋₊ := Nat.pow_log_le_self 3 hfl_ne
              have hb_lt : ⌊z / (4 * 4 ^ i : ℚ)⌋₊ < 3 ^ (b + 1) :=
                Nat.lt_pow_succ_log_self (by norm_num) _
              have hb_q_le : (3 ^ b : ℚ) ≤ z / (4 * 4 ^ i : ℚ) := by
                exact_mod_cast (Nat.le_floor_iff (by positivity)).mp hb_le
              have hb_q_lt : z / (4 * 4 ^ i : ℚ) < (3 ^ (b + 1) : ℚ) := by
                exact_mod_cast Nat.lt_of_floor_lt hb_lt
              have hs_le2 : ((2 * 4 ^ i * 3 ^ b : ℕ) : ℚ) ≤ z / 2 := by
                push_cast
                have := (le_div_iff₀ h4_pos).mp hb_q_le
                nlinarith
              have hs_le : ((2 * 4 ^ i * 3 ^ b : ℕ) : ℚ) ≤ z := by linarith
              have hs_gt6 : z / 6 < ((2 * 4 ^ i * 3 ^ b : ℕ) : ℚ) := by
                push_cast
                have h1 := (div_lt_iff₀ h4_pos).mp hb_q_lt
                have h3s : (3 ^ (b + 1) : ℚ) = 3 * (3 ^ b : ℚ) := pow_succ' 3 b
                nlinarith
              simp only [lo, Finset.mem_filter, Finset.mem_Icc]
              refine ⟨⟨Nat.succ_le_of_lt (by positivity), (Nat.le_floor_iff hz_pos.le).mpr hs_le⟩,
                ?_, ?_, hs_gt6, hs_le2⟩
              · rw [show 2 * 4 ^ i * 3 ^ b = 2 ^ (2 * i + 1) * 3 ^ b by
                  rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, pow_succ']]
                exact isSmooth23_pow2_pow3 (2 * i + 1) b
              · rw [show 2 * 4 ^ i * 3 ^ b = 2 ^ (2 * i + 1) * 3 ^ b by
                  rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, pow_succ'],
                  smoothParity_pow2_pow3]
                simp)
            (by
              intro i1 _ i2 _ heq
              have heq2 : 2 * (4 ^ i1 * 3 ^ Nat.log 3 ⌊z / (4 * 4 ^ i1 : ℚ)⌋₊) =
                  2 * (4 ^ i2 * 3 ^ Nat.log 3 ⌊z / (4 * 4 ^ i2 : ℚ)⌋₊) := by linarith
              exact (four_pow_mul_three_pow_inj (Nat.mul_left_cancel (by norm_num) heq2)).1)
            (by
              intro s hs
              simp only [lo, Finset.mem_filter, Finset.mem_Icc] at hs
              rcases hs with ⟨⟨hs_pos, hs_le⟩, hs_sm, hs_par, hs_gt6, hs_le2⟩
              rw [isSmooth23_iff] at hs_sm
              rcases hs_sm with ⟨_, hfac⟩
              set a := s.factorization 2
              set b := s.factorization 3
              have ha_odd : a % 2 = 1 := by
                simp [smoothParity] at hs_par; exact hs_par
              obtain ⟨i, hi_eq⟩ := Nat.odd_iff.mpr ha_odd
              have hs_eq : s = 2 * 4 ^ i * 3 ^ b := by
                rw [hfac, hi_eq, pow_succ', pow_mul, show 2 ^ 2 = 4 by rfl]
              have h4i_le : 4 ^ (i + 1) ≤ ⌊z⌋₊ := by
                have h2s : 2 * s ≤ ⌊z⌋₊ := (Nat.le_floor_iff hz_pos.le).mpr (by push_cast; linarith)
                have : 4 ^ (i + 1) ≤ 2 * s := by
                  rw [hs_eq, pow_succ']
                  calc 4 * 4 ^ i ≤ 4 * 4 ^ i * 3 ^ b := Nat.le_mul_of_pos_right _ (by positivity)
                    _ = 2 * (2 * 4 ^ i * 3 ^ b) := by ring
                exact this.trans h2s
              have hi_mem : i ∈ Finset.range (Nat.log 4 ⌊z⌋₊) := by
                rw [Finset.mem_range]
                exact (Nat.le_log_iff_pow_le (by norm_num)
                  (Nat.floor_pos.mpr hz_ge1).ne').mpr h4i_le
              refine ⟨i, hi_mem, ?_⟩
              have h4_pos : (0 : ℚ) < 4 * 4 ^ i := by positivity
              have hb_le_q : (3 ^ b : ℚ) ≤ z / (4 * 4 ^ i : ℚ) := by
                rw [le_div_iff₀ h4_pos]; rw [hs_eq] at hs_le2; push_cast at hs_le2; linarith
              have hb_lt_q : z / (4 * 4 ^ i : ℚ) < (3 ^ (b + 1) : ℚ) := by
                rw [div_lt_iff₀ h4_pos]; rw [hs_eq] at hs_gt6; push_cast at hs_gt6
                have h3s : (3 ^ (b + 1) : ℚ) = 3 * (3 ^ b : ℚ) := pow_succ' 3 b
                nlinarith
              have hb_eq_log : b = Nat.log 3 ⌊z / (4 * 4 ^ i : ℚ)⌋₊ := by
                symm; rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, (Nat.floor_pos.mpr
                  (by exact_mod_cast (one_le_div h4_pos).mpr (by
                    rw [hs_eq] at hs_le2; push_cast at hs_le2
                    have : (1 : ℚ) ≤ 3 ^ b := by exact_mod_cast Nat.one_le_pow b 3 (by norm_num)
                    nlinarith))).ne'⟩)]
                exact ⟨(Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast hb_le_q),
                  Nat.floor_lt (by positivity) |>.mpr (by exact_mod_cast hb_lt_q)⟩
              rw [← hb_eq_log, ← hs_eq])
        rw [← hbij]
        simp
      rw [hhi_card, hlo_card]
      omega
  · -- p = true: h1 z
    simp only [hp, ↓reduceIte, h1]
    by_cases hz2 : z < 2
    · rw [if_pos hz2]
      rw [W_set]
      split_ifs with hz0
      · simp
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro s hs
        rw [Finset.mem_Icc] at hs
        have hz_pos : 0 ≤ z := le_of_not_ge hz0
        have hs_le : (s : ℚ) ≤ z := (Nat.le_floor_iff hz_pos).mp hs.2
        rintro ⟨hsm, ⟨hpar, _⟩ | ⟨_, _, hs2⟩⟩
        · have hs_ge2 : 2 ≤ s := by
            by_contra hlt
            have hs1 : s = 1 := by omega
            subst hs1
            simp [smoothParity] at hpar
          have : (2 : ℚ) ≤ s := by exact_mod_cast hs_ge2
          linarith
        · have : (1 : ℚ) ≤ s := by exact_mod_cast hs.1
          linarith
    · rw [if_neg hz2]
      have hz_ge2 : 2 ≤ z := le_of_not_gt hz2
      have hz_pos : 0 < z := by linarith
      have hz_not_le0 : ¬ z ≤ 0 := not_le.mpr hz_pos
      have hz2_ge1 : 1 ≤ z / 2 := by linarith
      have hz2_pos : 0 < z / 2 := by linarith
      rw [W_set, if_neg hz_not_le0]
      let hi := (Finset.Icc 1 ⌊z⌋₊).filter fun s =>
        isSmooth23 s = true ∧ smoothParity s = true ∧ z / 4 < s
      let lo := (Finset.Icc 1 ⌊z⌋₊).filter fun s =>
        isSmooth23 s = true ∧ smoothParity s = false ∧ z / 6 < s ∧ (s : ℚ) ≤ z / 2
      have hunion : (Finset.Icc 1 ⌊z⌋₊).filter (fun s =>
          isSmooth23 s = true ∧
            ((smoothParity s = true ∧ z / 4 < s) ∨
             (smoothParity s = !true ∧ z / 6 < s ∧ (s : ℚ) ≤ z / 2))) = hi ∪ lo := by
        ext s
        simp only [hi, lo, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Bool.not_true]
        tauto
      have hdisj : Disjoint hi lo := by
        rw [Finset.disjoint_left]
        intro s hs1 hs2
        simp only [hi, lo, Finset.mem_filter] at hs1 hs2
        rw [hs1.2.2.1] at hs2
        simp at hs2
      rw [hunion, Finset.card_union_of_disjoint hdisj]
      have hhi_card : hi.card = Nat.log 3 ⌊z / 2⌋₊ + 1 := by
        have hbij : (Finset.Icc 0 (Nat.log 3 ⌊z / 2⌋₊)).card = hi.card :=
          Finset.card_bij
            (fun b _ => 2 * 4 ^ Nat.log 4 ⌊(z / 2) / (3 ^ b : ℚ)⌋₊ * 3 ^ b)
            (by
              intro b hb
              simp only [Finset.mem_Icc, zero_le, true_and] at hb
              have h3_le : 3 ^ b ≤ ⌊z / 2⌋₊ :=
                (Nat.le_log_iff_pow_le (by norm_num) (Nat.floor_pos.mpr hz2_ge1).ne').mp hb
              have h3q : (3 ^ b : ℚ) ≤ z / 2 := by
                exact_mod_cast (Nat.le_floor_iff hz2_pos.le).mp h3_le
              have h3_pos : (0 : ℚ) < 3 ^ b := by positivity
              have hdiv_ge1 : 1 ≤ (z / 2) / (3 ^ b : ℚ) := (one_le_div h3_pos).mpr h3q
              have hfl_ne : ⌊(z / 2) / (3 ^ b : ℚ)⌋₊ ≠ 0 := (Nat.floor_pos.mpr hdiv_ge1).ne'
              set i := Nat.log 4 ⌊(z / 2) / (3 ^ b : ℚ)⌋₊
              have hi_le : 4 ^ i ≤ ⌊(z / 2) / (3 ^ b : ℚ)⌋₊ := Nat.pow_log_le_self 4 hfl_ne
              have hi_lt : ⌊(z / 2) / (3 ^ b : ℚ)⌋₊ < 4 ^ (i + 1) :=
                Nat.lt_pow_succ_log_self (by norm_num) _
              have hi_q_le : (4 ^ i : ℚ) ≤ (z / 2) / (3 ^ b : ℚ) := by
                exact_mod_cast (Nat.le_floor_iff (by positivity)).mp hi_le
              have hi_q_lt : (z / 2) / (3 ^ b : ℚ) < (4 ^ (i + 1) : ℚ) := by
                exact_mod_cast Nat.lt_of_floor_lt hi_lt
              have hs_le : ((2 * 4 ^ i * 3 ^ b : ℕ) : ℚ) ≤ z := by
                push_cast
                have := (le_div_iff₀ h3_pos).mp hi_q_le
                nlinarith
              have hs_gt : z / 4 < ((2 * 4 ^ i * 3 ^ b : ℕ) : ℚ) := by
                push_cast
                have h1 := (div_lt_iff₀ h3_pos).mp hi_q_lt
                have h4s : (4 ^ (i + 1) : ℚ) = 4 * (4 ^ i : ℚ) := pow_succ' 4 i
                nlinarith
              simp only [hi, Finset.mem_filter, Finset.mem_Icc]
              refine ⟨⟨Nat.succ_le_of_lt (by positivity), (Nat.le_floor_iff hz_pos.le).mpr hs_le⟩,
                ?_, ?_, hs_gt⟩
              · rw [show 2 * 4 ^ i * 3 ^ b = 2 ^ (2 * i + 1) * 3 ^ b by
                  rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, pow_succ']]
                exact isSmooth23_pow2_pow3 (2 * i + 1) b
              · rw [show 2 * 4 ^ i * 3 ^ b = 2 ^ (2 * i + 1) * 3 ^ b by
                  rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, pow_succ'],
                  smoothParity_pow2_pow3]
                simp)
            (by
              intro b1 _ b2 _ heq
              have heq2 : 2 * (4 ^ Nat.log 4 ⌊(z / 2) / (3 ^ b1 : ℚ)⌋₊ * 3 ^ b1) =
                  2 * (4 ^ Nat.log 4 ⌊(z / 2) / (3 ^ b2 : ℚ)⌋₊ * 3 ^ b2) := by linarith
              exact (four_pow_mul_three_pow_inj (Nat.mul_left_cancel (by norm_num) heq2)).2)
            (by
              intro s hs
              simp only [hi, Finset.mem_filter, Finset.mem_Icc] at hs
              rcases hs with ⟨⟨hs_pos, hs_le⟩, hs_sm, hs_par, hs_gt⟩
              rw [isSmooth23_iff] at hs_sm
              rcases hs_sm with ⟨_, hfac⟩
              set a := s.factorization 2
              set b := s.factorization 3
              have ha_odd : a % 2 = 1 := by simp [smoothParity] at hs_par; exact hs_par
              obtain ⟨i, hi_eq⟩ := Nat.odd_iff.mpr ha_odd
              have hs_eq : s = 2 * 4 ^ i * 3 ^ b := by
                rw [hfac, hi_eq, pow_succ', pow_mul, show 2 ^ 2 = 4 by rfl]
              have hs_q_le : (s : ℚ) ≤ z := (Nat.le_floor_iff hz_pos.le).mp hs_le
              have h3_le_q : (3 ^ b : ℚ) ≤ z / 2 := by
                rw [hs_eq] at hs_q_le; push_cast at hs_q_le
                have h4i : (1 : ℚ) ≤ 4 ^ i := by exact_mod_cast Nat.one_le_pow i 4 (by norm_num)
                nlinarith
              have hb_mem : b ∈ Finset.Icc 0 (Nat.log 3 ⌊z / 2⌋₊) := by
                simp only [Finset.mem_Icc, zero_le, true_and]
                exact (Nat.le_log_iff_pow_le (by norm_num) (Nat.floor_pos.mpr hz2_ge1).ne').mpr
                  ((Nat.le_floor_iff hz2_pos.le).mpr (by exact_mod_cast h3_le_q))
              refine ⟨b, hb_mem, ?_⟩
              have h3_pos : (0 : ℚ) < 3 ^ b := by positivity
              have hi_le_q : (4 ^ i : ℚ) ≤ (z / 2) / (3 ^ b : ℚ) := by
                rw [le_div_iff₀ h3_pos]; rw [hs_eq] at hs_q_le; push_cast at hs_q_le; nlinarith
              have hi_lt_q : (z / 2) / (3 ^ b : ℚ) < (4 ^ (i + 1) : ℚ) := by
                rw [div_lt_iff₀ h3_pos]; rw [hs_eq] at hs_gt; push_cast at hs_gt
                have : (4 ^ (i + 1) : ℚ) = 4 * (4 ^ i : ℚ) := pow_succ' 4 i
                nlinarith
              have hi_eq_log : i = Nat.log 4 ⌊(z / 2) / (3 ^ b : ℚ)⌋₊ := by
                symm; rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, (Nat.floor_pos.mpr
                  (by exact_mod_cast (one_le_div h3_pos).mpr h3_le_q)).ne'⟩)]
                exact ⟨(Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast hi_le_q),
                  Nat.floor_lt (by positivity) |>.mpr (by exact_mod_cast hi_lt_q)⟩
              rw [← hi_eq_log, ← hs_eq])
        rw [← hbij]
        simp
      have hlo_card : lo.card = Nat.log 4 ⌊z / 2⌋₊ + 1 := by
        have hbij : (Finset.Icc 0 (Nat.log 4 ⌊z / 2⌋₊)).card = lo.card :=
          Finset.card_bij
            (fun i _ => 4 ^ i * 3 ^ Nat.log 3 ⌊(z / 2) / (4 ^ i : ℚ)⌋₊)
            (by
              intro i hi_mem
              simp only [Finset.mem_Icc, zero_le, true_and] at hi_mem
              have h4_le : 4 ^ i ≤ ⌊z / 2⌋₊ :=
                (Nat.le_log_iff_pow_le (by norm_num) (Nat.floor_pos.mpr hz2_ge1).ne').mp hi_mem
              have h4q : (4 ^ i : ℚ) ≤ z / 2 := by
                exact_mod_cast (Nat.le_floor_iff hz2_pos.le).mp h4_le
              have h4_pos : (0 : ℚ) < 4 ^ i := by positivity
              have hdiv_ge1 : 1 ≤ (z / 2) / (4 ^ i : ℚ) := (one_le_div h4_pos).mpr h4q
              have hfl_ne : ⌊(z / 2) / (4 ^ i : ℚ)⌋₊ ≠ 0 := (Nat.floor_pos.mpr hdiv_ge1).ne'
              set b := Nat.log 3 ⌊(z / 2) / (4 ^ i : ℚ)⌋₊
              have hb_le : 3 ^ b ≤ ⌊(z / 2) / (4 ^ i : ℚ)⌋₊ := Nat.pow_log_le_self 3 hfl_ne
              have hb_lt : ⌊(z / 2) / (4 ^ i : ℚ)⌋₊ < 3 ^ (b + 1) :=
                Nat.lt_pow_succ_log_self (by norm_num) _
              have hb_q_le : (3 ^ b : ℚ) ≤ (z / 2) / (4 ^ i : ℚ) := by
                exact_mod_cast (Nat.le_floor_iff (by positivity)).mp hb_le
              have hb_q_lt : (z / 2) / (4 ^ i : ℚ) < (3 ^ (b + 1) : ℚ) := by
                exact_mod_cast Nat.lt_of_floor_lt hb_lt
              have hs_le2 : ((4 ^ i * 3 ^ b : ℕ) : ℚ) ≤ z / 2 := by
                push_cast
                have := (le_div_iff₀ h4_pos).mp hb_q_le
                nlinarith
              have hs_le : ((4 ^ i * 3 ^ b : ℕ) : ℚ) ≤ z := by linarith
              have hs_gt6 : z / 6 < ((4 ^ i * 3 ^ b : ℕ) : ℚ) := by
                push_cast
                have h1 := (div_lt_iff₀ h4_pos).mp hb_q_lt
                have h3s : (3 ^ (b + 1) : ℚ) = 3 * (3 ^ b : ℚ) := pow_succ' 3 b
                nlinarith
              simp only [lo, Finset.mem_filter, Finset.mem_Icc]
              refine ⟨⟨Nat.succ_le_of_lt (by positivity), (Nat.le_floor_iff hz_pos.le).mpr hs_le⟩,
                ?_, ?_, hs_gt6, hs_le2⟩
              · rw [show 4 ^ i * 3 ^ b = 2 ^ (2 * i) * 3 ^ b by
                  rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]]
                exact isSmooth23_pow2_pow3 (2 * i) b
              · rw [show 4 ^ i * 3 ^ b = 2 ^ (2 * i) * 3 ^ b by
                  rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul], smoothParity_pow2_pow3]
                simp)
            (by
              intro i1 _ i2 _ heq
              exact (four_pow_mul_three_pow_inj heq).1)
            (by
              intro s hs
              simp only [lo, Finset.mem_filter, Finset.mem_Icc] at hs
              rcases hs with ⟨⟨hs_pos, hs_le⟩, hs_sm, hs_par, hs_gt6, hs_le2⟩
              rw [isSmooth23_iff] at hs_sm
              rcases hs_sm with ⟨_, hfac⟩
              set a := s.factorization 2
              set b := s.factorization 3
              have ha_even : a % 2 = 0 := by simp [smoothParity] at hs_par; omega
              obtain ⟨i, hi_eq⟩ := Nat.dvd_of_mod_eq_zero ha_even
              have hs_eq : s = 4 ^ i * 3 ^ b := by
                rw [hfac, hi_eq, pow_mul, show 2 ^ 2 = 4 by rfl]
              have h4i_le_q : (4 ^ i : ℚ) ≤ z / 2 := by
                rw [hs_eq] at hs_le2; push_cast at hs_le2
                have h3b : (1 : ℚ) ≤ 3 ^ b := by exact_mod_cast Nat.one_le_pow b 3 (by norm_num)
                nlinarith
              have hi_mem : i ∈ Finset.Icc 0 (Nat.log 4 ⌊z / 2⌋₊) := by
                simp only [Finset.mem_Icc, zero_le, true_and]
                exact (Nat.le_log_iff_pow_le (by norm_num) (Nat.floor_pos.mpr hz2_ge1).ne').mpr
                  ((Nat.le_floor_iff hz2_pos.le).mpr (by exact_mod_cast h4i_le_q))
              refine ⟨i, hi_mem, ?_⟩
              have h4_pos : (0 : ℚ) < 4 ^ i := by positivity
              have hb_le_q : (3 ^ b : ℚ) ≤ (z / 2) / (4 ^ i : ℚ) := by
                rw [le_div_iff₀ h4_pos]; rw [hs_eq] at hs_le2; push_cast at hs_le2; nlinarith
              have hb_lt_q : (z / 2) / (4 ^ i : ℚ) < (3 ^ (b + 1) : ℚ) := by
                rw [div_lt_iff₀ h4_pos]; rw [hs_eq] at hs_gt6; push_cast at hs_gt6
                have h3s : (3 ^ (b + 1) : ℚ) = 3 * (3 ^ b : ℚ) := pow_succ' 3 b
                nlinarith
              have hb_eq_log : b = Nat.log 3 ⌊(z / 2) / (4 ^ i : ℚ)⌋₊ := by
                symm; rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, (Nat.floor_pos.mpr
                  (by exact_mod_cast (one_le_div h4_pos).mpr h4i_le_q)).ne'⟩)]
                exact ⟨(Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast hb_le_q),
                  Nat.floor_lt (by positivity) |>.mpr (by exact_mod_cast hb_lt_q)⟩
              rw [← hb_eq_log, ← hs_eq])
        rw [← hbij]
        simp
      rw [hhi_card, hlo_card]
      omega

lemma R_val_eq_max (z : ℚ) : R_val z = max (h0 z) (h1 z) := by
  by_cases hz1 : z < 1
  · have hz2 : z < 2 := by linarith
    simp [R_val, h0, h1, hz1, hz2]
  · have hz_ge1 : 1 ≤ z := le_of_not_gt hz1
    by_cases hz2 : z < 2
    · have hfl : ⌊z⌋₊ = 1 := by
        rw [Nat.floor_eq_iff (by linarith)]
        norm_num
        exact ⟨hz_ge1, hz2⟩
      have hinE : inE z = false := by
        rw [inE, if_neg hz1]
        simp [hfl]
        linarith
      simp [R_val, h0, h1, hz1, hz2, hfl, hinE]
    · have hz_ge2 : 2 ≤ z := le_of_not_gt hz2
      have hz_pos : 0 < z := by linarith
      have hz2_ge1 : 1 ≤ z / 2 := by linarith
      have hz2_pos : 0 < z / 2 := by linarith
      set j := Nat.log 4 ⌊z⌋₊
      set b := Nat.log 3 ⌊z⌋₊
      set j' := Nat.log 4 ⌊z / 2⌋₊
      set b' := Nat.log 3 ⌊z / 2⌋₊
      have hj_le : (4 ^ j : ℚ) ≤ z := by
        exact_mod_cast (Nat.le_floor_iff hz_pos.le).mp
          (Nat.pow_log_le_self 4 (Nat.floor_pos.mpr hz_ge1).ne')
      have hj_lt : z < (4 ^ (j + 1) : ℚ) := by
        exact_mod_cast Nat.lt_of_floor_lt (Nat.lt_pow_succ_log_self (by norm_num) ⌊z⌋₊)
      have hb_le : (3 ^ b : ℚ) ≤ z := by
        exact_mod_cast (Nat.le_floor_iff hz_pos.le).mp
          (Nat.pow_log_le_self 3 (Nat.floor_pos.mpr hz_ge1).ne')
      have hb_lt : z < (3 ^ (b + 1) : ℚ) := by
        exact_mod_cast Nat.lt_of_floor_lt (Nat.lt_pow_succ_log_self (by norm_num) ⌊z⌋₊)
      have hj'_eq : j' = if 2 * (4 ^ j : ℚ) ≤ z then j else j - 1 := by
        split_ifs with h4
        · rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, (Nat.floor_pos.mpr hz2_ge1).ne'⟩)]
          refine ⟨(Nat.le_floor_iff hz2_pos.le).mpr
              (by exact_mod_cast (by linarith : (4 ^ j : ℚ) ≤ z / 2)),
            Nat.floor_lt hz2_pos.le |>.mpr ?_⟩
          have : (4 ^ (j + 1) : ℚ) = 4 * (4 ^ j : ℚ) := pow_succ' 4 j
          exact_mod_cast (by linarith : z / 2 < (4 ^ (j + 1) : ℚ))
        · have hj_pos : 1 ≤ j := by
            by_contra hj0
            have hjz : j = 0 := by omega
            rw [hjz] at h4; norm_num at h4; linarith
          rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, (Nat.floor_pos.mpr hz2_ge1).ne'⟩)]
          have hpow : (4 ^ j : ℚ) = 4 * (4 ^ (j - 1) : ℚ) := by
            rw [← pow_succ', Nat.sub_add_cancel hj_pos]
          refine ⟨(Nat.le_floor_iff hz2_pos.le).mpr
              (by exact_mod_cast (by linarith : (4 ^ (j - 1) : ℚ) ≤ z / 2)),
            Nat.floor_lt hz2_pos.le |>.mpr ?_⟩
          rw [Nat.sub_add_cancel hj_pos]
          exact_mod_cast (by linarith : z / 2 < (4 ^ j : ℚ))
      have hb'_eq : b' = if 2 * (3 ^ b : ℚ) ≤ z then b else b - 1 := by
        split_ifs with h3
        · rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, (Nat.floor_pos.mpr hz2_ge1).ne'⟩)]
          refine ⟨(Nat.le_floor_iff hz2_pos.le).mpr
              (by exact_mod_cast (by linarith : (3 ^ b : ℚ) ≤ z / 2)),
            Nat.floor_lt hz2_pos.le |>.mpr ?_⟩
          have : (3 ^ (b + 1) : ℚ) = 3 * (3 ^ b : ℚ) := pow_succ' 3 b
          exact_mod_cast (by linarith : z / 2 < (3 ^ (b + 1) : ℚ))
        · have hb_pos : 1 ≤ b := by
            by_contra hb0
            have hbz : b = 0 := by omega
            rw [hbz] at h3; norm_num at h3; linarith
          rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, (Nat.floor_pos.mpr hz2_ge1).ne'⟩)]
          have hpow : (3 ^ b : ℚ) = 3 * (3 ^ (b - 1) : ℚ) := by
            rw [← pow_succ', Nat.sub_add_cancel hb_pos]
          refine ⟨(Nat.le_floor_iff hz2_pos.le).mpr
              (by exact_mod_cast (by linarith : (3 ^ (b - 1) : ℚ) ≤ z / 2)),
            Nat.floor_lt hz2_pos.le |>.mpr ?_⟩
          rw [Nat.sub_add_cancel hb_pos]
          exact_mod_cast (by linarith : z / 2 < (3 ^ b : ℚ))
      rw [R_val, if_neg hz1, h0, if_neg hz1, h1, if_neg hz2, inE, if_neg hz1]
      dsimp only
      by_cases hE : 2 * (4 ^ j : ℚ) ≤ z ∧ 2 * (3 ^ b : ℚ) ≤ z
      · have hj'_val : j' = j := by rw [hj'_eq, if_pos hE.1]
        have hb'_val : b' = b := by rw [hb'_eq, if_pos hE.2]
        simp only [decide_eq_true_eq]
        rw [if_pos hE]
        change 1 + j + b + 1 = max (j + b + 1) (j' + b' + 2)
        rw [hj'_val, hb'_val]
        omega
      · simp only [decide_eq_true_eq]
        rw [if_neg hE]
        change 1 + j + b + 0 = max (j + b + 1) (j' + b' + 2)
        have hj'_le : j' ≤ j := by
          rw [hj'_eq]; split_ifs <;> omega
        have hb'_le : b' ≤ b := by
          rw [hb'_eq]; split_ifs <;> omega
        have h_one : j' < j ∨ b' < b ∨ (j = 0 ∧ b = 0) := by
          by_cases h4 : 2 * (4 ^ j : ℚ) ≤ z
          · by_cases h3 : 2 * (3 ^ b : ℚ) ≤ z
            · exact absurd ⟨h4, h3⟩ hE
            · rw [hb'_eq, if_neg h3]
              have hb_pos : 1 ≤ b := by
                by_contra hb0
                have hbz : b = 0 := by omega
                rw [hbz] at h3; norm_num at h3; linarith
              right; left; omega
          · rw [hj'_eq, if_neg h4]
            have hj_pos : 1 ≤ j := by
              by_contra hj0
              have hjz : j = 0 := by omega
              rw [hjz] at h4; norm_num at h4; linarith
            left; omega
        rcases h_one with hj_lt' | hb_lt' | ⟨hj0, hb0⟩
        · omega
        · omega
        · exact absurd ⟨by simp [hj0]; linarith, by simp [hb0]; linarith⟩ hE

/-
## Section 4.2: Cutoff Recursion and Lemma 4.2
-/

/-- Insert `x` into a strictly increasing list, preserving strict order and uniqueness. -/
def insertSorted (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys
    else if x == y then y :: ys
    else y :: insertSorted x ys

/-- Strictly increasing list of `{4^j : j ≤ k} ∪ {3^b : b ≤ 2*k}`. -/
def jumps0 (k : ℕ) : List ℕ :=
  let l4 := (List.range (k + 1)).map (4 ^ ·)
  let l3 := (List.range (2 * k + 1)).map (3 ^ ·)
  (l4 ++ l3).foldl (fun acc x => insertSorted x acc) []

/-- The level-set interval `[lam, mu)` on which `h_p(z) = k`, or `none` if empty. -/
def levelSet : Bool → ℕ → Option (ℚ × ℚ)
  | false, 0 => some (0, 1)
  | false, k + 1 =>
    let js := jumps0 (k + 1)
    match js[k]?, js[k + 1]? with
    | some lam, some mu => some ((lam : ℚ), (mu : ℚ))
    | _, _ => none
  | true, 0 => some (0, 2)
  | true, 1 => none
  | true, k + 2 =>
    match levelSet false (k + 1) with
    | some (lam, mu) => some (2 * lam, 2 * mu)
    | none => none

/-- Preferred parity `a*(u) mod 2` where `a*(u) = ⌊log_2 u⌋`. -/
def aStarParity (u : ℚ) : Bool :=
  if u < 1 then false else (Nat.log 2 ⌊u⌋₊ % 2 == 1)

/-- Target count `k_ε(u) = R(u) - ε · 1_B(5u)`. -/
def kEps (eps : Bool) (u : ℚ) : ℕ :=
  R_val u - if eps && inB (5 * u) then 1 else 0

lemma floor_div_lt_floor {u c : ℚ} (hu : 1 ≤ u) (hc : 2 ≤ c) :
    ⌊u / c⌋₊ < ⌊u⌋₊ := by
  have hu_pos : 0 ≤ u := by linarith
  have hc_pos : 0 < c := by linarith
  have hfl_pos : 1 ≤ ⌊u⌋₊ := Nat.floor_pos.mpr hu
  rw [Nat.floor_lt (div_nonneg hu_pos hc_pos.le)]
  have hlt : u < (⌊u⌋₊ : ℚ) + 1 := Nat.lt_floor_add_one u
  have hdiv : u / c < ((⌊u⌋₊ : ℚ) + 1) / c := div_lt_div_of_pos_right hlt hc_pos
  have hle : ((⌊u⌋₊ : ℚ) + 1) / c ≤ (⌊u⌋₊ : ℚ) := by
    rw [div_le_iff₀ hc_pos]
    have hfl_q : (1 : ℚ) ≤ (⌊u⌋₊ : ℚ) := by exact_mod_cast hfl_pos
    nlinarith
  linarith

def tryParity (eps : Bool) (u : ℚ) (s5 s7 : Bool × ℚ) (q : Bool) : Option (Bool × ℚ) :=
  match levelSet q (kEps eps u) with
  | some (lam, mu) =>
    let g5 : ℚ := if q == s5.1 then 4 else 6
    let g7 : ℚ := if q == s7.1 then 4 else 6
    let zeta := max (3 / 4 * u) (max lam (max (g5 * s5.2) (g7 * s7.2)))
    if zeta ≤ u ∧ zeta < mu then some (q, zeta) else none
  | none => none

/-- The cutoff recursion `(p_ε(u), z_ε(u))`, returning `none` if it fails. -/
def cutoffState (eps : Bool) (u : ℚ) : Option (Bool × ℚ) :=
  if _hu : u < 1 then some (false, 0)
  else
    let r5 := cutoffState true (u / 5)
    let r7 := cutoffState eps (u / 7)
    match r5, r7 with
    | some s5, some s7 =>
      let pref := aStarParity u
      match tryParity eps u s5 s7 pref with
      | some res => some res
      | none => tryParity eps u s5 s7 (!pref)
    | _, _ => none
termination_by ⌊u⌋₊
decreasing_by
  · exact floor_div_lt_floor (not_lt.mp _hu) (by norm_num)
  · exact floor_div_lt_floor (not_lt.mp _hu) (by norm_num)

lemma insertSorted_mem (x y : ℕ) (l : List ℕ) :
    y ∈ insertSorted x l ↔ y = x ∨ y ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons z zs ih =>
    simp only [insertSorted]
    split_ifs with h1 h2
    · simp [List.mem_cons]
    · have hzx : x = z := eq_of_beq h2
      subst hzx; simp only [List.mem_cons]; tauto
    · simp only [List.mem_cons, ih]; tauto

lemma insertSorted_pairwise (x : ℕ) (l : List ℕ) (hl : l.Pairwise (· < ·)) :
    (insertSorted x l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [insertSorted]
  | cons z zs ih =>
    simp only [insertSorted]
    split_ifs with h1 h2
    · refine List.pairwise_cons.mpr ⟨?_, hl⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact h1
      · exact lt_trans h1 ((List.pairwise_cons.mp hl).1 w hw')
    · exact hl
    · have hzx : z < x := by
        have hne : x ≠ z := fun h => h2 (beq_iff_eq.mpr h)
        omega
      refine List.pairwise_cons.mpr ⟨?_, ih (List.pairwise_cons.mp hl).2⟩
      intro w hw
      rw [insertSorted_mem] at hw
      rcases hw with rfl | hw'
      · exact hzx
      · exact (List.pairwise_cons.mp hl).1 w hw'

lemma foldl_insertSorted_pairwise (l acc : List ℕ) (hacc : acc.Pairwise (· < ·)) :
    (l.foldl (fun a x => insertSorted x a) acc).Pairwise (· < ·) := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons x xs ih => exact ih _ (insertSorted_pairwise x acc hacc)

lemma foldl_insertSorted_mem (l acc : List ℕ) (y : ℕ) :
    y ∈ l.foldl (fun a x => insertSorted x a) acc ↔ y ∈ l ∨ y ∈ acc := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, insertSorted_mem, List.mem_cons]
    tauto

lemma jumps0_pairwise (k : ℕ) : (jumps0 k).Pairwise (· < ·) :=
  foldl_insertSorted_pairwise _ [] List.Pairwise.nil

lemma jumps0_mem (k x : ℕ) :
    x ∈ jumps0 k ↔ (∃ j ≤ k, x = 4 ^ j) ∨ (∃ b ≤ 2 * k, x = 3 ^ b) := by
  simp only [jumps0, foldl_insertSorted_mem, List.mem_append, List.mem_map, List.mem_range,
    List.not_mem_nil, or_false]
  constructor
  · rintro (⟨j, hj, rfl⟩ | ⟨b, hb, rfl⟩)
    · left; exact ⟨j, by omega, rfl⟩
    · right; exact ⟨b, by omega, rfl⟩
  · rintro (⟨j, hj, rfl⟩ | ⟨b, hb, rfl⟩)
    · left; exact ⟨j, by omega, rfl⟩
    · right; exact ⟨b, by omega, rfl⟩

lemma le_of_pairwise_lt_get {l : List ℕ} (hp : l.Pairwise (· < ·))
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hij : i ≤ j) :
    l[i] ≤ l[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.mp hp i j hi hj hlt).le

lemma lt_of_pairwise_lt_get {l : List ℕ} (hp : l.Pairwise (· < ·))
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hij : i < j) :
    l[i] < l[j] :=
  List.pairwise_iff_getElem.mp hp i j hi hj hij

lemma filter_le_length_of_pairwise {l : List ℕ} (hp : l.Pairwise (· < ·)) (M k : ℕ) :
    (l.filter (· ≤ M)).length = k ↔
      (k = 0 ∧ ∀ x ∈ l, M < x) ∨
      (∃ a b, l[k - 1]? = some a ∧ l[k]? = some b ∧ a ≤ M ∧ M < b ∧ 1 ≤ k) ∨
      (k = l.length ∧ ∀ x ∈ l, x ≤ M) := by
  induction l generalizing k with
  | nil =>
    simp only [List.filter_nil, List.length_nil, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true, List.getElem?_nil]
    tauto
  | cons x xs ih =>
    have hxs_p := (List.pairwise_cons.mp hp).2
    have hxs_gt : ∀ y ∈ xs, x < y := (List.pairwise_cons.mp hp).1
    by_cases hx : x ≤ M
    · have hfilt : ((x :: xs).filter (· ≤ M)) = x :: xs.filter (· ≤ M) := by
        simp [hx]
      rw [hfilt, List.length_cons]
      rcases k with _ | k
      · constructor
        · intro h; omega
        · rintro (⟨_, hgt⟩ | ⟨_, _, _, _, _, _, hk⟩ | ⟨hlen, _⟩)
          · exact absurd hx (not_le.mpr (hgt x List.mem_cons_self))
          · omega
          · simp at hlen
      · simp only [Nat.add_right_cancel_iff, ih hxs_p]
        constructor
        · rintro (⟨rfl, hgt⟩ | ⟨a, b, ha, hb, haM, hMb, hk1⟩ | ⟨rfl, hle⟩)
          · rcases xs with _ | ⟨y, ys⟩
            · right; right; simp [hx]
            · right; left
              refine ⟨x, y, rfl, rfl, hx, hgt y List.mem_cons_self, by omega⟩
          · right; left
            have hk_pos : 1 ≤ k := hk1
            have hidx : (k + 1) - 1 = (k - 1) + 1 := by omega
            refine ⟨a, b, ?_, hb, haM, hMb, by omega⟩
            rw [hidx]; exact ha
          · right; right
            refine ⟨rfl, fun y hy => ?_⟩
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact hx
            · exact hle y hy'
        · rintro (⟨h0, _⟩ | ⟨a, b, ha, hb, haM, hMb, _⟩ | ⟨hlen, hle⟩)
          · omega
          · rcases k with _ | k
            · simp only [Nat.zero_add, Nat.sub_self, List.getElem?_cons_zero,
                Option.some.injEq] at ha
              left
              refine ⟨rfl, fun y hy => ?_⟩
              rcases xs with _ | ⟨z, zs⟩
              · simp at hy
              · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
                  Option.some.injEq] at hb
                subst hb
                rcases List.mem_cons.mp hy with rfl | hy'
                · exact hMb
                · exact lt_trans hMb ((List.pairwise_cons.mp hxs_p).1 y hy')
            · right; left
              have hidx : (k + 2) - 1 = k + 1 := by omega
              rw [hidx] at ha
              exact ⟨a, b, ha, hb, haM, hMb, by omega⟩
          · right; right
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            exact ⟨hlen, fun y hy => hle y (List.mem_cons_of_mem _ hy)⟩
    · have hx_gt : M < x := lt_of_not_ge hx
      have hfilt : ((x :: xs).filter (· ≤ M)) = xs.filter (· ≤ M) := by
        simp [hx]
      have h_all : ∀ y ∈ x :: xs, M < y := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hx_gt
        · exact lt_trans hx_gt (hxs_gt y hy')
      have h_zero : (xs.filter (· ≤ M)).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro y hy
        simp only [decide_eq_true_eq, not_le]
        exact h_all y (List.mem_cons_of_mem _ hy)
      rw [hfilt, h_zero]
      constructor
      · rintro rfl; left; exact ⟨rfl, h_all⟩
      · rintro (⟨rfl, _⟩ | ⟨a, b, ha, _, haM, _, hk⟩ | ⟨hlen, hle⟩)
        · rfl
        · by_cases hk1 : k = 1
          · subst hk1
            simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at ha
            subst ha; omega
          · have h1 : 1 ≤ k - 1 := by omega
            have ha_mem : a ∈ xs := by
              have h' : xs[k - 2]? = some a := by
                have hidx : k - 1 = (k - 2) + 1 := by omega
                rw [hidx] at ha; exact ha
              exact List.mem_of_getElem? h'
            have := h_all a (List.mem_cons_of_mem _ ha_mem)
            omega
        · have := hle x List.mem_cons_self
          omega

lemma nodup_length_le_of_subset {l1 l2 : List ℕ} (hn : l1.Nodup)
    (hsub : ∀ x ∈ l1, x ∈ l2) : l1.length ≤ l2.length := by
  rw [← List.toFinset_card_of_nodup hn]
  exact le_trans (Finset.card_le_card fun x hx =>
    List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))) l2.toFinset_card_le

lemma jumps0_length_ge (k : ℕ) : k + 1 ≤ (jumps0 k).length := by
  have hmem : ∀ x ∈ (List.range (k + 1)).map (4 ^ ·), x ∈ jumps0 k := by
    intro x hx
    rw [jumps0_mem]; left
    rw [List.mem_map] at hx
    rcases hx with ⟨j, hj, rfl⟩
    rw [List.mem_range] at hj
    exact ⟨j, by omega, rfl⟩
  have hnodup : ((List.range (k + 1)).map (4 ^ ·)).Nodup := by
    refine List.Nodup.map ?_ List.nodup_range
    intro a b hab
    exact Nat.pow_right_injective (by norm_num : 1 < 4) hab
  have hcard := nodup_length_le_of_subset hnodup hmem
  simpa using hcard

lemma jumps0_get_le_pow4 (k i : ℕ) (hi : i ≤ k) :
    (jumps0 k)[i]'(by have := jumps0_length_ge k; omega) ≤ 4 ^ i := by
  have hlen := jumps0_length_ge k
  have hp := jumps0_pairwise k
  have hsub : ∀ j ≤ i, 4 ^ j ∈ jumps0 k := by
    intro j hj
    rw [jumps0_mem]; left; exact ⟨j, by omega, rfl⟩
  have hcnt : i + 1 ≤ ((jumps0 k).filter (· ≤ 4 ^ i)).length := by
    have hnodup : ((List.range (i + 1)).map (4 ^ ·)).Nodup :=
      List.Nodup.map (fun a b hab => Nat.pow_right_injective (by norm_num : 1 < 4) hab)
        List.nodup_range
    have hmem_f : ∀ x ∈ (List.range (i + 1)).map (4 ^ ·),
        x ∈ (jumps0 k).filter (· ≤ 4 ^ i) := by
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨j, hj, rfl⟩
      rw [List.mem_range] at hj
      rw [List.mem_filter]
      refine ⟨hsub j (by omega), ?_⟩
      simp only [decide_eq_true_eq]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hcard := nodup_length_le_of_subset hnodup hmem_f
    simpa using hcard
  set m := ((jumps0 k).filter (· ≤ 4 ^ i)).length
  have h_all := (filter_le_length_of_pairwise hp (4 ^ i) m).mp rfl
  rcases h_all with ⟨hm0, _⟩ | ⟨a, b, ha, _, haM, _, _⟩ | ⟨hm_len, hle⟩
  · omega
  · have hm_ge : i ≤ m - 1 := by omega
    have hidx : m - 1 < (jumps0 k).length := (List.getElem?_eq_some_iff.mp ha).1
    have ha_eq : (jumps0 k)[m - 1]'hidx = a := (List.getElem?_eq_some_iff.mp ha).2
    have hle_get := le_of_pairwise_lt_get hp (by omega) hidx hm_ge
    omega
  · exact hle _ (List.getElem_mem _)

lemma levelSet_false_iff (z : ℚ) (hz0 : 0 ≤ z) (k : ℕ) :
    h0 z = k ↔ ∃ lam mu, levelSet false k = some (lam, mu) ∧ lam ≤ z ∧ z < mu := by
  rcases k with _ | k
  · simp only [levelSet, Option.some.injEq, Prod.mk.injEq]
    rw [h0]
    split_ifs with hz
    · exact ⟨fun _ => ⟨0, 1, ⟨rfl, rfl⟩, hz0, hz⟩, fun _ => rfl⟩
    · simp only [false_iff, not_exists, not_and, not_lt]
      intro lam mu hlm _; rcases hlm with ⟨rfl, rfl⟩; exact le_of_not_gt hz
  · have hlen := jumps0_length_ge (k + 1)
    have hlen_gt : k + 1 < (jumps0 (k + 1)).length := by omega
    have hk_lt : k < (jumps0 (k + 1)).length := by omega
    set js := jumps0 (k + 1)
    have hget_k : (jumps0 (k + 1))[k]? = some js[k] := List.getElem?_eq_getElem hk_lt
    have hget_k1 : (jumps0 (k + 1))[k + 1]? = some js[k + 1] := List.getElem?_eq_getElem hlen_gt
    rw [levelSet, hget_k, hget_k1]
    dsimp only
    have hk_ge1 : (1 : ℚ) ≤ (js[k] : ℚ) := by
      have h0_lt : 0 < js.length := lt_of_lt_of_le (Nat.zero_lt_succ _) hlen
      have hk0 := le_of_pairwise_lt_get (jumps0_pairwise (k + 1)) h0_lt hk_lt (Nat.zero_le k)
      have h1_pos : 1 ≤ js[0]'h0_lt := by
        have hpos : ∀ x ∈ js, 1 ≤ x := by
          intro x hx; rw [jumps0_mem] at hx
          rcases hx with ⟨j, _, rfl⟩ | ⟨b, _, rfl⟩
          · exact Nat.one_le_pow _ _ (by norm_num)
          · exact Nat.one_le_pow _ _ (by norm_num)
        exact hpos _ (List.getElem_mem _)
      exact_mod_cast le_trans h1_pos hk0
    have hmu_le : js[k + 1] ≤ 4 ^ (k + 1) := jumps0_get_le_pow4 (k + 1) (k + 1) le_rfl
    constructor
    · intro hh
      rw [h0] at hh
      by_cases hz : z < 1
      · rw [if_pos hz] at hh; omega
      · rw [if_neg hz] at hh
        have hz_ge1 : 1 ≤ z := le_of_not_gt hz
        have hfl_pos : 0 < ⌊z⌋₊ := Nat.floor_pos.mpr hz_ge1
        set j := Nat.log 4 ⌊z⌋₊
        set b := Nat.log 3 ⌊z⌋₊
        have hj_eq : j + b = k := by
          have hh' : Nat.log 4 ⌊z⌋₊ + Nat.log 3 ⌊z⌋₊ + 1 = k + 1 := hh
          omega
        have hj_le_k : j ≤ k := by omega
        have hb_le_k : b ≤ 2 * (k + 1) := by omega
        have hfilt_len : (js.filter (· ≤ ⌊z⌋₊)).length = k + 1 := by
          have hset : ∀ x, x ∈ js.filter (· ≤ ⌊z⌋₊) ↔
              x ∈ (List.range (j + 1)).map (4 ^ ·) ++
                  ((List.range b).map (fun c => 3 ^ (c + 1))) := by
            intro x
            change x ∈ (jumps0 (k + 1)).filter (· ≤ ⌊z⌋₊) ↔ _
            simp only [List.mem_filter, decide_eq_true_eq, List.mem_append, List.mem_map,
              List.mem_range, jumps0_mem]
            constructor
            · rintro ⟨(⟨i, _, rfl⟩ | ⟨c, _, rfl⟩), hx_le⟩
              · left
                have hi_le : i ≤ j :=
                  (Nat.le_log_iff_pow_le (by norm_num) hfl_pos.ne').mpr hx_le
                exact ⟨i, by omega, rfl⟩
              · rcases c with _ | c
                · left; exact ⟨0, by omega, by norm_num⟩
                · right
                  have hc_le : c + 1 ≤ b :=
                    (Nat.le_log_iff_pow_le (by norm_num) hfl_pos.ne').mpr hx_le
                  exact ⟨c, by omega, rfl⟩
            · rintro (⟨i, hi, rfl⟩ | ⟨c, hc, rfl⟩)
              · refine ⟨Or.inl ⟨i, by omega, rfl⟩, ?_⟩
                exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega))
                  (Nat.pow_log_le_self 4 hfl_pos.ne')
              · refine ⟨Or.inr ⟨c + 1, by omega, rfl⟩, ?_⟩
                exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega))
                  (Nat.pow_log_le_self 3 hfl_pos.ne')
          have hnd1 : (js.filter (· ≤ ⌊z⌋₊)).Nodup :=
            List.Nodup.filter _ (jumps0_pairwise (k + 1)).nodup
          have hnd2 : ((List.range (j + 1)).map (4 ^ ·) ++
              (List.range b).map (fun c => 3 ^ (c + 1))).Nodup := by
            refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
            · exact List.Nodup.map
                (fun x y h => Nat.pow_right_injective (by norm_num : 1 < 4) h) List.nodup_range
            · exact List.Nodup.map
                (fun x y h => by
                  have := Nat.pow_right_injective (by norm_num : 1 < 3) h; omega)
                List.nodup_range
            · intro x hx1 y hy2 hxy
              subst hxy
              rw [List.mem_map] at hx1 hy2
              rcases hx1 with ⟨i, hi, rfl⟩
              rcases hy2 with ⟨c, hc, hpow⟩
              rcases i with _ | i
              · have : (3 : ℕ) ^ (c + 1) ≥ 3 := Nat.le_self_pow (by omega) 3
                omega
              · have h2 : 2 ∣ 4 ^ (i + 1) := ⟨2 * 4 ^ i, by ring⟩
                rw [← hpow] at h2
                have h23 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
                norm_num at h23
          have hperm := List.perm_of_nodup_nodup_toFinset_eq hnd1 hnd2
            (Finset.ext fun x => by simpa only [List.mem_toFinset] using hset x)
          rw [hperm.length_eq, List.length_append, List.length_map, List.length_map,
            List.length_range, List.length_range]
          omega
        rcases (filter_le_length_of_pairwise (jumps0_pairwise (k + 1)) ⌊z⌋₊ (k + 1)).mp
            hfilt_len with ⟨h0', _⟩ | ⟨a, b', ha, hb', haM, hMb, _⟩ | ⟨hlen', _⟩
        · omega
        · simp only [Nat.add_sub_cancel] at ha
          rw [hget_k, Option.some.injEq] at ha
          rw [hget_k1, Option.some.injEq] at hb'
          subst ha; subst hb'
          exact ⟨(js[k] : ℚ), (js[k + 1] : ℚ), rfl,
            (Nat.le_floor_iff (by linarith)).mp haM, (Nat.floor_lt (by linarith)).mp hMb⟩
        · have hne_len : (jumps0 (k + 1)).length ≥ k + 2 := jumps0_length_ge (k + 1)
          omega
    · rintro ⟨lam, mu, hlm, hlam, hmu⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hlm
      rcases hlm with ⟨rfl, rfl⟩
      have hz_ge1 : 1 ≤ z := le_trans hk_ge1 hlam
      have hfl_pos : 0 < ⌊z⌋₊ := Nat.floor_pos.mpr hz_ge1
      have hfl_lt_mu : ⌊z⌋₊ < js[k + 1] := (Nat.floor_lt (by linarith)).mpr hmu
      have hfl_lt_pow4 : ⌊z⌋₊ < 4 ^ (k + 1) := lt_of_lt_of_le hfl_lt_mu hmu_le
      have hk_le_fl : js[k] ≤ ⌊z⌋₊ := (Nat.le_floor_iff (by linarith)).mpr hlam
      have hfilt_len : (js.filter (· ≤ ⌊z⌋₊)).length = k + 1 := by
        rw [filter_le_length_of_pairwise (jumps0_pairwise (k + 1)) ⌊z⌋₊]
        right; left
        exact ⟨js[k], js[k + 1], hget_k, hget_k1, hk_le_fl, hfl_lt_mu, by omega⟩
      set j := Nat.log 4 ⌊z⌋₊
      set b := Nat.log 3 ⌊z⌋₊
      have hj_le : j ≤ k := by
        have := Nat.log_lt_of_lt_pow hfl_pos.ne' hfl_lt_pow4
        omega
      have hb_le : b ≤ 2 * (k + 1) := by
        have hlt_pow3 : ⌊z⌋₊ < 3 ^ (2 * (k + 1) + 1) := by
          have h4_le_9 : 4 ^ (k + 1) ≤ 9 ^ (k + 1) := Nat.pow_le_pow_left (by norm_num) _
          have h9 : (9 : ℕ) ^ (k + 1) = 3 ^ (2 * (k + 1)) := by
            rw [show (9 : ℕ) = 3 ^ 2 from rfl, ← pow_mul]
          have h3 : 3 ^ (2 * (k + 1)) ≤ 3 ^ (2 * (k + 1) + 1) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have := Nat.log_lt_of_lt_pow hfl_pos.ne' hlt_pow3
        omega
      have hset : ∀ x, x ∈ js.filter (· ≤ ⌊z⌋₊) ↔
          x ∈ (List.range (j + 1)).map (4 ^ ·) ++
              ((List.range b).map (fun c => 3 ^ (c + 1))) := by
        intro x
        change x ∈ (jumps0 (k + 1)).filter (· ≤ ⌊z⌋₊) ↔ _
        simp only [List.mem_filter, decide_eq_true_eq, List.mem_append, List.mem_map,
          List.mem_range, jumps0_mem]
        constructor
        · rintro ⟨(⟨i, _, rfl⟩ | ⟨c, _, rfl⟩), hx_le⟩
          · left
            have hi_le : i ≤ j := (Nat.le_log_iff_pow_le (by norm_num) hfl_pos.ne').mpr hx_le
            exact ⟨i, by omega, rfl⟩
          · rcases c with _ | c
            · left; exact ⟨0, by omega, by norm_num⟩
            · right
              have hc_le : c + 1 ≤ b :=
                (Nat.le_log_iff_pow_le (by norm_num) hfl_pos.ne').mpr hx_le
              exact ⟨c, by omega, rfl⟩
        · rintro (⟨i, hi, rfl⟩ | ⟨c, hc, rfl⟩)
          · refine ⟨Or.inl ⟨i, by omega, rfl⟩, ?_⟩
            exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega))
              (Nat.pow_log_le_self 4 hfl_pos.ne')
          · refine ⟨Or.inr ⟨c + 1, by omega, rfl⟩, ?_⟩
            exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega))
              (Nat.pow_log_le_self 3 hfl_pos.ne')
      have hnd1 : (js.filter (· ≤ ⌊z⌋₊)).Nodup :=
        List.Nodup.filter _ (jumps0_pairwise (k + 1)).nodup
      have hnd2 : ((List.range (j + 1)).map (4 ^ ·) ++
          (List.range b).map (fun c => 3 ^ (c + 1))).Nodup := by
        refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
        · exact List.Nodup.map
            (fun x y h => Nat.pow_right_injective (by norm_num : 1 < 4) h) List.nodup_range
        · exact List.Nodup.map
            (fun x y h => by
              have := Nat.pow_right_injective (by norm_num : 1 < 3) h; omega)
            List.nodup_range
        · intro x hx1 y hy2 hxy
          subst hxy
          rw [List.mem_map] at hx1 hy2
          rcases hx1 with ⟨i, hi, rfl⟩
          rcases hy2 with ⟨c, hc, hpow⟩
          rcases i with _ | i
          · have : (3 : ℕ) ^ (c + 1) ≥ 3 := Nat.le_self_pow (by omega) 3
            omega
          · have h2 : 2 ∣ 4 ^ (i + 1) := ⟨2 * 4 ^ i, by ring⟩
            rw [← hpow] at h2
            have h23 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
            norm_num at h23
      have hperm := List.perm_of_nodup_nodup_toFinset_eq hnd1 hnd2
        (Finset.ext fun x => by simpa only [List.mem_toFinset] using hset x)
      rw [hperm.length_eq, List.length_append, List.length_map, List.length_map,
        List.length_range, List.length_range] at hfilt_len
      rw [h0, if_neg (not_lt.mpr hz_ge1)]
      omega

lemma h1_eq_h0_div2 (z : ℚ) :
    h1 z = if z < 2 then 0 else h0 (z / 2) + 1 := by
  rw [h1]
  split_ifs with hz
  · rfl
  · have hz2 : ¬ z / 2 < 1 := by linarith
    rw [h0, if_neg hz2]

lemma levelSet_true_iff (z : ℚ) (hz0 : 0 ≤ z) (k : ℕ) :
    h1 z = k ↔ ∃ lam mu, levelSet true k = some (lam, mu) ∧ lam ≤ z ∧ z < mu := by
  rcases k with _ | _ | k
  · simp only [levelSet, Option.some.injEq, Prod.mk.injEq]
    rw [h1_eq_h0_div2]
    split_ifs with hz
    · exact ⟨fun _ => ⟨0, 2, ⟨rfl, rfl⟩, hz0, hz⟩, fun _ => rfl⟩
    · simp only [false_iff, not_exists, not_and, not_lt]
      intro lam mu hlm _; rcases hlm with ⟨rfl, rfl⟩; exact le_of_not_gt hz
  · simp only [levelSet, reduceCtorEq, false_and, exists_false, iff_false]
    rw [h1_eq_h0_div2]
    by_cases hz : z < 2
    · rw [if_pos hz]; omega
    · rw [if_neg hz]
      have hz2 : ¬ z / 2 < 1 := by linarith
      intro h_eq
      rw [h0, if_neg hz2] at h_eq
      omega
  · rw [h1_eq_h0_div2]
    split_ifs with hz
    · simp only [false_iff, not_exists, not_and, not_lt]
      intro lam mu hls hlam
      rw [levelSet] at hls
      cases h0ls : levelSet false (k + 1) with
      | none => rw [h0ls] at hls; simp at hls
      | some p =>
        rw [h0ls] at hls
        simp only [Option.some.injEq, Prod.mk.injEq] at hls
        rcases hls with ⟨rfl, rfl⟩
        have hlam0 : 1 ≤ p.1 := by
          have hlen := jumps0_length_ge (k + 1)
          have hk_lt : k < (jumps0 (k + 1)).length := by omega
          have hlen_gt : k + 1 < (jumps0 (k + 1)).length := by omega
          rw [levelSet] at h0ls
          simp only [List.getElem?_eq_getElem hk_lt, List.getElem?_eq_getElem hlen_gt,
            Option.some.injEq] at h0ls
          subst h0ls
          have hmem : (jumps0 (k + 1))[k] ∈ jumps0 (k + 1) := List.getElem_mem _
          rw [jumps0_mem] at hmem
          have h1 : 1 ≤ (jumps0 (k + 1))[k] := by
            rcases hmem with ⟨j, _, hj⟩ | ⟨b, _, hb⟩
            · rw [hj]; exact Nat.one_le_pow _ _ (by norm_num)
            · rw [hb]; exact Nat.one_le_pow _ _ (by norm_num)
          change (1 : ℚ) ≤ ((jumps0 (k + 1))[k] : ℚ)
          exact_mod_cast h1
        linarith
    · simp only [Nat.add_right_cancel_iff]
      rw [levelSet_false_iff (z / 2) (by linarith) (k + 1)]
      constructor
      · rintro ⟨lam, mu, hls, hlam, hmu⟩
        refine ⟨2 * lam, 2 * mu, ?_, by linarith, by linarith⟩
        rw [levelSet, hls]
      · rintro ⟨lam, mu, hls, hlam, hmu⟩
        rw [levelSet] at hls
        cases h0ls : levelSet false (k + 1) with
        | none => rw [h0ls] at hls; simp at hls
        | some p =>
          rw [h0ls] at hls
          simp only [Option.some.injEq, Prod.mk.injEq] at hls
          rcases hls with ⟨rfl, rfl⟩
          rcases p with ⟨p1, p2⟩
          exact ⟨p1, p2, rfl, by linarith, by linarith⟩

lemma levelSet_iff (p : Bool) (z : ℚ) (hz0 : 0 ≤ z) (k : ℕ) :
    hp p z = k ↔ ∃ lam mu, levelSet p k = some (lam, mu) ∧ lam ≤ z ∧ z < mu := by
  cases p
  · exact levelSet_false_iff z hz0 k
  · exact levelSet_true_iff z hz0 k

lemma levelSet_nonneg (p : Bool) (k : ℕ) (lam mu : ℚ) (h : levelSet p k = some (lam, mu)) :
    0 ≤ lam := by
  cases p
  · rcases k with _ | k
    · simp only [levelSet, Option.some.injEq, Prod.mk.injEq] at h; linarith [h.1]
    · have hlen := jumps0_length_ge (k + 1)
      have hk_lt : k < (jumps0 (k + 1)).length := by omega
      have hlen_gt : k + 1 < (jumps0 (k + 1)).length := by omega
      rw [levelSet, List.getElem?_eq_getElem hk_lt, List.getElem?_eq_getElem hlen_gt] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]; exact Nat.cast_nonneg _
  · rcases k with _ | _ | k
    · simp only [levelSet, Option.some.injEq, Prod.mk.injEq] at h; linarith [h.1]
    · simp [levelSet] at h
    · rw [levelSet] at h
      cases h0ls : levelSet false (k + 1) with
      | none => rw [h0ls] at h; simp at h
      | some p0 =>
        rw [h0ls] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        have hlen := jumps0_length_ge (k + 1)
        have hk_lt : k < (jumps0 (k + 1)).length := by omega
        have hlen_gt : k + 1 < (jumps0 (k + 1)).length := by omega
        rw [levelSet, List.getElem?_eq_getElem hk_lt, List.getElem?_eq_getElem hlen_gt] at h0ls
        simp only [Option.some.injEq] at h0ls
        subst h0ls; rw [← h.1]; positivity

lemma tryParity_spec {eps : Bool} {u : ℚ} {s5 s7 : Bool × ℚ} {q p : Bool} {z : ℚ}
    (h : tryParity eps u s5 s7 q = some (p, z)) :
    p = q ∧ (3 / 4 * u ≤ z ∧ z ≤ u) ∧ hp p z = kEps eps u ∧
      (if p == s5.1 then (4 : ℚ) else 6) * s5.2 ≤ z ∧
      (if p == s7.1 then (4 : ℚ) else 6) * s7.2 ≤ z := by
  rw [tryParity] at h
  cases hls : levelSet q (kEps eps u) with
  | none => rw [hls] at h; simp at h
  | some lm =>
    rw [hls] at h
    dsimp only at h
    set zeta := max (3 / 4 * u) (max lm.1 (max
        ((if q == s5.1 then (4 : ℚ) else 6) * s5.2)
        ((if q == s7.1 then (4 : ℚ) else 6) * s7.2)))
    by_cases hcond : zeta ≤ u ∧ zeta < lm.2
    · rw [if_pos hcond] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hlam_le : lm.1 ≤ zeta := le_trans (le_max_left _ _) (le_max_right _ _)
      have hz0 : 0 ≤ zeta := by
        have hlm0 : 0 ≤ lm.1 := levelSet_nonneg q (kEps eps u) lm.1 lm.2 hls
        linarith
      refine ⟨rfl, ⟨le_max_left _ _, hcond.1⟩, ?_, ?_, ?_⟩
      · exact (levelSet_iff q _ hz0 (kEps eps u)).mpr ⟨lm.1, lm.2, hls, hlam_le, hcond.2⟩
      · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    · rw [if_neg hcond] at h
      simp at h

lemma cutoffState_spec {eps : Bool} {u : ℚ} (hu : 1 ≤ u) {p : Bool} {z : ℚ}
    (h : cutoffState eps u = some (p, z)) :
    (3 / 4 * u ≤ z ∧ z ≤ u) ∧ hp p z = kEps eps u ∧
      (∀ p5 z5, cutoffState true (u / 5) = some (p5, z5) →
        (if p == p5 then (4 : ℚ) else 6) * z5 ≤ z) ∧
      (∀ p7 z7, cutoffState eps (u / 7) = some (p7, z7) →
        (if p == p7 then (4 : ℚ) else 6) * z7 ≤ z) := by
  rw [cutoffState] at h
  rw [dif_neg (not_lt.mpr hu)] at h
  dsimp only at h
  cases h5 : cutoffState true (u / 5) with
  | none => rw [h5] at h; simp at h
  | some s5 =>
    cases h7 : cutoffState eps (u / 7) with
    | none => rw [h5, h7] at h; simp at h
    | some s7 =>
      rw [h5, h7] at h
      dsimp only at h
      have hspec : ∃ q, tryParity eps u s5 s7 q = some (p, z) := by
        cases hp1 : tryParity eps u s5 s7 (aStarParity u) with
        | some res =>
          rw [hp1] at h
          exact ⟨aStarParity u, by rw [← Option.some.inj h, hp1]⟩
        | none =>
          rw [hp1] at h
          exact ⟨!aStarParity u, h⟩
      rcases hspec with ⟨q, htry⟩
      rcases tryParity_spec htry with ⟨_, hz_u, hk, hz5, hz7⟩
      refine ⟨hz_u, hk, ?_, ?_⟩
      · intro p5 z5 hs5
        have hs5_eq : s5 = (p5, z5) := Option.some.inj hs5
        rw [hs5_eq] at hz5; exact hz5
      · intro p7 z7 hs7
        have hs7_eq : s7 = (p7, z7) := Option.some.inj hs7
        rw [hs7_eq] at hz7; exact hz7

lemma coprime_smooth23 {m s : ℕ} (hm : Nat.Coprime m 6) (hs : isSmooth23 s = true) :
    Nat.Coprime m s := by
  rw [isSmooth23_iff] at hs
  rcases hs with ⟨_, hfac⟩
  rw [hfac]
  have hm2 : Nat.Coprime m 2 := hm.coprime_dvd_right (by norm_num)
  have hm3 : Nat.Coprime m 3 := hm.coprime_dvd_right (by norm_num)
  exact (hm2.pow_right _).mul_right (hm3.pow_right _)

lemma smooth23_mul {a b : ℕ} (ha : isSmooth23 a = true) (hb : isSmooth23 b = true) :
    isSmooth23 (a * b) = true := by
  rw [isSmooth23_iff] at ha hb ⊢
  rcases ha with ⟨ha0, hfa⟩
  rcases hb with ⟨hb0, hfb⟩
  refine ⟨mul_ne_zero ha0 hb0, ?_⟩
  simp only [Nat.factorization_mul ha0 hb0, Finsupp.coe_add, Pi.add_apply, pow_add]
  conv_lhs => rw [hfa, hfb]
  ring

lemma smooth23_2 : isSmooth23 2 = true := by simpa using isSmooth23_pow2_pow3 1 0
lemma smooth23_3 : isSmooth23 3 = true := by simpa using isSmooth23_pow2_pow3 0 1
lemma smooth23_4 : isSmooth23 4 = true := by simpa using isSmooth23_pow2_pow3 2 0
lemma smooth23_6 : isSmooth23 6 = true := by simpa using isSmooth23_pow2_pow3 1 1

lemma factor_coprime6_eq {m1 m2 s1 s2 : ℕ}
    (hm1 : Nat.Coprime m1 6) (hm2 : Nat.Coprime m2 6)
    (hs1 : isSmooth23 s1 = true) (hs2 : isSmooth23 s2 = true)
    (heq : m1 * s1 = m2 * s2) : m1 = m2 ∧ s1 = s2 := by
  have hc12 : Nat.Coprime m1 s2 := coprime_smooth23 hm1 hs2
  have hc21 : Nat.Coprime m2 s1 := coprime_smooth23 hm2 hs1
  have hd1 : m1 ∣ m2 := hc12.dvd_of_dvd_mul_right ⟨s1, heq.symm⟩
  have hd2 : m2 ∣ m1 := hc21.dvd_of_dvd_mul_right ⟨s2, heq⟩
  have hm : m1 = m2 := Nat.dvd_antisymm hd1 hd2
  refine ⟨hm, ?_⟩
  subst hm
  have hm1_pos : 0 < m1 := by
    by_contra h0
    have hz : m1 = 0 := by omega
    rw [hz] at hm1; simp at hm1
  exact Nat.eq_of_mul_eq_mul_left hm1_pos heq

lemma W_set_step_contradiction {p1 p2 : Bool} {z1 z2 : ℚ} {s : ℕ}
    (hs1 : s ∈ W_set p1 z1) (hs2 : s ∈ W_set p2 z2)
    (hz : (if p1 == p2 then (4 : ℚ) else 6) * z2 ≤ z1) : False := by
  have hs1_gt6 : z1 / 6 < (s : ℚ) := (W_set_subset_Ioc p1 z1 s hs1).1
  have hs2_le : (s : ℚ) ≤ z2 := (W_set_subset_Ioc p2 z2 s hs2).2
  by_cases hp : p1 = p2
  · subst hp
    simp only [beq_self_eq_true, ↓reduceIte] at hz
    rw [W_set] at hs1 hs2
    split_ifs at hs1 with hz1
    · simp at hs1
    · split_ifs at hs2 with hz2
      · simp at hs2
      · have h1 := (Finset.mem_filter.mp hs1).2.2
        have h2 := (Finset.mem_filter.mp hs2).2.2
        rcases h1 with ⟨hp1, hs1_4⟩ | ⟨hp1, _, _⟩
        · linarith
        · rcases h2 with ⟨hp2, _⟩ | ⟨_, _, hs2_2⟩
          · rw [hp1] at hp2; revert hp2; cases p1 <;> decide
          · linarith
  · have hbeq : (p1 == p2) = false := beq_false_of_ne hp
    rw [hbeq] at hz
    change 6 * z2 ≤ z1 at hz
    linarith

/-- **Lemma 4.2**: If the cutoff recursion succeeds at every rational `u ≥ 1` for `ε ∈ {0, 1}`,
then `U(n) ≤ f(n)` for all `n ≥ 1`. -/
theorem lemma_4_2_Ioc
    (h_succ : ∀ (eps : Bool) (u : ℚ), 1 ≤ u → (cutoffState eps u).isSome) :
    ∀ n ≥ 1, U_val n ≤
      open scoped Classical in
      Nat.findGreatest (fun k => ∃ A ⊆ Set.Ioc (n / 8) n, ForkFree A ∧ A.ncard = k) n := by
  intro n hn
  let M : Finset ℕ := (Finset.Icc 1 n).filter (fun m => Nat.Coprime m 6)
  let epsOf (m : ℕ) : Bool := decide (0 < m.factorization 5)
  have h_u_ge1 : ∀ m ∈ M, (1 : ℚ) ≤ (n : ℚ) / m := by
    intro m hm
    have hm_icc := (Finset.mem_filter.mp hm).1
    rcases Finset.mem_Icc.mp hm_icc with ⟨hm1, hmn⟩
    rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < m))]
    exact_mod_cast (by omega : 1 * m ≤ n)
  let stateOf (m : ℕ) (hm : m ∈ M) : Bool × ℚ :=
    (cutoffState (epsOf m) ((n : ℚ) / m)).get (h_succ _ _ (h_u_ge1 m hm))
  let A : Finset ℕ := M.attach.biUnion fun ⟨m, hm⟩ =>
    (W_set (stateOf m hm).1 (stateOf m hm).2).image (fun s => m * s)
  have hA_sub : (A : Set ℕ) ⊆ Set.Icc 1 n := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_biUnion] at hx
    rcases hx with ⟨⟨m, hm⟩, _, hx_img⟩
    rw [Finset.mem_image] at hx_img
    rcases hx_img with ⟨s, hs, rfl⟩
    have hm_icc := (Finset.mem_filter.mp hm).1
    rcases Finset.mem_Icc.mp hm_icc with ⟨hm1, _⟩
    have hs_pos : 1 ≤ s := by
      rw [W_set] at hs
      split_ifs at hs
      · simp at hs
      · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1
    have hs_le_z : (s : ℚ) ≤ (stateOf m hm).2 := (W_set_subset_Ioc _ _ s hs).2
    have hspec := cutoffState_spec (h_u_ge1 m hm)
      (Option.get_mem (h_succ (epsOf m) _ (h_u_ge1 m hm)))
    have hz_le_u : (stateOf m hm).2 ≤ (n : ℚ) / m := hspec.1.2
    have hms_le : ((m * s : ℕ) : ℚ) ≤ (n : ℚ) := by
      push_cast
      have hm_pos : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
      have h1 := (le_div_iff₀ hm_pos).mp (le_trans hs_le_z hz_le_u)
      linarith
    have hms_le_n : m * s ≤ n := by exact_mod_cast hms_le
    exact ⟨Nat.mul_pos hm1 hs_pos, hms_le_n⟩
  have hA_ff : ForkFree (A : Set ℕ) := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_biUnion] at hx
    rcases hx with ⟨⟨m, hm⟩, _, hx_img⟩
    rw [Finset.mem_image] at hx_img
    rcases hx_img with ⟨s, hs, rfl⟩
    have hm_cop : Nat.Coprime m 6 := (Finset.mem_filter.mp hm).2
    have hm_pos : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    have hs_sm : isSmooth23 s = true := by
      rw [W_set] at hs; split_ifs at hs
      · simp at hs
      · exact (Finset.mem_filter.mp hs).2.1
    have hspec_m := cutoffState_spec (h_u_ge1 m hm)
      (Option.get_mem (h_succ (epsOf m) _ (h_u_ge1 m hm)))
    have hms_gt8 : (n : ℚ) / 8 < ((m * s : ℕ) : ℚ) := by
      have hs_gt6 : (stateOf m hm).2 / 6 < (s : ℚ) := (W_set_subset_Ioc _ _ s hs).1
      have hz_ge : 3 / 4 * ((n : ℚ) / m) ≤ (stateOf m hm).2 := hspec_m.1.1
      have hm_q : (0 : ℚ) < m := by exact_mod_cast hm_pos
      push_cast
      calc (n : ℚ) / 8 = (m : ℚ) * ((3 / 4 * ((n : ℚ) / m)) / 6) := by field_simp; ring
        _ ≤ (m : ℚ) * ((stateOf m hm).2 / 6) := by gcongr
        _ < (m : ℚ) * (s : ℚ) := by gcongr
    have h_mul_eq : ∀ y ∈ (A : Set ℕ) \ {m * s}, m * s ∣ y →
        ∃ s' ∈ W_set (stateOf m hm).1 (stateOf m hm).2, s' ≠ s ∧ s ∣ s' ∧ y = m * s' := by
      intro y ⟨hy_A, hy_ne⟩ ⟨c, hy_eq⟩
      rw [Finset.mem_coe, Finset.mem_biUnion] at hy_A
      rcases hy_A with ⟨⟨m', hm'⟩, _, hy_img⟩
      rw [Finset.mem_image] at hy_img
      rcases hy_img with ⟨s', hs', hy_eq'⟩
      have hm'_cop : Nat.Coprime m' 6 := (Finset.mem_filter.mp hm').2
      have hs'_sm : isSmooth23 s' = true := by
        rw [W_set] at hs'; split_ifs at hs'
        · simp at hs'
        · exact (Finset.mem_filter.mp hs').2.1
      have hy_mem_A : y ∈ A := Finset.mem_biUnion.mpr
        ⟨⟨m', hm'⟩, Finset.mem_attach _ _, Finset.mem_image.mpr ⟨s', hs', hy_eq'⟩⟩
      have hy_le_n : (y : ℚ) ≤ n := by
        exact_mod_cast (hA_sub (Finset.mem_coe.mpr hy_mem_A)).2
      have hs_ne0 : s ≠ 0 := ((isSmooth23_iff s).mp hs_sm).1
      have hc_ge2 : 2 ≤ c := by
        rcases c with _ | _ | c
        · have hy_pos := (hA_sub (Finset.mem_coe.mpr hy_mem_A)).1
          omega
        · simp at hy_eq; exact absurd hy_eq hy_ne
        · omega
      have hc_lt8 : c < 8 := by
        have hcy : (c : ℚ) * ((m * s : ℕ) : ℚ) ≤ n := by
          have hcy_nat : c * (m * s) ≤ y := by rw [hy_eq]; ring_nf; exact le_rfl
          have hcy_q : ((c * (m * s) : ℕ) : ℚ) ≤ (y : ℚ) := by exact_mod_cast hcy_nat
          push_cast at hcy_q ⊢
          linarith [hy_le_n]
        have hc_q : (c : ℚ) < 8 := by nlinarith
        exact_mod_cast hc_q
      interval_cases c
      · -- c = 2, 3, 4, 6
        have hcs_sm : isSmooth23 (2 * s) = true := smooth23_mul smooth23_2 hs_sm
        have hfeq := factor_coprime6_eq hm_cop hm'_cop hcs_sm hs'_sm
          (by rw [hy_eq', hy_eq]; ring)
        have hmm : m = m' := hfeq.1
        subst hmm
        refine ⟨s', hs', ?_, ⟨2, by linarith [hfeq.2]⟩, hy_eq'.symm⟩
        intro hss; subst hss
        have := hfeq.2; omega
      · have hcs_sm : isSmooth23 (3 * s) = true := smooth23_mul smooth23_3 hs_sm
        have hfeq := factor_coprime6_eq hm_cop hm'_cop hcs_sm hs'_sm
          (by rw [hy_eq', hy_eq]; ring)
        have hmm : m = m' := hfeq.1
        subst hmm
        refine ⟨s', hs', ?_, ⟨3, by linarith [hfeq.2]⟩, hy_eq'.symm⟩
        intro hss; subst hss
        have := hfeq.2; omega
      · have hcs_sm : isSmooth23 (4 * s) = true := smooth23_mul smooth23_4 hs_sm
        have hfeq := factor_coprime6_eq hm_cop hm'_cop hcs_sm hs'_sm
          (by rw [hy_eq', hy_eq]; ring)
        have hmm : m = m' := hfeq.1
        subst hmm
        refine ⟨s', hs', ?_, ⟨4, by linarith [hfeq.2]⟩, hy_eq'.symm⟩
        intro hss; subst hss
        have := hfeq.2; omega
      · -- c = 5: impossible!
        exfalso
        have hm5_cop : Nat.Coprime (5 * m) 6 := (by decide : Nat.Coprime 5 6).mul_left hm_cop
        have hfeq := factor_coprime6_eq hm5_cop hm'_cop hs_sm hs'_sm
          (by rw [hy_eq', hy_eq]; ring)
        have hm'_eq : m' = 5 * m := hfeq.1.symm
        have hs'_eq : s' = s := hfeq.2.symm
        subst hm'_eq; subst hs'_eq
        have heps5 : epsOf (5 * m) = true := by
          simp only [epsOf, decide_eq_true_eq]
          rw [Nat.factorization_mul (by norm_num) (by omega)]
          simp [Nat.Prime.factorization_self (by norm_num : Nat.Prime 5)]
        have hu5 : (n : ℚ) / ((5 * m : ℕ) : ℚ) = ((n : ℚ) / m) / 5 := by
          push_cast; ring
        have h5_eq : cutoffState true (((n : ℚ) / m) / 5) =
            some ((stateOf (5 * m) hm').1, (stateOf (5 * m) hm').2) := by
          rw [← hu5, ← heps5]
          exact Option.get_mem (h_succ (epsOf (5 * m)) _ (h_u_ge1 (5 * m) hm'))
        exact W_set_step_contradiction hs hs' (hspec_m.2.2.1 _ _ h5_eq)
      · have hcs_sm : isSmooth23 (6 * s) = true := smooth23_mul smooth23_6 hs_sm
        have hfeq := factor_coprime6_eq hm_cop hm'_cop hcs_sm hs'_sm
          (by rw [hy_eq', hy_eq]; ring)
        have hmm : m = m' := hfeq.1
        subst hmm
        refine ⟨s', hs', ?_, ⟨6, by linarith [hfeq.2]⟩, hy_eq'.symm⟩
        intro hss; subst hss
        have := hfeq.2; omega
      · -- c = 7: impossible!
        exfalso
        have hm7_cop : Nat.Coprime (7 * m) 6 := (by decide : Nat.Coprime 7 6).mul_left hm_cop
        have hfeq := factor_coprime6_eq hm7_cop hm'_cop hs_sm hs'_sm
          (by rw [hy_eq', hy_eq]; ring)
        have hm'_eq : m' = 7 * m := hfeq.1.symm
        have hs'_eq : s' = s := hfeq.2.symm
        subst hm'_eq; subst hs'_eq
        have heps7 : epsOf (7 * m) = epsOf m := by
          simp only [epsOf]
          rw [Nat.factorization_mul (by norm_num) (by omega)]
          have h75 : (7 : ℕ).factorization 5 = 0 :=
            Nat.factorization_eq_zero_of_not_dvd (by norm_num)
          simp [h75]
        have hu7 : (n : ℚ) / ((7 * m : ℕ) : ℚ) = ((n : ℚ) / m) / 7 := by
          push_cast; ring
        have h7_eq : cutoffState (epsOf m) (((n : ℚ) / m) / 7) =
            some ((stateOf (7 * m) hm').1, (stateOf (7 * m) hm').2) := by
          rw [← hu7, ← heps7]
          exact Option.get_mem (h_succ (epsOf (7 * m)) _ (h_u_ge1 (7 * m) hm'))
        exact W_set_step_contradiction hs hs' (hspec_m.2.2.2 _ _ h7_eq)
    intro y1 hy1 y2 hy2
    rcases h_mul_eq y1 hy1.1 hy1.2 with ⟨s1, hs1, hs1_ne, hs1_dvd, rfl⟩
    rcases h_mul_eq y2 hy2.1 hy2.2 with ⟨s2, hs2, hs2_ne, hs2_dvd, rfl⟩
    have hff := W_set_forkFree (stateOf m hm).1 (stateOf m hm).2 s hs
    have hs12 : s1 = s2 := hff ⟨⟨hs1, hs1_ne⟩, hs1_dvd⟩ ⟨⟨hs2, hs2_ne⟩, hs2_dvd⟩
    rw [hs12]
  have hA_card : U_val n ≤ A.card := by
    have h_disj : Set.PairwiseDisjoint (M.attach : Set {m // m ∈ M}) fun ⟨m, hm⟩ =>
        (W_set (stateOf m hm).1 (stateOf m hm).2).image (fun s => m * s) := by
      intro ⟨m1, hm1⟩ _ ⟨m2, hm2⟩ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_image] at hx1 hx2
      rcases hx1 with ⟨s1, hs1, rfl⟩
      rcases hx2 with ⟨s2, hs2, heq⟩
      have hm1_cop := (Finset.mem_filter.mp hm1).2
      have hm2_cop := (Finset.mem_filter.mp hm2).2
      have hs1_sm : isSmooth23 s1 = true := by
        rw [W_set] at hs1; split_ifs at hs1
        · simp at hs1
        · exact (Finset.mem_filter.mp hs1).2.1
      have hs2_sm : isSmooth23 s2 = true := by
        rw [W_set] at hs2; split_ifs at hs2
        · simp at hs2
        · exact (Finset.mem_filter.mp hs2).2.1
      have hmm := (factor_coprime6_eq hm1_cop hm2_cop hs1_sm hs2_sm heq.symm).1
      exact hne (Subtype.ext hmm)
    have hcard_eq : A.card = M.sum fun m =>
        if hm : m ∈ M then hp (stateOf m hm).1 (stateOf m hm).2 else 0 := by
      rw [Finset.card_biUnion (fun a ha b hb hab => h_disj ha hb hab)]
      rw [← Finset.sum_attach (f := fun m =>
        if hm : m ∈ M then hp (stateOf m hm).1 (stateOf m hm).2 else 0)]
      refine Finset.sum_congr rfl fun ⟨m, hm⟩ _ => ?_
      rw [dif_pos hm, Finset.card_image_of_injective _ (fun a b hab => by
        have hm_pos : 0 < m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
        exact Nat.eq_of_mul_eq_mul_left hm_pos hab)]
      exact W_set_card _ _
    have hcard_kEps : A.card = M.sum fun m => kEps (epsOf m) ((n : ℚ) / m) := by
      rw [hcard_eq]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [dif_pos hm]
      exact (cutoffState_spec (h_u_ge1 m hm)
        (Option.get_mem (h_succ (epsOf m) _ (h_u_ge1 m hm)))).2.1
    rw [hcard_kEps, U_val]
    -- Compare ∑ (R - c_m) with ∑ (R - b_m)
    have hR_ge1 : ∀ m ∈ M, 1 ≤ R_val ((n : ℚ) / m) := by
      intro m hm
      have hu := h_u_ge1 m hm
      rw [R_val, if_neg (not_lt.mpr hu)]
      omega
    have h_sum_c : (M.sum fun m => kEps (epsOf m) ((n : ℚ) / m)) +
        (M.sum fun m => if epsOf m && inB (5 * ((n : ℚ) / m)) then 1 else 0) =
        M.sum fun m => R_val ((n : ℚ) / m) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      have h1 := hR_ge1 m hm
      dsimp only [kEps]
      split_ifs <;> omega
    have h_sum_b : (M.sum fun m => R_val ((n : ℚ) / m) -
          if inB ((n : ℚ) / m) then 1 else 0) +
        (M.sum fun m => if inB ((n : ℚ) / m) then 1 else 0) =
        M.sum fun m => R_val ((n : ℚ) / m) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      have h1 := hR_ge1 m hm
      split_ifs <;> omega
    have h_b_le : (M.sum fun m => if epsOf m && inB (5 * ((n : ℚ) / m)) then 1 else 0) ≤
        (M.sum fun m => if inB ((n : ℚ) / m) then 1 else 0) := by
      have h_inj : ∀ m1 ∈ M.filter (fun m => epsOf m && inB (5 * ((n : ℚ) / (m : ℚ)))),
          ∀ m2 ∈ M.filter (fun m => epsOf m && inB (5 * ((n : ℚ) / (m : ℚ)))),
          m1 / 5 = m2 / 5 → m1 = m2 := by
        intro m1 hm1 m2 hm2 heq
        have hm1_pos : m1 ≠ 0 := by
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp
            (Finset.mem_filter.mp hm1).1).1).1
          omega
        have hm2_pos : m2 ≠ 0 := by
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp
            (Finset.mem_filter.mp hm2).1).1).1
          omega
        have h5_1 : 5 ∣ m1 := by
          have := (Finset.mem_filter.mp hm1).2
          simp only [Bool.and_eq_true, epsOf, decide_eq_true_eq] at this
          exact (Nat.Prime.dvd_iff_one_le_factorization (by norm_num) hm1_pos).mpr this.1
        have h5_2 : 5 ∣ m2 := by
          have := (Finset.mem_filter.mp hm2).2
          simp only [Bool.and_eq_true, epsOf, decide_eq_true_eq] at this
          exact (Nat.Prime.dvd_iff_one_le_factorization (by norm_num) hm2_pos).mpr this.1
        rw [← Nat.mul_div_cancel' h5_1, ← Nat.mul_div_cancel' h5_2, heq]
      have h_map : ∀ m ∈ M.filter (fun m => epsOf m && inB (5 * ((n : ℚ) / (m : ℚ)))),
          m / 5 ∈ M.filter (fun (m : ℕ) => inB ((n : ℚ) / (m : ℚ))) := by
        intro m hm
        rcases Finset.mem_filter.mp hm with ⟨hmM, hcond⟩
        simp only [Bool.and_eq_true, epsOf, decide_eq_true_eq] at hcond
        rcases Finset.mem_filter.mp hmM with ⟨hm_icc, hm_cop⟩
        rcases Finset.mem_Icc.mp hm_icc with ⟨hm1, hmn⟩
        have h5 : 5 ∣ m :=
          (Nat.Prime.dvd_iff_one_le_factorization (by norm_num) (by omega)).mpr hcond.1
        have hm5_pos : 1 ≤ m / 5 := Nat.div_pos (Nat.le_of_dvd hm1 h5) (by norm_num)
        have hm5_le : m / 5 ≤ n := le_trans (Nat.div_le_self m 5) hmn
        have hm5_cop : Nat.Coprime (m / 5) 6 := hm_cop.coprime_dvd_left (Nat.div_dvd_of_dvd h5)
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm5_pos, hm5_le⟩, hm5_cop⟩, ?_⟩
        have hu_eq : (n : ℚ) / ((m / 5 : ℕ) : ℚ) = 5 * ((n : ℚ) / (m : ℚ)) := by
          have : ((m / 5 : ℕ) : ℚ) = (m : ℚ) / 5 := by
            have hdiv : 5 * (m / 5) = m := Nat.mul_div_cancel' h5
            have hdiv_q : (5 : ℚ) * ((m / 5 : ℕ) : ℚ) = (m : ℚ) := by exact_mod_cast hdiv
            linarith
          rw [this]; field_simp
        rw [hu_eq]; exact hcond.2
      have hcard := Finset.card_le_card_of_injOn (· / 5)
        (fun m hm => h_map m hm) (fun m1 hm1 m2 hm2 heq => h_inj m1 hm1 m2 hm2 heq)
      rw [Finset.card_filter, Finset.card_filter] at hcard
      exact hcard
    change M.sum (fun m => R_val ((n : ℚ) / m) - if inB ((n : ℚ) / m) then 1 else 0) ≤
      M.sum (fun m => kEps (epsOf m) ((n : ℚ) / m))
    omega
  have hA_le_n : A.card ≤ n := by
    have hsub : A ⊆ Finset.Icc 1 n :=
      fun x hx => Finset.mem_Icc.mpr (hA_sub (Finset.mem_coe.mpr hx))
    simpa [Nat.card_Icc] using Finset.card_le_card hsub
  have hA_sub_Ioc : (A : Set ℕ) ⊆ Set.Ioc (n / 8) n := by
    intro x hx
    have hx_icc := hA_sub hx
    refine ⟨?_, hx_icc.2⟩
    rw [Finset.mem_coe, Finset.mem_biUnion] at hx
    rcases hx with ⟨⟨m, hm⟩, _, hx_img⟩
    rw [Finset.mem_image] at hx_img
    rcases hx_img with ⟨s, hs, rfl⟩
    have hm_pos : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    have hspec_m := cutoffState_spec (h_u_ge1 m hm)
      (Option.get_mem (h_succ (epsOf m) _ (h_u_ge1 m hm)))
    have hs_gt6 : (stateOf m hm).2 / 6 < (s : ℚ) := (W_set_subset_Ioc _ _ s hs).1
    have hz_ge : 3 / 4 * ((n : ℚ) / m) ≤ (stateOf m hm).2 := hspec_m.1.1
    have hm_q : (0 : ℚ) < m := by exact_mod_cast hm_pos
    have hms_gt8 : (n : ℚ) / 8 < ((m * s : ℕ) : ℚ) := by
      push_cast
      calc (n : ℚ) / 8 = (m : ℚ) * ((3 / 4 * ((n : ℚ) / m)) / 6) := by field_simp; ring
        _ ≤ (m : ℚ) * ((stateOf m hm).2 / 6) := by gcongr
        _ < (m : ℚ) * (s : ℚ) := by gcongr
    have hdiv_le : ((n / 8 : ℕ) : ℚ) ≤ (n : ℚ) / 8 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 8)]
      exact_mod_cast Nat.div_mul_le_self n 8
    exact_mod_cast lt_of_le_of_lt hdiv_le hms_gt8
  open scoped Classical in
  exact le_trans hA_card (Nat.le_findGreatest (by omega)
    ⟨(A : Set ℕ), hA_sub_Ioc, hA_ff, by simp [Set.ncard_coe_finset]⟩)


lemma kE_eq_kEps (e : Bool) {u : ℚ} (hu : 1 ≤ u) :
    (let j := Nat.log 4 ⌊u⌋₊; let b := Nat.log 3 ⌊u⌋₊; let c := Nat.log 3 ⌊u / 2⌋₊
     1 + j + b + (if 2 * (4 ^ j : ℚ) ≤ u ∧ 2 * (3 ^ b : ℚ) ≤ u then 1 else 0) -
       (if e = true ∧ 2 ≤ u ∧ 2 * (3 ^ c : ℚ) ≤ u ∧ 5 * u < 12 * (3 ^ c : ℚ) ∧
         4 * u < (4 ^ Nat.log 4 ⌊5 * u⌋₊ : ℚ) then 1 else 0)) = kEps e u := by
  have h5_ge1 : 1 ≤ 5 * u := by linarith
  have h4j_le : (4 ^ Nat.log 4 ⌊5 * u⌋₊ : ℚ) ≤ 5 * u := by
    exact_mod_cast (Nat.le_floor_iff (by linarith)).mp
      (Nat.pow_log_le_self 4 (Nat.floor_pos.mpr h5_ge1).ne')
  have hdiv : 5 * u / 10 = u / 2 := by ring
  have hB_iff : (e = true ∧ 2 ≤ u ∧ 2 * (3 ^ Nat.log 3 ⌊u / 2⌋₊ : ℚ) ≤ u ∧
      5 * u < 12 * (3 ^ Nat.log 3 ⌊u / 2⌋₊ : ℚ) ∧
      4 * u < (4 ^ Nat.log 4 ⌊5 * u⌋₊ : ℚ)) ↔
      (e && inB (5 * u)) = true := by
    cases e
    · simp
    · simp only [true_and, Bool.true_and, inB]
      by_cases hu2 : u < 2
      · have h5u10 : 5 * u < 10 := by linarith
        rw [if_pos h5u10]
        constructor
        · rintro ⟨h2, _⟩; linarith
        · intro h; simp at h
      · have h5u10 : ¬ 5 * u < 10 := by linarith
        rw [if_neg h5u10]
        simp only [decide_eq_true_eq, hdiv]
        constructor
        · rintro ⟨_, hc1, hc2, h4⟩
          exact ⟨by linarith, by linarith, h4j_le, by linarith⟩
        · rintro ⟨hc1, hc2, _, h4⟩
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  simp only [kEps, R_val, if_neg (not_lt.mpr hu), inE, decide_eq_true_eq]
  have h_ite_E :
      (if 2 * (4 ^ Nat.log 4 ⌊u⌋₊ : ℚ) ≤ u ∧ 2 * (3 ^ Nat.log 3 ⌊u⌋₊ : ℚ) ≤ u then 1 else 0) =
      (if decide (2 * (4 ^ Nat.log 4 ⌊u⌋₊ : ℚ) ≤ u ∧ 2 * (3 ^ Nat.log 3 ⌊u⌋₊ : ℚ) ≤ u) = true
        then 1 else 0) := by
    by_cases h : 2 * (4 ^ Nat.log 4 ⌊u⌋₊ : ℚ) ≤ u ∧ 2 * (3 ^ Nat.log 3 ⌊u⌋₊ : ℚ) ≤ u <;> simp [h]
  have h_ite_B :
      (if e = true ∧ 2 ≤ u ∧ 2 * (3 ^ Nat.log 3 ⌊u / 2⌋₊ : ℚ) ≤ u ∧
        5 * u < 12 * (3 ^ Nat.log 3 ⌊u / 2⌋₊ : ℚ) ∧
        4 * u < (4 ^ Nat.log 4 ⌊5 * u⌋₊ : ℚ) then 1 else 0) =
      (if (e && inB (5 * u)) = true then 1 else 0) := by
    by_cases h : (e && inB (5 * u)) = true
    · rw [if_pos (hB_iff.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hB_iff.mp h')), if_neg h]
  rw [h_ite_E, h_ite_B]

lemma tryParity_eq_some_iff {e : Bool} {u : ℚ} (hu : 1 ≤ u) {a b : Bool × ℚ} {q : Bool} {z : ℚ} :
    tryParity e u a b q = some (q, z) ↔
      let m := max (3 / 4 * u) (max ((if q = a.1 then (4 : ℚ) else 6) * a.2)
        ((if q = b.1 then (4 : ℚ) else 6) * b.2))
      hp q z = kEps e u ∧ m ≤ z ∧ z ≤ u ∧ ∀ w, m ≤ w → hp q w = kEps e u → z ≤ w := by
  dsimp only
  set m : ℚ := max (3 / 4 * u) (max ((if q = a.1 then (4 : ℚ) else 6) * a.2)
    ((if q = b.1 then (4 : ℚ) else 6) * b.2))
  have hm_nn : 0 ≤ m := le_trans (by linarith) (le_max_left _ _)
  have hg5 : (if q == a.1 then (4 : ℚ) else 6) = (if q = a.1 then (4 : ℚ) else 6) := by
    by_cases h : q = a.1 <;> simp [h]
  have hg7 : (if q == b.1 then (4 : ℚ) else 6) = (if q = b.1 then (4 : ℚ) else 6) := by
    by_cases h : q = b.1 <;> simp [h]
  have hmax_eq : ∀ lam : ℚ,
      max (3 / 4 * u) (max lam (max ((if q == a.1 then (4 : ℚ) else 6) * a.2)
        ((if q == b.1 then (4 : ℚ) else 6) * b.2))) = max m lam := by
    intro lam; rw [hg5, hg7]; simp only [m]; ac_rfl
  constructor
  · intro h
    rw [tryParity] at h
    cases hls : levelSet q (kEps e u) with
    | none => rw [hls] at h; simp at h
    | some lm =>
      rw [hls] at h; dsimp only at h
      rw [hmax_eq lm.1] at h
      split_ifs at h with hcond
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩
        have hm_le : m ≤ max m lm.1 := le_max_left _ _
        have hlam_le : lm.1 ≤ max m lm.1 := le_max_right _ _
        have hhp : hp q (max m lm.1) = kEps e u :=
          (levelSet_iff q _ (le_trans hm_nn hm_le) (kEps e u)).mpr
            ⟨lm.1, lm.2, hls, hlam_le, hcond.2⟩
        refine ⟨hhp, hm_le, hcond.1, fun w hmw hwk => ?_⟩
        obtain ⟨l', m', hls', hl', _⟩ :=
          (levelSet_iff q w (le_trans hm_nn hmw) (kEps e u)).mp hwk
        rw [hls] at hls'; simp only [Option.some.injEq] at hls'
        exact max_le hmw (by rwa [congrArg Prod.fst hls'])
  · rintro ⟨hhp, hmz, hzu, hmin⟩
    obtain ⟨lam, mu, hls, hlam_le, hlt_mu⟩ :=
      (levelSet_iff q z (le_trans hm_nn hmz) (kEps e u)).mp hhp
    rw [tryParity, hls]; dsimp only
    rw [hmax_eq lam]
    have hzeta_le : max m lam ≤ z := max_le hmz hlam_le
    have hcond : max m lam ≤ u ∧ max m lam < mu :=
      ⟨le_trans hzeta_le hzu, lt_of_le_of_lt hzeta_le hlt_mu⟩
    rw [if_pos hcond]
    have hhp_zeta : hp q (max m lam) = kEps e u :=
      (levelSet_iff q _ (le_trans hm_nn (le_max_left _ _)) (kEps e u)).mpr
        ⟨lam, mu, hls, le_max_right _ _, hcond.2⟩
    have hz_le_zeta : z ≤ max m lam := hmin _ (le_max_left _ _) hhp_zeta
    exact congrArg (fun x => some (q, x)) (le_antisymm hzeta_le hz_le_zeta)

lemma tryParity_eq_none_iff {e : Bool} {u : ℚ} (hu : 1 ≤ u) {a b : Bool × ℚ} {q : Bool} :
    tryParity e u a b q = none ↔
      ∀ z, ¬ (let m := max (3 / 4 * u) (max ((if q = a.1 then (4 : ℚ) else 6) * a.2)
          ((if q = b.1 then (4 : ℚ) else 6) * b.2))
        hp q z = kEps e u ∧ m ≤ z ∧ z ≤ u ∧ ∀ w, m ≤ w → hp q w = kEps e u → z ≤ w) := by
  constructor
  · intro hn z hz
    have hs := (tryParity_eq_some_iff hu).mpr hz
    rw [hn] at hs; simp at hs
  · intro hall
    cases h : tryParity e u a b q with
    | none => rfl
    | some r =>
      have hp_eq : r.1 = q := (tryParity_spec h).1
      rcases r with ⟨r1, r2⟩; dsimp only at hp_eq; subst hp_eq
      exact absurd ((tryParity_eq_some_iff hu).mp h) (hall r2)

lemma hp_classical_eq {q : Bool} {z : ℚ} {d2 : Decidable (z < 2)} {d1 : Decidable (z < 1)} :
    (if q = true then @ite ℕ (z < 2) d2 0 (Nat.log 4 ⌊z / 2⌋₊ + Nat.log 3 ⌊z / 2⌋₊ + 2)
     else @ite ℕ (z < 1) d1 0 (Nat.log 4 ⌊z⌋₊ + Nat.log 3 ⌊z⌋₊ + 1)) = hp q z := by
  cases q
  · simp only [Bool.false_eq_true, ↓reduceIte, hp, h0]
    by_cases hz : z < 1 <;> simp [hz]
  · simp only [↓reduceIte, hp, h1]
    by_cases hz : z < 2 <;> simp [hz]


lemma cutoffState_eq_some_of_st (s : Bool → ℚ → Bool × ℚ)
    (hs : ∀ e u, 1 ≤ u →
      let pr := Nat.log 2 ⌊u⌋₊ % 2 == 1
      let a := if u < 5 then (false, (0 : ℚ)) else s true (u / 5)
      let b := if u < 7 then (false, (0 : ℚ)) else s e (u / 7)
      let ok' (q : Bool) (z : ℚ) : Prop :=
        let m := max (3 / 4 * u) (max ((if q = a.1 then (4 : ℚ) else 6) * a.2)
          ((if q = b.1 then (4 : ℚ) else 6) * b.2))
        hp q z = kEps e u ∧ m ≤ z ∧ z ≤ u ∧ ∀ w, m ≤ w → hp q w = kEps e u → z ≤ w
      ((s e u).1 = pr ∧ ok' pr (s e u).2) ∨
        ((s e u).1 = !pr ∧ ok' (!pr) (s e u).2 ∧ ∀ w, ¬ ok' pr w)) :
    ∀ e u, 1 ≤ u → cutoffState e u = some (s e u) := by
  have hind : ∀ N : ℕ, ∀ e u, ⌊u⌋₊ ≤ N → 1 ≤ u → cutoffState e u = some (s e u) := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro e u huN hu1
      have h5 : cutoffState true (u / 5) =
          some (if u < 5 then (false, (0 : ℚ)) else s true (u / 5)) := by
        split_ifs with hlt
        · rw [cutoffState, dif_pos (by linarith)]
        · have hfl : ⌊u / 5⌋₊ < N :=
            lt_of_lt_of_le (floor_div_lt_floor hu1 (by norm_num)) huN
          exact ih _ hfl true (u / 5) le_rfl (by linarith)
      have h7 : cutoffState e (u / 7) =
          some (if u < 7 then (false, (0 : ℚ)) else s e (u / 7)) := by
        split_ifs with hlt
        · rw [cutoffState, dif_pos (by linarith)]
        · have hfl : ⌊u / 7⌋₊ < N :=
            lt_of_lt_of_le (floor_div_lt_floor hu1 (by norm_num)) huN
          exact ih _ hfl e (u / 7) le_rfl (by linarith)
      have hst := hs e u hu1
      dsimp only at hst
      rw [cutoffState, dif_neg (not_lt.mpr hu1), h5, h7]
      dsimp only
      have hpref : aStarParity u = (Nat.log 2 ⌊u⌋₊ % 2 == 1) := by
        rw [aStarParity, if_neg (not_lt.mpr hu1)]
      rw [hpref]
      rcases hst with ⟨hp_eq, hok⟩ | ⟨hp_eq, hok, hfail⟩
      · have htry := (tryParity_eq_some_iff hu1).mpr hok
        rw [htry]
        exact congrArg some (Prod.ext hp_eq.symm rfl)
      · have hnone := (tryParity_eq_none_iff hu1).mpr hfail
        rw [hnone]
        have htry := (tryParity_eq_some_iff hu1).mpr hok
        rw [htry]
        exact congrArg some (Prod.ext hp_eq.symm rfl)
  exact fun e u hu1 => hind ⌊u⌋₊ e u le_rfl hu1

lemma U_nat_le_U_val (n : ℕ) :
    ((Finset.Icc 1 n).filter (fun m => Nat.Coprime m 6)).sum (fun m =>
      let q := n / m; let j := Nat.log 4 q; let b := Nat.log 3 q; let c := Nat.log 3 (q / 10)
      1 + j + b + (if 2 * 4 ^ j ≤ q ∧ 2 * 3 ^ b ≤ q then 1 else 0) -
        (if 10 ≤ q ∧ 10 * 3 ^ c ≤ q ∧ q < 12 * 3 ^ c ∧ 4 * q < 5 * 4 ^ j then 1 else 0)) ≤
    U_val n := by
  unfold U_val
  refine Finset.sum_le_sum fun m hm => ?_
  have hm_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
  have hm1 : 1 ≤ m := hm_icc.1
  have hmn : m ≤ n := hm_icc.2
  have hm_pos : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
  have hx_ge1 : (1 : ℚ) ≤ (n : ℚ) / m := by
    rw [le_div_iff₀ hm_pos]; exact_mod_cast (by omega : 1 * m ≤ n)
  have hfl : ⌊(n : ℚ) / m⌋₊ = n / m := by
    rw [Nat.floor_eq_iff (by positivity)]
    constructor
    · rw [le_div_iff₀ hm_pos]; exact_mod_cast Nat.div_mul_le_self n m
    · rw [div_lt_iff₀ hm_pos]
      have hlt : n < (n / m + 1) * m := by
        have := Nat.lt_div_mul_add (a := n) (by omega : 0 < m)
        linarith
      exact_mod_cast hlt
  have hfl10 : ⌊((n : ℚ) / m) / 10⌋₊ = (n / m) / 10 := by
    have hdiv_eq : ((n : ℚ) / m) / 10 = (n : ℚ) / ((10 * m : ℕ) : ℚ) := by push_cast; ring
    rw [hdiv_eq, Nat.floor_eq_iff (by positivity)]
    have h10m : 0 < 10 * m := by omega
    have heq : (n / m) / 10 = n / (10 * m) := by rw [Nat.div_div_eq_div_mul]; ring_nf
    constructor
    · rw [le_div_iff₀ (by exact_mod_cast h10m), heq]
      exact_mod_cast Nat.div_mul_le_self n (10 * m)
    · rw [div_lt_iff₀ (by exact_mod_cast h10m), heq]
      have hlt : n < (n / (10 * m) + 1) * (10 * m) := by
        have := Nat.lt_div_mul_add (a := n) h10m
        linarith
      exact_mod_cast hlt
  have hnat_le_x : ∀ k : ℕ, (k : ℚ) ≤ (n : ℚ) / m ↔ k ≤ n / m := by
    intro k; rw [← hfl]; exact (Nat.le_floor_iff (by positivity)).symm
  have hx_lt_nat : ∀ k : ℕ, (n : ℚ) / m < (k : ℚ) ↔ n / m < k := by
    intro k; rw [← hfl]; exact (Nat.floor_lt (by positivity)).symm
  simp only [R_val, inE, inB, if_neg (not_lt.mpr hx_ge1), hfl, hfl10]
  have hE_eq : decide (2 * (4 ^ Nat.log 4 (n / m) : ℚ) ≤ (n : ℚ) / m ∧
      2 * (3 ^ Nat.log 3 (n / m) : ℚ) ≤ (n : ℚ) / m) = true ↔
      (2 * 4 ^ Nat.log 4 (n / m) ≤ n / m ∧ 2 * 3 ^ Nat.log 3 (n / m) ≤ n / m) := by
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨h4, h3⟩
      exact ⟨(hnat_le_x _).mp (by push_cast; exact h4), (hnat_le_x _).mp (by push_cast; exact h3)⟩
    · rintro ⟨h4, h3⟩
      exact ⟨by have := (hnat_le_x _).mpr h4; push_cast at this; exact this,
             by have := (hnat_le_x _).mpr h3; push_cast at this; exact this⟩
  have hB_imp : (if (n : ℚ) / m < 10 then false else
      decide (10 * (3 ^ Nat.log 3 ((n / m) / 10) : ℚ) ≤ (n : ℚ) / m ∧
        (n : ℚ) / m < 12 * (3 ^ Nat.log 3 ((n / m) / 10) : ℚ) ∧
        (4 ^ Nat.log 4 (n / m) : ℚ) ≤ (n : ℚ) / m ∧
        (n : ℚ) / m < 5 / 4 * (4 ^ Nat.log 4 (n / m) : ℚ))) = true →
      (10 ≤ n / m ∧ 10 * 3 ^ Nat.log 3 ((n / m) / 10) ≤ n / m ∧
        n / m < 12 * 3 ^ Nat.log 3 ((n / m) / 10) ∧
        4 * (n / m) < 5 * 4 ^ Nat.log 4 (n / m)) := by
    intro hB
    by_cases h10 : (n : ℚ) / m < 10
    · rw [if_pos h10] at hB; simp at hB
    · rw [if_neg h10, decide_eq_true_eq] at hB
      have h10n : 10 ≤ n / m := (hnat_le_x 10).mp (not_lt.mp h10)
      have hc1 : 10 * 3 ^ Nat.log 3 ((n / m) / 10) ≤ n / m :=
        (hnat_le_x _).mp (by push_cast; exact hB.1)
      have hc2 : n / m < 12 * 3 ^ Nat.log 3 ((n / m) / 10) :=
        (hx_lt_nat _).mp (by push_cast; exact hB.2.1)
      have hfl_le : ((n / m : ℕ) : ℚ) ≤ (n : ℚ) / m := by
        rw [← hfl]; exact Nat.floor_le (by positivity)
      have h4q : ((4 * (n / m) : ℕ) : ℚ) < ((5 * 4 ^ Nat.log 4 (n / m) : ℕ) : ℚ) := by
        push_cast; linarith [hB.2.2.2]
      exact ⟨h10n, hc1, hc2, by exact_mod_cast h4q⟩
  have hE_ite :
      (if 2 * 4 ^ Nat.log 4 (n / m) ≤ n / m ∧ 2 * 3 ^ Nat.log 3 (n / m) ≤ n / m then 1 else 0) =
      (if decide (2 * (4 ^ Nat.log 4 (n / m) : ℚ) ≤ (n : ℚ) / m ∧
        2 * (3 ^ Nat.log 3 (n / m) : ℚ) ≤ (n : ℚ) / m) = true then 1 else 0) := by
    by_cases h : decide (2 * (4 ^ Nat.log 4 (n / m) : ℚ) ≤ (n : ℚ) / m ∧
        2 * (3 ^ Nat.log 3 (n / m) : ℚ) ≤ (n : ℚ) / m) = true
    · rw [if_pos (hE_eq.mp h), if_pos h]
    · rw [if_neg (fun h' => h (hE_eq.mpr h')), if_neg h]
  simp only [hE_ite]
  by_cases hB : (if (n : ℚ) / m < 10 then false else
      decide (10 * (3 ^ Nat.log 3 ((n / m) / 10) : ℚ) ≤ (n : ℚ) / m ∧
        (n : ℚ) / m < 12 * (3 ^ Nat.log 3 ((n / m) / 10) : ℚ) ∧
        (4 ^ Nat.log 4 (n / m) : ℚ) ≤ (n : ℚ) / m ∧
        (n : ℚ) / m < 5 / 4 * (4 ^ Nat.log 4 (n / m) : ℚ))) = true
  · simp only [hB_imp hB, hB, and_self, ↓reduceIte, le_rfl]
  · simp only [hB, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega

end Erdos1062Lower

theorem OMA.solution : OMA.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H1_R1.H1 := by
  rintro ⟨s, hs⟩ n hn
  have h_succ : ∀ (eps : Bool) (u : ℚ), 1 ≤ u → (Erdos1062Lower.cutoffState eps u).isSome := by
    have heq := Erdos1062Lower.cutoffState_eq_some_of_st s fun e u hu => by
      have h := hs e u hu
      dsimp only at h
      simpa only [Erdos1062Lower.kE_eq_kEps e hu, Erdos1062Lower.hp_classical_eq] using h
    intro eps u hu
    rw [heq eps u hu]
    rfl
  exact le_trans (Erdos1062Lower.U_nat_le_U_val n) (Erdos1062Lower.lemma_4_2_Ioc h_succ n hn)
